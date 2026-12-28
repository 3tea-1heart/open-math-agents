import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3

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
    ClosedState 116 238 (0x80090000000000000000000000000000, 0x400057c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x1080080000000000000000000000000000, 0x57c774000000000000000000000000000) ∧
    ClosedState 116 238 (0x4080081000000000000000000000000000, 0x157c774000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 134
(br 135
(br 101 (br 138 (k 7 13 0x2ec5d99a68dccbfae6a358cad92608bc4abb615ccaeae69b5d9733459a2f4bb6fc8c5753b458b0e2c83a093b585a26fb4ca3a769a897a6b4748ca09a33b63941544a0ceda66fc4c63952328a356d2344d360a75d5aee6688d15cd9b4b) (k 8 15 0xd15044d9a2a0b4d0925a59d73918df48c935cd4b2c6564bd2764c3c89d425624265e66c8c91a3295a4c98866ab56126e46d3ad8565674bccd91a975bb792b2975bb2aec3754eada7e5dd5b4fd8e6f8a5dcd6756d77471a69587320d734ecd344cf65849da829fd5d4d2c2a6aaebaa148492b6f9a3351612c68253a564654662334c76eca427d325386e94a91a9c99668cd143adaa2994e826c939189b529ba991264f9bd8e2a2b7a8eada9531077a892194c8dbec5)) (br 105 (k 6 11 0x49a54b1569466fa6c37ca12c65225e9da6aad53db28ac4c6cd0c5b962a1b4422c53424d15b9462ec8b20c872ac9b2528f28e5ed7) (br 93 (k 7 11 0xad056cbca3b384565f6791923ada9c45a9e4dacf4b0a9cbd4f3b15156ea6518abadca8ab6d514b4c541ada2b2f918b72465052d90ab6d581b5c2a26cae4a735ca5b15aa2434d5b845932d91415554d91aa69fd6d29979292a24ea5ac52b5bf2b) (k 8 15 0x286c7052d6e539ac5b62b7c5c84fb14b932464b6429d8b156f9522dc2958a56d72549b28ab7d8e9b0c737ca78995aa19aea315a6f926a1822db32f585432a4a3534c789aac6689527ccd2adb2588cd2c56e26294b657a6a826c7b2adbe97b64d53257225e6f9ab4725e6ac5422c9b2adbe5b95aabca5a24bcd56e89589f12d36df334958a737d36b716e4db1caf15e538a1d2d7b56dbe931325ba9e2b497274b753aad8a314589b2b716ea3355af03))))
(br 147
(br 111
(k 8 15 0x28c9a98f3d5453a6283594652af62acb13d18e13a5ea9d6caddfd3765aec1d55baaa526295b4a52256863a8b3d1aa6b2ff210be57b2f2f28d76b301e52651aa691aec62e4651ca426252afe4fab52691b15974b1595354726259ca4968c9a28a566b15974313a49a2a1661dd6d3f4dd7615abba984f4ad5d93794b2e960d7290cb94a4e86d319656535598659e46b21c152d52f553599972152d7628e8350c731062428314cd6bb2a296a8a4892a2bc9131e42b3628b92dcc733458c7948506bb6ccac2b576484cd0ee2fcf4a4a8e54e637328ea4a9b9727aa4a62a3dfc2b52a51d9a31e7b5b262adaa6b1cad970b)
(br 132
(k 7 15 0x5997ed52852f2dc35915534fe35ea32cd4d4fd7637561535938f8b9aed1fa586397763176b352eb64dd1f56ea6cb0aacf529638ce2c59a51d0cb5a8618ecb949463545498ecb8a9511ab5b2b69fc64894dcadab4bf5d8bb6cc8c325b2499625d86aac5152ed663544ed53a1a9aad8f8a1a9aad28d2f5089ea528fa468aac458a5291a2a930b690aed9610ab14bcad68b4cad97615b4dd76d532566689bb03)
(br 104
(br 129 (k 4 6 0x15b0d69d89155d0c9da1655cdc5b9aa336232b) (k 7 15 0x111214d5335231526a99a56c2c2964237456a17232959a42d22374a51432450b4ad666e94a91b1c734e8dd48c5b1fc1fe564893e41a46c754b2c52d2309fa4e9691b1d9632cd55995e5ac65b1caf85c54514c9244a9a4685d5c5893d4dd3185dad9613aaea6235b2e9a4a4b1ac68647d0b2c55a2c465c565e19b1f42e22d3))
(br 76
(br 188
(k 6 12 0x95976b710b669b2334d981c442e5765596647a06adcbc549924e98a254b929458a44ac9263ea7452d235a68a6e94a4aaa4aa93f1563895a168354c95a4c8aa8d9acb)
(br 195
(k 5 11 0xc5b2da320d5b2fd1f09fa2b5318cbf91f23659562fd46cd17e51b644191f03)
(br 202
(br 129 (k 4 9 0x12b23ca137442d5b6396e6e99262acd37) (k 7 15 0x4ad1f56d4b2d70b2172313d47d968590b91b3485a8c254dd2fc5fb3616254bf33562a92bca5ade8fab632c9d47e169184f4c591adea9a8e85b2cbf4ad1f66aec27a3297f4de46cb2cd1f2fd765799a19acb2fd3785c5485a46d9))
(br 209 (k 6 15 0x13e5fb2cb717385851926cb42e9617e85dce462a483ada3ea189342e56c72bc2b6cb4de46a185667aa3b2eba32d214461642d3750d46cd256ada869bc0c2fd7681946d9) (br 216 (br 108 (k 4 6 0x95a4685976c51159b92abf) (br 129 (k 4 8 0xdd6a96e88cad5b18b4328737) (k 7 15 0xa5b9b2d5b16f3747c83224c9284bf3149da9685b2ebf9234ed0bada56a18bf47c9e9628fcad5b166b19470b1474b2e6adc8c5591251d0ed6c72bc858cb3757f9195dad845b2d1e22aa8b2cd54466e8fa8623e85b7656cd))) (br 223 (k 6 11 0xbf10649b2632d4656d3791a86cd2bc85ab68fa961aa5ba22b324c536ba88d8e562c75b65cbf91b1c55946919765095ad90b5b54b74454395a6f03) (br 108 (k 4 7 0x6292a50cac8f47c85a56bf) (k 8 15 0x5496e28d3ecb196b347c41a5ebfafc65ab65fa3e2d6cb56d1fa58a3b14932629fac51fa1858ed649a9acb50c314bf24d76d518a8fc4656176cbb2caaac6648d54bd775b12264d0e46196bfd854d0cb599176b55cb9ad71128e16c72bc54c45546adaa76b658c547e86286a9dacbb9585fb5ecbb2c45dfd1556c8f4dd4328e4632d375ac4dd1165a8cad15ad555e16cd25e5b9aa2d6d5444b795ab6478b112f63b168650e6f03))))))))
(br 69 (k 7 15 0x64ab511354b5b162d723668668ef232cc59daeb6a98b1dfc5f2b56b56e96067359265f6bd970ad359267727a3262aa5a777f699235ac5f5fd4b63b2c5795d34d968f19a8aafc5b96b66a072b0832dd9b1f) (k 6 11 0x11e55a474315663cac455a6639aab312b42db26498e66afcdd14a6a93a2a5154b49d4ad436395a2430b2424ecf515699231b47b3759acb))))))
(br 132
(br 129
(br 110 (k 4 6 0xc758ca798e59b265f15) (br 107 (k 5 8 0x48c94a32b5a5a2ee461ecbb9badc96a424857645546d5) (br 104 (k 5 11 0x5c44a53d97a3290a46df0df94d0cb70cd2c65297a46ad22ad5) (br 83 (k 4 7 0x56c4bd4328d9a5e92936592ad) (k 6 15 0x6995f43ada5a52a7e91a5ecd3544a66e4dadc6cb2436547334d59bab6bb12f22a94b7cb76397a17f1eca563a6f2f5d89793790927475444dd3f5d92fa3941544ea4fc55aa455292dd432b592b3)))))
(br 105 (br 107 (k 6 11 0x4a69a90a5ab5a5f4b41c534b34565e2972f4f52983859d4d9641ec71f12f5163e94d6c649b25e91a25f1f4a55b23) (br 104 (k 5 9 0x107252892529ea4caa9294654528aaaa529ec7d5a4fac44f99315) (k 8 15 0x23c97a6e1929b9196ed924c4dac425d36bb29664a7a669371c483143b4d249556e5e1372356d431b47bba95b52543b094b5042f9069bcb5aa1b2cfd2d695169b1f087918ad14a24646bb03aab4b7286467f8faa224d5b9e82b4a924646932ee525451f5dc50cc78f8eea8a5323588b1a0c5293649952bb32494a968fa7e2acb2aaa5a466492f515374f53514d5165e326822834b50e7b1f26ea0a872956c1c255211965b9224f95ab18f828c4947d5ab13267a15aaaac6524ed5548c9f3262a10ea52a4a127c90ad2d509197962ad12191b7d76b3))) (br 145 (br 81 (k 7 13 0x9135c6596e6faec2557e83aa26bb6425535b18a720d831aefe31c63a545895e5b9feaa14e9527585555926b977291666b8fe498c755d3f52e5e31cd7a683b9365f926a92ed5731d4b6587f2c683244dd1525fb5daa18e5db2dbf15) (br 101 (k 7 15 0x19256aa43362a336533f083525222fd6fb488fcbe8a9096b2b6a0a776f455514a73e51521c98b359d5345551c3953243671698fa52b0a43a322a94dfd5ba59499faec52eb633521948bd2eccd8ab7c8aa3e47eaa0aac4c7ec62c24dd6d514a44ed491f93b2ac7d76c7) (k 6 12 0x649aac72bc8a95adf09d2fcd733466ab42bc8b56b65159791f35c6ba6c22cd63d99a90a9cb7a3ea89aebf05b979621b97e63a42b36a854b5ca15b86ca6ea718e90acdbebb))) (br 161 (k 4 10 0x2329796327c910fc752c4669ae3ec7252df) (k 7 15 0x51c54528c75193a5f97a31d2128daab329a59ab4b70cd5893a35820c9f54c554d3f8cd2b54e2aa832cca31623fd8c9f638c9acd514a53d252a323f4d2c631d9351a7b155d829d4666aaa63c548a8c2bb5467e4a5354549fcb422cbb3362b2f093548e65dc7e9647c8b37c23f63638fec3aae9fceeb62a34b11548552a8a8c4554d5bd2154676297155466eada7e29d66bb14b56c5f2cd771f37ea6cb)))))
(br 129
(br 86
(k 8 15 0x62c6462a441fca33a848d570a35d2a4298a27b194d5235c52f52511a294d37d434d52f44c6fa5eaaca6ea9d2ea9a90a6a8d35d869c2cbba2aa422c45a15359497662894d0ca72af37445134aeb64ad134bd4a14394a8a9aa76a72872b14f2f9f885cdd2b14697a9e46cd25e9890a6a92b35d134592f44c4da56bb27ca325688b5caba78c92dcc50cd44d8b1129262cbc5192f435389fca53722451d379f8ce45cc49bcbc5596e419372b11251c4c56d3753a57236f84d9be539af2344c9ea8b2b17662cc532d90bb3149fb34b1a38c52d2cd2a491b0a9d9e93750cd550495b7e160da628fedf2ca6bd06532d)
(br 151
(br 110 (k 5 9 0xcd2ad2b19a2f4af2cd93150cda38489725eaacb3b1a56b114731d32c5) (br 104 (k 6 12 0x4292e4ec85452a4cd12e6390a485224e99ac51314fcd5a3ac44ba9a4e95266ca44fd9a54cf4a0883b186a9179b16663dad7b52e8e2cd4faa8bd2dd9315) (k 7 15 0x4a4d91b2df13a9922a949626996e5c853d46a09154cb1d765e8bb57453d2b4dd7721121505914dd77156a84b69e4ca8315147112dd2964acc1524aa64a32dd666c99aa71765991e26e4556695aed6f13b3d3345db653212d53d374ac592cd324dd6ebb23c3b92acd2bd4e4ac0f235a9ca12e4a52bc956494353cc72968e29cb7296569b2c695acdbec5)))
(br 111
(br 89 (k 6 13 0x9ea26a7cad472458e5e9a69d095a46af25e424ad633c92b27d3a2554548522c5137aaa7ea3889b14c74893f152424f92148946a7) (br 98 (k 7 15 0x16e578a548d4f2b121516563354e4fc2c649064aa42899224fb1a086af2dca713aa5958959e513b8a6c10d4e4b92b5784aabca74d98e6b256858cda56a7284a52dd367310b27b5b61d5f95aae29cc7a7a2629e6e26ec924429ca52de9ab0cad367b1472c69127d4e638bda8b474849127d5e26d6e93) (k 6 12 0x1210a2a0c59538a7559a6bd14e4d8a557b248595652a2ac70c98aadc25691b1cc934ca351d3a27495cb521858c95390b12e90a629b1066b2562b698cad23419eca313f4aaadb2b9)))
(br 106 (br 104 (k 5 9 0x5894a579164892f21454589222c50b909212c656a9) (br 98 (k 5 8 0x166991844ed2d5ae42484909867abb1765bb64af) (br 110 (k 3 4 0x2e4af31d15) (br 107 (k 6 15 0x25aa9456b22a56255e7a12d4f533754454d1f48b0fa5cd74abd0642bb0fabd2dc12290a32991f5765ba2aa3) (k 6 13 0x50426d7699176276a38b995a6ebb12b5da4e422a84ae42bb56cda29f2b16b4ccb61627cada6e2f4aabb8a8194debb1765ba2c1957628cea4aa6552b3))))) (br 136 (k 7 15 0xbb25c8f26c62acc59b5cdd1765493a698b76c9ba669f4294c92e616166adb257650852952bb255ae6e99a6c86ccad37464485762ac9f2ecb766cb46c97696cc58a99172528a92549d64846ae495324b76c89f92e98b64bb629ba15e9f9ec4aa942458a57b74a366a9c4a4bb648bb6b99a6ea2c5499a0c55568f2b4dd3d90a32a2a62d1) (br 91 (k 7 15 0x465ae5097259a6452d136ba2c66b4435cc732682366ba5084a94ad7538c72ec9ea428992aa76289592e649aec529da34d12b2acbb4c91615eabb14cd2c5a22769bb5c9e93a4ab14d153dfc2ecd7284b32e532458d73155d539a37512344d2b6b98a6893d52d3f48513abdac2cd575e9a24ac9529cd12c58a66d846c94e29d8a12653cad134a5a343) (k 4 8 0x1bac733429cb39692d98a26c936529)))))))
(br 138
(br 105
(k 7 15 0x5548f324bb23e234bd2a5764fb5464adc5e94adf054aec755549f276831926ad7516152bb3245d9938b14d9da3e97ac285a0e8213ebd1235da94b32adbecb035a628b658a52acb36fa8459a9664c1c32e7685a262eaa6c65895a529aa94d37ccb2dca90a929487659be9d648a6ac241b2caf37d3ed115d53d412836114c58926d15b8529b24eadcb1325465848b2c24192b41658459219fa168fd2e0ed7)
(br 137
(br 111 (k 5 9 0xc92449f65af4b70916584eb24a131ca50ce529929f4db14505374889b4f8cb2f6aab3) (br 108 (k 4 9 0x14f29d464796ea5afcc514b31d7ed5) (k 7 15 0x3545b94e6a8b4daca74a497af6abd0596a325c9aa5aac951bc8d528ca5aae8fb2d3e55c68a822c9164ec9d4852f24532aca52cb2baa0a9ea30a9566ea4c53d4ed2f4d516d5a3855d6651adf2f534bf12f4b52127d32aca52cbaa8b753592c7)))
(br 133
(br 111 (k 5 9 0x13d146c1aa6a7cfca98cbb9ab6a7cc464ca42a6b1d1d972d09fae6bd31cbb65a9f23) (k 6 15 0x51c22dae4dd7e2658a2fd4ebb1375fb64cd1479f93113f4dd314a4fa2c98b5d2624fd374cdaca3a469b9379fd0448ec64dd199fa9d764b53b2775756ca3aaaadcfd2363b2c0ab9fc849bca59b07))
(br 145
(br 101 (br 99 (k 5 9 0x5a5291be832bab9a44b9899b59571333fc48aa264c556eba2b75d155293e95d459bebb) (k 7 15 0xa320c2fd525983ea0cc5a087f55c5493da354cd198c26eaf872ba35d2cb39522a66f3f12d378be9facd320aaaba7f891acbfab75d458aee1c7f52d3f53aec086a3284a529d7a5549d26a9159845c64b4af2aca3264cf44599576df)) (k 7 14 0x26ca531d2d1069b94ebf12f53adcd7022d4f52d8e5dcbd7e14ebb505aea323ead86a52d62a65765bacc8f16613fa7889ae8a9a08fa45acc4dd669b1665199aa7137979418c94ebf5d87d504a76bb54638bdb1aaa25e5167a9098eb318aa75d946df))
(br 111 (k 0 0 0x0) (br 93 (br 101 (br 169 (k 5 11 0x5cd1f2e73f262a8cdc27f2f5cd31bca9ad1aae4c6ba262aed5e833b) (br 157 (br 83 (k 3 4 0x4f4bf2cca3) (k 6 15 0x8c97ea358c8309f46acc98e8dd7243c12d77f179b1a973d11959b8258e7b870834d97e9ed74275462584fd8e7b41163469661aebfd5c5aeaeaee0d6352e7a8b)) (k 5 9 0x265419fdccb385ec19ae5fe5ea324caead653cdd1f))) (k 7 12 0x634fcc72fc26d1a4fd2d6298eb303f14d66106995f8bf4588b6b9535fc7320d6b2cd4ed50c531c44952d5598e631d0606b4f5665097e99b99ec106995f94e6ba14639aa4bd4118e835f94e29daea31aeb7)) (k 6 12 0x17327d4712624e8eb9d2c2969954ed62af3ba094ea30bfadec9ae68328ca3922b39d8b352e3e27d6b9f859ceeb6c7)))))))
(br 144
(br 105 (k 7 14 0x1533d5da3e85b54b7444df176ae897951a6a949523ed5a090b4a5becb2162ce464da970705daaad528cc92dd07a795529a85b24548ea4eaee82216bb4a5beb914a88845c1ca32de9e14a4ab2c91a7ea5c1d2fa0b5c32d1141e3e2954d5d5551d4df27f1185841ec6c6d94d75565232d2f2dd62d1) (br 108 (k 6 14 0x9892ed52dd3f1294dc835f94e252bf6489b18aa72321aa628f651de65ebf5d9af2313f6a96e889234fdbf2b1314be566faac579565e8a32bd1141d7e20edf5c9af0b0c76a92e6fa2313) (br 111 (br 133 (k 6 11 0xbd24cab17663956b91365798e49956d113f5398e52895d4d73578a731caf4984193ea75db1498b469ea5a176834b6562a2bac1ca8cc54da9aae4ad5789957918c92ed674ae7ecb) (br 137 (k 5 10 0x4ac5365641922bf99259b1427d8aaaa4c64aab29) (br 145 (k 4 7 0x1aa5e99265aec4fd515d8b395992c52ab29) (k 7 15 0x20e9319329d76176a54a5968382e54b4714a5ad514c952d513f52b2cbd09926c9f5d8da5455e48b145dcf529152a759848acc65862d44af4189eaa2a2adb3f2bd66bbb9cac294a75358a14aa5b1493262a6a7ebb658c9936bb29d6753)))) (br 93 (k 7 15 0x13b58d1f4bd3f12f47c5f65d2cb1a972b27a95c8c48ca3b589da6aae5ba23a313f52e568593d91e549da969792f91a575d0428de3ec8c4e8fab3246aba5ea5659464ac8347daa5bd044ad4b253236597e8b256b1a9691d3c1195046552b55115f94e5a5492233f0994667aa8a5297c8d96cd) (k 8 15 0x246cb42cab1969196e4988b24d573f2269721616285cfd6941d2948cbd29d9629d292249355d7ea314a9f8c59889147d290914c8dec559865dcd6314d4fd3165a4c444d5aeb4a2df0232d112dcd554a7eb39584fd3155d26cb4eca3a59571694c54d52966cb1665dcb39e8b395a5b1126262a3ed5898abac432ec62d6cb95b1455cc565aeb294be462c4bd3149b2a4b31234fd224f923247634fe56cb0aba7e48932a52cd2365a8c336f24fda258d5752eba2fd171185b1c2dd233565685822e0eab9ab0b48c85a8d9aaf)))))
(br 108 (k 8 14 0x1294442ae872b26e4ad734dd7685c8c69a2697a221ab2322444b34ad12b5da1689b14d74c8bf26cad22669d3c5d97e65594fa1571347c44e622de46bf2628f11356a6c4fe5ed7458b7445312b4ba91765043ab5162b532d525e5b93ad70fab902b57689b552f4cb16ba0a3334bf5d8c3abaa7aee5f234454327e91cacab143a5c4d4e17266a570b056cc5464d98f1304d626a32bd5a5da57230ad4ac9391849ab49b4acc989a9c95a465db15bf2d) (br 111 (br 162 (k 7 14 0x2c64f566a1cad1154cd30bb4ae7b231962ab4348e5688a630b0a5b2d4f4dd2b23c9b9ea8e27e98aa628d3d33686cb23c9b4ae1642d232dcbd2ec91a62528f6cb53895a46a8a1d2f3358a12b6597a69cf547315672d) (br 150 (br 98 (k 6 9 0x2ae63d0c53937132272b48c988f69197a5394acb0c7958a791a5e35aec27426e7ac79592b31e26b3) (k 7 15 0x129a5916ad4acab26c9351c14ac93549333451ae62650cc947a5650d2b324c74dc2c2e6569baec85a562de260a33a8fead295925a52b2ad9aa715515648d765692653a9448d77319e8855556508556cc495a261769fae4c9524a655a96160a4cf4793361653a942155a52cc68e2aea1a7f2394b2c44d532f52331d2b256bb24e7a5382eca79ecae8e44cd331cbb48e52b3)) (k 6 9 0x21729166a192263cac9ea8294c8cb494394929256162ed0b918b350d2395aa49894b4f656a3aab5124695a8e4992b12b65c8e1615acb24cab196a353853b2d8acd))) (k 8 14 0xbb2bc2ee4647ca493ea0aed4abf23c528a1c2d2b44cab2ed5aa722688a560bf29d474355e16dd222978eec52ae6e8f652891aaa9b91151e567f9f85116254b744ca954614ea0a947b1329495155d294597b235db2c54ad28596123e9ecbcb70cd52e3e9ea534323ed50b8957434be3e859f6822469db2c9db5ccbb06b78fe58c4d5142c97c7d162a5692ca6ad042cb41659ab0b1064d93d59a6ebb16635d7685a2c45d46d616f434bcd50678f9268f13d979aa9b15aaa9925d8a63eae4d7a7b4c6aa5e88845a947b33ec4a82aec8d9614165a230b47dba132cb4458a1934153c9b2e5a6c7)))))))))
(br 132
(br 131
(br 105 (br 108 (k 3 4 0x8c8ad9eaf515) (br 138 (br 89 (k 3 5 0x16b32cea4e56353) (br 154 (k 3 5 0x266a3b44d71af3d) (k 5 15 0x8cce4d1a36555515151947d372db2fa9b1ec28abbd92fb3b448dd74d7))) (k 6 14 0x2b53d2c412e9cace909fe3e243474a490a6a4a96b3d12a50a928c91f4dd334bc95465294867b4558af48f8ad58b34569662b666d5))) (k 7 14 0xcd3744557a6096a6a8bd2d53528d5a28d7e17b1547c9d6e92668c6c345214f56a5e97e608bf345ba2c59aab035e462a63e90b54aa97a68a6b154f666b32a294921153484c6399271fa591f91868a7a5ec54ad27a5fb74d511f36aae4a53f4d642cd8d86694e9dcf454a6a59c549f9669aa432948d4613e2ce32aac551f60891ca49ca52345554f55b9dc55becb))
(br 143
(br 144 (k 5 8 0xa6966cb06bc669aaa8cb68b548c8bb176b4cf59614ba6982cbaa875555a2cd032ea6d38ca7b2d) (br 104 (br 102 (k 5 12 0x14b54cc71cc8a8b5a6b4d43286934cd2329a6e9478ac6c56aaabdc2c69a36ab) (br 105 (k 4 6 0x12b4954c4e57ac692f59e9a192a3d4e7b15) (br 90 (k 3 4 0x11b48d0b16767) (k 6 15 0x48d0b639674d14e49a6691a1659b74970b36ea7431d4b65a176517e559625ba23552a6b3cf49eab46592655a664cd6632e460938db2cc72cd23b3c54bd)))) (k 8 15 0x1ae96a8b1917717ca5515973d0d52951996a8a9eab465b7432d9a6a83565aa28a55367acb5e850c75569129ea9abd2542a576d56b85fc6c9348ccb335bb4902849559545a48bbd4ca5515699eaf59646dbb67099aaaad2d65a216bb6aa2a1a72d24f15176d56597e275272d4976e896a2a6ab2cddb3acc55a6691850e5a9ed8c8ca2a910cd4f56e55963551415152d8c9159eaed391552eea77b12d8c9bb710cda69baa2a5a3767b49659194e5154b53d13a49923b3a16dd598bb2230b13d49c6c364b12aa891f4956a8a3a25ba32d7b491bab0a328d9454b4bda4dc57ec7)))
(br 140
(br 110 (k 7 13 0xc72bcb340c9f8bd2bccd31cd1919562fcd78d835d46baa7b391825798ed546e07152069ea9c6b9158196646e76a193953d1c66ace5f832d46c131cbf3365a2fccd31e461ae6a93a64c0ccd34460cfe6f0b) (k 8 15 0x14ac74844d89aabb151156393ebb519264d5492f6b71b26a9e95ab30bd6cd0c6685db1c9aaccbd8ac8c4e4bd3558e176d54f6922fe8da9e91b56430b1355765e5f8a15559a2f45d98ed517a90aba484bd96b361611269939638895daf427cbb9a98e5ea42cd9e895274c125a9e92d5153d4e6a64b539b8af42ed7f27c50a9e59ce4a6a7355a9b1c59aba9bab6b9b6e4c88daecc7c589527eab3f0b3b19752cd762b71b4f92f5d673358ab2c2b4855894e2068d9a73d1968da0691ac59a2462b54a3a90aaab3616273031be9cb4d0b1232cdbe4e58e4e5a6cb1a631cd3659569dcbc5e8d331ccd65ace5fc6e2a14d57aca6fc2c40d5e2958e4fc55aad127a6ca162eca714340d239ab650b1764e9b33d5e84fd7b230a32c5825ec0d0b3448d8a828e0640cbd8d9a265c549bc2daad7))
(br 110
(br 161
(k 5 11 0x1234bd274a4334d7819964e63653a6697865cfe522069fa764f3d)
(br 164 (k 5 8 0x48c6baab0b4452f4b54709d2fd3335e362ca9d93a5b3d) (br 167 (k 5 7 0x4bd3b32d0b4a44566629e5e40d534fd3391a5337) (br 170 (k 4 7 0x49d334a4599a2273154b51149e0737) (br 158 (k 5 10 0x42c65c9d2f1973b0a928cbd31d9624d7e6bc6c6bccc4e4ad978bd96a4e8d9af03) (br 148 (k 4 5 0x96a6685cfc659669da175d) (br 163 (k 4 8 0x59cbe2a99ab7034ed0b) (br 153 (k 4 5 0xa0a7f155141af034fe232d) (k 6 15 0x12f4db16ad95703156af0d54d99b3f52c3549f81cec91a96cb2069fc2d1149ca993f166aba7f1149e169d9972d)))))))))
(k 6 13 0x15ba6a4660996a1a5e8892f90cd4949b2a3a16444899e93a5ea42a4cb44d4cb42d2f4ce7a1114aa7b03576aa2d52f2f49d68c544cd5b5464696a428a9a2d5)))))
(br 138
(br 131
(br 105 (k 8 15 0xfa6faf4a98b1d1c831664289a2d3f0b3b6f4b4ccbfa7a9590889a672198a3227a98af5199fb5c8cad24f5196ba73350b1275ae9885b9625e91a4eb5c6ba6d12242d73252aa90459bebd265960b59ea628cb5d399aa844fed655af64f531aea6a1969bc65390df65a0cc9a98b5cf4a119753b193d12ab08ea9e942aeccc2f4b564a733f2eab096337858a3a3298c844c643672844f68e9ca6241cd626b3156599523c9111846b992953684aabcb1428c92cc5b95285a684aadc52ac4b33e8930ea499f55d5356a14a4a9fc43134571845095e324615292a751354c4f2428da8912e2252ab15e9194a455997470cb2dcfe4b89758897258bd294a92d4af23ceb39167579164799646d6e83668994a4a907d5890b5997a8312f4de8f7f1266590b4cd2141ce43e9275516a54966d71375796a65b253ad1) (br 101 (k 7 14 0xa71ccab09fbcac61d4e6cd060d2c732a6a77310c398736094c9316651d130bd989bac1a5a2c4d47d5856d4a895468955e93a44d3b8c9356e852cd6a3d3ca766a8c5497a0752acb1276729da7e94b459b1b0d14866e4e66a2633f3444f68e9ccd6764e46493f314ed3f4d547a9ab61a3311a3292629ca7a28c939f93955e272185844d3eb1304ab13da990689956bd14a4192655b4636df) (br 141 (k 6 12 0x17e499aa17add4c4ab6084dad58a669bf35098942b55ad3337d7a62d4c62864a8c9b6bcfc6f89cc4d33334df5585f92e5b95e55ad526d1) (br 137 (br 111 (k 5 8 0x262d1182930b56888b5e9aa5c55558d8ab319259a6ca3) (k 7 15 0x2a69095268acc9326cab0d135c4c5a3210a7284bf54e726bcd5162428b2acbd60d2c2fd2613ac7b44dd31556598b35eaf635d399a851e6262c853560ccc2cd82649ae2628c956c1908b0a32c19aa8c539330d1316434b2673559d5612a8cc8546cd163284d751829cc935e62a0a7a62c8537a5853a7a62c8666d9)) (k 8 15 0x4e563465290c13254e509baa319a6fa0cab26d670cd5e9926a853a4cbd2ad8a6ecfc4c67ea907d254ab4659a6a86493f312ad823265195ea3cc44cd4766cf5195f8bf4d8ab2bd8a305af2115b45893578af19d7e6b858ccc935589320c55a2dbe4cc99906ab66b449fa6e2ac8b0bd5766262a6ac199860c2d73518915ac4aa6e11b31465372f5830b578356626297f68d8d5ac2c5b27241a2c9ba98b5b18a32bc5f8236b21f6633f2db533153560cce761ec12a9f629a26aa7b3b2adbeb3)))))
(br 137
(br 89
(br 111 (k 7 15 0x1694a51925ad08fa3691a5a97a998b697ad15544697b192a665cf46595355c6b55676ada67313a84591ebd3048d2329ea7436ad4973908b32e73630ee0dab699b065396f4cca70da4bd6cb618a4ea6b332673b1824ed6ca724cf613ac53044eb44d6274a3659369f23226d8d4644e936a8d55636294213a5a9f44ea4da2911a613b3927c4e94263d558b3589128cf62756334cc72455562d1683) (br 105 (k 7 13 0x26b2f32c2253ed54e4909927115d40d3597a9a4f4b5b0a543274f58d474de4223cb781836aeb4f9a8bdaec64505332d66a2de06a11414cd6244cc407d5447e39ce54d27d3a1d4c913a9f6596e5e96ad1) (br 99 (k 7 15 0x276aa992ae94aaacb25244adc94af254912c1121276d2a091254b54544c125c8d5889695260b2d2616a6acc428e98b046d4c86d4d53a5ab745a9294eb44a13ace42748d29495315963148946495608a1518a5255395ba444ecab22e5e4e5465b84c9465ba2d2d6aa0c1c4554b4ea44a9a374b560845a556ec9) (br 129 (k 7 15 0x3d9225bb445bb5cc923c4849155e321f49922d5709fb0a9f336e85ed5d2198853a458ac113131582344a124daab50776e94298a7a8c9624494e2dc8f1d84b94e4f896c1324d60de571aca73d86adbc53eec99eacabe2d1635536a3) (k 6 9 0x10ba98b190b04d10ea8594e0f719374464892fea62c6435760a8c608c19084bdbac19a89d27da333)))))
(br 104
(br 111 (k 7 12 0x11b5b8a74598f0316a5883ed6c6b5b8b79e48b3549d53a6c27d6e2dec69c94e13e53d8d395a8539649f58d5f58a4c2f67226e99906bd2953e6484f992950fa35b34a55b899a7c9d5a9392d4c94db4c13b3927d6243c9127d7acb) (k 8 15 0x31c9326c9f534a525e13a49ce58e3353dab84ece495a6aacc9314a7152bf04aaacc52c58e0eeab27d9a698912a57e2d4b125c6495262962c70a92d5a645b5c5a952bf428c512654956bf3dc6c4b98e29aa9334974586392e5ace453a4453b5d562361ae72cd13e334859cb1c5343bb19339cad4d74993359d3b3255f1315b4bd5461ea79932f0a966a7a5a9855ece49c84a9f4576b8d6649534d69893244a53149cad536b728e1569116d578d8b12a4b73f89d2948b126b12acba975a3979464da4ca4445aa2ba932428a96e93b390a52549dba89d4ca7d8e274dd14e6393e5bb361e04ea2d625297a19d574721c4e9333916ec909dba9329f69b2c2729b42d0324c8313e54d4d9ca8f1b1542646d5894a5ba2c4e5624d91254a758e17e53a4d030c72dcdaaf9224fa6d6ad5))
(br 110
(br 129
(k 6 12 0x49946a93148dad41ad46c104cb1cc52f4c1244b5978639825ea44b58d851b1c99b0672ab0ac9418ca72c12a4b13254630526d7)
(br 94
(k 5 12 0x44b1ca91964f92e5b9565554763a1f5d0893158f4f2ba6f2173314685956b5)
(br 99 (br 154 (k 5 7 0x1aaa31aab714fb0b2c87cbc4ce8f1b14b56c83a0a6625e9f39) (br 174 (k 5 8 0x98929bfb1a9f1794a5825b96b5516b0f04caacb52a53b47) (br 153 (k 0 0 0x0) (br 184 (br 167 (k 2 3 0x12f4f539) (br 181 (k 3 7 0x4d946b7314a12a4ab) (k 6 15 0x16721641941499563704990651956374cec5bf15764d1b5ee83a30c9a0e5449957871465094c2dcc12a4969836719e827d1bc505875b9425f9568b))) (k 7 11 0x29e3796a4e50f324dbad153abac297a36950de3ea9e5aaa44bd474e6d64be9e4e52f46e8226d1b22d0b2ad6b992729e955a08932ad6aa7e3caa9395549c992aaa8f67a089b28ca92aed651d53a795326d0b2ad6b851396355532682b58cba789cadcbf2851642d6b7b))))) (k 5 8 0x23699aa4519965b865b5d3954b050f152b52664ccc56096a9f))))
(br 107
(k 7 11 0x18a60b648595d25da66a91929d8265af4575414cda65189ccd56a9f2624d43566ab59eaa44c4c56093da69964c5199c8c52d4a96ac844f5192334d0f761233395b8ab913311f453c64c56095d1bc60d0436b16b5316361465acf519315ab03)
(br 95
(k 7 14 0x5744dad4659824f4cd4b6821398da5a60d04fa2829b1cc9320f0e5051618b7b61e9e24d6a2628c98a9f14665a175551ebac711e508549824fd04b58d94d246964f4c59985fd338da7c464e24c74aa6d1d8e334bd46673351312ad19314cd60931464c56a9576593d464c5a68a331d3316a60cc453a8263c667321)
(br 101
(br 99
(br 156 (k 4 6 0x17a4cd8450aab1914fa9cf45e9bf31) (br 135 (k 4 9 0x12f4a52d48d4f52d3b2768c94798c84a09bf35) (br 72 (k 4 9 0x13e4db26bcb14a15845093baab26a3c64a9) (br 58 (k 4 6 0x4cb1aa3cc4a3cf45e532b4a5355) (br 170 (k 3 5 0x5ed4b629314b5329f) (br 163 (k 5 9 0x20d04991336b53c98e4c50a624caa4aea323792c98a8259) (br 198 (k 3 3 0x2326d232c5) (k 7 15 0x1536f8de3eb15a15d48fa64629649dace9aa368f89347d6fa5931ab8a5cd51fa7dc44b5411aed66ff4c466768f9855cd3d586964f5614669fc52ba9d921b593b6fedc54d4f6f86d5d5161828d9be37b168247d33a92d64edbf9b))))))))
(k 7 13 0x315754f94adf2446fa748ca8cc10a162c36aea9f8c8df988519be9f9e852b7cc1628c152d1b34c519751b4c5ac922df4acd48d860a8d5746d7a4e45653e649229caf5bf532629eaa41acbcb4cdf2a6a3d563252d57132aeb4c4657adf9889f34cc937e7a17a4fb7c9d3058b21))
(k 7 13 0x2369f364b123ca52dc5ba9c8192a236df4853e27c4f92287adc4fa1ea3ad58e5e84de069ab7c81cbcd52f54e9b09f4d89f13e83539ed0b12223658b7c9d294c126a60ad53e136a5ade4255cb130435adc4d8d685b7c6f96aa39231b6384ab7cc13554e9318e55e1e31c8d18f57608c72f65e2ce9f20cc72f636ab)))))))
(br 143
(br 144 (k 7 11 0xa7b14d74f53109e92aaaa2cc1a584c6a662a9f4b312a3a9f635d89c976b354c506a74b63b2ca7a62a09114e5a209fa695f9cb4495a58c129eb1b2d116bb4c305111773d3558a989a24f5314452f345a733) (br 104 (k 7 14 0x6396e9354c63aac6386aad567330d563c8ca5a9eada6a27d47556a659a46cb0755e8bd4e9351e4515339caf42a6229ca36b59e865cf49d358cb1fd370fe36a8a99af485534b516a5e9926ba765e2146d2d49d07f1b54565af5621336493e6bc6c991336129ab0b2c649af2f4ab4ca989f4e5a69a8d39d953272d38da66918d34cd56cd) (br 154 (k 6 10 0x30646bb2accb49c5589f31d41629ba6b95365c6c599ba2ac936ba469c84f9665eb1577332622dd119e9312a691d0596d3) (k 7 15 0x2ecbf05fc8d76b334c53da653ca75eb2c65966a9266a599a8db7454d4120c2eea64996ac58d96d56cadafe662fe4655862b0f234cd66699534c42ec44b1b712c347556a691d0431ab8d06a691e54a0e1c2fe2fb3ea3a65930ce9654c5591dac25ed3a9a46a5d3d9648d3b4cd1b2adbac7))))
(br 140
(br 107 (k 7 15 0x5397a37916c3ad6a0aec28d575993d57452a7a46acc6d5d8bb5ec8c2f48b5d93ed90a6c85359d93b5eb4c2ae1ac8582598bb43dab0b17b1b146438c128c9badeba1c4dd4dc5fd6d1353714c8b5db545ad8245a8e9e1aa8313a9ecdc2c49f60b768229a4e946b714630b054f0316ed1) (br 95 (k 7 11 0x31c2cc6bbda76a318e9b06aa2c51a7e42282d5182c5598b348ca363aecab0bd5188948d8e27d76cb242305375789c997215d86596651ced2363c2c5d98a498a3992c72bc3158e45aeeba246c714756da365d8f530a39aa7e825e850b2d672ac27d3949aa691b1c63abda31b) (br 101 (br 141 (k 6 10 0x51cb9b173f0b892a995758e142c745d4c2c4bb305160ce4dac4ab2edbf35176315312858b4fdbebd14a11eb12acb7669222ad3a2dd8e2849f2c4c72adbed1) (br 133 (br 104 (k 5 8 0x55966d32455719b0f13e499366494e3349527556df166c7) (k 6 15 0x28d3731e9f94f5fd6f5ad6355cb1d1cb1cfd3f211dc5d94f532722655d1824ec854129d76254d5275a6b3141a9a7e48eba6fb1c87a7e62851a4721316adcfdbebd)) (k 8 14 0x51e4296dad4d585392ba31e9e2dda32f0d1b9ab7270b368cdc53d4634c9898a41a7c69ac68b90921116588debb13adf242c15986998a9fd3c6286d3167edf18aa75e8b8af74f0b334d47a7a2cad8cd4f6434109559b7d8e31cdd4dc9b08b639a626259a2c535dd3ca6aae9cd045da9ea64fc5565e9ca9ad316259b1c484ab69ac659b7da228f4d4e5573424292a668952b931db855dcd31ba98adf09f5374262931baa72a718e698b36fb466b3b09520cc929cb7314bb908234de4594e4eaec6293adf12a64b4d6634cc11769caba908a39fb7d531274fcd6254ddaea2c62a72a75e9274e44e9625392659b7c9cb4da21265d4c122ca3aaa442eb55285226709d4c9be45b2e5a5735769ebb4e58f23))) (k 8 15 0x8592a42d2308daddbea7963032f6b69b16e15e5b9575b0b72aeb6df17a589bed34db444f84db7c64adc6a982bb819568594d4e464922b73345e93b5bb4cab42da3370bd2769f5d9265583557abb9193713d4d8f64dd06df0ee55976c181885a1e9b89b5ce7624e46df2ac37d3981adcd54bda2a70aac8c911229d6f8d56386fa75a68584fc9d6fa44af354c158cc90a76aa764ed216f982a9aec244836f93727cc95b8bb6ac0c60c2d8ab317a64a726399a14f5ea8cc724629f675d6729b8b3abb049ba9e09f60acd4663b560616153966c131ccd85a36dd))))
(br 152
(br 110
(br 101 (k 5 10 0x22cbd2a4b34d477146abd3cbf1479fa5e272949d67651e168db1c858a342d8f0f) (br 141 (k 4 8 0x2fc13351952c75f91ec926a81982d7) (br 133 (k 6 11 0x17e6bad44cd7ec710fb084f8cf613266e28d372ae9e2f51e2c3036b8a3992c75fb04345322cab254a1e419aed5) (k 7 15 0x1833f4e49bd4cd11929cb1c5996a6286743caf15eabb24b5314c74c8a7a6e4dce49c8a74be9eabb24b531cd7518b5254c5324d728cc78895b0ab2cd5bb0cdcb0a76d713955e76ad8963d85196a99a9d1622d626293362d2655d3c55dcd8303))))
(br 101 (k 6 11 0x116bb5ad5b42d1b116a0b4c5594a12a6114a419b58e14ac74289531d528783ece56d1b55d43daa2c4a72cdbe54c832cca393e6494548672d30b1485394bda6a5c3d7ad1) (br 98 (k 5 11 0x40c446069aa4297ad4c104199287b7cb531e06558df3561617ec935e36d1) (br 95 (k 3 5 0x4d449a6659956d1) (br 89 (k 6 9 0x354b79fa433334c8892a5e982304bd5bc0d0b25e5798e1b5be37d6a08b3a9064fb7cb75e9674bcc737daad1) (br 83 (k 6 10 0x4cc4b53d88c0cab42c27a99b7d6a13935c3d5a92b3d81822dbe5a96f0326d7a08b6f96ebd25d56d1) (k 7 15 0x2163244b95eb71269da0637e16b516ebd356b69b1a6b58f6a58df55cd59d8834ed5699a173705a9429f22495699565d8bb2c4c12349e91aa12249ea560634d4f4cc6084aad5958dc0d7a1826aaf48896b03ae85e9113567ab52d35d5066a305394bcd590869a7ab70ab589034cceab525ebd355a2d7)))))))
(br 110 (br 167 (k 6 12 0x25e99a230348d0b32c99a7e65ce425e9cd5c3719ca78183d9aead94f0354ec642e9642d039fa6737) (br 170 (k 5 10 0x13735c3d9369d92f4e5119eaccab2ce505399bab66b92f4de2258583031234e58e9bb2d0b) (k 7 15 0x1393249f13927e069995685a9c4f9234ce7264acc5a8c751a665596635616bf083a38ea49d3e46e7264b2c3548f17ea34bcb7445395ab5c3d92f3342bca797a5a9b1938b2f2ae9a2999af4b22299d6c19d11a393e4b672ab8192f55d419d8adacca35ad3b2069b919715acb89a31132547182d7356164d491cfc4cd2cd149d9737))) (k 7 14 0x14b4cc35666ada973f2825a9b335141546aeb0a9a9c8b588c0c6aa229796434cd92d56e47a5e659aa6511181a7e998d332cd94be7a950b7444d5819615066aa10b72d49d304d58195665837a66bd1aa60c0d76c50b72d49d4460640cfe29a97add11275a6d1)))))))
(br 136
(br 110
(br 135 (k 5 10 0x11b2668da16c118b2d4e43358322d4b998b5304d7336168d8c165cac62ab695a369492d5761719) (br 129 (br 98 (k 6 10 0x1329d24444d2f599ae5389929c9f55b049e94eaf12b4b532998b78fe8324d4e09f17d134caad8e57b34336d29eaf2c4891ac8959af134bd72b5) (k 7 15 0x2b2b52648b2e42aa5594aa6ce58e2b56ad1334304b9344c95991313d5993e167431ed9349cad8e13a59cad3757896926b310645abcea3f9af3312b6395e6ba7a8926609599b0460b24d1988b5143285356692aa5cce56634a38c92b4cccd466b64aea22d4b32e4d79ea9c6a8a72ad752554b608b312a5ab04d52ad4612a9ecac4b53d59d0c9b638c12d4a331d9b0b)) (k 7 13 0x57cac4fa67350ab629463161622d96c711f304bf2cc892665ab16565182fccd95a3ec74dca38588fa648b19a9cb4597272665a88b274b52bccb26e564f462936859476b4d49893285d74a1a3e4e55d4ae260ef132fd3151a173326626d8a488c68f849c4d163da1626c914e556b5638858eacd0c72555656a744dabc99a3e55a1666ad5a31b)))
(br 102
(br 131 (k 5 11 0x116bf5161662c846897e629bf1328c519becb085b466690b4cd9) (br 104 (br 162 (k 4 6 0x129206a712953d3781b144e89d69853a95971f) (br 154 (k 5 10 0x13956c55a86458938d9a733242c51522ca32a511b4862669a5d3f) (br 174 (k 4 8 0x4ccbc90aceca54950c50eb656e573d27b19) (k 7 15 0x11f4652113a9ea94948c25389f94b2b9ea3eb51214f6564f6324acbf42d1f8d8536931b8982d5694fca595a6e8cd3606c51199e89ccf63f85017d2653a3eb561458e066345f8db169a18b2b32e7e34d2f7d11b29b3340e265363e87dd4c284858b2b4e543242c0a733d27a62a95374669a44cd34bdb4243732b4b4af23ca930332e9a0a916539a6c842b547a694b0389890a734d4cd5b25e3f65)))) (br 95 (k 5 12 0xa531d2149a5a539b31330463b142566a2648b63c648d952909831f) (k 7 15 0x14e29c995b95e12b3d94a60a9c9955c0c96a570b46c25a9bc0c9fa5b2b53aecc704ccfd3e539be4598e24263b1535574d509962a332d1be3fa5a90cf656cb0c14f656177332d6368591b65c7c0df2d4951c499a6982935b92e13e6f92e932554e29a60c0d2146c4ad3354521a6ab73d4b44f95a97558ab25c5f20d8e4b47b24296b059713))))
(br 106 (k 8 15 0xdf29cb5344a898a8f9b37d2fb9d19647c8968a0e9d21e6cdb49c9b2ad1829c9b24e4b5484fa0a78cb14cb21ed141d3a34cb517e62b655b350a4c2d354cda2555ae16199cd4d942e2683d741be8d8c9a2c69034655a4e8cb83abb4509d89a3e62854b44bf314bb2bc5dad63642c22656b3216b92ecc541d196f889a4298912b32e4bb47ccb465a644d3f46463a42bf0df909a7076c8485a32b2b71326ac29b31981cf44cc989726cb1490a073d8989ec0d1b4c4c529c95c3dae53c5c966df29e332d) (br 98 (br 150 (k 6 14 0xb2a16a3adb2152d3d1291564dad6068d881a6c2953e9aa4c9ab2c4bacdbe13a6088952966df2169ea6533166b52458e1329992241956c76cc4c59889966df264bf6396b2653d81c6444e06d7) (br 158 (k 6 12 0x37cbb5ac6c6fccd4504a53ea39326bc4d2b5aaa3030b332cbb6f86fa6668932612d51f638d781c848d895c7cc7465768986fa3719485514ac98c4e06d9) (k 7 15 0x6fa436928446d2113e41e454989a3e6894f3463283a741132fed2249737d13b8d5aa427d1134be06599a2ad1ae6593a46cd94863e5658d2b4bf8ca0f450639bf134eada568ad344b350d03a2d54233033452a4651f41eb2a597e41d3f9096752cbf0a5b06062d636a8c4caa8d15ab32b49b283c866b4d))) (k 7 14 0x256c2ae4ad4c4d92dc4e966d331c366265d96663afc1a6b91c5b228cbf4857625699a27034e52143d4ed71134f47f35e6649c9eb4e3e43d4ed113369a566fc1c1b35589863a07134ad3f9e8a72fcd90d9388cad7988aca5616a54c0d1b3667a97b5c22e5654966bf133609a6859b31321e4c94ea7b2d5b2d)))))
(br 140
(br 110
(br 129 (k 7 11 0x2ccaf2ba55a6ac12e4d133428c9c93ec74e8c766cf49e9622e4bd518a2a6aa34f672214954d582a71aa12b4a90b5d1ab2d6092b3458e2b4b155c53b051b31d9b0b0a731caf09929d2229c6b44d3e44e56b312b4c94eab60895aacd72be36c5) (k 7 15 0x3455d48d2b0ab5ae565e8304c994a161332b2458b5d0c52450b4f6babaa8a9cd0494a16d163862b1d5f1b22657a929592b42d8e1f4c547c22d5665cac4d65251c9112b55a64559f58a8f89132616c70ab31cbf2dc758f89d948cb25cab2bd622c4ad85b463618e68b2c8b12d8f94162cad2328e4ecd17a95a6a13665b150b3458e1a2cb12b659a30b31ca36695f0f))
(br 106
(br 104
(k 6 12 0x13518a8f8af2cd2b85c844ea724b99659d152718e528ce5e95a6b8c7588851669595a6ba758a5548518e6ba76170343c18b3d5350b3c93d2a8da42863cf5474d53a12162c0cb34f68adf)
(br 111
(br 131 (k 2 2 0x13f21) (br 98 (k 6 15 0x12b56c8da4ca742c4b4b1486064ad2d4863689a6c5e98e4faec55642515762762609b31e424a962b0a5f2b58c4ec0d43a39219eab6b3) (k 5 10 0x48448555589036c860a72b19a6adacd761a7032f49553616177214b4919465db667ab9)))
(br 83 (k 5 10 0x15e274bd47d0b48ccd5dc8456d0b5d9466699689c3c2429f21c4fafcb95da26d9) (br 160 (k 7 12 0xb92cd032aa46d551969d909352fd9a1af1b4ad03a2d1c2b66aa691b4ac5698ebb243135fa0ed91b2594d911b44ecb4d90b141a66ca7e3634e4295890b2c90b158e2572159c7c638b792ec73028f9724f996d3246c2aee42938b9366062925095b1b1972140d9b3d) (br 167 (br 62 (k 6 11 0x48d354f576668bb44d2b2cd8e41ccd69c853f06ccf5722ecc13658a2429d4e4a313b3d6bc0c629af0f) (br 76 (k 6 9 0x304cd13a18ec547e9a172bb27281b1c658bb4eb4e7a2fc9541d9b211ae62ab70f12b5d92b4856243c90b058ad6a3f2d) (k 7 15 0x4f4cd85a2695c84859af0f2572d04d96641aed8a4f5af030cb35e4287a0625abf6ca2c8790f5d8d99c8909629e946d72e60641d03668a444d2b90a5a2ecd7878c527ad734ca38185f9af2143d0336516371134ae429690b878d781887d1d3d42cd9459144858e69a7e4fe5a1b2c544cb9818639965db161e5305d996d33364235e1e968d728e0612a6399b2143d033651661))) (br 181 (k 7 15 0x15ab6865c85491fe5aa6866cb5124ed1c2ed039088995a83b4d1b4e99b3d095908d3598b981c2c40cb35db144857666c7c6597e1665fc852746d032be7a56d2b43cbf35d764fd2d4acaf2ecad2fd1b43d0321ed78584b6165d92344e56bf4fd036ca2c609a666ada0bb3063693afd0735d1634ccd3667a7d) (k 6 13 0x334c14ac6099b031966bc3c62a1618a4e566c725ca340caf34c839ae62a767a41d9a274c1336ab21)))))))
(br 102
(br 131
(k 6 13 0x13a62a166fad65e93231494a3e62d155d16262cd5a31b1a2ae9356fce4d90c547d9646d5691829d4657956659beab98b3d4fe1647d0b4f5a721)
(br 104 (br 154 (k 5 10 0x13f48e528f96215a9faad8b1b14f3923f211a70f) (k 8 15 0x4852a52c2d792749cc7c93ca44b9064f95a16e65c8481da5a552cf490a4e534b729cc7819274841ec5f25d3f8da434d55b1455c9498b4d8d9379f8cb34e4e10b29d5b4d1d49ea16a54fe0687dd4948a5242959edb4bc8a3c0d0b2ad8a0ab81a3693b165214a4a93e992b4abdd46554b399ed7448e4e909214e527a692b55d432de064bd549c85fb149d47cb18d893a433d29d2914a90a471f6584dd633d4a490a471f698b706f9566396f2ba6aeaab95b37d3fa1ca53d51c94a7a2b6c527f2995c6e0745)) (br 95 (k 7 13 0x31c48db265a1627d764e52f6390b57c846493e5769a45889314aea952363890a46995256b5068a4e44cad7452535d296565e84494a3158291d066b1b12131cbd1d535315122f862b1cbd29d4a4852b1dd832d15d56e369da469092d1264198ebb17649b14d99597b27) (br 86 (k 6 13 0x13224dbe24d4e29d5f031036f95f0b2261fca72949981aac958c153aec9692746d2d0a39b55d5268aaaa5a1b5499ecfd3e14e6fa7e6a49c8da4f2b47d2acb) (br 101 (br 99 (k 6 13 0x2553d14d4f5124a9474f6865142470a9ca1f4dbca6493a429c93943d21a2aea486da0dec550eba536aa3151f9a91b4867b4125a56e1f4f089589291ed56df) (br 94 (k 6 9 0x246bb47c8f93d4a51f9391f96a368b27a9489f28e16df13f6f9465d8b7c7e424fd0b2ed2956e1ea7) (k 7 15 0x46cdf4b494a4e6fa72224a58d91f9686294736a93455d56d28b5d55485a8f2d2baa4cf67e9f087d3c44a7a62d0487a9cdf4fcd49fad229c6fa6a6a9e8a78f8b12aabb2371f0e232cf51721085a530f959be4ae363151f90855d1d1b4a51f9a9214d67a95))) (k 7 11 0x4ac9594ac729cadad6539322bc91a9c16eb6936f93512c7b4b4a395f2b6084cadcaf8dc0c20dbe4b881a0ca75798e8dc2c294c2a79322147b1069953d8e264974fc23d32c14f88da64c15ad4f818c12552f25d4eab14e1036094a242c13da9d1f55d1b4f87d2652f47d8ebb))))))
(br 98
(br 150 (br 111 (k 6 11 0x29e9bc85134f429cb72c6062067f214d94f88340cb763a6c85a36930b14f5214f89b2c58e274b12b4a75eb2cb1926bb2422ecf258a8648606252ab9069d48479304c7898b5c84b144e56b3) (br 83 (k 5 10 0x97c85764b966c12bc07754e434d44d825ba8703226d9) (br 76 (k 5 10 0x95aed3f0b5aec9f61e423bc6d0f176a7a7b030bfd1cb7ae95d9ea3ec7) (br 181 (k 3 5 0x46c4f57703364af) (br 87 (k 0 0 0x0) (k 6 15 0x65b1c972ecd940c8d858a270320693acd8221444e9aa1a7a94a9eb74bc8992287b058e6c859a86abb04569831b4bf462174d55c60c6d2fc39f4819b261)))))) (k 8 14 0x2ed231476f8c2608852b4c125575a09a31b053b2cab2ed830f060d96bac6ab61826fd751b8991b2ac7558860d746095b4f29eea14f135d559b4c0c5da7e918df8d837c4e06d913a3e93b608cb6f55da39b228eb2a157a2268dd1e9a8fc8443d553253a1e885b7cd1324da4686f9a31b1316fa364cc0ece1414c8de68b1c65936858b342d2adf16e4c94e2f48d6fc0eb241c3463683a7442d036fa3683d7440e9e2dd075391fc890341d23bf8df43cb59bf3b2dd974d0b36f94e68af64237c57a4459b041be85306ba689b463af460ab56231c2ecad4c9a31b5fd141771b638ab2bd1b2ee4e55cc781850636bb32d072369f95e5d8f2df0bf8d941659136fb1e4204dc0d3adf1216fa06bb1322653a2e8dac718e79a29274bcad0932b5bf032ad13056a6d0744cbb6fc6db33d))
(br 150 (br 82 (k 6 10 0x40cb30c16b9725f83ea8695a26d9a7af43045da3ead53dae47cad65a2c87a066c95ea723e5792299) (br 78 (k 6 10 0x10b09eb7cca5ac95a929ab7ce253b2c1c4894588aae94ed7059d555d1d44ba15356f94eb928a47cd99aa5644d3d8184cabad312b65b7d66ad) (k 7 15 0x3651f1966b9b269cfc588d95fa272b0bb26dae64946252d758a269ec0c6495d698d3a78912bd326facc53a164a51f1a687d3c4c4b3595622b51228d764fcb31e4a394a7adf0794f5be519762ee1ea76594f1629ea166cb7ca75c90b47c2a90b5d18255966b1996a1a5681d3c819b2a76b97ebd))) (k 7 14 0x37ca78c73e8cb242b96f90f4acaf40d4e242cb5dd1c81a1e37c7d2fe37290a3539034fd2328dbe44c5be4297a9dae5fb644ee428dc7c4850f4a5a6485296fb445d8ca638a752a8a1628fb4caf29cdf31c6f94e6baee422728d92aa2a6adf13b46da257c9c6b9a3211456f96e6b947032ecc74e8a70fa6f90353ae42b51629555154fa23d2f53b5c93afdb33d))))))
(br 102
(br 104 (k 7 13 0x29a91b7ca6cbc2769a44a7f1b32d0f0ab6f94d65c2c2646b52a461f494a1767a6840d47a6c6cdf6291b5e5399ac4d371966981669ab5b2ca4a9a9ac6d2f52849cd3a6a6acb0d3a6a6b1b4bd1216ed315669c6d2f4bc7c5782356995ccd1b20d135591f6589d20da64ad1b48cc523669aae8a48c9cb4e6b07) (br 98 (k 7 14 0x1494a579264a2a52a6c2c96c6c65a3632d1b63a060a5449329342c94aac8d8da63b2e9a534df3666b130a6c6cdf32e273d0df40e2737176858c749d9629b4126a9ecccb58d860aeccb97c7c8d8a3ccc95c4d5707) (br 101 (k 6 10 0x11f23f4d29aa50a6a5f554dd079491385893a374d14b5541d358fa54aa90747daa9a8a68929faaa65155a6932b8a95354489f20d2b189a6a3683c7d2b3d) (k 6 15 0x14d4d62685a544a9124e6473d099a46d99e94b2554e0eaa3264a911f2c4594a4a94593aa72544aa261629e9227e4e9492652aa7559a707))))
(br 106
(br 104 (k 7 15 0x266b312b3167a99c4c26e5683a270b25699893895a6949aa9be9ccae16a78cb1973125c1c549958ea99ace3e0959ea6aa5099cad639e93d34a6ab348e26c71520b13167b69514aaa677706b9e98a49a17230b5858d642e8ea88b3308b549a665b9492647962d36562c47b3149d53627031969aa270f) (br 98 (k 7 14 0xbb1e5494cd0b28299c6c4ad764c6662ed4b49a3685b0413f3320c631b49ea04bd5da16d90936397e5389127427d4a5eb1d360f2c737d6713216899823049727567071764d93744e06d723e5253d4c45994a98c7d8e53a1ecb) (br 92 (k 6 13 0xc1131ae97ac2860df45889540db35d2f6aa42d1f5265a47d65a690b21658b4c91b6458c0e7b1313d4091f46d0b6089eaed2b44cb142e0687b5c58a1642db260819e7b475753569c1c8790a51952cb) (br 74 (k 6 13 0x42ca72767a9a8a4b4c9f3060e9890752469276aa8facc3049128ca70a34d58253b66260af85b660ebf0834ac9f9ea62266aa87b2c535355547960a1ed7) (br 62 (k 6 15 0xc105ea37316c98218e07aa08f2c74e96a0f503699bf3d59c4c2ce2687a9c6f9823056613685b657f071a61a47911f63a74a32ee7acb11b42d1f5d96ad7) (k 5 9 0x899ae65cb4bd4d453acb4d0c75f9973d10744d7ed9))))))
(br 98 (br 150 (br 143 (k 5 12 0x176c10bbb58b6b22a6a92bb2ad3d9993344cc7a0c6c4d9672f1762a36b4bd1b5058ecb) (k 7 15 0x64ea691b7c6fc3c9898227b536fc6c4a53355d8e26e066c8c755c31eaeb3608264852d53e2d58e9b1295253e41a1e9316a4daaa418c195acdbe13edf274c1364bf12e5f92b2450f25d3641b1cbd18258d8f0316aa0a66ab8d853a7cbd294b312342b1c95a449d12b6fa368795129c87d3ede4ac9185b0597132ae1dd5746d8265b5d2f)) (k 8 15 0x81a364bd1b65cac46d0395b5d371565988d5b46d4a4bd6f90b6cc1c6592e8da0f1f0d19890f5c5552f4b6a625ec6e262665e9a31b8f8a3b7cb52bc9d2f60f3523637d592256d182659bf55898df555a236662838b6c6d0b32ca734430e60c7c64982cb2c9415ace268cad4f16ab88ba47d926ccc507a2a934d06393ebb2ce3e898aecad4716a99926d940c9996aa0aec8fa26718d8c740d130a3c4d1f639ae4c52b44d0324db218e40c7d771b4c90349caf478d742c58cb7639b313ab8546aa64c4c46e2659cacbb6f94147c5051b8f89f89b1ca71534fe3689b7d9624ccb2f495acc91a26d92ae0f3d)) (br 150 (k 6 15 0x216a3cac7153d97311971f0c4aaa8965cf4197555253d89a3eb902b28932d34cb46e625ca7ad7196979466c95ebf11b5c9135f828aa6a770b5951f4ccb9988fb1b4bdae37cb705493eb98db5e7ab5) (k 8 15 0x37d1b5ca9ab6c4c12f6c9766d6ba8e51d13a68fb311bf3d11b5c91b4be629ec7c2e539698b94c5825fc1c94a6653a3e4ceda29e9a41d3a55cdf9eb4447e52bc9b251d1f2ec46dae89b666229a98a37134dd1f13169c1d7247c9d2c4aaa6e98b7d0f688b72fcb313361d4fa693312ab58d88da925ca62b79cb5c5797e23ed32bd6ed1166a30d38fa164e94653c8b5491b5d94ecb2464aaaa4accb29da259a6e32cb32a626df08b658b12ba891b5a65193a225355495e5a97e28cb935c2ddaed36cc1e7abd12a689371b268cc66b45))))))))))
  · exact (br 104
(br 143
(br 99
(br 106 (k 6 9 0x730871d46385a4d23126b1a161cc39d4e762254d4be8624c9f26dab54e46cb4cc2b4c9476162c6461ee66b3) (br 134 (k 5 12 0x4bd43162948b31a4752b47f4a4b1a1b2c59ae6b5adcc31626695a2c59723) (br 102 (k 4 8 0x11252a2a22e46cb11d65a4c90aac5b95ac3) (br 142 (k 6 15 0xb1ade93d0c2ba8ab274f545459792f9ca865fc8c5454397ab25fccc566aa998872564685dec5fa5e9ed2453e4767) (k 7 13 0x55460a7b474e4b113e99c4571324c694d5a4b39e9674bcea294b325d62ad08160ae258a22649674bd5a9d2ba19c7d2375d56895272a3cbca9cf4bfa68b1be832e9aaea949db29020b169a669198659ab44aadd9230cd34ce23150cb4eb1a237212fd2f54d67a695a4bc952fcb18a9154867ab5)))))
(br 105
(br 142
(br 108 (k 4 7 0x1e4c1445072ba8ca1aa4cbc5aa2283b6d3d) (br 133 (k 3 5 0x13951d4936d3d) (k 7 15 0x3341e4954bd3d5768b4b2d4db4cca18954f43992e459ad5b1e68a2d9223343cdc5475a8cd21ab56d84896b2f564cd9185a94a56dc666930ee25ec11564d93ea541ef6524b9b0a5361a2b2a891471a4cbc31f7b97d0c25e66a8ec1534ea5c5498acdc6092ec2a9b294f6960cfd6d1f2f495111870e2a6a8b4b55c1c41e97436d852cf24a9ab4444b2e65e6ddc6667f)))
(br 134 (k 7 13 0x4e4c9272489ae2247f24d1e3dc946497a9e9431c4b9494fe4985eae5b26697b0bdb8d14d958ab414c598dd4f9d8d662d234586c9637f4dc9cae69612e52a2b4b4ed56b7153a2ac64be466ce96948a6ab34b58e72192d19c44d272b9a1c1c5eaca64856a2c6f11640a469b2ac9f5892229a64c547b41cfe294812c526cb) (br 102 (k 7 12 0x4452909f59e8e4a5ae294755252956a734d28e9c8d751ca4ce64b652426b93eb48d79295a9cd749485298489594a4a72909d529a6d5425d292f446a269a4e5472b54b3d2725893951cd75e89cb6c5693f53889694442955a4fd4cbd13e5ed9e9b15) (br 138 (br 136 (k 5 7 0x4e54d4f4ae9499eace978ab58ab454e7a97962a5) (br 100 (k 6 11 0x3fa5436a0e54e672f14d496a6aecf430cb327e4a8da0edb04dcbcba25cf224a9b2cca96d95c2a4ad2e8f26d98426d7a5b966272755355a6b2ba0eb714ed5ab1) (br 166 (k 5 8 0x4f459d1d3925e9e8711a52aad27c54e5eb3953576964ed6754e7a5c553527624e5b6bd) (br 178 (k 3 5 0x9c93e6baf55d) (k 6 15 0x1254e479464ea55a76c292646ebaceab4b51514974a31b3951c9fc892f494dbb493927d6a4e632bd13927c5bb5d7b7d))))) (k 7 15 0x12264a346d1224f9934d2733d192267113252997ab2534b39e8954f6162677167d692e37b6f49d92e93d4c9cd9c5a5451e4db5d4f562ad1129894a4a9211076493d5693e6ba8e9c9fc4aa8e4fa72890ad27ed22cd3799a42b19284ae34a4da53348435d473f94744c94d9a696f4e442996b116698cf4d9a2af465aa66da42162bd1b58d0db605213f971499134d4f49eab64ab5)))))
(br 141 (k 8 15 0x6592ab52749714d52962274a54cd9230d3324d5a17a631cc6855fa9a6d3324c54d73a8abe93b6cab5a85bd4d3330db209127d4b4d6355d2b48116ebd60c54254a51aeaac8461b64b39b6b9a86a9ad4a4cce9a1192a4bda9acf4d204b14462acd0a52f4ada6ab294890a8eb3d345eb1a2969a56dc44f4cb36ea649a677d4a56a5352966c9424cb71ce9a2e91a26d5a2423c9625f926a1a6c56b2c5f94d5397adb5a8cb42c7b2fc9b24d3a162a1ad52e05d2753edb25d82d5) (br 153 (k 7 14 0x56a7aa92e2c13342b4bd524cda5edd2122a9299b5324e6ca8654847582669ab272a41acff434f893b04d92a58664d2f50c6aaa48f334d953b6c9091511d9395297866a92219fe86c10fe549b28f6daac4bb12a897b2312e354ad93a862b53d1b71d54890c9d4325d82b3) (br 75 (k 4 9 0x145609b29ea1a66d2e86c3) (br 63 (k 7 14 0x5c90cd6399361824dd0d2655b6c8f2dc398892d4218e6c1a1b2c32caba5866982334c649b2c6ca6d0ba9a2c19a60b2e9630686c31153059632d562be939224e88654982cb0cba59ae932ad16334c150d8763) (k 7 15 0x24c27d262634ba98b516ac1a1b2c65afc18e86ab14752d31c98a93651116a5e99ac1a19433246097b47a9b6c48a4217a6aa2b7b5a521608b311d4346354cb340a62cb36d6a6c9cc42d66499152a4cd5850ba98a3d4db6618afa4e4e98254d52c1b2c659b29b0b5274cd30596932ac5499a6cb0ca8af72327248e3a9ec2e968b)))))))
(br 134
(br 108 (k 7 14 0x2bd0f21edb4ec488b58eb4c48a3b030bf1e55517f1d35e0629e8f1ac8335da61628d61adc4a51d97a4e29b3749c1b66ea7a3a93cbe061b6a64dca79d89da6297a327b13641a629bb4c4a4ea2e9626da184da869bb4e46ad11925f1d485314a53769a7634db70714e5597a57863ca55914e5baf51d81a46df) (br 138 (br 109 (k 6 13 0xb39799a54d7a64b7cb534c5397eaf0af34e5f4b40c25e96819254bd5e69cec6f9aa2f4b537d9632d4bbf97f27) (k 8 15 0x4d52919b2f0ad27d9a24d5b5ac9c2b4bd2d47f64a72b189799b7b58e6e272b19932f8396b15aa68da5a4b11feea57cbc4e4d73265e98c1e9626f4b31e4ed30a959d4b1ce7e9383f8da831559f9cd9a2cd8e32ca298f5b0b35696e31cb510d976f05e4d14d2d55aaaa725718e612245bc7d1932f6597b58e6e7f69cec92ac253cdbb5e5e6f8b512f5864e9fb34d0b1636b4c516e2aab1c24ca79798edf6592f494cb618d30bd2c483b88d3b187529d926bcbcbf59c8c6988f5d4bf4bc7b3364a19294a9ad357d19192a9568ad554913248319aa716a4b98e9b2ccbf246d75b85bcbccd17b3d6f892ac57548cbf52c2cef6496da54cbdab03)) (br 148 (k 8 14 0x2f693a9655abca931c30e7e2d4c7a1a6283b2c31cdf65acc6ba9e1ecb14c4899ba4e25d0712f3da624ba0e9312f26cf64b87b839fc83a5e89a1b4c34cdfa189cb4c34ed3439792f37ccb878b326c5999acb2fe4e32e96db13f16ab34c50729d960ae31eb6b311e5ba2458cc47f69cec17eb55969a246d29894d214bbce5312b698ced2f4fe4a1273d52c4ecbc61a7e6bb341b45d25e8621d5266a9cb1568cd16a9319a751ae7f19a4d96ab129d6e2624bd0cb3092da68659cbc4965e66a43376fc0cb8b0e819aead86bb354b2fd212352619a36ab48d0c6389365e99246a74d652c56a062b56135d26cd484ea40d072cccb5385fc954341cdf448b723cad106c5b2c56d0c57c1d6323) (k 8 15 0x5299249d0f4bd215a8a56691d5658ecb40c32e86a9a9681b7c3a90340992ad246a1a066d91e29535495212cd311253a8834397b23659234952183923595a74d55f1964d863a94a959a073b5b813f3b57d52cb25cc72bd0336daa21e9fcbd394dc65a7256cc42decaac92f9ac9d219eac457a0626297c0d4b32cdb4ec47531a1986a9a770f1b7219ea9c2c5b6166c1a86b1b6d3f538589be53b6ea64853d43d27a5a7626e90b7cad3544dd2f485aa56ac60747))))
(br 131
(br 108 (k 6 12 0x5fc7488a9a9488acbd374a4a52d63ad302e52e94a6e5696a57c75a6bd0db5297a162d32de2ac32529793f555472371d2666dc5586cd) (br 138 (br 105 (k 8 15 0x17558d83049ab4c965ad6adcbcbdab6c1d1c51d7f14dc5aaa1fcc249c766e28e9c9933798835c8b5596f7b54e5f4b023ca51f55654dee8e51ea6b5ac64c696db17aa694b35c6fd1e6a64a3a3264a3365298c6c4a9115556945866963a3296aa963b73b85eb34b14bc9bd2d83a996628ab2dc563554c9c7953555652aac94a511c28b116a5e94a3590e4a91258aaca996235846d1adcb3bd95329456c4466d36922e2589af5b29aa9a546bd24832dac8afb3951e6b33) (br 153 (k 4 7 0x293355a42b59a608a14c5521535b9ab0cb3) (k 7 15 0x27f311172f1625f8bf54919609354952966c6cdf16910631dcc5fa4e36ab09f9bf53272649cc45a0d973b23223a3e94a4e9857f44460d4d52106a9cfd4b46d9a29c7358c935a91b54d3b6fb6c2d52e4edbe57acc162a9304abb3636c3))) (k 8 14 0xb19265499a24d6adb1358dd0c929173b2ccaf0a98da8617b1b57b0c5c5351b6499a7475a95a24a8db4c9d2bcb55e837ca96d927472bdaa2229091b92a77475948da3290a475566ac469a7646c972753f4ed6243a5e34cb348d3b2869d99659a4636cb16995b355a91b29c7f0b332d239ab7cb52bca191b50d652874558b4d7a27f1b50d230736d9166591b5cd3750d862b4cb9191b53d434dd231fda7350d38d8d391a772566824c66b0d1a615615496f1b34cbd9beb39666d9a7438eca42555a5b95e09b966ab58ab5a612149962d31265facd6a3046095eb330c4948da145d0b392ab48da974558b4d7a27555494b12528da42484b10779aae329aa955285392b64ac310656c8c9aa421af2558a9ad366854a2291a2c7b4edab33)))
(br 140
(br 138
(br 106 (k 6 13 0x4dd0b036a6ca7579265989d5498eb1192a390363982bf15e638bf35e369dcbc5497ecb09f579925298224e6d17552db) (br 100 (k 6 11 0x46c3a8fe53af4b72b411f4d4f52a2553d5155aa919661a1642d5e81a742c5964da066db7cbd96230b3732cd73f93d36e8ad329e5997ec7) (br 166 (br 94 (k 5 10 0x2bc950db53a9e1a779285964bd3d36d666bdbc4dcd79ea5e6d99c6b90326cab9b9667d15ebf) (br 52 (k 5 8 0xd956cbd3d2144ab3432d3766ace32e7a196ad58d4797966a5) (br 46 (k 5 9 0xc2488faa50b2aaabca73d1529ae5114e31d7e51e6e658853676389) (k 7 15 0xb3aea32cd3979b77119a211513092223612aea43cbcb3a5424cc2b78b254b34db13a53afee215a4f9c431c4a9e99a6c9649c8931f55a2bc2d4f984978ce5f9b64aa47120cbb8ab46da168da7c8dd1f42a506693a3f9b2a5b88a51091430463b2d4a51)))) (k 8 15 0xe24e92a56eb44f9ae9c95aae90b95272274912564a495394286ccbc6c84214ac55abd0add68db4c5492ba24d457a690d9569396696d5753a15b5d1f5853358d5e9d431d5a2293a27239abc972749cb4cd95ea0442a4ab4abaaa9395559a2b71b0ce16285285a72515e66adc599239b93927d4edf19a5fb2cc15edf4494c1a3ac662672574cd1b263ab44a97e5393a6c99abdb8a942a2b1ced4517f3948c6c95e4e5476fcbc5fc9d7a49d2f4e865a5e9d1826597ebd28b5d52d949ba461af0b27acb30eae29eafe459f2fd6736e724eeea53c65d4cab2a6db978bd4f49889b36ecebfa9d7335ece95bbc8ad5c6624ef16cb2766697abf13a66b5e3735))))
(br 108 (br 102 (k 6 12 0x30c2566a536aa8d0bad0d21545498d94353eaaa52c42156d8d9be5baf4819b66197a5891b30e6b3d15a979bf1d) (k 6 15 0x534a6e14955942dcc121cb14bd21699568591b6194326ca76d97f35236b2a8646cdf2b66b4506fc0cc39e85bb0c5ed1e6bb4e5e5f9b71d)) (br 133 (br 106 (k 6 11 0x2cc4e69a43d7a2fe3a56abc4855e9d11a4a9164993639a0626c8b2cc932c672c70935396e6394d4d47b4c536df276b894735d39a6895568db2563aa9) (br 102 (br 88 (k 3 4 0xbd9ac8c9d90ea5) (br 172 (k 4 5 0x4fd2330448d6e639828d) (k 7 15 0x13b274ab083aaa8e5467256d344f49dc4b4234df4539ae16e579ed2316e65a946bb04a25356948c9b996a514b7d349d49aa4a18f4d4fcc1dc8c152b5a24652adcc7348c1d08a6cf4a52a3a1ca9a116e6f9a6fa8d1635e54735e9ab6937aea72a884e50f5b996a51b67a5364abd1ae1fcd343d964dc9bcfc63c8d6e18f3f48dbe5754d625a160c74c6af2a89520af2b4f691cd4ea1b57b71))) (k 7 15 0x34c485a6b727a90b2cad40c9127450e6236a46df2426db0427365ae8bf4853a31d4740d399e962274c76494740d55a689e9b64aa147f2c42fd4a919212fd665babc911669d37c6db057a56d4d48cc72449d2b2af37cc156c9427582246c734d966f8639533d59cbf5b86fb6c6fcf4bf5e967153591be535759ccf55b1d))) (k 8 14 0x5c97e528bd6694357b6c8daac6facc8d9b6c340c2157a4a95a8e91b30cdb24a56a3b03668a3a1e4fa72bd2b4c9475be334c9215521865596640dbebd2b411ea52f6369d8bd65a06acb3440d5a979be18f3f65c753b3d081a959a568cb8e852a3acd538a7a89aa9328e4686f93a57c957a24ad3274c331d035686dabcc712aceadaa928e56d55356a827d2e9194b711ae52ad29fd1d9a34c4d53b1b5a64ea0663a942156636a7e1a6df4b93a37d5ebd0af90ea51aea7a5e6a15e97acb367ab1))))
(br 152
(br 106
(br 101 (k 5 8 0x1225687d2f490d34ad5ac2c2b56b152ba56a9aa9) (k 7 15 0x5a952b12ae6f86b90659d6e7ea58bd2a55d9da4f1514349caf2a5b7330d78a97e45463ad926a18bf99c6d23059cdd43999472f6d287a424948a9f45394a49a6a8d09b92a2abd2726bd34ad5a87d534ad2f456ad52221ea72bc4ab5cbf36c4991ab360891a4f4d574ad2c4c9455520ad20d4f6706553a4d4f48d436f8b350c64afd8f0b))
(br 138
(br 94 (k 7 15 0x27d392dd1b32c50ab44dcfec912f2fc6736e4a29cbf8d9032acd35b869ce53565ad4658cb1a5129125c51e4a6493e4967229e365a55a4bd6eaf03fa8ad35f573658db2accb16f03539039b8db59b7c35cb78da5ea39be2167956b642552f36d6a4a542c1) (br 86 (k 7 15 0x13b21c58a5e37cc71949ca9e6598d5ab24ea1b27919432e96c92d72b710cbaa8ca34d9250a944f4952c57751d2f2d6bbe9cea25ec69d495296e22c53d4bd5642d3332d0e52d3346ebf112aa6489532c9f53cea5a89f2d72a10f6752c81cbc699b2b12eca4489b23e91b32f4a52d3d4bd4212263b2ed242cd32cd6b35) (k 7 12 0x3251136459529aa94229c5d18e7564929c69b535111aa8f27d0cbb2a6a22242b25250a96497457e22b8d547daea944ed5f528ab57e223272a4fefa22297d1cd79acf46494732652162752369f0cb58a2339244fa14f89674438ea55abf114d67ab5)))
(br 158 (br 94 (k 6 15 0x4f99209a4aa6cab36d6a2d48381c6c12a9b4ccab40d6a59adc242a74a592cb2b45b95a9713943e3643e4293a5222cdb64b7c27289196a39fe1699842a72cb37cad58b4c35d0f8d96e6f95ad9) (k 5 10 0x21f1b2167322c2b6e6a3a4c8dd4c2255f6bb4cb31a659a5edb14334cb38795acb)) (br 94 (br 162 (k 5 7 0x1b65f8d72b5632951c6996e60ccc69956619b6d9) (k 8 15 0x11b485a6559866db646da52a721e6b95ab1123879af5128747196538bf49d5b5453b4fd538d856d2d0f48e870b28e2ea95136db29e659af210c957afe161aea7c84bf9982cd0a47996b525c90b7c90b054e0dadf0bea7cc36992a851a6972bc26d1e65ad56325057c94c10db65a86df8592525d213054e32cad2fab495a9cb7c972bd6237d436cd742d6360bf36dae56c6e1693a42236d94854ea8a8e52cbf36d4794890ae26d97f0b3246fa9e4b4d)) (br 86 (k 6 11 0x8707f94a16445b2954bc2ea9585a6642c2354d5a99295948ba90a87c2d4727640e5222d560fe36ca6ced32526fa5c59996c758881ca65f25) (br 90 (k 7 15 0x87a8f6d55495444192952c52f2fe5224c892c529bec9451cd9305119ae74254b12bb06223354ed1b55503baa666de3494a6b452661b68d446169497135d555454728e57a9d299ad34b6afa4a4930a2b1929292c6aa1213ac2c92a06a74ccd9a69745bc8525d7140e528894a2cf4735e9a6d2160eb5527d26a390f51d627d) (k 5 9 0x3fb04930b3d1c42d56174d22446a9cb10d32346d536175d)))))))
(br 146
(br 88
(br 90 (k 6 11 0x9d23c8d0cb4794211c65a8455a3ccf39126559b669d1c50d2365a666d95669c3c239424792e9f0854693a47b244f97e42d234d9a634d56d7) (br 102 (k 6 12 0x474295a40d6e2952340d1f4316e818ab4f95a87a9c455a691a06619562f94e47cdca191e45529aa915295239c8a55693d2ad2987b2c46e2a11ebfb6d1b4b8d324e46d7) (br 87 (k 5 10 0x9b2fca70614dca72fcba368bf4ea9426c934e89a43cdad50fe69936bd) (k 8 15 0x64cf48d166ad15b1535446af4554a1235166d13d528da4689f5e9aa7322a6a9e40e665d4c9340d378a83695a9b22c93529fc36a7a272cb014a66a3accd74fa157a4689b1ae3692624c87150834f956469360d685a665f45acd5a10a6587f4d9673d27a6d2340ce8b3a9431acfe50c7f9dab54ad32865592681a465982847f4d8750fc38aadae05f1da86490dc6d59ab43690a0dc6d172855990e909bebd0df2b536a569a5c47a8681a464992e4f95627d0f2b52340d669d01e51a1b50e6194aad15b1515a9d3556613aa54f42cc472f97221d4aad6597ec7))))
(br 138
(br 106 (k 5 9 0x10342c276afb39666bafc1fd5181a8e6b8d7919972f0b32fcbd57903192b35a9822d5aedb) (br 136 (k 6 11 0x12f24edb0d72cda66dccc16a6fcdd3f4d8cd2fd2f4cc7b5ecab5b9a7031575d57b34e6e938bf53c609a6a4b5e670b) (br 100 (br 95 (k 1 1 0xc7) (br 78 (k 3 6 0xdb4f55f544b7c2d27) (k 7 15 0xc70a253499a06659be93af435ee2b4aba9386bdbe9aad978792452931d2a2d4956da7a750cb37d7a49d3d42d5a6110320c23b3aaa508b730e6e30cdb47847ad49137cc365899b4dae7f17a528611e55a46d334f4db5a9224b95ea7))) (br 82 (k 6 11 0x834e465a7c16a7749d69ceb7a9d5f4bead35d0b5a38bf1064f8b2cdaa9715555a50d345ab22b496928942bd) (k 7 15 0x4ab355d09fb352f254ba4be9aad17e1a7672cca125d3e1456f24447a6e672fe8e334db4f469d9c9e97eb3286722dc85304d36b8792855abd16a5a6ba16a498a24ad9c5eb6c9dcbe52caa7a07633af6fa57436d6a3c94228af6ca5557f51cdb4bc4bd472553db78db33af69a750b35a8a24dad2ae87f0bf35e0661966b719aaeace6dc2c9b9495d0b75aad250af6ca81)))))
(br 133
(br 82
(br 95 (k 4 10 0x2acbd0ab204b36395e912669199c9f20cc9) (k 7 15 0x50c56ced3710357583a1865e7d43478b540d4324ece50cb353569438b55f4a1b2463ddd4d5a456a1c673d18e69a1e2dc5798f434dcb393a41926a1b2cb39e93c196c7274af9e9ac459226098e5788d3267a9508727cfe4297a32d6a598a1acd5e69982db1473250f59d6637cd33069e4ed9721156475474e49f2b50f5388329e6e475392b455c3d96cd))
(br 145
(k 6 11 0x5c4565835a84ed655a5ea1c32c9b29cd79a967a1a6e99a548d93350d5e63afc474bd658936b97e2fe6634e6e9c9571ccaf16f0f31e86cd)
(br 89
(br 86 (k 4 5 0x4ecf4930af9eab22bd2687) (br 106 (k 5 10 0x6d97e9d31c63a6c24db6c8b064389da746b21cc9306b290abca7) (k 6 15 0xc131ccb27629c9dac9274e50354e7a28f1121e8d326422bca3c3d2734db62757eb509097e8f26c9f5788f4592217e90abd3a0db47945855bc6b698d329887c84db60996304912fd6ebd)))
(br 96 (k 6 9 0x2acb710343ecea719a6dd0cc5a86c1ace66cdc4f96a2d4a1569438ea1e9cb2c5393e6983ab4d266db5c469022074359ca15a99a19daa46daebf) (br 68 (br 180 (k 4 6 0x13350e1ebd35448902b5) (k 7 15 0x8f4dca3d9ca10bf99a6f552a2aed0c49d032156a50d672fd7a12653b2c7137c85669ab5b0bd669aa5a899b0e9bc7555a6ef4bd88f55672b7a862669bc749f18e93d1e9baf17e50d9b645375f63a474d5418bd355222f4cd4f94387e845f9965768632c4a9b69b29ca1afc5f9b68fade4cbe96aa6e144de3a3a90648afe61ee250d37aa8935cd0350eb777)) (br 47 (k 4 9 0x236939476fd3426e6b9967b56ad25eb4cc7) (br 180 (k 5 8 0x5549f35cc93dad46ba1e266d75c49fa6b3434daebd) (k 8 15 0x1431678e8ea56ad456a848e8a73a8d3419228d286d72ae93abb372ce4cd476be1c4f55a275af7d16a6695a2e8d23a89d595678ea2294d549b8ad6995f4de86b993b15d69cdc9dc0c9bccc53e668dabeaeadf43a693726ea6d0c3366e8da76d34cf7a34d0321f43143a8a424de674dd79435cc5091aafa6ebe88d5a95a126b52ce9eab4d237dab4dd08b92bcc732cbf18e6fae6819a75bc98d320c935cd431aa6ba3b4dc284cd1bb9adeaad0d3756eee7b))))))))
(br 148
(br 73
(k 6 13 0xaf37c36d233993d5c50a4f672474911d49e97e6dc6e064bad440e5e25e659ec6d2ea4648ccb4388d2d52aad23665a4635ccb3f8ab32d6e0b53d9124b98291ad26b9a442c45a630cab23a6bc0d1acd)
(br 68 (k 6 11 0xdf3046591d51d0f9797d644a15a5b62be7a5faf49504f196731230325d0e29ccb6d8915f91d43c914aad416e865fa6e1fcb7659434d5b64dccb69a06cd) (br 63 (br 78 (k 5 10 0x37c50d4e4da6e6b9ec29d3735cf62fcfc6ba5c6db0450cc3608f6cb) (k 5 15 0x46cab4cd2f0cc9536ccb27e87b34819068b244af37c97236c1)) (br 58 (k 5 10 0x25c8d2549130443a5e6dad44ecb330d0321e7a4a8a8a87034eccb9795128465ad460af5b69d) (br 53 (k 5 6 0x2bc953044296e46b34659822bc9b5e8c95689192e632359a9d) (br 48 (k 5 10 0x11acd2b4204b31424796651324c62f5362acb3468e29d) (br 43 (k 5 12 0x9748d366d96665ad4c137cad334166bd11451444c93185ead465b1d362b4e216a9b2cd1a9d) (k 8 15 0x10326d351c46d9863d8be6089b32e46598bc608bf336464be5c4d85d3891b831438dd1c2fd372ccc63892f4fcb346ccc2bc732873f48cb35a836abd7a568ad1052e2dcbf608db6f8df48c970d22e97b352dc919868d66a9c6090a4889797eb525d1a2865798291a1d5a234ad6692f182bf21ca1a6adb11acd4e90c26ccb36cb35aa3a5e92e6f982668bd18665a06599b7430db2f4c34d9af5f10b5117b35154712353a4d))))))))
(br 83 (br 163 (k 5 9 0x35cbf12e579bead8934ce7edb13f8d9be55a6c286af6dacc8791b4fc8dd6d5e46d82c3) (k 8 15 0xdf2b61ae9ba990626d1649c6c5aa36ab2ccc3236db2373b13f445aec6a728e95346d3b5b94d5a4d74e6870309eb3686ad97e2f48d94353cb645ad5b69188795b432fd376185b1cc9736d6615a4bd0c5592245a76b78184dd9a35a5e90b0d2322d032cd8236cbf2d2aaa1f432875f0dba197e474dc325b6419169ba067f57ccc6d969534cd8da0610adb0bd6da4661b35030d53891b2fe6a238db46cd53fabe6751)) (br 153 (br 68 (k 5 7 0x1ed665fad44f9063190ecd35430ca15f94f47a6e304c72bd669d) (br 63 (k 5 9 0x11b25cd31568d9b63d98240d3a8f10620da73715a5ba065a9a6d7) (br 58 (k 6 11 0x2d6868f12f484db21d6a5295ab34dcd7083a1812a7b2f1e457b6caac85669b84d5b64392a90b05ae9d) (k 8 15 0x11123a810bf5aa34a53545f9666b9341ee3a21d4a6ad444fe3a4fa726bcf41b68193e8f1de862f88f284559168db05235fa6e31caf0c65ea76559e58315b3d2ab210c155afc93a8657b6d6618659a34a6abe712adae9d0d72de06918bf6d9662fcb34d42b566649c4b75786a9825b95ab36386695a8f20cd76998419ac12bd1e27d7e6b9664f55a31c876a85cca160a46bf12757a3c47d3c2fd21608631ed5eb3043abe8d15582a8b5d3a6b)))) (k 6 11 0x2d4af51d2f5cd6b49c2d8e62733f0b639c3d27659b74310f5a6864794d324a56597e6bc6c599973b097c4459a3cdf8e9ae2055b03)))))))
(k 7 14 0x5b9aaa98334d588dc52954e670b266c348c4a5234866a2ba2266a9eca52148d9a22260c2d3d4cc85c8cd92ce3a4453926a4754d60a7224d4797d2cad93723222b8cce2ad308b2ae6691cfc5a5238a99a9e94757d7b56e22554b52963269a2fcd32c4cd888b560a724ec543062abd29a88a733d94a4303)))))))
(br 108
(br 107
(br 134 (k 7 13 0x4793c48a2d5a0da58a62ada9cbca3045aa72f47e96b725ec5ad629aa4cbd1da5a4296a62ada530726a8c9a61264fb4d1926c4bd7a2c66a8caed5a4c8a343cd317abb5b8b7095b5936a5a8eae242a9a8a51ded6352ca5cc46996f2d4a60f230a6cfd6ea39bf262a8d366f03) (br 129 (br 152 (k 6 10 0x4851929aa5a4228cb79e91b50c44d3575254c15e9112f54956cd42deae27f3516da5aaaa4c2d418d851eda9aa562315) (k 7 15 0x274bd51446d4d66aeb354749aa8b214f5432529fa4291929324b52f69a4c88951828541a697b15b08135b6a9244a328da696a624692057d5c541b0c54bd60858a8294a6a9ec54b927a5cb352188a8737)) (br 144 (br 142 (k 3 4 0x2f4d348d37) (k 6 15 0x5353fa8a331b172b74cc29c5363247a0d4f134952e57a1315ec6d339ea6e88cd48394b2ed6a4d6668584fc1e464ecb441e369191944616cd)) (k 8 15 0x11551a3298c6cab27e5d91634e321414ac6d0b146234b157d2ab5216a9a2e633509ea528eb4e96879314f5762e531918c155d438592d4748ca6e9ea6315123565154f51d56a3345060dc44599a87d665a95a492350c9ba62a1c2d1bb3897c7d4316b3743d1913141c8b8d91b61a5a30e328788925d773d336a650c61ccd239f91b304b72a6a1ad2ad143978c15897e66c6434d532ecc398cf42dda69f92f5dcde6abd))))
(br 131
(br 86 (k 7 14 0x2332d2371d45447da6a1a668d8a1cb646b125a8acc448d439691b8eb048c982988c1a1a775d1a651a7a91d4c17a6b5ad5b0ea2ca524c422a6eb15e8da9b0ee4a9ec589225b96a8b69a764dc58b4caaa8b192dc2f4b16996f4b1458c96f3b5dc34106bd22c935da673f2369f) (br 95 (k 6 13 0x11b4cc8da66c311b5189b48d195d91b61861b34b72f4d599c841674be4651aeef6b791948ec6176a8c8c93a5a8661c345454329a9e97a50c66365457b57d195d936db) (br 80 (k 6 11 0x5cb6cb522c9f08ec64b75d96a0e2949622ed0a8d29a95102b55cc344664286841aecb5162b96d84bb6d0d61b3515) (br 77 (br 92 (k 6 15 0x15b54d3b46dab472d45ecf4429aa37c974fcafa3c345044848769d2c428c2a337c6f9076b13d69d6db62f52161a468dc7454dbe5aa3691a7c8693ebb) (k 6 11 0x6aa3a4757b1b04c57a5aced4622c4352a6316157521bda32bd27e46bb0a322d6a11951b251d5eb6c8d976c3)) (br 92 (k 7 13 0x11d30c9699a9ea3abb151465769f0a1af25da8cd3292a8a7a5bd3f2ee3246a94b296a5291a9d8e851a331d16a4a91a8ca7cbb66841a7c9328e49a3b1b126b1aec52962d36ab6c8d9a627a48a3aa36d91d4b586bd11d698a19ed86274c3119baa9a4e90a4a96aa316ad36d94b48d7617aa68852dd62a32468caee770d) (k 7 15 0x17b4650d1073f0e69f0bb86a623550d8ca925b90d4c49dc657b2354d43131254bd545773317a2428b27c4657a4a9164fcfd771b24c4659a5ea1ac327aaa92a86a6229e5a9f451986499229523e90922892966fc36be4ed2fcb89da8c9354c954371221aa354cc3bd8d54750da886493eb50814c5928eaf44757b51a36c3a1858a6264a3abd11bb1946bb146ad9768db0e32db))))))
(br 134
(br 95
(k 7 14 0x4d9275749c9793723b2f4d8c9bdad70308b5ae476316e6aa42979355452791d2c3d8d6b593626d315ae074305cd5d2735a3e5389b1cc6aa2a98a86979ac48ac6570a15ba5ea1a9e073b29a252ad27e628aaac485154c49a93753d4d8cc8daa2769ba2ad5819314d52726a8ca4f2352c93a633b97aec3248997a3a918326f7272be86c313b24f036a89896257a06d52168640c8b47d1edb)
(br 83 (k 6 11 0xb71b6df10b4d29b550b74697a552d45d9b6d51bea186497b61173312c49181956464b74d5294745d264bd40d76ad) (br 86 (br 93 (k 6 8 0xe24197243296499a68197c9790334cb7a7a5c2dd2f37cbe22c8627f4d37d13370b18c96ea5a4e5844aa44a12c5a71f) (br 129 (k 6 13 0x29a97946559be9b2dc29a9f9629b94a765a51952e629793d938a12463a5354756d1f4309b24da62f4b5335565183ba2c8326d6f37) (br 85 (k 4 5 0x48a3ca1a5e9b122509631f23e31d373b) (br 105 (k 7 15 0x1ad2322d5b50caca7aa594622cc797b16b9ace2c4914c57359daa1aca3192952c4b5524b912258af6863425f29b151b66e9b14d2de6e0da51a6c972244b12a519ec6ba1a0c4dd4318662508b748a3ca49923252f474d52e4b725ebfa93613884b912bd234b7488c95092f50d631f) (k 3 4 0x1bf3726d1f))))) (br 143 (k 5 9 0x919122f69aa318697adc25a9158c8314697c75a648d762eca35ddb6d5) (k 7 15 0x36d231b6919a6a3156b7354408975e9622ecdb15e475a681a47436a9032acc35b86dd0c6dd4cbb40dbe9b1865da0691829adb34cbb52e4e9894351d3f8ea469b6a86da3a9d97691b550f97d6c54e8634ca343cdf6d8a1cbcb737d0f619294c51d56e0643ca334d4b4ed03b38d340e9e8f1be5b9464c53f81a7655563475a64a55b37e4613ed537d7737)))))
(br 140 (br 86 (k 6 10 0x27c716aa5b354746ac0cc726a6a89ecd4d558ac24894abd1468d926558d5474b122d76624b1324b0a8258b54505aa50b351d81847523032ac3131548a8c55ac57abf) (k 8 15 0x2429aafa8d26b6d0832ed0f6da4249c9325cbb48ca34fd34b3897297126869a9094d1d49f43daabd03296297a5d466f96e24e8fb6c6daeca1a6f0b6a93b2d2faa6b128793f3d27a30451cbc505365d95e53b55b62dc6da46d54f53e2dd8e4693d4bd3a091b54a54f6a2812457b1d0d52c49f475b69197a818354a341b6c6dc2c2ab89584d59fc0c5398f23a190b2acbb9b90325d1e12a8925d238fb3423b2317b435194d12a8aa46a29895366a2c298c5546bd274a4aa253642485925eb363611b9aa8abd17acd09f3257b155b864a6aa08c9a6c558246c51cd52124c5ea425798f0b246146952c58e28c8324d0b4c453e9b2390aec29c8fb18afa1b6c15baacecbd91941938bb9ba8658d71554bb9a955a29278e8c98ac0daabf)) (k 6 14 0x4cc51c8cc359c2a2bda352726e3699a86918a348d438592350c4aa630baeb1c14993ccc8350daa9e8d58e97a20cc326e2adb066a5b4d4bcd53685cb553d3d85b97a96d352f445123558321)))))
(br 106
(br 134
(br 163
(br 129 (k 6 11 0x18e5eacc28d4f5fc9795f3756d662cd5b4daec49d76ad26e8ea42d70b19b8ee479594bd664ddaf15) (k 7 15 0x28caf53a3eb92ae5a9468fb5cbf04dafd7f2c6b9923075d8539154c57ebb5197358ca728ce73b11949d355d8b553a3e5884850f299212fcf61eed658d0f5ed3549ca926d3f51a0ebb9d90f28cdf2bea6b305c966df2d4af53a3f43))
(br 143
(br 105 (k 7 13 0x1b6a1a974d1772329e3b91e4bd6c28e2a91a96bd94d6151556cc73594b3d8448c258a458d1277b2d576ad12228c911b5622a6a6a5ca52d48e96b235ca6c52d1558e5e24cbb5256390a4a0bb5cd2d6396a87071364f89f28d073fa2a276afa949d97b2341d6257c6349b2c0b727d7b9da46a30c99dc844ed2ec709f51af562555390f6ad27d1225d76b3) (br 109 (k 5 9 0xa6966a305aacc5ca8e7646551a9a962fd4b93aecc7) (br 145 (k 6 14 0x2a4b59da5a979414ed5150e96a304dcdc8d6545489e59ceeba4ed41a896796854632a4cecb6e552d4bec6a69254bd2db78992f54d4ed51a5aec28d2f2c5664d89b24cb15f8ca9473b4b52f50d96c7) (br 161 (k 2 3 0x7f52ca3) (k 7 15 0x54d27031b6eb38635cef6bb25cc7b1b061965caeea654d360ad32d8ebb41cec2b69a20ca78a81fc9ba5c54a5d4c4da9596a3058d4690c648d10e2f94ea926c18d859091a4d88729d52c696b6f11520b5e2f97e17e4f17f265bd4edb8a35069283dec44952a6a2aadb6ea4c9d76b3)))))
(br 138
(br 145 (br 107 (k 5 6 0x1195b41d67e97e0c5d93665966bd17a28c79549934d) (br 95 (k 4 8 0x58ab452d329da9abb0b54494e5d92258d8cc9) (k 6 15 0xad2ed52a884c926ad589274d55148992cb0669fc1fd52a32ecc765a0d4f2244896265a3c162cb5d8b164a6c24546588bb65a9c4fec2c892f64682a89415454618e5dcec992f562b3))) (br 129 (k 6 12 0x126504b14d8ef3756c49ab658a3c9aa4a2c69e3590e51ae62c66e152b6a6b4f1415dad77397acc15c33512579acb3a4abb9da9626c58cd4b797afc92ab296a6a535419ba96d7) (k 8 15 0x20ccd28d4e83ab427cc749d4641afcc192f4dd314d55149d460fe13cb3ce5764fd4ea318e51976839d96967c545525d96ab3ceec624f632e74bad94b2972707f24d52a327eb1b1abd89f518995a973584ad29696bb0a752d6254b36a6cb0a75498e16293b1cb52e2a8a8298962a35d95eb30c75f9966ba0e20eb332ea62fc4e4af4da6b2fa58bf93b6c4d8a928298a8c26ef6b1ab6b152e6e26c8f938449772f1ac5ecda63ac44dd4f9da8cdb598988a6cde96ad8389c9d4bb2f6b18c72d4a39da0e4e54197a4e27e96b113958a8298b2596d3)))
(br 83
(k 6 14 0x1270f1964b9125ca8caf2ccdb276a9ac68ea4a10f8ca4b3bad84197a3d96e65d9d3b2c7371be92d3c9dc1c9a94b3589aa837b2f69143d2a4d59b5b91883d45b6bb)
(br 93
(br 178
(k 6 14 0xa6cec2e676a6a0f3f17f61e7683a1e6baa69fcc53526287c649fc944a97244936d7b2e5faff271be26b234ed3f52d96a792f5053f2829fc3c9da06c75a56648d3f4ed198393143daf5b)
(br 183
(k 6 13 0x1965c936a5dcd9727681a977f59c59d3c91a4ebf2470735c91a06564872c493a6a9db6c919b69d85e63cbd662a659cec9aa6231e5f2352d9626b2336d3f839af5b)
(br 188 (k 6 13 0xd35b49aa9b233129cad29fa6ab6c94b0ae26dc7441c9b3f98e59a1eb4c6417f254c5219b99683a1e6da961364a92244966bd1d54d9193f29b234c50f2ea669125fc667751) (br 193 (k 7 15 0x24681a6c4c4a7c8d3b97871ac9624edb6b32ce4fa7e9d9b7072764de46a5b2c4d952d713f4dc51ab72326e9c9b6df598d340c6facd364fe0e4c53727f2354d4b6584954d9fab6b1a97234c53954c9cc0cdb6b94b263234744c63293ced7f51) (br 198 (k 6 13 0x20691a6c97b22586ea2d5416d962b341c0d33f98f1949676505354ee46cb35c81996113412f6466d88cacc952468353d371669b2249ba42b9246bf41e7751) (br 203 (k 6 11 0x48d0313b97ab26d8db44962b32770724654e76cb35c878b59be51ace4e1beb39ba0e2433b41c9da1f23658a6ced3141c9dc8d7e48daf51) (br 208 (k 6 12 0x93a1e49e96d312a2babaa54ea21e954c97a66963232469399b0312f5a4b54d49896327599aedb1414c432ece83ab69bd344d92a44966bd9192341cb369892a9b375053949d3f819b751) (br 168 (br 95 (k 4 8 0x24e98a0f3b282a4a9693a62a6a7723) (k 7 15 0x1234ec81a1ea7a7e27e9bc86762eea7c85592c4a34dcac9635b919276dacc69a0628cdf59a6c9da7e6dc1c4d53127f214dd079d96147507a59255349b5849fa6f1941e46cb0915849fa6f4d26e9aaf64629b37525354e53f819b6d7)) (k 6 9 0x24a93dc59124497a33414c44ee0e4d92f25e24b6d6648d4b36dae8917b2d53648d9683865c3cc7599aeb1)))))))))
(k 6 13 0x4ed2141b4cdb2e64de3290a4a43d632c7734664643d394667e4653998b2c494cb9c85a95f5bb8a6c65c1caa863c65279c8d325c69a46a32a4db87821ab6d34facc1ad832f646336066db5cbf))))))
(br 131
(br 153 (k 7 13 0x6095e54a2c7b23f3b0a4a357159949534a4a6315548b72a57a26f252835512553a62b7172a99084ed1a486d25353b5cc952d29292adb114566abb2a25b8b9549551f4b9909492a57a535552af3b9aaa72317a495559088d5a490ae66b1b19a5c858ab57a9a8635ed531b4b1204bd908b5af6b11ed1f14f5bd0e2b8c12428d4b8879aaed66d3) (br 138 (k 7 14 0x35cbf0a72a63645ac6a58e64faec9313154a6a58d5352d7acb2c6498bb37c5ad4d6324d4e478a737d36232a92d596274b55fb6c5ea369a9b6d316ab7ac66f969514ad1626091b254c4b55d85aaed9629aad52531505351971f4dda6b3) (br 143 (k 7 11 0xbdadf49145a4ade5aacc16692ceef6db484a9a862c4bb59a4256db6d317a909b62f44b68e649762f63ab92b5a74b0bd2cda62cd4b27d762ce42972622357b19b514654334db65353b575520bd536be304d3a9cc547506431b) (br 163 (k 6 15 0x9ad0c2a506479365c8b92c4a950cb5143245be535397e4eb6ca9a768b1b69327ebdac64849f95a935053558e3646cada581ce337358e76bb092a8a5aaee76a1acc4995a1b6b95d85697b532ed66d3) (k 7 14 0x2a4929965c9a6cd274889a627e98a4cb9ad6830d74c67f8334e36b196651498973212a54d4d646555312e4a2c65239d88da469dcd49f24a8c8b15694e495aebd1358dac69dcfc16ac9cfcd35164a8c9354bd635397ea59639db6eb6bb)))))
(br 107
(br 143 (k 7 14 0x2ec9729abda8b1b0bdc8d4b24b1b5d91b52d7b65af41252b4894c6a6bd5d8bb46ef649ccc28d52499969f0a29465aaa7235d846952bb56e66b30c115da9a97314963659853d4b98aeca9a8eb1c6e1612ebb2ce672115bbdad6b9843acc895eea6a58988fa4a9734b50d460ce518a3a4a34afaa27f29a9692198a92a90ff439984f97ec11ec99aba97a240a6bb32ca728ea65165e99cc492c5636db) (br 140 (k 8 15 0x91b349d515550a328aa92749b8d9664d607470812a5212f646485964bdb648d2f8d85ce7f0327ec9ad228d03a6c6e8ebb016e8329d498daa535519232f53522d764d4bd598bb2f53527e4fc6d962736b1ec9b5cc0f77b62ebe3069aa0cdcb989b2c66f470bb5af0617ec150551a697b23159545459f941aba8f1b8189b62d7326a92a631b14d51cbdb7150db1b690aa636126b12e4b71b690aa6062629cd3d438791b1b70f40d9a4c4c5939c9931b5aff47056aff31a9ac71b48c8195259903c9cdd770b) (br 152 (br 93 (k 6 15 0x85aa31b495b69aa925945cd46434d26aa4949204952a53546db485a2b5d1529a915ae9744dcbf2254f2de66a5a472d11554966ad1624d899c552d448b14bd5a19499a8f2d2352abd) (k 7 14 0x56d4b50d2346c0ad4d96ea936cbf22e370b0a5cd4a5c84db85c3c116a72fdb64192659ccc85a464592f599261154cca73896244ad495325b6970b124e66a38a92cc44b6d338aa8c225b6918b72fcb38590b28d4e56cb324ca358a8e42c2fd1a5ec6e2ac1)) (k 8 15 0x11b332668ed1d0b246888bb5accb52e2a29aaaa2296a24a954666a38b317696a2303296a985d2428e46a98b6ac315818b328c52576a5aa45eaa75f998584bd8ac0d1da3899c551d2672385ab499a968199685ae48a84e8ad3fc2c48a9c88923151365199638ac56a1664ba470b1fc8d26c28cbf81897908955ea441970b545355997a6d8654b52ab10b12fe0697a426d93561566b95d9510975d94eb9325150e242cca56ac59a13356e6aaf8b145606918932eca78596f4f0bb57d474551a5b849accb729e176126a4d547af93346e165bafc7760c9485a061035a982398feb7a3687c2ca78a35f95a8dccc8dd1e4b43))))
(br 101
(br 143
(br 144 (k 6 11 0x2177f586322ecc992a92aad344ecb9b1a96499ec232afaab655469a556ba5e858d4d6f61d4b96cc49398e2eda66d8a7a4ebb32616b3) (br 109 (k 6 10 0x64d4d432cca9a8645696a3048ad49f2a512cb8cd8c97f1b091528f650d8354eb68a92d27d554e662c7) (br 99 (br 179 (k 5 8 0x4b42feb68aa47491159d91b4467297a5aad0b55568a97a5a9cc94a9a729195d9d8ad2fe3731) (br 174 (k 6 11 0x4b51145440962a8a234912d4555b611f4a2a9a96a54ad8f659a475532266ab297c94a085fa9eb16d551aaa5b31) (k 8 15 0x6357f237552776328a8e941a6a2a67d5391897ab4bf53e634926291a2a515314bc9894ea7b7153918b14462aa6a63ad24696a2a4092223749a0a2254e63a316350efe5193193a2249d4546d63a9e6498a2a91892e35555fd63a9e3c1a89629b635196350e4e889555148cc5531496a7851654951d56d4a3d95b54d66c985dad7538adecb1a168dab6a69454b6628a92d60cb0aab752a28ca5b2f22a96d66a771))) (k 7 13 0x1454c45157656915b1b1b530bb449198a92d515199896b7122b7b24a514a928cb5988a35cd9cbda8a4c5231624fb4d22455315193a668939a79f115c7acea993ed8a8c446c6b7a4f8d13b46d198adec8cd155349162a2856a33455d9535150a4e8b123cbb5496a0df0b2876310b50cde2b91ed3518bb2d64eb3))))
(br 152 (k 7 11 0x5ec940bd90d363225e2b6ce5fc96b6a5aec8ca9c28d665a8ad21f67638c72f57e527063250f59d3b53e4249db64853f2425faec9fa8c2f61eaaa7256b1cd38cc2c2c5762d49f4892d2d55a9c9924bcb6844af4ad97d4c569773536e3315) (br 155 (k 6 9 0x4942cd234ee4aa5aec5da96a726a9f869acd7624e4e93549d76b392c2c49d7a9f843a5eb32f5354fe3315) (k 8 15 0x6693b552f49193f8dc9493834d3592a5e93a1f5b9d835aaa59d44aaab7199189fd544d6ab5b1455458e29b519a97a90c9636a5aec9085897e2cb1d2136eaa1b7552393f5ad5754d2317669d3d7356d66276c73590f48d1e12aa52cc90d355b276ad93b54549b9c9c5a6deabd3c9aa8a96c3c53676ada8a9cc6c9ca6b2392c2c2ec5c5665271aad2ce47ce562a8a2225a97dc48da4ebb4e53f2d451a7d2264849d2f4d5a65193a514a35d8ad4e58eb3171604e2a89937915269a4e8f8cc542f4b53349d92a8a4fd635bd1b43c1bd02388ad58aa2c71b65996757d5763866acec7b78b3b1d3587c961743))))
(br 140
(br 89
(k 8 15 0x64c5463c7d210a39d96b4bca09822251da8a8e9252593b88a34be6a0f61f9474747e42bb50c485761bd4651c4aa8d2350d8f0b0995195e6099228cc7484c1858c9a896249c3f26e93a8d770315b42d7657b6c5182266ea7b223e97aa31034c5468798269d9c51a7ea1b6cb394f8799321859030a3308ea44c2c87d6c2da1e1d425216428d2ca2a34d4951a3d1462b6db4d61f1d20628e169bcb5762caa31a6ada5d512a2df25abb5885192dbda3ad349c972ec85c863eb9)
(br 86 (k 6 10 0x26b2363aec9308118d8ea4a8c9f2f4499465d9611c61658c0c6997e2dd3734caf2fe165385fc0ca95da3eb9) (br 83 (k 6 10 0x51aecb117691c849f2f4db13612ebd21647aa54617ba1b7c47a62a30f68eabdb69192115260c6e3e2a651b6d2327c98aa576b9) (br 95 (br 129 (k 6 10 0x246a688e246c726e5b516b6bb0c156e76a78c9a1a6e4e6470b176224b0aae8d96447b382ca74bd304c9bc851a36bb0bb46ecf39236bca7cfa27d1f15) (br 109 (k 5 9 0x56c8bc9a36930a527cb15dd8c21d2631b0463a4e42d0caf) (br 93 (k 6 15 0x18351b2649852526258f6d9b471badac658d3b8589da82989636791a6ac72469f2c658d1f53d3185a4721) (k 5 9 0x146c748430691b1cbd51927152c4638c7a497a20e430b)))) (br 143 (k 6 9 0x4b449d7b5188328d766357b28e36db1b6bd0a349d6329ed313ea3ac693176a3ac70ba68d358e5b21) (k 6 15 0x2aa96d0c96a6cada4737146499b65b8205312c50664a8c7b24caf08f14c7751b6e8625c47aa46da42af4d881ce535474c99bc2c5491d23536bb))))))
(br 109 (k 6 10 0x671827309b1cc9320e4a184734a89f26cbd2d4b142e62c72662356d419264cc8324cc612f99d453b5993168d2d4e4b38584857b99b476b69c9346e4ebb) (br 144 (k 5 9 0x85a8c8324c9dd8c262bb85d2ca4972608a398c6c49d31305773312726d7626296a4ebb31e16b3) (br 94 (k 2 3 0xa32d4b3) (br 99 (k 7 15 0x28c8358d5b18c931258da6cb350c60a9a98ab61dc2c85ac72322a5d93649c9b50d6660d432b7638590b26d4391d244ed5f92ac2b6ab62ec91c2c5dace9210eb327ca356dec56d4958e16a188328e3699dc49d9474b52358d3b8590b28e3767) (k 3 4 0x2ed0b09b5da16a3))))))))))
(br 96
(br 102
(br 131
(br 109 (k 4 8 0x8aa5b492a719494aaa3e94b2ca123eb9) (k 7 15 0x143146284b928d7654d9624661946bb0872853b5d9114e9a661ccd1508d286ab294acd48e91518655cccb14a66aae8afcd55da98518daaea3b1b2ac8ab2e7ea91965ca46a4a322ab3351d199a84d666bb26658aacc334ccb9288dd1e3b211124792a50d2332e3246cbb2acc322a8fa52cb50809e9f9fd42bb2368caa68b32daebd))
(br 143 (k 7 13 0xfe90b2c4b52aaa86517a8ea254f65d2423adb658a55ea4223abd36d214ac6446db62768dc84db65c9424b49658d76d8dbb395235d1990a8422d764654342ca948596a72b44f902658a329ecb34db60954caeb4d476322234d2551d54ae44950b24b3b4ce42bf) (br 140 (k 7 14 0x5dcd42ed632b4c947616ab8a6ac28da8d578ac0c5054732617212065d8bb53975272ab875a697b3526a5ea426dc96161354952f8dac6698a991a8c8da17571fe2ad704a97b351254d57a4a93554d4c4a9521ad4396850a7c952f66b3f1af21146db858b12b29c9aea4af45894b3513e6bb6e2acb08d5d8dca8275494a6a3a9923616b9) (br 95 (k 4 8 0xada4a91a364857646cbb2a52185a86d7) (br 92 (k 5 8 0x34d0b484bb0d340e5299976858858ca812364ad7) (br 86 (k 5 11 0x40a3a4aca50b52515085a7c50c966a27cbb0939b9254591e5db4ca350e0642d52d7) (br 146 (k 7 15 0x2f53527287a3a9a9b643d2d90c2c9f8a19aca5150bd254822549742d47457224b6924b5692c8b13889f25d47508659469d2c4bb4544ce16a19a74f328bb4543e91e538e250d3ca61b64596e8d9a649ccc99a369fa0729454ee2cabb51d0b2beb2a9c9f9b7290db469025ec56c2d7) (k 5 7 0x94a56069a91d4d54790d542ed034cd4b8aa8f49))))))))
(br 131 (k 6 9 0x4e94e59ad4ad0b3538b3285764eaf42a5966185dccd6657ca9ab2a11a659ab454da7195e85eaccbf6dc549f9666da431d) (br 95 (k 5 9 0x1331cd2328d0332c40d214ec744e84ec66062758f1513a81996ad) (k 8 15 0xa942e06a997a8eab5610db2c47f2f49d4696e6985e9b690d3c5358458ab2ad8584552969a4e15aa385af485a5e93b6d3f485972506d966b142c6d9a62f4db85b2e4b43216949278a93f568ad4b442e4abd05bcce069fabe6dc55af311b65e8e23e8909b6a7c945ea2b3165849596bd295155094e17acb2d5660a33fa1653b2cb3accc756c7c8aa3e85a4242d1f568db5e88a89da46c8c550b5191518b8ac7d1d97af40ea5e904aca662a8e9592c6173f0a31846b27cb38a90b52a3a8f962db4859719))))
(br 102
(br 131
(br 86
(k 6 12 0x554b540a25111025099691a7c40942889a6a925265a3e5da2a274bb508529938130935324a7454e22ef2229d1551ee228cb715694b4d2330c3faed630d)
(br 95
(k 6 11 0x12947c4ea3f3317b1529c243298da664850d8fa2a53b0c284a71ae36ab1218da464569653b2cbdace2a33348cc6af84a93c99a769198e6a8c899a469a9128cc851646452d4799a47354f9234661abb)
(br 101
(k 8 14 0xa12e50d247252a64752da596330ca32c6369ba5e556773d11d27e7aa715527ca94d4df9d8a94d6464f4b92a6360b71b4356e69ca49caaa26a35a8d7354cd34be964fd4b6d88cce5254a48ccd63621aa4a4b391068d9469f16f559dc54918bd54d2111daf8d727d534b518a6aa4bd4a4b2a53218d858af55316f0d13d49555a9a37212ada71f15157ec654535518bd464b7cd6461235e8e6418f6a129490a65a659c8b27c39cfd355a4370733f86f7b119869195e93ea321a5ead67627ab19a68fa47212d636bb)
(br 107
(br 145 (k 4 6 0x1298da8c7b20c90a1a2857abb) (br 109 (br 93 (k 4 6 0x2d5632e6c9b06b1d2d5b) (k 6 15 0x7f09ac6d625a9cc4353d60d113aabe4ca521c48d4e8a4d2e2a17258d2e3ea322c10d430fea31ad625e9152c56a9714325d5b588d62c53aab)) (k 6 11 0x548f69721c8f05ca2454ac49d8d8b127d0d358f6a30b769a2c27ca90eed3588d62f53aab0a5c84b58d89aa5420535bda926316e2566b3f99850906b1a37214594b143335ea1abb)))
(br 80 (br 83 (k 7 15 0x8caf4952a44193e46483495354757a548b1a8d4b46cdf5c8a35ab6d3323b23116998e6ab1218da6646c6b2c6db518e657b0c2966a07bb98ae118a6a324251a0c28e36c36da1a14b33458a31757a48d3ebb) (k 5 10 0x8358d3b4cc9727d2312390a1a11c534ec8328db64faec2edb65e93e2161ab10716d95e5d92e9d)) (br 74 (k 6 13 0x12136d1113348e42869b688aed1d1235d9b69f1b636ea2266bb46cc390a22c923e8694347ce22ec8b266a9a36c31864fc7d0d90a2443586458c36daa48f9b655886c844c98442a05115d93ab9) (br 92 (br 93 (k 4 7 0x8359d2347cb191f519a6db434999469f) (k 7 15 0x7b46c086b1a0c5b52c2668e94a8ca3a531b5391b28d3a21a92a329aa8d6228654a36a38f88da9c9d2c48c93a54a8d1f4fb6c28c51a0c4fc6d6246c9753a66ab0965b8b9b6d0d485434cd564b89cca5122ac20c8914d464cb6d62d3)) (br 85 (k 3 4 0x9f10699986b1) (k 7 15 0x232a92f44563221a64a8c2533b50d3f51a36835888d2a454c8446d06b15e8a314c325470d4956adb4cc45c8c47d5256e1a24b2150d7b4fc8da869fa8db6c3071445b69a894a6aa5b6d23908db869331c516133215e9115c55d4850d2f592bb)))))))))
(br 107
(br 134 (k 6 11 0x9c88b54e5e2d63dcfc6d47c27d625ec55974b24a9791534d4b22b3f43d962b72f5844c963255dc8c8fb6c9187b9f9294553f92a8f03) (br 143 (k 6 14 0x34d1b48c133b0cf69a8ca5a32cb7a487f1b6babd08957549a6ab632e2adb07559585555195252551d2f4a43a8a494b42ccbaaa5a9528eb54c8b55ea269a46c4a5258dc2d2f21) (br 140 (k 7 11 0x13f21e4fe3681881cfd695887b25d034ecf427b1b5a5b65ea06bb13f40d695366a46d4d50cd392d1c56850c0ca92f496c843a91a50cd69a50d2525ed30b056a6aa0c0c9ac86165dc8c4d51a23685aa53f24a5dc0d6224a96c0d9232cb75e8325471b42db715) (br 158 (k 6 12 0x2c7355253354d3f16e4562296c0d212423592628cab2eca1b2cada871b9f89ab6ca32ac266674326aa1aa31b2869995b0b34d2e46cadad68da9b03242d33d9034fcdb3262b25) (br 161 (k 5 10 0x29a5eca51d25299cfd2305252e9fa0733c293f53523a79035697f25) (br 164 (k 5 10 0xa991a06a5c555151c25e6617ebba88bb3f93a2b54ea389748cad58a2b25) (br 146 (k 7 15 0x24c2ed29b0836c0d5aa7cfc9f8db46d0b3b95334cb5a8f0ba7ac256a5c2af5b4fd1b819ec2c4b5a9ebdab651977330bb56cbf2b66ea6ca53f4b6062b4b19a85dd3c5dd84bf5ec8c4fd4d564b893a40942a8b2456ac6065e9b715) (k 5 9 0x26a2534d252a0a6b114b606ad26a908bb9fa06b926a535354b60690a7355))))))))
(br 134
(br 95 (k 6 9 0x29497a4f0320665d0c32e2a3d915545355d9133b196494cb8a851ab48347526538a331e3e4bd354957723) (br 101 (k 8 14 0x26450a82b98a19eac3290a124e1e6fa9c26676bb152a9aca1333d4e9214949aa5a4bd5bb2aef3d2cb1f5894e2644cced76a5165585350a750aa2b09274b5634354e7a4bd762beb55953513d2d2ad40962a8ac343949514a6773f2e6b1935495512a3615957614c58ab4a18c7a0c663e21f5750cbb2821ec5d265426f43558ab45e8ad4c9536194c8c272569c551ac94a94855e47195ecdb52d51a0892c9d1934c1d6aa4f67231d767127a1fae67d07f458715194b34cee56535368a363ab5622ac94962498f652aecc333e61ce4b1a46a59a69f1623d8154a53252ab54234ca5a773927c50ab55315) (k 7 14 0x1250ad928a92e65f034ec568bb2af5b8198622a94ab64622a91c9456cbe76832461378a94aadc0c4566e49b4c1adab8aa9e4e92630eb658c8d5a8f13f0d35852330eb6559b6831866d8b0ab4a14493a4baee34cc391a3e5215b3f2952323d634315628d76918a1aa6d31418a94b3b1a66198f2308397a72bb56c7c48d46499565d91f6d8326c228e94d0e83032acada0655b0c4caec8195661ac55aa7)))
(br 101
(br 143 (br 144 (k 6 11 0x16902652944a55652d69a2d33d4b54b6311b52d2549d414a69b5513d4954a284712961055f8d925ae8d335a269abb) (br 109 (k 5 6 0x5351529a8ad5452e9aada2b3915ba18a5a5a2b1d) (br 94 (k 6 15 0x48c4555912499497425a4a3b0882a891d5650258d24456937b24a4953d466a2409635d13d2a250d36c64571a535651849ea4aa12049eac57753) (k 7 13 0x52e2abba46a313b8aa5b7b13ba6a2aa5a467f08ca4a88d749dd24254752d52544a2353a685255d4cd345ee86b3c76b624ec9af7432875b27b1b4ed6713b5d93e56d4d4a4b51d58c8caa2a1d25539182c6a6b3cecb7c8e2ac7)))) (br 155 (k 6 10 0x4d45ea6b3b19d62e2a5255da8c8c35942699355dc2c2c67ea8d0d21302b88bba8a2258869a2a91aec8a94294ce51d5e929455439fa4325) (br 158 (k 7 13 0x5baa269a4eadc6d6b2b68da4f0b2ba27e6a2c57a6d9518ea73431659cd4c56d4d455773b2b2aa9555263a554a50894fe864fef247aab3558b022b6bba2b3554cc5d26820a58ec2d1b27e4fd151eca555cd42b6768dd25530bd1ee6adf508ceaab4d5a4b1aaaa7cfe4319) (br 161 (k 6 13 0x4e55523a10e5597ab1604add04a19aa762c65a43c58a9a88cd55d14288a5463d4caea6a4e6a6bd36e4b0b08127f716392a142812c5119a91d5e94d1edb729) (k 8 15 0x135474284a952939285325ea3a5557996c2c2aa238db50c2e6a47ac45da3abc85ea7ebb4e51d5d54247aaa58d4418550a658e2aa22942c72a56227e97a72a12c57a5e45598658d55b617aa1143799ac54aa94f9ca5e2ab230a359e7e9cc6c9ca9a204b19d8b14466a4ee7f5b5d8204bd2c66b234bc4094258c6c284b19acec4e64697a76b734e5217391d5c91ab74f49d532e256aab3b1559da1e91cb454cd3ada4739858c74a5110459fac49caf49cb6e2b2524a48c34e768da475b1352f4a1adc65762c4a15451104130ca950939478dbaac662b49)))))
(br 140 (br 86 (k 5 10 0x3ad84c95041c4eb3512381a3e63ac422b4181903529578e9925254254a6abf) (br 95 (k 7 12 0x13a538bd4d62aa324c9a8a350c9363858e9a49b271b90c2c42c9329d468fc8c9aa42c314e8e852a8d372dc64c6d238585ba7ca0d54a124a5bb262b032165663648d0bae82548b27e9a92c6d2390863a8d6348c91a2a52c6e9228cb99a92146c8da8e06bb) (k 7 15 0x13fa1a464b8ae48d621b49748cfe13558d0d121b7432c5268310651a74bb23a648a32ad7a40c934f9522174d216298d6a1ae73f27e51d3c6fa075b6d8adb6c9f5da9c28d0325d4e58a468f1b690832b210e54144b4b4d56d234a91d2c6eb1f))) (k 6 10 0x274ab112529259195a888bb48e9246d3b2a50bb3b1c20489aeaf42a45da1661a854a267254bc51d46235771b30d1321))))))
(br 134
(br 93
(br 95 (k 6 11 0x51a4e2656f49e472f146b6851c564f25054dee770724693a3252b2cb68fa5291a14acb93d2cdb16d4662b03) (br 101 (k 8 15 0x16b1556d3722b2747c59a62285318a8244a3151a639932419ec2450e5494eb34a898a7a9526cfa27b275ec48856d32dc8aa629b5a8c59064cc547b4e84fe323893669a4e8315293a654a1664fa7f191fcb51158cdec5193e9b2de0f3b0a551b06a992f47d3741da634d6e4555bb68d370db358c9fdcd5393d2cb7907b1a96162a5aa44da0ed32aab9a3b2725e58c66b652d1d2d2a5a4f5bb28c4aba9b5cc5297b198a89fdb4b9c9e5323) (k 7 14 0x5ec9f15b3193f2306327e46b1d2cc3232a5b6c29d1f9791f29d4626d2734e4a6f8d311f4f5a74b0c64fc8c4fe333b83ae42f68ca4f3b978bda4f2fa984f5152565f1912fadc9db61d5159192f4dd1949d2924e8fa6f3b25e9bd8c47d2797d4cdb48d4624610e992be769b13681c9cd392867d3f636325a91926cafbdcecdb34e0eb3)))
(br 138
(br 105 (br 63 (k 6 11 0x52d23185bdb3eb1a9654d3d52e5b3729a9c8a192c7c5696e23c955a97acb14b569b7071374a531a5a46d7) (k 7 15 0x2846596a83ac41c6820f25ab2ca341cad588bc388a216acb2dc17ab562390978daad32e7628883a4aa6ab4a115a2aabacb29a92b5cea1c4510cb9d8a2b11cc7c408ad204a929682136ad35ccb5890c40a824d1022a4a5a086d5088d0ea94ab4b55895c508b11e4c18549d54d8fa8c58b1d5a0d7519425698eb12051a5e984418ad2bce25297a468a22b4954086d31d4228d0732d626b)) (br 101 (k 6 13 0x116acacebdaa523186b6d2c98962245314f4b15a8b54ec9ca0a7eaba629384ecb552cfe8fd04914c450a62a72c552a31195b646df) (k 7 15 0x49c4dd5e6396ea78b729b192c54f030a38195e20c14e52c0cc75191e9b4e962bf41c9c9574dd6e2f6adcde4a2d4a991b5c5bc6b97a4a24aa316f2f81a7a538465465bc0ca958acc4dca129d4659962aca5e5f9415153f2ea5fd349fc94df91939a5b0c6b97e47851a9cb3839bedb)))
(br 143 (br 83 (k 5 9 0x1071ee9659a4630f231ed072ccc354a8c48d4697) (k 8 15 0x36ca596219659ac552a30cb2b56a519b659c9c9712f50d0729696ae90729672294ad35d2e4950713b57d9683a948d2d41b67694ab562d3050962ad699466d8b75997ec70ad2f4a515ab169852ac455549842b40f536459865b9fda693856b4cb34b87f2d53925c5c9ae659634b49d4632d272c55215ad328cdb2cd8e75092ab4bd254972942892594ac492a7275699ac2d64e9192e6d93913d27518c336d8e9d)) (br 163 (k 6 14 0x16257ae4d725256811d5ec1dbe57b6d4e58d0d5306fc1ebe93d2d3b276b30a294b394bca1a32ad15adf538b293a5a94a9fa8d6303) (br 88 (k 7 15 0x49d212ca56a8275189afa5eac94416b316588f6d92e598cb1a64eab6b683cec28c9d6595a87097a7283dd48f3aaaa4e89cdd55d2764a3e99625c791b44ba0e36d544b8c3252744597ec7568cb2b5252446591e83aa49d31d2a1b6d728691a0e9fa4a9cb2d6b29) (k 7 13 0x12141d394c52d49cc892fa08a91524e94a5a93151b2d4f4319657acc22d524e946a5a4f3b0df52d4edb34c0a35697f435b491ab77b8196628659a473f43c91a96a337d961074a97ea92b4af619032bcdf6d891a6c8b58d5b52d3b1322855a4e54b6b97f0313b48d075a850a5552cb1273d92e83b6d3b29))))))
(br 107
(br 105 (k 6 10 0x1433d12f210754854b2724b91b4e6633d5e94b5653d4863a1fd6b0b24a81a52af96ab108dc941ae37314660715) (br 84 (k 6 10 0x8593b032cc27487a664bc2e7abd23e858b19eac23e95a5ead42331b2cd33233239f888cc471465b60a75697b31466071513f4866e8fa331d) (br 90 (br 88 (k 3 5 0x4a8fadb4845b94703) (k 7 15 0xdb474bd0bd48536659b6081929c4b92b4eb0b0ca9e95a24adb3f97a494ad16f3181c541470332c8aa72db196b0accbd4864a5c903568db4867a2168ac0e6e2a6db2f5218fa9c2452192a7a3e88d5c95a9d)) (k 5 11 0x1474649284d8ee5fc954f4a8afc955a29c96ab63298c551d))))
(br 131
(k 8 15 0xa73faae51828d764eae4a75ab6c2d53d2a3318d8b52eda634cbf99c841a733574db48d7658accad06da733d32cad6995227adb48ccb14aaf2d4a9539254642890248a549ea7e9b28499acd76484b92445d952a14eaf413a53b6c51986cb2a4b31a699a47215a852dbe549669195e99a9c989239289b59a32bb2757a2cd5b2d286619661b65699659a363fcfd219e9439495f56cd30bd59cdb9e9a65cd2cb348d7607f2cda6db8fc745183984a9fca728546a965854ced1b5da66618659d45d95f3b4cd6613334d2b311845fa445999630ab499898b4cb3a9a857a1c428d1b9893ea917a6fc645e93a2629ea549d5484d90ea358d6aa7054aee76b32fdb715)
(br 101 (br 143 (k 7 14 0x1628ab4cb516abb49c1b5153f93d8584890250c9450cc5190feb4cf5764f53a10248c64ad285524f4655aaf40a752966b4cf57a166bb28c5296a93b4c2ecd352c6e4b210a1a7ab52ce4e27ab552d464548aad636db) (br 146 (k 7 11 0x12d4f47d2d485ab49ea2a52891205315d90b4f515698a52cc4a94256c542cca551acf0b166a6a2b3da9af449d7a58897a7abd5d96a59cfc1769e9a6a54c6369d8bd13ea51ec93ace17210a75a9164553a454a52cd46db) (k 6 15 0x5fa4234cbb2767abd0d355cda939761e95a244ad14254ae25155798923535e8bd27cb9a6e30a9e5dab24c56d5cd5b97a7a58aa44c57adf9f86f87f51a54a56dc544f4bb9f9b71d))) (br 95 (br 146 (k 6 10 0x274b114a6d93390a3a4eaec40d1b85a7a8a829547034853a588454a55195a9d2c58e216b340d2328d1d2757719) (br 152 (k 3 4 0x36d032b4bd) (br 138 (k 6 15 0x46d0b8cb1c2b5795055b8d9415196eaba9e4ed572af5b53cadc6e7296c0c4e63288b6c42d33639b73d0b781a3f37) (k 4 6 0xdb40d214dcad2168f94ebd)))) (k 5 9 0xa342c9d29c47d8e81ab42869bcb53d8593a4f63ebd09eaf4ad8594e5d8bd40d3b1d)))))))))))
  · exact (br 107
(br 131
(k 7 14 0x9f9172f2731d0bd2d4c99fcb44bcb5574d1bd9171f0934c51f0afb4c9398c54699272da585dd8d315ce8f0b09fc850b47da7530bbb1ae64d8992d546a9cec0b1b19cc935dcac90a3e24296b0ebb1776395a2ac314f2f6a7cb5764bd294f52d698a496a9dcb6ae54468b4ca305a9372d5dc2e965fc4ad76519865aa9f2d56e8b23)
(br 136
(br 129 (br 155 (k 5 8 0x15951c57d199f90b98912d113f95a2698a437915998a434f) (br 137 (k 3 6 0xb3947bba632b55d53) (br 133 (k 3 5 0x9ca6a98cad53) (k 6 15 0x13d4c4ad8b4aab5157e568c95b4ad55466723767b19cb728e52988b730ca39acfcc5ad64d531add5c9aa624c53f95a434f54c5aee64c6b64fd514865747)))) (k 5 8 0xbb34cc31394dda64c547132c696a632b29b2105da4d7326c5aa4296b0e573f))
(br 151
(k 8 15 0x14d4fd312ec9889b93c2792eb7a2e2a96a7f4b2629faa76b2a7631154fe975b1265b8a714e5aab5766183c8ceb1a5abb1215dcfc974c8b148453c554723098a64852dd5d53ea65188d136bd324b12dcc1ab68f116a369cec09748d3a339170f618a6ab691c3d454e6c624d731168c92ec348e7e58c3c9170f2c691cfd451525b90aa9973215dcac30e1e15262a6b0f55ac622c9711639956b710fada3da61a6abc553148d4713)
(br 156
(br 81 (k 5 11 0x4584dced3f2e5375ab4d5330c475354a67e9bc0c8a91d2b66313) (br 76 (k 6 11 0x9729b6919b7d0d1626568fa3a8d11bb525690e942350b4bad29f921a69215350b552a6399362c4bf8195611eb12fd861568b1fd0f30d0389ad44752ea692b44e6345) (k 7 15 0x14d22464a9e539a31522a53663451726894f350bf4699269ad4949032ecab30cd3113135a8486ab3f4c4ca5353f9aa8a276d342d0323e6894e5ac4c46b0e2ab728a32a6a8a9132fd6a6685fa351d136c9569ec2fd7a24cbb29cab588c2cc63a0d65fa268d083448bebd24240c749dac56e851864da7655a16ab8bd235512c49d8184e987131ada624c9b34d5a8f)))
(br 91 (br 176 (k 6 8 0x4ad2948c5a98b2127a90adaa4cfc9ec3c9aa3e85c54ad91248d135a90b48d35688c9ae92342e9f57) (br 181 (k 5 11 0x1632d5448a9626488bb2cc468c651d0bf91a7a9fa3a95aeea58913462a52e1f4d) (br 186 (k 6 11 0x4ed378194b56e27312b6476073f12d4fd31aea9e26d6b2329e44d3d4d5a31508ccc4aed4495a32d13c8d15f94619269ced3f1732b47e422143dc84ae9874b0b998a433d878d14862b4d) (br 191 (k 6 10 0xa796a68c8c5597731246a2d6c5d92651a5b151a62629ea6b232433b4de06484913462a4ed2952d354f61f4d) (br 196 (k 5 8 0xa796a68c8c9d93b81cfd5b16a68c54a8a2a29e71206a720d499085aafd21455a34d) (k 8 15 0x48d0b3455d146ae8469c58b474c5d8ad416303455a25aab443d5b9191d2a24ec8d3f8195656d2389a16991a24c9315aaca4c49bada9ad457e0f220a6b519e94616aa793264ced1f2065d9732b909234868a2a28c9e4a324669c867e2445ea532117a94b462a2463baa65cc8429d6d2e656add2c90aa33d87d3448d0b68a9e484ad5a8a5ab72344d0b4c8515955b6b29e96a7912268afca323e30cab2ed0395c849094b56535389230f24315a6e7426c58a14ad5a8fa52d2344d0b4c845a1e3dc0d3b2ad4b44d2342da248e9e0eeb4b2aa2a2b5943cb694f3baa64194e5cc848aa8c81a968aafe9b93)))))) (k 5 12 0x584d10a2c2cd34d51998ac24887921cb568c0c40ec268cfcb08ab34e630f))))))
(br 104
(br 131
(br 111 (k 3 6 0x930bd2e6728ab6d23) (br 138 (k 4 6 0x126af2fcdb17ab2a9a94b4cc3) (k 6 15 0x14b2964188ea42a88b52c4b98fd2c59e974316a509624bb6e72d34ed2b48c127395790622c8319d7e6d8486968fce5a70b12b9c8a1ce5a6c309754c832973969a869da565385496e5798b2b50d873f)))
(br 136
(br 144 (k 6 11 0x12b4f54551d2747c40d7b2db4b3165623f479388517253ad6729ea8b4d041e0ca75cd6395986a99a73f) (br 129 (k 7 14 0xb730cc5256a19439b88b26d6e6f9376998650c43a0d4f3f0add0d1351e528e94d9594d4a52b9e89b0a6cf63aa715b52d4f29116499365b9872b9f853d0cd3979ec50d47949475367a29e7e8c91316ab11e6564fe5e4ae4e9714d4f6569f82fe3ab5616729ba4e97a242c5854e54718e6dab4ea4e5472b50aa285f61c85dd5274fc8b15ad35a93f34d8b31) (br 147 (k 6 11 0x6697e931cd6320c4acbf498e62fd06ab27f430af4492e98b6c9fa62c991a5b99ac3054a14ad5cd365b85bd0d1e5148736cb19b8db2c63ed3) (br 156 (br 159 (k 4 5 0x1372872b30c2c5534da6ed3) (br 152 (k 4 6 0x1752bd9511b4507557aae44cb1699beb5) (k 7 15 0x57b2655c4cdb30cd361430c89ac6619b6afa8697a58db2c46da3b2f42d5344d434dda62ddbe4d4ad515552d55f5b2266190a10b1336cc34b9b49a8ea428754756a890db95a8e37e6e8f986296b3ab6b1c7d3754da74d))) (k 3 6 0x19a9e9372b24d53)))))
(br 111
(k 8 15 0x13f227069aa0c16aa720e7f4358c95a628e9539784da245f4c64e4ad3790a1e2d4bd29e2adb15a62a2a5596a4bd2127e3d92f29468a18ab2de569bca4ea4fc9745502242a72a4b7334c71215396e63957594c8ad29cc52d45a98a5bcfd770a72a4ad6296b318e88522c91264891312255645cfc53c5453a5c20d164badd7b03093a3294d6d3636ccd4853f9593923298a573f226870b09ea5e522d6625e9318e84bca57d4753115b5de5244a625ead44a51da5b0abe9294bd71b4cd6724768a2624c9129b1ec8b16adb8785ecc64229f298ac4c2b61528395a9d3731e0723)
(br 91
(br 166 (k 7 14 0x17f0b56c638af4fe4e484bf85a4c95dcd532e73b27f4317f232728e8b52b48d18a3a96b1d3c92b2788e9e44692250952398ee5599c4994e8a96a8b5f92b256a790c0c3ca868f9153590690b4c95a3a4d4219a6459ac4f0ce45afd1ac3) (br 161 (k 7 15 0x129819a691cfd4512f2713f55e7a8ca6aa29598189fc0e52a8a727111330d2b49d0f13647c0c5b4b9124d52998a47a50b7a5233aa33156c53cfe0656d3f618972253f698a2a7257cc6278f056a72a8cc6069fa473713157a7e5444dcfc7b226070b) (br 171 (k 6 13 0x10b10358a4697a429b2ad4f34c6b23a2d672a2a462fe41ca5398aa421577f26ccbb064753e1f1326e69a9e8f04195d6f81a4ebf) (br 176 (k 5 10 0x52d454fd1549c95a1f210bdacae2565622eb5b5a469ad5554fca5a9e9fc56525a5154fe6b39) (br 181 (k 5 8 0x1718eb0d1334c0e499227595e889aa269af6e24fd315c57d588b55163b39) (br 186 (k 6 11 0x13156d454fcaac55194848591d4d571d2af247c4696ad2935bcd6cbcda52e4ad3b54d0330cd39f84c97b59476624a53521489af62b39) (br 191 (k 5 15 0x515154652149c20661e1c6725dbd5ed6f43cc7458aa96b5b4c6a22acc34dd5e12eb1475a739) (k 7 12 0x4ac45a7f0313f81aad1322687b4c2f45ea14b5516b215ea89a6bdb89311165a99b71588aa96a974fcb48eecac565220d5f2bd3f9a9134fd0334d355163b3924e8aa32908476b67b2aa9acfc5aa42972529ac567389))))))))
(br 86
(br 156
(k 7 15 0x972265aa2c9d09749a864fd27858972c4b92d6064d50b89aac25db685a7c2c60622c9d899b6a71064562626e06c71133a9325eabc11eb92bdb636d1a47e5e2be2631cba09b50eb68f90689af4af2e52e16750d366b175379fa622e29aa26bd31d298a89b2e53f1f5154c562d3)
(br 166
(k 6 11 0xa1aa69da6d3747d2b42d2313a5e89b4dda6559295853122d4e1b7295a8266b69b20d8f030911a52f4f57a53e5315)
(br 171
(k 5 10 0x15b4dcaca62a2a468ac4c25c63a269b9a73181a469f91348e1f43)
(br 176 (k 4 9 0x1271a73124e9892949e7ea2a469aa1f4324f59) (br 181 (k 4 8 0x262bcad3652628adc49914b4fe631d21f59) (br 172 (k 4 4 0x13148c4dcbc91931699b70f) (br 140 (k 5 10 0x6994e93d4d0f4fc9fced2b48c9fa5636c8731c9fb34b12f6069191d2f5354ae1f43) (br 180 (k 5 10 0x5c57d21e9f97a93898c0d3f2f523a1ca450d2794a3449d4394929bea6493a5335) (br 184 (k 4 8 0x1312aac687953cd3576634351527) (br 188 (k 1 1 0x127) (k 6 15 0x4bd23085a6f1d4a6baa5cc4ada5e5766399094d0e073f5152745456d2716581cfd23a1e448aa7e49d23a1e24b297a43efa4f63b81)))))))))))
(br 76 (br 161 (k 5 9 0x40d0f0bf36cb14699a564bd5f44bca5a54291f5f529aaa8b39) (br 166 (k 5 10 0x25f0349d7e63a155504ece57e23552579d515122c5) (br 171 (k 3 4 0x44d2328a8aaab39) (br 176 (k 5 8 0x46ca54504ba3672aaa8b5915e5393ebd27eac97ac5) (br 181 (k 4 8 0x1214553108fe144bd5545ac84faf6fa42e3b39) (k 6 15 0x27f294f5555151527f210674fd8b3149c2354e6693e509295f931589935fd2f6957a2c6a9a969da0685d6485ac44bca6aa12e9fca4eaa29292f62a234cd5163b39)))))) (k 6 15 0x1d535272b0a2469aae2d4bf4dca781a4f4d2564d4b55ca6e36caf24cc353cc40ab2bda7396dae649aa6a1a7624d0f54e5634d862ae4f5b206315a715)))))))
(br 95
(br 131
(br 93 (br 138 (k 4 8 0xa35396b3b16328e96bdb0e4596b0b) (br 156 (k 4 9 0x12bb1d74234ad216c6a71ccb524c5a94ea3) (br 162 (k 4 7 0x2c52b52cdb256a4c2c3156b29eb2b2a232d) (k 6 15 0x4b4a32da62a326d92b85a7642d5f6328f9f277930a791a764eed75113bb1a3e97946a4e1c96a468fa5e6ddbc5195146646a39b7572466da1651885aa32314c7316a9328e5b4b)))) (k 6 12 0x99083b1a2d935ed872d495b0c9b2a6b18a9ac62545f91a2e174b55cae94ebc8753351513b48d8b50ec6456975d12a5ca6eb585986a3))
(br 138
(br 91 (k 6 11 0x5d52d44cab11f89956618a7913c3ce54d85d2c42c934c8abc38aa4593715b2f17fc3ce54e22cad5a9870318727) (br 106 (k 7 14 0x85e95895b48d206c516208262c8489cc53257c9ba9b0b45d742be62c853529a9aac7374be062deb1c64c591845a8e9b57c9dcd4c58984853548cceccc0d6f2df4b58c5fe078785d3c9b8be26d0b89ad426d195187b52db65ec7320ca348d76a7) (br 156 (br 97 (k 3 4 0x89d2d6314703) (k 6 15 0x40e262fa6eb515a5da0640d46a70b6a922b94f3b29253ded3781a9661d6fa9ac65d5632a535898499774b113a59ec8f2c6a385a5b4f)) (k 6 15 0x2349924f6126ea117689a969d96d2a53581854ca39d98689db4a399298aa41552d5d8ce63b15274c84c94f2314645ced133d8575875d8ea48a650a3153549d195690349d1f2f))))
(br 145
(br 161 (k 4 6 0x61abd57162c72decb9265a98727) (br 106 (k 6 15 0x53c64b718a9794f29e32bb44c95c2c8c96e8594d4ee9e26a8b30aba4ad375bd6955d0b5ecb7574fa544c542d325ac0c518a34ad36544c54bd355d96b2d6172d17f2e537ae96b27) (k 7 13 0x2c64eaea509755bd4b55da52a4c54d52798c0c58856cb6f640d8a2166a98a324645bd5262a6642292992d4c362e4f2f0458fa5aa8eae29ca89433714ed1ae76f2df2f55e06147579690342cb530e4eb7)))
(br 152
(br 129 (br 168 (k 4 9 0x12b53a6e8ea86abadc4aeb23aa9a8ece495) (k 8 15 0x4442d6169ece52f2ba90a4e296cbb156d4d527979274bed649d6d44ec226b2f2dd4b44eae4f51354d2f52d6f5a55749e2242cb59ce1c3e98651535314888a75696e5f0db5a8b76289ca5a22a1a5e5b90c5ea24f24452f224431325f45e645696e31e5eaba222dcbe1f4a12b4569325f4584596e5f2864de169930cce29c9da56abe1c52d8785a7ab7d3caa26eaba2697a86ad25ea1a7285a6462c4485adc8611d56d34990c95b91e4ccbcab8cf434e4db75)) (br 147 (k 5 10 0x54c2ed070b24ca32acb5126a9b6c544af6d96a51d0cc3) (br 144 (k 5 8 0x514b52bd7510b4aea65190b31626d52572f0c34ae96b7) (br 171 (k 5 9 0x28f6d54673134bd431b73b054cb56acb5299dae6bb) (k 7 15 0x226a1ce49da870b5454530c89b06a9986a1828b0b2aed642ca74f56ea8c4cc350e7222cab30cdb39d2c16f63eea57a86a8c4d3b0f689a7655cb69652e8a2274b4bd86a32769ba5642d2f2a68cced2b9caec2654fa182570bb5aa3132ce95d754f50e72c7)))))
(br 61
(k 6 13 0x27297a866195f6331cbb5455752c2acc3958b585c9cb98db464d5b193b519862ba5aa5f631325aa8c2bdb65a94743256c39394f2ba418e64987320db655d8c20e16a330e734d)
(br 166
(br 162 (k 0 0 0x0) (br 47 (k 6 15 0x1110ceb596e9da5f394495f4dd3b50ea3030993548ea86979328981aa3631162d89e22ce65dd2c5451181d5c2529944606c713b4be06ab8d54457663c844eaa210699c3899bc833aed6b27) (br 147 (k 5 7 0x9d2bd12991337914397a224ad4b5b946c31722dca1b6a6e48479544b94dca2b5) (br 129 (br 40 (k 5 9 0x6046116e4c9ab21544a885bcad6d50d064bd4ea49514be6e89) (br 33 (k 3 6 0x8ca52915452126f11) (br 26 (k 4 7 0x14e97a3a94a4420c8423e56a1a6f11) (k 6 15 0x50ca5195c4611ab211ab512c2a893788a3a9792f90a244ad4b4bd371aca74588b0f88bb1aeaa889eac689544aa545114e8648894353a92419514466e27)))) (k 5 8 0x93216a8d8c95a5f5311985a8c5798e272d54bd115d92f4f5472115ea1946c3)))))
(k 6 11 0x57b1c97939c3b33031719c93997a864e53d526c363226a1d5c33e63d8caf9cd2ca1d445270e5793a2a2834dd6d525794c9035a8b75451161c9c5788b2d61655a5644d86445574bd772d)))))))
(br 98
(br 97
(br 131 (k 5 15 0xcd54ca395e133112f65691cb406b26ca74de7ebb61c35976df95814ca75dcaec6699b6a9c8515) (br 111 (k 7 11 0x1b63da0c2555e5b9323f84c952bb0ac4a9b666d8d0625c488feb73bcac2547b5a848a757a57a3c0815cab69bcacd62e6861552d274b52ed2a5452d12240a74a16da6c43d452bd2db485ed452d2be624ae464acc9ada2b13) (br 136 (k 6 11 0x53d4726a97a2495a5e970b795d35310da3b92a2d4bb6da5e1ed9b2724ec3d149b895ab6a753c9b4de073f0994a4ab4b96f49e6234e7f2d24e8f927a6864a5b2b54e7f21) (br 161 (k 4 5 0x3ba3c47c3d2d06d8788326e4e49ceeb7) (k 7 15 0x6b43d1525664ae3211dc90c0c242a71dec69692b56e7e4ea6221ed3274af22a934b51e56d2b1331333896a9d3744d1f1214492e98ab68f389154b52727e29d1f19d7693a64f626303454d343d272c69f93a994292b14e4da6f0344d6f2f)))))
(br 111
(br 93 (k 6 12 0x4acfc90d4c4fd53a7ab6a725b070f62bc37154b92450627caf244919ccd616739973214fe0e20d5341d372b095a850653a0edb0db95894a576324d2326e0f0b) (br 109 (k 7 15 0x954dc5d52d988c920ac230a423252b476229b05d464cb4f24bcc49127536ad1353a93a4f9022755aa12b649c7b4869a1e52d98a0eb92f45466217c914b92b3349bcc40cd58656a395a63b19270796907909374b4adcbc97c4e2aa72568985f18c8344d2b5697ac7) (br 77 (br 129 (br 74 (k 3 4 0x29a4ca9cc7) (k 6 15 0x2628a8c60c6a992731454971ed4e324752c88d354da25d2f45521274a12e50225eb7484a12e58e790935b86d53c4c24d4e639726b)) (k 5 9 0x41d6d0710e4ad0c204a96498e5693587931485458ec4c1cd2a4c50f5152156e272b)) (k 6 12 0x2bcb731c96a428794e63c4c0f2a723cb64fd2313e5b0b95392e5b8ec9592d0616e838584eae4ad1a427ed6198c6ada9c544851e53f5393a9331cd629cc72dd0b24ce6256174b91a54e8344cf703))))
(br 83 (br 109 (k 5 7 0x11548490a4d5320e4de2a90aa641aeca193a58c8f2765e4dd2f4c62303) (br 137 (k 5 8 0x40caf43c5be6257cbca1adc25cab81a5a9895f11136d5) (br 85 (k 5 12 0x2644fc7b95a3ab703ccc47133606ad066a5e358b73f2553125e0696c442e606bb) (k 7 15 0xa6a43a356c96cac9795a214adbf96e4b50f95d4c4b656456a6731aa5ba2283096a7e999786d5688aa1e6b255aa0a5aa2b1a776196a6eaddec96e8c4f55152cb790cac9f83c8c2e922668989433d1264dd0c3cd2d213356e06b4dcbe66a64b70993c8999f93a5b92a9b27e9323e5e48497a6ebb12e9326e2303)))) (br 90 (br 131 (k 5 11 0x29685a5a9da46bb242d32dcaf1a73f1924ee5315) (k 7 15 0x44c8725c4daec89a4e58d87819a68f2b61d54212f4da875b4ae624c66e47ce22be26ad095a6e8fb6e4e90a169f89b23e068988f1729b4851f243136989b5789b5dc449b87711f03558be8f90343e261345f48481c4d3626c4f33576b7)) (br 76 (k 8 15 0x3356e1375ba9e509e4954d8d70313616e4a92f284d53ca6d8e4bc4c26c97819ec4ac9b18f0b2231353d6e5095a93056cbe9e25e8925e399ec97958a8a530353d0f4b6869d91150e162dc98cbd1189aac87a5625d31888c752c27686b1aa64992f2726294c0d0f56942136ad5eb6c8896e26eabd4c8312a97c8cad02fa04f2b70f23592b0316f0b44536444d548d2f1ec91154cd0f24aa6e5620c9b48e3e2769584f9cca7632569306b68d2b26c9596c8e0ebb) (k 5 10 0xdb31c69843a6d1f5d98ed51a626d7663cbc126d397a3c26d1f5d98f110ad6993f07))))))
(br 92
(br 90
(br 136 (k 8 15 0x3351357ca59be5d844d5b39474bb69aae50cd3818accdd2b93cc429c9b57986225316997650d134dd2b28669cc497818c340dbe0f6a5a5e3c92a9b47c974c64f5b1514d91e8f89330e56a1951d292bae89ba9e8f89353b6c9ba8e722bf2b34c95c2d2790d3407759d5343a5f3969851ce419c7f9ca6ca727db65da564e52b25cbb61885aa6a330dbe42cc34ae43072ce4de161370b30e9e1a661a6e8627cdf0f22349d4aa6e5615ad32ed2b30e0e26aa1c0d4f3f) (br 106 (k 6 12 0x139ad92ea6a0f710a744d2b47cf69192e83a8450e4e87a3e9689395a475108f4aca717c97a691329e464aca79f8d383c8441ca76d89e0f6db519075d86da429b23d0785a569192d43e2731) (br 64 (k 6 12 0x2263ba6adf11291a7ea3085a3f4354d2b4ee721a657ce6962738127295d45219f90b5452196848e43294ed1b07) (br 70 (k 6 11 0x26ea1aa69189aa6c7f61a264ab7c6f8c4938a1ab63a9490a0db87ab69a2b2ad9ca0f31061a474d6f8694a60f21) (br 142 (br 40 (k 5 7 0x274d31d440cf2256759f9a7311136f91e296a1ce5a583d4436d0b1060ea1) (k 6 15 0xea34c8b395646fa5e4794d21661ce53d83c843ca7e94826cf289aac9f206db24c8534c53a8c9cc1cd331053a26df23c50cc39c87307388b89c4695364218d444e4af83946a1)) (k 6 12 0xc328c5467296c1c49e62ad0712166237ea253c4fd23bab7c6fa9f574bc96c1c6f89f25ea114666d4521838a39fce65241c81aba87a4e43d274fe6b311055a5444e60e4ad2390aa298ca69a75))))))
(br 111
(br 154
(br 152 (k 5 11 0x513a9e410b033caf49525667544af3549bc9c8ea8e619773f) (k 6 15 0x44ca598697a5687a2650aa296da412f334d53da86724e62250d134452fa5aae2072b257134dea293d6c9792b50e1e4ad3793d34546b69ba8650e165dcfc2075b44d06859375197723))
(br 106
(k 7 12 0x11327c4deb63589f484f691c0c4de4625a91d0c8f020e629fcb503a1d9e160ad2565a57cc52148d0389a8c26c952b4a728d121475119c5194f2d2be624b60edb083ac73f5cc42e429ecacdb41853cad0ba99461d646bb)
(br 74 (k 6 12 0x49d1918691c85510bb27cab41aa6519864c52d6d855986adcad2f4853181a27111566d94636e0ebd) (br 66 (br 170 (k 5 8 0x1239094236d194869a8d2e2a88c290af44689748d7a8114d25d1b11) (k 8 15 0x818caf4ad23288911a89b13890254491cfe428d18148959b8a62312bda8da419c5546a8450a744bd86519764753185a4624751103712b7114c60630cbb28cdb42d23938449e5190f2176c354d239fa34cd90d94a8ac62475158d1a508f2545814444a4eaa14ef14262bd4847a2a365486322b4bb3c848af4ba34919409422a21e52f38ca53d2854d468bb88ed494a7a8891193a1e9888d33643a512e14b10e566b619465daa64ad3185a4614236cfc9748d312b60628f29475312f61e18683aa685a0689a464ba364375)) (br 178 (k 6 14 0x29a8d204ad334bd25a8c942cea9a44e224fd4d0844920e89c449fa4e714b4a68e3212851a674288c383dd49393b4d5e9211c51166894a9a8ecc55a75) (br 58 (br 194 (k 6 13 0x98aaaa893f48d072268d4c4bd2b653755f4aa89cd2cdb4851a5e95b4d2aab8a4298c7436d2144d1b11) (br 202 (k 6 11 0xb8a5aaaab4107baa858194ae29d32250a428d0289223cdc5a198aaabd12950a3298a434d12d41d3b11) (k 7 15 0x1552463689589090e8d4dcfc6da5a90c1ca5c8d31ba96956ca40c383af494a7498a46adbadc443eea485555e89ca844a523bae05514851a56d3420e91d44812077107956cc446c86eb1d27e8388340d134699b11))) (k 5 12 0x27e5251944521a6a345351b2948c812b4cd246bd)))))))
(br 97
(k 7 12 0x4c55b0989d44325d7a4aa8c87a4e51d34ad92e9889d225473914d4683da34aa3e84fc974c65236e9a29b5159d568d428311549d4b48f28d2b1106b469024e451d34b113994aca121639ae9a8d3a8a6a528d25ea6946759a8c72a44e52f50e5226b39af86b2445da6a350ab712a5d90a09d6daa6d32d250caca32ee7307)
(br 83
(k 7 14 0x2897711234812f436d23519769f858ab4c3adc4c652555311547925c8955c442ecf24ecbe062c43fadd4d1272f2ee1e8514d25c9d2be724e54da88a1a5f0348e7e4be1e9693925b11536f33512131921419462ec9b24e4628d2d2bdb62bd2189a1ed5)
(br 62
(br 181
(k 5 10 0x10b0ee9ba0e4391e4fd4663b4c51a0edb2568fa0ebb)
(br 188 (k 4 8 0xa4a9b655545b91a34c69a2651adc8daeb5495) (br 195 (k 5 10 0xd54bd765b91e6dcac4bda6519b7130a39ca4e96c7c53e7307) (br 202 (k 6 10 0x2c55a6691a2a57a4454dc29d41d54d446429fa0765206908bb28c9f36c87ade9ed511190a7e81a1e95) (br 209 (k 6 10 0x4c521184812c444e0687a42d522294d548ca0e95162851a663863b4e722ab39a5a7e4ac8f44e06879214465b4f) (br 216 (k 6 10 0x61204b1113552aa58a549390328d6ed52145d8bb6998e446069fa1e08f69b54756949d556721d5192565b4f) (br 223 (k 6 11 0x22375534484c63a91343a76a6b549da535514683a5458a14214b19c92f535079084bce50f48487d3507b88c72de62206bb2de234f) (br 167 (k 6 13 0x2ea5690fa696294a22752d296911aae15a520696d9436d622e8db5ea1488a54509625d93f40d464f90f6d89cb4d3f43d6ed5) (k 6 15 0x1115c5314846120491ac44455a6693b8526258a4283921524f2c88a25c531b491a41d691a69f94479234a634cded522294d5451a0e9516285)))))))))
(k 6 13 0x9c9277b59d534fd21021cda54b55364b4a956aec1dd534fc4ac85a6a327c0c3394da4241c7b5192d5db6cc71ab0f))))))
(br 86
(br 90
(br 80 (k 5 8 0xaf6d9468989ba271d94b4c5da649b9598aa7e87a0626d1f22b3744e72d5) (br 136 (k 7 14 0x20e42ec6af216bb25e36ca38f898ce6269bb4c89a5e9b88e2f91e83d5c6da56899565b8a32bd076697620edb28d136985fc95ca99b071a73196d2c4c6265d9134b5a74509556e1669cfc50d4e5b95626d7614f3f6697f1c44d957134dda70303ad6cb7049d6c976d97d2b4d8d342d2b4788736ccd28e3e4a93f0bbbccc447a266f27) (br 152 (k 7 15 0x1435395f1349d2b42c26d4f0322640ca5cb68685a4edb22c4d496d0d276da4644e1644d46d51034da1649adcab1464a8219275b15b218fe790f33728c64a553614697cdc5f2551e4dcb7b250b89a0ed308728c954d94ebb) (k 7 12 0x4ad454b46a94e9ac5420e44b4d03648a28fac92eccd3a9034ca6b3908b474696987d64ca434992b89326a8d322644ce2d50716a96e669a489a64899a6535b6c91368991e41ac871226750699c45f2a85a4b8fac9132bb3365361))))
(br 111
(br 152
(k 7 13 0x49c4c4f845a9cb7819354652740c4a92d456270b5193712e45a6aa72bdb62574342ca18fe8c96e85c0ca355af416e57a6c8389a464650b27c8381852ebf2d45444cea255133495f0b2170349c93c8d4615f0b46496a06338da12b2d52cf257d0d276db2413633d0e0612a96d0d2728e1642d0395a461b696d0c8b28652d234ae5a8ac2ca2a2b3589b1c4de46a9a9654e564da0e2e7074ae16bb)
(br 80 (k 5 11 0x1572922a919128d156991b64f946c911363b546dabc4390b4f9264c956cd15649adc46932bb) (br 176 (br 72 (k 4 7 0x14e89c542fc8c878ce6696e57a5c8c8d289) (br 32 (k 4 7 0x12312e44a472b1b649947131aaa6a2a5da6c8f) (br 24 (k 5 11 0x9baca65351d455946bd18ed522641a4651abcb7113594ea4cb3456e46b387d95936bb) (br 16 (k 4 7 0xbb146a18bb9592d89c8c6d8b78991f150d289) (k 7 15 0x1134ad0b514638e2a2c0d9327294e152d25b7708cd0d6753e162ae565dcfc94a1e93d34818a744d464995b4ad772324ec6a5a8c927a4a72891b617a51cd50b31cb7898c72bcbb4d91f1530a6148c8d6464a6d242d03287239fa9a1b6a728ac9abe5b99b138a853a27594651211))))) (br 184 (k 8 14 0x95c9d031358aa4f29135b48cb391395ec6426a32ce52e4e527ad9272ec5babe9ac4d0b8a895c2d4340d1949e464b54b4acbb48d454560e7126aafa164d65a938bd1c6722f493b54c98c8bd4749932652111274b5aa8e92d5e9274b6324b50794915535354a51d25a69ac8849aa4e4d5278a89ada46520e369128aa6a719c8bd1a47d4745ea46323554d4d51d0aaa2b2692310c9354b73355b4b9272ed1342e2a28c932ee462b32d515158382dd16338f2bd4a499355225124e31c9b8a8da354c933515838cd448d54752e156bd264d524cbb3352261) (k 7 15 0x4751321c4550725d46bd24caf2dc5e91abb1352163acd0a234969556b2d50bd81913918af4b8a72ed2342d138aa0f911324ad355151549eb249d35476722f4698cf0412b2b44d075e84bb1caf2dcbb46959524516a933b11156a97a4bd1d9c93223497a4687a2b91ac88d5a48ae4653a1)))))
(br 83
(k 8 14 0x34a45612649fa46818ab40cdb28d23a1a0eb11b68983d9333f252ae9b607111135195e8191543ca1c0d3f988b188a6150d4d286210db8a8be449c6c227f392624ba474311551c1d62bd1465499a3f92e1c4cd5755e9ca7e87b542bf4b50caf43e269585899a4aa9b1913651d0d7b818af454afa874b287036db24334bd819870dd0f898feb712325d07468b76a932465352dc38b545ba66e228a66cd4b717539272aeca430b545496e99081c8cdb25d1a4ca46c214681a47194d66214697a6e5591a5b9330352c95a9681b6e22bb)
(br 76
(br 188 (k 6 11 0x9b35441eb29c9aa6525a356720d52565a8a9c6b37109b6a8932de0e9cac45c57d9c89ca9b2b5cd67d1d843553940d4d476164dd854564e24ebf3112b11) (br 181 (k 7 13 0x22d0f40c36d1f48d1341888c4d1f57d16c708ac4d8e9b0bd31d3681adc4da3e83a6225a9cc2c95a3f2764d06b9893a0ec62165ba4e83a992764c859b75358ca681aec4199a29a264560640d6e20d76ab) (br 195 (k 5 10 0x29a6aa0c95131244b1ada6c8f2471f152af9155bc4d071762ec9f2ae16549132ad6f4f) (br 202 (k 5 10 0x44ca96396e41d773117666ac45d8bb4196e66a442574a54c4440d8e5b913334b75590b5ed774f) (br 209 (k 5 9 0xdb42cab10785af6bb12344e2ab7089b1cbb2de6231c8faeccd5885d95e8999ad518f1548a235d) (k 7 15 0x15913695a265dcc498dc498a536111642d76b128a98a2a3aadc6a8ea4ab3498b2444e8a3292b110db22d8e5b8c72dd562070b5ed774f16e48c6dc0e16a18ace4561252b110385a4ea1cc4a2a264ac46bbbf11598ae219ad52dd154884db54cd58a22216bb25c9f2acc72a4aaa2ab750e9fb1))))))
(br 167
(br 55
(k 7 15 0x10b2f44bd293562aaba8a8189f912c9b088f0d644a1683b26624fd0343d2217a9b26248a2c83226a327c9358b4ccd06d95285cdd066985f0ce3b114972929b86a2f9641d5624450e6d11143aa5364e52d8faec146d32a626c7)
(br 48
(k 6 12 0x26c9313169ac4a32ac20c4758897468ae24c7b2faec8989f44536c710f4ad1348d156397647a4463952cd0772248317c9727da66499a50d2b1a66dc7cb896313639034b50f31d767d)
(br 41
(k 7 13 0x2ac35aec8d1769b1395597664c2c54d76a598755d4b85926918c743e26b723e589763a8d623cc727d36d31b626248af4b131cbb69b1254c934ad2344d6e2734b55d632573f40e1620c5f36db544e862de227d)
(br 34
(k 7 15 0x89a864c65ac71776f2625c450e0eb14c672d315b535079cd8caaa6a4c51196d5c2b71f4a5a6b194642e26a1a6a445614c65b4b216a99b6a1a565a62696d144eda6475114a616a190b50e5691cfc23a97af4c931d3695895a0e8689c0c3e8b72553689a870f)
(br 27
(k 6 10 0x36cbb4ac42cd32dd063bd0c20d5b9c8d38ac7c3ea1e818d3b490f40eb62dd5726a3bcbe2b1308b4b5a649a8651a765d9b707)
(br 20
(k 6 15 0x7723c19d766498e5f22a41ca348e7e96a06cd21c64a060a1a1a3ebfa928344c7723ec20b451475292f5224e54545491b892f50d3f41d622ecc92de227d)
(br 13
(br 62 (k 6 12 0x58b4cbb4ad131a66392342d77152264a62aa1d2ca1a5689a2b4524697a6e20e8695a270315f50e630f162488c9566632d16f11) (br 135 (k 3 5 0x3396e9b23d13) (k 6 15 0x1875ed692f922d328c44e72c718f632aa89a2b5d22644e2b5720e122d328d139cd2c36d2b44e734508266a8a335a9516c248a224ad2398cb469926519566697703)))
(br 62 (k 7 14 0x16ed53249ca930320e8aab241d159ca52b11394652958a44348ea9489706717cea2a9c59217d7a2f5294891558d846390f21f3f4b51510a8ac0d454188a9aaa2a0ce212636d069b23eb64bd035169240c81cfe6f312622c448962d521672aa848963394c68a31cbb1d4695654d26248af5298adc440d2d5d99244d6f11) (br 135 (k 3 4 0x1765ba6c87) (br 129 (k 3 4 0x2accd05f4d906bb) (br 150 (k 5 9 0x6c48757579324b090e4888266a8ab124695cc511) (br 159 (k 4 9 0x14649a0e4dc2d53136519a73b48d2b) (br 162 (k 3 5 0xa99b695a2739) (k 6 15 0x89a46c728c4d6b29898710531476724e4aa56455476f65c5614c6d227edeae922d318f6322648c9344e2b571316aa5e83826c6b2f922d310ca322ab4ab655c4e734b))))))))))))))
(br 174
(br 55
(k 5 8 0x131244b11363ea0ed31061173720c5f4da3ebb1064a8459468a9b70b2a626c7)
(br 48
(k 5 8 0x57a0d1f11a49a6c96c1c8995e235114d88ac7c9b44cfac71aa2a516cd0d5b088b56e22c9)
(br 41 (k 7 13 0x29aac92643b548d1a42568b6494344d8e5dcc448e04649768ea521095921c694a523710911e5aa208d23aa5264d8491a2a9fa523a90e0c98aadc96a569fa06d52629fce516b11762f8db22e56216fe17e8620c8b8f8cd8992b11) (br 34 (k 6 12 0x2b2d523469107bfb22334bb40eb64a8b731e2711207810d256c5b98f13256237108b4b6236112b50c9b2f9194a64647d2eb111341da62bc8b64851a0c7722c9b217132558f31) (br 27 (k 6 11 0xacb54692563ba0e9ba27311238118e5d84221d591a5237112220a5264d841b6831de5683a3e2eeb64a881adcc789c4433626a1a3eb1) (br 20 (k 5 12 0x9caf2146d2acae2d54a469083536564788383a3e40eb64a8c789c444b623612468a92eb1) (br 13 (k 6 14 0x12b45b24a1a26c72ec9ba564aa2621d2991896cc529c2aee4e6b63562a4bac445497588636106521daa3e9650f6d5564a235545454952ea9a94a3a34a44536564da3e838cd1a703ad8cd8992b11) (br 136 (k 6 10 0xbb1b681b6a83081cad068fa2c5fe5647936838ec2a48b41a0f91045b6d9266976334bb4ae075b13a6698f1320695) (br 72 (k 5 10 0xb10be41a26d551463c548503c91a5f0512e8c646a0daaa28d55645da35293292a8b) (k 7 15 0x23f494bd435e5194a46467f39273a1058b4cfa4d87522d926d94634d5e5587d0852b2c4a49622fd0c85c4d8e26d074ad7731206355638109ba568b6498e5da528e84222a81a4f2f12798b55434e56371082354cd27e8a9f56361))))))))))
(br 129 (k 3 5 0x28c3356e4f9572b) (br 135 (k 4 5 0x34d1d48c6396e55c4c5d9572b) (k 7 15 0x17b89b1d2328c4bd2389a6e83b4cb4a9a91a0f632ce91ab683d5c1112de16afcc56947d2389a6e2dcd358d1183d2c8983adc5314460e95898aab134dd2b9cd1442d4b9ba7642e5683a473f2a685a463552f535392e2abcc66e2c669cdd1e52d3b14b56d5385abe69aaf314dd231a6b0a632f8994d8f898b4e0f15)))))))))
(br 145 (k 5 13 0x9092120d5ba884bd3bbda9eb79072d5b89f5ee32bb1215d84c9aabb4ad2154543a5a6c93176c3) (k 7 15 0x2be978c74354c930a5a86c94756a0ed8b064cb49d4dabf4b50c834757aa317a8b020e5b435e890af59a4b52145592df25608354caec61528cd8ce61532ba5818ea256e33636d84b51558e7e6dced46bb1463995e25496aed631cca1abe5650c95aedb6c3))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, true), (112, true), (146, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, true), (112, false), (110, false), (132, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, true), (112, false), (110, false), (132, false), (108, true), (134, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3.main
