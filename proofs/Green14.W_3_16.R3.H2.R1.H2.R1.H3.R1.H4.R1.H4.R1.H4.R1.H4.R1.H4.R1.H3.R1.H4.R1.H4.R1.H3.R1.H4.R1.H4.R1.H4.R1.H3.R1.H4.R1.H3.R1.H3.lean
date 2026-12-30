import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3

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
    ClosedState 116 238 (0x2400080100000000000000000000000000, 0x15c775484010802000000000000000000) ∧
    ClosedState 116 238 (0x40400080100000002000000000000000000, 0x215c775484010800000000000000000000) ∧
    ClosedState 116 238 (0x400080100000000000000000000000000, 0x84215c775484010800000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 53
(br 99
(br 149 (k 6 11 0x13f20696a2a4852d4cd155bd348c881d7caf476c2464b9baa26564791663d9f6b9b58a9a075f4fd2dabb04b48ea566424b6928ca5325) (br 135 (k 6 12 0x5193f3334c9627cbe28cab454e628f8b5cd5b4f64e28d339db2c2a77f59e4a21596b310e147935cc938be39b4d5392ad628ea31cd832cd3b5ad966fa371f) (br 142 (k 6 13 0xbf37ccb1292e57e4a50965c95492128acf4ad996b3c34ab9be65c642b7a364e4ec1a969fa5a6f92569c7c55d2aada925c996536664cce6fb11f3365a6fa2b13) (k 8 15 0x4954a5097246c2485454cd0e64d83996b095299a579335bd1f898669e48f9667da270916e8d997491364a95eb93a839a949b335132125c9d4b34711a528ab2bc852544956155d57476091e2541bd1a52c954640cbf4cd131568aa8dbe4348f47e3647d0d1672526651b7eaa91131435255991e57cdf658528f655a8c635cc4252993acc4a64e98a12d38f84fd175ed0d32d4a6f956a35cca6ccdf649d1511621c8b3fdbc5290eaf24e5c99a94a9284c7c4d9224591a51b7e26ad13132cc149d8b298c1219250cd529828ab2c1861266c7cfb07ddd4b952891295828ac9caf51ae614655b04b75ccfb39851a929ea32cb3ee6629452a8ccb08b3ecab4b55e99b04bf9466bd6e65c548a96a60b7e269f))))
(br 87
(br 141 (k 6 13 0x49411eab41a066d88f8c8db51c7b45d7e4da7f430dfa1c34a68c12964a54d3b40e32d71062dc99568ea28d3e0ad51956cd2fec137e7622c9fa8d438e83189eb5aa68ba96d3304a995341a2daf07) (br 131 (k 7 13 0xb53345591e86a522ad2966cb4aea9614b59264d74648c94265132ab2ff2966c842ff291468f2ae42c12d2a49314eccd2af13a98ca266c11464cb34d30ec4c96e7394844d32cd14ac125244ad556146b5256d347c54132a334c8b9488b45c874793f5ec3b45c40a7d1d558a3c854b494a1cb61adf) (br 111 (k 7 15 0x5850d0b7afa55a534f9888317a911d4852b582183434a632869434a50d5aa3ca19469b26641a922ad2992a7a2ad298c88386afc4f95a60d063989f36e86b98a1a932999bec8a88eb6c8322ca7c55694c65239a1b13) (br 146 (br 135 (k 5 11 0x252a9b05694c49894ad75cc9b172a99374314a5a9434a52160cac9699328d43a988594972b3) (k 8 15 0xb52cd2b3346b96695931294894ad9b2d12b968b95a90d2acb966c9c59a56464b92259b211565ca668c88f2acb990a52c102e8966322cdb479361825296e9f2b455972a9d1e261a7311ecc16b9435f8c9d4cb94a5670914f90a126695a2c34f8e94fb89ae5359395953296a4a7b4f4eca7caefe54d2b2e49da6256c34ab4a6ee167430ea20d3c2a31d554ada7a3c50e9e8ea76bf35ede474ad26cb308360a625994ad7121b097286cae4e35c9b2fcb362d7350e2f03)) (br 96 (k 7 14 0x475535344752943d074316140a525caccbf156255722cc8b23cab53553989530ad3361f61a095750e532b08b1ec832cec295a7aabb5c5ed5355d3f419314f5464ad314f6664252b25721a1becb7a7e559725453f17284ccc4797321a18d74246bc86af1915794a620d75361295d5c84a636f968b8a8f09998ab2e455aa7092af29938a7aa6a363455aa695d5d6b5362b13) (br 161 (k 6 15 0x992b5514a4ababaa5ade4291e1ed4d294b356c24146834ad9b2117a5285e99a5a9b64dcc54d2cca5569321c48f20cb92b61a95c0c5c90a4c91e9595a59aa70f) (k 6 11 0x2e50d4545364e5365a256d3909311f76f2ad2984895ca4ab8aa7e25698a7eb9b58abb353f13fab943214544a62698a7f09b0a1eb7)))))))
(br 105
(br 81 (k 6 11 0x47c55c1cb311b8fb165b906598914760e4b252a99561bcb75ca1a2a6a5244b947d3c9ea1a2f49fb04b92de3e4196637c8f65c9c2aca5a4f1f53cdf1bd5a4ccdf4550d8e8b92ae8f13) (br 89 (k 5 9 0x10b291f5532e486885484b55ca944ca44609324889fc7d334560eab25224499455564b61aad) (br 101 (k 5 14 0x16ecd44cb91dd1a528df44932ab1325692a7f21c8301ce1e3aa8f67107535290e8f) (br 71 (k 6 11 0x2447f1ae8ea4e8492541d4ab521c4888ea574f5290ec10f64494a204a560a36b912d484a3aaf1b43dae93893ac255d3cd78484f2f8855c84565683a94e6b7) (br 69 (k 3 4 0x13256ca50d) (k 7 15 0xfa5c99aad1cc8da1a1fd7239a945c91b2e42c9cd133fa642f94f27a7e1f4bd224951326099c9face95ade3e2dc670e6449331f3f87b3b8a7a44a507f4894a4cb360e53c455093fdbc93c7e262dc2955a4c96e2de0f1f24a8dc3daeab06f43d4a4ad1b41cd74ca0c19e5653e0e6f9ae87))))))
(br 111
(br 137 (k 6 12 0x9f0e64554d8eadccb16ec11366594650922b503f8f2cb36c8b4f9465b8b54dab45196a2b4bd28cb51cd976f25b0d) (br 77 (k 5 6 0x6dad45a9570328ca1946b728e488a12d60631946bf) (br 132 (k 6 10 0xab22cb72627da0c2b59627ec1225566d96e2ad7f4317a6593e5696e398bf2dd5647a8c10e8f335562857f03) (k 7 15 0xf28a8955a8bf182acaad0f1d08d1d4b523e8eaf4bf2073b4d527559166d86350d3e24ebd17aab2b546910a1a069120c48a0687072819064a4692ea6a47cfb1e5028d0e68190640a655645841aad6e1352527e830315f9169143cad51841c1c772323c8833f8ce51b2d3ecd))))
(br 102 (br 85 (br 129 (k 5 10 0x13f2954f43e86ad13f33a86c109399c3f60afc4957ea317f1b) (br 135 (k 5 10 0x4cc2dc77a7a7643d0c9b35ca9a8699caca98c1296871f) (k 7 15 0x14320c84a2a45d8f27689a128aa7c5bd3eae20f939fa8c2f93e658bba7643dbc83cfd8f27d133f89e2fcb627c572dc7f2fd3f51ccc16e26218c65cd5344d069988fb04a54fcb714a8ad342fd1f6094b250c14fd5d47270a35fa861cd6f5de0e2fe1a2fa7e0d729b475313c9dd0c6328e3f1b))) (k 8 15 0x22c7b1132b5163dadc44d6e9b16e3d88da2693add069f10da393e8e90d46d4d41d0627c84a36839288da1b471485726d27204e224e8da7cbd5c85ca271d23e838b9436269f11b49d074f89f2d893a7c4e9fa0c8fc3d6e56a8c8d97e818f67d925534732dd36d71434cd324591a5a95a1cd1b11ab721aa507993a1e8dae483972b521ead4f8b750d36db09f96a428a8225722b6a694a1aa32a694a1a7da0d731574f8a3a396f13938e60fe93ca44f95a30546b91ce6628c2348945527518f233a7cb71ce3649427cc15ca36a32dc146b9988e68dd0c4855d518e65bc7e1ecb)) (br 96 (br 141 (k 6 11 0x2acdb14a39a1ecb28e93afc2f8e64887328d725ce4f1f1224f54d5c95b190a58ec1c0db2f4e7534f8c63d89f418b9a0e835ba06d7) (br 129 (k 6 13 0x52a1e6709f430671cd0eb322c6f1723a9124696aac92b19e8e15b254652b52a3c94972d736c4ad4a174a555afc4651e598de2d57ea3) (k 8 15 0x2dc1f75d6048eabf4b84a8c5597e5b8c0abaa5c254645cfc29e7328d7295abaa592b8e9130b32fedf472329ec74ad1565caa78109f59d2c8584ccc7d8ab2e6562e68e2cdae8e8652f5570754d5564a94d55c752d4bd4fdc48997eab93f57521b0ade28d7249557a9d1c5593e5196645ab42e56152d3b92a7a8fc7436cb322c8f4f95ad784c9c20e94bed534f6661573354cb39f855c4d3d4c52b938952b44aa44a551c5454d565b82953e31a8d960ce872e53d5993b21c8516655d2e86196a35cc19d0e5cacd438f8a9a66a1aac8b2ccb7959af0f))) (k 7 13 0x2e4770dea6acc46925435312e6aa425254563abf0a383ad627eab23e9a658ad23cab97ea30a34fd5694adc215474332e124f4add2d2735d154363628645ab44955645a3c23d56a35ac2574328d5694ad6b70d792d5c295563e8a32cd72949438fb2c8f9af1b878bf08d3f8ee59aac4543ca5a95c95564597e8f15aa317e6bc6e06b5)))))))
(br 58
(br 131
(k 8 15 0x1132ba2d63a4689fa8294c7430a96d769c84a8aaa578fa09957aacdb15ed310638a2e42cd16a4fabe1ccb39f84fd56658e6cd99866ccd522044caac47956b5578998d757b3457ab494a7f1d60857aac8f4a55369c54116d7609523055e1cc672bc20c7156ea63ba2c54d4335d3eb1b6c4fb2d9a23e92a52d7475a71b1160ad66a3a52aac8b609b6698cd578ab36cd32bd6a2869da3aab18c831068b36d7e266cd4751b659534ed3352e26df)
(br 96
(br 86
(k 7 14 0x4c4d71ae289044fb342bd5734cab818af35ccd4c62a6f8cd8dc646b99a6926257887898878e9ae36cd21064922d9b290418be8da7d9aa921e819a68d99a8c846dd652b90b0a3ca922d666b9066586ba667d91e8b20c9a90237b2cd32cd3e1a4872848b5593d45519475754953526b4d24a98ee469528694a51b09)
(br 102
(k 7 15 0x13e8daaccb194124654f90e2c832c2469528f22fcaf428c5aad532629ba57273ed3216e559046546845994464ca593ed52831062f97e658f61fd0f1cd3e5783fa3681106995590e2ac41a651a1951f0ca8d0d48754922b9045a7d6e6590e5c92247c8b0d4fb34c7dafc46d3ecb548db21c352649f57a2423234a450920c8122c8d5595e22c872955271)
(br 70
(k 7 12 0x18ea12dcb52a40cf4743c725baac9518e5f8cb2cd3e4786da8e73215320f52a17e390e63c8b6b755ae418f471b69f84c4c598b70be388e432cd5564a51950a444c9424797e49cd3106319a71b4fb5c0835592a548e66a3788f4ddb687)
(br 142
(k 6 12 0x12115e5b9424c9535d2125093254c54439b49e9f6b093d0d4fb9892790b525494153561153214f57227afb4961242632a50fb49d3d948f25c89eb22fb47e124a4891e4b992b3ab5)
(br 54 (k 6 11 0x424892446920448a64872a422c85419414953124b212371921f09478559963da6487c2542a51524391b21f092a54a11687a94d72bd329514ab5) (br 158 (br 38 (k 5 10 0x2bc990bf57a5498b5cb51a446d292250a459024ac24285314c94743e1251c50b5e32a510ab9) (br 22 (k 5 8 0x44a7c8723c5497295284ab0e241a624ce325c90f848b925502a5) (br 82 (k 6 12 0x2629910ab9544a39af193121cc2447ad2988a68488f8c952425192a4be5f89f465095c9312a4b9425514652a3d) (br 74 (k 3 5 0x15250c241ecc4b9) (k 5 15 0x5f2248f105251c48322b134c46935c479430921c2bcbf4ca1254ae4559b64f8592e942b5))))) (br 166 (k 7 15 0xb92a4990db1753e549323d21248c542a6135d0c4d05314853226551b48a15d632849724c56916519122a3c243fae49a04d84e25412a4b91686ba3f1b31cab32cbf2e48f1ea945b4e65c91947e36638b9172b75ae822889154ca526432e1248c6cc72e49a850b3848f25c91255850c24bab5) (k 5 10 0x3910519424a1264a923254a12a50794a509226da2950926a14b5))))))))
(br 111
(br 90 (k 6 11 0x23a8790fbca2489aa4267134948f3ed3ea3da489915449475d45d496d254cc44cd0f40e6256c719f8624ad89dfd1b8aca438a4b21) (br 101 (k 6 11 0x6388327d523f8f231c7f4662a0da3da6441a959a46aac21c9f4253398aa246cab8a842c254a54ab44cd9aae90a2aaa28da2abf) (br 99 (k 6 11 0x9522ca98e64c4951cd3d99bed0d49466a624589560d73134b7494e631c7c7da075b2e28e97e47536318e713) (br 95 (k 6 10 0x4c52911d548c22a54a46d44851432457b9f90d81a363ed1399b3420d5b256629ea3289c544349123d29a7a6254d3393a764c63b21) (k 7 15 0x43c52a7c41894c4d03458f61163c90a48a05362868fca4e647c73b79214fd038694347e36b71132267720d6ed31f62453609b3ec8321c8b669b4a8a951556aac2566286a4a2f873255f654d0d89abc8f)))))
(br 146
(k 8 14 0x5b98f0346c63c3c2dc714a95a52887ab4b9598328724091d28a948d14a3d96681ab58e2dc7b2948b2cc5284a46b1d23092568492a878b921b314258f2114a2548d5598e5784a8b891254ad15d5bc691469aa515552da45995a5cd6c14469529125c8a556e16122944aa366d4348d90b4c225312e64e11ed390852996d322636505491ae95da55d1726bc8606263492e498ca61e0ab294da51cd749d039e8a55dd4d8e89b2ad1a8f04f94489a688d988db52adc4dd1b1b45da689f43d479e91a8532c598b3818b69a6b31673193ab612b5)
(br 101
(k 8 14 0x9396a3fc2447cb584c6c5aa2a95c3c218f24755318c5493f1311eb384889c266615467227092deb0cc4bacae2a4cd2b5861e8db1c4f90e27ca521e1213e44c24bf9989f0cc434cc631dc8715115509988992d62a7f17e27e2611866218c6679388fa9489456361560f284ae5292ad0631a6731131296568ea128dd0ca3a871f87b3499a5284a4e27b092134d46e3e14d93ac299d05299591f4cd1519a5cc6e3249e1ad3)
(br 141
(k 7 12 0x40c8350c5696a5cab7091414c97284b342ad6a6d9095b97e6690918d8e1fcc71ae66a7c5ca4e8f69c7c9fa9a224912646999a8eaa6a2334b9b88b6d46d2336c25b4b928f4d29b435a53f90c342dcbdaae99ab49113e8d6689fa52adb35722e46babc91848cd2b4af2e50954852a2ad756da719)
(br 161
(k 7 13 0x1b69fadcb357c241ccdb2ce133315619b3f0cd419ae7f13c2ad9abf12b4d97eb513f4da6e6babd6f0315a9f8cd2d4a910952d5155ab56f2144292259d86623363f0f10357881ad55a47c9187a3c66881a66cd2bd6e2a61e99)
(br 176
(k 6 11 0x11554463c24a6ae655e2639a7e22ab358d1363a1e26286b360620c9bc0c84c4d5e23f4d4f513435a6b7)
(br 91 (br 181 (k 6 11 0x16f53cb7c555b4fc6991f4fd6f63890b1efa2328ea3e28c2469c8572106998a926cd7465662cca3099b92186d350f) (br 186 (k 7 15 0x63bed134ac89a3286da487d6c44d9a54a1e44d8e81c553f05696a8edc5d16249950556232a4a62b8aaefa4cd3f212af23295953032d66e262994856922749072b888d28c2489966a9638b88a309485724c51940e1b4d) (br 191 (k 6 12 0x10948495a6f0356c89a0663c553f1529099a5a94121b21525a6465315248698eaec860631cd32cc2bd564797247cfb44d8e392628edc49b97263946121673734cc78ad350f) (br 196 (k 6 11 0x127256a4c850940c5a98e3ed2b31d5e47949b7c5493a075b43d3f11f27f6f21266cd5564fd6f6391320cb34cc95c0e6e335724861a4dc66ae50d6d88cc252b40d15486fb4d) (br 201 (k 6 15 0x999a69f1a6af26e999f76f43d3f0c2cdd6d84a32b4889a3f0946531484fa2d2c727eab434ce44c8facd522d57e23f09435194c7a22d30334d3226290b1c8c967372e50d288d32331540e834d) (br 206 (k 5 8 0xd340c27ec7a6c540a34d4690b2122aad94a9f8b931e9acd103a4a6290ad50f) (k 7 15 0x6151556c49d4a81a1ead9038aa6444d038a94aad25686a6f3f1136655184a4242521a4a6248515336325a42cdf689a3a8fc244dd6f8aa074921281c644cd4b84a0731b8889a3e8ec250d2deaba568fa7a9ba7e81c644651f84cc7a220690a62c72329098e5cb348ca425cb4d322628ccdc98a42c719ab9434a24850318f1522a48515d6efc90a2bb92064662b7111f4fd8e9ba1a5cf5e834d))))))) (k 6 10 0x19a5ac0c157314759a5a972a0c9c5491335e92a0a331514a47956294b918e5aaac8d1c8c723459a7c2d66a166faabb888f27c7b2e4ab1776684a2ca971309))))))))))
(br 48
(br 68
(br 96 (br 132 (k 6 13 0x1a45197e458554d41d675255b8a33ed3557a046996e4795623d1f3ed3e508fb47e3a879ae8d11d4088a46a545789f32d2a50af485) (br 168 (k 6 14 0x4fb8a2cae28ea1e871064fa3a87abc419166995e4fb5c09f1fd024d1951d495465e8a35b87d97ea35786550952cd) (br 172 (k 6 14 0x658bb313ed464a56e26292a3e7da8c695c8a35355e54942cd142b50d721cba10f2d4750246b32aea5485) (k 7 15 0x26a1eb34b961487c953d17a8ea7a2f2c4952cd234852f54dba8a691ad2de4a996cc42bd1335e620f4452d485535722f329234a966da46749a8ab854946522d022625fa8cfb0b55e34942146b72aca1469315e931252ccc74b94a90b61)))) (br 131 (k 7 14 0x1c496a529d9295ec51c855157aae48696173219f8b94a5219981245d98cdd292062a4352524b292536115e5cd6420d7e5b95e6bc8636cd096cc54f33513488cb2e4cd44e56418ab45457a9294c6daed31965f889a4b1d2456adf) (br 111 (k 6 12 0x9b2bc8696a3e99a2fd7a9117a66a2686aaaaf8b654a0c2ad2946d6e255134956a2ad9632d7b1d094a051b5b97a6595647a7c4c56a5499a5e8834956f0f) (k 8 15 0x1334565290cac66a131308528e1266bec12b0940e6e2948d1648355921335734d0cd4850f40d724c66f6b10357a1e535a644cfb5359b6125228e421467dc867e36e662deaf35d3717ea381858cfb51b342ea9a3895ea9216122bccd2a457a8e1e147034251f4305ec252d20721578af878b92bcbd6983bc3c95b4d6a294b915e95adc4d95e2957e5ba8d9b2516a14a5fabd0f2d4ad96ecd34e4a156b1a86b722c9b28cbd2fc87ad451b363e334d386c6c58d7b10c50ccc5b1cc5cc3d1b66827c875cb35462a4a523c872e4a32ada624f2b4551b2371d2564a6628ac3d6acb))))
(br 131
(k 7 15 0x691647928ea4a526055d90aa2172a8a932da59635667e44e66474d78d8a544cd78ab4ca92669f9198a8a5474b98db04234691247926e86aa454922b92f2ce8d32bec258d7135e1b299685ec344fa3aab10665ca44fae6420b2ab5848ccdc6dca4818ab342ac8b28c9f21c73267636689146e761564ee5247cb51546e3a2a54a4a5531ce26df)
(br 96 (br 140 (k 5 13 0x214f9062c95d8e8a5334af569af0911f2fe133f5444a6ae3369b1522a56b7c529722b5af1b) (br 132 (k 6 13 0x8f032a4a8d285565ea0c5905d559a623cb96395e65ab42c942b38834fc8e9b931495961b6cb8f856a9485235f69f0ad4796723d964198523f9d6453d7dc7465c3c389724797e5789f23d5ad7) (br 148 (k 5 10 0x2c2a1a4a8da1eaf146658be5fa1c6995ad71435090656a4acd11d4a95a6690ab9) (k 6 15 0xaf21ccd21e66869a7e8da1f9904487a377d196a35911e34da4438adac964491314dd9a56a36a911d4f61e9398e27d9ab9)))) (br 138 (k 6 12 0xa52acb51f6518b52acc7898cd072a50725d1469a31ed640ca331cd3b0adc4cd9a4a90a5a93318c7363a1e69b2c2a73b4cd4798899ca6aa3ee92424795267a4a4c7898ab8cb7c2fccb35e331b) (br 82 (k 7 13 0x31c810914769a87aac51a07372e434e125cd845196a878a366d0c31e12349218c972424852d67a424b9c6c948f93e4d97e6bc6c22681b1caf34e129684fc2499c659aad0ad334bd348fb50d1326c8f848b744cc75497edf) (br 159 (k 4 8 0x5b9474d21e368e2428f656d0c8ca3f1b) (k 8 15 0xb52842e8a2b736c8d21c35da6518df89866972b51946d21499a368196ead11e8da68df46d03136579724851966d34d725b13c98b92a4cd464568df5ec243355a5a91b4dc294340ca308d48a5656d36ee1c4912a46d214bd236d27b0af334c72d64a2a4b53350fa18b736c8d21e9a2dcdb204872f5be26cbf23c4d88d4797f2528c87a12639a6cb11edf3d91911a50c25214b4b50cb5691a329427b0c850916cd1a4af1f44797e7b138ad43c8735c5914235ccb5691e7b1a86721287d0c49d094850f4cd9a5a98e69b2c28612248d22f4955cb1a426532516a6997adf288ad23c7317adf19a699beb726656a5a84a1e6f95269b2cbf31)))))))
(br 43
(br 68
(br 135
(k 7 15 0xa32dc23c77558835b95f4324a10a47a4ab72a6868da6cad98216e4dae4ab4a56137e62496922d4a9306862c3319eb2c559a66d8b930463518b76586597254982ab2f8ab2a5371f35c41866d8596a18cd2d64b2b)
(br 107
(k 6 12 0x10334c5cb3440cb3579a6c118290a648fa921365fc0ccd3045318c839bc6c166c12652b818c147e37430ab6999b07)
(br 149
(k 6 11 0x5490aae99a57b4c66ccc2acaf265a6a1cfcb0aae92c9ca68d365c54428cd2cc9b23caf2fd6e3353303)
(br 142
(k 7 15 0x13112a5a96141e428da3ec109b9fc9b4fd1f5191b658a346d7e57a263ee66cd10632c5aa8c65a4aab2c8914b479334c1b088b23caf32cde4fe3edf2366f84cd0cb0b04df98a929e9515d4b53364b0315e99a8628ccd659be16a66d34b3b0466d6c57ace4a334b8c9d6f2873f37e3f09)
(br 72
(br 184 (k 6 13 0x16e4d0f50d1946d2547d21c598c12863c91e2792a5fadc968fa4a97f47559424daf44d946558de69) (br 163 (k 6 12 0x10d1f4cd23c6691edb2ac34caf2ccbaa090396a1a66a942e8ca368b74a8fa1f5b645262a48db2fe12335724c5492e509dc860c24b91caf4579665e91e335b6378952d55669) (br 191 (k 5 10 0x29493d750d1f469af45f972cd11347d82aba8644d1f6fa1a8da0f63) (br 205 (k 6 10 0x14a6dafcd32bcb32f49b0df5e96a52aac9d949113559728dd8f42e891b2e5550baa923f122e51b23c868fa66d56b2b7) (k 8 15 0x579725d16e5c8d2851a657966a514b0d1f42bdbe69af45b94a438d25e972cd2265c88f44d1f60aae40e862fd4347d136fa1a47e3634c52a8e0f6315d2cc6d15e852e4ba868fa2dca521cb9668d234ccd5e8a326caf1b47d254872ac819a69695e5a99a86a94559a4a19828da0ebdb1f145b9564394aaea1a3e97a2fd9a286abadd0d11edf2dac121b1bb1edc5e9a6284bd2e59a8488fb0481d0c5263e89b7d0d46c51c1ec7a9)))))
(br 170 (k 5 8 0x2fcb3166af0b766832b348d425522f4ab6f9a683) (br 184 (k 5 10 0x334af16e46a6c285825485fa8cb72a4a16690a5e92a83) (br 191 (k 7 14 0x6085ea340cafb7cd31466f9a6548b32da98a069b166af53c8a9f72744cce4fd0337cd324e4d91b4355e8999c426d2bd907236679094334d6a2fd48a937cd324ea79034d90d57a26671e8732cd0341cd344c4d94683258732069b14a5e91a669368344cb347) (k 8 15 0x172c146d03226df34c37e6223942cd16e52a365cc1c2adbefb434424b9608bf668bf2adbe699523349b2bd130e64ce9e938cd40d36144818490d5790d89ea4ce28c39a4edf34c4d95e8987349ccd2069b2bd13d499c5e34cc1334a91462bc9b5a98264d5f668a52dd52671087328c54a6c4d8b4899ec39a5447abc2fd9a6f9a654a0c7a19b6f23686c8457a14d341d1317e599424a93654a0c96294731f4cd146819529b267130f2549826697a46a0cb347)))))))))
(br 131
(k 6 11 0x1570b9336c7210b72ad9f90cfc58c7321d1351c544a49ac559a2c6cd306433312b5b88744d4647913558ad28c872ae7e2ac8f35e2a58d1323e66d31826988b6bc6c6696352a3a246764ce26df)
(br 138
(k 7 15 0x266318f6c72d4d734ca316aab23c2be6e399ae34d1e63913abadc84952bca32479ae15efb35d3744ec215b848f2bca32fb2cf13abb0449c43b1cd3bf8ad20ede5fa1ecb10e18f277d97e8c95f89b7c32caf35e331b)
(br 82
(br 158 (k 6 11 0x2b46f8ce8790656c2431ed29fa624c6b25c8d384a1420e4e35eba34d0a39b04305063063a87a56a918233a1e959aeb5) (br 168 (k 6 10 0xbf26d131366711323d56459a6910c19b9a64ed135f936831be47d9a42936ad23e2f9064dc3c4d96ad7) (k 7 15 0xb0ad28690d98a65592869ba267da625ac245aae4bd846d27609a61e9523941aaa24e81d356150cdf46e3a49d3348656335ae3046f98286b34855691315226a0d552866fa371d4acd71826690a86ab44b79)))
(br 96
(br 107 (k 3 5 0x39abcfb34cbf) (br 135 (k 3 5 0x66b2d43494af) (k 7 15 0xa32bca923c4591e5a9525915e4799c23471286124292a2a226aad374a59a214cd5ca0c558ab36cd331cbf4688d5c8d35e90a5a841aac8f4c92a57a442445f44cb933556378f64097a063658f6c72aca34395ead)))
(br 159
(k 4 8 0x2fd6e51d344195e51a1e4c95b4324e8ca3f1b)
(br 152
(br 40 (k 5 11 0xcb1cd0d0d340d4395906879af6510f5a8b92bcb7669be4d0df6695284ca437e125aa5b3d) (br 47 (k 5 11 0x81a665798e69adc8798e69c94106cd93a42999274855284a1e69b2c48a3a47ccb56a1edf) (br 33 (k 6 11 0x652b45697a469b48989b92ac243d9640e866fd44b499a9095211f2532d43a889443e4a6fa8693ca465a265ccf483) (br 26 (k 5 9 0x212cb43d4323aa4a264ab7c6ba1e8ec94639a68184d21f299295a43cd36590f40e8623dbe7b) (br 19 (k 4 7 0x812345f91e4895e399367b) (br 61 (k 5 9 0xc734d2140c9926687a072526684a1e69b2c87a074311edf) (k 5 15 0x518e6b724269a12cb43c2d5495a52d34d0f4858dc98d331ebe4790f94c95430cd4cd5a8ea1edf)))))))
(br 180 (k 5 10 0x19b2b35c879ae8d846a45554acd74f4cda69ec83) (br 166 (k 7 15 0x2b44c83692a6695a7b5b86d0da8d25822d6e7b20636a34de21b215c50958519a386d435b640c7d9278fa270958466d0519bc8e45691a4c8da2d4a237cd32f846973092d6f24d19a3363a2dd5a6b84299a9119b1d35cad07c6fbeca30e6669ae8d15a993d8ad35c4a9ae569f67b2fd44214ad15a6b9b61210a54a0693c256b3d) (k 4 6 0xa350cdf27695c3d031a66b9471b))))))))))
(br 38
(br 68
(br 132 (br 141 (k 4 8 0xb64a6bec9d0c59196a11965f93e48c7cd7) (k 7 15 0xdf2f4c132c1cd825b9966bcdc1c8bab892428cbf6692a439665e91a2f48d3996e2cc731d8bd27c4fe3d351932e93eb71bc93290bf2cd46698bd2fdbe658a5254cd4947132c7a116b72ccaa36827cfb5196e57b34bd60a041aecd2d686a690a1467d96622a7c8d60898a3ecd2869eaaf0f47596b9)) (br 135 (k 6 13 0x182ab051b34b56596e60ae5290b7668492e4712156a2e4cd60c7c60a2b3d35c98a4e8e87966c941576160a861325094acd2d4c165a4b2b) (br 111 (k 7 14 0x8516ecd30413246ca50d46d6e659155e88146d8255a7c55832ca4ab46d0d6b48dd7ec6910af86a364f88dde50617f936b55f48d1c368ab19473435292dd223c90d19473161a8a525ea051b6689f2ac95235831d) (br 129 (k 5 9 0xb534d431a75715e699665f956c10b32fe3a60a8ca492d34ccd2d52186c6c525374a6563063b25) (br 105 (k 6 15 0x81434b94a4204ab434b996cc5490c14f922336e2a3d4460a3e92a0f4b182aba0f3f12b949565cccc41a564fc843050255a531529a484ab83a2a60b5c6b90665855b5e0f1b) (br 102 (k 7 15 0x143485250bf36d465b85f96ea336e0e2d4b9658b745d8c495514a492c855f5715e6b92590d2c2fc8fb04fb5196f3f1519b97250d372451d948b94a52590ccc146814a4b960860a04aba3b292e5964348192c9c959f6205296082bea224ad2811ce0e0ca95ca47365c544957158515c48a1d45614351fbc93315b96a6a86a86a0d8db15f479ac9722fc9b32cd71971f496424fd3347d43496531b) (k 5 9 0xab28ccb46c5797247dae214732d4bd2ac8d9089535c5ea44652d439a162ac1)))))))
(br 131 (k 7 12 0x1ae2951d35e2ac10a5a2b1d35d831b15e475215c8b94a5338997b5fd2b2bd214548b21daed3252a8a7e3e8a8ac29914699d65691964c94648ae4b1a7e579a699ca65a0d3594649926b291324f92242ae6422a69ba6521464ababea8aa7298ab3413e9dd1d6329696ab59a529214551b8e9331ce26df) (br 96 (br 65 (k 6 12 0x7d937989ae650a13ed4335d3e9b95e65937165467328632ce6294ad248cb1b15e2651952834942cd1b4b2ab) (k 7 15 0x1134cc631cc1425ca67136d8b7639a62dd37335165194c518a55589f5c8af5691c558e66d9a61cd6e1cd5e5f04696b27215720ad14c654090a50a7c99668be1024c8e250b355639b2c958a1214b52c88b2ad22bf0b72bd1318d536d846d3edb2dce618c32903134589f22da6d7)) (br 138 (k 6 11 0x1f6c735c9597e7d9ae17cfb16ad7abadc9998e42a1e2b5466996acb1337d97ea4a7a1cc91194810b740ab4c7476262ad478cb7c2fccb35e331b) (br 82 (br 158 (k 5 7 0x2b4639be6987336c245c8b984a146f94684972b5) (k 7 15 0x1615756940a370919184d6498aba1bebf2f4c790a645aae416f49488914cab28c8c79090a18e2ea1a99a6481a4319668a150c5b98f31848df28d095ad445d58d4890a265196697237ca32e56a1445a89c5b84ed418e69a4463a1463c84b0a1a63b35325a85f96e4fa044d9a6c723f1b848cd8c973a1132ac8d210649206ad0f6124250a37e421564093e39d0c84b7d9a236692e4d74ad6b79)) (k 8 15 0x991a66fa1e37e36818b531c86b4c4dc0cdfa68df52d0f46d030ab5a9724a93246d36d27b13250a124255a4a90a196ad1f49596a425a851a9a639be9b3ec8498e699becb1a6a6b5cf6286ad2dc4dc941430f66a12639a6cb37c428cb5687332d7a5a9b4860991e57250b346d2140f2cd235732d08d284e663972b5484a22b4bd2e4b70a166a4284a6687b2c21d96329563e90a4a97a5bb7cd316eaf2fcc4a6887a8c51a6455ab68647e373f))))))
(br 33
(br 68
(br 70
(k 7 14 0x1b47928c5189aaad0e3987927d72c111b519323990e1464d8da811cc51cdd1b5b97a1465293e655f83ca369f26d72cd16651982558a326cce494b230b752b659c94c111e65972949833187a56b52126697223c9f4ac6a0ca4b1a69f07a668da5911e674acba0ca1e8aa8327d2b47582a9)
(br 102
(br 149 (k 4 6 0xbf34c6997ec11166b9b669c1c2e53e9b97ecb) (br 84 (k 6 13 0x6515419c5f5b95e45936318de17c9b48974871213285a1086fca45195e4dae51b434ba9f2366f85d2be1aa5) (br 45 (k 5 11 0x5e9b64090f49d1b5ca7caf26c0ee31a7c875c8af21d822657ea324448ad4659025a95ea5) (br 188 (k 7 15 0x46d0d03c9748519752831363ed0d285064b132528f44d9065913771107552365a83d5c97a578a32e4af4c942485371d0bd0674dd716097a659483287ac14093352d271e4af5c89dc1e3686a7c32a9aa1a0e8d96a5094a4db5c6fa3615eb946d53a19af0f) (k 6 13 0x4d942810b94faf49b90284a942f99626c86a8cb98e8a326c9628d552fcb222c631ecd3172cb17c1ed3719d468d916bf26d3e284a32fc9b4889f20eaf2fc9b6b8518e64d8bf1f35e1f93)))))
(br 94 (k 7 12 0x43c87a14cb41c216122dc6c8dc5427cab929968da0e4cb4c4951b5ac0c40d0f16689c24b7929092dd0fa193234e0eaf09f9492517c7132d1e2650221c1aa44a3c755635e36c114a458b24c956508a1418cb2de1e2bca52dd3edf) (br 90 (k 7 15 0x2630f4acd71915b6ea2483d6096f2e51bce8c19e90f40d1b03d408d252c255d5464b1d14a5b9574d131675822de9a928b41af752286a609253048516cb44951b819bf0d0cb37eea1652b35c511bc6321cab1a69a2566ba94631a50a7d0a935d0e35c595596e6d) (br 62 (k 4 8 0x2ccce2c93e95aa41a8f45495e819be85) (br 54 (k 3 5 0x182549225d1ae99) (br 82 (k 7 15 0x2a48567455df4489956154d3726f1b1bf6d2e42a8b9428834ad533d085245a62dd255790346d526f8d3236a937caf2045b2d11316e5f87b09485be40cdf46d5240d1b48c74578a946da615ea94b5bf0d) (k 5 8 0x10d15e86a7c2e4a923cba34cdf868a2b70e68d9215ca1a99))))))))
(br 138
(k 7 14 0x69b1cab23cb51f68991335eaeb70d75696a4297a44d471f695ca4791065090a5e91e99b08c7b585d11454994b52148f2b69ac115a28e9a96eab15a3bad238a04736690a1cc8f11eab5a88f69c1c474ad20df65fa3251c94a76cd83893ca5531947323a318e6c789b7c2fcaba6ed78ca0f1b09f23e1231e263993613e4daac651cd3731d9acb)
(br 158
(br 96 (k 6 12 0x27ca11a420c8dc752b43cd736a941c54a5d0ba8508f1cd132e50633a568788332d3e8d2266592946d4238af4939be5490aad) (k 7 15 0x1c4a12e4451f452a7ead2125e8c72f4cb56aa2698df5195e6d0c732d5a8491a3d0a52e47d2f6125515e5187323dbe8516e5c97a519a6792068797e6f85fe9681c25415469a9f94d98887b7c8528ca590a81c24b952ad450ccb849092d50d4763620d1d4c4ad4ae062631d2b5bea9))
(br 148 (br 131 (k 5 8 0x23b219fa66cd26690b4c9d8fa6bc6c8fa6690a36df) (k 7 15 0x34d1b40cdf43c6b91332cdf8f91fa188d214ad334df2cf33929437d91b8c8c74cd279b9214de5687b045053352d5393a3e32c9b87849d5166946cb31cd337ca9c2503b0859e97094dc65a273343e4a59c6f8d79bc0e873103dadca3a1a373f)) (br 168 (br 28 (k 7 14 0x84a0ea937cd314a439226bb0444d6e60abc48b1ccb103639be31d528398265ab44d84daac558f665b1c811955aaa84daacc72052249c65b1e3a6bb34334af46cda465829faf44d88f35c9b3c93f304b24fe92334732053f296122b552b5) (k 8 15 0xad2148d434651522f4db3126e8fa867da633f2d421b4d585435b90d464d78d913435be1249956a9446556b08d363a6e4763665b0490aae69a7e9993344dbe8dc1c9ba4a65a2619a6d2148d2d69ab489b2fc8f19443e8656a4a659b66218e699be4d95257cc4be0da99565494849106d2053248632cd0814793ed6af7090c726e1abd93ea92d54a237375248317e7e10647a6431e429ba37192a4cb6085796a6091f2d4fc669ae69c84df46e0e11)) (br 178 (br 8 (k 6 11 0x11a4c9522a521424bd36cc45f05d2dd564097263a6ec14fc4b5216999a6fc1c8485cad47d2b69a2f89113248b3451a3436952ad988bd2b4b5608ad9f89fa42cd37e0e39) (br 28 (k 7 15 0xdf43c3d95aa09321b4ad26eb55b919a39b74d17c33465a86a9284a3468ca234da3e94950d7a564592e4bcab22c972cd244a956cc41e51a2e8ca3697a5a8b92a51956b053f1a64fd8d0915597321669bf07) (k 6 12 0x8d2b4469523c90a214795e96a31d0d4dcdb3115e549be2369a5f12b46556264a59a68d214b52b57263a6ec14fc4b52169921669bf07))) (k 7 14 0xcd0fa2b4d74ad415a91966d344c91a5f28644dbe8d8dfb18a9336aa2e47a41a566b909232a1b355aa51ae1b4ad336822bab0cacfb9092146e32c128666943106c1584df2e8c137ce624e87b346faa4c148509659615361b3119a699be34cdf99a3707)))))))
(br 28
(br 68
(br 132 (br 107 (k 4 5 0x2bc5356eb533447966c1) (k 7 15 0x304dfa9ac25ba6e17f1f2be362dcb51f45b9bebd0ba5ea9522304912cd1c2546d2f4b51f56d48d8c2bd4a4684a9725d1f5235514aaa88a2a8ca2dcb9304ba368c12a51a58d7a83286608a3659614a5be2d4cd37cc12ce4a296b0a8d6f2bb2729b3f37e3f1d0cb4b63e4a53bad9829f84796e51983255993f1be60c94afa1961183259e892aac92ae529586630f)) (br 102 (k 7 13 0x28ccb12b6587d0b6261331d1650f1da4b2910f28caf35e5265035d325a94292ca49260a04a5a7e1654b24666938a381cdc5199617ccb8f8cb41e862de4a9bc6c44d6e6b9a65786341d7f0d09926e3a2bc54a6e1e6b922b9) (k 8 15 0x2fd465cc0c5cb4c48b7c2e56e5590ea9028d5e489725d5b87307a2aae5322e50243b04244b96985babd252660616e50a45be16643a3c83226ab254a1098abd1e5092b7915e9960af4488d33c9f4698f26f8b32ad1335cb960887ae5528d2066985a2485ea1a8ab7c5ea1a96b4d222e4cb46c5baae8dc0c5595e65b7c98a570f54a9419651b7c89c5492a7b038e8c12c81ec343ee92bd1f4b94892d2a527183030812ae9294c565637d1b3048e8b993c9460a4b2b87881d348fc6d4322b0716650b05aeb5)))
(br 96
(br 86 (k 5 11 0x84a36639ae285972734c439564246952c546988765b7c44d5657818d0ea365b34a9) (k 7 15 0x45495114388548aab91ccc74a8b2106879aea8a94792a4ca5d05fa65191314b4d341a3a87c24c7528b26d1722c8f24794252869164da2ac592ead4899a61a65199f55c246f41811d7b5961237a0e8e95854a32a521cce32c87878832852246d0f34dae8d10645909558711ccab20d5e11f1d44c8343d4665af432887aac735082ca64692a465234915c85ca44e2cd))
(br 131
(k 6 13 0x1e4594a4d72522d4e62785babc87294cb2d51335e2ad32a44d5a657921a58b2a53219f8ab205298a85fa454b99b345496a569a6658438e6cd4ed56df)
(br 138
(k 6 12 0x69b1cab2d42270955a52378d3638c7b5adc5798e69d845a8ad639a687ac2cb15351e624a579426aa2fc99bee92424795267a16ead20d1d899478cb7c4dccb35e331b)
(br 82
(br 158 (k 6 12 0x1315242bcd331cda2074a172ad43e5a20d0fae8c72e4af34c7a34cc72ac24a88ba4ca9aa91098ea1e959aeb5) (br 198 (k 5 9 0x2d49ba261a48198c2420d3144e124256b79151668d39687720d229910d31d6e6faa4b9) (br 208 (k 6 10 0x40906569730911b8eaaa41a56a921acd2d42652290891ac99a5a85d16a8184848a1e5d1246554a3351) (br 218 (k 5 10 0xdf58484d351b2b4ba857dd52215e911ea4215f093689946509668df46d52425632450f35d6b51) (k 7 15 0x14316a66a864cd3498a1a89b7d1b11984a4266d5463a86b0cac34e1254a0cd71918485d4359aad0bdbaaba21abf31cd32bd2215e911e86395e912a89135e422be5a2bcd331cda21a99465096690943ccd2bcc7549092450f35d6b51)))))
(br 159 (k 4 6 0x16e9e9474d0da3d93256d0c31cd38fa331b) (br 152 (br 40 (k 5 8 0x5092dccb02cd15e7910f6692aa914657953092c28698f21) (br 61 (k 4 9 0xa123c95264b2a1aad584699472521e69b2cdf) (k 7 15 0x1065792a50adc8f19a990b75692a5eb7c6fa1e54863484734cd0f66a1269b2c84a424a8cb2dd9a2f4956f9a64cd0f42653250bd2dd5a4950234cbd4c91a2652a2bcc7a895213243aac8b2fcaf2dca30ca812f4a92359a2dcab436426d))) (k 7 15 0x63c0cd344ca3121cc972c4ae2b0a928c88d3346d8490323e419ae89c241b65a66d0519bc8b7212b0a33472123e88d2dd2b35d6a4659b792888d1b47d334ad06d2365a8491966de4be0a936ab454a12b50ad24556a9b343692a4dd536697ea215a5cc24474d72e61228ad67b4d))))))))
(br 23
(br 68
(br 135
(br 149
(k 4 6 0x55966c150c2d5724d99acb1729399b25)
(br 152 (k 6 12 0x22e8f2dc9b0cd2548560d844769e2cece418d38f8ab28cc1659365799b25156419464d96edf166658a9304af1837d558ab23ec343) (br 107 (k 0 0 0x0) (br 158 (k 4 8 0x50d1b14b574df8497293a3b25) (br 161 (k 4 6 0xb537cc1334304af848c18e99b25) (br 143 (k 4 8 0x37cee9fa8c631569fb4c55d4c49cd33064ab3) (br 101 (k 1 1 0xb3) (br 89 (k 4 8 0x49c2e57a2ea3a3051a4a6bf4f18367) (k 4 15 0x16e6f947693043b56c9b47aab4f17c7759c83)))))))))
(br 111
(k 7 13 0x2fcaf15e5b956b88a5548b68314a5e92c5f8b72aca941897551645a9825e9291951b5b8bd0d2a52d50d1f556911225288326c8146d6e548816095610a8326d5e9f1961567318ca344c5fc0d6a41d3d3ed13436ae20d1340ef621b4326286a8d03909292ad4b46e671d)
(br 129
(k 6 13 0xff674dc2bcd32d61a55d3486902579736b15e69d84b7d5c9491e5c9569bb044b4a3a9f314de86ab982a305ea44cd34eaa2c8a312ac12d4cd8e8b0957214a54995c94496865f9479b9af1b)
(br 105 (k 6 14 0x55ccb1af074941469f5290e3e8a94895e6ba3c5995e730af2cd06174bd2d5226bae41cd224f9aeab16e909464965a9f93f83c3419cd78f99641a0f1b) (br 102 (br 81 (br 72 (k 1 1 0xa5) (br 79 (k 4 8 0x20c851ec3d90e590f66596c7d1dc63) (br 142 (k 4 9 0x23eb910239a425cbed0d46c52df498a2715) (br 44 (k 0 0 0x0) (k 6 15 0x2fc3f86760828a0e67ad95f64ca91083b8e281434b91cc6527e1f55c6d1ed1c4391b710b741d543f96e4b))))) (k 5 14 0x9f19e26cb36cb726c4f96c659b73352d3f46c41936af0fb26d5e6b99673)) (k 6 10 0x4296eaf46ccb028a95523e8da2950a46a8c475466585b96f49e4b1d244d78486bc2636b5073998bd2a4852555e234b5518cb28c94c864e27abd174551949511e858a8cb41d1f35e36c1))))))
(br 138 (k 7 14 0x31cb510247956b58a3b098e69adc49d637da56899ae44ca334ec234cc7b58af2fcab35c8f31e9ac10d3638a321cb7328e65591ec797e87b2c659274cdf6a48c79e9338c92954c7331e26df1372fc912bcd78cc6c21d7758d9a58d4a52d7758d5e32cdf9d84792a65a8c8334e3a153519b6699573113e33a3a95de567899af07) (br 158 (k 7 14 0xa334cdf0d234c5b98edf50e122e5095dd0a0a192c254337c695a863b7d4354a944a4c72139d2b4a8a6493a67896f9034cd0fa1884b7d431e6c3310b5819be69a3615a42842468d27b10a5aa94acb12349b45c946134d2373f1ae10a8316465a7c255531d2b4d78492946e4e35e1e46d8e1567369909295bec1) (br 148 (k 7 15 0x10343c8cc6c1b6a5a8e3e59d1fa19ae50d1f49cd7899414cd437d93335d279b91b8ca56c114152d539396787a06999332670343e4a49d0924ecb14484b06c22e23796e9aacf0926f03a1cc442503a1aae1a71f50d1d8dcfc9ba3e9095e1b6cd9fa664cda635e362ad3b47c89ccd1b485bf07) (br 168 (br 8 (br 131 (k 4 6 0x25ad34fd3325a90b7d1b) (k 7 15 0x8da1e818d340ccda6903c98cdc28cd28eeeb495e7b11e1948755a1a40e6e4dd0d31cdb314fc988da0baaba6a7e5f081286124245e95aa4ad291465412488f2b4d234d0f4c8b71a4df5496aa508d2f4f21489223c834c91b8c952c1)) (k 6 12 0x2dc4dd0d31e4a4250fa1a9a6d4fcb50c7585435b89956869c7d4344d0d6fa9444d568da6e63b04699136fa7e99a3707)) (k 6 13 0xad0a126e4a486c2a6a866f8c74353736cc42dcdf9897d3f16317c872bd56214b52b57263a6ec113369921669bf07))))))
(br 18
(br 68
(br 82 (k 7 13 0x4dc812aca899a5364296c34b9109455a65199a87d845a95290a1e43438a059b4308154d9a9910a558aa5485c956d35190f5a99acb048ad484b363e28c5b946cd2d4d386c6c113339ae2cad4852a49169840a1b515641c61b2166c1c6588146c54a430d2ad062a4abaa88f2a4b52ad1b4363a2ad0d4890d204cb23d3e4c61edf) (br 102 (k 7 15 0x26c39a6e8d8855c88bc982f8de7319c8522d36b72d45e9026f8de26c5b34c8b4cabc5e91a116b76088334d5e5f8418c64d9fd729f15e659825a89f5fa844396e4c8bf4688db88992dc8d8e68da390d08189996425728da1b630831dd02304ca4257286e5c4c583154f9134345ca1afb4563a50d4f1dd1532d1f87a8c4d972318de5090e5e8d29108b28ccb2e8379723b8fe5d534c14f90e1cd1aa9) (k 8 15 0x16c519522cc8f4889b5c8652e58244cd72e45cc25b65d152609226f18c511294f48f609a457a42608c15ca64699723c887c251d2126fc4c3d16640b5c3c87a81ae5822568787a5d1074d305528d0911e521455a615f252154346ccb84836c812de4a4ca36af81855a1c20d3e6d96650b5c5596641abc479561aa458210643aacaf2645b9969f6faf42dd0947d464d952204b755843a8c46a6ca1338b24550395857973251732b2525ccc61e226b72848541cc16b8bd1f522b5)))
(br 138
(k 7 15 0x51c34d8ea50811cca39b9566391928e5231ed640ca331cd3b0adc31df62b51e6b9314744295b291e499b08a334cc7bf8bdba88131ed62b69ac1152608cd3057a1a6992f55a2ad6acb08328ecb98aaa3ee924c67a4a56f54c651cc458e665b1e2651e32df0b8cdd5b32cd78cc6c528b534d5e37e261bc9bd2d618e8d36b8ab2049aca59b07)
(br 148 (br 131 (k 5 13 0x4cd9a4288e95acd518da3355f2d2d43365ac12a42bd9a8e9ae69c851b23e4d6668da42df) (br 159 (k 4 5 0x4246d1a6a1b0460d5d1b) (k 6 15 0x2a4bedf2122fc9484d0c84a866f9526d05192cb71bd1a408ba3889f284a32a4cd1525d09f28d1b2d328cd3690a2857a2856a19651a04066125c953594ad5ac1))) (br 158 (k 7 14 0x528a22aa6449164b95253f0df31cd3528ad204b931e622bcc79fc24790df27d2b43cb931d4a56aa42a549424b952a4a56ad42f61263a365853746c65b1e4e1068d1b4bd2d49e2345d1b4ad548db10ecb428856991321dbec1) (br 188 (k 6 12 0xada69b4b50b5124ce17c7a5550d4187726d3e6b95aa5106b88fb4f95a23dae87b04909a66fa6635e3707153434b950d614de6237c56d34be424426c32d485194dd82334df4ce0f65) (br 198 (k 7 14 0x142469523c90a37d7a5a937434da2b4bf3129a568bf3f25a6f8bd908a9849098ca6ec125a9096a669be8cc1c568ca2b49b2bca918e869b6624dd1f3ed434c67e1328537ca93358222656c2559262992a50d528b52a4df3360f51) (br 208 (k 7 11 0xab4dd0d17286ac29bcc4469614de625f5a4568bf3f0cd474ad5c98eb0a6ec119a6fc1cb0a6e50c4cd34bd36ad24dc8f9f65f4c67e2269ba650d0e236aa5194254a44d1924a54a331b19669b1d375858225a9fa4299b4c89b7cb0b360f51) (k 8 15 0xad1722e4a94688d264a11e57a5a88f204c74353736cc42bcad9897c3695a2fcfc479415592d2568f9751d214b52b57218cd363a329bb044853369921669bf071365795224a6999a811950d21287d0c31c7334d9a868cb4d368fb17d319f88158498a6e8cdb46fd5427c9154ab28cc344cab54a2331b4dcab1a665b1c166b23ca324ca048c8f2c49526512423ed28e8f2c495b6160899484d325ab0aa6df4fd331826fc6e0f51084c9561534df288af2a4df534ad3692146431d61a3cc54d5048f9f74b4dd8226ec19f896a42d337ccd838a915e548ada69b48f9f698cfc48a3a8995e5a5196b89aaac8166b0417d375263e47cd78c8df988df2b61a89a9490a7e9993b8dc1ea3b5))))))))
(br 13
(br 68
(br 134
(k 7 10 0x92abc92946a692b83b4c69cfc16ecd19aaf2d64aa6c9ca0a7ead90769c6c17ea3a185aade9a23aa322d4d2bd325552b4764a2fcbc8b6d78dc0c8e8e257ca9418a1d1d55475894a64a2dcb5ad89147626df)
(br 141
(k 6 11 0x66b2caf20641afc2fd22197092e4cd878d34fc7c2accb84a828fcdc20c5b579562ae3e47b5c4756a6091d51c4697b7158439d648ec859a334835c8b52bcab6b9a707)
(br 92
(k 7 13 0x4ca6698b3466c8428c244c83fd351a4b4554a90a5ab04245a62149557982474915a84da26a359d1f66c94334b59fa6610648a8e121466bad4c13361e17ecd244a92d4c14dd2b35e07432665a96f8489f19a6096683938cd28ca92d61e0fe25c3c8369b2ca58cd9f8cd2d66626259a0c66b5da707)
(br 85
(k 6 14 0x5d4d417d2257932b734ccb27c5789120cba9a8d32bc7326d6ebd1f42ea6a5ba342444e1548d5bad437d0940e3a2d4af2a61e4185ab7ca30be328e6b748a9483a1e4ca86d7)
(br 155
(k 6 11 0x39b34af0738ab041ae3f9cd6e1bc73609970917e5995e4c9825554751c0c6096a3b1156089f32ca1182a3669942452b35d6a2d4a3235828f)
(br 148 (br 71 (k 4 6 0x699bebd1466f9528d1f43796eb5) (k 7 15 0xa911a28932b7142bd0a94697ab304da547d3356e4389b1a66fa7d7a21ca31ec9f4d48a1eca21f46f17a9eb6d32490da4757a3e96a234a91f454b34bd3287c2547d4f8911c4951946d3347d2d56e16e9f2846d13e4d9257a1b4a9468b42859a438fa16e4397445059add3ebd0a2378832e9b6afa64923b19a378f62cc9b469325e8990f625af43ea356e73)) (br 176 (k 5 11 0x2f4b30b327c7924499699466f857af5823051a8f) (br 50 (k 4 8 0xb332ca92dda66f8d7245828f) (br 71 (br 190 (k 5 7 0x1662956ed337c8395e294a12bdbebd17ac10715288ab5) (br 197 (k 4 6 0x16b0f304a3146af15edf) (k 7 15 0xb32fc0b54a4890eb5122c129a3eabcad8fe6095e3135c5b14d17499a488537cb528c5445aa52be4a294e22948765dbc34cdf5e96a54c59d6c531fcd7529324906f95ebd1748d4b51d929ae37cb732df68385e8ba46a5b254f492cacfb41cd7a9ed465aaea18c137caf928b732df6839ae27c92a870f21e60cacd7a9e9c2f46d234b5a49822f48d29448a7695a3ab59288726d1d658bf99))) (k 4 5 0x21e6babca3146a1a0eb3))))))))))
(br 138 (br 141 (k 4 7 0xbf32d6326ed74748e95e6bc1d27) (k 7 15 0x69b1cab23cb50519ccb523e6e558d36391323cd7948c7b590328cc734ec2b70be11d062b51e6b97e28cdb34efe15afb2fcd723eea23cc7b58fb2848f35e9ac1050b34a90ecb534e522a260e4dc308c634ccd3639352dd5647b2c28e99bed6732cbf988fb426aa266fba4a7a4ce3216a568cb29196c789b7c4d4db2dc7d9495e2dce61cc9f21caf13f13475564c51d479af07)) (br 148 (k 7 15 0xa31bc51a06b71a66fa36a4cd4ae9b6bda42418fb48865c7c833ed3e23f351746f568fb34dae35e1e95b048192740d33ba94b37d0940ec240d0f10f5b9b73392903a1cc47d8a31ed6312c41a3e7d9cc8726e8626eae47d43476373f24211d90b367e6989fb4d21998c12bc7d35e364cd2146dbf07) (br 158 (k 7 13 0x8d95aa913393a06c728d0f2625e55952a922951d44c87548f2df172d323a5469a9f9435366243cc72a531524b952ad42ea6a3782111a6d2b25d1a46b8d3890f64f972510da5fa681ec744b1a68318e9f2870f172ad5285c884639a45198a7f09056d857d478af44c56d8454df5561cd1917ed72be3628e6bc2479265514666e0c68b14c732accb34d8e35d1d2b48d46428c2572c1) (k 7 15 0x2eaacb735c4d99640e9a334d7469f6519ec3dda4af0422e97ac488f349322dc84a1ecb50cdb314fc988da2ae9a9f97c334b53484291e690aa32a46122456918e6929250a33a1504923343ba45320d26554a948d859ac8f2548c72ac8f4cb04669a69fa666fa3707)))))
(br 68
(br 132
(br 107 (k 5 9 0x57966509373eeaec10872de6e5c91e55d3481a1f4309b2ae6f1b) (br 137 (k 6 12 0x266518bd248a34cf5236f372902a8bacd4f48d60a0457946b92ac28eae13ea31ce8628cd3659531cdbe205531947333d8c558c12dcdfb186d1f46faf6e29129aa1aae54c8557e4a2e4ab4dd6f47) (br 125 (k 6 10 0x166579224f97a234b555b049e88faba9a26ea32be86b71463987328d1ea988d2f652df23a6f946aa93ecb) (br 143 (k 6 11 0xd32cd534dc5993655839aac9b152b31ec3c36d5f32c5f879642e8da3e8c15ea4457d4631894af4a92acb7699662cdb62a6929f0df1f48bb2d46b9824786a337d0fa18df318b5305671d) (br 155 (k 5 8 0x14d50ccb555470a52cd5e1668d25485608cb13e8ea8d9a4756b25) (k 8 15 0x1bebf26cb313bb0a6654ed6cb16e27d9696a434d0ab2dc9f28c81a6c5b91a4d97e9e3b9674186328c9f156835f8998be9474f98a5a37ca3576930f0b92859b552931d65857af48510f20c912fc9f2bd7aa6a3aa518251a35672508545d7225b0f51ec2b7aa62e4ab1a45190899a7c91948b31825aaac65936536a2e4c6c87a3a4f8b548ae4a8b92599975313eaaa3b2992d0c659be43d47a185ca0ed6a6847a864d9670f20c81ace939bf1d51e4b3d))))))
(br 135
(br 149 (k 5 10 0x8d334ab1828aa5a9aa7aa4d5c55936a9d0c334a92d57294ac219ab960b2c5ca4e50d9b25) (br 143 (k 5 12 0x12546c4a51d49cb992a868dad4a917a5bb7c5c9226bb044f90e51936cd) (k 7 15 0x20c16aaead2908bd215828fa78ee41c945c82d57255a53255fc59d174cd4f5cdac60d866237c8ec9692cb12d24e5cad45ac74c109299abe4a23a60c9596b323a668b332ca595e4da6aab19b6119a5496a6088d2d4cde48cd2d4a9d0ae6634325a1825aaa34398cf42cd82d7)))
(br 111
(k 8 14 0x851547916ecd156c12a45f936579792a50616aa51f44852586a36cd4ecb34717e16ecd215152a507550852ea1a3e99a5e94346d0747d132270db18bd2acb7cd886c9d1540d1b19a5ed56fe16a608faab2dc5faf68e3347d156bdb8a442449b5b8fa4697a14f89adcbd86a3615ecd32cc1408bd2a51e55a7c60892dbd1e28cb0936fb4f441c1d1f4955627ab51f48d1b6bd9493f49c2f50721868c15d5074f490c36371d)
(br 129
(k 7 14 0x11d4f5475553721ab78bf13ccdb390d19b2b9fa6e257372ac90c369a2870d242b9b58a1abcd328ec2b709bc353f27f2b5bd5c48425642488b651d846bdd428ec36b1574d988a1aaf2916669aaeb94dcab95b045aa92122699526691a5ed44b4a9b2186c6c49c3361a4b5415cac3214a549958aea452b34c41a56cdaa84a972c15d4cd2d63b25)
(br 105 (br 141 (k 4 5 0xab27c90a3ed732c2adaf07) (br 138 (k 4 6 0xcd609af612564a5066bc1d4d) (br 153 (k 5 7 0xb7a3c2448f83a4b290a94893eab0472cd06a585d2f522b9) (k 7 15 0x54d3d0ab2de634d2568fa26cb28e95c944ae829aa8f070d75a922ae953494a46b8d72beba4a59a41ccb305532128ea4a5221acd21aa990d5c5499a1af1f1af534ed4796d44909614c53d4858235c8f51d21ab8d7555474d46bac6a3cb60e17289d1d5592d2c4c457b354f83aae2e4cd60cfc2dd532ac8fa693223ec12bc8f5192bab85b91e55a7c831565cd1d554ae4a1329f1565ccac2fa0d9727)))) (br 102 (br 141 (k 7 13 0x11d496a28ae24ad982a091aa92e46ba3aa1a8286a3f7903050351436f25497371146ab92228d57bc9736109aa3b0750d0d47c3cc96a3590a336ccb838cb8f95592c8499a7e8f8a326ccba190756e4b29) (br 138 (k 5 7 0x1ae32e621a473266a3370e6518a36585d608b728ccb1a4cb2919916b690c751838a32658281) (k 7 15 0x28c51a4b2120e10648ae4814a444d7e6dc3486d454645d8c2dd3ea7925535514a451c855f5716e47c9b48546484a357d2c4589b39883a9f210a941ab73147d373ed473f14798972a9a822451d9484fae483ca64333051d8596ab96f928b732c8128c409266e28c9b16c51abd7247ccb55e5216e51c961b27))) (k 7 12 0x38b3b0720e855345349b8e8b2a324e8e946cb26248957c2a7a4a8ca23cd72450a4a56a07f2bd72438e69516eb515e48a626ba3abd23a1fd275ca3642c11ae9e8af16a42ae52747c31a6ea1a7a8fb5d831b)))))))
(br 138 (br 141 (k 4 9 0x304af9bac62bd7e658d36bc648e922579af07) (br 131 (k 6 12 0x34d0e27ce6244a5cc6eecd262a50d328c8398abc4c5025851e334af94d8c9592bbe8cd2be529bcec36c734aea64acd34ce522fccb9b96f2bcbf55c4c4a499146a92c89fca5373797d4de971d252d7) (k 8 15 0x1ae2facebf94313106fb1f6a3226958ad7d91e4a5ae4b51713ed3acb3147427e26959f7291e45090a4a97a47a66c235cbf23ca390252ab4852f6ea1ccdb232d734ca331ed6c10739bac26998e5587daf22c9ae5d335823055323d4627c8f26aab2dc84a940fd8e478b29956d34669462ac8f6096a11f575ae660b6bdc4c30726534cc73639a687b2c169a3b2c93a66fb212bf988fb426aa2fc99bee922acc79e893ca45e9965197f532feb89228eb1e2615b3b51e32df))) (br 148 (br 131 (k 6 12 0x4dd1f23b3f2bcd34cd9b2d0b1cfd334d59a5aa3a6b9a72109e429531b1569da3e204914d6668da42df) (k 7 15 0x12537ccb50c8e9ae8cc6c6597e878d350c2b5965fa8c738f887c95ae2bcc71aed323e50a96df1af272873389851d2cc74cc6bc9e6e48499d0cdf7d91b8c86b9530f95b04afaa6a59415555b52d539388334e1e81a664ad2752d512cea9c2503b089bd44556970943cb3a264266e87cce4a2ce9bc249bc0e87311466983dc0d211311ed6f09206ad306863054326eae146a19a71f476373f)) (br 158 (br 96 (k 6 12 0x548adac932a5256a19f6af18e69c4cac9531d23693a1ed70ba8eae44b5a6a19be37e1f3113e879ae20d0f27cd71095d13edf2a71a2c9174fe3a49cdf214a956c2429485574a98488335cad8d9bf19) (k 8 15 0x31ed221e69da6c25a577bc86396f695deb2a52e5491be37e87314fc8e95a1f65fa953f4c55e659a614a46aad1b1315ed4dbe14aada7e33c745914a698f681ab49f63c2440d0f5798e698ad6f8bd4b6a2ae9e48983691a348a3095a69a43cc79f8df5366216f0946d0f31cdf52aa481a1e6fa362b2108d7624da468d30950469a124f9af51a693711ea997286d34a22b4b79f887d0c56b7d4d14662156df28c3393e87c2495a1ea92e54ab5)) (k 8 15 0x37d1b40d0f0da244952e8ab348a946469468db2dd334d0cb4d97e478ca4a85a98f2515eb7212cb2065aa134343cdb312865ba373f0af26ca932e62368b70daaba68d39f97c638c7b4921a48d328ccd8c81e92273092e9cd269f42ac9749f23f7b848699b440b35321564dc347327d522a56aa510a1748d2f4f2148922845920c8f4c863c853f4dd1b8c89f32d52c112d66886cb5a64b53b44dbe1be57a77534de669f8af35e3707)))))))))))))))
  · exact (br 66
(br 86
(br 82 (k 5 7 0xcb2cc8d91e578ff15c8f60a07190af7fa362cd1f09) (br 64 (k 6 13 0xb631b7c2bc8735c5abca622c92234cd211cd384b04849a6b715e989221fd9934cd2244b2bca12b5) (k 8 15 0x37ca332c3260c64290cb6987d21dbe1f56a49069ca48230cb532e62a9122a79462124db7c6728c9734d965784db7c970ca47abd6610734c92545111dca484a271b0d324876ff5a83ee52ff32619c2484a52a88ec2d8fe8f609a437ccb3063230ca32d49226c8711eaf282414c5522530325cdf2a23fc5746d368495269ad46f92e5195269b2ca79964db0c2b8d32a5fe47b04d22d0df849a66189b30caf8d894a32692e2ccac294c24988b2a0909304d3949042d4d284a320d5522d0de5b9a64b8595a952497f8d337cc12d51e75)))
(br 62
(br 107 (k 2 2 0x40cd3) (br 72 (k 4 7 0x5195f191646f96a8913e579665ac2499) (br 65 (k 3 5 0xaf0a23cadca51a699) (k 6 15 0x319445f185291e56e529125f9669f1714a48fae3094f884a529f1ead45a986698b531c8932cb34f96499))))
(br 150
(k 6 12 0x4c43055e529122956d4c511548af41d4f9491f3ee129f09b9895e948fb47e1347059c4cfb94a62304b784a442a4a593a9e152c754e632b26ed7)
(br 158
(k 7 15 0x2bcb7304a90958c91254945b4ac21ccc198a222dc5a95275848c12fcb3472668193358e629b8b331e262bca97da0c3c8df306324495214a3d164449479b18254d5612304a52a45a1831922440c249a9f14a9787323d82d71ae30447d4d451328113254b1e632b)
(br 54
(br 166 (k 5 13 0xa9152aa91290a12256324c8b3471524492a7da0c7f8e6638ca9129e16ec734e325aa432b1a6d7) (k 7 15 0x549121d4674c88348d546506b41932950d34c952263b15d51112c59a3888b1cd3252b5958a7aca65912a92950618e5bb7d1b41d236d1a6d70a524509aa884d552b35ef210648cc45989935c4c48afe5abec6996b2b12252b5edbad0a92d4a53385acacb24c4a92d4a50d44d3a8a92950616e318e2df46d07489af8d0a9426aa3286b9a4994a9474aca8a6297ec4959af89446db7d))
(br 46 (br 182 (k 6 14 0x46d2b8ca6f2740cfb41c88aa2c324240e329b9f6ff0b4d1d4f55e52b0aa3132ab09222d720e1a5a11825128e998cac229e6bcad073ee2258cd74461258ea34d) (br 190 (k 5 12 0x30c4a6aaff35caac25132aa898744d11958521aa8ca26b420cb195453288d3434a5531) (br 198 (k 5 9 0xc12d4a96f437ca931cca4a49a91654224a95a6aab0a4226a9531) (br 206 (k 5 11 0x9a952a0a528c9a4aaa44a0af226a6ab0a9509232b2b22bcad248b02b08919091944e134d) (br 222 (k 5 9 0x1094c48ca229492948a1260509a6d54aaed4266ba6b8d284a6295) (br 74 (k 4 8 0x992d4a3acaaa9066bc245a9a531) (k 6 15 0x244548a09f6a8a332726f4f0838cbfcd752832cea41a67022a612988238de5f2528918e8348d5428cc74895265))))))) (k 6 13 0x2d4c113e0fec134caf13ec75288a0b4414ac6434d4a8916a5c511a3ac66bc24464b222a12910afa3a564ad2299)))))))
(br 90
(br 149 (k 7 14 0x1968396e609e48396e60a242e95aa917b2a4d38ea8a8996134d896593534e0e335315749ecfca911d44ccdb09130d451a6a256e23a57a2654e4440b6d5b490cb89a622dccb55d07184fb8e8a4a8b5d1a8899f6b72c647a3b1b41ccbb090732c4fd458ea271b568b7134ad4d4d360ca45b9962bd31839832111e6589532d4998b02334a52be9e32c3ea62669e43e94a98b128926252aa64f11) (br 142 (k 7 12 0x12f40c4a44b6e30993917a89094a5495b88f2dcad4d91b2b552fb1612b692304df6d9092a531524df7da671f11b54abe5b91b69c1c15a9b94ada98967576a21be6595a9ba488db7d4d4bccb4485e4ba304ea56ca47916140a525358944d256e1364a967892934d2b55313) (br 86 (br 132 (k 5 13 0xcb0af2acb71038d28d479b92aad8ff65bec658cb2c84092ad360c7c2be36525562dd0313) (br 164 (k 4 6 0x47ca68af4d8fe5b95313) (br 84 (k 5 8 0x16e6591f4f53169bfc6693648c6c988878395c5092a8f) (k 7 15 0xd30c64d9a6db107a8e446f99688a362bc286a7272c3351fc50ade262dcd38393541c6934c4fcd330551348c11d54248849408a36d12734da934864cd98ca42be69ca5fe4a5361a481488348fb29546f259)))) (br 72 (k 5 9 0xa6bec44c4c9ba3f1b4bc948fa1f46aae8351f69a525894a4badf05d5b9530710996a9ac1) (k 8 15 0x262a9485494249e912574cd94b323355d4f6920fb1b4be1361292848cd576c23515f898899f6d5adc8f28d2f84aa290d349a9365496e2127fbeef647d31699314cd4f93c440ea26cf52d84b041f53d426c242521a68d3609646091e889132ccfb319511d4a53347d254a13f82bd2952626df2cc3fdbe57beca4a52db1f71123d362929b41c98963a49079494984c4c58e273315e23d36fb5b9520ee5251e4a88f4dc7da69f)))))
(br 102
(br 140
(br 151 (k 6 10 0x751a47d2a4a12442b54735e2699a565c52b55637ab1558da664c6266ba56c12268da66959364ad8f29) (br 111 (br 80 (k 3 6 0x3fab47331cc10babf) (br 76 (k 4 9 0xb732cc7304bf2ac7b2bca3) (k 6 15 0xa68baab1a49728c9f171685890252947cea1b49b4dd1f28894944fa266fb47cd2514ff4dce21a522ad1e44dd1f23d093a8ab2b49f488f2c1))) (k 8 14 0x6b9b70344c9f9a6a9c9ca2aa72b4d51f29a29b41072b5e243fceb714a5223c8fa5c426eae488e4514a55a3565791339d3532b72da0a1a2922ff11f33946ab23d5aaa94d1bd094d6ae26a8faacab8ea7323ed6c11f689a569b92b3fcfbab92b3ec95c7ed6cb38a9aa562b5635552bd38ad28ef66587516e61a449f398b19fe89ab451b0caf6d8b893ec4adc2ea8c6912b32cd63e9334adf647ab45bdf647a3ea9c889ab72ad0ea510ad3ad04388c2a928479282911223ce249960850c4c8f2feafa8e9fcac50afc4cb2e531b)))
(br 149 (k 7 13 0x31b4d5cef2b0a644c8fa3c90256da46651fa691f4b6cab4aa454cd4b495f5b465e6493ea5694c94531d5244cc45b53720c97a237932db95a5325352f5553125f795a5524dd132116e65a221528f2644c952b7156b997ecb39911264cb2b44a444cb6dd245b8af4fd362aeb0a7eb730511af9a69a899d7c4da96a92aea2a8f3534e3729) (br 125 (br 107 (k 4 7 0x14648942c12945359130612ad27f11) (k 8 15 0x5b9521365ba650916e4da2493936a513349e36a9aa8bf2dc8dabefe08993936b6a6aa52a6e2751526d98226e8e830b749d5e519023c83d1b59920c4deac93b044d9cd321fd4926d4a508cb304a593684a931b54c740e6a8d5532348f2a48b7b485b9571b54a448897b32c3681b6e32726d4a1b447409422526a8eac2a8a5b9103a9037193b061229e61c44cb36c8fa1288c6c8da12ff23d522a2548cbcc8956925a93d85314444d95288b6d32ad)) (br 143 (k 7 13 0x54ab4c327c4b61290a6288a6f3311254a6284c4c2b4914c95288a131b0b78d9a6618752671d659cc93899425a6618d313ecb998912b511426365e53142626c10df89986889a61d4918de448e88924479264a96089b1a64d9969913647aa55a2b49147586db) (br 152 (br 129 (k 5 11 0xc498223c6720d327155ab716e7f05593641cbe6e89aa54f16e6acbf53e5e484a960d44d3) (k 7 15 0x9fa5b2c2ad96db35cbf0a5d7ca92dca9a8a55c9d35608bf27d9626cb7475bf131492ae93b044fb2cdf8989b6dcdd3f05fadeae6fabe2a75737c61c44db4864f33147514c718f67197531be63cd62632cd769cbc6da6717)) (k 7 14 0x51aa25b983032ac63857a256e2659615a4494b352dc9b1bf2717154e4f9d3585bc7465a7c8e9aef25b59d18230561b1a6e6fca49913e8ede50915a6fd254218655a4448906a10391a6524a532ad1224f93526cb756a8f491295259151d5a44c24fa129ab8f284912b721240d3594b041298294cbdaf13))))))
(br 86
(br 96
(br 84 (k 6 10 0x164712bc1a9a457c6c32cd2949456551d5b529466364922647d3115e6603e751c44a4c519248cbab8af25cfeff035349428f) (br 132 (k 7 13 0xd737c5792e51ab71b47c45b0c8987123689a0432f26691f68fa2698a6675b88209463f9423abecc39fa2f2716735c7f2862698cd4aa9222acff23f12e88514ea39d091b4bd0319075204698fa7a619ae35e32d3) (br 52 (k 5 7 0x10719635ce33517b1766aaf9fc99a3635e2646cb0a373f7dc9cd3) (br 44 (k 5 9 0x7f145fe29556479d43fd4a6b9c443a042acba11c3d16d0291) (br 188 (k 6 11 0x2d0751764e9a9a73124f450a240b1a9aa66252289d4a11ae7115e6ba068a30cff17cd7184812866206f249d4a10927107261529450d740943312943319) (br 196 (k 5 9 0x949747fa8a8c956249c438a9434d866b8af1fd1e4655675093aacff0fe8cca4ba91) (br 204 (k 5 8 0x4dd1306f184ea409fcd3016a3e752068a9894b19) (k 8 15 0xfb44d0327102209fca108295102509848ea8a544912e9c493944092408c27f63533989335b4826368a8e9d461b4c9485790e712843fcd716a3e1af819aa0494a8237816e054d9a8d78f9d68a504190afc0aa281988aae048f8e4d1a3e1c66a149424ad054a236c6a9a5d0a40b4419743dc0b2226aa2814a52319039124b30c5298c8c635c3fa1caf04d0f45d8c8c63fa450208198c652a464635088c94331474c22454a474d326252c64ebb91192e94a508a2c9cd311fa294a98c64ea18da084f18c419497523a9))))))))
(k 8 14 0xb7c6c8b1168db0c9b25c4da7cb72cc4d5337da26598b344d86af256286267d88f3fd6b445666d98d4249123d6e0ba4a6ca2a509c8add4f356479fe97ac288acd5e2dcab4bc0c464a981996a32524ca122bd0947d5246c5b1b436ca50905f2ca7a98a562563ea961852aaca94251b26c8fa62ff4a596d30d3848871a45d0f4993f8a545852c254626541524a4c649b3681da7e7d099c6a7e9126d6e53cc6922849321dbed5e478692949b136af1f66da6653c5d2bc81a2c40e9f09c693549c9b2de7eb9a4566df))
(br 62
(k 6 15 0xa32ac558b74f863c25195782dcbf28a7d46611a46397e578b22fcaf2ce1241e32a515e3489b44471165094654a6d14657a048914a1b48b6f92e51a842963a9916e6d8e6619e491)
(br 58
(br 82 (br 54 (k 5 9 0x1670924e47a364ad278891b3fb1caf15e63b4cdf) (br 142 (k 5 9 0x39a4e69b057909ec9c9b7dc254922434d45659828da0ea9) (br 38 (k 5 8 0x1473f9a61bca6c7d3d8c84734cd234d7184b04608c141e3291) (br 158 (k 5 12 0xba612a269a32508b238851444591c4a1848d2c11662cc924c6faa90a9304ba2d1826f87a1d) (br 182 (k 4 7 0x491c459127aa9667da62a918291) (k 7 15 0x23284b04a935da5182b0cd41fd5134c71465821cd524ad8f55132a4a12ccef48893344d3584a638d23298955548c248e746398218ac21d01cd8e24b2d075487a489942bc918c95298a1242531c49214c5337d)))))) (k 7 14 0x6186bc251d4a42063a992255e2253e50b0484a924a5091a63a15e60c2460a931d4c4ba610af37d6e618af264a1475827913d6356384a6215e69b047118269b2c2f95eb71a707073608924d8e214a6431d1f60a9a388763aa90a244952112c8abcc32fcc72845ba0ea9a68c730cbf2a4921bf1d4c4694c8b731e226d))
(br 54 (k 7 13 0x12c8ea525d23b894442bcab284ba83196671a6d70a94458e50946579866b9a45794633a6444d8e5995e34c639a6a948465a9f310e24c87b491be7dc263a26288b1c61b4caf95869aa4df25caf41838952a341cdf489aea5) (br 50 (k 6 10 0xb731caf8e872409847908d92d4d1c4998e906a923a0e31d308df1fd221c51113e489744f87431cd365a3683c7552a5) (br 46 (br 60 (k 0 0 0x0) (br 74 (k 7 15 0xc71862dd11819a66f91d4a451639845793e2863a2bc82988a30a2a528439142631c46b986b74d4d3848a5327471fe2f8db57a7c5794252a632b8c890abc1c46757986a34492b16e3fc74834cb0431d09d486753507c6893ac6a55b4c34c509aa8af25689b1cc3186b723e2f41e3aa9) (k 7 14 0xb2c091d20c7f34d321067128612c10c193a2698831cee4d98659964599c4898e8238a277224ce20e889967123c772253ea9136448e237d426351d35c9a61149424e2106c140ca331c718c8639c4833f95291))) (k 8 15 0x84b04610f228c79204a5608711e46920d529524451451308f24253128d82a682bcff35d8281168d715e55a0c72184c1528a54c9223d0790d7848d794b0441aa44a58298a123d969143048954869a12c11e85b9254d1a4891c5092647905122463aca81948f24ca12c114a348b738aa42a4e21c4a23c85785fa8d123cb0502348b52b1d0349021e9ae3512511309323c894a3a51464492320aeaf35ca298a3a79224419ae15f298ea0499608639ae6197e579844a8e2698959ae1caa22889f35d47a09c4958c883474d31fd32c115e4ca0e11f5d68319265826f9278ea454a4d))))))))))
  · exact (br 148
(br 63
(br 68
(br 66
(k 7 14 0xaf32cbf28c5c94628b0c34c731ecc336c8f579964b85f9b6b525eaf3348d9b66597536bd152254a932c54a8cba196972bd7ab716e21b574f4a141850a0eaa1e8b222665a0ecd544c14861e34cc195a64659091f53115e48b4c8d99666a6d7a5485e995829f)
(br 102 (k 8 15 0x20c91a197e9b85b0b66fc7491929af0332c2de072b0c126d2f1b65b9a661c96561219da8297cad4949596305af0f09b2dcdf32d3340cc343e6286c9c61961124b4ac3791462bac25d24e87e25375b895ade5e2dcbd2a4bf62449175be58487aa299a133113e95da59630c5197e619735b33293a66a8cc458d6e658831652b978b66fda53215eb3c3d034245b16e5fb7e4a585312c2a8a5a9aed44beba2bca1b086da5775635519899493a5a51e1250e6b6d21e6fc95831325a878a3a76adc3d5126b3354d216589ac3d3322e5628cb525c912bda650d2b0cf0f22cd337d5114390cfdb707) (br 90 (k 7 14 0x90d8498b7c56cbf81c94969be93a42c110392c242a6126f9a667242339a623c7b2de072b05bd6c6fcc4c18991e2a331495964fd5b664a930521959310865b8df1d2be0f0f1162dc8d96e88a347d5195e4786d1f4bd508a323d2e46c8f4db5c268fa46907135371a884c750f4ad69929642dd0737c579a655b0415ce2128c68f5e8df23cc1228fa91) (br 94 (k 6 12 0x121123031a681cb44de424b9b45b91e4b997090a8a849f4889f284c236a5a90b7c5b95e21287c4c8f1bf074dd2b558ab254d726441a7da6424ff21c9526441d0e7fa7d962ac912549726586c1) (br 62 (k 3 4 0x1bea915509) (br 54 (k 5 10 0x6f60a64305562a5861867d886c15192e25e066f8c12ada68d) (br 72 (k 2 3 0x699825d) (br 84 (k 5 10 0x12d1865b8f42e841a1e4f994451562fd9651975824445d819be8d) (k 7 15 0x28d3157c249712d84b4c849be8d09a399022a88a306fb3fc419a65193c5193e6ba5c41a566b9ccdf13e51a044ac835590f35d2e3ec8334d3e4952f3ed4637ccb1cd426921e4f9aecaa6230cd3848a39a8de6121e5fa564c94228dae4f9151a28c51a5484851c252a379845195e55d2c235f689a632737cba0971cd2737eea13e6ba5c7352cdfc688335eba44cfb41e5a8d14649d2a6f974cac1)))))))))
(br 131
(k 6 11 0x4cc7fa3a579a66bc842b5fe5784f95aff1cc910da56abc50c4c37ac31d60c6c2b4b5485fe3e90e4897e8ea62df)
(br 152
(br 129
(br 90 (k 5 9 0x16e519be579a6ad1be910d388a26a2cac2a6eb1d) (br 134 (k 5 10 0x5a5994c8615c94252d52cd23417d9a4ba446fa4b51) (br 211 (k 4 7 0x913ec2392ead16e92a962be6e48b5d2b) (br 57 (k 2 3 0xb7494df) (br 35 (k 3 4 0x4bd251ec51) (k 6 15 0xc254925b4b3466d454519aa8a14494be4ba450902f97e811ec51668fa46830b35724a90a1165f34caf425222e5525d12a31))))))
(br 105 (k 0 0 0x0) (br 111 (k 5 11 0x28acdabe188cea8a93133fc2dccea891660c9c63626559fe7d9b709) (k 7 15 0x2acc34cc13e5ad2e264d95624ead4f5966d841b2e5e36d337f8d494650aa3432dc51e7f1115aaab2d2f7dc2463957a58a9a6a88c4cc3222db171659862be1b43939134d511a28a5c4e6e2b483196a1c9d53526669f886c9d4552d3f97a56cd))))
(br 96
(br 149
(k 5 9 0x52c972a45ce4d1d18689a3a3fd5fb1d7430d1a30cd7368b54fe3b21334d3)
(br 137
(k 6 12 0x1dcb91c49514cbf20c2368d4752db399a9391c234951c53e41de421636426969991b9697136e4e214ad6fbec938738d94784a8412f094f8e61ce4ed7)
(br 146 (k 4 8 0xc36597f1b4fcd74dd2f) (br 107 (k 3 6 0x24efb3fcdb334d3) (br 155 (k 4 7 0x579469f911999219385f1cdbefb) (br 158 (k 2 2 0x15efb) (br 125 (br 140 (k 2 2 0x24f1b) (br 173 (k 4 9 0x27cab8da669fbfcc309f2b6f327122df) (k 5 15 0x63d09b3aa71b52d3f4cd2d49c39b7c2d63b2112756a8f7906d4763699a4e6fa135505ac768761))) (k 3 7 0x579871b334df34cff))))))))
(br 159 (br 125 (k 3 5 0x156a92bcbf212b5) (k 6 15 0x22235e870331d214242de06d336c10e3d9fecd215092d6072509b2fc8329651b5e0690cdd334bc13217d5a5b8f6cd2a5458198e90cac2ae066dc9c5094334e5634e331b)) (k 7 14 0x6fc4d0d17d372066da5e8da3cbf32c6399b2b206519befb19a849a6d707b46c619566d9dc5f2366da0e263350946d250cd4355aa3c4d962d521334d3958a340c7fa3adf7d8db25669a4acb3ef266ba5c699be6392a4256a2b437cee2f996b535d2f85))))))
(br 58
(br 73
(br 131
(k 6 10 0xb921c9130caf1337d9566d8b569c844892e3e90a568b9474d35486d47460ab47d5788eb4d6b1b1a644e662a441514911f43ec4d1d8da42df)
(br 141
(br 159
(k 6 9 0x55986ad5fd4715d5795d8e871485867f87d50d672c299a832166cac6f8a18eeff30d276092b50d6737d9b1916a6097261a1325)
(br 96 (br 144 (k 3 5 0x2fe4aad32b25743) (br 102 (k 5 8 0xbf26acb23aa29795b561228c99ac832dab72b0ad3598d2268713) (br 140 (k 4 10 0xb46368a36ab53523485104aea66a2ae491) (br 149 (k 5 10 0x44cb6aab456745d5f45c8b6ad18689cf51d226619fe8e92f57ec75d) (br 146 (k 4 9 0xb735b3a37e8650c4c8f2fc46a3acb) (k 6 15 0x1472ba1bed3d9d5b5cd61674d6283617d8a3a346dbc943130e26fd548e9674768a938a2a345d6757d15ead47627430e22d9bea194230df73d)))))) (br 75 (k 6 15 0xfa56c4c7720ccb50d5507d2846b89906a19975b2133d19a48b1b194945796afb0b52a55b7da3292e4c4956b85) (k 5 8 0xdf44cfb4ad73494215255a8b51f55e6f9a644d9a89))))
(br 144
(k 6 10 0xa18db59a7f0d0b331e5e28ea0a86b0b045753355cff556db6981cac5a86d2d44aac31d25e88ac24cd1150f0a8d60a7e11a3ed545ac75befb)
(br 129
(br 96 (br 102 (k 4 7 0x5b91a54cc4469532b1525595b1334e1bef719) (k 7 15 0x1b498a133d0396391e558d205f48acd72448e62446d26eb19be369cc89508b71cd2e2e5528d122578b32acbf46a4e244af5b9a6b506d31d5e5c91a4758d5486d50a54426662d884c94851b46f2a38dbd88c9338edd569b2859ccc6b9245b1a66d2e88d34d6aad)) (br 102 (k 6 13 0x37cd72a28491615ead2452bd38549325babc5f2fca9a96a1a66a3b7f1a30c8d244c72fcb52a4de6bcc417d5a3d932585435b92b97848cddbf3f0a95b9322d5be89) (br 74 (k 3 5 0x5c986a934cc7) (k 7 15 0xb32849b1ccc72acbf6f9a6912a426cbf31cd32bd225ca12112399b45d083988df349225cc348d54a147d0b4a67315998634a3a5c897aae88aa4d3226df11e8a5ecdf34c9784ab46fa5e8896e495115151d57c8e956a926eb749e7e4fd2718898925b48c248a6c9892e9fadc4b98d5e0b65fadd164ada615a5ba234713756cd355d5a8896e92dc489d8c9147612b5))))
(br 125 (k 7 12 0x1111434bd5e3992e15b4695b3715a42923136f83dc452f50cdf9fc242be5e658ad51e2215a97c4d1d445bf3310ab091e6582b5524890a5aacc84d6c5aa1b3117f3f6f884ac29edc45a92b5d15d84cfd8327) (br 149 (k 0 0 0x0) (br 137 (br 132 (br 107 (k 3 3 0x15aaf16ecd) (br 163 (k 3 5 0x2ac9b2af4b36d5b) (k 6 15 0x3348d4f74e59b8211b33448ded48cbcda4a2371a9f26ab38deb989f5eccbb89694c71aad18d468ba5a8fa91))) (k 6 14 0x444cb3044895223582296a2d8d6a15f331fec1569318eb7cad8fa2bd519881134b2accbb89b6297795456586a6b311965baf22da5ca898e459bf5b17255b064ecd)) (k 6 13 0x4351965c9ca1ac6a585690a6fb34cb0df86ad48c96ac19388cc9e8adb0b525ca1cfcd73053d93927a2a4ad3093a5ecb0cb37e4edb98a4b090db928b3849862fd8e669a63048498e669866dcc64f33))))))))
(br 74 (k 5 9 0x5b9724850f2dc7157b04ae9f684a623059d8eaa48ea4415f114956e26269a12a9609326d) (br 102 (k 7 14 0x90a6f270fa774c8974692234c8322ccb4fadc49c37e268da448d5b9869b1364893eb91139386da6cc3a99a627d7224edb40d82af024adc874d91a488db22ccb4b84356e9b25d0ab5062a49574dd2146c899b70737c83aea8db2c921be659273a19637916b72bc9b33ac3a7c872e9434dc3521e83cc42bcc34c543b6c4d82a9) (br 66 (k 6 15 0x48b3aa927c9913669839986579164792e4d8a9849236d5b9326d182988d25c824a1eb730c9f849091a4b95acf416f0341c9f5490f545a62bca92fc996f85492f0337e421a698add6b0d) (br 90 (k 7 14 0x694c45489ab19af090d35d212494c1b6869446ba6d17562492608bac4d2b41ce20b4ee5ca4e46d3343d03424772e64a9ec741c56e2de1e23a716f90f83869adcdf41c9240e4a1a4b95752137e230d2368195216e911bf6948465c26c20930f4cd2746c5b997755a521c495d2070d4f6227d1966b96e1094f44a2de3a6bdbc12cb7279037f897479bf43206155a62d92e3b1f5562d3250b671213114d9528d) (br 84 (k 5 9 0x42427c4f5c9863997e3fc6f43b04439723e90332e623ec59cc61311) (k 6 15 0xb71b9321fe39889bfd0eab24293a1e6f91eb330cd30d25f9a66b9869936839a6aab2d8ce4fb0411f6d4c509109485fe13c749982d1551d0ed0987a42b31f62f90e699966ba7cb7608da97)))))))
(br 53
(br 68
(br 102
(k 7 13 0x27d1d133659370f13f64c609228f2b6bb96e362fcaf26c9134e061a66196ecb87c94d70c1878c181869b04476433f56e372b10f4fe4a6fc344d9463055e23aa32453e4ccb4cb50912d5f4cab6b04cb040a8d3e8ed0c5a95e2fa652143560c6ef246cc132cb617a9f2d51d1830f6fc4c3189299689a8cbd2d4c3468af2d5a64accb36c46cc334d465aad2998cb5261f794856f07)
(br 90 (br 72 (k 5 12 0x24c2d1ec38c352d1a623c8b1bcbf0d495214e2319254daf47d) (br 107 (k 5 11 0x839461c56e88c3d2748469a269e897839f71b08d51b044d6262dd1198c243d91e6094703) (br 149 (k 5 9 0x30b3260c3c92a7689a1f032271b1729dc8417e57b060633c7459) (k 7 15 0x20e60ab71b4fd2d49d212ba5b55d49d82cca5a90c0c92c249791d89a0e4251341e3642642485826999c39936c490a5911abe8fa8e8c69828d12b1d1f62644e7a1365ca128d4f46d928df214b723e1a44d3116f1d8388d4740e709468db254f42c28dc6afa8ea7b3125e5bc35070985b9bf1323ccb0ab37d213e95f071e88d338b30f)))) (br 70 (br 96 (br 81 (k 4 10 0x42444cfb4f63669a1241e1e5bb5cc3) (k 6 15 0x5b97e5ea649306190e6d16c83c863a25681a5c619b52d87906ab044d72439ff0f4ba564c9266b90635ce6b30ce39a848da4e908b32dc8332e1e6f8ce9f)) (k 2 3 0xd3424a3)) (k 7 14 0x12d4856e51c250312d84b4c4093222683a565dae8b749d5d8e84f9728ec4c8ea8f431333d41e5ac118234a44304995b9866d10f51cfb9685997e91868599469315e5c93695adcba4ac8a3052d1b5328504f9c4632dc3196f0920e95c85822271b265250ab388c6c18183064a98a1a83a45212435522690a1a83b5c90cada617cb344c488be4398c4c93e7113255b4c4faddbebd10a489467d))))
(br 131
(k 6 11 0x48a5a5accc13d82308ff4690a3e96b210732346d2b4856096b1b056abb3360a5a908da3e8b34296adf)
(br 89
(k 7 12 0x4b916c112e4590d49d136f8df183251758e3da444c8b237cc12132548881c6525436aa11960a8b0395a147d09fa06a2a44a2925be36a5a26689bfc8cc0d8244ccb3fc56d4b899fedf40e12ad26624e99a3adf426262b54726d2781a56b5)
(br 152
(br 132 (k 6 10 0x2347d913c6a9e49d134ccff65ab4899b67d9fe9f0ad2456a44cff36d3ea79bf470da488d34685bc4d9ad71bf55) (br 111 (k 5 7 0x34d5ac122681ad45a9167d01cdc53593a7e26cd351e06cd) (k 6 15 0x1aeb88b986a6b7916d8f21d9a34c5927d6a488c7af243b353d6089163c9c1738f0e65196d1a2b52a428469a6ad474595a9222b47b226c128f114959a142c1264952b4852445b21ea24468b03)))
(br 96
(br 149
(k 5 12 0xc9a9631ed2e359356d3f66ad215e669ff79aec6c5593f506322bcaba18b569c0c468e25b9a721)
(br 125 (br 66 (k 3 4 0x11956abcb7) (br 90 (k 3 5 0xad2448d18cb7) (br 74 (k 5 8 0x50d2116e2bcc31ce870932d1111d578af4f946658e71b) (br 54 (k 2 3 0x50a3499) (k 6 15 0x26651a428d14611d424e28cabc351a4b956a0491284990e28c8c628d1a50932450c65d6324845b28d1a5d))))) (br 137 (br 107 (k 3 4 0x16e97c2503) (k 6 15 0x11a489422e9094a96a9f0b3c6d0954c5ac0e8646c873347f922df9aa4e2163246838a7c8db8942ad09f2b4838d91b6684fade97a9ed7b4a2f56c451c61281d1c4f696ad98ed78df2b70b1d)) (k 5 10 0x1254bcc33fd2724a31cda6d90a5aafc1ccff8d91b8cb2c31e4e92d3c4663693cf4d7))))
(k 7 15 0x10334cc737c71069b3503569035c8cd34d095b8ab6395e2148d4d52732d2b2dd6a2dcaf31c658df899ae95b344699692a565bad75e334b519a8d16a152845a8e42355a389425110a81a674253ccb3ecd7c9a5c1229756831d1a5b996975a92b85286206cd424669be84a5e7fa6e4aa784d95e8cc6d2f30d035f9ae34ca39af0386808a90a6d9a6d85f25da71b0ad1ed9a2b5111ed6b03958b537df73f))))))
(br 48
(br 73
(br 131
(k 6 9 0x11d6d95657d0c96ccc5aa5a8e8ff15b4516ab928b1d60c6c5ac842b5fe4395e488fa23ad35a97edf)
(br 152
(br 132 (k 7 13 0x14f32d0324a2ad4f32d5a328da4ae349293f40d5b9d1f46588737d424fccb5bacf3d13344d03568fb7d2e2aaa6a1474352d5154d35898b8afaa8aa69ac4cc39b81ed514f8971320d5399a7e32cd39794735c2eab606cd) (br 147 (k 6 13 0x1be5a98269ab456e747d187516e228b71c7971b2945a98db9fa6aaa97555632cd4f44452f37c459a6cb29e9fd95356689b4dcfb32c48b34a15a8df32ea30d) (br 105 (k 5 10 0xad474911dc5796e60a0e862d32f4fe566bc0d33) (br 102 (k 6 11 0x6bd492442dc3a1c81d122394d91a27e3795f4354979a289135c9b0a2b72371211b1311325436a2137baaa28eaaa5d26e5c9cca8c363303) (br 153 (k 4 7 0xba5a9bead1f49ba34c7) (br 129 (br 90 (k 4 8 0x56dd43115aa3a3a5b922af16e46b0545) (k 5 15 0x23244d2f4dd3f58d691151ac11f4950ad4ad4485244216ca488e745)) (k 0 0 0x0)))))))
(br 96 (k 7 14 0x20e364752f53cff928ef430ff8cb2c4fafc8ccdc8e95a474461fe9f23655a0c66c748e27c4f8d6f220c61ab51d21d4313127348e25087330c5b28d1a0e68d2e8832b4da475475544f95a41c6d1140d2a5a8ff1ed0afb0ad81a5a4255793851c0d2d49d1a09a1a95b134951936d9a69b5c2aba14fc42b26ada7f4517289da489a3ab1d7636334c335c6bbfd1319acc95a5a92aaec76072b) (br 159 (k 6 14 0x86909929594266e5f8a36bc0cc30df0ee23d0e066bb4c8ccbd3309b90ecd2a4a1a5f458198e90cac4be06a59be26cd7699b72717e334bf95884d0d2b2fe4b1b1525a9befb) (br 75 (k 5 9 0x1255c96ead0ee9599632d6eb50be65a342b5079335c32d5a9085ca4a5317c7732d6b85) (br 194 (k 3 3 0xad226b516a89) (br 68 (br 201 (k 4 5 0xfb3346fa230d1a72b16b25) (k 7 15 0x16e0e9865093646b34a934cdf256b5086a4ab9668da3e95246881abd2b34ca94a88da432b164915ada4494ba3290a3e91a2451d5aef46f9691a481668fa468d34a881cac914756baf16944c44d466fc35252048d6685d1450a4a96ba1)) (k 6 11 0x1525c9865a9470319a5494661c6d090a92d53d4963684996c706bc0e8699a5a8db4c8da5aa2a268497edf))))))))
(br 153
(br 102 (k 6 12 0x34cb722cdb2fcb924a42931175822fcc346a8c3497a912d430c5d46a842fd4647942af0b71dc6d21cba3051aa9) (k 6 15 0x11d1092131d6b59d5758296a425559d4c52d4251d175525aa341a48d4456a7d1f698a6a4b6129505d146ba0bab730e5a850b4a4296b7cc15ba6a37ccb9384f8d45aa1331165a63051a0b51d2e4e2bd))
(br 163
(br 94 (br 149 (k 3 3 0x3046698303) (k 6 15 0x25c9f2fc69abc1836311471898be9b9ae44e0e46d254d92d485979326e6f996248e2287313ed8292eb498a6e7d9be6590943d8283de43ed3e5096a5791b34d2532d3617e9b254972bcaf5f)) (br 66 (k 4 8 0xd33049f0a30da9127ca125a989f695304bab7) (br 102 (br 70 (k 4 5 0x26ca119d60aa444d4690afcb5) (br 64 (k 4 8 0x3b494c15ba8c3d916659a69f26cb5) (k 6 15 0x172a322c8f1b4af2a56e5d0b52bc4922ca905eb1a6e6f9756f7526f253046f15b61c959a79d6c4ba1728691ea343c91194492c69b9be32886ea929829f13e69))) (k 6 13 0x3d2a4b51514856b1d04d40d752d0b43485a288de40c34819a6548b72a4af1bc69a7d825d1945a9b444502349f447498c45751c5255a9520e7093fc519a63db5d82147092d52137d7e8d))))
(br 173
(br 33 (k 6 11 0x5eb046d37ca30ab28c9f609428d1f49121e3692221c9b2348da6e6fadcbf30d4628cbd2450f50b344acba4752b1751aa91a62dd51878d3819beb5) (br 43 (k 6 12 0x19a86a8c5b12437d7a254ba22907cd8dfbfa44669be8da13550c189a4a8691ea799683c3c49d9a28cc38186f60a131d0b524606459a6848a16086da068da8c9b66b5c292a9c6d3f66a072b) (k 8 15 0x96a1246b4c5086f2dd1a3692a42b0446b7c468faa91725e91e469224d88d5088d54b348199a4352d575518790f335038e92225d3f40e56b51a634e121462d8b787a346d13e95215824252d305be07d3056e4398630d1aa3244245a6234d351a7c61a859a21a5d19a2ea347d2555223703142cd27eaea5aa8c3c8799a81c745e88a911a64ba7e81cad6a2f095235a62346d0da95215826f95211aa32449b284a9668cd21a96aa2aec3c81c74914ad6a34cdf09236a1e51b041beb72fcc3518a32453e50b342e9111751a3e92aa924e4b55d5461e4890f40e3a95ad45e07)))
(br 183
(br 43 (k 6 10 0x34d7a668d22ea4486a6283d5489a0e9fa631d08d5192a34cbd57956d70a12ae2692a1a54d2f4c60f0f) (br 13 (k 6 13 0x509a48511443974651b4ab1527d1565b8a2b51a6508c64956e38af48e9064fa3443d5535d0d3eed244d0f20687c9582286a89a7031970f1967dc9e6227d1d236d734e7e1ae60c6cd337d2143e0e2f) (br 3 (k 6 12 0x1c4d32445195e50952cd1527d1064fa344fa146b90744e1e48ad4698832fcd7819fe8794b2ac35d8288b6e26182b4c4e3627f1b226ab21edb8388d21448ad5f62f70f27d962f) (br 33 (br 66 (k 3 3 0x2dcbd15e9f) (k 6 15 0x25cd327ca12446591628d6e5f91e619225e95e50952cd1527d1468e9138791d4fa34819036b8a32aca187922b5)) (k 6 11 0x42a8d210d35e99a2acd22ea447da1a98a0e2cd54579466f99a49d3f5551b69a7c27b1360a7e988df83c74698a181a42848db66b5c818c137ccb89a4a8695346e0f0f)))))
(br 193 (br 23 (br 43 (k 5 9 0x157555535454326e95cfc4460693cc4669bf072aa33913879aec1) (br 66 (k 2 2 0x2f49f) (k 5 15 0xa30de174a320c77154654f9862dc5d3fd1a26c8d408d2cd1f4579be60af46b92295a1eb5))) (k 7 14 0x234bd3349513141d7a6195620f635ba4490a075527e83a631d16a6099a46e06d72769ea629fc3c4860646d9b2b16e3fc6f113494bab730c6913e4da059a1a4c3204ab3e8909beb71566593ed326c715e8ab204b75a91d43d2b27d1a430f6334951f44da56bd0fa515b84daf4955589b1646f1af11468699826faf4651b4a909b5e8ba34b34549f41ed565e8a25bad45b93e37a34861b)) (k 6 10 0x490da5ac74d743c554d7a1a568792b9e90f4ae6b6916323b518192f4ad9a6991d6f93b58d4f4ae1e37d1193cc4699be37e5a4ee1f07)))))))
(br 43
(br 73
(br 131
(k 5 8 0x4cc4bcff99a42d319624483214ad608d31f56b1b0cb2cdfe8ea26df)
(br 149
(k 6 11 0x4fdfe98a3a16f3f56c97cc59a335222236913f88a5ecd54943a2c0c669a625d6aa295d3367e31cd32d6d31b20669a9e638fb9f96721)
(br 107
(k 5 11 0x579470915e45a4216f09495611bd82468fb031365589b495b6cd0c193a06d3)
(br 86
(k 6 14 0x2a4123511b5454b50959996df08537df66dad4659f64245d89a5a425134664ec113393a5e25c32e4e84cc4c189b342bc8f6092e186fb26e7f1b196479274da36d3)
(br 142 (br 152 (k 4 8 0x16a3e8a926c95a899b0334d3f) (k 7 15 0x3350934cc724a86ad47d2540d2ab254a32a51a3ed374f5132e863a559336913668286da19d2a9ebed6ac11f689906970a344c90a5a956092e3ee145f8fa86a6f3f0fb4951320d821f691425be548fb4956a2d4af1b4fab3)) (br 65 (k 6 14 0xab2cd820b6b32fcab6fa44d31562db34a9194971f42dc4734d324d92744c8d4b50d54a144b55295) (br 44 (k 5 11 0x5b8b32ac976f94669a44a90bf3ed22851f446d22c4a4ab5) (br 170 (k 5 11 0x6d4c428df69b89146e4a3ecd398a353d2430d1f446d22cd1f695) (br 177 (k 5 10 0x9b23cb3077898ab3fc7b30cdb5f8306866fa35664d8a15243b96b4326e3691) (br 72 (k 7 15 0x4c4fb146929be2ac7b26e862cc5f1dcbf4b66621290b04df7d9a63ee368d10a7d24286a4a8dad417e2646d7e46d36cd089aac8b26cd31befb2271b46a5a8690d4951b5a89b46d9b8d18296a369098e3e91b5a89b30cdb46d9b7f) (k 4 7 0x2629fa6cfb32c60a3cb3)))))))))))
(br 102 (br 84 (k 5 14 0x898dac10b72bcf65f916518da3b8de4693643974124aa468ca51) (br 77 (k 5 8 0x1134ac2be2640e564ada72f10f98a56cb15b5a53f81a1f2524b1b) (k 7 15 0x11326ed723d46c116e438c64ba44c304783a7e89a06658c661afc65a26bd06dadccb21d46b9065c3d1d35d4648ad424b1b4ac1ba2ccb5b845996b761865add7e5e841b2d72991869388e5f91aa10d723d6e939a6af))) (br 90 (k 7 14 0x86b08dedf46c9b15d6095296a430310392c24849be8d9a66723a5910937d214352546d0734d7a26c609beab34a4442521608a1c0cff49e2269a5e8da0ed7262a79ae868cb34e0f0f11110b5d111b4c8606244a94861f2b) (br 74 (k 6 13 0x1092152d4842dd22908b728e1242a1e98abc04f49d094d4bab71ae8d264c3518488ce42becd72fd5ec12568388d47662a9) (k 8 15 0x518d22a4a2c30732bd094c552268a32bc9b2eadc30cbf2858257a56990d323696c0d2234d039088da1eaf4b521428b734c699ec43d5e8532e121215b8c669d743d1b46995e4b943094b4856f8db284ab06d4d5424c9566303daac97215226b8ab5786d214e6b712255b4c559c582bd0da42531429be549f417f092654625ca319c21d462da0d0f05b1ec5bc6cfb5197228d0f50966d76092b46d1d43cdf4243521e1e8ce1943d41b05528d)))))
(br 38
(br 73
(br 102
(br 152 (k 6 15 0x1352dc619a66dab657c659af0da58a19af6d596a644cd79ac9c9a98665a133714735e12619a6a5cbcb8a6b451873f1bea4a321977193ccc9f89b1de864bcdf898ad20c26dbe97a466e6bc0c2be072b) (br 96 (k 6 15 0x18f16cdf92ac3434dd2b28656a6f7915b2734d19132428be568d45ba566990392a32d704531a32a1) (k 6 10 0x27c8335ccb4ad250ad5ba124d9a627cb9284b544d6c959ae1426321ab789a5c137254345f9af191aed38185b9a7034865634cdb9387d18f37e4b43484c78d390cae373f)))
(br 90 (k 7 13 0x4951b41c34dfe84921215365797217e8d1f43ea5a5d4886da0f61213252cd1c83a1a305074c46fc3522585892cd8c286362dd1b496122268da6cb7235be639a69f2222dccb44cb9849099298228491214b7235272adbe3ed258da0e1973141da6ad01bd668d2acaf0f69b182c9a7e98a8ab78198e6988d2bc9b34e432b) (br 70 (br 66 (k 4 7 0xc130c972cc609a6ad18263ae4a3) (br 132 (k 5 11 0x5c8e6939fe204b91cdf649636c10737d8bf8da26df31cd309f6092e3d) (br 144 (k 3 6 0xa316648a4e61972c1) (br 150 (k 4 8 0x1434f5078db04d331cdf) (k 7 15 0x37d1b12206fb6b047a86d446998e0bfa8c0c3fcc3a8af27d9431b23a39b7d838d1a60732fc96518ce569066bc0cd337d83751be639a6146fb11b489bea124e4bacc81b5d835d04ba4e63a971b609a62b47f922c16fa0631c7b45))))) (k 7 14 0xe69f20c2ccc7304ba112849745a0dab3194d31a69b40a44609a62fc89579469910d48ae295ae425aaf489074b5a61662ea44cb6f91b40d2d0b251428af22c3d1eca79166d15e8525ca306d98b4e122362790a4b97b17565818af245bf4308b409423690a38c9c216066fc6465a564adaed360ab46f98e4ad325c9f428d21818da485096998e35cb91f698c9c20cba4090a36adc2b46d8dc6451b4d8295))))
(br 153
(br 70 (k 5 11 0x2e4b72acb312a5bb0d094b94639b044261e2ca56b5) (br 90 (k 4 6 0x21c698e2bd17a9690a8891451) (br 74 (k 4 6 0x16e93b045ba4eaf0bd41d2ba1a62d3) (k 6 15 0xdf40cd30735ba4e389a6c148469c2414c772fccb4dc61ab7074ac4f97235a1883adc83b4c65c9e622f4b250b3414248dd45d2659a7d0af4894214c98b053e2dd2734d32228a285))))
(br 163
(br 70 (k 4 6 0x12e6b8e60e6d751b044b94637e0e48692b5) (br 90 (k 6 11 0x26c928e2608a22297a7b4444d8e26f0ee578af488b2959aeab2c22498238af21243b1cebe958a2b7) (br 74 (k 5 9 0x25a36b4c98a0e7d96735c5e28d0f1b52dbc88a9bb0521) (br 66 (k 6 15 0x1f1952250982b71bc298d360a7c08381adccb3fcbf66a42608ca484a35ca64244a13056e378c14f8b4451211953251) (br 136 (k 0 0 0x0) (k 7 15 0x839516fa45091134c64e2447343d6e2ada638b0446d32929be839965190732d7228ca12bc57627276091b32d7e34d0332c3046d5a62687a1a83de4144bf89a0f6337d375b86d245214dd0395b342f4391a481124459225d06f4d8f665a659a7d))))))
(br 173 (br 33 (k 6 12 0xdf06d4c9722dd826197e50b342dc716096943d9a849bebd0b91559a6f9f44397a5b9562f44516d2295ad425ca36096a8d) (br 3 (k 6 13 0xaa388a34690ac110f4ad0a5e91ad31725094660897a9379136659ae83a57634dd6e6189b49d7ecd092558a32dcab21e1e2dd222fe56b51461569b32d07879092152d1f4cd236c6df) (k 7 15 0x6997a911a7092d2246ea84aba21e971ae61a8d1a36837b32b4a12a8b5cd28db313ed2a42b0443c914dd6e6184badd825f89b90d544814dd32b732c9ba4a98b04c3518a321498a86c14242ea45723045550b3492a5a6088d8495fa88492e4ab6b8ab21d22334d35a50395ad4669823396a09232956d6d8d2210a468fab316a55a6ccb41e1edf))) (br 183 (k 8 15 0x16e38b046095e69c252109f318af4d4b930caa40cc332d6e69b348793e48a142a9f45195616d22b5182699465aa345187b18c5d2ac872dd223fd374fd21277270c189c6cfb4f87dc6d03236a5956d315f0920e8db35ae44d4f222d722698b2ca99412de37078785babc970c35ba4ecd12e57a4e951f428d828d8e8bc6f9a611b5b88e69de45b30d9a27d0a154fa2ac915a8a32d51a1072ad2251a422cd8c49e26a799683c3c578e64b90e55b5c939138d9f69f12e186b749d9a4a8fa242ab946c146c745e07175575821e8c11c4d3369229089727caf2859a43c9127d0a3e8915a8a32d51a0c137cd2438ba910cdb8afe9f12149d82849a64bd0746d9a55b5c445ae8d90692a2665a0f0f19a49d2a3e8ac96ec146c745e1b) (k 6 12 0x9390f46d6e38b0490b4c60a12df24e35da64d8659bf0f2456e61a56cd0a18793e1752295a146fa86318aa7d0f637911558915bad425ca320c736096a8d))))))
(br 33
(br 73
(br 102
(k 8 15 0xdf32d254ac9ba1a6ba5640c92c6d2b3d8be40cdf1131b4252736d6c20c7d2850d89996958cbc99ae972365f91e6585fc6d03959ae2566bc0c7f9871b9291935d2b9b88310a4715ad70da468e6a189b044dcbf35e06286b69a7034865636cc3939434ae373f0df31d3352cd784a8a22d4b15e608af6f946db2ad332866bb4cc32e286b2e4e141b4a8a6396a48a6c3d96c8b22647a6e50686489a66bd2c474d757a7e20dbedb15a8e9224197eab818a197e4467e97c0e5731)
(br 90 (br 149 (k 5 8 0x11bb6a862ad530311a63a6ac134c83869db58321) (br 79 (k 4 7 0x2131336d2141c83c6cd3) (k 7 15 0x8d2dcd326c4688e4d96e892a4a11f48da2641d3f4c484c953d4363a46f1a46efe41d1bb890746ec66724a4c449213258e96423caf44e129f8cb44dfe83a360da2da6c8d1665caa4b7818a11746d2358232d1b17257c1da6ad206ab96e40e4a4958263a428da0e41da691))) (br 86 (br 132 (k 6 13 0xb72e5f6928af26c7b28cb92de2669d3c35d822f8a95988b2acfb9891c6096e5d09b899fe69a369f15269946cb) (k 7 15 0x2e6865a65e88aa497aaf75098d9488da55b4fd5223923451669fac288cb45490a9708511c81236ca1bcffbd841abcdb35cab2eb044b8ff27c8f60c6c28c978da06938da41c8deed8f4891b35d0349d82a888dc1e5ad304daa56628ab32dc92166af21ea2266b32de5a24e8e9334755245acc21567453691b59d030817d91eaf21d82df)) (br 62 (k 0 0 0x0) (br 54 (k 6 13 0xc11a69115e4d97e60a0c60a3669caca31865596611eab2dca930c48906b36091328b2b46d8e1a4a11cc9b6f8c326da619c8f51a34d7) (k 7 15 0x304a313e3ed232d15269946909bf0d039aac45acca127c5b9426728c2acb328ce22cc82229029120d821663393ec137ca34282986a3390a519a4891863988a4294428e225954a342845993e95a445b1665093e8b0e2736094624469076479cd52484609a691166831829f2068d9a72b4297434d09549466f95721a96b4cdf4250a65))))))
(br 102
(br 153 (k 6 10 0x6f9335b5a4a186a50b044750f2d8b76f90f254dc939494fd03a1cc49d9168d8a9658cb699870711b9a91a699532b) (br 173 (k 6 11 0xd330c32d2f93a0e44d258da8c5491b37d466d236818d2910df89a1a92a0e95da42346a24b1237e4a42ad4182a327da62e536939792276337d6f0f) (br 183 (k 6 12 0x2ef610d583134950d10d89a4b692066d99635e1e93cc53f1823e8df92a929fc6c30e364590f6d99707) (br 67 (k 0 0 0x0) (k 8 15 0xa1b0497c95494dd0d28643e4b694fca19973123630e7665c1c54a872b13187ad25aae2848d34accb29edb40c5e46c87a7f07436c641d0d6f8d332d2b4364241e6f4721e81a268d93b839439592b26286a5646d694b60f7921b6348483b7d37a3efc435ae87a56494cb37d374868e4ad0f52c909bf474fd37be8cb4ad0750ec6435254dc93cc5074fe5fab0655b58216e4a9ba568692b496d258cdf25e6fc9d0f4ae6246cd32bcdf4b4a3a7695c3e0f97)))))
(br 90 (k 7 14 0x11b4b5512a5212269b9f69890346e4a9eb046091b92c2484a5a90a36609a6672c24764a429646594644caf4ce6a2bda621a8fa896e4f5314948f445370f0b326cbf2bc59819a687cac28cab2849eae89b3987126d2e25e06d70bf0e36d61438c957a96903868fa91) (br 70 (br 84 (k 5 8 0x27c6d0bf08572439fe832369fa072b0399545d4f5826fa131d) (br 54 (k 4 10 0x2fcb720c8f60aaca10c155942df26ca3) (br 96 (br 57 (k 0 0 0x0) (k 5 15 0x9f0388ce819f6319a6b917cb70d249cca38aac878ce8eb0c4a43a5c278ce43986a3)) (k 0 0 0x0)))) (k 7 13 0x25a86a7c6d10d488b233a5628b0c54869a44b9304a923cbab727a3ee5a37e1a36a649685ba3696a4448925a6908d3484da14769c94b746ccb848279948550d0309f89c9c20d3e1ccc34c8cb55b4c418be1cc9189a4ab7107559c5820ba32abac14b43d4846d13e856faf44255e2fcbd6f9527d)))))
(br 73
(br 131
(k 7 12 0x47686a3b6c95a4a2be33331f66593328d1a25695368972bd0a5a8952d5a7210c332c6d25d5a488b930cff428489068d0de506c31d0a1399525d106489b461922468ba36a144f8baad6091d2b49f244b71fe8eb4d6b1b0ad7f865ab55d4b68a8988ca2665ab50d98a3a3e865bfc7d44d1a32d1311b1d4c4af15e8eb4d6adf)
(br 141
(br 159 (k 6 11 0xa11f4bfae226d7f92d0c474c320c9fa191d30d4227e32bf2423e89ba1942073245369096ecd5757f2b2e22bcff2ac912d4b930d5aa38c33fe56fb) (k 8 15 0x9f245554945a95269cac5b8cd5f88f4958e389a62d4bf6f8b51bf134f45abec669a72b44856a3ab54b46396e50916a933254b347dc24a240cb51526596a5595adf34cbe15a5d0c4b523a419227da568936d6cad844d6e5656d2b32e4a8ce4c424fbad8b59e8adad4ad92a3385061b2e322b4cb20c5a95a5915a41a3a7d2862620ccb1a769958b537df61be5abef262b42b626a49722f99692ad70a970df658912b6322b57d1b4cd0a3d6555848ff30ea2b4c96862bcc3187199e87119a5d1b48511ead17f4795e32dfe97e4d5b1595c9fe61da65619a9f0ee912b4832ce5a896d9ed259d792d70a4713e3988abc8ad2d5bea18989f4ac8328a9094699a561dca1489068d0b651a664192a5d0958e906489b44fa8e48a56850389525d24e9f23c64ce23791d5e5195661996ad055d9c8b46aa25789f2464e5bad5f6c1))
(br 125
(br 111 (k 6 13 0x48a7a8689b46d542353143522398b34cc8332dfe4dd1c65839a35829f0911cd8254c74429f44b94513626d0b512268ecb44fc25666581c44f4091eaf24582ad1134f93732c60c4d5aa38c14c63ab5) (br 129 (k 7 15 0x2428d2d4ad093b047b25d310ad60cdd5e2bc9e0ad2d55ec156ebe212c14acd79f8de12ad74ad7f43112515514266215242a124592e48ab47d234b55991d27aa3c2442c4d824267f2f09728cc15689ba39ae4c6564ad6b11) (k 7 13 0x468da88d2c44697334fd6127e8523ab5089d2d5d15aa92155e398af4b8a39af2f44d4610a56b053156ca3c44cb10652e3aa3cbe66214a30a32149756907114bcd751e7f09286b096a42885166ad28e9fa2698a7a16a492dca1a1b045c521a1dd497b2c9f91a90ad242856dc53f4856a2b48557d861327)))
(br 137
(br 132 (k 7 15 0x2dd3337cc725c2353d988b54bb0aad85a90a46a7b434c4a1609669f0952353f8d0ba3055b4c51a3e96a912a60deacb7ece81854accc14c6e22ac8140c658b4988e45de2851b2cabdb93125cb30e2c1d490313665b7ca32bf3632d7b26cabc6ab455966cdad23d93649557a58bf53d5fad866b05b74709f2fd2f1b4ad608ad578ad2dd9ad7) (k 8 15 0x1829127c58c459972716c4b6d3794b95b49c8526451cbccb4951252c852b527609872db5368ca59978f36c45aa2d1c35359897157535106569828ecb666cd122519ae08b5696e8891aa931cb55985496b694b84bd2557b3424aaf4bcbf66dd44959b51286888e74509157ad66218e5199c8b57c45afd2dad94311a4a96a56d845a85c12eb72b4c32adfe27ade2cd5f4b1224195a85256a5956c760c0c4d90d2346d1f4b5116cd11a5a99ac151457ccd22304b316a599832d0fa46ccd3e4b49389b96848acd176928a66a5a25ab32dccda89175b16aa2aa29999651517310913fd661aa6250b055a30499cc63adf))
(br 149
(br 144 (k 4 8 0x50497d0ed21fec135f264bc0c578b560acd3f) (br 129 (br 162 (k 3 4 0x6693f8ed0d2f) (k 7 15 0xc71ccbf258ce419866ba357d266bdab447a3a235116095ab5266a5857d4b92a238d55cb54ce7e5b57f15260922b9526622a4c1adb343365eb0a865a846aa4cd2d6221833f55466d0e3227e99aaaa0a96cd2d55992da49fab62345d214954751934d822dc9b34d6b5d)) (k 0 0 0x0)))
(br 129 (br 107 (k 6 11 0x5d64460a8a96d950d15b458f62bdb6a58af22536cd1374fc928df5b52d826999a4da34669f49095e4454598839b064a95) (k 8 15 0x15198ab71d0b5608f6ad07f9bec5a4eb7ad8b96d85955a0c55ab66d8f6419dc2d4df2de7e2d45255a1a96a5b9733127e262d35a96e5cd6c7f8712de7ead9ec5a92292a26869b2128e890a5a5796b43868ad26c50d822e98e8d1224dad64a18343445258cacc8ca428690d484a1c6466c95220bab313654a4e88cc50daa8af22c1259a2d5537519a93b046f8df86860cc64b511822aab197457ad663094b55a2a25461b310b3a8abb19a3cdc46445c952223286a46aa28cb52c93f4c4c122cdb24a98d6e3abf)) (br 151 (k 4 7 0x14352e4ed32cc2334323b4b93b2c34e4b33) (br 153 (k 5 10 0x6f95e45accc331ccd13147b4d210df59836ccb84dc4df15a6dc44b8e166327) (k 7 15 0x4d906669aedb52cd348435d4f50da65982b6134b2134365865b34951f4ad6d819a8356c716fb6ccb05696adf44536478b525d966bb4cc78690d9e8334cb28cc1ad9a6db55c698971b59a60d0e332724e16b2728cc74b521658a899a60c9d2d485b737)))))))))
(br 153
(br 149 (k 6 9 0x6096a52c594691d54c0c2feba54a3b1b04ba068d609530f11a5aa42d315e659166d8af2d4a969a06cd) (br 125 (k 5 10 0x21484a4e426365e90ac1212af098c268e2ca3ab52962c91a5a92d42b7c4755551e8697a2303) (br 131 (k 6 10 0x17a4c4a14959a4aa0c2a4c137d07550a925da66f8bd66a4437ccb66a7c4a952469be2e4a94c56a214a937d8246cd316ecb1525bb0d9a236a30f) (k 8 15 0x41b4ccd37c4893ea3a3a5f8df65c6ca39a66fcbc2356611ab3b3909476b666906234d32dd970f1061828d214592d56620c855f8ce2dd2287c0c2ccf645a365589397a42b04df0faa90dbad982cd4f95d4d5856454907749cb95e8fa6692b7148857b4c468fabe97b0940c60ad2cda3860aceada931b1475450a84a932f05caf48d175662c99a50c961e2066f99b77132590cd92d2e3b130918190313e48a8e8eb0627371828191310b43066d0ee281dd61213f13659be234cd55503928bac0cff8e84fda65bc961e1828190f56d4b84a357d2147d2d62331))))
(br 163
(br 23 (br 102 (k 6 15 0x41d2f3fc65a772734c6597e06ea332cd38385f6bc6c658a332c9b56e3646da6436d2a5aa226cdb0cacb93851b052584a6f1309b36e36a59a69fcac5b9be549425783b9aeb72354703) (k 7 14 0xa94245482a95e5d6bd74265821250fae9533d4b45f826cafae9752d4356e4ca142156e6d9026d0af1456e4c9f4908d384a064852d6f855b4c712dcaf60af41b41edaea3608b9146878da731be879f5528d1363d8c613c952a4a3468a32bd0228c511a4970c6816d86334c869446f2348132d6e23a83a34bd0be348f52b0d29135c59222349f556b5)) (br 3 (k 8 15 0xfb2a45b9328510937df72d1824284554a5b3d04092eb749d8254c750d08525d6e559026d1f443d216091b24e8d9f65bb06122445b8c638b06061c4b76f8c124b094b52169af419cd7608c1399461fec125cda1ccb91f5528d21a4092e26c975e8d30e29b9be811456e25ca91aea34685f15e4b4ac348fa9122669b5d56b523a4bccb46c42b0435152658991b95a1a46cc122caf34d2d83865a9687a068dabe54c4c519962a61e69a5a9fc1d0db189b32d1b40dbe2aaa4c6c6dd0c81cad0d90913151819973141e6ecd) (br 102 (k 6 12 0x2366086a32c4c8dcad0d0a98d95e69a5b0712f32d1b19657b062636ccb34d3f4b60e86d8c8393b41e6286a06df1b66589b40e5686c847fa0f37) (k 7 15 0x10905d609535d15260cf483cb40c132eba5d5b9324fa5a37e1a8509156cc1264955b9566d0d384a06156913fc5b97cd71ccaf608c12150917c7da44af6faf40e62fc249712ed72e4cb608b954a3427d52469f44d8c63d8b326cbf254a90fa6ba8d1a26ccb13cd31ecbf254868fa511968d5b86d1546917d2b244d7165561a64d96e95af43baadb6b5))))
(br 173
(br 3 (br 23 (k 7 15 0x212a92447d2f48511b40cb6248da488858786d30c8d51b0496a1a245093057a4251ad312d4257a3e91adf1966da0627cdf54d2746d0740d4628cc3368a31a52220e9f2452bbd92f3fcb89af13495074aed225c5b99660a8ca1182a987b3481a369385f21ad7206b323ccb41e1e46d0720f0fb890323d1b41ccbbf881afe87af4454890f33496c0c9bc263a40e56b5) (k 7 13 0x37cb586a228ec9c519725a952614a9608bd236a30f085575825a9be2a4c1544df66c6c28c8d608a3669522a4915a56b030d78d9869d9031ae42966c10a3b18b6cd37e269e90f41d0330e1a9b8df7dcb42464e9da5e87a0646d03929ae2f4c32ae2640cab32e6e2f436e3a48ad5f709)) (br 23 (br 168 (k 6 13 0x1092a4cd28c6d21b5518266a12d74742f49511ecdb4a448999693a129f92544e362dcbf1a6bd81d5c86ac64b53e46d09aa9098edec424cd6b9098ead42ccd7899035666237e1a839530f) (k 8 15 0x43d874fd032d45e88a46c6966a44878855ae645a91a16e439748d66aa45b51a3696a5e90f49d0366b0443cdf5a90324ea5c3cdf60dd44359a5a88f35d3d4dcfb6089b2acfb4888540cb5cccb411a5f986cd51952368fa4756a488df5e8c342c24254b5b482f6366fda58240d0f0b72a61e81da59a16aa99a66fc6cabc9cb49467dc0eba0c36694f69a1e819bf134f469997074dc819befb9689f27f0f4f55535d1d21e8ec94b4bed3784eac28d0f608915a92d5ed0f244b5668b53042ea5a60b355243d2dcc88d9be81d5c81f0d0fba85eb04852a50337c3390281b346bafeb5b4881d5d6923b7b43e136f)) (br 168 (k 6 9 0x49d3f11a54c6c6095251c0c54c244fe1a9691adf05b28d3e46d22435318e9aecd109335ae8ead45a90d5e91b0f) (br 183 (k 6 11 0x332b52066fa3687b04489522a6ba43d5dccb348e859c4c8f41cfb608fb48b332d1a687895244d32a6066f9274bd7d6696b6920650d2f444df8990f4764a9b90337df709) (br 18 (k 6 11 0x96b055d142b3973092a45b9864ca148da06aea126faf47d212304716b87a43cce2c87d489098e90395ad469a4e66c7d489521530f21a65a272740ed2494d744d378489badd594d65acd) (k 6 15 0x95206939be8ea1eb510343ed2c12068d8899970f40ed2cd0df8d8fb81d74103b19666fadd7d565114d62634cdf83a6e37df72d21e8189aa0c6d36e268e91d5550f92a6e28d0337df709))))))
(k 7 13 0x46d211bea315349d1b3ed7a1f50d228c12dcdf4bd1b41ec6911f650e06a58ff54d4f52e123ee4e3ed3d2af078d8b3551fe9ba7e93a4244e3626e851f48d7da7c3ee421f71b96a4e2267da7ac14c53f818bd2dc7d2a48d6f883c6d3b44d0336d27668fb4de131d0b944d3d3ee3616ea3284b32be0625caf84883a7b1b2ad3b698b944d3766b5c819574bccb1831b37e2632e4a37d258694f55d5346e0f0f))))))))))))
(br 131
(k 7 13 0x3fd0a6d254b51fe528b6a872b58d7261a3450e572d0be27eb92785f21d1e978b9a7895ae4ab5bc8f2974f9888f1ad4b28b2b2aaab57895ae48f61925485fed31fe644ffa299611a56ae56317eb7c4cc33fd822144b46dc8d141b50a52a5a2a55a2b66ac1578d3485495ac6c14a46d448bcb54944519a29191fcd332e622acb37f88d9fead1fe8dd8e26df)
(br 149
(br 105 (k 6 12 0x496bea793e5ad5f531726bd314795e4fe2c62e9e27b324c55eab13e57b1d45057d9ab3a7f9f2f88f27ecd5795f4fd865268a5063b1b262b3835c6cbe608fe4f84f97d9717) (br 129 (k 8 13 0x5a5595245bafb210ff98a8a335458ca9257d2753d8b90d0c51632ad17d49da762e86a2dac9f94f1654bc594f57efa14a4695ac111a56a7aa92d4d3ab290a929fb35fe18266a5b4d64c5b97f5b4fe6f111a7a78fe9f93f5b8c1244972a58626ec126e42b357f570c12d4cd48572c48ff5f4b9b483fe42895953daca9227e9bb04cd8cc9412dd3c451e444f6444ceb58bfab92729eaac6549928ad92e59d7d6ec7) (k 8 14 0x222a1ae4afa3c53d4a5aaad3716d574a5aba54d34c9dd58216ec192bfccb0a530c9fbfc4292e56d04428ff4bc84c5a2661c65822153531d5213da0a428ca14a5152ad2333514a4fb1d5e2bac99fea0a42c15ac6c7f9a1aeb3a26e7fd2c5ca151a1347fb1647957a15969a52e3a55d6b2dc59a3c608fe4593e106c122d7ecb6395b271112dd4d50df66583fd2e52a6244a2c4b9127912e5291298abc1ff2150531a58ff23d0a9ab064e1f779135654fc7da25434965a173115049fc645ba7e52ab6464ea469191e4b930912852865490c56e82d4ab28ca9252559a6cd43d92e9fb1e36cd)))
(br 125
(br 142
(br 132 (k 6 15 0x4f4ad0a1a37855b6b2b2a3222565aa9434be8a4de7ac114f312bcaf6a1cdc44af2b2d556d546e250d1b556429e8b6dbd4581d3432c9f36cbfb8ace81d6c5b996b3) (k 7 15 0x7fc844de428caa327262a8a32df40c50d7590aae5a94310d45536062542556e9391a38a244492498b0aa9265196f8ad93351486378d14d4bd45818a5234ad6f865ab690ad636592da182b93fd375552f2cc5ca874d90a7a484cd40e62336a34b))
(br 170 (k 7 14 0x5376ab295b714f4cb5ed3550cafa829a8bd96593965b6b04a3a69965053f4d54d6f94d63503426ea564acad2a6c9d4fa1c842ae4ea78b6aa2c17fcbc53d595f545a18ab5f4b2ae6aea9a5f19042b92c9abc9728cadaa6122be8a15ac17f84fe122bdfea29d451a448cab59a0b3453fdbf1b) (br 144 (k 0 0 0x0) (br 163 (k 6 11 0x28a7f9454c54d84b0484cb444d2d46e12b52f69ac9c8d88b93847aacb732d5a2dccb258a6a6ea4c6d2d48906cd25e96a4e8cc0c7fa3631698a9ecd8ca4edf) (br 79 (k 5 10 0x609537189a5a153718da33090afcc519b8c9c5292d15e7fc6d27466e2df) (br 86 (br 205 (k 5 9 0x2628ca5a5c62709109b8a6b270af888af5bd2f8995754e330337c4647f2a5352155e5596f1b) (k 7 15 0xcbb8a7e8ca5e6354f9697189c24262a8c26e29ac9ca78a6abe2697909939113057555d538cc0c63632df09ec25352155e898b77fc6c2f289cc559515195452d848b39a8a2973192be47a7e7fc4457a267fc6f1bc5097c4e128c93593913819be3fe37b71825aa3693a32236939bf3546531127c6d04ea31a2a6630337d27466ca6653754c42c6ea3a9)) (k 4 7 0x4d59a60c6d092126fc9cc6aa319)))))))
(br 137
(br 142 (k 6 10 0x18ebea8aad8ff9895717b7fb1743a08c75163303262d1a96545317f8cb1ad8ea2b7c2b2a89738d609516698f1b) (br 163 (k 7 14 0x51465ad6a5b1cdb2d2a0cd42829a974a2aa2b4a34ad5358210ac12934d66c6c2bca52cd4b2ad5a5198e66856cd52529745608a7cd5a36658f2e32524adb08946979399b6a1acb49a696b52cdb59e630925e5bd4531ed6dd8b7aaf365b55f5469614d578bec155db703) (br 177 (k 7 13 0x4d4a6ab62beab94db7d0ca125f6760c6c59e36c72de9b89127ccb63c9c639466095b36d451976f2cf1b263370c165af6ada36c72cd3e2ccab31d0616b431f4a14c4a7aacb72cd5b092f6ad9fe57d674dcb39fe97a6e2fadcaf31cbf8d87facd1b2fc468fe54a7db62b596df) (br 86 (br 205 (k 5 10 0x28659972a79fe93cd53114b9b972559ff0316637d1b3fd3e37eca37e9f71) (br 212 (k 5 11 0x37cc121254ad22e6825a63298ab38d16650b43b531a5366e8d957510b9549463fdbe5a99b65) (k 7 15 0x27c6720c3050337f4e2acffe08a14c6e6929d4a2957514f4a8a5a66d945493e57909295724096a558a92e5fe25ca940d822e51926e55c259a28650b04b5336360c18ca05693fc8cc6dbf8d0cd84a6a428a92d298c655928659a6309c68c14267a4c5372ad1ba8f14659033057337cea27ea29e85f19a5a96e59a7c8dad2df19a8dbff1bb7))) (br 65 (k 4 6 0x27d6956d6b0df2fd3e63c6cab) (k 8 15 0x214cd26e3423a9e6694d42d44669bf6519a528fa890a346cdfc68c1216a244edc4d5729b8c12a4af216369384690a52b34b314a4299a30b04a9848508d6c12dccb2cdbe46d5b10c4a90ac129e9763a7c5998e609466f83fd6ecd2947fb04df1968db1cb34f92c27d8e819be09f5456d38952a54f46d60964236126f98e2146537c6d1728d4899c469be1123b97f434c46b66a7a3e8549be8d2943068635a62cd1f52275))))))
(br 140 (br 141 (k 6 12 0x56d3f0af62d4558cdf27d07431ac1cd824fad2ada3c1d55ec58a35a6c6ad841b3586bf21256c97668e62b586cb) (k 7 15 0x6dd0c47906b797e5693ecb0af59996df1bf2134c21cb9659862fdb62f82ad4645b34af34cc7528669093353e56a8e8eb2c57b0c9bb6d820b91dd3e28b4f57cbe3fb2caf4b8c12bd1115edf222c759c9c8e8a395a8eb2cc30c765a5c2451d639beb393cbc5b8f6ad86094aab1ecdb53d5b478c744457b7d6624ea7a6229ec1b2ae284ab5479b8929be9116416eaa83322adacaa7c757f03)) (br 146 (br 129 (k 7 15 0x424b946b040b91e5826fa34a52d56691066aac6b22d22bf0a519b5525556ad8b72d8af3da0ca8847abf3759d5b15657d0c6b16e8311a38a5e57aa25bace124c49ec45724ca92ad18e66b0211eacd0c31d1a9396eb312241afe123fcc7666a31d) (k 8 14 0xbf11e5fb6c566a288a9225cc72be12b32f6559376dc8429edb62d5b47b4c659a659a7a184849b5512a2429092655936b0490d74698ab41b36aa08d6096a4faccd348837d565cb2d372a69ba3c635512bd553053d84932b35682acb9a7accbf1574336c34cad5c99acba3853d3762c304af5969ab3564b2d5551b8c263b270cb29a9ecdd9b2fc9131a33512a8d54a6a7f47849090af669875118e53613471969bab53d11355ac8a8a8eaca93437f89b91e5f9970915159d7b84aba63d663b1b)) (k 8 15 0x2ccd328ca69064fabecb19648956a3abead065e3d6ba68cbabd4ca9946db0b632cb34f8d3a38b6c24b5634d351565568ad27f0a334ad6dc4429ad4b1acb2ad06489571974d50d3e534cda3c84152df599466186fd551d2359613ecb36da71714d5682be8659ab62e24ecbadac1544df2deaaa3a5a534a7d0e422fd4f56c2fc8d1fe865495a5bae4c78e8af4fcb353cb5a97472fe230314b56abea39b6a986d96a57909609a6ad51e221bea598f7534d518e9372de42ff))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, false), (133, true), (88, false), (83, false), (73, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 74 = 1 := hmem (74, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, false), (133, false), (88, false), (83, false), (138, true), (73, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
      · have hcell : c 74 = 0 := hmem (74, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, false), (133, false), (88, false), (83, false), (138, false), (143, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3.main
