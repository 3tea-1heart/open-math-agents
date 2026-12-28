import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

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
    ClosedState 116 238 (0x100089000000000000000000000000000, 0x401085c760601000000000000000000000000) ∧
    ClosedState 116 238 (0x100081000080000000000000000000000, 0x401085c768601000000000000000000000000) ∧
    ClosedState 116 238 (0x100081000000000000000000000000000, 0x8401085c768601080000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 90
(br 129
(br 159 (k 6 14 0x43dbd45b3a9e2aca32cc29d72b7d2e863b8ab2cd362e57f1d04dae5458ecac0ea5ba6e3a3e840c75730d2570b15b2ad3b5997f17) (br 78 (k 6 12 0x8b96652cd452cf44c93652b74295bb2f1bb2b1779a8c3294996ec3d0b256899930d0b95dc9b5994b1d) (k 8 15 0x1731d3ed0f42d170fb599264d96f130b93ed5661a1c47536959f685afc1372f8984dcbd2b87a163762e43456d163a2722ea953d1d4204a56ea7a56cd4c5172989924cc34a29023761b1dba8af9612e5372b53dbacd4c526a64c3490a7b1dd5864a8f0d42d1721b1d26a3e89aa04a5555ba9e8c9868cf5dd314363b75cc885961324b9206eb353144c66a468c364c351dc3954174719a82e44d194bb35ae91a3e8c9568127352e8e26d2347d2b58a3847094b159e899161174879aa04a56e8a1db5bd5d4d113787186ab05dba9364289256ae63a264374b34dc747d13d8eaa64554b9ac4c5c66a46ab240ae61a79)))
(br 133
(br 85 (k 5 11 0x3844d559434e15c9ba56bec90cac5291d43572569273fdba2e4e167a3c414a56896e9b) (br 93 (k 5 7 0x1bb270b9434ef1f12b2b0da4494a6ea6c4d9c2989babf) (k 7 15 0xaf27c2bcb968a9e64ab62e4dd2b4b7324d189913384b935844ce196a1ab9264b7324ee0ad68a1ca5324b98f8c97d8b93757ea31726888d2657e578d15b8989ba52d0c6e98c52a0a734fa6c26c70bed3e54d466490544d6e2248693aaf12a9b3857e93)))
(br 125
(br 134 (k 7 15 0x1727514566455544ea5c8e48adc4899ff890a8ae345166b94c4ea5124e21e267f895ce5728124e4d55351e2a90b243764e95a6244d2b8a856c9d1548593591130ad5d9ba62bfeb23fea6324ffa3a644fdfe97849976a3cfd5b13e5595eb3938a28fb2d49e2705) (br 138 (k 5 10 0xff27f452bc368fa9ea5b051356899e7526a8d2643f99e46a944f902c9) (br 137 (k 6 10 0x5197e4d8dd4c5274acd42fd535319e62972b308d294ff9aab228a9bcb5273fe0ad10812e45ca948d9a9fe2ba46cd6b24c99321) (br 130 (k 5 9 0xbf70acc9b254d14ec33d5e4ed4a4fdff2109f9676d5764327) (k 6 15 0xacaea5d4a59997d9ca4f350e149e6a3865f2d3745b4dd1fe38cb44b5727f9753d1724d9a26ea7a2e89fb767242a942e53d9f94a67a366a07146abb35376b24c99321)))))
(br 137 (br 89 (k 8 15 0x4b5553751515e274a92849712eb08ee81618154ea8b98ac326d273522a2bc732e45fa846d9ad644492e4a885498288bac33151e9b8288e22eb0cc54e8e64087d2bc7367c145158624c8967c744b92a9b95b2551e584bf1dd0256c3d4bc56a559e4dc9d49b844093a1ec6b274971dc5d24d8649d435786d4ad2123b0d21ac34d81ca6ccf39a64479424991f1ed2b56c5cccc7d9384ad1ecf344b95489d1ccb94d88f1cc9aae5c2a5) (br 77 (k 5 9 0x2626ecd497ab212ac99aa0a8ec35210a16194e5faa482a3a4694ad1) (br 73 (k 6 12 0xff23cbf0a754a4268a1a8b8bfe9863bf8a72fc68b3c974b1ba4151d868dd3162e47642275a243517346b66b1053251d8695225f7b0d76709c77689353fe4218a5fd15614362e7b) (br 57 (k 4 5 0x34517254688ee6b14e7b) (k 8 15 0x8693a8f24286a2e68a8cbaa924cb16bd85caa517344950d8d12fca7b589631425c959aa42b96196c90a2e5481dc84d125aa945d4645c973b0863f9a22428ba1a68a8c960af1e92a97a8cb6630533f8a1374af67a6615e435ed331d8972dc86a3c972b1c25c86d2544ca3add12aa7b14b9619ac2e4ee5b92a6e9426799218c775397e3fc9a99282a3b0d161224bf40c5c4d4c543505a88f2414c99693a9512e2a8ce4365a771315f98a50aa5867b))))) (br 149 (k 8 14 0x909318ea1ab92dc7094a57aa6cf23a47473469924c89f7087729d4a7faec254bfb18b922e7faee667b06b4f9525f88d4a8d127ca9255569b04b9dcbf8b93643d214544ca8290b752a6544092bad2344aa7a5f91b3522ac94761a25453314a126cadafd52c326a5293522b591f49b26a8aa5ae122a96a64a58f89e8f2ac97f278e88ec9e42474a9a5e998688aa4e9895f3522b1d22a8eb84275c23985d61a643ca962e035a058693a7698937352648aa961eb3) (k 8 15 0xe114d21474ad0fa474a9499562a54ad11354762e90a5ab9132708e6bf17252c7d0f0a52e44097255aa4951c24d972b38f859a5ea1a96a4c7e3a0a539902b327d218aa1a0e69ba4e770e139a4e9dacc205c28ea1a39972bf8b8b325ab92ad338792143ca7ccd0d7faec3763e47e42112b0c7e2e1215c9431f548226b6cd8b952ee69bb1622557170ee44c7d0f5988bd6d6b28f4b0778b9ad7e414dd4f547324598b3515594e66a376431f47449e0aa39278e9929ac344c566679bb0f08f2c63c9dd1fa58b6112b3559771723affa189bc8490c7c59cd48fa5a8aa54a91525cc6ec7d670f1129e95214b3d225663751d414b0a73352c7595fc5e76c3))))))
(br 150
(br 86
(br 142 (k 7 14 0xb33452b08799a5641966a19332868328d31a7b6c4ac9b36c6d9266e4acb3324cf478a325e5769ec8a6c52b6d8e2cc894e89b36d731309894ab9286c744db618edb9985798e64b6cb722e5631c8b2dd565dbfc9a95268b22c190655c2fcfdb636d3355d5f898d110e358bec7052a8d8e6dc4ece69c893863e14a58d33a68c6db2ecab958db5fc2c85a5f27) (br 100 (k 7 15 0x4c61aa3a4ea367d4b59d1f2fc4548acd531136ff14b9899f0b8684394aa320c86a6d8f134ed330dd2948d8992a1524aa1a70c4d372b0a38ca2a87828c9fa1a7eb3bfe168f9451a4629f4a72ca18eff86cc515899134555e18e2ec4d0f45463c7d4adb) (br 112 (k 6 9 0x28c9a9b43aa6a5b94a62a2c5b97e5da8a9aaa4499565296e2fd8a5dacc2e696559669e8b92cd469f) (br 154 (k 8 15 0x4fd0471624639fe5510d124599c6e2a0d146396f090da25e9b2ad9eb91410244fdc4c2059c4ee365504a0d3c9f3ca945158e5146d6297e84889956cf5c836e9eb293eb9314d118e4f9e54a390aa6e8c28494a549146395e5b98a33ca35c851882d11b475116612ca459664f9e54a5110933d0e4fccf28d7217651ae45996e6113e599e54a5d24e89a124ad0b52e9ab8a76558455fe93a121ba875c626c72bcb32dc9f89f52ae4bf3a9a4548db5c9155d96e6297e8d) (br 160 (br 58 (k 5 9 0x25e9b3fcaf09fa6cab28d8e59a56146c74fcaf2cd2aa5) (br 52 (k 5 9 0x3fd0923e68a2684d151508ac513f4acdb27ee244d715f4b93689f9b70b49d2a1fda2a5) (k 7 15 0x26d133fcaf5b489a3f454245c87f309324acdb26d2718e7f4a96527c89b889f226921664f9e45ba2462154652643168a942beca62a2aa2a1218e4f9e44fd2495264b90dad1528e4368c26886d249524491404391e45b1cda2ac8b9919449d8e55b454a1b5721a2652768a511fe84889b1d272ccb72e493b454a5d))) (k 6 14 0xbf46509262849730f47d1505ccecff4be26939853461e8a887a128fa2a951b4d1a69134550f12b4dc4844c2cdb3454dbea920db14659cecff89d96e2a5))))))
(br 110
(br 142 (k 6 10 0x28ab2a6a32aa4753143f96e858909a3756c4ba9d8a4a6b99197125169aa5216618ff42e5626ed11fe9bcae2699) (br 100 (k 6 12 0x28caf294a0a5e2b72f868952966a90c4d3b052b1d2161ccc3599e05745a6713484a52fcaf61cac27ca354895a1a9a953134856e16e9b5fc2c296165153753676bb) (br 154 (k 6 13 0x55388922286a9d10eb6b144d9fea90d244c89c850b43eea1645118469c48b6b33133fd2b2770f42d27b08a2c7e9a9ca941cd665796e47d0b5f8495372a24eb327cc7528a54a89ca94815b58a75) (br 166 (k 5 8 0x43c47ca2a772b859fe484874be1ea51451d5318fa1341) (k 7 15 0x6161697c4d0f24ea3a12b3216d14ad3f0ff9582a4bb4528a4aabb65314629d468a76152614c55d5022cb1d2bc4a962612b4be8a93a94c314f2fd8e68abb138f9432cb272bb1384862a64893462b4113b3fe268485156d4c94ad88a5ce8a55b71229545b0c4d09099529a284a62a2c7d15a08e371)))))
(br 98
(br 166
(k 7 13 0x95ced7705291adb5c88f61d3c63a5731384486560e6b3998c32e57628345141a791ab92871d0a7a94c9a0a3aa8cc5b71f0a7b6d37a9a96998a946686294b9232a713390a3a8c8d6bb0528da4bc86a6a1a6e564d519454b3c8490a32a961bfc5d87fa83434d850d3645c856714a5d96e5ca628eb6e564c4e18f97f0b17e13e1b57657bfcc72e64231e0a7084850b4d54b453863e1728d386321b663bfe2afb)
(br 156
(k 7 13 0x44d2751d0b04cafa54e7713528afa95651d573412342b6a545626b1a16939132328ab6cbf52e76afcd48a8638db31cca625374ed371342d275290b44cfb05049c4d4a5f96e5d88c97f135994b9593ee11c331)
(br 56 (k 6 13 0x25d3f4156d2747fa64828fa8d0b35493a469326951427f7940992469714e8b3454d256d3f2ce8b350db9f89f59a2b1d2762663b31166102b331c9f435321770d27d1ae1) (br 36 (k 6 14 0x859866dadc9fa3a9892ea929c9d9133860ab31b642cfb9f83bc15355989f2cc958ae246d905ad89722c8358d531ed3b4cd2b36e7e26ae11b70559a2b61) (br 76 (br 89 (k 5 9 0x2950d4554120b1f43c594e1a0a5e82c4c186271d256898fb27) (k 7 15 0x2a4bb14385a6695905385f66dcfc5393e1dd272f8a3310c336d6e7d8d136d4e4fc545b93e53a5c48586999061b6688d14860a3d1b63b916c94744acd1a08b49d398a8c151dde8db3453f485711cc7d4772244c28ade9db634123e90b0a9fe257d312beb251da7897c4d0f49cb3c2c85e6c972167d476ca31dc2a5)) (br 196 (k 4 8 0x85a3e70a9490a3286a3e70cfcb31c315) (br 206 (k 5 10 0x1454a5cb224fd0457f4ede8b98693f3541485a3289a565fb851d) (br 216 (k 5 13 0x5aa514a5ca741a51a4e84ce4285a2aff47cc349d4a3e89d295c23857361) (k 7 15 0x45594b88c94ea944553fbc915a08a5b8cd44f94a5fb846194b05232998fa2870b4cd2b10e9d9c2a0a0afb2be82a76db9fad250ca71b6a5cacfb49c10a0a70c7c4d487409924fd85b897182c854a1526394efb14e9326d2b256c310f42d4a5b94e3eb6d2e276afcd5414145fa0a86b8566505053862a0ff53d27134ea1932149d0b9d8a7a047982a9447d4b451f48f8819a91ab911a5fb841b61)))))))))
(br 134 (k 7 12 0x30cb91455ca7412b61accbf29d3a689515c5894fce1272b8b128d5ccd411a9a8db1336d4e3eb242266d9f6b32fca74e9a305186638c48e3055481759e4ba7f890d4810bf1add57209e53acd3f4c885afd9295) (br 138 (k 5 12 0x991395353509ab1e26e10fb272dd662cc7f226b72bd276884daecb733d4ea53247d97e8d) (br 130 (k 7 14 0xa708953552bf30ccf3443fcba1a869388faa2a9a2ccc328abf4c8bf31da2951274e57655826d8e26d9f134752143c8998e9d97690bed275991321689adc89a42879f693accaf68887aeccf53a9444cfb1121c2c8a731349e7ac3598505671322632c75455f94e9d) (k 7 15 0xd11322ccaa3469b451662cd7e750d14acdb9f99459cd429cfe2ad6e858c70a08d2a92deead8ae4b316ea72e8a916535257852cca7c48b72acaf13654a4eb329d32286b9286a8c7c95c2e9aa50ca3aa6a27e9593ed8a42b95349b3454a8d)))))))
(br 130
(br 78
(br 97 (k 7 14 0x1190bf2a69eaccdd89a972f3fc5f94f2ccbf505458f8bf97855a77178c8db31e3a3744e67ab32fe267fccc4d50d8f889ae6a1956a5acd3b97a2f0f09cace6a548a5acca98b89b50d5352e1a1363694a4cc4d8f27) (k 7 15 0xfb44d8a4a854c4d3342dba50b1c9f22687a9ca30ff295f6ab119435f629626af136999273ed1d36cee385174752744e324f51909152c8b26d2652933133ed8eb311d4d94299956859b649d3342cdb62adc578a7ace8fcfd5b26689376161662457d44c9d3b47df6475b6266b351459c9e26bf))
(br 82
(br 97 (k 6 11 0x13908fa6b3a9ca35272dc9c91d1f64e31d5231d6eb30ab59a6c5849b4786d2a51d3293350d3749ce64551d49d217fb144a91f23d8e5988b136b345e262ce762ce86dd) (br 103 (k 5 8 0x47c2bd4f90cbce14545d95f0b14b3ec9b475665395f13) (br 99 (k 6 11 0x12f47d15474a8c9c1e48f9ed67331c2ab0a12ce3ebb0a38f89326d3922e270b0a928cab51666858a98f9338989ecd5214fe4efb11362a3adb) (br 104 (k 6 15 0x44ca799ac29fa4287b6c9b3fcab42c28b338fa5e8b8a926e3a939f624e7320626b31525babc4689bcecffa6a3ac5) (k 7 15 0x485fe8fa263fd134da3adb2164cd0b49df69f1b67d84abec9b29e8a4ed214752745e6e2346d10add4750229cfb2b93313f7da6e99c84db49d0f475febb106509f6254e153aac18b21455f64794e899b6af026ce6c59da3a4de4e26f3b384dbb0927384a926e8a898351f699a8a89b746d4750247956b313e3b916548c543db659a26b7)))))
(br 98 (k 8 13 0xad9670d42c43566167132ed3b6ea9b1711d44cfb9b85f967134758ea98dd474bb7fccc9d937435868e93b4ddff2116e369765393b4cd1359c3c9c85d95efb30dba0af6ece4da1c49921a4cce4265f76159c9c7f9272bcff9988fa4e8bcecff61857a9e9da8eff49df62ccd117e4a942c78985ba731330d1d3fdb7152664dd5326668a5e9395225caf2a48d90bfcc713950d2193927979c30d7d88d374939c30d5bd3354cada3e7db1e1622a8e9425dbfdb73f) (br 104 (k 7 15 0x45a64935995e22d6f132ac1223ec9d2144d6657bec244875f96f0b226679f6891562bdf631cb785aa411547e26859b69da653644ccf31cfa438b32fcb742c1b5665f9465396f134fd3b489fe85226858af49d135f91363a548e8a32a4fb93a2644c48a270b5b99e8d) (br 76 (k 8 15 0x1f69d93e9b21a909b6bf1c2a729a538daa913b36d368ea26b317eb70db3ed135f9424b89b28566c711321d7e5494e5788995ebf59840a6caf142ff5d89ea1a498ba6dacca161a5421a36a6c69224e15f9424352a750a136ca9254a75d8c7255665796e619f436d4e3fc6f4d90b3ec4fe170d44cdb5f96e2251525d868d24e8ea2628d7e5393d26d1d4ccbf5995e26685b1caf5b85ba92c7142579271715352e4e8ea3e87c3586dd) (br 74 (k 7 11 0x9b1b689afc38abc36d565da26b31f66da26c71f689b3c5448b2bd66c308a956c645a7e43d1522a90a1ec3216af18663bfe9a2cca48da90aa2ceb0cbf38819d3f544ba1f4932729b33487120dabf33cb32ed0aa1) (k 8 14 0x1a4177395d4d26d1f42fd0e7f9745d95e2b33922ada3fc770bd4f05193a6cfa0ee45b0c873fcba30c9b166771f4eaa10b36396e5f976baac2811528913f7dab63845f1f49b508936e8db13393a264fd4d225c2a95f8bb598a9384ff5b8dd23cbf2cc36e2670a858e15253c4d9e850759c86a389132ed0b53c892e83517e7f974651f4baa05521ba93a1ea917e5598e6796e598fb49d3b3fd433f21a6e91d43440b75535117e5996e6799d0a911ba1123da2ae114eff13e359469b50917434db44c20d228ea262254d70aa57e2fc4188e4d94e6d9155fa26a15789b2fd6e22c44b6cb492ea9618fb44cc329d9e8d)))))))
(br 110
(br 142
(br 86 (k 6 14 0x8b2a5033444da565d8a31ad434ad032569b85a2699b1c819164993659a268f0c73596e518915f8c74388b5daac95a2737116499468995e44d92ff) (br 76 (br 137 (k 4 6 0xbf45cc74ac5494a51c0c5195f15) (k 6 15 0x49caf95a96a1a76b320c8b0f27fa6c9328c638af8ba1ac3186688d1408e62fd1e2fccf136c35586718a794258e1e45498b2f18b3186c0c5ba562aca32dd0921d7f0b)) (k 8 15 0x26aa894517555ce91340c5dc4a354d13e4b96e8511a1fe5d5348da2aca10264a6c649f4ff4285d2366a14624a6cff2bccaa90690e50ab2aaa9a8ab24cca4688540a4475043e7449549222a4b725c9f29d0344c4facc63a6e7fa1bc5428859669dcfd151864898f03c490316685244a9a6b142ad1515653994ba166ab25c9b27cea5785d38a9a1754d5491ad1043a2799de999615b5c692ba2890d15373fc5d9a27f42c55adc619763fa162ecc9548b36896e5dba86790eafb1d3707abaaacffc4833c8745d5245956c7156bb2dc3fd52c94285b95e61976ab2668fa166d656c74dcff1462e90e90d169aa5)))
(br 154
(br 82 (br 78 (k 5 12 0x10b47c6a6e29e94549ec31328c8723fb12e2ab8e64fe75891468fd345190f39) (k 8 15 0x5d53561665810fbb0a9b211773931227e81e26a24f702909411a76258447902be98e9bc8458643b10c242d2b45ec3811085b642c0d846a5453f2bc553fe73bd09087b1742d13b09fe10b44e4361c49812a3610a744ec3211a91747c7fc3d03568c79c9614dcff2c23518e7fce44ba522e9589790f1747d13569274bca344ec247e9a44d0b15e9faa34d1764244ca322eaf25e95a0689d8e73451560514863f457da62619374ce06958c340d2b4c62e28b2152d0345d334ae16136c72c28123c52d2b63cc61e7f921243710a35f26690c5c87b3c87266a2a4361266ad19e7fce62775)) (br 100 (k 6 11 0x53642534a1216ad9887dd84712b64e9b1525194f5695f29e41ab4bf315362dcd239c4c1d4874ed4d5189da84a35d89d5bb0c2b5165493eaf) (br 64 (k 7 12 0x2a50f1324297a264bd13b093bd8b3a274831b4e2baa6c2327343424aac3aadca34e8350421a8e2655410d6ea550646253b21c452ad6495936176eb4550b0c2a58e628ab61bfc899fe2ed863fcbb30cba91) (br 52 (k 5 8 0xb32dc5f95e4f96e9d10e579265b97ead15e4393e5bb145f96e26d76619a28d) (br 46 (k 5 7 0x735996ea13140dac743ab47f82a8daa1619228d) (br 40 (k 5 10 0x7fb1ccf13ad118e57a84c5089b1d5a5796e5f98b311568997e5799e62a444da26579fe2a9228d) (k 8 15 0x9b21cb72bcbf1665796e0f36d6186395e6195702186579c54d50427d8e57ab662a10aad1314c08af1c410a8712654d11649fabaccdb6e2166829d04207738a9aa15045797ead98a549c871465396898a27471c4889a4e7fce6829102a6c2cea9a56dc45095389168314ad274e2369a23c8b6b22bcff12ab08f230b0caa1ff39584ad025869fe398f23910d1ccff628c31553a6895b5948a34504ad0e4aa29aa0a84490e2ad988398adb8954688e42ad6434479ac8b51a45)))))))
(br 100
(br 166 (k 5 11 0x1214354145d194ed0909b5297e57b0c2772181a667fa8c87a1abb13b23cc790a3efb) (br 139 (k 4 7 0x12b2568322c9311686c4d0b17e61a2b03) (k 8 15 0x4cd2b24293a128fa7afb09ba98595367dae34586a57132428490d89a1e8ac0c2648cd84ada28a940c8aa12819b8ae88b2be2aa2c849f17e61c0ce64e82a5f6999872147cec868a520e062be56295f7470c78a933899334ad86ff17598a128c8b08baceaeab8c84bacc5195f68a1fe52a4e89cc519b293114abec86aa49d032632144cff86c2c4cd3d4bd192baa4c9d156390b9f89997f0b44d1f4f65644d194560741)))
(br 160
(br 82
(br 158 (k 3 5 0x84a4f132ec2ae4f17) (k 7 15 0x42d332731f4bca9a07132568b91757e7244cff93a7e544c326e064e63e45e122576155e174527224e991a2ad22e819a339a2df499aa6a4a7e81a128591342e5642e2f752264ad2745d0ba2db440d3f49d0b4268b652667f9f681a1642e574d))
(br 58
(k 5 9 0x28442a444942444e4e8f8818b90345e129924e97a0654d3940e275513645d3f9396e8cc554d)
(br 52 (k 6 13 0x153955d46548a5483a49efa2ed1485a2ec55b48bd3489a2f3d4545142d152355d56dca84eb5a852a4c522afa274a95b4922ea2a81) (br 46 (k 4 6 0x3146292254d148497e439864552299) (br 40 (k 6 11 0x7fa12489a24e89b2848a8522b890a13450a491950d132d968a9eaaa594d11b4a89150a1fcb71162a5944562a9a99) (br 34 (k 4 9 0xaca6cff42444d094553631dfe4395e5658a99) (br 166 (k 1 1 0x117) (br 28 (k 5 8 0x3140a9a2994c5255337d10abaa12212652b42fe1257a548490e3996e853153365) (br 22 (k 5 11 0x2a428b755b72aaaa2ab28d5890aab6a8ab2a2a4910242d093695242c9b3287f8a8652558a99) (k 7 15 0x14527c84d84351256d23f5545484a2bb12aa62a2b891368a9777509524a8b7d1455b53189a123463e3162a0cb454f55524e5bc54c5bea64baada47eaa9e898ada84a66fbad0411943d1850a2149284aea227034c53f15e8ba7f2742c2164f094553365))))))))))
(br 166
(br 76 (k 5 9 0xff0fb2bcff95c346396e5fc2d09256314632358685c5c9ca1e85a7e86a131f) (br 58 (k 5 13 0x254c512a2c85f6eb312bd094ec3d11e55216424e89dc849d34672a5) (br 52 (k 5 10 0xc31fe853142a5ad5c479989174fd099ea722ccb72bc5d9a25b98657aac7d936c723e42a5) (br 46 (k 5 10 0x15345594853144250b4c4ffba87a0a998ed462df4ffc68b331d0a072424b2144c3212a68aa5) (br 40 (k 5 7 0x2b4c53448fa2e958c509e95b1c8f11a3faae42a5) (br 34 (k 6 10 0xc7554c590a7aa50aa3ea124e52152e843e8819f7214250f45d4a7fdc42ecb731485508791054a68861a951359) (k 7 15 0x212628844292a62d6457a137114590a629c8a298e47957213fd092764ce6284c7c3c90f17b888921451934d1104911090a4316393a79ac84795663a12acc8712a5121528c52129e86122444dd47990a96e2292b89a2a5316b22d212579fe3ed0940c98a670b055c85398fa0685cacff1ff0f17659c5d4a39)))))))
(br 82 (br 184 (k 5 10 0x2272f51d313fd1784d144c61e9fa665962f3d08bd868a42adb21) (k 7 15 0x2c3214c53926295a261668991e98c9d438bcf463662429171447924e44d365b9523d1528522698a12a3a2f759ed949ca7e93a16409178491742d1f09f429752e895234638c41a8e47d214d113b4f906c32122e84cf4688a190ce6b24cd314250b49d1f486fb45)) (k 7 15 0x9eafb1342d1f42498c348984ac9d038695345d0b47e1234673451099ea3e435094e68b8525e6355d98a124267a4252745d0ba2d942a30d42e6284a8b751274bd334f5314ad5428caf6194e568c3598a3a6d7e26d276392b5bc545f94e26d665b9a21669b0e50b1fc8d29d9e8518e5150d4c5395993e5094ec5)))))))
(br 134
(br 142
(k 8 15 0x4fc68a34baaaa6491b352eaa6ad2648688ab4d2647146a6b4505f96e68c0d0b2ee7e67a62651524886a68932389035a52716695cfc974e9d468972154751953a7d067aaca925d722e56e2573f5f8b725ccf4c836cd28b85f3a9c24391ab911289966bf4ea14234c96455f859661b49733c32afa4688d979d419e7917e51194d27091a8527a679674517d326629f99e59cd606515851d5358485999f2b50e4ead26242e9a5992f48489ddc4bda44289b2455a4f9525ccc495895d8e5eb381852e870b0b9a5a5e5fc0c81a2eb39f895ace4ec5)
(br 112
(k 8 15 0x49c2ec67cd64ea2887a2e9aaee2a51e7e43d3f4d91726b2725f0f618a2a7a9ac9c62c55672b1495561e33c314ad598ad4be624ad9f279a92f47e12142b329c136b7136a72ce6ac52362a2fc4c5514a8eac294952e6a4298b278b9157fc4c59ac611abf324c516662cbc2e56698cd462bfe4e3261289bec262a2a554b0c559485a693fa2cbca2cf44a8f2a889d53561326b22b67b359584ad42c3324a70b331cc32865e5bb1455a362a19e9aa2b2f52c9acac9b94997cc48aa635389c0c27ebf18b319393689a86286a9cfe3e44e560967fd0d5328c93a6a070b)
(br 100
(br 98
(k 5 10 0x4c48fd3410f353fe267dc544d53189c3ca69322fd862bf3589c0c98a2b271f649cff85a073f)
(br 78 (k 3 5 0x8bd353f14e972aa89) (br 86 (br 129 (k 4 8 0x13598c552b0a9cd5498aa6e26f3598a5713) (br 133 (k 2 2 0x26b27) (br 109 (k 4 7 0x11525d2bafa6c45626a295ea5cd543) (br 149 (k 3 6 0x4d54552d273fcfb) (br 137 (k 6 15 0x49d095145ba4e51c5418e4a8c6afc55360f251c550e578be22d5b3692e1529b2bd5b3ed9f3545cff) (k 4 6 0x1353fca29152bc6d9ac9d2f)))))) (k 7 15 0xa1312509c4991a4539155f93222a67d34995091255132248e2451123fd4e350cf5d93e5194261931454895f8bb44cff1fea953a544a94e5d27e6791229cbf0d45d284998a84c89921d3545cbf311654c8d2afa2e43cfc51c5461a24cf4a9940ba554254217654a849f4a9092bd4e6d17e508bf2a52a75142478c34a8652554e7d))))
(br 76
(br 178 (k 6 10 0x12b49cfb24e4551a515155698b2f0a11e52a8a90a4dd1a62c5c93a2e89a869599198aab0b18640e6243d174c6134d) (br 184 (k 6 11 0x18a56a841e8fa56e54a2e444ab2b551154a9153689b4f4773e95b7d19e5789595b1564d9d56e5e8ba168d11543e5e9ba56254ad98a3e8ba174d) (br 190 (k 5 11 0x27aa78fb9ca63156148add4ad11f45d278ab1451e2a2292b550fb8ab0a4c52a5698b4d) (br 196 (k 6 11 0x853142555d8ab0a4298a8d6444e51a4eb2b5507d9ff15215854682aa858a0aa34b1515424a2c8aab4d) (br 202 (k 7 14 0x4541ff151ec974fd42c51f49e9429527415b2f3fe2a454974fd8a5752a8d15a5098a4aa639112a4ed54272ff2be5650d2b988a12a4ae909a2b0a8d08d61b164240d3f3ed2b8a8a1b0d0b8f8d2c849d47eab4d) (br 166 (br 170 (k 3 7 0x9ec85394549d4dd1f) (k 6 15 0xc3021e9b98a127fa5485276ea8a88abfd8a790f43fcaf2fcea8a92a61887a2aff30d8aa10c5619454555e5b6128d)) (k 6 13 0x274950b44c47b25d8a2067db162a368fa42975315154aa844292a2db2f3fd178a89762a340aa1aab48512e8da288d6292b9135a22b2f22b3946849e8a451553b55)))))))
(br 64
(k 6 11 0xb8c545fa54aa9396251ab91b47515f1b5722852a8517ea934440eb62845121d178aa7e1e566c515517ea159a7e9d)
(br 172
(k 7 14 0x4851f5a5095748f867a85613464225c7b4ad148fe145ca128521661a068f93f8bb1490a6e8fd54819f7150d13ec95a2e8fd35773d85c8da4ece50f4252e3ed039f8caaf2b93459e2dccf0be5b8af1e772c58a93940d090ee27281d3509369164a9ed3f1725195a8490e6195e4ab3c44e72a695a84c55424e50352d3f49d99426ab35)
(br 52
(k 5 9 0x5d4251546d45481a7e5f64e84a2a791039f857a7ec58a87f9872b28cfb1ff0b40e9a8d)
(br 46 (k 7 11 0x14518ac323e8bc24626569ea729ba5e8abfc3c89fe05994e51a13a84a72a11942aa125c99e33d4d4e4728dd0889aa284a846519e6197284a2a8dc49133fcb92450915a5b93a679a26289f99e55315728d08d6655142531dc9e4a335) (br 40 (k 7 15 0x3ff0265662ad08516e62a6d273fd5aa142456942b9244272b9425429d15a4e9228499489a135513fc0b3284939bc8f29e89733ea2a4833f43391c6aa3148a98ac31fea2ae4819f690c269a18a56ae47dc4945424b918684d36e233d152428bd36ca8d) (br 196 (k 5 9 0x36ca38c57fcacfb21303109508ca426aa4250320684d345ca12cf25d3f4551b35) (br 184 (k 6 12 0x45d4262b0c4f6428bae50910949d5a6293a49d15206a2ab5421e8cabe909aa94542467c9c0c2ad2a98684c551b35) (br 178 (k 5 11 0x10f7f9872b4553d2061f695c851543d031ccbd3745c2b56146879285552ee8aa347335) (br 190 (k 4 5 0x818e45692a8a8394551b35) (br 28 (k 6 13 0x2ff0298ab4913144e551639665f9396292ab6a843d16d509955522e5155558d0f5c955455fe849452e53d535092c2a6ce42aa1349664c0b33513026897284d5445599685425497268a123cdb66a8d) (k 5 15 0xad3149513b395556103fe9aa2adaa495aa13445915a95484aa4e4852434d5c927486128d)))))))))))))))
(br 138
(br 98
(br 142 (k 6 13 0x11f45caf266898b4d8ca0a2d3fce95e19493d5d2f56a9b4528b7d2561b76328a3fe64af89a4f37059a2e2681a669fb1c31e26ff) (br 86 (k 6 12 0x2e994495348f564565b6ff0db1e7725089db6d2f18e459669dc4c89a2f9da089db6c79a6859b1eb2a50a521caf3291e36dfec91fe13989d05a299) (br 62 (k 5 9 0x2fa1765bbfcc3a6a648103cc84950a2d1a68612547929a99b8a944cd2b30d2a2565e43a26e1) (br 70 (br 112 (k 4 7 0x516568b2549f12f53c0d13) (k 6 15 0x10f616b6be6242bd6340e8aa9ce6768bcd49ad7415e69514919adf45166b71099b68d2a2b24b08a9ac3355f672a50b1d15372bce62491e5652f484c336dff4d)) (k 7 14 0x17d9aa72e1142c9272a526a64892c4afa254a12647fb245d966e12ed747f9865782ebecc326c508822c84d64a5469244790b54a28aa511e9bb0c61bfd3247cff25f0370847a94af27648cdc4ec9b529a26d986ff31c8fa067fb84db4d)))))
(br 86 (br 100 (k 6 15 0x254c736e62579fe8c8bdcd63e93bec4dd536d9ff3b1196dccc23d3657cac255368c9451b618cdd4f9a833a6ca32325ba2d0963a57131365285ba2c9fa12a32168a12f4dc4d45474a54258f03) (br 70 (k 5 10 0xbb4ad131dc87a3e5fb6c5d9b65791f1711f0327cb713ecf) (k 7 15 0x13d12244cd244d044d96e93e444f90e1a5567f9e431d851b4d3690c7344712bccf34a4e511667f927113a091350cd58e44cdb5b97e75146978db3fc22cbb2866ac718e47acc31e6acf24e41a066d966d12a819f132543aa8cc2254d2c7284792ed36043a6e265d95681b1cfe44c59b44bb5ba943447f2fcf218e5799e5da6c7dc9e820db6897e5dd0468e956e18f272dd4299))) (br 70 (k 6 11 0x21270d34939c2991c25d986c9058ce129906a709f2e92aa15d8a15b94d23c9b215921751325586a5) (br 82 (k 8 15 0xd131e82ac992853844d50a64dd44aa92509272de82284a76489570a65392726489962559326da284b33464e9a85dcf539708e1108acdb4394d47f384c9429b44f5424a93d9384d4799eaccbb325c23f96e1fce1324b75393d689742ccc32ec854d8c33f8bea9268a64511a2754ecff5b945584bed66e2264854e67a0ba9caccb72729eaedc27d17150852288f25399231cc92ecc31766d95661bfd362ecc730cfe2571f43cff5b831e065ba665dacdc34d0b74d566206b3535362ccaf535a31d) (k 7 14 0x70a32a1344708fe9905d64932142b329caf256c72fcc970d344ae9a3a8e10bf70d3532649a26d1414d97d93959228baa6899acc599464db0caf29c89afdc20bb755366a00465348bf29d9268cf41e536939422ccc3709a27d)))))
(br 142
(br 98
(br 147 (k 5 12 0xbf52d2159859a64ad52cac2fd4b6bd2150d2f59943bbad33342c59ad2c3) (br 129 (k 6 11 0x1354bca526a99897acd3f226a54edbc67566b499d9f94a27e5f9949d568a8ac69fdcd4b5a519a6d14529312334d5a6a22aab4cc5352172bb189717c9aa56a5c392f4eb1c1771298890adc8d36d0ab9) (k 7 15 0x612e626959938fa5e44d2b47f0ab312b59a5f6915a4ca945a5632bd51b88b334a5f4d366534afb8cc42632b44dfe50d4f4bcff4ad13638a55c8af9b87914d2f4ad5559c8444d662ecb3a1969978af544d1a6885d36434514d0a5a78ba29ca5bdc7e86b18db1436dc7e6697a76276db14a639764dbfc9795a2e2434359c50d336da432b28641c7cbf8588fccd4b4ed2f4ad673f)))
(br 86
(br 147 (k 5 9 0x145295355991333135515662cd362cd762ee965fcad0b) (br 132 (k 4 7 0xa19665fc0d1f3fc8f97f0b) (br 129 (br 99 (k 5 10 0xa18b7296265fb6c4bd3da190b95a269b17eab13652c9b8997ea3136b312e599129d) (br 100 (k 3 4 0x12e369129d) (br 95 (k 4 5 0x652757d51435a6244946b9) (k 6 15 0x24446a6d2b23c832dcab2f848aaca727cda1568d27cb74b87544836aac9f36c9b28d4ab912f55b3c679565b93ab3)))) (k 7 15 0xc8a32649a263d0d172fc1d535514a5234c9a1c7d3b0db418838f8ff2ee8659cac59d1f2fd0614a469931f2fd4609f8c91a64b6d8359d596455f23f4ba19270b192468548da69384688ab20ca35c9d455ba885328bf24cbb42c89a5c7095e89ace8a2dd0b1b54a16e649a26393ea51418f9fe85cfc63ace6b33))))
(br 70
(k 6 12 0x1322fce33f5a54d2144c8d1a6d149fcd45c89b8a98f94eb9a694dd8830e9ab92bcc94782eae7120a76d88355976b94282149f5c9928728d3621c5d0bab716e899463533da2a5)
(br 66 (br 95 (k 4 5 0x109398bab31924c95289) (k 7 15 0x4acab1365453f5483ccae4ec7226b7102bb05249d21aa92b28aaac0d274847a615455d44d9669ba3f552aa93e449ba57419f810912408f4819662984826c72279fe95913a08f4ce1063b956b742c166dac2a7a9b3cae41cc811dc9b1fd7267a9c449363e834abea6952b716e2f9d42ca6a26c8354a94e121d72294e153a74c9)) (br 82 (br 76 (k 5 9 0x2dcab2bc51a262e8a344e821492b26ca2204ab2747d3cacca7) (k 7 15 0xa71e4c911347d72539fc57d666894e55adc2ad730b135369529eb0a448c2a7a6d2fb350f3212dca9ba9272dc1487aa9599410f48f194c9d88b7324cf53951144b30f44feeb416c5a25d26a29cca2cd095d42cd5735a08510d1ba997225d56529ed264e24688a7344b93fd6e2a8a28b381d055532552286a4b6cc34ac53c0c95bfd3628b1f23c5ca6e174d)) (br 154 (k 4 7 0x2ea06ba8e33f26e40d194f4a0db6ea17712b3) (br 162 (k 5 9 0x4c8e33f1c20f4514c826dd4ba38acc62d3d5c46a38da4d29c24c9923e87d269193846a5c4ab4d) (br 50 (k 2 2 0x27f55) (k 6 15 0x40c38932b35342baa69a2351f489d55660d555368aaa9b33c294db4a12938baae449d03aaafe7e2cd2e75)))))))))
(br 166
(br 154 (br 144 (k 5 12 0x2b2a10a4511e5190baa94b956589508a268a325d13f544af5c8fb27661a674f7fa34c9) (br 140 (k 5 9 0x85a773f2174540d3918681afc5ca767fa8a64b6d2f) (br 139 (k 4 5 0x529e4578b952a845ca34c9) (br 133 (k 3 4 0x4e46d97e40cf32b) (k 6 15 0xa1966284c33848d324badf470d56662846da367287c7d313fc09b30d4aa1144e11768d3261e9ccad03))))) (k 7 14 0x4fce18fa5697cccfb4c4ff152689f73940c95a2e46c2c3fccea8a7e578fa428990a20eea521cc34c974752bd4214b510c48b14a3dabc5ccfd1a10661bfc95a3d9321175908b99fa7236cc94ba82599c319))
(br 170 (k 7 14 0x3852f46452cd44d5398fa5e4d62687a329d0a52ce728c89ca966b7d2826358114a46afb399aa42b4db42366ab491f49e7e1c281265675d4c44c53f1448b27e4b9168d3250a3896d5f55d2355f18c756e4becee726d2629ca327d) (br 174 (k 7 14 0x2e95b17672b09274fd3341234a0a4298b24938bf25632e123290a2e8f86dc7d1340c8fd454b5149d9c33949eb63ecdb40d172770b0db5cc7d279f9412729fa06e122670c65665d4a09c2ad24f7d3266335) (br 178 (k 6 13 0xc9215892fb39262b690f40d0b45c9ca7f7552a3270992ad0f2a08baa955a5d07a294da42ab645e7e8d13f4688db688ba57034fd2724f0b4655b45) (br 182 (k 7 14 0x27d754844fcad8fa4e898ad85d044e91ae10c94ba7e0f28155d66584beaaf39528408ea52a84c92ea9fa4f415f409ea51d5421e8cadcafb39369415f557284989592045fb85424cd3f49cb7ce682be9b4ba4fcb30da19caf3a8afa766548882348f2a5384c9568b0b126148757e7256a9499a8a9cd6c2974f2fd6750e4281a2e8fcfd1b35) (br 70 (k 6 11 0x9d121acce5711b68189fa8a7fe34f615f45eb2b8cfcda2e4914b84ee7422f8554773395854b3503291e7f8f2a59aa32ad0979aa7236ad2272c4927b08573fc7956cd54b7d) (br 62 (k 1 1 0xc9) (k 8 15 0x5d2894b410d1a0a64c938519226166a934682ac90b5059d465c2ad2b650a3247d0f465669f992175614e4513254a25c6d2cd3113ee1087488d21b6651d461175421947a54d373fc65368c73fcf2a50a51b4ca4793ac956cd49c95a22656d05314854a27341464c9564ad2e836c871754245d22308d2a51e51911ec90c94b90336e7e4656621e93b62c4a73413254a9d9ae344c6ea63a6e49dfe21c79384c9c68a8a72a53847a166e13244e50352d0f70a5c2e8874be72a54e9411378bad3394bd3142cbaa62a19595a5319cc7d2719256c668b7d)))))))))))))))
  · exact (br 156
(br 150
(br 130 (k 6 11 0x598ab27ab386cad1513795a929a95256c97868b96390f2fd67130af89b6c49a6ea189bc9d665f8b0cad5b50d726ba270b) (br 158 (k 4 7 0xdb11397a46a3a336512f89a32e1) (br 95 (k 5 7 0x1671342cb2932a09c3272262764685a2c91aaf3f) (br 109 (k 6 10 0x2570f59d434dd0b47c2947b2bcc387d3c87ac65798e454c56d4a7d4e8243cc79ac4c87a9e42eca42e9b31) (br 151 (k 5 8 0x12722a18b53b28bd2ae6a2ccc77095ba0c4c9fa1b3b) (k 7 15 0x4c63f2318691cec2cd7a5ac2c5e868d94998587f86b2e6fabd626462be7631d5d2c32b2ba9dbfc17b0f59e46a78a651ac693967abd4e8225663c8d652cc63a57414edc22ea4ec3fa518e5793b50d5387a4e530af49d0f5e9272cdc29dc8e6b13))))))
(br 130
(br 133 (k 6 12 0x50cb329e5f9673f09ba7a6e5f8a5485ae2654159c9c50e430f4cc2953b629665f9335ccac142c55155e5997e0fa99d3d724ce766bc642f47d2354a4b96713) (br 109 (k 4 9 0xb356d3345412f4f2fd0f2be662be5631e3313) (br 137 (k 7 15 0xdd4658e59d74a3a5e9dd2464c9755d27c3a66d58c74ccbdba859b1d274cec643c7f2a87fccd162848f2e4c557cac2acb95857a5498e2f4a949cc7298c75087b014dd2857f59cd4978ad9bb2f4d551879465792fab83da75512be4f0d) (k 6 9 0x53d5b1872724f330c393a7e9ba668cd0caeaca57d3b59632a28af86859d8461a4ea7c361f2b0dd116a72fc9b9592b4cd76ff))))
(br 134
(br 154 (k 5 10 0x12b59d2f1036195edb06ec3d0349d8f42ca649c5aaf74a11a6eb0c28ad4a72ad4313) (br 166 (k 6 10 0x10347c5ca62a2a157507b17d1a6e8d2c523f551866b9fe57c54959b628d3147e16819d42bdb685a06bd) (br 172 (k 7 15 0x3745aa2a629ba4516a628fa4ee54568fa6edf4276268f97695a06655852cd55276762fcdba38abc4cbb7faf42b49dd689dca8db5d47fd5489ad4899ff155e9446ea2a62a8a859744ecffb58faa797d554dd4c9a4454975a9663e8b54e890967153145dad57a810d79f8c5a88dd4e95e40cc2aab3b51c95bfd7a8d) (k 5 13 0x17b13189a4ea8dad5f12f54626a7a6293d4d432ec89a62db11657aa33b0c789a86ff1a30b))))
(br 110
(k 8 14 0x10f1ae9887b26dfe3fe77234ac2668fa1f4d57d3b52890a7aa5314d243d323447746b0c2fcaf4853d45656ab17a548a55154d28b35909239e89da46a5519372ad1abb0aacec639a2991a290a36b226254eb3155b555085316b35d2faaeaaba11534ae5ea3a778908ca2d51a9a564c47daed957a2a695a653b0695856daea2abda0863a6cb30a2a2ab24cc37114c749cd228c31a56af31d2729942ab0b314ca199cee6b13)
(br 158
(k 7 14 0x25e91a043fd4b4d3844c62693a325be1e554a517263adeb0d951526668a2b7d266aeb864626323a690349c4798e54ac29bc4cae9a323a3899a8cab266bb4adfebd1852bdc240c5f9a2a31c2ab2ed7ab5)
(br 138
(br 86 (k 5 9 0x54cb1b0f4553d312bc2a576ff06395ebda08754ec8d28246af66aacc4cbf) (br 94 (k 6 15 0x11340c819036b84db0e95916552be26a7d8435ec257a3c59d5b8190318a539670f232a0d5e2644d3f91d4c55d332be26a7a633726687b7eaba476f15ec71362bd5628d76ff) (k 6 15 0x17d0ff2be4c95f7d52d944c98b413842ec8993e81b5ca1528a9ac255cd42acaf9adf58a4ca34344db2a549564a314262c8490aceba8ffb1a7e57ab251952a49f54a708c5284992a51b4d)))
(br 94 (br 93 (k 4 7 0x43d2b40c295ae4d98b2136ca3) (br 145 (k 6 15 0x49c35d610e88d26921aa98a810d7a9aba6523e97927a9df49ddbc6d94e45a665a95e9d02179db0abab7d057d554c24ccde28d3343d4e26cdb2bda2b923e458de99b1c4cd46ff) (k 7 13 0x1b651a954d4fc6d9fe1af212fcdb85a0695842ea24595ea52a681d6e265320693837ae4d14b890a173328d2752919599675d52115ab31b6278d65197eb3e154dbe9331bc8b63897a42a556d4d2265fc2ca37fe946d859c861757))) (br 166 (k 4 8 0x8fa332108d34881b0e91a3555ac9c335) (br 86 (k 4 9 0x2fc7089b3848d18d308622092250a966ac5) (k 6 15 0xa11a66ac538499282529c22be55b5c9fafc204a19d8c670956c59aa74ac83454aad97e91ccc8997e97d24a29d4af57c899b65f852d64692855656d3faf8eac59a9328d14a44e827d))))))))))
(br 151
(br 129
(br 138 (br 149 (k 5 13 0x15757d355370ebaa7f0d66470a27614dcb4ad69fd14c7) (br 137 (k 6 15 0x8b18d26d16b0da5572a69d89b4eeae4eef631e678715a8698a1928b5edd426cbf5e94a6882ad7a64d04d14d55b09045a9dab60f164996625b36586d6bd9454dc9714f7b2ad36584f651c55a9db763) (k 7 13 0x16ac311e9b27648986989c24ed3130ce1b1aea1469b6edab14663dec4daac2f6f6abaa6b1abf3b14ebb84cdc2ed4e376d1b16a79d85362c4f1b864a9cc53982c27f5d8f639a9c932acbe14cee17b3b314ad599094757f67))) (br 134 (k 7 15 0x26a9d2f4ad09bdd5994d4324fab5ab8b930e4293a8a4d613312be8e9c24757b69187539215a545619a284d345a89b4dd092e53190a1e26e95a6d9faba4f2331626d7e53a86384b914e5fa6e564ed431decf3f) (br 98 (k 6 13 0xba9865aa4e90cc4709725aa6661a4f234fc4fd6955972638b323c9b27f432fedf1d2422acc78ed341365fa56aacfda1295695363a98a4345) (k 7 15 0x4ddc28494393a5626ab326e1e18b5f551ba96a14ea3d8d279acc626bd48444d7a938bd36e1e90d5484a434d5145591e26d8e4d5234c5725545c9933f0995face95c8c31eaaa2d353a2acad0754247d5c976850d25d27f5f1564ea8b4d4eca6a629fa4699528d14244250a2495ab914e4d8c95997f6f31d7a15a4d9a2ab14e4d97f6f0a74ae7e5fd156b1d))))
(br 109
(k 7 13 0x30caf18699c7463a674f13a428c79a885868585028697e63d9e2b0921a84cc48aa8a5784bd5e1245509638beac35b0bf344adb0a8a63c544ecab8ea82a4da6671322aa8a8a9fcac86825d673b4c6b64c5554b4c52a6b098f154362621a8a9fc5765ca0d6cbb95c3cb79125095a4252163815abb0fe7c67d5f39a768999c8aa3ad99869ddbca7a2661b1e671f)
(br 137
(br 149 (k 5 10 0x13d53d7b2a620ab295b41b4c3c5055387d8ca38c32b270c567a8ca3aa4d5c629bb5115e2bd8f45) (br 147 (k 7 15 0x7151b44bd067545a29987324ed6b30b96898e59b0c86b360c786dac4c98b535268e435355277e3592628b0d5255316693bd8c719caf64c5f22497297563445193a57c34a8d4eb69b1726898f5e966638159478f31cb386899ace9258c9360dab56ea6ab0a3926adcd566167355e85edec6198c33946772ce1a7b) (br 153 (k 7 14 0x16b5ec5463256d6c8b159b09726382f62a82a249ed3ee227645967452e4ff31ef6d117a6295a565795b56757d452c241541b3d1c4b756cdd3e2a11b15d08c716663a5c63edc5cac27f98ea9159d5a9e46c56b611b1525c2af46aaaa5bb3515663a8a31cbaaa4b0edc63e4d81adb42416d349) (br 135 (k 6 10 0xff2e462aac3767a3462a2a65b532d628e53a6cabb195f54d5596931376a33515b4790554b02c9d24246c9a5ca94565a2a69b2ceae326d30d) (k 8 15 0x56a2ca9a9e9b116ab0c192661dd69ea9ab654d177b2f6282a7b237b8a915399532d09b15a62a2cab2be2b455446196654db72bcc754830d6cddd290d52726344b0aaa64a629eab270c343267aaca63538a8c754ea221a6395f15a2d5c5ed524b8ab3fe2a22ece15715a996754eaea88a3a28bd5789b2a58f6309d2b5564553611715606f616aaca62a290b0d524d109b8ab1c436769721a3462b81ab89a9562ada2a331ec709)))))
(br 149 (k 6 15 0x666aeb0b0ea9953b1aecc718eb35453f0e6a992618f1525ca961a462b73b4c56618e4ddfd970c3a9956a7136775dc3d451765353190aa2a289b50d239fbfc58cb38aa8a2c715c9aa31f) (br 145 (br 93 (br 99 (k 3 5 0x3c9fe87a6c8aa671f) (br 84 (k 4 8 0x86b5d4f50d5b3fd372671f) (k 7 15 0x9929a708c51f532204c70d13229e98ac7535386b28d368f8d726c9993232a3aa7cc955486fa47ede29e9b29ea747e1a06b5cecea753d5b26c4d89ed77f9212bd512a2b1adf099baf43b93626eff53d6326d4e8b))) (k 8 15 0x5bc35d4393a9ea31669397359d21999cc7f2bd0f36e1a2d747ef6a189f9a2bf29cd7c598e135524e7334fca3a672743cc7599ec4c9a2598b33da4c3589e49d634b98e49c3735c344b94364ea79acaf51893accf62ccbf49d6c708fa488915fab66889998e879cd6657a2c3989d16d6325c16cf2c7178ae49a3e25c8f9cc8b3597e2d4dd434970e64292f094b4a7ac66395f152873f0ff60cafa197b5f9aea7c9c43642968af8aa7e93dacb1a2ab7a7e166a9a7e63d1c6b5be4f8b1192fcaf9388d8ad6d469b09d6494a468599a26b0ee639ec5fa2c25d1524aea2d4c938a6c4e9316e8869c4bd9763a64a83b93a8599ac5fa2c63a6d322fc8b12e9b22a96d6e9a434c52d5c2c3)) (br 153 (k 8 15 0x4bb44772b69daa456d1e3bb1cad9213d8de54d3b2f654e76338d71f3993b1ad2e0f7276390949d3b35c9da4e6bd6e1eb3186478d731eb635cbf0c52b454a76de274733392e63ace3e35cbf7fa2c2ce4e7fa4c17eb3adb16a195b344b5455216ba9e22cc725c9d8e66bace3e7fa8c19e76cf9ae2debd274dd332309dca72f69d81e6717ce62e52e6385f26ad72fd1523d4313b5b93893d6c8ab5e1eab03bcd4bd6bace2f6a69f83fd7ad72b5162acff50d27908618e677638a7bfc8a8de2fc7d4ebb) (k 7 12 0x4846bc348b2a42f4a935e870f49d1f1212a43ba4263852b1d1e6bd0e4e2ed3b31e3e0a99db5c344c7a1a3c68952a787b0c87a4e8f91654aac314f64dab61ad5b9d89b09713ede1cc9b22cd616d4f3b87a3eb3)))))))
(br 161
(br 130
(k 8 15 0x97ab95e59c4ca795e968af53e273313389a1a8cbfc2ad8f57e668ca1686cac166519b6671666ddbc959464193e4ad6661a5e663fc7c28a9b9c261c7caf99aec4761647c8faece12be6658c9753cbb2bce18ca1a17657cce567fcfc55cbb2bc15f6f26e9f3f859869b8c32ec59c2e662ed1f4ce572109fa9b2b5585c92f0b4d93b58d3335d660e627ade4bacca9618c335d760972a5672d4f5333746ecd6270f242344c52853f374295a28791f2ae824ca66b324ca392621ed15049959a6e565192b4ccdd35d761ba52b44a907347acd86156d125aa3c362727)
(br 109
(k 7 15 0xb329cc311f42d03a6899c7d134ad5640caf4dd2b44d1f9da9485863cb62631e3e4fe06ad22695a468faa2484af4c67e2469da6689cd61229f234ed374cd2b15e3f98f1318f1f2ee5a4cd234ae7a4753514e4ddbd5f09b2763b3f81af46390b5d91f4ad239f8bb25d6330d139989fc753581b145d91f84897574bb9691d4d6070d)
(br 137
(br 129 (k 5 7 0xada6c98aac9ea8a8ea6b7f2d2c5ad6add7c4861a4c66b0f) (br 147 (k 5 9 0x4db16ad9570d2426ecf462862d75baaaa7b4109b878be1ed5e26c7ba7c8d45) (br 153 (br 133 (k 3 4 0x9bbfcaf2d34f) (br 53 (k 4 6 0x53d0f2d6add7c8f95eafa1f4126a2ad7aff) (br 37 (k 4 6 0x18f2cd6b067559dc59a1e3bd6d7b) (k 6 15 0xc794f4dd1f3fd8eb3966dd18ea4ddd694c463966988ffbbad36b18f23e87b1d5659e2c8ea8a7fdec31e3e57abe879ff5b)))) (k 7 14 0x96c7d4f3fc35d4f1aeff5196656d31a2d5c55ece2a4abc871e136add5ef643521a2abc2bd3655a168faae26d5b2bac39a30b2aca996b1ca7859ced0babaf631ca3b1c240e6539ac9a8ee7619cf64ec42ab69dad64312fab23e5392dadded631934d52d4f64698ad26e9cd3626c7b498ae92e54ded864b50d4d5570f))))
(br 81
(k 7 15 0x29ebf8d73f89b35d5e8f89095e9b2ee7e1214dcfcaf31c4dd5e132323e57b0c1a2509ba8335c6396a2ee7e9b919565991f53c4f2bd872705ecd41cd273d97661c763f330c755e4693863c8d272f53649e7699956ff0849094cdfedd17a42a1ab92850621ab9284ee16a68cfc9fd3c2f0dd5eb2286ab2ff2bd3662d3317a5289f3f27e39a771f59c2c6b86b8ff1d49e7e21ab31dcb535d3f03)
(br 144 (br 129 (k 5 8 0x57d0f4d423ede49d374fafe87cc49aa124ee3a8690f57d374d07fb7afe4aebf77) (br 133 (k 6 10 0x2aca2a653b132a7a6668b1484a6a9d2aa424d19a8bb31e3abd09b2ed23b7aa6a2ad4848bb5289f2d4d11a2c72ed366bb74579730d) (br 85 (k 3 3 0x4cd2b2770f) (br 89 (k 5 9 0x6498a86c3d3749d2b10d3161e43e4e638a79fc8d33) (br 77 (k 5 11 0x7731c21b3f27caf919869590d31e1e2d4bd9aa3ebb) (k 6 15 0x31cf70f4dd3349d1f4ac1ba815361e8fa4e869533b1532126195f0d31e4654d0d51676205456b93b30caf35e6e476569992b35d534ee4e4ee3ebb17693)))))) (br 53 (k 6 10 0x12342d1f1fe84a173305da64ab8ec9c27735265096ea9a2ce1b0f10d4fe4e26aa0c3cabc765630dfe21e93aec87a7eb391cf485a6767) (k 7 15 0x47dbaa2a7e81cd50926a81b150d4c49aa7e62c8c86a8aa0c9c8598630cbb9997f8184faec81aad7193c7461a662829ac3d1d9584cc5ac3d564da1b2b7f84fe3bbb4250f2828ec9ca697b1913f8ea1a49d7a33818bb0738792e63acc5dcfd2d9188f0a6aad1f0329cd709fc74bd81a56b316a86b0d2314e6baec9f3d0a6c760686a127fa462bea6a7e5ea1b0348e7b67)))))))
(br 176
(br 166
(br 129 (k 5 9 0x759fa8a9aa570d2b45e95b15242485866b9c2c5) (br 133 (k 5 10 0x2ecc723e6e97e599a33f2827f941a29af2d20aac9b70f0d73752b908a396ccc265ba4b57b09) (k 7 15 0x2c653d4951e42384b99faa22a30d4de1236cbf0d7a7c865b2327e4fe469ba5b3b242a3a2a63a6e1b69097ec5192bd17e6da43158fccc96891cfd338fcac2ccab48c6ea1a8a9732b9090d4567a2765ca6ac54f50d455b62cca7b0c5c966adb6e0b0f0a75ccd74de7e5798e2429eaf45ea6d0d414c52b576ad9212b53d17a6ea8e662b65643d1f4dc6e98b3361887cad5b17f3328d56ff)))
(br 130
(k 6 13 0x27d7b31e4e9fa1e90a330b1635ce172b0c7939fec313b56e1e8aa6edb25aa29ba11eb1af2b3cae2a9ba323172b4364f13)
(br 154
(k 7 14 0x10d2b4db0bf99a5685ace40d534cc6ec2e424550d6d9d53d0d721681b14b390a1a0c590c8d0b4ad0db388695b234deb2435b69ecec22c9b56c90aee46958d7244b949e067f92185891c852b43503455b6bd266959b6879ff5f13d8aa3286a1ee1)
(br 112
(k 5 12 0x1410b34acc789cb47915abf315592930d5148992751cff8aa1b3d)
(br 160 (br 158 (k 4 8 0x99c4d3b51d3740c81c9c96ab70f) (k 6 15 0x7527444d275ea94b51234dd2724f5330d03bd9132feb65d92d30d376dc5485b1493d5444d0996a326562a0afaec4e4e5fab2dd20745)) (br 100 (k 5 13 0x55549465595946e96b4505aa12b2ced2b53d454fe42a4c34426aa5a98aa2cb495a8f3d) (br 172 (k 5 9 0xb2ced2b53d3f5249993340d2b9f9ff152773d24e8aa5745) (br 184 (k 6 13 0x14512354d134265a8ac84aaa32848b298a5aced75555374fe5a26e95a8e9fc852d3fe2a242aaced4f8692342d4743692bd) (br 94 (br 196 (k 3 6 0x1132ed2b40cff21b0b) (k 7 15 0x22695a4e7f8bcb0e84d96172d554594b555676a3a930d25a4fd2db2abea99ff151ff3d0b296b3b96a32a4aba8aa7bd11753165aaaa1a51e2a9e9a4af891a1737b2a8e9eee49e93f4f52b86a2aa4e5427f6596a93a1)) (k 4 9 0x7fcb45d90b14ad37490c553d))))))))))
(br 181
(br 166
(br 129
(k 6 12 0x9fb1eafd9c8f56c54e7a4355351535464a54547351b5c9f95391afc244c38698ea28ab516425153530d7f2b)
(br 135
(k 5 10 0x186a99264d4a9cae46859572125661a6685c1426e76b1aa699afeb9861c355395ab6db)
(br 133 (k 6 11 0x1352de8eac67f9af2d29e9bd14a7afeb39665fa3e2e59f2bd7754d633fe5b3f0bf5ea6a2cc9b485592fdba56c2415e7fc766e2e4af3fe565f9af33) (br 127 (br 85 (k 4 7 0x90ccc9fae64f4bf4851f99caca3) (br 97 (k 4 5 0x434c72671f4dc5da672b) (k 6 15 0x5cc4252d5f9366b9215d890c65519f95e63c8c47e47632c69f98f5356c5dccc58d7b9092147e672b))) (br 149 (k 4 5 0x4fd2d2fc31d5399a7f1f) (br 109 (k 4 9 0x47839dbd565ca6ea998f332a73f) (br 145 (k 6 10 0x31c84a424ce7a31c9d9696f31d378e863c261a35cc74362aa32668698e57b0c8698e18f155467a31e42bb) (k 5 15 0x26abf4152155a7e5bd1e5ca6e638c72b5773308b0dcb320a4eb1e66c30ab31cbb99d6c90a6353))))))))
(br 129 (k 6 14 0xa2cacd724e5bd2763d3fad927b9a573d59c51656b3c8422a91cfd8f5bdaeb394ea32469d8962e656bf36c43569456be5f895aa693c361f13) (br 109 (k 5 7 0x12d53d09484b3115578c799c4c95ae6ad9354369f0f) (br 133 (k 6 9 0x17247cac95a6cb326629545579fea7c4c53caf8993659a8c86a8a5690d4cb075915eb7a9e8796753e7f05) (br 137 (k 7 11 0x10d2a4505372e55e99b44c71373fc869ff0f45947a99234ad53939094552763ca0a474f3fd8e9b0b929c9e116c7578fe3747f2e4d74cdfe2428b5ed535fa8c4862a93927689751c499548992949d63b0c2b6a34cd7e1733322ebeb3) (br 135 (k 2 3 0xc348505) (k 7 15 0xaf98e5fdcd669bab69dcccbb54d4f0c7a788aa13379fade4372235cb3cf94f4fd33456b20af6ba8d4f29e4fa9cc314663916b3b38b7a7f372e28cd3ca98af65d46b99869b13bb7a7eb39086b0b935a8d5b24c2d5467b1c239a2c519169fa6c4e98a5ab0d7f2315ba795f53d762675f31d8f5989ba1a5caa7212fe472b1066bac613b3754149d2d5f8a96ba8e4699933344a931d86ff)))))))
(br 186
(br 166 (br 129 (k 6 11 0x849c26bc546b97b3551463a8b1d14e68a130d12b8e9c24767a52a6a1931d3857a9d1c26d97ead135619216b9c2c5) (br 133 (k 6 11 0x8ea6a82d748fa63413449893f515474d531a78a99ff3f4d52d68c849bae620b8b4c4ff958a2cfd664745f2e57e2faa9c84bf6bccca79326dab282c3c1b65fcb5355e890ab23ca94996e95b09) (k 8 15 0x63c7d09475211469ea0a2f63a90aec5f9ae988614c6b6b32c69f979484bb998514ab2ecb382a43332fd931725dcfe3f2b1054f65659886cad870f26a8698a8a9155ed6958d514fd339ea5ab3861cac9b09b284c57fafab7a1a63aee425f8dd4f52d17b1d4344d8a65997e3fab663c54599367f9ae5ca949d51c8c2e31d4c50920a8ed14c39985ea628eccd15ad88aa6a8e8ea64ca952dc48aa1a2bd5a6294c7f23a8aa1b5b466464fc61a7f1f95899a82b929eacb0c96a6a2f61b314261edb))) (br 133 (k 6 12 0x44c815954128a848c55953529642518ad314a56d9d4a2a1aac94b83109898a5476426d9469913340e3a8494f4fd2b909464b53342626bd11399a1f05) (k 8 15 0xa9cb5314848698ea99219aa8ea08c7426632320a6d8bb36d7b226b1a9f155450991cdc5d977566f66dcfc2fca76d9761778ea82afa8edb56e27332eeac899cdd51af933a3aa64c5494d5512a72d2fc5ccfe472b14f36e46ad854d05a4cb53d51d19485318992354e570f2569991551d3f4350f4652b9a94744ea61b65dccd4528ea2cac86a8b3f8e89fa8cbdc844c51d4fd36bdafcada6edb4ae464551d43d1323adb2ec89dee83030a353d36d593751626c5ab648e6622ad72b435ca14649b9094656c8d76ff)))
(br 191
(br 166
(k 8 14 0x2b62770f56e3edb1194c61e96b0d37061c34909c35387caca9946b190f95986ff24236e128793f28caf43d8b12d5e9ba62df53a2af0948490a7b0f2bc9da565da6b3f86886a5aa32bc61c3d722ae4db16a327abb2bc5dc3dfe17b519770929e84cfe6f2320a5f88fb1caf2ed4f908a7c867e0ffa79332136d414161e242ac9b6a55949097e6dd552d0bf5ecd6130b22a27f159a8accd58a86a168793727a9d276619c30d91a62169b7a1aa2cec86a8b3f4c498c8cc78e915434d11a33d2629b93761afe5630ed1a133b43d5d48c4dcae4303)
(br 86
(k 5 12 0xbd3453686a0643d6640c6b49c4cbb16649879819773d13587a1644e06db0b9819b6bf)
(br 76
(br 109 (k 4 9 0x98c4d4141487cad3740d0b21b23) (k 7 15 0xa0a3aa390f2fca3a8cc39d93bbd93b4dab693c4c89966618b34584ee6f155f56f4b5534d90dadc8c4ee2687a0a9192343d872b24e958a34b646bb06b97e8b30c2b9d88eced4749d23ad90d4dcc7958bd31463c75234d9235dc0c26d464262690a0b0b))
(br 66
(br 206 (k 5 11 0x17b6ad5b17b28d36c5ab7032ecadc4c899665dcac90ab289a0b0b28a8ea12db) (br 196 (k 6 11 0x17685a57211acaa9419ea1a8e8b3128b324cd71309322e06bf1274de062b31d919fe89a16a32270522685a1e95a46db) (br 236 (k 6 11 0x11d414ccb0e9faa2b511d3860687a9c82a6ad124e9fa1f4127a89a166dc24a087fc84db44e3a36caec85676366a5067a5c535869c24560bb1) (br 216 (br 130 (k 1 1 0x113) (k 6 15 0x27a98af42ef3b408c6484db3a8ff4dcd2afc7595684c91138ea2a2ab3b4ad3786aba3cdc44ee06939fe4dd5d90a56b394f425b69ecd487a4f4117ee1)) (k 6 9 0x87a753f26a8e9c28b1465da16435874fe06b527acaab29aa0ad10a5474e18185fc0e5687a9c93a7e87d04c5a7659a26859b709)))))
(br 56 (br 206 (k 5 9 0x40d0b2ec1d55f8e97a82b446ea0ac31b695a1e82a9cc5a266da1709) (br 226 (k 6 10 0x136a31470b30f031ae9ba56bb2e23fe6aa2ab24dcff5155f8ea0ad124687a8a81b0c9b9154b64695a1ea711342d6a4e9bb09) (k 8 15 0x1a113a5a98a31a0440e4251acec19b67518a6908ead4a13744ba767636cea8d2263fda2596f2b88a32ed6a53af42f6265fb249e97ee11b6539870517e9e84ea6e86ced7157e3a476b22b290a7a6dcec40d6a6298c909b7719a893a06d153ca75e8bf709134acdb30ca782e24527422bf1d6557d408d248479b8890a0469243719a91360d924f5c242e0a123652763fd7aafc757117ec1a929eb246894e61a9e84cd49eb8485c1713d9))) (br 196 (br 26 (k 6 13 0x5da07211ba35c4c50972375ae5994ea324645ab695a7e81afc8ea82db22a9fc141ff151957a8e91a4e8d129ca13756a2f4dd4754a375414558a27ab6ab33b18ca09b6bd9a92d4fe0a5d) (k 8 15 0x5e85e96a54b74c520c4c1058a3148d8aa6b211ba2ccea374bd9a91329d6a40e2aa31278989d3164695a7e81afc8ea2aa0b6c43dbaada2a9fc145aaca294551d4b55e93d27b656ea1a484e118e7faf50d17eb516a5497add14a28a362a43d414558a27a61eb33b0ea63256859b6bd9a90b36d13829742f62a3298a5a93a2e46eb5cb329d46474692165daf4d61c262c8d134ac59a47035f935505b6375154fe0a1169da4eadc4c9dab72309ea1b3b56d162595b44cf7031664353581cac51a0b0b24695b6c435ae53aecba0d08d8a8a13288aaf4ea234892a4a16e8754e8db2fd8a206bf5a8dd56d154fe0a25a1693d36e6aac992a09154b50d504c928cec8ea829a9d429ca15a8c54e98c59a16519766daf48aa1a62b845dc14ba21)) (k 5 8 0x45c4d5b48caf9c25ea0b2b2ec8ea0adb13f28e0b0b)))))))
(br 196
(br 166
(br 129 (k 6 14 0xd730cad3861a528bf62c8c8aa173343c4de2a9a98b192664e9564f61a63c744dd7f2b084ceece4365721) (br 133 (k 6 12 0x2671d4250d0dd4b63a18a6ed3d1f9ac84294c54d5651855390d9c5f6435924299a5a1a309565216ea1aa30a39091d4d50f48666314b935e5b0527e84a66bf) (k 8 15 0xbb2ce7eb1ced5b13a3aaca9a8d14dd5952868a8dba5689fa133715a629c30d31e2a2fe5a5f48aa7b0d31e43230d131d218ea6a96a2a13b59977050d759986bf4842cd73b891d4eca6424b955ab631cf6db8fccca797e316a9ccd638fcac8ca561ae54b0cb32ad2309d619565295e63cae424ecab2ed5b0c386cae0a29452aac9d4349129e4b4c2acae495a3ea7b0caf425b70f25a90a2a24251d3c91b5d3747d632429ed4d76ad84154e6b98a56aecbf9990d4153d2b6562ec5fd6c90aceaca7a5fcad8647d6356c344b982a7a5fcad56ff)))
(br 130 (k 5 10 0x63b0c4d899cfcdd9bab66bc2c86c3cff14aada6e6e9375f4c78a92b4364e49e1f13) (br 109 (k 7 12 0x1412433555495a6a90cf45052389a6eb798e5798684c548492b4dd0342d7a4266b0d2769fa669ba5626d7344e064dd2b44cc60ea1fc8c86c4c95a266314a86a0721b889ba1b134ad7a242bd22690dc6171d) (br 137 (br 133 (k 4 8 0x31d33505fe57cb490c744ed4990a5b0d) (br 173 (k 3 4 0x1031fe9dccd27) (k 6 15 0x1273069194f374f44554661a06598b340f06359233f90f28d4ea3a673b29e9e85c9fea354cc31729bace77ab2064ee5aa3a3a3fe663da4f8b2769b97263aa617f0d31d53a390f2fe472b))) (k 8 15 0xb343c4ee1f2b1694fe3a93a12879654d6321af094fe2b0321e1aebb1873b176bd8669b919662ecb39988acdd7359e065cd4f85891a5b3715e81c344ee1ec7a4f5395c84689420bba7b2eb9c8d0b56d034d853daf65d379dab64dc8c9f9fe86a4ebb27e8a93f036b837a8f6f1154b6df234cc4fc9c376ceadc2d8f2173f5989fb2eb9c8d8f4cd4f53a8c06b519669fcec8b14693af69b56e460f72399927958b3a7f3b62d7b12c8ad6c9d91dc591dada2c5ccae0630dfebf)))))
(br 201
(br 166
(br 130 (k 5 11 0x31db6c5977334ed6312659a4299c2c9f97e8fcacada9e63a5686c3c2ee56ff) (k 8 15 0x52c75234d44ae3b034250f257150d1575339593f4cd036b89f9773b4ac68c2e3e4cd234ac232ff95aae9f2103fe42b7aa663a6ebb91a3e8591548607672665596615e96a6ca735d7347c5dd9c4dc864647d5b859671fc9f81a8c42e66b1aae3f85c9098689b6e89b4ec8cab2cc999ba86c2d464c486adea2a8268a671d26eb3c244eb5cc381afc99886a6a8cd3d2b2fe460bd398b64b50916ede28a733394663ccc63a1abb1096393b3f8f826cab4669e59953ada572d276ada569ac348fc561e59e06db))
(br 86
(k 5 10 0x2ec4acc749d0f4d95f43e0643d671313389a168190d4d61edb049a44b9819b6bf)
(br 76 (br 147 (k 4 8 0x474a381a6d334ed2b137aca0a899470b) (br 169 (k 3 4 0x16725a85cdd2b) (k 7 15 0x2eec69ba84c344ae0685d1459b1cff22a5aa1225659c8513295058e90531cff5e9132fdba969845661aa2ade7f85aa132d2f4509671d256dd30eac20e064157661896a5685c349d515056da348e8b9ade1795ea7a6cbb36c9d31e4622d3b26d4f89891a269b1aebb7fa16a3))) (br 66 (br 206 (k 5 9 0x4851354d332f689b572324687aec90a270b226db17e9fa1f2b) (k 8 15 0x15d14f4ad37908b5455038992b6dc74a0a3add1098eae270c346da43352265d9b7051fe3fd45c3999218aa36d2331d0b43cff9f8ff4588b21ea74e90348d0b36d13848bf3fc8b26ea998e7fcfc86a3b5110f538fa9d226859b7091a87fa2c451f481976b50e186a8a9aa0aa72428aa8a9ab446ec24e222d534cc931164993703226829270b21e84b6d1fc52069595bc1ace4351d8991d4d64229541475b61470b44cdb828db48505314c3a13156346d8db485034591340d6a84c74b2a3a82b74aea629ac3763d9)) (br 56 (br 226 (k 6 9 0x1032ec96a6aa2b449aa0aa71ba82b0c8aa5a708e18e8ff82cccc5a26999b685c245c592242bdb2a6a8e8bf708db30e0bb1) (k 7 15 0x40cbb0db8297a3fe6ad117a9aa0aa71ba82b0c8ea6aac91d708ff82ccc319c3091a1206cab8881a1695c84790c65ea8c86c4cdb8e921217679a8869fe63c4d3559c7fafd922fdc244cdb30ce182ec4474ea3199226f1d4d57aaf965c19c228b0b30cdb82840d957110b4ae42436266dc744c54989acec1b24b3a433517ec1b841c92bb890270c1763d9)) (k 5 8 0x4850536d132b689b44359b6bf46443e0a5e9c32b))))))
(br 206
(br 166
(k 8 14 0x47d1d4844163e90aec5f9ae98ab6b30bb4fe424f4bf30d219988ead22ce0b33484bf4fe3f2b09ea42ff43656adaa70f0a54d612c8a2a999334fd0fac96343d514fc8aa3b339e8bddcc8b2ed674ae422af094b5154cc3f9173f4ad7f231365797ead857c75319b898a3abb8be1cca32ed8663ccc5de66a9cfe3e959314261edb21e84a1a4cd3f4ad1f90aceac887cce0a0d1b1c7d5b5193f4cd7f0b10927cbf4fe4699a1e98a3218b0d31d458e90d31d3751461a62bf959674ae4303)
(br 86
(k 5 12 0x24e9b56e822be3a43cb367e467fa171315b4acff476269992b26e065dcf457e2687b6c819b6bf)
(br 56
(k 7 15 0x5c57d59cbf4f4a4a62b290a57e8a9ed6417e4dad47d314acb75324dc90a9268bfd0db88628fa995c43ac348531913afc744aca22aa98ace9bc84db3a93d36ebf3512b2ed0342d6a4753d9989fc34899af533fda223a6ead4c559515bcaf45ea1a2f53a62b8499896a1f134ce56619b705)
(br 46 (k 6 14 0x21eb31ec975ed16adc4c89ab72323a51d234d6b6bdc0c4764689a1edb1ae89c2c435ae6e98a53aec4b913414dbaf93e40d7e9fa1f2b) (br 36 (k 6 13 0x13650ad47d2745ab74bd17a3e8ea4cd2b6ec549591348536688ff5f9b6c522a6ec149097e9ba26a99414d5661663fd46aca6d1356e462275b999234cd76485138591d425b64753121f133865685) (br 26 (k 6 11 0x56cadccd0328a9b98ea993f91a0b2b20a44d470b22a82b6c48dae53aec22d5b89a463168b5ee0640c9d4fc8b23ab39592b414a344e162253d4aca75d8a52831d425b685) (br 16 (k 7 14 0xf31d0b52d0bf8aaf45ec150d1d441512478be5f942b525a5e8799384dc755d2f4c2c52464ba3453a7449d0f5998699a5685b748ea8e3daf689913adaa65553726e486f69b44d5b91891d6e66243231ae5398b335d92144e1642545475b621f134c51d21ea53865685) (br 76 (k 6 15 0x17e9b1836ac9329d3713226619ad8b22661d6c44d36c5923adc0c48eb7332be4deb2a9a1e91a0b2b0ada6e4648d5395aecac92343e8282b6c4ce0a899b6345470b) (br 130 (k 3 4 0x4acff26687c4cdb) (br 112 (k 3 5 0x8aa3b1328cbf) (k 7 15 0x899132cc6ba98bda6d1356e4656e669592128d762572144e1644d096daf445436e827fcf50d5ee0c6486da3ca94ad7a21abd327066317ec8ace90a6695a16266bf3fd0f8991d6d9d4bda5699a265d9b75f)))))))))))
(br 166
(br 129
(k 7 13 0xc5514a527f1d4546393735e2a2761a4ace14c5095ecf48a92363d2b57d3f9ed9c42e464c48930e568a92b48d311571d629234c52b21b1d5e89ab150d2dea2c742d4e84ea455abf13f4c6cead8c34c66edb0c72ae3a9a93f4dc75515352baa2cc61a4fe2aa317e31e662325fced2363d5fb390d5165721)
(br 133 (br 95 (k 4 5 0x212425733f29e26eff35d1733) (br 130 (k 5 8 0x1ae24d7328e9eaec852d10f95ae64ad6f525664b66f33) (k 7 15 0x474a5514d1525354250f4344b55329f453750d958a2a1b4f29e499ad364aee64ad3f598a79773321a5cabc84a5a4cc3dae53d3f2cd093463f2113f1ba849aebb90d9c5e8b96291f68d734dd332ce3a86b6c26cb35290a4693aa28b39a8398d6ad9dc832cc9b6ea1aa3))) (br 127 (br 85 (k 5 11 0x146bd434c72a55b11f82b065ea1e96ace2e70d909219e97f2b) (k 7 15 0x1634fc8b3169b1365fa6f7b1466ba6e8fae659d7b5cc9e9469b17ad74dd1f91890a3e51af4c7b189d9aeb3a3f2126f3da9aed5b2f613d5ea0aa735cc52b577330a14ce4282a7b2b1164d8a5414c55d863ccd45ad8bb11f8298ac197e9ea433343e56c3)) (br 135 (k 7 13 0x4351515b53e4699a628c90d95cf46b8b35f49d2e50d2a586558b32ed4f918a8cec455870d2e4c795c849d9565dab61870d95c14a9ac69993354d238f85be9f2358d7b23f534d9ab2331fb991f43553ad9534cd31464b795686aa68cc7d5b5985cd4ca78bb61c3656db) (br 149 (k 5 10 0x58d514b4a8cfcbf0b1a9e53db65fd155320a5d97f8b998ab31cb93850d5467f1f) (k 8 15 0x26b530bb2cec61fca9ac6bb9fcec47d462cd1f6d97e2ae57c353731e2a47cbfa88bdd65832fcdb1766da32a998f159f8c72e49d23edb2fe5a5ec9d5f42f5464b95eb915ea7a7f0d31e43230dba78d756d3a36cd756e6e4752d4d4ad315726385997e90a0b3b28c8297e51d6c13a735fa4282aac9db07231734dd8354ce62a6af9cc6e4b48ec26de2628ea122fc899d9ccce9f8a117a4eacca75188ed3d8edb0a76d8ab82884aae423158e56aee3f33))))))
(br 86
(k 7 14 0x4ae4e8494a8aa1eb32ec95a6626e599745393e073d08aa1287a4ebd31ea79fec734536345261164dd7d0f81899d7d0f59c4c8a88aabd5f2bb4f4ce264b61644e064b5154ad3587b6c26a5ea44b98185cc0db6bf)
(br 76
(br 216
(br 130 (k 4 5 0xdd4fc95a17871b6859fcd7) (br 142 (k 5 9 0x127a793fb989dafb234ce6e95c848691540d46d58c23450346c4c95915899ff3d) (k 6 15 0x5acb549454dd0655556f31d7a4b50b5558a5a863adebd2d62a48d0f44d2b42dbb6512db29baa525aa8a437d2422f4ddb29ff3d0c796aaa167132fdba24ebd454dd9ed0462a1ae1)))
(br 236
(br 130 (k 4 6 0x1134cd2b2ec87a42db27f0b) (br 109 (k 5 9 0xc596a2a9eaf491df45ea62aea7a9693aa298b41) (k 7 15 0x8199759c5498aa2a4945262aacb5496488aa0765529474eefa3455352503a09c240c8d8ec4c2ee467fa164ed2b42d094cd0389d9c4c53749d1d89a069997695cf422c9b30e4648dfe4252789a669589b2468b4ae06bf2124c50986a8a8aa7a5289ea4f2b206bb26e9e94693cec9fc2e3b21)))
(br 71 (k 5 11 0x9ea565f93631ea62a51b1349c2967aa2a2a4ac9b8ea83033fcad9bb0b) (br 56 (k 6 11 0x4f41e4bfb8b24c3986bca13650c55aaca8a9ba9ea8b5927e4cd099b889ad61aa2945424b54ec74e1226619b705) (br 41 (k 6 11 0x12331d2b16756e4693dbc899ae99ade93a56af4fc3160693afc36d3d51d0586c3c6bae685a46b3ab661873454978997eff) (br 26 (k 6 11 0xc54f47d28489344418fa50905449039e9a2d70d62f91222cdb9eacc5da9c40ebe87a7e57cac40d233fd161fcd6959b6bf) (br 147 (k 4 9 0x44cb34ac5f2fc89a56af274a0cb509) (br 158 (k 3 4 0x13f44c98c3cff) (br 169 (k 3 5 0x96c35155152b) (k 6 15 0x1235cd134cd0330c7326f7d5bd45186ff274274c7919fe1668b5ed5b26caf89a16a311648cff42d469587c918bf7fa1e61))))))))))
(br 66 (br 236 (k 7 15 0x1155152143c9aa7a4f606a290d4f4d1908d193e641ff3b54e62aaa7aa093d99a8b8724695a16879ff3f20abca7a68a66a0d44414dd99a823e870c0d0f53a745ce065ce46859b650595386270922a528dda089ba572136ca8a068ac4e3a36d6723b219a87fc748ed04a0cd67a205714d61a2750d475c24acdb44c9fc560bb1) (br 226 (k 8 15 0x10b43c2b6ff99a8a67c7f5be063464f991314d53d8698e7fa8b8724695a16879ff3f1163e8e1414c53768240d2343d4e9d2669d94189a166dc248698ea29fe0f8ff51486344a72a8bf43c5fbfd1647482cf46896b0da893731cff9f86b9fe52a2c89a1e70a9c7d4e9134ed0b36e123522687a0a3753d4166640d0b2069b2ed6a24e7faf505688e1849c416a84a6e2649a6656c908f25fa2c9326e0644d0585915425b68f) (k 7 15 0x1315044dd2b5764240e264ddb71d1fe90a56b39b7350ff8ea6a2f4dda0cf4b8a6b0d23a9aace5fb8445627051418a885a57212071336e3a23a6dd067a1fe63af4a5454c59a91d5c535869132fdc24acbb36e0a3509ba572136d134c63a649c236c9bc866a44d2b828811a67a71063a6c9389a6643515243358192141616294b3455b68f))) (k 7 14 0x13d10d0e46945676434ff5e8ffafc7413faaa77215463a3ca937112b43642899b64c57a9ed9491a061772342d2bb38f21fe4e98f4f20737908c56d8819ecd45a97a082bd89b061febd5fb2489b065fa7ae12269da66959b6619c305)))))))))))))))
  · exact (br 86
(br 156
(br 112
(br 158 (k 2 3 0xa52d545) (k 7 15 0x55ae4bb2fc559353fd372ad7e5d895a6aa95ccb42e54a167132fc2ce2687a2f4b0b389a7e8797681a468bdd4a0d666abd15695a922265f90a388d250aae6a2ad53586ba4ea6ec512d9aaca428bf4dd8b4d0872fd8b45))
(br 94 (br 154 (br 172 (k 5 10 0x4562699a5649d76918ffd2a342ac9b89a465d966dd093e74dd69515b0927a9adf41) (k 7 15 0x2da45922a492d63ac2a995686c4c96a26b91134cf12dcb4234bfd2709121ca8a5ac719429e5a45aad0d898968ab135c93f2bb2d14a32df4dd14e68ee42ed4eaea66697f8378c296c4cd1939745052d5bca0df41ad6f2151f6111f5325a45aad0d8997d22695a1e85cb5235c8a78a553cb57d375ff75)) (k 7 14 0x29b750eb65294a7913a092342c89a9e93d054a232a5a68a0c4d2748d191b70f24687dd462516a09d6ca36d6122693b1cab4dc2db4189a77895356562cb491a8e7fb2a8cb12a68ae9324fe2e65b2893a970a2468ba954dba851624c2d654d42cf42cd6925ca3aeb595358a1b68d195695d4b4b15a542c34919fe8ba6226659d7c23d1a91b16b21b691a6686bfcaf2969a2325598b13113a9cee8315)) (br 82 (k 8 15 0x28d1347956b3119a6a9226d2708e4daef459ab1c21ca39aa92bb0288ea458de44cd58e5999e31c53b6d7231c93acc611441b47da0ae5a234499a4cb44d57659889a064b537351237f93589a8b196385d98e51535892669209b47d6d8989b9a8fec72cda3150515b6ac93b4b6266111e49d1363a44a287a44eeac4861174b6996b2a19a8691563495950cd4da2643291f4cd154d1326db2ac4a27154d44b51551626ac985a2175c4cd49953692c5) (br 154 (br 52 (k 5 13 0x1237fa8a89a4e5fbed3321b1724e4dacc152caa7655a9afb96ae4c51b6818ee5f92d5c98a8d) (br 46 (k 6 11 0x5b45551428a825a9a22abfc8d075155455650f27051184ea688510a28d5aa1ad08c7a0ab2b90bb2a5fe93972679a291) (k 7 15 0x44c6395607228c4d41b7ac36d21a552166e5a18991557577a0d14208a33b04118a67d1455898c59da6c44ca3b68aa19f87a28cf57c9c28b72a096a68bfc688ca8c823936b51f63096b2d464a22d74227ca917eb5a0ae4a2972d091324e911465d9a2ff16a62847c55b64fabca290a5aae6b22b24fbfd533748f09b2bd13ac87b0d1155f92f452d4cf3445aae75a8d))) (k 7 12 0xdb33cbb28ca298aaf28a428af62cc4999462350d1532d5d98e68bfcb9085869a20cb0d0af869fe5d936b54c8d10b3939224dc354d62898c34318ad642d4d1515ba8a8c5a68eb652ca5aa9aa29455358a44c54dec4dd7cc51b62b41)))))
(br 171
(br 166
(br 129 (k 6 14 0x1092775126a84935544914266217ec2a14c93163a4d52b8ac357d263450fb4797f53070c8d2b86cdc4f5338e9355b6623ec9b58d4f2635d5de12c70a34f63a849c29d) (k 8 15 0x12b8ea6aa4899cdd494ae5b0b070a175d3453f18eb294a5c9ff2d8ec8c59d75858bf95c6495c5d0d2668ba564793565e1a5d891cdc9aaf70d9d85794b2b4de8a18ebdadf238e8a34f5332bc47576bf26e9ea96ada6c8f1234ccaf2fd7a63a1a68bec5265a8ea8e9f8fb4de66db7fc5422abf01f9d55d9aa3270acca752c12a5e9fe639737551ab2a5a6e46192469433726aa08accd62b233749aaa2709bb334c52d465f65251d515354b51945e17092164f6b60bd385770d42c9d9591e4354e43553275670f))
(br 109 (k 6 14 0x14a62c748bcd45054f4ccd14aca78ea767da463fcc94d61a2c6af15e4313c674ccc789cb42628f4fe3a85a1a2d28f57e2703) (br 137 (k 6 11 0x4cd0f2cebda2e325268585e9a2634dabc1babd16ad157a8c17a8ec353357864abc99a8c9740c3e932bd4790d8793ab32161932d14aa2c25034d89b3592351cff564c94746b4190b1ad66c7) (br 158 (br 125 (k 3 4 0x11914f93a7f17) (k 6 15 0x21ea2a3a9fa5b2b22e95ccca31513763a84a7eb48c754d09516625f61a879358ca6651e4e95c0cff)) (br 172 (k 5 9 0x1bb2347486a8284a3aa2c9c6ea3a8bcfc8eccc9191e4e89ac35766ea170f) (br 165 (k 6 15 0x57c8c598a0c750d516169ba4e7fa567dcb4859f73310b49d235994e7dc250f0b961c9d42d099aa1a98a1e9ba5703) (br 179 (k 6 12 0x22e87aec6ea8a276972bca724cbb96a66fb18a86c0c325417d976792c6a794f2bd3f919fe2172d54541515197da2e99a06a3) (k 6 15 0x12b4656543545216b1a665dcb425aa8a2f652d61a6e90b8e90ba2a7e2d4a5516129986ec8cfb0a74c63a4d62e9bc0c8b9f73316f574a985a6e7fa66465f65dcb6eaa314128e5a6292d5461a5d68b91))))))))
(br 176
(br 166
(br 138 (k 6 12 0x2553534486a9eaca4687abc4dd3f43cc3a5b1f6d82f67eaea6b2d4f5334ddf64f4b58ce3daec5395e6397ea391bfcafada48d3740e3309) (br 134 (k 4 5 0x1593fce11c2a2a6b0312aa2a7b09) (br 158 (k 0 0 0x0) (br 110 (k 5 9 0x91c24ff24681a66a31414b5195161223dfebf28a91a5a95a1f4b21359) (br 150 (k 6 15 0x2fcdb0972259f7faee4d8ffb1a9e1b7355157270c7c2fd4b7f96736e9e9dc8c3fe5653e76859350eb5d7dc6448e16af8d2d9c68d2d4aa2c242bcbb31cff2e5b70f) (k 3 6 0x17aaccd50343d09))))))
(br 154 (k 6 12 0x11348c5e96a599193feb66eccc87cfc6ed147f9234350fb39194351f51867966bbab76315e59ccd0f0a57d9a2c789885a5d3f2cd232765da95b72d0bd899b69ea5703) (br 134 (k 6 11 0x13b40c5672aa598ab2c9c84b4a42aca5acf5511c28487f324e1246cad28915952a36d8a5acb433ee245eca49eb345) (br 98 (k 3 4 0xa593b6dcb559) (br 162 (k 3 3 0x4649d9c32d) (k 7 15 0x17511343e4e95a46bacf5651c35152464c64b52563fd23a49a2282a49a2a517a52dc4c90eae1ba92357d534ed8906da169759d333fd4a1fea54cd0452b252a504c93876a1b71354d3f2ed2b49c4a9a30f21719b28c93456b2d))))))
(br 181
(br 166
(br 129 (k 6 13 0x4798e5593a11e86957751576551515438bd324bb16695b1d0d3ec749ea6a99a6291c246283faf4c555afaa98c523e8a4ad351fcc563a944ae1a8e98ae1) (br 135 (k 5 10 0x3fd2a434b93feb2bb24c13246926bb4a9594ed0e9b23f4b11595aac8aa1ab9aa6b192647e66db) (br 138 (k 6 9 0x8fced53166425538fa6f3323f2b137a289aa8337848af9dbec8f9639da66ff29631cffbd85da970d31e6a3fe3323) (k 8 15 0x4c68a9ea765cc5c519565d834a8ab8cdcb8d0e164f6571d0bb28e3aff0c59bab72323a5298a70a6b1f176b39b64ccbb4fc67e634b58d4f296e18f83863e95a86ff1518fade31cafb3cc54f91a762a46152cb92fc2ed7e6da96c55945ca942a6f2a8ad2b89a3458e87da8c8b2deaf1fe9daee332d4348f88d386667f89acdd1f26abf24c21546a5a6c8693a4d58eb3919414cd3145d1910b1d514654752352a52d4aa2cb5358584294a96a6b234654b26252ce196c7df709))))
(br 135 (k 6 14 0xe11032ee62bd3241568495e63c4d0b2ed2b9889b2ee462ad039fcd449976dd0af3fece31ca949cab24e272d) (br 129 (k 6 13 0x26aa4c5d4513b8ba12dd4cc44d4b4fe6ac526b0b1ba4fd8b1911e4f96f4f68eb3931a78a2cf51352ebe14f6f1b78b275452ce7f1d13f8e91d9ac349ecac2f565514b54351d4fe7b27) (br 147 (k 6 12 0x10d475452ed331c2528b8c75413856a45eca4768b3d21a8e98b912ca5a98a4eca1215512d4c586a8a48d2b8ed6499d2c578dd8ba8e54e8313) (br 132 (k 5 8 0x91d2d335bc5e95eb32acb79355144faeb1c53caf91a662ccc72e616465f64b63ebb) (br 150 (k 6 15 0x23f332a2998a9b1b1c9aa3e576cedbcfc5dd31899b67d9a185a7e91a1a8f91fa8d2c6da966e83ec9e36d3d54b1c91d2c7f9f691abc85ccefa51ea36f16754616919518faecb19773b) (k 6 12 0x31ca32acbb0af52d778ea6a6ec2c859bb194ac52d5eb7abf133fc565415763aa4a3236d133866b1f)))))))
(br 186
(br 161
(br 129
(br 149 (k 4 5 0x1371d43d3d21a5ca8a95) (br 140 (k 4 7 0x4d4aea6a4d67e33c4ecfd459ec753729ac5) (br 139 (k 5 9 0x7f52aac8f274295099aa66c754c58d4b4fe6aa6a8b37135529c2c5) (k 6 15 0x13113f1376f5c96f4793a4cd3563b6a5dca8a66aed1cae93a99d9caed7efa1775ccff165c53554579a2c744f63a9aa6e98c24a3a669f94f4fe6b0b05acc53f4d63a9bc34a0aa70f))))
(br 135 (k 6 14 0x3fc4b90b7b4db1648cffad9235051fa58b349c4c59ccc8691f2b09acb626294b995aaca697a6285cac67fa565b0b31631efab7aa68695e5c9c2bb) (br 132 (k 7 14 0x26e274b29268a2f0b2ccab19c42d567f22e8f9fe2ccb9919f6a3166559f77b08fa8e2685967630ff5e96a64973331667da46c0b263ee663fd4f15af621a9544d3db78b1c2cfb44c89af62bae8fb2cc9ec72168fa1a1c30d31cb9919f6bb) (br 159 (k 6 10 0xdb26b0b23a62c652b23a2ecdb9ac7cfb3fc7f90b959331325a9a30b2972b8ea1a167b8c764612351a971d3863f2d) (br 162 (k 6 9 0xfb216af61d7b23e8ed2c68b1cbb1358f9354f62e1ba64cd4e18c89ab1cb52e4c91baa92566db463b33) (br 168 (k 3 5 0x11d534c54f537) (br 165 (k 6 13 0x5bcc715e63c4cbb3ec5763a62a929aa9b0b4ad1729a62a931f15d2d535346162a4b3344a0b1d5b4c54989a5618eff9191d58d4153579524e18f9714c61b2d) (k 8 15 0xff47cfb2ccdb2267da16958ff1464ba6abbc2cfb376deaf2178722695a3f7b0a3344fb5493147468a8d2e42cfb09fab0b6198eab392297282529f668a8ede3fcd13ed4f29e689f697bd8899ff5d53d4134486a32fbb1b1c53e468f8bebb070af4b9315562168c9f6db45cd12d4c9518fb53897598ab5ec53e268fa2edb4acb78f6af9fe4fc2c5be268cbecb3638adc4cfb4ad1926a4bc2d175791f3ed172bd7733))))))))
(br 81
(k 7 15 0x15d5a58eb1a972347d1742c2c70b465358f8758e935525530bb85a6a1f53525552c7276472d5148e91f91cfc85a7a42cff8e852cd63e8bccc4e933295458ea328bc0c4b58e5f88f434ff649352a57a4654a4d5195787fa06a95b63b15)
(br 71
(k 6 10 0x63cad4b4751f45454db659a170f08551535476170916647cb3548ff2bd8a4995623a9acad4f859f73314a8a919848bf8e9c303)
(br 191 (k 6 15 0x262a7c8d194743fc9d2acb931d5395a3e539670f5147fa3b1523e8cac62ce162f54954c9f45cb34353791c244650d47523849454754a255c303) (br 61 (k 8 15 0x10b22b2b2969fa2a87c8c1d50f3488eb1d0b2992aad8ae47517a28c94e9733318ea292b5593b032168ca3e4752b8a91747e122ad0b36e1e077384b95dc7c70aaca293ab342c8abee66212c751495aac9d81e9cb1b0691afa29f232f8ff8a94b3ee12434ff8796f1fe70a54639f6b79a496a7a8eae49d10ea5aacb7a9745998c734f2b5144d90eab27607cf23e91a2e3863a3245dae49d2ae5a869173ed23436124b4dd4361e2465dbfd6f2ad0d8a8425ba8a9c28693a9536e0793) (br 51 (br 221 (k 6 11 0x1234ac4250f6e8cf2ce5a3fe2a70a1a951337da4681afc4cd5395ae6599367d90f8fb6c8fa2a47e8a58e1247cb39993736cbf8194f47e1fa7) (br 231 (br 201 (k 5 13 0x1230cf4b54a4c8b95ea2a70a1a64a548592d4552a872162cdf691a06bf13f45e565f9f643e3edb) (k 6 15 0x53cfb18143c9740d15528bb2bcb3344cf4c85dcb5695057a70992951f640e6e8fa1c47666bdac65ee4695d6457a06bf25a8a91f87a06db)) (br 201 (k 6 15 0x5ca94c904d92257b1cab274ff6e91f43d2396855c24ff8aa1a9522a4b5154aa1c4cdf659906918fe57867a657681afc4351f7f92d9891f8e972db) (k 6 14 0x40d0943c4dd3340d0f6e9094651f43e5a425633fe2a86a5452932648a514a7f8de993252a792668793343c8ac0d2a872668a91591a5687d644752396a2a4661e81b6c8a93784a06bf)))) (k 6 11 0x2bc7f0af425ba2bd8a8a9158eb1c84a2b0d09b24cbf7d8a52f57643db6ff212314e199909639334b9313850987aac42ce143d19969098ea1ab9)))))))
(br 191
(br 161 (br 109 (k 4 5 0x26a8f57c29c678ecfc9f) (k 8 15 0x18e5ddbd7b1ff636444355e25c59aa58f132465dcf4aca3a9e891c352d89c9c91a9a9e90d6956a1f6434c789b6b2d6287fa571d44d0d9ad2c7d97645cff4764f452ce6d6969e9233ed1793cfc96a9a86a7a2e4bb5a92d4f51d528bb2cd590a725cab7f9f74b15e63c4d3d9a89dc4d1da2c2431c529feab2964324c9b276b39584eaa6b39195952e1613ab3136c71fe9daa6ab24e270f14a49a6a2f487acc23a5e9fd0f55966c71639ab3e261659ec7591685495193d28d13b385266a98c750f4ae9703)) (k 7 13 0x1c30b2a659cad4b2165d96651c7d1d0ff53ea64ec8c146c75289bced5e8e93b4b4934ddfe17657a9268bfc4d58957c36471509ac553147d197d85dced377fa2e0b3b3ab2a5cd49a92a52b8519918bb564a552c752148bb5aa5ab33536acac761709153559b636d762ed0b4984daeccf47ca79189b15663a94af425670f1c247523a5898c7535519314251d3867a295234c463c75b622b0912348c757f03))
(br 196
(br 161 (k 8 15 0x81b75495345d8ff5e94d4690964cb4a6a06a494996c344ad239eada49d03206ccae3098e8bd1b6652a399282a699295524a8b32b8a563fd6349e93a596a94146a5c9e3a6ea9a27f279ea328783ed3c136a58fe8c9f4ea4ad744aa9c465135e9c252bee5b6512b4fe668194b43d132565a84884c767a5251d23b59868bb6ead4b7a7a1feccd6c898db09212a52cd4d998919ff09a59593fc476cea5a7b099f94b4f455c4e1e297094ecb1a6684c4c8ba2686b6e062cc5a9665d27643546412767fa545dec62ae1e998fb4258f13216898c791a574b14d998bb53913435237db6e5b351fe56c4eacca54fe3a32adac769a3fd4b23a9db6c63c4e5a246adc4d4b878db44e06c5) (br 81 (k 7 13 0x86c253306da3f9548cc9969ba86a546d4b98e9856554996a949987dc64b1c7d4b969ba86a07352a29ba2e8ca5b65137266c72ad0d84884cdcab31d4a2130d578c94dd1f4cd2317a869b654aecc72fdfe23d0331cff2ae3b15) (br 71 (k 6 13 0x42d4b31c8b8c52963b3315e7d9ff1512d435197d93385c242e49b59d5b47db6859670f059e124ecde3286a1e8ba66958a3ced334ad0d8e9c303) (br 61 (k 7 15 0x52c753d0c52e5355f92a3fdb647e972d12d4f52a52a6b0925b0f23a45c99c258e11f5498ebb3ecdb7fc548a8fb84c3486afaa59b64e98f0308fae4ab31c9dbfe5a4b5354f61231cff87884b1cff8a9151f7098686dc34ab31e07cf1b62071d3fc9ac257d6396f62cff5f5562553a14a4acb51d5ca1b93) (k 7 12 0x12b48d0f40c87d6443eb68fd2c7fa16454cf7da4681afc4b4af7f9565ca1adb11d84a1e1673348d2b8a9152467f9567da170923b3340d7e1fe9b98e57a1b1523ab1a772d2767fc3d036d91526b0943e7a67)))))
(br 201
(br 161 (br 109 (k 6 10 0x176c5045344a98ea634523a5ea7f3511d48d1f9f92347e962cca5a5e6626a52b2486af44aa8ab9579772d16f27d3f8e9139aa1b03) (br 137 (k 7 13 0xafa9ebdade5756387a962bdb16955d998b7adabd84cd4192dd99a069398b450ff4ed1f8790f5be6aa8a8a5164e4d54f33d5f81c345156f9aa6213aa8aacb32be671d06b578ee6797b1a38f2b67dd9c77518fb1de1628d7b19f0f49c91abd36292bd14ad14355616aa0cd49ba82c9295672d) (k 8 15 0x10b3fd033ed231668b9a26ea1a3fe8a4754ab2896a1b0b15f2345d3340ecea329a49d173868a868b79ba9fa6735594b1ad2a89374ae7e81d35454342ce132db3a54969927fa461ff4521ab525a4b57aa5518b55152d4ae448ea8a84a662bf338b9fe42cff8fa1e9390f22e87aac9326cbb959177d8a321a63aee474b26a988bb15e47c2d2b3fe3a26b0b4ecff434fb27e63a97238491d246dd2569d9f74593891cd54d0b591c361f59))) (br 81 (k 6 12 0xdd51491a3f0d47486a6b0323b331f64cd358f8ff8ea472d07fd65671fe63c8d3752d2d9a95247d3718f2340e324d4a9346db15) (br 51 (k 6 9 0x11d23b091f695a471543c8f9338584caee4648d3524698d65f681afc47e3a4ad0b48e6a47d234748fa7eff8a95b47e5a25a8aa1b2b2cd1f87a06db) (br 71 (k 5 13 0x8aabd6f1fc97424c714b36d661b68b25e3e959267f9567da173312d435356da170f11d6d97f03) (br 31 (k 6 11 0x36c1ad764d9b64552d7dc8c4e9568318e5593ab30fb639564eccd0312336d0342e1a2ecbf15edb7f9531ff3343d031665dab24dc258e1764ba1afb42c59a130f55891cb50d43d7253) (k 8 15 0x1151f6274ab5992691d2c48d317da9659a1c8a8fb24cb348e96950b3959f62ecfb91d9c559fe2be122ae2a96afc2ce3a274b996a1e8aa1adb40c91a0643d1f48c99966919e47d9fe9193c2acb33c974599f691a1e9621f3548c86c2ce112396a1a8aa07676448ae0d2a2468ec250f0c99ab4ab6c56b221a8bbed0b1f6499072340d7e2a31d22e91973352bc6395f154345797255cb45ca1b0f40db6530c7918dd28a2758a55c7666212c73fcab8a8b925c8b274ab9693348c59b6e1e819031725590f47cd648d0f4b24687a3e54a1670891cb50d45503b3a5484a1e2467fcd56d8ad643ed764595e81afc578af8aa5a87a06db2985c84a1e2fdfe4fd0f2bd51267096386dcb51d4357236d3a3ed568192322a3fcab2e5233cd6491923b3a1c55a474b0c71fe167da46bf1762d9516395e87b6c63c0ca62b))))))
(br 161
(br 109
(k 7 13 0x468a0aa298a9ba56d54b1d0af3154aadaba59a9b3516318f6f52eca2f4c92e4c79a8c713646a5c8fd2d4a1fe52a628eb1d4b4ed8a47d772d2322be264b63e8b868a947fa268ba5c3fe675b2ce3a86d147da3e1457fa6b192ba998a3539a31d47d2396cfc9aa6285852cd50b4c58a51ca293a98a9b4f11eaddbc9f28a4d5724ecfe3a53d5f8991d57e1b03)
(br 137
(br 129 (k 5 10 0x31cb356c4351da39929adbc6ead34f2a6a0a6b0f2d259d7ca2a1a9da321e47d957639aa4ecf) (k 8 15 0x33cb319eb392633d462f50d558975991f53cb633c86aacff4b26eaf9fe858a4cd6de56d3148d4fa5abcae93217b234d4a57d935295a2c717a25d661f6974c5695394b37459cd55e28efb42cb3149bba8e8fa9eab63ccc4da3e53d46bd966b789adbd5e52535998a7cd5452958f092469892d50535638c71fcb96789a98cff23c9d2e4c75789ac346294a35a6aa5b1c9d5992d43535558b326b0d49c3cb29651d485314b554c67a9f17868a096b5d6e8c9385412835396a8b27))
(br 158 (k 7 14 0x2acbd21e57aee2e9691d93cccff0ab878e12ae2e49e3a26b0f51d3f3fd1d4d9355dcaca28a290ab2c75414988c9c2b2a8b17277274ac2f4d1d2a8b1d529272cb1d4ae8e09d9fab71d425314350f27f174ae6b031475453b5064e95a6a99899af63217a7094b278bbec2e4ff5a94a4feca544a554cb94fcaf13ab38786496a70c365b23) (br 172 (k 6 12 0x26a5296a6ec8d1f26e296471d26a98a124d63e26a68c2c57a9ebb17a59c7d2b3fe3b331232cb312ca5ad461a8fa12a0ada18a59c8c50aa32b8e93ba2c9c5da564296a2f50d9aa9a3fdbb0f) (br 165 (br 154 (br 145 (k 3 6 0x1fea7a92bccb509) (br 150 (k 3 7 0x505878ec2cfb4ad79) (k 5 15 0x5c509a7c0d6718181cfd370cf53d3f81c5cbb3fcfb22e7d9ff3315da7cc50f0ab2ce1e43e072b))) (k 6 13 0x2d48190331d493c9034b546325233fd6a2f4d12d4ea42c744c63a96c34a094f3ed415e65a81a1f651274ce3a4769a4754d98a823fc5d95f0b21c8d49cfb96b148b86eafaa69ff716063b45)) (br 200 (k 6 9 0x2752d2328ea4c96a94c93fd2325a9face818ffa290d5a92d23a96af54aa32ca8690d49e8a31c9b4265a95) (k 8 15 0x2cd17344dd43442cfb649267fd142ee5aa29175163aa51233ee4e9fd94859f68b84fd776f91859aed0b87863c2d0f3ee664750d8184fd874365b0b3ec2e3355967f2345c85a2f332669ba6286a2f0351899bec59aec6494b031767d9fe8b8bb3ee6681a8cf36717196aca47d3f4ce9a47d2745ce1a294d8688cc2c85cfcff4c45bd760b331edf093fef626b093fce19fc8c8ccad17156424af5d9670f26aa2a2f3340ece95)))))))
(br 81 (k 7 14 0x4354b9ac8c8ea8a9ac2c91a7a8cbec6ea1a5454b98a2e31cab274a55163b0326aa0a62a2a7a8b88f9a3452963b332b6a78a4a954528b511ff358f90b47c9fa76fb8c9452963b2d06d9092457a5f99e8d14a4ed174cd03849330869bc8d5ec90eaa1109126f2b8cb66a4d552297352a4d1b68db27e4fe76fb0bb7f98f2340e3315) (br 71 (br 211 (k 6 12 0xc72bc58c93a598f0915331e564ae768f96685c3c31e3e87966498c5559f63ed4b85ccc1f69ba9cb35e98e6798a4eece31db621d7f03) (k 7 15 0x1b659c54931fc8aabc7da2ac71665798f0916318db64d9265992d376170f256a78bf31e3e47e1e21ec52a56643d26474accad4f859564d5095450b7dccc15122d4e6b21c9559c4a93643acd7a6798e345b626edb59ce16288ec257f03)) (br 61 (br 231 (k 7 12 0xab31c8597b52e47092163fe469dcb44ee1a7fc3c5da1e5790b4758e216c7a28c54e973331154ae1aa295663c0c918ff4ad452acc78a92b29d1f2ce1e4ad4f47d3b3ed4b24c5c93a7fc8e5a4ad2324c95accfb15f8fa56599f6db26257d2c7dcf6664ad3b274c72ae07a7) (k 8 15 0x3fd2321627f7b52e47092168f8ff91cb49192659c3c629a2648c54d50b638b31d8ae4fcd1216c7a28c94e90b3ed733310b4d61abe9b6a293a4258f0318a8a896cc481c747da6681a7b0963909434ae43d235cd337f8b3cd4a53fd56344c54e9655c8fb1bb231265998e55c548596655c3c419265bcb9274ff91cb429db649a4655a16598977dccc4e98e4d55703158872545cb6d3d18f1517699c246ec3c4e98e55c0d0a48c9b2468bbed2b43c45e56a79337dcf49589b8f966db1159190659afccfa7)) (k 6 10 0x2671f43c87cac4daf670c8c8aa12fb26658d317d9153864687a1c4ae2a4567ea8a063ee1287cf44dd7b42e3a4751f48e5a18ea52bd1d136ff8a92b47e1e81b6c91a2a22b2384a06bf)))))))))))))
(br 156
(br 71
(br 81
(br 138 (br 150 (k 4 11 0x14b4f9aa0a9dc4cdb51d373fd1f) (br 87 (k 4 9 0x20aa088d2966ab6c4d373fc9ac5ce1) (k 5 15 0x7da0d3336c2b6b594e55af4d733e268ba76618d17d9b763061cd4e15e94a6894375))) (br 110 (k 6 15 0x28467ad426c7f6196a63a62939f67f8c38fa26a524e999fe0de618fa45a4448944490fa459c4a0aa62644d6622c8cd457581af46193a57a342f4b333cc754e2622d86a4a1a9090d7f9f705) (k 7 14 0x57a34529c255ce12fd669d0de49da240c43c4ce149d6649eb62a670ace9a14e59a164319d2e20d495d59e45d27534ff9eaf42ccaf526268f89dc4d373fc9a9fea5a8ea6c7c1f4b55997268c2cdb5ecb46d8bd4bab6a68536428bae4d75289d4f48ca4285a4ebd2fc4f54a43b1d6649cc367c144142d19e755a93a106cf5a497468299b681ad2b356c81b3d7a55d4b4853747e9a2f6630d)))
(br 112 (k 4 5 0x11f43c5f9870516a3e91b15102206bac5) (br 130 (k 7 14 0xa72aca51dc9b22c36a9299a2a45b7436d4e85af4369ba9094a4d84ce572726d0b14d7ab316650ad41dc8b61b5c89a56858c335d13879139981c90eb335c96aae4ec51ba5dc6f3766613a2755eb33764ebf04de25511664bc2e26a2857a6d2b4cd0b1bafb939271fc9b28586c7) (br 160 (k 6 10 0xb34e8fa688a59691f43e9ac514a44d276296abd25a1567da8b133464e8fb742d4bd5493644d8b15) (br 166 (k 5 9 0x8ba1abd17a5491b150959768a8691aaaa5ac52067da1a87a5add) (br 178 (k 5 7 0x4b52b21e81a571517aaaa7b210599b6bd9e9598ac5c1b6bd2d65b0b) (br 133 (k 2 2 0x2d4a5) (k 7 15 0x5aaab0d5752d4f51520693d7c93d4cae93153e2b171866dbfc7d97e628bf21cc58b88b90eb5286ea4c4c556cca2cd5b33e8a5288ba56b522ebd9eaaa2fa5e8bab5554c5295ba23452a5689b149b54e2a2fcbd33d3156cadb1462994329b689d545f56667d14a52aa6294add0c5294bd37516de8c557ec657c56762d5453745ec55ff59))))))))
(br 66
(br 76
(br 112 (k 3 7 0x4ae9a63c14b5274c5) (br 130 (k 6 11 0x3fc8aa6cbd176a72ac5ea26d73749394a6b848c34812757ab304129576b508124c5e9ba9121c9d939274cd15899277f90b44daebf2267f8fb2764ec7) (k 8 15 0x558ab3fd7e17e6722d8e29aa962b746ea9a9d152226a929da2a506d174a91d445295ba46ad463a9a7faf41b44517ed1ac91724e6ba63233fd7a3769b3d1412d57a6e8bda694db6851682dd2956d4f54d5491a44d3162c54454455a93a629273149d2e818a95e16628aafcd133c4f8a1369b6bb0be39936b5468dd4c48fb5c63976ffa68ff36c1a28dc29ba5aaea8aaab595e92b48490a2a8fbfc458ce2ac4c90b5c5eaaa5ac9f130d)))
(br 78 (k 5 9 0x344f652967350892cd725597e1c4655ec14599130d068acd4a4697edd) (br 69 (k 5 12 0x1c250afca53444547b48d03539565f9a2bd2cc5eb1cdb) (br 42 (k 6 11 0x67c14dd294d11133854e29d36505ba103354f4dd4dd0d689b6bd26a829425e8bd40a1ab30b3a0b4a58ce18c8ca294b39e93d82a1ab9) (br 168 (k 5 10 0x47d3148d1936c4f54d3fcab5ea6e3fe0a6e9051057536e1a43) (br 186 (k 5 9 0xbd3847f97e8f8db3fe4c8697a6e9d470d9ca123291921455197f9ae989c33f) (br 195 (k 5 8 0x23e9195cdb1c2434bd374ae2f50d418ff998bd435b643) (k 7 15 0x22e434dd7d90d81a169195c829fe8ab6c529ba2a50d17681344899565daf4ae15685af4773449f2cd062fc6ea6f1f3fe66414d12168f9febd435b62f43b93e679a2599722ad7a830bb9d9662f61691e844117a86b6c7fccf7a3745c8bd329568317a86b6c5fccf5643))))))))
(br 61
(br 76
(k 8 15 0x12b524598a735cb326d865f887acc832fd8f0518e5d9522a5c24b56a8289b384fa46c54858ab898486c29d23489cb496b1d7d828ab4169a8a85054a16afa70a754d2368ac505faa4488d23ea2a6d116821fe639b4d1ac91f45d0fa68c531d4982b7426d6a3e821d86b51f44593ab1aa2dd16a509bac52282bd022fe8e859feb518a9d1f72a5145dc54b527e4e922c54688a8eaaaa34c53769a02d578ce2a916a8ad45a8fb7555493b148fa628b98a6ed36fa3fd0b0dd5f8fb42d8e2d5764ed87272566dc3ca3a7713186898628fab3216a1cfcdd93c5c5d98e598bb5156a62c84176c51b49d488d23ecb60b0d14a3296a6286f1677d8286296b415944fe2e90c14b2ab2a3a0b3d454ddb09212ab5918a49d7e6dd1c6dc5d0b2162ecdea39b7055361a2fd8ebd)
(br 94
(br 99 (k 3 3 0x11f26c22e46bf) (br 134 (k 4 9 0x49caca2e8281f21e6b1317f0b2ecdb24f03) (br 85 (k 2 2 0x27abf) (br 92 (br 130 (k 1 1 0x113) (br 158 (k 2 3 0x15953517) (k 6 15 0x44d1942c1bcaf2fc61c64271fcb7d6ec6e18bcd8ca52441956d556c652aa475d38b32bcc329f2e7094347ca525cb3becd48ca5b4d))) (k 6 12 0x4644d1dc8326c6513530d552aab2233354894aa6a7ad1082a9e322ccee9e9234fcca399032cd362d5154153d1164d1950b5f85d503354553d26b59689bb61)))))
(br 134 (k 6 15 0x22e53986639030502d27505514b940ad4685895a9d47d20b7d3742da50a8a48a04519a9051f712246fa8d028502af5d56a489a25c8ba4e9ba3485ac9c7fc860b590d1469ba34a0b4d) (br 110 (k 4 10 0xa68ffc48bbd0aca40e82aca945115e5da3505) (k 7 15 0x2e59d3856d044a95a27f9869d17e6893652a34345a12cce1526265263f2d11b454f43ed4f2fe169986196663a74b52353d4ce2e4cdfe1666b9869d4f48d93a5a22cb389c14899b635cb32ed4a27b632bd3f4b4ff2ad6b15)))))
(br 56
(br 76 (br 112 (k 4 8 0xbf2362a96ad47d27440a9aa4a8ac5) (br 130 (k 6 14 0x42c2747d539365e94245cbd6eb0c0fb0d20436a7a9d5eacc35d6685986b50368de9d15cab5991a49cd79fa9a8a9babf166256a922e50e1495c35ba5eb1c374b3898b337586375aec5) (br 166 (k 4 7 0x755144b52337586485aec513b5e98b15) (br 178 (k 4 7 0x68a1edd205214546b65a54d3731e7a4c62abd) (k 7 15 0x4eef640ebf1519443662b512345eeac50988324db5c408de8ba8e85acc2297add18667a842d45598ab69f96644c876eb1493a1621ca336d139dd561a2d4c51f57d2342cd2b86d6ccf1a2dda2913434dd11786ad5459e8bd2d4dd22e7fd7d6d12389b162b59))))) (br 112 (k 5 9 0x1668ba069aad4910b5918ea9a8bb40e2a4d85f90b57a047359af426d7a63a0a9d) (k 7 15 0x28a33caacaa061a46ad49d1124e92246b742d4659ea5a13b579ff198a84e9152cda9409544da2a599a4598d2919aaf40918995e8b9fe98c5448cd45a8cb3d5e848af48d6ed9419e8a87a46ad4911761a2ccab4e9ba3487f99e102b5599ba63cd45aaab3d26b155ed646e89d3451a54a5a3fd31594755e8bd8ad342cd3a6791a548cf30d6a133899b685a4eb322659b757b05)))
(br 51
(br 81 (br 110 (br 130 (k 2 3 0x1273ed13) (k 6 15 0x284819fe7da6296a4e8fa7a2accf5ed3b8993590ab2a51763458657a34ac915a0a9a9927699a3e919febd)) (k 8 15 0x1133451f342294ab1d4e14e9139688926d1b3511b454f45c96a22e89ae4d7528d74b8b92d4d72ecbf5991367c14679ae22e818ee45d3b6195667b5caf18e6b99eb30662a8fe9a93645b454a4cd494fcaf4b470cf48d5ac545f42d2356a328ba8a8fa2173f56ccf2ce0a4c51747cd1a68b90208f6b22a972810b43a94505055245425a9a26da366a235355353b0d2621225a93a59598ee20abf4193d434fa13ab31f5363291730d2d4f50d4157230c86a7b27455a2bd)) (br 130 (k 7 15 0xc520cb3224a11b67fafc89887b0cc52ed6630d123154249cff4543fc4d7e4b5136bddc5da165e8c338490a95156291256d3f2cdae15eb3225155fd846ba266d8a544cd7275665796a2257e2ccdb5e9bc7fa5a2573f2ce1a514ab4dd2d85a1e8987fcfc55acca593a6c0fab32854a5e91362b1c29586579ae1365498a4fcad3363913455335f97add) (br 112 (k 4 8 0xa90bf1965ab51f48d274c5) (br 160 (k 5 9 0x22abf05a98b5d555ba314b596a2b1325a4b46d8a97adb) (k 7 15 0x3ec54b54b53d276dd27a62a2a6e98e21a5998abb26d3b206bf2767fb6efabd14a2f426dae26d4742d664c50b51cff5f97d6b44550ad467d144bab69f966c58691f48cff28aaa96a5298b1318abf6e86d574d1127545432d6467fa2ebd1172fd475aaab0d9e85297a9b1ba5082dc35212d6da8d13f4ad1f868fa6e97a8bb162b592aa5e94a26cbd2a450a362a21b212fc8d5558a969bb4d)))))
(br 46
(br 81
(br 78 (k 5 12 0x6a32cd4b526a5a942b317aa525b4d4f5452245c8c34496705172639670d) (br 110 (k 6 11 0x2ed123e96641a943a8fa154b318c7d48952bd1194ce269fa1a909f693c14548fea8a4e96916991768d) (br 134 (k 4 8 0x2648299ea1344829524c8ca8aaf45e9f475) (k 7 15 0x549324fafc5352d4f5726b87730cab344cf31c832ce2aa50ca4589ab69c28291a23575a28aa3ea7a2e45caccd1968e15b5352353f13268cb62ab516a3288cc5465414fa4c8a5035a5d2389a3e53cd54d14a2acf5055c9355353d455a225a9ec8d1533d7e1cc89a7670a048fae566bd))))
(br 161
(k 5 11 0x689672d5296abd51430d664fd4e50c142960ac525add0bb8297b0d)
(br 41 (k 7 15 0x17ec55b47f234e142caea1b271ae989fe4f50d93a16315c33f0bf62ada469c2858fe938ab31cff4367f8718921ada859c37520a27ec524f0586d446897a6e91a5acb45150d858b5468d72cca2a958a2fc8d315c28b18a40a6ea29fe2361a55) (br 171 (br 31 (k 5 12 0x21aa72fcb3374c71661f21b511ba5acb47f98f3f1763a93e418bf27d4244a2c8296a9d) (k 7 15 0x20ca12cc6797e5e96abbac26ed8c37906398834595486d447fcfc6e96b2d21a82a7454a161bb4511a70c546d1bab5b18a2a1a63a2f0e2d4284e640a1a8b2a90da890d31cff9f9054348d374b5968b54e85c598c342cdb2ec41a2ec658caa436a23750d235052d65a3fe7e2d53a1fe63cfc3696b511ba5acb4419544893e6ba2c5aa742e03)) (br 181 (br 11 (br 21 (br 78 (k 0 0 0x0) (k 5 15 0x62af6b6abe46a1670a2c5da1e4331d2720b5117681a4f632073f24e7091a6e96b2d)) (k 4 9 0x29c7d27e4e9aec51552742c45a348a98ae1)) (k 8 15 0x4fc82a1b511672d1525a8fe551228b18a9d08920caa17ebb2449f20d1648d039f8a5234b53765a2474b0b53bbb0c5b291a858c542eb245682234b342e0a455c36120ab18fe2a8b3968b34ea7e17ebb2449f45dfc31446b746ea3fbd45a4e52d0349c41a4e55b190d31cff9f8b53765a1b5230b53a18b3f20a86d445acb46295246a2c418fa5518a9d1a8516965da1e8b154c720b5117e53cb481cfc91a76fe1ba86a0ab1b7a8b1548aabb3f2ca70a0b2d20b512469db08ac1fc9f218b5968aa4593a11a5acb4551064fa2c9ddd8bf29c9f36c39aecb322efe18abd2350b18a85d648ad044696685c148ab86c21064893e6b90f47f7a8b0ab6321a639ff3f1ba5acb436a4616a749f90da88b5968912ccd7458a11f4832a93a35105a894b31e5a48e7e48d3b7f0aa5767e4165a416a24ed845603)) (k 6 10 0x105166538ff6318a878fe85dd4639566dcfc5397e598bf5dcb4398fe551b659a745097e448ea4893e8b))))))
(br 41
(br 81 (k 8 15 0xcf117a6b1a2e67a9691a2bcd10733ea7a9687a23ace2aa51c223eb33465a4860a2acff194810744d94e8d9aad40b57d2356a32a8a8ba2a3e93f56ccf2ce0a30d512be9a07a812bc549228d0b95a9d4699ac349aa5a4d519605593862a9899e3289aa7b234144193e4da94898ee99906975c91f4d54d4f50d26b15688554d425414b52a45a9524b994d12e54e2a68695e5cced310bf99a0685b8566bd1124891f20713484448fa48d654a1362aa4449184652d450565a1a327d2a57a26a466ca8aaf4a9284a54693f44d03435154c9273fc5eaa686c4e0add) (br 87 (k 6 14 0x1215561aa6aca5a97a8d5045e94aa927a82a1a4f6468bd449ea2e90a8a8691382d0c45d0f27f056e91a5a85dbfc9345d4786c9c5296ae1) (br 69 (k 6 13 0x44c96a9a9ea2e86a0b51136548b546db4434db48c8131d454d93b5154a31cab89893294816bb142d4ff2954d9688d534bd8691382c2c5aa0a468aecb5452358ae1) (br 42 (k 6 10 0x1fe2ee5abd53459c154514a3e97b1515396835d7a81828faa6a8ac502f566b551515166c5ac8b32260a544bd3169b0d) (br 150 (k 6 15 0x18a449ae24ca55ad6653c153d176bf36c5da4e24e899c2c5167052f4b54090f2ed27be8db559fe9b8488823ec161a226c50fb44d8b05434bd3758e43) (k 6 10 0x136859fe8714f1329e7f977050fe5dafc4dd2127b27828e13fd6d8a9036e8b510ec5454939ae7fc14bd5361b3f0b694b41aa9173867aa698a2d555624755361a0dd29487274ce0b51))))))
(br 81
(br 110 (br 130 (k 5 9 0x15259a662ce6a86c4cbb0c789a1a93bfc549766b986fb) (k 7 15 0x28455ad463a467f9f698a5a9394916641cd63e1569db4463aa6260cab6cd6422247d246b2a5152266d16195e29aa927d768d063c8cff123a10b2548ca9091ab6cd54d1c8651f48d4651524448cd54d2882466b132ccbb40f124dcc718e39a44ab5b6820fa9123465126b2bd1a2818bd8f9595b62a5647586a9a99)) (br 94 (br 104 (br 138 (k 4 6 0x29e9d9571910d48b025a94b35) (br 158 (k 2 2 0x294b5) (br 134 (k 2 3 0x1352d465) (k 6 15 0x22691d9448d4aba96b7d009626a5a95755b559408baa05722955614a592e44914489acd3a232255d5594889746cd54d)))) (k 8 15 0x1ac599aa5b230b31533c4b6466522a9aa0a5a9521dc8aa5b192d5053e93a0a29aa5b232629fa5ccaa710330e2a9889922cc3678aca629ec8cca0fa81853154d4b54144b6464c52e655394a9b0a5244e124e82e756d22e45a0a8a9353d0e15fa329e8d5020b3055352d4f66e22cb51354092259414409173d4e92745cb58688f8d2814649dc148cc54beace45cf50d3eacc2be266da3e8581d243551344e90e650d6538d441a9453acc4fd2d3294a48a5e6a246aca9b552a2a59ea1a06696a76a54fc9eace0ab9)) (k 8 15 0x44cec8730c43986812ac599d4e1103449a25389d3fd3652a342cd498993e26b1348d41235a2343352663f2d13b454f490a4e2668bd358d528b92d67a1a4cf25ca5468a536cc331cb34e859c4cdb96c148ba262ed3b22c3ea5a6195ed718657b4431e5a2a49b384fab32354a4cd492358d0faaf4fc2bdc2accf426552599a32d5ac540b57d2356aa28ca8a8fa10b5acfd5b33c53ace0a15f4541457c54a93469a12e2ccaa5453f1ea04455426894520d5248a3433cb32e56a751a66a4148d1d459cd459d353b0d)))
(br 161
(k 7 13 0x2ce26a59b6aa9473fd559e96abd23ea38bdb28db5b68270b142bca93449d89a961a31347e5a5967add07fa3f596e9c345026acca13744e8aa9fb1485a4355166679bb45acc342ed4e4d9ae53c9f6289eabc9f43d6649ce13fcd79f9134ceb630c59af5bb05)
(br 171
(br 31 (k 7 14 0x18a5ac4c899b70f0bd4dada2f4bf5496a5654d6291a2a5c31518a5ad145aa5b3d186a5a7a5f927234c589b7418b2149d174ad4527689a1e7fa2e95c56b217a62c852b45e9b0d09b898e699906858c72fdb6234831cd335d8a93fcdb31d8705) (br 1 (br 11 (k 7 13 0x10d485154f422ec58694a33ca53768a256b52967a5b4c58ad643748d8a98a35e5a9e8dda2d948a8a1629bb4d089a16c52d65aa6aaa2a62aa2d045397e3ecc529cbf3489b544a942f0e30cbfada8a6bc1482a2ae1) (k 7 15 0x8326cb324293a5691a7449d1743a0a8988b5f9b6414db2fc3e24c831424d9068b1ccaa29d3b630fa235273850ba290513cdb138bf3f843accbf349236babc9ea1a82d448ba473f07fb28db2fd9556d4fa09c2a686d986c52fca735e0b2d)) (br 11 (k 7 15 0x435214f4a555457c545e96a629baa2a7b6518a4ed0f49d2b45cff86927a289b5b4a2ac69fb162a85d648a92d628bf6ed3430ad2a9565654b596a9aaa9594dcc557ca98aa8b411363ecc529cbf1e8fb314a72fcd2284b52ecc32feb649d0ba289f6bc1482a2ae1) (br 150 (k 5 8 0x454ada9f411af6521f4d0b38997ee14f436cc3629ae5397f05) (br 159 (k 3 5 0xb34ad3145d23) (br 168 (k 4 8 0xc5aca9a3aaab0d4f505) (k 7 15 0x3752316a5997e3445a93e4197670afca12569b2cc99b5d17ab10dada8a6b93a550b5234e18a94d868a535c978289b2cc9330dba49ce142f7a91abc5d95e678bb2848324d7e539b650505b08d742d1336cb3bb92748d361febf415bb63)))))))
(br 181 (br 11 (k 7 13 0x5d97e27a426da0aa90b335d7a3e8ea2ec8b5296a9b16a82a2e345fe37a8e91a3482c2c1772d58c869f8811d48d459375354529b0d1f4aa4eb14415456286d2a62ae116630d27235ba6297e4cd271770f21eafad84eb1c8b43cbb2bd5621e9fa2d2720abb24e732464e956af6b88acccbb31c6eabc57c9e8a22d632753f5455f49d0b386062b) (br 1 (k 8 15 0x2f54507a328da3e91a5ec542fe5a4ea8ac510343a7a8997edd09d45eb23169b0d10f61a1689a665990f1cc7f1e8b35d9066bc1420e269e8c5908bb1666f52cdd31e0a1dc8b20d7e315b6351153150bac9595e89191557cdb7fa8ebdbe945456823753f2ce0a455c36112342e96628b382a422066b899214151320839aec91acd1330d0e49cbb31d035f90542d0d3149d6ddfc5da9687a0642c59c5c6ec7d2b207bd458431368bb186dc3d631672731d4b9696f434ff9f91f48c9fa471717a2d4e85fb0c9348cb35783162b5922a5bcc7b2af49e9b65fd346ea8a8ad045d8de63a9622dbb0517ee11a85796640d766b0af89a422ee0a412762bdf6870b3579165d98e35e06bf21a4fd8a4ea3edbbf93d455451fe91a17590dd4557b7d25aaaa8a8ad045287d599176ea2b0520a8ab86c22b) (br 21 (br 176 (k 6 12 0x25b3d455451baa9a7a8a9fe4f64685d64375155edf42d65aaaa8a8ad04528c55992b6ea2b050a582a2ae1) (br 191 (k 6 11 0xaca8270c4c2ccb535cc32ec830518a598af6b8bb3fab6a2a066b16629cfe2ceb64fdaea2a1c52d0b49a4661a06bf22a2ce2e95a3edb) (k 7 15 0x43d0318a859367090b36cbb40c7fa3e87ccf564cd03dea2d272265da6667c7f81a4e4cd2721d8c8596649a4681cfc70a9a2ec6dc3d27374c25366242eca22d2331e972d23e918c749ce18b8b54f4bd16a7482a2a26c8d6eabc37515ac91518f655e850b6d3d18b212fe9a37545456822fc6f52cc726693b760a2fdc235))) (k 8 15 0x42cb33845ea8270c4c384d73d1ba35d8a70afc9eb12b2c842fd06374c7618c559c148598adb059cf54d5ea8a4f46d2a4e11f48d2f62a18e5997691cb49d5158a206874f4bf18b136e84ea2e85d6498a2f4d8697753462c555b1367db7457acd3f82eec8a8dd4f5153fd2342eb24547fd657a127919b64555f36dfea3af6fa16b2d555454568230d1342cb38291570d8491a1622caf0d191a1a4118e2589a7a2f50d908b3166538960a2ec9b44c5d95e63accc3438bb48cc31af035f90542d0d1d4c5275b77f)))) (k 7 12 0x22b2343493a065052342ce1a59ac3fcd73d27a5e8c52f61b2116649e4689a1661a1c85a4644cc348d5e938bd6392381891b1576bf17655a1642d662ccab898a524eff61c1482a1a3a93a2f49d4358adb))))))))))))
(br 130
(br 147 (k 6 11 0x2e62e868b3375515e857d44a3aa39368c4d3b2664f8fe67a7ebb1212ad7299932579ba25cdd26d7a1433f27d76fb21ab59f626cd7bd868a1b593fcc63b8af53ccf8b89933ea6c3) (br 144 (k 6 10 0x6796352e3ec323eb34fc59a7e53cc34ee3e9bb6c30d4f8fccc2ee3a9d8970ea50cfc9dacd724fccf5755f0b13e578b92f4af9f93f4b53b4ccc32ee9a30dbafb) (k 7 15 0x18f1dd4b54c678c63b8cf2971ea9c4c57accbb29edb4ec44d3b688972bcbb61d4759c2c9b94aa6bec5ea9aff2b65991f464fb42d13216b3226d12268fb5e2793e57c5d7229f134748ed44ff5e8548ee295b71f46454c4c25e3e57c5d8623a61849285195cc7c4763e7ddbd77330af8b8b52f4b953e3e7d9fe1250d3fcfb1d65b3f)))
(br 110
(br 153
(k 6 12 0x47d192069fa4e4fe3f1d1758eac35915eb094b5ec7ba785edd5215663e53d3f819137dcd4474d153e3e7dd3411eab899f74713ea7a270b11342c9f47e6aa4a7eff)
(br 129 (k 6 13 0x558cf9da1629e6b214fc3e98ea09a223cc73c879c3945338a7a8a122ae7f1d27e9ba429ac64515596463a86a3290a2727) (br 147 (br 137 (k 4 8 0x147565655ecd12b35d19ea7a8f530d12f6bb41) (k 7 15 0x27a4ee425bc7f3ff2ebfa9e3454f2385996a9b52d3b2995960e6e6bd7f24337358578aa4294a4765d4f419af230ae3399ea78fe2f4c92b264cecff50438c751e174712663e475aec31494b6469ea8e9da824ee42fb)) (br 132 (k 6 13 0x2ee7e5789b56d3bab84dc349da589b63c8c31d538f95ec311f5995626d8f0b14b55d86639569da16ff4f42ed3f919595353b90bec1fefe51d4152d5ea7a3f13) (br 159 (k 4 7 0x26f1d35c98c2d1f3fc42e42fb) (br 162 (br 125 (k 2 2 0x27721) (k 5 15 0x1672866abeae2b29924cab2a9c4c8fcecbb42cff)) (k 7 15 0x4dcff2267fc2cfb2269b9fe7dabc59e268fa767da1659d8ca0986b0a9eae8994c54f30cff48c85beece25461a9555576a2c71f68faed3d1139d8469930d4dcc35795615e9b1ecab6387db194f27d764c57d4d491d654d15e3193f3b7d91358cc7858c78fc84574d12f2b894b358989ba46d153e3a8fa1a32555565353ed4d262a7c2d3747e434b)))))))
(br 134
(br 129 (k 5 9 0x4d45367a9fa624266b1d4dc9892e4793e27d6667c84679218eaa633e7727) (br 147 (k 6 12 0x284b334491a8e9d826e46b52d30945d6668972bd276508b525566c910a5d97259b84596462e5871d) (br 144 (k 6 10 0x262b55542e97a46d64236b3892469d97a98df429ca191a3e7d8af85b24254bd234855564651e3e85d3418ebd91a6e3a90a2bccf2ccab2ecc35aa8a346171d) (br 159 (k 4 6 0xb2959aa96a9ac8c48eca7096152e6b2d) (k 7 15 0x15e4fa9eb9a631751c89cec8bcdcfb04dd2d5e4fa9e5d89f638aba96afbdc8c59a46a7c7452cc791bfc2471d5369663ac6a2a771f1233fc68c2d53ba8ba556c2c48bd274b5172752cc3ab3e6a169bab12b0af6ca26aa73451a554952d5322555d42491a6e7fa3ea7648b326abd235c32d)))))
(br 94
(br 142 (k 6 8 0xff4dc248434249d429652429dd5485a6ae429d1e215724666eb329a2d5352953a2955612572265755366ed1) (br 158 (k 6 9 0x4fc9f93fa991333d1e4e9fea7312b0aea36d2342892a6ae481a4e89a46d117244c4a9069d2e55e9f9536792745d3336d1eb3) (br 166 (k 6 13 0x11f62e427fd8cc72176f52c24319326133f22f3340c8caca48d334dc4fd674de129dc2d192131f3fd2a2eb231ff1f46442647651a29da94fa3fce14eeab2d) (br 170 (k 6 13 0x1592b2388ea2490abec853f40d3b1fe85a469d9611c4995453b8991fc1935a591fc88bcae3612655190989bacb541) (br 174 (k 6 12 0x9fa55a52656114f3fd09244a78d5314add453eeab09d4688e1b0932b523e2277f13d6f22690a2eaf47d6618f0952d2d9191947e7e40d9e424672bd3f0d66335) (br 178 (k 5 11 0x23289a97094fca5976638a7adeb0cd45cb1d53898a9c4e16939271c6332d) (br 154 (k 7 15 0x2bd3153ccf909ff6331c85a3f6f24648d3745cfb909218cd5c48d5990d2c5c9c2989fe8ba328fcfc23242ae54a4ba7e5391347d673316689a3267a7f030a72e52e5299e47d662cc48b4451294355b6ea5bc1ab43b52eb7d5b4b6aa4184b329cd14a8a556ccf32893a52eec2195539a24a92270c8d3f2cce32d) (k 6 10 0x1472e4b6936b30ff4c92e33d3f5a7120d4d133cb3baa5448d3b4ccfb2ed4e5856668ad44c90b504996274a2c2a7ae49b346eaa5))))))))
(br 90 (k 8 15 0x48d314cd3f40ce12b68f8b31c6429fa1281a746b93668a342a4b33890a4c89d9565db5d1f1aca717281a8a4eacee614a91a04a2c5c47903485ae538c93890a4caa49fa79034d88128a391449a852ae4abce9744ba462e9244fcb356ccf85a264ce077568c747fa0667ab69f97d8ba464cc9fa625153f679570330c90a8a81c4d233fe3b3d053e5c6526d612549fa490b9f8891664aa6ca0d3ca79742cc954ee26b3d866a42c3ed23b08e335476422268fcd4ce90b44eeb1d234baa95a32d) (k 7 13 0x2426da9ac32e468a9ab3123619d4649a248d8638cd42e8e259a9b4506655b0667a2ea88d73a8bb40c9f13b9aa42b922ea0acc0cd51bab44ba26cd722f21524a8a76a2b469a18e57b448f95ea28e62bd024eacd32a5089164b35c9566488fa2659ae4c7324cf19e8f26c5999e64b5d4a851862154a8d))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, false), (146, false), (111, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, false), (146, false), (111, false), (91, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 92 = 0 := hmem (92, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, false), (146, false), (111, false), (91, false), (151, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 152 = 1 := hmem (152, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2.main
