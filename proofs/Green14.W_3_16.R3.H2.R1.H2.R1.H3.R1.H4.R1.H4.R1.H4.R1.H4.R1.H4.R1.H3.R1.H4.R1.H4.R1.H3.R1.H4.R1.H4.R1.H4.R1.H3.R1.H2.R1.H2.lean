import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2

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
    ClosedState 116 238 (0x2400085000000000000000000000000000, 0x15c760004000000000000000000000000) ∧
    ClosedState 116 238 (0x20000400085000000000000000000000000000, 0x215c760004000000000000000000000000) ∧
    ClosedState 116 238 (0x200000400085000000000000000000000000000, 0x2000215c760004000000000000000000000000) ∧
    ClosedState 116 238 (0x400084000200000000000000000000000, 0x15c761004100000000000000000000000) ∧
    ClosedState 116 238 (0x400084008000000000000000000000000, 0x15c769044200000000000000000000000) ∧
    ClosedState 116 238 (0x400084001000000000000000000000000, 0x15c76904c200000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 131
(br 153 (k 6 13 0x22e95aecb7282a4902bd0bb4f89f51ade3791e162bb28d7e46d9eb90b75caaa6fd3c5d9733b04fa8e22d073f4ad6e678a30be9f5f8b75c9f62432b45d76cd1be678d11d54713) (br 141 (br 107 (k 3 5 0x4da4b2143517) (br 102 (k 3 5 0x37c2657ed12ed17) (k 6 15 0xbb2dd470a924292a94a128d76679a24fc9b5b97e60c742f525435173463ab923a94a3f631765f96f3b))) (k 7 15 0x5dc7c4d99b291915ec73205765b99e14286a52bb33ca2a1a94af4bf3063a14f519373f2fccf0fb45e7e27d82bb5c822d6e3ed175dcfc7d9a32b4959a2e4a3917a1aaebdaeca0d2daf214dc4fd3b4ac2f4c12ec879fa5729293378e890a56b72ed9a4752b8989da52bb52daf15)))
(br 141
(k 8 13 0x3353b426cead8a3ced0949e4abf157a0a529d9534847345d351370392b5c9d9be998952f4d14fd3384933a29ae1215e9a281c246baaaa3ceca6a7659e925255181a2f1d92d0c232d145e76335492e66a4ee4a494875ce4e49eb64949da65176bc348499a4ed45156c9c9d09aa8bdc25454ee8e28d272fc5f24a84a6cb7305765c53f515172f428d834ce7e8bd0431cb72ecbf2e9454c9a5a6d263a45d0d40daf3707b31c8723cc65557151cd70a660aeea60ee6baac8733c7b2dc8f398c126493a126099adf35c8f09937d0955afcb7418d71cc631ae5f96ec1a0c20cd79da536345842523552c6831b393a8abba76b1a87475c431e1292aed471f)
(br 111
(br 137 (k 5 9 0x99a9684a3e435154a54b4ce4f6318e8688b5ed548ba1b1d) (br 125 (k 6 12 0xca4daac2464e2ac9928c9f84af42949f5e952d133c5851f4957360d3393925455274a612bb2c4484bd31cbb84b045895233906cd) (k 8 15 0x84c957a5498221f252dca933d374f26a94a66137273350926693c74bb92afc28a3eccd3f4a49b8e82a5564eafd9a486121765b9365fc2481cec40cbfb7afaa4a2f1d4a64b43066cfe4228654581485255fc748f5254b94a6aa284889151afc5f98e9b2ed5b93c342acc64853fa18d623aab398733d852aaccd284c12dc9733d0628ecd28294c9c2f4872ad2917ec79fc7435d2c8e94a93d144a57a6696e4a88ca445fd1d8e3ac2441ae321518c11274d4a9435063e9437311d4fd2741a1a89464849738e9dc5196284afd771f)))
(br 96
(br 92 (br 166 (k 5 12 0x4ac590d224cea4e8fb47d194953e2c8fb1bd4142525464c7214d4565354fc5c7db1c4690ad1) (br 146 (k 6 11 0x21290a8375242204694a74a3d212a5a4287e34a114268a140a3408d3615a52924e90d04ea551466514659a069d) (k 7 15 0x21ec996f2b46493c4d3713f7d8c2849338b93359933215a24de0687d0c9aa3a93a1e848b3892969fa0687893d053548519b0dfc4ce82309f628287c849bc0cd18491944ec3750b38198e68dac4ad3e3ee2e4652b8190343ca36898f57))) (br 107 (k 6 12 0x16e59d2c90aec5dc5419d895fcbb25c5fdaca9a6f4d598bb7dc9c9d85dc9d4b13aa991f3b928a9c951da1893a828aa32b32ee6e276570312992a570f) (k 8 15 0x43cbb58d37040a6aaed664a4d545b4aae28f5928445c4cd656650cacfb0bf9597737b084d68e87977255142eeff373eea2910ab31d2943e4aa2a6e8c9452b34d287912b325256a2da431e4b512d2a8a7ea6a8b1948c748198e47e3a2c29fb88fbb18b35d95750ca6c7cfb18e819a25857b254891d5c5632ec9ba867da3e3450392a44be1773721f25159a1959928deb5c7d0e26e7da3eab25c36a649d11e104d159a7c1751d559324faf44764a8fafc8fb1c4197e59aecd30923a9589ad1d2b938b731c8f2fe661a263d1e1313)))
(br 146
(br 135 (k 6 13 0x18350c59942b088ba9a52d133ccd09d544a4c2499c7566c7127599ae21293acc9f33ea64265263af425c9d599ae2cc9b61d092756e2750942ae44c99a93ac4a196ebb) (br 132 (br 93 (k 5 9 0xb9244a10fe4f99e2263e2e57ea31124299a5099c519ecb7) (br 107 (k 3 3 0x12149c5ca9303) (br 142 (k 3 6 0x63972a5a870328749) (br 163 (k 5 10 0x19d4328d56bd334909a2b912e5cacc93afcc8867b28b7bd89326d3ec7) (k 7 15 0xc71a2bd55c525215c99e6696e5454d5253b1ed8e24e4f1ecb95f85cacccd31cb72fc962dc89274cd31cb92c8b70f6bf33d5429eafccc9dc9d57aaa0c0a368d5566679431a3552757e555725ea444f9559d96e4c9064ed2231e5240e878d))))) (k 8 15 0xa0a92aca3b7523b9961ccca3a35cd1476b2a0d2c12391284d1acac28cd7423dae26ea1b5e9e1574331e3b5117251d9a31cbd34626564a7a8f1329f19526565d8294b9ccb0ebad65795a51918e94d463b3309d4f94f959594acf25d85fa7cbb4ad9a5d4a5aaf472072b055a94b12e6eabb9d85c8b947c0d4b2ecb76bc845f6b2a0ac24d5698682cf225ca4471284c3a6ad2d84166b79598e666068b8b75a66b4118e5f8fb4796e3ecbf51c853a14787665355e42ef02389222eca190895accb768d64ccb0e61e43615a4f216ebb35d5554c6b83f95691564cd35e1a5aeba62ea747147b798e35e06a9d04aa97a6397e2fe8e6b8bb2a68317657519135bcd463a6ea9ccea327)))
(br 161 (k 7 14 0x42484976aecfcd11664fade2ce7e5d97f3343c17f4f574fa19a9dc351f68853e3e948b321c9b9bcfc9da524da276326e89d5e1213f13c9f65d772144df6176a3a3a27cbf18ec7193ec19f7168a6b139985dae2a3c651d81a8c424b12cccf2fc67d8d4625c8ea26a3998a2c651d81a1e8f26687a0699) (br 176 (k 4 7 0x454879635ceaf2b464ab9af0d25713) (br 181 (k 5 9 0x23c7f4fd6f43c95a3e8694f58d2b938688e7415e66e18f3749e12878669725fa4e87cae674d) (k 7 15 0x8f56cd70ab999465d9af372c699ae72b43424f2b4369e3fc4cb1a82a892b29295a4f5d61c95d04aba4e95a1b4f90831cb38fcfc8ea3f3749e128785cac6a797e87cae674d27ea79464855120d63938d14652184a1e4ad3728eae89e249f9465da1e504a0a5686b0eaea9f210d18f8c78cc250fa6dfc282a7cfe428790f48579998d72666bae72b4351343eaf75)))))))))
  · exact (br 91
(br 89
(br 135 (k 7 15 0x13d4553347c2aa26c1186304c34e921939ae89e6499a9253e2c2273d49a2a457065385c87cc7add8460e9ec58acb058714d8639adab1a5e9d9391cd2f8985c8b6934d9151cdaf291255767230e9fce5614be52b2a3f0d) (br 137 (k 6 15 0xa5ac645911496668a86093e4e4e56328b3349c5e4cd631fd3daf22aa7ac6a59178f5fc44450c96666f1324d92645afd2f) (br 147 (br 99 (k 4 6 0x609bcc1a8eadcfc6093c4ca231f) (br 75 (k 4 8 0x35a3e378b655ae48fb0c9b) (br 45 (k 3 5 0x9f1cc37a664ca74a9) (br 39 (k 4 10 0x1cc2769e6097e7b2a4ab2949f15699) (k 7 15 0x2f9ac2f15d1f0aec5a6e259573358c30f5fc189629a665f8de5163e47cae731324d84c21b1f2a4bf3d9564f9324d87c13a6b51d334fb5ea786b15e7e178c15f89d265458f8ac62c5715a6662cabb18a2c7ce637))))) (k 4 7 0x61cfc8b294d7063ae44eb0f324654da2ccd15))))
(br 97
(br 99
(br 78 (k 5 10 0x1271bc7f5c9166b47c470d68fa84cba7ac1926286b69b) (br 82 (k 4 8 0x10a3f932459dc3f95e45a6e6b44c9b) (br 76 (k 4 6 0xe68f8ec9b8ac43d068b05e2f8ae9b) (br 87 (k 3 4 0x6b41a848b) (br 77 (k 5 8 0x1762b8ff498d6198f2a110a328931546b1251a4b8f2b9) (k 6 15 0x1d42f47c571acbb1211c4ba174fa3691b228ae1b47d3a8f2830ea73096358bb47d0f1ad0639a3489906930753050689a5c8b))))))
(br 104 (br 147 (k 4 8 0x834cd1f15b1fefe8f94a6b2fc35a1e9b) (br 138 (k 3 7 0x7d214893046b2851f) (br 144 (k 2 2 0x12912f1f) (br 135 (k 3 5 0xff5851b43529) (br 75 (k 0 0 0x0) (k 5 15 0x58d8705f1bd372fd2f8d99d5713c4c94a4da2c7f2bd5d0a744caf8d9164dd2c578fea5abb3f)))))) (k 7 11 0x46d6547c879769fa6f2914b8fc84224d621a992bcb0a8a90a95062747123493304996b88dcfd4f236ff43d3611f8da421d6669d0938da2a99a649b5fa2c398cd5d8a58e6990ca39a8ab0a6e90a9437a6d1677)))
(br 93 (k 6 15 0x10f24cb18a541926a1d7420eba6f15f8db0e63af6938c1a431b41b261071b49ec646d2623f1ba1d0453521b992646d29a1c9426ccd39866334c626d06a723a57e4e878a72259a49d0f41d5f33) (br 85 (k 7 14 0x2af3922c9cd8d4b11628555a797f332ee50e8e26cd744d474dd7e44c45a1aaf35f1e2e435abcfe26c41abcd79f86bd04d129e5f1b296252adb454122e360ff1b53849a871b9f94313fa1aab1b44d1199bfc32e9ad356b12e66a7f43998732e433a7ecd35e368ac7c60c5714d4747e82a787f1ad152274756c46cbf398c71f6883fe0c8998f4756e4a1524b99c7f841b44775cb049d2be6727) (br 137 (k 7 15 0x14c3318f5b60c8da974703ea84993b8a159d36285a2549ae4e51b3461a930af948ff2bc9b6398f266c7a4da25e9acc1a1e0bf99a2ad11dca935d0d499cc204a949b76344bdb193a7b11ba38ae46c87b1c4caa50d49a0c5f95e878b2339ae2bcbf43d368b) (k 5 9 0x29c0ce5756ca7c1a0c8e8bfa29fe2fcffc1a4c51ca75ed0d63))))))
(br 131
(br 97 (k 6 11 0x5353746c53c8453c543055d264854a86343d1b11c55688975ed0c12652c3c8a94f1b172bb46d7c335392f68650c97af9c44fd0f4ba3623637d6ccf458a524d769b) (br 137 (k 3 5 0x4dabc4e5154dafcd7) (br 125 (k 6 11 0x4fa665eabcb1344cd07fa4c8b57b044db5c578938d94399b3c334d7468fe35ebe50c934d89cae4af548d72e582bb) (br 93 (k 6 15 0x4cd1729c8e9262e5ae9d95d50517b1d7c58d3b516bab5939a0a2e28ab933667431215653f0dc8bd8d7248843d2145529434f75951c932955e56d29485158ea76a92822951653a4a9b) (k 3 4 0x1734129d25)))))
(br 96
(br 140
(br 89 (k 6 15 0x9cae5270d74fc8eb6c4433a2e499ae9f87e3797e8f95f9320649ec2a6a7240d3988837c0cbb4cd27d39ec9f8de5f95e8fdaca993f47caf5ca8a8ed0d2f) (br 143 (k 4 6 0x11b4748b3fcd70a2a1a2ec3) (br 107 (k 4 11 0x5dc0d454fd2149d1546d2944cc3) (k 6 15 0x2bcff15f1328a8e95e7f926458af898ff49d8649d7644c94bfd275151de08ab40c8b30cbbd78ff44f3a6b0ab2c4bf898c5d9dfe590bf2bd47939fe8d8d1255863fd334760743))))
(br 147
(br 144 (k 5 9 0x11114f215565f8fb2cd5e61ccc54d4550d866bc7c5c976819af47) (br 156 (k 5 9 0x24a54cff9989d1b6ca9ee1414239ac8de889ff5d0912ad667faf4928ff5166735) (br 136 (k 5 10 0x57485a6a6e4eaacd70b94f9628b9ae5792abb21ea0a4ac32a664d5b5fd155ae6e63972b3) (br 176 (k 5 9 0x5949eaaaa693aa0a6a2caadc5e8a614814d62b59) (k 7 15 0x2e7329b9c1a9b22d8b4b25040a6a68ae7329bcf492c74b1aa692a36b2a9aaed041429db274344d57acd15151478d91bb59659291d4dd45186899ae7dd5c1fda7639359bc96b38111d4949d5c925a9943a29fe27b4d1d53b4968369)))))
(br 154 (k 7 15 0x6197268c6d434949492550cbb99abaab8a1aaf3356e96a285c9ff3344d5b81a2b5914f8aab646e536114f44cff998899726be054b2ee36704b6a24b9818d78ac449295b47e36a2830f025dc6e674122688a36aca8a3fd532271b515b523755496665c44e97a46d6443c6359ae545948c0d85455662b39) (br 161 (br 63 (k 4 6 0x11f51c559865dc6c3fd3f392c70f) (br 56 (k 4 9 0x1f79352d75485391027fc3d1b2c28d9ff03) (k 7 15 0x99c5c69572b0c0cff46d0f2428da1f6d23687a4294e2425d568d9f6254bf579ae5d9868d1a22f4bf578ab2bdfe6b9865651123a7fa36a2ccc8dca48dd1cc61d176498bd618bf2ee06598ac3fe6681a3687a723451a3911b6ba8a6190347d0f7f929505218e91c7d8c23ee2e619a24445ca3a7fa36a2ccd2951cc655))) (br 70 (k 8 15 0x14d26651e372927aaeaaa8aa9b110b9a7a8a9da3a57c8420df68d91d4ed761724ed65293fd8689d7c47cff61a362f4bf2c49f8189f7d8d74753b5d82e4d18da5eb0ca51129ea2a768e95f21b6ecc88a068a8bd9ca364764213ed157499b6e94619164a9325e9624b9ae35d5e4f97646d554551d5148dca457c86db9716d8da2a45545ac91588a7247643890a117a589acd7618184d1509629335cbf20c9f818c32bcd727df65d93d5a54d23729584a6d6457c86db7b) (k 3 5 0xff46c61a367fbed13))))))
(br 76
(br 84
(k 6 12 0xbd8ba39acac2a7a5545ea47223351da4c6c26cab47cfb8daae46e872956499aca8a99a5e8bf2ccbd5885f9068339)
(br 147
(br 156 (k 5 8 0xb327ccd31c5996266914509625997e669b50d2c258a82bd) (k 7 15 0x2a6c0d1c1b4cd5755e2bccd30d3b5919a334a5a684292a4ed37024fc347324ea1b4db4ada344344b32969a3ae4489ae98351d5bb08a52bcbf15e39695570ab4e95f25ac89d2d325576aa2fcaf31c63accc3a08c38ac4426cc3a685ed945e98e5f93b4747e831b))
(br 161 (k 6 11 0x6baacfb2daa7a8a9d95e6bac43450d256369c93d4ce06bf1f6bd10f68a722957a4ab0c4361e81936b3) (br 182 (k 6 13 0x4a54121ea0c454d4cc3351521442ded91224734353621a9b30cbd318cd3887f8dea3d243e92266c451b1b) (br 70 (k 5 8 0x206ff1bd4713e57c44236ff1767288a5f5f1fe37ab389) (br 196 (k 6 11 0x46d394bc5352528a86ce52658541b598f4dd4d4f5fe4e54a456b29b0ff4d926ac98c7f8bd43672b0ab271) (br 56 (k 5 8 0x30c244cd45622ac8ac99a6d4347f962bd9c93d4a55930a66a1a5ece72e9b) (br 49 (k 4 8 0x13f2bc8bbd8f640f26334bd30e369b) (k 8 15 0x8da2ac340cfb2aeb1a969fa5e446728a91358e3644cff1670f147ba92fb18f3031ae55986515134766e2d91da68936858d4a4b3a5e21e0d5bb1c6caca2315bd8559871b57c9f8a2a277b476373716c296722be22d585e43d26add8c9295b9ca1eb3d98afc6c57cfd0f40c1e48b81a7e8a91d8dcdc819068996c9f91657a7224e1eb3e0822e068ac452529250a231b14e31c8b5995e5f97b39d290f21e31cbd5786f45ce54d21f250f257cbc19c8b619ae6395657c6f2e9b)))))))))
(br 136
(br 56
(k 8 15 0x1272fcff1434d51949d661a5592447224eb35fb0c8d27c1a52561916ab1564d91640c7722c3693adea4295618a1ada93b0d1335d662748b2bd7eb115e3e8aa36a2a4f88192ec312f273fcc6c4d621feb14090a4487d5646927d1ad111a4b8b122d36679ae3e902429224e8418ee4da34852049d638915f89722c8d2755ecd122495196690a435354e88cdad951bd173ec5858993a2725c68b2ab3814a42764a8dc65354f77a2bd1b24e81a1e57a36d1654acc974a4d5655855955525466ea2aac2adb291571f24e92a53339093d10a451664fb7eab9f672b9)
(br 51
(k 7 14 0x1215299a4eb0ccf0869f69b5cb1c5caacbf27c31c8152912102a526d72bb0752ac9f4d88e489a226d4ab32542ac9327cb30ea1dd1a9b5c89f26d120b659ae52230caf31c9b136b35292a2e48b2bc30cc62393663acc40aad3a7b)
(br 46
(k 6 11 0x4b95e68a3457a244b95e59a443b93e63966a514a8a96636a542051a11953a047731cb35c8c32cc9f6888d464595292a85)
(br 41
(br 88 (k 0 0 0x0) (br 66 (k 5 9 0x15652b34cf31cb3344468c6599434d9394ce3293ae495) (br 74 (k 2 2 0x2ecb3) (k 5 15 0x1f48d2245796691049a2f639aa32a1a4e22cd131e9a17a42238fe4d966a5))))
(br 36
(k 6 12 0x3e966a5224d11669d1363a94a46956b913a9503c9d47d4f9865592e468c32bcc72cd4a166a54a8b927caf08e4d8c6b32ad3a7b)
(br 31 (br 61 (br 89 (k 1 1 0x8b) (k 5 15 0x29ccf25c8b31cbf2ecaf2ac9f13e8915e911a2669765798ea50c3344c752a544f98e579569d)) (k 5 10 0xc322cd714361916a71024e92a45aac4592a55b1c9f23663916bf11a5c95950d4a4aaec8c916b3)) (br 26 (k 6 12 0x9f2acaf11a408469e4ea3e8688c640a6cab2cd0ab90855ca44b1a7e464f2459398d8ab334bb2bcc72ccf6a50ff46d4a57a54b1) (br 21 (k 6 13 0x1366bae461a9c40cff30d4ebf14a4aaec9f2323189da1ad6b305393e599e56346caf5c89f2ccaf488bb22cd1334c32bcc72cd4a4a8b922c45acca72bd3a7b) (br 61 (br 78 (k 5 10 0x9b3ed8e3bae49f29cab2bc49d398c8734d8c6b3) (k 6 15 0x9b2bc3f87f1cd364b956579661d47d4fae44f95e89136579669114d9a8c7afa864e5338ca4e2e4bb31cb617a4231c8e2e4a73f93659a9430cbb2cd4a95)) (k 6 12 0x21e89a6d5f46527059ae4d1254a59f9632a8c32cc953c8c32e53b430b95592a5d8d12054a35d4f1b17562c574d8da44ebea1a332f))))))))))
(br 141
(br 56
(k 6 11 0x9b22c893449112245af4950ee559029d0de4088131d26a918645952a11f699a4a618c72acbf1565faa455af67227495286ab266a98c93347d6b51e427b)
(br 51
(br 66 (k 6 11 0x8ba4a66aac8b2f47d98e359564597acf35c5093a4593649b0c2a54a4ce8e3792624ca525502bb040a2d5654936bf) (br 144 (k 2 2 0x11f28b47) (k 7 15 0x5056928ab49496c591604928ca8389165a4aaa4ce837522aaaa53611264d95e528bd29682b0893294ff2bd433904dae46b556c25483e97266a8672929144996c66aea294c333c93a08d149632285419cd345c912488a2509029d)))
(br 46
(k 7 15 0xb9224912f4d1254909a2a524ea118e5597e458b9244a549d76a90831dc8922d564a92624c8d5791f528a911c549bc54abd422045874240a52a1345412283baac8340cfb103a52d855335754653915237b42464a95292741a68b3abeb5c7d2951e427b)
(br 41 (k 7 12 0x12946541165a4aaaa0dd4448e686d84939ff3908b5089ce9527466c29291463a064994e5b0aa66aea8c89795ea51bd6b33c93a0a734d28f210aba18a3d0c7d4d8bb24c9529cab8c89c8e6b94751354861d05614e64e85) (br 36 (k 6 15 0x17e54a6c52aec54a2c52a0c54a2eab2c292a7233d3347c68ac3351bc50a04ff272b0a96c6585254e4559fe57d8c5e1a2ab3ecb6584d114b41a68814e91f4a44ce3aa2d1e427b) (br 31 (k 6 10 0x1612c64516d212748e8d18c8c31bccf0e657a968290d34488a5536821bcff2954290ce431c814ea9a90c941cd0d408a93785f91c894368e152ab2f5fe17a459a254a25391cd4a85) (br 26 (k 7 13 0x149555410b92f522529433927a94d84508bd2e4cdb09152509555b4a5b2ea345258c8a19c8a9256834d23254a3e94945a3c8455929252999af213985497b414a6ca2aca7334bf2ec8e28f2186852a4441185610dea14867285) (br 21 (k 6 12 0xb5a2f7b13b654352126a8e8cf24e828ca434d0a5275222754da08bb2954290ce44ea432507faf4cd5397229cc72ed264a8932ed524e94211d391cd4a85) (br 16 (k 6 11 0x604d14642a4af528deb5d048fa8f210c35070a3fd0fa18a75fa2f610a12584e1c8a1378c72a5fe2854a90ce44ea432524e5589b254a72757e1fefb29cd1548cf2eca3afcc3a1837d062e85) (br 66 (k 7 15 0x244d11a34d5852517a2fc49956b92f4c3bd85d97a47c88cd2e4c32f6ca2e4cd30cbd25f3d47d33398952a4bd44d050f1862ec8e206ca144d1284e7290a929ca548822e82a943482308bd43441b086f29543391453363e24cb0a065250545a39af21) (k 6 12 0x294ff4d4549264da077b2f6310632a46223e45654342f4a5171288da9da08bd2949d1565b488b92eca5508a15069a17252a874a90ce42053aa6a4325)))))))))))
(k 6 9 0x8195924ca59ca429b242b4a72a0a53431654ce068ba43191568685faac9f294814e9993c96550d3d2828cd1e7f27)))))))
  · exact (br 125
(br 147 (k 6 11 0x12524ab1af4529065cda95d92553d434f9873067229f3955c4fa9f43b1c84d1147a1947aba5e929132e54531e7224aa6a8e9f1bd2f4e45cb05770329a44d5b9c8acd55474e64b35) (br 84 (k 7 14 0x2c71b55c90d0d072aea1a0f711078ad1c2bd8e599075c89094ac72cc83ae4cf391be9c8b8d053528b4918f398d91397a0e4e5078a91b41d2f0e3718fa4415652b1ccf2cc83ae6725913b909fe94a2a9f1595c95ebb) (br 154 (k 6 15 0x1c54d4442c4ff2e428b3622aba9a37e861cd133351537e37630a53fe2292a7c2af498a88989a4b4725e4863648559a6a4b5528a27d1b5c8af2ccb92958e66ce4bb) (br 70 (br 161 (k 4 7 0x84929a799a9cc851b15f13) (k 7 15 0x53c5d27d6351cbb13e44529a38ab27ccfb18cd5d8ac5d922398ba4f98c90a06688bb3c947a591c4f622aba9a8da5e40e735f2364860e4853d88a5e9cecc1736d2c4af2f6c64f929a397690a73a51114a58e5ea0655642334af5da739713d51e224f549486364f69a484bd3460e51e5e9cdec536c64f975aaa8e5d8c727e7351)) (k 6 10 0x13f176aaa8f0958d451a2cd3fc68c4c246aa4f94db1a8e9c889a22d12f4a7ac68499a9cc8492c0e8671)))))
(br 93
(br 131 (k 6 12 0x2cf1b45c5d539a48a950d198bd149084894345a1aa25bb0c5153b8c89fa188bce4a0d348da5e8cdd4a3236855753f54827e863bd6457a7ea946642b9151236b7466424662ecd) (k 8 15 0x8cd6c8cab6248ba609be5bd9c5fd548cd2444519adaaab3a92b322e93a6a8191749d0329e3245ccd49d035f91740d0f4a5674311d4be32182b954c488fa59962bf13e5997b439391b31d275bc946f943235822873f57c53a3adf33caf17c2f95e6b152bf8d8a913e54afc4e642b3212c71465797e2fdbeabd4e4e24f114e493a33250bf1bcb393986c181cdc474c351a228d9be50d4d1464297b1b1868eb7c1cc9184aa261972c118666c451a2e452d149e91b31f0a14677b98ca28d12c33366a574df0ab2512a8793e63967110a6e6e42a2d0e4e47442c6cdf172618de8ea6ac10cd2cec693c46324745463a9da4edf23b2f1731b548c70caa4a329ed14409255e93e6389f509830926b2747463b3463b0d6f1f))
(br 129
(br 155 (k 5 11 0x3051153493a2a5464b5524e24e8cb057514b511ff7b5583fe2751a59173911355a9747) (br 140 (k 6 10 0x14f4f551504a8d0c244cd558ab63b7d451564754f4eefa49ea622e8b3911d6fa7253d134f53988dc437ca7b591150ef645a7747) (br 146 (k 6 10 0x90ad2a4aa253ca8c4e1f35226a7a42a895b5456b87c9c26b4fc5adebea1f4324e49d4f29f5f59ca794a93d0efaa9ce4ada9e5656fa1a7249ca531ea31d) (br 164 (k 0 0 0x0) (k 7 15 0x23adf535712a32f27c93a2b391279ca5f0f444a8a4e43ccf16b939559adf4556a22bb4f56e6aff516724d49eace59f56cdd44b3a1f8b15133cf77b4ecaaa72a3d05099789aa5e9ec3ca89831d5042a58e4d6faa2ce5be2fa7fce54788c4c2e4c18ea5e8ba22848a0cbd1123c47a8c59b7c889becf11d28b3955afe2743)))))
(br 97
(br 135
(k 6 13 0x29645aceaaa76a4acc16e93acef60919aa4e5bc94a7a5a774f14b2f48f9e8b95bc8f59d0c9f91629435add8e29d7a2a74b59c7c4a5399a93ba7a7a4494346da31308dadd5150da307)
(br 142
(k 5 14 0x11b28694aa29296789a3e7fb447faf468acc92a8650cc78da5e7fcfd272862963293c5c93a2f21)
(br 156
(k 7 15 0x13b8ca6a93c5d432325c8fa3fd132e4d6839123b8af25c9929cab2e4a5418489c439122551e9071dc7f9138da0e83258a0c6d51304b246cff41d1733af424e8f1f43ba7aa15549aaa2a7a336745e2644d2745e6ec717a88a42a9a6a23293b1c97a8a94ade50cd626a494b4ee2eb3)
(br 170 (br 72 (k 4 6 0x1c489a2a8d2a7271fe89aa2a0a9335) (br 51 (k 3 7 0x1214d51b4bcff41d13) (k 7 15 0x5f8e644c7d4f5254324e8dc95130d15ba87070c15e966639a247d2744cb622d2e830976894f6391359893b44b331c97418bc9a93520e4e4d4c63455d4fd35484b35b8f4224738fa9292a9ea196689852b4495838c713c732bc8b24e5b25d064b14d4be3e8da92a192746e4a89a0e08e44a9f1f2372544c5ec1d0659))) (br 177 (br 58 (k 4 6 0x47d4f23f4950c90a7e8bc1d37) (br 51 (k 3 4 0xbf50cb322e50e0e83) (br 44 (k 5 10 0x111adc7d372fd0720e5fdcc1ed1e5fd0ca1a6eb323237d1b50e3e255172f60e83) (k 7 15 0x15149eb623c7d372fca8c1c4786e3bdcc47d0c45acc286afc6e322dcdf17a63c6d438f8bca3f195ed43544b783a0c56e3e9b97e5460ea196612e2d95e7b5ac5e98f1b4ec6f95e63aad062f19a9d96b27a8f98f1b23e59cecab418f44d543478ee598b311b19b3f1f22e5ec1d064b)))) (k 4 6 0x8aa228d28a71286a7a933510a38a2319))))))
(br 141
(br 137 (k 6 13 0x20d6ea315b20cc628ceed18914750fbdb4460a5423ed15ba2c51d395566abd0aacbd7743d479ab1cbaa225456f4bc97ce4a198ea8d1ca3d566aab14715e8faada24a97a30ab9a3268a4d8f67) (br 73 (k 5 10 0x9cb16bf59c5b8ab244a754cdcb18d14d51743d399ed0c58d22a3a731949507) (k 8 15 0x344a331d2117e538ff4253b5193554c8b94eab3985f91f1f495073da4431e3ea1a0e18e23c7751c7d434dd0748d8c83897d253531d17a2a7650d3531dff391a2908ffa19095166eb3d1c9face45d414e4304abaaa73219ba4b1d43c4fcff83ab64fe8617a90d5463d8e3e19b195549c9454253f8cd0d5b2768eab6a1c94a70c737ec63feab1f55a0cb3ab64657356e6e3fcaaa44a2dc63e16312d9a5793f9d9ff0756c23ec62595f3719a58d22b8c7d468b)))
(br 85 (k 8 12 0x4253b2e49f2ce153992e4b72967f1d14a5c8506a7554d52237d432e5114f89aa44b99c892d3c90d0e8e8ec9c4663a5ca1258d3993c5c4593951d5525eb6a33670b72ce2260acf716389b96747143a3d9cb3a4a9122248dc4929322dd2f306e31d688b718e599a3112a32f49450d3ba794323ca144d1d551465b8631dd6722d7a284bf63967399a911282752655728b2f11949d4360943889333925eb6c762f13) (br 81 (k 7 15 0x2445ba330927cbb96f54e9e4bd4da2dc438a9a60a7e9dc745f95b4ed064892550d114f89a9ed5b4ee724ed4b50e8e8ec9c22cc14188d488a58de3db3cb73048b2fc2950623c813fcb948af450cdf2ccf6a5a7645aa488a566a4d49c906aaa3a6b2324966a8b0ca8ca8e8eced8e22c20cf6b5917632969dd1c60c75a313) (br 89 (br 135 (br 157 (k 1 1 0x139) (k 7 15 0x88982b95bca7a3ec74a42dd2f3057259d1f44d8e30509b79494be52a9d2ca18b99a9353451754e4e548ec07b66d535ca4f3559e4a5be8689e2c2a293c9553a7a922e56fa194b54e3e8996caaacea4893ae6868fa266b15345e4e5ba92549274267a49e8659e275b1528b)) (k 7 15 0x244832c6b9424a7a8b712969da7c6f982b3a7f1d1119ca8e17b92a3e7b52d3b90947475a24e56351ea62fd8b53d470a5536ab1f4f66b270c65b86b4ec5ba2d8e24525276a7d1c678c1b8c75a24456350d2f4944954353d9b3dab69d857b7e9645ce44ee9e5fa7b5511668a9f479ac4c6087b22d3bb194b49d3b4f8df26e6fd0d2f8e9435cd372869ad2c8b4ee7317)) (k 5 8 0x488cf2fe3aa3b4467aa458d3922d5e5fc5c68a2e4644e92eb7294af35916c7)))))))))
  · exact (br 88
(br 129
(k 8 15 0x4c51924298986999f7391867da1699a1e90d347dcbc9c9c24e5155586199e5fc653a0c48940ab4225399089d242812ae33250f22c9123355a548c349422e8292986ad8c851a7515146cd2a4ce4bd0b33e431b1ae6199a335159880159a44a05154e466a728a97eab1869d56c442431b2ac6bc4481448af2fcaf95e5fc6cab06b9be4e7098666a74989ae818c9313340ec8144aca4652b50dc31b0ee7d97eabb4891122d72bcc32573b0f29a91b8115a41966e1157319c859b847dabd52c107d495176b8a19af455b6322729095319939479d89ce056d1a428f3993a429da16912bd822bcd7106435f66b98c7d9afcb1f699ecc2ccd7a0916999f64b42c7da562c952599176b2667ddf42cc833787559d3b3e9169989cc6d2b7da1f47116999f69370951273435b5192d29ca332709113c9325c956babe22d5)
(br 111
(k 7 13 0x45c5fc6c83a5e8b91721f214dced1126e2a539a2a22a50a9859f68781cd3b99c5d1f27254bec5f9524fc2d221e5392a54a3ed5f310912bd7a272fb50d1b42e7e50ca18a58fa4b3b12257ccc8fc2c55bee4226369262a90ae57a67294e66a4cd5b2d652d0e2f27232444a58b91b50c9b41e4217c9b41d161bc5f1ad4326ab1c1d7ac3)
(br 135
(k 7 15 0x6096f2b32d0d47d0715b42e578324c6a9375311f65a2250c935b888c7d4632d111268fadd175d0b741d5e668a4cad434c5c333146435c248551304e14e64e42d3398c9492a1a08b65d150d98a428891148440cc58227331266e148498c45ab17135445314aa428b8c141d7a86898cad1f112954356e2f546c3)
(br 141 (br 84 (k 6 15 0x1aa1a3e9f6af244485965196e57a949ea568687f13ad519cb728c4e8ca46b05061823396e6ac7d0d45c8b1aa60bed1245c8b13afb19ca34d88b19d7e32ca33eb8494851c7d7950e823e9297da2f27) (br 94 (k 6 9 0x89514551222a91a44ce45753330e2a30caf35d8250d251f4a348c643562a2bcc360ca412acb2448cb54c16b98721) (br 134 (k 6 12 0x59092928d7514e13c9ab2116d9099b41293110f24e879a68cd889ab1912541d9a3ca32889aa8931a3fa8a2874790ce444a72485114e5aa91) (k 7 15 0x24a7db5c9b2244951234a52cd51430586529192be9fce5497094555c498fb332459a46539938419f64dadd1114cbf0e1b78a24997ec108d2949d26dc29d91f66b2c70b5642385271831f33cbf2bc3858265c866a8b1354e92727622489355452926b196087db5cc31223494a8990a5435c796099aa4a76a2933909414846ad25c2455795bc70ccd4349c70a22a1cf67317)))) (br 138 (br 125 (k 5 15 0x13654a16a8916d52b4b7304cb12a5eb5caf0c14a9465eb0c32e2ecd1296aaaf27) (k 7 12 0x6aa72659f48fa2d0745c8bb0caba229a9378ba5e3552f293118f88bd153b22ecd83ccc6aa5e4c5195851193854a33273ea0e2228cc9eba1829ca430749cbd61911524a915260a73311266ab862f2b06a58557608cb56946137b5a2c2a55770ccc90c5daa5b8cd35e0f0b)) (br 144 (k 7 15 0x4944e8894590726d3e40adc4a5395bc444cd1647c9f4e929a8b2c859f6225294090b41d3ea31aa19507bc90b50ca3cad5d2625799a83ccc336163366717494c38c835cc32c907bc92b98ac3692d3893483196e9f2544995e469464a9cc3ed226195e9d93b42cd270aac584a327c9366a051217e448ca4591a4eb8483abd5217e6596697a567da0f339c87db5c34b0ca0986cd51652c1) (k 5 6 0x13350c2ad1640cac7da4a889253ed970d0815699717)))))))
(br 112
(br 84
(br 141 (br 125 (k 6 13 0x1f48eaa289135a8ad29ca12ad141292aec251d2a33d4493d4e4ca1fc84a3a9ea24ee0d21d1456f5695151d3d4db54519855cd3d398499fc962674947d434f4be93b2c4753d4489ea24ee6595ac1) (br 134 (k 5 10 0x1655445fa249d0cb6a9846a8a44494c8f9965fa2c2d28517682909f4429ab17) (k 8 15 0x2fccb14d4e596a11176595a22ecb508509dece33ccb3e8be1f5361f54145c398be57ccd675fcdc4f4a354d7e4f59641d0c42b129e9aaa29824cc99985154f67250ca1d0591b48aea9a9ca849c9f692267a16d49d33e432b15a4ce7aa28664919aa7642ccea22e62157e95cce42485153e849aa69994725e7c3e91687266a1e2ca9a67452a643ddca1c9d3ba084eec7332454543c32cc144ae63e97f2114190a1f8524245dc4a4a7b6713ba4d4c32daac7266a4cfe131f))) (br 138 (k 7 10 0x1311966ac5d0f137609ab0304dcc5aaabc2cab91724f315fd2f6a8979a71240e733d262aa9316596e267591578ba67316a84ec5ccb40cc2b54b79c917574b740e5f2b13b4cd2b6a899a56d56096e4cc872a73b4ae5f1f) (k 8 15 0x29cfb614390952b0fb3ba569d03d5748d2773a2750a89242868d58592f196979f63e8bb1c272cb304d550e2e27652cf65e9089ccdc9fd0e4e29ac12dca996616ea72cd7399a96d517f4313f6a8d5a19830b09eccc7f51692287335bd4b16e2e275852fe4263b2e3e1852dd3da4c7d5d4fd2719660c85f7091aa3b9964d98e56c6a8e640d95531aa9fb1c286729a8b7a4a429d226564ae1a54d2b4cccb276848fa99d0e3f0f13a113214ad0b45e6e5591d224774bd0b49c9b13a998c28ba4f3728299cad0d12f27e3a95a1a8bbedaa435211dca11f46aa1ab328d9e22eb31f48326c854ad8f03)))
(br 86
(br 89 (k 5 8 0x379167daa29d3044081ca049207240ca33da04654e9512752309) (br 129 (k 7 13 0x334214919c92f4dc91848cd2463244dc44e8a25091228489669234911248ad2a89823067335139524ca4d4921dd433eca75598d0f5456a9644cc919f87e378cd3f8fbb78d557a1e8b1494659a9c9820fb34ce519087a88d2894e8c324891304ca50c44bed5624489545aa6d175335122c8cda482fabec18c88baaaa2a4f3719f3d4661281) (br 139 (br 132 (k 6 15 0x274d52b69ec6c4cc7f2450fa4ad2b0ab2aaa228e945566324cc6716c7f125859ea04273496b5859ea3e8b) (k 5 7 0x2d2668b227569a49334f6731b28a9aa7292a630f)) (k 4 8 0x2324e82cc659ab493d9cc6c8909d9c9130f))))
(br 96
(br 89 (k 7 13 0x10b48446a2b19242b09a58911a8c9618ad65694e4504fb51c9c519173ec2c8d28ca05aa1f68d9bc0c4541ad033d4688132851a4232a04eb0911a368ea204ca5451539a442171711653c0c32d172714f158c939585153488cc84999148ca06129d) (br 129 (k 7 13 0x1ac5959c559265793e2ccad4311d4853e4992f27d5627c4f5195efb03ba8c8b9f8be4992e276be8795ed706f4bd0f4e95e55a0c4bc4aeb244aa70f5bc4894699cdd021166191cd73ed3a4fc40cbd56a7) (br 139 (k 6 14 0x8b32cfb19495a329b9f68fa667704493b212131543d024cc7b3b8811dd0e61a9c3b843e7611a048b5dcc353a5c9309314c47449333b9f61cd832235353a7caf) (br 79 (k 7 13 0x11543cfb1531565324e3e22281275f64652b4c499c7cfb43d4e29cee0a3a9937a8a8a81275965451519324e671f32c8fcad0b5fc848f94342d2b43d4e0939094693a25f628cee4cc51c2d7f3f2668a93393a562761f35) (br 154 (k 5 10 0x99a9c23e93aaa8ca2444cad56489594ad39257194f53a8b) (br 159 (k 5 8 0x8907da747daacaf44a2c256ab45afc43cfb089aca128ca04879de42a7) (br 144 (k 8 15 0x9ba25192fc275128c97f670a7448ca8c97f534ac579960fb43d03533554e47c8fcac54e3ea7555313ed5623ea720c958fc6f43d3a8b1674751232a562ac9988639a9d1613a4ba048d28d9629c8d2bca35f914958894588ca054e28d9624caf28d7e4f0136b2849128ca054e498892fc8509724e66449068155919519649789d8795e5f98c2251622d3a5b95e3ec6f519b443d3a1131f2fd561334ed563a90f1f3eccb1ed4e28c6f27499c24a728a98bed0277) (k 3 6 0x5f1dc8921e9d2bca7))))))))
(br 102
(br 91 (k 5 8 0x1090c74ea1a459e4428f253964424594664226c83639848690d1fd16368219469d24a814353e89) (br 101 (k 6 13 0x9f28ca70499a53e63a1a458c25848540a742753e45a2412642278622c8f2868614593e5248f91f526428bc250213a8b27c92ac28144a948b93726d3147c52cad8e42551454894fa1aa1) (br 81 (k 6 10 0x14a4ec248912f9b8775849b225f653c0c4894a4e8771b42ea051229cbf2c8771b6330d1034dd3641892a1b1b24aaaa1a9142d7ec70ee9f) (br 136 (k 7 15 0x1595a53910d4e9231913a489a5090a1544ee2fa864ad064350f538391a57e7b1221d51a50a2a3514e4d9095f8a72fcf63f13a52942b68724e5220fb2b46537256419dcbf3d92450a864194e5f89ca12a1272914294c5f94e2868da0684e65214350a5d1f65fa3e46539958f667) (k 6 13 0x242248ca891a4794653f4e53315f0f4244197e0ee2c8da8918e8695b81c653908b2064287c250a1bca52044197e7b248bf0de5290285298bf4ac40a1a852e957204c71b45f9eccf1b)))))
(br 82
(br 129 (k 4 5 0x2051113659b1c95912cf19e6b9f6a3) (br 132 (k 7 15 0x13a32ca32dc5c5191e5965bc95b11965fc445e57e4da328540c8423e87dc53b4654565a2cb0a222c29eb2e869c899b2e5e50c8b8dc5c13a81164a16592251acc233210c4790873096492ac281282a1658999ee2232d3d06127c91358fabf306a08f29b2cd4626d6ec7) (k 7 15 0x16627aa8afe5f4bd965fc9c4664248a8b1f1970b047cc2a8c85963d86bc850a4e922274858b89d1132151579524a0a8b19145464799092259868a4aa3256c5112c288a744963285245022723d9225310c3da4c1f57e4da8d8f1b079a8ad25853a27c81448a89124ec8491a4899cae730f)))
(br 106 (br 68 (k 4 8 0x24ea0a7a8ca2b0345c87a2b2b) (k 8 15 0x15d515334841f6668b94f192c24be3246e92aa8a2c649ba1863a66c6a2ab2a8b198f91b49df7090464be8b3ec8cc256623f091bc45e566590e35a2cfb3b88aa2e90a3e7d9dc9ccad193e87d1bc8b0728ac24fb4d88543d4e69082a1ac2bc8879dc831047d8ba662055d0f7212324dd0c8ac7e12425f679040c25178f8d722e63a3e8332e3228b19646569e94e610f24ac7935d1f3ed91584ee539064ad433ed3691)) (br 72 (k 6 12 0x11f45c6d0d206399560ee27cdc832cd8e86a8c1dcfa4188b1e509435424494950d0d0b39cc644fa25460d23ccad61224c328c61c64c788a74368b244a1285) (br 70 (k 6 11 0x1a4891ec2ccc751c242caf227e12851022850a1a4898889b1847914f192254610f888c2409271721e4fa2ca73ed969d) (br 68 (k 6 10 0x20643e2f0943433c9f51845c6c9fa68a35365e28c9b3ecc3888c327d6e2dc8727c8d9374f61243ec2816585596e65a2c659dc65a7d0a9d) (br 78 (k 8 15 0x28d0f40e924911f6391b4461a196c71b465a2e428b91181c648ba0647d1163c24538c71dc9f4283e9f688a7c87a4d962326d31cb327c775184db1d0d5b9e43b8c72cc5989b4ad35638e6721b50d137121965b9e6b21263d9e4524ad433ed3d13d5b9e46d6250d2490f0a33d9965b926921f75d52612a11168490943d96424fb5196e56428e7a4dc244dac2508827924f198884bd19566ba1971999a2e491e6ea26d2b1371942a0435d1f3e91f5084fa1e99cd5472049ca4d961dd4331cb31aca71024f90e49b2cc307d65936678888b31c9f2050a69) (k 7 15 0xf25bc544f51f3c8639e50b796241cc3ab1cf20c75ba6a8a9e4fa1f49218e79368451d44accb638e41d09a81af2a88ea037c6d179b81d95b1c735d20663a2e45656592f26d42ce44e59624a8a27caa695243a8c29e4ba204ab31cb3518f631d6e1f49245d0b09)))))))))))
(br 96
(br 97
(br 129 (k 5 7 0x2ac328ae559dc9f8beafa1ed713a2be4efb27298a32a7) (br 109 (k 6 13 0x4ad1f2567741e369b8b749d093990743caea11072369b8e6896b9420cb1f1bc37cdd073ba8caf26e47e4ea188fc551b8c88ca231b46ab49f92b87927234b78f84747e0e235069d) (k 8 14 0x29c98a73351bf2746445652566829891b8c873584a88228ad1444a128cc6c7da0e87a3f290ea9d909295053146441d6139a8a8d8fb47e524ec867e2751549c449435f5114d6528cc6c4d57b566530f9585395a4ea244991a93c2490c662e952360fe5b93a8cc7cd7267079088d464631567f2dc5b94457a3e83a1f590509dcd72751a5b8fe9319e5647c8cc1cd78ba2c83a1e7d83b8d8fb1198f87f94aa32123e4ad5f2720e8fc54284952b63e83b7c94a870fac8a124483a4e95a1f7b6444668aac9233910fb6865ac922899a8972bca71424892e5195e491466524e8c8fe570555092257946733791b194ab22a8fa1e95921426367f2368498c246722849184954babd)))
(br 87
(br 148
(k 7 14 0x14337d33119b3aaa509aea1a4b1b23a669ae53a4aaecaca2b124bef65151d5653154931a8890aa4bd13346a7d2ba19152a8a91b48b2ac9f3f89bac3214ad6e13e9bac245c84b32e659cfe4efb1358da6626e97a8a6bbeca74ce4227c61494a7669334edbf0720e496570f)
(br 85 (k 6 11 0x30a2454a064586d1a4731fd122dcca10344a7c7f2dcd6fb05f1fd524ed13072568b90906e064851616e8b16ebd0d2a97d8a922e0e8312222d0622c83548be1b743448d6bf) (br 106 (k 6 13 0x474311d3123a9dc1c4ab5c4252a6b1094f829a5c8346916499194252a1be848e6459068d2548724d52b31221263ac652abf10e4b8ea4a922a7) (br 141 (k 7 13 0x12145c8ea4284a32a91229092f032724de12546421bc5723632bd12a7517a7b0891cca1255ae2068d5fb6c254a10f6a9418a9284c639adc17f434dc8e95a0e2f4952a5061129cd44d640e2a870254764750d7e838a922c7317c951526696e897d84aafcae93) (br 57 (k 6 15 0x2ccb79bccd354fc1125994f3799a2b17266db4ac8a9bf0708da28ea4dd3e49bec4dcd78ba964f6866da56839f77d22e83dbc3ee2aa8d849584a9528d1529f24df753) (br 50 (br 169 (k 4 7 0x3ec1fd1b3736c75206871f69f) (br 176 (k 3 5 0x21e7dacc8312303) (k 7 15 0x41d214653112146cacfb25687b6c15146acc835494e4b9ec872dc7da0e9f06f468ea1666b9128d3d8954f943439036d96f37152ac9078ca6245547849092125d2664727e8b8b12a4890e5b93e254911d45992a9f21cb79bdf440d2f9b9215ad3d495f683a2f6f))) (k 5 11 0x1664a94253ccd3b0a92f4875992a3594253c0c0f6848c68d22c9521d672711a5e96efb)))))))
(br 107
(br 125 (k 5 8 0x24c6f8bc550910b5093a25e9522d6f210975094e5baf407f3f46abf03) (br 129 (k 7 13 0x45a74b3284225398c8c6939314ad2545ca71fcfc4f686a8a6a455474e6324f0932fa2e53dfc51acb6f12621c8322c692128d1d4934e88d13a935689cc94469270951afc21d3a499660d58ca1290a749313ab328421e3231a9ede6f09ea767290a630f) (br 132 (k 7 15 0x1532532145c57d6f13d1f43d7a237374c5278b94149d614953190c2c28c87cf64e318449431f45d1b25cfe47d635b88ea3ea6cf616274b3194509473d2fe8628c6b2848d9dcbf9289525c87a8cb72866228e32db22e216a72b4a15e926cb) (br 135 (k 5 9 0x9d46e7288a624acbd94c9429a864194642d66a72729aa2a858d598a4317) (k 7 15 0x146db2dd1713a47c7f5196e508a6928a14594e11d44a9c49541a1ab45055d496529ca857a13f4ae83291e4a74aa2f1b073458ea22d2608e8b4e8955b9661163a926a12dca65189d96f1f4ac98a3f0b53879146539422dd3aa8d64ac99b194e64a0894e8fe539430b8bc848d846a74b72b4b3459594e62e518b328d4f15)))))
(br 102
(br 129 (k 6 12 0x59c46a17372b6b3c645f9433113a5694649956a8a67432122c8f2348ab8ca62830a62ac9f8c8abb4cac858891ee322ac9d4fa9c2251afb) (br 109 (k 6 13 0x2ac14c8b4cd3e4894255a566b23ead13e8b8a327ca12b63e959dc11a429264e94309093468d256c948b8fa568324aa1a2f07) (br 139 (k 5 9 0x2fd1f1fc9321c8d0792754e509129f11a439339a8cb4ae32939dc3b95a47c593ecad4251281) (k 8 15 0x8951a349324441a5c4b9263b93ab70736457eab24e8d8b729c834cc9317c7f1bc4392653afe4218c4e9424ba36a646d2708920d3a41cfb1dd561bc932254253c867e2aa98afd1f1fc8f9379391f85a0f219aa2c0738ca9ca14c499a225653192c7e425051549539958958736cd7758e433313390a9d2583894a24a12fd3517e509132517e484d69a9423b9bc65886319428b938892846f29e1e284772fca732c5f9965094f0b43e129f))))
(br 132
(br 57
(k 8 15 0x8fb16b3ccccb42c54bec124cb4663e5a64e1bc9ba676b2367ddf47dd66a650d3325e99a8693bec2e96f0bbd91f54ee242d334bc48a66fb1531bb3af45096e5192a3ed4e1f69dabaa31f78d2767dd1400987184ff331f65b548771f6a72fd3e27ab0c2d2f3ed27445673f0b3d7d8b20ca1952224775ba3333232a189d548895bcec548fecb8f88d2dc3a97d505555353b3332e4e26773615617d853c7ccb2cc5396743584fb28693a9699c942084d8ccc61650c585f69da6697cdc555854493b3b8ca5fc7e532123e8aa66afa96938a72fd612c2a9cf493a18b30f6a785a3621c50a4d97170832cc5b9564f9665f0774c4836aa8a8dc544e92a518a3254ee59914938f92746d7edb)
(br 91
(k 0 0 0x0)
(br 72
(k 7 15 0x5a6b70346d330b24a9024c57a551f6455339b824d478197a90becb35943eca744ae656cce866324a98a866d9f67f0875cd662ccee13515275215f89d5095a8d23e5f96617b25a1ac245cbd9b9612fcad988b32b4bd7dc2c2b8ca5590246cabb28592544fa053a3a8652751319)
(br 47 (k 6 10 0x2745095a25cdb31c2c4493a3913a5089f499064711f90a668787220c8f2709320c4a36c6e2d8db878bf4c642a90835e9b67f13fa19061dcbf32d2617ea925c9f6d84943d66093694860687) (br 42 (k 7 15 0x498ea4e906449430b14e50d7c408b32ac835ea347f03a2c89320d42a90a11d51aaf8a1858fe28553630a1574bd858a154cec13b0345d53998fe87c9c558ee1dcbf5493e28d7a32d6620c771263fafc40acdb628e0687) (br 37 (k 7 13 0xbf17e1d485a198c858e424e164708b3187223c9c7d95a3b8d527481599215fa340ee8d2049319d66166771ed422054e5697ea90cb2fcc6499fc538baa3aa72fcc61992629cdb518d54a457205662fe0687) (br 32 (k 7 15 0x1fc90aa465c2c8586daf521468d54a49d16d2143d523f899c2d5f50c631fc6aaa766372163f93d4549d548a7afe7c85837af55d4851a22a3716d2143d538b04ec0d5345e662246597e9d908db27cfe87c9c8584faf5214693d0e4614549d54cec4e88d42d1f2d85d1bcdb0de24acc93a287729cb38789d23e8923f29908fe87) (br 27 (br 67 (k 5 10 0x1254c5279097b0b21e378bd2a49f2cd022ecec4a6428bc6c4dcb651a430312a358ee20566db) (br 157 (k 5 9 0x1431968fa6f2723eaa8b2a1a6e50a62a911faca8f0b) (k 7 15 0x40cdb42c7f28687942a90db4851a858fe43d536d22e6da0690cc447cbf2cd892fe6fded1aa19032ccbf36e160cc8b2850f54f1c1664fa350fa1b12bd88daf9433f91f43d035491d36d3385ecc04b6d174bf36d1a27563858a728477614ad2fd539f2366da86af9638588b2850f54e2c54d17999732fe4227cdb45cfe36e1f27))) (k 7 14 0x17f4313e8b9fc99af6a1942a91f665c2c13eaf97e97c0c97d4d179989717e449969d28498aa6421d4852a497284ad27cfe32e1f2717e1068da19214cd0f9393f243595f61622c5fa349f10743243374c4a154cec90a2e2a46f126bf4dc4fb2c51a9c499024face1645d21107591037d5ac90a7e5d1068e9be7623e94c84bd27b178d88fa0c770c649afc4292a54902b36d92f5a4a34860687)))))))))
(br 142 (k 7 13 0x174312f55649c7f6aa25311aa55ce485a07190de1dc6b4592140d4e4c5214e5198b89c9ab0346e4a20c9320f216fa1c458c25390346e4a485be1210c4bd559aa894c539465225f089858ad938fe468412b5525a47513955a2522690a38da426f8891e5312a3394652273) (br 147 (br 57 (k 6 11 0x484519bc5f8ee659668b45c32cb345a2f1513edf08aaca4e966b2284f20c6ab2549d28d122fc9d224772549f28cb38c844c856546e7291) (br 52 (k 6 10 0x13e4b952630cc95a170320c4f95245acc3ed1f1951b35512165592b4a12244495a5994311166b79f6a3ce53a28298d662a91) (br 47 (k 6 12 0x2cc4e9664b9bca298431a2cdf1915946ac549dac84eb54752f418c7f194752fd564ec851222cdf8c94320d2b2ccfb2068d9bf6551e7291) (k 8 15 0x8b37c569464850f9289d2ae2e459bf5916651a874514332e2e94a82929bf3123627d91594a2ac26ac549dac8c4a17412827f13a390fb20cbf559aa4ed6447daa3ac45124dc832cd432672b3ed319c898afc37d069b8df5fd0c459bf1f1166face3291106495178196613b5913a89052aea4a18a433913a37c652241206bfa3e206bfa194622d6665881946bf206998c67704ec85123ca6245d219cbecb34892c928de50e2e6f933494df3ec9c9f69d272888f3a11d48cc546f9f68ca252255)))) (k 6 10 0x14512540ea2878596c62a22a81164bdb2d64584d58a8ea6926a5447590a2a27d9181c643aa2aa8a3339))))))))
(br 84
(br 132
(br 125
(br 144 (k 5 8 0x26c65c89658a1137514a489518af5b9746a5124c4cbb993685) (br 99 (k 6 10 0x8fa664c64e8ea52d52dc9ea4e98a3a94b7c2dcba26daa21ccb56c6c17c8726e368ea664f53f93a6339) (br 101 (k 4 6 0x51499a2a8d8ff532ea1aa72b9a7b49) (k 7 15 0x2e90aa1a8c51922df2dc2250232ab4b5a8e5b8a29469b10a214fec6a8a51a1c9988682188871a4c227f1f4748ecbc39ccd274088ea2b0357493cfc476a29fab65be5e99a166163e4ce2b49488b9a673f52662d509126cb36a9754e44ce7f1b40d5a46c5b23a59a448d9fdbecf))))
(br 143
(br 86 (k 5 8 0x1714c4184a14c4ba4bd43456f644a444e88940a6287) (br 106 (k 7 11 0x146a720c20445235463fa1e892cc2749529ee620ca72563228293b533b2765b9271946cee24f331fc5256e6d94424e826105b43caa4697a81449cc0ef794643ba74654a64218529989a4b9b7619752cb92a0552167e256925e97ca74491b52d0f0a3ac902a3cecee91) (br 166 (br 101 (k 4 7 0xbf242639469390c32a424497463926df) (k 6 15 0x21e9ea8f4e4f4a6188a150451b29122e8a331cce244a133c67c850b1b18f2f1434dd1b5f93a4ed0b63b7c6394eb7)) (br 46 (k 6 10 0x525894843ba7a5fa143b91b5fa8c1dcbf51cbc29e36a1adc5d54910ea65fa862fd4649b7c4497ecb) (k 7 15 0x40ec50f284a9a862ff26bfb2cb723adf27699cbc4851916d28d051294a7b1b05ed94678da8611d656f9195b9960bf32e425e9b751095654548d95652a250a17f1b17f431218da1463adc8c90adf224437517e524c2b2a2a515331fca3041145125ce5321205311128aa450b9d16e65851a1e9095148aca50c6cb74bcdf32d0b89)))))
(br 158 (k 6 10 0x11b2744bf134510a5e8bd3995e37c65d34ad34a842b4d25793629a50e8493a3b892b6a26118d2769a4cca32cca1428b3284210c46156d041a5a15058e55a533115a5b8ad97844ab63681) (br 140 (k 7 13 0x5ed46429fcec9886ac867650cad9fa3a9bc2cdb127a1a733327699a632f13726c6fafece6c53351499a8f21a1921244813ec6c4850a2cd43518815684dd0cb36ac0c50d96354cbb287d448814853b17) (br 161 (k 6 10 0x17f2154d3f17a9fc6d2f236ada66978a156e4f0323a94c2c99c5c17f51284b793a164ee2e26d6f87a5331) (k 8 15 0x37c6fafc93a7697ae2878bf8bb2c2d721166659ab1799a7697856a2f2f534d5818a6b2cb73561648430b0240a42bc9f49fa428b8be8198e53996a18dcdc51d338d91b85890c6e0645499c5d2943d2f40e6367065a4ca38d96645d3f99aa69da4e46d1749e0649d4b36d0398d6ca8a2a94893ccd3b16e9fa9b0b1214cefab5a8f1b13922637039bd548ba2a9ca5e81a1e22a4e68e998934ce164eea31b4bc46cd585abf172428ac0e6f49))))))
(br 148
(k 7 12 0x5068a90a2a5d11245682bc862455428ca15390fb8d89ec6dbe3ee2a879514846dd064e506768711543cc442d2f3edbe28220512bc9431d8da1e545211aafb28f419384fe169db7d1543e629b2561338ea6293b7df6465431f721233511b6a14ed278d9334c61eaf)
(br 152
(k 6 13 0x5453d9fa7293b7c97aae9cc5426cc72055b031396f96e13645dd563659aa1f69991681dd48ba07632bef20cb85a6e99a5e8fb7c45c3d03196fba8893a3e8ba66d54bcb732e2b21)
(br 144
(br 142 (k 7 12 0x5253308dc1c57e3737a394149e162e737554772fe6779107436f38d2065f8a1c6c812ad2b1498dcde8e41cfb4ae16237374ad0399a24b3966aa979a1a92998bd32cc77dd444e53783a5e5b996639ab15) (br 147 (k 6 11 0x21f434e41b63e7da8e67879244af99851c7e16df1663b92245536d509d639b68795eb72a226c9d2667dd458e87a2acb) (br 87 (k 5 15 0x43d0709b2fca58da5e87a0e7dd456d1073eea36356495b3c6a9f683c5533) (br 82 (br 172 (k 3 5 0x5442522483a7503) (br 177 (k 5 9 0x2dd8d2755108f9f6baa0a2e9994754517a2c6d03) (br 182 (k 4 5 0x10f44c7d331be9991751) (k 7 15 0x2f30b14d308874ec7caeaf26fd1c6fd44878c2a731b40d51a09168b8a4c7dbe99cec44aa21849d226ea224ba275192250b9523627775214429e48bbcb1a9f86137d5d22d33a88a332c5fb7d12214cb41d3b8b2565e5494e68b7728a8caea46d394cd072dd034eb1a4ed39216f381)))) (k 2 3 0x10b4552b)))))
(k 7 12 0x37d15282b8aa246cd5818b38aab2af0a2d048b1f4a09857110a8124636a52ca216ba9e89d18442a9b5d167394568222d5d15edf4cea2594434c35114a892371548c9c5444895e93ccccb27f0b6f8ad2564db56071d)))))
(br 80
(br 132
(br 77
(br 94 (k 6 9 0x174929243e8814686f308611f4419744aa31163f9061851a40ab47d90b43cc2b72529790f65a7232d433ee3642d0f5b954638e691) (br 72 (k 3 4 0x1210eea3214ad) (br 138 (k 4 9 0x4dc24b3a42a235d2068152493bed31) (k 6 15 0xf25690b3d594254842dd3749d3142cfb639164f9664862e818c715c22d255d2044491d4c692d6aba493349499b21b688c31cb340d1722e81485499b8ae902c728e7a5266341))))
(br 86 (k 6 13 0x659644e89d50cd72cc0c0fefb11a3fc7cb265b1c46acc50c838190b32d8e23567490ba448fe46a0440892a6212a2b5340d179388340cd732cfe63440d1515858890c4612051abd18e6195eb7) (br 158 (k 7 14 0x9390aa896121539a28dbc6a668798f1b26610ad736cfe63c445151a938fe24efb4ed0b6399e57986df0a1c3d330e6c785933938bd3fb2c8fa4e878409fccf8196608124a72928babd06146b1c9323e59b6ce631c6dc9d4361a8c4e6ba4cece9f96350d3f6b8a29471b4ec3fc9d0f4cca094db697b1f23e85a9db64f94530c999b69d906659cd8eb7) (br 68 (k 7 14 0x9f42d1724288a5e51c0c274cd408a690a94c6c99a7e94c45b68b93e32cdf5ec7c81a2e85951535118fd24485332457a4f85b8f642b6d1727cbd8fd0c47c2324285a9db64fa06234b75e8bd22c9f15597250a38197afb) (br 59 (k 8 15 0x81a2e8da17371b685acc40cbd92a92d710b519634e5be5bbec5e8909666da147db7d1a46c37a1ea33185ea8cdf3f8df858bd30c85a36418c37db1c1ccc38f9aedb5bdcc42dae59a929890b2ddf61b75f2072718e6dadc6fc2ee7bb127234b742e6e42d1daa89da4929988b336cbd8fea44c52f3ed2521ea393abe2451a28e163ec53c2dbe29cfb35c63b0c8f94edb5be5c599f63f88136cab11c5e9fd4623e7db7e1642cf61871f12a4fa4261cdcd73ec4a9b6612756f85) (k 8 15 0x2421fcfb42ccba9a7ebd22c5ea5485b1c46a16b307b2de3e0fe3dc7e362de16db10263c0c42daead9965991b4bc8d9470345c5ba3b0b9b90b22e85cde9245c9f2cccba186dace8ba06951039922e92a4e81af44f84165c866218e8d42c639fc3fb2c90a14379be3fa8c63addf61032f64ad756c5ea2ecb216b352455a53430a3468cb28e1627cc73f96efb0593922ecb20685a2f371214dca687d0c8ba174911a85a4e5b89fa1bec3a262cb35d672635b21749253432068b98e4f8d645d973724e85abe3f90b1fdbe1fd96428c75bbec5f6124e28cdf32cfe858c736d6e1fd0b2dc32ca33f96e85cdc87a0693a165bc96c385))))))
(br 148
(k 7 13 0x1153344353766db5270b38a99ad713549e2b310bd50d6e9a8b728db62368a99b413ed332e86dab2a2b0c83b34839f46de250a3ecc72871b2f30f1f7279c91b26e83d757924e63beec21436194e99b345b6368a8c266b5d278893b2bdbf21)
(br 152
(k 7 15 0x1493322073754e9248881cdcf3151039b89396f99638b7455562dcab50c1db8a9286ce4079b98e44d456b2349750df476e6baa4b511d515a48b9ccccf456720f351208c722b492a2a4a2b594e4694d8454e65e51510596869e48ace6c232e5721)
(br 156
(k 6 13 0x4d4b750ca51438da0ecd0db8d8ae55b5c8aa1b591b6819372cccb86861a1f5b5049bcce57272869aa4e23aa2c6d2f43d3b40d27a392510346cb79b9667da92774ad079990727695a6cb74d62b21)
(br 160
(k 6 15 0x11509a4ea2b2107f40ccd191496a2336168f93b8909dc4ea515103ace664289041d258d8851b4cd1ce6e215151b556335023353b2144de4668839bf59909a45662a5e4cd16e4da169d4564349)
(br 164
(br 144 (br 138 (k 4 6 0x585752daafaa25b9af11) (k 6 15 0x3340923cd146d33712093451b4a24093b35eea88a4b5113ba8a3a751aeaca764ecc2a2a3a5b5514747f26d9b792164d946659455b8b792a229d)) (k 6 10 0x5453f40d750fb9a936a896f150b1cad3f4ce2a2349b8da1ecd0af96f2b4f5338ad648d8ab14648c6e2ad7))
(br 172
(br 144 (br 52 (k 4 6 0x1fc4e9118aa1f0722a4493acb2f28a912df) (br 44 (k 6 10 0x3361a55902891074292249462334d71cc814490726d4441ea241ec7790a332d9a399ae48a7435e2315) (br 36 (k 5 11 0xee8fa4a83de43ba0e92d449d454494df3361a9b9026b93a55a0689) (br 28 (k 5 15 0x13750d0d26d0761525a88776156126d07bc9128a9e42f6a28a8bd44a4415e453ca74cd) (k 5 9 0x1025e934251031508a9d13b928f248a9a6689d2aca5428ab204ba89))))) (k 5 9 0x9b2bd3d09b32d439392743ca58fd44d72ba2769a15b27a8b3493a6715))
(br 168 (k 6 14 0x775849b50d2541c3ee6e8fa0f456544954a815c51d5b435d3b0ba83a4acd0fb86c771240a246b863b36f311) (br 144 (br 188 (k 6 15 0x6ba4e88902a55c535655811899ba8641e3e40ae3455b51d1354bdae66a4e575255867655543b6a3a890cdaeaaac0889b6a8a590df36a4a6693a18683b7cf269) (k 4 5 0x4752726a4ec2cc693a92a6b1f)) (k 2 2 0x33515))))))))))
(br 132
(br 64
(br 68 (br 94 (k 6 11 0x124928923135493899d063e8e8499089b474ad125619291d1f571485250c92149463752c3150cb3fa322944120c735b9363d) (br 86 (k 4 5 0x3d4546ba74cd232858cd3f91b03) (br 106 (k 4 8 0x28288924136a34ce0628d694cdb68ba1e9d) (br 102 (k 5 15 0x1614a490d4d494fe4aba842484ba2063dc94214e93e6da8c176426dadc8b8bacb) (k 7 14 0x4853a4f9b6a30fb90a2f2f13eb737c27642cb09b2748d90a2e819b71111f4bcb732c922a8a9c8503156237506592401064316343d14e338f65ba764213b1f29cbf6d826d615f99ea381c94529ae32c9d88a545d))))) (k 7 13 0xa32ca9b09b28cea9f0b09cd25519be26cab4284d9cdaa28c621aa51a6cbabd10b08551a4a3dc64214d63b90630a3475398a31d51137d3ea510316561444df2ce4a8c8a345cdb354e61ccf614685afd194fa7421575a89198a8585419ba3e98c54baa2a4d29246aa2612e93aad))
(br 60 (k 7 13 0xdb40d3328c5eca45e92a668bd36ce66a899c0d1736d3aaca525117a4592a47db64fa2f7111f8b89d8189d6dc448193e46db63286bb6d3a4a873342586e31b4a57b210ea8891211a3aa8c954e8ba2249d3d859b7c5d0fb42ceea35e87726c890ea348f69514657af5aa2b20e4956a8bd22cba9cd446ac549d05d255aa4ea255a91) (br 52 (k 7 15 0x2ad7a6d86daacd51ccfe61144569973343c2349b4e8fe5288d56c442f5294bd0a4a88d6681c93697a153a26c972949f254cd275961369d236222947727c8d255bf2115a8c86f974954445e93e4aa142d194d517a3b92aad44850cbdc6b7d111316389232912ad268ac926ad44447d7ad58a8ea1247b0894aab53a91) (br 48 (k 8 15 0x950b23b92a6da8c5f8d610b5fa8cee7d94ea5174529ec850b2b092ad514a4693a2948d2c8a54aab428d069ba3e20dae28cfa0a5b0a937b6444c5413fa1693839506a25d4e55a1bcdb1fca53b8ad31c730ba854daf45594a4885d6689d234a53362e2b529274d54a87b234a5254cd13aad0914e92ad58185b91a26741445715f5aa1164a9d2451907b2163ead865276869ca4a5197ea524acd6d86ada53343c912932106ac953961549a8925b095190dc42ba33c95752b4d54f6a3b91696349ba4a7fb0a43290a8c85332466e8fa7a3289ed8448ce4e66a944c6aba47d494f43a15b1f4dd3da8d057a89) (br 72 (br 86 (br 78 (k 2 2 0x1649b) (br 68 (k 5 8 0xa0af49545c0be419fd7aab040e4e85af48b2e92ad5) (k 7 15 0x85af45657b5122a9528a42d114bd395151b0f6ab11646a1693b562a59262515152ce345eb324a8acc54b24922a4a8bd2b8358fe41af49555a1427349174958a99405d9baf435accae1642c9758e0a4ca4d))) (k 8 14 0x11f50c4aa4285859224951d6321ac6520d1aa311b110b3a88ea27d12df0db398ae55a14558fb20c419f6ab1dc3b9f6a526e3612742df689465371dc17c8744a322247752c7cb36f9614dcfb2cc7da16770ee37a6d46bd23e0ef3747e2a07208a6c77a889f25d0b26e92a6d12194558f6392ca98985d2abac69d48fa6e47c8fc44fb42b4ac6a252ad507726c929ab21225461126ac8492235253544694a492c831936d54a92726c8d0fe220b21fb1c9f2cc956f87746489254f69d)) (k 8 14 0x1aa65a66bd2b45528e5b9b69d33416e49568aa4e99b691fc10b1b275b61fe2e12f4ea8e061b699a1e9d6a91740c596693714e99b5426c931b43c8da1f710f41fc93615e944116818ef1b528db3988b1166d9cd0a36c8b55a524a8a6add2f13710a8ccb29a0e54d28a3220a141085aaca321c91b254e8cb17365e3e5d59d9ba32852e2aca53611291087a289749bae2acc957b21039d445f4950f24b271b6b71169b1b63b93e8d4e9032ba55a549f5295b11))))))
(br 78 (k 5 11 0x1ecad37c1e48234a32295121bcc3519434dd1f6a9394555a4dd336fc9c2ca32568f6cd) (br 106 (k 4 6 0xa4ce463d44af1592bd49a8a5531) (k 7 15 0x27d128cc9c44d642cea287a42d74c4349038c81a52519454622fd3924a9ca5e99a3e83c66a210331ea3191368cd263646d513d9163cb34564d7a8a542ae2a81a1e49c578d98d594ac99a7dd444aeb298a729ba9315639151318a8c3492935146502ad)))))))))
  · exact (br 103
(br 84
(k 8 15 0x52c4da66a5c3c47c0c425392129cdad664ad0f1f7394d8914e49b51aaead2262569ca3ae109345cf646abc95a163da1c3da1709598b31dd56216872454642d13425362668fa3b094a416689cce13037db540ad8aa3a2b4af87a6cab89a9621ab352cab44e063449b45cad95cbc4751e4395e0ad9b8fa86aa67d98c849f668c4d3611d4790a87c4d034987721499a067b558912b44895a688fa50a1f130d189a928ca1a2466e9b47d471b)
(br 92
(k 7 14 0x4cd2152d0310b3ee121864242d274e9213850b42c9426e8fb0d1e85a067d8d6578908f2752269113948526854d84d586245269b2bcf71b0fb81a368791346c23d0f61c0cfb4e8428eb3948895c0d1b1179a936fb9089b84c4420c9b3ee7263565488833ed0b21e9b4e91308dafbed0b2167da6e12ad)
(br 112
(br 87 (k 5 9 0x93acc889664d9572b0f613ad51ec854e52f95c0c4ad371b) (br 97 (k 5 9 0x284508d2851424789e9a3133588ec6d0f4da8c122979063391f114e942b3) (k 6 15 0x4d90649d0344c46479958679c906d54bc81a168f59a744e93692a7c212aca92916aa2259b441e5aa207394291ea10a12549d899130f6a5c0d0b59a8c51889a0685a8d2523d66a5)))
(br 104 (br 138 (k 6 11 0xd523c5ac57d1d113688f25cc2ad08756a046a9f48511b84a324dd0ba484d9464fc25492bdaa91232a4a2295) (br 144 (k 5 10 0x28d1b2e8ea6aa4494922851568d1569511e5190aa5) (br 66 (k 3 5 0x93c943cab2a0a5345) (k 7 15 0x25e939ab512a26ac3c8cc6c3547120ca35593e5796631a29f27a8a449b25c9f568fa1464d93ead4086a946ab27cb30971840dba897a284a1890349c9713522ad4684dab421681d453d92aaea34bc5191f1b4454a51448aaf2522681cbd1b09b568cf111f685a3d4309)))) (br 132 (k 8 15 0xa34448f059525992eab420c9b5693e57b5442d5a42cfb4d89b3ed5e4faf43b8b32ad5aa521644d0b4d84890e9b42c4d9fc8d568ad19e2226cfb13641ab4858fe46af51ea10b3a17151850f568ad6a94a0de43ab53a3a81fe4e3ed3646a16ad509a413aad2c85d3689b908ab23447e3685a078523647c8542711462755a2b5aa5e94a22c529c47f26d0b509e452846d594da8d7a2064753c5d5684dab4752749f6a855a8c8f2164394a4dab54281) (k 7 14 0x9b95a0685b551b23c4da16a30ba52922988914c47213948c9d6d57c7f2c92744d319487f56531a484ea2a26f214e523271236d57cd2149a8a448512b93a3687ce493c84f210346d2294c9d1340c44a8a3719))))))
(br 133
(br 58
(br 132 (br 86 (k 5 12 0x9740c23c7f4fd0f2eb226593e9b0964c9a48192e128f250a944d946b9) (k 7 15 0x32c5293a509555c50f65acc55a8c4c8ba28e87aaa3792699274d159b5424e3e4d91f9fc6c3ca62188e243c558fe550b2908948dc54311e44da4a8d9b54226c9f4e9aa1fc7d116558fea523571255a2b70529424f93a48a3e4a1cd272de9a1849d2453249d03518bdcdd1f8dae4689374fc41194d14f53e55d1f246c62ca70d845c9945cb453da388ba7e81cf49ed863a32e1ec1)) (k 7 13 0x10a348fa99254ad46c46d323ca2a2adaa91129509251e523210f2948ad51c8e9b64cc553389869166328b347a6522c104e8f2a4a42d5495660914ad3292acc9d28d82e11415d4d193aae9fa6670a523861e8d860d35570f24ece16093b2546e42b9))
(br 78
(k 7 14 0x11909190a3687ae45ca94264a9608b34857294c9c24533609728cc4c929aa496e2b1aca2acb71325596e4732d5a2fcb312544d1f489365cd94ada389ea26b39f68fb04b71824cac2cb2ba54e4e4ba072515a2f8a51f597574f91b197251671f87c24609468dac665aaa3044f1bc7f47ccb958a34fa1ee1)
(br 53
(br 96 (br 112 (k 4 7 0x25c59a452b2e50f19624d7e5ca7c42922ab) (k 7 15 0x43cad21287a560ba65ace3a49a1c23f1d5c6122071d93a56730972b61281a364644797a4a92e5594259c26ca26f0912584a6e95d9479d089bc24d1484848b3314ad198a86897f59466a2910e6819424b96611e48a7d4621d26b92529392923d15bf89f11ead13e2ed1e12244ad4a55152d454763f13)) (br 92 (k 5 8 0x4f946878bf4de3656c244263623cad92a443089a94a3721) (br 112 (k 4 8 0x11f4fcb327c55a84a51094854642a36659aabf) (k 7 15 0xd35922b4917b5293627c5f966a59288f956bd6a88de442ce077b32289a63155684fa1eb728d1b21eb9b2c12a8a8a88136ab5430912546e13290a58d9664555b190b72cc9fa1ea393ea5236369aa8d21e95081c9546479aa9113f93887b7a06ad848ad3c90a1424890a3cd445b97e6114a508f242de5299084890a50b54cb46e2ad1))))
(br 48
(k 7 13 0x26cfb164db32d2b12146ec64398c49df69597e6d956658c7330cb304b78aa662b49184c4ca8a7e548ab60a12489cc15a8eacf1b495366d97e95c0c5b90e39a6e2671d2672b15260c3d9626e8fc741963f0f47887aa4ab2dd3f21e33a3d3624a6aa457e4ac6f244bf4262693)
(br 43
(k 6 11 0x26e4e39a575317e93865af6ad24613134cc95c0c0a525a56bf1bf1624492cad0fcf8e62442f4ac6743d365bcbf4262693)
(br 38
(k 6 10 0x9f36c56b2c558cb46ec66313e489cc7da565f9973328a16e9f19c93ab6129996b2dcd58ac4c262ad27d365fa57031326a8d532d6655884a856e46d721cd8224448c562693)
(br 33
(k 7 11 0x21c5936c6f27c32d1bb198c3051548a564f9cc4ae4e39b67331aa5b9962453630516998a92fcad354b78ac4c4752524aad27d365fa566dc0c43d963048f1dcbf4389145448a564faa53646c8da1ecb26cbf4aec62dc4f9230917e8acce2693)
(br 28 (k 7 13 0x10304394afb39936898bf81c7460a428aa072b0ab6aa366091b8aa4440d5614298a570344d361371546c634cd96ad2c64d8bf4dc3992f0917f3317f030e64d97f154863a13d848faaea4a39c7e1e43d2118315958bf17e9b2cd2223cbf4262693) (br 23 (k 7 11 0x632dc89aac609566a9cc708e189a662995344cab4392b39b2c958ad4949f4acbf8186642515898e69b10f65881c752b1670f4389f97e87c6c5fb544f97ecb13eb74d8cb47d2b20695a1f3d4a6c6544b71252dd3e48c262693) (br 18 (br 73 (br 137 (k 3 4 0x1829f2444f97f15) (br 72 (k 4 5 0xbf1526aa6cb317e5998315) (k 6 15 0x328da4b548fa4291a5297260c74166a915479214c11f4b92963a4552ba39645c89ec249949473479965991b495370f1825299c26d525b972929829f))) (k 6 13 0x12146c4c94a3793e7d9b6658b927cc7532565f9b66595631ccc60a5232cb72b46724612998958cecb5acad15ad52de2b131229593e9f8aa730ad27d365fa5703)) (br 13 (k 6 9 0xcb26cb198c90a2a730e63eccb46ec73309f2b4918492794a662d699b2cb7354bf8ac4c495365fa5703) (k 8 15 0x4f972a3a3a56b054540c3063a56c6c40c46d524ba06938e89b29ac4ac292a4d3e2a52740d5b0943c47ade87899a3cbf1333387a2c8a9304bf2ad224cd0344d19569fd0f6a913326bdb2c732dd0313248a4ec21f647b04ad35439add0309f6591e4da4eae23a48a4cc110328e3a48b844dd3384a8a9dd2456a77198dc545c91d84a424852626d3b0ad89c2456a1a8ec9d21ab893466364250f92ca42b49f4ad362b59619690a37633188f0f6fb2accb998fb2ac9b23a1eb2ce6545290c12dd3e56923094cc565474d56b6596e399b64dc56261aa9b2fd2b8185096e92c248ec6c60c3c68aba9289184a668191d8da1f5121287a4a8dca52611))))))))))))
(br 78
(br 138
(br 112 (br 140 (k 5 10 0x46c41a076155c2dcfa6591e598c1265073913548672bfae2910d6618fa59a3f2b23e9f) (k 7 15 0x51c32e668dce49f27a5549143c7f8de5bce65e54433ce4918d884d1c69236832449f43e4e1825b96124ce4a99ac4c40ccb08a36a8a54c6d130f44b9c8994253346e8e24339624994893f370b31a4499cb12306b21f591285522c238acc7d4ccac27e124c90f27d531f)) (br 96 (k 6 11 0x244fb1164c8994e5227dc4c5690e21ebe554832b54793a322b3274648d4896f0913daa94f4dd3d9c91347e1e4a4594e4999584e4d335568ad8cb0c56acea7854cd529898a925f098fa32ff) (br 84 (br 144 (k 2 3 0xd52dccb) (br 140 (k 5 10 0x4f95a9c86341136510592b47da098481059ce49f2b612acd452b) (k 6 15 0x171a2991b2aba2fef2c2c4c89d54576af4f25e7d8ad5e63795525372269dcad591aa44d4f4de72288b72b4993548fa7b91388c8af3b95954914471a889f408cb2b54309))) (k 7 15 0x1fe91564acabd270ea2dd85524599c95a0f68d26d2748927348952b5391b48d244e30912215a6aaca9127e12812b22b61329095b0c95abd27509032115b192a2b09194bd222ca18a9e65d1e824f856ac2b2c6ccbaa96195a1e544b710916445c2a93199c871205614665230caf1c4b749e2299))))
(br 143
(br 132 (br 79 (k 5 9 0x13344ca896edb15afb1139392f250ca2097e56e4c41946499b7892267d9b77f12e939275697f11) (k 7 15 0x5ba4e54923552fd192b50f07d43c87244ee49ca9b9a7a11d7e4ce336524e8796e54aa24885b952772aa87cf4bf239478ce445c8fa879228c89315aa344d0f36c8f7b1272de269d85fc9ca92ddb6535117dd3c608874186921d5a87b2c2ab3330d1346d7141a8e48a1ee1)) (br 135 (k 5 8 0x4945c95321099245864394a575215cc4446d863ba26e1) (br 144 (k 6 14 0x1192a4185176d92b7d966b912b27d728890248a94322ab234c12e5063192632e36458cb22d668bb840bd2249cb795a32c3) (br 153 (k 5 10 0x1271355e4ad4964f11545490918db84888e14ee3719) (k 7 15 0xe14a48cc6ca0a322e5c23850a548bfa6a30e574126b114a5191c28cdd64ec108e6593e2571b94ab230c959865cd55a0c9e22a4861c6e335d088a44a54c8f250a925491b7091b5665218656c6e335112760972a484aeb26ac9e2270d2ca694d8ca522e456922c1545491463e9225297261c6461b863745186889c230cb31672b252db3ee4f3f)))))
(br 148
(br 144 (k 5 13 0x29eaa9524e4776099688bed494bd1b43c7d9530d2367da2240959514876095230d11307132b) (k 8 15 0x18254972445b69ac4c2e62254c353b0ad89c645ca6a86bec555474ad652269d93d9392b9ace4aea82b886238da4b8a6aa4d1572575518c849946ff24a379327dae447b0d8215e93ae6a9a26fb1bc409f43e90e57a64379329354c6c2235d4d6268c9132bd3b24aa48a1556565fbfcc38dccca882349bb89c460cff26d2b9ca8495a4b1126a1c6c36925638d1572186459331332c4d5732526aa296f2b6087d1b665a5ea4ccd530f2a68d88359cad26ca9a6693a7f4f2373d355110a0a8ea1ae902b8d85f62cc931524b93d1debab723454a6caeb3225e8893783666f7a515553d2f332ab93f47506bac28b0ce54755d41a9c9c54f224bf0ab0d46261fc3ed3baeae240a7eb71029b1023daaeb8d464a2a6fb32cc34ec7dccd3f4bcaea229fc9e6f09))
(br 163
(k 7 15 0x1732aa32e9e4670b1318b88a332b36cfb272a8a9228cc12e53b32e3219713889c31b24e3ecdb49e27091393856789913a7a5e88a6ea4a5617b599ec8f4ed2b55e33030a7cae4e8dc8489a12b3aaaa799653d55708cb88a930f172a492b46dc244ca0ace2cc6e323062223288a65413ee0649d374bd110e19b97f1b13953c9f93a322375d704a968dc2a9c4c8991e8db6c54bee12424c14461f3d)
(br 168
(br 134 (k 0 0 0x0) (k 8 15 0x49cc24be221b4e22731b44d0f15aaea7f27494aea35422649f40c24143394ed552b6364fa1e13f034fe4ea913e05952a6673192b2a2b044e49f4fe4e9a93955622142418963d9fe33ce636e112230c56882af29487d24c2a9244cfe4a95393a46122129140891186488823b95b0950887abc55295522945254a579224193e56a64812a632245192a6422651910f486b2b48924ca32c3222a79f6ff6094f6454924e8dcf5c333))
(br 173
(br 132 (br 158 (k 5 15 0x16b36c8757495609025c8813fd43270879a4b960902a922e97d7d4113e9cc6459e72aa93ee1) (k 4 7 0x87d7c4e606a9a2f273844fa7319)) (k 7 14 0x4e5491394ae36e113e9fa7319272b59aaab860cd64a8b93557ca98da925c52b12f2fe271b8c895a6e65c6dc33326630c4f5722593dc0c948746d8213592b0522b09174f537435c25653d435618cc9c99933b893624a4cae48760922b09c30f))
(br 178
(k 7 14 0x566568c93f5d52d695148ca22608959ff1b70ab3394fc3044ae268db8672b0a828cc9c938b359cfb9c98b59cfb58d3e22e9fc9eab090c184a230f1119388ba9ea9c9e1226e32c61cdcfb9cc9d4142582196b3a92a79f7093055246d274950f44509af92b12b60a72a2c0c59d454ae269dc6c32e73098c945257395549ba9e132b31ac7d95aab032271b22709256aaa92a7c3dc333)
(br 183
(k 7 13 0x23292881294db93a6b1321289a228bbec56ac73b52c8c8ad24e8ca23635561227d55aea8b0343c899f67f884c4d1153c84a23252a7194dcfb9387757c53e6e4e64a8cc9d2f45e42245192828ca6aa4aeaa2ab44956b84a6aa4a4270d560632ce117254a1270c4e1f33)
(br 188
(br 153 (br 135 (k 4 7 0x14f384608fa50a12ac865425c313) (br 86 (k 4 6 0x272acad31116e54c2519) (k 7 15 0x53d13524fb0b930d821dd42a08c390a32494ab9ff1353ccb3ed064953753c3487260a233d464e125ce444d17465251f71b2930924b219c99c1723ea86722e4ff608c2a93398493770927a7a424e4c15f9d49c88bce4e1a291384a4a90a33712266d927659217d91945d21b1a7caca824bcee42521a79094857f55))) (k 6 11 0x84d54ad25f635a54b5146d9fe7da969291144ccb97ce48498254b128ca6a2269bce5c31b07f84ab24fac640d5a2b6322c6c163682206c1584e12bf5d65e732712546e12a4a230f))
(br 193 (k 7 15 0x1395a54925e8bc251140d212575f2563fe9e89b844e5639b8b75ac5ae438595c9c53d679c8b95693e444cb46e5719256b3aaa708939c339a7a1288c3c14247a6ee18da8246d821825bce5595062626c9ca56e10b3ce5c31b306221673920c9f8c8b1c0cbdb1270c6c97c4c5995b1727d19848e127295acc8f2578b3ee4e5c5613050929f1187cf50d) (br 153 (br 135 (k 6 12 0x5c44ad72256a7ae64a2e62653dfec12262e6569129e89c2448d24116849b725a79270eeb7959971107d62e564ad09aa8b3ce5094ad11a7a92e1) (br 132 (k 6 10 0x4bd17196a79535f1fe89adc5cd775ae064dd4fa984fb173d58cc0a83558ba4327226e11224f94954cb359e7319) (k 8 15 0x9a892dc4a14f672b9524516269dc6489abe7fc449599689b844bcc325eb9898489355cb064a2571370917166c5cae325cc9ad3d194953788c9c938b8a22b908528d72a19c93226b39a0a9244d37167286226acad1770859a5655a77398c919549170912e4ff9cc9c2e5134ae72accd493d043ed72a913e88a2ee117e4f91f19608b913b9ca57195368b0313927d559393b14f32e732792a5ea4a322be54e4f4f1bc7f27cb5aae5babc65afd3f95a368b854cd460953274edf721))) (k 7 15 0x93ce57f5c5554ac89c3c21e9c9967fa8612a0959426228c90209f43e125ca73272dd35465825754b5a5454fd394251b709ac899f617e7da0caa9f7131c2c38d8426aacbb5f13212318b36330ca5a3cfb9385c986591ac8f284fb819fc2a4899ff1b9ca9246dc2256aad754b4fc8dce6228c93e1b63fd42b39673927d55848c129e4c983114261e93))))))))))))
(br 73
(br 138
(br 96 (k 7 12 0xad8ff99acc87b2c52cab2fe06619974f099236a26255143d5230d5d5b96754d5d70846923392a66b131334a51d4d62632cc31ed5b52e5e8b91d51d392a459246373704ca131336daa4ce5e889555fd472a6371f26a2dd35284919c8af15e5ba6a3fb0c87948b20755995ee1284b74c859abc59b85532b035966af30e561c48d28c772cd22584cb4f8992167319) (br 104 (br 72 (k 4 9 0x12b206d528c9aa3aaaa928f936959551666f1b) (br 76 (k 5 9 0x1d4590ea2ccac988e6a4a52a89512cc74830ce95906a9) (k 6 15 0x23b09464711a432d1b958b21b459b3a59114652563a236d51149541aa49f0c2349d428cc27d0d24f94627d52852045b911369aa13e5d25552a1))) (br 80 (k 6 11 0x1322cd1b34b84554a440d13558cb5989ba3f1b44d6f094842de129098451a448d96e388711a45ba565d26295a424523672235aaa9) (k 7 15 0x26caf1c238a1e42acca34a4368ce958fa4190b19326bf93336cf6425211dc9bb5887c4d3347899a2e8fab91352c84c0d2b979465d44cd4489c25964acaf5b9474dd555253d27ae147d2b1459c92295c65298daa465aae5196e4752b8da5511))))
(br 148 (br 144 (k 4 6 0xc12a461c6c61a131f43537) (k 8 15 0x146d14748d43c34636abae4b6aa22e43bb0caf958cba38c32acaf2ba4bc4d06544b78e897caca346ccb5b42be4a45a369994f61a8b3518657d441324bcad356195eb787b04285692dc7f95e5ca3ad15455d13657a64579fe65cce36a9135444a11853f15f42c6d726a89ac4ccb28b2b4f45baa22e5459ac3d824cd1b264aaa3b4154ce425c9ca6d511966a8a15448d9caa44d8d12659655ade261b7133fe6621eb3aaeaaa8e2a4b754599506724bc4cbf0c19c92f2507ac992e2e4d154c7e3709)) (br 158 (k 7 12 0x28e95b04a943c87a8e8eac6554a3c3e37091c2508da1c3395551d4ad824bd2b45d1954a8a10a4ba56aaa3ac11c27fce4aaaa636305512725c997315242bd83118791322e8d9fe81c7481a269f0b7a6a37552368ba267fce446d525bc3e1333) (br 153 (br 135 (k 6 13 0x11332d1f1395453142626399fe771095c93154994899fe263132cc61c7ee7a91118fa3a52c8b36ccb928b9426274f109599968f8c12950989e149a8acd3c5cd7c695733538672ae935a293946d532b) (k 8 15 0x1423e93eaaa3a39b2c30952db1166db0c27d9627d47689b7131524be33171392a5666d97eff2d28c9421226356595c668a535794dc1d572b2ad2bcd05511864891f95c65822bd4530c18335465512865f13474ff9c95551d1d16789ce48fa26978493747d2b25e8fc4caf3fd531b09ac9519598478fe9ac951945eb60eeff1ac3ba9e8caaca788f8cb6e262bf395554727e6e2944451da88fe9aa32ab56c6b5f9192329ab05452a657031569b97e52cab36ccb1969f8f83551130c7c75959632bc95b0caaaa31d8d9374651f32e2f21)) (k 6 10 0x304e12a55152460c448c848c668a16f413844cd451960895b45531b052b0db6184709d65610670b0e372115198a8292a1e4fc972a4ae952c9a45470a9384cb9bd8d0f8d93f495b709)))))
(br 138
(br 53
(k 8 15 0x12160459948d24445d1c6122230921339164da4e509488e148498b028eca45942a841ccc31b49248a54164696890aad06acc421d424b9045524f1d1c81d9ab2713ea3adc8fb86125748d48535384d21cce12c85b9c2a8dc47da5721165359cb0417b137399b9492050e38c255a4dc875e88f8ca42256c332cab27c6d9f655abc61add822acb72bd2715a479965bc24425564590965b0465c85420e2328d240ab4851f44d95a9510e95a1290a92a115a6a9822ac818da45a22545ba85c27f)
(br 48
(br 63 (br 86 (k 5 8 0x245f68315e8b0714dd22ab0d231b2c9f922445324097a9b09523d828c8949d46968922c3) (k 7 15 0x2ad1a389324bb0481232952444890a4ab449b13290af40ce3b9748d1b4954c91b4789923e5e20c4abed8220c41a3daa474834ac6765aa43452b2a53521d564593649c9b2a596a10fa36c63579c2398632bc7320c8b3ec3eb6e2626586b7)) (br 112 (k 3 5 0x51b04af26cd1) (br 104 (k 5 11 0x25284adc7113626e6e38ab44256e389f4812141f6522ca12a10ad84b0491) (br 144 (k 3 4 0x1359ca52a1) (br 72 (k 0 0 0x0) (k 6 15 0x81996a10da2c85bde4468ee3e92b372224521d42254595c4e26ac248115a5588e95ab8c25114c51a1032731881165892aa723893162471165794e6a2264496257928f092e3395ba6ac1))))))
(br 43
(br 58 (k 7 13 0xb32bcab4a40fe708d299204da2a90a3551b48b44619564456622838a3b092a855a650a48a8426c69165a2208a2388990c50221e22508d14e50aad189a88b720662a0a221b71f53ccb2669d8ad4764efb2831316eafcc6121c35513baac26f25c470965214d67208e50a631313989accbf2366aa229cbee52c1) (k 7 15 0x2f42dcd55487f9c261c6d3f428aa30d828331e2a46d216f29090f1d2264187d5fa3e6199c44c7349cff21d5222d42590bc8b6d121d325e9023d1325e95e50a4243a44658ab22c439f62da6e263185b41a6624586ad))
(br 38
(k 8 15 0x344424aaa102bd322ca85c2265a28523468a4498b126892288840d549151d7124f314761226446c24699485092234dc45948672c11a2288e240a22205420c8626090aad09b21c852fcaf27da28489927c816084797ec1468559324bb049f488389b425c9b3693ed120440a6a8c9a29121446902c15696110e38a4455484c15e8b71cc4244f5b9825690ecb033419962649e43aac579561050639a6c55c0d427f)
(br 33
(k 8 15 0xaf709026d245290b73846916497a928da4532d125234a124a48f20c8136909354692bc3232c624e50948a848e95d614d18489221c8d34869485359c8b248870c2502575174ac574815995e51b84b723532c10da0d228a6c84add35688e24094242582ad1f66584dc6c8db2c4dbec98a4f2b2bc65dcd063184dc6c4dd3f579fefb236dba98849b67dc9c2dd117d97e8b9b6af0337d9b6ff998709fe3eb2c5b9cc83087549422b53e2457a5797e9b07d5495e5bb6e262a4e12847db5495cbc7b23c1bd525f97a50c6d1103f644fb4d8c63d956ad8182f91ead17a4b9dc9b1f5867f)
(br 28
(br 63 (br 86 (k 5 7 0xfb132ab1ec2646343b2c2841dd18a92471242a6c23d824c95121d22c3) (br 80 (k 4 9 0x16e4cbec70a5648a722449e43aac95b2c9b) (k 7 15 0x20c4f52b54a428ca22db1063db0433b2c4ad82c3106318e63d996bf0991a48121d5261a6c84a426083eb6c9b32d52bd046a0c752de914868e1c248aa4c12f672264bd95aac6d8e636d5d4ae2626586b7))) (k 7 15 0x212508da48a345518c8ec9d3515eb73842a92230d3911a692449960969708c12ac60ab6135b056c2532508af1a4912be5bc2582254a17085524448c245bd25a290d1c575214e57b608851554248895204ad1a2992429ca847d5b9694264e9a895244a170ccc70a22488ad848d2a4ad31f))
(br 23
(br 63 (br 97 (k 4 7 0x244c12acbd26c1a5a24cab4b7) (k 7 15 0x46c9f4ac26abf8984cc4d0644e564ae06ab1134ac3f559cca9a2613e8314c5b57a4e438ab39bec2bd737d956a5a563ec81244bdc244cb44e18986ac24d145cfb8185539a6c0be5b0ec8712c5326e2614ee63191947d2b3ed064ace644c849ce66cb17a213412529cd442de13312371954a424091b485228893318c8488f4c9f71320d82db)) (k 7 13 0x852449f4a4af2ac204da428aa48b4432d665b95e24288ca419384590e3092a89ca65214a50a42522a11095090226469165a2344920d2d14e50aad088aba8d2dc5998651902e124532264714d4e134851b84b2166721b68bc9cb723665b8612c1))
(br 63
(br 97 (k 5 8 0x48a543ea64ab26c4b932b708d23d82214c123cd226e439b5194c837a6b3748ab41a55a4d932bd) (br 129 (k 6 12 0x1374848c8bf1ec8f2f4a1848d5a8ce4137099cab44c5365ee265fa572f1f69597f112a6c189b1dc8eafd2b3ed563185e9c58f5e45b41847a6cfb3d9b71b) (br 137 (br 109 (k 5 9 0xa8a62a91515491a4a82cce57b0920427ce67f89f5790ec123291) (br 77 (k 4 6 0x4cb443e91f190ba40ab2a3c24a8a125f916e1) (k 6 15 0x1f4578fa2b4c65f132bf0a9304ad2548768a661a4874c91b154fa10ead27d3384b2c8e9229595e4f9cc3b96e2dcbf2b5968b10a4c8993889922a0c4a4d1b38ab2bcd1156a9a98d14cd29aea6afb))) (br 153 (k 5 10 0x16f114d55e4e57555dfe3564efb1f61563d8e2fb7faef1b0fa47a42db109938e6cb) (k 6 15 0x5795260bec54b2cdb08ec6d2145d277d97e3ee3e4651f3ed276587116d2195890aa491305b62571b32cdbb9a0c23243a6f1b65854c5b7f922837d9b6632562aca92bdf673)))))
(br 143 (k 6 15 0x38b4531236e14448892208d8d9c265d549f47547609a2245aa2dc71234c156c24245a3690555ba6b49) (k 7 13 0x154b71396190e48b0446c24174ff4d5824d9a24f9422656ee11c2948e22126d214915092a166c78e19ba647125491688d112485568e124e5b9c3092e21c4b29ace44ad5f2960a43471314e55d60922908428aad12849cb05215b9694bd1148497ca509939114e44c85234de49e92a9cda509709134ad3d5266b33))))))))))
(br 144 (k 5 9 0x24a88bec5590f1b10939a4e43b6c27dc243b2c305565e972222915c5191e4b94ad4ac3) (br 132 (k 7 15 0x2c67fa4e4f5537da0c3ed066b14c7307360cad7d9ec46ea68b16f2a5f63ed1639a4f33093d4cb7575175584faad7b398a9af72745c4c4f5192fcab5c5064cd194f8899a487569675263acb16e236915292f8e8af96ea8a276f2a72756b0c246aa4f5194f95318cc393f135ce8e30e3adb) (k 6 13 0x237191727098644c8346d2b36cfb15ac393b046a92b36e9a44ce18daa454e9a36c70a0c68c4cc38dd146d9f649c8729456b0ce18dcfc3c8b9385196095215a958e1465518eb0436e9aa95164f33))))))))
  · exact (br 129
(br 133
(br 95
(k 7 15 0x464692644915c6523d372869e8485234319d56479aa8dc741537d8ecec122b34c656bf9218ec9cbf931b193d4663a1b5335689dc95374c5230912620cb324c47a2d3e46489264935897b56b5c4c9224e952478914f94e2565b2b49129d2127c9d498c3ade9fd0c8f46d5609d90d0c49a3d1b27ae4246120eab98e8b9569312e6e2a3)
(br 107
(k 7 12 0x17250a7c47b3e1fabe2fa1e45c6f274994fa0c0812748923eaead2853e8b21e06f0945c6f172530e68f2ae50a2d3e931261bc93a7afe45c39a4d3e55c3725cf64c61e2ae158f69f23d0f46d16a7121378be485691b53e17293a446d486be1255ccc61eb3)
(br 109 (k 4 7 0x9f24c84a628f25c5f1ad37) (br 85 (br 71 (k 6 15 0x2fe24a8ba2b094853d4c4e1b883ad3ca72ce3a2c6c68133e2669b9aaa6a44b9a7858d0d3bb1a4f470672fac60851d69f1d2b53743a4d35) (k 7 15 0xbd3c2b0fd1b27a9c27e1fa36a727a5629e4f33a0c50ca1a4d3551c3f1ed9327accab85642535a1a36256b1d0c830fc670ce53d5e9e5f13f46d31539679f06705d6650d4f8f1c253dfc1634d547a193e9e9bdbc458a1916834dc35962b32863587e458f6a74081ae1248972a71168314eb32ea6a9f)) (br 81 (k 6 10 0x23aa3d3d3f2629ec3c29f099284cab284d84b99891d2c2c9a9b478cacc6a972268ae4e96228f4f5fd3f43d4f432e2568b946e8f37) (br 79 (k 6 11 0x102870dc1591e73172478a9a6f4323ce6931267b13a4266e8b23249826502915ec84c850fb09279b890c249149d3a0ea910913a9cc9d13a1fa5d72b3) (br 89 (k 6 12 0x16911eb93842c2e1424b98ca2a93d1c498911bec26a9215cc74a3a825ca865ad432864fa7b1ebf85ca86911b45ccce7e5853737cac48ab423d225863a6a93a2f29e8ea92cc5730f) (br 69 (k 3 4 0x3851d23d0f) (k 6 15 0x23c4e90f5c88747a364f06f23d0f4385b46cbe930b946c9e0abae5a7a7aa69b8ae8d93d262e61e3721e4791b49a5c4993f46e3a2e53717e567321e7b)))))))))
(br 138
(br 140 (k 7 15 0x2b6a326270ccca897a9aa45211794c672b1a8e62dae4dd7d95d5cb19574ed3f4d5219ca578915730e76c5ab66da577f26a908bdb5d2babdd46b9474fd994cd539ca576b1359b86bcde8263557a38b359e7e5fcd758d4744cc5d5e622f5359c8aea455795a436102c9525ea8ce19ca5629e579c3394f5594ae664ccd190b54a386bcde829fa7a28eb1aaed75e66a1c2a326a919ca571b) (br 112 (k 7 15 0x23697a8c6bd5c9cccc27c7b4ed4e558914e586266489ec3b1ad8b56cab4ed664ed1b6bcdc539865995e4f8d64990a26e952053222f71486722ae55ac29c89555d32a7ac87fa9d372ccab24d53312364e8831268f558a327d096b8914cd6713171115214d6724484f95eab112d5ac9594c5532b) (k 7 15 0x26697a3b0926e9eaab3926f21098ab2952b2452ce81576123ca42449636d2724e5214c579564e3511179ba8289a560e289bc8b094f3144d2bac85192299c4d599ccd44e469345318985f956cb9133eef65b14e44894aba5e5aef6cbabf3328e12345312724f95b377f9394c56d26f213550f46d5ea9)))
(br 88
(br 163 (k 7 14 0x58c8ca2287d3c8ca1e8dcec276adc653d59a567dc9c265664cc9197a1f1311143c23d3122d222ac6566ff07d932b3489fe224aaa31fe5492b3fd0f70a9c24c89a6e8b4792a9589998447a3695a2c6f4192b46d4eaf0d220483538de4c91146d2b7d92149835a6566d7) (br 153 (k 6 13 0x464e13fc691a948b02989c253d5b3eea6385aa22693243119b92f49d117fce4618e130cb5abd56408e16a9579b9257fcac604e19ca624c4c390a564e53192a2f71122a89c23fe630f) (br 173 (k 5 9 0x1274c453b848d91ec31255042f67319489415e4a9c0ada54d0f535359891b4d5c351) (br 178 (k 5 10 0x49c93ce53b8ca444de32939f692cc44c6336d3842de539bd7d24dc28896998adb3d) (br 183 (k 6 11 0x2228cb5d71119b4ab56343c7f95e709254448926299237196b919569212a6e212b194d4bca6254a3321b18e1264892a61f51) (br 188 (k 6 11 0x1194844e6a6b094d4d52f49d251af211ff0fa8cc493a1e4dd319086f2369314f359eb849ca6287a2269) (br 193 (k 5 10 0x50531147192051114e56a22449314467224d114c82ce726ba76915b5318c95351) (k 7 15 0x7fa6b3914641966d743c4c5468787db5cad5c435543519c298ce498a870fa89194e4619f64b2a298c445991661bfc81cb82771923522c0ada98d44379fee1c69ac2366d16ece4594692a1e11b8c91a40a429aa44a6a6b313856d11948adb111312667254e06a293053d3b48ada4ed4d98d46324666a70952a7))))))))
(br 83
(br 153
(br 140 (k 5 9 0x4ecaf53d5129f3927cb5a76abd1c4c4b35c93a9bcac3447727ca9204b35c9571d) (br 84 (k 4 7 0x27d727fc7490cac2765697c3ca1a6f17) (br 154 (k 4 9 0x2a74f43d579ca23253849ca225664b2b) (k 7 15 0x1cd772574f156ada5e95a3a87946ff2bc9caea4a8af90a7a4f54315f2195a5e849378b890ae63a2548154c9d87b845be125792543d417f91743dc37b23a97a56384895e642878894f4ab6d1fe90a3a5792126539474ff43dc351))))
(br 168 (k 5 10 0x4753b23297a1f312bcc34d4a9384908d74749fbfc8dabe324852f4451b9b9f747) (br 173 (k 6 9 0x29e7fc648c9532b1ff1d43d1b2764ecc38c94f4c53b2e55226f575a48ea8dc2237699a8a94461f3d) (br 178 (k 6 12 0x14f4dd3b46cae93b8daae4ed2b22c1f470afa38ac46d2b8c919555374ad2fbda1e2d3431594e6877b43e7a635b42e5472d91d2bd473694687aa497a128e95d5a4a39ea1ee1) (br 183 (k 6 12 0x1211578ccd51143c9da6a54c6d2f4743a8c243d19bccc4fb22298946b486b973574fd1b5763228e57c65314466a22c732e4af0dca35488bd5d5d5a48ca5e8ea8dc250e1f3d) (k 8 15 0x5358f4dd0f17217d3b22d678c91946e6e7da242bb19155122ba897093446531a1919bdada233a19a89be85c22431928836b0b194d47db876a7521e8d941565218c8b99a9529d11950c5caa4e1ab8e146672466ba17247ac28d96ed246c8dc653523ae12a5465a49d95e9ca628ec64b4cd4474a38495eb4aa4da0a95c8c7311533987cf48ea3687969236a343e7a2f69ddf53746c98a3a2a89327cab488409a29913e83475722cc8da4c8b2f55f478c9314f6da4c50f4851d4bcb09ff2b3ec2d91d465473d7080b651cf4615cc751743d2154e3495a3a8789356632bd8a31468ec646d43e7a4650f486da2242d94687cf49d54e0c8da6aa3ada87a4243d215491b15f478c9373ecabad251cf5c379))))))
(br 68
(br 153 (k 7 15 0x2563b84347aad0f1bc4ddfe48a7c1372e4e28c9ac5f89870ae4732ad537d836a3535464a93451e2ad5341abc4acdb2bc399ae86b59461ae5e2bc7347afc2e626235354651e95b0c26572489464b8a3086519167da7c572267da5d5609f1ddfeab23c6722c8328c732e4915f913465374ad869d) (k 5 9 0xb639916bf0b6ab30c22d7e1cce121d562b4ab619b44454784ab230dc25ca8d0f))
(br 153
(br 58
(br 78 (k 6 15 0x3498781244272b328c8a90a825f98630ae430d72c0de41ca82a891a9918630d73190db51e4e61abe46a33090390826912432a6427e73192e566e1) (k 7 14 0x2e4d1425211fed78ab2fe82959224848ece49ec251a29eb94f5092ad0c5ca123c92146db45a5792f3212623fd5a68a7b09a189ba43439c9c44891a38d448987b4ad3754cab23d5e242b954cab488e661c6453c252f3755b572a99861b55c913c0ce579545417fcd4418813fd66b5aae51986e1))
(br 53 (k 7 14 0x24495264795792e4952b43d213893d2fcab4327abd843e86ff62cc3b28bf30cc2b6aa28d08ed0cb34dd2b5792bc5895abc8f27e2661c649eaa3351533fcad2e55e4f94655986e115a4183b95a9ea33091c28c91a9921e8b2764adfe6f599b6257272e53b28288a5e95bfd7e4652b23d869d) (br 48 (k 6 10 0x5f23c0950f4792b41abc3ec6757a1edb0b91cd5b479f63ba8c47b0c2bd5a95906bf083558551a4b95f9869d) (br 43 (k 7 13 0x1b48512a428e11e8ff0983d17c745791e3b92c709fe57d1c2bcab30d1e174955999c266a28c97e3b86dafc77b2a445fa0c1324991ab330cab2fe721dd3d2feaa23c6f2fd0626e9093f1be324aacca336e8e9d13a3b9070f) (br 38 (k 7 15 0xff4ac9116743ca15c8e634922711025508ec85312be7fce45091709c6884e36f64e55db2a3438af2b491a3c933511565c8bf28c9f4888f57987190b93fd663994655986e104adfe48973394841326d1148d9c95aa3c264e2423690327388468e2b32fcaba1959244c3266a22e2908b9264822b546b330dc230e329d) (br 33 (k 7 14 0x20cad43c15a710d184a368650ef6b695215647abc738c8ab709876523a898a97f87770987510ab2fd722ac3d9328f579c23988f1cd873d1f67f84fa44489c25493284bfc4cae44c9f6459056622c495feab4acb95f82cacea1afca13edb615a8ca3d869d) (br 28 (k 7 15 0x11927284a2e8ed9c575474e63284a5e8ba3a5f0a32e4ada1a332543c17d674955ab88d58ea5650a1e1c2ab35672aecf48ea262fdfe70987512722e9064a9174951956a1f790771bc8d2649728c3392e41255660fc338b69f97cff25d561bc45264b95f843cce3792ab323d869d) (k 8 14 0x479567fabc4c8d12a51ab92da8ca44c33844c55e8ea262bdfe399c22648f1cd87510d54dcab1ce269886a956af8e850a1e53494d126572475554e6121136a972b355ca32adc223c7361cf44ca728ca560d33926423d329d8df194889cc9d472b4a1abe08336ce64e731272a8e246a45198484952b37ce5792a447a654112757c8d92a5f097f85997e51914fb11a8ca6572132469221bcff4592e25c9f4fd2f3fc821dd464aacdc205f4bd0f3392ab31bc4895a8ca3d869d))))))))
(br 135 (k 3 4 0x2e23695339) (br 81 (k 5 12 0xe130c204db24dae56aaaa3c2416511849c33908745987591665f986990e130eba2ca6ab9) (k 7 15 0x4246935c8ca36e130c3ed6610f09385562b4872ad861f6b336c6bafc84aac97b0cb62572f2fc025ac5c97e61cbd1b0984c8d270ab26d664ac973712a53512dec5bec6a5a7e464b9aeaa3b12325496b46d2fbde7c5997e6d95613ee135cda490458de099329f2a4b95f887385562b5192acb961846932ac8e28c9c26d6645c9c2a94d44a35c35916bf2ac9357)))))))))
(br 135
(br 133
(k 8 15 0x24c974ac339163551d4a4ea58926b31a28ba42a725636d2b49e4a8b9214ad1708753946a9146db09753a569e887498a3214eab3988a327a3aacda228c8fa56db24abfa42a2ace52b914f959168b92b928a723c29d254091e791ab5925699097599b6b998895a7b6146c95c9652d708b3452b4964223c264b11a6c2a2da4d51ab592e6629113f49e9abaad609353c6cb735cb311728eaecb2fa8d92aa9d3494a2e8ea4f619e88ba3e9faa73da192949c35efac7ad66d997172d68fcfca79a23454fbc8a9c6c866228c50d675313da9af42cc9328d539ea6299b6c6354b5e6632192c2423c5b25ca98c649a668b5392b65946e1)
(br 101 (k 8 15 0xa709d548b393b6ca1a4f1723f210892c4589fc9329cb39b69095e522cd674851723e59b6d3b23f4344d1e146932c4a78d93536d151459a91a93ca55125692a0f212b3114253ac30c31bca79491224c9aaf71f455b64d54359894a73355e91129e92ca65647d29456424f62ed704c9a3131355b4a9a79a32b12b9ac96524d4d1a3889ac73556d3b36e2aff23e99a2a456b29c9315491f4565623c81275434ad1b9092b23d1b4962ee1) (br 109 (br 138 (k 6 12 0x16e51dac475274f53189a0e95a3ec311323d074ae5248932448ff54b444d672b5a228fccc2a65717) (br 143 (k 6 13 0x891fc27b021e8c2a35ec30c9151d445c95a4e87b3508351c9c28e4ea8a6a1472752c853f9269f09d28d1a9aa4eb30a324e2594647ccd133f9134e87f61adc838be34966a9) (k 7 15 0x59c9d174ed1b24f39545114d49293a256c32e4af5b96f2e56d296187132dd3db7a8e9d9a889a24b341d2b548aba9e9aaa713939251474d513134ad073fa6244d3122683a567f0abcad1b52e4a4583ace57b224a591c7f61cd4458b384aa527290a8ce4d589a3688829abccd672a89393552594a63134984b8ee5bc4d3a0ee9327656544672721ecd497326a915230d2b244ce218c33fd2e51a756733))) (br 89 (k 8 15 0x23c9d49e973d47c45e96b38d11a34ba794b296932c68652e3e989114953159d1f458b924e912a6ffadccc4ce62a18c38fcec9c840a4e6210293b28b92bd530b79ca22a79e854cd549e73333a861ccd6212792ce42728b3d96e4e5721177b10d8648ccd3a908484d15c9fe495aeb75b4274b99ca8b3513326672a99496d25f3549c27586b72a62a54d114a63f2b11609e4bc9458a8e2b48b4ee662c54792ce66a126add3c4d653252733313a2bf2594ab69ea2b599592b98893849a313) (br 97 (br 104 (k 5 6 0x44d074ac2dcb944c7c4a66a4acfe47d2b5ba9c4ae52479ff15) (k 7 15 0x44543585594c4a79132913523527444e12dd3a328e14e450a4e361ad310d65bca4b17f91b3fd614c4c0ab298a8b294acac08544c6d2b2e63e9484ecae2b2114f45a2b17050ca5128f9464e53126b293fd6217994a6290913351fd4ebd)) (k 5 9 0x4c9164aabc57a7d53424d70e183a7a29eb615268ae4918f9216b82f531579af3508957b4626a3))))))
(br 132
(br 133
(br 81 (k 7 14 0x27e90c74ad0cb36d123f8ea598ba9f14b46c9da63634749e1d4899392e344bd36e2a9113f4863a5687f2cd3e4954b49c97227154892c4863a11e891fc752cd3e0ea44a3a4f13b2725c5e9b71548954276426895a13b3f54d21938ad308ad2855227cb34bae49286d93a8324c75b18b72fa6d9d46d93436cca8ca747f24c4e91e49d8d3e23edb143539673f4863a730fb9f8a6c9642e1) (br 141 (k 6 12 0x1ae8f29c49a66bf4fc4895a6bc7cbf9265fa7f6127a9fd6cc797e9faba36e3f430b9a3922569af190ad68961909b7250bf32cd78baba5497a2de7f37) (br 147 (k 6 15 0x16328eb186bcf51d1965fd8cb352d474cef6db28e58ebad128294a3eb0859a674735e4a5e6632126eb19611fd6b55e8f530d79e8d758e63170fbb182753e56dfd1d59aa73f) (br 153 (k 7 12 0x13f27e9091e249a459ae45994e9107de051552cbe3ecb7d0ec636cbd1566dc5e267f1b68ba7e2de48a97434dd133f96c5f93e4893f45d2e4fcbf7099c928a6ad6abd1c9ea4b1d58cd2455228b1215bd4f4fc9dd7e3a50d4d49489b162569f714f8ab32ec673) (br 159 (k 6 10 0x29cb72fc50d565392e8307f55becdb0ad46726a5acc8f93d47e3a474fe3eec673059d87265b8b336cb7b5aae8b) (br 165 (k 6 15 0x27d4f47c8f2dd6b11f57f262ccdb4796e4f2be8fedc5bdbd5722e4764236d22971167d9ae5b9b65b1666d9ae5b99c6b93e8eac623b212452e731b629d167f) (k 4 7 0x1534953b4651d24aa3a532124317)))))))
(br 138
(br 139 (k 5 11 0x11bbdb2cdb2cc65a36e153c659b71f4c48dd7d27) (k 8 15 0x70a333352caf44cfb2aaa3c9ca98b6999222a6bdaacc332d333f8a92dd4e112a9234b7b8acebd2361064f986af285f6166518b3578e6932ac9f21d521ccaf2aa8eb0d6e226999ff3157632267555764ed111f46461956bd2a636272bfa7cb32f44f96657aa42f6c28dc9df73f13b4fc6c6c258cc3abcf553938aaab6fb998a92dca9a66abc9d3b59e628c89da728cabcaba72bdccc54eae98a7ad88b5cf553bda67278995f4ec9fa625fc9ca9465fe4753951ca39229cc4ccb35c659af198d8d746493a66d515f2dceaa392228daf1b1ab7524e99c463edb))
(br 143
(br 83
(k 5 8 0x8c96f331967d9fc7da2c7da8c9d9f73f28635d6e5e9531b)
(br 63
(k 8 14 0x8b46ca34cc48aba4a92e4c946c359c4893e2dca950ee22449f28cc3a98cb30cbfb3b4432e36998d76189127df7210998da6630df73f14335cbf2dcc39f83fe865bd2c732a5462a628e869f19caaa0c61a44205215c9136aa52466a6d70a651906a9a2747041a337ba19871d9393f24e2da0c5c9265f9467fd1c5b97a5099649db11cd465fb5c93a463649d6d3fc39a8634b1a9f24e9119692a9b1d99b6c50d869f9b717)
(br 73
(k 6 12 0x384a92dc619221567d9b71d2449f39ccc7da873f11968952ae9332accb3ee420ab99b2e2e2acfb9fa5c235b69fa325b952a327ea392a465b6549063455b1b)
(br 58
(k 6 11 0x4841aa33c9c7351916db196bdabe5096ed145c245335ed7159d5d598c39089ec9c51a37430e63baddb632cc336e2e9d)
(br 53
(k 5 8 0x27eb32326ba8f210bf4f64e99b6c32c48becc3908916897a1cc8b16d3346db689)
(br 48
(k 5 7 0x4589e6d16c8e95b331b66895aa3065c4593b5db69d)
(br 43
(k 6 12 0x36d1712e93a7e4bd471d51c38a3270a4408b30cb72364e39b6d3f51b5cad1c249ce146522a38458909159793b6d176b95a9d)
(br 38
(k 6 9 0x284cb1162d92e9f2b46889e30c324b8e6a308d384b759899accd732cc39086ba8f2724e8dd0c49daea3addb625e2e9d)
(br 33
(k 7 12 0x244659f661c8553116338b649c19e4f5d2a54635c918d8b3c749199b6c32d3e3697159e3a48b4517286244d751e424f88327cad54836a424891639c9c154719391a5ba8c48c6c50d3f336d89735e2e9d)
(br 28
(k 6 12 0xab254a92b49719c1864890f271cdb64a9a25495aa30a9c9c9728d662dc874a855a0cad5486b922a3c9d336d89736e2e9d)
(br 23
(k 6 9 0x1ae7313d2718665a5c6709f90890c9d3319db63ee7ea31f661a363ec6b9531b32cc390835e4e5ba8c736d93332cc336e2e9d)
(br 18
(k 6 12 0xa94fc59841a74c34a6426889d66cd751ea630e7e0a94ea2c9f271ae48c6c615716d9a2548c288adb5c53aa3)
(br 13
(k 5 10 0xe27096e54a2c4593c8e9ae489cc671f665a5c1c4a94396e3d8b71ed1a243272a4972e932a3)
(br 8
(br 148 (k 3 4 0xa31c451adca9) (br 158 (k 3 5 0x8db6d17344bd) (k 7 15 0x51b6ca92f4acb22a0a9b212b2d145c54d74187214fcaaafea3b6c3993e4e464ad4ba3636cb31c5192dd469d0a95f8ca56a33b516e204e190ace5497a68a2e2a6bba115d2a546091449cc44a5e662f4d18de3451d55909b68b9555a5255355d44de4a0a4a8c919141565b68b9c4e12a51365)))
(br 148 (k 5 6 0x13aa34fc8b27e5e9ae56c6c4fc61c868658cd72b63727) (br 158 (k 5 9 0x11b25c6dc9c6dccc6d9a2a30fb46e7e24e99947976c4fb6da2e9d) (br 178 (k 5 11 0x14624666db146c31c2cb17b1b166548a2b5ab89028d1c461adca96da2e9d) (br 188 (k 5 9 0xaa9aea3c8499b6d171b627d691075535d4790a3245e9a89) (br 198 (k 5 9 0x36c4ea8c32d934b93a25caa92256a76dec09194852f5355527553330e628d224b97a569a31b) (k 7 15 0x1566dc846d23689dec9097a688fb9f9b7332e2a0b4a2345926445ae8d1484a936aeaa3232a19635fca19c3551967da7c51916b735d479095246c8d946fb30e7e1115fd3e489aea3c9c51d0c399aea3adca96d93325e2e9d14690a8a15250d0d272dce16a69a8c9412d319c28acb0ac0ad2a6c9c8d1feb792ed4244d751e4224e92a76a346ca6a4248ccdb62451d68a2fa1))))))))))))))))))))
(br 83
(k 6 10 0xa9a7f4313751da2b728e68c64a3a5321196a912527d1b2a67e4757a1224f9378ecce42fb16632d1b948b715270accfb46d5399bfc4ce964ceb69d9165589765a3717)
(br 148
(br 73 (br 144 (k 4 8 0x12f5851b8e90650d614f9aefb) (k 6 15 0xfb15d4bd474cc61cfdf623aaaa8efb23d5b286cb2fd258d846952ad51e26d10fb579465f8d79f857cfdfe65a7c54e669f9feb3053df7434c56d998a1b12fb20d3d549332a6261d4832a636db)) (br 63 (k 7 11 0x57451d0632d3e3ed1b49e3ad114724f394ce2649d13a186bc6cfb0a13eef7279e91b92b6c2b4af30df63edae5fa6f3f0a1abf1b267131ae50a865853f50df7273fdb636cad54a7450c44cdd3f444a1ccdf697a3721) (br 58 (k 6 10 0x15e4598665b44124e2518439b4a34ce4e4cd1b44d6edb0a1a27271c4208eeb76da74141c2927aaadb434452f7da3721) (br 53 (k 6 10 0x55d3393b6d210b732d7a1334fa3afb4944fc4da219c999f6b7169898d7d8aae99c9db611da1943aaa22979aefb46e4289) (br 48 (k 5 7 0x196bd1062dd278e86d16ca36bb6c24f55419a15863ad10938e2d76d95a9d) (k 8 15 0x5b1b55706d25d5793a369d097c9d4b2bdf68dc845193f54e4e4695211651b6d3b5b0b96da7e908d74bcff4dcabad251c4c34546fb44d1c2ce9fd0d5f2346dadca1a4297c9df636d53344bd2364a13edb2b6261434fa4adb4fd214eccc20d1d27da2a98af52ca31f73346cff06dbdaae51a66a9c9db61ae418a9494ff4fb6d3a11d5568688a5e4e92f4ddaefb46d479090c2bca315490a748da18bdaae50d1199b6caeb45532d251a8f3f1615552f7d8fb99a8f214c64e26651b6d5d2f53f1029d5b93459c5852f7da37214fe3a19e7244cfb419216b95a2cc5b9aedb1aea3c853a57))))))
(br 163
(k 6 10 0x28cb34fe4e27f27929f649e26db2a68ea7e4de364951b475f654e4e2a5b350d6d3846dd9cb32f62733)
(br 153 (br 68 (k 6 14 0x1574f54d36c53e86a6c8511494688c24b8ad549b69cc6d2f1c28cc5c48a2e68c4c345f65fa6eff1426598616e619649f245b63ee7e1f68ba7c9190a74bd) (br 94 (k 0 0 0x0) (br 63 (k 6 13 0xdb54d3f1cd2125ca2aa5390a94e55e39bed170ab27e2e28a92dc5a3132a69fa6eff0a15591e6193d0ef392fc9f245b69f8bf466429d) (br 58 (k 6 9 0x2bea19c25bbeca1a3270c5c8b93d68c4ca985c6871d6da36ff24e7d8b346cab30e2e9f832c953d6d94f466429d) (br 53 (k 4 7 0x4ea447fa4e9ea7c68ab490c7408a9d5c5b739) (k 8 15 0x25cad4e48e8fb92a368ca2f651b76a58d2b49f0ab36952c2ce62e36d3f7d89cc5e273d1f61165facc5faac4e4e6cb46cc38b91b3ee7e2fc89a227f87354e4e9f245b65553723725466429d0712b64a2f9422a8d120521469c28c8834fd395b859987171274f922db1f64bcfc92a33214e9344652e9c8ad20ef245c4e62f19b2850e2e7dc748ba6289a375520c6dce67a4fcbf1c293a32910ab2fe2e6dce454ab53a5708991eab2bc1cd26cb30e2e232ad24b55475a21644b475b661)))))) (br 109 (k 6 15 0xda50cfe50cc3ab8a19677f1bd5f53d46166a39fc9c93cecb793ea7a7efb0a78bf3fdecb1aab6993aa71344455e4f171ae7da869ca7649e264e63725) (k 4 7 0xcb2ccc393a3717127495577da373f)))))))))
(br 141
(br 133
(k 6 9 0x94a2e909234513f50e8294a431d26e94c9c9aa42a192e22d7e538a745d96d711f4964232c9735e2ee1)
(br 83
(k 7 13 0x3fabc48972a32ac54a2e579173b32c95a429c97a8b89ccd56b2de76c311916e8b95894cad472b4916892b32ca32b5524acad5ebfca3894a8f214e68634521a8895a42fb32d5215268ae468a429cb0d6f1d090a6a95d0c90d4d1726a95658dbd4cfb2dd1641826632bd48517618278e6a592e8e9164ac8546d7)
(br 88
(k 8 15 0x15579504913842aa8b2915a48c6424d43618994a5f6658ff22294d54448c38ca2294c7c6b3ed1651527244d740cac4adc22fd2228ee1245294a894cad55246da465394a68a9d895578c33edae3ed0321071449322aca195a95b0ccb186d78c8692454535ca3a8b433567215a6bdbd4335652135b1b0c61d1465a8ed790af470a2a24cbd4d67288a4230d3b386671707dd0539708b72fca37f90e57823c936592e22d565b946e11a48722e458de7dabd06a9)
(br 138
(br 84 (k 6 11 0x20e2656a3a7f10e690fb8ebfc95a3203b7d91e93568ab41abc505395463a4a51921eda891fe9d2728ba7e8ea56e1) (br 94 (k 5 10 0x2dc9916756d2b9aaa25bce43496e4cb443facead8c36baaa6aa567dca435cad244ff19) (k 7 15 0x65987191868cca457d35949c22ae329c8fb40cac34af24c9474acd7091498eaad8c8d71336724f551af191866bcae525e5298888cabe590c57120e95cd672db0d58eada34a56545328885795b6708aa123cb0bed5b2a26196e93d552b94889a0cadbc92b2b63211da8aac991e4a346522d11359c9c317)))
(br 143
(br 73
(k 6 12 0xab28cb714b568d1256c636edac30a93445c9a3353032946494d16561fc8d2522cd15192a55a36cd148bfc4a92b2b552e10912b5b6549a313)
(br 78
(k 6 15 0x2428b23294a544a45be344cd15696ba8e41a564895a3025551491a88914acad888d751642db133465fe70972384b94195aa9)
(br 58
(k 5 8 0x2ac9515a5b58194aa22653388b6c3f889265194888f244ad5cb446b9c321)
(br 53
(k 5 9 0x2b4265567d9162652e51a4425cb7939c2459f72b15a4b946d7)
(br 48 (k 5 8 0x15268ae46954495aa254b84384e6299862e4e1418b92a4bd5685c942db2f5ae7f) (br 43 (k 5 9 0x87484449c2ad51c44521385123ca324ca4451932d7) (br 38 (k 5 7 0xe1514a89514668adb1225195ad1099a0a3294af521) (br 33 (k 6 11 0xa117ead2265ea0c509964b95a51b5c50a4428ca12b5511868ca45b6549411a4915e851a45a230d3b35e4289) (br 28 (k 6 12 0xab23c95284ad2a4b70dc4f19697122a30e65c9c2299862e4e14195a14650b6c972b4952f5ae2acad285227f) (br 23 (k 5 12 0x70a0c59146d72b49112713db65e952688db346222e4918c9c21536d17a6aa44e1a88e135e4289) (br 18 (k 5 9 0x831464bb5c6897aad2446b8aac692234972708e135e4289) (k 6 15 0x2b4a91b65497a569a2504e1516573d10628cb96b8a956ca4264ae8ab41b6b1a264a1348a95c9a215adb254d1888b98c8692f45eda519488a97082a9536d1aa91386a230d3b35e4289))))))))))))
(br 148
(br 78
(k 5 9 0x30234a8adb0c33ecd7c08dba2cac56906a94842dca3265b6b9)
(br 63 (k 6 12 0xb90d236c77484a95c9868317b2a4bd4fea236e729090f1d0aa34972d72b4908af30d13958afa38759c89528ad12a5214fcdb8e8619732b1725ee8aa8b45355687dabd1330d0693) (br 58 (k 6 13 0x133b69728e8a32bc51ae42daae36c4d1d49b6c4d6da8ea541a46195e9396e16942a8a26da6963a2bc5b5cb448ea766b8fba188eadcb935e5721) (br 53 (k 6 12 0x44c2dc5ca4db65ea7e05e2dadd43958af9089322c9943c7436d722bd2683034a6a8ca4cbd5797243ab46da4265946d7) (br 48 (k 6 12 0x9faa2266db9cc7469146549a2b915e6197212f5babe50a872b4fcdb8e83ec8f57d1423d5f1d1a4c326a54ae55a112235524aabd0693) (br 43 (k 5 9 0x24edb2a4bd4853f15e3490e6186d2158d44ab483242d7) (br 38 (k 5 8 0x24ea8893aea8adb1125c8b09f7518e95ad11726bc844e5218eababd) (br 107 (k 4 8 0x993ec509469aa569090c458de7dd1d5b) (k 7 15 0x22c7321c3ecbf49abc49ab6c31431327e2e4a32be8e242972a56f4e666ad851d457daaa50a872b05792cc37dc84a197f3f14654b6d271d133239277d942ad822d56afa381bd52175a2af25d26830d23690aa8b1a12f43235194d416c6d23d5e65aa526ad061d4444dfe5f942db4852b8e8b921cc35690643)))))))))
(br 153 (br 68 (k 5 9 0xa9475512568bb8458ed2a8c445c92270c64b1a3b210db2a626545174863b390ad709229d) (br 63 (k 6 15 0x57e7248b6c7faa495187170916da7f512d29eaf2548a9a8b444ae264adff1114323d724ad871926abca2ee123b212267f86b70a74bd) (k 8 15 0x4e47fada4963a70a228cd9454a329cd444768270a228c9174ae733d1869da2636c952a551445fe70a747d942235196d8bcc65115451d688e18b8e19093a4d057c4cc33fd5a1c3174fcd14863a46565489063fd3a5722e45cdb2f672a38d1aa8af1526923268ae4e15682b4839cabcb9344e14442ca2719958545b7393463a6128270aa238632056abe267fa3adb9ca42384b94e9ac3c8e14c8a0b447736ce148572244ad2e4e18c8899fe8eb6d2145e723fce12e53a75))) (k 5 13 0x45dc2caaf2c09325489ab6ca95cd05510b9515b68b9533944519))))))))
(br 147
(br 138 (br 136 (k 4 9 0xaaa6a6b8919bb6d4f4c498a3f33135449332b) (br 151 (k 3 6 0x1192a668a6b1352d3b) (k 8 15 0x35c4ad47a9a6f1f5fc5f53ca39ae8f3fc98a42486b235ca2cae324752bc489ea27414c55148519bfa52d511dc4a8a23a9ea6682625c222f4528c91988e11c2994c4d23848bcc4f290890d8c70a62b1a6489bc92b44c54d3589a7b411f7210c353e42cf9464ccc6b22b28ea8c9fcc428ea39fbec8edec52d539ba17219495348461a9eaecae336113d44e82959c24ae6254d2b9084d662708fb909fc89a5690a2489a76b21f759256a395aaacc55222f632b4a8d54aeb5ef24d4ae9a31354d31949534ed212626bcae3357))) (br 133 (k 6 11 0x11d35c3ecd75caa63ed3a3a9632b161bc8a953563310b951553a69ab1f2f2709723f959244275464bae68e2e656565792e5af25) (br 148 (k 6 15 0xd72cccb172618b4a834f5e49cac6ca8b1d65518ed0c50f3231ebbd0e82bf97b5532cc197b6129eaea7263d8b52d331deab2f44bec0a8a831da19414bd61aaa25f67f0c32ddf6a2ac4619f71f) (br 143 (k 7 15 0xa3d65192a4464a9458db28cde465867da7430ce14ea323c9724d1aea395c18759186b94653a6b28ba113eb19aea3de430c6d9f661a7572276323c9d40de87246aaa39ae384b954e5651d2b35d961c2b1a448335d2b6194d495f6891169294635d964ad862a5f6b1) (br 163 (k 4 10 0x9d2e4af037acca95895e6b9732b32cdb) (k 6 15 0x9b84d2f51254bec4dc8ca4566519f66595e619194ac2cc7f23c9f28cdb458de7da4451a2e7dae48ca56c34ea3b33))))))
(br 153
(br 138
(br 72 (k 5 9 0x47e0e6ab853144430e0e97c642831353d2b9a9c28c93339) (br 127 (k 5 7 0x1392229cd7c4be5288db4445a29fa72b70bcce52f89a3f3527ee1) (br 112 (k 6 13 0x1354ac4ad66d506ad66571123b2f1379084847127557592b3114e65661c1c4ea6e4449ea6b394bd664dc9d61c5c6aa0e5e6af0b0bf57d4f1fe5713) (k 7 15 0x5c53e8cd5d3541d6b2ae83ad72b5552f14b5666b3909f4f495272db2f4b3344a3336bca565667297cd62612b486bf390b798c45072ae88db5f64d62eaf0d136d2b7d9aab6a5e1a3575ad2f4e6271d2ae979352dd19838b74d55f4663e4d62ec3))))
(br 87 (k 6 14 0x15695a72c328cac8a95cb2ac5aee2e6c6545394be3a9d89f2aa752442cd72559532b0b9ac92339156e126eb7aaebaa5ea694f4de731d2f254aa331498a94ed312548f5894efb1666da0e5596317) (br 97 (k 5 10 0x11914f566aab1a73074ac0fe891e4b9465221565cd55064dc419236fb18b954e571f) (br 112 (k 7 14 0xab29c9d1ac4fd572b09f5ca6e5b956196519ccab0bc6f1fd261bc51d3c4f92295ddd3b4e8b758bec0fe9f1533f53d4e519194ad661cd6f27596214b92a57f0b16e22d6652d5658cb7d5537658a952c7f95c7c1dcbf22c975993b4759717) (br 142 (k 5 9 0x13915234475356621467510a8929c56555216869cca5f6b926317) (k 7 15 0x35551565194e4538fb4b8db28ca1bec26acc4fd5f95c2ce64ac5ba86afbed0729695c2e9e42ca32ccfbc58acbecdb42cae8ce16b32a58ff2b51d39bb8ab9123acac7dd56da42d291466da249d09d47df683a174fb187f29d394651f0e6a5a727528e9cde662b928f3b))))))
(br 156
(k 7 15 0x1b6959964bd3b62457946a915f4de97431418eab37b16e54a863a8fe58d8cafb533f7dca5172267d92f16e70d142f34589a573526a959cc70a6b5712b839f72126a91a59134ac89a5697a2e973f8db1196d966958919ac4c6da769593e5987f184892c4a765d525baa2fb57830e0edb23254a6a15f3559c4c54a7689bed4615583a2edb4ac3fcfeab92290aa254bee7f15)
(br 159
(k 8 15 0xfb1ae4c4c35ad436da7662c58d14d5958e12e2aad44a97dc7c6d8c39592b5b54f5153b30c3fb5df630ca5b5e3f291566dd1cac9aa45ca714efb4c43ed413453e346c6a3a9654a8c6349a4ea52975c8559669f58d474adc22dca72fca353cb320e3fad668a2f431aaa8cc63b0b22e2aa5063a6195b52daf071ae61a231f153176d8385866dc1e564a4ac945446535f1af7b132446535114183a22a88c3bf98c448a891ad75153b4c4ff35652711fe51aa5f6565191231d262b396159b861715)
(br 87 (br 138 (k 7 14 0x57ea6b3898a527f2dcb1c65a254966344c322d3b52e6b1345c1fc9895394d5e268bb6ca59861a2a79b661d5e268b83fc4d07b1cac4c5454ee52265595e529af9592252941ce22af3741d3ba893b27cbd36d134ad6e1453fe3a9b95a95d5d52fb) (br 139 (k 0 0 0x0) (k 6 15 0x2b3435ed5f2c283a4c559464198649adc498ae8d12683aa4516967f2c44eede224ea3fd8e5253bed47))) (br 81 (k 8 15 0x2ba8caf41ce2661922d126e9ea968ea628fa169db6c32c8b899869d9594a69685cd4244c36893b42e6a6d93b4bd0ba9e4c5e91368986859f64ed0b47db77b0d189a16619f66d8911fe83a7685b6d2f25e94d4c85cd6976f196689076da5e85848b46267dd5c224a930df622491564a91c3074652f8a82a686db32c6ba8a8e986a7a762e4c34452f4ee96fb94a8e054ae4e1a1d8ca1a631d23a9dac74729e928e17d92583d2e162aaa3ac6b9296d71226bb0e3f21) (br 165 (br 144 (br 63 (k 4 5 0xab32cdb30c70a3a6b9868b) (k 8 15 0x85966e11b659a440f8be5991ed711f6f10b4f87e47d5c8fb0c32dc22cdae42c6b96653a3efb5c92b45d869711f23d6631926618c3b78539a2b31566594c85a56979b69323e95b0d2e2b10b708b34888f6badeab91f6187d94ed7384b922e95b0d2e4310b475474adc22ccab36c89489ae1ecab5c845c7d176193c4adc236cb3489ae14efb2ad4742d726196c708db1e489489ae5c986670972a63e244d7589374bd07a885329c1e4896b9c29d9078ea2e1642e5273)) (k 6 11 0x30c899ae6191330eae5b2162529aa5e6ba577b2d9cc5e499988a9a0ab24be53451c235cfb898d7618ff26a9593e5bc4ce135c95a3ec3459fca0a227093138511ac93291)) (k 6 9 0xa76ba768e95f95c2c22e16659b74708b6b97261a7697ca49da8e95a5e7f93b4ad177d89338553858aeb4553262db186a7cae2715))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, true), (108, true), (133, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, true), (108, true), (133, false), (149, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 0 := hmem (150, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, true), (108, true), (133, false), (149, false), (153, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 154 = 0 := hmem (154, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, true), (108, false), (93, true), (92, false)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 0 := hmem (94, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, true), (108, false), (93, false), (111, false), (102, false), (99, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, true), (108, false), (93, false), (111, false), (102, false), (99, false), (96, true)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2.main
