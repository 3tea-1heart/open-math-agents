import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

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
    ClosedState 116 238 (0x100080600000800000000000000000000, 0x5c760021000000000000000000000000) ∧
    ClosedState 116 238 (0x1000100080600020000000000000000000000, 0x5c760025000800000000000000000000) ∧
    ClosedState 116 238 (0x100080600020000000000000000000000, 0x100005c760025000800000000000000000000) ∧
    ClosedState 116 238 (0x100081200000000000000000000000000, 0x5c770401000000000000000000000000) ∧
    ClosedState 116 238 (0x100080300000000000000000000000000, 0x5c771401000000000000000000000000) ∧
    ClosedState 116 238 (0x100080200400000000000000000000000, 0x5c771501000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 132
(br 134
(br 135 (k 5 10 0x26257f2ec5afe584ada1a9f3b1ac67966ab246bb) (br 139 (k 6 11 0x14b4ed614e4278de9c92e3f8b35799ea3276a9867ced477f2d2598abc9969a5af74308b2555a4da9f57) (br 143 (br 156 (k 2 2 0x33d4d) (br 160 (k 3 4 0x2875d52d51) (br 148 (k 2 2 0x1432873b) (br 155 (k 3 4 0x29aa1ced1d) (k 5 15 0x51aaaa5b2523564b72abc138551a6a873b2771d0aec8c972cccf4556f4867725))))) (k 6 14 0xa5a76a68dfa0cc4cf2cc9896667a73351759ac5467967210299467f13c5f1b68f27d8f176af33ece2de57cec6b26cbb9b8af0e1a5a762e4b76d9778719e6917657a569f23))))
(br 86 (k 5 9 0x2044548940a8c5192240ac49cabaa6c4c5da2c5b96209737c929b64a549f) (br 142 (k 6 11 0x9510748d2b3527c55c59a828fc1d43a5aea4ac5c4de4699859cdd4358d2948e0e2465a99f4f85c8441c47937235c9232ed0725d2225592db) (br 46 (k 7 13 0xfa5c9565d99258c5c3256a4883ea057258c8420f7d5c962db0895d96e951726492a6d20e919b2448911a489385215b915484cf588bb2c5922864ecc9a29571722f354948f9258393591b6d735d08aad4ab324bb146b98b883a46b9325b76d) (br 70 (k 7 15 0x5192e3690ab32ac41d6636abc9b2424d90e28c91936db579164f90758566c910a3b93ecf2dc5da440d6c6a04b3908b38990e4d5212624492583e7c44a0fb90df4890a9b205b6b929228d158b883acc8b9a93e4958190ad409d3244889598b36496e95) (br 30 (k 7 12 0x9ba469da4b210b159d24589233516248b6c83a6a8ac5c59976589172aadb2cc6dc95721b4654a9254d51564d741165999e6d589b2708b13850a10e349373eacccf12abb4c8b7488504652e3553251936b6c244bb6dc844b9622a8ea42acd734d) (br 166 (k 8 15 0xa2db4851933cb32142ce6a4d55d6da42b91662ce4299162249b215532c916e579624b8d95984b9255d64a540718c8a29912a8914742d231bcdb8cac42959835887a5a54651c4db073589f4af2659213b8fa3294a4a99a46db0a264cd4264916dc848c8a68391255acd726d0955b95e0379b71936892b1384d9598d921c695d88ca8228accbb4c87d4d49564867d5126d856d9b48c993351236dc843e90e448ea0db4142acd721d24610a9557446572649b5b62ce921772308c9b5725db6c1b6b12bc992e4dac98b9193266a2d) (k 8 15 0x58946438b932485ac66ab308a9b48fa46b5265674931e6494b9185194b67966b12e43e85ac99a923264c98ac5c215724d9024c9b2488991beb93684ba2a6d4d43136592db1b69099e59883b6c815c891154854c9232bc972c4b34a855185922c4145626c9024cacc4d68228955494cab916694a1e8fa4683a2ac93696141c544dadb1674924664a2b174d45b5d1174d4db8382462f3548d13aba4a5252316a449225ca4664c5c91b6c98a8ab2a7721119555666d962488734e4bb485235a89764cd42c56641e4241d236dc94565134d4b15a933153e85c976655a45cd0458b26bb7d))))))))
(br 138
(br 112
(k 7 13 0x47d230b1b8889266ba2d489264b12c8992c4ee2cc9cad49940cac509622c4519632347d673f09ea8a51a75665d95e166d95a963351622c63e2ccb589a7c28c9d265665d8516d64160e22c7751b64284a36cda56a4d563171666795e589770d)
(br 87
(k 7 14 0x12b28d072764dc4c47c8c28f59475634ce0e51c6346fb58c72b16d4b4ee2628c8f91accb196626e9623b4b48d3b26cb351862a9f4b4ce0e474a71709b89a2e59c344c9922ee4636459447b5aeac989962db)
(br 77
(br 137 (k 5 11 0xcf0b54f89f1fd166d94c5a8fc204cf23499629126496adf41ca3) (k 6 15 0x16b14ca352c6d890a0b3b1b49f52c2747edbbf8b551864b6d63435bf1f22f1d2fe6fa2eb5cac4ae2e4c516475b7071399dad62d54723))
(br 67 (k 6 15 0x2ac530fca31663256aa79b7070b5364b1325160b24cb14c92d4ab4f83595645a5687c1c3f23ca3598afa1e9ba9e95daca35d4df5854d5061a2569ba0ec52cdb713) (br 137 (br 52 (k 5 10 0x2146d524959cc45a04408e735102469b24c96267993210b139c34a3a92db) (br 47 (k 5 8 0x2b39a042c642959928b0df4591a47acc5ba7cdb) (br 42 (k 6 11 0x112810d645a84991165bac4ad31462b3c4ad2347d3b52c8f5988f458b73245b52c8b4f8c93161a73) (br 37 (k 6 14 0x6ca14a11be5b9929d224509125b9be98c3433d494348b234b52049220672314cf2c9622ac8d2b4b12d51233db27d) (k 7 15 0xd655acc87966b791e6fa2c459569f15698c342d66b16d4b4ecab598d9284b1314b3458a12c4891fcab8693e314b72c5b67d036ae27d59899ae92b2ad3e9a8c9868b16d8b4224b52356619f2b4354b4ed024f829a0f0f0fc9f1fd16519b6370fa0e6448deb395a762d93e184ad234c52c5b641))))) (k 5 9 0x1495a964c52b4691115a95ad919e5596634a841ad665595a5d92699))))))
(br 144
(br 137
(br 103 (k 5 9 0x2c45c93655b645c95658a4446a9a9ea3a86abc4d966a313e47835ae47117c874695647522b5) (br 145 (k 5 12 0x36d0b4ac6b308e69ca96af27c61f0261db3aea974f25651d4f9d8914e5170f) (br 131 (k 6 15 0xaba3c6f2f67f2ae37d3d0f2bc22d6a43ef60df2457edc36499aee94629925996a349725793c17c7fafa1ea79cc53d0fae94f39e4c1febe378775ec8ba7d2c598e63f91623ab94896adf) (k 7 11 0xc52c4af2d4c918a37d395a9925f1028b93e6d90cae9be86a3ac491d5150daba86324712449913186a32575b6b9a69b43993d478a5a733d2969ccad19578b521d3e09645cecab29b2b878b92648c9b450ad5be13a5ad863eb3))))
(br 142
(br 133 (br 149 (k 5 10 0x57433c8f37b1a29a0e9737c6fd84a799e33dbe59) (br 89 (k 3 5 0x5799eafa7f07) (br 185 (k 4 9 0x975344c475a5a8eafaaea2a5307) (k 7 15 0x2d49121c0974b37d5d51e9e6b06d2769e8327eafa969189dd74df2c34b18a86aee9fbb0bba78d7af094af2b0a9291274b583a4653cda67e8c9497b45c8368e9f970bb37d023252a2e5b78b27e9d85cc1c6d33e96c093151ebb7f)))) (k 7 12 0xb7324a58bbb5863359368104b37e965d956b316a8b1365c8b7488b90db6c33d3583aae9f95d52c952ee9e2bd3f13cbb9bc8c4593f57c8f37ce61bc8f33cdf2e8b89f4ab22c2f5a8a6a7667d754b31ebb91cac2ee9e59ccc53e7aa289edad893666a948cf9b94b27f6b2fabb26aaba193f13c5f1767f2bdb653d372cd3f33e7615f434de6717))
(br 92 (br 134 (k 6 13 0x24659ced294e4298d255885eec833b9673f4f4a7d0c9b176378cf2c9621a552e9ec7a7f8716fb391cad37252a6a4667858cecda2c5670f276534cfa79371f) (br 109 (k 6 11 0x10515d3ecd4aea4491b658d262b4a0e919314ad0748ebac69b42ee0e919662c49b264aab3aa2a44da6cd3483a462baa6d957b174d4d3d233687f2bdb28d20f3d) (br 89 (k 7 12 0x102439f4a11544d5553e9847510e3a88150ad4324b5a2a6aaa8b549535556ba256839f71a6d087264fa589423a9b34d2621f443a0440a52a15a9b33d06f1acaa2d90f4cd0b47d232868fa6292c1c62a9a92cacda8d) (br 54 (k 6 10 0x15342c9fced2321e9fcc463d23a693b48ebb4f0a7a0e4dcd569556ba074c5194839379d5551a26695a16baa5d694ff1a81) (br 166 (k 2 3 0x6c9f48d) (k 7 15 0x19e4ccbb26d2b4ba0e91a0405ac16568597648c1d029fa4610548d174edb22a922814b9f433d6941ebb8d16a0ba971fc14d451feba91674488d68289e3f8f44895483ad502102975a457b3d07c6a341ea76988ba2969c976815a93b4c5b33d)))))) (k 8 15 0x2ee3e975a447f1a1be51c7e9a86cfccf4dcbf8da6fa86679b72b29e4f94d434a39f99f2318a368aa559620fac94356a11a3497c9733c234b24c8d35d11a248d25d132629626d1323487a36d344ae161646991c35233107daeb1a1f67a21c99142c52c4cf2452a10b4ad7f4ba1e83a46814e8b1364994c4bb16a2d51a4ea04da1b2691b49aa467d09d20532509925a9b3451234ad0f9dd8c83a1e9dd644c9b25a85336cc56648c6d244a12c491a744ea46b34ac6496259c2db6256a7cecb3a6e26cdba7977231712569e4ae7659c2e1aaf))))
(br 135
(br 137 (k 7 10 0x16a5898b5d37d390912768a6ca5467a724e8ab22d235aa7c274d94e556bd8b0dbcc3ded5f9d9354a54528ab536437eceabce656b312b47ca350d9e2ad669893b22c7f166ab4e56a4c53547d2314f95c15b30d) (k 8 15 0xcf564ab2d42adb2a295a6796e9514595a2e9aa1a5aac495a2e4a61b0528c5894619ed9514a2a149d4a825505a2a472b5ec4c50595c2c829473b5986caa32b244854e4bb86abc588b18b9174089d2b4b72c53e28ab72c52a86b8498a9a50c81829452d5579e891589464c48910e05395a1d9e3594691ad4d90872c46b48ca33ba441de622d59e919661a2048928c51c34b136959414bb42c438d682aac43947631434394682cecae87abe8c7a145a8f67aa68852ec5b2bd1a1628728cdb4510b1769895685ecca343842a1ca357851a0a859d93b30ce4438d621d3b82b6566b9))
(br 111 (k 7 13 0xe11c30747c2648959c4c4fd22254db2ce0e107225b686a463e264892e51942d44998b336e3e12a589b71f958db858238ba4facd318991326c4c885cfd7285368591119fa624ba0e89b6c8b27d234525628d135993eb513a7096626a6daccc5095add129133e2636d3511298a270d33e1644d1f11229956b327d6b39) (br 153 (br 90 (k 7 15 0x3248b988da1928f9ac8b838914488b9195717276258be4396b16c45a3d5f17d1f8989d16cbb20a51cfd5f47dc20b647a16a344c08295a0e3d1b4614090a299926b07111c96358a68757acc59a3e89a469f) (br 108 (br 79 (k 2 2 0x38523) (br 109 (k 5 9 0x12e4fcaf98a768ec5d2b0a35cc7c214af59a6313) (k 6 15 0x13f047a04ab5c91f8993f2eca37084ea0427502a3324c52e4a125c239928323d5e2ecab41d0eb31c2488e111d4f2772344d5e5697664a548390e48a262f91e8b))) (br 156 (k 6 15 0x22e9591242cc54d11a9e9b6971b72322c9f0b9aeadaa695f9e8fa2347d57acc1434de8b174ad662ccb770a9a8fa4643922448204a157a3eb3316269d) (k 7 15 0x629a44fa64892dc225236dae445d76b7886a5a0e4b91708e276b921d132e93eb353447e569ea9f3117270a5c2e92a459c2a7c1d0a23295922471075c9624a9225d20f4f27cdb4512e59a46314c98990e2ed22204912ecc916695a7e4753d235784fc5f27ebab32b4af2865baedc2192af2245b91291099225665bb86a29d)))) (k 6 11 0xdb2566d93f190cf36d3b2be6dd3c51cc5722e45096a4c93ab370891a04276814ea1ab357c5c10286a9eb96d93670c7c2324ca56af47d665bd1f988af47e4615e4da042ad424cacd9f13)))))))
  · exact (br 77
(br 103
(k 7 15 0x2367a9289a458e214a329915ea10b2b103aa34e65da4a588e2154949bd1d23a47c8d3222c99409b44351d2042047a93c5d725894229a4d1b4953029da8b3d4755d205325151d45d0725516790ea24aaaa34791b55d47532408b95e90d58c241e4290ea414c89922d2a5c942d9)
(br 93
(br 78 (k 3 5 0x8fc5c8b1f4b5) (br 90 (k 4 7 0x1e437a3e6f85e48dfe8d067648e27d) (br 108 (k 4 7 0xfa1e8da993244c90e45a54b9) (br 132 (k 4 8 0x11fa6a355d4351d06764932589f4bd) (br 138 (k 4 8 0xf27d0da991345d0f28d2f4c9) (k 7 15 0x1344c8b67d10283a3a5c9741f44d1c5315892a468675c86f204ff48d326d0da190ba23441254bd2e4da2506d5891a102df5c97a22d9231081234952f43790e99368f42551a9ea1a2e8fa37c992c4811f50d2f4da49))))))
(br 143
(br 78
(k 3 4 0x2727d45cb5)
(br 108 (k 5 9 0x1092d44ecfb5d634aa96abd16b0d2765ca134d1325aa8a5cc1535) (br 88 (k 5 8 0x254518da7d06f27cfa2e83793e7d2e585aea1a79) (br 43 (k 4 7 0x133091b41f4a1a5ac695a76b5) (br 38 (k 4 6 0x5c9e45ec246d0fa508da8697ab5) (br 33 (k 4 6 0x2344c9543e9e46d0bd174c93fceab5) (br 28 (k 5 10 0x7d3aa6469324810e62d8ce63947090fa2e9e44c9b40f28f27d1a368fa8697ab5) (br 23 (k 5 8 0x1d4b506f36cff1f4ea991724c90d5ab243c96aa1) (k 6 15 0x1543e9e44c9b43ead41468d1f50d2f56a3c8da1b4b5a88992f46d2d62a750e6639464347d3c86b3fc7d434bd5a81c848a15a8441c4c9378f64798e4f92e25cc73586c424e64b8f23696a25)))))))))
(br 53
(k 6 13 0x22c264c92849d3d8c93e92e4a87d40abcbf8be83b56cf99f0f9bca1a6e9386961c7389a069592b4dd27a3b7c51e2693a46ff)
(br 43
(k 7 15 0x44d372740da994262695a065fd434ad13257bf93a2e6bd399b8814eabc49d132751e588bf5f24eb1a769ba4648c3fa3a0f3f097275379da0e27626ff13a4248ea772740d175790949d17d79622bd1741c8faf93b41c4ec4dff97)
(br 23
(br 163 (k 6 15 0x5fdaf40d5e4fabe6fa87272066dcac49e869fc8c2bd322be1228a81abd6a27275378b5af93f133fc27cfa3b8ce4b92ab10a13fd6a9d) (k 3 5 0x113564db27689bfc9d))
(br 33 (br 78 (k 3 4 0x45c5f2d48f) (br 108 (k 4 8 0x15f2ac8720440abc5f036a64bd93a7d3f) (br 203 (k 5 6 0x81a3c6d9029f0ba40896df226ff13e3390e4b8beb1) (br 213 (k 5 8 0x5ea04db3241fabe6f8814f8ef47276ff0b6338be43946b1) (br 88 (k 4 7 0x16c5f07d3c8be6721ca31be8ba1297) (k 6 15 0x8ea0a8120edb32493a6e83a26ff039946270cd1e1f8734f98e4b8962d88f2bc971f4ce3bd1c7fa0613e3ea13478993d4a53f3fe0e1de57d3)))))) (k 7 14 0x40c164fa4a8daaf27d3f57c3fcde28c8b1b51e2853e6392e0ce8f31c970239cd5ea99bc16efe9f25681b7cff20f3f039d42351d23adf5e48b3ca4a5351d2f61213b7fcf45d1f4bd5a8da24a5aabd9f2469f57d3f6c9344594240a749d8976fa7e1f4bd4f93ab1))))))))
(br 158
(br 92 (k 7 15 0x1f44e64ed48ae86984508208ba8d544f35d139999be4e4df1293375514509924089521c4d4c8812652e2657632455a345dc64f23d31a3caeaa292451418ee25ea5240a85061e47d2052e4784b9423d2f532469544090b494ea21d56055134821849e8f1ec6b21c39976438d68d4753221c7b2646b51893a069ca052926542b516a4a8f2108509464bc5d332d502d9) (br 127 (k 7 13 0x1325e90319645691328d2843028eaec754c902325192052a509956a5815156279139465424084e70e555c5314742ac65322657a4655d4a9843ca4a9c9715151d3127d4c925516329d0e6518bb4390b4ec8b2ed92508993cad22ee72b5) (br 87 (br 100 (k 5 9 0x1f428a8f3ead43ea260fa75094311268a98a34a1) (k 7 15 0x39515195252905746a32057468a2554c51d464c29912428a8d1f4514651d4ca741cc8ea62919ec8f21d323ead412537c9a4e8fa8ed1c37a72dca336b23b234c9e42f56a5085a91a50a7449a4ad25151d5a4f21675962ea3d16721f5458ca04989311f6e21e4a12f4a616a811bcdb20f4722f1da28bd8c89da267d28f454c52ad9)) (k 7 13 0x365691e4c9192990de4fc5c91cccdf22e134a15a9be27c4fd7caec3cdf3e88f27ccf37e3a12a5099ed99885ea3a6110b1bd32b51027913a51b648793e51b248228f0f37d0b33c9611e388d62ca649f2c4a113e879be7d2a899d7c9f43ccf37cbf131138baa6a6a6a949174d50b44c8fc0ac6604afa1e8aa9a7d9d93b42d534a68a4d467c4e6216a999326793c836863a87))))
(br 140
(br 78 (k 5 11 0x9392724f458ba4a2d72728d32af1624eca2a9a82aaac0dad874c9421773b42e4aff) (br 94 (k 4 6 0x1331625ca4a6d24e92a2645b642ee769aa4b09) (k 7 15 0x972ec6b4cae441364c9172b111e4397621d2e55843aea8a984551d4d9508a16482a8da6b212754c8929e515132459b4c908b28e12899934d589f422d623a8c247db21726d0fa7909922c7136984d90bb5c90e2ecdf7fa263da6a545c992256b90a532588e20da309b355565491395c992495424c9634d3ee344a9625d)))
(br 131
(br 78 (k 6 13 0x51d9742cbba2abc2849557c741a4ee5b95e5da664cd0b9fa6ad99334d70e4fd795253758d13a28491e52aff) (br 142 (k 6 12 0x1231ccb5be9051e4b53a8b5a8a648b21648d325ea5c4caac2d55eaf88b679fea11168b9be324da2ee1295) (br 94 (k 5 8 0x611b4bb2d43669a9ac245a8db1311e4cabc284d94d48d4ba0ab9) (br 166 (k 7 14 0x97079554fa9913247b244c4af3fcc2679b23fceaa11766783d2848b1c499309454c5096ca544aac43fc3c8a3094c9920d92ecf2c8ad264a54ab25c25cbb1e8aec8852995c90944d626d28a1c4619896543d2322c6d89838a655e5581f4bb21c7a45a652a2ec755c9428d) (br 174 (k 6 14 0x28a0a4a95e3ea6457b64c912a558bb2ad2e4cae455ad448d3557a842aa412bc7d4c92a648af25cbb5c8918f4b52af5244c59204b92d4ab2b91650a343990ebbac62848f25626989fe5d) (br 190 (k 7 15 0xf291a64b521cacaa67fa4650a34508fa8b1b24ca3c1c4b9468ea972ac6ca549a8c92c4b57f9173fd45415724dd234cd254d6123d172b1935456262d5fe494b14d49784934898b57f974588992c4b95a505324e618a465a84aa64b2a6ab92051a6d) (k 3 4 0xff44c5dae4a1)))))))
(br 149
(br 92 (k 7 12 0x2ac750993992ea12ba86a4a5d8f4479023a932c91254cc994684bb7d254cc1cd6548efa991e933649b44c8da550d65d96244d27475be28b0b2ed4792a667909782a662ac9792942d91564753226542b5) (br 87 (br 111 (k 2 3 0x992d4a1) (k 7 15 0x1270dd335d0c91f84b90e3f4cdfc4c99c6dd0c42f7e8f1324397a4692a4794c2774742ebb8705d9b6859cccf1ac871b685a3d336b132a18ce298b3a6495276d66f10e468fa508bfa86731bd3a42d1eb524f331458589982a7725)) (k 6 14 0xa12642d5022ececc916a24f47478de176bc9f43ea1ab54f8b59f8a8a7d3f9999e6fc743649d15c554cd1e2d5334f9be8799e42ccf4ccbe23d331bcdf43ccf348cf43d0f13)))
(br 59
(br 194 (k 6 12 0xb1264a111f509630d1723a8269726d4c9434d2262d4991e4bb25c555c9fe50a34368ea26e6d1e532265431d16e284b520420b6b5752534a65fe9d) (br 185 (k 6 11 0x27cbb086ad48d5086f4fcdf4b9462d532b913e6f8df81a171d09da16972d43996a9928e3e276a1a661f090db13a7b37e76276992769d25e16ff) (br 212 (k 6 13 0x43a2e6fa84830d933d428b17a8f234899fe43a7c7f9be45a5c9d0ab5a97a20c8d25d725893b6123f25) (br 221 (k 6 12 0xa6b46b4ae48f849e3e6fa8c975ce5d1d13b8493b98a4f7f3fc2b95f49d635ed4b2ae3e8599f132129d94348d3b989ff67) (br 230 (k 7 11 0x12352cafa1a8bceca38d6679764ecdc49e92436f215d472eccf9be5c52d275550db08576ad471accf2ee6f7f25ca69be264694554db08df29b615c894d357521aa6d861242cc993b3b49d637fc7c48ccf535691b7978990e65e1343) (k 7 15 0xdf1166f94b23e8793f3b22d0b3e8b8d376a86c4c1cc3a9f5324b94709093c7d0f37d465d92eb913e3793767a1c1b65751e6e8fbfc27c8f22c8d2ad6a5e8871cc44db27d4c8832349716a3ea65720fa26a9a869e5621b21f51d4c8d3134953b61))))))
(br 41
(br 194 (k 6 13 0x1fe5ca351d23a17687a2ea3cec51e4f4b42efe1773b40d632167fccd3f2f9333fd039bdcc5357229b619d90e9893f4dd237fa13670db4cdff1f) (br 203 (br 185 (k 6 15 0x3265b8c63394629aff4b90f3b0ac7fdac2bc6f4c91a4387fccd1f4f92a7b13b7fa1e81aec7fa3e87b6c5b8de469424395f4bc2c8b) (k 5 8 0x4ecaf3fcafa464ee1f435fc9c91d4a64e819fe91cdc8499ea6a2b1f)) (br 212 (k 6 15 0x15f11cb5ac66da9699a2a819fe91cdcaf88f8b2977f2768aa8a5361242dff670d65da8e37d5f9994b22cbb81a1e43c6f859331ec4baec6b36d632665096b0b7fdcc589431f) (br 221 (k 5 9 0x15f4fc5ca8a849ff6727f7f1fe8797681a164fcffb393b4feff7304cdce7694a164cdff1f) (br 185 (k 7 15 0x8eccd0910c6b135579be9fabeb18bb9d8a1dfe8e37c9dd7e67272964597703276b1a070f28e4ccf627c5f1bc975d8bb51db635ac6ff13351c977f8de4ed4759e1f0b17a4696a286732d5325184b9463d96f3b1acdb42dff1f) (k 7 13 0x25c87a668f11c9da129c94b9393b4fd777fa064fcdb91cdc40d233fe6fa31332f90347e2c49d239da06a5dfc4ce122e676a2864c5d3348d0f5790b7fd9cbe96a5ea1a678992f69a0db57f273b42dff1f))))))
(br 78 (k 4 6 0x535051326cc4c5a932a6d146c9234cc9d1d) (br 90 (k 4 8 0x146439333b12c4c9acab132bb) (k 6 15 0x1273fd85212255143d2548114d5741c457a6aba6146884a34871ea3a4746b15cfa991353caba468bab907a388ea148fa46af43c9031513e1347d4c9025e97255145414c93e899c269a869095e972d9))))))))))
  · exact (br 132
(br 109
(br 70 (k 6 11 0x1724a9234cd15cba2487a2e8aa3e25cef7313b92a66a2a2a1884c9e4971dc7a4cd0b612469ca4a28d1235a6c43e6292a6b07) (br 142 (k 5 9 0xb0a32a32ac4ecea40a6c18502268d6205075d8e264a545192e308d24a93b4cd02bd) (br 94 (k 7 14 0x17b4cc82c9a1b1f17c4a95651c3cb0936af23c308d21fe972ed12589022910f2bc8f43423e469ca635da08893666a92925b49442ed325c8ea588852c4429631543535a08f48fa729988adbca32bd0f4cd399a8af3fd0743e4b19) (br 134 (k 5 10 0x23ea323e7fa6cab0d949529b083792e731a487448ff47d36950a38faae7fa1eb1162b092ac9) (br 38 (k 7 12 0x9b25c114593ea643ea0485132891623e9b2409138d3243ea6ab92544f92e4d81b536438ab8511371013494c858a6ca3265723649923e89af699a4694d040ad552a0ea42a5442a63850ee4aa0e6d4d5934d) (br 30 (k 6 13 0x30a5485324810c248d333aa644d92eb109194c9ac1d194a9564b9362a6bb1d53226d627d03b9f5324097258e341647d4c9637d) (k 8 14 0xaa4a1b6323ca64c9146189925d8f2b10b9aa932648a3a17355152a92931454a0a928ac8c48d36b0a0f25137353e83ea4a28a64c92e4144c93690ab10ed7426699132b9266b13e96126c894ae344d95e558af2ac573651e232288ea6d364794c8996488513e8f9fe4dafa3fe4a3a8be6d0da42875636d0ab21ca35c9120243aa55320c495146855883c90a956481d52a3eae413d72791c489112308ea9912e496322149525ca22648325cf2b11624ab24da504891444a95e55936b92ba233935147536a64c910a28c9726cdab10ed34558794c99227d624643c93e894a85c9926d114b0a55355249193b41e4aa186198917b5a6b5d3e8364daa48b299224b117644a5455c682247536a644f946c913e51ac6da2d)))))))
(br 88
(br 134
(k 6 12 0x1754544b916504a0df5790a992324a26d0526495a251374a415144c9368c433d1f4d8f44b8ea25ca61a55a55d1f5eca34d9e44b82914479448a685)
(br 94
(k 7 12 0x47c91ad75340c5a646b5c5c44d2743e820aa42d074a1e89f2b469146850f46d8c8891024484b190f6fb3510a1e9235ae9ad282055a3dbead35d1462490a214525a5274cd3941c858c87b1509392f1936a2aae85325)
(br 86
(k 7 13 0x890fac88a4154d44bb329ac64c922a7fa6a24a9737d0349cccc56320a9926d06d1f516419023d0154d9357087520591148d2648811e9242648b3e8a4aba81a2e6d0c5354d891a5c83264d20ea9b1a50279)
(br 174
(k 6 11 0x13e55a245243144821eaa890a8a2649b421d123e85a7913222c9913e4b85420944c93687d2e4853c87d0b48b25caa7714652431054b4944da10e4f8ce7d1d4292e4f29b06d1e5363d)
(br 62 (br 66 (k 3 5 0xab264951324ad4d03) (br 60 (k 4 7 0x456e35313f0345c519364fcd4a68e6a2a2b49) (k 7 15 0x28c9f26446569928be4589a8de91c65555069a649b44c91964541324da4a8348385b20c8b26c9f2ae8206ad24d45193e55e663264df427e6a28cc927d0226c5120cc9264ab27cda4a8644fb3240848e32aaa834d368a327cabbe8c4558731b5363d))) (br 30 (k 4 6 0x12a4b9570746467a3e9b) (br 190 (k 6 10 0x1e55532491a6a4ce32b493551559524f2516821e55524719a689f22d926d1354c541534c9368ea1d) (br 198 (k 5 10 0x1e4311c4991273c8e24086a204995c9254ccc9d35126d0da2d1be95) (br 22 (k 4 8 0xda449769f22ca32ac37cda95) (k 8 15 0x4d9154919234912aacd4951928c9174a5334668a8187fe4d6717c8b9a9454c62a5c5034d64a48d691234a9654d64ab6c65552d691d044fb269a6d10a2a91911335495151358caaa48e8264d34da1d26a51464a471740cc9ace2f9173549481ae2465559ad34dbbd145266a6c656964491a4ac8a6a51324da324291450a0df2ad2e17cd626c69a39026d214f3ad0792ca8bc6541554c932641d19b38ff4cd1626cbe92db4da22e81a6a6d0e92308936cd48140d0a1b4252152b9d))))))))))
(br 137
(br 134 (k 7 14 0xcf45ca0a76679b31f16a5c8a327d121ad2ba916f56d1f15ccf36536559179716a2769b5c9938516a19e2ba769b2ad72649dc23f172f4d65053b678ea11a6922c6b1d5924d5b222dc2135ada067d1a512ad0aec8e828a8c9949299c9394564f61) (br 154 (k 6 15 0xc2a24469064792a358d26c912458611a479324fa70ab43664e2e4952b68e9ba6c384892ac8b27c9b5690a5347d4a8ab2549b0b5721accf5ec64709722b91226d9f07) (k 8 15 0x1f5326c9925c91a4a8505033956c5c94c0c2b56db5acaac8d99dd24b7a722657d48cc98b9191a4895e8731325e9c33937e9226f1908f2bd2ac297b2981d34254d92e63e98a52224919137d12a5bd05690954c9e45f57ab9246e1a6d746c9615a9925c84a9931740c70d269a2329920eb5b689918441d326c9026d0a4368f4b9ae899a8e94a07075851b55127a091a988aed1d655c5590bdaed04b5cec4c97b4da494948d4d1335d63a0715)))
(br 81
(br 165
(k 7 12 0x59d771dd4728e67947adc9c37e4eb3d0d3b19e9aab7374cc1ad334e66eb39976f93e59d3767c5c56e4eb390e6795f0b1923d9534364e0f68142c4b0d2568f63bc8d47326760ce991e42d4ae4ca3ac90de2b91e4bb643791ecf225360ea2b9b29b225731f)
(br 179
(k 6 13 0x1531ac9da634308ad6d47579fe4f93b67c8c5793f3308b678d64ec8b99c5c1a4ff2e6763593b2e6b71f43c4ec87ae8874292f0b)
(br 172
(k 6 15 0x15b4dc33caf37eb6ddafeb9a862bcdf15e5e932a4b3e77274cc4ec8691a66224ae35bfcadc3ca49355266f0b2661062bc346cd2467d4e7635a164349dd26b64ed371f)
(br 200 (k 6 12 0x831b64aaad4c474adaeb1c4559247cde5b8b9385ff0d26e4de47170cf2f50d4d6467fa1e4363e8b90f3fd1747ea645c5ec7e1775) (br 207 (k 6 14 0x29298c9d0b1555250d7f95e6fa2f3713baeb0ea288696b3bb195d91a66e5b5658d5b48d33bd92785c7c3fe76abb56cdad6ada67730af516164c5454dd3342d0fad90b8fae775) (br 214 (k 6 12 0x60d6391cdd3316ba1a77271357f8876795f0b26f1724e85dfd0f0c1d4e4eb18a3c9e7699a2e87dcc48d472dcff2e4919fe9b9d9474ee171f) (br 221 (k 6 15 0x13319e6fa6685b1e54e1f5b62c87dfc3599eada67732b62c75b54ca2896b1d0d274d84092a6496e6727cb925c7706c5b9927b0ce67a6e764ee171f) (br 186 (br 133 (k 4 6 0x43c439fe6791957cdcc1aa6ada4f1f) (k 5 15 0x2bd635dd8755c2bdbf27ccfadaa6b995ba1ad7274cca1a4699bfd0f45c46646a9a6648eb71f)) (br 143 (k 6 15 0x4355d91949a396e648977f83611234d24c9435173d90d5ccec6b07737ccf9dbb6e5b569b21a123aea6d27638b1af723a493ba9d6c7fa4f0b) (k 6 13 0x47458e6ec5afeaec8d33276e5916b5c9c4f99ecdc5d0b43c2bd5333cdf93a6e31d5387a175b13b54e4e9993b8b893a1e99cedff73))))))))))
(br 74
(br 179
(k 7 12 0x4a4386e6532528fc1c21eeac690a890d630861b09128d1072074737c8ca1e92a5283dee9a6d030af65d9bf1924a98a2e8fc1c92d869a7d1438392349529b084f90e6d44d741067925cbb3491613e994d481579c2ad0612143da694dc2935c6aea466ca505915a44d531a0b22d9ae9a55764abd)
(br 165
(k 5 8 0x11f23c5791e4fa3f47149505b24968a526676109719d478f91eab20e8ba3edf)
(br 193 (k 6 12 0x15d0f4851b481d157964c4098440992bb292a0a8ad90824a7268915340e9a54cb91f68a40e3a287295448fd35494c61b75) (br 200 (k 5 11 0x44cd5312f663c75455a48ea8b415543a9b2c923b191325d93555512648434f325515b359) (br 207 (k 6 12 0x16950456ac24d91f8ca0e6b1538ca0e6124e9ba3e839bebb08d4d90e8914d57491a2f0d4766ea3a8a9391717a8bc8d479aa6223f4d1f4bd4766775) (br 214 (k 6 10 0x992146d13540cd686b24464f2e1184a695a5ea1a5a6ba42a24aa992b4b6494a1a8ea66d294d2f50d476d25351d436aa21a753659226b4d4763375) (br 221 (k 6 10 0x47d3310d575c240984b095a47d3683b6493a66bb09f2d95d2097f41f268917687a4ea9ab621f5b65cbb91a16505454c63e655615ee6775) (br 228 (k 6 13 0x70822791c46926481214465c24098464b6499a8a435072f4ad6caeca6a1a5eb1a506ba42a2486a3a476822834d674ad2f50dd288796e150f6aa1d4d96489ba828fa474d555274763375) (br 186 (k 7 15 0x11f4646113524a1e45aec56a82b4a32891be4b87a248c24651f6c93747d075d91f27d0f448cc91a6621eab22cbb26644ded6ba090dd290d43cdfb4907226aa6488fa474d5551d8c9ac569124dd0f4cd274763249d33b988b2ee0e2ecab42e3e4f2164672ab095687) (k 6 10 0x1192648106d7092921d92525326b0da208b24c9922f1321ad023914940d3264aec2f6c23255a48ca4c7d3683b64348bd234e6235364650e89))))))))))
(br 67 (k 6 11 0x4799f2724e6f4cd0b41c4fc5c448258ded9204895a844af51a2ba5ea3a81145a9a3a63a92ff4c835ad593590479bc813fd3240d0b17d2e43d3f67) (br 179 (k 6 14 0x1cc4090aaf13e23c7d20c9f22c8d296815690a27d1228b591b55d0fa26914814c87d2bc9f2656a25d7279) (br 165 (br 39 (k 5 9 0x35cdc679bf274cd4342d230d71f15e4799e6fa3f07) (br 32 (k 6 10 0x2148d2248113640912ad075205364b956b911e4fb249903792e9b67d278f87349cad12c9b679be5fd3741c8525d5e6b) (br 25 (k 6 13 0xde679be9b62c368c24292eaf1364b916348fa409c223c816490a2a66d6155d524814c9121029b224ab25d7279) (k 8 15 0x26c41ce62586f48d3693b3c19c5733c971bd3651e4f1f12e56932df1022650a4babc23c772bd364099e5593e23c4da048b1f44591e894a55a0de3a9029b25cab5c89b4dd1f22c8f27d9222e6d54c36dc55d524568e6814c9e42363e2b53e57886478ae6f89b4ed5122d9e364373091226d77136bba4ecf24edf24aa890a4babd1f3585c469565688522dbe22c61214de578b92bc9f32440aba9911e324814d8c92aab4f225)))) (k 6 13 0x479064f93645ab47d21405a30ab4fa4da241234d9064793ecf568b281384184bb9d93626e5225c7b1cc831f4b52149f31b244ec83e4c8ba4a062b435ae8821767d54c610fa5a8d43eb0a412290299)))))))))
(br 138
(br 142
(k 8 15 0xa4a743d154852f4610b541eb2a109d156921e89d1855a1f5792573345d49509a43fc63568af1cf3245c8ba4ab242856abc735a90e45c83ad4a30b333509e42f35d4d4813c899946795097a2cb84504ea45a76be96a15ab52770528702414870daa3a88691cc871ac3990e56ad4a13083e95a36d7448e568beac5a9ccf29908ba0b724ee0a576fa26d2b4f4918ee4da5689dac574fab593245a2f7f15e9fa3f07292518a3aed35420b23ad041ea04995e9132077313f2b25691a6c4cc1c3e86a9e947115a81e4fa9744c8f22c5ea641f48b3c8e24ca6c6956b6426aa2264811a4ff5690a0bad9116855091721c6b41d115a88744db340c691ccff30976c9)
(br 127
(br 145 (k 6 12 0x2935b46459ed643d335b93347afe9b8574ccbb27cf49990f4ce7a6b2fe3856eb11975bcae35a668fa8c434c79ea729aa922de8b5aec647e6f13) (br 137 (k 6 10 0x9acec9aa833914950672a3c6458d678ca6a35a8f370db31d35569359e89cac2469a55b61d125253583cccae99f31d87a08b723ca39996b1f) (br 153 (k 7 13 0x8709f25dbe1f947af0b14e92e275c21bf3d50b5e5f24e8f2f661cbb49e9216f53524afb6eb79714617ee2ceb0e1ad9f21c8fade2c5193f515499e8af21c8f17db73711e6d96211edb4ed471f34a4fd3511f6b459494d4f6414b1bd97707) (br 157 (k 6 15 0x10d5fcb5cc53759d191625157b5a5b69e9475185f23f162df53436fe1bedb4366e1be5bac6cf2509b9290b4d0add653d36cb16fabb3524a10b6765e329ace4ae8a9a8c28d1edb9296b1f) (k 6 12 0x135a2af73f11f1f27f0f2329a96e5188b16abda329ad1e0e51ca3d6c6b2ee6e8798b05fadb16df64c8f2dca34de4e3369b1468391edb2ee3f53)))))
(br 112
(br 78
(br 76 (k 4 8 0x48c6d20a14a325a8f239aba81) (br 140 (k 4 7 0x146a2d04a2a4e9ead251b7c41c7f33) (br 156 (k 4 6 0x9eeb43ce1440e6439cd4bd) (k 6 15 0x23c7bacad4ae91a6d514a32bb3311a99ee436a2e99947a92da50533268e23ee642ad45959458bda451ab6558c781a2437cb5507221b5992f51ac487e490fa546d244b1269))))
(br 88 (k 6 11 0x164b4b135d0c4490794e67a3d53428cf29c98eb48627d2f50d0924c8621e8c6a6651a8b593ca0a1e5998c87122469466d26d) (br 76 (k 6 10 0x2055d114751025c4b2ae8f27d0b40f2811667a4d123204fa45d1348eda6d0da9186daed3430a8e918da8d) (br 90 (br 156 (k 4 6 0x665351033d0c2bd061cc82cabda1c297a8d) (k 6 15 0x5744d1f4a2a3410c6b3c8325148d494521cb02a889ea34a330977590bb186d6c9a4a8892440e24468daae93d5748a40da40459e9342d174f223c8b266a33e8a327d074085d134409f542d9)) (k 6 10 0x1190591c68228e327d113186828ca249c9128d0ea26a9a4683e9e4af22e6645d135198e29a8691acf2495d5350d21b170f2519f410ecf17cba3ea2db2a1)))))
(br 137
(br 67
(k 6 12 0xdf332b2c490264ad48b2d655a066d90f57e66ad93d585074cd39a594993d049ad348c90f57e565154193c14b799ec1a06a5afeb39354dd2bafa6687a733b)
(br 87
(k 6 11 0x79184999056fa74850c24ea341e4fa999bea12f4165071e502b50815a94623d5a41942d916ac914798a6e31cdb99a4e1d4db95a9a5256736d2b91887cad3149e0a26c81d2e7699)
(br 57
(k 6 13 0x1b6a4d1c2ad4da399e6fcd53914759ed69ca9b3b28f192c22ac6333e6a63a1aa4c9c0b7b59b68f27e8f2b0fa379325a844cedbf1f16e292b3a56992c49d2847a34a3323)
(br 52
(k 5 11 0x6da649ab7c5a50523479284d9ae846a243117495ce6664ed056f9327d)
(br 47
(k 5 10 0x27c4fac459d374ad3d9c8f28ca84d926e9396a379162d6be9b)
(br 42
(k 6 10 0x27c3b93e33b7cae9be4e9bc4787ea0abe6fa2c4693540c98d250da0916224469174931c4fcacdb999494d5056f8ada24cca463ca66ba7d)
(br 37
(k 6 12 0x75276df2d48b0a18c8c227485186722c8f22666fa0e8ca92794e4519163c965621bf191d4ab47d1219e8fa85b27d)
(br 32
(k 5 12 0x13eb507541d6a6f162df13a1c8da17ab5235128c8b5308e23c9b21b69d2148d1e532215627d)
(br 27 (k 6 15 0x1313b8cedf23e6fa0e6f22c4ccf21e8922249e2d8993386da74c26c891a649d3689d26cab27d6a6391f33c9f519167d) (br 22 (k 6 12 0x1d51e4fad4df1bc15d1eaf9be8b09d2d48d448b5234922c8c2234ab0aeb12d4f23889b214a36c800924d91e519235327d) (br 17 (k 5 9 0x13a5196d3b52c46676a5a0e3b1322253adb2ac8b) (br 62 (br 145 (k 5 8 0x364a096a45ad75b141adaf25aa73b32fe2651e5bad78728319) (br 154 (k 5 10 0x13a3696a891034e512bca3261164559427911a5a9424ea04564f244b128ca72b1) (br 157 (k 4 7 0xb394795a3299dac86ce46d96f4d) (k 6 15 0x2fb5d265332669bafe93a629ca0f4116e6d89f4ce8e839bf7119e27cab33e8f6b2629ca57652835f13346527a0d644ce8f4d29299a9a4ce7aa0a329ca628f8bacae4f05)))) (k 4 5 0x146df2d46f8de45d145a8de37d1731)))))))))))))
(br 87 (br 152 (k 4 6 0x82c9c87cad3b27659cdf95c5ca5ac699a0b07) (k 8 15 0x4dd2b35ea3c8d0f40cb3a0b952669aa7623e56161a5cdd350dbb09399eb17332ce6fa972b8b88ba9aa3cad3514b4d56b338385a932c1a1d3d81d142cf3b8b93751e4681a0f8127652c9da96afcac2fdce2e4f6065fd2b918a3cad034cd3583db49b9378ba0687895c5c99a7aa3c1d03a2d8ca38d64cd034fd2b4ee1e59d2b9193383d6499a6e6ed471ae56ba93b2797f4dcb0a8e79a58b094c6b2ec2b1ec8f4389de5cb9a77af23c5ae477f297375183668b2b4660b27)) (br 152 (k 6 12 0x4ac9ad6d375fc58c448bc942660aa5afe52d052c5358fa6e6d8d99d8829636b574df1bf1f9589ed4d3736c589b72b8b9490db6920ab53660e9b) (br 162 (k 7 14 0xb1929499c935a6c7c36d058fcad03117526764f50552e564956ba993d2350e1b2aca336b584a4a9699c44822978b685494cc9627b6b584a9a828bc94aa2c4874153d2f89b10e8297591348558d643a972b54c95c7ce606f21d629a9e449204695251914256a92d91494d87340a64fb27) (br 147 (br 62 (k 6 10 0x33c4caea794f45d0994ee3e6f91e67a8ca0c14283693693a1bc6751ac43c89f23ca4a8c976c94145d3549511508369428799c53116a35893287) (k 7 15 0x2c45d162c9445234d44ca1ccb91ebfa565090d24b3b16bad911b9d4d23276b5cad37592fe8f891a6d975fd1face0433cdf4db0226f164aefe8fa6e4b21a266da192b531cd94d84156a6fa2e9da6f024132ebfa569b91e23c9950486aa6a0c951714695b7d36551b23588d204bd285754389b588d98297c48d4626517a5962495172650e829a449676b193f33e961e4b14154b1ac87959052c63e73)) (k 6 11 0x282ae84ca8e4a31a92a9a6d0ee47a8dbe1754b4156b1f1058fcac274df33d46b496b170f243a6e1b53f58a9703)))))))))
(br 108
(br 135
(br 92 (k 6 14 0x4949ea1ab5061574829f54da088948e668b9274ae4a0f5193686d435251f4f224e875da544088722e811d4859bd2aaf2f299a2e4c64a21d6aa1) (br 137 (br 67 (k 3 4 0x11949c45cd505) (k 7 15 0xb51bc8b26495cc449d339e93d98a728c92b47d274e60a869f44f6baacabe9d895a64ad2564659d2b4e60a86a6a412664e9161bd3322d2a5592c569329995423c9d3e9314e5352b4de5a9169997c8ca6a6911e4ea664ccde5a92b31d32af)) (k 5 9 0x6dcad3348d194e50510e359474acc44f50d4d4f21bc8f51d2a8295b50d83464adcf50f27)))
(br 129
(br 137 (k 6 9 0x18356c2187d2d45e264ae8f16a4ca2f7f26a9ba4f6f30649d35b79bc21d42559414ed3545d2a4ed1747532cf) (br 147 (k 6 15 0x7927a410dc4b1545f1a4cf9ccb90be37a6c5c93c679ac2f91ed7b2ec588f566869ba1c929328ba54ad8ad97daf11e7a4792acbb161ac95bfa6f83) (k 7 14 0x928acc961a88a468ca2eb914b4dd678ba168693d435354fc5095acf9193d2cf178cb84a08ad3e9722647d1ccb926c4ed1e9f93e2e59f4b12345e7a9de0c959179edd4f20be9dcf4b92784c96a679565c9e6b21579ed0d0727eaba0f4b42c9ec5d3b43855b3cd71d)))
(br 147
(br 137
(k 6 12 0x16e7d4cc6f1429ea649ca0a98a7abd1194e4b7828af33e8b2b13dae8c2999337127aa1a7291a16a2d248f88f28ca15a8af99cd4c3943ad956446ba23c6fb5c342f99717d5e26655a568597ebf17)
(br 130 (br 76 (k 4 7 0x92a732b2568fb1c92a873f13643d4d17) (k 7 15 0x21cfa9726c4952b26d515046dae9174955f4ce7a5752586a545590d4a936851c24d90d1f572892660da7d2264a1bd2b8baf44ad533e953998af929432be2e9d0872bd3e21d561dd46448e12bc894e93b2770d2764f9572b54d36b5)) (br 158 (k 6 11 0x2d6abcad432d77124b3f524a5a7633e86bf8af95c5d2330ed1b2a9c8a4abf3bae8354e62f0d1578ba9319) (br 172 (k 6 12 0xaf33c5764a9a892a64ab33e3a1f4c2ab6b4c961a7915e132af21ae12e4f24f1725d1724dad69d91f85a8c929254d4b985a4686a54368772869b8e91d4d46f4961a1395ac354127f5d4ccc754e2287) (br 74 (k 4 5 0xaf26d0d23e9192586a2f4b) (br 67 (k 5 9 0x9b42c5d95e37a7e67834aa725265339b89ac94994ceb624b0d5254145e874b) (br 81 (k 7 15 0x11e8f972579373b72c47a6f6b23aa2b0eb593292d6c8fc2c4793e42e7e67886a6cb98fd2cbfae65053542cb98feec3b94b4fd6fad90d45efe5766e2e5338feb456d377088f5c86f33c994de7c47d1d0c6ba2670a40945556e2266a6136b51432586a2f91) (k 6 14 0x11f2bccf1429d83da7c6f33d36285727096125747579e45c86f26536250378fa4ca6c69384b93c937578cc2d71d44535434f24111eb591148e864f11e33c8f709725d))))))))
(br 159
(k 6 14 0x12b42d2320e9b8bb2f9461baeeb1b844a9b7314ec17d378ba0e871432ad2e4388528cbb25cdeb90975bcbb4de2e958bb83a46af13b8ba5628cdb22f3b919313863f39)
(br 162
(br 156 (k 6 13 0x52cdb9ba6b1722f3141498c4445d3aa68ba3e90a5c95b1949445ccf89a0a8ca4b2b14d2b55e26e3bc5ede534ad67abf0b07d26cad89a625c9c31f) (br 79 (k 2 2 0x2bd1f) (k 6 15 0x173131134950b4ac4ca4a50c1eba41d17c086f1ec83a1e965d92eaf1765f2de8390e41d4b25d5e8f22f5f107535725aa6270a271f)))
(br 165 (k 6 11 0x1134ad5f2831f1c247e2655c5c98a4a91a3a42d23293074ad5e59d37c79074ad8f47847c4d17af9174fa3f33) (br 168 (k 5 12 0x91a0e4b976af27d5f0bb5cc7c5ca1461d0b36d3b2ae2e88a3295840abc67ac78f91a3f39) (br 171 (k 5 9 0x44c4de461856aaf2265f22695a0e57a3c8bd7c5791d8ba7c59e2e959b69eab28593d4362739) (br 156 (k 6 9 0x1194ac36d5e989052573d70c5c102af27d4633d9556531359b7230f628d72989c31f26a15e67cd555b38ab4666e267af5fd6f8b94915a4dcd45a8de8bc363f13) (br 137 (k 5 8 0xae9728f1bc5ab4eaf47c8388b47abe5ecb557a3f6f11e438beaf9316163e85) (br 143 (k 4 8 0x50d4dbbc748ed8d31089465733b176e1) (k 6 15 0x57cdd5f59c13b5256fb592e85976e1578a6cecab4f93d4d5414c51d37c5c45dc32b0afb3a6e2bd3f2312b2ed5e9891f07))))))))))))
(br 90
(br 129
(br 137
(br 142 (k 5 10 0x15b256948552f6775d05f63277572bb8d2ba4c993812b6178d667d14508eac085e678d769) (br 139 (k 4 7 0xa5ad64314b2ad6bb7b066b24ecf) (br 147 (k 4 6 0x14305e8f1414450d4d6d67b) (k 6 15 0xb094245d75575168f3d4450d1495a4b9445599e8aad1d2b566ba868992e4c9a2ca486a533b14755e5339253372ba159ae9f59b1250f58e56a2a7335))))
(br 179 (k 5 10 0x94a848f264af45c265732548d3b11145e524f50795835cf646e1) (br 165 (k 5 10 0x12548c5064a9aa5295d142e529264ea11e4f308d64ec748ea729b88f4de522831d9586b91b853b) (br 67 (k 7 15 0x1392ba792044d54247936b92249921e88935576564ee4a10270c453bb495d264bb1ac81a292b4fe3b5913b9e88fd1b2ec5a2e43d571568f9585f566e683eecc5b2eb993f43e569b89cad34332e530fc889ed379e91e83eb4a49124c8ab91f2b56d37acb9ecd892c09595b68b9f2529c9324350f257114a52524ea1a7f1dac8b944e448ea1687a768ba6e83e0c42d1193a8a41d43709378b9594a4c92663b75) (br 53 (k 6 8 0x132af13657932b911748d279eb851d28e49c87aaf23ada0e37e6f83156649024c84dc9d454767b75) (br 39 (k 3 5 0x41d1d7088f2857279) (br 60 (br 186 (k 3 4 0x159474e111250902b9) (k 7 15 0x19e44e85872745cce44eeba476e6569022d2149432b56c815ceb3bb23a92888a6f3d4d5174951dae89ea4a8ed77022e49b9ca8b911472050770907579723327aa4a4a8e89f1bcfa525354ed25cd8922e4af3851dc08cf0d49d5b68b9f157939299fa8e474e12e44f9f6b69ba0f83)) (k 4 6 0x164494e4810851cc6150936b9))))))))
(br 135
(k 7 14 0x225292648f0ee9f2ac85a8c3ba0a438ea1d51e44840a1d054c8438871ec6b409333d10e409323ed644ed0f0d5090b1ad46b906b9184b414399ae56bd84391e82cae1626aad28b3d4ac8741676af14392a7654d0528d439395b55d4328e46ff12bc38a0a729d9170d31d672772bad895a3c4790e89265562c6aba772b4d68b13)
(br 111
(br 159 (k 5 9 0xb909b29ab655ace3feb2790f22748527d023fd3244c1451ccf93a668b8b926e3ea3) (br 153 (k 6 15 0xb94ee2e92a3a95a3e839fe2647b7114c3aa56146812e485234994acd65dd142f972579ff5b1c2ab) (k 7 14 0x2d3591ac4d62e8ecf4a9a1b052b61ec4ca9a0a9ea5656c3d89dd4959134ac899471fad8b9274a125681265051e8a655ce444e72adae3571539391147eb69d8490f23598d7566d6795d4456d4928499c097756cf214c272ad5bb484c8cc708fa7526aa1ba846a7a8eae44b172a48e2449329b386a245e734b0a354d72a4a525453223e7fa8d254448bcf42767fab52b409324d573134167345)))
(br 156
(k 7 15 0x3fe2692a468fd6c2b5023fcad508874c9723d2165304ac7b175791e45d25b7abe8f9ff451325caac8991e95a3e13b86d6583216a1cf486a87052992b58d231364fd1f95e1c51a0b3b1e870a8c1430d446b2870409735986aaaaee444ecff86e0c27eff85a52a3a6691cf4ae97a86c14526de99a3f13ad95b2168fa829dcaca1a57172575322e89a7b4922735a287910e8926ab92655727)
(br 159
(k 7 12 0x27615679a590e4ee0b7f0f682e9c43a8a82e4c9589bc2d239e937a58892e4995660b6b256a891f56e9645d239e9692b35182d0c52d3b2b86f27eb656e8e2bd5b858b0cdd9e8fa8c27ca322c87279121e48ba5685956872b6a33093d5650528c4d2250a17cb921d7733)
(br 162 (k 8 15 0x2649d0189d45cda457aeb022648d22cd64f13e45d2b5788757c2b35a3f4b06b5786b438be7f8fa4f49a8510e2f8fa7f972bb14ba9a568b824c46921364cabc6f13251c7cd6297534ad1707d649c250d2421d424c9ac5e32529524204ce2f8de2655e6b1c86d164994a5494d49a23a9da16baab29ed2485a3f2b4d5172b87d1c349265292e59e0f28128412502594a4a4a52994e87d2b54b1725d21d3d17294c157727) (br 165 (k 8 15 0x959174ad2356513c78a641f0eadabc89a469f0b95a55e4793f6f2268bd7d1f2be67a3e4cd573c91d2fe47e1d6b45f6230f0d45c9d54d1f309712ac5c912989315dd23aca5264984649325dd234d6b2a4a5279ae8af99e8f924a122c45ec4249426114245a76928a14ed2530d771a5253554d335ad1708f286fe57a3e67abf5dc0843a648932451942b9082a8f812751e4fa6cb0a8eafa892b57c3ba8f7117f67eba99d6c3851e4faaed327) (br 168 (k 6 12 0x6b274891464c51d9e9845c89a3591285172bb23e91a228e8891acab8688b26b5b42d3b64485a7759519574752350c13957171723cad2aca628ea921ac367a136892660b27) (br 171 (k 5 10 0x26449524b917244f0224c9c4353d6444f693839393389acf5b2168b83dacacf7117787) (br 174 (k 7 12 0x4ad1f1179ba8695a3e83dc45c8874ca92648f48fd6c70aac8ea4a184895a4ab24a139e4a3ac89a9e4ad916b5a16284c2a3ba93b4a43264a226eb0b256a1957179e96b29288a8e94a6b5b1724caac3d898591058913651ae486a2292a24994a60b27) (br 147 (br 192 (k 5 10 0x564a4a629aacaaaa3b7516b42d3b86a6a8bcf49aa92adc4d05) (k 8 15 0x324a4a2f3d5549aa7a8b98f0d1299e9295651750d552ab0d8995345d46614149ea925258e5252950d1d4166679292a38b5b76c9ab32b4dca4c4c4e28689a7b0d27a99a4b2b23b49ad84a561a1a7b0d524a617270a3ccf27d57690a4dd6169d9234ed0b45d259e94945c64a53352930d89895a1aa9da60bb1117baab217b354362626292cad0d82e942e66a524b99eaaa8293d27b493c8ad4140255549d891d2b6c2cf4c224b2b54c2e51d45e7b0d526d38d)) (k 5 9 0x532ac475a5ba9844d4c23d23a2bc5f47cd62691d3a9128510ebb))))))))))))
(br 156
(br 78
(br 112 (k 6 14 0x3ed74aea64a1a5689c5d41132948f22b52b3489e93d5866f174a52b47e8a55837dbc50abd1f8cccc2669d8f2a5a05358ba22959fe32eada8d5712badcce268fb7c4d6ae2c45ba298f03) (k 8 15 0x6fd150316c45a570f11740d02204334dd03ae89db7c93dbd1fa4891c5d4d21eab9a9f423d4637c8f55c47b1c15d4937a3e6391ea393a0622e93a0a81abe814949291e791beafa868a26aa3b7d5f36c8f9da6c89a322bb5b4dca1cfd494d51f93913495be54c3c932ad6146923f872b68999bfc95a6aaaa0a9e88bd143ecf45f53d3ec1632204852341aca32568cc150222aba7d23d320e6811bc464c6478de4da8c4f04165419565026b36cb210a59134ad4648c9b62aa04c2464ad091c5d3b2f6261559bc5cbd519556d84d2ba7d82a04d206f11499a2ab222ead1046334a04f2092149f47507b26cfa958e64b9a4515351553d8b86b0c63aa8cfa8123542af))
(br 48
(br 60 (br 76 (k 0 0 0x0) (k 6 15 0x2ac519568725c5ca4e24e8722cff299119e8ff1f4ee4f632a1086a84fa435854f4ba26a14e1204444ff3e87d4349728d72892340c4fa3489757902ad)) (k 5 10 0x27b4d1fe505175cc3469172892048d0a32ad7244af42c97a2049a99))
(br 42
(k 7 13 0x2254258cd40b23d1370a40f333d14220a9910e51a84fa2e4a12ed744c9629e89b4d06b415329a9028d14d4153d5c851ac4fabd22e4597b0d1364b86b1d5421345d2ed021346f22c7d1acbb428439744d10e4f9f44dae5121be9b25d1a4d45252526cf4519367d06a26cfa0fb35ccb0a9e93d4d43540975622467f9f58502426a0532514af226938d27f95f356155d4355a79)
(br 36
(k 6 14 0x28aac9be9b27c8b1a43e8baa10828923434869569c2b111a5d61a1f4b2b90ad4088a9927a0faa12248d2c66a1422e96246cf50227ab9224449f4695e94145e1a85)
(br 30
(br 60 (k 6 9 0x2e4509f4571725d2668d0af26d02ad2643ea7a1f6321bd36434ba0d23ea6d5ab10aeb84b108ab99e8ba46a1a75) (k 6 15 0x22e458393e89a8ca84410a6458fa59144750ea692664cd721bd0d22cea81075434cf5caf45190e4f4378ce4113469534453aa641bc7d5c87234932b1))
(br 24
(k 6 13 0xa15142ac9726eba12881a2a34af9765d1d412f5d2050d2e899d742675da2ae6a3a9a82d250d3eac4208d21ff5d5150d3e95ead08697aaf57cdb8b8a15348d112bd18e7d99a8226c8d2f51685)
(br 18
(k 6 13 0x3aa1a5d9125d5344d1028d13124eb98b89a8691a458de8516d4950d2e90a26a9ab12620c8825ca9a1e51a9917286af412740a6e8a20a1aad)
(br 66
(k 7 11 0x15d5350d112869467d22eae8de04245a6a1a09aa125ca3164fab905dccc5b5c9168d22e45abaa688b868a127c5b28d0d3eac426d022c845176593e86315e439651a990891f666818b92c45ca261e2e546bd)
(br 186
(k 6 10 0x5d27a4d0d67f89b588aeac5c27d10444cfa20a2428cfa86ae43e9029915e208d2aea1a1a55d43429104fa3fcba09ba28d28115e7fcd49aad)
(br 162
(k 6 10 0x292992e427c9b588975754950867d746f4c9f4aed34ae8b13e86792e7d1d5425d12e409328d1365793226c690354cabd02ad)
(br 174 (br 86 (k 3 5 0x9b3fcaf4d481) (br 70 (k 2 3 0x4dacab9) (br 58 (k 2 3 0x5c97499) (br 134 (k 2 2 0xb9146a1) (br 76 (k 1 1 0xff) (br 92 (k 5 15 0x2c8222883202a4a068822846b3541481142455353d) (k 5 7 0x4d9f47090e4d91326d493ea848111326cff3e88289))))))) (k 4 5 0x23486ab49aa1a2c9f4e1))))))))))))
(br 162
(br 60
(k 7 13 0x23440a64b105f1f5418bae41775d3e90b46440ad664c5e7a12b5d45e3a46c9c23e7d4a48d22eba536822ceaf8bc3c1f4ffbd8ba4fccc2c4fa205494ca4a50d2b8b88b84520532af27c5d17c8387137932e11427d998a09bd251f499818af266579327d3fe1e9d)
(br 54
(br 78 (k 6 12 0x12a519a449f3225451b483eda4d2ac88b1f69222c7720e5249c81a6cb222c9520c92b11338281944ca318d829464924e87a6769546322b44d1f4d281069384920caa299) (br 88 (k 4 7 0x12b0994664e27e6681db487a665ca634d) (k 6 15 0x9b08e975653a88e18a8c972a2c0a3233c0228a641d4cf28d72690995ca344c976268d69511d5a5510c57226a047112a358eac9)))
(br 42
(k 7 15 0x595351d1f44d33cbb26a8d1a4710ea5d892810d63ab241f48a2c90224a644f4ba269353ea9ab10772bd1a5b881a6c851998c9f5620e6d890f236d25913d0c892b4c648c9a5022c48120a69708b136c1f4711360a148a2a0864a4902238d270925329d)
(br 36
(k 7 15 0x16499099b24990e44d33cb14a83599e7d0f48a2647d134752c85d135033d0ea8d19e4d49a46d343e845e32815788cc9d034d84091c9fa4a5208e813487fccd030a15791c9f3885264e81a6d623fc9f11c694c96b223171bc2926441429a4911ccab28c9194ca044154b0d45d40914416928fb32ac933714d5c29d)
(br 30 (k 7 15 0x444cf4c4c923a9e8eb19099325194c5339e89a1cd7b3eb1a062b91c4c92663a46e645964e20e8cdec5d99e042544d5563a468735ee7b510568fa389422c4a370e6432a886d9c351348a10d2712c70209b20d621f50399604b20fa399c381545329d) (br 24 (k 7 13 0x389ac291648d1a42848d879171bc7d234d6b906f46b2443ca34cd722c934751727f8fa29ab926ac425549136578fa43ed299a0440b84409c439a863212a1495ae11c4256d256969d8a04d237c8b0fa4dac4b29d) (br 18 (k 6 12 0x17499a524ca750f142288d24099258a3a2e54d2c49a46834abc34a3292bfc2332740a6c4dac4149555b4d294b853b6909a3a8811a4e12653b51) (br 12 (br 78 (k 6 15 0xa11b8a9a2f2740a6b1924f4903793f2740942594a451a641331c4ac40917194a49970a263eccd03132348fb0f) (k 5 9 0x102b9144c92c44d1724cad22e67a2c9f42e562678b933cb12ed742e8e63a99e16d771d)) (br 168 (k 5 9 0x6493228c756d5344f572b49348d039a04d228dc227c73385329d) (br 204 (k 6 12 0x2e4c733cb10b94c529ae8b99e85a2691a8eda4385328c80fb2740964712c53326729386d29d2530f) (k 7 15 0x8d1c4b90ba7533c3eac4509c24c8a12ca740035d5c400a545923ab6a7a815c91a288e22ba1c92b29266518fab9464cf508999ac756484a93e519f44d2056209b58965292f62e8e66912ab8a92711195264e99a1e1747334a0411a45cccd294b853b69)))))))))))
(br 180 (k 7 15 0x1174ac475be4762ea0834a264a102792849ed248ea22e12aa36a9288a4a89142578a18ea92899a529aec9c5788ba473d535494a46920511708697f8a14a4598e844a9234a22e14ed252b68cc74ffa8ccc57834bfebb0f) (br 186 (k 6 10 0xf2a4a5259c8b4c8e11a5133325226702264c24a499524f3270e126f1347413096ae2658f03129899ff0f051e34a4a32c72b35793888a7ae11c31d3fe662af2781a1f51) (k 8 15 0x34a068ed24e14a420b5940af2008af508ff26ce1448af474e19487d27c471cc89384ad4ce648f9460fa6f93292d6549223299389b9f4694a51d13250abc48d114d54dacaf294b86664949296c16cfb5724a4cb1e061f4ff879e448eb24ca5214279164890d2991c329999290fa4495f70cce963fd1d2b294c9e7e49d1d1b47d31c63abe0649d951f4ff879848f95915e22536a309b51e7ca0a2e9291957936c727b579392704b449593c8d24cb844faf6919c31d12544bfe6622ee12af1d49cc718eaf81892a32ff15f2787d44ae8df4951711d496b249532a4a535d938e13fc50abc92a533761456c74578be47d054451d70d466631caf09fab8796348d554da63d760781)))))))))
  · exact (br 131
(br 130
(br 153 (k 7 13 0x296274b7234a591eb5ab62da56bdacae425ab52756668885cfc8cb445355e9fa3f174ad7345149478be2d6959bcb7a8e95d2d5e28eb987a9f131322bd1e2f5175c94e2e54568b0c5e895314bd2d4af689212ed72ff) (br 135 (k 5 11 0x6b9772d53d594e51f11f5c9af5324ab1a5a6bd6c24292a9a9cd657257caca196162e5713) (br 138 (k 5 9 0x282c5345fe5051fa2d2c9cc4c8989b254af30cd1a2cad53) (br 144 (k 7 12 0x8bd2c2eca37f85a9ed72a9cfcb09932d4bba2aa657cacdf54754e73431722e5454767f0b176b5a8e35caf53d3f28aa6c7d47a58c33fdb685cb453d539ca7f2509cad4a7494b75c939525456189d2e63b2b) (br 150 (k 7 15 0x1b6346ba9fd0c7fd24ae9a2a4a7e35cffa58c33ff065c4a2d7ef64fc7fd2ec71f0a6ae63a2e68a6191f6bd6c6b9a2275455263b0b1a2459666dc45251725b8b935d7a598d753e921734f6881bd66549ff4928a5cb4697130b6d858b8994d8e85ce4da525cbb52e8b2b) (k 5 8 0xb3274859ae4d966bd1866b8db89b1450626afab245d0ba2aa72b17a2f4dba795b4aebb25))))))
(br 142
(br 78 (k 7 13 0xaeaea3288b30ceaa2b6c5aa8b491b72b0ff2e65a099a5ad67a958ba9fe6e765755368b211fe2ddb6439462a54b90cfd252142f4b3099bead4b9214a79598bd167a4f4db52d414fe4a5bc5f2e47f919452f65703) (br 94 (k 7 15 0x1b664a8e5bcb53d49444d5b36e2aaba969fa1290884ab4d124cdc5ba7a92a124266e65042d1e57acc4cb466e8126e9ea4a81a7e2b424975a68db569d4c59697590ae4554c5266ba5aa925354951d374f6424867e4289b95a751b6852d61227e6dab4d73462aff) (br 98 (k 6 12 0xaedc569a5cdd314ac5c475535b65750f2d12d6da568bc4d592269884cdc66e0d13b86a46a64715368a25b4d5cc84a29134857303) (br 138 (k 6 13 0x2cd1f34488a3e9fa834512b2a4af23c9b2ccd1a58b334626adcdc4ad1f4fd41a28a344cdb9bab49095a689b6ff) (br 90 (k 7 15 0xa0a8692c0cd1206b89a3090a493c352de7aa0a4a9693d9f8a4ac6ada873d496121ae5997484936711664da6643450469033d11e8744e0651a123425d90ae41168757da29588d1759d5d49926e4245c8b2ccd148d5b84cdc10254a848f26cb9909a2ff) (k 4 5 0x45c5c9fe0eadba2cb44793d44d7303))))))
(br 138
(br 136 (k 4 7 0x52c7fb6c26e62619336b9feb515e345fead) (br 127 (k 6 12 0x64976ad234b531425a98d2d5b2a73344d5a44daebd1595358a6bc84132ad4257a6197651b6c5e902b2a82d1) (br 139 (k 4 7 0x13733c52e6e99c25311374ad0239abc32502d7) (br 166 (k 3 5 0xa28d1849ae8f11a73) (br 169 (k 4 6 0x30cbd08f1ce6341514a08813457b09) (k 6 15 0x4cd4b28eada3edb34503226b2a9e8484e51f40a96d744d4f26709a0941acd84652b246992730af4790226d2b648c94271230cc94c6ca26709a0cdc56899a3262d74ada091b45))))))
(br 98 (k 7 14 0x9d1fe89a62995c440d954d14d9ca3446531899316dc453f23295c0c5987fa3519a68ea40c8468a22958ae8e24caf4b33452b4a8bd2ccd143937246c32825e8ceb92228cbfdb6505231438897aa7a8285a46db2835d4ae26585890a92bc8d7f93aa29734d1317f93ab6a6ec990cb44e9ae15eacae423c714e9325d95ec31214e972d74c57a1765ab0cd72bd921ae6d3462325) (br 94 (br 146 (k 6 10 0xd12cc5b95a4894b10adb42d462cd3150536b92561866bd4c4d95f4b4cd2ba3a168f10e9088726cafac887a4281a2ea0d658621c9123eb926c2292d43d03beb5e9e9d) (br 166 (br 158 (k 4 5 0x9d2138522e90dd5651af55) (br 170 (k 2 2 0x4c537) (k 6 15 0x15a1844f25d4b4a8a592e951a8aab90b7a96955c924575845190e8fa422b52a6b8952e519c2bfc25d4b4aa75371215c94fb0885ae4ad7fa6f65))) (k 7 14 0xad049174ad5ca6e479fe4ea549ca669fa124c61e8c931958b917e2e85226989214cd4143d2313b176bad428690a5687d968e2ba999d616051156cab8ae4aea92ff2764609b899469fae481276820975968699a56a5d1c6b9fe56972999a30b1fe5c4ad5c93b230351244fd465d2b57247976345952453b414a93727426d3f7f93ad7212d15acb44c62627547968b2c85594c426c9125dfeb093b2d6b9a355))) (k 6 8 0xa313b411714ccd1a2c444aacac91a2275373fd921aea9226d14ae22b52125c823e6284b256a514d113657ab62325))))))
(br 136
(br 98
(br 130
(k 7 13 0x4fc55a5cb345449caf44d6649cc335e2a8f27e35e2a49d66531fe6ba265c9741572744d6626d2b2bcc335e2a6705cccd3f8f96624a9c9870d31d354ce4e8b9ae4e527899ec9fa9a8a87d1749d44d6699)
(br 137
(k 7 14 0x10d30cb923ea70d1969b62dad14b67286a4e81a575b2e2b29b68ea1a63a0695da44ba6681ad2aa868a2e9740e1a6d1b68ea1a81a2e95a6b3113626d1947895a3efe21cde26c87578ad26e3eb325a93a3f23)
(br 163
(k 0 0 0x0)
(br 109 (k 6 10 0x23446a44991cc7d21ca2a62b926691a568a8bbcce3e81c744563e47a1ec30beacf154fe6ea18a1cce3eff) (br 172 (k 5 10 0x599328bc9d454fd334e5150bea630d55468c75259390d48e7231e2a87) (br 165 (br 46 (k 4 9 0xc33fc2653f1bd312e5664794e87) (br 39 (k 4 6 0x2bcb930cff09948d664794e87) (br 143 (k 0 0 0x0) (br 32 (k 5 10 0x19240a3c59a2e7b26414c6f2bc7b2656647937265234d94e87) (k 7 15 0x93a068f29cad26411e98a1caf2e5664fd7340cff4d88f45c991ae6e53e452b0af45d66b394e959671ff37b59033fd1e56c8f59cf7ad262a29ff7511e5cd6115ed12b56653a562516115eb3b44ad5994e49cff4d9439ba5633))))) (k 4 8 0x1334fd3750d5b48c6bc2cff)))))))
(br 86
(br 137
(k 6 10 0x2cccf282599a23468a5a95b2cccf9acb44d5455aa2e68853dacd10eb5d968b54d6724c4cf81c34a2abe7fa6e515352d5319993151e071d)
(br 109
(k 6 9 0x45c48cb34dcc49112598ab2b92e6a1a568a956123338f93f42d2381c748aa3a869726891f63976ff)
(br 81
(k 5 10 0x9f275664794eaf2441d64e6791a9b2e45c98eff)
(br 158 (k 5 8 0x11a9b81a671d0d11b4a23cae44da6eff0a6a34ab5c9fe5d) (br 179 (k 3 6 0x515734b58caf296ff) (br 46 (k 5 8 0x4343455649ae486859cd42ac9924e4f25a5a448f906ff) (br 39 (k 5 7 0x103296b908f2dcf252d732714b9394b95a2eaf08f47e96ff) (br 165 (br 32 (k 5 9 0x99d7445d3986d152d22e2e5458188a2e5274b61a68c9493a168b9ff350af478ae639ff15) (br 25 (k 3 5 0x2449b126b92bcff) (k 7 15 0x244b916a91a1b1d156649173121a9892740e3a8aeb49b91d13327515234d90d579739118eb2a9aa2a2e86a7e9ca2b593fc92a6a43486afb4526e98cd44d6b615664a6caf246d298c964e2cb254d67e09d324c74dc75452445599eb98189b2bcff8a9e426c8f156b3135ab8a647cad1f2f895a469b24495abcb9928b95dd6d58c92d66a24585c6788a4c8ea4dc8f29d5e264ab235222ac8d5c9fe25))) (k 5 7 0x8516a4290da2c9d0f09b559274ccaf4f86d34533251ff15)))))))))
(br 78 (k 7 14 0x114990fa6d9468ca7b1d11e37a3f1311e47532af12b998513e98611ea931c9fb6c5bace0a1f4c39691d9292b25b254f495b0c9cc5e1a5aae41164a618369eca35a9669b2aa32a06919038ea5a23b034b64a26caf2e56a30d2d1671382a1ea70c72ce3e9593593a0626a91ccc9a947278e945968451d430e0693c764a4f51321c5d13659a8c59a3d6ad1) (br 90 (br 92 (k 7 15 0x1ed568d2bc3aa7a113439d5053d9861dd2b40d1a9b12346a9c931560775da1cab33d4e499744695e4d92667256619264d88954a061b47d079558fa5d1bc7b12d55a3a579d410d565794e8121a8ee857759896a06ab29ca9678b32a454976628f1a247d3f86a4698a2e23d66a3) (br 104 (k 6 10 0x3ea8a51ab282b5c2827d1662fd160a60545a5925acc9c26c6dad8ab59a471327e8abfc9e96e5192d3d881a1c47aad660e27921c5d1ed3d28e2a4de471d) (br 83 (k 6 10 0x51d234dd334ad1f10d96a6681a5640cfb131664c4b32251645d562acb741576d70a1c0d0f4391f89a0a51a6caf) (br 77 (k 5 12 0xf3032a4ac92724e91a1c9f226c940e1a5167a22745969a114689c7e3a11e2ba1c89b24fab3) (br 107 (k 6 15 0x15246cc499099988645f1ac469322d1544295e359462cc51205324111d4b4eeb09c4519942cd465791a4ca0654a242a4b35195e42d3e7d2064de1a8f) (k 6 13 0x4d1525191298ab30d0826d4b45152b968971317c207734f50f1d14628e3a28e267d21a4091e4c93eaf)))))) (k 7 15 0x48d2d5385561a2eb932449d2d5c986d112759832b6a49eda5d21f3d166549334adb67d14e8fc357244cff1664f96f2743da20da3ec9d321b68bae45353f25d72a92b6b4a9a9f93f1264d9ec975cb451b0509a8bab68fb275c932265af2524f1d14e469af15)))))
(br 146
(br 130
(br 142 (k 5 8 0xc2c7d2b12b436d20eab3c28d16152bad8b567c9c10a4cd2d439389995a2f3f) (br 147 (k 7 15 0x1dd0d13d6b90e4da6a9f31c5c9a20de3ea74ab2bd1e2e49b35d465b92b4c89d2dc99c2a5c4e8ab2bd7ac2a428b8bd2d5a228c994a936891ae4d9224b98e4e89d4f93347d5605d3e96a37af46896aab26a37a1d1e13657b62bd21cc75184890e5d11e8f8e46f4c90d1724e932244995e90d3e9af5b13a4c9ae3ae156eb307e29946a18e24d44b1bc51d1c9350cf64c92b50d6f3f04aaccab2bd725a946cf) (br 107 (k 5 10 0xb747c4ed5350e9ac2c853f2b659ce42ce73171669f8b323ea70f) (k 7 15 0xc529ccf10aa59464e52d29f0f2b7334798b2bd4fa194e53c7319e8f19c87ade5656d4b4cc5b99f4f8f8a6a9e19f4f21cb39ca969fa162e29f0f52d3f4852db6ae414354e1e8528c67cad729b21e09d31553a6adb1f99a568bb0c2bd66ad8a6ae4a69865bb0b214fe3e95a2f3b))))
(br 94
(br 81
(k 7 13 0x49d331220cf4f27e98c9cc3186939dc4b8693da0d7213ab9132c32445368c7c33d1548c77569a337127348a24895e688975ca3c5790b49e1a2bd3f5c93a50d3d4854b15e43a4eb3c2d1e2e63eb32129f93a9ca2a4748f15c6510a9ca42b923a2bb1c9d2663e4549f8ff2309c8733e6e54d1d504a3a83431669fcee4e9b)
(br 91
(k 5 10 0x48d154246b1ae9fa625989d5cc840ee47a747d20c7f2ad722e55edb)
(br 86 (br 109 (k 5 9 0x2729dc7d034ad0f26e47abc81c742153657956b9) (k 7 15 0xaf244b960509172849034fd098ea4e24493ae49ac252a2e442592919ac4a26caf247092069fc753b1988f26a64a466b20d2ca7a763e91f23cab4ed7257d9ca0a6a95a728aa2e918bec9d3342591455415a4c94ad644a93723d72578fa4f12a17e129d8a5a464e3e85d52e55a55725d21226c8f5c8fa278bb3d)) (br 76 (k 7 15 0x2bc4f99e8795e10e6daccaf2289f2d4afcb8b314cd11ee2a0e24a912b3314d1be8951753d21ede1666898a5adf597456c273194489862775393a8295a068785d324db85a3a8f106479126291d245669d23ac7) (br 61 (k 7 10 0x2ac5ca541ae062564e87a6c5c95663cf45592343d274d9920baab3256687081ae536459764e92edb27650e6a379b64f53540d2193a664d4db287474ce1e21d2151cc936c98a3a93ace16166951ac4e4734753a59b6e3e8f) (br 56 (k 5 12 0x21c43a6c9d0b36b95993a553d36c939ae175471bcc94cd2b36d1f9d85d324db85a3a8f) (br 51 (k 6 15 0x1a45935cb913e892d45c89f4496a751a25c8b295172015a096a329842132469224594a8d1136b99e859c2463956b9475b685087a4e9cd0429146b291) (br 46 (k 6 11 0x12e55b5c9115709282149564884521cc74ea3232ae4559224a9ae4b98a215721ae359b68591697172894e96a0d1beae49156531455668f) (k 8 15 0x9b2eca1a5cab0ee558de2129f18cab1bc7e35d092e49bab84e98e9f2ae8695063a7cab18d2aaba873d2869e93c2adae2ad6626b27454aca7b0f0c79aa4664c0d368709da6cb32ad728e84dae612db26267837a5d1533cb34a8959e84a89c4a8e4c94f49e19f3516a6f324d61a25acd46f3250e1364e9571f40d2b42db68f09ba1e9b2ad0e27a7a13655ae5093452a6d89bcd4271bcdb28f0f1219a9926dc2c35c7d1e53)))))))))
(br 142
(br 98 (k 6 9 0x24f4b4cc4ee0695a3e2ce4e8f256818d1a2a7e3453f93a644353523c9993a468ba1c2b4b94d94e47a66db) (br 90 (k 6 14 0xb4ab531a5c34594d57521ca34f44d52b45cd19389d0875393a56ae443986ab5160640cd184974439412cda15a4cf47917519d440d3d21cda99) (br 134 (k 5 10 0xb4993270ab24cc9568691750b4b21c24f06ac992a3286db0bb2e4933269649d4709) (br 66 (k 5 10 0x12b08c9170b0315922c9c324b72e4db21d1922d745b98e2ce4e64cd436cd2288ea36d3d228daad) (br 62 (k 5 10 0xb927431c8b568ad425b63c90e451465c874274874c9b459) (k 7 15 0xb327a6dadc85a4ea313a28c454893519e65114d2ad1034255ac91660e657acda21273cb444da133d568790ea64598d20f2678aa228de49a446956849cf29eab4874c9b42cd1e09f59a468fa1267a6caf2e45d568595190e2e503425b675))))))
(br 154 (br 52 (k 4 12 0x4cd3f48d4d5b57293a125b90964ab43a95ac5) (br 46 (k 4 10 0xa35c9ae61a12b525461b145aa1293ab541) (k 6 15 0x7904391e3cc369651a42ae93ab51469508c9b50da68db42b142e479a59754a909b38a6a7eb6ae4af6dab456d041d61a9e96e4e90a629271034dc255ac9))) (br 160 (k 5 13 0x27445314ad0d127b272bc692455a1ac5391e953e90a4e9ae2558a2556a99) (br 172 (br 52 (k 5 13 0x4aab49d215551a2aa92ac510d23c651149521b09568fa4293a62a42c9) (k 7 15 0x25465224a116a7d3149d16a4496650adc8527693893a1f0d578a9a6e123eab4ae8a15367a4dcab4f56a3e93a689211675d2758a12a68abc68a2f27424369f449cf29156a64508954858a3686d0b56a256359b668a6c49cf291568e4274ad0fa628db154c9144c8aeb247d244b956a1a3253a15a4ea656a512160da90ad5153450d6b8992746d1f4d10d14cb1495942b561a12568d1489725d)) (k 7 13 0x2bcc30facab5c3eb2b270ad9da16a3db456828e76ad86c24619ae87a869ba664864e40d3324281c9e7636d2135d098590d3147d274ad8bdf48691e5d93a4298a4347d12386a1e8198e9ec242753695569454242cd2a228ab31e4268b149d15e9e8fa4893d84ab5334d12d6295a11eb511ec5434988fab6ab59365)))))))
(br 91
(br 166
(k 8 15 0x856d93e51a848b2a4d70af6d952b92069ca42d1090a2a8d8f8345714d43d92e8d5c9871f99825d7253a36560f6b92361e1a31f50cd77fc14648db28d218e881a431d3267a4acc99aa5a36c7710f5cacc879fea1b5ca782a741565793ab96d88f47d2b11455456420778fa6eb951851c245193ab91462ea45664d4549564e933211adaebd0af8a8a2a5a8aa071d08d5953196a8a86a3ab92bdb63fd094d4af2e67aad)
(br 156
(k 7 14 0x4fd2315956c546ba465985325c1f48cb389830ae4af6d8832cd46226ad2ccd78aaf4a083fd555ea2a5ac4eca161ad9668a96b139a8bd275416dcb45bd372fab7c8d5315a5cbfd7b3d1a29d96a8582983e508a14b9798a967131864b9668ab6e6b0d127ad8519575b8990d9584fc9d494d519485ae42d433fc35c4c834b8d79fa2a264530a6b935c4f61ebfc4d662cc8ac3d4f05)
(br 176
(k 7 15 0x4d4c94f46493223ca72b66ab50b2ae4d72b4ea2a96536f0a1672128c91a7e90a07439a96a2426da8735aa84b9671348d699eaf459aae2b4a72cd9213568d0c8f2ccd75ec34ad8d14852e9f91950d0f4843fe873f6b94e274bd59c1515)
(br 181
(k 7 12 0x36e76af8b34c5331d23a9aad4539665693d9a889ced5f8ec348991e24713568a344d66167136baf4ad8b9959ae53a7f05087a424295b355a842cf44867b552d499a0695a1f355e82d57b2354cff27f358687b3fd134c42f8f689c8c2653a56ace3a2e487d6c41cfc87a6ad729cb382d0d15)
(br 186 (br 138 (k 0 0 0x0) (br 161 (k 7 15 0x3eabe539564c913156db56c743a90264c3447d0f1151d998973ea122b71336c99568ad9f5092651e4855b4fd696885f58c7323e87c4d6644daebd13f48d319aa3a649325ead44b9665a4a72deb39995935e7e4fcc3958d77f8b387a4305) (k 6 10 0x2cc89ab4ea2b48528d32afc748e932b526a8ec3410ab9899134851e44da242487c4d661ad136baf44ad4543e266b94f05))) (br 191 (k 7 14 0x9dae2af93244cdb56c74539a22b6899ee3a9aad45a95a2433b56490dc55f8e86dced7157e6b0d2265a53147842c4d5a4d56611d20c4c4c9adaebd089959ae9f94f0513221442cd4c98691d2272d36d5a1725699484aaa7527a6d946aaa1a851892b613355e989214991c49aa3a4ca84891ac1e5ae8f3448ea9cad5a95b1a34535ca724eb34fc59949ada7f0f4860b43) (br 196 (k 7 14 0x12110a9ac34b4a7e21486d553559913485aebd10d42a6aad11391a7eb52b62b6b995a7e6b94f0502aaf6aa3a886af50a27e599a284af66a1f4992f53a4b456e26b3ab29ecd55a17695c8d5b4fd6a345210b999a4f5b11d0649d5ccfc9f93e90b5ca70a75c8e655a1a2897a4c8ea2653ab382d0d15) (br 201 (k 6 12 0x13a263215ac744b9670505d5a8b929c4494eb582882912b53e93a26a869757b9d1355e9138e92782a145e8b3828a15aa6425b3547626c1903b388fcb50f6dab515) (br 206 (k 7 13 0x9e9b65ac748e95f1d66b0d0db8e91daa8ea9aa1a5aaf493a569f9126b94f05089a42b59a8ab2647526291932b58e91d554751aeb520684a425acd57a1d4426be558eb35324bd868d10978f91287a4f5b4fc90b5ca710aa0952539323e8ea2653ab382d0d15) (k 8 15 0x89a6282ad45aa751523a9ea0a59a2abd32429c7d49cb58e837a129aae45193ed127a35b5c899af1d5e93547444e3a98a6bb18693325cb34fc9f8d13d8b94fd2e59ec44352ba1a7e9a9670f82a2a1b71d1b6bd26a8ec344492e59a7e87c1515d3a144b8a72ce0a19485414b35e845a06891dca15aa2a991438ea1a25a8190abd266a2a071d13340eb659a6291cd6262f70613596a1a81c4ece8a8969038ea2657cd49a9d485515156d8852d51526eff4245a8b5a1abc42a6aa2ae67aad))))))))))
(br 86
(br 156
(br 76 (k 4 9 0x282c52d51522aa5d955909b62ab34d5153d) (br 70 (k 6 9 0x1173fd7d6952d4f44ceb28bc54315b62ea7a51d341145b42c2d93e262e868cb5152f4c56d8bd2d54735) (k 7 15 0x59c5cb6c5599f130fa3fd653a98a1fe939749198a5983948ccf2ccbb130bb4b05f522c72ae2644d0f47d235c9ff750ced856f54e83599a83fcbabaa97355669a0cad2a14c5045d3cd1968caaccd61a26e55a1b1311e86a76af0d2acbfd318a8854567abd)))
(br 171
(br 161 (br 154 (k 5 11 0x23a9d9fe84c8d2b45d3f4cc45e969e9b7032b2b3a7b0f) (k 7 15 0x1272d47fabe2f4c99dc4d0f46421481b15651769645d4640db6524b54cd1740e271d0955e90aba96a8ecf46884aee32357d3b45d494f592beaca5255152d3f426b21b7034253f8ec3444e3aa9a764c53f7f9274feb345)) (k 6 10 0x11945c246624d4a78794b2cca7848b34254b5153f8bc344f6069fa671d2624ad3b36e3a45e6687b143fca38ea323fe1f2d))
(br 176
(k 7 13 0x43e8244d19b296b2d3144b4c55d5924b53db8aca49d094f6b30d193450b928d3b59cdb3fe5a9fa8a44c87bfe6681cd4c0ada2bd4b348faaca8a4882bcc5469331508cb6c5ea8cfa2a8c526522a2cb50f7f92343d4512d48e964b6cf155644aa8a8ac353d848a2a6b2d4f5734d)
(br 181
(br 166 (k 7 13 0x2de419670910d31cb984c8d3f4b453a6e91ab73322e96cac4ae3a9a91d96a12a7c2c84a1a8aa76456b22e4af6dc3c4f46952e3a84c0c28c839b90d23286cdc87d3d1e48d3750d4b5153f4c52d43d36ff) (k 7 15 0x9b21e2be2651a966da7a8d174690954265a4267aa2a2e6289b9ab244ce6a62d649891336d4b255334265a25481d967a263094ccd19aaf42f4b589a1244d2b48d0f9aa7b411659696a62a8a990ffad8c73fc9e965a5c9d2b1b7034b67e40d2d988a5a7b27426471d))
(br 186
(br 161 (k 7 15 0xcf122ab27c4250a2faab24d2327e6a69206246db44e5a40c972cd3f48d1733e6a2d4d145d0fb2899a3281c744263b2d3169a4cd4d43c33e6b2d316827525612384a1e68a67415f66a629094fd038693342499d063a23b3303adc531ae98abca82a79f448d478fa7a87a265dc24d196af443e264cd0f579234cd0f40d1784891c253f4cd0f7fb2487a968f9b63fe268e96a5e98a99) (br 142 (k 6 10 0x51515bf9034790d4c4f74b07b5166656d2b8aa06db0b9282bd45c59aa50d3a9334294f5b55b8aa8c2cca18aacb3d) (k 7 15 0x13709314ff25a68ae486a565ca7a24657a2b4f21659cb391a1e5e69709343319688fa6a96bfcb94c4a2bd2466da7a62a2b4115ea284dd4b4c61a63a5b234cd0343c8f8493f4cd7359c8ccddfec912a136ff2be2aa294562a7a99)))
(br 191
(br 166 (k 6 15 0xa5a33355153d4748e82edfe27d368eced358f89ea6eff15e7fc364695a2f1522f3f17a3a9510babd9aaca628ff8ac3c514db4f63a4f6130315e7f87fc56961fe952ea9e4ec5c93b2342d472d) (k 6 10 0x59464913b2cb489ad45ac3452e4e52e5a84c7405d8ed2d1393a1e96b1444cdb8e884b24db9daa67f85763a9da2f27acd149e91748e129f89dc4e1e1a220c4e5b35))
(br 196
(br 161 (k 7 12 0x1274ac4a8ea42c342f4c95952a32cb45653d9389929c5596c7459a9a474ff84a469f8db4f53f81a1e4fe1a29b3329d0996cd4175138ea822bcff6491d32535434ea4cad44b5036d8ba9daceac95e56d235a626c5) (br 81 (k 5 9 0x4353f4752d59418f1f43612919094d95e26caf31dff15) (br 158 (k 3 4 0x23a95a068f) (br 74 (k 4 6 0x16784cb423e1223dfe57c5484a070d) (k 5 15 0x3fc7b1698fa3291aa2a5a7e81a5a4cc8540c55c563a4889aa5b1f4ddfe4555e4d51d59572db)))))
(br 201 (k 8 15 0xd6a0b14b52268ca9765232919fe59d373fd234ac7fc7e5a9f8ff277131925ed661e44e073508bdc662b2aba32692a8ab243d7b36d4b4fc22691c24d1b8cb5039ac349da2e40e6aac933451fe4d4d12ce26505b656c2e90ab294fa2d2c68a2ea3939358489aa631381c742bcff968c986a2a4d5514fd45474c524715ac91d23e91a57154fc7fcb69615b52e3e9da5685a1e91cb455a3a5788fced1d4b50f4fdff1523b036d9454747fa472d1ff3f136578af31e462bcc77fc55474d) (br 161 (br 98 (k 6 15 0x23a86c9c2b691c75414c48bd164e9aa5a81d2d6717499a8a968969391ab4c4c8991f7f91f4352b48d139691d45e06db) (br 94 (k 6 14 0x1724486a45d4b4fd03b2cf487a674d1d44c8993450952d2a594eb2d15d3449996c74167134766643e2e2e2a0a922eadb1328c4a8bb4b21f591933d27a29849094fd2d43da335) (br 76 (k 5 7 0x55c744f5138ed148ea827515e7fa8a64aca951234d9feb5) (br 142 (k 7 15 0x15fc0abaadccd094b4c088d36d3d44c8b4529a252122cccfa295436a5a848d131cc927b3f33e8a65135a5859ccd036da2675266166adcce8a4ce7e84a4e4d72a851fe499922e8b926d4628cffc892740d099e8468bb27426b289ad4a5a261767a17424ee2753264e36d1352e5b65) (br 160 (k 3 6 0x13596b24694f54d) (k 6 15 0x1fe48a962094b3c94b5194b288cf1725aa36266d9099e85aa5ab9424912ecd40eb2d4c66a6905ac3d339ad647fa668b917a2a7a4294b44d3d13b93a13595a881a26a72d6ca4b4b525a84a6e6ac9)))))) (k 8 15 0x48c4da9627c9b6dc7c8313a55acc4ae2a4dd1f42d2b40e964ad0b4d452e3f2d26a86c3c8e9fe57c55036d848a128f9fea5cb50d15f154a91d4ad039ea3c23e2a6282df1f4ccaf4ae2a87a068f6d88f22b594a88ea6e95a068f9e99c9192b43d1e47c7f90d8fa0695a3e961e6ce2f515087a2a8fb39933522b594a843d36419764fc7cb305cc7cff8ea32868b6c74ff8a92b87a068f6d891a571511f91a6f0943c1fe48973334b50f8f93340e6e4550f5990f95b6ccfa721a8eaca47535a2a7e14b84972a2a6b1f4651d9688fc252329e53cc754e469b2bc4dd7a4d95e63bfe2aa3))))))))))
(br 81
(br 166
(k 6 14 0x1732d4d63e9fa6e999337fa2e246954f5172151d68af4468c95ea429fc346791f2758657859c7e662e5ff0511f4f5372cc9b3457a8a91742e0b39)
(br 171
(k 6 13 0x9f89f4fd3344cff45d6b1d1175a93a7fa3a46a6b0d136479192321793e47c9d3345d135991368af4b4ab69f99f052aa13659af66aa2a7a565358684ba7e6bae4a733e0b39)
(br 176 (k 7 14 0x484baaa6b29fe596832d5145a93a99a7ea291348cff246b596cd44ed6f4fd175991f45d4e9ac349fa767f8971a28b932b333e4e23eb34fccf90c144e89a9691a9e93216a4893ab30b5ae93a96a7ab922ea7829058a85a9224eace811d424e7fad50248c14691055a9a3598692325d15068cd52d415372750d4f62621a8748d3d93acc48d3f2babaa5a4890a972ce6a2ce0a9eae57b39) (br 181 (k 7 14 0x42cd42a48527cc791ab627c8f59a6246c7491a268b9fe2cd318ea6b0d096a7a8cc9d3311f1345d662cd3f13f2368af423ccf93a6619f274ed1d4d533899ff0512d9a91a9e9324fcc715e47a7eb333e0a2362a2d49f94e5999f052361a26f234c48f454cf1674dd0d8993d4364e4367698acd7b39) (br 186 (k 7 14 0xb509b5ac850911f48cff5acb49525a45e3a90c349ba664dd3f5bd3d54c9d27eb9919fe8b859c7d1368af42f49d8f91f51d3f999fe8ba43050b34e89a2760a4165a9e867ad50586a2a2428fa6291ae498acd7b39) (br 156 (k 7 15 0x2ccaeada5d1352d1a24da34994f42d53d4b49d599366b91a16667c5d4f0520a9a91b15059a2b13144a9d2d6a54e0a416fa41422a819aad6b22d4a9284d146c3427537436264653d93a6204291f3315d2e9fa465bd7d59cd50d4f459c15721135657d9aae493a3cab54d374353d455a2bd) (br 76 (k 4 7 0x5ac7445d13599867fc14bd) (br 66 (k 5 9 0xff45c9ea3298a8a6493f31d178e8d186c9ca0a3a6491d4d57b09) (br 56 (k 6 10 0x3fe469896667ad45a986a2a745a99e2d5664ec142d61a22eb52863ac9065256462268fad5174cd66bd) (k 7 15 0x4d48d12e9f9129099e5993a4696b0532446c349aa7a8c9a2bd1173456a86a331d212868b51f48d2765aa0891a7e8b99e59ad4aa9669d8e859ae4d12d48d186ad9669d82893d6d694fc938ba89a2eb333d7b89))))))))))
(k 7 12 0x282b2afa59a628a861c569a4ecd75952744e5ac52d436c6b44d8a3296a2ccff3462a2467f931bea9ad71ae98ace7abd2268a82997656d0e4ad5f270a9c9e1e8aa8a9b1479e90f13599214fcff2430f13d59a9b1744c4fcb5ae44d4f05)))))))
  · exact (br 74
(br 131
(br 138
(k 7 14 0x4cd6b52d5b06147b3a629334b5374d52b3eb0c4e9a955b5ca7ade9b887aac81274fb130da5697a4851f0b5185522f693333e8aaff266b5ac6ad8bd41535618ab4de262adae19254e9333495357fe044ca6a2648158535496ba2a7195a69a23e58b0d13296af5693b45146484b5184a35485a946a9c493713a7fa6f7f28e924dcff64c743fd539aa8a8fa4a325559b9375865a4d4ff5153740e3b09)
(br 130 (k 8 14 0x1fe15361a267fa4485a88b92c4a7214a6a468a2e4ff08fd74ad5cc956b3307d2368a2e5815aaa292c3c40a8a399612b56a368ab23c81b4b324c8ab1948f5491230cd72bc2be87134cd0b94892a4c891024989a4496285184204c244a4485a3a30912a95ccb42a4b55c8b9515221634b58c4cd4d0b6b92b4cd861733354dfe30d45216d72531d3fce207a99aac2e487559ff531ae5cc2c618e28ecaf862a25d5143cd84619634d49461a3ab0a8aa99fe949c75235caf30cff5ac2b294aa74f30c9fad6ff55ccd6342c4752e5a5532bc78ff35c99b0d1721) (br 142 (k 8 15 0xb551485a7e13a38af59d17247d86ad6d94f0abc9afa2d56f4328f0b1723497a64caeea1566dd0cd73162611a5e93ab91a4409729bb24ce95b49a59332d0a92bd8a519925c96e17261244995e9612f45c974715ac845c956564a3c8490ee490e8c5a256a3a47610b8a3cb52915eafcad23bb8bd324a19aeb9a5854a748f16b4515f2937c0c57891485561ac7f51a4a28a96a52919175666b4347d5a22f4b28d2125a9095692a6aa2a526b1fc55a9d6b09) (br 98 (k 6 10 0xa9274bd2c4b51324e97a588ab2753554b0c61a444b4815889d4b6524a57aaf1292648da297f654612366b1303dcd642a5a8a9f9beff) (br 94 (br 146 (k 5 11 0x2bc871fd1e8fc248fae44eb0c4a612d71214e9224288f4de13590a9ccd378496a9f89742e42ff) (br 166 (k 6 11 0x47ace64a3246c253f1092e4c24e923212120fa8f984b15c8b948a6e224612c5561226b478b92453b2d) (br 170 (k 2 2 0x2c72d) (k 7 15 0x2267fad4478bed8919235373255aa4c24586ba4ba972113a5a847b0c4eb5c51c4c4d529bac2492244551fc3fa52b52249aafa28e52339845191e9d1a8b52c49d07f89a12a330cba1854b3889a9434dd4bb0c24238d63ec4cd74285c881d0d4784ca494a3284cd50bd89132126b1fcb1569332d)))) (k 8 15 0x4723c23eb6dac7c4e952c310a5493a61d1457652a69439aa964a64709081175865ca444cabc579225cc4c5252d4266a35d093fd9210940d032d6357d94884cb49d588546c28495b354682c6ea426c32d2b6ca17254cd448ca4c9ae89113596c24ffaa835e9284cd5291299693ab12368ab5162a099213ac32444cabc57ae448e1248a7eb3bfc84b02aca8a48986515fe579328f03bd3c99dcd727f98648c7d5b25))))))
(br 111
(br 138 (k 7 12 0x7fb24af414b12643fd1364a6a829544d95e7fa26690b14c95a92afa3fcafa6847b267a1625196a56b25494ed14465895a5490e4695898a5a9f40f2a4bfd6e5a8b528cad2dd931d2e2b288bac69a9aa3b09) (br 68 (k 3 4 0x12d12234c149d) (br 75 (k 5 10 0x648ea5591a5885ca131f44e5a4fab423d525391a2a562c516247d6f05) (br 61 (k 4 7 0xd644c81adad45ac144da26439524793ec5) (k 7 15 0x4948d2c4c54142d4b91bd36439165195605b1852637a6c835794e18a35a6c9120aaf12ba2a6f1d04b5371f2bcab568612bd6ab926eff2f86d24e1571f9da568ba6c358b54d8ee5196eb914eaf12151d36ff1382d4b72c48b24cbf1f3fc7729c6b3f20aa2a428485c9629d315054b47f972b54867e51)))))
(br 146 (br 138 (k 5 9 0x3143cb5c58e0410a9d1864dab5934527a276bd11475b88639fe81b269ab28ff514ad2dd6309) (br 145 (k 7 13 0x15a544912bb1d6358199a7e9d5a48e981476669faa2b515d3fd3a2458d6056b0f06b42946124854783aa3c6b1dc9b47c9d9164da5c7b1b55a2071d2b56b0905c912bd2c4993269e0e647912bd324b131e132d) (k 8 15 0x10b334b50b09e2b4bd2750b0f11f84a674b16f031928c89140ea22468a1b4c92e49d2f6429688540c1d4f2488daad84d348292113b8fccd0343d173da4f6925a3caa28e9229093a5a98a4cd1740cd72073b474ff3d92d484a2093939fea2a14475273fcd62e527474918fab4bf3f087535035152249d034e88f2de4247d194165a12256c7c4fccd0349d6984a5c9092d4248493796a157a2f4b72356a4e8b54249d5193289))) (br 91 (br 161 (k 6 9 0xb51053a97a5a88f3f885359ec0ff2d4f57a1ae3a23c6b4860a97212429229e8429232d54521828d72456a89) (k 8 15 0x42d0321e9f952819ec5e92d569138ec8c5553d5e890ae4813fe0a8906b9596789a5c30a1289986579221f5454246ba12a2b25411fe618792155e44a6463ac62a4b50940c971ac264c9424f229d5230c563a2126140d3d0d74dcab23e132d0ff8487f47c540d24c91230ae52923e5a9ea2a850612265a915e85763aa9122958918ed145492247d132d13b8fa5685c845587d474af6391e47d3b35d3f7fc560b4d)) (br 86 (br 171 (k 5 9 0x11d44c9183fd9e272d4fd3340c81a1e4152d4b897b4a7e22687a125acb5a54d64743) (k 8 15 0x1fe85a674f20c96a6630caf8acac7fc4c12389a8e9fa16959ae5a9ea0a8ad9c2134f4de4699a56859157fa3cbaa0a9a97a0c74ce9eb917345474c317a9196a7e5d4a3a472d25abd8486931d133fc4654f61a267fd142ba95b25496198e5e8d27fc7444d925e963098ac7c47e5ad2891b2a7a8291f2131345d930335463e9dcb50343c84a5a81ddcf6102469ec87a4f052d4bdb4823f4d43cdb2d12d3da74b5288a88eb1d4149125a4da06879fe7b9f83d9fe34b24ab1d48d2c5050911fcb196af44b54b515355a69f0927d2e2268f91349f4a8496b2d0912d4c796a131d1134750f4ee5a84cd64743)) (k 6 10 0x2469f91335266849525467e91a9b1d25c5591e8783fa2451102975c95e1367b2256b0516f4fd0f19c9f1fcf626c830ab8f8de479ac30a124d1fd2ebd))))))
(br 94
(br 156
(br 138
(k 7 15 0xa9ccd0f484a30a2969845a85aa05b962459308b2afa2c31335e82490a423e86ced4f44d4665a7a59226a7a767fa64ab950924c8d73fcfba90aa1133fefa554c8248c27d1c8a22aa3edf71216a54d4796a327d9aa9b810b1214ad27ef6998b126c9f5a8552b4612154709)
(br 146
(br 132
(k 5 9 0x2b228a14b909f42ac4ad0853287abea5a5aa244287a309128d10eac94691)
(br 72
(k 5 10 0x13b6054f3fc4293aae96b595d499b022e986a7a7696d2cb4a7e4fd332129e61a762764ea3)
(br 92
(br 144 (k 0 0 0x0) (br 48 (k 4 9 0x155aca6a94b4a28cca851452d) (br 150 (k 2 3 0x49e8285) (br 36 (k 3 5 0x2fb4f3fd3b27b27) (br 30 (k 3 4 0x20e4cd0adb0a2a3) (br 24 (k 4 10 0x2750a5896445146652b48d22451a3251) (br 40 (k 3 6 0x4f4a36551962535) (k 6 15 0x652345d0ea5a4a5a7a6d9628d5044b9953a00885174b1068a32c53dae8322747550465129641950a275411957d2e8ea89))))))))
(k 6 13 0x6d9470f40d274b52112744ad43d91262889428519945110e5894656a14320a23295a19128448643918857986db17461a8c7a28c7fa4e449ae8530a4215ebea24b348d6b59))))
(br 158
(k 6 11 0x2fa9d1191fca343d69b29855a555ac96d5d484cb44c97284a34a7d56528517584a424e9d444d9651a12b5)
(br 134
(k 6 13 0x4b8f68712ea6c851316aa6a12b11225aa42b72169ba3e50484afb35554b559ad2a695949e7e4ba8c36c8d5646b1fd4d4890969484dd50a0c258c24ca3aab4c5)
(br 98 (k 5 7 0x181129899b69118447adac0a7448ab289afa2c55b35) (br 166 (k 6 9 0xa9a6e53e52855542a651428c221484ca65a235554642b55594cb5594887d2e4aca4642146b9196aca453b35) (br 154 (br 86 (k 5 11 0xe481212968521e91a610b142e14510949566d8ba359690a46840cb541464b912485358fe91) (k 7 15 0xb52444f93621d3a9089b5a82ad2e6b48522cb174438d6908aca125caacc32bc97839ec4596613c6b2c5968529641e422adb68f24e89a12103611fc9d23cab69c9fa464791f59ca553b1858d8449d6348ca76249c48dbd61a4846c2459b0a91a4459a748493a652d6faa30af27e262e8d62bdb62e4af24546b7)) (br 170 (k 4 6 0x12342c9da9e938db2dc655cca595) (br 90 (k 4 6 0x89d94bedd5952ea84923292dacaaea1670b41) (br 66 (k 7 15 0x2e4ad5b448d4750428f32b169d72204972b6c2a9d95371729b90228963c52cad6858d96c24ea6fa5089d95724eaa69be545856f54e83750a5c4d4f49d09c28553288927ea3a9f85b68a7e156de296d24e84adb85d290949eeb29) (k 3 4 0x25cb122449)))))))))))
(br 131
(br 138 (k 6 14 0xff0899f4893087d204592246d4b96a25e124263aab11d425565699557a3c4dd02a995647a8c4cdfe4090a9917d53535c0a3a9d) (br 132 (k 7 14 0x5bc90aa73352c28d1f37156488970d6af28c6112eb11585add525176fa12eaeaacbe0fea31669bc4cb156975a4cd4486669b83d6345198451a14919ab2a4d491c283d144c921491baacb4d1479494bb2a9ac285196365918488d43e8a32c4ca490ca58975b10c2a5962ad0922eb62552524091ea5ade9ba166a14655d856a1632392cb411640cb5291d6ca14648dd4ad9a9379296b1d) (br 90 (k 5 10 0xd72da2c904551467d20a90a4563192215039492982c4c64a5290a071d192ff) (br 144 (k 7 12 0xb3154a31729d122468911c48d51891578ab18a928e2d764d3a610990c4512253a274c24f1434cd2b82a9a3a87f9bc95d863a1b6559969d2466a2ac7b32cdb4ae4a972aa3a98a3fcb9828895e4c92e66a2bd4f92d2c62a6e3aa4b03) (k 7 15 0x14b116a344d0326b0f2266ba3a5c84b9ad4b225551150331525488b918a35a44aa23aab4a4b907d1a929568ad1f60aaa98a92a44c253432ada24461b08422ea9b351922ca3238932c54953a56d1940ca5abc12e7f15cb1224ad5c862d3c57d0e522e53a53e6f1312e439165996e47b5d0b2d)))))
(br 101
(br 138
(br 146 (k 3 3 0x693fc4edff09) (br 166 (k 3 5 0x12344c90a6aff4749d) (br 186 (k 4 7 0x691047d13a86c4c9abfd1d1ff09) (k 7 15 0x691f513242ff4251d06d215fe4793a991fe55ab41fe55275322c8d244af2b4a13610551a64e3e927585357f87d89a122ae3b9d14b93a267fa3a84e4c154691f64e2976b7f8ff436263fcc98e8ff58613892c2a9a26302b08fa84a3b3d4ed357f913302ff4753a4261b7f))))
(br 132 (k 7 14 0x1235350d27a8e9d493a5242ca1ca54d6542de52a6dd65a4a5514ed3d4b61a8504f91647a14911ad664494356d2e2142c55a8ea9343919214652d11ea9a1a7fa169b3513658946b50439229f22ca323d661ad1227694a6696c7cffa692e0d6a32c64725) (br 144 (k 6 11 0x13b351ff252d5051595c9fe8e91f4ae9693cfc3693a4d5224da3a89a5c24f3b42cff92844a6cff2e60a3fd275ada467519aa9295aa6b2310b3fe4a2466b4d) (br 150 (br 142 (k 3 5 0x555134d494ad505) (br 137 (k 4 7 0x2755710a4e8b955a32b326b4d0854d6e323) (k 6 15 0x43c4161e91a9643d192ae9eb90a352d729121691a1a1475b55d0f1b57211e852d4fa3990f47d054d858a0a36ae44e28c732c5051e9561ac6121c8948a3327))) (k 6 11 0x10f1d4ed1323a89a44ac8ea8991213eb3226974e91d43647270ae923334353b6912221b6928c51a464f3f32a5c96251a2648a0b0f226325494a42acfa48a248ec8e4e44e66b5)))))
(br 146
(br 138
(k 5 10 0x9da8e6d9477110a9918135d27192a6bfd0adeb2a1fe852b4c26909727d0a5a9625b95a2154709)
(br 144
(k 7 15 0x212b3234b504edf566991325641cc4f8fa567fa068fa6a240c99fe9b1f40d0f479ec224b9369224e8914c8f69711f4cd0ba6a8c8fa06b71225a8449726d0d2176b2911ae8ca74b5478972d5476909d4c9473f)
(br 132
(br 81 (k 5 13 0xb34b572868ca2bc9b358ae851fc2bd0ab12d44d9868d0d646afa96a3291) (br 88 (k 4 9 0x133599121fd334b95a5789746a14b5) (br 86 (k 4 9 0x9699299a0693a1659a7a6b) (br 91 (k 0 0 0x0) (k 7 15 0x11e2cc972acd74b085186964112e4f2479111fa59ec25e962793f83169a5dd425d5e4fd9c5a9565d06b5992ea68f62d4ab2ecf42250a3f8855992e21e9b1ff430a1a6644a145747acc99a063da5d5e40d56db)))))
(br 90 (k 5 7 0x28c7b2cd1d24659d645a6b240d22baa3b2911e4896e89) (br 150 (k 6 12 0x35a0a58ae4a5a7a82962d730c85a473b0c92ded22c61e12e6b51c9c215721728544992612965885f57341465476054da790b9da4e9d20a665050e572448d216f05684a3b4a3291) (br 66 (k 5 8 0x2b293a674b27e7fa670528c2d94642d1f9995d166a1bfcd749e1e43c7f5d6069d) (br 78 (k 6 15 0x12f336d90e8f124999742d8fe4891f999ec715d499cfc1ed754fd0e575b658c3c4ba7e58c9c93a1f6923e87a4ea3) (k 4 5 0x9927e99c1482a324ca1c93a1ea3))))))))
(br 91 (br 166 (k 6 15 0x194711147523444c5425a8cc54fab28ba224d21e88a224ea5691b0914628e1299a7e81894c4c57a8e5a8526a0726117489115559684bcd4459094691) (k 7 13 0x414a313511505309054493b1472705f4b96691c4c35b5d0b2d1462a88a32a0a388ea46859c14a1a473526a8e9d5232127a91a3a1472d565514653d428a1acd239ac2491a269f87f4f8894fd5651ad515)) (br 86 (br 171 (k 5 11 0x27cb389a5687a7e91913a6cb48ca168e9754d6875d13d4b51dba9233fd1750e6b09) (k 7 15 0x10a6f52ed0ad228a7e49d1d59885314b191cb40feb9465294ce2617242a323faca1288a44d8b2d40d234d20a2e4b116248aea856145522658b1494932a4c165a6d23a29aa7cb58525ac2a470d428b30b389a6f5b21f230653087a28e85a2e2ba8cb14cc7f428ea1055928c5d48d366b090db44dfe28d1e425561921ec261b15)) (k 7 12 0x14d43421e6d96a1a4353a27687cb4ab5510f253130d7239693a4b533a692daa8b4aeb2d22ea6a470986a142b6a69671348e5a8793348d0f848b34fc9748e4335043a5d3f2ce5a2653f2ce430521e4a46b2756643d21426464767eb5)))))))
(br 98
(br 131
(br 142 (k 6 11 0x122438c25496a0fe5ab26962a60b2d192549b62ad2989945acc0c276522484693b593c992625054a4453249b985521e49d29cc32ac1e4eea94cc84348a93c92164835296774453315) (br 127 (k 6 10 0x1252a244d5347e8a514b19288fa2294aa60b3315599a522c48d2766a132ab54d0b92a8b2109fd344c9637d1625f998b18f93351537908439625ad4d3392858aa5894666b15) (br 107 (k 6 11 0x14b42c4c90246a2a4eaac3ca4282abc8aa723ea5a54932514812a50a5146d0f442cb52e46ac42349d55922b5) (k 8 15 0x2834b4a521156b0a530525a3eac4169ad89695ca50e3c86d0f48c9532d1f56290d1458a4282d642c5214d455c14fa1f469ca8234a96dcb525485054893545d6325a95c17022c5052b6415b65cd574fbb890cb5052e28194755ad648eb74fb6887952db09954a2ab12529ac868a0995595e58c8490ce458c0eb2c329aa08a8a42c91445d4448d9a9412662a2d2aca04968fa56ac48d11a9926a99c468a5750f484be93a5698657d144868b4d166618d22cd2242d5f2d25b059484395ea70ec4730cb39b94f4dc31acf330fa538be438d27f10e4e9330f2bd5713))))
(br 111
(br 138 (k 6 12 0x64a6a538369033b58aea9095382a6c58a4282abc1a66a588b1a6932275a94368282c4c486762649d9990647ace325114d4b14866e2c69e4cc972749989bfc266266da431d) (br 89 (k 7 14 0xe63e9224ea72790854d92144d0548ca42453a5928a969a41231312321a29291fe94a33218292196a6416539899322e8993ca0a811325bc3dccd5b0cca78989d2d521278ba2d5214b60a9f0818fa6e95a2e19c9f23e731544d97c6926a82a447d8992d4863a26636d149d2a5217fb6c46a4e3e8f2429522a5feb1) (br 61 (k 5 11 0x871b64c90e9b24c26e2643abc1529090a8311e263b93647a7c44d3747eb6b5) (br 75 (k 5 10 0x44c9d11a9b1cc8727c4888d4da9c1371343ac45886b26e268babc44c8399a42ff) (k 7 15 0x296dfa768ba063590d4653b40eb69b1212c44eced368ec7caf01ce769b8fa9c578b1236267f89da567f91f40d3b2f88e1fea2a4c8d3ba6c8321c8b136af29e7e0b193a6e95a0617dfe234ee9b21c8322caf536b66d)))))
(br 136
(br 138 (k 6 9 0xff16d939fea2d2ca6a5a4c95ab108fccdfe5564e6bc14a2ada4cd2543d3f29b377fb6c2650e266a2aa4ad205b71d) (br 90 (k 5 11 0x8fccd03043d144ea5a7d899fe8e81f47339aca0ab3296aca0a58cfd23) (br 156 (k 5 8 0x10d15224a9a3d8ab4511335d0b2d0992ce262bd1f25d8693a469d) (br 150 (k 6 15 0x8295a10eaf2acf61ecafd0d7f5dd6f55d2e57c4e8c29f5994d1f6462ce6f130d621c9b589238982a566695e5292660b270af25e2695a4e91a1ec315225c852656282b5c6d91336d531d) (br 78 (k 4 10 0x14d56e268ba3e479254fe0621d3f93a1f45) (k 6 15 0x30293a7e87c142c4d2438fa6b95e12f1321cb1548a91e91d248aa5348d2a44736854ca53f4951d818b32bcad434a91245515a469b53f93a1f45))))))
(br 86 (br 156 (k 6 11 0x132db2c445499a288d264fa2ac4d591238988558c9c89a4e9120649646588990aab18ab0cac8f2af) (br 146 (k 5 12 0x28a96a82a8b2589193694a45a8b55a46d938bb59186ac864a83157fa3adb4148a86d61a5ab1) (br 171 (k 5 8 0xdb5dc87d6d692067b4fc2c65a9fa1f2311336d052c65a476074d) (br 176 (k 4 9 0x49d2d4545d136619fe87a2adb29b05564b1) (br 181 (k 6 11 0x25a81acc599b5a128a86da481a5b3f43d23216919354fd53227334ad2345e2a2931342e5a2be074d) (br 186 (k 6 9 0x588998992227d05579feb315e7f92297159939ff3f132455864b5154fd3648886c4d594a4754155e047ea47b99c55ff4d) (k 8 15 0x54489a829baa245a57152172d1b7030c246aa2b4889ace6db24994162a4a6064165a7b10a45932414f647d175052b3393b4dd2b48e5a85a7e15f132c606ace4c11d99a57058a9151ae8a4165a81a3ca68ee46919b482c505b491b134ac89963239692d474b141482d4482962754ee4e29f1336cb18190587d0c8e969999130fadb152a4a3305264b18aa1f8913548e268296244d4b21b6956d3f48e4e8796736cb181923045b2626226c93c932b3861936c9265b6829631515f3f0c989a0a58cb69b7f))))))) (k 7 12 0xada347d22659d344693a599527b113be91ab2913a689758cb45358689c541b64296879235231b56a8a8a72bcb34e84ea1c9f488c92347911a64d646b89f25d5e455feb11fedb428912ccd7474c324282abcab3d91524e4893a23494a75fe2463ab31458ab0cb12728e93a8aaad3325)))))
(br 90
(br 131
(br 130 (k 7 14 0xab23d292daae95abca6a90a5a94d144a65a8b92d47d17a29458792951642b904391ab99685c912a4cb66a234ad4b6528b857aad290fa9695a46ae6666f895aac95d162b130a0aa31f1671399a4a4cd53908a928a90da4898abfc89844aacaf2c65a2acb72c64223e2ad70934a4591024891ab92a65a2e529908a98aa4b1d) (br 142 (k 7 15 0x1572d4251511f35efe8894626a92a1c5d28e122c8df425993c9094b4a35c887234a35486fa1281a1d1764d2c2e4c92a65aa8a8a8492d40c43947091e443946a910943a2ec9a5dd4948b916451b24a94a65a524a93262b130ea4e9464696d554649f432b6a324fb892c27fe74ba4a4c92dc8d1a8512dc3ea34e321) (br 138 (k 6 12 0x9695b092bcd7212a9a8c2745d2b556af96f1313b210a324d8d3e8ba4d65a10f394eac4273454087d6352d58d047fa12c90b17f9af11) (br 146 (k 5 10 0x23c5796255b5c51a42b924453d6288e0488a5258d14156b8cd5294695a96c24588c99095aff) (br 162 (k 6 14 0x899624695b295045cc442b4a9558664b48d4382b653132bc59424d611799c4d093c89d25a87ba9174a48d5184e91b174ad2d25b11a58214a27d29d624e64335) (br 170 (k 4 7 0xd76044866b6d245632522432991a6b09242ff) (k 8 15 0x25309212226b8a2f3343d09484fac2df48ba1e2e28bc251343e4695a4221489a962e70b392732146db410ec5cce2628dae9f8d787aa217458ce6429d0849f5432ce262bd46ad2b6a5a4291a0614e598d6872b681a8659ca49a852e7281a068294a2256aae2632455c44b16b889a4335163232468fa669b8d72ae86a3ae29094781ca6132d048572ab57d719a921948a31e58352d216b9115048795e4e72aafa533589889ccd67253214fdff5d)))))))
(br 138
(k 8 14 0xc49d43fe0a209445d16182a8b410935487d44a92b11feb0c24548b284c748ea123fd45474e24251d2e90a56b242b63ab68fa506d22c69223a711fe89ab4a2a14579fe89a3b8964912df12340ca58ad82c9c4164eaf3e8bcb527d655fe137b4937cc9e456b24ae95aa94f68a5551f4f4c908fd2e92795e423d0ea90a93254b91a3ea38ec44afada968ba52c84a8c438ea2ad5e2743e95ead998bb1348428d2d3e8ba868cb4eac66a2c42b666af865a756558d1595a0896b5cff88ce452d3d4257d6a6d290aa2a2864ad29693ab1117bea8d3db8aca13a3890a56b2539a08568adb4d162325)
(br 145
(br 146 (k 6 14 0x266c94e49cca5ae20db443d034b69eb92442e4d7aea9681aa29cd644a4c92c60699cec43d3f4e67a58bfc21d3b6488d9490d2b4794d4ea4b50d58c24aeae252e12aca7e81a7b1d) (br 156 (k 5 9 0x22258abd4910e3a9629091f4866621cb15794ba4cd53d) (k 7 15 0x2272d08f57c34acc7494a42242a38e9219a93b4a428e125c9679da3b7135e5b4311d42452e129fcd49dae32da1ab450d3f94aa2a08575253310a2e95b090a7219a886a93615ad6952d514fd214ce7a146acc9c51953094863a2b73b2b687161adb26a1ca484a3b7196b2c8ea6689a7a8791335c93a3b71173299692d4ced311)))
(br 89
(br 79 (k 7 15 0x1bf354352524ac912d3eab31124a6fa4249592a4a522cc742b51194a921044dab4889114e63e5f3c91d4e47d2ca127510a21248c951e4cd2b45d136f83a9e5134155a518bc4752743e221e47f95e8e9851356879485136f88f518e43fcd79995e8e92d476220c3134155a44caf6f8d75190c4d5296fa0a648755687d186225193437d0228d1a226ff2bd2988a74a7) (br 100 (k 6 11 0x5d4b48d15e44a3ca710d474c22b94e35893a34852264aa307b1d4854d9024691e3fe4aad21a44e5a14f453fe4a25a6129e3b1108922687425465395acb) (br 67 (k 7 14 0x29c912bc44cf63891217c6f3fc3feb70f4d87126c571ac8922c675595e2bd134754f111057f89b3790526ca72e893a3a751fe8929e2214f052ba82aef11206869ca3c6ba228288b4088f4689a15f0b45cae44a8c234be44ade7f89e0572759cff4794e49d1744d46cb) (br 64 (k 6 11 0x1969e8916fa224491d424d7469ac274ad9a90d2be229e84e91adf8e9e48ea225691f5bd0f3fc3bab557130a70d653912df55a225787d2bd5b051aea3) (br 70 (k 7 15 0x26d094752913653c144a4893891d2c2abca46a2a31d4b5054a4ba4a44da527fc151d92b7c478b95392254a14485136fa6a1bf3599a9242ce43d8f22e8c24495237c6f8ee792253a1e529224e22a4611bd0a06f42ae54e1e453c151f110d61acee2b8de1d51e1273b9ac7944d3a1dd2253b2c1e5294da0a3e88f1bc3ca529b44cc24883b2ac5724529424d6ad06f2b888c7d0f6b8faa3) (k 6 13 0x13d275be56cd50d22741050e42898f25d494ad48879484a7479171d28a86a3a514d74767a1e696224d626c893fe271109b2e47d47952538df2b52224512458ad32c8b05))))))
(br 159
(br 68 (k 6 14 0x12711aa4ce440dae28c71939ff11049a8e9b47c779388d4b5729d9fedf11f40dae7fadc4d92128c6d5ca7a7fb2cb696d29d5e5b67632d377f9214148528d732510d3a99691) (br 54 (br 146 (k 5 6 0x514a29458eca48ee24888878e83cc45294851ab9) (k 7 15 0x50c5324e99a3e87882c9c8b59d2d43e22a31475711f35e22ab9ec1af2d416228512664aaead0a9c9d6f24f4356d374ec969629dc0d174da560be37a769b2e63e4753b42d1f53b7c19287276df4cd218e864ae65acb)) (br 40 (k 6 11 0x11f1f89b2aca7111051f8a6ad1364389b47d26578b92bd3353b7c99a562a6930bc6b47e4e879214951d7fb2c57adc37d2d43c43c0d362b303358ff65842c734edbe99c74b98f90f4854b40dae7b) (br 33 (k 5 9 0x15714d3923ead23e4995e8b9fedf23a7fb2cb71034d90343cd626c734ee3e40dae1ad967b) (br 26 (k 6 13 0x81b5c43b2c1969bb0727438e60f243a431d1beabc152214e49d2c475564399649d6521415725794b4ed33415fe24e81addae5f) (br 19 (k 6 15 0x162a4a6c936f9965bc9cb595a5baae9293d88c7437c532b51a40996638fe32d5649ae4476b63fa66ff15a5babc1cc6b5bb5c4d888c75212e63e445ae1ad967b) (k 8 15 0x81c4429c7d35d1f8894cada9e9ba665387d29dac95d5c4b53d4d6233906b1f51f1f91f29ab48fa6e56d491dc912153626d334388ba069b29699c7d2626d5e40d3b4cc8fcacaf53b7c47d2b43d724348b24c2f1ac499171f5264e49d334ad1f8e93b7fb2c0f327489ae579fe81adc87a2e4ed5953e0642c9b43cff6588bc0d0b9b84ecae99ae5490aba5a7699a5b1d8f90f4854b40dae7b08f8fc5388a720fc5356849c7c771629b29dbe21c4994e81126c91fe99ac59629c915b88f9af1d1af051ae810a3486529d90343b24f619)))))))
(br 173
(br 54
(br 68 (k 5 6 0x1c4850b996c44cb0faacc1456622a08af58a0b25) (k 6 15 0x13343c44d4796a3a85a6e7fa3e47e6687c4455ab49ba3edf266cb0873a8ab1549b28d1a8289b4152725))
(br 47
(k 6 12 0x4450e3ca0a1e6728f2147f9364995e89b7c558d6b712788a1e7fb2c40c2499899a72889bf4b4ec6fc163e8785ba5aa0ce48fc444d90edf8992d43d4f52d13476067b)
(br 40
(br 68 (k 6 11 0x2bf395d4204b1234aa22711234fa4448d5ccb43c90a3096d43672ae8612165b351722a9369d9337f95f250b95188b4dc142c5464299709) (br 129 (k 4 5 0x223254b45bc4c92a231d) (br 132 (k 3 4 0x494854e4cb) (br 142 (k 2 2 0x2232d) (br 153 (k 3 7 0x3593a5cc4c873fcaf) (k 5 15 0x11f2724e54592c3c59c8b4e4b737d0f55d4f89a8e9da6e4dccb8589b35e3f2d))))))
(br 33 (k 7 12 0x4242de5b1314f47e26df4ec21c6b2bcb789ccd3711f44e6684bfc44cd7968cb84c2c4ed055051196a1a4ccaf92c3c2be4a96a3a89c0c84913226b13248d4465a4b4b12364a44d091be88a6a95a4aaf1366b9fe8495e1a5245737cff1fe89cce0a89) (br 26 (k 6 10 0x3251109121e52a09134dccb35e232d11aa090364c9484a071d2266b887359270525a46a221472d64909589099e8b12bc919287d154ff2e4d72460a89) (br 19 (k 5 11 0x113122ff14681b5c81a6c51abc1be4e8190528d7289a127f8a32ddae44cd75792289) (br 12 (k 7 12 0x611753a2e5590e55a5492547cf22272d4d51f3eb2496a131d0898b98fccd099a8cb4263a0d71396a0496a96a29266f86b32e67050ff5664a4290d589952e559888b12296d5f55d42451a130d4f45c9932d408b11160a89) (br 68 (k 7 15 0x47c9c90b132ba9cc450908fa8cab9aa524e8429f5095891a1c5922e51388cb42e5114265b3d11a648552456e234c96f82be72a1a969ac9d034b6230d055939fe849722c55e48c945a64e6faa249cb935c91969274b47dba92d52d0f546bea48b92466705) (k 7 12 0x4ed4f4dc6fa4b1f07d1ae2644d3b8f997332662bd492a65a92c3c6594692c2492a3b0311e166262463e4cd2587864ab325818912a65a1e49e90e26c9142c94a332e13a110932e163252d446067f8df2b4b735d118982dcd7134dccb9991335cff4263f852069da8a889fe89a128fa6610f294ed4723f41227119691351d0b4ec7fcce0b69)))))))))
(k 7 12 0x24d59204b728cc90ff44e7311207410b123652b88715859228c2aac68232ad4b031388cb490a12424c95061b3d12d588ff4a5092e51a2bcb93fc6b6483fd1a3ac9d2d88c94a199692a2232c48c951193aa2444d7a59271f4916f9133fc92ae491999273fcb935e4305)))))))
(br 130
(br 86
(br 138 (k 7 14 0x14d584df41c29b5b41d4f99834cce3eff03e8c23f9974d5adff3b11f7fc9c1e46da48521cb128c9320eaff0eac7548c72044cbfcd31313e558ae3fd6263a223fcc765a6c7f89f5991163abc47cd22a34d4c88f3c9191a595474c21f4c754945266ff31d6e1e6c211e79292992a622c3) (br 150 (k 7 12 0xbc9f51d1328995e61d24690c334da457a3a34ad261ca441d72948b32e52e2ce4e912525b9965c984488d2bc883a1693a4c8d2dc5190d4ed2eb12d283a05728521a479721725b9871f4450d49d0b49847c1c9753966a9) (br 84 (k 6 13 0x31dfe25d5e1b5865c8a29ff1f23d260c423a4c5d32cae538c2a8ccc2cd071b4eaa894f0f1114b96727) (br 147 (k 4 6 0x32d112452f4513e5b899495223fd62b3) (br 135 (k 3 6 0x1792e529429bf45) (k 6 15 0x18ea9ccc5996214d50e3e95a5288a2e9da26b920eaf22294bfc52e86ceaeab597b6a59153e9a6fa466745))))))
(br 62
(br 66 (k 7 15 0x499a4225465d13e8c8a35c822546b996ac49388fae55331e5a9e859d144b5554f54d0c8d2b931f022dcb353425c895c9962e566a998f2d248f29925a912d2265fe3fc9b28ea66391f1516e1e8a64f832a1a63c4c99a3eff2bd62a9) (k 6 11 0x264b90b34c9865ca452d1be65893d151d4853249e221feb319d07588ba57549535a56652d0bb2144aa42dd3f4b45d4455261))
(br 58 (k 7 14 0x41d4d252df0911727fa354d4f6668685c9628d4f50d87836a650d244b993a14c4932a484ba656e29a46a1a63a450b51032d7261a344897465c766610f11111598da44a164e222b310a48aa2894fc46afa2ec1e1ea91610856e3d91e173074c8b32c5be244e292c841746d1a5322aa9e9b55315) (br 54 (k 6 12 0x1af2db6a2a152873fcaf1a4d7a2b02b10b37f9366b8d2aca641ac4d22566910a34ca221323d90a519be912256630d520b37faa5960ab21125b6cb488932a6d1485105628d) (br 50 (k 7 13 0xc328ab9a68ff1a453ae54588932a90975b90761a4486a4e15b8fae450d4b838b9a6c4d3b12e9fc9c5e4695c4a9c457247a1ad796933132589225485b2d57429d72548a958a350da28466b24c952b8adcc7a8a2a85) (br 46 (k 7 15 0x1264d94eb90f66194e44512a924e3988924d53691842ccc390a44264c3488c224469265535129693889548c32d14e6388908724c8d2664a88a0eb917253b2c29d7235c914cadcc796812987a5ab92456e498a64fa24445724da9d528515315) (br 70 (k 7 14 0x2aa1ab10acda4acc1d3f92959a68d2b909928d2529d66494995c90743d2761a44a286fa923d9461cd3235c8153accc348d445b9722dd32a6a4b2d11e489324d93e539466585914e4dae4995984bae52926562266a2851845891230849edaff1a44b4794494eb90835894f45889072c420eb953acc7b42932a9) (br 134 (k 5 8 0x93a5a34a252924e495112065ab9179938b92265ab1112a9) (k 7 15 0x5155111315252168478b552488895a572132448815ce643117381544a91126b8815c8b1548b43a0d288a8210902b94a4a9172548b46a0b49f85a40ad2b99e834ae424e9321cb15c98e2d92cb4226872be5a12e518499376940cb54d29a4da1e455c8b1448d0a7a1a8b926d1249534794c892cb522a8a2a4d)))))))))
(br 86
(br 138
(br 97
(br 134 (k 4 8 0xa9514692759258d3525) (br 188 (k 5 12 0x13b25628ac92669a5bad6b08ff476229cb6c6ddd4a6a234b) (br 143 (k 6 10 0xa326d5b4ec58a828edd4a291d51509a6a9e92a734b29a9c883d949ace68a54d337f8a6b25078eb6c0f68b27499a696f13) (k 6 15 0x44cb74452b2570704cc4d4f26d1729f2b35895a9e6b14ca71a88e8896e3fd09928932660f8b29e495399b9454cd0f6d90f49d46a592b29ca341f3a8f))))
(br 87 (k 6 14 0x27c6da041e4290f519a2b1a87a6413689d14d62b9027fa6e36ca34788f2056607f9aa474d4961ac90d6266266dadc5362629a88b2546c7) (br 77 (k 7 14 0x814442da5b1d26a88a3a9f0ea2a9522ba64a32122758b1b4fa102791b41b5fe9728c7f9549d5988ca74ab2049ca22ff4263e86ac428d1e44e3e5150945d413fe1a212a2c349d23c3fbfe9a4348f53c9d3fcb8a9b450ff479676d1470992a22c90d613e559334d89946c708fbfc9d58a7a5189918f1f89af22833d44ca313a36ac61acb) (br 127 (br 52 (k 5 9 0xcb24cc7276559114c9264352eb10b13a8baa0a6a8e992db1074b9565493313) (br 42 (k 4 8 0x5896e3ea5c3e8f66da7431a769f23c99) (k 7 15 0xb2ac4c91b63ac44888ea54cd4648eb4d1023c875175328889d24c3926475589f42a4c91e696325b71d163090a6b251d1f4991d44f9624c8968a2cd4f44cdb52c9ca123eac4c99987d23e1e27ca92658e2d166274751b4a9a286da65110993c8dab13e91352cdb3263a126b1848dc2067a2ea260eab315c6b2a49724db624d62264a91e4fa41041d131d5625b9668b559522c47f4f91f1f52e52d264b))) (k 7 13 0x1411a4a946443437a469aa74f228c831b47234ac44ea044652da6a46535074e57fa09419ea645493d4c89d3cc746fa3a88c9c168ea3e90722edf4e66a26e5598e86ac69a0978690247cec7b32ca6a0e92d2d13648a34f63b09)))))
(br 146
(br 72 (k 5 7 0x25a9917232a346921449d329a89917255469e41ec972cd1aa3) (br 132 (k 7 12 0xa6a76c9192539162d0e4ab0b329d0a2a93661a3430cf28ea521c4acaa2b49e59246d2c48d073c8da5d0551a4652522a9724da159226cc346a8c11a8f50d6911cf640d2e1928e8aa792344f2bca359cf42153952cbe48cda0d25cc7c8321a9b4b91f83897234948ae5592e6926d66b1) (br 150 (k 4 8 0x53c8d184852173b0db271924cabc36a4ec3) (k 8 15 0x4a794a4184ca3c84ac914d64a1488862c0a3a7524e4d986b1302578c0a4f59474f2991623a87b12497648c34c8e22e52710f7f95e5b972db4f4a313e459264692e839075cac50a2c499214da1d4c91863a882991326499487a4e4d9723fd1a4cd0f2e562853cd1449d9247425d724dab2a2a3a61a4ec921e93972994ed442c529234997f851acc2cd0d58a7a5f4fe4e194751628d4a4995c9076195e30814ca48d50493ac50b39))))
(br 142 (br 58 (k 5 11 0xee5ca7aa9bab0a1b69eaa45c8b3549e68b3327a6db0a36d530313fa2c9c3c87946a7b09) (k 7 15 0x15149c4893254cb412e3d9ad07a586397228a5d2741d4624479275b60d68fa1a971ed07898911e5092a4a713f649329d2a851cfc510af2e532648a29720684c1c35acc4a245030aa36b7c3cc9c154921b469c0aa2265232d1469ec246a1029d244a929c548aa4893adb4f509092a89b632452d3d24a64815453a849ac8b451924ce8a9395212235a88b9292912a65a3247922e55a76a34f61335)) (br 154 (br 150 (br 88 (k 5 7 0x2e47d32a743f8ca4b8d25523420e6984886e157285) (k 7 15 0x4450b41c548559728d4448129ac91448313212444489528d2325ca06279109cac2a1ca62608313af913444c9a6a760d291559132e4a3670afa9a94b262655842a7313289072cd3f40dd42750748cb3899744688d25cca234c9428c31a8b325c7e234c9a68c99d89b2e4a22449d55a8c3e91a3248d428b8a8a42b245d4e922db)) (k 6 13 0x192bbab69f95f4fe7225c57acea3271ec5bd1f59c3c2bf4d53e26536869bab6599fe87864acc9cdbc9393c2450c42d361323)) (br 158 (k 5 9 0x4a454a12baa156519288d1464a5244e2254a1220445145412c51117284a350b2d) (k 8 15 0x2a28d0dbca8a08a294dd59258a224a4c94451b2d04ca32b14a4a9094a76c94448d5c8fa0c69da52b958a14469292344542a465b65222325752c45891b094ee5a1523090a13251995232db2d34548d284893c24a94e551ba93f4e72a4a551b29d40b19dc254143e3e9c93f95a224e49f8da4e9531113ac99391f435114cd2b49d072522cca7648b399329a68315a4265074e954852a6221f50d2ce77130a74292225d5217299324814e90749b6c2891a5348d42881444caa3226114972364e3484b9364c8fa6d5c986124c3328229b44ba0e558484ba0e36ae50942ac65b45))))))
(br 138
(br 142 (k 5 7 0x1e4870e2db16664c1c5595e59a0ea31565995264b2c57992df) (br 62 (k 7 13 0x17528c855840d546429be659521195998eff20e63abcc34c832aaa8ca64eb4d146247394c92726c51658eb4115220f19272592a563351664ca0e6f939525628108f619666582c56661a0f3347dfe25ab128e4f11) (k 8 15 0x5a45949461853962c32bcff32cb34cd345245958cd43fcaf29dbe44d96c91fe93c444c90ac4ac29286ba146515e61a669a32d3937d07186993a9021aeaf29cb12267fc1c4d95e53b7c93a265194ecb64858c1c58b7c0c992cb9a851c9c95b0e236d24a6f8b141cdf31e8210ecb37c2c672a4a326fa066a0a0e564aa31529909b5894653b2c4d95e53b7d920b28ccd4892642bca76fb270247c54bfd278895492939464a9272bca3299a68429e5192a489a4e4399549d5e61a64659be2bd274c9148c9325110737ccb589d68219d436726fd05020a3214799c952a4ac5711446fa066a2ccc709ca64a959962af1968726c47b0c32c7511535a5b2327888af29cb123f1114d2053623d5e53b7c4d94653b2d9345)))
(br 142
(br 78 (br 146 (k 7 13 0x2966f894d2c88d6494b6eba1469ea64492bad49e519c091f4ad0bbaccc3329f9931f99a2e95a0f4504da2b1a2875962519c0aea2e8a72ad0e37d459e883ae4af2adb62be83a7f4b5d4dbaec0c519561c4cb4b8ac9e44c9be65aa33d13246a8d6727) (br 154 (k 5 8 0x908972ceeab0b2c17566174499fb7c62443b26421245d654ab96c1c998a996a4f11) (k 7 15 0x4cd2740cdb172579864591a124aa2fa766dcb4194c983a9aa1c84586966fa0e4ceea90d4453642a89146f8cb4458599843952cb4464e25355909d489a0696a4e29b4b2cd3d44ca696721658ff47d4d1b73f14d89a7a6dacdbe24f3f11b4d2cd46234991d496a428fb0c484eaa8acc90b2e0f45))) (k 5 10 0x1032e5290a6acd46559722e4c96f96f092a41c4eb21))
(br 66 (k 7 15 0xb32722ce225a6527518e511968889caba96ae4ff1f4d7598a2a6a464b52eb1129599628113aa2a5a14e4fc252d9481e612b927503a6a72514188f29cae622275464453928d521394a4795ca749f28ca72a54d658a6a46a725c912a56e25a40a72b914593a1e7904a87a4636aa44b9530928d628d) (br 62 (k 6 13 0xab19475057cb4b96f996c92041b54d48d96b128c075548f34555535a6b122e8e229651cd5452c67228a51aa6228d) (br 58 (k 6 15 0x14d4d4c9145574f2488aab706a7b624a2ce436c947109a9e5729ca3ccb2069cc44908a911ab9325be25264c9c58c3d96207453fc58c9e229d) (br 54 (k 5 8 0x1455346514d28d11a28aa8d084ae529469454b4894a509588b4d145ccb62325) (br 50 (k 4 7 0x1063d912a918461a446395e649629d) (k 8 15 0x2227904215339424a6a13454b46a88cd453596479be197755854d12e51ce47b23c5c95e64b7ca2c466a9d13a2729d2a5514266b55064a6b092c4b8a23454e4f296844a9a94a353526a4b6229491406a448f6b946a6a4848ac914638ac53a14dac935348a394a35232519228cb3324cb408df32d350b76492228e53251124ba4aaf8c328cb7224afacd3f9ace444d72548f3114695448a5a3084964284b2444aa5112a88a04564a9aa0ae4b14444b5515c8d45357255962919049107b2357261952599553a15284cb46f8df21e7256481a8a766a5d))))))))))))))
  · exact (br 98
(br 131
(br 138
(k 7 14 0x14b40cdb0d22a8af44d92388c344d524ca3a9d09aa828f476de810816b8aca055e242812a63a47d84506265055f45d354e6622663b370d211a4aed269408aca0531216728c86d1256235c30c4d1d54aac3f952908da2a4972653723c9d61d4c54d13a78a14c9314b58692834a84b1324992a666ff)
(br 150
(br 78 (k 6 10 0x30cd744cff1866b929899ffa9186928774c993810876b9fe61935908ff1ddb61937f2648d89db44d966479962cd3223c9721c9961ae4264a94651630cbf1d) (br 84 (k 6 14 0x3fc476525c91db09fe9b81b26a352ab6d19c8447943466424f23a4de434b26ebf937678cb23d73131564e572265ff051867f8ab3086a5cb6c3b99eb1) (br 54 (k 5 9 0x2c4710e4589a440e52911642b48540c641a62627925909b612e558fa8558ae42bd2e4695ac9) (br 144 (k 4 7 0x1024cae4c9172a68e2928d740c454ca3291) (k 8 15 0x1330991bcfec6a6687e046d96245da48995e6ba633908194a6e226ad2bd1e265fe36c3547d050b3395ca442455a558ff245620ae8530d72648c45c8a29c8d238962459814e532132ff0855695e8f1864cae5223d13536d2b4b94f496728188b2649aa57334950a4912e4d9162e4cf4c88f27e81ca495a7e6da06b923b3727eff489547f89c9228fa0a9b30c4a9134bacc26d0aaf5c89b2b48d2659212eb91c55661)))))
(br 142 (k 5 10 0x1335d064ad228d84921a8a122e9a2527fa6eb0aa5593889d26e8b2853321) (br 146 (k 6 15 0x12a82ccd4b4fca79970f04ad2e279625a696819b482984aca75720ba30a7531649a5574cba7533212142448ca82855c921b69052c521184856b921619bd574855f66339) (br 166 (k 6 13 0x4cd594fd4b40c2e57d89ab33911954992588a2508622487b32d2230830ae49132d3a27531184b12876321) (k 7 15 0x48a335d2b298a9e4a52b4c61f3909d2c34f5c92b4cd8652d3f6b8baae6627fc8444d52878a95f4ba0cf89aea6daa50a27522b095aa587fcccad9fa0630c7d29eb91b7956056d13a274a933e525cafb13566722843ea62a92e49d184ac8ac8fa6d184916349dc49249b84ec15722e542ac85ca8505949937507d549222e53a28d842449d94959b0aa7390a9586da9c8c94e4fa98ec64335))))))
(br 101
(br 144 (k 8 15 0x32471166991663e9564d90d50ae45ca922346bcb5321347194a32911924652231132648b35c8511c5223d24a968b9162919f9354b50d918ff44d19599242652e308409863a86a0a551254cc999f8a218499285352052e123250f68bb485852b4ed3245c75174d50d918b93fd669d2324cd474b427c750d9fad262d533fd0d4ae624b50d4748bd3486cc485da52e2677135d352c25c9ff1d43646a91393095221d3258887388414c51a2a4993ec548c89b44c91275526484d893171f4a3ab2234a14666b254b492a5b995c8324912e69a389f45cc95fe6d) (br 130 (k 6 13 0xc28ba5ab94b8e2174ff4c8da45c8122d669d4c426c99988da4e4275728eccd2ea911d3fd529c8ff58899276c315) (br 88 (k 6 11 0x48d3126aa6a1ab30be28891599392e6632d08b96a1a3d0be1aad2289664910e4d913459545c9168c9b42ac8b434be27c9b36aa455a1a44d8e15299495ff15) (k 7 15 0x2172d5453945d1524e99a728aa2e7f9274352b3fd3327f174e436c550f4b03ec5696549742baa6a7e9aa1a874e88ba4699a1e7209d508da8707f4cd0ec98ad641f66a4c666938c94d41ed52949925c9323252f4d0d6b888713cfe6bc8c95cc4b39689189d9aa5c5f25a999ec5f66b4d2cd31436724643e91699aa44ea1a7fb2446a4e95a6486ce62b13))))
(br 86 (br 84 (br 130 (k 4 8 0x10f10dadcb41ee629f99e4bce463aa71527357) (br 46 (k 3 4 0x575394550d) (k 6 15 0x4c4ff30d1d454097a190633d1f7b186a0e34c79686d33e1e9988f31cff4362a93c4c43db75718e86a6e9491330db61289f39))) (k 7 15 0x4150d53525133899b6459623890212e63a9ab1104a1aaedb29a8c9194b9194a60693c4c4ca9f0548881264c930882a44db464c992cb436c64a33132c65a8516218e94a6e50559868c74a50d9ac4c89a4a87a6623d0d4a48112824a522ccd28c933272172d35c1440a1a6192e63ac48990d98986db48ce42aa626195e11e63a6426cc389a84b1a6ac22c64b15)) (br 76 (br 142 (k 1 1 0x105) (br 161 (k 5 9 0x103206a7c4d1927e486628791359c142c46b488c70d6a5a0a911865a2cd3a2448f4dcc72764325) (k 8 15 0x1ca47132274b232859ad470f644d664bb6c5ad7f918c74b966b10d74ba7e486621478793e9159c1423c9d4dd86988a091ec72753789c547f8de4c4b3829235d46388a8ccb5623585c922cf1222971f4da6e4dcb923cc7a7937576e7312ce421ff2d4e4c7429811fe9398f514e426d0f3998e2cdfe612b2348fa4930e2a25c439b72324e9d9feb308361c553b251232cd6553d295062685a3208d5051921449589b7392332d2629f966b8c8491a7e59a764a4c435d5b4ba7e98ce60b572328f9314ee46166b1a38b94c5b613b1311e4eb0e2a18e2c52230cb496a7431d225c8922cd3b2113a61c564b4d))) (k 8 15 0x174950f62fa9a599a41a4b9a88b94665a49d0f9c8d643a44167192e523210ee9ca52712324391922d4d25d3a90a843491a37916c902f35d4b4e8ea3e9220b34e8ea3e8720f5194b522b99084c4cf5cc8542389b41a48b648e2368fb150c252cdb5b531968ff49cd72bd318a84a91a4b9564d94da58ab6dcb416d0f31cc29d5c8e22e5191bc5ca332d119968de8710f394887d24f192323ece48b0929cc556285)))))
(br 101
(br 144 (br 138 (k 5 11 0x44c2646fb5a9ebaa0e2d6995a8b3d653192bfc98a4f5316b0d) (k 7 15 0xb9474ae93f8e8b0c76aa2ab3d2250753509ba994554cb0d1314cac2208fa2649d213614a67a2463ead259d85298ea1ab501a2a49d1ab124a4a92749216a5488449b0cd41371f4ad0b21e76b68aea96b9a7883a75ae23f3b45ca3cfcb39393f2cd0742dfe988991948f434a32756a184691947d2d61325)) (br 137 (k 5 11 0x86a3e99ad486c9c2766a4d50a5acb49ea5a4cd0b9ac2413b3515c7359ede95a1a53cb57fa0f15) (br 81 (k 7 14 0x45450d1d7fa1a40c249d0863f8ce478771bc5723c9d21a278aa62838854548f4ba6cada661fe6d41d3a2b8fe8703792e438fe6114d0a1bc55185020aa4d8d6854c8aed953d1940c22cd750a2b46252c93254750d45c3f8d7358486d1853ab9) (br 67 (k 6 15 0x107435174d475249762d88f998ff091664793e6d20e5a64e22e5a9d11e8392e4349d23ed241cfe23a9d99c5498a666b844a764e848ff5991543509478891131541d091ed36b5) (k 6 13 0xda548452a4652d7024110aa88415ad645490b311525a9f4a9a2e86c2423e1e166479364ea14759689784ae44589722d5a4090a479325a93a9f8ff424839fe56d2e5a3fcd71ce2a6b)))))
(br 131
(br 138
(k 6 10 0x113146872cc50a3caf09b23e6e57ab4206122f89b17d1ea790f5314644d366d88fd4d332ed6626cbb50bfc9d15e5b8b5ccc7b52c9b4794b44dfed7)
(br 90
(k 6 10 0x42c7b2427f93a9b13a8713654a3c57521478fa4dabc4dc8f54e126b9fe21249214d74c66a1f4af35cff92a3ab3)
(br 84
(k 4 7 0x7503584a628ecd485b5c36e6aad)
(br 78 (k 6 12 0x6bc9535089d3cdf2d40d2112d40cdf41106229af330a32dc975c8d74191228d214d985170499285cc951d156429904535cff92a3aa0a2ea1) (br 144 (k 6 8 0xa59b6972ec6b8a1554ea26ca39a85cd3cd7216ff929844263a4a8a14266a5512e5d95e28546176654b5326d) (br 66 (br 174 (k 6 13 0x23ceaa310f519b6ad2542e4be15a8f8d62cc24ea2da7e81a1e9b067ae6128e8894786d4fd337facc4392ad7) (br 180 (k 4 7 0x2066dc953d1094aa7a2b5b64953f519af2d) (br 186 (k 5 9 0x43c2490230a534125733494226b91f5364b8a9a6ab951892a8d3d44d5a2ed2b09) (br 192 (k 4 8 0xbf35212a795a9fa569acb51d) (k 7 15 0x9b9fe94924585729b9fe4d6522ea7a61252a9a6e7f91e1e8fa4a85992adb4946dd35174f51d0af2fcd5726b9354b53d27b132555b0926a52e4a8e85995adb96ac6474d79fa66172569fd5781e64248ad4f4c38d))))) (k 7 15 0xa32b47d55499099dd46dcb4ea8e8b723caf2fa9b092a317dc511e94ec41a91b9d1763695e4b9474d12e3f84dd754b25d46ad9a8999245b9fc3aa8cbb4a828eea57d2ca59b6972ed0327a7f8a39bd7481cb4234c2968c42b4b73f976578f64b09)))))))
(br 146
(br 90 (k 6 10 0x872bcd8b2e4ac8c919445f4fc84c544a90e90cc425489399fe479212b298a137d213154c83a92a9b21d46b3) (br 78 (k 7 14 0x23c4ba554b21c852d28aa43590d216db481c740fd211ed2e57899a5a90a5c29535232a224a4299478d70b69686e9525a6b207215b88323d46b912e44a2a4590f4854d48d1522d1e21e96ae48f3d9469b1ae185234554610f3349d214551ea1) (br 66 (k 7 12 0x14b8fa068cae49fa1e85a3eff2473b1469ea972727aa592ad7146baa97311fe9b8e6479b15194b4f42cd364cb6c8fb62cba8d724a887255ae4cc3fcd21689657972a34f49556c244395e14699acd1f53dfe2b8ff15a81c25319b8e6639af15) (k 8 15 0xb92bcd714d5c9fe4da7e6b8a6df5669928c8198e49d1e5b927519035684c9144c9ae651a426c871a546751426ba347d0692e5469eab6ba2cc67a846796699166a30be9b99e25566ad0994d9ae598d25b87fa8cea3e82ccea32a8d5a61ba8a12ccaf176991ae59984ad2dc7b091723a91a3e861174451a4751664f89925d72309f41d45c985469e87aad15a3fa56132d0ff4c84dd655a509ae21a3da06a1166990a35096e6135c4d8d20d2a34f4c2ad15a5b8c4439b63d84a6315))))
(br 91 (br 161 (k 6 14 0x9096a411219da1a5d16a4ea54a322651e2c898a34851f44e764b03fa551328cf76b12a5196c4e96a2dd6c48d874fd214cd13b58af4fcff2d6b66b09d1846b5ca425495e5acacbb) (br 176 (k 5 9 0x44d4d0c32142456d3b53646534f62d512d721254ab44f50a25612b3) (br 181 (k 6 14 0xb9075224235cc834ab5d2b2cc35c8f2cd2a4f14f55e469f8ff99a56859ac99927434a940d09ab96b132565c96721166a3) (k 8 15 0x89a1244dae59a149192e50896a145559a3a990bb849323e881a2c4e90a54ced5b6b88ec55210959dc25662272d25721425734d09584a7a8a952ad2ba8aa4222c571ad0b2ee125ae74b3a2a4e96a55e26265092d6422e4af51e4c4e95b44d316b8a3275095c95a44d09485664f41fe8596a2a84c4ca326a8a96721a6e244e96a8a8b35367a424b5ac8d621357898b92cd092d6422ccaf51dfc255ae41a5659ab2424d62cd374acbb9092b4f51d4362640c56a2c4ea269e9535b12d4857257cacbba68ada16b92cd4775)))) (br 86 (k 8 15 0x28c551734d2664492e30916750b3d3d430962644c9e1bc8b518a1dd5b69e8b922c9b4aa149ba4e097a1a8d1396a7a0a1dd5472d4f51342835a6219e434d77521e99d6441a6c4c4650fa6cf491a1e989772c74f51d332671743e9aa329652e8643d27aca7b579a8811664912e7f134754ac241472d29a84cf4ea29a0c34d1d612a8c4ca39a8a336d0aa91164ca82136c723c8b93552e468fa829ec3612425132128f9d8c744c8f8e8999aca7aba3f93284a6ca7aba8497c91c35fe31c8f4355f15) (k 7 12 0xa63b90f255367fad44b4d64aa144c92b212eaa6a6a4c91d4d50a5a92a35c2499a9e0eb3d4750d21e9198f3584835a14654c835a14754a935256421ed3f45d232653ab90a6a42a0a7a7547535256124e932a1)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, false), (83, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 0 := hmem (84, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, false), (83, false), (98, false), (89, true), (144, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 0 := hmem (90, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, false), (83, false), (98, false), (89, true), (144, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 0 := hmem (90, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, false), (108, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, false), (108, false), (104, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, false), (108, false), (104, false), (94, true)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 0 := hmem (95, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2.main
