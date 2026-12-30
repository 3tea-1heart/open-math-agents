import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2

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
    ClosedState 116 238 (0x400080400000000000000000000000000, 0x15c775004000000000000000000000000) := by
  exact (br 92
(br 105
(br 131
(br 144 (br 148 (k 5 9 0x575332d54110b2dcdbb1953a3a1f4f27e66e868da171d149ce92b45) (k 8 15 0x9296a26cb32a4db53d4e136a72f2c68ea32aa49536d27470bd254b3a3ac44944a8ee549672b36d632331b262acd0e8ebb196bda7ea1a1e5d9314fc5dd0ec6161a2a627f8a0de5253ad1c48d8ca494126eb2b1a627faee9618b67ef24dacb595dc96bfe360faa492b45434538fa4c96130d6461d4e5acc6571f29e8e9752c4bca2ebb20cbcc766253d4914d5d96248cc51da29795248fa9c5268a8ea631711dbcacab59693153c75928cd29298a8aa761cb2ad52595c2c588ea152a5a6266962af5dc750f665d3cffa384b9230b32ec63fc9fcc5192629545cb32a5762ca58cc5252f22f6ca65d665733)) (br 141 (k 5 12 0x9f91f0c257de652a90a0d0d1f94b6cbd45cb8b02a0963491f4a299a60c650d) (br 135 (k 6 13 0x2566dcb51d0a0aa656598b15e8438e6b1a56932dcb32edb686ca42b2a2a9b334a45496aa2cf65627b2b6da1b3114e4794533531549b711) (br 150 (br 136 (k 4 7 0x4cd452d459e6294aa467a530d26717252db) (k 6 15 0x4ad3f4751749423f2b548859525acad662571f5e93389a3a9291f4f5b64ad134ccdb8b93d42e1b310b52451226886a45634914358d1342db642d339f8994cd2a5993342cb15ea1b29)) (k 6 11 0x3354d4f4858bb8fcfd5d28e9fd4c56b1ab1c5c44465cc5532b15248aba60a544a9521523ec46ba2ed6a23582b3095cc59a54abaa0a32bd)))))
(br 101 (k 7 12 0x10d2f45e92a549170349850949aa4be2170d45cf7310931d5528b92b4d11f3f9520de84aa50d1dd265da5c47d191332acc2378772ad6a19d1f2b5488cd6d694c57a42d1f8ba24878813a88fcb5094e50b4488d212972544ba65760f245d0d21d0aa32ac4250a90a5562b3) (br 134 (br 144 (k 7 13 0xa792758d599f897a689dd353f3d8959765aa32a72c5665e5652574f58d2767c7c33c8fa7a3e4947d5992d4ec14c97a78978ccfd4d162a5cc48eb3cb35396b0b0a1a5f4f37849b3d6a47d0f33c54acd4f29) (br 140 (k 3 3 0x4e48bc9d03) (k 8 15 0x25f02a716a8b94ea7b3c89a5653927a7c2c858f64b91291055cf75b53d2529c9721e9692f71645232904b9dcbd33c8121eb30a324d0a248c21d9ca92b10b333ca72c6b64ec5999f1324b2b47c475265b9670394d041375b4ad76538a7949278f91b16a3fc4c5aa4b0316a92a7f2767823d9e5d94e8fad4a359c444fcb34ae1642e4eb29622d5571fd9e2d4b722ea782b9b6bb2b56b2d9ea5224a2b54ea7d6cb125a45d4f9c939604db5acf4baca61f31))) (br 143 (k 7 11 0xb311267933bb92aa6a624cd6749047a25564d9668594edb1632b6124c541304db96c5c54a664754d608a9264bd0895497b33668a9933454ce4e2cc56a3abd26698a4edb267178489536c5d8f225c7b308ea589f45d33495af64319) (br 146 (k 6 15 0x17ac6c84486066d97acd3045699aa497a11e469064395f0326c4daf4952cd9e45e1633d172554d4c4b35894f13) (k 8 15 0x103485294cd2f2131b3fc486168f1768b917679412667a94a6c60824c2485484fa2e9094857a1d4bb4a4cf8eacc2871799a5e336422ce90aa4db8da9c26c4d334ad6d9662cd7a4b69236cbd45c4648940ac2b33061650c8f236db1dc8143ca4a5a8ea1eb310b59c5c2ae6685b054e10a3cacd4d588a092288aa4950915492a5793659af45994b0eeab2cc5aaa51e4ac0c5590659933539274dc5d9f132ce4cc9b8ba7e90a5e2ecad23e4e7f896aa477254b319e4cd674ee17171394b4b353b6e273121e8d8ad33666122af2ac99a069ca4e8f26d9e28e8babe57a9eab96f331824a5530f1b71b53911535312cd624cca7aaf39525298594756c5ea8a53e7245c852c458af59a60ccc33e66538fb1b132a0c0c3e99a5ec86332b))))))
(br 129
(br 103
(br 125 (k 7 12 0xa49a294ad4889c45663a968e22ab0418e22a497acd05f498e65589527c5b5d8714b909669fc4a5224b9396099a8d12da091d608a3c752f4fd1b8492f4ad2d889554367216649d7d775bd3f51c3f90e599762ad2f6728652a90baa7f8d12e558e659ddd52272a925d258485b1c41d5526892b1d6082266655aa4b12f59b19) (br 137 (br 89 (k 5 8 0x13e50c9c8d087235a222a2e84aa4424a927cf6c5a962a656af) (k 7 15 0x2d485244ab14b13d6a4292255d0c2db043fc643b8ae16c533f8532450e4f8ab47aa429a9655abc2d90e318aa3891a16c22d0d568c9ac4f8b654a960c13bd0d1949cbf559cc3b85b478178ee47d8c54982579c427d1e6b96c3f87723d0954de526439ec1eccda1a324658283)) (k 8 14 0x1562fcac772fc2574349d0b5592ac106b08c3b14c5549d0b95abc57acc4b8f62248d59aa45d91a859662b497256af12e439264692abb216832ce4a42d259eb5c11494d25212f59a4b8d10f32122481254a1608c111b2142490b5d5e15684a3cbb5488e91a84aa567192323ea5a9283fa4cab688486b2598e2a7d0c889a294a43272428d42d6a24294d0c94c9d0b4659a2562d48eb45568f1a28ea82a7acd530d)))
(br 88
(k 7 12 0x114773443baec9c97a8515a5d9244b50a3e9545d925574853e95a5ec245756d3ea1a5ea448c9692f652cd1ae85936132d726d0d12a27a5e4fbed765b8d74f519122c2c355e97042d467d2a9132697a1e816cfb5ba164da8cf22165ba8d0a4252eb3)
(br 133
(k 7 14 0xc12ea27a8eb04b59488eb06432b2722cc97848352848f25c84acd522cd762ccbd908a14859a1c481448752ecacac284a731d5f56d1768ea7242cf4cd60c642bcb52848910f2455e50a4cb712a84a2ebb60884aec8492ac12d52e2d6b61195fe425aabca297c929a294c3d66d70915aaf217d2cee2c0ad4ad967252667216739525428c849cd7b4a5b296894f09526c75286935792e519525dace430d)
(br 93
(br 134 (k 5 11 0x1811123033f25c8994a454928636e53411275a8cd7d8cd92c4466933191192a56721) (br 125 (br 89 (k 3 5 0x4da325f13c8c9469f) (br 75 (k 4 4 0x951033f24f2f0fe358be9f) (k 6 15 0x565233f5048cc44512329fd1c17e7f332237724e8c9520caa0c249144493ddc21d46489264c8be228914fd8485448a3927b5a2289288875b1564f8aa8c89f20c9946952c1))) (k 7 13 0x4956f2bc9f92e10228d6c899b9fc1d64a94a3457830a1f3992c9d472226094142cf44f5474864e2d49946cac21672595331ae61849091669ed046144552225696693345c99166959af1d10b3d335822668d336431911295a7a46909335218c8af2344699a90c6582bf)))
(br 63
(k 6 12 0x92c24559465f9b64dad44448d4fdf65a9a2869b68caa42de8220922cd16e2f91e4d96a6b9464cc7dd1e7e2a67a3ec7735d2e93)
(br 158
(k 6 11 0x4492f4e4b5264d1445831349430672a2c640e293936895a8b5428b54b8b36155e5749516ea1a4e96b4519608b4a8ad12266dad55329)
(br 163
(br 148 (br 58 (k 5 10 0x1f668a32c12567dcfc5495e6bacc8990d548772a49b36cd75a8ad1f4d74354666a3289) (br 53 (k 3 5 0x7dc9c9b23519) (br 48 (k 5 7 0x5ec28df630626b70b74eca17d8c189c9cc0a8b19) (br 43 (k 4 8 0x27e59c34d71829795e59ab71316a51bed19) (br 38 (k 4 7 0x2d48525c9fabc68a3ab6a5ac133519) (br 33 (k 5 10 0x156599ae8f13d6f1525aa7c5496e66cfc59abd0f) (k 7 15 0xa29126bcac4fcb349c341264ab0522a296a51bec3358259851a3d0f27d1313464525f69b88989a333312f2bd823ed639f8db28eb62bd668791917c5498266a7d2f43d121b0d1958a928cb559d3b285f656cb32bcc18989316b5d504fb869453363225096a3ac1334af5b8e24d9132bea4bed0d5490d35d373eeda56c59c4d0d93a322f08935e561128f4bd3f7da1a1828f4bcaf89a3239))))))) (k 5 9 0x1824ba5659c648ccdc4f8c15596e4b966fb0a9599194e57960c4c959f73f))
(br 148 (br 58 (br 73 (k 6 15 0xa343c8f13343d5e3ed6a669473f091345525199a8924224f611755a5f642a2755494b4c663a2a495b696d4748ec9eba66a5ac10254b50f485824bcaf43d522a56ab3) (k 4 6 0xd123a2699ac114666adc5498311)) (br 53 (k 5 10 0x23a8cb04b533449d19608c12f8f635d2ead88525cb559a4c24f133ed2546582db) (br 48 (k 6 10 0xdb074551c46daa5191554dd2b345195499a4dd46b71464667e334a92d5124b8852d4cd16f5d4b58293) (k 8 15 0x92a32c14fcb30a92d5665f887a8d6e13e4790aa343cb56dd6c2dd1136e26304b5336561a288aa496b04b57da3333146434a9156b521a6babca39f85ba44d11a284a1ea92d4cd448d74b9091f6688d14795e84a1ea914268ad5662d4d758c2ac241f65d1e56e93d740b4854251b6d0ba42a329296b1d232cd2272d60a4c46a3a9689f548db43d6a3059a26c5b8b72851e4faa45ba1e4b966af1ae87a7eb4912cd1a27d9ae8c92193aae87b05264312d6096a66868942b528c4a9198eada96b04b4a42cd499348491325a46bed25465825489143cd736d6a668a91aeaf15e7b1525a99a89226929f633632c11525aacc7da5d2657)))) (k 7 14 0x2b51d25a4fd2755682b48c15a52590a932b4dc50cb74e63a1cd8b21e4a4964efb0ab338e63c90a4b90957955495595a4adce5458e875224fa56890b0460a259b1912d2d4cd4495e1758c9a292aba9cc757923a88a3292b348d4b5822a4852d495abd6713)))))))))
(br 102
(br 84
(br 103 (k 6 10 0x11950c7b1cd3312746d371312d46ca7425370b21e9989b236338fe57d248da4f0d89a4c998ce4b895a1a9f919434e69325c4baac48a6e36fb) (k 8 15 0x4c62647a0e5a936db28d0d32c1968dcccff8c94d0895254b4ae6731256c189844982db4ad3f7da1a9310f1f73f2f9291269596efb44d8283884ca52e13e51b6c9b232a690f98b2d131f00e25b44d252b13e3657982091448f68392e57c6d3622e60c4d0d518894a457c4d076d9330ad99a3a5192f0927e60a0eadc6c4463696c7df6a712e5aa2e8f898902449830989895cc44ae632d2728ec25f615f2d4a51b8392d25a44ce4a14a5212728b9131b86890a62609d44c61260ab2894a6330b))
(br 109
(br 131 (k 5 10 0x13292b046728639ac72d2528885bc2d2915cbb90cfc90a234b2168cc6d0f) (br 96 (k 5 10 0x1fd465bc7c3f91a57aec4391a449225096f0b23e44a5285c4c5ba16fb0859d64244a5319) (br 68 (k 5 10 0x42d1f4a48ca4abb2628ca1a434bd94a16102d743577270bb2f613332ba92a3e8997a86c3d1b) (br 61 (k 6 13 0x89abca34fc49c6ba264dabca343e621fd0fada7f0b2628da7f291094b6663fd462d90d44d5e8da9c9391a3fa16485494a63243e1abb) (k 6 15 0x2ec4844530899c8549444ea94c6453bec3a97a24e48a1e5791a7585a665d94e13657c2ca72eef294887c2d2924e99c7c8f93e8caeca72fcc41888a23f193ec1d6330b4cc99acabccc4bf4d)))))
(br 94
(k 7 14 0x13146c94a5c1373125d3f41d194a6162128cc2d2941e267f2368982dcf67307220a829755913519f6a7136488fb2f848aad2e236ab32d0f83ac48989927cb126d9626cb129df68924e4663695a2646df6cf)
(br 79
(k 7 15 0x10f04ae3690ca47546b3c93ac47f0792d4672be369b0f644a4c58a8c318c14c489469365c5175243e91b218c890cad0f2431b117468fe90ccd198387f27298a3e90a7694c9d1986aec5da1e339292ed2e41d292c64241cb147e1a2c62ecb23632e6611a4db3d33939272ae1e47c4db3e1a47e2f13)
(br 134
(br 49 (k 6 13 0x4fc49c96cfe1667cc5495051f22693ca51905dc9eb6bc88124da15661694ce441d2516a92a061665c849fa9241ccf90a7227f39858cf42e331b) (br 44 (k 6 10 0x58cb50f27e5f21629d7617998a369cc2d027b143445494a5215d8bb8da1f070bb4851b49d365391ecf) (br 39 (k 6 10 0x2366792e3daad1321689a8ccb12146e168caec2bd2760496cfc6594721112bc9633985851c863e81) (br 34 (k 5 9 0x27e57c2c8caeccb0f64b9299899f2723e4b897ad8f6163218392767a171b16f0f) (br 29 (k 6 8 0x2165d9473f2425a9471b0be4b8f644c9d0f1111fc9b5d99e8f8a1604b146c49536509272127e93cc61681) (br 24 (k 5 9 0x4a51f224b133c8399e9c8b2c866294c2c8f8eeb70c2449c519) (br 19 (k 6 10 0x56d363faec7db3d1f27e246728d851ad6430b0e643d0632d0b498cb46d4628c90a1e2d9471b25a8dc2ccba192746e2677) (k 7 15 0x3f936bb0717db3d1f2960b596da5819f8892c6728d8a796b3f90c2c46576518a3154e1b62bd898cfed24c6b290a532d1e44994727859072c451c2d962247b33e2620e67a6cb72728fc9c96a730b24251c663677))))))))
(br 148 (k 0 0 0x0) (br 139 (k 6 15 0xcf44c44cde484bb0b21695a271f05fa8ccb44c98cb50f46c4c5255d97e6b99651c850985907999094cc65c863e35d133ed9e812123ed9e33d12539628f896898a4b0735ca332e428da128185a6663) (k 5 9 0xc118216a84c2d768d946d70392447f2349b5dc1c4cc3fa5e6242cbb3d8bb2c60ecb))))))))
(br 132
(br 93
(br 125 (k 6 10 0x8d4b53128693927c29434da325148d2b52d5488d08c33a4ca315a46aa502464a92b52b3f0b0c9e5a8c840c645ac9cfa1d44959d1aae89b2a48fc2d19a4a3ab3) (br 107 (k 6 11 0x206168dc5c8ba548c8b516b4923b2185acc939fe8da1694885a876165c7724e8591aa4a242353255afe3e21e8d1757d17f2d989311f48d47632db) (k 7 15 0x42d1d19f212165489daa50b8ba42485174d91756860a622199f21266a1a771711a85a4e4953ba1b6d7f1f0c2594db0aa89408b33fd0b485620ff5152b2145c9898225512db11258ace9a12b2145c5f94edbc6836caa2490a7db695209dd96434d224268c13a8f2112c11e52ab895228889495038d468c68ea44a045f94edb1b6a9182b3182c8a833f5263a2042268298aa55b19)))
(br 87
(k 7 14 0x26e625551d59856cc6864757f0b10f8594edb46c1672585a373714e5988e95a6115ac69d492a629cd9616679631904992e952f5171a28cace160c243e628cc2d296db5c6d93629b3349846a4e8cccd6614e96a2f33609172a449db64cd3b49e2ea9cc5690759c906b30ba46b06164c6522968da6c9889b46da226d669321646952ab6796313)
(br 88
(k 0 0 0x0)
(br 96
(br 103 (k 4 8 0x15641c4d0b0498ba8d4653e4092d47552fb) (br 133 (k 6 10 0x2a4d125a6b8592067287934968f46d92e4a952909745b887b446348517559664ba3428db654a2e9fa431d) (br 83 (k 3 4 0x11b2ba8bc4c59a3afb) (br 148 (k 6 11 0x152aea5b1f4c49f9619687a2689f89a93b6927468db2bb2725e3afb13f4b468c75f687a4b330d17d9ae8fc6c49cb328eba36e5b13) (k 7 15 0xa30fea5868aac8f998ab23c9f399066b91d4b5464cc7320d7edb2f6b3abaa9a2e1751751c4c52db636c83aeacea98ab28c972fe7efb0411c63a2691ab309988e9ae6750c5f9fe4e51c7d0f6d8d111d68ccca954c99833cce4e51b6cb37d91f464fb4763636c468ba96acf332ce2611edb2cd4358c7d9668cccd0f2ba3ed192669a8ec6ca68babeabaa9c4e8e93)))))
(br 81 (k 6 11 0x12e2b686534aabdadb1f243290db2cc44b45218fa532715a9b1666d9a290c2c8fa529f92e344a4bec59c4e5a3469a166d112e59beca09a3198e97a1124ba9d5aa9) (br 75 (k 6 12 0x24a9c95acb196d716685bec22e39aa6419662b50f4999f1f6590b24cb72cc56a9c42ececf7d88948632a9) (br 72 (k 6 11 0x3a9267b1a26b8a77d97c7db3c892164d87b4994e44a6e67a362aca733e262925eb3c8fcfc11a7511a5f6794e5bc6c99a165bc9df6a9) (br 84 (br 135 (k 4 9 0x5c512a28732d2b662d12622b5a313) (br 141 (k 5 7 0xab32c672274d0569d4898c85f7dcfc1d5f63ee6e4cd53234be8c94d2f44dab63ecf) (br 147 (k 5 9 0x1271f27efb44c2247349ab6cb27f290ceb3226cf0ea8e95b0b) (k 6 15 0x27cb724cab25a56bec7db3c13e479edb641956499964b4ad988cb42c56c4e9a156fb9f88ebed1742d1367824d133fb2c3daac89b3cce2356733)))) (k 6 14 0x11f4a4cf42c4fa3a56a7233ccc474d72b5a254d3e9f898a268f966932252942db68b88d4a51d90c9c1ae8e9cc3d49c85689136da2e90c6c6d8db6889365a270f)))))))))
(br 135
(br 96 (br 137 (k 5 7 0xb388d5991d51b442a67225aa953849aa527678a994cac5b91249a7247652db) (k 7 15 0x2521328d5dcac29e9296f2b4a48ec85664a8b38bc2ca346c8e8e246846aed279e96e4c52185a52db1064cca759a364ad1f15257ace1613f45e628faa690c2d1b5187f225b6d12969d854a973d234cf959218d83094e8eaa48d48576152932edb707)) (br 93 (k 7 11 0x12a4f89f2a8b5155528dcad2512b98a431721649c8d42db62bd2d08e7942d662452a0db968fa8ec2d2949e42d716d2a6622251f4896294851d53394a68249e430d131469315068650e42485314449da36a713f98ccd5307) (br 84 (k 7 15 0x44c41c9f2ae568d883c7cb36d898ca62626283b2d1399a4c5646f24cdb246522b62298a7289098cacd18984444141c3795a429325a97658afa0f2b273132529cccc7359b3c44c97599468da9c95a3668c2c4453995a969da8e9993b94913345293a894a631349a3633d566da16af) (br 81 (k 5 12 0x1c8cb46d133fb12b6926a194eb5092a42b568c2cb7) (k 7 15 0x8d53accdb2523cc2c89a62928b336e1b390599a32b1e52585c8432cdb98839a6689acd1b12659912db1214ad2659b2c71af8cf4cd1b44ccb24c59a3655abc659fe860abad9332bd669315a49a2446956498a11fcd165b3e4e32c98a4b174a52126290b4616b51562ad5e2bc93859b6912164188d1ad274cd0b599270cf2268634666cb24c948e253acc8bc2d6a97)))))
(br 141
(br 90 (k 6 15 0x2355f42ca924486d0454a56245b7290eabc91a9486336e164d9525351dafc8451686af9395664f111214aef2aea4aa6a3a23edb9e93d534aa36cfb388ab36d1a2831f4a64e4acdb236da4e616c1) (br 87 (k 6 11 0x3cb44951bc83a27b922683a154b1af0b0a368a568b952a704990ad189a166bb3c2b2a2c8529a18fa484a98c885c861a48490a54245829fb6daebb) (br 84 (k 7 11 0x485294e6f29e92bb6cb494af29c8db28e7a4f5211673a3ed19b6890a7d2b4e65a5d1564acab7d9b68599e8d096a8ad145d397dc744860e8c907435193090d379192230d53a2e23288a242f88da2a3acf2530727e8cb05f6bb) (br 81 (k 6 13 0x13e6dce51115f9ca22915144ba332123a29d1f24c57cba8e9fd274450b465a2535254b51d9091f176d76da2ec1) (br 96 (br 109 (k 6 13 0x46a7cbf3fc7c4fa2ebb0d14963e999769324449d113fa3246a5427cfe4892ab742c4e5215b52d268894e50b46a642653349a16a1) (br 139 (k 1 1 0xfb) (k 6 15 0x12795bed07465760e6c59fe93a3afb16f074652641a264e5274451955a7c4f91a8c9254661655c845b8fe4c88d244464e63092f3325b0711249a651d55906858932baa6a5b1f2324bb3df6d1))) (k 6 13 0x12b4b4db09196c442461a4fd0d4f93f6dce49cc646b9962460e8688e5550d428f252555434aca77258591a21a912153625a8e91d3fef292c1c6790acbaf8a299f4129d2523453c363321))))))
(br 140 (k 5 10 0x2ee3edb13925e9e8b94e68c2c5d99e22e92aeccfc688fa6685a65a13aa357d19e5d) (br 142 (k 3 4 0x4ad314a45da6307) (br 166 (k 5 6 0x24b654c4d112a19e3f9d5a28d24e8592b689ae2caacb46624d) (br 70 (k 4 6 0x42c2a481859b707127959276da16d1) (br 38 (k 3 6 0x4ac53aee0e6b9a30b) (br 190 (k 5 9 0x107107586164ce565e71a9284ac1d9158525b29a32d) (k 6 15 0x12b35c598fe5d9b70707f1c4a92dcb0aaea5947aca76a2c2c42d7625bc83292b07216d734525c684c53f58d4b5160e0f5ae688812ec2c8594e99adca9b2a532d)))))))))))))
(br 101
(br 104
(br 99
(br 88 (k 5 8 0x859f424e4e90a1c22c93368a224d6627c8f24e2b092421b50f2b62aff) (br 73 (k 5 10 0x10e4f1f44c93c2d334b47f916a888796c5415234a3315899fe4bc6c474835493e3e9025aa2709) (br 133 (k 4 6 0x89c748aab48aa368788f2ce12752126b) (br 138 (br 53 (k 3 4 0x2b47d214b5) (br 48 (k 3 4 0x4a5192a509) (k 6 15 0x39d1c4cc7d330991174727e2627ee631a66399067f05519d1b3a8b5848bc1fd36265fe3e8ad848e45495a4c9422d4fa4315a5a8ad1f6124d1062a4a122c37a64ea57))) (k 3 5 0x4bd4d331cd13)))))
(br 135 (k 6 11 0x4a489093d1cdb2de524a479b0931ac8ab29c8b2baa3a0c4c44d4e5689687b312b55250d254b93150d2544d4642d4344cfb090b14556aff) (br 81 (k 5 13 0x225571d26cad27c26c7d8e91f50d3745d494944b087348f2459023e936ad8491d8da4226e8eb5) (k 7 15 0x3fc7d21c9b0ad4ad1d44d5244d2bb491d94c9cae8a92867f2f4958e83e9029305f499665baa5172555a4293e49d2f3fd1345c248990e45929938538b645ab61208336a5a1124ac7d434dd198e83a9fd5a4fc2553331418991f4d9117f8ad1553691533d5a8eaa6131b1361267f1c4634d2a922a679278fa4a8cc742b63ea7a92a1a628cd8c4d91f56d548327e1297))))
(br 80
(br 99 (k 6 11 0x40b34b593ac43fd632112b4755190a1f0b24c4d9f6588a8b35273fe224cd2b908835d4994cc24d9a5493b494844d93b2b8cc5416a932759a3e936971214390f485feb3) (br 135 (k 5 9 0x4a4495316ba1a7f8b1cc5074a51566c848ba4266c445550d4c59a889fea9) (k 7 15 0x98c851744493ada85acca92322a24cac52947d0b2266242cf61264ec65114ba9a25d4d41d118d85896a8b12b5696aa9099e15451334193e4cd459cd4d2b8caf5178a84de363f92b99c1c971464b862338b129d17312c64eaa245a2e548974fc5642cd)))
(br 84
(br 102
(br 134 (k 4 4 0x29c90c2d1f25a838cab1) (br 86 (k 6 9 0x711647f22b4914e3ee2a8fcc4a494d41e369ca4e262db2632b5262b19169456828890f31e62a4ca48593a47d158b89890251a231f4669309) (br 152 (k 7 14 0x55185291748d1d4498ea47d0b4191513245ac4499850b29c459d6560b11acac95acf1f6156d41e1e8e9491623094ebd17455e12879d6aa71115184418ceb129c95a1e352e287db4e24123e7d91341d0b2671f4b52743c23c9b5a94e45cad1758887cad49948a9af52b45e3289) (k 7 15 0x4744faaa8ec7d1311558ca4144711ee9a1d5294b8715b43a93e95c7d8b5e499a4e9cbee2a47cfb8380e8ca3aa7295c55071491f0e27dc550b4a442d15388a2889d48aa0eb11a8389f7151634d41c8227447cfb4ae2a83ac58112f83c85112c8bd0bd28a2aa6d04a4a565e9c4610a19f71b05b33a4a568bac51319))))
(br 132 (br 86 (br 77 (k 5 9 0x454a99764e8cf28d11206925ea2f1f1028aa6319) (br 52 (k 5 15 0x4cd2f888829da6240d24a4b1cbd59cbdc5c1d5714566240a93191271317afb) (k 2 3 0x11f4c543))) (k 7 15 0x1768ea72731465aa3a9b29b3744c4f8cf2c44fa728922a595e89f4e69a2e951067d454d504cab6c5cc72a3498e84fa3a71149399368ba253b1923a4d86a484b226d5d1634d1b6a4c745d44d5453ca78f64b912738fa6e899552ed6d174a4a831d8c86d1ec9744d36950588c25550fb6a244fa1e712aa87a54da2249b2556d969150bb43ce64da257b31)) (k 7 13 0x8da2ad307593a2ac710d98a730f2da9e95a4ed1d22256a33155d91749d0d4e51524e8bc648a92b434a258a632924f11053cc4e23286f1ec974aa1b21698498ea992d58e9b1a6293118a91187a364367246c2b58e6dc549798e89a4e8da1ad38c90d5a50718f1923e5d94f310d32ee3232c5642ff)))
(br 76
(br 132 (br 109 (k 4 6 0x12e8aaac455565eb1cb3085cc5ae87a4ab5) (br 139 (k 5 10 0x146bfe3c699377d5ac5d98ebe825d0ebb31c5f26d03192628ca3ed70d785a6713) (br 144 (k 5 8 0x59b0b254dc3fd1b42e9b1925c8cda44b4e24a8bb27d0f3e9ff31) (br 174 (k 4 7 0x49492af459a5420529544b192a26c7) (br 99 (k 7 15 0x113568fa928933fe63490813fe62bd149369663da54b58714991f25d02455ffad0bb27502499157fe8c989f64c4fba48ca4aa4b990bb40925cc9255e87d49531a486d4ae3c7da329292a216755449d2c515a4e14465663d8711f62b7b1027f9263ea267d8d326e4a1ccbb1852b67) (k 7 14 0x10b464a1a667da174915a8ca6292a26d32925b54d4b54998a4ab521647d0f44da76723ab0a829887720afa31a6b95ab5c7cfb44ea6224a727411319495762d5ae4195b5340856a9281186b22eca4cc42ecad35e631f15b157f89d34cb50aa3c8da429165193a5aacc8fa267b112b089a3e95b15bd8504b144d2444ea67fcc465254185764586f4bab6cebd)))))) (k 8 15 0x95434b34541c4ad2259a349154d8fa6b90d25436b1cb34989597656926cd24e1dda651a6cd71c869a16cd16a5d9462ecb528e2a9b0aad737893b1c6392ac2a9290b4dff31136909ae31cb3498cd22a9b35e8f29044c6e724e91b9982cd317f936c790856bfc56a57131cc9b1414c5217f91f4c536bb8a9850b256b1c9f282388a8c56623fe56bd0abc297adb04758a83491078dc351708b27483c6cb22f4a735ce3216694904f95b154e6a68da66bd31c8a99b2b13a66c8447e6693c5da719))
(br 88 (br 99 (br 138 (k 5 8 0x4f9f436a5a5e9045907d21d3e5193aad4f44f8871a55a504fb4253a4850b19) (k 6 15 0x92a330915a4a84650b519262b52b09214b54b4da093254db09484b51a89327c8f21884a426690a9f2acbf312223edfe43e265cc4ac95311164aab456c6612b3)) (br 90 (k 6 14 0x8f21e24cc42ad0f44a2a2ecd743c9c8c32b9884b1be52bd2124e90421287cc5615ea7a4d04d90247af66259095c550f4a66288a92849c428d024947188a13171494e50998c840b3394a6628399f0d) (br 102 (k 7 12 0x4453124a53c6423d158c8894e54998a528b093a2e62812723894944844c55271ff2b8c949464a4903314561222b534ae52bd1295ea9b5d05191e34c9b4fa0440dae628c93347d0712798c5623172129c8712763213998a0e7d1964b2108cd1d0b54672a4a5243e0f0d) (k 8 15 0x28d9e2fa0e44b5d273fc99aba4ce5690a2f151154b539989192865993f2b43498912869f51f9388dd1459a9a98ce52d256aec56264b44551b49632bd57483a2a98c850d7fb4c275ae89c3c496dac6a9aa4a5a568ab43c47dfe9f5e955ae91f4462e4c5199089f464204551f5365692abd17a4aaab5d1338fa3317485764c54934d1923e7da4a8c9494946d32af46997b5d2331712535cfb215188bab4954553b09)))) (k 8 15 0x10b49c8ec6455262b0a4a0e31f3ed0ba4ad44b52a4946956b4c3fd3e16c7f4cd764953a0a240c6499aaf31495a617731504d75a81fee2b534ccd0b54763e899f74111d275255a99a69d442ed395acc442cb725c9b5a8f22d5254e9a651a4af40bb40b22a89a7255ed7498869d25554c45c55569cce3e42d1f33e26099a74ad2f50237aec5eb36331712529d3a51806acd1359d5f4bd535af3114d98ce51d075a8b22b0a1e98a23255a92adb))))))
(br 104
(br 99
(br 133
(k 8 14 0x1152cc59a062ea525b902751fc24a4aa46424acad0be918aa1f3127640d532ccb6a924acc6564c57e2cd319babc4ae068da1e4a62a4550346e921493996b1543d0d98a320cfa4cac4d2550d90c74a8a2a48b122da4aa4b31b48fb4dc4aa6f3109598da5520c14c4cf488b356a1f51ac8acd857361555435314964215eb7262aa95a87d6448a4e532705d5496224c39ac4495669b8b326e3e7d9d4929524098259a38bf4dcb9aa6318c14989551c7c559825f96a5b946fb4884ac7c4b63f4912699cdc59c9460c663a49d29585551667da671913626c3d59c949f8f6519671f16b31568a32cd2587c2451c95957a3d244996f294662a256a925699564a9a7b299393705acc5593e91a2d567a6abb47127a3d8cbd96a2eab61313)
(br 103
(br 125 (k 6 13 0x244167378f911999756256146c6f15aaec46524ce322354d98856aa49b96c2425c3da447321cb3548732cd36424a1306331d0a3a3556439664551b5ed364763313) (k 8 15 0x45c251d2bc09f358b6a324e4e1cd2d24d4b1224a92727558fe52c48aad5209f5492296c9c48c2456943154d9274549b47633131331594644990ea92992522d1eb393a1e0a61fc9c41c3e272b1634daa60af4da4e560a9a9a6c7b24e3e99884c9ca946451542bca3e2451f4748e2a61a9b899134dc869528ea6d471b023d2f93a96b31eca320d0e48850946b357a12424498e655946a912a3992651967272568dc662703))
(br 88 (k 7 15 0x2436b4448124c1b47d10e3eab48a92e9f16ea8a528ca0df616efb2ae7624f191f7374960623f1517c978dc24848a6a5a56c25f6a5a7695cc44c8f227c9384884a5b312cd151545f5b88da7a236a690a4c9f53e1846956c5479095a395a4fc263225a73126874f43d43553130ad20df62ce568da26498b345606ff04263224e2b135583e9071323d460a995c556343e06af) (br 73 (k 7 12 0x911de4e8495e0f69fc7c8ca568ec55371b4cc48a3a57a8c3e95ea390623f279592b7facc8fa324252751d3d47d8249d2d28e4fa53099891d4ad662a42626d0b27d48dc498a9216f6d94cac84a925496e30633470a1549495bc762b1325211d94aa48d23ab528566257334dc94a3b134655125237a269ba3347608b3534c19e92e5142855215f292a56ea098984c4d514662b03) (br 138 (br 53 (k 6 11 0x2447f1470feb789a9e8891d989212dc6f4465729088ad536a88a1204b55bd248fa9249cb78987f98c2426d5a4298319) (br 48 (k 5 8 0x4895a4cc738ebed2b252849528cc4c84a56898978cc0ca3) (br 63 (k 6 13 0x2b51d233474d8b6318ab2dce627cab41893a6347474b745c4c89ccc26c731ee8e16a4c9529bbf9061752222c9b20c7b569131cc94a63338ebec848a3a6cab2de2613655ab63303) (k 7 15 0x23e9b1c4b70b398a232724e5487b525378fccc106ff424915482a676c490ab318c269cc834d88ea8e95acd339383eccd6efb256b9aa68fa671b1362bd1d95c0c526da4de5284b120722e8de7fdb5895486095b295a5092a56e2a52929a98c264f13)))) (k 5 9 0x2228da4e3192739aa6fb13e1c49539a6c5b93713))))))
(br 96
(br 133
(br 72 (k 8 13 0xe32d5346d16e8d22b9122681a3687a9a43d274b66225b291e4998a893a2b31262a6a2b13146fb84db42c27196a62a691a42494cb55d5342849928e52b2a9a8d2f6db9d11a98961252b0c748dda8a12bd132247125aaea9f3a545154872235226819063c889518a3539429501c9b4bd236122f6d23c9325751d0444697a9926369a8869204491e4993a829cda87c2551212b0a631d1565099ebd4496d6758d5a499d74aeb3a3d10f5596a4c9468d2f65325) (br 107 (k 7 14 0x22a90a4cbd24220a6214d49cdd3184909b4884a4ccf206b23ca548da4e818bd90a1ea114344c731fc7b24d5e992068aa4e266422261e24d5e48542b31594c5215091ab508b4545b1fe962568b87a3610242a428aabd26a7) (br 87 (k 7 14 0x24ca133d1320e898fe4852d495091533144d0653ca75ecb51e94f50d3d2132541c9747098d368eae9479e8ba75286598994a45ac264a133a1c0d098ca26486631d262b0a324764296a4e4852981cac4f5664c6862865aa9f31486570f) (k 7 15 0x464cf37c4992a5496e2ac44926a9152a72568e10229d6a469524a86917557473a892a9c928ba7d97aa3159535123aad4a9254acc663a2aca914f1f87c2427e45a9cab36ccf24a8cc25270a32d4a1206629493284c545997f03263218e91549d0395853956475673150d3d16655c9c28eb2b59b71f4ae1e87))))
(br 83
(k 7 12 0x8eccca1a32af1158e93e8cb7c5ba32227471525bc3c6fa7c84a329ec7666b30d74b5332451d898a19525bc4e1e90a8c262a9466262a4b787caca3844a12732456e54a3211f5ba32d7232af23e9151c6c43d15898b7226918490ea891d42632ab)
(br 103
(k 7 13 0x253274c48e942464d641abd0912750d225792711d3992250c6c4aabcdf4990713109495ae8c88c93ed78f92554d935f4a14544faa70f45e26a324e15727234a995a324acbd2d5ae464d71ae835786bc9d192a6120a13592aa31263d942af2fc831528caae2703236819be13ea925cbd1528c912ab2d61227cab0e23fc753109746c252228450ad5aefb)
(br 138
(br 63 (k 6 12 0x152849d450a123a902552124c84cd146915e4b94644c269a35d192bc999e8891a4711d479204994263a4d11248956244935a97e578892d47920d461c489549745451955946bd) (br 58 (br 142 (k 5 12 0x24652b749d99252491a4592a27926453551b69314870a5467aa916d614a97da3f09) (br 166 (k 4 9 0x90a863244932348af25d1984934a9) (k 5 15 0x2ad22438b6891265288a1254aa2909196067a5d232465ae4d))) (br 140 (k 2 3 0x994f509) (br 84 (k 5 7 0xb627d2b2ea4c2e8ab3d53454509b68c22da5dc2a7b1d) (br 91 (k 6 15 0x5d134850988ca2ea52a323c9312951a7dae7f929585514754d2db2d0924288abd48828e62d73fef289073448e214d268ba1ea4d0a5b523090d73fc5ea456d5e51288a4279) (k 5 10 0x4a4429414c51129a98c248eada84e65122456d444f24c9131af374c65327))))))
(br 143
(br 63 (k 6 14 0x43d565f9bf1335c13234c6dae8e90ea30e62447344d071dd56499ae478992d57e2448792ad75b8d71cc6ba548f21d46db0e6489fefb) (k 8 15 0x4acd744c9108d2dca951a1e4bc247d9571b1f689966df12212a92b6c488e64abec999bf1384a561aedb4ae4229a96a452b8da4c27d0f84851c3d2b25d1b24dae25d2146dfe4d07125a5ea2522267094ecfb44e3a4251b6b8a325e1e571ae1571d35e12475136f8d787984245563da267d87337d662454652c4f16c9728d1b166df499ac5764e4b89115654c24b344dbe24448a4d3d8d92b46e422271d4f61e75))
(br 158 (k 5 9 0xe71323696a4e87b5d314742531353e0628b338e88ec0d0e5a52d475ae14b57c4d274763693) (br 63 (k 6 9 0x439571311d89a4a46d3f83b6c425ae48bec8986bbed2f28e6bc4cff8487313e4186aaf3fc20cba918da4293) (br 73 (br 163 (k 7 14 0x2d46f23690a12a2c7484a364263a90eb4baa12a292b9d16e5163aa89528ce34175225a87a4a90a54835ece24adcdaa8a4f5d0fb4de129892740e266ba3435df683cb481a4ea78bf226738484faccbf7f8b720e89aa492aba8ec9d1957850906b70da712123ca352333) (br 168 (k 5 9 0x1558ebed072328da0eaf4c446606873fc4b51d22606d7) (br 173 (k 5 6 0x1531d23a4fbfc94a621c612912066fa1c2ce06d7) (br 178 (k 4 7 0x1333fc14d92d56670310399cacfb) (k 8 15 0x10912746439aa4da2e8ff2451a486ba3ed278e9d444e122eaa2c7632989841476d89a4e0b33696b254b513848ff426222ab0998a248490e418b748a566b89fc0d3349c585f692c25215163a0ba428da9142447abcd7212a922727ae895c4d311224fac7090b381b5d1a2126bbed1b212b096db4c4c90c1e5b2912b0be9f89a624389f55612555fe6bde41066d5748daa9278e8bf23caf2253e22522244d7212a2a431d24f5d131489ae8d1f68da0e22d6789cb6536f))))) (k 7 9 0x41aacb52fca30df89a56732260995fc4e062d497a7ea38d93125d074ae1ed714681a5635d274ae224750949d5d2f5b637a1c93aea5a86fa4e5dae9073ee5a0c65baac9525c9f5e8b70df5baa24c64eab254da91)))))))))
(br 111
(br 72
(br 103 (k 6 11 0x89a06a327c29d078584a62a9b1ec8342ca389a06af0526368aa4e9389892a4c9723e068588ebed0b40d272bd56b5) (br 94 (k 5 8 0xa32acd62628aa7f094a4c30b1094551f5592a4b93e89) (br 90 (k 6 10 0x89cc454c1c971b68da271f1b64da26a71565fa7657a261c5133dc2c42c7f3488e95afb41cb6cc6523c91341d31b4c54b6b3a92a1a17c9b13687c4cfa89) (br 87 (k 4 8 0x26c1ed3f85a0e999131c5075393141e2abf) (br 86 (k 4 5 0x4c4a8c2c538f3151fc97) (k 8 15 0x10b40d5103ecc6127527e98ca47d89398a3f1529a8e8fa0d56d2267d8a94d436a28926283912a287d5254d8aa847da3e4da5c990368ba3ec5447e1b515b8d24388991abf06d5b8ca319dd2620cd6a31124b8fb8a85f4faa6a3b158988a91e669f04250d9fa626d26286a1e8941d1585a66475093fe364542dcdb0943e26a7098ca626859133eca336e3e1b444d265f53aa442c6dc7c6da07372f8fb239154191542c7da06934d88fc253126286a25155387514f3f2168ba3e7dcc507075859ec23e6d1747d84a241c5f69ba3e83c557eab))))))
(br 127 (k 6 11 0x2bd664faa456ad52124e266325b8611e47f568b32855e5e8792256b150bd2bc9f2b48e93e56ad5b64d9078d93343e26a713344cb32f53e33aaa878611e55ab1) (br 132 (k 7 15 0x46d030a71ad362f92e42d5eb71263ca3e67acc8993e23a87a8cb72b4af858fb46d0b6789f44887a3a56c2d1b2acb336d4ebd1314847da26cf1271f29c895996ea90214a34dadcaf23abf85856adcbf8fa541f659a063ecb3aa9b47d3a89b21c611023288124c8f348fa188c2a313628d0e479e433ef640c8e7f1f68ba3e8da5d5a11167c4c89a4f3b45c4ddf71b4f867a26a32ccab46e1eb1) (br 87 (k 7 13 0xa95147d0999d5438590b454a74ddb6515278d859c66074744c2d4a985a7a948a92d4ea2a54e166a94b4bd1f4b5679292662b1d14e5090b4a952831292648c85234933150c218d14da24842cd23ea4c8121c8f5a87525a5ab3cf22666da3685a4c43b3ca754ab45aa2a44d154ed365195633c93599b69f) (br 137 (k 7 13 0xb103ea2d5a879b42fe32611191ccc2ba8a12c4aaa304490eb133cbd2cd3e2c4b787a149e9334ee924768279058a8cb32de1e33cbf2ccb78e8bd2dcb34f95a4749f1e4854dcb40aa96936599492d24a923c8a321ca710e9f0924555942cf29b8e88da5a4b46743ca5595047909333ec749568b340cdb87ad45194e4fa1e5892d224b15996ea9) (k 8 15 0x5693efb2fc28d6a4f885ad54e6797e33329224791295ba1693c54949324ad75454644c92b213ec7416a932c4b30da46a1a456dac08fa2367dc9e8a75a388ca3ea7c545390b1fe4eb52a48aa9e5496b455688a99f2745cb336d3e4183ed418a94e2249fa2a4994ad4992552123e7d91f5999ea98e9374bd272d2a890a4756a5491d90c2c5ba4255d2c48617432aea8a964295296a433b1264496267acc49d2d5aa42224b354b6e629b))))))
(br 129
(br 84
(k 8 15 0x84a248f94887c4e2aab42ca3044a128abed0d489294546f4bd0f899feb722a89abc7f8a5cac8b5792744c9ba2641abc06a56874265247494a131313688bec4869a9e8bb192268c95e2a4752724e93426164ed13424ff11394a169b44acc4ad0b5982fa9297ace3a28c9325459a1e2d453958c62d8e63d9468789875554ad26690c6451c4e121271348849a9644c7142a1645acd5ecf166a19478989b21df61566795e7ddb65622657a0ca2cae5a4b47a0f67a1b61e4b5210ff41d450f6061ab1)
(br 90
(br 133 (k 6 14 0x1294f50d4958112d606929ea1b1d15fa4d8cbad3c5b902a3cec29292a6c916ba1b6949cba93749653593222bf3b47529a4a4b210af3d96627694c74a696267966d729ab6b4294ab64b09) (br 138 (k 7 12 0x29294b129b0bf36c9328e9b1c6bf132273d129446befb147afb12bea232b09b89889a6e921269b4a5f62ae94d1d7d9589b25a8ea66fb09ba39af1384db4425493eaf250888912518c23f963376b8a4c4e7a4a569584612c46ba242b962499e521446564245fc4c509b651962d726df6b7) (br 103 (k 6 12 0x21d47133ec9291d2b50f899226b8a135cb3578ab2ccab43116599c4949134a52584a428d089da5594968290a5223a6bc961327) (br 88 (k 5 8 0x4b8ff2ad132b2567fa425928e9e91e50844a6d2e51c9736b5d0f) (br 158 (k 4 6 0x1274748e9694fd2d4751329) (k 7 15 0x4b5455e612a0a92ad24f2b12584a431d1279f92e5991305f86a86a48a19ba26d749493aea96a131d2268ea772b43d124fc97137147136b8851f52287a24ff2929212b35ca3b4a1e8925c24d1e37a1f5b5dc93cfc6ba86a48892be269b9fe5347))))))
(br 75 (k 6 12 0x1194950d6b956b12dc2dd628aacc25a86a9ac0a8b2110645a15095885ec64b78a848a4c95a0d9eaf) (br 72 (k 6 11 0x448f7291ad0b089284fb5ba17152b4bd2266b95656b3c436165b8958f72951d0b9f85f96950479524a15bc4c5bcae2a525094a435e1693cac93c4d9eaf) (br 87 (k 7 12 0x8590a50add3d15a4ca173f0852f64284899a53212144cd2984ab526b3085a4a952b65a35c95a32952cc86a14bd90889ab48522e12cf25a6a5815164250d374fc26ca3a6b5e1211651d3d2744cd74259eb1084a52a324d62429425e854545a6963636eb374a49da6f214ce32525194a494a32a10cf3c8b730ab4bd2329995899284a4a5284a6c5d66e949455d56995a671909b589425eade2715) (br 138 (br 142 (k 0 0 0x0) (br 135 (k 0 0 0x0) (k 5 15 0x16f1342489936ad094a429ea5a1e9fc4f53c8ca3d62679665f889ac55ad7))) (k 6 13 0x10f51c264615891a4a97e56b5d1d16285a6c878a2ac5ae852525595a5e81b4fe47b5c59ab562474ad8592535c6bc4cbf67c245999f21)))))))
(br 132
(br 87
(br 137 (br 135 (k 2 2 0x156cf) (br 107 (k 5 12 0x42cb14a44f9625e95a2f6ba6db0ab3a931515685b3c5a97ab3) (br 86 (k 5 8 0x18b0b72f62a67d9c252b5a3ae33150c3aa162a65226ca327e2ab3) (br 163 (br 94 (k 3 5 0x3da7cb333c91) (k 6 15 0xb15241d4952a48327c9198db4a9974b3e748ca4e5a952cf63429e834593e6dacf4d0a98a99f5d24e4f952b3)) (k 5 10 0xcf0a4e74fab3a8698898ac448a22cf134a9254bd4fdc4b3))))) (k 7 15 0x1270939397b2517a8b94f19106499662eb6d28e87af4a796aad4b49faa655dfc4892a56d8490a2f4d9888ba5331a187529ea9a42a486ba2d7b54e9a6d1271cd0f9897c7b136359aecf0815e83ac9d4956ace4a454d727e6baf51d13f4c5338aab48eaa498a56330b22a5e84896a54c2d2925a5e9531529e621464ac2d2929cbd92b6ca68b751856b5cbf8ca862d4b14cc1b5633f1447b126971aeb9b3e4b1b))
(br 81 (k 7 14 0x23a87234cf21e8ea9c468ba10a2ea248aa9d225b4aab706d195064b61e4fac45689f43cad26849b6d1b1d8ad5384861e8e95b0b14edb1365fc6e4a09b1f55a8ec7c9f9b8ad125859570f27cdb9891f23f1514d18e3ea71159ba4ea1a5292c6cb36b8b113e8e95a6bd6c5ba16448b727d2658cdc3593e8e9af497d8d743c56dd49f57c6b95b4945e26b5) (br 75 (k 6 12 0x49d1f286a8a4f3115a8fa32a90b1515664f96e67899ca5114751f1152c6da388b335eb6c2c9d6afb0558f71f0ab8f94e58d0d3322c932b6a4a8658bed6b1b1265391b24ca71f65994e6bc556adb) (br 72 (k 7 12 0x2268da4c8529c44cfe44d263a9135389315c6b1d4a72fc541fd566d97e4f87f4d90f3589b36d267b10b55a26498ab42cad7db3cb6b3a1a8fa4292623c5a53a2436c8ac4c8abed6e11e44adcab4f85d4d845b6c9b5396d6159e3eccf26d5aa9) (br 90 (br 135 (k 5 12 0xad8f6a719ccf47c598ab2c4ad92c2d3b166559ae9da2d1b11633cb322ea713216db) (br 141 (k 6 10 0x6ba9224d339ba86fb14d234bd4f88aa6d0b36dae26d5b1f16754e2a4499eac9536169a35e931323a4f9ae1b48933ce6b788933e4f25) (k 7 15 0x12947525252fb4ecdb4bca3c4cff056cc61615333b0abdd6d0b8f8b324e6e9da8615aa39af5345e261374991f42c89598e6a1dc4b8e15f7271538f9fe8b95324df6a18fb9d8894bd3b22c33a4ccf29d4359845ab51d85cfc24c8923d56589135487353893a22a1bec8bc4cb34f88bacc5b94e2fa2d5a0679137193c945c56750eda9bbee3b33))) (k 5 9 0x43c33a1e679b48e8674764e56821cea8d4742dab5164bd1387acc14f1f1b73113e87c4ce6b7))))))
(br 135
(br 84 (k 6 11 0x12953cac45b3d5eb32b2988ee5785399eaf59c4c57c6c2be628fc2c224b342d6adb087564694c626a3) (br 81 (k 6 9 0xa724a495b6d7093ca59e3d9664a62a5d4b160663130b3a1867967134ecdb9396e14e47a53312ce16af) (k 7 15 0x132a1c86629fa2b0b44c95aa223e166784ca14a153accdb1436b95e1436b90eab284a72be1608b6b95eab3fe362532750cb78992910b2ac8d22d9e1a45953d6442d424691e22d5153a25664550b15646a25b6b514385a2624a53c2c35caf55c6c5ba87135a838a250b2bdb6910a7598b7579068d88a8fe99ad5b697)))
(br 84 (br 72 (k 5 11 0x4a591625275a5514c4bb6d14e2d3314a498d265aa68d45399ead) (k 7 15 0x146678fead27ca48db29d5a4ceda4c5414ce7b1d08d8bf498e882b491da08a322d2d9888734c4c959b63aa7a1d4ba44cdb8e93e25d5a51837a3e888ae4499c8f4bc8b25ca35991b44d4e9b1134d94e5996eff)) (br 148 (br 152 (k 4 7 0x51a4e8393f546c297db4a8a171d) (br 131 (k 4 5 0x237512bc499b70b0ab89a66b7) (k 6 15 0x2f25e54164549ab9474776235d1dd391b36d47c99791af1bc484dc6efe51d2754e5e2bca325b27b0c4ca592e51e4e9f91328f5b35d278da22fb15e998b6add7b57e367d8af4fe172b))) (br 164 (br 91 (k 6 13 0x1229f92e754cca324cb103e942a33f8ea58926790fe1e5265386457a66518a489a667dafe88946390a344e3a262a36b8388f2355b4751f52289) (k 7 15 0x1134ecfb46c8911ba3b426da224983a44d17137a394e49c6eda3ec95a831347d214c74a15e51c4d1f2266ba3e88c6f2e3ed1b1b713c491f54d4b2cd2b36d3b44ef69b1f698a7636e3e83828d3fa3a8ad723e83ced1d8dd44b5aae9fa66475374f495a6e59b5d3b2569da6696c4cb5cc49592b9eaa6678e55e262ad51a370b)) (k 7 13 0x9b2dc8d94657d45614ad214444f52f2daad94e85cc493c4498c84d24ad6715ba51e6262a285cc511504936912d6966227abcd050b3c9644d9895ba4eb4a8e4892742d13116b1a7a96db4b6e946b8618e923892568ea5b799889eada98b5c989d51d246a24c5274b62289))))))))))
(br 107
(br 96
(br 140
(br 144 (k 6 12 0x21453a6453a2aa124a24ab31dd324793e2ecb3264b1538e250af427d9129d0a3c853934cd4c8cd50d3440d0b848822a89f6692b2cd0ba290b46ce228cb310455515429d) (br 129 (k 7 15 0x2cc8d0ce9325c0b3854f97a5d92e4c909588972644a2f543570e22c85dd5d7a490e2c28b3692525884e9624d2f4355556d44899328b133cb26d1094491d408da3345ba746513d4e9d4792c4991b49eada8ea04b216542a3) (k 6 11 0x36d2b45c2ed4545cb3859f647db69fc24a9ae6518515f75313a328ee44aed7a47c5195ebb42db628abb44cdb95c6c28df65e9661465927a812f5b629d4f5165715)))
(br 146
(br 80 (k 6 10 0x714e97b21505310db28e3642ccf87a0613a692f46590ce4858ea7919a5e91a990730ea9f28cb5818452f672668bd2561f29) (br 56 (k 6 10 0x14d4ee166784e92269acc854111b909374b4cf8185a93b0b6dc24589e442c8e97b6917b518193f2d54f8793f36e1329) (br 44 (k 5 10 0x216992c4791d49112d66581ac9325664288a6240d4f1961295) (br 38 (k 5 13 0xa325c9f1e59abe97a9ea047531a96a648d07727ebf53e125e5694c652474f295) (br 32 (k 5 8 0x2ecdb0bd4842c6169fc0e123c89146c7f43e5295) (k 8 15 0x32c253917a4c869545594a49946851d296da062fe1709505214ad840730910b1e88e69408ea4251a4c82d08d5fac2234ef094ade46da2e42cdb9089f97b09565214a52b311213489284a52588ea1546d4c840d7e3b8e64f929276c309092ac8b51d4a8754a494a56621d132264729ea528f8c24f962678914c42ecb15fac23b8cb091e4994a8a4256129c92917630ce45242479265415652924295b0858c24cd564954a66235))))))
(br 158
(br 74 (k 5 9 0x29d5144495d054f45c94a168baa2474b7a0c6c4a61f271f6474b7a0a2303) (br 152 (k 5 9 0x164bd16a42aa28909fa2e81448895e90b2cc5487cb48ba2b27) (br 148 (k 5 7 0x11b4b5272822257b031126515f49d0b1060640ccb5d) (br 136 (k 3 5 0x59081268ba5b51a89) (k 7 15 0xc7135b5379396e59d533fd65812d2c095449d4344c7449d03454b236d7a46eba42c631fc8d12b8da2a87d64acef44aeb22d2ba41115348839505bc6d2f4572a5547512115ac869ca8aa8932ce42697aae8bd204ca23a812f67351)))))
(br 152 (br 74 (k 5 10 0x67a3ecca8a94cad3f133170a9c7d296d8db5e91f8b844a52db9fc2429b0985a5721) (br 80 (k 5 8 0x959462f50b47db689c3c2f6568bc542f616519b721) (br 144 (k 3 4 0x2b30b36c2c61709) (br 50 (k 5 10 0x167094a428c9155e129caa228cb3968b328d131465bb6e1e13ecd2362a89) (k 7 15 0x5ec55515a52933422a8d205b67dc2424e7fa168fb6cb359d3f45e122f65a16651dc44a5665d9b689caca1cfc6dc5e1e4b46691a8123a4514e4893ebd8aa2414d4e5888599e8fc3c8b99a4f97b2d0a5b6e3e67a170924e85c551259))))) (k 7 15 0x24e81ca481c8511088a8a94b6e3e899f7090b529eb24c85ac0d2143c95948fba8866ca45956499a08db3ed2b44c659c82071d244cda0a9e53ca49922739aaa224a44a6068ad8511b6a84a0891ae88fc7459ca61288885a2f035351d25685c550f544ba903aeaa2a69518ed5481a2a87aab394454289)))))
(br 132
(br 68 (br 90 (br 86 (k 5 8 0xb328d4916648aed1b4fcfb11551d274a50b9b9f703) (k 6 15 0x40d118bcdd2d4752f2268da2e9fc7cfb1438fa167db6c5dabea4a1e8b82f4a36d5bc25c8d444993688a409c54923e8797caba9db628d0f89889af5f731)) (k 7 15 0x1292c48cb3c2bebad849981a362cc9ba5295aa82f63737a48bd93751a3a93ad30336ca1ad30b8c91743cb30915e92adb988912aaa4a33037daec89a3622687cc44bd2d7da3e98a27495e8a344c934f81b4bd5893a67a17192328bc545da2f494752d4a60629c9c97a4eadc5196e4eaedb6cd)) (br 72 (k 6 15 0x950cf2f55a40cab17b0b44e4a44e62af0974a8569eca494715819f606b20c773d92e67c0c484f667a2c8192e9515abd9290b486626daec819029097a2c88d9881033744e2a94c0d5ab5) (br 88 (k 7 14 0xcf12a90a2e255178d9252b5492549292b378182daf5f6bb1195257a26d134f93f33d49456068b90345ce242cfb9884fd274a4da67c0c9756b341f50b2ad495ea2e4f94d5251533c9781892a6f0346d1727cab389032f6264a90b98abc27e6d33cfab5) (br 90 (k 4 7 0x1d48198c2c85a752910b4fd668ba06ad) (k 6 15 0x166988c30b274585214c47f186169493abd0612067ea2a1eb4a4228921a6832c64ad09d90c950f5983fc64652b52e242652b4fb98aec2cc974c57657a8c465293ea6213185abd1f3891725d5acd)))))
(br 140
(br 93 (k 6 15 0x476a2208c2276c2a093b6556298ce44967327141184818190a93d142c6da9ba4a1633f534cf81a8a9c907206a2946b18db34204fa8697a4e83ea659b212768d9f7150cd81a3711) (br 138 (k 6 10 0xbf2b4b30fab133c5e8fe909465594e40c9f568a0ad67dc0c53a7d62cd13b81a1624238c0e8228230c0d424594eaf) (k 7 15 0x41a2d1b6796244a7485484990a18da7236d0b9082fd9ea142cbd818cf47ca7889033c91b17b034496e06d16ca386c6d1342c4fcac0b69b2ae363faf51710733e3685c8451e9a5be7e94a1667c0d62cd25233d6224281c2d2923685a268b97a81ac59a888518c29d215210a74593e6db3542af)))
(br 136 (br 80 (k 6 10 0x1374ae2a2c50a90867abcb7235230325c33d152c60616e93c0cdb8d91b36e1e90ad444d033ed9e1fe2a484ab499133ec9499f035894ecd) (br 68 (k 5 9 0x15a0fb5dab60691059aed631543c25abb43d229521a98856afb494b53143522b5) (br 64 (k 6 12 0x1653933d5115a9329c8796b1f2a2610b292e34750a32727dc0d5b1511321b1b66a1e20659ab50d255764e4795796ab1) (br 60 (k 6 12 0x23681d25255d99ead0ad16576498eb0d09b2dc8f25cab28c9f5684db3c5f25d0786966b10755d99e95) (k 7 15 0x19a9482cb34bb2bd230d1622428dac46986a7a7d1315a562852341255d99e4bc0c17ca75dc550f4889ca9258aa249652911d4610fe6966894c0d1543d5ead0393e892862ad4850d4c522b510a1165250d8daec81abd222dcb187a5481a1e1a4a4ac59a71))))) (br 144 (br 76 (k 5 11 0x5f94653926cd2d5030bb20ca327d9a59a062ed0325cb3378cd499feb1) (k 7 15 0x794e49c994819761c494b3d3f41d9b0d0e331206a4a541e5394a56a54459020e4abeb3d4d1633185ce48d9b7494a59a19b2b8a82c56a6699f4925433cbd534cd85aa3251518acde06a127241c97868ca989032ad2a1466d94ecd2d492c0d4291)) (k 7 11 0xccc9c25a26938debd2728145c9f2165196689c3c5196645cb35d95f1505a9230d44e068a881a6c899fd9a2068aa6cfb15a98a5692a1abb2ccde0a33ed12284ad8ac0c4d9f69f254b35b84492e59c0d0f1158190347d2b4fb352729))))))
(br 125
(br 132
(br 86
(br 129 (k 7 13 0x3486d1659a614445a98e4e8aaa257620cbd1b62a67a444952230a32790b54892a7103f91abb22ca32d48a99ecd22a7d44a045462a3f99e5d8cf4feaa5570abc86918467b349b8caa4a09221849125d765854794a2a990b3a8844d366696a72634bd9499e19a410da16b324a8fb9119a71b687f50ccd2dc9bbc8a8a83274cd252fa3490e4d902ccce632b1) (br 159 (k 7 14 0x9b408c238906c722c9513653a7cbd0474e59908f71232312058e4a9194c47d26d7a37c932cca326d3eb1085ad4df1f5661a57a66a2425c895d94654c468fe8328c85ccd8e910c733581504e25057d5448b489024450b0753352db8adb1516f27ee28922a97a3f5122329989334c4a0b1298c7d11aa837d9a2758e7117a7f8d28119e5d98632a9) (br 94 (k 4 8 0x992c44650b50c9b5d90b235be117314655353) (br 99 (k 7 15 0x92a62910da3da6248a041b485d4f5ab11624d9229509b1ed9e3f97633cb3aaaf28ca62a92622a502889614c5222175325563992264cd6642c9b2444593659a0458e64951665daa6a78f2a285a6ebfa26b69112c93bc8a4abcac257c9b42c98aa6a78513323353615795862a2a566244a967dec4a93e51d6b3fea644c2499e3692ea8d4d221fcbb555194c55371) (k 4 6 0xcf23e9ba665be5ebb176df)))))
(br 95 (br 152 (k 6 10 0x16d25ab30b1305677d534cd04aa657635982244b32ed4d4b562c70894893ebd1224cafeb1aaa9c93e2449f6098edb) (k 8 15 0x37cc72525dc0c88cfc369663d8bd2cd03122a327c4ce068589b4cd0b59aeccd44d2422258d249f36cbd449837918248962a4db42cc9f2f63e96d8444932678b10652ccdb39b048928cc74f85993e892c47d9c83893e890e68198ec18e894aa25899f03162c719ebd488448caa699e60c0c25a89819829519f4913258a2260accc75dc943351219a3697a991129d2568227cc736cc238812abb59a069d1fe598bb31d413eada8ea64bd4084f915819b6639cccd608154853e93abb2f56319)) (br 83 (k 7 15 0x133232c133cb12d41d45508d275128aaeccf2d4b7a4866a5a89256620ea9cb344e59ac12ed1d2de32a92c2928c133e32152bb2dcb5a4aba2332f23cdfa9acc304b18c8549ccff1a49b448fa4647d254998a1cc4b72156a890733fe32c1232a95d8891b48b274b10e65bb04b52a53e1524ad263abd0a94956a59851a2444ad4ab6693222444c757adb) (br 74 (br 96 (k 4 5 0x2ec589194e9762ee1673) (k 6 15 0x2352d5b5254667ea6a624baec4caacb120663a62b70895d98e98af4504814c576498bb0ca5da3241b1d6203f4d9fe239be278e64faec87448b123abb2dd52b3)) (br 71 (k 6 9 0xb30b1a699e16a6fa24b12165bb0567250c1162c736d5359c645984b9526f98eb3a985a9be54ace9331) (k 8 15 0x54ad4b72c44c96a54acc304b1328712f46697ab14dc9449576185525773124c9d598bb5e89f40c31c3d21662b3588bd0cf5e96331489f4455315d956103b288e98aec4eb1d66388bd27c5d8bb40d4663acc71588cd27c3d31c9d474bd2ecb316638a6230965522ec930e6a691a8a8ae3a9947160c6413b494c5765a84896ad1a4a98a32bb292b72ad7a2f4b74f9192ec5451d8da5a8cc552929b2581898a2248ad49f2aca92f5b616a9b23432aa4b7102389630b0a32d536389822ecb19396e33e172513a608c15196b6123a3064b5516224a5b4cd76162bb519524947144d83191325b97a46a5aa688cccea61530ba4cc56689))))))
(br 96
(br 102 (br 95 (k 4 6 0x29d251c488a33172041646d8ca2303) (k 6 15 0x858feab1229cb7c5b5529325cdb1b6a30658c91250a72aa8a904e6669da7ea2a96a9988a94ee33154b6561453fd15959766fa3b1925ab89768e8a2c5657315e91546d554662ea7)) (k 7 14 0x28d1731c2529f225392331d8198e8bafc51d1f448a94653a26719444a958a16b315d5ea2ea71620bb224e6639b71923295285be12b53c648c9c48912b8ca54a18d89fcc45e98e6dc662aff0a7448e24e54288a6227e95cc5551768dc95fe690819be8992889274b893a6d164e206a32881a565ec764b2924a22f254e8ba46ce4174bd94db5111bf3150889165114c4a11e52a2271b37d4e91))
(br 136
(k 8 15 0x16279565390a720ecf2755a33e1aa91199fa669692f098aa4915d98f3f26333089435532d7f89e99e99a6236e33394b62614258b1cdb434bf66b7c0914495aa95d96a5f93f5a58e52463c645d962b1c359a33456b1e271b15a2eafa9e91a2b53d236be2ecdfb69495b84c4ad5d96ea91525fb6c5b55ac77f89ccc54912b5655112d5398e6796eb6cc55aa4aa41fd1718ea95b551a49392a59798ac2a166c545f8bfb489d2c566122b75a4b33d8b531c54accbf6785a9192a55a5d97ecf19e6d15a4d9ec4acb4d45615e55aa4c559b03)
(br 140
(br 80 (k 7 11 0x4fcbd28f494e90adf0c77fa271b17a1fc54cc446ecea4c4c4ebfd2763c54898c78e9364289b5489ba882a67294a67138ac0c33d8e54a2e6d8a2af4b1206c795867b1d39338cf25ca313a5399e44a56bd206b1418cf24d2729d398e8b8b1d0345cdb09b679066d98ea919e85c355acd) (br 88 (k 7 14 0x4fc2b4952fdfe13a2ac551b49ca989b1c3fcd2455634d893c549b3e915b691598aec9388b214a30fac6a74a989c0c46c8b28cbb4ae2a21abb939265b9be456060a3368b220f32c712b4cd25504da33c8a2cb330345d0d5688ad1d1b4e499cac95af50d45d4ecd) (br 68 (k 5 12 0x5d947152741769b6faa454a271b05ea1c9b54c0c5397a56816aaaa0aa29894667ab4bd26d52cd) (br 64 (k 6 9 0x599b686b7c5d94e4eaf45ea271b177031761f4872b53ac705da1c5e94e5da6d5a49d3346d03454caa9) (br 60 (k 5 7 0x282a91c4b707118552ad0a94da54136a9819be8a8e2b3) (k 7 15 0xad06391e5baa4612ccca3fd2a0610a56d29c3154b34548d22e9b68756d44335492f4fa56a1a1034d94f51454cd0c429c9d33d9aad548bd2a420a752a0bba2aa5152c867932ad30d042ec2b576a98a87f8514dcfc4e52754c35be0cf5497e6397b3f4346d97a26cbd54c552766cc429d0d2f59a047d1349936ad6791e15b1515a95c6d4ecd2acb30a723d9ab71364ea164792a5999e30b1d5271))))))
(br 148 (br 84 (br 152 (k 4 8 0x14786886a7a9b21a5ea467e99b7c31eeb15) (br 137 (k 4 7 0x16b5b2cc81a5a99b3d1b31ca4a7315) (br 147 (k 4 6 0x23b3d55458c34730ad2561a2b6aa91) (br 142 (br 138 (k 1 1 0x16d) (k 5 15 0x2eaa89465596e2d54521d5a399664dc0cc74e5334b440d5a9ea1adf)) (k 1 1 0x115))))) (k 5 9 0x26c870c737c4c8989c45626b72066fa2a2d6269318f4f0c72dca12b4bd8acc44c52726d6f3b)) (k 7 11 0xbd45c5e96656aec5d96ea311232966a912d454b515a50967399387fc9d134e552c72565ea2e4ae5a9990d31c96c5d335695721abb52c54ad33f21a8bce536509174ac9923c892a495912a193b345e952598a96389f2ec4aa4692df))))))
(br 95
(br 132
(br 140
(br 96 (br 74 (k 5 11 0x11b9991b4cd1736d767321caf0a29cc875d9128d2065ddb439a164395f1d) (k 7 15 0xa74488ac0c99a3f174e9621034e8bab6a3a369650a469cc555254e8898e91a8704e915535323690a598184c9662ecd04cd06539cd3721d3a216992159b212bc29cb133eaa27521336c64868e224852763a71)) (br 88 (k 5 12 0x12659ab44cd3b59a3685a067f926c72142924ae45331cd433e89a4486156aec9c976af) (br 64 (k 6 13 0x7f29c4551d3e95a42aec579844fcbe368af59a74206a322d5a4697a4a8bd2cc42d468ac0d3a23a7d18459853ced414ce2e4ce069d23481a2e3487d3fc4b17cc2ad36c4da557689) (k 7 15 0x4e92a5e99a8919a19b492f46d4c86d2f4819663697a8ba253a2665186236a252a56d042b62a4aaca2ee2e334bd36d13310a8ab49581a2e6d85915a6d15a954c984335120ad228da40d2a6da24c222662690c21b6ca1b53a274fa1b47d2f52b2109d4189556a3a254ad206cd4493e71))))
(br 146 (k 6 11 0x9fd0cab0a38da7c4accc4cd4d2c4c18db1cbd1432dd2799acc5e966305732cd8f0b1765e96a274731a5822ed32db09f2b57a2174963860d0d2f4e4b30fe559554e5169dccccf8193927db713) (br 152 (k 6 10 0xc751ae62f583419262d6b9aed670b15f545769396f33166c1a7624ebb55666db0c1448a32bccd162c7a48489062255a58c2ca728a99abf1f33e2f13) (br 86 (k 5 10 0x499670b50c235028a98e679673318e4497b1b14d2cd1533cb18197a638a72c4cf47e2f13) (k 7 15 0x1332530345c4897640962598b328d1744890c9d3b235672dd831f06d2ce3e2d45eb34df1229984ea823baed111668886236a549127d461b6bb2451d5a99b1f44d248da1611259aecdf3052a42ec20df44d262737)))))
(br 96
(br 140 (k 7 14 0x556da6d2dacea353d2b2a2a74a99554e6064554d2548da2b6d22b45959038bc4c8aa433112933c4f9322ed3a5589550a1e0629dbf1d09b9662f92b03485768f94d5b48d53e2a53bfc5890a1b689a2edf2165d963032871b4a846a62955f64250abc13999ad22d8eecccad172668aad2a6b33032c844cac1335d99e94a7ca34490b0345c7136842d034c8da42d0a5096485a2e819c642cd) (k 8 15 0x36cb34ad11448d2245324f53194c9c98a5a8ac7434912ff334226aa12baed65792be7a9288e95f3db493207f2deba22ac24aa8428465ae95e4acf4668b750e0725949032668fa8e94c94449bf3d888694741130345e86e0af259aab2519a9e866c95554f42be7a1dae8274cf9396e85cf467d54b2a19c9170b14a64ec712b449431511f8bb3663130b36f8244cd44a524ccc44fa862a36c46cad178d8ff3342652b311fe98c964307))
(br 136
(br 88 (k 4 6 0x3fc5d95f03206df31d15) (br 68 (k 4 7 0x2d467a46268cc0c89a62df262bb) (k 7 15 0x435312068da2a90a8493a6261226868df8396494de44a55186da43360e868df89931435132cd2433d422629186ce467a6233d66839a431d3a46cdf40d9b191be66a26838cd8c9c43488696469488cf436722763281)))
(br 140 (br 88 (k 6 11 0x28abb37c1168db1e267f9362855e37c3d2b444a15771508a9f50d4c576638af49cbd6fc84639be1fe57c54df22a9f96667c0c939ff213e88aaec9b31c2cd8f133fc8aabe8a9d) (br 68 (k 5 8 0x6fc5437e3a9d1514c62abb059236a0c34c2388bd9889328d42cd) (br 64 (k 6 11 0x594342c861568bb37ca331c493ec5415e6d31cfa7f97b2123a5785d946ff2bd131b62a1f451876238d6208e2af59a0e9d09d578a38a99e20e9d4843aa15be0df598a326e2a9d24d8ea1) (br 56 (k 6 8 0x1be56c546d1326fa74850af4e92b2b49f50a4242b1c63a428b97a8188a8492c8cf2b47449ab542cd) (br 52 (k 5 8 0x9521a2090a4ed44274b21b4854a8fb2107d90cc433d3a6f98e29c93126cf1267b41d9aa1) (k 8 15 0x45428a1a56b3486ce42892a4ea2a56d44a0d8431cbb105362ed1b42c819bc8aaa218d64936685dc54cd40dfe22a4e99abb19a755783e8835965442d1f9fb361a1b4754ac8490818e14bd06fdf4fa46c845e904ad8a9131bd6b4355924cad66cc48a99e24c0fa99cacad8a9669d63859a0e9d0ea4ec54a75793922a752b521215be454cf2742ccac89a0667474a4a1a2c932ad14e3390a9f66a8466a7213729e4242d1f4a61a98b34b2126cd44cff2370d56836c852a2565693ecd028dc44f915218ab1d4261)))))) (k 7 13 0x454df2bcc789a9f8f2274722a6fadc49a2641d765782ac7324d292cd1793c4c89a530d63849d8e399664d8b38bc4dbf31262948df335424c52947cb333c81a36b1868989670b33cb113266c7e4a04faad9a6d8cd6fa860f21)))))
(br 131
(br 86 (k 8 15 0x91544899231543c48b7c6122e4fa1acd1765990d2668aa1f314ed221beb534cb3898b708e419165e9666f21e8ae355e2ec57977151765ec6d361a6859363f89b67a446114f8aa6687cc59a0b7958de86b356222a66aa543291b65485aaa52b2cc8693d4c55294cb48925ab1698bb0cd26caf54a2ed319a4895f2b19a48912db8a8cd2be1f1115151576509625e869942af21cbb998db4ec292a92c5a733668266a9436a2cd284b10b72ed529d8d8cd33cbb09b69976b327c54af45799b531525db6e2b19) (br 80 (k 6 10 0x11a5bcacdf09120c8e922cd46cdf45c2c33666898fe8da1e6faac9096a5596edb10b4ce425491311d53abd822be1e15f3326d1343dbeb3) (br 77 (k 7 11 0xa9162d3264bb089cb562cd1531b2621be69cc563151a685a367f8bd256699770d255532111d2f4bb548bd2dd12236cd454df27d6319145699b689c44908275a721233155487fb4c69a17211a689b7d62b3) (br 74 (k 6 11 0x913fd7644cff5baa444da655926b14442bcff1cd768991349843a331d08f95a331369b048c98234d2b1524093160abd1d908ff0bb1ad3b29d1360abc7d6f857aa44ccbb57b047d2c460c4e1eb3) (br 89 (k 6 11 0x48434cdf579ff0d224152af999132bd7127cbb8a8ff90c6457a27111a690a4a8c8df43d25466261c48aa25197f8544a998931859c490c655ec1133699be4f976a1a76958d337c95c3e26b1) (k 8 15 0x92cad1736c89434888891bf291765ea270f9890f46e1aa90b52bcbd0af69a365d9ff0d54c8466a3a7f88327d7a5797719066a3a7fc65765ea6413f1650da3873194a4b7669be46495a2e2a52286a1f3114743d9a8bd3c8ca7b45152af1528bc4da62bd260d3a39191cb3469a9f1124d1355ac445e260cd698cd559c50b1a65daa489a7c55af469d4c445a68ac5c69953219895142c8b87126642d39286993f3f10b27cbb669ff2145e32c1))))))
(br 134 (k 8 15 0x264c785a56cd19b1325a9cb4c66aa248c3c48a069ca4e49c932dd472465a29c93a26df53c8923a9da4e5da1e81d443353781a762d28e90e8933e274120633c8989a8434e4e87cc553290cf29d1f699762ed295451f4898e49d138d848aed3d19a57b3e0617653a3e9146d12244a4b34a7d456246c81d4543111a64e52736dbe1528ece6068d9590db1d4c429d1b54942afa8898a7250c2cdb1112852bac93f9dc6c95a3e38a6f2717658ad267c0d9b1910337d4210f40e5ea1a73132871d4ee8243e622564db3c5796b0b29c499765390b2eca737d5e33cbb4d9fea90755da66422830337c698995060640dbea90ea1d49554c846fa863219ea8c0d211031ccaf93856aeca77f92d29d3989b025453d47cff29cd237e62a9888409267f9a56d054b1e4e90a1f310f27d242116d354a6c34ca99c8695b65a98c4d62b3) (br 96 (br 87 (k 4 6 0x1152a695a2ea70a742d2a1c64a37d094563293) (br 127 (k 4 8 0x222a0a633329d192628cc551f) (br 52 (k 5 9 0x454e6aa8df98a228922a81a1e6fa849290f37e62710df43d122a637db681a24879964b09) (k 8 15 0x4ea84954649e94292a7240e331d2c2388df8cd14698a78a8a76f8db87cc437e7a9286f9ce6225f2b8888b45ca737e322d0a724d3e4563e1ecdb6f89336e1e3727a6f8b537d179895588837e7a26a85554c4659c86d926991b6df29e324125258a3e858892856a8b90f53849c3d1623ed31428cc544e91e5893e53b7c99a52b7a8e8a963033992c1cd42928730e6a1143259c91537d0f98863a069945ca737e32551a61169d29dbe18f192d42496a63a862a2663696a9d8188b45c992d4a74397c4eac2194711de4a2165e91a4bce725448952a68ba2662162539cd5542c81d1e3309)))) (br 132 (br 84 (k 6 9 0x1b48d274236aa41a1e951129687a46cc4164953aa726753a46c64205318aa162d4b7498414c6524e912ad) (k 7 15 0xa4cc519075408a238ac30b13685a325aa4c5195ea72829d0bd2b5a62a8bd3c8952f50a0f243ab4952dd462f53a12d98ce467494a4a2e8190ead43d6a8916e18719d45399164552f51d24852d688c5c8ca4a67c0da61cc9543c4fa1e56a8c8b215be37d25254bd4e92525493d3c698e28596e43ab44968e1b4412758d9c84ca9e4a9b45f1e48756c658eb1)) (k 8 15 0x8aa669cb4ca343c8aa72c713969a2a879466fa1496a7a4b5391eaa4aa9360825b68b415694150d2a1170337d494554249d0f9894342c9b2a44ea5a37cfa4dadc495a65198e31cfa4dd1c9358ca413a38b4d3199a4e102b08e295a62d38a9152f493819294550b639032d6a6d053945469a066fa2a2087532a046fcc55210b15274a32825b5318a9bea94489c9a703095ce5a72707d514859cb1c1a672df0a7a672b40da627c856f89c9b45563c54517323c93331ed215b45154419c845e7293b7c28e8b03149a2c54fa9d10337e9a4e47a266954eaa5620a34e9162755e429530309d1558e5495e53c544e53a5490a2f4c78ab7d431927296856b4d5213a42b4cc712a1a55a8baa6064e49caa5be27296a4e4da626faa5125a8c70aeb3e0653abcb50cf2a5319c93e5ab7d4311)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, true)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2.main
