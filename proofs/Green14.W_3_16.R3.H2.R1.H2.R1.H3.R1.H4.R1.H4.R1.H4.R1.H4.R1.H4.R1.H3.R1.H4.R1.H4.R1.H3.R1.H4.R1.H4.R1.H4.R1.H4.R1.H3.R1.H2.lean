import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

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
    ClosedState 116 238 (0x800084000000000000000000000000000, 0x5fc770000000000000000000000000000) := by
  exact (br 132
(br 84
(br 93
(br 129
(br 158 (k 6 14 0xa1a1c2724e3628556215455c8d7285031d0818ed648dd345098290a9aaca3433caf8d9566d8a140af49d8bd2c86aa5) (br 138 (k 5 7 0x21b5923686b246797b411b6d509d9f4a15593b8d9ab1d) (k 7 15 0x12f46c909b65188ecbc6aa3a5ec84db13ea3bc92a1e46ab6ca528c46a5555308d52d45296a6a86d5515e51a0c6d91651db539449214bcdb2553b4718224591284c121a6ae349a19e9fa8cdb2fcc24fd1b4e53722d3b285124ed6c9c94528c5fced3991a6e19ea38d84193ab6d05379091d97d446a921a6a72a0a76a2a5e4ed439696d50e2e5163333)))
(br 153
(k 7 13 0x53452d04d511aca94d324a5518c95054d287295f92d464a08fa50c565e9ecfc6a992a08b6d1515949559da7a506936706a8bb3f978a13c88d93b9f9f49151af44f4d7cf9594a5554f5022f4d55685cd044f682c0a0561246da5153d8c864a868717286bd820cd7a3852b9dec27d3f5bb262fd0c3568294d46aa234c911a5e9934db695948d414a441a86cba33471aa6497a2919e3f9686497b415367b21)
(br 145
(br 148 (br 134 (k 4 4 0x19295102b52825a8b935e42d5) (br 94 (k 2 3 0x1452d4d5) (br 139 (k 4 8 0x56c58e829cd9ca2d3d372729bded43) (k 6 15 0x58d5b50cc7aaabdaa2aca9a96ac255561a39735bd1ba18819bc84486f6a8a8a9699246dc4aa943908a34865b6719235daa51d2d5054d516435d)))) (br 168 (k 6 13 0x139515555c5852e2a2ada18cd7284cf4bccb8e8a3d0cd7a6c84536869ca82aad9c5364216f53e86a3a5f2133d374edab5d23a1754da09474dd3b33dab0d13b6a94abeae349) (br 143 (k 5 10 0x71284c12e4d543428345d0972505aa6117a6aa1b8d0c16aa1a890c1a2a1e9d) (k 7 15 0xa7c3428536d1c8465c5c2e4d56d84db46cf5c496af64246cd5a485ec854d5861a434d52e44a5146db5495554c221aa5234812f45aa1ed54485057a67a76d50af3717a9dc371a29a67c85454ed1cb08e2c8b0260942354a09aa4ae84c24dc5ec34d5c686ad24c696b171aa40aaadb122a0c34a144850d146ac3d3b5b))))
(br 101 (k 6 11 0xc7cdca097b3f23f5f26f4d09b35e7eb1ab72945c4363a566e2af91d6797aa693f5ee5e64e2f4b06e099224fd175aa1e43d0615ccf19e9ea3ea527d473b) (br 157 (k 8 15 0x27e86dcd5b26c6da44ad9365b0535a922a2936244374a45f99eb525f0f10edb526e6730bf9f87d29c9e3395e557262a30d2acb95849f95f1b489631b848b6d494353f0a52dce64ff4f632e69ec6ca4a1ac3a7e4bec793a288ce0d2f07143b6d3d87a0c8a94a4f88d2368fa94439224d94abd0878aaaa4ab048da52c99f8a3e35794a515142c0ac37b65ca3a2b192dc4fc9f5fd461a1392b63aa6a82bf3045662abda4846d066710e472dca70a78f93d4f4bd0f08929a7db6a312f27cbfbd897dec9f86ace2f71fae91fa48b94f5638b91f57caf8d9176fa1f43) (br 161 (k 7 12 0x1be4a54731c8549063a0a730d29286d9c51652afcfd1708311c232fec627e9e2844096e832ac5590646a8c670fe50a4dae2829ca535145d0e2e252abea6ae45cb1b411025149530ca464d728dd1c63c9f4be521fc9f57d1ba3e54c38a0a0547576c6a59458dcf4bedb) (k 8 15 0x21c4f19c9f23253e5297dcc87e0c21cd79fa8e51e1e35e5ea329e8b8d753e5f6321a879222ab3f57e421474a51f9fa6f212428796b3d10edb2429e9b7b3498909225ad1d5b1265e92131abea3a2f37b18aaa7f214e416ab69af21a8c7457d5d8faaab3ca56356d37b995b4757759d5f58c9eb032127e6797eafa9b370c94fcbdb9ab71f0872ced726e7eb1ab7291b62aa8fa528ea048d6b9374751c6cc192f25e73b99394b52f1cd1545ec62acbca2a9ed1416a42c750252ae5465453d27290a7abbd056b57c9eb46b1d344fcdb498d751d1c9ec5e374b)))))))
(br 103
(br 129 (k 7 13 0x8eae4adad440a1a20547334c92d4ad9d89d94345a5a8c90a7a4e5214f4ababecfb0f3b51c6c3259b898a68d8afad945435467b1238ea824c90210248a3c7d224a722aa15e99a454284819ea2b892375f5a94548533244d557a2c5c87d284b923ca3282bf48a722969d8ec932778b5ce3a62d3344d472053eab) (br 137 (k 6 10 0x8da4ca32ac7d28464a666a8d743c8db26521271b1ec51a66ab21e9ba3a472110f285215195e147672368f28536bd0af1cd3655852b7d9717) (br 145 (k 6 11 0x5aa1c3735cb3af73b28aa9d2c56ef631aa71b10f908e66697e514a55195e9b122878bd27648afc9b51a2c51a4c408bf949124e88e9ab215250da885197e45a9494ad4d5c4a32cb) (k 7 15 0x10f15e6698c7316a6497a8fa423254d5767aa9850d4c7b18c8ba08d194a8c51a4c45e7a66d7e2426ac752f45e96243414e5294dd2fa9b2c123532429328e36ab2a645ae60ec1f4de2b8cecb26c649226695a5a997530bf32cce48a2c458af6727d4654d573b12968a422371734464c843992f535214a5477b242a4d448f9af196595b13e9cb2d5733))))
(br 83
(br 129 (br 153 (k 3 4 0x2768324c8b) (br 158 (k 4 8 0x2049911ea1942bd2d4b92aa56686bf132cd) (br 168 (k 3 5 0x8ab24d12fcb9) (k 6 15 0x15e6090b550855ed14b525a97a6e09fa731b64ab28ea5b555850dc48c956632b6c545163a8da324662b5b)))) (br 109 (k 6 13 0x8311f4fc8f9d9262f4bf3350e48cbe50d5348c4894c833fc6c26d7a2f4815c96a6899625266c54652549b648c932d22a309328e3a344bf26ccd419228b095649aa6899a6596a971169f) (br 101 (k 7 15 0x13b4bc936aca354c87c8c649271b0a39d8ada993e37d1b91ca446e536f0fa4899a4dd6c244cd8fd44459534b926518b724e371517a2449f32481356aa5055328e3e2450f27ca33e8812f543330999a4738f873324cd27d433d) (k 6 12 0x2f73b0adbd8ee7b1228b17e16e8d324995dd9a1033b2d5722e52222ac920499398b5334c943c6c3e86497a351933d4544ea2aa8c348a9f6369b))))
(br 78
(k 8 15 0x6ddf592a693246a146517e5b97244d9243d96a51b69514b450cd2e536324aab4acaa14651334516e64a546baaad56591b44d561c164532a6d14214558d89f2de1f55085305929519227cab6087327d6ed56dca42aac92049919440d141ed929517ea50c2a9b559627645afc7b2be0614abf3349555ccc5f982324d52954b4ec529aad5aa73365a462528b28e51dae64c6c5bc3db71f14220694b04715453235cb72b502469294b4659fc371426d2368989f81ded336491340c5595e44d7e65d5c898dc6496e659b44c9034523333a0868a66c92acaf156c12ddab15)
(br 73
(br 143 (k 5 11 0x1534f4a9ab6b991627f53518c92d4cb87b6d431568bccc5b95658e8f1b14723) (k 7 15 0xa0a9b5150d192a2c69136d103a6a828bd1450d193089a44cb421e45dae2f8d3336593655a86242cb2ac7921c3990ea38d96750ca10c937ca38d8d76593655c844596b1789830946c12a6aaa362547321d4630b24b511b6aae5b7291965c982648b9324649565cb6cb511789a36cb94cf45195628c9f26cab6d8a32ada25a96e46c993122fb24d52968dc74a12dc8ea37514659715))
(br 138
(br 48
(br 63 (br 137 (k 4 8 0x2528ca7a96a5edb40cd1) (br 153 (k 2 2 0x1ab19) (br 101 (k 3 4 0xa9a3b1b2a74b) (br 129 (k 4 6 0x2acd7354d133464a5ebf) (br 85 (k 2 2 0xe283) (br 77 (k 2 3 0xbd54ccd) (k 5 15 0x21dae6899a5697a5f887458f6a31ae97146b71474bc7b519174b54caf))))))) (k 4 7 0x33a3a56a0494a3440ef65baf46596ed5))
(br 43 (k 6 13 0x5a96e56a042accb2dcada9a7a3baf49497a56a34d506b90e4dc6cab5186b9371b4185bb6caba98c923640afc96b5e062ae6646cd74cd9636d334bd03346267f) (br 38 (k 6 12 0x11abf3f97aa32dcaf44c518319fd3b5f87f57c0c2045121c8d5196a4888d1324396a5ea8c5aa6c5aa7c8da52bf2964fa26b73fb6c264bd22699ca4264b78dc74fecb) (br 33 (k 6 10 0xca5b95a5a99a8127a3baf48f96ea98eed52345196ea98a323f536d8a3558ab2bc8d95abf81a6611b94a7a96a5edb899412acbd3555926729475967f) (br 28 (k 6 13 0x204d51aa8d122bd2a611e5eb6c7b5195356ca32bd0628d3620d56504815f551334d1818bd346262ae6635529312a8d0451c75967f) (k 8 15 0x5f5035ad5936c36c8d51a26156bd2be07472826accc356371f08da0cbf90646dcd536d88f0876b96f1b518a320d5611b649a3394644f62ea0a8f2d0a15e96a6a9a2669932f19337818ab99886a64ab2f4d50eea9a669bca499cbca58db2de371d65891284811539491a8ca7a96a5edb15e5f99b03346267f0fe1ae7f51a2623aa09aaab818b52448f96e5aa8c44d035faa65593e2d4bd5196e7f6d839942899ae35e5244e5e8e9fd962f))))))
(br 143 (br 109 (k 7 15 0x51555a0a8f5350e7e7f0e6a1887a595323cb94a512a31555155da1a9ab5acea5abe1164394655b5c91326a6146459835f956d7a38919dc6c438be355122467f28c8b6b9962253f0f10f528a55d45ba54fe112b723daa61) (k 6 10 0x13246992d714a7321c8928e35c9135512ab095a9ac65192f28e9627b41998a52f51d4a497b5512cb13e2254723)) (k 5 9 0x32c36d82812542ad2a32a34bd142188659c4ad40ad4634594755d555b62f536266d726d96d5))))))))
(br 91
(br 109
(br 93 (br 96 (k 6 11 0x106a343c25f299f82fa5f294670eb7d0c2056f514d527687631212f8733fade2f4d58fa1f1b13b1ccd751ac6a1d2c47d2f4e93f23) (br 64 (k 7 12 0x9225ce21c65292ad48d1414f6c20eab5154e292a94294e292a742ca8ead686a5c445ab54bd087ac73b52eb208629ad49517a3f95641b5c4bd1f94abe9d8eac3296861463ba7b4110a3aca4a5c44bd2887325c552744ec7cfaa1) (br 60 (k 5 7 0x454610a294873b89c5214441a47594a1a3993aa1) (k 8 15 0x1754a66a521cd6a4ec842f4422f6b2156a52f6824e8752f652a1444529aaaca522d439a8e825e8a0a3e9ea94bd4a642276222545389ea52f44f54a4ed05114a54251092a7b215954a1eca729542156a1a08a14697a2d5696aa22590ab5291a3992a8899a4ea52928a52750f6a8510b424ca43e94aab27473509845d45d496421cc9da0a22243291cc2aaac9491a9d50a2a6908dadeb2c34954844fe831f4f54a254d54e8732759a27c8d13a7b11a4f14a88d054271)))) (k 8 14 0x2d422a61d4d635a923a5a2c5063eb1a2a1131f52d16731632fce63195352d169d073099294e64a51d3fa251529d6a039a64d56b8ea50ad53b1b123668528f6509367316a6a93d124588da476f4e54b222cd4ec3c3556a224a14e94b8aa5ca18faac87d0bc6b94a46ce65e9fc4fcfecd8f8d7172cd4e88eb34d72f4d18a85c932cd53a8c4849d24254d3b0f2dea3d8c4eac6a1cfc44a8c276362767e274bd879fe5222d3f43ca308350e7e919462f5418d8d712e1e7f25246a226a8d727e829d8f96325d452c67f17f1328c29d2e2ac1))
(br 134
(br 101 (k 3 5 0xa9a2ab54a4bb) (br 145 (k 6 11 0x32ea1aa2d90bd366964599abdc7d2911a27d462054112a4693b2147d922f4cd325b20eed92f4a350aec29b2f2bd765184f54c8b87b0c324bd28db243d672bd771b) (k 7 15 0x4ba6c2bef69f89e324c6bb0d94565e8f8a325cb0b224bd6150a82a8aee7e579593648f9a2cd4be1f3b10f9ddac4e50f2be77532ac5ed46a8d2c5d91f3649caed92528c9496ca6a82bd46499212fd86a1d1e9a2bca5ad49517657c84bfa082f8fe57adebcaca64aeca89a25095190b663b1b)))
(br 104
(k 7 13 0x13b1ccaf4f906d929c9304bca5158e93f2bd06879931b0b5ccd4b15e3f97f1b49c4c364932d8cd399164b90f3254614e3992e518d645ca5116092923b15142d957b0c2b66644d3914666a0cad22b1d8daac5593e4494a0ea52ce51d2b50f5a84756a8945489a4d2ecb)
(br 94
(br 101 (k 3 5 0xa7454284c999a46bb) (k 7 15 0x16ad925caf115609b23650f4d9725295ea31aaa184f4c6b3a7f438d8d52c627e0d94f4358e431b41858d6140a6e206361d9f45726d46bb1462bcb528e36ab1725792129a9dc6c51d4140d153714397ab24694690ca4908f2d55d8bb2bc51b0447d766bc855317651a84b955ccc2968db651f5194f24250d1490ca44bd033746c908f2d55dc8c6ca2a5a841992d95195713))
(br 144
(br 69
(k 6 14 0x176878ea4a5029287588a3ab528caf09d65956a5085176528eb3446d135a9114e827b0d3344d4ad923aa297157cab17729a08bb30ca5c4c9e48d4ec1)
(br 79
(k 5 9 0xa189d534d528629ca666bb26c49a524dc4c48d76cb)
(br 59 (k 6 12 0x23ad7252a6ad623a6aa06364ce96bb26c2661f5d9463faac5dad628e52a3a818daa6c312f13d6f43d4f5d90f5192f23d872321e99c4c4a90a2053a6499acb) (br 54 (k 5 10 0x89c3ca32bc50453c7586475471b5ac4ce274b12a9b0d7474d58daaccb) (br 49 (k 7 14 0xa5b04cd324a10c36c98228576850a3608d4429825595417685155425c983751825d93b452268dc94d513a4b8fe0ba8db0c8f986a585d8da46c95d9291769d5d5121131b1772344c99e6c5dded4b608c11e55e9514b48d76cb) (br 44 (k 6 15 0xcd274b50ab275765aa8446d37274d55db245da3e99ae2c1091c6cbb141aaa7a9294a8eb0d133a88ec6d13af99619b1b24699aeccb9488354d131f95332c3b44d5681) (br 39 (k 6 10 0x146198f630c7b40c6c8d9b31323a4a95e932274b102274d52059b99a960d6958d8af25e8795f7b68e46bb1235da666499acb) (br 159 (k 6 11 0x1031b0c38dded6b2ac94851d056d29ca3a82818dac6bb2834b1415da9a519418d895949573314b5d99acb) (br 169 (k 6 15 0x5a93615d3a87f413545bd0faaabaa2ca4aaa8a64a1e92d7d0257d4d22c6c519377b5ac99d2c8daaccb) (k 6 10 0x1cc7f28caf10f91aed4b2accb12b1307f5d929275122f7295058250851636659235da67291365d9862ef5ea09d50367))))))))))
(k 4 11 0x811cd37358a7334f54b50c66b2cb9))))))
(br 140
(br 93
(br 109 (br 83 (k 5 8 0x21495334a6a3aa0ae447d72d528c47d3d90946c904093ea52550a91) (br 85 (k 5 9 0x4ec4f8fea324c3fa9e335519fb26a0d0c35d4fa18e76f22aa3c0c9ea8e28e771b) (br 79 (k 5 9 0x276bda7e4ed3fb1a8c93126518a743276a7a7ea3c0c07c73bd8a7d6ec723) (br 92 (k 5 10 0x8509e878fe751454d324287831eea251682388a343d0247d3d90a9491) (k 6 15 0x46c6499a44c3460d145187348e428782169a9ca5a7154541112a8c861a594b2a42acc34f25ed0f485aa27b751543d40a8a10a832543990a8910644a8c2ab7a42a5a8d9c522a5))))) (br 94 (k 7 15 0x2471b122409bf0d354790852c242a4ad940881505230fa492ad223252359d82244c12af22a3089489828a8c92468fa66894552a24481325463cd6455a6e204a53267658d1f6595d434d54e6462ad17356672f26e648c14dd1b40937a0cf42ba75a1ace96a1a6ca3e99a7a5752d5353d5293da28d746ccb53503929ab21) (br 129 (k 7 12 0x1716455121a9121a2fccf48d644854a6695a6cd34489b25c94321b6335d7140d041f4cd30556a287d35d722fcd9254cd86c744cd4a5693a60a422fca0a468bc8572d5286334bf8692d4950d908b92146228cbf2289d2bcbf2425397f0d1ac7d27890a748d0e2a52c90d354b94f89136533286a34850245d1d59c999b27d23b431b28ac352ac9) (k 8 15 0x1610e68fd8d831923a9566aa833350c4fd8647ec6525454f6664cd96364814f49ca7d33a18a1d75394ccbab22acd1647170bf634a3a0a8a2c34d574b1d065e2caa2922a556452d342548d2e4e24e59148902c924687b549ca8b419d891a9447d3f5ed0f9db25963248150427a2e31a1f3b2f6b7a8b230cd87a469fa7e861734d324d517f418dc3450452d1ca3d348b99e60b55459197935cdf6582254a6c972609ab4121ac928f4d28aa694d51687238d95945c64c956d5048bcf66721))))
(br 96 (k 7 13 0x4c8ea4692145d926a97b33186a19569191632579355658d99635543ad94346ccb17b799ea9c07d53d94895e89f36ca2af68246d2d5959248e3a6ac7c32ca9af6b3c4d7a3543eace6ba7341819a223ea30cda3aadb61926ac0cb391253af4d1146a2b6e762f4db97c544f8a35e91a4ed1b64a3ad9) (br 108 (k 8 15 0x2f64b9ec5ea6c68a7e5361a8b9933b2ce3ba7ebdaae4595e6fd6c9dd4c345211214295ebd51856e6ea18f6a0a76a36fadf230b8af45ea4341325873328e5ca8264885454df0815062aa35e890af4c9868bd68c6c2768bafd92a0a3a3254e2451d3254a3249d56842a4a3ac749ea34a55c891344816b45e50d5192b8311d5194a56d9ca0a6692c8490cf57b0315e19148ac3655c57a2bc9d2b4b1a968245d9313) (br 102 (k 6 11 0x33d3311d818b92adb6868b9474835119e99dc46793a710c32fd4a9291f33d925cc845391f235254ea668eb44388c297912b09a315) (br 111 (k 6 13 0x48d03065c8d3b5190d43d0e2073b43d17b3a362770345e2690b3c90cf44ee364ed9628e471f17ebaace9ea3e4e56789864c0d674fd499d93bac851ab29ec0e8f15) (k 8 15 0x1fc8f2b25ea8a96ccc5ecf414b3951c811571d6895a2458d5e4754f57a2fcad64b3c26ebf2b59219e3fb45612457a324ab2b4bda0c5424cab6897a344bda2a5a4490326c90a06bac6cada361591ac35389d242bca9e7a5051d1728e9926897b6511d2f6cb852064597a68c945e9a3452b630e7655a365e93e45a942660655936d567859676d127d0d21a24556bd226d526689ac2a88e3590d74dd924497a4592a4f95986d052f8aabd1f))))))
(br 77
(br 161
(br 108 (k 7 13 0x750c91da05530754098c6d11b4a6ce46d0f3191ba9af444a9e5a8da5ecfc1be3b1033f54c37d0f4098d8654c639188ea063646c51b0c2250a51aed7a4752936c3428aa8cf63a9fa1a88a265154b9b94d2f4a8a8ea9d05379085f9771d4451397c0c5153f4353b4de0694a469f) (br 93 (br 94 (k 5 11 0xc28925221a8d96b474a5126ac84810ba51902a10ea449aabc881356ca5694691) (k 7 15 0x242db98d8f0c69ddec48ecedbb1ebd8ed4923697a233f0fe6fc5c17d269d849abca3a7a5f192bf31c0c90912486badb8c35753bbd832a252118c90e64a8b2290db541b38d5a4a7e29493324539e4814ee065a4b55153d595298b851daa4e9be519ae751476aa04c348a5427b1d4453781a2e90a5243e469f)) (k 6 15 0x6696adb1b495204a983a90a52ae4b52f6060d7039e95628f03a89b62366327cdb9189536d86a719a2bd2a9f8df48caf8693e5e8970fe47a8db729)))
(br 168
(br 109 (k 4 6 0x25e5228c918a8b953ad45a9568a94ecd) (br 129 (k 7 14 0xd709f5f99a4e85fa8d925094a235112957256b64a0a465b4916ad9126e8da778b28e8da4767359395b451a8a6cd0451a46aa51d4d4ee1a2bdae5049150aec476769c8c9354cd9b8bb9792f92c546697964932146bf2b4af2ecc3336aa2ecc33361aa7) (k 7 15 0x1425396a137bda96bb16acb91956a99864fccb48d532469ed9c971425a94a6aa2c2eca72e4ab35502631aa6d16a5c9567727a2756daa8d6325ae958d89ba8f295154d4953d89c8451a1e8a94d3549d88364e7eb6a731d242a597f418d9371394ee3a2fe831b61852b34b52ce204c633cee245164faec87976c3918bb142519be4ea45970d)))
(br 182
(br 109 (k 4 9 0x90828e528938932488918aad45c96a53a42cd) (k 8 15 0x11719b212f49e92f6c857b24cd2d62b03147418e64994645d0d4546aa7a5ca1b1d141868d72f0bd9ba731b2829ea372181a96bb22a5d9b29093d4e4b7a7b214a636c319ea99118aa7a224918db2c6688927d0d0c64fd1c5e48928d2290af45e95a4e912812e2408912057aa4a2f652aabc93a2049f2f6cac921aa3ae5761165ea42bb28ccd6785d95e8dd04a3a82a2a0511192669725aa9a96a8b2116abd94c8c408d94f64233d3d8b8c981a2b13))
(br 196
(br 175 (k 6 14 0xcf21a9fa9aa9a824aa5259d794a6424a62f1b1635e91b2d4ab32e1b3b12990a2f1307f9f92e87946db12156d3d5d93744513222a6c94a0a4b211772f6c85ea4449579408d74aa1a5eb2438a662b03) (k 7 15 0xc9294b91025ca7aa74a49e890a234781ad6b199694ab62049522c9f45d2191a96bb1234ed765791648cbb4f8df32cbb8697acf11dc0b4238a222ecdf2d522334b54cc544845c976811b60635d214a91329d16173034f961245215e8c32bcdf276518ce5e9bebb25e9da6f030cf43e7690a6f1b8688a97b1b52e7ed9))
(br 203
(br 175 (br 109 (k 3 5 0xa343c8a946a392703) (k 6 15 0x61b1eb3aa68bc6cd1acea993f3b16790a2f130c92f4b58a926223370933f93f4713f3b4bd76282a9c850d52d13455114f51d4942ed7f3b4bdb303)) (k 7 15 0x2ed5743caf0a3cf5532a6a2ca53790861aa66ad1d1d8695b4de2f1b52c2ec9dd9d4940aa6318a733cbb45947137a3b072121f294a8b7a1ea5b643fa1ebb5e93e2b6bb46d298bc8cb394290a2f13030e225ea8eb528c6497edf8a8bf17aaf28e9f5d864a22bf35c5fb0cdf6c8519be811928ea44a3a7b2153c0c8194e949292f61e23d46db))
(br 210
(br 189 (br 109 (k 3 3 0x29d151462f61f29) (br 129 (k 6 12 0x2469b84897a409fcaf27e8e9eaec979119b8df9db646f8bd2ed1a584a1128c94472239c544f92a28c9d37d0226f474f642a7) (br 137 (k 4 7 0x2d4a127a67c842e4ad2bcbd6791717) (k 7 15 0x4fa2f631cd93176879bec317a3b9164a52aa32ac5d8ae5399ecb0818692a2857a23b3d4a494cfd3790c6d4b17657922c889baab71644a2a529dd84b0a461ab39374e529a99716046cd86924fa2221aa4b43472c32f2a73726ea2ca6422ed1b4a62f23)))) (k 6 13 0x9ba7ea692a4fd4d90aa694a2f1b1b25a956658d92ed7a4fcec90a2f13090d1d3d5d89128a81605612845d993118a91d4ed2f6cc0c9f8b54b9464a4bd87a06db))
(br 217
(br 189 (br 109 (k 3 4 0x454a329c51a1f29) (k 7 15 0x45d7687d8d930bd5da8d532ac9ca3a47553354a2ca6421b2a32bd7a8bc6d4b14519e5da1f3b322b8d1d294de1a35424576bd256924f94914996a8b4728f372aaa2ac29bca6428bc8c2533d908cf8bc4c0fe4fd1d7622297afcb52f4bb8a92f25e89a373d0bb5f91e6fcec88cddb303)) (k 6 13 0x9f8a3cfd4190a52a9a2f1b1773b12990a2f1303fa8cb58a861c568e4988da76bf24a97b0cd76c89fa8f8312cc364d9b29f8b22aa3ced1b5dc0c9fa9687946454a324e06db))
(br 224
(k 8 15 0x4a642b8abab3aa69f8d954e1a2a6b1ca62f1b1535e90f46cab32e1b3b0cf27e428bc4ca5a1e51b6c8da2e9b8bd9d86a93aa2aecad2ac5daf4bead62a24251aecdfa38bf2f4932ee7a48488c952f6cc0c648df2bcb52e45a97a6aa265237c90ca4814f54e3348522c9119a6aa746199689b7c48942b58a86fa971722c9f434a32bcbd678af43ca3c353f27c9ec5c4dcbd2ab0da3a2e51d374e53b516532310f8693e8bd6c51b2c9787f2bc9fa3ade28b234751751eb62867b0310d48490d1e474b5d89f0458eea386aa6a48912ed7a4fc8c8785197687c3676c3121204915e94a64ae24f6222e63b031215e93d2f5218eae294c6c489375164281c4db37b)
(br 189
(br 109 (k 3 4 0xb529d151462f61f29) (br 129 (k 7 13 0xa514591a3aa7a2e19c4a8964097a7f2bc9fa38bd9eaec29b212468e9ea9c539566a8d55f8bf1fc9f5d97a5f56b1508dd1d139ea4629cbb4f54745513475239d892d3439c466e2ecbf1764895ac3a9e5ed9) (br 137 (k 4 7 0x33d3d364b5284516529ec842bd9f17) (br 145 (k 7 15 0x28cbb2bca10a1a6a8a96a769b93767838dc4812868e5353794c3451a3753057a1ebd5d93a2eccd678b0922bd6c9474452b4927c38a2226ebb46ede56496d2555514aea8aa4ac6a9cde8e0bbaaaf25a9ab4754d611773751653210a2ca55b5da3717) (k 6 15 0x5199f0d43d1737c6c99e8a8a6a8b474dd3d33c9ea7ea2ca6422de8ab6451abd7a37cb52be2f1b1172f636ab17a27d17b196327ce6c990f33cdf45d8633c7737d46bb2528a99e146bb29ccf9db2d4b)))))
(br 109 (k 5 9 0xa9ad6b1a773f52c619265ec3c3f91ea30b58a92651a8f03) (br 129 (br 108 (k 4 7 0x29b372232528ec5a369ba4b2117e569772f) (k 6 15 0x2e4619566a97e5e97d5ac549327668636102bf2854f1fc9fad94f4dd2fc189d4dd1bbc8d546d45b2ade0ce5f2428dac67f27e8e9e972bb)) (k 6 14 0xbca520cfc1a8d6354d7a09fd5567a3a53214a93f4dd3928d8358d4d50553868b1ca62f1b27eb3aa643ca399f1b2accb8693f3b088aa6a0b652990a2f13))))))))))))
(br 161
(br 56
(br 93 (br 109 (k 7 13 0x111355290c128546b48b62e56a48e14949564e9695edaa951692d5aa8da522357246d292cdc413e88da4b63f86ba5c4fa84b94b56a1fc97b5c8fa0d468113b52cc321e3ec789717c7f97897a793f0d142544aa9733d8e93d10d2754a40d4682546b247c9d5562227442a84c10a127d6a2493a60d56525449d4a481305ab21) (br 129 (br 79 (k 4 6 0x11d4cc545aa6c97f2127b2d) (k 6 15 0xd50c98da8a2b5aa285564ea55712b66c83b0d0ca6a89dcdd0d2ad2a3121a2ad2a3b2ca32a8a6a90d354ab4a914ac90e5293c6a8c94a9649ea7696a6e99945312a3a833d9093d8ba368699281)) (br 79 (k 5 11 0x94ad6a0a9a96a7b2159c50b265facf17129909212f97e8bc8c1470f59e1b3b) (k 8 15 0x21d86950a14694a6a90e4a48710f7b40887207464f0a527502294d52da9e8c3a2a049e355452cd9c4f54d2351d4a92d5c559536ea5eeaaa29aa630fe4392e0fe3d92f334ed2310e6b8f68f92ec324d2a21c2bce6438fe4b8a6952785ab0c9324288a829ea04b210e4ba54c71729ab6a7aaa9290b49524463618c364c4aa84cd8ba724a54d294c98dcfc364acb34d5278ab4ec95bd94d514d94e5298b845d02c39f8b9334c9354c70d)))) (k 7 13 0xc336cb9334c1126558cd24e2e22f554e54735c649829381a3634587330d145e2691917434d16186197e51c6c7b2ad260d755a5c3090aa36dca486887d4d3f34499c5c936193e91862d0d32696a327e61b356f16a66c6db71f0434b668d6c8b9ed8658d0f37d5345e7645e6648495324325870d3463645cd1898518d641a369dafcd71ee06d9))
(br 49
(br 93
(br 106
(br 92 (k 5 8 0x1033251148c4cd174ed4e4992e81046d447517d3b53926db) (k 6 15 0x39a9c8527c87a746d85593adb56569267114aa4448af4ad1034cd22691225e95a7912229c7b37c7d2253a5e90356a049da1e45d119991736e52c124699a2e9f8a725db686a061f4bf4f95ec9))
(br 162
(k 5 8 0x123142db15b593046915a50a048ba7e274696d93f291823c8c2409b636d23155221752320542bd)
(br 170
(k 7 15 0xaaa10ce6fa7450b348185f2fdb64fb0490a2e868c16d894869026c87b508d4349126c982450a3275b62853e2361a285028511a3a86dca582285023492244929445b2103b2c44390b4451a4755346da1b294e8509831d5359a504911ecdf0be609bea70e661922a325286a7c3fa7e4fa859295206ad)
(br 178
(br 50 (k 5 11 0x29d7a4a9721e99a429568113e8692a4ea4494a5ac1) (br 66 (k 5 9 0x245424e946db25a8ea370327c8ead246a830d102bd) (br 34 (k 4 7 0x11d0ab4ab6c9f2230343486956bd) (br 26 (k 5 9 0x13a4a94260b6d03434144c94a8fa8695640942bd) (k 7 15 0x334c92744f9b6c105e93d4e3f9ae4fa8c5099cdf039a8c5799cdf2485d69aa1324ba27529608ab22f2988a5436c932043f3a8db40d170fe229c8c90f49d134bd24864a54a612230a54cd2e8a1254ce255be050673049d6d84e956db4a91b8193e5d54d5061a1509d6da2e4fa1a5e9113052a25)))))
(br 186 (br 58 (k 5 9 0x486a296a7246cb99ec74818a1335b62857b4d0bd90a92b393e46e068bd045ca1ac9) (br 50 (k 4 5 0x324352353d2baa69b6b9) (k 7 15 0xa31d182950e460e24695c49ea5a8129b5910256973412064f9b65ca1ac90ab46d8d11a1cdbd1f4cc40a36d94a8ab9eaf46490a5595a6097225050c850d27aa8a1a96a563ab8ab2a68c12aca15e8d440a82648a13644d4f57a55))) (br 58 (br 74 (k 6 15 0x56b12bd234c91569bc446dca45091223692b6d342754244cf42f47a56a5a66c745593a4f51d8d8cd9494b9bf5446c342e95bc52225865aa6a3a9e852247223054244a1bb511a6493d4b653a5) (k 3 6 0x17c6b20cad2f49f)) (br 50 (k 5 8 0x2e45ea5a868512469a15b958e8813067a3051a95) (k 7 15 0x19351224d9242326a2c8a82a49029d2428b9b72917a64a538d11232489304814e9b294db44e8e68ba3e55a3694cf48d9569b92194c7455a529ba932d1924091a4a4892e86b0d18256a9a5e93d1572d2ea3a172c94a45d1a4814346da064fa1b1d2f50a6352d4a4ab10234922a88b92b6da1c97a8519240a742a334ad274b91289ea1ac915686af5112e48a23a9513a5cb6c9f40c40956bd434ab85))))))))
(br 109 (k 5 8 0x4bd1f4fd4614f655d57255b3425c37af697a9e9fa8e52c1) (br 145 (k 3 7 0x47d67a5a1e8da8c83) (k 8 15 0xd164a8ea735c2be8ec7aac57a0c55a4c15f5b15d472de449be6b516522753f13b212f6664ecab37e3e46d3b43c8da76af11168a7e90a1acd538af28c9f95f5b12c99a1e6f9ac3450da38af64c6c87ab2a39933b6cb0c5c97e57926a59564a547365a22ad3e2ae2e14751906d92ad7b13097a7a755bd8519455ade951699ed955b27b515154e2ad4b56ccdab6939994b4ed1b1ec29751304752d8d68da4db303))))
(br 42
(br 63 (k 7 12 0xa3226ab27a999261ac7b20db30314b46d472308199a4648d3f86896a668da2e818196743c41d8c5f35c875e90f48d034faec4bd6f5d897aeea225abb9e93a4e45c91250aeca0b04aab36521ae43aecb517c5ddb312cd721d765193b51296b78a59fb363edb) (k 7 15 0x3255d534d94345248bd85b5a694d5667a8e91d6561aa527a86a3a851d448d131ed7e28d82498cd5593f45d0d619b623f174350321a8db6d295dd540755ece5495356f5d8c9536a22934d4851d8f91d5245ed35b2998b7ac31d9edd43654a5691d35cad509a260972142acaed3d4cc51b657a2f4b936533a68932ee534505918511204bd5d982d5))
(br 35
(br 63 (k 6 11 0x8da8c57a8e89aac6cc0c2f51f51c8c59c4f91a1a46e2e3267e998c944517142bd8189fc0d334faec9ca36978a327e55b36524a42f9aeb1cfc9f2fd7652d3f46c8ddde3edb) (br 93 (k 6 14 0x304a5284d5278769f894c8d3f210c9529565093f1713f0d2368ec0c1acab27ca343d826492250af45f93ea7a7edb) (br 109 (k 0 0 0x0) (k 6 15 0x8db653d47c60a753311b4ed5b1adb29ea2e9995345e3e4eb0c5ea2f1310f619466b93e57a4c4e926ab0bf1edb303))))
(br 28
(br 63 (br 135 (k 3 4 0x24699aed13) (br 102 (k 5 7 0x81a1abb10d5bd772344c5d572649822e4a543576db226ab) (k 7 15 0x206bb36c898d12fe062fd5648d3f40c9f5d84a4962fac66b90ebb25c9d28c5d93a9ec0db7510d956d4b4f6064fe36918bd89841aedb605f6d9b26b92a4195abb34468b26a2750d928a5ca1a8baee068d92f5be46899291464faedb767))) (k 7 12 0x3449f2f5331a25ea2f1322e868a3275452b4c16888d8d6d92257ac314e8da26ab12f4f54e998bf35c7324c7b6cc0c4eccd8b8c93052a1aa81868812be06224489f4b9276bf29d3e1227511460a548521e48d1435b557abb0a8a8f2f57d3f242bf27d76334c19e8536a266a76bb46e3edb))
(br 21
(br 63 (br 109 (k 5 10 0x28c93126532fc4ea8e8fddc5dd4e5f91e4b17c0bb9fa8d4e478bf631765fb5d13) (br 137 (k 2 3 0x9728cab) (br 145 (k 3 6 0x21a40a2e4faed1b) (k 6 15 0x17a6bcfd6745c9f0af1764793e6fd8cd724e8e24297a72bba893a1025297ab99e93f51d2f45e664f5174fd370a15d9472f6cc0c26e5face9ca7b034fd175d9571b)))) (k 7 14 0xcd37caf4a46d99b1f0b9669be57a9c559261ed4e2b8ce4b8b92fca16d8a74f86b35cad29ca15e88115e5193ec1092a14aaec10629a54bd0d69f5d8e64981acbb4f876b3c8d534fd3340d462be264fc8145d0d1b45392e51b4453af586d9))
(br 14
(br 63 (k 7 13 0x11b123a58f68fa668986bd1d4148e36a3133b389e48c4f8ba7e2ca1a284b58f68113c6a966062ce50c0c8322f2328d7a48d034faec51cbb276068da26ab13d5a94617f214b42f9ae530be9f9ae8328c27e53258bf2f48d7625a97cf53a29c97334bb948259ae43aecb517c20cd721d765193b513363edb) (br 108 (k 6 10 0x52cad8bd45e76c34cc5794e439471b22f1317e6b8e7030a14fd494a8b281a1a5b49129d3e5157abb) (k 7 15 0xdb2049f09743c6da06a366903579bea72068d98666983330a761a466dc7c29d0d61a27290af1d8338ae4b94e818b8959f9298685390f2f0d643afcaf818a130479278d52c83394e4bcbcadcfcb68f64889e53c7c4394e3dafdb61ac3992243afca74f8c120479244a13257abb)))
(br 7
(br 70 (br 109 (k 5 7 0x156cd24cc10bd428cd2854a4a9aabb0a14ed76669464ee371f) (br 93 (k 6 10 0x4a43f2ad171ab3f27a8ba469da7e9f13f0d0bf29d3f03182334c10d6a12792140d0dcc86ac846ac5d0dc187f21d4e95091324ea3244ba0676878951d542bd) (br 85 (k 3 4 0x11b27c49c4d03) (br 73 (k 3 4 0x1ad4b46d29) (br 129 (k 3 5 0xbf35caf4cca7) (k 5 15 0x344bd519064794e5792ec31534351761ced6b2cf4b4cc868a72e4c92b4c1354df6897b1b22f13)))))) (k 7 13 0x24699a06a30bd40cd151c6c5b236930d72be469fa2e126818190f48d034f90f17c91946a15eaec4ce068da26ab20628d760d72990691aec9727497a8c4fd2f5d93b03a88ab29d1f2ed9a14666ca6cedb))
(br 70 (br 109 (k 6 13 0x14e5c956cd24cc105599ca725c1f97abe4bd5b9f91d45d2157d2316325cbcfe545674ed7e4f5394ed234faec354a899a50dbc1fcab418bf21ded7610ebb336964fd46276bb336371f) (br 93 (k 7 13 0x81142609aa4a43f4093c23b954aaea6ae8c8da526a90367192508af25ca1608a759c3f94ea13353b4089ea22812cc5caa9aa3362e1864f2426529d2b3f1422ad3f45d2940c34509822375f19b172ad3b408c92b4d54448da76812cc0c228fa1cd2a5092945d034eca621c531d93b5f94e9f0611a479215453564235d4748d82255921f4d740875214ad4886130cd71a4911d542bd) (k 7 15 0x96df21cd74ecaf1ed0f52c579a28697b1b4cc4fa2e6897b131298d90235ad62062e0df28e3a64a526d2061a29c752748d9468792ed917256b05a2172d929d7ac323e53a369da664f89389aac4852f4f54e45d2151d119988d926bf35db303))) (br 109 (k 7 14 0x1aab521c43a8c35e7e2ad454467a4f53f57e364f4bf8b91d5051157d179c96717d3d96a46146a3ac64b126918a64197e5ebb12d4be7a9d16a5593e5393a4b92f5197b1a451907631065f35c875d8a32b73f66ca45d9ae2eeee438875a850aecc12f8bbb66259ae43aec21d7668992a3276a20be52cfd9b1f) (k 7 15 0x2bcdf2fca995335f7b4fe36a3226ab27a498bf35c9329e661ac7b20db3030b3d2d1b51c8c9195648d33b39335ec9e35d67284cd8b91b9f859eee57c8d3f8695f21d170d6869ae508d92846a284d2812a2a0ada454e46a93c44502649aa598186b95f172ce17cd72b543031ae8307641a2eb6b572328d7a4fd0f2bd0348d3ebb)))))))))))
(br 168
(br 56
(br 109
(k 7 15 0x15686dbcd52fc919861fc6751c7c6193e558735192e9d2828ecf4a9ac68994715121245612aca092b0d5292330c5292aa35a90d1653a2de5f9aab51ae61a74a08f6a5408b39649e925b8a431f1464891a4eb5c8ea8292a523558519e770d5c87b50452a23850a21563d9cd6335cfe4bdbc94d64a092293508a5102b927ca164aec4e50d4449cc8d2f25f25485768ac0c4ed2f1ed6d5d96d8fa2acd)
(br 129
(br 108 (k 5 7 0x4451d3248ea8464a224faecad0a2a7b255963ab9) (br 93 (k 6 11 0x1226b890a453ad512aa511135d2ac28b2ad3346199a469ae810cd28e1a2c9024fae44863a4769a204d7a08592545caef8588a842c89dc6c653552a27d02c9) (br 138 (k 5 10 0x8da3aa12b4bf35cd51aa3a902d115acd1ae4f95a66937244653555ec9) (k 7 15 0x25e9f97e6b9aa689254f5726499b331322054256992142649b4591926314ad15788d2b4a5505111d49932436a42688b24fabd222fd1620511354a52acad222bf2e53a142af2acad2e4c96f93b4f59acf))))
(br 134 (k 7 11 0xcf3348330aa324c4754d9fa729b8a3c854ba08a3564cd9daec948a3d349ca771d50636c3172668a5254d50d6d1a7d761aabb2bccf5a8bb458b9498954857559ccd61c8c4556a66825522a5354814a576cb) (br 104 (k 6 9 0x22d4b19294c6cb8aa6accec5291a64ccc3255e66b0c4a636ab2522956a66b2c59c8d94967528af45592324d9456f313) (br 144 (br 79 (k 4 10 0x18b1ac9d47e66bb20cab17f13176cb) (br 69 (k 5 9 0x12a55ad49d2342ad5940a528e8bb46a8491196d5) (br 59 (k 5 8 0x35ccf33435576b544c12a41c6d235db0c5c8cf54d8689aaccb) (br 54 (k 3 7 0x5aab2a0a3a6ca04d5) (k 7 15 0x32c4a93a668b5274af6c8a3294ab5c8ed532aa51c6aa0636b59335ad96a98cba5cfc2aa9ea0666b1a96a98d52fccf9190689891aed86176a1245964f0b52bc27aed424957248964334cb2acaf508cd5c92263))))) (k 3 4 0x999339daed53))))))
(br 49
(br 70 (k 7 15 0x5099a81173712563a1aebb24699d6c5f9734b8886ca5571a691146d254551d6489d454cf37dab030c34595651c4de4ab6aaa9eccc35c8d76554d5a5929356372113b619ae6797e485724c85ccee526ac346f9b229c9f2acb966b4417248a749325c952aca311128ab249a85762436f5659adb) (br 109 (k 3 6 0xcd55942bb32cbf) (k 7 15 0x35492a7aaac854910e2fd16398f612c8b499062aa8ee2d564bd335d9334e441cbd47476f64dd414ceb7031475c8d5535295f5475d8a390703254d164c6c458a127c835d8bb52e1a2ee3629cbf1455ed474dede97aee0723088933035c97e68c4c6f92143576cb)))
(br 42
(k 8 15 0x246998d189d2c68ce455912509a2731aa49a5c5cb34c91924892e28cd55cc0c55b7c688b9818bf34626d905190639a471f16448d546b35c39946a16d891a677714a6a99a5c92db358c9ba5e8735e060ba3aa728fa2b41474d524665ca61abb12a5f9ae6794a569a22fd92226bf33c4ab0cb96f8d11ec8b0a16d9a2c32acb9668a112aa71a2bf324ad2e5b22453352c35e22a69712063aac9ab031024a99a5c99250b6c4dd234969a284d98e9aa94c35768d)
(br 35
(k 8 15 0x579165c84ea2d865589552d232469f5dc841b49f204d5679113566635c4eed44959e2a498ad2e5b22b4ab4fc9522c9f5dc0c294d55d95622aa1274a5618d52957e2765faecc340d730d0b92b5b26f8ab2e59ad10d52e461324a15d99adb14790a9256868a8d3316b53658771566fa0465a2c24d76649969515665b4636434951dc8b1675252a45aec4357656a7ccb918cd22cab2fccb3462608324cd1579be66b3d331924bd7f150b95fb649ba8e91a66bb8184e652c0a968a9538fad4cd051528c2294f22549f6489350aedb67f)
(br 28
(br 63 (br 109 (k 6 13 0x28d124a891c6d7e5c94eb53245c992acb34429ae144414446b35d122d4b23086b8b2b3ae5023c9234bd3948992bb) (br 129 (k 5 8 0x2fcdf19a6497e5ca8c8da0c5c8b966aac2561a6b8b213c5935c868d56d4093ebb) (br 134 (k 4 8 0x2d4df1671dcaf27e4665aecab) (br 104 (k 3 4 0xab16a66b2d13) (k 5 15 0x1462ed6b52e7e41926346bb20c9391aa68989132596558ab368bb2acee2ecab20d1332d3f21))))) (k 6 13 0x2ad02246a2aec8344d3f2128a444c9356aa113b54cd4d25d67358cd2bcb9479234cdaf0314e6f9b230cab2e59ad115e55840ae49d255770d09d14a8a8ea6aa449510a4893ab9276c95d8ab2e59adb))
(br 21
(br 70 (br 109 (k 4 8 0x14d726492a508c335aeccd) (k 7 15 0x19e94956a9855c45591569dc74c935606157039fa04142bb23ca78195a898bb559dc5299a568af2b5428b0d733542285929506b999154753b8185c95f032ee469f14a6a9b24a8b5a36c32acbb5093b4a5730d17e6f85297e51b0cb92b5b213ebf19cab2e59ad1)) (k 7 14 0x1732135d4927a8aa72a0941535159ba8e20c6b9792f99c0cb9a7e998bf33d6557c64d355351e0652d5b4f48755c6ca587722c8327d76282a2a6ebb86aa6a4a362fcbb9ae4faecaf81c8c8693e50a7e649a2cb17e5c852ae4af8192a68c4c14f1b55c9743ca35a9926686ba5f0324ca30ec531ad76db))
(br 14
(br 63 (br 109 (br 81 (k 2 2 0x45559) (k 6 15 0x2fc659575358d2344c204792e54a5593e4a8448f67314d6a64942bb25c2acbf39a269d1726497633b3559)) (k 7 14 0xbb999572154cd1434459566583b916bb32e1a4a9a31b0a354d022ecee142bb458bb2d52a435964fc8c6893f1311d294992455e6b9a26a9b222c5b1cc832ad7e5c8a31466b16c7b6491d4bc5790e6bdbc35e2264e145b4c94092abf17264b557703)) (br 106 (k 4 7 0xc24a9025c8b964aecaf) (br 172 (k 5 10 0x25903458f6bf3251308f284d78193b86a42c32b489aacdb) (br 183 (k 5 15 0x53586a9a5239c6c6b1ec8b206adaac4be06ada1abb52c57916435772320668c4c1ec675da2adb) (k 6 12 0x408db0322c569929527c55b44a5a530d0ab33d29409214592a40d3e868cd37cd9689b6bf1110bf55692b8acf1d5360630c912fe4253529869b651)))))
(br 7
(br 63 (br 109 (br 93 (br 51 (k 3 4 0x1734132515) (k 5 15 0x8340c8d2893e4992e1cd5643a14418fc399248190649a525317414d2f58d23398f2308baa3)) (k 5 13 0x2fc4b17cb935e52488a348e3e54d6344ca335e2a53ad4c916a5c992cd)) (k 7 13 0x4f1dc9f5241dc9f54e4268a1acb17624cdf2ac28d339faed02368ab32da31b1968d90d0eed19ae505a386a5486d2486a7d772317e65855ca4a568c4c1a2a38d8e628cd62d85f92c5b498b9335561aca32ac569428aa8253ada811aa4f1026496486a5453a7d7703)) (k 7 14 0xa59562677b5ad4b46d3f5d8bb30cab3b8bb2ac8344d3f210962da96358e615a6b12c5b46d46535262e556554b936aa6892a135d770313b619566a97e5c91d294d5255295dc34252bf5189db64cd61956d108512453174a319d762e59adb))
(br 63 (br 109 (br 102 (k 4 5 0x5ddbcabade6727244e5e91e1559) (br 129 (k 3 6 0xa3a429196397aec9d) (k 7 15 0x21a9347d3d45491a9c4e5254f696142939f8b997cd7a3a5ead91b35d0652d2f56ec635c7320e46bb0a149a7a5d94e970cb2fd3229cf66a8ce9d0752148923495294a15d84ca848924c67659a264ab2a3))) (br 129 (k 6 12 0x832b420d5e55b34d7364d534440922689b2bf15e5190629d566aae42b4bf2e54641b244fe4a90925505595366e4e53fa38b3d054951c2bededfcdd39918bf4fe661ac872be5ebb) (k 7 15 0x35ec25c5595352f92aaa5054d9ec854909d33455a84c954e4268a1acb1415d956458da2ecab32cee1b2a32ce45aeccb8688ea52bb2d4c932d2a1924091b292accb68c6c4dda35d906296bb46ece3684a8d66baecee2ed16177410775dcdd4586aa6a48bb4f91d174d5324bf43597231725f99614329295a313))) (br 175 (k 6 13 0x344954348e8a362cbf2ac20d42bb97a8f0354c4f6065dd2c0924bc75374be0606b8ec0d773b24a909164a93e948d968c4c4bd6340d1b51d3b5d99adb) (br 189 (k 7 14 0xbf324ad1169993b8684ab35a2c3236a5a66ab09eccd4b908949aa8ea9b3b56d4b86aeca29a31323aa6890a5ecf4ccd94549795e4faecce2b4af2acbbb78c9264ab4bd4d103115f93d5b48f35d67436b213ebb37dab03097c8d632464309e8785e8313f0330d7610e3393ebb2ad46db) (k 8 15 0x4ac6d4b2ec50a2c9f171aa91147542479ae324d50e6a115e8f35c924bece35c8f4b9255b54555667030b92b5b230d1340cab2e59a2adbed126e46d1d9d93b2ecb991a530d13b5bd3d4bd0f5d99adb0d527655a0445164499766ca542c88244973711aa88915335638ed26064744ba675517645a976712e6b1569495999acea147e422ac87172b3b7c5c95ad91565cb35a22731d5655348c4757eac92f3b3552986890a3e8da463546728c979da5ebb0da90b35b7b31b26f899d2cbb46c9bab29ecee0613d4bd4b8e9ab034469223e8eced374e5298688e9ab1b26697aec5dd2e4225ebb335456d85de2cab1154752f81a474b13d8ea531b09f1ec8b5f95e5c956435035dceca9ace68c4c4ed2f5d92166b6f67cf))))))))))))
(br 70
(br 189
(br 182 (br 109 (k 5 8 0x46e3e474c32fc9f8ab0487a228ba3e90a9651646bb) (k 7 15 0xd14352122e4a52f908b0a2317524bd27b219985148399c5d0d4feb60738ba43335cd3fa5aec5ea42ab19e5165222317524d127b2199933a9b0ca38df304cd618cd51c6c8e93391a362ab339091b48d21a2955515159c947365159b8753358b59cd79ec0c4f545344bd518d981a2b13)) (br 137 (k 4 6 0x21ec327c8b19eada8cdb) (br 109 (k 5 10 0xbb43d3b51c97a76a3c545da1aa745c53a5f2146c879771f) (k 7 15 0x6487d21d46b1af48aacac1ade27b2f27b3722a8eced835bd655d9374e6b64868e043c5d7737176b791f2f6c91d435474859f0304eaac43aee5e9ba8e43d3f21ed124b0343676a9ab6c30cd30586364cd5194733e071b))))
(br 196
(k 8 15 0x3345ea8c9ba5e90c0c8ea42305218da96bb2424851754d4d243298db0c869a2908cf81c8c3359e555b28ac4c5d8aaa8b394852f8f9458a911585219eb6c5eac6b986097a86a8c8baee364fd5345d291a286ced8646d4d45c92a3a90cf4485774726e8da42d91653653d51d0d9d93d4365e8da42cf23a44559476aa478adb39ae86c56064ed1551d1724aa9a9a8bc6c8ba5f21176b793b54d21536371f6d866b3c90a52aab6497a526dc56275f)
(br 203
(k 8 15 0x15359d4645d771b147949179b90d59d539db0c30cc9274cd3062a4988aa7b3b51cd75d89e99a8aa3b3b1772f678a4a3a9bab33b1772f6cc0c4ed3768a5e22a6ca7b3b4453751d1b8192990a2f1328e8aaa689a3e8da2e29cbb43d1f9d90343e5edb182668bd5193909ca9b112f62e90a8f335d93d4e5371a29097b33618df2428bb348ba1a90aee4652491a3739515211159ca42aac74b39af3d81894d154d48490cf51589887cbd1b4752148db76d)
(br 210
(br 175 (br 109 (k 5 11 0x12529d0d4451314597a231521ea5a274745c92aa6a6a2f1b48428d83a5aa6b793b54d4d336371f) (br 137 (k 4 7 0x618b95f9aed919acf27515) (k 7 15 0x146b1af46690d2f54651cb1c5cbd5dc6c4e63a4c94a64acaa6aa68b947948a3afab5ab2bd9db0c8b91d23aa3236b1e34979fd695162ab7aca23aa35a5459ea8e4354d475472771b6792f4ed371479dc6db251e4303))) (k 7 13 0x4352145c90848c5d67524bd48666bb1158e921948bd3452199b0c86a4243494c8576434d1485872317a365a233cd990c4c8a915a2a7e9c9154365e4e545919398d93f455558e9113067a4f643031612053d445215d897c7c97a8b156092f46d234859adb))
(br 217
(k 7 15 0xb1af44fd53519771b05dced374be2ab793b4dd2f4867a4553d4bd2146d9e4853746e8f0325e9ba8e2433f40d5345ca3ca636c32769ba7a9095ba9a2294a5e8bc4c4953988a2e8da424bd0f52d134ed174867a46e3edb06ac462e5ea424e4bd4f48aaab114352f2731d48606485372aaa2a2b336189cc7458643293563646c8b24286aec99c0e46243452433d4562623f2f46d21243110c98aa3f1d48db76d)
(br 224
(k 8 14 0xa3c451d24286ca41c4d13a914608e2409a2634a3ca6aa9527294a149eaaa485558eb5ad0b2aa69334e6b3751614de3a2ab0359d5d525532aaaeaa6a4b0cdb8891744d0d94c543452194a9b450bd435768d9234be06899b6d50a359d7a19aa31638baee362f54d45c8ba7f291a286ced536191725e56677155bc889769093b3d0bb52e5e9db648aa5e9ca7aa693d8ea428db3c9cab288a7a9ba43478186fa2e4e91266ca466b3c2f68aaab6497a53158989794f3d17653d1c88a8e8ba37150a360d535ae968dc7db75f)
(br 175
(br 109 (k 6 14 0x13b92aed4d29d474351144c3365ea3a231545c9da8a51e72a9a9a8bc6c4467a97c8428d8354e964ed53536371f) (br 137 (k 5 9 0x1211be66a428b97b291be66b3c90a52aab6494a5f15) (br 129 (br 103 (br 163 (k 3 6 0x146ac99b1d4f521) (br 141 (k 2 2 0x4ed21) (k 5 15 0xacaa6c1a92a5ab6b7a8b2525f394f50d5349dc7521))) (br 108 (k 3 6 0x11d5653d4dd211772f) (k 6 15 0x11153d375351b45c9da2e8ea433d1215dd1c284895e97e56932888ad27daa6492e4e8c96f91d444c96692f236a326e9dd5d8315))) (k 6 11 0x51ac6bd306a999a304cd518a3c8449ac7175dc6c365158e8d164aca48563a6aa64e62e325479488154c4a55966982d143676c3))))
(k 8 14 0x304cd1a25e99aa329a94a8e22248b22b0c5cbd2ab2199aec4e95645d215dad622b1d5954d2432910249c5e3622317574d1436b65ad1ba9b0c68a1a90848a8b1725e94c3499c85762ecb2aeaa291cb59175d8ad872322e095535568dca53d51642365a3131498b915a2a7e4ce7259d8b4365e4e545919398d88acbc8ace5558e8aaccd45908474d78b2225959cd79ec0c4751746d454fd215d91b4fd21296a9cbe3e4be2a445614867adb))))))))
(br 137
(k 6 12 0x11125e9929443cdf506a643e5e9ba37291215756794d1c5e9254be066f92f4a59acf0db94a5f15121344bd20d9ed9)
(br 129 (br 103 (k 5 10 0x5053928321106b9d8c5da1a4856f52f16d990e2ac8339ac72f1479ca4b1b) (k 7 15 0xa0c6d1725a92a36a0cdc49622a2ab2a9a828b86aa1b3f968bf28ccd9b8bf33464a729ba82d990eb1aee5f151766bac747159668ab26eb1a84d72228e94ab95dcf46b8d7344cd3262aa3a74358e6418b92b4a15d92e5dc7321d464f9be495aed9)) (br 141 (k 6 14 0x4fcdb45cb3a2e27f292831f535176ddcc10f3f56d575553994929a68dba0a8ea31766caee39a0c65a82949768b9b7630b1b6d6794a2f53) (br 93 (k 4 8 0x25f7327f830a0a2e9ca5adbc1ac74b) (br 111 (k 0 0 0x0) (br 108 (k 0 0 0x0) (br 85 (k 2 2 0x13f1974b) (k 6 15 0xa29532b56b1f3355b33c51ac61615bccd94cfd2f29d1528297a1f1fa994712fa9828c936baf7293557d54d8bc1cfd6f0d7c1d2eb6db)))))))))))))))
(br 138
(br 137
(br 108
(br 129 (k 6 13 0x147474a2aa75912facd846292b4e63b21146b8947b2993191ae67b2e618c34d8b121489304c92f49525c589929b2a464ab63341) (br 104 (k 5 10 0x2454656c6420cfabc8d612d2120d46b72a454a844dd475196e4dd7f0b0a125ca343d6ec3) (k 7 15 0xb7141465393a93b54d3946d068e91b4894f37caa4395ea321e5b82aa5aa346d7e57a6c28caf8c93662b0c515375eab26494ba094f51d3915ea5cde3a2f68b26e52146ab9bf414a45e992a0a533385c842bcbf43ccf57e5297a3a2fccf37d36136b12d4c52bcb761a172b)))
(br 104
(br 80
(br 133 (k 4 6 0x22ccd25692a4299a82df) (br 91 (k 3 3 0x186c115eb5) (br 84 (k 2 2 0x354c9) (k 6 15 0x1625e8ea1f4cd948b8ab6b2ce4b2348f24e5122ac55b4af264894b048e902cd31cd432c9f33cc39adec94b52d8ad264899204fe30503318489fd2751))))
(br 62
(br 197 (k 5 10 0xa905bd155355e1e4de3a16e54ad45d26a89a3ca49a95257a074109dd155787a8f19) (br 188 (k 5 11 0x2491275156bd9c91da0cd49ca1e356066f99b1910f5a9324e50f6089966adc8ec2ca9) (br 215 (k 6 10 0x16d9aabe8596e304dfceca453d539a953392668da074128e9c90ba792d4bd39bfb0a37ccd2a46f99a3bb985897b03126df334c12decf19) (br 224 (k 5 11 0xa928aa9aaea3ac242d2d4bd334d547ceca4a2a8e9bc649aa3a1299ad857b5e93254a333916b41) (br 233 (k 6 15 0x133514a3a5aaba76b2a8b29504695cd6c5b59ab12bd953392422c2baa82b8a96b2cd4b76267242efe4e6b695e744ed39a2aaea093b2ad0b33a83a789cabcb7ada6f19) (k 7 12 0x1335159921ea3a3a51d5355ec32920741181695b1163b59ab12bd953390b19a9524ca3a1aa9cda5896865290db4282b12a6066d887ac5be6697a6096f19060aa5352dd0b37e52a08589225eb7cb53046099ab71624caa672272c12669da5b03216df17194b36339d))))))
(br 53
(br 188 (k 5 11 0xdf2d49a9326497a6aa441917b4521e649a4545039da5f1d1024ca3acd) (br 206 (k 5 10 0x1514d4c92dd0b15e4a59b192a22bc691e4b53266a15f03304df3363222cdf2d6163356f67) (br 215 (k 6 11 0x9da8e97c650b28ea9aa290db451e32bd92d5152fa8a165bc949aa165ba432b28296a5e51d51575532436d9aabe28ccf19aab36e328596f67) (k 8 15 0x14551ccd94a828e993511475bd3394a8264cd464add0b2066f93551c9166c645bc932d72d326a254466ca5412e243ce4c99a84e68f033049db7c94b363222cdf858af266cd5bd9ca89294acc99a8c95ba1637ccd2e2bdd6e3228294993510752f6721a4cd9499224cdf33752283394a6c3350af50606609be66c6499c2c57a6697adecfd315155d53266a9cad1d51e52649291e56932642a08df33632122c10e6df12285ad4b721c9a8fe2ae325babc94a5a8eb36cfc1))))
(br 179 (br 26 (k 6 11 0x19a43aacdf33cdb1b6548875599e771825a952858ca3348756b2c5796e1d4910ee66a7d5633cb72bcb5499b6334df658af33466b2cca10eab27cb732cdb24cbe2a4c91be66c652a47) (br 17 (k 6 14 0x216ab37ccf24cdb15e6d9be67a0c6515e8915ead0ad559be679b62f1b640d1b21d56679dc42c716690ecb196679b65bd5746d5628c9f2d5261cd1b5b851d568b24ca31944996e54a255e47) (br 8 (k 6 13 0x5793eab33cb736c57a4a2accf4196436c8e6505a99aab2dcdb16465238bc2d5566f95e6796e5f32c3365232642a0a5443a4aad) (br 35 (k 6 10 0x28d330fe37c6d0f0cf559b7030bd24546df13e083b7abe7f53c9f55b3445a36b70b7558ab1fd164994622c93328ab2752a1fcb72a512af) (k 6 15 0xa98c225aacdf33c9336c3f93e28d5e6d9be37d9e831826515e8915ead0af21d56859be6793e449b62f1b625ecd27c875599e77152608d24a5216690ecb))))) (k 5 10 0x87ae264a7294cd48ea6a64d44a29223499b190c1336366492eaeaa46f99b0b)))))
(br 140
(br 129
(br 154 (br 100 (k 3 4 0xd779314d7) (br 84 (k 4 8 0x276adcccad9369d99e519574f145a39af41) (br 72 (k 5 12 0xc327cab36c5eabc47b3cbf3358b35cc517a9d956c1) (br 68 (k 3 4 0xa328e9ca1ec1) (br 64 (k 3 5 0x37ca393e56956c1) (k 6 15 0x6b8daaf22cad25c678ca5691a36b166ba8c2fcd79c9aa56a74cd28e9c89d3561ec113a569566a8ce9f4d52fcc13358b314d758984629a487b166baf27115f6758b3156279)))))) (k 7 12 0x56d450abb8a8b510a9b895b36e72b195758d4f59d926bd045f8cf4ed5e2c4932454664d94b18cf56e775f054b54ab51677590b4abccd3064aa78be9b664ce57158e83530dba09415754f3166e53d599d88d9b6add054f9c967314a2dac7b6ed9b2faa2cee6747))
(br 109 (k 4 8 0x488fec10b1494992b49f60c3c3361eaea82a9) (k 7 15 0xd50c347af258d0f574fa6baf6b3b0426d626489342ccb2ac22cad559ae6598687af48791e3eace62a544888a87af69f60cd4648b132552123334fb3418299a7c832b50f17b3913e5eb266adf2d617a43abe8b5eccb0acd1e6651eaeab0ab99c2d821569bd1c99cd4c96694f575415653342dbf21)))
(br 144
(br 100 (k 5 7 0xd5579530324acd19642e4a2bd86c11825f9465e95edf) (br 84 (k 7 13 0x2562aca33569e4d666a09336797f0323aa9a6a85ab22acb72be9e42ef215f294d6ba1aaa9d2caf40e821a4af11a3b9f5a95b666c111d33e9e53cfa28f2913ea3a7aa5cd666cd1292acbd0b15ee1dbd459873c88f204b1273412f465936d5b19292c6a2b5) (br 96 (k 7 13 0xbd2a687a97355044768a13e44c94c3a3a9e1470b2f66628a559ab85556825b66b59052d45ac907711b6a5a9f0f35e6a204bd356837914f505466194f4d5475066613eab4ad5e5ed2b51c65d3e1e2fcc32bdbf2916f2a6cb66cb3aa6acd2cdb9a8a5cd6f636d594d6da4a5414758b39) (k 8 15 0x17aa0ce4a08a3a96676a7351535c5699a96f419cac41a5335556d1553e8d36111ea15a85895e5fa2cbd6f8348b28b36c126c29ca859b2906a964694a49d2155e2568b5d551162af215bf5908f274459b65eac56a15eb125c9d2d51d818a9ce5331339ccd50b475be790a32f4bf6f93a1a4790f294a856a09250ca51d66a046f96a5b9964959a5e8af13394a82df24ab51399aa164e45d125b162652cd58a243497a8ea82448c59c8df274afac89aa82891bf5926aa0ce56291))))
(br 148 (br 109 (k 6 10 0x3042d90e3064a2def2aec3cc92baa0aa45155113e61b04998790f54ad43f8e25b85bafc8f1ae7f60941474ad0feb7a8e49ad5526499b1b) (br 94 (k 6 13 0x13511b55a1e5193e659ae4d586c10a30a19a98ac358b7c5589aaacc360932af07f564896085935c9b1a56a8eaa4c9) (br 84 (k 5 12 0x8d1de66c126ccd21e99ad415b586e6cdb0e96b04a3ac2cd998c1ae991584a15456b35) (k 7 15 0x21eb52b44cd123890f35ec24cd4f5173ac128432a99e658526735266955a8cb6f99a24a99a4c6fb2c5bb0cc7abeab1864f10f999be6360933196df3b8cd17e61956c1264a137d032b15e0ef3343d8232cc16f866ccc99abc669aa4798adf0ad94e665a9bec11828915ea19aa7c186c19a8930a1314af305be99cd53ec9)))) (br 100 (k 5 9 0x1b53a8da6f03256a92f492b6c99a965e95e5489b19ea9146d89aeb4a6735819b741) (k 7 15 0x54c322b0b7345296a354af2999794ceb26fcd42aea95e4998db6cac93354c0c62a825c4acaacb89569f9a96e08d4ee67356249aaa7595051d2655230d79505256d899cd52f958ac8dfb0afaa987f43cdfa293337e37350a936d1e9bdec559ae6dadd7b39103a09398e86d953399aa5751)))))))
(br 102
(br 153
(br 100 (k 6 10 0x1352a52110656ede408f69bc0d2b17754c6c27c9545e52554a19ba36bb22e1428fcd52a243358196e40e32c3) (br 136 (k 7 13 0x47e568b2549f1865dc5c3cad26cc0c4fcbf3995e6b93f45d961332b2450f619292ac9bc5d3f5d959264d981b14659562accb9092a2c4cb28d3e32cab28da2b729e4dd5351e565f553123612b37929ea9ca49fb653d909294852568c2c51d3d54d492a729252a5afb39b686887950983292a7490ab4a5965dce69f35) (br 154 (k 7 13 0x2b31727ca92c26586fd85629c8a92b5422e7815c5651aeb8a1e9cde49caa7b512bc9b7227c952a6ae9cdb45492ae4acf6160ca40e5592ac54ca582274cb2450b1ae62c0cb0a8aa9a52478e657a7d631908ba52cb4ac4eb0d0b588cb4acc5a3ec353d0b3a8c34ad0b40b446b9820cb4669f613053d52ee2a389491acb12960aee7321) (br 148 (k 7 15 0x1763598a6bb0457ac4d92845684fb04a9ac4a16595627e16a908158881b0942205822de92186c12852a2ad1b28e5bb2d532b0b713a4ac2cc515e89b090b5085199761548c52a4d9e297dd896d18abb28ccb65cc31876758db0adaa7aa6b9c2d8222cb7314d928465946a99cc8432cbb2e8962ecc3408df1709fa5acb5ba32466365185895ab7618b785856b0cab16e5558b4ad615dd634fd7f0b1fd02d1) (k 7 14 0x28c8f40d19206c14e4465394868e28fad2347258545379474ed2f23d6e292d95a575494d12b4c14085599e60d7133e1697a2f21216d925739ac90b16149517aca7b212b2b6a6e9eb05492062ad379092185a5f19ca9033052b10b4bccfacc84d11a295ce6fab127268a1765)))))
(br 133
(br 81 (k 7 14 0x15a81949524cb44344a927f0d36e524a66ab109bb44a753d2594b04a79be92b24a79be92d64a79be9293568c644a5198695227ea7a6f2968b649ba3a4a51d495a29a93f4ddb711064b7d4f3467e9293f4d4752ae8f21) (br 65 (k 6 13 0x5ad4fb189e33955117633988b36ccb29d2f3f15a55b7c64ac71b29ebb176a7a369ddcc156df2d67f2ee7e8da7783) (br 169 (br 49 (k 5 8 0x5891aa70ad435be9b15acf2fc4a5116fa968daac485296fa36cb) (k 7 15 0x4ec4ed4f6ad3e2792eb1aaa1166d9569f58d55324e73f09fc85474f53b4dd354592f4b04da7c9729d62649825a95a5f87365929345354454755b7c64c6c5898256826d3e25a8e56a2c7f5ba366797e4ac9594d564fd6346db643)) (br 177 (k 7 15 0x95a3b615bc566428cd1464a430d46c5855b9f93f95aaa8daa2a790d34677290cb9f8d1435176fa968d84c32cdb9f886a9cb545d764a49d34517435be4f63623119a2a1a4fd555454f4ee528d8cc4596e5f9172d576a589b25ccb2fdbe8d90c48519a29175555127f4f4ee524a4c986a3653) (k 4 8 0x26ea7a76bb5bc4366a9ba774b46c9da9edf)))))
(br 129
(br 140 (k 6 12 0x435375f44357753d3256a42b0d1d531475865a90d645467690a4a5c65aacb2435cea43c1a8ba38c3487a9f8b182c535d625857530430562a72b5795488dde50d35d9335) (br 104 (k 3 3 0x8ed442663aa9) (br 108 (k 5 9 0x4948da577124a8bd951d2568ed64496b3611928ec844091e5966f11) (br 136 (k 7 13 0x12d13a47922a98a72bcd359142284b25b4d3492beb6aa29a8c6388695091a791212debe98aa9966b22a7594d4f228495a4b9d59cd7a4ac46bd7935e921af491e51a62b042c67faf89b3891a51d2b58d1da89254b51d62a6450aa62866ec9) (br 100 (br 164 (k 5 15 0x1519da5696a8e54a2e9a9aec0ac71b2368ba4a90a8f532ab3713654a6b0d) (k 2 3 0x1254dd35)) (k 5 9 0x304b12366aa924a5b54f9aa254914f97a928b8a7d866b590a75492244889525831d))))))
(br 141 (k 8 15 0x36d1d45ca905bc34db276a945c369473535e92524a98e89a8e2db2926daa69aad6a9a8b240c65b94735a49529c8a94c8a945c5b673352a3611534958b444e4a923553b8afa436ca8ea2eb0b64b19b2608ad54c286929ade587548c1364b52a52a26a64b0c9cd8d538b89fadd352a4c96d8b12ac619965588351adca9a8a9dcd5a3290a368a7e549b6a98174cba3b46521866fac43aa54a91623ab466a276db26b0d1b6a935d9319) (br 109 (br 165 (k 6 15 0x1565a9ae7f21d0f23c9f15c8b47cbb11d6896123d37889936311687935324e75316a2c511475a24464aa3) (br 149 (k 5 7 0x2b9ccc3073b9986b1cfc2dda2929635a98347d6361c3c88a5230d1760992bb) (br 169 (k 6 14 0x1fc68d1c53ced372aa8f81f8be5aa2d8661cb5279552996f60d1f399295654558cfe0fb7947d5551a4b3f27e9da6f5715b4365297a3e5bd1f32b4761ad64a5654d511689214456a5664b0f) (br 177 (k 6 15 0x9f90f5951d6896ab5d1c51a7ea72ec4ed461bd3b87a7e10d97adea34fcbb6191130d6a0c134652aca228ea8b3f55c9491d5468a86cec5ec9f4fd465dcdef2c3a2f5b) (k 7 13 0x3449da6e345252d61e5dade2d48ea7639b45259f84eda292cfc9296abbbd887a3f3b445252d4d1c1a8c2aa8fa4aa30de8fa2e7e554c54bd1f5d894a8b0f25268d5c1f4c5948d1a2cfe76c327eaba1e8fa2e6baee4fd5761857d65546533f119619a25ac3e7773186346776b))))) (br 149 (k 8 15 0x1164bb065b9cc6fa0c58dbe25e975310ebba7657888cfc9f8c6af26b4b22290b7ee615e4b8b629ce75761c88d2ea6ab11152d0fa9ac66c9929b21a325118b84d47fb9ad4326e6a7494af937173992541aec629365b9821f51f2855f17e65b1488a6c47e7e57adc88cd5162dc9fa3e67a2c45b7cee18248c45211428fb2462b652a136afa6a62b7c67a3ebb2be2e545390a194c845bb25358690f16387adda2c3) (k 7 15 0x1213451113a9ba1b6326a34622a30ce29d1f60cbf2dce645d762c6bb4585714ebb4188bd8d362a50d044cd5624cb44a793e5aa4abb51cec1be16b352a696a365906ab2525b8df9a8d148511a5d4c11ac15c63219250a4b2909b64923395449f96e62b644592aa8c661a2c69badc8798c51cb7948b19ac65a24d49b3162ec3)))))))
(br 107
(br 108
(k 8 13 0x21a8ba0c5a8b186a2ec30bb8693ea3090a2e811cc2a521b6a33295d89f51ccd4b22e8897a45cb50c5b696f331825bb0e522da935cd3330c9ba28b12f426d625bb0cc986cacb698a8c96e20c734352b4d8a1618c95e51d50464c35471b22e8ca4a998acd1c7326711506c2475412c495d8c8ccfe8a315610c99dc648e922a2a7251e33418d9395652b4852586c0c51c831cc935da9629e6791a2dd2915c815ea228b19e5faee6622c5daf49b436370b)
(br 96
(br 97 (k 6 15 0x4452911722cbd9ca8288a529091b23cd44a5419da575f2768da564591b5860690d444890640d21519334b97a4a51b5d94546d5a5098c23e3646e069097a46d0356840c0d3b1909d23db695a42b7) (br 129 (k 6 11 0x4d48bce49ac648cd048ba82652567315f9aa7651d179ca421a475a09929d21e998e69f93a5f95f6f1359093531622266a9a09332673b51d418cb544d4a9a0941496331b) (br 81 (k 6 13 0x141575834967e4961e494871d6964bd4bb1b6ca5aec25e47aae87ca5b62c68a2a5773b2424fa8a48494aa5773319252d254fd1f23db623aa2d048b4cd531b) (br 109 (k 6 13 0x46d5b42c2f49f2b5162571b43cde3e90b5a8bf8b8cb2d49f2994145cad31dccae89fa8a2c4fe611be824452f5aa2e15a8b1f51731d8c4592e2a4972b49d5da1e93) (br 101 (k 5 12 0x22e37a7c8b99ca49da0c45a964395c45e6693045cce5285a96731164fa744b9171b) (k 7 15 0x12e4fa9f33088a731795a762349525c459425792e19ca44651a5b97a40d14d527666bb17617ebb99c6c22c9545e66a59332dcbb85895a2ebb8d9cc45a4a2fd6b299358b8bd4d5179d8a7ccc99aee1610b5ea6a8baee368324ab5a2e4d47545d1999a9617ea793f3355c99a969717ea7aee1693))))))
(br 100 (k 5 11 0x22e8d84db54731ec31a4d5e153415ad5d4961a1b49b0c2a94953a6192543492c6d4703) (br 140 (k 7 13 0x9db3c40d6342e9e13b032f66627703928b1a42a3274ad2dd86bb14133d335e9336289dccd7e17fa3574588e33f4850316b505b69ea663c97e90a2c438d21c5022451a7d5daa41633b818bb999465590328e36af) (br 136 (k 6 12 0x4ccab2b24cd02558559ab1716a55a55622ad22bb1562b7634756adb13353d474d4db5dc2c4751e1129b4d5aa1516aac45898a5a95ca15f577031224cd3f81a8c18a4291a5696a50b5606af) (br 88 (br 129 (k 4 6 0x30d2550436e97174cd2b) (k 7 15 0x25d1b12142d573330c1869d4fcd24ccf24493345e9245cb1ad449c946da36c31219a94f2fc938596f339493321699ca68236d174cd219caec6d9969aa36999339093ea324217e9796e85ca666216909f69eb5849ca53b8b885ca465ccc51652a35aaa42c6c353d254ce530f054a2e5eccd3b5d8bb8d946af)) (k 7 13 0xc3133409564eaeca59352f4d599a56196b1d2d2b1ab335aaa440a3aa326a8ec3c9a98a13a815d8b533cbf2ed4743d2b283335491d51c0c54a6647656af2ba5aa6651a164bd412fc8da169990ba78b6d86ba7d24239926a79212fe668b2362fe671707f95a162ae662053351ad42ee664ce566dc3d5211b5daa55f29)))))))
(br 97
(br 109
(k 7 15 0xc92651134447c642f51e35a3e112a32549726432d469d222ad2f51a1f447af3351acc619287e2ca2e75792066b21f1f21e8f8cb1d546bd10f22d0346d1e40cd68fab63243d2116c87a569d1cc47a5d1b0eea35bb04a0887ca5392b56e4698a10f3e8d68fb06324ad19316421dc97314a74891d21e8d464c5649294dc5f43d1f88aec1f5454d43ea8ac59489525d82315512dd1d4d622b5)
(br 141
(br 162 (k 5 10 0x19c94e6c94a4c62c5c2f69b5b4c52ddb2162df28cd98c8b75453568afd3d) (br 142 (k 3 6 0x18a5bb6529304d1) (br 182 (k 3 5 0x13b345171a33527729) (k 7 15 0xd1232afaf52921a819a2a9a56948c58b886a2f490b7a49f43ea84c547d8b21a8b9a35520668a2f379dac45b98a4342de92a8a5592325414d6324653568dd437d62948df2bd926892950426ca75e93b5899294c64555228d314b76c96abf0d9326773d))))
(br 129
(br 140 (k 7 13 0x177375156b565331414089cdf4de436d625b0f58cbbac98b09535cdcc509196a92a0a724cc35933b29e9d8f235b22147838692a628b5d3d4590961306b29ed1c4ee1e5868e4ed0d31672435395d95a28e7d23c5e6ea9ecec87d65822fd215659335) (br 98 (k 5 10 0x4742ecafac91d2451311223392646fa224c96ab11764ed0d57b2458c794fd4e5096ad9) (br 154 (k 6 8 0x2d2586b2a12db39242a48a9a439d5e672c11534de9290a72163395061ac91754f448de5393269f11) (br 168 (k 5 7 0x8e95a5dc449baa650b248e847d6622555929ca1a8d) (k 7 15 0x88b0539364b109daab250d2e2aca3a4ec9925ea3af51d6c8a32d4d92ed7758d1d5b495ac68ee5d898884ed3b555e4a124297c35929b5046488bd64c9476422ec4c92264a851d6c9595051d2829d941a3a3ad926e8693a5db25375f)))))
(br 153 (k 8 15 0x2226cc5c565624893a64c845e8bd2ad29242a0a735912a68db497d153b609615f432579aca43292533b51576277172229525290af5be5acd42c7112c457b262e4e4c9365459589aaecab32c5d9575915e5dd8e4215ed9264b12ad7ac528226f115153527f292fe56204631d54f9085890a44942d9146c168adc6494551d29608bb0d657535c592f4f6f2cea3ec126497a76a2a6e94b657a2b219763a0a6ac137c5c68ea0b64c9908a0a8a94b6497aea90b05a319) (br 101 (k 5 13 0x11922e13a4d95686db486d4494a233531656df1a286a8c688bd3065686c3c5ba4288982b5) (br 169 (k 6 11 0x4f44f61e6fd8c6f98226d35878c52dec75923268992272a0df4b698b5921a8bb2468addb2163ac993190a76ae1eaba7b35256b76096a4a535325bf3b) (br 173 (k 7 11 0x18a4dcfd5d1822ed475c6329c95764cd41233f64a524bc489433f6c96b0d344b6a6b1709bb64c19f85167eab8fc9f93c9fb0f5f30f1f5d864b14b74d5575784d59d314b558ca494a1ad911acea3ec117d586b29ac45bf2b) (br 177 (k 7 13 0x1494fc325762be62a32636dc8b1433f6c96b0d1292ddb2a8982d145c45eaa8fa1a1925fca4b12b28ec849bc458a17e4e58b294dd0daf88fa2d0d346a20be6795abb1762eca79f8de9743cb51164aa1adf4d8af1114a95e45aec485766c9a2a747d6f2b) (br 157 (k 7 13 0x304bfa2c64a1544292c1ac97f2905a9825fa2cc9948c94ddb29ccac6ca322c4c115951e7f190a16097f359494947860c65562bd579baf4122c93644e922b15d897a3e67aed46176c927464962a3878c93655e4a56b0d1b3170af4d61eab9b2d1) (br 162 (k 5 10 0x2b4b75895e51d3f6f933291294d51a9c96ec11296293737d365bb64d1) (k 7 15 0x1be579553467f3718268aac4fe4297ca464a22679292451128e9cc85be1474e5bf2160929435b2b595e1764ea22aac84c9244af08d4451f55642c121a94b667e66d7b57d835cd6b8798b4d494d442c4a1325766ca6c4e956c5abd64bda1f77)))))))))))
(br 87
(br 141
(br 142 (k 5 10 0x16ea8aaa62d04629525eb242f4992d4b7519be6c5452a606d114729146d9) (br 177 (k 5 9 0x364b5276b3a1a958b5974c98baec8ba1a68a4cb4b1a5a919a2c0c2dd7aa3) (br 182 (k 5 7 0x1831936458b448ba6443632d52764cd53b393651b0729) (br 187 (k 5 11 0x14755541147b3aea9ea82abc6481d4529041d9d62439335d9364660617a81d9d46a5a7b45) (k 7 15 0x2ec9b40c5b93340e8e316aa4cd035d9f43256ba8847b256b8c98a464d19aa44b997351d6b99a0651aa62dcc554519266b9aec9b26aa323303b38b7a5a7b4526a59d6554e32a0a52316a21a2bf151b3ac4a32e681e454b4f68b9514624d3328e8a4d93b81e2c5265259d655055754e324d90362aa259d6b54d6e51ccba329aaa3676ecb2a826aa53914f68b81)))))
(br 129 (br 162 (k 6 12 0x26b390b162a82468c54d57a6797ea95242a58aa109cac57a6789bc866a5ad25546762f49db3cbfa08cf31447956bd488d54f4bf4cc642fd32a49522f4b3b544e537a3e7cbf21f218cadad1) (br 142 (k 6 11 0x8b26d5b24250afa4c899888a9445a2ab09096a51aac7360a82889a3610a3a5e95aa6424c8c5648c13262214247aa5a2d5) (br 172 (k 6 15 0x9b28e9c93925d4788b14a3d4443e42a0a7335282a3c6421a62ac49932451604918caa250a82435539c862b55833b) (br 177 (k 5 6 0x27254e436d24287d44b5acaa9c645071a23ed28796b3b) (br 182 (k 6 10 0x20d73117d18a6b9d2c32696a996a9b2ecc696a90dac8bd6c324b124632b4aa26893509186b26733b) (k 7 15 0x4444859214262b2622a4a733512f488b5cbed260d2f90a1e5ae8ec0d442e7ab4f49ba390dadad6b289ecd6a61764dead8b56d6b4fe83190ca94651cfab12249960487b055124632a093550434923193144dca9355235164828d92b5a8f19545a33b)))))) (k 7 14 0xa9a7ac14748ecfd5923adf1073b0d96f94e8b9261cc92a2e932d64996f63a28d90e64acbd94a1a24486b25aa4ed8c8b87345ec6b9956839daec948b76885592fb6a33214fc33d5252d5b4f8c14acd4bd05b52f94a35414f5822f52950632504bd6cd144a4c99a8959fa2e3557b3b5dccca3)))
(br 142
(br 77
(k 7 12 0x29cbf324a126e6a83999e51926a99488324d0318a51a0635a9d92bb1764cc4425d522aca3266222a49994ad42071b23d9294a42df1521470b20d7a515299090b4a54595851af52b8d8b18f29fd14a0c6e06d9)
(br 67
(br 129 (k 6 10 0xbf2ec5e976649b27f1465052b908c19c8bf6891b6c8d564aa4286426ca2264a345d9595248dce582304a18899335) (br 177 (k 6 11 0x20c5656b4467ea5929356770b0df45d772b2529b9aacb22e95c6c5693eb5a2e46ca35aa1e3051132576db) (br 185 (br 81 (k 4 4 0x32c5a976db0d9a0af31b) (k 6 15 0x559969719595a761cdb73f0ab29d6b60c6ca914e499526496a3eaed0f17665a1649a36df3642ec8b959261be9385a36431b6859528d92e879be6c94c4ad768d91b37d966d98c5da1e6f9b283)) (k 6 12 0x11b25ca943cbb3645d8549fc97152bb43db6152c124499284c936636236bf37cdb1becb152bb8593f64d1b2ee56930cf2ecbd8593b52d964ec9dd048b152b52edb636e36a3))))
(br 57 (k 7 15 0xac95236d174ae52c1264255352a582a137d031833909fa96c18594b6d8c12ecdf95a0640d432116f225032922cd64794e5824cc444592e2049951952879be81b4495a168d89f2ed2151a06d90a0d255927739609321770b4ad035490b27cdb132609636fcac6094703888a343ccf40c8591236d219aaf23c8e29cad4bf0775a932a9688bb648b7c0d0b2edb291) (br 52 (k 6 11 0x659b68d97c4b4ed4f12b4ed76276bb41a36659b7631211e4951569ba4616364bb95a362d4a96d894a6eb1a7a4ac2e9e9304692aabaf8c132552304c99a8c93658b03) (br 47 (k 7 15 0x2ed1b32cdb0bb958bb2553d8d8225593ea72c12ed29344c92a5b646cdf1b6971be64aecd92a61693176879b2236ab6fa0c4e54160899888c54fd1b6c9a2344a7ada95a92d512b4e642a0a2268d846cd146cc6d2303) (br 42 (k 7 14 0x28d0317646d0b6c88d9b741519bf631b26f94137d468188949e2c609466f8ab37d036892b40db24b14e2a5566798a28c975b94b5d8df65d3c28c8360a06344d551692b49496c8c13651b9c85ba8d2f36e533b0a344942908f268992b49b237c8dc0d830a9a09bea3bb86513e811bed52168fb185eaac81a6eada96bb32e9e26ec920654b44a4b648d91e55ce67691) (br 37 (k 6 13 0x2ecdf46d2b32cdb044d054f60a2242c35add0f6886894ec148868a430b1a31b6c9bea31294dc3b15cd523e1628d632563625cd995a4c5187d8d9be879b2831395254160850b54ab889b26899303) (k 8 15 0x1b68d87637d56d1a4c859b68f8db8da8ca29aa55a370313f35456e7f29858bb37ccb958bca82a38d8c1444d16d8db818bf20c9342d1b32c5ab6c8d9b6659766fa8d22146814dc6cc6c8fb5436e529b8932ec8328cdb40a062ce9cb04db8d9aa7d1b86c983454dc629431b23ed50db94a6e24c8328cdb40a06146d9252b8ac29cb06366a9f4836313751cfa4a53db189ba8c5da0cabc19454a537b9961514d50d11192aab0df409aa234a9315563728a6a906062acb1a7a51c2d974f0519064ca92c140e82b490326f496c9032ecd92ce68c6e720a3cfd73b39a251f06a34bcdb948832d5032a5415a437cc1356929bb24a4a6ed90db8d91e55ce5233b))))))))
(k 7 12 0x10f284a30b1286c651aec95902a4a8ea9946df086a9e97a9d4743d4640ca321a51a06a7282aca93175d91740c48a1f4928d394a5bec9053b257e2fd5224ab11aa92b257617e29cc564c0d356fc64a59299f92e6f8bf314cf0a320d7e4799ebd19e8cc363621b631cca35d82865286a6f6354e564e44dd92a3d245da4a95d644091b4dd92acd0606d9)))))))
(br 136
(br 129
(br 93
(br 142
(k 7 13 0x149464892426c83f60c6298c8753a8233ca53158625a7f4d49b3156a1af515d43e94262b04b53664ab90c322d9a4be72546425a8c51d555494b56cc346695a5a8b55c9214e5424848760aac458fa929474f56ad5)
(br 107
(br 134 (k 3 4 0x13548d2b26b3f) (br 106 (k 4 5 0xb12925cc844dad446562c1) (k 6 15 0xb1314b50f242a845192e5091a5894a2899e4d485294c53e8ad284a58b9170e22d90e90d3ca898b77928a523535315864d4c55aae45a942284a32d4a0ab22ca9451db57257)))
(br 102
(br 177 (k 4 7 0x9d22f3716a628b59eae42d65a90a92a899f0d) (br 182 (k 6 9 0xc52f24d4fa29d17a198a9d07d58ac26ca0460a928c8a1cd56558aaca19438b856e6a42d0d4e2f2c5cd565214fa5452d62ae43654e654a5ae935619170d) (br 187 (k 5 7 0x192a4a757d4dc3e98aa1ae49ba4a95a92a1a6b0d) (br 192 (k 5 8 0x244b130462ae431543436e24dd23bf97931543a384dae61f4f) (br 197 (k 6 12 0x2ba9e9228caac810816291a8cb04b1364b2a4ab94348684393648ae448aac81436e24dd2fbf899ae61f4f) (br 202 (k 5 9 0x58abc8ca1c62b0c9b2324d95146569365476293558565434b0adf47a184dae61f4f) (br 207 (k 4 8 0x1219a937792846ca42b4b148c93d62d650d) (k 7 15 0x50c5c98258abc62b0c2e53a41a6c534ab62af28689ea4ab923299aac56c9b62b3abccdc9ba8697c36e24f5434cf8a435436483e916670dc67dbcafa3850abea198a9d5f4c1abeb987d3c43d594e9562ca92a5ab0d3d7225f4fbe9794954f86ecc53c9bbc8d629e4dae4c13658a53535509194d61ba9))))))))
(br 97
(br 177 (k 4 9 0x21ea24dcbc4bcc643afea697c8ccfc4eabccf) (br 182 (k 5 10 0x9b2bd0f33c9a94a4daca4bd3586b5ebc863535172ad8a4deab4f) (br 187 (k 4 7 0x135234c526c62a6aaf43ccf) (br 192 (k 4 8 0x294fabca1b1921b3515e33b142fa1e9b) (br 197 (k 5 11 0x4eb0f5127e9bc655515ec517286897a42b94dcab436e233d2fbf97baaa1f4f) (k 7 15 0x4ea1a9b956911175e50d9a91a4da322ad8ab92f64da944959d26d79a885f1568bcbcaf628c18cd64554765f56fb99234d90d4f57915e97b149b466b3b312d4e5554366a436a28c86345d4d2ad8a1179795ec5466b3a912f45d214e5554366a5650d8c88b2747b2bd8b9f2f2aaa1a436322b3215a491364b56285f43d3795))))))
(br 92 (br 177 (k 3 5 0x12d3145298aa745cb5) (br 182 (k 5 13 0xa1ab236d8aa70969b7351c523484d94648da798a7d2726cab317) (br 187 (k 5 10 0x90aea6da1b3517f4364a53d449b50c286a28b8faafa875925aacabe8b9b6c5) (br 192 (k 4 6 0x22eacd0c6dab27d14e5ac342764229db6c5) (br 197 (k 5 8 0x283252867d45ca71512a2b795f21b893f4dd2fbf9354ce1f4f) (br 202 (k 5 9 0x8cabc8726c2445550d0d9aa324d886c852f36d8b4f) (k 7 15 0x1b67d2b69ea850d9a92529ea24b5332e32f45e861b67d436322e6a1c852f21edb62d3c5098a9b22e51c973e8c953862d648a28f4f278429ab434d490b14b214d3eaf10e4d899a7a92a1b2128e87a2f2d286a3a8299d44abab286a5b39a7ecc273353e9362d61a53c9b5094f26cdb62ea44da1a28ead9f44da850d9aa3236d8b9f))))))) (k 5 8 0xc929cc51494899258b546a95b372430d08b41876254beab))))))
(br 98
(br 85 (k 7 11 0x8ec84b12e42e9b64ac9f2e62645c8b11f4f27d5e4863ac1274266a299adaa78a799e8e51d6d3a8a196c4cd35218e8aca26a1059acb0499a5e6193689a64b995b344f9139c9364c86da27394ad72618994ad9a2bc993063ab5) (br 109 (k 5 8 0x8eae4a7a7c8b30c2653e8ea9c9c89f1c5721ae5ccb5694e532b515b2e4934f97ec1) (br 97 (k 6 9 0xb92fc48ac49b93a2454e5f86345d72d919e4e4d9a6a2e22c9165d32b51624d93a508991a56a5f89923c7b53b34488d24ae728c87b4492b33d175886345d92af) (br 77 (k 6 14 0xb54749096a489b2a3ae4a511727e2644e4a5a9161626328e9f22c5a9769e22e3a6692aaf172588ba3d9920e6cd2448136532a716a4e94a5789966afc8b99a4b9b22656ad7) (k 7 15 0x122bf33ca7294b923aaf35c4dd5e6c9325a94f2b0ca22eb12951e11ecf0be1ba563aa9cbf2bd9a43561204d58e858afc9711eaf898b533c9325497284a52bc57c34d56ba2c869026a86aa1aaf364b56b833a8e8e97c52b5caf6686a93aaf35c9733e266b15e2bcd7358b5264a7958892c4d95344717e578fc578af5386bcccdf29e566357c99132cf459cc6c94e6b95e33caf29d167b)))))
(br 108
(br 140 (k 6 10 0x1234745f8d64752612aa329cb1295875b1868ea1a2c4a52b716477364ced68b0c92feca3a913505379294a4aa6c4953a4f92a5394a648b92755a7b) (br 161 (k 5 9 0x5aa4d2b05ad2e26bf29cd716a7b06b5f94e3dab6a311d5f9ae9b) (br 77 (k 5 12 0x1624eafd134744fb24a523a58a9c4c89953495588995294ec3186b52b4494b58691eb9) (br 70 (br 175 (k 3 5 0xbf2949728cd7) (br 189 (k 4 6 0x8ed6d4b4ac29586569ec83) (k 6 15 0x2268e9ac8f35d0d23a9c86ac691d4354da8d946b9d48999a9518656972a514a6095b551752e4a55967a2663aaaecc51d2fb58b935cad3da56334b9a5e94476b62b4f6a5875266579712a3aa2f89))) (k 6 12 0x2757b1ed4b324619ae66ac49f1be61ae4ad06ba4e563995137c9fa5913358f61ae6b1ed462d4a72b4b14583da8ef644cd7476da7f)))))
(br 103
(br 140
(k 6 11 0x2ac8b37c6fa445450d57972618b651cad559169d16256cbf22c7b584ab489920f735195252ad72cd21b39)
(br 154 (br 63 (k 4 8 0x22c256b537d729cc4c51b5c5a9bf1d) (br 49 (k 5 7 0x12d4849122c2ad5e619729d0ab5c90d64b3455a56df) (br 35 (k 4 7 0x4e4b519a9d29655912b490d9c99255) (k 7 15 0x49ae569225393242ad6a57ada6b8a12759a15b5a93b89448b5336d25f50d9c83d8b69d28d0d64954a5a565583c4355557c9cd0e9e2d5ae224579beb932539898896d4b93263a1d0cd2d4af27572b48b943672a489d435922b0559ab1362c40ddd2221ac92c6da618af2d572668cd6b8cd28e3a39)))) (br 161 (k 6 9 0xe686abc4749caa27157aac2be9e9d07155b34b7a1a434f62d539484cd15ea8c752d55a8c1ac7b28cab4e55e2ad2b2e53a2ac852559a63) (br 168 (br 49 (k 4 5 0x334b937c48972648b93259a71) (k 7 15 0x22c2e55e912749ca1aa30812750d4c8f25c992cd0ab2fd164e8c9519be7f0ab5793a29eab30d9a5183c3550d57a5a9c93a274ab43546275491e561324b94359a1d1221aab1204913cad224a929c972648ac5793a47546668e424c9f579be23d0d10a3faad46471123c8b1b4a7237d726699255)) (k 4 6 0x58e82a3c4c5593a6fcad2f)))))
(br 153
(br 107 (k 4 8 0xc34ac1724ca42c19591622d4693) (br 137 (br 88 (k 4 6 0x4e5470d6c90a3abcbfa8a6b2b) (br 68 (k 4 6 0xd135447a86bf1aac137cb5) (k 7 15 0x8ca869d0c94ea3379172558ab4e97150d4d2ac5f5127295cf42d4a33d8bfa585ace556958e4a8a6a8ca86430c99a91abd8c1334df8c8bf1ee864d1563252b5f95c4e66abd8c98c8bfa1984559926a9a26696a5bd866f9ac275826892b345926692e4f96a304c9519be26e931cc832ac3b22d2b5f9d4689be5a99a7f))) (br 167 (k 5 8 0x8d2ad8b56ca8dec24ee261a9a51d3955cd462d56bd939adc644e55743) (k 6 15 0xc335428f515a5214e5866a9a260a34a8dec7f28f1950c95a8e51e32a1855ae4c132464b0eda31a4d54395db562cd))))
(br 88 (br 163 (k 6 12 0x11635cb54d89bc19d44d916a592bb085ab0e6e86d346bd7c4d9164a96a99165254b5344d526cc32ca6aae69eac92153626ab) (br 173 (k 5 12 0x605432d48ccb5390b923c9d10fd6a05494364a2e4bf30c8b5292a35daa35d394ae6b51) (br 178 (k 6 11 0x1569c946c33544eb24bf0d6df30a86902a48c9534ca3a94a9ab34c12869a8a343e5a5a98258eea2d6733d) (k 7 15 0x13943cd715189ac66bab27f03193255d455e518d730d825aa4cb18a5aca9c9292a6aafabaada334a38686bc4e6a5b4a8a5a9cd65639ee5c2e50d529aa44e4a5ae342b53646ada4e632153898aba790facc9495294d5a8e0cb1a9eac8d5b6a868ca6a1ae66cd4d5116a5a8de443cad1aeb1a1ed5d453626ca3a5935254d52d5b6459576f)))) (k 7 10 0x2b4a52bc8b93261ae49aad45c99ab6afcd5099669724653561b04aa93d4693d3f8b930d3d4d895564a5594a19733d8c9652b74f17228457b055530e9f3d1819ec766a12b27d42cd2fcc11565c98660d1ea2a7)))))))
(br 135
(br 109 (k 8 14 0x28c46535a9a56b1b0c4d91f48d6b1276361ad492986499960f64595a4aadc315354391658b0c9b5a8b12b4a7ab6b54b8adca48f2e4a8ab77358d232528f972b551b5c5aa3e9e92e51c744aaea929535ad4b9a8752d45aa4b2946535588b6d4c5bc8cd71752753fa9a9691a8ccb30e3e29eb6d4d6331294a732324a6330d8acd29e4ad23252cd929255ad2b14dae53cc28e851b5ccd1355c9ab1d5a9164bc9fcad86bb) (br 101 (k 5 9 0xd7474cd19a4d666ad866d8d59959364ad23485af2909f254a5a46d1668c34893652a74d5) (br 97 (br 104 (k 5 8 0x474252af33523bd9ec99a6a8b13347d6ea1a6b2b) (br 69 (k 5 9 0xdf4696e629362dc9bac867ad4bb305af2b252b6a929ea724f5494e65723) (k 6 15 0x23d2954c09d4fd76176811adcb39d848f2e686204634fd362cf434fed626d6bb1aa7211539ea5215ec550d352c6ac887266a6bea04b1b16bbab2a9a744fd6e4d93d4fd5562aa29aca52b2b))) (k 6 11 0xcd07b2e2a6a536d668a5d3d5e459af3514f23aa793ab537d76458b768c8c5b6c2949595c91622daf2b))))
(br 111
(br 137 (br 144 (br 69 (k 5 8 0x26ec59ccf42c4c13f88362ede49ca457946d914a5197f0b) (k 6 15 0xf694a1618a6a9fc93172a89aacf2a7291730b4d90651929295969f129183714f9414d529aa94b958d98ea04365339b8d94cd023287b30d1e6aa54d1)) (k 7 13 0x52c27ee2cdccc4dcd52e5369990661cac4dd8b3565651a2caaab295ab6918c332e664f5414ceae3155f4d48b32cd94ce971754c859633252b998b3abb0b4d533a5b4430d53ad85c9972b2b649d4d3e4d56d46462a526499e499969f126b7aa6949b28b8b8a997335465a339)) (br 142 (k 7 13 0x4d4c993db1b073f05dcfd51b19561cd63b9cac3167ec305a9a264c367e9bb2c9f9b328f0649826d46a4cfd83c9ae642cd910e4d95e831b29eb0e572113f51b06b991f6597332d7696ac695d2c53ca5d054752461cad3d4de432326e9198739) (br 97 (k 7 14 0x4853946421a4dcfea29ca5a4e6da4b422d0d9c8532564296d658a28e9baae26f519fd645651686ce51a9acac436564ad199684dce5198b95b47e7f6318a8cd3c24a8d9098a8ca6a3148158d194d62f33) (br 102 (k 7 14 0x28d6314f2529ed8e7e16b6351c325474b96c2ca3992b18d12449545ca7a7d6365853d3f0b33d4766d8d4e55733062caf469694a44a8de169accc4395e8318b9995e9cd4d5654d36094e7ce7336589caa6a8a963190699a5acbb1cac22e68ce52d434a7c85964b5214354723) (k 7 15 0x4fc857651cccd118a31433f16a7ae69f908a7a7e7eb1a2e26651a7d2d4fd0d34563859634d91712d4093e68c2d5612db189cc351f4191799aecd114a2050aab9584351796aec354c553d77214e646b9)))))
(br 108
(br 153 (k 8 14 0xbb42ccf47c335766b8cf9ea4a252b75b48d3146bc2d17211ae1aeaeca5375d8a5858aeca53712957aed0b33d1f95a541aea3a72c345a9615f8f47e564ae175307362d6353cd78593719a92abb292bc94d3d769f2a2a1866ae4814f8acd0d51958b18b7c5b354f85cfc5b91696a4a2d74729b396191f50e564654f91839b3616d11864a8bbbaaca25cbb1768b628d9b2ec34993d576860c3aed8cd78c91991868abc4ad869722e2717) (br 159 (k 6 14 0x94aed02b595f214e490a5517344ac92621a68ce52d618b96b8c3345374363b2b54c9bd2c1772d66a9e177218e868ae57f0b) (k 8 15 0x85a56d7256c328e9b8b1c2e422f721a1aa6475a2485533458608b26d0babc8626a30d16192a4fad645a2e5ae424d89b35c9ba2d1711d5048b4de5ad189896b0c9b95abc19e57dee42ae82bd3790ded5d4a82bd2b21318a7d1d4318a5453e45959b7997b191d564c322ef7219184f8c74350537858c324227d61abae4a3a5b0d24aa0cdc55d86aeca65612362a332d8baec15f213451745864c849f54cb1a3b0d5188ec34b945c86a3a9bcad7658c96a4aa38b9a0c855325a67b46174b2c6ab9361168ca86d145e4613f235da961a2af13e16ac38685ac35729baee562aea5b452b45e2739)))
(br 102
(br 153 (br 144 (br 69 (k 5 14 0x55aa75142d8d6156d5757d534509a260ca549094922a9cd4b3391595e52985ada35c48ce66a69) (k 6 15 0x4d418251ae49d5d90631485495170fea72d5564a4a165a7c1a592b3a596157d5b4529435dac87f142bb20c3aa8d72a48b6cd652810a194a92349494890b26ebb13ac364a5495ada4d4b59cac6d1)) (k 6 11 0xbb20ca32accb35d4f14f5d996324c14a895408b145cd412b5955992286bb20d7262cc59b84ccdd611e5172b17294a6e50d0bb197968529184a7b893795b44949724f5378ca6b17)) (br 156 (br 150 (br 104 (k 2 2 0x26b29) (k 5 15 0xb2dc54e61a9edab0aba96aaeb6c6da273514b33e2691c5c9bcaca1a570d)) (k 5 9 0xc4b1ab68b92469a8ea1ac51379ea8e8fe14a9a2735)) (br 159 (k 7 14 0x6da8cc31b64596e1a2aeb6d46578b5575175d86896b0b52d9650d864f55b95d8cd72165c94ea398b1d26aa593d35d1da1d3c47d71a1a965356985a922934d2d29be157d4b6b251c5cad264c2cc58e861894c2cb95a94a62e545ca1a9be16c721) (k 8 15 0x2a6ab2868bb6ca1a8e6bc4cb7afea7b0ca1a9e97a6e559866596329cb1ac45bd1da1a7a9bc2db62176327d47475a29a8db28f0b29294a6f2344c30d2a529955ad8e42a324697a9e0b5a3c8ccb42c2e54e6196b4386897b6eba25edb32d0b9a94330c86a6f6395a2e23ec316a62a529ec8c9ab270b29e4bd5733d1f618c153a2e5ad0c6d95919f4f9194385dbc8ba4665a56436162e58a3254a0815c8d3955a85aa2eb94370b6390aec61a42b59164d9560c92e647215d8d112abb22c9b1435db0e96aae5609dab9469f22cd189abc6d9768596a36d0b6a58921a62aecaf9184cb6d0d4ad79a19174ae2642c5d9930d4d5460bf51c2da24d45294f1f51762a4b592161f51762a6a928bb2c6dbbc925acae45aa4b4911f256a74a90a52a2e92b26434b))))
(br 142 (k 5 8 0xb7538fa61aec1f5569bab236d729cb144ba96296ab4fd162d495518b9355770b) (br 97 (k 5 10 0x954942ec8d4ad0cb50bba7916659b6b5aa689cd4256bb31899a6abb44cdb4ae52b7) (k 7 15 0x2529ba46bb10b28cdb92a5a27c9aafea39a30b48c5db6e9e28695aed0b1175db6eee2fe9cd3eda22ebb36ca3b1ae4cb09f3448b5583e9a2ab27a8596e8b27acba58859634b58d4642c2e68e4d53d9ca56ab13955a8c5fb1e28e9eb732e6608b99a4c4592ab11164ab14a357c4c25c8fa8db61ab334ac8bc8cb95d8bf0db2552e45d5cbb858a32ed96d7))))))))
(br 134
(br 108
(br 133
(br 141 (k 4 7 0x2e49fa6eb485b9473f90c748cb343265ad7) (br 150 (k 5 11 0xb54942d4b72ee5222ebb2a59249562cd2442eaca5ed14b9246d7) (k 6 15 0x192a32e4bb1518e99b291772b1625ea520c9519064592628d7e1fd455d96f3f27ec38a1a6c976f9a32b18aaaa93298e8a8aab1d2562ea4ac927f296692952daf21)))
(br 129
(k 8 15 0x97afcd730ca494991a5e95a4a545434de3251495496b24e4a4d9497a47452d6e2b1155515952e64225721aca4a187214e65e5652546646bd2429298a8ca4648d2b1372546676485254659a4ac4dc952148daec90a35daa25f8b59933b43d37564a3cac95c852513ba8a33232deb692162abf2f6193b4ad19485251519da57236bd34c89a2c0a46928a1644d129f479c891346f25e56f596e224b9130e92b62bcce5815c6d24ed234e525a4833cbc5d656aca9eaaa86a494f9cd1c26ca93147997de64228ab8a933b4e632264d10ea33e4ab910a688ca66aaaa914e509525cb144e4a74c98a276a34854228d2131572c30a3618cd28d4e92aeea31d)
(br 97
(br 141 (k 7 12 0x5853b54d3924a8cd941c6e32345c629a23b92a25555494b5588d212b3b3ad34a6a729911a4da320b1d1a4b4745e7228b4790af451d4d48ec6303494952d4e676c92764e49cda5462469da04d15f9712fa91d459a26cb716ecd2fe924dd4728f55525455e457e7e95d46431d) (br 145 (k 6 9 0x22d5b1515191a62a336318aa892f53caf2336390aec2bc64a84a390a32df13ba18bb19c8b4d84f54cd122d6e5458b0f) (br 157 (k 6 10 0x4a539252ac94732673632735d2b29cd445da73450a3186c268a32233472dcaaa2f59326733f1815d555254b5588a8ca5394ad2dac94947519669494e5830c5aea7296ca65f0f) (br 169 (k 3 3 0x9b56c4a61f2b) (br 173 (k 5 8 0x9f9be47687395454516357c596c7475dd45a1a2f2d) (br 149 (k 5 10 0x4dd3f9493fa3c846fac75109fd1e434513f37e528bce4a3cb44fd55544acce6530f) (k 7 15 0x58d454b4c3a3297a5b0f04aabcaca9a4aa3297cfe42a2a1e14d47515199c971594b28babd0932e4e29cca65abb12d5d8ce28d2e6fa8a2f6720cf2f17aa7cb61e4a55f59494acb595352f9fa6c5ee5a4754d9fdad17)))))))
(br 81 (k 6 14 0x2d52504c9a2aed6529bdb1232552a19455c5592b329a88a72bcb1dec6b22c4dd5ca1d2ca794ebb9092d6fc8c9d8b116299326f2081bcb2b1d19ab12f56a3351d68816f3f4e6a31d4ee4b1b) (br 145 (br 93 (k 6 15 0x1494a48ed4453d6b56579525518e8b13259a2d5726bc8415f1d90b7c26cb9469022bcd75e963450dfa196e2c6a290a331b1432a45d2dd624a57a4ed932d) (k 4 7 0x15e672dd4324b5148519)) (k 7 13 0x296a8a8b3b2b2b5992174aea2e5ace53f9dd8c8e92d545631259ccfcb75cd0f9da0ca29218ea2e4e55d1594facf4f2d5179dd0c418e6a9a8624b475e86baf5765acb1a8747a6892cecd76492b171595516f9a3435cc66a9229cd190a0c4e6c68b8ea2f1b25264a3a2425f9214e46b21cbf4dc763693))))))
(br 129
(br 98
(br 144 (br 168 (k 3 4 0x15935492a874d2571d) (k 6 15 0x15e4291e2156f4b50f46c58a320ec2d22592af6192b378b1458c94e855d3d6b5491d53dbe2c51d6696b47)) (k 5 9 0xdb4bcb11596686124481549722a4cd58c6451e5a244db122b8d1c71284b133e72c9))
(br 103
(br 144 (br 168 (k 4 6 0x3554d29e6b986a2d0495a831d) (br 188 (k 3 5 0xa6d1b16a927319) (br 193 (k 4 8 0x53d6335e8ea928e8d5b519) (br 198 (k 4 8 0x28e2ee3aa299b435b4514b9334d7a3aa519) (k 6 15 0x4642831d334d75b4fe388bd2055246a328906baa51950e8eb10a1d1e8251eb264a7491a5e3357b57c2e63a66d0d19a3e848da861aea95ed1950e8f97))))) (k 7 12 0x565474bcbf13a3cac42a4cd9d8a94755da08a92e4a3b35699a94754672354a3a9f5928f3596c6420d0fa28af2f44ec648d2a4b59d8a937cb55c8a92d63a61b444ecb935d3a3cad2162a3a74799c9521fca94659ac9))
(br 93 (k 7 11 0x13b5648d2c45faf3354bc8e91a58d1ca8a826a939544c310f61a8d41355625047d29d53190cd576324652d4e9522772d5768214ea529e476f335555259cb24515552572517254b5682a692b8e8a743c7f2bc5396a2d4a7c4b2ea91ae66ab2a2c6430d56a6d445063a5a8752ad7266d0e8f21) (br 163 (br 78 (k 5 10 0x27654b241d5464cb0cb2a6acd2acb5051c6521619525a87d2e475294a92d5a24d59a33592b1) (br 73 (k 4 6 0x172c930cab2d43c9225496ab1) (br 68 (k 5 8 0x2a4cd3451919ac90f2908a5489655d535669526a96ab1) (k 7 15 0x1190c98c9199ade466d9428ccd61d449c895294c92e4d5488b9324579b645b456b3c8d5324d15496529535668a1c85355aac4649a24d4a54ed465499a5a8cd2f454b443366a52b254e610c335452b4562485920a58cac5213459a6f96a6b0a35c921649a26f9213459a5a9390afa79af21232a89a290b34b5589d45ad9a6b851952bd2c4b536cc919290b354e7f)))) (k 5 10 0x87a42c3354bf173392464ea423cb446b9aaa933535)))))
(br 111
(br 97 (k 6 12 0x2e9468dce4bf17667a3e94aa629a5aa6c978da460da66d64a1d3d4224d1f48c848d86d9c86d969299099ac91725ea3665a4719) (br 167 (k 6 15 0x52c5464294a32bb09faea45aa4c90a0a04979fae64233cd54a45dcfea2ae894aa2aaa3a90cfd234953551d9a27ea0a4b21a5921a2c2d39) (br 102 (k 6 11 0x1965193f85b454913585a3691c6465a4642cc533cd18ec844e56343e560755c98a5acfd2d4d61643e472921642d46c9) (k 8 15 0x4af12d8a722a6b231522b8a941966798aa5548d29cd3457af452946d14644a5394d5061fd6ba1a8ab192d5141764ba8f59a1947a9ae72185852c852d5156391a3629aa1c84858855392b6789cd0c90a33735dd655619290a8b0b2aca2aed46b928e498bb24e465e86a97abb26e566592322c9332d8a21db367c51a6d7715650d3651ae61648c9328c91ae59e32ca30b94fea24fd4190c2c4fea31f6892b58c2aca324cd1909774343e5214585cfe3212332ca3a393f5061694c859219f1b50e731d))))
(br 135
(br 90 (k 7 12 0x474cd0c333d4a36cc38e8d233d3224649aec6693648d76a309b6d89b51a5ec394ae49caa24ed4f58d9ab11453551d1aab92a68e628d5236a1c76a28f8a4c8ccb4ae53211629ca425ea5227466ac5b64a596d1) (br 87 (k 6 9 0x15d1aaa7916173235392392aeca3af22c4bd949324ec58d0e3228eb133c9da472968929484d164b0c344bda384eea645c6d9e4ec5b1accf1ec8b6193508b9db0e52a3) (k 8 15 0x147589ae6798b1b4ac256b1256524c9214e529649394a5a23451b8cb0c465354a494d9494d6d62252c32dd3a464a51a290adcc38f9194858adb04ca5319588d15b91962b2c5c4eac48a2a6ab236d1a528cd2a31d1aa8eae64228e97c85620cd91a569dae44ad8645a4ab19485bb352d24a61ce4668c396ca453e8e67a5321648c930ccb36d1b0b761ac48b8caec47636958c56588ea8a5ca9c91d3c91a2d76a9)))
(br 144 (br 102 (br 148 (k 5 10 0x216c92a442a72b51572bcbba1a8e1d6722e90b5514254962c5) (br 100 (k 4 5 0x1553914761a94ca89db0a5525) (k 6 15 0x526b29c952a51528946452a4447d4ad127268ae4224cf8e9a454a3a48972811d4acad29c9395ca33711259c8929774b30d2b50ca2aaa62a4b0bac8cb4accf9788c9737191852d66fab1))) (k 6 10 0x47d232825895247d47a68b6d0525859412d4c391b5c186ab52b2a465396792351e9a5e8a5235794e6e3452a2b797e5796f63cbf2bd522873f8592b22cc3678af33cb55ad4230d931d)) (br 102 (br 141 (k 6 9 0x751a4992c45751f33e768e8db2a672c91355893a85a3e8eb4416254a9c48b0cd19a9322949523e6bcd59319) (k 7 15 0x2646d8a3a3edb4acc39ca16c90a2408b742d571fd952af3509265314578db48d32b097650e72b55884ca04b16489ac2d4348d53292e22caa355c972bc58a177127261cd6a22bd3f51d9d2653994b441770b518c94a6c6176a358d96544d1244a8d158630e8609564aedb719)) (k 5 9 0x5f9b71d11f2fdb654a94a89428d2c44e45f9b745a0aba538b161c644b5399d867ce63ac9)))))))
(br 144
(br 142
(br 108
(br 133 (k 8 14 0x1172a44690a38af4315495ea940a54fd0cc544dbe0e26f9829f14a96aa5761d4bd51ae422e898d2aad068a2874596945959cc52860dc46310a38982bd282a7d7d17a28468eebb26cbf35cb6a8aa3c589fd154748efa2bea31dc8d45cba8e242982b9b7a04a288b5eeaab9ada37ece59cd12d517a188322c932dca39fc6c5257351555a5a268b9555cd13a3a9e09ea326c3b1a26345c9fa1a3ca69825e8aa53ca0e149fa82a8f05a95b50a21471624ca3a94d34aa6db460b62a6d256a4fd4f44c509365e953436287153d9d536ab29) (br 129 (k 7 14 0x53cbdaa34750d4104bd414e5777951d3db185d97ea9155bcd0c5ae7aa0ade97d7eea3149cd7d1614ac32a4c52fea345067565451e50aa892f4ac6196b3d2564d952b6aa341ba8a8a932f5073a2c6c3dec516c6d3aed4b9c982b90a3b635f534c1aaa92b68a5db5515ecc551e7a33cbd534a751cdf45c5d936554c741a19412835119f479593d918316bf7951e731b) (br 137 (k 6 12 0x3ba2f4b19e5fc6d2b256318ee40a6c3455e4d9be26d7e6ba2c2d91b4589b43d2b4b89b6f95ec30a918c774d9162c68bc58af97e458ee5ea72c334454a73418d8b5345410cf5aaab5151e96a3) (br 149 (k 6 12 0x16b4322c67d8c9307b1cc40a4d6a14594d04fa2e74145841a874153846d453d50cb94ded617a40a52a2ad7436faeca2a6f230cf51e369b88d9485db0266cfc6f4bcbf37d0225ca75e9a2c3) (br 97 (k 7 15 0xc1a8eb5d54a88d7514c1a3d9d6328ebcadaa4d7c59d8a214b54d8da57cc55e9a35718a5bcdcb38bd1be2ec8f97a1e3b4085d8854d96e819f840c6cb71ac3147140aec9e14a53c6c7b2c8aad1c4792e4d94e813195910a3a96a813685394a818b96b68d0c46d163157a26cc521c752f50250cb79b8bd3457323) (br 75 (k 0 0 0x0) (k 8 15 0x9b52c37ef625936b94dc538a91ddbe5a89fd04b55e86735c83459551025499e4f5495e8cf0fa52af70eb508733d6b792bea89552d6874111a52b45471b27a5469e2e25eb14b5b466fdecbdade6e37cc55457216a6faa51722cc1a0da31559fa6f7319e3bb6ec78c6b3a2f6326eab8b5b3c8c5a8ee5e94ea38d9451674fed64f6826fa2f1ba5867a9a31d142053da2a7cbd4dc48d5253840cfd6a0c636e3cb5a08b39426baa62e505175ec6e86bb)))))))
(br 133
(br 111 (k 7 15 0xbd2d4c2aaa6a96b491e55917b2919e6897a6697e11b5ea52bb2d494afcd13e852afcd52c8bf478cb44d4327a9362aa44789329c97294d12a4bd8d88dd5465316522a4a56ab2424c8b5397e5d93e5a94324ca1cf556c1091408c55493e0bf29d024fd0d134d85452d4094a8d94fa3d0ca8a37735589b11e2c8fa8125d46b9) (br 102 (k 6 11 0x4fc28f0e156c11569ebca9c5d94f29d52244a75ad828b08daec9aab252aacdba1ae62e627170855365244862979949748d9c55227e96ae2b4e754d5cad42263694972d1) (br 90 (k 5 7 0x1aea94fc5492a45afccf0fe67a849ea965c8bf8d96360d439f829281449f440a8e4bae546c1) (br 96 (br 104 (k 3 4 0x1733f1aa9ac6ca3) (k 7 15 0x2dc489ae2ae89a9691d9d6d0abb6b0b434ac54adf493ed040b99fa5ca4dbe826f1265591e1d489518ab2dca335d1637d3c51976655695fca33e89f22d22204ab24ca327d72a72e60fe47aacdb29d2eb7ac650c9f2fd7650e3626b435fd494f67f17)) (k 5 10 0x5553d1939f99e5fc5c19e6dd0d3f8bde56b1415ae7e2f97e7d16b9f97ea728253a2e8b)))))
(br 148
(br 137 (k 6 14 0x559424a98ac12e462aa431582b51b695a4c5599a67a8c306f69592b55abc5a9a26184aad58a3459a67c6c30d8a67926df0172c5a3ad4cfcaabe1534757ef2c39a26f862d1d6f24e9f0f) (br 149 (k 6 11 0x2d48b344a732c53b0c51593169606be9fa8f1ba094717e67ad4a730cc9caaec618a930d6a30da2cd1523b8a3abed9837435d840d0c735591665986df) (br 109 (k 6 14 0x965cb043aa8a66a8c45cc360aec2deb4ac7555cd61a8af627aa9b694730d8a5b9499f835cfe47dbd3f2fc9fb36871b) (k 8 15 0x2555551576c12f4d116e3269aa0a8aa88506a2bd98b832a2b698a64af77318a64b0eae63cbcacf3faf82ecaf335426099268b0c4d88b61a4c5ed5fc1a8269585d1a8e8e10264a6cc315e43941518bd2149551c932aaa290a9ca9d86c11865599e62b3427ea92856aa08afac2815562e1931730cb54a8b75eaee871b0bd505824d9a219ebb186585a2bca834757c57cc33158230cb545d675dd0e37630c350582c0976668d15e54137e8e1be61d9d6d4f67ecb))))
(br 103
(br 104 (k 6 13 0x559414acc4af2a3a362ad0ca89c56d578ab14ab922ca32fcc954c0c0abbcd0c44916a981ad457d8b95a3691996564cb324b9a885cc6ccb44ef222c8328c81aaededf) (br 100 (k 5 8 0x146a3c4cbb32c40e8224cbb26dbe8bc6c5dae48f) (br 92 (k 6 11 0x17640d264d823dbe5a94f0352d5689d1c55936579036f8de538932ec6d5a9438b97b1b0bb316065a97ac3) (br 72 (k 5 7 0xaf236bb2d4cd43c5d92f50e062ae2609a6913e8ea92366a8df2d54133f875b55351) (br 68 (k 5 11 0x46c8f13eab20637ca70bba09be8ba94a3af48ba36363366e071528e7032344db7d56a9) (k 7 15 0xa535443ccd24ce4628ab5796a6aa1e5916a4d9a42a8ab898ab628cb2468b1565dabd7558e7a48cbb11348d5ebaac73dcf8bb4accb1f82c6a1e1d6a8b96350e8250dbf3d1269197a52a82c58d92350ccb44ca1a8aa48a7b0ad29b923ababf1bbc8a48e244ccbc3e2481996958fc6a93d6d67c27adb1ba8866ad457936df1be81d048199689d3e8ea908f4dcd51a56a5791b5d881a2d2b26ca79be50aed5279))))))
(br 98
(br 163
(br 100 (k 5 7 0xc38daec61c0cc4ac29c88f4e4b9a687faf97adf) (k 6 15 0x8d972bb27230d730310253572b52721bd72cd13e5eb7c2d5415597a0df5eabe55d14b946ca52066fb55610d863534ab17ebd9c88b24d1327aa45c8bb44cdb32f0632ebe53cb529cb728246ce556c1))
(br 183 (k 6 13 0x22444b055918691a26334c16d8ee81ae489a4650559144a5b689ea91be8195257b245a5766698914353e068da478713d522e2a9226725c45a99a6aa05415c9692e4a94e58212abb2bd933d) (br 188 (k 7 15 0x335715055104f38ada6e4bd9e838c6d732f50a3eaa5694e55917a605512f552791768790f0e4591e5035a9be66a04b0a72c4989a8a246a94a5c86ab6a44819035a852cf59a46d761a88dec589357765ba72a1) (br 193 (k 7 15 0xc8b4eb946c40e9e95a86d5192505698ddb44bf2b612d2cc9935508de27725e90a50572b49619c8b93c8b52a4cd408a096b1b1cc812ad37102b94488b96aa0aa5b95a440a82b94e5421b6b91e4a96253960840aa461abd933d) (br 198 (k 6 9 0x3545cd3475152ab5c457d92b4e448ddb461d6d54b32b497264d849c8c1448a0c6cc35c89bac38914ea0954cb94e97549631e4af2a5933d) (br 203 (k 6 14 0x1428956418d1b4ad76899866da06b92d2b8b0eaaac25c6daa909f6f95257a06c910348cc097b892beb1ee5375a552625694dd12cc8afae2a99c842aa53960854c6c812f4db30d7243c5de95933d) (br 208 (k 6 12 0xd4ada514b6e267a5477246d37b4aa5594e42d2a94e6369ba2491322696da2831b226970bbb8adab4a04c32f67ab921e2e6a2c9) (k 8 15 0x60a2caf1f4c31125ca7254ad50f152df19a6f903335522b29caaccb6090364a9c6494f68d416547553571278a0a5ab9282a68a31b586da5b939312b4a72a9102dca82b93267abb1434ad550dfa5d870e2e4c95b84b732b9586da4e440f0eb4ada9c94ea91b649986b93267bbf1957057f5b552cc9716e4b6d0572ac8df2bcbb64ed4284ab4dd121dd875b413d812f56dc4cf4b091b9eee4a69565eda552336b3a04c30cce54ce9ab7157cab40b72a0d45722a4c12e5719c94d21ca92bc57cf593ab))))))))
(br 158
(br 73 (k 5 10 0x15265b042a5825fc0cdf2368ba866b8ab508c3284d75c8c36088dc5d920d5bebb) (br 68 (k 6 13 0x519564ad8665b04c914ab91894e6865c561aa9ae399029b824c6c812ad425549ba54856084a97b1b194816485290a5ab9264a734335d72bb) (br 63 (k 6 12 0x8d8cea914279152a4d041034335ca15aae4c93042868260a2d17146df1235552b0d4919ad762ed4655847b35b62a5962fc9cae606a7) (br 58 (k 5 7 0xbb11e50986284d75dae41aeb91257666a04b4b12a4a72c1) (br 53 (k 4 6 0x61a27691374917660ce437d1730d76c9) (br 48 (k 6 12 0xa927220c9b50cd728552bb0a1549c45d9e4136a7a188e47a042a49b205765bae414a6a97343554a15d9aec9) (k 7 15 0x5923c5e9566a9865ba84792046f99a57ae4254652959a6fb242acc65b8a354996c10b0e245a94f7951e8640c8dde434a87475a6aa22dae0c39fa1f1b4dcab508a94084a9426baa5494e5820a754a2e369b64f92e618b540d0c5ab1a51a84d75c845d418d9aa5cd0c45d418da6e6ad54a697a8ba8592bb)))))))
(br 93 (br 183 (k 7 14 0xa4aa4b914d2f49535595a196ebdabf8d15f5343b8da6e52537329565ca24b4a929c88136d72751b68da46186ab57d73790f2ac91b2ac46d2a42b051208e46a93432845ab5d52524db2a50311cb8a82aca845a986d75c86b1be352854d206a5d7d9351) (br 188 (k 6 9 0x11b236ab292a2957511832ae0616a811de366da4610343284d71be5a8d4ceaeb6da8ae4356062ae3691853c6cdf40ea2a9) (br 193 (k 6 11 0x6baa4b917bc2b2a67561ba8ca4a89b6ae342d6369b937329565ca245c88d609d4ba8c32a452952df504b58d956204a52c3755c818686aa8d6df0a9a18d6a713654ad5ab51) (br 198 (k 6 10 0x2866baa4c116b8d8a955a84234a955945194c6b917a31a9a392eaca8ab4aa246a9425c9d4619be29cdf30e8622c6a324d66554f22d41509af51) (k 7 15 0xa92acb9155655756d6361dafa9b8ca305561431b5869a1aeab18d4d5ca245a5123ca929c94d57ca4a734335d721729ced542750491aac1a4ab229d61214ab23655ab2a1448a0a2d4f2d4df50ca116ad75485c772b0adaaca9343159a18d4a0ab2a106ae55415a986d75c8a730c95ac6a5a075f236b08a76ad359351))))) (k 6 11 0x304814dc652e42bd725085be547f609d428c8510aa98196a32dbe60af4514b9669be46d515854581d3461d7c2e59a1fcb760942ab))))))))
(br 162
(br 108 (k 7 14 0x13f576c6b9c2d4340d2327e9ca348995d91943b5abe48d3927ea630d5340d138b9238593940d23a694d42f12bd0fa4a82de16a8af3635fd4723739528a3c6d6b42cba51d39349475fcd727cbb4e57a216d727c46ec6bb2365e99f4717689dfd0341) (br 104 (k 5 9 0x2f46555f2f4dfa3a1eb10b3c0e8e4fa8687b3c669bf1f) (br 96 (k 6 9 0x42d4748ca9913a38d785cd4ca8ba85a6a2ae8e54e3f411b691a2657b542c31b48d628f94e858af30e7abd) (br 92 (k 6 11 0xd54d5412c49aa8e810bd33cc329e8ea8a7b03123a39435d94d50672df23ea3c3c36c4693a9f1a4a9a6afa28eb0a72b13166acd) (br 72 (k 6 11 0x91d368ea8a3e8b8df85ac424b475e5628fa16bd21e10f8199a5d9beb1a38df54e3e85cd4589865460644dbf41) (br 64 (k 4 6 0x8d986bb1514f606a943cdf) (br 60 (k 4 8 0x2c45e5592d6b1a3aa29ec0c19f032ee8f0f) (k 7 15 0x18a8f9ae4d95f4129aa0d752529cc30c529c294c333cc5458c335efab3ac68e1aea39ab41a88a3b55899ec0c40cbba3c3ca1a2661b7ca6885a0667d1d231aea3a7291a2f4d5f56223454d13a391b54e3e35d4785ac66acd))))))))
(br 137
(br 108 (k 5 10 0x51d1710a60d044e6fa51d39a0c941af3da091a91a17755b48ba1635d39a0d752d) (k 8 15 0x4cc2c66aaed1c2e56261cf428e9c9aea99ea66a8b1427d568d952cf17e679ae1ed8b46cab26d5e9d266117355353d26e8ea326aac85597b3545d41999475752d628c95b57d48d2da896d2e67a1573328e16c10a5549a224b4742d235f56219e58adf4728e8dcf50b28eb0a7ab68b6d869f339a91733d3342d92cd2162e4535629113e6aaa483b893d283514cca0a7a6ac2d924f672df27a50e9e33d63236c5ad6af40cc1a3aa30f))
(br 102
(br 154 (k 6 13 0x4cd171721835d4e54da98b8ccc5c6677917199d1ec2344c1147b0a7a65579aea9ab8916de48e6e97d3c59cd79eaf255d4f54e66324d75e61654d338fdb44fd538597199a3f59) (k 7 15 0x12511e4e88ba955220cbb308a5388d92364ea945d44a4a4889127d254e5a2315255c85db6489244d12e52534830caf2ed4ad931489244b93ad3411762d353db182e58b4d4b69e5352db694d35efa4b6b22074f12f9991785a075992ac496903a6ab22148db05592369be55a51468f4a9894e497a2ebbd34d753d6d29a9ccf442f2b2d6954a4cd1b40e4ac9))
(br 107 (br 135 (k 3 4 0x1439ea3f35) (k 7 15 0x2a4b1a69876311757e6a22f35c4afa075caabf35b6ac649535ac88babf354b53d5890b46d922dcaf27c8f2157a6ab041f48b30d41a3845d04c31762ed62608bb36d734f0b9a7e0491a9e8bdb67a50d4f51d23496a22f52d30448e9ebb99c0c5c99242e8242d1b5de9a4bca0a7e97d36da0b92050aae93ad2a9446c9b2ecb1a08a5a6993750a52e69a64b167a969034ce4ad9)) (br 97 (k 7 13 0x1a281ae4a3aa3614dd531825da86db32c81b26c3aaf230c154e6b332462ecc951e064953560a1f592668faa6b0899aeccf47d0facdb457a3e9185ed748dd352d6c8a6d1c2be8f2d4f6061b281d1e1e5d48d564bd4f52d13d64e158363) (br 92 (br 177 (k 4 6 0x575415b52d53487a9b59) (br 182 (k 4 6 0x23c852956747c42e6a8f94b59) (br 187 (k 4 8 0x628c5559473653703147325be6cc2cdb46d0f) (k 7 15 0x5dccc8328c9b50c5dc8ca8a8f0331aa3b050f1615d4c19aab2978acd753d161a38bb99a7b3527a6cc5c9ed060627aa6aed6b918356e264aff7561c9aa7b3f544c13661643db74f1175066651a869185dccd514f6062eb355644d576a3b55828d9036ca1f8b13d49616aca4626aa9a2ea0cccaed1d3d81a3640d1b879b381)))) (k 5 12 0x6aab2aeae2354c19e8d533cc13266a26ab0a73474f69a51e828bc0cd909b5cd353549d5d94723))))))))
(br 146
(br 140
(br 129
(br 108 (k 6 12 0x2c25cb2a4894b3b040df56b2967651646bd0d4a0459525392f6764e62ec90d19dd348ba269fa762c46d344bd9c93953d92615493443e922c9c6d04665a15057534551a28c1345731d) (br 153 (k 6 10 0x3352d9ddc42737d9db24d512d2aeadce677651926b93bb8a1f591395167753053ac4c92455d6059a0c9cdcecbd2ad0f608baced4f44e7335) (br 103 (k 5 10 0xc5adaf29ed1569113a0a3aa4a7b512a659cc5adaa29ece42c5799aa769eaa2cd1459da372d) (br 158 (k 5 9 0x8ea9b5120432a759a8c529e3a275aa5eb04a2a4651676a6a6ab118d46d8341) (br 168 (k 4 8 0x56545525391711b5393056253d046b98b1d) (k 7 15 0x27e87d3d3b51541477167d13f4e676a2a3a6b2728da8b6713760a5a54e721929120581264a299ab12b26db06b62c4c1d089c99a96ced45cb9713046d5771a4b53fc193928a66ac499306f21925dd6edec5))))))
(br 109 (k 6 8 0x2ed0b44c2b5726199a35d4628c9c97e91d15771b18a588adac4c56685159ab124d1b518a7d6d770f) (br 139 (k 4 6 0x13b54c618df3662685cb53f) (br 104 (k 6 9 0x46c4e6369fa66d90899273385a36df2370f085b36363351d6f8ad30d39475b228aa9b0ccb46e1e6b1b2879414ee3637e46364a5476168f) (k 7 15 0x1972935c2edbe6cced530d744d824ecbb272b78a0ce5935bea71b186a2aa7334b499a8a9cd744e6368ecfdb24cd1b4b55d0c33267651d7199cfdbe44d532266bc6e1ebd11b60a1e51c9c99b334fc65c3d3f35)))))
(k 8 14 0x4ad4b27661a26919b26dce45153933652648c36c89caed2942cc92e4246929493f45e8260b657a265490c3a498a4f440d454995a2ed922f39062b0489264a1958c38bca51611360ca4cd18266c2ccf1412ce9fd454619ab761a16d9688858ab2858ac10c542d825fad49497e64aedb71b0b946d456d85caf5921825b98a4d992db27c6499b1394889ca4cf689b30f0b9c59515dabe08a9a97ac507d3157255a8a50aec5ab3e72545414e44899acf315922929c8bc8c71b136b95168260d7c7119917e6486a7f408b927b1bd684dc6cb936864b4291ad71b25f6f2bf45a4d44333514088d97351d697a9cb15b215e5f89932547512d46792e5f986d95eca7235a303))
(br 148
(br 142 (br 135 (k 6 12 0x4fcbd30c67986d10faa38b726c935a916688b726ca9334b5344c59d95bb1b6c66ace6f97a688a93049316ec3345b71b1b217268ad5b713) (br 111 (k 7 15 0x2568b9a2186c1644d15067ed91aa6296a4acc36c99a2a513336378114795865d8c9328cc35053b46e7f6908324c5aa8e16618c1334d1a18c39dd5c24d52899a250c9330c3448b2a61661a76a39fd445061651e764f5478d89eaee862a49f345265672658d4332cd1519172f58689d1485a36c7b0a21666d0d1ba48c7992acc2cc34ee7e3358326f1346e2f2d0a1c6e2e46da339) (k 8 14 0x4f51b6c21581408db4f6824e6c25b4b7506a2a9058e8a9ccf4a336d5154a84a8a72c910b6d97a4ecc0a8b2b5246da933fa08ab9fcbf2929fd0499ca8bd2fd2b538af2f44796edb619434e49c8e6a1afca1a7edb13f4e68661cf62e1ab512a5454e4a742da2c11b6346e25d95e8ba922252b193172aa3a96aa294d85b44216c7d0d47b7afedb8d85ab4430d8268aa31b9f91b45cd19cb345793b61a922ecc38b9410a92ed3da09872b282bd17e30e7a66c5ca28ea44ccd5ab46361a30b50cc317a2d5523362e2fd49a09a31b9f8c322d3b46ca0a9e4fa86689873f45e72d9))) (br 135 (k 7 14 0x2e67eae9ae66ccc336673526651936bd13f9dd6c19a9eced8258851676b1b05535e8669b33b68b0c1ad1f3159a266a96b93626eb6cb0a2b059aae8a298acd548b11aec15e8cd162c322ccb68c6c53cc329edf3355d9a8cf36467a8ccb68c4c51535589a217289d3c24dae43a2c58912c33458251c619173b56d76db) (br 141 (k 7 11 0xb3a7a89b04c90c923582cd0d7a29aa304c91729eaec2ee66d79a8a3d14c9141a2b5c51d67a2cee7ea90df44d52ae9355765a187534fdb230c56d149e962d744d82bd0c141986535b20b141d153566ae230b5d355353a8cd227454d4d556992d102b5af5d15ab9344518b62ee8ac3608a0b5c64c4d524d45895153977453159adb) (br 111 (k 7 14 0x22666d74324a917a61aed4722ca1a269f9a8a3354932accb689134ce2e32d43a4cb49aa928b89d997632ed4799d14354cd515a3511465ea6a28e66a186aa6a62992b918acd85862b35962f48b4ed873f) (br 150 (k 6 15 0xc335c9b4ed0b1a3130db609a2286899b6c115760b245d1a5711526dac4d19a90a132d1304bb151549a2a4a6ab1a289a9d4b15458acd) (k 5 9 0x185334d709f2f5a96b91350ec644e8f45182c528b65))))))
(br 150
(br 140
(br 108 (k 6 10 0xbd6f89360e2eae9a30b2761af1728cd1b2ccca38d19d85da7ea53262e22f652f4c999b0ca2ae2266c38babb1314d515a31b) (br 129 (br 154 (k 7 12 0x29cc3152d8b42588af609f4669654329e272b1306b63074250f2e15266ac4c1bc88e9835b43edec52868d94f9d86a9733b46d43adb3c4ed9b6b89de6d9233cbbad69fa8b3b87b524ed43526e3331168795b3554f9d9ae1625ce4581304a6dc59a22d5d236c3162b8a9db747) (k 8 15 0x2be60ac451d5ecf266bb1ae629aa5455b18a5dcdc67aa31b0d5add8677710a52545c9ae6db5545a3860b567b8905ce656f4de9e4f5ae163672ec58932c4a8cdb4f68a2376b176db0db8dd1c51e6e8db24208bb5cb5436dab4526e8d8d1a2a96776516fc19aaa29452ae6635545bdab62ecab1326f9162c76a68b54a72cb610d1bfb16afac2998bbb3868d1e7f4518a31473b8cde775918a6899e5fd3761ea2514295524e99ab12a26106fa9eb1a29ab910c32f5627128a51722910df5ae76b1ab26adc45797a589862c59a6ab468f4d0fa324d6b394d5156f28a6acfd8a0dab1604813067a4f53b2ceb8d6d9e564bd276c9354b8d96671728a54491152813058a50ca8a8eb928eab1534522ed55d85cd44c91925ca4428eb69db459f1d)) (k 8 15 0x999475fe8a6193322cc36ba273526aa2d242c58689a764ed76db3446d8c335d3b8d91d65a261726ba5f331759ac6c61899d666b3b116db5d8aea925eccc9a9a31330ca39754f6771b57c3c21644b25825289fc2c2ae6b3326aaeb2d134f90b50c64ccc8da66899973554854ccd1ba490b1565ca6f3f1925caec8fc3ca6ae29d90b9ac6db61730b36c67a3ec344c9a993338b90b274a689cd354a2aac42c54b7121643d3905425295624e49cac53b352162953ab8962992171d68b3415ec10c16195e89ac4899962c546a91528b10ba192699933899969f9a840cd499ae84fa6b0b50c85ccc8eb2cc39f861a045c986a4952b113561a168ea26c15e89322c9da2666c2d1b19a8fb2da2192c31cd3d4cccb13b336c649a670b13daba6e99c4e2edf)))
(br 108 (br 168 (k 5 9 0x5bd5525f450b3a9aa58d97244c52b0e8ad12925da7c5d9132a4d18d8cd3451330d732b) (br 156 (k 4 7 0x52c6cc34dd171a25ad253f) (br 172 (k 5 10 0x9309395aec9b60c1736385a0c68a8d1330c18285d169323) (k 6 15 0x4dc61dbd32a6dc48d85ba94bf2d61661b445ab048b84ec7551a2661936b56145254689a94c55c8adcac5ad25178d8c34ac47d5b85a5661cfcd1a2d0495a36899464ae9369)))) (k 8 14 0x62adea8a1caf30d131479597a6da2e26b0ba4c6c50ca9545770311b4dd6f2658230537a38c154852b16a245cab1cd370a76d98a4fa2eb92a2544c55caa576585515059e19a619beb92ae3f3915b33ec240ea2608814dcd563412295295358d9726ad44237516352a6ab044aa6a6ad869228cdb0b946e16a3a3ea8b7c6aa3ec11515d9512e59f03a0b2495a6a187431b68f1ae92ac91b4de72a08ab12b57947a19be5a851d1cad54c0c244fe525514e5526f8a950d515aa6b1b172a4ab29cc3d9e2a29c912cd37e3e1ab491925cb1e9aa5646e92b0ab2a0b7c55ab25cb3616d1)))
(br 154
(br 140 (br 129 (br 96 (k 7 12 0x1f55d1ad1d4e5432ba9ca3a2e51db2b144757f35eae55ed230d6937e1e8d8d7aecf429cdfb4a7eab864b3513ae858abb139cd1c55e7613f30f36a7cecbd6b89d9ab9b64829eeab4cecbd879132f53ba393b2f489aad532e67333) (br 102 (k 6 10 0x1d4c254d84a526638b24266b89d471174ad5c95b4cd929130e9f8ad90f35e7b57133a1af262a9cb0db6ea53d13cc90f4ccbf98b5b13b536f23e9ae62957b0d1e8ab1) (k 7 15 0x478db5ca365dac43557540869316c235d135893356e72a93244cd62bc98a15b2ae4453e8eada6662c4cdb9ca4435cbf44e665e6b662899c4e8e9d13325cc5236bb1579d8cf45a7562c0a8243d3b1e5023149d1ae22cbf5659e37e6627687b7d8a43c7d22d5914d76b14890f0a32c5ae9ca1f331222ed62a0d6c0abc8b14d733cbb589133c92a5194f505b74754d142b4c94e8c9506735d))) (k 8 14 0x1391474e666b5cecc31535d0bf59d525e94129cc36d973450d52f68a9e9452c458a8a49b6d3d619721d46dcec58a7abd6b9331aec54f626c1276a18a3b0666ae94742d430c3a3cce8a246658a2af586b11962f49d61a3abf060af586adade30e67670b9316b6b28cb99c4e72176a3d149b2e458982304c94ab0d3d1393259e99a7b138db7c89865ac3395c4c999a6e162228a22eaf234a3a62ce68a28699c2cc39f858ccc99aaccb26cdf1366598aa714e4f586db04ce72b154a2c2753d575923248d515829514e51d628fa16d18db3419f3b15e6b95d3459b1b519134ed654f5360bd6f9734516268ce411f9d9169737d2a5eb046088dc7d3368b35861aec11335353a8db3596514b9145678ea5157b3332cab899a7f4526769acaea2767a66cec254a35d68a66c6d7619b1f2a4933153d0c39daedb70f)) (k 8 15 0x6f987511518db0433d178db35030c528e0621ea75d8a336ca3a7f035a881aecb52f5865862e2e456d7662c0d176099a18a669b77930cc145e3618b6529cbb51d513051f23e60aa5be1b65e98a61a2f1b091ba8a8a44da66ae5933922e6f89e89ed5e1642d3db498a27aa92e569a88c4d6c62da551a2c6c8daa28fce58246d391518da72c1648cf5445a4df565492e457972a99e93d2ab515db04a899ec981d045256154616a2a7246d3f47c5d6370b6f91b515594e51f66861b3ca1c7e1ed1))
(br 140
(br 129
(br 142 (k 7 12 0x2ed450d5a8a8ac528a6892264b3c316a25468ad90b94eea22e5023055155862b057118a5dd45aa199a1a269dd468b3d2a21aa89d467a544ba94b3b6c951a2d04514ab51d76628c529ccd5167a28f454f5b33f2826a985525415668a355459ec8c2147513d549b23ca94c55c8c55d6c22ecbab64c54f68b39) (br 166 (k 8 15 0x2d2a2d1cb0a8b6535edf91e6fb4e5faaf510c52eea2295b21bf51ada8a226acd4489ab345574d9a3cdca2c5ca8951574d99bd04586a251551a39519bcfc6c93761ea2a0cf4a2ab255e9e6c9573357530f512a26895b8bd16762a3455d55d36682147513667b232a2ba98a282a3abf635dca399e62aa33b44e3618b3b53d562b73b5dd6327b4fa99139b9751766c98b5b34262d942f26caf453aa585136df58913388b144cdb68d1e8b39) (br 174 (k 6 12 0x36d236884cd1702a898365139b2dc45b54f9cb245d97b99a7e9e86daf747525454f647591914e52260ae2b0c5c4cdae28ec69af3346c6c9b7398986dcdeb2344bd29c6ba72cf2ecb3b668b41) (br 178 (k 7 13 0x354bd60e0452a82c0983755a539117589a22469cb3ca7254c54890a17268ac54f50433cd521eb1688914aabd3a30cd52fcc5344b90b14a98a914e4856f8255494e5629d052ab56114d623d8e2912157644d1b4f5534cd3917558a7b232774726ecc8ceb196b8daf42f71e4cf32b3d05b345) (br 182 (k 6 12 0x9ca94a0a5499dd42e6a235cb960b546c5622c5a24e42e55251da24aa9458914619742e55268a044891b6caf6822c5515045494ad12e485625ab45) (br 186 (k 5 9 0x48c53cecc6ac61b2851d6e24ce734113b48d415494518aa9224d14e982d526e8ba8268d64c9) (k 8 15 0x1952e676b8abea9b55591ab411814a8d721d132e5aa604b162b0460ab299aa28bda4528c32952a62b6431562cd4e40a79e68e91ce46d27291aa5b1588d96896335d394ecb1a726bafc4ed5b9caa29ba67130bb4ec9da8ee2aeec0d6e7367176dba09475bd3d544a3a1e3477a2ed4151e7ea8ccc54541b1a7a999235d97963e8f37ac8ccac45797ed127691aaeac8b15857a59e82a915245cb95d85ec8d17d0b127928268a15ab45)))))))
(br 135 (k 7 13 0x54e3ea4ceca491b6da7f3d05e9a26aced53a2ccc64ae339276186c1366a6689b765165345515c561998cd9ca7b5d08d9873b50e7e2457a47c9dab6bb6dd34548bd65986899b668cbc688c3345b6a1a271d) (br 141 (k 8 15 0x1aec144c3046d4e67aae8a699aa53555d5485fa7a4f646bda2d246ca8a57513282b5a6661b657a66d4c51e8a515394f54d6b8bd625410a35cd5337d534d9dcfc898c31134fe83456c98213b4e63e58e160510e589a292a31a8d0b6c87558d359a2f4c9aeb449fa8a9e88f98ab9538fa45aba2734122dae2458648ca29926aaca9ca1691b5ca2cec6aae51360824471585714c97247da2123cc9a34558d348fa7aaeb259adb) (k 8 13 0x1a2a4a2e9fcec5e89db44a2a76bd51c8c28b17476465ea7e51676bb182506c656d3b68a2f1309dd162e5169232cab6888babaa4d170aba95d27a58d24aa27717344ea1459dc5d8a2042acd58ea733b28ab0b2ca89453545197a68ae4a696264b363e516770b9fb7c2e57648e9e2ee762e5565161665865c5e26515390bba2982bd618b1992c32ec97d3d0b22e4697b131174fd8689cf4176b144d0b8b89ca7a6bb0c8bc4d0b2ed7a44cc317abb4e45e9a347a0d15b210ab692a629629ed64d93259b33))))
(br 108
(br 141 (k 8 14 0x14b44cb6a761438f69d3ba1abf03145ad8b79ecac9ba9695cfca5a563167b1712b6898252d3d304d1cab0a286ca256d1257414f4c1cc9a5714a0a7e9ba5755c08d1304cd2bf4b217674f68b492569e98a595555152b4f69369036a445a94e61a84c12bea1d06062b745594c1a485ca44c15057a52cbf4f4cd30e2e0baadd4630cb78999aa52c6a6ab6a3d145199a89ad5a3391459da7a9c8df5ad394ee7e19c932a6564e4c52469ca9c548e65c93f539ae57d776b1525c8e6528f64993667b7c3898ab6b429cb0cba8ca3a94a6468b418192b5053f17e89a873b2ea5ace5a351) (br 135 (k 4 8 0x4e513061d455981a925e9a2b9) (br 129 (br 92 (k 6 12 0x5c4d13043298a5298228dbe182810c4591b5861d5a35128a5156531475a8da4294752d4bae2b6256983492be50c755b6fa58ccea2aa22a2d9ad73b1fe7e60d0468a82a89822c6a1244d15068b39) (br 162 (k 6 15 0x1a32f4ad3d065b884eef26fa9e4f0d483409522a4a52b5a3511712a6a3690a15d97e5a86ae28bf2d53223d5b490509a37945ec6344a1bace4ad913566f2b7aa341) (k 4 10 0xa5cbd5b55d4f45d475254322f41))) (k 6 9 0xa322ca2ced2b22eb7b0d371175c89bb44a2ced862a4a2a6ed1918add156f22cc34dca59169dc5e2739))))
(br 160 (k 7 13 0x10b0bf44d6b1b5149d9862eca95a54512b2e57751286a8cf4c2a8b0b0a9959b68bb1636c108d9a2df59ea2112c6a7aa8a171b60b248b9174fdbf3919e51d45192cf546729e82167a5caa4b52aa4ad39a18b48dad525552bb608a8a7691a725ab3da303) (br 104 (k 7 14 0x46d0343c4ad238da5e50c93304a981a1f51206878df43e9361564516066da7f3909dd447f57847cbd3b51851917515486f95ea51d672055d0e069199654ce5515a89596b510df5296aa2ce6364ed594bd3987b3c958cb36cc387c7c4eea25453f4de370b) (k 7 15 0x17edb30c6dc5c285762d4a96299e28c9eaa4b5b092216a71246ca191a2a8458d434f15fbca9f61a3975314a9266a303103538bb618c52d69e6157123689cf56f8ba3ec11828b99ecd036c0c46e7ea909f24cc526d6a61b6cbd5cc3c3062e3060651d1f2455130552df0dfa891b2366db558222e5499f1b6685dc6d6f2e4d533e06254a5878c52a2b298adf22e5394a6798a39c0e72c9))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, true)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2.main
