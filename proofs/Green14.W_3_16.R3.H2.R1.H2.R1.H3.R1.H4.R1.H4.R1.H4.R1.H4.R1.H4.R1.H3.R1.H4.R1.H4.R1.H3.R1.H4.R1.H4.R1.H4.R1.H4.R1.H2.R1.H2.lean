import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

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
    ClosedState 116 238 (0x4000080090000000000000000000000000000, 0x57c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x4080080000000000000000000000000000, 0x157c775000000000000000000000000000) ∧
    ClosedState 116 238 (0x80080400000000000000000000000000, 0x557c775000000000000000000000000000) ∧
    ClosedState 116 238 (0x80080000000000000000000000000000, 0x557c775400000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 93
(br 134
(br 149 (k 5 9 0xac992cd27e66c8417a5cacd3f9089fc865edf13fa899a4bd3fadc3d29) (br 133 (k 6 12 0x172b123e69c843254a91b345447947ee6698a566c9c28d7e599966b896b2cd7ab8336775748f0e30ebf48d8e6984eee6c2b2e64b2ca9afd3793c5432c90dce8e91a9edf) (br 145 (k 7 12 0x97ab25fab7454a4a7a929485996f7b9bd443546aafcbaaa2c5212d7bd8a09af594a4aca82c9ab9a715146ba962a2a5e59d4f6399a69cfc56e1256cc5a2858946cb53cd78a99b0f14643a5edf2829f967a8ade066d26f6b7d4c639a74553e3f2d) (br 173 (k 4 6 0x51465c54cd093d662a6694531e133b) (br 157 (br 148 (k 3 6 0x10a629a7154fccd) (k 7 15 0x107731365890b5306d5d6f6aba8d7e2344851ac9314bcab2448aa84b546a9094b58eaba7ea35984c51a51dcc589469b26ebf658b3539596bc556f25a2ae93d64abcc62a28c49d45518a6b32b53f8499b47166a6a4e34c6297f271a7215062b1f)) (k 4 5 0x13f43c27d66a6c7c3259715))))))
(br 107
(br 89 (k 7 15 0x4cd2b2f48c933304912c49b25cbd90b4c51849902a4a6a51ccccb34c5fc2d5a48ca329240ccd3f2d51a25e5f92fa4a6a90ccccb2670b6a84b94ec128499922ad32d7b091754ed5b4ce7e4fcd34ce4315) (k 7 13 0xa5194fa428ba8a9aa5aa7a1329c93d8c8793ea9471304851334454b1504da565fc6d09a99a6b545c8496a1e2629f92f1b4ad3334c4bb064214e2fc8c3e93d569aa9709722c87569965b94ec1849234f4c5246ada773f4cc99c862abd))
(br 98
(br 136 (k 6 13 0x5f9068f8db214d42b29eaa66b26cbf4fcac29a9ecb53f95b1c96a4e4b6664b58e1ac5d6f8af8aacc8ad6c4b58e59b2c2be426391531d670b) (br 138 (k 7 15 0x1334ecb3a7aada4e9d95725ebfaaf3b1c4c137ccb42c98ccea6b325aa9aa219d51bd91b42d335d465b34bfcc92d312acdd551b882fccb24c6d754b496a4551ae8cb2ce7ec70539e6b263a7e1e48ca7f234ce5e544999e67abd0acdd68e6095e2fe4e304af1973f1978323ebd31c5f9aa6095e9facc839d8649129eacc6095ebf47c64aaaa3cde6721) (br 144 (br 89 (k 5 10 0x25b330bf99b04cb0f20f3a52bbb964499aaf2d505830b27e9689fcad0b60c649fa5a9da7adf) (br 94 (k 4 5 0x1971b14b2b12e98a0c53a6f33) (br 99 (k 5 8 0x4b4ab947a6c6c3989741ced77151a6b2629b733dcad3f27a4c57ea7aee95a7f33) (br 54 (k 6 15 0x26e87a828ca7cb71194fd3e43a44b52bc4f922a525c2c9127317e9b99626cbf95a4c8309f8fa6f33) (k 6 13 0x4ad0b0bf859960af60a9abf13ecb8d88dd343597e53b06575321e858c109fa9b2e378321632e36183539598c8d97e2fe56930c18fa3635ccc3347952a6283))))) (k 4 7 0x5fa7a96c6d0f3044989320cbf48d8ecd))))
(br 101
(br 86
(k 5 9 0xaaaf250844ac48728d3d84af5112129390928dbeb3)
(br 94 (k 7 14 0x44de444d546f912b312766a72a10824d841a1ea526cb127c2daccca2ce3248c9e99a87922a5122b3508488b79f246c75ed0f44c245293e4d94e63a7e182a32dcb129ca51465b9664593e5294c46a6d3d3e88cab298992a389b9caab530ce3ecfd421365093d8c999596b2989b45094a8344c54849154253d9d85394a8926d3d8588fa253d8da561ae322243e8d69f20cb721695accb1216a726ccb21) (br 102 (k 7 12 0x14a4c94e498a52347d24c996988fa95032115547e9a06a891a66560a2a0fa53542b3c6c90921699473b9f93b9a92124e569f13e469624548b04d42284871994a284e622a85a852622aa12c50629a8da431542ca551909194a146646c7) (br 138 (k 6 12 0x28d3b0fa4491aae89da4771113991135d52acc5055546436b0a65232852353248852cb55d4f45d1f4852356216542c72321f532488b31b444a7cc7528a531e1721) (br 70 (k 5 9 0x4851124446c64982652e4609f4899089130622a5) (br 66 (k 4 10 0x1125ca728c93e3691640c8509) (br 62 (k 6 12 0x2c4911630944461457d12648db712368fa16794be42554c91e67227a96b1ca343cb8a5f2184982a5) (br 58 (k 4 6 0x464c110b4fe5a9e94309) (k 7 15 0x30a5e589212cc3ca46c727c8144810642249228926a9408190984553054ab9284089525191e54a5897321305099699431ca3848d52573f536433d05296250c258e29642318df599025d1664583296626a9502091699beb3304b98ca22449426d)))))))))
(br 94 (k 0 0 0x0) (br 95 (k 7 15 0x85a5a8daa688b1c1aab342c63c8e128dd24598c12cc4b582d50ab52b1d152d4cd29b2f998298ce97ccea62767b64d7b85931116c18dc8433643350c14ae4216693c853531d5b848c74ad935355b286369190b13b56d2346c91dc54ac75749dc862a2a64191553d9342d4646e46c74d48a9172121695b069f6689320d232cd5b19) (k 3 6 0x4849ecb5aab331cad)))))))
(br 99
(br 98
(br 89 (k 7 12 0x257274b412daccae4e41c6493a7f0d226167a3c2c46a5b134cd2202ba3c2d3bbf8cb4190baa9774ccc3aa260e4c60c9c93cfca3a66df95c8426c65936996344cde489217194a52222691bf865a468f15) (br 101 (k 7 14 0x49a9495264832f4b72849b14a5e922284b9498ea3f906226419269fa36a1a5a6755d1c5ed2d89927a191350e369f0df9691942d114f64e67d138d885d4d131ec49a26c127aa3cfe432b060c655147d0b9393b2a71320d238a92b42e4355256b5895a4e93858cd59d114be864851589a470f) (k 8 15 0x43d474f52d0a54fe568fc845f92241ae71548c9988cd6d6755d432fc8a97f472330f8d91b4cc52983212fe5613e5b92e5352d5294743e63210b5294b73389f218994a6ea294b52465a8dc55361725bc6d2b11f5b942263215c97e9b41c4c898ee8f84f8eb1b50d2b5f837e63210933395f1543cadae6a1a1e91c6d3622a5a93e5097a57a6ce64cd4347c90a4e6fcacf70b133b9926a1a1e08a99d32a88f260d1c4868e88ccc8a982486669f4b45ace6c9a670f89889a66a19834743e3623646e8a9f95993a5a46d2d89c650d099a64b7529331fcf64cd27609339fc8656ab)))
(br 88
(br 92 (k 4 9 0xa525411aa598aee4ba7e59c84216430d) (br 89 (k 6 10 0x2443a9214252d41aaa2ba9692b2195b54959230d094a45091c4a386a569ca34448f2242599c9214b46d37e5611a86b2cb737d22a5) (br 95 (k 6 13 0x455214ac8a9829ca5a20d7344e369da864b53946e4695b2c04cd1c2b14e2b134cd16578d621a910851c4c15296a86a7d270b2624c91350d2b86982ab) (br 80 (k 5 12 0x2724e48921e9cc65298a9152949555612cb1dc68a131f4ac4e5194a4d18ac4c8aa130d) (br 74 (k 5 12 0xd5234b521226529425192445e8fb552330f8a8b6a7b1942489529aacb2130d) (br 101 (k 7 15 0x9ea5aa52da96a7b090d11952d2253d52c648fa62a0a5a9e8a52e86550453d3d585099c912a54a4fb15232850598c8ca3e9128d0369f521464d18aa461152cc650906b4993e5b9954a164899ad7950d1f22b6544b34469154252b3e89f21cab235314488948ccabd09dd65294262a4852d43e629f90f4c6464a6570d) (k 3 6 0x13e934ac8334cab)))))))
(br 133
(br 63
(k 5 9 0x1a31f4ac157156ec4c4d9a6b919344cd34f93644c5e93268b4d5660972cb)
(br 58
(k 7 14 0x37cdd12d5f9472743c59942b38b31753d28c6097a50b245197a50a25296e8c94a5396885f982994e52965c544f59668c241493ea8c9316a52ace262f5724f48d68c8496851c9d6737e8a28cd5614a3a8b7724f31908cc95e99262c94a62b0d)
(br 68
(br 135 (k 4 11 0x51a86509825eab26a99acb374b9) (br 149 (k 4 9 0x1965c96660c84df5ec59c9d33) (k 7 15 0x28c932bc2fd464d942295966895e91090a8c915fa3e8985192293afd4347e1a68dfc346264d8916596432d4ab30a332c9b2bea4a66915f95e2947d59d54b9143126cd434a52f57e4a936509a2292bd37451b34a5555965ca7c2f4950d686a6289a86a35fa3e22a96a36bf4d8bf509a25c9a614aa31c4991f49530566c9)))
(br 48
(br 53 (br 92 (k 0 0 0x0) (br 89 (k 4 6 0x528fa6e92a911ba608fac9) (br 87 (k 2 3 0xbf2549b) (br 104 (k 4 9 0x24c9b22c21ea543515375963d9beab) (br 110 (k 4 12 0x1470948af4c125ca526d551463e936c94ad0f) (br 77 (k 0 0 0x0) (k 5 15 0x10f2459698a2aab324c12f42957e649825ea7c9728665a8d134345e98295))))))) (k 6 11 0x6ea1a57a6c95a1e60b2c909ba86ae45a8ca388fa4d8cd2d50d4f8964f44b3567295afc958a51f4dd2d522b3))
(br 43
(k 6 15 0x1534ed3350d7e8992ea322cd311359d46a1acc28e7287b2c1435296a3e94251afd1326c50d323d982b3488659672149e56338cb2be1e93)
(br 38
(br 53 (br 89 (k 3 4 0x28ccb304d5) (br 101 (k 4 6 0x2b34755451ce50f0bd36b169f) (br 104 (k 2 2 0x2acaf) (br 74 (k 0 0 0x0) (br 137 (k 0 0 0x0) (k 5 15 0x59caf46ea649a76ada56a18a1a8c93294ab6eafca12866ea6d1f2e6a19a70d)))))) (k 6 9 0x15e9b12a8694677182cb28e50d335253e28caf259152d44b3567250e56bf0a53047d2d4dd48a56b3))
(br 33 (k 6 11 0x14351916bf44c9b1aa6fb446894a6aacc4f97e44d4659b2c96a4260ae42bd36658a896a4da449f5f97232d4355d6693) (br 28 (k 6 13 0xee59936b8a44b91295f9825ca7c2457e659673924293cad0f06ea66a1a8d7e2fcbd4d8bf5092a51c9f4e50f658a5688c135566305726b) (br 23 (k 6 11 0x99a26ab2bc65a76b3a664368689a8c5788da8d7e5ca6c5195ed3139519826aacc89a1a57982305965449ca67154a4a1a669f4ad7e5c97b4cd6693) (k 8 15 0x10f4846e99659c245c9330d2128ca1b291ba196a517c7b56c973753e164679ca56335933d0d189851ea68da4ea35cd3313284a524fa72935f891284672eaab122bd304996591332c6b4e460b25661dc95344af15346d2751ae699afc64a72b308c54369424292a5c90d94855b2c9b2cc59a66bf8a87d254b99e86c4d9723049f2e4d565884a2a94a7c48d544fd1c8aa62609ab394ad7e245662f4c111b22b5349d4646e8699afcd12bc4adba4a9aab32e4d625))))))))))
(br 138
(br 63
(k 5 9 0x26c8f906d3435230a3d9d0d4f5564d9a3130834f92a4d89f4e56e0cf1324cd356d1b55982cb)
(br 73
(k 6 15 0x489069cacd0f0b5254a1344bfad8b32fd2dbd92d19d3655c4c2448343d399189120c9f4e547a9ab6cb0a348d735fa3e27d3951e2627aa8acaaeace94aaf1347d476e93951d971b1463452189cccd3)
(br 53
(k 6 12 0x27d474e45992a509a2658c9bc8c19493b51c33a5a6d62c4120d13131ba2dd965f9065588932d7326c113536ea8f1351c6c374955994634627331964da1a4f4751b485435a2d3)
(br 48
(k 6 10 0x44d1b2369b2acd134c1f5554f92287b2c64acc84a529c84c8ce9b89a661824ac4cb34cd4626c9547cd18d886b45a60b232a7a68ce5090a35e9ba5b96668ca59675)
(br 43 (k 6 13 0x949d4830eaab96ec94e4225ab47d474593951e762dcb34dc4c306263751944d664ed471ed7ea30dd2fd662ce27330a31ec835fa3e44da31b059a95a2d304ee8ebca6529424ea2cd06304d19ca1ecb) (br 38 (br 153 (k 4 7 0x1a26eacd1b44c5fa8cd3) (br 141 (k 4 5 0x28f1328ecb28ebf196559a71f) (br 145 (k 5 9 0x2ccd12fc87a72cb2f669d6c87ead971966890c64a731f) (k 6 15 0x2fd1287a2d872acc1a385e96ecb26c83344bf21c4c325391834789acc4b57b89ae71f041a6cab306275b06719619d374717e08b3aa64835990d5b47e275311356d968ca1a2150d2d5a2d3)))) (br 33 (k 6 10 0x2d5371346d1f2acd317b89ab68da6655afc116994a46d224838988b12cab99acc6097a488c1166f284a523449920d12cb) (br 153 (k 4 7 0xd55995666b4459912dd0b559a268d956bf) (k 7 15 0x112978b39d957132266889b5f869d550f4e5972317e1781d59323555392273b5995610e4a97e558be3648d1b658cb69d6c598c94e5290d120d0f61d16339828989913ad8adce4c918289a98cb345a644cb3b2cd12fe3747029afcb70459d5326a96eb3112cb8995603aa6592b3166c9d553932e462429cb2d0d21a5ab45a632cab34e371f)))))))))
(br 143 (br 63 (k 4 7 0xcd22255982cb4349099686ae4dd) (br 58 (k 3 5 0x4cd3927b2746d21) (br 53 (k 4 7 0xcb34c8d9125e99b21227112770d) (k 7 15 0x2551e12911a69f20cb3a433924286de437483b8913a3a72394f52926693a362e49390aa54364232d9a8915665a1a6097e6e92759890c9ca39cc85335124d0d348a726495c6589b34c554cd44b2cb92ce424cd1388889c861a61)))) (k 5 11 0x444b32e4dd42432e120cb8da8a9f9becd2f6324261a424ff29))))))
(br 105
(br 138
(br 104 (br 102 (k 5 11 0x11b44c5ba0c4ed5346d9689a3e47a7c46c9750aaa8f91e284651e43d12c8335a1649ce48991f0f) (k 7 15 0x598599635d1d4ba2cc9a550e24a8ca3a96226984790a55895e599ae879b43c8db4d06d5b95d58a14499923c8479d4954e5099e8c91a4794a493a692943cdab53464f966c79134bef64bd3da98b790884a33654c53d515612635d534a227caf37d0728a36a1ecb2c2949c42d67ab7b784f912588a28518458ad70a23691919a9ac499abb3d4bc8fa6685c84cebd1624254a3690b0d)) (br 107 (k 6 12 0x56d330faac8fe58a3232a8cac4954bd3d9faf45b93348e7eb324c2f68e2c4759d9478994f41d3d99c84849594a5095e8b76494b0d) (br 131 (k 6 14 0x12fbda8b53145545415e451d1fa29468316ac926e5ace6a616ab58b645d4e6689acc2dd924a4c94e5673f1265590b2dd069c9928988c9d5392b2c9599392acc927264acd372119285ab70d) (br 134 (k 5 10 0x42494d540955195e894facc2423c9d4bd2849516e8959b250f) (k 7 15 0x23eaf987a393d99c844a562648a56095627c3e92a50a8c28cae32482b3dec8c94256519a39b44ad150f28a36a1f3f5e897d4c1ad4a2857a4aa8c15ea7451534f9b410c6b48d46a28db3f598b72ac264a54f90664aa6892a76b1aca3883449328caaa87a72b124c2acbd2cd87a3aa616747a78ab2f61e54d3b93c2c545754e587a3a3ea7c4e42cb)))))
(br 133
(br 134 (k 5 8 0x30aa6a9283a63210c9939bf4530a4dd274866252531516472d) (br 144 (br 102 (k 3 4 0x1070bda6a0ecb) (k 7 15 0x9ea9a1b70a96accb9107448e2689ae29acb41cd73391f1c4d796972bd06d4b566609075e97241c93689d429abd65a3223e58af60e2f5ae2f4c15c9f42f59616252ace0e689728d0b1658c2689ae5c9be4b8b39389749cb14257a951ae20eb335cd13a96249ad425d5d1d48cce566d5)) (k 7 11 0x5291a4a95acb0b12548b56b5cb541c878c92bcb30a549962b519691a3ecd84866c253943e32d10d784a326892a6ad244e636a28b35365a878b311b4f95a4f6720fea34f59287b2c2ccab12a42a5d622cece9eb5e12bd)))
(br 88 (br 134 (k 6 10 0x64e5a90acc2ab095268a66c8c54e8a9aa82b9c1c43ea643e464b4cd486275110a9386ac24cd4fd27a8d6c4ed5daa9ae87a7f29) (br 140 (k 6 15 0x46cd759e8f3f09128d7a4a939425aa56a8689acc17b792275550cb3658bd295aec11454fe8e9cade2f4d18da270717a4a94a56884a94bdc2852b2d8246d1383d95232723354516709a3d6c66a1f29) (k 8 14 0x60af423f5b5291f4b91f91b441846d5696e15a96ce4a8dc55565acc11a4e542ad5e9475c51f1d55512e5591646ab4836889cc7d472ad735ac419224ba7255ccd67071222ad2e2b454d5a9712ec12157a2b6ba9a82352e42ab5a23053e10aaa91aad4a96ad70cd44a12344bd254d52d66227c952958246e7e51d5544c5e94b3919a9c8ea41aaad1838a3c4d1f27b3b20e68ccc52a349513d89a1283b556634441ccebd5550f5c860af45ea544dad5af21))) (br 73 (k 5 11 0x2369cb342b63687a548b27c88ad419a9ec25a31f2525cc35210b5689215c9af33) (br 143 (k 8 15 0x94a7ad132ca4a7ad712ec08394f67266c851125a94c3419ad18492d49e1a24ebd24ea533642891ae4f8d13364288a1a43425d275e94b2115acd4490c60966568689966bc2521434fe4d044b449b32cd784a6a35cb92d49b25e424b52149e1a2b566570951e4cd225a2599ae2f4b541cb935cb39092149e224b52149e1a612124b52786927336422b666a66d135d211a31125a90c34fe6b12f4f61286a424b51b49c5e9825cc851275) (k 4 7 0x23687c6468c2551212cd21f0d))))))
(br 111
(br 101 (br 158 (k 6 13 0x19f6c5578aa8a456421d48942d2b36a12bd1265393932546a525a8ab141fcc984ab48592a509464494a4994e27d394ad62628d14ad5acd) (br 138 (k 7 14 0x53c486264854648566156a30da8398ab39f9a33b13b48853adf3b4f8bd305922ccd1262a7b12bd4fd379ca8f5315959ae621d6c830c11e58a318da3b953155a9c4d67163215e8bd2ada286c2c24483142c929d0f4e57a2c5a2244834e5672313951d3f5e8b12ada31b) (br 98 (k 6 12 0x13f5d459b052d13ecd14a27ca5608608c241a7ca55c89f5889fa7ca72957a4ad5344d672112b44cb390a5a66c3495a2711) (k 7 15 0x335092324b656adaa6a18b328d5b50d1b23721588b149d1c888c112a46ac4c92e642a49a22c4a344c2875d525274b61e9c993090a74650a44d0728d6284c857a12a4894709212d14ad5a06b235726694a5397b21149568f26494a3da4666cb61b0b13f43d8243d9a15ad12cc87af6128890942e1b29)))) (k 8 15 0xbd96c2c66a46568ad48d8242d2351899946cd46d56156c1498c94dc1c5895a2a6a744d23324ad16a9325649abe1650c5895b134ac5a9928695a57c2d3653c9b29d5b50d3b287334dc9496299a872b55b441930d85a52588bd21694c35235195660ae421246b5484a94ad6891322ad15a9192c50d4a572454a71ab1316b2b0d54b62b335e813e9cc4d238aa12bd226d5126b52b5192e582b32b68d8aba7695a7b2113e86c552d0a541cb744e428ac6d369185a9195391b29d364195f21242a2a5a93c3490a5a52ab72b2f616122a89837120d552b52d13b90a22a395b3303da1a9dc553f4890656c8c5652d4fe42484b108d4f8f69523ca72b5824cc4dc8522137215acad66c5))
(br 102
(br 101 (k 8 14 0x4e62aadd4c22e432b27295c8d432424862a4e48929cad2c52948d439fa8c27c86a4c838597b22e761070b4ecbdd4ee6455374f50b5191f31687270b13168e25ac54f6569c8a3cd4d12f52b2725e543a3ab69492130ac450ca16893990c2c27e8e56b16322e2ad2173984851ea6bd4e4a3a72d18ac6c3c92b27e6ec6c86c8e5221a935cd2350eb61a290a1b1356d43a3888cac6e8e65cd4e91b4460c861648d5b24291c2e2b0f) (k 8 14 0x56c6d0f1218d916bf29c2b60e4ad2606b24e668b117272425ec6c675f92e20e8b43d4f0b24e8791f90ace5e92750e1a0c54f50b49893b990da1c9c344bf3164296ccc68a4286c3e5648422e328fa42931074fda26eac4a392641a1e2b72b2fd078cb146897b158d84e6428accc628a4b14b190a2b1b232959a256a670f89aac9f835a1b0b10b4fa1a9329d7e4d491a1693c355a22a57a1684a4e87c353f46dbaa3))
(br 96 (br 89 (br 138 (br 159 (k 5 8 0x8b35cc50d52f60e29ea324cb16e98b3324e28c959198acb) (k 7 15 0x107324dd55d175324641c8f68d8b5fd7348ea62245557d2d60e6ed4e66972468591253d075ccbf44cd799a8c91a66af1ba8c98a65c9ca995f6712a6a98aa68d71cd7a1aa6b98aa6cccbd4b88920e6bccd469388d2f55f21)) (k 7 13 0x11f0a724e0e8f8b11ccb55f8936eccc28dba9995f0b32c8597a3545e91273058c1cd75ea5c41d2b5ece6669f89597b075788b1ec83c2cbf4ed2b44d1f2665792e935a8265495be669f9cc4f1562be169762c845349762996be97a84a3327)) (br 94 (k 7 15 0x10955b748590f44d4ea325451a26ad226a1a1e2431b43d2785ab6a89099492743c165224689143cfa325715549143d2aa320ebaa7c27e754a8c23ea9483912ab8a830a2b0f539278fb2c8984fc6c8b43d96d7) (k 7 15 0xdd51c554318a6bc6d330dd314b18da7288a13350a746cb123693898a32bca735e1617e44a3e58c4c1aaa78d66bccd275f95f0b29d1613e3baaa87b155612b4742c9347ca727e93a261f6171521e93b1597210ab22d39998ab87822d3999c86262430f658629972193865956c54a4314b9558a3b15969cc86372b))) (br 132 (k 7 15 0x29c45a4c4cd4e344bf49912af0454ad57a3ed1324dd2fc58a2ad78da6c374ad8d97e6baac2fca7689662ccbf9084d94e9b899cf566244673257ed14855f0b0af8a8dd35e66558dd35e363752185a8ccb) (k 7 15 0x62c2ca312b629725e936ab216979461569fa56c5908752724fb54a7324c5252839661d4b12557e6aab23744dafc3aa0eb3a9992bd18324e165596646e7a8990fb38ab2ce5244cb364b441268b26d5356d3b5995628e373f093459564cd512665fabca343d2785862a3eb326ca3a98b32ac9b28e7622c51f0e7935799192a35450f89c862ab5))))))))
  · exact (br 104
(br 111
(br 138
(br 137
(k 8 14 0x2baa9cf4b2d15350ad498174d369c29aa48c9127d0f4c8d5b195f42c4ee1462ac6d5648796266b4126e988a56266a1314dcf3795e9314cd449ba8a4f53155d234dd925153187c8455cb1d3d26c28498ff5753d4d9b94f5366a9894153d4d97ca42f6b72deb4a9aa0c2d5117aa6cd6a626b2f4a6c6354bd4d5310d3a0cbeb659d514c4b6ac72fab84d6b6b5a16830bd32616572166d24a9add69e5ed6d58d5134e6f39)
(br 145 (k 6 9 0x32d0b5ac63a8b195855110ba79969bc8424d4eb9a6e2f4a531cb565b3456aaa8791965a06698cbb0a432f) (br 133 (k 6 10 0x1532b70358d73126d1906266a6b1b2ca999ab1c1c58ca7b389ab349b54d3dad92126acd83cfc908cda3d3c484a5264c94a59727) (br 129 (k 6 13 0x17b1e536c5916558bd1264e8de3b94eb516a69b15b6505219e8a8ca5652954166cdc98a4a94aa70f26e5ed834d937629a659ae63169f2f) (br 101 (k 5 8 0x1fc931363f8ad294a72d52649d195992f49ea6db) (br 109 (br 147 (k 4 8 0x6496a5e95657893355675b0ab2bcb5326b69b) (br 135 (k 3 6 0x1195456669aa75b) (k 6 15 0x54ca9ad69b5cc2b4832457b58d554e49cb4eb6b31515d54d51555698b30ee59b4ef6d5849b4d35594a6a5faba98b8b36a3d6ee660d5babad6272abd6ec7372a6b5ac707))) (k 3 3 0x97d6c9090e9b)))))))
(br 133
(br 147 (k 5 11 0x830cd21d1136d2152953989319195b9fb2cb1ae6c997354d9352883ad86dd4e622c68364e7f2b) (br 129 (k 7 14 0x1314844c6535b2624c6b7472522d6628ecfd235cc505315364216b315dd4d8ea320a73356a48aaf1d14f3134e7e9289096aa791d3c4e5519892916b319f89cca5312baa8b5ab399b25448db494cd52d0c4e9525aa7216b3fc185acfeea358c715d4d89eb59e92517ca895e45a2457a9593151b3ae6b5a9f3148e421165e94aa72829fa86b731c9faad9b2b) (br 144 (k 7 15 0x4c60ed314a9c9695fea64e69a54c9cd355f98c4c24e9664996aaa52474cb5567b232a69ca823d857d7455528c3abf535ad6753cafdce6283af644f262fea7af68b91cac4995624e0ec5ace54c9364d361ad966246b32d2364d3195cfc8389b32c93b994f5bd57418b52bccb15e65af6a747) (k 8 13 0x16ab4cc53515b5d64a9a94aa6a3b4f2b6a795b41ec656d3141d63a985aa24a529f4d4c6272b14aad9ab5be0e98d0c6d9194d6c6a9d1cb1aa2c19a6575511ab3926a94a469588227ad6b254539358a94e551246c723b5723a94a569189eb59e831cb553ca79ec748ca87353165a91d27d6383a9e538cba1ca5232462ac6ba19072b66cfc26343053cc53f41e87390712e60eb9b4e3a14a5a9a7314d626226699ed4d09ba19a73f94a474b))))
(br 98
(br 109 (k 6 13 0x16a52a6cd31225aacc495294c62683a8e9ba5e1e46795a97211374bcf6989125283c93aa74b849ad5a70326e2b6a1ad4a54da5613a4456b5b2a294a33434ad6727) (br 105 (k 6 11 0x9f1dcb393a7e878d75b0d62950e8986b24e429b15b44d364749b2b4d74b2465991d326062531d326427b) (br 137 (k 6 11 0x61d450b34c656cdb1a5bd2964a6c2be3a93256274412a2794d89b224c735852a62cdaa69b39835a6cf6475632b52628b2b25763474ad59c0c25c6d224a54d92b26d670f) (k 7 15 0x4b94a21897174cd1b4a55396e63cac2944329c9731cb7959ec66d6c274b525687a6f213c89894b21274ba29cc7284ad35a6c4d8b6358f60d72944531496b6932561525acad2743cf24f545359032d5459790f5ac9ea52529514fcafac9aa54cac9ea8f5390acc29ea795ab627e87cac7b1ad454bc8e8a795a1f2159a962075b52d2723))))
(br 148
(br 78 (br 147 (k 5 9 0x36d4309a90a4dd6cad957376dacc2fb2c52d969b96723) (k 7 15 0x27b134bd3551c5d6b72b1436d93769a1e979632cd439594308d4d9a6a8a86b5082a1a57254d6273948c4b8da44d1287a474b0b1a8f5b59c4365a6ea794e2accba196620c85494b550cb395a473f1b634d1916b9913669a32911368c926ba14b50eaa32d6d4d5dd3f10e899b6b5137ada7ebbc9672548ab2bc43b1cb318f1336ea24fd9b03)) (br 73 (k 6 10 0x44cb534c475115ab6c3d892c4cab34d2ecd1225485babc6d90e47b4d6a2252366c0cc1a8658d5b699662d4b34de0691cfc1434dad5b6659662ce472720689a4721) (k 7 15 0x852341a639a56a18c62cd2b3da6c4b95eab6d84d92e50b6e262bc26da655d6c83dbc5743ad427da66db34236c666952234bd1b657ad4cd9c857ac645c0e962d4cd40ea2244ab26d7b103438f639ad4cb48cb39f9392f4b53361e40cb332cdb26f1352d2390a9c36d6a6695242a1e9084dea3132a34361c5599687d8c8b53a4e7f)))
(br 158 (br 73 (k 5 6 0x16b031378ea33392732716aa294b48e7e48e42a7) (br 68 (k 6 12 0x7b0f29f95e9b22d230f25aacc5aa42ab2a2af90a90b6c5a81fae6a3d351d3254ab290a10e55a9aa5264c9a0a229d) (br 63 (k 5 11 0x116398f64d96b03242ab242db143988f6cb25687a6a5363a8ca7527) (br 58 (k 6 10 0x2e2b92a49925e6163b3926aa692e8194591c6495a5e8ca6b1116987d042836f2a4d5a891332cab26edbaf93921ea2c752f48e862d70336c81a4265c8e3243e6aa7) (br 53 (k 5 13 0x143452225e8995c4bd32511a2a74a2d947948490a9aa0a228524f35242d5) (br 48 (k 5 8 0x234a514d95a4e5163b3926b11464356a24d93126339336862d4d5548d58ca6aa7) (k 7 15 0x2a63aa9d455948d11464a694d44d2f9ca8288a329ad6ca6a464ad35465231b691c9d03ade5c1f8cd5051152a6a428992ac266b6b319b3f48caa326ba568bc9f8d350e5e9a9038ca476f26a95a4e8cd1c43d398993f1cd2b20e869192b1ec5ba6c5e94a8b81854a6a5d1e5662d45d1e4b348459b2d56272b5215216da9c4d5966388312cad5995e22cb521e90b2cb336d4e57))))))) (k 6 15 0x5d49d5955d23aa1ce5513ca3290921358a566c0c9582a50ab0cad5390acc2cd4595a86cb29698a5ea9a4a326b352ca8d4e4248606db))))))
(br 129
(br 99
(br 95 (k 5 10 0x2e483129a1aaeb58a642cab33c94455332f0f24e483428cf1109b8598a5891349906d5) (br 137 (k 6 9 0xa39252dea2b125692856ad4a9988d54964255d43496a2c52764e48588925314cd4c8b53356e2ba9d2c4cd56ca431532274d30fea93155a0ff3b1274b5b9ab15) (br 149 (br 65 (k 5 10 0x15ba3ac4545263f8931fe7a232a8b54ad4456da3ab6c515149ab65468f29) (br 77 (k 4 7 0x5aca43596751d5f9090f0b2b6c5) (br 47 (k 3 6 0x6b3caa2ac93ab3) (k 6 15 0x338f697a4cab2b4d51aa5ba862521e67a979627116e58d6c97c943c8b65892e35ae6fe2e4b7179431ed2fa7acc3b12942c97db458a5297c9566470b6ab692b143caa30b2c42f126b6a4a475998653)))) (k 7 12 0x3daaec9ab493a46d527687a4f250933cadc35862d6cf64c54d9d931558b920d252164e4b59498ba31518594d3743092ab69b629254be2a58d3c15b475153d93a1e1374797a4613a54a8ab121c5ccf52fa190f50ca3cbe9e16e6acf46b22a871528a8ad4eac6b6b3))))
(br 102
(br 136 (k 7 13 0x55a17371ac92a5ea714f1d2d29289362b3e5acad47116d72828ca6e94a4aab925a29252d5572b655a8f459f9254bd21c29471579fca6ee24b2924aa2a7ec5256a39af0bb49ec8ea424ea4ab2a8a5894562a7aa5) (k 7 15 0x5794f291755956994cfc8cad2a50b25893752d3f4ec7b22dae24d1e476265f8892533f2a2a09a6a5a1adc22a85d0532545652f4c5b48506a293c2d72546b20d3489ae5754156cdd0f44ca8a832b4ec6996f3f151ada7f43949692e4bd566432508796e69c5547a0845add4b1579bae68997f15256a1cfe532f))
(br 105
(br 91 (k 6 9 0x4ecae44eb6b787723cd73fc5494a4c1fc7725e76294932d8b345ac44de7aa596620cb35885296249b5e430b) (br 136 (k 6 10 0x2d4a92148ea6e97a42486529d1866ba4c9c9ae6495ab10a9a28a935ed24f642c5139192b59b9af0b) (br 86 (k 6 15 0xb52e4914eca4b10691fc3fcbd923254a5e962b0a4624e6226edb2c6324e54d94c548aa5254a32c50b19b95e6b9670b) (k 6 11 0xc50b34c66ea1ca49c90659a1f1521610eb594a2a0972cd3f9cca49ca531542cc54285a90b2914a629931542cf725))))
(br 90
(br 91 (br 85 (k 4 7 0x1de1662a2a7922a8593c41) (k 7 15 0x1e53f2bc9722aad95b2b857c54fe26d212fe160699e8bd8a9e4bf5389ba6ca72fd130714d92e8994ec914e85cac95c3d628b091b15153ca7e1fc3aa2a4897ea714a2965664ac5165b0571fcbf27a9497eb6a9d166310b454f2578799f8575bcb6a2aa71630b459cc42d15314f2279ec224ea318a28a8bf29d1623a792b497ba91522a9496256a6c58a3d5e4744f2c67e93)) (br 106 (k 5 11 0xbf0bf1366b97e58cac5fc75259c893496430b12f4da4238a165495f2a68315) (br 86 (k 7 15 0x7f2acc915e1434d92955cfc8b2bd4e49d3a22c932acaf2ce168aa1c42d0e8a904166932acc962a2a4f08b5395e50d0b559664e8c9628c92ae2a7909735d3a11d94a4aa6879989474bd0c8d5383ccc58a22c6f29c494f6a6abe163162adb) (br 136 (k 7 15 0x5cca55b4f42c51e6293f9eab62cca72990b2aca73143d3d8ab29ce32b2264d8f2588750fc7b55858c2d4353d1c5f95629c9897e589b64c4db3d8e293a430b1951c4ab293ace411eb94961642ce21213dc2d4723d4e62c744fd3642d29458a725cc53d91ed71364b8c52c49d25db622c9b57966c9) (k 6 15 0x2c4c50b3279165f9632918b1514355c5fab290962baa3ca0924c38aaba94e16b78b127287916854fe5211ebd9929b2470b3162a22c62a528aa3ce229490a3cf725)))))
(br 78 (k 7 11 0x2cca711590a820f2b330c6194ebf2c6724e6869914d908c5a2c443c88ab250ead24e2fcb3115a8c4d2f4c85f96689a5e99a689143d454be86514a517a5894a8f1ec486168aa52999289ea2b39155494859c9528aca51956892a72bae34296737b2a492d145fa269b96697c8622af) (br 75 (k 6 14 0x22c315392c6fe97855b1626246866b0c52c6564ad26a1a0c4858a8aacc9b1628aa3ca893689891a1a9c13255b148d3c88223652438368ca3ab546b9865ba948d5885cab54ea9) (br 72 (k 6 11 0x11249a94c52b4d522a859252dd2f24a5ba5f1552897c5450e4a5696f0b5e9692843ca32618f652a3c89adcad6295f544a59b690c2cac9520f652a0c9390b15aaaf) (k 8 14 0xc510aa88a55882950a6d2b57b256a19fe162f653392a25ccb7858b721452993114958a494b75e8a514d28fbb5dd232de565fc2cb16ac848ca5217ea544c85a26ad9c8a5314ad929511399ba27210839ba267f43daa26c4d89341c4d6e314b797c54539264e5434bd11588b7214992c4eaca842adcb4c46ca4f4a3ac55124e8a2dc4e56e42e22b107521c934c94d5bc554a0a73fa649885d9794d2cca590a8a325622bd7f115458a2dcc914e8598a328c95362a5d0c98aa166290485898b262a629e48a8fe5c90b59a1d5a2568322c4750d1324291a2a58a6c2a8d22658a449260ea49c86160fd475cd62b31235895a6489f8fd66d70fe4492622452a2c755cc9358addaaa9))))))))
(br 135
(br 105
(br 98 (k 5 9 0x1b6558adacd4320d1e3892942cbc454c94a51e4a50b25) (br 138 (br 101 (k 4 7 0xa0d6d7f97a733b27713) (br 146 (k 4 8 0x1455755553d271695be82a2c8d3f16753) (br 91 (k 4 7 0x2b72f57c44cee25a5f3b48d53) (br 86 (k 5 15 0x54d1305798e3fcec8fadaceb19ae4a62691aa72f5ac588ff61) (k 4 7 0xb50ed375b5fc832b6b3))))) (k 7 13 0x15b22cdb1219da2691b2c4ec6d4854a5aadc4f942258d6458a92d4cd4e52144c459365e93f23658cd5689daa719545214e444d539cab53a2dd133d08f97a4e1ec6d0cb2b53ab34c456cd797a2676b18ad0ad32d3ab34c492a5e898989099a5795b612264729)))
(br 102 (k 7 11 0x50c97a429c95a1ee86244a75bc4c16f394be264789fce5259589fa56a5cf547a1b0c4e54a9fa4627e735389ecfc4c9b4fe26aa3cfd5b48d624ac8356d3b44d2394839d8c9ca0cc326a5bc4c4d68294c8e2acb0c5569294564a24f1529596db) (br 99 (k 7 15 0x232a8a423267244c4fd2b97a9689b2d239492392a741b506b194a4f5474ac2dd2f95d6c65d8d6609d598b3145064fb2e86a589f1434952fada42b34a6461525bace262424eb2d252d4ad558b713aad61ac4588e65ed6d2a5355449aaa34715a9a9ab4f8986ac4e9632c97ace4644d4b61c549792f4ad6625eb391956c5) (br 84 (k 5 9 0x8b23d235888b1cd4ecb22a10e8b25d4e62acc6596eab09918ad50876a9324ea9d6661956af) (k 7 15 0x35eb72b4bd0d55398a137135ce2ab316262a2ac32ac1aa3e912b38a962db166a99391965bca4c989a4623cb71b69191e5bb551222a94a2d5158caf0a8a873165a7e59a468a9e45995687538b18a1296264c4a5a18a526e46cb0a565b6c44d1523d96ab588ab36d8ab519219c89a2c7f2acb329d9648cb347850d3256acc50e56a5b0c4d55a4564adb2ad5e9d)))))
(br 138
(br 105
(br 131 (k 7 14 0x4bd3715b338fe5789a9936915ab55156148531979834867e8fd4c2c541324cb908aaa9eb6cbe72a88a2ce4a95a5519a8cb989219b8296e2648b1324a5a0a9b395463f4b26a2d59f5890e6d890ce4ad554c99f85a4fe5aa9f39504ad4dd31486970b) (br 101 (k 6 12 0xb31412f52f536325492553652ad14d8c96d94d542f6ea4ed069f054a7642bcae2b48ad152a527682948b11fe62c913742d3ba98bd98e90ac4bd32531ba8a9cdd7f59d2f18e90ced0739) (br 146 (k 6 10 0x4fd214c541226227715ece422463ab4b79cac4e0b5633531b48ad5b4b1caca45bc9c9424ee16822d66294885a46676151e2d56ec9) (br 91 (br 166 (k 4 8 0x4a4c92244e4fe448ea7d5bc64aa493) (br 176 (k 4 10 0x56ebe97a274b8fa7e85aa739) (br 181 (k 4 6 0xc92f555465210c950506baabf39) (k 6 15 0x6b9926d25264e84af20c2d3955f54f4ecb354d3f4debe8991342d0657ce42d263ce55a1133f8b7394857b75)))) (k 7 14 0xa28d3195852905297a5a99c5ae14a9649064ed3d6b85058334a9a5eda45e93ba0b24a90bdb48fe63c6436f2a44d9a98ca55a0bdb48fe2d98f19224a9585314a50b2f0afa5a764195ba9a7a0534f626a99d49326e47d134ddb6296b1a771f4dd31af95f4513757e9685a76b39ae56e3e2be267f14f89a7ea5a3e85b1c9aa9a9493164ad55b39)))))
(br 99 (br 97 (k 4 5 0x494928a9569875bc4c4e4ad89a5f4b) (k 8 15 0x2fe9e9931cee68313ab31395b8ab62aea4eada51d39a88a7ce465a524f5326ad1cd5b26659564d516adc396d14f94cd490b1447d9751b79694a425d32bace4ba91622c9d5d672adbd85a95a4ea6c4d96ab764c4c2dcad242d51294c6a2b6a6acb89b062dcd512919e8eaa9134c6724fb2c4fc6765aad274b019da3a39219fb2d265fb06192b121c6a9972116243a433f0bfcec5392a4ebf5983264aa69615453b9c939536d62653965d1d5b5ec4ed519ca535716e1579ca9a55ca531568b5cc53b4e4934d5ab4b89c2c32eaeb5a9a505292c64a978496537166d195688ca7b41232b14a6aa16e54d0529464b12749fc2d9323)) (br 87 (k 6 12 0x1131866dab49916e6b23c859265691e92a9cbf08b85c1c41ca72fc5fa6c49d375face161359c8d264b552f2726495b25136b78995609b2ce72349271c592d526a93ab5b6b5) (br 84 (k 6 12 0x9954d9acb26d3b0b765a0c33526418b5b1aacc328ec489956856d2d07618398cb27d265595f106274b48d6a8b0b72662661a5c6593e5f9665589ab2cad4bd9b27) (br 75 (k 4 9 0x2cc9b5aa5e5cd5ba5a4edb30c5a8b5abac713) (br 147 (k 6 13 0x189586523c93290a32b5b2c32c8f94ab44a53565cbd250c94a59612639b2d569d858e5264b2cd52b5b6598cb2fcb31ce46b5) (br 69 (k 6 15 0x15320c5a9370b2acb348cc309a92655adcc336c8f9c89aabe6d9869ba3f395696d4d59683a5e0a726cbf858c75316e93126ab1264d6c6cb0c94a4da208d5afc4d235ad2c2b52f41e9615a83d2d6a9d) (k 5 7 0x32c832164a56a5b9ae930cd49ac6418cd9daacc3))))))))
(br 105
(br 156 (br 144 (br 148 (k 3 5 0x89a76a5ad555) (br 158 (k 4 7 0x13f0d785a3eb71ec8f2a6aaa8acb) (k 6 15 0x50511044d6a54a946b85926295114499a30ed40eaa52f616449278d22252d134ee3e9d14a5ab1246a3a5e93b7920ebb85b9ad5d4c616b1))) (k 6 12 0x11d1972911f5691f88ac6db5ac9485aac4cd36e3f3b222ab96e4f4b14c4a514acd658b3cb8b3478ab91f836ada364c36cb1adae36b9b95b5bd374ed632263f0b0cb55e1753)) (br 159 (k 6 13 0x2c56aae91d66ca5510929de869bb1465a9a19b115366f0b0cb1ecb79e92394907628aa993075ad575356727ab3c44b72aa8896eb320ea6d3e1721) (k 8 15 0x129495111965ba229788543962a92449a98a9796225edb2c652ba856a5e92b14892c662b523e50ccb4be5229622cd2523596213a5acf4cd52d1f4a4918da5aa62b1659554764b5124a8386bac68ecbc9da27254458a4dd2f4ee5229a6b8d797d2d274a465a973758c1af11494cba0ac71329a4f96e5347f65cee3e1734b44ccb11f52e224469a5356e47d97414952949ca69973b859694c45a94b4d1192ad4a5ab2ca5a6f119ec84aa8c92b49d4be7a19a6d963112a7518f8a6c642b5b6a5aa61c6de54e3f112b264a77254bd8a16658e9abba0f1f20e92a22c519688cf64345)))
(br 102 (br 147 (k 7 15 0x256b149ac694b2d5350d3b0b72ae6e2b6c5d8cc754d970b30c50d8a4ad62a5a766d89d23254ac59617e65a0c9c9524ca4e16a518e20d6eab92b52d2f618af4bdb6890d647838a4a8f20d869d9b69712f654586a2b1484930a2b0a8729659372fe1723) (k 7 14 0x13b48c97a228396e20f5f2dd6d42d16a8d2c444b74952f52963d7925d093b4b90bbba0e91abc51c6296b295453d95857a0d5324e1691841926b1aa69dd1d3d16a9da47292a649c2d973f24a4ad3b127131264e962cb30d4a16f134ed2e0a558a52cb53cc34ed0b9f8b5b2cc34be46c7)) (br 156 (k 7 13 0x47d29253431191971f5897e5367b2b049aaab12ff2639b6617f64ebe532dd57c18bfb1c2c5b96297b0c949292c6c9c7e565b69611f2dd5732e764ed5f95acc65aaf830898fa57638582bd4a9898755cab59c2c85a528fadc85db62623f2b52d8721) (br 159 (k 6 15 0x287512d56294b2d2330cadc2c2dd250832956294b2e5632c7749ac6162cb9d929919861dd23197638582fcada305f9589391dcd664969f21) (br 162 (k 5 9 0x88a429d14b4851348e3e93125a8a3288895992b34c57719697c8e42b124a90a4644626c5) (br 144 (br 145 (k 4 5 0x5552b216d516294b2d2f) (k 7 15 0x107112dd252da55d6e98a4a6ac4c356273b1aa5bac65453d4a51f2629e96f2725f6395897a4b2b9dacc8989b5b49360d632fc95c4c93ace2228e9dc4d67ab845aaeb31c42be624991d4ad67136a95729b2712b2ad673b0993568e6494793cc64b0b2969d82193e339169322697a74b1528911acb147458a5249a0d664ac8327ca88f23393f0b47662cb14b49e2297a4ac3)) (k 6 9 0x11950d252871116bb49313c9114e8bf5793b42cc3baaa43c93232c914298a245aa928536baabad692b2d3b5111f4a5312c5961969360d6317eb385a46b5)))))))))))
(br 100
(br 102
(br 95
(br 93 (k 5 12 0x1216aa0e88c2d5752d4520f392726aa0e107394950785c544a4d585a5e88c0c8aa4727) (br 129 (k 4 7 0x28688c2c889aaa509da6e94c2e4a2de5f15) (k 6 15 0x4a51f091b1d6320f4b51452ce546123b1a8d070b1631379ca0e91d2c92a46c785c5485c9d2b0a348c2249d29e7292c542c6a9c54a59c9aa88abc3562ac71468385a865bc4c57a2a4564ec3)))
(br 107 (k 7 14 0x6ad2c5883ea74b12a56e439252d48783a224551e2dd251ed1123d3ed3157275152c56e92a221124e9628aadd116991153c0c4fe76a9915464a5ca51f9185aa4ad314e45932a9899254454781a8c5194e40d078c8a5a5ca740e16db) (br 92 (k 7 15 0x12747c465414465aaba9624b0747e7241d1f90a4f0b25aa59295264690a1f130899493a58889858be4fd135182c98e833da47031252d6525884b95e5bc1c91c4e1649e3ed31074455752d3f20f3985a06879a693aec81a1e9392590894a4a8ea27031068fc9d0fad90b2c485b7c9f55c5265b4b2ecd31a68cc860edb) (br 86 (br 136 (k 5 13 0x10b13f41e1604bb073f51c2cdb30d4e5892ba38b594cb44fc6d8593a4fc6d94962b494b03) (br 160 (k 7 13 0x48c24b1329e2b0b27e8ab0c8ab6c94a1613b8fa6f3913b8fa6e94c9447d4f5ed139da532f8aa7ed313f4b6521a75b4b53f85885c4c37cde2a28cdb53b7c4ad8656d6b4ed43699b70f0b549555949438593f55ca94bd1329e2b03) (br 140 (k 6 9 0x45481a9c286bfcb6168fa5361115448fe4ea846aa2aa28a723d07308d5008c3188a9a5e9db4c95b0e72b1) (br 148 (k 6 14 0x5acfc8949444a925262a22b42aa96a92ac213b1511447a164fad43a2751554a0440d4faa88a8a90b92a8450ecaaaa4a24b151143ab1) (k 7 15 0x97abf1547d0b4756520e43d279d889987895f6721399294f3b5f45a0d39de24a2005393a90eb12168fa2ac0a849ea5aa3a86938859a683abe9bc5450e16899032d1a72f4ad279cdc48aa4e127b8a73154091550a3f691b681962475278592725d238fd846d9a62757122aa15845183ed7d3b6998643ac67359))))) (k 6 15 0x9fe2c6b14d46a99070b50d2b29723246c3085a96b7cb54652cc35db6c42d5b52cb75d8bb6d98715096a8e16ada6ea5a8695a46df)))))
(br 138
(br 160 (k 7 12 0x5fa8c6396ab3044c65665b89927a8fced8a31424c657ea5aec2bcc74d9762ecdf31e3225abb62b6c9ba9e89b525295f464b7598b7464a96b85192263ded192dd7f032f65b899244751895498a5ba333b52d76cb073448ea2687f276b11d4af5681fc829894aad47a0e2b4754d8b11d4a9508ad284b12a5a914b4387e9da949dd653162843a9443943594c596d3) (br 140 (k 6 12 0xbb42cc70752ed9656d66819ae31cbba7a2c98de45d9526389c95290aeed64c6f29902aa04a94c5215da9c53a0edf) (br 152 (k 7 11 0x5dd4c830bf859aea313658952628c72d616b308b5d8599ae83cb56a6384daccbf2455edb18715a5b962af5a8b72a43a9129b284bf6392f315bf13216538a637a4a4585fcb393cb426eda8b14659cfd6acb0ad26ca132d1626c5931c6f9286321dbe2b56a31552d3) (k 8 15 0x5b5a15d4539520df89594f34906294e6fe4692913224895247e7258a845365e96893a2cdf176a71623894e6fe26938111f4b53948de41a76b29ca3b7e5a938791a5a92464a2d4992fcc0ab444a92b105592a3ea10b75f996919cdc491a8eb8a7a1bf7196a4a25f815b4a1246736924a93925224f22070254892a7e93aecaf2a4c737d224fc912a542494a7588b734d6d08934ca1b8b421233bc8c9469c7c2fd12589232d9cd6417ebb1fca7528a53494b4fd4d4e5222ec5d962b332cd729cdfa48599966bd246a5245f9ae91154690d7488d39114832ad4bb1ac5a932b315e5dafc54b5c82176699bf492b292b529e904528f24092254e458a0f24096254932c523c495765c569534995ab2c53afc42d6ad72c8154693a96254acca741c5794ebf32d4321))))
(br 143 (k 6 12 0x12d15fa0a3220f535358758d0b24a58e9b3b908a6c869642d3b5354b32d2d9cb4c5aa5a242b5495a727) (br 98 (k 7 13 0x27b4142c85c9491a161a64ad76a39b65a3c922df12d245bf270af37cd35492d534da48aea8cc3c5265aaca330327a50531245be938a947434d53311a6a39b69187a075d28e578a6c94a3a64a7aa60642d5352c1d54db2ade85c8c52c4c4db06b7a17030ce3f976968f2db6f8a58df4126e83a26df0df2eea69da272542c54a764b4a9a0cf5a721) (br 83 (k 6 10 0x548b52c6573d48c58ab6cb27aa3aec0db0b51d5226d6a25a5aa429fc2c4fe16a1a574716b3d5c8db4fe0edf) (br 133 (k 7 14 0x15aaca72b522c27e37d3d66b3a268394265c842d5664a9425c91e65c9c4c89fa46a3222ae932af34cf248891afcd790861284ad265522b4b34856b0312d257212a4b5599212a4914d9218994225b0312b4ed6698a47215fb1c3c8c2266421d4610ea4c8c33948822536db226a334cbb5a9310819c9e44c4eaa9262b556942df) (k 7 15 0x15257c0cb531c0af81aa5190b595aa72743cdb59859c0cdf4d8b543c8196954887cbcdb5aaceb68389ca3287d6d965faec2bb214b4a9698cb5a9214fd4b4e5272548c919388b53e8d64ac3cb92fd76176a924e612d4a12b47f639be185133d)))))))
(br 98
(br 102
(br 136
(br 131 (k 5 9 0x1b661a5caf085a65294b4e64a55b61aec61a4ad31531cd96619a6df) (br 173 (k 7 15 0x61a172b02f9be61b2e968592530e869586fa4acb34cdb1b6c320c6196a92d0c8f125499872b3d89fcad2e13254da4a11951952c9c12242902b92d2a88b5488c3548a75cca4549d423d866b9764fc9d514a153a655f3d8b4b02a8ca55f16916aa92e49154652494c6af8ea7b368991d54b03) (br 159 (k 7 15 0x24c8192e90aacb1a3b3714ea5ae6bb30cc1ac6b9899494a71ad762a29ea64a94a52d618c3939be49453a6e92da4a567cb581cac49455a176b53e066192b93d0c58cbb9bb4cb9986b197330dbe1867f1b4c7294df9592b96861cae4e698a3cb51d4a52149c6fb072b4de16a9927a1b2c4b6562525caee06d7) (br 180 (br 150 (k 5 8 0x44ceabea64711328114731d328cacaa50df30d4aa9) (k 6 15 0x2568598e3ba64a91254ca8e97a92949514a52254a5caf135525432569736d86266f236d0b9296b2724a5496aa0b4c296a26995e93b7c30d4b451428c95224b512a34542d3303)) (k 6 13 0x14b4ac4ca928cb6cc32ed1f514d314395c9cdf06f9dcc79685250a821872d19490d0552c48a5a1692cb541bc895c0cd349e321d51950692a5)))))
(br 140 (br 111 (k 7 15 0x2b43c93ac8a44659525b986d6d44a132b2117d4c97222a61df40d50891ca8ad544412e48b290db4c95a6196e5c83ca8ab8a44a14872a51061a5299a8a425d12324d0b256db50d334105396e915065275141548ba50cd42e86196f514c8699b7515ca831d) (br 131 (k 4 7 0x2ed5336cc31872d34d21) (br 91 (k 4 8 0x42d0348a824bd0390a6432d3281ac4c3) (br 101 (k 6 15 0x4552106da765656b4a6867b938bb254c79194a2ecc7295298a9234fca59088a8f2bba0a1e990751b576a7115484fe39a1ec3) (k 6 10 0x24e878dba191556d3f9d92195a469914348ae234d435895215ea2a1e81b0c995088aaba9fcbe82ad25f57))))) (br 92 (k 7 14 0x81eb45ae544fc675449d4c9074bd6a50c7414299ac850a6502c8974c296a7559496ac49f96ea1869a9e8336dbe1bf236592d4860e11291a7f0328f0f92ca44bc91adf2587a5a37c4ad3d91b2cb49624ecd39fc964341) (k 8 15 0x15b0ed2b6195644d034ccbc2d8f685a56df126538f691a569e83db7d5d126b530cb196a61c8e4e4f5239684fd2db0aaf2387891544a18ab2c96a2b07092da54905d2a8cf59067acf14b1865d8c83cfeb3950cf890cea8dc532504df174b51959ea66521330720ecb8e91d5254125e8ea654a20691a649489ed2c8e9ec9ec8d328a94acb0819490e675613a93f4c8872654152b7c8ea5252c1d53210ca90b892853249465a4ab512522cb6b2524a9b289fcbca5aae17fb0d764630e2acb20743079284b58aa1e9fc9469a2b0794858caf34e2b2f4955125e92aaf3f50c8aa7f2d1152959692c8682b1))))
(br 136 (k 6 12 0x1512be929571fc5d926599a697a26a96fcb41b66992b34d6689ae5491a689aa5be1bea963c849092b2cdbf27054d45214b5be27f2d4864b03) (br 140 (br 83 (k 5 10 0x15eb342c9348e424ad43166a996a2adf176499970f) (k 7 15 0x4545d98e87aa4a121e96ae44a93e40d2d4c42960721151408a590a63155d852c85034b5152429fa1e96a2b4f63a645092ba893d256068784185352fa3ae53759a072b10395c8c91a570b9092b42c958bd81aa495a1699969312862adf0635a6bb31c9937e422bc30aa4a11315d9b69937e2b41)) (br 92 (br 144 (br 129 (k 4 7 0x752f5669194adf1762ed2299) (br 105 (k 5 9 0x2829114f37aed1d43c2ee828594c27b5348d0b5da3a87b7c5da768fa1689a1f25) (k 6 15 0xb30cb5ae56a7a7aa3aec41883d4d7318db615e9f84b977974fe5a2bed24685612a469d4bd3ca5f2b598a527ab38992b25e3faed1342e46df))) (k 4 8 0x10f1fcbb36e5adf24ea921e54a3ad3)) (k 7 15 0x27e57a5a494af93b1c96a2a8794154b4c2bcdf3c8a737e924f52f4dccaa9a5eda5a51952d2845d9a622669d348737d0440e3a8794b5d84aa5ebb958bba38bb85b7c44dbe87a9d5217e3c94ac7214970438f498a3a952267f4bd8e2ee1e48d1342dbe073aca3a529e49581aa532125489e5492a4a70851e4871269163a656321)))))
(br 102
(br 136
(br 131
(br 111 (k 5 13 0x95cb53f4e457275722e4955a95f0b28453e17291535c91636d4665956a7) (br 105 (k 4 5 0x494b923cd7296a19af2d) (k 7 15 0x10b2bd575cc835ac5c9ae57d8c52d738596ebb1975313fb995ea58a8aeec6a9cacc32a295a16db14b55c576733f0ee53aaea58d74785832ca7518a639aaea5c2ec658d834dd0652d4f4bdb6162afa1654d8e5617e5cad70b14edba19872d)))
(br 75
(k 6 10 0xbb34c95aa6b9a8669cfc34e4e89d6c5391e94afea7853acb774a56989854d76559b72b50c8f93ab45d9b62a72d959a6ada7ed7)
(br 82
(br 88 (k 5 10 0x32c8f284d729ca4a72939416596a479ae4854e751964191e5094e40d5ac295287) (br 84 (k 5 10 0x6faac1dd56992dc6f0e2b585a3ecb14153cb585a3ebf) (br 80 (k 4 7 0x37d570b29cbb24e81afc81a72ad) (br 64 (k 5 9 0x61254ad35c4a9ae5faec85cf47f17f1f17e3c8e29d) (k 7 15 0x244791946d5a93f0b47c2646f2d4e2bb12d2733d47d32ad19612756a6589466168fa548f06d2455aa704c8e24ac0ccb5d85d96a4f96f03859a68fa72272bb2d642d716e0ad85c0c470ee56b1c954c84aa64f2bf)))))
(br 95 (k 0 0 0x0) (br 159 (br 107 (k 5 11 0x9596225694d45355d84caec4ca9cf7032accb0b127ca981b4c2ee5721) (br 101 (br 54 (k 5 7 0x4acbb54cd32570b176a3a864ae17271674ae16df) (br 40 (k 5 11 0x13a9e93e56a7295a87290b96f9435a8b517d330b2426f946a724e508b54c9292556535642bb) (br 33 (k 5 13 0x4a6bea8a326fa4f2b1773756cd30dfb38e641b8659f46c19a6ad9469bc2c94a4f43) (k 7 15 0x59ec6d1906c19470b52d5325251d0c2fa865cca330d439492b2d53785c9c45a4a4a4bb96b4c58a7a5da52699614ae16a9c84858d642d534994edf2165da7a9490b939a62d5be9084f92b0b1329d29d5216a699bf0b274bb5c95350d4b30d6235)))) (k 7 15 0x26481ae44dd4f56e162070b4ad72358b942cfe4e85ccad62770bb819868585b97661a447f4b4c717663ae656a7a0c958ee950bb24e5624e9ccad5aa7a8453e5261a5658a174309290b8d2445da8c51ad606127032f85aa6ea36f8a32ee4228cbb16a24451ae4992a4da28ea92d2794a4ab264f7034e55aa7))) (k 5 10 0x16ab9286522de165d89916ab9538996bc0c6da06a18834acb19a6cb858b190669b2d7727))))))
(br 140
(br 92
(k 7 14 0x1716ac8503085926bb9b6d590a1e50e065651d2f48ed54750db1b50f5da3ed523e95b5a646d9762bc36daabb90a1e81a9ca88c2b2a99ac923615952469fd5562545718ed749fa522173f25f23908d51ab4381d04919a6819231b651d0c9f92e919ac771b72b27e96a42cb858bd1d51d1215ea15752466dadeada7b353554e244a125b554d652df)
(br 88
(br 107 (k 5 8 0xa320e91aec95aa691cfcd30fa3794f151154a67695c3c265ab03) (br 101 (br 83 (k 3 6 0x12125a9fa8691a8d0f) (br 97 (k 3 6 0x4a64652c9ca1cfd0f) (br 160 (k 5 9 0x12312342ec648ca39f9236388b5d939104a169c5456e7695a870f) (br 174 (k 3 4 0x90a8b23242a5) (k 6 15 0x3547541c1473b42e2a54d43ad8a391a0e14aa31cd3f41c2b46b8aaee9fa0ea8b4d5b14683b6d2b2b2b0a6ea4a7aabaa2a2a7e90c8d1611715294bb4fcd343cdf6b))))) (k 7 11 0x1469198763057e4294d8d2d28cab85cfc40d35296b643cd349d2e2532b52461a06a7283379f94147c8f29c6da6e47a3f391a72f26f578a8d35754550c6aa8727918bb25ad355d451a661cfc69ce60ead)))
(br 80
(br 95 (k 3 6 0xd5176c39871549d03) (br 86 (k 5 12 0x1fd965066e83c5443d555d5271949ac54d2454454cca51f19683aec9d) (br 101 (br 97 (k 1 1 0xa7) (k 6 15 0x7f1956b437af49f5f53252a3abb274a92ac4557687956a70a75589943d354a51d5dd0422a994d556549294557adf)) (k 3 3 0x45455a46df))))
(br 72
(br 76 (br 86 (k 4 6 0x24c9da0ae3151611762a96b6aa5) (br 107 (k 3 4 0x4fd2940d0f) (k 6 15 0x214752951d14730c619566b17e2a5290a3a90b3b923454752954e505715651d0bd8a92d52986451d4e2cb04ec551f29c75295968f1f411d76639073ea06bf))) (k 4 7 0x14a3ab2c95206bf29cad))
(br 68
(k 6 8 0x1b71537c4cc8490a1e818a55b952d708aa06614c8d550d2f4e6822653941cbd90afc8a9aa35529308d52951d1c4aba1e9faba9cd0532ad)
(br 60
(br 56 (k 5 9 0xbd294354b8c554137c8ac3d964548ad849d569ae99) (br 160 (k 5 15 0x2ec852743089ba3f1523ed551532ad1947d11f8aa548f0ad4ca9cd71964112f8aa72bf) (k 5 10 0xea8e9aa52984454a5568220e88aab50735c6a208bf3551d268454dfaca52cb23ca735ea299)))
(br 56
(br 107 (k 4 7 0x1847d29c48d7651a7e81a1e99) (br 86 (k 5 8 0x22a7527a4f72a8aa7741564d522a0c51d4e6e24548a9848ace68299) (br 101 (k 6 15 0x29cdf30c2548a93b21acb2222a4ad66a24549d0bb43e2a83af57516e559145da1e95b88a92754a17687a9daa3a90f8e85dc552143e8299) (k 4 6 0x2dcc312a529aa3aa3a99))))
(br 86 (k 6 15 0x135455593551d085a7a75caa2a9d9aa25f1594d0491a2a4552d6a94a8e89d2a48798d6f5ad6953d655498aabaa298539a09154b41862aaed05395a6e299) (br 107 (k 5 10 0x81a6429d872a43eaf5594cabb2110343d33410bb4fd0343d3261) (br 95 (k 6 12 0x13941d15127295152c2a1c0d326105da1681a4661c550714ea54c97b211235dd3281a8a9c861ce4cb4bcd51329d294612562b41) (br 101 (k 6 15 0x6a9848ea526a9550bb4545475104952faa28ba94d44a521f1d354c24545dcc78aa7351b8a646a887c55329c8a929dbf4109510f13abb8aaaa2a90a6552b592953214ea0aeca92ddaa21e5da657b21) (k 4 7 0x2bd3f4e4a937c264d52961661a4721))))))))))))
(br 144
(br 92 (k 7 14 0x16a69b7c4756a1a7292f6ab3932ab297b250abc2d26494df8990644d469d851c2d274ed76698bb28d134ecd3c2a5c4ad67859a62d495ce5966faae9785dcad3b92cfc214952d5962176b6a895c2ca76fa5f23053e1669aedaa0ab85c75654b418d32a1354b7428d54a92b9288929d1f24695ca56b07) (br 88 (k 7 14 0x14691c2c2be16834acc32acdb14e49a569fa0641ea228d034acbb5b9032ad5216e6aa4abb40e1649492c1da6d727e5793ea1276959534eea25967a4ae16949494a4c31555f4b2a496b4e4e2772aa5a8e250d8453a82a4a7254a5265132cca929ccf62a15db0a7a95a64a9525292e6b0d5d2f9188b2ecd328ca39326a95294ad4a727e95c94c38393b21c9d90eb8a83391861c549a0aa54acb) (br 107 (k 5 9 0x141574a71f452a6451a568199669ad45aaac839aa6593253af4bf) (br 95 (k 6 12 0x1231254e5326a97a948af529129192583c2c9799628d572be0e22b134acc322a8e94a9d29c97a2672a9) (k 7 15 0x1ab510993e95ec2ab26ac2c4194661aa4495895249ea2b395ea824e549528a76a88394e8fa164eaf5411264ec74a5548692f65217707614191447b1b5232948f94a4eaa5025253910b2922a6a8c253aa5225445d93f0b49c28e16afa4e3114e551275dabe49a2c22e2a8f91f4a441c5526254d537d4e4eaa532cb)))))
(br 92
(br 160
(k 6 12 0x25689d453f929be54492da686594994953f5565f0324a24695c95555b9a654c3c132b51772a48d694fecb2d0cb2ee8e959559488fa526ada53f968bba7eaaca5bf39)
(br 164
(k 4 7 0x4bccb50cdf2aeaeaa29fc95072d29fa0f39)
(br 168 (k 6 11 0x1275753f4944f6b64ae7e24b0796ce4419b695883ce495a473f49e1647496a4f294e9553567a20e3da264b9473948d3f53b7c56d132872b17e6ba57234fe4aae8a3aee8948da94fc55cadbf03) (br 172 (br 148 (br 88 (k 1 1 0x125) (k 6 15 0xb50df4950381040eb64ba46b51e5915552d40892a041cc74692892356caec94c283dc49f8d32a61e81a4ea1)) (k 4 5 0x11f2744fdab3d1228912e49d359fa0eb1)) (br 180 (k 6 12 0xd52161d502a3a7b712169ea3f8113aa10856f9325a87516a6fa9e92a046fa9e929044950251206a5a4e87a4a61b884b54b40d0220672b520653d949fa9e9ca1f25c08b5214699530f25f0349d4329) (br 184 (k 5 7 0x175574a1c9c1c56a50ce495ab687a4e971be65a8692c8c92a7a448b14f458ca65a4b69707) (br 80 (k 4 7 0x91c0d271aab6b024b92b9fa0f39) (k 6 15 0x56cd44ae7e4a52e37e0f395955d272aa821497c3d035a881ad6ba4b4896fa4b294086fa052db293d5e9ab811c44fdaa9a935ada0e21e9c9e5554b52764652b1))))))))
(br 80 (k 6 10 0x8aa1e93ab48aa4ecb0cb41d6a8a8cb9a9072d46523e8593acb2fd0215a5399683ad5658e9152e97aa9) (br 88 (k 7 14 0x12351987634fca92dcc483a29e6a20f0b1269197661adc27f3792a5e83b4d358a89fa6b254bd43818b734e1e4e52f50e4ead0a948d469f8b5698d38789927e95c9606d71a6938a1a47279fa7205ad86baa0c8e5a28261aea92dcc9f98642cd3a090b92d8491a1669a4e61a6aad8a854a8c8348cc31871534e0ecb) (br 160 (k 6 13 0x994b4584992072a10395c8896e5512b518e2d2ad2fca3d859626e89a76ad2fcab34cc332e72296819a7795f469a07612265f94e6ba265f150ad2fe5e658ad29dbe0eac8ab549a189fcb465c56c365) (br 168 (k 3 4 0xbf206d732cdf) (br 64 (k 6 13 0x8fa26b5456c2ad10bb093abf26a5a9611f49d3da0ecb1355852d645751e42f88948d9189a3e85ad4252ca655690f1059640d7f81) (br 192 (k 4 8 0x56996df17e2b4ea6bcb50f4e448974bd) (br 176 (k 7 15 0x49ad448cd515115839be658df569d48a8eb3912eb291283c7430af4a7aba5d22a15a47a4d6a4aa642b41d2fe463d8618aa0e175122120e2d44ca454e8f861859261ae91448c44c9125e90435c352249515a4a984ea1686153cdf9aaca8e8ba2551d2d53251) (k 4 8 0x8aab4951945a9be751745aaf499))))))))))))
(br 136
(k 8 14 0x2ccbf1435a92b36d4392a3f270b5574cb8589b5d851962b58f8b5928bb4f4a592f1f44d0b226b3908bb0b35aa4b0b96b4c2fc224755aa4ab916aa7a4a90a8428d215aaa6160c7a7a82a92e6a22d4c717248ae2bba38a92845a8b55757250cfc3fa82ae939574db44d6b5b9e9252d4599d42a56652e0c54a7e3692e598a92d6b68758c0c0a72dd366d9a629f3f2952744d470b0a385d1c2172156cdb41aa642d464dc6b26e83a6da6bb5c8db0578b55ccac5cd4cea4acc626ca55c4db69aed66df)
(br 140
(br 111
(br 138 (k 4 10 0xbb090aecad5991f2342c91a16a129d07) (k 7 15 0xb94e55b12126d7254a872b48c107a3a62aaa7f2d484a1ce52b2a29cae31d5c98e4b4a92855b0b1515949689fe0c90a5b93a8ae45c95154dcd631535b2b6ad959a620ea74ac55e5aad8593f1665453d5cc8646bb))
(br 83 (k 5 10 0x102a0a7e38a62262a3548a9254a332e1e4c4a925665c3e4228d72bb) (br 160 (br 138 (k 6 15 0x10676438ea28c9ba92bf26d072b4cb4caec59a0e529366b96e9727665a0691b1c40d2320d7e56abc568ead31666397e31ca365a84565668fa0e47936509ae658d732d4a4ee62a9) (k 6 13 0x81aeccb31cd31724dd6b5fd0758887a150763483ac67a40e8f210b3a5f5b2a57663af2b7856d6787aeda61b70332e8e90ce51f)) (br 181 (k 7 13 0x734c916b30b34cc7d07166adaa691a6c1664fced5b54d234cb2cd725a588b15444cae576172bb90a2b030ad2cd5348d1627cb3234ad4c899284ad2e606a908ab5c41946cb5dc3c859765c8bb176aaa72b12b42a7155455b48d62cb15a4495259a16a14583c8da42ac5212e4fad3) (br 167 (br 99 (k 5 11 0x9928c58a24a8a34a52b490a544753256aa44ca6c58a2a54a848f93b48e2abf) (br 105 (k 5 9 0x1e48517656aa42555b4dc89599848790a9c9f45996ea12466da1e968fab9) (k 6 15 0xbda7f3b26c5fc8d072b4d7051962b31f4891629b255762ed5a45491ac57e50890a652d5cc0c4c9235684595a4aaeca10f651accb981aa427aa8adaadaa66da56b32b4a8b5d762b6a9aee2b0f))) (k 6 12 0x26252b2c612fc0e2b32249b0e2cb2b53115990ac240a6256aa5771509baae51aecbd59896aeca36b92d26f155fc0cad9b69581cd76588d33b4ad962edaf0f))))))
(br 144
(br 92
(k 8 14 0x1755acb5d05250636b32b9ca969dc2c15eb325d3b5d8fe42d274704c96ab32961691cf442d765994a4b95eb106f24e8226d6a9289fa4ebb9e89ea9e3b93958d274d5dc24cb14952d58d225dc1e3e4fd314ec4c63a9c9225dad483c9616d329c57824a7149ca995a7a5ac8d2a69f51196d351d7651ca8aed4f0f042ace56296269181ad0ab354c9b52ca3a3857c4c9b1b72b41c7f2264189751a46a785826d6729ea611a955c6564ad4d1fe47511512a52795a974712351e0e958af53c2d76df)
(br 80 (k 6 14 0x226919a618e819a675474838590b8f92642d4e216c712550672a4b4d62b3085ac48aa3e7f24d8e5189322d52538b128ca929e1e454a4ac49342da6cb085ac58e5195e24cb18194ebf) (br 76 (br 95 (k 4 4 0x85c550327a5a8bb2d62a9b) (br 107 (k 4 7 0xfe54552bb15719ca35d97a27b232cd6303) (br 101 (k 5 8 0x912a28583c9fca554aec1c5625d94f0f12a34a2ac3a5e3f8b30fb234c562c7) (br 89 (k 5 15 0x18f0b0c23c9c49b2165882bc9b6f98e9da8e8fa16952762710e57a3b034bd762ed6aa9) (k 0 0 0x0))))) (br 72 (k 6 10 0xf21e4293e91534d7121cb24a84997638ad48b29d52cb045aed522a6062a61ed70595262a42d8ebf) (k 8 15 0xc734cb516ad705f9af154fd239d9154396452a2a1a67d49cb70fa7159a0e478cb4d8c75f8a36b9e41662a2ce06578b320cbf63931262b31969b69ce41a459a0e4d9e5a68195e6397e6b94f490bb03ac0d766f10b69a56a3a1e4992b41d768b23e5fd375dad495a4697b7c879be5d96ea75995f09b5897618d5f49ad42ee9a5e9bc699316051d25473295768b21e5d92aa7658b13124aea2bb1165392342d135ac545d96e2ed0b5ac0daea9)))))
(br 92 (k 7 14 0x9ca930b16a92c7c44c4f6568eaee721b7312ee5a4ad3fa38d34ac51ae250d07a39075da572d1a62634344e3a9a947929314fd519689b2ee573985b7c4e64a2ccbb47d6a4ad0b6fc9c2725acf56651869ce4a914e65a962a65653c5992691cae6351256a58b52a52d98cf54712b51e73415d8d32bd630f0dbad85fa6525a88a1545252a32d17f2717f2b858a15467a6143f8994daecd32bd6303) (br 105 (k 5 10 0x1615cd3d152b32249527259a6c4296aa141c9c889144da43d22ad) (br 135 (k 5 9 0x1163e922b7166bb28c4b48b5d9ae53aa41147165ad4af) (k 6 15 0x2faada8648ce42cd439597e659232d2a5252d417693d4d9654906498a8a6a54b2cb7519661276597e6bad61617693ad5b6898bf5789328cad196832242b596a153c89acc85afd8f15)))))))))))
  · exact (br 136
(br 67
(br 143 (k 7 13 0x494ea58d749d079598bf242c53458298b1c266bb36e0e60a4ecd0a998865ad58e4b99a18edb126bb28d8228abb304b516aa9adc6c5d98e5fa0e1765393f3325dae689365196631cbb658c531c62aa63715) (br 131 (k 7 13 0x9fa5696a4b0b44c92a6b33121459965d8bb2a666cd26a42cc590850aa43048d2d4a95dac6b322e66d3296adac6a9841aed4b4b656112479430b56d536990b2433d5155b89854a624ad2162aed13152d39993368b7c5f8f6418a927d764d93f0a7325765796b3358d53599960c999aa6b332da652c92d6c92a6b534ddb715) (br 137 (k 6 9 0xb14f4c513a588a962b0460c6c8593a243331f52562996d3262ad982588c11b69a9832d27b216284990733485a2df0a91d4548e2891fc8d9986094abf4f5932b53b03) (br 140 (k 7 15 0x12d3349d1966b9662570346c60aa25499ab932eb6bb21e6d996699be1bf455463629cdf96b145d9354dc9ca6e95cfca8c95456098e668a726f25969a68d92b46cd16fc2c29cc535cd132e7e334c732cd346d4a448d135d2e31cd34b5660c76894f3937c65b370a34cdf4b6633d) (br 107 (k 8 15 0x9fc0c2bf039fc54c5071a88bb29d1a9a98b3332c11f4f65e670b4bc4fd1b43c5cd45765388d4d48f46e662aa9ca6b033352d26b0f59e1643d8b2b10b25733818b328e1e8d98b4316a32d9a56d155d8b525a1ee1e90aeccd95cf4306422ec2a5215d8fe62ccccb42e2a24a68c553d2c45499b0b24a22c95184ce01856dd867c9861518a33daee07371465888b05ae0d715492a45c6d2d5d90b4cd5d21662c752d6086094662845cfd49315773332d0b10699c6e2b31) (br 104 (k 7 13 0x59ccd4326c58a2b030bf9985a98f5d306870b0c726cbf8585fc0cc74990f539624858a36c9c96a63acd219ecac496068acdc63a162664498eb35a982498c743c830af30616b38a9360af8aad48ab05b654d2b4cdbf3127a98a2acb) (br 146 (k 6 15 0x12d95a6e85906bb26cd336cb310f6092296a2a891a459a2a48b2469a4248ae431e4e6992b36d0b9090b36e2acb) (k 4 5 0x13d4c4c527a85b1c9e972cd))))))))
(br 58
(br 193
(br 101 (k 5 9 0x12b2b464929a259977152562cd770f1314fe368ab1c8ab344550f5998ed3) (br 104 (br 129 (k 5 10 0x9d92a3b3356d5510a56a3a54a42c524b0b139574b5ad9124667f3d24b15) (br 137 (k 3 4 0x9eb7cc71831b) (br 109 (k 5 7 0xaf0b32fd6a57c544f6563063283b7c3b8fe4191e4595f0f) (br 141 (k 2 2 0x1be9b) (k 6 15 0xbf2be2a8798e6fc2c59dad5b52d4309cacdbe93837e7a92ace1e0be38acd8f2b21690a2a63a0c959beada869322aa5a869b))))) (k 8 14 0x44a92c117669a449ec864ac511d2352d608df29d5219a60b7c60966a71f429d83255c860c0ccd5fc6447cdb22cd360ab624296b4cc718b032b69e92b99b7d6698c4c495552e6ba8e84f6568caecb58d86da56c1245212a492ad61e4f59a48499a1e9fa3ea8b6c9bc2d1b8a92127b2b44d191224fd37608c92e56b2581b5c27b2b54d0b44d4b6f8a954d49698314b195b7d4b256b1aec929bf0b0c99e982a3c4c5c9139294262b4ccd90859927250bb59926df3340fb0b2e45b2ed6654b4e660d32de66b32a45aa4a6fb6e2b07)))
(br 184
(br 138 (k 6 13 0x910db65c7c2d4f224ad2a485a9beba982db1b73d4bcbf988db3063ed12924967a8d89fad4c198a3ed71b65495e669be4d8db485765985bace66658a132da707) (br 143 (k 4 7 0x99b4c9ec6c62a36639823693b21) (br 98 (br 86 (k 0 0 0x0) (k 6 15 0xdf02d515832529ca8a5a90af23452599ab71d03d1565a54e749692590b22bae349691d54df49294e6893454a8b6d1134645cad28cc9454913331be87a9e5a6d103548a9968c990cf47d)) (br 93 (k 6 9 0x23666cac56a9212195aa67a3064a46e62d71724a95a6693a29ccb35d53190b936cb36f84d9a6b9325692a64307) (k 7 15 0x2568cb45132fc6897e46c5f95a5c8df31d67130a381a1e66b5cd341d27331b65fa2683996152b341d19545476fa1e226b360a9c5c92b31cd3464cd46d9615281ab66fa633d555371be5fad319495a226665b4cdf486262669897e90a36b52428db04cd6b890996d33344d94268b7e0f0b)))))
(br 211
(br 175
(br 131 (k 5 9 0x959bea5a272124265b34d319a44dbe69cb4599a715) (br 138 (k 4 7 0x4ce628fb44485499ba1e98a3ed7) (k 7 15 0x9ec8433656cb27a8e982ad9334f6622e54992b44969254b51b37e16bcade46eb64b6a2669433367b1926e989639593d99a5a4ad37908c156d9ad72b69e96698c4c4cd13226629a31b34d8234d6646e631f)))
(br 181
(br 138 (k 4 5 0x99c1d1f26681b5c59a06d1) (br 143 (k 0 0 0x0) (br 153 (k 3 3 0x44c87b5c599a707) (k 8 15 0x49483d448eadab295a90b14a89378c903a1cf42ce322cda26591b6ba26838a4cc55b4fcb341f1e166d132c8db5d1341c2cda246dae65a2683e3c66293314fc9741cb32b6958a398a7e4b966838cc8a136d132c59b5d1341c98ab69f96683e3c57582958a3989664ba7e8389b34cb332ca3c78cc345829f9124ba0e598aeb052b4c4974fcb341c664507919484c7136d132c8db5d1341c345829f92e839664513760ab695a625992e9fa0e56d2b2933125d3f2cd07228cc36226c156d2b287314fc972cd072322cda246dae65a0e8986db70b))))
(br 160 (k 7 13 0x7f29cbb3155b4cc6399b1f2071529246e4268a7e37ccd95a066318e68a7e958bb4560620e81cf55b2b6c54cd1f207153186cada7a8fa2a99a063318a99a5a4c5079e93341cd38aa4c26ccb95946a1a3669a2699915818c52755b4f51f4553340cc6315334b483cf469c5527b3) (br 142 (br 151 (k 6 11 0x4553347c8aa668f9154cd1f319154cd1f1fecc9eab68aa668f8c547cdf9b2668aa3edb1079eab68aa3e99883cf55b4551f4cc1e56d154cd1fe58a756d154cd1f6d95b4553347cada668fb6c978f) (k 7 15 0x48abaa79be92c2c8da4287af2b7aa2ada9c92a0ebb28ab4aa2c51ae62a4b334551f2665da2a8f895cf5334551f319332ed1547c99a2a8f98c364ccbb4551fcd93d56d334551f6d92b2631341d251be69c651f85ddc4c495cfd078592143d6f5397662aa2ada2a99a3f8f)) (br 187 (k 5 10 0x2ab9d31aaaa4aad5b446552cca432d10f46e1662ada8ca873d15a9e972cd23e958a4c2e7b5d) (k 7 15 0x4cd1f45462ab68fa2a998cc8fa2aada6647d154cc66db1a290a069591547d333196f1fca72ecc547d1556d336d92c92a8a636aa5a4b946531635554955a27e83d148fa33394867a49551b68ccb6c89c0d2b4fd219691f4ac6ba3e83cf6ba4b4b94f59b6528a629079eab699a3e4e62b7d))))))
(br 220
(br 175
(k 7 14 0x10723224a45c0dae83d44515824895241d25a8b1450d8559890b5cd14667e4ad25ad8df838c798cf466898cf53768a8a242d11a6cb9292d46cdf336324ad314dd2d335216b895a6f2d50e0e34e270b066cac64c0c60c86264f57524a9ec0d21335ae485614dd314e49ca633d495a33304eb04cd908d18dc7c2966dcc51b40da29290b4cd3147dae47d4b34e0f15)
(br 160
(k 5 10 0x464ada0ea5adebb314526b683a633d27a98a5aa298a83ccc6893990c7c8da0715)
(br 142
(br 151 (k 6 9 0x1154cd1f22a99a3e6322a999228f86c62a2a999228f92c62a2a999228fa4cada668a9228fb6c8aa3e999154cd1f319154cd1f1995b4551f4cf664553347db78f) (br 199 (k 6 10 0x791c4892f2ada2a62a3ed11769998a8fae4838cd8caa4911768aa66455333d8bb4cd1522a9998c9994e8a9769f6d890c4d1941d274ac525832585a3f77) (br 187 (k 5 13 0xa4b6ac692dbc93a92c2c90af2c55448ca723c9a2509133d1729ea6262a4b334551f) (br 223 (br 73 (br 109 (k 6 13 0x3149147d151123c915315a28f8d3508894c572488cc38912908f2454c5689468f8cd5c942488bb29d152451f0d9bc99a3e8aa4a5d) (k 6 15 0x18aa91c4794548921653ab68a98ad147c69a8468ae49118a8a9228f86c99a2a48a3e4b2668a9228fa4a5d18a99a2a8f8c54549147cde4cd152451f494ba9f)) (k 5 8 0x4551f18a99a3e8ab6c62a668fa2a3326250e0e526268ca4a48a3f0b)) (k 5 8 0x1312431341d194949147c3c8e230512465a2335214b57215b071a31954923b3)))))
(br 187 (k 6 13 0x54425e433d12134e7aa8d7450e7ac6adebca32a89794c6672d1498ca0f4525a90a1f2547c4fdae68a0715) (br 190 (k 7 15 0xbb29cc54cd1f45499a3e8ae3cada6662a3e8a98c9998a8fa2a1b2b69998a8fa2a4b2668fa2a3153347c81c54c6931319e98a92ab699a3e2a62adb16d50d219e9754b55d16a6fd14b1d5496a4f251be81a428da4e272068da5a4b64a93b6e1635d07a8892b5c69c1e6662a3e20654b462b6b) (k 7 15 0xd1485034ac62ab699a3e40e2a632b699a3e8a8cc5d94e62a3e99a2a47d154ccc7b314e5d98aada3e8aa6647d154cc662deb129cbb3155b47d154ccae47d154ccc6db125276a24fc9d56d074c67a23698cf48ddd56d23693d749ba4f45262b49bf2d24325859394ac92b5cbf1a7079993d2b58a8f9314951f32c81b462b6b))))))
(br 229
(br 175 (k 8 15 0x4849091546ccd5fc7c43cdf85a866d9338d898cf4bca931d9588197e90da5a92e549928c78fb4414ead9772b87a3e8d9a666b2c96a4248503266adad30f958bb304596a45a88d60b24b95264a28695c3e628fb5c3452b36e1e4ad1b6f99a81903334df9ea3f1912d585255166620669b068e8fa7a4b458a7b03266df59899a970337d1bad88db7e63130db44cd317254992df336424ac8928669966c95e519968b334e2b07) (br 181 (k 6 15 0x15557525196bb090cb51d4968f79103a3dbc92976b7a74a1a9c32da640ca78c8a7a1cf45c99683d4453a0e5f9ae93ccc5148512aa94863a36ada56863a06a94867ac547c6b9a265a0715) (br 151 (k 6 10 0x46d3344d2b40c6898e89a56819bc99a2695a06345214ad03c79494852b40e824b6cc68a42486568193f525214ad03a098cada968aa3e998c529cbb56d4b4551f4cc96db) (br 160 (k 7 13 0x11b34ccb1473318a8fc4d0311b90a7e639a22cd13334cb959332ed158192c8d9966991f89a6681ecc639a2958bb456062333d40d5120f331a71547eee3149d2ed3347c6b9971522a998d18fddcf64ad3344d0318e68a568192e8e1b0b25a5494487f154d33c91341d522a49b314d35ca728ca4c62a668fa2a40c83a073d56c89a0f3347c6999715d993d54462a8a83ccc65c5468c7eee63) (k 7 15 0x292da925c692d48549bc8a94ec2ca2a42bcb1490cf55126250e5662a4b3326283c551f23632d136898e42d330c785a964d98b1346e4234d1b35d334967e31ccd37e560a995b5d4326713466074717637d0f46d27859038aa668fe3c52492e349c9a2509237924e891529d85883a62a91e483a62b9284899e9455a58aa891331525999398aa3f7d)))))
(br 175 (br 104 (br 101 (k 2 2 0x43d1b) (br 129 (k 4 7 0x47525242a5c2cb1242c51259f939adcf515) (k 7 15 0xb9acd6323f3356c43cc737e175320c6f98e9323e99d2d432a699939173212c4bf598c741860c85272b2428aa96a1a6c1aeb1a72b58a89bcf50b49c92ccd156f8971dc7f20c8f22caf87b6c99a866da3e95a331b1336f91d26e3713))) (br 99 (k 3 4 0x24a5ac7c92a3ecb) (k 8 15 0x879beb352d4332c8fb4d1b44d490cb8d8c546ccb8788b6f86f95f3d2671349cbf59cac839ae8f9361765997f0721ed747e1642ca3a58d73166641d33495a68d899a3ec13346f99a69c1e27210b9284c546d8224a95a32d7314cb8788cb5d1347ccb41d9a23f0722da6167192b659c4c96a962c6a711c4f19e7ea2c1dbe24a8fb5cada968fc1e2adb12d2d6499365ba872b17eb395d90a7b256b862d9cdb3345f98b7527f3d8ca961124eccc60952c54f62703))) (br 104 (k 6 11 0x18e935cc8350c6390695a869b10f8590fa1acc42dbe57a3647d822ccaf87a86db2371327a4ac2fe72b4c65258582c68aa9484c162a2b030c78aa1ecb) (k 8 15 0x4845d90f26259b1ccd95b2c6396a6099a658cd34d7262c7c15aa925698c6d76176bcad2aacad258790f50d1b6092d4ac60c960636d4342c9f92f2b47d9ad70d337eb6314a4a42d34b49998b0327a62b7d66293252e5553158237e6313121548b319a659672b22adb6492524299ea5721254f642c2ae4c9bc8999a721334859256dc5693072168d850d1bb5cfd855dd2f595b637d6644d1bb390b505474f4932ecc58192d2a4cd9595540cd35052549e9319))))))))
(br 49
(br 193
(br 143 (k 3 6 0x599b654b4ccd166c7) (br 131 (k 6 11 0x42c4f65685a26a5b7c90b342cdbed309344cb36f99a69cb459892c85769e99a69ccc99ab665a96549a237db715) (k 8 15 0x1770f484cd21e669a614260b6d3d18287a543253a2e4c996a7b216297f2527a2251521ec1928c117ec798b4440d8b2ce6640d532cd214cccb9fa5e1830f27e9ec0c998c162c6c9ea16cd95a860b35dccccb42c92a570323b219b854972bb18ac11b665a3685c5662d717e46d5b4bcbf62ade4948b236df29ea237d039e8a1c946099b4f344df85c64116c134e661a663ccd6630469ace16ad86fab6b39ea6313)))
(br 202
(br 175
(br 91 (k 5 7 0x20ebb242c52262cdaf3318e68c7c4cd4b81a36839a715) (br 73 (k 5 12 0x495a2485ae89c2d5125690b149896644cf4335ae33627331671f24a8fc54609a6a1a266fa5707) (br 100 (k 5 13 0x10f1be688df46d4e3f9130b27465aec8db1469ac6a5a068dc553347cc7) (k 6 15 0x24aae9a26f92746d1232cfe41d3b0b19a6fa1e8da9c6ba0ebb2428db1440e27331ae83c5463c7c4f576539215453d628d7998cd31cd18f82cdae8fccd6341d4b34d0346e2a81))))
(br 143
(k 3 5 0x8d9a31516ad322ac7)
(br 138
(k 5 9 0x5ccb30c599996859a236ccb46d0b98b5c819a66593749e16192c599c944fd3785a6707)
(br 133
(br 55 (k 7 13 0x66b5d193451341c335ae8c9a289a0e0f1ae9ba3295a2683ddc28d523c912489825c9a22a4711e489244c12e4d1bb91441d319eaeab694b96abaaaa8a2a266cf4abcb49ed555d516ee2b698cf5755b4a5a632d57463d55450cd9e931baada55e5a486aaaea8b77168ad16683a633d5b4abcb490d555d5148ac9) (br 100 (k 7 15 0x23698cf52d5554557446d319e94b96aaaa2aba511074c67abaada52ccb96aba31eaaa2883a633d5d56d2972d57555514a3cb15259a06639a2452624c4a92cd3f5252b344c79eaba2d521aa90f4852792a8a0fa8da633d263755b465cb45ad555d5148b77) (br 73 (k 7 11 0x35d1341c8db446ba328991b68a0e2d2326ba268391b688d746513206d141c5a0f23289a0e688d74651341cd116e9c8c9ae89a0e688d74651341cd116824a48ee95a0663966495a2451ae8ca2683903688d74651341c9eb445a19ad74651341cd10492b40cc72ccaab448b77) (br 187 (br 40 (k 4 8 0xa918e891e49127e59a5681a36b930481a4ad1) (br 4 (k 5 11 0x2cd0331cd10c5254b35c912639075952d57545549074898240da22d) (k 5 15 0x12b2cd0331cd10b24e8c238ad28ca923c91263913549074898240da22d))) (br 40 (k 6 10 0x62aa48d98e891e49112a8da0659ae4c1236aaa4ad118a32d126b8f24889546d032cd726091b6897f8f) (k 7 15 0x2a4b340cc7182d118a1f4a72d5722d531509074898246da22d152458ee81966639a2164612747152479224899964e98aa931c83a44c1236d116f2c9598290a9259a06638c1688c50fa5396ab916aa120e913048db44315724498e3155241d226091b68f2c5a09))))))
(k 6 9 0x50b350f25698a4a8ca0ebb0cd95a6e68a269d0d331d665f8932244c4c15baedae34e0f3313f4acc79994523ac18191987864af25ccf642c5)))))
(br 211
(br 184
(br 143 (k 4 6 0x599968dc5499a4a5ab4c4cd66c7) (k 8 15 0x56c2b5a22cdae8393b33146899966f8b360a1ea711b56dae37cd356e0e27a9ba0ed799aec4965a56921274ad4b6664cede2aaa1adf2dbc895a4299c757d1b56d24a53a672da892d485039e8c12a4d3adb144dd316ba32898b968a0e35d1944d0718ed1168d74651341c4eb446ba3289a0e31da22d0488b1dd0331cd12cc8a2428db5c66c4d191bf0716a60b45022428db5c66c4d191bf07344335ae8ca2668a0e933486f98f3d5b4d157493a06909a259a63255554564c2c4866668899b46622166d966d72fc85b44cb9294b4cc9ba6649c2e0f15))
(br 91 (k 5 10 0x1ae4eccc46e066393659996c547c69c548f9ae65a0ebb) (br 100 (br 52 (br 99 (k 0 0 0x0) (k 5 15 0x49555bcaa29e8d1308fe254d144c2c9d1a24eccc83aec29cb92ecaf6f9a681b146ba0f1519b1f)) (k 5 11 0x2baa792d4864a226612768b0b1ae83d4490b1468ccd1f19a639bf3d20f15)) (br 73 (k 5 12 0x9192a568fb14bf22c98966cb15ad121ea1a0666b5c59c4c699bf07) (br 52 (k 6 12 0xb51fc8929cc51126294ea118aa918ac1182d115a6292a910d74f5764e86f95b0735d1334616276663058a3363e23ed741e2a8d) (br 64 (k 6 15 0x68a26839ae3092e41d1335d123fc2d3347c6891f6ba0f1515a489425c952c51be60a9c6ba0e25ca726d7247d0748890b5d1f31552bb) (k 5 9 0x4493b0b21e8da9c839aebb1af331be3e94e68b1466c7c47dae5fa0f15)))))))
(br 220
(br 175
(br 138 (k 5 13 0x6b94333266c51b64db450758d5352c37e0e4ddaf0b34c6b97e68c0d1b) (br 143 (k 3 5 0x16654b4c98b1ccd) (br 133 (br 73 (k 5 7 0x65c946fc6429d8259b4466b5c60a62ad967131bf07) (br 64 (k 5 8 0x21e819a33d57483d1483a332d182638cd509a325) (br 100 (k 6 15 0x34cdf49d0f46d03344c730aaea7ea48c190916599528da066898e391966b9a28398e5119668a266ba0e8d) (k 7 12 0x27a9ba62d119a5fc6466b5d1341c688d18c8cd6ba26838e42d572448c527582639224cd5d5495d5553d688d11a31935d1341c72092324ad194dd31688cd6ba268394483a622d65aae8d1aa8c1284d1928c11e4912a68a8d)))) (k 6 10 0x2b6d72b7075bc8d90f52d1ba8b1443cdf31656a19a689a073d242314bf4c4adace2643c6dc6cc740da228c5197662c0c495829ec8489b35af33))))
(br 64
(k 5 13 0x3fa3e5da2a3ecf56d1345c919b69b45a9524887b2d23292aaa5da1e48a748aa0669ab483a26cd)
(br 16
(k 7 14 0x2068dc551f27465b148198e2b50746552bb0c219aa9388f2236ae95aa944850b5d133158218e894e4a91e52229d7231cdf1531568a4c9e9a24e94e5d90346e2a8f8a920e913043eb4466ae437d5d335522a522608c737da233573778585199aa924483b04b912ad1a98a74f469a068dc55331a71f979bc22668a0e939993a2ccd332d8a2a57641e2a31e3e9f)
(br 40 (br 55 (k 7 15 0xc52751f29cbb0d362a2a539768fd4c4ea3e539761a6c5454a72ed1fa9f2c4e94e8f9761a6c532d152ed1fa98c5274a747cbb22a5da3f53e5b245fa424aa266685acb58d5756d1346d1f4ad27489b3796274ad40d6d574c71bf5530498c9498923155145ca7ecdbbc2d2f) (br 79 (k 5 9 0x121599a665b14a720f15090ccd632cccb83a32bb18f1f) (br 100 (k 7 12 0x11f274c52ec539766291b52e2a34cc78f8bb31483c546998f1fd989d314bb18f1f1766291b52e2a31e3f8feb8bb3148da97151a663c7c8a93a6297634cc78fecf961f4ad2746bb349e912268fa5693a35d9b8f85830c2d331fc894549d314bb47eee7b) (br 61 (k 7 15 0x99aec90ab6c524b1522a599a663c7c5da664e921629078a8c78fe3c9993a4858a41e2a31e3e266bb2b6c52068dc5463c7f67d70cb5d93a4858a52d1b32e2a31e3e266bb242adb14819a665a371518f1fd9f2c254cd548a92fd123c8df40cc7689222a582304cd5c9191e45aaa466ae4c123681b471f0b0568fa89134611fca785a664e921629078a9075da3f77) (k 4 7 0xa72371547c65b1435d528398a8c982bb))))) (br 22 (br 100 (k 6 12 0xbb4551f27a9097e4a94666a2616b2d5747d4f45aab49d226cde5c2c2244d186163f98a4e94e5da3f7713a62976b7) (k 8 15 0x24b1547c59996c515260aec4587d1848b99889464b99294e2cdbe5a83ea24a7135792755b3151f4f498a4a9ec55a29315b62a3635d0734d1b9994e5d9078aa3e19aa9244c115a9eb4466ae429cb5574cd5492241d824553d688d35cdde162baa2a0e8aaa491304b927ad1a98a74f483aa669a068dc5483a373347e5e6f13d5d9a29993a1a73356d8a4962a454b334cc78f88caec9d24281ab6c545463c7f1e232bb29c99ab6c545463c7c5457653a6620f3356d8a2a62a31e3fb3eb933266adb1454c5463c7c5d8df3458a37d0f53a2a31e3f8fe585aaa4d7244bf0fa53ae4c12068da2ad10a144b32226d2a48d19ca3215f1d5149133552224c55cf2e161130b20f514f5332746f9a2c51bea71531547eee7b)) (k 7 14 0x20ebb1a6c520f1518f1f23e32d764e903628bb5149d31483c5463c7f66274c52068dc5463c7c5d98a46d4b8a8c78fe3fae2ecc547c669af1513a628d746ccb8a8c78fecf961f46d18ead274cd0fa368c75699a4ef2e160c153912a2c2d331a315274c52ed1fbb9ec41e2a8f93a62976b7))))))
(br 175
(br 143 (k 4 6 0x6da371512759952d32628ab1ccd) (br 138 (k 6 9 0x87b6d1b0bfb8a42a4898b254968c94b9a9eb1a1e53d3d99937526161b668ccd0b98b5ca9a9ea59a707) (br 133 (k 7 15 0x314bf32c4652587a068da42d1242d744c6fc1c244cb928a746cdf8c8c12cda2335ae37e2634cdf83a4c2fe3248a26659216ba0e639a246466b5c90b451341d26690b9284cb928df8c96923ac1688c1335216ba2637e0e810d16fa1e69a4e35e068d98e236cb35d1341cd131cd2c912119acb9290346cdf8c9a2335ae898d337e0e8d) (k 7 15 0x14e51ad4db334c737d1334d0312b4dd256597e4ad5b6ba0ebb0db67e5a46eeaa5a265f92d90887cac9fc0d4b46ea22972d5d45fa9751486f248525546de31cd340e7a24a549a30334d1badb14609229085397e64b0531256adace26166df1831b0a759c3cc712f03688a30a34992b5dc0c60a7b2117689b35af33))))
(br 143
(k 4 6 0x4cca59b68dc5499a4a5ab4c46e2ac7)
(br 138
(k 5 8 0x36cbf2163453332d0b9bb5c99a164858a5f8db4bda265c945d93659996698a72cdb707)
(br 133
(br 199 (k 7 12 0x197251965fc648db4490a36d72431341c32e4a4862646dae8c8df839392d4c168a044862646dae8c8df839a246490a36d72431341cd13d9a4ad8a310eee51491c68a323c892c8b5574d14290349d21b0936a598e37ccb2d54f3455d27a9ba62a4c9555514d2c9) (br 169 (k 7 15 0x18b2519ad7464d144d070cb929ae305a28ca2683a0495a3268a268392b4651341cd1228d14dd194ad1341c5a35ccb3451944cd341d026f0cd4c67abaadaae9134665a486aaa29314fcc141c5a1a7314fcc141c544cd9eaeab6aba6591332e5a486aaa2ddc3351b4c67ab68df96abaaaa8b8928887cf48ddd56d574c52332d24355514d2c9) (br 100 (br 55 (k 7 15 0x19a98cf44e99b755b4a8cb43e95b55575450cd4c67abaadaae94b5465a31eaaa2f2c4c67abaadaae94b5765a2d521aa8b553cd15b4ada93255745ad5712a2898cb4cd6147d5b5752b55d19a63cf463d5545e58b45a9bea79a2ae97e37d2149e4a37eaaa2866a633d5d56d574a5aba45cb5555179651) (k 6 12 0x2d54f3455d20687a4293c945aa4263d55452328da62968d1ae90f40d2149e4a31eaaa2f2c308fa459be4c69e5a9a2346ba40cd343d2d49d214c64a34cc7aaa8a69)) (br 64 (k 6 9 0x8db5c6fc4d0746456a7ad111b6b925688df898df83a33ad24a46dae37e2683a322d4c168e24484cb9292146dae34cdf89a3237e0e305a3cb) (br 55 (k 6 10 0x66b5c6fb451341c6ba26839a3a1103335ae8c8df68a26838846ba3268a268393f25cb341c8a4fc9741cb327e4b966839141fcb232335ae37da289a0e35c6fb451944d07c491935c6fb451341f962d) (br 52 (k 6 11 0x21e8db5c6fc4c6fc1ccb3448c8cd6ba26839a29318a3154244922638cb2d552609a235d1341d19345278918a274c550912638cb2d48b54922609a2464d744d0734527cb) (k 8 15 0x5fc646fa06d12869bb5c6fc4d0724a314bf8c90f40d1b688cd6b8df89868b7e0fcb2326ba2683969688d744d073474219ad74651341c63b44335ae8ca26839a3a1108cb35d1944c6fb45070d160a7e4ba0e599146b8c768a2683868b053f25d072cc8a0fe58a92e4d10a35497e4a8ee8198e5993968f2c95a428198e599a37d0d74651341cd1e58841219ad74649eb451341c335ae8c96968a2683eb46b93d68a268ca0f8924a8c8cd6b8df68a2683f2c5a93)))))))
(k 7 13 0x13f236305312ce2618251c0cb343ccd6ba0e484c72268da0663b44bf4eccc36ca346ccb668b341d19545be87a9c33656495494f537237316ba3225acd266df34d5b83aec4f4934be66a5892ccdb652d454f6262b66d8f65db05454fe0640d4b1524e942db32e1e43c83ccda60df29d72b499254cb47d47454cf642c5)))))))))
(br 175
(br 22
(br 40
(br 91
(k 8 13 0x1152eca70cb6294e5da2a8d17662a2a6911250966549a25c8bb31515349143058a8a8a95d865b14bb4551a47c65b1462982bb454d3530cb6297653a2a314a7454bb18a53976a5b8889284b3344a92e48a2ecc54545d94e8adc4d229d1f4cd152ec539768aa9462a2a6911250966689525c8c5454d245c191529c54aec32d8a305768a9a6a6330cb62a2a5d8c529cbb528a7196c545465aec3058a53a2a5da9706274a72ec4ea2a53976274a72ef1383e589d2eca71986c53a3e2cccb3058a8a9767b)
(br 100
(br 43 (br 181 (br 34 (k 4 6 0x2ed1f4548fa2b8f14e3f97662a2b95) (k 6 15 0x5552d4f515149575555161662ab699a3e9ea2bb92da4853396aba8faaa9ea2b8923e8adc4c2aeab6951a2aba8fa7a8aaaa638b3484d131ee245490e3490aa2a4a7b612149b52d1f31e3a69)) (br 217 (k 0 0 0x0) (br 193 (k 6 14 0x15d4f52d2b4cd52c6695ab6a5aaee5432cb340f1a44886b090a4d98ea5a3e690fe539764f46d5b4cd4b55d2b61645) (k 7 15 0xc529cbb1a6599965d8d346ccb2ee3a47d3d2eee2690fe539764512196aba3e8a34ea7a6695a5152d5753d334adca93d1b56d4b4cd574ad2288b344c72cc459a2639679527a66aba569173622cb331cd127a36ada6695a96abb95c788b344b331c96a7a5699aaee3f12344b331cc11166898e2ccc7344c1c4dc4599a2638b331cd1b8e3c599166898e344972ccc73071240d21344c7c7c74d30b)))) (k 8 14 0x7f29cbb166699965d9a45da2a2ed554b53d4548fa7a8a8b334cbb32eee1a71f457137134d4c599a6659761fca72ed4a2ed1518a9ea2a5553d4571247d3d456e269a9f2c539768a8bb27b1f456e24b53d454d3b324268a3e63903344c7166819a263f2ee240d21344c7206909a28f98f1dc7903484d131c95a426898f1dbb8b340cd131f124b55d1f451a753d2b4cd27a36ada4865a41eba5699b9525a28d3a3eaba9e95a66e254b0b25aae8fa5699a4ea7a3149dd992d5553d5145d8d38feceee4b47d2b4cd5753d274cbcd8c54578a4b55d1f4ad3349d4f444aaa8a8fe539766293a65e9c62a2a2ecc5276e22ed15c1f1436db22a5d8b334ccb2ec599a665977cb0df628fe539779b0d93d4b483d74ad3349e8da3eada4e907ae95a66e56165d))
(br 70
(br 43 (k 7 13 0x112c52ed3d4cd1f4544858a9ea668fa2bc51769ea668fa2b6514e99a3e5da2b9b17653a668fa2b8f12537cd162a6653891305768fa2b6b17237d52688892e4aea2aa934772224b92a4d1456d6224b92a4d145444972549a28ad971f0b) (br 7 (k 6 9 0x65b14a74cd1f2326faed1517634e3e8a8bb29d15d98c529d15e28bb29d15dcb6c2258a5d9495393d8fa2b6b) (br 109 (k 7 15 0xc529d1517634e3e8addcb68c5a2aba2e6aa2a65a9ea2bb914e62a6631e3e8a889274c529d15dc9ec29c9d47cad18b4513a539768fd5454cb53d457722ed1f454274c55451faa907a28a996a7a8aee6ee2ec90c7d1519ab6aeaae8b9aa8a996a7a8aee736315332431f4548fa2b771124e98a53a2bb93d80c5d94e8a88d9a31f29d153d8bb15ac51bea74545d9214b58a53a2bc514e5d8cd8fa7a8addc0735) (k 7 11 0x1bec529d331a71f2326faed150954858a5391941d764f63e8adac56a7a35e5a2a4d7a2921aaa2a224b92a4d14573640cc74fcd1456ee224b92a4d1457730b14e4858a8a8a72ed1f456ee2b545243554b53d457724cd1f4571242c7f2ec9d314a74571e314a74566a7b))))
(br 52 (k 5 11 0x15e5f98aa11c4891e4629965aaa43f89a4498ab918a5cb04d1) (br 46 (br 61 (k 6 12 0x18aa9197494e479224d72fc5fa445a8fa9994e8f98ab917262a32c10cb31d3a3054e1651962912d1) (br 13 (k 8 13 0x17653a2a5753d27a8fd552d20f15c496d4f5554b4cd456ca1126fc2c7f274c520f151be6099aa72ec336163f93a6294e8a97765c1d4c8fa2a47d15dc91f4f515a092d4f51523e8aee79647d15c48c51fca72ef36454bb22a5dee45da2b4122a5dd948a976454bbdc8bb45683cb25a9ea2a47d15dc9334f5159addc8a97789a9919232a91e4b92323c97247d53890f29ca325c8b91e5192a5133372a464792e4a93371240d2b31d3f17e51a968999b95bbd961627) (k 8 13 0x454bb23e8adac539768a9152ef722ed15b29152ef12454bbbb91f4548fa2b8f2668fa7a8ad048fa2b89b58a7454bb23e8a92d4f515a0daf660322a5d9152ec8aa3e5de26d79b2323c8b55497222b6d4b454d74ad337125d4a91e52152ca34f513336cb0b23e8a95d4f45ad552d4571247d3345682574bb4f52d55515b291529cbb27a96a2b41d9844c2c7f274c529d152ec336163f93a6294e5da2b65c1879304b32e45aaa48ab471e47d3345499a7a8ad948a97653ece6a33))) (br 61 (k 6 10 0x4e5190bf25522891c4790a762aa462b04448fe5da7a998cd43cb353a3e1bea93058ab90b3304c74e8a916519628bf4490f53996d1) (br 43 (br 133 (k 7 13 0x139225191e44e99aa92e49c9128c8f22d5525cee49c9128c8f2274cd54972225191e468aa4b9dcdac44a728c8f2274cd5497222539464791a2a92e7739b1529ca325c8794644e99aa92e72b650f2609725489544cad20da389182598b55489544da25ce3c60966548b36897245) (k 7 15 0x1bec54cd1f454a72ec32d8a9997653a3e8adac6297653a668fa2a25aa8a7ac54ccbb29d1f456824cd1f45772196c546d332eca747d15b8ecc62a665d94e8aa3e21e90b14a74551fc48bb29d3347d15c7865b151f4ccbb29d150df62a662a491305768f94e8adc766196c54cd1f454bb29e6a330df6297699a3e8a94e29d3347d15b5896b151529cbb23e8adac8b83)) (k 8 15 0x196c529d33232bb1a71f45432d8a5d94e8fa2b6b0fe99a3e539195da2a196c54ccbb29d1f456d7b30cb34d8a99a3e53a2a5d9332eca747d15b58659a6c54cd1f29d152ec9997653a3e8adaf66030df62a6653a3e8a976196c529cbb47d15b5e6c9c9128c8f228ccd549730b0f237cb5548b332da228d82224a7508b530572330feb7a668f94e8a97645448a747f29c8caef36196c52ed1f454a7b59392251919aa91e4b9859332ed1f29d152665da3e53a2bb918ab7a665da3e53a2b7118ab7a665da3e53a2b891129ca32455523c972196c54cd1f454a72eea78323e9ea2a314a74572a2a5191e4b9c1865b156f4ccbb29d1f456e36b2323c915575525c9191e468aa4b9c49191e48aabaa92e4459665c9524f4ad68e270635d1f4650744c5fa4251a9666a2789b28d1225394645199aa91e4b922c2c661b))))))))
(br 70
(k 8 15 0xb929ca12a453b445d93a4b58a53a2a4cd1f456ee2ed333449d1a299b14a7457724cc69c7d15c4f2c448e23c92229d72549a3351195d8df4ccd16294e8ad4c609225c8df548a76880c1a665b1533232bb47ca7456a78324295a0663a7e6891947c699bf0735d1334463916549a359cd8b340cc72a4d1dc8b92a4d11823c9225c95268e6c8198e54a7e6892b40cc74fcd1cdddeca47cd73450752d131123c9225c915549a3b923e839ae68a2647d1941cd734513dce0c44eb698a7e83a2a47d1935d4b41d13c1d96a6292b322d0331c8aaa4d124245a06639194555268ee7970b)
(br 91
(br 43 (k 6 13 0xadac4c547d154cca7152bb1628f98a8a94e998c55de546294e5dc7441c98a0f3d58a662ce3e34e2a32d8a32d7653e0c6294e5ddc535) (br 25 (k 7 14 0x266b14549d3147f2eca718a5d94f7116f5898a5da3e53a2a998c529cbbb8a6b5318a53a0e8a865cf5514cd1f41d15c4899ac49d1fcbb314a71a315176b794e8fa6683a2b5318a5d94f7118a5d94e4551fb8c77666915b47d514cd628a8fe4e8cb629075d94e266b14547f27465b1462aeca717653a2b5911647d66639a218a5dc0d2131cd1ac91481976659a683d4cd383) (k 6 15 0xc529cbb23e8a8cb6294e314c15d93354515196c529c83aec8a6913a3058a53976196c547d152eeee314a72ef3615b1fd625d94f3d31483d451f18b334578a454bb22a5de6e6a28cb32eccb34cd353)))
(br 82
(br 169
(k 5 10 0x224794648adb49ca2b3d2d35d4b4cd2b451913599a6658d7315765d)
(br 193
(k 5 10 0xc520ebb29c34ccb6291b8a9075d94e2cca922cc715ad116654916638ad68e54664572c57)
(br 205 (k 3 4 0x3149d2eca7) (br 1 (k 4 6 0x892eca72665da3e8a94e45) (br 25 (br 61 (k 3 6 0xbb4547f15ac5274a7) (br 43 (k 4 6 0x2ec6fb14a70cb62a2a5d94f35) (br 34 (br 83 (k 0 0 0x0) (k 5 15 0x34d1346e8ebc907b78feadaa2b1196c5296bb45459c7d33)) (k 2 3 0x9d314a7)))) (k 4 8 0x236bb4ccd1454968fa9e95ac5274a7))))))
(br 100
(br 43 (k 4 5 0x10322cc734481916639a389) (k 8 15 0x8b2a4d131c54916639a25ae5481a7e958b322cd1ca98f7727a5699aae93d274ad3355dcae6c66aba83921968c79e9078aaabcb2dabaaba344c58aaaa9687d4c67a3352d57463cf72a5b4cd4b53d19ab6a5a9ee54aea86aaa5a9ef2e82db17662a2a454c58e90322d1f344c7206459a26390322cc73448ba7206459a263a3f9b206459a26390331cd122e0c819166898e40c8b31cd122f14819166898e8f90322cd131d1fcd90322cd131c81a7e6898f77e289c819166898e40c8b344c713e245995281916639a3718596d5d55d55453a725acb463cf468c54c2adaba8bc9768faa325ae8c7aa8c55bd33968c79e8d18af15b669))
(br 52 (br 61 (k 5 9 0x18ab9224335b64a966a113a598da8191663b0462aa4d1) (br 172 (k 7 11 0x1034fcc73444a916639a39b2425492a639a389206639a21bf0322cc72d4d1cd90322cc72d4d1c191418b03484c72d4d1c18ccada7a8a889a0f2d5553d457365b5554b53d454b6a5aaaa7a8ae6f8a5b462aa32d5553d45706db) (br 196 (k 7 11 0x22c952a4c73444a98e549a2091164a98e549a2272da2e6ba9e9134665a5e51f4f6aa8ad4c54916639a2aa8952a4c7344125b55d4f483c5490cb5551396d5d55d4f52d55515a9e6c54916639a231c8b2a4d10495d4f52d45555a9e0c4a98e90952688971a28923eb330507456a6254c72a4d118e54a0668d4e1633) (k 8 15 0x1214fca92548b31cd112a4598e6889c8198e68a7e40d3f31cd113ddc5492a4598e689034fcc7346ee451524a98e459a2898a92548b31cb53448ba70cb9eab68fa668a96d5d55d4f5554b515cd95d5553d4b507456ef532daba95aaea5a8aa8a46549aa8a9254c722cb53448a5b5755753d555154b6a78312d455665492a639a22cc62c0d2131cd1c193d29d5b47d33454819466999783a98df29c8b2d4d11966ba3e89a9683d4e165b55d55481cf52d454459666396a68c2f4e332dabaabaaa9559e9199686bda5494e62adb)))) (br 46 (br 109 (k 4 8 0x27aaad24891a2a910656c6468ce44899ab9) (br 19 (k 6 15 0xa332cd32ec6f94e5a9166887d37ca7344b5ca8d747d073451322a968da8f8fa4aeda4e95a66abb95bbb962cc9531ca910659b47130b) (k 7 15 0x40cc72a459b44465662d552465138198e2cccb68d4c41d319e94e62907a8a3e99a2a5b55d2333d27ac6ade99aa32d2731525a5ad571247d154cc9ea5a8aaab89a096d5753d4b515556ca2073d20eaed451f4cd151a6519965dd948fa2a99d076620e96a633d46cc55bd5147d154cc819465d9a665a0f89236699968ca2683d970633))) (k 6 11 0x34ca332ca1acc699466594359e0c2ca728c8f2448c535d82146bb1fc893151f29d7232ca1c1d5227463a2460b14a732da27b))))))))
(br 13
(br 40
(br 91 (k 7 10 0x65b15152ec32d8a8fa2a35d767b18a53976a513a539763318a539764cd1f45465aecf7cb18a8fa668a9075d89d29cbb5289d29cbb45462a2a5d95f1247c65b1515196bb0c162a2a5da9462976454bb52e548a274a72ef9783) (br 82 (br 93 (k 3 5 0xd716666c7d1925707) (br 83 (k 2 2 0x26ccb) (br 133 (br 43 (k 6 12 0x56a2461274971bec51fc68912488c22cd3a37d8a3f8cb22cb326ed632c9b22cb3cd89b2bca318eb322f0632caf34c8b2cc4d95e5196645e0c659664d98e8f8cb22c9bc1dae3a45) (br 19 (k 5 9 0x15a3ea244d2964311261182c51a26095248a747f) (k 7 15 0x1a26b10cb5184891fc48a74344d6218c24e8fe4485c9ac4d10c614fc891fc9ddc8689ac431849d1fc8909a218c29f9123f93bb9c18912b50f35c9ca3254973a1b28689ac4d10c610fa891fc9dc4d4c2e4d626886309124e8fe1ac4d10c61274b52247f196699165998e8fdae3a45))) (k 4 9 0x1be639366999660b151f23715)))) (k 8 13 0x68a246d47c971a6b327b311bf0720e68c54c106d2b5a2c710732cc5548a9908df4a8d3266df43d6618a6b94713818579ae9b0d689accbf32da219abf32d8e7b2424ad215492a465138198e40c9098e8aa6ccb6892b2cc95227030df599154d97e65b448ca3ec7e58c54cc8da9d1f454bb17699a3e41e2bb911b53a3e8a9776526646d4e8fa2a5d8bb4cd1f20f15dcf2c99a3e40e2a544cb4f51547cbbcddde6a5d)))
(br 91
(br 229 (k 5 13 0x8faa2b14547f274c529cbb11f56d33545623fa2a4e98a53976266a8ac47f274c529d152ef4383) (k 7 15 0x2a28fac5151fc9d314a72ec4d946a5a268d996699075d95c47d5b54533588fe8a93a6294e5d8a350d4b46ccb34c83aec51a968d9a6458a73159632d76452be0c20f3d56d514cd6244a2a6293a53976314bb29c65906519764dac4699465d93626ca32cd1f4cd153149d2eca7c4851ac4894549d3149b2eca7be854ae33))
(br 88
(br 43 (k 6 10 0xa319acb26c99aec4da568d91665976451664d9a6898b335ca325e061965daccd131c8b22e0c9eaa28aa3e5d8d199cd4518cd659076993633) (br 82 (br 193 (k 7 15 0x2eca334ccb1665d9a665865cf4aed456f47d154cf422ccbb34ccbc4d4ca1a26b7a3662ab68fa2a2ee6650d1346cc55bd5b47d1517733dc8cb44cd323262c0f1219669cf51b20f5147d154cc32cd39eaa28fa2a35e6789176659a689a0f65a9974639164a952688c722c952a4d1c4824699464597656d9645) (br 25 (k 7 14 0xadcf56f2375147d154cc32e7ab795da8a3e8aa661973d20f5147d151a733c4890cf56f20f5147d154ce6a6915b9eade46d5da8a3e8aa661973d5bcaed451f455330cb9e907a8a3e8a8d399e24d3c5595b90529ca32549123c97226283cf55147d151a733c48a91e5192e6ca5d) (k 8 15 0x11f4fd154cca8a3e99cd43454954ad2bc9518c9123ca725ce84459665d9a66585d94eadcf56f20eaed451f4cd15d0f148fa2a998291e4892a53923f192e77247d154ce6ab28a116a96aa569224794e5192e7125d146a5a268d996699075d9332ecc529d5b5448dc5456c7c8b9b2668d98e959665d9a665865cf56f2bb5147d334574231d2b2ccd32eccb0cb9eade576a28fa2a99e87964f5154cc4867ab7907a8a3e8aa67a19a865cf483d451f45468ccf122073d3146b9773315b5b20e8dc5466c7f3669))) (k 7 13 0xbf25a9e8fa56b143e96a53b5c59912cb09a3e95ad119a699be2ecd38ac1c5f98a2cc8965866985251f4a72d5ae1b45f224b3688c122626152cd34cdf1be5d9a7158397441cb51e84d96adaae95d368fa17636952d732cb96693a3355a2fc5d96ad70fa4195ac511259906d1166cb0bb669a66f8bb8ac1cba45)))
(br 82
(k 7 14 0x11547c8d996c5206bb29c4e8d332d8a46d335d94e7b176225192e4c12a58a4e94e3311b32d8a41d765391f23665b148daeca72e8c5296bb29cd21966baec8997ec51a29d29cf7cb1335d8d644a2a4e8bf6294e116912e4c12a4d122a8f94f1d04869996c520ebb29c4653a32d8a41c8b5d94fcb2e8ae2748d996c520ebb29c8b832668f94e8a9195d8a727515226c534915314a72ecbb53)
(br 46
(br 109 (k 6 12 0x1fca72ec9d314cb12192aaa96a7a41e2ba712192aaa96a7a8a88929c9d2ed45454c532f07cb0fe539764e98a65e244494e5d93a629977d) (br 193 (k 5 10 0x484a92548b344c714959a42549164a9a26388a97703484d131e3a45) (br 190 (k 4 6 0x1032548b344c72064a9166898e45) (k 7 15 0x103344c722c5256636952459a24a98e2ecc52285aaccdf1b4a72a48b3449531c454bb81a426898e458ee6cb38ee9f9524a9166898e40c8b344c747e3a484a92548b344c72425492a459a263c7737cb18a5d8a4acc6d2a48b3449531e16314bb206459a263c2f9789))))
(br 43
(br 193 (k 0 0 0x0) (br 61 (br 34 (k 5 10 0x26cd630c2c13616568fa894549d31465a9c839aebb) (br 154 (k 3 3 0x3148da9cbb) (br 10 (br 184 (k 4 6 0x136b319a51aa50313665b44c7) (br 205 (k 3 4 0x47cc52eca7) (k 7 15 0xc5244cb284b92a44d996d10bf32d1341cd78594e5da668a8a962a3f7d172548cb44da2304a915ad1bed9437da260922345724c55211b44c2d5117ec50f244cf5334551fbe8b92a465a26d1182548ad68df6cbd1))) (k 4 6 0x136b32a48b21e65b44c7)))) (k 4 6 0x40c8b344c71524a9166898f9b)))
(br 61 (br 83 (k 2 3 0xdf46d15) (k 6 15 0x459fe7a4cc8b1287f2a44589551b288b28c689ac722189a30c2d150549bf1d4b4ad1f61699a3e891a2839969d15e609ae639a65f996c5196839aebb)) (k 6 11 0x5dc0c8b344c71132fd664aa06459a263c2c4a913819166898e22703484d131c8b8322a3f94e5d93a62996db))))))))
(br 31
(k 8 15 0x10b4ac77136c7182db2cc326663e94ea789d1622c5b669b04910dbb8903a4c543251a3e93a9ec864ac514e1f4a7629251f48b29c6db7d6649481d3ca75fc6416b1b2cd76256a1c94b522d8e2c4a72ed0b47d9a4948b69b2c99a86418a9a6c455367b12b5797e83819034cd2b14e85c8481a2abf18e6fac51f598ad166df43d03305b62cc8365b4451899aecb5878cb42d9a1376dccd0b8a90b4b426d62859334fd7662c9468c652b81b5c13a5898ac190a3669826d5e609a6c54f6064ad0336d9b1313f25d9a256a5b35764945d97262c85a620c7344cd32ec5453d4b65669a26b36f8b358d5352c59b4e2b07)
(br 91
(k 7 12 0x65b15152ec8f8cb6297634e2a196c5454bb52860b151f20f15348bb2dac51a71522a5da972a0923e32d8a5d8d38a860b14bb4554a2ecc51a71518a8aa972a4cc69c7cbb315153491499a3e3058a8a8d75d9ec32d8a53a2a40d76196c547d152ecf6196c5454bbc18cc34e3e2cccb62a2a35d7753)
(br 25
(br 82 (k 5 12 0x9118e4a9666909548a25391e51930459916999be5aaa45494eb90bf44d664d996d1) (br 52 (k 5 10 0x4a9223fc2cbb182a7454a78e665b145aa5a4890a891969d) (br 46 (br 64 (k 5 8 0x9118aa916468ce44ea7a8f94f190fe790df5d94e62ae489) (br 154 (k 5 10 0x90b153347ca71ae81c5483aec9ea664863e41e2bb9172549a36518a53a668fa2a41d778f) (k 7 15 0xc529d1514e5d8b93058a4e9139523e99a2a4b53d457734109d22616a898a485039ea668fa2a2ed1f457724cd1f456836b13a66aba92a5a52519224b99ea2b891768f9038aa66314a745772314a745683b30f23158240c955257232d074555224b0b1fca756d334f51f455a38f))) (br 43 (k 7 15 0x13665b151529cbb18a8a97653e0c5da6653a3e8adac548f24492260972688c11a3391e519224a9292b9dc92128ccd44d4bb2961214a326cc752d1f29290a069fee6d61e489464a9292b90b3344b2164cbc68d1b090a63a3e4da978fb88892a4c12e4d1c485c9a24496443214c747c9b52f070b) (k 6 10 0xc1344a11ae6087f68ce4609431907f689227918aa909741c9b5d98a53ae4689728909d608d19c85fb047134632344c13c8a74549d1fcbb5490b152599464baeca73157240cd331d127b)))))
(br 19
(br 109
(k 7 14 0x5b43364b5d5544e6165da672d19b3d1a3151762ecc52748918a488e2509125497268e861646e3e8aa345d98a8a8bb31515c48a72ec90b151514e5d92162a2bcb18a9ea2b770cd31e3ea8a7a8ae6e6a5d)
(br 100
(k 6 13 0x2ed554b53d454599a665976a5166819a2638278d7211e460a554b182bf28ccd44d4b0b22a5d9152eeca2a48b31c5999641b46165d)
(br 64
(k 7 14 0x659a6c529d332ec669a71f20f150cb34d8a9994e41d768f8d38adac32cd36294e8fa664657641e2a13665a7a69b153329c83aed1f20715b5ecc32cd36294e998d38fa2a5d8659a6c54cca72ed1f20715b5e6c44a3227aa59751328c79335524e4a94889531582254b35c93d2cc9544c8332da30b)
(br 52 (k 8 14 0x1331a71f4545d8d1998d38fa2a8d2668fa2a2ec9d27ac547d15d09334551f8e8bb17e9eb149d47d15c4860aec892744ab151f4549ea668fa2b8f46dac998d38fa2a2ed331a71f0956294e5d8d18fddd15468bb17e9eb149d47d150c15d9124e89562a3e8aa36d7cb2664ce3e8a8c52ed332671f4551a3153d4cd1f4546293a8fa2b711764493a2558a8fa2a8d1766398a4ea2a8fc76d7b327a999195d91b8fa2a2cd21344c7095629768fa7a8aa36d79b112509826897218e911e4b9304a915ad1c4903484c7182d18e8c1224b93451b0b) (br 169 (br 46 (k 6 14 0x1829fa6283c2cc52ed150891fc48a7446eb698a7e8393d5b4ad3352d51555c4d961662a2a35d76a5) (k 6 15 0x1391c5191e4c118aa9152b91666595ad10b9344891a29d1fc5ca9e689123453a3fd961653a6634e3e2258a464df5da2a8d)) (br 205 (k 7 12 0x65b151f454a7206bb0896294e5da3e8aa3420da228c95448cb9ca323c8a3335523057224471284892a4b93443c922449724b55d455524f5a3b90f2489125c8df549a36546c2c8a94e5d8c52ed1f4f5154689122539464791965aaa460ae444972549a28aa36165d) (br 217 (k 5 8 0x196c54cca747d1518e59a06bb0b962a66539075d93d8fa2a8d) (br 229 (k 7 14 0x196c52eca7237151671f0896294e41d768fa2a1773d4cd5147d15c4a3468a7244a323c8a33355230572284892a49eadaaaae4d10f2489125c92d57515549a3b9142449524f56d55572688b340cc7347738f20663a7e68ddd1b0b0df29cb2b09364298ea5a3e19b2541d134651fbb8a14e569225191e462aa460ae712468bb47d1512162a3e8aa36d65d) (br 46 (k 7 15 0x1454952d555151a244a723c8cb549728ca946ba0e89a328fc7460a7244a323c8c5549255ce5460a7244a323c91944d525cddc50a72b49128c8f231552305738923e8a91f457721123fc2d5129cbb4f5334551f8e89122539464792268caa4b9ca8a14e569225191e462aa48fae712242c547d151764858a8fa2b8912162a3e8a93347d15c4e3d1b6b) (k 8 15 0x196c52eca747c81c542258a539075d93d8fa2a1a73d4cd1f4571e12a90b14a7232bb47d15c4a3420da29c9128c8f228ccd548c15c8a1224a92aab93443c922449724b55d4555268ee4488e2509125497268a2a4f56d5746b95b251735527345457736b142449525557268879244892e4aea2aa9347738f142449525c9a24ad0331d3f34773770f2489125c8d7549a22e46baa4d14574231d214fcd1bbd951b0b))))))))))
(br 7
(br 133 (br 52 (k 5 8 0x304b915ad1166638ad68e24459125998e305a31d2426898e40cd131f1222cd12ccc7c7b2409) (k 8 15 0x41b44912e4449663155268973a12c242936a1a9663a3e22cb32a4d12e7436b112598c5548ad689739512a1e6425f8a96694689a978f256459664da0663913688ad3346698aa9272c1244a4ae489b47722fccd28d1352eca16468d848526cc752d1f15a669a235d82549555c923b9b5848a746d2b4cd2069f98e68e3ee233462aa46ba44c1206b9226d1c48b340d3f31c89b4706812da96aba6695a5b52d574cd2b72a40cd122cb331ed68e88b344c72cf1ec9)) (br 181 (br 70 (k 5 10 0x6baec8912a9ea42c529d1f45441d76448896294e8fa2b8327a99a3e8aecca89039ea668fa2b8f) (br 52 (k 6 12 0xc52751547c5398a4493ba10b3539762fd8a9ea2a8f98ec918a8a93a8f8c54549d31d1f64e2499a2a8f98e4cd1547cc764e3c09) (k 7 15 0x2ed3d4cd1f4544f58a9997653a3e8ae843058a9994e5da2a8fc7462a3e8ae5462a3e8a896b14a747d15d0860b15332eca74551f8ee0ca8a7a99a3e8ae3c2fd216294e8aa3f710d332d8a999075d90f53a3e8aa048aa3e47d15c78d32cccb2ec8fa2b8f23e8ae845d98e8aa3f1d1a65997665e548ac9))) (k 6 11 0x1bec5454bb29c37d8a4594e8a97645089628d78a91353a34465764493a37d8a8a8b353899aec9d166a7454c5224d14691547e3a69)))
(br 109
(k 5 11 0x92a32c5167132fc81a428d98287a2a8fb448aa1ed72422ed9a8ac1ccb)
(br 169 (k 0 0 0x0) (br 61 (k 6 10 0x699212fe4ac514e8f93d6297f19136484bf598b381b4487a42669a6cb2068fa8695996d71216996695a87071214cdbe8d9a666a0713) (br 100 (br 133 (k 7 15 0x40c8b344c7242639a3a1206639a3891a25998f8f13a3e8dab6a5aae99a5689d1f46d5b52d3355d2b72a22cb331cd11165998e68e86d6344c72cc8b27a9699a56abb95cd89d1f46d5b4cd4b4ad57445966639a3a1c18d12ccc722d1f086c69a2b093642a9663a3f831a24596663a3f6b8e8d126cc72cc6bc0f1ea5) (k 6 13 0x23e9ea2a4f51531d1f8e8b334cbb32ee36b1a659916659762ed1f4545da2a8f8bb5849b2154b31d1fc1c748fa2b8f22a8fdc6d6a5)) (br 64 (br 193 (k 5 9 0x659a6c5296bb14f3d4cd1f45495a7e598d78198e44da30b) (k 7 15 0x69996c54cca71ae83aed1f1a3152568198e44da28f8792448918aa9292b9226d1dc8794648918aa9232c127eb9226d1b2848b1a591a3612154b26cc747c5998e81a7e44da3b9b592b2cd0331cd10f244a325497266ee6e24fd2b26cc72cc2cdaf03226d1c78b34acc74fc6bc0c89b47130b)) (br 133 (k 7 14 0x1191e4c12cc62aa45995ad12e48198e598c5548b3689736b2323c982598c5548b3689739b2323c9825995220da25ce0c9c8f2609222cda25ca3e22d8d3456126c8552cc747f062cd8d345612154b26cc7086c69a2b090a4da9663e0d1fb5c744a8a91e64220d7e6694689a978f0cb54922609555c9a2224a9292b934772244892e465aa4d1456ca8d) (k 7 15 0x1bec52ec5da0f1529c37d8a4594e8a976450c162a66539768fa2a5453d4cd1f4571e17e90b14a74551fb8dac32d8a539075da6635d2b8fa2a5445dcf53347d15b58bb286a747d331af15286a894e8d976a5a3e99a2b65d993d4cd1f457369aa342ee7a8fa668a91547e3a0493d4cd1f45499a2a8fc742fd3d62a2a8fdc49ea668fa2a8d026d669))))))))))))))
(br 98 (k 6 14 0x6999695835c954b2ee072f0d73d152449724b6321a2a9224b925b19378d237cbb304c7455033d8df40d92db0b36f9829528a608c73050396c4c2be2a45582bf142c8a5ab493d1b52d64af321) (br 93 (k 6 12 0x1154849085396b1b2cd0f484cd95b2ca48a99ea3e25aa924428d531598b5c6fa2a90c1c5a4cda79bf19) (k 8 15 0x112d3484c11256595a196b5334c16ba0e5fc54568cd4755d4b6a21a27f9e86b9ae2a1226b0d73d0d71523351218a1204c12e4d11825c9a27f268d112ec124468a0e659ae7f2b8d130481244951fcc22d481aa4d331cdf44c2c1b65f947155a8a332c8ca2683aa4912e59a41cb3345be344a32cd82a704f55260ace268c8b4a729ecad1347d19113858b52fe7a8aa3e6f20689b24a527da231ca9152d3335969d)))))))
(br 104
(br 101
(br 84 (k 5 11 0x5c53b98a0e24e3f1b27a9bcfc59a63270449271b1549d89a422e962c70c789a330f) (k 7 15 0x15358c4324cb196649a4644d07a5a2c4e6268fa0ea8939326631b059b26628fc9c2a71b9ca4251c85ab51d216a8ce66251d1d4e6b6a791d2ea8dc4e922273924ebeaa2a0a65499e89aaa69199d2724751149a989949c6e3e51cad4e64a1746d09920d6230ab632c70b320e6289a330f1518da4e48c91c951315a5993652c658e4661e9d))
(br 129
(br 137 (k 8 15 0x2ccd71666d93746d1d5848ea6f494853626cff7b0b54d85756d331126115ab1142398f67fcb97b46d494874a1525898249b5cb3c4adc4c9526488dd06f24f6e246ed248537496c24dd1b476935f0b336cd72d2a5a6e2fe3692a6c579ae7f14d97a3ab79caa76d15264892cf4a39aeb8a9a90ced3728ec4cce92c51210b3ad8d63f927392731b243474dd5e0fe87abcd72fd3a275372146f2dcdb242af6f84e8d662a6c732cc9ca4d8e13b3948537495495058319) (br 140 (br 95 (k 5 10 0x8f19d1b36ce4c94844e98a5992641b1cd713ac1) (k 6 15 0x1fc6d162909214dcdc43d624990a9093d2b552162df5d57321d214b90f4853a43d3d2469bc855e60acc5496690982b714748d66c726e60b6c09ea6d3ab124cad22c56916c9304b32dd52d7)) (k 6 14 0x4f642999215baa4c113f4ce9297a1e909929c831d66b12733d18a9fa16dbad9514845890b54e7a909b7399b8879929cace9e15e63a165996f390db22d3ac95f81fcb72c672a0ad5af25)))
(br 109
(br 111 (k 7 14 0x24d494f48308f316a6218c6498b3ae75318c9398a66a713998931a4a7ab32725cd3398cdc24d4e9b84f90687a149da5e9fa5cc159c6462a3213ac52f4459324fac642ac4b5539263142b46d4f47d4593ab10fa98ad536273354650b578933144e90a9b1831959c4c3d916b186b398c64191e4992e0a79dc656707) (br 65 (k 0 0 0x0) (br 96 (k 6 11 0xa5a68aed057d0f4b54e847aa63a9f1336b91e9723299a4e2761eb309f25d66265394757e479252fc8f358feaf) (br 164 (k 0 0 0x0) (k 6 15 0x6b09f3a93ab323c5f9ae56c9318c734ccd724e57accbf988b32fcd70af5997e18d332cd4f319e9411929ca83332673143c9cc6e2657d3542d6352d7b4fd3349e6e25d1b838539265fc6c59c9e3eb5)))))
(br 89
(br 133 (k 6 11 0xc2a9ccc1169fcc666b549c90889ce4ad3256aaf1824655e58c3cb6a7217d3956d49496621ed572de3251c2f05c4759c326428ea6a48535a995d54e637f2665f6636b2de26c7) (br 153 (k 6 14 0x1169fa3ec71132fd37495539ca6290a92c11215a9822dc7b63aa456a3a63a1e60b1489aa6a0a929ea3f3523f27) (br 157 (k 6 11 0x464d747c12f57c65352dca98790f5a88caf662953575aca0a3262cbcb7638a2dc48ca6b0f1d42929d29e325b8b19ace44593a4f95e5aab5bf13) (k 7 15 0x43d6d0bd87d453912f485be5498e64c64485be5acdcd70f71f26a6282169e979ac5baf6cdb16ad9ec569415355b2de728ea6a8b08635912579394ea3a4293e9b6f95213a44a6c8b2a56a0c92dd6c1d55e49912155252253a9b2f6c4a329a96e8b63854e32af98a5bd6c2deb66b2b67b66c91a5e9adee1f13))))
(br 77
(br 111 (k 7 14 0x14f4fd272725ed53a0890adf539e9539a8af2fe8b989354f553af9354e5192e29ccc6b62757554d31ab99b2f7394765e5ac4edee6f130b8a7c4d63298a92ad27a5693ac9079274afb38afd7af25f6633989cecada6220d19978a992f54d3d56e9b3926b4112fa6a82a2c644e4a6b26ceada3b491928ed7e271b) (br 137 (br 87 (k 5 10 0x5a5530d6ce50ce5311a4c904195b194e8fe49864c2ca92629cdb4ea2fd32152436bd2309e7ac7) (br 84 (k 5 12 0x3278710e1d284750ea5d3381550b56ae6aea1ca524d3a24c5b4ea5293ea38fe498cc5d8db1c8b) (br 83 (k 1 1 0x9d) (k 6 15 0x46c7f0671931b22d6e19c4310b1b2446d22d7e3147f0a26d2455a4746d5ab1c0a15051f9cad22c8878c91f64ab49ca16909d493192a52d58e9d)))) (k 6 12 0x11f4f6375317e52c62afe3639b1c970e69d18e6baa456d375aabc18c678d8fe46d8e2fc98ad55e9320c63a3f23)))
(br 65 (k 4 7 0x5b8af24cb785b7ca9112c7) (br 133 (k 7 15 0x932a4266b51135aa667f58d1b4fd16a743c588ad304c9458935bb7c918b18382455737d3335a2cb51ec45a9e263066eaf04e952a789926d7053ad5163393a938912d55ebf12624e32266c15d4772fca38ee4c52548d3bb388e2c4be2637f277a70ac535fa2cbfaf65ba96ab8b79da66a391d51d266b1623a92673898f6c7) (k 6 12 0x5bc6c7f0c3330bf2a4c64e4c5474912a532438eac70fa388d65f8350fb531851960abc3155e6387518d6edf0a6ce56e3f88da9c8731d52b5))))))))
(br 140
(br 101
(br 99 (k 7 14 0xa897a4e8a39f9b65cc3f4c64213a62ced1348e9e99098de4a12cd328b13a2b4cd4c89938d042b48327d3943d4325149459499281b4cd0daada9dc459e14bd36d494ca2443a763353217a4493aa110eb33164a24a4cced1348e9eb10bb43cad262a89374f4c87f24c4ea625699a991be82a9) (br 93 (k 7 15 0x1313142c4bccc5494c93128d4e92af45ea928b2d2a295a2f93a4f87110e6bac676496169184984727d4f4c916b150692b3029e76b32628b18abd4c851e7699b185998a999182f4a7275669985c8535216ada461d45698b0b56c56c8d1b1fc9f4c93d565312b49da093148459ac5161fca353aa45892d0f54d4f48d59a9228cb1548a9504a72752522e42c9) (k 8 14 0x2f424dae47a3eb1282458c229c8b495628910f47af28f97e56a641069fa8d0f49d1b5e97e5692744d0f46d3e2f552a10b15454159821d62b39294209d0ca6d2b6e2b316666e1532147a9942b34588b28227ccd4c9173f548418874f95a87a649186b1fd79a9a2c2ccc53356213ecd2750f50c957a12d27562a099250acc4c9160f299508a192af4a094245aa69208b1b47747d9a4eac427d62928debd0bd509663298a2c93e9905927d32a0916a908b4ea7ac9908b1126a15066ad3)))
(br 107
(k 8 14 0x608abc84a94d6262a53591a8c5183aac4a0a4ac16d9365e9419ac6c5898216654a8c9b918505524fae6a326e373f12f36e2685c3c24d7e598a15b8c92f4b76682b4cd2ccb7928faa7a8d624b81658d2c6769694d9b9579fc9490a1e4ed6b22d474f149485356689da8d3aa6d058214610b3bb5a2c3fade49a8e37d0553030fa5e91a2353a5b94a2ccdb495462cca3539232068d9b68b17fa6a7a56d04a312d234ad519b68da46a754887c0d3f17b3b48c599b654d0452496a36a89b60610f03408819f89d4f4cd909b626c975ec9562bb)
(br 95
(br 83 (k 3 6 0x19f2bd77212f4db) (br 167 (k 6 14 0x54d8ea4a6a90935ab8c791aec26d8eb1c4d0b216b1a725d8c72ae314ce3254685a46bb40862aec7e55d5b0a35d99a58942608bcd5d9259ca123ca331e733b42c648675dc8cd624cbb176c728d5b03) (k 8 15 0x8fa4685aec4994659a164e48327e2691b1c4b539b8b5a4e70a36c0c3c91657982db2f49188e4de72898cd4186b47d134c53f2128a9089322649b6d232cd03638899268dc0d460753edf58d2433d2b4638c71e6925353d909b68da069914d4eb1a9eb2576206bb325471b690a6b7d6344e4fa90d358214289b1d2119250c0d9b410ad5093e64867162ad4e428d5a4fa8440cd6bc966c963856a8e9918e90a849093ac95783ea0441d663e9c4568fa4f93a6389da8e93a6f574bd0759ac49da0685c8438a42c95d89f325492f464c84518f649a859a40cdb28e649769cd244ea5a810c981a1689c858325)))
(br 131
(k 7 14 0x36c4845347ec632506bb0db4f8db4d4bd484c92a576c51a68f0bb69a6c53a846994e5d95e34ccd54854da458dec66953456d93ead15e6485e8b13064aa697b4c96f25e9ea0d1c51d63b4b1aa2a16ad242c96991334dbe4ec43a5e58a7b3f4d453c8563125504a737e76db10e57b4d76b3)
(br 98 (br 96 (k 5 10 0x2687a468ba4ea7c36cd3898ee4ec98d6d255994f0f01f559c6a354d4b49d598874854ebb) (br 84 (k 6 12 0x29ad344d1b36c10e9b12c7b69a1e48d035d98e44d23a09bc2f49d2b5a6879665054f6389b2cd769909f9ed2f46d2336d76a7) (br 93 (k 6 13 0xc549a0815451429b6bd9887d12327cdb539068590a64605494c84ca746d909646d89936d91989a44e91a0aa0d44d98af47d09f539669d2b53281121205668f9367909d2153289) (br 99 (k 5 10 0x9f36cdf24c49a64b353c569669b2831f12626536a7a3ea1) (br 87 (k 4 6 0x24c9b504a7206c909b8194ea1) (br 78 (k 3 6 0x25e6facca7284c9) (k 7 15 0xbd10691acc1f4795983ea7c9326c5d1b52d5888f10a44a7d7a1e55a2ccb12b5922f542d317a325663c8da26e358ee9f23c56a8e64a6c589925eb6cb73f8c92850b030ad27cc95994e2f4b327e9e8fa1e2ce0697))))))) (k 8 15 0x49672b19924fabd7b0fb570750eb633255e8b098adb3b60ab65b8c15e8c19a9b70f1326496e2b2995b52522c7d608b75496f2d7474dc932755f0309ea634758d5b48cb195ec9cdd2fb596f272a2b0ea4adf4748d2f9290b61c4b46d516929adbcbd8d6adc3e9e4bc6b56c9ca8b47a0b4c56cea5392615cb71b67557c5693ebd588bd36d12525211124eaf53228aaba4298ce497c3d82df13948e4aa0a1e5068e505252728309d92ab547ab8a3a78a3c954f505359794f0b43f18d6e43cad20dbec7))))))
(br 96
(br 98 (br 152 (k 6 10 0x634ec2353e58942891422cca144d643918e691492065a116faaea3a46a42991ae89a3ab6942be83aae9414ec655b4baa9) (br 164 (k 5 13 0x14f3b4cc23577250c7bf89d6352d1f6e2b195da392341474d72826bcdcb8a3a6b947a991b13) (k 6 15 0xa6c7eb761134549c4b08f254e44a75e54f14f2135cccab213aaea6450a835990c94839aebc97935d1d2a643371b6c2899ae97957e6a2cea6928792baa6a3a992a64313))) (br 107 (k 7 15 0x24281c4d4153d0747c5ba16a89922344ec84bd4fcdb9c890ade832504bacd1b28c4992e8b5090b4e48d284fb490db32450a5a4699337a486d9163e94eaed262683822c6f54abe57e6b49a0a245e95d2f73a2dd353243d2d48d2f70a27e6dcb45a95245a36da36cbd4fd21268af8eb1d2929fcb4bd2c846d752d328bd9289ac4d3b23a9ac2d1b2f54331) (br 131 (k 6 12 0x93058a273351662a0a42b3131599f449899a76a0aec9f11ac959c94505b6908db92afc1528b85864c2c8b599a6a1) (br 146 (k 6 12 0x5448dc9cb70c92c49f1129d698c9af8c927d6e25a44a9f393261657cb71666d8c963c2d7e57d6d42c469942ce16bf50c4ca7) (k 7 15 0x1b7494844c91d3249f5994e42c4748d2f67251eb254a8251c6b1947da4949bcacd4216b53d5d4cd66389be284fb4914959a9edb131b68d89ca3a879922a90e4fa2496aba6516d9ca3a7d0b54cc63d2e165ba6abf1494d5123b87d3288d5fa8459a9e2731)))))
(br 100
(br 107 (br 129 (k 4 7 0x16e9b8de54d24284592b546505215ac94c5) (k 6 15 0xdb4850b04b4896da36a342c28db73327d131339face62227312cd410a8cc4b1505b6899e889b6cb392a42b5)) (k 8 15 0x2ed232469b146b30da3c90a4e93648b6d2133426d0b6384da6645a86060a798ad4929475145ad4e62a0b1c5a8f24295229d4157b6c92af2a0c0c224b1698da16e8b146996386d578a15494f49598b30af1e4b559c953190c4c819b62c5662359d1343c9234d17669a746da1699cf6420e669b6d232cd21a08909214db4ca490343e4a53abc26e96a6749819b6df09b48436a6749699bf41898a4a42d337c9695a9092325988d326d131dc4cc6334c835db6c34cf2368c24292eb3246998de46da6a98fb143c8a4ace4a8f8b74c4c59091f1b7254fd215a91f2d552484484b159c9576cb0b52ed521a6c52b5252265a9525d9a73118b511a7496d93121699aec4bd24a9176af099cfcd32be62a8ad56634ccd1625d952578d342cbb4cdbec51a666a864307))
(br 84
(k 7 14 0xbd1695e83fcf56d9692d2cb2c999134b546146b55db5c48a1e839aec514e0aaa4b2e261a7139885db2cb32860e2265ead429d315a93752606a16b8d741c34cc74dd4189a628fa0e6f13d53e266ba0f3313632a0e98a3e991074fc9d2bd7650a9d8b21)
(br 144
(br 76 (k 7 13 0x142216989f420da69393e87a16a192b2c1f5962cd3632cca1624f8d6d342c2d4ea58926b35094e1430b5ec8d5fc4c988ca19c8332c9f50c1c43caa5e8a52268fb1d423c90a4b9252848525e06489be4e976c5) (br 72 (k 4 9 0x9c8cb3c9f42c8f265a3e839ae81a8463976c5) (br 98 (k 4 8 0x15e79564bd0274b255474d7a48f2a1) (br 80 (br 107 (k 5 9 0xb0907b4a4a27b259c84e97aa8c951fac93998ad4aca92cd) (k 7 15 0x5e8d37050b9e93dbc93992a620d33d4c52523a4fa6c79b4931ac845b4cc71bcdfa487513b1d27d7e2cd4f13141699391a693a269f43e4a44d9a5a8d32d4a3c966e272a396a5ea93259889f272c72d63ecb041af451a39473a8b58e93f07)) (k 6 10 0xd49f5812946a4fa6919592d849d87d4399a1966b966ba1e57b590bf9e87d4f439166c3390659ae793eb4aa089eda5412c85f9e46d335a532d24839ae20e7dac85f9f672a497b31)))))
(br 107 (k 3 4 0xbd2665193eb5) (br 131 (k 5 9 0x912f422d064990b59a66bb0bb5e9665268a2ee66d32bc489764c93eb5) (br 98 (k 6 13 0x184448d26d2b42249926c936d89f2b58e7f13e8521649a8e9125c929224c92f0f15a4fa1e30922524ad2450f89b7caf) (br 95 (k 4 7 0x44d3927d3510b89b1c2cd338faecaf) (k 7 15 0x21e99b4c8513969a1ea314969a169ab1c265414e58e28ea8a72c72270f1264a42c50c94c24d50a24a3e95aa3a72c75163e48827cbd92a3ed3518b309196a83255d93d2a6bd24b715753f4d438b6d6acb))))))))))))
  · exact (br 138
(br 131
(br 133 (br 111 (k 4 10 0x5ad5b20d7360d6327f5754d4f1622ad9b33) (br 105 (k 6 11 0x12126acd161526429494720d619a8db98cfd532422f254ad35b5266a98d2c2b56227eab2bcb7669b7372a690949586964959b33) (br 102 (k 4 7 0xa9cfcaf14758cd7b08ab2dca7a7a4b33) (br 87 (k 4 8 0xad0bf23d263d95639966b5) (k 5 15 0xa98e6b5274a9242add8c2d4a52148b274a968d26c1aa61169360d532990659cfc2b56a4e95333))))) (br 153 (br 89 (k 4 8 0x8b29a54dacab1e4872c4bf) (k 6 15 0x15acd2dcc528eada3eb08a489723cc3b9a6ead0d64ece4558fe5bb5c5b986836690e5ed6b2ae42272ab588c8aca5adc59b15bb6a6e8fa633951c5bb2696d3)) (k 8 15 0x14762c97d6c90ae2a6dac30c8f54da639849b4d1612647d6cc32ce3e9b8d31fec64fcb554c5ee7ea9d8d2e2b73fab8c920d5358dbedb12f60c8719b71535a6cb14e5f8ad294a9126b12d4549268715a6696a8b0ad4996a8f0961ad5a64adc3d94935abda61211c475a383f94235962cd274b54c6722a498ce5498e8b6a9224e6e7f13aa4a6e372626d0d2b556b4d5622cb52dc24c99568b1528a52859a15a8e9fc8b3253a474c943b4d974b)))
(br 143
(br 105 (br 141 (k 6 8 0x59ca5aa626ebe5c55338dfc5f65e5893554d9b5b27a3c9b651cd766d244e893568559e4b15a8ad27d9acb) (br 153 (k 6 15 0x2ac36cb1569ae9316290a7c1b69edc52154e6e2b4c94e57758e9213a3fb6ccdada4a8f09f4798e5994c27d1667c7f6d8d7bb26ea48afb6d4b487767b0f213f4954d9a90962b724b2f) (br 169 (k 6 13 0x135bd8a9556ca264a2a96aaa7b4d5c5965aab468d5aaed8cbd996589122956a6293ac91273a8cb22532b8d1c9e863ab4975769a36ee29f) (br 177 (k 5 8 0x2f2cb5fd49167a2a425ace4a4acf3728f272e32f) (k 7 15 0x5313e29a5f498d62b536c999c4d986549667b4bc19cda3fa3c55932a6abe1264493a7915a428714e9aee2049ad5455693b716d9394bd695057958555bd9652ab611675e67264d7e423248529aad2f29d6455bae8669924ea63392b456a7a6d98b712c2aec742cf456a4a51f58d474cd9c88eb366f6513d275928ed06934b2e224ec4dfd7b575672d2bda42b3cdca6a8aaed6e9773))))) (k 7 14 0xa945a4eb531c2bf335cd9a548cd4bd8263c6d532e74b18e4e89d4995239a6c909494951b6389aab51d66b0cbd93626ab58d9631cca599b5330cb3938a998659c9d35608c9d2c4f95b532cd8ecb16615a6ba3a79224c94e56a274ad116938938dad5522be628e73315a9c9af1b15a8ec9d9adb))
(br 146 (br 129 (k 6 15 0x13753d3f06696a45cdd4f4ced25a4f2c493f9493342e92ad2b6a78b52754d9b9665fb2456d0b538539370ba78ad314a5275670f27e2fd9a4b9824fd0b43da6d7) (k 7 13 0x4f48f4bc97b2d7f59c534cdb4aea93a7f372bec2acc56e7e2b73f698b335ccb878515abada7ed39b8ada6d7f1ac832cc66b2cbf9382cda79b1a6afa4f85b5b6c5f9ae638c52dd661ae5fb15276d8ad20cc951c94a92d71aec2acda73313150452b2a98d24891138927ac9a3859c3d57a78a7accbf182a4b5e662d299b4cb549d571a6ab99aaf3066f0b)) (br 152 (br 86 (k 7 15 0x1fcc3314b72cc1e44f81a4e2accb3f83b32c99a6aa71fc9345933338d732e36b5192a7966970db2569225ea12d6529c8afd04a154b044bcdb30d0f538d624d36418db59862c0cb346eceaf0cb35d372ce5e2a67a196859ae9b9fcf24dcb36db4c34d9659b1c08b9b966ab2d264ca42aa65a6b1) (br 98 (k 6 12 0xc12a41834f87aab7d0d72fe0631e165998669854b04df34d1b6d94f51d414fe671d059b0e8da25a735eda6d12a2bcdfadada4c853ad4a9d04a1548af1c92eaa5933d) (br 90 (k 7 15 0x129134c11e599136479665f92a658742ccd3649ae4faa53521eaa8cb9c90f556ba7d0c9189b8956a7254cb858afcb90b2accb5b8dbaf84d91f5b2cccb699792a5539acf4cb8b39a9a613328c2d352169aa04b72944494e5b996a9c4b7253d4750499d855dcc86996eafcfd3d53d5d55cafaae55f4a4f66a69bc8b8d2cdb179ada9e53c0cafd9e7257d931d) (k 7 14 0x34cdb2f0a93a90eb12fc2c4b76f95e63982950af31ca9a5a5e5f899b04df29e61a66c74a8a1554bca9228552953ac74aa92a548f25f4b12644d1e4a94e4aa34cba166df31caf34cda1847925d032a4af3acf43f92e578bf609415483cb04a94a9f4588c9264a95b4a79e96d3e887264a9666ba1330330d2a85)))) (k 6 10 0x27a8f2dd563357548516d330c53d5f51d4999aaf0b0c533666db18221da65a8c1334b527ac5a2cdb9986996a9b36e4303)))))
(br 102
(br 158
(br 159 (k 7 13 0x10fa1a9e19661aa70f538d324dae9ba7231d576f95b4dcd753e07190a743cd781aa661a66698b59af0336cc34ce862870f54d2165c94b9ac69992624d9681894ab254e94d3aca4fb037d2d58a1173316e5ac0c81a4ccb858c0a5eb2ab30f4cd1b57487ce6872b) (br 166 (k 7 13 0x12b475374654727295a4a2731347d2569ccca4953aba8e59d47958a49b4a58fa32314a532c85ad48fa16c755f325e4a96655955f0231d33294b59cc6cb1a8e8ea7215f5f5b452a74b1acf0b3165634dae46d3334c2aebecb98669a5d352963e6654992c84bca5299850afac5645652d4b296a5f9593355e6e9286d53e3253ca92bf495e4b54654b03) (k 8 15 0xdb47c8c8b8c4d1949a3f1b25699a72c30c58991e6b9338fb4c4cd214e626df43c153412d6264cca0c6e3e928abc6d038c971164691d57952487996315421eb4a4cd0fa0a6519bb8c2d258921c595e46168250a64a2a0719d0a94699652d54f81a724cd394ac499a685ad6364acd729e1e46499d048d2d54a28ac696aa7c0d1b2570f2e3331038c91a5aa948616aa7c0c5aa571b2b29ca57332564ec3cc4a728ca94a237ca796b0314a9c96a65a571b19653c3cbe14e62926b553d3932ca0a325aa94da13389a32d31134f9ae9591322d6b1b43d2f5b)))
(br 142
(br 143 (k 5 9 0xbc93b5d4d446525aea9250d3330d0b34d4a514859b77b18669ccd82304d330d2f27) (k 7 15 0x26aa4a871b43d032568194b8992b8d92728aabc6d0fad889aa4595e492a0f59b2b141833587a060b5ae94a60a7f03484b0c9e5655d2792a6e4855b899214ad254dd3950e0f0b10b699b631469a075b2f25ca734d15bbca166d152a50ea3093a62b062618b79164256f21d56a9a965ce9e45355d5d6f299159b292a5aa6ab92a45969a52d865618ab2d644eae64b33))
(br 146
(br 143 (k 5 7 0x226d75bc2955a6092e50e8f271a66d8d35acdb6b93f33) (br 148 (k 6 9 0x13f95a8e2d260ab4d751da7332b66bae253543958c6cdd5b16ea1cacd79f8d72b583030cdcfe5681a170f) (br 133 (k 6 12 0x34cad2e6661a4b9908d332e1e3164ec1169998992e642879ec4ae1e93d6c50556a696218269b149d4cb1243e32a526695a6f07) (k 7 15 0x30cd329e5aa570337d0f069a8693652aea1a9a54d834d54515a44e566bd358a15a879ae61d088758860cacd32b4d713a5925687d94afac6b218559127650e487b729d20eb121e6bae3893c94327c3154395a0c5158a3294e588f2ad1a690b5c4d56553d59558a5b8c3e92107304d325c7bb4ab2c56845696987a923c91a9d12eb14c89d20eb15cccc26ed399ab643d27a184658a58c9cdf9594365a2747))))
(br 162
(br 143 (k 6 13 0x15b9cd255d36d5358c47a7cd703893aa6b4c8b29aab30d2e525392c49d52894ce42792e9f1a64bab4d760c6c2ceb0d1d2f8d9b6a994941e9663c845294332cdb30efe266db46d439ca8f27) (br 131 (k 3 5 0xb1315a73325321) (k 7 15 0x2d2a48a92654962962d399a064bd391529cd1e3629a9cd1e4228e99a86a7ada51d3935eb6ce9ecbdaba4d599576b6971be1ee07692e6909aec6b04add2653130c6ab36735cb18da1e9fa062c66e93851cadadc6d0f49d37628a189f32eb6a3a7e2c5af1b49d0f14735e9a6555d9fc0e5319)))
(br 174
(br 154 (br 140 (k 3 3 0x2af1b2530f) (k 7 15 0x41aa6a3a429cde48da73670a9a8e61de58b99893a737943d67858536f260c6d3943d6d94cac89b5c257332d4c752ef2b3a429fa1e6bd3c58a5685a1f430d39994e4e4d790c1c4cda6638a58d9535064e41ec31f)) (k 7 14 0xb4ccd39165bcb3a57d4e59cd72eb7985ac32b08f35d6abaac3292669fa074f12b35ca799a534925669a7e8da4f431a690c1c5d6531915a6b8b1a86659b661cad472750b93899c9e722d65292b495858590825526859d49998529276371f))
(br 178
(k 7 13 0x186c12961e18ac125e4f2b26690c1c36c8394ad399a43132c64fa4e57e7290a531f02f2b4dc462ac34969cce269589998abacac6066685b32795a45d6669fa6f4903de37225aad32981899a97295a53912b35d8a284d794d249ca92b498b07908a3c85398f979257395a52918a4cd538fd248fd0c95cde4f4d)
(br 182
(k 7 13 0x1332f30b2669ca3729ba90b5294b1bf332831b60485c858a4cca3a16c6a73271479998f1b21694c3e6b2b1755e5492076999a369c8b4ccd399084ced30337d1b485399481ecd716e472bda73315f6fa8e95d2c635396066663c6c94c866b1310f9a9359496319011b299aa92a9a5ed39986bcd64307)
(br 186
(br 135 (k 2 2 0x14b2b) (br 166 (k 7 15 0x5e53951cd7999335c4d751d29505398d97b81c4d2710335cea3084acd53a24d359495f4d54e5e56735e16265592372962893cccc75dd3556c81a9cada6b29a4cac4d6569b895aae6bc6d279494e9c91b4e61719273071272d4c75a563959ae18662cad67a594b9c88d9872b34d3935e671f) (k 6 10 0x95a0e47d5369ccd572674b4fc0f68fad557adb0a4654a9fc6ca4a725258560869aa661c7d2e9ba7f27)))
(br 190
(br 143 (k 4 7 0xb1a573331d4b4e42726da6ab71b) (k 7 15 0x2069c93942e364ae42b556c42c9c9832b29d818d885b0497879379089fa5d0758ab73512685af22a6b1ad32b5853f56d4f524ada9a9f983431a690c1e6b3327290a9ad0962ade14c69332672b6f92909d306566bccd81818526672b4d5298da1ec5))
(br 194
(k 6 13 0x878c58dc6490a371341c56d4f172b4d7d7189ccc93b029c9398da431f23683a6ec08b89724c8b9a4af31399a4e0acab71a6bcce3e0d72e499b9ac2a4ccd412831f26b079088f9d6734d)
(br 198
(br 154 (br 140 (k 3 4 0x2ae63c6d0f) (br 164 (k 4 7 0x1bf33266a3cad290a593a371f4dd07) (br 212 (k 6 10 0x49c4ce2649e3f690adb4e04bba9ac0ce456ae54134e4fe9a4ad1f44e725054d5cde42b55758e9b29) (br 218 (k 5 13 0x16754c4ce9a62a72b3a16a3aa72b2662731b95d6c90c1c4ce9aa9c7d37) (br 98 (k 2 2 0x23f69) (k 7 15 0xad46c999628594d58e532b2576711335e669f82b57199963138da4f5b23695a1f432430724f372369395b1f25683875107bca74fa5892b4dd7194a3fc12beb3aa6216589f51fb4b1216379a090b4a4a7b8f349faa64dc90c4d1fb4b122b652de53fa093741ee22528fa5ca54ff824d)))))) (br 90 (k 5 10 0x42d1f2264ba0e8f881aa569d2ca4ac95a47f6a6120e8f94f79654c5) (k 6 15 0x3a94e8593a47d524ce94655a595a3e46a829b91fb4937ac90744f222d2accad0744ef250451f4ab4abea0af32b267375bc8d9b71f56c95a829b91b8fe569246d2747e32c5)))
(br 154 (k 7 13 0xab10f952bea995b57f2a56c4a6b6c129507d6de485a6694b7b71083a574b2b5192d6f34d1299c8a1a3ed3998c51824bc7c5ccdb9592b5f997494de4e2a72b50e1f690d399a4e6d61e47d5ba527e8c828e79a6de5198da7287e04a9a3eb39694e567a694d4fec2a79475e46da26d74e60e47e6f21) (k 7 15 0x14f295a94a14a295495091a5acac69c1d8b610d785b3a8f8619993356853e072b0d389a564ad1381ccd1f256bfa3ec891fa4c845ee5727628ad14e859d493a56c512b35c29da9474ad8a49d5b2912762b2a3cde56b690a5cac99adea3cfd4346d1f4dc89a6e8fe44b496ac8e558ad091b47ef38108594e8fed449ca1656f26d4adb4ca56b39)))))))))))))
(br 98
(br 144
(br 142 (k 6 13 0x29b4b293475e413b4db694dc2a9ebcccd454d4285522dd8e3253f5a8b36f8a3acb49555832b27ebb85ad34b3616273d133609a66bcdc2cdbe2274742da707) (k 7 15 0x9d0b236982a2903207592078151429439a493264b5255702a2e353b251411af33159264c9a0c2e4b6d2ca94adab0a9e93a7e83840d3a608d736a944c9936d15e6b859a3a924cd654592d3443d3a4696d5854f555074969a29abcadb1347d3794cd48f91335d0f4ad1f11369986a5bb889ace92b4d0f37d03598a92243691a4e8fb494a69a4ad454967f3d))
(br 96 (br 142 (k 6 15 0x9d1843d13a42f4a991242a87a69225a91138909da0aa481c650f103226b2b50df998a5a5ed34ce4e87a374504cb4e668d92581a1f8d) (br 162 (k 6 11 0x54ab56351cd718d56899c4cdbb1aaa34e8e23edb6bc6c2b42349d6da7d4769a372709d2353ea3b7c24adb4bd670f) (k 7 15 0x1531356d2947d4911334cdb4293a5ac6cdf4fc47ed3270a7b4c3c08d2858bb49a7132fcdb8d9be9f94b87e3423ed399a4e34e1f750959af3381895a8f336f84a9b72b51cad9392f9f86dda61e1554ae066fda53f1b70fc6894ab24cdb498b02acdf487a76eb25))) (br 180 (br 84 (k 6 10 0x43cad23681a1e23687b6d1321d5b4517d43e8a9d25256d4798a6e8391b49cdf43e6b6d0db49d1969a366f9132fe074d) (br 90 (k 6 9 0x18137c5698f2729a4a55b0329a5886d90ead534d2249274ccb344d1b137496facea9b0364d1424ed346ca6b7cd22491335) (k 6 15 0xad53456d37596fab6a9a2fb7199b4ca6cfcb6c9c535a71b2da4bc3c496fab6a9ac713141eda41c64df4fa51e9adf0a3b4caf99a3293a3663a1e9d))) (br 84 (k 7 14 0x2634d1318d87d46e664acd781cf44d89ac4cb136c20e2641d0e2cc98a3db658ccda61b697962d39386d96683ccd2722698c6dbe2d67b52d1b2ac8ca3a64a6246dae95156254bc46d278ca2626c6d2b4d798b6cbf27ab1818db166b695b29e7a56cc61f45) (k 8 15 0x2f624d5932536a58f61ecab29489a5e5fb253b031134c6071b0b1599264da961928ec0e2627c552744eacca12c5b623b134c636df23298a3e8d8b327626c70e22c50a1668d1f4af0eaaf8dba6ab46493238a74620fa568c4cca747a2b44d1f452a7e83a74aa3246911aa6a65190852b499acb52c4a3264a77022327d534a1134294b341e266da74b124831149ccd948ddec5893a34a32a49244ea32ace04dad30b34fe8a1673d06da5ea392a58a6e068783d9629b21c9d2bc8f6990359d15920aa29059b7e7a69324b110fa2843cd798c0c9fd167a4953a49d45a69244fd4755d5f98889cf68a4693a36d0f21d5a06b8eb0389a0e98d169a43e4b9994912b5)))))
(br 142
(br 143 (k 5 9 0x50d3330cb31825ae8585296274b36d84f942534c14c526b529450d2f496b64953da6a7666d3) (br 133 (br 86 (k 5 11 0x1b654a969ec0ca589daec3d1b49c27aacd96628ca0e89b0a9a94b39) (br 90 (br 144 (k 3 5 0x4ad4f27f554f507) (br 156 (k 5 15 0x20649966699035753f46cb7304df538ccb0f0331d1b34cc118259a9f3f37d7265a6f3144d07) (k 7 15 0x21e8da4e4920e4f53744d07bc86fcf483de49dc49e44ed6483a26254a732d1341ef2224d2127a6c9444acb311a6b35d13d44ebec913331d1b075566630349eeaa912a9b9314fcb35e4c99ea4b992b240d2732cdf5c95d4f55264a0f8d2664fd3350d3d1c52581a1e93e0427572c093744d31625a92e512c1))) (k 7 13 0x1b65f8df36e562fe3289a0e44d079ca742fd1352aa4899199a9332864a43ca152cbf44d4ac11822954b639be14ac737c2854ac1959ae2bc9fb4cdf83c842fc87549651848760883ce5212dab2b04486ce4391687a9490a7a3050f35554aea6693a1f254ea348da06595a1275821bf2b304d741e4295))) (k 8 15 0x468c2c1089a091aa90b389ab6a185bc0cdf98a6e37e4a4c5a6b52b4958c123cbf2cc90a734db698b2cd7940d2b43eb644d8b5e69e1036098e8daf31343e862f2d337d2b9b85cd5b5993f56e86c5d74a11325a9125c942c11934592a741454e667432436d2dd1981892a63336f854a8699b04df4c6364c5198792b4c4a294399c0d0fada9c37cd35a95a226b93249998ebb9be34cc732d7737e328da27454e8819be56e269d9c834d3b4d2cd854fd3735e424e51205be2452e63435156b031434d56aa2c6d21089d7cb74d56a4eb7d4f3d)))
(br 90
(br 158
(br 156 (k 0 0 0x0) (br 154 (k 6 15 0x262208fa348f244931bc94a2a4795c8b9c6c6c2ccd350e6292c3c5c952bcccc2e5892a4892c61f810ea4ff36b1aaa6ba1f21) (k 6 10 0x21e9f9bec92ba9f92e42dbe2870f2b4d781ae44fd5d5ce05591be40d0f948f2acd142ba81a82b92ba79afb92448a56071321)))
(br 162 (k 6 9 0xa72c453962a91e5890df89a868390f98ca4998dfada9ea18df83ce41be87ca53a2870343cafa1f3353962a38acb4d214a63f25) (br 166 (br 146 (k 6 12 0x14e6914eb9256893244850327d552b56f4ed655b1be9fa4ec6abaacb3264d1c36d6744da651d3390c7c5ca7f29) (br 144 (k 4 10 0x11f089d1ecf915854f4e55535c9493b07) (k 6 15 0x44d1f2522bea9de63eb9b0a296d3adac2aaa8614ac19586bca4a752d0b5d6631b0bf639a6a5a629bc9c9f9299c92b99a8edf))) (br 170 (k 5 9 0x4a494cc5434dd0724256a532524ab12424fd214a64b47036c954bd831b25ed3236a9c866b1f) (br 174 (k 7 14 0x4ad330df95d6c95d3d610b989b7b2925685a1f431695e63694a72939795a6422b58e24e90de73ab0c7c898d790a7eb09296fc1c11360aaf298d962699be87a3f3126690a26938d795a5e54e6a274d356d0f49e869f8c956562325992e4bbd668e4fd479493351d2153e3f25) (br 86 (k 4 5 0x1351a55924e40d2792da493a1f39) (k 7 15 0x34c90a7295962df43c47d29b4b5acea42ac834e668da4e87dd44c4a58da4e6fda5213522268fae57d5a79ac2ce4c69622e6f257d815f672b0e766a37d274850f4a45d6066fa1e9fb3a938d732529b4a4325b2a349493f6ba1ea39b4c08df4fd2714b1b43f1ade929d688fa42b9104879f7521bf2b43c9a4a83913927e3e83ae49fa4f81484839e489ce92950490d64a511381193690b94a6eab4e364a9d)))))))
(k 8 15 0xa747c9393d81832da633a86b7cf4872c61e4f56f19c936f8699bf3347ed29d03393e64c2cb11424f9923b97e325673363a1e26681a4f0b2c449a75a642d474cdbe324a9b4cc344d338fc84149959aea3a6b2149d0f85836a64b48b29d234b99993313f278fb044e90747cb31350f4fc16294a1667456984ea16d39389f8be4baeea69669d5a60624e87887d65669f927b4a758e2164b93b134bc9336c85c3c4ea5253a170321697c9d82ad))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, true), (112, true), (146, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, true), (112, false), (110, false), (132, false), (108, false), (134, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, true), (112, false), (110, false), (132, false), (108, false), (134, false), (106, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, true), (112, false), (110, false), (132, false), (108, false), (134, false), (106, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2.main
