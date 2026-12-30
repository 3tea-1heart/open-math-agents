import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4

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
    ClosedState 116 238 (0x400080000000000000000000000000000, 0x15c775504000000000000000000000000) := by
  exact (br 92
(br 103
(br 131
(br 93 (k 6 12 0x11aab21c892849b077699360ee912749b9687726cc18dc5c45d254d9124ec34298c29284d666a3a22631cd830a120637732163fd8cf646cce9f) (br 125 (k 4 6 0x2a44da331b0fe578e641ccc41a668ca36bd) (br 105 (k 6 15 0x26c488d24691b52d2b478318fb2b52d1b42d0e1dcf62748d5789123d564daa490a1e8d8c70d1220ce48aa455c851e4190e5788dc5d368108545d360de9d26d1ebd) (k 6 14 0x43c0ee57ad51729c9ba187335caf15e92a2e9ba9ac71b15e13e732be37330a98d9362a49b87c4c5784f9ccaf8d88bc6c7f4dc2c2672b55a1683))))
(br 96
(br 125 (k 7 15 0x9304ad4f999074342e42ab2b420440a674156499c44b7c84c646899a4b5d486330309390a7e15f2154d3f99a1224d1314c6f25e3623a56abc485266723cbf29e0614b47e569310c5358d5344c2f88d4794e5fc0cb606717d265397f032267f3184997e7506e67164e6184499d556a9) (br 107 (k 5 11 0xad89d2b47323246a7c57a04958d66349c0d0b46c4945981902bb) (br 137 (br 139 (k 5 9 0x5ed1999c24af29655c9d0b267030892752e2394ed3) (br 129 (k 5 7 0x5388192a87692b6a59119595733152a0a4a99a530f0ab1649f5390291) (k 6 15 0xa723cab155494f6497322249da092207349c6d0f53a7c43eaa0e95a929dc5561227cad99a4a81093a32539991992847aa54f2b14e54a57531568342c4b94ed3))) (k 6 15 0x9f45ca942c4c42da66489769594fa38bb2292b27cd44e8ea44a535d28f218182352955ab7030b690a4c55c6c49d175fa5635a3ebb1770b4f89590e4b91e3db4d0b11a94aad5319))))
(br 86
(br 99 (k 5 10 0x23e6681906fb42d1f2327d8fe47d2ebb1069b08f26abda168123647a7d3713) (br 84 (k 7 13 0x1310d2354351f21e84a9c8d8fe8f2222974120491123194463646c8fa22b1cfd5384bec1dc8f898a786847686abcc51b2828dc643a94e479224ec45f70342c42484c3e268c90d1231910c97425178d8af25c48c6d097da6c1d447a049ba4a2e818a726c8f8c89aa2e81c4e6215e8195899a4e84c663e4e5192869ccc45ac461ad3) (br 79 (k 5 8 0x2d95e6342c7f08e1dc4720cfeab0af25d1b319032bc978c87720cfe93119578fe9b) (br 129 (br 64 (k 5 10 0x4966288a4c50c711fd2669c4c4a50949b5c98a12fb106478d31c6267daac20cd3899f691) (br 44 (k 3 6 0xf66b9f69121c9d) (k 7 15 0x42cd31a5192c5092624c499ad2a2d0d1b8c91392831a4dae2ec8cd1d794cdf73526a98a8222692cd6138526aa195669891446326bd240c642a4c8f9891b8c81fcc653a76230d099a763238a160bb4893a438e44792ca18a647a3697a4c488fa389744e96a578ce428932c48f1ecd32ed222761311319145f8fe578831ad4e5588c86228851989098898d2614e7da266b98d224f))) (k 6 13 0x26634d0313126d73ec99c6445d1f699762828bd14b58d85da57314a61e286929632744494a4e58ce489c3c2c6731b1368722422327699f68da3d030d)))))
(br 136
(br 66
(k 6 10 0x2370d48420d424993a48853c34d73b8ab21c9d29cb3031ae5b5f6898ca868fb40d0d9889a936fb44c3fa730ddea0426df626e26c7)
(br 56
(k 6 13 0x434499424e89d1d86226a909d5221d4af2c48a29c912fcab2789d2cc0c87a1237afb34e422860681232899f64db1c9c9221f68f8ee84a4cbf12227a9c69a1c84a6cea1947d4ea1ea9)
(br 51
(k 6 12 0x8496a37a4d1b2fc5aaac959ae5faec11cbf5490263becd30755a8fe63854c9d214248bc6d5635e067d8e62049731d062a5a68f)
(br 46
(k 7 15 0x1065b31c7f52c6b25c7346cfb0792d9191dcfe4baac959f69b21ad30471fc9b4f8ee698551fcd3818394a49d549171bc89936a78683fc0cd328f139287f2ed7e13a43c0cd38c91920c7f24c1fd023baedae232c70913a93aa909abca05f67b)
(br 41
(k 6 12 0x8198f2b46cfb25c6b1cc9b12e3aaac41b4c3c8d7153199487d1e74220435164651e47dbc90d0f23e9a64d096ca1523b98e9320c8723c595529b104ea7b)
(br 36
(k 5 9 0x9d0ab4f9d43913a691091f4b53a9250fa37c3463952fb4e81f53e4d9d49d2690d494fbb29ecb1)
(br 31 (k 5 9 0x4dc4cfb50d031cc8334c4652944d3616a81559765e5657d9a67b) (br 26 (k 5 10 0x3e9ee5234af23a9629f0f6c723226cbf4247d29ceaa9) (br 21 (k 6 10 0x931ac7352d1b3ecab1f69b34c29cfb3a9022a49f4e837c34fb35eca27cc709a3796a81bc8548ca5fbec488ca3ac666635e527b) (br 16 (k 6 10 0x9131c971fc8c9523f92eab1cc9b34c1d5295597653c654644f166065b44dc343ac655226cbb638a934c4d0e486ca5027b) (br 11 (k 5 13 0x16d5635c0d5749c8326cc725cd302d89f0325cc72ecc6939031229f31e32122fb549134d9a67b) (br 6 (k 5 8 0x1549b0aa3f9369f10e4d9229493aa9136c70a934e5281) (br 1 (k 6 14 0x9b2ac49c0cd3026cbb4f98e453c9524344d194554e851284fa1f49d4889d1945a2750d2a4c71c87f34c559424d5e4bc8e42a62686ca5027b) (k 7 15 0xb6418ff0331d4b1ac97126730e63ac6c2050654bec1a4b63f92eab1f60d8de9b232d315e489131fca9207194982a53e48c4e36122750fa5aa055640c3b97f0d465761bd09495134d8a72ac4db1c24c7d21c9b3a922a904b26c395e6566b92241a05f6465a67b))))))))))))))
(br 141
(br 66
(k 6 12 0x40c3489b1cbd026f42812f4c77d90b8687142daf2105aa061a49d0b6397a28e8fa6c6bcd48fc2e43412068bc2431e2729)
(br 56
(k 6 12 0x11f958ce48a3afb23e9596a7da4b0d35c95aa65e98e16b5b42c4dd1e1a5f8c77d8ab2f5af3907713e060ea7b19c91548d326cb15e98f19043cf6a9c4d374651f5492535e068b98f09)
(br 51 (k 6 12 0x3b98c7344d03077899f6931036b97ebb34c638795242b5d51d55a062a459204bd31df62acd6399a68f) (br 46 (k 6 13 0x11931d092f455824c9d40e265e97f291af193da849a8891d50d9c825508284f71347e528111335e5231ca98ca44559a6869ae2deb2bec5da06d70d392c34f721) (br 41 (k 5 13 0x26d0325c2d93eab1ccd304da4c6f149ada6685af33556441a086f24d4235e424a494ce5027b) (br 36 (k 6 12 0x7325cc70c29086250a4cab23286b4c7d90e5d882489420c244b1a108834113e6397a54a44a18c87dd045ea86122fcd7436427b) (br 31 (k 5 9 0x5b1acc70ea7340c86902d321e2ecfb3984f9cc661f735204c626cfb89881819a67b) (br 26 (k 5 9 0x611bc6395250a4cab34c63952425213a97a34c961c89b23286aa4c7498de7b) (br 166 (k 3 4 0xf69f31c8ca3ea9) (k 7 15 0x12547c5e98e3789f2f4c792c64564204f65ea0663c4d1f35e4b291f68f8d317e7d9ed0935e4b2106f4d8b8a125b5590d6987d224692125dd1d5915263a4c6f1ae5d90e911af2115ea12ca3eef24491342d2194a04f631c3eca74268eada529b42c4a4f6ab34cbb108ab34cbc95924d3a948933a9ec5739))))))))))
(br 146 (br 61 (k 5 10 0xaf21a771a44e5092d6ca30a52811f6819a6bd31c13a83818c77d936559a68f) (br 56 (k 5 9 0x2066b52d2b3ed0b2267da6c162850e5023baacd3) (br 51 (k 5 8 0x113256a58e644d1955c0c49956fb2063b98ebb21a5ea32d3) (br 46 (k 5 10 0xb2b1abc87244cc486a3f29424818897d8936bc8481a66a5a567d9361fc97559a68f) (br 41 (k 5 8 0x25c7326cab34c81a16699097d97e4e5414a509898772f5ae85) (k 7 15 0x4b533594b14845fa43414e50914e7d97e6bd5c5e8fb9092134eb24b521a0a7294d0c3ee4284a532f15b81a66a5896c0e5620df64d90925d5669a3c3ed0b40cd35e98e4f8d43ed7a4d44b818fb1cd1340d026390334d1e3f1094645981a1a234b123d8e5e93e49)))))) (k 5 8 0x93aac9b34d2b0bf1dd56c592195a97031094d54781a66fb)))))))
(br 133
(br 131
(br 141
(k 7 14 0x29d6b4cd791655ae5a9aa9b1f25aa1c352515f59686ada4b3913a44a4a998a294f6510c869349298436e4aa1a748f87d47e4a86a256390d6490a7e9294e29d3e5ed844e6425396a485534fca92f66617aa7b08a9cd4db92ca427cbd36d6b5395758ca954d212f66635cbd36e4b19)
(br 150
(br 148 (k 4 5 0x9f9a6a72e248a42b524333) (br 156 (k 5 8 0x95a97174d49dab30d2569f9f62cb598bcc56122e959b725) (br 172 (k 6 15 0x36d768e9af2105f68f212b5029aa1a28d3e2433143552485352a5828904fc86f25e54648535999342066292ab6b094b4cca396f99a8a9ac86f26098451d4b516436524a8ba669d) (br 176 (k 5 10 0x53b6c9f4945389f9b63b97a99b58a1a6a9fa3ea5a04db7da4b21) (br 96 (k 6 11 0x12529e8ea58fb27da929e8b2113f3f24a103454ee63174d45191a4895a4f93adb0ea4488bde5899893aa9) (k 7 15 0x51d334fc95a669fd951d4d44fa8699a7e9adb45e4a91ad152553450d1345ec66992199a3e11761d6b59eca58d167e9ba7634d3f4cc62ef25a9f699d8e8e58cd3162d1acac3cfebe18c9f14669b6d3fa591736e9b31))))))
(br 144
(br 87
(br 84 (k 2 2 0x3049f) (k 7 15 0x34a43a0d1d35c146379a69926cea1d437a2461419ae1cc8334d335d92b92a042ecd74950317050946fb1847d17651a64b5495030d117494b11847f1a641962519d502630634d9066096e1f46509d3ea6692a0d469f))
(br 105 (k 5 10 0xab2644694f4b96247d46b0a045396a92c342dc9953946db0a33ea2ebd12b86a62afa3ea9) (br 96 (k 5 10 0xbb28c9125c8d2dcab0ea45d255d8fe20d4e9f1174954645d255db6c224a7bca32a9) (br 78 (k 4 10 0x8baec53cfb519764b97b61252b2a8b0d49533) (br 42 (k 5 8 0x9b3ec4f96f633fcfcb1a5c2c4759c96341844d3d3ecc8b19d4b197e65a7f0ea3) (br 24 (k 4 7 0x29d46558b758a673f17e4f9614ce7ebb) (br 195 (k 5 7 0x29ea34aca78e665ccc3f93927ca7c7546a9a673f) (br 204 (k 5 10 0x22e7daed2b0bf36d0d2f5f62733129a4fdb62e539655a81b3f) (k 7 15 0x296a396f2c4971fd1fa1a52a34ac2063e4f97ebb29e399965fccc2eca32fc53b6ca92f5537d8c1d0d8562d7f47ca6db62e14e731b6bb20d53b585ba8ca7a78c28855b567b2a539d5366610c8f9f6a7a6675176b133a9cac32906cfccf8e63fa661f6a314f3ed46431565b8b7219cd330fb398dbc189f36d4641aee7fab)))))))))
(k 4 5 0x4653f2bc22662a91199f95ebd))))
(br 96
(br 129 (k 6 14 0x14f2116c9143d755ac50509486ca1250f4c4c24ea532509f0a663499a72b094a7d4fabcdc15ed7031ab922b490b434c4a128650cce6a22475276426d85397f432855319) (br 84 (k 6 12 0x84a429aa2e2526195b2c848db4accace95b1305920d2b1a84093a7520cabcacca4255afb12d4254359d5954d21243317d92b89e1484a3634d3a449413aa5319) (br 109 (k 7 15 0x9d87a7c4ae62a19fc7328c5fe4e87a2e24cad92ab62bd27a792546e8649c4396f0f95a6ed72864996e43d971f0419fc89518be6b8a35b84485e3a95a93264a128d5efb16ea78359af095788fa6a9f24c3fabe4e69c4c46d099a81353246a245b54d4c9d64319) (br 139 (k 6 11 0x57cc49f13e27d965397ea0cac9a94340c4c9caaea193959cbcd0d5790bed1f08a988b290a6a0e4bb2248da1e6140c941d64319) (k 8 15 0x2da99424a7ace2a74349ec218d5398bec1c913250bf4c95609ecb3ed471f084a832514f61899139892d46dae53ca78f844c25454e5338c80fe89275972529c4089b1f09a235123ac66422629bb2ca72aea58e657a36d746513a9a7c17648934390ca750ea897d8a31099aa3e2fd1f90c653f3f08fa5c8321cd32dc4b87ad726641afc5f997854953217efb47d561264b932fb4955e505254e48fc8428596265ae8fc9c4cc3d3f2b)))))
(br 152
(br 101 (br 105 (k 5 9 0x878be43d4f5fd1f40c5c5596251af493c3444a5230a72a9) (br 132 (k 6 12 0x1352d4db485171b68b89f90a8c27db627e428b95b3313e569531ed179cb1c8b93e50e4227e6abb05ec949fa7a82ad84fc85612a6868ba669da3f0f) (br 144 (k 6 11 0xfb5e49ca9b6518410e1e5a9f651a66891f6bb0bb2fac42696a3089f28d125d8c453561b29435849a4cca33090f2ed3344933225632d) (br 150 (k 7 15 0x15b565374ed455354315a5f9acbb09f2a4a28684224ca91e451154a1ac243409d406251b6d17bca1a4d13328db65497a28e2e28e1a6118e4357658d332c36f57c54c7ca24ccbe57d1f4bd949597a8ba1ab122e5490f45d7a89) (k 7 14 0x95dd4c3b561fcb531cc9a4cbb21b7320ca3bac9c7d96aa992b54e82a78b5a68a08812f5325acad1f87d8c4958350c838792b436ea2d6c73912e25d2947ec74509cb1ad3cad6bb1a4a29ac9a869ccae1e155b897ac29532b59eeb33))))) (br 146 (k 7 15 0x20663a972d169a797f2724ea598f3915f2134c409322b6f2e49094874249cbb17ad3b2899594ad2892e2b45eb4c6dcb4722b4b75890f94b5c4b97f1f17a9aaa68b93354d8e4cdb6fb1754b64e6992da59279c8db84a6713) (br 156 (k 8 15 0x264b1594751a636c359123aa05323f13284a662b3854754590a1f430d3288812688a3a962564930aa814c94c1dd32c4a323ed13b28ad4cd0f48421245123a9742c45f4c863956992c5654b89b44839906559a636f4e991f82fa646994c4ca26fe485334250fa19c444d192690934c40a1a5ea253224287a5a69a66f220cad35c95c4eca0e248a64ea7b0998b81550258a661a4491944d8e5ea142e2db31e4e4b62e2a431154af9084371c552bc56cbfdaaf258cb51d15e2aa7f2134e1a2c45ec24d38c869c5ca9b1d0d89a8c49d0f9592753e1a4cc25b796da5690beee253d195c67e4fe12b7) (k 7 14 0x1e4af1792c9532d34c4655263c2489aa73343c5a922a2adea5a7e22f458ca5a99933849194a42a512474bb7d92f210559f95e8491d44c0d2d14f9fa8a6d541594b19698d1d442a24972c6430d44d4687d0c84a661af6f59d37436064cc86c85094b67e878b8b0a22b6d674d47d9ae4f9632122690a32a92268cb1e9ab7))))
(br 159
(br 125 (k 6 14 0xbdb09764bc85090af67cdb31c46561b192ea30b1b1e0454aa74f4ee421124ba8c9364e4e464a94b6133925a9cd344364e84a32ad) (br 143 (k 5 10 0x1432dd1b0b7909325684f947212a4c72f4978dc64113412d6370d) (k 7 15 0x565458dc6490d55615345656346d279c91b4e6335b10d9cac2a6d3c94a5a5acb553e422133547458a13334e426ca727c5d93e975189b5bc8484a8a516671b8cd0c9092750d4f9c92140c56d431d5293d9131b286b0ab43fadc50d465698e8dd3490a37398cafca7912a099368d43306a9a87091452a637332868dc0e3337252616821554c96b399085056f214ce332b)))
(br 75
(br 166 (k 5 9 0x46447e4248865a328fc853a58a7c24d3344ca14eaf258b1c8fa32a9) (br 180 (k 7 13 0x27d0f1139ca128cdac4098e22e86a04bd31d3231d192a4e3571214e51927529929ec90a1287d0c899f68fa86a3136424c747df6899098cadc21a9d24b2d34e420f64ec86c24b49d34c7d93a8b912b2ce68224a7dc84c724a7dcd5178490d485659484ec8632cb) (br 194 (k 5 10 0x9c8e3711f686a847da1ab6aaab10c73ee736121a7dd6484d048da67192365b94721) (br 201 (k 5 10 0x8fabe57a1ebd45c9595a8cc344e94ea931c9c8afce64e8791784a335b) (k 7 15 0x434869ae89ce55958463a2f092131917a5498e58cd38691f7d9af210bca3687dc4a11f6b19cb0224a7dce6b24acc73eec24e52b43cfba087dd4d3545e1245c4fc6e335b1139cac21a70d28cfb9083ea2e869532131d1b8c9354e56184895ce51b45d0943eb7a1)))))
(br 166 (k 7 12 0x5c4e2a0ac3131616dc94c73ec4b656a19ae3a8cb31df721121165f6bcce49d93a5797663921ab9a6a2869c84a19c8db31e3719212465095866a0af4fc64d709b47d9f4fc952b3ee421464fa8246472464fb4c91a47ceb21242b0cd5b60fb1944d1f5e55289) (br 173 (br 140 (k 4 6 0x15728692c25454e45f9394498f1b) (br 132 (k 4 7 0x44c9428db65e98efb44d1f) (br 160 (k 4 6 0x69ce494c6c95a36c71aea1a3f0f25703) (br 156 (k 5 15 0x3ed25246e2b096250c9c9693ab1946a7d5c5f52cd331c63c6c1ae7b9598ea9a870f) (k 3 5 0x2275750c87c951b))))) (k 7 12 0x11f21ab0ca5192322dec3210bd5ba143ee425e91986a6436df68ca265e88ec861a485330ff2734d0f5b86d97a99428aaa4e69a5b0d585130fb53e431951ce44ed394d632204bd7da262872134d034b54b4d45b6428ed052986c9409b5d8fe51c841d4f84ea13216d93912590cb496955295d48f9ae7da269aa2f0934d0243cd35e952cb))))))))
(br 143
(br 96
(br 109 (br 93 (k 5 8 0x8f2721c499229a9427f2344271a94899a2e751468990a6b1913230a2f07) (br 78 (k 6 9 0x114592a44f96e652c2908b24d4d4ad10f34e42485112c9114a66b250b7234a9166121af2116532379f755) (k 8 15 0x34c7f1564389919455465462b519498a35b8e41fcd3b295c8c9a628da5424a13f9341268121612485332913e508b29a952675252563f9a6814d4a949984999964784f9322d99c73499a65b9ac5195228d5d204a984b4a439092326b93f212053523295aa4ad499d44990e237094cd3e5ba4a568a92049351a2e32e2f91e4995234d5a814d469308b72b5f61a61d54639865c64d7499f7212568793e1d0fe69a053289))) (k 7 15 0x176379f6a31265f9962dc8332df609a0ea0ed35da6449df6ab05dccccb3ee42206129689aaac8121cb31726a0ce8d24246e6b1911b075d88d1fd5608a37a3246c8437cd51765856aaa989433589a7c197090ca568ba499bcfb449094ae521962da4d132acae21298a32228cb44cfb56a4cc23ec45d0965a267da4cea4251724efb44cfe0614988a348ea46b2cb734d3a0a31cdf6899a687a4c8727d4ea9))
(br 131
(br 141 (k 7 15 0x1792c525165575914c8e25b471d8929ce96b54d4750d3f86a4a2a69b21051a869f9a9025e8b12da7f9f6b1a245e8d54d90d84aea4a4ad0f27cc3ac67d9ae89132a6ac292a1abb29a9d90d645e952409425884e9775967d8135c879ae26d776d10e5dd8d4590d244a58128521aead6999f719) (k 8 15 0xbb58d192a4bd13fa193f959967d92b50ec60b5cfd77a1b6d2b3ec7da868c8ef635d8bb9998b316cb2ad3f1ff4b50c2dd4e575325a94d99cacd726632f17630db4ca6665aeda7212c6959a6998d31532de8a9fcacb1d2d439084eb6ca98889f93adb32c6de0c30f3b6ddccd358c2aca769a77531a6b1aa629d072b94c3c5e92b54a2e5adb628e6bb4cdb60c51d3f535a72b5ac95d8c204a9435a651db74316e6d9529abec95a4b33908db50d2b4ccfb2c6999a731a4835da65dd0d6332e532d))
(br 75
(br 152
(k 6 13 0x90a56a945cbd15aa7b1c1368106f2d4fb40a26424a58e5ed8432d7a2c58e2ed3e8bc9463889a24a754d3454a1299a1f1112b3ee42484c7a5a8b2f)
(br 166 (k 5 12 0x8da4d130c488e454f4e8bb24d13b2962c70cb2ed3a58a7c2759624512226dabca32a9) (br 180 (br 140 (k 2 3 0xbb4bccb) (k 6 15 0xc72f51704f45ca927d96869f63ee9e5fc5e176cb3ed363b8991f52f2de564acfb09f4493acbb0c8448596b294b5150997a4b29)) (br 159 (k 5 8 0x2231b23646d3246d615696e15263c6d3388c644ad024f97ad71528895a4464afb) (br 201 (k 5 8 0x46d4543d2718e8bc2486a2f112128bc6490a2e3eca349440b2d7a29d520fecb2ed3f77) (br 208 (k 5 9 0x4496253af45da7c90a1f0d0fe53aa51715234d279487dad71b4ce328b8bd292c745e135b) (br 215 (k 6 13 0x2648109b3ecab28e365ba4a65af45da7c4e91253aa51724e4362218f1b0fb8dd1416cce328b8c745e135b) (k 7 15 0x2648d1769f24a65af4b0b1a84a5258a0453aa48b90d949338c917849442eca38d95a4647f5ba4a2047165a245d8cb5e9523515293a9692a8a45e66878a92f50d4ae52a4828b1d6745d498484eb331b49d0909f8da4e84ac5298c8bb2c484b1cbd2a46a117a0c256144d6c4c91a2acbb4f851c6cb7494cb5e8892ac959fca75494f49c5ea2f094ac84a4f1921a8bc46b7bd))))))))
(br 68
(br 152 (k 6 11 0x95aa51721290b6c99af41fcd727e429a9b65ed844ad5252db68b8cb909219ad348793e4fd33485b68b8fb34d7b251a65da972f) (br 144 (br 159 (k 5 8 0x24cfb1a68da9a5347f54a8c5ea1435db646d4f50d33585a6b71f725) (br 187 (k 4 7 0xa349435d253edb64f9534d) (br 166 (k 5 11 0x4996e1a65da37193ed32468eadb11b51a66959064987519db61fd764da7c468eaa9) (k 7 15 0x675aee2b6cbb0a0941cca968bd0f3a1a9a19f69da339dbf9555b78a2044f18cbd2a4e2cb214698932d48d2c49b2129f2f4db65d8434e86b0adc425a67da660d34c96251a04855dcbc2050d36d765e9224f94354e1f25)))) (k 7 14 0xbb16992c3c436872717b1b051b5e3686a4b3f1525ea1a2a4bd53636b48ae9471b9f9415a4b199c64465b6a487f34d7a07d264c228b6d170c28b8ea28a7ea92d29faf68246d6d25f692b53f5544955b4fdb65e95b61408264b540862db2a4e22f5412a471c8869af56309)))
(br 152 (br 151 (k 1 1 0x5f) (br 33 (k 6 11 0x4d59461242b2a5230d846b11984ac2751a6bb0752ed96518c7145355bd34146ca5385129cc25da53252566395245d3f52612a2895aa54999863a929ab2e1f11) (k 7 15 0x2b499cad4f2fd190c795ace9a89f909096d92d4257b6117a54a2e9aa9389135486c21a7415ae568cdfc6397a4adb654a924ad1343d4534e6b750c736ca965a327d8d35b8b145c5baa53528d3434d96998bb4cdf654cfb34c94b6d3f45d3528c946d98e549174fe12a29499989ab2e1f1113e69836d2b31eeb2758d4534d3f9a925908750c23ad34a710f3ac455224a5f584b729d7a35))) (k 6 12 0x26a3baecd30d35b831aba3b98f1b2f5322a55a15263c6c63c9e23190ab31e36232a0a9290c6d769284290290c6c92adda70d24afb))))))
(br 148
(br 131
(k 8 14 0xcb58af4812ec2a689a9ca9559462c4c117a9d2a50d658b12745393aa9435a64349b34d760de3ed3c5b89d3fc94b52edb70f0bb29db665853b6c9aa1acb9d8bd36e26293354fcbd99cb4a19365b9252ec509633329cb59a8451464da1c9d9f89929cb516a911195d93aa1305b62ec5bb6cb1408a122434e4a4c936b129d7a30460936a7275531b176699b634cdba188136e3636c6dd4cb0a86b6a931b538538fb2b17653c6eba136db2a4a7161b68fa86aed6a28653b6cab32e9e4acab32c16b6d566865b66a69aec2ee221a6bbced266721)
(br 137
(br 96
(k 7 15 0x999254c434eaabca3232a4a2675b684ef5d1895d2fcaf2aca734c8b0311a5589cd54a74242293b252b53e4e509207252b4ef3524a5684d547095753324e69a6525818fe1268d1fcd395a0498893aaa32554ad465319a9311a6a795aa44647f4f96e5692223d52464a92aa8ca63330a126c248cc952624c7f4c869915712a53adb)
(br 152 (k 7 15 0x8195f5752d450579ee073343cd321e23303ab90f58d87a5a8a15f03998b550533938a91ed3584a4c49d33425269710d264a2b109f2fcd3abade58e5e16f572c654cbe1e0bcadeaf0fa5881d5d4b9285b9a692aa6a1c354b24b714d4a9b48a9d064e287752b485264a332d694966625e92c0d532f4a94d61289) (br 155 (k 0 0 0x0) (br 75 (k 7 13 0x26cb0a569321aa09528929c53854de6b65b13e6392653914b0922425622acd749d8c50906588d7ad9a69d1264d94e2c51229c8a24ec6444b12853baf10940922435262f50d444a14e94fa1102488bd4ac9f31d6232c8334d3a53e4c8689329d22588895852b31c7f2c50369) (br 187 (k 5 8 0xa313669a744d9034cd7e6b89b6994916ea95199689) (br 68 (br 201 (k 6 9 0x2f484925586d3410c49a8a9a094443525b496164571bcac68110d2a56e4f97a91062a4a1a4097ab1) (br 208 (k 6 11 0x524bd132a4a6a8697a610c4512c2585554950d646d28116940dc4189522a50d2e85d494725853916cea4e57a91) (k 7 15 0x40dc440a1a92d0440cdb40a6b6109f9a902b12729294f64522e096921aa4cb509a08525353092240c0d2b24e9ca12db10248af6c24d52b524812730d2f5635b21a4b51b61eb62569a97b61644b4d0496dc6f2504b4ac491d29714346d9a651d6ec617b412453bcb1394245e61a92da6822b539495b164522424812f56958ef442569a0969488d35a56249491d2971bc93baf))) (k 5 10 0x2b52535ca30a9308fab716cbf17a34ca3a08622892234e2250a7481a1e8d8932d946a7)))))))
(br 140
(br 141 (k 6 11 0x15250cbf29cbb3dd6c2825e9535dadb1a890992dd3e6d952638d713e5e98e54a7431d762a54e873d8a94b8db2f4a944cfc4fe0656d5d29caec0e6a575b657552c1) (k 7 15 0x1329995aa0ac2a191127e4a50c56e6711302ae9816355d9fc94f650c53c449fc94b1bb9252c6d228292cfcb09256c562a0d7492da5122dc5d6aea2d049917b33175516664cc466255d632873328e55d6928e7e4447736e675d13555e6688a82a960c0c5497aa2888c0eba36e9e40cdb2f66727))
(br 134 (br 152 (k 6 13 0xa76956f2ae88de49913b4beea69a972550461cd3abe04a1a4b69283632be699755b9962bf4b92c3c292b4c9541819a695a9f3f111bc92f4469f27) (k 7 15 0xa0a6b252072f50c69ce52d49ccea864acbb9cc844ee4a8884dda6862ea95d7d6d34c44adccb1132f878a334c899c90396844d746dd3e4f5b07b2ed4334e5661c9957450a23252c42dcd392a5f4181892a7341485133f19654d4334e5697)) (br 146 (br 101 (k 5 7 0x1a6449094b8d398935234d360c3c4b97a24d8e6d8db34d831b) (k 6 15 0x569fc9128cb59f93f2c6d250d972fe624d4b705b499768d60c0d394bc4c4c12f6062ddb70f0bb3d9824bc6c6097ad3)) (br 152 (br 149 (k 4 12 0x13f069b2c991f6f2a78814be8253c3cbf47533) (k 6 15 0x810d5137184a6adb08134c40aec2dd02db52c4516488cd613032f53b47440d354ecbb34d8265a225ec3d2f)) (k 6 11 0x18288a76659b65ed6d770a1976a5c24bd36d4981cfc2dc8d87a8636e362f5a646d11132c181858d75ada662a5a64cd2f0f0b52ec934bc6c36d3230b05972b)))))))
(br 153
(br 131
(k 7 13 0x236a92648ca42bd07f4648d4f8975eaac469195ebec4ad1b52c8d0ed52d316d4d5565196e2dda6658d346d2b32e2e50d350f49112b6999739197314657a23241c6cb732d3eb113e5e91965846aa490af5a632cb72f5f69d0b13fa5e25e3a8c24496321072589128d0ff2c642d30a1a4a9fdb643354083f82ea22a3c85452b31b31d0c7fa22ac87f90cd42866a88c653ebb)
(br 137
(br 88 (k 5 10 0x45d032f43ba9e8ca56988478fe7fbed8e2b52b8b8b74fa5c29ccb4f8af8197a89) (br 78 (k 7 14 0x5bd0f28c933ecdb16ed318ea08e250a5ca0a328492e510a22835b9c9238528248da42a4693d909a08c25092229e959ecad4962250511494a34d119a08bd5067248a2432ca74fa5628cd38b8aad051126a54c66064945ba4b09445b6c1) (br 68 (k 7 11 0x4d4ff2dc5ebecdb0b64ca2ed322ea32367fad2212a9388c250591409222a5412469a4d48b9b60c553394944d70a2bb35216ab411531960846c0cdb20695abe5ba0443d5781a56a911adc96ea5d266293) (br 75 (k 4 6 0x87a2e9347427cc74993495a9e2f54f65) (k 8 15 0xb74fafcdb14228e22a71432dd1981a2e958af6d8fb28c866991713e31c0cb8b6cc711740e4ea1abe81117a1a2245d2b9caa45bd2527310ad8491d96a3669ddc8c9172a54922e9598d596e250d3954a929398da4958548931dca988922a092b52662753d94122e9592b28cc4c34d13536c8489320c85196f34149481a2e6dcc42b5264190a4cc64c227c20531c68aee3632bca4c9a2a455a7c2a6568b979a089aa835584a222aaa19f697aa6322043ba1ea998a4cea12b49aa42a49f499a71736cfec1)))))
(br 125 (br 93 (k 5 9 0x286c12249725657c9d3512e589128d0be448a72bd830305f9892ec7) (br 88 (k 5 9 0x13f22414662518c2a6a40a0c734bb1c95af444a2303) (k 8 15 0x1473f4bcc127e2f9824b91aa90a32b5033d9032fb6c41a32bd081c65111b65192563cfc84a434d3d8569ec7320cbd4b8bf32cdb60a740753da9c7316e8332c8d54892c74ad2444964281a9db6465214c4915e9028911d534548f642662a693c9ca3a4747627d9c8cd4e4215e51956a99f89faa66a1225b8ea852868d90c57d2caba72889565b8a1c8511a5a6a8daa6562fc4b89746d6e51956a93182fcc440a5e890ad5f96e538bf2b502c11ec5796e5191960a4256cc12762297aa6064e444b04cb4b5194443054d506aa98a3265a4b1d51c444a73acac91119938c181ab5b693))) (br 140 (br 129 (k 7 14 0x13f4c498853d0d379f9124eadca1a82488a911662ad2b2aaa12b494127535ae875224499469d2eca9ab9774d52111e4eaa45193a5d914dbc985da8735c48565264eaa55d4d6ea17d5f9dc8f2bcdbb5b04509229089d609212444cb0513252626097629f3f3053b110b744a22b1) (k 7 15 0x9f2f44bb1c65b6c286c12b4ee8898e17658c2444a7439976c1658c12b4cb445b669c5c32cd38b8cb5e98f2f098ab78d214c72c469a7463aee4f2b18e5e8610a76d9d43da563993e3b98ebb13e519a69da767e2cea193b3fbb96228ccb2a5212f49bb6d124aca71ec5dabd2e51d551772b1124ecd44ec844493aa911e23e6e65b6d831b)) (k 7 13 0x1112ed3917669c84b1242892426db04449831b09d88a4227c7f6083922290a744d24e8791e571fd2e23692ce5494851211a19a7cc75d9632b1124ad828bcdc5e9b68782158dbea8b0f1a721474b11a7170e669b72a9a96429628924e46a8a69aee5731)))))
(br 93
(br 178
(k 7 12 0x4853131c699b64c53781b5c4ad1b26c9f90c1c6085f25d8efb2868d8bc9f692cc64e49e430d22e63888a9284a6e204b89654998c0cafa4e9ba567fb6dae14357cc63fa4f0331df61fed346c96a8a4fd2f98c9e1a22f1146e0f5b)
(br 183
(k 7 15 0x1434c53b2773781a5e8b8bf32e4e2078d55e371903f97e5a913314de0621f316db5c9a8fe2b64e698d35ce624b8d349d1249d1746e330d07f8189763bec4fc9d5250d43db68ba330713b29cdb1b6ff4bcb3a864fc0cc78c8485969f94e9f31e4a4c53f8690d4bd1b9b90326ec77d88da1edb3ee0f47)
(br 188
(k 7 12 0x4844fcacc724e4adb69b9fe4de06d705ab4c9f908a1a6a69c86369d855e86a59a7211a71b959214e5436dc1c63bec9890346eda1f65fa57312736993c3495a2e6392b26e2fd0f98c0c1febe2361e7fb6dae49cb125e69a6b3113e979ff1186860c0d0d31df636d354351746e0f5b)
(br 193
(k 7 12 0x35c586ba5a96292c1c46e86b6a4e8cc34609466595d4960e9f24e7f9434dd2b1aea1c9e3250d1983a1adb12b60a629ba5e46e1a7dc0c868977db1c83a3249c93a331b3fc69a4f0f8684c64e8cc36562568bc648cc35074f8a4cc4a488a4fc6488c34fb8189bc9c8d50d0d465076d83da2e93a6281c650d3ed8f5b)
(br 198
(br 173 (br 131 (k 0 0 0x0) (br 125 (k 4 7 0x46c81449830308981c3451a06c7) (k 7 15 0x117424c716328e369da4e24a53af73514e5893231114539369f8189f9583f8994fc0e2e46d314ed03638a74adb71921224b090874de7ec797e87cc6064c5374adb6d72329796b68d5d4964e8b9fe2b2a0a333f27c88bfe064c5595061f0d))) (k 6 13 0xff2629bc0c8d9b69ba56979fe638578ee4fb05312224fcfe071912b4f98ecb13958d219fad249d254fd3943d214de630d0c18189740d8efb1252d50f6d85b686b1d75254f9f707))
(br 203 (k 7 13 0x95a6edb256539469f31c6d857b053181b5cbf10f4f98ecb139b4a630d15f81982fb2362ba92ad6992c64243db6575254fc1c8491960a0e09f51944659ae7b1ae7db048cc1cea0a38c9f7031dc40c3486a0e9f21287a0edb448304d75f9fe878b30317e5399695a1a83a7cdb0f6c74e84093e8917c6393e9741d635b) (br 208 (k 7 13 0x16321a18269c8656812324960e2872795a7c93a5698a1a8790f83b6c65a56c717363becb1a5e48662b49193ed83032324bd1986a5640a2e1ed8e3ed31304959b7111b686c664e1b7194c4d73ee1249d0d41c93a8d438790f1fc8136d096983d983194ad311312c6230d1314498263bee075b) (br 88 (k 6 10 0x434ad264106a332cee4090d4fa248b9023ec776393e971413eccb2661a2b6fb32d8e4f97c4fa2f07) (br 78 (br 213 (k 5 12 0x2b6608b30312b2fd5529d672224b9f6322249786a0e9f21a83b6c6592ec7) (k 7 15 0x8392743e1b5b06b9ed09ad91213f234ee90c64fb608b3030c646895a6a90b05112569917ea332e3256c8925e1a445212348dc660e9f2b64f8934b8cb3db1c4695b83a1adb1423ee2245cfb6091727c4498ea2c0e3235cfb8488c9a64dc9643b5)) (br 68 (k 7 15 0x26d3298c1c8ca629ba4a8790f83b6c242991463283a6253a129f2330315d4964298c34fb1376ba4a839034e5f624531526324c4994661b5b1b68b9098186110491a4917495494250224e9acc55b4661a2332542643b5051937214091a4de064ad3741db623283a1b5d425414f87dcc5392bb190db2649f98a330d506b7ab) (k 4 8 0x83a1aa720e98ad48198efb233172327dc2521)))))))))))
(br 78 (k 6 10 0x60a7e2c91b031064daa483a26519f681af490a7e4851b83b6c3053f36e069f0fb26cd34b892932bd27cfb83a06b1) (br 73 (k 7 13 0x1131365b93f86a3215f3156c2be326b9f6c11f66bb1f3f31c0c9fa628890f52ca9c6c88c0e2695a424e5114861a46d210be44582752e22891a898caa4819a68db6c2d95a8885b60a3640c9e9f860a369fc0d133991340e1e9f1310ee974fe1a2364ba571332d3e25e3ba2456a3688a7c814fe06226974fd8eb1) (br 68 (k 7 14 0x83a2686a8c4f946cb09b32d7ad310d35d323ec0c8197a65bec434d311e20d324bc7f23d624698c8c9f63b0c64688d4193e0627248a831b1f7092428dc0db615a34cbab70551e44f1cd6e751bc8d5491b40c8db6c8dbed7a0c1264b6278fe4dc0c8db6d3ea7) (br 88 (k 7 12 0xc7434ba93256a5f034ac6394e4d97afb09f53d2f9390d87b2cd314e434c7899064d8a744c83958bd0ff4fc7f418e6c77d86baf5a69708393a362f5f63ed965f23689a56699135e89fa1b39445191fea5a63219294e44ccb43481b5913a791b2f5f707) (br 58 (k 6 14 0x2069fa1eb72344fe0697a1e4fe362bcdb9597e2068db6d2b2adae2130346caf28e262a4db7d9ec2349b5489fc85194c5b64fd3f070869ae7da5f312333f8197c4c8ee08eab43c7f4f952c1) (k 7 15 0x41cd74c509444c12264c4c10c67b27eab819074fdb62647d1e57a0f248a6cdb4f93487909515214b4d320696bec97a4a69c3e623ee9a1b67da067b9f8be1b669c848d93f1983881a7d826114641db636df64e53141e2621296a86b6cc53f3060608f90a72db2a5a765))))))))))))
(br 107
(br 96
(br 86
(k 8 14 0x1432868f9fe9328c9294f1322289a3298a4ad32373f23224e69a330b33d2992a9e46c6b1ec935389d23c88a53150b222a6b2d2267dc6d172b26a456728490b4249cd153723e622729d23d3746e4a8cc5c3eef22066211669d5c679b467a2aa3849413c8cf34cbb1628f3fed234d0b2968593534e269bc24698c6b2c9469aa293a17419496921694dd467a535f2bcafa3a5911e496526d8cc0c24e3e8aa5224a8baed153188b3ec4d6b243e73255b4a2cc492ca61612f0b0cb3147ce246d3917649a53272827dc5632db)
(br 140
(br 129 (k 8 14 0x5ad3b222a9a2c4194a8e932d323695a7efb1224191e45a8c7fa6e931254d636147519da562bdf627c8729da649ac47f8ffbd89d4489d3fc772364e9fe49a257ba3aec49d474fc45977354ad3a3ed2b479274ad3f15f478db3ca18a6a866d2a6912bea7892c9d5e6e26a92a769ba7c9da6eaf33cbf8d890a0c9124c909228b14ebd4ec2c4dd2b4c70a4c57a2138514f6d9a8ab9ff3b5852b4de4315032ad29f69eba28732284915a57a27ea3afebaa375d14e8daba6d448a74966b29) (br 109 (k 6 12 0x11b1946b5bc7720d274249fa4e146898dc7c1471b44d16379f684c549b8a1c7caf8dc2c505258da2b29) (br 139 (k 4 10 0x4ed434de42b1aecaf4fc42e42d30bb33ea327) (k 8 15 0x1471b58d3b23684d0c930d31ec8b8da723ed4f8acac8d865c6caf24ca34f9a69f885a24a184cd420c992448f225a646ccb51853b4c8f9771b4ad1522afb0a31cc2b2ee363fa56cf28a4ea370b458cb33ca3039488e22e8ea106754490a4ca2cc60d38d9fea733d0b0a12257646e3e6791b85a2cda47d1533c8aa3e67a2cef2123658a124fe8e93a2a0afa991a67c6e1646d0949c8da167d9cc514778da1293d0c226da9bd8c7d8a52dc6f2be36835d826e4ea257721454a2957516ba55d45a991f42d0790a571b13144ea690a5727658495063bc6d154244f93a8923c23e4a45a12651c5a6bd))))
(br 146
(br 56 (k 6 12 0x471cc8f3fc216538e44d21653a74d35904ed64d2494c45e682b49e4274812fe162052b2f56222cbd67ce44fd3542e0628cb72bdb709) (br 44 (k 6 12 0x37a74813fc4e902453ee4288d6427576588bda88a720e173910b4e8da40c24295768f91b859394259e2f53aa1) (k 8 15 0x8d58434d0b90a7421f41bc979889e415562a88bcac50b29d311c85191e39148b13cce44b93e538479843946865d3d85588552350b4ec242bb612fe0640d3f4e50f95881a635743d7a6dca414a3990a2230839aec9342ca74c9791b5113c85d9265399e39237519c86d97b391253a2065e9843b97e9d8493f46c1fdb70f2ae878e629c914fc0e52a10c22465284890a4e8d8f29cd441cc9128e0640e1f29508d40e49d2c612488f2274b11fd0f1b479246520a733d351caa24ece44ec2455e069fa72848fe40e1f2950904223793c8a3a16a8de41c90531064291e67221e9d246521550b17685a0440ac48584884a4287c2c55242849fc47a364ec9d424d)))
(br 68 (br 152 (br 148 (k 5 10 0xa384dc484aaac6aa2a5d4c55d076d9a73f4ac55e125e91628d3253885c24db032124269f35) (br 71 (k 5 14 0x1d48d5197a5b8bd5792e5094e204bdbe91740d279bc5451996b11f6cf) (br 155 (k 5 10 0x81922bd36c8b0b12357a4f90b6d9944f924819b65708ba731547ccf5196232d0b4f93281) (br 64 (k 6 15 0x184990b43d154bd1948d0aa9719690a6aa321667a3e9f2c48f8e243a1645c6524f554d56d9091781d4c27ccab690ba9df47d9b685afeadada8999628d2140ea76f) (k 4 8 0x1768999669af48b36d03))))) (k 6 12 0x2142e93a2a91b9d0aa46e146d97a18cba4699424c4f95421264392f64e49d1341cc621c7727c95a266daf4fe46d543f8c62a91a46d37aaa9e13e6dc7e862662626494d06576d)) (br 170 (k 6 12 0x8a94e58c244956424f47456421fd4153c3fa9e5256d6554453ca5159c91b2353744d318488da1e8492790a2e45a06bb23e9329d32a1) (k 8 15 0x29c9ba8ab49e433d0b8b8de4594e3c97a6dce4408a329e068b9b709262848c253e524a5092535d16494aca8ac8494cc73a45551c89392ca24c855162448a1e17f5d3489329129ae97a90c249ca1294cc49ca6284e44ca23cc6a2b45424994dca7a132926884cdc8f26a908b2546723cb1245612216a89853361c292948490cc43ec059ca824c8f28483997f3723e63850bb6d9215ea06a887922a88ce5094a6626511547941a2a124c8849954f9ba524dbc84de42b894f1266b29454949f7512b224a8223d0f4ca124254194cc6daa1))))))
(br 132
(br 88
(k 8 15 0x890cb92cc4142af88313568979291533e3234d0b988ff16f0b19f1b9088da6e7fcd6929f0b726d3e7dcfc4c5195593a27e932049f446a69b8ad8dc5c50d3f486922526d22aa6d266e0da4792953d474326e2ee52b71378aa525d99f119889f9378a89aa4ea367c6c8da7e9897685d0e320579baca9fab610d134fd028d9fe4fe526d1f65db3e4b032267da064c5192da4949596113692735b4fd254c5322d3191f432a7e8cc950abd)
(br 76
(br 148 (k 5 8 0x4de7e4ba855527e891256d94349511819039fcc4112811b606ad) (br 133 (k 4 7 0x2f52f25139496a69b95731206ad) (k 7 15 0x36d2127cab1f6bd2b42a33f508fa568bd1218d8924ead31929aa3cdd1223287b6d2e2068ba8e81206a3cdcab9893f5353125cdbb79034948ba8e1d8ae55cc6ca2f51736eb6bb0a1a372145cdb448699765397a56d4cab4de624b84663655a4a98adcbf45cbd0896da2ebb2b67f1f)))
(br 64 (k 7 12 0x227151f6cf0e265c7c40d3536d6e9ca5e0e2c2a72a325d6a5ecc450ce265a72baa635526232cd346e2e9f9f63ed2742c5da17434751b81ab42ac9b235762ec40ccb94ab4ab499294e8db2ec8946c974fe3e43cbd2acb52b69719656cc6164dd133ec16b3f44e4a44e3703206899070b67898a37031399ba168fc5d2f2f62aa1) (br 60 (k 5 10 0xbd11a5e86a429845e9445a9c44a56e65cc4ad0ab2edb68188f2b4d22b698a2acb23d7aa1) (br 56 (k 6 10 0x275431b42ccb34c859a68dc5c5ba623b8c65a93a568cf51d0b29caf2d5430310b469424996a5b956db) (br 52 (k 6 11 0x69c853909fa1435175395e91b19554318db5187f236222f4ab1b6af478b52ed96a114210e4fa8606ad) (br 48 (k 6 13 0x27cdbb08ba8d2c232eea9890abd26ab08daad08581a267da1636c9f5788d36d4e55898b6c8b5d9961270322cab15e3fa7c4f8b55a32d7aa1) (br 80 (br 94 (k 5 9 0x495152425a8da8788d06b5a4544db3d1f1b137496b623cab98a2acb) (k 7 15 0xcb42c8dc5c479465691b888859363fab4a72ed262d50f030653fd1b2ad5a1cd1e65a7c44926444855d956db06d8190e1edb6558449753e2119e4e8ca2a8da2c84493b2713b3515442a8294a626595b0b464ba2d19e2d50e498a72fd3e6594449511116a78193e6d9768d)) (k 6 9 0x26e8caf4391d446d7a469442d2b732c9fa157a5ac84499469b8ca2c31533d1e17b7517b6132d2f94cc422e8f15e62ad)))))))))
(br 88
(br 94
(k 7 13 0x11565d2465a849ca932520eb4a7e7fa64284e247853ce4794943c9030d225962250a40c81cdd4524e85c348f4ccc44799642d433ee0e265078d99e0fba39a68fa146723e999f93f47ccf93a0646ccb41e2b1917669a9e92892c6c7320d1340d1e4556941d19435314959634d031694c5122fa0e4b9bc69bfd3329)
(br 129
(k 8 15 0x44d0f4545694643e924cd0c4ca934d2d2478cfa490d4dc8f4cc944e8ff1cc9d33d0ba18cf4551e4c8a69f66d2944f95f0b4556e2df3f14e7da950b2827dc5429d467da56cf8d8b4d4427d4fa8a948d9067d97685b3e4b1905a9f7315b9313694a5269a4c5659294d8d99e8ac844c46aa18ce224cf478922866d4c886d049956913264ad19f198d843a6ead264b70591e4b7264db31146cf92ca49889ba8b31534b4a32a5a3aca26e9a933255a453e4a8ba3693a6b3f125a4ad249632a5a88b5256adc945a64a5acc6521475b2331b3ed2b2ed9e0ad9b9f749293314a62b11)
(br 79
(k 7 14 0xa5c9d1724d2b26c4ba330b11751b2c3c93244a9294a32465299cb4c1372745cff69cfc446825396a9fa2f151462949733e1a50892a8c8314e92a86ab26ca094e51d0b92cd49f92e67a0f0d27e67a2b2b8c892a2a5396b3512751906699365696f3f94c6c23c83912528b66791e9b8d8b751926126b726616232a1a8d1b659314352511265c6d110ca3e912a3265a721)
(br 134
(br 64
(k 6 13 0x9b2de3669849b0afb45cbac94b598ce50f0978599f21272878714e6428909b67a7e51ccf90a6287d2426cb734e1e23cad32e4f29)
(br 49
(br 54 (k 5 15 0xaf11354c7919caf4ad0b4a66267c9c7da573f242d316e33e2241ccf8cc6c94a630f) (k 5 9 0x43c499565f23c95a3685a2669a5c5196e8da248da1f0711ecf))
(br 44 (k 6 12 0x24e432264199c659e53f25290b4ca49324492142e724fd0733e331b25298c3c4b5769f888c85a62648f29497225292723493244a535b1f695cfe4e33c67c447d99f198d865ca51f33e1e77) (br 39 (k 5 7 0xce559cccb2368319646636a312e23690c64894a4dad3) (br 34 (k 6 10 0xab4a469a269761494d6c4e52990a5a87c1c34d07a8a1694a4287cc4cf0991e66233e32948fb24b0b32e4269867c449fa0e67c66364c61e6d) (br 29 (k 6 10 0x4fccf0d39fa0e67c641b6324c8cf9ca520a4491a529328b747d0b4a4fb21132a4a4233e532d2528f99f0f) (br 24 (k 5 8 0xd342c9f99f270a524e166993f2956f2116f1120e16f1b51d299f99e4dccf32e4f19) (br 19 (k 6 10 0xaf28c659f695c9d3f25290b4c4c89b4ae2241ccf8cc6c94c3c46d0f4192646d3f49cbb43ea646d295189b24c8925da628cd343d1b33e2677) (br 14 (k 6 10 0x2425124c7da373f27294a1e8dcac2264e8ca1f17079266628ca525453f222d3908b528d7b4865a444678fb198d91f33e1e77) (k 7 15 0x21ed33ec8ca7219e231b2228ca7294cac4e4cf93a3287c5c4b57651a7e4a498c85a62965d99669a561fc6f53e17314a43c91294d6c7dcfe4e14a67c449fa0e67c66361972947ccf879dc2d64e698d39fa1e8d921466f6b389346c679584c913274650f8b8bb34c4cc45290391e499226628ca53272331b06f94c3c9ca32215322646a94852678fb4492932c84ee13))))))))))
(br 139 (k 6 15 0x1391b54d52b43492924cc942bdf68984cc2d13a2822b459cad22ca928126535558a54b56ba9a6f3113246c8dc850fa49494e4999888123d3792c44a2a3e67a1719) (k 6 10 0x65aab394a4545f65a8b6ad5123ed2428657a7efb9c939448c230b395acc451d6542c4d9c949293b96a4a8de4b2328fa42d2b1f6d325))))))
(br 136
(br 76 (k 7 13 0x2fca34fc97149bca9e87cc436e4e69a7e87a371f23626f2b0e641c6d2d4584093693a864249c2b54a4bc6e1a26379142434ff4655a6112786a323e9d42055a86d9486893a055a50d44575259f92598ca6062c295a3283a850d1ac92a1a8c9f493a325bab5b6bb07fab4af23626f19869fe0faee062ac8f47db617c7b2ad3ea7) (br 64 (k 6 13 0x127544d346d1547e2e4545aca6066dab4929f4236591e5394a5768fc344ad1b43c4dc85035d92b206bb8a92122f1b27ca1caca88f294c0d1367865aecbf2b526a1) (br 60 (k 5 10 0x2caa8aec9323687c7ccf15a92a9e5aca4754548d91b8aa1e21c93818934f81ccf6bb24db6a1) (br 56 (k 5 7 0x910d28cc7c2b60640c852d51686b3c164694e54315) (br 52 (k 6 10 0x194b51b6ad081d45475d90f8f88dc0d9e24b3f1435460690b3d0794895a368b27c46c0e2aa114f0d) (k 8 15 0x10d14a6240e4a2ba92a4539485432908d50a426da1a2a2a1434a8ab4752365349027e2b4916b2950881ca64a2ee1a49103bc8925e63e19f03a8a52103a8aeccf2371f14e92a4ea7ca52319085235762b4fe5382dc8d625694e6ca45c6f3ed25a8a52bb05d28cad9f9299892e1354aa715acf0a5568fb15489642948d2c86794e59508a796a56a85314344c4cf81c965233c2468e4fe5267c0cd30a58fa5267c6e3261))))))
(br 140 (br 72 (k 7 15 0x27c51a0e42aec4faaca71491b6066da2ead04e9ee36388cf2751547af4819b64f842934251842ca746d882a72fc83a6cad1f5762b53946e160618d8ea4eaecd31f4ad29a9895b278f92520f1b49e5299) (br 68 (k 7 14 0xaf2b51b4e5212425191b53537248a1a8f21398419a6278b32140c4928d3abb09d43672243394de370b09d5d8ff69a4e9f85e96e5fc84bca8e371f13181a372913e5e92b27eae5193f0bd33e363edfe4eaeca3216bf13eaf909299383f8dabd27d2128e2a1b467c84a30fe36ab606a1) (k 8 15 0x83a5e8fc8428d4a47e7e83c6c5dd3f8dc0c51e7ea690d20e618da722ec9d1852993894aed039885ba9c9d42cbf09b2fd168ba066daee42590fe46cda4fd6941d1fa4ab4486f24ea527d107116cb27576518cf27c9d5794d29abb22651b3c33d7a9d8d84eea2bb47ccf0e6bd9b64fc6e7e42cbca171b236cf2745d947519c8bd9968faec9d146cf4a64e116539972b28c51c849ca5e47a0e89af62a24c9d14e67c6c94c948aa366793aad2363f932bd22abdaee06a12565399656a2e494ad818a72b50b1fdb62363fc0d7a09d436064b9a70b4fc34c9d85ce45f90336cbd5393b1b49c93a7e274bd8dc7d327123e9494d24c9d2ed254a6069c89d1246d8d8bb24c9d33c4e89233d2936c6d1707d5ec545d95a3fa4b03508b679))) (k 8 14 0x51a0e65aec17e4ab0a2ab52fc65a0e33d4d41c83a764a6910728ca529caf2ea9a0bacf2949f428cf5b45fc7d0bc4a242bd61274bfa4a41c1ccb24a9dc6e1627e8399f254dd31a390b4d62b390ff6d97a95a365f9562bd5147d6d0ab41ea24963f4307341ea28fa6c23f314fd0255a9b275d83f936bb4987f538cb5350720e296c24492681514ab20f1b85a641fc26c7f4ca4b515d84da25792744dd44711967f8f8a8c6ca340d9e32d6d5462b4925632e3e32d4f2d60e41c65d7d511fe9329))))))
(br 101
(br 96
(br 86
(br 109 (k 6 12 0x71124a9465292323fd53151290ea40aa47124f1949c7c0493aca51b3fc49a055247cff454e231a2420c876f8ce47e1e20c8951854ca51b4bc2c1131f546c29292594a229d) (br 139 (k 6 14 0x10799ce5434dd5b544fb44d1f4248f97627c49a05569bcc45d9a64e53185a3f253324cd094de6a23e9d4dd5319) (br 84 (k 6 11 0x47c94a6f552daa8de5072528883bb82b49432910339aacac2b9033122a84a664a5373fc99c6e563d92b61c644ce32aa9552671995a62465314ad8626aa8a2284c7d313ed0353) (br 169 (k 6 11 0x232594a51f2853124ea1a3628d3324e8aa5a84a667f9aa324954341d314652b31894c7d194c4459338fcada69f) (br 79 (br 179 (k 5 12 0x23694b4d4342c1fd568d93a41cd34c51f40b724c6a29b907238c62624b0d61735) (br 184 (k 4 6 0x11350d374c50710ba1942aaa632b) (k 7 15 0x24c89565398da6e7f9b41fe3e94a1699a4a45a0451a6621f2529c8ac25333fa321169350ca32a333239194ad13103432c294a228cc7d316991513a6746d5131cd4b492bac8f244d2b9ca224d53922537989254c51584e14124da2526122d020fe319ad1953d37267074ad13252a8d554311294a228cc7c44a866b7b))) (k 3 5 0x445314a436c64d3))))))
(br 146
(br 80 (k 7 13 0x4e41111b2922484ad63794a2949d9a935b3af49491249d332731b4257b531118793342e4f2b07b5d90687a5653d0b83a6242c49d95511fe894fc842acbb4fa3f17121107271fd095d92b46e662351d45e3e94a2c21f1b275378591d8f88343e52db) (br 50 (k 7 14 0x2c284ac42992e8910633a8e1ff7b1dd76485554e459b390b87af45d8bb47d4a53a2cac9192367294a121079bac27fe5d0b1098dac27f97c4e8da46916429f1125d899a1694ce43794a3fa0c20c775193a42d4e52aed7a294a74586f23eff2943fd129ca128ca9b214fd4c4668e24f532331b99a161027fc6d0f94cac2eea22867dce51985a3f1723e94a328590b3ec87a727da8c46a7d12db) (br 68 (br 109 (k 4 7 0x85e5cfb10f4cf2e7d926a308dcb9269f) (k 7 15 0x23429932a32748fa1e8da6e0a66fa347f40899234814e91b28f3b7f87f91e69274810ff29a366a3ca7c4087f18c7f93ad390a2c87a3634d1350d297f8813fd21575352153a2751e2b2a39029a90a9d4b9215747fa7d320fe7fa7d620b6378f27f42c37a6a4e8663c98d4ebd06a2f49329cb14792142d192ccac26f515d91b4de164b63f17)) (k 5 9 0x48495a6a0b47f1ed7a6dccc95a6a90a2eb107790a6a95a2ebb26a90a568b9b70b))))
(br 140
(br 109 (k 6 15 0x1d4a127c146ff0fe99aad3793933b795551d2b8d91d6fc7c2f4a923d323c8ca3894a4acc2358a54987524c8d2a49f264bd44c542f64e8da2b2909f51d1f8d9bf0b) (br 139 (k 6 11 0x4fa3e978751128594249a7c4e92644c75bf33133aa97d4de3a4dca1cce724dd770909d4dd335d898a8abbaa9339cc8427d1d4aca14e912267394ad621129f2fd7727) (br 154 (k 7 13 0x8905891c7b99890c6cdf4ce3e94d5429d2130c2ea2d121d0a9424ea454f24292142445c5533448890edb45297a42816afe98aa4bb28c99a7d12350b1274892f70a58d474aeda410795e8c655656368834e48dcad5223541225294fa84145592c55211285a0c675e845c6e5671) (br 149 (k 7 14 0x30ca3a2a8d8ab2b2b6a829cc6d3799e142ec45c7e4e9c8a2a6f2746e675d13328b1f28f1b3fd1622a53d1d0b31c8447ca0a8aaecce369ca162ed33938bb29d3342e426d04fc9d1b99a528a91b3fd15909dc45666485a655c6d484574bfab92f334de361871f28a9bccc53d474c545999329ba371593aa48d91546d3329e8e4550b2667f29cba23e8db0c8da9c9629d15529febd) (br 144 (br 79 (k 6 14 0xab3fc47e6683a367fd543fd136d016a2636225fe351128a93a410374c962528da4288db4d0b1fc554493429c471ae161ee669b9855863e2c51f93927a6a2a47d53455fe839944c49a3fd124ce2aa1) (k 7 15 0x8914c6d284329125097a112bd23e49d4d1542c6d279339ca8e3191551cee8311ba3852a748914ab141a2c22e3e4ed43a3a7251e16670a125ca7275124690a3ed3368507328591426d2344392e4e94e3d9943794e3d92658a2516164eebb)) (k 8 13 0x9ca5f1b226adad3272170913e4585a22cf73316351976d88bba2aae4e51f4a52f55e3627d392ec9930e4e42d154e6122ed391769ca8e2d20e9ccc6675324e8590b84850a748955e363669f1dc7b999154e527176ccc6c4e62a5da8e85d5d69272aa9554e66333a9e14a0a7217763237472375528abeaab39d994129cc33ed09cc9595b529555454e4acc26fe0fbd98f7331334e9764496294c9c224a14f84741c6c85c26bb7b))))))
(br 80 (br 176 (k 6 14 0x4249929d072522ce4fa2b1f90a723ee6283a26bd14e3090fa09872b121aaadb351761771f41e4247d3144d3e24298a73279592b243555b66a8b11f3faa2309124991f4e889a6283a567f18e52db) (br 182 (k 5 12 0x4a4df43cbad6551089265994a63ea6c849ba52a8c55091452ad2995cc44c53e2ca1e33c4cfb) (k 8 15 0x22455c1cbf2f25d912b28a98aa539d112a7a0e2ad2995934a98a3a3a7353e3e4de0e958bf4ad1e24ca755e144564213e49872a9a0a12242a8a2a6514d09c2897c85094a69e485175f9453fd5323e5da672145446e668ace49aca65609fc2a2b21425292fc8aa829aa532b9b8894d5852fd2b98844b6d352671722e3399425d3e33d3cbf22b2b8989caa589273351b75113e6d8db1bd52a890f9aca49acc60f55))) (br 44 (k 5 10 0x2a44790e45ac445a143f8a558a042f49722cdb28ca9398a32c51e2429aa8c4faecbd2c50289) (br 38 (k 5 8 0x8542419124790a32f437ac5022c51e27d0b45cdb9ba5289) (br 32 (k 5 9 0x36c1fc8b58aa4491e5090b1478a9248b12b88fbeac22a49929cbb27e6e13edb4d65289) (k 8 15 0x2568bac46da4295a5289093030aacea5ec5445ac4a754872485358495f4d44d62695a3e8f26b6123e5da6aa88b1b0a04afaa293a6b372572944d549bafa54c8f4ac1d548a9ac86720cb7afab0c3cf247e124acdb4d4bd2c44b4df4cd2f8f8d67dd4c5494e0146f9548740cdc36caab08ea7313e4c94e4d5625e8a92f49929cda45d2b36cea8f44e142fc8a94eaccad5222c7224a1222687af41b48d15502214553991f2113edb08f126a622c9940a532b44db46d8ea25c8b23c73548a9ac8752c4922a48b36cf28485faa49929c36e2695a3e1d4879ba3c54a6e5d932519cc54a6a5eca51235))))))))
(br 88
(br 152
(br 134
(br 148 (k 3 4 0x5d4d349d51) (k 7 15 0x4c952a331c13ea383a8695d1c17d8f0b0fe4faec44d2b11696a649cad445a5afb4968e0fe4793ea9a8747b7aca57c4f226adaa6a1dbc52a3c8ba7ea2132549fc9f85c9c56e72a489f4664e97b4c4e696a1a5eb2a76959f619d2d34e17210939e4674b68f0f))
(br 139
(k 7 15 0x13b4cd0f2725da5687899a1ead5d5111e485ce4a9409514551f4511552a665da563a89f17c5694238a95024e44d9a6ad4ac8faeed62062213649a04bb444ae4cd2b47d4c95a1e27c5f10c99c1d0247e221f4ad49aac43c9f23ca195a9e4ae3228d3313f1356b1c569be5d89f2ee6737)
(br 99 (br 86 (k 6 12 0x15157d0f2670b0fa33a5a42f0a42d5f1448a19d2d29503532267ddc44b64e85cac5ba5e95abe87d248a8a8c4cfb84cd519) (br 140 (k 5 8 0x5c4bd2a46713e33c8535266a0cac15467909338aae2959be59) (k 7 15 0x17a3e87d3d6107519e26770b52670ab6aaa458994a436aa4fa0fa5f144a5149631e46722c6b2b045c2499c295f42f3a426da4e4511b4fa4113e4c92b3688b23cbe5293488899272a3a1e715862614c418f95f2672742e56592e6b0a9f250fb4bc94c7d1329841bee9e43d1342d3549e56a1))) (br 94 (k 7 13 0x4a537157212532b28a2ad291cc8fa991347cfb41e92585299593329cdf3ec4ad1e398df43c8555daefa4b04ba9889d1e6e4ad0f4786743d2b558e41c6ea2250a45545486c22530f4864b3517616519494854e51339a8a8790f948fb479bcbaa4a3690a20c29164e226c712a51281) (br 84 (br 140 (k 3 6 0x99236439d4d511) (br 68 (k 5 8 0xfb4d44fa564e54d1c4e753272baa046f8df8fa429acdd29) (k 7 15 0x41e929ad5490e74a2caca394595db44dd29065534d52b8384f94c4fc1c772f81dd56399029b27c99369f43e8ab4a61e4f9299587487953516560e841a1f0717d2b3e8a48f89328e9a9f487a4f2b558774ad1e266523521e516569492b27ea61c66a4123e9391651499d4ce620c921c469c45561f4432951e1c66a23c88a6aab95a5259))) (k 7 14 0x8111f93a668f4a41cd76338d34cd270b50695a8a4ac834785a9c44925aa3aaa87b532524b492144ae6641976a38ce459a73942503212224e5029491e1074a556409f493a85152a28aa2519226aba1e8cc266a5b55f50c94a2a84cd6924ad0f24a9c90a8126a8caae429f))))))
(br 134
(k 7 15 0x51d6f2ec30d478cb1254a725dc9c49e325496ac2a931f4b50f42c9cc8458e96a29a6958c334e52a4854d63a3aa34b1f6bb216d39093b4dc95a8f214e6364a61f070b524ea8c6488aa54924e92a173952a5a87a535b)
(br 140 (br 131 (k 6 11 0x37cfb2671f2365d9be99af49f09f8da663ed3955553351153ed33266c2a0cbb19d161f6716754d22a9988e7dce46754854ccd3f2124317) (br 138 (k 8 14 0x2826d15a4197646d1f3392749059a9e14339263ee93710c29131f23d172b0710e24eab58f35099c7cbb3fc5dbed17212924c926439068f91e4ce4218f4f4ce5615aa147e6a9f135486724cd752653e41a56e0838a724ccad21526aa5545926475c591b26a95d34aaac69aa57752663e23e9dd25214d446d559c965f6a91132852b1139d1fe2cd5672257850b35517f1e8da894c87f89637a6a831be674ace2bd) (k 8 13 0x52553328ae47a66bd2672b08f3ed559c84238aa411e9f2a529bf8ad4a7336926a9bc5c216425488f4f9378b895aa68bc9c31e168fc2428557211524ad354f8510b26724ca9638c74852b5552516c6cdb4d03b8db171763895ac72666998ea9848499529f2ecad11f45a66928a661caca298e2b52b999771793899cac99a160e293adb1c1c6ea56e7288aa49598f930a32a49344d8e9aa574d8d8c728e95c947112745d3b99a167fce48b94f85a8e51e3f4d24ac4a7247d4921492a92592269ba10b245a2e3693954e4c20cd2468da45ce244da642a5))) (br 86 (k 6 13 0xab46c9d4e452a2a5852522c9db4a929ccac41d3ea4a72812d24c90fa4a4b1714ac722a25aaac554947c8aa3e5f4944590ea5638a542c892ab1f8bc2426a9f8392ba492b8a98f29) (br 146 (k 7 12 0x7f95b9aa9a892944d4b752b1c525174498e53517069c2d2450c2539528a892b2b95147ac27fa26d252d0f3fc1764fde52b44b124cdb60f2129290b124ca12328fa43e0f1125642487b4a4d70307113695e98f29) (br 170 (k 6 10 0x2a63f494d4c73ec52512528ff4e6d22862a257159b94d4e4ff1353fe724ca92a1839097dc8423699a1ea183ad24ae2b29) (br 164 (k 7 15 0x3fa7c8112b8ab1c3fd614e48fa368bd355144829a5ea28d2249131f528a89613fd131f8a88fc566e4aca6d8c95db499a1f4f2a2a1838bb4e5f7210a152ad28a85da1e898f854a25391d5f70916f11f1aca124b32a8aea5d46a4ca260e143074ae2b29) (k 5 9 0xfb1513f074c8a2c1ef32150442e0e7daca8ace443e0e4ae2b29))))))))
(br 84
(br 140
(br 138 (k 7 14 0x1c49930a1aaab3926e112834e49f1f6ada088fa8b1b49ea298b6c27e12339265689f2b53ac713338aaa2b29d9c5f65ae3e23699dc5594a542276a3a53552669bd5c9dac74da0d24616e25d6da2855ac8a6223e50a62ada0cd4515292b4c79888b30ca750cacb5a0e13b9d4191f5fd2f9593e26f333fc99a8cc734e724ed2b42e9a29cd324c9d27d3321) (br 148 (k 4 6 0x1072b6b4893988bd44c9c285114ba0f1b) (br 133 (k 6 15 0x10d5151f4eea2b8a82988513a8c244b7c27cbd4d5564ea6e6d84c9849d63c244ec83ccea256d4da09431b1263f96941d3abc94d266a246d1321) (k 7 14 0x20f1b4848d8ea2849c9328895b5b0a14be156903a1c6aa144611c521444caa524288943074e91b5d4712b4286722e8e256a751223cfb224509f68b8fb3d94a44d6c569136913e3a91256cc5273304f36d068e93e5689741d313f841a3a56a4cae46c468a33107a4fa9507309094cd3125d4e46d27425313a84fa3b8b69509222ad285074e85123656e67412853129a2492b38c85131f))))
(br 134 (k 6 11 0x98a0e538a51952642ca54ec84939be838a525697c1e431f15b6ecbf96897938a187a420b24465656a5ed243e0e15a9343e6329) (br 152 (br 68 (k 6 11 0x20c5942484a3c1064f8929c92721a9a048589f8f9894e6433712bba85d1cf122938915734cdb999865aa4f7524869c3d274255b29) (k 7 15 0x30a4584baac733ec44ad0fb8a9630cf1522d2d5464222d2d22b219985f93e87c7e124553922b114254231c492055a7f0249d4c70fe309f62a50ca426cea4fa3e7d942264b74d51756943286524252d0c28a9f6430b137284e62127d2865247a9c34d068793e18e71959f60e31313e87c7e12257332571f0c7959f71588a524244926a95ca55a93)) (br 86 (k 7 13 0x50c542a28925d15a48c78bc7cfb2d2ada2a9b95583a3e4ac9745507bc91f50c2ab578ad0449a2aa111f83a06932912b8aa5212e65116573fd4e455265084252e23663ccd2b8ac7c8a8f73744c4e9423f94f07a489d4a4a4c55073ef220ea839f71524c25e367fa9f0b11) (br 80 (k 7 15 0x10f46c8f93e49a6aa8c5483a2b21107456222c6b8a3b0756f12baca48991d8fc241b6c8aa73917575839155d65641e3e1159c8e30750d3711b95a92a1d34565415269b1f90834d355b45613552367fa3e9b89d839f6454a788844a2b1f84e148f9f66247d5d4ba887c1d155067355949390a2a2b079c8bb5590de4879f6534fb90843d267dc54a754622456536d) (k 6 12 0x7120551175a08e240c7c504cec1d85294acd35898f99d4dd0753539a3aa226e534ae2b2111547d0720f21c4aeb29))))))
(br 80
(br 132
(br 138 (k 5 10 0x119c287f24cda2ec7f26e922b5392ee6ac71764c5415863246551a4a6a33b194c6728eaf517) (br 148 (k 4 7 0x47cae98e9a8f69bd6c2f58e6d8ab56e6b31) (br 143 (k 7 13 0x6d984a7544585754950f5ea2e27cdba6a2443d7a4fa2ea687f4650b45eee9721e54d434cc835d85da1ebcc852653890a1e9b44a944cd769293e0bb27d4d83665412f58e21e4f2ca92af4a7909b622551a4a2f31) (k 7 15 0x9f2b4528f64ba622b4ae26e89a32a51f75b17b3126826cc54d15a973f8974c513b28ad3084fa3a87af4b52b5130b0ad44885a1ebd30d2e9d05ec5d1d99aaa4593e87a9c2957a63a4256d1742d338ca922f49f45e864cd0b5dd4d1ee6e49d2f43d1998931294c72f5f6bb))))
(br 136 (k 7 14 0x262ab31c97145545354364ead2fc8c8ad4b8f631c9f22d4a26b270aa3c9173398a4c4b90f5153398aee83ca44a61a8b94728eb2d4d639590d45d29a18a296a63a94464aa4da5e364d51746e6631d1746e1e2670753642bb0a525e366fa1ea717687a0e6d8c34b8dba698e9d24e4d5330c29ccad313ed8e2652943d2b3ed491b642136a8d25318b853cad332b53141d3f15) (br 148 (k 6 11 0x2b644a632741c146975e98e6d8a2af4db83c6c959494d58e4d57b1518e45887cad1b4d53326aa7a670b5444daa3494360f21) (br 152 (k 7 13 0x10d45d3347c639335d85ecae3f270bb5c57a4f8a8d4d8e31e6b150832f49f8f83f96a4d184a6a73658590b448b53ed768a826aca30a330b24c89273152ecce29d152ec4352f5147f5da6447532c4a4b492b221abb4c8731917a47a3a4f85d40a26a24e51d20c9f22b3324c7d84d9134b8fa0e8b91f2d6569da66bb29d1721) (br 144 (br 138 (k 6 13 0x58c9ca755127241e568e8a9926ff274734cd7641a2ca8832aec83459b517093a66bb24d87459494e955476a2c711f41d162aec647d4d41ea29f) (k 7 15 0x1795249911f1c88d30aed3317630c2c45a9c21653c95618ca9211663902bb29d33511166d88b4fa2485933039a663ea3a66bb4e51d1765a9866720d1624a95a322ed4f1b3fc8f2ad3e119a8a949d63d344d52f4ae3e28c833ed2b5d8a9aae8ba9f3929f354ae1622c409569f53e6707)) (k 7 13 0x2c6a893a44c2c4b91227d4e47cc74e8bca948909763a6a4fd35075d8bd27cdb31e171b09f4b9128385da9456d47a99f69741e3733346638a517a898f84cd7a49a5c7b5353a18f3313e24ca563a1a8bd6ca1a2f4d5dc9c5585294e5d9868b958611b4a0e649ba674926e97a66a4dc4569773529f2b6388dced133ed1f505374cc5397647d2f4defeccd4c248f29ccacc2b6a2e8448f25291bcdb0cd57b15))))))
(br 136
(br 138 (k 5 10 0x6149391736cc7b6b0aad5842632b56d244c53e2dcad6d9f521) (k 7 15 0xc745cdb01ff1a4ec9d1b8fa2e29c9d4f84b933466627daec9d638a76dab52108326d2117752c6d7617ebb4e9274ac95a94df485078f91b37d4e2ec9731c8f93a4c6532714b1b56c34538ea4e91f8b849cc4a72b5b651e4210236a428daec90ca51f869f4204569b526b0a92a8a8e908fa8ca1a13341d5b494850d4e90d36d4e71))
(br 140
(br 76
(br 86 (k 4 4 0x12b45c939078dc34a8a1a4368349) (br 56 (k 6 12 0x10b14f3345486a2e84a742750b5e88b5b95624d8e42db686a0c34a9d2ccac86c74458ab30c8f6da1a75) (br 134 (k 5 7 0xbb5292e98c9c528c2179a8ced3983c6c2ec835293747d2f8390b29e6321) (br 38 (br 44 (k 6 15 0x36c3f88e3d97f1855d639b68bd446388f5ea5731041dfe4da7c9d5da2e20d4a538ee6d8972958e1fc9d5598721) (k 5 10 0x36d171765194e528ee619b72111b3fca223e4298af4908c26d)) (br 32 (k 6 10 0x45cdb0b624a66b4af42dca72fd3e27d77214c4639b68b8c736d17308bb18ea51ec8ba5c8fa165dd349cc1d159089f45cdb31c95af66259) (br 48 (k 7 15 0xfebb4741263e47a7d1736c1cc9d5da2a2de56242ff1bcb74f8bb4549d639274862e4adb6590c745cdb0d34270b312ce745350b4cca541e42a0c948b98e6d844a0a629087428cc730ca50e62ba8a4f98ebb90921176859138598a8235) (k 8 15 0x15d1ecdb4ad1713a274355e8bfa2abda99b631e2f5105131cdb5ea5617a4fd4cdb4acc713e55a56638c70b310a72767217e4da2cc75d87f14a9d225064542e9fe9ba3647a253e0bd4e9fe63d573a0a25e98ebb2161cc4944a0c3fc8f44a7eda27cbb92883a744f9315da259d49452274458da63aec44a0c5dd443a3fd1b31c2dd12311a827d178f91b3fd7685a244597a1e89231cbda88e4a88aa698521ac544321)))))))
(k 6 11 0x2957642d3313aa99ff694c53f2109d5d9871736c286cece52523e8aad26dd84a218a624953190af4ad))
(br 86 (k 5 9 0xe2a0a63852043a9b48fa27492165393a18f318fc5c40a622169acdc9d46e2e89) (br 146 (k 7 15 0x971b6a4cc487c842525c576339068ea1eb0a04b894a8ea1e6121f315e87fa3a41aaa4fd4591584614c5b6216275613fed24ba9a4de62bb07fda5764dc8f98d5485c3e42890612057a09f5292ebb2f64265) (br 68 (br 125 (k 4 6 0x262bb474db05dadd35a4a3abd) (br 152 (br 143 (br 148 (k 0 0 0x0) (k 5 15 0x40aec8f01fd321a8ba42d4d374cd7647af50f17a9f45cdb)) (k 3 6 0x1b73919d2927d0f)) (k 5 8 0x5051516a23b4121e8ea05515e8d31c51d8b8712c36913e6dd36431f))) (k 5 10 0xb529c3ed4d492f51727d0f1368aa5229e9e5f88343ce31f1069c976fb))))))))))
(br 95
(br 96
(br 140 (br 129 (k 8 15 0x399169f19d1d0ba2293e248ee428da9128c4891a45aec28eb2108df948b6d04479fe2126611d4e6fca4ea146751c8ff147351fe6d2a4ba28c7722c519766d217214ca242ec9d428e6132631dccf2dc3a85a9f0742665285976679b45d449349aa4e98a3a9595526b2b8a89d2de29e87552ae47ad6a1cad3754e660a7a1ac2ab54d3746e1614a4fa14368de3aa649122c8313267a25765922a9592badaa2122ab5bd3754e664de16274a93fe3a2a52142ec671049224ea288ab3fc9d1127527c8f0527f94499a168a93ea59a80e4893a8a3351888f3fc5083935a6247cd48a42d1557c5593b332c96919f572448e9673233d52ad) (br 84 (k 5 8 0x8fa74224a711250c86364a616a31fe23cff45a2639946fb0fe42c9d33c67d65112c875274e2ab) (br 79 (k 6 11 0x2ec5dc9c8b0e64596f1b20ca344c2ed3a28e370b13548517518ce8589924236a3576890ab3fd76398bb4592611abb1ce368991b85a849390b28d534ae36ad) (br 139 (k 4 5 0x49c67c4d2b24efb26f0b) (k 7 15 0x6788599a3eab3fc8f08762caf99ac6a9912156591c529224e641c6c46e6629e3e67bec53a531342c2b259c2889a173353e6b150754e8da29c29c727f906ab2dd0a4c84d1d43aa145115657a3428d1a3aa74e2114851b4339768d12699508a323c7f93a47a651321))))) (k 8 15 0x27d0b2532b45ca920684884c5c9f2130313e93aac4c5d94627d132eeab070a790a06fb25229d5244c3090626e8fa2c873a94ea9424e2244a52565b94a8140c4591ea905d1b4a5558e647a84b23ec53a6f0744c5386720ca52848f54a127132cc45da161229389a0e7d90b4ad3308b4ee069590354e2f131374a6166f9295dc1ca9ac2ad9038994efb98a243ee7244a52262fb26288c1c8fa63138b893a3683c2d13146634f822ea9b3e26a33ed5249ca913384a2a50d27948cf54c4d0b81ab49ca229488d902bb42c264814889922444a057642e56fb1335d8835b636959394c56d85c1e42484b70652251a5bc7c4495b3523f0b4ac224ad9ac4d3e2ed3f37d271f71b8b87fccc468914acad9a84ca256f292a24259e54e66fb42e0725))
(br 132
(br 125 (k 6 11 0x67d25354fc85b1c81903a495263a431d0a7a491542d4a679199faaa9889d63ce47f9462aca923715093b7957338187f2a49d63ab4428ab46e06458989258195a812428b4c8992b58ebb) (br 137 (k 7 14 0x144815053115639a844fa72b784fcdcab4a6624d4419c5514c63219d7b27d4233cc342d5aaeaa4a4a624190b4ccab28d3ebd13a85aba49b1c9da6a27ca79884ed5a8929ed21424ed5b98ab44de62a7d545ba7e2a4ec56952ab2aa8b116bda7655a7c4f9577199851a9297c6c50aac8367c0c23ead15ab2a849dbe856a233342c99b3e6e63899a073731d3f17) (br 146 (k 6 11 0x13f215848b2f44f976a11427d26a63ab48198e7111b49e6640cbd486169909f4ccc31324599ebb9098e4757b1f) (br 152 (k 5 10 0x7d454ad0c28aada2f94ea11c45399ea907333e0685976892671f) (br 140 (k 7 15 0x9ba4e67c0cc717a5849d8198e8b893a670331d17309495c55b5115d2f5353fd122069aa2e893084f9768920d048f99ea38992dd3e2873f5a4cf5352f5d8893ec844553333d1d81a2e14a9d24d8e7115a6f851af4c72b49f24e3613751c2e76a191b99851b1c8d98e9f5d893a86ad1771b37e062f52161a8415a4499f1b51867c6d434d8614549d33d56224a515b154cccf8191f45456b3d86a9) (k 5 8 0x14327c8311b44692aaaecc31bf0b045b0d0b5497630d0b8b98ead))))))
(br 136
(br 84 (k 7 15 0x97a1a56a562a31928f0d4ae369c8a3c35319690d4ac7141e4257e4ecf13e33d3f41d5a29e622a2cf8cccc15acf8c8df98a1a83ca433e368991b9595b1f0cf3ea0e508ca47d133ed07569078694a9d09cd25f61ecad49e569b8a3a569c95a6794efb989314ae0f15) (br 76 (k 6 15 0x6747dae8bb29f0a4dd1748481ca54786a4a4cd4f7dcfd4d10d5d90337e5227d4f310a8c35195da94226c74c51752c7c4348b5da522849f9094e6fc1c818ad49e569b85bbed039892127e0f15) (br 64 (k 5 9 0x989f440cfe5bab452a3f0d0ce5d93e13f5112486c84b224d8d274d241d214565244d0d4c672a1) (br 56 (k 5 10 0xfb46c19f1b4b51545cac6324b2113a3ee2ac70a54c44595acf488a12b62b03) (k 8 15 0xc74348695a44d0743486c853950ca42b41ca1a90a72a1949443da0e18e511755a2749f3e84e5172b1bf0d2a30318cc727ca894a2e825431921a8c87731c9f50850a7d2143467a2b033e9248a87f2ed4727ea227c9237d159c8fb41c4e50a52c36425256d2528a8ce96cc440c773f96ead1765399e27cc79487d295074ec6498a3e52c35225910d2c87718c4393e5289f46965422631341c81a0e89a570d20725949130914fa1a63c6c63959514c78dccc4ce62a684fab4756794b03122df8c9841cb0a1a8fe8690da4a4a31d5a3291a15a51b3c8ba428693e7b13ea541d4269)))))
(br 140
(br 84
(br 103 (k 6 14 0x4d85d56547227351bc9b3dc6c5559b5fca6a4f474e49f8d89cc6e6613f1b49d1789a1646e06a30bacd5294e636554594e489d1c9f99c1c09f1b40c7f6182ba247f23d46ad) (br 78 (k 6 14 0x284ad2dc4c96e50875174712855b150e2399064d94406f6190651568e247871144735b93e5e91a8910d8da2a508fb90c1c30b3a23ce244a1aa5) (br 83 (k 6 15 0x592b4a102c95a508838fc6d46579be81851c6d032bd36570575693329091286360fa99908ad266070d09b27cf65191322d6e1c6067309c95aa38da06ff) (br 68 (k 6 13 0x1466f9871b4aca4bec51a062a250a3f1b1cc81a3eff61a9e3fc388be7fa4e89c6df71514147e3628cb71c4e628d0347ccc28c8b8d93786c2c092b71bcea468a32e845a3685e74a128c5d1d55b29) (br 133 (k 5 8 0x5d31c8ace50d26228a424c491484fa16e528baab2c6a2c6ce215d5a75) (br 138 (k 6 15 0xd45f3adc44ca9b2107548d0483a7331132a08c4819f6132b8a82ab236a08b48d924ff3a9c4488a31fce25714d3a8ba11bce9d431389846190453d03a687f9ca365911b15cff3aab4a1) (k 0 0 0x0)))))))
(br 72
(br 76 (br 86 (k 5 11 0x8b47c7d1ed562b91e6d0da41b1d1708385a3e9493b0d) (k 8 15 0x5918f514547522aa691727e0e52a742f53a3a90445a066388b31cda0be52a747f5e85284a9d1fcbb29cb214e4ea52590834eaf4835514e5d91e8a8bdc68a7948eb6d0fe20d7622a6d484a5498ea3514e4ec948198e368528869d5e91541c8bce41fd7a37d8e4fa07612725b8da3da0e52e4440c727f94b212c93424cb78594ea3a521dcbd52885adea386faae3e948b263cfcda3d88597653c6cdf83a630d0bd8aaea18e5ec5636338ea4549f1dd1741d3a7d)) (k 7 14 0x2741fead49976518690648936c0c52893224db0d1294999e5691e1ccff45438a748f9094f0b4ff23c73818932747323e2e4c61a136c324d128b1464d91626690c1d154e84e91ea311e8b11703678458e635a3c871ec9b449033faf45e90e3f9154e9760df8dc5531498ab1cc8f24d4ac71764489b3d8678391e9f))
(br 68 (k 8 14 0x10324f0d099d75ad8189d3fd7a8ba1a17656c0c8dc351730d442b631818da8b90320715a4951124515e93f5de1b4117a369c428cfb11a1ca0652aecc34e93b10b45a074d29445adb078d94714eb6c2ca49069bc7e1a46d2b18693c7d477f91f21081c551f478bd9490b4a61b310a31fc4999e6d86a2a2ecdf0fead4743fd5a63818908d2c324c7fa52868ad47a65161332b4757a22c7b24c1bcff4ca0e3daed3ea1) (br 56 (k 6 11 0x45cc711b3ecc35e87f6399d031165791e42cac33cff276068b98ead0ad81c74559267f91e4e89cc862e48456c548ecce0620c525218a94a9d24d8e46c7f11641a744ea9d7a99) (br 52 (k 7 11 0x41cff294932b6a25109385a3e3fca52c8fb2118e4fac22b43541ca51061a611762ec3986e9f31e362ec9d29d0b9c8a518e5ec6e662648f41c67de44f9844fd449d9082ed5a51cfc5187f21d5acf29606267392b5bea1) (br 48 (k 7 14 0x85a3f1b37d2f41c368eea520622cc753c9f9091f1069bc2d298691b37cb741c6d2972214a90c6d2f37d07c08a396f3f1bf071b4a513f15536a24844fe14819be53c36625906f81a2e6390331d17a493e14b0349cb094b1b86ab446d2512e5610a458ff0345cc72930d56890a0683dec46d324995a9794a9899e83c34735d82663daee368523c5da628a94e99177072b53ea1) (br 44 (k 7 14 0x1074546fa2b392b54d1038aa8e998414dc838f826a7695db4838589f538a545d3a31cff20f7954515274a229c9d454632122a3d83da2a819bcff2dca590d84458ea3f9471bca55d9292530d062ab1554f310fe0de7f1163daeca74c80ec7294aed1307294a9c7f429396642d06a296aab6c54556c2ceca51a1cc7723c8d2153aa1) (br 80 (br 79 (k 4 6 0x852b45d99e2b5262b62a4901d9bcff5d94e99) (k 7 15 0xdf639fd0d40d2b85a528f93a40d9e672064293297a0e9ca671d10a1ec852354624d435ed1722c63a2f3907b22ea298a530d4ca0ebb10a4584994a2ec0d9936836c0e9210b031746d9aa2e294288ba9963842d449d5261aad)) (k 6 10 0x1767b0f6512168f93f289b410a3e28a942430b51d1f4a67ebbd0421abb20ca215f152c657a377922a83a764217b151d486ca6627d18e9885186a92ad)))))))))
(br 144 (k 8 15 0x14d4bcc34e52b40c1570729e1661a073125e41d398a8639c4618599e538c4a734944bec33d0b8e93e0892750653c2cc34a451b3e721070b0fa7f93aa74cc345457646c6fdb44e6632585892a5e854e59e9489b94ebb30c85a8cc494a448712159e5269b1b08daeeaa488bb2471a46e8f2528edf8f91f37c30cab26d9e8fa531b146bb1431fd355d89161ccc619565da6630cbba1cac18ca31339168d61388a353a4b0b838a921699a2b2b23763115bf91524c899894e86a4aa499e99ce48aa1699c744cc3ff1b254e5154c8998d9434ce0e13749494a751aedf6a1) (k 7 15 0x5dd152369aa2b07097a868d99f0331e26ad15b2b1863e90229d424d9565d49d624df09f51d1d2e85dd8a24618c367ab4998992d4553f40e6e0ad2dc99619570795d242de06ab9be9992b4bd358a861a273383cc42b63696a4e19f1baaa631f28242d1f4ed2f40d2b9f8a19bf031bf0b49e6240cad6788fc2d2d4ae0f0d))))))
(br 125
(br 86
(br 132
(br 99 (k 7 13 0x4525c6d035b3e6a2c92e369743fa94228b8ce54f4ba2a528c32dca528c8725cda29497454aae148aa62679f467cb66ab109a3694a4e86794a474e54f58a047b0cc8e31542cbb274b215641c550b2ec9d13a309ed021198a9fd0b2c4da99098c451b1862a8587123d034dc9b30d9e4543d9064bd553aa9) (k 8 15 0xbea74ff4d48f1022665193b1b9f91f551398da4e8fa6b852368cde4555418d9027fa6b6d13f9bcc429d2611506409326f9364d59e46d1f61d4c294cf1c47930434a24b20c252a3c9d2c44513393b06e21a4a52626794ab11558da6e4ea266a2c5514558b33ca391967a2b1b22a99cdc46d62ada6667df43047928451a26668a99ebea3cb89626792453d6250994da26315284c11358aa2460a7423a9e44ac4529824daec24e6a3fb3d0222a8f19481274a1a5e5b9473311e4ea3661b3d5303))
(br 136
(br 138 (k 7 15 0x24cc333cc723c639999b93f5c68b5f256b730ab4963352622a7993228fa67895a5650d8e266e8fa3699d14ccad3312368fad351549994c94753d51536b36d04c732e0db53260de4ac8a896b990c53361) (k 7 14 0x1374bd3519e86acb2b2b317063cdd3f67a565466a8c93a8faa41e50d58b12ac8a8aecb14c98215ecf54cb42ecb15448d9625654550b3e1a98ce4548989516793aa996ccc53c369e5624cc9d54452ac63210d4cc5dc6aa31950919608466626d1eca54c849a324790263ccc9d1314998e2755e2bd4e0feaf1b55b61b3d5303))
(br 140 (br 96 (k 5 9 0x8e94a2ac8f224db0336d17053a746523d9e51903619b6a9) (br 76 (k 5 9 0x36c53d564491f0322a8f9625db1d1723e85a2a48a62a91035890329d7614f31476170d) (br 84 (k 7 13 0x1510f64b93a44aee989392069ac6e2b410898da4e8aada4554f590ff31e2a85893308651250d0f6c71859e2170d23eff4484482a32d04610f2c0d44a14e94453a3e8591b5e59e185411453a451864999e29ef23088724d3a6926a7f90b56c4e4898d93a86b3c9aa0715a0826d9e8ad04c222e9d46d0da890d5c66275) (br 72 (k 6 15 0x2e227ea9a566d1142685289964679f562c711b23e4ec9d8f991152748aac58f3506523cda2c48a29ab12c82cc542762ab14ce6a2c7330324f1736c2a32740d626f94e858e30d) (br 68 (k 4 8 0x236368924ec0c5451b49d630d45cdb) (k 7 15 0x1fe52964529b5359c86233c9d2e93949e9ec719e8a94a51cba24d43a7c0d1736c8d89faa76f12b36ec4cf99e7d11b41a279922acd8fb356386d33c31e2a678da475ec9ad3e068bac46f906139635759894b2740ccf5889329493ac5768594f0d)))))) (k 7 15 0x1fea9c96728a9278f8972a6a28caaf85b6c4dd1b92c5cb498938c0c819be96a664555324f174ac36906af8c7ba8923c8c728d5796c367253d39b488f1b4810bb28cc39397981c351245c37b1c6d122968b76386d81c35325b4a725a85a8693c5c112af25e16db11293c0d83312666fa4e46d2b54cdb1b66f6357747e82226cfb688fa049723c47abca711ecf30e62a9))))
(br 77
(br 132 (k 7 14 0x37c8f28ca3aaa2a49329e725da6441aaa20e725dac42a4db2f68e8e8a35da7240d5323e622ed1d22b0336c5ba8698af6c240cdb4d49ccc6aa8924236d1226289113215e88351c33d8f394755240cbb2f563191760655da046d09ba36992dd768eaf4db40d1258c9437c58d1d0633cdb2c67233d158e890af48ab1c4557a8198ea321576a1) (br 136 (k 7 13 0xbb263392a45dd4d4fe36142bb2a452ac6061630d1c4acc965b4712227f0d5894eb090d525768ca4b510c72a63692949264a9496431f06a2c7125ba6a176da268acd257909c923cda49342a6c6ac95f98e1445e9254b2f9d2924c532ac9536d508a92dc812948d2c495a72488b2a1329172a4a2cd436d2baf9495a66a106a9c4cc42ed474ae636d3e899102564b2bc8c74c9033ca86c315) (br 140 (k 7 15 0x42d154c4bd2168ac845117685c344862a7d19e5e8936195e22a639cd392da67a170d5da845798617b1f18f0b4c9c43e8bb2bd42792368691e13242aecdb37ca330caf50a2433d7a498cf24d865d90b31cbb2f429e170d4ca44a9a3642ccf46cb6c9e1a8b9472eca5456061c48691e995eac4146718da5e839be42d152484ae371542eea454cf0df58d1d0b9c858aad1b1248f31d0d0a746e2a589f532a9) (br 84 (k 6 10 0x31ce241c2c839471529c23ce2a9932b12a29ca2a37c8123e628920e97a06256cf4e428f2253c2e430d2168aa3ea1) (br 144 (br 76 (k 5 9 0x2ec83224204c75da3b5124c5d8839ca92a69beb6c544bd764be571f2368691e5b926b1) (k 7 15 0x6fa368b124812f6c2aa92b1167538a9a8917695a76a4c941c6a285c3428d768a9891be834352544820ec242a256d17725bc92b474bba4a8443486906a11632529e1616f310e241a6ebda6aa4a862b39)) (k 5 12 0x2ae8eb2a1628d572065b0d4d493c5cbd17a5196f1528e8ac0cdf))))))
(br 71
(br 80 (k 8 13 0x1198e82591941d06bd2d68e4ce56a724c446069c8a94651d8d844c0d82266912cb392ca99c748ca9e43acb2b90854a331d4e612cf13a4492736e8e31d3349e568ec7c304fe48465469529a88bb051b9393949d35476124c509b691d15e2c7851366ab69474e6a311152a8c869218f4758c3068e2eac6834e46098e8dcae331524222c7328d8e86893a2cab22a3b45d4324e5649d3550cab4ae8e2563b0cf29632a7a0f6f0ff4324d06b1) (br 134 (k 3 7 0xa3a568da06b1484cf) (k 7 15 0x914e4b12649cc24116a9a3aa94d4bd45cdb838974ccaf40e5607341a568eaa491304ca4ac594e4910e24597a54b042dd35459525eac46da730944cc4aaa7231e20ea7392a660d1c9154a3a51c3990f332be562a62ed1d712368a95e99cad1d5e8af6da2e4ad1d4cc304b139899e3e26516774713389a3a90898a9299d1e7657dbd1781c6448a724852d594cf958914752b8191f8b8994ac60a131d5e9b725)))
(br 68
(br 80 (br 96 (k 6 10 0x3fd7648c846dce50911a07246af4a98d9fe2f48d4ec644c863236066d88d2457b6106d234bd398cb31) (br 132 (k 5 11 0x102468ee42aed1d37c28d76b1a3b0336c11abb36ca742d326faf4519bea9) (br 140 (k 5 9 0x549331533cdb1526dabc61af4b10bd45c85c35034c8b12949942946bb) (k 7 15 0x8537c1fd855fc8ae75b54189d5386da35352067f9b8205fe5c6b2bb4ac9da7f3992885e8d7f0ff371769cc96f21bf5317648c946529c33caf3f8ab37988928ab515952712b4ee4b0b8691547c8e92351125a8a6743a4c84839466f8df28e1aa9)))) (k 7 14 0x625390db928a938a82146bb909472f4db4e6c216f0336c9caa6ab090bd7f9254e55584ac44257a8b8712de06c1206474910bb4857b092a53a28ea940cbd176a3a562ed3248953591824c94784ddd138d85e9b7470c15497a90c545ec7c5e946bb7fc6440cbd36d6e9aa162f48b4251918238aa6a9398df2142dcc1549165e9b73732cc446d2126632488a32dd212570346d630d))
(br 80
(br 93
(k 8 15 0x1214648cc2414a296c295a66420a64b94a99849391cccf8cc94425194ad332f0994d64231cbd40c4fd325299f0d8cc6c236b29ca1221b6150c8aa06a1cac8d4c886c0e33110ee329278cab62a28fc853340d09988652127721b194b9394462aa322e5ea3210692a0469287492651909985a330d132bd0e641a2e422928cc84bd999434d45ec6637070994251a2436149509858539ce322acff272653f9312170908d3988323463195e9254662e2c29bdec4697606c1)
(br 72
(k 6 11 0xcf22242946c72068f8c78ab0cbd186678fe30cdf53ada86aa419edf559464294a6188aa74cf5ec6453a163c8fe2c7191e469626a236d519cb42485172f48ca2f398a832c649cc953ac1)
(br 51
(k 7 13 0x6390d22cc73059f390c19c9093049cc662a9d19e51956930c190a3284a2b1d09aabe24d53113048d98263c662b2b2064b97a5a94633c9d28d8f4713f37cbd5592e5a94609940c84c1424a9578df28d8f0b0c725d3a2d4fe6792695a3b1f)
(br 65 (br 60 (k 5 9 0xa91fc1b6066d952c11091b54e4e99ebd10a4cac4c31624e8df2159ec7) (br 210 (br 149 (k 4 5 0x41d31444a92068d93ac1) (k 6 15 0x45457c2c83ac4cf086a9c9d8c99e04ca9e328493a67af4a936d8240cbd33d6237c85264a32f4a963d1c146c7a3952989195898290dc4609278ca0f1d)) (br 75 (k 5 10 0x36c84cd46d97b4349c8699e4e92658c64409b66398c5e9622050957c2c7f0fea9) (k 7 15 0x13231cc39c91d4e693212a442932499466793563952618a957c444c925444d236e7254b0431cafa78a6615494946dce4ef091626d95229c9d2c4db0ff53a8ccf5e888ac49d33d8e31d1137c7bb89865791f33d0b18263a37159587f2c4af36cc730ec649e3b19)))) (br 142 (k 5 9 0x99a2b1b4653123298b050717a5a98e31d499095298a3236ac89343fa728ce15254c58259) (br 163 (k 5 11 0x564a92d428d8e9aac4c12063f88da06a71fd164992e6d84cd034592f7762d4f6798f2b) (k 7 15 0x2aca533c549b6c119eb513a2b8d66399ec313345546838c745d0d4c84ba2ccf29cab50d356fac4909112a6a2a4a2c6db1916d50d3588a3292a0e4cd253199855926165313d935b0c45072620fe598cb04998a93f31d330b6a2cc78c89941e931b49e3e30507126559075798f2149e172b)))))))
(br 134 (k 6 10 0x10788adcbd146465074b532bb42c88c84cf23a95898a0eb72f68e85aa44e60e3bac2b8a565456533e422629794b4733e0651ccf4e636b1) (br 146 (k 6 12 0x2952b45d03232bd1a4790618ca7234a749093a3c94a2757a71090af4db40e323ea649ca564ac595ea2e81ac4609624dc9d2ad1b8b8cf13ac12c60691) (br 140 (br 62 (k 5 11 0x95a426da731527446e2a30883932b74eaa44ea444acb75fcaf425134e63621499559feb1) (br 50 (k 6 11 0x8a8a52ed3990891274852ee068b8a55eb05091be83a226187fce45d5b97a22c8360aa44e4471ccc154d525ea2eb1) (br 38 (k 5 11 0x24256467cacb72c85593a8d9660640e2e5eb048197b090bb5ea2e9c9b6990bd4e5098d9feb1) (br 32 (k 6 14 0x1390843d4742f5825889154d54418ea48db48197a368bd45d0a176a4c0c4c6aabd36d32348f2489621744c8f236b055217a6da64792a4b10e85ea2a991e4912c5172a6da59) (k 7 15 0x22b2b5c45d4e51d0bd4c84894b212f582588618e641a749154d54548b13fcab418ea48db4459321b57a4684c97ac11853a3c9223fc9d548ff589032f45da74a8a06a4a428b9b69907346d7b81a729a9b7091166da448bac46093aa9aa88530a9d1b65ea65111e4a91feb10e85e57a992c4559b69145c60a227faa6da59))))) (k 6 12 0x2a4e7075cc153549170739ae67d0e3612672b15260d142150337d624ca42608b184aac4e451e6f1154d528481c5528197b37584ab588852458265)))))))))
(br 131
(br 80
(br 86 (k 6 12 0x33c9aa1a17d13679fe44b0c98b6c21eab37d3e4562e86ac48b9b64f952114a598b0428c5f4948385a266d8df36c67aa49f8d88daa5172ee6618667a9234aa62b1912b8aa2711) (k 8 15 0x52d1641c2cbb0bd45e16a317a54b0c57c4c4fca30ae8310651aecab858bb2d5b619e8fd0c5dcad8721058cc61627ca98c83fd299aa92a1a3298aed2b11621d4f5593a94c2e43332724ac9f0e651b0d0b2d4af143469459a85f2be16bb10b5daae424849f5893517a3c9c50b2a485953290559aa1694c958236ca928a899fe6dce42bd0d51a26559b747244458e686aec5d9b69f8cc6c8590b4fa1a42c732448345a262a51324546242bd6db7c90894b048da57215e8bb44d3e46d530f))
(br 77
(br 86 (k 7 12 0x149434511be3e916208dfbc932810fe9122a87cc494898a1f3946e1a46c95c4d3e454c7ce4998bac42767e48838aa49f8a8526a29a922a927e3613b5dd6386c6d1558c6495a266da1e11640caca927c4cb6e2b11) (k 7 15 0x17b1b37c8d9a69585922444a32710fc53264b722e1a8b87d0b28c9c4995e89911339add3eb116294a720ba4ae8f218684de16699cc8598687c3487ca6622a6d3162b8a724f8b151d231b15e2c5a661c84df36e32a92524c929548db34cdf8690f92a3311))
(br 71
(br 86 (k 6 15 0xdb092ca5316db4c7f04eb4e668ba1a4f9b68aa1e40c4488c6446e1a27d1743622990a745e364591346d4b2dc690631dd0d679127b14b4ac7b67a0453a65a626288a9c9d6daa486a564ad0d43d86b1) (k 5 8 0x22c60af50d12b459195ea1aab1128c9314655286b4c2249923b195eb0c2f552db))
(br 68 (k 8 14 0x61a92aaa9b21069a932186ce4a49c57102ec54df43e533117a435316da3a4f88e97498ce43aa3a7154c646d8e236d6e5aa442dce686886a2f1b44d4621f0d129b6c6da6485172f52b1218da1e5e9464b61ac45e93e949178f8a927cbd45c5e93f4323a4fa2f1f8c8bb1cd2998b0430d0f868d342cdb040d250d308a3510baa49fe86a448aaa299a1f3113eb19493222e4f9b654d546d952d4b3a186a7b6ef236d1f92ca42a65237ca336cd32ed033160828b72262519faa64fcbaa4aa43fd391231b54932db45c245718dc3632ad) (br 86 (br 96 (k 7 14 0x4acdb494a91fe8b8cfb388d8cf6fa2b1727cdb14e3f99ea9aace46d93e26696c5c42d5651a7cdb4deb25671222eab27cdb26753b4855a6e368ab33caf2ed031727cdb9c84f99e65205533109fa4a95c2c85c6d1328d3e27492c2db61b7794c5532921622d068994630ca334d5242c92aedb637e2f19) (br 88 (k 6 10 0x4c52946c445564953a156d333cbb408df8ca37171319c932a4a5230d638da1f0d11b18d135591b43c4f25d062330b46d469f) (br 140 (k 6 15 0x33c0db1b8686990d8ddf469dac30e7e86d64310a39fa2e5114667d1c86adcdb54d4428cc336cd326729435533121a086d46368a916a71fd529115311) (k 6 11 0x47c4c93a40c5c4c4995da669499f2d25630d32265b64fc550f14347e92b692d86845b4ca336d022aa86a9c7f4884e94e67b4ca32931336d0d88869a3e858fe67ca662a9)))) (br 96 (k 7 12 0x114b21cc85172f5311e4546aa98ce5292722b23c8ca8b15632af439aa6627126685a3e57a620df2cce4bb4757a554554b298ce4b6859aa9d51d54845c2d13242a1aed3e13e51577218b822e16899769f2366fa42bd0bb90c5c9a242a9186bd45c91474e319) (k 8 15 0x1567f9bedb2f517061246370d22e6d93e8c84c8e23ccb61b110ab6d97a2ecab4f899176619a70d88c849592216e42b4ca330d0f1474e53b8cc6e1a0a334d338ca6246cd338c842733138cac51a370d45885ca4558cb314345587920d87195e90d21e459beab4fac434ca330cdba290b9b90b30cdb43e52243852c56d0b78daa69493b552f43fc9d2caab43162a391b4a4ff4893e8ec7c39a533105bce47b37c5d444b251c6d27d1d8f99439b3aba932888ba30c58a4298c549d9c9152c5224f9f63216e879bed32169da1ea32b69db0c33d47909222652158c6e1aa9)))))))
(br 136
(br 143 (k 6 12 0x97c6d2b302bcb1aac95993a9424f51ac952c0e156923616b1b50a56cf2562d7510a1c6acaa8d05351191e4b1266825a9525970f45526373f) (br 103 (k 7 12 0x93d155115f8da57394a5490af4ae2629351352a4d9463a763628cd330e4e24c7f21c8f1872b81aa48192b2ca3093b1b1263e90f03549c48ba9e5391b4b503549e4a4a5223c9328c9b54a041398bad661a6e362a51b89a5620d4f4ae06a1) (br 148 (k 6 12 0x91585652a52726253e4e54da4a99638154497186c39256f5994d5695255181a9f3f0c39fce44ba7f2d) (br 93 (k 6 15 0xada631924e8da64811e44fcffad92e9d09d4ce8475103c693aa12c2a4ac4266569b94f7915b9b94f6f162a494220ca72b68da6d336526e8da2e23669a073f4d89f95f1b40d4f51) (k 5 8 0x13f5453254c0d391531b14fa893952519528adaef1334d2b4ba62b1)))))
(br 140
(br 111 (k 6 12 0x1439c9439893227c98a64974dc2c13331126539133f81a5e29d4f85a4f29099859868d84ccfe8a93c7c1273f2260697a4e6d88936c978f97f47e16a12165095556551126a1226362868da8606cf) (k 7 15 0x2528f9de86c32868fcacdb141264a724e891eeb62c458976c329cbeb2a9952823f73a2aee9dd0447ee6a99476b04928cc75d94e548a331e3ec39f830e8b41186b122423fab4dd7750d49a0b0e30ed6a149d9f1b0565558fd16824896b30d3b58895ac52947e4ed32d2b594ea087f93bc3b2aa7216a895158d69a3d3d41a18b11454ee7e57aed0b33e3703))
(br 148 (br 80 (k 5 8 0x49467987034e52712789a7687a5633cb581887ab27f94586a9) (br 88 (k 6 13 0x69a272f02de6e89cc64a4c541a1a5e4952f4492f67c0c9f99f392c29ab82a88bb42d2e9f94f4bd4767cb4a793133d8727) (br 152 (k 5 13 0x4fdbe9785a536df5068626d4b56d4765d2b2454e67c0ca1c2c89a0644da667a172718d979bf0f) (br 168 (k 4 6 0x4b440e7e6792edf25a53e4f39) (k 6 15 0x40c67b7cbf96533b2d656d226f034e495c3cb29871a63712e6b02aa965c892b42d03bc8a1cb6934104ba4ca7c8a925a5495551291))))) (br 135 (k 4 7 0x1494ad794e56f2b695aec8997747) (k 6 15 0x24b2742c85aae8b85464a8bc4cc32ed4393a5642d2d69ce4257279c92792a5f7913951e26959275d927514c750e169952467c7992a5eab9254bef2125a8a1789664894c9474b69303)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4.main
