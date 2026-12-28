import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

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
    ClosedState 116 238 (0x90100000000000000000000000000, 0x4dfc764800000000000000000000000000) ∧
    ClosedState 116 238 (0x1000080100000000000000000000000000, 0x4dfc774000000000000000000000000000) ∧
    ClosedState 116 238 (0x1000080000000000000000000000000000, 0x4dfc774100000000000000000000000000) ∧
    ClosedState 116 238 (0x10000080100000000000000000000000000, 0x5dfc775000000000000000000000000000) ∧
    ClosedState 116 238 (0x10000080000000000000000000000000000, 0x5dfc775100000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 140
(br 102
(br 138
(k 7 13 0x7922d3f4249f9479ba26338af97b474fe574d5d495a276b0bfcad13ce829eff471379ec8d0b5053210687922a74dd13c488f2ad2b44ed620d131366396f2b2469a43c8344d37bab7c9ba5ab181d6ce5098b37a3a265352d4a6571b)
(br 141
(br 133 (k 2 2 0x28f37) (k 7 15 0x2953f48c6055a48a560a5479be2fd35234fe8eb7aea5353f48ebac50c5a3a632d013aaf4fd2658cacadd0e8a27f2b50d13628a4d353f2c75b44d5dbaa5b2927e9bae256d4d4fe8e5353f5c547a1a273d))
(br 111 (k 7 15 0xcca52a753ca2a532b4dc284b19498e55a6e4a4ab4dcc72f85097a58a14951e432142558f2a744d3717a5597c4e3146a514ab31d134dc5f21cc41634594894abab731d8a99a165353f9ea3a6d1264767a85849a9cc7122b7629ec53d4e51469aab292dcc795a6f23) (br 136 (br 142 (k 4 7 0xc0b15751d429f3f1b5239ea6745) (k 7 15 0x1130f61ec87579a651956638c54cca75ba0c62964a3aba9edc4579a65b9d4a292a24e96b144b58b3d4a51e15b6058a998ada9e534542d2d3283ad154d48c994eab44a54e316b64a51ea1c3c528adcb58b2b)) (br 161 (k 6 9 0x1eca51b44794a9b2525893ad30da4eaac15ea54fd3a4996253a8c9ea82a3a6629c61949293a89b1ec8f4fd2629562b7) (br 181 (k 4 7 0x47ade4ed1d3d42c15753d1d3395a26b7) (br 166 (k 7 15 0x2ae33a4c8707b53947618a757994918f69d0da3f87e9893d528f6ab0a3ab6c59592b15e37d6d36898a59e8295072b26cad5887f17c94a7b3f53adc30842ab58a4e9620d3a296eb4ac6ababf2b49d379486292aad9ea3c62a7a315624ea16990da52a16a3) (k 4 8 0x13f94a8e93cad372b69fcf51d))))))))
(br 142
(br 137 (k 5 8 0x1290a331d3a33daa16ec762ce49117a6a8c72458b2d) (k 7 15 0xaf2f48493ad51ab2942c6ab1c11ecf4a47f24c4ea9c4ea3453a52bda285991ecf307334a5aaa313a31c2eec698ecf4cd3b455184a4cf51a75aa28c8d3c851ab61375314155888d526cc74468ac6945c0a76ce50ca726eea84a54275aab298a3158e0af34cdf37859cd78d1e48637cb348d36166d52653937ccf4452363a768a18d26cc7a292a9d369451d49529a56a16bd2de133d))
(br 106
(br 99
(br 135 (k 3 4 0x107434ad13) (br 149 (k 5 9 0x13918d0f539a2a7451ccf42e9a99c845b9659090e899472dd3b58cb5550ab11bb3a0d6289a4315) (br 51 (k 5 10 0x59a26a7d1c4dd563591e898c54da3685ce4a7aff55) (br 170 (k 4 11 0x12d9eab2b326d212ad3a42a1283) (br 163 (k 5 15 0x12144c08f15d624cd35935fcb750d579d85bacd15558c54554325d138d93683) (k 5 9 0x4f5292429e92d24639c55334f50644cb127a831e89e9649739))))))
(br 111 (br 138 (k 5 7 0x27691a17391375894690d1c1c53758a4289cad0f) (br 132 (k 3 5 0x51d5a3aac50b) (br 144 (k 4 8 0x18a67a16831d433e9a25a46b3e8b2b43d55) (k 7 15 0x1868ab1254a364430d651355426cb19c889ce461c6cf4898a321e8b811666296287dd4408e20ad43d2b5898b6928e85ce5813684ea8c94c4d3d24889b3c971629cacd3f2a8c52dcb12e48d30cb485887ac4c596891ce5479e93d4e9e45193a85)))) (br 78 (k 7 15 0x23d132260ceb142477272399bc8f41884a0d5baa8b126c7d17484936509ec8156acc47a7ebd0a1a0d154fd629b8eeab29a4b8c53d97aa0820ca15892b6756435a92a186aaa98a4ac865612ac550ca19b8be0fe36a0cc51cc0a64287926849eca3478832c4c519c2491590a232b2b5362673d03ccf4cf5250695b229bc842ab0941942479361bd0926c8f56a8d66af) (br 75 (k 5 13 0x58abccf0a3a7a99a5249abccf41957431dc454b1578fe55a6c3155eb3) (br 66 (k 5 11 0x2c49b24c5086b2849925435a4c5f9583dd353f296861471548ca54789528d36af) (k 8 15 0xa31d4951f48d04a97a4c8a0a0c8758abe9a4690b33d292c4c5969b41b5622f4554de429e86d0f42aa0d0f5189230c542bd622ccaf556162b48d10eb12bd9e14a969025ea8e2b0935220c7a1064391eb1284b2b88ea4f5219c96756521174589332d2f65687847ac49333c0dab1578b1204992559e8343d46790a5418ee0b12f62aaf4d96f2b50f33e267f087c4d3f58837a1f135b8b1598a4accab5550f67852ac490a121d62a9b1063a95ab3051cda8591eb121e5a2174d2f6422c5218acad5e8b))))))
(br 138
(br 111 (k 7 14 0xc4b62b286abad746396264d353d0a359a1e2cd8e19c4ac3d622bd929d1622bcc94e9d4588b321e3aac53a7d162538a75ba14589569b8ab2de562c566146b4d9cb7c853d5394189af4a2aaa9e89dcf521a392112264cee9a4f4b1918a74acc785a52c5) (br 141 (k 6 13 0x14658a6c9e97c589ac10bcda5abfcdd5ec782466eaf34ede0b19ba8ebe8305798a834e4591d5639b9228f0cf519a71327e13a6387d4ad9e8ec1a272b) (br 171 (k 4 11 0xa72cc934e8da424fa4297a54e7ea3146b7) (br 91 (k 5 10 0x48d4108f44cfe4994f4d2265194ebd25a29a90cad5ec513b9cdd45195f6b) (br 98 (k 0 0 0x0) (br 94 (k 4 5 0x15b4dc9bacc96a7a90a9d13) (br 66 (k 3 5 0x4dabca730c8f) (k 7 15 0x59a8c29cb317d31d66aacb49351859cdd2b44cce9d0a334d3a5593da29372658e7b19426eb331cc92ad4628d374ac9b579372acc73d9b426e53a754636a3c7509ba8cab59831c6743d3aa3588a317cb3619a67d))))))))
(k 8 14 0x4a94e58c2479055296728d89ca3cc314edf3aa7442d292c50a216862c69a8d96e42ca544d3d556724a50b21233c8da9b75a289d4294aa30da1153a0c29d4e5093286d4294ab10a1a14b39499e52c4c2c509a28af52cf55b2d089aea9ccb56e28e949fc8f33e3688895d34a72349d2f4b12cd2114e4ed1145e26264ad215622ce432d6f91b50cdf2365bc842de9abaa229508f4b49b5b9beb157858abc6fc846f9e41ee222f4a76f9322bd5a9d079186729093aaa8ab2dd5741b1e7ac5)))))
(br 137
(br 138 (br 106 (k 8 15 0x21296a1eb1132509128eacc439664d94240af49ca52485292a8c284b1c2856e6297a8510f5896e59a2c4252d6398a5ea442531d59a1e559225e8b315658ca57912d645815c6da9e9248928214a5a994258e9d10fa0a424ad0f51cb794896a46d226c7d2cc59a7a58d1bbcc7459917339c93984ad4294a15b8b52c54667894a5e9bce42ae4cce67694cac9ca5253e831d59b7c31ece28d6a6796e126c72dd421bccf4bd9f62566a9) (br 111 (k 7 13 0x26f512575726f4f0b363a6e8dceca8a76aeab6a7d944b6a2b0a669ea435f11643c53a2e77532c6959379cac24e52d9dd34931395343ed5efa2849687abd334b55b953c794d26f394992d274bd64ca44e5614e94d948b563a371d2625993746d2647493288b3338b0b23672cd3d4c65b41) (br 91 (k 7 14 0x3992c7b18a8b0bcaba6e3b116831dc325394acc52c7060eaa14c4b30a159e3695916b13168e294b5474bd23695956459f4352833116ac53f8ab31e661452d2a54f2f23a33b4758d1da68a3294b55085f14c9e5fd3719a5f13eae2391b6296618a7f60d3397d7c56e72a98cdb085a95253ca4ab54eaf0f) (k 8 15 0x16635a74c51334b5475f53a55a6ea9837ddc59638589926197a53a74b52961e16b0f294fe424539669d2959ea306b3253a4a98a31d9a51ca50b52f59252cec9d8953358f6b2a694a2c87a3a9cb1e30d6ba394aab518b10ab33cb3519529d2542ac9b51b34c533895334539562ad8e59a8cc53884e6f64a53764a765295619e53adf612c28494aabb5a8cf61625296a63a8d0b2f13213a629fc4f146429bc7717d86106a32645a97d5630c8324d8f2aca3638932aca3a8d9f1b)))) (br 132 (k 6 12 0x26f470cfa3cbc9cccd2116a244b52b6d222d1b290ad245396aaca15a8529a59a8648a72b5272d594833daaba90a52ab4c999cb451cada6b34568ad51d9a4e65b3d) (br 142 (k 8 15 0xea8daa49114d56e665452167a521be97a22b3152c319e5c932c73aa746f946bd11224ca7274eac2b342a456b3521948bad34bad6d31998a94859e9525251adea78de63898947294f5be598458f65992e81194731664bae49892e88966ab5392925c28e525cacc94d6c2cd5a8d947472433d4e9112b42755a4b5478d89d46dbe93093568f6ab12d248b34e9565fc478da8d9eb50ab31c2fade9a1524ca7a9d0df49ca5662a53d448499469d2249502aa36c74ea84a3a5a49a44df25aa92b45191b4b49d1e4a3498a34389321d22b5126449be4cae59ed515a538b34e8d54444c8d53c8aab3184912843c922b76391110255a36ad09d0f51b49936df12e46cf6b75a93156c512259ac5) (br 150 (k 6 15 0x1335a98ac91bea6a372b2530f19a2e44be86a9a6ea5ca4594d54a6969ba9aa7ccd3d132c55696d56cb6ca53d9c85a9ab333153d958c2b3a98ad4a53159311) (k 7 11 0x272b516e5a9bf21262a689d132b48b234b16220fe37ade519bf4d2625bd5f37e9b1194b34bd15b294c52b53ac29525a82f8ff471ed394ac4ee8e5f67295b3c2a4b5a39224f65653d494f6734d43e42d5)))))
(br 132
(k 0 0 0x0)
(br 155
(br 144 (k 6 11 0x51d7d1aaabada8895753e721862aa8f11aac54b296d5553b51e2b4527288aae8dcf4c9a768dcb45958aa38c9555472c7572db398a94346e5b31) (br 152 (k 7 11 0x342a5ab48931496ac6cd222a2aae2ba5ecbc4cad2df446aa4ecb6a5b11336a597b2fa38df2eb5d14a8d98b2d2366f8a342af5926b43e992b516b2d31428cdfa3a2ebd2dad6cbe7315041962df28c5bb1f2f44497a234717a6fa22c98a95b29) (br 148 (k 5 11 0x16166aba2fe88cbc952fe5747db4ac4cdb6899a96af4fcb693f66c4539356ee254cd9dc553d) (br 150 (k 5 11 0x43ab2a3854ad31551d9a4e5599e98b1149c4f4cd88c2d3b) (k 7 15 0x5d18ab6ad2a4b342db3d315339cb549d84799cc92a65e0a95dd5fa3a7f4d2f260ca7b49532fb084e99aaa955285699ecbd322da9ea8b4732abf94733d45be297792a4996e5a90bda8ac7696a9616ad8328abbada2db699ed1e36171b1a7f3d59c870593f859c18c195f5653cbd0b9c92f25f555844394b4ab02a7d34a5aae2ab395e7022d4a9b1cf447a7a16e5ade4f24c973b4b362315)))))
(br 138
(br 158
(k 8 15 0x2fe5f17a83132bc9522ded22668ead445d1db3af4c59ca9c6fa228d93331d4546e735b1452acc79c939bcd3c586aa28463d5437d2f5585ac44b737ec266e36a28b56a9e6f224cd55543c8cd1e52a50aaa53de52d4c91b0f2106796a94aaa8a75ae25521bf4755d45081b095134d8e1e48f264a9a2cbc4cd5e6385d5496a58e42d52e2a3a9b1bb48d5534ab48d2f2ae97b1c97d851b2fa97a36b0e0531516732b)
(br 167
(k 7 15 0x2c567484a3a1699a776923b7932429d523cb92dc91221ea3b352d576d243d1dbc9931127688d5c96a3a5ece4b095651d9a2ab6131e3a3253baecbc4e49898ea93465494e99978a915266df42d55244ad2bcd84579665296a54886668aa2a5394e8873365ac7889392d2bca72671564e98e7d4b5be2228ed2c4e4a9979625e6428325e5e6425f2d2bca22909c4a5d6dab2b)
(br 149 (br 83 (k 6 15 0xaf97962df4e466c44b706296266ca521585be9c8b1a62b699b29586223356e51111265563368a4789426511668b32648523d3aa90ab8893f5ba4cb0a732d) (br 65 (br 102 (k 5 8 0xb7112df07d4b5be2a65e4c55f4bd478d92c2dd2f46e9a389844a68f11) (k 7 15 0x2f45355ebfadc7b23c61264cf37c46e8f112ae515be9c9324e95557547889916ac84579565994a5e92a870c52f597b487fbf8d61af5626caf0b7294a26a8fa5492e8e65c7f30298d1cc251e222bcb32959f2f04855e87b5426e8f1b1524ecbc9612b913099eb1)) (br 89 (br 173 (k 3 4 0x6a9ac4ca1cb1) (k 6 15 0x17cb70b7297794c56d2fc84a399e37ca923cb70d69db56da1aa54a7489c8cbc4bdaa88a1cb10d52dc4e8f311b6893355694b47d2f4a52d4692f279244593272271)) (br 71 (k 7 14 0x98e74669947d19aa58fb6105b9872f2584b336d26a8c32de2231cc367db42973a328fa25e4b444cfb6e44a590e37d5743d9a334bf5b06d274d54b467579be638b12dd2624c6769866a5a12edb6914a4ca73115599e712521298d92d2624cce3e8933c9474c51d4bcb7445521f53295) (k 8 15 0x19a58a6c931265891d970d54448e2ac8b24ce216e6ae5c90eaca5a8ea6c44889c5376d0913e92f46d11358b26491b1aa8d96f6916f9515e509565496f11126cfb6d9c0f4f23599a90852cb13355e67a4c5e9626f8b52958e3e96e9b38dfc1567b266362acc3888b531c671f48da4d6e193471fdbe0f24c99c4c9f44e90a3d9329335a54c88df14757c6cb766851e36889aa5bdfe9605899b2951e36889aa4aabcdf11b354df4d9a6c72decf5b19a33479ce99115c6a16ecd4bc5db084cb35211e66233542444df2dcd5b68593885bb3487ad8992dcdf2235515249cc52a2d457b34df15e3d9becf136c716d5a99a4a932ab2f488a5e5eb0cd65f))))) (k 7 13 0x28ea9a8b1123cc718eba962df0b78e9931b10e58ce40c99491edfba97588a7228b114e6962d4c52d294b7cc92645ea8c41992b7064ca5539d9534eed620d572f08f2ad7ab6a3b39b392f55d1117a4d9573956ee6a718e5784e4c936db55d4b54a28cdf4446fd6d6a16e649753956d7ab3))))
(br 136
(br 149 (k 8 15 0xa4ad52119e9095b16647b3c4853d5cab70b0df59ccc966488716ab4ccd4742c5a88ab294b3d569554849c93290cf58b2d2925494b4be721529d2357d9095550d3f51c5cd2d2113f51eb2a5a43333165a18e9d2daa909b636c6b52b24fe732d4867ad516aaa9aa51d654ce969786a98a5ab26cf216a3a677727b233328dd36421529d19254a42b5554d53165b1d14e4eb024a50b29d6a14eb54867a265295a4c0df58a31c54a433d2751b5285a581a6a62c5296da1494858132852468f25a929b4d36ca59494a1653ad456ecb3d236a5ae8a54f4b52b2b48d2c5968b2de5992d54903de36921aaf228b163acd) (k 7 12 0x29c679853d152b28a930b42a5a7aad0a3216b7a8e99d2d2f10b33d722f89cae5612b4ab53cf56a27ab54ac744b53d5656a9790a2e92ac515a62a1642cc5a190ba789956529478528f683132ad0c529655ca68b0f4754ecd))
(br 148
(br 149 (k 7 15 0x14d1be8dcf467ad29184994748d9e85e44acac749a694d48e7ad50479062f94eb72be97c6cdfa6a46cd15f4fe962866fd9d574fe8a3550e50cd51b4aad165e9e89560d2f29b455489521c67cbcd5296a0d356a5855535459e365b9aa9521c5568e6496ea28d55acbeba31b311b4895dcafd6c29d5a6f96e2ecfd9a0c55b9be42cc56ad342beaf6aa37772366f9476ab3e431d) (k 6 12 0xb35a97a2b6b2a9ab5554c22d489cc85f0ea44942a724dd42b5be308649465eb0a9a46d61536b637d675d287510cd234ea32866ab52ac684d8be1a5652854e59dd56aa9))
(br 152
(br 142 (br 98 (k 5 8 0xb79c95e6f9e52d0f24aa9234992b529a29d3225a991848da49492549928512cd) (br 103 (k 4 6 0x49966df46ca30b946d529ca5aad) (k 6 15 0x12b0614f4755a99a4c8baa5ab52a4cd56ac2a685c98eadad6720c23aad6370b12b859fc66a245a8cd2f42b7399ead50b478a4ad55613d408f23aad48d2f572a7))) (k 6 10 0x2d43691a5e8955b4a72bcb59eb14429625a98a5269a4c8a6cad4343d6e8dcb443dbea68df55d459594d97a3620c754ad0f51686cd))
(br 150 (k 7 14 0x1615c432a8a5a9aa870b96aa8b41524a4b34cf949ae9995168e18a5ab3c5f68ea0da4a3c8dbe5b8d529c2a5ab9109d2c4c558daaa794799d24b7a69332dd3d2aa4f6fb4751686293475dd675b53d8dc8539) (br 156 (k 3 5 0xa4aff4d514bea473d) (br 142 (br 102 (k 5 9 0xb555541bcd34546f33f48c62a1799033a867b2258b49) (k 8 15 0x53a674b0c92e549a5d14569aa872f2449733d2a2b2a7a50c91539453259f2f0274bb8913aad534d5a89846aa8a6d09d6a89db294b6292f52e8a37c991d5452a24cb54b99e945a09e40badf4a8951755a28b3d33e5e1065ca9226d2a33d0ec1d4499d2d2f6aaa43165e9e93da4a82b50c92e54115fa8acb49a58c2368df594d5438952cb4b504f2585795268a5e5495a86794e33e8b470c76294f5197d74628bbc2ca4d345996a54972cf4ccc56a8a3aca64b3e5e29d6e33e3721)) (k 6 12 0xb912f37d435368a51e36c51524e94742d33316922354d1f4bd27533316aa2ba5ede4b9525553168a2fa5bcec8dd05476842d6d22d6934d48e7ad517da693a5353da2a5e4f636cd))))))))))))
  · exact (br 137
(br 138
(br 148
(br 105
(k 5 10 0x495373044dd3b515929c91ba3cbc3fa5f5f0adb4abcdf)
(br 91 (br 89 (k 2 2 0x2b547) (k 6 15 0x93171b4b22bea5b2f1b79f63d7f57cdf2c69c8b55699da39f424cab569474a97aa128e6495b310a8a4cc3a594729cf629db62fd875de36d7)) (br 84 (k 5 10 0x64c6d39063db5316494734ab45b59d5869a2e95a4ea5ad525ac1) (br 168 (k 5 8 0x37cc728c85254cd1631fc932ea8e9cab41acb335d5abe93a71) (br 182 (br 77 (br 163 (k 2 2 0xa3166d5) (k 5 15 0x2e74d5955f64ae2aeaaf2f56c64ae7534b5312a6bea9b372b739)) (k 3 4 0x4b5334dd47)) (k 5 10 0xc94e48336c24d5a0ae49d9ca164ac62cf61a39ae51cad2cebca6ce35f))))))
(br 151 (k 7 13 0x33498ab49ca8f6527256a4a4e5794954b4d19e14eb734d519c9395c4ea2dd51488b75468e56af41ad2a928c75aada4956d5355a968cf5e8af927672da6b284a94eb24b199256b3aa386a51cd64e4fa2ad3b598c958ebe24c56a8e536727d2cd6e534ad4e52d2cd52d5) (br 166 (k 7 15 0x6c68b6b56cc72acdb14633edaadc6d4b233491495855f8da9f372373d0d7286bea49825bccc649b624a9b9572fe366ab2464ab4b58c95acdbb3aaf3915b9ca9eb2d1e3218256c65334b54b548df2bd7f51d6e51d39236c96986a87f2c9536724ab31478ca966bc4856cdd3956d3d51ea33b) (k 7 12 0x3e98296af454b54a2a6e494a95453a96b24b8ab4a591934d45ada9224aada62bf262dfab8324ab2f63269aa37d0baacf19be952d5a7ce49ca36465311334c4fab7df57a28a9bafa5bce49cc6d9213a5ece6ca1499bc6ca4ccc2f4b29f4d78c8d75496f396ad1c6a85fccf8cb13672fb4f9c8d5568bd5f49d051c66ce9896e6fcb592465614c53d4de8f53))))
(br 106 (br 163 (br 174 (k 2 2 0x33d29) (k 7 15 0x13baf93b565a18cb3d692535b13a97a72a7912232c4abf7924297d9d4316ad72cc895892f4842767290c655f49d9e52cafa8618259a4ccf2c5734dedab0ad4b4b3259ec2286b5bca253994d34a688ca96afa8699a4e97d35692cc895893b4852f49d9f65)) (k 7 13 0x4e49ccb4d7494968b3378ba8887b305b615e5691a549ed9224aa6ce4ad0f6c935e669d129a69294e454b5d12529fc9c86f9aca6966ad2731b0df35d955d0d72b686a6a969cc943d8862fadeab96745948ad58d3997a4c2db294ee9ad08b34a5255955dc2933bbad2ad93935d1252ac496a7255a9a97a520faad58cd7af92d5495b2ad1b9393328a99a4ea796badce4d724e32cf)) (br 102 (k 7 13 0xbd1312a73d576ea536cb292c4d94b49993a6c85d64498ad6522953158ab44a5255c4bd4b6624b5124a4bd6084dd5eb78b7af97f29a68ad3062ed709497b4d44844aa6c8ca51108d2f512a7d36ea1292c4a7a6adca34446cab56a266a79125ad354a14ab8a2591ae863d36cb47) (k 8 14 0x28467cbc5b97560d1c4c547beab25d565a689637c85304b73aa533911b67ab698b0aa6a52ad16e60a2ed719233d3d9c939255be608a75b813ab333ef6a7d144e45d94a7b7514d304d725e5295568cf4f499a7aad52cb45b8b73a8b7b19ae0cf889825bb5c2ce52499623890a6796ec916e67a442dca71fc93b3e524e89d9eab65ab52b6a88cf5457a33cb72265215e366fe67c4499cecbd2fe50d575fd6ac88a1aff4d2fe2fb3697cc4cf2eca45469f715682dd5e5f8812d4c72765f331621755a5e94325d3b2912f4ed1a2ce3293b3d9233ca19a65b97a2d53a33c67ad59156ca5ae33c59d73adb26608df2feee67ca54f49e7325))))
(br 140
(br 142
(br 106 (k 7 13 0x51926172bc9acd72682ccd6a331cdf2a6a30b1432ccd78598456d3f2fcd7859fc1370b6d92a7514f48d7eac8871aea32558305d24cbd4b4ab51afe6660e8e9d10e15a52aea8352525135466b951274bd3057ecf) (br 103 (k 7 15 0x63a942b685b169d31cab518f63a89d2acc746c9451972bd0910ababa72bf29d4a17255afca735e4a23cd7234ea5eb040f659a3d0e278ba3c88f274ab5188f1949d2aca2a8d4e6bab41d48d5397a28d66df) (br 133 (k 7 13 0x5e96e3bd0c9b182bf2ccc29494e582919559f96625ac14fcb348f164976a2cc9fa4659e2f4eb909ca95821833348e4a5b9be5d52d274ab5699b7d182ab95a6f8abd0d232b33392dbc29536918c14cd235f966c7) (br 108 (br 102 (k 4 9 0x29299aa25e8d3251d5750ab5f4c75696ea5) (k 7 15 0xb329cd716f58e768ba8e9fa462df252dd4399d9ca18288d25ed9e4b9115a790a39da2e28e677514aaa84797b25021cdaa52f46992ab4c1ad823c699296e60a94df24abdc28baaa2a527452b1d55a6cf42dcc152b6ca2847af64abf)) (k 8 14 0x23c6094661afcb3156ad18ebeb3460eaeb18afab34349c59a873bc2925305392b67e5bcc7a6823e4abf17b47d3cd72b428b675fa9e9ece4b5b162b4b33055743998bf2cc93a7f3d1255f98659b04ad145b296f2ed0d4d4e6b628ad3adf252b539534dfa896f5f54537e8e9d2dea2afa5355b5169e305395362e2b77d5367e13ba29574d55d3913db7d0e8e2b4a92faa32dcc1183752dead95757165a2ce666a7)))))
(br 102
(br 94 (k 6 12 0x6567a834b4a6a5b8513a53a5426f4d6250629d83150a6c6cc152b0a534c18a9d44b49541a6658d6445585a6a5b714948a9235664ad7) (k 7 15 0x6ca7b551066bdd52508f053e8f3748d2da6ab46badc29d5adf8a86b95aa3d352d429234ee4ab10b713d3650755115aaaa3711373999d2e937918c1a7d1caa85e68eb8cdc57d0c05bd820efe5d5c74e455471950b4dcc7a78b142cd931e46ada6a942953785aa299896a968e589af59))
(br 106
(br 133 (k 7 13 0x133485234e4ad26e39a4660cdb9c93b90d3499a429c89cab33750d3b4869b7527228f37306a89b6bace69b6d272a194399d945e95a4e4ad325462b290abd3a4e58e6f98325099abcdf31d624cc59ce547325462f259ce457b5cc95f9336dc5450ca1ce55558d062fd372cd4364937339372cd4356835abcad2a5af2d) (br 139 (k 5 8 0xb7ab74d1832ad214ea5b3302b6b6b351a4213356d06a35f9aecf) (br 157 (k 7 15 0x4de9ea1d1d391663eb24a6ab429e9bd368ebed6d75143a3d942ccbd4195f56cb52509b2dd372ac6facd6223c23cdf32562b328e2bcdc7f519b617d48d3a58ce42bca521d3a58966c95fc542cd5b4e8a3d3d623f82aeacd550622d929d2c57f3314da7892a9aa8a5aa3d3d5a1252e567675e6722caa3d9d59aa8a8d571656521bf9592ceb615541a8d7ecf) (k 7 15 0x26783099d95958aaf449cd645a36cf1334fc28b065e9572d588ab4992d484d7678cfaa8b135c591ac7d6748f17156e724ced64dcd74fd238dd9c6bb6e2b4726e4852d4fc6b966a794a91cdc90a369bd0e8e0a51fece6b92658a9f374fcdb14a499621ad7e6dc8d758a84e64690a5a93accd72fd9f4d))))
(br 138
(br 100
(br 86 (k 5 7 0x2cc9695367644a6dd4b5aae6f8b15d69a8729aaaa6295) (br 91 (k 2 2 0x254d7) (k 7 15 0x1371dcd729c106a7ab7394b67685afc58b5ac1d353aa31672cd4626ea6a16a35f9b669af451a54539830a51754d9dafcb14e8535235f99e53a8cdb34d7a146a9d352b1b02e882c890f3b42d7e4dd6228d2a27685a36bf4dd7adf)))
(br 94 (br 178 (k 4 10 0x4cc14e998fb67a9a16afce4d732347) (br 184 (k 6 11 0x599af394b42369bce4912b5462b4df43d9c28ccf2ad666be0c535234890b46cab4de726bafca9956db) (br 196 (k 4 6 0x9da9b392b4d70ce2cf374e69b47) (k 7 15 0xce829d7e33e747d4f67228e9dcf55d36d8292a0410653ce5466fa4ab11ae929a4494d72b4bed4539588d74e547288d76e5b15e55134d3423747a688dd34ea60a4a51cb7305ae2373d11f6756e84cead660a4a9c858ab4d727b474e69b95)))) (br 166 (br 58 (k 5 8 0x652ac9d12558a942dece9513a5a54b3d26e9cdd4db) (k 7 15 0x4e5066ba8d2537c9eae24f4744a2c4963395c5630b7589b747419231b7473384dd7f8917f7136d22a5083a3aaa48a54b589ca96765b858cdd2d0d331d6339a38b3ac646684a7624479864d94e6bac4baad14748d5a3433b48c9ed557158c8d96f472454a69)) (k 5 8 0x5255d1066ba8d2537c5d4eacaab431d379ca3691a4aa513a4944e676a3a9f2d5754b65))))
(k 8 14 0x2c6feaaa72a585992294b14e68f4d5c53d06fd34c14e6ca1926bd954e4e53a67a662b4955896b54d3b4e557273851be8ba734528eb1a724e74a4e84296339c28ad58c85635852752b4d1435368e5f5459c8c1515af650679668ec69af599eaf49993935c752c57a2c44cd4660dac9cd6d1b679b24b5392c4518f63ab249caca4892d50ee24dd92bd85816f3750d2d85b5ca53269a33ca742c67a66c910b193334e8ea6cd542fd5b2f54f99a17399d8c94a89ccec2cc9585b257112d50e16a885bad652cee7b4d1716256264a9a4a893b3c8d5b25)))))
(br 152
(br 102
(br 170 (k 6 14 0xb791e57adcc115f1b26edf13735cbfa685fca451625715fd3f8da5a126c7ca64a0eb2960a3460937216d72b64a9ea04065859b34d62571205062174d3a95aa5) (br 86 (k 6 13 0x1142ae2aaea4a5d03cc554f48d692d622ae9d4b8a46a513d5b55d88df43a8652852d52896c94755d496a95634d0a19296a9e85477aa10b4752d62b29) (k 8 15 0x14322aa6cdc23688a14a5ba94d4470a4a451f4a3cd36ca536ba444b196860af4a52c5118a858c555d14b4db8a4a8315b2268ea7832a94b56169a53d5b50ecaae853d1c5968f4353e7a7517588afac285aafb11b288595e5096b2905a94257ca4baa73664a2a32942d6b51d175962a5c517968394f4d91528d98275125bf8a9b7a9e4957e60a369a1029fa6c9325a9291b8aa8c5b9468da1444a3d6246c8511b4fd4e4a95eb73057ad7)))
(br 138 (k 8 13 0x28f1113d88acab69654b5ae2c922b50eab2955596ba3e87d5aca437c94a235d4a88131c9596b242465a69aba576faa8b124b55d626e226d5118e54cb592a5137514c79c8cace475b896aa793720c9b35cba16f7152831caba9a8eb8c2c174ca6391ea9156d32e255ade220d71ae5d6493735d5b50e9c1754659d854aa5ea5ad652ad12a4bd6741936136c92b54e5984d922c95f9ae1569bce45f9ae9bc6c2b4c95ae96a9a7254d6b5969f2527ea797edf859392b43fb248bb5da6146a295d6f6526f9a6c92ea97ac66ba8ea7a737d19292d96a2bd) (br 158 (k 6 10 0x67c445910e67a2ea3956a7ab45165224f654b57d16aa2ca68e4a4d336440a52c118551652b596750d5ba6c6dae08db3efb1752d2d49e7229f7d4a55abd) (br 94 (k 7 12 0x29ab88c137d43b28a5254c30b216609beb8a246fac4a1ccc93b3c24ecf51a5e3655116e46a4729246a7dc55a5c55159452d3fbe96e6dca42fd6e6d8b736e534d2165baa269c8dae0fe538ea5ac2d3312929d466f96acf6490b5467325) (br 90 (k 7 13 0x36d210a72c4cf4687ad71294690252a4442eda534f65b98d1eb248599e2c4d933dae3a92219e498b264ca475aa975391b690885afaa6ca442ac4d96ba726d1895841029528eceba8b8aae5f6d10e51a5f7d948949929512b75c6911535b2ad2663243fa7e57936161356d67834b5ca524512204c721447b5d632d) (br 146 (k 7 15 0x10b6269ab8a223ad5433e9a2c51a96b2485ce46786399eb11e460a56ce4a53bba8588f37fa58cf97929234a515e51c4488b5d5515e51b24ba294c9188366de34d5e67a5b6716f24d2db3d2d2f9190b33cd95452fa790b54672ad) (k 4 6 0x9b0b29b3333c8898451546699beb1)))))))
(br 146
(br 100
(br 103 (k 6 11 0x469ad0b274a11a4a5046a468da4ea35697a57d2742d6ad715a274a52b4b5469670ada99734f85a9c28cad31d3b468af31e162e64eb3) (br 133 (k 7 15 0x50ced514e51b0fe6395f430a357cdd4f0a12aab2a76fad689493b3bceb1a1af33b693753d4bae85f10d5a4cd3952e5b150a7358832be862c94229765485395642cd749dc752d284a250c592857a2f4ad3aa942f69ea59be9ca5b2313728d27565215797eb3) (br 138 (br 78 (br 168 (k 4 10 0x1295dd895c56b5955f54c9ba974d0bfb39432f) (br 107 (k 4 7 0x2aea5a675f2bf4d6257b) (k 6 15 0x2aa50afc2db292dab7dc5a565cb6ce4aea7389252dbb129cdecbdb3623b389ca9a4b6e3671a8c4a525b6e3672c8afced1148d6daa8aab232919194ce5429b))) (k 7 14 0x589742d0f426c4d94ed32dca2214aaadede49966b50b7a6b545c55fa694da8a94918499429b554519666e34e9e34cb7598b3a043b2eb555385b9a7295ad5f535116bab454c9131ef6d2ada59d5535ebe1ccc769a732d0b72866ea7850a8cb72bd7e6b96628d512dd4ebd)) (br 153 (k 6 11 0x93acc4b88d5e96e52a9c5694a57ac4146bf1dca752a469392e9d024c4356d0cb72954e22dae59ad43da76c7) (k 6 15 0x295231aa56acc2dd5e5a93735c2866e0db4bd374dabe86286af6ba74579be50d6d2dd6aa73d9622869d24c69a9c9fa36d74b84dda557a7e9b17b5117eb734e462c56729)))))
(br 107
(br 142
(br 103 (k 5 10 0x2e4bd2842eaa249a7e546468da34a588897b5b99d7c3597f0b23727) (br 108 (k 4 5 0x9d1d45bab45ba46cd1825b95abd) (br 133 (k 4 7 0x3549ca9e55e867b15e6996e53b045facd23) (br 148 (k 5 9 0x57cb709cab4974994e555b7432a2a196e6dcccb7a7f1b) (br 83 (k 3 3 0x4fd7d16f33) (k 5 15 0xa6afb1b2bec8c9c0db5ed8266aa257d469d2b51a318c125cb3938dba196f332fa13b3f25e667f))))))
(br 136 (k 7 15 0x2bc9728cc1136478951743d1b5b2da8d64b85b9633753c2debf3f50e7a2c4cf96ad442d4e4b9628d186438cf51967c88a99733753d434a53f2067a26d0b25cd358ab42dca71fe6656c9b36c6b0f67f948c11ed238593f4dc9fca62a1364aad4ad2e5b24fc94c5562cd1629695a4a9164b91a19ead5a982d5) (br 133 (br 106 (k 6 11 0x8aa469b2cccf1625a972568ad2cccf459264aabc126bf33c954855e911363da46679660f659cdd5f33d2757a7424d5e4e966c1) (br 88 (k 4 8 0x47c542d4cd8aadcad29f2333cb3) (br 148 (k 6 10 0x2fe8f18247afc5fabccf0acad5919baa68d8c12ce876f0b534d1e598b3b78b367d5c5f9365699f5f) (br 172 (k 0 0 0x0) (k 7 15 0x2f44b53d2d6919b65bd34a1e557ba10bd35a366c9442dd2327a6cdf57a6905e9b251a689ba86bd34891af72a750af5bd1e39a4e6d84f45fa68f6a9967374cd39bee2466aa256847982db2dd7a3adc433cb348c7b3046cadd7b6516a5bd61b285bd9712508bf5befa81))))) (br 148 (k 8 15 0x136ad9a75754d4b2dd452b7392febb95e5f967b7d0ca8a96a196e6dccc52cdb2de66a29a7232366dab63f8a6b6a99e2c52d8da6d9cb35b8a10f465236a236cc7aef4ba1cfc5f5932df163167f1adb6a58b54e6b624477175c56cd592dc49b6e862dd9b20c6dd0c28cfe5f51a36e875b99d7ca1aa6919552faacad4b6aba9eab33948eb612a669468b2b69f8a2919669bc597f555392cc39b229cd44a6ab3430afb7b4e9737) (k 5 11 0xd52f4d3334a8aca6a97b5469a24d9729d6e2dd7a69c542fd3f46af65bcccd904ea8cb546a36cf)))))
(br 142
(br 161
(br 133 (k 5 9 0x1c71cdb35dd3b16f62e9abb94bad8bf60d7c60aee4dab659d5c6098b5beee52d5559a9b4f) (br 108 (k 6 10 0x14a182a528e443d15b2cf4ac885d56991669e42cd4a669894a55aa127e3fab65359356d1e23ca6a8a592b54e1ac9b52d66304b35fad452d595d502348ea5354a1a5296694b3355b55) (br 148 (k 6 13 0x2b4a695959696b513a5696d5956bb96bcac93f52d6b9b14d516ceb7adaabab2a169462ca6d2d4597afeb7aae36cb79f967bbdcc52e7f9118213693366bfc794dac96f5f18228b5f5beb659a9b55) (br 83 (k 4 9 0x4f54546d6f31652d336bedec8d955156d55) (br 153 (k 6 15 0x2ac55a8cdb14d294973051e9383a23abcb71b65b9dc93926aaacc5dd272bed62db363054da5ab66dafc56c97478a324d7e7f12e3558b5bd3a89) (k 5 8 0x5acb7b2f7366cb2e445be9ab5d2d3b3129cab35f))))))
(br 95 (br 179 (k 7 15 0x46ccdd7c9b0a551a366a9bf5114e24736b711b9da7a99c2c1fe52538916c99e48e177f11e1695e304cf238b730542598d92cccf42efe051366789b56ccf498cf5998646d0b0da599b29b4884c30ebe3653637cd5a893b4ce16294b35b8842cea24bd3b48d362b32936533af89b2cd6e6793b21e162f0acca6bea896e2b659ced23858c16792c35a364ed1bafaa248d1b8596e5993683) (k 8 15 0x6c926c1535232e6cf1334eebe365af93d6c4ec7336d3a498bd6c9374f127ada9fc108f53d3a57d27595516794e858b5245b294d546099e91b8233ca742c66b6529aa88c6099e91936e08c148c6ca673faa885d549ba791c2669da975b4488d608bec2d4a918b524cab6794f5ff822be93a16a8ccca8b3c274b905465408d25a922d94a6aa6b08da6b0a5299e91885a464994e6d224cf1129199e2f2454628e222d493a95825ba8456c9333d1a4da169396eb3)) (br 89 (br 179 (k 5 9 0xa31e4a5ad6ad923bda353b1b249a529b16f27acf99a52a4a770b146b7) (k 7 15 0x6c93a53a672f48d7716f3f49ccf42c52e66a899e6ca4e49d514d9a608f43ccc790bd99a8d27535492df3b4f6174f04ddce5e0df35a177352e7a26c85d3d4649cd924ca74cc93adf0b3ce2c4ec975369e9188d26cb79fa4e5452933e5e306d9544a742cf37f10b9da669fa4f5b)) (br 83 (k 6 11 0x17f5bccf4fc49ade6f8added234d93d595294cd6e08d5694a93566a24cd3b85d9c0934185f33525394ee164d923365a74f) (k 6 15 0x2b6c5ccd234ecdf36cab1572754446a4e9db3cd9051b054d48cdb146cf99a4ea4a722946f206770b27697a46d30dfc591eb9ace5353f48c5a95a5ed6db256d3948e165153b4fe529b)))))
(br 156
(k 8 15 0x2be60afcb32dca717e5995f5aeb6a7c54cf50c19fad9673d234ea4889b4dcbf2cc9f9063aa9c5096ab133d7a204db5f4acafa8d15e9b0ea48ad53a136a8a745aaf62a2b28d1365788d49ab26da7446af446aab5d6a8b346d431666153f4de3d7d2dd5b2928652d3326d731594eeb6bbd0ebe15b47ebc6094b4322a52ab355252b39b9552849b2b6b34de4e2ccaaa86d51b6a1dc45f54abb9625aab759a7c2cad97f33ece14e58aa2af4d9512dca896f675fca89626792c675f8b742eee59cb15657f2aabf37e6e2cf514de7f23)
(br 86
(br 170 (k 7 11 0x2cca714633daa35736546de96d9c8888acde52a1e4459d0b888b7d9e524a5aaa1a5427f15286d933e2233d516a93b0c14acdca6aaeb4d0e534b0b352d4550f1e176fa5bdd409d40975959bab69da866086ca969acd) (br 184 (k 7 14 0x1a68aa168f16424c85cb54f6714f8aa169491e9b2ea4cd3f69ecf5b19a15153f17159796215142ede235272325aa2e4494a6685ad6ce0939196b672ccdc4e99e42d0e21d0b3c893b3c9d5189391a52936a32148b25c9d136df34d62b329a53616ad94fa8a5343) (br 205 (k 7 13 0xab10b54591528f660ab691a3c5a93b52d1e9192329461d9c6ca1649964528f6ada468f9ba6c6fa7e5452942efe56c9342d374319e59d915ed62baa7a33d4625291dbd5b42d2f33ca3bfacc04a96dfc5bd2dbf966cead97f44686a7) (br 212 (k 5 10 0x24633d0b6369eb9e2ca712fd7b1b3710258aea28d754bc792c6feb329a9daea97a5343) (br 219 (k 7 13 0x11148c19e6ca1cb128ece129b7a466795748e1767bf93b49d3fadaccb79aa9687b56cc12163a9b258a951e4fd233045befe8fc58519876713a6ca6cb23176f6c485b17852df675095b15f0b4cd6737137479110952db3a9c4f50b4ce2297a765e8a6c2d336a8b4dec4be448896eb527ead9765343) (br 226 (k 6 12 0x17b2d58348c67b1b4f29c948a6c453b2f5299e891a956297cdc8897a9491121ca314ab1316d8dfe6ea113a53529589114a67a97acc2f6c8ca67a4a59a4a65f43) (br 191 (k 7 15 0x2dd2328633942918ca96a945899e8d0b3c186ca7a8f514c72769a2debe29cb12cd0b5599f11222445624f54b7d14ab591529d6e918ca33d0bbeaf414b42ecf6f146592dea118291e2e6e5996756d4e2de8f26ea12cc764dcb3338b495e9dded912d49f976872905b9676752e169793753c5bace2a22c97274c75899ed5) (k 7 14 0x8d11aa310b46cf432b34bdb0a96a865f48d4b6162d2a8d9ccd9192ab108f20d8b25ab7d9e6e538cf599674f591a1c449d8b24fcc1c58589473759885dbcb7acc26e6ea2a7e9991685a369309b1ad2641b0aa7b399129a5d4eab50f6b3aa262e9a5da1ca4599466792a4b46558858acf06d5))))))))
(br 72 (k 7 15 0x17e8d03051a5aca44dc8d514e85992e8d18c7f678a8a86bf85af44e8cf42d7a2f4a7348eb4d1512dd7b1529e21d2f9b8a32d4af26cb70de4096e8f5f8276b30ba1b5449d432dd2399ab65a6a25462aa52fa42c5a9126936515a68a5b88954089d4b48904b58985a953b4d29ad9ac8a7ced4305b984c487240a754a4b49d5751291c2d510b55fb3daa2869bb544ec565355) (br 51 (k 5 11 0x216d519e6cd64234db1d6166790b6cd3450e166cc452925315081859b22b33753652cd) (k 7 15 0xa5a742ed34438bad514ba6afaaea946a8b6ad6968d252c19aa52a544cd3b636525a94b7516a1274d5754a6ab6c14a469ab4385c8453449a34609669d94aa22bc59a76163059e2cca748c69912146539bebf2e53a3ac2ccf54442cd321d665c96eaeb654a2ea6dc449514a4e9b74d26e5f93b298a8594ab2de162de2aa89b2a5204182b75666ea68bf9d94da1ca59a83))))))))
(br 106 (k 7 15 0x26d471fc931eca69262aea3d353a5697b5b29b4b0b72f69a5fa962e92349d173c90f0b0a394a4e8da435d15228d5d448ad4e9214452629729a3cb445d23446b6bd94d85a962749396ccc25a9b224a324e9a9fa4659abab10b3a3a67451915868e8b89b438af24cc15f8bd4b425a6d2d536af214ad2a46ad369d24cb35888951c59c58df48b4daa2419fc3f926b70fea792647aa54715) (br 102 (br 170 (k 5 10 0x952b69ab750cc121c4a4c146e9aa4ae296a34a6a868dd6481) (k 7 15 0x2529e9d4811828d2f40bab72b46cc4494a3688a34bd2c549a6ad49e9b2499625ee14183294ce7aa494d306224464e15e5fd36377529b5d0ad4ab0a5acb411f4d8d8a12d4b72c41ecd38ba36a3cf56958458cb48dd262227b11408c8ac2b7336b08f634eb685c4451b06525351b3057b15)) (k 8 14 0x7e5be7c85a7a90a534732450eb6a6a7eb12522e62264962ad28ea195a60a74568182b52562e99a4f4d0b0d355b8da5b4756460a72c292a56ca67aa2af491951526365b95abaaae0c1586fb4748d175e834d6b1b2dc4793d5ba54ad04dadd6a4e95a51d2427b1ba3a5a5f62e91b5242d23bcaf69a51d1748c5696e8dd3557648b114d4a962b72a25896ea30a8a969d51ce45f946c1949791925d15e6c9b4589f48da2ea3cf457cb421cc92fcb1a691746d479e8a72c65ab509b518819e8a358ab62315)))))))
  · exact (br 107
(br 106
(br 137
(k 8 15 0x36e324a95b4d11b8c92aaeb04b30bf2329d608fe232c15885495a5c86e9322c4f8fe1fe9625916a31b6b7126589b6bf4489f17cbf2bd673317e3f8a32dca92cd1222458d34b32aaa6967615685a952892c466a5a236ba9ab04b35c85fac2c11ecb392ca4518a32ce4eb3a2e49e8e15a8ca8c932cc49ed7473596f4b52518351e4f5b147b594641d7d6766d172b6c1adf7b3d8af15a92a8c2e66a92acc1591e51aa69651ca397f49465258db3c48b02589020b7a0a9b33152b696f29b095f2bf35a48af99f412373755cb7ad2aba8aa08bd33e6628e36305614cf36304bd4cc60ce5b7478ca4b15)
(br 140
(br 138
(k 8 13 0x6d97b392e29c97b3719e5ecb42f562608c93072ac4c8c99a4a96d9499a6f5f1452f64692a5b5913726f394b525588519f74226e5ec8d39496a21c5254b6c2152a355d834d17111260d366e3368e53d4715b49516660fa56912b136e724ce5b0b0db549924cc274fa3295244a8d825d4b697b594089b9f56d322710fac2ada1d8bd9b95a33ce2cd29a568c6afadd633510651e6a8da6627eb1af6abc8d33a48459768da8c8d9866f41)
(br 133 (br 96 (k 6 13 0x55d3950d2113a5492e49cd426aacd3e66a4a9a8d9359b843656869cc9455d4351e669cc744e68e8ba872d) (br 102 (k 4 6 0x5895255d3544d349ac8ccf) (k 6 15 0x7b569669924c9b0b14857aca921a3a9a5656667abc5791a47936850b34c95a64a2c4869e679592c55e9707b5d97a10259aecbd5899244a7557137c1b322c6ae2c57aa9))) (br 103 (k 7 14 0x495454b5355bd4745c99a2e45d5f4fcce49d234cd470aed62b489102c89524d20d2551923bfaec0c12a717339aa3a93866dae2ecd8bd2ce8e0cf331fd454857f5da2cbdae653e2e5bd5166d739f9ecaba7e28e8f1b) (br 153 (br 109 (k 3 4 0x2c49723a8928293) (k 6 15 0x58b048925c57accb7abe43a4c9a8b25e89d2a4b724caf28c9aafd82304be26abf17caf26b4f5995f4b828ece93a6ebf53e462868953e7ebb09d51d82b4a7e4b8fe16db5a751251d6b2dd768b)) (br 93 (k 7 15 0x2dabfa434d5552527ea6af6a2ad291c7491a722bd233f94528d71a7897306be2feb9b6d591e4b116ca68fea35167f4727227290a6f475069aaa9478ea4b8323a5353f46d234de8f7914759a7e0ff474492116d836f167484a35668f65) (k 5 10 0xad24690a72a1a6ebfd352513950d212928dc9c5191250d3737a694db2a5a14d669455f2f66b47))))))
(br 161
(br 146 (k 6 12 0x26abb0a59b73f24cda274bb534f6352bb4b9662fd8329081166bb5f91d57d4ba795b330b117e9a274af5994f56d8f23c56abd2e2fc48d3d830b) (br 92 (k 4 8 0x46d2151d4928e99a175510b56a8f2d57545) (k 6 15 0x1474a53342c4452d85a8ea8d240c62d97e378862996e51aec85a4e93448bb2f866acea5ca54742cf62aaa6a6a58ca51749d66ad)))
(br 164
(br 146 (k 6 11 0x24e5454d9f93591aec93a9649c774fe3691b3caf8b92c56a5d9354b5830b24e5b856d9d5753e16a694f918adafcb8d3e6a9fcccaca9a4ce2257d8315) (br 138 (k 7 15 0x2d56944491a8eb89759aa236d152a092258ab466982aee1451962668d4a096a888a92c55a334ad17c6a3355dc29054b135a0902609345f99aa59645f962225692359a4d696710b1505114492260a967d) (k 6 14 0x2e2afd555d4d418258a54ada6a8a534879aa2212b4d306368b92796c2c8da229aa4296d1c17f0b22d17a6a8a96a9733)))
(br 146
(br 92
(k 6 11 0xdb16588a4636d219aaec48d534453548577510d63d9b62346dd7d355dca45792249923519762ecaf4b966b1176358f6a5935918bf4864e8db3c6096a46c7b4dd2330576305b62bd670b)
(br 96 (br 50 (k 5 10 0x33d5f5ed11296b0a9a2c4bb9ba52968b32ee730b0a367976644712f5633519e5d8eb27) (br 74 (k 4 6 0x94a1620666bf11a4cd3585d3c77) (br 44 (k 3 4 0x26b4f10477) (br 38 (k 5 9 0x10b2343688acc8296550290afca7a9694a5b970e25be1477) (k 7 15 0x12742c486c29ab22bc89ba966b1551b484813894b4fd914d45895e489c46abf0af9c57924e8dce44b4e34b5fe5c122715fe142f4fa1b452cd62aa36715f9044764e2fc2f4cc58ce61611eaf9c66a16a9cc2d3520d3c2de7e8da4e77))))) (br 100 (k 6 9 0x4cc9728c48a669d0952892e59ac4918af2c4ad2552e2d4952c56666c2c22aba48d0214666c44b315) (br 76 (k 6 12 0x5dccccf0b35d97e6782cce2209e48165cad5a99b0b09b42d264ccde6dca4204910e2b18584112b61194409c6a323) (k 8 15 0x2d45aafcbb21c56a8c594841d5215a9945f9165187b5da544899a368cf2cc5199ad299436a2a67ad45e56ab4b22148aa2fe36513e8669952d5689712ebb4aac4568955f93e5b8b72ec9d588594840fe3b92e439b5214d976b12cd6a33c9d669c45697e5e8ad164bd4856a4a4bd07d8a9664b89a5ea422909b368a25992e1489b792b4274da5992e56ae2909c5627917e5d9469095a2c8b53289d4a8713342b471b48a451ad47958a3a81)))))
(br 92 (k 6 10 0x49c49967554d54b0b344ac2a59eca8aba9aa5a15259d5535948a346e8ebb176a5a8b33132498f65d98259c2c519764488996966b1) (k 8 15 0x115549c4549465dc4451a96912c45f99aa5964a8a9aae9419aa5a8925242d1196a8a1365997651aa454a44a2a82a8a04bd5762b612728daa2baa8219b152a50b2ec89888cd5892d1524497aaec56c39119a5da6a2a4e24494b4896242c5494144c554db0e1440b22a89222eccd58a224b5515754d516c3792961ed232cca93065212b23204b312a51aa45fb057612a66c8cb35361628d9346c3593556a972917b5a577512374716ab4c2c51e529ca5a8bccd1355)))))))
(br 108
(br 142
(br 146 (k 7 15 0x9d3345f91e5b9352056a16e9dc0822ca4993255a2e5296689d27f1b2e762a117a610811e53a6695a7119a4ea52228a264e444e99219532429723a95d4d4c91a55a13247994b92b57b510712853a8d8b594972464ea2e50a1a5293255a5eb0440a6a2e55a2e59b11) (k 4 6 0x17ab710b50d3a5eb049ea8b4d))
(br 138
(br 146 (k 6 10 0x48d5f4f57b7d5955912348899a930b589934d14b44d33af860cdd3151616534bd334ad5b9a729036a54cd2b66e48e9e42e6655d6b2de7f11) (k 8 15 0x13d285134c52926e9888db08556c2954c4bd94b040bdb0b055544e524a56132ab4a2dacb094552c9a929b6acaa0d5c9acfe62aa935504b8a8337a48b1931626b6a4cd49ba2f4151d599e9294f5374d6262c44fd479aab4539224f96256af6331b060ca51b15d94a37615e55a1b571aa83057b3751417b238dcfc2859b358c91b15aa08cd9acde92095588b150ac2a0cdd339ed3423658b349119aaea5489989311b53546c36af298a3d5553d5a09b4a8b54491b56cde7b11))
(br 102 (br 146 (k 7 11 0x6d2c29ea9a7b2865bcc4cf0ad2f6a21763da054258893b3e42324bd98cd4948ad2645e93e5f989313d8bb2b59f0b13350d1e50d0b44d339486da98b55c836cfc9acc66f1115198a664a55b9a851e3c2ee177f9b88db169bd45354667e29b354669f23) (k 7 15 0x19258937351124a4f6a326417a94cd6629fa46b7584a0a52ac84492a2e8e2d88753255b312aea3a92b1c65139a93152498cf6ca0e29494956cd6ab1b0b90be952b66212b319e8368a33148e6f11112b0aaa2c69217e2253e67c6ca183ab6a6a368bb2fd2a2cc448d93e478b294adc8d899284b147ab6622226d2248da225b91256cc67a2f4b15d49089d389214494256cd45851a649425397656d56334d)) (br 94 (br 146 (br 145 (k 5 10 0x58a96acdfc4ca1652d365b95abf33cbfa969999f6726b3f09b2fe16a8a322e5a74f) (br 133 (k 5 9 0x17659994be96e9a992ad4644fa6c9899e4d93749d66bf2d6b2a9a5d54b4866b4f) (k 6 15 0x1431029b34c5cadc32a6e8d8654786553d822693d44cb2166325b9195c8a8c6d292e55b3516e2555148531304b7262ad9ad4cb09699ad64158be228f24a55a3ea334d))) (k 7 14 0x1214c52746490a3294adc485295bd0c48632898b596289c6583352525cac2ad04fa245fa26ad989720b52c66a94a82becc4ac93560a7f379e819f3daba7ea395a5897e89cd6331b2624c66a5b8fa23c494f55a16290cd5651d6334d1135696e4a67b45)) (br 146 (k 8 15 0x8126c692c44862220459949f450898ca51b58a225666a5151b90935a49493e864cd47d4a4b34d1722c8b9888a12e66b3d26a1653516a554b59a8b24d499cc923ae926528882a7458895166652ca91491a2259050ad53d94a37350cf9a9b4ca16e889d45f9a5290b533e52a4a6449936b1478a30ea4f8db1119e36ac572ad02ea64693244dac69a4467a4d417f23648bac88f25a9232d4cb291922c66b1b23c58ae55a950a793689cd4ea21cb0ca50228d0b26d622dd924c848943291749492e499464dac49aaa258b2464a655a9d) (k 7 12 0x1552fb31524a327452d2128e62a4d342fc8d22662a4adc52d4f524951da2e5fab417f4d2b662aaa431125228cb12fe624c54952e2e88a42acd0c49d17db95b209432e5114848dc5d4f51eea29b1b9bcf42e55a51c874de362ce8713))))))
(br 102
(br 146
(br 148 (k 8 15 0x5450b44d5329b332674b04cd269f5699e46d7f3515752da560a9ab4a273d1552aac15371f4326a2b73d8d93d55e8691dfc5fa862feaeb0ddc26a9ed5e3629b693045558298d5e862dd3550d5b20cbb99dbc5fd6f2be165bd76ad89f2dcaf11e5ba2cd328cbb5694b34d0b12651a865d86d69ab4ca16b6f0863dabc569064c96e9f23d362dc9b1270b2ed7e1ecb4b067b370609775356e6e0bf9ad2cdb55e262169a95ac1534cf2e25eb269ad6e66306875f1325ba225898228d5750ca1a6b4b46ca5abea1b04b75f848d4b64b225acd4c8a475150cb756845546abd7cd6aba5ed445dadec213a5a94e5da8cad2dc990ca56ac5373f) (br 142 (k 6 10 0x33c60a46678a4b04cfb7b4eb913a53a4648d9e8f19e47e6485893a8d9e5dc6cada9a67a3653c5ea9a9eb04cf99a9361) (k 8 15 0x14f52d494fd63510bba7a7e53f169bccca88bd9ba96a4a66968a11e481b0c5435a965da368cb3c288c15d8c124cbb2e48129a2b582b19e8ad4fcb5a7eb9172bb62c93ab65dd4d4b0f6a5c4c9fc8c2a2b2d5d774fd465dc6d9e33cbd15b9fa4eafb2ea7d4c56d4b22d829f99e5ddbe673513150ee214fa1a6f7113760a2b5f33d921448717656b3e6a545314848119cb128453a6ab8b04b75e86d96e2849d468d29ab04ad1c47916e5689d2f66e33e36b1a68aca9b372ca46d37a69434c537648c1589049898258ab2a6a6fad29a67d7d330b28699aa29e85d9633148d024cd43163534784cd314f5428123cc9b0830c2d514f485aa29ea9c2b592409431518536a6a90902b109940aee6e1776529c4d543b2c2ccf27e42d232ed9f5127e67cf467ac57311)))
(br 140
(k 8 15 0x262a1c2c8b9a94c6833d13746d434c616679171633ad067b750ad85a8f2d27a28632ae6eb1d13a64a8627b4d5644ec74c9608b95b885a7b4d564c98dd5450d1b474bd60a7e36c5353fa3c6d62126c128c9b22cdb2ae9f8bd5353fa3c6d4e27446ae51b5d8c113b430c12a4a15c5319b93b4d2b4a389fabc6e161ecb923ca327aa3a7e55d1315347519771b6785bc2cb7a7e3991f4399cd416c7f4cca32b53a6253129aad10babb066e504adb08aba8eb0a92a0cdc19258c8d475185697b2336cfca3cf45fd8b5ceae55e6e51e7eb18b9d5d63accd42f58333eaeb0aa285cc63715)
(br 137
(br 138 (k 5 9 0x3047fa096f33141596c29ba37314b428469ab582162ada6856d1e372929258d478da6335) (br 103 (k 5 9 0x4a4b6358e63d9074d06728eb64d57b3dc449aa524d6a615b355368ebf8ad586ef1b) (br 88 (k 5 8 0x17250cc49aab436d6e358a4d35358d8698d68dcd55a89044a3c9f4c4719a95ac1) (br 78 (k 5 10 0x11a51a267aa48e25095b4d282214812f48d9e9339a94e4ce8e37b55694a6a3699cd652c1) (br 83 (k 6 12 0x5ba22ab8a3b0e9bcf6379f14756e361ee22116154bd1d51f351c4a934d836f0a19a72945d3559696bd9b627b57ad95726b5b36e8f8f) (br 148 (br 63 (k 3 3 0x2b4a6add11) (k 7 15 0x56d5d4b4add55652963dcd5ab0f79b13d4b5554d5838b36c1e67ab485497aa9b333dba8a6dd6ba29a9f23caa1469532852d825f95a8d96e6dd36aa16f4db28b736d6a06dcf4bfa1b046dadca6ab4a3c6e6a5365a89)) (k 4 9 0x2233d45d6551d553249bd3535)))))))
(br 158
(k 8 14 0x4845d5355965296a4254e2f430aab04ad2dd4b94a428ad5c4fd4750ededa933d393f58efa59535a9ac226b3f42d1751d7d94c449388fbeac22872745d5794d345f66ac28ca4aa2aaa8bf4450b2b6a1c5d2710ebccfd6a45d6750d4b2d95b1dd4335f3f584ada872727f67518bfa7ea716ab1454cf19e8ad86ae45e431b15594a2a9096913594a16a0d6d3f4cc2bec1624ad9ac5521ab824d7d94b042d3294552760aa33556460ac3470aa92b2921582a88ad58a6615b358aade9a4d447d1c2f49950a8223d634d29aaab049aa9abe96eac93385135cab12c19415b917be85acd57d15ab7a68bda3c5455cb59acfe361771b4a52d1179a91b45cbecb70ac10a72c4bb8da5299d34a895b46e6b3f12a549023c96a2055a28c9f1b4ad1956227c99a1c5aa671750c562337)
(br 161 (br 142 (k 0 0 0x0) (k 7 15 0x2536116f8da4e99a9690899ca51bbab0b312b74927ead8825f9294454742d1b56b0a2de52e7e15a5d5c6af2926ea7c2c9497a85a9a90d1e62a4a6735252525412ff9ba6d9485aa2a3d744a66a8da4e90d542b4bf61572b0aaaa4911486632d)) (br 164 (k 6 9 0x46d57545470cf47a374d4b44d6371526a98a4296935142a09634d26221d43118a94b99888cd55d556a337) (br 167 (k 5 9 0xb156ac24de634d14d5452d205355697216251aaf354b485c566311) (br 170 (k 7 13 0x15f5f50b5066e4a4cf0c194abf379aa3b575ac112954d4a932436a6ac19492956894932b097ec2b054125260cc4a10c1286524a49d64932ad9bd3442cbb9aa420899a97729544cf1656369a90c2e62504a6a83378aa3b1b) (br 152 (br 150 (k 3 5 0x26e9fa8f1126f4d) (k 8 15 0x2545d99f1b44464ab4939732fe22be895304b72b6524a4bb0bf5ac2c51b3e377521648557a893799e14608c956929137a6aa6a5a7eb52a2a34863635e5b4ba3255b290c1ba906cf51eae55d1b27e8dd4c56d34a0a9abb33ca0c2c4d9a156d1e23352a6a0aa2a3947ab95324eabc6c55d2a2c96a32ca69b6510b546ea55eca54c51a431b15a90d3415baf17653579ad744697a4fd37ab9352e24ce5267d1d4145cb096f3f8885ad835b67f5b4dd7559d6326a85a834b26ea099f575463715)) (k 6 14 0x46cb5252a697a8dc555d0b1a6ac222abc90ac296b4d88915a08a68a95c6c3155d4b594aba5351b11e2854140c466a5865aad11b55e6ab9))))))))))
(br 142 (k 5 9 0x2745fab4275823f81ed369d1fe5212b334985faf4ad3049aab2d32d616274bd2d59f25) (br 138 (br 140 (k 6 11 0xc12a492a056f13f27cbf5192e609a657c6c6089b286369296e46d252c935534b156a74429825095abd) (br 146 (k 6 14 0x54446d5a9693a5edc426cb7b6b4a2b4bda89a7295ac544d394a9f652b69998b4ce6e89d7ca7d644a55ad48bd5fa9f4d0ad5a8ad1dd4f6994f60c2c28cb22ccc125d2a2b56b11) (br 152 (k 5 8 0x1292d6b716a56c444a97a1a66d146859a775226af56c6c9691156a365097b39) (br 86 (br 167 (k 2 2 0x44481) (k 6 15 0x13955d1b2721421627130459286da306f34d17e58c44548db39328c14e53a171656da5ece4c116460a6b794097151d415363737)) (k 4 8 0x46a6cc12fd4f9ba542dc9b9ba9e9d))))) (k 8 14 0xa58cf27626ad226b91612744ecdc3da26b956cb409b2c65267d3467a34b914b9499e85ab48599e58cb56b3146485a525899e53d6126d1a4a4cfa68b99683da8c94b04d30a394a9c252a35991b4b92946d82b109a8f6810f72946d4659b3c5792e6096a9a8b52e9625fc2d5a2c48db046092e59a8c29e5258ad52a26aa1a165be1451d3d6126c2d4c1948c125e668591b1ec7742d9ead4ec941b685cc66a8990b15a85a67358c919254b94e88cb04b92b51b6789d15a609a72915a5993125c9d4d87f2b49b53d2ab38c12764212e91a62af305b62ccad5fc2c5ab3e4abd))))))
(br 95
(br 146
(br 137 (k 8 15 0x1566dd0cb32b457cad9dd5453e6b391435351211a9127d3924d8259a5f2927256ac420ee256a724ed4f49eaa57ef22b56a59b3c2467697860ced2fbc9665694f9cc542c4a72843e942a54c4b399856b04bd2ce5217aa6a854f4bcb34c62a28d1b67b24678c126a94a847d50d31569314cd154a4a1a62adb88b696f99cd4a75451516ec79515366b29aa92925253b04a5454cf64b346a8cd94a6a888d526250cd4c6c442e96b292535556856acccf15ac145592d9) (br 108 (k 7 14 0x955255d3246c5a158b0335246c1ada20551484c12e6aa275921134d5b5762929aac55156b54325ab15246a6a6acd0fa47a86648b160561544c956af45ea923690aa28e213a891f44eb54852e4c94083490a3e8e3912b522274c92b542102d5324852b5831d) (br 106 (k 8 15 0x4ed5957d4d475355b4c1b2a5e8aa96647a755b0ad4ed9caa966b3ab6bb9d855962499b65dd3d5b9a8895e4b0982b88e29d8eccc2cf3317b5b9d89db0493aeecaaf89f2eeb256523a696f2ed1b5e53f4cc609635b9a8cf8d6c18eb3cac8bb144cf8ea9b5109628651aee9e9c99246d2328b4f57c9c95b370ab2ce9e4fc193748d1bb6860a42392864f5b7325ec2cbeb12526e2193574cd615255153eca2c4c9306be326b22ecc9a68bc966bb3261715) (k 8 15 0x123534cf322b8c545193aa5242aa838a65215d8bb27d4a2eca5508a8a555d0e371485922ecc99a88f31d995863acd0714caa28e91d50a6a14315294b310259b3d9248ab44a94a56ac41c4a18e961285321516695b2310a56946a533d92b92424754228a2849d52c2cb310b50967150cd245465c8fa56b3d9258af44d6aaac9355d95a24652aed554c84cdbd618e8255234d5434e98e9bccca189d4de9f0b2428d902cf095a6c5592c1))))
(br 152
(br 108 (br 90 (k 0 0 0x0) (br 102 (k 5 9 0x26ac9554ad0955553d456364556e255156481a97335324954557b19) (k 6 15 0x2831944464a6a19d44d214293e64cd49ad15b133e90d35618c88b89aa14df4eec6a6c667abd11229a6fa369e8b90d4da89cd6324d421e6b194462aad))) (br 102 (k 7 15 0x5d95b4d0bba6941aea9433e9aa8b5b5514d52df45d5c52d1768d216568a514576678bb3526ab8a6667af4c92b6529766497a5861637d4f9ac548a841ca51533ec633efe2529ab049bc6cdfaa8cf339154d48aa64c8a9a4493ea5253115689aca52d25f1533d9313) (k 5 8 0xa7569266793b15aa79bf3515b418cc5459616a884aa9cc78aa5215a6fa73153f99ebd)))
(br 158
(k 7 15 0xc1545411a48116e519be8e95abd2824097b151434f976aa9a124ec1176aac869a8b95519c4f942a514aad2ec5299e69a085693e4aa92c11e4a92866a121a6a2e0aa5292ac12166a9f2ed1a09960aac8f664609bf7d2e4c78e921504a14757acd22a5e91533c609325b94d15b47a874119f2941d8c22cab60a365b9354a507552fa9494d1157d4a532454cf29d4a29622ad66c4d39)
(br 155
(br 140 (br 102 (k 6 14 0x5442948d35576b8c2c4697a4ab64bea1623c2c8fa479c69a50982b08ad27cbb3268214a5dd0693151926cd7450a82505216c8c1504a18a941286173522a5a58299a432d) (br 108 (k 6 12 0x46d4d50d13286ada16bc8c1585515c44f55cbd5069a48c5eace8ad5059b2561a6a825345d4d5413255a2e24a96264d34c0cd5415e8569f4c926dab15) (br 111 (k 5 13 0xa0a75464697a5396457ab49515a4c8a25ea84a0d9d9315) (br 96 (k 4 8 0x16d5055729a506ae9c95728dab1522ac72b533) (br 97 (k 3 4 0x1423596715) (br 99 (k 6 12 0x2cd5b15282a188117741584bf95eb13262a2ec5dd3515a88bb5fd712c2a1b2539859414552d99b545195a6aaf4b9) (k 6 15 0x294712b5465d9ad6729a9aa82a18d856d471bab966142ad2ce725bc54b697a2b49b14a59aa2c915a164b364abe2a4552d998c95897f46c4496379237670af8aa667d139534ce32546b350d76d5))))))) (k 6 9 0x13baac542b69a193552c2ad26b498a8ab4557b52cc999b342c55652d162c259ab4b9948b6966b0ab62ad50a0a24b36a97a6689ad24c9283558a8ad554a12e68ad9))
(br 140
(br 106
(br 138 (br 179 (k 5 8 0x165a4a8b3b192a2a6696d6429222b06774d276a2a5a99c2c5f67341) (k 7 15 0xbb58c1647161440ab47dad8815c551b6957d1b2f7909cd3d499da1626cb1d3e46b78a355cb0ab35b9faccab856d6c715267685a468f162dbb52cdac62aeaf9ad912cd6d6495f5853346d778b2ae182b09647116e5e8d56d102adbc94d51427d6260cd5393e8ad4b53942d1f7f0c99da728d8409829cd3d619994f4ce824ceaf13)) (br 103 (br 137 (k 4 9 0x27d6f53eab33146ad49c60ce51b) (k 8 15 0x11d1725b5515c54155eb7550b1b68e21623923b572f6b77915a2769399c3f14d762b4418e652a249951acc5ad0bb6851ace9212747aaaa313e8b116b3292b8aeeb62ed73af16b1175728cabd6d1baa83f1b47322c9d55c295124ca8d66276bb8e4bd55ef3a31614ed39a78ad4e51daba2e56d2d93af28de5c56eaab6aca554ad2f6a7aee6aa29612b6c15463b8b1b25c8a33663a28d5a2b6a39c899a7e96a8b6b0fc20c7f9da8d776727e2762d8869f4fdb22775742d6d608668fa9f2c516159abb073b4fd1b558398fa9f132a8ce51d2b5464fd395352d60daf5b5777f)) (br 133 (k 7 14 0x11746d3948d5f4cc91a674f2922c4892b539a6aca8ea5a20521aa9394ccaaa672dc18e426b6b535614e67e53e668da476d14d9da2e90a36b693b99a4629ab0cfd3b4cc99ce69e23b492c6955545dae466a0d39a193c4b56551535408ad58a42bd) (br 108 (k 7 15 0xa099b3349d2117d2b676cac8c4ed435064e27e5ea936130551506464ed4949d7f50d5190d34a0db450cb35e6c64fcb3b88815c52119b41aa8712cd925057627e5ca46b156cd45255b33499964c927e91ae45c99221a0862568b348c91ae4bd32502204ab973713895b48d352d29accd831d29a8da6a908a6aab4f5fe4745) (k 7 14 0x31d392bc4e53f5169ebf93fa189da932d2774d48c40b0a60c753524e8da476d1439ca6a8da4741adaecaaaca5e63a9aa46102b5a87551833916d255471d2b460a4652b253a2ce499b7234fcb93f89f2b4aaa7256a5a12aa38ea751253c48e9ead93b4ff1693a8c5d51d9da6a9196d506b6672b6b3ce45b541addac9aa83435d9352bcbb304a1cb56333)))))
(br 108 (k 7 15 0xaaadaa6aa2aeae240a15650c9aaab45ba8699d14609be304df50d5b3528a569712c458d352144c5d226ad9aaf4aa89f2866a4a97648c8d9b4cf648955e8b8a9271144a14d63acd28a19a5ecee36095b39025897aa0ab71b2ae7e2375b42d234fc18ead9da7e60d3d139aa6715) (br 96 (br 102 (k 6 10 0x46c474c99a88a52af2cf13a5c89acfd5f8dc2c1571daba5a10b1db0ccc8d91a6491b5bd612ae7e3266a5865a274ab5866715) (k 6 15 0xa513548eae48cc7a6a720a95953a4ab1a56ced4d5055b4e5358dc540c2d56c29ca873342c22eae9cac2cf4e98f1d)) (br 94 (k 5 11 0x9ad05212845b99e50c7485a4652aa253a9a598b3942df4e4ad139b3c6e2a67b24b1) (br 92 (k 4 7 0x4e97652c74cf1be2370b4ce6a9699ecd) (br 88 (k 3 4 0x16e5696715) (k 7 15 0x13314131d354b5be9989d18ead9c96e2769d575452b54d44d5b504b3ce5358dc5485a46ada9a5994a5d99f1d15763b32b08bb1924ca74a1a3c4ca2aab568b09571550d0b5b8b3abeadc2ccf2ae2ab5153676a4a831519e8aa17358d88ac8d214b535475becd)))))))
(br 108 (k 6 10 0x1554497216eb32535556992d51625caf4cd056936b36a8b35ed144aade9da822de66a7a6a2b65f15) (br 100 (k 6 10 0x9394b04a514b9494f9dc54cf3542cd152d8a745915236a728a8db3eaaad12d6099e5ea8a6ad84b9) (br 106 (k 7 15 0x13e48a255525455ab444888a6a5b91a38a2499568935cca42b4b94494a7f25aaa8a698259903554a8ada24b356a744cca556972b11465a99a28c44b355a19b3524c792147f49c46a44b55cb3c59847a44712c4b3b693b25b5f55e9315) (k 6 11 0x1331291fc9d29ca5456aa9510a4ca22a119e99ae49a9351173388933969554d6525052f16eb6ca5352962aad)))))))))
(br 92
(br 146
(br 137 (k 7 15 0x94a2493926cf4c494a6a88ab459e52569335515f2bc58ced2f9996912eaf4bc5e963312ce5231c971dca7252978f634d35216768312f6ed9b3da968da4c96a325eacd9ec92aa4ca2256b0460a6a9784499ac12cc449fe5216664ca4af588ab294b334ca7a92a594faa95a9c9392ce4f3554c93c444d545446bf294bd9ed50b150d319a9aa1e48953cb58897b2d6524ec7d4a4b5274889aa9da52ad336aad9) (br 102 (k 6 9 0xcf85dc58917158c8cbd13b9199ec924260976b88b1604c156aaa64cd45de86112a893b7138951508a760ac31d) (br 106 (br 144 (k 3 4 0x2a28d4b4bd) (br 109 (k 2 2 0x23c9b) (k 6 15 0x216b326c1770b33cd940ac2a89823c8c94aaa65449ca86c11764499ea8937618e86d28e476712d2f67691a6ab1))) (k 6 9 0x4d4bb26aad6355509eaf6a21c53a569231d15d4b51d5286da430b274cf5e8952c4cf56b2413d8ea3ca74dd4a4a95ac1))))
(br 152
(br 108 (k 6 11 0x13524513122a3a14a393f456c489a8a99ab5755849e95a14f2eeea20c5b9b47109b3699eb156cd632aab342b66ab5) (br 102 (k 7 15 0x15b54cc146e165d91e6782b67a64d5d4709456976855397531ca3485572aec1a790b51cdf55e6f351575ad1b9a993554b417b472b6ea4a52a5a860a234717a9da2f3d2866fa37291be97b3e6a4a5472c6cd91133e8f3db2863a43635c41e5199ab0aadae92914f35aa8cf2c65b13) (k 4 9 0x44d7914e9aa666789aa8a26bd25e67a5ab5)))
(br 158 (k 7 14 0x1891249f2b4a195a52535205826fc75132d40e4a1aaaa7075a19453760a4228628b04a18e9324d44ca3b5b23b8533e8227f3533d625e8852b4b150497cd4569355bd278d9be51e235b14144aab8528e4ca364f8c5c456146c591ad9d569be121a3c6d61aab3c2d27594827d1b3525742155c0943352889aca4cf409322aaa39d467a06822b6c2d8d47888814a51156b0626cd) (br 155 (k 7 15 0xaa8448fe6cd56525696299b54c92f44a53360b34365ab4504e96a56b04b3614c994cb415a5d9435a55353e16a3b366a2c459b643e966a1aec588c238902b0c2c23cb36c943674c12ecb3a38cd30617356a8df052686b14868e25457ac61651e66d517685b0458a42b09be60b365b19) (br 137 (br 150 (k 6 15 0x1114bc56b3cb10750814871b195548caaa892ab332ab651a654de59e58b545855a22449accb133daa3257b292f25565299b04556b62255594962554ad15b33608bca7d67232ad3246a8aa6fd559ecd) (k 8 14 0x11128c9d2b45555ad919e6ca52a28465799a8b0e3573aab3c99a4e97a6ad9166b1be8228a349d5494a5ed924ecf2c4d28d9be8dab48d9aa8cf5548dc8cd6ba292b0aba4ec549d4d9aab3c27cab679b4b10faa186f952cf56cd94ceaaaea246ca666f946a556b54568cf0b367c65aa33cad649214bec2bd2b64a4569296aa3697a266a2226fa5f4f22464e145aab5192668ba7694841b54ad9a9bf556785e59f35444aad0433e6aa0a249d0c2d05193a8a2a726b291299ad7582cd)) (br 102 (k 7 12 0x4b44cd21679b258b549aab69993ac126a322bacd55d5552dad94155c9d2ec96c2d82322d6cd67f430449bf3bad88953e6a2c65a1ada1cd52d9fa469b03ab12a1ac3550eb7528656942658e9892b4b73057546cad9916b67e60d0e6aa7) (br 106 (br 89 (k 7 15 0x25abb26a96c2cd90958e97abe8a8c748dbaada91a724e6ca19e35ccd3f48d39aa8a2aed0b33e5b670fa60a6a5e8759f91e5788e9f4bd6c84f0faa1a7d2d5da8cbe83593e67cd57a53d4396c8499a729087a5f4b74ed5b4866aa19355e836a8cd337e5ab1) (k 7 14 0x246b3a430b1b6b3a42d9242cf25ab126a2ee3a5690b364bb518bb96857c2c5eb64bb6d8ab9356dc2d47d695124ed9c893f28aa3ce5651772db392d2f4a59089aab4ad91e9fcb56227ebb48493364b11628f3bd0c5d571586aa47a86b38db3892748d356c926908a0a54a34857615b4314a9fcb5629b)) (k 5 10 0x11b6cb6c64c842b4a5b38a19bf676c856b66ea4a9b71d14629e8f6db045395a8e99e529672d))))))))
(br 106 (br 140 (br 108 (k 5 10 0x67a8a8ad1caacec2768f35135a3af458a829aab4c919317) (br 103 (br 85 (k 2 2 0x28ea9) (k 6 15 0x1679c93556aaabbcec9aaaa4e555a0d6ca7aab6f272adc5c4e4ad29676ac9398b823cee9f3349c90a72b08893d8505b370ca59cad290a4ec9a8cd331cd649eb747)) (k 6 11 0x9b66c63a3d8f2865b9464e9829f147a78c14f95e4d527332ceadaae998ad2d6ab94a5bce4b7962c99d85ae7264ac74f9a856e9e4f95f392734114f9ccec5ecd49dcde8f15))) (k 8 14 0x25293274479bed904fa5aaaccc698e246952cf25ab79bf1536513491b2a38c9366da32434a24d93891533cd91889d282cf3646ce45810c6aa274cf044aa4e24cc54a2b648a9b231b08d9324895752d1b355526224a4d94446488aaa489324d9348933255f61308549a693a5e9ab3c9da6b6f19f472c2b6c550234d3326ad90b79d956c72744da8d62ad2666791534ccf50cb74ce76324b750d33a68b1162cf1925eb666a325555844dac357949154a4d926667a2a94ab65f25)) (k 7 13 0x889a667ab42834f4c48956829d1e519bf4333e32141a786298912ad51e7abd2329a96e67856cd5296f89aadaad4f65f1513597a765ea5216fa7cd529aac9498863b3cd9568948d926d8e33d02ad11a31d5aa592892b6492b3d7a099b1d5acf26ea72c431cb156ca65a2aa9b955a6a52abab53113e94b04b70b5db55ac2a9ebccbc56863dc4bda698594c962ac9)))))
  · exact (br 146
(br 142
(br 102 (k 6 12 0x2954d48cc109dac972182ab2e559514c78c89d3fccc305235654d5867aadacaa71594c556666c22fd8ec4899dbcc78c9730b292c4a32ac93163931606c24fd4d56e8ac5) (br 162 (br 60 (k 4 8 0x27e50d2746666b795958533ada749eab6a7) (br 54 (k 4 8 0x181adab2918b999a742e56aa7296cf) (br 48 (k 4 8 0xc95d5590c52c87267892a49929d) (br 192 (k 5 15 0xc50f48d5f5321c892d4adec497731e33332b33d1a691d6cb5) (k 6 10 0x2329e99e62a74132649729d6789d9997d2045972469265199e92413f536868cccd3a5393d6289ed2d9f99))))) (k 8 15 0x16516556e86aaa9aa09339ed65a91579ea2695a4e5653d99a7f190b924f335a85053dc4b52ccab264ad6162e493ad59e266b91e497a83593244656d49d3f9994b8591957d5b2267ac14edd457aea45a7e50cafcfd27535234e8a6ccd4b16fa6b0b432b24499331858ab2e5615bd4e5c4995350b34eb613a9396eb93229fb0319091c654349d4d4ed644ea2495ab22c8f24493250e322255e6bc2c8ca16a756d820adcce3256e864ad5b93a169d09d8583a156323fa94d515ba18ab938c985ad59f5d)))
(br 107
(br 102 (k 7 15 0x2328f1cc9f982b90a1a9cb76d896459619588d29cd64c4a53fccc4c91a4acdb26d2626e43a4cc2464d65a461124ff292ca9e8af2dcb539ac2329651853d409234c5724dd3d50e530b3129888b9a5190fe99478b72548d0be3d98250a64e614a569429940969183334fc4cd1652c511e0d22c892a29cc652044c95b292e4da21ca12bc9326c8f1a9494654ab129aa2945a49495356d5165315) (br 90 (k 6 13 0x53429a56cdc8122ad5b49a4391451a5bd4c62a9e93185875589e46788162acb5914d9b94aa295a329aac915d536621a69b1ec8b36e8a5d4a9d753dacca450e7a2ce169499eb9) (k 7 15 0x10a5292a4c95a5c9ab2d1e4a6a8aa48b2648d52b6531513d52a2a62c845395e508409b48d4f6524a4db3153d44d5a14e6798a91a3d3727ab952895234a1126b36aa2ac1172428f28aa42315272358297182529aa35521588853052167a522fc5894e9b14ab78aa8c5667a89a42a2962484c162a528a8b144d5ad3)))
(br 100
(k 7 15 0x42ccf254c509498e56da431e5a49988cf528495cad46116a6a98a29cb115ecf3155a33e5b4506298693e6431968c35dd6dae84c94d295239988b678c394e668a514a2a5ab930c25ca533e8a96c4f6229449ca59989b2365345574c29d16a6a93a859e449c62d3e66a299e53e172118e6284e9aac515b0b578d531c26d5e629a69d0d34eb0e8a12a2956a3c8b553d8f2d2b66315)
(br 135
(br 149 (k 6 11 0x588b3c8e7a94ae494a325a55bacaeecd2925655f5de66c1ab615aaf336165262b4f15b5957156692abaaa9694fa0a8727) (br 89 (k 6 14 0x1193145898a6790e8aa52ad9574526c4d94552cc44e90a90898a5b0b26685a752933d6a2c4cf6aae49999ea1ab7271828a98ac3) (br 161 (k 6 15 0x872bd2d85aac73058b3556a715e2ad4e7b0ab2b38b53e6633eca4fe7a2d8f6bd860abb4f5a55933c57ab33185945ada4e8327ad315953c29dab56e8b3f9e92d276169b) (k 7 12 0x4a595a5a7f3127b5918a5b6474549cafa329989b56d8a13aaf1ecdb242ab26e165a57b5b55f292b499b0b8a855a6c97304a337c4da66c73b8af18a58aacdb31cad93185a6d074f0e6438cd4d9455c945579861bec534cb742e624b52130485ab6cd19a90a34952b69d2d6b22922ca5a33532c52b6b5c642e70a274b5acc2e9ea7))))
(br 149
(br 147 (k 7 11 0x16952519564565699b9ab5b232b4a929fe0c908ad6096a536b6304b5c1b3c3555e485754e8d5314ad608aeda479525592e4ad5a8a556cc15859b3313ac6863ac26ba68c7356ba525592e56a5694d5065a2e59b0b) (br 137 (k 6 9 0x5254d0c5a7abe53ecf330c36292d30632cf15d6a972b0d6caf96957460b3466b2b67a5a5e57d2fa4ca4ad99e4a559a6a5f3d) (k 7 15 0xa6a836127aa1ca47946462a16624b5275124ca924b55d8c88590bb0da462d251918a8ccdcc7668264cdb4912a4c558356d0b4d8c54644c93a8ca9263b354b4f246232586beb8ccd8356c9b42e9eb92528c866a42c529315a7b0c29a4eb151999b0685ab6282a1c2c5894d9b98eb0ccc5a58291ca53d26eb0d6d9a25a9ee04c127a94ad49696ad5246adb34b296267c85724cd2933c336d290b158759)))
(br 86 (br 170 (k 4 8 0x4544ccc4c11328c982a52e4c32168ad3d27) (br 198 (k 7 11 0x1294f5412e5191ad2c4d21c869336922c5725a5994b533310cd8c972454cd22b7b2d73227ab9467021b6af2c4a4b34a530d14669b699a1667967271aa2f73333c5d596321a69233569306524a4cf3057313) (br 205 (k 6 11 0x5149b538ada6745a194329eeecd0ada5345a191eb926e59b0c42d3750d9a4b982518b95acc467c9c33eca3152933eff13) (br 212 (k 5 9 0x1d459a748c932c52d35b33cb2a923353244d654bd9e58dfd0b0c32916db4b12a4a5315) (br 219 (k 5 11 0x22a94acb7f2869baf691891cf5154a4b333eff4529219b994ca525ccc48599f2712933eff13) (k 8 15 0xb4b12a4a325cd3c8aa5b312d2c4a9233d722d3432d36794d146d98a8599f272526289ecb6ca67945a7c4cb4a865acb552d5b15b3367a6794b4314a3cacc5a5898acde8a0f24aa5e6dabc8aa16cd18ac313d5968685ae69e14fb4b12a4c546096b292e4cf42e621658c932c52e4b113a6096acf4a6265950b93dfc529194a59a5757296ada4553d2d263ca4cfa28c542ccf938cd5149d1e4c133c60d3e2619a5798e5a9734f1498a9432ce5267d148a99e85cc49499f1329285c9effc5)))))) (k 6 9 0x5a51922a62a5345234b929a46cc467a17272b29887b22d9e316b62872d48616948296da96cc49d5162a83)))))))
(br 137
(br 142
(br 103 (br 140 (k 5 9 0x6aa8a2e545a79ecad9ad4762c5168e166bea7b76c5aac296ba53e5b2b) (br 98 (k 5 11 0x11b354c7274ab1ac338a7a5af66fa36730e66a93a164a7559ae7b13a2acc760a0c5a93ab3152c3) (br 84 (k 5 11 0xdf4994f4b4ac275667b0f6731431b236a312d52b0c285aa3e92a5052d528b328d6aab) (br 56 (k 3 4 0x9c933a2d0d6d) (k 6 15 0x2d46fd2c5906ae345931c7f558d6c593d5947fa595f3049d51eb657e360fe7b62d4b28b1b1c855ad4a3a748e1ed1b2724caacab43))))) (br 98 (k 6 11 0x297595c56d4c54d232be8c1275aa8dce42a57946662b2931a4b34b794b6396757e366ac84a5a722acd5a7a5e53cd5adcb499a8e4f53325f0a57d2d4ceb619391485394669b45) (br 153 (k 7 15 0x16a6694b653542b6bea7a5f3d0b3a18b335490db53d5485cacc6a94ac156e329d05fa7b1eb79be294b35fa5e4d0c7529aa22c4ab04a1d34b0d6d3a570c72ad5e53cbe6fa5e2df1950d3a612be53d6f2bcdf8c84ea8eaf4be866b06716ac1e08b5234cd2971a6b85491a3cdb5792b6bbc653a7514a55e9a4bd2e989fc549aa52850aa48d50d3a8913a274a52d57255a8aa7) (k 5 9 0x11929eafd6c57eeacaaca4a9395ad344ac835f9be5369e2aebea8731615459794553d6f4be8ea7))))
(br 106
(br 158 (br 103 (k 5 8 0x53ca096a62a327528c548a562a3257742a1139a18e262a337d) (k 6 15 0x2ae97caca5d1c94b5c28a20b2ac0ab23eacd3a274a9629622d49d4488745d4a3152928c9d52d835b15a948fe529192357d6296385)) (k 7 14 0x9495a62accb12529992951c99d6d669d1624e95aa508537ca9b6849ad55a4a5390ab56e8e408b68315243adead4eb3c24e56569ae1568ba948b956b33042b4d7af8c68bd6d8a4cd621ae931469d286a5a2456accc19484993a4aa364394a5cab459e86a7af28cce48db5c4e58a4e63293cad9f2d12b9995b4a68a29e97a8f4309da2c9d9f5d))
(br 102
(br 150 (k 5 9 0x262ad898da579b2b1460856a5660d6e7a9d2c453e566bccc56ae26b98329) (br 162 (k 6 14 0x51cd74cc2fe5aab48dab6d717fc8abb475b6524a642a0864632a7d1e6e4a6674d119a3ab69991956e7aa52caa384dd5eb7d94bf6b941569290a55797ed7282add385197ed72b56b31) (br 174 (k 4 7 0x2633d098a4e9a60ca4a694a9d14ab1) (br 178 (k 5 9 0x52d6c5d6f294cc4b99aeb195aa3933485612c656ca4f63146b2b4d716490a829952981506634d) (br 182 (k 5 12 0x6155b0e7310c594a6625299ab6a7cad7f322a7d1c94b5eea5a533908c55a7034d) (k 8 15 0x5e65237a3dabcc199da4b491b81a6b14534a5484b8cc42c7a551d33a6d256962e345e6621ae56e95310ad35ca73ded69a52ad40b1d25794667aa3a538d14750cc194da581a6e549eab6536665357116b31525215a58a2955b58e1456d31605295a58ac2894ad23cac61e55b4d5adf44ae52b7ae24c498ab72b9e8a698252a579118ab553e8e0c74a656b8d366653577304a3a82a54e897a9f47119a6cad4e17ec529daf75))))))
(br 150
(br 90 (k 6 12 0x13d0692d345072b0b2a7d948f25493d33d315cab43155b3913a2bcdf4be663152728d9e31d612e57994b245898a5399ed7) (br 82 (k 6 14 0x146cf304464c94e4da2acc74cd524e53a608909833731d1bbc99e1168db24d72b6de5149ca8b1bad8ad35c8b9e96ec5) (br 98 (k 7 15 0x136b11a6639828127aadc6cada7b3109d8ca5260932548c7264a9188a9a7ab4a9a86a5a9a5359e50d53c6953c194dbca9e9e97b6356954d4fadce499a964dcc7a78a6a971bada7b2b145b2af29986d485339b8569124dabcd32a65256d21515298d8a7a735b224cf53457de53ac91161b48933d520f6af4b9a623582d7) (k 6 12 0x1637b19f3953cb694e5895b5ca629e91949ca96783e994c74c48a4c451b3cab650d66ba62951521ec972cd3a539629e9192caa949d9e152cf4f4624f69f45))))
(br 166
(br 162 (br 78 (k 6 11 0xaca534714b392668da429396d5ce52da93345d1b48527d4b3ac909b64932ad28ea1ab29bade324ad51e5319) (k 7 15 0x1474e4d715e6f89cb243dc6569549f446cdb5498e55ab48d1be19234abcd32629c8858cad2a93e924b88c951cad94ab24a533b494749d431ccadc6c39cc53753d335481ed922cabc52aa6726d22e93a6e99a626107d234ad1d4d79494393a6e29eb7a2e66ce8c92b53949e62b52beb6a9ea1a4f21)) (br 144 (k 3 4 0x94a3452a84b5) (br 156 (k 5 15 0x3049d0ccb1ba552d95168829894aa110a4e854bfaaea7df454afa2914acaa63190faaca62b5) (k 4 5 0x6053135c51cd7bab04ad))))
(br 178 (k 6 12 0x13135c98ab7394846fa9e53efaaf96d2dab19af294f449d4f635926bccd39ad98d5f4c8992bedb53d1394ec659e4dd1915aa92d6622a6d345) (br 182 (k 6 12 0x4a59130a98ab7396049d142c0aa521169665929489e8faaf31e720e6c9195911ae3a9b53d2b4388f69ea9552909295f4a52353b45) (br 186 (br 158 (k 5 7 0x15b16aa2cc46095290a0cadce4d0a62adcac428ded7) (k 5 15 0x56ccf525a946531649ae9cdf547675212a4ad99e56efa9d)) (k 7 12 0xd69ad5aa72ce86d994c7548ea4694aad2b646b2aacae29d0dfad99e0a55668b1928aa15493a4c55b1af455a9852a6b8a373156cb8e058216b85284cf90cf4154cfc2b0298ab62633d234ad2d2c6a92b503eca6b69995ac935c4c67a2be67390853259e2d54fada768b7d)))))))))
(br 140
(br 106
(br 96 (k 6 12 0x1470eb1d4f431b3d4b5ae4f5724f63a93b3c93ca419eaccf5aea793d5b5495652d8ec2c2be5a52a4e4e4954b63ac514310ebf4acb38e82a98a54c754a9d) (br 180 (k 5 6 0x52aa4678bf628c54a64e1b6a928daf2d0f627b3abe8cf4a6db45) (k 8 15 0xd719e63d145cc7431c646869b91e136a31e5665fabe8aac863cf5414cc59936ada864392333d7f398e8518b35897eacd155593a7453d639e98e938b151c6d235293168a0f745147a2a955928b274ea146b97233c9d3163ab2aaa35cb918a58d5c67db46798a7b5068aa928e9492735d1d2e56618a85a8f775283dabc312674f162a2a9eb918b27216a398b1dad9292c50b17e9d216a3172df9f84ad062f966af2e4bf35d9f2d)))
(br 102
(br 162 (br 148 (k 5 11 0x59d7319117daf3f4c5a727e57c8d7b14791b4ebdd6c2b722bd8e61ed1b6bd0cbf) (br 153 (k 5 8 0xc8cfd3148c91aee63c74b5a9e6dab70f51c91af652916d7) (k 7 15 0x91a9ead4750f0a79731d46d379fab653c6bab33745e462c6a7dad23989375ed3156cfe18aad2469bb5c91c75273d11d9e93d56a1e9d056a2f234c67a528a56ba1eb117b2953148cbda475b5ad4f2f6a7ad6d7628a694b912b72353cab539374fd3d4c4a68ea4cc8c91a956347))) (br 142 (k 6 11 0xea98a9aad826cd75c9573f4ccc79edd44cd5636b6f4e98ea508fb7860a92a6a638d5598e182ab4ac8f31d2d4c702c5) (br 150 (k 7 12 0x98cf4b129e29f4d56cf60be7329b4f988b4a668790a9923582c5654266c56b9318790b2c54f4ce577528e29e1e315959595a950d687a56a197e6b84f5074743cbf4ace66949edd595a78b1133d2a74baa5) (k 7 15 0x9592b4c537a3b142a4dab12b2b1a630b4a40d6ab9fae6639aeb18c74de8e0b23a95a93943b1b165369058e7e55e632927eb1a630b95ae20feb4899234b13aca5af7508d98e55b06dac2c91a9c9d52b2a4c58a48d0f4ccb100b70a6d31e46c0a6646cc717d2356e62c52b6bd84dd49b1a366d31e4795c6860a669894ad72530fbacf44c61649d759493324699e15955d67b5d))))
(br 142 (br 98 (k 5 7 0x63a546f98ebf36c5497e6dcb45f98e6dce44ea7229d394b4db5598ec1) (k 8 15 0x68d565c98ec14e545159859459e8ea5faa45d545adaf63d8a3558bf9595b50d3918ea5139ba9d44397e5198f45998aea5a9ca944e54b7517e755561628aa3a38c75f45515b48f1a48d3663d14ba8c752aaac19ea746094e55448cc7a29833d14abaccc3cd1d3a8d0619694e60850d4795a4e9990b51eab5d2a4a6a8eaab6b2d0c799a7b7513d53537454ea5496851a75392a4ca2a4ea304614e54a13aa32a68a2ca651d4f22caccb2a548a3a67655565b6718e4dd152a31d391366798f459e93342db6ad)) (br 150 (k 7 13 0x262a7d9c2754628d534509d99a5285a144a6cf550cf51a94594ca429e419e85d942a9729d4a6ce950cfa78c34fcb3294cfa285c9568da9caac2ccf988b94fdaf3d09734c9d328c7428d35292ab113f3065299a1658b6c59a8653936619ae29c63982a525653abcc1c9cc33252a25653aa4af2dcdf21452b04d75f86faa44b96685588a937c85152d730db6c5) (k 7 15 0x324fa3694e328f6569a65344d235be6388795a9b49cd70da29e7ab127abea4e6194e57a546489a46c7335e9a53afd534528a6386d26252cf498975524f4c737c8d5f89ea9aa937db73929e2bc99234a50a59c8a533d92bf2568a9d18e43d6357ab2215aec1)))))
(br 152
(br 138
(br 105
(k 7 13 0x1b52d4749690eaea3a978899e962a52569b9f43ea7a969172654a8512b1f4af35d1d0a7368fe879774e31d2f4fd0f9c92f36ecaad14e6ba925c4874a6b69bad44dcd7398992b4a5188a08d7b4a1fa72e84b55aa3cdcd74aeca4a50fde8569e452962a94a56acd)
(br 133
(br 102 (k 5 8 0x4cc55ad50f2e255aa4548b3690bf408a755a36638c753ca7d1e6e992a729) (br 82 (k 5 9 0x18e9be9c63a37950c74d96651863a6ca328e0c9ba1c52e9e95a6eab236cf) (k 7 15 0x27a36abcc90479756557ab49e8af31cb1569d49499e56a14d3a9e449a42b55ec525abe85997e1dae8a72567a4f55d34ad44a98a7315e17e9babd2a2bd5a135372556a7d15e1b6af569494dd6a870bf56ede156ad316c259e3663c744b66eb0a528da8ed7)))
(br 98
(br 182 (k 6 14 0x1291ecb72b4254b14795aa917e3e93615594a2e67a7a5d27b9557a1464952972526794a8eb7c9b97ec715e6b94ac1292b497d94b7acd) (br 196 (k 4 7 0x36cb12aa64c746d5f444a722256abecf4cd) (br 217 (k 6 13 0x12d5f4a4c753d1175494594856a045d4cb3419256aa48525cb531d3627aa925cc73054a619ae156b8a2ea937aa7a64beca59b97) (br 224 (k 4 11 0x51294b1d4a6ea96e48923b3926ec919b29) (br 231 (k 6 12 0x4fd4716668e7253ef2349125499283152bc9562b53294992a70c730532aa96354a5264a542fcb136e5a5699b37052a3aa12d59b49) (k 7 15 0x12f36cb12e2a9865174b129495549bd2d65215a812d25d4cb34a9df4892e2aaac32d2aaa4c74bc8a79ccf42aaa55f4b152c64afcdb35e5a36d2d2c55a52d712fd2f36e3a54d472d45c6fe53ab7395e67a5d58d2d51d14a28aa4d6b7a5aafb2913739855a7a659b97))))))
(br 91 (k 8 14 0x28cb12ca55a52950c90e8ea9495654ad46d94e58ab44aeca3996a3f9620eb345285a4a8a92acc72955abe84d9ae64ad4a5254ab8e97928f49079144a52a56ab4dc4ab0ad5156a52efb2966e246693630ca5336565f96615aa3b352d9b8db4ad1b6becc5a8a3a0cbf1336da36d743d2b6684cb34b8956b58ea5a2c4931029598e55d95391363f92655ad55ba5146589652ac3eca52a065324ea49abcb131d5a5a4b4d24beca59b6d) (br 63 (k 5 10 0x11d08751b344798ead18e3c95e4f46d135523a8fa152a54295a0ba2894ba71cc96d959b6d) (k 7 15 0xb89563ac745a91b31e3a9ba942e94a2ae87b04ea58b349b8ea9499e33d1e63ab45688f0c333cca4798ead1f4b154854ab50a152730a93a8ad28983a75959a33457969324ea35d9e4e562a91694b5528952db46395e14f1d1352d1946d548ea428fa56858a9ea92659a5523a4acd7474c323cc75688f35cbf66858aa4af37cc10679948f5498ead05d1d4b154b36da63))))))
(br 142
(br 98 (k 6 9 0x2a46493f1569536d5260cb45aa362a58f392fa1332d54b12bc8a9ac95b46e9225abe96ae4aa5895e702cd) (br 103 (k 5 7 0x14ac112d52aa5392b629eea5691b31e163f8d2d748dab7392ce5fcb686b5) (br 133 (br 102 (k 5 9 0x5294e4a94b2a56aab46c9597ec70a7b92bc9d6ea0f6569d56ab2a5ab9) (br 86 (k 4 7 0x32430cb4a93053952d3d) (k 7 15 0x6123664a5aa90eab2b040c6559273d11a499392c67946d1e6f9d44e67a3ab04c4992aca728904943d1255cb5720df2bc8f554c13aa5ab935c59d553ac6cc9538c746c0a4a7328faaad7692b5087534ab6656a2d6ba95))) (k 6 12 0x584594b966846d538934d795b6ea14334d728dad4a59ccf416b7505caa4ab31eeac0b34be98f39c489fad483346add9585a1adb33))))
(br 102
(br 162
(k 7 12 0x2e4ab2654d0856ba1ea38a92e5495d4a1cff1b3308d1d4439bf892aca528669a654f3d069adb5b5394724dae35d33a197f2916f4995630cab2894a56ca94c875297121cc8f2ac6d6ca99ab699b486fccd5ba4856d49b1ec46b97e8796d4d4cc5fb7e52c514e9b8db46dae29b474f4c52b66ba87293686bc8ca1d3cb51a8835254ab1)
(br 150 (k 7 14 0x35c936d5a185934ac89b9aedac2da126a8e7f15924eca391595e5a1859844acad35ca1ab66bc3d4785cf44c885ba92a2b56a2654aa712a3e95b53c63a0d3308363caca3ab70f35c528f4ad4cb145a94ab1) (br 174 (k 5 10 0x5947379565494a43a85c51b295e54fba894a86752e56a2d57921669ca541b294b3d) (br 180 (k 0 0 0x0) (br 192 (br 98 (k 3 7 0x3296ae4aa56562579) (br 158 (k 6 15 0x6b95a6f946b9858b953962b511a35d475f6eb890b153cb53ade49921ebe9412d6f36509953a54a5) (k 4 9 0x282be96b0b34d53a96e579))) (br 178 (k 5 10 0x54994b55045926449f52a0dd44af4b295e43135753652bca833d) (k 7 15 0x75d294aa6ad485a665e4a92e4b59ee1434a5aaa69a4694d2a532c51a59e9596d54962df4506ae0c594ae269cacbfa5a8e52f7aad875234d342c6baa435e1f891e579126b95a90b3169e51d3d4cca3c2cacf049ea165ab4c4dd4f6bac695a8327a6dd45e4a9665291523cb7aa0d36eb6d)))))))
(br 98 (br 158 (k 7 12 0x2a437cbf54a8494ab755264548a9b6ab6538d355ca768d5baace48d1129c93231c5390f4a97e6de64ad4e5532d2aa29542968fa4695346d296bb045f80f7294d9d44b4acadad8c1565392a45f6b8949d4ac95296b5c8d2b454d4543e721765256abd4e25254c3c94ab254b5d2ab5) (k 7 15 0x37caf6651b50cd32ca9c8b1549392ea12962a936db4ad2344695ab52da538a945c29d99549829922f5921f8352c4296ac94a8aca73172ac4b95a6f98e99588538fea2a66a92bcc72346bb04b55f8a942cb5132d730db72d272324513e95a468d4962a94e4da308ad4e5275a856aa4c72bc54ab29c9b4c112aac97e6dc9cd30a92b52b5a98e99c2c5495a649b6a5d0e5b4d)) (br 82 (k 5 8 0x10b29ccf2c569184c12b68d9626b89ca9e1e42d92b5) (k 7 15 0x21669ae41595ca8ea72f24499eb7d6e165ba4ea1c3ca19a62de1645d6267b5ca19a693a1667b24a5855aab3916b799e821c992aece9ea97435b666064d95551c97926b1b6714edb52c4393254923878ab9fa8f3d1861610f2ad72a5d0d27678853334525562ad))))))
(br 149
(br 138
(br 142 (br 100 (k 4 7 0x6f96e56b1ca6a96a497e97c6c484bfa4a5ad5) (k 8 15 0x25b6114d4b59a4e8cddaab617b96a66abd3469cfd4f3cde5a91579e84398479a68d542e7e892c2aa899a9e97a8f614f73228e5ad855590aa4a3aae2b4b0b02b5645a55f67ab296dae8cf5dd2f57c8dafb3f15347aa834ebab2cfcb0d56f38905bd7d9755d36a79a761dbb2dd3f55e960cfa5d7d472c757b09571426096e6293a249532118a5bd2c90afdaa19acfac258cc5a5d7d478d8484b7afd752309333ebeb2aef4b51c60a37576394b486ab49)) (br 107 (br 167 (k 4 8 0xcd2d422caaa38a96195b372929ca04b3a42d5) (br 187 (k 6 9 0x5245f96d4a96a51d9a28ecd2c55b2918f2fc99b133f5b93f2ff26d3cdc5897e90b5458a7e6799b1b) (br 192 (k 4 7 0xad25497304b5236cd2d2ccaf361) (k 7 15 0x13f4dc9b8a994a364f4872c55a1533d2c4bf6a88daa52e254ad0b32de7a5fb551b609a76d0bcb1f37b6afa408afb1e87db6528db34b68c7db5a39ba36a52ae67a8e87a7fa927e9bb5246c7b2b45797ed525c49986c134eda09330e66d1cdd1b5289b5f4814a51b66e7c4e6526aa3657e6e4f4b12fc54b149e962ad236a525cd326e40afa94a36cdb6e545e5899ea661aab0d7c94c3e9257cafd8e6e6267f8b)))) (br 102 (k 8 15 0x32f4b57d5b5952d2c33f27ebdaaeafd345854bbc8b554cf49ba1e9f8dfa4d1b60ebf491675a479a6879bc8b9aaeadcdcbda46c8acf4794a5a34f799e8c51ac4d9523190ea126f691e4c6de6936d2be91a5ebd949dfb56c194bcb9975393d8594d5e4a6a5b694a4b08a530542584b13cad349b6e2c46d6e61949538bda674d2d34b2d34915f47b6ddcb6947b4e04e08a4e75675e6da156be29aa9485795a4b4a7e5ad258a5849d486174f) (k 7 14 0x29c5f2cc97a7e878a5598ad53aa497a7e87b4cc116d1f469294ad5487d295372ad8a24c8924287db42436d4e92a4bd5a5b4d22b4fa1f54d4b54a555494872ea91394856115b492a9374487b5ad2f37a7ec50b543d622d57e3564256c2d5f4f))))
(br 142
(br 98 (k 7 11 0x1555b4af99e4c8892cccf4785ad34cf3055613749254832bd8e296afd1e36554c96ac8460a46ada42bc86354b60c6cc75f6926055bb0b34908c12d6b234b324c8bf3559246cb0aaa95216a3c855248d793059b2d) (br 103 (k 6 10 0xfe2cd8e9d085b1d3a6a9e485b7c638af294b96a9bf21116599433888b2ae1624c8b2ae4eb51aa56e4e354b92acc785b0427ab5ba8b52946b966d5908d5266b2a8f6d5565aa9) (br 133 (k 7 15 0x18e649729d24644a9aa94b45d4a4d752d6aacac1152356423556560a548d1365b4955258e4b572112872adaaa52b64a97217263a1c63d7c6353496246bba9b21664c1635812935d3a8b96b992b51829eab462ca5305564f5795c82f97f4d48cb963ac2cd) (br 153 (br 83 (k 3 4 0x50cb716eab28761) (br 68 (k 3 4 0x5ae2c5ad8460abad5) (br 63 (k 3 4 0x2db4d56d3f) (k 6 15 0xadad4a535431d4aba8c74a96a6a95b2fcb3b0af29d2b6a6a7f3d15a274c7529aa4d161a6ab610e7e570f23495264984b68b5356862e499939ac6653a585724caf275)))) (k 6 9 0x322535435ac6ca1aeab6d844e96a29c2a4892653ac1ba852b4d4331aba8c752a759a534b3c8e433d)))))
(br 106 (k 7 12 0xab6299f2d12d85a8eae9215657942e6694962b912a5fa42c1955ad921a39622fcb14858a99c9c8597e4aa4224c9b22d7121c67a5c49ae243966c12d65a42c859125896b2daeb5c4a6b64fe929b972272a926687966c148eda0cf2c5733f2665aaaa2d49fccd0f6bd6eb33d) (br 158 (br 172 (k 6 10 0x56c556bf3f236d708dcfd5b48db55288d294539632353491e956a294c156ecacd2669684ce6f3927e91cb5ae4fca50735967ec11a55f57bc696b4d48d9ac5) (k 7 15 0x61d8c90a5a27290a5b6d2da5aa4395295816bb1429699dd565a694a91929ad96525ac685f5acfca52cb5b48c6195a8dd36c65d56548ca521eabcff662fa96b14b529a52a7e60dd5b5cf96d52459d4957ec74d2f2a510f4dcdf4bec6a5aba96c8cd2abe85a86aea5b3fca8b3adb4d29aa52c6b3ad69ba5f2314962a5abacff1648d4d3056d27e60ae4a6de702cd)) (br 170 (k 5 9 0xb098eb6a6ec514b4dd8a5cd6cb0c2c629278dd1cad) (k 8 15 0x4cecaa3d3d631a6b152c4b56d576162f76957652292bcad333322b6af2b4c2c36ac4b6ca4b4a9a91893274a72146560a8e58cb6ca216a3cfcc1129274a74a8ea1d47b2d2ccca494b06da16275256934dba90b14d50616a3962c72b290a8216559b28a9b6a933746d4acd08f1d4ad949235894e31cab2b59d85893ac66695a649af0b0d7a3956b111b2ce4e6bb3c57d595c99a6bccc669af9d286334af35cb71af4399d865ab52524694742c99ac729b4ae246e425a702274c74848dd1c4696b654a55ba48c74a4b4929baa84655f4b5bc85a963b490b4cd2158d69c6853c09eec219a61a4eab24e66b1c53d2733559b2939d28a3d7cab5c6da35d273376b37177a6a965b68f1b18ec5a379d0bce952326d5ba793746dae5354f4dd439395b5a52366d865ac5))))))
(br 138
(br 167
(k 5 6 0x266af91757d8b5b15728d363ddec16a8f55e670b)
(br 162 (k 7 13 0x1d53d1f48db3447ab4a6afa51d33b6abf690ea5897db4f24585474cedabdea4be86d0eacd0ea6aab553891168d94636d5e485a7391952fe479471716dc194f234d8f69996d3155f6daf62f78329e374911b56a9ac9) (br 177 (k 6 15 0x2be9fadc6755c312b694e9ba495f2de824f6aaabe2ca3eac7b0cd5f71255edaafb6cb7aae9fd6cc4971b7aff1b14736ebf7b) (br 192 (k 5 9 0x51d5527ea3cb5ad5f4ccad2d4af2b0d345f95551d4d578f2699836d0f2ccb12cd) (br 197 (k 6 14 0xafadf4d29b3f614c6a16d6a9b4956c534add488152d5466d7fa6ae294a42b294d5c5915f67aaf8b8d352959569ada5a6c5694857b1a717aa91b4a56557eaf6d) (br 202 (k 6 12 0xbcd353f51d8529a90d84bdd245c65a669676255f5e67ab095b949392e7692debfdee9a46d695ed5fa4a423057557eaf6d) (br 182 (br 153 (k 3 6 0x15729aa4aaedb5ed0b) (k 6 15 0x2d2baabd7f29b6f4855f4b446d2366d75a6af6b7acaaa94dad9214b6be57eaf7925290ae691efc36c7b56d7bba8c58da5a28d2157949669a717)) (k 5 9 0x14d0bf85af63577a7d16246e9a1951b96a945058546d52c4941b4a525ee92cd))))))))
(k 8 15 0x155471a65289b34d130b27e52ac485a7ea7a9c53a668590b6d962ad1170b54ceb2b6c8ca59c8a7ce581608aab04b529f239093f1ecc12d4d3968c134ca92d4ac8a5589b65fcb69a4fc57c8ca522d211ec9ea7264952b5162d3a2b144fe36998bad8d5b5b65258cbf53d3f4ce464a5174fd27302ad51c2db599ea8e2fe164fd631ba682bec6a7c8ca7b064242d3327f3d4a4349524c91a52b144a68e932c65a1522475b5bd475a4a7d8532a4b1424e466254f57e7f3d1239ea8e52ac533a2b348595728cb5252c19ea421829faf2b099451966579836d126629ee5a24659ac454b168ad5)))))))
  · exact (br 137
(br 98
(br 96 (k 7 11 0x494df45ca792d6f94b4b64aaba2f5b2da52d4f9a9198e892d2d192b22a63a9a9c14d4a9b6a4b4f96ccc92a5b2929e2eb5725b2122ec7d089098f556444291b7dc288cccd2d45d3953d57adcf42bd56a794b4766747) (br 144 (k 5 8 0x1528e93ab34f49ee142ad4b6925a5f8a99e93acf) (br 150 (k 6 12 0x16252b7c294852b4da58902af14ac7274295174a4cf5798e9106d24ab357922b92b65299e5988d914294656245cdf15a9cd3f2253eaa2528ba9f5b9e8cf4f51b4a9b6a9) (k 7 15 0x2cc8bb4d7733c8931c565395291267a442bcb729539ad99e59a742867a2766a4663a07b579366d9ae69d6c4095ab31be99b3e8a28b3337c2b49ba2a7b17c6aa4678ad1b5524494533d3abb88e933a395aa959e04579be56d3a33d77295425c84ed146791252966c2cf5537516219f45489331be232af99c7499ab55369))))
(br 78 (k 7 15 0x4b4b507daaa5a4aa4a8c841a864fa3a64c9440c6666c12c419ab74d48d4643e99b5b60cf49ea9416c3fc6d4646cb1399061827d4cd2545d56cf1394b6329284a56b5b12594a8f770d3574facf508b533d1228ea1232951622c5295b9f582282999174754acc2ac912c59e1f49b2c4892a566ad) (br 103 (br 95 (k 5 9 0xfe51966a122451a44b1156ad89598e6a8ca4ec124e3f94639966b5) (br 107 (k 5 9 0x93a8cb320c93aceaf87f49eb6a39eca39ac5295a5495e59cad1b) (br 86 (k 5 11 0x2d4931069112b41abc0ea36902b54951e5295ed32a421c5b54962b3) (br 80 (k 5 7 0x12b16a2d46754a4c319522d4df47b4c254faab2729088eb4d275a952b3) (k 6 15 0xa30b5a3902a90af3053e4290e4492247962528af07f49d3eb529447aa526464a95988f2443dabda62cc2559a4895e9c86d1dd827d23a23cea4f8411f52b1948913ca948ad556b9))))) (br 88 (k 6 11 0xbf2b4b91214b5a65198e34d0a54acc34cc751ca9599b42bd0ec191633445a1e7aa393d8ba94208d23e8495b649a7ca32cc8ca3695abdae24a8c9f52d15b5ba6a8ccf57ec1) (k 8 15 0x2242aa4e54b042a5662f8da2e4f6464aea33254b58275044a32a4b04c95f95a2f21c89ac15c98c4958252966568c12cd72ab09291eb937c37d7289ad8b55f8aa9335264b5d33434d35aeb3a26b5d9292566ae45cada8ccb4574939aa5a92b5d822247d0fd2d155a5a5e99a5a9aa72a2d7454ab5672915aa29ae1835d11257566b92973351653471715f9666b95f55eb62e492a2e6f9aec118356d82bf28e3075745d47adace522246b8b910ed72a85aae49514aba2fcd746652c12970b3d17224ab9152d74494a7f)))))
(br 107
(br 140
(k 8 15 0x2c46296251a1422eb93150abb135495625ccb41636d9a98d5464a4d51a087655263accccf2b25f9b70b51cc58e891a7e816b58531abad24ba99e4dd3fafa528bcd67a26e8b973351665ac110eb899e2d73d21cdb28d164f51d02322d766ddb46d9166527ab2a6b5725a58a6b2b1459b986661b71d51c2ed8291cf49e946a4b3cb1a093d19f6d195418baa4918a53052323691cf547588c12c47b48d17948c1296161467b2a52b42d1b09f509528b6786d294cf0fac112646ae576cd)
(br 146
(br 96 (br 158 (k 4 5 0x23ab9525290953156359) (br 95 (br 88 (k 3 4 0x1225292a7d) (k 5 15 0x6dd7d7142c8749a528a8a52e57667d74c507d5c99255172629ac31495a48f25ca6a81)) (k 7 14 0x1b48d0dba1a4e91a7e50f52770a198a59ac8a15648d3c935a48bb42ccf21675315720eb0b2c51564d3c15e4b93e63499213a849b355994a2a22d9e6292d5052921d6225497484b71413ea5ab15d9212c5672b))) (br 93 (k 6 11 0x2c45a8c5489a44fd514896b490cd566d2d2aaa5a9632912d24c971f56225c949625197e915692a790d258ab22c85197e43a44953ca04a88a32359a9086794e5a25ca32956ab9) (br 90 (k 5 9 0x91204a11b690922409425cc2c5654294972cf06d25d3f4da5ab1) (k 7 15 0x484948922c4f265428d5b4514624db593151726d0db484a3294a11262a968c93c90236a2c5f89b58a4233d46910af64966628a35ca5c21d269e856a4495948a58590242c52946935084a64643a4d720b23264240a921c4ad1690e8ba531522ea509b36c933cb222b6d26d5885c9429328c5092a52a2d9ecd))))
(br 158 (k 8 14 0x91d6457ec699a7ea3d2499951b593fb1d6c9f85ba6b5d4ccfa585355aae4524b95a8a10a959d6e6657d47a0c74050d7d8237d76ae87a821355857db596ea1d7c679662d7598aab76719eafd5e676d0b1afa6aa295f626b255c608f659a2b2156d3f4b45ac8e9e2af5f5955348c47946abd3c91a5b4527e96a47599991b484b356ca8a6723152c0b1315a08bb28cb512dc6b3e4e6f699db45498a5d8b35c8b358d162f37) (br 161 (k 6 10 0x42c66ac2b6ccd513145c98b2d0c54a642acd5466cd45e5768596256c90d45458b8b6cb55799a8337) (br 164 (k 7 13 0x11722cc52d50b18345e4659a7f331674fd5146d632f74f568a32ecba983335e54fb69634fd1b544a92f68da859b1529e46e2ea0cd4545298ba83551122be16a898a54466a4c752c45f9628913366962ad162b5b162a4e515266a096acd2739119eb8a53759a95d2a45fa42b5506ab2b) (br 155 (br 98 (k 5 7 0x58a42af25a8bb041b717968c245aa453d6196a8b33) (k 7 15 0x162cd23445eda2c4b0b24b5164b692628d7685aa68a2f715a09332a317506722d65245cb54a66a153336c5a3654b553d9196894a83152d5392dac8cb6f2ad22e4cd172d68a4fc58c5cb596ae4a88adb6cbf56a8e45e52498a153e1755)) (k 6 12 0x15d47454922b3962ad1425f2242fcb156db49a96256a54509411f5294aa435509aa569e242c156ca92ee66c51215499a39a6a4d5763047924521334fa2ed6ab9)))))))
(br 98 (br 149 (k 6 10 0x29e40abe5a954d43265a26aa8b052d3257f1d25ab90af294b99695ab11498a9824e8c1464c996a422b29e9632d635215c959182b14864e15410291a8a17a563464a763b25) (br 155 (k 5 11 0x14b4528a46545acc944b552caa9e99ab2228fa4b521242acb064ab91594864a99a5327) (br 158 (k 6 10 0x69966528af548fb4528b250dfa2a4a9b151295824ccdf26cdb54a4b1d04f9b6df54a5a2cd43608c1514fa8ba4ab9) (br 161 (k 6 11 0x172ac9b7331f51728a143454ea5a90982ac864cbd5936d219392d484c6a5ac15c84e99255d442e52264d163b25) (br 146 (k 7 15 0x48ca51429d4b521454c15fabcb304aa4521204a12c55e9b17157d64216c14857e4853627567271229092d485362ec93a5ec148566b9097a45360ea67a44c95f9664d4a895b9fa6a99ab2c087244a32bf2cd831d) (k 5 12 0x1175ca4f2d1f4af27448ecf1d1728ea6c5793656ac431cdf4db6c4d86093d5ebf)))))) (br 89 (k 7 15 0x46abd1d4e90aa11366fac44748d4395ec123a938cfac8a92ee8a2ed465891d9a8a92b2c19e896ac48d0b1a29833d8b93da084a946acc753545c5da2f3d228c6a6ac1514459289cb3c42ac5be1624991285112498ea94b04fab9) (k 8 14 0x5dcf52d2752313a54569aaa7296c9c8599e48ccf4e8a11027d19e7329485976af608c14e50b545931d11b5291d29646408f22956267d142152d60895d9d4323d1b4a88d992c13e8d21f4f23894513655a171d27c9acad1b50b3433cbb2c59a1629f99e6d246cd304859b635a6e42cdb5f858abccd1ae565dccca619ab113da1aaabb33e2e2564d97e4e5123fc2c66ac447656cf6f93d594bb91d4a66ac12728508f2fd0b45252928b1cd4859e8ea58b34fab919a5da465299e9ca5a3c90244962246cd2a4969526699f17504336669c91436858d9c5899f4323d9b250a323d23669f572ad)))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, false), (112, true), (107, false), (104, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, false), (112, false), (132, true), (104, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, false), (112, false), (132, true), (104, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, false), (112, false), (132, false), (108, false), (136, true), (104, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, false), (112, false), (132, false), (108, false), (136, true), (104, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2.main
