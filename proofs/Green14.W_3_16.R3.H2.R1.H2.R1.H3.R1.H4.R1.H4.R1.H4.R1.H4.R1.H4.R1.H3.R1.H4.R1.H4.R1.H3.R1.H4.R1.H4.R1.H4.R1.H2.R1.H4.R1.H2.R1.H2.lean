import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2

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
    ClosedState 116 238 (0x300080004000000000000000000000000, 0x5c769201000000000000000000000000) ∧
    ClosedState 116 238 (0x300080400040000000000000000000000, 0x5c76920d000000000000000000000000) ∧
    ClosedState 116 238 (0x300080400200000000000000000000000, 0x5c76920d040000000000000000000000) ∧
    ClosedState 116 238 (0x300080400000040000000000000000000, 0x5c76920d240000000000000000000000) ∧
    ClosedState 116 238 (0x300084000000000000000000000000000, 0x5c769605000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 84
(br 131
(br 142 (br 92 (k 4 9 0x3f9ec8f6da9c515b690c5cc32d4d7) (br 148 (k 5 7 0x1b66899f450ab67cb46793f5156a33d876928a3264277) (br 78 (k 5 8 0xabd452d26a95c8434d143c82ee26424a85d25492611dc96a8b11) (k 7 15 0x36cb493550edb210b7a2c9367b824662224c9b27cb33b8b5b0f612d6d212fb7a2c9b2cf4e347325a5111cd6f26cb333c93c59575a4b5bea3c5ed2d3f8cf2da68dbc679a25dd864233cc3b496aab2e23bad28885d2aca5d091e409132fc8bb3c42a22db34849a64a54444ca226de6488c65a345)))) (br 110 (k 7 13 0x4b53525aa517a4094a9108f5897a27592af13754e9a16aab2753733c5ad4e6a64c4c1dc792fc6122cdb24d1e398c92653a4d6a6d708b2ac931c499a684cd34d22eafa2f299a2f4d52902266395c438ac458974b99a41a91335d3f544ba294e2b0a066b45) (br 138 (k 7 13 0x3ecd49944461a2657d3455ac32d222ad2f44c51345d7a5156d245130c2a9a94bda688ba94bd9a8c388b6c488188d2654b45fa431952852d352d588c32be22d10999da26226a54c66e294c3a9b242f52db08c94e9112c4812768ad7) (br 162 (k 7 12 0x1194449aa2294db424516b1aa21ed5f4d1325a8991ed86a7cb45fab455d6d24490a3296a969a0e5710ad3a9a4b19a92f4e53f4d4a6cc4619731917261cb6222e44c8f6c31865cc5e52db12122e9996b29b693b2eca7d5c8c8fab49429122290a52b4db69a194910d452db65a2653ad72ee18636daf4d655715f532264ad3a8af35c758884c926c31164291eaf35d624b458c655529aaae557d5c54ad1) (k 8 15 0x27689ce4a7b5ac6a63210d74ed445c54748d7a2759214b4f36cb92fca8aea9cc4d3135e2233c6da973b3169bc4c4eb5e6a266d72bcb92c6b0b0cafc4e532d161c8afa3256a22c5d27479294c92d642274b94a5511b70f29ea8c8494c4c4a5625fc465b6d226578c6a2caf14a9d4c6429f96a1dd11a889bcd4b0c44488c32d6da68a672996d5436ccf899296189d4a5ae988d74c6a22ad299c8af35c899ae9d1ae5793b6127695a26989b65eaac89a7698cdc4ce2630d13b1ca65b4d)))))
(br 136
(br 109
(k 7 14 0x13731262a89b4974fc26cc34b84bb5e7e9194f2fc9b98cb425b314d850cc52d48986ad27425d3f48d3196afa4ed5429cf6b992e25dae51586919635d485ad664cb6634d0c335e9a4b8d725cad9f8459ecad4fe63351373ecbf6187d4b5af1527e514c7a69151767b24cc325d4db88953a9571d)
(br 88 (k 6 12 0x619ae52cb515174648534d28a5ac344f9f48989b2aede4fb128f06d4355e3e8cf488fb33dae850b325e5a2e92da694528b2d86a2a99) (br 95 (br 86 (k 3 5 0x61966c927ccf) (br 71 (k 4 8 0x204b323a6ba26318e6cf2aca5) (k 7 15 0x33cab45c244832065a8e87a4e8751dc8322c9d4c8fc44c9da69458e89d5461b570818eada4e89d86cbc8e87a12253cb4a2df54d45463a1a40c75325311d459363f90222c81b693a869748e93a2626190226cb45d29a31c349d25e2ea5a4aa631d45532671923a8914c9028a9665588b2ad9e85))) (br 74 (k 7 15 0x3391657d15151561d4a5324f61ecce2951e28aa535d131aec34c532264c94d50b2d0c32bd3f8c867abd13132c335d3196864a5a95dd54b5466a5162b4d1ae578cf2954d1d742349a24198e29499479152847b2ed565cc7496942294c31c52d09ba2b4699648995ac342525d9ed929d) (br 165 (k 5 9 0x14acf344c72e4568cfa792d4cd29475a25d6562ccc733cd12e8cf31c8eb444b13) (br 137 (k 7 15 0x535552d44ed44c6d147d8a733cf645957ad145a6aaa4e95365c53d3cd129eafab72b968c931cd73461b750d145ccf29cb35acf6458cf2cca57d8d155e445a4a1325455461a3e95a4e9294c494a6345a694f276aa2748b35e6a267458e974175952961a3e945568a5b689496999a6e98d169aaa97353d2b4666a325552d5694c63a25) (k 4 8 0x61caca73ecb314a22a991ed86c931cd1)))))))
(br 86
(br 95 (k 5 9 0x22a91a2ca72cc45b6ccf17a618b367a4422c9d64a72af) (br 109 (k 6 11 0x12f50ca68812668a1f66a8ac4c45d37310c74d9a453936ad89b31d6b30f57898d27d8fb4b6871d0972ed7a329262527dcb5154c91540a4419d3644d4f4dcbe7d83d8be1bcbd4ec3) (k 7 15 0x434d966c92ecc733c4349d6499e5ea6ac318e0a73ed16af25c2bcca15e87cbd3a4084325e869b2cd926784590224657cbcfb4eb24cf619e422c8324c3da6c9727c3ee5ea721a3d902b315f6b07b4d8ce4b93e4bd0f29d87571f64d9262050d59d0d9243447a1a57acc21f292055e2ea4ca6a5ec36784cacd8f13)))
(br 151 (br 66 (k 5 7 0x2ad351bc8111667af4b117655a2644d27475362fcb136d2299) (br 61 (k 6 10 0x275510ab8ea9a694d494a0422d565798e6da9467af46498e67855a6ca530d2a176a5244661ba9b30cf233e2630d133edb699) (br 56 (k 6 12 0x256689f4af1566da56a5244958c72ed57177831771518e1ba432b2f54a584d14acfa2745aa430d4b4bd36d862fc8b3ecbb0fb96a2a94b6d2299) (br 51 (k 7 13 0x1566792645d3c898c7a7c5c639b733312d105f10d2fc74959b67318f4f1024bced4a93865455572fd2b8991d53d131926ddcc551666dd1cbca9f314d91529e196567da26cf1164d9767db247db6d8619f132fcb11ba7db6d2299) (k 8 15 0x9497a58d8444d2b9aa533906f0ca34b453345d4a9488b4ed6229ccf5ed342472d3749694b0db293a43490d1430aa667c4c529b73b1516ecc69a44d274c50d33cdd5e8a528a89a4e53662c0a6c96b0298b0c7d6493f5350d4c65231d513449d176558c74d99e529867919e20cbb1fc251654a61afc6e90d528fa61a55138ea64475352bd0226cab5e8911a29b2bd62554c916a64c343d27e91a2b2d12396a2a7d24ebd1311f48696a4e10e26dd25a898cf5f92b1d275324927634536458c71cc8b29db62564d9776307a5e9bb514fc7d97653cfb6dcb45999e639625f9766d87c185533ed360ca9b938db24e265287320586791b667a2d325311722cb534536474fa0f458994dd5289d5c864d349d0aa4eb1aa296b1d2f46e549a2b1abaa72bec3464b745e97629513485894753164c55325d))))) (k 7 14 0x1b72d45cdd5550d14a36d866b8d7478f64ec96cc496b5d131c95331c90c3537516ae42c6e8e6baac74528b7d31cd2b22be9bb0d298db5d8c335d376553b91d342954b1e4b144e5a31e9a276dd1632ed578c963d29bb4da2d9448889a4e916065a5368b29)))))
(br 99
(br 86
(k 8 15 0x36cbf2c6ee23adb166bf2f8db2fcb1b192f2fc96ac68a11edb3ecbf11d6d97ebba7a44a79565f962bac9c4cc2f4797e244991a43b29e8bb6c5bbed062d84ba44d6244975989d2149726557132d29c8d53c91d97aea2e92d4548ba4b1d3edb64c48ec54b325e2612f1393a6c348e25884092e5892d5350d4cce4f22a8c21b6bb1273b8d6b31ed225d52d25aa8a62a2ce4994662aa51664d88326e5e079b58668318c9b8997eaf)
(br 91
(br 137 (k 6 9 0x20c97294b31665a8beab21e4b94a59d6c23c5f27d3205f2f17caf688974556a9b07f4cad64be66db13e57966fb) (br 109 (k 4 6 0x12326e4d9f6a54745ce6e22a994953731) (br 88 (k 5 8 0x4549708f43d2f958a51be16b3096ae4e149caf95a0cfb) (k 8 15 0x5ecb551184e1274b54544f8fb23c47acc478de4fcac662bd6f1369d2d515dd85aa8b370f25a93b27cfd6457d0f598951ed434795f43e562e4af7d93c4a61aa6a3291857a6c8f2ccfb4ae0c5a89d454b54a9745fd1eb78476ee5f23d8baf86f1b8e6254ab3ed5e384a52e4bb6726a948992f569295235c8a55a49aacd23938478de4f95f2b26cfb14a59d0e3a26c8795e5aa672b4de63211365d89b584b31772b92899b58af22b1d49da24dc8f5aa672f))))
(br 106
(br 138 (k 7 11 0x294e14742ce5e5893954d572722acbe26565355263b87227990998ea3270d442665e589494e52f4d6277507b2ce663ea4a2448128420b8450ac672166921ad395255910468c4cb1349331f4d149632af) (br 144 (k 7 13 0x14d174dd1ba19e288be6b147959ed4b2ac9ba7abc4d97e26caf59a6e28f0d49657271a245c7d344f2c483cccc7db48a51f517346922aa50a947d24e9b4c8bf2ce531d23a869695551926d660f339465ba52d2b2459f13) (br 78 (br 174 (k 5 8 0x1494a55948c3ca92949331d123ac97f27153a59294ab84c8aaa50959265bb13) (k 8 15 0x598f64ba477d0a78a529aa9436d1c23c9424cb7444dc34d494264d152917265c2494a14d8a528522257594a431247562ccdd1ed5f451ba5e8a1376da9288ca94409c24cacc4a9b6973768b990e1286324c94556527174e14bcdb44e738d1bac697ab6a9a928910d2e1264a10f6afa2e0491b063da565eada384996e850a32e1a68e145c7d3ecd128499a2dd43ec37c75253c852c76b29c93329250c5cfb348e14c8af0815fa963351)) (k 7 13 0x2848ea6a36a1b490cb591ba792643e89b386c6baaa22cd1d33cdd1ed5e294a11f4b11354dd4a9494258d8c358965f906859363dabc8e8f24c9bb5148d14708fa4d8d12ac8f1848127ca12c55e17658d8c5f906859363dabd222bca5384dba88a12bc4cac457962912943f0da26a043854a5896697052c4e9a49d2986a4ba307d4954d5287a5089a86891285ba6b113a69ba86a14f339))))
(br 136
(br 138 (k 5 9 0x24532a4c7496cc4344d22c939564824a97e58abc34892174b2ac9322752ae1) (k 8 15 0x3843dabd0d2e4b1c741b50db4972ccdb48ea9a8686946486ae4869ba99a88a2ccd25b4a44c3aa2a694d6ea1a375325355115ea8c34dd42ce4709194a4b9116662e49b3842c9132c61a0cebf36d1340a45322d6a1a14671c47b7d84c50a7dae5694664a5b4e168894a44b90915c97e5894a9917325344aa254db2c46d963191f7391a27dca47dae4db2d0dda48b28c9325c86ecd54d3450d9c94d132ddc08814ccfb344992e525ba8d111968b84899b6992e65a1325caccbba94689334da2a7409b245874c9561a8e8b94a4990e24cc4c4ca54bf2c65a2e50d23d1d37471122308ca368e21acea409ed5e1c4992e53ab5))
(br 146 (br 76 (k 6 10 0x4ea5ab912345d734f1298690d294f2a8a9a2157a96cc427551ac97a58a5f2708c8f291a8b0e2fd2f4e89d2e56b1d) (k 7 15 0x139435512746797298a1a4eca54d28a5a93b1d24e98a3a26c9f274db5c942bd172938cf4548f57ac42c4918c89d5ca944a4bd5449d5c89d1f63a5297498a8a4d8b35c94a2763a670591e55e529c493a624c49d94a9a2bcb52763a27461244715e94a7b)) (br 151 (br 66 (k 5 11 0x4ad4b2cc9b36c2447754ccf2e4ce2fcb349c3e26cbf2a89b3c93a99) (br 61 (k 5 7 0xe693acc830fe9b0b929526418791746b133514d9b68f) (br 56 (k 5 8 0x1ac52b6c499c25989d454612d5565d830c4db699) (k 7 15 0x5acac578d6529734b2561da2e99acc4994a5ea6c24d6f8b8de99b6c48a72474dd5aa2a09b152448aaf4dda885ac343d1f4dd04d977a515642a296b1d3c8db2ae5a384b91571349d3a99256358a52f5364b5b60f29b2ec8ab6d32530993c8aa3689b1ac995a93a1549d8a97424cd6959366d88e8fa5cc852d0e130a5b15136912753267)))) (k 6 12 0x2bb592f46e9594ed15150a519d214549dacc3489917989c34d4b44e9272e61a96c2c49e5a8ac8c0f24ec9d224da8a5ca5b29)))))))
(br 93
(br 109
(br 107 (br 76 (k 5 7 0x1aa86a1486a44a6a1b21252889732d21e3797e9d) (br 80 (k 3 6 0x9f8be7b13ab721511) (k 5 15 0x274488379ed3322d3a4992a4bb544ec94854443c86f4eadc5bd6e88a9cb9))) (k 8 15 0x4fcdc9d95aa71566aa6e24499a2c1c27307a292d568a720d334f0911de6e13748ab499a79214546d2224ca529153817c9f2652337204ab4a60e0f294a44fb3113a42a2a3c92945c86a52a74893b56d4f17d061928cc1d4b1d10a2ee9dc954f1563fc5c4ea660e3587f1dd4f4184ea642fa154eb90b70be5e2f8fe1021ad3a949732f45d2343d57838838634c84f11d5a0f85e3d8be37a9c77a7ab614ea797c539be6ec31329489d51440ab420cab8bb541e4d61579dd4d06498fe995290a25242a0e88a463abf))
(br 95
(br 100 (k 6 10 0x4552d22b252751111a93a424eb548a93a90a630709d6a89d88a0eaf09b4ea2283a5a691151849d6aa5a83932a5) (k 8 15 0x48cbe528a29916a52a2b111024e84e9c4994994b070afa28aa21a46abeb21443f9385692a794663a49d1d3489b6b84e53a5262a90c5c243179a9362ca673b0b251528838a527e9a3f0da3b9024f85952cec7d944454a527c49a48d2c484e95a6d10c9f0fe4fa967317126918938393f2948893a6c49d231d07f26d024aa944eb5d32d511d29411a349028b9d8a228aaea2b496246914a4fce62e916a8ba3386ba050a22e912d622dd))
(br 144
(br 110 (k 6 11 0x274a50e28135c4890345474ab1223684f93a912c845d64578e6723084ea963222e458fa913c8e211a3593aaf1173c93aa51168ba6d92d5) (br 106 (k 7 15 0x13a7d2951d29a86b32b193a555690e433256920ca46abc52a2c9d9c91720f3394a4413a919ca32610b2949c48e94a06f36a3a3e91aaf0fa5364a8ba6c28a3a86a949d489e45292220e9d6b93646a644e88d037cacd62f9069d57a4e53483c750d5295d4351d0de45a744ca2e854db24488b3615075a523ae8aac5c998ea1ab9) (k 7 12 0xb4a62b909d9da2e48d314565e4a69a2e49b296869926e4289aa75374a586528c6ada42cd5634b57218657d84b94a63a98c1ca294341d2f494fb4d92f1f76f41d0f6189b20d5eb721a294bd4a51d246995b935534a52e4a6a664a4a44595e3fabf1729f3348e0ed7)))
(br 151
(br 110 (k 5 9 0x96ab24e9a486ce45ad2486b2424569546b25a4f22f67264c1ca2aea4d53a45e2a1e672d5) (br 106 (k 7 14 0x26b6d5351d55d2b172a493f41e8a4444ad14a5b4a44695253c8b2a49924ca525245932499c686493351c0929baa7459a9a9f8e149e462449d88a1e2be1b3914f57a768e8b4d3d3345dc23875213683a44e1ac8af079a7a6cb34de724753210d4dcecaf4759315) (br 112 (br 60 (k 4 5 0x48d152531d14e7dc3440a1a99) (br 39 (k 5 8 0x53d2b14c5d19c34a7294ab458502378b245966992569b9f6b7) (k 7 15 0x1dd2b26c5319c7115612672435119489d214d2ad12d2b47d275024b61a1d88a2c92b459669913a9aa3a869392d49bc556e4353226ab5569749b9669585096b2b2cd321a496ce4994a55a5b8cc56a9a8ea1a5e84dcb51d43486a649cab4d641))) (k 6 10 0x13343c6d0b2a9eb92bd0b452236910f3c93343d3a36cb4214995ca4e3ed86116b726536b513259cb3a29312bca59baa62661b15))))
(br 172 (br 53 (k 6 13 0x64c1d1122a9913ad509992891b028ca74855d569515392768e8af91c55aa2bc8ba3b4f595234e60e79) (br 46 (k 6 13 0x28a5ca0e6ba14611b43260e5b93e9d16e509724cad5113744eb542473914a55c549d6a93f57d6f5b89b0be654c8b4cfc5f1fe0e79) (br 39 (k 6 11 0x1aa649729d454b527eafade2ba9d455456a97248d179c8b99283b9729d5d569514b4c5539838431bd3279) (k 7 15 0x4d986b716a991154ec1c2d4b2948d2509724cb5c5a92264b7422caf20491a293ad5095cfd6f57c4ea2b4d58457abf431c3395b96f2ac850de3fa664a6e9574cd3b1334fede9da74b9215755a492a3b4521a9495f9293f91ce4266468e83eabc7f9dc55aa13a8ead28aa734f29eb2a733f5bc8e94a23a94a44816a9ba64abc9c9fe0e79)))) (k 6 12 0xb922a4eb240feb91a5928522a9927e41c776badc5aa2a2d46d4549d6184ea6e4e41c995c94a4a5491e4b9265af7512d2d622dd15eba9753253a1e5492e50d4a522d5))))))
(br 78
(br 87
(br 95
(br 86 (k 2 2 0x106c9) (br 71 (k 0 0 0x0) (k 6 15 0x11194925191e60ed1374c91a288a1424cb58ce9792c1e497950d455c9d1168893344c90da90922299286f998b32ae2e19c3c94248892648d43f9237f49d1122883244c2d5)))
(br 74
(k 5 11 0x233071c288a145ea3c1e46970adc1c319484dd2865624cb32ac9e5e89b48b54b9)
(br 137
(k 7 15 0x14924a723894a2cc4485102ad1e44d86d455f65b8ad9784ccb53d92eada194a29e5a9ecb72b49326e0e515510f66d29449937072d622c923c5091164b74d71061e53618511234b324cab998464a2811e44db24fa26cb32ae2e1154d9577f0794094a649566149c56d07a2c45a2d5)
(br 144
(br 91 (k 4 7 0xfa379f65aa6cd7156d5) (k 6 15 0x14d2cc1267b4ad4b26d92558b92447f5e91a528d12e4a1428e30711a4994a8f1064d83c89e6f1148c9f502252aca72308b355464289e5a25084bc9624649004793091a830b21f51740a4e46a6d92d5))
(br 151
(br 39 (k 5 11 0x50d3729ca5972b320c20e6b5cd4b61966419ec8ea724368a244c98a96b2b15a42a4a5bbecab) (br 32 (k 5 10 0x434591a4a6a8a86a4a968e12050d346727925b2916a96b24b9) (br 25 (k 4 6 0x444793548f2dc348f220c91bed92ad) (br 18 (br 90 (k 2 2 0x344dd) (br 150 (k 2 3 0x149324b9) (k 6 15 0x24b7b1b468ccd0f05bb84d53c8922c8792955568a92384d1949925cd142c9925ce34888c93468b8110f9aada92a9a4a4c92e68b75))) (br 11 (k 5 10 0x24cab22a6a92e528d583a04590f2529aa5c9bab30ab708ad41c85648932adaa52b44bd) (k 7 15 0x1112b481354709aa8697b39273591074097a6aca42cd91709ba691aa590620c27b354a5368b248cfb4097ac92e42060e4789b2b5aa384d5295ba48d071b5921c2c32ac9352449b5449a4e7db25a2790b9324d13d8810d224a73352f43cb44b9324dd838bd24cb929479479391a47924c3cb255a5158d5d4ac993151a3396a96e09))))))
(br 165
(br 39
(k 5 8 0x839726b23c708f25cacc1bb435ae22fb06b3ecf6b587947b0cab)
(br 32 (k 5 12 0x204d5434591a445c7d6a94a15968b55c23091a7d9e46a91a7da232907b888ce839aac920eb9) (br 25 (k 4 6 0x1a31123c348f23ed92ad04943d66a79aed5) (br 18 (k 6 10 0xac88564973070e1324b59591e839a3110fb30d92324f2ad24a88892942a8a6c3523511378ab445a2d5) (br 11 (k 6 14 0x6d43c158923890f245aa5690a4792c47a0fc10d54e4f2214b2a48c3648d4619848390a478d238545948b264c441e55a42becb9) (br 4 (k 6 12 0x9ca525c86d649ba689ec2f4690a6722c830b84a52351d3c9925cc1c929265297a5c8f28f13970907648c93cab468852122d1bf8fa3091ad5) (br 60 (k 6 13 0xe14e5593241f234612e4711a28523c1164a99a2e2046324cab688fa24cab1a8c246b5430d92185aaad) (br 92 (k 3 4 0x10a59c448f) (k 7 15 0x3fa1e136599ed6b19c96d523cac8632d49364c1c29b2941d39709aa1029b30d92ad1593260e4793956f045fcb2a49923506a926722ca92649845454545692345919c8acb85459489b30d922cc4413e408d27b216221a55afb)))))))))
(k 5 11 0x68d148d1c4b91848523ccaa4e2ccde4651d515a23e8c2d52d4b7)))))))
(br 110 (k 5 10 0x7983b84059576b2a4df67283ae2992723893311) (br 107 (k 5 10 0x264b708d4744d51d8992ae11212063a70a660e8b3ec6496e9b) (br 100 (k 5 7 0x8b20e4bb0c2548b5b95a9b27c5ba0e2269b56916a7) (k 6 15 0x4448389fd265e4be5230ca4cbc5d4c9072657222b2f4d6b22e42bb0744652bcab21b553286725ccd41b6725c9332d45626252388718aa3b07102b7264f2584712e52ae1)))))
(br 75
(br 87
(br 144
(br 91 (k 4 6 0x13689a0ec911e2f91a4da0ed5) (br 131 (k 5 8 0x29e8ea32d52728cd1495ca45296240aac6a9aeb9) (k 7 15 0x1ae6894a64c949db161cd0d8586b0cb0b2ac8b4788e93e31a4c97a2c1d8e64965e338f6831424cd0655a3e56324689624a95c379ac2f5274351d688753e94f458bfcaebb4711f0b0d11f68e24b6985d0d36216830de68a4a9b22dae20471126b917a8eb4566d5)))
(br 90
(k 7 12 0x2224a9628512a3f1866490a26e869c94c324b92ac9b88cbc4468ab08d7948a626d925cc1c1a240ac5131ae72949728f03a9924fc450723cd613c435926b23e267b08244d925892a70adc19e6b94a2644c86cbd92ad)
(br 138
(br 100 (k 4 7 0x9ba5a5e58b54811a2aea4a6a96f0d) (br 44 (k 4 5 0x1c47b214838f642aad0d) (br 140 (k 3 5 0x4949296eb125513) (br 164 (k 3 7 0x475593c962d52b511) (k 7 15 0x122d50dae1474a5255131072ddc24bd2b4ed4d57551494b16a92f4ad332463b690b16a8d599aea92e6438491284d626a392348125ee13c8791546aa0e429b491025622f627390c23e8e110333156a2a1a3767ca2a1b691aa479b46aa44f3590a135a26072b8902acb54a54746a90255a1a4796ee12c4f229)))))
(br 72
(br 156 (k 5 9 0xca6a9726b12f6a96e568ae7909b40973130836aa0e5b986b113689962619668f) (br 168 (k 5 9 0x1aa8396ee10813ca2749564869643593659ae45cac319) (br 174 (k 3 7 0x26daa83d2d592c513) (br 180 (k 4 6 0x8f205132930d2e4478b342d02494d16a97345) (br 192 (k 5 9 0x1c42b5c267ca488c34570f28f2e4bca9294972d5) (k 7 15 0x8996e97a22839022bca494a3d0d2e49295a1ab2f52cb1566c2988b23449691a56b856506c9f949112b4d5a48b1223138c8fb26cb35cd142b4d541e961aa83d2cf2436b258a27990d55c8d5a48b144e338d))))))
(br 150 (br 54 (k 5 9 0x2e6262e4d64a9631107d6065298929a2973072725cc94249c23291ead) (k 7 15 0xad1a2855445c992a8907494ad3cccc5a5514bc7941d39428f65b95a371629c85cc1d252dcf256c3c2e65e2e6262e5624a855973072dd252b4f2492528697253d25a2883ca48f444b9998ad128b116e569e61e5512a41d251c33329a70c3cf261)) (k 8 15 0x10749486d64ac8d19497264cbc379564bc572e5923a9ac6897264c4c5599e3793e40a54a691a8690655ac43551a3ea1a6e95a214b7354ad188791f42f1650b1c4b31e8712cc6b0cc4144cb11aa9aa9a2dcd5869ba3e95a79249132c48687a3e95a6e9e4aa44cb111a6e8fa569e45e9baaaa4a3d0813c96297a264929aaaa4a5599868902791ba5eac45bc4e1e1ad0f44c7090279308ab0ea509ad1321a6a97255ac40654d906b12e4b3235aa3891e569e4db39))))))
(br 159 (k 6 13 0x7b23b4341c9d9f6458f64d89ab84d15599e5b92727cbc2665e5bd642e6223260e21a9b5ba541950d4d9aeb1) (br 150 (k 7 15 0x59a4afb22c7b17292aac4794fa1a4a838ab33e5e6b0c9568ad4c96e14b6892256937292e49988868ca4b9136c98385ba235343440ca4b926673131325ba4b210992dd86489c26b88f1b536b11622c8852dd9223c855ca9295) (k 7 14 0x2e6fa2e652709f499574ad1323ac34dd0c93eaba265118e95a2b61a6e85bc849797459c4c2dd076193655ac48641c49956b72b463631926e99e12b0744cfb11e56a9c4aacc9f33c7daddc21dc88a4a8f1ec70932b4a53072dd863248f2c4a14d92544489a424ac1dae8b))))
(br 72
(br 109
(k 0 0 0x0)
(br 87
(br 92 (k 5 10 0x9341c4bcfa8e8447162bcac411950a4ee0ecf0a60c299cac13cf6531950620e91c5c9091536d5) (br 106 (br 77 (k 7 14 0x1153744b16e8d1ba3691e5bc9c5454911617d662aa288b20e42374d39be734f21620e8592c85a352745e1c9ca42858b73744aa5e4b45a23790f25164e889291e48b469f4a2a2a909514859923a3ed64f29c94541e5212690a5e792fd1a88a4f2517e9791a938b12552988c5c2547a0f4ad1f48b9b4f2aaa4ed1) (br 73 (k 6 14 0x17e259ba31aaa12cca2fd1a1b4dd234f34d0bfb491a42cc75f12f44cd29c8813c9d4689074dcd7a588b58b844851d688fa928279ac5f45b3c68a669292b2fcad494d1a290733d333464329) (br 61 (k 5 9 0x5308c8f17c1b4dd47942569e46888889e532b52b346263451733cf283) (br 53 (k 6 11 0x2b52b2772f0bd2045697dac678a26723c408650f4bd37545349171d42f9ba52da52720e329066bb3cf2374a8da527444cfa4891c8437a4630d350b11e97cdccf9ca528b) (k 7 15 0xbf2c499a6e47cac13d4b4bc9520eb111a40afcb220e3f18ce107e319c2374eb6933c90e642fc961d46a67de4678ea40963493c836a0ebf0da469e49514f4362658c542bf69a79c2a4ab345348839c436d345f25e83c84cf9482946713106479e4ada6647afc4797eb19ca2c5f96e2865ba4695c84bf4191e20cc70b))))) (k 8 15 0xd15841a34d1c271a2c1c83a6f3920f2f0b19cc9497a263c97ead25a9cc44344e15b9494e54d1d52925a4ab8622384bf1e55b0d05a9ac7d35c5f26c33d0d4de27113d89b1ecb3137074288ecb4b533d191a2790f25159f13129358d29ca32e12fd5a41c9b2543cb44e15ba045f89326c349263c9c60e2529b8bf2c6229320d0a1ac359a51944c792fd5a22c9494ad1162e15b9945982ca52409ad1919f133d8931ed0a26c4592a588954db5c4db856e5711d1b50210734afc8349d7a4654a1ad494a53921b5946450a525aa329516e7920eb17082b8be8b14c631ac7b24e30a229b6b86b2cc7b1949b1161ef2a384b1b48c24dc1c1f5623a8f652c45ba8f)))
(br 69 (k 6 13 0xb10d4165ba8688e91acf4365e9919e68c949ca521ba81435331123a3c8949031d2badd4cc1c375322651a7119e5093e4a9ec83a628a86a3dadc4086b2cd137097ead) (k 8 15 0x434b723b070fa68a6b2519ead0f626cb335e26908d15f8852dd62272992dc6ea3b072b4f2434ad17e5890c1b631365992521a92a6449adc712b4f3870b3948b2494712b4f25c8c4265118e89a56a4a869ba434ddc39542e53e4a9a213283a22dd20e61b5c949c2d12984796ec321a5ca4cb3df8bf17294c1c4ac44b0aa6869732f49646222dd35cd1c5cb497962569325b8709a2b71ae5fa64ad4d8cf3d89797e92a645f92a3dc45072b5673f))))
(br 90
(br 86
(br 95 (k 0 0 0x0) (br 137 (k 6 13 0x9ca6345578a2cb6523ca228126420eaf4082aa4c9922d1d454ca4461a24c88a2c996190d4db2406fa2a1b29475265591a4db4420e59a2e722524c992cf25eb34c65a25b292ae3ae1) (br 60 (k 4 7 0x22d4e61b24978ca9b1f4d1) (br 46 (k 4 7 0x12f4d55d25f1d04ccbd16648aac31424c9929b) (br 32 (k 5 11 0x97abae112f708e138cd4126469168e9ad02618599168ecbe1a4db247093699) (k 7 15 0x4d44753126e86ab981888a1127446d2e1169a2a1b751a2708e32d6065f290af4089b6892d12dba84b2f17597cd5c3391165982050d19581978721026b28abd269391141c8b4bdc24bc97a3497a2d8619536c91164b4555751d7093699))))))
(br 91 (k 7 15 0x3ec264611e4a2219429b1ec5f8f2539214ca2c5785d44cb10f2588ba2d9dc5890a9f2553626d157d87d8b63fa549926caf618c31371514e3b9ed16c92ac4a87b9f92d4951d918af4951d35e0e475114e62ad12ea8a8aca7258a2735aea8a2c65a45441116951694a65e7944e3ae1) (br 131 (k 8 15 0x98a3c851a31d1424dcd45e4b14bd0f5d517a28aea15b11c5615d66a6c57598b841f4d74088d35cc32848f215622c6baa5f450bacd6fa7d0da229132ae6add22a8d575c20fa9adf4dd4b623390b1578c3234e20ba813c8c35165a22690a7cc32c5ae8e9425147d15496abaaf4951d35da2226c0a62a1a7e97a8b1d1394ce264aa8a44ebb3570ca496a4a1b4496047d4b4af9a85d8e84acb51d8884acd52f44c2bd2a97a271d709aeb90b9579ae4f9360b95799e59a4c5994e6ba544aa429f30c3cada9b3d89f454c32e84facce2c90c9386ba11370d762a1ae4d94570a2c6b9927917f3f8e85c9161d586cf28a5cb5e5a23b2d12b45574aece5ba99) (br 136 (br 76 (k 6 13 0x86afa4fe3b4527f1513f86acaa2a4b752e24a9032d0cccc61ab2a4a7090d4768a3865a8a8dd4b6724a51d257028b05f92b99514614e61a2ea3a55) (k 8 15 0x434cc8aab1d1486cfc5d102689ec709ba1c4b186dd51525a13e47c348d19e7d30cd74092d4bd4570935435421f4d730ca11fc8d19e8f1748558ce446868a04b12368aaaa4a235130d1a2b3c7135d81226e12c65a1394094258d65810d740942c0cc61b2903e9ad264f93646861936494a8c211aa733cb30f6af16232a7ce209539a532d4750ac907f0fa553d9814e65eac88211e50b3cb389826caa7b4a88d474ba12b2d434898bb8d12b9921a3ab322e8fb750d786ce50ab9)) (br 146 (k 6 10 0x1368f22c9494258a3acf23ad115e5c9366bb2457a3a22dae689927111d679a21ac79254d70d157a6c9f649ec5c87f6193e4b446a5ac34759e22cc31594755b4fd16bf25a9f8f645a6dae99) (k 7 15 0x19e95c35150451648aa570dacb752d0ab515ba46a2a96b8486aaaa2ca470a3a3794569581454e11c375ac91db48cf344e1a48b11cc58b74d12c2a2a6ee19c8708e6cf4c65233d724553104361d3689972b308f26e3ae111e3f9264db741e495a2d2d619c24fd72cf1865c9c26eaac969babf4ccbc1cd9e6e897a26cf35d3343))))))
(br 138
(br 60
(k 7 14 0x384d15e42c4a5234c9a6add390a5a2ac211da6b3a9cd14e64746d408b12351e186e13455707162529932506b5748508b43562e1204cf49847ac5561166d215363849b1c48f2ac7d468358ca41cfa8b2ac8310d70956935283d07b45936dd11692c348150b5497a4a9c89aa2c8325e368fe9b6aac228ab48da99b54d19b823b5468ce4763294d4d4d5868d52351ead)
(br 54
(k 7 14 0x9aa228138441ce29b90a869aab1096558d18992a25a85589a46a8b1708b134d646a95b491420933eb5471589c23546aac6b2354a11ee9259007ccf3eb6299ac42169a5eb44e16a81f4a55890270b56721633b9295b1928a8690227cb120485234468fe19cc6936a8d52c62224d6f30e0ec9)
(br 48 (k 6 12 0x22c812b2409654911a40c644b4a135a5e278824a9a49c9c4348b28ea9253632d10d24aa32e11112dd07344ca39856a3b454088d214a1295aa3561ac9) (br 30 (k 5 11 0x68ab28996369429a421562709a3395245894270c64328852c4a52b48d6aa1ac9) (br 24 (k 6 9 0x12a569a4a1142a496440b2424c81285aa56c643e84ab44b1348e12c8a13863222292d14572048e9ba8891ad52c59285) (br 18 (k 6 10 0xb10a116285b494543ea21a36954712bc9a44d90215b4511ad542b2442aeab0a463748d4ccd16aa4a56c648895b49) (br 12 (k 7 13 0x524c91a4588825fa3339545b132a326227dccc479aa5586eac4588cd2f105132fc953fda412650ccdaa55a1a37162204a52f672a4a32354bd2c4a52050d64c8448441106b16aafa4a919b09171f5570f) (br 6 (k 6 11 0x1210b11f50a234a1384b12c812284e114ce5490ca4a90a2c9a2709431924226ebf2424f2c50a19702c9) (br 144 (k 5 8 0x272408e2688e40e5ab491023d8814950a689625902685a46b55254dd0ac9) (k 7 15 0x142c94642c4408d12c50b330044aa270f162209fcd21a4409c3330050f1ca92354732046e91b4543d0d64887d35238cda4568d1384b1429113ec709a258a16664343450b33b48b12840210a591a4fe1a3132c61f39050902428827f34a929ca3214f1cd7e89d159244c412561f51))))))))))
(br 144
(br 91
(k 5 7 0x9b9af2313655c1d3123a5e91a50a94294fa8691a79)
(br 106
(br 48 (k 6 14 0xa11033908e91b595092a4946479079ac9c452b245292a5eb44b91923897268acc14b591e51950972ab) (br 60 (br 110 (k 3 4 0x2948f25445936a1) (k 6 15 0x155452948123c9512ab9024cda28ac4952944f195afa69f419eb1286b24a8822868a2c4953e9345c9028d1a23e94b1d0679663dd65815e51d29516929a30d)) (br 42 (k 4 9 0x102478e28534436ac4b9294a1) (br 36 (k 5 13 0x565451f4b908d374c9458a137a2e38902515625c89b2e4951c4fa12a7d435a285) (br 24 (k 4 7 0x15d37464c747d2e45297a2cc451f4ab435726d) (br 18 (k 5 9 0x810c91ec71a691a40a9434432a2b2a20a3a8522e9288ab9) (k 7 15 0x234dd052649a35910422d92389031d1627d2e42c83e9ba92c654514445a9562388521f54929502234a56489b2548d435726d09326d624a8b11c4815297223b171628b162208e27d07ba697a86b450a19)))))))
(k 7 15 0x262a6b24d119268b3d0b2529a376729286a5c94d4944a136b92991e4a458a3a689e4813891d29a6e9b52514c71188ab2cc9326c648ea3e97a1b47d5c9a27b09b5c94c8f2522c8f2712487b19c8f2e4aa344c92e45323c713089497255b3cdd1365fb24a2b450b07)))
(br 150
(br 54 (k 7 11 0x8564972468d126e5e1c52a27c932ac9c865949c43899c9b58c442f479254a56887146453156855892964973070b125519165a23ca725cc943ec529371368833d0249184d6388f25f820e4994a1a93214a527d921928c9adc2ad) (br 48 (k 5 6 0xd11728cb84c915a928a52546e294953f94d3861e79) (br 42 (k 5 11 0x14ab71ec8f2b4358b954539a58824bd4b4e49e324e14754d3c97e4a8cf1456285) (br 36 (k 6 11 0x47c1c711ec58add250b320c8b649a247ab4515314097e38840a4c3ea6c9f6492943494aca40993452cb6d689ba575c22accf1456285) (br 30 (k 5 8 0x2265f9624ada48c92b514e42e60e5b9353867256a4a79) (k 7 15 0x12a68a1a2322cb44dd384c92e667690d18395a92907494ad999e5390d65f9624a84aadc7149468a3cad3c9fc145624a895a884091e5cc1d252dcad3cc3c539a22b4a53c89f2545ba4a569e4fe32488ca44fce456a667920e8895b691b8b1254838a54356e9295a79878641a3131ac952fcb1b48c9466a21a264973072dcad494f225))))))
(br 156 (br 54 (k 6 15 0x24cab1025c9426b0a1358cc204d641102389ba509a3130bd4a50250afc2acb94dcd12f60e929aab12baa6a4a6e8298ce93a4ca506b4ed2b194a6a18ce9b234b96a8e24795a79) (br 48 (k 5 8 0x479426b10428533978b9346264f2fc284fe3748d29440d954d3861e79) (br 42 (k 5 10 0x384811a32f1049793cbf2c48686aa0eb1214a5435ba3e95a79) (br 36 (k 6 12 0xb1135434672dcd546a047d284b92b468a66204a1358a11992fac86ab44b9208812e4d1898e1374d13c8d13757e222cf41d6285) (k 7 15 0x812e4e13446ecbcbf2c4355252dd1a3e8813446556a1a6e9e42951a168fa56a1a6e8c4588dd2b4b3434d13c8f43851a3e8d1569ba15a5eb84b3344d5494dd428dd1ba850c88d1f4dd2b42ae0e989666ea14622fcd12c46e9e47b330a1358825f9621c256a2cba9145921a56a04d13c9fc4095634626588b7355251aa68ab50d37486a922c9674d29a6e96285d74f30f))))) (br 110 (k 3 5 0x64a32aeb5507) (br 88 (k 5 10 0x26a4aa634d5748d06912697b269a3eada23264d36d2ae9b50d) (k 7 15 0x4947d1a34d3850d0d18891e3255a2cdaa838d541d253cd2c68ab2204d16c6525c92b5b5920b3649025ca4ca123ca71995915aa6ca4b920863166592050d344f32f102234cf205aa6b95d435720da652048c95a4dc444d966d52dd924a44a5114989b4d57494ab4a7435a313088cc46d649a253afc33d072ce3a36846656c1b843cb44a7a6a1a95))))))))))))))
  · exact (br 77
(br 85
(br 87 (k 4 7 0x689acb14fc8896f1541c2c67244c9384932dd) (br 78 (k 5 6 0x1dc58912972dc438894b97c4886d448b23b97a7f) (br 159 (k 5 8 0x9313b3f8ea499e441cfec1a1649a1c4953b4ae5e83ac4b7) (br 132 (br 88 (k 2 2 0x45507) (k 6 15 0x2fa1c1ac871765e83a5d6f02ecbd211ed074bd3c3f075b7816d0735cbc4121d2144c3e15a4e1ad214ba3c6ea2a8397a7f0e63f8ea9f)) (k 5 8 0x5ca1cb116e2f9072c53e20e5987c839676f49d1e45507294fe79)))))
(br 91
(k 7 14 0x1154bc794851307d8a94a4bac44256289946890be9313e97a4227e260ee8f4fc6f27d622c55e4b946a1089274bb3c84f95e2bc8d07294bb9084fc8d3f13f0729489588578fc8b51b5c3c8a50fa8925d62899461e4b12949723a7097a46c8e5e4fbec4bd132133765c9feacfb23a91a6e89d6c8625e431bc5b178d109d425124798cae0de892961618c5549afc70a5e4f5764990724e26ad)
(br 95
(br 174
(k 7 15 0x12344d3706d918be264bd5989944dba8a86ba3b234546bb74b31fdfc919152cc9ab74448d75e5ba598feffa7086858ae4997635cfb2cc7e170ac4d69e8b87f9388b48c7f44892c8cda1b488a26d24462a1e489265454edba11689265668f2524489dacd3556d233773244cb935d3bc38aca532744d1d2e6ea60e7f5711227e88a257d2e4ea3797a1bd0b4ca8c446be24cb9b68911e4892e66b07)
(br 185
(br 133 (k 3 5 0x6e94a599437f) (br 81 (k 5 9 0x12f4452944d17213231129096652c9c50912529736d14335) (br 171 (k 6 12 0x1230876f2b27db169383f83306df9ad5b246258ac91b0695935ad92f35a2c158d61f8b949e5ebb132428567f) (k 6 15 0x18d2312393a6aaf92754d1345d4b4dcfb2cc7e95dfc9181f8fefb2cca1bfe9c3995e45976170ac295234d57bb79359f86b22c92aee4e65d835785cd4c948b24592c5ec8cff2f))))
(br 196 (br 31 (k 5 9 0x21c8d214949d41d53e911ba52ac4456b2839539194a9920eb92c61d4bd265164551d5d53a89) (br 53 (k 6 11 0x4ec9306d18d3a3755e8482da25168f15e848752649f1bc5b45dfc56d533ee4e9ba9e5314a24923564a54c91250972a323a9da1307) (br 9 (k 4 8 0xea3f9429da3c4ed1f7f17a4fc1c398dea3) (k 7 15 0x2e9d4b124c4e9222d8e618c4b27d168f0e2368eb930ac84a3a94aca2c66a9e8651b4575712192a7a9ac1c39a8cbbb223989308b1bcb224ce646c8ca5132b3212dd478563ecb30e39323ca6264a12e5464860e55)))) (k 8 15 0x24295ce54125691a429391185cf4baa824367284db4468ba5ed944e5592ce7add21b2524284c7493a122b6a7ce4a7abea9cd48e9733d2a72f0992754a949714a66a57a473bc0852c9cd72473b21b095897d15e4f64e85c8c8e93e59c4493248a30bb9386d57c8cbfab695a6edd26abdc54c62930954d3b564c3ade57d3c8ba3a55d0795a536d23a5c959296775f0899194a599ba95c9cbfa6e2969e95c2f6a6b32239837e45ab1648d1cd1e2ec931591117a9dc8d1317b212992748cb0c95355192148d6d4d60e2469a90c5e95c37966bb1126e9670b1f8731b44d4861cc6d2ba165d9279b24688926491164f9ba5eac452275095d448d27479355ed1749d6d14efe264bd5193b49d6d57eae5b60f81087218af258ae4ec93158dd224a51f86d294dd298d783ac493884c9eae2994683924d79f))))
(br 107
(br 81
(br 71 (k 3 4 0x18c8d29487) (k 7 15 0x9d91145525c195d472ec2753f3686d2c887458993b9fc1b47722cffaf0ea929422f24a5d9251d4772848b3f89acfc3f9f075369178f089368b221d163bdbc494aed59774f0da3f916275a2648c91b4649ac7f4c8994687f37562af))
(br 88 (br 131 (k 4 6 0x1294ed154949aa4b211219ea4b23) (br 161 (k 4 8 0x13f27c265ba4492e4967fbb2428722f4b) (k 7 15 0x929fd4f27e84a7c9192eaf15e4ba7e1b4fe1fd3f424992453e4ec24932dd25ca50de3fa247f7f24613b1f9fd4f12eaf27effa714f3795e294534f85c2b0dd22497564a59ea6aa2a2a8883c9333d3749712e89455113a94f12e44d867648c972964a8f02bb786f16c731648498d1e1646d3f891e1d094f92548e7f57))) (br 144 (k 6 15 0x91284c928e648de85886791a264841ea69ca7c771b4d13c9fc2cd326483ba44993f9044ca1c3f9435790e571426490e3ca742c89741d15488d13889d344a53c8531ed07648634c9acbb) (br 158 (br 46 (k 4 5 0x923cb443c93a9f93ea1) (k 6 15 0x391241bd163fa24e10aa9908f11c7f1bd161ed5f4fd66318ee2bd1a5293e43532791a2449043c9124ca6a87)) (k 8 15 0x4c9fc9d2ec88a468aa3a929ac8aa4b9f0de4347d374fe4a49a344b31dd3a1bd1227c849fdab4ec85a778707325d1e1bc773fa742b8fe37a168b2720ded132496af35d2c1bc8f359125d9a70d77f0de4fd5d07a5e0c5d912475165091d435292fb23286977524a0ea92c24af26e3446d929e696ba904489236899215d4f8ee369a2ba9fc9d2ecf25d04c9126d22cbd3fa9e324a12646b1d53e41cde0874b4788fc1845c5d0d4449ac76ea87)))))
(br 93
(k 7 15 0x5291291cbc48a5c225154392e5f1167f27a9f0f25188724e9da1a4d63b2f5d4d0c843c90aa36484fd1a369263c9166f27d3244acc564a34bcf224d220a6839e493a8a4913f4fa5f3b5889e8f25f1b53b22d12dd03b8fe5e0fd2e1dc91264891b46b03f439e4be0aa6d24c59264fe286839e43c8fe36a0e870ff752eb214253eb90de439264c946ad)
(br 81
(k 7 15 0x5d58722c570b21d4f29d0773a88d2bcfc872249706b378458ee6f2b91215c6b4b864a22751bd0f2f0ea2227515c87295120bc792245721da221275295728f0358ca1dae47d0eaa10da509643eb44bd3d87b1644e91737344bd11ea79b6462862a092b10eaa1086c8d134552f9ba65ba1cc6d14c8b23c298fa6f07e1f46e1788e6b099324a13a95c3d91e46a7566af)
(br 87
(br 88
(k 5 9 0xcea5f3d435152866d25c23c7528f3b3c8924f532dd1169793e8a9ba8392ea1)
(br 60 (br 73 (k 5 10 0x6f598379ada2318da155ba75037acc9f1b4ea4c8c77d64c688da3193325) (br 63 (k 5 8 0x36916751253688a2c9427b059434f61589f9ec6da193d4851383a7c99) (br 78 (k 4 11 0xf6b309c3d9bc3b06f359146d164633248d) (br 38 (k 5 12 0x4f4e1cd9bab2921a2a2b4742c6e8da6b096648bc7d) (br 133 (k 3 4 0xd67b0f647acc6d) (br 23 (k 4 8 0x962c959248be929ecc9113888969199275) (k 6 15 0x52c2f9161551e2642b0fd0750cde234e64354324d1c63059c353d374ad1b4f61b4a26484b69d2524b11324ea434ad1d48b379211148b1b53214c1b87e2f9ec4ddba64d0d2f3181fa7cfa6b))))))) (k 8 14 0x91164d1284c92da68a73691925167294c44a791d1446dad9664bae42569ba9e6b1ba598fefe1ad1e5a4dda1a0f2126eb4a221b5720634a4bd264d61fdfc8f50e435920e1d4651fd72388274c62c8289f47b4f8de27c593aa849c8149d6524e891ca4e2214b2d10720e4923182aac8de49a644293e485a25992eb935cf4919263f93a5e9ba24e41c3650cb31b49648cc6751a248af431a641f566839ba36a4d3b35cbc378c62e49949a764e8fe222dd0de88926d113e2b67b454c63786f3aa8459a0e8aa22c924e992e4d60a13d9359d9ac9d0da930b93b18cc926a688de649ac4d0d67f2744b13)))
(k 8 15 0x4b88b439125724eab9ac4b8ee3ee4e9bd1c930ea4c87542c5d2743c91241cd685a2c1ad5b0be465b378458e6209bc3f2b82f1bd0f6f0369d92621cbe0c9c1a772f42d2f5f04990cf2898754382e4e11c4591e4ea4e90cba2742f04e432870b0751bcf2893987104b1cc0f1bcea794592e8f0de4e9261d49322d0e0b6459bc7717cf33f0f23586b2186e2d89d9e5273870e26e398b66b84a7e0ea5b384c9285269f))))))))
(br 85
(br 89 (k 7 15 0x8b2744583596549224795289d22e2614a8921c7984849889a3ae6359e49da4f3f2db095c9328d097c253d44ca50891acf29f90784ae51b3510e52825a228719e47a951211ea54c9c450d9ebf91f0b1164789723c8b274ba4988b8988f1cc7b2948b2649f0be3da74935ccf21679f862611e48b4250e2644cc244c9e4d6e1) (br 110 (k 7 14 0x8926490a568e9262ea22630894e6264bd1784909908892663ac4909474afbd9092251db69fcc58ada188f2b626424ad4dc2655e84c4cd644cee4350914643ac71d7da57270fa23d49124ad488e211713474a544cd45888f49d139c91d2c8519271d4551384932e10d6a1a570b) (k 8 14 0x6791c9791533e26a7a6e9597c2dc9255543848412c4b216e7d3cc1c28c936792e8a89d1e65612e439c4848b27f1433853a499e48d839ac4dd134590733c5f499463851a4b915438359654a7710e1ad1321ca590f09389133089d21cf241d4b19e83c4c8b48932ad08ec9cb77da5622d295053d475158988d2de0e104a311a5bc4c88926872455a8910920e8b4890e7093224b090b2a49121f51d84916a50b1226d2971c222d22528fb84b3ca19c25b91b071c25bc55a28f11e226178762f83b9fd1e7db3c3b8be7da944f89fba97370b0e6651b073c91d16946a3a85a9497127899f6cf24292a3b0784825e63386566b4dc8f1c307578aca5efb07b3ba5f2b07743a7a50ce13cc1e7eb9)))
(br 93
(br 95 (k 7 15 0x2c49924c36a946b93249521434d7488a2a7659276928e27922509528ad2449927c935c8591fc6f1c48942449a44d72e6f68d086c2458d154a4ec868ef09488a511286a463a274a528dae27ca35ccd435d9e35dba0cc7f52926598a60b93b4a511bf83ba44b935c7e21d553ec5918c77274932468b2ce5e21a8ba3a90d8c4e91775ab8812649d8fe4ca949ba42b951c9c33d232cc53b588b24efe1f9470b) (br 86 (k 6 11 0x6f07d8388159cbc1028759904978be4be0e5997425efb41cb38492f4e9ac2ccfb438913ea4e5c9e42263a849321332f709723cdd4448f24c929265c212e7741d733d21270972a3) (br 110 (k 7 11 0x79125090f248962fb12e5183d9dd3ad741c938fe4253750d2b41cfa6b07d3ca127112ba1851b5c51a931d9a851b5d2b11651bee4e85a24424aa1c93d4244090e29916499e451a5e59708e1309091e4e2b3) (br 107 (br 81 (k 6 11 0x1dcb311d709f6225292e499ba8b316f0e5517258a5244a92525292deea908c4449663b8815b9e4c2afe22477a78b367c242c8fa359669d) (br 88 (k 5 11 0x15512358e2970ee3592e4397a1e8ba910de4090e4ba749902a9fc6b489024393a7d) (k 6 15 0x11d0ee9d2640b93f155091f8f683889529222253a1bd320fd07c1a1c4c92f7504d572814b90a4491a4583e9bc853c86b174793853a1ac792e5333d0794e92e599722cd3321))) (br 68 (k 5 11 0x7b28e4e870de43c242351d3ba1638a4e438dea5043438b3848d63c8fb51ae491) (k 8 15 0x51b2427c8b42c9328d931d0793e8be388a683c2442c2365e42902716a4ee2350b43509c2890b26568389aa16591f4719ea940d6414ac712350b41d0e9913b51a5e12f2f28cee05877165292643a0922f9dc5e28c4ccbca64be56634aea7240a6a790821a8e29ad243cca49927eb19667ae110a469264894627c971ae560939790e51cfc4f8814390a4992f215467927e3c9172ad8c46a1709598932ce8712e59cbc3f90ea37d90925e90a128d0e44f9324711a9a9359e9560eb9))))))
(br 89
(br 112
(br 151
(k 7 13 0x33c67c1d7f59c41d9e99e2c51a7451d33b5c4c8ea8a8491323a99284ad6793f3087725d3afb22699abeb98b3916939bc5f0cf45abc87b58afbd9acaaa2acdb06b5a465fcaac1cfb459434b23a4e62a6f45cc7529a2cac8aa7a15f6f15acf1ad33b5ab33b)
(br 137
(k 7 14 0x958f67528c5b22c4a433a5ab6264b64d529234f61ad1626a3090c2f47dbc9a91622d1e49dfc5f13aba83aace2fa4d1f5f1ba1d46b09e1ba4c43ba9590f3390e329093492653a41cad84a7c9aa529c9354e527ba927c387723c7310ec645612cf)
(br 81
(br 103 (k 5 12 0x409336104f506468ba228aa3a9a88d94cf491a8288a12a2a2e8aa528eb4494a12ad) (br 53 (k 5 6 0x9d22c4e8f22b6129f0bd24ed12b502344532b516af) (br 48 (k 4 8 0x204793443c9f43aa768f15e530aa3c9dcad) (br 43 (k 4 6 0x4593a6f13c4e9a2af0531dcea8f) (br 38 (k 3 3 0x2649ea2a75) (br 28 (k 3 4 0x8f1044594cad) (br 23 (k 4 6 0x1091e4af0de2793e5791e9d) (k 5 15 0xad6156f858b6459bcd725c77077379ae9d13c4f4b22993aaf27c3c93a8f))))))))
(br 67 (k 7 14 0x4ad07505114a5354548ea6a949e49aae49910b475295799e47937127071096793f5722b6b12b3aa3c8623c1e12b83a7ecf0fc6f23cba45d114a6c34b0b95e5292663a9ba124a6224249922c4ca126b8b90b93dd41e499525098e9378b89327a56c46536722294a829aa124ae2b59) (br 158 (k 7 13 0x1844e97a409a2309245092eb9126592ba5c5ad1bb5d204d1b493a445272d323ac845f0a5913a81346724c850d7424ca127c7dae96535949e4264933c861124811e43c9029325d5e2feaf13c5f1bc3f41d160934915e4fce5290f6839e53a6b) (br 165 (br 46 (k 3 6 0xd1678de479e497) (br 53 (br 75 (k 0 0 0x0) (br 79 (k 3 5 0x839ae9b93d6f) (k 5 15 0x249e4ad204754994a4c94239916af2cec5a865bd5f83a6e4f35c26493578b6219166f))) (k 5 7 0x13b11ea18f72b22291a3a9ac1c5855e478de531164699e47526d1))) (k 3 5 0x455454a484cd4d1)))))))
(br 133
(br 132 (k 5 10 0x47a7e6795e569e4679269f95e8709d4495a3ba8cb9c842788624d5e439aebf) (br 92 (k 5 12 0x3b8ae3d90e5092647946790f21e59f8703f23ca31788728c3a4f48224da2af0af3c9473f) (br 107 (k 5 10 0x14c3c93a45c3c10cde4be3c22e1e1fdfc4bd7c4c8860ac7b14d1622c4350b3c68abcbf) (k 7 15 0xcf23c28cf21e471448814c84dd464bdd5874fe4e49c99a291d9da1c284992763a7308f398962648943844a1eb21177528f8722e9d4fe4e27ecf43c8f2fe76a50a59ea422957e1022f23d3710e51ab4412fca1a432b3268a2fd7528cd13254bb692b23c2f1045187ebf346b23457324243a7f2b10e51ab451afe3a2572550e76af))))
(br 70
(br 147
(k 6 13 0x3913c9acac5295a16d323992f6325624ec61892fab5143e94a2bac6679268b10ea19465fa5f3f02b1edae52a743c8ad1052b6492b4c92b5cabcaca469d8af94aaa90aca2fcad9a9594be4b09)
(br 175 (k 6 11 0x5fa0440d247103522cb23d9e4c90b264ad289095d1cc94cabc4393e4792624ec64ee7e4ed5eb90f2208d64397ed714a4c9261ed5e24d162653a5ecfb4ac8b24ec713) (br 154 (k 6 11 0x5ece4492734910735a265186b33c935f95b0919e1495a792722fd2f8490f8993f425ae8919e3593f4f95e15ecf5c526b90ad8491335cc244926c9) (br 189 (k 5 9 0x4945c95e9dca495d1c33e76a597a95cbd1115e5c90f435256ba8a4961215f2f898b92be536d) (br 196 (k 5 10 0x4a5214ac2a9154e54a4395e5ca2622a89a8e86ce525848d71c50921caf2e6536d) (br 203 (k 5 9 0x9da8aa521c94b5c64abc9ea9697a2e91a1ab922e91a530926694a221ecbd8ba5e5165743) (br 210 (br 161 (k 4 7 0x4bd294855d2230d2765695e6bc952b) (k 5 15 0xd721d132945692e35926c91175554743523496123eab29d9236b9395647952a0425dae52a24b9)) (k 7 14 0x205451ae57ce4928752f64648e2f094a435926c9212b91294e90e9d92927dae578af45d72471ae5289364892c24b8a951340843abd095c8ac4cc6b33e2eac94b1ec6b94933a384b1ae5e33d0f4be764ed4595d0c2f676a5aae3da5622b2f48d252928ad646ba2657ce497a4b094a4c91ae8914a4f92e35ae494a4edbb3))))))))
(br 147
(br 35 (k 7 13 0x7b22c1ec3b3ec9ead9469f86b1d5168711623c3ba64e70913a84a7ed5b1628eb69d9571ec53284a345b5cd5b16ad9f64ed2f3ee7e84ae4409264c97a438409ac8f4ce762f4962f6b614c2b23e561327524d16af) (br 28 (k 6 15 0x2648b2ea4b95e45a13331161b0b62f12e4d15c50916cf132688f63e9724b9ac2648157a122057252a4c28ca5479ae1b97e2b92e8913e428af294731d4814c9164791235d2e71) (br 21 (k 6 10 0x164491e50907b84a0448d5e4394a40a64c912616cafad8961dc8f35d372ae1197b5b458772b4f6375434944c9931d17264cd46791f47959631d457275f655) (br 14 (k 7 15 0x592044e8f70914aa2875c088730a6452a248991684b2424c73295323e9a24493d50d571ed0e2e8cf50c531027b9085c992449ecadd0e265f899284b9324458f797192ad13e5fbed465cd132e68992c5b50d7b4ec3b90e5fbee5e55) (br 7 (k 6 13 0x5044f1412f6869bcec13b6b9999e2b8d64997ad59379da2c15c462797a49bec358b615f3d21d212989333d1f2b) (br 0 (k 6 11 0xaf56c226663e8a4a28ba9ea4297d1c438faad25c25c89324961d45727448cc93a94a8924d1624cad1dc51a24f614d4323c2ea26909ee5644c8997f09126870e61b916a52e5f655) (br 42 (k 7 15 0x8921c4f5594bc5733e8650dae9bcec43525b986b24e26bf8b5aaf3315ccf24f165ccd744f765fc8fd58abb5c8f4dd2f9da2c9e9438997e276a35645d44c4617243a265fdd50958eae18471284995ed6c23d1233c891ac9356ca624c43a2499569ec27e2644e125f95b4cc934385fd5c7b52972fb1698e93b8797737464c753b9097e19e5ecd54755e272b) (k 5 10 0x21c4f91f0911f63132849cc5fa5f3f25e4789e9d25629a5e478533dabc4e9128b10e97))))))))
(br 154 (br 35 (k 5 9 0x126af15e872931d424408d63090e42b5c2a8a11bdae89126c912644942b9) (br 28 (k 5 11 0x409ac4d15c5c9923d89a2bd7c5cca4bd0aa4590a47972cf1024b97a37a242567d224815c94a93) (br 21 (k 5 9 0x24caf294d70a25ec748994a8ea1238a04309025690a4594649b24508d620526b9) (br 14 (k 6 11 0x4243d95a4b90e1ac7b529268909f22c9d25e12212a525cad449c41542ab5c590b2af94912a128aaea1290b243d8da5291220526b9) (k 8 15 0x59525091e42949f2046b24cf22bcd7248b2a11ae424d7438f649886ce54a8913e408ae52946359125087d2052e1027d2130d1742d49ae4308f65194a3c9162b4a54990244b2421c9d93a35d64f22c94535e520d62b99e594842fe76438ee7d99f094089d25cad448614249f2b48125c8b225927109329512224e227452926551263794a3ea24f222493648970f616a4d72010711ad0e4b90a4e85ea7424a42849c5024987128c936486b0ee40a4d720f))))) (k 6 10 0x193114a490cec9788943975274d6344b995b453c9572d7754ef0210e994a6431d2d6ad8f2c395bb18734e93333cbd921b59ac87a433b57c4c99a4292b5c9f889b48892b6fe1ecef09))))))
(br 81
(br 95
(k 7 14 0x1ccaf2e5211124999e5e8449ac9bcec57a2c9f8232f53afb938fb4d6f614a689725b1129db69549ba429a9233741b53f40cd55e4ece622572630a13589fa04cf2f6764ed3f939277d8af4586b94a9d27f79b69fc458f213aa593a421129d3995e0d1294d69d2b42953a89b6a3444a46265174ed4a29eadc8c4ca955f0b1123994ab7)
(br 91
(k 6 11 0x4587d1fcf6528cad70ee328f63446552c4c8a94a97bec9708793a8b6b89d424a54bdf68907b12dae3b92f7da16a1)
(br 103
(k 6 12 0x10b68c24792428b24e52d0c70ab445a843591215e6b569424eca147c4c224f61ec8d50e962347d11c23c7dad916634d4298d6e12d8533446523c8943823e469aa5250b8543bc8d150e42d7)
(br 107 (br 112 (br 80 (k 3 6 0x9d408bc5322c77) (k 6 15 0x2c4fad14f4dd07484892410c23f91c4d2d69d8b64594c9908b16d1e590611e53e8792e1053d14ad1479ac294fb1ed3a45845a3cb6439dc52a7e16caa1ed5eb9)) (br 70 (k 4 7 0x754ee7e4fd093fa1e8922a848f24095e8f) (br 154 (k 6 10 0x484274aa3f8a12e4c957a7f3b15e9f9162bd3f9d98c9fa1245a1c848f6448af4262a9f8c92e54b171424e91329) (br 63 (k 5 8 0x4a4c99ba9fbec9e942449ed3b1929087b3753a4587b5788b496126bc4b5047b4ee7f27) (br 147 (k 7 15 0x2bc8b4fc5293a458b1ba8a5578894e53b6ea122bc790be7e550c94dc9d7d876259399d916010a525d3f7da764583c2aa124585525e1e2e55e4ecfb9f8743d9ba528ac4f8a5579168482f9f8e43d9ba43d1247) (k 3 4 0x22efb0aebd9ed3b)))))) (k 5 8 0x4d4a149c5095add11b15294689725086b1a2794248b6e850b848d8a81ca9284b454a8f)))))
(br 73
(br 91 (k 6 11 0x3d97cfb25c771f68992983a8442d5e23a4eb85428f22648a1289094992849170745489898fb97ab4456262d856ca522bf) (br 95 (k 6 12 0x553c9125ca1c31dc4c08c6cf4a42d9092bd164bc8f7d9fc97ad67d8fb91a564ac8b1cd9e4bc8f4485552c9c36a0e8a9125296367a34919126e86d2654b0b) (br 79 (k 5 10 0x2122fc4cfb2567d9dcbc9f421a128f22647a12dd2129fab441d135c95aaf) (k 7 15 0x8e8c6568775c9543c9fc284d13cb85270a12b490ae4aa4552370a4f8723409e7717c8f25e56154793d85f41cb763121469c2226ad25e6a93c2429eb942491b85f73f0b1b85426891293a2c3f935264e149d0b22b135682b59e6b10d3f238ad2f846ab60e38452a2a83b451e1c2cf1ec9707991a3c3591f1341d721624c8f68f2b5baaf))))
(br 69 (br 91 (k 6 10 0x7d2156244a9441d1e52a26af25c4787f4f94a3b93a44b5c4550789a7a44dc244d5ead0752c6c62c67610ce61129fa464e56d15899aebf) (br 95 (k 8 15 0x274ad2bc4453a3a99e569325784fc33579224399e8125e47a0e27091569625d444ff5f17a24448ac4ad8486eccc91899094388110c4d274a1225ae284914448d57cd4488e6099389620fc53238c66b157488be27ce657ccc47899299fdba25e849627f1626b22f3308f4bcfe2429bdfcd699abc73918438fb979fe7e11e913366b89243a644890e86ac448a859f272d629899275ae14c3f43835a568f0d63f4fd5f0b) (br 103 (k 7 12 0x25ea122470889489ba8f10b4ad1e7714212f2c5c252a851e1c22fa855e46c1c384a550a124f8fe384731f4a54251e4491afb0791748750843a846b4b9214f44f9e49aa4307478ee44b5c384b24487d9aee14ad274b92241d5ed1) (br 79 (k 6 11 0x898fe3d8be1ac7f83a843845f83a26ad0811e4c93590707135b851e0fae1218992693a12183a44793253d3f883c4c871e542d7) (k 7 15 0x284a58a6839ad210f629a1c1baad3462611e689e5ae1c2469e5218390e25ca5256a10561fb75370ad375329aa2217c6d07a2fa850252a3c2951e298ded713d21dc307358245423e9a26b08f14cd65089ed72b83ca3d131c30724e70b743850b478fad73a814d3735a846ea3d070dd2951e4ba0e89b4562af))))) (k 6 10 0x7f264a11ba5c8b94acad3ca1235cb92b67e226439dc7f4ea7c35884b3d0e970a59e88a94a7f17c3727c4f93e26b7))))))))
  · exact (br 144
(br 92
(k 8 15 0x2644753d574498b95d1150d928811b41f4cd44ae90d0fe4b9626d4c8fb6311d434409626d4c859a344d4753d8b8db4364a12e6d3e9171f44dc946219425cb14c8fa6d24abc50d353183d99caf3f886d444babe1607b3d1b6326110d4947d218650547d0fa8d4355e91022cf4a8ad2d2c762e8693d4364a134318ff1d434c2574973e9e426eaad1553546fa343351667dae94f5153b59d552be52966aad0e3a4be1b09)
(br 107
(br 88 (k 6 10 0x2bc9dae9f4aea642055d3c93b3389b41d5e4653b1714f2feea2dd5e2dd3b330f28c84c8fb194ec9441e465999f09) (br 76 (k 7 15 0x12733ca3116a888b544da4753d1287a49d512495130922436121c5274ed5484aa22734f68d955e49d424a21490b28d272468394a9b32e444e91d5954d21a9e93bb9a890d57472434e2e6891c750dd29e40ca9ec8e4ea1836afc7f2bd09245377d0cf8bab2a9a9a294db206764f64719) (k 6 12 0xb31fc9b10d2f4dd196122dd0a951364a8f6439262bd6e51a445fa4e4d96e15e9b40a74aca9226cb28ca94849170fd3a1269d4897a529c48ea1a369096952a295222053a79)))
(br 110 (k 7 14 0x2129b2743ea34429094ea944d946bd13a294b222c9d3493b4cd674dc97a764bd3b24d369bd0c97a4699c1e122967291133ac84ab124da44625229d84a327109b4354a4689b4a8378fa9d22c3791686a9522790d249c59a0e418fa8d5788b1bc42c5c27485c1a8632c25368e90922e666129b13a874a83f8fd8911a9aa324d9ac434f2428c29752b2445c8b4cc7d579432d70d9384d67693c5d332454ab1) (br 77 (k 6 10 0x295091a50721252a3b7911d426468394b551274a53b4264652a2b0d0951046f0de7dae9274762e49caf4ee4a22d3a60c9d2f612b3) (br 74 (k 5 8 0x332ab923555e484af24743449d0e4e8bf849951754a1c48d10246a655eb3) (br 89 (br 88 (k 3 3 0x4ac38a9509) (k 7 15 0x23a750d578da48d1a56523348af3e88121e7699038a4634a34871f5330907142d331d09938881858590e5094351a1ac274b28e87286a04f2a51023ea3a2050746612bd0208f241a350d134469f485578cc8f68d03d469350d2048584a3a07e35a1a8d42d4ac9)) (k 6 12 0x42459d4a4888d5749d84a3a939ac52a8a48a1293964b3e742953a8ede4294ca47732ab8af4e88d2fa2ca954d1331d07a9d488a564d5433e4e22aa6a46a30d)))))))
(br 132
(br 72
(br 109 (k 5 9 0x5cc1c3f8b21c66a2a95546a1686afc5894650e5299a1a28d0791a2ad7) (br 95 (k 7 11 0x11d495172528ba4e29515374a626c770bdfc9990b919358b90d3ee4e09952c9d17374a61c42f6b077938814692a1dc9511e1620536a311a9a936359ae35d022c87f26d2a1646b4fc1ca4af2206ce8688a13a6ea04b21fc7149cee26d2b2f) (br 172 (k 6 11 0x5ea244314597a4e9fa5d151359ba8699a8a8692341ccf9292593a2ad713941e4699a5ea2852946fb26d078ea2add) (br 151 (k 6 10 0x48c8925db326a8693fa193750d364d47d50e0e53d273328726df6ad0a2d05911e46556a544750d49e862a31d49df63ed439b85ec751548e0edd24a8ea1ab9) (k 7 15 0x1366f1f69f33c41c9a86222b32c29165ea1b91568ad4a8b741c5ea1b916b89aafa86e4572b108783a469b8448eeb16b923475f635ccf51885a0d4f2870722ed72462fbed2a4752948d0b2357219ea321dbb67)))))
(br 81
(br 103 (k 5 9 0x56d3f4bc2b8463790f6709f52932bf2768353c4c91ad7) (br 95 (k 6 14 0x9e1c8cab6a2427acc155122c92a4e8c24d495348f20ab3b1fd0b23b174089d43532a516622e81528a54a829295124348d4ca6c408ee4a92612759c8c8124d32d705b4dd0b4494ab9) (br 79 (k 4 9 0x25d3f29572fb18f93a2e9fa869a88746a32b3) (k 7 15 0x166a79f66b96f6713924aa25ba77591ae5689b2350b59e0c5cb6c7d9662a3194d4b713257435ae12ad725a761724a93ad7246fba784e92ad72e4ad1acb3c793c3753641841984b11e55a60d5959d666f112528c92f5ba2dd2a24efb4dc8706e9b4ed5a26d3748d724ec9da6e9b2872759cbc12aa29bb375e4876b95a4186ba4f3f7d9754d93f26f1e26c4dbee5e7f))))
(br 153
(k 7 15 0x23ab6a4aa7d9cb115ea7cbd5911d4aa5e5895b5353f48ca54555afb22e0a58ecbd27455f66db7460d5a6eab3370a1cbc95264b1569355cc1c5bcb7c1c83cfeb210eaf17d3f256ce1bc9f5897350c9dd9d0797acc4fc83d3d2a274b3438b72e5b62549d58b5c4f885e0cdb26a85dd4ce2daa0d6d8b5cc92a3b6705c9c93e53b596724652bec9aace5e54491a831911b352e60ebf)
(br 162
(k 7 13 0x20e8ba3aa6a52b092992cfc2fe6a9fa2a8ea4b4f08eafd7fb39365b8b34749b544b74a53583cec495394a6ceac8dd6d9624e5292c575d7adb432825069a59cb120ebf8b8ac9ee169a8b14d62a17f3b5355992cdc5260eb39839b97e5996d2cd37a185d0bb675254f385838e89b1f440ab4b38a82c92a5d2865fd3e4a496532f)
(br 63
(br 198 (br 42 (k 5 9 0x588b643ab4db21a6dae42c9237da1abf136d714a5e95add) (br 30 (k 5 8 0x106a996f99504bd1ec2c4813855a4557e6e97249) (br 24 (k 5 9 0x2b4691c4c4ae4e13245e85a5c95a2e8d240ac45c95a5f9ae61) (k 7 15 0x58932d72e4bf232b6a1aad2869ba72dd15a6456235eb235db65ad7f14d075f9276ed745f9af15102b39073ecb926e5e35eb25d4506d62b4bc5341d7e2fcd76d8c9588345c9ae5f95a2e4691c4e1324bd264b10ba6e97a3f17a812b4922b62a1917e5c8652355a6e8dd2b4d727cc225)))) (br 180 (k 6 9 0xccada3da82b911d4565e5d52a0f34d49562ad276b6a6e4ee2a27a82bf136d724eaaa5e86a2a8ca3add) (br 216 (k 6 10 0x4bc6b204ad2aaa692fa8dd45f9af151626d9535465e9d8a6ea5674ecb7cfa14a8a822c4ca524ddcc97a3da2a454dd1ecbd428f4a0ada3d8a4af6b7a4f9f5047b1e91d53497d46ea79) (k 7 15 0x4fd415cc1c43a5ead123b5a5e5bbec83a6c5895e4d96ed711748d27b58b1ced1748d3783afcd4aa25b9152fa5bdd5622c695b3ab226d4341c56c565e6d893a6e6d99c92a2b2f41d7f7b13749ca67d8a0cfd7345d3748d635d60e4dd079796e2b4f649ca1a0e8acbc5ba5e83ac55936c164fb979155b6fe83afef7d52a685a2e15a5f9375d4e6762dc7b93a5e4dc6ec1cfb332b6a2abf132d720e5fa6ef7c3))))
(br 180 (br 27 (k 7 14 0xb121cdb25ebf24e9b93797a86851b65c9620126ea1864568d24693e17d3b59cb7428945c9623590e6d97e310ad1be5eaf8be2799e2157e3d1b65f9841038313d411ec6917b4090a714a84dcbc6936d7a2cc4d96e59a5592475415c9c24956249) (br 18 (k 7 14 0x15d2bb415b47b5d456c54294be2cd5550e76b396e8515aaeadaa08f6ba8a58a8c4558f42054a5c9625e89b18cbd5693e469545293e610692b4c92e4bf2c5362e4b12f53e0b7c1b8a0d64fcc97aa08f795374770692f47b2e48a30ded2a2e55649) (br 9 (k 7 14 0x47446d7497a6f150cf2fc8a2c45226c9f298de8508daeb620123a5356d1ecbd42b1a2162a1923a236ba8a8c4348e25c9c2588f45c97a5895a498b12f4b94f91a550c92e47a4deea6108d4081450245184534a8954bc6936d7a708956491d465415c96249) (k 8 15 0x14d474569635d14a5895b150bf36d4a5895a5e972550b92b4b12f4aaaa93b4bd378a8648e8b12b6ba4de2a1ac872fcdb2c4aa31172588f48ea32a68b9a0962b68812c57a3d9378aa141ecbd428e1c68e11e937ba9842065e5f89b1ec8709ea08f63e8a6814a8872fcdd306a089e3d97b5996e956484ac9519505720c35959c5696630cbc6936d7a4bd591e5c2495155892470aba2e4bd384b1112568d25c9c258d74922b4712c4c98a82fcdd649c25c8ba569635d3c83cab452b24bd2ba3e97ab12e4aa01)))) (k 5 10 0xd719eb10ee5b8de499561bc5f4dcbc0fe5e6b8588f29b2e53e9536c8ba4e26d6f49e5ebf)))))))
(br 138
(br 112 (k 7 13 0x13d4648911a249128c8da990fa8691936ac4bd0beb195e9d10e294492767a2ba7d2d33345d621f517234912743751b5cb5aba99caca0a2e22d1728dae9b2723495d45cf22c455449024291a2b2c4a72b14889c9f52f505331131722d3add) (br 107 (br 88 (k 6 12 0x15f3b48d3f4dc99d7c43d0d56d3b9c93b3eeb2a4cd448d374d50f4ec4e927333e8de274bd929f7190c6278ee22502b7) (k 7 15 0x2d246a25591134911aa68fb1908146862592323ea3a3d2326d051c648ca24aa1586f2bd361bc8b469195ba7436c6b174aa368a34e9a44e90e710b21469b4e886a951221a44a951a79065468ba8691226c8d3ec8728d3a9116e578e24d922bd)) (br 142 (k 5 8 0x4d4fb1223f9f6224c99aafca098b8b9323e89f57d177da6c2d8c99a93f28d2f4daccb7) (k 7 15 0x10264932b31f62064a0ea7a4f4b22649abf1663593240ab4a8acebca1a073194d43ea35665b81b4fa8696679264555684c899bcafcdd08b2657e17eabc952b4de5e264be265174dd3eb31571fd1629e3fded330d08d3753e3f9f5373b1794357e2250d164fb52a4429f676744cde50d5f8b13e8dd5e50d1f5361e426cd634a4447136994355a4d4ad274bd2a24da644cb2566af))))
(br 78
(br 156
(k 7 15 0x11750c7d08c8a2b32a8b320d1a449ba4d96ea51ba568a526cfb5f86e9548d26d672713659d7e1e46d43d66af0492447941893a762fa7d3f4bcaf598fb1047d4d89aa7b1912234b7494a324cd055ae1127878dd5357f57cb327a6dcfc6f2bc9b2fe2e4f45bc3d8f5fc5f1bc9b27a4d9b6af26a4da16bf91840a354126440932792c64a1648b14d6252558912709b49fa044ed755897f352f632d7)
(br 174
(k 7 15 0x26e5f8aca52649126f57cabafe48c7e1bd46bf1f65f4d87dafd91565232715a4a936133555e5675f89559abc1e4894a49956ab227f272bc7da6d0b5f89b59c7492a3a283172b31d44962534873c9410f31da4935bc844d55a5137411e4b19490b0b244a3532d70519dc8b1b4fa418a32c56628c9eab2468f2d74484117caf4d97d568a32c4691e43c917595e5bae1)
(br 186
(k 7 13 0x8eab4dd22e459f62daf651a6c13327599366ea9464932af155375594486d25c811c632a48f2224714cb5cbca92acb841ae3ed3e3234a92ac8ba1c49b232aca92dd23246692ad7094153c87c5c8b60445925621c2b320cbf1266dab532374bf2559345)
(br 192
(k 7 14 0x14956529464bda9e4fa645f8fa6eb24569bae110746666bca4a9fa2ec8919a79c24fabc4c9c264ada324953d95937523ab0453ca92554dd5654927ac2adaaac64aca23952b2c4c9512374ad70836afcad4c89b2559351)
(br 198
(k 7 14 0xaca04b115a993248c9c3ab0818cab2949c24c8dd64e6420cad4c8e2375c2649840d4812557e6b95a6ea4429f3d36e826e93da49552ab4934af2135a091a89ac856497204552dd12d71c45f90e4a8daa2946aca6caf8c8468e2bf119475ae8914a70accad4c8af26c953ed9351)
(br 204 (k 7 15 0x2aabd92251b4b1d11d44d25792826ed64b69ba929251beb24753da49e4446da1c56daa89ed5d3328e3b191f66eb24418e2448af5995a99132acb844c9924888ea0f492be6ea0e58c646e92a8e97ec92669e41c7b12256b74b3238790deaad241ed2329324ba0fb52afc1e54a4c95eb34f8b14bd594a46e8e279265c345) (br 210 (k 7 12 0x1324727ce158c4c9495e4c92669e1acad2393e265c27912b4fe9e11f224f9c3b123aaca224ca9294a444499215a792248ed2444c644db24de2046938589464c98b88e9c3492251932516464c97d8a490241afc7123a92a249794a70acc5fa5e6dab53351) (br 216 (k 6 10 0xd72bc4aae22ca6bbd2f28ca934f1749f23294b844095537692c488d4c8ad8c8d74489b59cfb649c351) (br 222 (br 168 (br 100 (k 3 4 0x2bc9526cfb) (br 76 (k 3 5 0x215ad27b71614bd) (k 6 15 0x11d43d114951722c70bee82469baaaa2437a9e929e449585254f25ede4a0af25866692a2e7d91719))) (k 5 10 0x53e322ea04e114122dc3594a4408b2993244d65291)) (k 8 15 0x99384c92e6324ba59d25a793e26dc27908ea793e26cad70864b98baa793e7097930924a493294ab29103f2b73eb98c9644ba2fd3e276b326cad70f244f9c22934f27ce13c8c9308994a55948e4cb0af2a48e14087e184912a8e153cdd5251956dbc648e24c9022e93e708929bcbca5264c5cfb1f440a64f21ae56a6494ab2e1324c24949aca49956523ab0ba3edc235e9e384c9309174ad1d445236313d4454d4d4aab231d494476826ed6512494599024a97e613c826cb7408dd709e6f228a46aab1706bcf54537aab333ec349c244a2e9224644b5c28add40b0aa48daa506f2dab236946a2a6caf8c89ea5e51acc599c4475ae890911b4debbac242afc8e92270ab53249caf2549b3ed9351))))))))))
(br 156
(br 72
(br 95 (k 6 13 0x10d15e88a1a7d88ba9525435114a5ae5ca3443555438b69b88f2715e978a67f08d91a9a449ba9b13f299470b) (br 77 (k 5 10 0x45c92929165fc2b13f572df3eb10af58e0c2bd62a19ac8ba472f0991f8dea3) (k 7 15 0x5656736d234bd72529299d9c28310d4dd7293a242e56243567ac9114365f2b05f33d235c8ad2954d44bec95a8650d0645d11435457db74102369e45516e92a6f3f0d6195065cabc7096f835890d45ece2c50e135529724c95f174cd236d89bcfc7933d46d7)))
(br 54 (br 66 (k 6 12 0x29559268ca3ea64e122419569465ae44966b103395ee1a5335b6a8a14755516ba1ed2b5048d86ae4dd1babd) (k 7 15 0x3849b2bdba25c9b0fa86a956625c936b8269ba9b24c9f294655fac452aba8113b4d89b3e9ae892344d97e136d72fcca990552654a1ac514ed362655ead07da53356d6da1b5b6cd4fa4687d4d6fa22f2543d11ae83ed8d75a287d3ee1ab9)) (br 48 (k 5 11 0x2cc812fc6b5859e93dae851a14a586ae46daea5b90d5ca248d0b32e61a46a64578fa5cab4bd) (br 42 (k 7 13 0x468fa991a452a24e111a4c8fa9e9412361ab90b93eac4bd112dd1ba0fa591147d97f3558a1a1750226cd71ba86a9512224e1469355f4450b44d08d5f66a7d08a408fb3d1f70d5c86bc3445205322866dcd45cc355a79) (br 36 (k 6 9 0x5c9748926a868b27d2049aa1a8d24e3e95e5cab422a1a40a6446a7a8683ed745cc35324090d589ba3757a85) (br 24 (k 6 10 0x2b42bd5a3ed73750d72bcb93e8519f5ba2e4ba3ec9b468b92bd5b5d1124095d4d4453ec7d4357221ab92fcb35897a85) (k 8 15 0x1c25ccd5492045cc345e5c150cfb3866a4c8ad266920fab92c85c93692a9445134b126452ab503450dd2ccd73e845435722e4ca2e5124087d3ed1a49cb92bd5a2b4e14cd742ccbf26d1a868592048d1af0d1f53227a86a95127083c90e7719434a24ae9f4b3589353ec990b37d9335d1678b9194ccf42c9667d1330d5c84c91ad726ce15e889234796ea149a8b2a4902b18579c25ccd45cc3549206ea2e4992047d0d74c9025c9630d1334d2f444b750a19021bec991be7e17cb733899384b145832b5c165ba9ea1a40a94e123414eba46a1ab914a86972ad10222a64f225)))))))
(br 72 (br 174 (br 168 (k 6 11 0x172348f24750d4c87fbca926475abf14341d725f9256b9bb5924aa4a3a475494deaaa09bb6726aa4a1a88a3adb) (k 6 15 0xbf1ae678f62b4998390726cbf3ecd73867e38446936b9de90742c5f9ae7dcff56790b136d5a5f9ae1145b4dd72551595c9325690e1b5626d97eaf1628b23a94a2363282dd)) (br 180 (k 7 14 0x12a569e4b91a4136ad35c95374f2a48d22349b5c9b4249255ce345255a5c97a5521a2a90d2357234a145684dab4dd704b9143569a4dacc87d374694094d374b217e7dc754d13658ab4dd22d2a0d6aa8fa7dc769345) (br 192 (k 6 12 0x1294d45255a8e9bb99135164ddcc90c524593773255136569ba8b2e6a694956a3a1e8ad5251aaa9bb3f06ea544d63a9da8aad3cb124490d5c91d4369215a5ec753351) (br 198 (k 6 12 0x45d2b4747dc4446959a0aaa6ecfc526daa691a59cdb56a3a6eabc569ba8b17e6d90797ace4375259f1259ef22e6b2349174ccfba48bf4bca336c8e97a46a9aa2d653351) (k 8 15 0x1854d6f2791649915a2ca6a4aca44b99e83ae5492828896d596524caf2a4a9aac8bf8e9bb3f26aa4ab295a524a6164a6236321a2554147535437722da46a6a4961ab91f6b38a6d5d7b86afc86a66a6a4aa2b5ca0852ddac84752a21a4dc753b569e45f906709366ba6426cdab930a9ad145c9ba85bc895225791ad4d63a46ae45ea671236c7dcbd67a4d445c9321331d59535494aa1e4ac9b6c8ace97d5caaccd0fd2886ae48ea650a1eca511149572a4a536d24a1e48b3588e2f294cd5493e9f6ad1292655a5f93f1eccf41d731d2922cab2a0b768b99))))) (k 7 15 0x9f1748d1366e8b32fcdd52845a6c45a1d2ac915e4cc40c5cfb8e8553e8cf1ec6d2acb325ca326eba1ec8bad6aed5d2b9e81caaf173ed1ab9232949174bd294ae7a1b6ba4684a9a4818e8b32fd534fa645748d5c932e10b4cf5724a97e465aeb1)))))))
  · exact (br 87
(br 91
(k 5 13 0xe63da322f8e249b5d074ac9523c929463e833a8e129b136ad)
(br 94
(k 7 13 0x20c8f2c4e117e5186b35c91384714d90725d2a6f2529c8d2709142457e4a8e27098428d075f8be9908d15459254de154c24648d1022cc2d320de408da87a64e2146612547170acc489c2ac8b328d320e1aace57564521948994e515486321444869aa8a4e8e9518ac6612d1)
(br 100
(k 7 14 0x4bcd62fa26ad35cbf096caa22319113f91a4648d9594385a0c3e830a226342c8d419ec3f8375158ca6abf35a963da1644cbf56942a3142568a15fb6c4bd2e094f66ea2a0967b1a32b45527236425fc7d34459445270a268a2e37a04fe0f658b446f375469b)
(br 79
(k 0 0 0x0)
(br 88
(br 80 (k 0 0 0x0) (br 104 (br 138 (k 5 10 0x4257f4444dd1356d4649a5655c643f94690a6c2ac9b8cb1284932e1) (br 132 (k 4 8 0x28d272fee0b2a51a4f6d66583) (br 144 (k 3 4 0x2332b66583) (br 174 (k 2 3 0x87b7497) (k 6 15 0xa31fc6d43d2508bd34dd25cbfa23073cd1459d799c924374791ba52ce68bc92da2da95c668a92ec424e889e46e9268a4e64ba5070d35259ce345288bb75072968b9929a92e0425cdd29507a2a9b75))))) (k 4 7 0x1294946baf2b39bc22a4f090a499)))
(br 95 (br 80 (k 4 7 0x166455466d90e6f11a3c902559b62916645) (k 8 15 0x6f08e379b436984452545e5679dabe8b90e1e4712b4591366da171722a2f8da8398c8ea329c8aa489d487378a336d0b18c55234c2137095e55922a04bfa2222aa34bc0bc7f3ca527524c35aad5f4d83fa92318e2794e43893709a88931ba9b4ac9faae4e1667914b7d2da24492948b355859210ea5590f9f28288ed484a428ae243a8c63790e5520e26c8ba8d331492341ef689a0632d11191fcd631a9685a761fc8d42c936d89336d5624e2a8c63f8b3859ad4699)) (k 7 14 0x102888de52db46ea528ccac4f1024c97b446964ad154452797927899b4a2927978dd9e9278992449e269ee34409321ec709e67a4453da5a5e49e2733216a591995846c18399c4553d83c9ed368ac84898f223a170f04093237c650b2a86b11725a2240a0c408f26f2949923dc2119504d61ae9685a048f238288f27b1bd36a3)))))))
(br 94
(k 7 14 0x2848f21ce13449c87da6c8f254692c4e129a8a9c2d184932510d11a51e1644906f2ca44611a435906812657e559b47b1325b825632812c4d184868916bf23a6f19c379a4a110937ac48f4d95106f4d92a2096f3f16f2f2328f27dc2b3)
(br 100
(br 86 (k 0 0 0x0) (br 91 (k 4 6 0x1124a85945b5d091f6378f69b) (k 7 15 0x7f1ac9b284204da289ba1f61544b9d89312d17192b649c9c499fc6e94244a35ae2767349e261b4893488b0a4d104d495023ac543448b0c50234a24dd4d8859dc312164f2163b9641851a4c8f23f90b1e46f419b4469f69f52afc4d942db)))
(br 104
(br 88
(k 6 13 0x1f5c252a26849bc4f276a1a4f2f13670a128f43c1dd3f50d2727851294fe4661e246512951ed70a53753631a16db1ba9fa2aab)
(br 86 (k 3 5 0x409bd2f43c8f) (br 85 (k 3 4 0xfea544c91) (br 109 (k 0 0 0x0) (br 95 (br 76 (k 3 4 0x48c930fe85a9491) (br 73 (k 3 4 0x216938b463) (br 82 (k 6 13 0x288b20ef3b1f9258b888ce420e76259f7094851b192335106b1cc779d9f7270a28491211d3590639cecb29b27626e9b0b11744a327f) (k 6 15 0x9da2e810d0a5323566ae8888bc255940a6c2053688d1420537271026f06d225371d24e46c4c94a2e6e90244a444953b575519184f08c960a33b1228ac5d02d7)))) (k 6 14 0x12d131cc8e3850949d139b913b390b5bd15bf9bc2390626d13379dcd711a1f4733793c4c89b60cde49d1326ccf2f0de8591b0f0590a21ccb28ac2446a254a294de8f))))))
(br 88
(k 4 8 0xe14248ca12d744cfb10b599dca127e3ee5e9b)
(br 86
(k 2 3 0x8124c91)
(br 85
(k 4 10 0x35a34b7488f2509323494abf)
(br 89
(br 95 (br 76 (k 3 4 0x11a45b5c42caaa5) (k 6 15 0x2346d0e65ba161cc6d4d9ae4562e81848a48b8e63a9bc40a2c0e70940889529845b8fb4684ce2f5708d026913608e4da17171bc75409e41bcfb4d9aea1)) (k 6 10 0x4595c45ccd0b136286323b9bc2f08928450ced0b9f93c898963982f4da772f10219c7744a7c998830f))
(br 95 (br 80 (k 4 6 0x2446b8d7474918a9443092289) (br 76 (k 5 10 0x464d6368fe3b87f1550249b5c1b4fe85a946e8b29f926164dd858aa0de8a9ad1a91) (br 68 (k 5 8 0x4f9b4b39ae8ba043196e4f94a40bec398552ddae4888142c772dd4a6109b408c6204d24893e8b) (br 60 (k 5 8 0x27c6eace8ba04134d6b391e6f1221494afb06c3994a418d261) (br 52 (k 4 8 0x3ec598b882a52546308d5292a91) (k 7 15 0x528510d66d0da9b0a28b86a92a9612083469023a926234932c9b400b092ca94354888aced4d6e8a44a9ba164dd488e60598ba054a6f0dd4d86b1266d137152763ab749548a2c1bb0944ce6ac8aa059469b4513752202ca2e36a34d68123d4a61)))))) (k 5 12 0x113109408ee348f21f5222c933424fb21e4f8fe8b448772252a1fd42d707e3ee5e9b))))))))))
  · exact (br 131
(br 93
(br 85 (k 6 11 0x45d2f4b5214ad1117a5094a8c847284a51f5525ac745493a48542555795f8a7cbd3b6793b1fd19234892a4a15ec241c57a5f8ce3dabc17c3f33caf11e6a33caf468af33e32c3) (br 78 (k 6 11 0x52afc52b241b50f1248564abc3da322391a4d8e25684f09b53c3d46c31024bd1948d154692345d192951564c24154712a66aac97d26ca95285f8e251cd54d48d1a30cb528d62d7) (br 155 (k 5 9 0x28aa505f13d924b496af5025fc2417d02c32bc4ecc33584f6ec694e47b214fa4ecdb5168665) (br 64 (k 8 15 0x4769e35594b511a4892a5a9625d2128cab2712145a8cfa1942ad286358af93f1d3e9221f5362c4b5618a0a3aa925454ad490ac5af610b52c4ba465593890a2855a17a389928e9f49b1acc317a58b5ec3a71334851d6b8d6ac8b52a4c9848b56185d15a4f26b6da2e642a4695b6eace90a16a6b2855a484c9035549868496a711ae58986671366ba16c38b2125a85d16a496c45a9c4ada2df42d6124d986475ae282589748ea834f2d68b6f) (k 5 8 0x294b5173528d22a95aa91528d22a908c3388c33395ab1)))))
(br 90
(br 97 (br 154 (k 6 11 0x3849b1dc8112258942a288b28a6d3c8bd1cce4514ab27672596248895a38a72892ea7092b97a7b49) (k 7 15 0x368ee4b9168f23b452ac9d17a5288f58db41435d2452f2c4bd0a3476468ba569796349248b22468b12aaf102aa9ae9d4c8368b3395151d3c92f45c55a76524cf97c748ea5f2384b84b688ea2691c251123a889e4a2ce5c271)) (br 95 (k 5 10 0x44445cd4264b145a56a912312d534ed1ea29099b93a9b13693) (k 8 15 0x474a526c146a98e845aa49b899c2204e1112a984aac3890a3e9569b922157615bd37448e184932af11626a5b1ad3b1354e5c29da2c7b479352a48eb844e5219aa2e8a2134b4ec9aa768ba98730fec3a3c45d4d264849ca268ba43091532d1c2af55b3c2de9b4788fa9845a763da3c96a434554d9ed72745794e4754942556498ab5a4558e48ea729ba5e8ba2691c24514ab9c964a2a3a79708424fe70aaebe126a2c749723aa35c455b84b129d52d1)))
(br 84
(br 100 (k 6 11 0x21424932569351949521499b089bc58db0ee9bb7a74aa9218a9212b66a2653b5313626d465f9b737) (br 94 (k 7 13 0x89a2c7b36ca327a51a6caa8409c285ba8db1ae8e9c2818a845a3d3b9ad84579464d88a88a42a2c9b26a8aa8ec38b1214ad2f4ee2a4ee6a52df428c9b4788e95f214e66abe8cf5299422dae70a76b1a7e4554d296124e53532d4c3854e579b73711622ce13fa661fe2e2f250c558519450cfea58482e9465fc542511465136a530844d3b3ea2f1519562ab) (k 7 15 0x4aaac5fd5e5194e5287090257a2d2b2ad9e4dac4db35cad23a579335352148d3547426d4a5891a5511d5291d234b18aa6b89145456824ec8d9aa3a8115e439b651ab51e4851326497a2a20647412273507f47c76aa15e458db296128e8fc5895484a3b732c821b6d4b16c45db67328c3093284a6c40a2daebf)))
(br 78
(br 100 (k 6 12 0x1b58d43c3da572124c3d8e64295a4448db7a0c9b0a726c6b37afe4ec9b9793b294db878a70f69da0ca126d5e16c9acec3592a6ba6d7e30ca1937134249a92a42a12e1568c334562a3) (br 95 (k 5 10 0x55c65110da88a344795b3526c9d95610244957354682ae32d127d4a3a8711fc632353244e22a3) (k 7 15 0x96a2a70abca48b21194d85e6f142a7a78a726cab4ee5e22ca7cec318da9b4789b1ec9a962586b252cee1e08f255624494b3515a4788f369234ada2424792252ae10d19d863ad89618cf6558bfd6d3b2ad2b1914e47a355eafb0c2349b10e168ea52cd58655b6c851154869eb7afe26e1ed7)))
(br 75
(k 6 14 0x204de27a1e39ac24ece112c9b4788f55b0c1168f2ad86af2b4d710a529461228f195351bca3b0afa12184d849940890c253fa9af417b21a995ec9)
(br 72 (k 8 15 0x4c9157091ac308f389378c91a4d5192357ea511e2948d4d57e4393eab23a3a8e646956a12ce136c329487478bf23c87559b650953212ab67a86385a2ad17e22d09479b623c4f9ad563088f4255367af455b3211655936c396921c389b6d8c326dae9f8755eac430d5a589ae5f899688908b12668acf12a19c99c594ac326cbf5584297f335e858932528a55e8a56886b6197e4daaede30c8b254d72fcd128e2266abdb0855b0c52af4aaafe6e12a3a8630758ca54e1589325694ac335c384a526586d10fe2a9c2357614dc96272849d4b15189bd1d59b4af51eaf) (br 69 (k 7 13 0xbd2951e23e6ec308f61b3c4da9c3f99e4293eab0794258668ab426f151b586709a24e4995eac44d9aebf035d15791f47323252a6a1adc28f0beab618b12b57e6b82149652a3c52aad7a2c4a12ad9eaf) (br 66 (k 6 10 0x295611cc4d9c24c870aac9957af4d7040a8d7ad113b2ac7f2354a4d9ae57afc1264dabcdb9baa6c9) (br 63 (k 6 11 0x5091a52aac3455e4d94a0a38aa9ad170ac4db35c6b93626d5ebf0a1266128e88a94aab7088314aab57af470aa657a6ec9) (br 60 (k 6 14 0xea26ce1589124692a4c94ac3344204892858668ab456a6ec91866b94a8ca6a4dafc569426b8992b5a25f93630cd12fe6e284b12fc9b35d1eaf) (br 57 (k 5 9 0xb1186c919230d4258c84117445a2af5899230cd750c5428586689ae2bd923257f09) (br 54 (k 6 10 0x425210bf619c33715a5fd144250226d426892a26d5a5fa3c235867090eab08aa42b1112bd28556186b12b43856256932d135cbfa281ed42c33449b35c4caf51eaf) (k 7 15 0x8e91ad1204a12f4c91865f97a1f65a9f8a79c29da7f535844bd865fcdd452a85f97a8f1424cd14ab57c541ba423468a344bd5581c375454655ea04579a2619192949b5fcdc29ccf5e92f5fccf61d4c23d865e97eab099295865fd1430cbf9b8c323ea6142c32fe8a30cbd2fd56250a129586284652957a5f992310815e9ae6899e6495a5fac2284ada29554709)))))))))))))
(br 136
(br 90
(br 76 (k 7 14 0x15eab0e11c52740d8498a3a8594b0d0da86913256ba136af27eea8a84d9275d5d50d474f21d44959d0f6a5390e4e1968934eb1c86b5c2951d4da620fe318e28b4ac2da8c4348f358fe9b9388f08baea3a9129452a4c6391e9b28e16bf15d4e555475151ae48cb5c20ada4a8231e735d272ba93b0d47456cb64ec3) (br 68 (br 156 (k 5 11 0x18357c9a88a528cf26cbf3a927c1abf0d2746897661aac5564eafa87372b226d4ac7) (br 164 (k 5 11 0x49d1e52ab37524e8ba7ea1a7a99a575d2bf1509d346ea436ba8a9ecad) (k 7 15 0x7521ab0b1a8ac74b110d8e8cf35cd13a8bacd5155955d4f48f58e05b1186499025d53f2bd2d8e88261135204d126cc2a50b14566a214b14aa4414b2726cb39af4342e5a0b1ca95491606ba49d4342eaa8a8818eda4aa879294815a63a9ea2b59))) (br 60 (br 164 (k 5 15 0x24ebda86afd7463d95354f51d21a52a3b694e5152d28a974679a2a32624563aad) (k 7 14 0x3289e538f7351474deca0e291476c2b8a632d26a54e631509ad4d0d98856a453196d7426d274fe3a7084790a51a1aa9cc6ba13aa9b851d57e2b592969faa6286a39873718668d4c3a9036131e5a12281294d186953436b28a931435618eda43453a61423dc35d08f70cd49aa44acb458e6159909370a8693b466e1fccf57d434d61b39)) (k 7 13 0x435631355953d7089b509355953d589a375081136a1346ea7b24ea1a7e9ea66959439888f4f5c24cc55cc5475d45428d3a678ea4290d215223881b5c22d435351c2451754223c86a6a7158893e046395667b85a226e869661758e91344489a359049b466e30ca7a993e6b976678af2152d63b84720fac333cc721a6394aa12fc9aa1a3a94a911537095a42ab252b445339))))
(br 99
(br 138 (k 5 9 0x23d874f4d47f12b4da6b1d4c44c46b4d906b38c32ee562bd1e2849127566e1) (br 150 (br 78 (k 5 10 0xdb26aaa94d52b0c9cd0470ccc4aaaa450893259543d4aaa92ad10c35d54a246aa990f244932fb) (br 72 (k 4 8 0xbb36ca514b330894aa6a52966c33ec2054a99) (br 54 (k 4 4 0x2acb3132c90ca21502ad) (k 7 15 0x29495112ad3ec70b449915b3907f26d4a619f60fe3aa953230c9aa72fb12a52a655a2b495689e46484cc99a88ea87a154aaaa6a19141529864a9f64c9a25b53130ca556894528c3648c3568c452895554a5b38994e7524acb387895294ea3d0af6491255924449867d9a2325352255a55)))) (br 78 (k 7 14 0x2a238692ccb1264d75814f50d1c2a6a1aa50e144d27a8d5464893de4d2c492744d128c889324fba8cd45b58193a26ac9c21c33350452992c3264fba8dd4384ea132d1664451650d528a5216aa49cc328451b866b39) (k 7 15 0x2143a8e142a844c6ca9aab41174aa4a6aa6935baa1a55498c350aa526a9c935464e12829998751528ad4c836a1a89124795e5592145290b396658d5082aa552154b512b6d20894a90a9aa72ad266ba91))))
(br 93 (k 6 11 0x588ad40ac315119294892c5032d14a58ce44aa7242a2a455425894aab25a142a52c6730d0294955195a9b0955195aa715afb618a325a4295a51afcc39384f88597b25c29d) (br 78 (k 7 14 0x2545794ab3454244b1164b39a88f2b52a529518a92b2ce1e4e559165191949caf24c9c253eb31529a558894548f465c2951367da9546c308d16251cd49b61b6c93856c4d273f955248a54884ab0caca324cc4c1178b55c9d4630e2abf0709ee6a52adaa69331b50f0855794a61a4e70a8e5a29eaf49c5d49ad555ee1ae851d3c57b862ac9) (k 8 15 0x13714a6b9a30d099619666b99e1244c92b0d64899254b32b486b3c2052a2ab4428c6d1266e3f8a54d49586b24f24dd0d1625290d64a8c599ae6790d25473649b5172d15a599422c2b3688579662bcdd92850810fb4dd46a1265865984d546c3588c32ccaf6b8ab28d7e30c42b85a20afa798634ac628e62195c33764c54589666b9151e58664a5c23caa4a8ab2be2a224479c246abd5a4b932272bf1164fabc975288aa3c2aa2a52a8d6228cab25d66285ae15f6f15f7d1cc8125c2c49951d859e91)))))
(br 86
(br 156
(br 99 (k 5 8 0x91425450eb4d0914c50a5062abd28a52522428f2a51432846a32834a84eaa281468a914b54b35) (br 78 (k 5 9 0x8aa32a3619a25fac45a9629914628e6a4b5454d4995a9525d90ae1) (k 7 15 0x7da62c316ad12fc8aaca708e19a899384b32c4d133e8a514cf4b89142430cbf5793f45be859b3caf36cbf3455216161a26e12656a8f1a25f844d864ed4b6797ea319e970c329cd17097e13b70b0c9f2fd32b547d4c2bc48b858659965245155e8b328d7e345521ac93a2b313ed435d861976e15acdc4d585295454890a84a2a425155d8e12656aab)))
(br 166
(br 78 (br 76 (k 0 0 0x0) (k 6 15 0x26a4668ac31a926d43384a96e52d89870cd5514b64626b458b9452553550e3248d1984b246056d42592751195158668976b1)) (br 85 (k 4 7 0x612ec9722c849092658e9107584a8c5d98e85) (br 99 (br 132 (k 6 11 0xc3112bd09b309129909f35b244bd2d4752342eea75123a0a669ea5e96a26216958ee1450e2e98a169189b8e94148e321947517e5aa514a4c88e254a92ea9e33d3f45) (br 84 (k 4 6 0x27cc9175352f412345308fe99) (k 6 15 0x2bac9345190a58cad24c879266a29103f8a2955c5494c912688a52f4994889122541114d13ec62295454c47a194914d49214a5ea44c92a933114fb3450b2d))) (k 7 14 0x28b092ec8517ea29a29125c45cd11a21ac66129689906b61aba5da6b191a2c2aba9ab268aaf12d1926797670d16620e1649a25dd1686a9095524524bf33e5b3517a589335d5a5221225fabe8a112bd33d0a1462949948b0c48946bd08957afccf848cf4b89f21cbd24cb31463d926cf345528f))))
(br 171
(br 161 (k 6 14 0x3244aaca2771d4c52744ce1a2aa4a2a829aa45695749aa748e82653648c752744d8e4754168ad42eab3c758e31d4aa296b09) (br 99 (k 4 6 0x11522695ace3f22a9ae4454936db) (br 78 (k 3 5 0x992c4c945535) (k 6 15 0x4251517e33cdb2f4bf40aa484df42a68a9125cbb26ab51528a9225d96acc8b584dbcb3936899f75305dd45758a8b58491591cdc4de12a4912146bd36c9b344bf548cf4b89ab0cd12fd6a8f))))
(br 176
(br 161 (k 7 14 0x13d5b44f4a3aeebed4475bac748e91d3a91d6052a87cb5a50afb1cafa76cf8e84295e4b92f57d8f1d6496219f1d4eee34511d2bcb1a28c9345415150a0ca4aaa5c213244cb4794fd22152688f24caeb1d23ac923a87a7685d154914f19a8d9451575548c21b6c931d3a31cbd48913aecd4265c2578af26d356397613b408e23ab12b8c25651e4a9505a2b5) (k 7 15 0x17322b2b276a98bf132260e31d326a24692b44d37274ab709536726a386ce4da6ea7de4709765490f5a84cd447559c2543d8e0966e3853a31c8d55acc5787b2acdb4ee9e4d8c353b3a599239ba1e2ac559b78b1523cad284e7626235412c455b86ce8f27a6485793ac92ed51a289d3a92d19345b29515166a475454d56afb))
(br 181
(br 161 (k 7 13 0xb5424539355796a3ed762edb6212af64d145a962579b64257d26aa95ea3c5d96aab0fb9a94e6d962559665a9769d0c92a65ea3a6a176a98ea564764e0ff1d5047128327848aecd53d474754262e85a1ec7) (br 99 (k 4 9 0x5cd6706b388fe9a9b654c4d4f22aa2a1f2b) (br 85 (k 4 8 0x10922a67976895249d26470a6ab5) (br 78 (k 4 5 0x15293b24b126a64976e1) (k 7 15 0x2fd133ec44cd698af27d94942484aec5faa4b540909212bb0caa92bcb5168b32ec959665fd9d332c43e3eea6214a90dbb3a66af1d885244a92f670abcb524d14316a9a45091024cad68b7d1f689a936f109519355a9522a313526de2d6a68f)))))
(br 186
(br 151 (k 7 15 0x454a92d44296a548a923a854b5274ac8ea830916b1343ccb452468a865549155796b372d2848f28a90a4b952136c3344bf5aa3c2d6864dc358fec1a6ef6c58bd294c35d8bf4de96226a91a315959152a5b6c71414b5715151d12abb848db2ed358a90a425155254611d84a92e14d56aab2a24d5410a964c4e8a44e5a5b62a9d) (k 7 13 0x11d28aa9a6e5592e23285d9d0f638c743d772d5442ee8a47843974bd19e9963870a146540aa427aa394a96d04a8a5aa2c758e475922f577092a65595e26d352bd8e21ce15d8e11d481505a2b52822a2c989a4e22e93a26c92c4b52edc29d))
(br 191
(k 7 14 0x11d11d96a944f51396953652e245ecaafaa6324812ac95a4ec78ed1470932b5113a296a2d4a752e5b3511727513a296aa8893b848b9c34584a46193131c30f48e5a28cb50b5688d247d1428e8a5a8b45a924324bfa29525aa04c5a96959b6c710a5196aab8e96528a30ecac909b63c74b18a90f44cbc96f54a93452e2bcc54524c96194e7dd466b2f)
(br 196
(k 7 11 0x13d1571d2128ea94264fb9692d5a55365109709328ead444d4b9696b35149c292d52afab68995a92d2d5514c549b2863cb45490a52d4463c248496aab8e8891a4c926e63a2ea9274b59a898d9c54662504c984cdca39092d6a7134ae2b2f)
(br 201
(k 7 15 0x1025598f1d1e48ea1285a7e9ba6287a8c5065a8ea8a25ac99ac4c64935638af5db6c4eac489a468782a627413852b28270c9d2d282325c30943e8a44ca299255cb50f48eca50cafaa2fb2922fe8a8f0bf2ee8a5496a811125d96aab12757e8a98b1e3a5953157ca2a62b2b24b125a98c749baf2b3a9e98d062a15e7931c9d29269224c92ded1aa43c95244ad49393389d44bcc566b2f)
(br 206
(k 7 14 0x4aa3b955f56d5745f5514ed5f8e96270d148e953651098e97663ad4a5a2696b02ae96b35064962a0c5d2b16a58c4ca4ae689a571d43e8a15248d14b5506ca5155316d57d718ea1f4321f494de5a274c9224a92d49bcb66a21296a8a98a6b375b44d4ba504d1b296b130a91fe27674ae2b2f)
(br 211
(br 151 (k 7 15 0xc2a9682d0afb0927a70a5693913504e184a1f4514948dc24cad443e8a5aaa365171544c989a465951387cb4a18c9359f65f4972a491ad51e123452a468ad5021525aa5a84d0cb32fd6744d2b6397d294db55c7487992a4a5a43d6f68d525a933a8cd49892d6494531cab8e96224664d4464d7d31a08c95e66b15) (k 7 13 0x4f52d156bec742be9dc759596a942f264c750f54d0b5065a26f2d5a5536518152c95a4f7d8e91db889fa2f675450fb2abe31e16a98c92c4bb9dd14709322063a5d88163ad44e90257d0f6399e5da5a5aabb35))
(br 216 (k 6 10 0x11d29470ae215284cf54b44e3b451224765a27b1d5055365176709a2b529231d3a36cbb5496a43e5b35) (br 221 (k 7 12 0x549c295a4e87d1449e8b1d2da93a465163b0923a91a1e89a6f2d0b1b6c54bca9243e5b350639d49baa7671933b43e5a4e8d15a83293ac92c4b523285a3a2f91d42ece87b1c2bdb6589c2bba28c715e5d98ea29531943ed228b1d5061343) (br 161 (br 90 (k 4 6 0x515532ac9ab1cbb1525c47584a82d1) (br 154 (k 5 8 0x2269d29e7db1c7db3c6daec3aa1e9dcb4999f78109d8c9935d) (br 82 (k 5 8 0x9114548c753d0e18c9126496d594e1505232d12d639927927aa2a3b09) (k 7 15 0x4f57d2a52d0ab605499690b1d064e44a9665096854913f97de45eece9fabf818e93b42d2d4ac638e31db884eb24bb70963450af1124cb1cbb9691d2c4f212b2d232bca931d1c24c963452328548863aa69b92b2d5a42bd9270d155365)))) (k 7 13 0x4f49a8c7579179f93b450c989a4687cb49e8e1a2a3b0913642579af8a7de66b1511d648791a4992252231d534dc814d55221e89d153a21e89d171a264a95256a44d0f968a928298b2498adab3a3aa7de62a28270cf454682caae270d14a0c5463c7613cf)))))))))))))))
(br 81
(br 156
(br 154 (br 99 (k 5 8 0x4e8f24da9430d194eb84488da4e8f270a84a9122528c254942bd) (br 94 (k 5 11 0xd667a448d0fa38ac4b52a41171353d1ea194e5fd4c650ca8c8915faac124bf4896a589530d) (k 7 15 0x448ea558fb4344369e7dcec47aad6244ca753d553edc254d45434ab50945434ab52b0c9d9c205a9d384a56195ed704eac2a28e6e11c2ab61ad4b3161225192cd1e52d3b23e8a162b52a4a586956cf0b23c8ea449562cd4a5a952bf))) (br 160 (k 7 14 0x54abaac97f555b47daaa2775599927a2c4d4d0c726f55516272f0c724ca52ce93d4e272d13a3ed8ea9953586b62d4aca4f555954d9bc8c42854a9e615295db2867acab1174e113b22d52a5a2c6430aa996a6ea8a870d13b9797e26509274750b384af6322c48cb129daf55253c86cec552cba91d559a88b0a3d45177370bb84aa29695ec711989a6eab275c315) (br 145 (k 7 11 0x68b8458d95592b6b99ae534995fd4c4257a5d58155531a6ab21f6adb44d72b699af4bb70cdc528beac28a96a58b4445b0dc255575212accdd53a6a7456c5ea3d3624ea5565151d42bd4a8ab85665f9f6c7) (br 157 (k 7 14 0x115b3a2709544aea43590b147976db25aa529aaca2a6508aaaa5296b7d89893df57ea19f6ab093df5c221e90a9555a6a74aaacaacd8430cb32d4d733cbf5794d4e8689c3194be134522a30aa1aaaa2c9d13454a2a2a5ec8531ac9315469b0d) (k 8 15 0x68ee463b3c2c62687a2b2f1095a90d43d21ba94b5457753d318aabaaa8ab099a397ec74deca44d3153d2722a3296a52b0a49c715e537b2d1ea6bd0b5c57421beca9394a87852b1c4d8b638af353226a19f6ab22a469ae9d2128ccdc93a1f452f26393a44d433ed569be24878a522d6b2ae324566293df68ee124e9887d8bda3c9d374c61a28a7dc9d374cc70aa2d5af64d9f72f8984e96a5897a86cbd338a8bd50e43591451567dcbe2651e5a25f135461a5b64226ea55946399e87d16334d)))))
(br 166
(k 8 15 0x28aa392d9aa7a98c4d0942c84a9e4dd59a38529c32d51676a0913564a75d4a2d766a9ec650d0bb52899b25599aa162f49ab1c84a1a63b24cf35e8e14b3b42d75516ce1765ea9c6b9f61f2128a31d6143545a794528b4fb78ab435095868e9fc7448952b49353265a2c2a9d3ca914f52b0b3b29f310c334592acd16424cd692daa1d153113a50d51528ea29f45468c75857b2128670cb6129f8a91865faacc2aab610b32fd134d8994255270b1c54943a89c3458e9455d454ada70a865155789c24a2adebaa748494f625362c4d129f475be865d4b154c861a2eb6d4d4a914f4dd52596da4cd4b70c244c66f5129f2d919674ccc344e1f2f)
(br 171
(br 69
(k 0 0 0x0)
(br 151
(br 159 (k 3 4 0x2fcdb59cfb) (k 8 15 0x2cf1d43d1324e9ac85690c290a8a5a921a492729513142e133d522d53526b2127a9ac54b3942a93c96d16aa2a2b352a45aa8a87b843e0f244ad48ea4689aa49ac84637513726e89c55450bb7d97e9ba2633d42a9ba99c4ecc75169e5987b26e264d45dd148f7d861c54a9c4d239bd44a898e44eeaa9a1a31d3154d0d4ee421e5353856b8727ab6a928790f9aa1a1329dc4d0fa28c344e2a1868749c754ee429d0bd30cbf5393753f06a38a71fc9333d4727a90a3b895497351cc319ea393d48712a9cb9412facaae2a0ab315594a0ab33d28b1da88871d4cf262a8a7abdb69674dcfb4344da9eb5a967dadaa4a3b2318f137094f1ecfb4ee4f09))
(br 159
(k 0 0 0x0)
(br 132 (k 4 6 0x1b62f58e6ba3c9f1ae5e98f4f) (br 78 (k 3 4 0x1274cd2118f35) (br 90 (k 4 7 0x89aa5592244752767a26689e48ea2787) (br 168 (br 144 (k 3 5 0x2e31d4ed5326747) (br 72 (k 2 2 0x59d13) (br 84 (k 4 15 0x189beb1d614ed458ea1e89aa73d465374c533) (k 0 0 0x0)))) (k 5 10 0x8e90b2128a86a4250542506cea909ac755342d3ba2aba4d53b909e431d0d54d3b1e64387))))))))
(br 176
(br 151 (br 135 (k 4 7 0x93a77435fcc31866d967670c73247bb5a7713) (br 157 (k 6 11 0xb59926dcb4515558ed449d25ab4aa2a29895446ae5aa8d0e3b094fc8ec9ca5a7e2c4bd324db96c345668b21) (k 8 15 0xbd28a8adb4baaca4868b2725ac3a7ea918e679925ecd44f62a9ab842d56947521a48a0a2a26c7f49d0231eb5a7a8170af49d848b14c91225a90c259275226d68fb1524c91ad18e82cd531db28baa2b1d23aa92136511d2450263a6e995e8a19f62576a2a6aa50d913ed691968b1d648a933cc90e154af66b510f24c9922db51548b5594bdadb150bd2662ab2d44c984df48993fc494f44ca2a7f6b26fab66cc6e2c64a8afb10ea7986bb27eab70821d531d23a8aa26e1042a046531e3a89a42c9a883ee9e3ed0e57b431d29e57ad32125ab4c4e8767))) (br 159 (k 2 3 0x6bcd527) (br 135 (k 3 5 0x2dea7cec90d1d0b) (k 8 15 0xb5344c749ca3a4efb44cd728e9ba4e24d3351d5da7abcb3a6aa38c9266bd2d45f4fb5e9b6bb14741a26c7a7a6e6f1092a57a2f56a5998e6ba3c7f0bd42cbba7a4e9ba7c53e6ab8acaa0a8e858bd2d4ea165a7a4f2d276765050b51ece24e9ea771d6249da4e9bd950b51ea36f14f8ea7ab7ab2a9a1a85a6a9ba8e42d594d64251e4f8f23aa9a8285a768c91931eb7966939931d42e5a17ad129cb59092d5166acf))))
(br 181
(br 161 (br 104 (k 6 12 0x15d4850d54d4532aba93f4beca43521aaa8b5125e99a3290a4e332ca4aaaa5aa8a492a25cc495768bbf25e86a437d21aaaa8b3b25a90a969daa6a3a170f) (br 140 (k 4 7 0x4cac4af2cc9d28a2553ac9156bd) (br 158 (k 5 8 0x2fa5e99e6bc4c5aab284a8b1d42c8e95e84ad321) (k 7 15 0xcf2bcdb3249ab1c90a3aa0a6a2f727a38a9426628591d4ed0b21b474290928290a3a9aa17752e91d0a441aa73119f4744c8f35ce25053542c8ea168517a67a26479ae71d8886d453518e678d764cb49d14f212d442d0650a26479af09c492d49c96cc545475334f087cbd0954541939454d453d1e422cd452ae3b73)))) (k 7 15 0x10d31c9d1c25482edc254b1d7d59d9c2d5092663a86a46544a924b362eee6544a9b3afc3395e63a4e2ed675f94f4f28e31cb530cbd23c99a9ebfc9899afc8fd7896afd9e4f5554b5535148d27b351456889d9ed44d61670d1ccab1929d3d8a2d44b7aa4e19dc4c2d4d12949d14a6893b8913a6894b752658648569589666d85994f455bc9d6489d2ad7629e68c3454aad7afb))
(br 186
(br 151 (br 109 (k 5 7 0x15229c994dd3c649565ebecaca8b370bd2ae422ee3b43) (br 165 (k 5 9 0x2aaa1a62a8c7423ca726e9e599099bc5426e9e59c8d0f) (br 125 (k 5 15 0x7550912a09326893a9a94ac32c4b32ec70921869219b93ac91214b53f4d61a9b956bd) (k 8 14 0x21a4ea9d3744c5e9a2b31dc599924fd535f8994258e26e4851da1d1d8329ea18faa7bda6ca1a6e5393744d366b2869b8c72fc5ce265fa6ea7ded37ab1515ed535f9539b8c7a18a7a7e2ca78d58de1fd3d36359ab0fceeb382f5c2c917ac32754e59d66246252cc61a9d439b97ebb1765e99e2f4cf30d1e1a267a3cd63b8548ee35b1cb530cbd17a478ef9b8982a5355ed8e58976619dc61a3e6e265352a57eab)))) (br 133 (k 4 10 0x13114796a829ea6698a9ee10aba7a8f1d26f09) (k 7 15 0x109464a2b328c91955ddc54a437d0b3c757d6393a36d0fb792753d514c5134851d869139bd1c6554f5453186a7a87a2616fb38eb2d4f57d544bccc63a9bd9499a6249d454c53f8ed649ba7b530a53855e54962599ae5c4e15d87d952c75599e33d6a242beaa5595ecd4a793d344cf53e262d4c5cb5098ea3341)))
(br 191
(br 151 (br 76 (k 6 9 0x11d137b2acea490f48d1db8cb496a9693c244b5314f626345872ae3a87d445ecf6386764ed5254cd14d9b715) (k 8 15 0x3991e63a6c8914e5aafc84dcc96a2a86b4445553a88a9224c996a7e454b52959559612345532752d2d56916a68c548ac845b62a38491346ca5ac24922a52145454ad5092428a91584924421c2a956496b245a94ab2c2490915344e1274b52861238592a4952491ae24589c2448b154992474e18492d45468aa4c919270a3b09c49454549d4b498c252122a5661389e28486868692d89b442a5a27d2269bb0c5d97a64bec8ec273a710ab33eb231dc231e3a2a69bc249fa5aa95e83868a9bc2496a42d13ed9285)) (k 6 12 0x1552d5455dc90df490a337121e9393b4de336527690a635921a899214c5379dd4c48509639314fd73868fb23d563468b1d14f8e9658cc2c3ecb5577122d5453ece335))
(br 196
(br 69 (k 0 0 0x0) (br 151 (br 76 (k 5 9 0x910652565a33aa49d2d493a96297655065b092ce385314266e5ee2715) (k 8 15 0x27486c846198f2d4544891a70a3a50c2452a6a8e8fb5e962a912d54a128ab245265a255524d5594e96a2d6d20bd4a8ca489a3651c268ad6124d64259c546133725b138a9242d49d45512274a184852a2a4094309648a5475095489693ab54849fc545aa2b09248848a915275216495114f2d4fd5212268d944f5c2b6c54b52ca5aa2a7184921a48d409ed4d3740af49d244d128612474529c32d1573f21a9bc25521f6a5385121a3154852d475928511526a8aa6ea9956a214e7daa54914e8eb265a9f985294b5063acf4396a7a98aa3652269bc56125d)) (k 6 12 0x4750d4b45c54196921aeada5061a4f5495cd5b8ee5432b094fd7a27b2d4fd9e6895dd2ad43230d43d1396a3285863cb63b6524e89a6e8ed5423aa7504fb9695e2932d5a93a9fabb35)))
(br 206 (br 161 (k 6 12 0x12114e579625996a275ae639769b26aa0a3b73212a4a1e5c541968a52d52d514998ea42d128aaea82b2a6b19) (br 76 (k 5 7 0x1094b47d9539bd44a8aa6b3ae6476937b2aa5fae727) (k 7 15 0x55585224d11a2aab0b132fc9fa13730e12a5a246951c29094fee64497f6709ea9cdc4eca9dee2616b09224a92ecbd325f6325092a5539b9c490a8a3ca2a5a96796a7e594b5456123eca9acf13555312a7373888414ec930cc73bb52324a95f96755549688d4619364253fb99125f8952d5a218e772129b224a8aaad117a46afce24915389ace32559aa8fb989593866e85))) (br 76 (k 7 15 0x96f649b9564e86897a914249d388af31cbf318db3ecfe3458754d3751097766a2a912d275865295e5596226d665a83e93b1525485689336393b52cab67b845bd47555f6ac97ea78bfb9c9c295551d5223c84757a579668c9932d4284ed4b2d1717165a3ca1495555522cd592c4d73253a11996d9555276ba43c5795663c755954c689f6aecec58c2e8a25ec72ccd721a9b98ebd8496b43) (br 201 (k 7 13 0x11d21321242db59ca89121e5526495154e132f22c4de26aca3293919a0a8e85a4228b4f225734663a316a8a6ea9c248e9e489282b8aca8eb2428aa9db5360c996a7e84db552192a7cb496c7541a19454b4c929f1d5064e2d5694b49bc25c3c59791685) (k 8 15 0x16d64a6c3251d96a7e84aa44fe2aa28c99693784b84508ea87a7727179466caca8bdac931465c24650b6490d42d19a0959485094b53b8ed0c32676564e1a3a828eeec28b6d4d94152d4f5494b7094f9393b324e142c86a334127e96a129dc7687a722c4ed194cee2be92d49eca4b53742d3349d19a08b6acb4f29f6f4fe3a4666a2ccfb1f7134dc286265061a87a423263b431a25099f548f244a3c5a562a891a4492d45592263512cf3f1e5522e2a51d48d0eac93851d849c4709629a8e1504bd849094546111a70a149d64909212a88f28554a9235978b54d438612448b154cbc46682325198e8e1504bd48cdb23ac997a1492062a9225194b49d91d3865f0914a3296a7914164a3a3ed737085fc252d224794796518e64a331d50686852e917b1))))))))))))
(br 76
(br 161
(br 151 (br 90 (k 4 6 0xab44c96a6d2b0f29fa5acf166bd) (k 7 15 0x15e851846798e790fe9998e8789b194a72acaf36cb12e64da56c73468aa912d639625ea44589929d1665e9920ca3d97aa0aa4912272d4ad276393a4f53187d44579225993a558db26c832ac4dacd8f09)) (k 6 9 0x2cc9d2c4db35c4294a86aaabd12b67ad42e92667a662f4aea675936e8e19e7dab7135654b36e82c7))
(br 166
(br 84 (k 7 15 0x474970fd4748d0f1b6be9892face9d88a51d31428c74ac2451ef6d2abe98d14a3a624bd44bea6e4dd535f70a18e5f9ae5ee8d53624a9a16ea4deca48d0f5f6aa4c5755561a29575344d72f4b115663d94ca18e9d9626b99e5fc655f3868b39) (k 7 12 0xf24bcb44de5b511513858e17ec73f8f22f5333850a4bc242f6a23468a910594354a2497a194689d4a53c8a8a32c73850a5150d458af1c23fa9286a94b12f5221c2c74bce4469134250fa889143d4543421aa518d75a8a8a708ab8cb1e729d))
(br 171
(k 7 13 0x9114b26d2797acc59afc52af49f11d386c6ba86797eafd8e8a03721733453ca7e33c6db1c67af4bfa88a733c67accc72fe1222ec733cd72fc8a8ca52aaa86af4b2ac43eccf53d3b8aa8a86d0420c936394e679ae58b8672a917e649415652f63a744d8c333cc72fe12084913ca7e3853a424792575f17a58a82a90c74d9f65993e679aee110d8493b279ca16b5)
(br 176
(k 8 15 0x912d4a3a46428ca57d6abd10d4aebe2c54593867aa5ad574bd8cd045595e115860eaa28ca42abda248d4763b84aaa2a639554557a15e85195a2277274557b86d64848618a8a299eb112ab312a32b24c4902bf2f552324bd2ad0a33cbf1626d8b15faa4bd488d1324bd17a64aa52e15e43922bf126c33253a3249d2fcab12b36ecea8895bea1ea915293936bd6387543c3aa7687a6c488ea9da1f2717ea9166619569d92a4da1e63b856b2f)
(br 181
(k 8 15 0x17e55a1a4368b2711e6b93e59956e119e435665a9b66b90d5f8a75eaa45aa7456493d0547a295945d475597aaf22e51d4f57d27a097a49d23546b24acab70b1c4acd1599b629cdb64840aacdb5f97a4546d8c9398bf47d14a39266daad5e3248d49ce117ea94e92d424419665f8a9958c323d445483eaa502a39877b57c5457b899fc8994795b843dc9d8e2fc89a9e7d97f2711d5997e5eaa42ce8a4eadea998ee15acbd0b)
(br 186
(k 8 13 0x8baa4d119e63a8ee12c4a3a1abd24e98a2a455458bd6423d6ad3aff530cf709625457a576b231ea63853b2326ea98d1a293a257931ec5fabba763855ded4b4ad6b410e14b4a8abe2a316559b6c70bf639fe1252463c2539454f22beaf15f5118c63c9ce14292e3847dc9d3a26cb32bcdb2ac558934da966da56c70f67da562bd56cf0a74d9566dafc67ac429536419b6bd5486397e9b1665f8d65f5567dc9c5e97ea907a5093663a1ee124e7099e5f9d56b2f)
(br 191
(br 156 (k 6 14 0x4dd24591b66b87f4ad7ea93445f5524b95e36cbf63a1abd05ad4c57d16ca4eac421a9eaba5ead5375954525ec7939174552baf93ba8d64a2aa65590958c794b4af1269d619236b8af6794745d8ee1) (br 90 (k 5 7 0x52d2d17e6397a9b17e5eaa498a5aa2c9c6187b4ad9ee1) (k 7 15 0x54489832b24cf84d150f4541b44943d666d8b326cdb24d925889b1a4a55f8db5eaa4bd951c6a1e166c92fe8a851a25899e36cb1548af5ea44939c2479562f552972266d9525897e5252d64a7496a8a2b3154f52d42495966c386b1d43ea22acdb4aebe2adc21ee4ec7)))
(br 151 (br 90 (k 6 11 0x4acbf21e438fe2d8af1e52d6397a0fd7e9b1664a9365e97ea93365fa9ec589b31cb355a767dc9c4d9562bd092752d618ab1ed9ee1) (br 99 (k 7 13 0x96a8a84a2a8787b52d2b3f8af2448f5117e6313951656a59132bd1d558bf6daa44552d43ef64dd8b4ad4f139b1adf3d54ea24dd1d53d2bafa6c53d362db1625b134351d55a9651656e117e59909b98f727) (br 78 (k 5 9 0xa51bcab24cdb2a457ac44f4fe46a4e50552bf15ec9) (br 75 (k 3 4 0xe123cab0a56497aa9) (k 7 15 0x52d150d0c9a29569bcb40cb451d5924dd7a52c24308f2a8c5428a87acd9e514cf589b6167734c5471494c68a84a5b0d0ca81342688ff3754d9229ccf1566d9027f1037b4cd7e54d374348ea1a655eaa42ce1a16745399022f66e33ea62cd56852265051d5f96226ccf5e8a934447af45594e59b3d5e91))))) (k 8 13 0x5f9533754c7da56c72b2a0c34548b335cc32fe8a5055f5652351e6e56541868af35cbf4e91757c5f9b74151d8e6715924e4dad455d9491b85864359e2d4a928254c357a3848321cdb639ec5894a599ae5f97a564a797e6795b4ed7aa0c9c49e2e87a1a8aa5b5f28e49a4667b856a36cb335cbf1c2b54e833c7e58a62bf2ca9eaaabea1abd3855245c53db6679f6a5a4f410cf2764eafaa35916a3fa4e67af43db858e8f)))))))))
(br 99
(br 109 (k 5 7 0x122a51095e8f257a840fd17529021fd335eaa407ea945c752454a9d) (br 165 (k 4 5 0x8aa633713698d0c284a949a674f) (k 6 15 0xed4320cb30c32f54706d57d7a52a24ba16a5d50cfe102794997e50d0e9b05ed450f4d9065b0bd2bd43186a2cdd365f9ac6ad6f60e6e59a86a79278b07f1c4e1619065f8c32ccf76b)))
(br 84 (k 7 15 0x2189dc48ce99926a392eb32bca71263f92e5894eb50432bc57a1cb1558e63d9060ba58aac833f94ebd21e15d330a64b9367f29d7adb095558e64985310e773121fa8ed1598ab1cd625eb3c19cae21b562af063f8ab679352c48b96a7f33e620b625cec9da6c8336d332a96f4cccf1fd02bf) (br 78 (k 5 11 0x38458b44529c28926cb30c358836a123c92ac37094a5994eb507f26d4a4d4b55891abf) (br 75 (k 6 13 0x26cfb1cc831ca6a52af42244094ad1558e617a52aac5d4d94eb52cc2257adb112b1a123fa6644cb33ed5ec3109558e63ed86cf) (br 72 (k 7 12 0x224a1937091367f0895594e6193c4d9661fc9b6894e6797e430beacf09226c226d0a310d63f8b63d936550a7849129cd8c59936790cab09121d455b8461966a5688449372721214e66fb1a2a78d57a17a4a9fd350d69d9672726d7eaf) (br 66 (k 5 10 0xb326da226d12bd14a8ea624692abf1e422556499023c966688815fad4a1) (br 90 (k 7 15 0x1fd12589c217aac579429b2cc7d9565bc55d1c899adc21ac2f4cd975fc732cd4f938fb225674dcfe224e12c4611e47f4db0c2bc7f49ce15587f2bd36498611e4935994ed10e6448b32adc2a1a4e2d8752856750cfecf2764ed36bf) (k 5 8 0x284a51a23462ab12cc12463255628494abf0958489ca24dabd)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, true), (98, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, true), (98, false), (106, true), (99, false), (90, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 0 := hmem (91, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, true), (98, false), (106, true), (99, false), (90, false), (93, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 0 := hmem (94, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, true), (98, false), (106, true), (99, false), (90, false), (93, false), (78, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 79 = 0 := hmem (79, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, true), (98, false), (106, false), (110, true)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2.main
