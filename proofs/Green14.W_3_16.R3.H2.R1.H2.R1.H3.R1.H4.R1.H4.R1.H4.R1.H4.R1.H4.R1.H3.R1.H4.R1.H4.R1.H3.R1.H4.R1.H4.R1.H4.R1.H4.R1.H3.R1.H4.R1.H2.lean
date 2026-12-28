import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2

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
    ClosedState 116 238 (0x4800081800000000000000000000000000, 0x15fc774002008000000000000000000000) ∧
    ClosedState 116 238 (0x800081000000000000000000000000000, 0x14155fc774000000000000000000000000000) ∧
    ClosedState 116 238 (0x4800080400000000000000000000000000, 0x15fc775000000000000000000000000000) ∧
    ClosedState 116 238 (0x4800080010000000000000000000000000, 0x15fc775400000000000000000000000000) ∧
    ClosedState 116 238 (0x4800080000000000000000000000000000, 0x15fc775410000000000000000000000000) ∧
    ClosedState 116 238 (0x800080000000000000000000000000000, 0x55fc775400000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 81
(br 105 (k 5 10 0x9345c9b1fd6245d921925bce63b4b15b27afe8f8ff2314b8ba4647a3f1b) (br 145 (k 6 10 0x33c96a9681a361a31b27922a92c6496aea58d18197b52cd1908cf1fc4c9028eafe37510ac9932da5a068dadc4eda28da2f19) (br 141 (k 6 10 0x1a347264515a292d65652aa8a858d1d315aa4a51c5d4cd342dd315a9594c64a8cb24485514c55b2e56a688b792c742a6b22599223a58a06a317) (br 129 (br 163 (k 5 10 0x345519ca7a98c751513b68c65211365b959ae9a329) (br 165 (k 3 5 0x8eaa33b45521) (k 6 15 0x9296abb22c5b5518ed6c4955d2349b2a4b7546522ba68aab298a9513263a98a333b0c3aab3b94a2298a3290d4c565259d9374f))) (k 3 6 0x469255aa04b32552d)))))
(br 105
(br 73 (k 6 11 0x8b6291a4aaa49b2965ca7a4aab4c924a4ac672e62e194850fead10a8d68ac492a9e45a2ebb24aa791a68916b7) (br 91 (k 6 10 0x1928ea474b1494591f2f4f44a6421f502a8a7497a4422c8f97844ad49d90aa43e925252b54e95a15a41c9522b1) (br 93 (k 6 12 0x811064692aa92440cebd2052ab325c91ab294a22469029b0915ea525463a4c529474ba3aa22ad096a543f8f2428faad2449b4464a254910fead8b888a6d6ab1) (br 89 (br 67 (k 4 8 0x1f8de878955a9ac4315c27abf0b) (br 100 (k 5 8 0x378fa8ba544b8f6549124aa2ead089358f25492ab5) (k 6 15 0x9d25691a2e859bc5721691a2e2f4de5d11f8598c4ae5e1be1640d0f919a491a06859eca8a32908f6751064ad0bacafa918f7291371d16b4ad0f97a4685a528ea0511))) (k 7 12 0x344711f41e5a24a8fa4947d0d6d15e992ad24681a9648d6b85a5656d4b68ac4a90de428bd4a44aa34908ce4ab25115a8951b4bd5685a8de872555225247e4688ad47d25f4f14c5e8faad58a6c4d8bd26d11569115aa2c54a224099219288ad4a92b5368f)))))
(br 133
(k 7 12 0x5cc4fadeb354d3b53d230b745b0616e8b4982f6428b45d1fa9a462e409e43afd1f5e9398ea2c7359d2c48e6295a5211a5893673117b1b068317ab324e725656b51d112aea5c8c91aae8ba7683276a3adea5a3eb329695a465bd7e2fa4e5a2fd8f53ccf8aaec92a2e3141cea633e472525b6b073a98bf91ad53620c630ad1beb2a396e992042dd73418c6bd475171b)
(br 141
(k 7 11 0x2656f2dc9f49465d6f5f93e474b56789f33e8e8b0812dc81d1c33ea25bc8d320ef2316eb12f56a48e4a20c62afe67c8e2e2dc5aa2ea92a2ad8eaec23a8354c33977230ea3290a5698b794c9535347340c5fb1e8799f234764a40ca6992929cc54e1e5fc8c91c756a9b)
(br 129 (br 69 (k 7 14 0x9cc652154d25125455319dd648ca349594f90a329292b4651b4d14b98a7a545319f867afccd56d4b4f462d4676262409a2cd565394f68e19e5fd453195a431d0811bd3d24b5927a5dade762dc92d6493a989cc94b595890d74d1a3ca4c5a4ab5925ad898cfea6a78a8d6d6d4965711) (br 93 (k 6 13 0x1512a2aeb3d879196b1561e2a30f2fe5633e8e2a31d4c5299fa6426cc55ed334f12b4fea2b689b2b58a4ed6f2516e2dcf24467eb5) (br 65 (k 5 8 0x5b9ec25da2a78a92dc7b4c85c93e5b9fe4b3b0b1afaa25496f5b13b928bda7aba9b) (k 7 15 0x344b9132b72a51908ea634916288d6c4e923c39c44c52148f0e955a85ad255b256ba4c5495b55ba78204b727e7e91a7783088aa233e0e7e8795c0f3875453e8798f43caf971926296a5e8435bd6c3c8ce2046f4eaa2475112067e7f27f6f92a6c5686b26c7b4ca9e17f514c5294445bc8e4a56d4b54d2953d2351da293)))) (br 145 (br 135 (k 5 7 0x4dd44a91265eadc2dcc53c89ddecc5968994754f56496c96a2bb) (br 165 (k 2 3 0x2f65abb) (k 6 15 0xb1aa2a78a796b5123ea497e97aced4959a3911ca8c3a64b545ec647d8fbba777b17e5459ea7d5e5abb))) (k 7 15 0x1370f25c6316a5692a5caa44961e39972b709fc448bd656bb1a4a10f4c962308fa952e52545d2617a5aa6cb90934a972a9599170b1d647243d022e96eb9b4e8304b51c814d8952d48154a32b39d88343d2bad94d45cbd474b6aa254cee96bb)))))))
  · exact (br 146
(br 140
(br 102
(k 7 14 0x34242a92d16449128abbd456127e6d97236947554d768977a4ac430d0b68aa2b0861b4562690b0a9a9bcee068b91b2b5b6c9122288c91ae4797291144b1123a3aaa6bb469abd09196e9181a2e6d8c22dc8716edb30da2b090336d170d729cc3cd8ce42ede8bb4562276a7d255d254db45d92176d72e4246aa4fa1e6bb445cd84b15eca43888f25c55692ad29d62c09852554da888da1edb45d42d5)
(br 137
(br 139 (k 5 11 0x31b0366cd725ac917953ec2609a258455d03b0cec9dd4ecac496228b3b54cdba093b36d9339) (br 129 (k 6 13 0x57ca2a72add3c4e51546d575157a529550db2970aa7b473963682585922b4c96acec589926a8abc3c56ce555a0d4ca2aa2a48d79e86daaa5bab49115a628b35bb5c8dadaabb26762aa6bcee6729) (br 109 (k 5 9 0x25a6aa72a0a9ea3c3c9da8285a46df1393267654e825468f1b) (br 104 (k 5 11 0x4e4bbd254515d52b42b7a925c95743ea7652cab128e998c387ca4a9a9341) (br 174 (k 5 9 0x87e04c10aaaf761305235eca46052d4e57b652caa5) (k 7 15 0x26e8ebfd5d7b085a82bd4eeaf391474e54162d670f2f69cadf1b087ca5535155a4e91537d456aa5a0a2a3687a07025158237d637d2361f62aa2ca4d5115b0b23655057a455451554f666b4aae6faa2a2a1eb34b52b49))))))
(br 107
(br 98 (k 5 10 0xbd45ca6aa303344819a28ba82a693342d231ec4fe0691a668db0d7a64afd2f) (br 94 (k 7 15 0x77851f56f4b51709f81a4630e3625d0f59a1646da642c97455034d976b12669193348d639f0fab7a2e27645edabbb12b2ce51558e0c4e96e4f881a74ad2bd163d8ad27d6613345a369d6191b2ccaf276a0c0d0b18381c8d36bf2468ba5228b91588810fab13252960a833d094a2cbb998af26cbb9da472f) (k 7 14 0x3448193e8baba689d48193e599a2b111ec92a65cac28d8b6dd5452b52f22f3da091ba6992a505952851966ad175a2294daae99240a14344ea28c9326d6227d92276a0a364da8c790d328d82874bc4f94581a2eb12068da8a96abb4d3254a9d25247a36648b313da0992a6c0d4b15)))
(br 162 (k 8 14 0x12351cbb5546195e5cac44eece85a46c0a7a15eb1c89c425b474e5176188ab6d4a5cb442bd666d9a2568a752b0451d3952b1a40d3a275ad6358a22e68a94b92bd99568adce49fa176736cbb51c42d6fb3d557b4117a2ceba97658cccb3b2258c555e28ebd2ed8d0cdaf7034cece47ab57226681af4c8c54bb61ca4bfb1a34d7348e8f4d20691aa613658aecad2a7472826dd554a36d6751c4f4faa6a5abb2b5722f459eaab345d5ed5) (br 97 (br 182 (k 4 8 0x13356c9694a4fe8e2e5619c97664cec64a5315) (k 7 15 0x1bd409f4b95044e4b16a4c1504fa2473b489415fd0f5caf45e922628b1324910bf589227d317531511781a66919393248aaf49d4b53d53676a513d6296552a9a9685a5159dcfc99a3d2d18b1b2e57a94e545e93a52a1e648a52ce97a448dd0551628c5275425c8752450f68e2c8b92f48c554bbbea7b3b5e89d46e824ed3d2750f94e049da5a4ee8e17d5e94b3b17d63677419c9172cd924ce1f77)) (br 92 (br 182 (k 5 9 0x2ed5b15ba0aa70342cbfb52c692d5cd33a3a7217767d7947479474e5673b) (k 7 15 0x9dca54d2724f682a6a946958d1b54d4b5764ee8e87b542c33b9ca82316fe87af41b5aaa6a5a5358a2732d43d7b951034cd2342c479a248a8260ceece183671185eac491304faad28e3571a488a0a949e8daa6a5ad55d93b1f55a54d294ce1f8b11b40c9da7b3943d7a2f47d568a7d95415293d43c6d2f4ad6ae0481a6617a62ced419ca1f77)) (br 87 (br 139 (k 1 1 0x123) (k 7 15 0x4ed29999a691a16c5aba1295dcecd39facc5f89ca7f3bb390b4eea61473b21f532c716aeaf485a4646d0b9db444fd6642c2eece97a7b3b5e90bae93b68e044e53d9d93b8593991a37771762ed539da1642ebb6d)) (k 7 13 0x2549d1b691af59114e4a97b9512ac893a5697b6d12d2757ba12725d539caadb410faa6a369c9392757a96adb610b329d7a4e98a56e045693a628d5c0a84192a6a82aac0eae5d4d18d8a6a8f1b2cd613549d9f8bb32458ac2d5998599464ecfc59c5cd1968b12831b1665098b6117b539ca942f4b3a9a462f4a7314ad8186745c8dcb54a91))))))))
(br 133
(br 102 (k 5 10 0xcf999be5d9064dcaca98e71736c17f8f2dcdb94a9ad1) (br 107 (k 5 9 0x5742f6924fa568ba3c34e2e95a934515d526665267655d5f34e568bca469a2f1b) (br 137 (k 6 15 0xb78d5bfacd5fa583547357e96b325f0ebd85855e4babeb3166a3ab8c56fd4c6a8d528a6aaf55d4b5674916751e66bd857accbd17a8b67d7f26c971fd5fab9bf2b1be69b6c4e652d1) (k 8 15 0x1412ba8ba8d4b2c415b17a0a926aa9a94d1457db4149529aaaeab47d5f54da2d6451a66505495998a4dda229699acd4917e96b455d1925dc5d2b578a4acd2b4dcec45cdbbb9172ce762b353524aea52d145e9e1a2a51a36d5f52d2a9171a6db2f8db122b328294b44d23446d1ab2d284c5398ae9aabd6154945cdb3e8bd11bb28a258955a0ab26aa950e2dea597b531674927caeb449cc5d5e28ca99495794bc3976b336d3731))))
(br 105
(k 8 14 0x149504aecbc951b7291aa94ad6bd40d1b14da0a9215a96d048daa71751e6251d39b694745c568a1ae97aa4d16b2524a5a6731a7a94a0ac29ca9245da5989314e6da263534ad172f6b25ad6d4cca9aba9fd6c47d2e9eaf1174ad2a325412858a4bc9ccc54568b0cae961959a21a262af4ad948a15e5692b361345319785697a9ec0cd125349a0c4c17a68d1d178d91b314e6207413251e29a608bb46d5ab1192b5314248ae47af652d7)
(br 98
(br 160 (k 5 11 0x24c732ec45cd18da7ec309c8e6acd4cb3529269893f43d86db10f5991b6d9a313) (k 7 15 0x5548ba569154c326066aaa68ba846a95ac10f2164715a89fa2f9157522a98af5346d2b4baaaacd64542264bd689832915d36d5345d023697b7911b14f2c922aeca7026557d534c935542264bd68da4a786af059907a96af6b3610b69b4d12fa2eabeb6d74ad3365246d4a2535d648afa3cafca51b5e95d45cbd6acc4949474a57a648bd295a339))
(br 91 (k 8 14 0x4fd4911b5ea8a9bcec5ecc4b4ac2a4ac498afac90b1284c1596762f4b398ad2b0b544ce566d9031b681c6d2b9d857a9f3ba9d64524cba84a4ac4d19dd34369024f9b66891336d5d344af568ad1f599204b797ed166898ab4a7284b36a81e6267d2449b262b32bc3346b4da665d96689b5c98ab46b95ed15eca481a7e599b6604c15e96f688c1286f22f4d1b4959b086497ad2c0d1398cbc166a52fdb64296a40cb336d5a2b52d688d72268da07891132bf12893448da066d9a3c15e86b95e68af49ba36ad3574a36cbb30c344d75eb1a2f48f3555a9ec0f2f41) (br 182 (k 6 14 0xcd44ca52b448afa52a9ad1226d70c8ca522614810cf569aa5aa9a3e90266ca5624a6c236c9fb335330c36ea6aec4d1b2faac95952993039892951e729b) (br 77 (br 196 (k 6 12 0x12f4a45e9aa97b02b4a7294a44516b2566a6a6ad21495ec6d6f4dd539c8a2b6c8124d7d94a5eb112daca53611395fc7d6353d4b6764b51b8994da29af41) (br 203 (k 6 10 0x5eca735cbb30d5d0bf23e7697889afcd7afc0c2eb3b2769bd7e069f14544d31569865fa1edb15a509af2b) (br 210 (k 6 12 0x44cc32a6b3c6c6f946a5a1edb16f4e70e2b264af53d334adba8ad8dc0c2f58d94a9b2b1815bd1b54eb2bea9a54e8eb09599c955674a12ce537b) (br 217 (k 6 11 0x1035251b2773f4ac21ebd4f682b2afb531b6564db669593257abeca4a9a7e4a6572f51c595aa3558146eb29c85699ab1244a19491f4a6a654cc34ae8e25b5997ac37b) (k 7 15 0x4f60651aa73b51451f02b0b35131b7311862b264cee068995995acc4f8da4296a29a36a94d559a842ce2695a0644ccd1c4a2cc5b6ad1b69f93e95a9c4ee0695b5c649665e9aa568beb4359534ace452f11b54d4dacda53917aa695a66ca562252a6a8e95c6d994ff02226b327ca9a9a97c0d4229f2935ec37b))))) (k 5 7 0x9d9ae95aed132b2898d79f856a57138dc0c20ca3538b589895264a721d7edb))))))))
(br 138
(br 172
(br 98
(br 137 (k 6 10 0x4c5292626185792e6fcc52f59d4c5768e5ee765ee5f2b12b6f8a2cbd314a52b699475dd418db6c9ea7299a62a99394acc9978bd5765303) (br 182 (br 96 (k 3 3 0x294af206d7) (br 176 (k 5 7 0x712442358640d9a4a4796ba0459922268e266a5aa9) (br 64 (k 2 2 0x1ab71) (k 6 15 0xd511b4a4d5548d52fcc59906aa52a998e141222fb56635d1752466295263a112a211292666251091236626b99a1aa3ecc4d7334da712521c5ab71)))) (br 173 (k 6 12 0x959a6859b68189ea5a81334cb6111f4ad864f6762656166d4c958cb4519161896b0d038ba8285c6c57b54be94753d4d54ec2306ab29) (k 8 15 0xd3186db5749f27666a5e94a63031a64b94a5693f17252bd15a5e88bb4d0b29f7f57836a3481324bd6b99a7130260a8219a770e2609428d54ec2244a1307521935322ea0c6cae99b299888bcc4bea9eb0ca541c292b20495d1498a168ba831b22eaea9f29bf9813054121694a8246d29bfaa7611224ad4260ea4c6aba66e142f63627d1e574cd94cc45ee373de3846b82a0d8457663531a542cbd98c6c336632920454d1b9889b53d6194e149593e648a0c6d773dd18999b685a0639d84a6a834546c26e36c908db093642ca7229523614a8f1225eb545e9231b4a6621cd030e69ccc54f4d94112a4097aa5a28bb46cd34ac1b1cd4f5784093194a3639aec1ce36a9a52c929a46a458612aa54a4992a59aa7))))
(br 86
(br 106 (k 7 15 0x4cd2b15f9dc7d2d5045d8b346d13afb4a2bca5698a4acca936e173129696a83b525a34da52926dc2e63a90b34b5beaea9ea094e14ad313baeb4a66d7ca79bf0b98e44a09225099a8f851ebe69a17ad574cd98e1464441604a19da5aa086dc2c69cbd4198de419a50decd357c61b8b0258889d7ca3b4e622f4a9a0cf48999a2256527e62527421c72227d2d208a936d222cc9f525636d) (k 8 14 0x21749216ada968f99adb0d7859b7172662ddb64e52b8589b6999b5309b42cd3a9e2c45d1fc3abe19127da94aa948d2a4bdaa93b45d1fa4d1449946262ada930b5ec66d7c35caf4ab4e2e272a2c2cb734db645e5632445e6248a642675a9ed055228d1734d5f2bf315ec6c35ccd6489f45ca95094f35caf3365a34ca7b0f0b09faea9f5f9897357d2dda8d35eca4c2f5219ab124466a8469a16caabf31c88af1f4a12be85a36d72164fd4753ebf31c288d34e4fb22b2cc46572264a637105d534da4c52ab112ac1b685eb7c54aa65e90b3353eab29))
(br 80
(br 102 (k 5 7 0x28d03097c0c9f5fa6c6195e408c326d926aaa50b) (br 106 (k 5 10 0x4f9f48d534276a3caca9898b35295f3d17d89d8403ab327ca9ae895d7e7b31) (br 70 (k 5 8 0x772050b45c9f1296b895b5ebe11e8db5ef62bd5245d2b85a54afa16bf) (br 82 (k 5 15 0x818ba064589ed848554c1d59b1a2e8dad326c818d359add0b085c6daea29674d1539ea635d) (k 4 11 0x2c499324459ea9a368732ba813eb4ca6c2ca9)))))
(br 152
(k 8 15 0x42e36994a45793e265524d91b13e8f85a545793ed50d5afaf430d1e6a8c336e522524aa6469304b1324a52265d93e44db63eb56da22ea0c6c5e99b292568d8e649a26d5af81829e9245f6497687a5454b55a6a72928ba166c539a990b36260d4d2a10b47a9458db52db0a524b53d2bc528a4cb46d4da24aea7ab69f5aa1368f12947b4d5f3557ab304ac6d6212a22ac6c22171b5854a57d7a2da8d574bd33652d7)
(br 74 (br 158 (k 6 9 0x28b5f0e25299262682a90fa47a3ed32a6a2a36a0a6c506c21531751d418d8853068ad72a658432a8ed3a28af4795351552b3) (br 176 (k 6 11 0xcd45d41122c312daac4c45d0b4fc99986a7ca45e99b9114a5e94f94cb541a4b5c5ed41aaa9c2532daaadaa68a9b4d4523d7ab3) (br 182 (k 5 8 0x899af1b08d2feab534a49fa925f4a55363694dc494e4435d1ac1) (br 194 (k 4 7 0x46ebe69af4a0df55d312cd) (br 200 (k 5 8 0x17aaa99aa6d1469abe85936a0847b0caf3354f1b061ac69a2e90b29) (k 7 15 0x99a527d1b52d2828f8b16845d604911a685b054d949710c16bcb4bd162c0d34cd15269a9e36a995d3368b490bd8995e2933345dae1b626cd35ed54a49332d3348da8b4db88bd4895534f022349142caf609c40e371244c15044d91a549a6a78da245f4bdd89490e2d342ee22954d2c52235cb342d83a9)))))) (br 56 (k 5 9 0x2648154d612f4d505da06a766897992bd51e260d53ea9d373d0a3c4caf9eaccd7) (k 8 15 0x26d7aa6ada5fc6c5ea9ab6d844cd7b532c260a34b0b348994a66b5461961668af2dc2ecc35b8aaa5052a06c258a3457b54cd53836a95a630d490faa764497d843554eb114b414d8a0d847322ea0c6cb0a934511753547b09621486a8d282a293426b35ae1367d2bc4083a2e8d31e52d504fa549134d94126a946a93644da6bd59cf41b68b8fe469f4449452c5a685acc59a6d4a2c244a95ae5f94723541226609224d97e66a25aa65)))))))
(br 151
(br 140 (k 7 13 0x1135bc6ba27294dd3116b62ec6bd986204912c4c12b453abab3878c356ccd9993130da75314f33531a996629ebdca56b8995328d7b59d139d93b9bb4461aa6669299d9766a9a73f0aa91e9baa763618d34fe62283291cc8f355379d8a0986b32b4d11aa9b8ea94acebdb4e26db) (br 152 (k 8 14 0x12935426e7d66cbf19260b14a981ade4ae9797117a2aa69b85ce8aa9a6f7116295346ca22f3727f656493b4dd532bb5532a68d1e5209b59cad1754c22d7da58cd5da1edb44dab6d1ab3567e27edba98a2ac22cdaaa9a7edba589fa96d530c2ce7f2954e5627b0f89d7c137716d9ae688af9f8b5ab42f6d6c94e42b5394d8fa39986db0bd6495b4ba994554d372ec3991e9497a9b21c4d976c381903155b8b32b3abadb3459b899536645c5625ed142f5365794551e26d52a6a3ca656d3) (br 148 (br 176 (k 6 15 0x17d4b54d1028d2f54161b1440ca34cd9ad119a69a846697b8116d2dcd361abcada56346dad705ab2347505a2335431315b999774f) (k 7 13 0x14f56e54915354513631481d1468b371244d45336be514cd2bd6f4ccd7cba9e5154f69d54aea9e14fc88aaabcd738dc48ba9e4aac4c15682fac8f0503813220b3392149940dc4899ae713058a28cd324cdb12ac312a66a04991226199ba319a5a8ea4096430d9ab10c561a15a36d)) (br 160 (k 7 12 0x34c7340c508d368abf1309fa2f5b998d189b5c81d3c554c534591ae8d1226c55ea9a17b555e55b4514b5fe8a56d4b6bdbc34ec636e2644d4f13d346bec1a9f3b81adf3714f44d8a5682b54781c4caf53e7ad5) (k 7 15 0x12d5b97d4b5a6d12b42d4719ea5a668a11b52d3373ac8ada5686695ab725a56b4da254ac427b53be8d131444e7ac895a68dc68a30ccd35d8144d45b097d44ccd5151753e6e33a56aaad1b2af454d454dd1e142c539d3453e6e2e2c5334ad4f6a6c9)))))
(br 148
(br 102
(br 104 (k 7 13 0x4794e409224cadcdf35c264a75b8e640afc2de2640e7640e6626457a7eafadc5bc6636a31475498a12e7531487aa4915b8b740b0c132af27cd72aabfc78a3be8831cd371069bccd132aa9c93ea35bc2c8c9525a95a23c7f25b0f25d3f28d6e264952454e28c912a519315864ec5f157419476321d3edb) (br 98 (k 5 14 0xc8a442cdc51911a4a96d51d331b65f4dc956057735d02a7d848195295a2ea10951153331) (k 7 15 0x1472a46f36c30d4ea7adc6fa9e9b42c1f5224ce626f8aaac4a99b7312454f1913642d3212cdbb091729d2226d0295064902c35493640ca98ca168ba84989192ecb742e66a7a2ed71321b5992a4a216e75174d53095529254a62d5262a4a5a9948826d0b54db64f8db22e0651b7c994cd4f45d621929b2a50b46542ad)))
(br 137
(br 86 (br 167 (k 5 10 0xa11f462af69da1622cc142d3ba4abab30c93049159a54a3992bd28ed1) (br 156 (k 4 7 0x5170ad10d1ab868e1d69a2a8f6d15236adb55) (br 90 (k 5 10 0x2ba18a69c0cdb28cc459a066d92a710db2ce924ab04a104a974ca21c92124ead1) (br 46 (br 87 (k 4 5 0xbd3232b0b751ccad12bbb9) (k 7 15 0xb2a6260d746ad04993440e8ee599b62fcb336cc52c9412caaec64c54b57a16e62d047128552689f4999be539a210d772c45916e96af4d13e92c23296af4a9344fa551b64b96e679a65f2f6c89a456d1b498b36d99287266a3a8a23749a094763ebad7)) (k 6 10 0x136b7266c911a859a61fd0b26c0a4cd41574b30e248af457b456e42c9b2dcd3345b626cd72bd9365))))) (br 94 (k 7 14 0x26c8d42cd3303611476bd2241945aa99221e30485489f451aa667a54526666f9c5665544dc3cc9539af191aa23cd5216b32d49b3e89a4ccdf26ce2174b54a89519287c654e16a716bcc4c8882c08e254d5da099198b144c9912d5494668a34b52504232a298b41409f45b9b72d48941465652d662d1) (k 7 15 0xd72ed7531514a11c45a94768a9e1226ba56a39b65daea5459a32aeb5498931ca9aa1412853187a566b976bac50a325c5ba4da25096517b53c293aacb6d1539d0ea58e352a4c5196a84ce5460a8298974d5629f4216d11664da16953eae2256ba1a253a55b61b64c9f46b9335d62df46a4db1aed14a89da6ea0b6d8a6acb428a953542454eae96a60942c5818b52a430d4e95574a112a4098250b16568d)))
(br 109 (k 7 15 0x254c5132599a26a98abd0b72c46523cd52eab4282c9244b72f55a5397e506aa37e3257541628c5354264a76496e6293e1856aad3225396abd98a6c5e932629aa5690b4ac2d5495757b3b4da9b450539f491605458c8a926cbf2cd2a2f66213239a72916a4a6e558132abea9b6d17aaeadaa6d1531628a6b156ac3) (br 97 (k 6 12 0x1315f9631934418251952d726cb3c185991c8c91a73594b6deeea193192569b192a95fa5459942b510a4b54d14e57a2e4aa349912298af57ec5) (br 107 (br 81 (k 5 7 0xd34644ad352d1a24aa327d16d57cd34aa344696245d92c7926ad) (br 95 (k 6 12 0x1437d2044fadc5692a93459414d9070318a409175048cccd26a3aec5da2ea3a6695acc1265ba2e662fb334ed764ce370b) (br 88 (k 5 9 0x4b499a9e8b9a2ad0d1569f44aa9e8d29ebe94fa3af4508b75d936b5) (br 74 (k 7 15 0x277a727d6526c6490bbb8d32bd1b27cb33796d15b312c981b09376710b34eee2c937bb08b344b5bb8579525ab4cb3379312c937ad0bbbb8bb34c5794254a4ec22d4b24de7c38b3aa6981b08ba4784150491568b6ac33326d41ba9a39116651d762cd2653d3783) (k 4 7 0xa131462a058f2b48db2493))))) (k 8 15 0xc9ae8faa3a548d1666898abd09f2f57e5094ed50b10b4d549859afd6e40e8ead0b6b24b7569495097d37ca78c8c8a8250afc95628be97553e1c81842b25475e8da3eafb4128e64afadf206aba6e2f4b34de16a99a659cb795d76629b292a986fc2d6354e625766669d3c506ce14726eda26e92bfd9c26d26bea1e6208f53c9b56b3a6a8e643cc723450b15d93f8daa634da52de56306bf2c495a7f756461617a95a6cbb17a2b53ea306f26d7e51d2a51ace761764d946345172172bc8afcb71195d9661369521cb169d9e8a15b0b34c42c8b4eda2b117669d9e9eaf))))))
(br 160
(br 107
(k 7 14 0x12a898add8d135ea7b3347c9d898a9f0b45d034ed2aad94b40d0b206916558153d314ee9240e268f0bd4b53db1b0298a764f94b30ca331ed3615a24c53b8190b314d38b8c54c67f1b069ccd3f46d1f4ed2a2c54b59eb646efe2b4bd5762745)
(br 137
(br 150 (k 4 7 0x87d2531216afb442ce9262b54db1a26d98b1b) (br 141 (br 158 (k 4 5 0x54c5faf250d249ba8f03) (k 7 15 0xb554cdb345394cc2be32448a3524db34d5a4a9034d91957cb7539a262af44c4d13157bcd12a6889cc642e96b5f34d5a62eb49d9a26d8ad34e06a98c534e622f4c554cdb9ce34232a3b44b7a987d6d83ec658934e077d)) (k 7 13 0x10337cb8d5ca38dfb59b7635143a906878915550fae8db40c6f9a681cdc1754a58d155a1bea5a07539e86fa073708fb1a06aba965ad4c9ba06ab8b5a9a97455e851da6db525ab310ab95eb1d4c6dd85375e847d4d3756ce46aa6e2fca7514458a385cdcd55e8d317aae95b452173768851daa9ba8b192a60733)))
(br 97
(k 7 14 0x10318b45ab65dccca9c5c2a4c55ea9a9ec6c166aac64c55ea9b392b68dcb4b59365ae6e6d85eb6d3da98be8eabd4b53d8dcc45761e51a7e5255b999199ca620d15ad7a52c649b57cb722ec58d85ec64c52de6f3b13757d398195f9dd3c23254afcb34c4d11b6c55e8c5a691740c9ba3e98b6cfb45)
(br 152
(br 87
(k 5 7 0x8da6ca32668c936b311b47917399aad317e524a5d4d17478a5a94c92c4ca2975d4b4b5314e70b)
(br 72
(k 6 11 0x60b24993147d1b61fcc52dd4a4dd5346d4558ab499ac2316372d0d19b98a255375fec236d03a9885abe3f98a951b681a7737169375fe8a36cb716ead344c58daf4a98a72f696998bd31636d5)
(br 67 (k 6 12 0x2173709f9f97a81c6c8f14b6da3669b544eca336cbb46e324d9522cd0f284d1698a725537628a9d25915fcba9b658cde16a5) (br 62 (k 6 12 0xad2dc85314b52362fd1ebd236d518262a925386098a9517c69a9ca9d251e29241ab4a73163629e8a4f55d525aa36ca31466ddf4bd13b6dd766ea5) (br 57 (k 5 10 0x324bb6350f2e946a50c12d6a6b0a366a97e2559129d8b3d16146c9b29d4a629ab2d) (br 52 (k 6 10 0x14f5849b15a5398a4dc6c4aafe26d4f5317f5697b450d12559d528db2c57a2e8b1254dabe90336ebb37) (br 47 (k 5 8 0x5e9625fcdc5297b450db52c99cb54abe8a59ec6cd5) (br 42 (br 158 (k 4 6 0x13b5849b22f1b1626522ed5) (k 6 15 0x2c47523c2c4db9b917a2ade27d65226363479a2dcc5c6a9436d1e1b7374d8a5a9636bd0a4c6d451468f5697446d6f54d4a5e895479b42b4bfceb546294e4d9ab7d1368dac22b4bf315ab2d)) (k 7 13 0x46cc5354538a731636478db2c66e36d3d6ad8c4b4a9316369b9ab3b13785a074f10b9b853a92bd4fd038d8a5b6cd346daa2f4d50a4bf28456cdd1e9b276678a23a8b7dd4db52c6da975d5286daa6a5a94dabe91b5865a9e88c94e62c6c9b5144aa32629368f5e8c517e9ec65aa4b)))))))))
(br 162 (k 5 10 0x4dca9c6c2328bcdc9fc7ca9a2f396d91f2b733b3961a5a9442d534ed7ea58adcceceaf) (br 157 (br 87 (k 5 11 0x526369bc2cd513f8da5a9b08ce8d973554b3150b99a6eb32328da6ebb) (br 72 (k 5 11 0x1a25b98a8da948d9a2bd11752ab55d4b4a6a2eaecdcd5) (k 6 15 0x1392c66faaf3717a2b4433e8d262c6d2d2724f4c58da5b9514e3150b99a2e1bedb8f955255792073d28467345172a4c58da5a142b72a45995b19315aa174c537d175766ea5))) (k 4 8 0x519630b2eb1959d3d52d2d)))))))
(br 139
(br 152 (br 178 (k 6 10 0x2b44aac2b1264d52569fa9ea99aad32f4a9a77970a534e3695d7cbe9b62b4a12ea6daccd752869ab4a12cdab0b) (br 190 (k 4 5 0x2bf1b1ae8f2a68db249e9b65f99ad5) (k 6 15 0x4e59d2b54555d6154c8daa75f27a968de569b6d31b70b1622be6faaf2b4ed1b2ed8f9e97e245b666b5453d5f54e6e57cd34f6362bf3d236872fcdb244cd6a866a5b71d0b24bd))) (k 8 15 0x644295a24898b6d4f48d09be446dad52d615a2508a7dc5852a67ab12fabd27a2b6dac91a36525a354bd0ad2cca1346ca27ad35b450a34a9b8a968a14ad0b0268db50b9d86497aa934d860d16daa4b6a359a08db6a1669c6c6995285b125eabf456bd2435c61b4d0b181a6db69253c69adb499e8b130cb533466ce57d594812f5a36911a5096d9ea5a08da4db52db2afa53d2d5f57a53d37a68afb133d225ab61))
(br 133
(br 152 (br 106 (k 6 10 0x89af52b06f23c46536df6d8468c3914657a44cdb33552ad284a396e51cb75e9136dafc6d858cfc8f22c732ed362fc5d906875794b4ce26b3) (br 94 (br 141 (k 4 7 0x9b35c35ed66ddc4c932236e939517e4d9af65) (k 6 15 0x2fd6ea39b7711a65ab245d9a7652a6c5a6e2b4d72fe8ab085799e8b35c9b44cdf322a49ae4da274717eb736ee244d4b64549ca8992d4df648b321d6736ca526cc535c9bb46fa8f)) (k 6 12 0x2ba958bb2d4cd4eccfd08d14c8d12888f4dd1b64d9454d7d479495753f36e6e36e377107d2c28dcb48d26e8dab428da26bb36e2b1))) (k 8 15 0x2f56db8a9a60b15552849691353e6e4ecd78db44b8a9aa9a5644d3f6a8c0abab694aa6cce6e4de765c4d52e2a1a28b8d15ae294a13449db5e365b4b69a71b1ab1396d245fa36959378994d46dae96835efabd1a250a8b659cd842ccd74ec3256696ccca6a5b6ba4817f134eca517e58b5e93332a6999aa9da6f4f5e8a2ccd4f9f8beaf5713254d4fd2dae866af5be335b62f44dd7b1335c5ea5a9bb34aaa942369ba96762771b4dd9a6bd342f55d4b6266bd95a319))
(br 166
(br 140 (k 7 14 0xd159cdb5ad3db18d16ba8b1b1459ba7f0323e15ea711f5554e37d5a6bac4da971168e6324bdc8a448192a54a845195e619b64886194f3f2bd1f33d4ad18d88db6cadad2abc0cd7d25539b9672ce6d94ad16468a53ca79f44d95edf20661285ab3b) (br 176 (k 3 4 0x4acd54dd4f) (k 7 15 0xa29876d8da6ed14f499862db63646ea73b096abf638daee6aa6ea78cbaef3347cb68952b562d0858b3722c08ad4897b5097b6256d68c6c4cd1fb8b025996250b545b56b5ce37379d8c498934676c094768581346da69c6daf49)))
(br 169
(br 106 (k 6 11 0xb33051219252dc4b1568b3595433b22655d3f574df6d8db4cc589b6d344e8f3116d2db4734e62a2abb690d344e636111398a369ba6636d4f40c295668dcce7719) (br 100 (k 6 13 0x53d3330e76b2c649cb156d5a41b73b306333d574b1a26a78952cca111e29636ad9d9132da2871b3b53ecb491b62fa9cd8c792bcc13991957cc58da6e5b519b289b1323a97adb4ae8f31) (br 94 (k 7 13 0x13744c8fa674f514aa8b7468d15a840d55854f5658cad2113ca8db30ecaa299b194cd1b636733b2369b8609a2226c0ced033947c6295568c6d378cad24e6c37d11baf98a3453323e32466ca9b89bc668f31) (br 190 (k 5 9 0x13146487a7233cecb886d8994da974798ad213fb8cc6c22765496a7d2346d93650b3672b1) (k 7 15 0x1314e4aec648da662de629c8ad8ccec8c96d4f48caf76b37d336c4add3ee23356d4f72a05ba949b568ad6691b4df1b49293452333d5a42dd5a609b7310b32dcdb56931c6ce676b12924f539344ad58ad2b093b5963389)))))
(br 175
(br 106 (k 6 13 0x539433b0b1dc4c14fe772b27669c7d2d0a76d8db8993f55e566fa9e073192634dee2bea376344c51e56a4a7e60ace77312636109fd8cb39d93b8d9472cd0f898df46e0719) (br 100 (k 5 8 0x13b4b692b48a4ced3f98a733709fceeaa9b856cee9214e5095a62cee724fe631b) (k 8 15 0x4e495a2698cdd8b13798d85452c689c6ca4949576620ad6da7e819a2b18d91b5a71659519a2cecb093147d03a288f98b394ac58cb6361494e52d4c5631b9de5498ac2525815a5714e5452dea2a374758a6446d6958ac217f1b5bd612369ca5b658ce242369fcc562b093f40c81abb658cdf49888ca63379d8988c6d25655a5454b4c3cc539b8cee365156f13b4b52ba4ad2a293b9cac29898b1bca94544c345693163646e733bc484ee6eada2696c651f2769bae2b2a7296ad31b5849dcc6fabd)))
(br 178 (br 157 (k 6 13 0x40c8d8ad2856e35d1bb6a664ddad186a7e34b8db63349133a4b455d1b623217edb40edb1ba4d546dcb45b66e1b65bdb63646cd58ccc48c8815e57a2aa5ba62bd2db3f15adb8dafb39) (k 6 15 0x2da6bacf494fd612842f68db4e9268ccd5d5155511b40e26b6cad2d28a6ab2a6786aa646333da63557b3117b99ab68da724cd314de065152d5c6ba44d5b689392e3314b5b719)) (br 106 (br 152 (br 190 (k 4 5 0x5acdf4ec52d4f9dcfd5d) (br 157 (k 6 15 0x26cad6d89b225ad549870a536cc94d963712dc4dee5ad305676d0b8b6ca94fedac51be95a93a529f19) (k 5 8 0x2da62cad4b162d30d35ae571311360c752f519b59bedb))) (br 176 (k 2 2 0x29f49) (k 7 15 0x28b339da6f03113a3a8adb0c19d9136dcb45697e509378991f4b69e18dbddc47f0ad246e2509828d694b896250aa417f7947d672ccc9b8db45c5665697a66b1b1905a6f68cdc4c19eabbc5171604b1569424ce33ad0b364491305122ce322c49156e267749))) (k 8 15 0x8dced3327b3f4dd2d11b9da3e686d75557440e8a52d478da6f395e46067246562233819eda436d3f9cd8428b034fe8f3126253942689134c5194a93114f1927298a32d12859a19b372271b263455685f9a31b14e68b3446ec640d1ed72564ce731353cb0a7b451378ccc57a5856d3144dd615bec689a9f492da2b4b56997b314c87d236a2ab4cd4b481a5668b3c4666eccb1646636a29446b99a4ad3989a9ea299746662bd528112bdaaac6b4c6c8dcf48c9195ecc4b6a9739179b1a9eb4a964f468942cd254ad13f5b969bd84d9c5c51b6ad4e632bd17acd8ce54a96374909e99ac6decaae2468db69262d16777110356d4b57489b6d2b10352662526333b08ccee92b4a73899b8d0ae2b3a7e61ced3d4cd2d13fa3ce48998630dae0a95f9ae50b35a1233951aebd14aad4f677492aaaba7ea4cc636c9))))))))))))
(br 106
(br 150
(k 7 13 0x14eb320c2e4cd9d926a3a5f3350c999bf0b25ed30d344c9b2fd1618d9daed1b28aa78b39da633f53850c73a3cc54f13627ec63989b59cecb8a171313e4b94ecd27666cfdbedb0b9073999bf0b57d2f899474cd134a59a31329a2d244ed0b59852972ad698d36d9132bccd6493b276b913b52cc54f27698ab669a16a7abccd5d9331766facd3f17)
(br 162
(k 7 13 0x1270b5cc85aab432cd3b1764a4cd4faaa19a85ced295067e506ce3368e2ccb917b0b51ccda98d317a66aecad0bd3357656a7e2f33216999a6266475ec5d27e7e2a6925ad7909f5c92689b7c2e6a689d05b71b05d96669c5ca7d1c9fb1ec2a8f419b856ae49b33646314b32e4b1544899734122717948b0d5489d1e6703)
(br 166 (k 6 13 0xaf4ec054dc563a0ae4cd6d8df5057a2a66fcee7e2c6b3aa6a8b6e631b28636e769886fb6d9b0f16da09be544c5528b699e5fb7d1753d9b03) (br 178 (k 6 12 0x37e7a5b8e652972db5242cd1b9d9724f6928bccd5128e2ccb7314adaa89ed054f4d8c55454a5c4c12c6a3d05815cc0c598a56d89ecce070f) (br 182 (k 6 14 0x13b492f676a799a499a689885cecbf4c4cd44eab330cda4a7e13b4a54e6fb35136d84daf4db5f9731b0cd2e67e59a26294cd2e5b70f09daccb72a6aa569414da9e529514a5612c59a2cf3b3357303) (br 186 (k 7 13 0x1673b44e7a66a7e27a66cec59c8d294f93b2e4cda9971334d344e2f330a8942cd276b94c4a0c4db62673b4f67f1b0df4cd7252ac648d2929f6366933899234a494b36ab0309dd4d662b4a529eb9335b6335534a6070f) (br 190 (k 6 13 0xb3a5ea790b66cfc335138da1edb22666d2499a9e66a470327e59a9281d44302a08d31b9da4697e345c94a66a26ab9632149d336662cc97b6d038784edb681aa6a3b34a52bd131b6b4aa3318da7f3d) (br 194 (k 6 11 0x2064293a282b8a148de3572579373d2665c5776267acd1418da665053387c4c1b71b43d3f9e99b31) (br 198 (k 5 8 0x13722f296696b45d4f5cc0c81c3c6689b538cda4a8257853ced731b292bdace4a60687a2f13) (k 7 15 0xa544f5a2ff3f9893aad12f5787d1a62621662bd0a8ced294c53f8da66879234a606cd2522628999b71324a4d8c81d5666ab86da9313294af37ac4ae44cee291a52c8962cd13650579555b6abcc6362cc5c99a8db6d038788dcc54f9f9334fd2f45c2e4cd6060653a7ea7a2f2917243e269893bad13b89b484d95f3b0859dae440d339da5f63236cd4c481a2e4ed7257d06a33d))))))))))
(br 102
(br 162
(br 148 (k 7 13 0xcaaba511044a9854929a42a448d92e61a06d115d3469ac48d15750a45d9124a3481a268ba166d9742b54d31552254ad1142e95aa957456e0522208c227f1b40d1315a29d8a4b56edb122a3b0da2690ca2768da8c8b0ca53b6caab0da23469217552b11222aa338ea4fb445ca44b1428921b6d14c4b1a6b12bd) (br 166 (k 7 15 0x8d2e44698471285512a648e0646e7e96a73a12068b9b613a591c50a2758a1654a29552294913a939286ba48d03272c31d5a25114a1d4d125471c8b4250ac38912381882308e2d090330da229471b09a456ada29cb9c291748c6b94f03272c3688d126ca754ac436d0368936585315f9ae36d0b26d72bd) (k 5 9 0x9c93ea7214d719d428b99cb442290ae288be24d74e5a271604d0b3a42d6331)))
(br 158
(k 6 14 0xb88c2989ae5097236cb8b2b0345d6285254989621628f46d5a6ba94548bb8b852a9db6c92aa46c8da1e9cd34b9988852e562bd262588bd2c52daaca49f8b9b8b2246cb9988a1948d2c5)
(br 170
(k 6 12 0x51cb8a931b27436cd1568925eac32915b59c98d4c9da5ab8adb498d949ab8bd292a9b45319ca1e28f2950e0618d586769cc6e7f4d)
(br 98
(k 6 11 0x2c246a2e56a44d12c6a790f46e626891b26e94c0c5cac6a7cfd171b6d1468db42cc32e90b2ecd34d11e27ea74dd5b8d93aa5)
(br 174
(k 6 10 0x3245c975654b942975648c95dd314a9855e881a3c40da29d52d3435d3181a1e58499a1689a565b29)
(br 148
(k 5 9 0x206a49d48dcfd0f1a28baee98a7e87a9e951868b8bd325615445eb452b2d)
(br 186 (k 7 13 0x45c8ba92c922e6d903cc89da6e98c6d3940da235c54ae46d98681b44688fa5ce14a4a2e68aaead3a88bab4d72159227cbb43c98aa256b252a4ec2554e6b98668c6c87a068f1cc9d52d346849cd45312368194ab13269b6d) (br 82 (br 166 (br 202 (k 4 6 0x40c4492a4d8d1569af1b) (k 6 15 0x28f1b4fd0316dc283a831ac03b1b1cc9dc2931696dadaa9c4de068f11f68a548912a9b047e149553a8442da2a7a2e47b5cad)) (k 4 7 0x9d93a2eb44ad624344bd42e3795)) (br 166 (br 74 (k 6 12 0x96e8496e24b7aae87a7ea8dc45caa2689d48faa29ba5a692a32309dc6d2d4bd233493f4b713952a2989b15093f4b72a56b24879952b593a5) (br 100 (k 1 1 0xd7) (k 6 15 0x344a11ccb90ae3993a51142a8a2e392765ca6eaba1e2e6729fb62d289f91d7f45d67a884fc6d514e47328dc41a25ccee3691a6ed88d12e6a29c9a42757e68972752729fa1eb1))) (k 3 4 0x1a271584ad))))))))))
(br 98
(br 150 (k 7 13 0x14f575136da2e913044c5b668a2e346528d0a695a91104d1949a4514b9ba98230cb95dd3bb0a0497aba8585d92f614e4ad5362e2c31751d4db88ad4e48dd357168a7ea51612b652b886968456dc54d988214c44920931124a22737114a5c97f55539a7a8b614094d5bcdf4e5a2bd053f7a899f5022893b35d1348aa246e62c9) (br 166 (k 6 14 0x54e0614b0354e362e6733106d2a4a2b899351236abaa28bd04237674a89ce84c89a23e95b891445d122699d468af5414a5b61a24aa345d26e754e5412066b8d19caf57f45) (br 170 (k 5 7 0x27ec9262bd2a68dd04aeaae4c4c181ca498931544c19494a36d674fe8345) (k 8 15 0x4e59515a59cdb9cb4444cad348f25c9a2428833112a6d95a4cc59da3395e8bea75ad36c59e72b0b5abd40d04ba87d2eb126085d5f53a6b45d5f475234d1568852b57b290c0df571408a22fb8120975675395c4fa98845eea648a29455b3126264dc4c0ae28122e6fb06525c58952897b2a9ddf5295e464a5220cc451091ce49cb32b4a1503715e89496b5be36ab9575ed4d674cd17a0cf49c8ba4e95a5853109bab68168b0298923395e8ad2f6520bd3462f3936d1ba094546c6d82c9833b57e064e62ea52066da346db2430d874cd179c90a98939b8af5419ed9499a1e4c4d76485c90a91dc5315e931204c11866bab6a7cfe5235c6dc3e820d1104d331122509a260a629cd941bedb44d679c8bf44e674120699ca68b5d))))
(br 94
(br 162
(br 160 (k 0 0 0x0) (br 158 (k 6 12 0x36cbb8ba8f394ed894a48b8b32ec42b5d0218d3edf71294b04154859ca525f4ad4a5827124630676c489db0b9194ac42ff1ba99b6c2972ae8b98b8b5c0d3f2d753a3a5331) (k 6 15 0x51d0b4ed79685172766fb45312442c4814b8db949be5db04a39a26093b589039506fab62e5d9b61b6972eef7651b65f9222c5175ed95c8e25612765997685a36698add9e874d)))
(br 166 (k 6 10 0x273855c4b8a73652e26bd5440d538daae87a73312aa81aaf4110f4e662a506dd84d1b28abcdd1b98b2a276aa276d15848dcc54b2d) (br 170 (k 6 13 0x56e67531655f50258a63394fc5392a5056b4d95e61ab6898b1505315f9af1b10f46cc1a09629d2628dca434636596c2195a95b6532d) (br 150 (k 7 12 0x5d9373b2e4b8c4c60cc45ca2651d0b98a9e060df6735753e2e22e60b7c974e5a25c4d130531aed94a78c48e29cd9572bea379510268840a766494ec1c2931372d1236c12728132561b28c14c4d1597424bd1746cb9ca88d94e56b0491c489dce4ad584b0cbee2a5) (br 82 (k 6 11 0x29ebc93b39272cc85ca6f39ae8ab711721aa14164ba4290f46d5a4091335ebb4110f55d3346cc9266aee26824115a87a724e6364e57331236819762ed4e4a93746d5ac1) (br 74 (k 6 8 0x15ac13628527e5ce355d0b9b493a43ebb651c54090f46d132b583a52e25c541d88bac48c344d8385) (k 7 15 0x305892e460b138113135cb936ce49ca7498a725cd744cd1ba0992b89334c5915c541206fa35d825c5179c99d5053143d5d604c118298ce6ca1534fee2949c4512da9897e569726bac481252c1e29713257d504c117365daa142c6ca15b65a089c9ae57d9583a5272ae933302d2c6c8dc3c4c6a65ca37392625cd76cb95)))))))
(k 7 13 0x515552269d845d1a9129a4688ad13068aaa8950dba2aab511843eb04eb290db9496668d9417349534d1a2847ae53144d2aaa895556e20a35cb6c6bb46cab10bb595724ee6e1c14ac5cd1a290b4ed375169a8da940dbb7a949547a528d93ac9)))))))
  · exact (br 102
(br 136
(br 129 (k 5 11 0xa7a4ab92d45caacbf22cd71ae56aa45f83ec944dad57264aec36dae50896c9572b1) (k 8 15 0x36cab196919b685a3f4b14ea891642d4b1932310b539634396aec4b516a597655abc56529489022b55229491649064a4bb33d36478ab952a72d5255c9965a442c94a5c551223e94b5d6254f6312264a845db2c9e99e85c7642d30a72d4bf0a7b1cb429ec68b859510b92fe430b5d885d8d4b5cd5365845c2d434acb5abb590b55aec642e3a92c85a73f0cf8e8b9ac8a7252c99697e1692d4912848bb1c2c21c75294ab53b4e7edf))
(br 144
(br 101
(k 6 14 0x1474a49fc2d2322a34d1b859291a691ad58728f6b5884c96ab9465776314714d294dd2fb1aa669a478b1768da4685e045a916aea4ad70b561e7e58d53a3885a64bd91a5f310fe539771d)
(br 95
(k 5 9 0x1f5255d8f44957655a072d2d485976978df91a071912318d43858e655a06a110b465255da06c9)
(br 107
(k 6 11 0x41afea497242e9e992324fe9e7d1775d17655846d628a977494dad48da063f92f8ca2c4fea697a0725)
(br 80 (k 6 10 0x55936cf10b67ca4db47c3e9a692ac441a3a488b519291a1eb1295a63d845ac494ad4bd6d8b12f556a7) (br 77 (br 92 (k 6 9 0x29c6f53c42efadf49448eb2a784890aa70de6da66c72d17653962c90bb85a5ea3a9e6fc6453976b5) (k 6 15 0x15e249328385a529191b36d23a389925e564fac41f6524ca451d08daed2a4f8d325db657b24244830ea48932c929eaf97b478591b20e3a94a5697a462572948da6a9)) (br 74 (k 5 11 0x6491646d6ea92447b26429e5104421648c238922bb2ac678fe2655d49576b9) (br 71 (k 4 7 0x2a54e67b4c8b286958b969aad03) (br 92 (br 75 (k 3 5 0x13243a52bb176ab) (k 6 15 0x1fc3f899a8a32bb2d4b140c4194ecf34caf08ca9f474a50b47532ab2a4b711f4a5a65d92d2d5563256e9111d559b6465769f)) (k 6 15 0x97a46bb2bcab0106a7d1d238ca528b266166d9594bd234a52b43da6b112d0a451694b25a929524ab6955132a445d96e2529169b248e9224188710e8322c649223895e97698f6a9)))))))))
(br 140 (br 135 (k 5 7 0x1694557932c699774f11b6989dd0cd35d996a714edf) (br 141 (k 6 10 0x324b5af3511320c254a9c9958b026357108b9da476ba8a626d1634d55348cd321669a47875389da16a9a476b4c829c999da6f515c53151ef357) (k 7 15 0x491b4b18c92c576b995655d69a9853cfcbb659b61935326e5d9930b284cb69c540b5916caa2e7f9fa3e5ad6955cdfa3d8c4c4499faa28fa6ed385855d761fd966dd8e762ec6dda4d355c98b7d4fa1cb49fa6e5f891ac29928445ac515b58a8a2a589b449a78cf455bf03))) (br 100 (k 7 15 0x11523b1b50c4896b3b48c8a89f8db6c8d9715854e5fa2abb0bf8a8bf5dc0c2922486117512255732d43c4d9be6996f03454d70bb2dd3ebf48896922ab972d32bd3f2ed0f24a56c0d62162818f6d34ec9b42cdb50ca42a454936509024ae5e8bc5487ca5a637cd352cb496b3f46e161be69c2c699af1546d0f6d857c2cb4d1ca19a70f46c69c54a1a6a8dafd7731) (br 92 (k 7 15 0x89125b49764caba2ecb56452250850b1b2558c0c2d5766f95e69a061888228685aecb1ae2d34fd034891753d632d11253976508b758c3c34cab858ab36cd317937d25859631be5dd0d2353e8e8bda4a5a56a1a2e28ebb32e4669d5c24b598593fa3ae2910a9918aba19a6b8ad65a4b4a11762ee1667ad46d16a50962918d8699b6659773d287472569dca61f31) (k 7 14 0x6654912d3fa24ab92d284c2990cb3faa4ab9242a4cabe9b434c549844b1de5a91196b8a862a62a69ad448d35286ae246d732ca15ac6c449322ad530f12d589566592d50d7615b0b2ed5e147b1cb5439f856ac4cb15a244ad589972d699352dcd3196a7956a92661e6f81365d852b5495aeb12560640ccb50ca4bf))))))
(br 111
(br 142
(br 144 (br 104 (k 4 6 0x2468db3d291063894e5cc2c0f4e253a6ec5) (br 100 (k 4 9 0xd336d4f3d24cbf314af9330b20729) (br 136 (k 5 11 0x314b515e4dacc36d0334e82c88da5aae433d0b5c97e790bb42d7262a045da1662a6e91) (br 92 (k 7 15 0x1fc9b34ca909ed0d3f46cb3aaf2b0c64ca9b23a895148ef224751b7aeca1aa2afd1c698ab34e3681a46cf207290972ada648cd3b4b224fd3d4a4f21574334d235ac2c42885148292142a2ccd31e894eec4f19e6de1cf2c5) (k 4 6 0x17f0ff371a6419262be46a70831a50357936b3))))) (k 7 15 0x172d11b687ca51113d51c9b42db627a7e5fa5229d9221667c6d03688d340e22b50b59890388a328508323ed32ccab95894d455da1821c9553a925cda55d1725696b5134616247692d4c93463648e1e2e4ad3452931606a9))
(br 152
(k 8 15 0x21e9fae45d97e0bf85ae425db6c909f5ccf4cf8d82edb6b93461eb523654d2b23264c6c8da234b439695445c99248c6d574a8b952c912a294a1e1ea905f90f692475728f0f28e28ea4da6166d10e5f99eb55c8b5888852d5a242cb56482cd729553d4b13db4aae5aa6c9eaaea58daaf11b45e7aa8a16a1a1d532d1762cd8a176a8d0d4b54db62a64194bb9a87470c3a6d9336e8618b87a99a72b14320c5296ad35c92229d52bb2a6244992a58a24742b2a7ac9858db1325493ebb1a632576af0dba3a1e649a42e4a12d72a2e69a679cc699f45d8bb67a94315b6499a6264bd5da4647210b526cad6da7a42d2b5f91b2cc8590edb688a9ae70b34e4246e3315)
(br 92
(br 177
(k 6 12 0xd11a63471ab492b48d41ab91118541248d14469e87cb55d0acd5cabaa48fa467f96a3687d4446ea29125a87a06b5)
(br 182
(k 5 12 0x11129618d889a2790c6b22482cd033cd654b2fcaa29f113450b2d0d1446b2a592aa9252b5)
(br 187 (k 6 14 0x48ca1a162ee47212174b2970f19f031415c5192a4d14a51196aba1770fa892d40d0f429034894752d5340c50575a3a3f435351148d0b24685ca64359) (br 192 (k 6 11 0x2238d5a50f25226d764fa1f212bea1d7487a148f9763ca82910a148d4466d8d5d95a87aa44fd0fa1ab6a9a464855185a074f) (br 197 (br 172 (k 6 15 0x10346ca996685a9691a3681aa42ae8e50d2340c7f948d33163e15357e832b5c54f5354343d476794785894d0d4b216a6a52d314795ad6a1a52b35dc845da7ab5a52324854657144529698b391a072d) (k 4 8 0x94a8f4356d4b48c9fc2d03)) (br 202 (br 90 (k 2 2 0x123112db) (k 7 15 0x30a53592f2466ca28e6d28652ea8a14671a233654a65a217732054725e9e19e9e94e62abc971367f2ac840be87afb21ac885a47214a4c37518d594a4d3c4bca643692524469f5d05dabc539769b53e4253c9e34d0f46d03438acc84a14452aa912a136c55e4858fe5dca46123e85976a4d3e4291)) (br 207 (k 6 12 0x296a4a6ea6895ace8e91a1694c84858c943da69188fa7b2b36d2359cb46299f0324651e1696a074f) (k 7 15 0xa1a4a57e8259d439fc848da472d0d39fa36aea065050b4a64225664a1ed340e5a871523245d9666dd1d4d444a1ca44a6870b908db252d32ce5a1fe069b236296a1aed2334d2909926d770b2568da4685b3c465235d966a790867c86061a36910ba5a7eb3c8491d5e5a2468daed0b29d22af0a3d0ca0d2c6d966679195da972342e42242bb286b5a96adb6cd3968c95fe7e51d354445ed35a3ab691b3e074f))))))))
(k 5 10 0x21692cfd47232b6a6b4352d15296adcb42cd0b12264aee432312162a2b03))))
(br 105
(br 142
(br 144 (br 100 (k 4 5 0xb557c95a07293145aa530b) (br 72 (k 4 8 0x81ca43ca52c50a132cc59fa4695a530b) (k 7 15 0x19e94aba61a0a547d136498fab514e2ec934394a16aa74d82957653d04b55c9960388eb51c6aba94d05a51958aa91762ed0b136b51f5724f46f22d8a7910e4a9165aae22a67a4998a29e3c96ab985a049e99e2e6162a58b110a79e93d628a5d3c9fa56b5576162d48b36d592de52a1))) (k 4 6 0xa1a06a925232606b552c545225a898ad5931b))
(br 152 (k 7 12 0x1b65899eb517645e568cd4436836d5d622e56a0dabb2b4b5548859b49ead59205aa2eb19f99f6c5bb1ae970b2b35148cb42ba45cf429e5729129539175154848db6b9324b15a88da473d286cf5465b0f19e33ea22e29115e67a365ad659faec2ed4e5aabb2b0a9574c69296a5c4a2c9858495928cb165f211b1605920a94d95ec928450ac56a16a5495ec9466d22a4bb216c990a1f15) (br 167 (br 82 (k 4 10 0xb9097a1cab33d4d5ca4685c849090a96a2b19) (k 7 15 0x14e8baa42ad532929694ab615b43a9c9724d7685b2452d0f53ac4287299696a16a8ca5258cb59281847e82b2ab2a6a5285a46bb17649a7a8fa5285b248fa530f90ae4282b91435cca65a0db94aa2a5a46a9ae50b90a069115b122c95ca3212e91992b92ee4224721a5a7e81a2a9b)) (br 84 (k 4 6 0x5d8bb8fc85112228ca1e8d8bb43e42a7) (br 150 (k 6 13 0xc547c8fc853d14a4acbb2b50f10ec94652936836ac45d2ac87246aeca5222ed2943d1942a9c64a522f6822f6d64a6ba6f25e90a6e64a9325) (br 66 (k 0 0 0x0) (k 6 15 0xa88c54985950e55d45765459e4ad0f2ee3e284a51922c9065d92b2eea25ba1e6d12e4919e85a5287954a58da46976439621b4ba91538cf3255147d0b928a72ed4d444b142cfb21)))))))
(br 129
(br 90 (k 7 13 0x679354ae2a9497b12952e92bfd7ec658d4bc09234d69e2c48a966c9346dad71215d9b6242bba7ae4285432dcd148450d725baeca994ab69e890aa53567c7426cb32ed92038a4a9b2edaf292856212250ca541282cf5c86d96329455a33b) (br 84 (br 92 (k 4 7 0xc6b3d3d4652924211b2121d2f67b44c5) (k 7 15 0x15b5ecab1164c95abb11b2ec88a2c555b6824ac8b162b320da22365dd6458e54411553222d4ba7b5c53c996b942569a2910c52f69e1af4f458d74ca6c6792a479626294110e8b0bb9098a64a64d16ba94a0a52545152c5294c99215e438836bac54b22a794bda33b0cf48516948bb3252948682324c546462a53514c8bfc85a31d)) (br 138 (k 5 9 0xc91921fd698c843e32a0aa33b68a42af1a290a329e89b58976d7) (br 144 (br 142 (k 5 12 0x19b314129a08f3432863c9fc9b3157264916bb1723f98a44576cf) (k 7 15 0x64b14a399ea1b4426e8e4659e9ea52628589024f2a2a794148e3262984791f41152b506a262a5f255d89908cd042391b4fd088da6506bb1f4d14297961d415ac5d99e62d3c7d346c6125a8947a1a52bb31522b929e1323ea4a4dae4b35da5c9ea526798a2dca0c651118a8cae57651c67d052b22258cf50a4586296ebb48891a8eaba1e51d0fa7aed2ed7)) (k 7 13 0x2648b0a54c97319444c910f588995c89aa32d758cc20b1a8a525b98ad132468c66761a23471ab49b468c3e9e1166299ed1505110d19dca50aaf10e8ea5e2a2d132511628a8c948b1f4a1a644c97ec95d8a0a4b293256291)))))
(br 135 (br 87 (k 7 13 0x14397a6aa0cc4d71412c6622a4b16baec9696a8a85c91564accaedcca8a33435dcec4bc95538d64ad3b679261529eca441922538a7458fa4cc84c92c577230b99096264a331b2a6243539592b4992b24cc5a193b29f4331576ab) (br 84 (k 6 10 0x588b147526cb24233c896b8a743acc263292c5214884cb2c43acd4a11b2d647212825aa76ada4729277196b9594c54f4a51924243a9d72bb) (k 7 15 0x24a538f2b95042b2a3a4b515c9316494f4c48b35e321324594f2394cb44c52362ca0d0c8d315195c8c54acb7bba9e48d29246c52dd196b88da86b92de3b212626bc54bca62474d764868b5d1d94929909325085d99655b5d6225c7f33ca726ac91356da5f290934389aaedb73123a98a9e4694fa1c8572b5))) (br 138 (br 87 (k 5 9 0x10b649a2b3216932ac64c6c9789929cb353d929093b3255b46e3235d62bb) (k 8 15 0x344c9a589b4ed2b2ae7e2c691324a13463731065926b1988ab24da229ccb64a944b9a2b353c649169fa3668885a5d66d71aeaca9e55cc8ab2a0a5a911aeb5988712a2812c45a533312aec69b74129d4f35e322c64216a4192659a6c5987f264b56049198899ac935a0a3290a9416ab329e774f64aec0cb24d629b21cab9896625e58a433109bb1926b9a1cb35d8c94851713659ad54a26252aec97a7890a2c8d90b59ad5aea9)) (br 140 (k 5 8 0x1b54114c8b29d690a9a08abd053f6b94d98c844eec649a872d) (br 100 (k 5 7 0x2636927642ca94f6632d262b509fc2d3d536624f45ac2e3b21) (k 7 15 0x2166d14b50e16645175a5254b6a29114ea927aa19514f89ad453d42d7e24d0eb512a538a76284ca4d4d42c308a64ca177348d432ba20c2790661a094e3e830d04f2685bb5ac742d6a2505495668685d8d722a485dcca0a576313d5496a3ec8dae42ca19f5252d4acaa54d132b594e5a8b55cc76632125a548d72fd6a24b4150c7d2a24d96e3ea165aa4ad716a92cc642b1)))))))))
  · exact (br 102
(br 107
(k 7 14 0x11d48d59485312dd354642d455e4ab194856a42b54a56b4962a67c0c87a96909172d458aa4b722e92cd5198d925274a3a3290c542764b2926606a31621fc8325ca345e3e11258ad458a732545e522d529494a5a57178ab4c57a968a8b555d218d94f2bc928fa9769c2c16aae9328ba8cfe318e24793e2069aca53d14628d0392ad68bc5451c7d368c89726e16db)
(br 95
(br 129 (k 6 15 0x1310c31ae625e4c38cced35088db5639b93798a469a84329c7f9fa864942be6248942a79d89acec576777b50cd626aa76ad8330e572911994a6aa1aec49546cf) (br 97 (k 5 8 0x2773f47c4c67e57a56b7c5491b7c484911b565539194c62a4ee3f1b) (k 8 15 0x26d3b52d17494df0a945c90a6248a2e4fa6d4e48531b2851a9d472632537c5ed369ac5e2a16c8ba4aa367853a4aa358d218fc6d2b04a902df2985b19cc691896a371712a90d748897226d2adf0952a46d3f92244a9c408fe4e5299d95f255186f98d2312a5c8956f86fa548953a4aa33d8df4fc57c6c2f54e26dbe27e4aa341c2c28e22488a34ac94c2d434d5024f891b3e339470b14f198d84ad3f46d2ac2aca28c6d52a6451a9d25908a749452d1b51c5e2abb)))
(br 92
(br 90 (k 7 15 0x9ece49e99e25a8dc2c6d205472c73d33e737117685a3e91096ce6e20d340ce503184adc0ca4a1abe9a95f34c8dcd67a4fcafc6c40afb2d858d367856aba92933031330f94cc428cd39c99e13f794f5312474f9692933e07112722aadaaf98530ab6a3a998586a6991d88a4b21) (br 146 (k 6 11 0x2ec919cacb7110f9cac4b4b1aae94243db19c9629fca48da7681a8e46e1626a5bc0d0f42e533112933d4b818cf274b196c4409d9cd65654ad2d85898a5b0ba3a2321) (br 74 (k 6 14 0xc491485470b36ccf40e2256b7c24a227d0b746e1610e9b2427f4650b5d8bb21e8da6d9e9923717) (br 178 (k 6 10 0x253032b298c6d2d1315754914e6f93329818589766794385cc43bc465a19f318d84d9318596e99132d8924b6c464275) (br 144 (k 0 0 0x0) (br 154 (k 7 15 0x8786a3aadab11464789238a44a120642e3731444a5a7e9ca5b4f10398a924c55a88dac38a9256a9e94984859394c6366f179272754083516d949d4715c5225093952d2d4fd1d8890b20687ca47f33e62df0acc2d1f33e7234cad48d11969314e63717) (k 6 14 0x1b65d97a578b133e064b5a6a58c09dd039f95d2f6722f61e4c636a724669a1681d3c91a3213648c2ccf98891184814c652df)))))))
(br 80
(br 86 (k 6 9 0x275b661ce54b117495a637d464ed871513a679630319eab898c9498c5d471b2521c66a8a94a14869a6b294c64b0f) (br 84 (k 4 6 0x10ed330ca3065619467b146418f70b) (k 7 15 0xbb103aa91b4a9151b68aa3e6a631869fa726d9be2c6068a8cf45662889c45d9216d9fc4ee0635aa38d92346c7164d115d838a5477619b71911b61a563f8df46db75f0aa4e95e8d9be6dc2c6195e4a903454e221cdb479bed3)))
(br 77
(br 83
(br 136
(k 6 13 0x2164f87f6da566189f5dcb428d2b30cbb96ce410658d472d859873f2bc36e5ad31352d61657a566db7c578ca9d44f8c7712668e58896db56350e5303)
(br 144
(br 146 (k 3 5 0x1b6a7a634725b0b) (br 76 (k 5 11 0xb23aa92dad5515295192243f8e6112a31cc62950aa1a88a488ea7d) (k 7 15 0x594a5454578fe8c92e224910eb55614b5595461f895244a66f875244b15b8b11549d0ea30cf64896e6fa544a8c25895248e94477235529493610c2588fa48aaa228aa52a2a2444515515ce974548a94e922448fb39)))
(br 152
(br 72
(k 5 8 0x4b50337cd68ea2e899b2a6b152366fc2c3c9a729)
(br 88 (k 4 11 0x3f8ca3c8ba3eaa4519dc51b6c3b9b6ad27cb7) (br 24 (k 5 10 0x6dcf4cf0d33b89667c3c37d2a5e86fdd465255524c8db44a72a32168a891dd4ad9e92545652b5) (br 16 (k 4 5 0x10f4e485c6c1b76928e5303) (br 8 (k 6 11 0x990922e85d1f55a4cda42b499b4915e0b56a999e790921d52d56932a9115b48f220669c551d548bd5d85acb51b8599e710bd2a45e9137d8a8698f315225474756b39) (br 0 (br 56 (br 158 (k 3 4 0x4517a7d095248e6b5) (k 5 15 0x103494db30c2a651ced472f6068ba568d9a71516957e8e5ed9445e2abb27e6fa370b0eecf)) (k 5 7 0xbd2a4a516e6f849466c292a544a8f6418fa3a85aad)) (k 7 15 0x294991f42a8c337d0b9f917969a7690ba0ea3eab4a524e043d90334c81a365ad4c835697640d1b43d6e7907556ac2248ca16a9bab5611ccf22e85ea6e9eadb154caa456932448fa328bd0b4455a94a928894f47daca3b3917937e069198628e54d5728e765ec0d1b34e2a46cd32d23cd1eca18c529dd7634c795a4619a696aa4772f4db9e8af12a5296a8acfc3a94a4cb7d1b8590f1dd9e71)))))))
(br 88 (k 6 13 0x2a4450651fcea7736c94a32592248aab243cee228c32c8c6818d340db62a4db8c9c42167f206a33b9b6ad27c39946b7) (br 56 (k 6 11 0x6f2dc75685252649690f46e7a40d1527a91adb2da491522a8cd1ccf42d3dacad3712968794954d3f4ae3681d842b4993b8c64487f28d7a26a8ede58d4f552186772a52339) (k 7 15 0xa3c0c9a9523a8f2630c6891944c9243d8ba7d13252c640ef0f4bcea3783ea7c8786a3e9dc40ec28da32955b875174636f9329116a529be2ea528c877254a337d2256e049692d94a32236b70ea9937d23711be29a06b886f9b654a9339494ca8c9194a912310a334cdf2652d9487506a6f07d2486ab74945d37c99488b70c64b9348ec647d2267251))))))
(k 7 11 0x779cad2a49d47f33c4a5be3e98633c7f42ee230c9ea52858f23fdc6728118695a3646d3b4ad2328d9e0ee9ea52d348cfe48c929bea32d617310ce20479928c23e88aaaed336d1b8b986b113a36cc34fd4b2be9e81a3b11))
(br 74
(br 83 (br 136 (k 5 9 0x81a96bb25ca330c4a606a5a5685cfc2dd7661c84df) (br 144 (k 6 15 0x1651f13f4ac8ecf45dca72a2a494b0cbd2ec421899ea5221e294a5a93dd286194489b291d595236108fc6d8646c7f4b57618a6525) (k 8 13 0x21d194a4819464a4bb69a16548d4478651a5466f8b728cdf8c9245b9466fc94928928c8569549942cb7132a934e623114606b18d46498ca4a6f90314c9924681a36a3236db0de529be43b4c969a68db0e625124a22abb2370b40c8db6c8eb4cc39892d1e4d352cdf1a70f46ee213fa1a5a98a247512d6fcc35ae633db0867a25312633d0d328e62c092315ac91b4b46b30296d0c96a2b7125a8aa4444d863271))) (k 4 7 0x30294a044a4cf699b661cc511))
(br 71 (k 6 10 0x5aaa54f1b12b94a6230a22485112445aa2aa953b4c1a630c551f4449096e8891b34ce2a7368eec30a3318e23c92d3f8631c48da2ad3618a35e88cac4814455adb) (br 83 (br 97 (k 7 14 0x27438a44990ad1ec99318b8a631b40ce22b52944521698710de912c47d1acad1ec832656e6d0aa9697695915698d390837a24b129491266067712d5d91569a428d91981b6c488a320c9d2466a4f52940eea444aa328750c465244b14862aa9) (br 109 (k 7 12 0x25c7d2251b1ec9d25e3fa8c52a7292a428da2a8ca646986b3f87f2249738821a5cf61c51b0e2872368951ad40c532518a3264e220671b08c225b0b46642bd29e4e6b28c93542d1934e623090347e22ad13110d1540c3f9232d46d4610644a8d5ab1) (br 105 (k 7 11 0x12b52c518e2488a35893a2246b37c38a1ca35a838a22972755a1f45d2d49d25c875d9dc2c471185214494a2227128c5d4388aac45137c71445214b871489b44b853e168346d464d485a572948929454a32529e8fa8a96d0ea9) (br 93 (k 7 15 0xf65ba748ca8699075175123e932528a23088fc6c79488af909034e6226d0f65284ea8d035b84894a4ec0e6a40e86a58b795915859dc518a3264e2133314649d28ac2308b549642bd2421662220691485115b9329f) (k 8 14 0x17b45d532d48448a6290865456322a96e2ba8ba1c9722a83245525ec6c771312c427d4733d065b9d85ba59352dd43958b728c51d1ccf8d85b46c8d93550cb7465659da0c5493a4c906b5b3c28c999dca4e615a588e22bcfea1a0cd64849d2bc6d25251d1552d1b98a4288a8cf703106485124c9224546527ea7a3e6fa0c7b0752d65a7f5489fa3e2d6c72d27eb1a9e2a93b152c64e8e6df3b8992d49d25d7b0b))))) (k 7 13 0xaf2dd0b33c186aca528920d464553a4f84490694a8cc32dc20d465bc2c5ba7ee2810a5dbc5b95c8c96e6b8a915a39159e8fe36e16106a334d9f3111b519b62c651c5c7d6996e224872dc8361ac4a78b181a7311)))))))))
(br 111 (k 7 14 0x90ad4a90a98587f4d62a67a9429cdb1ec9f489a6c514a5197e731f467a1cad05fc2d5b49a568d898ac6aca2f0b56d29455a624aa7c2d5b52d2340d46af090a9c9f6d8dba3894a3339486168199e081d5c874ece4274ad9ccb52109d9ca42a525267cd6b209a909123ac2d654a4cf98ae481a1e8d9114c5295a8aba7e296fa1fc5392c2d4318a67c6d039c885a956533cb516ab2ca46d94e9bb16431d) (br 105 (k 8 13 0x58a5e4392688b5c368b68db0d1d206ae9524748e9af039c85a98b2b36ccb9086da6ac32e4d796ca41ae48a62c596895a4a9b8af2ccf633b1643651351418da42c3ac92d2a55d4fd3952c5caa721a7858e9695cb52146dae8ec7c2a6625763a6b8d74754f0759ca4b4b1733f0c65ecc64229695a6e9ca7f311175569690b5e5b0b2eab3a5e81a425a46d486962f44d4a28b97aa506d52a1e6216a4eac4a08da98d2d21131a5cbc5b563505214c696a36b8a9a576312bb1db4ad8f74f4c58715) (k 8 14 0xa346c4ee8e4ed2b94a2ac313152a9e28d3f42dae2424a5314854649c2d5e4ac3892e5991a62b6c8e972cb879310cb4c54a579af158dad4909228a8912428a8cf3ca4c48acd8a3e97a21c795684699f55494ad12167922a503fa9452ac4912f6325bc55460f71931462b0c1af291aecfaa94a4a64a1ae58c662aa34e89d24ccf13a7529453c58c6521283315293b150ba3c9625fb155250d5b1fd5f2a4932be56a7450ca946d4628e5e90b3c4a54649ac49895f15049abcf66d9ae56b143ba3a5391d49add6b03))))
  · exact (br 98
(br 102
(br 136
(br 129
(br 76 (k 8 15 0xb2d1d3dac96b37d25a2a9e6bcb456cdb35d3626ca15399e26ca76189b5bd2f1fd77630fe5383f86cb75146354d363985aa9e6baecf6244bf2d5864dd451c5573f24a9b93d4a56ac8afa485454a65a5085594b2d6457d17eb5286be2d57de7b8217f694b4a13362b475b3962b5247661edc555cada52918ca2c286b2a7a8a515432872d0ff7d284c650d452572d15aa1b38c32ac3fa857d58894d5cc6a3a911fd458cd443f921245452965a5947a4753d4b452d16329d) (k 8 15 0x5599eb38c647455da4d21a5212d47224a842c93e6bac44b6e2ca869b4959af8ea9124298892489637924a30c5916e5687b694b4b5488b1da4b4e64912c751485422b4a1275a32914e619be1434b51da8dc4a51d55f4a52219e55a9d3730d624a5a319056e8e97a56cf2c457a951637d4f2c4a54d8952444895b2933d8630d4f1d4d12d44ac749f55aa4509561449153894aaccf13d4d5453da7d6a096ad49528491205369f33dbeb9))
(br 111 (k 7 15 0x53b2c4859695d4c4c92214c43a9a569b0992955329c8b659534d9cc2732b4b4e631b6c48942098a85692d6732b4b4b1a62a2a3a48cfd17438a725db614290cad9ed3048d65534fd512db214b6566db0c4595e4a5a627aa3cac6da7e5b23) (br 105 (k 6 12 0x4f5515b5691a230cd149542248cb595e49e9aeb6ca4b92d68b959465292a55a3a852a44752e6e21a359244b922ea99593f6b9772d143618a56894b8b9693457930c8ead64339) (br 156 (k 5 9 0x58d5345c2cdb143a796abb16aa9b2c95b0c2ee16658bb6d8db3454fa18bb36d872d) (br 159 (k 5 8 0x2bcbb8590b18d4b65d8c61d4f45d774354c9591d12dacac72b90aa6c3) (br 87 (k 3 5 0x8b2ac9596a96b0cbb) (br 93 (k 6 15 0x28751322b4d8c9d187792a2b1b525449d50d64b496a50ca45a93ab90bf93ec7959a797e97ad32329f4330d3229f4342e528c92b25e4fc8ca7d0d732d) (k 5 12 0x96a8a39b6c55916dcaf222c65ac892549724ad0b256664b165a16349525cc8d8350e5b4b))))))))
(br 148
(br 88 (k 7 10 0x12d256658ff3f2bc50e726b8b58ab4c25b795387f55da227e916192b35d916949595aa19288f13e48a14994956b0309cdb4cacf56a5954213f4c9156596c841877921e76197474fd65b1a4a51e6248e9f0f) (br 104 (br 105 (k 4 8 0x43d86559a46d956750972d4ab1deb626a6e81) (br 133 (k 3 3 0x37c90a5adb) (br 109 (k 5 10 0x754754e5a9ae5b957030be92c3c4e51540d2d5396adf) (br 85 (k 4 9 0x21f2b50c2c27f1ed325093a22c9d4091f03) (k 5 15 0x2640da48d1d534bd314ee064ba7e9ca5a9093b51e1ec3))))) (br 140 (k 6 9 0x1034b5155d49190343cb4cb5154ca4425a995d522b920640d324ee1e8acc418656c0d1543cd2079248fea8c0d1543d32a1) (k 8 15 0xb1ad22c6c3e56bab29598ea2a44a6448eca2063a8527a16a3b3914e659be5d12321d229084d18642cbe42e6e26997391425a92440c9128551ad9039b996ad4088715ac32ac26cbf21d5a81474a226e53b4d0332cab2e847ce449084ad116818ad8aa1eaea842495a511864fa448aa075134832ec28105d474a240b225aa5b2123a9121ea8a068acc532a90cf0eaa724414cdf2850234c941aad4b49225a67e4e925576a2998185d662795a449503812d2188f2a1132912a61e048a6c972bcf25aa05510811ec91698ba4ca850f9c89c881d45394ca045953291968b529c4094319d225453f5a9439686750a644b5323509951d6ac887a475433906f8a4a104481b497642b9))))
(br 144
(br 142 (k 7 13 0x312ceac29cb2ad2da49c99d4cad467832c9f892fe53997872b3b94c8656c69faa2c3a66d246d4334c9eb0e7242d51205521b73744a841125d4e49950899c896ad1067275329c86597627a72990cb4ca05424e45d95665a656ab9) (br 172 (br 82 (br 140 (k 4 9 0x1955e5714891f5d9ae991326b974a2a5b61) (k 6 15 0x2ac990595599e438ab33e16918920cf470bd0b48cbb4c93749512a119e2250eb114240e8e91ee44945d2644922542589449c994b6a8aa9)) (br 64 (k 5 10 0x2c6b929e40e4a618595c53919c0f97285a46bb4ca84514b465) (k 7 15 0xbb50ad296a641b47168e99508a2328a38c2b4a665a13181ae6b1a8685aa6998c8a146499978634a14c8e296f1646450db27f4727d422325527468a324513f8c935b90de91a85339528e918292452d0b72aed2d114497ac4a38ce48d76a14cd942c9121c4d12ec14ae44592f9c8ce5da853251c8da5e9948f723293f50d3748d2f35e325d))) (k 6 13 0x4ca84654b579050ce5198a972bc84d973032ad4330d2b32e8e2bcd3859192e64648db954d2f28e69de4b9196cab1)))
(br 140 (br 142 (k 6 14 0x34cc32c2277514cae227eaeaa2b4a6489989221236363c190bc9d50931688b193a9937d73031a3391565d986658cb30e766d9a30f) (br 154 (k 6 9 0x85244186c2569229caa4515572463687b446998629cc334636272d330e5a4dcc3818a72e4cb87ac43451543d2d568ba2c4a1b08a134672a5) (k 7 15 0x11b40d2d34412468a8e5b05ce35b15748a31a689172a6554a918d8b894268cdd3d4fca3cc45453e6b85cab645654a548a8b3b81a5e1572467685cc51f4be2a5f4a5236c31692e522a2c0e5a991a64c5610ff3d4b6064c53d4e5534be1e42c6b93e368d330c8b295231b4b414e5c9fd3e91891a64a5215226bc0eb2b1))) (br 92 (k 7 14 0x46d0f2144763687a04c490a372bee25692d4712166a754b48e8d332cdb1024f89f6d9971d6f8b51a45463aa18d94f34e5b3923629c69a3adf9ca5b5913946d5d98896a3731ac92246c2887a0a942bec0d2da88becb551b88b4b72d2afb0304248cb448a5a8eb4a50c6d45b2a6426722d2a6a508a19c9454e65a26525819254e61eb1) (br 156 (k 7 14 0x699e499295a11945d624b514b2d25b7d43d1b31210ae250cc329eb689ad340850a04392e8d342cc346c61cb5620eea19433552932156529026d4d49924545186b4cb469b7eb234c87a8a5a899cac6c69b7e3ad1) (br 84 (k 5 7 0x48e5a98a640e2b598a5a4c6b2b117f1dcdfa8a1f1d) (br 180 (k 2 2 0x13120759) (k 7 15 0x43e62b1474a1022a455f7322af2d546cb315886fd463a9926a8e896b1a87947515534bd17b2ac443d7d58cd49bc766221e1868bcb6caa8ac51d4cde455d033c93240cfe64575455221fc30a465a46c4ccb45146d24503265429f88ec6f2232afa6f844a94abac49996d45a359)))))))))
(br 111
(br 87 (k 6 9 0x9894b594748eafd211262f51d4a6423c97f0323a5e9314750e2f4acc74f24752b90b4c1e6962f51127c93296424ad7eb3) (k 8 15 0x36c539524b97ad3121539665f8bd29690c74961b690a4c8f25cbf2f89ba4ab329cbf398d3438bd2369fa1e43ace28f392a6971db183ca6535205412f44e5214695d2372257521a0a331dac8db40ca5a16b383a97b3943d376d90e34cb340e431da78bd2429c93254a331da2a4434e8a17a3aa2f394c4491a459a64896d8ba15244b4d0b4388aa5adb40cb3274a95f82367234912db2163d966bf1232110e5faa63aa5))
(br 105
(br 142 (k 5 9 0x139ac9e4db4bc3c90b5e5225a9526dc6d0f16dac87129d522a6a29b959b28a74de5321) (br 107 (br 146 (k 4 9 0x1224ea062764359124792829ace529) (k 8 15 0x485234bd292c6d1de494dccb9c7c8590b21642e9e713591542f762ad0bd191f48d3f4d71652d21236714bee65950b2173147c908f2979c4762163ddcda362c429ac42e9e7126dfca8a2a94a161e54525a90d4490a5a81a472942d15388249523c9c4299dc0a10a33a162523ce44e26b68c87cac2e4552942cb28ab2c65285a2a71148548f3214bc49ac476162791a458ca49490a8aaa49b6d2721529730cab24d6227f2b48d0f439233ca5f5b)) (br 97 (br 144 (k 4 6 0x2528aa3f2b22b3928291a530f) (k 6 15 0x47e563d956b5ab72f23759085244bd25ca52745699c52ce65a9591f8d93119d2b8aa1edb15a9c8852a61eb1)) (k 6 14 0x8ace46916288aa40b71550d034848dab688d167246e1e485399592f1e55a56c5b43d2b42ec6af1459cac627254a96562955b592565690b26b514a52331))))
(br 90 (k 6 10 0x246db15eb311e5f96e22347204b11629097f2956d5e1b690ca5230325246d034a55e126ab40d6240daf15) (br 129 (br 78 (k 4 7 0x1212fcd71e45e9119687a8c942204f2af) (br 87 (br 85 (k 5 9 0x2dc4792e5099c5f9623cdc47527698a8b2b2530f0a154a4b1d) (br 89 (k 4 7 0x22a54cbc1965e5d0ca96a332117a499e4bf) (k 7 15 0x7647a6f2b56d1b0ba294754b5192864217a67a047524cf21650f1d5625fa2c4de56ada36484429e43aac4bf4598c568cf388854851524479499ac1e65635a36515691af2143d16730a190921284ba358811d4933c9ecbda761d50f5892d466421751d19d7ec3))) (k 5 12 0x14a878eb214452912b1d58687ac4bf474790cf3c9622c5865fb5c91))) (k 4 7 0x50c58e56a19432c6768db0c9da96b3))))))
(br 102
(br 136
(br 129
(br 103 (k 6 11 0x8c8dead0f69591655aa44fa565154f58d2b56ac4559624193e4a52f495234aca956a849aa3254afc8ca6a95952d712f3d8af9599f173a3d3caf62c57cad435583fa3299494b55d92b14f4348da6b9) (br 93 (br 88 (k 5 11 0x5ad2530c5ab5c35c9f4f4bcaf26ca127c4ca4ab9) (br 80 (k 5 6 0x9f2946363218d19a8a644aea2a3aacca96a92a6b29) (br 92 (k 5 15 0x4d9a6389d4855392a8714e9f14eab14c81143968a2a886da154f256329913669ad49696b25) (k 7 13 0xb71747128c5293aad0a23a9f452a0c296325b8e24655a215255ec42a53193e8ad41a642b47f2894a0fe8c96ea74ca542bc5b8f241a9d329b27eb7a9e12b31d4451e8b194cb5c4648cd4532bf132264c34d97e81)))) (br 88 (k 6 11 0x4ac4cab4b9256b1d4495b5c9e9af6f151969493294b651ae9aa564ad63a8d6c2d5320eb4559535214b5558b5297062ac6896ab7afd1c194794b6ca0f36542a6a3456a4ad2f4fe4b29) (k 7 15 0xa12646fa9e4cae452891284b9559434c94bb884296a9aae44ad6343aa48c9365496e999e96d4648e95a95cf706233473448ca4a99bc8b708343986a92644ca84a5d1ede2645c93347b289f2dc56b12c196e61aa4a128695a6426d6e52986c1852a8b1950d3347ad9455d5352d68cd1ea2a7050d6656a3ac6568b4ab57151c5dd23aba8f2b36d5d2ea5ad8c5952548957244f2549a36d12abaa4b59539af29))))
(br 111
(br 103 (k 3 6 0xd32ad2195a46b9) (br 133 (br 150 (k 6 14 0xaf28e9fb0691a5669852d2bb19a6b54d67251d234ad0628ea325cae4e54727d4e514a34eae4579725ab4451d46bf) (k 6 15 0x2d53547d4f2a74714a4c9424a9362849b2556a658a7a5298a6ab2aa2750a3439324a94e57275725fcfc2637529469ae7959ca6a8fa4a91d2cb191f9cd145a92328d7e29d5e0feb52857321)) (k 5 8 0x4e4a9ac65188b27a87295a64a51f6d8db34d1991a9c4ae7a9494b30cdb4ae724ae7e9d)))
(br 156
(br 144 (k 6 14 0x171605492a4a1df55db1b6a2bb0b30e9e2173d5e63ab5214294b5859a6659b695e14186a9cf4b12754215fa1986a9cf4c0a8ec2ac56b45) (k 7 15 0x28e9bc2d2b52d1753c589222acc336f3eb489edc4b1217474bf0a8512b50c6893ea725e4faeccf1ae68aa2b125258f1485a96a3dd4c3b1826ea334d43afc2ccf51e62a7ad495a96147b6ab395858a73456aa51471a34345cc3b6a9f35))
(br 159 (k 7 15 0x1634d451d2d518e6145a3cb726294b5514569725a8b5ae9a260ed72d05a97379564b5c867a5e56b576635fb1c2cb19af532c6688b5abb6396d0c2be2be16adcb490ababbb18d12c65dcb686b9cac9584a686a72fe4265aa6c32c6a297d5a6b294857ec70b2b298cac5caec42ec72935e5ad3) (br 105 (k 6 15 0x185b1a3ab51ae688a88d2b534572acd142b2a75096a249a254a94a2a932505155ab1ac90b8c8919491e4a536465964a50245c8b89f6b575252d48b96a815c92b549ae2969ac2d4535da32d) (br 162 (k 7 12 0xb95aa8ca390bb193b4b116a893a2e56abb1365597661abc578af27697b9176a895fa515226f6322caf5ae4435d32349a2c48c354944659b6a4994a59064958758d3720e162c492ad70b33c665594c96242d72bb918cf2d6a7d8c62569c3ad771346862ed872d) (br 165 (k 6 10 0xcb2c465a47472566dc7ca8adaa196ebb0a99ea4b0b159b88b6c2cbba38a8db5a953ca3a16a8d64a99195f544691e4a9566c658d2b2a6872d) (br 171 (k 6 14 0x2c6c1856d4698d1d4f91cb4574d14b6174325aab05fccf9296b2d4c51991ab629f2da1a2ebb25a9194313191a6aa1cb5772b14310bb19aea396976db) (br 93 (k 7 15 0x9ba9f512dd0b50c50a74af2da6da16296876309ea636330e566d84dac7474bd6b56cb75464614f632fe8648e9e48d2f4c5352c698d0d4fc9854519b1cf52f50d3553f0e27a98a9e5bc8c6d9874328e9ba6aa1c2edf2d) (k 6 9 0x28e90c2d5b54d4330c51e5aa18b50d195917216192342c6dd0c53d3d918dba18b2d0d5951e172d14a2e56ad2d454763))))))))))
(br 104
(br 148
(br 129
(br 88 (k 5 8 0x5846ba576d06d224cb652a2b0b2ab29d4289428cb4a8514642ad525) (br 138 (k 5 8 0x2c698cdd0f049b6ac7474bc4aedab1cfc8caa25493f5456f3b) (br 78 (k 5 10 0x15a5d4992b4eab086d9d4bd32d548c932554ead2a143fd9525) (br 63 (k 5 8 0xa910aa31b6564bf2a76a36d252495511475494c655632a7) (k 6 15 0x2a48b34912509224c97aa704cadc2b34d4e8505eadcd353d9454902b5277250a7a1a326b0b5549224c9615d469a14b55954e75)))))
(br 135 (k 6 13 0x4d4a92dd4e4189d6dcec4ed4f6dd8c5bd6c28d7330c1fcc39aa3254a7454d8e76cb12f4fea6d316e5653f58d534c5a6548c354e6b2b0db32e6a5b8a7cd5a723) (br 144 (k 6 12 0xa75fccb0975897d36cb73ace49c95458ec46f95e9914eb69962daaa9d51d2f672b510b2deaad2a1454e7e9ba47651b6a3aeea7a1715) (br 138 (k 6 11 0x58cd31a6a9ac72b26a4ae7e1033fb1c2cd713f58cdb30e56699374fe173115795a8f7727e1175737cb3cfe161199fc2ec6a39874f28e28d5358ca8b2d2b30e7e30d5e26b0b26acb51eae55db73b) (br 150 (k 7 15 0x56a6eb8c2d3951c42ec7432325ba866d9873b2462870bb1963545234eee26bd95951a658db650e169192355e760a244ac469128308d23e91248af4516545d2646a215611847d15e51a642b49f538fe69204892ad544fe166194f91822db6862866d8a332e47579dcd458cbd858692454e4489f35d62b5) (k 6 10 0x3aab24296a9ac2c2d53585957432b2a3cacb195329eaccfe1616b0b2c6dba19431a6c1abd9f54d6395ce523))))))
(br 138
(br 178 (k 4 6 0x5e4a8a6428d454ce645e933693124c96321) (br 154 (br 140 (k 5 8 0x10b54c5e94a2c4bd8da8c9d95764e365d52fa9b2cdb1538d9b687b0c5154f5c6b6d3) (k 7 15 0x179196143454fd5153da643cd31dd0621c8dabcabaa2adcec69b5d815154f5194553ea6276a14b587390b16e6725b7120395aafb3930d2dbc84b562dcce6c2a90c490339a2881626db690f25a9422f6d21d4b12855331)) (br 94 (k 6 15 0x28d0327651a06b713b18ea624506263711a5470b0a5ab6c4cbc50a8b539c9398bb4c4e5474beaa048d1d53b19aeaba9f39b8955b48b8a7eaba9f395565a2a6abdc497da662a2c645866321) (k 6 13 0x1c6a228ec7902449b6a3858a35b98628aa7cbc50c2da73906a3ab52c4ac26247598a649b88dce676a884ca8d5743e5aaaa5f19))))
(br 133
(br 144 (k 6 13 0x4e51d62499494665314c899c4ad25cd94142968d361625254e5564e4bfaf850a9450d94b69961cd5495c95325563b590afa1496a572514643a96b2b1) (br 150 (k 7 15 0x49575554b535a1ad174ad92a8c28cd3928ca7f58aab590089aca8cd39296ab19ce544e5472b54669a460bf4e8a658ce523ca858ce523aaa945aab37d24a2fab1226722c4a58c93abd147b695912b46e736d698adce455ae3590b0d5d4b9d8205b59dce6daa3c98894ee8691cd45e94a13244a96a365) (k 7 15 0x1350a54963a4cae253ca350d1d54e6a226b33918d5a4b59fcc48eab29a9352667351054686b0c74999ca3e54e4a4766291d2c54456e72c0d757927692d563a17b3926555b882d525b8ce56223b514ed6d9a9354945554648ce6c26457d14a44b1a4e8b195e50a8d6339ac91d564a32448e94a9a97ab59889d54535122ab9d44d4a5518dab1155aca644e66a98af6331b)))
(br 143
(k 7 12 0x4d51923aa3a6a65a573916397a8ea1a6a296bea731751c4ad4f48da735a8a332d1454d4c39d9b66989da8d4b4acc3256add0cd39ca470f0a92dcd3545532aa4ed4a28aa8ced625ea5b19ac8a1aa73b2b6a9981616bf45162224b19cd645e58f5893a50d849dd466b1b09297ad32c661a56a1d1eb253c95d1ecb21)
(br 78 (k 6 11 0x24a42a64752323fa94555598caf4a9a869cad2b0aa335145296b24b52f4651b9cac214b2d06e3f947354e58940ea224a52d1e42b11350792e65a9fa42b1a8ab765) (br 173 (k 5 11 0x25b596257d54d354ed3f4e50314563569ac8db9aa3a2c6a1cb4df16351c6c96b0e7236d1347) (br 178 (k 5 14 0x4aeb25ccb53f0928caa294b515e56956535969be5a61f471032dcacad25c91351a39a721) (br 163 (br 68 (k 5 7 0x9aac427e366fa1edb27298a1e2951d2f642c323b03) (br 63 (k 5 10 0x6f96396d2c272a8a8d3758e5b3b277431be9fcac5291914b59589215e9514663b03) (br 58 (k 5 8 0x172989439c9034e50f8cc748cdc44c519b8ac450e369b9bf35) (k 7 15 0x1252d42f2a8c66b29ca95352aa4294a14ab71c4a9bc83ba95251ca641e499268c2bd05d5557d2d5564c89d9335125b394856e494ba8b72e64a4517589654aadf4c62aa85294b5a1887ab2aa8ba85272a8a42a532b458c8a554842a8b195e85c43928672a8c6d2b15753e72a8cb66ab1)))) (k 5 9 0x123145566762e959becb52108a528ba3a91b9ca7ec4c5c29d465aa7234cff35)))))))))
(br 140
(br 142
(k 7 15 0x2a25a4bd266630b30cd3142585234c429662c8b02b8cf4a2850cf6aa2a4a1bad454e2a2b8ac298a64b95d9312b44ed3da8ac298a644cabad72fc61abaa126ab96789da87550a1a1dd653031729a933390a751d6b5744c4915854e5dd3cdf8193f253036199669837e7aa3ab7030a9539bed328ec3a19b70f)
(br 148
(br 138 (k 6 15 0xbd276caafa5b9b6992c256932a115a65ac465677bf263b115a13ab1cecbb42cd336d4e97e1c4fec216342d6f5b6b2b4a6eabaa73158533790ad58cd78598669d3c2b4bf81a16df) (k 7 13 0x489d53551c4c8b19d4d70df104ea4aae4a114eb1ba8a1d84a1aa8df2c57930e6b032ea56ac25e9724c8996b6a250cbc9868ba9f3515a4ce54556f261a2f7558cb450972568a116355e76a9ac6aa29c58b0cdfba93b54ca9b0c4b5579d9a74f37e6b0f))
(br 154
(br 88 (br 139 (k 2 2 0x4ecc3) (k 7 15 0x55e7643aee98c0d5334d2332c43d551b73938b1e25caf4fcd3456164b42b4e2c790f03206659a70fb58cc94a2951548ab5611c4c7ce4afca8a9c6caf2e29cb4c69c3c28ac6a369fd6d715868eaca7b03bca9c5868e9e93b2ec569aed38a9159fa721452468f0350e5a524a15fcb917951e06a787d3c51a1e4892d4544555551e653922a53a8e8fa4457db653c3d5a5093f43d96c3)) (k 7 11 0xd275294d7069144ea6b9842548917e4a9a4eaac94ac0a44ac94b311b1388ba9cac24e897d85398a8539c5614a88915a61c5487a2b3d52a842f772ac94742ccf4f6e227e8d97b3d2ed4742e6234942b9))
(br 94
(br 184 (k 6 13 0x8a8550f2a5254e2a72fc42b5c0f218ad290a9cbf8acc490ad26c59d8aac24567221697c571aa108ac854e389426ba244553291038932a735e2a32903554a7b5d0ab114e6f92ab9) (br 196 (k 6 11 0xb4d662aa2cc445545296b285c8458f42c294a909554bd3dac9124ea84584d78a91561555acac4b9) (k 8 15 0x4544cada6bc858108dc55333108de8581486aac294f4bd3b8a912a10755391e87a066b86bc86aad28a730d4f35e2ab12e4489629e9795bd3d33c484a9246f34745e8a4853d2c458a2f4510f388bacea84ca19f21604a3d853d2a89ea6489244b94a8aac85312453d2854a1792c6c34560569c28df53d2f09198962d8cee2b590b6a2a9932cd790b022764cc5503485425c8b0a9e9d9af15588b4a64a39768faf28ac84910cab13225d2776113da2e76b395)))
(br 88
(br 190 (k 6 11 0x2da15b0baca5e4864656555295a5bc979caa9cc6aae262a72e642879554cdac29d578aa5a36cd387d3c53d5943d5a5097143d9697a4648e42c3) (br 196 (k 6 10 0x4ed2f51d4e4c987150bb5514e8a986a78a735e42a527225e9ddac3a95ac38a92d456aa29c90a1ec353d4b71) (br 202 (k 7 15 0x139484525399da9f1526e90d4c2de7b7525b550a78fa7a244a7a39a63633b585218ab0aba91f4542b5874753ccaaa93b4dc244d3568e254cb52152d6428a52a2a90d654e22b595553256545a7c2ca79394fd0fa99154e53f9d92d4fe872f0baba9b1aaae317) (br 172 (k 7 13 0x29d529097f2bcc35ae8aa7a2e5d0619333b51d2f2ec54909a68797945e8aba89124721aaa1481a1e48cc351c47d519da16e2de517a29791743545c6d3294528f211957543f0a13238a9cd78a914112851c54e6b95a28aaa93ea735ca2946adbc90f29ccf21ead61a9e5562ea5) (k 7 15 0x18656eb52f27aa8a1697a468b897a776b30c5bd3e2a5bd434c51b4e50f45f6a4570a7514390aae698d7818a78792d5449dc0d0fbab4a8508daaf3b5b51553d0f484eb5504595a4dc0cdb32cd353b0e61a9e4e52143e5e91a2ea5)))))
(br 76
(br 138 (k 6 13 0x14f043ac6a7186bf2b6622942fc8a52cc52214f711976351cbc986bf2b6a25f58546d42544918fcec6158d5a6624c53f51ca39693f53e430b0b1cc6772f) (br 170 (k 5 9 0x174a528e9fa8691a5f212449da5ea292f9685f71a44a9d2a4ed2d65d8496ad371) (br 194 (k 6 13 0x9ec0d212776105184547d23c58d90b217232745caed1f4bc2d908bb56d3d2429d81890d455b47c8dcf6fa85236aea422e954a8aba48d2f9095d48606a5) (br 162 (br 144 (k 3 4 0x42d4354d23) (br 176 (k 3 7 0x59d03bcad73b4b523) (br 80 (k 3 7 0x8fad2452145d29551) (k 6 15 0x3892d40c7123779e2914951afad1868da06a531a1539da069ba5a8ba9ef25291f4e93747d2d45d235da162ec3ba746fc2c6a1347d0d45d2950a91)))) (k 5 10 0x11f42e42585215c4c38d0a3aed1f42e42b094289243791433d)))))
(k 5 10 0xcb2fc5754787a0621f3da2a4218638e15b12b6a2584ad8aa8517)))))))
(br 144
(br 92
(br 90 (k 6 10 0x224cf34ae33927242a048e936348659768151c19da6db9cca48599e286d2aee8e9fc4de546da470b94a6525) (br 146 (k 5 9 0xb2c2c2f52dacd1ca5a8e272b897acac2d4297acab1) (k 7 15 0x11d2532d6444a65ac8ec5c52f2859a66f819d331d2f6d224b72c8e748e84097a94c2d5f2deca5e419cd72457a2e8ea4092f58a53659689caba30aca2ed51596b2992052929eb2ac5428530a11565565624c5595e94f5ad5d0563a215952cb31614355665b45050d7667a16a2d653228a50a64df6563a29e991f65295)))
(br 88 (br 107 (k 5 9 0x5552d25b6d5243aaaa1a94f5b50b2244d42a6497a8e91a921334932d3994ad442eb297acb25) (br 80 (k 6 10 0x4beb325265392d4c34a44ac9fa8a5250cc620d2b27c8908a55a64bd4a6164e5492248343d234a5a6a7) (br 77 (k 7 15 0xb54c51514a2f515296aa554a54b6fb590294e3554b6b2cea4ac48b59cdc451eb291963556936522a5aca442ce618d4645a52b707f3a88a2884d252752bd554965a9923e25b454e4a9525310cb59a39595c61691a52cb) (br 71 (k 3 6 0x1434bd291b67f2dca9) (k 8 15 0x42d234a4c307529485c96aa494a5968a32dd255a90aa71472a65a49414b12a78595594b4a0a6fa4a49c90a4cdc56a2b294ae3552d46a7724a21c3f90ea312948adc85539944c853a5f39b88294b248e1ea7ac949266ca7114748caac2d155f6b2266e2b290b2a65224685a2abed644cdc56518729659f44bef29c95149485294a3a4755acb122a34748d49b288545652048eaa69166b29ca5254a9cca08596a92c4a65292a74a2ca58499216aa8a94a454a5caa9c32d3254dacc3bea0c92aca94830cba5297b5959485ca6aa4a74a2724cd546d98696a1515296fa34d292f56a89))))) (br 80 (k 7 15 0x176af9fc5ea529c89d9ba6c8a92aa9099146854ac2c85c940e2b52fcab30d253488e97f511b70b2b24f92ad2b0a22a8a42d0d294c84c912a499eacd0c4bd44d31564cc2c859a7655288da7e4493a94d0c9c9124ca530b186a95ea9c45491d44af9a691af6b22eee2408aca66ca2b24cc2cbb528a70a95ac2c9caee3a30cdf47652cb) (k 7 11 0x16d4c4cb16ad714e659af15085e55514a8a7a28a3d557d8a86547caaafb155ed646b8584655fd5485cb6b265a942557e658b09335516e4ca54b553853ad495294d74484f6c2248ba4cd553a23681a64494e44c9552652a5568a5aa9cd767c74658bd9c86a2e93229ccb28f39144812656a2649c97f646c35535cea34cd732d4f42e2a13a8ad8453a64b09331d2c28a9154c9d52b29))))
(br 148
(br 92
(br 150 (k 6 12 0xb5595350f436d6a9ace49517485042d75473a97a4c8b5697629115d3a92a5e85aa64ba9369ace48540dc49d963a193b9a8c4ad3ad5b57d4d56b5108553a9e8b94f45e6a45c4ab1) (br 156 (k 6 12 0x2d4accac2d5a66dd4d3b0c0ad616ca9126792210248ad6a233d42103590812d522b8db66a42d534ae4adf) (br 135 (k 6 13 0x2d49296b5f6242d5236d01aad4a1496929ea7ed328eac8fab78df53d252d79216b7553d89256a9c977a4ed4fd29595bf1a54e7e143534fd47b4cd44494e588b64eadc5a92aa9) (k 7 15 0x2faca90a5aa6b0b23aa3aac4890a5aa4aa3cac4eb2c5e595576d25a49890258dd43090258ab4f20b679428abaa6ade3c5b274bab12569a64ea7edf5e5519a92a2f2ae8a3654c9a557495d453f2b2a4abaa8a7ea127f6992842a4a8110a40922752656b03))))
(br 80 (k 6 12 0xcb29ca38c39a8d35393b42c9f65c549294f0322aaa92a43d155d4ad4e66a43c40c0c5a45503bea3a4550f4e57a454baa9) (br 88 (br 101 (k 5 11 0x2d53f9da8cbb34d1748cc31a634e4a36e2e61c5458cd35a96334d4e13b3b58d869192b4fe4b0f) (br 107 (k 6 12 0xb1ad4994949296f755bc92a9e8bc549dd448b93b87ce53f2c62d517919a685cb41366d9a65b934995a865276792d64b03) (br 77 (k 6 10 0x2bc3e9124c8db34e2a81a1ea32dc0f315197224549954539aa95562535be84c8f28aac61e4cb912f37d818911648ba9f156f42c864792665aad) (br 71 (k 4 7 0x12d4e46dc3c472c657a069cd0c8192e57adca9) (k 7 15 0x7f6da4654955858a9488c39c90b9fa8c85912852dc2a5464291228e2a95b4c26f3b1cd2b30d6e51d4703103519a655c3c8b98634d57aa8f21a6abb6d634ed4322e4cc2cb71fe5a4d4d3186c7ade1e5e56321cc32649dc9606ad))))) (k 7 14 0x3e9d4651376454917d5a6b996b52e6ae986a3ab24b50f9194f35e6a2e881b2a754d5152d4d726a208ca5ab2d036112d3fa1e8188bb2cad8a88b32c9f30cb08b7c8b62ce87d9c9d51d1155b90e5d2654e1366b9d4bd2b512912aa9a8a1a169dd54aaafa956949dcd65a9f8c345d4f8a84cb0cdf81d4416d63c38b54d6f20927516aad29e5d2fa992f62a20775695356f895a9f1527695cd61f31))))
(br 92
(br 164 (k 5 11 0x16a3cc745d2445aa843a9129e99e81264bd1421ea5abeac44d68e33eca1d481264b14b6a331) (br 168 (br 88 (k 5 8 0x12524a4960735323592857d145c4a4aacafb2d0acc965b39) (k 6 15 0x19e33d0214f912d4eb1b036ccb34cd242c756a37d421b640ad4854946fcd6e21029a8631dbe9352157dacce433e4a2147553c0d2d01468595a9596a7e8daeca733eca929038ea7299)) (br 172 (k 7 13 0x2297b454d45e933a1605712044d467c5c858d887c954f45d42be9255d65ab1162bea24428ab3d056cb5628e8b2afa3cac4b2b0a9919ebd4285e963251a858cf52542c8a494bd2a842d1b40ccfb2a64bd4a95743d3d42e6b31) (br 88 (k 6 12 0x1256942a735bca2ec4933912e253eea92b12a11475e68abaa2e92cb48da3e8b9324d4a7a2e8550917654a7cd52596ce4216729adf4a28fe9ea8e5e4abced174965b65) (k 8 15 0x4b6168fcd44b489408d233d7b7114737cea302b5d0ae205b5be9696aa7cd616752ed0291102a114b4fc5ac6c819e90f5149ec6d9e296a99431b859232e2d0a1491d149fa37354942165a8da4b650a352cb2ae2c4b7d174965a9ca370b1a685936cf5ecc42ca92cb442a9c895f4cf98a64859766783a96a5120499275714889d5082be6a5496f0348cdb2c71b34c51e6a9ca3669aec50d5d8195d8da72cf1693a912286b99d585496728dc2e631d)))))
(br 101 (k 6 13 0x2a67685cb4b8a6b4b2ec22e5198715216b24ed53b2a6b3f0a98ab4ca5a7e698c35e6fb3914e4d50b9f842f1aab9bedeafc6c69a6a9194b5ad2548e8f0f) (br 107 (k 6 12 0x28d0fac8d354e72a4acb2518dac97a4b6cb1716522838b7ac6dc496e14ea42ab2994d44cdf4a4869c54cf4f469c2ee25248d923585368595669aa66ab5) (br 80 (k 5 9 0x3f94627ca3818a75ad4f4961f591358aa8ea8d244296a990a78ab1229efa5ea1f39) (br 77 (k 7 13 0x1491b6ac92339224a90b8cb5068d879224a9878a99588da1f7156672711599c8a9959224f94cac879224a3b28a39a9748791651adc2ad654543d1e5592286a1e4ea45585bea64b294724a5a1847d494b286a3ade599624f20f2754c92d9c9914b6b21793c93365296fa206879e43d5f66aad) (k 8 15 0x61244494b469a86bcb32c49e41e4ea994e40a9323c96596d644cdf440d0f3c87abecd4494a596afa122d342c5690aab1224fb6cf21a71533d51a490f2ae87cb4699e46d9a652ad43a94aace2461af37d2f6722145948a2acea42cb5a50f47922a42df5324d55954a9c92871214f228e9251c792172d14687986bcdf6721fc51add0b4c952524a90f57d9a887a9f7910a7d494611794947d184f21eafa96d243cafb391513aafa9956a0c1d65abe8ab922c6a1e791466998685cb4518fe96a1f7d1b643d465ead54e8909ccf547a1949566a22d66a16b3d1dd6e28d528f)))))))))))
(br 111
(br 142 (k 8 15 0x4b1725ad8d4f17c4896a569a4bd1cca197e3fa6aa52bc4d6a2ae96315e49946b1d2c5869717296c1ac73f14ac693a5d6a3439c8911b58d1569d574a95ec6d97eb58d8bf2e4af12252a82aaaf4519261654b53996b590c2c42d462e485ad45c90e8d2f642cf2ba2a45fad67e216b5615259ca1e09385a06b52f56590ca4a1a329491917ec694751172bca8294ad5459f9470d342e9e6590f4b1a6a2d8c53c876dd0e731f) (br 152 (k 7 14 0x294294bd1ac9a2954d4d51130939133213ac2c146b585a242d4ad85a4c294a3a7e95c861765050a5b0b52a6a4d4815ad44ac854a94b590b3c42c28e168ca44d35e96a9a8bcd95414d54b151b6217672fcdb5a86dc550f2e57b29) (br 92 (br 162 (k 5 10 0x121bcab64d5944694a4cd446109ca22db53a42439d447d116d8a340d7e28d0e9d2365590ecf) (k 8 15 0x42c9d33ca726a3e90a29ccf529cc51a466593f486164b4854965267a1c56abc4b5b69194356d4b48e3e4e4ad51d3a2747b56d239488fa2294a33394861667d3c67a0685a9617a88dd488a53255948599ea5ace2c272548a8a5b0b4ed65215289ad64a52d50253e225e99f8110b908a3a9c9d42c9f6da962b50f294969229093f652a294a172512d85a528799f35acddc48e52296b2125acca53a233394849290a52d66160f35921d9f6d0bdba94a2332d4fc91b2894a16db52e9f63)) (k 6 12 0x8cd0d2d2cd0348d7528659a0691c84a3a876752c4d45e94b58d439c8d24c9531f5286993234a962a1523f91aa1a94a321d9f45))))
(br 105
(br 138 (br 107 (k 6 11 0x16513fa5a1e8f8a38dd054d1625b525a59471724a5b525a5ab72f29685a562daa2ce569546b641cd495a0729) (br 97 (k 6 14 0x5eab73946481a1e9fa3ea9a374145c5895297cd454d2b4de8a43b06baa43774a44be9ab2a6a94db44854a5ecc42b72f27375a9a434f) (br 152 (k 4 8 0x9497a2ecad0f22f392b48c90f54897dc672a5) (br 162 (k 6 15 0x2c4408d2506d2b52b42dcf21487234a428caf4745712866a58b122f34b40d1b54e8253e9a535355045554c7228d5290aa2348db48632a5) (k 4 11 0x14b42d6a2d71ab48b690ce4ad21681a0d0f))))) (br 133 (k 7 13 0x2f663392625295ead55431b3955d5d2d4a9a585aabca9519b71d17f47e9658b5c4e49cae69e27ea96055d52c8dce63a47d2309d9ccad292f4566734b6b8a6acaa52f57529a8ead52598c849c885274a95692212256cfd1b48d372b33915a9cd2d519893956424cb32dd0a548da5aac48729698c85af2d) (br 143 (k 7 15 0x1432965f1cd774ad5558c50511a2aab2128b39272aaa434f2869fa46b1a562576349642c30a2d0551a5a565ec2e54a5a97b4b16a5bcae42d72a695a8691aee173535cd5b50d23a2ac636c5591e53caca2a572350d63619414d5236bc3c56572073a2d073e5c4a097b591cd4dc585c96290d16ee274b11745597aa6a8d21619592b295b36a9cd5776bc6d1d) (k 8 14 0x4e52d30c6b90e495563aa744aca1a1c9d2a4a3968baa52d4514d74c63621f595154f96cd44c63690d344ad0e2d6e2a6c8c6b95f1bcaf95a4627359514bba8a61ab55515e61956d78dc5c9aaca92a422c6b948c918b16dc3d21a793f2725494f4f58d231551b763a196391cb4438d66d963031633a97b2161897d6c58a5e90cac979629092696aadae11b555946dad4bd2864e65e9fc0c81c3e3a0db2c56b032a66329))))
(br 129
(br 90
(k 7 13 0xb72a458d3f8e95e2a4b75766236daf290af94a4c36e535b2862e48d35e529d0b798a7654849add5e438a31ad251112db2951d6daeb117225298b5ca52e51a35cada94b9548b94a56f1475ba1b3c485296b84a662a2abcd71399dadaa2a62908d2a55b85f96290a62a54a55315)
(br 84
(k 7 13 0x7928c294ba568f2518a2c75411465f972a52b6a20a3a3a9aa50b952c74adbc838a2ca1a5b1bb78c328eb6cf075a283aadea8d14874688d428930c38da56534754ed17475bc6b9875b2b638b3d4ab1222474d74689d2c4ea28d5a17230e762e66248a34ad1863e92256d550b291262e9ae26f41485472832f1378ca4246e82b14c54a9495b15)
(br 78
(br 87 (br 140 (br 141 (k 3 4 0x1aeb12ce90af559) (k 5 15 0x28a5c94ab38cf4a6b2ba8c620c8f0ece65f8a33598659cec51a427b11543d62ab)) (k 5 9 0xab13252a8c6b52c4ca525cac4790979c59e4ecb9515624ee5343276a2843b3ca294ab12e6a27f)) (k 6 9 0x8cb0cb90876b8d7a3831a15255c8a0a425121d4ab10b32c54a4388d14f19618b11fc58a3458c65aecf161aa9558e9ae2348ed464a5c8ad15ac342ca430c94b5e32318b125256b5cff15))
(br 103 (k 6 9 0x1fc8d0a31fd4a46c845e8ea469e41fd4a5ec542951a294ad2f4fea18bd2955e850a38c8a35290a1e51a8b) (br 138 (k 6 12 0xaf139589322c4fe11258a8d6e2c4bf484214bf3f84e43296aa33b21c6158a8e32a5146294792445194e59d9158a42af8c91928c579e44918712bdabebd) (br 148 (k 5 10 0xad2e4af04ec8b53a34bd519129111a30caf42cb4469af21) (br 88 (k 6 15 0x5295e6b95a98a8f32851244644942972615d4056ced472d5288546d4451851a96824c52f0a352aeb2da3ce4579e45358321ca35291b21) (k 3 3 0x1cc5ea32af))))))))
(br 135 (k 7 13 0x33d29121a8a2a94cac2a4b7958bd4fc1ad3a5eac52f9d95151e86c307129e7627645ac5294d4b791a8c52a8626aa1a74a595aac274a5588a3b06bcab6a36782747d295634714658b3d871b28a9da9e2c6865e4a94a4b909db5d638f99e5ec6c8f972ab5191f4a52b598a354c9d9352de52890fe46a742dd352f5ae52c545193a4696e5594ab16d86794f1d1465b8cf2c552a52e596b5) (k 7 15 0x892a5394a4bd0a8d4e72b8a82b18cb2ad52598b71fca91a489518a949539988b7196559468daa68a4c69ea51b65596626ab4d2c4ecfeada5f6316d56d4a1c56292c6cb351b5c27698cd5465b88b14f4c6724f95aa385890a9f0b498ab24e5616d4c6969497e90c2d66af)))))))
  · exact (br 102
(br 138
(br 133 (br 148 (k 6 13 0x2c69aa9ab6ae75355d5f56c95aa7392d2b1a72569af4f316bb9a698cdcb8a725e4ad5355fb195357e633f) (br 78 (k 4 7 0x96a4b691e5892a44b58a50aa739) (k 7 15 0xa92e69957e621033351e9e5a57db68b7204ae2a52532d4c2dea59cd3fd99315796fcfb2a51ca3cc702c59ae49499a7ea9ce4ad51cd7a79794e63aab13529d4f476f229d1d508d364d5f267532a74b36c69cd45196a99cfe622bcdb34d8b37))) (br 129 (k 7 14 0x23a8f2d22eafade96b3135c5f8ad478fa989af6d17e61dec28a5896a7f4754f559b66b8d75fd7c5689bcac4b1ed5e4ac98d1c4c4bead4755611e9d29d86d3182156399d48f548754a94a5183c9d532265622648353adc4592a43d2b474ad35d5214a8b204b2bc88f2a4a718655a8440a8a9d2566ba565247451d2b475565f99c50ab532c5) (br 109 (k 6 11 0x13f187572ee22d7721da6419866bd6c4a5654767e8ba5e4e53f5258b5853795d8c1cec62c6bba632b4745aab5a64e51d2b49d29d474b0ad4e52b9886fcad374beda1fcc568d6b61ec753) (br 97 (k 6 13 0x13158c989735ecb6d6e722b6e21525bab6c62d655ab68e4d4b74186295241aae1f331525bb2c9791f29da65b98a0c51b8da90abd7f2fd2f43eda55d4798a3b2b) (br 149 (k 7 15 0x47a1ea94dcb4a7287b14b7b6ccc28f33b6e046f8795f569b6d4c2a4b7398b757a0c21f6d99b5c1cee71d06fccc586bebf97997d2d4754cb49af49b695b2a69714a96a9cb7b19394fd472a749989498eb4cb1929989534a5675e531b68ab4dd6e59d314766acb) (k 8 14 0x1567354ca32a7352dca3a1e9c8ad4e66215ebb86798ce49caee7509d62cbe57aee98ab4b0a72c8a931da597b61d171976b30653a3e2755a4fe3a4dd6ba3d2ec626ab3a929fd2eb6d30bf4c9622753e1172910625a1e730e7375b90f4a49d9a8af2ee1b8964bc8f4394b57ce45396e57a0c4b91e56ca9a634b57ab43d96ebd9970f35da62a45895e418b156a1e23daed35198b0e68f942c5aa49ca525b4b154d3d312dc2cf652d4cba2a8e43cb6b02af9c93956945525ae28f0f2b4d798b4d5733))))))
(br 133
(br 150 (k 7 13 0xaf314b10b0d949a1c9192a559594c262d435389fa7caf22c57932d3628a5ad3252d562ab16258d1d496de5b489a664a98b19be92b58d1db0a74267472b481bc9624e8d31a7336293f36d47a19656d4db314b198cdc52d350d7ad8e22529c1c94e6b95eca214992549a4d56228cbf1624c9f5434eae44e66e2c6a336e862ba56d8d7f4e67f29) (k 7 15 0x16f4d55d13c4ad5f9f17d8f4fc9595b57d4723298a3f4f56672b196747d3113b4dae93351c99a8f35ab88fce69658d359fb7c53e726ba8e35c27563999a66fdcc95a7234dae6b07f2ac954ed1e9a2f2b6cd6bb211a6519724e9352e64226ab9484c5276729bc746ba562fb1e51cd34adbe2bec8d1d4b4d64325))
(br 98
(br 109 (k 8 15 0x12d40c89a5a81a867f206a72969f87f2d5a634dbe476062ae1f5b2066fa4287e5c81a1f8d25a819be87a4a8ee0c8cab29ca5243e6aa6a3b7925a9a93f5d53556cdf486726b9358792d43e3b6f21e81a429681fd0f96a8aa6db4494c6722532d5351dbc8a2a5b290a167652c296525b48a2a5a8196529ac8559625390f56cb5250ab2c53929cad96df496a8a9b94e29c7f4793a8d21ea14cd949ca8669a5647535879bf1f) (br 97 (k 7 13 0x4bc97a6251652b2ab52505b56cb51d23a2a65a36cac2ae8691a57392264fd2d95ac64ae720a12c87a994e4a98ec842ca6a968a916c5794ed325b03568d351673330ad4b4672048f4c8a3a3f43076a1ccc3594e47c0d56496570f) (br 105 (br 87 (k 5 13 0x7b2943da5239aa4b52b4a11f40e2b09ed4a9714a34a52812142a4e256d4e4764a8710e40956b1) (br 75 (k 6 10 0x33a56a6a3b390feb0adea2a8e48e532d1b4b190e595236b91f95889ac66bd154d9cccc54a72a2a5321) (br 71 (k 4 7 0x8b2b494a3a87a725b5354945f6b92b1dd0eab) (k 6 15 0xe62153a8710ea52524ea3413a428e66b16cb23a95a99099a737d11356efe43ade9ca67971164e84e9ad5f89ab4fe44cd79794b54d034ccbe2b681a8745605314761e35d35495314763eab)))) (k 7 12 0x2c5a34d65a1a4a948697134fca6a4a95a5e2969f35c4c9524dc8fc786bdf57e9fcae5b3324b0f0994656e5f94e4b48ca52ad165a39d45969e2be4b0f1655355e89a4b2b2cb1d55895a8eb2a52ab3584961e3a97d65d2595a3aab39825b47339473a9658e95aab35cf703))))
(br 143
(k 7 13 0x272ab264d758c5a4b5568ea9c95b6bd346ba573549469abe4cca1ab634e66ab32c69929494d3a9a46db52e8a2acdb5ed735ac4f50d2b9a94b48e3b0f1a6afa86c2834e734ba28d34ce4a9ac8487a9a5163292a6a48e8e28c8bb18d348e3a47656df)
(br 148
(br 83
(k 7 11 0x13f40c32a72b695b6513e56ad49514f52542d794fc58cb36e6215b034e49f486874513f4c5be4a865ce57f9092b87cd49a91362cd640d23478ad2ad4716b3927e872d041a56d3998cb1975b48d2b8790f4ae0725)
(br 63 (k 7 12 0x96d94551466da149511a3a8db56cdebb90b450f65b5a6a1a566d8df89cd4a2a7e2b6072527e9ca42428ad2626599435196452168a1f5655a8df4fcb6c850f9a889cd545214b5968b4ccd4543d3f1264ab1) (br 58 (k 6 13 0x4fc558db5dc85cfa06408ab22cab9a6db21ecb58d14952d435c8f6996ea1d9452503a2acaba9035d26687a4335) (br 53 (k 6 15 0xad24a9aa32206bf468aa590af30e6a8c9a6409242aa4a990d318c32a35432dc69916352168a234b705265b28aa5a8b4d14b5968d355c6fa436d4ae6a2570f21e6fab33340e4ab1) (br 48 (k 6 11 0x29b192a5355e4a2d0cb09f45d204a28aa42a6a92a3416f332633f929219a86521e90e646dd5e8a2accb22e5ab1) (br 43 (k 6 14 0x15a55b4c8795a4aaeb1928aa91b689a57350818da1a99698d14ca4648d4ad0a2a9455a94522c55214b5969134ae6a2064c5bf691425a9264ab1) (br 38 (k 6 14 0x812288132c4522d621a8db34cb742d14952d410b452d5a65bd955d15661849408cb36d2b58cd4d893a9a96f25) (br 33 (k 6 9 0x29aa1d94289323e90222cdb42d1423d430e6db352065091f2505bd36ca5a869b6c9886a5ab2c8ba2843db52b9a895da4699264ab1) (k 7 15 0x27cd75c52b16b3937c2c68b0f1035599695935207454953b471352d5562d5964d6561af691264a11a6990281d14cf92a2b5033511e50c953b330cb4383ecd459559864f85a27c8a2e51a4c88d4091340c1a66740c81a28aa5aa6a92b6ccb4ad622f0de1968aba8aa2b4351f66a4a8592864a39)))))))))
(br 88
(br 173
(k 6 13 0x91cb50f13796c0c2ae8ab2ada928df9a838af2ab318ab3a855adb454953226539dc96d4d543a6a2f33)
(br 178 (k 6 13 0xd32db2534ab6d34a68eab725689d7d4322695cd44c96da296d92a9a5256953469c5d594b74a53455a8a5656d92a5ad3bd8d3098aada68bd171260d6e29aab52d2b14b2da18a7a8aab45e6b33) (br 183 (k 6 11 0xd3a2a5a9ac3c29ad343e8a536ea45e6b3914d65d8cd719557e8a5356a2334d1d54abaada2965a4cd5f52d1348e4a4ccc344e6b47) (br 188 (k 4 5 0x4cd2d25a52db489a565b54d45e6735) (br 193 (k 4 6 0x29496ad49f8a9c3cd74ae6725) (br 198 (k 6 11 0x11948d2b16a2a6ab45d4da2ccc5368b7d098d3667750ab99a436d1135b6673509aaac995366633a2f25) (br 203 (k 6 9 0x2bf4525b254d496a434d0ad27cd743d562b49f43e9651d6343d962db4d1569baa7252a661cd65733) (br 208 (k 5 11 0x2ad0328ab4aea9aa5b0f58d2b123a2ad290a92ba945526da4fd219a97592a5b47) (k 7 15 0x22ccb0a734e1e34daeab45d4d4ac6ba576d28a5296b2d0d753d2b55d6d55939a6a2f3513555932958ab4adaf250cba2a6e5c92b20d3350c90c4c5869b0354c7e0cba29734d318bdb12afa33455d56d4b53526a3295434eb2d4b12b6a6aa4a33255599557c9595665d357528a9cdb465cd4ea0cb3a90b455b52d15490c953347)))))))))
(br 153
(br 63
(k 6 12 0xd32dd8950c5ccd44d556329724d296428b29a879166ca611034296a52a6b791a6658cb23e6a7526a89843abc8b25c5291aa721eab2e440932ad69892b4ca9464558ad4e69b356590f2b6069d)
(br 58 (k 5 10 0x22ca1af2d332c6591689a06585568b8d32a54340e9a9d03e95a9d69aee6ba9e899792759735) (br 53 (k 6 11 0x11e55b4cb762496d0d350ab1ccd2aca32610d325d562dce64d26a5865b7910f4acad4e5a653545a198d22f4528f2d8c82b6329caad17534a6a4a591e66a9d) (br 48 (k 6 12 0x1568bd152d1a6a1d3489cd4c4a329a943b50f2ac8b3652868ca9a9ade426a69c3c9f2b52b55b72c19632b69a4ae2e9d) (br 78 (br 146 (k 5 8 0x1570f307474ac2b5a651a068ca6a8f1a646a32a1) (br 154 (k 5 9 0x6a46902dc92a5b50f0d54aab15a4ad342b67234e5717) (br 162 (k 4 6 0x9f43ccb14a4aaad4d13f17) (k 5 15 0x25ab0b02ae892c4af24ca32a4aeadaa9495099296f2c4ad2ae8392e6b290a9246a7365)))) (k 6 10 0x1062cb4cb716f8925b431a6a1286c59433517145e8ab2a6a96881d152b4b6864d2ca4694aba96a1c88f9aa9b79))))))
(k 6 11 0x699529aa8495a3d7950c4de56a1a472d2a64f90632d5395a4651b7c55ac6ad9463da46a59970f1214ad564e972a9a6e2e537969312868b03))))))))
(br 138
(br 107
(k 7 14 0x1471ed7b5b85795a6b1ec8b62845d6d6b5ed53032ac51582c30ada9b454a4a2a62ab99b4c2a497304ad2d6523d85696b29699865985b5316295ad3254b555caca28a314cb35a93f81b6c15659ccd6a59d3351da70b)
(br 97
(k 7 14 0xc12b42c6061663e99250c0d3a2750a40d2a22ca315d5aa910f2853a4a95a5babc29ec1999b7351212546115aa9067154af4b6dabda145695b2b49554a2c4a9529709554a7606c528e96a8aa6a3a147815b4589074520695c753a2bcb11464c9629d3e92f36ca35153142890d8d31514a32c54a21edb4aca2d4d3360c4e9e4409564eac46da8d5ad3)
(br 142
(br 87 (k 6 11 0x13f13a60cd351d56b083b20cd39bc2c51aea5f93ab08a2d2da6b1acc2cc8b254ab62961b694b4fcab6996eadc0c69a0640d56cc85ad2d3518b3f55efb2b) (br 82 (k 6 11 0x304b727254992d314b55d3f37cd3b78b534e6eb0c2c52e6e292d355cdfb0cac98a5e9f98b5592f4fe8b03) (br 57 (k 6 11 0x4acb332c6483791f4b36d6ad31375ac2c5ac0c6097e124892a47917444a056a7d1a685a06c515637e1695a0695) (br 52 (k 5 13 0x28ac1196d31b6858922923891254a1c4b53d5640e8a40ad434d5659a5685a06c514695) (br 47 (k 5 10 0x5498a5bc0c5a9bedb0792a56a5696e62992d313a56a8acb27e699bf0b) (br 42 (k 5 10 0x21695b0455b4d03206bf324b70a340d8269ab469a06c5) (k 7 15 0x52d2b40c5856f4e94920d1e36e8a36cdf9bd8c5591e4e98ab6a6a658b1a2ca3858979589c95287ad45a966c921e64b15a66f8a90c95ab4e068714b58d3f37e16316074f0818ea2287d40ad4df305122d4bf0a2228ba409f4a13045b982952b489a489bc2d5b28b039c9924b)))))))
(br 152 (k 6 10 0x5752d102549624dcfa4dcab96b14304b58594657606950c58194669a5626f4b4a616ad12b42eaa649495e4c9ae853f32bca72ab20685cdd61968c92655aa5) (k 7 15 0x30690894c854b2747d2b56a60c2c56d8b030a95796e4e4a92c6992d6b1ab6a594b56ca356abc2b54a690afa5b3e2be5e909f40a92c54a750a53e99e967313952ab613b39a5a1da61a65b933391a5492da4eaa4272c5296daae8c5a68c54e8949332f2dca91e49528d5aaf15e69a1e061a4992a4b7659b745)))))
(br 111
(k 8 15 0x2173121698cd4af16f54d299ca42234a934d0b96c4c32cd336d312bc4cd5b4a673139ad149a95e8593598a8a262c989821659cb541484c1acae4509671318331172a4d154b251212fd4a12b54d1d192573516b7922691dbd9e09328d6ac5aac6083ace5214b56ab9156952436128e91a7e4b6969ca76161a74b0b5296730b4ae3f1d1a6275662cc9c859d34ea4fd155e304819a659abe621932d095df59322e5b3726e3adbc56d4f3265b2912d4c6522757158c75b7a6f4d54c27d534ea53252b69982ce66b2d2c8b56cdb9cd162643ca92d436d3b3948496d849f8bfa3a3f450d336ecaa3cde3ac5)
(br 129
(br 142 (k 7 13 0x2976f515610a3ab655a569d296861434b0e22aa8eadd0d6a6085591695a9422d3a950eab52b49cd6d5213a5489d519ec6b22cab254a58cb3c87857c6499a285beb264a8aaf908a2a76724e4693256a12d5152a2ed1d3925a9cd6d5211e90dbd390fa89a8e57aad82c5) (br 146 (k 6 9 0xa2abc9d0da4293b651ae89b04b515a909824e8c94846bb049d628a535cc52e56b33064abcc1628c18cb3c56945304b95653a515312e56b29) (br 98 (br 166 (k 6 11 0x4792aaf22c9736cb44a456d155e2bd2e850ea36dae3e8459b695b5cc99695aa915e528ada2a74988ada29aeb5) (br 170 (k 5 7 0xea5694b452533124254a8a36d2169b0c34e8ad7) (br 178 (k 6 15 0x579ae61da444a528b0c497332516d2850af44ca5969243265a6113725d2996ce451d459691b2128a5294f43c9cd155e9d1aea2ad4c1) (br 182 (k 5 9 0x52d4f234a528f3128ec3252b0b5c43d4abe8eac495b9c95fb48beccc752365345) (k 6 15 0xb094529f0f4c513252d74acc9d68c346887d154b2d0b52a4a5a2af2ad18d4652bacaf2516c29d0af4e50fa29334a662515ae53d392b74561df4565315151335c6ba34a2a965b75))))) (k 6 12 0x14f3251335c16a60d946116b79998b9232bdb0c60b5e520ab3fd0d192a59e1ae2e68aa325562ad05a8b136e8ab90b18c9a6c328a4292a5ac4d5a9d1926b8b15699ea5))))
(br 135 (k 7 13 0x294b11a69d33c599a695abc14f4f58d724ad434ccad4b4b133dae50d6b52ccb36c94cb68ab51829093a4b5211865794a9d6986b8feb9604d316f451a66da96afa6b315ac940a94856d55b5d31698a5a56af599b62146112996abd39484972c6959b69d0aba29b6a961b1451845b05863151f699963149aa3e53b2e96296b5c7d5b34db71d) (br 144 (br 90 (k 6 10 0x5749cdf4d74b555515253142ac9d8599eaa98b1d15f4a4c54b626b191f35e8a324c52fa5cc2e3ad3) (k 7 15 0x267135145553a3ab04514a3c952d8985d578db6b91351496a8a92855af685a56a94969ad769b1425e9fb4d4a578af2c229572d3858d34692a32499147ac9129c92ea2b04a91a6af133795bd0b628af3159f1d)) (br 150 (br 142 (k 6 10 0x27f4b44cdb4bc6de0d791162a4b5ad8936f0a560952324b95a88b2cd3a36d4b2d58b0b1465a93a9798b47) (k 7 15 0xb122461304156a34bd13998b935c91b6d13948b92bd1335e1628a52e64afa9a4ca8a40957815a53918562ad092ae4a2abc9aa66a3962c356a74a395a324ad4a6262a48b2ad0b2c5ae152ad2c4d7a2ad45888f6d9339788736e622bd2f13a9495ead14e9ba52c94ae260a96195e52ab68a16b291439f8b59795eab14397a3daec5)) (k 6 10 0x2b54735c22e569af6f3f8be97c4c51d298996d22658ab45aa3456a768a0a958a968993b45a6b146098a183474acc94e9132b52b35c6bd156b25))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, true), (134, true), (87, false), (97, false), (107, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, true), (134, false), (136, false), (142, false), (144, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, false), (134, true), (106, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, false), (134, true), (106, false), (100, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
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
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, false), (134, true), (106, false), (100, false)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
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
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, false), (134, false), (106, false)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2.main
