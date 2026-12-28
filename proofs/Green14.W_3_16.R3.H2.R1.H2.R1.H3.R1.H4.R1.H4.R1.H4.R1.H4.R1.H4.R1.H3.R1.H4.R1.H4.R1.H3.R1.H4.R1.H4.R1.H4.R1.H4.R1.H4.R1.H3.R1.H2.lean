import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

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
    ClosedState 116 238 (0x4000080180000000000000000000000000, 0xdfc764000000000000000000000000000) ∧
    ClosedState 116 238 (0x4000080100000800000000000000000000, 0xdfc764080000000000000000000000000) ∧
    ClosedState 116 238 (0x6000080100000000000000000000000000, 0xdfc764080000800000000000000000000) ∧
    ClosedState 116 238 (0x4000080100000000000000000000000000, 0x42dfc765080000800000000000000000000) ∧
    ClosedState 116 238 (0x4000090000000000000000000000000000, 0xdfc764100000000000000000000000000) ∧
    ClosedState 116 238 (0x4000080400000000000000000000000000, 0xdfc775100000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 81
(br 137
(br 85 (k 5 10 0x234b514362ecebfc3c2356b1d126ad0fe939c24698e5295e8308d4196a4723abf) (br 141 (k 5 9 0x9ddc57f11cbf4745f5519c95f61e764ecd73867b47152af9c32f142a8a4b27) (br 157 (k 6 12 0x10f4754735443cc9909299cabaa2a5b4316dba897a87875ed3a4e65a48529afa128d2ca52a8a45672a6d444694a568a597a9a2b5aaa912f52a2a212b12cd1d2b5aae1) (br 61 (k 6 14 0x51cd390ac6ad6af95f4761e4755d51531a3d6dcb2d74f28670cbca796ba3eecada8e3865f9b25ab591da7abe325394765f7b) (k 7 15 0x14120d0f57d4f49cc3aded3abee59262830fa9a9e57ce1a394d938d528e87a732f534a1b0ea8d0470c46d62b6bfade8ea534316ba1d1d4f147b5d4496a128ab852fd59272132f4771624f6b324d7476f66b)))))
(br 83 (k 7 12 0xe135c424f68d94f85abc70b0cbf0e135cc32feaa424b1a294342e4a8d21635cc320cb32fd1a8513b8c91a215c21ed5210aaf2c6868d8a7abe16ad0714650b5789ca36b2c66122b51943d86bd058aa57b6b89dc757b438e6578afa18a7abe16b5) (br 95 (k 6 11 0x8db5cc923a0d3096493b46daf2506ad7e76a9a5e93a860dea5273098c884a94d7085529ac8b14a3eaad1a23aa549e1683) (br 107 (k 7 15 0x5895e7d2226515a6b1c254acca891661a3c4456ab294a11ab56a8c32bcfa5b6fe328c3358a949ce1445664d24e948b6aaab0a9eb38532ceff3b5ac94d6e724853928f2722c5bf161947b45557bfcee3656c7b46c8b5b6227111a2b48d9daa6a7a1e91a3648d1ba8845c455193c941654a649154949dab64ecfed54456283) (br 89 (k 8 15 0x51d3b0e193adeaba46a393b43a3c708f620d160ad70a0e7627288db6160f76b42d3b388ad19c29087469c28338a469c6b6545272470b92d3c4bd116489d9be88a1691d6d5a87e5c92883474ad19ce248c6495f5063b4f65eb78b1475784568e8e99256b84a924b0ba7dfc11d1914ae123506bf883474c92b4e265c571bd7f23a8fada4a21c6f0d849d5e529c33b5acd656caf28a569aae13d94f18eb0c75313861743084d3c7349d2521ed649c8f5fd97adaf65ad2556cf773) (br 65 (k 7 15 0x21d090aaa522211aa59cac4ad2ac35b1c192a53544654a4491b2d3686f2c457b2452af4c72b4154452055e7094aab11eb3d6cd888a569c30b15e3e8af2b5c27b4e945354f205d1bc96a9676af42c7b429b343) (k 5 11 0x56e9e670874256aad9525598e61c752513b4969ead)))))))
(br 99
(br 137
(k 7 15 0x14a5792e444df499866b12f49d0e13a56a4e870cc4b25caf4196b28e6718b2f4989944493ab5872b0839787e20e86358e661cec35250aa2bed1d26238d62f85468e935799711c5f93c6c1f4c50ee2a8bea54c8998d89ea528d28496a123aa24398ee4994a9922a84a0daa2cf4d4951b49d433155aab)
(br 89
(br 173 (k 6 13 0x385093cb54b5aae412174315e8498652ab4424f2df1439e9be4f1be6b49456846aa47919c856a8a1b56b28715a6aa4ab1) (br 185 (k 5 10 0x11e4390635cac9592b30caf4959b97ad67b04b70a1252aac93a630b) (br 167 (k 6 14 0x2fb2b0992849d235c23e8e65790e8313b4f6fe4397c19d2f2c5aa36622295bf6d16551d51958d64be76b92b2908c54565f25) (br 191 (k 5 9 0x14a70ced63216af1cc5c93b1bf479095f9e93b1e46baba1e385472bd3b30e5e30d632b) (br 197 (k 4 8 0x2ad0b1272bd2530c8e64cdf2fb2f2b) (br 203 (k 4 7 0x1111aa58a436d37c6fae437d7343) (br 209 (k 3 4 0x15e4727693a168f) (k 6 15 0x85ae4af156859dc9da4e15a168f1272587a338e121d0616a46a872f51d27444df5c92f55d93928b68f28f20c6fae5251ac871733d2f927e38af30d2523cac9387117c88a5e6fa86b949657af))))))))
(br 149 (br 65 (k 6 13 0x258f68f24c8ca1d729d354c528421d728eab425ad537c6a9431170aac274a1888851f4b16a95aaf) (br 47 (k 3 7 0x508d65690e8f2bcab) (br 85 (k 3 3 0x25c4b9c525) (k 6 15 0x12f1e4870965095a0e24b14c3b5890ec324e4396c5095e0f2448faaf23cc323497324b92d4a1499ac4991e7b)))) (k 6 10 0x6b1ec2b4c541cec1aca11728eab42149d9dabc1553a4295a62837a74d556d3b579ec444d5708d557aad0743))))
(br 111
(br 137 (k 5 8 0x12b02b95a9c6b14e629ec0ee56a1abcad8af66d5b3da369313943cf6ad8a71be56b3) (br 89 (k 6 11 0x6c92b53c878d1bc851725791d70a127915e5ca12709ac10ab0d3d6b57d5795a1e384afa1c84386c22bca5428e12a6132f) (br 149 (k 6 10 0x6d5142154b2115e45a9c2bcb93c90e9708bb18e13c8a53148b9090e8f10e28aa125d5e2bd166b090abd067b14f62d635c94a70b1ab08832d55eab) (k 6 15 0x20d535ad1687a8e3daf655a1622c7b5ec41c2caba793f06b5ad835d67ea3d3efea708b15e8359c87a1d4f5b05395a62a3caf85af64990bad8a78d8af2d45ca3d5743))))
(br 108
(k 7 14 0x30d0921c8e97a58ae4a70a12d5628e8aa96a9d29d7b250ab564691c56a429022ad6222d432fd1329d7b1b1665389ca563ea3a8792541e449790f551e53a0bb3950c45cbd1a9909797e3c9d459214b15c87989927465862e51307a47c74d75ac448490e21cb144d0935d662e47d21d2e21d4e23b132132f2b68749858ae556ad)
(br 90
(k 8 14 0x44454b54ad16c5093aaf222a70963a95a8f06b8891aa086b2cc962c889c6c46cadaa1dcb32d6a1c4c1ae572f15f49e263b94e97c6d5a18a5b1fd1e931aa47853a148f499cc1f45f1cd1a09e3cabd8a1cd52284932344eb148f2a45b11a4793a279cd667b12529c7188a5e29c7735cbf8d91114f1b3d83f952a547843962a92bc57c2d276aa2c24c1d51a49c4daa8d86b2ce56538d520457973113d8591ac794247d2c51e24f130439e8f289a16b922693c255aab)
(br 78 (k 7 14 0x1ec932fe51626538619af7f10e58d6c3dc4ca79c95b29e869912b29d16499571b0b32feaad290a1d4c9b298a1fc5cc86ea51d5517f1d3268a04b368fe90cad39514c996c4435d0e44d2f21d263c83da1f1359ab4948831b622568ad30c764c897a1e3fab44be42a28ff1110f2512f424dac6a4287e6cf610f898f2439eeb61ec97887a0c7f3d966ad266760f64cc847f858a750cd78d838a8b1126556af) (br 75 (k 7 12 0x4ec7b12731463499164bcad19c4b5156a95a3b41cac4856707d260b1bfacf2b4194c0c71b1ed265593b1ed07130c53850a3d9321e51356a9c3da2249a364f47b45b5c3148d8984ccac8b6b94e47877234a71ed8623d56a9) (br 69 (k 6 11 0x534bd1b1216aa2292b2697acc0ee562c4a1558e2830388ea792153252b5c42a2252a9c354b1bfada162d5446b646c8dadb210af6acf4876b83cb5cb32c51e9588523d7e0f6c523d4ea9) (br 84 (br 85 (k 5 11 0x4c8fa1fd4a46c4c35499498f63e9424491ab30c6a12d5515723e8594bd4a629628f11ebf) (br 97 (k 6 9 0xff2b1ec11b134994e3dc6c958a73d9625f90f110fa0ee933f90a5091a15e3fc4cd72096b4bd3b1ed0ead) (k 7 15 0x6a9324695a57a1ca715a2e4968f08f3395a29d5f0b08f1d8da258875786f3b27619cad4794e5b10e898a398a57b5490a8f114bc8891b310af9e86789a5ead958628af5c8ef1323ca78da4c4bd5a4692b6a83bc4ca723e36630b647a22499cc44c7106d1745b1fe2697a4d5a21239acc7721c8f0ae3a9263f90a5090eaf6a81047949942af23d8a7b))) (br 85 (k 4 7 0x11107b90a2a3f889a12a549b54528f299) (k 7 15 0xad2cc3ca2a4255a8d91510b4183a892833d90b211fdaaa11cc2850a8da2442a122148a87683958418ca43b567604941a14d52b61642ce68da943c8d5296428a90a9915a529328db0c4be428a9434bc3e50d2f1d8c525e3fab4f607b4ad0b134f479426b64bc62c4d5b12d11e26aca434315a97a9e3693)))))))))))
  · exact (br 86
(br 82
(k 7 12 0x459266d27697a3b090da419b65362a85a143fa1e4988736a1230c8342abc1b657c54c569a5c6296e9118a22c7f2be2a4f48744e1242922df06f144490abb38927f244af4c828b3d51e3a85a834346cb4c463247612cd)
(br 75
(br 88 (k 4 5 0x49b5c849b29b10a4cae4e1) (k 7 15 0x1b2251c25c97a5acf4a1a9e37eae87eb424ca6479bf9f1be9fa56a1aeeaba1f910de50d9217d277517b5465a384a2385261569b53e86384b92f4b59ed9c384d396876384a2cd926959524f4d92772951e872f11a4c97a5ca224bcd350cc5649e4494bd978de3f88aa52c92f499578936fa1f130c92463a36906a30d31bd4f0ed434b65e2f9be2f449ad55e6b922db))
(br 138
(br 94 (k 4 7 0x4644091e7f43c1a90b28a8c84b64df) (br 88 (k 5 12 0x1e52d46509595291fc4d8e228a3285a8c8522c4990a45b4c4d90ed9) (k 8 15 0x4b45493a2dc84a4c3b334a916931152cd288a31c4a92bc810d2c52e8c32d45453f505be97b34eb2915248aa257aaa32a5a8c84bd5285aa28cb346692254ade829909d10949876668b52d9488128866b3b293a9410b4af2745059a579267536533711253ba32b485052d66a64af25ec3949036511334a122bd334d21697875a09412d4a928c9d9d897a26a92bc9d4c90e2dca9a6896e54b8989a6d145498a69a17319c8a6a8c6fb6e3255d6337d3194894aa42053649b4cb746612c9)))
(br 145
(br 61 (k 6 13 0x24c9786643aa4792149d43c87ade54926d9126b506b20e7e97a1ea305f23d9a849c28b25a5aa1e43d52af) (br 40 (k 6 12 0x2a48d444b723ad315266c646690ae12c42a4df98a3a6199a8c9c2c519a96c2c172d321e622f4b18cb64549b222ce1b4a5b29) (br 47 (k 6 12 0x12696893b39ac325a6459e41d529385264d93261916cd11e6fa1c4d9163867a4b6ca3858a425b32f25e6f95e4be5adb) (br 26 (k 5 9 0x66962c5264a7a5e6fb6c4dabc22c9b28c7634d51186b7316de24487499299689b28d526d) (k 8 15 0x10acd4249122c9d10edf25ebd92287abc22c9d1d93249b643c98a42aa46295eb50878880ee229330cea37d4d2631194843c4529408876489330c9b4c843b34854b48b216a30cad9589b4358996693d5fd2b3665e37cd76d96230c93204c9264b13682c64a1236cc52647622c9d37caf2d6de445094a65a514852d4c5548b7204c92c499368643792f36cdf1d8af2d43bb79292d65a548cd4988b5889330cc92c44da64da27)))))
(br 152
(br 47
(k 6 12 0x594d9544910cd9b9ae1e4cd21cdb4bf363b0996688d848996c93d33466b14b75aa4c69a7242916314b75a944314551d4ba264e16688b3c8852d50ea92227097aa08db44539a3aa32d0a93f9230b)
(br 40
(br 133 (k 3 6 0x16adf28d4f1bc8f) (k 6 15 0x19a851945499a7511119b1d5367ab52c52511d5496ac508f24c872a6223290a3491a4c97a5891950c87a6b6422c2ca15b9315251954166aba465b20873490b753655d3356b29))
(br 33 (k 6 11 0x1e4992148b24ca921eaf0f2359b643ad4cd043ad5518e8d3544c50c55a922a8ca5022e88b36562649326d) (br 26 (k 5 8 0x8522caf25230ad46da3aa317a4cb642c491628ea1d50a4f551a2888a1c8ea04453256a6d) (br 19 (k 6 10 0x5d4d9867f22c8796aaf10a5aa8c3c8ba2dc34a4cab3a8ab4088b28d626484659a5795275194d9495326d) (br 12 (k 5 8 0x2c4c92042e96264a1c58a5aab264519165799a234813256a215522bccd2d65a7b) (br 5 (k 6 13 0x184c91a4812642e946a915e5a946204b11d4c9266de8584c9ae3bc2875264ab498c9128b14ecab26551969526d) (br 61 (k 6 12 0x7f264794b49318a2aaa4850b926cfe4295249b6444481559b649ad443a2c64ad2a2a1e0f245b6c93324813156aaf06d42a4a4a5794f4d942d6aa3) (k 7 15 0x43ad519948ba2d519a68f2a09a488861444a95aacaa68f251682750b58881e88ab51749194a04334a93aa82084452056a32c743352d4d90a43916215466cac44991643b24505854954566a5a489be549b299)))))))))
(br 159
(br 47 (k 7 12 0x2a52d424d91261d89d2d4a242e5a6b21616b1d2e4af2f5099e9e41263f93b1d3a932a0822dbf6308b6fa4b1d42652116df445c2cd2525a9b2858f62572936449c2dbe8713b55b168d92951da5386572f) (br 40 (k 6 11 0x2a4852746ca1ecd2865ba1662ad49486f8e8cd41a8c8b1554952d5354588911b49695955d35cc34ec2056a64a331d94a8230d4d14335d6a929868cc76726d) (br 33 (k 5 9 0x5a9ad2f1e44c9c2cd11938529889928706fa6c9122c935586f444812c4c943925195326d) (br 26 (k 5 10 0x668ba43a6cc324c66a2c5b15ea325a4b6526c929b491d9c896c2d47a0929a8a126d) (k 8 15 0x2d4438cd1928717536619fc4097a8b1164e96a5b1113250e5e9c2a3040a4cc3324b13a86199258d8d09948c92c67628c934445d204c32c4c94398525284963434b4935585493a7530c9351525195326d19a359461ac4cb352f2126cac4a33682c3250e3267630e522c5564c8a322c578a69c3114a509515462dd0c326aaa290a5a98aa921e4ea8a6696b2d3d8643ca5e1fc9322d9a358554a485494b551835a4cc92c45798648d34324b13aca461cec8892640962ab0ea928ca58a64da27)))))
(br 180 (k 5 8 0x18a6cc44e15042bd7f43ec670a132925e3672a544d9a2b022d4929b612489c34d) (br 187 (k 5 7 0x911e48736d132c41fcd951edea79452d48736d5e7b) (br 166 (k 7 13 0x1529caa26cc746192944d6e2e96264c24a8a83452445155e22c5b4e9462a5395145b99246c256a35c876c9ec2356a23db21a51126462b24b13690c222a0ad4bd3163a34a266b9867094436d2f53c762d491499522a4933d8a25f) (k 6 15 0x6b986a3dfd370a2c7541a1a56c1a768d93ba3929504a2d1f1e384a3515094ee6eaf252a08b79d93baba264b525506968da6f6f24a2f86e2d5614955eb7d3c4b5299c89ca8e6cc752da1a4b0f))))))))))
(br 81
(br 90 (k 8 15 0x9b44c5eabcb916e26d7a2251a136b72f416d454da34b214546a229b334b92bc8717c745b51311a89ca53664d11274c98b688ca6864a55226d135b89b21d132bd62111579bf4309357a764393729234a92deb62bc89aa4b78a894abd3b2629195f1d1124e90249ae616c908d24729455365484eeb69b1cd6e1845ecf49d2c48925cb34fe870f094b24db4944e523949b28d46eda888c948d115ed525bc232de551cd8f11d3f87f3f24a8ac3d6ed7) (br 102 (br 72 (k 2 2 0x264e1) (br 107 (k 3 5 0x27e87adc47c6d11) (br 142 (k 4 8 0x51465494196aa22a8a92c8c8924b31) (k 6 15 0x4eca2caacb234fc428514ccc425099444f6551946f9525796f150b11ecca891623da226d132709155ed5444d7f97a4a263474fe870f)))) (br 94 (br 100 (k 6 15 0x5155549432c2c5d53912f4d9c393514aa4e47a23281136859c2511653a514a6b850b308d24b4e23c94211944d211e4872acc53315) (k 7 15 0x13ab921c8ab8440abc4b89d4c95e1bc7b49457d55454545c9449741ce41ec97428af8a88511685acd3f48c579ec9724637caf3d92e551727087b2055f551c253c974d95e89c54579950747226a1ab64bc98d0e762867ba58b73851321cc32d84a43b56cf6852745bc552325d3626c8745c3c27521424d916691cf68a486aa136d942e4b1d)) (k 8 14 0x46d6c7090e28cfc5f6365ba5e88c8c4c8d746acc9727e919665d49925285ce511469b46197e599292436517e9d16e5fd4434dd448b64b142d1a651b2488365865c9ecb34e85fcf4619725f9669d54498966d92a8b6a869d544b13684e9b28d10eb132d1417f5122c488ab09172619119fa9a919669d948a69669d858c32e4b36cc9430d1942d924c8c37088c8fe85b2463535292657e385671510e43d865f8d7598d726c911ec4b87f23dae87922c31226bacc6ba1e43ac448afd1a85))))
(br 136
(br 100 (k 6 11 0x1212749917ea9242468f24e85d23479548c52dd435c54d5ad1c5494d5a8f26d90f5b0b534d6e43ac4988af1c53135cea4c86bad4c52fc9db89c30b2da708e14e9725a85b962b55766329) (br 107 (k 7 11 0x36458a4289aa428b194c8478fe996289921d520ca6d58b341e48744cb16ca5a25c7f22d528d272908b15792e1d4992c48766a945bd3f2bd296998a2be163d8a3dbc5f1373f5b89b95eb7b4c7b2c51eb5) (br 65 (br 102 (k 7 15 0x21c464a94c9723a90e558c52e4a95b8991e4a9286d22deb65106ca647521cab2dca33f1b254962509291450a6d0ea5c82d93ac54c9c216c376d90e5596e21d5e7b2d21c63250962248d227e8d93ac52fd32a5) (k 6 11 0x2a4873840ea47a1c995c956578995fa745b95636ca92fcb14d854a6cd28e8b1579c2c510a4b9a617245cf5472acc52fd212bd3aa5)) (br 142 (k 7 14 0x15513a368ca6cd152528a2aa4acd1325499ac513a3088f144872659aa513a528a5669432dcd35a91950547c68d32bca533469ad4bfc18b5bc945232a7a8747b7aca28acd28669ad6b652cbab0a52acab0a82cd16b5d08750cdb2fd6a46b0a52ce42fe4659a9b21858992a58a75) (k 8 15 0x1693855b119c4d1529242468f2174b1235524e8b90afbacc45cd156a15e2a91731137232324ca94ab28a4c6b73f66d1c5c89d4289da29452bd8a52851e8669ad45ca349d5e45794ac518a8da275b04796eb52a452b7e630b4a4eb39132668cd4e869162af0f636b34e16284c902c52772a42d293664a53caf386aa3352d29b21216ada8f695291b5b4629433156a116cd235524f50b9ccc42bd31242cd85ab62ea98da68f4f0b53155253d264f57f1318ae13a88527595554a52265299a70b1414a5cad4df25caf2a485ce66219b0b56d47a78932fe26334c5709d45f2b)))))
(br 111
(br 135
(k 7 12 0x45498cf4d92564c65eb092f8ad0495a5eb1a7aa59c29899b292c64d96b26d7ba79660f6a9a6eb62ac9b56e874709ea534b51d2f5fc22e971313669d0e6250d671d0f65b8bd2dd166992b5996321eb723)
(br 72
(br 70 (k 6 12 0x324c544c2565f8ea9ea2a1270cfc6ca328497270c8c26cd6559b69712f4868e0d71317652b310ea5) (k 7 15 0x454892acb911655acc22a59a6436a42755366236cbf44e5219275192815797f44c9748c3591689a56b31863a22690acc9770b148993270a1410b293a929225153489d1e43c9b52325262c55322ac8970b34989724959a8e91d409291134742d1564ad422d6e709592d4af3244192655afe16216bf24e2a0ea90b24a13858aa5))
(br 100 (k 7 12 0x12316a26e5e46d7b4ac52a6e424dd7f4ae9613a5a8eb43315196dd1c52e8e51db643a275b18a5e86d4b47f4e8551236dae4a6a7e5ec7454cc56b29119a28a59894129b29898bd1d4a5275c22949d84c54252b52f49d5791a26e3a25290ad5724c51d564bf529c30b) (br 58 (br 163 (br 102 (k 5 9 0x1291572f46c91d3c48d45a7dfc2f65e8d91bbacdc8ca529ba375b09b2bf3654cac36912ad94b43) (k 6 15 0x9d2f4c513a5a9ac3f8b95a9e484a3a3c9c20ef2e1989e35966a7a56a1cbc8e94250d7a4689b2e56a2846525cb552c848e9722de1224d5edb)) (k 7 13 0x22a4911a6d232a0d147f28292a428ca9a38565a88a7ab72349616848aed8ce1426535525e4f50b4a54d294a2a090b50529117235f841c2d2f16f29a18b754cac2f4c59792145682424b994ce4272a0a334d2cc53efa8ca833116aa2cfd239e846b16a25dca7a36486573115da7c8cab9415acfe1615e45cc50b2632f4acab8cd5acfe531d)) (br 65 (br 82 (br 133 (k 4 8 0x9b39b34af1fc53f724c57aa69c2851b49d) (k 6 15 0x4d91a44d6e699c33d27a9d09b3868e8ea478d0d33852d9ede4426aab189b36e8f6f19a1b49d29a854267b652475b212214db274a9b368f5114148e7abf839a26b72fcafa98ef1519a4e8dac5)) (k 7 12 0x5e9545d0872bd7b150b742d7b2513a4c8ee549946d0b71cce144caf5e9268508923323112b75e8891ec455143c8e64ec55322dcaf70a3acd02ea64932dd9a57902264931263fa849d205c213699204612a63a2bd7ac5089a147f2a572708894d90e8d)) (k 8 15 0x55c8a9b32f5045ca1329052d345bca5414d88d294e1698469b49955cac52a8a8a98a2654f1329b2bc8b95d1c3368a328bd2748d928812f44da356a2465992e3f93a992a4b52358a4a492a8a5acfc6289b2bd6b4d147a7a57231024c9533128a4e99a84adea8a8e62a94b217a66d146509b46ad446a172511ac519a4381ac7ba7c8db659d2b2fd562dcc569926590985acfc9d1b4892a2a398aa516351e9e95c8c5297240933310af3356a3290b9293da298a3d1094519446a172513666ad4c508d2056a32b0aa290b9292648d8a2acbd529645f1d))))))
(br 91
(br 84 (k 6 13 0x933a97422ceb7512142ceb6150c22ceab125ea1906bab84b2a8a1dccb1d126990ba3c9628d1325fa5258a1458a3a6491a3d926b5) (br 105 (k 6 11 0x7922c910792c5ae89922b51292c51a70a1490a12484b54267a4e52b43cd78a86ddfd3f85a941d48550d255a9220e33d42d4a35d0f588a5245c22963acd) (br 108 (k 7 12 0x5148b1ae58994265224083ba44731fe3a9483da345d45b144693f22d0994848a34d74a69a58a145c8be8988344dae4d89e2fce6424d73f88d08f43cf290a26d726d16bd08b448d74c922244998e8992e491948d743d62cd03ca6d131cccd8ea728788e9029491a8b2c5aeb5) (br 72 (k 6 10 0xdb1d4392044da26c90691d5122fc748d294949169f9595051d4a64a1e4529c28bab8a54fe8654c9f9dd1d8d9291d572cd) (br 102 (br 135 (k 4 8 0x12b106318e62da6c4d9ec455325a94a47aacc3) (k 7 15 0x4ed2f2ae97a872927f0b14a5c8da5a8bc4c9725a8f497a52590559fc4f2768fa19438d9131169b30e5e9fd1c619252f9161f8fec78a55f8c34789323c4f4fc7f22e5e178a1d1cc346c7a4fd2f23d072b03c9b53148c3fa25320e2755a8449c48c975252654a1e489495731d15724c9da6e8bbf8a8d5c278fea0cdd47b788b2649326e7e3155b51d150bc4f4fe36d7)) (k 6 13 0x4751511545c3c4c5459caaa17f3195a26252bf4fe3a1bc5f4852f47513648b187a6c22b4d5c5292c4eaaa9924fcbf5dd238ec2451e1217e3fb6e72958bf8ea1ea5047a1e7922b134596f26db6d7))))))
(br 76
(k 8 15 0x454915349d2141ec8f52c2ce114a59885385274313736cbf27617251c32f26c6b96661936bd0791cc851b48d4d82858a3697a12ec55151a4dc75864384be468a92ec52ac25d8ac32744bd1362acd22272c51fc8d2724396246a6c619624dc6daed925e4397e1ed860f28a8f69b35c910f64b9232f50d8a23a3ca26c5324af0836295ebf1aeb18d87f2cc6320c7b46aa44a51da89290f250c758a53cb5afcaf858a923a85a825f2164f1bc42e3a26d7aa0afc8c891474b1629528f1413689290abe360b31d4ac9143c5797e9fc6e8628290c55232944954598a7e52d0c5051d4a4ea2aa86a911d98a422765214adb46c9ec504f6296257b865ecd)
(br 141
(br 66
(k 7 14 0x20c35c832454b3b234246d74bd3faca72a3857b5c3db889f91e6d8d73bc1a56b12de9797e30ccd2c682469d43658a4892e4e9522451336d6a42d7e34c6dad4bf528b5a08af294c34e52b27e57b5d634d08330c7b36e324da1614a3d9fd215155e4b8bf4fd3951d234bdb242c9b22d6abd)
(br 56 (k 7 12 0xba669b6cbaee286bdbf8cd1e66eaf1212d55e3247936cff6f14324cd6548f25059b3f079174cd454d94d8b53358a54cbcadb2e59d5b4af3e424b19b896d9c41cdd4356ede1628acec752ac85a46bd2471dbf86ca2b2b2a65e8f) (br 46 (k 6 11 0x14a3f85ea954d4be42b4abc4989b6491aa907f4bcbd62a2ad911db3ab623b67cfb2e488b12466e474b156458d3583092669b2bdb7891a16bd1239d9571dbf88d2a65e8f) (br 71 (k 7 12 0x5ea3b6756c56e8f97167126969875b4ae8f9f29aa0963370b89233b27696d1c54c76ce2f54d29b754966e4ed47a1ab76f08aced0b48d7a52923246bd296b22173151ca398666d6c84c8e3b7f0d96291d699532f) (br 102 (k 4 6 0x25ebd15e2fa5ea09d4a5) (br 109 (k 4 7 0x1fca1a6e8ca16af3652f) (br 137 (k 4 6 0x28ec924c579b2548ff6f18a549b32f) (br 151 (k 4 8 0xa38f29b314b6c54d92a537) (k 6 15 0xd905aa6cfe4592e4e9521fefe2f8de2f48324d5e790de578d935cf43c90b4f55e170a3a6eafbf8a9366df21)))))))))
(br 146
(br 61 (k 5 8 0x94992c50db94ad51508557c2c52a1e8eb3491a5ea6a3ad9) (br 56 (k 6 10 0x42d154a4c51435e94aaf27443c919498a2be16b510258922d917a52b344e99a5a929a1929699292c51a4748b2449d2be168f) (br 46 (k 5 10 0x4546342ca5314535294298ad3244578af47a745e94a58a3acd1a6d9) (k 8 15 0x295a63f8b16291a85d5c9c93f958a54889101a1f4319a84a2a629b32f2861a4d962875295a610f292c51a34c8b474910875aa7443a426d962af85a3c4696235db622d024548d52885ced3717cc322a6ca174f2179f246b3abc949b28acbcaadbd1e648fc34cc542eae3150bb58754ac52a0c9143e864a543314d99786cb14409fcd316a57c2d1e49093294c9628c64d852a15a6474bd2c59a1228791f290b1325a63198b155a86296a81474b16c8bfa3ccd2fe1653))))
(br 161 (k 5 11 0x514a998a3a70a9a84cf487922d912b36d5e5bd0e9dca4122db20cb34ad5f47) (br 155 (k 4 7 0x15222d5e8312969a8e629c27515291) (br 167 (k 4 6 0x54d1c54c5441a463a9458ecf4d9) (br 89 (k 3 4 0x234e12a493) (br 191 (k 5 8 0x2ded9b56bdcec459a6acd8c9da0c564d324ca957891d649361a772b) (br 203 (k 5 11 0x14c6b14555d4b51e624b93d51c9352b268aa472b) (br 215 (k 2 2 0x10e83) (k 7 15 0x10e57a0c66a2a5c8a2215614a56536515699526288d2e515b6cac6993b62884d4c8db697216ad3314a95b4b995eec43caf41f1cb5a1ea093ba6b26918af8a97d21ec1ad6a0a973125d47684a564d2345657a3))))))))))))))))
  · exact (br 89
(br 81 (k 7 15 0x20c913246715c8729e39a763383d9dc9e2b91d2b50e5bcfc418a5385624453a6c9bc2946f2353a6c85c94a70a0c70ab5628f276a3ade9fa4e4549121442a94ad2d69e57d6f49c2e14a832e45e2f43869e8115c6f2648e1c4b9cb8bd1bd1129448a653a106a52d512af192294af49d060b8522774327264a3b4f49e4a3666ebf) (br 86 (k 6 13 0xa9274af31c364c7379432d4c716a7118e17578d92f8af929066b13153d369d9226b8bd578af35e7a7915e1c5255a9224c527638d6445b28706f6c93a4798eb1) (br 91 (k 4 6 0x913649bb4c5496235e436f1b33f093af5b2bf) (br 106 (br 99 (k 4 6 0x2be4e7519c3aaaae116a54a431d) (br 90 (k 5 8 0x11d9ccf48e9ae87193594a46ba3abf0af5ca4b21) (k 6 15 0x21cab8da909bc588133f0832e6428f10aa8a9621c79369528a97f17f4b0712e4833db4f4f0acc4ae6aed0c6723c9da5296dbc2643fbf87520d1e20e864753b35f2223d734724a9dc9e42af))) (br 136 (k 7 13 0x484484b12fd4a62aa449d1dafafe3797ec71024f4bf0c242c84a952abc9e8f2588b914a4cabcd390aae3851d26f2763a742fd3a549323e90a989625c90e6bb6414aafa79472fd2b988bf9381d52147b26b949443a423c87a718e9ae48592b5) (k 7 15 0x1dc5f2fc6f159a1abc14aaf22c9d31c43b657e2734f4ed3117e0be9f1da5898a948d909628f17a58894abd0a4e9b26399c53e963c8aca1d1e15e47a948d90962711594788f438989aea5234c9909ec23ebe1e4b1bfa86b78de4dd275f89124292a4e5ca7a9d2f55e2fe4795ec8c8441afc872c5521ae1e5229d315b299))))))
(br 95
(br 92
(k 7 13 0x54adc3ab7c8d926853545a9b22d45ab546a97a851af4bb498e37cb7444d5bb962891aa648ab264a3214d52d67e0d73f19aab36eee6d19a2a888a36cd3a925368fa2a51a224bd24ca34289b37c8136ca35acc4428c9475461399d9325ea8d3a214a363821506df444b72aca35489b24ca35aa948893263ad65196b28d6e52d2b4dd4f929aa27e8328dbf23)
(br 146 (k 7 12 0x273273348eaee53d371bf772ef939c992334d727327b4a9493a765063a4edae1b49d2d54b4d0d92d5ae2c4a52f67252d5146d3b1b29caa34f8e99331192146c92dc879d93b52862b25399883c99242abcd96b8a54acd766c549ba56a5a6216a4e89f676ba3a16a649b3315452b45541192aad2e9f23) (br 155 (br 161 (k 3 4 0x1539ccc4cd) (k 7 15 0x1625ab5d3b4c4a52a45355d52c5894a5ad64b4af74122cdb6b941aa9931b083aa992a30d7296fe22c93c98a6565274c6362b2a9cc48753d274784dad4d7294a95b9473910e9184e96aa6c9d4a2a739988d9246529b6b56b92b28d9b11116488915192b2456a28c9ca44b5a7a7629445ad5aed5)) (br 65 (br 200 (k 5 8 0x2aa3698b3f3549d8cd4ee7e93a949f99a6ba4f231af15) (br 182 (k 6 9 0x444cd1238e8a54459a2cea52be62df0bd4d99a6f8cd52962b713f5657557b542954d48c794e9b244a2aa3) (br 218 (k 6 10 0x13f4e42be574f15f23334d74ecb3c6c51c9c14a5ba76cd3565637d1b3552214adf46cd55e8af4c4d73362b7f) (k 8 15 0x23d23444a30913567e518da4e54a91c749194648d6e88a36cd090c6cd5b3abea7a873b35c8891e5ba3651c9c0faa9274a38ea4e5351b44449cd63fa8c9d27ea7abedf529113553b0676f92347a234f28c8ea369dd7c88c9d5e236a93649d6b88aa465d5599fb7c9fa866ba7693adca7a3b611325ea2b1b27ea992ba1a7b1166dfc91a22518c53546d295238e8a32dd1146d9a2dd1b9d9ae93898b0a44a9a9fa466515e518cd52af45493a579b227e9ec459b2b32a2dd8a428dfb28af28daa9115e989ae66c56ffd9236889aa47967335be5b91d53d27518a6d9d3b2bf1b29a98c9c4ad27a7c8c4e546a68d96fa226acfeffc7)))) (k 7 15 0x35ccd1ae9d93b9394f49c8628ca34d24e8e8862899b3f1be889aa5b849e9ea1ce4c951a948e9ae93c8c9d9ae66c546a92b2bd7327e91a5666d3dbe37ccd5b899214af2f4d52be295676fa5629a4cb70a5236b262a224fd2b59dbe1fa3624d6e31daaab15e6cb6efe24d1b2dc4fd5ed511d9fb7f225f)))))
(br 107
(br 91 (br 87 (k 7 15 0x5cd7b4ad3b2e6334b152edaacb9e9dcdc9de5c9b9475e93294e3c4590787296b98750fc8eaf4994ee8f7f27291a5a95a761265aac4db9bddc32ab49731b5fc58d35254466f6f2222d521a68b5988be24e462c4d336d4b27) (k 7 15 0x4f34ca91625a9b6698714948f56c3b079549226ca0c731ec4ca4cdb14a58926d33fdfc4d926569622643d94a44a6c93668398b69b294b15a85899a3ca0c419cc935489329452926b169899294d336c52a6c930781fd9a6c96a90a2c4d9523f9ccd324cdb0f8931ecdb1225aa6c5e29499278b534c5a9b2b136d1f6f)) (br 105 (k 5 9 0x14f1fc1e4cd5687b888318e7378dabc243a353d5e8f21c8b) (br 87 (br 141 (k 6 9 0x4ed066ddfc9b27a9cd6caca966689b2d4631cd6233f730ed8b6dcdc5644eb6cb13366f6f2d25a92327) (k 7 15 0x830db4f4b51065cc85aa4e561534cd5689bd2ccd26edb4864a093bdd1d834ad5b58d6f57c66cdd93889ec1a8c29eade0d644a4c7b1229b20f4e18ca79ec732226aa0efe2c4cd13193b6f266703d9127926d7a24d725886aa4b211ab3d14a8aac5062c56a8f)) (k 6 11 0x1251b22b8ad37c6da70de2390f5719a4893a6c99c2d4a52b4fe7b0ceab87e2b4a53dd7c4c96a48ca5569aa3dd3c22c5890f250731fd6243cdd6a0f243ad4b1388b12b4b5099589c5528f))))
(br 149
(br 77
(k 6 10 0x24a4c9fc489528f2623372649686af098a953f5c96a1325596acd4f4a1a8f2157b7c56d15479572f8e12e51d0b956ecf316f99350d5ec70a1b34b59f98e4dd431633f51d5e23a2e6636760dbeb7)
(br 53
(br 99 (k 5 8 0x11e932bc4555ed52b4579ec49d5ecf8fe56aac66a62df) (br 105 (k 4 7 0x2b42b6fe57dbeaf24e57a3c8b0c54795a93) (br 111 (k 5 8 0x244a7a7e4fd31454b24fd15c688156511b0aac8b) (br 69 (k 2 2 0x910ae8f) (br 108 (k 1 1 0x8f) (k 6 15 0x8f0d54446357d2716243d3c58a42934789333b263874f57d3fa19214f49095f2434f47a0cf616b113545ca6556af05093b114955607b50e2292abd26cd))))))
(br 99 (k 4 7 0x21cd9a4e43a4c49d474c526af1ecdf) (br 41 (k 4 9 0x5894a264911f85e2f8de2423cdfcb1479beb7) (br 47 (k 6 11 0x90aac4851e9f9beb70dfcfb06af13c5e99220d6e7915614b11494264ad2a4abb3866df5b95ecd15687) (br 91 (k 7 13 0x15c670cd429626c8cc66a423c8b958b1f6711548d9a3691a488cd2c5123f0bc6f06d668fe3c8a5589220a6a237f11e8fbb90abc132cd474911b4a107f66a94e651d5edf0a52c64e9d890963474dd5e8f) (k 7 15 0x334d91fc489b28f222cf8dda43113d890a7a439edaa5683fa4311122d52b68616b3d1065ab225eada4c97292c84870fe248ab5aac51eaf06d11eb9a86afc8491419a329eb190e8f106472628a91f8d58556df0df579161bf3d2232121d1ed3)))))))
(br 155
(br 59
(k 7 15 0x528f636516158db21946b71463db1c668e6499562ad461cd272ad8e4d8cd699fc519066d9a64f17c519a66d93b49efe8f1a651927478bf5f08dcc4e156946489274c672648ab69cfc13d464793f559a74f)
(br 71
(k 7 12 0x28cdb16f2be624f64ea79c2ad1b622a52ced4f49d5b7f22a34d0e519b7551c22a3199d91153662a7d1c5291251d5b54cb9b26c7b06a9b5eaf0b136ca357b677f9895b4454d454519b669cc69e29b3d21ca32c46996f5b27a58a94aca9aa9cc64f39)
(br 47
(k 5 9 0xb715e7913f5b95ecd21cdb27aa5a9e2773d5796e15ea7ab55551d9a439b69b)
(br 41 (k 5 9 0x588b2244deb724c4896a54946334fe9b13d4d9475f13c26d6f3f) (br 35 (k 6 12 0x50e7ea6a62918b13362a50c9121abcd336c57adc4396e63a9e6d8cd19ca34ecdb37941272aacfc91262669c2a7c552316e51932890cd5bb26a190d5e9b) (br 29 (k 6 12 0x1fc8753c4f0b133487c6af6b496aaf0af4db6c2d42f4d89e5ecb5578cd3fadc57b4caf8793355ec7) (br 23 (k 7 14 0x2d22c6f63f922af3642247b57a8cdb0b12455e43b4c93a7624458a8d5eb713b5ba7e439266f19a639460c6218dcc1e8c385833d91128d1291e3dcf0c92b4f2509062dc376f112a6a2b5f579692d49128e9e19a58abca39f8b72a47f4fcde9b) (br 17 (k 6 13 0xb1519aaaf27e57adcdb34c0a33d906398fc630c73c9424199c66956575790e146af21cdb3783c96266abca31325299a43b1cfe9b) (br 11 (k 6 9 0x34c2b8ce36cb128d925681f8b13390e6d162a341abc106649b4a32d55e364af324a3146835b9bc1b4a3578de4f) (br 65 (k 7 13 0x334a33faacdb111668a593898efd2739a764c4cd9fadc8753c53d3f559a64f06d1fc3713e7a5190e1aa42af644c6c6750cb7112a35894715b4322aaa95b1b66abc24e88dbd3f668cd13c668568de7d595a491578af9e90e3644e8f6af518a32ddb66f) (k 6 15 0xb70518fc6310c1f3d9262246d10d163985bb6ca3334ae09a389e4ab284ceaf21c3d8cea38339e4b13348b57850912c95187933487639fc2b59a489b25187b09a6d2255e439b66f)))))))))))
(br 161
(br 71 (k 7 11 0x26caf2dcdb15b8e8af5be764b521709254769ea513b2bd4b9324a2c657c74e14b53bada2457afeb7a8e9d92157525a7d344493d4a5c24953944519a7da42c78f2bcb1dfcb1a8e48dbd722acdb2bcb75bd062eaa8c757f5c64a16a52ae57f091559b64855ea8c969f31) (br 59 (k 6 11 0xb92b4b513153d5f2946f1ed36db0b64fcdf398a51ed3f51d360533fa0e76b71065fcfeab0a54c5bec7) (br 53 (k 6 13 0x3f8ae43aac931bcad8a5bbad2a6a62b7a7e4c44e90c915dc88a32b7da45552590d353fa788eaf36c18e519566f9fc5721c6f4fece262a694b25088abe629f94ab9a780e22fadabd4f29f312972e9b) (br 41 (k 5 10 0x470fc5719c6f57d36db2ee39ace0ea9494aa6b7d3f4d87f13e76b708711dbe1f96711ebec7) (br 35 (k 6 10 0x11b4b41fcaf53d733f13fd78dfb3a9f315359114f4ee9a53e632519a7095ea7a9a1ab294b67e21525988f683) (k 8 15 0x2daaf63c6f57d574fcafa7f5b0cd4ec1657292cc4fe1778eb7d5f438a516d6e146b736cde172adc74c958e7f670ce2b65cd7d5f970af21c6f92898a7eaf10edf5cd3c4855e6d8af5b8de1254754aaf37cdb21ebeab857956b6cc67e316bba76b724c28cfe6faacb4ab6a6851aac5dd57c354cadad31ba3ade0f644a8e7eaf36efe07f4d8ae37b6c930ad354a33f8bd6faac8e94a9f84494adf1bd362b237edd3fbb837dbcd99dadece0bd43b7c21d564993c6f17724b4d2333190a7e1ab214c466c96d22254628d22af0dedba7a0c29e98c84a7da47f57811298c85691fd5e33bf9b655cd937caf0673f5b8af37c6f4fcdb21c2ac676f8ae2d55e37d3cafaaea7e5d363b))))))
(br 77 (br 179 (k 6 12 0x1471626c9469fb1e2f8cd28dbe47adc46ebeb79476fb1c8ea8eabaa691b6c242b95b5256f96d495b74f) (br 185 (k 5 11 0x6fd1d6f19a6da529ed7cb7c9c55829a8aeee8e91a4ed504ba5a4f255796326290d1dbf4f) (k 8 15 0xf6b7abc6f07b18d466d90f5f07b51cfcdf23636d3d535396fa4eab8df2d23f922af21e7e52ccd21d3d36ebe5f2aa8eaa64c4afc768e9d955b78dfab89eb1cb12be4e8f05faf85f9f93f6f9dc134b94946720d5e2d24896a88abf4e24aaf47819e4a888b92c5aaaf51aae1113dabc5f55c8f5593147521262add2c8ea2aad95b98cfdbf4f02fa36c7afade5b93b54d1b2228ea374728f875dd6f49d5e237475bd576f8ad92598a2aaf17cada2adfa7e5cafaae17e7e6fb2e37cee28d5737e9f8b))) (k 6 15 0xb50b95b511496424388ea2a90ce5414ee964445c96ad59e8b558abc5c922d91479089248a965a8b552d562bd26df24236922db17a58972454a51b506a30acacaa0d2d274ee4a47457c8dbed3))))))))
  · exact (br 98
(br 173
(br 102
(br 136 (k 6 15 0x8f2d4549364090a4e9425a94a58b4cdf36c464a92d5265894aaf15a5a962214b52c4814d94a4cadc569363591e8988f95a3ac3) (k 6 11 0x1234749fca470962529b663959475295b844add334327613aa12d653250db12656b1ca3a1e95adc2d526af948a3adca125296a56a2abdc25292b1ae46df161a39315663b1b))
(br 109 (k 5 7 0x8512ead244b724c43d5a4788f88b4c2229b5a92955d4f8994adf) (br 88 (k 6 11 0x854e45296e6a936232509b50f5150aaf1395155e7925a5995e52b1c2148f88aa24c89321eaf31cb36aaa41d51e699ae075578ee3791e87adcd734d36b5) (br 137 (k 7 14 0x96ce54d385254c44c5434eea2545522b4b75756a50e5a43d5749d6d655599cca463b1aae8ad698994e939265525a94f5bd0f52d5f5668b1d0bfa1e5319c7b9cad6aba864e44dad56e4a575574e16aa37470af96a724b5396f864a8aaf4e8812dc5ba6cd75a8c335c2bc7f9c9755311) (br 60 (br 165 (k 4 9 0x1311c3230319329b35e72ae959a89c31d) (br 179 (k 5 7 0x69a6caf145acc742768ece6b2a8b5c546b24e9be2bd7ae1) (k 6 15 0x354c908f2757a4e592af152a296a2d6b234c743551d579326f9a64e94211e37abcd35e8df5996a9108ed655e4e9a65ab5c287453545e9672dac93a565bee125a989599d89dd65516b9c375))) (k 6 14 0x139252c0da494a735d1524e8d28514a15e59c451b192ad31c9937d3a2224c9be9dac9455b4e115e709866bd650a15a6aabcc737d222528e91eaf0be26a6cd71366bb256a6b))))))
(br 163
(br 137
(br 102 (k 5 10 0x9998c4488a5343015536638df69516632f10f2bd2f5ba251b) (br 90 (k 5 9 0x23a98ca45598e4d8af4295a6bc4426cab578b1474f224d16b7034962af5bd2fa6aef1b) (br 84 (k 6 15 0x43c4a54db4921ba8a5abd4f9ca8a5bc2e12963112d695cbc3696635d121456952b5488a52ad2428ea7aa28a692e52a76af9ca5f1b23751) (k 6 12 0x2b4d52369da155f391664993652895a36a5ae74d2cc4294b694c55f2130ea8ac68d8b750d2f2d31b13b52b555e9114d2955e9d))))
(br 155
(br 89 (k 6 12 0x2ad2b0e158d4b4c4929d9391d4c92444fcda332115e50d4d2449d256df709e44293b30d524e93b2a53963974b1) (br 107 (k 5 10 0x295234c6422334d48d313c962af274589b6b5236cd) (br 59 (k 5 10 0x26d7320c529167093a5a92f50d1b66aacdfa76379165aadcdb25e8d99ac3) (br 65 (k 7 14 0x4494f334f6336364589ec6d755367698abc669c215e378da62930cd579629b0af3363645866abe562bd312b4a54db7c13723535c25292b46d9a2367698adc4e9c22a54a13698c452f46d9aab16e4991e4e956db) (br 47 (k 6 12 0x18649d2c851bcc713190a5e4ed31384f214b98a47110a53da472f46d9a6d8cd36eda36ccd4897a9b) (k 7 15 0x19cc34e4ad244559b77350c192a54c5232ee918ef061326a9e44a6629194acd36cf6534a525b3119323b697a4886693aa6a943795f23028399168f15c63adeafa9e671bc70a6252b7c2e9b07ba694d5294f4ef265a54554646bbcac48d5e36ee61226d0df989ec589b6669228915f234d861d347b5dc6fc8e5647))))))
(br 47
(k 6 15 0xaf37cdb2c2ab31c11b9096f3b22d3d52c935796a6d99ad72da9da6c4ed063372f4ed4bb688b2ad4b4eefeb3)
(br 56
(br 200
(k 5 9 0x96a42a55a54d0b15cc8b24d5e5a99ad711e3ba8615743586feb3)
(br 182
(k 5 10 0x272565c2790d723d455798e5aac4a7acea1a572f36ccd)
(br 218 (br 89 (k 3 7 0x9696a3ca5ea59637f) (br 149 (br 107 (k 0 0 0x0) (k 6 15 0x25ca548c3551b2b5115cd5e6698e6f9866b19a6f98e479863b1865b91c5309d2a69a66a7e918f64b94a83)) (k 4 8 0x57952830ab36d1e9da463b9074f))) (br 191 (br 107 (k 3 7 0x45926af2dd7353cc3) (br 89 (k 4 7 0x15e5a9be6b1c2579e4639be4e974b1) (k 6 15 0xab36d3b48c5dd4fb4a9b430932ad4f23656a0c41a362f579be638c75b89737cb731c76112af1ecb7238b7299861ec5130c8925cb4a944a55e61c8d1f2b))) (k 5 9 0x1695357753ca7d9d7316e6f98e478aba7cac55a762ae86b329ed7)))))
(br 29
(br 89
(k 3 5 0xb150c5295257a0cb5)
(br 107
(k 4 5 0x3551117b5796e8315eafa2397)
(br 191 (br 97 (k 0 0 0x0) (br 59 (k 0 0 0x0) (br 71 (k 3 3 0x2ac4b94aaf) (br 41 (k 3 6 0xb1958baaf31cdb) (br 35 (k 3 5 0x2a49d24d06af) (br 65 (k 6 15 0x12f958f649b3497098c849f9127f5165625ecfa8b2bcd91667d459daa65a585bd92bb9abc2dd5eab36c37e62a695e3d92ec7) (k 0 0 0x0))))))) (k 6 14 0x4ac5b93697ada6d8af2383dabccd294db2dcab71d1e3b9594bc47db76a36c47caee6831771dd0791))))
(br 191 (br 65 (k 7 15 0x16f219da36978b090a58a3d1b95abc3d87b22d6ecd02e99b2b57aeedf19a19ab73555e47aacdb1222bd3b2ae622ad125dcf64bb1c11e63cac8b4ed5e1aaaf23d566dd3c3caea9ea5e2bca52e962b303dc6d115796ed7) (k 4 5 0x37cc325e58acc7716ed7)) (br 200 (k 5 8 0xd544459d5e66a0d9705495e83528df1deee4edaf23c77a6d0c4788f1de86cb96ab3) (br 65 (br 218 (k 5 10 0x2ad6b4ecdb14f9096266a5eb98b13352fb6cac5b55e4e9b666a9ed7242baa5e58a56b3) (br 227 (k 5 11 0x2eecd275562ad1b5ed935dd3157d0c68d4f579572b2cc46d5e5ad52d7) (br 236 (k 6 15 0x19a4da5fa336c1ed5e4899a6f94a5b9b655a3c579be471dca68db5ae6263eee9d88d44657672cc277a35799ad7) (k 7 14 0xab4ecdb37c27ada979b66cd63262af1bec7ddd3bb38b731cab0b856ced6b15eab37cdba78ef4313153d5eb996e6d9568f1624452766a5e5469e1568f0af2ae425899a97d3f472b0af3d86b9d916558abb9a56b30b399ba35793a5b4cd54a9ed7)))) (k 6 12 0x2c46a9ac3d8a2470a55a5315353626ca7435cc6fa2223d3c8d9dc6f96e8892b1de9658acc6aa22d7)))))))))
(br 158
(br 137 (k 6 14 0x58e5e55f0eb7b36a5afa9693b4a61e93cc497a7694a224e50f2fb1d2d70a2a2935bf5e2a4b5d0acc14b6355d4b4dd4f49e725cd4f49d5f90aa34d0b54c444b34e194a9b69) (br 155 (k 6 9 0x1232cd694fc7f14d91a5e8893b94ab41c3119fa469da9b2b13f24323889238da9a6ab5c8886bd665339) (k 8 15 0x23a9ca1eb321eb4a4630ce1598979279fad2919aca6a468f9589ca1e6b15c9312e6d9865b926d71733585e2b926b311d35eae5eafcbf7f0854849d5794a34cdf31cbf669ae14a349c257d0c979699fa4e91a6cb32fc5a4794b55e4da4f2b35d262bc1bd4a57d0c9b17d43d2d989124b9114ed4a5f69a4bca5b4cacd73f8a1abcdb31cb729e91a6cbf2cc5bb5ede27e59ad2a6d0c5eaaebf13b3f926b7b5f2283)))
(br 168
(br 145 (k 6 10 0x24d6f0a96a9be8ddb4465736b93fb3967910acd2cbf4893a66a5b250bda4e4a8db562dd1b55cdf5c5632b92bcb92558edf37) (br 142 (k 7 15 0x13b16d9cd0d215144c94b254a52729693a529d97ca19ec46a2452f4a46b22beb5ed0a32b32869caae9d93b4e6ba4668b4d07741879284615f626b68cd9295d185210f51b31092a52c6a450f2a6962aea2b7ca95f99b3f) (k 7 15 0x226b36faae92cdd2d15a95d0c89a4f390dba1a5644cd7564e1a5a5cb4aae87cfca19634ad0f6fa4a54cc415b1b4e54a354b7598b70d7244ad9bc6d4f4e6621af1b9fcecb490f9fa624fe775302bd6f131be5bafcdb488e136d3a54a4237f3755d6f4fe774d)))
(br 183
(br 148 (k 6 9 0xaccb55d28687da490a869bd3435d0f5a56a5654b4ed5366953536bb31276a9a9696c8c26c7b52d3b5aad33f) (br 140 (k 2 2 0x4753b) (k 6 15 0x4bd254de4389153911938119371312487736124ba966569121649ae8ed6444e5ea6a3ae1312b49124845faa5921c2d7476b311)))
(br 188
(br 148 (k 7 13 0x6449fdb46fc4c4e6d21aabf9f9694e69a2d2cd244a9989fc54ece598db2ad6723cb3bfa564ace233495ab3214b4b6ce66e2bb4d4c53b89e0c4bd3148e9616d66ed331a984dd6db4b34b51ae959069bd746acb67e5769a2db1335d2747672932629191356489cc57748e96a98d59d96d4767397) (br 136 (k 3 6 0x27f2d4651d4854d) (br 140 (k 2 3 0xd537d1d) (k 5 15 0x6692e99244c92a662695915a64296cbcad2428eb7c4ee42d55342fa96cc4e1536ff61))))
(br 193 (br 148 (br 152 (k 4 6 0x124cd664b6a269bda45699a9122656a9aa9) (k 6 15 0x15facce4cdd5c44d1d3865e939ae4be562db399bd345366e5de574b25e29b399baae4dd574be967b4ec97a4eaca6e4deae9d870a7737a5acc354dfb691d4ee4a38892a5acd9bcfca5a76aea5b23)) (k 6 11 0x49537c491d48f72ccad32123a92d6444d375b65e92a9b311455493a52d9956569536424fd69152c9152ad96895da57d1952d66c4437e6f19)) (br 198 (k 5 9 0x12519a90937a29595a696335459fc4492a43530c95a519caae25ec8c6aa4b3b) (br 203 (k 7 14 0x26f85192548a95665e8ecc5770bd4ee432325e98da44c65e8eb844c5236693a35d1d549122a49d648d7476b3114649da8655d271134965697d2d53091654bf899c266a4b4327264a5737b495726eb0d2d43226b69ac9d93bab95d662964929692aa6b6a6f6926e9de644bd37a5aa69dd745699a91296a9a76b6a6ea99893b4b64729) (br 73 (k 8 13 0x17d1934c657210ad4289237c85909194e92117552093696255966c4451561565194c525ca93157569a6ae323113a2aba4be4298ab22a6331d16a4e8d1cc5234fd9a50e5a12f434de4244d274adc96a49fdb51d9c88ea634b26c66decdb6f8b4ad49d153b4b349bc84a9b9339ca8b4b349d27ebbce64a26f4d273532be97d2cc490256d0c97a867b2566ba5c44e6e93acc4dc9baa7695a99aaea4f3148c156cd4e4a9b4b3e49d1d5acff5729) (k 7 13 0x5a46ba228ed646fb24991bf1916647531384cd35d0650ce1474e24fd534ecd5b68cd27f399292f5dd2743e272904aeb2649532f989315a5539089d9af2125f31a6a321bf2d274a928aa6c844cab2cd889194c55d4863a50d2b113a5aa6968919ca8635dbf50ce14bda489a4a474e144e5e93927a1a6e2266bd649149d1d9cd342d4e1588b766a5e2d57f3f332b4856da59a3352222769334df54cc6527f)))))))))))
(br 88
(br 148
(br 106 (k 7 11 0x4fd2336cb44b5123e9930921423d0f59a7e4b54144a4642495a4e55994e14baa470a2684b1c2a50949646146879b67e35d0f4852eaf0c94ad3625d5e1375915e691f4db6b9370d6a59b6d73261215d36d3626b5) (br 90 (k 6 12 0x5644da7287a5615f4d4c6265f89b34c8d2047f6b89b4badc21d9208b3f4b49d13c44abdae87a8c5fa14928e235d094b92598a468f) (br 146 (k 5 11 0x8d519a64295f09212bd0a1d44a15d539326b2234c95ca129d10f50923c886bd4682cd) (k 7 15 0x70a7521192a910e4e91e44b35090af4796e4255a5e9414659a750a34e97a31d5a87844cdc6b12e8f11e44cac34ca35c95261a6284accbfba863aae87d6cad9ad7b36c98caf8a34d2b2b4bd3376a1b7471b73943f4a2232b19aad43eca85))))
(br 168
(br 145 (k 6 10 0x13f2568795a668bfb5ac2b71ae8793f28f0f5497e4258e2434d57b549f9474fe8a1aeaf4fdaa5fc6c2e53133489c4b522630fac8d291ad715b712861325) (br 163 (k 7 14 0x22d4ab746c478fe9fa1ed52721366f57c90a4e8f2970f5993b44d274869a27645a968529a70a95459891b5cd679fa8c2153f295469d2728d95a4e9276a94b4ad1b52b1c9f8a6add3927f1b5297a43c256831c4db4d29a70a953f6aabc2968644ac28da7ecd) (br 166 (k 5 7 0x92b5d632269ecac95ce43f97f9baae1ad7e13aad58ede4ae7f3b) (k 7 15 0x38459dc465272a514a56d46579522377d9fb554508dce50f4ac53eb6bbcb5216a9214b70aa28972cc16a96a52245988252ce64b41087ced6e2e51956ac26153f6aa4b6513f6aa728d95746c25ca52cd7244c94d2a4b39a0d7c6b92d8786a94b2546e724f6569f84acb35d6b6c2a7ed5257432ea4b5ab3928b1b9dd6446d4b2728dced4a4ed2e4dcadb173b9fa6353))))
(br 173
(br 163 (br 90 (k 5 10 0x3544ed5f6ba1ea30ee23d36b724e1dd135ba2cc70632c99228a4c9190f6a96edb) (br 106 (k 6 12 0x46426ce15189230cb48c8d7384af969e426e72b0a23751c35d272c72322665aba9c2a90d726cda1fce151952ab98f09) (k 7 15 0x10907d48e368896e275091e55a236a35e9314459b452624e57d96a228da5646ca6a83394468a5853129a70d174a2dcad446ca29b394449ca22a299a70cb53746523c2a148495e4255213661906429166d14489669d40a932aaf275053715242a83199c843ee2a0b0a9dce65a9189330c9b35cc728c9ca9b958d82bd419ccb4c725aa9236abb356e1c32d424cd5694d334599d622a5))) (k 5 12 0x4ad0e2e5194e5953a8754c92bafc454d26228b438cab26aa9b3b2ba354a92d4b5a375996d0509))
(br 178
(br 146 (k 0 0 0x0) (k 7 15 0x97c3cad17d4265ea092b88cc4889c284cfc88c8d4d25a54b546650a4b4923084c6872d3caea26f2dae8d5116cc90a96a94bd1193254a5eabc57a26979088994da19926ba8c528eab729a90a26d584897a22a1a8d3a2469d5d495a76a59572125e6acb455e7655c258e21297a8696a22a51d42965645a7685222baa5aa1a129d14d4ddc24fd2396aea84b555212b988bd91a7f2f2b44b663434459b47))
(br 146
(k 0 0 0x0)
(br 183
(br 163 (k 7 15 0x1194444254314b3d5d63650d1393a5e5fc93c4e434d1115366e535aea7a277705a98f0944521a6a241473b36e869790931d5a52e233125a98cfca6a221b72f355110a96a96b1b9bc8c484616a8ca5290a4ec8b0eaa2a6d524e93b0aca59ad8eb3) (k 5 9 0x46cd528a2332d3354a849aaad29a9fb5c98a470f))
(br 188
(k 8 14 0x4bd41444aca22a0cc42d6233f1aad296aa2c8c35e134d19a1193269a9d3344e54666af68a28264d14ea2b4bd3372a2eeafa7e89c6c9dabf39131616e270cbc4653a42aba516134d29b115292d26296a1475ba88dce52d2472144c6b93b52a12559c289aa46ba9e35d4f54a56972329595d4b6461b67e1732143d2e2733b534e152abc70a122955e4252189b1daa24698a4e95db46bdfd4f2f6b6952afcdca6893d348544662afc4d6b47)
(br 193
(k 7 13 0x5fc2ce8a2cd0a48509274a3529aab9282a696646d2b9f94d91cdc8890f49e622a4d55993956509a6c4cb996d9589fabed7b396d4acd759893a7695d357748e9e0db38b5c48ce32b0de1791eb3bf857e3697a574d5dca6a5f312c7230cecf89e63ace6e4c523224b31b6852568d85151a9457b55720ab35d6a63927579134d5dc61d6e4c95b3121eaface2747)
(br 198 (k 7 15 0x2ccdfb573f2633b2232313990a5a46d2b5ccb69734310737256898e1529137f097225aa56d3d0fbb885515755acb72649cab5612c7574466228c569474f0c747d7cb9a270f598386ff1b446464ed4b26d731aa5acac95ace7f47) (br 203 (k 6 11 0x12f44487ae29bd0470aa6ac91388a833121e9bc8c5689dc85aa88a7226d3744c4f53d0fbb84294ab91394455e87a5f132c7379888f57ca909b52d472f2270f5986da6e8f13d4f43e4747) (br 163 (br 90 (k 6 10 0x5197ad750d2b29e4792748d316ba576d12d6ba579107736cc72acea64a5615ea7abe9b36daf3715f4dd274ad2fa6aee2dd112166313) (br 106 (k 7 15 0x4dc841b64296c8d0f4fc90a5a70a12a523693a3290885233095991252a5a2cc8910aa5c292d91884b5e7ea30fe5b93626822d2b26d065cc850f57a5c2bca5909214652384a5ac7137bea829eac2282a59c852ce74a14a57a143dcc939ba9a5464a6aee9fce52184887ddd3f48e5aa9) (br 82 (br 210 (k 5 8 0x9d33466c26e25109d2a4ca20d3727aae23298aa446e7288a76db4d25eab9138d95ae1) (k 7 15 0x1214b4a68af4fd2d9d8eb391399695266adcad444a695f4ee722db4d1d4e1978b6cdd7f4ad138d8a34b4cd56890d347588d14c28a2dc4a23a94557444f0b214269a2ae8d95b4570f1428a50a146d2755d48509a6ae22bccd2a4ea425392b51b9d921425c3b525e4be9a29a53d139d85a54a8c759ca362732d31d09166a2a1296aa4cd5b8758895b95)) (k 7 13 0x4852d16f091246d1f4ad15a4fc9dacd469d2bc91a62cd13a1b55e444672755227f452259a7519a424a91324fcb351a229d11e7d15290adc51ab4bd0da9fb368a651395196e569214b4af334d657e96459b612f4d25687a9f234c495cfc54ace8a26f4b22cdb26e89c6f4a25c8926f314fc5b98e54aceea85)))) (k 7 10 0x14a4af466aa0c959a77f32a3a94aba9aab925ea7a1f1316a505110ad84d354a16a529ab4d449414454d4b9755145065e87a4f1310aa2a8252ae6622e52f5fd53534714de7e7f109a69c248d41c2911caaea4c57148ce1a28a96a96a93))))))))))))
(br 78
(br 163
(br 148 (k 7 12 0x9da8d5b25d77246bbb7d114bd4d0df648df5088eb7d4d4bd11aa8c92346693297a4288d572a4bcad37f0a7511a4f65a2354215edf2b5114bd4daa88999ac728d0fd28ad37f0a850a6a253f2cd2f29a47967435182e77296b24ab2055a88895c75beb5) (br 159 (k 4 7 0x2e5272363bd6d7f59c9cb5d2b) (k 7 15 0x46d2f4e4df2b2b291b8ea82888af15e832346fa22b552893b6cd730ca230cbe1728895ea5282b530cdb5b27246cdf446b6891be35cc336eb697232a0a422b3392571137eb611739257114bf5e48495c452fd0acc446f65152d70a4e28b1b37e3246d6190c8c52a42d2856c256a234b559ca11d4859c91d44485386eb4d)))
(br 168
(k 7 14 0xad27e8d8ea2654a6fc74c295525e37410d7474ad555458dac32311952ce461539528ea5691d216eb4d1b628cad42b4a5dd3f48c919b74db28d0d6cb348eaa08d43e7ea1a6e20682aae8428cbf8eada5c94b4fe124fd9b8f29adb1aea5a132313750d1a4dcd748d0fdc87a43d1d50d664b29)
(br 173
(br 148 (br 150 (k 5 11 0xc943cb50812f48d37cad5a90b39584b3a7631c9166d0c50eaa4296b11) (br 132 (k 5 9 0x1aeb5123aaab485594aa90adf0cd52e6e89a76a1abe3367f25) (k 7 15 0x28cad226df44426e7b4fc6191a63a24b3518a336d1e50d274c8caa3a5cb259d214db568a9a86abc4dbe30d132d623390df2150e89aa428c8d146c9266724fe225b4d39296d385bf5d15936d11226eacd))) (k 6 13 0x272b0aaea3212ad46c428d3528db3a92d5992b618a56695f5ac895656b1111d9ca134d286a7a269bd4c53e22a6c8caaacaae96a50d1b96d0443cad5acdb566873b))
(br 178 (k 7 12 0x12f37cad2225552d5052797c8c475554ae22b0a133f25e89a429baeb4d2ee91885a6a225664a27edf27e59a46a3216124fd9353519ba95224c8156511223774fd23969232259a4f59353436e9a9bcbe4329) (br 183 (k 6 11 0x505090e152c845f911a7a6f232b22fe229bcfc90d342b56a84aba3a90a50e4a214b5494cda978f4ecc9a0492d65661beb51ec92d2d3b9f8df19a69c964729) (br 188 (k 6 10 0x2828ea5e6fa95391198eab2a9995385751d4b588cfca0a42b0a5e4b4b588c8c84b02604e1bad342eec2acd23536aa53459a46a6d55a517289e150a2265cb7cacc456b29) (br 193 (k 7 14 0x4e54146d3754c6ba3b3b2832f2b2afa6ea99114265f3f14f2fd2b59e22b0a3628270ae65e25f4f4ace24bcb54866f23097ce5215d6fe9bd34a6c4ca0a7607556a22b52149bd54aec969a35d4b4dd27126aca76b3c29112226faceee1be88ad487a14baada69c967e44469c964729) (br 203 (k 6 9 0x88d7caf49d0f37caca22498dfbb897a4f0ab348ca0ab21c92f4a48b2852635cacaa739528df46d2f4de473d) (br 63 (k 7 11 0xdf24a5aaea2d5273f21237d112b56a444ea36d0a15a6bad485557421a75d92d34506366fa5e475539c85fc449c95facc75299f8aa87522e72a514aac94284a1489a12b51114ed415296b8110a70dd4aface93c869b3d) (k 8 15 0xa0a96b34fc84d352323a70aa6a0a52137b38ea45b02a52b2baa150911a52a12b5a6897d145b1b4a32d5299f92b52c4c9c2a6efe473d2d6aca5ea992f9da8231cbfaea42c84b516b9144d37a6835d3d2743d37918a52148ea23452d50f9f85a90a9292f4d2cd3f48c44d4349caec969a43d6649cb6a87252167e919ac554b521525a6966918b59f90c4bd5344d4349d37a688543e7e9195e53ab2765ad1d54e7e44537918958b513725d5cfc37d574954325d277724b2327e91efe538d))))))))))
(br 63
(br 68 (k 7 15 0x9896e4c92e6fa1448a13250df58465aa899384c32f50a264a32849192b3432a1254a4a8d23a298a24091a3b9ae5f913324d72fc9b51855b4cbf4b5be2acb72051e428ab2e4af4c4d732622b510e2e9925f97a0db48a3a87ad53f559424c92e0b99691d3249b45ad5512145ac25461ec5d264832acb76385d0f6a321d52d5) (k 7 15 0x23464ab4578a1459a623d4b84992b5075668d39290a469aa5a8cd234b55f9473f27e5113626d37ad8899b75b2f89b9595b478cd4adae1c435d9a9b9f9ec11a75549221ec512b465464a0d948ced4a16959a3344d8f6ad6150a334911d4852364a4ac914751111481234c91928e9447b5acc41de26419ae97))
(br 58
(br 73 (br 102 (br 170 (k 3 6 0xa92fdbe97a2523) (br 178 (k 4 5 0x244b0d045a55a5c94465) (br 202 (k 4 6 0x2dd6a48cfc47aea4ca2523) (k 6 15 0xad4441ecad144652fa54a96b5287199882a55156902429326d1944c97e55b3f7d124b55767e26eb737c991951375)))) (k 7 14 0x6fa448522c9734ca912e59932559425c83d92e912e55e1428c9749754b5425caf848af1ae6f95e8702faccd72be628ea125c97552ad08f2fd36469520892ccbf89a6c92adaaecc45691f272dd5e2b47b2dca94594317f1d2a4b749e7e475a628615ab4531a6851ec8f22647adc1ec976ab6e12b5)) (br 102 (k 5 9 0x90adcdf028a6eea42ae42dcdf2153645ad4910835b986a916e242b71ea8299) (k 7 15 0x172914242e4b72ac8b2e90ea90d50f6c92ac6a9be47a1cbf4d89125cdb2226490e9b3882fd3650956d523c859388f13650966df215a65493756d2b35c425366bb6c25e98a1edba3ab7132fd6eb52641be29954b723c5b1b44f2fc975a8bf51d528d035db65fadc7b1c49f8d2b4a12d537d6a23a93ad284a42b548890abcdf1224bad50abd)))
(br 53
(k 7 15 0x5693285172489139c8ad2650b25091122b9579462858ed510aaa88495e9b34e4acd09117f094b48b4683e8daaf4b456cfd362b4a323e4e0b9a18969b4ada6b50ca848b934c97928bf35c5c9225793f8ea62df12d164d746a3c5ca266b993115a8b5264fa428489092d50b2516a2cd0adf2657a4b491424c71ae244d7968d784916b56a8df2642653669c959a89)
(br 48
(br 73 (k 6 13 0xad2fc70a22cd022acaaab34b92cd5a46a145690a34d9b251721ae5caa55d25c872bc85598ab2bd8e5fb542a4862465a26d5e23da6b5) (k 7 15 0xb944c324db6a97a6696a428cd4264b6910a88cc52311128d6a2d64a6697a284a96a90a234cd37d1121454b54362d525334bd2146db545f8307123d115a8b54264a36cc36690a5e8b531d092a5aa37d11354876f24a0e31137cdb27e57a8d6a42864a8cdb6a97a17b2566d6c5a89695eb551a224292f44c97192a336dab47))
(br 43
(br 73 (k 6 11 0x1b4a32fccd0d328d22132b718cd366c947d17e579462fd1a8525628e3a48992b5055a572111695cbcad98f1328c5ab6e8e2442ad224c9b4852d6ba2cca336d2ed5) (br 102 (k 5 9 0x2aebaac3550d4652d42f50a3296a9fcbc4c6a29f9a725) (k 7 15 0x5c97e63a4425c5fcb46548c24518ca2acba378f62851143aa4192d537d0e90843b54c91a4812dcab518d76d8b72a57eb509b5a9527d05ba8ca92d4c72fdaa4c98685212908a3194bf5486fa1c6ba8cbf5aa3417eaf136d34288736c46afd6abd)))
(br 38 (k 7 14 0x16e6fad485152d50c943cd75a90a6adbc668fa468b721cc92351111aa35a843aa4519b6b5425aa2d50a1328716a84922db334875b15215ea30ee6bb6d6a668d52d4c342d1c28c8d4286f94669a4495a3a6bb364a1365fadcdf214a35a8b5059a47215492f57caf639be6d9462cd2b5ad1c4acd7a3e7c6ba5daa93) (br 33 (br 73 (k 7 12 0x1b684ab47d152279be5f8af25cdf34cdb56a142e5212450aaab34488af2dcd317147663434bccf96f3f6690a46c940f69197e4ba44ad2e55e24497639214bd1321c9754b542dcd32793611e9b31cdf18caf34d0e23c9b669432dd7e34db6b5) (k 8 15 0xd331ccd24436aa4ab19aaf1ab1d2646999adb06fad4bd264d543a26136bf8be9b8ee6bad4d56d863c959b5b09135d3610264a6cb3958b52a5163d95643db618edf5fc66afe8f49c6a9be3691a5a99b0f4feb7ab0912a4ab2bc9936ed249d0f35d67c29374ed2759eee4951198a462bd9f5fc64b7c669b70fade5c669be638d72456a5984dad4cd578d5548cd4cdbc2bcb527857a14d5234ba16ea1ad4df6d8652d59b47)) (br 73 (br 106 (k 7 15 0xb528418e6f96ab35364227e5d13d279786f31c59abe2651837c774dad5b74715b22caf4b5234fe8f9f16e45932559664297235d1356cb91ed462465fa447b324b32e55e44cb922659c9c8d5ad742d4da28cf691843aa4af2d566ad1ae6d94697) (k 7 15 0x1469112d4e52284ab4569f42fce16f9a618f4730d52518af09b2be2643b7cd336ca3569328511248899244a30a2124b9b2ab50a56d23aab3448946102349721a91248932b726c44b4d9a15acd425394285fa2691214a331cd346c9444c8f2cc9b568b72b48f9583d9be569a42b36c454892734c9109b5b95a519a63a2b539888df040ab47789936b728d924acb35bc6f4fcdf23cbf28d1ab5)) (k 8 15 0x1372cca8c4c64a1e8edecd7085355365b26e59a866be2c9296a429ab4b24a6acec5a9aadb0df3249923d462a67a444c9439b621c4f32e8e88aa30871ed364dcbe3b9aedb5a851a2632aa425d0e4fd0951ad51a1b6851aa912d57a0bd428ca5ab7c48d0c4d96718c995b9a725668b3424a910e2794635db6b51468d1225aaf45a887a279731c5f92b340f5b1236697a4bc5b8f71312f4756e46956a305f1dd6e6b9bedb3356a2a53f2cc4f13641a6e6ba8c41a3a5acf422d525aa131336daa152b72cc2dd464bae4691bc9911336d5ebd1325c98626d7acd2d50b47))))))))))))
  · exact (br 107
(br 106
(k 8 14 0x4da44952b462a7a5862a58966679734f2c34119e58922991628a96667c2413246e83595d65a2baa0d65758aa1253c30a37410c24ca447d15b4de9ea0c54136772f4fe4dd2309589375244dd749da8ea6a934f28ea8a36a6d048dc26421622e4f321163159eaec56d1b5895e4a9095687d122991664c91a48c24ad5d91509b2ce12b12556e505214f47d4a572a32a290883476d68a9158d85056246d0e5b4f290aec5d8e64f91e4d92ebd17639966b73785b8b3152bc9342cb3166cf10f3c90e90aec255665d97b4f4589b484b1044a2c8394adcb31224394690aec4857645a3689b3e122cc7346c8b28c2c48728d661e46520d3656aed32a9)
(br 136
(k 7 15 0x62c853d1722b59e94a8c2cac6aab2d514a34f44f4f228a5b2152814a53cdd2b4a6d296c858a56aec529866495ad309f214a72e52a27e91a6e89a42b328c9f6496e16e5ccf495116a344d5a2e46b44d212558ad91454d4659e8c389946136992b4af146c323cb92dd2a1865c96e95429132648f28c5ca151a1765ba654aa9)
(br 141
(br 97 (k 7 15 0x15b172389625185692ea9094511f52a7f0254778a8f6a322cbb3fdfc29915c5941476b69593c36515314bb9f97cad89ab6547112b10f6bb314a3c54ff6f1311ed15b79bc589464b91569a3cad8a6d1a568988f29289ab6a3a38a344efe22747506debb891a7b8b68c8ea835b4ae7ecf) (br 132 (k 6 12 0x9babe2abd2b44f96e4c95ad915e4f9365696eb112a57a8c58a2ad30fe278be3783daf4992a4ad57858a42af4fedebb22ac90b144d5a579924e8e63d916cf) (k 8 15 0x314b72543656ea925ccf041ade7a4399ebb28c232bb5292a679925c8bb6283c90e58aec6499ea3b58b1274910ea4292a62b649ba57214b7462d2a918a9115a4e92a62b6498a569bc852dca86496e62b64912752d4870e9910a2a8ea4a92290a2a0ad31aec5d99e6492aa34c84e95abb324d3378c51ec9910e295323daec90976b7324ad19e9d15aa345d745b916455466997627b5b4552b578a31ac731ec8b678d328cbb33f0e22b4733eee4851551ede2c464c544dc2c4855ebb9b82f6b2bb0fab12b31552e7f41)))
(br 91
(br 176
(k 7 14 0x35424994aaa4a2994549f48a976852aad9212a29b2c91294f52a5890989ab49e92a89af44a962c51120d53d5a5532eca3147a31356ca2aa2e554e232a4a7a9d51515ae915516824fd234651d49e1357)
(br 181
(k 6 12 0x9dacea5c753127715263132132726b2b18a8aab647b3f2304e95b51425629e93d4ad198a98a2133d52cb16c858a74a551884cf4b128d774d)
(br 186 (k 6 14 0x6c93ac508b136bd2b5b222c9b4e85b2269f93e8b549215d895519692e4a3d193d65c51a6d192b72aa71b24653a4a95a1e4c945519a6d7454962325194e95a62b0ca6a2a96a26918d93d9164d97709) (br 191 (k 6 12 0x2ec34d7b2ee424a96251b2aa72b6bd8ad5d9a75d2f7090909633d61458ab519539515a545365865cc64e14ad17719ae82dd2c9fa4e8b13a56aee134d) (br 196 (k 6 12 0x28cace1c4591e56d742b4b16c9a6519525314e6f0d9bcaba991163d9a64d976c5af741136bdc246c895e1d4e294ad2c4531bc6ca66ba4f5294568212aa9324d912a852b4c56188b2ee134d) (br 201 (k 6 12 0x21ecfa9d6f22d5f116314a362d4e851c44d976992b509212644a52b4c558849d635bc18b1b38d34a89551a424ee274d) (br 206 (k 6 14 0x54d4f0f27d9f5bc4f54e6f14f9522d5f10a4cd745461eafd0491c242ed3d314d94c96954d3d28d4e2bd0f57e8221eb7a74852b4c56191944d2748e134d) (br 211 (k 6 11 0x282852835d42454976ad17691a644dd1361d6749f1e49d5e0fe4fcad1356ebe4ad138794b68d7343edf4d) (br 216 (k 7 13 0x20cc52b4acaa65e63a91a65952428ad042553d9f95a69d7491a7f0909556d134584aac53d314d96553254d3d28c4ee554e13f9eaa6b4946a7c39294f5154c68249c27645aa52a51cfc8f43d864a5194752127e56c8d2744e134d) (k 7 15 0xa3314b913f5d8bb4e8d92758a4aa6429c895cd52515210ee5dc2479132b14e84aa6a32ca44d95e54a568cc55924d565155b22544eaa4c9364fa12ab12ec3cb650a27a8ad048b1769929d4a274bb36422d524d976a75e921242d92bd8b4d14d84a5a0a795b4cbb58884ca484cf4b12bd2a166a936626ad))))))))))
(k 7 12 0x50652bc93236d44855a442d142f54e679769a90a44ca30a361a56a228e8aa927a324bd2ecc55389528d16254c54c8fad909bb266aaa8b112b6752e468c89f92b234a63a2ab3d1948560c9512ab1938aaca62709)))))
(br 98
(br 97
(br 111 (br 89 (k 5 9 0x4dc5792b2b1d435a428992a91122898d92443d235194ea431d122ad) (br 137 (k 4 6 0x1362fadcbd116a89295350a4e922ad) (br 77 (k 4 11 0x27491a3cdd714750f4ac4e92eb92841acbead) (br 149 (k 5 15 0xcd45542469224aabc57a74b9264ad1fc579324e95a8b2dc77) (k 3 6 0x8791b56c912b66e8f))))) (br 141 (k 5 9 0x9bb349725e9baecad8af274cf336568f17c6692e4dd5b5da6c369229095b4c5156c92f13) (br 136 (k 7 15 0x4bd21599368994f1d0a7468a7b4a332b16ec90955996e910291a459525195692a4c93a11e915094f226cf4fd562454ecd151484959592f15a48a3c959b8be245215987b53abc4852f958be48448b354e4bc66add36bb) (k 6 12 0x2848d1952d0972ccce2aaea4593ad9142b4a5acd13797a422762629c4f5d92d6695e25e5892a66a9d5b2cec2b70c9166675be5e12b5393645cbd762859a99094a74b7b0a96b365ead))))
(br 111
(br 89
(br 144 (k 6 12 0x26c6ca5e94977136afa399c29f473c8aa2e4c26ca32750c729e568329a4bd321448d88a443395e6c92e9f089ead164ad43a882a9e55f1d) (br 150 (k 4 8 0x1b45b5a4c74552f18f1325679) (k 7 15 0x4758e48ca571565496449ec644ad8e23a91d2c95a6b1325523515d44aab2c6da44752b9e88d9792a2555148d1491a6e9588ca74890ca95ad2999e91d4ac8e8ea48d2d753c9290d7232d32bac9230ea8ccad2a257292631d2d335898b1a7ebada5a519456e465ed928e2fa8cd64256b2c1a279b6142525e67958aca532f25e9544d224ad314dd134a53f15)))
(br 69
(k 7 14 0xaf27d0f15b5794a5ba6c52b0687a162be9667d77b58358be41dac9b1270ba79835ad5352d0f21f4fc586c9233f43c48d2dc5a9687a8e4849185d3efe4a5572446495a4f9233f29e2f95e48adeabc8d0fada9c254ad94f858868357827c9536886af2b4d63b84192aaf295360369b5b841abd9e4b44f92d5292d3d9cc4b64248abc9b53cac5694a4f4ad4ad4e4d8abdfd674ad2f20c470869b29d6f13)
(br 73
(br 137 (k 5 9 0x13d23a9b26e419ed1b12e48a9c29ccf1ac9b94a9a4c63aad2622b66aa5) (k 7 15 0x43c7724466a7ccf04ac748318c9f6689f4292e1e4cd48522a72d2a2a424893f46c32923434d89f1129ec6c4fa4248a8e64a6c5a545484c9418ec334c94d8f64897c20e8e4f99227b1b62efe6b9b8955388d1e44b242834751eaf23651d7128e94a3b4343d36bf89e94d56d3145537475fe6e1cc9153adc16e4895f434dc4c94a9b29d9a136cd29cd92e86560d5729e7aad))
(br 61
(br 77 (k 6 15 0xa2a747f1dc95648ea1e485335060ee3a264a52546b4fa9c9128a3264248883244da20d3eaf31c5c6b621a3a2754eb7) (k 5 12 0x1675154f4bd5e4f98e5bcac2472b3256f10d5b5798e5bcdc1e4cd1baee57a9c5b89d5399f13))
(br 57
(k 7 11 0x27cb73f8ae2bd6723cc727e8e5ac4348d4f2b13e4792e4dd2b1ad5f1b0a7242a2abe869184793f4755ca759e570b13e9594e218b729f06d9840a9c952269fa989f25621adc4892a4ba9cc614a4fa9e169b)
(br 53 (k 6 13 0x245218a8864489092281369214fabc3193e9703692a4fcad5ecf0a22192e678c64fa9c12d1b4f8c6c708a912813249f5782898c9f25d835398e9b) (br 49 (br 77 (k 7 15 0xd5a36b711298cdc9bcad4f31c2628a8bd6f6f08ad1d714ae6e9fa2617d5f830cd57a7caba569f92e4ff06b92b45790c4ad5e63ace56c2c3c9220be219e49d2be2a1027998864a1e48a044a9dc831d52ea7) (k 5 9 0x16eb195a4f94757cdd1313e5e96e0eccf578cf53cac5793e2bd4f0b)) (br 45 (k 4 5 0x9f29cc726e53a56b713e5692b5b89527d4e9b) (br 77 (br 133 (k 5 11 0x3ca8a9099a4a93eaf31ca52b43b8264a88e118a64193ea7) (br 37 (k 6 13 0x1154091a4ad6e2c98e4fd1c5b98e2c8cd4f86d132964334eafab2a6aa6888409e4cda3d6c2e53e7f) (k 7 15 0x17cda298ceb7147444595b9bc52b1c33a7c7765c3b90c2e92a4fa9c05f44a2a52cdc95d3e8e31c9f1deb627c863f8a51fc9f53e0c37ecc3694710c27409921e43ca0c3ca1e77334955384326eadd1c41a9d6e0fe33b34669231323657a553f53))) (k 7 12 0x54c57856a7a25d1d6e4fcdcadadf1303fc4c2b334954f89927d8e2b71351d6e03793145255211db3c4309526ecdcda7b5b3164788667c8d5e2449d06d9b0ecaf48d4f2b14328e47cad5e4b852b348f2553e2bd4f0b))))))))))
(br 83
(br 87
(k 5 8 0x1072b4750f2441932111e91a7b2abcc4448aa24e8ba9e99aad)
(br 102 (br 136 (br 188 (k 4 4 0x5f421917692d26c92319) (br 195 (k 4 6 0x9f18c9114a50a2c909b2ab25697a7ebb) (k 6 15 0x2577762c232567358d1309f264311644f03495428a528516365214e8a548d3c8c848c644ea64d9a7ec4399764e916265b2488b29092ba327ea7916ba93b95))) (k 6 13 0x3d99e948b2852eca524409bad9445f1ec3dcad133193e27ca544d1612aa517c479ed3fa1adc558f61fd36264a55d8ab2ec9e4b479284b223cad4592b2f)) (br 108 (br 86 (k 5 10 0x5f1a449adea19ac0fe5f1a67a53c461baee4f09f2f26313) (br 91 (k 6 15 0x4ad3727e91a569bcf43cd0c334443ca5659a869b8672f0793981e0cb3ebb8461b9722f93619c8439b16bb93d13) (k 5 11 0x4ac4d9769593a48d649ed0d6f23c8b0999ea5e326424c6263249f2452b11))) (k 6 13 0x12d4f515275210cc4e9743793c592cc4da8626c8b2442fa744dcb65e1369d9e84d8be799086613e5f27adc3fa8a4ac9b5e6429ec4427485978baad))))
(br 69
(br 137 (k 5 10 0x4554f2fb641fdb28f0996c93ab711124d6e9726c9f16e88879324a3da65eb3) (br 167 (k 6 12 0x95cb56d526429e92a2bc8f26d9a232b32b49f2adb3111594b4ad57856acd495b5760c91facdb32f22a87aae11957a0c971c4955264226c4dabc9f4888caccad28420e56ab27db2d5) (br 181 (k 5 10 0x91a7ec5aee56523adb644bd664f96e11eab2c4559632f2b49f2dd9a5b55b25e27a1e832cd772b) (br 89 (k 4 7 0x1111aa4795a888c94ac6597b64af) (br 149 (k 6 15 0x33cbb12f19e8f0d51fd0b5793a6c8d95b96349d7667dfc8ddb5063551bad8229266aabc9d3652b5d) (k 3 6 0xd55793a6c9775d))))))
(br 76
(br 93 (k 6 12 0x638b2bf9734f43d2f2de4ee5e445572b54d4be9f370fe4f84f1bcb71fd0f41cac1e4de338fe8785d2c98e2e45fc383c9bcc743e9e3353e9b0796aa2229e4f9086f13c3d97d3726e5e4853eb3) (br 102 (br 91 (k 5 7 0x12b112bca6c9314a9fa2aab226959434fd1510d5787256899576b) (k 6 15 0xa527c5692f1650f2b54a4bcf64de7e8aaac22647aac3b42e2227f2b97a36298b627cd63984662240aac6f3d855c44a12b526cf)) (br 99 (br 167 (k 5 10 0xa3926ab26c9f2844da94b12264d89b2e92b11083559372f) (br 181 (k 5 11 0x23c33e568d93a4f94227572831ec23a8644cbe3baac4bd0ba392f9592d3a8792752f8e922b3) (br 195 (k 4 5 0x2568316e529729b1064b4ea95922b3) (k 8 15 0x55cad3717c43ccf41c4c9b2cc9589f418be17c938989f4d9663729611e87a4e5639a163d8b94d9665310697a225b9bc4d87f43d56545754b5aa256831ecab26e364acb344d2d9797d5a51988efc5d4f28c90a488b36ca2a4653a1364f9425594ad550c4893e67c6c5993693a272faeec45d64229ab327db24e9698aa3227424d565994ad51372f2fe67c6ebba31b2ae8d98d8aa2ac3aa3a87c84f22c5228a8b0906792353b95)))) (k 6 11 0x10f20c4e92260d475be5e0ea419e5aab307959a6c9f0e64f8fea109724566319364fab49d888accb68d8ad43c8f55879418499e536b7))))
(k 7 12 0x4dabccf27a1ec679b89d95936bb0c99093a6cacc57aaea69b233576ad1768995a8518e8f119526422c4a11264dabcf22bd0a4b83da4cbd2bd2218eb36c89b2932159c4dcf576d509ba3890a926cb546c9ec852b5772f))))))
(br 92
(br 97
(k 7 14 0x754692ad919e91a752d0c99a8369145523e8a364a72ec5d9529d4291d3252b1113a4aa644bd3f4e8975ea8c2553a5d9454b55214e9499ea927e9d97ab427f2f4e89db595ab71134acb3135ad93591a7f3d4e88ea1e95a7448d0a2a8ea8d255b213d4851e55cac4e92f132cd9edf0d92ecb14d99e474cf478b12224a95a7716211acf2253a8f958a395acf2c4a3b66271b)
(br 76
(br 106 (k 5 12 0x2ec589214bc8726d766d1cc7f25c58a8c67aa29eb7c20d76579be85) (br 100 (k 4 6 0xbb36a94ad25420d1363a969d) (k 6 15 0xb310659aec5092f2365ba5f412aa528a417d233a87742aea5052ba2b4a3d2aa3a86a44d0a52cb45ba9e88c653a4bc97c8c85c451a4ab1c52a161b441a143da759edf)))
(br 83 (k 7 13 0x9d2a41d4714688d42842a36225b85b8d69d12f2e90aa9568811648543cad52b4c56aecbd13a5e91a2345193a4f952ad15abda288d15a7713c469644fd6e20ca36fa5ebd0889be8d2caea87976814289f015aaafa2c6321aab4850aa4294656a5ebd9ab64518ad28cb72f49f0ea5293f5d4e8a32de42c9) (br 111 (br 133 (k 6 9 0x48d410af28c2ca7d0663883295574323a6a9b264a9e9b19e429114f55e31cc92bcd54d8cf2f4d9558ab2bda72b) (br 103 (br 89 (k 5 10 0x484234f65591ea912a12a3acd5771f4f23998ed918e226c74d6569d) (br 85 (k 5 9 0x2bc3f95e0ce3dd3d632bd0a54cac25a69cae9eb1a368f) (k 5 15 0x2d6cda468312c6315a5b4789d4f95f2b12e4ad3e4ad5e6b46c7306390b2b43d2f2bd067b))) (br 108 (k 6 15 0x89a5c4b889cd5293d9475b13e256ab2dc9f28d7a28d5b3106b56d474d842952ab2de573f48c296aca429f2a4a126c73136a31564d8d6ada5daaa29190eab727d3a4ac9a98e8306b88a7d2ab3) (k 6 13 0x1515d4ad2565698f5b2969ac8d3f0e2baaf430843a26d51f4ad2f4c75484b8aa96b54c931c7d1aa638e222af4f231d0a1d5652153518f2d2f43aa6ac94ea4329)))) (k 8 14 0xd91b2a31b296ab42cdb264c4443d3a5897664946638c734e422b456a148d222956cd742ed662ed294b90b6988d554accf5490909e6ea2eec6485a6276b34ae7f5d2564ae7e48d2ba7e545991e89a5625eb344c8f4ae9f8727a0f269afab31ec9790ad2a4de42ec8d1667aa494924646c86bb6b6cb541a6792a45bec50a274a93255a2ec9734daa33c67a1458a5e214712a59e8f057cbe5aa29525e992ad151514a92be97c6d8e56a8c4852f578fe2bd0a2cd2e15eb1225462cd2b12ea99072126e855d859b3d3d26ea9906bb54b54c341)))))
(br 83
(br 86
(br 151
(br 108 (k 6 11 0x46993314244b99f2912b9f92e9199e19a5ba1535988855765284c744ed3744eaa0e3699aa8a34ccf2c52b491765592a99) (br 103 (k 4 8 0x26a88ad67b2765b1072b1acab) (br 100 (k 5 8 0x9fa6252a6c35dad4b13b2b1099fa9a5a55d6166329) (br 105 (k 4 6 0x12d5156919aa94249fa9a9892f29) (br 94 (k 1 1 0x129) (br 93 (k 4 7 0x2133d53d2b4c444932848af2c916cd19b29) (br 91 (k 3 5 0x2a48b1173d274df) (k 6 15 0x28c4ed524ecf4af4c422d2b9192b22e8e5592b50e7e22d4a9893f296f252d3b22ede4c4a5b2b3455b7c98a224c59a6fca42959a9492eb1))))))))
(br 111
(br 94 (k 3 6 0x559138e85641946d9) (br 91 (k 3 3 0x17c66a6c4d94b13) (br 100 (k 6 10 0x5f25d5322453e6a9fa6e95c8c294896692a4c48948caf51d1c9591225d31224ea3348728d1325e6a32ca4549463588316c6b95b3c16c7f6689b5192b0b) (k 6 15 0x1c47d6ca522c95223a0a95e932ac992f8ab42d9e11693216959165d44822e928eb1641ac657a4c518c63591641a1d2b4dc999192342d4acd))))
(br 136
(br 93 (k 4 8 0x26ad90af2f8f69194a4cb34a3) (br 91 (k 3 6 0xbe3da4652b3513) (k 7 15 0xa2a5a8c947b48b4c748328827c7d6c9462ca5254946622bc2da16a36789fa5a9bd1485616462654acd0cd51929b48cfa296919f45548a2c7499226836c8cd28a9d96b243349d2a4fe48d37a287b1ac9b51922c3)))
(br 166 (br 108 (k 6 10 0x14517a6499ea3256325458e9326996f4b26ab293a6996e67cf4679a65bac41c44ed242b4ac996497a95) (k 6 15 0x4f42548728d524eaba848a928e8e13695a6b694267ac32c42a5572767a4249d51aec28e1219552bd1524e9462a55e58b3c54a8a4a612c9)) (br 161 (br 94 (k 3 5 0x4b9525d946d9) (br 93 (k 5 11 0x448f65295e2cb346c95f3d09fcd512378f646a8ca92046694ad3) (k 7 15 0x274a910f5494657857ca50b3d9354a67e52d3b42c7b28d120d685a8cab6794acd19a4bac427e4ea133551c9a9759ad90cf4a59a6c89158b4c10c7b20ccf549a63649d4fd095194b44d2e10e41b3459424a957b2448a7a4e9526c992b7))) (k 5 12 0x13b26c9da3287a464ee569bb34334be3313c428fe4893a5e9a6951b2b114b13))))))
(k 7 13 0x34cc327545484619ec27d2ad912f699b25e9868f15e679b22558622b2f365769906c9628367826d3d1122a71464891221b85e898e64552144a32956484a9428cb257aa3152588915289f13ebd6c89564986b713a548a94a92b2754a34d3e4896e254a96c83e93a44a0c9527d7adf))
(br 80
(br 89 (br 136 (k 4 7 0xf3450bba78fa275456f986a917691) (br 106 (k 7 13 0x19ea325cc72bc6395f2b1d56327c1544193e8e9e4fa28d3213e796f92b56d1d0fa4aa0d1602499c79ae9f48e90699099958eadf63897154791cc569068b6989f0e64b946df0f66f5bb6445a822b4831d493365bea9) (br 111 (k 6 15 0x1563ab64c324cb728c4595e5192b514da3c8ea4f952cf34c4d8d641a564bd562264b2563acf5861ec4aa5e89cac756792b20c9169a744492631e526992b2a49f67a3424652679b25b9a6ad294bd) (k 7 13 0x19ebb3643ab2467a54bd1b29794b2c46ccbe8a364ca1930930d4f4be6a274d93a90952ab456a5e5e99204eab4ea3292ad92a4faa085eab4c931e134305dc565e18e31caf679632f4a94a17645b64c32bd5a9904e94b2f57c5f6397a649a630c996c93eb7)))) (br 137 (k 7 12 0x54992cf19a116a250e1329212b1212459bed9212489b2651525893a324b16c9d46799a4e9b25b962850c311369949b24b89930d0937d1167894c253d2769b5519a5e96228ca967a9ad50cd25c8567922a5) (br 149 (k 7 14 0x4bc479be64a163493acd0c9274df66a5e770679b2df444d5668d9a5929274d99e8d558d6c9aa969785db354b21eb6588a4a0945245864c9be4bc872c4533706a90a52b7c6a9f4996689143844a15451d4a53556297a0cb492264a521264d93e699926aa2c9937db271) (k 7 15 0xdf264669a6579865ed3c6697a5b9865f0b16695e4697a0cd2492254ad2a8d0498a4e97d3c5b97a64c242ae5285a3697b7c99a1a0c10b3129506504832f9514a50ba48579a6bb2f4b715e6a9a65bb7c4a53a5d962c3ad923163311ab494be9e9b0d92a4fa16e6a9be8247897aaecd12f5db4cb72f4c9849324a466a5e51a46d92dcbd6f8a926a498ea4eca43796e2f95ebb2c58737))))
(br 77
(br 86 (br 108 (k 7 13 0x33aec9d12a35a2697b4c0ca6d25d764f9464bd11274d5195665b9f453c5f20d764f9462f4b121d665ba2c234655d93e5596e99048accab5e94628c9d6499a17c7f5bd2f5d96f09036cc49512a9f66a9a5192e26e98b34975b966df) (br 133 (k 5 13 0x2bcab504df8c899504dfc484de7e9894b19bca520feaf28d52cd2cc3355e5192a59b24bd) (br 88 (k 5 8 0x425764bd86d3122bd28cd512f0e33f2333136923288594654acd) (k 7 15 0x51552536128c946c32bcb70f6c2a46cd13f30dbe5595e13f6fa2291b35a66a848b34952bd6e59992246c32bc972ccb7166d31359fa46cd4eca428c9954a12488614f4910fa491641d4da1b46aaa9aa52a652914b096697a03ec652652916408b294a12cd1ad2f6992f2373f53d2b27ea7d6d86bb)))) (br 111 (k 5 14 0x9d0358ea8c92ac3146b74eb6499454d309963a2a5bb548d1266a93ea5) (k 7 15 0x1b26f14a4bd2b0922caf6485493a52b269dcbcaf63a8c979625d864cbdb2990a54fa3a22c9ba64179f48116289234264daa5132a0a124588b44aa5760ea992ec7d638af0a3848fa45b65415eb54649b24e93214c8f17d8eb71766c93a3e91636533111b24c95223622c3)))
(br 74
(br 89 (br 138 (k 5 9 0x5718e57a6419f4f22592a3256649865e9a6b718607a3ca32d934d7a24ccf5293adf) (br 133 (k 6 9 0xd9264bd146649b22bd8e5ed0c568ad5484ad16d9244a96498f1118e5e89da528b265b24ac83474f248469a434f22d52d5) (br 88 (k 6 12 0x15184916699523a8a9574d99593ed50c3849164adb24fa64639aa4f9a6b71a64893a5b9aa67986ad) (k 8 15 0x152d348457b1cbd324c31524595e931be1b45b2455a5e82f4bcdf1ada69d1aa889be9793b2ae8e24c2bab649a66564885d5aa97a2c6a9f451e569086b12b0dd1e4697a26df01ed1c7527daa1a9190543d1955b095e860d6f51d332f2124ca8632ab44c8fa3393f1bd2f45c459209f6ad6c6b50d2f0fa97a3da612247c449912f3ab7d86d915a6f85f2ad5136897cacab4ed8e2b53b22d464bd351aa8351ca8a7e699172b1329f06722e563aaa44bd3251b246f946ad6c88b146992b40ca9ec452b458e6a90355495454984a19be889b48889997a8279a2845986d912f2aac88f28ccac9f6cb7ca312b504de6f986ad4e8c927437e86264c337e5631c6fa7a33cb27e42cf)))) (br 137 (k 5 11 0xab6697a64aba445864eca4504c3264df46d9a4a53a27592cf19e4ba12459566997ad91b2b1) (k 7 15 0xf6cf274af30d0b2f4b11625e8d364894929c0b356915594a7a8dd4682274d92c6121b3314fd354bdbe4cd0c618b72acd32f4c925ec3948ab28db2859633719a0b23f93acd324af214a96792219aa8d0497b0e5215ecd324bd859622acb1324cf34db32b)))
(br 71
(br 86 (k 8 15 0x1465b1bd124ae464653598b349ba5ea6a56c3186b3152bd08926f232cd865b830a52c29ec8966a742aca32cd7a22c8cc256e4c8a366b64529aa5e92e599b2b110a4e9461bf492774f0b63da76a1d6ca193e40932832b637d41698d63d98655899205072b05b5493a4bc9d2a51137cfe2ca3dd0454994da6c8692a547136687f25c31a8cc31648992ead93a7758850509549b26fc4c6c90954cbc872c42d93b51e26a359b3c6ca6ea08b1679a70b) (br 106 (br 79 (k 3 5 0x264f236b6467a96a3) (br 142 (k 4 6 0x6a41b65092da5b906a9112bd) (br 58 (k 4 8 0x858fa8c92e4595e99256b1) (br 65 (k 4 9 0xa31c4ab2a48d264a50c736532cf12e51952b1) (k 6 15 0x2bc42d8e399be4592e5788b31d62408c728caf5283c962650d41cf5241225526997a67152849b355))))) (k 7 13 0x1265ba744ea0cd31154c926672440ab13484a3aaa323c87b52c4848b67c44b71232f328a5a5e51d55193ab6431e5e6c96e61ac46794725641b3e5e13248b1e2214689b3dbe5b89d20c9f4549142da6a51224e8564f29094689b7d2f2ddb237cb161a16bd)))
(br 89
(br 106
(br 84 (k 8 15 0x2650937c519be0f516205264c88b294832c458a649732de437d09cd8933669a588639e45d2c4cb6108db9906b09412369e9e8df1785291aa09265d2c4cb4910922c8d264df3b899504df9586ca16589d467162bb474a612e791b25d2c48d328a4196122ec834c9be351265192e33d1a2ec1fabe97a0c32c7532194994b515a0832aecb18492b33dbe411514553716220ea2c98eb4f2dcde4bd3f2b689b3e1216cd928c51b3d1644ca3365be8914f9ea6e6fa82a58cf89845a12bb43946ad) (br 86 (k 6 11 0x113519a6cf24c46546b113720c5551aec2bb3d2c4874bd2e4c84c99eb121c3b91243a6f2f5d88321c8922d46d90b144cda19f2f4f6d2424cf2f5472d) (br 82 (k 6 11 0x17641a6458c64890aa9e8712250b2c65a42c891f6d2aeaa2791be388ca34d5728cbb31c614494f5ae3220d33150cf31c932c68eaa8af4f8872c54326ea1cbcbcacaa8c857709) (br 94 (k 5 12 0x871cdb26fa7c4bd060f2908aa8a9f50b1048d2fa5caf11a588691e5212c50b13e5dc54faa3) (br 70 (k 5 8 0x28c1bd9e750da8927c28d2f1ecde28d3d4852f2be46bb1495d9070b) (br 68 (k 6 9 0x28c8b10951a5ebb4f50b0871b57715155148cad90994ac4fc2465464da2132d0db414662a28cc74b4f2b1) (br 64 (k 3 4 0xa30f243946bb) (k 8 15 0xa49069728c4fa4c3892651a2c0794259e858eac72ec399160b4f2d92a88a0f2848299e5b249a168a83cb6541425155d9549a5e495e454913e77246499c4da075474f2d9292adabc425514b493246d9455068e8793ab1c8e84121c8b2bcc89e46d9089bc84b121d2f8486d9683f8aaecca990795190e459562dc8b49841b646c9d4934550b2928e87990947195654655b8495d8aaec5d86d1cc8e9e5b26f9464ad198ab3d327d))))))))
(br 86 (br 82 (k 4 8 0x2af092bcd337cbd32491) (br 97 (k 4 6 0x2a497a449794516e7a9d12f21d524eb3cb1) (k 7 15 0x14344458a6f2f13d42cd93593519475588d98988b8888d2acb13652997b4cb713adf14625ebb2bcdf28e5ab4955ae8589469da292f226979629d0fa9a9bea36c913514a2a269acbc4bd4669d5cdf8492f21c1bcf60ccee43c4ca354b3c48a1625e8b425b212e44922d96faf444c4bcbc45a8db226a2a946d94482362643aa4a367a16c9))) (br 94 (k 5 11 0x36410244a74910be41a269728c44a7db245491275a6df039ab62faee89b7d096c992b7) (br 70 (k 6 11 0x2c49126ebb30c58509678bb8a912c914a1d52f2456219e7545467aa426a743ea957622a67d3d6150c8964a8c242bb5749322529649a661c446999e33d4adf) (br 82 (k 7 12 0x14f57c912bcc912210ebb4c88b25632c54455328964cbc379323e87d22c5fc83c69138488763a665ecf146548bb0faa926aa324271678a7af298a6426d758f1134c9592256cab24297a272b27d9e2249f2749169b7c3e8f64492269962b7) (br 88 (k 4 6 0x2ecb70fa4899e6c96ea3) (k 7 15 0x1761962261a648e8ea898f2df26a19eaa8a9411e63a3a9a6b708b1f59e25eab14997a26cf6f81746b88a5e4899432882a28ba3d1e44846baa9d53212f2aa6a3ab3d461953512f28eaa755b8a2a6b1d0caa2a6b2b25e911be5ba42751552a92b0bc4c85f1d329239124319619a6d9)))))))
(br 137
(br 108 (k 5 10 0x4ca12b724cdf28cab06b1ed1b4ad266996255946cf) (k 7 15 0x30c37c69946cd16e88a6ac32f4c9448424611fd86a9354bd3269a126cd1bf515055d9892e29ac325d3b291be35a568da760da87a4c7f3d8df4451b69899558df1028311ba094d462149d02fc6d523f93a6f8ee35a4cab28235a8d8621232aa41ad2b46d26cd1094bb4c849bea364b3c2959a45909429222448b4b88db3cc355cbd5193ab1))
(br 149
(br 65 (br 151 (k 2 3 0x169514a9) (k 6 15 0xc9274cf2caada16a8a52a0a6e0af51dbe4cb3c8b2824ccc523297220b44311685145bfd86ce19e57b7d1bcfb34949356ca8a3653a969533d0cf8ca524c899235b2b1)) (k 7 15 0x2366f88b53cc337ce2cd1766190f3d06d266b6b14bc1be71668c32656297dfc4659a4893a6c8994665a42d29366ce33469276fe29ebb33c9f236af30cdfad9ac88a5e6f8d9444d546d2f37cd73719e6184cdfcc3132b72be67c6d4337c5b9868d9bf5b4dd9a0dfadb3537278df4dd0e4de5e1b222cdf30efe1ec1f59e6cc6cc337eb69bb344a59a4e9b33d1b34b4bcd65f))
(br 155 (br 53 (k 5 10 0x274d91b2a324c9f37cd31bec332450d1b4459a6f9b2698d95e99283) (br 47 (k 5 12 0xbd14346d5784957a0957a79becd30c5d931949b32f0835d97a4f98664a1d4b) (br 41 (k 5 11 0xb112c41946d924d1b146a0a9e9789e25f4f4195ebb25e439ed4b1a70b) (br 35 (k 6 12 0x14137a9e3faec9f34cc92dcdf076afa9e979bec3176979233e8b72f4d33247da085ba25231ee124c9be83) (br 29 (k 6 15 0x33485274a9364931766ca8cbd324d324eb71764e8bb16d9a5e926648f66f12fa0a1251abcdf0de1f9bec3) (k 7 15 0xa30de6194615aec9342c1b2619bd7685dcc46c7f5d9926196e6fd6c978bb324de4c92fa09bf431b25e9921ed23294fa15ecd27cab2dcbd25ed3324b49f68219abb274b12dcbd16297b4c91b64c98486c8fe54aec9f2dcc94c9be830b72f4d5326821764f9567da786aaec9f2bcb72f441a5ed311236b64c9848848771b45966aecd92f49f324de6f95b5cd862f)))))) (br 151 (k 4 5 0x252bb2c49d0fa6f932cf) (k 7 15 0x1091762826d214d967a8c6c941424992528db7eb62650b1576f932d94a6620da51d04d19b34f08155b7c996796742d9152b344b56757551a09328496749e9eb106c932a2cc56926a892959a6a854aec9d365a65896e5e9195a529514992749ab659f3d))))))))))))))
  · exact (br 98
(br 111
(br 142 (k 6 13 0x9493264a442562294ac2256a2a90b93c94a488ca64a9a34a4cae4913247a07a4c92369644c9c68d2aa59128e94b24ab210a9888b990a3285252289216490b5d) (br 137 (k 5 7 0x4be2aadb244894254ca44a552429231114a8aa9b21) (br 92 (br 177 (k 4 6 0x3fa1f2d0db3912a97a44db) (br 182 (k 4 7 0x2a236ce51129eb4a1f2d214a9) (k 7 15 0x2a52d48652319329b12b4dc95acd1926e424ac9b48abcaba1e369224bc85b89920f62c9366dd1c5299f0b296859b72390957246234f09f95a6e6d831a525ba5ca54d8a3a4721445679f14f1564228b22484c21e542888db13694a47214882f6b240c852924591445539512990a2230aa2485513c92143d0a4892b43d538b26e6d852a7f3927cc94d9678113753d066d879254db4853643d6777))) (k 5 8 0x791952d90aa49099ea124236c6425688a45214d97ec9))))
(br 76 (k 7 14 0x455229b2951d11552a3b1912d4648526e421372136d3f48ae44aa5225467af31335c898f24b52aa5179524f22092a64c742ac9f2cd5989a3b6b9091d24287d3d6bb089b5891348aa44742a4ce5da94919096228430942a547632c7) (br 146 (k 7 15 0x6b94a79245a51445451527eb2a4829e95aaf95635499dc54cf9ca8452d132c522a89760a1184b357c2ccf0cfb2cbe42b9044eb6912ee72277392ee2a0afa571557cec9712722cb32951557c2cbb90b2411348977395c939588912c4da162af31cbb35e2b2912a5882e47557ae2912ecc7968c90c652ae4b333e4311) (br 174 (k 6 13 0x91284244a54581ed5e5594a6792e8b5098e5dc8448a3a1225894271d2b1d6428aa2d5e1228b4742fd22af29576106adabcbb30b24b9) (br 167 (br 48 (k 7 15 0x12a48a27691b6246af294912a516a115e1a6af2fd224b8b3548a55db24b09422265f91eaf2a46f294d724642b11424896351142242aba2d52429221d5712ad7663c441ec1ec8f908da87a2d5e48c7393a3a6bc64b9) (br 69 (br 136 (k 4 9 0xcf35ca590aa455d5c6d15f1d55e91156bb) (k 7 15 0x12254ac21b56250ce450a931528ea4cb43d8921ed0a22aaf33c9b35ca5548af64867abca558829a5e478f6af4884d94aa93245794ab14b89b44da61d4a95dc84908acb02528a53c92b21548af34ca550836a944dcbf23e4287abd6319)) (k 6 12 0x2bc918973a83a9e4652869a5e8d767aa45789bc849554c646b94a24642b102ee8e69acab7c869a18c51b89214b4eac911d549214885daa4c714706486e22a59f11))) (k 4 8 0x4ecab47490a231324467b5c971aebb))))))
(br 107
(br 93
(br 132 (k 8 15 0x4a5350cf2f54d9aa724e65327252a085796f3d82e29dfd6b28ca6a46b793d1c9a84859f970e291a4e90dfd6fa3acf1b0f68a9662bca3c8cb3456fe28f4d2bd5b2cede283155bd5b51cafa78a8c8d415bc51ca57f371024750a0fea98aa5a28e5f66a60d798cac451e329ad0492d873e1843aaf27f146552a4a0ac225162a092492ac25bc68948e2469475126ca903f51add274d4a0a6b9f48851962a926cb71625fc9c58a3b355a9415844a90e93a6aac97e912a248b2aa0a52b9266d33f) (br 140 (k 7 15 0x85484cd2829e8939090f0da90a1f4f589bc26d9ab493953e2a2c5792f6427d10ab08b958828d47a7a36b5d4561246b1669512c54f5865a5653d28cb1548cd56491a9b4f908cd236a6c8539a0a641fc6d6696143e5a3364221d2154a228b) (k 8 14 0x2d5515046952dae85fcdc715a8cd22a4ba44292d64a5445adb682b13029e92594939a48e213339588994d49295329a893928f35a0ae42d52553e161229950525a89252d64e2827d2d5255b84b69e4b54a25a9ea972a8e9229929e8b151aba5a8da73412929b936b5548a09fd252aea7a4b0b24a5ac9c5aaa573212e2438ea33c3ca722ca1c755888b4965214ab51f43ea829696a914489ba7e9ac954112e51ad5721d48319e6f5ac9ba7e870873f92290a2d2912d9ea42588cf51ad55311)))
(br 133 (k 7 14 0x1112c4bd2e4cf2d6b72563268e2c66e1732124ec94a5112233792911458a48b256b2511ae8911624899c2b172489ec5ca3e9eaf1724889933c5c9ef4ec991e8da5c4da4a4e48144424536db3359209ac99093215eb323d7211eaba728d923296225247190a6d62b5192488af19e6491e6fa7859b3d6b4c8a791e9b33cb72cd6aa9) (br 103 (k 7 13 0xa30992b5464b8995a88b57c25111325792e2b4899021d925486367f0fa4ca128dc649395b0ecad44d258d98d4659a56b113e4c95e1fd26429664b96ab90ce1d8b65783c92b9090e4aacc44af4af458af3188da2ce622ca4a269d9168908921d16b32369dab495519092e5112cc6f1935ac8fa09332b09559a2d26a9) (br 138 (k 8 14 0x2f4b325c28c97a0ac22cc9740ad42b49b5e8ea26c895a92e51a449289b8490943d5e4890a0894d96f092cd464b9351c4b726e4a64a38a7a9b5a85b9254f536b59cac4a4ac249536389252d4715baa3211620e3411235897e5ec259a4588dd05095792f1915a4d94a46846c945891b09518811447148516136af1c430a25224b828c61abad74153c2de8290a46244ad94c941c56240c259a1fc90a6ca08c2ad2cc408b7a0a24224711dd36b15ab244ecb32f51b23294a428b1368d9be82162c92f69e2c4af0a345a36b72cc28c7fa089b46d62c9091459ab4daf612425295840ed6238ac248a6d211213f89a2b9128b2cd6aa9) (br 73 (k 7 15 0x25635c8c895c49721d4d152990c92fcda15ac92e4f62e5662254b64cdb1135b2973f48c5796e7b518af4acb34b8849b4489ec2c64a4ca12a0c8c425623092289668448be5992f410b3a5b12459364bc25532902e4b166a724c9164b9475d137a58cdad9b7092b66da574194d1c88889294b325d633d) (br 158 (k 5 11 0x5055d265194444fca56695e4b8992dd5248c13429449b64bca44bc85135a966b1) (br 148 (k 8 15 0x9b43c4dad427d7f04e465baa44d867358e647906af1922bc8f43e46a31574d8b99368c9b5473f1468c89b20d52972cc2fe1221e5fa8c8f26456d4958ac23262238a6d6a222b5458bf32436cbf4dad52214646936b54b941232611465a97291136bba7eb1624489637f09b5dd3f58aa3756685aa8c830de4fa6c51e828b02da7c8f51906458b34dc25528916a5489520c9b368a928c6a2a492c8ca2136a39f8b54b85187145936b511918682a8922588b1bab3445aa5127f) (br 89 (k 1 1 0xa9) (k 8 15 0x334af25c3f9725ba8c9d8b60538ccfe36444afdb49fae6a7d2457cdc954dd1c5aaa266843ea323535466b236358a325c91aa654e924ad1d367308f14aaf0995068ea32d6462d6ee4484cd1c90ad69a4bb6c8d8b66da764ec4da7e66c6c3694a9dabe8e2bc36334972bc8614aa32a4ae28cd68310e425195469a5351251e7f6f14720e469f94a48ca521292adcc9518a34b8a397b2314484a24a56690919a9954d942d46f5059249c834dd1346d2384a2228309446a35b)))))))))
(br 95
(br 103
(k 7 14 0x1328aa5284a4c732c48ca52888994948591a42a8246e4b21222b55ca3a16b3f46d2f49e12bb2128b2a2a091954431132515c899494b511b4cc65099087d2d62210685ae51140893c245cc65122ac9093e8ca2d42cd23a0fea52d41fd069291a93a269984a2233542a3)
(br 138
(br 132 (k 7 14 0xa4a262ed399bd045e95f5457f14a773f8836b441252932ed1a24ca34d8a35ba446685794a7f488f26108327d1210ea52b4b52457649a0448ac22d25da44a34d87f58549a891a4ec2ee6ea4d05618ca644c899645132eca5a088d1fd22c912229244a267f4658e2ec9f5a8afaa27f0823ea929b4655eb1) (br 140 (k 6 12 0x14a3e90e9931c14f9b9547d0a5a7d25594cabca8a9264a8290b34334a32be9ea11422859adf14f57936b1) (k 7 15 0x33513139122994d8b7a098e29ec8a44610fea112b85c854157846e82acb129b5b5352dc5bc850b6696d2dc5bd053b2833589b248999a24450b35215051364ca464a7a4a443578593254a4a4b74d4c931e26b1)))
(br 133 (k 7 15 0x1853d1765a946b9172b11212453228a92c90c72549b2ec8343b2655c451912b909228ca222659224529215192e45ccb4b53351205ca467294aa289464db69095a469e446ba15d9c9b4a5579be49cb937e5a2e5190ea3f9471166852c456b3f0ea66a5a49e5219a93ca5496488ea4f3d4b52b9092b4d5374863323050abe42485464e58e3690a325112c65a5aacc4ec48a46a19082ee42449634f476334d) (br 148 (br 89 (k 4 7 0xc290c251932464a228caec5da268c96eb1) (br 145 (k 6 10 0x2af2b1363fd6428d36bb141574df66d8caf2c42d4b14aeaeb0afe92cec56afe5894b4983f28d77090abcdc9fa7b73ae9615ce1327) (br 159 (k 6 12 0x24418682a882ed271febac9488c92d54288a2493a125a95eb10ab218ae4457619a5ab3ec4a24fe589442ac57cad264ecfe15aaea451954541445765f) (k 6 15 0x109464a0927a88b4a77510b7b8a44a196ea6d045697a5ae1448a837784861212514c84d8fe5b946914b59250a324b55188a2416a89848b52be26b1)))) (k 7 14 0x2cd23244a514aaf1212d2a696644c7448cd490d044ca9a9dc8e12121da9418da648d2544cab48e9128114ab18c919425691259c91d5953b4d6133f0baa369da664284a4b235c891a4422ae622bb1412052d8c891ae642888c722caf2d5633d)))))
(br 92
(br 133
(br 111 (k 6 11 0x1234d4cf0a55596e578ab106af359466d8cf3bd0c2244d1aeb24fe3a56d3f29489a7a6c33c894b8e63d88f53cadd1d3f578cf224679126b5596e16e891ad372b) (br 90 (k 7 15 0x13d59a6e95b224f44d1d52b50923390af23d2255da14958133543291224e63ac5aee26cdbb19394d5374ad25a792993b4a4f5494e559cc93d58d2728cdbc6b025665a4fd2333d9b1112b478a54d83a9924da5649abc53d9349d3b48cea8f33d6721) (k 7 14 0x12128ccd24206d59d0c9b23d5e2bd46488429565292e5d9472112390a44fa55d214459b4f2424894619e3faec8f4c99b6b0b129658912919c99288943286b31435455e69cad270afbbceca515ecf908acce5114853b9688933d2166c94a9)))
(br 103
(br 137 (k 7 12 0x4cce5254452129e56c242866a4ae4e1dcfe4693549c8d5991127a95a4f2155ad44b52588893444fe38a4248529a19214a64ecd0e650888ab4b325690a851e4a93d55890a84ab2555ed312b1ed1e4f92b4bd4359b7c4f966445210a51e48511a7810d6a9353ca623741486124ac7b21c7f46caf27dbea9) (br 89 (k 6 12 0x4f428652a0a22b508d23dbe5aaa457847b4c712356a54a1ca0a5a4b6224d6732f2548ca1e93894d0ca1d1d0f49c86958af2eca9c688eb7cb542c844bd2790ab7090e2254731dcab285a6b1) (br 149 (br 65 (k 5 13 0x15151e8721465894bd2d4e427caf6698d16485476424d672df0a0d464325129669f499) (br 71 (k 5 8 0xf2cd34c972a49cadab51526f92e7b14f49d6a93) (br 47 (k 5 8 0x12aab27c87234d308d5aa4c26556439264f9be77) (br 41 (k 5 7 0x13b25c5aa1e9313e3b95e11ab5499ac2bd762ec873b9ecd3) (k 7 15 0x9928eb537c9c9479096b4f15ebb83ec6539a79214a5198e8b59ddfcc5aeea7a3a9dd9c4c96a4b95215227a6a9ca3261242b51f57616aab2ec87698909847d26490ad50f499dc908d32ad9a5a93bb38ab1ec9f21c25cc23e96abb3b88c232549a7413084d67b1150547485295a9394a4cd464fa27c7b1ddbe2f1be6695e4388d254f6699264d425cbb1bddc231264b13555cec872c4ee3b))))) (k 6 13 0xa8c848c88cd056f4a6426119a429f4990cd4e52155ab6df1a62d5260df25d57a7d0c90c9d560b51fe86ab258b61526990655d0d673d8a90ada1b4c69d9d2329e4ba0e7628691a763fb4c9316eb68f))))
(br 88
(br 158 (k 3 5 0x91c847d26444a7ecd) (br 163 (k 6 13 0x2cca529f234fd470909fa8e124ccb48ca4e4d9463f94b21176852442cca32de124ca5c2de469fb342652e26e7eaf) (k 7 15 0x12d1414d67288c94995d488d7488b3446e829aa4659c24d2aba969594fd2349d22668b39082ce42247218c99b41309372fb2146c9c8bbc1a36669b6b3a9690d048da4b3548e1236d234cd445fd2b43d765b9a612251aaebb2ad4b1329b50d2b9f884a6c8f4ac994b89f58d7f4fcaf23d0f4ae46264612149734d6729)))
(br 93 (br 89 (k 6 11 0x2b24321490ddd35086bba724d8aa2350a9924297c944648d34e427d159a0a5e9ea523533d51d29888a949cd390ad42829f13d4650523286b5a77475952990894d1e5f09) (br 77 (k 6 13 0x3352d2533948448d7150cea9da7e4fd23a8aca48e521fc9128eb70912f4fcbe244a248cda334a312a7f1246d215121b54a9927e4492e25e439473f48c9794843d6444b34a3ad9114a52111e7ab5) (k 7 15 0x1274fd3c295234fe7cad94a91dbc94aa29ecfcb7afe9193d28e7e7f29e4a53d9f93c91cbc25ebbaaeb7da4af4fe5248caf4bcaccfca59b92f2bc8795f43a3a7a2761b9fc5f2bd0fad92327652ad29fa47514f55ba7a0c5648ca46cd4f5214f89f21c7e2a34f2793d4a61e2764a8c69748d5e48e5e21e97d04a8d3c88a529ca42b5494ee21f4346d2f19a7d49446a65072b))) (br 63 (k 5 8 0x894fcada4626427e86df44a6c2dca34492e91a3c3d8a32acd32dd133709113e5ba8f414451313) (br 68 (k 7 15 0x214699b6b52d22d309699a56f83ac24a2aa9926696a96864b7d250eeb54b702911a6549134ed6aae8b728cd31364fd8d234fd9a44e5a44cb31696dd0ca39669fcbe13412b28e8b4cdc83372aaa6cb323612ae94ba09671670947559929335125a37cb35656aa8913aea4e3ea4b11) (k 6 9 0x152af11e87b4cb728c34d363bcfc2bcb74d8b795c8c8489b0d688a356a54acc558b32d4a934e5697)))))))
(br 80
(br 89 (k 7 13 0x2a4698e2a89292bd5222c92a572729f1d44c389a646a96421f4a515e52a57218cb3c12790ca58e4596a056a1d6a6fca552930d30fa4c91631a6192abe4229f214288ed65271994a69292c856a2d5530b0be4f85b59254a327514f90a52b9b3d5e10b4659f21224c924d4a28e2a59e49c84154693a92654b26271518e8989b8a91649d134292e26d46b1) (k 7 15 0xaf19b1d26d3b13651ad48b2264d95edf16a54a9e66828e263b91eb5544cd22657aa59e5744499a67c4d2594c444ee8315067b36528aac4668cd8e8a512e57946cf42e9e22c9728ed609b1e4a322d9a5295f4f58d6b8a84ae82cd4ed272bc9b22d5221667b35bf19089a56892c65285830ced4f4ac2be82a4c4e2a2967242d52c9))
(br 77
(br 89 (k 7 15 0x2a2a90e24c93e8c9928944455ce240a225a4c71b4a955d2a55d0e50d295bcaf90826a4a6f5189ba8693c849093ba0ca51197aec252a94e6322ee4288cf42b4812a44c95271848a38c8752241270997a261de82710893a90e2bd32816481d626c990c54908e25a8c94763288828d435dd3cb554c2cab837a5f0923d464248f4592e21357698d32ec9f3683f24e899bc9923d52b1) (k 7 15 0x5d9c4a58aa6438a4c5d97a54a045798e254a35d92691066a4c715489342cbb254a317649c252228ca41c5326f9154e6824089920613191762ed4154c4438a225a88ec4488dc4818582a4cd389d49303bc253b388627f0a9334ea498a32a4cd3fa04518ab24ab9a61a694a228caf64a65ecd36835b4d16334ab2f4fe4892e123669e52d4e52929f1927e97a9f095d92708f0944d46b1))
(br 89
(br 88 (k 7 14 0x958ca428b4944e521a7aba92933270ae9e48552a2a7d10e4f9564a8479333b1ac67aad8e2550a458874b8b75185bd1c51ce675294870ca3a99f39252c95484650ec719e43c84a31f57709115445213889f2b4ab255a65b916116b751852d1d5313) (br 100 (k 7 12 0x2d4a94252711152a3a2332157843aca4ad645292aa3ad91d424af94aec9683ec4d2d94a245783ad06260b7389528c9d4bb849191d48930909408af1525b9a71390c545851116a92c8456a8d5e277211c54b0b) (k 8 15 0x2d4a09be09552b3e4221c954848b2d5771d2425ac9c21c7533c959085da2b21a084bd7721459beaf06f37d9f1310e33caf21e826fca457851ab689d1c97a431d4e4ad6789310e3994a710e34722621c7d94d04ac99f51448978e24a95a8711a2090e4aabc519594bd4a3ea257614d25d528c96f415445296a2ed51549c62a2ec28c9f255768924c2a54635941438a997897aa62690b3d030908b42d654f4c7a791d5aa8219f1d24c830b52563abb528bb5048b37d5e16a6fb3e27112a2a084ac8744c816799c8315e9390e8eaec75908a928ccab5252aeeb1890a86a0aec9facabc52a9e94c9c2eea2a093d9cc7632504978fa2a5294bd0e232216a2b2a532157aec17caf4fd2f5d96a931195469241a4a546fe152a321eb62432789b3ca89598cc561299)))
(br 137
(br 100 (k 5 10 0xa319a892129cd341c5263591226b41308a21a69ab353921c69425031516e63946b1) (br 136 (k 5 10 0xb531d2548a249691b21d6aa79466995ecf294b1) (br 84 (k 5 9 0x61144712049109128e52a390e8916e5195e930cd44cf4424714989340946cf) (br 132 (br 88 (k 3 4 0xab33c67b4ca3a2aa3) (k 6 15 0x455228965c48e0d6f56c2bca348d1c2dd4733512710bd4498481264449d4488815ba4c1c48150512cf)) (k 2 2 0x15d19f2d)))))
(br 149 (k 5 11 0x9502d8da63d4532cd50448c449c8a0b35278cac424492ac511668a8aa55d8eca43361658a2ac9) (br 71 (k 6 11 0x2769b922cd16b1d49c33cc240c6430922204a919a612462a2054159d2f67c2453d0b67c4431e121152258e67917093e90e528456764494a43a4f3723288d3d9ab1) (k 8 15 0x37e322c53f94a22cd29eaea4b27093388b7a8902488ab244c728d622c549146a7aea668ad7709097ced43133191be85a2aa90a1d04b194a16c94459a2a491578b15d56725e48d435892747061a892f21ca324d224bce258ca45059a264a9979461772f28d2234cbb28d6315176334bb21d2628ca8b362a28cbb4fd635b33e122b6a6a7f294f50b33e3a2a511034d9b378ca72b119a3e90e57a3ac91755894797a870933e9e83)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, true), (103, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, true), (103, false), (83, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 0 := hmem (84, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, true), (103, false), (83, false), (133, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, true), (103, false), (83, false), (133, false), (108, false), (138, false)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, false), (112, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, false), (112, false), (108, false), (106, true)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2.main
