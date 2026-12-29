import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2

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
    ClosedState 116 238 (0x2400080100000002000000000000000000, 0x15c775484010800000000000000000000) ∧
    ClosedState 116 238 (0x400080100000800000000000000000000, 0x215c775484010000000000000000000000) ∧
    ClosedState 116 238 (0x40400080100000000008000000000000000, 0x215c775484010802000000000000000000) ∧
    ClosedState 116 238 (0x40400080100000000000000000000000000, 0x215c775484010802008000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 107
(br 131 (k 4 10 0x10a52abc2ae85185494a572608b790b4d15) (br 105 (k 5 12 0x4356e5cd345688f5587b4857252c9423d5723f4b5450349d155696e4c8a793e8f4554ac1) (br 102 (k 7 15 0x15e819131505655aaf264bf9b956225734d12d578408aeaf8aa4206d1fd5e4f95a8115cabae64e55e0625a8aabd2740ed61cc93ae69ac1131578af84a424c4c12964e594b4a0473434b98190394c94568c12dcad1835784848582af26ca1294ad17eabade0743) (br 138 (k 4 8 0x409662052a4788f569574844aeaead9494ac1) (br 129 (k 5 10 0x48d34b31f4a512284ab4529374a5434acda2e473234ad295222d88f2e52990aaec1) (k 6 15 0x10a52abc10b4319321583571ec215828f13e24516b71f448b1abd8c1abab55f0911e8ea5201247f23eae90abcb727d2a598b72e4912cd0a56b061327))))))
(br 132
(br 86
(br 89 (k 5 9 0x1032d48524481a52a9122a68f6a1ac2496524cc472d51eaf15e8b) (k 7 15 0xa347d4f11f53d825aa3c8f9724897c4c4608f652a3e862863dcc47d29e5a9728f17e6e50d362e28eb05437d898a2a8122b29262b989abc23e6d558febd9461893e23d1347c9f60b7c2e92227cb59888b2bd033d89bc651f9f93144e2ab706992a3a94a2a8c8b71725b97c8f1de3e4cd5741b4c558ca1fc4b21c3fae4d36088fb04be2a4b528c36946df0be36b4e624dd1b8a8df28c85528f6cb))
(br 142
(k 7 13 0xb53349134c4dd4f51d3db0b04a6a7a94a6ecb27a9fa52df13f519bf431725799a23ea5cf533173430cdb8acf37a68cb334d30f6c7ad899a976726ea1d750323ea194362d6799dc58231c93996b515e45922a559c945c8ca398b75591eb09335189eabc99ae6b728eae0cd27cdb57a9ec12aea356e8629b33659296fbec304b35555199a3e47e7e31cb95f67a2873f1669ecce6f19)
(br 177
(k 7 13 0x17ea1997354fca1ccc6f85baac8f37ca3a196b0fea4a064ad0cdf20d7e4d84f906adae72753d671474365cc43d8ca429a613ccb1967b194d33a8c71967b194d34f8b9214a52d4c148c7cab8a31ce866f82fb04df488428dac12c8c128cb731cab3395750ccb37cea10a3d9474d55d43a390713)
(br 170
(k 7 13 0x31cb329a1fc8fb1cd365a862dcaf6f8af4de362955d2148d929d42948d3a8fa590952a4a15b8a32a57219aa322d7e579669f10a47a36658af6f88533471549a68315e4f9a6519525997234ca931cb94c4b3469651be853e8c72cd4a91)
(br 79
(br 198
(k 6 13 0x54e6465454d355c2551e6f966691826fee45496a1954a4ae849699a5a84899ac117d1a59a0496a43591151845f4952a12860a549aae8ca3a83997248b045f2cd1a3059b71)
(br 205 (k 6 12 0x2e48f64c69204639a72555d4337c8fc6c57b0aad99f5a53398a7e2f94d5f55d1224296b2d0d6cd608df55d1b8adc4b3) (br 212 (k 6 10 0x34c5ca24a69d48dc546fa363aaa244a049489a225023a96a2dc892fcb32e4b53e8854c47d465256686992266b044797c892cd1b71) (br 219 (k 5 10 0x11ea1b12bab045c98ea1adccb37c1831323ee35715e26e3f1b) (br 226 (k 6 9 0xc12fcb52ccaba866fa4a8123692ee430aa28aa7ba1137d0966daaf24b55d5a67aa8d643e902968892cd1b71) (br 184 (br 89 (k 0 0 0x0) (br 70 (k 4 8 0x1250b95f9062e51e4ab046997e5497c5c95289) (k 6 15 0x4a4c7578e65c8d295063a9aaf1cc694a912489724d194750c126a2a1ead42623d8be955b9725f96a449f424a4a20475215825a952cd))) (k 6 13 0x2868daae8aad4d32a4df10ac111eaba864cd432fcd32be3619ad7b049e912acd35934553f2cd6e6f8f4a8aca4487d4092d224d29119a455b55969a1f4cd40b7218e59d34d275)))))))
(br 163
(br 72
(br 82 (k 4 6 0x928ca5d1b41a49a30a352d) (k 6 15 0x69204b31026d26e5ccb42cca16090a549a6519be2cc9a34cc72a4b3a88c730a340beab284a92cc69469d45990a7d08d608fa5ba36b5))
(br 65
(k 5 10 0x133609528f55caba074317b57c94a991edf46cd3)
(br 44
(k 4 8 0xc12cc92a6e89ad48523434872236e2409d47d)
(br 37 (k 5 9 0x31cb72bcb334c6f9660e4d9a4a27baf24b99457a2515b9a675) (br 30 (k 6 14 0xcec114c7b0af34cc792a3ca7d855715e3faae81d0c1a74f2bd1f23e513ab2647ed28a9669fadcad94334e3e5fa331b18e5797edf) (br 23 (k 5 10 0x2ac9b37cd3226af226c718e81adcb33262bcc734e4aaba8653caf5b9be17caf49e3675) (br 58 (br 111 (k 3 5 0x66aacb731caf) (br 141 (k 2 2 0x49caf) (br 146 (k 4 6 0xa2b88d34d0c7468bb311a75b) (k 5 15 0xc98d347d3f17c7f2bdd15b8c14790a11534d6fd1288d34d55d43)))) (k 5 11 0x23cb560aacdb26c60ae6ad8d2668eed319a4dadc3b93689b1c47abcb3))))))))
(k 5 11 0xf4811b469165609465c936548c131d668d0d32a51a751667d08d6096e8d8fab5)))))))
(br 137
(br 138 (k 7 15 0xb50d6508fec72f28ca5249caf28c59a1495296c2584a5216ea31ed6c1182ad182639524c8c7b0ad28ca9256d34334953f90a548e627d465a92b4744f27cbf63b2c2acc199855ad55f0709aa9299d3e522629aca64e2928115c6513eb89465799673a998edf) (br 111 (k 6 15 0x54e624c652a0a44529121ccc754d829f1512d6626094aad16e21a40a0e94ad57132cc124eb7182c74f84ca530d569298ecb483a62569311663a2af1d27d8f33) (k 7 14 0x2dca355ca3c94cb0af496fe378cb4957f2b1312095e9f04c63e8ba8ec62bc8b4a6ae15aa526a55a6e5cb055b1696087f5a4b528d965a64b312af2993865a4a96aa3312958e49c5f47d4f26294a4eaf29e57aacc7a5a32cd15e958bf4f9514a4a5aa2a0a532d66a0f33)))
(br 102
(br 138
(k 6 10 0x2c29914f9baa6892a5694848da66a094f9487d9b9214cccbb1c64aaa42b08cb94cac28d2114663b2ec215663b2c8e906bf3edbf31)
(br 152 (k 8 15 0x32d4b22e92aa62a6439490a6386d982a1d6cfb2fc8c95294adab4a665f2528e9a699a0e7e4756d4ce96df33ea8ad25190d4dc144fe698ad265476131d96434653043ca1a32d4c5fa3f290cb94982ab31dbe2ac6531c46982b969418475c6e64895469a224b9264ad92c9cac8a1cac54ab4911c860a6465a86b926860ae2168722b47928ae456aa5a1309712872b51c8ea8ca5cccb514a914494720c54a7c4cab51da8cb4579b65b94351d1717c6f49c2e6873f2bd4f4d856a6c57a6683555479b96355499c757e16c57a9e5fd0d4d95c0c196992a55632e1a638c132c4cd0da128660996395c8b927e4b21) (br 148 (k 6 11 0x1374ad4f23e92a6e95a248ca6e40d332b52da18b0942b8a3abf50c56a3b1f6f91f476373f28665856d8d1d4663e9b8bf4dd4b40d1f928b0c8457c0e56c1) (br 140 (k 6 11 0xa7c7d1d31c17eb73065655d4d31e3a6f93792c0c1d551a68a1adcdf9f83aaacb960c8449535295565ca6e63ccc65a868f8e6242ab98f3f0f6abadb4d2953626cbf57860cd51f4cec71b) (br 144 (k 6 10 0xc8a455527c6093eb932c5c98e31d9623e54aac8fae5832b23655ad24ac834c91b4488930573251722e6aaa985c8e6c195bec928df155b4c951b132cb528c8adadf46e7f0d) (br 172 (k 6 10 0xd0b04a56155b5a4a393f9595b56ac6aad948fa4e40d3318c9b8d12b60ab7791675f93f86ab6a7899c968651d5b50c96c366e534a3982a6c6cdf21a92cb53f8f9f751) (br 176 (k 6 9 0x4fd2716349ed25ca245a48993ac6a7de45e58d938ad436068d9d430431e572d6364eb6d949aa3a9690dbc92d496d351) (br 180 (k 4 6 0x1032872d4cc96c7d2b24e556a325) (k 7 15 0x5064f1f43493c952d24f2b2ab6d58c4494f58ea23ce25810c793941606364765a40d274d52d869f695aa49f9823044a6155b2690349cea44ae41832752d1b8f83064e81a5b4d50d5b958a52261b791824aef29f94d4fd723ed5371)))))))))
(br 142
(br 90
(k 7 15 0x3054341d1b06f3ed1fb78adbe90255d439491f37d8e8dd2441cdf2acc746f1231d1ba695a27b291e5829524299a4e2532b4cd3d49d1f63a1a8db2c2970732cc15362a8dcdc4a65a3aa3646e4e18251a7a86d0d1b8194346d4d262c190ae41ccb92bc9b8d8ada6375576062e64f25)
(br 86
(k 5 8 0x69a44a319681a36a9122df13f4b5be4a52d2a496ae6068db04599292958315)
(br 70 (k 6 15 0x63966a90ac9a6a2b0a428cb046f9a663966308c137cd331cb3948df34cb23ca92147038c8b331d5291059465223c9f41fd2746d8240e5a304b340d226991b40cc154ae44858e9b) (br 62 (k 4 8 0x6395ea50b331d3d529b44853244a53151e491) (br 58 (k 6 10 0x8a8fb4c6425498eaf15e54a369b2e437d52308df46e2a1bec74893d3eda92a44868292ac298a7ab946582a5) (br 54 (k 6 10 0x6097e3798eaf26c32d1b4958e579214557e599511853d2369b8e4196c74dd1b9ea649eaa58240e32a5) (br 50 (k 4 10 0xc740caf2cd4a5caa51518e69a4479) (br 46 (k 6 12 0xc72e4af2cd52a508198e9554cb51511b31d5e2532d665721a420d5663a36992a440c61c6a7ab94654ac11196098e59a4479) (br 82 (k 7 15 0xc72bc134614f4d23892a0c24ae353d5c84d4f4954ca32c104d2553244c541fd1b6fa6e2651546582639669127a44aa4388b924a8fa3254d45a11c495609511c460e967a4488d92a44aa62a1d09922519489530d) (k 5 10 0x549594a43ee5298a42b921d832d07db055e4dd74262c12fcc75793715))))))))))
(br 92
(br 167 (k 5 6 0xb52524a64ec129615669a35832113d609461318cb055b03) (br 147 (k 6 12 0x12555ca396922d346cc710a27a26a15753a92a2451a56b0430469b2d1b3a93e4895aacad4abca4818b2d358321) (br 129 (k 5 9 0x55d251528311a328fa5aa4451cb0a8f2b245825194356a4b31) (k 7 15 0x15eb5304a397f073216fe7f57caf958ad0fe915ed6f8fcb4969975716351e5b4b095ab7314365a257075363f3f09a4b4fe2d55e518ac9fd1a1223a9cc244b5acaa54b69c8413e59b2d2511a2eb06422a49127e5ac7046a7c59244ad6096a2458f1b))))
(br 147 (br 148 (k 5 10 0x2b56310d4d97e9e9337d8b52b63edf10ecb15548c6d57) (br 144 (k 6 9 0xc124a306575318281dbc6fa0609a92adaa5608915aaac304cb95aaa988992364ac728e5aac6819a6958a3b7e7f0d) (k 8 15 0x304b54ac544a8acd228a8a5255829910e5784fc35473ed2b52989488691be91d4aa4528fa4d85aa954d2ce1a7d82ac63d4d99a6b052d95de426c7dbc92b245537117192aaa4967a312d0932a56a56d869f624ac724b5395da42454a122c759912308f22b4b1a56a560a2b612567d9699284f95a439231f27f5b53c86cf537089304b34f95a2ce8f253eea35905a9965fc342fe5b5325b616f83c9527527d6137c911332563925818959226d1759d16a4894b2d152489128d0aca9487b0cf4ad608cb2a663b7e2b31))) (br 152 (br 77 (k 6 9 0x9593ecb52d252aa31c54a7cad20e5adf0b52b5bf3f0916f8b556a4b030ab5853f2a76757d4f45dbf15) (br 72 (k 6 13 0xab214234a52b5825a95251c0c92b1c4b5218385f4fe3ed30c0ab54d6095214f2d5336096ead536a249696818b590b7c15f294b582639bf15) (br 67 (k 4 5 0x609972b0c152a0c519be6596aad) (k 8 15 0x40cc134c23d825f96a86a0637d8f6318e2fd569b8dc819be8aa4232a6e86d3c20ca5609524ad32454d3484c74a8494ac9f5a825b8d36c0cdf4548accca32d55aaf206698cb2fcb543503196c7b18c74dc6e2428aaad61195374369e18251a4b0317edf1bf1534cc7579a423ccb27d376097e59892c0c5f9f6df34d215797c6f9a68191f4dd8e31d03958c732cea34cc74faaa41d434dcfb07da545f23d825bcac9f579cc2be4232e2a7d)))) (k 5 8 0x1b54d252152ad4f583152428ca1a4864adf21a6f886cac90d54ad92c0c90892cad6ad3)))))))))
  · exact (br 138
(br 140
(br 102 (k 8 13 0xcb23c0cadc710ba2c8d291051504ca0cb414a4594882897e59504913ab047909f2e848976ea11eb72bce210e499d47960aa438982bd292a0941145296092b5c4d7ba85d0ca452946da6a8453c3e556a64c4ee55c8d9ff554183b947551352234d134f9555a6569909b264b235a626b8cb236d31376fa9a8dc0c4cc4ca3b7859024164ea389237150434cafb7a644a1364b93216c6d291164f9064b99481a2665986ff2886d0da75424369a411cd29123c2d92e48a652608e8fcdd290b2b3a3f1b23eff0da3284a4ca3d52ad) (br 94 (k 5 8 0x5693e6ba56c12ae99a424dd5f032124255aa3236998ff4255a8993edf) (k 8 15 0x60d15090b44fa54912646910930495489132a4d34f94d959ae5d09942922284a90b509534912121d12298934952e9d497909516367f94528e8eb891f3fd3e305af3d17e5b87fadd52509324a9b451a061af1b23cab4a5a64c54542491146499a6811a6519458221cc33fd9634d6ead05563695aac1ff3649b0c4f95a4592ecb60851e7a56b06060d7a6c6c35e364091e30507a2944558da5991bb4897a2683b04af3f9079994d4f68b6f23636a4da6a5)))
(br 149
(br 136 (k 6 13 0x1871b40d2d45c609494a4b391e2ca64c12d2a4a948d8cb40d1ea9152afa859b6d1af8108fd2d8161d334b557a98c10c1284f25e58f4cb35560da329425ab34bc90ead94cc49a9525babf4f) (br 144 (k 5 8 0x15e994a42dccb41da64da4cbf29a5148f4a53766a3aa9) (k 8 15 0x16e6598279206579838915e668a466982590b74790255a241b4852b424d56cd699363356e9920e9795a4f4ada2aa45b8996196656846efe516d234d5fa9a644495b710cb9a849ab4c326489699a59a818af9a71b23ccb26a69c1c4c4a249adc1448138a256a1a6449331b16169c1d5e2d4ad4dd8b20e65d14a2a3a89c6d534926a30da64d897ad4cb30cb716ec1288cd2dc8195e9b23683b4d260754dd6e5793246d82cd2d4952068391e334c31c5138dab4699825ad74bfb2a25c755246d3f2bcc123660c0d7f29)))
(br 131
(br 105 (k 6 12 0xa519a14acda2d55130996694a8308f5593261a9e9894a57a26ad29e14aab22ccb99ab614aab56c8ba9c3c264a9a593189a371d) (k 7 15 0x41946499666d85a94ab38991b2aca9946cb17edb3f8518e2790e329158cd1d4a5214aa2bc6d986cd31d4444ed214a92449692c8ad2be5244ccb36cfe122578cd389e5291584a55a4497e5e942cd254568b23caf2c12bcc63345eb04ab3505693ecb21c89b6c4895ac36690a4aa1e59848a4c8727d6a236c32cd5ea912a5297a13ecb21ec336ca344d9a44cdb28d6ab7))
(br 137 (br 107 (k 6 11 0x669a71b55c56cbc27a96a2541bca121452d94b0440d86a30a2a492f2ae129491b2ad0915a5eca65ab712f3896e93) (br 135 (k 6 14 0xa4af4ad06f99660d44ae99b61bc9314c8df336d25852f55e5237d6155e936f1fe4bd5794929a09572be9251282a4aa65e567164b394cb497aaea9) (br 142 (k 6 12 0xa332ea25b9a77917981951b3a645a95aa91125e56e6993254cc46faae2acd3a689688f6728637490a18d9512623595a2c942612a46f951b092f824c4a12cd462d498ab72b29) (br 163 (k 6 15 0xcb0a32dc99305bb6692a42a7a5e914999094f561505498d89ac6e3f37133a4aa6334b9b1aad2f6ce424d38f9c4b32c29e8a159cb347e92646a34d) (k 6 12 0x12a52b04cd14a66b4ca916e6f9829694a262b73059a9119a6097ac68409570950459dbec78b643ca4b3d2499358d34d46593f7198931545092a5492663ead))))) (br 143 (br 105 (k 7 13 0x14d4442952f9d8be61a3c4795c889ae4da04a6aea889cc4cd7352d5ba691d51cd79786193f3388aac6fa5e88888a5eab1868f2055aa393e87d4c35c6ba3aa29c4a2d34b3486962b54727d0fa9d84a48a59d8a4d549f6694728e56cecaaccd2f848ad6193b515094b5af1b) (k 7 15 0x9151d2d27d1d2b46d861ab54728cc4a449f35e3628a6ba131b9f97b46c8da5f5557d3547666cd15336c84a4ca38d96665865ab49f47666b509daa55123647666b74d5865596628d334d596c12770f276ad936244938da664cd1b5b89da63695266adf)) (k 8 15 0xb761c6cb336c60a2252509223295bc0cff0569aeb5266df6d9869799632cdb56c8899669cce2e14659b2d5b252d3065b4d5f2de2234cb76fcce1e2b46691e6f8c630d5b51444c11569b8a2db460e2551bc8b528ed22b511a494743d2f17f3b22333948912b4d78488eb348528ec128d0f0ab66a5a912b532b7252a28ad9b8a59ec7fcec8b26e5e3352d474952b58215b6d19a3fc6556e2622a914f87a3a5e4b296aa7b7d5a6bb4e0731))))))
(br 143
(br 111
(br 142 (k 7 12 0x16687d0d6b4b4145cda9b439fad627f4396b6c536966d825aac9b1568694a4dd2e7e96a1ed314d6dace2322895294b4e7e59d964c61f3b061505192356f4f556133512a459c668a9bccc9ba66a2a1b13) (br 135 (k 6 10 0x50c9b16e5e91660c4c2956a2956e15652b34ad4f582d3113426cebd8764d8c626d16cb040a1a852d54a43522b3) (br 86 (k 8 15 0xa7d4d6b52c558cb4328e7ecd10ea993655a5ab585ab4cb72a52d62697310cd2d466a6da651cec60812f1aab28d9ab890e34c935249952ccc9889bb3666cb0308f2478ea45aacb73164da4d9a3349b0998ff51acde4566a33b5249952c6c116a51d481234b769a8629e5bb4d264d94634d4318c3686e9328d970910932909949718da1a294c14092931b1b0a95249733151b8c27525ec65dc4812d50ddb8b714acb34cdb26f3713) (k 7 13 0x29484a8a5aa350d06dd154f66a6226299528b72a449996bab06125994354c6324cdb4cca319aa2a1298b4c0da29b4d9aa6b0446a1ab348d545cc631cc69a873b66a9e9888dda489528d326cdb2ce120bf66a6284d4d6b52c4657bac9525fced430a9a865491f5966a7684c6d2347))))
(br 105
(br 144
(br 74 (k 6 12 0xb0932a532cb51aec125d07054cad221d6aa4f8736bd344c9965a9564d186849ae4f8b5305232d16a8d) (k 8 15 0xb72cd226097448982c28cb26cb4309970d0a8a958223c932943288ab74887315c8f4c8d7264458fe328995952960a455614a4c9232b2564da369da870f6189307f2e8caab1a42a89a98b1683912995c81756e618d24ca450f27d52cd095adc97256c348847a64ab50e1e434ab6b86ba1f5116e6111e3f9af79529b4609665c891184ba2dcc1514da304910ae992a4245824caacaaa1ec320eb9668a52ccb92a61a751665c89da868da66b728d222dcc32e4a5244751349b9592b53d534ed43878b72cd8b26d3e8d182478b7304ea3053e46d3123660ced438794d29488982b926d3195844adcc128daeb5))
(br 132
(br 89 (k 5 8 0x19688aacdb2a435d0f5b8d24fa142a56e518b927d1e8d09f65a862156e97a22a5) (br 166 (k 6 14 0x13331ab2845982a52d52d236e2910ab6096b4709e2951616f2a71abfd4d172e8ab334b7a78b70feab658c15aab4328b7398b52451e55a7c5c93655a36d70a555972b0a8a52eba6d92f28ccb8ba931d) (br 56 (br 96 (k 5 10 0x294308eaad1746d25ea9aef3d3351d24a2d4ad2965a369458edc4a1a5f17) (br 75 (k 1 1 0xcb) (k 5 15 0x172ad2352d4299a5a89f474e648a942454a6d2a44b54b9311b4454b77075428ad6689127d135b))) (k 7 13 0x28ccb0cd574ea5171a448855767a5153d2452d4bd1dd2a9425ea524ea68eae24757f35eba8b9454f74ac1267311823046d10a45a949756899b045f4c4894fa1e8e89f12643d6e88b04334855fd5a4fa3aa54c4b77909996ed250eee32c8f226b64452f46423e665b6092f8f))))
(br 141 (br 166 (k 6 13 0x5dc996694aad26c9116a9f11a56aaa57e56c327e9589692a995d6ee30c63c5b02d728e27c6354dae306ab3b0db2b49fb893da39af132c2a09195671a464b5bc91935d475c6a345) (k 8 14 0x754b58d4f466b02a29a11feba968c344cd79eb049d99a899ae8928a4d8b59d8b56bcfc6194a5ca8b070c120e4b912cd26c66a943061e6b95ac319a5a9ae2293d56ae6b23349b14a66ab50f27cd712e36a0e5a62260914a8a5219a28a525e27a51ae898754a53d2d68a515524f54560582232a49d45653b54d498ca4a612259a44d2935e5a16a54982754b46125b29282a4a528925aa2cf7a215a5c93e6b99b590d727ea22a48d3a8a53067a94d143354a4b98313d29c46bad230a51ea25468acd09f66cec9da22b913e4cb5c6bc4d82334d71d465ab52e1865b972851842da8a36832aea5ac1097a2a6644b344fad54a62d771cca530e0f79)) (br 135 (k 6 11 0x277312cc64d8195a7659b0553196518b999aa7251724a54f6688f1cd2b61a628ec1c598a95473630d4f99d0c1565f668e61cd724d88f4ac9b619ae4ce6311) (br 153 (br 92 (k 5 10 0x36e5c7363349755931a58a56da76ad131839114f51ea1a9f2b474a299b55) (k 7 15 0x41d4d4bd1106125d2224c994749f222a1a9f2b28b556683b92f074bd86ab0669864896aad5593e8eaab6f11d27d56618ec4ed1330d56b88cd4ecea186ab8e96faa8ab9595c334c356aaa9589f1572b15d9651a5f530b35154a1112fcad55669455be3a2b4914bd1d9d89109e31a766dab4a9cad1d61a3c6096a5992281)) (k 7 13 0x17151d4d27d251614bf4a474d7dd925c790727ef235d665469b4b04fa3ca3a68a7a8e4fa3e4a6594f97d4c5edab5bd3f8e8bc99729584bcd268a51d51a7d0c519434bd4d5693e52c8b2adae5352f8ec4c4f582516866594930e0e41ccb536b219657e0e9fe96632b))))))
(br 102 (br 135 (k 6 12 0x27f4314395a760b6a58e631d0d56c30e635e865b8afd4d6720f2b4fd871b0b7558e7130b78993f8da6c4d8d1c1cc14fe364c4c189a8c8da7656cc1a191b9993189946cb) (br 141 (br 81 (k 4 9 0x83985292764daeea396e891837f35c23d86ad) (k 8 15 0x35d2b09daaccbaa8ab95ccca998c67d875bdfe25a4c57d87a3c4c9f921536aa2deab0ee31b0c36afe44a6d224649b2250733e5a936371378707153632a1cfe564f9ae730c332cd73993c27ade5dd0753509cd87fa4c44860cecea6d0891d4da3d1676e30c9322cdb26ccb424965243896e4da9426cb752d6c23952c1187075693e3050711e4993632d82838c6ad27efe1cc931434d8dd8713e566b96ca38c32e54726d2226a4d5ac932d48b32c9b9590d44c8b2d4a90e254b2c9b568568e64caadae97)) (k 6 9 0xcb30c899b66197f35d4751cb44ba2661c249893195865a26ad27cb3c76124ac9f90ccc50d199587f2ac55a2db73f))) (br 96 (k 8 15 0x24454d86659fc8ca2c3f9528ca5c99a8c2dd1961cfc1cd3e548735b85d2d4959b53d4b43f92ea5ab4bd5592b1ae959746ba566d2573d4b41d6aa6ba564b92b39a94bd0baad61845ab54727c7f99f61cad9612561ab4b52f5471b0d7a1aa232ca38c84ad865a9571b12b619673f2573328cba18665c6c619673f2bb3328cda2632b35e5a30cd728d7b2115361916658b5c4ccb2f290c6c4727a55a88a5474adc4af612e99b0d1b44ca32cc52b2e8610a4bab43d1744292e1ecf44baf44291c5e9566a2f4855b896a3a21d5ac344c8b186cb2cd530f) (k 7 15 0x1ae50c634dc6c98c4c35e22b332c45a1e9f8d722c4cd4332d0a7f5bd0f0ac2a29ea6cab4f9ae8797a738d88b13e7322256cfc236aabfa8e4fd5b1b2370f548db2cc45a1e8d91e56aa5220a19271b55966658a1c6d134d952afad52f0908da35228e85b92e914a8cb568d7196ad0b74c6269fa2283a3665c3d6aa3)))))
(br 158
(br 132
(br 137 (k 6 11 0xbd262a694338a6e599d42e51b204aba1a8e98ab446cd3a39be9f2be5793e46d5797b5c37d4a50985598a937eb62b2afad33560a630f) (br 140 (k 7 15 0x8eab4b737d4d23a6bc9446a762f7674fd5b32d5a2fe9fdecbf56e8e34d3e17246d35796bc6ca393e8e91b26d536b9566196665cdcaaa862b2a9a76bcd55378dccd2f0819a75760996514ab54e8697c5c32cb36f952ff) (br 152 (k 6 14 0xdf5442b65343594a1d1d555353b4b4276a6c0cd332d5a6b93f1728e6bcbc65aab330a6a8f43819869d99697a66ff1356154345d96ad935699179da670f) (br 146 (k 7 15 0x60d4cc352cad9a6cb1825a9a6a9869d9cbf28f4328e8f388a19a71d27e57b5cc1a8747a691d51d0f6fc6c8ea8f3b4dc2cea1aa29fab71b23753878d38eccc6999699cbc46cdb32d6a6fbfc47b824b5b7b394d5468650f361feb0d34b3129b6a86a8cfca1aa269d6ca195a69b063a4fd6917b50d6a61d345f2cc972bcc134daf03) (k 4 9 0xa695e60af6a8c0cab2ccc3)))))
(br 111
(k 6 11 0x43452d1cad4749d95e16a60a5f515163b1b0a526e6292c3c4651d43d3b4cccb46e8a2a294ad3254dd0d5abfc2d4c115c98ad273878573fd5a5163b13)
(br 129
(br 96 (k 7 13 0xad2f47b20cab1294aed2a89c407f3f23c47c3dae35d2b4750f61887d65795a54a07b87a14a35cadc4c8ea30d51878da35d1d5a88f2052a5693105955a360c873595e569262b952b4c4a48b91e8dda5514284192e42ae48f56aa45c8c3294c690ab9568899b4a3a38429b44294a5696ca36ba3b19) (k 8 15 0xa512a2e55aa322c30cb987a8e2e4b36b8c32e55a119a2cfca52cc88a333157a9a8515e26c5c95aa396a5c6196626294a8b6957498931a2e6456d450a1312ce8a18a1e852a8c22ccf2d31194367e4b842ae4bf2f2b79888552ca5c4566226505498dcac44d195ba36752870f11b25d72a696ead256d21439f92a45adc2e686ad21b115371a4bc56c6c4fd5b11534a2a570211b1d43cada892b43c9517247ab52f46e5aa912b4450d9f92e529661794a686ad28d612dc2b552a39ae94c466216e92a26526372b28aa49432de62ad09b34cb75654594a9298b5ed2222d751c8dcac5927e98ab65a12992a22a1b5c94a9259a224ceb72b10e5baf259c3ebab5))
(br 105 (br 135 (k 6 10 0x2b4b4969ae931c0a1496d445c98479151516de4fd31c093f5e6bab52d29f8cb4bc9944487988b732d1159aa426489153c0a6288ae52942899cc49ac4ede2e552c1) (br 141 (br 166 (k 4 5 0xa0959c0b0489a3a54d44b5) (br 188 (k 4 7 0x5c99697169968c2c296aa518695a26c1) (br 34 (k 3 7 0x4ad0a3cd14a922497) (k 6 15 0x23294a8ac12d52d1131869da261ced226a3aa2889936ba5b6092b475135496f52d451ae4fd756a4ae5bbb1868987321581545454b5ae8e8c335d134745fa5)))) (k 6 12 0xcb15ea7c4c8327c50e277113e6bdfd472be579575ee2f2b0d755e26a3cbc9891d2ac9f89a5647ccd3f))) (k 7 14 0x852cd3526c33a38c6ccbad94344535598c0cb551988b328d1b9fad4569364fcb35aaa49da52a992f584a5aa3352a37b54e262d4c32ae5611ec365887b0d45474544b735a865352950c4ca890f52da5576532508f43d2f256b761916d70a332e8e44d355693e6bc663613722d296ba3a92c6cb31568dcae7e545114bd252ba95a4a28b5527d138cc6e660c7432dca92d31b4a65ac1)))))
(br 148
(br 141
(br 131 (k 7 13 0x1fe8e946488ad61972c10d65096aaf12d474ad61943515725794389b4c27cb547a865098b23a95d0ccfa868ed54b615a4496a5091a6115b990ba56932a91432849a47b3ec1bc94311a6981f2ad6f616c589332bf95ec113350d49aaada26a645ba1642cd15a2ac7b20c8b34cdb6693f50cdb22c9332dfe50ca18995edf) (br 140 (k 6 12 0xdf34cdd9be9111651aa26f9794b827eceada86df9fb34368a311ea1b4a6b96c4c9520cde44f922df6692a5e4488db691564f99640d15515687137d7ac1) (br 137 (k 7 12 0x6fd9d4335c43c5b40d6a40d09285522dc990b67b668d750da66fd6caf9fe6f95d4b4df2b6d25e471146568e2b537eb69726a5b9a66f92d4254526697a8a9daa6dfb386d0d6cd4b6f227c34d5adf694a2c748499b475e686132d322ca330dae37d42c1) (k 8 15 0xc15a46b8b397e65afec59aec108e2ca27765b27e5f8b52bcd38486bab4bd608bfa89c42a284cfd691a6c1b39965dc9b3feb6df09ab35725697abfa2234ca9c995f16e57da654b06ee3fcc321e60d14d7b486be943fd0fa29ae8e97eacde45498271ad9451c4b0c848e982a2b3a7f99a6b2b2d72867f2b19a6991d57cbf3fd4560b262be5fb04d3b482bf215d6b36d28b695867e4fcc15a45bcff57d829f8c12150908560b374a5b182304854274ae89c4b4ab61b67e155bdb1b0915f6960b7e4b431aeaea8a33543242d72867e5755192b0b49))))
(br 135
(br 149 (k 7 15 0x9ab3465ad4c11074c55b6653f6692e458cd2455e32d255a857c1e8a1a65ba6acd254b50cd9a96ebd1a6ad60d6415ad32bd3f6685be64659856a41e426094434cb322d7f5b95a608c16583326b9f2d60e3352157622a9) (br 131 (k 6 12 0x45aa62d4c137e76b356cab0c9abb352a4cd234b79d956c328a8ea264c4c31875356c59c4d5645b4c51d4f3052d25b3356c60ced9a30586cb) (br 146 (k 7 15 0x14b1034ccb7a5cc481d6c60a96adb2c2dc84a356618245c4d5356d464d8cd618c16593156d5369953526075916a4babaad8ded2d51576b2b48bd4758252d5984e142bd3f34ccb308d32bd3f668c334ccb848ad609444fd3369a966195b35e0634d963b) (k 7 14 0x61ae6cb56cd314bb3a765d545546b70318934d5f5b6233334e69aa25196e56d670cb4b54c98d84ac8bdcec9bbaa97930b728953896f94b4ec60aa284ab296d859634c61d455f19a6094422caf305fe3050932972a92fab3b1e5bcb65e304a109796952b39435b102a396e5c56754ab331abc4c2a7135554f608a896f1354d4b97a22d72629f8a3c4d5b52e5e22d2d34dbe34d970d))))
(br 131
(k 6 10 0x1132bd3f4cc66e862b6262aa56aacaad6ccb0afc7a8a89cae66d315e36e86ada76196cd2ccff2bd139991d2be5adf1b6658d330c9f32e6622c66cccaf13f4bd9a5796a4ab4e5721)
(br 127
(br 132 (k 5 12 0x15a2d299d0eaa9d852d6aad988ad9bc0c50c972be4ac3222db1becb0c162e06a59b6d7) (br 144 (k 4 6 0x40cb70b72a656c132cdf) (k 7 15 0x125475111194967e0ff3f0df495119fad57b1528cb06ea2bc8b3042872b35d4786ada92947494c18ccfed237c915ecaf46489a32c1ae88d2bc9fb34a91ae48b06a2465134bc6bc468b0322697a2244656206b59285e95a88c0d822b62a5829fc0d9b33)))
(br 149
(k 7 15 0x55ccb4942cab0c456d494b79f8999894667e4bab6611ae4b95e3125e88aa6ea19a579237f0cd2b6ae4896ab913f6695a5ac44bd96a48d2c15e9fb34b52b5722b622ccccd825fcbf50c97982304cd0b35988a4b3f50421b4330662aca274b27f33b48b727e4b9672f2449fa324bc8f69b06ba2dd134be8b032d22e5112a4d36096721)
(br 129
(br 107 (k 7 14 0x143495370b724e4aa4a2254c7f13e862d4c14466e868c18ccfca186d9b45a9ec88a24ff6f05aced8b52cdbb79bcadade3da8e6da3218fabb3f5b19a90a5adb9b91930543496768f09b25d5a3364a60a22af) (br 142 (br 152 (k 6 9 0x57d0d1934d992b22b6ea4caa4912c2928ad2d4bdbab045795260ab63052f43851b34bd6f83ba8e9791acdd296751) (br 140 (k 4 5 0x2a55d0df9fb34ada76a3a7ec1) (k 6 15 0x7b2bd82c2ab659d0c60ab659ceca89a609b2da8cd32bd75304b533549a1cfc5f966c2cbc50c6b2858259b0aadc4c2b4bda8aba2873f66a430d))) (br 86 (k 7 14 0xd3b2b34b5304579a7453169d8a9a96adaabbd2e88121d6b0905ac24af34cd3acb519885aa12931446695e5c922a8a13439f8b55452e15e9dd0cd360c949f8489825d596625968b1913f66943b485948598b34c3a8a5b0d026d6e5e96adf0ca5aa1a5cabd2f51e626092f13) (br 170 (k 6 13 0x55cdf444bd0a12629dab291668cd4692a5e909334bd2c86d234eb25276a19434468f1913b66ab30d) (br 65 (k 4 6 0x8d11a50d118c8af4c53b86a2747) (k 6 15 0x2fdbe54a35695157d18b92b3ab0a335d4352d2baa2a5ab5112cd304be9224697a444a1aa3315653b8695750d118c92f89d1c37d1a86a5a5a99a25e88b34ab2ccb5a397a59))))))
(k 7 12 0xad2b660c744bd224193e4c55a4c63a22255e5ed71831d2b65a304a1a5eb34c68ad3266ab8b74dcb31c4ea4b4b5235220a9b8ccc59b4d3e0ab3f9a65486ac128f3125d5a34ca32bcdb1465bd2daf09022d0d48acccb2fd1a9697a102c11b4574b4974355a16ab30eecab05315163adf)))))))
(br 168
(br 163
(br 137 (k 7 12 0x5141ad4383aee5c58559d35a697923a92d9d714d49ad4d8226b6f57caf4bda71b2f29895d584aba694d4c56f52e6e59c2460a36a096f9ba6646d65978c146dfea7c0c32cb798b0a839823048a2b4bd4750d3892523b6150d2f2a5670f) (br 129 (k 7 14 0x2ceb09ff1d4bc97d3d2d424a1ae6a7c3c48533a18ff4ed3fbfa9aabc644ed4190a5ad70abcee86bfa7eb3c6c6f8c1294b316660d363296a5e30460b5e37370bfad2cd28ca95b91b578df236cd28d7a37d670d) (br 135 (k 4 9 0x57c1c1ce86519a6a5a66a2cc50d) (br 127 (k 5 9 0x4ed434cd091254ee866b8a1aae331b2369b1bea19214750999acc9d9255251950e36cb) (k 7 15 0x4b5a665d2c69d0d3b19a96a43332bcb385656990a93439da8250ccb4ee66979210cd34d816bc64892ce5fafea19af59167acc754927f0992909276529bf1914ad728a57a766bb066e25a92a8acd041cdd9aa1d6466a866fcec69a871d12645abe0e232bc95383883d0eee9fb361b1b)))))
(br 142 (k 6 11 0x6d4652b4ad99a60a648d9ff6d2a45169ad18ffbbde437c81a1f59265097f8ac932ffcc899424ababf4d16743d5facb7e372522e485ff310669a74337cc144e8b19) (br 135 (k 5 8 0x15313563582ff2b65a55b8d8c134d5616b5b305697fc4ca2aa68dc1ca29ff31) (br 170 (k 4 6 0x13153e43071097fa6e8dc94a293b4263719) (k 7 15 0x59e6a96909566db130ab899fe84a2f7917589b134910346cdf34d35ac94d37ccd4b6d2a4a1223683b346695713424d34f92d12222b348d2f5065348d574eb2511b669be698b3b3523190b8d0d378ba5a97a0e2a703928b8c65491bf4320f37212aca8661c963659c6fa04a7aad3715731898a2aa69bae3174b52f4951b44f36ad)))))
(br 173
(br 153 (br 132 (k 6 10 0x2b55527cff1a665c3c6999630d8b5de3636cb37f87fd0e07250cb5693e7faaa40e4b3720697971556371923659c4fa5f434c55a46e1f13) (k 8 15 0x44d0f0b969d1b899ff430c2a25b55e56589dc4a2a371d55422e87de47fd54a18d917a68d383cad3722e11da6aa4b71832513f56a2e23cff8ed0e0616655b662ae267fd0ccb879136f93f4ad5369cc48d9a60c4cc5524fe862d5135bc0cd346d5a25a5496b1b2be9fa62d314fb696ac4c0e56334ff14a34d0e7fcc54f10ed99ff431727fc94a2c1e1f11256334df2a48b61d2d34e964b52bbb8df5566b4914589a560755ed4f66ae495ae2aecdd53516064fc69a7f2b5c461d5636236cd44dbf19)) (br 132 (k 6 11 0x43d0314631b4392a7e97c6c5e54d2ce629da329aa5e14dafcd4bf43d2f8dc4c28d0335e36979667fa7737) (br 135 (k 5 9 0xa1cb51d494a1a5a9d9a69f95737e073124a83a6254a5ad1ac34923711) (k 7 15 0x9faae4bad225d37488fe2f244b354624d594dca3a28cd54851b35495a89f23d5f4953f4bda625eff515bf1b060bfd4f95a866f83fe1b199f94337e764445368a60a871946e6f032228ea924351d35d434dd2552636979115260f2d))))
(br 178
(br 153 (br 140 (k 5 13 0x5697a8ea3ca9abcbf60a424468b0315ad314557a3a89b7d09) (br 132 (k 5 8 0x10f14f4fd56a98db7f9551471d81c942ae8e4fa1f13) (br 144 (k 5 8 0x20eb72a4d357c2ad82334af83a0669cac699fe81d1d1d) (br 164 (k 4 5 0x43cb4b355d155839674b22e929bf77) (k 7 15 0xb49125c9a7255b443d07a792b89cb54519a4b575516f219a6fd0da519a8d1564ad1ea2b4ca99febbd7ed2514c134aafda4a2e25321694ad4788a2e8ec0cdf34c7fc3d521474ae8628cc15b91db6c0cbab4d73312da20f6d96a8a2066fa4a8ea1ecd16e3f952475a6b6b04879a77512a5ad3754d25b6cb663591472ae267fa2e44e1e1ff1345e86aa887e2c87bfd4595a6e172d337e0f41))))) (k 7 14 0x4850925aa4a8a50d2b88a120c1446566bb4d7b90a6e2873128697ab32d474a1c44bdc861a534df4454150c88a87378cc0c37e5a8c8a2972a795ed354d1990c1c2c27fcc68692a1aa9a96149486d69dcc6070f2865b92b978bc967314753b4961e1b7314ed194be1313))
(br 183
(br 163
(br 68 (k 6 15 0x21251c6d3b23683a5ed332cdb15f99aa6a1a769790f659fe6dcc4d70d741e37371b659c349093b36c305566dd0cd39889dd0d7b86c0c87a0640e6240e220afa6ad242a4b1b17ac14461313) (br 188 (br 48 (k 6 11 0x2b29da9b195250d2370723665bfc86c3c30636a5a8a18331878c14452f84c4c98a1a53d9143632436f703) (br 58 (k 5 8 0x21287c4cb322683b6ca196e53e3286859c650dbdc0c44e36a2a1ecb14b5150989a0687a0ed3) (br 18 (k 6 10 0x87a3b0735c8da07372430d10398a93132068d8f260a4319182988b39b8c189c24259314352f44cff6b86d2a48d419194c50d19a5bc1d5a44d314361e39) (k 7 15 0x1115363286c0c50535615692134d8cac2a4a1b1b182a2a1281a3b1315e7fa2656a3b0708d989131ce0e86c3c4853181a6e868a519aaea1290c650d8d886a22ad4760e3354b5150342626197310e7074361e39084909a6c6d2f8c8b5989038688d435fe40c88c251d898b72b51d838ff42460ab284c4d0d8791b41c426322de0e86ab513090c660669a6286a5e7fa26d714a46a0c32e621ce0e86c3c7211)))) (br 58 (k 8 13 0xa6a3ac12d499a1e8db34dca82a4dd48cd148da1e16b4d4dcb389c246d96687a0721066a7e6bc6d5641d1944d6646d13425b64c48d2a4b74344869f1921b7b8183892e59c4c97a3b0711b4bd1384c95a62930f19b1b65e845a93766b4a33732526ea43e8a4c6124351d908d721f1321289acc89a12db26289a1a8caf7031038cb4c87a36cbd0f24989132f70343cd35c92154913b4889cccbdc0caaa9aaead31b237218c9034751149492a6f1b43c38a9a9ba6259c4e138d) (k 8 13 0x86d0571585134c4a0a62236439921a89da4afaf7592366f8ff9f9595a5315355d81a8a3fd0332e431920644d31699666dc245352d46d21b4972ac9331830315566ad2ae9231b19681c863226303322a7c4cdb849071bf1928c5363253e0e4ee1ed31194de3683b6c60a9687a8a84c4c868c18c9525b9a6bdc0c27d9a7f94acbd0854c8454c44aaaba90a8b192ee98a7f09107436366d8ff65a0640d0989a6fa1e4846556a99471b43c839314ee1ed32367fb2c4de1287c4c30632bdc0f6a61))))
(br 68
(k 6 11 0x11746d4142454e12424ff5669253d0359d1798931838a5a13494c6270f111898cd34e4a19b134966e9f0cfc1d4390a6e34e12a090f45cd357e6355046953033fd1798a271d)
(br 188
(k 6 12 0x69c4d1746d191fe262a1a9ed337e0e8d88da138d8cab4a796745e624253189c3c4b5815d52198a3284c744850f83a6f55)
(br 58
(br 198 (br 142 (k 2 3 0x14148509) (k 6 15 0x4641fe81c264a9ba0ea28a9234b737e6257e32a0ab434e267f9418da7d2120e8ba8aa090953e3298d5484a0e98a830f)) (k 6 11 0x212a0a634d3355d14f8ca129ba624264b550156268cb355db891a9f1498994992a828ca6249531aa913cdab49aa8aa4a2283a823050998c3c98a828c919516131d))
(br 48 (br 218 (k 5 10 0x1191316691a9f13e832f44decead14f8cd548ca1290c7484a9257e624c60f0f) (br 135 (k 4 6 0x34e4b0952469a86afcc498aa707) (br 142 (k 4 6 0x34c819a68bc6492a8aaac2521) (br 170 (k 4 6 0xa11868d2f48ba32ad232911fe9f) (k 7 15 0x46489a0e53e628c94353d3741c8bcc55926319c688bcc55929e57c67a64255941d494c78a2ce7f23cdf3ff6ead11e62d495cd4f989439b12e2128ca93432e36723c472d6a7a77312639b56a0c39a76305312a4b537cd3899fe34d1b8bb369f))))) (k 6 11 0x4642dd19989074c519506865655346d17b3ab453c4729f3156a0c37e268b9fe9f2428497246c7498a830f))))))
(br 188
(br 153 (br 140 (br 142 (k 0 0 0x0) (k 6 15 0x2d246aaf8d5cceacd2943a97aaf2870920e8ba06ad060c6d07a3a7c4ec6fc6d45839538ba075520ea0a6284952ccabb71088b055f5a63690937516072b)) (k 8 14 0x11d45c669868496b5ca8b0f22254a42ff09f54cab6997714dacd7d4547636a7850eeeaf9831b2cdfe16ec130c8b262d32cc66b2cb4a931b8794929e7fc851d5347f96f1181cac40e5737282aca8aa48ab262a2a9275848af698b78190919b1b2a4b534cdf4f8a0a931b2be57a9ed316f03958b3d1459f0b4128369524659bf31878cd5145f59b318ec4c54c9aa97494c61e6f93716a57aa70f21e97b4cdf888d38b8b55352d0cd34d4745e6b498d9554c4619a68327cc79fe69cae4307)) (br 135 (k 6 13 0x2bd4b2cccb4ec7fa8aa58b09ff4352d7353e073114b2a662acabaa28cd2f6829d94b5766a8da3b130cd2be2683a370d) (br 137 (k 6 10 0x107232a4d743063666da466a82a1a7681d5c46561566374526ea0a074b0af29ac29532f8db4c2fc9f98a6a26b5f2fcafaef378d91b62e5f09) (br 131 (k 5 9 0x12babaf6a9897a9e57c868a2ee57c8696d32869db7c2d4cd5599615ecd518df2bda71b) (k 7 15 0xa1c85194450d1438ca233709ad9cd732cababb4319aaec85410cd254ad17caf35d8252cde32126a9a95695361b1b21a9ba86435198dcbc1cd566591146545a6857b4d5350eeeb4867ce69d91146cff7f23688982a1b1eaf2234f1362e5525ba872f81cac4654381a9636d3b52e12182466072b35c95a774352636ff)))))
(br 198
(br 193
(br 153
(br 68 (k 5 9 0x4ad374ed1d26e5cc4c9ba3a40e57211073fe4287a0669cc440e4a89c244c4ea2ca564261f11) (br 48 (br 140 (br 174 (k 0 0 0x0) (br 142 (k 0 0 0x0) (k 6 15 0x2fabab35095a5214946092e98d15551452459a7524292aaa3a9745551b5159a6d242a28da852546692e549be8d))) (k 5 13 0x4954525692c842a6b3aeab8ad31b44d0f4b50392c248790f42521a19a731)) (br 28 (k 6 8 0x44490a63590cda0a6290ae44ba0666c241688d2ca1250a0e98c6483a4a909435b6624c6122e48d4463275) (k 7 15 0x2e6274141d6949453e568ec8487a07310cd244ee46a2234d731910392a628cc240cd5cd0e825066e5054d8392b4c85b68741536d292859b4a46c3d0329aa5b4e621bf43234d390889a5ccd40e1256446a2345212699bf43256399be65a9e975a50711aa14c6324d29a50ca1a08a1d06d292903334d398a42848c15a49741ca14c6325a5254853142456ad2888df46c64ea25))))
(br 68 (k 5 10 0x4fd3b25b3714390a5a81cad131415cac2b8c946ba2711137b6957a1cc48da069ba2709) (k 8 15 0xa2d7d7b113afaf646d5743e8759282988d390ae495a7698a436924a98a27090a2abacd8d946aba125ed4f819036f93b50d3144d0769c6443ca1c85725493bb4a6212e81c6cd337e3223687c9513227374c6125f9d457d7b24343ac9215c921b49318491b4fd03424a337cd38c93110fa0a4298ae4a9263691378d982699be90c6492a7e98c24ea2522298a1abd95f5ec87d0eb2122cd2d57244d3184866c6d574250328c88b7cd38c86092223642b94c4691e4a911b43e4a89a63090912e59a4aa226f91b193a8e44c52d4268621e96d64b95a489c26be564b9426f629aa2c6caec9531103244978dcac40d31a2cdc5cc863261)))
(br 153
(br 68
(k 7 13 0x8da9b2b61446cab89ada7fd0c8199a95cdc6fa1f075542a606579822a5be54d9a21eb954da731262a1a6e9292524b554893e334af19a57c6caca62a7b4d03959318ec847f89f89a4a988df4694a5ac4487897334ff40e4a9b898d1c9f43e2709)
(br 48
(br 140 (br 70 (k 2 2 0x19b1b) (k 6 15 0x15248a12ad12149545668a240994508e2549541bf452a50925d5a1e9d48398298aaa2b4ea5d122334912bd5a6d1555a6369b903a2a428525466a8a4ad751d)) (k 6 13 0x1552072b49433521aca9aa28ffb48df4850f5491a2a4b95b8691e4a6a42b954da7311fe989432268db4d5facb122b59d615531126aa6a8a2aab492f1b29a55c4cff23b0392887add4334e6309))
(br 28
(br 58 (k 6 15 0x4ad3741d73411434dd55a0e65891415cb33711e4994945565692c841ccff548a92bd733107353ccb988d392c241dc994444cae59a4a91b19) (k 6 9 0x4ad11485310cda0a6290ae4989e453ccb98a4a88a645352d92a6e98c241e59a0b45960a424c61319))
(br 18 (k 7 13 0x1215053125ab69434de8290a63591be92a62909a6792563fd45a1a9e9bb0a928ff98a649a866d0e82908d398ae420e98a45696696d5d569495414c4a160a431919b09312cc889d054d556d2928aacad259085bc0ca2972cd28b0f37e6219731496122134520690a133719a555694255a46c6e3275) (br 38 (br 140 (br 152 (k 2 3 0x12142545) (br 80 (k 3 4 0xa341c61c448d) (br 131 (k 0 0 0x0) (k 6 15 0x6fa4284c6d2b45c46d174259a429be81a4292abaa0b0442636a2e748dda4a3a26958e665a9e46cb297)))) (k 7 15 0x1212db414c496ada44ca1cac8199b37a0a424dccd3fcb723663591211fe5b91b31aca4b892824ad11aca4a234d398a427908d44656a7a6e34c8d989214464a9930ab8ad2ac91159ace505895c569564b359e56a7a6e83869cae423350f2dc8d34e62b928aa68cd40d2d92a6e34e6309)) (br 132 (k 5 8 0x1475154f55d4d287312371912e2b55547606579a725) (k 7 15 0x575451552b53721f075cd057128399227892228ea6415ab9c4d2b33682a6aab6949492a869b94f95a3b2117237d0f4855232ca6d0c853f8a91e5690796695ab95b8cd4851b310b94dd458186692aab2048f2e5a6908516cea1aaacd4863719)))))))
(br 48 (k 7 15 0x34c96d0d351be5195e878b7819a61c85b97f592c8f233503294d35c95321226226d350eb250f7250cd328b5fcc88d2d47234d133c91244d53110a2cad314de06286b8a4a9ba6aaab355d5a48194689d16361471b2bd0334e431911147606093c9b4681aa76724b4335d378da1e495314de2709) (br 68 (br 132 (k 3 5 0x11b40cd74dd13) (k 7 15 0x3355d66636878916665b411829921e96aa44b5315cdc47fa268dda45ca62b4d8440e569b94334d1398d645f8d21c95d5d68240d5f28761505554c887a0e95d0d7b2575f23687a0ed3ac90d5492b1ff07436d321087cc5724c55e7f9ae8994b11)) (br 28 (k 7 12 0x11132d0d5ec336826fa1e96a625ee43590992459a2b5825aae426e6fb36362bac1818cd2548d90c6446d0f929373fe324de2698c2440e5686a4a9892143d5243d611076694b214c57214d41d3f668cd254cb60c6d030c112cb96691b218c88da1f254dd134c61275) (k 8 15 0x29b212c2aed0481cc44ae826fa1e4465a988bad0d7b90d6481a1ea6a6a4365a8d88dd0cd34d6436911b4de82a6a6a8ea5a8790343e6240cc134e42b915d0c1aecdcdf5348994669d15698d9315a54d575458191b32d2b182a6c0cd390c64818b0c95378da1e46d254c53789c246988b34cb5121a7a265ab04ad16b1181886a228ec0dbe444258d33b8cd8891b19081cfd076690360851295a6b9243692d6362a48dda61e40ca19ae9bc6d0f2629b92654c4e127524219b3150466c8479cc896cc486c86d23351d37d0f4b5310dfa1abe46c86b219a69a9a32d82b4c6cb49830319a86a9a5e91b218c89f94b1b43caec4e1240c4de8298a42b9332a923643643690c181825d22cd306364348d90c644c4b54451d8193f296368793189c24ea25))))))
(br 68
(br 193
(br 163 (k 7 15 0x222a4ad4cd304a08a5d7d7b236d3ac8531fe6d5f58bd4895a0f1b4dcff40e9321262a0a22a4cb486a276905fa6f1b3fe4a9894d2ccc14de27092b254b529687fa1e81d64d32c2aeae4a990ad24fd334b4df34d0344e922430f34c609a703989134352d8893144e13c912f81a1e6f9313354925a98da509b68acad254c8509bd91b43d13af91b35c57c1c66c4da7b5) (k 7 14 0x5053142484a5a41eaa91116549be69a7c3fe423363681caca08b3a96a9a7f255a555848ab5f4ff98c3c98a4284c74848931267fa22751267b36c8d27d7b54883d5466cac96c3d6e46cdf43c42d56be2630f555a7b5))
(br 203 (br 163 (br 218 (k 6 10 0x11d4460687ad4c120687a36cd13646d6e2dc9f54a6a69c842cd3b83a1a445698daa64ad3781cb49b9ae534b34de2709) (k 7 15 0x1495857156460c44c8a9abe89be8c9b5de92cc8ff43537acc8429ab96653590ae2b091d4c68288961acdd4436828890d90da440e1a8dcb48da6e819ae535372cca389c245499a43d0346e925665a505554d52d566d221eb5304cd4b66221e8dcb6222569bc0ccb43c83c6c9abfe424947fcc613c9)) (k 6 11 0x15d4b4aca828490945e63551be69a7c9090744cab53da63fe36506072b2124b50966572425fe8dc3c4dd2dd08cd98a4284c7448907aa855a9ed346d039585e99a84ae4ff46e1e335214263bb5)) (br 208 (br 163 (br 132 (k 4 7 0x1378da5e87c95312fa584a3c796652e6f13) (k 6 15 0x10f98a2244692b5071a0a62cd06fd7682c12b25491b41d314dcbac357d29aaae648dd26863328526d4baf90740c83c6da69ac848690d90a236911d4ecd78da6e4ae1b2d)) (k 6 11 0x4248bcc5110ba9697a4a9a62e53166925446072b256b3a0ea4a225654f445494b61298c3c3354f3fd3590a8298d54b3ada95a5a9ba6290a131d)) (br 213 (k 7 13 0x2372b50d074dd551529b8bdb499a21f6d57d4396cc440e5687c440b966c6cd340e564c63b210cb53e1e4faaa8e9554c6869ba27091be81a3646ed25c5695651b969134beba333c9504daa64434d24ed314ca83692a457d0d50d254de368795f7fd6642435214b496f262246d0350cd74dc7266aa1c4e1347) (k 8 15 0xdf34c4d54ba493f84a822864cd2541286263fe630f19a9114f4de4284a824252198d54a98aada469d4c7fdad5f90913a098b54cff98a232b1373fe6292a131d19a5a95240c83c6d3f2a69221b41b491d23a92d265a21eb5304cd2072d9895d4b6221965de374313e46a22a926665adc8da1f5f20e98b4cb4cd64244c66a4296cc53f84d1c9da1a9b9fe6d865d0ca334e3634d1b959112230d46d378191b42627bf0bdc0d0f5a88ec0d1b6099a564a92375f107668da41efad34d6421a71b54ca9c3cb6a6ebdc0e5a4dcb6a6b138482c92287a3ab516a5ea3a88b04699b681aa69b9fe8db3446d03959114c61e8ecb440cd395a6a2a492a6f5f34d35aaa3b2126a6991b89a6e98c2667b5)))))
(br 193
(br 58 (k 8 15 0x1034250f34c8d91384a1e9094486a42a09079ba5632e62a908cc0e56659a6465254de3683a2693262609beb4a1e5a5732d33b52e43850246569d8d741d4390b36364650744da6262a4db57b1831934e06465256f854a866ba6f1b4c498c0c989669bc4e12262b92a5694261fa109b89e57b34df8dafca4909304af37cd34997d5a7364ac90cc5524870a1218db348db4cb6af669a330324adf43c9fa6309d0860c6d7fc914516b414c51928298ee4b24953114566c650a50531524d3a584c69b4727c8d334a1a62b3ab50f4761219a47642a296466a8a2d28243e62534cd90a1443d6e92abe69d2c87a4a8c96d4666309da866ad2aeaeea29a198a82590b4a2a8288a4a98a42aea14879be69d2caac279333) (br 163 (br 140 (k 5 10 0x236cd17d2a48d4363699da42de065192e609bf45169a6b1e9bc245492a8697321) (k 6 15 0x26ea2adcb514ab990d6571262791a690aa5615a4549af1125a90937549035a5734909fc6d2f43e4a81a624de2709)) (k 5 9 0xd340c54a3a95c8569153112574915a95ae28ec64b3a628ca3a4c61f09)))
(br 208
(br 38 (k 7 13 0x1ff092e5595253741c669a731212a0a22929454252d98c3d191495a4b966a065054549521185196091353d452cd3169cac30a128cc740b25cc86b2b0ad2889214b6923fd134dd318486f9834529ac7a6f0911b218c8cd113849095c5218c921a4972512d25a6ea53d1d4c6423fd614de13430c15cb52a4a338513f819a64fc3b496366f89bc6d13848ff41d730ed2599a4c6fafceb47) (br 28 (br 163 (br 48 (k 6 14 0x294bd90ae5711e42fcb5674b9254a91e643595848da42aea5b4944434e4a81a2698c244cd1340e8a53545848a51e4952e64319) (k 6 15 0x484c110d57599a0ae290a62a90cd2948d05642cc921c0ae2b08c188a62b915d66a434918f668c11e68a0cacd434b91e495236431906fc6d2f43e4a2ce2644cd72cd438ca6309)) (k 6 10 0x4457123b214c434d21a5d2519152335315c8cd486325a96490a32a4cd432cb556a1e8ec2414b4b5dd35a4866a072b47642526221728eb354548632196ad28aa4a7e98c3c92c761261)) (br 163 (br 18 (k 7 15 0x484c124260d6561242609e569445490da108c12e96a6d96e46aa46698240cc137e8a23643191319f8bd6094b092424d54550571585114c57215ab93c8c1263995492b5050d486d22369aa67691a5535378d9be53d7b606074519a46a1b218c96957521a4856c6487c9481a1f3126e59c4e1275) (br 48 (k 7 12 0x1a73110d9699d214452a47990d65692d296a4244d314dd534919ab4a1e8190351662174651e475214bd2964260ae499a06237696091316f03a28296367fb350334e431916724b4335d378d9194c6068784fa9f4d4de2709) (k 7 15 0x28a4cb32b4c856112b486d3411be90cc4b4a4349236436431926289c244697143d214c552226d340d0f4c5724fd3b4ad21b493126e59c4e125a55720684d143691a37e1b218ceac13c8b8da7e6fafc34d1384a925c88ea63212c29ba6309a1919c28436066db34972d4cb20ed31d8cb5497e7f3522e682b8907496429893148732b4969335218ca925348eacd2129eafcde1333))) (k 8 15 0x4c45c91a9ac648185c91ed346d036690346cac1e4a969a066f8aac65116096aad352ccad29293552e9298a337128289a4a2a662a4c3c465315692224aad235453353187c24a0a6e92ae298a3284c7466a5aa289ba36a91316697aaea8ab9a48b90b966a072b47642262a926b49888df11baaa42b4a8acd23466dc4a2c763253d7b32c69a7c911252d90e98c3d1d8498498972929358c85ca32516d2cd236564f9494c519cd8cd10aa5d555a52519b8913495494c61e2354d33612465098e85145954cc569444a5a6b4914566a3b192624f9224c61e8ec24c225))))
(br 203 (k 6 11 0xd3378d3305ae92c6cdf2267fc242ce270f0766bae7032fc9091669a1253555226ad1ff2b20f0f23284c774e41caacac4691684cc4764449ad2509292b3c4c59c6537b98b54864b33) (k 7 15 0x26e26f458cac22a46d4dcdf4750da0a931b26288a92699453054f8caf70310398a4b0f11b40e9ace9692a493be8289532b4dd318e95f86c848da4a9ba6224ca989c2454d138d9bebf08ed05194847fc46569b9495045559b194860e2db4142519257492ae439be4254250549b3dce261091da7ea90429fadd5f21319989092125aab48d4764b33)))))))))))))))
  · exact (br 140
(br 86
(br 84 (k 5 8 0x8332c4d90a504bac327c87106579365189b244836190e6918657a0699) (br 62 (k 6 13 0x1165589b2aeae97a949906125d56226ab2e845aacd72bc973a8de5ed3234d3ecd06f69cbab293eb70790e2851b5a657af47da62529ae334af2f906c3) (br 183 (k 5 8 0x839befb28c609bf1b15e15f67899aed329a8dc0c4f93227c852649728cd244d0ecb) (k 8 15 0x1a66b93663dec2adf66be44b71f65593669a7c3113e4397a4c96ecb18263833650a344e9a69a6683a5e226c728c479aed38d9be46cdf81863a94ff2dcb59029a9fe5b863a71a644cbd4d9ae519877b1f66be445193669a7ca6d94b887234cd25e946cbcd99c3a8ff3053e5b97a1a69f5289b4c8488751c46d0df2e8e2a2a47125eccb2f45dd08e46690e1894d37cba4f8a365b22690c3bd8ea5e93e658bda94bd12dc46fca4d3af64fa64cfb1))))
(br 102 (br 101 (k 5 10 0x7527c4f83e958ab2fcaa69a644cd527907b47d561d45d54946c12f43053e5e92b1b532a1) (br 151 (k 3 3 0x4ac95deda7) (k 6 15 0x244992ae735ac6be9c20cba3e9225ee44aba7c104510945d1854a388f23fd6d4c922508fb30cff4246f4d6aec104d66651afcd72bcb77d93f6d9a707081a44995592e4d9465093edf))) (br 94 (k 6 13 0x6d99661aaa4f9226ba5633b0451c65d549db5c89cae369788335e0ed32562bca56b942459224baae51c0c44d55418a1488cb34d3edf) (br 82 (k 7 15 0x28c2de7aa6986519bd69d6b6455f0307327d6ed312b8d9224fb1cde92bc8af72f41c1ce561cc512668e6b8084751d9244286467032515053e2555517f810512febadab4abab2a4d21446cab418e39d0ced09325f9537d12b4ed337d81269b1b3fdae98db4ba1d44dcba83236c4937bfaae9f0bad70d78d95663d567ac1) (k 7 15 0xc85184a845ba822085184a54910e4991a4479364f94627c915492b20c6193654a445ba7d2a5d1222450a244a915e4d9524fa54ba750ba46d575353e27cab284a93a84f91e4bb05af3d12a9796e6197e2fcea488f428c975b8d2439024c8b74a9b454932479be28c3991651c0c7da6e6d91651b7c45b1c27d2a6bb4d6e438b721d7e5584ab1ca334d867d)))))
(br 149
(br 136
(br 147 (k 5 10 0x8318d9a334fa334c15696aab13766b0c66a1e6396acb236db) (k 7 15 0xc134c3ea5aa4b22ceac225ab0da496de4639f6bcd24a3ca6da25a9aaa5695e431e92bcac296a6529d4894b4ca94d55f20e819497ddb73e4d4948af9b98e8fd25474ff2a5e5676749498e4a6ce69d2dbcdb4a147eee4d569c0b342d53557c8fa5a8bb4ea62d44caf2cdb0861ab57d1f452d3f87a06cd9485a97c8325456d24cb63cc481929699636d986d7))
(br 144 (k 7 13 0xcd2ad3330d0309955a8b4d1565aca512d4718e418de5fadc85266068fcbc2ae4e6d8cd535f636efe69b049d90e618cd2d4c793869982cd30d2787b2c36cb766a628eabe224b5254a56984cb4cfb579af07) (br 152 (k 7 13 0x16b612072931c28a9ad86f2d491dc49523ee52c1182ad21e43d4b31d2951ec2ba90fabb2c30e1e28ad331e3e30c83558c134cb531e2634c37a9663ade0630455a522890ed331d972f16aa997e23c97699167d9532a74933e9797ea9c4c83559631cc874759707) (br 176 (k 6 11 0x2aea9c4c6b9f76d2969a9a6c1d8ca59f6aaa8f1d226639f681a8e44cd723c99a6889ad4c728e8fb4e3644cab2bc57b4e0e31ca3a26d365d2527) (br 164 (k 6 12 0x9ad14bfca447efeb496e89a6ea9d345b85bc754544c8ed34ad5a8afc751369869c748eb0d1363c6c89a1ecb1134ecd79aabe1f6cd47450c4d5244d5e2d29fd146128b7f4a457d4da707) (br 125 (k 2 3 0x6b9871b) (br 170 (k 3 5 0x5146399a69da553) (k 7 15 0x5a57f54c6b096b4aa6334b52b7827d2d2a9a3ca9a84b4982d716341d1b56e8a5a6baaf95d5b5454bca2adb955a6ae99a6a2fecad5d359b8b4abf574be964d6a779066d15755b565ca98951d7b57d35bf95717a66d1ed391))))))))
(br 131
(br 105 (k 7 12 0xa321c518f244b343fc735ba6421d323a92a42b044a902334ff44c694c946ad07d5191e56ad446e3a9884591e4cab51d7f856a2ca343c8926626398cb2250eab041dec735b8475e8734c8bd8622eaf4c12d4d211b6ba1eb72f4ab44a9423cd689835a648912e968d8a52269922556af) (k 8 14 0x51e66a9ad452935578a56ba8cdf052a8d6a41856a3ab555899b357e4cd4b146b55b8b72665bad55e4b51d0b74c88354912cd2b5822d4bf305befb0b21cd1b504fa2dd4210f296b8b0aa74b9897143c2b59a0ef0f51d6a4a48960cd4608715aaa49aa96b755c4c132cd29546252cd44d6e0ea4a90a2eb055208344d9ac1558b72ac66a3aa35e97e0a55f9565b9cc474e22ac733e92aa317935e36b1a622ae1f135a81a4795aa7cab28dbedb0bf2d4ab5acdb669fe0a1558aecd1cc56a1c559825abfe6a26425ca166aac4a5372ad9a9f3fd52266419124f916cd3fd6ecb))
(br 125
(br 86
(br 148 (k 6 12 0x31c5ab82ab28c6f956c130cb713261b2ca8a8254d515070a54d51b6ae6bc94750535266c29f94754eab1b0a9cdd55579366b98711) (br 76 (k 6 12 0xdf40caf3349eb0a4f6a38919a24862a88af3cde48daa4ab9968dda44fd27669236122e9fcc40fd9b110912a5614c5116399a659be59) (br 84 (k 4 7 0x2bc5d2366099688b0c609465b996baa7c87) (k 7 15 0xdf28caf334c320ccb2a299e440fee237e820ea3f888c31c8d2222b5335022d4812c8ab54511609e437ca3bd9022e96a4f9962d42acb728ef62acb75a8b74fd349aa668fc44bd88e4fb7c6196ecb1f999124a11355593e619a4559865b922391be88a94b0977220e21da2665aac8127cc32c95f29aa38c3afdc55359d8309))))
(br 102 (k 7 13 0x1692d4a94243390648a8e6b8fc5a9ae48e44a2b6c2a68bde4dec6a964752d8484863aaaa8e992ab7925a4494309b0b0411e6ba24912d47e515b6c8909225834d083245565094607e6da649b9fe5192e892456e294a16091d5ab7c2dc25aa63a4d4a91bcb730d062a4c12d4eacb0a23393740d471966396e7f95f334193745daf11) (br 90 (k 7 14 0x1134cd031334f8715288b18cab157034cd6e4a50b1b0b729455a7c858da8c559125282ac7e6dc256e57c8d91e5598eb7a4a434d151b49129088edcc3b28c89a49890fa96d8652df04d2553d515314b51d8491247652c10b728c519a4792a53e0db39947352ddaf111565b90ecb) (br 82 (k 7 13 0xb728d1d4449f0d75b88dadd5eb6937032124ca44971418da22a904cc749151cbabdac24f9411472453242decaa9338ee9c9f8d9034cc9f30e22c7044e12310e2288925d14699a7c223091bd0642922891466da656e1124cc742ea44755fb7ca39792e8b097426c9d3124f3d15513561aeace09b37516e31d24e8ecb6121a54113e5d4c52144552c1) (br 62 (k 5 10 0x11eb72ac5b9565fc0c14655ade12af0715b932a699651d0ac704c9228322d6e4d99651956df) (br 58 (br 84 (k 3 5 0x429b48d932658db1d) (k 6 15 0x3c9b633a555e4c9224badc489364bb0ccb2fcdf2ac124591e469a6850c24691e67a285291e63ac1)) (k 7 12 0x51c4fa545095ed724484a8a488724c8d34d0954f8b24189f2aca94889112ac16b974488d215e51a54a92e8a39ae952a4919699428cba389321331b608c726484aa23c93290b069a659bf1d041abc9f25ccb28cdf4a89f37cab488f41966f8971d20d2a05d57a55ae6d)))))))
(br 137
(br 107 (k 7 13 0x51839a6f57579371b6733fd6a69adc6d8a3246064b82956e3db6c4a4764f8ba3490252a8d6a112b7214b52b45babcc328c97112a569c6c449714d66249d2d4d54d4dc28cba5e95b1b8491b25ca31474ee36db5d46dacf5730e52c1) (br 179 (k 7 14 0xd315e5a98e55cbc23eab34e5e2258da6adc6995656826cfa96952ad2158e1167d20ca11ad6e2d49729294b4d7b1b0d35b93e5089f568d321c975a98e18eb54db7c46d6e4b84723a489ad5e2d484a950f2b5a60952d2a556c11562a4ab3049526655af53e07d2a4d24c96e439bca3ae254dcc54a5b8d1a684982bd56855aa56d2dd518e8a915c651ccb5152b4aae1ecb) (br 152 (k 7 15 0xcb4bca599763060a646d65d1c10a896f4699569f60aca3056b569be1568966e5e2dc31e8f2734d97711829e9be658df32ea6db1535ad962a729425be224cb97cd42f97e26dbe698b29125adad3b97c0cb490f424b534d9655eea16e5a98f6b5d5bf49) (br 143 (k 7 13 0x15d4d47d5c5854f43e99a46f0a9e8ab306e2a923a87de4a985ee16baceb52476f2991966f8a55167abcb236923a43d63476f2684a0dd4db576d243c87abf5336d336121e9998e69aea31e9a54d1d4dd4531dbe31ca3244a92d4df58cad8dd242934d5c53e5255a5853d54c8dd268f09) (br 188 (k 7 15 0xc11526092a5eb2cdf26a65653612a69b8ee1ec6c6d936698bd65dfc9b9427fea44269a4dd5f46efeb4ac25151b94a939b142b8ac2b48a194e345e8da14657c6c6fa7cfa1f4ea2ae8da7cb36328a5c4abc0e82333035c55da891b14263cde931d0a9cbcc132cdf94866a7a8ed06c22f52d476a255e930f) (k 7 12 0x27abda075121f610fa66b821a6da9eaa49ab6ae095d4f6a2ccb5254722b0c24e08e0ab4995d6da426c32929a4c8cb17cbd28d5b49060b34bd21cdf94869206a9a642dd8e8795e16d9a6fca4fa1699e8b732d1b949f5525844f9225695d4d68e25347536e27d8485bc6cdf26c57ca18d91b4cdbea69dc2a97a5f23aa3afc43d963d9326f91c46d4daf91d4ceae0fb1b32c9ad368e879ae939d))))))
(br 143 (br 141 (k 7 13 0xa334c2fcc1aaac6750a35b956638ff4eda6658bd156b52a5631cd369f0b784a4e5049525cc7524a97f8c728d4a60ab45f96e559369118e699820b2c7304cb56922c314628db6294ad30c9da12bd69982d7) (k 8 15 0x16e9ab1c84a42c118f2f21e6f8652ac8f51859e77633989f16a5e95231d2ca31cea629660ab51d43d86cb2b6c8a6e90a924865e43e22063c9d5a8ea1f6b1372acc756a1f1119a39986b74d5973312f534df4d95635c5f18247545a6a544ae8d49a5866d8d4528ebda5eb1bfc4fc24a4c75964bd474454159d49514b3a93314fc4d53f56a8e4fa1f53ad8a4d6d4b21ec893f1123b2f37ccb999531365bdfca39495055145d5a8e9af4d11756a3b2f9db4c5591e1ff554f5915c5514845ce9634cc3adb23616088eb0d0f23aa2ccd962a4b732d7f24f0f554d78882dd4a439370f24ea2a7747244b7a8ab0c75bedb)) (k 7 13 0x2b6b55b94aa33042d4b72be2207641ab6b726cbd8dc0c60b0c31dbe34e5e223034ed47223332072f0dbadae7275f856e4e9da2e7fb6d0334d116b8bf9462976d29751296b7978b76f94b88c0d270df81cce6e19b4b16b668e7331573b14669a6cc32664cea690a6a1575b6dc9c699064bea693a6e61bfd9731)))))))
  · exact (br 53
(br 68
(br 105 (k 7 11 0x47d494f44263e9e86096a7589a622cd1c5995b46e0e9ea26832669ea3e1be60bfc9899b2989a06a9c3c23e0e979824bc8541cc18985192f132529fc1e3681b5c26d02305564b4ab47a3617a67146532b) (br 77 (k 5 9 0xb72ae2659ad50316aa316a4ab7c90a9a479138d9becd) (k 8 15 0xcd19ac110a2d4c12f52a2f4cdaab0a4267a2d4bd3366a25ca340cdf336f623a36ad4a5214cd16a66cd484cf52bb693d47d0716a5e99b35af9c41a4915a99a28c5ab366a63182ad9be8da5256ec20e223ad46d986cd37e3e252fba785abecd79e89490255b048546c9932cdf89840b34df19a5519a3919a6fa5e8891e6223cab4451b95c9c8d82f90c66a0c5318df61826fc6c651cc255b7293fc60aae263349720d9644c2548589ca4ab10747ef2afa231b5189513252b34a361966b7)))
(br 90
(k 7 14 0xd322d1b1cc2446919a8ed8471214c1b691d4c4cd164429a55a2470a24e56a3a7118c9b226b7136459a4fb290e28895a10e4591e7111e3196e88a0491249070c64d9a6ad32cd34913647865a3c8127d56489e42dd27998e681869dfd5b524cb8f860d1c5b8de9f2445bb5e2649c9b2de6309)
(br 102
(br 72 (k 4 6 0x63a266191360aac8c8e2a5) (br 82 (br 50 (k 3 7 0x2c856288ce23c64b7) (k 7 15 0x222a88aa699365569a38a429909b545214c8e234d24838bf27d968d8411442897e591c58216c60a1c71e6841d1b40eee4da3f450b24db0357207335a73a21c9a18224c6cab23d5b190b2388a233a2e21c9b09)) (br 96 (k 4 9 0x5590e9727c8f16e12b0a3397e4f95e9913e81) (br 64 (k 4 8 0x34d5e9921c5b8f29b1366395e5fa2c7316e9f) (k 7 15 0x1cc20f0a20ede33adc9f26c4db0cbf02e9c45f4784d45a26af11b12e37906ff2ac2f9068f4ca122489726cc321c9f12e8f109c2a2cb226d2927c492888b8a29734ab4579865b89f26c27c8fb793612437338a223e2f4d2664c4da87b7c459365b569e42dc0c51318c9f5586f2babc5b936734c8a215a57a5c9f349167d)))))
(br 82 (br 99 (k 5 10 0x23a4f933aab22b091b16efb9e836ab4918987d98c2489a62474aa3692349) (k 7 15 0x2048f1ccda1a47a41d1123c732a95e0d24cdbd1719d0ad315e2650b0f0b72b4af69a1e97244bf23248a364bc0c5fa821c8a0bfc488e299c6cab2e94735d335167a29a2be0e8dd144d4c31cd5d3356933244a6934aaa8f3d232508e269ab51d848d315a2ec64512fcb234895d342d85f3d47532c1)) (br 66 (k 5 9 0x5bab4cb2fc5b8da9726c0db6d148f284a84911666197e4d8c326c975b9a6135135789134cda99) (br 62 (k 2 3 0xad24455) (k 7 15 0xb7284c730c19c515b98eaf244144671e55e4f93247542c10da61a061364f90e61c24311a58e2655e12a4fb5c9b08f69a12c32cccb19659a2c6993e849969740c578d265b7cf21c46334c61924590514b8b61d9a4699e4cdade10e6bdbe625bc67206131960ab4bf)))))))
(br 48
(br 68
(br 82 (br 136 (k 5 12 0x34d351547126bb926389424a9174c49274d6ba2135d549f454a132d20e15327958b22fd3f4d) (br 64 (k 4 7 0x43d6e9a9a6334bf249495456b61) (br 52 (k 5 10 0x98a92527124b495a8a9ad308f69cd469a149b0ba55) (k 8 15 0x714d4d316e38a6a35da62113d6b8955560e2450f8fd441959d5559a6f9494ada65ad8569156328e617a9e99ab74d49eb3ac697a66b4c43310e6249562dd352a49b042d33e869884ca4ac8434cb5554a923a37cd3a6d24925bc8e9ae69c6d53ce82a49349ba889a4f2d47413692b4b3446d2f32d072692abd388cd2d4df1549b25a95b4ec25847113e48c4e124f4c4a6a21f89cc8aa2445584d84334d32a49375989314250b7114969869d25352a49213e49474a9a688f46cba27a8f3fd0a093895d54d174859089f4d455554a94761251)))) (br 94 (k 7 14 0x2d460a5e6f8b565c9c2ad222f8e60fa84975612155e1f665a07612156a2665aa1eaf35c73655096099ab71565796a46d3e1a52ad316a69839b351b58457a444925c81a26b55b90a2d5969b2aa40cdfe88df26d032d4c18eb2a26d9a71) (br 66 (k 4 8 0x4d1b42449594a226097421e7d5a94469) (br 90 (k 6 12 0x87a4aa294c7494a4488a7a1e89e90ed73e9615359a2a63a5124e69936378d33d9a41f5314b4cd47546889115782fadd2e4a98281) (k 7 15 0x47a8c9b292bcad24de4298aa4c11374ac87aa89a41d494af3b291525113e579a451894aa24d615555b8aa4d55e47a0444e52b88c335ca23052d408c14a460a525d204518e85d25a8ea0432135330c1408a31d6f4aa3042ecb43d0811156e54c76622525d41cdf488d29523a288c140824a9aa916e69a047166994668cd94a223488a409b4948c316d22508a2349027d)))))
(br 66
(k 6 10 0x2d43494a30c79988922c85354ad38c8af18669948c31ae61b04af06e6745e12ad0c184892948f25d)
(br 90
(k 7 14 0x11132c5d14abf1dc711034fd6e9a89f699f414a8a208ee388d344d0707643b2cfb9d11e40ab41ec874d9424b922690e21ee229799656839a06899f41d1b4ad4b87134d0743922a9242590b727d1e5090e409e446d1332c9244ccb2a4ba515355f55d8896544561524e225c2becadea6a7d23c815695d2470b29)
(br 102 (br 72 (k 5 9 0x5d12569136248bb1927ca51a417c775b91b534493d87d2eaa441d2f46d522ac872a4db2963271) (br 82 (k 6 13 0xcb1ccd32122c8add563234a3c9f0e65490e28a6c2a4522c8ca4da2c810b4a62a2b2c7144e32b08328e2492a69234a239d02d1943293633c2459458923483b37d3717d1747869c2502ad) (br 96 (k 5 12 0x11c5935c20d861c56eaba660e2a95793e3ca2c87232319a687a3c2de1281) (br 64 (k 4 7 0xda3c8be28a6c4d9a66da3c288929f) (k 7 15 0x13c6717e0fc5717e7f9563e9dc2babc6f2d81aadc5797e2eb0c511291190aa41645b31d5a5f8d236cd31525791c5935d063ca7c418e28888356863ab51632cad1ecdb196c32dc513e8f29b0471e4765bc251f5062f83cadd190f29b9b8ab6fa3c87))))) (br 86 (k 8 14 0x56d1f1f4d35b919529ae8b16e4cc6d4a4b769a069716ea92124cc6d8185b698a941e1eaf11641a1e0da2da528b20c3ca3c2f6988f44c8b20d5ec324e4765249e121338f9af09698e220c294c34a666ab99db114a6bdbc32cd3529463210650b0d52c12a228ed34ccc30c35b8e24dbec8face3e94313197318489b1c4d32c91d212b99431327e87c7d31136699a69226c4fabc3d9a66923ade9f4c394834a7ca126c950fb418fa3fd363db0d52c7) (br 62 (k 6 15 0x12152c650969adc2de121ca52348cb37cb752b1c8d96e252b72ad8ec32fc8c8862de1234abc0ee7d97e2fa549f25c835b8b734e2212a41b1d0f14a47e1288b4d9634e0ea9152a121224952839be91) (k 8 15 0x714c4a9465492420a4a92e892889b424a221824593f09125492a4bb3d2925484d94238c2438aa4bb1d0c125c91248df2bd1717c812449b2fc521a4823d08caa34d444dbcd2320e2a92e82ed263b9d1941be4944471222c1848c11c6323c81258d5f552a50c152902c6c65314a42a6ae24ad25554763a6635f7a2a4cb11760c6cdf1c561c6c2483a44ba15e8b953091551a6510c72499d1784a3254a9454a45451a69a0a52eadc69b2d0737c2a44927e5247cfb848f2c10721be60c7cfb848afa48f23d8e8698af2a4bf152a29469ab70a91256f1b21f0709712612458b769b2c2be1234b7c5b9966fc44da95)))))))
(br 43
(br 58
(br 86
(br 84 (k 6 11 0x9b22c4d8beb32bc12cee3385d1bcff4d9065995ec30c743cd36188b284fa0fa8b10645a5d9a57adc459664190a4a936db08b5987b6395e1758687) (br 105 (k 6 8 0x52a2caf20c4595e4296a9b07d5596e1f54a971652d6922f9068f0b69992e2949b30c693695e2bcf299) (br 77 (k 5 9 0x17cdac743c5a59a848928b25c8521242abca9966b5) (k 7 15 0x6baacaf15e63b0c810f2306fb35d1f18e123ed13948c725caf4cc9c668288fa8b1b485239be5792f1904ca2c7923c51668794b90a142408a2a512c5f0674cb352942485638db5796ab7059094598c641924b54b90a4c92a71))))
(br 66
(k 7 15 0x2949931cbf26caf09234ad45a8994654a1689948a12222a8a6449164609be57c64791af099e9342649b2d4af2fc4799c2c942a913288d36da2dcbf23c912849b31cd30b250aa4afaa84c922b726cd3268bf23ca118e9b2bcb50b22a94284a62a99e9742944cadd1934c448b250aa6da1a91142488c3cd74ae7a196c725cdf14ad32beaa6d)
(br 102
(br 90 (k 5 9 0x44471136559224b859549f4348f254e7437ccb7da1e486562a497839892076198db4888e385) (br 82 (br 50 (k 3 5 0xe248a2459122a9) (br 38 (k 5 8 0x1229ac648923b09236a293288d2454549b386dd25f6989af6d29224802609239d) (k 8 15 0x899228791146657672328ba568f19639913311328c87336e92fb15e60b5c506f2c4952b490740ea25a45926c18aa6624dd31848ad997b91c5811a63221ecb55ca99b639c6c8fc1e9355020adc2b34c9b1c53222e1d97e99148498c871464bf2c881848af1c49b4481422662a2a22b0891444a9a48d7a88830b66fa64449c4658e6c125761aaf344bd338cac24ce921cccb2266213654cc437b464da3f19196aba3683d26ab9d))) (br 87 (k 5 9 0x8f2ac55986638de459a60fb1334cfb46d114da645f936a9) (br 85 (k 6 12 0x32c65a229b22c2a4795ba36839be910f241b041c6aa41a5687b1ee8a3a4ec1cd9627a381f0d441982fb1dd6e26d2734e2299) (k 7 15 0x2243888320611a3c711dede55c531b476106973e8ce9912e3da440fa8b40c832656e488b76d8b72652e22caa9dc41cee9126465a5c988fa45932836182eb0d2f4450e30c9121d8ea912247afc11e99c28fa1f52940a12448a2548a94fc7331d7e9b)))))
(br 90
(br 158 (k 5 9 0x46cdb4ed1d212a8a22fb1528ecc48fc3c39937475318196669b5c5b83c952b723ccba4a232b) (k 7 15 0x411be6592129284db4e20b284e24bae28594246909289b08d7889212627ddb73a1754929254924908d22495311ae9f432ed2e68f2849520d33b6054f1af09a49034aef2244a4924691e8ba2a57950446c8f6bd273a0b784ad290a92fb41d2bb6d344dcd741c95d36dac29b4c8a922673732c92624ba26cb734ec2152a49f4e26086585249292a8d34713079a0b23cb125d0b244952713043a5047dd273b1d))
(br 62
(k 6 12 0x31cb32245294d2256e254711a634a663623e89c250f212d36590f4c52b88a0ea9156448f48495e47a0e6fa4455)
(br 82
(br 142 (k 6 11 0x19d6a56d5852114f32d6f31352b699998a42a924e9092e579a64c50748553790d32bca99e8963b9f7490b749d224d952890c39da661c53d0ceb726df709) (br 54 (k 5 11 0x44465a228da4e24481144492a56ec740c54abc4453d2c8be47b4c5b9a6df) (br 158 (k 5 8 0x32cd331c971328c8d2af11934d3234b046596e60a2225532a918e849be579824d) (br 46 (br 182 (k 4 6 0x232a4a629962460a6311) (br 190 (k 4 8 0x15269c6569585214c509) (br 198 (k 4 8 0x99154c116441e82b4aa5114c509) (k 7 15 0x109305191c49b23ebca62a969484cd45055284b422a49155c532853257623551096095e4881462599445a55d55260874548b28490924b33bd1222655265134465074453154849244a92a8a92f299585114c5839d)))) (k 3 4 0xc135d2b1be91)))))
(k 6 15 0x2fc19c515b986af0cb37c7b21cc32fc51284b7368b737d2238b1c2255e5f93250b044be3e50a628393223f1d253092449ecc4ba15eb721224b2d1141c34a64daa9)))))))
(br 149
(k 7 11 0x11b2cd36af91d46d524451b938559968fb56734cd6eb516e88a36222b75792946d53030a52d4a94783488ab5242bd2655640a3694b4c4851e4ca5e5b92f408992a5499b8b732d07266521369aa3f492536149e36cd)
(br 107
(k 6 12 0x51a0f1b1078dcec9fa4efb236732cc2d5138d93d4c623030a340d138d9372ccfb88a5eaf206478e67f8a12bc5ba8d1347e3683a5ecd15e5988d8654088ab730c872d546c123e838a52ae26d3)
(br 135
(k 6 12 0x16e97a6c37e7699b2c2af312856e5e98621495608c1658b732cc16fc4c6f956999962ad8619b3344d5369c1c9d8e689ac2a99031f)
(br 142
(br 147 (k 5 12 0x1334ecdf545610cd30496c26e2244a3b08df12ac1ae96a25652a894f90a2efb) (br 84 (k 4 8 0x19a368fa4ac4c65cc45ac1cc1) (k 6 15 0x1614f5134251f206a7a6e65851cdd5b40d4f51cc68df3b253337d95b51d33898a32d60e226df4fc98cce3e2e294bee12b72268fa5e28cfb8d9969b)))
(br 65
(k 7 15 0x42af4528d2cd0916f9a65489926c98a9459284c32a4bf668df34cc3304a92fd0a16e50b34d31424c956c118269a0f9d0df4886e228b7854f57a4c451a6a4dbed2b63182698bf2cebe17e55a5b31284b3c9a2254d1c34c9b5eada668a52f451b349b7d854b355d214952f60f55)
(br 170 (k 5 12 0x236a7c7cfb41c6085bd34a52f47d3349b7d85bb7d2f3066283a4426d2259) (br 163 (br 44 (k 3 4 0xd326c52aa44d95291) (k 7 15 0x4bd031b634ca38dc7c9a96e4dbec7fc1c5798259c4c1748f5b8fa6696a378bf2bc8da6d7a1f55626cab1bcd211eb74d50915527528a554a44579a62a91f3ecb35b89b1f5223d0af528d34097a4a56e2bea0ad2558fb9491eb72272726c98aa5224b)) (br 191 (k 5 9 0x51c4d534ec5bbec83b0c5b953031471b057af45d5ba369b) (br 198 (k 5 10 0xc4a4284889af652b718c94a127119a6fc9c8da9a9b29aa9) (br 205 (k 5 9 0x8f9c46323f2708520f49b8949e887fd2531b48c9abebd17712b723e98a0ea916e9b) (br 212 (k 6 15 0x12d3348f8732cca3c994d41f5a618af47adc5b9545b98d6d12a8fa6289c9c6696b3525e9b22698a0ea9) (k 7 13 0x2143d1b47d0b35b8c64b4e24daf496936691be5a59a54a94255075e8bd5299c22f5bb09354cd418988dbeca337e925256107d4871294a92fb9b92930499a4edf4be62334b537cc4b063e334c137e0f630a9c4a5247d314a8fa42839a2681966b715e712369b5e8559c45526cd20855b8aa4d2a54bc516d21361898fb28cdfa48c14bcdf9b9632a5214246fd263e304df4be63b7)))))))))))))
(br 38
(br 68
(br 143
(k 7 15 0x23661956a52543caf48da6e7f956149528d284d3485445ae2ad1b958a6ac2b72152f41d2287ad47f85fa04ff83a5e1464cd244896b5142636cd11b1d491a38ab878b332c9bc4d338eb7c5a9560e640cdd1b3fcab5b8aa28cab698e2c1)
(br 153
(br 105 (k 4 7 0x5351b4c4cb2628dcf44468e54e1f072372b) (br 154 (k 4 5 0x25288ad5090e27da56cd) (br 56 (k 3 5 0xb341c4251d3356efb) (k 6 15 0x13129a65bec60a232b057ca51db3a9e10b4149e6e4a5f69ea56226a79f695d5ccb41e6237ccd2d54ba4a22103134c612b72aeb5a9a97a222567da23291cc815bcff46d6f5f))))
(br 163
(br 132 (k 5 8 0x1272225bbec53606979fe9d8d78dcdc1c4858da5e2de9a2fd8313) (br 164 (k 5 9 0x4a56f19a519615a9a71b11b28d6a699334d0af66966698669c56b070277db7d11) (br 180 (k 5 9 0x10752d3b1af0346c35c7166abaa6c4c699225a99b2b16a66bec40a373d) (br 148 (br 125 (k 1 1 0xb5) (k 6 15 0x2cccb0cb55e6250ace34c8a2d56638c4c98b5c899be9dd3d110b35b8e24c5a7072069d99689a0e9acdc608e269a6b2b)) (k 3 6 0x7da62a35ec83c3d21)))))
(br 173 (br 13 (k 6 15 0x142cd1f4952d47daf496a7e97a4e9a935a48b59ea0e9592b69c6c7da5e83a565451142637371075a98243dbe4c4b541da6ff1ae6694ab38cd30ca5989425999443d2b2456a6f982ab) (br 3 (k 6 12 0x5bb3487b7c42b04a49066ba0e95b4c69a56a48da83ad419d6e2a8e2698a32d63646e6e2dcbf294b33289b27c877f8c1558a3305022f) (br 23 (k 6 15 0x5bb1e6da6b135250717f2b3ec509465ac6c5196a37cb58dcdc599965e99a2147941da66090f5abfc668da4c8ea4a8a334d4a650a35a9be60aac2f59a1464fb345b2f58281) (k 6 11 0x146618fb4c56ecd17a52b4c5b9422dc5b34c715e8ca3a90ac12c64c5494f50787b7c5e8d72452b6d91ba4a0eb5)))) (br 183 (br 13 (k 6 15 0x35c5a90afb26e15f374f5314a54f2acff4edf683adc7daa6a7a6289c9c35c915a99b3510f89a9e65860c4d116b8d743e0ed3) (k 7 12 0x20ed719a8496a42bec658d79b832cdc9ba04ab3fc27e6e96a531b7d8af2d50f83adc6184ab04a326ecd2d5f69e8fb9893d4bd294c6272708396ed743d6a2dccb66cd40c1a8a930f8994da790f20d9644d116b8d743e0ed3)) (k 5 10 0x27afb146579be9b0bf4b5221fe671447dafdae28d3e41e1eb718246d2f669bf2721e6ba0ed3))))))
(br 90
(br 60 (k 5 10 0x558be5796e37ccb43a6c21d365ba144d876599568b2444d96ea1) (k 7 15 0x6332ca50e252a5c9b244389366989b34e2239a1c1363948865a6c7149c24adc55d1b389964da4e5bdb4fa3682d10e690494d96f31568491a49166ca44d98232d4226c99a26d32cd3e2dccb2ccaf26db62b49f34d0e111a390f3d1b45ba5e889967d3354a1834d48c24559b628622444e2a891121da634d5a27c972842485284a7e915b8ab4a4b734e0f49))
(br 102
(br 72 (k 5 10 0x7b21ce22f849264faab25c5ba366fa6c5ba0e609b69f0e2a5) (br 96 (k 4 5 0x2b4419029f23234a943b86f2fd0699) (br 82 (k 6 10 0xfb47e82a8a421ec8320662990e21065fadc9b34d3234d245146da8b3251473b4a431918d568cb09) (br 62 (k 3 4 0x30cbf0c7b4a42af) (k 6 15 0x4f96e43a5c830a29b031614b23388228a2c3ed2e6593e4d9064589f6398620d6e20d7e57a645789721c1ae7d99d1755a6d5a7906d25c762b62e136792897e81)))))
(br 86 (k 6 12 0x7921c26c6935cb730cf2d305a249028509b5b9969722e338338a29b18c28adc5263e95b4cda1b4871890ac7051639021673351cf242abc848c3248b2348f2156670ab5295f6f14632c1) (br 66 (k 6 11 0x124a50b4914242c8f22bd33485424893234c9263d345094a6597e1cd5e16e99639a66d088b1cff2053226cd3073285826fc64b217e99248a13c840b06133d) (br 62 (k 2 3 0x9524455) (br 82 (br 96 (k 6 10 0x8317ea7adc5ba6309164691545e63e95a0e419aed31c49082ca3e84d14a9d5cb6c844ca469a35e7b19) (k 5 15 0x4c8d2849a69520487368e6c70ce848a281a2c9708b25d3284b7caf13283899425be91)) (k 5 8 0x8ed31a6b70a136922c713269942c32fc1069f5b93250b0435e8e3049934e66af))))))))
(br 33
(br 58
(br 102
(br 62
(k 7 14 0x136972bc8f2d263a9284a2c26c8322d565685f924658dd2131d3e2b49b6190743aa4810a62a527639862a41c83e9756863aa57e15626d0f4798e409c45f44d5e9910732d52891494d869388ab2248727d5269ad44789f4c8bf30e0e91)
(br 86 (br 84 (k 5 11 0x12e439061dbfc4190e4910e61b1c0b68b34c7b5b95e6193e6390665) (br 183 (k 5 11 0x4c9568b19c791163ba04459a6831563196e699069710689a7c6fa6e41a3c87) (br 194 (k 5 15 0x478da32882189e4290e4c11c4591a4638da99a64a8898a239958532a489451) (k 5 10 0x10332cd330d1f12e4090e32d3741d1310232a673110e45b5cfb1de6c3284930652348f251)))) (br 50 (k 6 15 0x81a266d9966194a8b1866d97e5b9dc9f16e5593e8323c790af23c9f296662949f90a1e89112811564f8771c55291) (br 26 (k 6 15 0x1cd6e4d98e26d862ad824f95e2bd7e8b9515a429d870a991e44487122656484c70e571a38891b69baa8c751c9fc2aa46d9524b93626c715593e91) (br 170 (k 7 13 0x7da621c632348cba4a945f95e52a241c516578e61825fa2c732bca6116338e6b716ec12fc4daa6ab0a6af1c85796e8f32c8b1dc34d6e5fa2469964da991864b936292715593e910772c8a2aac4931ce21231b1cd12a9) (k 8 15 0x31cbf3068e2dd278e95e4fa64168c7ccaa4beac2910e2b52268c91195a1e32d132fe88d2494a933725290cacb48ee2cc66ce204c71524096a5920e6f96a290e640a266240d2b34c4ada70709f4c8b2608f248c651e294a926caf14a5f89b549825ad1c839829123683cadf616b1b4bd07444c16bdb42bd32349823c9024896a262a91e498ac288a94812d4b20674ca3c8b1e481244b50a633aa44ca223921c524854944c90a931938854cc5139d))))))
(br 66 (br 86 (k 6 14 0x424697f8c18c869948ec1a476128b44d92e5a9244d95e8123c7f8c1948924091e51079465297f9024799c848929485292eff34ec40b5fe1a492a9) (k 7 15 0x609042d24652b0a128890fa8a421cc412442d1246bbfc8fa6db43fc7320582489a6579535514a2c9865f9421cc5b2050f6095e5a8df34cc11830f16cb51e85d068b6a2298a12890a4591e450c643a425313fc495488f1128c98238a94a916cf416e88c0caf5493245922878b723c89265a61a4af2fca5285be2a56a6d)) (br 90 (k 7 13 0x2271d175852b42948f244fa164ba10e55a5d5a25c89244a127cc7351514bd5a27cad8d95b47dbe40cfb4ad358884254a56c4d969b20e41e9a38a5e4ac6d8884ba94ab658ff1ecc746ccb27d5aa9089c25291e8c116847c2479124a92e844d35113681d2226de687d8ef1d5353d0f73a1b70a1f70317caf44d332a55ab70db2de3e4086d448a4c7d3e4389b2248789a0ed3) (br 62 (br 72 (k 0 0 0x0) (br 42 (k 0 0 0x0) (k 5 15 0x38b1cd322430d291363d9f6699864fb1d575683ecc356b1cbf8da2246d3142495b4d9683aa43d))) (k 8 15 0x45b04a9244464716089931c87548a9305191c5235513284a93bd132445522671f44d3584a638d181c49531c9337d28234e3298a923043abee74549be264a91c582305236d18231c208d2c11e86224887265533d152bc912a48fb19612236a9152c10e8913047b1d1275b5516396e48a3221c83698b734d1957887549192a43a0994251e4090ec737c8b2bc4d90ea99e9b431d0325d1606714536318a12656ec7464d31091750244c5f4c8a234abcda22c6919c3498c9ad445594a7134c35ede578871ec8123cce15ea5164a31960823d36d332cc310e8b1a617cc38cb04f213657a7c57a64194c741d5eb70772dcaf45942c32064da125798626c7b30cfb63a1d52ad)))))
(br 94 (k 7 11 0x304b51226694a4c9c4428e24892e1c59a44d5f2709f659326088317ccb47d136f92b8da0ed30e64095613eff30aaaca4abbca361567d8998fa0f9d157850a355c987117c4fb2d1eb719616e3646ccb2dc229c46d214db5a8cb2651b6995e9b) (br 90 (k 6 10 0x2bca310f474912287334a1c2a63a3eaac6b91d4d8519245121511548e2a512d294cd1b4e20e2a569a044f46d6ba1e535613040f6c260a04a58e922b7) (br 102 (k 7 11 0x122a527c870aa36832a36a35285197522b70488ce5d5b85d4f90e28284aa31b4bd4aa909b092368baa98ea1e1a522c312b97a0e285beaf028e52493fcba34894a8caf2642de52849550227c54872b70a35ba04cac1) (k 7 15 0x91194691522cca9609421a5314c909aa974548de34b3a3291119495a2632974b6e765aa50ba508552a46f1954a1d1824c532424651a642a132d2454a3d14a0e891069328d3248912a5fe47a14bb4d14a608df18655b4caf1e4a9304812e91108f878b651a15091e4c11ecf4212a30f4671cdbe57922425531d1223482bdff0f4ad326d1521e85997edf0be57b4c52aa50a7d)))))
(br 28
(br 58
(br 143
(br 90 (k 6 12 0x8f2845351b9e8ada99f688d24590923898288a241e4895b89b225a79924248551a6a2256aa49e99a3063a6b92223c8121d5a545612470b09) (k 8 15 0x4246946582a5055212c125e9e9794c73ac6aa491528a5be974424c71045998e912ed346998e6f8a95d43a31c4cb4c5bb7d2a6d084cbd8e4bda683884952a5608b72fcb36fc7487a42888b384865a36a96387a6f9222a9f411e999e5a687840b4cda4252e0ce4b8b3092658e424998a261c65824250f186c1186c71866da1d52ad266898f20e61f5a689add32265126381f56e99618c31cc4caad7e17e99608899963ea2c7925c9112e6da249b21d522041f5163caac40a6c871135593243a5c9ba3d5a1964d94c731552e93260b0c38b4d130ca6087334d33cd098e26aa8c981246939d18689ab54acd))
(br 153
(br 90 (k 5 9 0x4a51148490cac7dd2484a833d0a4bed6e54cdc94a7a7da12a4c4c548a56996f07) (br 102 (k 7 14 0x988fa7daacb721d2e12e3b0a45f1f51747ab41cd6e8c8e21f47134e966391944529484b2991565b8e63c8ff2fcaf4587d9dd2e43aa425c875495e478d31653289232242389a68c9654952d09aa9494673a4c5355243289319b6828c654956a941c47d5592e45d4a22d5291) (br 86 (k 6 9 0x16e6f90969a326d1a665a066f9e4938e2698f214a9a92f8499c57dbc518cb04194c7579866d87d17caf4c90ea9) (br 62 (k 4 13 0xa4a5284a567da6283a22a90f4df24455) (k 6 15 0x54932a55b5816657914b194a5494448495246531aaae255d494465687cf41f7092ed34a4a6284a320e949466da0d54d265114a9b416709196a9485297d89589a631d)))))
(br 163 (k 8 15 0xcb0da3c95e6bab47d99669ad4399a6cd0ba2d4bf3e895245753689b1f4d7568ad304972448f66aac1b52a30479524a956897244a94256adb0da3e839adcc7304bf2a493abd9a1529b17c411f4af56a64908b74d49b34e924855226aa4bed318489eb04ad41d1b32e32a50d35b9965f9821b47916ea93055a24ebfc4d531365ed570307d26c65559cc87a42d3668244cd94b323c91284952ab2047d8fb899a6b75a898966a6a42a90492a67a7daa7491497da6309196599a65797e3ec654a071825f99654942558af32cc73055a2bc6395f1354c579cc4891303232958d789b4d9a25c4daa269952ab20425e2669add6a48498a42a929a839ae9f95b4926e979a689c246995757c654a2f) (br 173 (br 3 (k 7 12 0x1be69a1e6397425552699671d1b463916488aa7d1196098e368c746d52ad1ae44cd3939f643ea688b3437d1b89a6e46d534a51195a0eb50911e4ba31cd38e8da3e887b04a91b4278dac756855c4d5340c8da0ec30b687b4d9a1371332d032cc83b4d6a2f) (br 13 (k 7 15 0x1be69a1e63974304795ba4e4d9423eca129552699671d18e6f9666d10f549222a9f44b85b9a66d638792af196086199489a567db1d1b54ab48d8b62571b4bd076189b30d53318ab26e2622c9b8191944da6cd0c6818b7304df46e269b91b54d293031195a0eb5) (k 6 10 0x18e488f25d18e69c74529b431d521e9222a9f41e582548699b443aa4c163ab42c70f31cc626e262448dd14c7618db30e064652b1b45b43da6cd09b21e262a6889a660ca6569ba0eb5))) (k 6 14 0xa9554d734cc743ca2a1e63cf4244c72ed34509494254b1d0c737d4a6d1521e9222a9f457919608873c89721d52ad0e62ae0641d8643da625c4ba9481244bf224af89b347da7a9b89125e26b5)))))
(br 143 (k 6 10 0x2454adf0a9528dad31f43ca1248af44257a32b048eb3284851244692969a2f46d3898288ad44890fa98ca408a4c7497a44d79b8d77f8d70a5a4aa2914ae36cd) (br 153 (k 7 14 0x12942494bed314452b25290a9a8886fc3c9120c4f71260a9a888b6ee2450fa58fb44e12b70cd2945a4a69633612710489759a3e96a2125d19a5a9254aa921e2ea88c3eee294ce41921444b2a5a12d329229288a830f17b4783a7a7da5735) (br 163 (k 8 14 0x4c487d456126e95c848892b446da446f646cff27f61af8995d561a89134c5a62d4d33366b4918269898b04491b4df34d7a3e83e92ac2adb61305115a975304a8a92b68b29966ca40bacd5b8fa5a9565d54d52aa45b966559fe2d4c12a5117d975584c14bd11988af952b717ac189c2442426cba47b344509b248ca955b8cb1a4b51f5562a269ac29a937494254a5d5611be83a3a3ea6266ca599183095e8bd0baa524295913878b2cd305321b) (br 173 (br 3 (k 6 15 0xb726ca12e9321e8ca52b347d1b46f93669af4609be69a542ac8f6b8ce2c92287a56b51a62f4a105d5b98643aa59a1473159cd74a887aa455a454a40cd32cc59c749122688c3c88cad6a2f) (k 7 14 0x1324d97a5085d54b3428e626ba5443d522ad22a52269ba0e44d3741dae44d3741d2225f1349d3d878a9ca52795a22b52125492211ea316cd74ac9143d9a424cd3e8da1228ecc4609befb35d2a2dccd4249b40cdf21ed35e91b23cab2929ba4447c3d2b4456a1b)) (k 6 9 0x1032acc3087ade06698a5c3d973129635e37070ab8790634d276ba3b132263e9371c5138e851986b749d136b8a52a506fb))))))
(br 23
(br 68
(br 143
(k 6 11 0x144938ab8d92e25d6e47546b543c2d63632cb5a68a35b8b783a5ecd0e219d6e3366a54b042acb34d8b3938ab46d6edf15309fa9b2c710e37d5bd1e2f5561369f35d2b8d8d727dfed3)
(br 153
(br 105 (k 5 7 0x32d4f0ea2ae1e41c1d3d2828492f27e528dc4c94a372b) (br 154 (k 4 6 0x33459acf134f466bec60a4e49e232b) (br 147 (k 4 6 0x32c409fe94bec94c4d2b) (k 8 15 0x10a5d44451222a5262b3942478a4e24b2a7ac15351116897ca4812ac8f3fe96194ff32d1b23d0a4c61223c2d102479ff4b4274ab70ff5b94f52d4d4f549426265251183949446577b19a5a90a2bd4a32c519867d0fa8499623284b323d6e0675bc4c5ba5430d6e4294a66a0c8e1824cb342de62b3a54aa254b531db497897ca56f20495c6cff23d6f5f066adc5a294cda590a8485bbeef644eda16efb44ebe71))))
(br 183 (k 7 14 0x1cd172ac1bd6f0330c9daa69fa5e9ba2e0bf23e6e599aeb71292056f5134e0656e4f3115634c7149ca955d4d6093235c55d9e362cd96236d36fc4c658972bc55c6d5251cd743e6a46caf5b887d4ca7c4c3ad2c89c6da70717a4296a30cb52aca527d5215e418d751987373fc4194661c6c28dbeabceccb5b8908cdbd96a51b055746c5ab2e4efb) (br 193 (k 7 13 0x8db34c12d53f1825aa5c6599b0f1664dc0c81a62a489f7da0ea311b2ad6e4db7c878cb98a0ed31f628caf37d364ad8b146578ec65106659471b4dc6097e6faac8f5b847adc7fa94ab27d52236fb2a7134ae4e19690cc4d74f487c4da747) (br 203 (k 7 14 0x5a9831b13c6096a9711b36ccb30d9a335825aa8c8998232d9a7fc3c28eae888ff8dc0c899b6939968da6e389f683b7c9d8ab89a3646e563fe0ed306787a3616667818cd4b91b36ccb43cab2cd031b655ad4669325ab05462dd2b40d1b445075789ba4efb41dbe12a41cc53d2371323655cada747) (br 213 (k 7 14 0x43d7b48498a4228a22dcaa45591e44ea63edfe8dda46ba9e95967146d71c4b3898df9b8c2ad5f7290837da6e306270909937d093eace5991d36dae55c2ada6df4448bb2e6235c37dfe40cc67a46ca340c93b7df628d0354e6e226712a4b72aa3eb4e0e30c87a0669ca4a9cc6575b) (br 223 (k 7 14 0x40c524cbb196681bed072072b12f41cfb948fb59e3634d561f729265497fc4c19e066fcdc46c97186a3668ff878559665b2452719d0f19aa360889a1ea32cd6a4a4ff1871b8187fa3655adc46e269ba6c7141dbe1565aa1f134f52b1565acc5a75b) (k 8 14 0x1134ad7b22658475555f63ed37511375f0fb35e06658972bd0640d93518a8a046546d372ae2659adc44cb328d6a87889a567dad3611f6715359a25b2960cd45fc832cdf64a51b54e2695c9c46caf4dc8f5b9375295625d3ea919646e0e6ba7a4bd274a46bc6e264a57b1b52195b4c46c4f4fc971f66d99661a8d9a28e1e43c9744c89a36659b687a8cb35a86725c832ccc306da04996696aa360851adc7fa36a90b588a6e062529b9fe55a36b741c479c4479027fa7a55a369ba6dbe4a5530faff2ac7fa9a55a3713088cc5fea991e8dcf494a6b07156a9a36334bd94cada75b))))))))
(br 90
(br 105 (k 5 10 0x54c4d3e8510aa54ac959be7d41c871498fa568f) (br 91 (k 5 7 0x2ac230523c952632264091e53156b7c0c558c66d99733) (br 77 (k 5 6 0x4846fa7cdb2948196646e275b07965a5e6fa371f) (k 6 15 0xab32cdb004d2e4f922ab898a63189718db68189723d96af9c438c9c4f98e27c3b93e4bc1d1b55996a9))))
(br 102 (k 8 15 0x25c6d1cc9f2fc47abc3690e4d8b64f86ba3e47b4c834b89957ab411e9b11c63568515796e790c34b97e18e4da6451578e67d0be398da15e9b2892e8113e25d5a2fcaf4cb043b8f65f96e378d330c734b8f20de994184b8c6772fc7d0fa834f90e444ad46cc71b74710f1f4daa4166ce4789f989474adf66b8830ce57a3d373fcc713673206aa09220a642946509262aaaa40a1564098e971ccaf23234b0420d56a998e7faa73a464b72a4ca25c4cabd5aa5081a26fb5a553558e62a5b62dc792a536183130a58691) (br 66 (br 46 (br 158 (k 4 7 0x1328db4ca910287b0450882548b2b6a22c7) (k 6 15 0x98a64911425f95e639a6165825485a0958a51363a6e249fea952969848a948d74124592a54a304822a6122a5234d1822a4a14254a1522da6874b69321a657a64c1209195854a48a639d)) (k 7 15 0x8da9ac74249737c529865b932d32bc46d3f63a124b8b726d5e6f82ca22a5265a76d02d548622fcb2409421d196351092bccb30cb746d52508af34d333d0529524fb4cc137caf0b5fe2a49210ea9187296388347902ad11934902848c725cd32bd32609223d)) (br 86 (k 6 13 0x4190e6d024b4d0384a5c20c7b4c94230c7b36d364b89b4f8db43aa436b7c4ca32848d213e6531d526babc26cd72dda6548d72cd5e791094652e578f221d52c1) (br 62 (k 4 12 0x698d38df4d4bd6e2fe228da0ea90f46fa4455) (br 54 (k 6 11 0x2222a56ec716e63b4c5b97edf222af0ba2a6221d18e4b9a66f8df57cf41965ba0ea91a479a68bf2a4922a4af4ca2295) (k 7 15 0x15415532848d2c11e42a9825788f86a84a62952849f25e83a1c388621aa65522a499488f25d1823c8c108752a12a9132911e4bb4d1824888710e489756d4c52154af2a493f4f5492673719612099988c14bd078f942a9244304df8fc24609e52b1d))))))))
(br 143
(br 18
(br 58 (br 102 (k 7 13 0x18c56d4931aac31b2cdb2fe9bdcc659b62a57b465352dd5646d4936cc73316a5b9cc2a4a526eb65a95a2d4ad148992948f25c9b389695851146509658b5a4b4c5b91e197554c8896092195a1e1968b21c8f56922c32a26daa6595694770a54ec29aa62848cb2b69313) (br 90 (k 5 13 0xa2dca2240c25312e8d2424695247b3d09b226921c55232d1d849f5852628e88726e12a4952ad) (br 66 (k 5 10 0x465090b4914c454a228ca1216a62304c71ecf46f8a969999639b423da64b9825498ead) (k 7 15 0xc118e4b85d609533d132a685a409b42a2c0d5612c8af2b0a8298a931d14d36f34244c12ea3b9d0659e42f9966d6992e08136c244da658e1c438c658222c9717cc721d52ad1a63991214a44936c2a3ad3425521e9be2a9227d)))) (k 7 12 0xd31f43d13e87a3aa92442dd32508426aab7528a5548914ad0f61887142692049960b3416661a9499698916f9828506d66a1e849222dcd36f8c2a7ab760af44755d4b41e8b21ab343a14a22902558d23d4b48ea1e6b982bd9e8b736c8718c1e8b2811a4a93e8c14470ab5))
(br 13
(br 58 (br 90 (k 7 13 0x109524a92e8710a484a62891a47a2934d444db3d3342d8e248838a931141ccb3484da6249445122c91b242710e711548b746c6ba4f1132e127d0e22e8daaea7a60e1423c873c86745e1246e9246d52ad) (br 102 (k 7 14 0x30d3344c7334c4494c1d8ce6d4cadc264975bb040d4971b53260aac25c7726cbf4c982388c76589f26e26a91366189b25c876588b23f463886f35e929ba26ad0a61dcbf23c9b6188f225a639a2610f4932c7144f3a1455aa5) (br 62 (k 5 11 0xb32b5521ba42d343c4252f2b51b548a99fb1c3d24455) (k 8 15 0x244a918246d53552f2a49afbd152609af8d1be639337d1226f9820eafb9d08ca94a11cd8234d8d42552988c131ca948afa951662a9092845914a991a489608f2213554ad3143d533d132bc9072a2bca55522dd612c2cb4bcdf84a6253507a4c744451b639a62ddbe1cc4d986198e6c70cb2de9a2dd3290b4cdf4a9b42a4c732c84cdeaa30cbf25c87b04a1132c72a67a222c737cda8508b338a28b90a2cd2e1a68bc24338a31943d82186651250f46d5210a5490e4de9c284c1849524ce358ead)))) (k 7 14 0x1442a4952acbd4f986959aed343c879225e8da2450a2452adf09996a7a8e869e25794257ac110e214c11c57a8889b34c713484daf4b7288289f4879ae2ccf4288de851a4339af111c54ab50a513e991a51e2dc651ce6e41d2f32dfe2669f244d74ae36cd))
(br 8
(br 68 (k 7 13 0x146bf18cb310ab72f45e8812656ecd4d40bd28a7649215114d93310b1328d6eb531266af284a6a2ab042f4b507d5a99a51a9429ad8b52f499a48a533509658b528cd727d0f8984fc24a54ab4cbaa220ca7d4754ac48a26099aa9) (br 164 (k 5 9 0x8da22c70aa3c895369078eb4c69d3f2fd324092252b341af3d5762257d35a68bab5) (br 140 (k 4 8 0x2fcc36690a56d6c6099a6fb2c669bf37) (k 7 15 0x952d47d244cd15426cb75a92a4892e23a9569982668d3214c1247127919a2a8f259186334b52b4b330d36304cd6147d2a8c659d714fd6e2948530ab52b4569829569c24288ad3494d474ad33410e86a22b4a695a42b0b09b88cdb49073052f988427133d2b4cd88a42a9122182956a4a52b4cd27b69a888524436922c730712334c1988ad4c4c10f2cd1f5522a62299))))
(br 58
(br 102
(k 8 15 0x16e4f98c46eb6a4a6eab18e6f89f2acc6cb136db063ad9366dafe9bdcc2a4b7658b76d8459222f90e4793e6594d565251b27cdb31ccc4dafe31d0f23333659cc2a4a526cad2d6b62a284a335bd18a52d72226cad148558c64ca3c9726d7f3889929438ab4b5a489927c9b2ac8f65b4c18e39add224790e4b936264915595b4dcc132c659b5091a6652ab9d52863cdccb56b0c5e56547535c2b3ac8985646d222499b092f37e62848cb46e9313)
(br 90 (k 7 14 0x1c46921234a628921220a625d212a49531d17da6a226d262534cb8491d4d692124592e949888a6a3a9ec2434a3b4938890d34a6a92aea7b11549f452435e1244953119ea3ae29091e5821d0da0695269ba5123352622caa4fbcd15d2bb49164892a57d3ea3a44435d458da23499ee74574fa368713067b8502acbe65de4f21a48726c7d45e12236490a5091a692124c746d52ad) (br 96 (k 6 11 0x2449922c4654a84a6248a550f081aaa14998929898e87a8a464698aa84a323d52cf434e125485b943091e4991fea9545314ac7434d178489999c518c8c321d52ad) (br 111 (k 5 9 0x2fca10d32dcda42499674aa2dc554d47148a94264894259d5299d48942850da428f2ad) (br 105 (br 66 (k 4 6 0x4f4710a28bab4891092e95aa92aa9ea2699) (br 86 (k 5 10 0x5b1651928a2e6d25c659667923663966a915271) (br 82 (k 6 15 0x659f483862cea2212e4fb1cc32cc126928ca239d0ba6da6d7d3e91b4bd119eaa497a0f1d0f4550be166671451e16f4d174994852a6d) (k 4 6 0x6d1e43fd6e4ae3683aa49f)))) (k 7 14 0x2dc65b0cb3214ad01cd2a43aa44c95454932912e89b23665aa4b7073548aaa56c344d6e953694942459952cb4be3a19630d1327c638daa43d244553e854a628896e6d2aa9e9225d429091a4990da5910e61aa48556b1c08b6b445970f))))))
(br 111 (k 5 8 0x2cc338cd489c44718c8ea1e48a6c4ce3a879568d8ab48adc8d8cd44e1ed3) (k 8 15 0x4746d4445107a3689b214715e87d4f48516471528296367fb5d0f474a22147134895c6d074092b43c95b5e22b5264425135996e4444dcc54f4ecc3958a5254bd6b842a36a5254a92acbd4fa1ed30a093234a3d969b8cb7f90251cd714a349024cd25791865e96a48d845ad45098d8a4add352a5511966bcc60e30c5f44d3732c3f97b342e9664295648491214972557a16e2a86acd4c896cc44c942cdbc8d3154b89c4b74461221552c1))))))
(br 153
(br 18
(br 68 (k 7 15 0x2ea3aa92aaa5a6a8493596a3a550f4913122659d645554dc8dcae524de824d69229afb848812dccb34cdf16e69c1e62cd0c1244ba3198628931244ea34854974349f52d5286334d32850a518d0aa6a7a488b7244710765a44d318e99ab5059c4d5b17c8332d6e37ccb4be4e4f52b4c5a6bd) (br 66 (k 5 10 0xb5094c42ea1216cf4319a62847721d520ea9a1a9194267a6d10e6194aad) (br 90 (k 5 7 0x79292949c4559b66315a65aa414897548f29fadc4590e47a0ed3) (k 7 15 0x30484952489744ca22e6a9a4ad0f9e9b484c74424c718ea93055e20ca123d862a50e232c152ab42dc5789763a12ad5487a2a9227d03514552252b730d2e43884ab53e4785493e8b21c3d1544923298a529723d824088b4fcaf3046097e4f95a591a660d2c93b1d321045917cbf16e69a2e8f12e479c4a4a23cd2928ce748cab54a06a978da52a2c8c932a4a531b30522cd))))
(br 13
(br 68
(br 105 (k 5 9 0x155444ea46d0687c1d3d24e66a528da9f2b1074be527fa3713) (br 154 (k 4 8 0x3348da9a97c4d0f4f43361f072232b) (br 147 (k 4 7 0x11128298a1294bec4266e2e3574be531326f2b) (k 8 15 0x14466a06a50fa2ac733fe625091e4a428c8460cc511168ab3fe961f490a629111ea5428b8acefb44e12b716a8199a31890a237711e399ff4b4256fa50ff5b91b5353d5250989a0e46d119582acff5bbecb338dec88a6283929899074f513bd8912bca52d4cd2629ea2290a14479974b4256e44c7f9563291eb72391d1b47d33437e62aaa54aa3347d254b53191338db48da5e22297ca4731f6ff1f695c6c8f5b8fb4ace35f))))
(br 140 (k 6 9 0x852944a9b4aa94ab893f3d152819be57ab47d15236d3e4b8fa47856965094d54a2a52255c3996532cd) (br 105 (k 5 10 0x1072ce95c443fe0f215044a60f4f4244d54b83d253d149424fa4a54959acf13) (br 154 (k 6 11 0x16316351e122b71b94c4c5e4df7da5290d3cb49f687d24c4ad2a0a92b8a1f3d057b52ad1f45ab3652a0a421f6cd2d693071f69e90755cfb948b6a9ecd49e232b) (br 147 (k 6 12 0x196619b68bab47d117659b6cd4f457521ab853d5b5b613712655d4869afb129b8abb131829ba624c6232b) (br 175 (k 5 9 0x992444cda45112a899247910336df689c2495a7a8991198aa454a5671) (br 182 (k 6 13 0x26290a229922249424795253f242848ed91d1b65c761ccaf46ee627a95c4488a4307c69079faa4418b20baa93b9664889925c8722cfa5090a551b64f98d1556e631324a5114f5494255271) (k 8 15 0x16b2363ee0ea5236db19a84c441f467248c752c85548c7215323c91384894a4288aa454924658e29926288a427920709c6897264c1212a527a852aa7e11357b32ba9829faa46695a42a6488a42791037da2709e0adc97a0e8895a1523c932a598e84e9c57ac68da5284e34424fa5295483cfd6fa509910a12248f21e509c6a7e44d113eca4a227da2659c1d522cc834fc8390789aa48e264c1294852a89ea6e95b0cdb318991f683aa4e37b))))))))
(br 8
(br 68
(br 84 (k 5 9 0x92889d44fa1495474cd10a2d32d88a948e99a51) (k 7 15 0x37d114bc6d83c99a5d27ac14445a30451b3696106a4bed13848398ca7b3ed0a65adc6f9823059a550b76fa122f5826698c5359a425820e633adcb35acd465a9e20d0f83a7a5050925f2946e2614aab2052946e56d3))
(br 105 (k 6 12 0x14b674ad5548465d0415f0794d3d0920f494f45759683a568dc645992a425412d4553e866ca541526cf13) (br 140 (k 5 8 0x5567a56b050315a488fadf0ad4b8fa4794a3052216532cd) (br 154 (k 6 14 0x33456b0a94a831316d5e5f694a434f0fa66d24a4a1f3d0d4ae36d94b02c48f2b4af2a0a42536930724e668cd94a7a336932b) (br 147 (k 5 9 0x212a9a2ecb36cc32aea6bec4254db8929aec4c88a432b) (br 175 (k 6 10 0x41a64491b661c24794fc19b1146df68986dc4662a92569e8fb2ccdb30e6e2ccc398884ade26471544f98d1556e63) (br 49 (k 4 8 0x852b44b4458936c9f0cd5497e3e8aab7) (br 42 (k 3 5 0x60aa48f29485) (k 7 15 0x90a94db2b5111828489f1dc57ade6fa1f890f21d0f284f042993e3991fb30f284e974e4a465b131150489c2521c6a7eb701d10909c6a7e5251142521548512fd3f27a8e95aa923dec4c92942499c68fa9f884a363b0ce3ca128d84b65d5f730794259aae83a1691156a7a8ee3483cfd536d)))))))))
(br 68
(br 105 (k 5 10 0x32d4f0a0a93553a8cb46d0630ccd87c1d3d0ff52e9227e828492f94a37132224091194a372b) (br 154 (k 4 7 0xcd2928491b94c4d3d16a66bec6698293a232b) (br 147 (k 5 10 0xdf32d11121426ae4255d4869afb09ecdd6f5a509b88b6dc652aec4c9b8c14c6232b) (br 175 (k 5 12 0x46d114bc4a87b2f88541ab62da52a7a850b54b4262655d1198a56b71214a5117da5671) (k 8 15 0x46d2f19a42b051118238a42a6a224ad1322331236c4949a6a222d0915a8914a99bc120e6faae8da23b3bb889aaca7cdd2921effa587fcc444d2bc4ad290a6291236a542889a2294cdd3d59d494c612312a6a7b772267fd2d09d2adc6fa225054f52d4d4f549426265251183949446563344f5f7772147dc24e37b252a4a1241c66b06628882d4fa479437729a8894259d2c95a629ea2290a15095b92f19ac144498aaa528fa5a99a44e9628d1b36d0a84adc8e25a9e8fa853342dccb98aaa952a8c137c5bb34b5262aaa54c64ad3d44ce36d)))))
(br 140
(br 158 (k 4 7 0x46cdf18257a066faab572ab2f) (k 7 15 0x69a14950c36992e8186523c51579be4248712552ad5f42acad19473548834f90e2b52e478a29650911f35528a94888f2aab4a52a296532cd14a2649166824b34a9569f434d4a5549115560a06a52e8994a8fb5d))
(br 105
(k 6 10 0x14949d2124f1108f668b53e90e2555e525865244b52c1d3d13d5e4993e966b396784856d9cb394883a362a9f4b48aab34f69313)
(br 154
(k 6 12 0xcd197094a54116351e122b71b94c4c153715e5f694a434f29a1f4cd7dd24c4ad2a0a92b8a1f3d06195e3eb52ad186cd94a82908cd2d693071f69e8cd55e520ab36cfbb6a9ecd49e232b)
(br 147
(k 6 13 0xcb2d4619966da2ead1f454d8545d966db353d147475695055d486ae15553d5b5b6e3092655d4869afb0a95a529426e24a6bb1329a988659b74d4c6232b)
(br 175 (k 6 12 0x44464d5788a360a6119ec63206d38aaada2cb320d6efb0bf7d8fb5bad66f96661cc4b4a7a84a63132124249922260a36a97da5671) (br 182 (br 56 (k 5 9 0xaa9fc249923a27b1132cc119a8ec6df6526264460ea9) (k 7 15 0x334524c8f284e353f107399561b69f5bcbf4bd0f20e97f0476444fb4dca4c4d3141ee619a5690f576b69ea57112d288a4307c69079faa424449264794271a9f84fa1e32d2f41f823b26e3ba26839f64c67b730ad4f52b889214460f8d4fd5247059549020b2a952824aa4813e90a5517e3e866a57115351b4bc1654b66c1d5263)) (br 189 (k 7 14 0x60a6449424790f284e353f14d5a53d29749426268893d46df6296cd2bac183aa45b94b53d4d4f5095262644656236b7a7ecd43cc137e0e4707d55552609554f4a15290a5520e17f8d1556e63252a4841c6d4d37df6446565260e71) (br 91 (br 159 (k 0 0 0x0) (br 42 (k 4 6 0x9f22299204c11524ca12a527a85) (k 7 15 0x42a6494a4288aa497c2437c71248ab1947352cc72155252cc7215322a4853c8a6bed4946d0344e12222a90ce42a647922709e08cb1f68f15a42c1f6618ea5aa466ca463a64794274ba713154ad2294ff88a42485114c8cd696523ed0344e138d))) (k 5 10 0x4c465a1e5252b8d94d1de0e97a9487dac6595a9792caba9a8db6c5699a4f61311)))))))))))))
(br 163
(br 18
(br 68 (k 7 15 0xa90fa4fa84c10d23ea646f90923d375b97e65a9411eb74c9422dd4a659522657e1d45d26582cd1a62888a5a5494254a1c43f1146955ad45b8c6bd91369a6a132d3a48d3076a24daf4908959f639a276121e81a0e7da27532ac9e9f689bfd1bb4931485115485b942579524098244d32cd2ac5b87d55ad46999abd948cd0e21a90288ad4bda485b98288becd31465ba2297cc45356e60c4e1207) (br 3 (br 66 (k 4 6 0xbf2daaaa7a5d152639b4b7952ad) (br 90 (k 5 7 0xd3691523c8d3490c1b6a22c295b291f689a6309) (k 6 15 0x489751d1be6d059368923c8c1c2952ad09b17c9713c8b2b5521e8aa489f43695e34c28d34714dd5a5f98225c98a7c9b137a2a428b548239a76f19c5f1647126ca92fc888e26fe7428ab54a30522cd))) (br 158 (k 5 8 0x26cc12bcd729a38a6e6fa945487a2a9f430632888a930612850694461254a92b5) (br 173 (k 5 9 0xc12444d88f6688b19d093e9aead1a6558ab6d96eb521437d37aaada56838aa4faa5) (k 7 15 0x84d356a7d215ad16d0b54a0e86ac29b42acc74d8c73054a3e95e294af1f442294afb98af6bab41b532608df4dd5a5a88ca636d734959be98e742ca12ad5294948b3454a9284c741b532609220f25492e9b1044b1065f2bc1659a549f4d75690734c839be9f2dd6a2b55d0f46d2650a206cd5742d0f4339b51d32266a3bcd23a1d13b4c59a1687a0ea3b9d0ce28ab4549f54b97)))))
(br 13
(br 68 (br 94 (k 5 9 0x15149c97a3683b4c6326c4d96e939a68f206526269ba0f9325298a932b) (k 7 15 0x4f8ca349572d4748e9441948f5b9565d10a991324a90f9ea3a750ba4c8b71a52a6d17e659f4699076f847add5e5f996a5047adc9f28d322dd4a509962dd52132a3245215f8751a49960b340cd0f4a2731148f5b92d1f4695593142551085b950469215111c54ab5)) (br 158 (k 6 10 0x4ccc4a944426c7d349524bcdf34ca9304a288c249a9f644cd74ee569bd24659be5faae2b47da28b732cdb19) (br 173 (k 6 10 0x2ccb531cb7226818c66999c698b7cd9449ba52a4a338516a2659a2a9227d09b3059a36a3a2d4c1174ad474e24bd11599494469aa914d639bebf) (br 203 (k 7 14 0x3cb344592eb5226819a6671a635ccd1da338515a1e99a534ad3356e2d4af6d909243195294425d6a25c99669222a9f46682aae6cd444fa22683a327d0d459554fb3892f44507598ff46cc7a68c790aa47da36bf) (br 233 (k 7 15 0xa90f4552449799683b8a88ad45ae74908fa049a4a42548b2849f4348523d1493ee756b4d19663899d6afa2dcc74a8a92bccb31c5487435429855a9b41b56e54889a42a963899579215f98223c5495e6d4850f31c87a6263e748ca12655291348884d85c5535112db9d6156acd141485523352794863bee9284c7418254a52849ae49a288f46c6faaed237eae1a69f2dcab5aa1e4dd8ead) (k 7 13 0x83aac9b18efb4ed2b233030b78ca26a49be83b4c34d2a548fa428df4dcb331d0f5691b44c6334d9a9f19a56afe4a90789a6ea4d942fe32a7883838b348656bf92b4a8bf31e92304cd31e6f7b0b3638b3698b334dbe4bb2c37ccb4d95244ccb5b9a6b5))))))
(br 68 (br 84 (k 5 14 0x948e68d91eb70a4b35094c4854f47db8b725d68243c594b45d88a94579829f23a2e8da3e96aab) (k 7 15 0x81a8d0f5ed2105992d7f236a33ed115b8df4453630490b366a19b133ee4e2f52d69ca49d9fe97a4e6ba068da9e2d503335f634d0346e563355d536261bf319eda43ed135b89ba4295adec22fcb32d4af3785ac6c9693234d34cb444df4d8a6b366a262b515498b35a74924e2dd11305f640d2f3fd3b46e6e16aab8da51c6c3a97eb73062709)) (br 158 (k 6 9 0x264792a51111134ede34ca216e88ad4553e9530926a7da6e44cd74ee57491be5faae3068a37cdb19) (br 173 (br 95 (k 2 3 0x59b1cdf) (k 6 15 0x911540becd2b51d38b1eb19664469a9baa45a89e248aa19ab7548ec549445a8d32cd5267252a4a2234d6337e0e9ba3385)) (br 203 (k 6 12 0xb340c83b4c1a4595a89731c4f249222a9f441a06698fa339440faa620ea4a230f5589b32cfb7fa6e55d4d638af8daa44d531486d22d436ab65235e928ce1431e2641966bf) (k 8 15 0x2542586a7da4f1d0af4a9b432c34a55521e9222a9f44d8c72dcaf2fd324088326cbf529212fd8226d22cd13644d6e69952b517e5b4da1aa147da0e5994d899964a86d58465acec646ccb255be2bcc72d66ead10f485521e9222a869525092a5c54456a18e59a42a937c3d2d455ce87d1213e8a49522c9f73a1ead69a37c951be6386a852d4da0ec7d19caf1214f93645aa44cafc810a2549131957ea50e290a1ec117e912c2e2a9a8896dceb0ab566897304852a46fd5c59949a69be9bad45b8a24db0a549b47d9665ce6e6fb1d0f569991e54926435424bda56fb49e3bd3)))))))
(br 58 (br 105 (k 6 11 0x13547497a128d8df46ed293c4c304df59a366bcf48d969948d749e232b19a3343d1f53da2945c6af61b8b32d8db19) (br 99 (k 5 9 0x54a4e318df2cd6e6345542537134dc5b85b32cb321d52fb16ea4a532b) (k 7 15 0x22627c8f20e3627a7e30c8d98d134589b32d532ac48b0d2ecd2270f12954a2225e3703089c9d1145a7e8d8ab4ba0646c65966ff2acb62a4792648dab53d4768a335222b51d4f61ec109b36d533192746e2659a06b515a2e922668cd2956e36d0344d361746d334aadf))) (k 7 14 0x304cd37c668da3e8d31b52a5a836b351d4247d5e85b8f46d4747d334ca1522c942cd1f4952f4b51dca44f92e458cd424c12d54628d9616e5f2fd8644d3d5552b698c3182bf2d4df34c771b0cb26cdb31946599866f91b41da68f11366a0627c5b2458226dbe27d7b6984db5c915a92f16a5e9833187bfc4d4a92dc9b5a8d727da66f8b72a45519582ab))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, false), (133, true), (88, false), (83, false), (73, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 74 = 0 := hmem (74, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, false), (133, false), (88, false), (83, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 0 := hmem (84, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, false), (133, false), (88, false), (83, false), (138, true), (73, false), (63, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
      · have hcell : c 74 = 1 := hmem (74, 1) (by decide)
        simp [hcell]
      · have hcell : c 64 = 0 := hmem (64, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, false), (133, false), (88, false), (83, false), (138, true), (73, false), (63, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
      · have hcell : c 74 = 1 := hmem (74, 1) (by decide)
        simp [hcell]
      · have hcell : c 64 = 1 := hmem (64, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2.main
