import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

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
    ClosedState 116 238 (0x1800080000000000000000000000000000, 0x5fc775000000000000000000000000000) := by
  exact (br 106
(br 103
(br 105
(br 92 (br 142 (k 4 6 0x4bd2321d2146c8faa34b) (k 7 15 0x8f9b48d1f4bd0f22e85f31a9b224996683ed25254a5318985ea6c6329d622a4bd43503cd85ea6cab29efead103ad9368317a49a1a818a92f49120d5b44cb34d8963d83ba2e9b2ce976308d956778b8c6c852f21d520ef23869355ed694853348d662de59a52a8cbd5b48d1b81aec869665ec3c969671dc4f47c27c8446e6b53548a5c85135752352553598b3a628fa6c3da3cb35e859cd447cb60747)) (k 8 15 0x41a0691294992061ad32468912357aaf43457aa42f8ee86aac819529323256a3e98a96458a5956ad585314662e496422b655a364195ab119a5895a45aa61aa702067b66a96a914b48af454c355a8f14720d6248a3a5582a8813cac4bb2bc5da4455d8d66976a912258af4334bb1e5630d56a6c29ce65784b67c9b2bd031768e95b4b35881a650e15e88ab48520d0f89925466422250d3c90352c44a1f1321d211e50221e5da3b194c481c344dab55222d471d50f2ed4b2a4a5906a721eab1769b0794dab562b3))
(br 77
(br 101 (k 5 12 0x9158a271b0b18dc0fc6c484ee5fdbd871fe46298e627d0d4985f8fec3c8d06bb) (br 137 (k 5 9 0xa90a945d5a2b5662b4b9a5894ab6f62e636af0af2a44c53eb99a898a52ad8b84fae6422b566df) (br 145 (k 7 11 0x1296b922b12e4ad1725f8b6cd0fe2a4ee45d0d2a427f83215c8b13350d05558af4a95691727d7ebb09f5ecad98d178d8cd4bd5a24abb5c91753abc08d8693ebb55d7e8b16f61c3716c5cc8576ab9212e52f1ad5eb3) (br 89 (k 3 3 0x1736924b45) (br 141 (br 73 (k 3 4 0x10eb92b4bf) (k 6 15 0x2e4cd35c5693e5c9ae37ccdb1b066311f5c9ae19a3c9165590a4693a4487933552d72444f922b9a997e73)) (k 2 2 0x43483))))))
(br 101
(br 90 (k 7 15 0x8b46c8e9ccbb43443da25ca6256891c6e1a22d214358358d532cd13bd88b15a87b450db69c45da1e4991c8da1a5e9165dd7c26b3343c8b68a1a5e9fc568bb43c56cce5e21a2ed444d4a642434d15884a66a90c3c7f46e26a9) (k 7 14 0x3fae47d0e2af90d47632a52f4ad1665295a93117486323fabe9921a688b934696204992cc695682daed0f1a256cce5e1729a9af0f46d5352d339088b22445a949f1564fb5d620b14a66a909a30f13e7f1af1b89aa499a428b9355e88b17a5594f132625ec84b154a44928b32f517486321c455666aba3a87acca7224d12b5529d))
(br 93
(br 89 (k 7 14 0x51c43e5eaf2d6b3e7c97926c3b5d372425ad3c2c5529292f50632496a2465552234910e58ae5259a9355ea2e13a32a5a9ac65252e64333133a88b121d5363133a8892973339a858c8d5d45d2154d2c8682c6f6239bf4943d0d8c931544812e51a17ab12e66a0e25c9e4872c5533b133486a24bcb913ab19a8a0ccd232cea7cec27d629dd1e32173214bc872c55303) (k 8 13 0x276834cc204469665e6693220563032068da46469264cc3413191a6681cd52221d1abd09a97b334ed034393b4ce5ea918b0ed2648453e6a90a7ca99192145e965cd2320e760cd164539aa7c9ac84909219aaa6662a466ace5912f3fad25aa430d05290f2f3366a21d1a8c9f606b91064d6f687856d255b2e456af44599b172a25c97b219983bc5c8b484bda5890ccd238d84ec8456b344c952b1266cbb1eb3a9eb1abe8781b5c2e666b19192e646266adac691a0c4e9568b8b85f0bb3b122469fc8725e932a2468ab8ca2e064ec97c0e1a45c4e96255a2f0316323319034850d5ed5f07d9293340d235ca1a98cd44d49340cb690c653ebf))
(br 89
(br 111 (k 6 11 0x24294a6a58d1d6352d4f0f21e69621e8b588af35c8c3c8a958cec275552b4af2e66a8c87b4a55313) (k 8 15 0x1d4d72269d8873d91d55c0c9987721e76277133d9570f11a4c89954879a8821ef73326a54aa34b2f7033d83c89e734bca720c40a1c4090e7b9d83da4ca72f4a546496103b5a77194d46335abc4c834c850f52d4546457cbcb12422d9630309a1e91b3354a2c466763d91a5441e66a819ed194eda235d1d43c4594a57b4435cf2892b5529d15e45a06918d7044c4d23a591355a770f0d199a2ca58f69d9169191aaf243039a843c0c672470f10e8b5489dc3d5713e33a1e2253a56ccc3888599abea2b5))
(br 85 (br 129 (k 6 13 0x1ad1d2327d62d0d09f51c8d4651d3e89f477162c61ab914f4ed13a39134f98b52d3b8ea3c4cd2590d542448f5883f91eb1444a5274712659a468911c48d5aab42445ca7d1d46582bf) (br 141 (br 84 (k 4 6 0xb144c89ae4890589cc8b44972d7) (br 137 (k 4 8 0x52c7f4549f13ec1334689355cabc68a3321) (k 5 15 0x712bd211e44eac5a2448535c9734654e5f9cd831ae39b066316a66ab6b9ccc9097e93))) (k 5 8 0xa917256890ad5a235d530f0a52744e9c487c65a229687a7d72122498e2b955552af))) (br 69 (k 5 10 0x2d4932bc4655e4e8af224775491e2bd6a5e962d108c91ac14f96225f5f13e4496286cd56abf) (k 7 15 0x26a54d2c548a5ae4d746642adc3c56b7c35913173213d85ccb51d48525a597e1ae5f0315e24268d2c5c97e4d56b032d85ca3313484bf3dccc15b4b1bf132d88cabca72b4bf2d4d7230b5689523455e344a9568c1464a95c9132e4d18188c88d5ac0d7f1b1be334bf15e608af6b97e6b1825e962172c11e47f2153e488c14e95a688d157cec4cd3b3455e6f9ee0683))))))))
(br 143
(br 105
(br 89
(k 7 13 0x8796aa2d3cbdacea4d1ca389b4873665956515490e6a7cbef65061f535cc3ca5e4c6a7631b63d9562acbb25c9639864ac4bb4dac74329e17298a4abb5551d2b68a4754711e33d3c3767c5da6d635a8a753cb1936c9136468ee4baee434b0bbb18a9cbe9f33)
(br 86
(k 7 14 0x122951e4cd048a04952a536418f629c7b20d961529b1eccb4b83f9964194e811dca95d95717159a094150e5a9294194881244b15065f0d28228289488954be622369732cab0fe4b8dabd92d48a6d62bd)
(br 101
(k 6 9 0x912ed1d0ab3189143ecebdaa6bd15397a2294c8497a3a2974191a4a9494196c344b52fa594b91a6717)
(br 77
(br 92 (br 109 (k 6 15 0x12103729cfe6f94552d7b48d533387f258752c923472878d0dfa3dfca3a868310d57440a1acd3f83d37d2224d6a42b243f902a3aba52d271d) (k 6 12 0xa58b19792346ecea9c34a5ac65ee862454132547a9c848894d64953418204593f8ce548ef4b50d768ec5c2c68e28eb148a3abd)) (k 5 9 0x19a4b952c92ac928cd46e1a24562448da54ad450e2e548eebb))
(br 74
(k 7 15 0x20c5352157d4a8b90658d327f106549dc9085f1dd52528734853293162b71763da5c12cee3d96e4b8b124cbe39aac4992e55a3c46c31b66bb2ae42252bb2dcab2c61a24639aecab17e2e2477728a2c73e5f0bb2c4b754d22a2d3db6a7)
(br 71 (k 5 9 0x1570d2a421e64a869197d7239b6c2ac972fac6bd) (br 68 (k 5 12 0x25f0d0a6aec8352932559269298b53c50d4f5d8b24897d4edb14b2c4db5392e55c5cbd) (br 94 (k 2 2 0x25cb7) (br 65 (k 5 9 0x10d17753d26122b1234752a56e4c4a1d3c4b53b6d17) (br 62 (k 5 9 0x12f1bd1d4996e4bd314954edb14e3d9564bc5c14e5594a4bc86829284bd3d9f58e5f0d) (br 92 (br 139 (k 3 7 0x29ca93baec7b25cab) (k 6 15 0x12d46c4b88e25cab3b8511d5030d12624d3224d4a14a4697d5618c8d2ac17d1a7f2c481294852646f24d4e14748a9cb12956edb03397c909dd265596e36ccd5392ea9)) (k 4 9 0x36c242b5489526689158c346dcc4265b725))))))))))))
(br 93
(br 153
(br 144 (k 4 8 0x1172cab94c54d504caab2a691b5544525) (k 7 15 0x29ab915b1119a4a8bed254113b45536a21f4cd5b56512a8d2e52d8c9555368629d3e234a6ae51154c5c1d6922ab495c6a2175aad46f645e864bd598c91145d52172b6c657b28292d44a9b3acc12d238c96e29cad5c567468c2bd1195993b534b94459a464b751551595155054d446b25548ca4a5bceecf3f))
(br 141
(k 6 11 0x121b5cfd5f56c49572545198697a4fd5a5457f3b17a90ca4484dba0a520a9a0ae4adb9a4cac947aeabea4aaa434bd5267694a7f43149122a196b0d9da5363)
(br 101
(k 5 12 0x12f06359cb586a7e5e93f3b2229317a832629d9528cacc52d2d4be1a2dd19a489b2a34b4662f23)
(br 109
(br 89 (br 161 (k 4 6 0x14f4f1d4d727e8716b3b) (br 140 (k 4 6 0x9fcecd71739dd14a2c3d21) (k 5 15 0x21e495314350f65c5b18d21a8d2d73151a5dec5aa436b0b95aa1ea2cec43a7653a46a9))) (br 83 (k 5 9 0xbba765ec4eef78714c318a6c5cfcbe0ff7b5be5f43286a38a8a8b7b9dadea594b2d69f23) (br 107 (k 5 10 0x25e29dcc4bee75b0b12a4430be935caaa2934524d2a8cd0c97a8ea5a1f23) (br 74 (k 5 11 0x2965f9cc0ecfe3d8ce3b93e4657e5bc8c233411ee8a93276514915c86fa0cbf48ef743) (k 6 15 0x4ed192a28cc8c9dd0cbb8a92ae762be54cece64fd4b4992913f5ecdf5bd0e3b93f4f10fb30be2597f8b25b77145bdcee862341f5334543cb52c458a442faa439a7e46b9)))))
(br 144 (k 0 0 0x0) (k 8 15 0x4646386ae4a72fcbd22e1dd3626ca61367fbd97ba296a2a5592dcbd0f8539225ac3453c5ca88c64fabebf39d8ca5a5eb197e254bfd192f68f4e27f512a4a8abab9d6547a29855ed7168cbac6458aa55d8785fd44b3aa56ab315a988a8ced192d42c676a925b4d2f65395a59a32bda49a32c22fcb92cd29a8deca8a838d0bd9dd3627952a896e4fa442c5362c5525baa2b514b2de8229751234b79da5b0f868cfb1a5356a2fe8b5117f3f92edbb3e2db4bc3ade9b18d59d2a58aa46ce96a8a777b2f6a08bfa2c662f230a92f54d25e2d4975997a2cdbf3ba4894b2a5eded0f02fce6218c7632ccacd76f65a88714f593361f3b868bb96aa290363232a2decc9297238ba7f43))))))
(br 101
(br 90 (br 77 (k 3 6 0x1525e9b75324d23) (br 91 (k 5 9 0x1a25eccd0f06bd4d6343ce649c6c4e96ca9a7e97) (br 175 (k 3 5 0x2f52e54d4c93) (k 5 15 0x344872051733521434a9a8a5d3f0db486a30f0a9a9a6649c6c498a0d4d2336ea27f1677b)))) (k 7 14 0x297631639da431b07f4867e8dd4d2324243d7a8bccc2e4bdd4e7620c936d9593342cd2a3c99a29c9d90d2d2e17ccd2a6d70ab2cea653a5cbb99caa9ae489cc9fa2e3f8e7ab0fe4b92652e8ab928b119987f2834b2f61073f5ec9fb18339cc7b13ca725d662cd733b17a86c8c9fa233387890d4c5157b4cea6ebcedab282b913e9daa6564c95f6c77f121aaca636a9))
(br 109 (br 135 (k 6 10 0x30460adc5487b1cd3e58ae49d24c2c506298c649aac4a93a55926d708e91a89549264e9196f849aa56ab3) (br 111 (br 89 (k 4 8 0x13b52c9b54ccf4724639a0c52cdacfa8b1d) (br 77 (k 4 6 0xa1a3ab9106c924c4ee86498e6bf) (k 6 15 0x2a6a1a3a58ae411d526865498c7b122a4b3e43a0d721928eae59a5589154d621531d5ea9c9312320c93a89238c97762c334ee86bf))) (k 7 13 0x2e48735c952fc9d9224e9828324c4985321c9b24dae6894f5315d2dd526095566d0c539ae0d633a7cb92fce649a86224651c4d12544f926b90b63190649a9d52286b54e8b9926a1afca9ae6a197ed72e58229d9b1b))) (br 89 (k 6 15 0x4d952b510d59cb154d5260c3c2869296ed7554c9a59569d8ce4ecab1ed522a61e50ca915150cd655a769719d0f5accc9d943a5ad6df) (br 141 (k 7 15 0x2992a358952a47735ee67316e631479d92194a7f434cc2449735d6a6499a6f93b4a53fa18cd19cdf31854cb94fad4df172a93985f96e6fced29b1a6c4d9be7b17a5396e14e731fd565f9224b93a0c6ab6f8a960a0c5597e6f98293) (k 0 0 0x0)))))))
(br 138
(br 86
(br 105 (k 7 12 0x13316653c8f1e4a544949495314c9534b29e2a55e26cafa594bb1ab6204a91936d265258191799cbc9890288840c0d32224869d552cd152c5902a08bd98c4c3ea62137311164d9f57a232c2a4aa49ac929f60625e1fa6c7d295666344d94a45dee1ab1) (br 137 (k 6 13 0x5bb44b31ae23666a90d754c6ca09a22cd530308f35d161d8f63593a2d48d27ca9498bd4d9352a49d59abc4993b59936df1035888230881a76c2cd50298952cd) (br 129 (k 7 15 0x2d4bd37c9b2cc5292540aec4da6a5489b4ed5e22c932cc9b5b8912a4a7a9aa8c950d5d9252ed572f0226e271205115056a6897a1e4b35b8b32f4b74bd534b09348840a45764e93527c8d2cc932dd6a21b355455e4648d4c992bf086a64a91364cb24e24d51d1534949551408a92acbb88b3435d363591662c8f2a30d5583e9674917b250d71f4fe99c6448c357662c4da3d672cdbeb1) (k 7 12 0x26ab52dc22d0e3495e97aa4b116e6354517386a2e54dec2461b63418b12a5452d56611a9aacd1713188aa666bb1265989b29699cbd5227f5320c9722f336693f1536324c54acc54ccd76cb0872c4bf5d95e548a95cd9a0fe6f97ebb32ec626c834c56732ea617a54aee660af4397e58c34d12a5271b))))
(br 104
(br 101 (k 5 9 0x122b712d275933516f1d097214a5275921750d4893e2ce3aa9) (br 109 (br 111 (k 5 10 0x8ba8e9a935bdada7f2769f9c4631675113e6099319) (br 84 (k 5 13 0x30a8a96a6a88a5ed712f6ba22a9a0c649653129c306068f11eb3) (k 6 15 0x294b32dd1910352d314949f24cab2fca7127513f87344cb324e6a58d03207135bad4126a894e7f12659cd56a9d))) (k 7 13 0x60cd4b72a445ab606349cd47fa588c93a549844993a8cda6666fc4c28e6bd2d570c2b4a933389a3aab1332a4b759aa33b26a59e8e17e89a4486d1c89a965fb5d1d55c6c6b82ae5e8992658abc970eac15b8a2ad2afa8886adc43a2658accd70b344e8e8eaad5217b5a65a5166e998c189d1e3303)))
(br 134
(k 8 14 0x3240ff3f588d797aa454a5c4f9aecd2c65988caa227d365fd8c9797f7316a58ace76bb13649ac65d8b118d9f93eb4aec9fad45db35965cc65d8c4593e935f9256bc6c4985a922a7296d7136b34b829ea649ad636296bf106a72964facd766fb6c2d4af2a56118541978b52a696588579be91276a0a6a8da7e97aec9f1be66b257e0b15b952162b5336be5ed1c1625bd7d4d2f68f351625ea6aa6a83190afb8951a697b1b494af96e54a9a9aaa2a08cdabca5af030a92c498a824dab66d93749636a764897ad45b37caf29654a36a75d82a65e8d8fec92ed96d3)
(br 140
(br 107 (k 6 13 0x1354945d9573358ca3a6692a631b32c8dac6db1254c68eb1aaf13096d1d515154f44d2581d7c173a3cd562d0a3689ac2a8a4b4d17a4ea9b4104d6da929973f53d41999b72f) (br 101 (k 4 10 0x4f9b69a993312746b2cc64a92d3292bb) (br 95 (k 6 10 0x182db40c498a520535535418193b36d3359aec4c94a589454cc8d6099a36a7c29a5950606599b6c9) (br 77 (k 4 7 0x1b7315e4699be5493e5d992b3) (br 71 (k 4 6 0x1061b4ea6dacc9f1b6c9) (k 6 15 0x6d9644f9f44fd5154d456dcc40fb3344cdb4bc87608899566dd1c9acbda66f95e28e97b4cdf2bee210ec12bd3e2d2872c4998eeb4cbcd32d2a2b6c43963035d8654956d534a7a9aabcb592b3))))))
(br 146
(br 94 (k 3 5 0xbb35c44a6c48adcd3) (br 129 (k 6 15 0x1b48127c03523676a6a5e9fd7d6db3af2a8aec081446f69faed36a89a65bacc4092d54427671b89634d57566c92bea8a663228dcfd134ce52d7) (k 6 13 0x5b9925d89da0c9344d512dd7e478bf4d89344dae65b6c1832f2fd531b48199a2616b3b36d36524a4a5ac12c4bb0a6dc4b1a9b0aaeb25a625cd35b8db32ea2b3)))
(br 62 (k 6 13 0xcb12260a23354742766b414fc5fa266596737222a991b3334c53ac649935073b1906a75da6624cdb8991e1be4bb6d1b2ed36698c1264b14d4d32dd66122b51335db4d9731) (br 68 (br 176 (k 5 10 0x2dabd9a7334b51d15d335416d97a2ccdfa99a689a6731) (br 182 (k 6 15 0x6ba356f88aa6b4ccd1351c5c4b15a5819aa8f1b4745f99659cdd3f28e8ecb42d5b62d4df3055652c934cd76698bb4d91b44d335f8b55752d6585da2669a355d4b56731) (br 188 (k 6 10 0x7f2dca926288a6cd329cb32221448d4b6624d122262a75da3a5997e352a25349154e6a8ea224b4b53366265) (br 50 (k 5 8 0x1515fd9c46a9aaea3ab319a5a9766ba6aa89a731) (k 7 15 0x5da7e6facc8f26aa8b5ca726aa89a73119647881cb49accdae538db2c5660d35ee7d575a4b55f46d3352d4ce639d11e2051130551599414753f18289cb5ae1b6b3538549825d9a699d05692d46d32cb31ae8d4b6624d))))) (k 6 12 0x19259ad4d337c64aa4992444cd926085d9a6c90da99306da2ec3a1a96d32a342c4996d982459ae4ccd3549965fb34699b69da272d))))))))
(br 148
(br 78
(br 104 (k 7 13 0x2bc2f5625fa422a626ab48c2aaab46a86a892e549ae0f69d91d55d0ca957c0c558f69d9512a4ab6b95e3eacc9a89746e861fc489c5be818388fe730fa438933fa5d035a896966649cc5521d52db0e63f92e32552cb) (br 86 (k 7 13 0xc922454932712da25ea938d04610bb4aa7e9aa4436ac46b599818c98b9112c5519aabba9096325a922622309034886d58e745d926579ad665358193e20665c4541549664d4b3516a61630327ca92cccb9fe44549923085ac0d17488bb58e144d5855891240d2254de45892325) (br 68 (k 5 9 0x21e2faec59b0460b341146d664952f57e2d4c15999725) (k 8 15 0x1238531a2cd6211181afca753523351646499a5a582304a9184a7182b3152488931ccb329c39a45827116e658cb5499a588cd64e4429d82649362912232d4164966aa324cd304a08e22bd622ed2225a14f051160d56da304b30d732d522ecc132d2232d9355b0a545996a40cc1649224d5032cc819666d58830511185411a4912c6aa410bb55ca7165c6d056d608c14956d445223c9c4489652a304c90e24d92325b09327d))))
(br 93
(br 86
(br 84 (k 5 10 0x436829886138ab21ec69195229526249ab2874441c511b6a7686a632f) (br 92 (k 5 8 0x2ba9a95d4d4b248d355464b0326a48cef0d0ca969364b47a6691a234f295) (br 76 (k 4 7 0x40c5f99b23564184874bcb181a1a93) (br 88 (k 5 10 0x40e6a5983c8ca96cd57a4b52b6d17b250954d5118b967550cdc8a82aa89196a1f0d) (br 60 (k 6 10 0x40d352cc15c692ad2230a5408dc8db4df1f541488c2bd1435d469dc40d52a459be5ad4522a08c30d) (k 7 15 0x21a5ea2e5d4348b2292622c8f4c8a1b2d1952a11ba1a673540c93438955fa449781dd6e91aea914a97f4125a2f9224365e246b221a4aa457e6125eacc444a91b4cd2317e2565f0322297c5c2dcab4a90f0d489c4cd))))))
(br 134
(br 129 (k 7 15 0x1524dcbd3f2bc2836357551c6b3e546f654541b494750543141a3abb2f1b96f4fca3cbcb65c53756d354ed3f25f415a8a8d0e42b917316d89a19369a92146afc13fd5d468eb1a6a4d551ad947545414d5632fe46d7) (br 157 (k 5 11 0x32cb913f58e8e6dab3512a2a3a4659a6c6de2459a7f3512f5654727ec74324653a86b7) (br 161 (k 6 12 0x27a2e3b97ad316363d4e6f93e58d8f27cbe2444c9264fae69e27d0e4752adb1b691acc4a93e6f9b6bf) (br 145 (k 6 15 0x2b6a791a9b84f9fc71a3d44d34d4a924253d5b2fac6a70fe4fa6c26ede4fa1ecb0af27d0f4aacc4d61ed708da89511637b4da6abf) (k 0 0 0x0)))))
(br 152 (k 6 13 0x19a5f6c49305f96b6353d696c5458b85899b4f9ac8c17eba5e96697ac73b2be5ea9e234bda299a4d69b4328a88a7f33) (br 170 (br 74 (k 7 15 0x9aa66a18fc9aae31b51c4d6075d173a3a8699c844d636aec5cdb11b1ce8e8b95b64e46b196fa1abe87a9e45e66d719a29a3e91b3348c45c6e4254aba286c7a23636c62e34db6a713591a669da2ecb0934689b3ea3ab3) (k 4 7 0x66cd55d5fc0cb317e53966db)) (k 8 15 0x1354754d11aa6a3a6688a42e744d65aae99a8ea9a65121234cd9aa9a8e9f41b747968d72ceba228db335ad534b22469f24653b6d032ce6a4bc968b38ea9adb54db428e4bdb65a66890cb446db68a8ee4453d0f9aaba1e9414869a5b63b8519a1522ae249757521968a1b6ccb286a3c0d3b8ed8429cbf99a76336462229acfd455441593e99b35bcacebf0b74d67e99a46d781840d264cae48923abf29db62ba91a768d47566166b1304915ec943263a36d110a53325d5d968a1cb54d2871d33488a3459182149225888a4cb5c96a8aa6a3ab311a7db68d74b56528e4ba3a4699b6dc891d1f70a23a4688d3eae481a6a6dafca71ac99a06d72066d88d2f6669dace4a95)))))
(br 73
(br 101 (k 5 11 0x7f214b726c4d6466da5eada7e2b45d4b6665356d2b51d8daa45b92f36d52971234be1ad3) (br 105 (k 6 10 0x4352136c8191d43d563d9534c54740c64a3aa3d0db650d318dae4434a39225d4748d5ca6c2e4b14a91640e5ead) (br 109 (br 111 (k 3 5 0xc126d0d2fcb3) (br 96 (k 4 5 0x2e4b511eab286bf286b3) (k 5 15 0x5f9fc9b023d3f0f40d1b5ca62aa96a648b94c53653966a90d129c892d46891287acd5297))) (k 7 15 0xa9a5e2552599c0c59c8c81aae549352dd5e6fc4c2862b736af1aea937e0610357acca991a6c37e6aaeaa6878b915ed1304b515aa18d62b56a60afc5fb7e075b086a0c8f475552549b2cc35ababf2b606ad93324aaac0cad89aac5f8c14a8b9548b695a37e9a92abb136891326cb99085fa264a962ad16a60c942a5434fd5e6f9255597ed10bf2c6dabcacaaea6a92ae6071b))))
(br 83
(br 105 (k 7 15 0x306aa929122c95398a54b90651c459aaa8644af2b08cb2ad1b988ab5cc5c9895665acc66854a6b4328e64a3a8f2cd72555125355d33662474b592b6c599624d95665a3626d1b5cc842d290ac74f36e6faaeb1cdea6878cb8b98366cdaa62c4848ac52edb1b75b15a8eaae8619a8b15a648fe57a6ccb36e470d) (br 101 (k 6 11 0x1cd236f21c891938126c87a3a8523a4b51d4a979568ad2f66259a1aa91b6908b354a5c4c551448ad58932cd) (br 109 (br 111 (k 6 15 0x2c48568d0c24485a1d8468ac232a3c6b2cc968b92fcb38e9c47d225552baa699a5ecc4215725f97a4185c97b43b1aa659a470d1625c97b25) (k 5 10 0x4c47d50cb52cc648b35a8d1254b354a5c13f5cd0c9517b31555529289f4fd9b1b)) (k 6 13 0x2f4df58c143b8aaabfcd4b7989315ca4b1b1164890f5a898b044b99a5bad4df8daac2a4bd48637231be4d5332dd9b458398c1258b241b3657a2e46a188744d2f9d956b3))))
(br 63
(br 68 (br 105 (k 5 11 0xb789a5e66ab4b12649712e458e643a5448a6ccb) (br 96 (k 4 8 0x13e5b97e5cad2a096adb) (k 7 15 0x68a144f17217c732e56e4c561554d12e47327d9623ccb55936a9091996b56d936970db5c97a589a25685926cbf16e3d9365cb5cad5ac0c43c9765a265f93626cbf2b4b181b34276db5c9624597e5692e2c4bf2b5561534c5436da7688a268dae536df))) (k 7 15 0xfa4aa1adb10d4956a66a6c34e1a3ea4a4ab2c6d88b92a5a5e92a86afc0a6db0fa4caaccb4f91e4d864a6d0f21cab265a62ad22156d34b851cc981a628da6cd313e88aad5e06a98a6c8f25cbf2f4632ac4d92ed36fae440d13558b720c8b2149f25496aa5b665b4426c952648b2de062796f4bd2e8784d51155c0d232dc4b932d332d9a26c4db4c40e6a4fab2ab345bead))
(br 58
(br 88 (k 6 12 0x152db15e4fd2581a6cab0c2549823e8bd1f64a98887b4e1ab321a92b2c4d96d5352d4950d6987d2f5214b5be48487c359ab90a92dcda2e8fa8697ad104b8da3c8be6fa6cb9699554359aad) (br 102 (k 3 4 0xb919731304ad) (br 111 (k 2 3 0xb326cad) (br 96 (k 3 4 0x68d545ac752d) (br 105 (k 3 6 0x4b5254355532cad) (k 6 15 0x27cab17c870de1e33936a91b66591e5b936730ab2dcdb5ac0c68a144d8889cc5526d528b0d143552911965b97a23a86a4ac8b6c88a1d6a97))))))
(br 53
(k 7 13 0x2442cd36a196e7d1ae35cb392996969c48197e6596669c34599365793160a5426c2ad7a916988b40d0d66ab45a95ed110d38a865b91a4da06568cb40c9b2fcad668b70ce4facc81afc46abe5bb5d8250c8d26dbe21c11b4baf52266ab4aaa1ecb26da689)
(br 48
(br 68 (k 6 15 0x2cc8eaacdb25a468f212f2d5d55d476c24b48dc895a98aaa86aa4569665fb7c5f8996d996cd11b22cdb5b93212d472b4c1558a6a4a86b6c8b2acad59996d3) (k 5 11 0xaf304a91515799a60952ab15a8b1825b8d15499a86b6c60acc2acc92b566d30bd5499acb))
(br 43
(k 7 14 0xa916b0346cad43c5aa2c5a9724a9365f95a9111a36d6a971562d4a96d92a2ac955f9ae20d1d35d66c104d92e9120d0f5c96656b4c6b97e6095acd0ad559665fb7c4d97e65868d352d2f50d166772aa98c455226c8b25ccb668bf6090f325be26cb3698df3355ab1)
(br 38
(br 88 (k 7 12 0x434df599a25c97edb32c4d8b96da366584bb6d7b4ec54a0669c6ccbc190c35cad2fd36458d722cbf2e5b66999632c5f5b1b6304af41916898d12e4ad818a9305662e4ad6985f972db34c6dacc5f4719733) (k 6 15 0x5b97edb32c4d93246dae8e86d9969da5c8d34c8f8793e5689737cd32d50fcb90c254a9265b637d362e4ad69d1c4d97e659a656d6c45ab63da362a4cd659a733))
(br 33 (k 7 15 0x1ae598ba5e99b250e226d7e65966a19f4929b655996699665fc3425c9b6990f6f95eb921a2e97a368fad119a48855a45a6ad056aa6361ce662cc9f2f49b2e4ad1ae56ad6062dc8d878db1b64690e58ad52e13edb2fc8b17eab1166dacd822b561267313059a26cbf2ccad43dbe43cb3166ad32da689) (br 28 (k 6 13 0x5b97edb1a71b19acb1564d99669d6c2d6068d8a98784fc0d0f488b54b88b2ccab2fd821e4bf6f8c1668ad6985bb6c6faac5baccd317d1c4d53155552609176999b33) (br 23 (k 6 13 0x16edb21e4b9beab276b31665595a8db4c4bda666b2c13ea92dd96818ab46d82669a73319632da75b2066984b9067118ca92dc4b50d59b4db6152ab34e362ce761a6b36584baacd332eb6b1) (br 153 (k 6 14 0x2bc97304c638aa2ab15a8b2dcb332ca916656b4c3896e46896b45792daad4c468cd5555488b56d1b1a25c97eab608cb66865cd4b345da689) (br 13 (br 88 (k 4 8 0x5fa6c8b36ca1c6cab32c56a1eaa996d3) (k 7 15 0xbf26cab32cd30b581a1e8d8b54b97e2ccab2fd82668bf6f8ad69d1c6da466989b2acb32fd2344d1b34e8fab2066f95665a36879a619a97c0cdf44d1b43c56b4e8f971b6698db26cd3a3e0c37cd7558d74d97e2b56335d1d43eb76f)) (k 6 10 0x1be9b36c8b206ab2ccd32362dc58ad6062ccab2fd82668db6f90336cb3166ad69a248197e25485689725995a6985a98266c0c60c6d0f136df34d1225))))))))))))))))
(br 153
(br 93
(br 92
(br 166 (k 5 11 0x13509f4fe86bd9a69ac8497c5c2a269d1d414d64291a2e87acc585514c642a9) (k 8 15 0x152bcd1d414450323317152bda8645e334914350692b09475857145e3298c844651a9699a5054b237494396d168b8d6d4f52cc640ca95582a65f5b1aec2af34b8b9679d8b3a8cd44ecabbe8b3afb172aeda29d9a45d3f233352628cc865b6512a4c4699f6fa0873aaa21ca3497a3659e2e4c93459d4b8b976da595792c4bf102a3cbd4b96897a971723303296a956d14559359092127655cd53e2433554606484516329adf49aa9658db469cb56725))
(br 136
(k 5 10 0x15122f351595685699b712acbaa966692b179ad256120690966699714854752c569aeab9ac9531)
(br 70
(br 86 (k 4 7 0x5a95281102712649112a5fa9731) (br 107 (k 5 9 0x15191a5a8dd24204a9aaa8a9ac644d4b727582a890248c948ba7f31) (br 95 (br 72 (k 3 4 0x2063e90325) (k 6 15 0x8951d35a4a5f51535615152d12b1b4844098248d47a8a429aa8b19292305519aa4226b3b40c94224993262e9fa4331)) (k 7 14 0x121144792a48112559994438409531953a0c1255b66ac9204c1599c404159c859240922609f448d4d90a9666cc44393e21c5d4c4cd53a244495222e8725c5cc6b4392f2f2621a9234d4930e582388f24092318ca721d32af26a929234d6328ba429f2aa60ac298c3d6695))))
(br 180 (br 86 (k 6 15 0x9aa368bdc439565a1604bd13534d66818d34a8972557ab1505311264952d2d4cd27512811252f66a9f8a1af2aacd5232f4818b9674be06911a65e891c654381a2e99) (br 152 (k 4 6 0x334b31178c941a1cb49fd1525) (br 140 (k 7 12 0x90a2e9d14e4d13a8913a4489a6bb044489a69ac4c18f66988925ab353996955b458925515326092a2554e6bada7d08ba9cd7609474bd1722f235b5254c962cd0b253d594ed239286bb05712c5219aa8abd) (br 146 (k 5 9 0x1031ae59891324892d921bc96d2f7273526b5126ad3) (k 6 15 0x135544d325ea7c8d1b2468daa23263a9c4591f4cd90a8a4869a26a69aa32329abaaaab29a6a8c84a2c6e9250cb734f3a33a66d5545c293545d1b43eda9529361))))) (br 37 (k 6 12 0x1c5372b259aea5ea2e978912f642a735c8bb2c58ab48c97a2f51722e4e89d48992a74a94d494bd44a0625519225ae50cd3162649125ec65662f49fa5e892c55b95) (br 48 (k 7 14 0x12d3349699aa6891c851721e9da2f2d242b8a2e81d3460b36aa951f4aaa0689054d554d4b62e5ea06ad0b3962b8ceeb259d21b0a2e334ad2428ba9c9fa468bb2ca0a468bd6eaa4b521baaca2835951d035d51759e8b190ad5352f8193f4bd665e81af47cac654d90903a89a7250b13352ab3a4268ca756e323264b35) (k 6 15 0x8ba33492b531090a96755e48996afa40cad669492b53b5523687ab24b64697db496d944b5515b52a56a634d12d568e2b0a628cd142f6322f5035b9a725)))))))
(br 73
(br 105 (k 4 7 0x444a98c6b39033522c5492a4599721) (br 101 (k 5 7 0x971cd6e9ab44b325aaa88dd4ca8cd69a1fd0f2cd5652456d4d32a9) (k 8 15 0x2cc18c879a8af43c6f534870e29959a2c17e5991713a69327b1315952555642b3955a4aa60c656dc42d463899534d9ad2c5366b5b15227e5ac3c8f2fc8b59aac8ca6a2a91a5a87524b4d21c99458b72a4b6447362fd4f4bc9aa8aa3c446baab25a58b35044aa4a56d34993d947255552ccbf2b5564445366b25466b70312a40e5e90823abc599ae5fc0e9a206a4d2f0629b4b1ad8322cc61666baa533230b99094d6886321e6a16a4bb44952a5571b)))
(br 78 (k 8 15 0x344554633588d9dafc2fc8d35b5c5e8b52b4d75f9a24b8d75ba2c579ec2c431a2f13688d13e91217ad1334b74a89127cd73357e117898fac1182cd5395a554ad32a4f95abf81aac44cd7295a25687b4a84ece6831a23e9d4550b79d87134556a5a7c2fd176343c4ca2e45b5c696089d8f6a1b4417e81ceda25e8f719234a9579211472b497b4aa688cd4b4b2a88d0c17e479cca56893244a356ab31124c890d54ad34468d154d15b954d441956324e64bd67534455243c7113554d116897a7f2dd6acb) (br 68 (k 7 12 0x40c50d664d1747d2f4d7206b5153a6a6a2e97a96a22a913e4792e17acb45b342152f43d668b8ab2cd52d3061445522a519988fa07b3990e45aa49710eb527d661cc972d55626a43aa441acc97c5da6a7) (br 63 (k 6 13 0x68abc972d445a2e344ad4fc4ca909aa7c812f56229c73254d727cb9549224b86897a54a9d6acb097a36a72ac53a2e2e908cb5eb4c2fd3b5796e2b49f559224b9525a8ad2fd1703) (br 58 (k 6 12 0x232ab2a4b71528b0d15496acb2325b952b310f1f56656972d31164896a4b94311aaf071a88aba1ad44fc5543caf21d163daa5660e648aa4cd6588ca92b323292c84978be57c5da6a7) (br 53 (k 6 15 0x1824b91957acc8b16e66b2c9aa428bb4c2fd5e6684392e47b44bf0e2cd304b5559165b99645d212f5a64b47d2f497a1ed340d66b1) (br 48 (k 6 12 0x29a5e9526698256aac6895a8b1194965a5e952b309554922cb0833250f598ab5c91756b4c458e64892e2f48ca86cbabc4591a64aa56609f988b259aa596167351072145da6a7) (br 88 (k 6 15 0x5ca0cbf2b4d70e642aa28c88b669224b8af2fe065a8a760952ab15646cab5c95ad317a4b4b79d956232879c4472dd1652ca5d3d0f2ada6535114b552b30e64bcc943da64896a254d144552cb) (k 6 11 0x3349732caf34c90acc669824b8af22c972d566335962cd1769d948da96459212548727c5bcec8b1ed662a5964d117698cd65864cbd5913f212556751))))))))))
(br 93
(br 173
(br 107
(k 7 13 0xbac0d4b9ac5d0d43c2e6064fd4750e6aa5c74cb159334bf818cda1c6c1174ddeca6cd6fea1b1e50c8bcd45a93a3db6d7e40d17a7854aba5ed054550e1f2317ba497b86a6a244b543d0d6d9972f1b68da6a5b4db545359192d57d4f4fe0725)
(br 101
(k 6 13 0x2a33f4d51b277632374b0c793e87db487a929dd4519869195e8a7af53b9aa2f2321a8ca6a21f0d4d6469316f4d6462f74b97abea78be878b39fd0f4de36d3)
(br 95
(k 7 13 0xb1c5ca1cec18e2f230a5acf2364e2e8b1252b51935a86244b53e84ed0e4991c46d191ad0c489f52a2cf1746c9ac8d192c8ad5e56126aa8d24aa8fab3c9519458589327f2daa0da54531c0c4dd3b819034ee864993545e469f25e4bd2d47572525614a9234752daa8874ee4a286b1a467f51632db)
(br 92
(br 134 (k 7 12 0x1654ecb2cb53509541b42535254d6db7126a92a76810db97a6e525194de469daba92a9b8111748e6aa1a7e21edb33677512469d8a692b2321d2da59234ee5e4642d64697a5a416dd044d53f4ed2f28f194973e34c36cd33aaf27fc6857c8d0336ef64b61eb1) (br 62 (k 5 12 0x184b112548d1147492d74fe6fa1edb276b1a469f27641a471713b928db5d66b03) (br 44 (k 5 10 0x5966aa6db561495c10c39d24ab0e2c8b9239aa22a4a4aa2a9b79) (br 26 (k 5 8 0x45c43a76db18c31a2e9f93f549234bcdf6d8db81d0c08b436d903408db4bd5379) (br 195 (k 0 0 0x0) (br 65 (k 5 9 0x6fb6ca943c9d857d9e0659c7731a2e6d8db5491c819b64095379) (k 6 15 0xdb40cd348d3b14b9aa6e978336373540cdb26b3f43d1114b9aa1f1d167819b688a1f2d48d2fb6d0c9186da7e8ba076d29b19a186cd779aa4697d0ef3bb)))))))
(br 77 (k 6 15 0x9da5f4319a830a9978af1fc9f4bd2a66c8c1de1a9ab4c545021293a5e926286199a6498aaa1b9150c7d919fd4f2472f17a9fa1a5f37d620df21d62352061f235320d49144552ad) (br 74 (br 83 (k 6 11 0x9a919234a9868fa4d48dcec8d732368792f27d0f91a7743286b994c91871204c9869524bd4f21db6d3) (br 134 (k 4 6 0x81113411c4a92820d6e256575a8a4410522b1) (br 44 (k 3 5 0x52d04811124ea4511) (k 6 15 0x9134c5f246c9ae624767334b14d511819266991c34d03aaa4a111623091b45d23aae7481ac669e2c48d3b9a97a8ba7e8193545d3f40c234329234d7348d3b9aa2e10e9dd7d8f5bcaf53e066b)))) (k 7 12 0x8eb6d2d4bccd17a97a764393b5052f45d2d265b64d45ad459b0d0bd43d9a10e7f2a5456dc6436e46c9ae669c9421d22409194c8915891b48c9aced1623a4490e494c29113591925435a68cac57a50c6fa7657a9f238b82355e792444192646a2287548cd03b1c49da0cfea7ac606ad)))))))
(br 178
(br 163 (br 95 (k 5 10 0xb358c8ccec1b67f8ca234313bb1a871b1920b5ca9059351532465431690d515212883fc367723) (br 107 (k 5 10 0x2bf7b58e5a9fa6b0350d1b11bbfb1e5ed4b97a9f23) (br 89 (k 5 9 0x16334c6dd0ca4aba43e1a2972f46545a68af26d7b2305cd3c9e9f9455793f0324698a4b3b) (k 7 15 0x1b64ca76464b55ec8c465b6aca5f431196d9169ab4c4ee1a484b133606122b11223f083539267517762c73287633f8ce58d4f17d4e99236a1aac9fa9e6fcedb616abdd0ca1a77234fae46993b9184ee1a98c65512d2b9b1b434d4ccada1dc833d8ca8d2066d8eed35c97a9507f63d6f53caf27e46a19a60ee4fa432334c50cea4cabf034ed729b)))) (k 7 15 0x5553549490919154b5c29854866292925b8d34aaa8b7d29b6d24aa4d74c6aba256da5d2aa92a624d49f5a93f90b344fd1150521aa8cd5266a4bd35929214bd258ca7448d69a490f53e3231b2343d69466829f8d74fc91a450f5a66248e6a9294b4fe430d))
(br 183
(br 168 (k 7 15 0xb35cd63306b3a6227e8bacf83263a343d064dee6b1c6c9b8b326f0d45e96b1b4c1a73550531a5ac697b6c505379088cb6e5e98d0c536e6ac859af6b38ee5ecc7830acabc9ba387f51cdfb1a1f4d29a92e9e1a287832aaa2a64436c74d6da6a58c7f37caf8bc8c8ca1a17e97a4497a64a9569694496951486afd2a2bd2f126c1a46458c6bf4d89aa7f0d50d72514aca4b2116d66495af03) (k 8 14 0x1265591da5cd563223492c6599a621a6696f2104fa7ac640c651da1b6c2cf431b65eb4e6a22e6e928834d67f1b14e5f9432dd895ed19119a092298962998685aa1e56522b4943b0c357b5769a18d5654f0d534a1cc450d19565669515959a6ca6afca19328cae6425ed435746995eb326cad5ec8c58cfe9fa5e5783ab064cabf6312d3f53c4a902af5c87f1dcb72bc50d0d5c4ea14f868b275c1932afae5360ee4f4fc465434d642a2abd6615f2654d2f4fe57cb51b4fc2bca25ecd5af03))
(br 188
(br 163 (k 8 15 0x4c5615549da471924725163668d6979b6a58bd91c3450d638d9635ce9636c8daa5a634ca94d4a7d7e062a4af27cb15364648d4327d031b686aa676b919a0ef0327ca92377157d4d4ed725ea6c919b636e8627caf81903b88db48d3f5ad4340e9a2344734c9b2bd7a52c8ca8654b6c87ac676b32965497258d4b48c91af448cfe9fc0cb35890352c81a1a2c57b239784493b0366ab44451d26b2181a6292a962bc40d83bf9fd4f206a7d36464fe36d716658c9f0b6a296ab39da8613f8358d438d850d199d9624eb6c8b27cb348646bf) (k 8 13 0x18d5f5753356d574b4a231d29aaea8b311ae34e961039aafccb35e3652d3791c945554554a431907132d22246895a8b535d9a21d21549232fc8926cd72cd630d12330f4309e92adab335e3a0f248d756d4951a4d4a92624d0f51da68d7669175352347453e3a87a628ba473b86ae4a19966995d536469a9231178dcfc87a46b1cee1a58d4b24cd348c919a717459835d5670fecd4be06294b1598d716a389e481a1d52ad))
(br 193
(br 168 (br 146 (k 5 12 0xa6c355535e3665a233f4c52f21a6dc8c6c55f9fa9aaca46a4a5f03) (k 8 15 0xd3afb3b2471921eb0c45414fca5ae252e228da069fa83372fac4a1f3104dd7fa0a55114eb5abe99a98c846d897c66422372198d345692124331aad7450559534cf96b3b8d9595054d50e1e31e52cdd198b93735d6321e5a858c3cb55c97359ed3412d2a7c654991891df53b51c58d7d2d6468cd36624dd4f4fd3115557683435654d40c5394f5c996a48a7524b9a18cb9bc8e430d1ab2e4cd2fe1a6d86fa1e7721a56aaa599966115ea7a86b9ac2c5966b9317699d8b3ad30d555194ee82554a7aab0d9f891a9286d0c2e4a7a1a9eaad06424fd0359cd72864ad24beb16ad4665f1d)) (br 129 (k 5 9 0x8ea37674650d55453c9e9f93e57acc2a61aba91d4fedab0aba1630d164b396ae4d7) (k 7 15 0x57cb70959090f0d74bb692f49537bd8a5db429cb397b1e5f93f7b4d97b58d0f2b56e58d7b2c66faab218cc8c2e6425ea9648db6d312f36d4fbd8bdabb234dd2d6f898aaa59c84a7aba5ec8e1f4315521f439182fd3ec7c34bd4866e928832dab5abea4abb259fc6c86a3a918b1548b1af6919fc5ea7f6915a59c3e3243e8636c9510691ab56f3b)))
(br 198
(br 168 (br 157 (k 6 13 0x15a8cd5464acd4316a48c3453a1a5c923ad2aaa4a6a2a49186dd491a32b1095aaa3286941599432cd355cb6c2470d555433f86eb496a58b35592332f) (k 7 15 0x26aaccfcb98b3cfebf1b24a8b8b9c3481d56373716b59cbc9ba3a97d8c68d9186aeaaea9a242bad051956545535179ba7e889415263a2b5195265f431b6dc955b491a525192b44a95b454972a44549504b5d15358b89794e65a6f194969b23)) (k 8 15 0x53c84c9ace87accbd0b517f1db1b6c5684dd7d774de86d18db2f5a64dec71b21a4364a436c6564db292b0a1ab921a4fafcb3ab6861631943d612c31d495673b2822875d4b692506dab0a3292826d3321245618695a4356121b19514ad5e8b158496c869a5255d436772319a9d9354b53ba18b24eece264aeaad3b8692d4751146c96a6b2117aa0a32a7a9b236b88da46b13345ed5d4d61ab6cbd11568259372f5fd3f242a2abc9ba7d6703))
(br 203
(br 168 (k 7 15 0x5cca79a96669a834b1a72f28e5ce373726f63172276329ba6236e5f4308ea6692c2ace2ab1d909b986a6a2869bc34a0a5f214d69a26f9f6bd8f37e2f231af474af5fd2fbd891a3a97dec9246d235aa8a434db8785fafe97dec4921ab543cca50d3145d2f17e87c8d222c687ab2a5c36833b24a4dd7e48d3758d474f93748d35c79374eefeaf8b350e5f03) (br 78 (k 5 12 0x206499365496e951f440d1ba4db490a5f61207190b581ab525) (br 88 (k 6 13 0x126c5acea1b6d0d40c81a46b6a7c86a76812be97b5c465b64093e5352d9091986afc9aa1a81ab425e5e5f8929da1eb3) (br 68 (k 6 12 0xa5a06baac68de7cac8d217b816c502b89915c52288dec5364648a228dda497b1eaf8b35fad446e6a27cb36dc3c6d8994952d536464de364be07a1) (k 6 15 0x86a86db29b2324b1b0ab8cac3030a93f8ce5595e4ed034f89dc8c7334d4e29d060a67f20cab2bc9f0e636ee6a7494bd4a892c850d40cbd4d8db2c64dc8d034ecbd5992f57dae2072f52c81b355a75)))))
(br 208
(br 168 (k 7 12 0x548a965acc9ba63732829893197b4c4c5265053751da71b08d9a70d9ba5f630c2d061aa488cb6e5e9ba634311b5666e9298b50cb397892c3643030ad465455063a98a4a25ed758ca1c34a3a5f2140d354de9a485032b45669adcc35255153235c9bd8e2f23) (k 8 15 0x172a1a3321233355241ae73b9ac64d4a95991d69886a328ed8cdf09e3f9bf7ba1b6c4650d5de861b654ae4ad69ac71b2424a91b46567568a793d3f242a2abc9f598afcd51d5cac303242c0a6243541485194c52d51525162b0a624c6434d2ceb6a3269f2cea485313355d4b54514958b0298a434d288b1245214c4b919aaeada96a4a5ed191852d8692d495452697b2d5124ee54b38bde56da8c96369f2d3250ca5962ad21e57936b32f6c7a86a7b5d7b23))
(br 213
(br 168 (k 7 15 0x13765a4c87931505b64dacd2f28e86a2e97b4c23b5f4354d5067e9b90d5cc9ad9d31499414dd4769c6d6321aaa94e8da6e9fa6297d0c2e74d908a6c86ba4dc9bd35a786a6a53d638bc8cd18aac7537585194c56633ebfc36c62fccd5752fa1ceca18bf2c4db49591b49752fcdba28b1172db48ace978b92829b9af0d4964303) (k 7 14 0x50cd321a988fa6992fa1ae481a7eb997a952065ea6c8db5c27d3f9089f5aa1eb328288ab440d1b23323cf93540d1b4fd6a2e35d4652d4fef629b2346d11b486da1ab94fc9fa9cb387a2491889256062632d3354d0d49aa5a98a2291db5252825eedb0d5c93f21b035689727cdf43d6650d7eb114e5f93b48d038c9239295a9d))
(br 218
(br 168 (k 8 13 0x538cab6a82b326f7322ea0a624853197b4cb3a624d5314dda65fd3f50486cdee71b1479ba5f630b927519a088bc6e6e292db97a634321a49572556d24695d48525caa6a50d2550490cbd374d69a50d3753c9bd8e2f2322eb8a9252459dc4a0a3317aa9559f8b92f648d2541aea6227f194c69a48c91dec8ea630f04f5c91abfad48ea629186887ad3552e50d4c4a4a466b3b143979674bcb935d222b497decfe53491c344bda64bedacdb490d58549465252e64303) (br 78 (k 5 10 0x14e754a93256a4b9511949642b0d3416cb14096a87922b0cec8ca4abd) (br 88 (k 6 11 0x11125a4fcdf569ae5f911b49fc92a22912622cc958c89b50e1a9297e535712ad73211435a57259c3cb5) (br 48 (k 5 8 0xd31192da2369111b4a44b892288dec50d725994f0f0fa2cd2a6b88ccb4855c9414455a75) (br 38 (k 6 12 0x152909218ea1ab8a4a752aa4347d2e6425a56d4c5412265a8ea4a9923a92a6abd0b9496424fd4bb0a634d23292ac22e6633b) (k 8 15 0x13534c4b54d8ca1a8dda4496e2c897160dec91a868d9a692971646f6b523698a5e8ea4a912765997a5395b0f4442bd06198a6399a629b2123486a631934ca95c9734fcc0a22b92f52a50cd328698ae53636c5aa1ea697b2309e9f93e57c0d3b598a5c8d4327f0346dae2e281644a5d0511569d48c96698a4a869314650d495ae2da8cac298a1a92e55714ed72568d314d8ca1a8dda4a1a3669a4ab5125b8b222ad7160dec9aa5e96a6292a444ed725995b0f44512250a72ccad5e88ce05614c676173214c69a39))))))
(br 168 (br 129 (k 7 14 0xbf2872f0b32b4f61bb8a4bc55214cdb6885335a6a0da44bca956888a824c96254ab52a5ed3650d726b9fc92a6a5890d2e4d76daceaca5e91232aa9ae35e4a5d52f59d5a50cb35cd1486a4a525256b8a0a470d515354957321) (k 8 14 0x32c539474c6da27db343d2f65a82b328ea0a6e98dcc4dd1d4862ea0a624c65ed31412cf4d9f931af93f57e6e57d3751c9f8919aa8f670f731498afcd5412be8bcdd4769c6c46e6e97d8cae93aaa8aea928bc6e6e9fa3a36e5e51e63432aa17e9fa0d7b2d50f8690d536628c93133e246febd96a4fc36c65c5495750d2b30fa18505b652541a597f1d4c48ea1f2f2824bc9f5aa8b1759cec4de1a36d215c955516d2468aaa8a92d25675745ca628cc872a9a9632869bc34a3a5f214d69a15e5fa9f0d21b5d1475ceaa8694b61e3aa7d24aacd67635c4ecd7bda36b3a9ea5d5403e3d93f9f13d7e3f9bea7d8e2f23)) (k 8 14 0x48c4751960b22b8a237b2c634d23cfaf691135a5abe5f8bf8dad44fd0d5c93b5995b0f11948606a5a228da4a919354fc87c348ca1b0356891d146fa7e4fc844fa4b0f5991b50d1129b235f9452334d26b49494a09230d21a668d458f3e48ef6b4a8b6d1355250d27ada4d5cac46092288853a6cb74a881966a6a544d3892323688d26da276953eac228a87ced2340e322ccd720c9346d239285ac0cb32a55a9d))))))))))))
(br 88
(br 173
(br 168 (br 151 (k 0 0 0x0) (k 6 15 0xb586d0579445193445061a68a97555154921aa2aab374fc526473b09f32469d5481b5e365553b91a233514b32d0348e6a889b6a4a1ea2a7f25)) (k 6 10 0x153126a9cd486cdc37e3286a1edb24b3b10f6d927232a652e6a6dc4c11e9b24c54a8649b455e345b64b4934451348daf0306dd0c7d5caaa2a54ed3))
(br 178
(br 163 (br 105 (k 6 11 0x2f4db1567d246a6d0c6d9573112e0d76f3794b9792d1f4bd6f8ab87acc46ee2cc9319092a408cda9a9254d4959a6aa7) (k 7 15 0xbda9927354fc4d6a72510d43d19a99638da86db23250e3692cec46d0f37cc12324da65b65e927230d1a595752d5e878bd36cb935d9b132324aa1a2dc2648f4d89b214992548f55926af2449737d72232a1abcb737da30321e9187d40cd760a26b3)) (k 6 12 0x2ac4c525a6b4c3469ab537c2d6623d5f45d1a257849b456a9d2065550f69c3445c81b5ccb389254489f58cd74861a58cd732572cd))
(br 183
(br 163 (br 145 (k 5 8 0xdb1b65564286a074d12143503a6a825121aa9a0660db69915e4e99a49632a1952495a6bd) (br 141 (k 6 10 0x1530d5f4b95d486cdc49aa73f10324e9a26c93af8a9d55431553f35d5640cd35ecd449a269b9a725) (br 129 (k 6 14 0x6b8d73fcb496aa343515575042bcb396c353f09b22cab36e33354bca0aa2a4859c36faba92da6a8a9ac8468a429aa931126b13) (k 6 15 0x444166b3d15515264a98aaa548bd9ad4d632234b10d2e5499092f43632968df4850da1b6caf8b387843d673559c97b6da622d5f13)))) (k 6 14 0x52c569926bac70350c98843da68196b4d1749d3353597b6c49517a59a65061ecb10f1a6b9d54d79aa86554a6c8535a0c6c34495494cd2b69a2834d516c64457d266aa264b1d361f23))
(br 188
(br 163 (br 105 (k 6 11 0x3a92264b6c812a42949b24db69090225d7ab914b5ed2124b4567e5e278bd6fa1eb312f48e069a92543d7aad) (br 129 (k 6 12 0x51444cb51144d1b485232cc919674924697a4222254a0cc935e5a5357b55d212d61ad10ab17a9b24d5e4b59ab926a97a5a6b9bead) (br 137 (k 4 9 0x13b09b24d5e5fabf4b17268c3c689ae5cc6d63) (k 7 15 0x50ca18a76307326cb929db6a1b065ed4c4f9524fd1b43cc16da0c8d89b2f4ada9a2c4d63626a9bc6d73419739d835e6a9ba431ba1aac13654b069bc6d4355a4c5b9364e952b306fb6cb3a68a4a1b4d289675249b9d97b23)))) (br 134 (k 5 12 0x292a6c6cb1cc4b9aa652d4f699666da7681a63354849d90f4ed372b69b2326ab8a9b17) (k 6 15 0x87a2e21ea92bd0337e323249f2d4df689722d4df92d3434d0337e32689723d17427d1b928d39aaaacd2aab6a32a6a6a92a74599032cda64e91740d9aad)))
(br 193
(k 8 15 0x4fe9298ced374855f48c4e95b412431112f4de32b6890c8d3b98d346597240ccb9ba3215e6d96a66c6d319d9318b8a940cd3334af2e6470d10397c944667690a7e97a6e2474b989234649fa6f4d4c498912cd2b6aa4bd37484b1acea4cc434e429ba7689a4755be9213452f4c511ba93744d63465414fd2f4c511b68a5b6d2344d1b4ec8dae65cea69d9673f92887a46a5a86db2bc6dad6b1a96d31a24651148567039685795291a6c93103669225a952ab2cc8792281b6e1b47)
(br 198
(br 163 (k 7 15 0x979414d637535cd63037d365acd5378da5f4306dd0e3696a4b3b152a1acc29a5eb7d0f6d92659c8c534cdb4a8a54aaeb1c4c8ca82a48a91aeacb34b58682ccb986cb5114bd1346d23b689d97aaf37cb309b24ebe8d97ad719aad9a8b6b445792e48ae4ada29194fd2d255232ccad3323297aabb469b031196d95213c3e9bcdf2330f2f5664d4bd3348cc0d5a465454b56d4949aa8a92c6d72d3) (k 7 13 0xd343cdf0ad32da64954d6f96a1b5212d4d7669ac81a5eb1a869d8df2d6369199626a86ab4cb69897a6f034ed1b48ccb10d56996d3df9fc81a86699964d6364954d91a4caaa9a2334da189748c92a4690b34b52bca98691e37d66a7))
(br 203
(k 8 15 0x4946890f548c958d0f6995e6fd3432468ad6628c8f498adb7d1748ca4a5b5a29d103495a6ad2aa40e6a555359096acd1964d96632d532a6b1dfd6a8189740d1b6695e43d314952369c3446ea6b990636d0fa1926495434650f46d5658e765990f29adf52d1b24c8da6ca4cee46484d154d915256d262465498d8b94661f35297258989520458ebe89a5edb286a90db13d53988bd3e8dba1ae487acca4a26ad6992f21a5a5598ccb486dd448d1196aa36d0b55597a9dcd42ccd78cd160747)
(br 208
(k 8 15 0x6fc3cc95c42bcd38688ba1ad3569214950d4d59a524d14e9fc0c74d5b4992695616b0d1e93a2e84cb4d5a931924fa1e43c9f2a4af86847c650d4d5451e8ba3259a34ccd56a9c8c97d2b551988a4a972f4dd454fcbeb02b8a9331a6931ba91946c4c4b1aaf49a693323446da2a65e95ad31a66093ab346c54d59a5c4d239284eb6cb6e6cb6a9ea8aea44d1b40ebeab0cd5595b7123652d0f8988dd26074d11b44d03a687a2e94d57d3a2e59a5124aa5a868d94589a06bd9a8909b74328690a230324281c8e5a24c549225ac0cb348c40d0f5ab6e1b47)
(br 213
(br 163 (k 7 14 0xb6a1a5ed4c4d567a9c6c2ac939aa6f431b692cecb309f2fd0fa5b26abac639a362cea9d2d0f55d5f1314b46e9a49a772313f9aa4696966a295a5b551515724dd1148d2f485515d56d4b5a248491504af2a290b34b6a6a9ba42a0ad61b032324a90237d2f6d95252c929f46d9573125b435c90f5993521eb340d5ad3) (br 73 (k 4 7 0x5cc842ae3681cd440e9abe95b2f44458e9b23) (k 7 15 0x5b5370322cab1ae68972db48c91b2c2ad5a65b4c698ba6f99a56a248d916aba1e26cb369a064e90348cd35794d27535495be206ad35d9a6b0bf6d9035590f658ad699662f10f86923aaa8626ccb6b91e36cb334ccb3590c81a46658cb698d32750337ccd3595c5fd0f58e622b6aa52d0f54d6348e1aa191e37d66a7)))
(br 163
(br 105 (k 7 11 0x12149490903315255329aaf9573506a98aa4a58a529caf24cab3e8bd16e49b6cab988ab5b54da1ae429b692329aa6292c85459794d0f52d0ea7d2f5be534bd2ae1eb309b5e89743d6646d114b52346606ad) (br 129 (k 6 11 0x48d2f484bd86b35d433f8b93464291a232d2229086b9676946d3f55ca7c863335136489ae242b935d5e484d72aead668d75ac3459cd7689365996d5c95b45) (br 137 (k 5 11 0x2145a4b58d9cccd2a59316a54d14a2a4b5706095f35485532a55654d3659d2d63) (br 145 (k 6 13 0xb95fd8fa6a8219a879be54d35412886fd34eadb1b6a48ae172dba6a6417f1b4daf49321e4c9be6097ab3) (br 89 (k 3 4 0x21e8cb7ca9) (k 7 15 0x11b24a9a839b5c9b2e4a76d84b94edb22d322369b5ed4d731254d44c97adba9a0c1534dcd5378da1f4324c37d0f1af1ba98a9c6e9646483b982bcd75de6a9bc6e86ab01dd366dc6d314b68621aa2c6ec73b))))))
(br 83 (br 86 (k 3 4 0x21a8bb4cdf) (k 6 15 0x4c525065cc54323cb36493e48a1f4d131a6df45fd0f988a92bcdf8c8f45d13e87afe20d0f698cb2cc9b5495f0d135aa8cb4f8b949592cd)) (k 6 11 0x50c6bc0d2315266b2c40d5a65b4cbe8cb4dcd12e5252769a48eda484a9cd4879aeaac8e1a34d5a93))))))))))))
(br 105 (k 6 13 0x46c5aa9654d258d95657d4d2ad17210a92254d45956a4acc4489e548479d51d1be910eaa9215720eab92ad1d668b9255256484aa5ca9598934c4894956adb1b6d9abe49951a6aa6224912b55735) (br 109 (k 7 12 0x44c93429531b13b2f51b296b994d3f24d135aa2c52d1b04d3f24d6a4fd669715b9fa968d91689b3496ae69aa3664d1b2364306ea7a0e860bd476872d4ed1bb1935a98266eeb1a9e9dae4bf11a54af6464992d4d53b25c9d2a566df) (k 7 15 0x10f30445abc9902438366a0c3bd0caa93e6fafe9fa4a9ad4ca9c4c2bcdf3aa4e3617e57c6e469b19f242b587aae13e5eb0489ad42f57260b3636ab057d44a92de9613caf16f4d254bd45a7613550d6a54c3c54a868cabe26b3))))))))))
(br 104
(br 103
(br 84
(br 134 (k 6 11 0x56a8c87b0caf16607687a8c8b30caf9d89dc3cdf65c8c3246491ea5518649aea32acc3588529926ba8cab30d7e90c6c2969a48d214be3a4ed23948d7588932759303) (br 138 (k 7 13 0xc94d5112c43287123cbaa514b2d0ab818bf8d90346d4b1d10e244771fc8f21d4a6d0b11b69a8e95521d4a751623a89a8eb1b8ea2227d1321d4a7d0ba2c511368fa9687d0fb1b23d4a85058c0d566188b1fd968d83acd4b14a4c989a7489a7661864a8c9d6582626964a8e36ad) (br 142 (k 6 15 0x13525e753243ad1481855a447f2247d2cc8f5191b40e4227c8f1fd7e43a9421eaa9a90346d4a8d14625f2981a1e658baaa244a52a5a8d2114665afe36b514659a764ed861ae48986a38d82ba8d96ad) (k 6 14 0x27665ca42ec44c91668f2e497a26658589925551cadbd88995665ca4c9b687b24cab32d5356d3b1164999723156518ab87c4c1f48f35d626491328c934695b1b9aad4abb1a2791a4893196a949d))))
(br 140
(br 111 (k 5 10 0x13b51c5196628d5b89a3681af481a272d13b89a068da8f15146aca471d20665a370d) (k 8 15 0x51672b2a62909455965a4ee470d15128f459d95696c744b54d2b6765ea3b251392449d95661d1eca4e4ad51d7a2755346d9214946d4a6497b394952da6c5459e9aae89ba669dc4d674ea5e48c98c0e1a4365a08e2ce59a74e2a59296f09db3ab3038e91b28cb320659b249ba1a8da951d568496069c93b46e2aa319c4551b319ed7aaf266818ad20765087a752d2b55d40d4b5992832d1b9aa5b395bd035e92f23735207658a8659569ba8d0f5bc96a8eb7c0e3ac1))
(br 154
(br 111 (br 141 (k 3 3 0x48c498f713) (br 137 (k 6 15 0xb6298e29f0a75e95a528e2468fea30ad4c4a76598c4a4631fd7a9291a8aade6b1cc27ca32bd7a7b20c54d6f4a57a9293754e2ab322a93) (k 6 9 0x17d5321c2ad291fda35192959915a9cec4ecacd6d462ce96498b128d3b071a78be9dd2d962f64323))) (br 87 (k 7 14 0x17b1ec8b0b31ae96ad917232473b14a2156a8ac6c4555a5283d9f51707921cf635a76b35ac4c2742750244923135aa4a8ea1a52aac86a3a528f2c30a5accc346d5a2ccab30e3a46e1a29cc311348e96b35e98c8d84f83b35c6ba9af68bc6c898a73b1152f636a58f733519064586b16a528c68bc4d567f) (br 81 (br 90 (br 138 (k 4 10 0x4e4ad324d7a5c4cab32c65d5c3e94a44daf1b) (k 7 15 0x13b29619cc92b66687b2cab049b2d3b56e724295669d8b3249308d4e9ecab4dd532f4a7a589d32d294ed532ae1f131ae59eae8790a3985f4a7409555a54556d512a91a56a7553a5c8c1ecbd1cca59c87d2950b1b)) (k 5 9 0x9d24494ab443d1b9caba51d1ba5af446eb6b2c748e9cc33a2699aae61a3715)) (k 7 12 0x27465c748dc5443a1e44e36ad1163fa3689af499a4222c55c3d1b0e6299fd964cc55a9690c6ea62968da2d0f918a72f26b86704c449dc7f27e361f4d74c61eab8981f4ad99a6e8db2d2309f8d91b28e8dd2cff134989d1f52d12f898ab99aa632e469dc3c9da66558b68d07191a76468409c48d99a2d66b5))))
(br 168 (k 8 14 0x535293262a9d1925352925315579224eab4648af22d4a3a8a332c3a9c53b1d2b28e9622067f2854a3a8a54291616723277034ec342b62a6494a454a53f9294ee3a86b7c46eda928b3ae325a6a8a23715535455693b2cc9da3665c8e3a5351d4a4b348e1ab51154e8da2449d5687f1d48b2763a868ad475454356a5515e296af8a87f6fa1a2525d37cc91d63a630712948329cab324b38e849c955a48c94c6d1d5a93b2d61a2771d435be8d) (br 87 (k 0 0 0x0) (br 70 (br 189 (k 5 9 0x13b2848781d4ed464590346d56b516d8e96a5eb04df050a76a3819bf0d) (k 8 15 0x2da46d6d214796f922ad0b69569da372956b049d064ced4781a365c448d2f81ae2b3ca52d0eab114652d66c9b6ad404ea44c31a64b03518a324ab2c0d822cd6abd0a5a4294d1d2f81864a8f039d897c0d3b618819be459469bd2c4a6075b2ac81a1ec346edb1d27656cb1123ada5e558c921e768da8c46d3b51a760646dbf0d06f9731d81ada608913055a0ab46e52649636d12f81a469dc756a4ec6fc957a2da2c56a2369da8d3b0337e1b89)) (k 7 13 0xcbb1ae6a9c6c51c34ab63eb2d4628ce654d5641cec2d63687925444a54548324dbf1313b46cc9569565f8326768da8c5091e7b11e49aad6a2263e90ea35e8b524c752c4ab16aa54592223c931ec732ac32513528833990e6ba8d3a20c51d46ad2e4ab24dbf03)))))))
(br 138
(br 84
(br 136 (k 7 13 0x274ad0e62ac649ce660c999d3c7358d2e2ac7358d461cd4f2dd359fb2c4a93a6695ac316211e64d2d535a87529c8f6687556b4cbd9374fc7bad856cdd6154c8f2769630cb1294b757cd34583a8b211967472aa8313a5ace51d55c0c97a3e5a84fad4fa2d50a2aca9ca4a723d9a40d4b54d2f47d3adb) (br 142 (k 7 13 0x8dd5cbdb0a6d634915141b5454e95a5554a64f049d95e2ce96193292aea28fe9d818c38d91b69dfc184ba648651a4756695a34d6b950b330cab81996254cd8d8cd699dc4792a5a95a27729295454dcab08f5292b1b2b464b2cfe14456b254e2547d2c228a9512a3) (br 100 (k 7 15 0x23c9b8752c4a78d91e2aa2ca3f1b4dc8f52d3423ca5a69744dc47a6f3b0bac6c652967447db44da6a541d50a10897a52a6a54bb5d2524a91e52cb424c75328fe28e3647ab4658a38d86b8aa61a8c875685d2fcb11fd4b0d09bc6d03ab95e1b8fe4a5354b54d5b6669d) (br 82 (k 7 13 0x3352d044d47378da7e8f89bafb0352e5a4dd61526664e4106bf3f8af1b186599462c93f1f0cb56eaaa4ccd2d9d8db2accb30d5f106d35449f8b94723286ce48ca465f4d1314368e2f2ba9443eac466b4a86b22bee26721f43e89b2d336e335) (br 88 (br 74 (k 4 5 0x1530fa4e9d4559b6bfb5c83) (br 78 (k 4 7 0xbfaa63b9fc659b424e53330fe54e6735) (k 7 15 0x5d1c451c9f3e8ea6bd346b8ea6d1af2d0b736e725252d388ab147556729da671b54caab1737a68a9ce47126e99a728cadb4d4befa0d46bb825d6746b91f914c65259cd723d3111e6b8d66acd07f9a90332d6b0d13e3a9ae85))) (k 8 15 0x6bb346d1f48518643ab4612542aacb1ec8f46d5a86a4c5a8b51c8ad434cd3495d28886e442dd476690e6dd544aa8489a5e868ad66afe6dad652144669a4c890d5a94329ca886e446690e6dd544893e439266dad4c88ad3c87d2b50d5acd7127516a5390a498cd19a6d8cd329432921421ceea9ad4eb7d0b54dd9aae87d1ae0d355194b53aa72cd948619951b0c332aaa96ca48f56dc45390a8695a3092a2b485255261747d2b49d0facd254bfaa76d15a9b93b492370d07d1956a2a6b56695a4a821d6a77145535f6da59c8736eaa86ca4eb4d))))))
(br 105
(br 142
(k 6 13 0x12f14636e8a4785ad84aea3d6f2fea7d165ea383f96a49d845a94b7d5be5a5b5499a857d54a7e2cb39bd2ca3a8a9485ed865f032726da96a2aaa29aaadd54b146cd9ba531b)
(br 136
(k 7 12 0x325551339b956b0cb464d749cab66b94b59cdba68c935e5ab523e57d3356d539788fb388b1eccb2ad462053723caba5ab4a6a2e9aaceb0ab64de921965aab4adacea4a633926f47a99b645d2f8185ee726729c9c9d455ab696cd)
(br 148
(br 94 (k 5 9 0x6921cd72bc5692abe87a5096a7527230d5a6bac42852da38b54b67253dae89) (br 102 (k 5 9 0xa32acb5284952b4a70a329ca1418a19c95a6bac4304ad538ad4b9675552a2bc890caad2d51e75) (br 86 (k 6 15 0x15b2ad1b0954bcd7558f632ec6ada068da26690d23a9925516289a5eb1aaa6b9925f25ec318644e36af) (k 6 14 0x113554db3aad4c90755aac41d56a349623d184a39921d4d73269a35c8315e588a2c89427529ac94a9b44e4c9a681434d58a0c61b252a85142aa9935d064ccca3a6f0344d2a1929542cb4819af0d))))
(br 154
(br 100 (k 6 10 0x46d3714d45e3629b4b44e6e536a6ad5748d91e9baf52d0ad29447ad6962d25ad2e3652d37a9a9f0d) (k 8 15 0x26259ac44795e7f24c1f74ac8a32508654351b12aab45d335885aa1b7151d02254970be8995e7f5eab42f55a592d22d2796968a9996a29f33c694b2050d46f364dea625c95284b5bf9331be229679129a22a6e6f9676d16749a39d4978a366e3653e2699856e9a9b9bf1b54d33a38afa8f1b23733b8a0c5bc2beb72f51e9629eb551547a98a5ddca5abcc38d85ed14ada971b898579463bd156f2cea5d4d1b99ce4a49065f55652d5ba2a1a2ae261154d1575b2ff4b4ce36d7))
(br 139 (k 6 12 0x4e4ad559394cd964dd314ce366dac456e257d0a59ba3e2e2dc962a59c92f36d06142d0a958f5ad5a6bd345f58959672569aebd2a699897a9f4b9b8a5cdd5359d314ce36c9) (br 166 (k 7 12 0x28a4292d4cd4a5ad1c9ba67551475290a5096b390ab0b54a46cb68bb392d68ead23686b5c9ba3e9c8a59990d272a395a8ca94d7979d41f9b64198f2c55a6b94946d61157454dcb48c33b94644a3e8ebd26e2062d5b70d4de5ec9) (br 100 (k 5 8 0x596970d0b3a5a26adcdc36e629cd4c54d5b511b6574bda9a6e5763747) (br 94 (br 169 (k 5 7 0x137be95b32ecb39232b4a964955bbe94b9bd1c52a8ead) (br 178 (k 3 7 0x2ccdfa3aad4523d0d) (br 196 (k 4 7 0x35d3956cb3aeab4ac298abb47) (k 6 15 0xf947455755b1634f1123a96247d374bd314954528a92df55d4b6e2575695251bdc95d169b7b6296dc75a26eb19be7f1d7425749295b714b72b47)))) (k 6 9 0x145296ad8ad1d5568d89cab47d6368b4703ad1d564b47db0a8a86d94568cd1f44e55ab1a3d4c6b99a96a1a594ab15658d1d4b7d)))))))))
(br 140
(br 151 (k 4 7 0x13f6db35135bc2ae6a5e99b3326689adeaf) (br 154 (br 111 (k 4 6 0x6dcec4e68ab78c99bc4c49a271b) (k 6 15 0x13a968faa5254ad1b6bd0bd17f3389a045193365986899b6cd1472c55bd194ed998f4fd86a9ade4ec632f4c39992627e28d3f1b54d56598b32ce51d499b9679d969a9c6d9361c53d46b4cce26af)) (br 166 (br 111 (k 4 5 0x9bc0d1b2d6a39b636d933b) (k 7 15 0xade8ecebaa8c9330d532cc54d499dadf1331aa2ad220c592b4a132451d063395a64af49529c93519224952d4b89125a12ac9294b19da8d3b030b1987394953755e3689a061fc9d0826191e5693e36ac6761424a95a968fb3b349394dcea2369bd1d7acd)) (k 7 12 0x13117e3ed1d2d28a96a4b6957451c912ce89aa6af5e92a40c56cedbe27251ce292aa6b10ea16ab49566dc41f68aae99a0cd91e96ced9ab114e54d62afb8a949c922a3aa6588a3c0ca2c4d6f0a35a57a28d4b332eb535785ececdb6093b6fd945555b5457ea7abe4ed0db2aa62f4adaaaa8cec9da1ab7d9553578276fa47a366dcedbec9))))
(br 91
(br 87 (k 7 14 0x19b1b4cc6692a0a23ea3c813a88358a2c29516731067b0963d9161fc6b8da66a30952b6069314666a9619a51a0c3b62e06ab03f97a815182cf698dca52626631a8c7b22c93399474e4d755c4c4ced6898b124e36614514b676c3) (br 96 (k 5 8 0x8314a5aa449f16a6697a892aa2852a5b51d5a933669d4a5a3655a6636e267f16a88a3a93) (k 8 15 0x931bc7f29c48a950d19253922bd1920d67f4f83a95a254bf489ae8b1cc7b8181d8a70349903558970fe6b97a64a8c535339a99294a4cab898818ec35e06a9e2c6b87f08d3e53a8c294a7256062969f5194c399ac8dac7136d84592e7324c9797f332371365ad42525588339ccc39ac68e93f4b26a8ec6d961cc8daae2654ca9d2c1b49fa996b1b44db62551d2b58612aab11e4aab42fd1e86a948e9064aa9cb112a8e9ae898189d8b63dc0cab36d1b0b58da7c58b5d1d29d46cd)))
(br 154
(br 42
(k 7 11 0x8f35c4e9023e9943d0a534a229ca5298a8452df4285464fd4b46d33475964cca5a8d1b898a5a7e8da8d5344db628456a3b8b43586cd065a8e76a99662b6a8ca5455bc64d4c509933789866d4c65c4e36df)
(br 63
(br 109 (k 6 13 0x32cab0b9d2e8e5ce7697a7e179bfad5738d9bea313f30546b7a366fa0c519be8da4c9c898ad592a3d4c5a9bf13) (br 101 (k 6 9 0x13f4ec2fe7264ccc4ba664fc4cbba264fd0e324e6a317a5890d3a913569064fa3acd1539d9534de26df) (br 85 (k 5 7 0xa9d2d751165eafc518ad4e5164e52f57cee28f6f4bd5fa999f6bcaf4cd3f13) (br 81 (br 141 (k 5 15 0x45c9fcfafe56d459fb66d78bda395b99aa62b4bd89abc39a9c648ad588c65fb5c5e942c1) (k 4 8 0x1534dd5e5f9af4b5ecadaa6df)) (k 2 2 0x2fcd7)))))
(br 35 (k 6 12 0x19b1b17a46d3366a8c46d5661966af37c3a9922a6af22d1b13a64962a337e2614b134984e9833337d661ad6f4cc93658a5a36a9a9289d1c6b24db671) (br 28 (k 6 10 0x54c58a8cc92a63b8b1519bf130c151a2699a4c334d61a8fa86b2c37e260ea44ad4c199acc5a9466099adb1339689dbe8ab30cb35789336d1b4edbe28d9a63) (k 8 15 0x4cd5314a2d4a52b4cd5899253a8c5797e5389c93f7935d566fc4c36628abd46366af37e2699a4c5791651af66f8b3a93975ecc199acc53cb3cfc89cbcbf5a87d276b3435be294b162d0d4759acb0b5a5a366f8932cd53b38a5a7e6fa8c9354eb628cb354e9289b6c24cdb2ce9630c932ce6636c2da66cd8d8811a4ad2f46da2699a36cd518ad916a58a724e36a320c4e88ea7636ab0c9adb1689a76335138db0c99986b3579532265899ab3a8f1b36c4c48f2cd4f3b6f98c869ae2fcbc9aeab898df5184ea528d9ac351627d23a64e2d0d6586f9571309f2fd6b33598a328f532cd136d93346c99b343343e4baaea3055d2e268dabc46e266d8a79db7cc62b)))))
(br 168
(br 49 (k 5 8 0x2fc2ad133f89d4292aaf15a3fa3a8694d4752adf0a3c0ccb0a35892a8eb6cfecd) (br 42 (k 5 9 0x1852fc16656cee3a948ad648ad58b7c22681ac4bf30eca2b4c38ea52cd) (br 35 (k 6 10 0x2fa9d434ad33458d3440cb38bade5f9271d16a1491baaa94c925252a2e559be2d4cd24c5192641aacbf6d8ab24c9dabd1d1b6a6962bf15ec9818ab2fd71534a58991d335967f) (br 28 (k 6 10 0xcd254ad25e92d945f5634d272a2a5e9dc744e92a56ca42d55a8eb24a6a3a948a2922af14666afe06558ab2fdb629626475967f) (br 21 (k 6 13 0xbf15a528a54ea1adf0ad818ad89966af14657a36b511758a9a2763acd2a625eb14746dafcc98183357ec2c0e762acdb2d6362a6bd9b6aeace6bca571534a58993b4bd1d335967f) (br 14 (k 6 10 0xff294743254655966335b637ccd65829636a31ecab36cff1707f94afa16ab1b28cda69921fd4a8edbc8ea9a5347f16aa35296227592bf) (br 7 (k 7 15 0x146308da3c92e2f9ae48ab4a51be9d1469da2628ccb2ae36b513b51926559664ecab89abc4bd62a6a3acd11b52c1a5925f93f3b21d4649866963034ed56126b540cdf0935a9bec92ac5aafdb64a53b1d4ab5c54d296262c45d1d51d325967f) (k 7 15 0x2acbf1294ec87518dba98a35585fa8d9622d6689ad4324a55693b8ea1adf366819569d9662b54d89abc4bd3b45d622c69a4ed394be3acd192408ad58a3a52864abc8b25ca737ccd16249a964590ebf818b1474a52fc66963035588b917818a55fa8c8b17e5ab0aab9d88bb0aa324cab40cdf0935a9bec916abf6d86dafaae99a5fca571534a5898518d3294bd1d335967f))))))))
(k 7 13 0x2fc5e97e46d5b27e97a375358d6a2a6b1d2d9a6fb6ca587317d538daac1062d592a319a51ac6419829f2fdb65cc6dd4d573b146a59478d851a37292952f6093b6fc4c649624bc4a55a8eb351328e8eaf4a3a72b1558c9554b528eaaaadb64ec4354a3ea8cb53357e36c8f1028e9924a5625fa8c5fb35af03)))))))
(br 143
(br 146 (br 105 (k 7 15 0x87d3db362cc321a25ec955486afa5ca8b1d62cbe2ceae99b474e51d399ae28b1da7d2c88a528685c912a32cc732548b25d6253c5f1ccc3538cb52d272328a2d4cd88a9a17b45a39455353194849b5cc397d4c53572324bd30d1e35d5629aad2d54b33623332b69c9392d47335e8f1b) (k 6 10 0x52cdb46ccb26665a363fad48ea523fb3451a66919964992336ea227611a667f18651a9cbd6687f29c9360adc326b9a8d538798b51e369d8a9a367f43d9646d875f)) (br 134 (k 8 14 0xa9151a58b787a8c96b7c930b5464a9518a34b85a9535f2dd51a5854aa33b58d292ce1e6f8b746646cb0b38794b29ca891a5ba86b55182594b43871a7d0d196fb6c4ed5354a86276a1aa61eb78a294aa92d7439fb0ca68c39ca42a195153458992a90a5204bdacb36771b296ad8b1d34bd29a5e962ad29ad7324514ea1d4c2bc8d9d2d433fc7519978c935e42192aca9a544d78ed2ca6a3aaca8b631728ed0d1b9c94b58c5ea9f2317aaf9574316535cbd16ac9a594bb1c5e5a2b6b1d0d2d4e652d3) (br 102 (br 142 (k 6 10 0x2a254a32a315673119544a7275464fc51b7e86db0b95191665c8c2876351a1ec314e36d2945e86b187f4e52da5a46d3) (br 170 (k 6 11 0xa1ca49c93e1fd5a266b4ab49f35d62156b11fd8d224d2464b757d4334cea2a6db4cd2334cc34691b4855350e534d) (k 7 15 0x14a51eeb594a46b93ece95a8c865a7cad4e54a27e6733ad74e49f6d458a52da9f42f5125393e952b56a59d5332ea1a3349ba8acce4ad35c30d3a47956b14470b4d147cbabea186db5d3927f47a6d94b2a46aca5214ab292a6ba8ccab0ab2e35215a69b5d))) (k 8 14 0x48c52d347f1348108b2ada6b12745cb2491a2e48d17588d357d43a68a1ae48f2c49d64ad45ec9d919932de87291be87851aa4b0d44b7a5893ad88b1124ea8c59c3c4e53ba8ad62e549256868cb7c51ab65ba86b56d8538b54493aa3146975bcbd96ea1c3c5f91664982499666595adf918a322cad5bd0f61861d6ca194d45e5a5ab6d630514beb1a965e5254d0eb3925ea1d456a2945eec2aab0b6596d2c4bcdb60cb924d4a1d56b2369c74afa3258d4745d291165a92ab11624aa25a628691912d3465be0db519fcb50c9b6e86df12fa5b4e3abd))))
(br 153
(br 102
(br 78 (k 7 14 0x4e69aa50b6cb51a9caa36525252aca0c31d6da8d29543a6d548d94e51d7e21dae43caf28c51afd562fcd7272616f23e9426baac6ba2e2610aaf4fd2f0af4fd53aaa0c41ade20d115fa5f392365b4bd55a52525139dc3c9496240ab58614f05429be8a2c8a3250ce49fa9eb78fe5fd548d8a155a525ec3d9735156818b92765ec6cab44caaa722f61e56b0caab2e6a29559616a24ed352949caf63325) (br 88 (k 8 14 0xca52a937513ecead4a9a6e559738517221c7153450de4bec655a2365cb4d5711b69aafa9464fa2faab2a6811868f2e70b350522892923569ba8a1ce49f2b4d79a8cb156d706b1948f51a7d6b6d2f2c89532e70a5c547b68b6d4d29a6d941972923cab4391b2ad173888590846aacc78b7b7a7e56b0ccb15ea7b4e9b5526e9896f53d3faa9379c8b71c4878796716e8f4c48ca855a236a352c6990eab40dae32d3f2515525ca55693bb18a527683a384391eab2e52987887916cb48d3e2adaf2d) (br 58 (k 6 13 0x2a49f2420e65c8ad22d5735596f215e879ac6a0ec61cd517478ab46c8bb4d03a18af98a9c69a06659fc46d531cc8b32c8ca42ab9a8c332c87aad031fe524088dadea9cd54b55) (k 7 15 0x15558c5ea9b3918665c3c8db5c659529f2ca92a6a17e5b95647a9e8d296aa44cd3b18464b250a873511b9aa535526a9497b259c9492f24651e50a87351359494b550b9c78ab52d0e38c961e4a4254b54d525949a45569a96a22a556846aac734fa9c27ca965a0613eab22c87b4c3497acb0a556c0d4e7f))))
(br 146
(br 90 (k 7 15 0xb355a7694a7435d465592f8182b274474b4bf12e932256629d032ac539d4892c6f68d2523a912589922fcab0794e95ab39a9c4978a32ac43d3a2e8a75697acb9a9fc4e8a6a74ad388cb3f91a1668d499295fd4432d132fd0328d4e5352915c8f11eab4984a5929332d62b7126588b115aa71169342847a4c56db8931eb02544892c69629c932b672d3) (k 7 14 0x559472ae5a222a9dbc978cf8152e9ad31a65ba5aaf3044e5865998b5553116797a4d296985458da68fe55b4d29519192de0611b6d5ec49cd519609190be3f8ab87b4c9f58ab456864cd47f26aa50a9a5b3b2ad4b19578566aace8aaaae6aa560a74232a76082cca3469398c8fec14e9624d45993e6495b2ae1e9d156819fcb7579390be3f95e87ac5a6bd))
(br 94
(br 162 (k 6 14 0x1352dd19166b526a4a96aa340c9aa323fabc17c7f43da68193557ac44e48d5366a065616b2128825192b3526b432de9cc65820a32ae6aa198c7f57a069d) (k 7 15 0x2dc94d0c5798256c644e91b44ca322cab31831b0d1328d62448fe5b8a346c8548c9c9928796ecb2cd6a12eab46c6194a4895346e72234b36ba748d9967f0fe4696e8908d448fe4e913676de28cc29c89dc2ca583350854e66a2b435c8343d0e59a428dcd562d30b7166538fe5babe6a11b9aac5a74d))
(br 90 (br 162 (k 7 12 0x15b32d272920453c4449a946b93eb1274a68269268d272b8a96f24b56d1f6ca24cc6ab4439f446ef2c6d34ea152ad536a215a49c4c49b2295196add9cbf948712726ba8f4d28f2d1a653a1e8d58851aac874449329465ac432d1b43e72a591c1cd4665a367f2da26a353b35) (br 166 (br 154 (k 6 15 0x16f06ba2c495f4a1676dec7a5f5b2434f2374313a2c5ae5bd2946e8e9cae36d13a4797d5ca22919138daa74924254e9755) (k 4 6 0x539637b152a5b4c9d16f43)) (br 170 (k 6 11 0x45956ad9969dca4b6a87650b1b3a96908b6ce5c53051ace8bfc6865967672fcb7a1ea9d2d214e860ca65a52d5b35) (br 178 (k 6 12 0x4a4fb7d2528ba72b8db427288df529519262951123566918c965a7421e6bd3d6d4fd5756d479a8ab4d52951e8652da72d) (k 7 15 0xb72c2b4a92d3253430e65ca92ce92a1393a93e6495758df59d615293e864d6d472875753ca3da54996824c73511342ad1b44d26c69d4b4ae256eea4e752bcca55a1471316989aac87b2c45cab6b6729695a7115abeb3a2faa35bd532e511a48c9b49548b9568d4ecd450ca3ed57594ae22df134bd2d43d2127e65a86899434feb62871359e9e59d75a9a4329296a4c5c9494755cad8ddc66b6d))))) (k 7 15 0x29654cd54d3251126e5c956da88b45cab499848ba8a25d0328d566b0ab29da6899967f1922be9a250ab9aa22648c912e3432945408935c93457824d2a89dbda61875b22ccb4ed52818a940cff2929a64a748c9172ad8f2525f53d0f6993ab1)))))
(br 148
(br 73
(br 134 (k 6 10 0x2470334c5a962286a32c5a6619634fe5f5b2b65ab3e25f2516eb581aac91a5e4ea7ecb0428e6d340d6adb) (br 142 (k 6 11 0x559967f36d432a469a06146d3a196e28cb954ad45a9f456e062d63669a34579520fe5b993032a56a950ab81966619962d457a8e36ad) (br 150 (k 6 11 0x7d2348999c408ab46a44548fa4696e65b249f22657e0661967564b14bda6206d330c5f3d9134590353d5b44d5634d3f65ab49a8aba19432356a9d) (k 7 15 0x2c52169c6c8dd0cab236cb2cca18fa4eb6c56ccbb3a432316f4e4a98dc4c46c47aad5b468a3dbd3f25d03a689ba5e45b4cc32cc35a5f031be81b37132067b05f21d2f81ae6ad96689aac48c5f4bda69fb2c5a94655d472844696f31899631b5687f4d425e366d91a81ad53b25))))
(br 78
(br 84
(k 6 13 0xcb4ec872fcdbaaa8b1d4d4b12da3e88d2c4dc8a22c9d6aa2aac89d52acd214619665599642a6b0d)
(br 154
(br 90 (k 6 11 0x11b4ec4f97e5390f6595645d5f1313f6dd0cadade5397e6591b232266d97e9f95eb31574fc469167256856247572bda54fc9ea3) (br 134 (k 4 7 0x56d4348cc34fc91b7caf) (br 102 (br 70 (k 4 7 0x6fc4d434ed2321ec3186a9a861bf5b35e4755) (k 7 15 0x618c33aa2240d5c1aeb1205464f1eca72f4558a1d556d40a220f5913a8f6539255e98c215622147b155025e874a1a4623cbf8d95e156a36f96d4967e2b0a2d2b2292aaa392223a94344d5655579609ae47276a9a8643e267f)) (k 6 10 0x25a811d465a3659956df1866b9222f8479677d65c64a1e8732e9117dbebd18630d7a3f956598e2af))))
(br 161 (k 6 12 0x3d9569da55455544ec7b81956599b661c746d96646967206abcec8d96ad46496a28b674ee5a46af46f965554b581a4661c34a6a3a4b50d476ca2c47faa861d551acd) (br 168 (k 5 8 0x15e9dc742aaa381a341d4e2a691a4ee3ab51be5a8b546c349da2624681c951d5551acd) (br 175 (br 56 (k 4 8 0x819965191ab511a46d5b559039d98665c750d) (k 7 15 0x1cc438a35f851cfd476b89fa5f255592f0317354d639d93b39b2c28d6a5ec6ca2a5a9da6ea399b1300e666a8e7645afcd7192a3b0c9723aa3aae061466f96325554b524ad2b36362d492a5acd89a348193b658cd89a3612f92a8b0346c92a5aa2c4d1a63)) (k 5 9 0x28c35e068b1ecb3166ab045a8e0666b0c609be66c4c4fe4aaaa8a4fd9b1b))))))
(br 68
(br 134 (k 7 12 0xb12c355495352aab0ad2751468796e156b72a606599534dd1750c489af03698b7204b191ad42a56a9aa46599f4698b16d8f66193e8516e2acfe284b125cab69af440cf622ea1b4c418eb03558a92d6768d) (br 94 (k 6 10 0x85254b50b346850ce497a630f698b32fd6f251255a8cd2d4af2b633a2ed3be8d34fcbe46cb543cafcbcd4a187f34d0a157436452a0eed32356a34cb56d5a91f4952876d9acb42d6862d56e30d1b1d) (br 142 (k 6 11 0x54d54754941023ab6caba194328cab32c755b952b51f461925518a32cd6a8d1023491a1245f67722928db32d6a95) (br 150 (k 6 8 0x9d99632ac49aa043495643cd75886740ad4619553da764ee6a164d719d6a8d21e6b922234cb2059a95) (br 146 (k 5 11 0x11355946979668d5f54d2444d56237c4694e2bd428311b3927ca3c3f2e4e54743c9f2fa5ecd) (k 7 15 0x9fde5a94c4aaa624e6da2c469a69f428e369da4629ca313495699668d155195064f9aeb296a1a6a725c950e44727c6316aa93a854d55650d4549d4ba254a12d4d20b12de37555945b986952d51a18242a9a16872288d240d553113156e3653d3756e4646d0f899794de777d23657a7eab88335d0f6997c30ccb8d88d9875729d465793b87e5e6acd))))))
(br 63
(k 8 14 0xa350d1334c972341f51351a06699972d2269da8637c9728cd32be6abd0da9c83a4690f27cd75ec9465ac6a1a268192e25cd722da6ad116214b52625ad355528689cd5256d85692eab36c8b69892ced962d56549606cd1162b676121428ea9a9722fa4acd09f22ce2928beb534db614654cecd365c34b7a2623eb20eca6944bf2868991a56cd56a44c35aaaa191eb513e56a1481a268d11e9596828db669996b508f5aa346d942958e89aa86df25c34ad4c117c5192eb92bd7a1422855645c0c458ad81a8c23ca155916d310623cea8e92a4fb6c17aa39d9a643e26cb6687b22ca1ab6ab16ea1aa33b20633503519a66fb6c152a354e766db2e1aa7)
(br 58
(br 83 (br 146 (k 4 5 0x32d1b1826f8ec2351d5a92a51) (br 134 (k 5 9 0xd32a4af08b698c65496ecd2062ada665cbc55c84699bedb) (k 7 15 0x1b690a264695a172db8ead4950af9a91a5baf447a86b0a624a8bca6247a876d6d4da8d4952b66a4d6ca2a6ba1be57c0c9bd4d1748450da667d518d9216f95e87cd6aa2d565254ada76596869bd563acd))) (k 6 10 0x6d9a665a8ab50cb5a95e6fc945a8a16995ebd2544b8da86ab434ccb5aa622436d12e548d47d2b66a536ca34c5f4dccbaa8d32a61acd))
(br 53 (k 8 15 0x236458ab6d99669a06b511a2149796a06951066b93ebd0c335da6ad08f1f48756b7c08e851f4819a841a8caf2ac8725c8b6988f5b90f156d746b34306dec28c9556b24d4b71228d1b4ad5a84896eb51b455122650b756a14699035a9be8d0acb072344d4340d5a4fa565a2d4b716a619be8d8e836e724ba061c8aa5bad45b942588ba852069d8ab4fd3b43d868d8689a96aa11622e96e850d2950b52dcc38e89630e1e475254d4554193e8d668214ab3516a4749f668be439868d2dd7aa7) (br 48 (k 7 12 0x29aaa8aa11e8d2dc9f92861d5cd39ab34699be116d32dd9aad2541476fa8c979a95e2848121495698cd46af481a262de862c897a3d31928851942ae6a96c3c929649f03d348baad6689508d2b4aa4a8cacd8e854a3442b361a10a6099b35234b72bd7aa7) (br 43 (k 8 14 0x11e34ccb8799236daeb50b734ccb878d3234b72a5062ddaecd11a234d3878a3419aebd05cb7d4625c47156d32dd9aad0cb5aa5423d823250f1b4ad5a8c91569143c619a697962a1a26ad16aa1a565a15223d6eb510346cbf5aa3440ca923d6a958e8b32acd310e5899236cbf48a1eb50d346a1432d4697962ad86832a4a5a9a4ad1b4568b2288d223d115ba14284d29521e819032863a22ca141a359a10a4a99a5acd48da34668be5cadd7aa7) (br 83 (k 8 15 0x19246a3c4bc77310762897e27c59a3489ab66ab526aaa9622b44b992591526996f4323cb35a89f11e58ab50a156b54689199689ab54327d2b2d14697a4a277432b4a111eb7172a95a890a365fad51a2d439ade54d0ca14ac742ada62fdbe15535548ab4eccb13f232fc4bb6d6a244b127c619a68d428818f645996a316a928bb2f2c55b0d060cd52510e8792eb534962368872d4928ca6d2c55a16eb11a456b4d0a21e5693e694a9372d428e369d9258193961c7455c3c5c8ca55a0c9f46b3415ac12bc9533427d0a56942669825a954408e66a28cc322691a06cd2d51a304469824ab345f2e56ebd) (k 8 13 0xab25a92a1a5eb6c4fb2c92c6c6b8cd2366aa2a5a2accd22ccb928ab14cdb32d2a43cd75e95a86dbc25c8b6696a19b3531883214872049512a8b698c334c5192e6faac8b4686d956659a6b5254ad3892d29a9ab3432d6b0d548334b52acd45a9c48d196d30cb22d6a66aa4875b1b6899a634e5a16b4d29b55186899a7356688d1be9bb364a4a9254d49a96ecd568d31546696a26a342d4ad9a93b96d0d7a40cdb868c32cc819a6ab16a5e9355359b1b19a8696a4ab6c5f47))))))))))
(br 163
(br 78
(k 8 15 0x2d4b930ccd0a36d98689d7c5597e2fca5a68a5ac99351081a54a58eada1b71d296ba2c281c76ca2c2b7a429bc76aa247555961a26f1d2f4c95351196d0c3357a3a9023354a2ad038e851abcdf64c6454d4627e5fc6c6b2ad5b54c43d3f66ced865985aaacc32ce26244a9956cd30d132d5b73511b56d3b61a26459666daa459485294ab8697a29aa5a763a91b40d570d24a96a8630cab44e6a2acfebd579232b4bd6f857c6c1fd2f35d464fb6c35d47131b68992e8b24a4963649626ab15e2ae1e2ac399089223cad51b0cb2c0d9a0713ea36a324c28e6a5ec4d2340d6a4d4619664593555c3552b1)
(br 73
(k 7 15 0xdf23a96956d323444e4a55a5aad0d32a4b7a68db34ebe2cd1336c36da659a265bc94ea55ad41865ca345d4d4c92b48c8e2a5a68c3af95b46cc336cea319570d0d32bc4fad64a11ab54b66a2a4af206b58690d568ad5590d2bcc6b1)
(br 68
(k 8 15 0x2ae3a2be55c750246ad48511b23c652e56546ab236ca330d5f8eb342acb3459226f95e234cd4b5a6a5052c6c736696a98a544696a1063db6c8b6698240d8657af45ac44519564689bad59521e98a423ecd44d63697a476d0b6cd63698dd56536269937a6d559a1378da6290a27355e88797ab511aa526e23c7f28caf3391b2e55360cbd8793ecd9293b22c6b2ae5a1216da466192181b34ab0ea5e956af1234ed4655a06b529a5aa6a55aa61ab1)
(br 63
(br 88 (br 129 (k 5 10 0x1194e4d72b4a52d42f4ad29546458bd2ad2e548909d4c95ac345296a90a9288a268ca9acd) (k 7 15 0x10d2f6a6db0c6484db22da74b087ac70d2e4632f5536d8d6a32ee5dea6335775aab637ca3146419a64b67db62f8e657aac2bd566da1b430cd52e1a92cec37d7a4a833a8d532f64a4954a568b522ca9ac6a1b6e1b1b02ad3b3e8a746cd56a5e95a2aca54dc69a9687cd4abaa6b7c959b13)) (br 137 (k 4 6 0xbd2b4909729ab3456d146d8e325) (br 105 (k 5 13 0xcd2d415a5ae2d564098ba9a36121a5e2d1bd991bcf92d631ccaf) (k 6 15 0xb50b7458cd3d8e611d66ddc9125d3b1ccb555c0c324b99d95e398b52149518cad2f636a308d20c9f5c942428835292a40d0d2ac42ae59a48841a06bd4b9035a8b52e4cd51952db))))
(br 58
(br 83 (k 7 12 0x37c97b4c8c90d2d4e22e4cd2d51a3056e5751d23495335a65111a568b5234952b63a2d4af5e92330d1346e4a23b791ad8b2069ba475526b316690346c5ab6cc386dbc2d42696a9bcd5654459a15f355e891986cd40c55c852f36e3a46c7340cdf166af86d0c2cd6a4a89a965434c4b966a1aa9) (br 146 (k 4 8 0x25c8b5694a5ab4c52b7c5ea1aaf) (k 6 15 0x44cd31a65b4c344cd39a91b4c511ba8b94d6ca21f354dd314852334eaacd14d66a94952aaad059c3d2144cb59aaf46f8fa5a92a5295b451216691a22cab5496b0d)))
(br 53
(k 8 15 0x8d316a1c6d531cd0d055cb55a2963a444510e2a52359a294853361a4d466a34b75e8631c48d2dc66a5ad3da9844d55a2dc8d5e99a40caf156d33054a1468d2dcd35a959174814450a19a6097aa51945ea14c37915e2dd352344d5a8af5e8ab27c7354d9a2f4af294cd86d945a90d2d44fb351a408cd25cb52fcaf529532fe6a2b4b564d4446d536993b2aca6a7655cd56a56846cdf2be8a55b4d191be5acd57a5bca9a7690d6511125465215f55628d438d9952f6a73513b92d940d4a51466a98a7691d5428c8b34d038d9250d46993eb555d359a1255e8d35696b451a661a06ab968ab30c5699a4294a4592f031568197a52abc6d95681ad61ab1)
(br 48
(k 7 12 0x2bcd31a6ad14d54eca5354a2369bd36aa4646ba34b734e4a1b75730d13156d39ab344294a6692e578a554c344688da43354b52569af43195634caf304ad92943165555e46095ea58e88d10a32a0c429643689251ab4699570f1b69f668cd37c551568e9927118c28c792fc5f2b4c96fa34a986850e366dcd466a3466add7aa7)
(br 88 (br 134 (k 6 15 0x2b48516ea511b56d465ea9636e7636d164ed832f64618d834ecbd619354655681b346691622d865e91b40d56af14691852a6a85619662768793ea545956a92369d846a8db61f97a458a955a06b5) (br 102 (br 150 (k 4 8 0x14b2869da9669a06ab24681ae537) (br 146 (k 6 9 0x44d594ec509af1b2368f0ceb91554c4ce2f51160f36acd4c8da9669a633711e6b88f45a9644d1b23d576f) (br 170 (k 3 6 0x8dcd5374c4a6c8523) (br 178 (k 2 3 0x88a4335) (k 6 15 0x9fa7690c6d3727c15e4fc6d314bca5c4d115191b4c511ab84d1a67d2b61e23697db56a536433511b16b37a6a9415ab6cd63698a2375))))) (k 7 11 0x89aac8b4ecdb156d314591cb48c91310ad337cb59a965254b54dc699be5acd69a4645a9bf35a2af430cd7698d357846a5a9da8cbd23647aac46916d35ac94699039685a8db4d0b51b69a9ddf49dcb64aa50ab46da61172346dbead))) (k 8 14 0x62c4917a5a99b9d1cc5699a5aa5b434c4b343425f35569356697a2f68a22246d3489d7c28d1b3b222ab2f56a4d55f4648d2dc55b4d4a2b4cd564814450b79055afb2d5aa8a9a8af956a5234958e8c12d4af5e96f5f56154cb96685195681b7caf3361a0956692260946b719a6316a8e99ad310b190884692b1d4b4b5495533350d26d945692a2ad6a29b0d4949529a9d956b523a1c93ecd468435525fa366a2d485254ad565022b21dd346696a1daad3b21b432fd4a4959351)))))))))
(br 146 (br 151 (k 3 4 0x3346db5c56b250f) (k 6 15 0x334a734d56a6842a9aad254af37ccd318b7b4c8b2acc33ac6c87ab6db53c5353769d2c5699a52d4f69c4c19a63b8937c1971595353a8b8ab4c935e9b23)) (br 102 (k 6 15 0x13b48c0d78ccbd2345c754870a4bd17ba92335c9f5ad34a6b4ab6aeb5926290a1b65554aa9ae8da2e22f5734ca75190d5a9133fa4335) (k 7 13 0xa2a6e4d09aaa92a40a3424cca46eae9d0a513952d3426f1b48d1b3554887cd52369917579855155559448d53354e89c9ae4fcd5314ed0f10f35e6aa6c8d215ac3422f35514b7cdd3153d0f50d1921f236993aad)))))))))
(br 96
(br 102
(br 92
(k 8 14 0x4b5a1b6b02286c2b4ca57114e6797157521256522dcdb5f45b942468a3119e96d242cca933d11494a5533650969434334d7667e144ecdb948752d2812357d9e8aeb333db2a937509d469a65b90336e532513d52445b293dba88c9a6bb0e48955d292752a1030336e4b1d11a6d91d1967523a88adc8d4e82352a6d8594c53f6d13e4084fc0d1b36eda4f11a2f94256b4d7609f2860699a26ab13a48d3e50aec43d1a449424190e23576d36785d90b1113e5483ed0d318c87d289d54f35)
(br 101
(br 140 (k 5 9 0x1151b622b3f36e775945d230a79993d4dc9d528ad4e4d78a91b1cd375d8989c48958cd48f9b71d) (br 105 (k 5 8 0x295024ac842ad4e448ad35d625dc5c22d6252956a913194a3640956bd) (br 84 (k 6 14 0x5553501b675aaca67a5ea3a8a9294552d9aa249aa2a96cc44c94a9507a968ca19502ad22a53912a1) (br 56 (k 4 7 0x4748ba628a9424a9b735) (br 49 (k 5 10 0x4a5114749488dca72eb7851a3729adcd44766aa715a2b4899aac448e6abb14228a5b15) (k 7 15 0x2c69fae73b1cd4b2528faab5344c9eada3a97a13e8ecf54e589235d858d5ca72f6668a8ad2546d92b554b4511295ea84fe2a661cf41e8a250cccaaa622894329143154b43a4f494a55311644a8fe8aab45da8456224415e5251768acc4590521e8da4a8fead1c850a747f2ec56ac48f35))))))
(br 95
(br 93 (k 6 12 0x11b16d29e660d643a35198dc84afa331705598c959a85598c8e204953887d224632bc3e9128321c4dd1b5195e43a551a156638cc0c4ce6aafa323fa2c494952851a224592866a1cd1b2ae329f) (br 85 (k 5 10 0x8ec6c56a3b0313e56ccc5095b2911d81a271547c1199db3e066b1162653ea722e7f) (k 7 15 0x8bcec4b1ad4b0a9949172a62a8f8d62a52113756e6b176789522d4f1b0574e88dca53b4193b089adb06a38a93b52e6646c836788da0d4e4cd1726653ced4b31819676c19aea34cc8cc54a70d78d906cf11b293583eb3d331ac8929c274a74cccf9dad6833986b13a32ccc4ec54389528cb3ca745c0c26b295854615a64c0d4945e76b59375869629c9da8ea38d8994451529d1713)))
(br 107
(br 93 (k 6 10 0x9fc0d4b50c9aa2f3348c5e889464a11ce3b611354f52a4d66236ccf265425690392ca445caf5bc5f9999e8f851d179f93d1f5192136e1f1b) (br 105 (k 3 4 0x252890ff1516eb1) (br 109 (k 6 11 0xa43d17a652851d05ea54654947d9e9429d26a8d93a25edead832cf52594ac44a51b5189f236a3ab91752d133fc5451a1e45a3646d3f1f) (k 7 15 0x2bca3ab69f95f1b2dcb096113350e068bca4b61351c6075b359354744fafe9991e87a7427d179aa4ab1157819524f95e47a2f150284faacb0b3581a2e4f8508e33547475195155494748c9f8cb3d1f8da8c4ca3a0630e66a38952af89947632cf1295192999c545196ed9aa6b5a76064549d132a3446268b))))
(br 80
(br 86 (k 5 10 0x40c114d3290d381c44c929440d9e449b48b27c4e916a9) (br 84 (k 4 9 0x64cd4652545d4551d2f48b) (br 105 (k 4 5 0x177032526790e8b13295) (k 7 15 0x8ed5461a065da542f50307d5eaec8b2ac6a324514a85e8c63ba424fa0c4b0a53263635b0c6fa1eab17a4f94a64a6ebb2acd42ab1230cbb648bd4d4a22e9155285ea5f154c8559563b19095528d21769540d92711430cb375d93557d4355887aae267f))))
(br 74
(br 83 (br 69 (k 4 7 0x5123cd35b9d43fa94bd) (br 105 (k 6 11 0x8d91e94a3a752526f236879764c65223e3a8723647adc8d8ca510909528bc6cbb1eb1eada64ad8df43d1f8d81ad0f3540d1ea5) (k 7 15 0x1d5931b19288c4c2f529474c90de3689adc89a64a9a529b95532445e7aa3a2a592533122e8f47e3650c21f3d4cd29a1a271b23ef62f4d61651f23c6badb0c4bd1b6495a0ac5b2373123c6b61c0c3987315c8c944659b89db0881a42b74d65246464ade36bb))) (k 5 11 0x10288aecdf22c8d8ca40ae2ac8a994a22c327c5da9426a9fa0654a75864b9a63f93ec9))
(br 86
(br 84 (br 69 (k 3 5 0x205295648cc7511) (k 6 15 0x29caf25211ec919294b3d1d8da8c1354754e8ac6d292048da756b4ed0e275064a49d25a8ea368aa0512c31864492ed3)) (br 79 (k 5 11 0x14e9995f4328c0ba4082b550f52d9aaac8b1168e881a36accd51d55c6443d5755a7e7f) (br 69 (k 5 10 0x8ea5289c5c8b8811a6b1296aa1e869c0e5b3526a8e9c420465295a6af9fc9a91752a3b19) (br 64 (k 5 11 0x85294274873a88a429124794b351fc26a94b3c8947946d3) (k 6 15 0xbb11247b0c4b912d309d2aa294b43d324bb2ac5591e5194a831865191e479a89d388624219aa927529499ac4c98c9a703186698a3a67354749a8d288cf423cab9a9a72914ab125247a26066d)))))
(br 146 (k 5 7 0x1768e8a52647d64c0c3e8ca5e59d47632bd232328655d9569f) (br 140 (br 142 (k 4 7 0x1235bd61aa9651f17689) (k 7 15 0x22e4fa42a509f9eb24ac82c992accf54abd0a92f4bbac89f40cbd64a5f15028ada3ea74ea368bc8faa18ba274bd28ab2594283e9d5521f4a9389a156512225554e50f27d621d46d1f4589c59213d4e6f2a1a6227b0345c9faa9654b35)) (br 68 (br 152 (k 3 7 0xf4ea2ecd4bd2652d) (br 50 (k 2 2 0x2c4bd) (k 6 15 0x4d51d1431f66a3d454a4cb422e755f53594aca1a63aac813e8e99e8adc5b98daa6479d6921d4ba28c8312c8b27d6227d3355))) (k 6 15 0xb132485294549172f455b285bc0cd3428bd2c46943c348f4513252d9a8658a93d456c206381a62993246d2c4989628b14669916a9aa83d4b46545555a49f49f)))))))))))
(br 138 (br 86 (k 7 12 0x103119819532f62640da75b16669d2c4a6062a58659cec51a666f9a634e524d4a945d3acb2066190330ebe26ea5c5d036994b5e56754d5d2b298af29ba96a0cf66a26aa3a82ceabaaaaa49f1a6bd40e331b) (br 140 (k 6 10 0xa913f4d67a9509dc6d374a9666ba352d17623d6646d966b86bc6c8f50af435ccb44d534f8cb24d132ed5211f438be52b2cbb35d7a2b2a330cbb051964959da6abf35e069d) (br 146 (k 4 8 0x2066d9665097a8d0e2b71b6d3) (br 80 (k 5 7 0x11d1529d29446c8f4a86bc6c8f5e88d2dca94ecf42353d4a92923d7b31) (k 7 15 0xb7197530b7aca82a5c6c30d67370cca52624754e83bc108fc4ea49e91e4ee4552388d72cd1a2671736d03698b35bd54312afcf56556535a9ae236e536d14e6594a2765f99737126539975327a5e8d746c6c5eada46ca52a1354a94b3d26f2d2f4b20d75751a46e7a952d4cb31))))) (br 142 (k 7 15 0x274b52b6aa92c6c5296a4f9525997a2d6429f96350c9aa2e90b0c4aa4a3eb6d3a2d4619b69d49cf4284bd8d9653990226a5496e954945fc645ea84cb4eaec8d97669952b3a2e908a14644eab47381b3c8b91736d3a9fc7c16e54a545b9f4854eada0b74ea547d4ee7a928e22cccb494715a8819675549481db55b29) (k 8 15 0x1964a5ae9513d53acc2da7d9485196e69a9c939e99e46cc4678715e65227c7f4eab49499e33cbb0a1659ae9d8c899946bb0ca52a0d1307d3f9526991b2053717e32cb1966999ed716e5dace7a023e6a871a4a551906819a6cf0952963628d178990681a9d5abd0d365893598b12cccf4684a56646d42bb1196591e69b3c2547f9a8720f4398c96ea75e89523ca72dc8d083318fe5b8be27335465966baf53a5f88cb6d032544f5034a93e4ea9cbd23269b2d4a1119ea5238a88a8c214819ea52cb4fcd46993f26b1b0c39acecd39489493b35466670319669a3e4654ebd08f58a528facd5b25196254cf23c65967372756a0cb28d4e5992a8123c4a9ae9d5e8c318651a069d26665cdd5a0714aad4276064d5038990345d866993344cd365a7a40cb34f53f9dab6532d))))
(br 94
(br 100
(br 93
(br 89 (k 6 10 0x125466c28113d4ce6e652325293652d3b5791926cd38f92332cd34ed9e4ee7a244a18ac349985ac352d4f4afa18872be6a21e872bda612b0d4f4a14953729) (k 8 15 0x40a34d30b24c54f1910eb19a62c8be2a54a29506204ca585414c5210a940a8230a4232a1ccd2954f0d11918ca93d8ba2356e4c89a9a70d253312673d659f41a662a09312dd414649d208176630d1951b274a24f49d1f49921d0227a99cd498a1b1924641adc5a93252b4d96950572d9024e8c216c7f2a4529853206b1dd2a329fc8dc3d46326c1ac61feb68da8c8334c4b54b4dd3b4d61a8ca632365a6c2353a1e92e3f952308973e87d2a87d2f84b9ec94a1a7f174996687f5292120c8db4c9aa332322f3310648a8d96a1))
(br 78 (k 8 15 0x832bc5c92a5f9431319e8fc8ca92d432a4a4a9725394224254afcb729d362849535c2e5252554e509ae8aa6cf70310228890c94ca05ac6d0290a9c4854e28e8aa9d3703868cd22699a4681c85412452a1370325445c953791e36c4c911191547f66a9c91a96898f6df50921144a10c2908a248abcdf12594a67035ca8c2856d144fe9a850a1e81b3536285412044a94b4313d50a4335142552349b2d4a9538a96b848942df5fb6c44e32284815066a285521470d2556acb) (br 103 (k 8 15 0x236a924410ab92b62691abc7f23646c8dcee1a9288da05311855a236a75096352c53a4b1b5f9192b4a1998ad28450a3256afe26a3226999be830a320cfe28c9131a325389b4b4910a34d92335214a521b155496acb10a489be434408d64ca9c56a0c2a54e48a84868d252922bf51c0c2768d123190b989a6d5e5aacc2c2a092298a3e854d93226d1e52845463310ea4290d4c62a8109b2361a929855a22e9b12cad28d4211e90ac6aea1a819ec2866e5c91f4b115185462e50a104a348a6d66d3) (br 83 (br 89 (k 4 7 0x872e43a93b9a93b52ca5a1a32af11ab5) (br 101 (k 4 6 0x1354644f5339aa2aa926210ea348e1ab5) (k 8 15 0xb68bcec6695e6b52cbd8ee7b050c549aa3e2862a5aa1d5222ab28aa32a4aa10ea1ba559a5c88d4655f1b0466624554786a86a31465b9d85ba58a1a8c92ca492a324a943158d89d881a795ea33589f1bcdf2bc970d2438359fe7ea7a5e3788d57a8cf703041b352145cb5242949725b15e6b2a681c6d4626e49652a3a2b031dc9f3dc4c0c2a34a43d8da2a06f1dd2aa325c7f6688dcd5155488dcc491a53215a88babca92d5158982553f3f97ea30de97061334ea2b66a92abc86a4ab515a8c96aa90a325ca940a825ad6c4654654a8221a51206631581a6c21e528a87f18c40a2a8d0ea94a2a550fe5b1433fa6a46985be26a52a2adf3688ed0c47cd48d47d153c84a8aa8aa5252b7d2e28c791b521242368f23121a908ca5c944610b93f91a2a8c23692e8f85594a859a0a19ea7335465155484552998a4240c356adb))) (br 138 (k 8 15 0x37d5a479fc34cdf5689513169ab4fe2b434ca337d5a7f10344d5a5990f028117e6594486856cc51905f569fd0228cb54a8ad4c4b5146989be9546483410cb3fa4428c8334ccb3f91ea10a34ccdb5f854a85962d5660823ca26d3082a337d5a5715a1492ab88af37e3243435254ad9888110881208bf2881fe32810845696a8c906824886d2448f37ccd509ac5689a1641370d569d441a0922928751970d125790d3afaf23ac954261) (k 6 15 0x32c518951546511db2a1410a9b25e7a86a3aa5131245214dc95724955a6bb4c136b956c6b698a12548723cd76db34a908119596b5))))))
(br 92
(br 103 (k 5 7 0x8ccec9aa327b0b29894247a369b1172628ba14994d8992851ed3) (br 143 (br 146 (k 5 11 0x9ca1e9b2dd5f046ecab1a3a7297912d30d3a3a5f8923651a4669ca51d) (br 74 (k 4 7 0x262909fc2c290984813f9d49d) (k 6 15 0x14d11ba39aeb19339c93228d315852128490942555a69a26c8d2727522abb6516240a6290cb50d2c31d094cf5394b5194356240975988d790a3a85))) (br 78 (k 6 10 0x9b2a44d91a235194ce4a2a894a6612c966a4aa849aa4a1469acf5251ca664c8a14d653211466b9354659626aa1a8db62733511f2532d36b1) (br 83 (k 7 13 0x236b1a1e535354968f3113549662511049aa4b21094cd46a29a9cca4aa32865b2a848da06a59561468d91a836d8434873aa8d36b10ab2066fb6c9b5893550d6c9a96e4d49b8991b5582c8728ea1442cd52581935215254e51d6dcf491a3655a0733) (br 88 (k 7 15 0x5d5250d72a93f3514d0baa6a73353f8ca4287f92ca42533912394a7cd73fd948b8869d4854965383086cd565495b1948ab36ccb6bae224329b18cb26a94a6c9787dbc868db9293935e6a25e94a377527365495359ed6c46d461214e66a92c4c86a329ac0d5646cab698df284418c633a8c285466ba3db65952d4349ba72a6a43354943a9129290237a3c994dd1c1fd0355850cd519518996999733) (k 4 6 0x254990ea42a4b6110a3aa6a92cc442a6b21))))))
(br 95
(k 7 14 0x11a8912a3e86bc0cc332d133104492ac328d132ae8e0cf1b4fccb2ad0328d3e26cab6b92933e3b2119e3e86ba4a8ec0cc332d128108940ae222535264659087f26a891966222a814c5218693548632a9043224cf50e364964616a9aa8d3f46cdf0a34e92350cfe6799e72146c326aa1c6c8cc8c6794e94a2b038e9032ad3e2068b44c7b2adaea1)
(br 107 (k 8 15 0x94a1a8906515c67a3d1255cc45d99e4e84350a698ea32d5f34ccb6511eb508f4a67a98cd5132104bad4924e89d9c8652e8bb33c7d16a89275328122a3296119502b8a322331533e6290aa48a899a4625483a1ca49ac6cab5d91e2048f47494cd44091f1517698a3a4f5311751db2995121531b1fd434cd2344d0323d3a1ed2320c9b44d9ea104e53a40a6cd324719928b5464699528c9942496a4c90a418688da5286a6c9ca3286aa46d9568f1749f0fe4fb2c85264fa135269069b1b6a91364fb2c8ca145aa642bd031fd368f448bb40cab156cb0976d9568f26542b1) (br 80 (br 83 (br 84 (k 4 5 0x9c8d48793eb5194479068e93f15) (br 140 (k 6 10 0x10f1764fa1f594743f89093a49175392acd44967a125614953a9507d5befaac9394c66b150999e8fea5) (k 7 15 0x2ec9fa68bb248ba2ee62176496c61a21a3e963499c865aac9d43487a3cff3508da1a908cb879064f93d4563a9cd6498a1a511f66a6326e8d9868999f255b61564e9be47e85216a44764b9111d1aa2b79163494c5399aa3428c832ae1e4fa3a9c8835d8db44d0343c9f20c32aec6faacfe28c8f4a499132176a33289ca8c5d264ab6523a9c94d4acd4c62c36523a9ccd51b43))) (k 6 14 0x1fcbb081b1aa64493a495621fd775f11f3f92558977894cc495794567244d292247f87a3a48d761fe67351235d96299a3e535358aa3b191152c67246d762ae1e8eb4c5a8c28a93aa9)) (br 74 (k 6 13 0x1ea9c7f061d1d2986a3e65a24caa6a929a46f8d36591b165a1c3532611be4299605d87b65455294654f0d23d333105391e99989e41ad1f4c51281) (br 77 (k 7 15 0x21a32a9c454bb33d1f8d88d948852de1a3291e8921a32c65cc5126114733d1f565714a43f9eccb44c8486a4245d231254554f0d28f374a66247a640eb0d1067d5188d9567d2751921a92a326511b98a259647ac42c931448fa81) (k 8 14 0x14f31028a9e629cc351914a9ac84494b565854b2c53a4a3ac64ca40cdb20c46d0646d1387a8c558ae2ad0d15e6a698b554b2cfab113a54a0429c5498521204b11061a1971b11549663290b132e2ab2a4b0d12521204fa9916e5485b9868c9530d1256d9f51f909351356d9870d21b3716e86ca461a728795c469528c9966236cc3588d306b9ea3a9aa049ac85711a6b104ea05215b9a7254644d63615e524953540cc596890c343d122264236d321163f8631fd067d0fb39224619570f27d628f))))))))
(br 92
(br 102
(br 154
(br 103
(k 7 14 0xa3abea7a265a6e6aba664ceb67b1033b2a6998831424fd1cb8a231d11e4194e42ab6060fe4190a5091e7b29e26ab11b508a947854a3d5a15b1b12d4b5388e8ea8d214ad29ca3a728ea3d56d30a90e690a1f238d85fa7c2b4f6a945ca78992d10236c5d210ea56aa5a69b1ae34c236068ba1a7b5090e4495a243034e88da42d34d84f1cc29a66399ed3ebb)
(br 93 (br 83 (k 5 13 0x319577981a9711111818c34315181cc4a112581c8464c344e91a1fcf62350a4bd46db0fe9f) (k 8 15 0x48637435cca1b6ccb2be4468eb2a52adaa30312a4653e8ba07332b699c8c2431b4ee866594753d5b14690d460628c6d9fd0fb99299192550c889f667c51438d91b5ed4f948dbad906c995bb98a320d963028164496a36b4ac53125b11486062f6ae9635b9191731703162909969f0d788a429599db44fe76a5a3657cab4ee062328dac4496e281322a120665c46b6918324b1a1ab6db4ed1b102c48a28e92188963039ee643ba1a9088b956a121c8926cad818752da56a428124240a352a285b6d3)) (br 83 (k 8 14 0x324ad27c4656d4951d46db644d3e0c9bc8a2d7a63711512c55aab2633b8188db6cab54c98a5e96a3b0386d1c4448d21531da8baab6db28c90ea4fa1925acc55a4e5b52b72246cdb2066d93eb12866da1f11486da3249f272db928989d4a11b6b186ca444d21444ea1b7114f91156a1e8e8548df4fd1c50c750f4690343447a1aad136899b69f43d6214f3a87d5ab6c3a95b0d27d933d050b26066988d5493f33) (br 78 (br 153 (k 3 3 0x44c5b9eccb) (k 6 15 0x1251b62869eb252d51a2665c44611c41ed922e91aa11032e6db32e22308e35b2ae94d444f642a8a23470174fe3388a8326cd7272879ae8f32cb76d96d13ccb3b91b44cdb32d3eb1)) (br 88 (br 105 (k 5 8 0x535531ae87cf486a066ddbcc2a2e2b539b7d446da075b09b2de06234ab2ddb64bd1d33) (k 7 15 0x40c81ca52332d1b12944606a1a374719733146559170fe99a7d9626ca393eab35e061467f1bc672348915b1fd4644a3c3fa6ccb10d3fab69f6dd5cb683554cb8a9a8ddb68e2db47ad917a8a6627d0f658e446d46044944419d463a3957ada8cb76d88da8d33284b76593ca5a768da8689a0614246b5cc9428a1ae6a9b6cb9cec5b55755a76448a30344e8f99)) (k 4 7 0x2b6d25a97996a05212428d))))))
(br 146
(br 144 (k 6 10 0x296bb43c2852db2d1c2fa5aaf99eb88d336e5ec90a5ae689a5adb4ce8e1768d4ad348199654d036d8a3cf53329ccf899a711) (br 134 (k 5 8 0xb8cb4a134a509324dd3fb496b290a14c5366996ec9129a8ae31d) (br 129 (k 6 13 0x19e99b2ac919eafaa77113d545762de662ecc95893a34d9f112669ecec469365b81f54e67d75ad20495648c92d55a57cb7ae3514ed3d5d83f96f3f46d3148d336bca4284d75d93d6793f4f6531d) (k 7 15 0xcb2ac9b2ec5083927f114763e474d354d6b4eca79eaa2192a7474813088d2651d27e5ba5aa8c453a54571475124ec91a348ea2291a36d3464c2d457627a5de14812a371222a6d2469a1e5de9c64ae31b588d321e4d9a7b122628d0f48d134d876224b169e6cb70ba5b9f652db))))
(br 90
(br 103 (k 5 8 0x2ad5354a2e86b4c8e95a6494e4351d55c0c56a1a5093ebb) (br 68 (k 6 10 0x812648d5942350228cb4468811dcdb2349b5d94e14f518fc7446842086522a49528825576949964db6d334d) (br 83 (k 6 13 0x510a943c9fa6a3447c7d23cea534a227d1aba89fb2c446d93e81b2464a22146532d0b21a91e8f9431d19290aa28e9430d) (br 58 (k 5 9 0x51a7edb085234a36d90286b4ccb11a264a36d91d4448d4f89921c9f34d02bb) (br 38 (k 3 5 0x4caec265773d4a50d) (br 43 (k 5 9 0x34cdb1026d91d8691a8188ec0d3baf8992b5a61dd36bb) (k 7 15 0x72a8d2d469fb6d3306da64954d8a22e9024691e2d95686b4c34e1acb06dc451f48517b286d9a68ba05219481fc8da1890d0c9b8199650e6669c453b2ca46a2290ca67a4e40e693514a490aa361332a4a433d8e84a911c291132642a4cf4486dabc8e42853d90ca69a1c56d154d323a4d8e2993261abb)))))))
(br 74
(br 78 (k 5 11 0x285652da3eac32d474a31109e976db45d0388a1a1764190942c919385) (br 68 (k 5 9 0x14d4f6d24853196a32990bb4c51f90a3430a431d12d4753281) (br 93 (k 7 15 0x28656ca494a421932136cea0db69a64c34d5c44f59253549575424dc444bd3b648508a2994a4909b6c9a694d429435443926e23652225853116d586f698a669093711536cb2d2a21ae1ac84dbb088d284812b511a4a331d0c9a6a7a4094d03ac0cdba1cf55126e224663b85102888c92231d81a93752ca409654749b465322da8ca65750d5930d) (k 4 5 0x32c9b0cab2b6c6da2e86b4c234816da1b75))))
(br 66 (br 186 (k 6 10 0x4a4c2cf4b888ac2aba5767adb0626d9632d20694ae2aea3a810b1224a76dd4c4b4a194929b28a15c4712063b0d) (k 7 15 0x1622051b6d8451b606446433d5c433e7b5d0ccd1d5d484b14a4812228d91190a533d819696148fa3690a533d1114867ac2d75b64e5290d36bafe9492d2355d4a6733d8bd94b0a422bf219e86d90290aeca733f0b1d133c297157443d769ee15b62e2aeb0adb9f85b6cadb90d34546e20db2065a3cac494a6450ae23cc76cb0d)) (br 178 (br 42 (k 7 15 0x16d6a5912526512145e6667e14818ca90d842af1151d3b44d1b6d9114cd1b8184ece4718b8a39af11675175864248490abb2d645691628d4c9114c4b4ac32194cf425a369d62e1969f34e42525854f45894296a2294992656dd34a399e8f93a9085d93b89485b15d6530d) (br 34 (k 6 12 0x2ed1f33c61521588c26451d5845d8e2b0c8585574ea26cb74e8d367cf41d5698b8a15a6421625da3479285696dd34388c94c8f30d) (br 18 (k 7 13 0x12158467e1494a436d0c2a62814856220511575219499490a722ba36a42a4949beb22469d6222aeaeb0ab4b6d2164cf4235915a4519e84e94f4335c591b68bc7ccb1d096aa2d8b2271145628e898a7a7127592262b1575494f521474930d) (k 8 15 0x13151e066da2f711026de1498a8f210ccb0a814856236d2194994888db45cda2aedb64846ca4a39ae64c4411b475895346e522062275111a39768b9c6421626797711098ac5b739264c94870a4e4a3c448d9d48dad299a4cf488b0290a62d4b22c282eef6aba431126490b267b5d2c29092150e7ac282c9af0314288ae269b6cb8aa3171426b9a6a8c84cb1d2360ea8edac96c45238b84b5365b97e9f909495b585242b4a933d090ac51da395d4863e26321615499e92150e52652e288a52263216b5491b4ea156dd3425ab1c4a3a5f4be851c8ad3294b549312c948490c74ba262aba432d644514748fa7ac938898a432924238ac44c52158cb438b25330d)))) (k 7 14 0x11129227a6d0b10e692c2914a94a69a4a4c918481ae8812a65a585115c5914653d6163adb252b8962649118ec0c2632d5268ea88a3a77514f4146a29e8c2b88bb98e449ca637d262b8da458cb6521c4408ee6da6c4e51b58a7a94976a30816da366999e8f6485a4a351184817563b0d)))))))
(br 134
(br 90 (br 78 (k 3 4 0x1391369ad0446a4b21) (k 7 15 0x20627946db0e52124625e92c0ca36da4226c81b6ccb49ca446c4bd052153cf44da6a206b629f7160438d0531c6896dc48160531bc92332cdb4ec2f83a3aa774321ed329ea6cd6521a7310e2409a69ad0469c867abb04a4a71d4e3394952d36b4db8b2209b394b525474a1b4b4d4885da7f2909bda9d53da0875496431f25e40a829ea42cf)) (br 87 (k 5 9 0xf2b31646d2ea2c46a3aa5a36cd43693e9d2525893b2520669a4aad) (br 105 (k 6 11 0xa11c49ecd44a53d9aab433d2946c94504452ce3e28cb31e67a8199e2c98d28d1f33cdaa515a165a68b7295892e9fcad4963e25c4bcf529245626345363f652c529092a5cf57695) (br 111 (k 6 14 0xa54949a9362cb43465351438d0933d4aaec5d8ea9ea34ad4a49a8bb48d0325d4a28d3d56a9c4f55f4652a9a94a49542323352552548a74cf) (k 7 15 0xa526c4953a56ca44ea9c2e89b488f24a4aa4f45d0a74d3f87b46a324f5192345090226e5250472554c8955b64a1254d4943d922968aa8d9a871264289254887a4c8f2953a8b1163352329aa55253e890d345d40c9936c2e86a2c45124536c4a329516d60672a6cd5254e903254a703c9dc9f3fa1e21f411ed4690d0c04b650612cd329ccf6ba969652a93b19165272a6ac4a1cca624e6821fd0f53cd54abb)))))
(br 86 (k 6 13 0x129274df2c45a9be4d9969f13a262bcccc9d2c48ca76cf2b6a0a8e255354da77299692933d194c6ba2ce3e9ae98a77294cccf9289d444cf8ec0c47dbe26ccb6995e4c5515349acf56a544612063b17) (br 90 (br 142 (k 6 10 0x11a69a54539b49de644088d4a9673f0469a6811b65267c0c4a5024e8d0aa2819eb4b1709da88cf8893da0cd41a74340e52a399e19e4ec6e7b21) (br 146 (k 7 14 0x4ed1a4d9a6b314b64c754e63e4444ab4d515d8bb4e54edb15f34e8ea89335465f2126694c0c4688d8888228902488cf11b2998a42a8931486da54529a6832c4431104511c481103519ecd426e42a88b2468914466a9d) (br 158 (k 7 14 0x11a81505114c469abf1728699cfc468d769c842367126cd35d8939489f23cb32054e2cc9f2059e222bb25c492159d33c3a177895d485177111c4410e351204108828890b214684ba9cda445414853b35) (br 166 (k 5 7 0xb2c84594c42cde44a53390ae24458116751252dbbc8b6d1ca8b3cbcca66335) (k 7 15 0x1210c690acf5452998b3a4aa34b2af294db41a76d2354e6d2da90a7440b3259529b88996c494a9f75908b2c8419e289f6cab68ea81090aeeca49b1a4ea544cd2a90dd6c2ce8d326d351f411c592cc7d94aec12f432cc8f94a9c9d1a69accc69a6acfc293506a4a51f38dc491067ace6a3693e6dc441fc8d4fd0361bc869ccd1f33d791d6632d))))) (k 7 13 0x958191f2fc8d6da2e2152527b514466a5948d4d642bb024b1f4db6d2a8c8cf818858b9119ab7c1653581a428b8daaf04a9fd0f485762eca74b93a0714f92a59aec888da4aac31f5185d9268ba3edb255a628519818465b6284b14452a599338191b445039099929e6abb0a72751f6da7e9084bac52a81b7c2e23161459115b64766a4bc5dace42818bb0aab14ab4e4aa5)))))
(br 102
(br 101
(br 88 (br 134 (k 7 15 0x176b2a1f4b36c4e5752163e295559e8a92de2a456a29295f1768da1eb7546cb3b0ad519ae4faca5daae5ac5c9da629baa32313e3f95f69e4a9193f63c8bdbd2f35c9f8a851ab55535cd330e7a48d3b5da1f3521e9d85da972f27e2a4d47f4ed23a8dc42a48127e87977352de762ed1f5bcd343e4626b0f2ddb729) (k 8 15 0x55ced2913346d5328537248a1408a320d134cca15581e9063cab5254653b3517687a5a4ce6a97a462673548d3e28652252bb27d172111219c2f3b9424cc4da055a28dae34c9b5d8204ea891f4a11339ba528d93aad2ed164cc9b4f899cdd532ae3317082bca36409154d66216a96cf6924a51b2051221e7d0a79a88a40ca51b92931224b72690f1028dcc429e3640a24e25e591524891c4ca26d254a55121e4f94f35508a344c1967e45d4cb8a1e9aa471b8cb6c48529aa838d54799a88b2056a06a6ba3f1b20443db69fa6a90ca41acdd122648b0f29696a7d074409164f8a44d5563526a949044d2529aa26622ac7f35c8dc7d3126a39a6e891044d1063f99632a9)) (br 84 (k 7 13 0x23a754442ae228ead49514a1d66a8eb2294ac24d4a59893d4c4ad88943151218e88147450c4486ca66a3289ac452a0e27f4cc99c44a18a92122a9aa470d52a7425331474713a894a66b54d50223b1f52a245690d1f49ecc5293a8c32dc9f8e8b730c9f8885693e8ec548ea22752364761a39a5532a7) (k 8 14 0x4fa9c6da74bb22e559b64f9771121e4f90d27d76a504f6d95a4f916544a14861a27c94c35178a8aca3a94c35211568d9be9f36d4e45c8bcdc48eb28ea530d094c8ca386a7d761f4712b486a428ec653a9921a4ecd394a222ddb69087d1c4ad1571ed5613d7e56a853a275173a8d326c9f13d4752590894d447b2dd6d86a2e69a65768114a408bb4a48198929474408814ecd53e4d49a9422a6814d67b2925291c76420c38d875399024ea533526a4c98c8e9ae4f9769b14a5db4ca9c662e2523a9029aa3ab7284a529c8e89947475949291c51d40ad5b689)))
(br 107
(br 93
(k 8 14 0x31936af96e9aa044e9a426c959a95a7513b4d056a052b2908fb6e3640d179493a8d0ab46d2a2062e4a51b4651752e7e4ccd3458aa8fa56a6292ca45ac6c9d8187d0723da544093a89465b654491c75294661a992524e9294089d45d1b13381a2f29469354848da967b6792122c99c5cdb5591d12a544be92ca46dc6cab4ca84266a1aad2315f1b4a62e46c4bc8e1a51d2326441a4b29146b7a4257c6c4ce7e57a760612e558834291a4c93a7111a4e9944690a4c9434e9f445e1a40ade9491a4a5328909e32a85b6b1)
(br 103
(br 77 (k 5 13 0x10d45ca926a98917324518864595ea92b6a64c706c985b5299aaa50d0b69f15f1791929b1c6cab) (br 85 (k 5 11 0x35d4c1433545ea65356d9360c86dcc1dd524fa2f1322eadae61193995f1727e2733) (br 69 (k 5 7 0x234bf26a8cc6c9ad2c5f851ad63647696a91195093254abc465424c95240d5f33) (br 65 (k 3 7 0x40d0f44d625f9ac7b) (k 7 15 0x2971b4a55348c4a4d62d8f61433511d895ec58db423547589925798c17f572a35352e6aa39c63646e33030a3cd5198d91ba5c84409123f91a8ca7c55e6aaf8f64d5198dc348684c9343e9327144c99ab613e8e3b0c6c1a2691a66b1a8e5b8d85646e96a9)))))
(br 88 (br 109 (br 80 (k 4 6 0x29b55214b51568da5325129ab95735) (k 7 15 0x43d365b847a6ccb0d14747d1532c642bf4b4fd0346e8e43706436de18351ea6d3a372511ba3c36ca40d1346e2a15740e8ea8c36b643d1b8f9c489a4a4949aa2a54902295575244c94a3725bc8e22374d444994969228eb9902a3099a3c0d1b8691b26a92d1d1f456327d2a61759eab6a3d4e6a8a90223ca343d1f27e3615240a433d4d515949170bf294d61a89)) (k 8 14 0x9f1b457c6cb713e26691d4cd64f6521c52343c9196e3b9534b868a386b57afe18c7747c0c8c96e9f06321e6a91c343b98f4793f1727ec7afe63d1e87a3ea98da8c2bd0f47e36ad91ba590d40c96d3086d6d9b94a6a5ed8354c94aa75ba3a2e4953940c54a43292ae4fa2a55d4746607352b7178d92d5352501b818e6b594d57d51a9cd52fa585694298ca48fc6e864d50d51c86a4b2947e4615a388ef0d21a8dc0c3e91232a1a94aa4a490638a05a69b24a0eed346e2e2324dc6caf25d3e4d440a22479327d1948a93334e6b1954806e8328e8e8bc6e1aab)) (br 78 (k 6 11 0x2bc7b16e4c8b764844a04995f95a50a8c40d422dd53548752655a2b6268b15e56856a048b509524a6469b0ee4a8b75490d2b532ab094a656e50956db) (br 138 (k 6 12 0x4c60689ca4db46c819b68dc34389293ea3246d5a86886c0d1747d4b4cd133faa494a6689a844c4e2408922ea72568db86898a6b0334d3344cdb9482924adc51a71584a14a69a2ab1b4a56136e3a89) (k 7 15 0x4a50d5a9164f93f48d4352d6edb4cc64a1a4b96ed329a8e82dca94749ccd4ad51899458b72b5a71b27a8695a5091669d6c2de06132958d89520ca969a6c4f6aa8692a50ca30fe9726d6a508b725552db94a24ab))))))
(br 95
(br 93
(br 100 (k 7 14 0x27499a7a9da464d5210f6a19491739ade4a53db092145d338d8a32853a951211323da4a9aa852b0d048d46578fea14c60619525908a15b4954c62e50d3586a0481a1a19c4f4fe422da662550d195469f) (br 76 (br 134 (k 5 15 0x51a6e53906819fcb5a8ced4b0a74dc8d1b2476d0fe4f91d0d445214c74322a2854b19) (k 6 10 0x28c4ea52918958dc5c466664a51b554a52d6862529ba54a14c51991c84408a304f4094e7fa88889564ed451a27a98ca441a6e8146d36274ab14aa7a191d2963303)) (k 7 14 0x51a253e46c734d4194fe39a84509ed2a458558729522ce23ca3450ae2b08e2214692461c9c6431d0ab81916918f66793f110a344851c6c28c34a14aa9426a8d4f95e235354a9363d8e228c715a87133d5a545431ecad1c49b15a8a8f7355291f50d218e8558e3510fe5518c8193e90a349ea1b4326c8d91b48cf646d338acd54281)))
(br 129 (br 100 (k 6 10 0x1ad0d2da9b21a831614088aa8d424562228519a8a429d0cab2a4a28c734a871297314450d2862aa72b639a961429d9d84ecec6b61ccc4ee524c4992163686906cf) (k 8 15 0x4d4988bb291354499e812b2a6a52992b69981068d2665289284d62fe8b18c519ac7324a89aac83678a1444a909e9953852a8c9b22c90a644caa4a14471a9f13252902042ca532a6a6a52a253e27d5219e9f0fe54ca4cf7113629b1515240ca4cf41d8c4d4a926a5a92ab1a25020b544a06e2a6915254b54c840a24a15297133ca72a622ad099908a15389d204d60e6b2a74fe10250a429d44897a842744f50a1b35464991194351655aa59e5f52128654a04b79492d10288cf44d6374925296d862b1d)) (br 85 (k 6 9 0xa922ccf4cca70955492145d42474ad27d9e3588b53c6c274cf54899aa4a74f8195169d20ca727e4233ca727e2f13) (br 97 (k 7 12 0x45d0d0b6a9236a1c842266a8ba4286ca42224ca755a27506485933321a8ba431f2524ea6a56c4347e2e565354a4c98693545e6689c54474c98b923869ac12a44a8c739f89d9cc50a631b9a8a31cc958b88d93657a56421327b214af48c9f89e8bc6e1aa72428690d4851722f1d2b6364862628c7322d2120e66cf) (br 137 (k 6 11 0x1112f214e4ec6cdf278c64591b2748b4cca74fcd46791e648833189e274a74f93329d172126e9495a648a34f8a72b51717) (br 153 (k 4 7 0x1214953507354992485065688b95267ced3f1b) (br 141 (k 7 15 0x9f3389f4a51e27d3a2654d325298f90d4845493c4dc5c9f6794ea30cf5194c28d9f23026e2e8148546918a34f9ac5387d1c4792059e13667449cc0ad51cfd1727d4e3585694e4fa8d6314e2a2428b93ea314d9e7b121949214363e2b264c35358a8af3589d8e64daa49f53a0c469324184ea474710c6b11d27e761b8964db3d1f29d468b) (k 5 10 0x9dac6ad961a5b3c4ec9b58e1a579318b963909bf2912d4bd4952cdf86a2f1f))))))))
(br 80
(br 86
(br 84
(k 5 9 0x4794661845444814db3c20c9b154654558645a7489)
(br 79
(k 5 10 0x14346c40d1b58a3e67a6c7b22c33e06ab9be45a1e9982945488a0cfe0ff1522e26ab)
(br 134
(br 100 (k 4 7 0x8a89b58b4d3b46c4e963030dac3) (br 148 (k 5 8 0x9a96f096a303206c31361ecbb9ac8caa96b43081474699b85241a4ad3) (k 7 15 0x1f8b25ac552527a4ea1412869cd50a32afab105daae56d5169cd44d5a6c1aae851956211b4bd239aac465be96a4522a4546558974589a42c59e34d0348cfe33d15ab8d32acbb1de1ea52642945d264615d89dd453d679121a53b1d)))
(br 69 (k 6 11 0x156579fc630ce9b11258b4c8ec647d0bb3f936267371951d4a4ab6991d8cc5c40d368ccfc2acbb3394a1568a89e5d9a6b1176811771d2962f35) (br 129 (br 54 (k 5 11 0xab1948128c8f2bd912d42acfe698a4aaa813266a8cb3c6998637c1a481239fd56b111e89) (br 49 (k 5 11 0x15711766e6a8c936c28faa1a8c8ca87331a65d9567f) (br 44 (k 4 6 0x444c9264a513a2acfea18896993681) (br 39 (k 3 6 0x8f13a12a863f9a681) (br 34 (k 4 4 0x814a440a6ab126a429029d) (k 5 15 0x175623790e34a3a52992948f61eda7355742ecfe4f5a7225a61fd36811354750231)))))) (k 6 15 0x1a6292a68d93a7117c4e9571330a1a77f325399a8ca529295aaba0bb4296b352c5294c6aa34d3b30d338a8d38ea04518fe2b638a268ea143f995026304d515526a2814659e8f840aac97589126d))))))
(br 84 (k 6 13 0xe7151949512a329ec818ad46c90d2678a346b4c4548d192650356491a88a3a953d8e2236819ec56c32524e91e13ac90f49f3280e26d478fe4eb252adb22c43a1e4fa22b5) (br 90 (k 5 8 0x1b71d43c9f2ec40cbb868a32c51340ce6479fc2148f52962d3) (br 87 (k 5 8 0x9918d191fcd31a6418560c6a303531a0cf626577030d6878965188d5da5423606899768b) (br 88 (k 6 10 0x18669c346321a2ae6a4a5399291b23d4adb10d58e2a529354350a92c0c86a0646c20ce30d1944ba3db6c91564582149981aacdb22cfe31a7c558fe3193f0f) (br 97 (k 7 15 0x478f643b251111e69a948d23a46d9228d77170a18a689c6c6b0f69190a6991abb0855da3aab4ac8425cbb528d24c9921b66a264c94d4ee4850f8c8c94d46928729264c622ea569c349a8e28c84a51e4c9b4792144bcdb7b0dd57485a627ec94a51f11e25d1c9fa528fc75460ae91c8427a8d76db0a54466a4bda68c93f4bd924bd7703) (k 7 15 0x1296da064fa1a14a7126519214a78968d34e4217c4f47c6e0c91a4f636d17575214cca4711168193eab12a731922890a3888189d234cc34fe4fd491931708d3d94a8b40c819749f12a8513e8ba06999984e9c485265494fd0d26691a7e1e2547b2650d083278638f8fedb1dd46bb)))))))
(br 77
(br 83
(br 88
(br 86 (k 6 11 0x4bd2969a76919870d21a6f98c21cfe378869fc7e0da51b7c6f31c0c40d136fa1e1151d461558ca86c0d133fa7c28cae8b) (br 79 (k 5 7 0x454751348903f264fa44b7c226819f4e644916b7) (br 135 (k 4 7 0x3b4fc8d9dc4d6369198c91a5286a6ac296aa9) (br 100 (k 4 7 0x103434434ee710e2328f23e9bea90a31f61adb) (br 37 (k 3 5 0x5bc34631dc868e28b) (br 30 (k 4 7 0xb72946f96f5506d22ce21d5154c96f4715339) (k 7 15 0x21a8dd9486a368fc54a50719a81386b1e4867e2a4a58b8833190d45cee37c732dc71458a5c34ab6dd540ea7d1ad19253318187346d29548ab6d82b8de528ea7106d38924619b72506d1d4e25d2dc1e4ea92a661a1ccab0e2929330d1b6549be650990d36c8b0ea2a96aa910d1c1cd1b4a5524585ac6cc38681c4eb0d2adb739)))))))
(br 84
(br 76
(k 5 9 0x4aa3a8ac6c8aca423a94c8551aab0a8ac343a838b252a73)
(br 136
(k 4 5 0x4c54312a56ca4732868aa3e9d)
(br 142
(k 4 7 0x5d2b45a884410ca3993a274ea715c46492b21)
(br 148 (k 4 8 0xa36496a3515edf4e46496a44974ad) (br 46 (k 3 7 0xa893a3296a8ab2559) (br 40 (k 4 7 0x73388ca4a93a655594861ac9) (br 28 (k 2 3 0x13110521) (br 16 (k 2 2 0x24335) (br 10 (k 3 5 0x4a882c937c61) (br 172 (k 2 2 0x54521) (k 6 15 0x21a8db8ad68e6710733890d56cd49bd36624f54d4b473b091527482584c290b242631b9a8ca27ce771)))))))))))
(br 68 (k 6 13 0x6f37c5b90e0e6bb30cb74c8491653147c6515d1a0e6bb2dd4a95071468ba868754c8955b96a6d16edb16a309be5b99e8b11b5d8ca9f) (br 69 (k 0 0 0x0) (br 60 (k 6 11 0x15a8d8e64ecd42b46594a363993b0315a4f8a62ec5c5b8ba529be5684225463388c30d36c2ac491ce061fcb29262e23652cc42698471869b699) (br 56 (k 5 10 0x7308339c343f8e6ab36c40d172e24f6c30d4dc86994734a87319429576619a70d3b83fad5b6c9) (k 7 15 0x8ca625a94a3ec0c124eead0b59087798c3437c6f518a35d92ea88e645c92c8490d848240d2344e221bc7f12161a063f9ec1f46b1dc635d86f51adcdf28a545a95a5d91a9f0fa8693a6fb6c2431b17657176649ccab4a8952ae2e236bb2ad3e1928cc6c57268a32ecaf2acfa6d89f5443a86a42a4a52a92daa33212521acc498a42474a536c6f2bcab30a54908a27d8682b99298984414455a99)))))))
(br 84 (k 5 11 0x204c32bd11099a8929266622ae3694687cd51540a22cf106ab91367a3e7f10238a223fa1e9d) (br 100 (k 7 13 0x252d330c48d9e33cae8f93a5889bb4d3b3fa04252b14c5a69d858c6c4566e4d515adb4cc340c348dcfc34cfe2053a9510f4359e3fa7c188c2a881ec9fb6a1aa99fd02889114e840b4cc318cb727d6303) (br 88 (br 79 (k 5 10 0x44d231bf1b55d0f11336aae87a4667092aac652050d29606919fc8b) (k 7 15 0x11f558ae94b4ca34ecc32ed1b0a35d96e559354a5a66188ba52d333d3b48cb730cdb0d21a630da4e89cb4d234fcfe4b5465d86d2741c5a691a4a7f0d3968caa386a044dd29699761866d2ec4a5a621a467f28e1a8b08bab92515735434df2ec4329452a048b3f919294bb19483518655fc9a8ca8aa4a86aaca314aa3b7c329472f2dc3f9bcdb03)) (k 5 10 0x11147529819034ec6346cc38ba1b150ae8d840e0d154c61abb1028693ecf)))))
(br 74
(br 83 (br 100 (br 136 (k 5 8 0x4c52340cc31354953d948e64eaec519324793adb) (br 144 (k 6 12 0x12e39a1a51c6d2344c6b40c6f94a86b4d4b05b924a32891b18faaca69a16e8ca634d18a4a14532bb) (br 168 (k 5 10 0x53555455350d41add4ad4943991fa9ac23291e23db6711616d51f0b636496523293a51) (k 7 15 0x1554352d11e34e1b1511586d9436e5239a76a585ab6d4ba984944cdf8d89ac55299b91934ca98688da1a9bb62496749aa1b252b402534a51768acd5650886da772946c5d9868d9464d4f66f8a54c8c392c346f994a229a899bf1b0d38aa7b0d0d34d62b3738cc45969a96a1a5954d9e87521a5a8db63e3a9bcf4e361)))) (k 8 15 0xad037adc6398929908b734ec25684b92457389d44351f3885b9d64230c74328ae8f8712dcaf2b4c386821c695da1e7137ce6a51714852924890924b227729989298f8ca2ba3436cc220a42389561ad5e88845cd639aac6da2f1b07154521acc34869239890d4be432915639c45762dcab2ec511568c8f22ecab28c35171565da5286c85118e8b89c5311478da965591b5da3e94c85118783c91a8d921868e6bb44cab4f87113e9fa1b314455a9904856e352427b949323895e484719aa2223e75186518f6994463a24689adc4c8f688b0cd387931444872655aa9)) (k 6 15 0x9914a3a903435327126a2644594cc45d8fe17651cd46998651ca51d186519768f8a49a843a1b351d6528ea632d146b544a045dc440a4418f5594b441b4296c75029d0ea43932a923e4c5a66193ac9))
(br 71
(br 86 (k 7 13 0x23664a8c8122440962204b16191b559374c4a712940a6252a25a70d0991e6dea1b0a265351128aa9662294b58887f33c5a94a8ea25021473506520c4728eab4354719113558836794eb19fc45a36b758c0c5584592d51ac4813266a28c7b2acfe156b18cc5c13567a0511518f6264a3458ad946a580fc4cf6cf225a6a9) (br 84 (k 5 12 0xb1434594749f1b68ba1ac908d264fa64a1e2ca1a448d486a1e589544359236d6265146458f6b5) (k 7 15 0x36cd322c14669a25b61b68981b0c6d93eab2bc29516b50fe4183ac850d5588b0ca3791aa3112869be491fc4b8fe1c48d51a0c4352951a968d9be458ff396d82bc7331d1c26a7d14b1943489a3a2e0636d3e87ac411a36a8c328a31e47f38ac47d6d93ec9)))
(br 68
(br 86 (k 7 14 0xbb4a4618b14a5a60a3588c2bb09938a6258b0c94b4cef0d0bb02d5894ad3868a3184ae8b0833a83fb3c871c51d5a92d47486cd48baa28eafa291a63d5290d4ca04988a3588712c54a4b5322c4792d69a2a30d8e9312c652236b11848e94a712491d252992c48ea9503030b140e1a249029f0ea1461699eb547c96c55590ea8aa3f1d40aa48e9324d5029d) (br 88 (k 7 14 0x699528b867aa4631dd1751c6c34c8d91b98a0c77032074b21a39a2620e3621b471f6068b116519319485a4194347c3d248833288fa8c8b14a3faee1fe7661a0e1adb1a68998637c4915c6512e518ff0d6d92c699860e641c6cb554c3c9f) (k 8 15 0x59252db22c9f1a657c34a90999456e3a93e555354a552525350993f9470d5d95e434a95a9291d5352a4a52d463511522522aa348193e6da64c29a9044c9865490d4745551f8da534d3a8ca2dd1942845a266dadc8d34cc32bd4a474a55250d10d5ba156a143d8cf47d15550e7b4d1766a14b712354d2de3ecd64b2103b91636ad4a986a3e06b71584571949d47d1a36c6d4c8435035da266d98677529c4388db27d4a145352e9715488bc6c27e3735469322a4410a21ea64819524fa365331)))
(br 86
(br 84 (k 6 14 0xe2a18faa719430ab24cc34435924351b9acc429e632944445a228122a8d9031f14e10288a1d4669b3c20e06899fc22cc2115154088b456229d) (br 100 (k 7 13 0x1866d1294bb4c2c44d51953b0d0e528a34290d4c82cc44b14ec0c28703087818ee7f519865b9a634d32810ee13aa38184ea8c9921d022744393aa761c5c2d8f607f358ee41c0d4318d1951a360c6832de269f) (br 64 (k 6 11 0x2ec19547031767f34cb714640d0ea50a386a2c194871dd461c47f4e94b1711d5a91d8a94a5552529494a4a4ec760686a6422645ac4fe9f) (br 79 (br 60 (k 4 7 0x107030fe8792f135582faad16b1) (k 6 15 0x4c5111068d9be5391626687cd44d71620e6286aa25a52da18218daab94e67a6735455258cc0c9a8aba1e99cd6331b5596eb1)) (k 7 14 0x1564ba36d310ec30889fcb5559115f4cf368ab319118ea522493b03097265a661832906a32949917950e6a9d818a330c10eab19546529330336ac455a3e4e8a727689aac55d4c644fe6fc0c36a6a81ca51b2323fa069d58a2ca8ab220a52988a305295c8718cb8c6d4628e0669986770a54384190f19195462c6d323643aad2e4c9b461a0612fa5ac6d340d233f829e068daaeae13c7f1bd2d51a2d630d)))))
(br 84 (k 7 13 0x4b9331b058932ac9933d8d9f46493287906458d322cfa730b1324fa651064c857195b61cd47291b645a7422e760b1aad34649626523e3ea63150fa2ca2a98cd6362f298c551d287359b9594753522d3b1909dc0d060b741c0cf616e3251d2c50e3e92e4ca8e362d4b74d559207292c5160e28710f7520c4a6aa7b163354544752e6561847636a5a1c9722da70d) (br 76 (k 7 14 0x96cc4b14856152457cd39896253693550b236c5436d6e69a143ea62588559770390885454ab4f84ed7658882ab6dc646d89f81a332511d494c922a2acea631b606177250593f8daab6d9c4154398c82947530aecaf3f96e1d4559fcb725f1990852b2529988165767f2dc6a5889d2ac75324b1186589dc631b4e248498a32511c46dac4fb0d) (br 88 (k 7 15 0x4bdb68da4694c342ac91995296d9314662e52d3b48cc32ac3f87148465428fadb07151a2e1b55041aad296d855a4331524651434c4ab9a8cacaa2b19818388fe3b8c6a325c819561c5468b86d1c22ea1a968db4cab30e1a495291063c8a33f8369c465429170d6dce421c9730e1a1c51b1f48d8180c6714bc347d6db241c4638d9a621c6b619570f05587f6d9162aa14b73e8ab20c5518cca9f) (k 6 10 0x77438fe7110e7907743871195b64f9bea516e699f41f6361b636a2f1b1dce21c4ca94a3440c9f8c85bc861a9d)))))))))))))
(br 134
(br 86
(br 88 (br 78 (k 0 0 0x0) (br 75 (k 4 7 0xb329c1e4574d89b46d46abb4d0f) (br 105 (k 6 15 0xcf30a2a81a6cb724c8d1365b91a49a04631ae81a544550222a9b30ceea312a3d083519b42cd3679) (k 4 9 0x24f2253cd5291668d28f1950c9b)))) (br 152 (k 6 14 0x40a6c5a9becb34cc353cf440cea599869ed1c4fd5f54d178dad616a549473557e962d6761accf598b56182a696b5a76a9cd51937d960c75346d4b69c5481ac62d686919032ccc39d99729) (br 80 (k 6 11 0x9b14620ccb3688ba5ed33f851b4d271504dc6d0f40d526f95e28c7b46d3d69b3c495460ff1554c7c61946819038a9961dd352de4a9d) (br 64 (k 8 14 0x33c96ac6b4abaa5cf4612745ba76555892cd3b40ce21c4b28cc552925e9a8b54eaf229caf2d4d3276cf9e83f9ae81cd4bc8b238ad495948755a49518669ad63e20661a6c7b2075b09aa8e065acec55e6a2be771b8ae0467aea5065219e411653abc8388b3418aec49482cd056a233418a8d35d4b54aa4ba10b5bc9792d68e1d7422d63e0d726e06a32ccc3186b537c96a5e079a5ab3794666ad38a896c0cb330cb532c6b93665b4c6597edf22a4ae765371) (k 8 13 0xc3296a99398d95f9db831519359d3b8ad6c8aa474723659a46819a6cf12aaa95f8ac7caaca42bcdf2d4b332c96b4e2a33d1f22a67b4c69a3e972bc4399e598b2b53a8d32ccc340ccb4ee522d4658a7699662a58629d273d26aaaa7b4727acf12f818d3a5966659938d826c5f54b2cb39dc54a1ca6827108fe0546a5a5e1a7152871f9691f1038c8df30ebe46d2f40c24c8f96ad34b69c5459e2aa395f9ecd4b7ac6ab9814f49e8c54628eceac8cb5fd568261)))))
(br 90
(br 107 (k 7 13 0x48cd319636ccb34ce22469a92834e96b1a068d9c4a0d35253ac5426caf69827ce229a6e066189b30c5327db61b69721c075253f90e5491a9b518c321ca3658c347ac432d1b40d233f9295b8819dc45146951653646a7465abecf) (br 89 (br 103 (k 3 4 0x206a94d4d3) (k 7 15 0xa3b694d9a9530332cdb11a47a8240b4c6da7694adea3a7a4d4a934c9e179439f8a926d4334e3e21c4da5e1e2473550d3ebb22a6d89e9c686246719a8949c48d2a91f4a4bb698bb548a0cd4810e2909028d2a4f62a48fa1ed3658d347a9c339324799693)) (br 71 (k 4 6 0x2bca595348e36d327c7b) (br 77 (k 7 15 0x10e1fc653a92a46cc43aa7a94c842a4fe1a9b646ac469a468d88728c43a56061fca325db612a492c8a31e4875487f4f89f399c48d8ee27d5b456061fc976d9ec1bc5f4be0646d2340d3eb707d24c910d5623c8329fd460b138b52b0a634d0e224a4b354752a2748a1c531484b228d5324cc334d233b94b4551f6db2caf) (br 74 (k 5 10 0x2a4693dc0c7334c930f649adc9e93a39a8c4d4d32dcc39e85dced234fe528f94d11424cd62acb) (br 101 (k 6 14 0x24a2067228ebe7f0cf19f3551a46619764b94a48932711264b890a5c91538faa92a6b998691adc4a51f408b247cda5494652922d3) (k 7 15 0xe23f91b031438194c9487b21ac619897cd5432a521818e62447329aec1ad0e52922d324c4688d1fce26989499e8acc4818a66dc6c1983a6786250c6a36a043f9a665438d31c4cf143388762989a872589d1293893a32a1caa152512c481154439c4e634d5ea308d2457649946b7)))))))
(br 78
(br 107 (k 4 6 0x11b48cc30a92de5267c0c26e0626e36af) (br 101 (k 6 12 0x4dc3bd2c91a422da1f195ec91adc91cd40bb1b2ecca3a9212c54a30ccaa4258834354aa6a2845dac62aa904fced238cada5066aa326ab6abe3fa3225552df) (br 80 (k 6 14 0x8aa6b3709b4d5025bc949536c2dd1b0e6952a5761022f8e64b922469063daec3daa58609ea3819b6a7) (br 77 (k 5 8 0xa9146549be5bc0cdb15217e87aec18e0632abd4628cbb36dbe0ee81aed6ea7) (br 74 (k 4 11 0xc35ba045ba45354654ebb1195d986df2c4a9) (br 71 (k 3 4 0x24249abca9) (br 62 (k 4 7 0x2eca937c81adc2a4c2289027b24cdb) (k 7 15 0xc336c9dcdcb72be9a96f250911ccaf5d8fe4996e5f048a06b75d9526f89f1b4f60aa232752bf25b0a044553540d0492c8440a442c9b5464d47f6d8510da4fa44caa70c646576619522eca937c4fa8d7e830a38ca42469225b95277))))))))
(br 82
(br 101 (k 6 11 0x51a1e56d233513f4e52d1237b43e768dc6456d762c63e177414c4b18a87d67aa44553d33e6aaf952df122455525d966d3) (br 83 (k 7 15 0x2844d9435ed9f3f861d6d1522b192343ad0d221d53d46cc3879c5210c6a1e9e9c6865d0618ca7a3f9369910e1fc7325c792452a2c8aba1ec6ac4da478bb59b4c6da0650c9b34d76df0714558649a323f87123d4b455a619e9e91f35464d35988ab4cb2af) (br 89 (k 6 15 0xb133c1b691cd448ce2588c24ac6543518955fd2587a42bb1191174f90e7147d43265769114621d228791f43e46618bb2fccf81aa48f9764789b2ed0367b4c455764999eaf) (k 5 11 0x135c68db27ecabc8a18aaec5d94657a4c5da86498bb6d9873d15292c7c5d9224795eb1152cf))))
(br 62
(br 74 (k 7 13 0x10332d3d43d1b47c3885f2fcb6338fe16665ca4390a1b2934aa142389fd2143d5226a515042f85b4f50f599c4f2bb05b92c35704658f632d6f691dd76910b340d4e0e2b32dccb5da5c2ec6b1d47f24c36ac67a177652c5258fb4c51d3d5d97edf) (br 107 (k 0 0 0x0) (br 95 (k 4 8 0x3290346d3b92a6abb20659abca9) (k 6 15 0x4c8e2bb1524b8d67b0e2d324c205314853d5db6c488e6115611d498aae9723e91389a654962195252a5325bacc8f1764b95e6fa6c578af59952a1))))
(br 58
(br 74
(br 111 (k 4 7 0x14747c1cd4e5193650aecc3) (br 93 (k 7 13 0xfc4f16c7f2a45f21c4087a7312e168f62f8a27924a1dc3517ce213d0f51a44518b7a3ed1af69f9fc69c3d361fc673990ecb0cb488e692932a102588e279c4d62b9463d86739833c7d0f4d8912a47313ccb19d0eb3) (k 7 15 0x136a7a9c7f2cc14691a6c97ced4b32d1b53894a9cd7ad8619355d636a79e887b2d624fcb355d4b2830329b1b8a92346d4b4563ea90a31e54e26cd71eccb94854962a735eb63f9262dcb32c4a9123954963e204b1284a91e62ad3)))
(br 107 (k 2 3 0xd32bca9) (br 80 (k 4 10 0x195461f96e3d91ea712633c949907a71) (br 77 (k 4 7 0xdb1dc484912c49a58531928912bce2b3) (br 71 (k 3 5 0x36a36af37cb1) (br 65 (k 4 8 0x15eb31b4a9584264b220984b10bb18d5e71) (br 56 (k 4 9 0x28d5e3498647d1548acc5916658b6c5b96277) (br 44 (k 2 3 0x12526461) (k 6 15 0x2447b5d9a66fb6c5d95e69acc488bea91b68a8ce4889154994549dc269755952940d4f611294f6ea1663b9345fb2a4b21054a8d4e2f8d61e8ca3b8ceb10995995261058a8cb72649a41)))))))))
(br 54
(br 74 (k 6 12 0x39a9ea7032d42a79e8914c62a29e52a937c16ea735e7a29cd72cc398aa5247d150d49ad31224b9be6b0a18194e438934a4d717c875496e699fc32c5d548cb34cfe4b922b1) (br 107 (k 2 3 0x679c459) (br 95 (k 3 3 0x37c58abca9) (k 5 15 0xb124c579be69851a7a43a4258abcd337ca9328aaa716453a428f0af455b12c5211554ea1))))
(br 50
(br 74 (k 6 14 0x29d0f94850a9e7a8f91b504a18aaa454a44df071549668fa2ad31ac0f6cb46d03549a67f0814d8469cd662528ae1d6d3d8a24f47712cbe43d8643843b2c711dca348aec3f88cb2c8f488879c552b1) (br 107 (k 3 5 0xb327cbf162af236a9) (br 95 (k 4 6 0x122bb37c59abc94af258a2a4e66aa9) (br 80 (k 3 5 0x619c45d9be57a9ca9) (br 77 (k 3 4 0xaf15e48acc55) (br 71 (k 2 3 0xaf37ca9) (k 6 15 0x137147252641225498c571bc488aa6b21c7f518a93d8914ca9c2ec51abd662ecaf8a91f4a515489c409138aed4e2a9be3f9527715e499523d9322bc8a927255f45d8ff3b2a54e83)))))))
(br 46
(br 74 (k 7 15 0x13d103b692215491a18e229da646848a9c8d50aec32c5f5d9a64892eb702894290a9e7a1c8285213990e48aaaa7948a78f8a714ea18aaa465a0604e144712d922a72a57609d8671539aa5465b9fc2a59650976b111f8d8a38193d455be0aa98a829b234a92457658afc5894617d232c552d7) (k 5 13 0x19ea70a4bf284152488525fcc44a58891509af150b18a97e4889135cb1548d45f9424514e55))
(br 42
(br 74 (br 148 (k 5 12 0x16ed31fc931a620531277432dcd353936468732cd424ed96bb06a389328fa2a28d0f23576a9) (k 7 15 0x244142389233b53451264395d9266f85851940882288e250872bbadd94081284912691a1d872bb0a2d3b2c7c5354e5a44d986a35d85399650aecb73f8928e2bb4892e2dcc335cb3699be504a12455315)) (k 6 13 0xbf2855b5d9266f9a7651665f952cf050aecd3b2c7c54942149614c46a209af29041497228c9022a4d79887f244df2a4d350c549497e34eca9aa2a509ae59))
(br 74
(br 84 (k 6 13 0x16469454911154a4bbba8a790a82488d43491ab10512446b6104890e2d1cd4e2b8fe07aa72cd768f9620699aa529ecc541534a18a9c40c45da7a512c271caa2a99) (br 111 (k 4 9 0xa32440e6a7284cbb2a7a8aaecc3) (br 105 (k 5 8 0xb119cb71627f0973899647d66bb166a3166790fe5b840a9c9b284b35d96291) (br 93 (br 60 (k 5 11 0x988b22651540881124a22cce29b0b42fd3da196e411364b0a74d97c5f8572054e91) (br 72 (k 4 5 0x1242d06a8c85bca6c2810cb94a2a71) (k 6 15 0xb69fd02a72cd3527a26a2b1911c3906a71234538a2144353891a5f9669b0e65f97c2da1c3894631a711ed2e39a2ac3))) (k 3 5 0x186348bf48a9c93)))))
(br 138 (k 6 14 0xa909da4a914c57649acc1763f92479465022ecaf388c21521ac0cc313e54c6cdb48a9c245762a722bf069acca718546b105f9ae4940952308af389642cd464887b2ed52a1) (k 7 15 0x36c7753966712ea29e623ca042ccd751a1eb12a494962911622fee23d1761c65267cb44114e9697e5913ba399e34cdf2ee522cd224a47a2c94747c9333e5a40cdb27c33da634d7624d5eb335c2dcafb0922c8a4258afc5d9042bcc35993e48a844b2524a2c8710d5392528f9262bd9f25599294f51f33dae45)))))))))))))
(br 90
(br 86
(k 7 12 0x1c444d4646da661996811268f89b21d4e4453a9504dc5e5245c7f4ce6e27b1759c33e2eb3af31d8d8c3266a3a525062a24cd367cd6a6a911f454932754611b48d4735a99369f09d2bd46498a91464e92717659873f1020d69d997536791e33e528f926b316d5062a92838a831522a814ce6e24a9adc54122a67903314465250494a2b318d9112053b03)
(br 146
(k 7 13 0x34c27d4e7103fb6d4e499a67d1622dd3a36d1340c9334c5da2669adc39a8d4e950935393e8f09f2624fa9e6a44e421114a9aeb893e2cca42cc56060fa9ea3b2914e908b29d6da6c949468e881444479f51a54cdb26e9ea525dcd4e21c51d1266da36a219e53977374a48f6985924cbb4dacc2aa6b91dc887d35c822ca63354a81cd2a3e9fc4ea529b6d966cb)
(br 152 (k 7 15 0x29cb12e22cc47902a710294db66a8d22a9488aa9cd76751a9506da9cb3236cb2345994976a38d732d9f4d09514e4792a81a98958d84ad4c81071539af1b111539966bca4a999ea6a5242b3a6b9666b3d11b35e7a4a4cf4f467a2ad71626b9b66a651371665d9b72913d21cdb949ec8f538b323d9e27a89ca53733d967d27a6592a45ccb4fd219b91f2d) (br 176 (k 6 9 0x11f0db4eccb94a3f2d2528fa3a49accd70cb8b9ae598d7b3943909672053f2ca94c84b29aea096459ace9f9c65b3d) (br 74 (br 182 (k 5 7 0x25a8a9139eca4c4a748ea2a9eaa2545673729a4f62b53) (br 194 (k 5 10 0x1751107164441222a72ccd79ecd40e259d54d72e238a7aa09665232d3b2ce6f2d25aa6a6a9d) (br 200 (k 5 9 0x5d36f12888cb2cc94b5c8d9acf424521539ae9491e32cb39bc74c4a229d) (br 206 (k 5 8 0xd4c6c8da7420a863e91e0fe208fba9659673713d8d93a242a732e6e59) (k 7 15 0xb732c4d8d63d94647888962409f46b0a92796f3fd5597a91355d888a3a9a9533d2ab2d25b4327a7d47c8f539c447d294863a4eb1a969514867a59094cf52d58a3e082490d45b974594eb5c96b1a8aa3aa89374a4599e827ade8fa7b295d926b3))))) (k 5 10 0x1cd1334c931b654b2c549b64fa422ca6c8f1a6d72a60e33534c9323502d0a2216642b3))))))
(br 86
(br 146 (k 7 12 0x4f419e4e9bea39a852cd5964fcaf4da7cd31294994e8a99e1af291027b23694b3ca551858a664d4d767a8d3a4b91b27451ca44ec544eccc67a2a4ea7d5e16289a5f2919f1b69c0c26694a4ca9a5281b3d5e40d2923da6b3) (br 150 (k 7 15 0x2f259aab1533d334f4819beb1266a3cc4256e2d0aaaa0881a6c699be6b1eccb684659a6b15041533540ee35540a7b292ba26a88a82a94f6521a6a1ca5be9f95c2ce8cc5495556062ab032553d2a62245c954fd0358851e6b6da0a742a4af89986599a68f) (br 138 (br 129 (k 7 15 0x15557497aa29adb4c6a665553b4c51926d4624c51a6d521469b14661cedbe2f67f6356969cdc2964da8e6e136adcdda64b9242bcd337e6e24dbc40896bc8d35ecf630281444b109f4aa27554da765557925c4d9aebcb4d3b249a76449acec9f98ca4509aeb3951605715354b2af414fca6cdd39aab0a2535552d67bc8b1e7c69e355798c6c88aa25897b136a34ceaa2c6329d) (br 89 (k 4 7 0x26e9491ed325c898f64da769491eaf) (k 7 15 0x1a6851a67f25ca32743535156599508c7af71b4df22888812baa18c8a9a673dbc911206da32d4f98aa4274972aa98a8c54abe36a5a6612ea96589bd2c5b07f52ca5a8e6e9b32c4dca49894b4cd0254c6da7172aa98a3254933899362a5969f09f0a72fd4661aa4df8d8a3a58c399854541285318da524eaa5973f))) (k 6 8 0x32c9ea531b1a627452a9c69b3e37172cc143645869d9e89d46d9f3519e4e90261450ea2a0d565303))))
(br 138
(br 78 (k 7 14 0x9b2dca9aa9042a4a255502591115491181a6b911034d96e548b142e144a5134ceab6d0488a6aa35a3eb68822cb2c54b5c13994a9a88afcd7475338185f8ee9b32ca957d338b84aaecaf2663faa67aa1133266c32ed13548bb32d1354d3e16495285912824ed394cd424aa6abf35e07190a113e464a14aafcd7819b725) (br 74 (br 93 (k 6 10 0xb337cbdd8d3f30cd311aa6a5b0322f3324a28d6949519a686da3e9fa8d339e8a126b314696927f3d8ec6c40c4ce06bf32cb336eaa5b66329) (br 111 (k 4 6 0x2da96ac4a3122a7236bf) (k 7 15 0x236508fe49afcd72cc576624f54db39421d4b15991a14ec1ab74b44c9322f33137031fe6e36d1e5557b098e262ea38b7c5e821c66b3d142b8a6a8d146508bace91a9ed344f6824894249c763623a711059111b3129a8ea8652a9054962db40cb74d54e1cc7f2a4b76582dcbc6f4a48103f5394699cdd1f23d66d3))) (k 6 10 0x23c9b2fc29ea6227358dcf49ba7b2d13e2a4db6591e0e2a923c2cc0cdb5f84699457a3c5959c6440cdb664ca15323d666da5b7138c944f91e3b966a1)))
(br 142 (br 78 (br 140 (k 3 7 0x2ee2e9aceccb48d03) (k 7 15 0x21565295351550f6a72dd355d91f4f4c36f89097481a6b115489aaeca9658a9205ae950408ee6da42bb0fe42aa4afaa8b71fca9153854aaca4466a1535559535bc890a547736c428cb215114aaa5352be7aa11514466a5792933cd7819b725)) (k 5 10 0xcf0a79e82352a9eaecaf5089ad456136d039289f2a59f1b2b6a3a7a90a7f37)) (k 6 12 0x30cbb27c2369bcd53e57afc4ed765794661cfc4ce6e33e364ec0c5d93a46c9d5fb6c2ee6e4e9dc8c9a66db2c67a66539225193b4cd3f40c468e6af27a9699e58a8e6e0d30cd4eaf244a32c51eb3))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, true), (108, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2.main
