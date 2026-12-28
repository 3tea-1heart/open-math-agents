import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2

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
    ClosedState 116 238 (0x8100080000200000000000000000000000, 0x125c769209000000000000000000000000) ∧
    ClosedState 116 238 (0x8100080000001000000000000000000000, 0x125c769209200000000000000000000000) ∧
    ClosedState 116 238 (0x40100080000000000000000000000000000, 0x925c769209009000000000000000000000) ∧
    ClosedState 116 238 (0x40000100080000000000000000000000000000, 0x4925c769201000000000000000000000000) ∧
    ClosedState 116 238 (0x1000100080000000000000000000000000000, 0x4004925c769201000000000000000000000000) ∧
    ClosedState 116 238 (0x100080000000000000000000000000000, 0x4104925c769201040000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 112
(br 94
(k 7 12 0x50ca1adcad246a1b2c29c9dd0d334ad6e434ff4a5962d4912ac9d6a95a5d041bfcd54349d6584eb2d0a2155ab1192374852a55a2449d0c595c54b56aa1c1cd29434ff30cd52754e4fca927e86c547fd447fa1b2d275962524eb2cdd30d36a3)
(br 134
(k 8 14 0x27467a9a5793aa918a54897a0ac5928649ba549872f414b15b8a8d353125acf3155a454b96acac2c706d1ae62e7454d5414b60a28a9fad3739786f1fc5cd833ca0a9322a5493a4fa8e9627451a9613b454b65e9b031d2c8328d36544cab995b8b1452a5514c62e97a4b27a1b2c828cb1473f2bc6e98a792a651a8685a285894397a2e9a94330e4e8fd153a0cb8f9433564e98c14a352ea2157959736bcbc13f97962a5dad5db9946cb146d58a9432872f1c4c996cec6284ea874b13aa324a87a88368ee29453b569a4e90f591338913379257691965196e92b262a2ced6b22c1a8c61a4ab116159cd732d5bb6b0293cbe5a32ca094ec0a5a61cbc6594e4da6497946b72b55323)
(br 84
(k 7 14 0x5196e4cb5d2b26ca129c619366794a444b76b858a752f28cff65c5416ac34be5a51a9665ab44d4999438bcbd9656822e8a1f53acb5890e20456a9a9aa934516b2951b745694649d7710a4694d458774eaa25692b5265b4528aaea2f6f266ae93a8bae44192b5252749946ff658ad15a8f946b913aa726d8705)
(br 139
(br 79
(k 5 9 0x531628299759c77999264151551b2c415aa64996a71969b)
(br 69
(k 5 12 0x53256a7a0c7335d4b1070b276cb24c97ab629c774ed27658876bccc53d67658f25890f230f6c3)
(br 54
(k 6 10 0xdd0a3a7925574dd8c912d70fe2b50629cac62a6c4890a4eb2c8a96a354b9a88cb9f8d528cf2354c9374c51ab054553a77)
(br 49 (k 6 13 0x7318ad52eb290936598a64a746a96a19262a9c832249b284cb4e8b53e8912d49d2255a32cd52b4b5455ba81) (br 44 (k 5 11 0x40c14d54555d1f46ab748a8fbab0d5414b54689b32e2a354c5416ba6ecfc18a65a04b946d44af) (br 39 (k 6 12 0x13f1963d9aa4c9e456d4465986246772252b29cad6a98a196774bcad445396ea74958d5495116b8d565c54354ee56a56b5) (br 34 (k 6 9 0x9298a4893348e2acb28614ea691b54428a65aab4354cb4153a27491414fa214b55685ad2c56a1c9999705ae8659aa56a74b5455ba81) (br 29 (k 5 9 0xdd1aa569475d0a391a6627687351052b4dd4292320add4e89348cc34ce2a2b52b5aa0549) (br 24 (k 5 10 0x18a829aa308f26ece44e55d6a8a5828d51ddba9d1466a95a95936b51ab15) (br 164 (k 4 5 0x13b054d440a229cb7464932b5) (k 7 15 0xa322ab126692c14978a7ce42b55d25e7345465316a895ce56d1af454c60a4e4912d47d15e5aab64a192a720c8926ca12669db5e2a13a6a95b45245152d5ba811aa159325bb45465514946aa4b151bab540dc42d8cb4e8b5454fa122af274b5568ad2d5156e8a7a569fc8d3b2573328a5693b433b891a76d707729d3acb13b433244f35)))))))))))
(br 149 (br 64 (k 5 9 0x9d08b358bb4b0a726d4b0fd168719e2759619e65dcc934cd5345c14468fa4d5054e92330d5b2f) (br 59 (k 5 8 0x5c95a64925354f35916e6587b32d170504ea2d96355ba5a88b2b59eb113aa6983418cfa9a472f) (br 54 (k 5 11 0x374629baad26462b547b1fe4eb2c1f4531ec85285ba5c98a4d858a74b93fd969f) (br 49 (k 5 10 0x354c532c98a2a6e8f629daa67992374b76289348d968b) (k 8 15 0x2b2c4af28c993152d52d16e4d94e24d432c453658ad1422e8d69d42cc921cc545d74314a76aa4a4156e20b3314cc5658ad2dc7b14ed5314cb33cc945cd4274b58290e58ab23165f490b5454dd6199e0faa76a8949f4a147d964bd05628d52ac6e972629973308521d4c629cc32e0a534f91419846133430fc7b218a6658cb498c547c6a95a5b942a716241a4699b2d164f18a1f46ab7522374c5495054d50a374c529682a16ba376a2514539bad52ae2a5a9052c65a59))))) (k 6 11 0x99b74b9314277356a992a742c9b14b49546858a322ab199a8616282ccc5318c99a8c51ceca7a764dd0e6acb0a34159749))))))
(br 110
(br 97
(br 134 (k 5 12 0x2869ca9cd713b9ca5264a6c03d8e645dfe566b47ca7102d74e96ab7) (br 91 (k 6 13 0x274c903db248907e88cd5050e2b14e96a2d52d94a5413b9a9928898c5113a96ca52a810c9224b141464a2d3a39850cc73b48c5125f2940c8490a5a8a91f0d7071163db5d3adb) (k 7 15 0xc94a66a8c91a951027129e95a87212f443b6c5e9b65317458a524147b41c49a553a0f24d53a94a550213a8122e2e2751f41db65eab49489524e459ed3a204e24aca74ccd750e2e275b71114e4da0e26a8125b454a49d4a97a35db6a3)))
(br 87
(k 6 13 0x41c255ae4dadcad06baa56e97a0e888a92c67229d3336e5a41d4b90ca4a79066b9b622e0e56d1445c7d484a55994e83841cad0712aa74884e90e489072b254d722a90c1d62d5162648d722d6f0d)
(br 107
(br 153
(k 6 13 0x2c44996e8390a51a745b90b531528b9b622cb72150728d3aa9a945b8aeaa3352a5968390a811031109d315b64a8b159b54bd083d854d66511ae8d5a296a1668ba74799ca5b29)
(br 139
(br 136 (k 2 2 0x48cdb) (k 6 15 0xa1a74b52cc9529c5296a912c4869aa949453550dba8a92847326c93c38b315c9b0cc91a0c732169350c4f29d3a29e7e24d16cb0d52753fa18d54fdab9d9b72f))
(br 69 (k 5 9 0x4ec9daa639926b70e64192649c91225aa59c2d0744459905232b318e76cb) (br 90 (k 6 11 0xb11238697a59b545185ecbd3935646b7090a05292f4d591c1c529625e9ab431664a49d91ad648d3fad93f1ec54a8cb39d8b32f686cb252429ab0b16711) (br 83 (k 5 12 0x14a4aa1a5e952b716e851ec2cd9691cbc2353a54a8c484bd8c91248b5511) (br 62 (br 181 (k 3 5 0x43496a5edb2a4bd) (br 188 (k 5 10 0x11140b124b929466bb3f1528ae1d75071409626aa0a9d12f2d) (k 7 15 0x11540952869b64e48535599aea742a50d36d3bab2bb7512350f7e54d4329a32146a9ced5b52d1148d4332e9f3f2522f4aa8892e2c5112f6bb2d086a9b214e51537b5d4e939ba852ced4316e65a23239f8cb28d1196e8c2ba59ced5350d239f945454408d258a9a429ab5d4e91551519ba98925d5d4465b952728aa5ac490210aa945575146429aa9d4b6bb87))) (k 4 9 0x48d3adb2950d2f45e9b6b732d11)))))))
(br 147
(br 67 (k 4 6 0x2a26ba183da2cb559b548fa9ea3) (br 77 (k 6 15 0x2dd112752d0b5b0f3b4a4aec8d9656a222d631b2cad44656a99668b27288abea1d3c4a57a56a2262ad450d9717) (br 62 (k 5 9 0x275624697acb215110a365a862763ed50a92d70e1e4a9cc8d5206ea214864ed4f45d054ea5aa5) (br 57 (k 5 13 0x20b734454b42d1f54d231436599e5ead49daa6a497b3353c65c5c116999dc7f6594691) (k 7 15 0x99a9e5332c4350d2328c4293a8313e35666b302c667454344fa7596518cb33d53888cb53c772671f6aa4424497598eea784bc5d964b0a365a56a191735906354cf27cb55988316251b2c25cbd6595ab34895413999966bfb563ea1a5e889232cd4320a5ea53336597c32a42548432cd3a32c8b116d51aa308de9d48a5a69)))))
(br 152 (k 7 15 0x22ecb294414e68512d54af34d4e52f28cad21c32ce6910a565a0a32cc94295a5b94b36e5e811226d8589172d54b2b116a196a8b94e9b658b529c4296a9b5bc3427e9134845aa2919c992d51965ba5e8896b29) (br 82 (br 167 (k 5 10 0xc550caad844e53b7d2b456d4c9c94d5453d90b549c9ab0d064a734d5c4879a8a1b2cad8bd1511) (br 172 (k 6 10 0x9d14f4513a9c8a49086f4e91429e8a5153a1173b90e549c90a2172a7d12b42d2f61e8a10b659ab45caad4324db24485a2a725a97b33082ace8a13745122ccd857540a1a56a2317) (br 182 (k 5 10 0x1166adacb9a9649aa63254f452764f69a5ea0b331965e9aab512e40a1a829aa56c5d11) (br 187 (k 4 8 0x12d9dccc30e24c974eb2cada2a7f17) (br 192 (k 6 14 0x4d5655c54d10a8fa430517356d4b24d334595d962d533839335195b451229096ad517348e766a94e5aa2f0d) (k 8 15 0x49cad5b52c82a966dd4c2d2a8cad2147ee6486473b13648d4325e4aa0b879d93b52d0b54c832cf3ea70274d5436e691a2d2db5e8c85935594bd35676b516922d234853f9d88125d9f16a90a7f3b6a95a88c5c32e0aa69438b89cd6d1f41d2d9dccc4fd5bb9aa65cd239d9191e4a13254e4154d25b3b99827f3b26d9656d15218b8a48b3453556b9515360d4320cb35389aced052f66628aa9525115a845d149d5d4b54844896ad515264a14ad4462f8b)))))) (k 6 13 0x50ca194e5a9ad9f10da8b0e135909ce7ea58b10d32152d3d91a86cb22f2f2cc3e94e5a966a32b491a8707)))))))
(br 106
(br 87
(br 89 (br 92 (k 4 7 0x1cc1e4fa8683e9e51a36ce41850d92a2f21) (k 8 15 0x9a9a44fd142546d66581a2a64414db2553a8cd4442d194c91a5e98a12f40904409acdb4ece44ca1a0b32b4f50711a99ae92b50d0b9294359e2f2104e8da8d50532484db8c846a32a0a64b24e47348c91a64d3151154863248c73348545b69d25436d3a45cdb214c9c44695a86a422b4de928ad1bd3b35e2e2291611a93a86859434bd33b99041cc2f0b9fe158f697cac4eab41ec6f4692b4ce4ea194c909024ac6490c1d327927a3e92b41d1943442cf62a0d35d45e42c9)) (k 7 12 0x9d21499a4491a86ad29e90a1a4151621c3312948ab57a58a0c94a32252912655a9509f628aa43490a5506b92528c9922f55a245215cc1c1ed2f2562e5752512a97c5e42458b11c4c5414955e9238692315649ae471255b6d70e699a2a9189d4f48d48e422a34348e1a48cc94589920e3da1c8a93a94c157a274914652908590a652aa7))
(br 92
(br 60 (br 90 (k 6 13 0x9f06f1ec8720493599074fa3413e3da347d2249328d6622491228936495441d3e7f0291548124ca35995b0b) (br 144 (k 5 9 0x8d0ff2353d436a24ad435167f250479e8daa68fe6291b170c95f6a35d) (br 156 (k 6 15 0x20ccb35c414cf4990e44a324154d4ed8a238974fd171f51a22e92a347d5284751acc93a32468fe9f0c5ae85a26a9a4695adb29e3fa4e4698b0d) (k 5 8 0x4d55d164db2ba811663b9562ca34951b64a9564f88a20edb08a9f2568a91)))) (br 42 (k 6 11 0x13f1149a91a62a16db45d0d13e2b5b651a5e85d449a8fe25e51acda5114c9a890d25e51cd47fba90585ad49a8624e5355748a2c85d235028687d2350d575b64888136d0d246a285) (br 33 (k 7 15 0x4ad51204a8b6d7515136d0546a4e45e16912326284ca146d46ce44986da6a7a8693d4355d27a62a1a991564ca342651a492baa6a7a86a14a6a1a91a884ca7e6dde8931734158f9fd357d08da8a4f0d29e92cf7565f53f11a93c353dcc979576eb2109321cad1b43689a2e8993590b43d458746839ced0b23aeab5) (k 7 13 0x2cc8136c9527a24d1a86c84ad0a324c62accdb42ce499a464998a85946910e627cfe85ad4234c5ae90a18b5d102869b6859c8b336d0d18a46a44da14f51ba8c53088b87e82d353d434ae88fa3495368532549245d0a48d4436923995d642036a5f515992f919268d22e7f42c4f50da8c8485dd56a31))))
(br 107
(br 72 (k 7 13 0x294a30a38b89d25cde234c2515153e932db0fa2347d2762e45e7e5766a81087998a5265b68b079a2aa29512541d3aa784ea874f4969a29a8aa0e9d546bb21044d45564a932588419dc38a25074e89d25c3bac4aa2749526516bd296a9890d4ca39d9964844cd46470d) (br 88 (k 6 11 0x4843ea149916eb51178a97a5a9546148545521575664087d575b6869e41c64e8c85ed0c3f32e161328baccdb2f4aa2556e9d) (br 68 (br 74 (k 1 1 0x71) (k 7 15 0x2f49aa520994696e4f4ab392ab690bf5db68bea351942c8b25e94a82db0deb71c6b211cdb2dcfa9d0378fa4ca6653acc8b36c6d8b2a6da53a86a9436d3a869e4275b649c711f49ca962e86822eb29d5ec549ea66aaa5e4e46d265298b89d408b39f85990fad4455f9a86b414794593527e4ec144ea1d7a25e3cc8e1ab5)) (k 8 14 0xb5314bd0b74e8469f57a629249ca8a8a96a14a20a34c54e89d2a84296aa53149327516592422947b2cd0b2dd214e98a5ec642f48ccfe4227e859c8a54588b3685ece4aa465271b65eb145ea353a0a62cac283acc655aa648ba0abca6a8c93211a4ba74599b65e8da999c821a648b0db1f5324aa76422949d315198a9a422a9aa7455348bd8c86d22c45d2590a8a9d24243ad5327108d528b74e88d2756a4a84092786ce4aea7a86c8440a74208ca38ad53279))))
(br 127
(br 101 (k 7 13 0x28c8b27c53acc418f649b2618a9ad9d664ed4f4f92f4154f2b12b436e64f9476b2564ad675b13b4c53d53e42544b7316562dc99315275461a5366a14699224b15ec8c5e916519262f48b3f8a529d3f4b17a18b9f9bd670b) (br 83 (br 179 (k 6 11 0x18364d7314da8d4e5e54c9793ad5e0d93bf953b597326b9320cf72b2a6989468ad2c9a8bd518994d4f723) (br 89 (k 5 11 0x13b4d6e64aea6b7a4699cbc5cd9395a6691a76b79ec978f77f232a3) (br 185 (k 4 5 0x415234844ca3244af42253a95) (k 6 15 0x17a4593b2b12f5acb795d4d4b42c316569a97a97ccc5ae5e3da9f2328c418d7af1055b8b754d23b5947a32464ad354be6651e5c25697a74b545666419478b12b42e9a8a88b919477f)))) (br 167 (k 2 3 0x9d2d4c5) (k 7 15 0x274b727c2f50d9c93aad2d491a1618b2354d0bb38504b597d9e563141f9163dcacdb42efe1ec97d6c0fe5685a7645dfc16b2f1ee5685d9d0e26691afe22d33439ed930ad572fe5323885a579721c16b2f64e562c6476727836cde99cbd930ac5692a2654d414de7b2775707b4c95a4994cbe276adace91b267b55ca34f921099dcc93d6cbf2f55ca32766d9352a23494c3f95dfd2eb3))))
(br 147
(k 8 14 0x5eab452c45ab6566b18a47e86919dc8f94a890912955a95086a6495aff1733cde2c45f47d3e42d5f4ecee2af2b257434850b23297a2a90e6495a1643256ad9173da869deac9596a97a2b871455aa828b94355e56858a34be675110b1ecbebf8ee97a2d0eb32b2c495f33e728c8771ec9325d921dccf2dd2b4493221a8bc8c35a42979274322f3313e3ba8d224850d266912f8458a63194699c5cbd2ccd209328ee6a1966772dc7f3989f19e8b1329d13e5ea42459174ea44facb)
(br 152
(br 67 (k 6 13 0x2d290aa2c9205392648322495314ad0d68389f84639d0d0b28d335389929d064592a116994a58a91) (br 62 (k 5 9 0x6295a9116a308a7254c54890a8b122308b234a52448c4628a7315224315a449165398a55) (k 7 15 0x4e5691935122c310f49c9064c91253a143689930c84649029c932448c94e48953ad43b8d6388a7833514fc8b21a45a64a2ca55a16aad4490d2052127c8b538894a52a0e51121a5e91a995a52962a44a286d92b5122d3f1b64ad15222f4db22cb38a8954fcb3909a4116b3649029c932418b3448992245d5392a6288b252c52249521aa6a9d2273)))
(br 167 (k 5 11 0x90921a2cad4b47d07121435921a5224ca9c8922e9594590b2c48a549cad29e845ce68a4362aad) (br 172 (k 6 10 0x484a0c349d93221c6f99a822754d92acc4cd66890892049959844a1d3e8696b49642a725436d39a28b34362aad) (br 182 (k 6 11 0x13d26627e2ea0acc22e2e4f9391e4710fb192329930a546e29ab25674509d649224c859cbd3526b3d9da1aa70812973b9cb1213b45649454cb144d4f2188aa44922ad) (br 187 (k 5 8 0x45d2b43442d514d68ab329632465da499a2a42c52549cb12b4a7a8a83cce68aad) (br 192 (k 5 8 0x2346d9964acf54d2b4869174cd664a899629215395b3b) (br 197 (k 5 11 0x1451f446569146c9a2a74b4e3427464a3345598b341912224995392b3d4348aa8aad) (br 157 (k 7 15 0x27c8b0a1c5d412d50e2d5174facc3256a8b9dc4c90b235667d21a4cd668309d2d5668910d97895a6a9d454b59e91790a9c8aa1a0fa8b9332b2671f41db6a591790b149514d4d497c367226b195a62aad) (k 6 15 0x79409924caccc5254a725685862a172b47d07254a5a16a7296cb3992f4cc53996731b88599eb329d0732c979f0d68f8388fcb1116b48b29c9628c9ac8159a0e2cd06324912654e4a8409e55a87))))))))))))))
(br 100
(br 134 (k 8 15 0x2f2a0a2eb31452a5219592d48686ada6ca1a9cadace5393b275272845a92ab9166a5a1853d0d866da8c2655d5a52d18b159192d48515275279586294259a65356dc949a94d45c97a18628ff2328d43145c39239f93a96835dae42a5097529f6764fd2d09350e7eba91696a6e6233ca5c8c9350ca3125cc915c393a96a964e09b9f8f2b51322ea4b2d09328cee4fa757218a93c8c5498a4f94eb324ea37fb2c65828e6293dd497cb5454849d27649e46499471518a65a5c53882894d84d98a9d4b4b52a48b6195eb7) (br 138 (k 7 13 0x2bc9396ec532c9984ccacdb4cca359e5e30caf5ba2228c5249ecad3352ce62b93aa565d1495a5e99856d372f9d87328d112754a2dc5ba4a88a9d1f28d87531234ed3359899a76b3518b388a9e5b95b52d114d89f2423157b231739facec19167313f52676adacd96ff) (br 94 (k 6 9 0x51a529b24e51a94af4c4495359394b532669696e4f4c5658b34c54f32c2de5651a172126285a66b52764aff) (br 98 (k 7 15 0x5348d274ad9372d04d5a93a1fe93a62b347d0a10a30c84b509717d1f42a74924846da632d2d4a5298ae92a85274b2c84ba214e32510a43a5e6d8979b7452e8e3112624c5324d54b9d8e3071274e8ae03f90d15273284b91a3b94a49acc90a7d7224d2350c5d2472f4d84facd4b7fb2c13190cb44dcd4a212a40a6ccb4ba0e22e5eb7) (br 146 (br 78 (k 4 8 0x30c32e2e459b65388b4da94a1) (k 7 15 0x9f2ccdb1966da5685aa64ad0b7fc842cc9b32dfe1963e936509cc50c868a36cae5c4db1b7214b57285097caca348d337f94a08d42d234cd664092d4d4794aa150725a46a649ea5aa35c8a341cb753859a2eb91169b3fd96b5)) (k 6 11 0x2cccb2043e8854451ab91965ba229d0989fe95ba9621fea7b2cb741e423fece2433b30d274d65f2d143518b926cff658aea5a4ecd6225bd1483a5e2e5965b885a87315462232cb325690ae65b3d))))))
(br 101 (br 130 (k 6 11 0x54932a51036104ea5a90ced4b0d4a424d0b59a76b91525cd434d8792432d5ca533117341926a1b5c9aa8214e4193ab327e7624e96ff) (k 8 15 0x266a1a46d72e531256a5bfc4346da285994b455a552515355a8998a97429b2350e1a9a93350e2e2873524631a870d24631a871727698a4e5cace966b1fe22b739d935a192791a6616645a34a911a812944095259a669624a8aa94b7127a0a648d22ea59265b8b32348b4cd3529cf828a2ea54a4b721a45a4e3fd2759aba5fe2e99c887facca928294c342668294c5f061feb310294c5c5b9330dba85f2e44b53c86b5cffb39e44ca62265fe5c5a1265726b94f29a49a9e91a2ca74942cd6f48e9b17528b91f49d4b4b6aba3ea5a811445d2728c8ba8d9a9455555d534aec352d9489aa4aff149b2a9a53a4b0d20e59ca57b21)) (br 107 (br 91 (k 5 9 0x8aa0abd1159da1691c842f52990a0b0d061c34ab2754a276468389d2ae2adb) (br 76 (k 6 15 0x12152cec9fcbc6da5d31126a79375b1b74b2630b4cd2350c50e9e53ca68c9372512a5a953110934ecc348db69097b07) (k 5 7 0x40aa4bd156db4844ea1a468812a50d5ea144cd23978a16da0b11))) (k 7 14 0x21c972ccad16b56c7d2508b494ee41add0711f4cd2320d575ba4a2455a83d3c2ce0e41d6e4cd569492f494b786cc4294972756e20d2f2dc93568832985314ab78f8358be38a1c9783b0c20e91968aa41d3a0eeb34bc59a463fc1d3b42ae49894a4b97f55c264dea0a672f5985292e3f14e9eff)))))))
  · exact (br 90
(br 110
(br 89 (k 4 6 0x126cb28cad1969ca642050d67926a5) (br 133 (k 4 5 0x28a35e52cb145518ff6592743) (k 7 15 0x20e5399e22daea326d2b09aa8e7f98ebe2c6514d79aafab11ee762c62e1356b8ad2c626814359e1ae98d14ff0d485b882929cac66ab2cec6124c4b92686b3d1752845d47a291f654c93348ca344d1725e51a26ff25e9ac357a2ba9c9f5955143e95d5b5456ba0497a72257894e6dabd1454da64aecc652cb)))
(br 112
(k 6 14 0x33c6b91367a8c9b1aeab1114e4b7aeada568ad26d312e65ac3139aea5b552f433d4649889b44cf2f55661c54574ad2352d61d142c55667846a5a569468bae4ab61c146b97b0b)
(br 94
(k 4 9 0x4bd13455fe9492186b2c4da8c6596f0b)
(br 104 (k 8 14 0x4692b5294535cb923e0e1d47b18505234cf5694b4ad2388accb717226c47a9ea535cb99189b4a45299450f1636c34b989a8c2cd1e3da7635e0e5b946295292350550c3caa246aba96c1c86a72a1a0e6bade26ab11a2c61a3294594956112b11ec89aad361c4854e4650619da2e828b115e8a8f0ce96a7eab08f3886a42a730d5296350d1314eb326a53c8dfe11230a944b91e59a344d9d5724a48d48b2c5693b49e5a2dcad445399e98a50e0b0b) (br 92 (k 5 13 0x44d0b4859622ce4494a41d596851ae8f0aea047d6591ebea525d05d6591f0525b11) (br 100 (br 134 (k 7 14 0x89a56b335c4fc7b33c3ca9458926c21a8a52272d26b4538b2c8aa8a2769495d91c854b4f4caa46949e51365a64ada969d98628a7127a4da645999f6165a8c456265191597ab46552f6d456cd65a4be424c68a9fd0c619aeb7) (k 8 15 0x1ae52a627f8a0a3d534a4ff89b064fc5b4a589d2440cd65f2d2da3696154c65a5eff20497ca65b212ce585432dd079088390a88ef46d4c66b5d06596e7db6a22be911ae8da217312cccf4fd5a42c89a421f562cb286ad2dc5988b67a7f2f4465b450d749cc34c6baa888998652d4cb2d8497ac288d14312abc2e7e95a42ff0faa2ac281222a2ca65b3d33a429324bd5ab0a868892b15b494fe5a1972d26507908cb41eba0cf4c4fa36b2d0744489ab66ac5061cac89cc459a965e294aea7a4695b450b348e7eff658ff54d234ae2254e0f15)) (br 107 (k 5 9 0x1b50d40a5258b2c908cb1b50258c1c3fe5a86a6442e5b11) (br 101 (br 72 (k 4 9 0x2b5154352d2524cc4c251324148496a1ab1) (k 6 15 0x2ad2d1346d4342cd020828a962651c4fe5587f4c94543542485051752ec3098a468ab0d164291e7d4fc9fab64ee2a30c551f4a7918c31cd66ff27e4453f3391619c8bad9118aa464fc6d8392e9b)) (k 4 5 0x44c899570744459a16ad)))))))))
(br 110 (k 6 11 0x9795a2f4c94c9a29b22cb703993a94b5d2b5b95a4e52f22695bfd7a4ac4eab592db1926b99e628cf2755ab3) (br 112 (k 5 9 0x10d4b48693b05569054c96e13ba2ab4bd83b0d0b) (br 98 (k 6 10 0xb322c45b0c14da26baac9b095a0ec9599568f136459063256655a150b186858c358861a5ad182c442cc47a228b648b36791322c3262697cad0549829e1a4a50d679fe68c4d054da16ad) (br 94 (k 3 4 0x1ff1336c87) (br 92 (k 2 2 0x4349d) (br 88 (k 4 8 0x9b42c96c552a41d3a30d0b52a1ad1) (k 7 15 0x12923c9d0a09f5112733d4b54a4d507444c34e89d23d5b151072ce522dce6479fe23d570519e529562b4a5618a59c96f0d0851d4553c9459e86dcd48223c59bfc9d5f62a52817b4ae824393253c4d26ad15a5291e8b08ac4d5a9b15ac32de1ac9))))))))
  · exact (br 81
(br 90
(br 112
(br 137 (k 6 11 0x93cbc9556c97a0e2ce7264cd55d26aa8853efa9accd2d9cb1227296aa367576d264b4441d354ce724d50764ababd) (br 97 (k 4 8 0x13b6ba0e4d97e2fe671712345e72bd) (br 85 (k 0 0 0x0) (br 145 (k 7 15 0x4fe5e4a96e88d4541494b0cd458557445255997a8bd65890d5445a28bda43767e8b9a29a93756cda25b3f45d352f7423451799ce426b9d27f892165e53c9b23d37166ff92a22c91172ecc95997e354c94d92a99) (k 5 10 0x3249f1bcbf41c458f6ff49c5a559264cf3262e5e8bf1dc7d3753e1aeb327dfebb)))))
(br 104
(br 147 (k 6 15 0x2227d105455446590288de4514a51cc3f92e2ba6d1d6596e6b966998b5b5c52b2cb77d8cf89b24998da355118e8fb2469d8bf7dc746d4cf124b551b4a2458596569514fdaa28a52d2d834ce2349) (k 7 14 0x11335097a736352e6b1311258d2d9c9f444c4fe226abec9c9ab239ab5c4ce72bca92648c95152319313a8a946b8fa5296317a52d462644c8e9f5967f09fa6b3b8f91f8e91724a9ccec6bd3c5ec764648d3f47cbf444ad29ea2ce5f6585574e52f89a6c3c96348c7da77334bd1f6b896399234d94a839561ab49224c94e5070891e52d3e9ae52cce26b7))
(br 110 (k 7 13 0x434a16b8e661adc9b17ab10ea1fd114d46ba26b730d020d586a0f4927d115a562791890d750b56b2a49642c45e8bd38d640e563459a861cd4f214986aca4fac4d5b696ea8ce43f96e1fe8ea265eaccfb12386b2d361fc9b43897a4f0d2dd869907da3e91a26d54bc36a93392661a1c5392164289) (br 94 (k 7 13 0x4e4409644d8593fa4eb10414753643a644bd07264659667da27592267dcc5368e84d94f97a4b5124a97c9cb77f91d2143b91e4ec9c206628ed450e0591849921536a8a6a434e2cb26a4da0eb352b24c3) (br 100 (br 91 (k 5 8 0x458eeff09527d1d9195727d25445f689b5c868e6a7) (br 77 (br 74 (k 2 2 0x3ed13) (k 7 15 0x23ecb48cfb24622d4f47df648cfb4789fa3ecb29c7f2ed233ecb223d1f318df171971314a9792f568cb4c88b6a8cb44cfbab85291a38e8443ae38b19699928fb0ea4e91ba11c47de2d4912118596992c86597691c9499624ad355131d84cc94c70d08b0ea4ca3aa0cbe462772392a228392555d117d92f41e26b3)) (br 147 (k 6 13 0x8f22432cd5494ee4951e44c348119654563478cb495577dc5c92aae898e288a7c952ae97a225b55d474774f6a23ed3d9f91644d3d96acc5993e67986899fead) (k 7 15 0x59d4d1706d5c5495993ea5073436262cc435664593e87255fe2cc44a0e20c5d0d6b9860d69fa0e968f2b327c8b528c3296f68d0d759a2e86a4a6aa22631966b8d72b62e4a93e869fc83a46246d51c46ad5d2f445076b8445aefb98888a5e59a4683b5ce641cd54be2628a32a1a4f9c47f528634458735)))) (k 8 14 0x26a9f96ea8a042ce920fa39a34b7409244e42ccbf23d4a8d1399a9fc1fc9d06449b1a7f2740964204b26109b59a1a2845a64e5b91ad721c328ee2c83921d66a5409e43fca52c892a48f21592c83e8ca6d3cc3491a267da2d36117b19499f9e5699396eb111a93a66296463ed3348d161fcee10e3d8f24bd3f9393a35ea2630a51f48723cf2218a54ea340f28d294a99d517919f689a6d664e5491356b93549c8d7f94a4d96efb2daa7a4e7f963102b3ac93b52c8cb19171386a243f90e8986b2fd1a167275288b45c44e1a8b9dc49cff476464351f3fdf622c6b49c8989acd3699))))))
(br 112
(k 8 15 0x434a7c5c4c8de5b92d2f64a14a9ab553927f258bcec4954154cbd26e4fe1a8293a5e859dadab179dcbcc31665e96756d3f26e9f13f5294264afe2f33029daa6b86d275930d1ae53a9f3f9da6a325354089da9d255e844a9f3b49d372fd3e27ea9a6a5f9aeb327e66ff132529ba4e94e24a7929c53a4a5fa242cc816a9625093a993243bb0e1a4cd25264a7167979256bc367e28299acca730e6a35ccb4342053258b549d8b84ea9c8c93a86b2c8ca72dd14e92b2453b0d7b23)
(br 110 (k 6 11 0x474a5a6653b5c4e666a5a22c306f8e8871b6b1254a16b8db2f50d61c8c53c5096e7d918a64be769990d2f5872727e30c9e3f91130d398f83ec9d1d2dd114e53efb1ae6d9219992136d1f33d8707) (br 94 (br 97 (k 0 0 0x0) (k 7 15 0xb2a714e7d1feb32b44ed3626ea2990852b6a29acc409d40bed3b4d8d63b82a886baa7eb31a4853e99656c9c828d24cc741b47d4d87d56ac432d322c8cb3e89dd452756a4436cfb8c96e27691954853ed361b6621f69b93a3a13a86b2c41caa42a1ab304ec65fe8ea9d0e3fcfb1fecb4346d09965a754ac9)) (br 86 (k 5 9 0x23a98cd48d26d2713a468aa1ac3ececf229512b30f2588a5245130d0a79a8a5a8a32db) (br 88 (k 6 11 0x36a94c326c8528465a744ccff6da4a86a2e7d89f4850d13e3b9fd196589da4b2718c48c997f9f7195989da4b171fe10e3b9f49d9dacc8bbec86b2d36d5) (br 100 (k 8 14 0x12a6ac844652ab336c4696f0d09914c495079da5aa716efb4a90a11a8109759a24851ddaa45c8b9f6811dc6f4ea6c225aa4354e354811dd364289f2327729c9b4ea1c938d554d372750d3b83fd966f14ca6a2292bec29a253e6d88b9f68d1739daa2928fb4c67b271aaa9a8a86cd446a5b1959853232993ed2a2767d90ab3132299f6954da940db3fd0d5391f3fd42550ff539e52a1f683a04db2549b4e94ac3) (br 76 (k 7 12 0x475f63ea6d1929c7d93b6a52593ada1129ba8837a6c731f47fa1d1a24f3b24f233ec1e49d3d9967daa6ff8cacc276a732cfb2cd369891a2fccb2ba46ace4f0d10e8c829aa28cbfc7fa1d664497e9f041d45197f94adb) (k 7 15 0x22432c9f2cc40bec3ed025344a32550812a9643d2326d04911a4da246bce502102538f646a243e92445d0540965664e5199083ea253e11a892ddb69d085275021b4ee908d73fca56d9a426cb3298b24e89b37853449e4449ae9391a5b826e2e3ea049f36d3a91)))))))))
(br 93
(br 112
(br 145
(br 134 (k 7 14 0x18a4e85b1fc6d0da42cbcf2d8b32a8922995a4294dd2f71a1e579324b32f6ae10679265222828bb26d2cb1252d6aed8cbe95d29f234d2b697aaeb3ac8994f71208120d4f45c7d22d4a4c86b599e6f2314bdb4b544c8a71f49922cf224e7f5a4d69e962b7) (br 94 (k 6 13 0x32449c6ed4d674ad3f1049f93e5e2669d2d67a26cdd58b54245195893f27e36922aba2c8fa7eaba9d3a22d2529dfecb13a5a899aae2db3e9d2d4911424894a5525e5eb7) (br 139 (k 5 9 0x2669c93a9bc44214c5a98991eefa9bc944d94e59aae224995f9399e962d527a2af4f47d3acb) (br 154 (k 4 10 0x4acab9415e55d4cca72d566d5214b7) (k 7 15 0xf62d49b29532be96e8125e9d06b97a9ed513d536a63e91a9b895cbd8a54d371b4816488fa4e6755c54d674cd2735cbdaa47d2f3d89d2c73712f6a9925fd4e222a69d3fd963febab313a1b4912d5aa23f531ec9d4dcff1574cd62a5a7a5f96a97b544bdaa7fb2d673f)))))
(br 149 (br 147 (k 6 13 0x9d22f0d6248bdfc27a82daed24eeb24c551564dd2ff1245d3bbfa32d52326e98a4b44fa7597572aeb714262996354ab5fa0aacc4455e969e859afd3d5667626589224c95662325) (br 139 (k 7 11 0x131564c94f453b0ccf18a5f99f3914bcc94ba8aae52cc9c3c9430cc9a98c53253a4f66f11052afc52932c525ea5a9ec62fc672d2afd5c295115f93f8725e338a74ba992f26d8b474c4d8c5f93e67a5f575989f47cbf99b54868cfa996613e9799f532ceae33d4f24ef630f1f2fe66cb) (k 6 15 0x2b2c39625fa9a9fa668ea965ad4d82b5459a1a1539db12b3435332f2664e89d459534f89d5e98986b2cb1a669fadc33cc355959b0aa6415aa3556711))) (br 153 (br 139 (k 6 11 0x12f2c29e97e6b93d9bc4498a6a59d7d22ec229cd74fe7a4bc9ad5d7ed52c23b953514d5b3ab6354658f8de47d3e2ab614f67e3557ecb) (k 7 15 0x4f5aa629925ad574bcc9a9acc2fd196a9616597753d3b13ab316e63222929646d1dc8b2c292a067f1f059b2cd51dd118f8cb97cd4112a76a942629925b81cd966a96f534fe3ebd0ce5faae9799627d4f355252dd2f5e96155d2f2dd793266b27)) (br 97 (k 0 0 0x0) (k 8 15 0x47ccf4f567534351d29f3513eb08ca4ea1b3f2a60c65ed4e4e49d672f12f33cbd47d67a98894f5671724e8f93e9a95d29d4f5ebfc495624967a24aabd4c419977323f63868cb4e55717e734f8514a72d63ed5099869994fea60fc531ed3f7fc948ca0a5167a8fb2d664966e49461d2d53ea6b996b506c70d0c5274cb4f4cf4c9aa49587a9aceb30e6d5aa73f9786aacc2cc7f58d969920d5754cb70a99e459aa74b2c52d8697a52e7f252a617e991337986cbe4e61d27192928ce14efeaba722955974486b249d6597d4ddab531aaab8bcb564a356724f596b30bf3565e2b6d5ab8d59cd8e2f3b)))))
(br 110
(br 97 (k 6 11 0x28a5593b1f5e531284459b65ece448cf6274ad8b9172b4ce6dc441054ec452a18d3b40891cbd39909b686adc9a97a28ac3cbc4db3d1f9593745d4fab93b4dd5747db61358b97a90cbd4f4de6707) (br 107 (k 7 14 0x49c998bd4eccf918a4af3234cd3b8b93b24f338f899a46bd079b1a47177db5448cfb6a88cc8cfb2dc715894339171434bd17a67b564648db62cd0d9d933939338bcbc869662730d2cd6213646a32b12cc9729d7a1364baf48b2752144942cb11799a4e658d591855c5df71104bd3f9a98b1713d9a9ab2114f559aabd99827666b1c5cc5af6762dcb145db707) (br 142 (k 6 14 0x2447d5a91a5e92a7320d2309b25c936a95a4b4a29ab59488d52b52da49a4314ad4d9113145698ad5489e440956a11075e9960fa4d90ebd6a89bc7cfb2055a50a248396e32e8a225aac9) (br 147 (br 67 (k 5 8 0x2c4c98682320d3a39b2c9d89f39b064eea612c6f13e814644fb2566d50659cc5aacc8395a4711) (k 7 15 0x6a95a5ba5f3b111319062b5672b1aa5696e88a2ea0c8c48daa5696e97a766f11259ad46a95afb06348d336a90a3555a9785f8f614d454f92f1733ca4912bd65a3291091a769b6a95a1aa4ea45969796e69246338b58c62cdf6a9a469da6cab6a8f69783fac4a10cf458a65aa6d9648d6e7308b124814ecb588965aae916a8f642a5e18b2b48ccb8896e7d)) (k 6 12 0xb5a6ad532c55daa569969cc8c2f6c7071392a699c5daa9793331535889962a2d5444cb7d864a82d526f112dc5a57d4e4c96a8beb553788a7e1929cb567665c5d3731)))))
(br 100
(br 97
(k 6 12 0x47c2350d97a9c869029b3ec36a844c9b67fc443fa4693a5e4ae3e7f88d0f21da544f12a632d642254b53b9162d61ab722e90a6e6d9ff07)
(br 127
(br 109 (k 6 11 0x13392afd1f2323ca5e1332f0fcde2992f3dacca712f4cd7e8f83ca64b127c975996352d331249d53b544e8fe62c445994e29d4bb1ab707) (br 134 (k 7 12 0x4ddb43cb6290b152717e4f5754bcbf9386562852ea639a468b27d36cb05f9e566ad92149ea622cbd2cd9611a99918e23dc945f87f5a57b624bdad5364ed233ee4e2048d1b58ad505ab15368f94e48d9649df6b7) (k 8 14 0xd5214438d3332d52324afb035a7479659339296e26d3329d6a6aa2c465271fd96409aa62a0e6d24eaba96838508c6fb9f852e7e8fa4ea498d9613f49e42cb55cb535525918a12fe669f1574ce4208514ea65ba672192a5e83a229516a53a5e929215ad5714eb5a42a0cbc96a429fc9429cb59fc1e762357b12152c652723283b14b565815cfc21cbfabafe1f8a6d527e8f88793b2d117d94948483b14a9d7ca4c9e66b316abca96a7a429987da66ca8fb4ce6252a164a31452ea2cbd3c9b5ec8fa5b192969dcf49e8fb2d642ba93b92c9c20af249e46a5cbd9632d372851f29d630aa8326e98bed335b93b4ce0ebd)))
(br 82 (br 131 (k 5 11 0x8b888c75ab2b564cb56d4f4cc3f96a16aabacc8bd8c5320d336acec999269d) (br 136 (k 4 6 0x49d1d1377d9974506db6a7a60e3ad522e9d) (k 8 15 0x243452744bce65f6ae8ea9a4968a36cca18a939e4b51b61a49d3a9924e7d9354ad1727d3a20c4312b2fe4e7348e768e88b27cca2754d4f48b9b44bc2cc962f99117494d44590a92c84b30a659a7e8a1c4b9a6d89276c54c4389f64c9172ce4b27312d8a9b3586b2c5453f5988d4192699877b1a9e236628e8a993e29ac647c3cafd3f59cec20c973b9164f8a652d672b13f598a64ac7f39b6c4c51a9a98b338b845cd5174953d4750d4c5f613290b8686a6e4f521b5aae92cee4618a9f16b0d1f6629b44487962a2c3691a8685acec99b9858954b5c48315445298ace4ed5))) (br 142 (k 7 10 0x4fb2d072649b1494d4db888932ccdb8393d4852f5bcdc36e0e4dd6e8124e9989d535964fcdb8896f45036acd320bec549c894e85993271194891fd6a4cc892649d3154e45cfb29290a6427cb63c8fe8926aaca5e90ad458e2e45a7536d5) (br 152 (k 6 11 0x32d331969abec5ea3e839274bc55cb56a9971741d119595121b3f58c9b97b1f1ab079d82c53d6ac5c9ea1a3bcd4b7445f69b) (br 162 (k 7 13 0x1374945f8fe4fa7ed532c4349d5fd515353fa9ac6435671f2667d933658cbab83566a9ddcd83bf95b52cd532c4353fb993d435673b09fb2d579dd4d335064a5b890dcc27f3b2cee6cb1975353d3397a2327) (k 8 15 0xaba744e932ac8aabac343796a8b899dae76a0b5420cb39d8419673b659f699a832519613a4b962cb53e1a6a90d355672f17e4a9662cdaa9bc443550d11686a746aa9a83d8c4e96c7f5f92f3546a9073553a20ebf22e96ad72f2acecfbc0873194810b63fa42d50b69d348810bf46a7a16cba1b92fb48fed502d6aad455d165a85ba2c8190a742d255469255a8774e8a4cecb56a96f0db6819c9d55e765b89d47d9691d4caeafa236da26a9a246b39e93ad512f1e52155d32baa9a485572765ce5e38c9e4a257270b59dc7daa5bc34505aa92beeb21ab2326b2b23e3553791a0f3b3ee9e9b)))))))
(br 94
(br 106 (br 72 (k 7 12 0xb1414274d64e4699089727d0e4c4a9a4699c9d62cb1530aa45a0d339894136c6b4bc514163a57d352ddfe1f69998d2393ab40a282ab49b275324149d264b726cd226d272ca72c5106658a67da963985acbd2136c2d66ab191883a74b125e66d7) (br 88 (k 5 9 0xff4c47d0da4e82b0fc534c5f69b13a1f50d4da62cb0aa3ea627fab43696a4e91255836a252ed7) (br 76 (k 6 13 0x37acc7d224ad32c11a82d4444c9c908fb195989d62882dec4ec847f4cd4e46505568b35abfc379272d5f6408819d8732cc830d6fb7f83696a6b91a6c112813fe0a26d6b1d) (br 56 (k 5 10 0x1b44d8fa8d2d48c8ff348b58ea74ad059a6ccb2b4d735898a3a39accad6d8ba19c55ad50e89) (br 52 (k 6 10 0x26c8522c2a9363ea343ea5c20f596b90e9388b4cdfe8ea74ad07b174b69984dc144dc6455a4a4da34da07f4ce7a3ec150a89) (br 44 (k 5 8 0x1fd3655234b519c3033f3696a10e9b33a2435eb2105029d) (k 7 15 0x5516a7d4744d94e03f43a6cab269022284fc9c6b8ce7f20a2ea6c92a34da4154123421d3653956b52484fa6d0a24e2dc9b16a37a35af590b54dc753a891364e95a414db20a35ad49d449446b88fb5eb21f502288892b4429f5817f83e98a49564ff2a88998ce426c9d2089b29c9d2a8a726c6d3e8db0d7ac9813e9b4aca751319))))))) (k 7 15 0xff48ab4599870723ab71192b5077fa6299048c65391a4715b9195084ecccdb1fe48b0e0ed712f4881cc494bd21488fb274c6a61224da744cc74d7b08ae55c7f1252110e41a7413b5952d0e276422647d4965e910874849d4c9c5fe07f43a5e24a42994e61a54c53932ff43542cb))
(br 106
(br 72
(br 109 (k 6 14 0x2bf2b1cc531ad3348c52e628ec7c8fbfc4f95a41c1c3896e890ffb18a63fe6647d334aea64ed2f91a9c8393b2262e4c820ec7174ce62264a74cdfe8eafc4cd3a499564b88b14c934cd4a2dd62d7) (br 79 (k 6 14 0x23e8bb2d3726ca74acfb2a2c3aea4e4899f94c432568fa0e14cab5f8995385329d6b7d9cc7d98a33d969326a8b899316ea4e4992253a2fccb0e4992267e32cf3330bf316b6484792c4ff23) (br 134 (k 6 14 0x49c7745c5453fa9ae6b19538fa6e3fe5e58c9ca93538ba4f3b1172d6a8cee921547922cb2525751046d449274c82fcf22c95131532ff35ef25352745ed32324693bec8fa4698a4f2b) (br 139 (br 59 (k 4 6 0xfb0c64ed067dd8c93a77530f6a7a4f23) (br 54 (k 4 7 0x379e4692645f9ae538ae225233799e8b) (br 49 (k 4 7 0x24e7da77634cc93d4d23) (k 6 15 0x12b1061f51f31656ada967dd8c4ed2740a43532be62a6a314cb93ccc4d84e9ba4e6bc8c4e66649cd7918c41f5024513b32cfb4188d12d115a6664eea69193c5a8832651a22cfaa689b49d3a59)))) (k 7 13 0x2f97e7320c2f99e934cc2996efb0de32d7e67c9c67a772313a3e85293ac51f51622d494e4691887d0fa81228c532cd72787d127458f28d53449d169d4fcb2132a724693a6ccb35cc62669598a918c51f64e8b3689d1f52732d0748cef21)))))
(br 88
(br 107 (k 5 9 0x4d55d3e92799a4ab313626d274e957171499aa325bb6c4e45136a9248d6a3ed272dcf30d) (br 127 (k 6 14 0x25f539da4ea4aba4ee6a659359988ca6646b32764096691a67211212d536524e22b4fe9a96f0d0bf8c8fedb) (br 77 (br 152 (k 4 7 0xc0a735713b8bda44d65745484659177d926b5) (br 162 (k 5 9 0x9acec4952f2de771f08ba6b3b5990649c1c4ed574bd668fc9ccb) (br 167 (k 2 3 0x56c34fb) (k 6 15 0x20a9aa42b347d0d093a3e8388b23acc83b59411331f41efa9a96f3b119575255056624b3b484b58fa0f5902b4bd6686a3f2312745e1ac5a3ecb0b52987eab96efb)))) (k 6 11 0x10d4c45ba32cb09f47d0d65c9c48e4efb1334851f4ac45c8cfb8c8cf24b170ce979f6434ad3c90d4b88e879382150f2798acc3f8b34347da3e86a942ea1a73938a4933274d662bf))))
(br 76
(br 109 (k 5 12 0x9da47534f428a871a47d4683ea354e5684727c839cd0d628fe2a73f56c3dd8e32ff11a3f98b31) (br 127 (k 7 14 0xcb4cd231e43ed3311b991334397f85368792d5234cd0216abde64816144dce4b212fa9a7b3b32d33b88fb54d23b3923ae97b4dd3f49d5727b2324f33a4acc2c6a893a9facc1cd3a9fa7c4d97e8b9d84ea7a8ca7eb32329f17e8b9192729c7f11a4fb16672113e15a6294e21d4c7310e5fa429eacc839d8794bd3d484bf918acc9df70d) (k 8 15 0x93acc8124e12795917054beb249d414bd021032b8e87d8f2b34352624d960b51fd21204824bcb727918550fe792ae0ceb327e3e2cc8383d6427c6759ae641dacac8d6a5a7a90c8e769b11f41cb33ed02419414bc4da5e599f64be6639a064e26655d6b7da063a24e8eacc8b3ed0d49a1c13d9da5f195044dad4399e56610a3c96a9ca05494844f1646d8b8628ff1713c568e6329e5214584da473b1fc45967273161aa5)))
(br 60 (br 64 (k 7 15 0x26d0d24c4ba343f85226cda166413ec8b0778b99e2946a7a8e87a11629c353d4743d3282da3425434b2a506f4d84da1d16116a526d1aad18a4d96648cde2469b49c8d18e2e45c9f2ddf69d08d5995ab5) (k 5 9 0x9f125599b64588baccb635cbf3fa9424ca5599491b4932ae1ab51fe1fd4aad)) (br 56 (k 7 13 0x6ba426d91a9d3146bad44e8aca7425528aa294ff5a9645a48b8c68d4e89d31465429a429c6f144634e95b1904d0b50d004290ba51195192a89d8c6b31026b87752c5c9f0d72954e37b6d3a2cc8b1b4492748d56826d7e358971b45699d0eb322c104daa4c356a89) (br 52 (k 6 13 0x851663e837accfb4d86ba35191ecb71f46f11a4d9654e9d05d2a91720a46accdb4ea242a88d4e94ac50da27502ad) (br 44 (k 7 13 0x19d1a269165506716d21468fa8111a908fa3d24e3181ba422d8de33a951a1cc8ba425d48cfb4d8a52348cb5c6bc9c2e86f599169b44a74469366d17e4488d274ab6b81ad212fd028d52837acc8b4dad450451465394ea1a4689ca75210954ac5) (k 8 15 0x3298a2fc9b368faa510d52a14b52b45044fc147fce53a263390829d1f51a275274755a234b75a924998fe86ad20ba2891a236d25b073539ae5f9fc8e85a2e88146cccaa5044f90559c9ca0a4e6306f3edae29c6f3ed4a8d2dc3e9f62946f19d661b5169b4e88e94a4dc5c0ce97a1c4749872528932741ca951a234930ce1f9f6874dacc21c41368bf21e930d5a82391ab30b322e4e2f872505692a96e3fc7421d666dbfc458fea556a2436b3a2687a3ea7a429121121a8fab32b2a294b214e8a2ab29d2358d628b336d5b19))))))))
(br 107 (k 6 14 0x46ada9f93a9aa052143412a90ccd6983a22295116596436d6e65d243fd076da2e691b665c6436d0d5b8c34853383996790276670732e2e32e42a1) (br 101 (k 7 15 0x4e575494adaca9429519a28731c89f7fd347fa638913e8bd04529447f94a690d31d13a249ff11121a28872953a4752727493a762b646ff598b38b83fa3e2cc9d4d3fc9b2947f9f7418689d246218a659bfc53522439370d13f7fa1a4593a8ec85054fa64244529230d275164850d4153ea1) (k 7 15 0x2345b1b4491548515a4296e910918896f490b74890a4c4d224493391867fc644296440a6a1ff112de922ca727114a838ad4167229a9ca0ead488e22947b9291f41d6e429e44345d17e8cc94a6dc45661a40ab456efe46c1ca9d05052f248a93117fa2e91883cbc83bfc7f0b9a56a799c7d860ad8f97e83d2d3f58d5b48c2764a5ba5e95a7291d4d4a99))))))))
(br 147
(br 136
(br 145 (k 4 9 0x25ed10d14091e314e14eafa6aa6eb326ec3) (br 153 (k 5 11 0x292d1314a4897b54bf35d126293264acc2fe2e295a241492cbd66cb0c995989598bf4be2ec3) (k 6 15 0x344688d5345667908f47d4959843a0ab3ac92a5896e5f9ba891ba5b99e993246299216154d4529692bc992b48f34b68868a4e2e0d5514ab23d0e529234b59b2c264b0a6edd12aa4b149bb2656c3)))
(br 146
(k 7 12 0x8b966c94b4e12f49da7e8b93b22e30e770d6489db256614ac92ccc35e82cd33595c48bac541628a28aec968b2c193472a24ed6566344c565857e8ec92f4a8b85865a55919e65b262f2b1aa689215e5921feb32ac97b2f56197ab4acd13c862c8464956bd3452bc3ccc9d90d4aeb2b4a2e0e69da8e7facd924cd96619ae3258afb)
(br 151
(br 137 (k 5 10 0x1554b5451892b5926e93d3254f6ac3464af4d11654f702c8aa2a08d5192ad58551ac8c9bcb1335) (k 7 15 0x1cc21a4ba2d32568f6b5dcc2c91b5b35c6893f2e70d45ce645cd1498cf23c7325d6632461c794fe8e17dcc2752daae5ea634468af221ca523cb726d921230d62a2c3261a5e9fe46cb2e6ab086b2d32b48b345c90a6b23649236e97a70b0c58eaa9e8279bab3ad8c9515532f456c352161cec35d8648535356c3c5cd11e5962c25fa7b6335c9aaa75b16124268d56e65fe1d6733))
(br 106
(br 171 (k 6 10 0x89564c91335f92e5b92b43482b44bd6584d96e7f56cd7898c92437135d5b59d8cb8ab64e8cb3ecd7516b256cd7449211849d64859a9e3ee8a6bd64f3ab1452b290dc55b9593d64583565057da4751) (br 191 (k 7 14 0x2cc8b9214dd4b59844af479265171494d6b66bacec3232473b16b47d5f0cb33a3c294e13396d6624c6f4592e4f8ad916b35f96f2b14b21d664f9ae5b8fe4dd3f4d54529691d24b1a7f5907f5f99699b0becaf8dac4ad2648c4c853313) (br 196 (k 7 13 0x435632753f1339eab289855a753f309353451726b632753f48852afc874f505a8a24a0ac6a8da416487489bf63ccfb193a4ae7e206424f6a34916649845acd366795689848a2c9d65a6459ac69f93a4cd3735cfb48c438d6b32bf134488ea24b0d8c9d546d22cc22d673348cfb1664fc4c5995acf0cf3fd164eb2d322de7fb2c9f35ca5a42b31ae4fc4d936b) (br 181 (k 8 15 0x141226e158c7d997511566ba462f5967d8791c4a10dd22d5d3cb8567590a558a8270b4a1cd632746ba628bac86470aa206750acc811ae8b2f6b229242a8a1a15d70942b322cbdac8e48ea82a8ac635d0dacea495ac6a8a1a1c250acd0d2f6b22c6a8a1aac9e4e658d0d567524911d9ea8258c8d98905a887d967354fd5313f56d665b95645cad0daca244ad662747f659564adf6990fe19c8b1d566569264c51f0ce45acd364f8b144dae44d6ec9) (br 180 (k 5 9 0x2c4810e1d9a2e30921436c6790fb32d632dcf29d23a44e82891c351) (br 76 (k 6 11 0xb1e4ccb1227511343522c0a428b2429d246a0cfcb2d449f921b18f24e9214ac9dbe890c35175918154693a9) (k 7 15 0xbd204b343495aa632cb39a91d90a1a7908b48959c091d37465966b18fe5f09168a1a4f902751b3595a24093eb728e408cf2ac7e32c4ae291aaea2c32c7b458ea1cd6e1d4b733f3cf20be3a96e794e9175067e4d4a594481a8d24c9afa5f593b18fe54d21435164e8cb9f99358c7f11e9d12667956599968b1d4a0cfe9259)))))))
(br 86 (k 4 7 0x21acb34444d8654c43c349b166ff44d96c9) (br 176 (k 6 13 0x3744c9622662e28ea4a8b594d61a2c479474996e8485054cb1566448479567fa2407d228eab2995eb2c869795a5f61564ec75334fc9e94a2e96290d2499964795a57965b44e1) (k 8 15 0x1a2629326496344d2b4dbec3c99270a4c384c995a42c31a2514ff64882b44c529426c97274ba388cf8989b1b49727642c91926ea24a2a1b49ce82c513428b138b2579527625649ea4289b244850d649fc90a2e59d5c325169693abd08ec853f45d16565132c61a19f2b1dc9759b153225623cff5ea1a995247f9564ea242a2b1a5a8f1fede9f89944d21868abdbd3f4e90d2f4b37fb241c48252a3a898a51b53347512a4b4712cb)))))))
(br 153
(br 63
(k 6 11 0x9cb44c92fc2de424fb5c731c26a92e9193e64a4c44d1d68889b4459374997083ee26d14fc89a7d176a8d55eaac2229cc5d2b485ba35d9245dc25eb0c35d45649aa131448b2d5264c95e89ac4da2cb)
(br 75
(k 7 15 0x156d530cc90b141672a4843922cb4c8a735ccb64b146289aa225894b3926a59225a26a992af9c42cc6bb0d922cc911b4c922d965e8d726a90bfca557daa8d06e98aab24ccb14a8b2767232d124c98664adc1a26b97a6aacc5b97abd9671330c4ed67179c99218a6e992b3166c344d32e1)
(br 51
(br 69 (k 7 14 0x8d3145b8d7389056291a16e3ba233554c4993f1770835da271234619ae5fb84123745ea22d11666b97e5b95355b84533911a41c8570ad2a4964166e144cfb62870acd865e88d6aa42991864f8a565b2432cc35b8e289) (br 91 (k 2 2 0x2f49f) (br 112 (k 5 15 0x284ab2649d6a9a25e992b320e41d1f59a7c9a9924ca571335cbf24c5f97ac3) (k 5 15 0x4bc5f9ae61b14cb1a24491e4a9426e98a5e9926b97e7d8c5659c48d))))
(br 45
(br 69 (k 6 11 0xfb2acc31ba4c9924998655adc3e9966b96eaf992711925692a6b98665a3423d966899232daec51073249959a4657499898b72f586e1) (br 159 (k 4 8 0x7fa563160eb348c4696e62b2c931aefb) (k 8 15 0x234c5132e12dc629c25b8349a98a7096f5711a7096e384b7c08894893c564c99a98a7096f6f0f2648cb628c6324cb2f41e56649996d5468264f2b348d1324cc37096f8710723d66559f6619965b8631928d13264a5ee12dc599567d9866596e4f4e8af9fe5facc9332cb730eafab126618dd385322c9122d683a5ee1234c532cb70c559a465b986659f76f3c8dd224c9165690d15997e6b9565b9867d9967927865b14630c559926659868d07959a468992661b84b7c3e644698a0f2b330cab7096f631496291a5b9c32d)))
(br 39
(br 69 (k 7 14 0x35cc33247d97e6b9965e8d76e9323fd2364986b716e5f9966b8894e4995e89ccd5ba648b72fcd1326be7111120a58b2c96b2586559f632e3a12c64da4fb898c96bb142cdaa618b327cb724cc3295928d14e3546a964c912a99598995588b97e992dd86e1) (k 6 15 0x17e5e9ae6e992265c2354c94684cb851d3fd8ab32dc35e0e6aa5e4bd2d55c4c2ae26931c25bb0c47aae9c91a62bec4fd4f2fee635a0a6296ecb))
(br 33
(br 69 (k 7 15 0xb32acbf374d732cc9226659f655ac2a9b149798c6595661adc6a9928d1073249959a265ba4661b844795a234c53856625e83ace269196e1aec5658b327d562dcc57ddbc384b761a4620e64932e1234c5598b7234c57d8b7234c565d5c3848d31566919f65b9973f) (br 159 (k 4 12 0x2ac990ec8f9ad2b1ecbf24cb732d23196fb) (br 171 (k 4 7 0xd695acc7b24c4698a4994e6bbeccb) (k 7 15 0xc51968d16691a263d98649b84b713b4ad668996e91986498b7659f78705faccc3958b329cb79d956344b7659f76319697cb4314e1599a22cc934f8b33449f9681c598b32de763d8b32dd56314b7659f76f))))
(br 21
(br 69 (k 7 14 0x4097a1e549125a24c992b71665f9966b97a6e992710ad4893227cff64a344c8b33ee8a558d7b0897b0ea6c509941d662cc9954d5661b84648c32acfb44d1d35d8a25ec348cfb31abe204bd2c46193ec94685ebecab30d6e1325facc9f2dcc370dbc538e1315669186bb24dd2f4e1618b72fcb3234c57d85fadc8d3159757) (br 150 (k 3 5 0xd138465b245ea6549) (br 177 (k 5 12 0x1aa8396f2b44c932ad3b32cfb1967ddbc7d99757) (k 7 15 0x55b848d32cc52dc2d6a99ac89cad6691a76559867d997870c64698a5b99632cbd4c8cb648659c4c557cb29d03c9ec4e9ac4caad66618c52dd967d8b34ecc332cfbc3dbc599fe919869d9f66587facd1324cfb32d3b57))))
(br 69 (br 159 (k 4 8 0x11a325c241d8ab32767fc8cb732c9a98afb) (br 171 (k 5 8 0xe12dc6e97a70b0d230bf7088f62917afacc324bf5b91a62bec4bcbf5b91a23d8acb) (k 8 15 0x2ac68accbf35ccb2f4dd3249093e2fe565e8fb32d13125a24c992b71923446f3256e390fb2acc35b8fb30e2292a5e630ad4893247c9f3fd928d1321971727d2b344b3133133ee8a2c499558cb344d7b0891b0cfba9b14344bd5ed2b89a2e918d522e95a646a93307598b761b846a93e5e97e6b9ba9199664890a2ec32ad1d35d133ed8a3ecc61f6d530ccb2f4b10b330cde7f93ec94685ebec6297aab30d6e2d2ac9924caccb70bf575325bb0dc36f))) (br 159 (k 5 12 0x276559aeff47c7098b072c283cacb72772324c47e6a5b98acb2ae6293292996fb) (k 8 15 0x1f56661926e1234c532cb713b4ac4fabe6b5982dcfa8eb444f96ed5559867d8b32dcd165e1ca4aa6649fe41ccb4bc3f2d04fb549923c3d95707598b7619967d8d14d54996dbc4ac6b599867d99620eb335cb730cfb32e5b5722297a0e1a25b9ed2b12d1324c6aaacfb32cf24ecab32cfbb793b3eccb1f6659e6af6317e6e9ae7d89962996224bd3251a264c97096e0ab6a87e3d91e4caccb716ec311a6296ecb3eede4bc8f3eccb196c51125e9928d18c49986e12df0e1866b8979e5c2b344cb724cfb32eae9d))))))))))
(br 159
(k 7 13 0x4750d4ed2f0c54593526ce6319271711747e775316649bfc24c7097a68accc98390765cac7fa769584e8bf1e5aae14ecff4584347a29a6d712425fa5f1d14eb3a9eff35d972311a17e53a2d36354c9344ab132cb315fe26c7152822daa65d8d236bbec528d531536539fe48d256b8ff099314c97f8ff989af0d4aca9a568391d91af47f9268eb45961a25eb2c2dccb2f4e649cad567f)
(br 75
(br 177
(k 7 14 0x2ad614e5172946bc8d3b256a78c52f4c91fce14cac288b0c88bec59a1a5e9a21fc9b3163e7db2c31596569c264c4c2f597071867f84ae5e7face462422e90f23658649a283acca735c3465e3fa9ecb89895a277f22f4f196cf3fdf757)
(br 183
(k 6 12 0x197231666b9216189b1fcc565c4c4ea5a7fa8e91a26fb23e6b8b30772f58659c5d9635d4f839fe23ab327ca733c61b2e4630cb351d177d8689c33955c5596665c1e274b)
(br 189
(br 165 (k 7 15 0x9b57cc318c88a3aa493264b1464a34e10b332cd730d3630cc6226c9264b14691326cd71f58a70889b2483d243ea249913321dea2c41e266b9fe618ff35cc3d4844e767f98641b692344cc38e859204a1224fa32499528997094935489b2489264e1dea744c9a21672f445078e840b44d50c52244d2330d4a70d445e9a2649c32d) (k 5 11 0x167485672318652cac218d12ccd63f926539ae1fc9361c4c61aa6499661a32f53e26cb226fb))
(br 195
(k 7 13 0x6193e5b94f2b1214be4683b2c629ba3455b59926539ae2ccbd6194717a68cbc7f53d9670c4c8992ba797f4b4fe44dfe4ed9efb04bee6a9aae5624d96598d72ccff91847d8a6797a68ce5612bea79ff078980ee3fb14bd4c94244b2c9792f4cb251161883c4dc34b)
(br 207
(br 150 (k 5 8 0x9330ccb3eca9a1ab09fe432563d92661913659f6731324497a525a2474ff649c34b) (k 8 15 0x1352dce119244933210b78eada3e9c35d0e14c91364d145b9c20fac54d4e1a59245998649859becc3166cb218b324cc332cfb2267dc84e64ed073fc65bed2344c324d58e94a70a7697510b264886b1471384b74c9112de3a83abe0fa708b3391c25ea6489186c94eeac4c89230c812cc9fa892344c599269dd58b327c658ff7da74e61f0346a249a48899875164824daa619ba68d45121648911324cc364925584b2126d5344c930d13512d865a26c926a4d91a5ba275631132448c54d471234e1248fb4ac65992325363258a324a5469c34ba88c5384324cb62872325362cce27096f512d8fb166cb1563258aafa6a1c8cb468c344d3670d2f56672b26889ed84ff3563a528cb2f513316627088d1648926465a26c93853a1924dd455f1373522665b148d384cf99))
(br 213
(k 8 15 0x11332c89bed230e14c92344cff648d132512162c9227621aa7fb245ba26d244d239ca2c48d0d354ff649f626c8d2dd5f448c491996415f64ae26672462ce2644d0748d967da7489a4686aa67fcb47da4689861a26c941c315867f94a70a644d8c6891233fd1364a0e26c6344da435d8a5e9a26a9c339458445867fa26c91134d8c93891a8918889b2499224449c3690d762abe70ce431672385322cd1332cc3449133fd92326d3513382c4823e94b390fa89226c91868e9fe3894a993853a344e12648921a7fb265b4b)
(br 150 (k 7 14 0x6f491d4c89aa6c5ac29d05bb26270d3fc53d2f899867fa467d9cc2067233d324497a525a229531474ff649c34b113659f695843532a4b14bd272a4b44899fe8ea62c93843fd0764932a4ef483d74b0aa6869ff57a5f3ca9b16b0a1a7f899224bd23ad12628e9fec938697b7) (br 204 (k 7 13 0x9f2f48134488c7462cc4a5384344e22ccd730d36324b14689ca64ad32511495076291370a2ca48c344d924bd07495311f512310cb35cc34d8c64691332cc9629c22231d18b31294e1a899c689622c8d537512354a54c861b2d13649c29d) (br 69 (k 7 12 0x11d5156d1f4e11136493244ec43e9c3a5192449c24ce04649124cc8441535989618eab25291370864c7531294e1b4907ae8619ff2321a5e9a2505ba70c4c679fefbab9133fd233ec4be3aac9079894a70911ded2f6f51) (br 51 (br 57 (k 5 10 0x4cd5c4cc847d99630cfb1ae67c4c68966cb0c952763bd24b2111264a436924a88d769751) (br 165 (k 6 15 0xa4cd56d38462ada70e9483a5e2be8398b39272591aa5ea65592252230ccb1fefb44f6e293b16df7a4bccb41d259090758470c46ba18646a24c9386d351) (k 3 4 0x2cd1330ccb))) (br 57 (k 6 13 0x44933571124cc84619967d8c33eccb21891b5561227533fd0d293bd24b210c98eab2529c29d1924eda432e0e928e188d769751) (k 7 15 0x224593847fb24599f63d926618b365a74659f644c7b24d23166fb1665eb0c59b2ea2430e14c9114369244cff295315b489b8672ac8ff6491141eba344e1524c9b482cdaa61a2459344c5384479aa7fb24621ad0544c3fd9244ab2312267f986529c36906864c7559294e12926a9924493270ef53b4b))))))))))))
(br 112 (k 6 12 0x3391e2653958e0e64a3eb313a3ea6c25e814c8f659d1e4e96326dab234ec929923262223ea111ebf26c95acd32c32c26aab21539aa57079c8c34c99313) (br 98 (k 6 14 0x32cfb41c5859683c749090d8b911494ad32cc925e9ca231f95a6e4dd2f9d890a2f613163eadb5325f0d91b0c65a0f3135c2829929f3b132a0a6b39415960ab9aa0b392660f13) (br 70 (k 5 10 0x29479136679ae9188bd250765956911fe9913626c952b58635511529ae7f8ff14ad589b24bd) (br 77 (k 6 14 0x2b63f8b14e48953b54ad344c919295af69a8ff4bd1f869238b889264c95e91347da248d1121aff6eb2c2568bb557efb0fa649bab335c56a2221acb1972544424acd926b97ac3) (br 63 (br 175 (k 3 7 0x2f556ab97e6bc4cc3) (k 5 15 0x9348c434d12453510d9649a464fbfca535c568876a9bb130d589aac4d4d76497ac3)) (k 6 10 0xfb3fd2344cab30cc91f632ec614effa991d95a4632cc93562644c7d1a29135d661a26ac4d563fcd744ebe71))))))))))))
  · exact (br 144
(br 110
(br 151 (k 3 6 0xc30b54ccd18e98723) (k 7 15 0x266a394b91a176747cb8a3adaaaaa2d448594a30d4544e6a152bd57c1ad0e3a2ae99c4caf0d138b0e5217799a471d4ac4769e9baaf1342d45b0894a149d13a89a3ec93448995ea9a6adc0b5ac2bd5c4a5548f28ccd54d33ac4ac2a6ca6262d48b42cfb29a249a3a96647dde5695247dca63a53662cb))
(br 100 (k 6 10 0x4ec34a52f4b52fc53cb7345672ccbf919ff2f04d97a5fcc6169590b30c599b69f976d19872b4cdff25) (br 94 (k 6 11 0x45a44712eab087fa68e32912e4893a99227191b626536b929a8c8a7c8ca7afefb8e84c9f6a7c8ca57f92389895a9e992e662cb0cb3fcbb91a3f2f0a57fa8650e6325) (br 98 (br 146 (k 4 8 0x5351f7da164144cd3666ff0bf859337fcc545) (br 151 (k 5 7 0xa7ae4ff0b336c4cb2e3a578cb68cbf2cc5fd9dff23) (br 161 (k 6 10 0x9199f1326a3aae53113f2cd3148d6f1d1223cd34a6b12b8a3a479a2a51315bac49fa9a58a522fe899f71d172b14a56e99) (k 8 15 0xfb1f7a516698d749bdbc7daec4c88a2de730f75d136972ec4c58f4ca3a853e87323a3aa14bb168b94ed34b79762ba4e9774916369a6dac534b5435fe48d378ea8b611651727dc742e66259c15294c84c8a31d4d5294291d4d5294173a414a5474a4cc71229f3125cb35a53fbf8a914ab14d498c1529ba84c712a4a329911535137290b94cc742dd514a5194c9447fa3a5cc1498a8ab1a69234fd2b47d191625993252ad282a9aff14b29b4f91c749fd16c2cb)))) (k 5 7 0x11d21a82adc42e0a4ed345aa1a82b2c2d66691cbd25)))))
(br 110
(br 151 (k 6 11 0x545530c386a7ea4a3a8c976a8d0ca7ab65b90da1864d6d49a894353e232329ecaaf29aa8229f5329e65a8b0dd48cb2af7e53d4554d355b95b2725491264cd6a313) (k 8 15 0x29f234aca09314ddafa9a57132333d256a592929f234d6269e94b26a55c4d3d467124f513bf91326ab2abe86d851d466ea5046d2751d0a63f957895e5692f29a9e42ae26a5a7a3c946a914f89aded6cb26aa98bf465962fd4b32d63bfa9e618b330c5447b55d66d1aa665afc64d2e565556154468d4ca9d2d3119244abb410ad449c294993358985d9974f2cc86a631391c4453caaa5656e9f352235329eabaa7410b5315535ba229aca460eba5beb656ea656d9f238983f91f56e6aa0a531315b1fccb89c8d7e4a52b4667b391465a911a58ad99753436269e8a3d252b54ca9a22444bd86c4d3da88658fa7dd2ca8a1b134f4be2acbd1f659a3ea329ea9a8288a47134f56f43))
(br 100
(k 7 14 0xa35444f54b56b0c6a57d86a922b6a62b683132a29ecacbb21a5e9a244d0b56858ab48547566b713a344da3a94a2962a57eb350ca329f1329f2330d5a50e3a4acbb48d0b28ab799f132c56b111764351dad8c3187432ec1ecff50686b32fe462b6ad2b667ad4bd0ae49a2e272f28e2ce228c8b514aada969d61859d750d4acb4946ad97ea5d4e1725)
(br 112
(k 8 14 0x264b75ccac29685a8d722dd7b1347c8297a8325e5b885b454a9297a89172919112dd2f28e26496168f1894c9a261aba92a3a4452f494bb30c92c2e0a44d1f2a6a5aea89c452f11e4b9054bd323c90547d439cc956ab327224ab382a961a2a7c452f8997644d4f2ee462baa0c15112732585b1444523298534287e504a5c45233daae14a296230b479469790b0a52d5329ca32b328e4abf19951d3113b894c8b4a95a21f48b34485116ba2c45992ea0a9e9d15b4ad0d4ca9ea514a4ea2cd1828a9a56a1856c739cd4e16a514b0d928689169d8e94b415131234ca7f4f089a0b994e5336b045165494cd04b5aba95a2644e9e7d4958a0fb5d2268cd3c8fa3a45a5f414957acb)
(br 94
(k 6 14 0x50c4c9071309b12c7320e268ec8d0b12a978d682aecab2165d919658912155a5b891c4e5e8b1bc52d134659644d055bbec8ca8725)
(br 92
(k 7 13 0x2d505196598cb7d97c1f62fa16854fe0a25d2330d5a153052645152adc174a556a1a9a85a95acb2dd2f8ed442ce5651a86618b333e17252225b83ab2c27672b7124853e8750351d20a89a169110a4a924589054bcb14895482ae289a5e86a75324ad4f48c4ca46cb16665c4c89d0d392272f5a8a7a32cb20ab77d833d5b54e0a58acd4b2ec54e0a86962a5c2cfb50e4ac5)
(br 90
(k 7 14 0xf29c91342e52811139ca5f351971d1964be524c6730503fa454594c4489a0a3888727d5a4789365aa44aa5e2460a21e3a4a4aa12b232f8b3166918985f1ec88acd3620abeae294c34978b4e64c53f48d297fa649192332cda4b99eb10bf4148b6591e9788127ccf56889a46cb444be2b51d17165a9505a8858a5d3f156afa0aa5253235b93992b44c3)
(br 88
(br 98 (br 84 (k 3 4 0x8f0fa52b2d2f) (br 54 (k 5 10 0x22d250288d29125d664961655ab44a622a1a5e8ca4a8524a414ab9ca9224a32cb) (br 66 (k 5 8 0x1f64badc1f4cf2beca8b2cb250f2349327527234a5335) (br 42 (k 5 9 0xa1a5e9295a791a40e9a261494d7522991135b99697d2519) (br 36 (k 4 7 0xff2bc4cabaa78de7da4a91) (br 30 (k 4 9 0x10e7facd2333c974c4a521649929659f691) (k 7 15 0x43a64ab10e9325c48d324bbfcaf0e256a944952b5990b398d6419f6498a0a23a74d55f4a59691139345254452b59a8691868ace26419257d82f8ca9129596558942ccab56a8697a4a8889144c93478914959631))))))) (k 5 10 0x105123438be3498652ab48295a490a5828a5568f2b71124ca7325))
(br 86 (br 68 (k 0 0 0x0) (br 104 (k 6 11 0x34a1497a3ac54d505196476864d673514444c94a3593a3fa2c919232959614b139c97c4ba465292254adc95a168ca7325) (br 84 (k 4 6 0x11342c97a0aa8aec4fb2ca1996fb) (br 76 (k 6 15 0x1130cabf03aca51dae92fc28a5b88a547692869e495a7e9492244e1b050a5245020e88a251291a545869292febab88a5a48f43ee265fa5e8ea0a4921a22a32504bfa4954bea228ea0a9d) (k 5 13 0x17cb712491408f23a9f43edac4097f5d1052ad02888ea4654a8b27265a86a5bec52a868ca2325))))) (br 98 (k 8 15 0x1472272950456d2b4de167da27051326891625699504d159899345565457619b45895bca6541226d185868c4e47111135e52b504d188d0c949564c94a4d51d2be914a8994e89e4d494a6a52c4cf23593912268c460ab7286a0845a14b71054da6626265565dcbc29e59d0523133114d459ca62610a9926c9d27c8ea22bb2ad0e358994654f5065e2629910d4c8aaa51b444cb34c9f6a982b2c8892b54e0a65a5e21699a59417da8725) (k 6 9 0x4653947d0b246a19239789b116a51f5965bc74b485ba4aa58884493abca96e2294699aa530d27e196935999e32cfa24d51244692a54b05)))))))))))
  · exact (br 106
(br 137
(br 103 (k 6 11 0x102af295365584d8e5671724e8c88e9e4654ad365355d4758a5e922990794c8559367928d2a5894a232a5308c548b446892b59956b5) (br 110 (k 7 15 0x16e519845f9e41c8b23cad49c90a2a96aa52168ca6a9d2529c8c196a390aba796a4f2733d16bc52f4a622cb52f5362f4ee15ec526d2742e56a129a2d293a86ab2bcbd349895652309b34855a9a672bc733514b26cdb5793b43316725356910f593ca445a4f221d712f6b24d6328115e5b90b26c935292a24eaf2dd3ac9) (br 89 (k 8 14 0x123aba968bc2d194d4958c0a735760c8693b873071785a4faf0b5a395752e161324ea8ac3ad5263175708c2bb474e56b85a4f2b57dfc22ca32546910bc1a32af1c8d14f51926c4e97f59d5e2f136a58feae2323bc2c5b52ccb2ac9e18a588e44da7a8cd5c8c93d1f6f057c2c5b2ac9e8ba6e465279592b2528b98a9b466aebf07726f0630b0d6349dccc7c999a24f52359d2b4cc5167a4e5a2b3d5e1611657c2cb5c49575aca32dd3662a6a2565bb4632ff) (br 152 (k 7 15 0x24e9adcd3d4ac22caf8596e9a8b53b9392d4993267a49e56a120c9e92795a3c264c242a5422d424c96a2dc992d48652a6c8691d4344c95e2a90abd2d61645cb515c934da6abf10d2967217e529566121532c5) (br 166 (k 6 13 0x16b2334f45c9cd5d4b26650c4593b33c98a1cf5450793269eb5a2e48cd4a198ab4ccede13a48b454f45d339c9434cd17a5a944793e5b95e3990645d366d85ad170fec7396954a4e6665f) (br 47 (k 6 15 0xbba6a9d5a4bbb0b3d1ff0d10b1d13e49d194d50b5ad8b45919958b63fcbf27caf318e6086cb93a2b8ff9b0ae3fdad2b1a30b4d90653db723) (br 82 (k 6 10 0x1192645587d8b9322722e3151d4c88b286de4327ab48ff86a3baf1566893232cc545ace5be8413668df53516f1dc2a1b9309b24cab50ace5bddc9e8c58ea2f23) (k 7 15 0x284c511d4ca528bafc48ac468adc488c2bd17e1d49d1fd364e44f18596b50d21f469caaca49d555ad4f52d2b4dd438695d2f66a50d358e94450e1a5ea6a8e8b72f4af2869c9245895434a3261196b5218645a93d4753226ea5a870d4d53d94861214b55ea2e2711e4a90b1cd7e6290649939315b655d3950cff1a59635))))))))
(br 127
(br 109
(k 5 10 0x314cb13d4c91655c9d929462fd1f99a94a891657cc44954f65cfc4da6697)
(br 101
(br 165 (k 4 6 0x14d49946a507f28c8c498c6b1a467b) (k 7 15 0x27566c58fe5f94649d1c4994757166b4a632712651cfc0f29922c9327566167934f539528c1b46a7aecace4c8cce67e57d3f16698a7f7324e4f2b099284b559927529279f8a54fe176312b59aba5ea7a4ad2f53e9a98a7f53093c74aaa930d5748ccf5394c8a8a6b5d3469a3576b5749aa334f2d57b23))
(br 133
(br 143 (k 4 7 0x13a3ea1ad0acc68a6a92d3531) (br 95 (k 5 12 0x1a364cc98865ddcc3da4d6354d6714b4b30e1fac6a98cf2b4ccb3a5723) (br 77 (k 5 8 0x14951d5754cbb48cbf92e5153954e4e5c499534bda396b19c7bafa7f2b) (br 89 (br 179 (k 4 8 0xa6a3268cfd535749fcad47) (br 191 (k 4 9 0x24ec3cf5495353154d3516e64d392df0f2b) (k 7 15 0x30e4345da893a1cc2b22c43e4c9d0fcaf9ecb79597c49e8ea9a465ac4cd1d5f1ecb73273f959dc276565ccf61f96e51ebc4ceeac393a5799351c566d6a3aa72761cb795e5c99e8c9f94757d6f4fcf614a4a9ecaf64ed634519ab9478b))) (k 3 4 0xd6a1344bb)))))
(br 149 (br 89 (k 6 15 0x13d12eae9765fc3f54c7bafa6c86a3a27e9cc35455753d169cec744ca76d651dc35cd9358efe254a52b2a4a7299324f7272ba1cd3922e66929a2b7086a46979e532c529b19) (k 3 5 0x4643ca924ca32c5)) (k 5 8 0x1312fc232bf5dc8cb388ca64b522d7649d5f23ec52dc9a98abb22e66b3)))))
(br 147 (br 133 (k 7 13 0x6e94aa32629314b64cf6b314a1ed364e8de278afd5d7f1ed5e4356b574dd2449d2f57f730a3b1b36c99664fc6896b49145a4a4a792469fa923ca67161664e6635f0a699dbc9194abfb9b2c2bcbf2d682b3c5ac4f2bee75f2bf3f598d1576c62cc7b2bb314fc97498cfa98615312f91f5f2fe672b0cf8693a4e56aae8cf574dd68a4b1f) (k 8 15 0xa56ea3e98afc1765fafa5e4797e9ba3eb30974fd4645d2f22edd22f3f4c68622f435988ba94dd4c53f2cc8babb43b98a19a4a19e451966a1a6539b594f57459a3f6b252a7a7a8eabb43b18bf62d4965d1f2aaaed0ea617d45d354ea3a4d67aa51224654add25e2fabe8facc4968e82cc666cb18b5f8cf4dc3aafd362d8f61432d4723daae9ba6d662ce9622e5aa6c21a4e905328bafc9bacd76264d10d18688b2d57a286aead668c349d4ca2e9127e4f8a634b66a7a5e7d07d4cc748c9358ba9597231265d996564d14955d5154b5994f998ae9a2b595f99acc509a23ca924caac6893f4ca92cb8e8dd2f49d246a65ad5324d434cc2bb1f13a8f2fccf4d96b099bf8be531ec8f50d195796b3451d4954a99acc4fcd23c9312cd3f4ca928cb2e8f2b)) (br 143 (k 5 9 0x92c2d532174b36c97a9a85cac3153f0db4c8d2bd375220991647d30d34913754b31) (br 145 (k 7 14 0x9b1ed4b17e4db6c6788b14b331f4d2408cf6895d2a34f344b5a48bf2d65a90b316d2bc94d33eb2a1344813c992146659769b1fc4da565f9970b0ee294c267b15331d08b4cd17348cb4c8b226ca52445b8c559a16af428489a4593246225475434dd1f42cd0b57a14922168b19c7a2668b9a4a5d246292299324aa50c4a94a489a4a1a173911d5f53d4354a57a64c213685a65393256b31) (br 149 (k 6 15 0x33c264c9cccd1574c9e7cbebf89e3795f4797e3456367c74aea72af2bab596a99b6e4cf565af3e6856b3270e3276b2d5339f89ea9aaea6569326ce25e8f31) (k 7 15 0x478fe5dd0cbf09b4fd4fa1ae698b2ca1a9eb7d4c2629fa2ea565862e8f3f50d7327ab9cc56609348cc4a58dc5f21d7e16a4cd0cbf5cc51d7e65a8650cb332d6f8b8cb2cd439fcc5361669f98b4323c4fd67312fd5e27ea39512753f1a2afa1acc8ba1a61c914c96a575a29b2be8b9853467ecb0bb9fa2e5fe96bf8ec2d372868e99615f65c745be3ab311d65a72bf2be16a7ccc989b6a9a672f)))))))
(br 110
(br 101
(br 142 (k 7 14 0xc2a548942695242154a13685295355ea24d12b22154944ad4aaa0a628855e9615a89fa84d2449a329093224ba42892156b8a53611854d6c3892d2c4dd42a92468a8b4d216c62fc9f5fcfb22695a474f57d170891fcbb604ba2850a24dd4ce414a50844da0571a891736d4f52d334ad2f48ca1c9e7ea9) (k 8 15 0x52ca1c5cfb4ac8f85f4d53d8b96b0b15613cd29c9392c95fa2ada8684eb12a52d57916a529e452aa48baa691ce66a2aa86a94b52aa86d6415553355e83c8b2a5464c52f4acb1297a72a109d5454aa914a3f8f2d18282753f22d0e811a49faf653272ea524596253954448e9e8baa2a9a68c4892a6aa4699a838ad2b8b1242a9aa9564a6d2454ce57a0e22ec93545522152b50a948ba6e0b3128a868891a519286a5c5ca7a8643e546313aa8aae6a152b0cd6e23445c6eb3352c8b1f668a67635469a312895e539465511549aa9a2aaa2a95e88562561142690c25aaf65313))
(br 91
(br 151 (k 4 9 0x106479664d95e93971535872312b61a631f) (br 156 (k 6 10 0x4cd53938a1536273548c2d66a919a3590694acdb3aca4215122ed6a54af4564a9959374ad332a5f705) (br 166 (k 7 12 0xc32bc274615794a98ccc34712a3b3e53d674ac1855d2169efb57842b24a9988d1232a529eaca759f1f695abd87231333ee3a98c2c4ad86296631f0afa38c325ca9576ae2bb63a78a7d8f263163e2574f47e6713) (br 176 (k 6 13 0x50c58d27a1a6a958ab957af95f1d99aa64749d2bcc54d4c394a0afb094bed6b4acdb57840a8ebd152c4dc63a23a754a5869fc8c4da7e93c2c9ea66a288327caf1f6b59566dd3e8713) (br 181 (k 6 13 0x324ba8ba42879225498e94a092c99a9d485ab383192448ba3884d94657b24712050a2bd5215e42a256abd0b39ba4ea3a3f5f1498eab2a991347e6aab1374adf699a1705) (br 186 (k 6 15 0x2a42475d3aaa685afa42d139a885b8abec926aaf957592461d4ab9aa945aa2642d355289aa24a957af4192308d240952851925a8d57ab884ce86fbaf979565571d0a97da1705) (k 7 14 0x119143b8af286995aaa8b29414948752f4c95794a4a4ab57e3a1f655abf4e28b2929494abf1dd8a0a23a98a6cb8a0aa529e8fc4f268518f5bd3f4d8fb2acdb4ad5e1d4b54158650c9b44cc32ee744ad5393a7e91a1663d4f8990d2948ea7ab557485a268f8bb3531687890ca3a8aa4e98a82889a8b292bca51f71d4150a2bf1d41495a4e4d627891f65ae74ba2af132525eabca551d0b414e37f)))))))
(br 81 (br 151 (k 5 10 0x30c998a799e5d92a9b1dd8614aa6c75a32311961a631f) (br 161 (br 143 (k 3 5 0xd636d4b47b0d27) (br 133 (k 4 7 0x161466de9fa63330b38e8a252956d1) (br 147 (k 5 8 0x4a9562accfa2c748ed65532d655d1c274afaaa8b29) (br 145 (k 6 15 0x89d3c5bc95579522b976fb3447da264da32c313fb7177ab11e5d93e67e4c5785e94a4adbc577d9b6b5e1c3469eb3d2d3f) (k 5 9 0x11d4d4a58af4d8c3345565bdf7132ecb7b6d3f09f5591d4a5f733))))) (k 5 10 0x15e5d7723c8e49d11f49ca99aa46a51363cd652926a9390a52a32548949d542bd0a954e4f05))) (k 5 8 0x52d19a194b48d3949d36c324635ccc8ba6630ca94c63edb))))
(br 100
(br 146 (br 94 (k 5 11 0x10b28c7b2dc2629b0f51949df617efb4a8ff13252b6ca342d72852b252a74989feb5) (br 90 (k 5 8 0x9b25430d337da3c5167a3fe1a3eacc2cc8bbecfa5b4b953d459ea14b716ed1) (k 6 15 0xff1b6959fe7da169d1328c8b7bfd272178d1ecb8d167a2654f5349a3e8858c345868792170d5b4aa6e44d344bf4e92753c93a56859f69d478fb23c9b2cc9324ea7a8b3d1f67fa5699d3449a750aa5))) (br 151 (k 6 12 0x14ac314b6b2d64650e662ce5623d296dc7436e6695976bd045b5668a8cc317e2656645e2e4650e9648cb75d85bb0cbb959b70d) (k 7 15 0x691fc94ac29514d1473110a4eae44da7a957d89550af44a96e4c88e972a30eaa12557b4316f450b709751ae417298a4689becbb5bd34a691ea12fd7b3511e4a859d457d59c1d8ea942843d9d4955153a5f5671d54a3ec99294955e8599727912713c975c85d125429d13abd5bc342469b4c5f6b5)))
(br 94
(br 146 (k 6 10 0x1334acfb42c9fc9ccf1724893aa52bc998994b89d52bfc42d430c2388f55d4c8994283eb2c8542d7331) (br 91 (k 6 15 0x4d89d3282a20542b90b991a9a50ca45c9431917227e98a644c9249194b6153549aa9a96257924722948b0ae529206d24a49950c744c85295e5cd0d377d9170d1966da1655df64cd3b05) (k 7 14 0x10509b91a666d9572f0aac8e4e50e267f94a233133fe9a98828f234fd321ff714bd292ae9b4f1329b1324594294ad32b14daa87a28ad3618e8534ca1487a992856927efb8684ea94116530c23d1fd2f4c9729ccc60acb)))
(br 98
(br 101
(br 142 (k 7 14 0x1550f4652a24ead47d16aa908726d2e91a8419d7254a524589bce9490d529c48a124865b0a042d4b22865248944a696698c1428b4d1f63ea7572a51235353121eaa2cd31829315a9422669786149cfb2ac8c50a0b4d22e2d65731a8889a94b324491a62b54584bc7faa9493fd6b230a282d34b34ad3a5fd4324e99d3c3fd6a50cac52e56a7b0ac89067e99) (br 134 (k 7 14 0x4e85a1733f2293fd6ad45a9949f92ea11327da4aa51fe8994a54e24cab5a6e5662754b711b9644a12e5322e5699289fbfd137dd349fa4652ac2958ca144a55093148d6ab107de44b92853248d3f2c56b291315453993a3e6d927859f705) (br 78 (k 6 9 0x92acd3f5a5231fe5087917444d33192868b4d4a43ea8a8992e598b94654b3509917e9a9394f58c9349d4a2e5662cdff05) (br 166 (br 46 (k 5 13 0x24b595085982a6164532264a18c90a54d1454863354a489ac44bdff05) (br 130 (k 3 6 0xfa3cae4ff0b4a9) (br 88 (k 3 3 0x51495cc513) (k 5 15 0xe44d3cce4292a4b94c8994e722294a950852a644c952210e5258c9a956454c645b454d529)))) (k 5 10 0x172b49fe89acc94c8c1315acd545588512c53f5a652495294c94a3fca513695cc60a7d)))))
(br 146
(br 71 (k 5 10 0x578b354e4e98c2c1f49d2bd6652a9aa7a633314a4ba62db) (br 66 (k 5 10 0xb10b1b2c345897257d349d1fe4d972678b34fc67a7eb958a9a5d21aa69d53513a81) (br 61 (k 5 9 0xb94cd345d9b6859f62566d9f6ff53c3ecc5330528735) (br 56 (k 4 7 0x9d4e43fca58693a34a4ea8aff4c69a99) (br 76 (br 78 (k 4 7 0x1723eacd712953f1734d) (k 6 15 0x1feb333c24e5cacca533d3151616a59b642cff7da870d14a8693fc4a625cd342ccf298a7e52a9a7d)) (k 5 8 0x415351055b53a50e1aa52566dcfc2754a9a8ea58d3531))))))
(br 91 (br 142 (br 151 (k 2 2 0x4ccdb) (br 166 (k 5 11 0xa5245895241f7592e8ea52ae4d121691a2614a3e92b334ad457d8fb44e9227572990975093329) (br 176 (k 4 6 0xb4a0aa52ccaa96a59d0c3fd32266e323) (k 6 15 0x85a2648df6598b793aa4c8d5f4fd312ce86cea6494abe558b93a85f2cd328510b50c773ed322d505a4ad22cd4394e246da277f1234c44c68689a94b34c87d9669912569c487b2ad0b6b)))) (k 7 14 0x4a5350b8c8d319ad74aeb1b0509c9e4554c84c90b392e4ba1f4ea1e4a19490b44d622c4a59a8b94c45d9357dbfe0b4d1139a94a2953236cbb18c932ce0a9d0972d64e50a9a8992f7f97234499132a12d4899465234448c7db22b34d972992e87f972579e4a12d5620554c9f6792754a2ecdb3ee0b0d)) (k 7 12 0x68c8d2745d33266db095a9448ae4b1a97131422da694d59c753e88cd353a42cb50b985d3450ca61a10b868faaec9c85a966da9a3ecc60a22cab0bb232b37fcac475555fa9a4d8a1c7567230b986b6e5e99))))
(k 8 15 0x3d2154510b4669ac68ffbe97d4666a9d4f44d414566a591a669592b55891a2e0cd6754686a5519355142a4553295522c2670a91df47a28a95962563d194ab2aac8d34995b855adc992752b1d1451d63ac48a1a4755ac945588a1a47551d652b494d12f48eb28ea9b556e432a3b915f4ac8d3690722654d5650a56499474894e9454b0d0a54f45894b0d5b848c9d4f54b354a59621b59594b19289596f2f09d294bab0a46cb8ead47da5685a7e10aa2a6afb42e9a29ab330d0b09396e852d566859870d9287fcaca316633e56c39782dd25339855122c550ff5990d6354a26c8b544959f6ffa6a145994a8ead59705))))))
  · exact (br 84
(br 110
(br 151 (k 5 10 0x1435453923a32cab2ee2f331392491728c7d32cab508ab5b868cd6a31309fc76a289a1b23) (br 156 (k 7 14 0xcb1325ba2e99bec27c8f2a2ad2dc86156e12949b4e8b757c4c2acbb1ec8656a7e5d176435f614a6796f054d529386267909b1ccb32ae26870cb2962e91a333d09b4acab89a462ec89275964795abf129384309770521a7e26529384f2a3) (br 101 (br 161 (k 3 4 0x28b130a530976a3) (br 176 (k 4 9 0xf33d09d15479aea8aa8c4c5da8c5761abf) (k 8 15 0x2753f2c623a529f668a16a29fec41f4a54ea7eb188298a4314a628fe79276a299122ad19f5f9461c29aa756326b518989d5a4aea6b6382e744f90a2fd3a9f89ac4d4b414ada887da8256d449d58ed39314ab48aa9f93b8913a4d549a8a7e5050d4c53555eba22631a753fa2dfc4f94a1f502af89f1eca58b8709e563275325457a31541274b72857d6a486935a9a5610c55277135113f45c551e4e6bbb236933286a62a0d76d775))) (k 5 9 0xb32ed132ba4cd5d23b0d54ea2b19239fa8c2ed2a2ccbb42cf250d4689a0ab7))))
(br 100 (k 6 12 0x16e5527e3158c790f69d2144c44ada545476865153344e5e4744ea7e3da3a85a674588a6aad25e86a6a2ccd143622a516e5fa5ebd) (br 112 (k 7 14 0x7b1b53f33c1f479284ea328cb42d2ba290a9a89723ca111f6591e5ba5e88acd3f82a74257432fe1a24695a170d8890d97a549e89325eb34ea2222ebca9e68d448b9a2a7d161aa51464f4a35b88f9797e2d32f6584b966cb2552f82c74282b4cf50d4d430d45969796e29465cd672bd) (br 94 (k 5 12 0x5453982a1aa5a7e58b2cad4754310d659762ae272f) (br 92 (k 5 7 0x7921a4e94b1d19697a22aec142949f44c9cc15962750d47622c5) (k 8 15 0x11352cc35568b112ab354a40872fc52264cb514651152852936a2b2d114e9414655aaec742eaa5658a8c4c2959733978ad88c141f64fc144b967131054a54389b3c2eaa8c347d5749d82a8a999c945274ad22e4c9a30d0ab89c14a8ad31d888a1acc2ce3a86a732313255c4e5e47535434792ba56a1b131333eea20fb52a74ad1f6724e6bb0565b142560a32c8503a82a5e3a9f43ca7e57a8b0d1136591e57d758ab1))))))
(br 156
(br 60
(br 110
(br 104 (k 4 8 0x2144893a22d14753853526b11) (br 76 (k 6 12 0x13b055142cccb2858a56889acc62a7ecb30caf22d741fc7da760a1663ea868f9475d6a8ca274cfa29b4336198c69b5accb56e26958c6ca5f70d22349) (k 7 15 0x274651d421d5ad50cb23867cd505434e23fa946a996c510d6a91328e6a44d3d348ad33c67b56b24cc2b6a7d666a36aba34c4c5197665a5634c360a15e99b5486c1434b02759485320a691fc89a472f88a84208fa4887da7ad5434851953a1f7354354a8922e4586aa84fa4292227485284af62895a468ba9f3529f85528a324586e1)))
(br 112 (k 6 10 0x54d2bccc1467a473511e65865c15255158a32cda315b5494509a27d6ad744be6a256becd5aaae94f166ada7f2b30c52c4c316bb0b82a7420499344bf123166bac2a85aa3558552a4b3d) (br 104 (k 7 12 0x2745d49db6aeead2235d0ad5743aa7566bbab667d14ae8b34fd5b250411f54508585d65aa5c93b3d0b110499244226167fa5f596a9454e8b11d66a514d588856d6511b4c341c932588ea05d2c6b2a2922ad1f49d9aa4a0e45d1d4b14d61ac5) (br 92 (k 5 8 0x13a82a1acb1054a53a3ea1ab715dac94aa08ea4096325) (br 97 (k 0 0 0x0) (br 88 (k 7 15 0x2655b2ad4516617d132cca5ad9754fcd233e8a48e5e470fa4ea7a82a4b1921a65976559267f1450b50e3e8fb4898c415fe48d2252adc47abc9290598895996ad4368a3ed2332d0d166499966d48836a4735514a19f70d348cf174e64d505494fa2cd233ec0a68722d5a415493ea1acb24d4a32d8d574856f43590b45414416baa7a2e7dc362623d5ec5) (br 86 (br 106 (k 7 15 0x24a8bacc92a2ea32b69b95d32c2556d295991e8fccc9ba9f5313d095054a5662447d21ca54644726d4699bec5de66142449ac5159cac29f0daca4a434814667b4309b4c89b1fc8684a8b2dd4a2dc6321c5f24486a951213d435323ea6cab28d9f13102a4a6b23) (k 7 13 0x4a42050e5b99f351744c4cf4089b284699a9d4cc8a0d4f0aa483599f1348cb30dd779aa94ae894ef732a4a642b299be8ba3a945528919ac34296b2a0a6b25175594a9a7e44c7f8d37a9287e2540898a0498a6e92d649906f0fcdb85be889ddcfb14a25868b7dde6a4365305)) (k 8 14 0xee5f8fb4da745261a1f735574aec953a89092b2cbf4ea4432cfa3b95e1364d0c67d5991e4357e9911740abaa4a3228b5d2e8815249a2cc9148c8925d3a2bc85a462cd2333e2651a5f352fa313429a8d2ae933493e8b30aeafa928928695b3c9704a4450aa586a842fd132868a0f6690d305104911aaa52648ba265fa5f45122529325fc953a274ab08b90e814eb55051aa82c955d2848f368a4a64fa25e8ba6b590b723d2234c142dd224e90b29052c2eb28ba5ebe887244a58289b21c9194a661ac5))))))))
(br 78
(br 110
(br 145 (k 4 10 0x24559386bb1328cbf4bcada5e8ccf445e2735) (br 125 (k 4 9 0x86834aad174a4a59ac4c48894c35174cc153d) (br 161 (k 3 4 0x21aa328a86c4d3d) (br 149 (k 5 10 0x4186f2bd3f5989961c1461ab6a78de4f95e59c4c59afd3d) (k 7 15 0x574d1445352931f19661c5c558b766d96446d6ad8910cb55a0a691c4a08cae14a455a52899a97517770a5244cd6f64d5a20ead68992bd4a62c444c943054a5358689b66cab32e2f1314756c9ba9eaec446f2dca514268d142252232a833516ea0d562753)))))
(br 112
(k 6 11 0x227354bca49a25057d4a66a5575aae90b4ad594be8a5748f11959a464ba8485a268cb467ad512b54d3508f85a275d5991353d0b4b8a9acd352e54a4ae7f0526a11ed52967abd)
(br 104
(k 6 13 0x13d52a3f594d45d4bf1fd594beaa25e8a5764a24a3d44e7a24b4144632d5047a968a9aa4ac525e589729a93f88a521e894a6a888ff0b3eeaa11692a94754a6d30d)
(br 97
(k 0 0 0x0)
(br 94 (k 5 8 0x8947c8f26c44d129192ea10cb2ee66a1a1617286932a5898978ee5fcd646c5) (br 92 (k 5 6 0x44523126418692ed670514a598da91c4c86a472f) (br 88 (k 4 9 0x5f0935f9427f95f231173eacc97166a5) (br 86 (k 5 12 0x2cc9748c48d020b348cfa20a0492948b316691a04d244d234c92348821d42bea833549512d5) (br 82 (k 6 12 0x2cc5b8fe892be9a902690816243f238fe990b244a6a92a448290e8c84ae0abe9656d5152552482c3532099a28a53549489967050b782a8a92c6502c5) (br 134 (k 0 0 0x0) (br 130 (k 5 9 0x13657acc9717f3f15e438d24cb147105bacd8a9103e8d2aeb0ab325daaa1) (k 7 15 0x16e814442d223351742ea64a7a824be2e4be7e25f173ee922463f143296f5a564497d043ecb32feaa1e903ad12e91df66a2ac59c4d8316d0a191ad29fa46aabf566ba45c45d664ba46a144c5f9660bd42892aa991238ba7f199e83e9178c8d24cacc970ff2bd66a12468ad51591328ccf5ab25))))))))))))
(br 54
(br 66 (k 8 15 0x2163da5eb332c6354cfb50c9ac8cb69ba3461a9e86e97262bec88cad5320a9ec2d239f96d37462c353d0bd6a95a928d16e9727098b3fcc8d1384889f6a1aa64153d85a473fba86e9433f2530d1c3354153db18c486889588b15297a285ba2953d494dd2b5a22acbd2b465464348928cac44d95ad12858a374a52f5c28b07d89e95a643ab45ba44d2b2ad7a5ca6a58889ab3111a4b12f58a17e2f9663ea648f294c513252b4451956912c5aa48dc2af) (br 87 (k 5 10 0xea32b75252944a61ad12c4b909b1ad5a9291ec5097ab69b89a5618a68a4b5b1a61626d56d5) (br 159 (k 5 12 0x10649967051ba5c9a2fb0d52e4c54461a5e856b54e182a6b0b54c58a4b4326a97a3323) (br 69 (br 168 (k 5 9 0x2ac69224c52f45eb84d11128cb745fa0a89a5e1f) (k 7 15 0x1ca322cb14dd34418b31224a548ccf8590ed51235697e6590e2d2c8a82828e51919669628c54957a709a219e99464896edd4384bd35626314d55f8ad264bd354e182855b54e15891348e5fcf15a528d5314dd9a86ea52ad294b12f50b354e182858b14dd3461b63)) (br 186 (k 6 14 0x6a8cc52a0a753125c97ca1086ab5aa3757a5094a68972708869a4b9628dd314d50c57da170520b2f069654950d4152e4950d21a82a269790c3f51) (k 7 15 0x6898a31752331d4328ea6a98a689725f284375194357e354dd435464d4ddd685fb54b9374c5c890dc1a263ed0b828c53750d465131f685c141a3550597886d645f9f691e7d83415134bc3f510ab4bd19198b92f8bd314b93a94241456942529a27097aab674aaa4a86a0b5b46482cbc5fb068ca262ad19829059787ea399))))))
(br 48
(br 66 (k 6 14 0x2b53d37468972709066285697a62afc68cf5054bc3f3f1aa43535529025e95a2847d629a20cabd70a2c8684fa84fa0b2c2a1aa122486a95ba56886c4d2b3557a294ad68972204bd629c2af) (br 87 (k 5 13 0x314d52e444d0544577227459a9a22cb746aa0b5d1ab0d11323daa7d21655986bd) (k 7 15 0x1139ab745e9bb051aa5298a5c9a30d113285ba868cf82d749a8bd3757e4944cb554610d0b54cfb82a5f3f09370d7e82a5e414d517444565baa3282b7455b3aad8d30d0bd6a9196ea1a82d7487510fa10d11499989129fa46d556862ab45d529132fccb196c55e9a27082b45332cfe2fa9e8f91f131a262afc5ee265da567dc15ba8b)))
(br 36
(br 66 (k 7 13 0x2b4dd344a0a221a2d52f4ad31616a9a86354b12b4d12e4c57d93d4d6473f17a389022acbf2ed4221c695895a689134c4694bcb11f58a3747d1babd70a2c17c51509625e9664958a4f5252b5a222e68ad645ab655c4c59cac574d14d89659ab68b8f72318afb6e9c2af) (br 174 (k 7 12 0x7dc144957eacb064acfb8286a98b0d0dd33e273517a6ec16c62dd2518a3a8c55096f63cc90528c62a0a868bb6e8b1284b7398cf4bd8eea17ed54950d414c5a890c5d96e6296256867b157a709a23547d194c52b5ba8b0ad445ba929625c9c26290b4cd431376e99f1348daaaf) (br 30 (k 6 11 0x2c52f1f7051aa3e95a414596e83e95ac5374e134529baa2c828bd384d107e2cb7517631aab29ad5dcb14be6a9293f5dd298293348c689c2628fd434a6eaaf) (k 7 15 0x33d234c42b0fa48d7a56e941ab8d5561a6eaca9aa4a4ad533ee0b3f24a2f60a4d5ba2651186d4486a6aaad8c89a0a5f962af142075828ca50c358a0519ab55495a46a9870d4955a2b4bf1d45d315625556528335414c55e972688bd708c5444d122697868e94fb48d4688cd428e6a88c348692b5ec15bb75))))
(br 30
(br 66 (k 7 15 0x10b32cfb54d4348c3eccb59926a9a8691d8c344b9315f6a9911958c5384bd85a4631156508e2409125b87d4d54a1f5625697a295252b5a21c46ea84d126c7d628bd70a2c284b13445f8d159d742f91e5f8f659c35aa568591323a8916a95b5d1f6d11427dc35ba3757a5c8752f4b1629c2af) (k 8 15 0x1ba5ea1b131ba86e0c6eafc61ababba53052c52f20a928899a8dd434b9a28c5416ba314bd384d119e2ca3244b7517990b362972689c2146ae9d57750c7d97c3ea85ba2f56d1f50d374398a4354dd4157a374b3869a5192245e919225ba709a35d1132945dd445d491121c95ebbcd5ba19edd2fb556a8bd17a2cb760a25caf12e59b14b91424498add3461a18b55146dd1aa5c9a26ec346ec14354c56e8dd86a0aafaed8c9285e95b054d61642d2f65aa632c5f95a51b54a52e4d1375f6a1a473f))
(br 24
(br 162 (k 5 12 0x354dd3846a9c26eabc689c26e8d53846ab755e910855b53d434dd384d11ca52374e13497375) (br 66 (k 7 15 0x1630d2f4dd344c53846e97a569a25c9c262d445e9ba9e90d2f4ad374d1385177517a56a0a6e8c51a28b86a7b63057e1a9eb54ad374b9315f644656a9886a6a9eb55052e4ad2f4e1316164d6473f068c35aa16268b567a92a0a5e95a5c8b3628899f70d17b056e9c2af) (k 7 14 0x5e9ba3151937459d289482afab69ba354b9344c586d4492a0a3461a415bb3f21acaadab2851624b99a834b750daad8c2f57e89a0a19962ccabc18a68ab4bd18a70c1418b790a3639ab74374ad115aa629a30d494722b55521ac51aa56b74e134a3215b3526add2f46ac343e89a86b45254497375)))
(br 87
(br 12 (k 7 13 0x2fd2f414cc9fc6e8ccb118a6aa4a86a0a2fcb141458dec3e2b57b15862b74bd2b5161aa86c4cbf2c5053f85b95a8b2473fb4d74559f622e26a1a46c98fb42c7dcff4a13655c4d433ed0bb792342cab3ec859f6a3a88691ba5e9c2ab1f71922691cbce60338997e35a6c7b42c6297e7daac933f94348d0b2acfb5ec499fc3e85) (br 66 (k 7 15 0x314e1256919f65098add216bd0dd3448baba68c35358995b2ae861a25c98ab31670b958dd4f50b4d646315f621abdc4d5b4fd4316685cacfb48ed22b0bf24c334d8d6858bf558c57d9fc3d862ace5656cbd85899559f64f0f67d8fb558b350d231670b2acfb166a195695a467ddec5624cfe1f) (k 8 15 0x92afd2f1bb050ccb112661886b54d138495a46a19f6dd218dd18691a567d8fc8697bc51120b20b2945dd45890e5fa0a15add384c50d2ad956d52185b95a435eca3b4d74222c54161a355bb4521a2b4a3ae8ada5e8ca0add0cb0dd29250cb5dc6862b768a0caa18b2dd13444ab455af402130d65f9629f8ad434bd376ea4152f44cb126a868e1354d294a322f5325cdd74a30c689bb910720b1ab29165161aa5cab50d15a6ab768a44cbf2c47da468bae92342cfb515462b0919f735415ba3561a5e8ad354a3ae855a567db75252e4c5384d5d28c53557b1ba5e9aa51dd71a3768a4f)))
(br 33
(br 162 (k 4 7 0x1aaad1750d2929ab7467b44e1) (k 8 15 0xbd2b50d26ab6aaa145552e4d186d8c6e9aab698a92a0a568c586d447da56a1a473f15a30ac582a4a3147d0fb2654f6aab4b18685fd55654d505176c55e972435a224abd7086a8438e47ee2b222b4d3355945ea6a88c351915a869134ad7b056edd43157a709a24ddba2b7130ca62b746a98b0d0dd33e273516667c16c64151918a5e9d4374ad348fe554e155a337d0bf6a95a5e9727098aa120ab715a5e9c268899464896ea2eea5544ad436a97262c345fb75252567dc167e17ad51116aab4dd3146ec4d0d17b05a8d745e9c2689ba48d2f1286ea4abf0c586a6b5960c24d0b2ce56a99f7054be7e20a5f5a4a12dd2515a3e97a689c2415ba8bba882a46a1ab482c3486b14bd2e4d13844450586b76a38d))
(br 69
(br 66 (k 6 13 0x374a11a471224811423ea1a435baa514a4389a464cb1a4fab12b4225babd10d5296256b4443a1a5697a3d99e6e8872f88134869164a1345363eb1492a0a6e97ae1) (br 162 (k 4 7 0x1316aab50d28282a6a6ab7467b44e1) (br 186 (br 57 (k 4 7 0x1f4e13445d2f4a51aa44932dd) (br 21 (k 4 8 0x1ecc533ca518abd344e11aa57532c8a32dd) (k 7 15 0xdd21a6e9a27098a0721a629c2689376e834378dd43576131c26e923374cf1566e852448dd34a32371ba14912558d28c84c0f5d20a2f66a265ba44d0b86f143552543472345120b1aa3ea1a6e9a3910d52f4c5868a15f66a33e0b2921a3e97a689c226489465ba196530a71318d2330c3e314e13757625))) (br 198 (k 6 12 0xbf17b0b32c6ebed2318a6a9a26e95348e7e2ac694652fe7882d6d9d2ad194bc91cfc6e4c4cf48d3f162978dc4a1f216a9a476917a314d15690d415bb51) (br 174 (k 7 15 0xa35cd5332cfb48c6e899c4cb160d911ba5ec16b62f4adce8dd2f55637632246bf0ad6e913132c467c14fe374d52f51939e6465ab2d6b22c18ad2f5463750d8990b82d446e891c4e6a354c5868bd3760a21b132c5050f9052c5761ba69674ab464e763) (k 4 7 0x4d5555b5251a25e8cb0d1f4ad))))))
(k 6 13 0x414b14bc19286919267f2867da4650d778d246a18ac8297e4ad2350cfe15d74314dd2ad194bd66658c6a9855a32b37d93d4d6464f68685)))))))))))
(br 162
(br 72
(br 110 (k 7 14 0x54c8bc4c294f24ea7e45aa3610f2315336b07d3463e8e8cf17e51a048ee155d19ed14c89d2bd3f3490515e9fd05311477f2c89f9a479586d247692d513f8ea6286aa6898bea942bd3f56c74a1384d58bd0c8990529f1dbe91350aa32f) (br 112 (k 5 8 0xc525e6aa6a82a74688f6629336aa0b1d2864965632d2585c34c3) (br 106 (k 7 15 0x4b94aae9439f99e5d55154cd157485a3b3fb4862a048ee1535dcb5207d3893a6b13a8ea7c62947327923abe93aae89fc453127f1db4b724c752690a5284971f8e6bb99e44d0b4ce228e8ad9891d4fd5b4c4b34923ab68af3e8a51ed3a44c515bd5a4744bc1541e48ad477724c752a4a647da162e93f3ed0b56a3a2bd3fae93344d3b29) (k 7 15 0x65a5e504794664a5b8fa4ac75351595e5695953552c344a957898991ac8552d136590d10a4cc4e5e14b0d57417e9933eb25a69697c744ea3b4192929166b4a7e9d2671d22e4cc3622c54142dd2f8ea0a92859c5c5051db7a1c5110e69227194a4b70b389a16cf22644ede3ec9b28a658aad1169fa1a49493858ad1f43cc359689ac41628558525444992758a56a0ab9))))
(br 60
(br 78
(br 110 (k 6 11 0x4152965a6452a1465dd4ad13565d84828acc4eae44efe45ec24153545ed6d52a6526534326689a1b2f) (br 104 (k 6 14 0x18670925546b2d4af25ca9228ce132e32326928ead547742b30cb38567851136aa1a62da46a94665a4b5b1f73f) (br 100 (k 3 5 0x3549b4fc9717ea5) (br 112 (k 5 8 0x11726a8bccc4191e52d66991bc4c9065593f65cac869aa88c2cc3) (k 6 15 0xbf4bc7d7fa2643a646287d9969b44c4dabc8740b5413623b222e996b3126a799643a5daa36a8421d0221d131f53225c59a0440a65aaad0fe62a0a26c65932c540a9452ac452ae4c3)))))
(br 110 (k 6 13 0xfb1a289a66142b3294b7859f6d52ec4fdaaa32b4c2a1a509a24c882a05855755a62a52cb23a94d0c436272f) (br 112 (k 3 5 0x50d9685c351d) (br 100 (k 4 7 0x7d94a4d4578eab49544c3e8bf8e8bad5) (br 104 (k 5 9 0x256b3226add0c59ccca3286fb097ace0a929aacb1f73f146cf) (br 92 (k 3 4 0x10d16ec1a5f1d) (k 7 15 0x3b97f3d5747d06b132755992e2cd132ad9ea11aa92a52284b7142bf4be3a4951d5c532b68fac511713657c755d1f5aa12e9fc764a951425747d4cc1421cff2851d4cad29ac342067ab6a943e9715748ca067a3fcaf44e1ab1136479421f562ad)))))))
(br 54
(br 78 (k 7 15 0x264ad2c459344b9314408e153cfb348439847b28d514c992265a91a569326d6d52263ed2b192b5c4dab7f1ba6292b42cfb1baad94b136ad5c628c5949173fe7a14b595c61a192d58ed0c2fd4f5ce6661aa682a1a354c9376272f1a2648e1344992e5664cd434dcc342eee9fc444c851505195a5a2232d12c94258941475115c8a12e58b25) (br 87 (k 4 9 0x7b0c93751637537132ac6aa4b2b22292c2cfb) (br 69 (br 146 (k 0 0 0x0) (br 151 (k 2 2 0x44d33) (br 136 (k 2 2 0xbb15b0b) (k 5 15 0x474752ed662ca62dcb5299326d6476fed518a3750b5751d6ad5cad)))) (k 5 9 0x6a95a92a872b54cfb2230b1257daa695a16464b9326a231))))
(br 48
(br 78 (k 7 15 0x95164165195991e990bf8c8b244c7b20c52a1d32c54a4711326a92ead0b325daaa123a9aae41c48f255aa12b1962886b2d434bd72e107a328e144632a4a52494ad5cb44494d5529134b90b4be7ec909916535325194a5aa55c21cb36b1a3616590d978a4ca686dd) (k 7 11 0x4753d434dd21a9e8a16e864a6b1d15a68c353d376a2551025295a4a4ad1c4a16e9a2295c2375928b0f6328cb20d4341656a9943495f62a6d55851185cfc22c931ba64a6e265586aa1a92accab958c538616495f6af))
(br 42
(br 78 (br 180 (k 6 13 0x465291a4232b325daaa1294ad2c4b907b314c334a3231572e10596aa4a86972d10f62e54ac91053254134852a4a528c943354b2dd) (br 168 (k 4 10 0x991134cb14a12b4b92325cb44e114ac90b2dd) (k 7 15 0x32435742324d51ab0a971625ca1a709a2b31728c992a52a664a167dcfc68b74ad89350cc3529194a5666e90b9f8c51f6496b6c2a5c689626a9c264a944ca526895a509625c98a70acc50d96a99f685cfc285492c9928cac23895addcc86434566344c9ad8c93d8c9529296e92b42e7e0b325daa629c23d9bb19564589643d94a6eb249298a82ae73231))) (k 7 15 0xc94a5191328ca524f4dd436ea44d2b1930b24afb5792b42e7f812ba5295a9e8e18ea1a164c96e919564592e4c918e648ca52232dd5c53d4750dba8569bb13434599369295a5ba863fcac6aa1a88c2cfb578cb54c82bec6aa22b0c2e7f6909946529c08c528495294b12b4d1384c93773250ca1b2d5328692becc9b06a9a230b9f864284c92b4d5385714d63ab68b92b4d1868ad2e67a28719435bb51))
(br 30
(br 78 (k 8 15 0x2be314e152ddcb5a8692d6c859f73f10699a265f18a7b08e658ba86972629c2b3094b2d2f50cd529532509922ca32dd0fb384cb1a2649c2a5bb8cb355251a2a4a96b6324f6132d52c4b94344cb848cb45665d4fb60d5342d2b9f90d384238e268942a79c2d5252cb50dbb810fb296ee35525ad95e2e459598f66e90b9f844daa8ea0a7098a6ec65591625914a6eb2462a0ab9cc8c42c4b9344e13152e19268b551d414c53854a5740fad5434d2a12b4b1314d12e4689625c98a5959826cad2550238a52d5314c93d919165292942ca5e94c15bb69) (k 8 15 0x18a354d137532344ddbc911948e137632474cf374ad64e644954395aa6495f63551185cfc31532528e25895a689c26487fb54ad32dba3ed834ad532230b9fe0468a4a629928ca523ed5322265c2e7f69256858c91a5594a51642c85946310d294a2ed21f685946311328ca528bc0dd4c09174d55d436262ce56558d538616495f60dd8ba6aaea1b130b9265672b2ac5c9330b3ef32575171ba86c4cab0b32adaa568fe92cacaea2286a4b0b3eed2af))
(br 78 (br 180 (br 110 (k 5 11 0x143143e0b0aae89550a1a6952434686b0c64c925e64a864bdaa59) (br 100 (k 3 6 0x8e9aa56a5c7b186a5) (br 104 (k 3 6 0x5952488c6525434b9) (k 6 15 0x59b542cc7b25daa695240d2578fad532d664b96529057acc976aa8434a0aa5034acdaa94a7e4bab45995e5292eb12e4354a1314d28c86f5c986e1)))) (br 168 (k 7 13 0x464979f689a644ae32a48454cb541f719524999f92ead1aaa11327dae444e82bcaaaa4972282d6b542cc7632d120a31572a492b34b84ada7e52b24a0a0a25ea1d4d2b3450d4ca925099232d434bcb2dd) (br 24 (k 6 14 0x34972b337459992ad8f63254a6eeac3d94a649bb751f6a9b069591185cfc6e85095a811c4b1344e10e130d0268b7632ac86aa52bca32d1374b12c8e13457224b5b2953f3759399) (k 8 15 0x3246591dad86a44f0a970ab2ee6622d2661a944153258972869196885170acc95aa6649f660d5385cfc898d13859644daaa1b74496b64445da1695a4d5350cc352888b84d1599436ea5e5cd193ed8354d2b42e7e20acb3ec6aad6a1a4b5b14b10d132fd8a58858c6559265aa465c235592a521a11ccb175aa5c8992e58a265494652970acc8c94395aa67da173f1026a8ad4c9421f4411959250e32354712cb773219)))) (k 8 15 0x1191a2709926ee04978a129450b74e1344b21c8b1574899f757445258c95d2b51d33cdd6489e9750d474dd4ce646290b4ad8f5c5358eada9ea1a6e85299eadae29ac750d374ad45d44649728c8b123a569bac930a68aa71915a8eca46ea1a9945dd49ea5e344625accb4954395aa650d257d8c19265ad2945f26a9b5561446173f0621bacda6d5b2234b1ba8b898dd55864da551494ad2dc5a5aa8695b13958c50fad53861628d43495f6af))))))))
(br 78
(br 180
(br 174 (br 159 (k 4 7 0x13db592b8eb54aaa0b1150ca19f725) (br 204 (k 6 12 0x21a8ea1486a7b6119682e244759682a8cad27aaaa0a9492b5257f8eb5482aaa86dacaa98a8ca1b4320b1114b64666a1a6e82a7b25) (k 7 15 0x3554320b11494232dd4f50d4757f42b123150d4f6c2569713fd135654748c2cd23a5b22c1ab31d0599ec1489a468eac34117760eaec4957bfca5aa0c3a3d550588891ade7faaa88b54bd3150da1842e965fb3fa7216bd45d3d4164bbd))) (br 130 (k 3 4 0x314bd374e1) (k 6 15 0x23f594654a3a94b4bd91565196a8a5648a51d5724458a5ec941c252941b6c5d196a95a14a6497a6ac5d1992cf4196618fe56c7ae2bb83f1662e4452fa4c7442d199eaa6dd222444cb709ba385a30d)))
(br 186
(br 168
(br 110 (k 5 12 0x9aa24c912347e6b4926464af24cd056d46464a268ccf488af2a4d548cc150d) (br 100 (k 5 9 0x14b3d44448ca1d6eba95a7f1d1f73525ebd1174650b25eb652a7f25) (br 104 (k 6 11 0x384a51c26a9595e4fb8e9e5cd23a86a7a929ab9123a476b24752f5caf34113f8eb1a9e91d6364a8689fabb1d43572bca935512b3ee3a6292b3edab19) (k 7 15 0x4950d24b412951121a990fb4fe0b1926b490fe4d9354894a4ca0a23b335f48b4454126505ac8fb4cd234ad538c91953d5d44452cd692d51aa3153244af4b9149565aa8697a4a86ad24795657950879265496289fc74a531465c3572e1))))
(br 146 (k 4 8 0x13f0b382a7e9ab14bd12e9fb2585) (br 136 (k 6 12 0x2f2acaaa1e5776be928cb75054351d1a2525194d5bad0acc59ae695aa64ae173f1196e929868d52ce3b23) (br 161 (k 5 10 0x64af29fa471d314dd0d18e98b191c268a265e9aa8ba333d11744cc9465ba9ea3b41) (br 106 (k 7 15 0x6242aa8294389c0c75616a4b8cd49187f2ad33411e44d6b63849b2bd669f8708fadeadb554d6472920a859375b54f48e3a4fd2394d648eaa699926959760f29b3fcaf85b24247294fd22b69bac08f2374c9504949e67b49) (k 6 12 0x1052e4bd474b10bec938462a1a9ea3a4153d4351d5c9625e90d46559415356e93f26add68b2c589726498aad17a82aaa86a3a9e9936b))))))
(br 192
(br 168 (k 7 15 0x10d4750518a5c9ba68b2c6297268992ad07d9a335475976b322a588ba3b579eab28293d8c94bbf93d3750519335b5b5429448d3f6a961aa98b4b5663a6e8d12b4aca46aeb54dd9ea1b430cb27f23247338e93f45e7a9aa2682cbcaa94a628dd2e4c59a8c58ea1a1ba99384d54fe0b111714c94226559465aa132c55e97265475294d54d5712e5892e25cd545c66695c65a325) (br 146 (k 5 12 0x191464415912fd32d0899beae2aca6ac52f44cab2d5) (k 7 15 0xd12f4c523b6b1924a5378eaaaa4a7a9a95919335b5b544d5ba869625ca3a5e99226561628adc2ca4bed136a91d4f5196150d315355690d20b1d4f53527a8cae3cf65d5c18b4b5663a6e9559ea33430dd4153f9aa3248e3b11)))
(br 198
(br 168 (br 110 (k 4 8 0x85cf549465115549fa33052230d) (br 100 (k 4 6 0x4d45d9f6d52b4bd14b4beb652a7f25) (br 104 (k 5 12 0x8eabac4a92d531535435255548e98a56a4a6524b19) (br 112 (k 5 9 0xc3508caaad246aa3a86a246a912619e44158a9927a4d63ab9) (br 92 (k 3 6 0x4fd355755543525) (k 7 15 0x1054951120aaeaaa92c654912234891aed0e99132828d211238943191e469565361f689264a12fd0e2655e224795249948d22d5292ac87924aaaa0a9923a9aa1b4962a9482a224c851a1caf246916aab42863aaaa8286a6a5649941482c65aabd)))))) (k 7 14 0x283055553d43491ab71d27ed0a477120a6295552470cf51d6ad84629926e8dd48d5b07b59abdaa35532384ad9bad5518d53150d5689ea3ad519486d54c52b7054d49eb328cae3cf65d5c226dd2f6829ea1a5663b431ba329494a555475aa374b12e4e182a6b1114b4d58a6a99325))
(br 204
(br 168 (br 110 (k 5 9 0x14144d1f26b050c96aa0a978bc9e4c99aadb1115d256229ac3519) (br 100 (k 4 5 0x97c74ad26abd2b68e8bf52a7f25) (k 7 15 0x11e659e43fab644d5699525193069e9424946f22d05ac8a15569223c42d4a57accc54153227e91c75556a4c8a7b6d414a18cb546aa9224a32525199f92e28cb344ab48ca4a265196aaf456cb3a58f24ab22c1a26b928232955525aa2dad58c8a0c955a2948cacc95a173f2e3238e8d54958a0f31d86b449aa22a09aa52d2f8ea0ae1))) (br 146 (k 4 6 0x1aa5c91962acc9ea963560b5b1f73f) (k 7 15 0x312b0b7499161265ba8e9725897a5858a68b2c62ab464a523f8b7ca57d4d6b6b88c9524b6cf535b0864d0559525354a73a50505475232aa8291d64d87124d456e27574753fbfb54193356aaaa32cd582a1a8edac6ea7a8ca1a8ed0c2bea5d2464933414d5196e8e12c4b982a1a8e9352c4b9474d534566252d5435354167e23ad54364711)))
(br 210
(br 168 (br 110 (k 5 9 0x14f1aa4caab5d2b264a933526b0520a91a5ea1cf5192229aa0b0d) (br 100 (k 5 11 0xfb48daa3290a52c746acd53d2f43ed0bada7f25) (br 106 (k 6 13 0x23a88a4abe923a0942c191d496b28923a91a16888b392a0a791598ea0a92a6448d2b5f5918eaaa82c648ea22aea6b49) (k 6 15 0x9799519aaa64ad0998ea6a3ac950d13f4452b464d18e905586baaa91d505114164a86888c7692c514a62ae48e8e2ceac286a4abd1354750a41532b08c547559416224165ee1)))) (k 8 15 0x414c5192628c5658c5414af4c8954154656d5cac92394a92d51ba9f8d591c446a98b4328661966acc9444c8298acb16ea31ba57a64adab8cbb09352835923b29585aa23ad5376865553543505232dd8891d0c52e567599298456972589c26490520a86b159652482a3aa0a935726a8ea937f6a88ea7b59326d6375054351d4fc6aa3b238890d4f68626ec53255b4fe4a790b9b2c834acfb50e7e2d688c753543646599554d4994150d465ba91))
(br 222
(br 168 (k 7 14 0x15d6563a828994664a495499ab148ea1a82ab42650d629359295ab921a2e31d435354958abd1324651d9295a62a1ad110599a8292916688fb4fd2354d2b8c84394a57c65324149ea3b19d484fe82be8ad50a2499c4b544cd1f4acfb2edaa88a5e5697a4acfb4fe4ac913d43512344f24c92f6490dbc93da4a32dd) (k 7 15 0x26589584ad135476b294afed51552c4c9ca97270a6a47daa86a0b111a27098a265a96ad0d250c53758918a99abac256941325292268ed85aa314d5a18d54d5058893d415915664a611054750a4351db09325694132561b588ed64acb534158436ca5aa41535888a4b16865e5915664a79))
(br 168
(br 110 (k 6 12 0x44561222d53158514f88abac2d55492b264a9335157ad92a55a273d1330513588a930d15d4fe0b19) (br 100 (k 5 12 0xb74bc50a3ea196e99a567d88fafd76d52b49aaf41f685a245f25eb652a7f25) (br 104 (k 6 11 0x4750d4944351dacaf2a49e48ea5e9aaf25c9774fe4b4112fdc86252daa67d5d92a1a12fc4ac31d297255c9b93150dbc8a5c76935524a2467dcf5556a9555e63b19) (br 112 (k 5 8 0x2b2a4b54acaf495222357123493543692bca84ac92fa4b1488a3a584999e9434461ab9) (br 97 (k 0 0 0x0) (br 92 (k 3 4 0x1112650d25f25) (k 7 15 0x10549492c448ea1a82a2643a648ea4b1923a9ad24136bb21c9f24491967594495b4fc6f48cf221c912bd3225f1d4d450a5f3da492b2469b3fcaf8cb544ae3222499c488ea659553e9220ac290586a654923a89a0a92c658aa51022e8d224a3243692415254c899aa6a1d6d3f28d232cc8cb12a4a6c59936af6aab4264858ea1a9aa4a1973354d430cd3f28c8cc8daabd)))))))
(br 60 (k 7 14 0x7dc8ca196e9296c6490d659053773a4c8dd3151d56865d859d264adbf8852b499584c9b593d4d51d5fc48eaebfca4c96a979565195051d48e22a18c5324bca335b92eac48eb264ae2314a4afad5b090548e22a1d8c585aa4d50588a863264b3f) (br 72 (k 6 13 0x51c8cdd4cc2cd8a589725e912689aa4d50d91888d6555225a95e5196eeac26b616a89ab75232b4d52c4b988a87632c24d5052c4e12e622a1a4b3f) (k 7 15 0xdd2167dc8cc4afe414c5b08c54c95a565a94d4c947491ca57f6a8d531686374d54351d1ab2388eac629236a8b348e22a1d8cb09554d505888c5a1cfc448fb4ae7e59ab3250d5918e16e8cb30cfb44c265aa5c98a688c55faccb5a6a6aa8692d6c9ea6a6aa23231293257970b52ddd586ad8491c4543b184aeb2b0b549aa0b111aaaaadf434967e61)))))))))))
(br 106
(br 164 (k 5 9 0x4ce2298a6b4b26a45d3388965a1eb4344fb2f66aaa8fb86dd455d438eaca9893750cfb86e0d2f) (br 76 (br 196 (k 4 5 0x11d4c5251363ba8c859f705) (k 6 15 0xc8a1638afdad67d830f2a0a4b591267d976871362fceea32167dc1491cbc4ad178eaaa82a1a33e4bc92aa4fd2f4cd178ea83b920a92a1ba9)) (br 60 (k 6 14 0x26ac7a7e48ebb1d26b0d4151120b4149492a828eda445cfb4de1ae09a240a824366bb92165764aa0ea420a7f6755b4bcaa2944a4d5254bd0536943496bb99) (br 180 (k 5 9 0x474564517daeea1c344ad8f4fe3a988fb53e1a829a269) (br 204 (k 4 6 0x68d2d8323a86aae92d652f) (k 7 15 0x5599ea56146d4c4af97b35414918a99a28b0da689548e8c6965557d3775a12a36ab4ddc8895a171d4d531ba91d445855d5654c7062673550d0b48c95b1eaea7f1d23b114c450a832512342d4232afb0dac8369bb352f42adbab2adad117b5543772978369ba5ecd5254375289))))))
(br 110 (k 7 14 0x465315042c72b5263aad15d4a8ba2a90a9aa0a22549266378fea7986794654a2ea42a953223b7910a52d643fa2549509192658b111592c8f2448c54c843aecbf3f90d52c9ad66b60c49910d568cb2c61a66a986f225595266a5067f2f) (k 7 15 0x4650524a9788cafcab6596f1d20b0d574950b2accb795a467d8874bd962b2a4c445ba4a88a650586865c76ba1a479464dac5132292a58e9259aa0a8683cd04992331129242c742fe3aa0d75130992fe3a88c34474a53c89267a93352665d9f70562ab40f24ab064fe5f1d1b58a2655ab916e97a2626b2f44d96bd0a7a2e92a94993461a82865a4b0d62865b163a564a4c750d2b2bcc957ae1)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, true), (99, false), (93, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 0 := hmem (94, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, true), (99, false), (93, false), (84, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 85 = 0 := hmem (85, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, false), (138, true), (99, false), (87, false), (84, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 85 = 1 := hmem (85, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, false), (138, false), (150, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 151 = 0 := hmem (151, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, false), (138, false), (150, false), (144, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 151 = 1 := hmem (151, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, false), (138, false), (150, false), (144, false), (90, false)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 151 = 1 := hmem (151, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2.main
