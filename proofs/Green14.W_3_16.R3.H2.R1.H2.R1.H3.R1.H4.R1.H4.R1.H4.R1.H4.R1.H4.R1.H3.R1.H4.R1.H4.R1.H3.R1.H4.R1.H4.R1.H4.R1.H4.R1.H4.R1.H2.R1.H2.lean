import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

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
    ClosedState 116 238 (0x4000084000000000000000000000000000, 0x20020dfc760000000000000000000000000000) ∧
    ClosedState 116 238 (0x100000084000020000000000000000000000, 0x20020024dfc760000000000000000000000000000) ∧
    ClosedState 116 238 (0x100000084000000000000000000000000000, 0x20020024dfc760000020000000000000000000000) ∧
    ClosedState 116 238 (0x800000000084000000000000000000000000000, 0x24124dfc760000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 173
(br 111
(br 102 (k 6 12 0x1434651b25a8da334129496aa2a0a7e8ca3647c4426e7ea5a3647a87351559aa23250d1132a92d4c52bd4f230a94c8996ca2a444a54d48c9b998d1d8b37) (br 165 (k 5 9 0x17b23684a46d90b92bc96a4a91b0d45358b93cb14324bd98892a6d730b) (br 179 (k 5 9 0x9689b98cfd5343d251314fd2585a8f1b28e8da4a10e51cc54585d0c455464652b37) (br 172 (k 7 15 0xbd33caf2943d936b942457e0c2e69e4d95e61a8c28d72b194aa2a123155e618cc8793f4950f4da869b90428d225ca8a8495e6193c679b28a98a8597451936848c5579866b09b9895e61a1287a544b67e91a1e87) (k 5 8 0x1370911ec314657a8a42cd95ca12324676191542d0f75)))))
(br 106
(br 93 (br 109 (k 3 4 0x67d6f35d43) (br 179 (k 4 6 0x35d3727ec795e9b21f972869bad719) (br 88 (k 4 9 0x10f2469e6f19f46d574d9668b1f48ac94b5) (br 74 (k 4 7 0x151acb23095d4bab2511) (br 186 (k 4 5 0x7d1ad092d433e123e96aa3) (k 7 15 0x2cc831661f8ce874dd430cea1a6c5c992889749ba8e879ac2a4b91f4e1598d6a1854a22cf43dae41864952709bd8f1fd6f4d893acc59d3d4320c87b5c4967ec78feb7a6f763853720d251f4b5d68b524e91a6e92c251bcfa8c4d89bac90f21f5943906425116ba8791)))))) (br 98 (k 4 6 0x119095a78c94464aaf36cc7) (k 7 15 0xe1689e470d745c9a35109b5c992911a2649666baa4b514f5793b68a32136af36d372ce124dcb113eb370858952c9152b56bc54455666b91963859c456b0b046b4511284a9384bc89fc749f43ea2b2d64952c56615e70a8caca1c952c69e2ccee21459acf0941822d52e10b52bd4643c25aecf)))
(br 136
(br 108 (k 7 13 0x2e47724a9a99e5c916d70cf5ca9c4d92e6794eb514ec91364b94e5cb144c8c93449f99e995193a26a8733d7235ca323c994e56226ad75ab0c2d5465893f27d364194f27e6ea18a7a8d4e3daec989864c49fa471d35d2764546a191d5f48b54525316b25348b544754e5254d5620f245a7f31474c348e96b3) (br 102 (k 7 14 0xd7acec2d0499494d10af27e8e6d8af27d762658a57d4f85a6c4fd9759d366b0fe4f9dc628c98588716a75385761c2bb42ca63254735cdc3c942689726796955cb53d92533c488fe4eb14b1324c32bd321324ab24b4b02a8c749127e4d8febb51a9c618b512d2730caf6298357c875894f50d9e8f176524a35888f2c4cf24ca528ca72bd32648771325a90572d7) (br 90 (br 104 (k 1 1 0x11d) (br 93 (k 2 3 0xdb244b1) (br 97 (k 3 4 0x2728eb14cf) (k 5 15 0x132458de3f90a8ea6c9735ca76d8994a87158b141d532b397235d62cf)))) (k 7 13 0xcf6492a5281d5467933d721352968ea8a8d628598b2d19e8598a85186324b1162b9a398a85a444b54e61a7230caf67a16a898a9d162ac94336d411b7514e95936cb19c892aa2a32c4a898b59644a7b6e5abb))))
(br 141
(br 107 (br 77 (k 4 6 0x42c6f109c7a3c64932af0c9a0aa6a3a6b3f) (br 59 (k 4 7 0xc32ed675bc6f3064ccfccf) (k 6 15 0x1413845199a60d9fab91ec795ebbadea58a4c9d354e68e505359f8a3b3caf5bd3f17d845d8c92e546668bb58a960faa31ecb923c5f73151519626693fa5ace89))) (k 8 14 0x17fa3c9c7b15e50576831355051d0febe59ede3787759e7e344a3b34c928e59d6f91a6b1524a5ab155e12d4d527afb5e51d6355539cfa3cb398aaf638b3cfc3b9bcaf5da6c5d8a0a6ab7c54c52ed5e26ac326a4e98aaf13ebe4d50b9f9153650b28284d1d635553947cdc163394d523a38991eeee505234d4bb9b92323c96d9c91a8337b79475bd57bf8589474710f6f679415956b54cb5cd50b51ca3a167ea7))
(br 146
(br 66 (k 5 9 0x11d2f54110b8e94a5ea83312aa9ca1ed12769192367a2b0910bacaca4ee9a28751216a1cc63ad9) (br 71 (k 6 10 0x33c6290f4d90bb999e2c2d75c50f4e563312168a99ed113b6bb1aaa9359ca1e1e48b287518eb6449d376ca2b09) (br 61 (k 5 8 0xaf19252a1c6c96a579e4629b2cd1a284b6c4550b33d928490f2bd724ec59c2d2750db2a3) (br 56 (k 6 12 0x61a6c8307d294af314f233d0e58acc328ee4db5c578bb36d431fd3f43caf4d93f1fcaf27d391ae6e172c92c468a354343d66325093644ed766cae5aea3) (br 51 (k 6 11 0x172cd25c67abc5899ad92161fd3f2bd0f4d857a1e9b42ccf35a8626d0657d5133cd9424af2ec3fae5ae49d4b1769b42d66a3) (k 8 15 0x19a5a98e59d5c6c9714754d506a215f23bd8d933c6c95e67cee4e272a0a62b4b242f54e2cb666a11ab329c9b85a8c43caf2653621e9bcb90b33da215e4da8c6b0af51a0c2100d12216b336c9b10f4d977971ad0c5ca122c5b25798e1395c99284aecd12765654b9aa46d9166cf159a0aa291c548ea4e4dc2d463f2d64d95119b6f1f6ae2835123491dec9dc9c4c559335b335192aaa3b0b51867b44891366d97797a192430cc72be9631cb52bcf222c83669b65890b0c94e66a85a9d4324e4551a34616b32163f857b46868312da78feaf8a59f9154755e87a6d465318a589862c4c9294c530d9a4b8b36395e45589564794e466a16679b142d318ab245da16b919ed10b34de6aa1a4e85b6467a2a91c25465d))))))
(br 156
(br 71
(k 6 10 0x93a6f590d1acb432d4642b2b121ca593d354147428b194d53126b275891950d9e262acced3749db251c8d565414d62aa3)
(br 66
(k 5 9 0x12d4642664e9ba5b59294519b693a6f4d0d933d4642545ac8a3b6509a598a6dc748ca2a6163b41)
(br 61 (k 5 10 0x8736c43d666b90f538b31aca730cd7679276c90f52e2a2831549e6ea3) (br 56 (k 6 13 0x109087aec9d2b2a0a6b15365469b21215e87a8d366b1866d8fe8793e1f9dc33d511d467d649d286d92b29aa831551852a2aa358a96b30c58ea6a98a1e96a2ad71418cab296a4f37) (br 51 (br 155 (k 3 5 0x6dc6515306d6d0527) (k 6 15 0x6bd9743d36a319751a1c26a9b51dd443f2ebfd641359fa1e9b519dc51b6d4b03795e87a6d4626315316b228ceea5d3c26d466da0caca3a9aa834326aa0a6296a2ad7)) (br 46 (k 5 10 0x2c48722aaf31cd91594768aa0a5a504b133d4a3646cc666aaa95914553e33414d62aa3) (br 41 (k 6 12 0x10ecf1d51536546172a358a96b31b253d9727e3fa1f1506fa7a1ecb8fe63aecd951a6c16a8ad3d7f33d5726a49cfd464fe86126a352e1ea70db5d632ac95996a4f37) (br 81 (k 7 15 0x4c5152aaa2a6e98a2b591434ee5a29e9b8c34253753d7aa9c5429677855d63371276c2aea35cbb544cf3664e9bd3493aa2679b28a86dced438ccd429f15277454d5438c94396d045a89f4fd7649aa2186a720cd7678b5515b31d) (k 4 7 0xa1dc4b5a875955d4d5051d)))))))))
(k 6 10 0x51c9da12a093ba3cb5352ae9f95765efe0c3abd372d55e8f3108c9932d566770f13ba8a828495e9f8b55066b1d1925d99723d9e6ca3b27)))))))
(br 107
(br 106
(k 7 14 0x545652125999315064c85394651145a4ac5236cf03ec8562a0a722c5125063221c5ea832128230ac5c22449cc947d5c84aabcb32e612bb167484875dad6858a3a172121c9545896992b14549db3c8ba08cf314c94c89521ccf45612a91922ff091f5255bd4f2fd0f5d84caa454c259e2ccb10c984916a98aa8c2a68e888cf90826ca949e434758854c24b14d62a12d16642b12a4b926616b5)
(br 136
(br 108 (br 154 (k 4 6 0x9ba369fdd446d6249d1b51e7c46d51518cebf) (br 156 (k 2 3 0xc555551) (k 6 15 0x163a7aa6a3aae62c8c3c8aa33c9d1b545554852524a28c8bc58962d8d62d6f628d761335149e162d6373726e8ea3626c5ac6e4e5471262a325aebf3f))) (k 7 15 0x1224b86197f51b2ac457d470ea995897ecd242187515c848d46ca4a8a56695158896c85c2bb04fa9446d32a713238ac4af2e59a4b8e15db144fd5f51d2766a723d8a38d9164b91b48d5e1124bac4955db3c8d85dac46296299a3ad4265626489f29d725f94913e4788b5f99e59a6426296a648f5f99e792245396647ae44d94e47ac56a4b8b9384b1174670fe679ed770b))
(br 146
(br 132 (k 3 4 0xb5b033f0bd476a323) (br 100 (k 5 8 0x24eb3274a76c95e9926a47498cd5b206b33e775f48e2aa3) (br 92 (k 5 9 0x49d8b27290a8236c831dd1e42d394c9474f243851626ca164c946bf) (br 144 (k 4 6 0x2769bc555142c5ea9ad9) (br 160 (k 0 0 0x0) (k 7 15 0x16a5dc2d3b28c5a8d3350132b3314bb2d617310e25d527575333bac858d6493cc45898b51a68b2c2d27545595e85896a4ea3c30ca72cd3a5896aa39a885a6b310c529d322fd7b518eb642a31d4d5b339))))))
(br 141
(br 61
(k 6 13 0x535cd2d19c14652ae629aecfe16aa317dbc4f17c6c99a8f1725d8c93862a62abc1d8cd298d693ae6cf)
(br 81 (k 7 13 0x22baf14e3251d4d5b2385354ee2a4e68f3f08adcc8ae2e7f8f23a9a8909c27fa3aa2385354ee2a51d1db7dfc2feb1254a5619522956a5ca3c324b5588c92d62aaf0c924f1d4d5b28aafcb7931534ae96b3b2a3412825acd6ae595512e76f5fea645491a9a93a729aa3b735449de8c9aa468edfe7e22c93a3ab6aabbb08c5d96a6b2424b535bfe8e8ecf) (br 76 (k 6 13 0x425415faa4b5294972bc5894e2c4a7425b25a95e9b0d9262b1a4693a76a0c2d7e5392e8315edb0c549db2c3) (br 56 (k 4 7 0xbb22c9719ab7a6caf33c17ab542536679868f) (br 51 (k 4 6 0x33cc51c31542cd92126ca6e579868f) (br 46 (k 5 8 0x2a4c90db20d1ea726c8a9b30922a4550b47d04c3) (br 41 (k 5 9 0x36c9b1166dd852753539106619b7471b661a9a9ccdc5c852c8487548a96c9c285) (br 36 (k 5 8 0x504b54245fa2c5fa0cdb30c585318e94aa694733d15a094b2a5c285) (k 6 15 0xbd4d51d3845796a90a12709356cd846c8d99d8c322cdb9b8c533ee74d0dba3a4e9bce46799a4e85e8ed7310c9096a8b16c631cc52a6c83549412f57213629d52bd1531d6c833e42bb30dc285)))))))))
(k 6 11 0x11d2645896a549b2364bb22c4ea4e5793596cecb0a833f4dd474714a8e8992f6ea62aaa9ad444eeb24de8212258a82c9174d99a93b5646ccd51b15)))))
(br 161
(br 133
(br 111 (k 7 11 0xd9465412c6b8992a38ac93fa5b64b8a7e67b34428ea4a94b518ecc423a64d9e631b262292a8c74bd6c8d964c946685ca9f1d5c48db24a8d1e621475cadaaca3b5146e8321232505632325ed1d3f989714d68b2d) (br 106 (k 4 8 0x1250bb46d3b92c845ca4a5dcb4475a2a7aa4b5) (br 136 (k 6 12 0x17f2d4653f4d53749457e4ab3a8e5466e8ca7f5905cdc4c92a35592a329aa7f4f2c628cd92d4d19f9413466e4fd63a7a8f3136ac6aa21e46cd464a9f96346d3f606629ac743465a98a6ee1) (br 146 (k 6 15 0xa8c744c467d463a29f1da6a6a5eb64b1504556b2b8a9a2e57a28d626cc8466a76988acb34acb64b58eb440bd31d5f4dd7e68cedc762c57d7e37a6c90a62a0d3d46504e225aa7cc4d150532c9) (br 76 (k 5 9 0x2753b5149d9c2a2cb45067670a8a58d3f98c6c5959531662262cdba9b25aa8b1d) (k 7 15 0x2628ea429698713190a6b4f1935d2d4d1ba96b14b516629a8a2cc6434f25abaaaad12ab412e9472629a9b290d3c4c59270a5b5d2d296d04d1b09215153f4c53546d1da6a8c2427d1be9e6896a35a6e4da36710d1a88f24e921a0a7e9b9314ecb55063a38541968d12d46da9741576368509dc85354c68eaa89b4ed459697514ea0d463a4746f27639b4448ad55d29e368f))))))
(br 168
(br 136 (k 6 10 0x242bb1ecdb2d6aea6496ab29fa3a8da429ba9c4669e8e99b412aeb397f6364e1675c932acad371a794baa8cf3663b25) (br 160 (k 6 15 0x12d37d1b14db89bea3c8490ace5f884b0b2146490acea92b2e15d85c94aac92254863214e51b4b562d525b650d590a7355139b3a965c55590ab266a3b25) (br 157 (k 6 14 0x474589214dd3129e6dc752d19e8797f6b5385394b2149eba33cb13653243d21475755548ea72cf28ad9272b16895529e4dd7ebb322acb6612a311955537849592fcb168b5467adeae8bf366131b) (k 7 15 0x8da6e19a9996d945d99ed525b7125a98a4e8db84465213858a126be92149ed6a3aac496d64cafba70c8a972549d02a3af5716c9194e42fe4e355752ccbf9cc251b29c26cb32fe12989b3255d8a7df49351d1b5ecbb67c74559766daf6272da9a7264deaf575928bbc968ad9354a2a4ac514e53d0f92aeccf8ed649896b4264f5310993a6e1b2df3448dc9d3f4963b4d))))
(br 163
(br 89
(k 7 13 0x29e8e9c22d464952c6aec5da4cc56a9bf211199d8d933c4e8e1196eabba795e2ec7b4da8c1b284c9d9bbd8d528d76558d54dd3146677590752953551a224b4a96aac4a79a212c93274b14d8d60b9a79a24d90993ded5624c7b28c5194f9b5d847b7ebec9cb0ae65f127df942bed3ed72f)
(br 83
(br 111 (k 4 7 0x99535531725eaac2654d2ad379b5ac66a431b) (k 8 15 0x25a66b6c9143c835788e9b29b1ad6b2acdb4ccbc26c9d55ad64649b5dc4413648ad2995782e6768e8d6669b6af3d8be424fe2128eabc586de3d9573b17d1e4ed1d5b484ddefe67c6c0796f25db63d8d1244cd2bb6f11990a5b4f13a4e65b0f33e7653ccf1fc6e5ec9daf68ddbc36d7b4b8deb7cbc7f13b968f24ec3d3620c469ec6b135649725a9a23692a2d57a9b09db24bd3a831b25224863adb276a0a3a84c6d5ea3))
(br 71
(k 6 12 0x1aa9b0bd4d9ac8324d1b1a25e96aab27c6a97adb0c72a5325595e2acaf5a9bec517a136b546c5c99b092655626d1b6fb642fa4e9da36358f6334e153d4653d26cf)
(br 155
(k 5 9 0xd5276a0b26a336c4edaa88946bb364ae9aac518adf)
(br 53
(k 6 11 0x57aad275ac4ccec57ac49d23228e12a0aecc50af4edaa519b62e2dc9c25ed4c5198d3b5d9be37d8a9b)
(br 47 (k 5 9 0x6a98aab16c255aabb4ed1b05a9bec5b385ab551b5d8425412d5aabb97a6cdb) (br 41 (k 6 11 0x4469e53e8284946bb29e68a124ccec9094658c6cdb0474bd6262a760b7eedaa51a1e474bd760de49b54a3176629b24ccee9e1325aac5b69b) (br 35 (k 6 13 0x16aa31c49d883559b6d5156bdad71106fa7a1253cfa0de4f8fed54446704eede93d3d0f378fea34daecdf13e6fb640a3a09a2af37d563d9411f576cf) (br 29 (k 6 14 0xd15ad411bd090bb46cdf4255ebba77670334270fd5eab67ad6588b6354a35d86ca12a3356766dd3c5584a96aaf2ad621aa51d9d4f5d98a9b) (br 23 (k 5 10 0xbd19aab2d43796ab5a763d956c536c6d8d52d556978af1be3688ac428cd9558f6cf) (br 77 (br 167 (k 5 12 0xaf37cd92ac9d28c6a946b10de03e2f6a6259bd4624daabb02f4915b5af37aecc7365466acecdb) (k 5 15 0x37c25aab5bca336c49aed1b3f92eaf8d5264bb3155e15ebb314de87857b15bf67)) (k 7 13 0xdb4bc679b2d10d193adb5d424df0ab33ec6258ab3151b2ed5e9dd9c5ad095cece4ecdb68ebc2bc97678d90af3387ecf3155615e4f8aeab258abb58b61bc334e13799ea30de33cfb115d833cbb43e428c92196a8cacb567627db74f))))))))))))
(br 108
(br 198 (k 6 15 0x1652ca4ea7e849274caa68d9bec92fab2af4a2d64b6a4a496922c6aba373162559465092058134571b2c7492aaa8e8b5925a5cfc9d46ecb11) (br 203 (k 6 9 0x276c95c553099a4a3298c7498ae2b4ac28ca5f352c6aaa4e8ec4493aa68ca365d4b8c256346e3a46e2246c88c966b65) (br 208 (k 5 11 0x6fd8c93a329d23b0946c17633c449937ec6494929bf2158519ba91149d3a475278d86fc76136f) (br 213 (k 6 13 0x17d47493ad6bed355324aaaa3a93c453b23692a9697cd492b0a4fe628dae2b4ac20a7c0ad2aecfca5d8c9d46e222e31d54d3b849678cd9539) (br 218 (k 6 15 0xb123b115c51b424b1a3684a1e43e9f3146498aaaa2a4e90a32425199dabe4653ba6aa6625715a50922573978794fc9d46e229adbd39) (br 223 (k 6 15 0x475312048ea62d12c571464b5d353b4d4b193a5a55d9fa371119253c9fd2d7b46cbb5ae3a58abe5f56ba689b5ac7b2ee2229f315c569465119a851b25359ddbd39) (k 7 13 0x29298c950953c44519b191dba93a4956b52e7e84a36a713a4eec69fa36cf13f51a228daec5c5924c51952498dc63a58abe4bc97a4d6b5f69aa9927535635c55518ab2a4ab6a9aaaa431d888811468db26765246fc646fc6c66662b4c951123aa2cbe6b6f)))))))
(br 103 (br 198 (k 6 10 0x50451a1e5391e334b535cec9796b326764bef67b1aa888a95f8d621566bb1771b08596aba222a4cbd595d5454e8c92e51129cbf668ab2ed5365) (k 8 15 0x47451a9c8f43ca2aaa87aee9389ac74c943e766b2ea97a4e19287a3aa3282a4c94d523e76554a2c750fbd9ec4469ea0a5e9290a6a8a35f8d64bd252c49d21566bb1464994e47c6c4651154d352232f5065a505190a7b86c28ca832d605755153a4ecab46cbb54973584891769dd3c8f19254afd9b650b328c8f3db36c58a74e451a5e1d8baa6297a832d576ca9caccbf9d96f49c7b29e3627d1d558a3444b52fd7797)) (k 4 7 0x25b4f13a96b24b12bb193844ca9e336d311))))))
(br 155
(br 133
(br 106 (k 4 9 0x127889c268a44c7454a91a2b5) (k 7 15 0x7096a996c59d1c4a2aef47554282a324d7e6d93b538f638b24a090a388f6bb0a31ed9a4c4e1335326c85dcb4a3cc5275a8d926a4ea92c95c54755493d469e68931a0c445a99a70a6a938a723e37572a27097157d47556374d0a8a7d72263716362225a66c44b15da82aa898ae5274eccd5558d2225897abb6c8a09b291688ba9535154b96a373113a8dd0496c459325))
(br 138
(br 156
(k 6 11 0x51caaaae5b551a3df5772da6294fa3dc464afb5f13197d4c53e8eafaa6b10b8b432f84b12d529e232afa28b3192bf59cafcbe1341)
(br 146 (k 5 14 0x4893a4c942c9356129b05edc58184a345ec8c325694ed4fafd053131551) (br 106 (k 5 9 0x4ed8121d6d1a47d1a290a44918bf59e821534197c244be8e3aafe59ac64f8a942576e1) (br 111 (k 5 8 0x18a8da8ec954c64acb2f064b363657e5f411b21c59335) (br 79 (k 0 0 0x0) (br 171 (k 5 10 0xe14cb3b1b2148dd542647121523632124eac612351afcdb26a4ca9c7b1c636c9236bb) (br 186 (k 5 8 0x2122135152637474d451e624c6124c5092fe36c9098a5a9aaab2f5190abb) (br 76 (k 6 9 0xc95555f306cfac6aa9b741376d18d6538d119d36384d94252226d93472fac497a26ca911b64b8682384c5246632f) (k 7 15 0x84cbe8e5071a4befea31363b85bd5d57e769a95597b257115e36caf97d1c5765e9f97ebb51e244d8bb554386139d1379328e5de246b51afe599c41b61c6374704898aa9364babfd8f3a0e14263638d1c2da84c6e8ea3c4a3c70884b857d5965e4be8285)))))))))
(br 108 (k 8 15 0x2629b4d464c842fda31274c7468f618bd5e50a4c5325a8bd326122f4b168c6c5566ac692f2c5355d92164c949a947a6aa6aca5e19335929473264233461c6d7b91b7c4851ba3972a8a4f392aa9aae22ed4b176b8af6af92f4fd2555a96b9a79895b55fac8a7cd4a3aa3194852524b596696346c8de5c596ae9ca9a9faa6a3c64a6acaa3cd446cbf466f268db6620ab324af9b62cb1dec6b0ceab946bb46e4f11) (br 163 (br 93 (k 7 12 0x97a6d6f5347f27d3b2425894f2d4c350595978c315741338359dcb33d8c351c44b987625ee12e5663595e22d0914c2f4e1226125acbca34da76d5057a144bd63256129db54a34d858d36298d72f5fcef1b) (k 8 15 0x1728891166952991169d9b74f23657b0c30d4f88a6ab5064abd362629b6386692a9b4f8aca8a98d2d1b359215ec8b52d66df18a1be5196abd2329cd0535534a7c444da76e13a91b2d44cb141b8fec30df4d8d6cd48828d366d8f72f5345153b4255e669471b29f11296bd868d15098db7d9237d11136cd4ecdb4fa9c2a64298a324e453d63bd94b7098b2148e5e25b2f4c951a68af11e8b24c5796a5336cab1ac7711e64a9c246a5a6e8a29475708aeb47af34676a38d857ec6bbb3461a97592725acc42bcb3bd9174f8880ca79172914dabc4daac6b1dc709463baa4b52cdaab1)) (br 93 (k 6 14 0x44525354424c329caa9ab415945fced358daae5c4cdc6d7fa68bac24b1505359291b9c858b34a790e668a346d4e55ae4a6c9ca7a7e2f95ec33862351) (br 98 (br 156 (k 0 0 0x0) (k 6 15 0x525190e188aaea69aa92a775112531d4f2bcb5889aa26dbe9f05393ecd4849d132c72d622ba9112d6ae6a848c45be4465f6325a4e952c9)) (k 4 6 0x4949f2a426acd889ab6315339)))))))
(br 179
(br 95
(br 133
(br 106 (k 3 6 0xc92e6428cced2d) (br 111 (k 6 12 0x163062aa31d5fc4dd8cc998a823265b4b096b1d3c888cdb72992f4d3956ca97b1d0abbb8977f58e633f) (br 136 (k 4 8 0xa35fe9664abb312ab2d1462a31d556373f) (br 166 (k 4 6 0x2629fa771b23aaaa4a8f24aa3) (br 81 (br 141 (br 157 (k 5 15 0x2345d1d5af4da3a66972c92ac992f45edf4a52333f) (k 2 2 0x27e9b)) (k 5 14 0x2e25d83e9b474cd295925c9b2678c95f4a5d7cec98a5b23)) (k 4 9 0x16b23a316c95551d23b634ed331b2764764a8f))))))
(br 168 (k 5 12 0x16b2ed8b46e3b3f06ccfe3b4b4b4acd3d4154c22251b64d533e3a5da82a4a5a58e6323) (br 138 (k 7 14 0x1714655f5946254692925ab868a4298a8e5e2333b146b2decc52775f8d89b6fb244cac434521465099db54a7939354cf17e763551937e7f5906d976c55b66228c51a33574948cb5676a5864b5e2fcee3666d4c2764be129bbda969f92f28d3f548324db9ca633b8cd048da5e2eca95b5198499b23) (br 103 (k 4 5 0x2226ad9446676bd9776f) (k 7 15 0x324c0a8a8cc7457c63156c52a65ea7a96425895b5199f94f52d3f918cb952a32648f9d9234fd4523662952bdcbc5c4c98da4b3bb793f54d4f18a5497bb7cbc92aaa8ccec97a2251c8f0627ea5a8b1d1318da4a88854cbd4b6fb2497d56cad90549265591aa36c9aabb)))))
(br 83
(br 111 (k 7 12 0x2c6a8a973149458c9ba3cb453cd1446624e5838ca2a595115065a92cfc4c53f4e63aa6a22b193144539a99394fe8f1b17ba3aae53525a5aa70f15e8a8bdae2b92d4d9325154d88362c9b33d520f24a99a29a391b571a3aca8aa6d6b53d8b2f) (br 71 (k 6 11 0x12f4e49143c628ab36d0ba78c536cd9334cfb08a92acbd2bda228ca3a731b44632830ea9ca1e2a47f544e142cb24191b43e323b2127090b688e142ec228f1b4749d9273943e326b) (br 76 (k 7 13 0x1e5094548e9923164a51ccf3165e18b3f4be36cd1861d462a0d0f66a144951b4bd9a91186971b6678e14bccf62d865598a9d14127288c65510954da76e1a391b4952f3862a67abc45592689625e99e628bd2c48eb1636324c533e72a9087a6ef6079255112a536c9244830f2656293943ea2d9) (br 81 (k 7 15 0x296b5a9f47364cf16a67c2ca585b67f155fc4f2bccf9d94787ce4a3aa29688aa8ea9276918b1a6a231954498a470b9f93f5449dc2c9e4fcfe0b12f6773f30c7fbf88c91b4717b1557c6ca79a21b6536f6b8d1c5caec5d922d94d93f13b6497b150bd4dd1ccf548c4aeac9344bd2c4af084a6f36b5d1ccf70cbca795e50511a891a6794f33e1725) (k 6 11 0x5eb150b28e6d883bf857ced254b47fb78bda6cd92a4bb1b2b2b15159786c9525c9a2bd204b2a16a51365498aa8a171d42c6c669161063ab350a9c9224b864b34914e8831edb22456b11)))))
(br 65 (k 5 10 0xaf3655736cdf2774725e9fa469342c28ed59782a4bd378fd0f51aec2be762bd16558ab6da168f) (br 59 (k 5 9 0x42d0f156a5a17731aa22ac761e5e36515519be858b2b54d924a9ca5e87a8d769b) (br 47 (k 5 12 0x33c9342c67a163b21e2acdf24e2aa884795661cbd2336d3ba38c327eab6c8ab8586acbd769b) (br 77 (k 7 15 0x43c1937b314c737cdb97a462c49d9dd1c51e469fd44a3ac6aaaae5558d928c531e722bd57649be87c544bd1e379466498e6fa1ed90876f9b637c2c0df3f6aa1e28ed59792513b54e2a8ea8ea8ce455e2aa3cbcc743d46bb) (k 5 8 0xd95bccf42ca8a3a85a32464cf455519ca1e3b156bd9b6a5a1773)))))))
(br 185
(br 95
(br 133 (k 5 11 0x479236fcc521505355345756998a6b11354a2a928da6a4294f4d555546226ac9d5f) (br 138 (k 5 12 0x1769cac6a78d5b69455054faf939324bb5498b2f272546833f2823156d97a7ea7c8c6f9ab35) (br 168 (k 6 12 0x26b5723a1b26798b1d9291d46e229a86c9a26fc755398cfc4754f5355358cdf98a829a91b26d6b146bb9fc8c494d1355754e5458eaa65fd75554bace6223566b27) (br 108 (k 7 15 0x2aed0cbd235fd7757c3157b97a9e5b67e9388b91eac4fd56bd9165e5398db3c4091a49d6d2a53523546bb1494e553979538d95391a96b1aee5155352d39ababf971318eae252531b2aa6494df9194b88e3497a623164a4c5254e6363255356511938c549e47831be49d3f37f3627e59cbd35a589bbd89b192a38d99b46d1628d776f) (k 5 8 0x6ab24cd4445164e9a91a6288ec6d522469ac4451952bb5ec51c6edecf)))))
(br 89
(br 133 (k 5 10 0x325314d4364d18eaaa6498f4b48c24258c9e8e9a8aed3d4798c449aa4ad5) (br 165 (k 6 10 0x1b31d09a9d62a4d45aafa3ab168e4e9621ccc52a437edea3ae288cd55d6ccbcc18d95963a1332f28cd537e8f0f) (k 8 15 0x5dd1c222bba797753ed6b1a8f230a3a3aa29a8bd97747525314d62217a2559e2658a58d1d356a9395d4acaeb354464b2706cc4f9062ba789662e4ebb1b28b0bb3b8d9a7a6d46494a8c44d558cfc30e2aa39155bc67d1c43d9e9d2cabaac657adec50e262952d93d9151ac3dd1c965ef36c5867b06d9454b58e131586e3ac6a791acd87f475595718a4e90f2adb22350f66d634728eaf9aca3e0c87b36cbdbc5551dc18c5b7e2d360a953d5d6c884b862a53c9b66e8ea3063c25412d68e62aca8ab545068eb2c45772f)))
(br 65
(k 5 10 0x55d1d8b36c8a8d54449fa1ea369ea631aec6fc2c4585898a67cbd560aba3cbd0fbdade6da168f)
(br 59 (k 6 14 0x1466aa234710d6f12f6a92f49d4748cbd9bd0f51aecdf1766dc2c1ec575ac8b2823e96a848aeab31cdba3ade30cc7218ab48d9e36e168f) (br 47 (k 5 11 0x3149d55916b59b74706ad569ba3b64314cd559b70b33c4bd0b6a92f48f26bb) (br 41 (k 5 13 0x8b52cdb42c8aa22b79b2a8a8e60ca393a1e25e93a1ebb5bf16a59b614b6fa4e9f36e169b) (br 29 (k 6 13 0x19e8b0cf93aac33c9d2c68e8aaa287adf7b52cdb1566dc2c6c9235be2a162379be57cbd0f1b28ea4eab36e8e1ab2f55c8a87e87a8d7636cc92ee169b) (br 23 (br 77 (br 133 (k 3 5 0x4f92e398cedf) (k 5 15 0xce258c637b0cab97a226fa1f7b5bd4b36c97a226a92f5bd5143ef6bb)) (k 4 8 0x2553a57a967b0675ae8ec1aacdb1570b)) (k 7 15 0x28cc70a3c9d16cf28e0cd2a4a32d5634728ed99389ca3b2f67aac28c62b568e0b1364c533d5651d1e5e87adf7b25f4b0c5a3adedb0a937d56679b70b14b3393e15ede31c58abcdf43c315aa1ab6691a8f37c3f97aac58b6e8e44451e5eabb5422b2f25f47544de918cd6ae7e87a8d7636c6f354bb0c94f8cea3b7e169b)))))))))
(br 167
(br 77
(br 133 (k 7 14 0x49eaf112647b12719d635f9564b93a6d9528f24655676475559f95d1925dc8433b1aaad2d2748cc1932afae3115f91d479552ecbda6a8ea3276929152d5574ee7e9ab542c71148662aba4aaa91155d259a85fa9b6354c4756398ac34b60e7e58e8edf) (br 138 (k 7 15 0x1933b24d47139554ae49866dee8e19cc920d474c9772f047decb6e0d5f9da7e2f6d599c4b20cc188d576f6b6a6abb12e57a9c506f691d1e5e1835da8f2f4fd23b092faba8c505214ece197a6a484426f72fa3947919399fb542f91e6365e4ed83afa82324d962a7e87a46a8c941866494f7b97a1e3072f43f16df) (br 108 (k 7 10 0x24293a8c5d923c18975385724ca74c893478b8ad37b2ed23a3cbc5db1a4c63a87a7248ea32518b2ed7b9792fa3a962ab831636352e7e14f8b4bd4752e471126aa6a72a98bca4ca797a8e52d1962e7edf) (k 7 15 0x4e4b8b551119292a226a925446a26f92f498992628caa287af6df538b8c4463b54dfb7b1443d231ab3ba8aec36cc925a5057dbd986599b6b129e5e5d97b2333b29d0f2f605e4bded4ec1a472f25e91a1ebb518649c25ca446d2a4b527660d5325aa0ded7d17dab97946bb24c3798e4cb15aa17197aec8ca825d98abbded238885f49d97dedbf47))))
(br 89
(br 133 (k 6 12 0xb929521555711a31d2ec474b95d546c915d5aaa2262a8c74b9495274d5476c9235052590c444867691a4a9fa6a8a96ad5) (br 165 (k 6 11 0x43d3ba8adec50a7554c9978752c42bd925ea1ea75bd46385aa92c548a9355bce24bd3b474b962952d9) (br 157 (k 7 14 0x1764e99e589b22c5414d62aa322a5dafd5948427cbba885dd445189f8d25559a3aca484bf3a8968eb0917690b862a152e12e562152579c28b2e58ad50c596aba25a506aae14e56d3155f8a9b32f18a4e66b25) (br 85 (k 5 12 0x3651d4d42c5aa88d1c848d91543b24f8d2f4b1a38d9b28e18a8d9457172f0d988a4a6a9bf3f) (br 189 (k 5 12 0x4bc1ab213d829d772d3523d943875f54197d1c70c556f5444d4f70f) (br 197 (k 5 11 0x27ec517a92a229ab65152aa48e3a64b3ca749d0f24a3651597a1ebb) (br 213 (k 6 11 0x26adf534d54941ed266792c8eb3f3f1b258c9d471aa9296251a4ea3a1e354672829a92a8890e7b28d25918b12fd394fec6bb) (k 7 15 0x454d922a455656792653cbc63d1ca8a8e6cc9ca0a3a455bf65c6ca4ca733e4693a8e8b06ad1cd95943568e9adae4e51e1e1554687e53dae5e4d64a146acd1d514fe22444b5c9d4743f46444384af8a9b32f2d74743f2622a87ad6d52a2a3c449ac9443daa92ecc3d93592e8e464e53f1156acbec6bb))))))))
(br 71 (br 65 (k 6 12 0x12f14e57c3d231461634733cc56a8c54d64a97cec669be4955e5fa2c6299a6c99e9294e33e5e314cf93aac6698e62b6c445466a95248dbf0b) (br 41 (k 6 15 0x4bb0c22292a72cf9394e87a2c2d5aa3559e6697e6c94e9294729c6aeed4629c953d87b4bd2561cec4eea2355258a90f6cd2c8888b6f9aa14e6fa2f765448b318df398f629d270b08d3356262a16db) (k 7 12 0x1ec9da8c5f99e53a968b28e5394797aac5898adb1be538f637d566dc2c45a469da164550b25e6a9bf473a9270ea979bf47c6891a774742ee24bd2742ec625e93b655133c5594e5f9266db770b8e8afa6a8cd1ccf11961a6257c55510d92748bddaa3279c8519b66a9bf47277153661e3b))) (br 65 (k 7 14 0x46a644ca1655e7f1111a93a224ed23242b8c448ed848d5361654a8c8ace48a99e85b54089548cd5193a4854b2385956df19f2f15145454d1c5c9770f518c54d49dc2e4a0e12a48d5da766d99ea34965e1b3231333f28f2f8892f48c3658a54ad687a8e8b262566328a95d5d55751521918bd4d68f0b27e97aadbea7) (br 59 (k 7 11 0xa337d63132385466fa9c4bd3213e9919e2231daa1270b22c18e4e97aed3b5190b1cc5b30c8b6f885c444c9472f217250a385b7d4e531323388aa1693aecc76a85c6230b534d94554633e5e1470b22dbe2471128c26b1551cbc8590f45b7d4f8b) (br 47 (k 6 10 0x1b65d8bb889118594c5d98e5ab54858a6df085c44992994b2ac1228b858e6536fa9c979be4452f49443d1655b7d4e3b10b88885aecc72d5aa42dbe4944ca17110c55450f45a1655b7d4f8b) (k 8 15 0x55b54294cd85952a34bc85b7c51d463da22384c59788b1ecab5ed0b6fa9ca3a221b6a33165e6f8bc2b9265888899c4b3559e28d7637e1628dd305dd1d5151c3d3f017c554751cbc67a8e5da171149445956a59a385b7d4e3b0ce2ed46979be19d632ec7628d2f1ec55b7c37e8e4ed0b648ea098a337d25879763b5391c8598a88925428a3444993165e1528b5ecab42cc56f92d1b2476165d9414852daaae2a317198a96a0a5a8518a8a9152d616d50d951932629aa8acbc22e46978932ae16df5fe2c9384997667a8e2228e5e1b25ca8e4a33c8b2c697a4cc336d3233d1542daa1165cc2dbe176a39b2a8ceca8c3c85c9422abb51cdb51cbc51a8e979766da171110b889ec378e6319263d9b685a646caa251827d9a5e94a43a2c731ec52a9a43a4e1622aa8a1e8b27f0bc5b7d4e53)))))))
(br 151 (k 7 15 0x1525a976cf236274a3d599e2654e3566b1462333ca7558531ad26599760ce59b0d3b49f2e11e59946cb9772715461922c52a71a2cb5f4ec1fc67619665599ac52a49dc9cbbc186b4ec4d546359271b2eeded90a95e8a931592265626aa6b15) (br 147 (k 6 11 0x8890a6ab14a8aec9f98330e36445355588ea366b535834e676215115db644852d4d56b4c55192a9a485aa292aacfe230b) (br 175 (k 5 9 0x135444364d51626ad448c91a9ac54d60c935921c5c6d253559f3b0a4c9561356770b) (k 7 15 0x13504d4a567a8c858d93155532a6935315aa92ced111359dd2c92945b2a6a24aa69ab3bb7a2b23152223193148ddb5b21bed9444d59a8889b2c55b535b29591256c9aa276d93558b1d1ab35446a24e55937cd54d62a232a4aa31d0be6fcc42adbe292a8c75554cac2a69ab7711d334a52e5bea6d8c344b58dac2a6cee173f)))))))))))
  · exact (br 155
(br 111
(k 6 11 0x2bd09246a6926aca6a88a445889329d1148d8c4d89d61a12578b3c54d94f6c6ad14db3ab290a7a88d1c2ad5ba295b5346ac469e2ad2198a1339)
(br 81
(br 156 (k 5 12 0xa3947454a73d86625b661ee2291dec88831e9f83a38af2fe475b15e5fa7eafa239b) (br 163 (k 4 6 0x6b95ec111e3793e57b542be5a6caa311) (br 107 (k 4 8 0x24a35c545f93ed92c4a74cca797ebb) (br 184 (k 5 9 0x1722be762f55d5653b536132513a4f86f2fd76d51b311) (k 7 15 0x244af44466edeaf86fa7a7e26d112e43e27d5f4fc489734f2797ebb22a9a9274242be8a96acb3b5653592925b08bb4cd0b14ab16a8bb29cd9a695136622384a6cfd5f24e39afc58a7cafdb94d56470a126f57cbf1629f2bf36c9)))))
(br 171 (k 7 15 0x2ecb4885a76d72eca0ab3639e8d73258dae98a4f62a56d3b66e6ac10b964885a148591629e76dbb0458972bb6b941182b14f71ab8c9442dae648939bc60c948b5e45cd05335d93f24e4da129f9bc8f54899a4abb63b5451706282bdafecaaf8bdc8e9a5eece90a7b390709873d495356098e4e86b9729ed3d634c45fc9db24f67311) (br 201 (br 71 (k 4 8 0xaca434758d7135525156ada8ea6a2f39) (br 61 (k 5 9 0xa7d6443d9c99a8e9ca4b2129e3f28f6f12a909bc21eb2af) (k 7 15 0xbb11535d334ed63a7a72bf0bb2a4de3557eb12162a563591aa2774f1764a9cc846aa2218a6bac65d31ab1d3d395f8c115222d82386de6f29e2ea72bf589355754d49511ac9615bc6f2fca7ade3797f2522e5fce642671a73857b608e14d6225ec5d9294159d2145d479c85c53eb2b39394956f9088baed0b18a4e976a7a72675f95959d5e2b060a22a6b24d758d472e8d758d47a79c256d212ae723f))) (k 7 15 0x304d54442d8d75c64aa6a229ccf4304912793e26d3b37ac4858c135539445255dafc92a226aeb42fe222ad0b4ed822546a9829f1aa56a2260afd762fd53832c292a23590bb6a9562ae4a9cc8424cb15693e35511b193d4468e39e9b12254aac8b9ca3c2437b2ac879c821d5e3793545d3ed52648f2b4aca7b4d0de4797157c944f52157a828bce74e7b)))))
(br 107
(br 106 (br 81 (k 6 11 0xfb3b1ec8b60a7425b3b1ec8b4c8e15295a22d52cf1250aa7d266764dac429a121ec9721c8d27adeaf887424a967a1e2357ebb) (br 61 (k 4 10 0x485829d022dc284a74bd2e49390aec87) (br 171 (k 6 10 0x21c3786e308fab121511242b909924c9fc5ace0de9721c8b24c993390b12ebb1fb0433cf22e90e26562a9) (k 7 15 0x4daec9710e58aa4af0d64397a5689724d623850288a125c86f29e9fa5c8722c9924d8226d0f4ec43e4d4d4e55225c9924c9b5791748d2709da797e6795ebbced634ff7667042a95762c5090dac14e92e2c46f5482b2fd5e15f450d65f962b9acf33018165a764716bb2a5670b858aec9727a5890ea91335167a5fabca76b)))) (br 136 (k 4 7 0xbe5799e2c4a35d8bb3d899b04d94b616b9) (br 92 (k 7 11 0x3854113d40b0aa4c74451548e9328527a90cd4505764e95e4748d4d5824c85793f3b1ec87aed46146bb1ed3b42f4636493146b133c43d46bb099d5d6b609330bc5c9428e6ca8b3b21ebb519824ed3339) (br 64 (k 7 14 0x454854d4277335e50f42d6351e6a4286cc3d47b287521cbd3862a10b654d63b6113babb2633d0f518f64d4332c479282aea42b8a1e8ed869e2761e53a3dd3f4e4fc9aa773213ec1274ad2644d5236793e87a8f1621ea7b04d92747b27e276769aa3aa32665867fa30f767b789da46a7a3aa32ee8b25) (k 7 15 0x2746c8f2489624c8a31ec8d215092653b251460ee3cac427dc2589b25fa8c854e89d92845a75324845190a4ca76c33913211b5717f6b116a30f83f0ac671ec53a8c7627685ac48d264a7b1eafb874e2c4e1cc893d5d9309f5897f6b176a3c584999c7b28edec106797e9d5185d8994ea8e4a19c5f932a31ed825715e22c7b6088b26e7273)))))
(br 185
(br 144
(k 6 12 0x10f1318aaba9c98bb5ac243d17a6b049994770aee48d17b1ab253d7758d595c94f42d0fa2a12314a3963a0cf51793b5445e9e61a8a84a66273415653393c9491a2e4da1edf)
(br 158
(br 162
(k 5 11 0xe124ac49be9cc8c3863b6b59470d7d59272caa12b5d1d0b)
(br 106
(k 5 10 0x1755ad4d163390bb54a16852b28e8e643a1658b042ecb142d82e113970a749c9334e5c315)
(br 183
(k 5 8 0x26b1d6350f51c9fd3484b7c2a2b92ad098e909cd91d49e1f25)
(br 99
(k 4 10 0x2c687a8e7b66c9b62c93a8eab42c849c2bb)
(br 85 (k 6 10 0xa3d5d254e44fd824588bb652e1ac954edf4a927e99af6df0c353e66b1a4fa70a937c7533d0b8e93f27f36b8ac78b) (br 197 (k 4 7 0x1111824c9462ee22b937c8f) (br 92 (br 133 (k 2 2 0x30511) (br 93 (k 2 3 0x1254e511) (br 77 (k 1 1 0x147) (br 181 (k 3 4 0x4749f5c547) (k 5 15 0x92a2214fbdab33351d1748dbe5192528f5615246ebf6a4e57158d0fd39ec444a33d92d9b))))) (k 3 5 0x2728ab850924b27))))))))
(br 172
(k 6 13 0xb1a1f572c3475aca3a1e33cc58ea4e23a64a1f3348e6ad553418b1d2c6665164693a9a8ba6aa0c94474ab56d4199ac6a394791a2edf282a6b02b4a8e49d4d51ea311)
(br 88
(br 179 (k 4 7 0x4c4b929ae158c98c5499a17452726aa8b25) (br 193 (k 5 8 0x14521e8bc953330c9c98288cc44e50fa289c9934145e4b2722aa6845a8e8ae1) (br 207 (k 5 9 0x4445c563a7c8c98c2d0f1c31722aad94f3f28b27) (k 7 15 0x1394cd25139a2adf312c2136dfa2b0c889aab928a45e4b2738427292d154a21ed92757258cc943d86709452a64f7524e24e8ba8f6b48cc326d0b1beaba79270b89b48d0b2ad1e53eec586625ca4e635155c5c3ad))))
(br 81
(br 179 (k 5 11 0x1b25d8d94d892c7523b7cfc53e46afc554715f4752357aeea791647583c5977333170f) (br 200 (k 5 9 0x4ce9ec5a4ebb10e93a2c1de4e539ac5da6c2ed15364cf29e7e878cf2764f75) (br 207 (k 6 11 0x133a789f93a1e4cc4b48e7ecbaec9f8d699a4ecb91ed907b22e9e47b3c365b39fa9c91a62b79839fabe9aa1f15) (br 214 (k 5 10 0x2674f5dd6f57c4eac2544d92745da9d355ccfd0f23b2722b47) (br 221 (br 71 (k 1 1 0x9b) (br 83 (k 2 2 0x2ed7b) (k 5 15 0x13f4cd4702b49db323ab8c8d475db5660f16bd92751ed64d98345d3c9fa66a385dc7))) (k 6 13 0x2469cd3c6369f6f0bba7d7c5db1635936adcfd0f2be8799e43d3b270cf4cc3793e87aec23d9e8b938338ee37aec6bc5845c9ca7bb84e5236ce7eafaed0f09f43c771bd772722d0e399272ed3783))))))
(k 6 14 0x88a4a9cc8d171b2b7a2a67cfcb79354762e879314767e21247d84c72756b3551137e6645d1d4464e2ae6fa233311137e66abc3d174fc4ea226ac8ece2a2a6a931d43d4751499cfc60a233149f0695))))))
(br 179
(br 81
(br 135 (k 5 8 0x60d5b222c1d1c515474fd3185d3c2e4a585ab60de4bc59113995f33) (br 145 (k 6 13 0x49453c7511147b7a3c2661252895294d17095e29515d394fccb16b7a744e89cced1142d9e19e4dce576c71363994d4f54a4e4ad7088aa67472b4c933d5e4f4a92eccf8eb544e94e4795eb9) (br 153 (k 7 13 0x6f33c8f37c294b925ddc2e5aaab8bdc24a52e64a28a63b3cbf9c8916fcec23b2537d570d58ea2b399d93b0debb22f0615a6494ad517252c949db07578593b4e4dfa38a3c2c5b22d8b88d3c14b25504df446e232511c686b364a733e3a22aa2ced119c9cc2b5aa0fa489327b22d9e3595d277470f63aab53a1ac7b22d4eaf) (k 7 15 0x17d6393a324b923c2bcb964e3484ac296acb711458495f1d928bb3251d6a8bb324b908f2feae96c74af609be0df5e6df4d1bf455868e15767a8eaf9be274bf57d145159e5d9b2c72e44e962ad8cf2c68e33d4a64976d50c98a9b3a72626ca8e96d86733b28a33daa0e16aa9e60daca3d351122b619688aab73b322399ab1d4464a2e545988ad8a3df676d51ccbea76b9586733f))))
(br 111
(k 7 11 0x19f1d2b4b5936cdce56356c56ac612c818ea721625fce51db5ab33b272535454e5619dd1c9d8a2dad3ba38af56855a773d27655a549dafe3b33183476d6475395667615f6b62caccee66af86aab6b6b1c5c51d33bdab70f)
(br 71
(k 7 14 0x60eae4b95f6b57d6356c33d5a3144264a60b64cf8e957586c633c6794e37c542be8a63d6e733b171295599d8366771d5c69f0b22a8590b639394e8ad5491524ca757c8c8886aa233d13c5495ebf0c529d8288a563a49511b88a2dad5b2ac9d956bf2c5219cccc9d860dbcab5f56151593a693b5049da7b4d6a8b0a66afb58b14f67288d1c4c52d64e16b1af6ad8d544561a397b2225164b0b56e670f)
(br 61
(br 144 (k 5 9 0x192cd917b893b45ec6534b95ae8e87b54879152473d535896ace49da1699a1f25) (br 74 (k 4 6 0xd52646a93aafa1ec11b311) (br 67 (k 4 8 0x364a7a78a75799f3b45d23) (k 7 15 0x9db54a2a77254446393a2669da47756a94745d239c82f95b879e64a5f4d58893b1776f43eae354ab24aabd16d64ed6b55cadaaf0f1984087ea3b551120843cf325247394455727cf48884ea1ea2abcd92aec72ee7a6b))))
(br 31 (br 201 (k 5 9 0x16b5355944447545b5ccca293a5caaf0b2aea7c5c85c3ca2a4347) (br 171 (br 99 (k 3 5 0x13b2ed0b4cccf) (k 6 15 0x172d52b425daa56aa511192878b9275618895ad908727521254d5586764866621ca79f923278d53784e9bede5fa1ec1)) (k 6 11 0xa3a3ac12a5213651113260a22ccb169d15a51d4f2fd8254aac2ed0b3650e58a42b92724fd4f2664b45))) (k 7 15 0x372ec6ca725dcfc5d87c9fb0e859762f17f2345d5b51c4397e8ba8f5f0d95167e8ba8f4f0b96aa224cb3ca3abc2edaab0a8a21d723649e2b49910ed567b1e5a4cfb790b878b92146a95aa94445fa1e2e49d586222755ad931c5757))))))
(br 197
(br 95 (k 6 14 0x2744eb1cab2c2a698e558c718aa88e643d863a938bb244734561257b042bca5425276dd9256b36b8ac63063ad51aa1b296c749d5c69f1122a24c4eb0d092bd5ab1a3adf) (br 167 (br 177 (k 4 8 0x37c9a86aa2c9b91a2e934849ea4e8ba42bb) (br 135 (k 5 10 0x28d931aa3654592a230b06cc956144616ad8acd867733135123114ed4660d3babaecdf) (k 8 15 0x204b9326a689dc86d6abb54851aaa6a8ca09aa58c9430ce1ba90e244e130d62354e15367aad1452e4c77152d565462545d56487216a322ab16a932364932c55a354c7608b988b2445464c849fa430992823e433b4d4a8ad33f2c29accdaa48c33d3e56cec55ccdbe274d988dc46c90aa2952304c72ecdf314cf4a8cf0df5c8bb639aaa2cf4f21d4cf0c1445b254a8b3d4385c9aa9eb04bd2662e5458585d64a6fdbca92b8889beb92f4ead91064f499b54c7378c7278d54faec48a12548a96ab3d4642ccf316b31d))) (k 7 14 0x91a4ea327e8aa2ebbade45eb36b10b4ee7eb7a2e87e4cb1a1edf24ebbabf8324e9193f48d2721eea1beb958c91c9cc3385624951153463af75723b6b37e7baf146c98af99ed5b5aae49e2255dbf971253567ecbaee93927af8609b243a7c6f1aacfb5892cfd2757f2612788a4b3f5dc4967e27a4f5f5189da8e1e2b31757d6343dbe770df8b8cf93abe24eafcf4a35663a4cee2b1a1e8f)))
(br 203
(br 95
(k 6 11 0x2668b969abc748e97664c9c8ac24af276bb863cee9e93a468bce4848a32ed4a8e8c5277152ed5ed52f6858d5adc4491a2edf)
(br 167
(br 111 (k 5 9 0x1594d54151c87a835b18684c8d6b1474764657a2cab) (br 136 (k 5 9 0x2b2b093a45daa63aecb592343d46ac9ecab28e879b2b4abb0b) (br 156 (k 6 11 0x96ac33b50487cd42ecab5ae8ea0a768bac49da3a8ba1cb5a828b94745677212fa87abe9986adae2f3d) (br 106 (br 181 (k 5 9 0x27ab1b52b893ba3c8490ab2589b464ac6a3ab24927691a4ea3) (k 7 15 0x96a2b21246b1902da95a2bcc747dd4b13765d4b15692fb12e287a8e5efa614aad25f62a33564ceb6859754767655e9c5ed0b5192d90ab39d2c647676474bb51ef6ad95793276ad95685e24b8ac687a4e515095663b57)) (k 6 12 0x58d0f5652127a58a435726aa321eb1a3ba767422b61ac90f58a43932429ee2487ac642cbb3663b7524e476c36b)))))
(br 111 (k 3 5 0xa3a2ec358caf) (br 136 (k 5 11 0x4f42bab95791e61a46aba4f7d23a96d842b2af49e66a0a2ed5) (k 6 15 0x939476f63d5f2bd0f2b210fe2b068acec8ec9d23ba98ad5064ced414748742d175dd2351d276adac4ed27b7b1e67a1f5712393a1eaf92763d5f43d624ecc343d2748d1dba93348e7b39)))))
(br 209
(br 95
(br 173 (k 6 15 0x6357158c8e9095d51d60d59d384ee9cdf168c321caf0f8872bc76325634e493611be619394e95c93dbc93a3a849825ad5e2bd466fb54299333386ca9f3b4cd0b519bec7) (k 6 12 0x13abb26d7b09d9997667b4f3b19e732f76f09628cb15d9164db549db1c9da668baac305aa424a54e9570b))
(br 167 (br 106 (br 98 (k 6 12 0x7096b37cf2545111295743c8231d0f1989f3d272b1b4e4ef26384b933caf17233176d6174cf43c3f13eae6fc84579c2951beb1) (br 206 (k 6 13 0x2a28aaed0b21e9d13254b3ca3a1667e44a3ae264ac687c84499748796343e42792a2b292685a1c51ea251d3b5914727cad5c5c2b1a1e52972b1) (br 233 (k 5 9 0xa3dec3de7c67a1cbd95633e7757306bb983ade9c9ea4258b7c177831eeb626ef6a321e60d470b) (k 6 15 0x10b10f4ed768aa1651d9e2ed0b33f22a32766792685a1c2aea6aa5394445c95ec138576384c14e9475c59e859398acf42e2a37094a87a4e6f972b128e8aa668599f21)))) (br 99 (k 6 11 0x147474bb0c5dd8a62771d58d39ab9112adbf3d2224ed826fa5429ab24999e8717656e664da1e33cd99da8d21) (br 85 (k 5 8 0x2fab7cf4b14845be7a58e4230d62c12a42c67699ab24aa42df) (k 7 15 0x186ac90e90962c11414754743d8267a8c609529914654ab461a124da3adf4443049955cdf588cf2ecc11452d519114e5bb5acdf28e7a5c547aca429d0cfb589d9d9367314758d0f608bb314b1a1287b053a6f89b39dbc45e229c9254f4a9519be264df24d62ac9255d4519be4cac55914742d639ac86c223ac1ccd4742c99a46b1b56bda173d1bf211be85ac73256428d598ea1f2513e67a1f5737edeb9)))) (k 8 15 0x16b1ecdf2d63d9bf5913c5acdface7c679b2a321c518c3339beb117db59bed3e0cd398e37c9ab549d31c93a8eea222b59bf7d20419e3b51ad66fb324ed63d3b54a69beabad76f1bec79e8beb4f3b58d275bd63af24a4f9829c99e879be1be4cae4a3a668aa166ca8c6fd66c237d4db78b5cf46fac4a34e89da8cb58f64e92751d469f1bccf43c9da1287a46df6a8df639dc519625657bb0911beade28d3a5de16a7)))
(br 95
(br 215 (k 7 12 0x3051137c93a7493e644e9bf6f09d92a722b5396fd14859634764e5c49f4762e8f15eb194a4fd1742e122be3a28c9dd5cbd93b5499b1c55a464cccf9da16274c72766ab3c4324d0b2593b48c9ca3b3310cce42c9d28ca526d3e1829d5bd450aa4098258b548ba66c75d9351575d9bf2349ec74f) (br 221 (k 7 12 0x2ae514d531eef231bfab99f3b42d335bc6a98e4eac64ef3eb7c9c424af49ec2a286f9478927685e7c60a04ad6acfc4ecab42d5a354c7649330eb0b24ccf8e8cf24d154ce72274a34f91114a56962d551457a7499b1d7649d1548ec74f) (br 227 (k 7 13 0x2733b42c889119cac68ec9c6fc5c6aa8a4e8a34f8d59ccfc9d93b48d634ccacd6d7b42cce4cd235ec9999f3b23a45c2d1e304af24a88b64cf2da2754548aec4e9ab0bb58c92ed1115f7126739176679b31d518ab5ed3b4cdbf4f) (br 173 (br 106 (k 4 6 0x11d15e994448aa1662b2449d76b12125055ec1) (k 7 15 0x13349d631466c86ca1d82888912b5be49d3919e62ced231862d8573342d1e23a57b0525444df1688730caf1d8c958d392489db051137cc32728f2bd84589279c93e8eac637d03452222a4c15d9094ec84dbee2306c6515119ca744ed3345c62d3d2792885c74c958d8249d239c9bec7)) (k 7 13 0x16b145356d73f58c5d99e1ab6b9ec5c1aabbb5c8c9b15247726ab9be5be4e26b3fb1a2eab23b3312d3663a9c89d354c75d9393559e60dd35bd7772d8726b5f6fdab99cec22abca8d6b55c9ca3cdf9dac627b4193dec9da4647852a8e66bd9251ab1d31531296d70b)))))
(br 215
(br 173 (br 158 (k 7 14 0x28e9cd3d6330d2734e8bb36549a72492523aa8c44df1d89328f9b45ca9328c1264a32b5114089f28eb947df4475274264a54509a69bf6f1634ed272bce16091d43cb1a4e9db06a24e90f5352751d239c9473856349d3b5be5a2bce18ab545463ab8ac6495769ca8e879bec721e8eaae9da8eb590f92a724e5bf45) (k 8 15 0x4b53f27496a6ad55351137c9daf685a1e1aa63b3c67a74d913c67a3d0f93abe1764ea16d55167e23a57cfc4d69f3314f2be669cc8ca2a7e9993b27baa8cb1a769394a7093937e8a294e149daa21edf2651135572354df5aede49491ae563176e130d27ba84d64693a677d14d4da4e85cec679be539274cd1e8b43c48d727098693dd7762eacaaeeb6ae4c317b47adf273875a43c516768790fbaa3c619723b21e93dbf3e3852724e439869d8934da168f10f51ad63b22e93e9f06b1)) (br 144 (br 111 (k 3 4 0x585234e50f) (k 6 15 0x16b09ad353955e7691ac62ded3ced23b5956bda6643e16d529a426c255a722c6e149d096a8d55057263b049ca4e99a1f25)) (br 158 (k 6 14 0x4e54d4951127ea3ddaaebb125ddc8d331718b8a36aa8a51646a3daca0a9aaf9252bf112ad3599a1eb5dec51aaeb5b4e5ed23cca8b0b135aba9b3b) (br 88 (k 7 13 0x1beab2e29acec5467699a4f7b2e29cac6a3dac5c9c30b15d4d5725292d4e5c25ad8693f5c45d47b5af6859359df2449d76bd9835ee66859354b677bb306999b329b839d9564cd27bd947b5a17ad1825493b2e37b5193b5ef26384b930ed658eae6fe7c4cd76bd917b5a1775) (br 67 (k 4 7 0x10b5ed2710fc1ad633e76bd93543d3b5ee16a3) (k 7 15 0xddaec99a4ea6a837b42d6b06fd353dded0b99a4626b1d4b539b594d13349ef71d14d9da4e91e349da4f3922b4743c4ee73711768aa6685cfcbd9175dc1885ccd235acb7b96afad685927bda7eb8abb83c8a8c42e3ab185dccd274fd714e50f13f9db96d59164d93fb594d44527bd90f85e0d4679))))))
(br 221
(br 167
(br 144
(k 6 15 0x4ec4793a55a72655595057263b0429b2748d3b505354b68e27691b15799ea164d52d998b1a72e151561176af8ab544cd9245ee29ca1f251474e56169e7699a46df)
(br 158
(br 98 (k 5 8 0x4c45cb04aba9a9cb8511262272b95e5827093988974b1) (br 152 (k 4 4 0x2e49db1cab971a6dbd45) (br 188 (k 4 5 0x276d526ac7df4a6dbc9c9bf45) (br 157 (k 1 1 0x157) (br 85 (k 0 0 0x0) (br 133 (k 4 9 0x5a572399c2c12751542545) (k 5 15 0x11749c5970633b2a51a5abb1ecc36cd23247632b661a47ab123adccc87a677b)))))))
(br 172
(k 6 14 0x8ab545d21cb123a275aaa36246adad5d10f33d698aa3aaed5c8494760d348aaba8ea1ea3b7c57535b8a1e8ec9511)
(br 88
(k 7 14 0x17d2e4b88b9d0a9299aecad9768b11e4f9be9b2ac99c2c96cec6aa4a8892d45546444ad6c89b6f8e11ccc3609537513a55ade4e572384b96aeb49c97b4cd235dac687e7c52986355724edc21bf455bc70a1ed5bc9455be6237d113058b91)
(br 67
(k 6 11 0xd94544593f48d0f5d94e4ed23679235ed3b43e1621f835bd935ee2a27d0f2ed235ad935ef3e33c9ca76d94c722a3)
(br 60 (k 6 11 0x11543c67c7433e3a5689d4f86f33d764cd159c8889173348d3ba38bb4561e27cbb4e50fcf94733ca3a750b454c1ae2bcb646ccc722a3) (br 81 (br 200 (k 4 7 0x13351d6545492916d90bb6aa8abeadf7919f31) (br 207 (k 5 10 0x4ed7b49d3348d0b246bb2dec9f4c2d97b5da7d0f) (br 214 (k 5 9 0x10b274d95954715f152f62cb615f7077930699a1691f4c63a2b31) (br 152 (k 4 6 0xb960a230b33c63972bb) (br 233 (k 4 9 0x1119fa8e3da1f8342d3313fc1a66d5aef23) (k 6 15 0x43d3f45706d5aec8b26d0b22aa3c8c445476ac8bc1ccc5070793115a4b96b8a6b3b14799dec9fae2ae88b64d3b43eeb79)))))) (k 4 7 0x364c92ec93a7e6ca2b6343c8599f1d))))))))
(br 83 (k 5 11 0x13f43d7d5156f1724895edf19f274af9fa8ebba662b22e0f2677b276bba8b0b) (br 71 (k 6 15 0x16d0b02be7da76fb7e5799e85b0f3b4cc6faba99c3c8799ec7c5c354df3067699dbc8793b22d9e579595aedf27) (k 4 7 0x12745d77102a398698d6449511ac962c524f83))))
(br 227
(br 173 (k 8 15 0x4793ac15ac96a6ad5444df147274d993a1691aee4c6764ecdf4d8a7a933b21688cfc88ccc88a664ec9eeaa3182385aa88ad66f90b5351149c3664e91a16bba764de0d46790455470f11151cfd17baa1c9fa2e99a4e27a764fd794c6da53a2a13bc9b4eb5d3d8f57c51c3cdfc18d52e4455469d23c6aac2b7dacdfd6893a1e8f2049d222ccae41670660a1e6fb556fcfac48e8325474758393b084e962c4b5546336b8a3ad5b58c724e96a6ad5a697118b1d66d0f928a6a44a358d4743dbe5862359) (br 144 (k 6 10 0x26a42e9a559729c98ec110b5ae6a2be2a45e5a2d74742e9ad53264e51e519714e6d7251474e5a79da464ee1edf) (br 172 (k 5 9 0x29a92cecb0a9a88a4a6f8df62dec5ed470b31ab8a3b6b) (br 88 (k 7 15 0x5d936bd89ae4e7660d3b44616672f6859528f1b245d8f5c7076b14a355724e5c2516f2e9a62a31865c936df306b1b1e4951551891364a3b588b26dbfd711751d35b593655a66bd9254d6764951185f249db56b7b0e4951551983d39be5f4d5b5eb4364c11bed6216c12a51e272e1295793259974d31518c32e49b6fe7c455519d96b58e7e93935446668ba1775) (br 67 (k 4 6 0xd5151456764ee165bef6a3) (br 60 (k 5 8 0x10b2ed6b58c6ca168aa664cd0f42ca4b0e98cef064eca3a237b5ad0b4c722a3) (br 81 (k 7 15 0x524d94fd0b43d274cc4cc9bbdad6506164e54d4b5154948ad2677832169fa47d3332aecc44fe76b589da4e99b0f9d5e6f7d7133bd97b4ed6ba497bae9339ff244ce164fe764ed2751ef6b5eb4c9af664e665ed3b09b61cde1bd9ebb42c5da169f2bb0f4c5d3c1e7c85a662fb2513a85b5515c1a6391) (k 4 7 0x5da16c15aca8a16d52c71121edf))))))))
(br 167
(br 144
(k 7 14 0x18693a1258d1e5853a55a725c98ec1276bdaae9c83523c952c42c8ced64d52d2c74562499d5c4ed45a3a174dce93d216bdd35574e76a5d5454b515b094742d155442bd52649825cb172227aa2b8496a94b5946af426f2d51274cd924ed17b8a7287c94a3848dbca6d1cc75853969e7651e4629c9360e1edf)
(br 158
(br 98 (br 188 (k 3 6 0x1c2d537d112c4c1) (k 7 15 0x364a94e45adaaa697b9ca4a6f9e470a222516b6aa4a6fa22331aa88853609be412164f182952c4abb4e6f8df2089e58f4c608c137cf22df9feb8df4e511128795acdf208df19939444df279392e9635b)) (br 152 (k 5 9 0xcfad36b42d8f09b6fa9b6f0dfad9569db1c6fa229cae545) (br 188 (k 5 7 0x23a70a76d52d69ddf4356d6a6aaf6f272ab9bf45) (k 6 15 0x4f5c94645eae3574e5450f6396372dbf29b8fbe947a28df55d17b7d6cab21e4454563e677b1115c956275156aa8b0b2aed3cec4e54d22f57ad956bd94d4461655e776d))))
(br 172
(k 6 13 0x12d5053543d714745ee2a8e91d96d846a5355c51d6adacb5af7570b16a98b4d28e87a3adf2c3110b122b3b4d6e287a3b25)
(br 88
(br 200 (k 5 10 0x2d2d528aa529c6aae49db0c60b84a2ade294e143dab7928ab7cc426dbe888a3b8582c5) (br 207 (k 5 9 0x51dc293986c11aa60aec6a982a92468586aae4e1ce927386f2514b998a8c2ad7298936df) (br 214 (k 5 9 0xb6c9cc3384b0a74b8a8eab1c36f1c293b549293a9aa5ab9) (br 228 (k 5 7 0x1c261a74ab18648ada28dc36124a6fd1492a224c9beb9) (br 235 (k 5 11 0xc19bf72cb8a929aece764ed474cef6b5e74357075b356c38a497ac7ae32553707a92c2be9ab79) (k 6 15 0x1724db7c55d6b43daa92a22bb304a90b95d952871339c931b8a1ea308bdad4743d332ad7b26692a1f0b25b3bce9894c53bad89c9bf45272c797ab8c94a298715d49274ceda14a70b56f383))))))
(br 67
(k 7 13 0xc1444d50e9af261ad85dd6cea2475b5aeca4fd4148d3b5eea228abb5393f4edb24ed0f48e2a5c426323c1a76bdc7449706adc3e1628ab7de49fa1e9191d9dd45150b95dc2c5ca9c92a729db64a2cc722a3)
(br 60 (k 7 15 0x11543c67c7460d23adaf660e1609f3e8e65293783bc93928ba9988a3b56e5a6ab8cec60e7693deca3daf3a23c9d183bc935d48a3b3c9d2ef3ad51aa5eae7ae19e6cc7499a2b3951f9224e9fe0d236ad0b1aa63afab7de430e96e0e764ed27bd947b5e745ccc75a30691d6d7b42c3994a4daeb790c7d4cc45ee66a3a2a6ce773e4cd6551ca3d45152e2d91aaa2aeb7918ea2cc722a3) (br 81 (br 200 (k 5 12 0x1254e50f4cc515774713b0b13b1516f9d91685b3c42f06d92eaa718ea28cf42daab7de4b7a8b31) (br 207 (k 6 14 0x4ff075b5ed0b147454a79d899a9aa0a7f834d53b6ce1642ca751ed6266859b28ae0ef79d2d685ab631f533123a849aa7088b4b54a399361763a9b31d28a99ce58d43eeb79) (br 214 (k 6 11 0x15b5ed0b30625a46d9a17a916554547456764ed27bd9234d5335ee161b31d51ed79d2d6bdac222ac75843eb57077917331) (br 228 (k 6 9 0x9fd6d7b0fab0b6a54c2c85a765ae929aaba49d8770ef79d332aea6b31139a293a5450f4ed8ebeadf79) (br 235 (k 6 15 0x85a8e6adbf72c5c56152707b39d9ab9997147547b58a8d857d5bd8770ef621f7553e74d5a67d337ed5d6c6a93abeadf7913a4d5aa74d73a9) (k 7 13 0x56d7b3070b1712e3354feb64cef660e17a92d65bd33bd925506166cdab6fda79d93b2177b4fcba454d93329f8d99ac755d266bddc4d0a478d25b3943eeb9d332456e2aea6a31f53312caa2a2a6a90f4fd5d4a84aa94e126c122e90f21f99276a2a4f7b326c1b0f3f576eb79)))))) (k 5 10 0x324e111db0ad6a698e4eb042a5764ea16678e162b544e9b31123adf))))))))
(br 83 (k 6 12 0x1171724ecfd0f27e87df443e4b45182b195f6f12257b7c514af58e7e8baee998ac63e8e15aeeb7a2e0f24699dec9daef0b) (br 35 (k 7 12 0x19e8799c3f21c43dac7b13b30ed73d0874f89e4d8de4ce1ea32de4da1ecf93baf986df2aea38a3a1f3dcf84d9c261cf70622c7b42c6630caf278c32bd2a09122e7661936df304a95890e26c872bd468f) (k 8 15 0x304d54456b37c354992a4c1338c3b589b30dbeb119e2998e3da1c2799e4ec37adab7c9cc3b58cf3da1e30dbf3d24e4ed0b51ebe278bb4ec9da6c8ea77279f93b4ce1e26dbea30cf9390e4da2a87a162bf3b19eb7c9c4db0cb7d8c93eb49994793a1eb7e7d624750f58c6198293952b121c8791d43e4ea3ba8af58c8749c57a2c5b125afcec274862b9269b2770b24e85cc4708af37cc34a8e1128c337c6627911384ba58b167a58d471270faca3c1fa1e6783f1bccfb58cf64d0f3d899c3ca39254c6773f51891ac4849733d28dbe1aa92a735f60c579ec9d96c12358b44c71d4bd45546439b29b15f51e7691c2d1e2f)))))))))))))))
  · exact (br 107
(br 81
(br 108
(br 141 (k 6 13 0x2e4a3a9a88ae65266e60d6f2ef1659d73178c32e4ff3f26a9ddfc23487b7a3cc5a92d1afe22eae2a64e34749a3b3c4950964a226191abf) (br 136 (k 4 9 0x2a681038ae56140a6ebb1029b18b9ba2c7b) (k 7 15 0x2c48b9d8a4acb3b6493ba692109d408a3812674f9a84d976a8c9c5da9e4dcfd3708127eea204a74e9159fcec8b17645af7d313d4e9169ff16828ec9448d3b8a91a649754853d9a8c913749c1cced0264d045c9233592892ae63a1cc8fa6b04276763d82894a9d23d164da6e4dd7739)))
(br 138
(br 146 (k 6 10 0x9dabf715f4b8c24c11499db0284d9453d3b6095a58b541629d514d59da1f5903e985626690a5684e95a81165214895f6a59515b81244cd5658341) (k 8 15 0x8b17e8793e45a744fd334ee2c1766dcfe6a60ce1a393353d3f51e8361276504e1b0cdc574c3649525744799ec358867b0dc228ec95253d4c56584860ebaa4ac33f5ed6b5bd3b08154906a4d5d47a0c6caf8c9b891b51676514c9a09451756146e6a21d5f4ec8dcd51a11ac1325c3390dbbaac22eccfb59c215b81514e11c2a2d3cc228290adaacb24cf3044395ee145851c8b1ac9e47899cd5214e61ec133cbf2bc5d99e8dad6a7ac4fa4dd1b0ea679c3235955f5645d9c267d1e12d5))
(br 103
(k 7 14 0x242819d8c3458f65dc944ec8b5cd3a5d8e739266928fa848bb549323d9165797ed51ab111bb1166b24a9da9a9aa238b68c9adcc30e7691dfeae6bd6f5dc9aa477fa98bfd4488cf67e22c57933bb14ea0a124c902459acbfe8e8f1b)
(br 153
(br 109 (k 6 13 0x141afae24cac4bb2de44977371250fee247535575473a83fa9d324953959e77bb1762ef7653ace2309aa3aa39d53b264235c8c1b79aa5066fa32d6888af8a2b8ac6724c94f73) (br 69 (k 5 7 0x204d51826197f8b1aa4c99a27c8f608649833b0eb355fa74a7) (br 157 (k 7 15 0x19b2530464b542b48d1dc8f1d9069d1aa2b4c34e86c2b12e20506d193a4b1654d45167e57ac64a3249d6a8af27cbf43e726b1aab58d5476ae4b64a751aa9ca249fadeaf88d5f93987aec9294f43e72a7) (k 7 10 0xd523c64a7c812e270939a0a8e3866a9d16f4fee21d6be4fcaf4c9c24fd57264e1c5a4c4c8eab99c2a72221ab4f2fd0f3187e5bc24d82bf1fd0f3a8b9a9f7b13a276e76baf8d513d6f57c7f2228ec3dc2bb))))
(br 158 (k 7 15 0x11661932c14246194a57b843693eb90cd1e49d5152d92a720f3214e5aa2bd25608cd4c8409e4c127586b10db58a4c515624c9522831b4ec88b6c812a5722c49d6193b46c8dcd49da365527645a372560a9c13ac39f83e92a12a093f4eebe4dd6724a84cfd9717ade3569e29f2511aa713ac34249fdbc7f2795330d3b29ca98785cc94a94257ebb) (br 93 (k 6 13 0x514bf5749f8bf5ad3f46e82a6a4610eb98ec9427911878fec3222a71278ec245394d18653dfcfe1febeb7a9e4fc9f47) (br 95 (k 0 0 0x0) (br 88 (k 7 15 0x48d414ec92a8aa72728d89ba9f3b9a94f3a8c3529ab4724c4d5259da1e2be3797139a29aa92e344e68a325aa2469b46e4b8324aa294a0eaa71f499a3887a449d619826ade45068e4d5455393292dbc969224e8db355354944caa292c6d8215e3fa1ea74959213d5f2747f43d8765) (k 4 9 0x1929ac6d5753511222cd29ec315e9aa7ec1)))))))))
(br 141
(br 87 (k 7 12 0xbf1673862a2c4dba3a7a679473149d33d3d24d144c972549113549b265625f8bb2c5156d9fc93a7e3368e2cf47a98a74967622d259a899889b44793214abb1325dac447c55b64557e911414d66e18270d74a2d0509a399f21) (br 102 (k 5 10 0x20cbb1cc8b0bb22cde17dbc4c8f69fa6cbf8f615886399160c6b12a4ad4da3c458a55dafccf) (k 8 15 0x2c4b921d1e9f90aa722ccf0fe9da8284a16132cf42d1639afc8482f4c52da3c5f10a7f4fd4e23d272773f4bb6c5e9622657e0bfbca658a9b08d295522948d5c9c21533d1e4b7a82b121245afc54962db568db2fca2a434142458a13256a89155e2213b6f33cf6bb043aec8b26ede9f8a95f85294e4eb0c4e952679865fa2c6297e834793d2fcb1888e21119eaeccf23c2351145afcb11929b5696f23c8733cf6d91b66194e1324b9873d14e61ac461b6e7e27abb484495763983eb136c274a929d762f10643a3ede1835353abb2e46d91ead212a92657ec1)))
(br 106
(br 96 (br 93 (k 5 15 0xe122c6dab8eec9afeb587e1592121cf69d2e436d2eaf10f4593a468ee579269095743962a9) (k 6 11 0x13b27c588992a447ac53edb109549b70b1ec315524ea2c299723d93e93099b6d3b22d3e4c90b22d3a5cafc8a893628db20c4f8fa4cced62af)) (br 93 (br 61 (k 4 12 0x84a748b2f642439264b95e56b841e54ab9) (br 171 (k 5 12 0x13d21c9b2b428b251847d51d333697ab144443a423ca6645aa442952b9) (k 8 15 0x12553d0b45d3b4cc5fc8cafb3c53d6357e769713353e76859219b9879186dcce7e8b84e55288a12db0e1499364bac443d2e4dc84bf2984d93ab1445090b129aa449ae45653d174fc5895e569214b91a4d94c7f9301bac50f484bf36cde3088d26c9d8b8e1445168485eac5114264a13685c5d0916246a2284c947f7f24e85a2e20d8b99a4662e7e49ee61b545a7854cf41027f1bd524995a57a2284b6c4b926b12fca610eac9b6a938449ac4576b))) (k 7 14 0x6d9174db14ad13b45d36b116243b24932e40ef2121d16cf0996d97e458c92e4a9628c93862a1325494a4993edb20c4ccec3c95236a6d622c59eaf27a22e4220d624d9b626490a130b21c930bd9099243a2c3391edb26d52970f64d8cf22d529d)))
(br 136 (k 8 15 0x2fc9b136a72bc538a56284fa6c8336d62116cd2fcc530db24b8bf264c325c4b986b129d822fcc557a3c23d9a4b9b36109f589925697e13e43986b12b4a76088b092a3e66db5790b6ccdc15e932653e3b8a724cf61fc6d2149125cd9859864cc99a9c4f986c113799abdb6b914a3d814cc64692236ab44389e619b6a725c48ac4a55caec2166297653ae46297749e4a9ad4c2786ab6975a4a6b37608479264b93e4dcf45d936b113e4dafdb281) (br 96 (br 166 (k 7 14 0x2169e9b36b0fd5722e93a4655d27b7ace45d5f55d2349d064ec5492e5794e8310bb7df46c8ee9eb990b24d5f55d2349f164d52330c9336ea68f11aa09c2649322ec9323d625388b1ec934f8c554a7417649b48c32eeae5454749d222edb337) (br 156 (k 6 12 0xdb0f645890aa6831ec8b9d9156da3cbb186458e1505762c4bf48676162bb4eea69d31228a824c9c2b91412f5764588bac4c9505b737) (br 146 (k 7 13 0x1866dced2326e9193d30e2e9d8c32889da9c5a67691a2eb14089dac51b592468b93d9d917acaf491a7e8b8aca2a8127676c924699a7e0b15667a85d5cafccd3f9d8aec2caeab33d715654ce9f35151456ae455224ed4f49e4227f3b2fd276c9274ff8a4fd5155ca8c871b4108d27c9727aac99aa72bc995c9355253b506c31d) (br 181 (k 6 12 0x1675cd4f4fd479ea4693a742b2a7424994f952b926b5321621f653163aae8aeccd6551cd99a92351d412762b61) (k 8 15 0x53d5f43cbf2bc27cbf418a3cd45ea14c521f156d91d36cc39d8c32f4e1265168f19a6da421b33b507767b05e9732db2885af4e15062b9313b51e7a8e89fa773d2baa0dbcaf9214f56953e773351c9dc2e6a165a0cf45cb4b1d428908bae1594b114f9dabf3517299c758a26e8d12c5893b9b8ac8f73b51edf3d8ad5c42d5d5a56f4fd479aaca9694748d3f3862a51e3a29e61ced8b26a49c2c709625eaeeaf7f0a7a828ba6f0b5bd654ce6a38541aeaa229e91a66afa7f35564e15062a5463a1025496270d04a093b506de9989dd3d414ce17352169aa835d11a4ece157efe57ce15be7b152c227ca95cc76af75))))) (br 146 (k 8 15 0x1854e56a64c912629db6b916b55ce65c93a0c68aa6c834ecdb478478da9b338e236d5ab10db5c94a6489d4c8db11f3b11e9b20d62af0a52e6ae26c7e1070b13b3b30c618f26697e8b13a5297a9b47921334204b94fafcb1298a72e42f51e48a94b12e847a94cd2fc4d93a49ac4b9338bd2e49d2c4e226ab9324bd3d89b56b6410aa523466c75355c890af54d474ad1c5b228ab94dc9d205621098ea6ab9364f6bb) (k 7 15 0xbd2fcb133c1cdb6b58cf45a76a92746c95229252a6a36aec5da763db645eaa5722a4d91869d9b6b9a98b936e6e26cd917eaf4784d986b12653a36ccd4f46692eb11b6669c25897e679868f1164f9529da6902ad)))))))
(br 95
(br 179
(br 141
(br 136 (k 2 3 0x6c98b31) (k 7 15 0x17555ed64c98668abb313353f29a6aaca4e5498a9156cc2448e725d832523b7af34d1812c6cb456c8596a626cc698a91594cda4aae2c4bba2b24a9a8abd109649b691b562a0d653ab45716511e4a53a12bb9ecec3e85dc250e2ed4a5c9366484daa6c92ee8a26323b197d1725968a1329ba4a7ec92caa59d8c92959b0b))
(br 111
(br 153 (k 7 14 0x14f1d23a49ab5390af30cd62ca44c74c95c53916d0613db2a72ddc7511dbdac64dec0b31d4c4cda88c8acb1da2a920abbb88683a78461524e95a832fc2c61d6c1714753935b465bd39ada8c5e102b59ad8b565573b) (br 139 (k 4 4 0x4f49bd6c9ecec459570b) (br 155 (k 5 11 0x5c4be8d915753b57155bc1ad375b64ab33b4e511) (br 133 (k 6 15 0xb4a8b2d4c428ab2c75712b6fad98de1ac28cc66386e25a3f2d8be9b1366f1dca71aa8b648928ee5394545b2563accec5ae6212e774f) (k 6 14 0x4751162ca0dac88d6c36536589831936f064d26ded59abacc54d62044eb24aca8a55c554e32559102d929cb11254c5926c8eab1a729b30eb660ca756cc3629635667b3b2774f)))))
(br 71
(br 142 (k 5 9 0x1b267cecb1d3c9dc2c85c8c19e85cec732bd061573b2bcc317b6f33) (k 7 15 0x66a12a7c949d8cf45d3b42c964ecaf30c5e2e469424cd294872bd06534c144752db931425255153bcd8639173b30cafbfab48b93648d174cd1598933a28ada471522aa2ccc54b3cd99d933a7ce49c8b1565822b5ab63))
(br 81
(br 153 (k 7 14 0x16b585aa356ae8893b48d1192b245c98e1b253a166b1f64a19325255826ac745282f67685a22aca3a6b11e4a204ad475ab710d63551554c57d16761ac835591656d7be9ce45c55392ac29ca224754561891b76c5af66b39edcbd9254e4d59db16bb) (br 155 (k 6 12 0x28a6a9ad1116616145929acd54c62ac91775352384a8a988b92967657986ad4e49889b56d239db16bb) (br 145 (k 5 10 0x293154844553a398ad6a9733f23b3d0d58e925b8d048e9619dce49caa6a698f31) (br 133 (k 5 9 0x972d26d31121345aa4852d584bdd164b3b044acb255854db8b53532774f) (br 167 (k 3 4 0x4f50633c973b) (br 169 (k 5 12 0x6082459bb799aa2c95578a99ec90b29ac4792a82bb0af8a9766794b39) (br 136 (k 0 0 0x0) (k 6 15 0x2726a8b2c95393559e0c95053a55a8a5d95b2515ad528b398a9410b29898ec90c992a05b29ecec1573b6c89ececa75d8d556d9f1d))))))))
(k 8 15 0x1152647192848b068ac955a4754d4e56160856c556d6acec15b3b4764a6ac2d111222b5b290c8c54f0f172664cd235795356d3348d0b1b9332bf6e27453663534ef0e1762bd06adb169d1cc8886b20d5b6664a228aa52ae420e7e9da6644716ab13353e4a4c94f9cd142e57660b54576b2b6cdad6156529332558c92ab4d50bb6fd0691ab6c19d8bb26d5b8b86aa0c4eaa66aa2c732acc39998b56c889aa9b9b8c71b25dc94638a59ca2a16b35e7d3b30d4f92ab48ea7263c44d51585d8b964933250c78ea7264933110b95db54458e655b040757)))))
(br 155
(br 98 (k 6 15 0x2629db7d1109da2e9b30c936fa224c9aac93040fe53926916f9826ad8c6484c532cd88862c9366a4f7f609aa9f121a294d988c34ce4e8ba233923626cce529aabb) (br 152 (k 6 11 0x4b51526b571769a8b129cbab42d956d344d5b2192b1d053b8a95b66d715fe16574adac741425771b04db24cfa45b256cadcd490cee2a99b7c4cd0b96885b366b111b2a8a6688a2b39) (br 188 (br 71 (k 6 10 0xd94544342c930a548a4a849aa2173b53ceb710d948d8c1ff1699a1648c431d8c336eb64ed2742484dc4d6ad28a93a1339) (br 53 (k 6 12 0x3549da12aca666b559e28c34276ec91869da1293ab4212d954515bfaec4ed7536dad56592454d55d55a2c559355115de342a2c92c521366764d4df356b2294d584dc455d4da2a228ba1339) (br 62 (k 5 8 0x11b5746098549622d90812f6826aa6b151bf331766493f0b) (k 7 15 0x2431b4ecdb42c58d834f5218d909609aa46d3b6faae30d5949e238b0c12663625535296226a9be9c88c88ae26db0655d76354dfb191b37d11565929c8ecac90b9d88da95153561293e8c578c65192661939e49354459a6dab35b)))) (br 71 (k 6 13 0x42d8b222264555348544485c94a54893b53ceb710c162d23631b28590b4eca64ed276a57135965534d55d5574446aa3688dc485e6c6c92685dfc24e2a589b363c5ab499a2b39) (k 8 15 0x33439a766db24919b6888d94cd0b6499c58a2245488c2d924b2de8d864d06aea9edc30d179db6e939d48d9bea6a229127c51aae88a36bb1b25955f54d358aa1630d273a91542d224f9777f0ada9a48ced09565be2be6fced5d15f5255d8aa9a6c977098da2371163516ca505351aabb27d398a88db2426e3629aec51a7e1622339998c91930b4cd1558ca6a222c618d05098daec9fc59f427d398aa6644616304d537c64c6d111d488a449f2228daec6aa228b9be61dfc6a9098da237111b5d97148ac64f9f71659)))))
(br 167
(br 98 (k 6 13 0x47457b24b111d45d526199a9912a489024491e9c9925889d325394cc442651e638a931cab8e89193911265634759a2acbb57b049dac68e986478ae39a8a4e98edf1766f962608b13255ed5) (br 152 (br 156 (k 3 5 0x584c718ea551515) (br 136 (k 5 8 0x93a5aabad263dfc4fd35366eab4a5b1d1b25ae6b71) (k 6 15 0xb11b24c962ab31c4ed56ad9355c98e1b3355958d4b5155049aa5a8ad8c9ac76c25bd35586d62acc7a6b049b2b25168229c954d63a1730b9191d29e7642e66df))) (br 62 (br 197 (k 5 8 0x42cd94cd1510b366fe8e935b8c4496a66df21667a2ad5) (k 7 15 0x6cc753958c2326c9a90b4cdbe5c5398895d204d96090b204296ade428cbb30d3a399566391d6a8d945533172a9a8a2b963479ab0b13f8587e6cdac5dcecc336ca615266c2c88aeccf45485a668a9548aa166dd744ce16bd976d9419231beaea230b365379d)) (k 8 13 0x13342c51aec8ad8c474a56a98e531534ea8a36d8e2bca56ad6ccc9aaa2aa637d11408df0e50bae88a9c4a96ca0c33c7330e7649d3b23b334586792683559b62961637d3658cdb42c859b6532162bd164993b619b75b2166fa6f5e8f26685976b18d531c859b68f299892175d222d9156b58b633e76296166da3d0636536d1e743069a475aa4cdbe24eabdfd1d2a37188933223710a98594549d356c8d52a59f1d24693d8d1f8b))))
(br 197
(br 173 (br 141 (k 5 12 0x2ff35171a0a225054530e6a4d4ba44cfc42e62b1dbd5f4b52324727) (k 6 15 0x57c5ccfd271354cc8e93af757056b1c9d54d458ba474d09da7e9ad5d412f68ab49824cd0b8496d2f65a8ab545d5654d4a55c927479594e9ab1113f98864cb6764f53b919574ee66df)) (k 7 13 0x525b25355d4d61657488d646ad367a2226ac7531a88acc8d314ed358acfc29ac135485b7e7e8dd8c60a7a6aa22355119fd4c9da229a8609bf31485358b864ade9a8af3b58cbb44637570cf9d93b858d6a5a90ced3560d118dd7c57517629b24457727))
(br 203
(br 173 (k 6 12 0x1866dced1b58d8710eb1dbd1749c42cc345e7699a468dade1873b4cd1bab858c94c13551b4464ec51234398699a769395331d4537e2f31) (br 147 (k 3 5 0x6c976cecec91a3b63) (br 139 (k 4 6 0x172669875314e5eb0e63ced5f) (br 183 (k 4 6 0xcf9291dbc935988a714d8b3b) (br 145 (k 4 9 0x145bca6230d8b3b08328e77bb1879b5ecbb) (k 6 15 0x35561516ae628cf364fa2f2cf47957cea633b1b25399f1d2762f268a4a1ad873babd4d115dc31e770b))))))
(br 209
(br 98 (k 6 10 0x4cc94bfc44579232bd27bfb0447582889866394c57a3ad5039a6caf354c79d99a61b7c4eefeb7a4f1b) (br 188 (k 7 15 0xdf1564ed3a8d9ab3f5bd6327644637570b0d65579dd7c23b256cc9c9184d9527d2043b15ec2cc927b784e4dfafced6f48d1749d8e15f9dade91a2e6b6aa375b11d9fadeb193b476ae2a2abceebe939270519f53a1d8af6124f6f15f9dade91a2e2ec9593b1c57a7e8eb551bad91c3551b9f91dababe9386fa72c723ad546eb659) (k 3 4 0x2bf0b36515)))
(br 215
(br 173 (k 8 15 0x4ec8b18ca324c8db0c63b345192661e0c6a98edb236a298eb7a4e61b066df1c26d3ab08b0a9b3b51527a99176a98e49e366b11522b492becf9daa6858cf9191d55cc399857ab47527d1d8b888ce5634764e8f1394e94db7a8a146b5a76a658d278d89fe7d1b6a8cd6386cc756310eb1a7c99a3693ce51e7d15eb19639394a66a3a5d963499b661b145ac8dac263c8d174cd3bab9334ed53bb91bb78a55855737d3954d4533e5d95e618ba9cc6e7e53488d4d3f45e4f31) (br 77 (k 5 13 0x6f94e5dced1126a9ec6c135c8ced836f93b4d6366aa233f5dc9dd7c9ea3a5dc9c5da1717) (k 7 15 0x445274ec63b6c8baed0b0a8a2b3b1cc9ea2aaf27a8a9b6c39f8a295e6db5a9eaa73b45ebe26a52946df916618cd679773b0c92ee76e1af71bab8d09b6d9ced9348d1b55c9eadf7b939ac6da165dac60c32ecdb9ea2a85cfc9da2e57d7c5bccf9d9761925dcedc35ee3757276c9af7273588c18b579dac6938c55d51dbc853ceeca237575bd9e4ed7b2ed3f177238aa17bb)))
(br 173
(br 152
(k 6 13 0x176419371b17937e47631728db0d334ec9a94a69ec24fa72a9a8a2bc4d976472229a975398dcfc6fa228daaf6f27699ddca68b96fa231729a5357daea22446a6aca7e5353f4462f27)
(br 71
(k 6 11 0xc2ced53237570a35ae766daae61ccc9999f17139679b2476672713b46d4d446728eac6b793b30eae2466aa23391831d58e4ec5)
(br 98
(k 5 12 0x127474c31829d15d9923a4edbd530816fa7345132549826fb1c52b54445259398666ac71b)
(br 44
(k 4 8 0x88a72a2a744ed4c9c9bec70fa52a3ad524f1b)
(br 35 (br 62 (k 5 15 0x6493eb19769c8bbd3b329d15c49d3a2bdbd535144c9be60b1c93c6cd5) (k 4 7 0x8733493abca9ac2c31022ed3a5e9aa4c9629b)) (br 26 (k 6 14 0x1036154d4513b49d46569be60b1c8bb551b2226aa3660b1a516728edb44ed35535414ea722b94db7aa6a28df3058e49e361ac8146daa7d) (br 8 (br 227 (k 3 6 0x1be88a04d930d1b) (br 62 (br 106 (k 2 3 0x6b2051b) (k 5 15 0x24688a9a9aa829cb329d1274edbd5327345124571826f99ac72131b)) (k 3 3 0x3548bb7d1b))) (k 7 15 0x30d2727f3947442e76246128e99a54d1b474c79389d61ea42453a40a36889be589326a91d6888131c9d354e22648bb54df46d129b23a8aa6aa08c128c99444df4e53a2b893a76de1469da9939a2899304df639278d90b54c99d5d174fc8146daa7d))))))))
(br 152 (k 6 12 0x6c6a6b0a6b3b2c29ca22ab959295355c911a995d445358da8b3f2765dc8c889824ed5360db26793b9e93f37e171722327) (br 98 (k 7 13 0xa51cc9336c49e366db0c6491e58a3688932265aa2df3b42d5f45d1b6fa6c5d98646d11354df4d88c8d89d99b1533d0b9f8d933d0b8b8bb1b36f93eec6695e8ea1655e762bccd58e364ecdfafa2e2ee4e8322e5894e6f9325293f5789929511669396193f8e911223391831d2ee4e6b) (br 71 (k 5 10 0x19e64c519b254b3eaf3b2a70b1358ac8c9e87f67a17171b327) (k 7 15 0xc746d5f55d272768d8d946e7eafa2e93a0c6ca2a85eec5845464a6fd151b9f8aca8a8dcfea62bc732229bb7854561b8a429f94d4e4d5a99833b1a561e768893b91dec8499a88c6eae2af3b60d532131baf88ea8ad9939ac4ea2e5493b67ede594a68df5ea3a88de5b22f4d559492a5b594d49dd7e2a4ec6aa373f57e167d))))))))))))
(br 155
(br 71
(br 156
(br 109 (k 5 11 0x15e245629ea2a499526398b450a95398a8acc44cd5e51f3e6298f4f) (br 144 (k 4 7 0xa3a2eab26c8b28f9b2831b) (br 158 (k 5 10 0xe114fa3df4a7dc45e55da3d94cdab684d7c84d4c84a4f4d157171c23169f11) (br 67 (k 3 4 0x2228bb6515) (k 6 15 0x115137470ada2cb9131317069b1ad864f94e26d5629f9d3177622ca95799d38531d68a548c55937474473eb1266399368a9b222b3122b631aaa09728bd156367)))))
(br 86
(br 109 (k 5 8 0x6ac5449511669252957a2bd86a722a4452260ac452a9f0b) (br 158 (br 197 (k 5 10 0x92d04d5535110c34e9b28a91b49a177f1b249ab685a679b29e3650b9d9c37115763) (br 188 (k 4 8 0x9da3685a8eb89ac519168da17731625e9869b) (k 7 15 0x1115c54758c22d5ec79bfbb15e6f96548ce1d4a6ca3ae26b2c6a2dcc84a8ab1dfc37d564596f8da768594d35511111a7a9a8d9c29ddc56351eb61ec8b15e3d9873b42ca6454d92ae888fcdf2355d4d94d3551122e88a468db06a9a177f1c37151cd7af1be30cc7ad8c321cd6b98af0a39aeb63da369db0c9f31c6f92735aaf5fd3))) (k 6 12 0x14e61a2a998af2e4c130d11386cea30ab354c7133a3b0ece950a7488c327cd54e9b260ac428d8e8a9869992a4545c94ad9305637504ca9236a9e8e12292a9453ac5116ca6623660d1c58cd62acd)))
(br 79 (br 163 (k 4 8 0x15649936df28cd51316f9834d27b11) (k 7 15 0xcd4ed090992359a6298e5ea12df354669aa6c98f110c74d8f6458629ad561adb6306a9aacc75ec86444db858db37d2630511156df53dfc559b609b58b35be6a98e2c50b29cd55e86dced4f49c49e2c93dcd83a92124cdbe6a9313862236c4e9b2431b70b24ca7bfe6c48dbe929096aa22314c72f4d5446e38d126639b61629b24dbe4f4c727ad9889ab63)) (br 58 (k 6 10 0xd937c84c95112ca4c9659a9654d6c24255da68bc9a33b3848ac26365854d2e509385aa38623471b2ab9be888b79b2afc6c9eb7cd54468f63) (br 177 (k 5 8 0x6dc6cc13551112159cdb8daae564cd29dbe4d62291) (br 163 (br 44 (k 4 7 0xb9935a6b7c60ca65bc6735ab71b35511) (br 37 (k 4 8 0x9b56d5d2048d0674d87629ab71b35511) (k 7 15 0x1165593da6b7ca329ad531aae9b660d84a29c284a7636ef262c6c9ec44a6857d1457b853b42636182b1146bd265be4b53588a445bd3b426362c4692f4996fa2218657c6d9d5854d36c57a8c6fa9ad529ac1444ce211092469a26c5897a916f870a129b07635cee3636daa546222f276a693b5ed5b535be186578bf454ed098d9aa30e223d))) (k 5 8 0x85ced31385092b29da1325246aca6a40932df1b311)))))))
(br 83
(br 98
(k 6 10 0xabc4454a642ac7ec10b9204c988932549392bd827b10ab79824ca7f1b1224f99a2229f0f4c92449d4e53633526df)
(br 152
(k 7 12 0x36c992ac54efe518f628e5da8c9e3669ac115b60d5c29ea30a2abd464fb6d21a3a2f390baa8d7f96a6b112a256d15b7951579112ed399fc6c59ccd485355168e5353b2acbd6c8cd5053528375277218aa66df)
(br 179 (br 111 (k 5 10 0xb8b24bd05cb2457ab4919dd94515395968f4d5644d8d624eb655864dc563566762cd0511) (br 159 (k 5 8 0x1b7235355942d1124688ac77f057592a6c8e12a2a231b) (br 87 (br 141 (k 4 6 0x17d2137159484a8b4d0d61dced11) (br 61 (k 4 9 0x1112e4c11b4bd36cbb182bfa4a888e6592227d) (k 5 15 0xc33048b0fa03ed1c939ca46baa2292adf5b35888a4ab7d6d161f5b627b2558676a3))) (k 5 11 0x28ccd3647d1d4912ec5188c5919a5e976619ac36e763991b15a5dced36d9ac76f)))) (br 62 (k 7 12 0x1392f46fb2436d46bb27c5da732518336e8e8a8a36c8c32f4bb4ddfc445392147e2ec7f2bc88d1d3951857a8c858d82a55ebb325393d9114f8b28ea9ad1d154cdbf9d1764453946cdfd193951c51aec9f36cd61771b4e4df4d8a9a9b7536eb7af) (k 8 15 0xa355c85cfcdf2661b7066d8e190ab24ed0bd194cc988b51aae8d9bf73125668a36dab35b1932b6d5a76a31771b1774465a49ab37f5797f55f1e304cd0d25d1cce1182669c23f246708e64f2367fb78ad384bb4e67e304991ed3e162cd424d9304bd6f9ac2a53226622325474e4bb5193f53c8d8e6af27d822bc9b6f88c37e6a8a82baec3d9265dc2cdb298df1d8519763d986cd564dbad82c6da2eeb2cd15e4f97a5dcec565930915685a76e10db578f6abb0cd647)))))
(br 53
(br 77 (br 93 (k 5 9 0xd2438ad354de354be3255e2527c33a3651d746a93e8d) (k 7 15 0x494acb7d110b12e45c95ec531dbe6aa7c37d628a89f36c4fb1ca38590931cdf24db2ad14556571a0a222bcdb30e76988af2132555c5693e9096257a6adf3562a37c4294a88b0db2364db62a16c91aa09f58a2a62ced732137b56c2ad629ed35be31d4137d793163688d1c9ea2a629b249b7e18aaf364dfd58d95d4c521d3dad9b739)) (k 6 12 0x45d6c8709e9caacbb05319d76519163991117651d6c4c94688ded86639fc4e8bb5190e459266d9866f1b219d763d8c12ed464985ddfdb69f276ada72568c31866aab53951858a7256b0d266393edf))
(br 47
(br 77 (k 5 9 0x8ad1c933646dc2c5697a6aaec4e4db4555a4fcaf8da226fcc46a8c730d326f86aaa5b6c5) (k 6 15 0x4fc559165d9b636e637fb9846670498cc36ee77f08ccfa31764398e499861b65495abb0c542d31b9aac93bf9734f9ec3b0b92a4ad5d9866394c59cc517663e2ebe2ecab9fc6cdf))
(br 41
(k 8 15 0x36cc3454bb3650b0df6ca168ae2c0f6549bc7f5d86f6187f639be2ecdf4f9dc0debba7afe6387e618c33f8bb9f8bb4f88b6f8af4e457a7f1b1b3112a2a39265c53b51e2adf4dcc44a85da2b3915f1b1771122adf4d81f9b2c331ca937c9f1b26d9398aa165da6cfa0bb8da226fa6cc128e5da5431d9a43962c191b2bdb6ad14a5493e4550b364bb4d9f46a1fd3f37c9f2229ca2a48636455be9b1153650b2ed367d23de41bc7f5d87f6387f619be4f83faecc70dec337c9fc587f4fcdf27c63ab66259)
(br 35 (br 77 (k 7 15 0x35466c546aaed0b3648d9aa0de0faecaf519bf8b14651dbeab892a36af15e6f4fc5795663b7e2a13a49962ad4e67a2acc36c8db1be16214a357ca0cfcaf5dd9c889aa8a9b285837a8d113557609356a733d45461b650b15ebbb3de45786dacb4745e722be36365358889a8ff151623fd1c9da8ed96fcc46c866a7d8e5d8de618675751b57858a7c5c93ac313e12aa4af6f9b6c5) (k 6 11 0x2f69da8c6199c4f9ed1b18e2ec912629f2b5461fd4f27c4f33a378b0465198e4fb7c9f8c73f8de6f8ec276a346c8d9bc7f5d94f6d986146bb4f89cac4d928cc727dbf5b)) (br 77 (k 8 15 0x324bd30ccd13ea3a73151864f9bed942c6a8d52eaa48dab29bd46bb1b690861ac68e4fa72648a35d89f858df445b3c10bb51962668df366426debc0dea33557627e16354df8ae2c132589b657d355a4fe362ed3913e9ab66221fc90d1d595448aab290aa29311151cc96694690b65bf3118e8da72889152ed5e9f951455be1be6aa73153650b324519aa57aecfb670db2c6221f48b45daa335321627f2be362c485376cd19aa915248992af13e9cb1c1fd724eb0dbec5) (br 98 (k 5 11 0x27c932acc3176639879315f13d764995661b267b0bb36c994f8de3fb177f46cdf) (br 44 (br 173 (k 5 11 0x11146d5f1835651135539bc9114e6634f1768da733f37c1ed315d9be9f) (k 7 15 0x1b685a669da8d931b6671ed1b37cd12fec985de6d7b22cdb5189f42cf64fe366fdccb7abe9f9bf672228d9bf3112d4f535889826a837aec9f92867c98519fc6f27cc135431c7f11bf95f4fe3627dbf8b)) (br 26 (k 6 12 0x6f27cdf146639be4f9b75b0fe379be3b06f1fd761fca9639865593e6fdcc1bd766493f8b06fa6a7288afe8d88ddfcfe445399f93e28cc727dbf3127eaf8f60bbc59fc6fbf9bf67) (k 6 15 0x2c5115345ca2b3927f1b37c1ed76638c73f809318eb6874ed76a336cc33791b06f1fd466a90a33aee7e1761db167f559393553e22ca327dbe7d)))))))))))
(br 83
(br 167
(br 98 (k 7 14 0x6690bb3ab22e4813867a278ba6d9631121e6c887b36224b9114ea7257a3ca923a2752d2562254a6420cb91949d2d85b9d885a0ce6274f60751e5628f1ec932049d4589f5d84ca3acd48423d9ab155b044da3a1169db34912bd1e474af26e8a2bd3a2b254c2c7b11d4b4a99da1687a6d72df) (br 152 (k 7 14 0x12d5cc85d15532ac9daa65584ca048f2acb290a8aa0c1b0b9ada17872c753b0b042e4ab585835717a42d3b5cd1e26acd2669db04bd559651145517a852ba6c983355c89ed6c9b2ac67c2e8adf2a626ab92ac99a6b536097536cab135ba8ca9690ab954ca56688ea8e99aac9b15651aec5cd6db31114a45d33a2a2b39) (br 71 (k 8 14 0x3047528cdf44571223472768bce56322a998731ee762d91685c3c879469195645d6f5155328ef645db685dcc334cf4593951c5b19e60aa68b1ecb0aa6c39d8b933e162a4cd6d94c8b94d23abfc94a9ce67612360a7252cecb64956727a2e93b48d9a7bb58c148d1727260ced1623ac12c421582b91675caa6d133e16162c12148b276cd37d566d8df44437d7a88abccd0e142d093aaca3362a42b06f2831465c5539d8af2f4474592633cbd3d9866da162e248a1e9ca8f3b42c669026097a67a2c7b2165781e931725eb6cb19226db0f5f5b) (br 62 (k 7 15 0x2e49d519332509d102b4a0ec2b7aa65c956c11b71113f85a76df11d518f6428484b140d841fd4c9aae692ae4ab6089aa3b3351e721ec85a8e2242d7b2ac1dcec9b6fe746da1e64a72b1a8e28d7613951a22bb5ad7b2a70b36ee658553514732acdf1187b2643b5355728e88972a322b391565cb7cbda1655adf73d18df4dab7af064b0499444df4e96155d4d446de305563049ca8c4cc5d9ac46a637e8b79) (br 44 (k 6 8 0xc9212bb294af30c55d93b396f25cf66faacb39179c8bd6f94192d144d5159c93588887c95394456b5cecf53) (br 209 (k 4 5 0x8aa743d9beab5bcb7acab9) (k 6 15 0x37d1143d63146bb19e4ecbb1bc2f43eae2bc7e22d0b2ed463d90b6f9b6830ea5d82c5bd114eaa637d564088c92932276b8a3a85a1f2551a72888a310cf642dbe9b)))))))
(br 185
(br 179 (br 141 (k 3 7 0x9fa632355d635150b) (k 7 15 0x8f1454749b68e729ec3c475456f945c785daf70f33d8615685b7cdbbb9472d631b7d5eb7ccc9ea736355c4e61f5316fabac6a9c5c14692ad6b931ea6a4b6154d5eb799f230d6459b6475311c361b5925a28b951561ab8a3e6ca2dadbf3f)) (k 6 14 0x4cd3f2055310966aeab1ab29d157a293a5946c4fd0b48d479aaca5290f4cd3fa2aa6445024fd3958e37311b68d86fd1d1757b3e4395761a3c458f65d9b68d8df46d36cf917bb91b57986c5))
(br 191
(br 179 (br 173 (k 6 11 0x24a496fab914d37e768793b91a7f6f1399da8e8ba1f5306dce4df9d88499f3937d3f4c68e87a2f45216a3aeea2ac71b) (k 8 15 0x277752776527715132a51474463661a1e8b8a9abd7730e4628b6b2ecdb42d9348c91a231b9faae1c2a336c9e96f25e8e858816ca3c5f11bb791ba38e18a8ab858bf3f0c146e8e9e83d8e6c92762aaf272cf09d46cb964ad622e8e4b502ac8f65d55955b7e766b11b2ae7e179be4fd0f46d17b18b5cfd2346ce62ed0f28e88c6d5e46c2b28c73146398a9334862a4f6919532e56f46f0e28cc14ba3c558e6d3adea2915514bd8dcfc22c3d5e9626494aaf0972be4a2be72cf9da0c48e4a51e368889ec8c85a23173f91b2f8ad4451b2365492e5d2644ee4a9c8a2ced238da8e7e28c4eab413b151f4bb316769fc951116288c6d5e87885cfc32572ac8e6515611ed024e9573b171648c942eca88c6dbe9b)) (k 7 11 0x1355454724a335be4ee734528b531464d525668a32ca751b132275772bd822bc275373b6fa36c522e9c89cc448795ec1136df5c945a98df30d11408579869ccfe373121e6d8c14953937cbca8cdb9d8296aea3aa66dced1bcf89dd1d1b5bd5e4ed5336d1b45d868f))
(br 203
(br 179 (br 111 (k 4 9 0x39aee2ad06ad96b56d5f3343d5728f1b) (br 141 (k 4 10 0x13b28e9eac6a2864e8e6bd7947a9ab6b7a22af) (k 7 15 0x2675725c2b4a3585539d923a3a2e88b3c7f27624b3b67d1e39a223fac76f11d0a3a2b4eb0aa73b45e722d6478c9564db51cec8eaa7339286dccd4788abc145b5af62fce68e5f6221ce168bb46176af41ac6adaaf0f))) (k 4 8 0xc32bd3b5dd6f45d0f1254e4db9d986c5))
(br 209
(k 7 13 0xac9024e58b6113b6f2222bd826fae51b2226d8c137d725855a4ed7745f4e37c43d7311536fa2ae6fae6de2733f8dcc44cdbe888a31ed5737d3a1ece61466fa7473b793348d3b051ce5115793b6f99f651826fb14a55c87b33c999159db7d564253148c3156d29565a3a7a8acec1573b4268e88ab6df06294abaa174d9da6288cfcb1dbe3767)
(br 215
(br 173
(br 141 (k 4 7 0x27aaf91a176713d57d1c84a8a24d873f) (br 71 (k 6 15 0x6fa2c7b29aa3b6c3051619a8b298de2d947359254e4c6858f66dcec43d479d8f66de7c4ed0b43d46359b63da1c9d9b7630f6359b6c3) (k 7 13 0x1752c4db27691a6a988d3af7673164a26b3f2449f58d0f6f8a34f6734524a44503531328898267cc35dd3b9293b4cd116f91d2ca52a6b1113e87b0491b7e6228d114c4c137cfa304df62ae4ba8a2a83251926899e5dce4c12c692c44dfb38a32eca52bcc32c8c137c991865da8cfa37c993058a9d)))
(br 77 (k 6 12 0xad13f9ca1ea3172a993a859571117a5d8fe51c9eced11578364c5a6a8b3b64d119fc6cb185191ac92b4b9274ab206764ed118da1edf) (br 17 (k 7 13 0x3799e6195ead27e751463db1e67b248da66df1162da170f146bb0e655a366f964cd8aa52ae2b18ada3a728a96337cea87a3c0a59d9b76f2bd3f46d23db86dabd8f33d6fa391b304a35d88bdad0b5ee1e6b) (br 53 (k 7 15 0x11b14d5846fdbe7621260ad73b30eae4cea68593342d932d69ce0e7e5be4622a9eced0b8dedc5350b51ad64ecdb2ae7242d6f8884e5919dad691b26af5be37471823d864abe362751b204708fcb930c371fd46bb1335355715e1b9874745ed6c1aa685af70f) (br 71 (k 4 7 0x9ca6691ab46f9d436e7699a8e91c750f) (br 98 (k 3 5 0x1113047b46cdf) (br 44 (k 4 8 0x145276bd9766da8c7b37c305119f9bf1b) (br 8 (k 5 10 0x1d46fb24458e62da170f146bb16533d254555a87885a6687c95654559237cdb3a97647) (k 6 15 0x37c46cc158e7e61b1e4cd5e679bead14660a168d8f66fb246f986751170f1828d946bb0ea37d9222c5b42e1e28d767d)))))))))
(br 179
(br 77
(k 7 13 0x4c8f63fa2f254446497a5d8ff1b0851ec93445238db2624b3b2ee3daa6ada2291c6d46af24656a224c83ea753113b92ae492a6345518b7a2b3b1459dab6c9d1c45676c9c8d118dcfd8f153518f70f08ad8f3625b6385aaeadaf61cc9d2ac6898a8151c64a8f599da1e0c59da165ca62c944636df)
(br 173
(k 7 13 0x31f2319f43d3f2b6222b29ddf64a48d259c9beb927e4ee4a6f88f58d3b43e9a1be60ceeaf6f12d50531a68a8b0268c750f5ee4a051ad79f579bf3b43e73451393054d2ee7688a8ec7911b78af87d4cb1a8e19a84a7b4757a7eb7a471b)
(br 53
(br 135 (k 5 13 0x2a2acafaa2a9aabaa667cafa3a2f6b05cdad5e4fd712ed1761eac3990ec9c2d7b) (br 93 (k 4 7 0x11b1fc6095a8d899a2b3b51cfc8dabd8f) (k 8 15 0x11b36cb59b60abb7b3c146c9b7b649cc548eae33d9d864a7ed3cee16a989d95649b7c55e776f9989d2bd531476f91853592b8ced5754d3948e37b727e8d91542cb79466f23a8f33e76236b5cec7f63c6e2d691a76c9a373f63eee5bc3047f3f33d0e2b4c123c37a8c18e767b2677b2231b5783995f3364c99c2c57ded5746dbe83066dad7b46dbec7845b7d8f33cbe5ad2336ca2c6d5e2b4c130a9fc6c8f13f8defc425798ddbc9cb3c205163d956df9d851ce4c14458747)))
(br 65 (k 7 14 0x66a8b332acb5cfd1b48d8f54cb7a1e6fa7f632164cd6366dbebd9568d9cc42d239faa64fd9f37e3687a2e8711d51d1199a2ecdac69181fa3c7345a7e27a9fd14cd48d118d8c146d76af11e51aae928bd294c98d851d824e9b28f11ea3278ad5ac45a8c22d7a315925894b1b02b8defd5e4953928b572168aa8b1b9f856c9457ce59f3b) (br 71 (k 5 9 0x33ca3a168da6691ab4b79bea3ac6750df30676516668ba471d2170f) (br 98 (k 3 5 0x1113047b46cdf) (br 44 (k 4 5 0x37cab2726fd1448d475327eb79bf1b) (br 17 (k 5 11 0x7519e2368b6fb2436e7e37b1e67986578a36fab50f146bb) (k 7 15 0xde6097ac795e6f99e61ab4519828593f5be363d88b6fb24619d4458b685c3c60a3651aec3a88b36cc36488b16d0b878a35d9f442d33366eab28c966c754e4bb5650f1595c9571d9286191c22b250f2ee8a36cbb236cd2bce18a94a11)))))))))
(k 8 14 0xd921ec1444df27628d5743e4a335be9cd149c903532ea37d114959a3051137eb2335592ca7455e8a55ec684c6cbab066da2227adf15d39a28c151539a98b294a9ac45392169d8f64db7c9aacaa2d857233cc32e25d911c68bb3f4e5638dcc498a1eb7a2e8d9b630539494cf19a849723db7e764ed3354d1b5bd0fcf93b54d1b45d0e46d0f63d6f45d5e63ccf45d868f07b8891e494a94c87b2eca3aae3d9773b0dd772bd822c6721026693a9b2bcb195e3254743d36b96f9475bd3f8d9b6c5))))))))
(br 167
(br 65
(br 71 (br 109 (k 4 7 0xc515662d1c7515c931470b) (k 7 15 0xb93348598a9999a589222ce90962c12148b6c9524cdbeab19a27b3b1be58ccd1542d56a325c9c9aa4f9324c527272e1588b12755a5597262856c9491c459a2b4ab315becf1a27099a0f2669ec8b2ad8a1a24b494a3b16ad947446668b11199aad62334c54e899aad26af13951e663651587a2e33d153649d0f24a99ac5adb164cc569c25cb3c92b6466b1676c7)) (k 6 9 0x2ed1542cd937c51932889bf8b0af51b2631eae6fd9c639159c93242e2242dbf312222c463b6daa13ec74c9bec5))
(br 59
(br 71 (k 7 15 0x10b15619eabbd9474ccc76da17731263d99e4585694a8b12c7b6184bac50b6d8588963d9b249b0c9f33cc70c35898e85b6e6236cc362d6c42d5abf89336d0b8e8db4fac619a60a8cc787e2c2b98a6c926364c524d8e5589731c936d86293b3b364936fa169b) (k 6 13 0x1aa1b9bd766198ea343c5188661b7c0d52a576a30fcdb37a1e4f8c36f9f4569462acc7888c76fcc46a8ba619b64c8f64449935593338c1b3e9f30dbec5))
(br 47
(k 7 14 0x1775737c888bb2acc736daa31d326fb146d90e5790b8890b569bf310b2568ea31cdb42e1e22cceb188b12c5b2ac5724c27d570b36f1619c8b2ac459562be2d0b36c4619e8b24c30d8adb42ca651d8315ccf1b29999e8baac67a6633f168b0952ae875599f0b2662ba1657b6ee6454d91748736c571be559b69342d368f)
(br 41
(br 71 (k 7 15 0x4cc43a4c224adb14cd5793e2c4bd67a2cc3126619ec499b293a1e2bcdfada6c2c4cd579b2162af4d82bca958af4cd304893654619a5ea8c731ecb967867d858b54d873b0b14588b678e63d9261ec2b12d876b09c9aa91d1d5b2725724d1715f335882a6669f15c9326cc362b6c2c546499363044894a5495a588b15ea8c9b6d8a31ed9f0b) (k 6 11 0x125444df1cc64b54c7132889aa6fe2c31649c84bb31daa334952bc9730cc76f9321bdb6c513b9c8b9204c78886ca8e27c9785ae54531dbf31))
(br 35
(k 8 15 0x87ade8e90f476664fa2c5b2ac8e98655b3c678e70b36c9327636caf5690b36c7a2be3a15e49dad7b266db42e1e2accf3a867aac8b42cce30caf2acdbb190b2171d58c999b685c3f163b1794c42b0bd6f96d46858f616244a666698aaf4594711d2ba668b12c7b6185793e5c986b13150b6dd6c5798e514db18e47cd54642cd931cbb22a9a9b73915663a723dd9d575689a92ab1314d942cbb888a32647b2168f2dec1a1628c852bcc75dd9c2f572589922c6223d932c5928af42c9d28c3eaec629265db1daa1153149acf44fb641bb7cec2055906c2f9dd6c11f6f2acb94e4d55867747276b1b16316b73f19a1e5722e55651c2dbe9b)
(br 29 (k 8 15 0x28c5da17111626c92685b7c3d8ab31eae5190b6f9f491a165ee7696a4e998b136455b3c932226dccd0b45ee22c4d9156cf24c88ccd1742d27d48751b285d356b10bb5b7c91a1711a3927b193522dbb36d5b22a999b6a38b0d1d3636eb73b2426aa22a0c9d179c89d936c5b0c30c8b26d624e926af1b249b1c60cbd1824b93d62db42e1e2b6db2ad8b0ab30d0e668f22b6a3ced2751b644e67628cc31ec8bad88b2af16cf1566dc2e3a8f) (br 77 (br 152 (k 6 10 0x2ac87976c71764ca8a62a2b3928e859762adb22ee5a9cc44314d99dae6c586cced0fad88acee8e498669729f2ae16df) (br 98 (k 6 9 0x85162859b22c6228f07963a7254a641f55e6d93a638955db5448454b346aa8a5cac4954f986086adced5edf) (k 7 15 0x91a8f155949328ebb36c889bf0b364355514967691a2eb290f4e40b69ccf6b6b1222559b74724f5e147ceced238a93b6c8a336cbd85a3c4c831a221b8ce4baecc72bd466a9be3549342d1f8b14642dbe204ab889156a8669a26a97ab11be88a1ed94550b47de451c9347aa22adb24e4ad24d473250f48e2a8597767))) (br 173 (br 109 (k 5 14 0x7d1bd46259224b93e6191643c9f99926b112661b145192f0b) (k 7 15 0x15c5b5c99aa325c24e9ca8e5b5889296d7a85870a8e49ce19cac48494abd45972cf048ac5332246fb1516af0cf454d92db1c4e58e6fa169319e18a43d9aaf499ec2455719e8aa8c494ccd945862cf4cd564f6c3)) (br 185 (k 6 12 0x5749cdf4598747246cf24eb7911a3a66ab266b784b2b59eb5e2c33c8ea8f3345d56398a3ccd477b2dea393944666db0875588b679b70b) (k 6 15 0x929be2aeb8ac4a92f51d45b3c3189da4ea318d9e0592c1354ee1e8e95b3345b0c93a66ab03058b1d559462d91622c2316e1e5704608d5628d9e2e4c139c2c62834446a325e16db1b693))))))))))
(br 98
(k 6 13 0x23ca8ae5223fac45c91ecd254355625c99aa90489933b46dbe8babc9c8bd2be4a4962e2e4d56fb1c102df5893a5c97ac32224a99abb152db)
(br 152
(k 6 10 0xd913e8797657b1c589768ace49f8bb366469aa171b2164ee1e0a99aae5155167e8ba36df2166ca7311)
(br 71
(k 6 13 0x754e50f0912a5b62bca96a84eab4754e49163c8bb7d865eac44e6ceaba3631ccd30cdfa3a1f1523687a4e4758f6194743dbed90afa8eb3a1f3d21e6fa8d59639b70b)
(br 62
(k 7 14 0x1113547b37d1b10bba90bac8df264d55891b669b77f0af2a6ea3c90e35562446b22743b15cc7669b62f18628c6727cd55d9dc283155798628cd546d77670bb31caf8d8c3888c76a8af6f9b7af2364c840aed0b889aa2bdbf8b)
(br 179
(br 26 (k 6 14 0xc78a9766ccec5d9271d4444b5be6dc2c4f4bb57d4d0f272a9a22bed1d1713da3a169fa4b1b2de638b12ed5f23) (br 17 (k 5 9 0x9c9bf3f55d5328e9ea169fa4b1b45c22a6cb255951dbe37cdf3b15f23) (br 8 (k 5 9 0x1476fa9a88cb41bcdb9da7f3915f37cb13368e85a7f1b2de6391146d5f23) (br 145 (k 4 5 0x4f4db5bcc7146425258d8f6af) (br 141 (k 4 6 0x163472a6a6cf50b4fd25) (br 139 (k 0 0 0x0) (k 6 15 0x6dc54d92ee4a325a136e733b24a9fd646cd351127e57c744b5be9fc2c454bb57d4d0f1539c9aa6fa2347)))))))
(br 215 (k 5 7 0xc726b7524e871026aac48898e8db34db18e8889f6a8bb8d9bf8b) (br 197 (br 35 (k 4 9 0x10f37d1b0d54451b5d917639b66193f46dbf7f) (k 6 15 0x4fc9f43c8ba1edf46c43caf1b2669626da46ad92aae48d464c8af27daa24eabaed0b366228d93f46dbf7f)) (k 5 9 0x27e37a1ebb27c454c79da36df30c6f91542eea2ed0bac8c3365621c29d31d1b66dfcdb)))))))))))))
  · exact (br 132
(br 93
(br 81
(br 79 (k 5 10 0x15b14c9562c7d4c46a93da693d889279cacd432761ab273b9aca686b91956318d545676bf) (br 95 (k 6 10 0x2948d35511093a0a5f5f0a952a226a99253cd749d34469ae499723e98c46a82286c9409aa5453d56d4b3b282aca9a49d4f88a5e50e76ab) (br 63 (k 6 15 0x42d678da878b48ca0a22aca7b494cc858c9938466191150d3649d21455af5f0d54b50b5ed7348543a3aa6aca4ea689b5cd153650b91dfc4b5154451b48d36049c59ad674c51b6190f2f) (br 55 (k 6 12 0x1024294943acdbb62c88a9b7314c6aa229ca6c30c8770952292a1a1d664f4a395d8aa228de7d4317a59952674dcbca711196a2a50636919155453da4a673f) (k 6 15 0x136a199c4eceec71369ea1ca7097a46908a6e135ca7a788aa7a99c453914f2fa8a16a192146d0baf93d2724699abf3f)))))
(br 106 (k 7 13 0x85c6d7f2828a899a8f415152d4452b7525aa2a3622f932a37f28a5153b5062a35ea31b5fe0c2a2bf28ac4a5636bf9334b687671c25464e69cbf5fe475924650d535857fae87b5754346d7da398d5e5511835dba827a36b0d4543a28b3a6d4f1ee5a55667211365ed1159857536469ac7d11abf15eb38aa8626d63b794d27659d7488d0ea32f) (br 96 (k 6 12 0x42c5a69a909928d2a464a2270e14445394be7a366baa694d574aa484d9328c9444814add446a4ea18abac902a094351d3d889214f5c3550915ee225ea16245337095315) (br 86 (k 7 11 0x91d153d27b552544891250a94750a14c63697a869c854afd3d334af9532f25f4340d0450d2a4e67a5d4b32bd5f97af446d4d9e9239799ae10af35d158d8a1384812e52d6685fc6d7f1ed55cf92d18e6cc6e7a15f154b65f11) (br 66 (k 7 12 0x1154f4b9141aaa7a8a99c3b9ae599ecb3891b25115f9455b55536642669119ec6c338f6558762493a2553f2fd3d3349d8dd346694790890d552d88d0c4f63739282a6ade455b21ae8e9e9311673d3852d50e232f) (br 136 (br 51 (k 5 9 0x5d43aafea1d54a0a94648fa709021e5424493b1512f3b9ae7b) (br 46 (k 5 9 0x2343b15c8169c256ea9e99a90c6d2f50c539ae7b) (k 7 15 0x2725aafccd4853d2164495f13d6f56c6b1bc9f3b9ae27d667b0b5262a8c54e296cbc90955aca5f430b2909554553d17257b5cb33d84ac565e0d990d552fa19242d575a6ada1b321564bfaa92f5fe7a334b58a8c931cb335cf653))) (k 3 5 0x2bc54a8685a9c77)))))))
(br 138
(br 112
(k 7 13 0x14748d2d0cdb6ac228c649836752eaa4ce7a336a3110c191d5c26d461a3675d6b655a7a51d5345e97390ce5052252d3d9cac619aaf30d922acee2d4a330daf1b05991f3927cd7518a31e6ea51551a5b5491a226bd672cca7164a59d68e2cec62f4c131cc313aab28e35a9655acc55a9e7214e9b1ac77092c30493aacd932f)
(br 136
(br 133 (k 6 12 0x9b28cc10873355a6493e5dc632647d53d46282afa7d36bf17e25b71264876089127d6aa717e6c8d55ab5cc18a31e6e25f95527cd75050eb312d546e248b36aaa8eab) (br 168 (k 6 10 0x17f7b6ac64ac78b272b1aac519666a99266d2c2b4a1619ae6a89d25451ab4d75f84a9429b35cbf6499b1b0ad5f9666a9862fd9a146c9354c3142cd578bf2cd8f23) (br 175 (k 5 9 0x7b33623e364fa2c5faac31cc9336adab4bf2ac7e244d727cc939a6c25571aa9554f6928d) (br 182 (br 63 (k 4 9 0x57b24c331cab2fca11cc6c942669928d) (br 56 (k 3 4 0x3f1cc6a9396499a8d) (br 49 (k 4 6 0x12ac9284579aa6397e4e5928d) (k 7 15 0x8936464a9ca1166559cdab066dc5535dd47a4ac21b27327e625c459664a3d26729ea34649b2508254ea4eb045590ea1324d9468ac3647e2ccab399395853d5251a3907e538e6364d72ccd52e2c7334c94691c5f98ed58e6334c13251a55)))) (k 4 6 0x31cdf2cca317e51992599cc9ca928d)))))
(br 106
(k 6 13 0x13654923a8abea9951a0a7685a8c26c871f4d751dd45ea82af8ab8ba762457535cc985afc8ba8e9daa34b05696a54a6d3b6389b5789b5f94b499632b5475588d2a5672f)
(br 160
(k 7 12 0x11b192a3864cbc6bafc64d7e3614eafcbd5a334bf14298b25be2f5899ca6c5e99218c7d8d8bd3265e142c99c91b17f394bf2e51cbd326bea90a32fccd4f63658d476153d9797559d2f9cd44a39ae1aebf5d464a8e6bb353d8d853c6eaf0b)
(br 184
(br 100 (br 133 (k 2 2 0x17f1b) (br 151 (k 5 7 0x1537966c26ca923736b32a2b6abe4b7169dd9d31) (k 6 15 0x66aeb23a89515774ecbaf6afa2ea3a631b304a2a2eafaa64c68f3911b575453053991a62b6a66a9abf57))) (k 4 4 0x4bc98d1c5e6a3232370b))
(br 100 (br 202 (k 3 6 0x8d13b51ea298c6cc1) (br 208 (k 5 8 0x2db5114f9793baba37314b4a891798ce4989830b) (br 214 (k 5 10 0x91a8e98c6d572b4df0598d77da8adab4aba98a5b2f) (k 7 15 0x48d47a89a298c6c91aa75722ead1855159d5f6a2b69517048dae8d19ca5a28aaed456d98cbc53951345315f536204912851adf15285b0460a6285f145555d515318d95a5448d6fa72262bed456d57c8d2a65fb9)))) (k 4 8 0x25e9b575454c4a3d449ca5e60aa50b)))))))
(br 133 (br 136 (br 158 (k 4 7 0x35d7f51c2feaa6ba8eaccb533) (k 7 15 0x3a99a4aa9268d342ef4735e9b9528e56992a50cd3469a0bf28e9268d356a28ccd3ae34b0b542fd7f17e4fdc45f99ad7a6e146884f97e3cd24d117e9135d6b7d2eea784aa934d4f94d6b993751ae6492dc28d7326ea2fdab6d29eaf98e1b2c9ba898a5a2b56a51e0d7e27eafa8c26cc935e36bf0bf51cb531b392d35eb25c54d5dd2d16d6ccc69755)) (k 7 12 0x4f4be94aacd34a694559d3f52d5b432aaa1a8aa6b54364cd2fd4a2b2b32fc5991e5fb5cc9608bf24583564d7325ab2718e6899a31c5fd15aa14dba97e5ad25613545acc5832314d56856d36922babaab682534d52977117ea599e8a9eafe48c6397ebaa7b4114d5fb56aa57d6f29e8e2f6bf29c5ed7e53a9745648bf29daf1b)) (br 108 (k 8 14 0xa1d1ca1d04c109b52cc164cbc3265e324d7a68bcac25ad168e185a2d4543a08a6a8741b68a3afa52d04a0a8ec9aa8ad35ca3d067b1b1922ad5b46ebe2ad332ce871714d1c5beb0aaebda761315fa7e90d1456a83558da5e13fa6c6c56992aecbd37230bf5d54ba883a90e55d46429891b53cc2aeb51a685d64655d471217e2d547558bf5ecb58dab755af8b561559242acd56865d45c4bcd7e4298d56da25e9b25f5109fbadb67b1104dab59aac8cd565ae648cd3251156457e2260a4721aa9552d6da2b4c1556ba2b4d746e7b27) (br 153 (br 83 (k 4 6 0x385430aba1aa3112232114d516b64e6f723) (k 7 15 0x91d351722ea388b91a2290a74534f64594da5934446872d08b4e64696d1457ce18ba4293cf428cf6545274593951d56a5984889177091a98aa25553d908a8d6ca8dece19188b56d114f64e6b246939835d54ba69279e8a3d0e5a75186459466395650ca319c4ea86c95f88b1ad4b6b9393b9fc9c9aa1ec8b91a224464e9091749e7a50e5a89)) (br 158 (k 7 15 0xa7070a9d5a37eaa534a7225599c939445ae444a5ce4df4bd27171675e55535c52a9a9d22536504bd5353ba886ba8240a9d5235dc25b4a954541385271b1395665e6f95f5b4e11ae70a9e232d054f5f5529caaaeb4735e2228f11b0947555174ee366fc84a094140ab252a7327) (k 6 11 0x5bcac99adf30437d47390dfa2a92668cda0c6c1ac7d4db565449b13651aa6372f09ce6d369dcc52d14a182c9566aa5496146e8a969c3211c2a1ada50e5b11)))))))
(br 136
(br 166
(br 147 (br 104 (k 3 4 0x1b339554c9) (br 154 (k 3 4 0xa7c2c61b6551) (br 164 (k 4 7 0x14f18d326eab494f55e73330e1ba9756095b0b) (br 44 (k 6 15 0x1a9bca9f65654c52726ce14c29867921687060aff33c10ea5298ab110ad8b4aa8ad232569dda5a9529ec2b3462939c29691ad2adb0c5ccaaa4e70b59) (k 6 11 0x42cc56b95aaaa64895645d98b392b2d916246db242cc52ec4296a66ab2d918a668ad6cf15ae2d533176c32b499b273629f0b16a61b6551bf90b366aa95))))) (k 8 15 0x5446b9a30b19aa8a72e11824ccd17093918375545ae5c559664d15259b6d175336165d6da4fdb34f2161b7794e4ca5a53970866c2d5130ce1164d1ac8bdb4ac5384a3cd69f2d0cd52d694e6da35c9b56d6d50ca5936adb0eb24b55ba7c5ca48db18aaf4fc526823662f6d6b8c32d4d170c6c8581a58ba55b499a370b5c4d14d485ae2709a29aad6ea4d4a1a649a98ac9c097517599a370b0a7e652ab6b14a5aeaa7aaf3550db2132c51a2b8de4c996965554a797ec53867331))
(br 158
(br 172
(k 6 11 0x3646fd45392a66ecc6b07a7586b6ec8a35fcdf9fcb45d92d55dae9ccccad86714cdf57e7e2ee662bebb36e731717633b16b9a472f)
(br 112
(br 177 (k 6 11 0x16a6099aa8a2a2d57653de44c973a9176485864c94e5c52152d5ba78b531da33927266aa251e429aa3749) (br 182 (k 6 11 0xc5356729d13a9cd449ccb41a29d9cc54bc89d2ecd529c65454a59c9e485921538956193999b04cd) (br 197 (k 5 8 0x455214b48ba66c11766b9e453e422a78196853d3d33a8ae44f95a6ba6499a4349) (k 7 15 0x2e699a8e5fca8d5547c0de42ab512869e6891734572bce24274a76fda2596f28ba665555f55d4b56e9e5477a2fe9fe07673929685d24a78c1bc8b530d174cd725e5154c98529eafc867235e93a913a90a5a3c9154c846f0321090ea589c0cb57254d5556d572a6afaaeada974f9ca939f14755f026fd6728461b4299d4512dc979d49214b461a67515c88ade5a94ca9395))))
(br 167 (br 133 (k 2 2 0x54515) (br 154 (k 5 11 0x16f539866fae4bca258915643abed918b52e92314d730db3153765db4ebfaab1722aa8aaf2f) (br 98 (br 107 (k 4 7 0xad9b68f2ec67136ad9ed57) (br 102 (k 3 4 0x5fcbb2be5dd8d47) (k 5 15 0x890fcb151c45c3a97650ad4df90a6691a5a978a72edb658ae4a52725a976c3))) (k 6 12 0xbb5ed5b172b335c8a97158d5591a5a18e5ea0d445caa25299a6bd7c96a722fa59942b9bdaa231cbf2ecb3366da528538bebb6199a16ab133499365ae9b)))) (k 7 12 0x5845c553a88973926aad15643936bb16527efe26ab9524d9b89234b59b135479422d6ceadb186b58c5c9b2c5136a15d94132ac1ae213ec54cabf63a3856a8e316c6b96245d95a43a2ed926702cd17b1775f4d56a1726ccd5515393f6195fa0849a5ab78bb3058645de55f2af3319a6cabf4119a9c899d6d536cc5edad7))))
(br 138
(br 112
(br 156 (k 6 11 0x53cb9b2ea7dc5c166453e5eba917b3e141b65e3c8c453e5eb3a96591555a9869983aded4ba7c844293a6396ad1) (br 76 (k 5 8 0x68da4baaca3059228d3f3113e48d844bef22bed268d54a7955bc93f51) (br 100 (br 104 (k 3 4 0x1429b29cb3) (br 153 (k 2 2 0x4c521) (k 6 15 0x14262982579ae598923293b4f0b361aca2ce5a98e5461a62aade461982599842754660a9c4298317))) (k 6 14 0x354d131cbb334a3a624f9355d9ae90a5a5e4c3a8859aec9f35f3279161b49a3892aa9aa42689246b9766a99a689646292a6894b2aa3ac85670bb35d8653d46f230ca73471289))))
(br 152
(br 133 (br 107 (k 3 3 0x5c58329e87) (k 6 15 0xb51a2629921a2bf2d546639769b16fc1a96bad3cb892cb293ea797c4fa9e69192aa9cc609767d0a7dc4c74893e5daaa87099ab5b253cd1504b2ab5474c97126592cd)) (k 7 13 0x31d5a6494258b4455b0d9513955992b8b7c5a6a6b2ac2adaaa9cc5cb89558ba3425e6fa9f7131b2a2a749324d98b8d9558668fa9f4e4c3171189029132532c51926b94932487ca856db2a4d3ca7a9697de48db7ee22eeb1d254f8b8b894ba3b6424d6fb1976a3d255735))
(br 107 (k 7 14 0x304a110e8b939af890b0763de95f3153542f3e911179aaa285ea4a09498ba66cd12daf8893253f55d499a8c919a5fd258a8594130ea39517fa4a7e969a9aaab6155a093c35a889faaf355557b5455fb1e2caaa829aa16a38c1d7ec6504c3a8e0422ed9325499a9716285daf721336a262cbbaf9354ce174f12360c9cb075b42cb8b077ba796f2fd4f618b8d255f4852d99864d24cd3655b5562f6d) (br 102 (br 167 (k 5 12 0x3646195e53d8dc52926cea4750e285ab43149ba48f26caecc58d95da177f1b2a4d1c29d42c9) (br 187 (k 6 12 0x525850b2c4aa379675672d24cb14a8a9cbcaceb4abeadaa6193495fd4b5c642b0a5a30cdfa8a8f6d) (br 192 (k 4 6 0x2a6a3cd464c855126b41) (k 7 15 0xd93e9429b141d787126ef335234a0d45671326f85dd252d8bb14344a1325369991a628df30ca5abeadc5e6a2bf4990ac251e5aa8db41435f4d8324a14dd252db689b266a26bcb1983799a8a49a49962a17950bb5c692b4a42968dfa88ab2bd5b18256aec5d95aa723ec78b)))) (k 7 14 0x52cab05da8536546aa6289b2f94e1a3395251e5517e97976ad17659ab747149a786fd3eee6d8bea44b0a5b816558a53c5d8a5a9363489692ecfac0c5c22e9119ec6568fc23cad2eec68728e56976ab9a8c91e49910453d229d13ab1ddd3954d81a8829ab659abcd9304df1664d8c5a59bb2bd764d56fadd3edac3)))))
(br 154
(br 133 (k 4 6 0x1312629699521e4eb532a55d04a595521e4f4f) (br 108 (k 6 9 0x5c517186a094137e5e2b62ecd0a7336426194b5bd5b8bd3c53ee2af95b50e2ed72c66b9756e456e9d5628eadb7d4f5e6e253d438bcc527) (br 163 (br 175 (k 2 2 0x11b29f21) (k 6 15 0x909f58118a15e66aed514b55ba79ae989d498a9e3f17156e9e6ba626319a2e549a7a62ab12f2bd764854e15590ae5495a8bb24296ded5ba7b84a7a622e4896054f4c556b1)) (k 6 10 0x19aba8cd96ae56925ab4a24c9146ab8bb2c4895a8baaecb196862cc4b158d27b4d6c5dadead94f5394f4589793abb54d86484cd5d52fa09be504df2c6db9ae8757c61a4e5daad6351))))
(br 178 (k 7 15 0x1315245258aa3a166cda4b18e1978d78da4f5130a2c9a2a48bf62ce4b0a9e57ca8a863454f70a9e8e30d4f19add8f68d916a1d6ca7d4576614cd2fc50d5552d595f8cdcbb0b7917e384ea52d59b391666c5c66b7c5a4c9d697f56d47c2b334f628a7b15512daa5d0c564bb2ad463da86a599ae1999311275649ed0adb7926270ab26bb0b330b92655a64b46172d) (br 182 (k 7 12 0x25e45a9e32539a09bf511515be9e6ba3693a62d92374742ca7853d4e5da6ce150e8e53cc337d176282c72a5298ac353c62b7ea20d5616e3511bea7b14a8aea6a98ae1376a5d0e66262708cd6bccc64b46172d) (br 186 (k 6 11 0xbb2f6324d770ccc2f33f346b2a99af0b2665a69ebca62c2d1c62ae268ce429e5a9c9a253ce160527a882a3abc1aa6bdd3c6094e8dd068e242c51aeada375f545316c898ad498b64bccb61755) (br 190 (k 4 7 0xd753d274c4b192fa7a4e70d455b2a30b) (br 194 (k 6 10 0x545392a2add8c8bb8456ed213d3956ea2b0a674f2a72724eaca8237cc3186bb29ea74e6a23854f4bd59a3a16242b946d27295b355) (br 198 (k 6 10 0x5fb5256b5d6358462b0c1a359cab4a6b4a562cc52712142cd1526b24b4afc85176b94942e62544d91a3594864f55) (k 8 15 0xe149c5a445d6b3290865d8b59b8a724cd0bb0b5298f1498ac29c89c9d490903ad628c9336bfd85796aed4485ad4bef21aabcd1cd758eb22f35142cc5b8a7218b59605719897148445266a8b56c3a525ab4a829c9a22434f176d71215db84afc9ea21a2e10c54be96b4d6497aa2918b4c86f74f4c68e242afa474f27291d6430551909412fe36d7242acc9d316c9315049d24f512f32d85d54d6a422c521ac92724f59bc90b38569b88ac97952a74bca9e6f93c8529e6fb55a1a8856ef37156662091ab6a770abe4852fa1d1c29f212fcdb4bd775114f90a628d890d3ce135d27a8ab6c50b516ad196927a8c2eab95)))))))))))
(br 138
(br 112 (br 141 (k 7 15 0x9d986a324c3fb1cab2825052f9c8aea85673168e1468b8f266abcc3315921fd3f1526a9bcaf5da6c0fc5d9bd36af84daee7e2c4bb4c55e531562bd3131498ad4c32acbb4d97c2653917a62b2536505172d5764e5566b132b0ad230cabb1afe19c9151468abb512c6a2d068e48d6557d2f51d412ae728f1524e98a648af5d8c95184d5173fdfd6f4fd86d7) (k 8 14 0x2253113526a8929669bcd8451d559998e266afaec9fabaa44f94b2ad3319e8e48a646ba16c91472ed3b4495252d3b2ec6b2cc174f24ea5a57a9d921937b2478b1ac64d2c29c6b64cec1665199e8eab4c8a325491a8e35a2448a6429d4145d76a904495ea75d966c960854cd44dc8c558b4b0cb5575a3a5d1d1f2f156a585d956adafb4f15733266add0466d932f176ada6723518af162ab30c2c922b514697b1c4bca34dab6a58d6c9315324bc53966484a3d585a28c764eaec5de6d5b25e35a8f4b28e49aad83391455452d4d6c25a5796244916499a082f6f2689e4a9909355e58926569ab8918b244952bb0bb52ed347979414cd2d16da3cbc5da9717176adc8e72d5)) (br 106 (k 7 13 0x272a1166a92429ca9e59b24afadaa894b62c5fa797e2a566d116647b048d9be15a6490e48d45a2608c9524549a2438d2524d1c08fb7555d2f9084c9a2a8b252112f64a435f304a9a0cec389520d36918aa8d24c127653d45276c21a6eaa990860c5d47506724cd17544bad044d6828bc6ca0ce592d7) (br 156 (k 7 13 0x4d91aa898ac30c154587652a2292b8d7d6548d47a2b245c565a2db44c90ea397a5b6e24beca2a37937cb151ea60a9b25652f553892a6bee5d6d8bcc44c6e22f72f64abea9a2f4f22e5eacaaf9332b74fa3b5c0b136d21b1a6d86a79ae2434535d5253ea341) (br 111 (br 100 (k 7 15 0x26aa8a4224297a8f512ea62cd6622ce90aea97cc551276abd26da2764ca9c9d2b4a127ec613b9acc69e525514c521a2a6c5f87f2648d53858a8cc729c9894ebf48536cd2763da5ead941335318d890dd52f46c9d4dabc4698a52450d0431eea97cc5214d95109b50a6262dd49dcbceec3) (k 6 12 0x19b35544c55883059abacd4ba98365506924ccc44d52366891555864c84d98634cd4c5266625e88da629b2b64c5476698735a0b64488d99a969224d95ea82aac84bd899a887f262ad5897ad1)) (br 141 (k 8 15 0xafd8d3b264a942c2ed499a952469325e8b8a64a330451b5cbb0d24cab563312ae2bd5f9d899a289b334c3000a6e76aa8b2bf216d732b63a094130cd7b4826cd7a0ced631aec3276b1b3435ccd36e82b3d16a222ea7282504c3b28e6bf1659a8ba85ab46190b31551d080145f762bcbb31cd29b98b2426b454ec6b9765693264d262e4c499586f233466d1485b5c54a16afcec35edead9639acc682d90ad36e7626d51618912b68a42e622b5315893b4c50b5e89b2fcc32a285cc592d1) (k 8 14 0x1210b8cd69f410d790a833b15d9a935a0cc45266a91a82c306c9329198931545212626caf451a7b416b84ca1741668a491a6ca633561d845e66a9d9524c8c59b6cd30c2b533454ec3a95ab10febd6893b30c0d29b2a6761fd862855566d05921225d95a60ac4990c154d045798e53c57b0d415198229f514c98ac917a26d92324b154adad1989632c65db3461977454ec12220ab4a39a98b3126a62b05b209160cd44e95e60922b15042ea9eba88d2a582c90c1a0a143066a5ea823354f4c68eaaa3e432f))))))
(br 153 (k 4 8 0xee68a9ea5a7b3950c4f55750d76a5956d5) (br 158 (k 6 9 0x62ced3513655aae2d5575d8a94e98ad5179ae975b1ace628c36b96f13c5f2bd771b0d15756353e8eaf963a98c12ecaec6e4739) (br 98 (k 5 9 0x13655d1c9128ec155d391865aa2f1b1353ea2ed5) (k 7 15 0xc33442e8e21d6ea2cc55a77756a95d3468634477292c3186d78d97953c579468dd767246d83470589464ea5eb51f457d05aa4bcc3608b5a195d28ca7b0672136245413bd7461cb46bd1636286609ab41236c3a8aec4ed2f04f978fea7aecb15180dcaf5d8bb52e8f2f60aae30672a7)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, true), (149, false), (137, false), (134, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, true), (149, false), (137, false), (134, false), (140, true), (161, false), (89, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 0 := hmem (90, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, true), (149, false), (137, false), (134, false), (140, true), (161, false), (89, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, true), (149, false), (137, false), (134, false), (140, false), (146, false), (155, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 156 = 0 := hmem (156, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2.main
