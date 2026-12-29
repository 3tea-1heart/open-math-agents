import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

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
    ClosedState 116 238 (0x40400080004000000000000000000000000, 0x15c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x8400080004000000000000000000000000, 0x4015c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x400088004000000000000000000000000, 0x4835c760200000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 140
(br 112
(br 93 (k 7 14 0x26e63a6a354c74d52f99c7c25f335363f5330c23f333553790aba9a98ecb0b3206429fa6a63bfc58d3fb5a666194d354cb93cac48582484c76a9966fc2c8fa6e65858d27ad9966ea2e564ac6fa82459329354d3363c6c29cc34cd6b58463ce56e27e6b95e7fa9ca9a2d33608c3266364cdab03) (br 129 (br 106 (k 5 11 0x1716658d29e4cb744fc57cdee2cc9a34d48429a8d266736930ad6ae268a673d2435926f61) (k 7 15 0x638a730e9a4c8d7ba8afb593f4dd31b0a72b715e5983b91a9eacca5256b7242ab4c8c255d2136459a454e2c2a9d5c55e34d94851611a9ece666c10d756d13575164c98668c6c29b374853b5553348853a6caf29ab0acc8b4f8b1cdd5551d0b2173346d0646d3756c8d26f4d2c38d4f672df)) (br 111 (k 5 13 0x13958c53d374f89b6389168c4d3b4cd0b20e4e49ccd4d189a76b3135589355994ecb30c8598721) (br 102 (k 6 10 0x11b09f8da665788da2d3336cac99a1661cfc95a1661c8422c6f65a168d8cb99932c71366191e85a0e50636d1) (br 108 (k 5 7 0x24f2b26c63a569ac4c235826ac2cb5a671b12ac3) (br 97 (k 0 0 0x0) (k 7 15 0x11b2ac55cd54e6661175d5ad338dcac55a6b3f256273334fe172109f4e52b9993393acc29a6aafeabc9e564ad399d9367f8599572f1331bd3a45adcc3a7230b32ba8a12dd3ad515d14d41265564e54d59b06264cc4fa6b134e4458de99cad9628299b04d532e1612668d1c3468e83216914cc4fd16093286bac3d353268a672b266a0ce636c72165991e5b8a691a9ec2d1b26e6eaad82af)))))))
(br 84
(br 96
(br 82 (k 6 15 0xbed6451504ca165323cb34aa89da0a6b9d2267f83b5d13a19425308f34d2724e9022d4f4950fea08a24c8ee5f92a5d) (k 7 15 0x1bb3d2ed3904ec4f725095a10fb9284bb2b5fe57d6456529144b126656485854a535505592b27dcac4cd55393387723c650a249a84505292ea253e4183fa7ccf21c2ea4d5acd065224624a8ba9e95a28241b34ad3554331))
(br 106 (k 6 12 0x6f29c7957a4e7f94989af463976dd2068384f72b51346762ed2b9397129ab134626345fe6912724f71408c2cf58d18682374bd5364231d4359036aed7a4e5ba6b5a55d55b31) (br 101 (k 7 13 0x28298962a526d2113256bfca489f132592b6664ac53c8f4bd1fa99ff21699212629bcae4e504a154636cd06d8fe61126992266f3ed9a27d4a3ec9913ead7f8ad4e42aa369928536c70997f8ff989214c54abb) (br 131 (k 5 10 0x9c99c9f24448962988fb2ae7e2acfb68a424dd1b6db34339691b58d4cd5ad31316d93b6c9babb) (br 141 (k 8 15 0x141344b1246c695b34dd282ac9621e469154589f44f9126d1084ada2589b46b4d142525555355d4f4a69b5a2a892451cd16a4812873aa6850e754db18a09a2a8a7eaa2c8d1206565d0fb50626619679dce4669ba0fac734cdd336823345d374c22745d3747d4094d1947d375222aaa4a82cd12b4d574becf44f975a22c6ff24d629906d31d9a0c7baaf29ab34bca92a8e568251d41ac8fa58d5922d514094d2a2aca9b915542c644932cd2ed39baaaaacd05221a66399a691e4991327d245a226663b355924542ad) (br 151 (k 6 10 0x4ac9d89a66c710695a72d3272bb095da58d4cda634d3363976ad1fe89a567b1562b5a618e69c4e568f) (br 156 (k 6 11 0x1f55789a7666a62c72742953730e06334c77d8656a2ba93ac7334d389a649b9563353163903be9ec53d8e66889b4ccd4c889a66068f) (k 6 15 0x8fd043698e5104798ecd6f5a230aa2a09a43fcc7689421909b9fe2498ed150461349122d0f219a63b44ba0bad11293a30a8232a6418669689327d0d25d98e4ca4559))))))))
(br 108
(br 106 (k 5 12 0x1f69b29dbd2aaf4a12254d234b08b88b29cafadea04795e941585127d0bb2773958502a68a269) (br 96 (k 6 12 0x9e8c232a72412e8816ee048d13e959ae2de339269514479a6895194799e90231219d0228d741aefbc48a34d46a9494b129ab2240cdb3ed8db0a721448da69ba91) (br 111 (k 6 10 0xfa34a24536428d2545d93e4a89ca04514851b8109568ea4a109f308a227d42348f23e8af44b346e8b727d9a3ed0342ec2c48691348d13ecd0869a2831330ccd23663942a0cee7291) (k 8 15 0xa189cacd72442248f27c35b0868922b0a822112a468d69a08f5297e4097ad1584a12485594a508b3632c2a6d1c688815e8a581b5cb1a2693cacba14a3c92a35e82408cd4f5425d14a3c92a409424909568942a0d347d98645d84cf1b17a282d733450a831314e6350250a833b8dce414329505374bd21b093746e9a1ed1b9c921344a12cc922429e92494a42a0a5f612374d4e4a61426727c89b5cba4e4689b69127cd747c1c29c508c2689026711a27cc244ec4ba8c7a694457a4e7f9af6f5283fe422f4796890249174234a7cf503393e828a24791f4584c21c8f2948a28d6685e98d468392959b3919ac49616351a5e8d4b8b12a08a29cd3522b7))))
(br 96
(br 72
(br 86 (k 5 9 0x6b453559328db2894f3514e4589226b4155561408c4505615366a59049d055155502d1) (br 102 (k 5 8 0x1031f685c84db206266bb4f9b65914e2c8ac964894f85923489459b7350cad1) (br 110 (k 5 10 0x13959976df1626f2b2188248b29f2cc65409628b12628a9c2750299) (br 70 (k 6 11 0x205590a2268ca44c5d934a12292b2ccdb18d74aca723fcd7aecd49bc84899ae9d135486ba98aaaa8eb4b09615648a9aa434d) (br 30 (k 3 4 0x159242a52429912a51) (br 22 (k 4 7 0x16e953449cac220439296faa6a74b1) (k 7 15 0x114990c44194f210c790a94af0a29507210932d12424091329c8a141265592c914890621dca722a04a502859915212945740a14a265994e41a04512242a13e59256814849a22c832ccca33c5d9452a9d)))))))
(br 102
(k 7 14 0x9faca7213f59585392ccac3fa660512c9769d23458a253e27cef3506f93f579a9374d4b2249474a53155667030ab2dd323c9122b4899ab6c2266a959b68189399216559a6284b126489135162645094a5899458a24b22ac8f3fcc64acbb34cfb3b92b4cd3781899234896dc840b63fa6690a62a8a82a53284c5515054a289955a3c89f0de834ac5fca7aaa9a591e532d1)
(br 152
(k 6 13 0x15f332642571335cff4091a3fd2a25532dd26b7d2949a95e5da4e3448152844edf576bcf46b8bccd75ade8c79e8aab1a9ea04a11e5a2ad)
(br 82
(br 144 (br 78 (k 3 4 0x9919193d7415) (br 70 (k 3 4 0xfb939ff5d) (k 5 15 0x254a12767fa6479099654b0b32bcd5497ea539328b256561575554a895e69024d12a2d0f5ad))) (br 153 (k 4 7 0x28eaaa7295c4c4aa8268cec959b727) (k 7 15 0x5da0669926d70cb33e364b91669c4c4e91aff1b64ad2a29e6a1757d1bd354f42eab5a27f12f68a0644c7f9aec440c93256899269f6b83292a308b34d545554d43d4f489926ad6893565d5caba5e042d48b34d07b3d2747da353e0fb93a3e9f4beaa051625a27d93216d349d2365605132b45352048d569994d672c7)))
(br 172 (k 7 13 0x2aca6acca12b494a6625585aa94da3a6a29f474ed359593556c4ca3afa4d53fa693f4d71a486c64394daa88d5d93556bfc33976234a22a8ca03295308f20328d5091258d4728e28f13c6aaa26a353d4095aaf0a6a7f5d95a6a4d494d7449819b627642d7) (br 192 (br 107 (k 4 5 0x2747913e3fa84d113a55) (k 6 15 0x25463886552e8874d53a6e85a4695b131578985d274dd2ad8c4e52b2ba4e9ba5589d3c4f6266e91a56cec154992853e1e85a51c59d05354eaaa4697656bfc2e8c2408f2509ba4695aaf)) (k 4 9 0x51caf3fcd7ae9742d1346b962578f2dd)))))))
(br 104
(br 111 (br 72 (k 6 11 0x5995e2685a34d3427c2106a4fa656e508d253b341a69ac49b4bd1134ecfb40d0ba78992f4622cc8ead) (k 7 15 0xb72bcb3132a6d1c264bd28507550a79b55e24cfe6386227abaa9a9a9e4fa1b43c9f47a1e4923085a29caf31cdb0a2308f2b721c53efe23a659a37a5d2174f98ab42b4953eb024f6621f457af4aa2c45b94e992859a9f)) (br 105 (k 6 10 0x9985e6396611f6f54c3f8f2ff14a294692c4dac7a6ab44acad1e65e993224f8a511e6d25ccd1e55a1b485a9479226812f4953d91349d3b42c79335331b15b29d13569af07) (br 99 (k 6 13 0x1fe6722685a07571377f2447da168186133491a6adc669fe989ec8f07d2456e2aa644dd1f9da5624d5393895a6455916ad89c6c2b62659cbc36a9ad5) (k 7 15 0x3541633b4aed25371a48c6c93a7e818922272740c97558af40dfe24f5727e81bfd292ad6e4aca6c0d3336d1e29cab1ecabadd3213e27ca522cc24aea67da4f570921a89f4c95a911223fc9f56849245337b29256eab338d899a1648c4c9fb6cfb30e0e44d334acd39222b499bdc6e5ecd))))
(br 88 (k 8 15 0x99b5453cab49cff3e87d2b4da4cc99506622b42b5967da6639a06615288d8c63595a39bec9cacc93488cb256d5264912ab1c618af15e89a63392676333aaa099ca954459f4b09aa4ccc4614f8c70f33118e610b43f9666956881a171322663cc5270ff81a4263a4c3ee727313b4c4ff81a424aa6c33e627f88d33e26938a7255f699acc4ed6646cee44d1b458733fd7a9092ac348b7c2f4aa1689eafaa6b549c93edf0f24aa64fa1f4c20f2b49f53331d5a1f4ad3686a9be839f4952642d1043e92a4c957521f44c8f2bd1aa6d18e30ab6621027f98ead52b4c8da667f956698ab1cc8f9a88b1cd294bd1b116b730a49a3ca48b2999588f3fe42264df1cc5bc3b458aa8d86f37ccecb42c89a568da16931968d8ce49932ab63849aacc71feb7137a6a3c99035265223fcc756847a6c8b34d3edf14948aa2cc98e36c6e06cd) (br 72 (k 8 15 0x85b7cc720e52b346bd74635be97a0e5ba349d04d1b48d275be31b61506368388d5bd345e9075351a37d9a490494fa422dc8f63dd42dd1a1c94a2ed7a18f7110861b7c66a3d07348bda0ce418e6a2c8da2ec9b6384d45963a068d45845b7cbb5eab430c7b5e94e4f86e9ec476c46ed456159a6242e4222699926b72fc6eacca527244d7a22cb3188b2a4ab58e42cb0acc20df64ad3959a16c74e93946c619374e53389a62df8184fd1b47df6819b6ff294bd8e64fc9cc34c57646cdf4e4dd5056153427d391b7495b90336c9f5d84da7cdb5391460636a68a7c291b616c2590511f49d5b9395354a53c859a99) (br 68 (k 6 8 0x1fc550aa8b25c58521ac94a9d1215853abb0bb296421be9cc8541a4b3441996154694c5be37d5e4ac4793a4fc842fdbe8dc0d9aa1) (br 64 (k 7 13 0x176bd4f4ad23437ebac68df9c834b1cbb2b25eb7d5a6d0bb208d52b4d22aa741163fa955aae9ba46d074e4bd1346392e7d2a8ad3c83ec4c4f9a656bfca54e86aa725522c79276061548726d312b47d6f8154a539a72bd2629c9f4ad0731f5fe52a757699) (br 60 (k 6 13 0x5eb4c8b25c6992f7f275034e498cac81a823fc7d30c9b13aa6a964217a3ec8662bb0bd288c2ad20658541a4b3456836af521255035d93a1b4955786d4cc930fe99c0d9aa1) (br 52 (k 7 13 0x2f4d313e5ea722f456d44a2b0a74a0956a4b345689d5394a29c8aae92a610c75e8ba288c3310bd17455bfc4ca946a94a610cba6898a96725e9be6d08f3690ead638df29cad35d3a27cc31ab0309b2755a39a5e559166ab1d5e2f53d29a4ee72569b456a75762e26d1247f4cd3f09945cac5594a21d5a479326fb1c6f8c78dc0d9aa1) (br 48 (k 7 15 0x27d2105d4e54a085c4d16468fea5568a54e49f20cad479aa4cd6ec70ad66c0c5f8c356b7c6a88b25472af15a2acb72b42ca7a56a958e4b85694ac725c8b818a54e8b74c4ad6f83d635634ac31e6e99a5749161a4b5a616a2590b7418df41d3e95c859a99) (k 8 14 0xc705118aa29cd044a8bea54fa44c63a0769545395ecc42e8fa1f44d2969a819bf2128217f29c62208ce5d16e5594e9b9f642d685354a538cb5593724c84b232cdf4e692cd14a5e95118f5d2ccbd5243e99a314e6821f681bfc2f482a530caa903288415269acd0596d5bd6b54d668c6429d05ea9ac74c8ca264ba5754d4e4ad08f2b4569654a4d9fec740cda0c34aaf54d0a74c974651394c4ad4d9b5be1b55e2ec7f4cc4c86d065172b06f924194fcd42ac8f458db210fb529561b55a47843ab4936f8594e4268aa46d24a8c85314cb1c2b5be1b4c78dc0d9a15e6b97641041924d72e9aa550ad63a4281b353aa1)))))))))))))
(br 112
(br 108
(br 137 (k 6 10 0x17f57e566bcf446da99598ec8cb46fcd46158e27a96a04b39591d5f46d8189ec0cb3616e29ace42658e4aa6b41) (k 7 15 0x1563892b610e24a9868bc6c40c9f5b983370abad8ab53881adcc19bcf490ad231cb096a53aacb73552f26c2a68b29ed65aa2ebb959595052125f551aaaacac8b16e4c9a7889aa97aae6613f8896f2b6189f17655a66c72673f2d6c3a672b08b95b0e371f15e27d7e6b85392a9b9ab331172b599364ad33618c30af61c5e3707))
(br 156
(br 137 (br 154 (k 7 14 0x14f96afa669c42465ac6afba925a669642cc9f5a9022d5424b98e609c50dfb4ac6a9aa25cc6fa7df4794e8274d29f6685aaea43c831649f66a84a530479c6de4ba8b2b8afa16aa1163ca99e286a63ca741a53e59a06639f6f39d182dd) (k 7 15 0x98b7c1c5a923b794c41c4d2190d22909fa99229923a96964b3def0a19433ece9ba8e9b2ff3253c6fa9ea0d4ee2c70994cd4f6389953ca7159b8b33336082177d6258d4f569a9a5e9dab38517d42d3b536f2ace656b2b2a698a6e38af231cb52c89d0e8c72746233aaaa078218d4b56b8536979355534dc9bb7c999bec7b897316a9b4af3303)) (k 8 13 0x46cb32661cd3387a168db1c978fe87aec2cf214bd338199629d3353cc326eb09aa31c9d4cc0cb09824c9ab1795a360f2be8fa588b1286eb71484999885d98263dc45d964819b48bc6e7add20630c81986a729e8b9868d956dd32e5629a534da40c0c24a7d219b89bc0d2f46c9f4fc5d9825ac5e7ad7256908934d5214ad3626624d6a57cac95cd49bc855621f2b48517242df658659be8b4858625d7f32d3726eaf37d6707))
(br 172
(br 76 (br 93 (k 5 11 0x256277534ad336392b4cd668b9025b48990c7c90a0731) (br 72 (k 3 5 0x1074ac8157521) (br 65 (k 5 10 0xb307a248c2c74849710290a74276270337c90a06cd) (k 6 15 0x4fd034840ceb36081ea425594a5bb0455458f2376062059a4e96b2b2aa6eac22cd1740cdf0552762681b1cb5c28ab44d0316ab326d0230ab69031337507ae8b54a91f40e429f)))) (br 44 (k 7 13 0x1829f1bc639ab4f33ca6ac288863b2cd5958df1bf559998631d354ae371f0bb609aa46dbf3d2062571b5ab5c4ae22609aaab888b067add05598e81d5c81c6d82166c1244a76a99631c91555be29a9ea5ac137d6b130b34467a26838aadba2672b32d1b45cc3669214d5bf07) (br 36 (k 6 12 0x9fa2e81dc498ac29ea0448977351bb5d4844ad3520d5622c91599114c6428b89acac8facd211968dc5d5d30d7644e065c4815752140d136f92140d9a89) (br 28 (k 6 8 0xdf2aa98aeccd0bb25666ab922c110388a6321206334b5958c1274af418d5584dd48852996c1182b56b8b0c7cdd4c57679) (k 7 15 0x40c234dd0f5824e9036685fccf8dc4d615acac6093a5799a832c2910a546d1332d824e890d35613056ad71612863e37e62bb1ae6f8b332d1b13e59a42a09868baec8ba42cd37e3e44503284af334609aa66c7dba6e51113e90922df28490b360e2ad032cc5560648b7e26891be484915d9036695d254489ae5ddd483866caef29ed346fb54f229)))))
(br 180
(br 68 (k 6 10 0x30d0b12165b34b3095c6d5f0312244d0b2cda2aea4281b7c5988db2e562da7f9571f4c642819ae2232b40d2147dbabb) (br 76 (k 7 15 0x39cc54d4b6562acff89a16d10ab95a16812572123a33a5648913408cd245a219d1b5452a25761ae865c7e42c7113668f2459224bc0c68aba908d124606df13e4ad5d484ce48ad46a5614ae3e9092198a06bb) (br 36 (k 5 10 0x9d2ac584d595a62bb1611c6366f93188ad4b10b0cad1d35c915a93a4c5763459a79) (br 28 (k 5 11 0x1865acad4f41d554b48f8df83d8444d8f414c416640ad4bb95a0647e425866279) (br 20 (k 6 8 0x37ccb41cd520e6f9761c56b312a2aa9ba2d4559892b2cccb83c4463aba9a9a34127aaea6a81a4295a6279) (br 60 (k 6 13 0x61abd338396e4ad358dad4959ba4ae3689c0ccb0813fc9d879068e922df25665a06cd23e98aecd5) (br 106 (k 3 6 0x98a26c740cdf262bb) (k 6 15 0x5d42ee748fa62186b53350b839be65d849ea0e20e5db093da0d3483a7a42ccb40ec21be81ad6627112a28f2b4cd4b8f8b568a9eaaaa2969ae6e8df2ecb515662334df32e0f11))))))))
(br 76 (br 196 (k 6 12 0x11341d1f0b221f2b83a3e6ed841892db0e64608f231ea28191f585be5856a9504d1f52266b441bac727cb231d2a41e7e24e2e68d0463a066f96a1f479335a25dcc48fa56296abaa76d5d66321) (br 212 (k 6 13 0x2daa0a22b0c7cdd40c5e69aaacad132aa83af295a2298e1437507b0a835d1331fd0f608556392b4c53d5aa544c51342d1b4cd9a4b9138193144d1f63922d1) (br 220 (k 6 12 0xa163a0e8b9a34120f6112a68a0731147b0b032b14796aeaa8c44aaaa32122683a56546ba4c6422aaa0b349731da379) (br 228 (k 5 11 0x8ba42889a2a0ac31f26687c1c476c290cac41ccd48656689bb791a281a5713) (k 7 15 0xdf35440c9733662dd09097edf5357631d174859637ccb53511998c7346371f04fa3e0d64fb35a34d4746591aa9d54b5b096132cd53457d55662224d1445854c4d590cac485824ba1e4e96d285614c56a46cc366c1c9397598b0214298b1cd1a0c4cae8c14aa62909174848dcad0f83a0627d1d43ccd19b3141dba23b3d206b3aa659d45418984466230e0e89b349731da379))))) (br 188 (k 8 15 0x43cb746d072264eb7ca8a4238b346e99abb09f19d0f839ae4f5ba2cd3350626c115147626838df304cb1a31341e1e40c90b05ae374659bf315d8c12628386bad50f334d5688cd65d8521959e488a8245cb3a892b4c64240cb345d0735c4f5832b20e95c85413c8a46099a3692b4c64220eb555d0f21e5da2e6bd04ba8db31262a0c84f2390cd31dba688c12d60e1825ad851131e562d4c1504c7899645d99a116ab2cd825351b41cc1334df308ab96a4a9a33d5353520f51196ba86ea044560cc49aa2e60d04f269) (k 6 12 0x5851122f410c1244af958af83a26a0d744acb75da06445be669b4505514c5116091340dbe9511b42dbe8193166b44a69518fa5698a2321)))))))
(br 108
(br 137
(br 164 (k 7 15 0x11b3ed530a146929caad26059150637750a560487254a18d88d885a9ba88ea571bc49749b9fe638d12449e96ea18d9c4a094248891506368f26e948d119d2b17e8f98e830e6918da64284af2cc91b1aaa4d5414f4a0cb5334a557879374ed1b8eb7c2f55d4899d5b55d4f68e27a815c471236a12449dda63a15e2bd225092dbadc656d523ac48bd674cac753dc09531479badc8ea5aa3b56e24f54339) (br 160 (k 7 13 0xd52ad29059c2aaa9e952bc99a50d4c3570a2d71d43d475569eb985928579a991d6445daeb1c474cd4492d2c939476f22b31d4b76a1648ede73a4e45d3055dc8939474c1aa90f4767adb10f6fa5e83a364b448af45d08579ba8aec753d5e58251d0f2449ec7532d10d7245478d8d743c915b9be3033d4b4dd564916095346e7335) (br 156 (k 7 15 0x54c4f56f2b40cb52646b8b2bd4d44d55b52d53bc953ce88f2de7a088d52c8ab16e55a3489374a916f3d674e3710bd2d60640cdbb8e4408d264cabee14e2167852c912d486ec0cdbc88819b685e46aa9113d37656a9a06549799aa84c2af24ac6bc0cdb22971554b212252a359d5f52d475022f28d12259b766ac1) (br 180 (k 4 6 0x94a5ad52aac8a538106f9c6526adc4b6b22d1) (br 184 (k 6 14 0x93afeb75d4fb37d0738b12234a160d54167524097567542689bb5d4d496a8e839be41d4b2d683cf5476aaeb59) (k 7 15 0xdd5b495d48e29a895a066da25a9081e092a714d49ae86b236cb340f22c1332aaa6a68535aca7a56722a128ea7848a3aa1123a9616bac888335d1d244296d4baa0e60d549e8daccabadaa6aa11ab91ace04ba9a166589b6a6ac8b4427a9ab04a195aaa6ba3b79))))))
(br 125
(br 106 (k 5 9 0x91285414ac8d8a16392d5753d175522a4a76d84ee92915857aff25694a8327) (br 111 (k 7 14 0x4dd0b1554e4e640a6f3318e8d9614dcbb51d5546e5213f932868227e432713e26d279498eaa929a397d4b5299ccec1932853f3313e579373749ee25c50627caf2f4a714e83aa84fa22a52d4a72f4c7a3824e7e9f15d9ba0e99a4f21266c724248af5760e631a7c8325cdb1354f97abbb1bfc31d4a485395396a22d5ecd) (br 96 (k 7 14 0x485391172cd59b18a6a7a9fb8aaa22ca14ee5627a815c4a6c86725dabc234dd57a444b54a5851bac941488b0a34dd536422451b94c9c2429b9cd832529bc0c834f93752896ca53749b5c64ca6a5a6e9ed7f28eaaa3ebfa6f1141d1b4f8db29d2246dae48490a34814b576ff) (br 131 (br 56 (k 4 7 0x27c65244ff4eccd12139926d7) (k 7 15 0xc32cc2665f5f48b334cf110d136dfe9ba374d2a69991b619ae2ce9e9dce48d9fe2546197c46a848b2529cceccd338d42ed8639aa6998c3598fc7f99a39aa6498972ed864eccd99966491293fd1b206da2eeb62a5ba1b6ff4ecc34a94c949fe1b67354c9330d332ccce5d1fe17aff335763fcb353d3e99)) (k 8 15 0x4846392e4187a4891731d76cd176c305a93f61b1af2438512c248d6541a684fd64812929589a6e9076114329248c72ed2b17e5d94e39a44504a17fa7d32334d79c95914220d84aca04d110f2928f41102a0ce45da8e95a72106ff4fa64ba244a114481135104bdb090248d6463a2e9fa9b4110f294e4ac937505396693e4b5294fdfe93a64ce18e489ec5e94e5fb5caf083509a248932266c2cd14dacc9c6bce4e31b1162bcbf25ca929cb52459a27c917f8936b9334ad3f106498a581b5c9f96f5869eadb3495a5248b0c2bd1b5fd3eaaa8e489aeff3d86da429fbfcd72bc3322c6eab6cd17e5a95e459472fc972a4b52459a2bd036b9c4ce2fd1f17d6d1522eec6b6b3461d3c9f1064f9212a57648bfd3311)))))
(br 131 (k 8 15 0x4acbd129959172f63623a6ba76c1cace61af2b4988db34656429fbfe66bb13288aaa5da728789ea72acd4d3f4a44796e8ecde562b2b0a73172f5532c294cacd18d929504d19db0c5792b344e64dd4f998cd2bea61be631cd3627c94a729588d1de6f1d35d270b0a98e9fe4797e2dc9b1378e937668bb23c972fdfe73b18cd276a52429bbfea611e7fd6c8dcdc48a54a7618914ad0f26e3894f1d2b6a9a6eff49b6c4dd291229b296762fe9bc2d2b8e887cac2ca3f334ed86b312923d1b61941485394a51b8e89b2bc5ea42bb475fe4a51b095b09fe8da94b526daed3) (br 143 (br 136 (k 7 14 0x699365b96a8f2ad3746c418ab5d923591414dc6fa6ea0d8591a6933b6935be9bb271364ad874f0bb20da66193d4ddb62acb72ec9129ea99a36399bfc29f6dc0ad2059d48e2c8db69a4d6c24ce42486b24ce82cd1a6618b1a7cd118669cae36d7) (br 144 (k 5 8 0x264d725e7fa6eb0adc2964e2edfe6b9bac10bb51e76618bb33666df24e34dfed5) (k 8 15 0x4f435523912366f9aaa112252a3a36d357f9aec118647666614dd4f54735c9e9ba60d563646ca9acf554f69a52d1b9784ced6a69a71d49cff6ad0495a8253c53ed6bfd64ff5d5aa36cc36fa5f7128227b416fa5f6924e69986669aea784fd53b59864d6831b12b45daec137c95b56b3611b6958a0a6c69a66b1bfca9a66b19634d976cd282689224796ec32c62f586698e2d78d89da1ec353c99986cd475be28469bfd4f4ac69c75ab49))) (br 149 (br 106 (k 0 0 0x0) (k 8 15 0x16143c9badc8eb04978c3b0a3660ca422ca7a530f2dd861823895f9329aaaa6a166a596add0f9394d16b6116a54c852914a3896b350765aad2b0b82c6ae690a6b7966c444a4c7586068794b26c1c499bf86a30aa6cd13663a971d8dd244ccc34e56e978cd26b27889632bd1d49e362bd1d60b74095b0a3c24d7334d56819c5374a6220f6732ed0308f45942c325ed3156699c6362529bb070b46c4453994a6e1373f2fe3703252279a23b916c35b881cdc8e9bb29252bb46c27ca78db4d82d7)) (br 104 (k 4 6 0xa48e31b4bc39a0661c44c1) (k 6 15 0x40cb09175353fa08e31b1038dce52f20690b0445d4f818b761c445054b6b9fe9ca3aaca4e3fe669d9334bca0ac29cc6cff2229cc0e6e858444c19ec0d0ba78df42c48a82b08995867b1b4e692dd)))))))
(br 104
(br 148
(br 125
(br 136 (k 3 4 0xad4b460b5cc3) (br 131 (k 5 10 0x2b42b56a5495e60bfc57cec4ec936fa371d35cc3) (k 7 15 0x2e2aaabd2731e6ea8a82a3c746b8cf1ed22ad23a6bcb49f8ff28f1349d8e16f6123b89256ad5a955505334fd2b60c6c93ab68991d2d2a8a3a554bd48ab448e742f4ad48a6456a5ac1bf93b42d1356d534fc8ec6f125c55551cad13256a44c1ba92715a5ebfca3c76c2df09b2fca12b52217e916391349d1b35cda5489135d82d5)))
(br 131
(br 105 (k 5 9 0x2daa7b5c6bbfd1306b976ba56e5425cd72f89a2654e89b342d54f56a264a97b31095258ef1d) (k 7 15 0x879af6d2267f9af5d244aea8238aa31dc482bd2db4c4d330d2b35691b4ad532cec288ad49da26aaa566b887d84859bd778e848a63351bd7756867c4cd796b044ed1d85848ad4a72fdb6277134cd66df13337e162a6ab8d825935a9aae2626e7318ca3a6b136db3412561265112b59ac3))
(br 137 (k 8 14 0x31c2e95a4cda46696a352bb270b6c7662c11754b58e24d0357982d52c62c97d4895a87a3a4b53526b4f1b737206a99b73bbf860dc4a4d8cccaa2b4922669830f06d2e93eadbab7c51d71adb7651f365c7169d9414eef615ed52642458ec1183a967579ae89ba6267d454781869d3d574dd474c65651ea72f3522a8fade86bd74adcaae68e8b4abb47182a3a7753546da0ad676d3472a33b507224cd3b47541bc95728f5333e931b) (br 149 (k 7 14 0xfa23cb7668a92d55b112aaa9a972f166c1354bf922b492e6388eac74b555374fd4797857abb7f33d824edaa585695f555674ceab457e92adaaaa3db6230329297a8e9f8d36b8a4aaacdb192f4fcd761867d255d5e5558ec6c1a86baba8ed858236dab0b) (br 141 (k 0 0 0x0) (br 152 (br 133 (k 3 5 0x5397ea7b7c8e97ad5) (br 147 (k 3 5 0x14f0bdadb6d4b2eb33) (k 6 15 0x63ad24758228e5ab357d4fe222b51d51d0f6fc0c81b0c87b4c5d606a99a640d3530d53abcec88aaf33354106b3224ab98e5acdcbf81a9f2f09da676d5693f3e87dbe95737d338e97aff))) (k 5 11 0x1a982258b5889ab034bd272ac49d036096a6ac2cc3)))))))
(br 164
(br 106 (k 6 9 0x44ccf244ff0b347e3a47454dc547898b340d137f856c4d0b98b1c2462698896a6e99c4c22d3ba7cae06af1fe2dcb38e8639231d89a3e4752d1b662df) (br 111 (k 7 14 0x10b45c8bd4c34cdb5eada8ebfc4ee0685b1c46d9a13e48ccd3f485fe486768ebec13eaf122cd2c6319271d4edf63ed3b59a2e28e96a773181a373728e8ea773d11d585b6475f64ed61475a68dc7ca693753d7b55d33246c64dcff29a44dc53e29f5f64c4fdc55a2af37204ff18f1b8e8ff25b5355e1f13) (br 136 (k 7 15 0x2b53d0d395b0c46d066f48da7d7b2afa721f631a75eedb8b4fc9b98f770b0c0d173ecaa9fd3e56cd0fb1869b9f68dd8d9a9ec7c236a3a0d9a2b63e87bfc8790346d1f36d9a13db1aacdb27afb27b035a92b69b5c15b6d818ad6984fab58e5a9ad5b4b695aa92659b31) (br 141 (br 125 (k 5 10 0x322488da99b346ba2651e3ab51fec719a638f2b709f2056a638c75b9c420c914cd9a44d8e99) (k 7 15 0x2c681ad481b34c3066aa6992f68e36d472f4a75693715e5a9a651d8f3d33d2d8e8589b6b5334d36bc4ca985798e3512c6119ad34f4cf8e8cd34d8634cc36b8b51834cce6cdb18bf63ca3aa6af4dc9aa96b4aa75f33e272b13e56986959ae27b478997b1b533668d715b135a98f1f)) (k 6 11 0xcd63cacff0af6658e32863ccd1d7fa6e67aa7132c64b9ae9f8d344d8f1f26e47732b7ac22aeab4dc8fbfc819fe7da3f616687da1f575bcff2067dd855e44d031bd3f42c37a1657a7f4d5858eb7)))))
(br 84
(br 144
(k 5 12 0x8e974cd83e75751c483a574d29a9919ab685a8ea9ac112ba6c44d5)
(br 136
(br 196 (k 5 9 0x3e8c356cc44c47d5b56956a7aa0bfc4c6dabeaeab4a82cd) (br 204 (k 6 15 0x12726eada8f6d2dac6a7f951adb8b1a6193793cb41872db8df45c66375675856444b44ad2d4798da498aeb4126ec8a3f4d17f6c6633d) (br 220 (k 4 7 0x14d555411350ad95d36da8faab69) (k 7 15 0x16d0ff54e6b0725b2b47c47f234d55456c7d334adb8aab31504a6a6aaa97d54cc73fcd505a6aab66230d311f4a0b357d67591535558f8b6aad4f30cd53fe0e19a61cd541555f769131b8866a8f314b6d2ce91f4df0ac89914de9a9ef64b48a7a6aa5da57598a82aaa7bc9))))
(br 152 (k 6 11 0x5d02d8e99b892b4479fe44c9f2555627c912d66f0723a23d410d42ea64c12b46215a48e9d4f2d4d250cbc15b1342d8e6d82e9431d4b49919582d5) (br 149 (k 0 0 0x0) (br 180 (k 5 9 0x4f4b6ace9e9a9295638faab1b056d0626aaa7b2f0ad9aa5a2b49f43c91a0c1cd5) (br 184 (k 5 10 0x25aa0c1cb68952963a333413ed0766b04305574bdfe32aa24788727d8ead23a489b6a8a06d5) (k 7 15 0x46cd5c2d446ae4427cad43d1d5b555a8c1cae97b49c9dd4d356555d15a4cdd48de16a31311ba89aafb0ad2c54126626aaa6e9e9517d8a695b915b5554f4fb609aa4b5372aa5ab234183e64c2aea4bd07aa841d9a9f2455d1b489ab50f4f466d547da0e89b6ad4c76a38925e9a8ff30d0f2951da0896a829f6350f474d589aaa41e6e23b1b21ec13567a23b1b2b507355f779)))))))
(br 76
(br 96 (k 7 15 0x181544913352d0a0c7712a694166d556d0ba8d951c4cf49ba4e9e93dc4a57610ee174912259966a4e294879ea5b3111d6948eb138d676c2a0aea21c4194ecdaa96123a9ba567db3b89b6aba19b2b53d1fa6c84a6a7b112a296ada47eaab0a560d4cd4b66288ea44ad5522695aaa8343d9a4c4cd439fe44d2b5554b79) (br 72 (k 6 13 0x554a0a5aaeaaa95a1f695b561113217696fcc4979871fd2f6fc841ce630329ede9134aef63993ec7) (br 60 (k 6 15 0x23e9ea2695856a56878cfa753c732d2a7cbe6220e42d30876fa2c41a8e9595a87a5c2268eb7e6290c0cb1a8e8790f102878ce95e9d4f1ce62968b0d063aa688ea8e7f15a8e96ea2cd) (br 102 (br 196 (k 5 10 0x4753f4bc4dcc76fa0e979133153487c84226df46f3341) (br 180 (k 5 8 0x56cbf29c98a43072fe61c7c93a42fb29a20c4d29e625fca790cac98a5aa696754e8313) (k 7 15 0xa9b033147495aff4d5055515acda3aaa9133eef663d441f6aaa8a224bd31b08d324c842f7615e58d31e9a8786fc3cc798889b1c7f43e821fc89a9ac7a888fb7c53a6f07147b0a831190e64ccaa2665614be8288f24a688798f995566218e8ba1f99a083fdeca9d5cc7a88a8cdca790ee48fa6222799a087f31ea3a9))) (k 7 13 0x41d1b14f111aa19e5e5a5518da223551139b1c8885d4b51d1358e5ea2c46d1169a1e971116392e45c0c9eaa61138ea1f3d1f755616a2b0a829093d0c7a9cc5610fe45a1e63d4521447325845ea3b3144752df)))))
(br 180
(br 60 (k 6 11 0x9d961a0c1d4f15a389aabcadb131be8d8d337ec31f1aaa8cf52b27a2dc58b7c922dcdf2e8dfba8d337ca99fe47102348a2b512b40eb6bfd3d5b3114d69a062456a2d56e6f9ab21) (br 44 (k 6 14 0x5456a48a1ead40c26c6d56a56d333444e82a7a7a8fac2df2663fdbe878556999b070922ea24d509f668aa44c4521) (br 36 (k 6 12 0x4c4911b4654d29eada2b662b50df988aa97226caada9ea0e4b57541cad98b4c898d598b1ccd0b32c5a66394d5a89f2d59b1119b21) (br 20 (k 6 15 0x26b2b47c3486db6d3497d5447e9a13b53d5a6aafa690ad3499b2dc292f49edaaaa7b510ba0db6d3362231dab3115a87ace2253bada9e2b5f683a62262699ed0455a2321) (br 52 (br 136 (k 6 11 0x8fa0ed30ad98aaaa69f703262a7a9a7da3edf23e7db1c29b354bcfb7fa4e2b662b50fb968fb47d8e5514d95a9e4d60e7d92b3ee5a47e82cd) (k 7 15 0x35da699cbca6a8313122638ad5050331e26aac6c5356d53d3b4b43fd1bc2d0626b0b7c89cf45a99a4f541585befb25ab6a5e9d856a9ab55849115683073552b07faa65d2d561245be1760e53cc7244b50da488ae4798edf11e55c1d5a43cad2448931dab31)) (k 5 9 0x669c45d0ab7da57210df334bb3112d5346d6994d3ee066f96b11122d5))))))
(br 68
(br 204
(k 6 10 0x9eb6ac2e24334ba474cd5e583412a3710b5a0d841836154541c4c84b08f6ba8ba41d1e37d6e6253d60cc460ac2a8a06d5)
(br 212
(k 6 15 0xa8a3b790a5476f2c8c4d6d53d5526abcbec336a2b8aab1f3124d63f614ac305fe55897d6d1e6acc44cd2b4c51fc4c84306f311)
(br 220
(k 7 12 0x7db36f2c1354a514a5e9aa9125e9b8d32d67adaaaa29abadb4cd092a529b1d356f35120e9e951244b57d90f8fa57611621a685b7d070d6c234cdf2e8cd625826acc4185a60fa611555e6256a5054d3fd956258311)
(br 228
(k 7 15 0x3136d183555d4d517a1c48ea5a66b0575349aa4750258d44a8982ba9ab7111dc49354745463ac6a7a6697b8935663610713c922174cd5e5824c4916ad043350334cb516ab737cceb0713210493067a9694b11)
(br 236 (k 5 10 0x9123adaa7a33424a951dbcd444756d83a7a625517da3e95d841747d3359d2f71321242b698311) (br 196 (br 136 (k 4 7 0x6f42555b98cf56d484c1) (br 144 (k 4 9 0x20ecd40cd32d483a3f4d2065aadcdf33ac1) (br 160 (k 5 7 0x335b52d45e9e4d50d56f8fa2959a5aa448eabaa685523a93255312e86925d9ac1) (br 206 (k 0 0 0x0) (k 7 15 0x29427c912d59aa68da8ea7a6935429492608aaa7ac1349ab311820d598b231d1b6a3d511d4c5be4c5a6bd17527b51354d234d7b711354bd9aae97a9ea3a3aaa8c745d26e9eada7d3346f9a63caf66361))))) (br 144 (k 0 0 0x0) (k 6 15 0x83d84790692065a2e99ac13541fdc5356c6aaa3a24834b36ae3696a1ab314761e304d5b8d44334f26a85d4b54d12e50b3583411a629a3e9855e6556a0bb3d26243cb58311))))))))
(k 7 13 0x10311d43dbe8d8cd105826ac4c8793b8e8ad35c7d47683071068e856b34c1a0bec504a0c74b57da0f614ac5a8cd2d61e55c973356e34c56ac2b5838832f45d5d44dac27fa6ead6f86b9743d102cd29e5a8baad60cc4585351c895304b528a8321)))))))
(br 136
(br 107
(br 96 (k 6 12 0x2b4b56a531154915b428f2b47e3636d036a9fe90d642465690a6216a90c0cdb32c90bee6e69ade16481244b54d6373913f485f65aa9f29) (br 88 (k 5 10 0x22f1b24c8330c6693ecb19afb25223cfb1c56a4bc0c5ae068d9f6af09f95a06d3) (br 105 (k 0 0 0x0) (br 68 (k 5 8 0xb76da442b43d1f522b543c5ac0c2460639926af) (br 87 (k 4 6 0x9ba53032ac9b95624652fb16a4dc8348a531b) (k 7 15 0x272a4bed1b49c95a428b92b45e361232b46d026daed0f0ff369395ed3148829e499ba429f84995a6349292695a52966c0c61a0697041335f6659764ac9bc6ca4bed2222c9f2dca49499b92d98a46060d33d2b5312924aa4586b5))))))
(br 125
(br 127
(br 84 (k 5 8 0x2529bab52d135669aa6d98f6d0ad6395e5acf45db3a4e9223e99b49) (k 7 15 0x1590bba68da3e91a6e99b4913a9691a56ca44cd8e4b9224e95a27ec7484b325576176954856a4859a990d237692948ad2ecb51b6cd4ca045a95e8904a66adf2bcb54fa42293335e499a42994a58ea118e5796a6695ab111f2b5b663a42c1))
(br 97 (k 5 10 0x1072b4b167996b52064aabc4dc65d259153d6d54891264b72b6066db34bb) (br 102 (br 182 (k 7 13 0x136a7d25615349b8af236579ac5496e37a4cac31d32549492a66f21095923752ed7158d1b2be922669b331595c5914dd52cc962c4af2b48a9665332d0bb51d331478dac2a9e8c6ba4b122a491b4af335) (br 172 (k 5 12 0x8fa4295e14244bb58cdb999529094d57ca6c6d5395a834928296de4a6a4296a8361) (br 187 (k 4 9 0xa39614856fb1d2579624a7da44ae92a9) (br 192 (k 4 7 0x644c1585791395070ad6b325364299) (k 7 15 0x2e2a0aa22ce14958af418bf2d4b74892b5bd2145cdbb196167585408832dc914ad63491b660e2445cdb2574f9cde49cda49ca56a39992a385524c2c86c6990c746f52e095166542a08cf2bccb242b7d3e92136832b722a912b51cbb092812c4b7a6692bcb12b4969504b1a8e58e5749645538b))))) (k 6 12 0x4b426a6950ce5790df34d256916eb11029092ac105bb1cdf4884ab758258ca4609be8903d9b52d274ad63982a9))))
(br 131 (k 7 15 0x15345d3f36c6daecdf15b0a4a75491258b4c54d6927e6daa290d670a2aeadce52d54494d66f2c895927c536b2dbb084a6568b4d46593655986a91769f2b31726edbb6b34698d361abca593712266d2db65848f1a6a5aaf534a4d59586aa532b13e48a6e9cac6a0976abc5c4acfe67310b3998bb484b36989acdc569a75352d1f6dbfc24298b2e664fc9cc85874f) (br 143 (br 102 (br 84 (br 152 (k 4 6 0xcb30c4fa1ea3aac65b1d37) (br 200 (k 2 3 0x87cccdb) (br 164 (k 6 15 0x18357f0abacad474d5371bd3f0c795a8e52d0f99a6f6d5dc2f76d536569fa8ea0d64ff256999874f) (k 5 12 0x53d33a6da52128e9fd64a3d454170428f6daca6aa8a825b6d2c49c42ad9661a859d)))) (k 7 14 0x1333052b2a2a6a8e9996437d4222ecb31cdf2c8a796a9fa7d17176c73481bcad1b34ce22ac9334cbb409b636cbb48d2495a42638bb48da42ec9151e82a888dd0416adb34e63595450214f98caed25a52f27e8bd34b236c0df464f91b69cae9234cdb4ac9fa83590accaedb4918f854ce4299)) (k 8 15 0x2b4bb43c8d8916da1edf0ad54962d3152879a76d0fa18ea92667a568a5b4d2b36d364dd861696eaec9b1126f96a60b6cc348cc44d99661d3c2a66aa36915d96a46d33639a6534a560955266a79876d0fab6cc5522fa6ee14952a52109d54ea5322d4c711b6f96a46d8e9130a2d52a6156d90a64a68c75693aa9b489b1762a93a6f936991f4275336918ea0936a930f33271b665a36152489aa56982db32d7617656b6d6a0db2cd335346c8dad54f099274b55dccd8e09eaa4b120cbb554be52ecea8d045d8a9b892fb18662ecb1266fb3330da6ff)) (k 8 15 0x97b349b53c5855b4e54d09dbea52b0d3d9a4c56353d4b0f08726d3eb1a5f1b052964b5608e22669f23d4f43d3258850a1ca544887a9e99226d22d36d4b521564669ab3155444a62a554c9c93a2e4a4cd87b0c62c609132b81891599294ac8189995aef4922f59137819974f668cd2646f99b392c6bb0db43d9a819772b618334c11a6b2449332b93857a7c917f84d98649334610c736cbb3489fc486f97669aca4413f0330ccb6f92e66ac4c1036a84711f491b8a93391426dca431a81669226f9824aa6662087c0e9eaf46c4cb0c57bfe7add)))))
(br 96
(br 148
(br 125 (k 7 14 0x13f42d3337d0725663a0620690d84712249548c7441d5f3b08118e40aba90d85222ba90a46ea659aa8dc9c2fcad6391b4e6066dc4c9f827d636e9773f36e0e4fc9faccc727f21b0a36ff02e693cfac641cfd3e4a9b62bad8903614e606137b0a730344d6a23b374fd3941e42d7) (br 131 (k 7 13 0x1ae5dab248a6242ccb14e5aaacbb26637a253e33531548912bd673513e4a976559a659cfc5396a1a71316ad7ae9350b32551a67c4c66cc6672b048b34ff99869b36a72126ab09ba9885863a2693a56ad466a66fe2d4df1bc9646d2b3b89a9bb13336a6db) (br 137 (br 154 (k 5 9 0x675790a8ae2ad2fc6390259d3dbf7f2a6a8dd425a6ee05955670a33496e06f339) (br 109 (k 5 6 0x2a4bf4acad17e4ce5656b1caea8255d2799a72dd) (k 7 15 0x244b38aa9228ed5d7f11a54ce497d4e9e4b55d5f898a055ac72a611b574bd1b54eba155564aad749546d5d1b4e4cf9984aa353213bacadb574c5395a8cf53cac9d8455748db3a9caf298a04a9006ee4a85a9a777169794c696272b5264df6392d334ad4c56303))) (k 6 11 0x29d4127e5852f5aa83315554f1615d9b64ce1e4c616dd46c116cb6695e48881d5c7f4844dd39819966d9a6b515785d3c24d3981a9daf2b))))
(br 156
(br 154
(br 137 (k 7 15 0x12d6f595236cd5f444d64a69712674d5f41fefae4b82ccaea9d4b54a1a57dca8beccd0f66de450702ca8d0a74a6e052dbce749699acca36be834d3d4d25a53d515351aa533aa8e54546de8db36f2ace4454cd23c99a48ab2dd) (k 5 10 0x32d53a7b3446d9b2b58452a44af12b53d9a48b742b36146e56d7))
(br 144
(k 7 14 0x13b0fba99635dd319b8266b38db08e6d8537c2840de4d75659158453ef2b09aebbcdf2acd1617da569de7453d2b58577668cd21c91ac9ae9d854abcd72455598b7454d61668cdbbaea3ef2aaca7652a74355ae1966dd860e9b88d18f8530a63d5cabd855f4edf6a08fbacc754d)
(br 84
(k 7 13 0x1336d94e95899639331fc96a3ac739c4c282dd46eb2ca889b750798a9a1f71740cc78ea5a56abc83a261164cc4e9a257139ea62227794c65a4c63aa520e9b8fe7da1e22665a16af9a687d4c5e585b8cdd1b9592b41cfb6da7ecd)
(br 64
(k 7 14 0x3ec56db640cdb7dc7453d378bb348ea0f3b1a6599b7311f6a7a7698cac24cd38b91b6d9374749bcc6062d44ea9d3795b5c7051b4bd9d23d315557911da78ca4b53156d9d8e2aabcdecbcaceb8d44bcc2cbdae39318e8f6d8bce359d4b53d6e5a15f4aba7a96afb5919b9929e99dc65623b975f551133b8b833d675555e60713)
(br 184
(br 44 (k 6 14 0x166328d2538e23c94256963131617da0e116269112d18f3d89a9436d0327c69a26454e8db2b90336cb13992b45cdb6ab5c95b2a4ad378b9b6cd) (br 60 (k 4 6 0x35517227534fc488ef03122b3) (br 68 (k 5 7 0xdd16639c4c4593e6db5c9895a6ea444f966af282cd) (br 20 (k 4 5 0x1851af790ab4694b3113a4692245) (k 7 15 0x35c4d1b626b341cc8b1dd4a6118f41244b108d98822e7a87afa66e447dd844695b31ca8cd1ae878db66a34ad276f25e682692620f7022aa3a6b96a1bb31155624753a2359a226c723c9d1552233443a9a4ad3f1959aa12d466a9a911ae7da3a89a74d24509d11abea3a4e95a66e54d2a089118430a349d22824308bca82a52b4b12745996245348121d)))))
(br 194 (br 24 (k 5 9 0x98cb45d5f49d37440ec31d1418b93ecd1034ae266b85d1bc9f51d9a59) (br 14 (k 5 9 0x8ea5a892d48ea846ea5a5863a8d2b29d22e4f9b6cd0879a455565ae8e88727cdb2c59a59) (k 7 15 0x6744bcd295b02acb5cc0ab2dd23434b7b2d2269691a910c7509123751a96abd31059a9e63c4d3141eb22ccc740ec31d2b24ad314de2e9f8bb6d92b44c912c46ea26994fb347da0e4385a95adb0d2caab28eb1c5aaa263c0cd0cac599b695a462620f172fab0cac5ab6dae17495d646f0ba37a6e89a7d4736d9a59))) (k 5 9 0x6d96681aa62d7812955995c4c83a266ec748ba06586564771a5aa1ed727e8ba1ecd)))))))
(br 144
(br 84 (k 6 11 0x28379566aacd5751d37441cfb4ad9a65559aea9a6e89be163bb905d4dd410e451669fe43a84b6aeaae9aaa694dc4af39d) (br 76 (k 7 14 0xcd2da5859a0df50db561acc7d370286b333585378e9415355966959285415854a1656148bec8e91d4cedaa8a825856dacc1c6359a286da257078ecc42b36d2963e1f6cd4dd2f476c29591d2daacaa2cd98e24266cd2960e11240b366233466a95f779) (br 68 (k 5 11 0x2c8ca468ba1cb353150419ab0bed1f4acba988622bc4946e242bccb66aba27c81a354359) (k 7 15 0x1ae7fcc55d37246adaa523a6b8d532ca3d842caa62d4795aec36d0f379958fb376aa07f99a59a69bf6d5549fa6b618f87f92240b3466db49519a9d0ab408e2b7922509aedd4748e9e60e474dd98854d617d9ba65cad5512b35edaaaac31f27e16579a0a6a0a943071ba8ecc472164bb474dd35ca9cad0727e95a6b61133336577919a4894b554c49359))))
(br 168
(k 7 14 0xd49a491474cd354294cdaa893ea51d664a14b67a1a4cdc2aa4793125d99a4891d374cd224a1aa834c4ca54767a9926a49caf26b6314aad2ecd74767a5fd0759c899768395e6bcf4cd1aedd6a547c2d640d3133ecd79e8a596a9a2a66bc4d07ac9ba66de46e95a4d44534889d5cabad4c718540d0241e6a69ac88956469c482ed0f7f8aa4394a950b5cca5adcaf2814c8ad294569a52d2855331)
(br 172
(br 166 (k 0 0 0x0) (br 152 (br 84 (k 5 8 0xff11d2b45d8988995e7f9a5bb571759998eabb5466a3a5d95b07) (br 76 (k 5 7 0x818e8cb66a7b8504d2d50399226474bb7f94a95) (br 52 (k 6 14 0xa1266dd27a12289b74ad4f72a55cc7308dd228d75a96135507cc907eaa044895716a22db4aba671d5f53d40e14a796a8b8df29c83aaf8d569072bd1335e7a31c95aae6fa45bb35) (br 36 (k 5 7 0x244a1234cd1ae668b53ca045291263a5456a7a669bb35) (br 99 (k 0 0 0x0) (k 7 15 0x54c66aacff16a5870a16b2d44a0495a665ae6444873224b540845168794694b711023fd1a528ff44a5455d6d334dddc94335045cb340cba3288bd54b50216a81cc86eee4a19a8814a8641163a9691a48b549a92a1432b47481254d5998893552239)))))) (k 7 13 0x24e4cd3d556d6152cd2755d4b53d8d8d5285b5ba91b61535b0c7c474ad3353dc293d4cc8e99a9ee1502355575495746d3d4b52a4f6bafb2769a93548935aba670713d4b51d8db166a9fe4b6a6b38b3e14b1a8e6bcf6ba1169ea5aad244d758e6b13)))
(br 176 (k 6 10 0x654912bd1d3346b9fe5299b7915a6a99a46a6a4a895a2e81a6ad726b07376f33114a8e9223ed9a1fe52a54334a5ccb7248a066299) (br 184 (k 7 11 0x113474cd354568b5468720b48d6a88d3353d9a8ff4acc444c79ca8fb6694a0e65aa04454d435d1a229aa8931a268adb6afa9ea5a6e9a663790af3fcd220fa96663a4754a1129ac4cfb668cd2b45697699a1f071ba6263ad518f2f1896eada26f7966a3a56d5e62a9) (br 188 (k 7 15 0x87c4cd711b41db663a2fa926a2a763556266ba943fca5205324aa6a16e045cd352fe26a79ae8b9f6cd19a6e80baa995a071305d2b55244abc13e5d54a944098e9535e7a374c7ba9ad2a683a5656aa6da41cdf6c47fc3c44a7aa0ad4c79acc55d) (k 8 14 0x13f0598eb2a48862db12657c5c8ea55353347f82c56b6d5d5175066a6acc47f9178e93d2a922528898db7f8aa4894a5929a8e9ba669143ecddcca57521fe69474cd4494205de25fe2a85d1550e52b5207a46b1e7a37682952066299332ba955574a18e9556659a23b55665b95287f9a51d2942bca53363697a0f55052a4e89c7e7aaed375220e4dd5331f13551aa4f60ebaa6b7d15a1a4d52c54e4c8ad3366696db4b6a66ba98e6ae6662a9)))))))))
(br 144
(br 84 (k 7 12 0x4dca74cc4752795a62d50a9c9d0f4a4d595a6e7fb2c3356d624c494a7f9c57565898cbd322d25093b4ce92aa95395b2c99a6985374914c5ab1f0cb58d2b42c4ad9733266c36696d3fd1d4c56a4e47fc74a9c3da626f1d30c53a66ff5dc1c4ed5966a3a31cb55d4bb27c6694a6197739658566728e922cd2ee0efb) (br 76 (k 6 13 0x4a48f2ad166391f4fa06cd10766d355d2066698e488f27d0fa48a0663af43c853a6ecd30c4fb2c5a986b72725db7df63566211640b34b5354df8393b4cc973ecc337cbb0b2b50bd659be6ad263ea1) (br 72 (k 5 9 0xb71554e5f6989338fb7c7d967070af8198ed509cbed3147dbe978a527cbd505590e329839aaa1) (br 68 (k 6 10 0x9ca9a38b34b541c13e38a2d9acb0ff4a596d320e98a3e7db7c15edd4de0e40d6e0b145b359613b9c976fb41d3147dbe3346d2756aa1) (br 64 (k 5 9 0x6ad25291076697b390d74bcdd5ba3e0cd9cbed3147dbe1e45ea3b39839aaa1) (k 8 15 0xcd37cd50c24690331cca18ecd6051d4c483a569892429b885dc1cfbac93731e833904930cd7aab0ab08cd1f4bd3766233a5e9bb3937cd5a4852b12c2839be4dc4dd9a4ea825ac1cdf9c94167539a49aa37d613746f9af4d4e4529af07355625906a964fa4a8fb37c839be5a99b610ddce92b4dd9a5ea3b3920f7535542284e3291aa8384aadc7f936cb5d9073ed1f6f91d4c56a354fb41c7fa526ab4cdf2d56279))))))
(br 148 (br 80 (k 6 13 0x40caf1354ac994fa06cd1f6c727236ad443ca4a6a6396b136584cd9a5a98f138d8cb9891b6e89cab4dd32df60a9de5319aa7ecd2ecb5838379f6c740daaa9) (br 76 (k 6 13 0x167bcb351da0a9313102fb41ca8a92914ac4ad966a93f54cbd26d77839bb310b534e269399a16b131ba7dc9c81b368e09137af47d374cdbe8cd374ad498a4c4cfb41dfe1bb492556eb1) (br 72 (k 7 15 0x10735553131aa44d636d2265a99a41d535b107575535513589a1661d3d6152497a0e6a89c9ab1358a92b0cdc19b0735552b0cc46aa728d86ac4d632b0bd58589125be9ca0e569aa46c8da72d541d52fb16ad7) (br 88 (k 7 13 0x30c32ce25b8718d989674356f8c725cd31968da5ecd19a79568b6a5a56a4c5795269d1c5998eb76a86f57a1f551bea5b859cc4c818cb5a99a69b5c2cd3f525376f9522a59add0ab16b1332d3e2633554898b4ca95e8d32a56619b3330c4699ab595c1c4b8f244e723fd8e579524e56afb) (k 7 15 0xaaab537524dd3ed753540fa7db1e268196a41cfb579fe938fb2d6a246ccb5253737507c89c49788915b791c45e9b791839ba7da368111b2b57523b394bcd5898db4fd5d3746da7e67c760e31ccb355077d88db6d3f5259b4118e2a3575d5964757d334352f4715d430dad6f51d3499a5eab60e6e86d23abd375ab31))))) (br 84 (k 6 12 0xdd0dd2f4cd4ccbc9593e1aaea97863cacdd9c88327d32cb13e6697a87923070a7b8b5aba82d968ca4b4dabeada2f4659e9bad5) (k 8 15 0x244d526a49071348389a6ea34c91224cd568958c2d3244af31daa354b5334b325f0331c950b534cd493690d337d75248d22255a225ab9917a2b46bc0c6faccbdb4844ac265ab732790ab356565ac6d27ca58b85bdc4ad8189134d662e313638598b563c4cd71668bc1f0a4ac95a071335d0219661a7edf40c6ab4c244df89b1d7b390c72d59632d5a34c2b6d713375be19a54e5b1335cdd9c8df4e48915a6b92491375ab491aa24cb79c86f9aa9cc4c6ac7c6fa06dda48468fad30c2c72d52a3fc9140c48b1d7a99))))))))))
  · exact (br 131
(br 104
(k 8 15 0x4ec70ccd4326213595abca59da3ab3252b79aa252b50d557966a90a943a5252b0429f35948e270b3556153295bcd51824c9525a41b1fcd757aad17131295aa42474a54855260889a5a99af3294859b1b0b52a4e60c194aa298a7e2631839d8c336526ac4d6e334d71825499b135584c706cbadea3c4ca559b6c5894a4a439a64a7294a906d948f24c95295225560f2949125bc7754aad0e1571354cd74594f4748b19a8e9aeab479662a4a721c910635596695a368f2b55ed315e3092229d2e29c56abd5223e54cc5114cc2dd4e92a2729668a0a7632d4c3632b5b9b688ca46dc3453c6db2c3)
(br 112
(k 7 11 0x2bc8ea774358c9292b6692b2556a4ad82ab0af55ae68b15e4849d256b5305569309cad4c13349d9592b331be4acd943499abcdf4585cb64af37d2ac30c36692160b2c348b2449722b6c1334d94c6564d52b13)
(br 136
(k 7 15 0x1292e7022bc9d598b932d532b256b7b6c2ec9b58ccb4f9b6256979b690a5a94db552cd1754e535485252e4cda99394d4cda595e2ad5b52ccb4fe66a1d3c61ac624eb630cafa988b6989553e86d715555c9c94b99a3eb9584d54a6569a89ccf51f4a426e7a66d2db731)
(br 108
(br 144 (k 6 10 0x1b657d8d432ec46d43b1b0c619264e5a65db5c618a1aab1b5d96669955a59b71d1b6b5a8ea589b52e874f) (br 168 (k 6 12 0x1134ec4a51d46d2d89851e52b7c4e9e44d1b619295851b2375335676db276618d5a7cfcd70db8e91b9d8a992b3b619af0d) (br 160 (k 7 14 0x4ec26d5389a366995361ae252d5b26ece5daf4496a6b5a5a575394b626a5a364b4c352d1bb18aed2d1b8e96123eada269ca37539db6c24d5357db661a3669a673f1724a8294b75c94eb32ec4ab0e762f53d56c36cb6c7ac6bc9431b32a52a744e782c09432925a9eabab92baa5b5626264b718c772045daf5af2b) (br 176 (k 4 7 0x619bf3b334d71a74f0c32b6db9da9f39) (br 180 (k 6 11 0x10d36ac2a1a5c8551b4cd40933811be99a4a2e8cd4c83567e6da1b911aa92ae52224a551b48e953c88db51e1a9138ca44ad753891d6a90244c94d3d1d9cdc4959b6c1) (k 7 15 0x12d5546da1aae929aaa9b39276a797f102b9706ba4fcdd38a7a2aabd2a444cb953e7abe99a8ea049ec36738121a29ea395d9ea73810bb86dd55513b44ebaaae8652a127e9588eb6d2b9cb0429e8ea070236d837915389a3aa788e9be66b6cc32ec51db7134ac5dcce5371))))))
(br 144
(br 149 (k 5 12 0x182d729aa9b3577055e65a9624d52a69aa5cc49cd957905c96260b5e8266a7329) (k 7 15 0x6995e34d36b916b5967e272d3a7a5eb1b345c982459b6d70a7549722e5b6c30cb22ce60b960b2ca937d2658d36a9953558b13056657832e628ea4cb35dd2c47d7951d3628e8fb4d561a6ab59a9651d774323eb3a960cd8faf294ae49330cb7af294a8696aa6da60db334d7330c5068f438e9434a6c71b))
(br 148
(br 96 (k 6 14 0x2269d853c4c9322cd7659766992a59cd459cfc53cd749a6234ec6334d7a9a76599534ec929bf3537626db1ae5c9224cd762ef024c4b9548abaaa48c4d3b9c8a936d9b2b) (br 88 (k 5 9 0x489a7394b4264cb61a7698aa44fa1ab514f9aa7698b7c2f2aaa63354fc9954a1acd) (br 80 (k 5 9 0xbaad4af2decd1512a8da4e96a2451d1728e95e5d1228ece4d5ae9395750d4c5552b59aa9) (br 76 (k 5 12 0x1028692ab52753121acd17920471546263e9228e986644916693f434b554662a9) (br 72 (k 6 9 0x334c88ad355131310dc8a9c9523aaaa1a712569996a66cc41c56a4e92e1a7393555226d5e66976b9) (k 7 15 0x15f3925cbb4c446a1a9685d0bb41ae90d1f45d5f53d5c48ed848eabb419cad42ed3e6db342d4bba0a7489a3aae96a2e4af6a88eda56d2f3812d55a4b55d6450d556720d56da8f5d4e4422bcc31889ea1b69272d2a3a36dc46eafa8eada5b46da0e04b511f6da1a9acb4e22aa9aafa69574dd0d5c2a1b8127e6adb486c76a26682f6269d99a4f50d8ece426c7d8995e8e99aad4092b4ccb515aaab3662a9))))))
(br 152 (k 7 14 0x2de4b8f32d4e42261a9fa6a4a93eb537ccd2726d9224b9762ccdb2050d21a4bade5dcb450d3b86ce56a66ae43350d5c90d475516a4794a97a990b95a9766f8db66aa2a11355bd56869aa133699761a96a66e244ced25a97495a6a86d34a5a8689a8eb7a6739266d55caa4496969d8a5a9cb514b6067a56d056b47d33958af1022292b6128e99ae4549721b712d59f866aad6127a66ae66ac1) (br 168 (k 5 9 0x69294919a9254d52d245b7132bc4fca54e5b71d0b72edb6d7) (br 96 (k 6 15 0x2bc1a66d9ab5b9592d9aaa7132a73b09d40ae29fa6a4b45ca752ad72e29fc741534beb699a772b11ba9a76a3b6c99aa6a3cd62636d9a6b95b5bd334b69e2caadb6cb38ece49da9e8e94f4767361) (k 7 15 0x44c92d3cb0c74a7a762829e9429b6d93e44d3b20566b50d3ada669125c56d474ce8227ec250a748da86a58adcacdb4f553376264b5354ce9e9daa4a18d3a3ade67a66cd10d699669593b99abc9da66bb))))))))))
(br 137
(br 152
(br 96 (k 7 14 0x96952ad29a505255ae8eab939225734f6e2db1434bd563fd66b89b6d12725ca5225aff2e529448638f3694a5392a55a22ee629cb54ccdf9e9293fcc768c0c27a66aad7dbc89eaaed21e5022ad525a4a9639517f8654f572545554f4aaaa32594cd4a6a5a9c9572d668a82d55f4ffad8d16784493254b1a66a5b4d29aafaab6b0c7adce666356532b) (br 112 (k 6 9 0x31c4e5515258f2d2f29c9325cad432a56688d12ca96c352b4c88d25656da6921870d44896b1e72cd) (br 104 (k 7 15 0x136a910d2b52931d525a99a2b569174cdbaa5adf15a5a854ab5b166aeb2f19a5aa5b252924890db48b5244ff4496919a914965250c94ad6a231e5ab70295569498f69257272359a18e91a88b2b0266a5adf2a32f54a6454922d5) (k 8 15 0x1bf690dfb4a646f96aad3542829b5553b51d0331cddb4cbc97ae7511256392e579be37cc72bd6948895a7ac725caf37e5a18e9ca9adf1039ea569912d95ad2d55494d49486ade63ce4136638693eb3a9263d456a272549330d24b290cac766ac42cd6a9c99a535754e4c313696a7a9cad44da56cd658669229cdcd2d65e4a29a2e91a8eb02969029e92ab510d44a56cd4c896b1c4f89b6389b8195626cab6db356e2a5aab9))))
(br 148
(br 96
(br 104 (k 5 8 0x2fedf46ca9a8f2f55c52ed29aaa3252d29a93596de44d6d296a3b3d) (br 154 (k 6 13 0x11b32c9caa33353c2ae3665a2cb55fd7514bbaad2b8ada25656d2ebe9e9694e6aaa9a9ea8c9436cd3438d266922df) (br 109 (k 6 13 0x11c455fd9327aa9e65711bf85092db44b672baa36691424e95450c750e5c8ad48b1c92c7c99a4add) (br 169 (k 4 7 0x6f95a2c4dd9593d6cd8e81a4c8daaf47) (br 129 (k 5 9 0x9ca5f3337cb525b79276a3db49ca5f2516a2b6afd2d2f929bf3d) (br 149 (k 5 15 0x5cadb690b4df57961571a5a66a7a76a0e05752fa5b8dd4f6e240ce45c9fea90459294e4c952cd) (k 3 5 0x10250952ad2734f)))))))
(br 110
(k 5 10 0x1bea91bed913a2bccd548af30c9522ca96ca844ca4a81125c090d36e3ab6d445499ab1)
(br 103
(k 6 15 0x4db7c7109b30e3652c244d39ca6c525b329d261369ee9cbd9a98669c6dbe51e5ea91be92b44b906faa526d504d8fadf54972cb)
(br 89
(k 7 14 0x5ac94b713a5ab2cd513695aaa9e9320dab8d3c9ca6d3d6f84db7c994aeea56c9351d2b2833d9789b1332b13695a44715464a173416ab6413648a4c48a644ca05be4b4aaa7b395699668c56a56c7126a3a6e5e5045137daaa9122122d91b52d2d4a917b2f6f8912a55a3656e244b5929aad10c72e4f24b9a617a56b7cd34b52232cdf35552b1)
(br 173
(br 54 (k 5 8 0x37cd51be569aad12844e4d36fa36569aaa9045b7c712756ed9) (br 47 (k 4 10 0xab0992b55645906819266f8df495b697) (br 40 (k 4 7 0xc735d26970df5b94e44a6c9298e6ab6cd3) (br 33 (k 4 7 0x34435d263591607633adca74d9b697) (k 7 15 0x37c68b349d0db4f93655aa4928979bec70536393e81adca735d264586fadca74d8d931cb72b5563644caa5b69715646d2f2066d9c45b153791b6df4b89c668ab5485b94e6ba4c9b16e56aac8b36d2e35)))))
(br 75 (br 194 (k 5 12 0xb4a7240922589a2bab7cad1bf2f0d12b5525cc6c6f96acb) (k 7 15 0x60d47abadcad28e569795bc945596e6b9871b11f1fd364f986df16a54b2c668a09633d26d2b53c48ab552334a95c892d3d2b6c8b72b4df4951b68da49c88b92863aacc38d8c33fdbe658cd256a78ad448cb2aaa457ae44db646fa3692b46d3af0d68f8d92a56fa5927cc92a1be8d91e4f53256aa495b6454b2a2a8df66b46d3a111b2dcad559be1fd1f4d9862d4a3aa5962aa58cacad1634f23692b46d393)) (br 104 (k 3 5 0x4893e57b34a9) (br 88 (k 2 2 0x334b9) (k 5 15 0x27cab4bccb144ad4e4d554d04549c454a44549039154499)))))))))
(br 156
(br 112 (k 7 15 0x6aa5aabada6665b04dd594b516a2e52b54c99609514cc9b6fa7c46d4b194cbb9832b06a0b2e9e153adaf26caca67a4e563994f11c32a56cb4590631aaaa9292d3c4cd825299f2b558ab0ca48a5c5f0df2dc99adaa2a517248b74cf4db1c555826788316eab26d8e33d724bca7cb6a6554cf6a9bb03) (br 108 (br 96 (k 5 9 0x1675314151c93d4f0adb40cce9ba99a7b2b25a9ea566eaf37112b5e53a2e8dabe8b36ea5b35) (k 7 15 0x604bb9bb51285411664d8a52ccdda88b33770250a8299181294895c541b490dad9bb2f2b66e8a152c6c4f5666e859dc58130b51376fa0914bd6d69122b33761a37636b726629cb3374a51842976f8ea6a93aea99a46e21369eacc9746f02294b321b5b376a2236a516edd5091ba0b7c23a5cdc440e0566d5)) (br 88 (k 5 10 0x529323099ec725caf33429491638c72ae061ab854ccdd495794f656604d7244a53366ac1) (k 8 15 0xb333c66a5e0e2c73359610296b1c6d91240b356e6adc4408b35b8af6a8dd2cd32911322dc9930dba6794aa10d32d44da5eb616f5b354af59863a74a95299e17a892b6aaaceaecae674106553c5cc3bc2aa654a4aad25a92cf4a7b76cbae69edc58e2cf4f2cf5156d4714fa6cf493a5a5064b531335e4d38ab27a797944a4ab991d54d479edc5b6276a59aa9ee9c8ea4e92e6453cad92a5a97a7aa3d4c68551c29515e5252f6a5cf6e37d818b54945e4335726ad045e69a5699aceaab3bcc96b5fd2f49ea627c812a440b4e375b296668b5e5d2753e9b339582a56fb3ad265581646aa9d8336f36b5bcc4d569aa19a7181bcae2c8a4a6edbd55a7a83332825a553b9953a7a866e86da834f2eaad92d1c606e6aa869bca4a6ed466ac1))))
(br 164
(br 108 (k 8 15 0x9b0e292da42ac9db4a642ded2df132aba862bea3c959311f2f50d6e47c5b93653da5be971be37d2e5f28692a366f844c95574bd1b37eb66d0b591e5b2764aa194b153696be3612624b5b4db1ca730dbe13a991752513a6fd6d6e495890c299d08df2dc504e1b4b2a99c9a9481896dd5beab85454aaddd46fe263655d1b38e1425d692ae4393a47a943ea5a52ade4a0ff52b0c7fadc6d936c76fddc26d3d4ad1e26d2b56e5e504d14bd6e49499346860994d9a36925f534f5beb3) (k 7 12 0x15b47d3324423469244cf96b1c27e5a9da669a98e9d12516499529122048d31d2e27d2b25f0331d9ecd11a2b52e67ad4639feab8c723aff6f8b52bccd31c25c7966aacff928a8952a5153692244d986cf8d863cb444b34b55b891166a92d252d65a991a44b3532d116a67912b9))
(br 112
(k 6 12 0xc733cd12259a608b5a8de44e99a5a982bca646158e81a1a14a60b1e82d90cb638b526d3e86ae42b66a8e92d869a218266cac6fa7c294cf958994db1c96a8ea899b0d0c366b468369)
(br 108 (br 180 (k 6 10 0x1a244a9f2d0915b686a3c34449a24dcd44949952adb3d20654ae286c7497aae4d48f92a366246394fa9c95be2ba8ecf4971668ede44e99a8ea25322245d2748dcf51d608c1156a9a25ab41) (br 184 (k 5 7 0x50d6b55d2f25a9ab05750b350d2f55d8225eb318e95b05ab41) (br 188 (k 5 8 0x37c35553a0d6cc29254be8256d2f389a2b324a96b02b696d604b9a0b04dd) (br 192 (k 5 9 0x494a0b7d2f64d851325ba5e6aacc15f3d3693d2eafa46a3ac124add) (br 196 (k 7 15 0x4cd852db3d12b4beba92953b6d6cbab042b71d4b86198e4dab6df1be4796c9ee9563528df5d4b750d2f5992d56c8dd093d4750d12548cd5ba15d8fa66afa6a86a8248a5adfc289acf4dd5052d4758351) (k 7 12 0x25f1d4b5350b7929255d5be8d8b3aacd340d822ff252dcc15d567772d68eaae8da5e17f9ed4d956664a54d6760aeb5b12f929535767a244c19ab7460a6abae14598a54bc52aaadf2ceea12bbbab68f46c9aade4a575674ac929beadd4c9718ea9acd322da578fa8e972b36a893a6b5123b5525a95dd58341)))))) (br 92 (k 6 11 0xa79279eb6c9eb1c96a3ea7a7b3525a66a962a4955c56958e9a534cd4b6b6aaa4a13e6596b814b67b2b) (k 8 15 0xcd0ad225b62b461638cd9a955958db4d41b640a1f53811b72d2a2a59e89acf4ad4aca1224cdccaa41b692ab75256e561a5359e837ca74955a95a7a69388ad4d52b236d3a6b3d549354ac6da57a96d4b6c953d44da44e829d6d9585e29a9e872a695abd5227b99194f22d2baa5b6d448db66de424a96d4e7a44ace5e452cf6569916ab899a609aa312bad44cd26a2848d3c88266b04d5bc87110dc4d442af2d335567fb046d9831b35466aa2ad54854525a998214352966a93067b9912f153aed0581475526099b8919a60de5320d252b7cd30e21a932569aaa9244adaf28fa8e2e95a31cd59eb04548992a52e2655344982cd034882c1b68aa5b552de8c1224c493260aa54a435355f52d489415f535cad46d2d1))))))))
(br 134
(br 112
(br 108 (k 5 10 0x4ec50cd7a6c6c97c0c90ae2aeb02bcad32b12f8da5681d6c81986538c340d6e6acfc61a0697) (k 8 15 0x176819be891765798e81a9f4917547532bc8819868fa372da4830cb431a09275052d4aed24b449d4ab4a9a9f9ba991a44da06479be89a8a7465a56a08579766ada452a62992e65a2d31b40ccb5e6a27914b659569da9e2e6562049d172cb1124ea5699355762ee06262a4a9e4badd47207513555e32c8daed0330ca7adca76fc8415a6aaecc737e060f24caecc72be364851f958df26586911865da0647429733411271873331485324d4c0d04cf4c521bc855c6c4baee98b2cada9f030dac3a49034bcbb0dac3206df1323ca5634b2ed2cd))
(br 108
(br 111 (k 5 12 0x66d0d4f81a6ca799a61a3f4b22d5b18629f034d91693ab6b32ec8f91e23ab1b0d66db23b1b) (k 8 15 0x973764e6ba44a89a430d2e449bacd121819871d166ad9ba1873b40c90a7aa6a732b4c90334cce50cb340cd338cbc5bd2f50e064a6566d93529a59ab7034ac449668eb4c8eb6d1e1af032532b34cdb3382ad1f0309994cacdb166d338c944769aad9ba24c8e99a89375331b151b68824e5221c48349491334b94496d068a6e3a7f9226697289ad92d24cff50d4f3345d98681a2461a06519f847916c336c20d225c98656d37034b84e916c36e92709b81c7445831ced224eb0c61ae566b72768d9274892b46d5e2e33928453a4b215c9fed5))
(br 104
(k 7 15 0x263691646f9e4b49694484494b691bf7951e62cd19b5d1691e426cab819b661cc59a99096d954747ed2aea4416f31bcad48d95a4c9be6a92f37cd598aa437d0330cdb46c99488df3551b5485bde4a95ad4416e6fe25126a851504d5b4897ac69fa36cd2868db7d3237cd554c8416e59cacc334e5e1b669b35511a691928a9b6d036f9ab29)
(br 92 (br 144 (k 6 13 0x196d4d0d8523681d9c895cd4f0d78d96e6a8b365c7c44a9f7929e8fdbccf12f55d325b996265ab29) (br 148 (k 5 12 0x10330c9696a4ea6436d1e38c94272b526541494b1599255a4a99899ecb2065395e61adc48952d5) (br 143 (k 0 0 0x0) (br 160 (k 5 11 0x32c8953d2b668659aa5ba5f3b286cb9131d1b669d3e735b15b50d4f9cd1d3d) (br 164 (k 5 11 0x32e625bd6da90b7ada248e8992dccb9884c96ecbcc5712c6f29b1325bd3ccf2373d) (k 7 15 0xa1b2eb632e8e9e932b525a912a4a5ae2a7a86678cba3b3453e9a97abe536e2a9aba2dd1b32c6693aa9a3aaec94b526258a7aa6a66b61677137461cd34b6b7312c6f25cc8953ca5a373db78bb32d1ba38cb67ce4929864c8cb28ecd2a4c39884c5a14cd6d2369)))))) (br 144 (k 7 15 0x51d51594a747d4f16753d715068f391ba67a7f290b53fccd116a530d96334c38da9e40d4b186bbc6dbe256ff6aaa447d1b6f881a96df1be95c6d52892829ca522363a8e34d4e48da06d554a442953f63975575765a93f4c59a14a9f9669b0b365a3e61a068ddcc40dbe6ad3cb2a532b54a64639666986b986cb4acd39890334ccb33d9a152cb2dd4ab1) (k 7 15 0x12b9cab4a7d5c992564c4dd669869cb2ca3b5430cb3a5a06df2062a586598d5698cf658d50c792a5e334972bcc722d6e1124cb34974e48b5455b0319a54b0c4c8a1b34f233672a8a5a458ff33552334a563b2c244a963acca8939968a6aa52b4a59619a96a72ad928ff6ab4e62b1))))))
(br 146
(br 112
(br 97 (k 4 9 0x5a95e4fd776ca546c912459ba67cad172e4d1) (br 101 (k 6 11 0x4848dab6a594f2b686216935cd4395a6a99b043fe42df11b3fe428bb34a892b1ba7f9831b499065cd4f4ae66c7) (br 133 (k 6 13 0x6099f3953d335254115637d3629ea69bb5324d7345c8447a36558ab1cc8f95a7c25d5b6c9829515327d765051b2d753458b946d27170b6a6ea6b99415247395a66c70b5a48f266932d1) (k 7 15 0xd95252d139b2b05774fc89294a4b3c4995da9d6c1ccaf1b2d7a982acb96c96a5795a6f9ff534d890aa36d3fe862869b2cac1ab67fcad1f49c6c8b856d4d738f9531cd356b8addcc4e6b75314dade0cadb6460de6564ad31a1aec4495a25ad933496abb4919e6ece6565255147e3733))))
(br 152
(br 153 (k 6 10 0x3b95ac7272bd29a94c0c66cfca4a5a32d6a31cdb66ae4969711a656d259b1129e53c44bfdb6112b329c9cb5b4f818c72e5299fb0429f2d544cdb48cd4c8cd31cffa4853b04b533652d1) (br 129 (k 7 14 0x4b49cd730c4bd35b492fc49574d54bbc840b05219cd84b086bac3695e5829cdf4b0afa68a22730afa1936599494e69eab151264895e58296a425a8bcb04b5adbfc4bd662234926539a7b1c3069e8ba4ea1896c4460c5c9cc76b667ae49aaaa4fd9a52d6a56d57a8a5f29) (br 133 (k 7 15 0x5bae49922e9112d5cad445c712dd7263b3466ad3350b55bd1e6385d92e6696ab931d966f9aa25ab94cc8466ca46998e6696a94b4461d264595e41a862f672a10c748535b48d7bc94152d4353d724867252e52c1) (k 7 11 0x3fcb90b990a725d59a2ccc718d82182ab3fcd52e686cb2875b0c1334bb4e56f559354fdfe6a95b5cb4c94af2a394fb986bc8706172c1599862969fb056954431cbb5ccb431d61498a7a4ee6689a6cd171b0ce6b6db))))
(br 142
(br 104 (k 6 11 0xa8a6456d7766d24545562b9023993fbe98e5463646cc7a0b64575b236522669823048fa4469ad56fa88deb05ab29) (k 8 15 0x50d745e8db56cb732cd5b89955f55db0ce427e812f6734111ba4a522251b236991b68da04d50a5375024118e6aa3691081ca51ba497a71a888fdcc40cf440a6c35ea2b4a72411845e9c45988f30cd346d3691c08a8d75292ae4894e3891b31d3349508a7b6d17236a1d253fa0b649c8894f45ad47a8973b2ce7325c89ee6539b490345d6729693a8f99b08891336da7e81f065245d3f46d43a0840c8940b64b95846cca75a4f42b74f819b68ba7ea196f595034fcdbabce494ad35105de174f56d3d9cd846da2eb5a7ea1d06e24fd1714b6da7e81b32587025aca52ac1))
(br 127
(k 8 15 0xb8a6b6916db4a5a2a92266a244aa645a91b1735994f3319a5dcacabaa30360ca4196cd196b510366afa4e9bac194ae43759aa8d244895112a46a9e99257291295a6dac68aa48a246e93aa6a82b96089a9023693375225515a855c0cc32eccb266b2a532b2ca99b6cc76689eae44cf324aa64b8da65b1117a46856e8749187414a59a28369584b4d4459aa329608ae92266aa3291e56ad125ea0af2535774fe9246ea2b7a8f21)
(br 147
(br 156 (k 7 15 0x19a81604a110291102710b33758e66adc409a648942d51025e94299216a1a8f4125a9e8dd5f53d2b481337324f48baa7993689593351efa9d19d5c94ac0cb53d1b6cdb88b3266cb35ca9a66bccae6ac119a31e6a31ccd5c986b116166cd5596d25092bbb9826e92b67a8650e8e1af0b54cc3b7c84969aa585352f581506d2608bb6e92bbb9535756f2f6b6d9) (br 136 (k 7 15 0x2569ab04b119ad10d33342d25995b0732505514bd4347d6f51e424a8c168a645bd829692a304b5484954cde4b689d1a32d12257b06d289060d5334e5b4d4bd43ad9438fa8e33666b91735ada6ad868d0d2f81a9654cd1999334b55b6d8c15a5a10c7bcb022beaca99fc6aaec44893594bb5994a6ee3597286a7a978356c31cd5b4b4ac0cce56d9) (k 8 14 0xb892a9ada466a244f4cdcc92a9918e9aa2e6aade56cd75cea61ab2b2575350e8240d4b1b695a2e4ad4b2ef5345d029ad06c2d926a4d56e6a9712ea9d2a6a1cb4cd60ae44cac41a6639bf2d57434d43a0b04cdb48add4d6f31ca9982bbd049eaba66d85b2d128219661d069647c2f566659a77353e8e5854b1a747282a3d3cd705ddbb9ab66b385a9f73a9a5e29f358196f1b25c9aad32a267c0cc5a8ebcaa253d73b79aacba1953664599826791254ed3652977950e5721)))
(br 167
(br 92
(br 148 (k 5 10 0x6f5a5244b518e6d96a9a9025ece46d98ecd0956c8952058266da46d986659a75d) (br 136 (k 5 11 0x9ea9aa0b049d392cd2c32d28e95a072112bc0ac2a0b649ab4a2ca5b8924349) (br 144 (k 5 10 0xcd2f56db4aee5be9a6ec2c659b650e16a5c7c8594d3768747) (br 164 (k 5 10 0x48962d32bc59a7eb5334b732c15e9fa0471287021b6812dec2d9256858cf41) (br 108 (k 4 8 0x26b61284c117a40a6a5b8d3339822f5ab41) (k 6 15 0x274cd4d436d3f668fa635759686e91ac10fa9eb4caf2d46d98ecd05960962a0874bead65ba8e4505796b8d4699a81b88b09335351d17ae8b8ccc66c2e6a13a5babd7b39))))))
(br 97 (k 6 14 0xcb16f4f682b89624b6225956f90a73531b29cdf4596a76104ba3cbea22996c8d92c56a29a8f20d5e3459aab099d4d6f2ad7d17adf2ddb22424a9be5bb6499286229d1665e9b633622545a329) (br 107 (br 105 (k 4 6 0x9d6c962a54fca0a429ca52c1) (k 6 15 0x15f5324c4592e4e9aa3992657c0c346164ea529b09b81d2c506164dd0c18303b08c1a99aa94cac4ba7e0b76c9a30b52aac24d82db182a196acb)) (k 7 15 0x99a92449a32b22c182d9599a30b0974fc89304531828395aac9ca930315ad3029c8f4ba9a4a5832b558ad1ccb511e99aacc72ddb63044d58329658a72bcc72acdb81894b05a6cd08f6989591685acc859a30334d5e91103374d347a225b869d4c9d20669d84c71a72966a6c3661623cad598a6a3da60df2ddb6a1a662dcab85a06d92c4a0adeb098ed11619cb0465c459aa5))))
(br 107 (br 192 (k 5 10 0x55c8b92b52e5239ade5c9ab031b25aa06c316f90a06b0aa247e224d541546536d) (k 8 15 0x42c2bc528e24bb6556354ad5d896a6b214a6162e4d1305b75332c3469660da39f89b95c0c5c92b6c8b9818ad5db0c28369625a25c90316e60d05b25a57914a4ba7e60b64b990852982d9182993549eae6221833f5552f4f4b7d055194db4669219f8da365112e54aad856ded91594cb608cd678365565d8cd2ee566dd4ccb296a9a2e9fc0c14b2b40db2c3bbe546c94332cd360b5ec9969364b96bd93528d3ad9514a5219f99e15b6da175325636e969fc0c818ad5db0eef8b)) (k 6 12 0x4d57127e67982d48c133ef2b494b50d0b5e56f33d7321189a0b4415f21a6a7ebcab6b08d1b4b6468932bcb122e695b04cf5c8af6cc442a72b32d1f9aa5e33e8ea08a71271f1f67f29))))))))
(br 143
(br 106
(k 7 13 0x2a4894a468a6288a4242db24465213ed323d23272627d0db42c69a16916cac24fe62949a2364fb1d12d25b41255114a5824a5115484b58254a534f50642ae8d30d3a0984699f4a74cdb2b91764452d8d8c78599668b842edb65e9a2d7)
(br 161
(br 136 (k 5 10 0x59b64d31634f899db58b549a2cd12a68b5c4a9a2e10b590aa668c9c2a4b561a6665aa34f) (k 8 15 0x11b9582e4a59390e669539d9af2b60a6b41156be927a9a3623aa71869556ec2d119a619ae8e9632833b35c55c75b237ca92d5622dd734918234d526192b19a368df3354b691414fa56a9d346f96eb33745c99ac19d85c962cb1865aadcc1345ae2dc9fa64b30b35aa96cb34cc1b185cac2cb1825aadca9b7e9e29e5a9a2c10cd4c9865a96f52d52cb37e4f211966fa3616e9daec90a6a24d335db2d3e2d4b9264d93052a2d5a2e1))
(br 141
(br 112 (k 6 14 0x9dc852d27f2b4d45d8b949ad420c7335c9b2ec9092b774eea61325ab1c9f22d8349d045252196a76524d99ab7c4a8bb959966eccc9592ac3136998b555986d1) (br 157 (k 7 12 0xb0b6466aa25a94914b535353f6cd04545691c54d585b3352c4478e2b90d34fcc754e8268a6ac129235c912e4cd4496134454e9b490df6cad254e154a30d534b8d12de7e37cc36e8d358c8360c8454cc34b8ad2de7e6e98329) (k 7 15 0xcb16ed926a96a525eb7c53682b08dd949335254714a67a9a55cd5298889929a9fe74c1ae78719eab90843b7d8b3173360894aa586242619b268a6b4951ca399e6e983294b4a6b22c4a9333b1894982b0a224fe436d346eecd056aecb5618c1698aecfee6b78a694a4b9a2ca8a525f026ea64ad1b669b06a6ad8c1a58d1364cd306c6d7)))
(br 136 (br 153 (br 168 (k 2 2 0x49ce1) (k 6 15 0x1b266db53f53c2decc9c26d19936b04ccdd4cdb6999c2d35650a998ecdb69a34129ea0999264a93369a9fcc45c9b33d14d989c2b48d127461d8cd34fd9b49)) (k 7 14 0x4a49ed2521083b18b723d2653d6b297a75fea618293a4c4a561a789ae66d7636596b16f7354d762825a9a32716a60cc56614b45b64d12a4bb152cd61cac252c14fcdd6689f8dda5a574f618c16b86fa24b692a5cb044eaa2b34a4dd29ea9caca0a534b56e4e534adb35692a48b29659b0662db127485672633f958d130ec658c5b59337e832735ea6d3)) (br 111 (k 8 15 0x36d5b4ccd342d6b0b330e76b189dc846cb6cd185ab7610b5335a2549616c9c37d1c2909a2345a6345b6999cca6ad2b0982292a5908a56ce822a4d116647b664e1214db6d9a09b2cdb699b64b12a58670d4c18c2dcb54d9ccbb1824da4e165990620cb3658bb9984cdb2a54c449906c16db1c9a9275453b52d5b6da668591d3358231dc29d183a5ab6b184dacd839daa636d861664b99e9b21c6db3468c75311b6c3b094f4c51d1536dac2c3c4860c9c87183311b268b346cb0eeb29) (br 101 (k 7 12 0x9695266ae4b4a6a63aa2c113b49ccd60e9e2e7332118ee11674d5827096352e436f17266952a89c37d292949815a52d3344d4d336d9b3119a5d96a61c8572334b55886da6aa88cd94d3d870935c9a66b99a9ad058258d8330dc361096ad5725493536d9a4cd761165a8c76688629d8cb7ac24af069315266b0e4216149cad35257632569accd510b55cc858219349ac699b1c5da2c60a55c36b) (br 96 (br 181 (k 5 8 0x63aa6db12b14ea6bb0b9386a6ab58c31e165d8c72ecd76da4ca0a6333) (k 7 15 0x4fd354844ee82c396aa7b1cb9ab6b1a76a5a676f0bfd05b6b8ad25396a999b224f41c79c29aaa35315622d064997f23d932dd7320db649c244b793a9e2db6d3b14f4c96a53ae51d5984792652a3a5c9af275bc539a2cd69849aff412dd7761)) (k 5 12 0x36cadacc59d84ab23a9db1d7d6ca6214e99986d94c4cd5c859b1cb5588bb30dc2b7))))))))
(br 149
(br 110
(br 96 (br 144 (k 4 5 0x65d3c54a9c5b69e6691729) (k 7 15 0x16916b4cdfe859aa45c54d3d7331263550cd98b84d92d2ccae24aacb612366594e4c8d531d1b8b961a79b22e4cd3845c9ab3199ce4b4a7285cd498ad26c9279ca673d10b32ca9335574e69e46d994e66729)) (k 7 14 0x172369c257a0613b4e89d6ab84b95dce4176499b6d546c999ca440bb6393f394c50b70972525314e4659394cccd8d60ccf292c0a629cd96222e4b194b3494972a908130d275989da4eb342cc35b861ade364e52944532d91aa6584594e58539aeadccb3565321))
(br 107
(br 173 (k 7 13 0x182c9aed0b08b36d1760aba9693a42db22a71729d9a930fe489164b9264e88b33ccb46d8246db363176aea4e13a94b04d9458cd3652d46cc157527688bb5eb4c4e44da3c9db093994853a4cbb5c89b7f9ab03) (br 133 (k 6 11 0x29c53a524e9294a90336d7224e86c120622d262246d39adc1625ece4994a54e34529a4ab433572589171b4db60917255c2cb1764e982d5) (k 8 15 0x4444aa244ca5cc12229c9aa264a12c4d13652e3546ca5d399f85372e499760bd249532d124e4bca73613fcd59884aaec9313a8db4cdb2367fb2d8365182cf19a354cb1b3694b8d928949369392b51123697354a48e24a9aa356da6d9f829d4165a4d532ecd314e5a9a303608c13359e2d57d20668b34bd98ca49d8d330c5396a61c0cbd36d72252889b2b94a8c15752d29ad91826cc46da2752d2b53944692444a12c446e8288a7294b05973d)))
(br 101
(br 112 (k 6 10 0x1211564b5728d9fec110b4cd829d09929d0b4cd3e8bb341333ca37394b49d3689319b5b13b335295b42c96ccd82c7) (br 96 (k 8 15 0x5b69aa5cccd32657234cc45348d4b702c9952a5858682889849966d8c9cac29496126aa0a430b69c9aad29cccd295cd3c948a0d6d0b4e5214a5733b27298ac245c5acf4cf11e5ac2c206729ea6b3308f85d0413b4d3356d99c45215cc9c4e69e53a2e5851ba0a2223c9d2ac5de2e9db1d7d8599e2c293d053b29e7a24eb698149ec7990b9266637d46e66a50932ce8214fa597693a4e6229d4f2ce52b2a86ff) (br 144 (k 5 8 0xb55ce6458d84d50cd30d2e3fcd598967651863fcc359ca4cf) (br 136 (k 6 12 0x52a9ea92749392d53d52b93fcc315b5c9fe94893ae4b2ab69eaa4999689ea5aadae4c749d4f46d299cad494898aa47120446e6694ae44c93ea14b8a4ab6a9204b10c734d529c942cccc4da4cd4acd) (k 7 15 0x31ca0942a92d458ac26ad3cc32b699b34b08d3adcec9684dce461638fe4589ecb52e5d93225a93ab62ed7599a7a9cae4c33fd6a31d6112e99ae44cd728915b34d335ca659a1335cb35420bd9c94d968354cc516692d4f74eb9096d35395cb1cd53fc8b54cc466840d75529c89d282b8aa471b4962272b92c4c3598cd5a4a99899f29)))))
(br 106 (k 4 7 0x579fea9244db0694a53d579225b5fec1) (br 141 (k 4 7 0xa925ccf2b6cd12e52a7e26eb660bfce1) (br 96 (k 6 13 0x2acc70834b44d5589f29d66af1326ca4294a4490a624c952a5094aad5b4cd061434cd568385883819a62a69915669da529268e2252ab53b34598b3819b6ff) (k 7 15 0xab5f498ca4908ff6c8a4cc56a26685b34b52a55b431214f6624494a598d32ceb656d3d4c8a9484b52b6cd384e229c6b22c8356c53b0cb35b95b4a467aa4baad55b2f047a52aaaca6d6349918ead27a63cb5525a89adb4939872d4f5b20a3311493594e4193626c8f61a5cada926ca959a27e59d952933e4311)))))))
(br 110
(br 152 (br 144 (k 5 8 0x6ab2c608c76fc0cdb18e54a9214e8bb04d55cc2ccf2c2638c754a9351) (br 102 (k 5 9 0x9ab2cc30a3b6d3685976b926b6119654b1c65a665d98630d336db3329) (br 84 (k 4 7 0x4e4d532d0b1fe57b0436d826aae4aba5f29) (k 6 15 0x4897a384b136ce4ba86b95f033fcd531cdb4d6d2c493345c8ba9c8b9b6454d57229cdf4ce522068bdd4954c85d9b665dc672c1)))) (br 136 (k 3 4 0x252d930539) (br 148 (k 4 6 0x16250aa53929e6fb04d9) (k 5 15 0x50a5e25e5ba6a8de2481966991c481a8ae2b091b9cb64b111d53c6dc9e72c1))))
(br 101 (k 5 9 0x4ecc642f1e3b917211825a99a2acb969917170b55c88ba4c8360b6cbd) (br 107 (br 106 (k 3 6 0x22e5eaec932acdb) (br 148 (k 4 9 0x22e06498b724db65d9a6c127ea7c452f) (br 127 (k 2 2 0x1211b6c1) (br 92 (k 5 12 0x1225396a27b398ba05494fd350b74b54d85c842ed828896e95176479865bb6cbd) (k 7 15 0x5d49133481a7e6da6a48da5210db8ea7a5899a90ce42dc972be062bccd418a71fcaf49936344bd48511699866da3c50d2f34511b4a7220c1e54e57a4cd326cc32f4db47df4609222aa42668d32bc9cb351e650db889cc978e15696e50e22ab))))) (k 8 13 0x12d819a6df207114bc34dbe2c2aba0d5b2558227aadc0d4b4ccc3889ab4f08b52c9b29eab1375b81890ae6c137d2f3567699961356164ccb74ed86a715b4cdfe94933638489fe57b0444ad4969295aab6c25b87f95ec1484a96a8c15d4b54b622136a5c0d3b56e5eb3132888b525cb35b8cd25cb55684352d356084194eab2ccd330ede3044792a45d69adadac49e440d9a60a644aa26c222256aa5751a6c12d4c37f9ab43))))))))))
  · exact (br 156
(br 133
(br 140 (k 7 15 0x26c1533f41a936317a4fd0d332b64190d65853ab70da7b345cd83399492f517a1a673b0b0ab6afad3438691e6a891b198e99cc42a50255e829896f2a52224581505b24fd829998f1d16123d6f3562e46ca6b564232d5b63b8445c5f8e64fb6ede6a94d4c48bceccf56d8f13) (br 134 (k 6 11 0x246b69ee046549131cb5acabaa1287410a1a933f5d51b29b0e0a6b8b352711657a7e50f0f31509332110692ab649521a79494963a27ea6d3d251f75b9389756e26d9) (br 125 (k 6 11 0x285414749115b93a92928c789b6463ac44896131d4a5496166aa657a7ec13844ee86b994f5653b2775d536a663a5321) (br 137 (br 112 (k 5 10 0x4f4652fc9b5bc27ccf32ea630aa5196c14c4cf6393a6ac5c4c62eada9f49) (k 7 15 0x246a69dac6a1aab172f5490912866a5553d615b663ca42048b20ccb17e47b6ea6398414e9aa54d529492927483a0448a2c94aa5179a89389397d0e4ed6f5fa2c631ac4f45b4391e4bb2c9e97e9324492a7a7363b042fcd58ba6a5e8b56d8a9a526ab6caf4d53617b293556e2948b25c9b2fd8ed9)) (br 152 (k 5 10 0x3348f53643531535553b50e2ea49625e81ceaa63b364325) (br 158 (k 2 3 0x11d49ce1) (k 7 15 0x53c934cc18e6dafca760dccb99212f69f6933c31ee6bb99eb4b2c24d8e419b65ed6c94a3a30521364e1b0831c5ca7c84bd32cdb2426d9cc70a3a931765ecce4a19b21242e1aaab70711d4ece153ab62ee6da2ecd2b73b474bbab6e192d0d49)))))))
(br 131
(br 93 (k 6 13 0x1b28ca431b55c8ca43434cc2a2a0b652127ec18d9b6658c136696485f71d2363055bb091b6c8c194cec9ba1b31) (br 89 (k 6 14 0x14b08f6da6a36c8b2f69b4d531a9a2e54d5122e6e28248c5cbd4d6971309b6d8db61d0c44c9d4a596cd89bab31748465d4e97331c28ebec60899304b1948a732ec24953145c94ccea73b) (br 109 (br 97 (k 5 13 0x1510eaa124454c8f46e262fa6e92913496b6d94c454c652116a4dc9d2455311) (k 7 15 0x13b0a72d97ea58864da6eadd0d6311d53d3b4c54eb199652d634d98ca38d6b789dd4f062fccbb99cc2949129c9b464a98ea4c38922336f25a6aa9e83f8ae49a6b534dc8ba6b6f26b2956d82988cd4b5354c517889378c8a12d47309eaa6525a94a9baa69b25c1ecb22755d48a9db313)) (k 8 15 0x43d4d63090a2ee158cafa989b13d4dae71d58d271b23a70d0c56ea6a18e73b0938ba424c4935497b330ac97ad9484b14651d08b14e2eadb863646d5b99852e0d3356e76c313e35a962529f658f639888ca519385364a5196189327c499ec731529b4089da9f29236a7afa94a7d1613a49986659173715c2d5333666e8126e45a7661a3c1fccf24c8b30ccb9b9b298d4c22d2661dbe2e465312c4d95ec4ca7ac69d9528e88b20537116cd3851d90857ab74f4761afb))))
(br 125
(br 142 (k 6 12 0x17118471506d26794a6eaa494aca99c842b54a30a8ca44a5335b65486da4566579331bb2959642c1242e1) (br 112 (k 6 13 0x9e8e2a4a5f134cd25465270a7598b356d3b4dd4354e4a88a373f22693925a9ac2226afac75b33d514cd474fd278dcd49fa9a8da6f21) (br 137 (br 96 (k 5 8 0x1252ba0d68b20d2215a8b52b1c63ab22754d2a9274954a56cd218f334a5194899adb) (br 140 (k 4 6 0x3551b2b65999ec718edb13b63a9f35) (br 108 (k 5 9 0x13d2246149b63a945069e4da7a205112470ad0accb3a7ab99665f98f5b18e26566dd) (k 7 15 0x2053b544434dbc08ab41244aa8751f4cdc8b824bf523350da492f26a6eccd29488a52cccf374e21c555524ad99e914090d5542961aa9524db44c443e9224dd574be229910d4d62263848c44cd31eb6529ba46e9aa118e9a93531e52b1)))) (k 7 14 0x1214cd254b44ce426db049bc448d9b6869828ca7f634bc9790d4d6525be428ca8e54ccd4867ea182be6f2135490ca4c7466664354b4f0c16d9439f962167612a49fb1c4cd8edb35632948c78d91b2c66a13e911439fab66ea9a24566d929a598cdad9971986933266b2a7f375850d4a643272b6669ba9f982588b3334af8ca5e9691993a5231c6eca6433b))))
(br 137
(br 94
(k 6 9 0x36ccb33cdd143192cc63ae331131618914b566b10812454a30eb66e89d1f4991642ca05411128ca4566d9)
(br 89
(br 88 (k 6 10 0x14e6d5ec490ca1ca82c718e20a52971541d4ca1ca8253aa43691a39b040aaaeaa2811cea64ce6e1178d4958e2265291) (br 96 (k 6 13 0x9d4dcd516a6cd4c4e932c70da2b6e33525218f3356d29368328825f95a44e15254c6e256d29d2a44219375bc4cb54b210ca7a99ba63892d3cbf4666a731169d853d2d3ba9a6aaf) (br 112 (k 7 13 0x6159753d1914f4f70a92a6e56ccb939855c65e98d4c4da7a8cd743663224ac735553a78d51ed319789b15b4b32e6f492cab7aa252cb51ee7a32d3b9988b70d33d79514f74226ccb67a6317266a888ca76de274b520c916396f546a735) (k 7 15 0x2ce45a76a89811a51da092224632a94c44cd4a5953329e623e95331cdd52c86d44a598f3356c56e1aaaca5222d4914cc4488a828c94a0d24c8ea52a454121b11d2886aba6eb42912947125eada33111ba96d04da1eca70ea409b65b88952a4436d4b488c486aba96a3a6ed454114b110db4893a4089d2057e449c6e223a57d05116a8b8b0caf1f486a5e8bc467ad9))))
(br 109
(br 96 (k 8 15 0x12e4f96f3316e6b56c54d7114aa94f89f4992e294a12a57e274a1244a55b8b43550e398892b4569ac4715a834f8bf4992e4dd291cd9659ccd17ca55b90c5494a568569ac4720d3e332b88f68bafd264b93746cd55b91b4dd53659644ce628e85332d3324cbf528651b88ed5c4f194568e232a948214f43ccd6f258651162da94be0d73324d6f126a55a55b09d549425a94152de4ab89e32cc4d211e388caa52dc1ad3e5f932b52e2aea84e6233335455b4a522c715a8c865244949ed41a793309163a535b4964e5be2f35) (k 7 13 0x26234986a914298b34a6ad22a662ada44989129924e868a91855913a368be912669a4f49b4652e21a912a5125355b4353d1529eab72d98c44a518e86aa653ca0aa38522450a6d3d528b726cbf2d4a727aa5b495335493c36b6d911153d36c0a6ab3b36998496b74f2b53d1024893288e152e4449913d54d6d1329))
(br 97
(k 6 12 0x58a6ab3ababba4f1b26a6796298d4c8c9b3374a44c48b155889b2a55666ebe8d92c4e14c6a647c5c1692454a1c8baa98885ac45320913696b1122d429885496b5b25c50b75b30d)
(br 101
(br 134 (k 2 3 0x9e93311) (br 139 (k 6 11 0x55d332d45295a5496a9d2ae93a76a5b2e09629a1c8f24cbda5e979997f65dafb7b1c594da5ed4b6387b23e665acdc594dd4c5261ba98cf5652b99f53) (br 99 (k 6 15 0x5651d24d0e70b048cd34c1926a5375310caa7a3256cccab860a9b33374ca1cdbcb8952a492faecf46ed94609bb29) (k 5 8 0x98a5f114641fea25a84fdbd9946e6629ea99491735))))
(br 69
(br 73 (k 5 8 0x49c9a8be53aa4bf0bf88a626cc348ca9e3294f59d1b2997ec70be12c86e257f17) (k 6 15 0x5693e9db1d0d45c4a53e5b810d4a4eb8414c6752b6491284bf2b58e3661b5b1534a50d46d372453e1b2a5244ad639fc639aca7))
(br 65 (k 6 15 0x46ca126c24f1b56c9f9a931365354daa40ca9eaa6364f56e5f82a54248a22dd2fcad25d3133d3635b1c25d362b6a913663a849188a6226db30d0af27cbf3d98e5eccf4f53717) (br 61 (k 6 12 0x1114c4d90bf204764793a278c6b794f4a4376529b4fcd4bd97e4f82969737355371714b49ab29a84c8ec4f45c6309b4df3693a3652e2e9f88a6214f6713c6345db30d) (br 57 (k 5 11 0x4be0dbf5ec6b1fccf4da76c70912849f4da370d) (br 53 (k 5 10 0x4a51b49c9b12e988913858253d3d5a8c13747d5b93656b1c31d371716e4c8c729db30d) (br 77 (k 7 13 0x46d378ca626c8d9465994a66aa907f4b9ba1b3833073d52a621c28889155f127f27f2e14c8c9fc6ca32988a5274b52dc9f7090eb63747093250a2254a95314984a55270d04ad2459ec712613e4e90293d58a8c44e1cbb0613a910e59e4dcbdb1d4b27e7b170a4912a98893d19f29509229889729db30d) (br 141 (k 5 8 0x16729c59d279aaa4b9a329ea6e9797f4dcdd5fb1c53a7a5f9b30d) (k 7 15 0x14f3504faa6522f94e4c9b30d2fc8c8b23e8ca1d97ec7111284d98696e4a4c12ce1b63a2e16cc72bccf4784f4650bc96c733cb71590d31d1723c762525b434b72f90d53d2c40a968b93e6397f7b0a5a9d528b98f6b)))))))))))))
(br 141 (k 8 14 0x50cbf4dc61d6c32e2e9f927266cd6d91d2458ec1183212c49b97e26f3f25ccf27ec0d6d36282c74859622d3f56d86e12b66591232e9a609b64bd376195e2e6934cd4330d63708cb50e7656cc32fd432f4cb1365f996c726e65b6e4f1911950d37938bd48586485614f529305258e89b30ccb0cd8ca2f439db744d91e6597e2444da6eb9d64bf6689b2b2245361b4dda197ec36c8c3578911bacd8ca422441765ad6d362246d376865366ed91862043a26d3ea932ca8849a6c8f54cd191ec3ad9965f9535fe8f119394724253a6ea1b663b0d) (br 151 (k 3 6 0x9e8b3c662f3352d0d) (br 153 (k 7 13 0x15b50d351313366ea1c5c8324ccb22ec322f3d15b63996909aa6182cd2266cdcd56d898b856349cbb5ed3b19ab7a6ecb26ea4b6cc38bc64ad818257d66433750d769d8609623eb1c9d65937275862869b99ac1464b3365b725) (br 157 (k 5 11 0xb3b989adccdba3c94cb0e132cc12c5666d9862ce335b233430c38c84da86bb30ccb5be4b17) (br 165 (k 3 4 0x6eb2cdb1436c9970d) (br 109 (br 169 (k 3 5 0xd91b253ca53358325) (k 6 15 0x46416a56a6cc350ca512252acccbad8b350c8994a4209136481adcdca6c347316639b54c78c886a7e60d6e63270a1b65314864e50cb360ae725)) (k 5 8 0x599528ba6c3661a8cd6c8689d54d374362ecb086a1c6b93898c3525294dd45d86bb)))))))))))
(br 144
(br 142
(br 125 (br 112 (k 3 3 0x24f0d26737) (k 7 15 0x86a6e8926e2cd64b2aa285d249916b29129a19072956949ae6999370af94a16a8d0d73236a8cccb32e86794ab9a66599776250cb320c42555296a5491fe50cb386e247ff14b49ba4cd9e59e74e22cd074caa44cd2f8d8a7ccdfe2ae8dccc8363868a9f3315e3999a99d966e1a25dd0d332cc584b5389129109f22cb3579cc99bfe52c1)) (br 131 (br 133 (br 185 (k 2 3 0x11746d43) (k 5 15 0xb52a4654a92548d1dd26218bf2f4a91dcc62bcd627cdd29ce6679766dd0d83)) (k 6 12 0x30c549c26191b49ad7435ccb98c1a195261aecb308d65491304a9a1b6ccb0a7304a96d976598b3658db33e874b)) (k 6 15 0x10b4ed3331d372ccff4bc42cb332d52978c4c6cd9244c149e6edd1372fd7350cc38d96646d9646db633a57b0e4aae225571418955d9b74313f4a4dba1e0c93dcccb859ff0d)))
(br 93
(br 112
(br 140 (k 4 6 0xc70a7468db8d166a6d748593f7d986566370d) (br 134 (k 5 9 0x27f650ff5123e4dcfea6b3a97c6c4cb2c4cb0cb8b3b0b) (br 125 (br 155 (k 2 3 0x9b2255d) (k 6 15 0x409223cad24cdb5792bb5550d4913244a924915cbca92652da6593f928c167686a4aff1b08dd649b92a92ff)) (k 6 14 0x10232840a957f2d4998d98f6d093acee64d97e448a72169b2fc896c8c1bcc945366685abb550a518f4d8fa7e599974907d4b54d8f9aab788127e37431664b5829fabb372925265a4c899c6a9b31))))
(br 152 (k 6 13 0xbd0d58fa3232dba2330b3fe1aa9012c356d2f4ddc6922548204f257a7ea4c9445d34da50d33ba90d5aa847f94a549429689a4c8ba8ca9a2bdbac1) (br 157 (br 140 (k 4 6 0x534bd1678d29a5e8fb434ccc3) (k 6 15 0x11706d30aa688db0b64912643faa45fac2c152854932a53e854a950e50cb32a4a14d9871f292ac97e1371f4dc6b136b329cbf6c92222477167612fd8325)) (br 127 (k 6 13 0xa6b6491304499866d93fa5aaea3a67072aabfd2459965a9a6631ad1951506ef332f69fd2e0e619966dcdc56549509071228960c94535072cc91295f6619b70d1519f93f51e36619b719) (k 7 15 0x464346a9cfd378dae6a5886cfca5c6e871f11f46636a9a533326e4a68699c1d170a9b6cc35ce3e304305514466e639ab1f99860d4e161b661c7ccba186e9e54d4fcc1444999864da16d95a4244c1a98dd2cd3f3066e899292932cdb42e1a294af5353f2252915e9f94d586a2d9142992449b98e24932a926eb094aa6b05f621ac58fa9b9ab434ce3327)))))
(br 163
(br 89
(k 6 13 0x3860e97d2c122929374352e4e9ba0e99b6c5496b36e66ff24e6e8a72963f3b2769ba669793e839fecb)
(br 101
(k 6 12 0x41d4f4ec5ecc5271f49b126ff1164b8b14db8486a4e26e0e8d91b4edfe9f1435494a70a6e97a6685a367f97a83)
(br 109 (k 6 9 0x11f23e9ba0ecd20e9b2169ba674f24a9ba8699ceca18d650d362534342d07271735ad4b8390652d3b9ba66ff) (br 77 (br 157 (k 4 8 0x1254dcdd8da3f433fd27) (br 141 (k 4 7 0x8354d8726e4dd26d1aa656686e1232ff) (br 161 (k 3 5 0x6ed4c9f25a66e4d57) (br 185 (k 3 5 0x7349d9355d4b) (br 65 (k 1 1 0x11f) (k 6 15 0x29dab52d27315dc98916a5d64af23ecd49d4f053a98cc4c6a619b936adc3c5987a798c53a0ea79cc29ece83a9fa3)))))) (k 6 9 0x17314c5ccb78f9cc53a328fa0c17c37c58e1398a1b855e2dc25e2c7317eaf989535ed4150d33a7a4e93)))))
(br 170
(br 65
(k 7 13 0xb4c7c30e3f3f5253134498cdc4dd2f659274ddb68bd0cff0cd9ba5e709434a4c7939fefb13731d29175689b2ff7da2eb59863055165ccc4c67e4587a4a95e8c91e6aa530b26e8c87d95ebbb05194bd9a32dff1b)
(br 58 (k 7 14 0x54d835cca998e9b93749b349ba965967eff25e83a3e9bb8463a524a6f639ae72724e94d0c3fed6a592931c6c962ff1fe9bb8463c9c70a4eb37dccc8fa6e8ca0e8b8a19a36d5fd37495199396d5fca74dd25465fe46662db24e49d31a9857d4cdb3193f39931506e61b67da4a94d4f062bd3f36e66119a7a4a7daeeaf386870b266a59291ce86c32f2cc9b24ca521b294becdb30d25465ff1b) (br 51 (k 6 12 0xcb50d3316e938a52dcbd7f87d2ddc2fb1825496edb1fe9bc6c57982b3183498931cc1ce169ba9927a18498c63598e39bee6649d313854359943135194c537524cd3fdb661829a5e8cb34af3fe3691) (br 44 (k 6 12 0x15350c60aa265ccc66b6cb342c4cdff1b0cd8fb06618db99a1654d4b18c932ccdb30d16376a2334dd36d8228699986cd3fe3691) (br 37 (k 6 12 0x4dccb45c938e657c2d1b1f68d8cd5451b659b73317766a4e70d0c57accb5aa61668cabcc199894bee864d88b6d88b618af292948e68ca2e1623294b34af3fe3691) (br 30 (k 6 12 0x1273fdf6445196da1661cfcae97a6e9544699a6d9bac10fb499b6599868b0a92c577669ff1b26641db63055122cc6aba32b85f64fe165dc99bfe369f) (br 23 (k 7 15 0xfa50e4e529c2fb26c7db6c669c27f936cb27e57c2c839337fc6c6193685847ee28cb6c8fbec6ac2cc39f8356173f2ccc3c389fa52fb52d0b36c621ba66bec7b26cdb30c55a888cbec9b42cc357894bed6b52d431128cb6d8213661aeecd2bc61bfe3691) (br 16 (k 6 10 0x8b46cdb50c465b73329629aff49ce17da86464c16dacc7fa52c31f665a366d88646cdba18939c231beccb9984ca3294a449711999abd669f) (k 8 15 0x186989febd0ff36d348c93294a344667ea8a3660b3454a92dd23ea8a5215efb16d6b998fba1a962636d13537525196d8af22d862be16053acb0caf3fe379b0e1335f63d9362636d4dca76d8af61a16232cd2bcff8dedc47d297daa6a18a9cfcaf858ff8ddfc32e664c5336d94b32d197f8a8bfc7fcdc544b77fa9a92ccd432e6a194d99c9cae8fae17da2e102b798f3f0fba99268ca2caf859374649faa699bfe369f)))))))))
(br 79 (br 198 (k 6 12 0xa1a9e83a4f0b4ec1631b70a6e50e4e49dfe50e76fb2367d9fe9da4edb1124c92641927a1b2c6d9fe93a2e9da8665acc999b636cb34cd197f89fa66ff1b254c9ce17da2e1bad92a61771) (br 205 (k 6 13 0x9bb06b9a4efb24f4345d3b1fe9dc6c52e4e7fa0e3fe36db2870b1f665a76a5a2ea1acca5a8699a4e4cd37434e129e9fbfca6c9df650d968b8cd4c4e149e1771) (br 212 (k 7 13 0x42cff49c1c5194948332e1693d0c4a597332cc92b6c586da4a9ba8690d709337f9434364efb1f6a1a7665866d44ff4ee363ec9dbfd17b799e32d076054f27e96b8454a928ccc53b49e163fd1b41e537f) (br 184 (k 7 12 0x41d0d49d31306496a70b0e12bc4da0ccb85d0c3852765ccca59964dacc92a324c60e85b6c2f55d37652398b0db5028696131d4d4364e5289fadf530939bd2d7349cae97abaa9a2264b33465fe21a89665915e5692dabca1ad9465c2fb) (k 7 15 0x19b075253750d193fc375194d94e0e75360d7383c2d3b1ec26e168326e4dd3f41d0b7097350e4e4dd277f95360d439dbec93a769b8a1c9df67fa3624e0edb22e8d9063ed27a18a933526cb13b49df649dfe52e0e8b996b3))))) (k 7 12 0x60d0b30624e176b2177323e949295661753094bed274b22e5492949df61530b49d2947d3743049d6589224a94a5197dccc37519b5a964a50d15286c9cff21ae17da86b320e7fa62585318fa1a3fe32db26694936a990d3fe96459292a5114351920db6c3))))))
(br 141
(br 142
(br 112 (k 4 6 0x669b30d2c2a4c5cc715e568f25aa5ad1) (br 108 (k 6 11 0x12526c664bd92d0c5fb45371514a5416d9525e8c35462e24da3071376da931329ac0a92b493f49ea30d) (br 96 (k 6 13 0x5452d2644fe82a90db99a4e838db92a7a1b68398f5da0a2e9fd65615a47da166d9ba44d3d63a7f29) (br 104 (k 6 15 0x89926c74cca4a1a3ec89a1a63a6cdb1f6839b655a8a444cea2d2e0436d52612ba31d33549e4ace342a2a4d35074fdb6859497d8974fd362f2acd471ab526e54626a4a5283b34a1a6e2d60f2d) (k 4 5 0x9fd0471244a4a7e6ea0f51)))))
(br 163
(br 157 (k 5 9 0x5d9971f2fd3741c8f9ba8394c2a55d345366586698db74320f33) (br 112 (k 7 13 0x9b3ed3349c54d4358d36419965d96345cd412a91a886d544916684f6b7595242b5123491a528f25053b69968bf2dc511265f16f5b4fd076cc344fd6d33d36939fe435372fec632cbf305064b5a35b45fc95494f49fa9a66c7063a6d9a859591e4cd96848bed374950742d6ad1) (br 147 (k 6 11 0x47c869836ce3e9304fa4da34d90d5dd6ccb21afb2b620e3e31ca618e279171f49d8c23e92d75b62b66eb661b4315b1b266d55bd223a38f925376864461b53) (k 8 15 0x1cf06a9a679f0db1cf0699849afedba1e2c18e4fa4f0630e97e0cc613e9339b4656d874bea64a519a1a6c399294fd5364d0632cdba18db99ddc3984fa0d0750c734d86399c8f27d264652930596506164655341db76327e4d53f31cbd6c9621533531d3f60d33889822f4b12f69f97a99aa6d983820d3e4da5efb689ba305492f4d1929254fc36cc794a829ea5e9ab66932ce47a0e97d8c2f66a9ea4b438cbfc4652f20eff4d976af))))
(br 170
(br 108 (k 8 15 0x14efb42c63a6cc322683a5288a32db071306f65ec6239cd4899fe6058d5464e66889a456d0f66e9f42887226a96d2832c26a98244561b48d131cbdc68a51ba915b4cda88f42fcb76d852d4d8e68892d34dd5a692334306f6912a2311b6739a92c3e99a3ecc31864725391126a88c47322289489646694a5b95e584d11c51119b511ead22f4b7226c724ed125288d4cdb0cdbd86239cd522670af2dda22a43d926a563986295b614a6d11b8d0e6cd9a9d44d8a92f5356195e23eada8753939febb14eb3a7a9b8cd83856d4a388f7354cc9fc9df69f) (k 8 13 0x4ce05611f420e9948d44611b46d9164c98ecd13536ea2293412849fd45358c9410ba4cc66ba5453d526d2a90c75463254ac444ccd4caf22bc7db355215a4c99b81ac8cd244bb2267f99adb2a53f2269d9fec78c83fdb654d7454da448ab29d9fec794b045e95a23eada67195844d9b7492335112e6da0f29668a6c6494a332719b594ed5219afb60b443752205ccda7dcd549b691f5969b69548c6ad3133fd8311))
(br 93
(br 112 (br 139 (k 4 9 0xad96a9b4dcbf1ed3f304cb) (k 6 15 0x5267efb4dc60c64cb2b6b4a9224aa4a3297cfd371324fac75b5347b6caba4e8b4a24a51e49d3665b0d15b1ec5f8f9064ce6e295962953f928d94fe32c7)) (br 127 (k 4 10 0x8ce367ea68a952beccb3048c9b30718325) (br 97 (br 136 (k 5 11 0x13d46486a7ebfa6cdd08ccfd374f6fea4a4eb6b1a4d6c71f) (k 6 15 0x54522a12d2a908fa4b595b5271d877118b0a331fad8529de862990d495374648fa4b59418acc5d0d4fd3b83848c3536d909fc7c9b41d5329)) (k 7 15 0x495294648ca6c47d254dd076ca92a506e94b5124a9aa449aa2ec124aa8aa78121b791836923e92aff61093b9a86a9ac7416c89fd0ccb3765226aa6d6d7f32c54e7ea5a831f37486a7e6ecde22126a1cfcc736cb2a9a97a7aa1c363327))))
(br 177
(br 86
(k 6 15 0xa49b7134f4fb41c25ccf2962683a167d8a945897295066db44b1117a0850eda44ab29ec4d1f3ee52c10b2bcad2348912d32d3361a244b568a2ee109da9297535076690d526a24d58319)
(br 72
(k 7 15 0xc71355053349d3e5cd8e5341c8697c22d536898ebf26a9b92712737ad99e525434dd278f94950d1994a0e9da6c59d133d8939eca6a9a862dccf25cc7334ff318e62dcaf41936fb2667095e41e7693c2c4d61a83a8224cff2dd358c962435c226e97c353545e2294b0c4cd2949e269ba1a4ee0edb)
(br 58
(k 6 12 0x11928294b65512335d222949c32d14a579c2c12526c8929998ecd094cd433536d136e261cc8726caf1f4a5385277d8a0aa4b5334e13661a5745496edb436329f)
(br 51
(k 6 14 0x16e45d5ed957468cb4578cb93986a931a6c9b62fd8ecd20e458f660c7f6fc89d6d368589bc4d5350c6305c7714c7326df66d88caa49d335969f)
(br 44
(br 79 (br 125 (k 4 7 0x1cc8b0fe67a1ca526c60b8527) (br 134 (k 3 6 0x33519384d92d4bd) (k 6 15 0x1675bd5f49c2f49917134dc4742c4a5526696a334b1226329b13677282a49c24da528cb2c6d97a8b93707))) (k 5 10 0x24cdb6399646586a92fc889a2709b2a519a6ca929a92a6dadcbd))
(br 37 (k 7 12 0x6523d0723283a1acb42c731ec8b0d941cb5a085499a5ac4cf632a6c9ba0edb11349cf6318e645936fb0b4dd4d511fb498f11548b48faa93363213354a94af3fc63b35a2274cd7090b4cd5b5bcff45d1f4ddb231d1736d8283) (br 30 (k 7 13 0xa92dcaf152689c2971365e9166d9f68fa94889291c552dd1a2549966da2e63b042b6a4ccdfe93836e22a9224b107d4f55266b4468912c1292ac93244b86261755497a44d6c65a5c66b063236cbd45e0e2bcb52f61a9f) (br 23 (k 6 10 0x732bcff49c6099e83a4d0b36ccb19e9b19a2fc8ca1a8faa69a17ad90fa4b912a9b4919445ba19a709973531cdb45d8283) (br 16 (k 6 10 0xc726e23c4cf63fcc6fb286328f62a4cd2d62631a6c2993631b2cdb09b30cf68591f4652e1b268aa4afa68d11f68fb654a0d2d9465116e8cb36d8283) (br 198 (k 6 9 0x9aa6ed9574889a32d18ecd14a5799666b04869277d95144444ad3418987fa76579c2c118ecd366329f) (k 7 15 0xdb42c3d8c639bec498c6cb0a9364cd288d95091a5aa6c253675bd5f49c8f1526696a9b36e26334c14a519658bd4cd1726e0e44ccb41e1a1ec631cc8b26d277dea42fcb73d8da4b52e4cd4a26ad957497b352da691347d19b48a1445ba294af384cd6089d2eab492d31cdb8892768aa49998ecd11f3ee9a47d12529bad91b68bb075283)))))))))))
(br 191
(br 72
(k 6 13 0x3ed0767591524859366db4449ea24e90733d9b192c47d95e68a2ee11b6c118e869592a529195199aa0e9b91315b9aa529ba4e9329df6858cd1526aa226d235362763591f1329db69f)
(br 65 (k 6 11 0x4645ee869ec4ce145c3ed25adaa6ff141afc9c3ed8337232869f73f0a56895112e9fb3632226af282a50dacd608cd305c2ad) (br 58 (k 6 14 0xcd5498e58ca4949b6d138466c6483a3225266a333512656aa55331d0d89927859133fd272829ba7e7b7d854a3288c4ca76d84394ac12a463b35969f) (br 86 (br 97 (k 3 4 0xa1143192c4e1) (k 6 15 0x22e9b0e14666a549a25ea1b13182948d12c4e14dd4c18266892d14a5199a8994a6a6a4a7e4fd494655219ae14661a8ba4c44ca53fccd60a92688cd31e32db)) (br 101 (k 4 6 0xa9129899f68cb043698ecd) (br 109 (k 3 6 0x1370c141d6a52c4ca7) (br 77 (k 5 9 0x4a51189a0e8caa463b3429e4a8ca0ed927e45e0eb5) (k 6 15 0x345199aa829bc4c4dd3557b3ec59fe4d4a5938549514b49d2a6d23fcd493abe9bded6720e47d4c9bb1ca09c30d89a4d0b))))))))
(k 7 14 0x13e8b86099a7d9b7512a260a5a669e5a35926a36c9dd452d1b6c11247968da489264b112d2d4c1336b2bc90d45d122051734532e1282b5ace28486b8483b46b236cc7a6ac21230da889ab353ab48ff1a2cd3858319)))))))
(br 150
(br 142
(k 7 15 0x15120ec2b6cbcd753f2522da54ca55d645b644d37252dbc2a7e8bb05490a96d93b55e2e9fcc483b0611a67a4e2641a8699a7608d33d8e40a526ac4d3644d372a5494a5b618f130cf89a5e8fccd6618eb0d445358e6ad242b56a2bd83297db44292c729317899a2345f6e11b685a660c246a6471166d53062644da256579385499b95d14e89d05692175922e68d460ed9)
(br 93
(br 112 (k 7 14 0x1ab171333ca926cb1c99a96619964cd664593342d8f1f28655cc73661661c34ada4a93a1613b1f4bd374cd271b325598998dab4acd0bb395942eba2cd0ba4a6a1126d524592647f09927d1246b661afb) (k 6 15 0x2832730c27ab6ac2fb41cdb27ab6a0e9aaf333495fe93c453b4c492a1aa195129b414464e1077dc35fe495299db641f7274453152935579254d5fec1))
(br 163
(k 7 14 0x26288c3494a871f1670713788a7e83a3e9289a98e9fc45257f85aa933750c88aa2a4cbd25159505495a56645c7dc2545295052550e4efb4ec53c56c953b7da6283a5265ccc335318f93152483a92d192849d3798b461adb24a52927a09626095e9d86cc34d131dc221a8fda4b52a6c74ce62384a1abe930b)
(br 86
(br 112 (k 6 11 0x166813fcd54348b8a1b0e1a081ac982a09b566891a48598626ccb30cfe30d639996abfd249aa7ea49a23ec8b26cb30cd89a4ec332e1b691162d9173fa66c696a99) (br 104 (br 198 (k 5 10 0x26cb334c4c1371342cd2af1365796616d938989244ed236c229b68754933310d2a88c224932a5) (br 191 (k 5 11 0x6b13163a6e6aa529b26263c2c8bac693cec8310b41a5244d1f4dbec4d94ab3) (k 7 15 0x58c5ac2c54a168b4ec31d7d5c4504cdb8c35373552989a769b18226cb7248b72d84ba6c7d294da5aa66db0a0c4d3b4d94ab3141b4ac24caf229b51ac96d2c35994bec22c9b8991f2d5336da7644d07435f626c8b31e17a906d22f576da669d92952616599274a5f79b))) (k 7 13 0x33cb341d2f0895246989a0e8f8a266dc4b6ab266949b8d4489a4eb1ada3fefe66d04458fe2cd8e308c7668c71a4639f4cd94ac45855e7f963668cdac959528639527fb2c4f98e548f2db2ce62226ff226af33652c1)))
(br 184
(k 7 13 0x11149d4950c504d56c8898894d354c726e375bda22167364434a2582275c3131376256f89a2e9998685997310c36c982988b4accc770c7c2bdc294a226cc342872541e169996643468a22a4c95b627e9a9a24cdff111c268c350b0d986a4b277d88927a609132952444cc4b498541c63cf55244c4498aa2a490794ac444a525248966899ad32931cd554b4455cc70c58154692cc889b488926cd1acb86269f)
(br 177
(br 58
(k 7 14 0x56d374f4cb43622a0aa45062686b644394a66b0460ac31f11332d833121aaea6a8b98ee10c1224b189a0e8b86dc4cb34cc83b2c9fa6afb8887da8665a16a98686dc4ccb43662225c21f659c451749c85c35b29f)
(br 51
(br 79 (k 6 12 0x4f6a66d894e166aa4c4c54e2699cc438536459f6599fe6d9970d13349e267dade9fc2c86a2289c1c26cb34ce269da1717) (br 143 (k 2 3 0x5996ee1) (br 125 (k 4 9 0x1132bce13fd434cd3f42d27) (k 5 15 0xbf6d9264b99e6396e57c4c4591345db6b330d4316968982709b30b4cccb))))
(br 44
(k 6 13 0x2cca5689b2609c3131f6b59268bccd0b32c52c3454ab294c7c27eff26e2293a861129ec45592b2a0b4549292e11aa88ca62644d1145e0e34454c44d93861a9f)
(br 37 (br 79 (br 108 (k 1 1 0x107) (br 131 (k 1 1 0xb1) (k 6 15 0x62579889825e682ac8cf2c4972ccc1949123469270c4c68a9270c2c4f5852254989a4f3109b89a7685c5ca0a8665a16988a9335a22cdc30d))) (k 6 12 0x458d16d9262dd37134cd0b30c599866dc34cb1132bd0b49da2609c24ce22fb0692b634b65665b98254a529897b1f)) (br 30 (k 7 14 0x9aa7f1149c5e489888c7355a218e7353c89608d131dc31315b89a869998685997310c3549c2384c33fd6642d5f0d10d70c7c708b1444548aa3099ad10d568d2468b86261c313858a4c4d0b98a0e1264dc4cb38b8fb42ccb2f4b336e1a9f) (br 23 (k 7 13 0x1130c7608d23fbec932d67da6cc30529fcc189a2e7da1adb0fb5796f0b32c1671341db61b7132cc5aaaf174da669d8949831341e1649c9d8e14ed0b49f66691b2c6e758720e7f1b6aeb05f64a495305969f) (br 16 (k 7 12 0xad8b53f92b134ec44cf626d3b31bec85a7633df68b182cb0c189a66db16a6cacc4d53f88a4e19ad113d549131114a59b6459a6a63b04639a2e1898d144463b84ad9663fb661a4ccc332d0b988c12a63e83) (k 8 15 0x3649eac244c453118ee126ac125ea19b68ba6685b4453626b085ea6b13a78a6c4e92a18a4c4d2732d0b9e93330d0b32e623ed4330cdb32d0b86951384a9305314a63fa9222589c28691234552c48d141d3d5850d948cec4d1743692435b21c2949a2274d15495d5648945d831327e8bc1c25616599b665c349995b304954e93b41cfefbd4a7c22c9b0e6b2a9edb89a86999868589b22d0b50cb330cdb8699654511304e17d85bb84a9305318f813b1332cdb549331126285a2ec1152d138485a768bb653f8d))))))))
(br 101 (k 4 9 0x1534d622949c3132a73141d0d) (br 89 (k 4 5 0x13b691c2a49134cad4ad94ed9) (k 6 15 0x12956489a5847d2f16838e14a507858d634470cd4cdc5d3713107859cc89a0f3b047d2c8b9a21796c7326e269d9ec2a4e12dcaf4db1626e168313ba990ba18a92c45ab44e130626fb)))))))))
(br 147
(br 90
(br 137 (k 6 13 0xdb3ec3da6cb321a5103ddfcfb2cc9b348d12c49eb06524c93133c7b549633eca79ec3da6f36162709a43daa71a9f26a5a5595053731c59aa267ca5a24c48926b29609c2ad) (k 7 15 0x5991163c95172533b26c678d94a511599528bb0c495b25489eaa4c1948914956388b6c6da2ea1cc4709b294c2c23b256096288b2c4dcc74a69627db62cd2935a763fd3654cdb4a616d11b29885d93e59b6491264a14a45693f310c2acea292a9a9aa63116d91136d96344d985c345a4a9599120812356636912d1264a1949621227fca5822cc92a7c59aedb224b35345c2fb))
(br 108
(br 133 (k 4 7 0x14f3ec92d6d292b29fa530d1414a5071f25313) (br 137 (k 6 11 0x7d1cd665b98edb166aba8657bec88a6c7d936371661ed826e919304993552528911465254a746354c135a442228ca455d1d5b65e852966c15f537223299a91f24d4b56ea755) (br 125 (k 7 11 0x1612aaa39765ad0699d04b0cf459ca45854d1c2c14189a53470b06b63552b1909f6d98e1224f976b364c8350e7e4dd339ac9427c9d08358d3e3dabe9a28641aed6351e7e1424faecbdad9431cdba27cbb04fd368e948958ca44489cc1d502689224fa6c4fabd670d) (br 109 (k 7 15 0x2cc8eafc4d9764a5534ed6617753398bb61929505062ed1d99c7ca0a525064b4326692cf4166731bd224d9555fd065d9298e860d5452aed1d92cdc92b4461b2645d3fa193f11d5994279bd982b593d4dc6a9ff43b19179d92599c6450d4b5b97a5f8be3d84469ac0a32911cc4d5228eb0d670d) (k 6 12 0x1671f4954314192d4c92cfd1716639c649aa2e18e9b9aa94d74a7d4c92a533545d664d51949ccc9aa2e4fcdd494b189b3763a1b4dd5dc345dd4ca597717a19532533f45e76c3)))))
(br 102
(br 125 (k 4 7 0x5046393a86c64b127ec127ee1) (br 133 (k 5 10 0x47ce11c299b1ccb3752544c9d2630d2266ea622861b29) (br 97 (k 5 11 0x43449264252a93fcb76da2e36e1b192c4e12c711) (br 109 (k 6 12 0x992629f85727ec719663bfe32a91374ceb689a3f1121a4493ed11295850d68a22b703f9fe935493a46932509192ee2ca6b134f89d5bb0426da2a5) (br 153 (k 3 5 0x31cae95a9aa2ecb) (br 157 (k 0 0 0x0) (br 161 (k 4 6 0x25270c3517131384a586b2d3f) (k 7 15 0x1270d10d1718e478be3446896329129164994fc45194d84dab49106723d2657b16bda7c4d53f5b2d8d145cc72455535831c9f68a329b1ad0604dc44e14fc35173d8c19269f1ad554589f21aad15b6547d9713))))))))
(br 96
(br 174 (k 7 14 0x899ba44ca52bcff5489dc7cb1aa713ac91f50d13b4d052523a6e81cd3e57dfd9d5549155d2f89868a4448d863f290639a2fb50cbb1425993edb4890e5789f2bc4a6c691556271902c913595864a31d3f8c9f6e1) (br 168 (k 6 10 0x44ca0a5288b6c8fa8698a4a688cb89d4c32caf8ca4a196c754e27171294e9592a529bacd47d8fb56c6e9d98f3f) (br 180 (k 6 13 0x4f4a0a869e9a24a6263fe4a2451d8ca2298b6ca1a4a5f4dd98d4c465252a6a1c7db629a9e95f19505257d98385cfc504e18fa62928a0952aab1d2954e2735) (br 204 (k 7 15 0x27f1d54d6d534dd27a6893daca227092538511bc957446528c9b42537b6daa61b67e8b88c9b58fa52269e8a554942bc93daca4a5e65288ac270a329d02a73b1f3ec6d534dda0941929a242d35089a6afb714fe6236cd12657913aa98889fdb59d234bca757d949174fe3375) (br 210 (k 5 7 0x22298a32db26294d4c4c6b685a7b173525ee32466ea42d8f3f) (k 8 15 0x2529fc74dd2f270a220d341534ad5f53dac89fdfd574be5245d3f8c9b447d25ac89ed6532bc9854f57955d2f94ac24962270a329d0be9bb3138468c46b249492dc4d14c512345314c898a94af444ff5486ea7f31d491342ccb3ec48c7c8d23f9d1f69d5f652534639aab0c5c63cfe3375175989124caf22b53d688a988913474ff54cbacd4d1948db8cef445d3f8eadaa69ba564d14c4e15e46eca519368a0d65794645f47556ca6ebb1))))))
(br 78
(k 7 12 0x89a7a6adc48ed45410c74fea25461b19282a88998cd7430d69999f6899ba9111731d0d4fe32a109f244ad8990d4fd358f93f15186a8289265f63ecc331d3344e32e104faab1313586a4adb15b8cccea311)
(br 174 (k 7 11 0x33cada9a9f9ba991222eb818c919356e22eab8ca5424bc4fcdd4ca9b19a886e99e9fa9b19a0aa40fb48d4632b122644c835fc89cbd57948fb8c88ca4533152fb122b1c4c2cd22ada7e679e6a2d1112e1) (br 168 (br 60 (k 6 11 0x4d43ed3b9fa2e86c645d6328eca4d18d60d6b3999a31ae262cdf69d91254d3367b448eb8486a3a0b37dc36325d5199896236da2a9) (br 48 (k 5 7 0x9944531344b11a28b9ba50c9f2bcfb86c644fc61c363268a22a9) (br 42 (k 6 13 0x11754c6d9067da26c74cc53d655c632132508e26aa22db1a2929c2fb2e2929c288c4e1a1438c9c298c369a344e18e9ba91) (br 186 (k 7 14 0x435254448929a6ed0499cc498a649f99e44a23292c468afaa6a1a6ec644c51727e8bc655a232ad2ed47868a3aab295e9baa92224ca82988a3ae30d23652bc87dc35715563231112acb84868dd88a621f70d8c962265292251921aa9689c23d) (br 84 (k 5 11 0x1326ab62c9a5f292d319344569ab574444fd171f66ac363236d0d44cfb6890d4653336e238d) (k 6 15 0x88a644de7e8b88b3ed1186c6436cfb125a250959a091298962889324fd171a288c36324348d476522526258a223451244531386b226f3f3448f45c88c36322c6523d)))))) (k 7 13 0x9131c7f9ab3f1f70d2c46da2618f1336d0b98b443548f689ff4117d98b426896244d313ed3b46489db48cb3b7d2f44fd0b51e62d09a30dba84fe3286a26ad276b6a1a5c4b1be97b750ea9db54db291a289a324669a44e1b11))))))))
(br 165
(br 153 (br 163 (k 4 8 0x98c953b59a165ea6b07) (br 142 (k 5 7 0x1b270a62c72624a5f6858c14bcfb59b444a5824a5a247cff6cb6c70ab29b9bb17) (br 170 (k 5 11 0x68a92a8c946099a57aa3313fd2f42c98c4c53e2685ca517) (k 7 15 0x29288a63134bd1713189ca498c7c94a0e8fbec8bc2cdb2268fb0c29263a4ccb2ce266d9b219713335313fe5218f1336e1644d0b22270b2e2e9f182a49c2688c37f8e17d91383907cda5e859415262e928a4c4e52ad23e7fa0e8ba1692a523871abb)))) (k 7 14 0x1b29894270982a9c7d2f3fd0723aa0a6a988d130452a6260acc989669dd4c4a63b438fa228b9fedb059b84cd8fa6aa1a1a1ff11978a3b12aab02a0a92bb912e128f3b92bec58e3e9da6a98866936add8ca73ee528bb061f7294d531a1894a629dc7d17a9c2c47d378ea4a94a6213b1f6da76979fec3))
(br 168
(br 153 (br 125 (k 7 14 0x51ccd53c445494d5224dc811829d31d3eaa95b130ad167a1d8e272941c4895eb6962252ff2bd82ac9b2668d94fd494d5c32526e54d494d4d17099b1f0b1ca626aca7655d8e15ac7669ab192323fcc71ab4d689c31d) (k 8 15 0x5d98e58d319b9ab1915558cbb32e6230463b6cb332e3a1aa9b9ec45d4959a6a63aec54d673b26a638f2cb7091d36d9a465113845daaab1cdd8b17656d4d871f27645d354a5962b5864c5355dc1c2755551ca3aaadb30c9ea0ebb928252d14c5b72530cdd2ee3aff2324d51d7089f246222e25c4f6d2acc5ea3ac332d3b286ba971526aeafa22db94949347161174f8b356a3acb16656d6d3b1828ca2294ab6a6a624c54adb638db55459a0c13b5b24cdbb886ddc6ae9f26a2ccc76dd8c55db6aec75fe0ad2954db8931b1aaadb62c8c870a7ee2b18dbaab2e6f13)) (k 7 15 0x4a44d8e65dc7c4deb252c5d2f3fc6186ac75192fe61ad32949531a1a6e4a531253435adfe474c38bb6c949b25d931504d94a4c3444ff6dd4c8e9fe47cdb3753123a57ca46d95f191075dc5d2f3fd66c18385771f41ea64752f45d873b05264b11364d125e496f6b5891306e6a1c64b8a8ea1ca5feaca3e4652f668d9524274ad53d6668c7d2f7092954e76fb))
(br 171
(k 8 15 0x4a586a9a5e7fcec4a4d95264a88a2edb0b1a0ecd476529d8cd286336c7194ee6a8bc2c92a169d85daa6ff5b53b97a6efb1632be2688a3a3ed0b45c8bc4d1d5a9112d53a4a447632a9113476323edc29dae86ea0f0b3fc63a2f1311d2b626a99198ba6acb11963bec24b75345114a494d76263462e859f6db60863a17130bf6898efb0fb63a6a60a2ecb129524d189a168b9f62269f88b6c54b0d9a28683c2cff44c89a6a8bb0c2531d1d626db24a2bd6389bedb333)
(br 174
(br 153 (k 8 15 0x15589a17414f52f2829ec5c50ccb4dca6e4555a09f71d23b252c413db1d062644cfb8ea4ad11352ee4a97a2e8eb84a38e1929624954768d24182305b65d962ff334c39284d582a09635528283a5f63898609a3255063b2917189a3a579895d470a82992268e99ac1183250bb70a3a66987a70ba60a4a4963a61e645799a6191770e2d3a4745dc1cb1a3b130c18e99b1f9b8a4aab1325e83b34c347652226a7aaa70977754bd8f19) (k 7 14 0x119525612c4e1059c65fea7a3e8b8bba1ac629e689831f3fea6db26a94a5e7fa2e6e8e1929873b04dd0db0b64cd70982b8ad24f52528f2f8c94758c9b54d3b94947334bb8fbec58d8394919435171072d6c641ee3296691f2536360c8fa0d438e91d9d9c30b))
(br 177
(br 153
(br 108 (br 186 (k 5 7 0x10b669bb194bc669871f2161edf6aa859a45b713) (br 180 (k 4 7 0x18f194bc50549489071347463aa71f) (br 210 (k 3 5 0x7dd05194a549) (k 7 15 0x4a5a7625495ad112268ea76859261ed866da7468a0e276223d0db5ad6d62622a69b489ad42b73d5652988b12a48a9c7cdb3fd0b44d07b591f42d1da6a5f812528e9baa4943625114bd4d368c1265a76758941d111e96a3ed9bc91119a89f9ea3a949355563253693bd11f7da264998630ed6859b63fd77b1)))) (br 102 (k 6 15 0x45c89c2d1f23e0f6c78ca3afb11f3ee9247d0727d2942ea627e6acb02d2a92953e8e95acb26e5f898ee7fa2e7db6cc3) (k 8 15 0xff68a53134651f47447d07b6b3ac6a9b11131524ad89a5e3463e31c8f8ba3a141baafac0a0e97c4d1147652b5282889414a56a9d0acdac8ce252f2b34d3689ac4ca6c451947ed21ed0b226db3eccb5a91747d114a470c653a3448cacedb1b67fa17532333529b17de83fd52aca32949b494a7447d8ea9a528e91d7f8ff1291d4eda7621c298c45892b36b2634d226276328ea3f69cc9134bd1d47ca6a6b11152bccc49fa2e6da6b190fb639aa7faa769c688bd055529a2bca96ecc53513589a765788d70c64899fe4693abeca6eac1)))
(br 125 (k 5 13 0x4f50b3342ccd17099b1f19b370b54644b8a65a95e5d9b6a1b64c17f9362329b3fe7729) (br 109 (k 5 7 0x8ba3b0723a26cd98c9196682f8e32956e0f0b0b38ca3aff) (br 97 (k 4 11 0x23e8ea52d9335694bc4dc5c8ca533b54cff) (br 89 (k 3 6 0x1b260c7d2f3fd07) (br 161 (k 5 7 0x334b52528fb649aa3f6916a609cc3051fb491f6ca0c8e9c2bb) (br 133 (k 7 15 0x13d4c4318f6398cd17d271f19a2fccd98a0c9e8d92dacd8fb469b05a9b2bf13d2647cc63d8e64c50619b1f4de2c21c5f4997647d29477164a45a9b266c7d3639907670e18f9199aa3a94d3c98a3e529c24c5075b09b318f6365263997707) (k 4 8 0x1b28e9c31f41cff54c73))))))))
(br 180
(br 153 (br 142 (k 4 8 0xa0a336b51d4d0a7a7ac192d9caf24a7fa5f3f) (br 163 (k 1 1 0x119) (br 170 (k 5 7 0x1a2a49b32520f1912f9a9b6a4c4c6099a9f8e14eaa71f) (br 93 (k 4 6 0x16a83cc4c323e85b843064aff) (br 86 (k 5 12 0x20e619965899a89cc549384a78c192ca4619f66693a60c647098e4793b1f) (k 7 15 0xff41d667b0d92d5666b1c2668a949bed0b22698a3e8cb6c6db0c385f624ca98993141d13464d959913465b665a7c6c99a5487b3ed0b36d8208960c4d2913160c95194f91942cc35792c7fa264e91150582590ff44ce17d931adad6385315ad5b59a1644cff6d9866599c88a3292a6aa0a7aa69d45ae268f8a53fce1335f6496166199683)))))) (k 7 15 0x4a5314952f2aaff0d94a470d4e3e4a5869792954dff3b0b330e7626288c7d29496a6a189ea8e56e6251e529da93194951d7fb6c232e1a1aff335435b65e9daa65cc9aa77538f888a928ca7aff4ee4a143b8b6ea3bfd534ee52fb13117729a19474a6a70b))
(br 108
(br 153 (br 186 (k 5 8 0x9f565114a4a7c64465c29d9febb14992a5233633551fe6da1747) (br 210 (k 4 6 0x2174728eaf27c4a519cc95f1d1fe3755ebb) (br 216 (k 6 14 0x42c7f96b42d5e3c86d608e13ff3244cfb42cdb4ea447f9d49f119709febb1c27fd1c564e150519cc93b1d1b6cd) (k 8 15 0x5549f51d1d216669fe618c33fd76494ff42eaaa39258ecfc3fd76a3a3a792aa4fa3aa392541d76af089dc547554da8e95551d1d4e96ac11ba375258e894a3241d549f51c89a4b1d4e88ed052534571444e109fb8a8e8ea747a2767faec7fa7c899fe8cd5488a527fd1cda51cff44c94c756b9928294a928893e564af2f4dd5347fdc4b55d88fe647fcfccdaa9412d4cd8ef24a6a928c9174f88cb8483cecff5d8609c29fc953d102709aa60c6529aa88ca9e66a52fb42cffa3868a7f25534e14a63bbd)))) (k 7 12 0x14f1875945c9aaa6ff47430c6dc7461aee3e978db8b91d4bd29435ff4320e47d354a51d45efe252bba99873b1354dd195dc2756d0dd671f70ab2a784d53d49a87194dca3ca5fe23355253479dbec4a483604938e9199aa770b))
(br 102 (br 153 (br 186 (br 163 (k 1 1 0x10b) (k 6 15 0xdb30c65986ad1865489330d5a4b0c342ee39b119b89d4639a28304c54154a528c91241dc6268b88385a0e0c189a1683dc5969f23e98a1689a4a31e3241e5355)) (k 6 12 0xa94a5111178984ea6e56a3b17659254651f2ddb6465f6c11f661abc495197d8db61cfc8ba926d88cbecc39f95fa5)) (br 97 (k 2 2 0x36d3b) (k 6 15 0x2aaa3c7d1741c4463e929ff5314e8f91a28eaaa9b1f41d0d4d529a99064a483c1c2c474b5c698d2d5b7434ec54c9d8f9199da6e97a4a5a98efb))) (br 96 (k 8 15 0x56cc51d23526386a70b2526daf7434ecb305ab863e978af3853d5d64a286ff94beca1894bfdf61feb354e7623254ab33b54d0b232ac952fb1fe98dd4709257f9b71abb12f8eada6ea9a222ac8ff29f1394dc5192168cd1c8cd54da474e122e9aa27192268eca53a2632951c94c756a4c48fa2670a4a8c95394d54549a2b2aaa1a34d376629aa82c4889ab49d94dc42be5285d1eea385294c4ff0dd4894a29b75899137f9c37126247d13baa4a44d314f63294d5485a334716aaca531dcc845d35a0a7a68c4c709a31f4752516d3863e6ea0e85967556267fa4a1fea95e525c0cc431d5a579674d6265d53531dc25063b190fb7094a579fe89c471b33) (k 6 9 0x3fc9895e7f9f6d12c48fa6e839f697a4ae1129495fe70a6261c44bc93130cff3849fb88928f24cb85763fd0742e8f33)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, true), (138, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, true), (138, false), (135, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, true), (138, false), (135, false), (105, false), (129, false), (111, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3.main
