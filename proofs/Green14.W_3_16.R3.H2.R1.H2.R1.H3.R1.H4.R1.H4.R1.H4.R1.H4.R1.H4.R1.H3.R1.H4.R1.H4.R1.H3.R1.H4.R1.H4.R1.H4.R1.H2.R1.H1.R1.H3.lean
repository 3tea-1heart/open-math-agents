import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3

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
    ClosedState 116 238 (0x1100080001000000000000000000000000, 0x4025c760000000000000000000000000000) := by
  exact (br 110
(br 142
(br 106
(k 7 13 0x24230c9c93a0e8ba92bb14b1fd279088b4ee7e25f2752e924992112b495dc8c2272abf9461546d15e95214898c92341d6edb0254fa34adcab689666384b90ab76dbec45cdb0a34a8a348c86c2b69711466da965fcfd170a3a1c84a3cee9a59d3f28721166dbac93749d3ba49294ed3f4851714648b6e8b0b)
(br 90
(br 133 (k 4 8 0x14b4dcd79ea92a2d5c2552e4f6666394743) (k 6 15 0x3ec7da468b8c32accb17ca13f88ba7f4b694855bd934ec722387f31d6f25c659865d2ad0c1d686710c74a57a558cb2e9b956499a48cb8b87fb2e7f2705ea8a5752449a3cff31df631d5626586b7))
(br 66
(k 7 14 0xafb9b6d2145cd9126659b67d841e425ea2e6ddcc55624e729246312cfbed072b32390a2f370fb598b351d3e48552b8885c857a24e2e45d073edb6ab0b332d23908cb5f90e3592a0ab32eead2a53215e8cbb3897246af6da3ca5a5e4a8af25db6ff)
(br 162
(br 42 (k 7 13 0x15a46952390a32dca1638c78ba422cca32dca12ed1b5910b4a8da388fa5495a485174fd6946ca42a4610a4bf364e61ce5247dc428ca146944368fe3892224d5a2ed1a5b9a445d2a2c91736cadc296154a42c9) (br 26 (k 5 9 0x524db31c46b45211868c96e37c6b24cbb4689745ca72ecdf22f216494b45d3295) (k 7 15 0x37cbb5995e54a3469174249527d29e838eea110e3597e9925e2350e5fab4c8a421247d976b218e5dd095f3434329aa1c2e521cd290c28fb888d11a61464df2eca2176db4fc35e1661a6e97c8456c5d9231d3f45d32952d24648dac91923529d0959684720c37325ee20c28d1b47d2a4aca848a2883ece6639fe95648d2150bb468ba3e947548611b4c9568afd2ca71f66d94663984df0db3094ea92ed2a25)))
(br 74 (br 186 (k 6 12 0x8bac2752c2bd264286fb4cd072c254c8e4242e2f370a97da1629afb42e4242f0abd8512a499b8971689b636e2ec725e688a9465b6ff) (br 202 (br 42 (k 5 15 0x11a3ec8d94a434d4f490d8555524b0ad2aa9142d292aa945710a2b8af45a5294869ab0aaac9) (k 6 13 0x54a4e6f977371cc5b952c7302a4aaaff13329312c8b02605559f97a689b690894b6cd14fecab48752f6e223254a65a15c6932d)) (k 8 15 0x1272a425d47a1b125c552afa4f2d26e36dfe9498e54abe6d2c24798e58652acae23ab291cc8f3fc311c971228a24a592551495654d2932d1683245b3739937cc8db1b673b09592174d21693d8507948979874959d334fc85a32db7f8aba9afb0e643c2d8f8520e486aaa6a7ab0a9266561217292671ade92757d0b36f1490a32c6ab25667ab894bb084b4ea4cd0ca1a34b749eabb52c25865231c93bfcb4ca47a524a3986c73fc5ec5da1a0f293694f16e54b6c50ca96ddc4b8b4483a4e9da467fcfe5b65))) (br 178 (k 6 11 0xbe98e7f8fb36e5231d19a49b452d634fca331ca4ad68bc9c68b7c4ba50d19edd448e7e23248af5b72d) (br 34 (k 4 7 0xdb166509211b552550f4348db3ae952d) (k 8 15 0xdba1a8e9b9a437d3744dc4c4b0236cd1b893390d341a451908b7464908da5e9a51245d5a4ccf45eae23ed2342e432d050952c71ccff14236ca4ba1525d24472288da91e24cdc90a2f614a46d9a2ff46929584c73fd9227e8bd2d3d28c6194349df68ba0e31e47210448fa3f94246a5c949574ba18975bb6cea0e275284344da284aa8d2646b5522e6dae290ad29692156d4bb0850933270db44932b718e47aa6ab85))))))))
(br 106
(br 170
(k 7 14 0x36e92aead7232cd0f345134a44cd536da762ae267dd7c68917b9929c492eae9371351a625475748e4a51748c48e42752470f4ed453890f3fd0c9182bd465fc8cff9c947a28db2fe628783eaba4e92adb0e657a8cbf9489cabadb31e262ba6fc4c5bd5dbdad65db2f2390adc17e68ace66265174ec34566a7a2cbb9192154d232cd17899494fdf727)
(br 174
(k 7 14 0x1314a490a2e89d7c4dd3135df67fa0e1ae6395e6fca53b4c62644cdb41e424ed3f4e46b9766395f7b2636d91adcada969d8b34589cced7655855a2f3953d4b4dca3c8531898b092b294e5317dc9c9fa6e4de3e8ba764fd5753d4b37d3b9491714b9bca53ba693b48d299094f5ad61a294d5d5371476b1946fd3e630b26e8ba4e2ad172ccbb36d0b9089b8d66dc8d1f4869a59672a2a6343)
(br 147
(k 0 0 0x0)
(br 178
(k 6 9 0x4a5312869ca628ca143896e8c8f49190b48e32256529c9195253912e3498a737512945d196d9198585bc7d0b35df745)
(br 182
(k 6 12 0x10b44c1058e6d88d2d5a2c28bb29226989fe85df51916e8ca169489fa144e67ec2acfa55d57a4a5394cd3f3fd0b48c2164685c65a247d31b88989769cc8c85c66934d)
(br 186
(k 6 15 0x1431c44a9feb726290c2c9cc647d9232254f3468650ce209727c8f29e9ec28ee68af491a54895b94529e5fcc6164e4d1486334d)
(br 190 (k 6 11 0x12110e4b91e5c521468e24492255292526b2b89a24ce438d29268ae24ce429d2428b8db4cc998ca1745) (br 194 (k 6 9 0xfb12713485491f6839fe8786896a4ad162690adc11f42d4d456d9394862699c64b0ad69485bab3294ed491af1909d53c9651c869b0b) (br 198 (k 7 14 0x1a269324992164bd3389a428bdc5a11435ed0bbcca49c91942d2f590bd55ca73fc7e484aa4b9731ac6d9f697a18bd123a1c8539c49493454f2250f25287a4252521148892a921c4adef61436dc5ca2a426fc4cfb3febe25e90a72db03eaee7e63ac6abade096732322e90c4e322ac99946736041f8aabb37c256428fa2e8ca5e174d) (br 202 (br 162 (k 5 8 0x44cfb226b728e44d6f7b176838fbb9a6343137b0c2c9da6e998c2388732bc514a93319) (k 6 15 0x5ed5f464712dcaf244992d28788fa86b4ac285cec6ba868fcfd2f2868fcce42287211144b95ed194a62851a25b8a1c8d17a48999cc8517ebb25e429d2b2274a7244a3908a32457a55)) (br 162 (k 7 12 0x233916959d217995249da8e97b332122690a2e20f1f44d17bd9213fd47de96155e1626697243734c6877113344e327fa3e8ba42564ab57d4397a73a10b56892a909795cd312d39da194f56cb8e95315a59dafa172908baf695bcb3a208e0e9579676b2b0a4242d7b1614c74ad0d0ee34d) (br 210 (k 6 15 0x6248bb3b29091468ee518a1d856757f13216a5314e549272a4e84a4b42485374e7135911345e522770b2771390919a4da44fd1794a6245e93811132630b90a9371) (k 7 15 0x169235c950cceb424bee24ff12a1c853127e97a6f194e435a664cc9113e53c3c87922af428db42cfb4b90f5ed332e299c847da2f695d90b2cd133edbe45c4aca531c086d50a9523241312b8ad321068488d6bb1698c9a2625a15a642b8a62c0a144a9cf545c49fe2642a1a624fd2f4de329c8f4756424e513244851bedac8712486b214bdac86c2c0850f6b21b89815c69255)))))))))))))
(br 94
(br 90
(k 6 10 0x14342cb774561312c696141f02bcad2c2ca40ff175253f938a3ca6865b97d51e173d14993a2e3f96e858a9c9d5f1fd0b15685ade5b65)
(br 178 (br 74 (k 6 11 0x42d2318d2724f192348596652d27a9a3c96ab2a4a7b6114d858b8e956e93927ae885b6d2715d3e95eb7c498d6e55d46ca42bd467d8fb618af6d91959bfc61a1649df6c7) (br 66 (k 5 14 0x143161615073590e688a96dcb436e5b391b7194c5592964a5196dd749491e1b2732bd573d) (br 34 (k 4 6 0x972ba8d2644491a9f2a41288236d4baea5a75) (br 26 (k 6 10 0x4c49cca55952c85a323193254893a476153d074643b966913acb457477468a146498d75754b4eb3d) (br 18 (k 6 13 0x36c9faae9ca8c9c97635c412bc5f4ed532f0f4b7a727552d7503a8d641ca4c75194e36d1e4bd1236d3248cb45391942d3246952284893a931baa5b3d) (k 7 15 0x7b519570b11e470b26314e4b95e176874fa2493a3285a641b482c8a7a2e85d9f546a92529c90b3ee7ad2b1aa6a342dc7f18d465387f11d0e1fd2e12dc8b6c8747885cb52f49d314e6ea4bcb715edb4481ce25a10fe51489424a494a267a322b3a969e93d94d751a75)))))) (br 74 (k 8 13 0xacc849fa6eb4923ae84cec28f31e434d1812eeb247d814c88fa652126e9398f59aed24195b5a6cc57110794aae16f0b25f19a6a93850fbae90ac2ad25855331eb21778d605a521585a6a533d276536165ba4e5a417719344a2605314c9934dca856d0d0b2dc586165be16e215eb71fe6b90f0b49e532d27aae87f98f43123a9a8e9b98e7fc2c639feb7a6834686b0a165bcb43fe16264893f96f4db88a4d36b375) (k 7 15 0x21e4bd138cd356d5a55d29b3d4e44ce9a8385b8aa54ccd271fec221d0b36d07b48db21d13b69699eabb291299e919a6d6442ca92de5b711179ba7210b331525bafb39a697145ca1a161dd6e42d356d988695c69222ea9a6e8512fa995663a6f4d16e8590b44df67a24616dc442d31113432a76a1f4ad224934d0853fb12b6889266162ed52939965b75))))
(br 100
(br 178
(k 6 15 0x4aa0e3aca494a7a6515c496656f5848fd14ff0bf949fe29aa2c64774f6a6b30fb5b50720f43949318593f2ee3e4a53191857a3cff51632db0731b65f30c874a8fb36d0b3a87d2a4cac7)
(br 162
(br 190 (k 6 12 0x4a485c5d5d0a93bb0a5fc851924248513348a72b4626c99457e2e7da1e8996e85a321525793a89994a1908944a5195489d28642351314a5be4a5194deae2de5e45) (br 166 (k 6 10 0x2c2d4af298aa4a1a2ebdadb711424691f45cfb4284b2125298a3290d7444c7fded5225298aa55daf85926321576868c99436d132a6be2b54fa18bb30d6e36e3295) (br 148 (k 5 8 0xba3f96e42f2a30d3f2cd1b571525b91b2f27aa791b43) (k 7 15 0x89aa56d1feb72c2abc2d192ba675b9695999089d99f5ad3185c85334bcafa1653e871743c97a871fb8a348baba6da428c91f464b8c851ba10a1a333b4de4299a3e37c98d5d7513b4de4299d84b095b43b8e5463885286425d))))
(br 170 (br 42 (k 6 13 0x12331c8bcdc93a6f47286a3a76a7996a69bec292145cc7b08a5a8e9dd854d36cee36e0f291174869a6faaea797f31) (k 7 15 0x2dc36a847d16e9d06d59a2e3fdb64ea3429c7b3fc7f27a71a18c34fc7d35d6e1647d1b463975524a42ee5559938949b5a55751a951523e8411247d469432dc90c9cea250a19087512e5dadd272a45d157949fe8d4a8d45996e28683ca5214c5594a914838cb3ecdb2ce524fd179b8a9284b72ec7b4e88393c83d5d6d479fe85)) (br 186 (k 6 12 0xa3cdd7d4c450c652a4855f55390d34be822f6355d2b2f48537a6a6719142909814a90a4dca9a6afb3d06da46b8a54ad3a9212a4ff2e8955c4a9ca8db5c55d2a521a69b55850b2d) (br 74 (br 62 (k 0 0 0x0) (k 7 15 0xb0ced472c283ca4a183295b4394d34949215769b312b24fd37a6c6441e522de9a535338ce148ba5285842d079090b93a335d26693d64b0a0ea1ca49490a1e8a94ed372a4c4aeca585d2cf45ba321ccd785919575a9685214a5315e5712176921683cf72a42cb4b0ac0af2aea7b95da90b4f49ee574b2d)) (k 5 8 0x58571121549218c96f4d25b6d29aaca533d32a3aa9b5d))))))
(br 148
(br 52
(br 170 (k 7 14 0x41c4ed535750c2dc8d07ea3aa4631b455a7cb3909235662e3eda2152a19145d6da145488a3685496e93a76fa3442b98ea92e9211965daa69a2ed1a5514b2aca1afea6bee4213e368ee5096721286c745e26438aba3e83a72b714b908da68d0db675) (br 58 (k 4 7 0x3fca9a7e4f9666dadd27) (br 50 (k 4 8 0x7fd34176ab265522ecc346a166e68745) (br 42 (k 5 8 0x14d07741d3a1154d428a1a175956843aa4852e8b32ed1b45) (br 26 (k 3 5 0x2ad528593245) (k 7 15 0x9e3dada7fab2d69153d0d1859213456e549ff4d29a54974548a94869a344b3468a92e8ad0bae2b3a1c9fec1a62abd7cdcad22ea436d32a15aa92ed0c2a521a6aaf0b22d142a4ffa68ba2345d0bb549861c8c638a86859168a25))))))
(br 70
(k 7 15 0x24685d74b2a7a2a4d1a2cfc898ba4ac5c8397e2a8ca3a90a555452a52b2127a1f48730d214fd1742e8a3ecd145eaa42d23186d145ecb9f0a3c85532cd17aaafab6aca2a49da16a1c85172ce8bb90bf2dca32430b30cb3a2861d153d1286a3452130caa2bd0a3a8619f72118717aa9348b9a258507ae9279e82bf83b0b3283a8652eaf2106242b44a1c5eab37)
(br 93 (k 0 0 0x0) (br 46 (k 5 7 0x6d98e8ba54616166d0734a90a32aa46daaa2141cad6426885b8975395b2d0f52a75) (br 40 (k 6 12 0x1154d59436d0c18e8735c7d4a83a3696b0b18e8bc9c1b6612152a5aadc9396e16e85d74aea9693d552a25adca54fa5085b8e285a4e95c2836907aea56ca0c4188e50a49cb75950b28e5bcf56a75) (br 34 (k 6 11 0x31c9f0db4312a32aa443aca2cca127d2a53cbfa296b0b2a67fa7e8bc9caa96ab28908d16d8dba5d54aaa5496d946552ab2d368645d13157214be4e25450957652d61675) (br 58 (br 90 (k 5 12 0x1174fcd1286838b749d7f55d07aa9074f6da50c845190f715940e6432d) (br 178 (k 5 12 0xb76d98e14d6636cb331d995c74a8b87a9507255d074ad744f686938df859b4256ba3690ad1) (k 7 15 0x7321cff0971cd3a96a4e2dd0b49f0a6052d6167a368a315e9fadc632167f57d272165bd5d07aea547f84a9a2db1b6c7a8e918951cc851754c47142551427fa18311b69511f41d856d88545956574df215f72112a9e90ad15b8b0aaf213455345e4f55))) (k 6 15 0xfa1caa46d08596f853084f52d8585436c3a89ca94da28cfb0a0944f33986ca1690a124250b4350f4fa28683d94da9501ceca1ce8a612755293994217655f4dab5))))))))
(br 58
(k 6 11 0x11315d45d4931a7b435b46d92f2564636e1e5749589adc96a2e98a7b0b2ba6150a16749ba8a343cdf4ac645f64268a92524a5d76ca23298a6e90d752a8d)
(br 52
(k 6 8 0x12152456aa4a284eace4220cad23d5268a145d9f6619a2650ba2dd0b696b25153d0a92362f4d4286a2a4ca99)
(br 46
(k 6 10 0x1194be8aaab1c5aa8aaac5c3fd2a3295642aca262b0c84a9a28455955519463a2e950c74aeb436d2a1290a32aa42a5619687ab285ba3254a56eaaad25334d)
(br 166 (br 70 (br 170 (k 5 10 0x274ab89114995c44eac2beaa655c84acae349344a99fe95) (br 178 (k 5 10 0x7fac2a9894ab5744ed3f5a63e9ca6236d6b8ba334509354841ae9a285) (k 7 15 0x1378ca4298d743fd2123eb22895445c8a45cdb4fd3946531ae841195a22e2dc93265548fb13ed3af73b2f6a7cbd319084fe9ebda729d93ea93444fa9e98c844a45cdb57450c844eee2d0a42a92a823a3d4f27c1898665132b5a6e733fd2b451b64e5194c6ba22f71684208729954959688b8ced2f4c64285))) (br 50 (k 4 7 0x8aa492b1915653c2c2548b3995e5393aa9) (br 66 (k 5 7 0x167715749510e5fa7a89aa46155d2a53a55b6c4e95717) (br 78 (k 2 2 0x2a461) (k 6 15 0x10630c4a28a2d186252c8fb1feab984a73647a4dc615854528a514c2ff208731ac7b3ec772287f1ac6d91942d8e8b984920943d1864395e612894f1dc51c64a93e84fb1cff44a545b87d54d544d))))) (k 6 11 0x49d19595855d4854e442e3e44cc79794354d0b8b93712f338cd156d1652350ac2893a2e95a48a1c7d17a2d5449d5dca939b2895a2aaa2350a45d135f56b3d))))))))))
(br 106
(br 142
(br 105
(k 6 12 0x1434ed3342d1f1171727c2aca283a32585915a4c92931941d2a21c8b944c9465324d51713e4bb6d0a13287484a35aacc2564228c958b93345c4652ab328db6b9)
(br 125
(k 7 13 0x8c96ea352cbf25428cbf0955ba863d0a6aa554a226eb3d65555149392e51d256a4cd2f52632d105aa8d4b256925a5a5aeaf451895599234cd7ec72864cc638a49998e3d5b89d9565eccc9db7d4931e32db)
(br 109
(k 7 13 0x48d7d15b83a667fa47553244a53fb487abe9930b20ebea16649fc2e6ba90a4a296b1dc68a42ec218c754953b0ee71aa86b97355148d72e47a2cca3274a564d0c4cd3b4bed283b228f93b1595269a2fe772341eaab710a4a912087c18f647dfe5ea544792a49895308ee850a3ac872895983d9fe9529a92a8a6d277355c8b9266a56884fa25af19)
(br 133
(br 100 (k 4 6 0x13f4d4d70a651a325faccc7) (br 90 (k 5 9 0x2254f29292a52d11a263d6429da2639745252768a9ea329f212da1aa4abf) (br 140 (k 5 7 0x4cd662ccd75dd9c689ae5a567590b3347024b976a310abf) (br 190 (k 4 5 0x45cc7484485a2639663d) (k 6 15 0x488fb212f4c70a72febac0aeab8ada9295d6158112a5c93b715b66aa28bd2ccb935c6b9734f18e59afed25115d1253b49448cd5455a4a2150bd2e69e2e4a55b5a3a51666b9172e69e2cd7e3d)))))
(br 145 (br 93 (k 5 8 0x49d43a4abab31aea196f2129267cd4b489528e32bd) (k 7 15 0xa31495753550d27519274d64224ea35fcec518cf9a8e23f93b93d2c388fe9393b9ad6c4853b2f45fd253f938fe2ccbd31cd12769392f498c93b9a9ec4b98e26b3b5747b26aa1a5d5b51a0c538a4c647d1a4939c49d8e6b74d5668b29a1a4ea4c99e93)) (br 153 (k 6 15 0x12747cd72f44dd432fc9dcd4d193a3249e3e50d1917e4acd62eb316626ab38ba0c939272dd1945d668b135465668fa4c4a97a26a64a33273fd1f2dd66a3166ab) (k 4 5 0x12747cbd13eb924ebea6ab3)))))))
(br 166
(br 95
(br 38 (k 6 11 0x47c3f946d11fe7da275f24636e76518d136cc77da271918e519766fa7228cca2fab331f062eca331dfe5c549344c7b6c2c9ca926f90b9f946b7) (br 54 (k 7 13 0x13f5c5490ff6d9567dd7c2e48d13e4a98e45a8c6392a932daabace461944f09e429bea5db49129e2648d2536dff351133990a1f689db45798e9fd56726fc642cd1619d5e519be485171b68ba42651725891a3dbe94f243255b6d231ca337cb6ce6330b) (br 30 (k 6 10 0x1dc5532489c640ea4a4ac2c256666fadc57ae2a4857b6cb320935105710e321aa855a2cdf68972184d94aa3465) (br 22 (k 6 13 0x10b2dc955b45dc642c92ac91b627e6a4593559a2eb88df28da247d2590871a48630bb9aa7c42b44ca22c44acc519bed15c437d3a2ad26da09289514511c52a8d) (br 70 (k 7 15 0x227350ab27c635ae6adb1dc36e6a32a2c0e66f904518e6899aaccab8b9488cb1726a8ba3e92dc4248d22a87718c9f4dd252097232d7409452208529fc418fe39a74a24490a494ff554c2388255655d2e49f214a532b4498a3e42d353291337d4baa93392c84328df60cff2de6fe344a1844126a65146ba1fe611468a95) (k 5 10 0x92c2cb72556d0519a93337d3f5bd557d16db48a485a46345f689c642c8599a8fe5b92ac9))))))
(br 104
(br 140 (br 172 (k 4 5 0x4fc9fdbc9fa14899f6df1f697) (br 28 (k 5 11 0x13f5e4e66d1c475234469849737c3691a5e8eb39) (k 7 15 0x4ab5b79484a99fe8ba3e9ba7ea1889cd57d3fe7644ca39193b4fdf627c9727eaf28db7891be4b97547c25cdf04c85432433f4df1229451eb57510672bcee4275ad5d4e61e8fb6f8db3ed0a3ed2fa11a1429722ea4284a1e8da511654a09461468494e7a221))) (br 170 (k 5 10 0x50db717242ff0db9a89bada8d274a79b546a1846a8d6f2323efb) (br 190 (k 5 8 0x48d4506599cd4afa6b2f10b4bd23acc945192f1726a99ac2a4a4b212165ba5e9aa4375) (br 50 (k 5 8 0x15d0a53e89b0b0633ecd48989a7d9fc710d733d4644cfb559726954a8d) (br 210 (k 6 10 0x1215bc4cff0b7599b651adb233ec94a6e92c2c899fc485134584eaccab42cfb6f92e47c97add3f22d2524a45d2d468d) (k 8 15 0x4dc4a42574234a52510e9290a7124a525b6c2c9292ab68fa269c453a6e97a267f9f67f091e7d6b4dcfa14a4a4949ab70639f6599561d85abe675756d55fc4925254e225e9baeaa49f44d4956e3d23e2246d4a83d3eada9292345d1347f3e27cb325ca3268fb679252566e4a5494ed214952f45cff14b5192f23113cf8cedbb4a343eee6c492e254a51c4692e4268a56d6240185929494fe4a5214956e2166d9664b875892175f1c426a4ab71e96d1566b99e59947732167d8fc2acb39989f6f9466b25d1bb9))))))
(br 92
(k 8 15 0x2346d0bb34d2a28cdf2562697c5c5d9551948d133194ac84253215751abe89ad546d5f44d54390a34a6c287d1b499234ee26b550da2aa351245d8507dd0ac32107d217129c9133513f4aa268ba6a90a3632b3052288af294ca484c4cd6320a369d543b913692d29cc64da14b190a57d1465295e4a9943a5a5191685bd545b9dc654644c94a559b47a34c7f2dc90c64515f45295e65268b8aba9a9710e49190aac39a544651e59abc07a57eb4da2ed2a90a645da94594733b8ca4846d2569e449898cee4d68da9a92a9099c4a9351adb26a4e63221c33b6c999bf131b6559665dc851a2ab43243192dc4aa349a9f)
(br 83
(br 94 (k 6 13 0x9aa8f0b44cab3ec2dd3724251a6f235da8655890cfd6355d39858a32ae267dc64224b1858892c66a4c89cc2cab11285aecfb8c8894649d1496e2329d1b4991edf44654f3e92a44b72cf99f69) (br 79 (k 4 6 0xab3ec22da659887559f66d) (k 8 15 0xf485126519771932491a166d2169d069a27190bc66464a30d328d138c9ae334588bcf8d328cab2ecee34ca32ad0b48ccf36848d138ca2d3b211464e889c6444e32449f51634d0b2acda2ac6d44ca1946d33bc5c1bf194a8a99f7195a50a1f71942cd34c8ee246b28b248e929aa724e66f191138caca9ce7c2f0e642932773e836d544e4df36c648c8b5121764aa5e90a26ac9134853319246399dc256aa8ca253ab3)))
(br 89
(br 68 (k 7 14 0x48d2949434c715b5433693a34d352dd613ed5499a7e495a627d766f8bb25c51a5e899a45522e8fa1c28c5b12461566ba2a9f4dfcf93f4ccbb37e6e5c5590941d13abd2549a8d04a91e519ccd7368d7168a497a9922e16ac4fa1c47d1b455468a32553b19) (br 140 (k 8 14 0x2146d0851b4d9399ae9d0c2526da486aa9ba34438e61beaf06b3670a7321cda0e6752ec855e93a951264dd1a5e93a588a467e6a9ba9235c734e857a149d1844e9ccda710398e4474c8aa9297a3885a1e87337c87946bd4a8519ccd74e9645780d8cf0f34caf428c23646b3ed766f92f0bdd85696e54959e7721496ca2bcc7184a32c2972d23592e6caee4612f44d3246b4349146baa5f3535abd2925ea2eb19c92342d1f3ed1311f44e8e6cdace67d) (br 59 (k 7 13 0x36d3a42adc4e9c41f4bd13532428e2d310a5e88ba27554ecd443869e7d6d20897264fa9b9491b63d9a72126a3409a99215a6274e22756e554513266a67ccfdb5251a6291f42f47b34c8b909351bbb27223471cbb1226e8d242aeb26865c549b6ea421e8d325550cd37a18c728d6e0627d2147169d845e93b85) (br 194 (k 2 3 0x155144c9) (k 7 15 0x12f1a53fcd39097a0943d4aa924d29699a8b3726ea2dad6d2422c88d2dd2ab689ac91334be437d253550ff45cfb296b4c2eca1a65ba171f45cfb39a7250d0b4d4588a646091ced374a74ad309a5a57a7fa6f43296cfad69b923b4afb0b5b6c221e1ce3e91b82d30ff48db94dd1a3fed34310f46afb0b292b3db7523ed0f11a64c7d3945c2572aa3c8c269233e9237f9695f57ab6d872e53)))))
(br 125 (k 4 8 0x232a32dcbb2323d91e4599e4f96ebd) (br 133 (k 5 12 0x10eb123ccf2dc1f5b641abc1f55e5d98c931b48b45c2aeaf4691254cca95) (br 137 (k 3 5 0x2356957b6c8ba42a3) (br 109 (k 6 15 0x15753e6a9ca332310f9aabf4b51c4653591cfd43246a1ccc2bd1a5ba32a1cbc5196e8cc7c465465ebfc50d195793a6bc7f4654717) (k 4 6 0x45c9aa428b858af49aa557627d2723))))))))))
(br 94
(br 174 (k 7 11 0x50c2423ba34fa4aa0e234d944acc49e1691b4485a865ba9ca791317d256898e1b6a327cab14655a2691a9c5d9165393ed73287a44d2336ccf35c83912b5acd1a125599a28d1ae48ccf224b153996fb35) (br 178 (k 6 12 0x7d2248d599a2539b459921859f6485a6b51566da0e0ab8c91e5a9f45da348908946a556624a5baed0b0ca8cb6dae0fa4a9130b1765196a67c8d4f35) (br 182 (k 7 12 0x274b511a28a329fb4a41d3f5aacc5ba16a72166db441f48d2148927626a1a0e2144ead57d13a3b947190d61a8fa25c7d449768d598db15ebb0b6bc96257acc9f6b889c2c52c734ce2685aac1174f1dcfa8ca8c8caed4f35) (br 186 (k 6 12 0x29e839ae7d04792eb53eb4468a443ea245c4892c4fa48df43d61442c892acbb2c485538db27dae651234872295) (k 8 15 0x58e74919f606d1f6a7190fb212d5660db1950d21538db48da3592325c485c853fd2baa0537d4653a34d6b6116b3115353d6729cc7346fb391431f5566795e2bca36d8a3918a32bc9d8587d345850352247d4951a1e96b7110a0d5251f51a2347a2256b591122ac892ecb13eb0b49598a30894683ed657951e32b34a848e321e9235ad64616325656b4916b711192d6b29cef48c8693e96244df54e4946351a496fa44ca727cca5adc41f49546a325ad2491a26234655dd65af35)))))
(br 174
(br 146
(br 78 (k 5 9 0x52d4349c50da244c2c9a98f233ecaa9716852928844b451b810b1598896d9a4d9) (k 7 15 0x6b94f0b48cd33ec50df6919239a97994d55690fb489724caaa511f6699125c8a49d9fea1a4e2cc519be4a956d185841efa2facda61337d24e4624eb37d891afcfb35cd1339354fcd14866e42cd33ed9e8d1324a8559670b2e527b48db4844aaccd1468f41129adcd6141d669f93b50d0b9091f48c7fa1644a0eb33ec9fa86d76d9612258e7d))
(br 162
(k 7 14 0x2869fa729d88d6957d3266b170dac29373e9615acbf342b93451a26e5c97e68a374a346fa4dcff64aab2109b99e7d5b6e2b293b4fd434e434ee33733d6d4696d42d43148cf4e498a869ca6e67b3ab6a349dd289dd85436489fd853950eab1f11f41d6e6991345cb334d0b3eccf46883a374a34d173ed0bb499329)
(br 154
(br 100
(k 4 7 0x10b41c4ee0eb30414692a5890b4eafc9193aa7)
(br 190
(k 6 13 0x234b1274469a27d1978ba4e1a7173fd2748523349811088d344b92247249d21b892158d542fcb93451a538539a493dc5122ac8923c9735caf29c3d4896265)
(br 70 (k 6 10 0x1a691c1c45e473955c34e0eabcdc5f9a26b99c44cd34ee4244c5f34d638b8d393a1658c9391dac24e89b44d75195ecf) (br 210 (k 5 12 0x1a27d1122c8d26c8db3e88a48cdb3652a1fc91484d9429a7550d13ea4e698f46897233d4e65) (br 50 (k 6 12 0x157174a4bb4846dc8d2714ed305f2fcb935e2e1a4852564293a47911126894e5c90a4a8b4698f425d7222d4e7d) (br 30 (k 3 4 0x19e63246b7166d3) (br 78 (k 4 7 0x12748c899fe8ba4e4ee462dca73445355) (br 54 (k 5 7 0x36cab2cd2734c599ae5ca4e291662557e2557251) (br 170 (k 6 15 0xc48922c8722e4a2229b291184691665fac42e88a890a21c917c4ae20bb5794a542acd336cfe14522aba426ca1465d073e9a229) (k 4 7 0x24693a556d2c48514ea79a27d))))))))))
(k 7 15 0x69cecc7312a19a658c8d132772708d274d258923c4c5cafa4f7d0a5beda2272b734db68b868adcd363ca4cbadaafa4e57e2e9f98f3128e7f8a3c4d6394a9e5d92734d4f919b6a592398a872112118c776053746922688ca1665f8ee68a34654492734d32344ba24eb6975621f69dc9c2356691b4c9dac6fb49))))
(br 78
(br 146
(br 182 (k 5 8 0x10b48c1dee24a66ab317efb1666d95f9ab5c59a9c2fca3858d76da46d1) (br 190 (k 5 10 0x36d0b48c8598e919b6277712ae6ab33ec90a6ad710b90a9c10e55c2d2336d5faca6a42ee2d1) (br 222 (k 4 9 0x42e42919a26dd658d4a4c68ab4a702c2a7335) (br 230 (k 5 12 0x29e85ac371465815a59d247554e49fca490a4759) (k 6 15 0xb72352311268d0c68c2d190db43d23366aa85ae335055abe58cd702dca424ec93a1735b8a52c2af24646892a63a430b2ec65d1a64b6c9ac8eb227691d6463a7f29b49594a68b9d)))))
(br 154 (br 182 (k 6 11 0x1473389aacbb42c1456647913555a26b90f270bb42d571948c838a7345271491a44d815a99329226639b75f) (br 190 (k 6 12 0x36f0b7930b672ae83e7489a4648db7550d2891176d9468594e8f1f42c4468f6691f676559571f47b8baccc4913646e2d10db43a461ec910dbaae262ed7) (br 214 (br 162 (k 1 1 0x18d) (br 164 (k 3 6 0x11b174bd2346527) (k 6 15 0x50f335959caae24da9b21769da7e99c1cdf5ac15366ab8d2b2cee15810fac292a6c9075acdf054d9aa919cede4c28d2bcb0339))) (br 222 (k 5 12 0x1b3970aeb33b24293aacacca517069aace426f5750f3b710acc64ab45d292d5b14e70ac8ae345) (k 7 15 0x5657132420eab8fd891acd95f8890a435164ff17d661b72921dae36d23525a3550b99b3558997624294d54c96da17851b68b90722e55c648959991485a22cd17539f42891244f020aa921f47321d5f8c9b2c885964a54113aaa32648cc8c9af37246b9912b5a1845cab3d8d2b335cbf23235d7f9924e6ba46d6244acabea73fe0e10d474649da2ea4c8c48d21aab2264b6c8cc2eaf9d))))) (k 8 15 0x49d1324e4cc8d172ce8bca42ccd75cd0734686247614cd971565dafcd193c84346769fa6e7fa428b8b794846d85694a617450da688a2c8549acb431910b5a92a6484d4846d39ad146a3245d234849da4690adca196f292724696f8912a3698e48da248d13acc66ab8d0b55b8e285a322539d44d2145d2722719aae145b89cd264e0124cab34922664c5cc72b2d18c8afccd4b26e6bc9e4218e68c653745d214be8b7d050e92999184c8bfcab1268c8d599c8a1b46522265acbd0b3fd1f18e68ca44bd0b4e6277d4668b6d)))
(br 182
(br 70 (k 7 12 0x92a528ca7e54e8a2172527f2922755b8acc1b5668b2725664a98a8a23f450db2544d0bb8b6c6d889a7d7e36dae2fcdb1dc7d4591313e5d8d68718c499125aaad2959cd448d66156b39a98d4d5b644c599fe4fc7e8b49067a8d4b919b628cb30b389aad4342cdb0a325cb967c8e6a28cdb1666dc8d0b928979bf134e47dca5192527fc968ad1) (br 46 (k 5 9 0xbf044d6aab9ab44a7112539729f051466267d97ec70bf6d98f45) (br 38 (k 6 10 0x52566639a2b50db690537d4645c45a8a2839b5665f9a3250bf6d8db5c947565234a566225132fd8f55) (br 22 (k 6 11 0x1b66389168a7e604654e4df94ae26d0539b5224291248c498fa42accc727d6a2acb957ccf226321f4a329d93352e29a87d2c652d2ad264a3345) (k 8 15 0x1274cd1328e9f927a9cc449d595f595a4c8c9fa6719067c8cda68ab3391b6b3ae26393950da32905c97e6d6d9169fa924f8bf639a28cd146d88a6388c94b37ea6b32726fb6c8c97ec712744922d136c9436d7e34d4e5c864a32852d4b916a94a3289598892458e10ed72e648d7d2e455926b5838b544a32b333c91aaabe96a8cb444890659b1cfb350da6886da48b32fe625f595566721b643b46521195392e51accdb31c53843a9c8927ca3598b3639b66a16ab336c2249959a7e5a54b4e4df6d8bf639a26d6964a2d4c9464a99b64f9a3714a41f4915a9928ccd68a1d)))))
(br 70 (br 206 (k 8 15 0x2171f48d19484486ab2968494e25710b3a49b62e64268845e63213468b7d0d1a2a468ca522d6b1a0f4590afb6520e1570744da24492a46529485135c8db44dae41cdf55d7e0d2664d3b89936b62469c1cb8acaa2d5c2d54559869225a25c9f4466d6466ae839060dab3478fa166a32ac9f2d5122ccb56b989085715c9a355becd45c48b36da59a9334ed0b909234d5a5515a227f65554b8b32c0af2aa9b6c8cd5215171b25) (br 146 (k 7 14 0x17106fdc4dad2b6c5c4ab598ab6dcd4b98ee8c933838b39b90b5fc842ad8b2ccd785a46d1085dc5b64fcbcb02b4aaab2b3e4bb6d2a17e95644358aa4bb6d2f9a8bf6444e49751c8c950e66fa722a92edb6882ab6caaaccd1216bf90e3436971695b648cdb1a571688c96966a10b4cd664197268dcd07908db2de6fb4499cd499a87214fcb8a6a9fed41b5b69a8b32e64237da3731b69aa4268a5f1bad) (br 162 (k 7 13 0x45c8b9674917f211719da528bb440c521599f636d725c5291a4b9689f41294b9564c9ac93599721a5a2351761ae7daec7e232b33ecd7344d610726accd73452e6ca54ac9a2a9a1e89a428b91794d548ca42688b9a32b33ecd72e234972d13e88caccb90d25cb446a464d1486ab7d) (br 178 (k 6 10 0x32434c7264994c49927d064cd549368b32fe42688d33ed6b552b69caaea191948722a49492731922e69857accd733e47351a27dca4a4c86ab8d) (k 8 15 0xbf36d2f44d916d487a46344b325435195b58cb235928697a26247b5646b381286ad899ade6b366b37936a0ca3eaa7811a6f33916648d136897e5c52a32d249f91799a4631323688d1ac85c86b89266a9a2e91ab2d19c899c4cff1b64bc5c878d19d8d167c8e6a0d33545c7db465247d1717e8fa266926491a2759a487337c9adccd925e435515b6647b34cc8d5c97aafb52ae35b886897e690fb711a265a489ba63214e4605666bcd420eab8986fafdb6519a67d8db3edae4842acd2a4cd4d31beb5c9c8bee537599b4464dad10b30e244afcb99a89ac8d592b319688899a559a4891cd5615253790e34a48d38b84dec283a6ab32fe4268ad6ab7d))))) (br 146 (k 5 9 0x11211373585075a8d3154c946532b335a4cae48ca422ce6aa7) (k 7 15 0x44a0e34d7b4e43ac48e24e5218c96eb322e4c55f46642a7242b8ae4d122e2ab895c469689190f4c90d6b5598a9c1d190ef171125aacd4e5c5895ccd49ca62a49a29092316a1ea3252e24b13266b650b5265667d890a2cb3538aadc4995c88cd65711a5a345)))))))))
(br 94
(br 146
(br 99
(k 7 14 0x8fb4d371fe3d8b74314269c8c8f906ab1432de3edb0ad8f88f9bc2c85a329396e42c9fc9d5afb08c8ff234cd2f28727286afa6693c2d1f438a327b3949c9734a613e92f53c85ce49ac9c3d0ea97489274bd1f36cfb4cc7fa3f0b398b9ac29e95b0b08e4ec654acb)
(br 148
(br 109 (k 6 11 0x27485a196e1e9a7696949aa1635f4a69994b4afa42eba42cb70dcaeb4eda2876952d0f4ff4a21e7fa7683a7f8567e6aa113d85a86274853f9a6c9) (k 8 15 0x254a34bc27ac2dbd9352ed2329750f6fa34c9528d6b67091ccd374ecbaa9ab6c7c5dc3da6af957a197527ab6946c9858bb4e56f5310b99a1e1a3392b5462eca3cf92342cff27256a8cd64a824ad5a5235624cd5350d3743c87e5cadac8d153c6ba9f0b1ae65c3e960b9df5655d435efaa6acb81a5c2d079ecd4658a6d9d754f4c1d3e16a9a0ea38d30c369a8e3e5a4baa54bdac4beaf6578565da8e461a3356957b1ae59c2d3b51c509933757c5a4c969a171fa597b28d6d2ddf75d2be32cd135e862d54b67d3d9a96f3f))
(br 85
(br 109 (k 5 11 0x10ea1519a70720c3fd431f2a641d0cfb29641da687acc99a1ecb) (br 108 (k 4 7 0x8f4bc90c3d1f3ec43acca7) (br 104 (k 6 12 0xb543c43e6aaea7f4b2769fa9a1ad9d2cd436c66a1968f11d1f2cd43ac90fbec844d64eaca1f3d1334ed86294ff65cbc1b4591854a5a91a4893aa3) (k 7 15 0x4486e2dd752116453c894643341e429e94643a845193d26ea39a95db88518e44ba9ab4464d3a9a9a34c166395ab72d2943272670f21f0b24e83a16279a88fc9cd34fc99a8687cd51d2595d4852f24ea343cad9f73f7f828e4e4742d4acb))))
(br 127
(br 109 (k 6 13 0x87a5e9fa66a1acd4f41c4cd4342d671f166fb0a1a329759a3e4a94a57b445891e6191959a86d721ecb) (br 104 (k 5 8 0xd321669997211a6919975930c918c349d169d9972f09f22c6b2b4b5699332358695) (k 8 15 0x51c8c51bec51ace90c2c5ba32859665d542bb14f4e5235763285a6a287575192357cfb50e7e2ba5cd1f90a5f3b3ec9fd0e4e4d55b42d2187b2c25f4393ade45a1ec316656e464cd196199643d338593f7da86d712e508bab62b32d448ab4a14a93925c5691e5992b5d0c37b0c35692a65dc5462cd4f41cd732c145666b997592b395083a25664a9af65166839ae65dc5622844f93950c9f6595ab10adaea542b49532ebaa3b384bac45095a952eab3a8c6b99656d666a22d7b2ec49d66a7c2cd732c5d92e4a97d17d673b4ce42d3)))
(br 155
(k 7 14 0x51e96d34cc4a962574734e54628d5e2ba4edbd395d953998a39fc8d2f286254b128cd1485a64fd6f1f0b32b4d19d864a6ad3a593b8e91da1a672715db8a6aa6b060afaeb2495534a54d6964d4d15767a0faa7284b3192ad518392de99b07232950e166d72b4a733d630b0d7aea42619b267a7efb)
(br 78
(br 183 (k 6 9 0x242b321c951867d8bb2ccb785b5c5d8a5b5cbb85b244cd4b61a7691a16d112743d079aab24650b9187f18d0b6494acb) (br 176 (k 6 10 0xc63fc9d2301d64927576e24ce9a8eb4b0b0db5992a254b36badc20cb36b8510a491225a28d25e51e42a6921aca3b19) (br 197 (k 6 12 0x1a190db5b52bb91655852bb792bac2af34d29aaedc4a5976aea7b5929e97a0e186665da1e20e5e61f353ed5fa58cb364d72cc90cf64f7d) (br 204 (k 6 14 0xd72d48564b736d5749a92351edaaea7b595c420f3d90b72c0932bcae29cad249eba2dd27acdf51d) (br 211 (k 6 9 0x655396157926ab6a7aaed6452ed2caabac2af34d33e61a9ab6a4eacabb711352dcc320e4f908bb30d0e1fd0b2ddb62cd637d) (k 8 15 0x41d2790af36d4e45da7e91a4f5d12f51eda645799a893a7335c2985aea7b591a164d4bb4969caabac2985466f34d143a6b0a64eda93ab249ebb711862dd2321e41b6c41942bb24e3fb0dae1470b4bd073ed2330cd9538a335c43d1a5ba16db5987f2772724e87a9f0b65887c855921f7168df45e6da9c8b9e457948d27ae96d322bccd4999b69de155d4f6b26555d61579a696949d59576e23ec4b90ba58fb5da4e6b10b659b268a8c5da661fcb7879f643e16db13556523659b659ac6fbc31854f6b296b6290b52ca95dbcad25a5855e69ab88979f67321697574bb0b35dc3c6056985a5f4b29e7dc9efbb5))))))
(br 176
(k 7 14 0x13b4cd3f4bc99a7f1f1672708e3191afb0c353d234bd07ab9473ed074bd46217935bd814e6662a690abaafa34a38b336efa6495336caf2cca3b2a3b0ba586ba9aa7c8d1d51d3d16665cec91ccc36e7699a8e9cc7d076989dd4d0b51d712b2b8b451d23ab8a429ed764e8f)
(br 169
(br 50
(br 71 (k 5 9 0x85b3cd90d64ab5c56b4c34c7f35923ae90b4bb2c2290fa690ec31ae659a6db06350c8d4ba96fb) (k 6 15 0x2466da8661976d7216a197661a9d3f4eccb197334bc6bae6a7a87271215e48db2a62aeab2a6c7c4b55d42c723188ea191afb))
(br 43
(k 6 10 0x14b53c85a972729e53e17334bc938892b6971f0db52ccf57d1f69c1c61c3ca58be6b986fb0cf53e16a3a669fa5e2b2a6ced474be3e27ea3a671957d4342df673)
(br 36
(k 6 13 0x12a4d6ea1a7655fc959696a9725abcad2acd2c4b8fe51d749d992259435999685c9c59a9e9e996a1a7e9da66978b33464e11b655754d29f598f943465f673)
(br 29
(k 6 11 0x43d6a5f5b596aea971a6852be7d8db859a74b107699475d0d721e469da1e52e173916669a172724657ccba5a7657e6652e5e32c83254d135d432ce4e52d335363e42d1950df673)
(br 22
(k 6 11 0xfe9cccca3a869da662ce0e8fb4c699866da72a5c3c65a72aea8c688c356a33271a65da9652e769f95f4fe6697889464d19394f14289345952f3598f93f4cdf673)
(br 15
(k 7 14 0x1238cd95954d54d10a4cd6f4b90747eba2cacba3f0ba594f50e4fb5169d09395b7724c90f51d23ac8871f59221575ca86dc1d0b43d279aae399246afa9ea3a7662d4f99a5e2ccdb83a1e93df4fb1236b94e59996a18b39da7e29f5f4fe6697850b2cd135d432ce4e1a3b52caaeab3998f95d42c4718d5f50df673)
(br 8 (br 57 (k 5 15 0x52c68adf235ccb353ccb50ca5ced3f217334bc53cee8c9a3271a2a6ab31f1338ca16fb) (k 6 15 0xc92d52d344aea4f195b5591278caf298ab3b5654ac843a1527b6abb35075114351c992ac9625694a509324b5752d4fa68559264db7d2634d)) (br 190 (k 6 12 0x9690b43d6abaa5c598d3839974b1315fe469da1e85ce49da0f5d2b66ba9f2710b2dd2ea5bec48daeb9966a79962ce7657e6652e5e29ecb35cb39390b465f673) (br 57 (k 5 11 0xa7c8d4752d3f4ed331aea7cbc6b966a1c9c5b6caaea5aca9474beb2a6c7c4cd3b8ca16afa86fb) (br 204 (br 184 (k 1 1 0x15d) (br 154 (k 4 6 0x56442a9693db53d2475d) (k 6 15 0x854f55d27293a969eabac8ad2392356d272b6ee4990fb51e422d96643a7691d64b6ad25d67aaeb2442aeb95))) (k 5 12 0x263654f55d52d272329ec2c93a7b2f1bdaca7b95296aed34a6a4eaedc49ea9abc97949ebb35)))))))))))
(k 5 8 0x9188768962b323e85a46aeb2c65ab6a5a7691b0c2ccad3452a9e89f264a143b4c9e9194f642fb)))))))))
(br 142
(br 154
(br 99 (k 4 5 0x859ff43217371fe91a4ecb) (k 7 15 0x49d235ccd74bd755ad4f29c23e4699a5f43176618af47c1ca4a5ea19cc30d3b8399697a6685a4eab19327ad328e165d6b69dac661959918a4c8c51c2e8634d234ee0e97cdc61946599b628d6736e86119519173f2ed276592d2e6a78d9569a343ba82b5966b9b32350cdb4ce5e4dccb59cd72972356cdb14657d0e0eff))
(br 90
(br 99 (k 3 4 0x27acb12165bec95) (k 7 15 0x12d26ea1d642976d968895b52d0aba1a9ea3dd4a1a76a3e56c250ca1e74a5a876d123a1e96b2585075b6ca50d374cd0b41e7b211233ecc3a19963fabe5ba176711a3f9a685c5c3fd964f61691cfc61966859a60ab271fd5f34cb71a28d2b3c56543edae65a76c22c29ea0ed2e752d34aace35c52e3959b8a52dd5749))
(br 82 (k 6 11 0x31f0a1a8ff268facb2544dcff8ca5ad10a4d865ab4a32ad0fb32cc3638cb55861b1cc99b949485655d5697fa844f5a232c9a9d) (br 74 (br 186 (k 6 14 0x344344db9687ab4992508aa8f0c93466e730c947d8451c59b6e5a36d075086d9559329242b2a5e35d6736e5a4856736d9250bfc648c23ed42c7) (br 178 (k 6 10 0x2bc9f2cca725e90a7e9394f4665aff14e4bdfe3fd2fccb16731ae6494e68d8429cd196861b451a6498d5754329232c7) (br 218 (k 5 9 0x189575812ba90d853d2c2dcd257113f1811cd75499690b50a3242d9385) (br 226 (k 5 8 0x4642a8622c8a2c927a1693a3b92294a84638aebfc9d31ca24f59395) (br 202 (k 6 15 0x2baa6a929e9193259127ec28f192b88d1b09cc6d8e0a7eceb62d4925a1a6a42b08db6e69252561b8bfc28907649a29d142c7) (k 5 9 0x1cc872dc859f6d730c96b444fd3d85a32db0ea3f9337fa5239b4c4bd42c7)))))) (k 7 15 0x32d4f35ca73e952c28b6c84c744832d2330caf51d74874bd5b2d4f4558cb5194e2cd22512428bad24a6baa10dbb487a6483ec84db9692d4495d5693b42d17322baab27dd7425d664489d3fdaedbc2a141a693a7bb56642852d6dca4ea2489e9d46dab264ca4e64b59146447a16c229c4b43d5a519d092f28ca2b8a52509d5fe32c465a250897bfcdb6594e75558a90a294a858f65)))))
(br 150
(br 154
(br 99 (k 6 9 0x699534f615192868906b25d5da79f459c97a3e261d45f43e860a8cb4dca195e64c4c65a472f1a86952ab44ba4e95) (br 86 (br 127 (k 4 8 0xa192a8f2c4b341cb3a5ea5b2cd9) (k 7 15 0x6c96268acca730ccf0fa4892ad324e83a9e2ce91a1e99d353b41d4f5b62620e3319e872929eb6a8630cd347d4c29aabc2e52978a313e5989fa1b4d6389a4f3708ea196628659c4cb1286a36994a295a25c5b2ab)) (br 101 (br 174 (k 4 5 0x53d4346483dac94aa6cf) (br 97 (k 4 6 0x53499d255b465070ba4894ad1) (k 7 15 0x5b418e26939a74f41d1929e8cd0c20e8c9d485b682c9d49d2143a1489390a411a8856891235c85224a53294f3e9aca9a524e94f50d792f2d0d3458d252735907535491fed41a6751eca5478859ac7d23d432cd560927f42c224eaa9948939fc3994a3aaa53a97))) (k 8 14 0x113226ab2cebca270b30c85986cf08f42e8653a0e8986dc1c9da9ab8a731329c6da8e61a1743948b8a52c327d0b36d3a2e27d4a483a9f8b0ca8329c8f2265ba169d87d87d0d5629a3ea87134bc55d4394a270b49e6ed12b634cf627cc3a5907464a913ed34598522669b45194e54385891a169d232ff4a5375d83292a97274bb12e6191ea92dcaf6db5c4e70a3e8ff2dd8534cc3292d9448951a66d9b2510fa42912210fa4aac487af29bb26323fc87b4cc335cc9838a4aca3e8d5855b4c2ad5a2b3))))
(br 90
(br 164 (k 4 5 0xcb29c59a6441c1dbab0b71) (br 104 (k 5 10 0xcbb9684ab25f610892548db2adab0a6f71342b8df4236465bb0a2df6a4ba8f29) (br 144 (k 5 8 0x42c8d2dc469a79309ea5f2bc91928536ab2a165b91b6f1a6858d3234fb42ecb4b) (k 6 15 0x25c1ad8649d43156d342d967d94344d0b3ed2a24f61234d311a7d2558514d0b1a646a24948df3d598a1c2cb753d4c25e9ec9d0b6592a6b90b235673f))))
(br 82
(k 7 13 0x464b732491a2623986cf22644cfb48d6e29ba51b2395961624771939652ca395f4918cb44a908e0e4ca10647995522a6869385f44735995318584190a47aa44742c6a68885a76659e84ba629e8a683b4aa91655f67a68c2cfacb24e1927f656861a44f5b9686a69f8e49fe24c985a32ad)
(br 74
(br 178 (k 7 15 0x162b3344a7166539a23445a35cd12b8222cca724d4da70b15994e6888962443d6719a9e2c579465399423e1697a4e8388f91d842de7eb8a42487723eca70fc7228cfb29f3e55eba618b7324b3468d729f1329069c65072256628cfb30cd953bfcc7) (br 202 (k 6 14 0x41c688752c4a71dcad3451e344ca324ad7f8d13266e4e98f4d30a3451ed3b163458569d8b4ea6e7f88d57cb7978ff4ed378398f71) (br 184 (k 6 12 0x688fa492246dad67f893bfcd12de6e296cfa6f6194874186d3569b6535a23915a83e24698c7344db15ac985a4e0d6c4b5d3125caf5be148d15f28693cbd9fb0a6ea393731e9231e9a31d495370ba5) (br 148 (br 70 (k 0 0 0x0) (br 210 (k 4 6 0x2c35d31d210a341cc7aea7f85) (br 196 (k 3 4 0x35cc3166a7b6cc7) (k 7 15 0x42ca6a8ecfaf6db31ca18392b53730d9fb0ad29ed4cb7977212163fabe9386b25d6e2dd27bf8dbbaa7ab4a5e83e149bb9a9ea0eb0b0218fa141f0ad6d7425f6162d7f5353da99534dd9fb38bb9091f41cfb29eba42d27c2ed41869ab4a7a58a0fc1)))) (k 5 8 0x4f51f44d7529e598c95255a4498e6888fb4c5b98e7fc2c63c3c2756668c670b4d)))))
(br 66
(br 178 (k 6 14 0x36cc915d4c552439664c8914f92e43c9755b2c25d965799efb08f1048911e4f8b6a62b88f3288f25ec22ccb727dfed72460feff6599ea70a2b8ac223652d1) (br 202 (k 4 5 0x1a2651b67fe143296dc2dc4c9) (k 8 15 0x1751a67d94e65992909b63536d688ff2dcc9c28b0a729ed4cd12af5d4845b9b668e178b290ee83a5267c52ebaa90e6c2689612275d3455a2c45bcbd1336cd1c2dc453cca2091233cc9569a234468ab4a9948a942d191a6549044eaba891ae7d94e65192ad3470b4d2ea153999223fd85694f55d41c69996649b651d4b68dd65253c98ad2892a6ad3443fcdb858d15ba3385a6ed436da6399769f8db34489e14fe4e468a7f294893f8789eaed8743e43a5)))
(br 178 (br 34 (k 6 9 0x13f535845793f291225b93eff0bb2648f5485d36d5635c4ca1d852453ecb1b658a32b6b0ab313ed1) (br 104 (k 4 5 0x4a4970d6ab25e90a244499e4b93e8d) (br 89 (k 6 15 0xa2209f41a67f9257d2acfadac64a5c1c464d32dc633e8c946d842dcd318cfa46cf585119192b70e655b4c633e862412db35cc9468d4699966ca246d94e51ad64391259) (br 83 (k 6 11 0x246cb30cc933c918ff1bd4348d9661885c8c6f51d19679b265156251235487f993618595da196e35) (br 101 (k 7 15 0x42d3d1464b9627d2a454a24449641d55211e14906a31ac8b1a6972a40a552b13e89f15255a5d120d730e46c29b72923cc74c9943e9124f8c34c87d488944c9866385d5491212e45912a93a8a5a5eff36d5635) (k 6 13 0xb12bc9f12e0fe46916db30d525793e651b6699868f0b14b9764896e4fbfc7f89412930db6653fc8f5495e35)))))) (k 7 15 0x1527fa5c9123caf2dc23d129f0d318d46489621953e1b637a463b9929718639a2c9f0e5522a4ab44b2c459866596e67992a7091a5e2de53612533d41cfa589231bcb744acc21d5251d434ba7229aff2974728f272167dca467d6b7fac2638b152e532324713ae86f324699926911e4b0faff17c47912c308e64853924693f95287a987f9a42491242d27d283a54dc692ad)))))))
(br 166
(br 154
(br 100
(k 6 12 0x6d9ae47dbd330cb6d8ad53e4648e672931abcb035324737153276469bcbc2968f4be665794628d3aa999f9bc4c5994b94929154a5be8b32eea632c91aa6d74ec3c8991350db6c7)
(br 140
(br 156 (k 5 10 0x8f1b651a5e57bfcc713a510ba39152091566393ab1) (k 7 15 0x59d9d4f42ecc791a1687a276d2549eb3b8d13aa192167d3d55aa632d8e5766e1b76f2ad5331e1e26eaed9d9f16665a7e9dc85fe56e5e21e9bdbc3991ac5946a998f63092be8cb5d89e246993a4fd0f5594356dfe2bacb639579bd646c4e6879522df0f4dd0a4e959ea86da7685cff1a18f1359c91d659daede4c2adaaca8618e7fe35855b6c6216ade356d4f52f566af49))
(br 190
(br 82 (k 4 6 0xad0596594e6899491a42a1) (k 8 15 0x1067a1cadad70541d2244782a904b14f5a60a9b2ad3446b83a4489452cad5d4a5cf62e1b651c5e664dd757f9314a42a97499cf494812c485499a969c8962652d133fe5e1f42adb447ab64627b8990a844f57548c63a67291a5422914218e911848d2855ab6894e953928444d234a5214493a5092168db4ea2725493b6d2daa1128f40f6a5b2ca7a62d729c97cde464dd4f1495e6ce6da97234cd318597b08f4c6c6a30cf4dd46bdd2caf14265b1cc59af33898659a26ba74d329737196c71464f6f6aba6729055659a6639a2692626b8e62e44c33ece52ef2cb30a67a9c53aa67f93d4e95ed7879735b4a3a768ba665094ed8a273d4c64265))
(br 70
(k 6 13 0x23c89ab251a96909534de7ad336c328fa508ad8ae65448db4be9e177299eb5c252bb30dae23cff6d9b295047b4d3e6d986559464eb4445c94a6f136988f679b2ad1562253a9b91348ed6b3)
(br 40
(k 6 10 0x639fecb254a71fe9bb5c18f3389a6e7fa1623cab34d3731e2e18e9bdccbcb9ab6b6aaed3e4653ca9cf56b32aceee642a1)
(br 20
(k 4 7 0x6d44e890d3cad4f6520d729274d255)
(br 30 (k 7 15 0x1235247f95694c3c35b1ce0c840920c9dd2a0ee75096da1cc6d1d4772747b0a7cf8ce67a5c29c922ca548f32811ed318c922c9523499434eb21265295a79290cb35c8f69952656751242d174bf0a18443994152955aa1) (br 10 (k 6 13 0xad29c449f4591fe9bb5c89aea9e91742cff26e55c4f1290865614ad12a35ca732a9e9e95a4904a98e25308da18892090db32a2652112d31641249dbc8b2139fc2c9546998e95aca84d9) (br 80 (br 82 (k 3 4 0x65164da82469) (br 74 (k 4 7 0x1ad8f590c21889b9dc6526f4f4f49329) (br 58 (k 6 12 0x48d1713a5598ea9b0e9ba16274ab54e1f89042088ca34c61048624885d44ca44f405094192a8c22c9a521) (br 18 (k 6 10 0x21c831fc2ecef6d1f5850fa47d3c275521398647cf42386d9fd0b34e9645d299c8552757644ca7308699a55265) (k 7 15 0x5e53991a2e45f137525ea4a633d17524aba124ba3093a5d51209375174425d43b2902eda663dd55d248ba690c644889575a62e8c2348322c8d30ed649e86127a49948654f45da7a49064d2274c30fa48924a92e8639a4310e65d9246d8449b866b2550aa4e9224489e924220483219462dcb6298c842e83493f59174aa05))))) (k 6 13 0x2934344c50e1e909562a4392258e7f94343e52cb4dc90a54605395264631d378bab46159667a9c8793a7fa6ed7))))))))))
(br 178 (k 5 10 0x13f51d434ed394c5190c790a621b6a10a56923653172772f21697a32fb) (br 82 (k 5 8 0x44c8ba1e90a630b2dc4c50f64aa4c4a6e9ca42ac89db49372172b19) (br 186 (br 66 (k 3 6 0x45d1e94a6ec926f69) (k 7 15 0x4a6be47924311866136a908a92de52349d4a998e9b8392a58194b2464e9434c539aea98b9f687a177d2965dda42922ea99569b94422f294850f3ed421495499a1e485173f86bc5d2143d476993122f2948552485a5254db51e1665)) (k 4 7 0x11916656b2448542469928c8c94670a95)))))
(br 174
(br 154 (br 161 (k 6 9 0x1374c53b0c79bab698c4c52caf4fe6e63c5c1a65da7f375698f2312152e169da622169fcdcc78b8ad31cb79199c8ca62ff) (br 156 (k 5 7 0x56d4f18e69ad71329f17226a7afb2711758ace31d2354e2719) (k 7 15 0x89aacc70db50992be8b9a9f678c9a131d4f4659390894b224ea6f4f2535b464948a34fcd39baa6ad11e65b1e4612354cc76590b9b9ae59a84659ae59b2453f8290df64e5f591465fe2fb29274c78bd5c6d9960cfa7a8f1355c55e6f5329f23698cf2a75b2accb36d134ec2b65d46247575797615659976659b72145c7faa6b599f23a5a7f07))) (k 6 12 0x11924293dd585117a9842d43274851763d946496e6da7e63a2e83a720ea4aa842926e939f683b26ea41f0b29252466cb59))
(br 178
(br 158 (br 99 (k 4 7 0x32d2f49c2d465465964ac2c8ca8efb) (br 85 (k 5 9 0x52aea5ad0cfb0fa4790ba19f698b2c468d95aacca70caba9856d94aa1) (k 7 15 0x9cc652f3ed2125e7da1698a2e5bcfb41e4293a3c41e429c94393d8455d5956d538ba9e45e8642e7e55d439d8add5d394ed4393a5e54c599632cd9669a6261d5d2f8793b50e0e49d3b50d7527e93cbdf729))) (br 99 (k 4 7 0x2247f91a16cb1170d74f4659647d0c95) (br 85 (k 5 10 0x8cd0c90a7661c1ca7917ada62a192154e3285b2c469215a90f8cacc90a5e485296da84a7) (br 127 (k 6 14 0x4fc8394f56eae9fac69cc8d0b2470f4c416acb344d9918cb56e866dcbc5652fab9764bec667d2f9cc6452e5eba94b83c8498ae727) (br 148 (k 5 7 0xb6d3d312de9fa43075d42848d2d6b73917556646afa9743) (k 7 15 0x50d4f52d3f4c53b32d2129ea1cbca7c9c83a2e9794387943a597f579a69392115748539dec6527a990b49d1920f2112149ea6a5a16a1ef4a1e776a4853152d074bd2745f4e53c8ca2f4356f3248d4b11a55efe67dbd27c58a32468bb6d211872f146baa42978e493b246594e59ac6fa8f))))))
(br 182
(br 154
(br 99
(k 6 12 0x2bf3393a1694a1e5cd31919398cb2c4cdb6558a9a9f2f659592b28ca8673131fe42e7a91887b2ee7431961532f4e626a18c9ba9272a4aa2a4a15f4c91b4eaad)
(br 127
(k 6 12 0x1760cf7d284b5658ad53da621d2f68c8c50eb2519b7290cb28e466da171929e55e62ba93383c845259656e7327)
(br 148
(k 6 13 0x53d6751c44e9f7d57cdb1b6b3abea3c3d3f42d230add3e4699aa698a8e9e93d5f55f93a1f572aeafab667ccf468cb36cbb648a7aa73334d235ac1c89a4743)
(br 85
(k 6 10 0x2c6cb17d83c843460e9c9a6b1ab719242a588cc3c8b286de4bca7a9739be94ba9c4d0b0bedaca165a7327)
(br 169
(br 57 (k 4 9 0x35e3268ae6a7c8c98a9f272dea5c4d43) (br 50 (k 6 14 0xd730d935fc9f91a16cb44ca71966d9066bd5c4f9865194f0714687a274314b30cdb44d0f97927ab8c383a868f) (br 43 (k 3 5 0x14b43d0b44c97aaf27) (k 7 15 0x54cce4693a1ea5cbcbfacf570adccc1d4316e53952508b252d272a4da0f4a949c4aea9071b4aa43d1325d275adf49388ca9e68c8d0f44e5e42d2f48d27ab8a5c8d211471944e0e28d0f44e869d12344e961e8cb36c7f34d0a15552344ad55e4e5d8b449cbb36d4b43d1397aea48d0f49eae2433343c87d2d1383913a18ec42d5b4b9134be969397649))))
(br 57 (k 5 7 0x53d1342d23226989574fe329794f50e4648e4f6f) (br 197 (k 5 11 0x51c93d5d0715b52d2397b3ac9afe526ea52eae42d1348e876f) (br 183 (br 50 (k 5 8 0xbca86cb344a726685a8689b5c91a4ec3087659a62bcd36d92349d868f) (k 8 15 0x2468cd5d0750c97a4683861c4d2121d0b1666c952db87a4f99082588b22a5074e4da3e88d2844a2a92f4e5075adf44ce428594f324d1918c928ea1c3d4b898bb42e321933344d0b93a7430d3aba8a1344ad2a80a12919234c9428cb34cc35a8b453d2f89a164be4230c8791a3293858ad4c92842241d43da8509926d154b5be82c9a2d71a45ab0d3a3b24630ccb2ee0e48d4b2ee5e48d212ee86492428c9474bd4389a162ecd342e4e57)) (k 6 11 0x29ea4a8ea5a432f6257f24690a5e8795232cd72ce4f572b6a386bab723a5aae90c1c48d273496339)))))))))
(k 6 9 0xbea5e4bea649e8eb512f49d6b59085a5c8549c42d0f41e7fa56156b290a1c845a9435394889a1f294cd27d0b2b75))
(br 186
(br 154
(br 190 (k 7 14 0x1492b6ab292c754ca7a6e599ae5cc509af4f91a1e90865b1e2e5cc91cdcd12b6b19b73d94d5c56d310cb49b986520834873734495754f9a1766dc8d171b66594f13a795b68893c4d3318f2356893d6d814c67b2f2b643d215592344d21a9a6e15b509666b92165c8dfe94c1cce8a135e9e15a21cb3508a1329a69339) (br 158 (k 6 11 0x12f898ab8b91358e429392739dbc50e2628596c74dc2ee4297d4ca9a166d90ba1a0e21743d2865b1a6dd5d434c59329) (br 206 (k 6 13 0xc7344879fe26f435acee4a48f252ab4de0e44929c28cf18e67a8c919ad130fa3691215568db529074aa8449dfe41e6e5598eb5107478e655d079498ec9) (br 222 (k 7 15 0x208a264a0e7d224224faa129441c893eab2288c7648d49524649d2329e68b0aa4d4cb3a926ca63a724693a1656d49a9e2d1e2df4329ca14c55619650c8d2149dfe49e6e07e4b8d6cb2558e651a235ca72e2aca2453ac4ca1e99326e89a4e9099542284756492f26eacc5d232269bc9d6a20e68a3c93cdc90a4eff31d2a49d212af7134acad679a2c468994186872cd3791a2e938a2a1a492529) (br 90 (k 5 11 0xca4892a1ccfb6f1291fd85294392448965a169725e7fa1691a2e949174a70b39) (br 100 (k 4 6 0x12e8f4dcc74a49baa687a5357) (k 6 15 0x2674f4e45cd073449590a275356d570b7de5b764c6d9a591684dbadf590ff59e92acce6469888754d632cd3789a5257c348975bca34f29f5925642a1)))))))
(br 190 (k 7 15 0x2cccb29cad18ea90d38b917a9a5e3ee52a108994854485296983fc5d499396e26e949622e92736913574e616b525249c378ba43904208e5292c46d284995a852550d31562ea3a5e4cd0f4a531486161af173ed215484c626659af175264e651173ed479396e196539a26985952a5) (k 6 12 0x25f534dc6d9f685a5ec722e135856d8522854732863add6a2d495214ad2bc90e940118541d31584eaa964ca4938d295242b242919369286838fb43d273aa84696428b992b594e845ed37a3aa795)))
(br 190
(br 154 (br 156 (k 6 11 0x9d346cf4b58c68d4c45ecea3a530757c685a59491336e2e978cb35cad93d3ca3b4a4ec6429cca2e96b11e63c5c89cbcb3ae6b595b2349cd215a3e9a4120ca63a24568ad329a56349) (br 164 (k 7 15 0x7fc1e4641e2f4b5fc89a972f0b7cbd93676b627a9d1cd9d31ecea984eb7a696e491dc6d7330bdae258ad665e04a92cebf9fe4ed2cdb0ca56cbe462c53d6e52f8c85096634a7465b1e2f5716a2cc9bb5e9656d575bc32cab89d7c5bd57659666bdc65f27) (br 188 (k 4 6 0x15b484a7cbc2ad134de9657e4307) (k 7 15 0x4c696afcf55b54c1965694e6bd3d73918c0adf6752e6e48d858794f93a4231c2cd3a63c5c35d52a5adf2117b599866dac69da8f292973717794ade2cd85a5aa70f2c61b4b56998656d379d859a74c799c9e7b5704e98f23a7a6ea3a428794f899132af276bd9160487cc67b2f1a64652144d3a4bd13a98cb54d4753d5f56d569ba524cd5b57c7fa6f4b2529ba1f572beabc86e307)))) (k 7 13 0x10b2a4b723293a43a51172a432c2d19659a29d1b452c73698975b890a669bd5da585a7269462d31659ae2756655c5cc734a9cd264e2df214e5314bc2b72fa4c9d170b0d6d7f93aae9cd672ab511949ca9369174dd5331caa232cb3453a217174c5294bc97a16262cb35cb38bc9d6b85))
(br 154
(br 158
(k 6 12 0x176d2c64b51275a91b8111749f0a4bf1ad291a6913749d0f45eafa1266a1a76a98bb2ad6f8798e9b855e669ddbcc74de2e50e5218eb7cce264be4f59)
(br 222
(br 184 (k 5 10 0x97c4d0b48d2722685a4e90aac90a4f3705acbdb15264690a4eff4a4c7) (br 172 (br 99 (k 3 5 0x25d966529495) (k 6 15 0x11349c91a1e89a429ca9693897a4f49b7907614b7d3d43cca3c9ca425da9687a265264e4e46bcbede9d272979195cd66cea86ab050b4b4991a3290a4eff24f370353273a4e70b29)) (k 6 9 0x13924e8ba326dd5c2d59653966b12264b8b546563850a349cdb50a5ec29a44dece4dd538996234b0b8d)))
(br 184 (k 6 14 0x93ab50f616ae4a53783b24568ab83a347f93a9b98e9092193ad414f33ede8f1cc9d3225abfc65b1e463235750cdb8596f2de9d31d3758e2650c5ad5e523244be9f91236438d) (br 164 (k 7 15 0x2b212b072253aa1694ace148391268b0aacad43029d696b319143998cb50cb385096ac3de4c0d9d6fa9cce5ebf82d7032346517ab98506dc8d1361542696e4b19c8db45caca2743b1e34caaf24cd6315f89d0d572b6b790fafaaf2f266ceafea1ac6abd671bcd) (br 192 (br 152 (k 0 0 0x0) (k 7 15 0x5ac89a535323297d7c94e742474f97a8643da557d3f8384e9fe63a872345d13c885dd6b91d3d5350d13da92944f0a286ab286ff31e3255e6e20f3726f1313750c952254264ca431d33a1aaf19cea4f59)) (k 7 15 0x16732e63a5f4f1b697d7c31e468cd6ca9923466b6aff349794a94ab47f8e656d564eb322b58e20e56a84b1216539d14f9793f4ecb79539fa5e0e26ebb065cfd21bcafebbac65aa5e8625c9bdbeae1fea195a63c8d179c82eec6908ff9993348d0f3fe97432869bd5ca5a7e52cbf072ce6394343dfe2cf8d94ce73b59142ada32ce93920eab9135ad5b9ce36b385))))))
(k 7 10 0x5a9479098fa57145295b89a4f956149396e4de321a7170c74ac648ba7f27ca919232b4992a54287da272f18e9b9a69cc5d27c2869c5ca498ec2a7e9bc9d6b5916e2e969a39a5634295a59249da5ac9594e70b29)))))))))))
(br 142
(br 90
(br 147
(br 159 (k 4 7 0x1664598e2b3434ee527fb2d0b) (br 139 (k 5 11 0x1430c959cecab1571ed2625e93a18ae4bd5f2fe669d99ecb12667b4d0b) (br 154 (k 5 10 0xcb2fd0e1d4a5b88cb67abe56e7757342acae3250ab31cff65986526472f) (k 7 15 0x274cb4dca12fc0d345a34979d6e222f5a32ca342cd3d1b44659f69b9ae3ed0b171a1a669eb2cd368e3c6899269a5434d1a3a8b5992fb2acd342e429f12f28c2bdf66ba1665c85a24a8954853f7b1263a8d34f4555a2619ae6c9d4699868d32642c7acc53cab32c9ebec65d0d0b90af6c71a263adeaa92352d71565b5b094b2c3215be8611ab325455aded131e5f49))))
(br 66
(k 5 7 0x2ad3532c3266a46acc65c5c9526a4a8d60dae0a6a4ac5e7ad3)
(br 75
(k 6 15 0x107485494fc52c711ad663da76558c7619f63247f65d0c45d669da0e192b328e4622e7141c7f65cd445d1f1fd975f1666c9ae6798e31d17ba99692c2c0ea52beda2b7)
(br 165
(br 30 (k 5 11 0x13516631956af9f665a168b4fc29e67c84a78de878b8a74a9662aca7255a2d31664a9a2af) (br 21 (k 6 12 0x42d16d125485e3c91a1692a0e9f2177b1438598665d9c859a6b311f5649969a4685d2485a6665a5e619715bc59a42b99192f7fcd4a184f5bc87255a61864f518fe57a1717) (br 12 (k 6 9 0x132d3121525a61a655c5e6a8b1a67da7c14e35b4cba4d53f64a5442cd33a992b30e2254ad2947126a9d2e912d1) (br 57 (br 159 (k 1 1 0x10b) (br 139 (k 4 11 0x20e6b94eb7abe67a3ed330caf91669b2d0b) (k 6 15 0xd318da37b1dc69a168b0ea4a90b41e429f21661997672165bd1f69acc42d23565a24a92334d3e48d674903adc56b4953b2accf64e1665a5e34e0e61859ae4ff30e4735))) (k 6 12 0xfb364c3a19239a8c985a8c32d454dcff2ae6a7dabe85a2c50d252fe1655a4661abc48e6a42e4250d6b32d078ba92d3)))))
(br 183 (k 6 11 0x31c3da66ada764ed1663accab2aea18a1ace425f9570b2864f92a6196617f0b2dd8e99bec4aa2ea4a7ad3) (br 210 (k 4 6 0x344b1af6c72bc85cfc90a7ad3) (br 219 (k 6 12 0xd127cb345d69216c722c42ece8ba6b330fbaba5ac3abc9eb4c85cfc65a467d8d15d56b49457e5d7385921255a793) (br 228 (k 6 13 0x2251aa4a5ad124685cd47da172145c4853d85b1c8b0fbaba42af22e9a88d4d4b742f27332169da7ad3) (k 6 15 0xb0a8da2217373fe6a8b8fb63d5dab18f874b46392a59a2e45d8c42ece8b8ff48d559accc918d14f6173f27ad31969da4655c8b2bcb3524c77d96e2424ab45755ad2515f975ce1642d3b255a793)))))))))
(br 86
(br 100
(k 5 10 0x5752510e9529497a762286a4292a52c5c919973f18648e6e32d3a48d0b63a8b35)
(br 70 (br 146 (k 4 6 0x4ab4ccf34a28c95ae8c3a2b453f) (k 7 15 0x21c7dcbcbf0d22e8922acff228a32feba5c55928cbf4be8b350a4a7b3b17ca19b8b33449fa293f249fe9495459a5e9e84bb453f2cc8b358d9519d46c9a6850c342da2698d33fcb99aa54689164f92aa5)) (br 140 (k 6 9 0x574a931219e55ac8722fc8b3518e859be699f69529a1f6c70e248aaeb24fc9dcd712d0a949f8a128ca90e7422daaecd4952942e5379a8e71275) (br 180 (k 3 6 0x246c72cd175b4d3) (br 20 (k 5 7 0x17ea50c733d0e9294aa1252a48355266a128694a4aa2854a5d) (br 190 (k 6 13 0x41645754bcea11e751c89ddc54922989524bb3504ef12211a669115499aa84a49296455950d146898e50a9525) (br 80 (k 6 10 0x5b712a48c734cd3352529eaeac8ab3450d3252146995213f591a47fe266a22c6a62549515293a974186c7ac8d2c4a92a5) (k 6 15 0x15d2bd4551a5e752e2c8cfc3ad24d1059ceac321d8ea49a295083b234356d37735855b6e2255671769226e75276b8a5713352141f6699168a4d54914697b1cbaaa4ea429a453572a2a92b08e2a5))))))))
(br 74
(br 105 (k 0 0 0x0) (br 82 (k 7 13 0x1279b83da351e49c975c9717fb0c1f8bf288eafb11a96c2c28a3d922d1479591454225a3d9228f2fec2534875c4bf7f8c31527f152a30f6bb5cb6c498b96d8b93fd7647d0761b7c4d5179bac229d1e7fb2450e3e22e4685851285b61be28828d54ead1116a17d97ec7) (br 100 (k 5 8 0xb71865d9b685a844d4ff6da16bf1231cd7651986a7077909b6fb) (br 40 (k 5 8 0x1f6d712659b1c5c94e51b44870e28c8c72ea46c30fe388eaa2a4a4ec759aa16db) (br 34 (k 3 4 0x152b4ca571) (k 7 15 0xea43b1cd727ab4ac22a4fb41cffaab6c30c8736eaad11428cc5c9fa2fb50b742db668e14c8a32aaa768ba7b35099e25696644d0f485aa85d42f72575815a56155545968c7125432926a605615a5b971545494a1948b461a1691d642cc3d606aadcb22615451de5b71))))))
(br 70
(br 105 (k 0 0 0x0) (br 82 (k 7 14 0x4789adb33c6da7ca91356d8d428d1e41a0e41c8ba3cbf4bd3347c50e0e61a3e5fbfdb628c9d4dcff9188f4dd1f1bebf858c19fe510fc48aaccf7db444fd35c4ac290ae20fbaa86a9e9745d9f66d9347da4a6d1c8db45c8b9b7712165dcd4a2b90af6d99e4593e5f4b99087f91edb33e92a1) (k 8 15 0x6897250d546d9342a521269426886ada86dafc6da42b324254a8436cc3246762fb46aa551a2285699e86b9be41242439b254b4490a7a43ae4a1aa9d41046954850972db32642850db439562462e2fb57b882ef4e87149bedc450aad5fb682b6c4df5375beaf233fd2718966549565b6619ae64c1c9db7eaa1b7574bd432aea1c2c9dc1e7b3509fd75712e255ab27fa0f356d86f871148c21ccdf44922b3302ab06a4484aa32e5a325)))
(br 105
(k 0 0 0x0)
(br 66 (k 7 15 0xab3fd371b655a2e2a53545d963ea3c5facefb13ea70ab3fdb623d3e42d16a11a1465895c5b65c4a3cb51954932b916e858486aacb694a14646596e49a165db24df54864aa4779a8514a5659b264c84871565dcd53e28699b2c659726ba4cab2ee2e45c750d24cb643589f26642cb37d662ccb91744961654a6a20ca528572bf17e979f73d0b95166a5496f070fe3896e770d250a25b69d) (br 62 (k 8 15 0x59952550555091e6594e1ab2485952479666915264542858a28c87d9572128c871075b952dbaa883a7a3895236d074f56e93d550bda85496e85b6c874bc8ba4e63a8f4a753229688ba4683d55193033d1576dc4855b6d19344b331ca253ccb0f4d164463a92689452db88b341c37cee17a7a839d425348a764cd459875325b7250836d8ff20d5620e165d84e92e2ac7b518bad17d8db21c859fea32ac28da23dbed1e18e6b0a50b12d689c4a184e9569731c8f6da42264ba51aa5960a1bfcb755b6d17196c75094ea5) (br 58 (k 8 15 0x28dc4509dc32d23146db072e228b45192768591941eda1452db8e1441d2150883a84d2d2b22a48a28ccf49088a2e4a129ccba78874845c96edb252a13b8db152cb3ee7a166db30c54b2c53b7e0e0aa54a1c5c952db253213033d688c1a8c4c9f73d8cd54af882859855c5611aad2289a28c8585b64394690d0cb757d19aa883a86a11450b4667b450d141d29584858fe2ae4569288d12663231d43250d69289a4186a4d46d0da1365a1ea32391550d44d96b42590da9aa2e63944995c8a913a9f388711352887a1cd278cae51e16edb4843ecfe15490d55a5939579aa16511723d0a91edf42e90e2bdb7196886585185a32d145c9f53857b6ccf0af6d99e65a7c55d839eb1d42a5) (br 54 (br 82 (k 7 15 0x2aa53a5a649421a265d54a1324e3432aa32ca73894230d733505cb7e7aa797e49565535494b5a30b26a2adb68b8cb23c832fca72929aa2e6d9c46da87020dbc0cfd3310b48cfb39b1c5610ec722caf1e85f972a355caf1b6ada46c727857b6cab3eedf190c79a90b9f943908b9b2cc38b91610e9d8be9291614d543d4652d68c9c0e29365906478871fccf5f81ea4355189aab5226a432d46572a9) (k 6 13 0x27a64868d652914e50b24451925124e549a48c8a299aa954998df535f66d864aa471464a6c2e8b850aa05429154511643da84d22856d648519e804e255922e9dada4394ec95c46b350a25093325)) (br 46 (k 7 15 0xa94649e8e21a85091436d4253c8444aa46d952d1aa954a4b12ac8839b7814654966499a7630e2e41d57895646d98e69aa95737d432872f0d7ab8f72741e7a2843557cabb68aad6436cd732eaa6922cd427c8b3583ed522ab2cee1564eb6d2127ca93ece227c8b418ab3fcaaa321546f8fe7128b4228755ac95550d3d1ecff9aa7496a441ea5a696889f22c3fade6fb454e624512657227c43b1c8b2e542a5) (br 82 (k 8 15 0x1555a52d05929c7b592842c914aa8c70e8e49d99e8b89d4191e0b222c650b659424d0472c94e0e61d135425110b2dcb2458cf28cbf548aa990d66c8bf1e8830b72a6fab08a2968f5a222c9f5381dd8e458f41e83441d154249d0b36ca92dc54a8acb0a2d11166da849a22c3f952bf0a35fa3c5f8a4a74e9a45488ca6a859529d688a31a4991351e5c45126572538db22e458f5426109f2a4a1399b625c917f8d128450996db2a55645c7fb6c8ca5a7fb44a1268db232a930cdf0610df1286a2c94429aa891d663296b446fa9d3a71) (k 7 14 0x16e55686858a15482a67aa1144291c42a5424d22e639664ecb76d88754d54aa690a35c4ab57c2a8949198e2fca1242a4a2441aba8636cc932e0f5534850c5c6dced5f9ecd4216b8b6c6dd746d8aa2ad66146e3353498e68c949a8d41a9192697216445485171665fb1c6489aa92aa4a99))))))))))))
(br 90
(br 146
(br 104 (k 6 10 0x94ab49d4f4568424be537d4845693b715941ff39607722db816449edf74226f674bee228d4b2fd2f2553d9484e5a5b684bd9efa9eca6b28d0934d6165592d565714d596a5) (k 8 15 0xbf1aea324cab34c2b59213a85b5cbf58a54cb07d4bca32b49d2533d9a9352e24ab4d1a1649e95b3564959324954cacc5f8ea50d275296209d589b4a52ccb92b4bfb88b24a8bf07d9792f5693a9e9d42753165ac4c99ab1c4d53b49d665584aca4b37d893cd52926ab365cfc3e93ace92725c1f4cb4598e59b26fa4694a31c7d4b48d27a46ac465a96ca5b4b1324a5234cea742948dd09a1d8b333d9a93350d352fa529f44c94a9d236b321))
(br 158
(br 154 (br 151 (k 5 9 0x117302b790a83ccd5316f2161e5195e29f8156d6f2155f99c4c599465595b2bf576598727) (k 7 15 0x2874b0599a76f0853a94ab931eae31252ae559142c7a1c5d374c46598630d43c0a9298c1cb7aa6988c754d6fa1a0f0f04bd0cc7659a62975785a8e9fa769b8d387a0f291295b58155559a188bd2ca59a7211733383c4cb69a634d3335cc31a263b2c1472aa3992b32feaf27)) (k 6 14 0x13949cdac72553f1967da662535750d553ed6141e964290b41d0fb285bca56551edf2113994b4549))
(br 162
(br 154 (br 156 (k 4 6 0x295592c4b691a58ca44695b171668ba972f) (br 66 (k 4 5 0xb1174529932d0d1b6a343a992ad) (br 75 (k 5 11 0x7568a9e162ab97c4d3b08d4a6266bc1d5730c154ea2e872648c93fb2d0b) (br 57 (k 5 8 0x34ccb11a4bd3a96c4c83b4aa5ca490bfca7c2d17) (br 39 (k 6 15 0x4c55989a6e7fa168bd0c29517a1dd4a191345e97072175722e31e272f15665a17b713b4dcff42d17a1869d2e0eaba5f9312fbe91a3255ba5) (k 4 8 0x2267fa1e8bd0c344952ce2687a2f071872f)))))) (k 6 10 0x25c63a7e68ca4b2a16a527e63b2431cd19490b5299273242599a2850699cc972164259a92295a3930c94a64268a934b))
(br 170
(br 154 (k 7 15 0x484c72724b917a594689a427d0873ea261f6423d0c7344fa5d10e2cd4690a269d1075992163cb48b83e8ca1f52d44a62c745d964a89545ccb6b97eb10b9519560c7484e245c6d31d212aa7596618cb30e5aa520e31eda55d8541e5a30ccb4eb2441cd3598b3b98b3449075cd2aa794f5c92921d5948494aa69ba8cab242acb4da22ae9ca8c44a7689acd7e8d) (k 5 8 0x4854931cb31665c64263b245bc8525caba874b9093963ca42fd2152e52d1))
(br 178
(k 7 15 0x28d29272a5db52f263212da97a423d61465196479ae5fac45993e63b24a518e68b0a344ca5894a5d2546b8c934d6645d592c52fc68b9ce97e4a52a8d0bf638b0a0ec92648d5995f296a3a529db4d0b90891a0f5b25283a5e559974f1664ab23439a87d956658d985a94486da4ab6a4bca5a32d)
(br 154
(br 82
(k 5 13 0xd12fcb912238994388a72e4a1be9f432ca3164771b4c322c9f32b3a2e4a73ecb48d)
(br 88
(k 6 9 0x27c7d45c9532434d3e4aa1661b5cc711e4e98553c891264edccceb0b3163a2ecb08f4c517659aebf)
(br 100 (k 6 12 0x479f4852552d2343e90aad12a6529e9892d5b517a1a0e28ca441d2f27aa65bab3370ad51926619969d11342cd350d5ac7) (br 70 (k 7 12 0x344ff2acb897eb90a313b13689ae5f9164a4ff2e4a4a868592989b44c334d676d11644da210e699d4931248930d66ad166458359048914457d4904889b8df4b6ae2bcca4b9688912bdae42cd322d9e7d1294bd59c692996af21cd536669295) (br 150 (k 5 7 0x6c9a656a7ccb129448fa838d94a4d356acc53d4989a42c7) (br 86 (k 7 11 0xab4c45593a5c89763db41b920b1cb9b6ce4346da2112e93a721672f42d2316727b6893db6f2390a3be9239790a266a7cbe4f71216619463936d89a9729091d3e5e838410e67248d17a1af250d7528d4b94a93ad) (br 54 (k 4 8 0x172872ad295994f4e5074f92f44d8f6d) (br 78 (k 6 11 0x14b9194f93a52366424bd434852989a0f6d063ee55f4a4a1b6ce444d3993a169183465f7db8d2453d0757da14a6da41e93ad) (br 214 (k 5 7 0x1671274855667db425cb968966909442cca3486db29) (k 7 15 0x5c8a9c4da29090722690aaca159842344a3486536d1239794690dc412397b737db8d2448e5e518a1a9683a736d52627cd22651a97c50cf45c59aaf1298a9234521b8a522e40cfc492626d148455acc2114690ca6db752d6bca72a4e9445f1290a62242ab33eda344b3484a22436d948b331cd1b8863dc693bd))))))))))
(k 6 13 0xbf32d4917e4bb1cb8b0a5bc972154b9092a35ccb9f86d25489a42752c58e54e7220f6d4e49524e9ca97b568ca4a52c2c298541d4f10bc2d2e429f98ec9)))))))
(br 146
(br 82
(br 109 (br 101 (k 4 9 0xd29d4f45a4d1a6afa64aca9ac2c9fa9b19) (k 7 15 0xc2a9e53e165ba6a8cd34a6afa26a3497a1e83cf4464da6b51a0ab468e4a1277424b49d4c98528b2abe853e874db897113b0750e6ab910b4bcff43d1e2752d8389fd349d5663ed116ea593542d1949b065345bdc53508d9aa16ff47e664196131e46bf)) (k 8 15 0x1766f99f0b0d65bbec43a844ce32cb1425d9725190b284cf5f84e9730b49cff6586c972a315a535fe2e4974eb2c37d3abb9aa7c49d963ec93b2d3f3f29a3265a5367a0fa56b266a4d5b226ac937e7e950ad859569189fae2ad7d92342c28e9afb5c90b48d7e24735135999fe7dc9ccc8b2596421454d2ae6b0b65b1c8c96e2753d27b5927b6523f4d6186b13d566752112db08511a429366d2acb028cd34b3a437d27a60561b3a425f53d4b44dd0ab36511a4ea869b89d5397f35858a6c649e8a3604dfa6ab29a95b0b15ac6a7ab295596d1))
(br 104 (k 6 10 0x1a1156a6ad26926b712ba194859ad641a4856e51a635b9328650a48d0546591434a3cb3beca44a53d4bd712551a4bc9525e4aa366a5363275) (br 99 (br 100 (k 3 6 0x1bec3184af1f487) (br 148 (k 2 3 0x752543d) (br 88 (k 5 15 0xeaffa9abea3a5e91887cacb46f8534d25ea6a4769097576e37d4648cad3590520fa4a8c63335) (k 3 4 0x5c5b9274a1)))) (k 7 15 0x8db8b0ab15647f91e22b25291562844eb2596146509a53d698509d4b10f44a5465f90e8d2524291ec95987f972cb2acd30b1659a66c88f64acc9e146cb34c1e91a64accc632cd31966c992b33bcd4142750f4659a88cacd626d09aac52910e9ab242166a8d59a2c2c43d21669b728d9aa526c8c327c59a1d92951621feb31159250e522329894264b2c37cea5891a64ace6a4d529368c94a48d4592b3f))))
(br 100 (k 6 15 0x152c29d495214599a6618a7c4e6e302c2afadaabab6a328fa9a8a1439188e65acc61b4ea7a549f94861a553b351963fc5759cfcae95225cdfa28c329e751a6359a8bda462eb0c874a94ac7) (br 82 (k 6 10 0x26e5c8cb9aa7c858bf2fe57a8b139a838ac469a48874aae2c72724ed4d34919d093548d1f49ee2d1) (br 88 (k 6 12 0x13565a1ccf1a4d31be5c46d5268a34cc30fadf9a8d342acc23e6a4888f13e4788f3acd48e226a1cd6fe9884a0d63e91e23cd531328df21698a5e8ac71fe598c324487639be95) (k 8 15 0x1534fd4f0df89a965197f350a99aa7a651a22ac872fe6a9ea146141d63843b1d5231d2a27a89b1c85ae8cb31c959f86195657c4c97a264394669acc10ec49c50b34d668b29669843a3cb3518389ad8b34c69a3cb389a7c8994643aa42eb954ef12bca8aa488948d27b890794a566a750bf9a935328cf3450a12ac2a8aa9b1c4acfc18832cd621d1e23a7ca9092b3ba8a352c59c4d2f208b921c449bec34acd4eb4d0c79a8368fa54b1c9509c92e6b4a6ce534499a6559878968529a18cf24cfb353a97434c97a26d11a2772fc8b22669a7c51a6e689beb39a9350b95166b710d35e5719ae252a2269eb4468a54208ba34ccf1d5464a88f44d432ce965fcd6528d))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, true)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3.main
