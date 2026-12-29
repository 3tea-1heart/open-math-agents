import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3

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
    ClosedState 116 238 (0x20084000000000000000000000000000, 0x155c770000000000000000000000000000) := by
  exact (br 134
(br 108
(br 141
(br 136 (br 152 (k 5 10 0x5bd3fafdd55b59495ad431ebeb292a8d12d5a513b2d0ca9a9a346b65a6cb35) (br 137 (k 6 10 0x62a44d72a6a5a865466e5d5515a54ba3cd45bd22419af2d0c99bac2a9a872115357ade6fa6e5bccfa3ce49ca6e4d555a3aaf2f) (br 107 (k 6 11 0x48d448bacf353145895e5d99a629736d26a62a42a6a7f9525a9aa5e9fe2c95a6a9fe0490a56968b159e6b77) (br 102 (k 6 15 0x14348d3f2e2adaf2e4971deb62d2979c0aa3350b2d1eda9aab6b0aa6a5935a898aa186fbbcb52126aba98a1d57d31535b6b0339) (k 3 6 0x91a6f6f45cb7d1ccf))))) (k 8 15 0x2c4991619a94745d359ba5b631479aa6e27e96d857341edad70b0b2499588b08ba92932b1b2a6a2c69b2716145d9250d17b897956e6b450c95899a25693abf4d2f4c997943918a94bc9544ccd2ea1e8dad2ac4146e64dac2d197268de4a599a4fd49baac3150ee58d71b09a35b9acc4a2a6297835d13a3a865aac464cbee228b2f1ae93d1cc92aab1a6830da2b0b348aa8f131a32725e49e265186ba8e8e8aa344891a69226a2a4e44d27c0b2428d9a11e95b3469389726bb0289a4eb19ace42c458d1eca4b57551539b896359c52e4ea2d1e9a62489a8b712964a99a988d1468e43374251ae24518a5d926678a3469446694b4697433cdf8992ab392da5af4c48ba92ace33cdf89a968115e4c51e2e5314ace2b19ad444c69a5899297af321))
(br 156
(br 136
(br 152 (k 4 7 0x68ae6a7a575f2be9b2eaaea9ad2a86b5) (k 8 15 0xb389ca4cd4ac4fd732112b4689f8cf2f5bd474b52b4daa3752bea1aa2166b934499429294ad2f25697bfc94aa697c4ceb5512951d2d4bd134ad364b6a25f4a79d686b512d27e6ba5a57cbd21acb022fa2ecbc2d49d94af321a78a5ca52d486c61565c96a579d57d172579759a25eab0f645b0a4d98eaf2d44dace26c506bef34f35cff28f1397a7ea18a5d3d2f57d4d4fe2e1ae7fa272fada564ad474fea216b1328cb15b65335))
(br 154
(br 111 (k 5 10 0x4399f1349ccd2568d1513451a5d08d89a5693ca4669226915b51d29b0ae2c9) (br 151 (k 4 6 0x1030b33465aa32b67b29b47) (k 6 15 0x15eb124e7532413631952b129e76a1a0689959928d3c4d599387594824451184a12c6e29fb0315274bcc9529648619771549d1aa3)))
(br 88 (k 6 11 0x4b427ccf2ecea5b4be91aa957e2a5ac1c4560e5d2524ee0f251753a8935a92922caf1532d8a9594a64aa322a9296a678d24951527ccf3446bad6b211b1513eb5b8a9a99) (br 100 (k 7 15 0x2bcbb2ccc4a62243892aae250d2722a9b4561529129226435509b53d212a67695aa6bd89b53dfe2a62e5b49960652c4c549da26bda4e4eeb250e2e485172649dc4a532509f2a55e8194e5d893a272929d476f932c5) (br 148 (k 6 13 0xa330dfea3ad45a9735516b153142e6aa8a8188e242ae58a8d0ea1728d2a48562975251510b4e2688c2509553152f0e2509a3592084695315555253ea6452c92c4caacbec228a4269) (br 58 (k 1 1 0x121) (br 184 (k 4 8 0x15f5b48d8aa8a62a9a99) (k 6 15 0x37ca31555bd4593a269896f92a562db318a88aa5acd44e8e2154526266c54b57f8cd454d18b955515479785a98a3165f274ae9a99))))))))
(br 136
(br 129
(br 152 (k 4 7 0x175594b2a4b4314b4fd69a39b15a6b62c6cb35) (k 6 15 0x2a22a33748d434bd474fd7359186a3a8697db5352562a2b7cdd4390a5e9ad3c37d5f51e56a5a7ea19519a93f97864cdd2f90a4acd24292a562a32b28d37a3a6ad70c99ba6a97a8f13))
(br 144
(br 137 (k 3 6 0x2af5552d37324d7) (br 107 (k 4 7 0x146bb314a8cfd4d129a7cbd0b) (br 102 (k 5 9 0x4fc5a98a928ca9d52abb27e274b12d5a549495a8cacc9) (br 97 (k 4 9 0x60c7d1c89e53adabb28662acea8cacc9) (br 92 (k 7 15 0x5c55520d2b085dd485e14ea18f2b2ed0a1d54d5a9754b54d62d3c5666e97a7f9f15f42e9e62e549ba5e5458d60d0b95e2c565255d656b8aaaaee04b89715d90b61e577712f42d59aab0a5d5854292d4bd8b6d28695a465666e2eb595567f63) (k 4 7 0x175162952d48d252c55e551))))))
(br 150 (br 98 (k 5 12 0x154695652a5c8b2d65124e875489c45798e7b13edf0c7559225396699) (k 8 15 0x87bbb2239a527128c39a96991ae8f14766a6eb38b9334c77faee6256958497d5455a78b160d4b9895524627430bb3a92b4a92b346aac2861a64690b4b10a35c8a363976750d7b285a2bcb331ceac2aea65155376d0209635525450d6b85494ea2283a90258932cd6a438b5244d6415689a4a9b1fc713a86ab9b28a5a2725254bb510aca6292a7cab5c8b52459a5899e24ab9639ae27e67b353135d7644d670b0a1b36ae51857972cd638cd64e7e2a29151c9f4ae962c4a352ca7cbd76334ff44dbf35)) (k 5 7 0x24694d652f24acd12697aa6ff16354e16928c9344b52e66b31))))
(br 111
(br 100 (k 6 11 0x26b23263294945193e60d295d98a28c9f5e93f4ac929429f57c9c257594c67f4513551549c0b22b88a72be624c5134965315066c8d525ea2703246a6a16315134565321) (k 8 15 0x49d2d27e93a2b310a391a5e142a8d34d15864e819354be928a8af4be428d312a89132e571ce8b91a9813452d1762b98aafd44ba625d90d6d2928bbb085c9fe6697525a4a042a4a3919599aa5e1474d6b2a5a5f2748892a4ea324e8759c59d2d2f246b8a5697c857214727262689314a94553d3149e4251c8c4c5766892295cbd5e161a895998cb498c5451a9697c9dfe26ab8a4298a0c4b262592e29189af49890b19b4715f2b0c57f93657a7c6290a91ac915be891a0d2f17b4727c75b282d6b2a5a5f2740e9a990af644acae449bfcf22ed0e5192b2574f24c51926ffb3a5e2c36328c752b2bb0c5acd1d55146a1966a38bd5dd2caacbe4e2b297c9cb08c2a898a1c58eff189a89a2b99683c9635c5552ed0e83a4b591377fa57678a83a98aa68ba5550a3158d5c73ab92fec6aab27909150835e99e5cd562729))
(br 131 (k 7 14 0x4ad3b4dc6b94628cc5619593155e35caf5dca4a1a8a958d7858534c52f5aea2dbe5e4fc4bd764acc99fb0c4296ab916354e7e97b5e53212a218630e2aaaa4a22aa2b1316b22e45b5624492a344cf2eea25cd650b316ca2474929619552b698b595957a0af9da2ea7a6ea1a8f631aea3cfc53d59389ae1c55e5c8babb94cb4a6ac653646a4a2a3164a496a235e4303) (br 151 (br 144 (k 5 12 0x61a769399a57dbd924fc794b5295d9aea31ae5bd928f0686b2a35dae379) (k 8 15 0x14d4d4c9574679767961c9291f491549d0949a37b146b3a393548851acd9205e3fa8d761324a962c926a9135c61ca151aecf21e4bbd58b31ec9b66c59b36a3146d729f7f554bb57824a5238932b10ef913453b271599385a959a2c9d55535329282ee4e48d844ca8424b612659993ac493ab331a485dd945dad4c59486ba65314a50b3f091204671766ba8c585716b92299ac85dd656551e6a24e62b5d7151cbb346532d)) (br 166 (k 5 9 0x98c942d545ac947c1a96324a1d2c5457a9a993592ba4cac64b272e2aa9622ecba4999242e4b21) (br 76 (k 6 12 0x1610ea64ca4b296b315141d48327cc7346532d40cac959588c8d65425f4578af8aaea66d2b5565a81d66c2b48a3a2f5f2b32742e62127a3aa691a0759a8a5325) (br 66 (k 4 7 0x24e9faa24ed5590c9441a7e92ca48d) (k 7 15 0x2aa4a96b2951426c89c4945b0d244ed7a312b0d96a2a49853459d586529acb448c93b8abeac99227c4fb26763245d94c849ac0c908b1163510bb5897250cc6ca1fcaf12d4de8e85a2e8fac8b1564a15a4aca576121693cc493a63454fd0328662a16a9c85925457755c5793a57db91d4bda8c9c9dcfe6a18e9fd7d0b3165242cc951d17192a31593364f354a4f725))))))))))
(br 129
(br 138
(k 6 13 0x26a9da4a1665d8db44d2244d42226a346cd558cd4244a12c66b479c9372726acd53b48c5147f566bf25a091b49662c928a5059a5065a95a629da46d11bea89528389598b259da4721)
(br 98
(br 144 (br 168 (k 5 15 0x2be55ae4495a4899ba5a33c496256922686a4c44bd5345165693c753b) (k 3 5 0x2ce3a61cbd3b)) (br 100 (k 4 9 0x264d51222ece2c0ae25099e58ce511) (br 84 (k 0 0 0x0) (br 88 (k 4 12 0x1133faae45a659a4892e9c8995ac44d5) (k 7 15 0x83e45790ea4ca45811326a9b7510474fea731c3faad9a9c93a35c9f5a86da149d0dacd12e4990ab55c8cd2e4b5275020b5898ba979b6b9448524b99a86d31d695243fa66a2cd1b73919ab7ad5424d54d275814b451e26979b73919a6d906499ae4b8cd2754e619665d89557d452311)))))
(br 103 (br 154 (k 5 11 0x958b19cae49792a18e40ae59a3556311054d94892c57951d9a4ea72185392768ac9) (br 84 (k 6 10 0x2a298ae44b5234bd0e354f24e54789962d108b6fa0e9cb248da86898bb97a765550750481236a1976bd2c6a321) (br 70 (k 4 7 0x5ca5e6496339274a896321) (br 161 (br 49 (k 5 9 0x9d2d64297962b92b68716a5e99258c4c88a829091264962cd) (br 42 (k 4 4 0x4e4a8c844e956d113ac9) (k 7 15 0x131515132a2add655353498adeb2aa31d113b7cbd471116696aa2a724e5624bda2162cd6484eea2e4ae56956539909c49093a6698e1fcd6163513996a242589927135576173515583cb5aca4fea25aedea6aa6a096f97a8e4e4b125ed1324b7c84e21d2a22d6de0f6a99feb61c4853557655a8e2b25e5d4b55163a9d868c753ba887fa392d49531ad8e449976335454b6ca344b14fea24c6b63368e47))) (k 6 14 0x4ad394845059a44e5a132851e4d527672988a4c44bd909392648f35562274c7355a21aab94c539344aa2fab8aca28ab2a0ae481354bd3446aac4c751))))) (k 8 15 0xa2abb410b92cd465496b39173310cd224d75c9865996b1105cce5312f4d13c89ca6335295223456a324d12d53a324bd5491b156afc450716a996684454698a42c32cca90afd95254d62290b34bd3449697a68952d5a8ac4171a3b34a951ab2389aa27e96ab692a8d1b9889693b6d5c54d2b343234bc93ab4b0296cd426d9a96d96221d5715356710a6aa225591bb884eb2511a6d1e729098326b71092acb595c94260d4d5893aba9835c59b112a48d98550d5588a4b214c6a2bb))))
(br 111
(br 144 (br 138 (k 5 11 0x1314deeac489292a72c90af6497b410c989a4f2913f49e52d1) (br 148 (k 7 12 0x4ad1d1392057293a262a4b98ead45ea226499468a4e8e9765e992752e2958d12e4818ee5422d42548c38ff2b5c4c92a6a1a7f395c8c94e64e11a5c95339273710a99ca22a6b26262143d2d45c95ea93263ac512f535395c8d15a9022e513888aea15614e4b55486d574812a59355) (k 8 15 0x5045c5728999b1112e4fa231d10e5eaa417a989571d54d4154875205412ad72474cb88aec3155268a4c136b90bd54a231d6299666a9c54972889a22229b1fca0aa71a23a9b1c4899fc8d3a891c74cd26f4f27296c4d12059abe474f27345247133348d8a25e972889931d6285eafa66d04a09d48d534a1a82a4a6268c745ca2666a3b11a89414745cc44a09135463a9caa6f2cf08e97628d8e4f97b51262a49e4a0a233f0c531d315297b2d5c9312ed8d22217b515c8f2349132b223715092b6349894aa0c74acabb556892b224c52f43272ba1a4ea4a9698c743497a899518ed05520cd49682a2a628b28aa4a63752627926244cfd930b))) (br 136 (k 7 15 0x252ff53d315743feb351137b196395992cd2b6a7ab2539767f94f345593fe8e4bc4e8995ac4c5aa6aff948628c597d1d135463a53ccf58ca53fccd95a63392a2132409425cb1491b3d9a33e2698c6c29e165b8b52cc31d9aa544d8a314b717641a7ea98c72d4a3318bb409664fa6c5450ea599b2b246a599a51c1d722bc44ca36383ab14da40ae51219a98a270b4a5a32d) (br 104 (k 7 13 0x49c24daa1a8ca9a8935ace42e4a92f4b544cb44d4b59caa24be7e96a7449d3151854e62a2a829f244c92521666396e5ad3e6b39898504794890234cd45b95e9966c5495a46226b52a4cd2745aca64e3352744c95cc452e4e89ca65a44ccd8ac2c8e8579e51d4e545ac93946d2d9793132494a6ea9a624a65e2d62b392824d69e9ba5e9ccb48ec6e26cf) (br 100 (k 7 14 0x25e66c8d2b23a89863b3d9b1b216a299b2724e6685e9ab133fc8d94e57b36831524624683d053f51d254ae2aa5945584cd93d641531b67a1693846d9e5dd946d2468a2f4b73fcaf21ca7927b9a8c5b95e48b35138acc4939765055b678ff475314fd1b49d2fa391351cff4c62b3905551d5d2dac0a74494e2ae9e67227292c4d274c62b29) (br 148 (k 7 15 0x25e93ad4d4941a7b0a3553697a0f2d11a31c61276a2a0ce452ed25a9615055124cafb39469788151caca27514c64e4c541ae840a7d5517257aed479686ad44711aaaad0672a92a24ea7e4b6829c88123a57d455298a2a990a349d6a5652f28d13176a3a574b14689d455224ac728cb53546a91aa99ca2aa1) (k 6 11 0xcf27e85cad4f12f6a99ebb11b95a9c4b51d3548d2e33525e66d1c4194f59a0f5b6294728f6f11a55d457625e98d6d5119a97d1d9f39))))))
(br 102
(br 144
(br 138 (k 6 10 0x196b0a4a14b2756e65cee7283ac44e54958a0e750ba4e92742e4a16d9da6e548fea32769ba56b79ca0ec9) (br 168 (br 136 (k 6 15 0x9b92385194b12542dc4acbb2eafa85244a0abeb89d4b1c285d5f51d2c74a615a55aae4aca272501497445c2a4a4ada549) (k 5 8 0x17258afa54d04bedc4a0a92689d41755217572688eb1d)) (k 6 11 0x11d09b41d731111eb111ec923683aa4a7a7e50d2d52d3f8390a1bc5f2ae7f41d6e3264a1764eac571475962dc2cb1b595e44e8b59fae492a969fb26230b)))
(br 138 (k 7 13 0x46c4cc944eeb28bce42a6c24786f23ceecb15e5493b44c53e769fcd54652498a83395b9272dc639762dd5e9fd0493a165bcc429cb1af92b5bce64a51c4dd52af9455ba6b4149c5496e939b19aa57312be5ba4e9a913498d8a34ad3f152af46e0ec90b1a27394c56a4e896ce4351d4914c902504a94c49aa36988ea25844d468d997352cce49ccad62d1) (br 147 (k 5 10 0x26ab10b2d1d234d51758a17312769cab29898321d175da16c9055e6b39196a2958eab2a16d1) (br 156 (br 141 (k 6 15 0xc71a436a642d4c72958aa893a3152218ec5274a74c85d98a63a6d2b5cc449a89adb58144e22b12a53114526d9e44d45a3b24d1) (k 5 10 0x156b8d1cc2b6b5133c31e8e678c5a8a64314bb63ae4a924aa8cc420e8ed1)) (k 8 15 0x16e92996b11771b1732451d4c692257514757526e97d25314c8c72a64bc8f3199e8b98e9b16757ea2a3cad721a45d9e42ae9731d1b6291b2bd4326d9e28ec728d4b85a645b98a1d51733cf2348c524559494b54cac448a962d4915d96e51947244a3cad0b2ed8e6dae65a2c46958a4ae16a1a6463ae498c6e7f1109b2ca92933412bac6a8b311371128636dbd9e16e2ee8aaed04b1d268ec914aaa8ea958c7222a1a0f3f85a8ad1)))))
(br 99 (br 138 (k 7 13 0x14789947391524fd37177312a5464c54926295ce56e17a33d675f42d270aab792861244a92edaa44d4949c8bcc636c91922dc5496ec95067210b5bb2444d374fd93419299721042ce42af3149eea96b545b956b793ecb46e26354cb4383e92289275464e56132e42d1) (br 141 (k 5 8 0x15b1119094728ec356e26cf0a8a8e67c4e22548b92a642c5) (k 8 15 0x5a952d1524c91392d513290c19b73932e529d1252dd92252a35caec16f395cb145c9521528f1bd3f064a3c7fab8d1a6adc4ae9ab8a825e8b764c9468b2ca0a969294395a7e89c46160e23dc45392a2b732c52aa58a2a4d11529529b5517a54ad45cb1430b4342aaa62d84274a91fcbb4296a62ce4648851e4b55c8952d53f61862d3d2318b3752e271132e523242e66e94a7e4a6564ad3f859394de264a57957d0b689931167c84544b9949229889d68888c2cbd10b546225e952cf0b75c95265ca6432d))) (k 8 14 0x13941c49d3f22d616aa4a245968d8bfb549395e8f04fd85aa61a8c92adc35c8b556c2cb27f07948a35ec646daa88cbaccfcac8fb4b13b6aae28bcc51b9cac41ab31b49315491244c89a62b1226d59c895b55074e652d109ca4b3b206b21633bb8a464e50794c846a94aa09412c4da15296d6c54d44a8a5b494e4b9988244812e6dabbb5ca8a731d2b6b2cc6224c498aa49d5156533d9250ccb28a98a9a8896f59e3b512228eb16420b24fd2d22d52d519e518f31b186b732d3915954a622c64fd46d730e0e27e3799ed7658b1946a5b5cc39ca4a50ca49184fdaf072dd271aecb94c844c53f53d214a64e3553946d072dd4527283d3d362dd86678b757b262abb))))))
(br 136
(br 129
(br 98
(br 137
(br 158 (k 6 13 0xc12c4a511a5a93a6b96d47542389814494a484a558ce42c4d76693a335825a9719ca6425f514e5825aa5b592725a9aed9) (br 77 (k 5 10 0x4cad49d334b13246f98e4c99b5124a97dbc92b6547) (br 185 (k 3 6 0x11748547157334952f) (k 7 15 0x1655b5511624c9934d4746acd49ca6a4d6aa4d64a2a2a6aa6adcb445d2d4857216d551d4d4d5c293351d7f14d9ba6aa1e1776891354b686324d9b69474d55f2a34325f251355c92d8d9ab5b4494c2657996a6aac88bcb537595751ab3509155e86a5a6b2544e5ca8a869c99eb7a8e8b939545215bcd54bd558eaca4cd174869a56c5c9ab1d29b6316f67aa3554e65a3646f1ec893566b4f))))
(br 142 (k 7 14 0xa537ca110a9c9bf1b091a4ab3610f64e50aab3541a5568da7271122a48d2811214296a2ec52b1cd536d22891264bc9f2bcb3559aa156af63b042049f5a8a727dbe52966608b519a8b25cc1558cd63a6457b244b4819790a4e56a2e8814b459176c7668cd304c76d8a492fa1a5a9ad449695e6095195cce42b9) (br 107 (k 6 11 0x12548d3316a5d99a5893349535a989fa8725b7a045798230466abcf6304bbab8af33961a1cdc9ba86aaa6a9684ca5a53a4caf668af9329f30db658ae45a92e5d895578af679359fc6c5d94ad5) (br 102 (br 93 (k 5 10 0x2e49d0ab244c7ac9022bd7217246aadb271097aacb529d256c9425ca145593a2490246972c1) (k 7 15 0x46c264855398e911566f93f37c8b24ce66393633d3f618c12e55e2e5690af9bafa63ac25cd67024feee13f3faacc32bc9f95ea713a63a365cb3ec62059f30cd9a7cac0cf4f58d564d9be5dc9b123635389106d285564999d862ad8f47)) (k 7 15 0xbbb5624ab213133d25455ac49b9563f25c96a4aa48a1a93515bd335b452cb4a8cd6424ad554e52d1519aaca96d3c96a6b6d978c131c9d6d86ca6b21b18df58ae42e69e2cd5e29a9aa456a2ca96cbd3d5d8c929ed92d4bbca8af2d4bb10a5796a5d2422e9b667267162bcb5242bbc0895c846b2c4dbbb92f4f41be9ed919258abeda24497a42671641c48ba15024892f5caec58abeb2c3)))))
(br 77
(br 138 (br 152 (k 5 12 0x19b156931f517055abc9f37d6f9ba8e95a2f6d2b22ecf29c8a9cd59268e2499) (br 142 (k 4 7 0x2bd8e30d5652dab2b14b95aaa9ec6c5b69f23) (br 107 (k 4 8 0x2b4a730cb52bc8daec57a36c91355a992d5) (br 87 (k 3 4 0x3249918e5dd3d59) (k 6 15 0x4ad25b493548d21505256c8bba489ba8e91a576d648b6b6569282c9c0932bbb345d93f61d6455992638c75d8488964995a8f1bd3f61d3c9f))))) (br 108 (k 7 15 0x495551769592233ec794e1f5bf2b26b2f486dacd0539769fcac3791f2148d9b631355c8a3ae65e9fa5613eb94f49991d3cbaaa2a7aee11f51b189ecbd4d4ad1bb6a6ac3064d565e15a4a99263d45399ba7a57cdf28e49a872f9a8834e4c9909553264b1323646e7eb7881afa9e5bcde4951e4fb5caaa9aae93f19abecf4a5a374d496862873f4bd4f18f3d13f55ae365126a1d1e6b31) (k 8 15 0x172cd25c66a74df2d4c196d50e9a335564cabe0ea9a932cd324952ccc31724eb56a2b119a2c52f3a92f0fc7fc189f4fd1ba691baf88e95e669ae75159978de3fa7e4fa1c554e25195a6adc490a5eacd7c4ed36a250d5f30697ab2356e2566bea6d46de0cd566a2b90b95a6a2a48924ea045a93a890b96690a6a93ac9b2aec63a6e4099a44ccd4e856b0c5aa264eb542ecd73ca56acb35622b429672a49129d68858b34d131d333d)))
(br 154
(br 70
(k 7 15 0x8a925a10e661a749123b5118e6b9aa5dce46b976a8a72b122430ca72c4ad318cd44cd74c4ea0ce6ac555143866a73475469a8bb24a395b488c0ccd9a15e4e94f332ecb121caba8863957332ee42b9044ae495274a55594e519ae569920ee3fb34a5224ad2e58e12f558decd35ca32b57622e2b1b586d9)
(br 63
(br 142 (k 6 10 0x1392a3491aa639e429cf22ca92810bb48a2a539868909ca5ab5484cd678cd4857653ae490a2ab099a639aac9) (k 8 15 0x52d2b4dd474fc4892b438a12e55ea3891485864b52b0a2bc942a4cf521b188bdeda715e5d594489cc95d8f3e30d91174731375f62a2e65696a4363ca899dc4afa5f2b5fc9e95a47d8f162a6639e458e5690a4a8bb64b92a663972c9c0b346a9865c916246364553d57a5a15ecd2f2a8c853d36ec62c69fd7c8da669fb3d17cf8d92e51b4b49b91e3395b63ca95f4ad0745d3f4cf164553d1b69ed8f02d705ccfd2f5d54b6c8a5b66b65d4a1b668e4fd2b293178a86198ed9205892867b3125eaf95fa8ab63349f274d530cc7a392f5454b56c30c9731e3698d1c594afa1a5eadc5d9e18e61b667a35d3919b4731e6713))
(br 56
(br 108 (k 6 11 0xa1a2e98979156dab1ae458d5647895245766399b51b342ccab5c9625a99a648ab63c4c5193e56b5c8b9264ff36c3) (br 100 (k 5 6 0x1766788b58b34245728d98f390d79b98ea99ab15) (br 92 (k 6 15 0x297755aaf24893a97b3ccd4b52125e6793b5113e334c767d1c356a296a42b11764e962274b53352167895d3d1d44d5733) (k 6 9 0x1151318aac449a2a6a93a23cd55e589588a5489e4679866baa644d8e35d63392263494a1aacf242b19aebb4552289))))
(br 89
(k 0 0 0x0)
(br 35
(br 49 (k 6 10 0x1627917637d624ed24899af391ae6197658a246395a61b245dd3131d9a6ba2661b6429d6a6395f45d2f4fdb219abb2ba9cb66b625e9fb64bb29ea21034f5dd0714f2f4fe662eca33368eb9) (k 7 15 0x455510d558d25391865d8d744d628922a2c5974994e5d99e26ea99aa8da2f152eccf246b62269d54cd5998c3a3b242b4b50b34f4c59a6ba2661b64544b531d9e25f516c97613990a5b4f35c6b9714e69ebba5f13999513368eb9))
(br 28 (br 49 (k 7 15 0x5442a37199c843995a5d90e28c8f2acc754e9e23f1628cc729eee2acc736cbbb1b3451d3d2c4cfa7aee33d3fb1b0c90a7a6d8a346d5366b5c57d2f99a8e0fab5334df67a7a31cc32d46fae5b3131865d8bb638bb6a9922d5215cc744889f1cdb331) (k 7 13 0x272668cd2c5ae4e6268eccc4e99a588cd2264a99a9d2c6664b539cbb3cbaad29c93f35e66d90cd4e94f27d396c963471866ba628e84ab24d966c542c4db5c9866b86c96255ae62644c2e495c2d3d9a324d58ed44a8a3a5a9316c9133d)) (br 21 (k 7 14 0x51ca3b3c2e6eacfa26a5ad29c8afe6d8550e8ed91b21b258a56b9a78c7899ae8ecccb1a3a364bb3394f58d13c28b8ae539969ab51292408f24891b19d9b45cd56491d9c852d9aad30c916cc546a8a7a62cd44cd730db250cf45a93a30cf2348c335d139c86a9e46a9bf494e5622ecc3648c70a35d94f5156c328bbafb36a9aee35e0e97a7f335c898ac6cd2e45a962439166f9466498f13146d730db263) (br 14 (k 8 14 0x2b69ea2a31cb544ed244d62891335a551669335a92349236a99ab391515a5219b94727ec24e636a98cf51cbb6391d54cd7999aac91a9165614c59a488c7899ae61b642c576544b1678cd2e3516c8b136eb6364899d4419263db3cab99ae46392b99acaada8e1bf7721c5f1cc5c917a4a5664d3d9a14e63976cdb18cd2ecc73246cae662354bb31ccd19e5d94eb93263a09f5a962cf28cdb172ab1172ac7367a7a6cb1e260d95ca8c8b3346cad451aedae23c5aab47b45c6c9466727f9b0c7a88be66cb58663) (br 7 (k 8 13 0x2ad633311399a74b4a7235d1399b6444d3a236a330c8b6c8259d55f24cc333d63470d530cd7267210ab5ccb69eb185c943411026589a3b510d23c92228cd56491d9c8916cc540e6cd44cd730db2545433d18e3351330cf24c49d334ab31cc3a48c39c8790a366a6261d246b98739588ad354df64839ac6cd44cd730db20ce969134ea7f3309cccd2ba78a78ea275114e588df46d9e44ebf4719b5b08f37e2698b657263) (br 49 (br 92 (k 7 15 0x19ab531c5d9be2eca75198f510b5679775b0cd5a8bb4dd53bd98f472ea27cad2ecc951d2d4ad5ba794f57d478e8df31ca32ada757ca7ddd2f51e2619dae9fccc66975485ae45c9babe8f1872f37e262b5474ae62d9) (k 6 12 0x66a2628c9d619e41e4695aaea4eaa34918630e266bce415acf31cc38e9ae33cc389a244794689a626f87966ac46a95a6397661b2458d31668a3324c7899534dcc92edae19d86d9)) (k 8 15 0x5d4cd14d57d63470cd4e962224a12c49d22ccda3b3c418daafa86b4a725ed4357d2b4be8ed909cc84c951d2d4ad726a5b9365695259a15ab923d53355ae324d3ce4669926bd7d2f18f4789a3b330335264e70b2f267211aed51723ca732da794b36d21b182ad69afa8ecf18e55986d930a49a5ab1898a1354cd3263b5119263986153a7ac6c93659a4dd1b355ae334c98e8a9b254936663150cd2d49893ec715abb30db250915274b5546933d)))))))))))
(br 70
(br 161
(k 6 11 0xaec1334acb229792590aed3d1215da2466a269d2a2a69594c64a5292ab113a21525254a566a9c4c551b288524531a6866a27659e853b353144d2a59c5f5291335eaad9)
(br 175
(br 142 (k 4 7 0x4cd3956d470c71e5764ccf4892669ca3715) (k 6 15 0x1152ccb1274bb31c6397657b52cf93d4fd2fc5b024aeee31c55a6e63aec9151eb215e63cad17486c62ee4acd2a290a92aaa4ab92568b8bb5664ad704ed355d5666697a8e9e9b313))
(br 189
(k 7 12 0x9d12ab15bc5be9ad956d652266b8d744db2254a559692ac9ab3d4755517653c7f5fd6f61843aeb491a479364c9668c98ec546c8af28cb32de979be63176579665111d979be871b299c19554945fd6f618bb6b99b15356e22aa8ad3d5958d1d5588ed95754969b51)
(br 196
(k 6 9 0x4e99aaccf457539c1ae3471624e58248592aec544ae7a90a2aaab644f52f29339c19554552535772334b9474ea363832ef8556433ee4d54394f485631731d44ee351)
(br 203
(k 7 12 0x1924c4d79cc543362b212425662aa3d548ac7418652a847935cd5304d19c853d76959aecd2e37d59db33d09ba8f1549555356e22661fd3d7f1fc63a66af37caaa4a89a3b2f357062648911b61a268ece43357653962b93655751)
(br 210
(br 168 (k 6 15 0x53c7f46d7f5bcdf4bc4f5ae89a3a754948ab968ea6425f8556706872ea4aaca44eaa8aa3a928b7d3d1d44f96ab0648f36d5262aae949aa91d44e4b71185496b2b1a268ed34d5) (k 6 12 0xa72744aac5650b16693a31e72408f2688bb27582594c1accf42ca626882ad9a61b469aaa895a5eb3cf55551d39aeb64558b8872c12c4c94e4d9d88c13248b15))
(br 217
(br 168 (k 7 15 0x5d99c3b5bc4ba4c47a5e6f98cd527a8aaaa9293db78894e70aac9aa2d1474bf0ab7ab26a8fc5cab26c9444e9628a9b29914f4bf068708ea8cc74862a4fd3daa91d44e4a6adc4619724552566a264ce3aab) (k 6 14 0x1bf154f45db64284c98a8509926cc570a529aaaadc46c89bc5585294d5b8e9caa8cd47531665398a9b23467a263154f74e752368991d99a629baac4de2a98a5e5667a870cd4c62a3467b17))
(br 224 (k 7 14 0x49533139c18d5366e2a6d64aa9aa8ad8c4aacaaaa4b1312f5d9474e62b1d0ab21da745d0aa6a3a3652a27abab654a1b29ca933d476ca2424eaec83a56b8b66aa6a8b13049890e8bb244cd426a96260d6479183390abb79be4fb646ff343c9b29c9f498d762b6d) (br 231 (k 7 14 0x4f453666a389c9d67a8edd46496219b4d6ca544c5396ca8e4ea3a32298b6481344a19ea942c692608c1b04a4b5291348c13c88db04c79c8c12b5b25251d5753164c544e62a4555da3d545cb546690a4aa3a4e53daa9398aa4a554b1c551d4c897e0d0e4749fa6f1523b55495562729ea93151594862b8505c9aed94569e8ed54aca3b25b897512366a54acc969a2e5ab51) (br 168 (br 166 (k 4 5 0x30a8512366a5489a3b652b325) (br 85 (br 75 (k 3 5 0x15953d1d44caf) (k 6 15 0x5bd4744d3f58d4f23ab1a267f27ea78acaca3a8991da7f0ca49b24e49fcdebc929abb929eb1a3a89dcc8a9aab2a4a5ccdd552664756344cc787)) (k 6 12 0x2e51d22acd35c8ea72899fc5bd4f4bd862f94f3657f5bdae8998c4762a4e9b299097e146f99d59c19aa8727ac29635649fa7acd35cb1c6c9cc75218a8bb226d94f515aa95947513928b9275ab71))) (br 35 (k 6 13 0xa3ab61d67b754743355935d134c55d6c9629519a19a9893ad92e539c0b1b65162524ab608c1274b19c8c12b5b24dcc7275931514e5dd54d5) (k 7 15 0x2c4508e24098258924488e240939589a25922a4e9a458982689e4a690e8bb245894f592e45d67a9ca625fcdfa692b4c53956599636ca30e2a534abaab64272899d4a4cf6ea8e8d94a981636ca51eaa6a863d3cab17c66a3c9f37e2a632b69993a5d4659e890dd53d3a8d93352a8e8aca92cd636ca2b6d951eaa2c4a14e46698e56b64c98a9aa7f))))))))))))
(br 63
(br 168 (k 7 13 0x2ff3759d471231ccaf4aaeab2a2a5352d25ba525b1525b65b1b345d9726d99a2feb7aeca32bc95b66da454d51726ca9b6dc0b5c264910e6a1668c333cbb6b92d0da3290aa9885b292b2ec95721766fae4c76ad6413e4aabc8b25c50b34df678ab30e2a3254e4e45c9923f50ca75dc7459d6f57d4767a7a2e4ad6c8b9d746b93f252556313) (br 182 (k 6 12 0x12f56ca751c3accc6aac42ee5a4285ccb58d66d953d2caa6aaa8db646c9652959a5ca74256489ccba94a8ae448a97497d959a4dd1551d174adae4846390b654f5158e8d989d7cc3) (br 189 (k 6 12 0x22b2b51d1750cb1aea96d64af0f257a5a36ec6d704aebe932ad9ea38cf9e8af25f435da2b1d1aa6899a639b225f5f67c4cc3) (br 196 (k 6 11 0x5a65a92aba344c9276caadb3c98ab33d25ab193b47364ac921495ae5955b51d3d27b158e89eb3d47366275f) (br 203 (k 6 9 0xb1cc490a5651e62d7266a3aca33d2f4de5a55e7b1312157ac7592c6a5a6633ca751cbb9688d95ecf29cbb9c93d4ce431d24258cafac9636b93956d3d51d33237158e897cf56549490c76275f) (k 8 15 0x4ad3766d8cacabc9f8ce578cd2bc43ad6bb36ec6d727a4e4b1d754d4b6ca5752d3672a5ce4b312c6a5a6629697b3ca72ee5a59d7f41d479c93d90c7459d6f4bd476799b999579e955495b3132dea3aaa928af2ec6734483245470ab31cb995a8e9ba2f63668b93548313790a57636b93956d472733d4843995f33256a0a7299a37158e85899a4eccd5b51c4cab33d24ad989d7c9792f4fd8f25e8eab36727271b2955495b24fd1759d2f9e898d8d13a398f51d4b9993351c959154f576a3ac6cd2726aa6e4192bb1b5c92a72909254e6669e91b8ac7499a8e5667a46db313afecc8ba564cc9ccf54d4b5259896551ccdcccb5cf6262629bd8c674bcaf2673fac86799a5dd8caf46d212672d8e92b2c6a39475cd6457906b1b5cb7a8e496662ee7a4ad394cd1b8ac745366697a6ea38995667a6cc4ebfa5))))))
(br 56 (br 175 (k 6 8 0x34468b65215546ca733d4944f64246e731d2664f626b18cd3263a5553d45565a792524b15ac9ab51) (br 182 (k 5 10 0x13d27a8ea72c6a5b651b3553546c84993ab9324d9aa89ea551d486ea123594e4c98a9ab51) (br 189 (k 6 10 0x6952d5f489cf4acd94d51b3554945d9214e59f1d1132cb594764a4a896d3d136051daa94f1771d566ea2ecc7275aa156cd35e2b51) (br 196 (k 5 9 0x2ab394b49ec84d91b244a2a4e8793652a664b2b8a4351) (k 8 15 0x14d176b2899618ec94a693a6ca7a950ccd651d9291db0d944c8ba2de96d3c6cc4d635cb028ed541e59aaca3a6bc546b93a63b5456531a69311772d566cabe898a5a9cd967a2d63a19a4e8bb4f65a9cd954a272cf56d474f4d9aa9314757323b2b4f64a275ab432ca1795a6cb2d3552599955a39399e866cf5b20ea8ec94951594764ab092b651ae89ac6c0a3b5519267a4263c54d5a8ecc90af28ea7296aaa2371d5552db292d5568e302c6b348948539273599e898cf4912e555495b20ea4a8aac0a3b552b28e9af1505daca3b25356a3a513a495594e52124ad99e8d7aa85dce5218e8b12ee5a12535772ab484355764ea2a6cdc43569ec7afe4751e2bdbe97e0ca79ae8e9135dcabd0e4a8a8d99e9559cb3ea397))))) (k 7 14 0x257255542b5b228d624f5aa6496a679211bd6f5fd5f5db5c6499e5d8b525b65555734f0b5be92d5c9222baa6ad54235e4b310c735e662ac6f36d6231db2554b13244f91e46d2eb51565a8e6c767c4c4853d4bd764bd4e2ec5d92b2d4843ca3696ad59f1d12f539566798e5d8a733cc72ec8a2ec50b3c99a755b1565db650a29ccf54c8daecab4a87b264a329c90a3696a3cc75a889a3aad5cd3d4ae4acd)))))))
(br 111
(br 89
(br 152
(k 5 10 0xafa8f2b4bd1352c9ba8f3f4b4266ff2e58296a2a63adc48a2a89a9735)
(br 137
(k 6 12 0x2a69ad549f47467aba365292538356ea626cb7688a7ca5534751f3fd2f9ace45895594a7a4e63e4e5b32105a9b335b185ccd52213ab71c4c554469e9ea5ab6c79feb3a5f359c8c533e3b33)
(br 127
(k 6 9 0x18a659ab5118ab518a5896ec12664e9463556253ce4588c560cb49693d2c4a399848ac53d28e6f15)
(br 142
(k 5 8 0x3149ca5a518cf90ae42e58a5bb04a4a648f99ed1)
(br 92 (br 177 (k 4 6 0x6c93a48ac54b26a5b936a3) (br 182 (k 5 11 0x1294dd2b4855d55d5152c5f54db9947330995198b2d10a5292d2c58b59) (br 187 (k 4 8 0x484ac946a3b1a1474f5dccc62c8c51e9f1f) (br 192 (k 4 5 0x56496ac4a795e4da8c3166694a3f21) (br 197 (k 4 8 0x2369f5108129642484ba58b149fa8e96a6cb7) (br 202 (k 4 9 0x1214b4479aabf4f0a590962c529eb72429b) (k 6 15 0x8d09bc852f28c392529791e6a266a3a6e95cd6be46852c84b16296f4f18a4c87946abc9092d97a7ea3a6c95ab29292f2c4a3555374ad599c9a70bb9a96e3b5755990a5b9f))))))) (k 4 8 0x19e49a6cbb30449a34499b24a93a48b14a3))))))
(br 99
(br 152 (k 6 11 0x51d3746d132569ba3699d7cb8aa67fa8e304cd4f67e4fe9651d2b574a9a6651cfe5a12a66ccca38ac2c858cd26ca38a976b70ce8a9ab35) (br 137 (k 6 13 0x1328b27c9ca3a4fa6c27d8a46a6a10648b649d2968db3d2909f96aaf0b4dae49aa8c41859e169ca3e4eae4a5518c54a4b3aaf0b4dadc62a165c96ec110e5284cb152942d36b5) (br 127 (k 6 14 0x1154d8c665d4c4f6369faa65ba0cb1a9e9ea72c9ae69f9cc4b93e2dd060912650650b341592249d23b5f5f51e5611ad92dc892769ea4a55573313542d564cd6ea3) (br 102 (br 90 (k 4 7 0x872947b23cb712aab22a9b) (br 91 (k 4 6 0xeb0b1fc26d72409329d095a9e8326d32c5) (br 98 (k 4 5 0x8b10ed926c14c7f4dae49288b26d4aa1) (k 7 15 0x21c6b256a38fe4ea169b264ac93615395c2c8d51c46d2146a6a3fa0c4ad06318e69b6c846a6ccb276723650b1068ea9295272a48b29d6889b1069521532ab0b1d2434d649922b3955a843649d4d50b55a8c33ce6254a199946a5)))) (k 7 14 0x4f92f212428313e4c92e13e4bc8506730911e53e41aec5ceb29b031c869e20ce656537671366b2465452d4feb287096d3c6b99d2c4d4b726e9ea31514b479aca96565476312d3c90e41939398990f2a50e65d8d6b99992b486464852d4e51f455471d)))))
(br 104
(br 91 (k 7 12 0x2e4ff1fe989592646695f3927cc999a8e9319a96a4227cc91d52b99ac42e4a59c8a322e968da431f1821e4c1668b9354ab4a65a4a6430b1564863a4da625243a8fe990f24c983392c59a19a58ccd0b0b199c6dff15) (br 87 (br 77 (k 4 7 0x18309f49adf530876313e45c4ca3) (k 7 15 0x1cc831ec8b24ca30d9326665884ece52d3652194a7a2c4952762a44d9e550a3ad8d620ca323e66679260f22a949624cd131ecce33e5a49874a98ac4e8ae359b22ad9e28cc958926391334789d23ca5255064cc6b5191647)) (k 8 14 0x13e9b44cff24c44d361b2791069d4f89b17d2eb9041a63352430b5c9364b5218ea8ccd1133fd3a42a428ab24899fe66b2c4d55f42d9a9894a3351542dfe1333f9164e926ff0ca2c9634aceacd58851b64a7a3b2106728e6ab28cacd5caac227354f92e13f398a53351d99aa7355593951d1d25d9627c8e8ce4f9fd262268ea7d461d44999d1d27e49a7d1328d361724da2a7fa269f0cf4725b1d25a22487558d6679214fd372b85ad42becd5592e4f81959a90aac4852d5ca7e16c1)))
(br 144
(br 92 (br 54 (k 5 10 0x555755752d123aa9539aa5b4f09faaa5a5ce6b6d28c1ec9b4f947133351d) (br 49 (k 6 9 0x214c5176b51834f28ccd44d1d24a6296a2eccfa78608b6399ec9b28e2648ca34cc555829a98b7325e3a9f) (br 44 (k 5 10 0xc53045d96e5190b23479244c14fd3d1d3344fae713) (br 39 (k 6 14 0x29ca30494b595d654f4b5355591e5bb351d44c1574f99aa60d9999834f418858fed951a3a53c8328e269f) (k 7 15 0x153060c956d5552daca9e8ecacaaafa66a6a92cfc566a60a647d3e6612da7ccd0616f4f5552d576462823fa6ad9518cf4cd29c0864ccd23bb93348d0b69d7328c52d66da4cd2320ca38e89b28c911e4c9252c189a7c5da3a2ac835cca7c8ca347453cf651c4d3e3b1768e9592ba9aa4ad93053e45))))) (k 8 15 0xcb334aca30e7230aaca646bda9695a2c1933328d534fd849195328d1636cdc4693651916ab23c284b5304cf398ca5591e95075126c9244835796e608b125ca528d960a36cd5451b252a26737079215925896a2ab6d5646960ca48f4f86299660a7c8324503130b6b64a7951454c14ad2559958b6a27371168f46d92236c54d6721564d96f2b40b342058a6685791a5bcdc99c6c4faad8226667cdd7346d931d))
(br 149 (br 69 (k 7 14 0x14f1228e99a7f93d3fc7fa36cd41d8c3fccd1364399a7f98ec6532369fe4c539822195657931475768f9cc5b9824b54b46c53a633925c9b2dd9a5791567d39a78b77fd4c3993f1ce6252aa64e4d5ac91b52e3b730b72059a8ea6323) (k 8 15 0x16e60a0c733cd648ecf48aa5a4b551456a699a46b152c8fa7e2ae2a2ee5a1ccab262bba986296aa72dcab23a5298357aee6619b1b2acd5274ff4193f91a549e8ff58a9629ca525ccf2668dadc5796e832ac5794abb4a96426cb993641bfd313c94b59d0e9e89b5891b2acd52dc609aa55c745a956cd05aa9e664b96e4d90655bfd2a6322a6a87320d23438b926696a8e9fcc4ff58a7a26d53a59313348d9566ac742d54e4b96e4d90655bfd2a6d0a55b90e538834f8d63987313f532dc4320d3646d292371d5d9dc949326790e58a96474a536455bfc5bb352a81)) (br 154 (br 69 (k 5 8 0x2bd1d3fc669b31b52c7fcfd2d1fe85a628ea269f) (br 64 (k 4 9 0x5cb2265a8d4b4753125b132923c9b295) (br 59 (k 4 9 0x13ec528ccb2dc659925bc4c8acc4cd1931d) (k 8 15 0xa9cdd1f42c6aaa73352c6c8ca299371b0c9989ff3f1b32d26696a969b84894258b14b7355fe1472d495723263a2d49492999aa67fce44ecb6264dd4b44e629f13f298d99e8b73291d83a5a52cff296b925a8ae453d4753109d3fe7296c4d3e590d97f8c98e86798a5b96264ccd2d89a625245da26d91e4b719a89b24b14a98ca496a58992324bb6ca5a2ad3712d6296e6abfc96a4ab90a7937293fe729289b96c4c5c9931d4c53e6d)))) (k 5 10 0x26d7b24696a4ab915d4f55194a724da4a19660ac29e9170b26e5aff0a35d54b4b5614f61731)))))))
(br 108
(br 154
(br 152
(k 6 13 0x8bd8c8aa7a4bd15b489baf2add3541bac6c54d4f4aca0c5e2a67cb3ada8e19b5555e679ff1b9ea5f575744ad26344c78da874b25e31cd166a9631dad16a5895b3d1462e992689637552e2b3f)
(br 127
(k 8 15 0x75b2af6a7ab49fa2ac32d4b113f25d565792246d4b4ccf6c515619aab4a9864b9362acc319d3a26cc35c9394cd4a14aab30cb95193f1fd0b47c456cecfa664b6269eaac559464da948d56b1c4f55a528539474b59d722ad626b9675a9334fd1519d8a9f046ab49d26c9f10e4da8c4b55aa5639ae53895b355e2056a58a2c4593a398fe58a7e5c89ec6d5d55d4b4fc9ca57334555e4cd3f2bd2e4d8af4f87b46d5752d3f15b3945489889aac9f2bcb9cd9334e686716391b25cc75755752d3f45586d1)
(br 137
(k 7 12 0x51d8cc935caf5ec53d3763cb490d442b5715565aa3d2c579174a494d3d4763aa60f72954d47a5ce4272b92b4c9315662cd161aea3b3cc5325294a96325e94ce5476882b5574f1476747d8f33056b352ac9a963ba7235d162a6af95a97a6eaf33cc3688a3b359323f3952d8f1b)
(br 107
(k 7 14 0x25e9726c278fe97a8c8da3c7b25230e2a23d434a55399a164b5514cd3f9784db351528633877810cb6d8da54255468da162551b4fe5e7712a4794633e36a3a7e54e6e85a2c3d866aaa711ed2a97cac50d2f8d95e9fc5c9993351a7e9f)
(br 167
(br 97 (k 4 8 0x59d554bc5dc854b23f3f2a7390f715) (br 102 (k 6 12 0x54d2b50d2f08f3477a289733352d1713396cfc4f5415877a4dd5328c5454e668f8952e48a872586ae22caf4b6da715d993211a24cd7d63aa739) (br 82 (k 4 8 0x25d5d2ec62976af26f4b2433f0aa62cb539) (br 77 (k 4 6 0x24ca354c58a732b4bd0b) (k 7 15 0xb12ecc931c2ee6695a5e1592b4bc8f95064c85152ae47999399588f8be046492a19e649c48f58db463a341ed2f34895b6b1458d715553909e4191a499123caec4ba3e422acaf2ecad58899c8499a7ea5ca50b47d46344b397ae4b68bb96a2ea1a5e4dd1f42c3895b3f12f38cb572872ce31d4658a5e2cf2d4ad2f2051731d7291)))))
(br 102 (br 187 (k 6 11 0x51cdd5b243434ac4dcc74fd2133a8628aa73d336a1d84ab91750d75a5ad2ae9179694747e662ee436d) (br 192 (k 6 15 0x167bdc6c57d1750d678dd8d6922aa3a1757574b3d449ed2caf9434accf57ec6b3a8e8fccc8acfc4fd5f99a168f8b69c576b88415ed6164c84b6a3e5b5856d686beaa739) (br 197 (k 6 11 0x6895b375cd6715acb9a35b4ac1d8ce3264228cf56122a58541ba961abad2257155d569a5aba51c68d6d614ae5a47d659989eac2bb326436d) (br 202 (k 5 8 0xbee151f267434ac8d98f3d5848f9214b515d391f4ad472e890c6c8fdf6f76d) (k 8 15 0x1214e499976bf992958adc6d7d9cabc96a2a908c79cb0c908d19b8d1ad8ad3463e4cd1f9591f56d2b14656acb3766553c294356d2bb098519d4330a5a993211467b6326e8fa5619d43145219e92d5754b46c5d9932123ea3ab73915f33b6a4bc7242ba93f51ec2505619e9574bc51f12b0dd5695741c57664c852d4e4a397133d2f57ccedbbd2ce9ba3e9591b4cd214fe7a51ec228f754b55d52ca5c54afa3e97a8eb8ccd212b6bece6da92eccabad2a59539691f9097d9ca664fd2b47c568f65123e9599d2d26f17b1ea4b0a7ac292bb892d67abe4bc8aa5a99a732b1a285d6cb8abe90cdcadaba9ca4299c7eda2b62f9f))))) (k 5 8 0x11750c95a8f2d1218ba8e8f9ec6728e8ba3e8f23ea3)))))))
(br 144
(br 137
(k 6 11 0xcd4f4a527ac55d452aeb5d1519ea4a94a5aa196d52d43504eb552365195e8b8c1458eed716daa8a56293d1b68650ebb390af4daa2a1a1662a4ac9)
(br 107
(br 79 (k 5 9 0x5bc3169e85871216862e60e47ccc5c9573f1233f992a3) (br 139 (k 4 8 0x2a691ac6bb22aafa9a92a7b3f46d43) (br 69 (k 5 13 0x6746c7b5594e648be578dec52568d9fc9b0b523cc9306670b) (br 59 (k 4 6 0x55aec7f28c94aa655cfd1b) (k 7 15 0x9742c5d8fe57d4c57d4f4bd7633e668d8713055f2b136c4abea892f46caf628810c5513fcfc4a88f256953f8b52acaf6289712abb858ec4b5154a91b54c814d98a4a44994e4b9468146cfe859141eeaab6a2a555514a8fe2aca72bd8a12aab23e164f22a92881628e28596457d075bd2f5d847ad4a728e6650d51147779f8a8ada958d98c1573f1e4b14b94e479368d838ac48f324479d49e9752a6d)))))
(br 102
(br 100 (k 4 5 0x18ea514e9527258c5525) (br 156 (k 5 6 0x29eaea9b8530a2dbc59e972c511a3e96a2358b15) (br 93 (k 6 15 0x4a88d12a409d5564d972588811f4b126c955f53d5a82bd952c67b6d27e99d662a929c4a6831f0a5cd3561545415f6c6ac8529363fcf495b6aba92a144198e2d4ee29e4f4bd1f1fd2aa3) (k 6 11 0x25438a5ac52831506795ec72e467a5f1b3d88d2e4b12d515494e231495274a7294b50735594e5acf52542cac6296331caf5dc5c96257db55d95a2a75))))
(br 97
(br 172 (k 5 6 0x27e3455e63cac5798e8314b45d021a4a54a98ebb) (k 6 15 0x23d4f0cacf52d5747d4a93d5296a4feaa2739359e9e92d0c2ec2ed8d021eca54a966c50ae98f632cd735126e83a2e2a2cf959375463e0beb3a35435444a9c457b169f6d))
(br 92 (br 177 (k 5 12 0x64c47cbf550744959caadf442eab755445998a26d4342eaa42eeb4f2a226d513169f2d29f5d) (br 182 (k 5 9 0x5057fbad3c18a5291b3754e9f550c5a7cb42369f5d) (br 187 (k 6 15 0x605715649ba8227e5f12567acd54aae74506ab952ab8d0ead4aa2b3e157d2ab750bb5552ba7cb4bfaaa95c955d) (br 192 (k 5 10 0x2aa5f074aa9257510b57e9ba959d7d2aa95c955d) (br 197 (k 6 15 0x585915c452ea2d2af6afa164fd0bacd558d176b7e157d29e546ab7514f616a210e4d9d4a562a172d083bfa56aac955d) (br 202 (k 5 10 0xbb4ad8d15e34f2b5069f555f57512b5469f2d143bfa56aac955d) (k 7 15 0x4e4aba964b67e9b2aaaea4aaf171b0939ce8bdb154342d5f2e2b0d46aa55499e5d7b26d5f42cb7d470a3149b42cab9a263d56ea2eca1af6a8d552b96943546bb4f256ac93f2bd672569f96fa0d3eaa2b355baafa53eba5564bb31374fd2b21759aa955ceb1a4cd39c294f12fa7d56eabe83a94ac55450b969374ce4ba9151a78cb8b3a893fbdabf4faa895d3d0b9692b5564b9f))))))) (k 6 15 0x8f5893a4a96a9b16b432941f5824e962455921c515295768d04a974751f41762c8ce3a8be95168fa8d2d49d38852b1c6d22cb33d88d1f582c5))))))
(br 141
(br 139 (k 4 6 0xb6abea1b344fd2f62a86d729aafa8731) (br 104 (k 6 11 0xb6b349ebfd3144d8918e147155366258d9a89d7c4a5414c5694a94a4ad694e56a59e5a3feab4313dc2833db55f1d6ea30ca34c6aa8d) (br 159 (k 3 5 0x669164cd8eff28731) (br 99 (k 6 10 0x1671538fb349ea829ca3e99bfc26f3952e5a9ec4ca1a3f310af33d1f6682b67a8564d3918acd52dfe19d2d50e632b) (k 7 15 0x544c515157cff66dc433dae7fe148f8c8db565454b6d45414b59a2bd2f6b86498381156850855395f4b0ce22d4e6195ecd7f95f2354398a5418b3d669ae9891f35c96bfccd4c52a6d0cf4bd9a156c526cc37f9ae26e62771ae5c8a722dfe81)))))
(br 138
(k 7 15 0x13d4c5394a5370c7669ae61cac55e72a5c5c28c63a355e54d614dc8145c4191e5d94656b1c63b459a2c699cad176b899b1dff5f2cc31d4b19a6bdee567fa0e9194f35cff20e7fd7e7e35cffc4858d5e618ad5daf6a58c363cacff41eda9b12a26495a54810995595ec76693f2bcb361894cad176b9fec50ab9f89b959a2638d131d0e4dd5315a6295651b1cd166854e62c77f9af0b)
(br 153
(br 104 (k 5 13 0x334969c455614a51727f99a89a82948cd44e5b0b031dfe95334b929556479262b52e4f9468d) (br 89 (k 4 6 0x172a794a89c2c5ca26c5) (br 99 (k 6 11 0x1674fd2512ab89439e8a1a565abaa4a71294a58ad669724c55319a5ccadfe89c2c1475dba8cd44d2a2e4989735db294d4e54a334af44c56956a59ea3423eab2ecaf66895a7aab304af54dfe5ca26c5) (br 79 (k 5 15 0x47d2d05658a649cc972ed2a53d31a59632b0c57fcf49fa632525a92d9c46a175d2968391f53) (k 6 11 0x9ea54528bb2ad2a8d20f7b06746d7c668a72ec2ace260abd2ac50675599e334a54c4b95dc2c7fd0c3fd566b99e838ff338f6771ae314a77f97281)))))
(br 159
(br 150 (k 7 15 0xcd4092a3a9c4c129441d5553cd758cffc886755ca3bba523269cd5c491865999cc14bd0762897982c348d5328d633fded310b93154b4f5fea7a622ce4e59aff48d8e97857bfd6119e5db1c9ea638d9593168d0c31c55b459a166a1aad5331c66ae66231dff0b) (k 5 9 0x554a1aa2c3186aae049eabacd22ed718a4da8694d3ca88a1cf55d94a5eff2cabaaab31))
(br 165 (k 6 10 0x1174c69b7113646a86d11a35525e3fd131fe89a9f6713185d758e2fe83d457b3141fdfeb098f43958ad27c95aab4342da253d07264c144e2f2d) (br 168 (k 6 12 0xbb226aeaa69490b5bd4348d473fc58d9a9cd9c9b8b2d9e869eaab71286a7aa6a3a175d96b1c12aaf1dd9aae84c95a5cb355d639835653d5d866d8c45d5c66b1e732b) (br 171 (k 6 10 0x15d18b232bf2f2daa198b172cc63aa72b12351d8e51d4f958a55556d154b568891976a3b1c5dae29cc5d2b628a3b1cb34ae1614f958ff53d63b3a4ac71534ac8f53d9a4accf53d63b3b46872d) (br 183 (k 6 12 0x12da1ac64bd53b6abaafabcb6abe8f98a28651c4c26e274f314ff51ca1a46a3c2c50ca3b3cde5ac70bb4e489b1c89d8d8aaeabf17) (br 177 (k 6 11 0x2ccc550c8b8c51fe67a8f0b6687f42ce628f0baeb1c638c74d93d334b1af9314ad17a19174ad8b3925aa98c54b5438b966bb2bea190b96966a3) (br 99 (br 150 (k 5 15 0x53cff1249919ca323d362a8c65ac8f1ff433fdec66a725db14a1a6f0b12b4da179f) (k 5 10 0x4ad3751ca9ae6599475f18caa9c4aaacb4326ca7a26c5)) (k 4 7 0x22c1c4c18ba872d27cb3)))))))))))))
(br 138
(br 102
(br 104 (k 7 14 0x4cc4ad17c6a7eaf36c57a8c41b1c2b4834aed21e6920b12c8927d1d4799ccd43a892b4935284b22b4951d4d23c9542b48131c952d66a0939aa745b66ab1162638fa492d6722d4f24c9c42b6d22d6921d4c19c8ad0afb7a0e754c82bf1a1da64a3498959069928d62b70b12b49d284508a672b48b73c855892639d457a4ca3256359fd329b18e2b4c114663e6495da532c48f30b) (br 99 (k 7 14 0x5052d1465795a2acc32d4af2b4b7348935929e9ba56248b29883f98a4eaac6f21ccf11ac350ce42ac51aecaf468ea1ecaf23cd25bd244fd5108d314b291126b2a4a044e87f4d50b26d5a42d466184aa8d7615a4e9d44e944635bb248598a4e8579fc9ba6c8d26e8fadc8ea62610fe278de7fc2c85b3c6195e9d156339065bb16de15e9b42c4196e579fcc5274a299) (br 109 (k 7 15 0x56ac4628ea5a8911d4b720d2b58d242752224492148a21514d51e51ac4ad2cce42dcad9992e2b67e579a46b96d3fd319c92145eb2489c456863589e41c4b72b56251a0462849a484baac9d2dcaf2b4d206290de54111429166722b4f2c10a683936bf89d4dd53604a9d65313fe7247d06568972be569908fcdc9d3fd4629cad998a8a6a38cf52b2b44ea6d5ec9) (br 139 (k 6 9 0x46cbb12e274ab5d95e5252d4e6376d1639f9ae58d8354d762ee3660d6357d7c6099629ea12c4c19c8ab246b224532c511ba49693ca7215b3723caf46d9335) (br 144 (k 7 13 0x11f5911a3ad242cb042de6e2dede47aa6c9062aac9d23ee63592e2ed594acafa92a9b02a7ab3395888591a6911e3f1ad2216e859a425d5647d65826257354c33a3d928b0ab9f89b314b718a469669230cb12dc4eb04d281) (k 8 15 0x19e495447914419e929115f2bcd23c8eb6926e3991e6bd7b24636a9b244c982648731949d2288d1e49b2dc9932692244794e4c99a83f907a4a64910ea4cda4398914eb25594a8994e549664c324661cdc55d4c388ce4ca74a4b3264c6cb22ad6154c8f99e9fc6cc64dc491944c92258aac649314fe731b368678fe39ccc4ed8c9752cb093b3f2731b3b8608b71e49926d1749116b0aa7590915da664bda5032b))))))
(br 99
(br 127 (k 7 11 0x2a2af98b6f6ac52e7a52e722de6254e6b1f13f51d1c2dcc54d67a256b22be96122c56d9352dd47331351cca3a58a326b539f9494f54b36ca399c2c25b539e9534a92da5ae652c9d6189a98b3d998b74d496a75471b) (br 152 (k 6 14 0x873fa442347320cfe67abcc327aac92a6d9469b1463f97636ca34dadca59469e9b7351335ccb3a5b22c1891266b227a7a2b4b76d9468e851cfd0f0b) (k 7 15 0x1295a44399ec92be9991a9a96ead19f9f306b796d4d52b9999f5d1222452128d3613a8db694b4f4632644f23ea35b84acff511429b23eb7aca6ac323e2547b12a9b24457a1c4399f2136e4648d1b21d4b318b52bcbb3989b0b791abd4624696a1c47a6caf5983f8c7512eccf2369b1122255667a7264cd4b76192b47d4f26a628ab1d4d68dabe671d)))
(br 93 (k 7 13 0x5993e9cb5442946c913e28d1a355364ae161ab4b9aa4446c9b64a1c574e65591b1ccab98929117a7aaeb2af0d527aac956c12928d9aac99586ad2d3d19e8d9aac99a86b20460aae431d129112a493d9ba528dcad2a13f948e62bd3f55a6ea13144aac49fa6ec190857d35588ab90ab36324cbdc8e2ed729e2ad5e10f712ae3e678c59f9234fc3f27eab9bc7f2bccf1571f9084da1450a4aad3062ec3) (br 87 (k 7 15 0x162c5244b336cc326a62962cf0999fc9b8e84b95aaecd69e1a5359883ccc54f2671d28d235bb44991b64a93e1d56613f3328c91484296d14f52b98ab227d2b8e9fe7f11e5693e4a9a255af89f36cb3a88474c390946d14ac95a5491a56db27d6e4851712939a368e9fe952cd8ac1) (br 78 (k 5 9 0xb124426661a45b64f891599a2ff16e2166295adb15ab3345fec1) (br 81 (k 6 11 0x27321354b30db6b93eb126421c8d9cc9b8eb4436cb37f8ff9892225283a7e90d7dae6186bb6cb34851d244c3a889ba0e919b68db5cc33fd6e47452db69fbfe16c1) (br 75 (k 6 12 0x122354ab43a36689331d26c2cd8a5b8b768bfc2c58a3f9365bb0c9f8c622e6661a36d711b8e89facd4b296db345fe234b76186da573351c948eb3f46daec1) (br 141 (k 5 7 0x2ce912c46b9872b30458d6aafa62b6c5c558ff26d6ad1) (br 153 (k 6 10 0x216cb87fafb044c935314c148c749a98a509624a53716a56b6d2b4fd82d7058b6ca762a6a2d5a212ad1564b13056e0a7314e6c159860992b34d522ff) (k 6 15 0x50922598b529cb3399375849943c743fa6c5b9b658d539abfc0fe9f24ca760858d534b4fe85a7cd126a62ac6d18c6b9aa6b52cdfea78d14d87f1170b26d3598899305873f))))))))))
(br 141
(br 99
(br 152 (k 4 7 0x46a6a6ac7d294b43352da1abe2466acf) (br 142 (k 6 11 0x2675f27a95a6aa4bfc48972af1813354babb0ebf8a8a6c6322eee1929ccd549a3933afb3c99946242853559ebb) (br 127 (k 7 12 0x4e4d54d52d14b4fcae50d394b4c12d68e4e4c14b4d62553d286a3c4cff290cd28d3d30eabc4d3b3326a4891a60848ce4529225cad4c13f84ad6ea8a7a9aec59b106d54ec7c2665a488cb2ad6a608912e59ac5) (k 8 15 0x12951c9baea9eaaea3b3c67aec485355b5512eccfc295128c7c5d8af4fe663622ef36c2d8d9f1855d8a2c38f94326a71154575354f595a18a296a6d9e1225cb3c9c8b9d8c874c9731f4fcaf629332eccf132c545d2dc585c932cf4f51f266a8a8e9e89d6163e30d8c5caec33d3f4cb17022c6998c661b3c4ccc3678de9faecc5bbb34a3a521fefe16eb6a6bb114754d55288cf9b26aa8adb8526a5bb563e2e69ec7d8a55ccfca53d2aac55fd37578574d54dd1ca3932ab26a62c7d9f13))))
(br 93 (k 7 15 0x2be9bce577324afaaf3119b1d35c35caf296c6b6a626685ab0abca24c1182c98e895b353119b1da4a544c52b3f053cf5854ae3eab88166860c7ccf334ee135545554f67e9bddc5ce04bfadf631ddae4e57732460b5d1626e97cac526a2772929ba2c65b3c22d5e679033d8ec845ca9211a629225cdb5352ef436b83fdfc4866aa1b3caf2e4cd57ec656d3d4a66317) (br 90 (k 5 8 0x992633995a2c4ca5517344949322dcc545913116d7476429f8af474b768a2ec1) (br 87 (k 6 10 0xa74cc8d3152a304c92649566cac6492a5c858b148d1fc3ca529560c843149566c5c4984aadd3526a9d26cb16699ed1) (br 81 (k 4 6 0x1865ca3a2049566c848e91f2c59ad1) (k 8 15 0xff474b935c3f92ec32ac2ac952dca1899225c82552f53adcb125dae16294dbd2f47d87214fd170ff32cc32b652186b78fb44546924899216c4a9b4911866096e58d2462a7e67ce433d1639b2467962812e65631457d1d62a6b393245ca045096e60992959093550c4f66aa1b3c4ad5fb6ac6c58b8a51725095a5296265ccc12a935ba6a61c7da2cd04aa2e909a34926467a2e909a3392428bb2464ddd9a5c866cacd17f8cd5d4d14d6269d))))))
(br 102
(br 153
(br 144 (br 100 (k 4 8 0xa998e4eb4a952c263972a9cd44aa9525) (br 156 (k 4 7 0x16e5296a31e87852da9eb1447d07beaa735) (br 164 (k 4 6 0x16ea52d45b9825cb14c2b4aa8cf525) (br 180 (k 5 10 0x50a058d2944ae4a52ac4476f258f424e9025b9634ad62609a4d1) (br 52 (k 4 7 0x18e75134b12749285ba8725295624749b59) (k 7 15 0xa8a6f8529496b14b12564898254d63250b69ad5d5cdaeb1a568eab22ec1ed564b96ec51358d176b111ecf14675408812dc8d5658e68ae435e4ac6afab6ac69694f8e9a213f305ae5d8758ea04c73457379)))))) (k 7 13 0x5c46b95adb4fcd11856dae2ae92b3052a1616dd0e7e9a88f0956290b6793ab8a658e68da46d96236d82688c734532792e22452aae8bdcae7e19e996390b68d6436d534fd2b2c8db1d6ba25656b6e6a31d0224c9d2c5a2b9))
(br 156 (k 6 13 0xff1222ad8b174d4b926a1564e92297629855c55d3067adb1356798a9e82c8b951ee2c518abab5a9d4cb1c9ab442ec9b24d42609a22e59e5896a6163e18ea9d3413a591251a589833d629414fe6b21) (br 159 (k 7 15 0x29264c7d5111f5caa26b993352c628c853059258ef33d4946785c98eb79feb0d8d9312b2ef26932b75348e1622e90ac495a2e63a6463ae58a15b0b4f424616629769eb1c9e9732b484d1a190b33d5b51e6b2d) (k 8 15 0x11736cc70a563976791b695ac4a891758d64579b68bb042b4fe2f9fe1bcff53d8a2b483678ad4e8912b462a16d76d858d9e275fea7b1d4b19eaf958c58ba6409762d944dd9f5151c9d0cf5bd370b28c25c9d19d9e51aed8e42c4ae16c72bdb6b91621374ad473fa7a4eb1ca385b44a19252549aa4ac95244d5255d8cf6393a5894e6dae6a224aa6a3a2dabb52c89a6ec71b4db5c937616d22e525a4d458a29f2b30a92d053516a92a6aa59462dca3639b668ae4a0a4a9ab261652c5298b414bd3713754ec65dcd5258f99518a58964509a4cab0a34b04d149417626e6e63a572a58cb1cdd6154cc79a8bb31f0a44e4ac926e8bde67b21))))
(br 93 (k 7 13 0x14ab5124910d28512d4090b4f10aa327a94a3e518a55b9514a6b2c30c48d661b24812e491428c35b9971d042a34c5949569b8ab8e8a7a9a96a3ac518ab315d1aceb750a740a1572204245551f52abaac4b96b84ad45431592527d4752ab761846a7d172ccd730e4ac1) (br 90 (k 7 12 0x9aa86629b64d9513144f92e59a0469296b2b923e8598a2e53e26b4d4f6722169155eab1327a8f93547d22c3286a8a6a5a5591e54912e4291eb9858812e58b1d2729593e5898a0bac50d27f091a68ea96c2d7226694d75254f48fa7b552f6aaabaa1a7b3989894a7aa8ac45cb144e546b742dae4a53d47d8627b332a29eb14c8a929ec2e3ac1) (br 87 (br 96 (k 6 12 0x544b716e5d48b469624aa4b331263f92a5882566b9d4c95ba24b1aa8952151b2929c2679f07344a0e6b626dea592e536722142b917554b6522926bdb49cc767ac5) (br 98 (k 3 7 0x225398ea149d244b9) (k 6 15 0x1934f0a8d3eba35ccc2dcc92850a9a92a30889d5499cd53b290c3a18c9a882e4914a49d348fe854949510a9f2ad369a8b92ac91274f6cf))) (br 99 (br 142 (k 5 10 0x1234f4a1a46a597fab94352d41526deafc2cb7abe294b962ccc214974d8ce6198a599562acf6cf) (k 8 15 0x894e52d19f5512b8599f2510296b14a526650d9e5755159cacd2d538f88fd2d43bf9394cca1b3c4f58a85aa31fb7aee615612a33d1232d4d66e27ac54d5438b90b4cd5131485a6e9cdfeaf130ab27cb36299e4a412f334ecd4aaa6b1f1424eb14cf5c862ae4ab4389d33c5cb15220855c956cf4d8c532462ae54b4f2da9a84eadcc2a2f358f84ec7ea210a4aa241a52a9d4d65213a5092a9294aa4d0d514d59ec3)) (k 7 14 0x12512d62aaa92a5c99a965092e5b94e7f24aa30afe4d6f5744a6bb6318aa1a7b39326662de96244aaae547130970e64292e45a7c9c92e97a9c6dae4b7998c525c8b27aa89fe7e4f5292dd46d7085544950975c94b4e66ec599899a154b3149585a7b1d2528f93d47c8549696ab9514967ec3)))))))))))
(br 138
(br 108
(br 154
(br 111 (br 156 (k 5 9 0x59ccd3f2a69498f3b243450ad28ca1245a263b34598ad63a3f131a22ad8eff) (br 86 (k 6 13 0x11349cff514cd6d5792c73d33689a7a40c832cd134f4bd338c927d27311131a53d988ce5ea5b612341549563976585315057a3356231caf51593590b3625618994658931604a12c43896250d86b329) (k 7 15 0x2ae559ff5948529292898af26d7144cc990e749ea26aca82909594a5212e92138e2496ab290a6212abd2345a328488dabe8ea3caf4b1334c52848d2e9795c45e8a258ab3313452138dd42feff21c9b5153149d3e19c156e3590cdacd8c71488b3515312b29ec9d7659c3ab353d95a8f61))) (k 8 15 0xbb30c489feb118e5896a5d99a750afa2a52c90cab485a102cd44d3d1225d9aea314653b08d1285414c5290a354a5a8bd84921427532454a0668a8e7215ed7244b0a532b253474e440962254ea9497aa32e9395853111a349925edd49516a57c4c98cf4ce28c498a924d473128a98a7ea9965a5ca4e31b0d1b18aa458b357a5a0b5651ae5268eb4974505aea3992491226ba26baa7a35d84712eab2ac22e96b314a4a3a3eafa2f398da3c5897a3a8c935cd622e6b68c58aea89d94b5988755e4668bab296b31288b3d15474fd4b94868ac45c561184a10d58e6b9625da344a54230a8258b24b52767f859669d672ad))
(br 148
(br 146 (k 5 10 0x297454c5594d898a6ce289d7c61a9689b14c3b326ba270b) (br 131 (k 6 14 0xafd8c4fa4e7e14190a570b2a5971265db16668d86496aa948546d709f3245d992a9b69361958aaf27e6096a6290b3149b5e9a2ff0b15da36579464a97a485364858ac3) (br 141 (k 6 10 0x26d7a549a34915f4fe624fdfe6b95b51d3f5564eb118acba4eafa634b1924fd49296d17f96d6bd9c6295fa98a949da313) (br 156 (k 6 12 0x12b45d211474dda29fa56909133fef6347129b1714388f589465153b35c9b37e421fd4568d7c89962908d151aa4898d2285825a95242932c5) (br 111 (br 196 (k 4 5 0x2c56748431cbd5690713) (k 7 15 0xd131c62abc15f612656235a6c31eb2870af26e7e68a8c57e76b09ff6712349ec3212aa22caf24ebd2cd5a64c4c21c9b93a764fc58b45fe89a63b1262b68ff2bc9b4f8a324cb326d5a31d2164893abc9b5da57a72ce9085eab4c989e7457a8a98a4e4fcc77f863d650e31cd151ace909213262793)) (k 5 11 0x4843fe669fd7d7b18e68a2ea593f2ccc72ff17556b22bc4f942d75564289c9c6bc2c6b9fec5))))))
(br 160
(br 133 (k 6 9 0x4c53b18f1324eb19767d3fcd70c12ed8e19ab1305a2909135eb7c44cd7458ce35e5a35d83251456baa69b9ff07) (br 147 (k 6 12 0x17a68abaa32ba8bac53d44c6898e3367e90b7c4fdbe90dac2f4d160ac618ec19095a8bd5c4855e969213354b9fa2f2518e6897a2eccd52d3d8b891986cd52e7f1b) (br 98 (k 5 7 0x8541cdf3048ba722cd224fa648ba4259b248d932839bebd) (br 84 (k 6 14 0x15e6788366866de592991a4b12c642aaaa397664a722c268d8cbebfd13515952f7123450327a98c5f2e1369eb24ab132b12f6f71b0b2b2a98b24698db125eab4579ff07) (br 175 (k 8 15 0x3269299b1b4e43fd62495323fd45649213ff2a3a840c953946cff4de24565927f99527d392267f97489aee9d9d4bdc48ad4f095228bab28558a25d11498d95624c4ea27f2546d7a1d0cd588d23a8ff649022273141c51e7f252629cc6d363913e44cff588ea30cc71ccc129d3229d0214564926a3ab3253fd3124a83a73214d91c4488db24ffca88a244c92e8ff324ea3fccd26d025ea665519a6ba267f89fc95312631b3fd3663) (k 4 7 0x1472318e5ea071b48489c94df))))))
(br 100 (k 8 15 0x1453026f96257c9ea772742d825164b8920e37ccdba95f8d95f3fd0b60dc49593d31249d8349ab92b47ed637d2bba82aaea57a8444e4e85aa6c12c64a187533fe0f5913b469fe8ba4e292cb9fe9b18e9597b0b49dbe2f5272a6a2d264a22e95d7e37311174ecff3691754d3b3fc8a48d2b4db0a2cb5fa48669fe89dc565564912c47fa76a28ffacacb5f549034fd2b2faacc5cff28e9da2f49b688d22475165b8962a9c491b62ce42350b4c442982df9d8c1b88df516b209b6f9533ba98afa6cc51454d9ae66c2e4a2357d54d452a4c59ca4615e939ae85b062e42e0f21) (br 94 (k 7 12 0x1272a545161ba885bfd5f6fa3660dc45864e57c8bc9cc5929532bd3b2beff838aeafa9f97d4fe765fd6b4962e919ff2760d6493a164ed0b9293b42d136fa0f2123651cff9393654844d216fdc46f8bf6b0aedd553485136fdf4a3c961731) (br 178 (k 6 12 0xa120492a9254a733130cc11fe0db03204952929ca369b3fc4c95b17b6898d1d5345cffaf86fd252546e4e2065d9a2a326552b1) (br 172 (k 7 15 0x2d065489421890b3158283d257d20e608c59c93e451314dada85a4e6d060a7d2b20dbe8395a950ff5b462d867298aa4549272a46f9830b45d5626d0b2a51e7fac42edbe479865188b4b64a193496c2bec9cff609133fcc314e60b7c969832541d32810622292a18a451225393e6d2a67229caf6fa0e5686f94656982ab1be8115a8f3fd628d) (k 6 10 0x3fc19a932062e40d312568e91a3498a36bda427fa469b09db34bb51932334d74ecff4860ea927e9da92568ff37e630b))))))))
(br 104
(br 102
(br 142
(br 156 (k 6 12 0xb72ac8ba4c1b44a267715251741cfe358b8adcc144a641c4b74c9525a914264a13f9122648954a6a510e22484dab4f2544b2608b7136b5448579fc9b18219d851fa92b74c92275) (br 84 (k 5 8 0xab1bcb70c155a2e93121498c298944872244988ab0a62a492a99) (br 164 (k 5 8 0x5a9125097424943b116a50d841fd5e0fd6e990ab1d64e132c348c9328d6ec1) (br 60 (k 3 5 0x2dc2dd0ba8de489) (br 52 (k 3 3 0x2d4a124e99) (br 144 (k 1 1 0x189) (k 6 15 0x1741129ed44756faea8da0e304b3d4491c4a642b4a128c93abcc324ecb151b8add074cde41e88a289023a8912b49aa8ea2a4f51c484ca4551bcd8445d32491228ba0695cc41fd0b49d3259)))))))
(br 154 (k 7 14 0x1245d1e48909d3fc8bc6d539ca42989646f96f2b0f20aab4124591e47d05955986638591e55e9d0ab5953a248f2b10395593a4d8ab639863ca46722de9216e9b24c9125512752d248952092109d692909a441d2b5e512256492565d6c69281) (br 76 (k 8 15 0x2a51b24666523b295351131b2e24544ea2274745d3bb282493b65c4ce4274ea16e75b2d241fc9b1f4ea1fcb21d6637d2366f8a8b2c4e98e4add45bae36115654aa2c109db1c6c63982df4182acba4e92a83aa87f2a44d274a791453ee29fa2e679c8348fab726c65a369cb1c1fd6ec32743f8b69993ac11694e6de1d8fa8bac4a8a4eaf3a8492a44d96e93a164e953ab05d654fe22caf0ec6745cea588fc4da4e5893a54ddcdb56855ab49726c4eb1cc3304a30ad3faa52341) (k 7 13 0x2dcab1a475244ad106989310d6e22c83ceb4891fe91d958909b44892750fe54966729583a8b754479166ca28f13391a55a0b339584a95a531044a0c548e2591d672b0aaa98dc6fa52539196479468d91b9ca0c174499cab682b1))))
(br 129
(k 7 13 0x48d4715e519831d099ce52115e839bf518e9aa58aa623696a3ac34c6828b9fc6493248c91adaaf2acb531e3621c6f24c8128eb109d46d1d57b25be4ac6fced136aa6c67a0e608fe4e822636839831d2e91d306ca2831b304d231c9d46ca341d925891d2829dc4daaa9)
(br 111
(br 144 (k 6 12 0x2bd1349c1d4795a92a4e5a148c74292894a63a690912563b411693ca724e6533512993a165ba6abd11e248f24ed134c672aaa56b11363fa4e49c9b5789f2bca35e98e08519d8e49a6d6ec9) (br 137 (k 8 14 0x23a892820bdbcd44a2a7a3ce26e246d2da9a6430b519a951a98af2f6f26049128a4cada48d46e2c914524683690991329112569a0d843f89b49e82859539d8998e8b8da51d3266a5a6bb31060a0caf264bdd7efe50551515a764ec615f20c994d8494ed695450e57dfd5a24e5b97b454c59253d3b545458e9514ed4524e83477123251d8dca4245292e31d4c6a223b513f88edc4a2aae55d51516769b1feda25c9d9f43fd1bb3abc49a6c3e95e4dd4d6e2a6b8a669dd9c639921d55e5b96a58d3c6aa36a2c7e6b39) (k 8 15 0x474912ba9b2bc2670260922326624c6d254ea2a48c92bcbd4754628cab2bd0f750fe1fd3623e3fa571d4391da28a3579fe099306931d2bcff5a5514ad9c3e93a5b50b36aae5a8c95189c8ea95992b1cd43994649a6cb75790b59c368c25ab2a4107f9aa664ce52ca95456a92a09a442cb2a49f5fe10451d3e58d479aaca355934907f2adaa968d3412da2b4d28dca4595354fa527d9389da169aa3679272552926198ac464b323fcaf4d46497a6a86d4c9831da4846e931d63555bc8ba9834923ab6a8b8923b1bb8ad25251d516c21a4552922aaa260c76825c4b490a60a64790afb79266ab2662266ff48c5790e147374dc76733d)))
(br 96
(br 94
(k 6 10 0x89092318d213e57d2512bc91b514a394933270a1254fa4cc899f51222cb37fadc2ad222d89f399470b)
(br 106
(k 5 9 0x28c7936c3e94753c9f948449f67234c4c858e22ae4e9116e599b6ff)
(br 148 (k 7 13 0x23b131742bc73654a39f627672628e85aabcbadb0af4c47d2ea8c0faff24eaf6dace2e31d2a76d4c6261f4555189445d33127378e91d9393789987210cb31cc3a58a2acf1d2b6262bcc32b5471b1fe61a426dc1c44ca93e857ec2b2adaa8c74ba23a7fadc991323f9f4eb39) (br 64 (k 6 11 0x7f9235113e1470b27cb30fab74c89151489bc8d34112a237271fd222ac48a76a3618b37f88e9feb75450bb8d242c3494c63b65) (br 178 (k 4 7 0x98809a4b424e4ea288a3255331d) (br 184 (k 6 13 0x3e96a6d92ab71fc591e50b2163fd248e84489a07a1fceb39505493ec756e4761654a64510992a49ed263a69) (br 190 (k 5 8 0x9da2f415445baa339282690933fcba4aaa4a89514fd17a095299) (br 142 (br 156 (k 5 8 0xaf952a8d0457cfe1e4ff1f56e54e24511675baa28b95299) (k 7 15 0x15fb3a428b92a3ad049dd440ea7f0aab70fb0b0aa45a0849054448b424a441b6ab46cff448242bd1221c48523c8a20fa9d9feb734d242dd5fc492ba8a2e9887fd2d3da4a6424c49a54ba1a5171bcfa2bcff44932a9)) (k 5 9 0x318732709f1d53151712b7163c4c2d511064f93aa9)))))))))
(br 87 (k 7 14 0x54512a4c74b113b2ad298ea6a5193158ce40eb1d23b299c8d2ad0ea9e85593aa926d3209b23d1254b242a5491d4ba56c74214fe54a641f4ea4cce43aa524cd856e23b392649d51b1c23a9a99e5d9e8d6b387ba59674cd574dd278989951845e3b395a48ed24890f3711a48992a51ca4bd2c56b1b2422ac93474a35b91d3fcb13faa307) (br 99 (k 8 13 0xa495b1d2a454a6461a264d89b2a6a211e9b45b241d56a549922749aa3a989d53d568679124ec4c1b63b3d4c91d324911329d51ce48ea623fd4549d1d16ec39e895b384a93ac3a588ea6a64bfc64c7ccf8991d51c6c448b254889164ea1531d348751a51b94873244872249d4cb2c3996e0a665d2c732acb320d0e505391ac59906a9a1e7a2ccab11264cd5270fab70fe2249d5496f3914785a4e9aabb312729693a8dca62605d438875596e8927546d5) (br 156 (k 6 11 0x1223ebfd2144c3f8a26793346ceb1d0a34d89728d3f43922988cb2ccb77f9b962626d514b4cd1b8ea8b291817f8db89a62b1) (br 131 (k 3 4 0x46ca313f94a66ff) (br 141 (k 5 8 0x1691465b99e58aa42063a892265894667ca44d92349) (k 6 15 0x2671d2e28ea4424659c9d3f3fd3344c8eca42c55244e5331b0b545863a3550e4da8c3546954a52ad0796a9fe49c9728d36b7067a6a58aa47998927a4a42518ff5b9795a55b57))))))))))
(br 100
(br 129
(br 152 (k 5 12 0x1391368ea571b15331c7f515be9ca3646e3b511be9ca3a8bdb46f9462cb1b56cd525) (br 144 (k 5 14 0x1372661364890a24ceccd9b9022be8a63b7c15e4eb16768bc94a0a6a8ec1c9da2e8e952c1) (br 160 (k 6 12 0x14f15992a36a7a728e96f9da675f1599294544d398da3a4e49fc6d073188dd1559474ff511398da76237398e858c6cd55ee4655d0799aa46f8d5a791b8386ad3e2646d572268bb55079ba9335) (br 168 (k 5 12 0x9ad3d3b5656d1ab1d18666b12b2a8aafaa69d92b4e63a4e4d59aa4b49) (k 7 15 0xd52cd351139a91b548a337c99494d54d69291152712920a3a594f89ce66aaea848d8d76a9495f5651aa9bdb672aea4ab115fa4857d2552bc8e2c10c54ca4a35daa5b55f609134ec9da26c2e046092357d179b98e44dab6d12ba5ace899b7459cdc44edaab2a3a9a844e37916042b471a2b03712dab19cda46aa0e9298217660b54c75167359)))))
(br 111
(br 94 (k 6 10 0x28c28e2633a6219e4e870cb314894f9855d932154791d50b41d469108939a528d91eaf09ec2d27224c5a48ea5255344d5929e62ff) (br 99 (br 96 (k 2 3 0xb71ecad) (k 6 15 0x22d3921cff1a40fe992349d668beb70c6b9894dc445255394c535486269b1ec19ab7448553a8891d6a29f92744d3a09d3ba6dfe1d49d43a8c732444890e3548730641a6e4e28e3abb)) (k 8 14 0x24d850a3569375f6eb3156466d2499946256ea9e898b5489a7b3713189d15391595793683ca66a139a2aa29b8af41e5335b3898cd5514a6ba272b1c4d31131aca7b3fa98ff4c4af26c6aa7335a4a7c474cd1d94928866d26a23b94949d1d6a8d5ac89ea66d55151b9881b50e99abcb19489113693ac58359ccd40898945855652b2b09114649a6e6e2ec9b2c4a33989b892bea449ba6c874f893a3abb136b72c4c1408b13044dadede039902b12dc854dcec6096f1316ecda993149ccd3051e3149da6d35125d9875ce939b8983370ec6d15c26ca715d1a60942195234523d5e21442abcc133f3941e5321)))
(br 102
(br 131 (k 5 10 0x29cd72bd064d89dd253551aa51711f4dd1d4d546db216479378ea6b21) (br 141 (k 7 15 0x45d5f54b2e45e4e5bd04baa93351369e8a98bacea9a7e9a854d058f890afd066a8ba578113fa0a3a49e2e313419ade48b96e4f66a3fd35a4dc41532354d47476925266a95d44a489b4f52b2b66a4ae3a57d3549e2f311734f53515f174fd52959133fd312a58f39) (k 8 14 0x1169b24c9d1492a53644abc4da84c329c5447126db69a97626c712ed8e4dc9fa9eff514c754a8c98a6a95854a5699a492b0a3389325493a2a68298b1e7211236902469525d18e3128b4e8da469624c5533990adc9aaa69589b0fe6d2dc5094e679264eaa4508e2a9a8b359cab4a48a0a16751453b27628a04a990931958ff2bc548fe8f24c56b0db62a57b42d278b8b72344ccafa4aa69faa52b2a2568e254986db153179cb041fec7b8a76102db54c1158e5ddc682989331514c56e5db1e924c5412924c8b3892737b49e7e5265644c93a7e635c48733c2756e46a4f3b42e4228a2b662acd7d0b49e2f25)))
(br 99
(br 141 (k 6 10 0x136b9d25315c493aa28ea7298dd493a3a49e8aa8a724e6633d09ae146745d86b9aa74b0a2ce4a2ca5fe60d9348d338ed9c98a5230c9b2be6a678ff47ecf13) (br 106 (k 6 13 0x5dd4d366b15a60b6c1125693a54bfd4f23d36a313a3f9525d8bb185668704491e40c9d0b518a32757654a44608a949d35a0ab298c4c89a628ea4f29) (br 146 (k 7 12 0xb7a4e8bd052924f490a15796e568949148d5f53a1ce1644d9e5dd1424f5122caf0c8af30cbb2cc5da8444976a32b4aa24eaf30c731fc6187f579ad0b60d64217495190e89893ced171665dc2e429ca445b87719e85acee628c8ba144916e554d8c11555b31) (br 96 (br 181 (k 5 7 0x12715e89987211867fd2445ceb310b7b8aa22de929095339) (k 7 15 0x47493b0a8b9534124693a57511494493d4ad513fd642247f1ad5e8ea2615c249ac7f61c843acc45baa228d132dd51b891da48619fcb7909533922e5263ab891da892344c6baca5623c6b1fd0b2dc952cca9276421d662484a99ce245655144e4e8ba7e9591d44e4222e759886ddc549484a99cdfc4767aaa8449531da0aca4856da8ab249cc33fe92282a3a2e75989212a67375)) (k 8 15 0x42a6c4d9b64193aa9284c310eb31369f89b5788d26d3a245315997654a8c2655e54aa24e89b0fe5484e9a5451fd0aaf908bb9887513a99a48899664f9464dd448b112224d63a87a0d2891fd0aaf2a426c82a28d29d9c985475590a9e1c535c47f5785161c85490ea3fa27312267fadaac8998ea6339ba8899ff7518623d37511214492b358feaf282a49329d1367f8c326ea2296891fd5e4ece6d6b72cea9a6a9885b90e389b4309454ecd43d8fe4eaa672ad)))))
(br 87 (br 96 (br 141 (k 4 8 0x89af51715348d419ea6658a26a9) (br 131 (k 3 7 0x949329d9fea945cbd) (k 7 15 0x15348c49c89908bd518b63f87f226a67326e91a8a8b9945e952599b648ea6a4a2e8f15259bfc24d6615a8d458e245d3b54c56ca458a3cff548a9a888f3fd6f39276485174c54947854ced1732b16be9499c8a0a9357a99ff7522e5988f3fd52a896e45c47aa4bd3feaf6b058a2e949ff5f2528be5d1a234aa3fcdb3f8ff938bd4ad6f25))) (k 4 7 0xa92f461a629393b2546c9ba3a6197b07)) (br 93 (k 7 15 0x28c9f6ad3c6adcd2b46c6593a4950e2c49d2a4a31414c66a8ba1daa45d2b8da532724e5fd575ad2907f439225d56b55d6235cc5aa355465b86f0a345e62a2cfccf8da7283a6c608cb43891839022cc549233545daa9488733ca38d8d546c9c9aa519167f1bc83a7ccf4dc7491a524953990a6a3062ec3) (br 97 (k 5 8 0x479425b9662cce72704795a8d15b276d9572dd074aa8c49e2e2d9471b) (br 127 (k 6 10 0x4cc58a9e2aa8c27d4e28c459cd973f54c51af4224770fe46952d724546122a34793349d3edb03a9cc91998ad9388f1d4915194eb3) (k 7 15 0x5454142c41cbd2425e9b76f07323d3f5f53e6610732cfe9f22ca79f894aa498a8241e52db2532151854a9ca32de36d713352dae2425b91ed742d4639cec2be9da52d751917478baa4ad71623fa52cb4f8bd4ad6e1d537515672714624339999575ae4e8dc744e55753d1f998d747d4693a3713)))))))))
(br 96
(br 148
(br 97
(k 7 13 0x2435146ccb4e463c944858e6d92a59adc4853963a0e8b97a4a859a424ad444618e59d850746edaaf84ab1cb345eb68d18e8985ecfeaf9fe57b6c20d372b5b73f45cb30b3a3917aaa3ac72c65daaa9fc86c327)
(br 127
(br 109 (br 131 (k 4 7 0x5cc28e8f6342d5b4ed37) (k 6 15 0x1513150b2b4216b696a62dc5554f93759e3a23ca3a38b528dae56d842b67ea3a6e89a4f8913744ec29ddfc2b55339)) (k 7 12 0x4ccb50ea4f95aa351451c9f2b456a8f5d8987d2bd464ab1c1667519c9f1ccd7518b32a4d758893a8e8e9af6141d25ac854af69998f61a5d2435d462c3711476351cb097ad729f39ac82becf074a8d751d634e6973f))
(br 107
(br 141
(k 4 7 0x12b22e95a7f6711e9fa8c51a8e5bd2d13)
(br 156 (k 5 8 0x28aa91146d9532b33e2c55954b1a5acfca296b170c4adcd23156d1f56321) (br 146 (k 4 7 0x28a9312bafa173348d1327ea3) (br 106 (k 5 9 0x36c9f9166da2e4acdb4fe668996a08adb23a6daa54761) (br 191 (k 5 10 0x4fd17226b524e91a7e89a8c45ec658d139babe5b55f476a2a78c7cde969fc849da8f07) (br 196 (k 5 9 0x28d834849fdbc24f3eb3a968996a27ea95194b48d2b5445257db6cfe4361) (br 101 (k 5 12 0x1332ed3f16752e7e13e49ccc5f1bc8f2a33f6d89336c6f22c34a7c7b476428b97b61) (br 176 (k 7 15 0x9320d131379392e95976a5a7f212965da7f8d1b64997613e3fdbd5f53cbb2bd6e57d4f2bcce15f2136d1e4860e9fccc5b8f6a5a26588af25db6b514b5464236c57a2c479129fa49275467e27cb731aaa974ad16e7d475524fd1aa3) (k 5 8 0xe64195151cfd6312bb6a173315f3167e42ca399ec44ae67a7)))))))))
(br 87
(br 131 (k 5 9 0x95a54a960d172f45b551a7a3b21137b6aa29d96a3fac4a3) (br 146 (k 4 6 0x7f235134ec6da569badcc5) (br 111 (k 5 7 0x1ccab4fc851308d315279092731626b313f49e428b) (br 141 (k 4 5 0x14b2c4a2d9c5ba3a5692713) (br 191 (k 6 11 0x24263d3cb1cdd232c663cad3f18a5b9274fe42cf921c691322cdb3f946484bd36cae49d1e4dd3f4ad8f61) (br 196 (k 4 6 0x4852b2ab271539ba831318e5a9473124339) (br 201 (k 5 9 0x11362abe45162a915f9998e5196d5466228e3a89a4f61) (k 7 15 0xa965d5149c31c8f46b2e29c9323c675488f9386b44d8bbb0a5ade979093e5498e6d82f66663d3d1d2ceafc4c999272b48c8ec9ec2b70892cd3eaaa3a568b6c8672a312344d2747490962833156e2b51e51ec4224a1314c75553e26f215251736e3a569761b6a9a969ba7f5f3144f98e6dade73a70c7af946a88b6abe6dccd2b54d234c5135b98a938b728c29ea2db56e62c86739d))))))))
(k 7 15 0x2dacecce9f214ed1756c998bb31c2b25d1069f33908d631d474cd465bdb761177070c7a59471b13b90b7c20d67123b39cd8e0b73158e549675551d3927cada995511da7ac6aa91d27e6f6129e53d6e2c58b39909335bd3958db7130a352c99ab2bec851736ec2067ae9f52189a3727)))))
(br 144
(br 142
(br 156
(k 6 10 0x5c4c72ad3b15663a068393358d6b9ba775f2be9d8892ed564798ea907557d8e9d91333556b70e6638b0ab24497556c5)
(br 84
(k 7 15 0x5b4af8af28a47610554c66e112af27d4f558c563ea4beac29b91e63ee495a268ba4693840d84c72f45199aab99a8aa0d643147fb78ab31c8faf8226ae3daacb723c62b1d5e4fe24a28819b91e63dfcdcac215e1fcfba955ab263dd429c8f1fcfa5242e9b6ab4dc8f31d5e2aca766dac24d1e3f98e5593ecb28a558bd2ae5624e6f07)
(br 172 (k 5 11 0xd0adf492c2ab98e2f68aa7aa2514c7a5cac83aaaa4d04aba9e8bcc4ab8c2b1ab6d869ebaa8333) (br 60 (k 5 8 0x1615d52b4ed5120ea28afb1b370b5348a248d033d4aec349) (br 164 (br 176 (k 5 7 0xafcdd2b19a50cf5b915f9ba56142af3367a690815be7a2066e4f4d289) (br 131 (k 2 2 0x16f37) (br 171 (br 182 (k 1 1 0x15f) (k 5 15 0x49d5663a6e95e14b7eb49ee949b937696de89124afd159d145c2b439554555)) (k 2 3 0xb7956df)))) (k 5 12 0x27a89a7695a6eceae35758d4b20e95d445f4c197b573155f9b8b7d2e7a4f6a361))))))
(k 8 14 0x3373d57555205891f498a169daa48993d9d91a2468ba76989a49de7552dcb3213aa9ced239c844c2d2313b6ba26a95edc4244d79d9768b94e525232f49fc5c55d399da468b97b5322e45e1627cd7115392f48d62d7d9da3c9397d62e76262cd44e16ab58d64cea7a2aeb21aecd1f492d65022ae92c9c6badd0b316921ae5dd5c6bc1d5213ab73155f9c8cd2ae83e2439292591a5794e4ea5bd170ab38a2e911f45b95553e4f5914f4f64e85d242253d44eae83aa57b41))
(br 156
(br 164 (k 7 15 0x11b45d234ecff2da6ba767fa74b6d841e4ea499125b8fe1f4995497157d174ee963592318e59a2ec322e81b5e7a2dc44aa4c56d84caa51766c740fa4ca8d52668a96d8cd3fda95456d4ed3158d9448d3b45dae475222a3852476153dfed5) (br 44 (k 7 15 0x2c4c518d4f555af8b1b6b1225659952b1626a3ad0936a5523146b9fe98aa5623144ecff6853158aa4d37d1533fd4531d525d1852aa98aa5636507d2beb154891a88af35d8b4130aa09d489a7a519b6236c52a62e31e071d06dc4c9135d8a7f85197649b5c6dbfd52d5) (k 8 14 0x36ccd45e3a589aa8d1c48e9aa35562c5089c74d529759639626691d41db695adc1b71d2f7416285798651b1cdb4ad6e356a218e7f1178e8b345d628d22666b141671330ca363a0e95adee24523a3aa2e1124acb345c8ab12071d1ae489fed5b88746294e418a3abeaca2e9db5c55e2e9dabc91c4cff5888327c45dae4f976b1a0859c4ca32e29db6c55a362258f0307f47a6e8d95663c5e3a2be9da7e95a2ed71b6a9bfdaaa9)))
(br 164
(br 160 (br 133 (k 6 14 0x2c65da8f615cd4f18d656c2c29beb9a9e83a7b1d4ec49523310991a53e1745998f95488ea36e3aff24ea59769993a9b9fed7) (br 147 (br 153 (k 4 8 0x1bf4727cbb64c668cd5cec69e9777535d55) (br 99 (k 4 7 0x489fe599bf472deacabe255666fc7555) (br 63 (k 4 8 0x4caeaab9aaa91aa7f956db246b1c5cdf) (k 6 15 0x5bc6d9664918625125133616d8c3264af5e9664ecab2c54747cbb54a8c225592554b5ea2e599b65cd611954f159835d55952c4f1746b254291a48936caa2651d3558a91)))) (k 7 12 0x3eb5c6bb348e95e6b9fe98d5cc723a9e8bd6b99b7b23646ef62bc9d6392353eae99adc6d88b9aad72bcff157116469bc7531549fc6b95e7f9612252235eae6382ad3e8ebfc91334d7bdb1446d8eab8acc5cc736cfe4754b4fd1b47d3b29f315491f46d5731d8b5f))) (k 6 12 0x2a67fa36b8ac454af45d9ae50966d52171d28a52daa8dcac2ed57ac85193e53906916a9944adaa6f9178d9275464a770bb6a9276faaf4f))
(br 168
(k 7 12 0xb154d94aba4a9da16639ff59354334a91e6566dc74819aa2f4d548a3a66892dfcaba4b4724f63476b20b75eb0b59356f22bc57986a3d6416579c29796a6e25ea44cd475034c8acb5cff2bc57d146da071d1624cb355341)
(br 172
(br 160 (br 94 (k 4 6 0xaf44c2267e2ed458b931aec9c4494eb7) (br 174 (k 4 5 0x2af314f50720e98a7ad5) (k 7 15 0xab6d98e8ba068127ea9927c296449e76afa2e950c740d5659d03afa2e37cb128e644a8a2492a6559fe35c9f2ecad5ad0283aa42cd175870a8189f2ecd73fd52266db2bf3f2aac740cb1c5d0269206334c34181fd2739952ff1a4af4f8c542d22992be8b9176d95f31e071d0b2245569d8924ed0249d32475472ec9db5d52d5))) (k 6 12 0x31d1d4ad5d45c3c8924ca343fd62269533fd4e45d2654d766586ba9eff475aaa90c795a269d9fea9abab72562aeb12ee2e7fc9c2a448a66c245e4a6f8d76a92b45e3b0b))
(br 160
(br 76 (k 6 10 0x4746de243fc724899a45e3b0b14758e7e5e9634762f270b3e258e5e89f6dadc0d69f348e63e99a8e922c504a8fa83669fe579038e8ff2bd3ea9) (br 188 (k 5 9 0x93af4451022dcab554ad66aa48999a1b6d744ccd548712dca95e9a475112d5) (br 196 (br 52 (k 5 7 0x1b681ac463a043a84a5baf4475b68991d6697a41c5dd5db15ed62a9) (br 44 (k 5 7 0x22f2723ac527b0b2065e87228931589313fdaaa9) (br 36 (k 5 8 0xaea0458a546b9863e96ebd0550d502288cd589aa1f57aa9) (k 7 15 0x154ad274210b4851843d134750a316db62b58e4fa06811038e8ea58a542464e3e96ebd22e818d73fc7d2068bb3455a776b46d07408cd2066392ad4c74a22257a262d71ae8ba627f28c98aec9f588518fe98a8ad723aff6aaa44752a4750210228c74d52c55239)))) (br 220 (k 5 9 0x20cfa6a595174d266ac4128ba5397658946bd28acaa0e8123ad5) (k 7 15 0x81b348b9741174edae579ffa93482dcc69da2ed72ecfa117d48fb6146d579883293a8366ac45886dc7512bd0a39e9622acb766961bf8bdb5a0e811a96b8d7988d78e9fed519a2e83e8aba965485abf312068bb356223ab2d856b41d0229c8ea257a3531d3fc7fcc5abc9)))))
(k 7 14 0xd53fd1d234bd12a5854f4f52b5eb2a8eacb0b0bd95aa6b72cb2702c92b894756585a4fa911728d1b1ff574cd621fe8dac79245d038e88bb5cff6a88ba371d0ff45ee28dac4475176b9fed5ccaa4596169da2ebe8ff6a93379))))))))
(br 144
(br 84 (k 7 12 0x58a3acd31c2bc9d639762ac5ea52bb6b8ab1068123441ac458dac18e3a58d859ab70b15ae6a9ca5258c5ea2d518e91d54c6bca49d5d8675453f2758e161b8a6ab150424e9e3fc759acb0a2d049fa2e99cd42c6819fa672910655af57624ca309f40894d8c7eb9aee3a4ac6297a4ad4f5dc76062f41fae6aeaed5e45c6ba73352569bc759b07) (br 72 (k 6 9 0x20e929125c5593ca92bd083ce4599aa342ad964ad3783c74334af216a392a0e22c9d28c3f8ca6ba4e4eaed962e28924aba935b0d6498ce4a0d25beb1) (br 68 (k 7 11 0x2bcb5092d8c1c2eb2cdf20e659bf750c75b98a475594a51a3ace42dccb8ea15251be37cb728c8f57816aab391c5255a85ba7292ad43d2726d3e8b5348658eadf2a9371246524a6fa04166726ba3d9ab1) (br 64 (k 5 10 0xb11e41c438a8485475761c4852c4c35a88bd65354754966c1c4da2666a3adf149589495668325) (k 8 15 0x474b10398eafa3a846c76e247682334492da2499b615253158ce420f398e898ce5625ed645644ed5345d1aa098b3958846962a9ce66a8e96437d1a31cbb1650737cea37d7a2d45db7c37e725912563291be2dc8f3e82cb7c494a8a4ce44923d3a0b5b0b2c5a93a57b6224c1c2eec2df1966fdd4668cd6f82acd59631cb3154d75bce45ea9242eb2a091b25509a4274d20cd8396e658bb6f9a5621d49da46585539aac426aab23d63590bb1b645b356242d051d9c8c716263b2c578ee4d9769592758b7c5a9bea2a3b07949c43a86fca57a4e5614d46523c9d2f5491be5dd6465a0e2bc4f8eb1349dbf29589072de3a79)))))
(br 88 (br 152 (br 129 (k 4 8 0x26e8f2b66a2a5492b499a0c6c9aaa25eb7d25) (br 102 (k 6 8 0x46c5259695935292d74ae364fd2b46e72a926e2b5969293b4de72db0998d9765689ba651b2b67249d9717) (br 111 (k 6 11 0x26cc639a6689b3c5053548a66b30b34889f2cdaa57aec95adc4a66a59b2c2b2a4a44af44e6a4ad3f1e5492652944e4e2652944e16bd) (br 87 (k 2 2 0x33cbb) (br 84 (k 6 15 0x36daa4c94f65a444d9b651996d71ab2b2dc6a8f25ba7c10b398c6499469b0934d9c5330868d916832cdaa9c8914dd2946c59907614f47d6596ebb) (k 6 14 0x2ae96aa24cc865855745b54b7116cb1fe4d4938bc6c2ddb695a2f390b335c859574596614e2e691ae594a5aa4a4ad8da722929c9398da44d76596ebb2729a9ae4f8bd27d76a3)))))) (k 8 15 0x2571b113b0b542a6c2d89b66ac1d254e4052313ea264ccd58399635d2b8d862965a9153611527d9cdb4898af30e0e6588bb5d2b8de5420e579f56e65a4a1f67295e04136d532cb76b892a0edb2f4ea4ee5641cb74f9a449daa4789cb54bd51854ce56e10f6165a4b5911a3f9465b91b354cb196267075196e5b5596a883a473f4ad179c93f8daa48daf4569965ba55ae2dcc346e4e2dd5ebb0bb2dd5e314cf32d894e6264fe4e27ecb2d4b77f862a269395e9f51cad2ed7a3fd272b49b2ed66314b52be56df)) (k 7 13 0xd72b454e964a94689c6c89913246a325c6bccc6bcfc8ea62268c327b0b54348c250aa28ece46dc1c3554b46dae35d464d91b237615046ba36814392a9891b93aec505332860e4aabc4e9674d48eb6c1fcbb5692e8728e7224e8ed85136a8adae6a9a8e6593693c4d4b28e36c7)))))))
(br 129
(br 104
(k 7 12 0x1825aaac23d56db2869792ecf95a548feaf2cc4858e4e52148a5a458c74b8a292b514e43f95183c852d579312caaa843956b96ad446a8c9356a2a0d14bc8b96aaca21d4b3905c97449585be9ca3683c855213d21ca554ce49cd6454a3683c848d95b312b27127234ab2a394a4b4af49d0d6acf)
(br 144
(br 158 (k 7 15 0x8dce42bcc72acb3678b3334d74991b37c9ca958a46cc728d76a904798e55966a967a662ccd7498a131d76690a18af2f636cf236c52ed52236cf30cc59c9c45d8af33c8f8d9466f9e42bcbb8d956639460a7c3907895c428d8fa14e55289053aa5695248983a36810c52ecc329d56314df8d91e2bd8ec1) (k 8 13 0x6f1fc9f152558c95ccbd4d25e4bd5f42c6c6199a549930709391ab9524a9326aa4ab045c99213e57ae4a93260e2e45cb25be4ad231728dcbd2d2daa4ac2c5ced82c51466085cb7cc16291ea71316fa0e8d93b5055750d2f4c498a5e91c6d522c2df46d072368392b41d4f586da4bd575854341f0ea9a8895c6c2bcbb2a6a3074e542343512365c98edf16f8dc1d92cf0a8a5a9c9aebb29d460975cb3c4b4af5cb145a90262a4c4098ec96f9512244c526b4a7275254b529c3a86dd852f50d0263862d6f2e8a240d64db55b158333))
(br 100 (br 98 (k 4 7 0x27daa8daa4bb2bc3550746d526f97739) (k 7 15 0xb926a4aa8a813042e51ba8a8a28ca8d652f9c99a05ca372fa8a8ca8b569246e620fad560893a2f4150d2f4c6de4c53927307306ca46c93a6a9cd7d2f534a2af68ebb13228a9a25e57a9b395d94e98ccc153518da9222caf2ec5db1d9a2ec4294a92b1e720ca9aa44a4a62cd5c8a94d457d529ad055924b515949ca4a6fd268acf)) (br 152 (k 6 13 0x17a794b45e859b7d1b2b55246ada524a9a89475e4566cb69665519ab3cabadea7ccc2b59aac8a8cbc9f51aec2e686a895112b435d9522a54ec1) (br 156 (br 96 (br 83 (k 2 2 0x314a9) (k 6 15 0x2a45aae4d505cd3c531cc774f5666d8b5244734f95e20c9eaccaf6387d2bd564be36c50a35c8a34bd3d6aa36bb)) (k 6 13 0x35c3c875355224287f2358e1c4910fea15a871244a1545411cc6facc89a0eab54b3c234a96793661a9c57a9e41cd5ac89f5194f5265ebb10a284529c4913c9492ce5e286262a52531db6c5)) (k 4 8 0x1432a46a956a48d25c952bb12a92952a7))))))
(br 111
(br 104
(k 8 15 0x734dc814c5514d52116e59d5e59d571b0ea282a893eb72acaf2cee2ff087548d5608692056a46e922d6421715acb4c116b394851246d2716741d6b394ac2d58523527213aca4256a1d7e42a5a7aa389348d2b97852a6b3927236d14b54b494939a886ace4f25465b6725246ebe4a69e2bd2d4c51b9bc862621d4b2551b0b9a8a532183b3c11649ade72a2af6a89516165a5466a5457b4d60e93c7c2a98257d571aaa1b32b0d9d7b27a66cad35a88acdd5814ae62948c72e4d51674d99b8f584accad352868fa5624e96a3d24a894a9ad053123ec2a0ea4ca65a0e641a672b6157b4a4a8851d2d4796d264e2d4c10b72d4c154a92546b2ab0b54d4c929712624ea2dcab28cd6cfa62c70f29698252ae43056ac2ca6430b)
(br 96 (br 144 (k 7 15 0x1d6aa5accc46b14a192b22d5f29093578e65aa6f3d0af9e98a24e53070571ac751fcb5516524a47f3367a4dd1b17244ca494dbc5169f515cc4696e66cf58b1316a2aca72a4555d4892d4c51d4953e8a71123aaad2216a9f13e53adc5153ebb2b25baaca931d722ad9b0b) (k 6 9 0x1515058b133fc56a7b0b0c5355524f98e59d2415e9546d3d15e55b36824f499a9697bfd1b9892f4ce532b)) (br 100 (k 8 14 0x12b49c95d04a0d14cd0c5a2975516a266cd48d99a9acc418e4bd231ba88da2c248c6d0b1b68a2a4c749d9b49098c6c9f41e922366aaa4c79ace4a8a7a50d2b9485b952579235399f5106317b6731e8659e5691a6f3d0e657a5f3310a3288b62a8b298d846d5257972cf042aa52644a8b2913e5295e54b16264a4c709ed14c7c3a528b30e3494a3fa6a4a9e42e50ad8840d84856c442e268a5152a9ad4442842a6b511e6c294e645453db0882c899f1ad316391e5cdd61721) (br 144 (br 72 (k 6 12 0x32e463990659b3c9329c5cb142a59e49c4c499356656925f5150539536373318e196b797a5531d61a8855ba9161e5730b) (br 68 (k 6 11 0xc52944d94a51b1c6d27cb0a36a88ba8116e428ca24d8a2bd2a33cc54cc479730b528851047d554b5294875e8a5194954685a94b616744917502a9) (br 64 (k 6 9 0x41d13334458f2246c596aa30b0fa314ab2ec712cd372919a5290b3309716e9b29483a7d8a1754e2d4bb31cb3a5683cb45e98a3118a1e90a2e9e616b9) (k 7 15 0x41a0ea7294ab28c8596a42d3146d3652946c71b45e98a248da9f2cc5591e5caa24ae522465b9066297b51139a1a5691a6f3d16e49ca497aa2afcce364cc13e528df6f545362e56646d96cf2363096f2919e7f19e62a5247a4e260ab31cce45e1c32ccd2e97b5119613e9b1dd2b586ce48e0f2d19647961154974c58e5452d5cdd616a9)))) (k 6 13 0x256a5c2d1346d3519e6698a3153e594da23e51c4cff638ff5995141d313fc9f2ce93392a2236a3a6634e3d450f48b40896a66a9a08408c2a0cb545a4852d3db1a86a94ce5729)))))
(br 102
(k 8 15 0x6794f1b2364b55218b1b8b9b6c151446cff63a2e6d8a936d83391494c6564088b18433e9231b1e93293674ad524e498a72cf8b8438f65d8c691a26cf63b244c5461fd8e2174b272c78f95e8db4442d5968a6217159ef209eaf59d2b5cb44c90c99a8a52d5454d5a260ce495cc6373322e2a51b4e54945d8242d9226b0b46d1768c9c6498e31d723251715f1b23625582bb9ea265246d98eb9236a91129c91b54cf58a1530721431e368f2e45be36c9027aa55f8da275120f2f6784ab04cb50d4d4e4c533c156679744918a713055218aa9344815c92f33d9250d4d9cc6e6631c2e4a93268650d316094b83dbc6591660a0f5f182a2883aa55641c51b05734f33e1721)
(br 99
(br 141 (br 93 (k 5 7 0x9489199c84429aa27b2456ae4a315f90a2e569aacf) (br 98 (k 5 8 0x59c834cd131227fa9689b0413663a5a26b90a94f5334a55ebf99f21) (br 103 (k 6 10 0x13930da33d4a4b928661a469991655899aa4b91bcc93dc842b5925466aa39164852961d2c9aa4313) (k 6 15 0x44c1a33964ca92874bb3a56a4bfd271812a54b4cecea4a56bba4eaf23ca1986a5b3ebfc5c58e9651d7c5aaaa214b5556be2d62f21)))) (k 7 13 0xc1344c919651aaa8f95151561a4ca46d96694a6ac513d4ad824ac96a9b49688a6d26530b0b316ac6a7296a26522ce165dc5ca19375b91e51937658bdb08b52a67226cb929a20666a88af9eb04a7b2d8a2ec750ea8f1bc959a223cfa8989f284972cca35cb041fc9bb797f5bcb3478a349d3eb717f4793b4cd274f9434eebecb85829e89d345fcff4394b0412f434c53d60c2cbb8b99f21))
(br 96
(br 147 (k 6 14 0x2ec2d4bb9ec5c4bd76bd344c515f5d9a32b0b7d54952d4a1ac2bb94859ca58a1292acb9a7d35455d56b28aa4d84a2cad3d85c851f) (br 144 (br 133 (k 7 12 0x1454a4b791e1af4341e9e2c34f5ad6f45f1e2769ed3c7f63eae972ae4b952a597248a8c948aba7b854296a55d8a0c56169ea1a636f57e9a15cb7abec5b096fbaccc536521026f1fc9f42aea5d4ea2ac5f57c205729f628a1a9a1fca47f5bc9127d2abb) (br 153 (k 6 12 0x1852d45ed854d4e4a187a586964b895548a6a14b59ca4c53d4311b3994a6e5c95740b149494d282aba9b5fc295f58557e2929da96f2525c9935faa9395a98f48c54abd8a5465f1b) (br 158 (k 6 11 0x156af1432ec3fa9cc557c5c5d8bb8bb0c4a96a629634ac4ab4aaaa8abb29c48d1654b155e18657a9d1f1b272b0ac68d94b252af46d8b13) (k 8 15 0x1262a6deaf2769709cac34b49a8c7f12e152af1fe8717287070bd5dd6ea88b3dbd8f5fe868b955af8a59535f958a8d556d2ab614ae5f1b06d4b6de5bd0a5bd6a4a8852d4ff632aaba8a1a569792fcaca52a4a68aaba9625ea8a5497abf5525f458d84ad44a28a7b2a955165307b794f4dd611c555155a7ac3432a62ebb12a4288e548c32ad6e2debb2bc59d7f57e8657c6f2be562a65f1b948a98ba9c55854abd5f2472f8d94f8994b0aaa254fa5c4d0722ea5aecaf8a95798f20cb797c6e520af94c1c2be53132266b8a957c6edec5)))) (k 7 12 0x4b52a6aa8b2951d3d14594a82c528a5ed6d556a2b88afca494b1459ca1d7e536551e9622d674dd579e8b990661ca53197cac2a451add4e4a53db3a664bd675daf44a49cd0e964a57b978605314e55f439e92f4b49ea5f395058b1725eb3a562d4cab4a696ab513553912b4594a7ad1)))
(br 92 (k 5 7 0x63d492936704f28f1e4cc40a8ecf21252206432b24317) (br 100 (k 6 11 0xb795d452959c585534945c24692a0d140fe9b2bca534e91aa50a26caf30d6e33d2f6587f4bd472110e679451b6424866a22e2f39) (br 72 (k 3 5 0x544c54cca8b2ca3) (br 152 (k 4 8 0x9984296e65aa549a8a7b21) (k 7 15 0x28f692a2b54cc97d1496ac26ad24a2a5b1702dd5e50d2367cf49ea873310e26cb72e91b51548b7152931be524a46d2d45196ea927a6916a34d854da48bd0e2545291950a5196ea93c8a8a672f25299d7d022145867aa89069496e659462f4a542aa513211295248508b4ad1757abe214cb67aa48190d042bea0a8aa919eafa2e42a4a6b39)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3.main
