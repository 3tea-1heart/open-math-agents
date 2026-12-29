import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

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
    ClosedState 116 238 (0x2000100081400000000000000000000000000, 0x5c760201000000000000000000000000) ∧
    ClosedState 116 238 (0x8000100081400000000000000000000000000, 0x200005c760201000000000000000000000000) ∧
    ClosedState 116 238 (0x900081000000000000000000000000000, 0x5c760601000000000000000000000000) ∧
    ClosedState 116 238 (0x4000100081000000000000000000000000000, 0x1085c760601000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 83
(br 135
(k 6 10 0x62abca1a6a5bc24b90ff13e7a20e5b9a47f9080ba0eaf20f093fd2a21270abc9584635ae6ff97aec931c24a8e1458a5d0cc52dd6713)
(br 153
(br 125 (k 5 9 0x97212989c22fe76398bd7fa8c459b69f95d9dadf572127f9b72f) (br 109 (k 5 12 0x2329aabc2f4994eecf3f0b39da7c5e9332f25f9715ebf1462e57aa69334f4dc53d471f) (br 89 (k 6 15 0xa32327b14ecea3aaeaf17c4655f8f09528d76458a3485599d8b7c5cfc8cb165ed9b62d6bb1cbc9f11752d2157b1e9793f0717645cdc4d546a5a5f1f) (k 6 13 0x59d1fbd9ec2bece9f9fe4fe9e8fced4b15e3e97a8b1c245a331717a6495e9513226b0927a8ea6a5514690a5f3f2bd7a4851929e83cbcbf4588d4645ecd52a4653e47d974dd07255198baec93))))
(br 132
(br 93 (br 165 (k 5 10 0x2cd1f65c9adfd4f05c8fa9e599ec59cbd070e18695aae8bd264e18ea9b43) (k 8 15 0x13628cb75fd079daa6a19fc2a36754dfea1b6627cbca19fe83a6e5a55197abc3da0e2fe83e5d7d909436d9075f8af2429b3fe5f6f12f579432dd074bedf932de598af53db64bd074a9478714fa18ff1fea1d9d4629295ac8a32dc2fd0db616e5f526421ed7e50c252cd152fc5fa6cff97cfc53d1fa6935bf9354dd31ba88faeaa3c98a6aeb7323eb33d84c57adb5b89926d3147c90a7f732324caa270ace5e2f5172ce0f63)) (br 87 (k 5 9 0xd62d9193d8911f5164aa8c45a2a51a7e9b2869aaa28c935545195f972db20e70a6a36e32b3) (br 159 (k 7 14 0x5b992db2cc2a8bd53565554419330d4750a254709b69aa8661066ba16a5c96685a584b53c41cec9e08d5e95b198aa8c0fa41af45e972649dd2145c955191950d661362f86a598fabd6da5c256762dcc92fd436d8a1b6d06458db4d8b92d5f67f) (k 7 15 0xdb12e6497222d6689d2c255fe5f99e1367dcbd1f3fccf4b8fb36d4b2977912a413f94f4bd43278ff47ccf36c67a5ca193f2636c5e95a6496a7099e59d2cfbc38ff4bc6d906bc895209fc9793ef6255175e4104fec392a8c8df7f63cc3a334f1f6a5cbccf082bba9e378fb52e5e6789c2557e6d94b36e5e2b4b567e4eaea3))))
(br 138 (k 7 14 0x45d2c2fcdbb1b3222cdbc38e1476eabb07daf50d45cdb0d248a2ec622f32386eaa31b658d7753c9b4ec5fbfd76041b18b6bd4851736c70acc1f5024693264943992ae2da228b519544ed364698a475229a89aced4a8ca9e28c9b24c5186e2fa76b370841936c5ae6a7a8cfb7fcfc485764996617ebb24c48a8c89b6cb32866a434b33171233c5ae7eabcec28d7b4f3fe3228c1ad46bd2cdc2af) (br 159 (k 6 11 0x2328f9638bb8429adb8ca2ea584ec657f3b3fc2eccf2be9e14faa96abd1369933e3a0fa5c9374d2f5654351d9d87b2dd2f0f6a7a6ea31469b24dff21) (br 165 (k 6 9 0x2c69dc5d110b39aaab134bc25ebb28cb3a8897aecb344d8a59d4f2d7139a91d23a8ba9e89abc36d4f45d5e552768721) (k 8 15 0x22698b6d1145c5ac8b26cdbbea5e22c847f972308e613aa4aea4caf4b345cdb9c9192764d9b7353146dd748ba56599356dce55e4bd8c4d8db3fe725bc9326cdb25d3957d44a88864595e9793b8c911c38db44517b196312e2790ca1a76254b3b5937256ba8ba9eaf0a52555e2789b3fb568b2762787fb19179314a50d2f57883bfc4aabc9ea951d45dbe42bb2c6709676452f8ca22898a34ec9b36c7f25c57aec2aa5aaf49933ca8cee3ab295186de45c94a89e4c5d9b689cae4357)))))))
(br 92
(br 109 (br 139 (k 4 6 0x1fc5f95f1915e8d50cc5) (k 7 15 0x27f0948457ccd030fa43d03869094c64a25f094cd038e9d4a7848872abee428e849aa8ea1e24ab884aed061247cfb999094ce429cd349fa06a0a7229abeee4328c23ee248129b4184881d5caf52d3f4e64a2bd4f2fe6617f034fd337dcec5ba4a3f899a447d2355e2bd0f4a95a2bd6647c42accfb2129c9dd46bd)) (br 89 (k 8 14 0x9527c5b84dd75a517a67a146d136b59399c4d92a45ccf0dcf227cda5ac0c428aea1a3e9e52a40d275093e4d89f2249b5a9cc8b839708c54f92f4856e0d6672433f4257a49a5c42903465214f8854d83ca052e534e1498972324d99d094aaec90a4e4f5199987da6c5b9376312c7dc9d3b50e7e29b57504baa3a99af65e18c8ec9c9dadd194f9194e42dd128ccce3ea307d1e52e4d87d49893208938991914c9b5189ea1a958f45e8fa50d745057a86dd43a9b52aaf) (br 93 (k 7 11 0x146408db1710245cfb93a42878db0d14a4997e4895a4ece14d8bf51c0c4f493c5d0d4aeb6908fb41cfe26d273142fa0ecf26f3b45e064853d8ca7c7da1249490d34c621290d347e425278b92149d9e2146d0da429f67695) (k 7 15 0x4e5171c25ea2f2743c0bf5e92b09494b54dc2c90a5e9b9362125aa6c935f8bf1cd0767c0c4fd2149d335ea1a4fa0640d171063f8d23a95abd27c45c7727cde56c9f464c25a9ec40942319264f92a3521a8b96a89085a149b2457a4f90d7e136bd435172549f57a8c81873117b1a172714649cccc18863f92651c0d7efb))))
(br 80
(br 149 (k 6 10 0x2bac71313fd8f392ba9cabd4b2733f27e232b35792e7dc542bdb644d670f0b71cd0d8ea9e5f91d4893b1ad364ec67ad49b31cc52ddc303) (br 201 (br 87 (k 5 13 0x18e4aa8c8301d4813e932a32fc79639169b27c5fa865ba1e89b6d07) (br 91 (k 4 8 0x44ce140eba7d13b519b74f1b7331368193eb5) (br 90 (k 2 3 0x7f9c2bf) (k 6 15 0xa322c9f24431dc293a3a7fa1648527898c722d2127d3644db649e06bf09b5fb3c4752144d3149d367f8fac9063bec93c2d035f91d44db6c50ad6399ea5)))) (br 188 (k 7 12 0x2bc8389b465439d9f4910ad9da944fd6663a2e53555576068787d2362ae118e9093eff26ab2aba87a2b1321e5267290cc45189933c6157497578cf638db4852f495414d60653c26d7f039f88cacd4f2ba81afd1f9997b314e14d62b1d) (br 58 (k 7 15 0x36d4b4851349c2ea979b70316b2124f154da671d12149d373110316b214563a98831c3390a6c959388799c43276267d16683906898b320e162ccf62429ca2ab307d5184a5f8f292b1c9f4d8a1cc51d6dabc3ed8e475024a93eff13f475254550d599133ee2e2ccad434b7316064a90b20c9b63b844f92a6d86dafd8e6790d2358a254db27d5e91) (k 8 14 0x2669389327d8e49e06bf093afcc74d8fa8b8e6c917e4b9b639b147099eb513950445a77151edc222d0f898e64547b4dacc7f9039d9c2b7166899134d8cf859b6af1158ea627f8b31229f1667b2627d8fa5ba343ea06762ccbf314c72dc8d708e1474af26c654549167913234c98b857c74914c513052c0d334563a31551989ff4d17e5796e2dd665acec4e48123616a8a32cf45c6bd9959a2e53559435178a88aacd179c8b531cc52de0687b841bad)))))
(br 95
(br 87
(br 147 (k 6 12 0x9b42c486aa9aa7e86a626392aa313b5a8c209d324a89b42d262d4c93144e44e89ab69924cf6b345c59a2ebb) (br 138 (k 5 9 0x1c5b659af53b45c5196a2f566e112145d7659b144698a3c95b19) (br 156 (k 5 10 0x117494ad274991c289a62629fc5314785ace88d6c70a9b2f17a5693b19) (k 7 15 0x5a44bea2c49c253c932ccbb0877f44e6a85d2cc72265d9b68688d44e6b6f13124d475bd3539935aea9644f2757262598b31cd1622c99244d649863d7535859764650b6dcccb5a766da165d859d74a31666da16612cea7d2c3dad697aee133f1466b52b9e8469a459946954649e28cdb24ce6296951fd35464c53094d45c85a657721))))
(br 127
(k 7 11 0x39a164dc8486a4215c6b24eaf094e426ce14d5464e6174b26aa0a5e9ca968a89f90b1c277352dce1518bd4753531e173306b435313ed464e61727099254c52b58e4d53e1364fa64c52d64224293cbc48a4e9586a56bb)
(br 112
(k 7 14 0x6386d4bd7645acc3a90aa309359a2eb5117458ee40a34912dc5996ec502aa04691d423612188aa33a7e5910a4d905461c56a16aa322c712252759af41668bc25762728ba59172f4b328e7e2ccbd998a32f449ace4ead11622c5e91b0951842a66a39f8a34c8a34d87f56886a6aa34f49ea6448ab64e95)
(br 132
(br 57
(br 201 (k 4 8 0x1f63d936a32dcbb2d41ed2a9f) (br 214 (k 5 7 0xbd3249d244649c44ccf6279225ea541ea325e89f24d6a5349145cbd4e89d2059241) (br 32 (br 90 (k 2 3 0x9b27c93) (br 100 (k 1 1 0x9d) (br 78 (k 4 10 0x16e419264da963fa4e451f6499366d8dc29) (k 5 15 0x27e770d1b5175340f6678a217a8d0d1950a638da4492a4893ebd)))) (k 5 10 0x14d4eca6a5e92a6698d458917a9d99e8bcd45e8bd4cd2b1909b81946b7))))
(br 52 (k 7 11 0x46922234bd4aa8cc9048902a35e926b706d4352a224955eacc448bb4a91a534cf49ab4599461f659af357a694d47525c19224d51d57444883252557a8ba7438a4e0954da8c9d2b47113a56c2d27c99212550d2f48299) (br 47 (k 5 10 0x81a4e898f65d926ad1f6939269d2dc2ec361fc6731d3a2eccf4196e9b) (br 42 (k 6 10 0xbd24c992dc9f08293a742de1a275f68f8a697a4ea8cfb17a3693b2733c829b14b4ccc749ca643493bed678188fa6d512dc498ef2797a3393) (br 37 (k 5 9 0x11aad24c5e9029511a49a7446a7c40912488a24e96a204910fe895e99e9b) (br 32 (k 5 10 0x42c711fcb709516aa697a4d275462f51f1b49d7d831a765e86c5aadc9d9399e9b) (k 8 15 0x49d1317663b424e96e41a3e9b0b79da4e898952d491274429024892a204c72caf4cf4deb45ba26858939384aa06a30ce4fa968b24ec71325a92abb4de4c3f96e85a262d49d244951228ad3440922bd33d377912a5a859204651bd7a368bd4e8892d4713249dd6871bc864459066d976499324f96e22c2de066709d244cf2731c3292645906408d6bb1fd362327689a4e5b8b44f96e2f49933cc1a2a488595e99fad1766391f1ad467d8939399f9312a48a9a2557a67de53637)))))))
(br 137 (k 6 11 0xc74f42458f150c78ad5c4d62b4b0b553d3626c9d1a5aba598f2112a498791cc7f31c43166674d8b748b564f53b27) (br 142 (k 7 15 0x42d3505d24d5a4f9465bc0c4c9465bc545dc9c5d90713b251174f0c9459234114c6f2d499818998a8a893ab52664e9b093569325b93a13a458de5a933032ec5bc55274d97c519329389d20e27b514fe4a28e9e298de4cc0d274d9a44fa2a939765182764a1ad165ac0d1549d3673) (k 7 15 0x9f2dc85a6ea32742de3fa2cb510d50519aba979920eb7d8ca0a9e7dd445dcfe064fc8b6662a5ad5d53cb5908d0a6a9ca328aa7afb1229ed04576429ca828aa7a990aa4eaa2d493f27551acad64e9b16e2dd259993d1161c4c54c96b214d886a6d554f64f31)))))))
(br 98
(br 87 (br 137 (k 4 6 0x24293a6c4e94a45acc3aa4d17) (br 133 (k 3 4 0x49d390794aa3321) (k 6 15 0x4a97a534643cab411d24cd72f8aa7e9c8b390893178952cc8e1e5212544729cac4aa0c22d172cd1d90a1f070b33ca7e9392a53e429b))) (k 8 14 0x1fc992b42b53641b1c14a98a6db6972269309d4d8db2752ebd022d512755750d079da62a56da7c469314ecffa6a3a11649a0f2f52c4ce628eb6d5a13b8198e939e54b13245c8490a4e954d8db06298a553ebb2068594f4ce4213652aee5e2671d29e99a9499cc5b649e26b704da2b2f36d332ba99c863a0999793e9b93a621331d133274ed4a47c4c9372f11f3cd2c4cd2797a966b27e8fa4e957091f43e26b3))
(br 89
(br 137
(br 135 (k 4 5 0x4f50d277352972714ab7) (br 143 (k 3 4 0x18f154e54b) (br 151 (k 4 6 0xc755c9ac24a4b1626b095aeb64d5f727) (br 103 (k 5 8 0x13684a2ab1abd4b115518cea1b1c2bc791d54633a8727) (k 6 15 0x115424585575ac9cabb1c465354f642b4ac642ebaa59359ca2a08faf4de4eaf09ace55ea5a2a08e9babe4f8f2964849ace515578b50bdbeabc759396f7f27284a2a1ec9b42e4e5f)))))
(br 112
(br 74 (k 6 13 0x10352d3349c8b25e81a4e975fc5f05e99a173f232a0a4eaf13313d51b792e97a7ea5a4e1d52f17e06c7266a593363c7cc58e622e76b1a4ecf) (k 7 15 0x11913a4096a5694b6f33c4591549cb3a4e83d2d5e49cbe20f4b49d9e8f9aca8a7226c978184b1cc97a589712e662764e27497578732bd272788915e9b2949920482274ad294bb2f08b408fa5694a4e90d4c85da6c4b49d3b03c4d896b1a761f2ce9d8be7e2773f2784093244a6d6312c4493227c9e5e264b52b59e2b4a52749957a8c49884a4e8a8eb0d2d55d0e26d16a36a05324487d52893a06c72dd3a79))
(br 132
(br 74 (k 6 11 0x12728c8b214a6a2ecaa5c5292629ac91e5413a90b49d414ca2ec72161618ca164dd34fa9a91950535568ad2249b86aec49502a68c21674bd21349134d59434cd632545194d682bd) (br 109 (k 5 12 0x13a44a8c9b17a278be9fa5c8f97b0f2bc57aec9f17a3aa645ba9426d5142d32c9) (k 8 15 0x14a2d1925a98ccf13f55e864764e85a6442ece43e868fa0e21b9111cf243c6f33caf13a792094347d0727d2ca4a1aaba2aa0a6a296aba9ab2d249396ea1c35030ad25d7b35358bd204af1e4c92b4930f2a1aa29926a9d2085f132732bd2727cbc24f3750f06a585bceece18f4342cb729ac8aeb198f91fc78a51a51fbf9350a522cde2ba6d19136ad678a5a82aba2a52d0355cd62dccf42a6c9aa1b6312c8aa6b27978ad16e7d1cd3e08256a6a632fe23a6e9b42d1957a8ca6a2e5353b5b90b22c9b33cbb4c89baab275450b649595d5512a2a1c349d33a81d55654d56a16c7d5e54a1444089ab54657b21)))
(br 142
(br 87 (k 5 8 0x2d5412975d24e9accc4bd794c92f5aaba99c8515) (br 82 (k 4 9 0x2d49b4f96e0da3f3b24a90b3c85a66a1a4e99) (br 57 (k 4 8 0x12742d4346497a2a939252f93e67a3e9b) (k 7 15 0x13b25e8c99f6313a9fc9c116bd2ec4ead4993785ead5252665e4f99e8fa6c85a860ad37a5e4f99fa12751f4d92c26d325a90349e8226e4a49e66550cf9ea5e9093d133214d9b65f0794ca4a232bd324991e48b274fa69))))
(br 152 (k 5 10 0x42d27276b732a31d774e54ba192b858aecf53793a6aaf1b61324adad5d26ab59089babe4e9b) (br 87 (br 172 (br 147 (k 5 15 0x10d2d56b5041464150f5e87ad6b7a5e506fe5048ed6dcc99ad75b4dd11) (k 1 1 0x143)) (k 7 12 0x9e9b65692a6493b1924287d0c5692a4e96b3513d27632a508bd0d399e86b0a68cc84951772f2d697d6cbe13d1572a52ad4cad7541bf9814cd41239214f66f270c9276329a94a2424aaae97ab65f2bab5a837f4de4f63)) (k 7 13 0x14d2b49d4f45693a9eaa25550c3e8a692916b70bb1ac9536d4b8f99e2ed3e9b3061045a9f72f5e83a99c4565e3a9e5514c8379d4b79fa764845aa827dcbcbe27a7952d210fa954f8aaa65416789d1328b917a8a1e33d439d84726f5a5bcf54b27)))))))
(br 74 (br 86 (br 100 (k 3 4 0x29a4ca2ec7) (k 6 15 0x26681a4e0c28347c81c1e125053626d16295272f5177d8a51a4af4caecdb2749f282294691bc9945c7527cf224a752f4ca2134d2f632c724ecf)) (k 5 11 0xba93ebd0be998489993aec5ea06c724ec933ca5)) (br 86 (br 109 (k 5 9 0x9f035a6e0699c7428c9b2de76a510787a673109aa331553d3699abc8aa1f13) (br 137 (k 5 12 0x135045a129b6392657a325bc545ea2f3917a5b8ee8b851a6cfb63c9d0f) (k 7 15 0xbb2dc8b3ec4d90949d357db1c9f070cac774c57649a9ea1a0e40d365ad4331ca1b3df73d035a8663c7d075d92615ebd1075da2c9f31d3681d2c2061acef2b5bc3b98f1f41d76498838631dc9ca2d2b2cb0335aed3610d55e9e989fe93aedf72f0831ec7f1dc3d8ee915e84894afb47c830f6528849a57a9b63883037af50d18cd23ca6d9e27c2713cc922cc718e45a6d5ea3))) (k 6 13 0x11524e9c8f29e83ba2a81af546bb10949d0351a262f93e28d76c733c3ca5e5191ac9146a523e9c8f29e946b5)))))))))
  · exact (br 125
(br 89
(br 151
(k 7 11 0x4394a5cc5d134150d26b0911940d099f8812546d8b892db59960d571e49fac29dab30986e4481a2e3c93a4f49ec650345e7e13b35849645bc432ee2e81a12273874261a2d655dbc434cf264d50dd08aba82a4c25175466273)
(br 171
(k 7 13 0x5649552d130876398342d3351d464be3c44d3a4f6a244e136f2124eaa24f513b793c8c97c5750d5152ba392b9d9094566a1cc9d8bafc27a792064e926bf31cbbcc85fd1d332eec64f5830b586d64b9a8d7c86a569aa76df)
(br 156 (k 6 11 0x27eb1d64509325693a70afc9faa2b18da5561a4371abe89b4ec144ad0d82a2f3d1054d517506c6277560ceb51ccdf28c9d13f0f13) (br 146 (br 78 (k 3 5 0x5753540c9ac24a5) (br 132 (k 4 6 0x60d4b2769ba6759266accd50b) (k 7 15 0x13b45d2b4cd314d495a6b475554526e9aa8e9ea8ac8886abb995153d456b2416d28ca827922e63a069a8acac33b4d5314dcccd1e1a5505db842d5b48bcc545438872a8bd4f4be17ae1348bd4f4873990d4ad414d5034d85ed65735122a8b8b91f42ecc7b9b475d2f60a15c5ea65462ecc728c49a1d7e595474d67b3f))) (br 181 (br 140 (k 3 4 0x13d27b3f1519ec5d2b) (br 62 (k 4 7 0x105455095550d21a9fa568bcc46fac64ea7f3d) (k 7 15 0x89a97354150d2ba86b42b4d54aacc44ea7f3d21a8b98b9aa2a82a8a45d139e89da82c8a1cbf28d134142eebe2bcf76a2f0bd2a977164e227b155048acc5454d90d5ec5d3484a8f29b3993d2f541708671e6264d50543531515724e886abaaacc50b4d61249089d7d8b9aa2a829512768a2c69faa38b2667b81))) (k 7 13 0x13560d091462e97f15435134145ea1a58da714c89dfc9ab7c8293a5ea1b932f84f70eb193a8497f52295052e49aa7b6320aa5cfc9d426761be8fd8c82a7509be91727e4ed144eafb055544ee930d3a93d27a5ccd6a361))))))
(br 93 (k 7 12 0x2c681a870d1f4bd2d222f639896345e2a4c51519931454aa2eec2a5d690cc8bc54f284ea4a28859269aa5ca5454f228d0322e97d0e7e4d50b84c948190b5053545d03b1881d8caa4d52f84df4524868d282a26d237d39c29053fd2fad8a4a8d2f28297c0d439f89597b0b27aabcd5174be6351) (k 8 14 0x15b454a522f2f44c97a0a42d0544d2f4a93eb90e64f443cbd2e4eaf44fd2b40c9f4d972b52668990d26689ac695cc51545ce62630d1273f1563bc5cfe1273f56e06bf0875e94a2f572509332744fa2ea497a81d6c6848224532a4cfc524ee4fd7a264c98b93f311224dc557ea3056ad4958690d5c898c3426a97a8cb1d1e1b3f5f93f28cbf2d5562ae562ac8aad4c54153edf1434cd0344d5a40cad50881ab49b27d7a528e625d151ec9f8952f53d98a2abf28442d35c591599a2ead2954656458d46818febf41481a869b1363ca2a7321640ca39a8968744c28e8e85a6b0929556c7)))
(br 89
(br 137
(br 132
(k 6 13 0x484616835d54c98a930b15ba4ab22973157559554ab5268e9ba2f0d2828c9415be9297c542b4af4ced6a494143e5f35)
(br 87
(k 7 15 0x15b4c44c91e499194a8584e663a643c93a40a6c3ea5431a0a93df8a1b53892866b487aa5f0fa274f6294992544c96a9b2f90e254870e90d26cbf464679309328c19a3c8c9aeb61ac358ce962fc4c97c4ca0b7b52c493d8a3abb0d31d494845acd5362fcad26e177d2c28c961466422756d0fb5d134a4ab68a2f5414be2a4ae0a2d4df45e1a750649f5369597e8c8875693aa12b68ca570f)
(br 78
(br 154 (k 5 8 0x1bf770955d16a55a2e6f9cc6916a6fa6c55a2ea5) (br 130 (k 4 7 0x28aadd4c7b2f4afa1f2b17b17) (br 158 (k 5 8 0x292b4ad4c6b0ade96150f324ad492aed3410e652c5d2f) (k 6 15 0x4651116a99c84958b0ad34144490df591cc93345d5bd592b2faace14955c521deb5a5695b6171b45232505715268b6d15f3e9bd6648be155ba29c35d))))
(br 177
(br 33 (k 5 7 0x519be39d2c49a063998e2dcac4152f4c87da092b56d4b28dbe9b) (k 8 15 0x7d2733d434958e251c934ad36ad89b55a5eb505adac574d95643c57959cc2dcf61322bdad5b4da8cb5a86b096b57d4355e8e978df27b3345e6a5747d2b5694f515a0a322dd575bd43a494b4d517909e4438be3e94a4d87b56d2f2aca526d6a2ad2b399411574bebe55d434be673d46549484f21f1364bd6a39941525213c8c45053545d0507a34a338b28f5b3d905505352826f07a97a06b523edf2829aeac9ad6d365ad3537d4350517a59335050545e5655))
(br 60
(br 213 (k 4 6 0x2b76b34299d851150c4d6ba56a1a50e7b99) (br 222 (k 6 14 0x2427d1b4ad43437d17c5957999333d2a62de8f99d03b59465bb264d517bf953889be978ab56e8787) (br 231 (k 5 11 0x19922eab26ca3a6a8bb266fafeaba232b3268a957508ea87d2c4af0f0b) (br 204 (k 5 8 0x515155b43ed74b0a8651eae97cf45b66a829b4a2a6aad2929aa430d) (br 81 (k 3 5 0x3596e4dd050b) (br 135 (k 1 1 0x12b) (br 129 (k 3 4 0x28697cf50d) (k 6 15 0x2a6959cddb4ced6c9afe8899cb732621af664d372f50c5fd93444ce26e5ea196ca1aa6c5ab695a96df))))))))
(k 6 11 0x2acba4c9129ccf48bc3486855df52b1365cea5932d89b56d2b42ef64f4ad1f666b5099254d61d93655a167307227a82a3))))))
(br 129
(br 151 (k 6 13 0x47b2ed7b4267a7e17c8fc5aacb4a863b9519faec4397649b0655a7e9b2d33b2d69f96bb993f5eb077f1363990ebf) (br 95 (k 5 8 0x13755c14e4a8496a475414ca6c84a66679ccb5b2629963426ae2c757ada6e87) (k 7 15 0x18b27e6791f5b21b3710f28d434fcee2be67a1f732f91e2e6cf67c8f5bd0fcbafe2124ea3a999ecbba1f8310e67db4bdad8bd5066e2748ea1a790f24e9ae575919e576da2796e0725ed6d414ad43c38ade1f5622e9ad6c92a738524aa0da6a22d55d506c615fadc74ada871743d3a2bf250a1b597655c5d594d5479fcf458ebe1512fd7c9eb78de8795f43e566796f43ccfa1a6f21)))
(br 133
(br 153 (k 5 8 0x43d5f2bc82a432b10e5d8439ed5e4796e51afc95aa684a9337) (br 132 (k 5 8 0x4dd314d45666a6398ba987d2f643250aacde96aca435712192a9361) (br 139 (k 4 8 0x98dcc27f8351a6aa592582d6c4ee0a9a94b2b) (br 146 (br 87 (k 5 10 0x1734dc86a6eadafc5fd4556d375fdec56af45ecd45fb172108f5f9912852a909475a5374e60b2b) (br 78 (k 3 5 0x3797e51a6ca5) (k 6 15 0x51d2b55d53484add2d355142d57b1ccce879764b96e51e1c1463992e43a64952d4b9868bf28d2b56a6a26c5f1a47326a87ae97a5163b51))) (br 90 (k 6 10 0xab5145fcce2ff2651e1c296f656cbf4dd465d8792752b3993756d5f6b07b13e7ea9a6ad7a571126e95ab757) (k 7 15 0xb98cf4c656adabdab2573f105285559c8af276ae242af23aa2cfc9d28a9fa62ada56b0b0351b589ba8a98daf7e4e505151b5a931dd8890a6e98dac82ce74620a87a4cc92972a992fe8885153267b58995196f87))))))
(br 149
(br 144
(k 7 14 0x4345d2f49d292b8aba5749fd977a7d17a4c8fa6928eaeacb4517b3116adc89d509935915d2f68ed0ab2b92a2b193b5309d8bc7d4ce7aa51451f543ae9455a95d17b57b33599283e97b252d57299c141f6d654543999912d5bf1d)
(br 95
(k 7 13 0x13a4a942df264254a1465be852f6b1a961586e4453551c932dad46f8cebb11e4cb1c509364a89b3d926264930a2754ed1eaf1264c84ab7c6f26536690f647862942df1bcb54d9cc49840a924161a551b5324f52a628af5697a2648f24d6ae1)
(br 130
(k 8 14 0x2ee7eccdad2524a5fd5f47f0e18f6b306a5dfc7b2dc4f99f9350e7e272992be88a3eb5b186f16b1f4ea6c2758a6785d1b47d2751d5a847a747363849a64895db84559364297628b5d4750d4f4f226d6a6350d2f4aa4649ece6c6095c68ab251564ba86b509b2549792a76bb9fae4b0a8a9c86f24c73b598361c6b27625a8e8886b4994cc18bb359276bbf87d5ad3345c2928ab514cb5a8e9916a298e24ca4e86132509474d9265f272b5e5c4e9265153250dfcf614c991d50f4ed1eaf)
(br 158
(br 74 (k 4 8 0x2e4b5a6a52c5cc926d47142b49930d) (br 46 (k 5 7 0x16e23c932aae49d1024793ae130a45ce1999334566aa48faa5) (br 39 (k 4 6 0x4ecb5aaf1d50c9aa770d14152a6b0f) (k 7 15 0x504df43c8ea1f5103ea7c6f26d024c89b3d92e49abc578df50e3a87a74708fa6494a4d5722b2a8c956b292a8d5d438e8acdad57585258a89de1dbb284b7869352949aae61e790af8bab22d4b78e89d9a8b8a4acca931d4350f1726494b1724a8e92f47332d8abaa8cd4f22521e1a4e1296a24e957585432ba5ac351743cf2331354756a5451da091523b59135ada7ec2d454919ea896bc2d04f241))))
(br 156 (k 0 0 0x0) (br 74 (k 4 6 0x24b5d274bd15992a630d2825099335) (br 60 (br 193 (k 5 10 0xa0a6f252837f23b4324a8aa3aa0c444451592a8a2229298d4957c38aaccf8e8b4c949dd461b59) (br 200 (k 4 6 0x14123b455445ae3a92a8a5168359) (br 207 (k 5 8 0x505255857f55c4953b43f3233d3bd5897a8a7f59) (br 214 (k 4 9 0x475255fd61445375a50f1358895192ac34b) (k 7 15 0x1696953743d410992accf8e9414de2287a2a50d375a61a6b1474ed1552535b88e14eca64d525348e14fcad274a555867c751fa293c5ad11496baa1a1e3310d6f8f6479371269993e8f92945436c25758737d9358efe2bb1d43545a18adb7d3345eaf4b2764ecb9276af4fc9e24b5d50d0f199114eca0e6487a229d35850c750f455254450d24b35a5f24446825fd8f5debe87819e4c7543d252fea1a5a33bb))))) (k 5 6 0x45d0f47c6fac2a1d44bfa87871414d55fbfa6eaf))))))))
(br 153
(br 155
(k 3 5 0x90aa70547511)
(br 161
(k 5 12 0x6bcab478be2adbe4fa1e4754597c5d7b2629ec8549)
(br 143
(k 5 10 0xb9274a0a8aaa9259d92582d4d490c3a72b1aa287384b0ae6b33517e8ca0b21)
(br 95
(br 197 (k 5 8 0x58c5d86e63a1cc3ac6732744bd7badabc8eab709) (br 203 (k 5 10 0x8ba235161d631765588663a1c8e9cc9d15952d2fad976af2b709) (br 209 (k 4 7 0x9ca5f3b6ad4b276bbaec5de6a63a92aeaa75b) (br 215 (k 5 10 0x4e546c99be97cedab1beab2ec2ed0e8e93a8495f5b) (br 221 (k 4 5 0xaeced7b2eca4b56a9abb5b) (k 6 15 0x4c4872ef3eafa775122fab176b7e1d6327428f3e97c24a5af69d976af1092f5c2574c72ed0e6ad5d57d6c2f5c23995fc7))))))
(br 197 (k 6 12 0x4ec55d2fa5ad643d7664d9f5bd6b4bc9f9d957971214f6c2aba224ecab9792f2bf8e470df27d0f5167a37e429797c8ba6a8e97d4f551525355550f9792fa5a0b5b) (br 203 (k 6 10 0x67c6fa1e97d2d7b2d687af6bb15eb5a1e8aa5e4bd0fc9cec2f9beb7a5eab16b37e2e8eab25bcdf82a965453554d4997a1f5b) (br 209 (k 6 11 0x1ec732e5092bc5265e6f93d4152fad8b656cf656f5628c57d6d0f5d8a52bd09bdebc30f3b24e7aaca0aa58f68f) (br 215 (k 6 12 0x5250f272c98f6585932fa1e5653528dbe97cec90abb7b6ac978f6b79bed5aaca49175755f564c3a4b35475399e93552466551bed4d0f97a0b5b) (br 71 (k 4 9 0x5295f3d25463a1ca321f4b17305149bda1f2f) (br 47 (br 221 (k 5 7 0x45cc9ad33b1bfab163aea1ebb5ec9aa9297a0a87abb5b) (k 7 15 0x45d2113a49b7caf2a35f4bc9792c97cecb5aec5ae5e4faac8c95b7b13d6f89655917484484ab3392c4bd7f3ebda1fab22e4d73eae917565116fa1e8294943e5f5b18f2b735485499e89dad73d1b51d299354bd5bd311d29a324bd5bc7)) (k 3 6 0x13aa51ccb9424af)))))))))))
(br 161 (k 5 12 0x21d632bc0af9ea3b1754d49208bd1ecb6a2d6c8ba423270682ddca4a8b69) (br 155 (k 2 3 0x1255ad57) (br 143 (k 6 11 0x67d914154b09526cce4fdac2f95a5293e7b27ea2b0e61ee62b4952fc2e1cd73298672fc87d1e9c295328ea8d5324282a965f946df) (br 185 (br 175 (k 4 5 0x17f27f6b35ebf97edf2d72f) (k 6 15 0x57486a436b174a52433519e5f88e61d3e5792e23adf43ccf27c472bce62549b25caeb7aa627504a0a122fa9fd8559ae90d4fd5db5890d64a56f9044170e5ad359faa345)) (k 6 10 0x2433d15f0d2b45753534a0a9c9491036b0d2c3b25592970628cdf4e45fdad57d195722f2f09c5b5bec64e52f37ea75b))))))))))
(br 93 (k 8 14 0x5698b0350c25e1a2c94a27ca53ea625450d6bd434c49ea966fe1caf3586b2543b9274b5690529ec3b5e9b8e6a9931a1a066b62cac48666a1a7e858ee50c6b26290ccca3286519dd7254c4aeb34318e5eccca356c7c8691f4c482a430d10d6fa5656434958590d2d5098186328c8fcec9350c9e92a49cac97c0d5a2774310595a9ea1a627324c39c2d0362a6c31d179889545d9e306a354e7e45c9f22e7321a8b92aa39d87747c732ae39d4cab8be92a4e5610963a568bd6d154c666063678da6b11c5943425f254ee1a238b33f31606bf) (br 129 (k 7 15 0x27a90a5e89a6c5c96e5a94226ca12b4b72d495528a5bb895da5774ba7eab11e5096ea309ea9556ad93a4b889a6ca31467b5684da956956d8ac7256638b95595a286262b546cf216c19260de5aa6cab28c64d25331464989b21d433f44849cfcda2dc424994da24931b6b6156b909555a44871565ea765a9cc39a8d9ebf) (br 133 (k 8 15 0x11f4ac4dafc84863a13311be3f98e84b3ca54d90d2f49519c771fcab3dc4c37c8f55cb719d362d8c71024a8ab2dcbf63a6ca609531d17a8b0e84a96533586719edf55cc75318e5eccc899422dc5bcac631dca131d367321a3199e64956578ab136af63a2e4a89f95f0d45c952f57226e52e3e29626c7227172f55a45c264ee8b98e4acc452d693dcfc2658e4c62e4fd6986a245eb3d7ea305f956894c4708ee7b25c2bd3f5f9b61a0f644afcb93252a2acb715e4eafca125d8e93) (br 81 (k 6 12 0x33c43454a50792be1a4697a4e8bd569d42fd9e3d8c7324b598a2a491693d91252ae44557a63adc19f0d2aec6c395e4ea421e49d6392aa1) (br 77 (k 7 14 0x19f4354c4f5215c98e5b97edf17e31a649ea0a9097ab526a2566d4242fccf3696f530bf33cda630bf3155e9516e77868a50a53ca647d14141532af2744353556c258e1f457a64b50ad9ac249d5e89598f4754ccf296431312a4f97b3b) (k 7 15 0x2fd2b0c695abcb726b210a5284b76297ec7296c3ac62c6b92fca11725ba44af318b93148aa4a8bafc5fd8ce6264b531d260cf171315a4cf2962eaf27462a645e8c745d7e21b35555615cc242e61a5ead6262d2b9314a129457ac647b3d314fc6395e4ea1313a18bd16e63172629ccbf9d84ea12c71125697231d7e8991e2fc4695ab93152a185172d48f5ecae66ab))))))))
  · exact (br 92
(br 130
(br 135 (k 6 14 0x10e573b35c111535525bd8ce1958b654cd19db0c255869b0b7ac8c3214b7a794d1872d4e49fc7e76db0bd4f6564ae72978b0a732b29edb3465b1308536e76619aebb) (k 8 15 0x256c342c85859c652fb1a8d4b0cebaaec4d94685976af1862bd4b23a85a2292aecb7958a330da230ca74ed2521688a4aa36dcb423a88a4b2d50d76518a0b0eb59a32d8581d53b495472d25abb6dcfc2d4a7495761265996eaf16a68a5a92a8c9ca2e92aee16494aea3a969254b57a2dd3aa319c4e9cc28d4e8ba4abb6d92b12d5492a6d946bb61c8422f3b52c484f64be76959cc958b52f4f61ed3b33abd6612db7b1e9facc2f5665babcbf8588ccec54d2c8ca4292a5b0b56c2a50b8b9a3135193b23f2b11f9591f9da5c45cf69da8d8628a9da43b93fc18aaf2fe2e96a169288d30cff90ddc5358a515528c9454652146a5b1f52c4855285a32a325e5fa767fa157733))
(br 142
(br 144 (k 7 15 0xa110267b42b530a4278a1d5c55156a0756e46b514c4a8f158a4e97a2dab88ea67ad4692f73a8517a2e8d24e9245da568586a4d850a14355293a6952d5edd40346d215cd084a1528bac89853fd4513ec546850ee210a945d968d24e8c52357b4d) (br 132 (k 6 11 0xa598520452af67a5145ecf65e5449dc64b792c0c49606a19be5db0c6897653d4b51d2f81c8c9290a205853446d1771929a92a6cb7528a6a951a2aea5a8c42aea92c0d7adb) (br 129 (k 8 14 0x519367513647d144dc94464e1194ce218f28510a0c3514f39b4d822a147926e3219c850c55227f3b1d56ea509ba28ea428ad1be8552a342e84310b3f13e676d92f4ee261022ca15452ba2cb33253cb144ed2343a265f88890ae12342c8da9b314f221c3f936a32fc5b536469c2629e49ea965f90e7eb50754972a62a8e28f3f58c3f99fb55bcce294c518859a152531486bd2265f8ad4667691a5e52d4192975494d1a885ec94a0a22a8a14b59e85bc94c5216b22235d222a9222593468a9d) (k 7 15 0xdb2ec26c872ec9f6dd0ca1dcc2fc9d6d976830ad274d1858a56da8c6dacc56837db6ad234eab2844924212b459a9ea0986755e8df14b5ee9a1fd7b2e95a52d1f5db6cbd1b6599769dcfc2b4bb6d92e89cad4a42cb34ac51966d15a86f8e6db0bb6d8db3ca5f4d0bb6da571162cb4a1))))
(br 98 (br 150 (k 6 15 0x929028891aa5a542cca988a7313139a0a225b854d34b8d05116fa964e43514d4d144694448d19d76db2835d28649a66598db3396f3f166858676190f52db6bd17a92887234469b6392e2752f69b21) (k 7 11 0xb89c24aab290a3446a06baa737d12a528a2ac9c246a429d141ac857df53f8896d70959255214e9334fcaf5ec942e9c22d28c8a2bd92a435d21e99a422b297ccc54abb390721e47d27461a36b2236e23ac868b4d)) (br 94 (br 150 (k 6 11 0x5745b953234848993e9b4fd2b12551c2c2a92a26d0b518ce878b74bacc4b92254a664eca926d46c304aa4b5d13d3928685d2ca95187f2a61edb) (br 166 (k 4 6 0x12326d2b12a92b0c4664a9c92587b6d0b) (k 7 15 0x13109d4fe7256a324e4add2a949ce1487a46958e14aa4375232b491a2468cd8d6955ca352d092325494733a08a0e14a5aca1436aea26cb742cb0c65694f53a5788c96f0352d0f2bc6667695cfe8225690a6c90adcafac9c325042c0ca3b1903baa96909174652152e129f95e2770952caf4fe4b6528258d4b485092bd3fb2884d0451ba89b5a4e14648d4a8b7564424af5b852afdf4e14664b5d))) (k 7 15 0xa28ea4ac45410956d9a2a52165791e0b7a7d74fabca3e42e62ac9c23842de06a29039997d6353d53642791414454d8c8ad4d9c2672822dc5d385428c9195069a56d44a096e50a3270cfc534da3e95b0910f37db64ce7e959334ae432d5281366d0c70a26d0b444b242d196897d1952d46642a54ec944fe5a26c9fa5690cb5455c54a9e82ce1633c75959a32d8891a2cc9f45d3f43dc2b5)))))
(br 127
(br 109
(br 95 (k 3 5 0x82a3a5698abb) (br 98 (k 6 12 0x4b53b48482943294732caa7a9c9f30e5a30c9f2b62adf0934b88ea228fd0c7f58e5a39a2b4b16354ca9a4d4e54c631bf434d853a4c7b1ad5318ca9a6d2f3f0a74844728473b189bab6df49986bb) (k 6 15 0x2ca2269b27ca3968a38aab4a59155193b22c4ed1db191da1a8cb9aa61095ce2a8ea8ef6afa874b53af420c42d0f67b1ae649946276958b3631529da32a8a8d4ebb30c47e0a6495aa122a619bed1)))
(br 133
(k 7 15 0x29a52c84254a314c4aa64b52969b5e93f03fa328b3a92a52a664caf55a2665d936bd6b92b29a4099321176bd62cb415aaa9325f98b5d2d57a5354951c2fcc5a59773151642959219f9a2314d16fc74958d79985745526cbf96af54554d469f9bedd)
(br 93
(br 145 (k 5 8 0xa996a32bd2564c642c50a910eb52f45e93e54b1642a4a131d) (br 157 (k 5 10 0x9993120c9f4ce7f1517b091338aa0a97d2413eb3af62aa2c7d2b) (br 165 (k 5 7 0x47e5a6fa4363242930c54553d90a9220b1147e5733) (br 149 (br 142 (k 4 9 0x18654537526c6c9a7e9ec84df) (br 136 (k 2 2 0x2b4c5) (k 5 15 0x50d8cc54ce429fa829cc142670590adaa52d4ad2f427f5f90936314b55f95aa0cb53d))) (k 5 11 0xa52b4bd4bd52a8d250914154ada62cfc3169a5360a254c5aca7b212f65698a42aa311)))))
(br 159 (k 0 0 0x0) (br 81 (k 6 10 0xb72ae9da964ed2f9691d4f4a196ecbcb6465652f4ed2354e66bd0c95aa0a2db4b5e96e99c8420a5296b3354d239097a48d36c3) (br 77 (k 5 11 0x48415a8b26495abd7a6488b1cd7f4b0bd4855e48516a9d5c9096adf1bec3) (k 7 15 0xaf95b14d71a290afc4ae6690adc4e5152a6b62128ea2ad1484f658c455a24153d4b4b59088fa0aa923c95344dd5eccd160c5358f73354d433992126691a2c22a89ccd3948da25ed6d2e4b4a75153956c344a1b74b516ec58897a534a6a729ba92acc153d909052d4dd4b4bd20a5ea5a8b8fcce5618a8ecac3165645c85bec3)))))))
(br 78
(br 130
(k 7 14 0xaeb84bf5149faa69091d5f97a55daf0b23a5f97b2b13343d675e93343e56a98a32cc4b94e4e566c5146bd8bc4c5394650a2626d1d44d665ba8a5fb6c314d7969461533958d6f5792d6f8465774951f59d4c8f97a97a5a89d24bba3e384a5685599dc5ca9a3f2b37666125a9acc4daf492b6cae892d76a69c9532b8790f22ca32bd2b15945a56a7cce42c3)
(br 110
(br 136 (k 4 5 0x12a688c58bb0caeaaa5ba5b13) (k 6 15 0x18b410c326ca31870342e839516e4c9a481a164d9864528a848c54cdf45ba5a7518a8d1174845934586a518614e4ab0cd12a4629323aa82bf2b60685d3448513425558184ac85172650361a16c9))
(br 142
(br 155
(k 4 7 0x2166d8db52e569fcb4579469fc8509)
(br 190
(br 144 (k 4 5 0x25a9edd452b0b8929699) (k 6 15 0xc336ca8adaaaab2a48236bab6a92316a3892ba52ec4ad9d899a0853e77552d4a5314a4cbe465ed4b57428e76aca96a7d14a5d052f928c294ac32b436b0abf9ec0c1d5b6315751d6ba296932d))
(br 197 (k 7 14 0x25b5724289a2f4b37d091514865eada268baaea5a9e2c6a5a9f23a093da1c0c26cd7116b7306a336e062d703598b385cfc8c95220685d35114958a5689b28d0b5a92f4ad3b12b4ee06969671313654b6c4da8d0b5f8a0a4abaa224cc0c81a42a337d8605729e76aca7a89a8697a57034b56f45) (br 204 (k 6 12 0x6da973d2064b95ea5cbd4137c59a46619b72d12f819866dc244f56b81a173f12f81a17251414fd2b15d9295b3b27695d5c8716f3d819494ad3f9689e986995d64224a6895b0336e1345) (br 211 (k 6 15 0x9ea9ea4aba48e82a1c0caf37c52e7aa494b97c8444e96579bf2d2865995e28cb385cfc4fd2f5052b0db9da9ea1a5697e946191aa117e872973d8193d90895e9461a1e5a276a7a5f0350d4b36e1345) (br 218 (k 6 12 0xa5cf55d5254150c315556da932d14b97a7b21286619b70914b10ea7dacdb81a8620cb385cfc4ec68a938d25e95a6db928695ddd4b8192b5265a5652f5d450d3642242a7a5f0350d4b36e1345) (br 225 (k 6 11 0xa4cbd8516ac294b3d27b4137c619b62d5466fcb50920621db73f12f81a17250a5c0cb34acdb42d7e1025491a88c0d2d4858a243034ed2b36da212fc6aea379370347d094858745) (br 162 (k 7 15 0x42d3d09dd7ca4d45195f8a0aa55d5249d9bc889649da569b153b96193b4ad2f6b5852a58a4fd2b4ed5721da3031b695a7ea4cb457d17ba92b30d3253c34e469b21092b0cad136bf34606ada86a58a8afdb709) (k 7 14 0x16b52caba96a8cf54950c45db6b5a92bda972f49430da252d7b6da932d06b97f0355c972bd4b9ea9228c89abd4b968a4c0c972bd4b97c8448d2f49606619b70916b16b5fcf52f8184dc0caf598832ce173f)))))))))
(br 98
(br 150 (k 5 9 0x2c2a79ae9b899a2d346ba26a2d0444d456d8c9aedf461a46859b695a7f11) (br 162 (k 7 15 0x1c252ccd575989cace2622c7b4659b5ed3b1599dce5871714aa69c32b14a14a46cce264ccaf61b4452a9a88a96db1664d9b73f14a46a5689a3245c8ba9ac32449b296224e55d4652b70c0cae942232a52669b21) (k 6 12 0x88a5e95ada40d5d4ae6656642878a3943599ca82c32a62c399635331594dd76060c3beaa68caf41ea32a5506729fcec90a1e2a6aea66a5cec4657a52a43394fe06a0a16d7)))
(br 146
(br 86 (k 4 6 0x15d8192a57a6c40d92ac9a309) (br 90 (k 4 7 0x2dcc326ca798630f0284af48198685b2511) (br 80 (k 0 0 0x0) (k 7 15 0x1211ae90936a6a228cb0cd13245292e3d9b65f45190a1d2b2429c44ed418193b53d096da576d14d4bd418196daea57a523e6be5c4ed0929e0661a57890d736e06599875f4d9032470917c912954f26691b5caf5b97d09cdf6770315d4be12a6c8c81b249cd06322673b53e16bd))))
(br 162 (k 3 4 0x344ad4454d) (br 86 (k 2 2 0x32511) (br 80 (k 0 0 0x0) (br 94 (k 7 15 0x4cc8195ea5aba35cb399c8d0f4652116e619b651844b851959936a51865993626e826487170ad41c5360ce89204714fd0970a329511952936616122cc9b6b9928516d424a49a290b2aa55d495be85fca34f6c2345955d539bea944d94a61a12b521295a0cb490a3226cdb28c5b9c28cacd4a504c94652a35d0a2964ba54a52769bd565b4d) (k 2 3 0xd132511))))))))))
(br 71
(br 169
(br 110 (k 6 11 0x8bcec9b90f4465e2f497d3643031ae84884aa33b12d6b2328b2dd873323245e5e143a3af4c990c4d0b) (br 130 (k 5 8 0x9ca8c95a166dd2cdf1af210acced866d92b89c3c9d862a2c37ab33b10f62a8b2b61a1733) (br 138 (br 137 (k 5 8 0x15f2aea3a972b273192332118a2bebd38606649472f26341) (br 109 (k 5 10 0x2c62dcbf458f33b18a5e94e51a324696ec318a5babf311a309) (br 149 (k 4 5 0x294e11876f8e187a66c3) (k 7 15 0xbd34429491242acb0d31385161873b38531c385b9be6797e61a2c9317e9b20ec630eea1372f464acc953184c0c5b9be5f8c5464b7619260bd6194a64c64a951ccc2949d96ec342461a137b1876b99a96b3)))) (k 7 15 0x28d36c3324619a2b721681ad468ab497a76aea62ab9319ca2ea58a92de661b661a732f4ce1e9593130c9b2fcd745d4d9089da2e97c0d0f4cc6d9c3875d459986999c30992af49d93135c458f33b819314edb68594b22e9da3292c0c6b94d575873329aacc868ac5))))
(br 183
(br 109 (k 6 12 0x2fcc3103a29864550f898a1cc54f30d0f44e5ac525a8a90f4b626bd226a5c1452d2e2c6ad92da5af4c930d4625ac5324bf30dbe52d132dcdf8a8c32fca3a8aa1b16071d25a8aa3b09) (br 133 (k 6 10 0x1055b9225797f3317f131922fd213757a8b82fe5b1d68a8c44d4b25cb0a96af96945535054b67251666b312d5e8bd37539496429b) (br 129 (br 77 (k 5 9 0x12e5e89afc9bb36c32dd5b27abda9697a2651d1c7f) (br 165 (k 5 10 0x2f4cf37c4bd216797a9298ab335c45afc50eea45aa2a3) (br 173 (k 3 4 0x4cd434dd1d) (br 189 (k 3 6 0x911cd8641aa27b) (k 7 15 0x30c9b8d730e66a7ac618a5ecbc989a397d1c5ba333353ed60963998635cbd4f25f474dd33e5899a5ea7dacc32c663dd92553d37d59472c72f4dd33cda2c5999e6b93d4cd4335d6e44d5753d33619067b))))) (k 6 13 0x6b17a4b22cd98df17a6498a5496f33b5af622f13a587ba1acc90a9222cb3116bd8ea5e88a6c5ea4256e2e1ec484d145921b58a2c5cd1adb1490966b7998bd0d12f55e8792e7b56c5ea6e86c3))))
(br 162
(br 129 (k 7 15 0x4d91ac32a4b723a4d96e5fab4950bf3444dade3ab503f936d5ad4ad3c870b56b5218ce2dab5254ad458b6ad4ad254d184c54534ad1f51d458a514797a629bc44e12571db1840952909a31d5b452a34ada89115356d2b4e1bab1412e46a95866b9364f9466899e5497e5696add) (k 8 14 0x17e67c5d214ac44dbe242c53455e4b82be2ec52dd49212d199acc33e5644e429b11748626a3054519ad9173350c374c5ac94b3b8b8314b78aabd2d1138aa5adf20b339588e9baaf19c9da56972668b15e45d5c45a8da22bc6b26c8b37ca344e42c315e9092e4d966242df4cd7e6b8a32ccdf6796f0b0baaa296b7c7f0fe3cd2c528a63993e8b6285491a5095adf5f884a5c4f19c731e43151952a2d8630cad5196edb))
(br 190
(br 155 (k 6 14 0x4cd7a3751d8b91d45e43132d6b1ab6a1890a2d1756e66c308b1b47f2a57a528bd3456a5694d628349a29cb0dba4ed312b30992c0c2a5be30d4649606db11d62d774ed3196a670b) (br 129 (k 5 9 0x1335e95246c548aad428d7a4c94e5a952dd09b8aa329ca7670b14baa1325) (k 6 15 0x10914f99aae879be88ad6314b75451622f33ad9364f51f495094b50f9db0c416928b9154b643131219298a4860a6ec2c43e7689a12db)))
(br 197 (k 7 14 0x998af95a76b322c9b2269d9a2a315e2a25bccd162c696aa299cad216f946c30a74b55152c82c85be324bd30d2151b6c425755554d5e94a262a6af4d14455a4556a5358a4c53b4264a30d134edbb0342c45d6b2428ba2c999338bd6c9b4ed8622b633853b959174862637d0f4ec8ac25136d89092b8aaf48aaaa90ad45e96b2531497a768ca42dd81859cce1761) (br 204 (k 7 14 0xb53149993392af44464b5d234296765eae244d4f4268244e1688cb4929334b525485695e9598acf436d138791335e5a90c148ba264bd194860685b742b4c92dccf266bd45c8bc862652c9dcb5214ce564b55d454b5a2eada573324295b7d8625aa5a42df22a90a8db624abd2355d17a46d544249b5e9873d376064ed314ce1737) (br 211 (k 7 14 0x5d509cfb6f0358ca7ccc89a76a8a964f52581a42998c396a12df2264ed8685abc26e06579fc1be96a1f3b26c45e675b2d6ada764dd0d861c26fa66c325b3b95917486264b5214ce16276a5b14bd6d88aaf497a7688ad4549a26189b265115ab744bd118a9ae9db14baaa284c960761) (br 218 (k 7 15 0x9ec85853455d11799a56909034264abd2bac52825054d555655ea4a889414bd115acb4424e159936a58e1959096d92f89c54928a5cacdb8a8d1615495b65a9ca43050c38b9a24ed194e52181a16dd08b266bd45d2189a762bcdf4cd3b38656115b19bf2b50c6fcec9b22ca3257336192d4ce1614e4d9665f9a261b7c85a8db62c684af45d55d5954d5eab4b531484c949db760737) (br 225 (k 7 13 0x13b0b36f95f2b0df9d896a42df95b0c27cbf2ccd1324c36f8c351b6c52e5b0b12b5995b45d2b61a1733131386ea5353d49612494dda8c0c5057ac6911ae90b23e5aa4a62d0511969251c2c5a689ca6696a42bd4967a2ea4be130330c30dc24dab281cac84b6d138a92126d1328288a9b0329b0b6e8a5ce4df1b7154844ad866da8689c3e0b61) (br 176 (br 129 (k 6 11 0xd122e95a4230c675d48b25e99a33098aaf445490c257a4552b35dc288ad429d7a53552689865ab74273635b55953e2a6ba76c52762d61325) (k 7 15 0x10921e6f85e8cf3337d0fb596b4593326717ad93645e76c31be5ed750345261796eaf82d8c6faa287b85864b6772b12d4cd2f5e91512d4cd7b3d95a2e565154b6431306bcb57a4b58a52d5737d2182917485bb0b06194ea32134b5e9251be87b0d8adb)) (k 7 13 0x1165b99e52d335e91d8b8519171d57d5945e43130b35ed4b57870acc8b20dbe456672b2928ba568989ba1896cad216f88b45d5b16f2b99b0c44c68d2e5a99c2c314ad27c9daccd12fcc36f853af4d130d46db1c227b75186ba99c9ea2caca4298c2490d557a18f84917155469a5358a4ed09928bf29c9db0dbb03)))))))))))
(br 155
(br 57
(br 110 (k 6 12 0x4cd238b85253d8ec8d0590896c753b95aec458c5544b795a2e4ada2c3067579366796e51c4c5f85296a8b5ed2b61c0d0b) (br 98 (k 6 15 0x4cd4b5ed162dc4d3b48d0b30cb196344e5a44d596fa9611a672dcbf27cdf99cac5163a4ad8689a6691c846fa675308524566459264f9425f923474c35da96db2fab2aaa36abaa695d5364b03) (k 8 15 0xa946495a06e11c240d2129e4a424d12966dc569a53495284d12e86fd3485368709525bacd5526c2dcdf61a867aa5052e76a7d352f4462b2d1428d242688e126541aea8a26cbf2848ba4281c967a468c94465ab5186469a2aea566d84da657521448cb75da8661a2651a96b5909be48e1228cbb30cdb8ac748e94e4ad434d88d37d5e4652d9d92b36cb329d8627d2136c9b2cd6e4ad0b36cc3689132ed0b679334acbb36d7f05)))
(br 50
(k 8 14 0x2355ec532468a56af9c2bf33c99adc2f5214ad5e6fa6c98a1299a7221299af5532472145c9da96a1b4626a317e2fa9e1c453256672dd5e0ee8b1ac8aa5b3b17a9b5189dc5c4acadbec328a2f4519169db452b23aa2cfe5a25a5e906af2dca399c2c49aa685898a3a4894ac534426c936292a5095abf142c36f84dd8d5350e9610e4daf4c930cdf51b6c46aba324bf56a7a4c45396e6197f3d5e8990fe42a346d0e1a2ab55d2f58a16a5e93b5157e6b1f4c550dbb03085a943754b414149ba28abac703544af2872d9d882a469797caf22e959b6df33d86495154b6620bf6da572d45c418c591a96a19b7210a1316566dc563a474afa62a1af612bb)
(br 36
(br 64 (k 7 15 0x7d0da9ead48d1114256b2d1a31d0e23b88e2c88b3e9120ea6b554471f5364aa861c325555154b5661f5254251d68af42ecd1a2ab2a7a763463a70c149d913ac896c468a2bc859b72d45485cfe3a5747d474bd70b148e9234cc5ac0e122de2629d531a4d12dd86dd) (k 6 13 0x24c8748d0b1162ccb733cfb130bf67d462d8ce3f9769f93b58d514fe069b05e62abd2d5258191d918bd89c24378bf17e0699976142c52d4dd6fb0c166bd519be4f606e1))
(br 29
(k 8 15 0xb1a9e4ad3684986bb12b5d9c284cfc5d966618de5fccc9f98652d3f4ccbb5f89dd5d6f52d1367a8c52d469f9767f1a23858a2354a5a8b74ec671868b166a0a63095e94d29a9db14b55742dd1984af64a2ccbf9e85fc253b44cc36ec0c1fd4a33cbf89824d8aa52ecb52fcdd28d868490330d2b70b7c2f4e1819b66188ea72a9ad5052143796ebd598df2149da966d97685acd2a16e7d17ab34d8852d4bd2dca896e85a56af12ac368828d663851d358672bcb2bd17a8d11d0d489358b238566b512d2f566514b2955f9134ad0342c84a3abb14e5a96ec30b7238fa9b6e8df2942dd4a34c4d3b2775914a9691a4b623450fa5eb846d92b574db968b72be429fc758a81)
(br 22
(br 64 (br 98 (k 6 9 0x8b2bc9ca34ba93f22eaab2a0abd186dd12f89a9e9d8d236d3f48a8b2d1555a5418a8712665a516431d) (k 7 15 0x4c90a45af45d9b667986a50875dad45e8b75296ab3146499b645966890fa4155359a542a90a4a94a2ecb782a6c2232d4fe0a15eb78aa4a8eb440891290a829acb31657a3a842af46b4685b9ac89344b31656a16ab31652abf0bb8296a8ea848592621c9128a9da22a55d8b74d953344692dd86dd)) (k 7 15 0x1434ecdb42c42cdb51d2c85a8695cfd33043a9e4f17ccf5293636d4f485158e92b45e764ecb784986bb12b8ea262a45db154a849c218a31a328b28d86df25691a167f08d8a884c569a1a34d92aba4e53149457d16b1a7f5524a9fb157a30c8d2fc59af67a44d094edbb03))
(br 15
(k 8 15 0x54d4325b3b36d0b0cf42cdb51d2d3f1173308753d3b279864d8be4257e5bd9ebb1866897e469214c459cf490d5484a7f4d5e845a7f155156a2f44da94b5928c9444e15154d27725628a32fd1330dbb030c31dcbb36d46294ad344a3234bb33d1622d4edf206319165b90342d234ad767f05ea6cb72fe064ce162fc2f6964592d9dc4d330a592a3b2317e4d9430b51885a476f1475719d3f4cc688a93891551abc8992d99b7c2fd7a9ec0d6642c96cec8aa4291c742f52581a66496470916eaf5d84da76a319c51a2c37cccbb16a6ea4a96a3adf2bc5d95eb76193b1766fc7440d8a5194a5eb0c6194a81c4db681)
(br 8
(br 64 (k 7 14 0x36a7ab52148d4b45996e68c742dcc38e91a26e7a4765aa510b5f92b679b62bd3b5dc14454a5144fa3691a187154863a0e24cc744fe2345132a596b14928c33867252c709bcb71a87e4e52522ca64ed135645998a4da4b1d384e22e9394cd3f40c62a2d324286b29c7720c9b254471f4d116eb350e12bd026e4268c753b91a669590929606858b7898a329d531a4d12dd86dd) (br 132 (k 5 7 0x4cc99b0c8aa5b1348c528bf5e96a2fcb52f5ba92c0c5ea3ad1) (k 7 15 0x2f96f1329b31474e11764d99ca5922999be5d8c48e9c243176a594352dbe37575818c34c666790bd5d60633d0ba59be2351d90a720fc5f99a2c11b15be8a0c56aaae95a3867a22c314f5655744ce2a90d557a37d214ce0a22abb52cdf8ed8c70a6290a8a998dd4f498a9eaec9607510c336d463f9634c53b53cc35d92b44cc36fa672d0df5d98a45662152bd96edb465430bf0b8e9c33f)))
(br 64
(br 98 (k 6 11 0x19248b0c4b4dd488d313122a5a073b1862f4dd89a76a52729fa2290a4a6ed64376824b6234509b236ba3e97ae10df90a96579112665a2cd4342e7f1d) (br 110 (k 5 12 0x177213463a9dc8d3314a99cac2d61252c0c99c2c5bc4c37ea6348a76896ec3) (br 94 (br 95 (k 5 6 0xe11c248e126b14657a065910b19d4619c9957a06b3) (k 6 15 0x14a57aed131770330cdb22c21645a8c3f1c4995796e29c992dcde42d9eb308b53a24619b6132af1bccf59a54518992dd5e818fe9b08ec2d46339866d9163f95550e06d1)) (k 6 12 0x1f428545344fab51b42e9451f5255a90b3d2345acb42dd7e5396668c74539422eccf9e8a75a89a30cda6891a42d119689b176a11bed18ea94599b623b0b36d7e44d0b67885c74af4ed7705))))
(br 162
(br 97 (k 4 5 0x5fc0d332ec3751651906df) (br 103 (k 2 2 0x42d13) (br 104 (k 3 5 0x1334ad3b2266ec7509) (br 95 (k 3 6 0x51c4d1d2069b424e1) (br 91 (k 3 5 0x1fc52a3a84936bb) (k 5 15 0x13f42c599b70326c7f2568581bb3f4386ea793c5f256df1fd4a5452d9d94b98941476121fd36bb))))))
(br 176 (k 6 9 0x9ea5b6322a52e0b1316e6198b4f1034fd3648d7637ed650cbba5c249fa9695a16e10a592a0a4ae5b3b) (br 190 (k 6 11 0x42d9e5fd5c85dbc85d2c7f27661a12bb2269d976295b6df17e6fccc5d48b535095e85994e68c554a4556a5358a425134edba4ed3117a5ac264b03) (k 8 15 0x19e5fd5d6f0a32fdb695a174b286959c284cfd330db2baa7cb5158e92d546762973b84986bb1214ad769f9fc50e3a28c8b4b6269d862a326f3758670a12df166aa88d0ce45a9a84a7ebd8a96a6293b287094fdba4253b92c0c4ed21426ae4269642ce14267e9984ae3aa7cb5154cd3b14b9da470930d7644d2b48d0b4fcfe25651a871d4ed13245092666ea12c3186e16f8a0a3290a624264abd234b8ab28897e468b35ecf45d93d84b76079923a708c4c5505476c61fd3937cb1c0d33338ba90b153754b485333c8df4e50352d3345905376a2176a59bf1d2a33b4c65a28685c74e19f91d27eb72f250c65513853150e121c2df67d7b5bcbb52c6f9869da9e98cb4829134caea42a4b2129689a47091438e9c285a133f0e1298e18cccc17a6ea2341485498aa7a92c0f33d1))))))))))))
(br 162
(br 57
(br 110 (k 6 15 0xb6923055051999c5c52a5a8aa3b2b20b2114357d198b8af688d14ad5390b0c95a6c9d976a317e5b93648547131865484ca9c9f35d8a5fc0c2d4b795a2f0b) (br 98 (br 129 (k 6 15 0x4bd2b4ec57c9e2fc6edb8b34bade37cbfb1a2c22d6e6f8c4b794d5b54fb195435ab26d9ae5993e5f99ca791d5f9e4b0a4a88e64889c2286a7cbd2b4963ab691b5129ab69c375) (k 7 12 0x2bb3337c5494d2d25aaccc344e2a5050b44e662fd7552d1396cac4748d898a797f3361b44a592d5d92b4b4a16f94d235759cb6cac87d1e45295e61a345d1b6619d43ea5a46a669a25e990df4b54b95a9ea1d363b21)) (k 8 13 0x46495a06e11c2b2a824956d3ead4084ad60695c55c33d1322ed428d4b451936345669da565d895a869da4aa12fcd761a171d0579528caecb733d662ccc32352d4a85daccb536d032dd3619d1a93288c75150ff256889eae2b2aec5d96f4d234b51771d50a9426471535199da5e2a45da6cb7386564ac61b44db9692d6f8db0af5fd1f2fd76a5cac2ed8795aa6a5cbe424855d6353d5342ed7e4d9ae8d9c8a75752b22e9594ec32dc25586579265197689afc10c5961b466705)))
(br 43
(k 8 15 0x10342c6eafcad1035b95ad10e12a6066b97e40d3629511475b637e16c533c679264d90b51ad4ab916959252d4bf31495376062571f2fd4f9985096ac5375bec303914499564aca77712a54a1ba8a93292a5a56a96825d4993148aa12ad4963a5d5612eb3982aec5d8672a4fa968bb8e888ae2b2cf46197668c745ba167d4b56a23ab6a7ab5428b54693d234a54b52a33c99afcb523a4daee0a565414fc70d74aea342d45d3873a388df5062240e4b1d23a46cb58a1a295d045946aacb3a4c90aa5234314b74c92b21699ce8bf14ac32deeb1d415ba81)
(br 36
(br 64 (k 7 13 0x4f51d24a9e8fa44d0b30cbf16e70a9e3a968b368ad42dcdb2ed1d508a75aa342bc9b35e0a9287d1748d4662a95095a5b9d214af1c481c963a5b51d4b62240c2ea3b0b2cdc2c51191865d11682beaca468b72d4a928c62a64851c5758ea0add) (br 112 (k 3 4 0x8d11a62b0c6299f0b) (br 130 (k 3 5 0xdd254d712abaa84d1) (k 6 15 0x1253146296a19e9b1a4d121caf4255a3890a2b4a12d6ea92c7447525454852d4954c8ad254d23ad045490a5b95e45cd142d6a4692b11))))
(br 29
(br 64 (br 110 (k 5 10 0x5da175910a8d085ccd2f8ba5668a074110b2dcc54c91721699ce8b7344a9bac7505) (br 98 (k 6 12 0x16b7d5c565255592faa512e2ecce9fa643462244539bea428d282be95eb8aca7091b5d242184351dd3238a2292c7444d25a091a88a3b2d) (br 82 (k 5 9 0x10330c859c25bacccf26c9527a5aa0a46a3ad70fa3f91ad1) (br 74 (k 4 7 0x1a305494709363e91a68a3315) (k 5 15 0x598ee0d68f9661a8e22cc756d0e2598b33d4b57e5391d40cb368ad429d6a4d9a28d))))) (br 109 (k 5 7 0xa544c5396ec50ce3c9466fb0c46a3a8292a56aecbf) (k 7 15 0x29d864da1633d055d885494b2319133bcac454e195a548592a51cfc5aa0a4291a29d4a5698a2c8c62b4cf2d5254552b1710b4990b41895a1aa6518772555989c845a9365f91a4a88eaecb72fd5a294952b64a17e61c7541565ba1655d484a962c0c5f96e2dcbf81903959062b4b551835946a54148d11add25586d1)))
(br 22
(br 64 (k 7 14 0x7d344469223a8fa4a9a3050d12ceda30e7aa54b4565413852d52c94928fa254d1468a7444d196ad422681afc3eaec5f966c33456a46c742737d88ab2a09321a3112229cdf521468992e85464a88c0caf4544ad552373b218e8898c392d05114765ac523a828c5232c30b7bac741533354d3ba0df565565052e868d04b72355917505b08e22a493284a529ca333cd12d4b730d32dd) (br 112 (k 4 4 0x3149518b0311d5f99f0b) (br 130 (k 4 6 0xdb1baa92542be72ba92aa110ad1) (br 136 (k 5 9 0x8bccc5aa3a62c0c2a4d14b58a9ea3b1342c26cc32b4b76292adb) (br 142 (k 5 15 0x17e6e9428b1dcd1454751f48d3142dc7d21c9b8189336ca32ee2a84ab46295a855d525) (k 5 9 0x2d53d232dd1a32d22a929213758b590996e8dd62a4a5d5259681dd5299574ba348eb41))))))
(br 15
(br 64 (k 8 15 0x2a561444bec94928a126cf44ca4a88c74495115967a494fa2177747c61c263ab50bf3456b2d1c20d7285771d5b54a851428e9a23456a96a3426d191747d2362a4f48d52a5a9517d4fe223452b4fe82ac861a265d1d57d5c565386ba22e31abf11186beb855d4688757ce11365d8f69da1661a64714444fe07258e9112228d4765ac512a5095e27d36166e12bc912647525457976b55f9ae44d9e68c1416f59b08a55950a30cba388854692b42d322dc5f9865bdd44ae2f9d216998e8b0aee0add) (k 7 14 0x17e0de4d97e8b18d6e678c533cf70316e5f8bf99a8c4551937488aeb1d496064cd4326692d6c92ab33b8b89ca4b3b44c46ccc6ec0da22bd3340cdf95b0c4852b4eeb240d2ba0881a96959dc2de0661a2c6194aa98e92b4860abb27e9ca422dccf2ee5604b5f92e5d99e8b28e2e3bc2c5d852a345d5751d628b728cbb2fd5a2fd2a2ec5dafe0adb))
(br 8
(br 64 (br 110 (k 5 8 0x1592344be2e959a281d04344b7315322148594699ce8b5344b7bac7505) (k 7 15 0x26c7d222caae2b2a823ead48d0b59e870cf56d3449a46a945acb45b9762fcc335c7729cb33456a2dc5bad499344fa2d50a46c7450571beaca28ab2528514c97d46850586899757d5c5652bce1236ba2569d94b92c0c97a569dc55218e888a95654748d96b14284af4e49b35d76176b52157e4ad9e36da305)) (br 169 (k 5 11 0x11a446dac55749515d344a96299ead2d53d1c3251034e682dd1396199f05) (br 183 (k 6 12 0x16e8b12c6b5f907032069b1a24ce2e4d917505314953381a86c3092c754181a962071da1aec9fa7290a2f0b1416292a52a7a968a58ea0adb) (k 8 15 0xdd2b5153148d4e4bd8625aa9e2e8e2176ea92c745a8baa7a73410c581a6689a166dc44bd8c333cbf2ea9e9cc1481a16e10c5496b222a62a4b599da160ee549a29912bae9a254ab4528bb754963a29485936afa550334468c768245d0330c9b18a5b9864ab6d0b88888aa44c90a88a545d97edb186d18290342dc3a710336cd1484c5496b21a254ab4548c368a642edd5258e8592649291451174a79a4ae8b2689b71da088ea4a62c0c8bc4d0b12adb8892b45d2117edb3460a2a50342dc38b))))
(br 64
(br 110 (k 6 11 0x2cabea94b290a8d15f8ba168aa328fa5696d045f96a5b8c342cb7315324849fc5d2b21699ce8a92446529481a5689ad4d12dc52b0eeb1d05d5857705) (br 130 (k 5 10 0xa520caf254a126c9e91a3aa5a4b48d4a8e144c5f2bcbb5aafcd725689b3c959b6d1) (k 8 15 0xa14645d3442573d70aca384b74f64aa0ad47d2349cb3ab0a224464a3840f6b270c94b59e892a2270cf56d3449a4451aa508d4456b2d16e2de4ace932889132128fb0c89a06bf29c8faccd15a84cad4714462a17e59ad50a1a2b546c742737d889322ecaf4fe82ac844cd74fcbb4124b7d5c565216e1ae86d9a31111757e2270df55d468898fa92d049fc4488a365a141565c130b2a3b8fa2ee7440d215bf3a851c413703979bea0a5b110db1372f5654b81c963ac5)))
(br 169 (k 6 14 0x267114e51a446dac55749515d226d12a58a67ab4b54f42b4d188ab270c94ac92ba0b7436d2b619ae6899f05) (br 183 (k 7 12 0x18a22d6e10e8b12c6b5f907030bf81a6c4cda24ce2e45d414cd3149606a1b0c4bd5b24a8ccfd4f4ce060a98ea3303a1a96bb1054764299a7e8bc2c565415758a4a95a9e9115065a16ead15aa58ea0adb) (br 197 (k 7 15 0x344952a52b4843154e678445169135c875f85fa2d6f03242959ec5ba6c5b97e5aa422de06a326696899a2e2e4ad521155d164a9256060ddc8af6a7ccd5740da2c327e8188b908b2565414152a234a541552bb1462fcc590a2f0b1114758a2a4b728cbb2fd5a2fd2a2ec5dafe0adb) (br 211 (br 109 (k 5 12 0x1175650b022952bb344b72fd5abaa4b1d18a5f9864ac44214955d97f05) (k 7 15 0xe1286a58a535cdd2b4b53166689a17171bea58df99cac2ee66276bb95cfc4151d8591d89c845b854aecbf568e116417eb78eaa56a4a82cc755992861c7541565ba164a9575594858b0317e4b51740d214952f4cd05498b551a5629f334ac6ec0d86d1)) (br 112 (k 3 4 0xc515a62c0d0b) (br 130 (k 4 6 0x619777b1ae6797e5d53c5b97f39) (k 7 15 0xdd2b5153148d0adbd8bf1896aa78a936cba2d4e21525ba94b5ba8d12d64b1d16a33c87528165ba8aa4a9695aa51c9392d48a1a22ca9445288c52e8b72eca3348b553c5d5d5258ed043160699a266da1711)))))))))))))))
(br 86
(k 0 0 0x0)
(br 169
(br 50
(br 57 (k 6 10 0x29cbf2dca509b28d2b30e2ab505fc0d2b3445490e68b0cdb8ab143856a52c942a4a329d866b99e4857f05) (k 6 15 0x155214591ad4353ace6b8c33853f4264abd21270a268598649ad4c511a314b53eaba2fe7b1528284a329090330e7ab28c344d098ab746b9a26797b05))
(br 43
(br 64 (k 7 15 0xfa276b6c96bab52343e91aa51c2c3a769f8c384845c0d334acdb30c33916b3186388fed12fe2abd2da2e941ae8c322d7a46b145289dc956a4253f22c67acc59b5c9fafd7b3d09b6194f91a564ad3b4be2685b746296a5f9c26ba2705) (k 6 11 0xc3344bf1666196e1f5a2a52343eaaaae8bf277259e91ab5036efb153e96daa941ae90f276a7c569a46b145a92b4cd866797f052264ed8695a16dd))
(br 36
(br 57 (k 6 11 0x131424c31253eaaa496ba32484a07259ead48d2b29d9ae70846d351153d3138464c4e2ac517e5a96e518a361a16dd2966f8c344cdb87a420de6eb0cd12fc9f24ca342e6705) (br 130 (k 4 5 0x95a5f13136598b362b84d7) (k 7 15 0x45a7e4657d848e130c992a4890fa384c359a569b254bf3462abd1394adc224695b850b92ad4889394adc28995d1f4bd92b1411713166a0c2492b84d75e889a06e1424d75acf429d092d6064189b35d46858a0c5495314b559490d5586dd)))
(br 29
(k 8 15 0x2ccc32fcd113322cdf345666196ea5234243253e87daa921496ba2fe7a46ad44aa42aea9a36830c9f4adc27d5748d13b6193670d362ac50db28c4a96a529b73b56586a793630d2b42dc2899af0517e6296e958b728d8685b744955516d92d756a468d12dcb52354a0fe5522c67424384b52771945b0e4ce13255e9955656d2949ca56e128313276ae97b256281fcaa2148d458ce50612bd14e9597eb51b6ce870af4b5599595b57f159e9034cd3b4ac5f96f1309b485466f94a5a8e25bb0d0b6e85ea94599366794695b84d744e0a81)
(br 22 (br 57 (k 7 12 0x7d0d1599865ba948d090c94fa24a7daa9212ca88c96ba46ad419c8b3e8459f6aa4849da9e70c569a46b1436e1e9086fb0c9328d0b99c14599865f8999166facca130cb75291a2fe0b3d0b761a264d8c351a16dd) (k 7 15 0x7d085c94fab5254b6b143e96a4a98b550cec54b5ca884c9495316fa2d6eab689fc953952519316ca43d4b4fc819b661a2715aaaf44a98a446fab6a34233250d555214955e91a187255ad74324bf35cb35e845acc70ab2b6afe2b3d136958bf2de2628cb71c4df6193f85b7431536709ae0cf0f28d1937e2705)) (br 15 (br 64 (br 130 (k 4 13 0xaeccd3d5994667b854f26d2b35d13226db) (k 7 15 0x217253e8929f6aa38513ae91ab50fa5b87d5a91aa50e1465412d5164ce1235ce19f889b6cc30c38cabe5b9c2b3226bf1138c96ed18aaf4ba91f4cefa5075ace92baeada2166ddb470d7445af64ac517e33ca95293b5d47d50c6b4253f22c45acc61afc61b5d7a30c708aa54acd2b5acf425e9b8192351888a8c5d264b761a16dd)) (k 7 12 0xc3344bf0d1599863456e30cb79ea948d141444c93e87daa925ae8a126cbf27695c967a46ad42277d494fa1f6aa1c325266ba54452932889c2a7c569a46b14a5895b0d1336e1e9089d89645b0d2b42e670514b51a16dd)) (br 64 (k 8 15 0x1f64a24a7daa853dc2b6c96bab52343e9a25b8929f56a46a943851950461ad5164ce1235d4f3867e226db30c389c2b325489a0661a569b226bf113426325bb462abd19230d4f26ce144efa2f75ace92baeada22c504da268bb6d1c35d116bd92b145f8e142484c956a02f1bd3b2d56e51b0d4a36cc30c38c96e70acc950aa45a129fa6c708ce9fafc458d64db5d7b3d1ae529034da769585465f03345174852b618a8cbd2b2868bc862685b746da56859a25a97e266b34f52b33dc26b8386570f37e2705) (br 110 (k 4 6 0x40d130b7459179db0c37d864dcad0b) (k 7 15 0x84b24bf344c30d1599863456e266459beb330cb79ea948d090c94fa24a7daa9251b6ba2849b2fc81c967a46ad4708599b6951b64ab687d48539b29155b6aa1c3251b6ba27d2136d1a4855109b17ec39d8b324c9b40dc2a7c569ac51665196a2c6afcad430df43efa37ab26dced861b6c3a7a164d89db0d2b42dc26ba2705)))))))))
(br 110 (k 6 14 0x2169b147446662832d555154f6c645d034aeee53eda456b246676c3121519866487f5a9524cd2b43d6e5fc4c45e669792f29559416424867ed72425065a555654b64709) (br 130 (k 6 12 0x42c43e573b53cd716695a768ba325465e55d4b4ae724b5be87c4c2bb394f50f24a87cb676bb226db) (br 138 (k 6 12 0x17684d05115654f384a0a224e51970c0c5065ea3911117b1a12acd054799b0c4e5c2accacacada84b6c4657b57d7a708bdac897add394cd5f4668313) (br 158 (k 6 13 0xbf1c24854b2525a29cbf2cd6a2ccaa50c7f26ce14a9215652daa8b73849b9290a24a7d424e1ec8c316ab327ed7528b55052321525556d2bd) (br 150 (k 7 15 0x68ced092829183fa569fd94a5a19238faaa19f13286b696e8cc24c35991347ca1c8c3fd050b6896d4257ebd44422e2652a56277094ad765f888a8da259ad448d11618d12569fdfc4fefe3512c52a34a0da676c5) (k 6 11 0x90ad495266a5a428185aced4f3867e2bf4b51d334fce184af48493b426fa5a85e98a3bccd2b13352d095eb132345d0b70a235d))))))))))))))
  · exact (br 86
(br 142
(br 129 (br 92 (k 7 13 0x5a519232a8ad3891a21d4db410b7488ca214b528cea390a297682451b69187d3296a1b6919269b3a94421cbf23cf25193a136972748a1e4a31142a4346d42818d7535344ca69151574ce43486cc941ba941144654667e19612bd27e52f321b4314c6a2848f21e7aa50c8fde85ec647942a8aa5) (k 8 15 0xb337c59b3cb5314b712243afc4d49336d0e488db4d9b52154a26d092649129732ab0a533cbf55994678791377522d0955df410ebf314d1b78bf314c9bea746d8f636c9141897abea6d0d2748c519b6a7a4693d6d3652d3d4bc48d0e97d9d6626d3d1372f958b3a4ea7a1d7ec70bf18e4ee148a13663d74490c43a5ec4753cb568d143299217a8f25eb3216a7acebf26aa743838a134342cb749cfa605515a44115795a9ea1cbc8728c91a7697b6d361a42ad7e62944a8afa992f5230d)) (br 147 (k 7 11 0x13a57ab6a8d75673314a55863956b3a592609da5acc8324d361e5762cc9326c5eaee7a1be579c2b324cbb5fcac514ab21d5b59926999416454656d3753cad94a67b271fa58435175768a55ab6b333d7f0b) (k 7 15 0x13b4ac638ab274c7598574bd628e29aa1c7d2e5b617e57b1c5ea9adb3453585a5e2fe562e428d8b8fa1659b1c70a333791ccc0bf5792f0d135544e186a8c51a7e99cdc51936c72e42661a5e8992f58e5caee4628c63cd49a992bd2966fb461709)))
(br 112
(br 145 (k 5 11 0x195394cc09d931d5425e8a325c51d2d923289db13614c551968874be1f0d12ab9) (br 133 (k 6 12 0x47a8cbb0952bcbf47ace3289551d67295565caf4598aa338bd5767287c5cb39274ccdf5fcac146c924d5e176a1696a259545585895465b0d) (k 7 15 0x13704b61ab345e76bb17ea59769e8954be1e2cc8b43e2f2b0bd5867e59a56575574e66a4b539a988b3291ea285dd4d671569bcfc33cb52fd5633e6f35849475dcbe851acccf64c245fa7ea39599aa5f2714643a5f2d868bd4d53f8f85f8bb59c9e2efb)))
(br 100
(br 82 (k 6 14 0x10949c6d9466795e5d5275e9945ea6a4bd3d84adaac95ea78bd40e4ec72166d885c25279a86dc2c7fc292a8f0990b43d0c44111431cf2751746523d1911e4b9a52b45) (br 132 (k 7 14 0x147434d4b7868ca454a36393b230c791c3d270bd31cf64ed238a88f24e9ac34c75999efb12f2874d48cbacd61a5368a17c7b25d3a4d52f6394d3ec0c63847a8cc72fd7a228b331d2aac93754cc72766b0b) (br 87 (k 5 11 0x2628ccb5334556d1238ad650f14685d3c25f0d455197da5617aa32fe172729a228455361b45) (br 62 (k 4 10 0x27f4357d0b86a762b297cc48a5ea4e9b) (br 77 (k 6 15 0x27e969a40f65ec0d2d4fd156390f454ca43d2342c2f303baa7f355361a47cc4aea76a793b6d2764361f5922a96d1431cdf7d895106a385a0727) (k 3 4 0x5f8c759bed03))))))
(br 94
(br 132 (k 7 14 0x1134b2fc4de324ed23b4a1a16e52aac8f1950dbe9a48c852aac9687a8f1950dbe8b4a7b7d187725f75a4b45197f7d34421cbf28efac8ad291d08e4b0b2a26c91cb6fa32a64a390b40d0f8c93b4b4fb2325bccc7da674d51c4b69651aea5fc2efb890a51243d1b5a534a61328954bd3d8ccd499a463ed3316ea8c8ed2c89a5644cb59) (br 147 (k 6 11 0x87415a51910e0f55d455462ccab2e5379e9333ee5e244b95f99c4d5f6958a094b4b85976af12f52d15a0a6b3f1f61474b85a572d) (br 157 (k 6 11 0x1773957452d2c466a6b7a6e86c54464571954a5ccccaea66a59198ae6499abc1fd4a4d97286cfc86af642d15a5a7e6d97699a5e95a472d) (br 172 (k 4 9 0x21e8a9f699cc48ba1ea595e51956999f6b9) (k 7 15 0xa342c8a8aeaa72396ad21c4690f4574db59e1686a1e91cb6fa1b70b3ed2343d3f27f034568204798f0b4ccfb48d0f96b037d4369a2961eabb7d9acc44b6faa6a6a4b6824b491a069b15e879562333f8191cb742e9eb9)))))
(br 154
(br 52 (k 6 15 0x91a9ab9206bf3149c9373b0a0c0d72578db2bcb747cb387cc4a5a5f2742436d562158d31b410eb7512e510f2652eb7d2ea9cc65725789f5b9666898aa5) (br 46 (k 6 12 0xa32ad0b2dca0cc4aea733b2964a94697c9c7dc243c8ca4798e848ab33c8f31cb94650936847a84b3d05192a90928465ea9191e4686323c94309564becc6eaa5) (k 8 15 0x37e764fd511cae4a88ca5c903d08b59fcc44c5511cc245fc9caf0b9d0b0a27eb94e927173095a9098c943890b993a624c527b6d040f4911c9034cd3b42442527638ca5598a393c8c723c4fe62a8a72938e54242484e853b4e632424b922467dd484a7693a8499ada9ca7719c4855c3d0912763adea98cf47a6ea113d2dccf50996b2272b94fd03296aba7eb3cc485c9e82a50dc9e51950451ced7257850573031b70f2be6221e86d2d2f939034ed2731425d7298a4e4e58dda939b3d04d696e62931baa7aa12769cc654a51)))
(br 160
(br 58 (k 5 9 0x26c7d18e4799e5c90e978a2a9e93b1cb94a887255a2a5) (br 52 (k 6 14 0x2ac9d2e427c5cb6d3715c8f2bcb333cc5529b4228c42acb323d4a49d196b5725fa54939455789721572d1) (br 46 (k 6 9 0xda4a9a3271f4665725988f6298e49cb32e46dab2b7c28c72168cae52a37c7f28d2712a288c736ae5a2a5) (k 8 15 0x67a6c47abc329562074549d8e24ec7598af0de1ca443f8ee612259e0f43c904a6a32550aa890aa4b8e4c48aa8c872615ca944892a14f49d8e5cd2d594f4329365cb6c32889639729552914136aca9e93b1c8f4a8c4488fa9892ad6a9a49cab10b989034be4ec718e57b3c43a764786155b1423872148aa565276648230ae54a56531156678ca2073149d8e18572a5229b4154ca36cda40d23488af49d32d117ea68c715ecf1b663ae54a2bc5158e5c8c79396ea5c286d18927194af10aa52e5a251))))
(br 172 (br 52 (k 5 9 0x19493937515d49d176af4243686da476964451195a21e52aa5) (br 46 (k 5 9 0xbe9a22cc63aecfb2750f271f43ec24ba8c72e4da6892aa5) (br 40 (k 5 9 0xb33ec9d07993a764596a9b0da2290f86a445a96e679a2af05366245e4ec733cb9369a2a5) (br 34 (k 6 8 0x4249d18e5598552a8450a8a5593ba5136849561b4ab2dcc552e4484a46988a15f4b73454a5c99491a2e50a9b69) (k 7 15 0x59c2cfb24c9d14549d152d61a33cbb6b54d36879194b54a9a2af0af868cf369f40f29790f2743d3986886aecc73692a6d9a29b12724665c886d434d1bea443ec5baa32386c24425276388767893eb58a45d722be8bb1d7d5a415136ab23c6b722be99499a4eb922acf4a891973696446d995a2a5))))) (k 7 12 0x11715e99ced6d53ca5aa2a295e0da9199a5b3121abe95d4354231d3196c241a2ab16e6518a5b99e4aa3e76639034b5395c94328c8ba8f3d4be4e36d754bca31725f4b9d093295988db4f4b921298972be9b485aa2c8afa2f298aa32d2764dda7aa516321fcb928b19d6a548ca7e9695e63972a290348d0b4652d84b469aa5))))))))
(br 91
(br 94
(br 129 (k 8 14 0x1165c93b3b49c4ed3f53973090ab22d4e29c53a2cbb9ba563163d9439d93c3359a4f2f26c26d164ea62938a726d374c612599315c847c25312e52727c844bd66424b9538539772f0fd3f4da8c56c5742d3609d979169fcec4c91e5f26d4e4c53f9bb6c459665d8b34c51590b5c4f53a9f9514fe624fe4e15b4ddbe3a5fc138e62dacd7965c8f4c49f9662d663731b685d9e1248c4dc545f13ab36b886a6c8f29c9f28c51a7572bf) (br 133 (k 6 12 0x15b25d431733312e45a1eb30bb5354a2e5122e52e59899b5cb92ce6321243670b384a628eb6c9ba3e4d84ea7d66a32126b94613ab320ca31fe4ebf) (br 147 (k 6 13 0x23cc52fc25e0a398d6aca425f8ada561892f5126aa9a42959323da750999acc12e39ace0a908b320d535fa6c8fa6ea31ae959124d946bb) (k 7 15 0x4fc4fc9d426762f90556ca3bb88b6b8a335d773331c2e4a54e9169f98e295095db6c398fe4b95e1731f1dc7097239a9c2e491456764547b39afcaf5198e55c97cfcc707b518e6bf4d897a8c8b18b51ab69d89ba8d2f2d8bf6d8db4b9173309b4ed464ed173f59839909a9a1aa726c97b5d77231672b0b32be5ea3a0a2e4bb386569187f136479669d4c5092bdb70f))))
(br 90
(k 6 13 0x99a7695a17212fa3aa6a8e93f82c34415213149b4357635d0b51a7c9a81fa04758e89b35d5f64826d5f4fe76d72847552853b24a5c18c335ca526d852fa8e9930d4853255c0c938adc760685a46d1)
(br 98
(br 130 (k 6 12 0x5dcccdb27f3b05f98e4b8e6b32ee5614ad1618a8accc32ed6999c9c999b70f1335a54aad8934cd2e25aa0c9c4b9173b475670b) (br 144 (k 6 15 0x8aa62ae93b5926296a7f6525a4e9ae6195e5cd3411f5bd033c9428cd15151569a2630b47c3d9693aaca943253b35) (k 7 12 0x1534d52b3449dc34869a3451029a94a57d4d8ea4703103868fb1512b8ea5a4e9234ed2b12b2ce3a64c0e1a40d279a90d28b1d4b5a32f26613356e3ab321b31456068f8a6a6a9d9ae98a3b030f7339189bc0d2d16698c9cdf85afc61a82989722828127559534d1528a59a8a69573311e4dab65fc0e3adb)))
(br 82
(br 104 (k 6 11 0x1911046b56455b6d052325357d4d5191e8df45527a092782cf46da569da069188b4fd51424a8a138d0d745a7e47e1315a697449e0aa6927b2cb4918ab5354648e5e6da0b1d) (br 144 (k 6 12 0xaca177d634bec1430d665591e30d3623d4e2adae564695cd3482a7ea693b565054fd4dab94deca129d21e40d279acf46f9764bacb2d) (br 154 (k 7 12 0xaba069fa125d0ac9e5674bd4282d44979b682e3481a7e4ad3340e4e29b0f416a284884b1cd71e9815071a386eb3d119415862328fa135f2b33b2fa8cd3461c157230d4e146b340dae9d127558ea36d274f6771d) (br 64 (k 6 12 0x2b2db1046b28d0535a43c95c9c91c0c7b3d27a4d0db31cbb5593b3a93240ebe82c74829b631c9f4153f4acdb5c94f2d0a336d6682a7459a06d7) (br 44 (k 7 15 0x489056389ea0a8527d72b30b336d035ca0d1f12740d3a4bca363a246d8d697a0a8f12b27cdb40d729b2065d8db61a9c8283d27684a0a26a15459e9058ea842bf3b534a381b5c4f52fa9a7e4152f958a2d352d5f5654151d665b7ad) (k 5 8 0x27ab3acc9f2a69eb1d3f0b335e7a1e53b0311d5089d5c966db))))))
(br 138 (k 0 0 0x0) (br 152 (k 0 0 0x0) (br 130 (k 7 15 0x1429ec9c5d9be99c745d97ee135c4f64e6ba666db4430e1be7f2747d66519b647616b905c97f354864e4ccc722d868795608cae4c326567272ae564fc61c3db6087acc8ab92fcd785a744ea7e6504756727958d72e6166d87b1862c837c9d726b9338eacc974e9d4639ae2849724ca342ce15c842ca2acd7442cdb28c35213122d0b328a82752648135d3a7d) (k 7 14 0x48d0b25eba92faa8f2409933515f64d6435d1f43d2b30caf64d3425f22aa8c32be9a64a641ec976d95b9aa1a97a5631c9d98ea6933339186dc8d2b9f8ab26acc9024ccf4257335984faceb6a690d2e5124ed4d91afca693244956a327edb21a40a6b2f818992073d28c4ad66576b640e7ebf4be4f1d))))))))
(br 111
(br 82
(br 104 (k 6 11 0x121599164dcac4d4b38fa568b8b345c974ad0f6295edb09b5c96a5998b03026d466393e9d4b5720e68f1ec9f24d2b26d6a6295f0b) (br 98 (k 7 15 0x1e4592068be64812bc408534ac3f10e90ae47322e82b1c9090e57a3cda09721d7263869479b4baa2db450e167d95f4153b6d9663ed1f9f90b4ece19587dced31516432d22a0b65a2e92d2e5b53689da635358450a5b4528a3cb1cb99088b1e53f2bd519ad34829054083ba566d76495d5c879aa74417322075a2766b1d) (br 83 (k 5 10 0x29ab9474cf3242627dc0d7240d6a5d99e9b09dc0d725d9fc59a6a95a1ee1) (br 89 (k 6 13 0xef4d4749d2128ecf5612732b23a12a90cacfb178aca6a82cf49d477022bc9d476662673d474723ec9c4ac378be8f8eec32ecf20f66d4b47d4a94623e8eae5b69b0bb2e5f68ba56e1) (br 80 (k 7 11 0x1f64daeccf324af30c5c99e5d986578558fb0fd8e7913c5d98657b6eda6d0b92a88e4ac63c2e9a70a4e5d1272a8fe4d87f26c5a1264191e551fc9b36895a4e7d954ba70cf4424af85842aecb53f936204fb255c27d) (br 87 (k 0 0 0x0) (br 92 (k 7 15 0x20699a1e8f21f2b21e16a96a3c7d959fc4d53b3fc7c99a1e4725655c9c2253a53c732ac8909560cdb4869eb991283a19032ae560e6871ec43a2e8325c8f2ac9aa8e3f0b17655b841647b47cf29f89791ea1c0d2b8e86da68db4853f4ae5a50d9d9e93f4ac47c0d3a9b090a3e6d176da4269a4c54d6256d505273865a5353afb) (k 4 6 0x40c4098ebb20acf324b5))))))))
(br 130
(br 142 (k 3 5 0x4356667c9d3f) (br 112 (k 6 12 0x26e50840cfd2d86becc342c2be663ee7e87a54892144cd2f47d6633d0f4f89ba5e8faa24aa66812ae7e85a2eb5) (br 97 (k 5 9 0x22caf1274d49b465669d1334eafc13b2743d665d95ec52b2a7a664d676b5) (br 147 (br 103 (k 0 0 0x0) (k 5 15 0xab09fc34875f886a429bacc2ccb52ecaf20d4386a6f3f21d8a63bec4e90e57ccc2ed130b)) (k 4 8 0x4e90a5a98a5d9a24cd233b)))))
(br 78 (k 7 14 0x24ec512e9f84bb0c59ae56a3498b3518a2cc979a9135953424431599125a54d2cc89108a6c0d1f42d27a0855accb4d36b2504895a54d16643a9b5916893d0461967592287b1266dacc971225c9662ccbf315865d2884bca393a1228e06b325c2fcb5316069587d2bdb73f4094d2ccb929ac534c7440d4e6395e29cf6474b54492ec9) (br 90 (br 100 (k 4 7 0x186859f65d95ec51f687a06a7) (br 112 (k 4 6 0x474fb1671f43d0b09527cbb95a1717) (k 7 15 0xaf2569fcb49f95e25f0d93b0229e4dc84bf59e766655324edeaa30daca6227e81ae96d5749a26293c3424f0d5c95e81288598794febabeae5310f2a8b0cba9ecd4438e2618fa19f274fc4c4b33ca7f033a881acc974fd031d))) (br 98 (k 7 15 0x1274b48c919142a08bb6d6758d1a498df4da24e40a8498df61a2335d2169b352665353f9592b4cc99c7d664d459a7e96c351f7d9315349785b8447db69998695a162e4a727e0610abf4bd3f93c741169f92e57c345d5090ac9) (k 5 10 0x9592b3ed0b86b84868fa815042857622aa32857e3854ec9075566aa4fd2b42cc343dc296ae4d1))))))
(br 81
(br 82
(br 107 (k 6 10 0x24e8bb0cb313593a3270ccc68a6a8bc8c4092a4595e4fbec2ec9f3250a19ea6a3a559a88e9564e0eeb9344cf2d4c92ecfe4fd3753c61a3d3703) (br 104 (br 77 (k 5 11 0x2068f4fd2f48c9fc7c4be0691a4e85acccf206c724e23d3781b0cb5) (br 63 (k 3 6 0x2066da3c6b20d1f) (k 7 15 0x41c666e465672311e6391d2ac0d1f11f618552ae0727067d0c6dd6d4f16a638e4a1ab60f1551e127c5a3c47d0c8e17a8f298c73589bb3cab2bd0649c348561cec40e676276128edf4578dec75992d49e3f0b))) (br 89 (k 8 14 0x1729d58484cf46045eed4397d8fa4f47d474bd54e66276072724e3b93d49d134307e2793e22d1e678a2a4efb474baa866da3b1748c8e4f52d4749d2ac6496a4e3e97a0de8fa1c8fddc998fb273b82bced1d4242747d476de6f0facf2be321549d0b9968fa4ec848e93b3524e8e93a3ea04189020f25a95075130b27e4f48a96abd24663a432d0b25c98e9d2b81f9dc872068f33c562f48131c91cfd034c9038e90b4bd1f4fdb69b2869f9532f53f4d4b9918a29925ccfdf61024fd4d85534952f6164562ee1) (k 7 14 0xbb13b034fc8b25e8f99281a7edb18647b1c9fb1eb78fe4f92329f0b36c3f8de4fa0c819066b9b84cd674d54363c2d1714f85a6697b6c858fe2ac0d1e13b094e44fd7a4ea3b031865dc9c36d1ea78df0b4d85da4e6383b0b106479fc4e9545e93a8ea6e3e204592554d1b690cb440d368ca1670af44fa425ea75f6b9))))
(br 78
(br 89 (k 6 13 0x27b051d4bf3447d9a223e8595d754d8692452357837c9d721bd3d255194b53516b7d84933ac9336c499a7681cbe3abd05ecccfb938c7a1875516169909b1dd7a265a2db) (br 145 (br 156 (k 3 5 0x136578bf9daf4d7) (k 7 15 0x54cdb574bda869aa774b17a689925ca14c723a649a26391d5c825e6b5f9a226c854654e513ed7a4d50b5a9352f4631fd1942cb51a8b92d51303135a58b9428b92f51981cfc2771d5366a1c57a2fabd8c850afd8b3ee173321286a172d)) (k 6 12 0x99c74c91b63ba0640d362e5f640dae26681c75411a4c92650544d6c4ee3e4edf685885af67b31c226971f84a8a4d50b99a5a2acbf2f6074d17a5598e448c929ebd2ac8981a662f5b73f)))
(br 94
(br 83
(br 129 (k 5 9 0x1869518f53e869a953585378c9431fd372fd37091728ecfc8b) (k 7 15 0x28ebda87090b94d66259c845ccfc25ee1b0973334dd1514f4089fabaa5d4ca9aba6516a4cdf61227ee14662a8e87dd5d334fd390af70c566e2a22166a70c2470c561a42539212855cc8c5d8b348cfba893fa1a6a4d6671f1b65d98690a2b17))
(br 104 (k 6 13 0x82a04db48c4fd0347e12b690325d3f938578f4651c4b52663a424b92bcc35b527477622b25a9ba068fa2e93cbc15e84c2ca1c0d9e40d1f4b8b930e47970cab6ab25aa137d1238ca4f15) (br 92 (k 7 15 0x20461232184c34097423285a44ba2494f244b2244c2350591245d59c145992e828f669136438fb20d2e651034e5364386a04e3ba6c634888f11e3ba448720d66988f6751191fce1ae8af36e5a42c7f386ea7d0c396a129f8ce558849c3194f425d1f408ea9b5995d5d53f24f2d25a8ca6aa6c24f69512321859893191961285) (br 89 (br 134 (k 6 13 0x1433850b1473790eb9b0a6791d49e3e17882a04b52546924485238912147d47a6c849c28ea4e771c209afb48d0b4dd1f1325a87536bf) (br 71 (k 7 15 0xc2a6d3d2fd19454e112d938c959559849674d5c3610af7da866da07c30e25a90a4f4fbb5212708e19be644da3242d2738567b0e2c57ab29892d455c22327d134b584df44b64e8e8fb9da8649e6622e076f1574cd27859094edb753) (br 155 (k 7 15 0x49d3b4748f97f091f6909b72d0d25a8e23e93243abc93ab25f6122bd3f4bdc28ea0421d363b8735f91d49e32030b5466129fa5a2fd1914d5e458445f53584ab29893370a3a1f0ee23a812bd362557e3867a2d13e6797e578ec2337d4d612ac8fb4564e7092404a4d14c8b4082a1a8c22e8593a8e222d6a49c7142d324c5093852a57) (k 6 9 0x9faa296c9c3eadaaf56439919b284dbe96aacc2497a4e9aa2e85b8426d1f42e122fe621339797f2342dc24ce4f53)))) (k 7 14 0xb5214b08e68698e9748d1515e8f91e6390c578af40d8e7b09921299a44399c499a72daadea990b3861b235347d90d4ee473f2892340cfb213192672706b434439195693b862a3ed332b2648e32342c49df68f8e15453591a170d246999cc474af1ce46999f6c70717da16ab3d861a4e8e8e684a1b0326d1f1368cc8c4de128e93686c2d9ebf)))))
(br 90 (k 8 13 0x384995947dc142cd157da46212accd49981820a63354149da2e82ae50b115265758bb86ba5d016a04951735d59a4268cb442efa0a849eb25ca12819a82e503352884d8ee44acc91b5c2890264cd4ea24e8fa2e81a46a1df459a16754c8619446ba0493987591869982c345d53f186af4ce0a42d17709f44ee1a6888b9a30b50cc393886a6f2349e7e15735156d199868d14c1a7667c3461d3f9da2eb92ae071d) (br 130 (k 6 10 0x2fccf2669093336e7eba8aab9172911724b8fb4ccdb9f92d4485c97ee136d6667a544a8b34758e5595e2663da557e61a64999b62253f33c9736d2ad1) (k 7 15 0x81d3464a672719268c6431c7d919861f62ee107993a128a92712e5f9b66798e5d94e9b10993a2e45b0cd7649032e4618c364d0d5142e9a2ea84b24b91a45d212939d66a324c730c5f9f661c9c0c7acb24792864693c55c30d))))))
(br 71
(br 129
(br 94 (k 8 15 0xb327c7f0fea712263a944f87126d666d95612eb318e1bd0aa527caba8861a944da16b32af562cc9f2ac48a9515cc99c4d906559594d493d4cc726b0d586a24318e2e459c74d7338d74c486b331d21dd4b50c51fd4a09637902bf36d362ac972649b294b5618a52429f4644ed4142cd69b2323f9324dcf4951151c53e4d92abf6b85fa5f6f36ca8c363a8b24e9e89b1fe5e2953ba6a164ed3d8e8a6ab2395b4522867f26c2fd122ccd4599571d26a9bc2d6a4dd4d42c9da7b1d143476b285a6ab5d28529fc9b2d51d42f222943d0fa40932b5be8a533d313289eced5d1219da4e9ed949da7a9bd346dc744cd379095b33d4d9e9b7358cc2429cc736cfe4d86b98ac326c9f31c8713e63a5462b6c6d936639f6bfad8912e49b295594251d59875254a523a51554848beb22b0c85a59da3b195069a9d) (br 82 (k 8 15 0x53b0cb319e59b1c9e93ab908ea2c91275866795627a3ea3a852757223ab9344b363c644251d166ada74ab27095599ae6d95615645c747d2756a2ccdb63c2c5e537274c69b6a5a125125d8630d9e19d0922d561ae9a94253a2d0914e9d5a8c336cfb2858e7f03f9164e46f1953a6b6188b5a93e16a90b0dae2d5565985cb1c9d2d4ab35d0e13ab9344ab6da6c45aeaa888c9b468c554515551a68fa8e9214653ac5) (k 7 13 0x1152fa8aab61769ac51f430cd742e1a9ead49d50459879484bf1668117e5d0f35d4f56a0bab32bb315358a2cc975353a29a40b149d34cd42cd3153569a8897c38d1262ad9e58713e55a2c2ec2422d664ba0440a656a1a4b52fc618e6488ea4f8d24cacc9713d5994253d353b1d)))
(br 125
(br 153 (k 6 14 0xd723285b249a898c854b36cbf85ab20bed990f094ec4ad6663957274c4d73193135ce2bd242ae8bf2e66a95ad515054566bd2bcc72fe4e2fe7705) (br 99 (k 5 10 0x25a485176195e0a237a1c9559a949d10b0d23261d1949d364a97ebd0b320e4f05) (br 147 (br 161 (k 3 6 0x5ca8b174844dc352b) (br 97 (k 6 12 0x13a3cdecbd8ef9313a5283cd1d664d63e7314a26ab34e8f24316a3e8a13989aacd3a4f135a3ab621a3e2b9064c94a9712d5a93a529fc4e92a9883847149eac86d6d6f59942af) (k 7 15 0xc9073c9839e4c978664390c8c93c3996d7a57c9d2657e5445a9e59264d7b28e85a3e7326a95a2e47ce65bd98b5274ad92b48616bd126b92329e8fa52b255e0da1595ebd2ac994bacc22e95a431959a0c23ebd324bf599ae2fcc9294935782bd7a5f992b3218af35cbf29891274c641822f054bd7b255214ad7a55932b335d2f83))) (k 8 14 0x2fc9d93626d156489b2757eb318c5f9ae31e0c50d4e4d9b62ae97d4dae55882a6cd72ad72172cf41884a2abd36cab2656655d7f50d8f2128292d86a5690cbd1747c4665ebba2e8fe4d864bd1fbd842d054557abdd5ca19870d1532ccc39da8721242a1966bda1b2f47c8ac5ede971378490997a568b88c8fec360c98d0e422d4a59ca2a45c49a872fc386bc8439a96a1aba85c2452ce6f619252accc350edeaf))))
(br 109
(k 7 14 0x1454e8cec34851d0a59cabc8b272adb1d15056e968ba579360d43578af4b884d4d436388b26284d7d8f172a2a6e95abd4f2fe670b0a1618c32fd8e598529863998ec50e663cd54399c7c1129329e8fab6a6d4cada3f3313685acd7247ca6d3d8617aadb16bfa1ab353d1f8495b4ce630f)
(br 133
(br 89 (br 95 (k 6 12 0xce27885274872703683eaf244394264f7b13a5ab664aa8a8bab74b4cc5d49b2bd8a8290a6493ac708531d3657a668b) (br 74 (k 5 11 0x3848b424a5434bd2cf331474cd594864ea2a7670cac294e19593b85212a29c319) (k 7 15 0x23f094ed3149cb92bc18ea5a2a7698a4e5d16a4b52193893af4c5878ce0bd20eb690b45195786d4747d2150d63a1c908d15a8fa4292d4861a4e9e4578e163a3a908c9cb421d449d0a596aa2ce8d255ead4b25ca893ace9cc95abe4e47495c9d3b9989aa56adc9c8b2be1f05))) (k 7 13 0x3e9cc855293ab90a5534896899225572af0e6a1a7cd7112bf0d12d57a628b50c649c9d3333831a56b7d0d8320c9894b33578fe49d4b296b7d0c5eccd2eab18ea585a97f2724f5713e6bc3c5597e4fd2ca616d4b15e6b21cbf318afc18828f2c714acf2bce631cab2bcbf49a6c0534b99ed747e9687829d2d566394b5f8cf2fd062ac9aabd3731cbf4ae668b))
(br 97
(br 135 (k 6 13 0xab26d1917a829922ccc952da4cd8d6ae936b596b39a974d137311814869a2cc5e90252993695dc86ac2c1d36b28a8a519369143c1acd1593915225c32b20a9788fa4eb35366a1664bcd5155365733) (k 8 15 0xa5cec5a5b7a5ab6af31c5798ebdcac22e96566ea5798f151668b8cf9b9ae1668b95e43ad89d917ade4c4bd6fad92fc1aee193179ea437b18e90b1ebfa9e67d2c33ed6a58cf9d9ce861f51d15b4558a255421453b485662cd5b4557eaf0c73454a24d6620b97b497b233ab2fea3a2eaba3b4bada74465214370a476d247519add442956b82a2a8ccb6564ad350c7ada6ea1863a74af95c151930b212b6a1a6f094553199c9c13a9712e90a2f43a58972188bd2c6b07993cece64251614b4b6394b1ac84cec2134355a76970b3b45216285ed34b39aa2c318e25eb1e671f))
(br 77 (k 6 15 0x1fc6718caf0ce57a4c51c2f15c3398e932bf5b75e0a0f25294c6fa59834567a41642198931bd7e67a1eb3) (br 157 (k 5 10 0x17ec517e449a24b9594d4d1576b657b17270bf97e17abe2b85fe4eb667ace4f2b) (br 149 (br 135 (k 5 9 0x314e11c296ae412162ae4af1278356ca9a6a64cce4eb3) (br 147 (br 73 (k 5 9 0x8289e2952a908f2708e1638790e15ca54bf4855eb3) (br 89 (k 7 15 0x972bcab2be12f0e2ac432988a96c4b37d1c079a3a7d5f2fce6639835786cbf97ed7abe2f17f67cc9a87872fe5f9be8fab13e54ebe5f95f5b20a1e42b25caf5c8a29095c61caf82992414bf8ea6b330cecf) (k 4 9 0x121a8b32a58f296d4cb499f4326b33))) (k 1 1 0xb3))) (k 5 10 0x629cc875dd434d4a9947908294af424b75b9a95b3d8671e50955c9c50d474d64eb393584a630f)))))))))
(br 61
(br 66
(br 78
(br 100 (k 2 3 0xd7294c7) (k 6 15 0xfea724641b5c44acc21d7a52b442adae8ea4e59b141bc77484d10debd09b87b6d663f90e10533acd266b8fb36c7f5392eb90c521e4e0fab38e8bd1d4a514a7922572c7))
(br 132
(k 6 10 0x385352ccd12e4c913d475023a932649c2b51c242d3f3ed3340d5616a9b1fce18684d92e2cd031934a655caf4084812f5722ed56a5)
(br 69
(k 4 6 0x39154539f64cd56e12071d20642d1959956d7)
(br 159
(br 109 (k 4 6 0x29a6498b450c581a8a63b171d) (k 7 15 0x2cc172a28928698eb326c59aad4393cac4d57687a5e95ccc47576639372311f59926a194324d234ba6648cfe2cd434cd4548d8efb1220faa5254c528248eaa32a3221af5722e6c2a2843c753b48d4d4d61b03))
(br 186 (k 6 13 0x9aa0a8e9c30d5141957a8294aa78a52e50d988ab6b9c2a29035163a671354161a2694a9e8b52963a790e18694a9ea3a55) (br 168 (br 42 (k 4 6 0x4d49541431cd182c345c92b3d21b1d) (br 33 (k 4 7 0xb52070d10f40e1aab324939736116b45) (br 15 (k 6 10 0x434b5414a54f431d4599a071d0932ed0b9386d97eb926270a9ec71c3615166642cdb878872960667) (br 51 (br 109 (k 0 0 0x0) (k 6 15 0x17e8ca43275ec156b320c9393a730b1fc9731d0f25687a16a2ccc324d72fe4e9998efb2672329a5ea3a62a1b03)) (k 4 7 0x12121a64a553d23a86ad5050e12e87aa5))))) (k 4 6 0x4145296a82cf452a0a5ac7470a0b0d)))))))
(br 78 (k 6 9 0x10b1c57a6b82f61acc35d5e598c33f992a707da9c82294fb49e56694d748c873bb1457a3a25d951e52136c6a294d79e8eed1) (br 85 (k 6 9 0x1155d50951cb51091352d4a8da810c335d1da384d47502c509529ab2c84d19687f3867a30cc7344da31cc53463aa5) (br 99 (br 94 (k 3 6 0x27cc520cbb2bcbf) (k 6 15 0x19c6d22d2a3ca3a2252b26e1a2560ab33442469b3452b59a066d9f6c509b21d8a829273a8dabf04a94c895990621c951b57ebb17e3ea7caf)) (br 162 (k 5 10 0x1f43ca9a649c30d0e11d54d4761a475023eb14ac9c29689aa6a3a3ea942691d324756861ab5) (br 134 (k 7 15 0x3d17e1c4795d916951765395410e50986c535d764d09b051946d1664b93e751f4af15e9fa124c51d4243298a61246ea42cdb20c82b0c1f6ca84c8e5a49e2abd13b24efb40d23be8a8c25315e8ea1f6a1a8f7d1d59249c4dc0e3a27e554760ab5) (k 5 6 0x2d468a94c512a4d0fe4d98a38af4315764895e7d)))))))
(br 56
(br 76 (br 78 (k 5 10 0x62a1a48cb336d7b5921a5ed3424d866bc1435c792fc6b9dd3d8182a2796897eb32253f93a131d) (br 94 (k 7 15 0x2bca709b30d0f49e5ab78bb2d4ce2d45aa6d1648d5e0f4915d4cf454b5b09cc2fcd129e6eb099498a3a48d311865ad2a2a2ccaf1e92d41522167314756b0d03d456b23696a2d4825672a1b4fa8ea0462986c7) (k 7 13 0x14d324acc9ce11422ed4e559ae26c894ad662cd8e1fcaf22d2d6190b29cfb24ec370833916b3284d729c26d667964c344b4a117d3c94359868709866bc3481649213444d4369a2ccfa434818eb1435cbf5991223ab309a2ea42408fa9762c1455afa828bf2077d1c365166c9415219e86d2544acad2196850d27316b23eeda4ed2384df50586945079415664d94262c363ab5))) (br 78 (k 4 12 0xb3105236ba4ebd1d54d4151d1f509) (br 94 (k 7 15 0x1769b244bf29c9f31cab2ccdb16a2056622a40d669b55836a3282aad2210e70aacc709b1c9cd3e6727e2ccab29c9f6b922709038edd42ac9f3390e48833a6c55a1caca464e4ce3b5120636e76206393146b206a743dae2adc240c9b8ea2c4343faad3623a8112457194439ccab1ae70d854e20a8ca8e25aad2243) (k 6 10 0x8e84da430d5a9d48e8da4253d4756a4da044351d508f21f56ae104d1f56ac91c264a544f51d5f9a23858f05))))
(br 51
(br 66
(br 109 (k 6 10 0x2069f9669b0b32ad7a40d33529022acb32ed339dae45cd142cd7a2f5a25f9762948c8cabd205730910b99a071d) (br 93 (br 130 (k 6 10 0x3853b1664b94a2e50db499ea8c9c93939a18b9a872795cfc93a1650dae9dc849d90e4a97e5c9c333) (k 7 15 0x85a04e1265213244c9024be3ac50faa6a7b1523ad0a6ab49355ac345067a474a0cf4879a8b91a44121cda4f4b24f4509b5021666b97236a134d1727d6353d90a941651788a2ec346d1f53d535414c90d4266a425929521a63a4e7089b2944a906ab6b89b2649f6287d1648918a8143566bd)) (br 85 (k 7 12 0x9f2fd0f47c629660feb9314bf33e4e8bcac19f2795cec31459afe4e18c432cc934b916314b926aa3afe6663bec4a9276299e0c6b320ccf5f8bf9985e94b313851d63c2c2cc9a84e25a6d7a509324e83fae4b342c59b1ccf5288e9264ca6d8b03) (br 89 (br 99 (k 4 7 0x4d48726cc551462cc481a7f1d) (br 92 (k 5 11 0x11f4ad431272f8de8fa573348c978cf95a76a9a873f12b24cc6629369727ebfade9799f032570f) (k 7 15 0x4253b4c485a8695c9c2f46d488bd1b54a84a051d282a6d145ea3a45895ccc8b26685c0ce7370bd22c9743c81ac90b3169a2d4792866a3163a135a8b0ea3a7295a869dc9cfb22d0f82c3442d4a4d8a535d0b18c9b5e89b5f98a9d))) (k 6 14 0x42d7e6394a274a56ba2c9390b638a56ba6c93091a6d7e4492e6389b4f9265082fc635e8ea9b284d725c8124ccf5c89b27c5cb1d4b03)))))
(br 98 (k 8 15 0x40cdb0bf1569b47cc72f8bd21cc48195621d814cc7d2742f47d40926919382f6066da6c7d2466249c8b4cd0f6192745c3ea04950914c64e4598ea6c35c20bdc0a663ec9c618eacc5d90f6189b5066213655987595064e4892b70c549985a9087328a70b1cfa07990d14554b47da68774ea3a0c2289227331c9d5e89d2f51d1f5024752768a945593e4848729e68c16ee53d2b3471a40c9f30cbb1f4834ac489c2b3b08bb2acb33463e379b697) (br 78 (k 4 8 0x832247d21693afc6888eb46162a912318fab3) (br 94 (k 6 11 0x2ccfb3444acc67da064184acc61cacd77270b3534d19089f2be0a6d97f0b1225783ea546b414db398bb30cdb2d4bf2bcca25489144692b6651668a9f49186a6c689027f27e4fa06579865f8fec7) (br 90 (k 6 12 0x1215754220974385099ea542d0ca559345752b4a90290cb4328a9abaa122502559b48bc7415993bec7f50d23be8ea2cc414fc9782a3b0d) (k 7 15 0x968da9b19296a832711759a56e10975598e504c925c7f0ab1789a31f029b18ee19e8d109b5091268b1c688fe4d9c2ab142689ce9a136939c244accd135d3325e5aa50da409a31d1426b956579122854d35d661fd9e42d8e26cd76490b3ec6370c349f9122bc9b35d66709a2638599ae4daecaf31cc352c146b99e6395e82863acc638e69518e6d2054a7d))))))
(br 46
(br 66
(br 132 (k 6 12 0x9d294cf3442754a8e902b90bb43d233fa4e5361629c81a1e85aac99a1edb8c8ab32919176e1c8af42f53e4e94ac903854ebb2ad7a3e82966b039ea3ab5) (br 78 (k 5 15 0x14e55966d708cacda22cd8e64a94224694d5191e505474a1599f63a8c72fd26438932cdb6b9) (br 69 (k 6 13 0x9dc2d19514ab31ca099214b0343d33858b55066a8c881a662aa1f0b464c5b5886c2d0faba5ed705094e55c3e564ae66918bf5153385933435f6e125e95a462aca581a1b1d) (k 8 15 0x5eae51d1425ca62a2a3a9105aae489284d18588e3fa942fc835ea1ae117663863d346ba77353251d255058c9430cd2317e9310c515728eb6c4197eab3f9451f45e942911355aa0a40c8336d7ab916a86c74325ae2f5220d31893a1c4366aa692f8e8972557ab90a15d90655b5d8a17abb1f6ab70cfc8e88eacccf1c2c734450ae60a105599b6b931c2e5199ad356d18e64c84d10b3638e71d52954559124f85392eb95998e4c9a2102938932ca1b1d14e21d311d52e50cd45592663b858a6491d2e47d3856a2ecdb24c972acd727c29a5511c9ec84595c956b32d4c91722387270b1d4a79))))
(br 161 (k 6 15 0xbd2d4648ca50a0a2ad6b3f1ae6892a5acb431d4a8298a4dd6a55031ee75d1150d484639b74f4acd1628fa0a2d358a32c854a7916630d3b2451d538ab2cdae9d23a2f4e15396a2f5af09) (br 151 (k 6 13 0x29c7d254d129abea82274276b30d5b48ad15862753f9d90d9890f48dae8eb14599ae99a064fd3156df727102535094a8b32aca73ec7f24ec51f61ae1) (br 41 (br 98 (k 6 13 0xab15cc7114d123a8110f709af0d1868e8797094b5117b752066392e3f96b3f0d71a4a51f4f235c7d9f87c8694aa68fa550b37094a295ae8b) (k 6 15 0x1091c315067a3aa11b49535cd185822d42449a2c72a8fe255c2a514a7d0a15992a1957eb50d7295098598ebd)) (k 8 14 0x40d1f61a1e989ae8eb148ec2c6198e59b842fd87271a26b8a5274b51fe4e2950d1a244a744eafc5d966bd14ab585848d3ac34744ea3a5e8554aa947d24652b5d8a0f2b308b59956538fe95256b507f4a8daa57085e93a5ac2c308599e4e66396a294c335d164eb144594a22d2a5ab842f6b1a243dae21e5f9f6c34c4346067db5d1d628959f7511669d4b509938bb2d495912b3858b314e952d4a57085da9cbf35c2fcfb61a626ba3ac50fba893a96a132724e8e92284c2c4a96a52b84062ec4e96a550c32d6566897ec514a345ae8ea130b0bf599424a94a5ab842f57)))))
(br 41
(br 66
(br 132 (br 82 (k 5 15 0xa2d126d7a368facea7a8e9cd615148ea0426d7a67aac8e8faa697ab9) (k 6 13 0x384c904140ab2244559a491a3a81386324355914b224c84cb6ca22acb93289f64af486a7a164895ea3a4351d2f4ea4753226c956485daf47d475c2b5)) (br 69 (k 7 15 0x204a6a6a82c35370415657a268fa8a93586915628fb82b5c4c9934510b3157a3a8c52f69aa08bd9a828af5933118e4ed315e89b268d73e87d2f6162aa942ecc75e882d4c9531cda3ea8a86b8497a46958650ee62c36071d) (k 8 15 0xab2425f9b6bb5147f216a1a572714f2fe168c9c2938b73315985a5693a1a919b6b0c3c5c832c35535857a2e4bb324b35153752c0c1c35350cb37d92743e5618efb4ad0f99a464f52f13c952960620687a6db6475050bf36e069b23a5c956c54cc81c9c21c6b4d98a971ae86a630f21e99a46e11f6499b67f21cfc2ea9fc14c5868a52a2b9255155d67a18ea50b348d0286b163a314c92e4fa550b92ac3a4cd039a8b249c63c0d4a31e0a5a8b334489284b2a9a40e3a2866ac51c2952d61a2e4d12845998e64a9515254b59e8399ae70b14c9254b5268b3324a12e4b50b990a94fa79)))
(br 94 (k 6 10 0x276fb4ad0f0914d95e63d0c22cb518eaf1b4914dd446da56344d731e8631eda7f13153d3b1666b8cb09a9881a9b099b92d8698f0b1312065a9f9162543d8698ec5) (br 98 (br 62 (k 4 7 0x28a9092a2445540acc9f12a0c902a5) (br 142 (k 4 7 0xbf4be1a3998f0305556d6652a7f27) (k 7 15 0x9caa216b854514549d3118e82b2a0a952caa2b444c54aa2c84655894c55170898a1e4bb86ca4542d2ea45594b5ac89398670acc6ba9e9dcfe0b0d12a4c5456d9a258531454624c33862a93d653986df468a421921449782934b51d61a0aa5a8eb0d3447b6d0d2488ea5a95913b30d664bc14c92697d595051c32d5453f1ed746889734468b1c9a484a8a435d4fc9fd149fc561b4d))) (br 90 (k 6 10 0x20521095398cab6889409566d04d5990590a572d474ac8fb40d4348efa3a94342c9b8e8c34760b0d) (br 62 (k 5 9 0x2ecc32bc0da4aa8576578792bd66a51862548152c14d7) (k 7 15 0xdae118e558a0d4455a8b432b264a83273867a26c68c2c59c9c63a438924f7d286859a34d324a69924d3865a0f245a6c639fc688db63c2c6392ae136a942acd6166811426d3c90f1d15954536648793264e85861957154fc859f655b372743dc30d043acc899395ea7986708a12bca718eb335cd124e4db0c93c754b05))))))
(br 36
(br 66
(br 151 (k 7 14 0xb324c8ac9c868a7254c55e98e21a4ec24b93153159c8c5d9164856b3253f4dcec70a768ea432b10f49e6695aac4fe76a2972988bd2745e8fa9ea1ab5848b31cd31938bd2cd2199bec64a4e3266253535326122f4c58e9730308caf515849098e972db) (br 161 (k 6 13 0x13d4850536c324b5a585caf67a4aa423ecb38291d515b73f11d1f58a1f56a2d4d1829e4628b98295427a909b71924659e44c95e90d5647917a954f56b09043a9cd135cb35e98a639921d5729d) (br 171 (br 31 (k 6 11 0xbf16aa731cb981a6c831ae41c2ca290d4f51d224f22f51d458aa5caec5cb6c2750d84a8a275ae98972b3) (br 1 (k 6 14 0xa6b2aa0a6a82b5d452829acc431e071d17a5a93b271915e9655ac24275095eae45d97a43a0a85b844269a64acaa096a9a90235c8c8fe87a170949d7a18f0342cdb8e859af4935c8bb42dc233e0a2b) (k 7 15 0x61d3f274a98ca9b93a86a0ad751462cc431e071d1665e96a4ec9c5e9a25099e5391d5a9234cd275fc241cd095e89d3aae42e60a5a97ae10a72ccb9628431c28b193095e870a2c859c30923a795a8934cd0b36e0a0b991afca72cd3a2b))) (k 8 15 0x10b4ac4c5154d8fa6b973032963fade63a1e819cc40d4e6d97e434b95dc8c2f505274db4d8c73190331e1662acc959b62ed0f41839906bb42cdb9988698e5caecfb918b935e0626cc7598b321e3fa069faea4318a4d8ab70a2c4747d6292a829e44161a2e4fa9ea3a550c95e8e15ac249195659a74561928310d330c72e5767dc8c5c9af030bb4d98eb31661fd034fc8635c8726ce1458268fac5255053c8b32e4aa2f4b5848b34e8ac061551949cc51669b106e10d73849b4590f49c860fac5255053c8c5414b92a8bd2d6124e8ac2f6b))))
(br 151 (k 7 15 0x4f52d49c5653626d92564c9a18a12be4f0d08493b35e7ebb21eaf4d8fe2be4e63af45ec140ee9eaccd7176bf938be8ea1857a8ea0b0d25b37514ab4dad43253f2ad4e5f9666ba4e9d25a454972b3236191525e4e13693a7f0d1f6628e9236bb1416653942acc358ae1) (br 161 (k 6 12 0xcf30ca72ccc90ca4266e4b61a63af4754749f9a25ec142cd865e98e64a7410249a25666b91d20b0d50ad43b8b34fd234d9ae4fd274163a415c2c5) (br 171 (br 31 (k 6 13 0x1272a285a4f0d09b849ae8e9863fa4ebd414e10bf508614ccbb25d4e59b1440e6e40a8a5f4bd42d1d4161ab518a9ea4e9d) (br 1 (k 6 15 0x544b54142bcc74daf47d2744ec9c5d9ae9889b4164e8e986c517e8296a368ca3eb842128ea6d7a82adaa89035a93a31a4e8584e8e64bb0cd7629c22b) (k 6 12 0xaf49d512d5051f4578bb246af31d36bd274344d75057a8ea0a5a93b0b1ae98898a2a9b2750593a3a61b145ab84b691d2f5052764e2f491c34754750521a3997ab54da1630d3149cd74758a2d5c22b))) (br 181 (k 7 15 0x13b0b0a7869232ccc35ea0a3a8fa4fd6a9b13a7f18693a3a6bb14628fae113a15eb51669d85891a74fe48d41246bd47459c1495ad5364ecc3474d7629052d47d708ac4daa28590b82a2a2469b49c59c2d7a2569b15e4dc2d6a1fd3a2065da1ec34c461c9d1d35d8a204552d47d7080c4e96a2d4bd2761610b5d94f0d24661af51d17b052569f956b54d8879169b24e87b0cd7628bf414b51f5c217) (k 5 9 0x10b4acdb17a4e9c262acc4dacaa697a8ba3b0317a275926db0c8693a43d2d4fd1d629c323))))))
(br 31
(br 66
(br 78 (k 6 12 0x36d2b4d93ebd0fe6b98aa71035392e6bae4c709b35cb981a6663a4ebf1235fc2c26d4a4c909415594757a5f98a5c98eb318a3990e6b8c55997e6394aab) (br 132 (k 7 14 0x17659a64e13245392aac8a727d372ac53ae63207f4d92eb9149192fcdb1b70d288ab33cbf2ec67a32a7264ca19451464e1c8992bd05994e811657a17ebd28840956bd1f6ca166818e8bd5951d4c8ea649c2b50ab1cc81344b95e89a3e8afaa22aa32a68799ac0d0f49e7a2e4ab4dd1f49e3aa5) (k 8 15 0xb326cab286bf94b4b23a5acf45ecbc52a1b210c5558c55993c81a665d96abf16187a67051455ca3adb043aec4d98aab36c338186b36e4624664aec99a06a3aacdb3189716c40972bb43cc7598559674b17a8a96b3d0653596655cbc99c845993c7d96699c149b8b9a2b6c873f105314e1868a51b682ae495455759e8c74150d3163a3e9543152759487385352d42e52e449a25a98f058694a18e64a95052d67a0ab29d6a52c0c5acce3a3e9e44344161a9e8fb3b21b454d88697abb42cfb18f3370855c0e3a8b)))
(br 161 (k 7 14 0x28470a9cb30d135cfe4b44d1f4268fa813453670a9468c745dc1487a0693a7e84884cb46114e599a3752461a1fe6e63af44494259ad4408ea348bb43d3331d27968a55acc948cdb9f8a72d4a51f4f21370d484538fa4153cd12ab14419032ad4e6b90b315669d) (br 151 (k 7 14 0x48d4b2d14a68cf47d4750d0e6459225798ebd4147da1e435374fe4681956b50735954aa7a4640cbb4cd0f6193b48e621cdae2629fc0e3ac50c7618fb30ce68191d4c4c5919fc40b325a93d45d2a255051f61ae120727) (br 191 (k 7 13 0x47d474fd3745d2b43d0b36c10e82becdb43d1d4d92b70909213591bc84dac57d1cc936e16b327649d4a649b6c309135d8aa8a4e4d94d8593d2fe3b0321a8e9314758a314fe294b5315374d937435c323) (br 201 (k 7 14 0x2cd332f68babe85a828ec0c87a17951ae5fa6e95d4c708fe62ade414e19f8e15fbec9097ecf2169d1f685c9c6b881d3cbf184919dd2b3ed8a2771f4dd2b43ca597f234d857cc4d74251d858bf414951f496a94b5708c33ed0342e4f6b) (br 211 (k 7 15 0x87a0c879b6c32cc85ccc5d9f6315863aa57230d762a4e85c0c324db619664fd0f919272470b998c542e062b2be47536416164c4d76293370dd45058a3f93631646859c3390fa3ec629a3674acbfa984aa063fa04ae204ca1fd0329e679cc659b87d42d1d314b5a28bb2fc4aacc651b4752bc7d256d2a2a96af50520ab58689b18ab324ebf638c542d3d49d3b57) (br 221 (k 7 13 0xfb24e87a0c6db0c85acc85a4f3326e708bf6292b85c8c9f8fe93c0c4acdb4fea64ad66c1927998e11fcc542e4627ec542e062b0b52761642c9fc8d364c58a4cdc37513135d8a939234da16315c339095d4c613ed8a29e67c8d0f57d6d4d863e55533eccf85881195454dcc7435c230d032764f57) (br 171 (k 7 15 0x12d2f47d1ae53b2e4f4d1b3a565fd4c2547f4095c2d5026521681a4e22c6940c7f2b8cb371593867a3aa5a3ea3a6296b450955d96640d275f8ca368ea57a0a3e8849237569485a0b2d4557a2477d1d51d4156b0d12330d034d8c5598c5414bd5fb1c6b95362a169ea4e9d) (k 7 13 0x13b0b166c190f4198621e9561cd791a6c6190b91a067f10d4a8fa5ab8498a9a59a2a40e7e20731454a51f4f22f51d4593a564bf91b14419b643d8642d664554b4fd0f9187742d3d49e661f69fb155f49d0b818ac6b9f6afada2749535cd18590b43c8330ca890f85c8d3617e4dcc58a3ed3370dd45eafa0bd671f6824fe0a31cb55747d315c339)))))))))
(br 151
(br 26
(k 7 13 0x1512fc63aa257b44a1151539436d2766195e509ae6898e29c81b44ff4309d618a59d922988bb41481a94c38e90f48c5faedaec51863ba668195b4c5f66457f270c531d2b45d021573d1b47d4a8951946d1d47d86b845292a86a0a12e55ae47d35d3b3185e94a87c254f4ed1d8c82f6129faec932aca1cecfe246d72458a26a9095733286a7c0c5f9ae2fc7f55bee4e17abb3edc285)
(br 21
(br 66 (k 7 15 0x97464bb8485dc267e8ac8d274ec599262ce4e18ab391ccc16a9b3147322c93538c92f49d2e5275f99e6389b59c0c4fcb3454cf29ea5819769daac9389e3f93f19331294cf818ab22cc62fcbb40e66919034cd2739909515310e72759bec0b981a1e4592e9b1ce12a2a3a40c734cd439da9edb) (br 147 (k 4 5 0x4ec5fc0c2f662adbec59a2b33) (br 112 (k 4 7 0xc5664b52544aa0a328da3a8fb0d) (k 7 15 0x7324c598da678a71a2af5e891d4c693454a828732ad6a9b0fb47cb54da676d09b5284a3289b3a8bd4a96a8293b51039a06a52bd1d2f5052d5364ea67430639a33d4b54aa6a3a86a0a3a8fa15c4a994735a954344c7a198c9d84bd4d233ed866b94d5b47d2f5514fe6240e3ac5))))
(br 16
(k 8 15 0x12aa7284d15b4208c65092a31d662cda26bd0caca9a4f52d52a3a8285d8ff532bc91a073725b0d31d7a28687c35451ccab5aa6c4ee5a21ec335e1a5e8972cc774ea3ac5206998d73984d9aec340d333ee8687c9c1f69586b8490a4e84a7e13a5c9c263c3cab24c909572799a562f48c98ab32129fa6e464845c8bd43612bb21a172cf4c6434b5142ed7a24e4259cfc39967270e13157a2f54d90ccdf616b2717b311564e8ab5ec745e9a2649424ec244ea825eae4484411e45f4d8fea51925e972c58191d09b53c5f1cd7a3454b0913a53d095eae5b685)
(br 11
(k 8 15 0xd135cc702f534c9868a8adabb24491a1eaf31d7a2ed0f1ccab31cd122d4a8290d514ab5aa6c3988e2ec9743d8620696a6e7648dae1f4bd98a3ac515b53cd72fd862fe064fd3156df62cd5b9990343eaf2710263a464758acc96a4f46d1f52a5d52d15e45a54651d46d4147d86b8452a1a4aa0a176871f78b1a2d74ecc6166bb1cc9710e4b94e172bb1ccbe6d89d2d57f0317b54606424d731e7e8ac8c84a626bc3d360c981a4731246d72e426c5f2ccbf81c758a4244ce129dbed171b695c3e324fc56d66b4a2b331666395667a9e53d7f0312e2cd365f9ae55bee4e21a5eaec7da6c95aadc285)
(br 6 (k 6 10 0x24f334ac5e9094c567231095d8b34ee6617a55aee4e24c6348cfe45bec408eaa6a822773f16b092748b5e9920d63ca6c5552c0c2f4c92ee128e8fa31d4a48c932cd72db) (br 1 (k 8 15 0x12750c2b30f599564984d6e65dab6a1accab93ccc87cac2f59f21ad753d762cd162cd0d344c74ad3f45537230979fadea58b612659c257617a59aed3555c26c633157721398bd2ccd0a9b2199899aecb49ce4efb0b53153d2751d505021573f09b5399e5d967091569d22d7a2d4a117e9d6480bd0e31c9729cf22fa6c4d9fd4b0304da9e2f8e7094747d212b92ed7a498bb474b95050214309648bb29cd12cd4adb) (br 66 (br 109 (k 5 10 0x8ca9cb35e9922cda25fc242754a40a1a1669d4257ab924626cbf81a671d) (k 8 15 0x12149d0916653cfc4e9727098e2ce3e559262cc59cd48ac864f3321f2b2624e89746486aee12177099f9098a862ace672329618ce1314e63f931514b90635ed675e9669aa1b095d9315153b28659c2484a5c7f9f86d2cc7321b4393893acca99724e8bb9faf49fa9b2199bec10e3baec49a9c5eaacc704322cc95e93a5aafd0f4d8bf17e678e62f4bf55927095444990c551569d3f840932b517e68972bd274c62cd4f3ecbf2545ac34848b32fe7ebd2764e0bd326629da3a9b2e450a458b03)) (br 171 (k 6 12 0xfb17696a7e29b7b81a4687a6c176fb4ddb47d8b5415375117a6ba3a969454c4d7a98d77db1481a1f2712a2ccbb1f61ae1) (br 186 (k 6 14 0xbd414b5254a135cd131c3b8bd274ab5397e689fc5054a64ab28e8c986909485152bc95c3d3f40cc75e88ec34732ad6a82a6c266c3ac84bb0cc7a7a8a98b144aa1ae1) (br 201 (k 7 14 0xd727698a3a7f242688fab68a596a3a3261a22c73195372bc969230d31d7a82832c34732ad6a9b10f4da9e2cd7e9591d30cd73b91d2f52d308c34ccd77db14cc96a4aa1ae11365f8ab99a062ccc8afdf727) (k 7 15 0x36ca8a9ca123ed15b4324bd33d4e31d66689af430c930cab31cd152a3a1952d14ec98689fd4c81cdc4ed6d9691648c34c75e848eb28ec34819ccab5aa0a9b25a8aa629fa568ba1e918d7474bd4b4c248df6c512b59a2e6398a4a8954147d86b84a59f69f99e2ed3d8aa6727)))))))))))
(br 161
(br 26
(k 8 15 0xbb18ce10c67098e2ad5331e563ba7ab33ec2ae7aa7b5c52a1a63a0a4a97ad114a36a3a5aa846188331e9e1dc6b208619dee64fd23959a2c50fa9981caccfb344d7858c320c9f29caa30cd7318a57086bd3c539f66b9052b3458a170c92f4cf538774ad8a38430ce18693aa998f2b24e7759855cf54f6b8b7a1aa2d2c4347cc7688ac49d2b5994e6885ad7535434d13c8d11e67a2d4c94f432612bd2752a0c752a1b4d2b2bd3245e98b359087dcfc86972689e45c9560a2e43fc253b6d8b33ec2a93a951a24acf462992689e44fd7a648bd3166b2127f052129db6c5685)
(br 21
(br 66 (k 7 14 0x20699937a5a1ca2cf521414db0aba592a475352567a909456d92b36e0b3f0e186a6e99a8a4d4e148d054767f7523a8285ccf5754754a5511d1f58a2ccd1828b317d235a91d1f4c9529e40a4909b719194513257a48d315a8bd3454b0914e5c8be27d1f59a469d) (k 7 15 0x6d2cc4b47d18e6dcc855a8b3d5b78207a36cf47d4b502566422bda2a547461c1484a7e9b8a73461a63af44d8ee559ae1349559ad45296a1e8ea3489b53d2b3465a2632dba8919fc972467e4854d1c30d2071d1f4f21763998e9b1052b344aac512b629a24ccaf40d3f5392b0a71de96909b6d14f5669d))
(br 16
(br 66 (br 1 (k 6 12 0x127434db2ad37514649c24c4e19a93d8ea0a9191d515b73f18a5c9544161a17d1f8e9e4114fb5e98a6399221c935ca742ecc952a1a27a909b7195a4e13257a21b211e56b09) (k 6 15 0xa736cc735d3f062942bb9f9663992e4fd8e6b8c7a797c204ab5d92e63a7c2ee6691a16559b71f10d31d661e50d31cb95d90955c3c15cab2191d414aacf)) (k 7 15 0xc33844fcd1425219e8d1484c93865aa6a9468c745d9870504d599426bad48f8ca84a7e4266e2bc7f2d61a63af418c55599f66b86353a74154fe5a92e434f21a53ac50f25784dcf52d534e152a3a30e0a09ab3284d75a8398dabb25caf31d7a18d3a1ac619dd2b0f25a93e9b3458a17))
(br 11 (k 8 14 0x2cccf30ce10f2c90aa3461643d3f33d3631c9570a951d055a957661c14254895993d509aeb512e488972d49186a6e42d5e63af4858ee7d9ae538d131a741dc6b29c2ad4e4135e9e43d3f1229f4d89f9590f27da2c51666d89d63a1229c4bb6cd731c6397e9eb785ca8abb28a9736cc735c6b93e7e0c581aac7306d408e655aec7db1d3e1355d9573348d0b36e3e29ca998e86a56b30ae329038698e5caec4ea12ab87893a1e8190cc714a829559e85) (br 6 (k 6 12 0x12eb32ac930b317d8a6496a529e45ecf43499270a544eb1a46555564b55e90264c849f8f22a93b052125c8c72fa9e40cc725d3647e76db) (br 66 (k 7 12 0x4ccfb21a9bd2ca2cf521414db0c77da3a9586bd2c9acf49581a46475456dcfc24f1d1347d6296a2e4992d4d18287d529e423ab32858a829721733d4754a5513b49cfb5e98a638b336c6321c34a4d7264a741f670a9cd75e8bd59859af56a2949d649a24845292a81232b4af57309) (br 78 (k 4 7 0x18e61accfb0eec50c63ecc347d8aa7156d7) (br 98 (k 6 11 0x325052d436d3649e9e959a32d1315165b7504d2d50234d442ec9a5163a1284d1e96a434b34a94a242c73e9e452966b9882959a255) (k 6 15 0x2cccf30cc93841b66db69174ed3f48e7a9693d1932d4a92d68a42484d1a6a9468c744092a68c1425489598bb33d42475aeb510f4da3e84a7e4b46123a1fe1375244b58692d47d099b98ebd)))))))))
(br 171
(br 26
(br 76 (k 7 14 0xbf35ca13456d0a39518ea5ab395a764ae0624c8325c7f7d8af4b577270b0a9ebd2d5ae24e8e9b72b598908f26daccc768c2c5152752a628e853904bf345ae27586c518543576859f6e10a3a3ab395a765da062fdf609536e56b30bbb0a9e59b5c5998ed185905256209a2a50bb2097e68b5c5fb0d8a34491afcfe2ed0b3edc203) (k 7 15 0xbf3ecbb0b92ed4a8aa1a4aa0a552126b98c5d99e2ccd74f98f0b17a64a628e922c513a84c9c5db848ca4e2ce16628fe849c240c8b3ec3ca7e2a916bb0f24a97eb321662b6f4e1547922d091929da68ac13f1d4083592a5facc8598a8b2ed7a166d74259213a5ec848ccf47f2429e93c639e54a3ee0a315b62edc203))
(br 21
(br 76 (br 133 (k 4 6 0xc520c49976a7b5cd123a36e56b3) (k 7 15 0x40d1743c9fa5635d3b4764654e1e9b22e99db453942688a6c8d41475054da67510a596a9a428fa8ea1a828735aada551426b9a2b698c25d5391a56999538ba1e4c4a535d1d308c335df6c51172ec61c7505958c34ce764cdf62750981c9c31d0d5d966435f6e1)) (br 109 (k 3 4 0x9f29c36a2abf21eb3) (br 93 (k 5 11 0x43c9090e5f92a82d444cd17990e135d177527a5f92a82cfc5510232a1a79) (br 133 (k 3 4 0x24cc70f295a32b3) (br 125 (k 4 9 0x5398e67c0d3319e639cc6320c5f99eb3) (br 145 (k 4 6 0x172bf31ccf13631a323aa56b3) (k 6 15 0x11d24e49d4f33d4b43d3f4ae6a33d67a990f4ae9a52d278e86b22e2f0314e9f86d5f99f3b11d54d4d4ee0733)))))))
(br 76 (k 7 13 0x4ac9340c5faecfb133a8a129692e3921e63256619277d95149e068792d1869dded1d454a52d6469b127474db16a148fa9b126895988953d422bcb52cc67a6d4f6b867abcc768c2c458e68792e63863afd0fa9840d2d42e769b294d7474c24b49d2fe4e0de9b65d2b18ebf7db14a9afab78ca2568a12b2b4fc9f9b885b15052958e2fc954161ae1) (k 7 15 0x1454744d66e9fa4e9592b52d278e8bf8bc0c2cc9b27c4da9cbf33e0693cec4754d81ccc26d2b13c8b5f99e6389b4645f9d52b59c8c31cd72fade378734ccb313c4ea2cc75f863a6ce167bec599264d89743d3e6789f63c2c0e6639667da56bf25d3687b6c829b64f97e1ae81514c94c44098ea5474e1459195b5514d4c53867e24c9f114c92550523aa53c88ea94aabb))))
(br 26 (k 7 12 0x11d1f5154349d12a8293b190f245a124ec2c8493a7f0756b922c5156e112b819092bcd7a8ada15ebf17e95acca123ad1858a11f424d7759ab69899f0b9392b52d034ecfb30c86aec868db255a30b2a85e93aa50f2a0a0a52c745fb0c52b5d8a575851b43ea54628fa4ac35c299) (k 8 14 0x95c0c2557e5394268d456d0b52bccf5f84aafd2b5991d68c2c7d8fa266c08fab356d3133e172717e6893d3372d4750d1d4b52747d939544fdf6a99b6166418e6a998727958fb36e3e878bd294b591a6c8b992638a7414a52bd2a194ab5ab8422b0d24f1d1f4f2ba88e8fa799f8bb5bc7343d4b49d3331e5a2b282c356d0b45da06639354d4747d2a859c3481c74bd17a59d4d162cd234eb1481a665d8ab36e1e20b0d4f51d1f48694a8ee64aa42d1931463a8b1d14e55b849b45862acd234545c9c295414a53c891aa69da66bb3ecdb127409725592363acc36cbf3f92a8aa1a938aa2e4ab3258b039f90d1664f9565caf45593670ad45993668a96122944598e62936b31f64d96663c8d3a85)))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, true), (145, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 146 = 0 := hmem (146, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, true), (145, false), (147, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 146 = 1 := hmem (146, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 0 := hmem (148, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, false), (146, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1.main
