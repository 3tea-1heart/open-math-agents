import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1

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
    ClosedState 116 238 (0x400085000000000000000000000000000, 0x22000215c760004000000000000000000000000) ∧
    ClosedState 116 238 (0x400084000300000000000000000000000, 0x15c761004000000000000000000000000) ∧
    ClosedState 116 238 (0x40008c000000000000000000000000000, 0x15c761004200000000000000000000000) ∧
    ClosedState 116 238 (0x400084040000000000000000000000000, 0x15c769004200000000000000000000000) ∧
    ClosedState 116 238 (0x400084000000000000000000000000000, 0x15c76904d200000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 125
(br 147
(br 93 (k 7 13 0x282a1a433f61c489430912266d4426c5ca6e63d7c37ab23f95c83928839c841cfd2f27e86a31524092a5e98e86a2e2f4c710e3f8de97c0c3fa5f0d51c6c20c952257a509522533f598792a459cfd8e23f731519b90783253439088aa3f635ccb39a89f2bc48aac8715e48af61adf09527c4fa257a2f4af2e4b1598952cc9f2e46ba064217c6f27e0656e2ec1) (br 107 (k 6 9 0x132a3132a513eb925e8d9864cac4af09b1c4af929254c8af8daf43992e4853f57847c0d172e4bd6182ec0c58c8546c109958892a364cac6068b95ecd) (br 163 (k 7 14 0x2f440d82244674c838a9b031dd1eab16c495569718230525639ec46d2563a6ca1a7292a7c14a4faac546724faa58e5e96240c553fd82a30a9418a35ea866696220cff50d82df132434bdce909b090d31cb99295929509494b9a68b997848a64a52e67209f4e67e9140d132e582b3) (br 156 (k 7 15 0x770a1368ee63aac123593fd5636a649f18e4fa94546b6b7aa45193226586af1171c44120cee4c8dab13069fadead88f2b252a6586b30ab2c4af868c79f95b9aa422429f9468db1caf54a2ecd15e58d874fcaf51a5e2a636b909f0deacc5f0a244b95667e2346f12eba2de4fd648193eb9909fec1) (br 177 (k 6 15 0x1fc4356c4ed06a183fa0f2e2e4ff4f922a6aaec18912195753491ada3ec113f435351565990eb6304fe8fb7c47d5b9a8ab81a2f1b) (k 8 14 0x5ad7d15659a04b7a4a8fab6a515186bfcc2cd48da4a598af6f9824ba0c619624c8b1305024851f56d4a435fe9a886c6d252cc5995edf102c1418f42bd8641a0659925306b637d1b8f92c1c6366fa5ea68812e46f3fd8292964519725497a2acbd609be57897a9a92dbd5b47d66671254d6a2544d184ab254509ad9594d55d8f91b8aa444c97a2bcb12cc42af64a2f55b60cb331c7f6f8b31cc5f6a4408de9110292a86b90de25abc50cba175be9294337d039b3fd829f))))))
(br 154
(br 111 (k 6 12 0x2949d94aff23f13226b329caf13e89ac45791b4a50d4bdfe89af45788aa455516297ce626cf1065487529c915891557b3447d4abb) (br 81 (k 7 15 0xabc951144d2f086b354b1cc2e8e2a9488cd13da31cd430e2a94190d1cc953a8cd5d9ae4fc9fb1c8b9cc6c9ca1a5d8a3d1497abf1311ed78d93e27d3f13f794bd3d92c0ca2a76ac85d93f374ed2f53ef2948c38fc84345692e8925ec89b08e294857952c72ccd718ec32ee72344892562315) (br 71 (k 6 13 0x21aada7b1751c45607373fc9ea52a8c4d1f0afced434dd574f55144e0614f3b47d5790c944e489d1d3d81cbc329066ba8e244d73985c95e9135d474494728b51869174bc31e8f133fe731b) (k 7 15 0xd72063ba72a529c81a2eb92f48b916af21a9cb1c204d127d7227d5e639662acc32ccaf35c9f1625c93e59a4c669ae9cc5c5994490a7343388c72bcb31755c99a4a9c4ba156c733cd730c9f2944fabcb32eccf11226aca7725))))
(br 84
(br 93 (k 5 11 0x1214a51f20e236bab129cc1d72214a54d833124a1545474537c50c9337e8aaf) (k 7 15 0x86a7f1b2369fa7a9dc0d1519a45c9b0ed3f339662851713657c85516388bd0489a2ea12f694c85722271b37c973927e5c8579731b456529d8b93353b9083ea8b1b4ed17484af14652ae4b32c48da7689b36728304fe83374354918e5797231dfe56cafa2ce6368b81fec79cc6d594ee2a19a5ca0f3f4563e9119e9c890c1ca3a19be9f))
(br 77
(br 144 (br 138 (k 3 5 0x1074e4df40d3b) (br 148 (k 5 10 0x1626b93b114e458d539fc1cdf1766ba732f28a6baf69cc6d3b) (br 193 (k 5 11 0x28cdf5d9ae4fcdd4526ea5a9e37b0249a8b390bba98c64fa734329e6b9769ccbd3b) (br 198 (k 5 11 0x37d764f9af3746d254e4425766ba732f14f3b2dab1a9e50d3f53d2f84881a2911aca7751) (k 7 15 0x13935d9e4990728cdf5d94f371770326ea0a8a9cc6c425769ccbc8da061bebb27cd79b959928a2aee5f514ec1af114e52537e6e83a3697a7646d374bd3ba8eac2a31137e6e92a724de0e495398d8a2aecd74e65e9de84a0a9ea2a724345da254f14e9f28b399b8bb4e65e4e49f58e7797))))) (br 138 (k 4 9 0x4451341c446ca34652399131b4f53b23739) (br 141 (k 6 15 0x4bd036bac67fd243ed14a2a1b43147a898ea9a8668c444bcdf819a263aa74126e44a1aa3cfd3d0bd31e1289c942398ebd9a239ca45c86d5258e9f8b9604d75161b39) (k 6 14 0x3450d4fca7ce4565434fd2f197afcee0614d566a29ecdd472072f4ed43849434ee732528e555474e65f13052cbb9ba8689c453b17b25176df4be12a28c327cbb2e48b2cca8b1e7329))))
(br 161
(br 56 (k 6 13 0x3453f94a229ea1a92c6d1740c4a53d68a7697a0692c2420eaa146559828140cbd6b844a9e83ae4d133c9dac4bd4fc84589173043dc85254fa0739) (br 49 (k 7 11 0x13f34652898bd92c2517089a25734f64a44d3b97c0c849ae89a8a3453f94a7a92c6c8ba361bf135153b81ce435d3b272c33345d93e6ba73592e89f9bf5925858b5ca8c24cd8883eadaacb5d451724a93a6097b094ec37d62cd40945424194a79f93e81b5d2721) (br 42 (k 5 11 0x10928a346531b44c5ecf53b21a8da9281ce52f2aa4ed3e2049f40dae2769f40e732145d25) (br 35 (k 6 15 0x5d83fa7d46544c19f9be37cc181a77211374ee43090bb4fe429c87f4e6071144c445219ba8228ed194a7a9cc6c81a7e4e636ada7b17122a39af2f22725) (br 28 (k 6 11 0x425031a294a7b1b45d3905c99b0719597615615da73210539ce42869074f52a2553d819074f4da20c9151da27f) (br 21 (k 6 11 0x2aa4f92f41d766bc8430cd79095925f113fd4784ca51325e9fab69ec5c9f9479b8d194a7b1b2428985da7e528dce525) (br 14 (k 6 15 0x10929494a7a8ba76832065eb5c40a0688a1a8ba7a204d74265e948da5eaec8da534710994a7c4fce525) (k 7 15 0x20e27cb0b5e6e58d599fc85131458dc5c425026893e86ca53d129514ff4fce442576a3cbc1a32944e1281a2e515294f636163408da5eaec5e97252a769f90829d3e81c85131214353f2946e728d05da0e6fcdc5d9af2f182519bf3f4ee421866ba772126e9dc2652899218b85ecdd4114752da25eca53d8d853d634ee428ba7e720f22725))))))))
(br 70
(br 182
(k 6 14 0x9ec0d4941cbd3450d27b1f23e8aa1b3f2231711fa490344cd184a232f4ec1a289d85114be1231cd18da2b290c333509535495d84466f094f9065ad37a28b1cfcdf46d495165219abb97a7721)
(br 189
(k 6 13 0x1391399ba0e8da272945c2aea4c254553e6e8ba969fc851f176a7a266ba732f28e9c93994a5e4fe3e4be4351)
(br 196
(k 6 14 0x1111399ba9ea5a7f214f53b44c9c9ff1b47c3b92a6897b2f1ff291398da2286a52ac8d127e3e212bb27e4351)
(br 203
(k 6 10 0x45d1f09f9ba9aa5c846bcbc81cf53b22ec3a969da8e948ff8da5f3927294a763465e46e3e4dd2f4ee4351)
(br 210 (k 5 9 0xc743539345291a32f236a4c7c97a772125297a3e4e6361535dcdd2f4ec9dce6435f) (br 217 (k 6 13 0x1392a6a7a772144d172732f47c9ba52979453fe731b22a8ba369091b8fe1c8da3e97d2c94a42792729e939948d1979754449f8f8bb20d3b27e4351) (br 175 (br 60 (k 3 4 0x47d1b4bd21) (br 165 (k 3 4 0x45c9cc6d1f1af2f) (br 195 (k 4 5 0x13b45c9da9f2147c9c9772f) (br 151 (k 3 3 0x4e4d717abb) (k 6 15 0x1bf3741d4d525454e54f13d526c6b9aa6a7ca53b51d1314f9ca7b171139ba5241cff9cc6c83a371f))))) (k 5 11 0x147594639fe66ce42ba60d66728da12a2ca4819a32f27aa79a25e93f1f0cd425764193f21))))))))
(br 63
(br 182
(k 6 12 0x20e6fa3689a2f374fc9ba7e89ca53d20e9ea2f1f1035dcbc4254735d2144e6e9fa7a8f90721361446524865f51)
(br 189
(k 6 14 0x2226fa53372530752d470b18cf374a547849ff1b27aacc5c40e132544d1f06695e61c85035da7289cbc2bd294f5398d92989a4a909138fa5f51)
(br 196
(k 6 12 0x4e49cca5252b32113f1f2732f2aa4f8aadf56b2968a6b888aaaa547ec626ea5a7e9cc85154951fac8d743517899ff5f)
(br 203 (br 168 (k 4 6 0xd127d39236a2c349ca5f0325f21) (k 5 15 0xa35d94e639628727286a2a9ea5292a968ba3ec3236a5a2eaf35cff44c57a272f)) (br 210 (k 5 8 0x11747c9bc85254f44a68aac9ff391769ca272f21a68a4a94a3e97a4351) (br 217 (k 6 13 0x2066195f5923ecd26e94a4ad71394fe3690a7a94a3f45252245478da3f093fc8bc4c40d175da7289cbc84a8a9c90d9491392a3e1bf095654590a5f51) (br 224 (k 6 10 0x28ab92bcacb0c8fb3492b5c949478da3e97c24ff1ae57a1a8bc4c8d8c7346125649f9c9254e52f819455664351) (br 168 (k 5 9 0x109514639ff3927eaca8a84ca440eb32513f1f1a32f212a2ab321) (br 56 (k 4 5 0x2e4c73044a9465cb0c7f93eb1) (k 7 15 0x1726195ea3d148ba3e92b3490a5292b5c27e6ea3a3f591294566ea58bb3448351e368fc24ff44ca2a272f08fa94815ad47a2929495ae47d9a4fd4747eb24dc90c6d1f4be127f917899549c9296b9093a93e335454257628f4535ccd19b592368fa5f093fd132a80430cb92bd47a299a4a5256b92547eb240d614f4d1849fe45e2639))))))))))
(k 6 10 0x5153d6898e4de1b1b18e669a30924a9ea5e9dc0c2bccd26e9dac4bd6b93b4193b4253f2124a48ab24352f66ae339))))))))
(br 129
(br 146
(br 77
(br 93 (k 5 10 0x20493102a50812f4fe978de5fa8c528be3797e49c6c5657227d4a58c442949342a2267) (br 173 (k 7 13 0xb931c93abe524bdb28752f5125661a2e4bf294bd3390629cbd2e53f5506397a912e66a5294f498c3294a72e4bf116bdacce45194e5094a589665f4455e8b1294a766b5c8d8d1869415cc74a1a4e9ca7f0f) (br 158 (k 5 8 0x18e8d9731d20c24d665e94f0f2a6acce45f9625997ad7) (k 8 15 0x5edbb52d1b23a50cf6cc97a4768235d0f475411625997f39a89991ec8ed04aaa3a87b969798f512beac899ae84a3a1aeb3344cd2acbf2c6a29314a5e9a26689f5f96227d72a71094ed274f9ae879418e85ea94939c88894a31916c334452a6a51af489a1ec72a654d13cdb32bda36bfa8e5c50756444a5cb91d4994e29cafa82a6aa69314e49e3c6f1a2a522711a8e3452d1b5253b6baaa294939ca3a9789ba36a4a7ed727d1d12654eb25fce6a38313b5fb363d95643cd7538fe43d3935d091731d4995157d274dc476a2bcd0d1950539c790946539be85f9ac5f9fc599124f97258a4c96282669a259973432af7b43c9ca82bda7727ac959186689665e9ac1b0bc7f24ca73786197268d550f2f6a0a8666b5e2365))))
(br 140 (k 7 12 0x2ac7b0b9bea6a52cec53d4346e2656d79296765acb9174a593ce48ba7e49d4f50cf69b93f4dd13458a5304be93f9aad652dbcb4aea9cad7652af3d9d861a9cb126aa32f6a58db5c9a8b99394a6698625c9fcedae35f16444c1c09212f4cd304a584aecb59265288129e9316b48b44cd2f4a555827a8155b0539296fa504853057214b3b44d8f1d) (br 147 (br 93 (k 5 8 0xa329441d0c19d1b0a1af8aea33bcdc529623d9824f48eb313e59962bf) (k 8 15 0xbf31c6b8a32c57e638a30bd51962bf25ccf31cd75b09f23a1f4914c97aa32dec19cd7e2feadafd8f3b051a64b15f99e63c6c5299a5e99e639ec44cd709d6ba3b5b5ecd614a8f3d836b5c4eafe3635c58afe76c322eaf9864dd3923f060e26b2b6d592ed650d4f60c9aa72a1d6c6785f6b3d9832735b23b6f2129f91e76b30d63f9414bcc59324f9355654141dbc84ad6bea22acd945f8ef79aa85d27aa8d653529672304344b92e94156502bf2cc67d3e3aab)) (br 154 (k 7 13 0x15729e9d99b215a489c449db03391135667288d6c0e51148ab266d453d2724ff3658a9a2fd4908b87aab4f21f592b25dced13b789fa6e8db5c6bb34a794f87a5f1319b59a88d71170f2ee7a5526e878772fca1d65816b90f898d75553956d3d4fe766313743d43ac95f4bd3943e267f) (br 161 (k 7 15 0x1764197f1d62d773346899a5e9765fc24aaa1f130f68d97ed715f37eb33b09943da2668d12457e6bc916096223a489af514857a711762f4bb449594ee7a4ecbb5f91d43da219eadd643da4d113891c449625f9a224d11b7aa2274b12e4d19e8d1163515bd3d3895421e1221e3a4251d3445dafeee5651d5dcbf6b8b12fe267f) (k 6 11 0xc75855346c8499a445af3f14f6baaa1af5953e73372133d1228ea1f2f2a25f86b94f3f2bf374be125051717e53cfd2f8e85d9aeafcdd0fac8aad0487aaf394be262bf1b52d0f45d2f4def67f))))))
(br 137
(br 142
(k 7 12 0x5597263b04a1a9660b7ca8a8f1b2a2458a91525e97f5150d3253d4b50dbe59d4351e365451960ce40d6a3e8c9c9837ba8939514df8c91ba0cec2fc4db7c531bccc97ac30c19e975b6b4430d564daf69dd3ea32f)
(br 135
(k 4 4 0x1832716d9e96b4ee732f)
(br 107
(k 5 8 0x4e43d93945a6e9dc6460c544e4c135911304f72708f26a9ddbcff618a32f4b15f99f1b)
(br 65
(k 6 10 0x37ca19be22cc137e731908b306729ec5c6f8df2fe731b1411564dab7478889928dab5467260868dfd6f57c9cafe37272369aa2f3b)
(br 72 (k 7 13 0x5451524f452aa8b9553064f4128a28b51aaa1a8a9632ab51456832f2aaaca822831b4bea28acd53b099559274ed354bd6667d1c4d6368aa32a291b62d3530682183414d5115465f710736f98222c93a32978a6379175126b1551cae46cada2adf444ada8ec13686397a60c9c61c6d1545d3339) (br 156 (br 44 (k 4 8 0xc10ab4e8c337e3660916a895c2c4aa348fa6d) (br 37 (k 6 10 0x37c7b3043058e5991617ec713cb322cce5728e51d655465e2a34f4de322a62a8b97b750a92c4bf304ce6d) (br 30 (k 4 9 0xa88c13a95c6d0da52962599522a58e6097a99) (br 23 (k 5 8 0x5489e2fd8e598b9294ea571725454a869525edd4608ea6d) (br 16 (k 5 9 0x234991a4b90c79a93218a94608b32a4c722cae2a32f4549bc6517ba9591a4da1bd472953267) (k 7 15 0x21b811f4b9294294b99a86286dd499099c09b4608b32a4c7544c146c8b2b851d52aacbd375449ba8f1b50ca7a869da6f1945eea304589a5591f4da28c8b0a593b0cb345cc7305326714220932349722cd4a37cc345c61a2e41166571666397e60a64348ffac9b4ce13)))))) (k 6 12 0x93ab74152c5d55d546832f4ed0d0a5a8adeadcd5151751b509114d122c60a65564bd662372f4f535678571826d57cb347)))))))
(br 134
(k 8 14 0x5e41fd7f511666397e50c753709fd1d79303519c89f8ada66a339939439a8a3ce64256d3f49c49d3b68a724fd4e34533438ea8c5f98e4d45da3b795389bab77d26ead8f73524d86264c5b0d5b0d79d9474fcbf9aa42a7b592168c6c2727d16663a6456e725db0cd19394f29b193466e187279aa9630cd12e4a7132d7336361a33746d4d52d4324ea1ce6431113f4e5862fcc38da420bda8af207b514cce63adf21e8ea9e292a6c750f2ec93d1e422aa93d1cbb4d62249c93927a291b29d728ede6732f)
(br 140
(br 136 (k 7 11 0x28f4f2eb410d1b194fa8d9561175b69fea7d3446dae53d1ea18b350d4fa388f2cd43ad83894a4eb36f3350b96b9fe61cf430cbf50cc77f95ba7ce453cd1a1a7e9b8b2adaaed8ca1a9f47a095d9c93753cc350ea327) (br 111 (k 6 13 0x1470ffb88ffb18a326cb3a3cdd3d20c304c77f858a7d634557951d9a599873509b2c4c13368eb89872113745d3f53d3b61853af4c131dff390c11fea2ce49ba19452067e29f8328659dbca751e771d) (br 141 (k 7 14 0x4253517e9b89ba1d8c17e9dd9d86a0841bfc2fecebbced3f53a6e29d45a1ce41066092367538a733e869bd1c2f4952aca584ad645986215395393750cc3339823daec18245a8ca52749ba083daf49d33451aecb1162c1538bd8484d8a6575d54962d86d7) (br 96 (br 161 (k 5 9 0xa79fe8ea9c5c9228ec5c5f4b98ea8e7fb4493ace9fa764ed4d5ad475e6429ea3b09) (br 156 (k 4 7 0x135234bd26a49cdaaf9069126a90ae51d) (k 7 15 0x13b6b976b6a8d1d23a5d93b1ecbb6ba8ebcd5cab9766b9175053f534ff8ee9c9ba7e9ae7451e6e93a3a9ae4c55d7b49c7b6b9768ee244dd1eb3af22edaf7f26aa6a3b7524e9aa436b14735cbb9b8b1a8ebccd6765454151e4e4253b2e53551e4361))) (k 6 10 0xb335c4e8d745aa33749d3f08edbd65ba8aedd467a74794fcfa244d7474bb5389eae4b32fc90aa2bd336122771d51da343)))))
(br 161
(br 155 (k 6 14 0x2bea3c24a7344df4e49d9aec1276b18a7a38c15da726bc6ca0aba484ff6fcd428f215361226cab46e824c9a29ac444caba4853b5bd4d5061268c9ca5a6a182bb51e432f13e53a726b9665dab717) (br 154 (k 3 4 0x29e9dc5d1b) (br 151 (k 4 6 0x222a2aec88c3c514ffa894dbc9453fee31d) (k 6 15 0xff304514bb2acffa8ae2a096f35d7d2e5831d17e60b7c544a17f9825ca8b3943c47582529bf170ab4ed06425ae5d8a8a77418e85fb7d179cc6d11))))
(br 164 (k 7 12 0xdf2654d8ec6d151515ed478dce50f16d8dc5c2fe3aa39768ba1e598a8a131da7cbc51e36a694697cd4126bf4fc489aea3a3ca39ae992c6a3b7e369c93b978a3c6c8dce4df9089f35d2f2ed392662f37) (br 167 (k 7 13 0x4eea2b8a9aa0a722728d60c751145c5bd5b62d83272bec58b5af660d4460ce63a9dcbc8898b52d3b97ab284911585573052f182b7d8cbdabe45a774735cafce64229b3557d2f4e4a98b9835bc88d6e4f37) (br 170 (br 155 (k 6 15 0x6f8a524d3551e82a6a7aa28a551c8984a731b0911d4bb849ae545392a34130cd193a6b110bb27c519a261aff7b52e2250535ab93557d478d8c36fa73212c290a72a2a767fa232f15f8da5eb695315) (k 5 12 0x13f4eea254c6d1543d114e4b0a9a8797356e369cc9c35d5b8dcd4505115f95157ecf2f)) (k 8 15 0x11b54c8ecbd3b04c9ae3ab193f8b08d9ad634ee3a9c976471398daa62d6b9c765e9d867c749fc5a3c618a945d3527327b9acc09ba8a132f4ee3a5da1e8ba222a31d4e54723a9c952592ee376714d93a2a8e8c31876b24e7fa6a4da8f4114d51e4f098d89faf6a3c6d0f45c8bc9e7215751d3f8da1e8bcd622d722228f4128e5dc45399788d4248498668947a08c39ac44212a2a76a3305772f17a59982a3986df1aeacce6424d450d0453d1c58d3ba0a2226e1260aec4fd363891a5066ad728a6bce6365352f37d5f2b2a6a5e889bf352a62e1ae54451d04c35dc4428dae504c35dc6c90a82aece64f37272a08a39af4128a93ce66e51d2716b51e4ea0b04df848a3ac7374e4849a32788a1e1529acdd0f4ee2a26a4c9826f953374ec8dc9e2e2a2a0c6d4d564c3ce63b5b)))))))))
(br 137
(br 139
(k 7 15 0x14146447a2260b5ca5b0c1bf19b5b3618e6fc6676a596735ca9bd833d5ea7d2d6337e865bc515834b11ec703bd9d73a5a869db7e6a33c5adbb16d63b7b7e67aac6b09930557ab0b6c35ee4f3928a9e8a0c9d4b22daf09)
(br 134
(br 141 (k 7 13 0x1815f4b1515475e451463ced27b594547586475a24d5434dd39475be17a48cd51d19a8ed1cb3aa74392d441c66aa197917adf51e73711719cda4245999aa4aa18b1244c724a6faf673611a26b9866f95351d439cac2b286fce6aa5e56b37ea311) (br 135 (k 6 14 0x94aa22de6b254ec15e61b459119f511a2a8da64a9da6ab0d0c47e6a8ea52df4bc4bee2b0922589322cf0e2f4b7ba8bd2a4b12528ea66a224e9949461add5e35cc711ab8ac258add1739) (br 162 (k 4 8 0x56ef6584b15ba869a987264836f4af93ce551) (br 111 (br 156 (br 165 (k 4 5 0x5655754c2c97b292a31d) (k 6 15 0xa13fd572a43fd45790a8af2d9aef7ba7ade7face5ed6f97aae7b29e8b25f6b036a6ca331c8b5b9521a4a9264914bd6630cb32657b5b)) (k 3 3 0x48d5458e6a83)) (k 8 15 0x2ac9b4cd1d4b30c3454fa3ca451e53430d1a39af2f223352a2a5ac2979bd694b0e65915468e2b6a8d1d35ac94752d2f6bc94ad9855f55d3e8c22a459add16334695645458e8335d3215f4b31d8618eabd4589151aba96b729743928bd956a5d3d5d9b8b768c28e91714bda58bd2dd8f259a8618bd92d45432a4297755f6a299142b78e861dec4458eb74d65e157112840f7a15e6f6ad8da4ce1c4eeac28d86298de5ad5b4a5532fb594cd445993255d8c4d89959a4a619532f4a931d4755abe4f39)))))
(br 104
(k 8 13 0x42a0e60d044de828cc6c8cab309282237411433547e2a04157e5f45566124d64e4d53d26aa1a7b1b287091669ea872741d8c41e2aa8907a29635bd1563aaea58a111c8916628ea6ab1573552e4e47d3d10648d4c92d9ca89514466aa9ace8907d28506489119aace5d8dd1ca5a768d89aa4aa11f56726b434d8c34586fcf5154ed1f4d5750c19ac94a3a769acbc5cac29ad0d670f2e24953b4dd3d183418d9415956d4f62b1d)
(br 154
(br 135 (k 6 12 0xa9294c1639624a97adf2964d97b2522c52d3b03bded9e5ba6dbe378c145acc4897253d3b5093626d4a4a53b52c3d91e9b5984796e4dacd164489b2957a4bd594a52ac3) (k 8 15 0x2cc8b2a453d3b51e4a2f6529796b4ed5b54c4dcbef6c70c7379535ad176325e9caf63d93d4d87b56c88a6cde14a4eaac9b2aaa3a7226cdeb30f260af64a2bc9cb1c41af49517ad761c9c8886b8af598a3a458f252a6734b15b4ed475bca0c9d299c837986b7ce65ea1d1456eaa56d9747d2219ab7294bf3045bd221159e5b96126d4252962b32528c9fe8b2de9da5e93a52a92b62c90659af672df1be16f49daf7b2258622c51937251439c9aec337d7a58c37ef63392218d5424f852feb64999ecb8a129467bca533924e285679cd1d8e5d4912f2ce942a1aab391745796e5ea2c4db7d531b16352c63cbc6397b1b2dc4ab0682ae8c70c747ce4b7139a0af31b4592f2dc5e967396195917b631665ece5bf15))
(br 99
(br 179
(br 135 (k 4 5 0x2a246d53395b4586732f) (k 7 15 0x13717a51d3746d2f17150c74595b8cd244a55651da88ab30ab993655c6d5246cdf30454a448d8f460c745596633391712f4a7964912528ed44a99cd2c8e97111bbdaa4aec66734509da0d6e54ada51e33151229d89ba39474ed194950709))
(br 184 (k 5 10 0x9ea6e949069b273512a287aa456e728da131928e489062f69b1acab545194a67247e1f5d) (br 189 (k 6 15 0xa5a4a9da362a292a4f5d0c4ae9646d9c9d44ed37465259c919a2a2a672aebbadea7a768fa0c49d665091f46eaa910674248ca44834d91633d1f8dd8c37d1ba9a764f53b97c3d1d) (br 194 (k 6 12 0x2b6a7d1c9b8d6adad69dce54b4251543c2acc127a92acb1b52d15a388d93655966adc9d512f259c6672282be99b27aaa1f53) (br 199 (k 6 9 0x515414dc8da965590facadf2713941922d4a1ea92731919153eaa49d4ba3850a6c5b1ac8cd6d6b9c94752e1f5d) (br 204 (k 5 8 0x24483125b293d45537ae859c64a92ed1ca3c3d1d) (br 209 (k 6 14 0x5744e5374ed1f52d1ba888aa6c6b46e4e456da1f4b38ca4428315596ba49d1bb1893d767275129289393eade5492f49c3d1d) (br 174 (k 6 15 0x244ada9f471328ca4a5446158511285363591929f5149eb62c29ed4460ac727496d6496773952c4590653d25aa951464ada774fa3c2493b12a3c549792549e730f) (k 6 10 0xbdaa907270b39394f4dd1d0f04a97565a3a1f511515e8bd2cce44956553e8e9cc6446e82545574c9be9796b53e1ea9)))))))))
(br 84
(k 5 8 0xcf43cb908f46d5e67845a451d518af46ece22d56bd)
(br 94 (br 179 (k 5 10 0x84a1e8eabcb9294a7a32b32dca5a3646e1e8ea6c45a36ab) (br 184 (k 5 7 0xa8a329120c37e3294ce50f2a2d49294dd1f35d164a61f53) (br 189 (k 5 13 0x1550b9488b3391665bb5d0f0b30b33794aa8a0c60aa23d17e5992c5996672b189b879af53) (br 194 (k 6 12 0x6093992c9d5737d4b1824cc550943c49d15a3aaa5448dac660c652724aa88f446cdf41aea4b9c955107392c9ae26e1f53) (br 199 (k 5 9 0x579be519169124e8335d0f0922eb1b4254b9291945a1f53) (br 204 (k 5 7 0x12949c46e8f2523251e4a91166d72a284a2a94c3d1d) (k 7 15 0x1275bc9737d4b43c57a966faaa304af9c8b76ba1eb31ae9ca1e8b12524a832368ba3aaa33abc9671913babd0c55ab7272a23d0ff8daae6fa4e4b52e7251d552c6608da83ce4b22acb36b852b0c4dace1f5314146c938e28dc9555454a18b38ca4f39488ab2cdae2a294a6c7322cb387a3ba3))))))) (k 5 9 0x10f52d454e55f454a2aa29c8d637e9655c9c48a8ea2a2a15e679b4459c8df2661e9b24eb8ac719))))))))
(br 141
(br 93
(br 139
(k 6 10 0xd71119ed0c6ba87490d72fe869da6a93c942146b2fe869a9523389a952771adbf371394684aa4ca5a19214f450d4b394ed5307)
(br 99 (br 95 (k 3 4 0x234b9254a9) (br 77 (k 4 5 0x273370a9475bf0d07e284a52f56f67) (k 6 15 0x284bd2e487244952ad86b99092a51d2dd265185092a55b0d7354ca34363e7711f519ac5096e5c8b95195283))) (br 84 (k 7 13 0x9b458de28b413e85d4edbea515320c936f8a750cf65babca9a7621c7b28d4eb91372f56756d3f3e8a6c8549aa94120c9b29d422a2df24250aa37931f41a1a7a24248aa2df286a786c749f97aa0a6a106afc7ca3466a727) (br 134 (k 6 11 0x2dc47cd7518f683851ac485224a15bb0c28d625c92b7905bb0ca354ed64472a4454dc38b9bca9c9d8b78e87754e4f250a1618a193a3adf) (br 94 (k 8 15 0x811bd472dc83a3e6b88f8fb09474d7909dc398df0ef214189b61a2c8382956e61d25ae5054949e3e37cc3a1e3c2ea4a9ce14a8a3ea1a3258539a4dc424a0e2e88d2ad6e50c632dcaf234b110a952ae422dcc34dd9c9090e6fa3e408a768d93558474faaacdd0747d461bc5d1bea5618929beb7296873f0839d851304672ddae50e8a4de4e4dcd41fd4e469224a94355936106ab28aafa7657a1222a9d8250c4950653c7d461275295e8329dbf53) (br 144 (k 7 15 0x2349bb38df306a67316152972668b7284cd92a2260a245d0469424d9cd11b9ac6234a126d86466a6285268b0b924a84a84c119a60a25025898c4588150982589b4233091f4a737ce630512474cd35d072e88fa6e6ba94a9a9c66a6ca114e6bb04b145909929dc619aea491fa1a6a1b51a4da322d74535e0e95) (k 5 11 0xa090349286a2a76938af284a724582338f6519cc52a766ba4fa718289)))))))
(br 97
(br 135
(k 6 8 0x135434a8aca4d5399ed0ca1aef2513d5ea2e90a1ad709544a7a2868f14ca768c7c4ee1a4a97a495a307)
(br 142
(k 7 15 0xa8d256750ca527aff11a4d97e34a93a833da1838ca525838bca8aa0dc49ed9c4c9432ea9b499bb445567e26cbd9b89b99aa5b46872111a50d4a93c5c56c5f5ba4e49448672b2cdd3641b1cc0afaa28afa9b2552d2750d454eea2bc85bce6e2546d2285815c551a48a15445cde6430d)
(br 107
(k 6 10 0x17f3d5251f224a5a8b4307f26d4a5098247c9b41d2b2109b588851ed564d4ff539321fc911e48b52af429e225b891254a3588a75e9725452122c954ec3456d0d525254f66a93a0e4468717)
(br 156 (k 6 13 0x57962a8af2ada4e53a7626e83ab76315f9bafe5fc9cef0d2a23794ab5a6a4d5175ad41a2852d0ca0cde4e50d079d94341dfebd136d1906435354feb6bb9fe9da2c29a4e24f375fd36b3906c7) (br 72 (br 184 (k 5 9 0x31d2631d0d594de52a23372928fa1b2f0adcdd1950ca4a868ac7ec67fa8b35) (br 191 (k 5 7 0x59d0d56d431439aa92a2c7d0721a27f371c5a24d4a53fd7a47d8f55) (br 198 (k 3 5 0x3453f23ec743517) (k 8 15 0x26a7faf44d66e38a9ad128ab4ac288c349b91eb39068fb1cad95b14cbf26a49a6e6e4d46394c9aa4f5b26a93a0e3e0df8fcd57b26d6745e8683d8c9aa92b4a12b0a225250713550d4ba4a1288c7ec6445494ed275570658c9fa2f415a509446de23f3554d175562bc5282b0925a4a228482feb624d3737149ad93b41c7d072ce49a2f43b1edc4fd3545e6e5be1a929191169f89929da2bf5bc7d8fa0fa905fb17358fa4e21288c7d8baa94e62c45ca7639b963a1a0f9b)))) (br 51 (k 5 6 0x4f18c86a0e7720e8b26e92b1c838bd22e49d8e8683) (br 184 (k 4 6 0x1093fd074348fa6a9ea1a4d5414f6c683) (k 7 15 0x21abf2dead9268bd0c9dc1c5e91186a420ec511f50d63c7c25292d25674fd356889ba3ea1d8c95426424861a4351f638d1434c714ea1a0e31e3e5b4191f4dc4acd53f2c684a8b21434bd23ec71e89aa7ed12c684c84c743486a86615972fd3d8f90d83a0c96142d12550d31c5b8953f9be4598e1dcdf2da0cb355))))))))
(br 81
(br 161 (k 7 15 0x52d3924a84d4c6698242a965397a84a4b211095ecfc92cd45ea6a9507fa9ef6c7aa633cbf2f58f54cfa9f93f4caa49292b0d0cf71caf5de3aa3a4e23ecd2776f49ef62f667c7467a44c608366a964b2bc9b49e7e55484d1ea6d1) (br 169 (k 6 12 0x17927693c3441cf52528a84a4f5b1114243b9125fa7a83aa884a0ec6424ff49e8e31d0d3ac7c419223aa767fc1c2acb1305024592ad7) (br 177 (k 6 14 0x15f6695e9da3b3735c4d66e13633d7f3720e42485ae83d0441d9a9395b674a147d0743522aa9072c8aacdc94d253d4363a41d06d11429e9298f8d1869ae9908faf6926394919b1f52e4309) (br 185 (k 6 13 0x13741d0d47cff4244d63e68a42a4a1a83a7a2431f41d0755099536929289bb467e5257a4de4286c74c3a82435218eaee9d93593ce422c8cc247725642162992e61ad7) (br 217 (k 7 14 0x4742f3f9cc871273fcea435224dd3d8eafca4a1a9aa3c1223a8cf839ba6c8ea8e6791e3068ecdd474de2c92859747378ea72a7125435375de3a84a4e10d8ea8a84a6d77c1d6c9d9fe21a90c749ccecffd1c1c434ea435355c5231f16e4da322fcc1458b2544c6494ee1dc9dc9467a9c4ea2e1a9a92ad7) (br 225 (k 6 12 0x8fa9244937bdae2909278690d15141c7c84a935b41d3721a75d1d1c9e949435219b8bd4850d83c74ad9279b8bd4953f4352183ce4b689bab92529c4c95e8b1de1a9a92ad7) (br 107 (k 5 10 0x3e94f7b2973f17e60a2c928c145964589824598c929dc409274764a2e54e2749945c3495) (k 7 15 0x13f4352527e9acf58f27f7b1fe772768496b2bda34ed2549d094893b68e8e282b8cfc4db47494344db47218e941475279ccdc2952521d0d4dd778e96d466124d64e21b1d5150921b275df075b15ebb93f9d9fe27e86a431d4ecffd1c1c334a53fc9eb0755147b59a33dea486e357f419214d50d3a8d1a7747152afaa28cd250d1ff3548ae31f))))))))
(br 73
(k 7 12 0x23abf0595fdccb3a3c8e9ac8ea0d092c63597f5b15e0ead12557e1a25492aaf4186fd9c2466e9aa7241c5ec7430e643906a70d12a686ff13f4e61aa18639d4914e66e928831cd391a291a2868ae42bda2b71321cda2bf27a9bb1e3a2fc8cb1d077f8578e6d11dc952329bb1e129b)
(br 69
(k 7 13 0x35c6bab667a6c3b99e538d78f86bb3ca74d9cc7fa2e4ecff5f8b9aff2ead9736b9a570e3e071c196e3fafd6f23ea9d195b4972635d0d1be84c7ec61bea721abf15ed70ff630ff074da0cb1a7657a1245dae0febf33cc75cd5b29c214a75e99a5fb5d3753)
(br 65
(br 77 (k 6 14 0x5bc344098cb921a7710f3fd0a398fe1fca757af44c9bea91629506695223a18a1d1c571fca762d795cd5b868e61ecdf2dcaf23b449ca4a5fa3256e1ac7) (br 143 (k 5 9 0x49cff50c5ca135327e2a6a6d1b0614d3d18d3fa1d55710ced712750d3d514a56fa424861363) (br 107 (k 3 4 0x435171ccaf) (br 83 (k 3 4 0x871be734ecff) (br 173 (k 4 10 0x12512768af2849326fa2e86a4b43) (k 7 15 0x1dd5358c9d9fe15f47b1afeb7b1e5fc5b5455f8fe4f37d27bd947a99094967e8bd0caa9491be92cd55345e879713b54d25526aace91e54d352772545e868c8abe0e1b731432a6df9e91ebcad64ca2e2449537e8f0cda1b7d6b8c89dd0e4b67))))))
(br 61 (k 6 11 0xada0e9b1ae45d7e538a60ec6341d367311f35ca7318af61d270ff31ded3617e398d6d129c578539aeaf10d8743cc69bb38d729e2f43) (br 57 (k 6 12 0x4e51d54c8eac667c5cc18ceb3aa67707fd0c90a1ab78ea9c54d8f59c63488ceb1c7c45ca74296e4cb5c2f4a98eaaa489ae29ccf1d8cf29cc635cee0ff831becfb1883a446697ed743ea69b) (br 177 (br 49 (k 6 15 0x347471fccf45e8629ae62de30d0d7326517b3ab6424998fa3c8f9dcd70df4245b97b4312287d9e8e839ae4254359cd71783f5fc6f43eb620edf4259e9b) (k 3 4 0xd71ae9b06bc5d5743)) (br 49 (k 7 15 0x11f2bcd707fa4e33d1d5513db39fe8bc745ece51e4753947cd62247f539af43068a64688d68f17ab7578b72c61e0d147abcb70f8992dc851b89f90f4329cd733c862447535c43c18b12ddbe2bcdf35cb74fcce63a6c55686ada3e4e54e6b8ee2866794eaf10c6731d3773) (k 7 12 0x47ca71dcd72329ea1a878ff838bd205ae9b1172bd1e23e3e6b89c9ae8ba3cce539273fcfe2453943cd71ae8795e339bf3f0ec34448af4a99f89143cd7a99531d90d374314e6b8479be7f19d3645ca74fd531dcb2a1a9c8d7a998e9b29dcc8f9ae4e50f35d364d49f8674daf75522e3450d4dc745e8a0af5373943e866b)))))))))))
(br 97
(br 165 (k 7 13 0x4dc9391aac94a25f1d4354558cbb35d6f1f25e9ea3f0f13d9aa4f171634fd222a257c353f8e9766b9395e53d29cbb35e2e49e5e24a9d2e56107f5c495a8adf0d8794943486a9e9e97a1ad0f25da33f12143da25e887d449d86a7e6345c5461a93a7e4b86b6face3e1a31d31ebda7f2711d93c7dff43) (br 169 (k 7 10 0x13921b0f0d793a1e83a6c939079c9af5b0af264158e68335e4e49caaa0cd78faac608c143d7a8691f43c9b6f946bb121a893993a324953746483a6c8ba0e68a354a41c87a0f7d3788fd0d5124a9b9258fc9c9bac86fa871f43e6b3b) (br 173 (k 6 10 0x26a47e7e2be9fce52586c9d2f41c8ca6b1720e7f88e97b3f34448963419764a63b0d45e4e22ebd146d123eb384859a7f2741e7343) (br 177 (k 7 13 0x28cb324c7f0bda7e7f5be4e1fe2e4fd21166ddc9ca38faac1a31f33d2f3fe7e47ccf24d676b0fe49a0e9b0bd83a3e8baec8388490693a42879cc5c98e94e44894363e1be97a871f16663a1b0f45ede20d1741d773b) (br 181 (k 6 14 0x1aeb331c5fcfc6390d8eaaa6bc7c8fc3d0724e8393944493a4a8fa0e87af67e9a91f166424350f27f214d52a08fc9c9726e3a87cfda221effb38909ae8ea1a17eb785e8fc74d79fc9d6743) (br 157 (k 7 15 0x5da3adf495432729285d4348fcd4a55e92a475a2484d124a3796f0d273355998e24a8cafc92c7e7f272fe6ba86528865da3f2f14d9aaba979ae2c2b71af2f868acc3535a19272dcc150e3f0f10fa19434364e8c94a1794651550e7287b04df9ac5c4e5174dd25456b2434d13794a22c87b456f07) (k 7 13 0x45d094bcff13a869ff0f28c86c9c23a9fa0d3923c15f06cbade67accd7938d72b288d949c9af3d8b851cfc9fa3a51c9e3eab0a8c9c9543e1a9a89fc9d0743d7a0b78e90648c9d0f68867c3c9759a6c4e5775b527509624351722f2711926cd790c1d0f4a88ba0e87d6451a0ea54d57abb)))))))
(br 131 (k 4 7 0x4961a8bce4418e6a4a6e8bc54a19bf0f) (br 135 (k 3 3 0x143286df27ac1) (br 139 (k 5 10 0x12149d430b5c25398ca6a2fcd7938bf47ca135d1ac12a4464a95997edf) (br 151 (k 5 9 0x15d54cd756d5550d3d4345acc1468c137e325b9522a62b1f) (br 147 (k 6 15 0x9f1538488f9ae5fa8c3f69c59dac4f97a55a1a679f95f254e4a19aeb723e0aab32f64a3093f54e12c1059cdd259095558e6a9faa654eb612959c8553a18b35f86d4763edf) (k 5 9 0xb754c28d6354cb384a3adf212a8a8ac3909b196e16709475bf4327ea1a6b25)))))))))))
  · exact (br 132
(br 86
(k 6 10 0x2230311a52888c0c8b7128227622989234924e18d0b235278196492a7aa4a7e26c9140c1d234ba1843d3348d44a04678ba6a88d60a621848d4888940aa498a2248902c7)
(br 106
(k 8 14 0x184c112f46e82812864d966a91a1594a940d24859495a66721119516069d8a72ce6667827e4299a368cc0e8e40ca92ce1694cdc42d464b95e4d8af29db61370343d3e204310952944566222a4b7aae9d46190c946f591bcaca9293b4ce2e97a4e5861e94cc44ed0b5190649ac659820d4620d295494edb27d174fd1229a751216d9026110365524a9282a4a26322350b46444a32538eea90891dd5281119519224692655929465532114649acee627ca35fc7c99893a7c9b8191d49ca3acebecfd4954846aa488a6d66fb)
(br 96 (k 8 15 0x13b5757e53889585f69f22e8d9dc2c89f4091a42ee2aeacc98a4a091938fe87a7c43dae3b966a30451863eab4092511519c29194e428e4f254a53b12251c6d17ae91f11b31b8b6c145712caba3ec8a4091746c2167a4ec9caa5748146831204454cc48e16324c52585c0cb68aaccd25a19f663662237478c845cee4489327d7e8d2e65f9fc574ea4493b198f94d584fb09fa6c948c97f318591f25e8fcde532108921c8a2c942538931cc90a067710abf29cba27c85328b30ca514e8508ee43acc9ea328fa0c03a0648676bf469731264f90246a25f6a9) (br 81 (k 7 15 0x9f36cb322236d032c8db44475296ba4a6424091f43cbf1cc9c598a3c0cb323edb93954294c321e063b86bd6d7314c8329c8f907436d93e7f12581aca9ea66978c78d91b166856254d4be3f191265f88fb6cb3a1943a688fb6cc78dc2c639669b0ba9c9f626242a42489024fced7d5f84294f1f2cdb6a9) (br 136 (k 6 11 0x2ccdb2066dd7c2350f9993d8da067b09142e249ba3e7ddec8191b47db64f9674326ea187b8fa63271669b) (br 141 (br 51 (k 4 6 0x1031ed1709d8f9aedb2a4c7) (br 46 (k 5 8 0x12140cc70a950ac240cf463c9490c7c40d028b8812455258449742894a64285) (br 41 (k 4 6 0x7b1031710a5fa1ea917e244ab6bb6cc7) (k 7 15 0x31c9098e31ec2210a16da0663c948b98f39142488a18a58cb6e424f62e05f1648b210c4a1244a5549171368cc850340a14639b610285b28498ea85c88db31e722b1b68b95263845ce685408d450c87b5ca18a31f2fdb647d3d3ed525062e638fc28491165216d98e49)))) (k 4 7 0x4f503032cc29d0227f716848190942db)))))))
(br 129
(br 96
(br 133 (k 5 7 0x15723298c945f9666ba6f171ae5f9848797e21d3ea7) (br 163 (k 4 6 0x2569bccc27eee6b95ea7236fb) (br 158 (k 5 13 0x272b320c5b2fd794dc87aaf175048ca8288c948793799a4a610a343d0e4f956a727e97a1ec3) (br 178 (k 5 12 0x5b48e9b69f63c4f27f5f0918b94ebf07745cfb29d3b4fade9f88d49d3b5f8a957a5f33) (k 8 15 0x15b2322d8322fd2f2be42575669b81ba2e7d94e9f14653afd0fad9d4ab8fb4ad3e184d745ca75fa1e4aca0aaa9ccdc9ca4a88bee66890a74f97e878928c27dc9c4b30d3b99a744656d2a5439fb1e27efe46ebe2a57e8790f1c243d3154a325f1524f9b659abc27df64b30d3b99e34ab97e4fa1e262e1235192aea9c9cc34ee678312745e6eada864cdf6075a5262394d64b791f6494a75f8c6a8c5b2449d9fa1e1666d93eaf131aaa3b274ecc343e676f)))))
(br 106 (k 5 10 0x9991d7d8db8ba4a3850a30ce411b5b26d474ce72910397d87730a32a9141a39756f5991e66721) (br 86 (k 7 12 0x464164f25488a49d1926ce12a53a0b29d2a71a524ada8f351c2a9ba845266209b6592a50b392862154111a914f4b19c8fb4bc8cce662214a970d145c68610b26d022c91da4d95914be625053552622cd) (br 81 (k 6 15 0x1373eca70db3fa1e2793e5f87926d1b489572fc9f43d3aa29254751924f1146d9a54d6c2fc5fcdcb33ee4e9fa76259873313aa29533d28659a6e99a4b0b) (k 7 12 0x17150a8248ce4cd1029ccc44ec9d1e4af99899a769d85c844293a9299a5488528e4ed045110ac698ea12c4a3962919c89ca149d2a5c212ba0af2b594f4742e431b1864f5316b4acdc50d4289cd658158c61c9c638c33d99d3a1d4b127522505254c4419ae4cd4e7b0f6676684950b3351e4311)))))
(br 141
(br 99 (br 86 (k 3 4 0x1233946511) (br 61 (k 5 8 0x67a1e7720c4992e519531f08d5290e6692251926bf) (k 7 15 0x5f9067dce45189b6190649a1436cc66197e4189b3ecbf51884499062b136509522fd46350bf518fc4198626cfb2fd464926e41a56146932a4db152a55f9f6530859c8852a5c247d2b90974999064989b2fd466719a70a4f11))) (br 109 (br 136 (k 3 4 0x19b6d58d27) (k 7 15 0x2baa91e4cd24a9d284929529989aa16549cc4e91c95a7b9110254d94c9a4a8ea7666b1a89a0b04a3aca33653615244093548a7a50491668a32acaf608a0d152754c6453a4a4dd199992549e5228b4349d199ece42a5354668254ca353a4a5b4a91525f95330e333b31abc93b458f91d4ee6614e669424e94660d053f45d254ce162771f574c34cc54cae5321)) (br 84 (br 96 (k 5 11 0x2f24aeca4ed153913b286827dc9d1d0fb4ee82e127a95a6b2913b9495d2151224d3b2114f19) (k 7 15 0x47c47ed2baa8a9ca7a2764294a144392224481429291a8a71f889234911c24888a85248a6385292eafc8f85f5f8929d99c2e885678ce9dc1c1245f43d9ead13f54e76dfa8c9ea721129e8cae14ec81a0a32948614a642d5)) (k 7 15 0x27b395250b13a60b849ec4492c8488a92709791852914a9a90747e164ce32214c6244a12c51a4d9cc2c3a557d6d318639a8fe4d91a5d051c945d3549b308a3d750a60b846099a8990a04429226683bb36220c38c9c2a1c7d835e4505c28cd1ca0ad692c2e424ed1d49e730d))))
(br 135
(br 97 (k 3 4 0x8d1fd0715a51936c7) (br 153 (k 7 15 0x4f672a4a5298acc9ea5f6712759d0c555294c6beb395fad8d549470a6b11c985f49c5607bbb9c239ce5494a51127327d38c1494d5263110aed6166af1cc13f5963db32fad727a1cac3362298c7ca1a761829dcd56d94a2307) (br 139 (k 5 12 0x6098e6ace5494467b2b2b6db5bccf06099b434fe6290a930b) (k 6 15 0x10750c6acacad95b47e4e272a9a9a9ea6b59524e1484306b32995a86242989c2c12761725090b05524f9661cd432ce563053f1826aacc771aaa927e16a7))))
(br 102
(k 7 13 0x50c7d95c446da87314a46da5636e6a63d05173ec88a0e979254452f41d6322e53a567db063e67845d414f9b6c114660c9616506532112b93a2e7dce44ad4347db66392b4c5438b9254440d23fa24a12353e252ab2246f27d026db04093430ac7b41ca34f98e6da744fabe4333)
(br 99
(k 5 8 0x17f274bd1f42c27672146792748f93b3f90c9447d17909279c9f7110592a5359ca8aad)
(br 148
(k 5 14 0x12b41d1f29c1fc508ea8d103274f8c690a1ed644feb2aec1d415148ece52f49d5259becc3)
(br 163
(k 6 15 0xd74ed3920e9f20424a8cabaa09d44d5f933599ae06b44c958d95a6e8394c276569da164ec418f9bc27c9d85a0ea7)
(br 133 (k 6 11 0x5851f41cbf12648942428a146899cad1f599b64d1c24d53e5ad414d579599176d9d43ecdb2a6ea4974a42a2441d1f3ed3e599254cdb69d) (br 183 (k 6 15 0xb5aaf3750c8306f3a93ab330c27c8144bed1741c28567acada98a4e29d33495171167622297a0f33b193ba9a96a19176d98641df71f) (br 188 (k 6 9 0x832cd43263174bcb989f49c8144a5efb0af66e869a9870709da7cdb2a51229d4b30c93b6cee4951729d7e58e0f1f) (br 193 (k 5 9 0x89274c30ea1269f4bc814493afb45c3ed124e98707) (br 198 (k 6 9 0x475194ed311524dcbe93aa9a194697bec8cada3b9870714b11d25af8b3a1849a7c95acdc229d1730e3224c9f384ce90a9ba25531f) (br 78 (k 5 9 0x11a48a7c7b24cdb30d3b0e14648d4f8b25994549db645ca73ed531f) (br 208 (k 6 15 0x3ecc35ed9358c61d2c36d1f445992e9024451a2a4c336d0a214ea214751e8750811d66e6add77a2fa9bc9d6d30c4687a42d653baeccc59a2e7da32839756955d8f93545) (k 5 8 0x619f775694a1a569ba2e30e0e126a9234817d95d2163e89))))))))))))))))
  · exact (br 88
(br 135
(k 7 14 0x335973530cb340d170fe54936858584ff3cda4a99a865d15618b9ab310c33351e3990230dff49054b2cb7152cd3066a61865a673552566152409f459946ff21c8a9fec35eca421699ca5492a84da643eb1a19499a89c4d5548a93693126254d44f21972913365d250310bb1a8d9ad11861dc9b344652041e6d29cd84d5988c349d533551b92a0f2109b3fd9645d2161aa658d3181a3711)
(br 86
(k 8 15 0xc309b4592e991a419cd22c93245a442074948d4430cb733ccb8a9e4bca924cb341e662349492fc9db0ccf48903308818ab5ea45491223c986a21275f93b22d8d6194767a468a10f455446199e914e8a1893538cf8986d4d5370345d9b191454e8c23c8939febd33d174899a0b333916911275ea2e5b9966791e79336633919a5b89b678fb9fa9259861c557b292923484da167da4e818ce7f232a4a2c4fc65948e28ca8d9a44c8723292a9294b344399a2c8724119a692264a51b4d8d243d14da08f4dcc469524cd19b513cb447f8cd0fe939a6d230cff33545bc849cd23ce043f91a911479ad148bb36720d27fda50b2a293ce66242d1349c4c6068bb0c81bfc9ab363219b3521cbd2ce52c1)
(br 79
(br 129 (br 94 (k 3 6 0xaf13d8ca668aa4aff) (k 6 15 0x2ac933ed132bc3fe329088b42cab608889138aaca9b1375b28cab42efe2271542ec61371926f2113685d0e8ecd122b3354116919899a57a26cf)) (br 137 (br 104 (k 4 7 0x2662a99b348adc4791fea9) (k 6 15 0xa88a126ccb24672a08cd88a625996e22b294e5414c5196788aa66cb25473119488e6b322d83351190e657ce66a4e53154d337faf485860b2e6717)) (k 7 12 0x1534d4bd1a2ff45ca5143485534ee4e8ba0e1174d59b2714f66c1e66cb09fcc5338a85ebfc874ed3126e52928af21c9b2944d94b3b9089ac552193bec5e8afc8515344b732d3656d430e655a9c182814d653074959a484d14954a197311ac7726d5b49460bee4f0b)))
(br 72 (k 8 15 0xcd35575535250d58aa8e6919a5e9e45ea648facaa7aa45d4d59899a4c552b0912292891aaa9aa85f99b0b40d1b2268f2124e8ba2a2373351c9ac56433910b1fc98a8f213492742c7f449172f53222f270932acaa31a8683cd47f039acc723ca3672c113142d1b13b13336c24c69a22e5ec4e4a2f48d99abac55fe0e64d926bf28cb32068bb0c2ad0b60932bd18651b36c626f0344d1b0b3359564d46f5be7630d2124e37330b350d3181a926099a54844bfc6f5ed4446ed61bf1e46d139ab3e722c2449822bd7a67c0c334cf819264dc6c6697e5ec2e8f190c333e065987fa26ce9f698c0c89a628a9f65f99eb39ca4219a679ab0348493accbfa38fb44eab11) (br 156 (br 58 (k 5 9 0x11b51c55a6661c5c30cff3488245d21988fa52acc4652161931679aa4c58303) (br 37 (k 6 12 0xbd40c25d4b59a424593728ab32fe06c32068715133e063057a1665ecd460c0e6683c4ca511354b34998bf26e062a59626d661826a99f0322c93a6eb341e2667) (k 8 15 0x8c8ff294938da26a91337f94aa58c1484cf7d8bf264a5aff3589acc14ab399a7a8ac5c4594a5583cc653148586679aa4c583032624c4f22cd8228d52bd13333c8b8b94324d3344d5224298b0cd5304cf818ff17e37b0c8b32c7fc0d7a13a3cb0c0dd3a549f46197e9b29566670cf22e2e24d332ad13548cf818cb40d7a22c93295662225bc4c90865274d24868a98b0c2a4d22aa8a4f4a998bfca50a32ad524562ecd2c84c4388b97e5561a4244c54bfcfa40d21a287faf549486622cc9d2a54a226a945d9a45c55937031365589ea91fea3af43ea624d94ab33388444d5233e0640ccb5e9135985b8a35ea06ff1f48a9822cd3ac32942ad52cd2c8bc7d921116499371b3ed135489326c8b8b88926c9aa2252afcd533cc181898b0c60bfc9b13aa5599315157a3d))) (k 7 13 0x42d332ae9e61a4eccc844cccd688cd90ca44e8fa6686d445a299286998b198c31d0d33658a7aac4c59a6aa6c8b33e065984d94ab333466a62599aa60c0c1fccb22d9a464c2112cd368cd2bcf259b4451866c644dcc6068d967213a8d1354c119c81855b448b28d033ab3433a94b347))))))
(br 84
(br 78
(br 96 (k 6 10 0x7da4cb340c4651765907859f681b344f902233352fd032dd9b1309ba0e8ccd53f948ab99bfc55a0687) (br 140 (k 6 11 0x335093545f9aa26484a14d5a383115e4d8d2614255a2bd3e286cf4ce73410af334a2334af188ad4e533124c22bc1526c2d354e3510cb355065693e81) (k 8 15 0x9fc7d17056a849f6395e5b9965fcf4a39074f8b3568893343e95e7f9c6e223e9bb1d3f5742b51fc88e33526b55436a21c4ad15acf2dcd515acd50ca447cd5a89422b49935653490cf2aad23491f41e8a4359a0d54d9264591265ab48f94a599aa5799a5fa0c8ba7e134119e5b850cf63687a4e8b94e26ec72253f43426cab24d8e5799a235966a96ea127a9ba7e9aa1a6104dd8e87e1612ac99aaa8fb86d441a58e5b97e2bc7d4c9c65339)))
(br 103
(br 148 (k 6 12 0x11d18e568ad4e50f49d1359c2444d8e27d5651d3f4bd2743d4359a6c4daa645a8644d0750d4649a1c6393543626999463da1645956cd0a1b26b1a671d27cad7da4e3ee3621a932ce26af) (br 144 (k 6 13 0x57a371d1373943c7d9035790f5997a26d975114f26d073463aaa89b41d2287a738d13398a0e2bccd2ccbd488b22f4cb40d3e8789426d8e8797a40c675798424d534cc4e5f7035797a89) (k 8 15 0x42c7da1665a4f1f1515e4898dcdc43e5e939372071b49d519cc4c2728793ea695a6918e872bd421b55f2bc8188a28d44e2126ac97aad27d47a0cf419a510e2a395b592b2b589ba388431106a215b511a4c224d4717a34ce459996ad28e9aa7e822e2174bda889485e3461225221848940c6419717899f68191342ccb8ccc481aa2a289b24c93a7f8d5952223cce3ed3e40c4263a86bed13156a399c9f57a1e26c43abd5a4bc488fa57ccc87923131094f63a86bed662131d27d0f2b596d1)))
(br 83
(k 7 14 0x1063348751894a3686b3486adc2431d60a1d26146bf355230b0ad21e365f9aa9b09f21d5a4847b10ea35e9a221e8b21e7b20d824f5335fc0c56a168f84094298a0c8b28d215e96e424b76a91d484cd1063d8ca4cabcff60bec27c8d6689f1829354ca37f8408a651926ad4d82caf49f3e84f91acd99b2c50e3a878cb348fa57922b3)
(br 73
(br 133 (k 6 10 0xa526c5919c4d8ee2951e4388f32e3e89b1c46d9a689aaad09f418ee898ad7dadc6598e4f91f3ed9a8990ec1) (br 143 (k 6 14 0x11321ecb2acc710f2b5962d9162b6364d48b5b90f519f61f68347556cd18e475a2a51133ed66910c734626569f687) (br 158 (k 5 8 0x46cab6091346daa5babca511b21d820ff2de271b6390926d9729) (br 163 (k 4 7 0x46cb31365bbec81a1e8d9f68399733) (br 148 (k 6 15 0xad27da26390d13665b1e72334af99c4c25ec743419ba1a5ac6afaa73589a9298a670f41c3444d91eaab0a68b1e26a4a331b0ab272bfaccd223ac127c68add5e4d90efb) (k 6 14 0x44caac74579fea1ac627d635562640cc74fe3a8ba0f4115e8e979474d266ce54910389a2e87cc48d96645d1b2259a2bccd225231918e53d3927d9a4891b2cd5f21))))))
(br 133 (br 48 (k 5 11 0xab40ca319a439365b8fb6523a5692287974528c446d7e63c344d8facb1565b9aa4a57a5698289) (br 43 (k 5 6 0x10749d1321c21cd5518a5658a51f484a3293a455689) (br 33 (k 6 12 0x4d8ce2cb4e4a5278689b44d971d21ab299a5b98265a0c438cb4dab41f59631d363ba0e9f0a51f4875f93e6a99a2957a3356e6095a89) (br 28 (k 5 9 0x15133433ca4949e51b0cb98a824092309212948f28dc84c1282509222fc5d2f4b7336426898289) (k 8 15 0x49eca8693e65cc5354cc2a74355e122637f938cd99a3687ca4639564d9351bd0e5b8c72f54b3d14a242a51f48710e915f99a6a8899aa9ec25194a57a568cd17c7d2ad6e21d828913e5590e31cab22cbf4d909156c16688e93e87ca4fa43c9f5284d956bf3349f31d2214a4391abf2b42ac6584a3294af4d52dc56b34c14489484a3299a36608cd2949ba8851b347d26e5226cb718ea59e848aacd52f4ad156b7305122f))))) (k 7 13 0x23a4faacbf0fb5790e5fa0c8b26ca333490a925eb2c68aa686c4c246122464e9d99a0ff09156cd295961224394a669971b4ed16518ad19d1d24483898529128329293c74ad11251a441fe1298a5260a42617d9671f))))))
(br 96
(br 133
(br 102
(br 129 (k 5 12 0x50c122a78c9a2328e256942929192352535aac46525559325393abf) (k 7 15 0x28e8e996ab23aa72850f10750e52a0a3246445c1e4250c28557079fa7c2850f126ad948ad408b78d88ca4ca727c4193e8d284090936325d49c8dac8d2b2a2a91119a393e29e3a9955b442b50732d565093f17))
(br 72 (br 83 (br 142 (k 5 13 0x484950485568dd0c63bfb0645a6641896d12d28da3303) (br 157 (k 2 2 0x22c73) (k 5 15 0x12502b6a6933ec8b465024f9323291e207470ea8aab37127d565c50f22c956acc545))) (k 6 12 0x14792a0d1d1531fd0731a18a1926d111293c84bd8f8ac926d12049f2f5f64860eab0f655926c703a91b1949c690fe8ac24895592a40c2f8d6934c93abf)) (br 57 (k 5 14 0x1175fd634fc244f9971308aa3709485832f53f40d33539095f493559215ba271d) (br 137 (k 5 8 0x658ba8763ab4b715a5e85d24f352048343a7d1d) (k 7 15 0xa732c9925cc72f4ac8c748526ab0ab31cba40a7c4e849b4450c84bd40e9e2fcfb47c498eb31b195350d039d8bd0cb6897a55e0663ab453c750f27d0e24c8314e6389f65d4c27d274340c96126ab126a7126a127425e3a4fa1e872a82f5035697d8e92150d03a3aacc71264a9324eafc3448b254554994781a9cb72fc2413e873ed06c9b06a9a6727)))))
(br 83
(k 7 15 0x19ad14fcbd090aad3d99c0c55a0e87a0c669fefb242cb2cc4a53346dfe32c8b40d9a40d5f350911cda29c97a222336d2aba42579234715f3d0be9c8e68ea7657cce0612257c0d1f599214759719212a9897a4287a3f431cd33658f6419167d9fc9c859ccdfe669f6b7)
(br 138
(br 63 (k 6 12 0x84a3a7fc6c6592e4c93a5bb0c15ac72659611956b2da2142cb56d3e5f96e2b51d2650f27c735e8b761c4c27cad336a2afa4e5ba42fb) (br 73 (k 7 12 0x27b09224794a52112144a529c939469294e4aa3ed1b31d448d91b3ed3d41d13468fb46caa31d7c506b28d8ada6e99c4d1b948245664f98f139ccd42b7374ce0697a3e839965fd3931e2640cc78dc6489986558c78da424849f2cdf6b7) (br 68 (k 5 9 0xab9228790390d444597e61d7c48aa687a4230e7e8bc9c9fa43191f661a1eb7) (br 53 (k 5 8 0x61b1cb313989a373526a87c0c6193530e268d95d4fdf6909352fea3c660675) (br 48 (k 5 9 0xad234bf25499212a11f6b72bcb89029aa2e4a96e9d) (br 43 (k 5 11 0xb8a2eae92a90a34a9a7e8ba43272733515b192268d9567dadc4d5195997e558872055a5ba1e9d) (br 38 (k 4 7 0x22e90c9c90a3490c64aeadca9a7e81a2e9d) (k 8 15 0x1274d43aa344ec64b70d22c931235414ca724e6324e5294653b3315149ccd2ddf68d9314dcfb81997472128c9092dd194d5174e9190dc7c5ba6a464fb46ccba3a422653915b19999094663e2522e908aa574954851a4a5399a93324557486322accb388c35b8b31667b46c6698e8bb2cab3ecb74e8bc8c96e284ab2deb611a9aca446a65394666640cb320ccba38991a521425198f8234d545cf630d091d9967daccbf2b48ba06ab2dd3a392069aa2e3450345e6640d5345f1a1cc56bfc56b0c876389f264a12de1e3ee4245d03186c727294c3d3a43))))))))
(br 143
(br 89 (k 5 7 0x274479334658e43cad4eb0ca1a6a8c9094653a911334192273) (k 7 15 0x8ba4c8d56b2c46a864489ab1c895692ec309525c894851a49bec9909aab5864b899a36ad639327daf465afc8e8a1c25454ee369999a07f1aeb22eaf5174d51131d8624e909fdf6484c74cc6898f1b3ed26ab087b1ca122521619567dadc27f274d5192dd8e4662e9d))
(br 148
(br 78 (k 6 10 0x13f2dc61839c4ca2a7b0f22699a869ba32ff9a9339facc494ad465fe27a5b95b134dd19618932acc34650ec7) (k 7 15 0x2fd2108312741a7c7b22d5e4fc7b22dfe39bec5594256b2c68aa713089a1f593fd7a8896ec3098ccd6665a1e838a2a1e32c3d3355a40917352a2318a12066a4c93e8c97e1cd6ec715abfa3ad1898ab284ad32c5bb1d218d8348e62dd5ed10e657cfc22c9f57c85f69315a4fa4209f7fa2639850c4cab6690ed123643b1d2130d267f))
(br 153 (br 68 (k 5 11 0x45c2549f5795a5591113f39468af284ab2a8c68c9114853f30d6e93) (br 63 (k 4 7 0xad2accb33463aa6ff30c9d) (br 58 (k 6 11 0x1352345ba4250a627919a7f8f2a1aa20f2913366a5bce4559aa8dc644655e5096e992821865ba4e7fe042fc729133672234b74c8c3336329d) (br 78 (br 140 (k 4 8 0x17e5bc4cad1668192a5b95ac351ccd) (k 6 15 0x14128e88d64991f68b8bf01ca3465265665693e5fa44b7899534d51740d076189b9f677088a5e7b5991f4f2b5077f99b39)) (k 7 13 0x1114c5212844699a3c9514895b392a25b94256a6a24438a6a46abca11f690a1eb73cd64214ad155861c5354896446d5e658ad6199a2bc9f156b315e61a0e8dd95231909a38a72ca9f62a921468c22367ab6a6a6916657a1e5096e99))))) (k 6 11 0x1b5451fce7130c740e729aa828cb0c2bac321d536394346e2e46e7e46455cdb438193b2acfb46d032c8c327cb71cd2b09)))))))
(br 104
(br 138
(br 72
(k 7 14 0x47c57cc521126538fe93a1623f41b492fb08a714f0b49c339fe629909a8e2b32f4cdb4a427917e57a4266a2446d369991b4ee6a14f313ee17492269d8b33ec98a77134d8fb3fa4e17f314ed1b4751385c242c6a2acd7f2f4af2b6269d9564dd3b48533818bf29caf2f6362acc746e1719)
(br 86
(br 102 (br 83 (k 2 2 0x40d0b) (br 73 (k 4 8 0x2656926250903091a54922685a3647ca591) (k 5 15 0x65a06558794584a4d9515070a338a28b9d48595ca3184519f685a0699a2e7f))) (k 6 14 0x2cc930b38ca6a9396eff15627c9933c94932129d53518485638899d4a75b88540cfb51ccf1ad66215269b2d6409fe1d4a329ccf24ccb368ff24d0a32cf287036a4d665e91b6794eaf))
(br 94 (k 5 8 0xaf1fc891fe57d1c57d545ba4e2de171d10b2acfe2bc69449476794e9f16681a170f) (br 80 (k 6 13 0xaf848a4391648926459d3f5b95e59a0eaa94e830b3555077112742d8e5994e5b95e15f2915f093a8b32cd1c668935b94e5995e9f16f0f) (br 68 (k 5 9 0x11357adc691492be3a34a64cb13f5256e879964f94e27d5ecd) (br 66 (k 5 8 0x4fadcbf29d0f089a6cea27c4da62755b94e26c875f95e99) (k 7 15 0x5b92e3f93e5190b25d965f94e57c245395e6946424ca32050b46d6e539967923a1fc675256e6587f5f9464f95e2bd4e8782d2c4d5662349d418989527031d43cda136b732c9f28c51afcb32489b27d0b28c7f29ccd32c4fabcf299)))))))
(br 102
(br 133 (k 7 14 0x4851b424a526447c9994afab7a1a8d8830a39f89e45a65562ad0d46d4ab7244928690a39fa671924b0955941196a606d1271aabcfd3343cb8af69da7f099491947d078dab4358c2559134f8ab518991ec87214912349f3a94a499133ed6ec714e31c995184ca0d550bc3d1325919c4c9031d558754754a24e81a668da645671a69169234610ba2c8c23a91b515590d185471922522bf) (k 7 15 0x11332c4663606956943098985698e5297f1340cfb2331b1f73f14aaf1e666931562b4990ad3fa850f65a261269fab50f244c75194a46d6e5f8cb294bf2dcea44c7c5b95a2b48eafd9615639c6d365189b2b48d2fe06a7))
(br 132
(br 133 (br 95 (br 72 (br 83 (k 1 1 0x131) (br 82 (k 2 2 0x28c93) (br 77 (k 2 2 0x2ad13) (k 5 15 0x24e98a86a30cd7340c8717b9d9ec8322c891fc98a4c95)))) (k 3 4 0xa352a0c28d4b1d)) (k 7 13 0x3faac518a33fa3c5c522891474595651a9c52a7c8fa2628ca14a51b2ad362f89f284e646d4ab72267db3c4f93b49c249472946d5a1fd56cb23e35a2665a0651831a06751fc1f546819ac9356c51df69b32d5644d6ec7)) (br 83 (k 5 9 0xa18e64997ecb08b8da764b922ab10e4da8cb311a51d7a5f99f03) (k 7 15 0x11317a51b2cbf0bd474ad5598e5f94689850d0ead658b73a9671f04393651b2c65acd5a18cb331cbf464b78fa4c5e96626e9111917c9b56912cb29435b1c5293e4b89f46596bd23293abe2631cbd2be3617a56abe52a345695e9b25e529fdf6495134c47f46606cf)))
(br 144 (k 6 14 0xfb43ccb46c8dd1c40d0723afb23b1b67d442be4e564a74c63b330989134731d22438aca933152a1eaa848a25591e63a21a891e64f0b0cb2cd1ba38c72ce1f1f11b57a3b29) (br 162 (k 5 10 0x94a3e9314a4393657a9c44caf26c8d28652cf04ca928cd446159526237191a59e2ccbf46d4e91) (br 133 (k 5 15 0x49cab44c9f276af8559aa8fa771d4d67e99a368988993afccf2b447d567da2649d132957ec7) (k 5 9 0x1191e6669322415efb22657c0eb240d2744d1b8ca922bd12cf1665fa36a7)))))))
(br 80
(br 136
(br 91 (k 3 4 0xfb46d1310687912c3) (br 97 (k 5 11 0x46d0989a06cf24ea492741d3b330c74353a87ca44ea1f1f2371508da894659883ce66a4da4c89) (k 6 15 0x4549d33df6a593149e6614763a1a90a2eaaa0c754e49f6588aa6e06ab1264e88ba1e9b67a4e6a996b301ccd52726d9e599aaaf)))
(br 148 (k 6 12 0x30ccb21e9ca8e1750b15a418aa8151ea6b3af4cd0b789a369da1616f13272fb22b3b42eba0fe85d649351ea6c717a9c8fba386797afb5993f3f23e9ba0e32cbd5c5f721) (br 132 (br 103 (k 6 12 0x8148490a365198681a268d2068799689d7c659567f1217da2e619218da269b22e90a7e4fd178dc9c63a4265a065389f43d7b0b) (br 97 (k 5 11 0xb72b48913d63a7ea48c7369164aa2e4e5632b6069d22698a3e45e4e44d6f15) (br 102 (k 4 8 0x63a2ea4ab463a1e90c7ca529caf) (k 7 15 0x12115a196ab8590332c832acfe42c7f8f841a0685aad3a26ccb47d0b4990b24d4ac729c2662a8f9266594eb309d7da1615b1547d0b89adc2b56745e26818ee2b547226659fe1613e7f234b74493943c9f53af4af)))) (k 6 13 0x2364d95f4727c815c45791f4cd0b2690b41d5547cfb1662a30d152765798679334678fe49a8d649d97a5b98666a24bcaa2b8844c3e3f890cda3861d45794561e226ab4928e5d4af46e662de2b39))))
(br 76
(br 136 (k 6 15 0x47ca7083aaca36193e2267f93ea3c65033ed665395e5b886a2f2757d1965883abaa4a1b39266671d499a45475fa7463a1e8193e948fb8a8ab2dd4743d178f94ecd) (br 148 (k 5 11 0xa489faeb1ca2acc3caf41264ea0498e6454d3a6ae158e5e85ebee7e2ccbd1664fa6e81aec250d) (br 152 (k 6 11 0x13f0a742d7a6398666c0c9cc5c0b7544c79fb354585c3454d3f525171865f97b038a91f498c7354a332c2b4a58b98ea3afcb716e4fa1ebd8585994a66c0d4f09) (br 156 (k 5 10 0xa896e659f6898c29865ec0d3f20683a37498cc546697a2f6822f6a3330186a29d29c411c6133d) (k 8 15 0x584a3d0426e8f51106cd10666964669d47f95e31d17434a76690d6197a9122a9994e85a7c4e8811c4da3c8bd4888bd249f66ab453926308b330cbd29d222070d5259b1d0a249d17584c21b561388619965ec6c51d179ba3a4dd4f97c0c282a3cde071924efb127aac4e2a46c81997190615057a5fcf54e2dd5917b3d3ed132267dc9e16354bf0a3c54651ed6da88e2c8842d19c6ab54747682c709d2944eab58e9110f289a121f91308a71fc894087f2cd22bd05f97b0b46682c0c5e3f09)))))
(br 132 (br 64 (k 7 15 0x2fcad354cf22e90b3490adc418ce398ad3692ebd10b4951145c9f2953a5390b23ed3a9e4eb1c8a93a8fc5d5a27475294a7598b3294a714640d66ad6788fa2ead33ca727daa40c49d7e8c906478eea317473254ad1464b94acf1fd7a91) (br 60 (k 6 12 0x85a529fb4227caf28af45e95e618a30345c8b9c5110af5e96e61c84275862cd5a858a513aad42d8e6a88d9f685b3c6192e4f95e8918667a164f9fd7a91) (br 56 (k 6 12 0x528bf3552b1719e6188a4ac0d211564f94a2546d56845d5649c7d2127daa57875295662b4a50b2b32bc6d4859e1b49512aa52758691) (br 52 (k 6 11 0x952f449c8d5e92a2f4da879843fa1e5109f5e95e5f98666c85110a56387db3ca55990b51d7e2751f15b15618cf2245593f0b112468fe85c557a91) (k 8 15 0xc328c0c318a72dc9f2bca2bd1262949f2bca31713e51d1d43d7a4a89f4a59b211965f96e6ac445294e5791529d6614b1f6187daccab29caf1d446a4e85a959e30ca533c55a166794a4eb1cb3342acb320244e62ac696485b8a355a11f55a2e9d27c47c9d63ab4cf29caf6a91f44d033ed4311f5593e631564b91b295138f93e7f06b1ed4b89a367db3c3f9122acbf23eada067da86a308340d568927e8e0d6a3b587f2254b0b5ea446a93a528a191a5ba17712a72914452d057a2f52a889414462e21ebd336422ac2557ea529c46ab42fd174e95a53b54af0a54858ecf0b24aa4252b0c20747558c32acfe0feab42ca54495e294a367af52261))))) (k 6 13 0x40d1b09f4e967134c41664aa0f334e9218fa2ac3099a3e45c4cfb5993e5583891ab32554ac714799a3698a26bf18630d4a5f94e4fb34d5))))))))
  · exact (br 138
(br 156
(br 109 (k 6 11 0x41d2b5ed3530a2ca929888f4c553194a42c86220cad2569d266ac8ba8954895d7d89466422a55f50551b89074ae6ac115a6754148a62545331113351e267f9f6a493398a2f09) (br 79 (k 5 10 0x1174649893383931879fecb20e87a8c48967285c135c7094244a3260de460d066a26b332665713) (br 99 (k 6 11 0x1465795aa11465f95a910ea4acfb4470a8c91345cfb3f88d4e8ad4649d2ca929907320e264d9411c47f485f6518aaa929bc6d2b4999ea9) (br 84 (k 6 15 0x26a5b95b3313599a97173fd0f15e53a2e9fa1f2b27e8baaaa493f9ba571b25646d2b28d3f60a6a3049d224a72c4cf2bd9757c41add3590a12fb2661647d0d37918270b52a13ee6b13) (k 6 9 0x30c9b28b1b32d4f17f13182fb0c3af895b066a4dd1b70c5c65956a5a564d49b2ddf657d353862f21)))))
(br 136
(br 149 (k 6 14 0xb2ab584c716e815ced2666b2991e458846cabb6a649d17e494d863db4fe54cdb2c71baf8992c56f4916d5849dac8b7a4c8432c5b92459a488dd24f3351866d95635e3729) (br 125 (k 5 10 0x2bf4956431ebf3114757e62bda369b26263adc6dd44349af210b1346923caf335) (br 131 (k 3 4 0xd145cc326edb) (k 7 15 0x4fc24b1922a38811b613414d52126697ca44dcd76da2e51e6697863d2d3330e1e4d607312069984daa29a91b033fcc332cb71ae84c6d339bd24524994249acc60649d2f3fd1765d3c8b90f998d76da371f))))
(br 131
(br 112 (k 5 9 0x11730eab2b4d45d5a29ad444ad0b30d82ceb132126a4fd8519) (br 140 (k 6 10 0x99a8aa4b4461cfc2b5752a6e2a3cd4d72164d6269f16762cd19fa67211494d5454a5378d98730e7edb) (br 144 (k 6 12 0x57d6d5453554b325b5555e6b242cdb94b046d9867da17891520d267912a9acb12b49c49ba7ea3a5e95ad21873f515474d6b2a4a5361) (br 96 (k 5 10 0x89264a92169faa632cc3958c36d96735d795466b2911b4fd2b186db94d84959866dd6517) (k 7 15 0x12b2a2c49624caa4db25e9a89bac4a7224ad12b58912a9544959b67f1022a55ad8b1335a4856d24891c6e24cd2b2eb35546d226b49b08665695baa22dcdb85952990b7548a95595e509742176f5b952ad15142d3250d8652d1)))))
(br 141
(br 148 (k 6 12 0x44c6dd8c4655ac4dc5612c75b2cead919b0d1d1d35d552c66bd2436ccb9984525e5b58d55689872b) (br 112 (k 5 8 0x21347244b1a8eb0a8b1947c5066f1d232d49532b) (br 132 (k 7 15 0x7db442a5179b8a98fd05892068ba969bde45556351cd79ba2697dc451e6e93a268fdb51923f6525f610a3cdd2f818ad20489285a26d89bd55475c58f5115545cb8b1d619baa31d05bc74d751e6e47d199da6749) (k 8 15 0x8e9376049be251faaada992ea264b1a891dc4aa41d51d9b8ad8fa27790e216ea956dc4488489e6a3614ac474b11d4912b66e2b63e57d352de5749122b08b2a2a9263a5615a48b0aa3d04bcd4456dc52b549374ac38932a95882ca3e47ab458d5a9114156962b6e3423d5a48dc459c8f47d5ae2b3b4728aa4cada3191325493508756a3aa926682224993ed2bb09811534535ca29af791a254d042b5a254d4436cc39ad8632c1))))
(br 151
(k 7 12 0x31e968b94b31e3e9ba32cb0c398a4294a332b1554763f33266878bda6aa34ccaf49d0f6891928f090fe49b453563863a1ed153cc395c4c5597942535a797e2a2d116260b842ace14c8f24da77312629dc262631e7fa6aad2f62b55284d1c5443154a466e163694865703)
(br 101
(br 176 (k 6 9 0x689b713296ff0d136d4690c2d2b1a2958a3b452b36e6a4a51990c9c899b70f0a8a647d6889f2b542c7) (br 186 (k 6 14 0xa95591e4ea6f1f11f99ebc58e3f9f2a6a4a6a2b5528bdbc939474f0a1265a270b1cff43c99a6a36d514d66ea491d556268ca562929adbcc74de6357) (br 191 (k 6 9 0x28d2b24295c9c44e8a4e9ff0f45c425524693a5094656b1c44d274ad174b89f26ea4a62db519138789d28451ab58f57) (br 196 (k 6 11 0x23ea326a90a2f271af6f24eff15ac72270f26a7f8a9cdd31555199392754c4cb1e2627e168b9132761f57) (br 201 (k 6 12 0x49c45a567f1cc6da8c8fa573313a7fc3c6893228ca1274a956b1c29d52448288d2a93848d284b13895336d4945d2b43d32257292c549293091af1943d5a4c489a57292627dd65094658357) (br 206 (k 6 13 0xc7256b8cc44ad1f4c54154b32276d321424a0a9f19121bd921b69368cd244a6ce9ba62a9a2e959418c963306e2505374652bc29315a5194a6424dcfb4669357) (br 211 (k 6 9 0xd743c589a24f9178ea5687a6422c79545a2262a93465231e320d2d15251784ab43fd5a8e9ae95a1e4ad312a690a2f7942559466aec1) (k 7 15 0x1572fcd136c87d244ecad17169185992a5163c93a84eec50552c29093688b1e5a3c5098a2c79525516892731e322a2a92c4d1948948d2d15251784ab445d1e1f8be3792b52d1724e99b6c9aaa2d18fa9e7fa1e4c4939c27daa298aa690a2f7942498d6495c66aec11823fdb756b36258ce4cd06b88ff8e9ae95a1e4ad1935d0f0d2344ea58ab484924569123e9427091a5d13a8ea5687a6484ab28cb06afb1))))))))
(br 96 (br 181 (k 5 9 0x137384549333148498a6f09564a39af192b32b2628ca06b8a6a9591990889265094ada361) (br 186 (k 6 14 0x109b8cc52721e98ab335207194ac49e6e8e909b89c2b2ac2a8881c258998a6a2e331ac93535e324c65757) (br 191 (k 6 11 0x14ea34850330cdb1a243db6426071326a90c6461a9f2b24e95a4281bec54e629ba1689a564ad1740cd17d8fb24f1313294cdd2b45db64d53f4ad1740d8757) (br 196 (k 5 8 0x30ca712942662d1263211b661a164c51749ca8952acc85f624e98b445940e2635d2744e3357) (br 201 (k 6 11 0x224994846da4295ca495d6444d0351c25192a2909c298a264acb3a571394937585274a5134c517848989c294caeb244d032a63357) (k 8 15 0x2bd0343c4de16619b67d9034d6268ca8c899f693a1e8f1b6958db4ae6a5048925729425a290adc49d17a0aa235d0f908999890b2172b4c4b3aa62a657139487fa4f554dd612c31d4a481a4f3145e122c2a9a8a94b2270cac54ae290a6a53cc6b22176351c44d03b3a632b35e33571c2449321aedb4852b948fbac8db40e124863250551485312266d9872912745eaa89a5249e63090bf29e63592566b95319abe9c98a8a909534fd374852b949314de12485455063214140b6c94b4485a3b034ad21466c39d)))))) (k 6 11 0x989f6a910fceb132115235d134c53eb10e24ad494fd320ce9f8f299408a3144b7924712569944822932832169f43d523fd0b263133ed5ad1056dc489689316da7ea4c244ae26e1))))))))
(br 129
(br 133
(br 141
(k 5 9 0x13768a12909378cafc4ed274dd7e6dd7c2b57f5566e86cfccf)
(br 96 (br 107 (k 4 6 0x8329c8b09d4fa4d0f116bf) (k 7 15 0x1accf2b27d372622c245a6f572ae4fa78a3a6e29a7f1e24c83bf8de1171945d1d9fa1ea7087ae49d53a6ea30b998a6e9297158ef25aece27440a6aab0875594e5693e2ac9f2b5029b93a932422ae3aa3a1afcdb)) (br 146 (k 6 12 0x54469465a298a4227d1d35e12bf098b32b0942812257184909465a2ad11d35c9f112ad84851c85094e8f2b909dc648956932b1) (br 86 (br 171 (k 3 5 0xa1cd5334dd2b) (br 149 (k 3 6 0x28a9998f192a4b9) (br 147 (k 0 0 0x0) (k 5 15 0x14eb097f19425565c90263cc50f14398c5d334d4708a8d3535515338cac337)))) (k 4 9 0x23aaaa42bf2ac8ca624099e53a6e4da1eb1)))))
(br 103
(br 136 (br 92 (k 5 8 0x7d14d0929c5e49d4866a27632930c663bec5e66a93a32ab) (k 6 15 0xb12ba9a8da11653d1cd74acad58c65592a29aa3234d24589e42b469a48f2aca045393e5295e56b8423ca32b692aca8489a5e90a9292a6309)) (k 7 14 0x55ac4bf0a35488f11eb124479224a98c9350b24f953315248ea33415ca12ad2265397e2fe9215731a1a1abd829ae4b12b5f623aa3a2efba5a562ad4b51cbc35cad58a5644cfb4adc25c9432fcd74d51951d2b90897c4e131b0c72c64250d3515e8dc85722ac20dae9595ab18c87f2248149cb94661325))
(br 153
(br 88
(k 6 12 0x264892e51911e3b94f4724a389837114e60cad0f276959162648f55a7c23c7729e8e4f919b8a1ea311150c9f4be8e4ee1e26f1130656af11356a1e55e56c3)
(br 83 (k 7 13 0x10f23a958af53e3287ab498a6e95a2e9a8ab274b94dd538ca1ec10c126aa8ab475b89060e198a33714f94f3fe8e2863daac9aae4a0a6aff4de564c61f11084bfd8b4de86112b92bd514695130521bd85cc466a8cc9423b434d64b2f) (br 68 (k 5 11 0x5f98657ad6c1232a48834ae4268c941fe9ba4d2b3ec83578db518ff4dd2b5fd0d2f) (br 63 (k 6 15 0x9d023abd265193e6d97f432a298a429aa324ec945084c97231916af2fcc32755a4f93750cfba38c730cbf95a1f11226a4a86a59f72f) (br 58 (br 151 (k 3 5 0x172ab4ec57bed49) (k 6 15 0xbf36cc30e1b8922a38af2fcab69d5795a1f111474ad0f8895b7526295dac13eb94ac651cd8b4dcff1b69d578db5189d5591d56d2b5fd0c90a92489a34d)) (br 53 (k 7 13 0x13e5689f2b62292c64e1242848aaa48918c91a9a9c2612329a9c21ca1f79182baa7ea48f28491a70d944c8f3510718497270a321c2ad20c60a7ee2484e1aa9134dcfba3911304ad26457ae460ea488a4a90d26562932b44e1e9d) (br 48 (k 6 11 0x5797ead1565798f474ac4b0ab4ad5e6392b5f8b68343c910b62a4b9465495555a2be8e2e522304b995a1e9d) (k 7 15 0x2a51e7d97ead43c60a923ca124247946909506be3052f549c36511e27cee419f62648b5f88c952ad24473512325c8a0c2549464e1569060fa47dc53e1dc92a0c91292adaa884a3313525434dcfba3919233570995257e7dd0e564ad1387a7411e41abc5f1bcbf27e862a8a1a6247e35798ca6a708466e2a3a1e95c45752576b15e6dd0c4c8f2a4a128cc947dcbd3a4d0ab23cbf48a8e8ea1e2765657))))))))
(br 88 (br 173 (k 5 6 0x236a32a244a6c8d90d4451ba8a9c5fd7156ac6c3) (br 178 (k 6 10 0x183415349795a8798331302b496d98aba5a69b1121f49127304d14bf3249511b4912a491b3055351) (br 183 (k 6 15 0x55ab5631167d9261c3735ed4f1553f55d1c11f133ed375ed4f1fea7a9e8ea314755926459469f43c1828308f5cd1355a968da6e3599e8e4f9f6af09929e9f9fe3fd1d465793e49b5c2257156ac6c3) (br 188 (k 7 13 0x29e5594eb8ab44f9876307f5194e4f91952499225364c56b52d1349b5cbd92f8987fa187fdad3ba793e26e45c452f46c45a3c1d53647a1e4fa64c15791b7d9194352f1ff1b43c88c854e49d2146daf47) (br 193 (k 6 14 0x1264d8fb5194ead15649d8caf0fe4795e539f649b5c608ab92a7c15a60e143599c7d2a5564994f29d363ed464f91122ca346cc15791146cc124daf47) (k 8 15 0x9f04caacfe225264451b53ab4144673594b3f8a318c9b27d4e4c53548526d7055a0d265693e6b9876315a60932499114bc3eca7a7a1b731825521a53cfd5629e4edcc554fca74d8ad3053e44c4fa9e47d0d373eca79f6a75188c97244a8c88a3c95a6420d5625af6b5a9695cbc9ba2695c6c47b055e2571124e89ab4c115e4dc6daf4712544532b486f1fc92a6293276ff29acda77b924f118c9525153127e4fa9e4454346d4e265113055e5054f6bc6426632892c2a99027fda488a32a2a42b925e60aa68f8d)))))) (k 7 11 0xa1384879ae6da644ad37486222648d4d49b8d88f28c9997ae457aa448aac8ca769fa6a9791950e56584ff4bd438e8a892319444d18da1ead14641952465514d441a1ea9499c223c8322d3e20c3692227642aba7f19242e14d556c1)))))
(br 132
(br 103
(k 6 10 0x13747d5215b374651f63a2f1b18e2368e8f6ad54bec8b9198da4b0b2a62a4b9ae8a6ab5394462f13)
(br 133
(br 86 (k 6 13 0xa72dc43e86b0aae9f26629d468d89994ea32532722d1b43ea64653123f299f93346ccb43eced10658d67d9176f13b592a6a612e4593713b391f4c4fb9fb1c5066e8fa3221f4d50e6317) (br 99 (k 5 12 0x11347cfb1f69b14d5d499a9a8ba428cd5d3e8eb2c4a44d24c9d4fa3b250ea5fa4a8ec6d0f) (br 139 (k 4 8 0x9d539b655b04b92fd1b) (br 109 (k 6 12 0x47cfb1462bb294c91a32c7726d3a28e36b71461cd3ea10fe4ea36a513a8d936a929c3054699a1eab9339288ecfd33a1a36b9) (br 104 (br 135 (k 3 4 0x23eb7304cb) (k 6 15 0x1125c93f55902b0a524ce86b70a35ba9c4a4b95ba14585294dd7b518a1a8d755ae6693916bf09badf3349ca55b9565fc94559424f883518932a449a7d7e28d4ec113355d4693b2c929478ca3f1b)) (k 7 14 0x4dd7e5393655d0c8cd355716e2dcd7274ab609254c57e146c1146bf24a4dae44ea52b74f8892fc9f2c8c132d1b3185594ec1284da1725fc94cb46cef2107da62c111294ade428b26e87a664a53343e86b58a726cfbaba360cb305068793f1f3ed319089946ccb43ea6a9))))))
(br 143
(br 83
(k 5 9 0x7dcfc970b932db6619a2a30fb569064f8db4fe3b3328e418d1568db6bc6c6593f0f)
(br 63
(k 7 12 0x3855a87b44a1c5cc707fd2d2743ca9ccda227cd743c4fcce4215b631cd1d63b2c9fa666588eccd6e4cc6198e7fc9d512de4a43cd7888618d15c9fe4856d94c9d6f1af3f4ce86db2a6bd89fae95d51d0f6890f4cdb64be2f1328e5496351d068e9534fca92255afb)
(br 68
(br 139 (k 3 5 0xcb4fcd730cdb) (br 109 (br 97 (k 2 2 0x20d0f) (k 6 15 0x286a4ab692865c71419f7276091a8caa2a328451b2c8d996a92944852929281347064a6da46e82b7)) (k 5 10 0x43cad35d53242fb21e90b2d1330c90a3a32c4f878ead106097e92c85969f)))
(br 58 (br 78 (k 3 6 0xc12e4709dc652b519) (k 5 15 0x40a2eab36cd731ccb30c9f28cb92644b93e51a1ead294e1)) (br 53 (k 5 8 0x4748327c5452968a2ead35d0f15a6b93e8b9b69d) (br 48 (k 6 9 0x509c25cb1c8128e56a1ea90b7878656bb6d1718e518c74752133861b1cdb418db87851b454943d17569ae93) (br 43 (k 5 8 0x831f71d2b50f35ca395a879ae549512a4656da2e9d) (k 8 15 0x20c608cb0f35c3d47436d065063a4f9ae56d44a1a26619b72921e2acc32e547102a4ab50f638cb305472b50f54854b2d3e30cd78b90f051a66c1294b993aa25b9dc5c8f254995b69d0c7498a4a4d1731d5a32cc33461e3ee3a0ee329964395649b6d176b8e46b95a4749f20cd743eca18e6da0d1d27cd72b6a244cc336e5210656a1ec71c27dcfc60a8e56aa465a7cc345c2de9e2dceedb4e90ca18ad2e6327096e31c65a7cdb45d3a4d))))))))
(br 148 (k 7 13 0xcb04529da263c6d2f0b76d9a263c3c0d765a2321574d14fe4e97cdc5091a23d672853a5c89354ae224ea617255aa72726c204594eadc44aa492a72a0a86999fc4d89954a4db6174496c4b3952a1942c149450d374f95d5468e2855a9368c4c1475454b6894ba9c4c87b6d3f49a4f31) (br 153 (br 83 (k 5 13 0xcb36c286b718da26da2e54a331b4bc6d93e54bfc8d93e8b9530f1559095afb) (br 68 (k 5 10 0x242929a2cb1a2c336c19641a4d6390a7e47525275b64752168bec579866d9a313) (k 8 15 0x43cfb4743ed068995a4fd447da1e2a240b453f45d5a3922e6d921419175682062e51c4cdb3fd3e87a74a18aa44cfb70a324fd6e1494c94270b1d171f6db4853a4d0d12048b2a55156906878db152ad22654a0d0f4e95c4984c55568a928ba4d5a44cdba38ad2c9373ec83464ad45e3a879848c8c741865b448122d5156836c9aa8c4cff4fa1e31d170eedb4853a6b1fe87a6236c98a32a8b462614a57996d136df63ec6d903134653a75125484abace909b71d7da32484db93a1e8b97e232db2a42c95a4fc5c63a3292aa2d122e68cde267f))) (k 4 7 0x1b6548a9a1a6f1b3ed0f))))))
(br 135
(br 133 (k 6 12 0x60a672918e35d2b90c9492d0c53ca72872590c7c9aa4aa191b36e3ed10cf95a3a9298ee1182a1aeaa6892a0440a66c21528ba4cdb264a330458c9572639255165331) (br 109 (br 143 (k 5 8 0x3e9866893f46e4b211523fa3692ca42dd3549d3a49c443f87fbaa7f31) (k 6 15 0x4ac8f4c49cc4c618b9304ad9a8ad30d36548af2e4ad18c6896f60a42b724250a6d270ba6095a9caa5132925654a22a48619462ab04af484b91867f182b726d272a6524a4c14868e9d)) (k 8 15 0x50ca561152b13053116e8f99ee1098abc5496270b44c78990718e54c4d9e24a2dcc733e272995a6c41d3314e929372914f1f688a72431f33d5233d1f8691f6392931ca9304e14c410d448feb1ade5299a3e639c2d189a8c29e6a908a4a7298ac61a50d1b4ed1329da263858ca331da34930429d25588d16098f2118f114c63e45cb19834529288a2e9d1179ca231b0994e5315b942549a2c79989a92586b3290a36b11112651b58b44a711b275322654f4cca19caa42755268ab4494a79a8a768a42c131e52cb1629ca62949115e5311425185115f595bd4f2929289a622569fadc7f2349b49e52b111e50e8a86a524a51129e371f6891f1c24da26cf485293458ec3)))
(br 141
(br 133
(br 140 (k 6 12 0x16d13b51aa62fccb4de66a1d1c1076756d7f50d075f943af9354a63f631a2459526397e67ab4869b6d7) (k 7 15 0x24adb2a458cb1a3b511e712c08892c552224b15c8bf57d1fbc8a958ee21e4bcd04b9b0b4449d25cc8f244917bc91dc4ae217e679570d1e53f31ec2e12aab0a1a92868c7d3350c50e829fc35255c925c495550d1d4355321083aaae21a31f56a3a6b8a723ed150533a1868c74d736e4b29))
(br 103
(k 7 13 0x12b2bc33a56b12fc7093390c5c23ca3588f211e3bac512484e150c3470911588f29495a81093c46722c8d23c90294a32136ab294af70b1c08d559264dc85294089b3ed8eb90bf2e5298e87b4888b2c8fb3384dc85512c51938857aad1326e0e24422d22e14652927e4599d1d136c7518a329c9b45c70936a8bed5aa9)
(br 143
(br 107 (k 5 12 0x17321045a8d824e94a5c89d4456edb2ac4c94245982a70b98ca230d040a8e1a65a56b1) (br 149 (br 148 (k 4 7 0x58ca098668d14539a37b16e54c84c7) (k 7 15 0xa92e4505454c952cc945d089d1d7026090d30d63190b1a6aba9a9755555d51682c0b44a6a8244952e109d2c63246512cc858aacdb5cc84d489d536329aa4311222b1b02225a22b5c216d6596f4d446424bd654fe8b49)) (br 86 (k 6 10 0x304c6c444b91e3fc65d8d13385264ccea4eca698cff2dd4ed1151305654a54e4653a4652944aa4c7) (br 170 (k 5 8 0x4d4912fc750892e522504ead12c6a2d245ca922454754b025b5b9bba8b210b1484ea31d0729) (k 7 15 0x45886268c24e927212da7fcd461c34c7226172d161465c65265f84a5514654690adccb12151a26bf448cb24d9315690d0d135884a552a363494d14db316b1c84549b444a8450b1d062e4c1284689c25095260a24868a368a8a90ac4a2a767fa9cb34718e1a26d36c86a8cb19c3211a270b1e8e751562249344d7e2e5b6638a31bd8d5949d172752c454a26c691)))))
(br 148
(br 99 (k 6 12 0x4c9872b0a941aaa9ca3a1f4a195a4d491425cc942fece2757b32e8e2ca5656c645ca228c9a26b17268a9275) (br 144 (k 6 10 0x2c6b3d1d3f2db330d11dc814d8c336ebe25e5fd556735d6e3053954cacb0b1288d2418f5797f2b68a6661a8343) (k 8 15 0x15eb108e359aec1284418b2b895a264a727233ac60e4ce265749b24cb1224a795aa47fa7e41d19b78b92a48b1f454a768e464a9444ae50d1d4652b998b92aca144519358b915d608a2893a9134ac5c9471906720e2695aa526282b92851153b6c32e8eaaa565682da0c65a26ad55450c740fa50d171e4cec64bcb616ebb2b08a2da26aec952626c99abaa8946465352349b5448a20cad2daf2933586d16c2da4c4522658d44ea4942d947612f355182ceac228d61b18b6aaa9292a575d13332313b1b1e0afc7c755592d45125155d2568ee94a2aaa8ea92aede54ed1)))
(br 153
(br 88 (k 6 10 0x3663091957857ce51995a2ca488390921a3aaa9f8a732e5648aa49295a958ad4af6652495c64a92e4c214647a0c7557b4465a5717) (br 83 (k 5 9 0x4ec8b9b6b909954b045152b4de925251d4ee42a0b447da73110afa3a564e52ba2a7719) (br 68 (k 5 10 0x9cb055152448c84e146468a2e92952496421f7215c921a4913475219c8db2a63293) (br 58 (k 6 12 0xa1a6a8ea42b91e436c8b1e582639321dd7270ce470a567dd241f54323da29092b32d134fdb71927290845ce58236d175ca329d) (k 8 15 0x8cab448a923ca7223e33512724e5c2386922873952622a8d9436c8b9b6c19caa2a48a1e4579526224ad3b9089f95f2b2b4917085c9c2c7484a98ca742dd35385219c8d23ca924d57223c7d8c8e1484c12e42e58e90c653a4d07dab483bc9392a519a88c12a6ca385114843e91f194e95c274b94449dc86925446dd0c8f1f447a42a19529d8c856d8c56dc42e58e689b690d1d55166f25e63a611215c9324ae921346da2f6554672089a56af32db6ad20c918c870943394653a6b)))))
(br 88 (br 139 (k 0 0 0x0) (br 173 (k 6 11 0x5bd7f57d3f09e498ce40cbc5255aaa8a49b4492aaa494930892c0a8d45a3b449fa4e14f51146538a33fd179f5167251d3933922a91ff2b) (br 178 (k 4 9 0x149a392295949889730d4e460a56a9) (br 183 (k 6 11 0x51c70883a8d1324ccba38e1245170d089124692e64281070dedb116e7248507a3889a0f4733922a92c65ed8d1f649a2757484a8a229096475a38cb0da51d455ad1) (k 8 15 0x23cd12049c92256a4c9c9aea71132929c939516326d27e8b8690250438c645163283ce4c154892a228c9b4491525ca322c95aa30a9a09724dd2b8cd15a24ed5364c9320f63276bfabf4390d1c709a290891548c11c250c938ca230d4ac44519368af5fd5f4bc592b54625741584b94668ad119697c868f9705150ca724ca1d1c8b86a560cb4368f1922444ae589689038d08b8690221b3924552554ad68955534c144488a5690d2422e1a484a368c648688968ae44bd5f4fcaf22e1b391f64e5274fd06959214e4ce48aa68f8315e19c5106d3e8a24dd1333d1c9322e1a485020fa4989798c4f1dc8b33951445212c8eb472a2ad689391562246f2bd074731e3fc934599d5379))))) (k 6 9 0x4592e57a0c4d89b8e85b514917f84af1a37d1726930a95b9264651134460aa53241d3732db6a9a8c485522bf21277196da223fda343)))))))
(br 153
(br 144
(br 133 (k 7 14 0x2876946453cbf609965b96d5dd8b83959a691933e4aab119a1ad6aba4a839976f1566d97e50d573ed463ed2b5b93583a4ab90bf838a5adb0751898d8d475552b65d4c658b992b1c53d535b541575a960895b060f29) (br 125 (k 7 14 0x2246898eb9524a4881564d2448d1275724bd6355c60d0d5263a0c2e69e988b931c83aa507710a7608ab41ccfb198e910a9a6e7753d075891254cab2748929ccf2a6832455226a93244a76d8a133d8f390a733cf6a1a4a5660e5b98f2b15e45aa25399f1d) (br 109 (k 3 4 0xcb4ec9c48a571f) (br 97 (k 5 10 0xa19b8752fc834e841a730747d1e38559525394655694a2c29c9348a5241d0695a3ad122ec7) (k 7 15 0x16e9d2c4a189d3056f1f0b170adb070a6a0ea9444c12853a1fc4faa627d17274bc93a9f2b1cd625389d2acc708f52d125894e4ea7c276a663cae3e8ba3acb04f8c795b2e3e57a4c83893ac47f274934f8c7107b193a9f8fa3aa3)))))
(br 139 (k 5 10 0x18261a74890ab89a56b109d226268b15556d432b52b30d3acb36d0b) (br 109 (k 5 7 0x1134641832b474ff1f2728f95d4d62294a7498a530b) (br 149 (br 133 (k 2 3 0xe155d25) (k 6 15 0xab25caf2dc284b95a6ba9aa4a32e3254a74554a14ec4c2fd3ac33ec7da245b8a62ac4e8eac7515962ae862dccb50cc7619f71f0a955916cf)) (k 6 13 0x32c384a12e6ba54b0a9d30ccf3ed0b0b11d56332e3e949128584193e92ac51f2450b556bad109d224cf4a62661a167da3f35)))))
(br 156
(k 6 12 0x5498efb19695ca54721a4fa7e1112e61b134ec28d572e61afba393750d3b152266224d583130bd99557635554d626b194a560e12e58e4f9522ac9b8bc4c8b18656cad9f27)
(br 159
(br 147 (k 6 15 0x2249d6da7620d7310d274b188982c318743186db958ab58cc7495f71f1f66dd1c50d116da7729031e22c350cad95b3c28c8360d6b54d8212151d356f0b) (k 7 15 0x186b750c70c45078fcac61ac6494a72875524ad78fa8e51e56db45c5552b8f99efb0e228c51a826722d7e1f653a0e4e8813455551c9fb08d147d6b3ed41a6a8d720ab8392eb94283faacfb2c68b28ca0a2e33916bf116a088322d413ed46db6099d624c12576155d87147a35ac4c6c6aaa3a5385649d3c5aec6519268b25d415b98f0b))
(br 147
(br 103
(k 5 9 0x2e58e54888d3d2586a2e61c4c172ab22e222aca95688cc44ad61cac56a530b)
(br 133
(br 148 (k 4 4 0x48498a42c12262de1b57) (br 144 (k 5 7 0x47cfb12ea9b2c585966308965a8c5c947251725352555d46b7) (k 7 15 0xa3ad32528f1d4d42dea9a6ed131c9d2c53212bb0aa64ae6ec1284b144d04ab8ab31d0d68aa4abac25e4a92a69bd448968d6428c9760ae45894d22f252c532b488ba658253479306b21e4554944bb05721825c9627f54cc420c86c4ca365851afcb11162053e958d258aacc79291728d82e1)))
(br 148 (k 7 15 0x4dd4153d3147c51cad5891228e98c456132ca79a32f869521529d63868c466b1321a90d0c86a328fa873b1434461abf98e56a3ac311346531609963f9194744ec3521a1a22232a79a2618d12acc33fd0e3edb) (br 143 (br 68 (k 6 13 0xb72a4a8afc57553a09528ea6a95b0430da295a1ab11a2959f6b90b9a6a865554792c84a18cb50e56899f6e10b96da1a9598719) (br 88 (k 5 10 0x8b6895286c4c86a43434ec6b8ab4196e4b9172b24286b0cfb) (br 58 (k 5 8 0x7f465210ad689c2cb28270a434310d89a866d84ea6479464b936e5711) (br 53 (k 5 12 0x48686cb13220cc75cc4c2dc5318d5330da23b8c38cb6cfb0ab30e872b142709323c8fb5ca329d) (br 48 (k 5 11 0x959b698982991e52128290a86a918d95c647da26b912b4c982509c2909523c97250e329d) (k 7 15 0x36cad35d1d0c336d2b88a3aa292b3048ba0a63651f66d8c33ecdb1c30d4c8ad3c8cb50cfb36d528cd442b5b657541436569a9821e542549722846d9f6a9146b99094344cfb30dc250ca330e329d132569424653a2831330cdb1872b8892b196198a6d128c2e4d13fb6ca2c4cc3a189ba82989c260a64691e488a429d9293454cc344d9634521609212e430cfb90a764a51cd74ae2257)))))) (k 6 15 0xa3d4c142a9d1cad5ed356893124b512a31186a2f132a6bd8a92e5198694790a2f430cea3cec28e489af3186a428bbec133112b4c12a5566b96e2275f53cff54d43659f72b242c3)))))
(br 87 (k 4 8 0x19efb45d3b36d2b51d29) (br 99 (k 5 11 0x49aa34d2759651e22978fb92c7c65c5c1a3512049d2844eaa5962a56f0b) (br 81 (br 125 (k 3 5 0x97a24a9286a5c2d1f) (br 143 (k 5 8 0x286d122d5313e6bd2c1074341ec70b2aa6ba8e83b6cc3) (k 6 15 0x2c658d6f17e83a4a9f20fa317e4da0e6354e8650e970b28653a962c6b932c92a62c152e16db04fd0ec6a5ced3730d2f))) (k 6 12 0xc136d63a1c2cc34ec53e16a399f2b25667bed2f0cb85987172164da7647ccf7d9b61af1f4a5961966dc7c539530b4a44a59667a16b11b6ab0fb49add1647d514a5874b)))))))))))))
  · exact (br 129
(br 84
(br 106 (br 92 (k 5 10 0xfb2cd9e1cd94679fc5189cbec732ad9e6119e9ccf44e5192268cc259e9ea24309a290a130b) (k 7 15 0x4cd21418b22bcca2a90d3ee5687946256e121d1328caf67ac4ad22a9ea160cb2b20d0f588456562c95ae11cd0f2a2a0ab29ca428cc7445e728cc4c68ad634656a590f45abc4e6327dc259eb336c226324652b67a1623cab28ccf588b133e42bd)) (br 104 (br 86 (k 5 12 0x15e84aae2fa4e66519336da162268ca122fa369367ae4a194367a16b3) (br 141 (k 5 11 0x1f67b29c8594e091a8afaa322c854ad9ebf19e9eae42668eb8a56b1) (k 7 15 0x4bc6794e4d926a3a1e25ebf2cd465d1665894142458d465e7116285a268a8a74be3a41a57751465995e7b0b351a148599e25e2d916cf29d2b5f963570a751a5633d0b24d665792f4ad634d05454e8aacca3a5687ac65e99))) (br 103 (k 7 12 0x5c9355f962ab13955844aad236b52c731ec5ca4c2c51e2bd16398fb2ac485f653ae4f629c2f942b949c6c28689a3d625594e2168dc648dc248b5f89cd152f2050d59a8c275f62cf134ad1b2fa45ece24bed725e97e424911228f20484a329d5991b38546ad) (k 8 15 0x4dcad056ce62a4e63a4f5378da9c53a3721026662a0a42a79c8289fe40a9d5a4254110290a9e371908aa7b094863656a2429e3656c2c8da5e568519033d5389ba3b0911d3f93a990fea31b6ad4be2a2829ba331b212ad858a34bc466731542e6290afc136af4c89c95627516995f84893295afca7484e18d8fb29d46b109958a2a56a1651acc26284a820c3319cab5214bd1b53856946a723628cdb56c2d7eb9))))
(br 78
(br 87
(br 92 (k 5 11 0x27cb107d424452146329e2256a36cf0db20d2b99962bf) (br 95 (k 5 10 0x2b456a328aac238a651148436c9584a4288a444c91e8892ab1) (br 106 (k 4 7 0x8ca128335c2566f70a963ea12b3) (br 107 (k 3 3 0x2b43da8d1b) (br 109 (k 3 4 0x22a93c4509) (br 103 (k 6 10 0xb329e225195a910718890a51912568b384a84a59564ad5a27c952b5f6538fb29d0a29d4b5187b8db84b1) (k 6 15 0x3851927256b36aaa1e5ae573323270e3470a4e53e0c9c95a87de499dbc70a3284d949ba4289a32466675112b49d1546dc2167390da8994e59b32a4ab49584a333d12ab1)))))))
(br 95 (k 6 13 0x27256ccd15272569ae4f94a26c398da8d295223888ca4442d229f35cad40c2414999a1640a4612244751f5865289142d3e6b9494f51588a64264c64fa16b9) (br 92 (k 4 8 0x29cdb4f50f09f8ca4a49d1984a4253b5d0b) (br 106 (k 3 6 0x13d0d758c64892b4ab) (br 89 (k 5 11 0x4249cb844f438903194bcad709227b52c8c8ca8b2870b) (br 97 (br 153 (k 4 6 0x15aaaa1f1353c8ca1ea7) (k 6 15 0x1391ae70c6d134d52f495111af192650f11e1e5194d9f66bac48c9c287a9c384b18d95a8893744e5e9093935cad25633150956b8d78994ecf)) (k 3 3 0x38441c4cd7)))))))
(br 75
(br 87 (k 7 11 0x38572d136cc317a4849135d7261a9c12612a2cf4618d12f4c312b689265cb5533908c348ac45e9b66a9ae46cfb61c5422ebba7efb29cd78d884ae50d2ae224244292284ae43ed266bc6d5a2329391b2b35daacf) (k 7 15 0x2266b8e153b3c1269148562484d121f114be2a14a68c6d4b1eca72368f67a66c3186ab22a68ab467a126d93626cc35388f29c9ba78b1899f6bd09145521344d55894e6b8eab3084a42bd3849335cc30e19c8b384cf54e0f299ce52158843e866ac8616b9))
(br 72
(br 87 (k 7 13 0x2e4599425c892a5e93225a22e5aa5eccc5f8bf18c954788b519ae6a933264d55e9721374bd468d88b4c9aabda3ac456a5e588519166b35ca7116fb8d8fb222832cd720e31114a8502f89a8d562ca99cad136ab3c4c93e6d9662257a6b99e2c4a1256d138636424a13455a2629c94258a435126e95d7d353865e2fcdb35ccf888bd4ace121258ab29cc4dab15) (br 103 (k 7 13 0x24258a2459a5f092129a9633929e539455985898652c6c8b1edaf191ae9c8b1344b32f6334311688a2a24e85c255946539476c250cd72fea64e48ba28bf2c54355cc42951e1f4895888e6b9064257a4251b5f94523d6713) (br 94 (k 5 7 0x849325cafc4248b5fa3c9f2664e4ad4952f59956b1) (k 7 15 0xa745427e2aaac6b22c689ab15498ea3449953852932224956ac2498a1a938a72263a90a2a4c6e2d185afc53824d7e6ac246ad1616b917e36d4e26c954d52138519264d18ab0c15a4c8892b4da4648d2c89e31d4449a2c2beb7a928fa8d6c4794f33619666aa16b1))))
(br 69
(k 7 12 0x6197e3457b15142a707535ca78d8a12f5aacf1156aa4292a3621f214551e27d32b11151e5712b56229c8da4a9c8924cac57a6b868a231509b1dd159ca4287ac58623aa3a734f23d5b1aca70c32254252b5d9e27c9948447532b8b457ea3)
(br 66 (k 7 15 0x6bb3ca750932529a2c32fc1450f53902358c22b50f68af45f83fd1c17b478c954e126d4e2324da9e7a0d12255a6a8eb0943d2185ae43448d2cd722e4d12657a24259a4c4255d2564ac855149b4453a64e12845c97a89998bd131505112cd4eb9284d1172388a768943459e89091284a8452b8444a12d11263d95646927234a75984953190a12936897ab96785e8f244889a8a32d11a288a64a13862aaf) (br 132 (br 81 (k 7 15 0xc32fc1c2a134586474ad5e8d727299c645526d725f86b936b91b48e95abda3a9c22235d137095a4da8499345866a8995f8a115aa75ec5418d8e8a71e55ad127d722acb328ea72b49f5e85c8db1d126a6a7c1857236ab57f0b142384a159956284a7345865f8bf2cd4a475472857acf) (k 6 11 0xb9264c32fc9c868b0cbf2f4fe3692f444ad20e662ce8ea711b2e55a2f4d16ab3c4c91b568ad36a662f672889ab15)) (br 138 (br 87 (k 7 13 0x54672b138470b4470a24545a29ca2270a646a93256ac20d53698699384899cc64254bd2b632889122235f0c26ad4519688d5708f48da22232d1284ad619666d83e91eb1284ad6a9ae46c93234952b59e46521224d15e9e45f91252489465a24bd2a25e6aac57a55) (br 95 (k 2 3 0x2663ad1) (k 6 15 0x21e88870a43394750f508989f73958b0c46586ad36c8c89fcd51b4c4e18892a56b5cd51ae6194e6892a5595acf0ad445a2b32a2a0ab29c93946cd18ca42bd))) (br 144 (k 7 14 0x444d5151889aa11f432ccd72fd46cf0a5a36a323d9ea715e1e57223250d4d989119b849b5656af2cda21a2d553cd72cc6f46c5597a5291e599aea36783dc6c8d9a26791d26d7aa3444889b54f4711d1e5255349baa73951a5e1867988811aa8abe9e50a4d1d0f2e124e70a76b11fdaa16250abd1d19e58986e136ccc5e8a746d722f4b95997f0b) (k 6 15 0xa74f458858cf6224991229d422c5c2b29722c6b611e53a8e66c327a44b545894a568abac4ad29546cf14e13b52e621f47f18c9f21d72a358912146b14c8ad33d42bd))))))))))
(br 132
(br 81
(br 84 (br 103 (k 6 10 0x272cb43cab90f245ab0b09b4f5195e9560964dd1f39a4e4f23f3f24e709368b5fc6c689422b459a449f43ea713) (br 73 (k 4 6 0x3fd1b43ca11218e95a87b2c7da26b7) (br 68 (k 6 13 0x385133eca092242ae44a676bea1e539133ec8329d6ed12b44ee8656861204ad1c4913855d0e242b4448a3b218da26bf06da431d20c3ea7d568795acb) (br 133 (k 7 15 0x1aab7156cb2b48da866595abf10f5e922569a2a69661f56e27f4346d7e2b596a710632e1e56922354d132cb943c418ce87adcfe3917e6d9a26a9724f95a658a55b90c4d97e8990e15abd534d12ccb72fccb5395c29d7a56956688ab295963556e2b57e61) (k 6 13 0x9f559b6bd2fccb1373ed7a0878daf55a5b91f46c912ddb6599a22b596122399371b3fd7ea713951d1d19c9f2457a2f491569a229cd53856e1a31b09b8d9fd135f96715))))) (k 6 13 0x344c32fc6b97e930bd8d9fe5991b6d9f6a704ccf5b6619724f9666a97e9d0d78d8d72f5f7150bd8da1e6b95661b3c12256942cf4544895a9368848b3d7b13))
(br 78
(br 84 (k 7 15 0x10f2b48b9b65547f4188136cff4f9210db9cccd5525f4b43d6608b46d0f3fe3e8aa334911f709371756b2c3ed5a6aabc4fa1e1969f43e429f8d54f5b6b705b996519c9414c833ce4c24fd6745ce213265944611c50651c854088b1cd3e5694727e42bf1b65691b2b59eb9) (k 6 15 0x14248a928c9c2908fb43d13679726a9ae5facc30cd7354b933d1559c5c898a122459c3c916193d5c8d74446ba64915f9aadb226559668b9aa3ed9e9f))
(br 75
(br 87 (k 6 13 0x3ecc268a42bd13eb935cc30898ea94adcc32cda26a9ae9317a499666a9ae61c54599b67d88d464e13ed86a71f69995644e36619aacf) (br 89 (k 4 10 0x354a71330dd2143d2693b2cb71269eae50b) (k 7 15 0x6727c245aa9c8ce3d91d4e5964f8896d91d4e54ebd13e46c9b4bccb4e5135eb3c4fb444d94e4f8d509dde5aa8aa7a6917d1b4a49b65ab441926354ad23c4db3e164fa26216d555ae444cab8f8fb44e2a44e160e6cb44cd14fd26b7)))
(br 72
(br 87 (k 6 11 0x599525097215a93689136a97b331b61871b2b5a26b9aa214ad226a4a626b8c39b90e7f2cd7b1511335e363eca92cd5a44d1b8885ec4daacf) (k 6 15 0xa799a4ed543c17d131dd9e47936539b6b2c6c47cd52726aa2461558ab8593e2728b67af49917aad045ace9dc7d1326c99c2c89b3ca78da5e56afcb3))
(br 87
(br 103 (k 6 12 0x4dc8b2ac4be528a8bd92bec24ad11731756c4c2b4b97d8d12ce27111524988b99956d5026d5a8eb4549484428ea8b2f5f66ba271b) (br 138 (k 6 10 0x9f7d8ad899b6222ad28566d135c8995a59afc2b5a28b9b6c306da64793f8a736cfb5487d9842da665134512bd) (br 83 (k 6 10 0xa39febd2fc23e368788cc6d0f68a4252d3b46e2ec321e8bacc4f636132c33aa2e46daedb0ad5ea66fb) (br 73 (k 7 15 0x2151968ae415a42bed1368a7eb70d189966c32fc484b35c91b4749f68846d133090ad12255a4cca423694a5efb26d13689b659aa427d175c96e6187da4b1d688d554d945551d6895a4c8d154d4443e6655a36172599b6d12fd5d54e27470612a5551f699c75476891d12cad5f9af3d) (k 5 9 0x17afb1f7330fb68c4c2de26479f63ed7adb04c985215e95a5cb5c89afc5095ac3)))))
(br 103
(k 6 12 0x23afb99a4e8588b59a1e5eb541124996499a42673991d3f93e49d5347cfb45a1ecb1494fcbd9c865ccc931725ebee3a87c6c24cbf29d9646ca9a7e31c9d0f4d966ad)
(br 73
(k 6 11 0x242fb44d0b09f19d0f85a2673116878d1399132df1b45d0f22d5a1fc8da0d56cb10f658b732da2b307dadd1336cfe2149b8d17da26b726ca7284db8d8db44e1eb9)
(br 83 (k 6 13 0x5cadd1b8e93e0ff1b41b6c20cad8d9a25fa6c2b6364fb2c47596730cb2b6662b4d12fd06a9a2cb31434cd96419722e4d15993132d370f) (br 133 (br 48 (k 5 11 0x1424cb2c8b3994a36ca15cadc9b1aa3397a65aac6595abf) (br 43 (k 4 9 0x49d965c97e59c74a1a37472b4459370f) (br 33 (k 6 12 0x2aea19aab70419fd6e479364fae4ad2cc5bafc9387f19ce6cb0ab36c9b32d7f1377123f554184cd7f3d8e95b1b) (br 28 (k 5 10 0x20c7b2ad6e569967f19620c632b63e9bc6c2acfe339cc2dcad6590e4d9670f) (br 23 (k 4 8 0x6a8cb999fd4b4fc6d96f1b1cc5b9670f) (k 7 15 0x20c55c6c8b16e4d95673196459370f13320d131cd0f3556e3550f5c9364f95a4cd1b16f0f6584654341a671b236cb2b57e7f1162ace608368adc50af50f26c9f2b45b93e5595acb1338d99656afcfe25)))))) (k 7 14 0x8b2868db6c429aa68aac9b15d54e4e44e3699a428795acb1395762656afc2f50654c8e8ce7322c27e432715b1b17a56c3d96156d159d5345e264fc5c97f471961fe866ac741fca55b9730f27db61a290adcbd36c56b2c9f7d9671f15610633aac9b22d966893e56899b2cdb0fefb44d6e1071b4cc8da72db1b693abb135f96715))))))))))
(br 109 (k 4 6 0x129485729d0a935d72930d568a2315) (br 137 (k 5 7 0xd733cbd19e49966a921a5e95298ae4514a9679620ca7fcbd073562ad1) (br 89 (k 5 11 0x2a445917444ad49656cf35c4cd528ab453b2f445491889a2c3) (k 7 15 0x88b3cb92dcd135c9592b8aa7aa8a6294a424a61a244b148495a0f15688b709333ce632a1a11e369dc1c588fe67a0c49d3ca7a368f459294857ac308691f4b54c7b4ee8650d211ee0e24248b44bd17a61a2cd78d93ea3))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, true), (108, true), (133, false), (149, false), (153, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 154 = 1 := hmem (154, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, true), (108, false), (93, true), (92, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 0 := hmem (94, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, true), (108, false), (93, false), (111, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, true), (108, false), (93, false), (111, false), (102, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, true), (108, false), (93, false), (111, false), (102, false), (99, false), (96, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1.main
