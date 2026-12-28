import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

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
    ClosedState 116 238 (0x100080620000000000000000000000000, 0x5c760001000000000000000000000000) ∧
    ClosedState 116 238 (0x100080604000000000000000000000000, 0x5c760021000800000000000000000000) ∧
    ClosedState 116 238 (0x100080600000000000000000000000000, 0x5c760025020800000000000000000000) ∧
    ClosedState 116 238 (0x100090200000000000000000000000000, 0x5c760401000000000000000000000000) ∧
    ClosedState 116 238 (0x100080204000000000000000000000000, 0x5c771501400000000000000000000000) ∧
    ClosedState 116 238 (0x100080200000000000000000000000000, 0x5c771505400000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 132
(br 144 (k 7 14 0x146b30553e8a6d2d27368ba4c61a48d312cc65aeac42e569aea1a8ea0453e46146628388ea050d5ca44102a3368fa5343cc347d58b2448c63d34fa328465664f9174d368c91e555196ba2cd078ea6483a461ff2341e3a2cd1f86ad45a91d2d502309720ca28a334d4753207fb482abe96a7d2e522bd) (br 137 (k 7 13 0x13329c913248f96a568ad465079aacc4593622e9e2fabe24eb12ac53ab53e8fc5c56956479360c293ab5225748113693a2aad2ad322b56ac71198bae2a485991e431ac572be839fc83ccd0b9a891a6b415b41ee949a9449aa0e65646ba5255d14f58913358aaf450d2949c93cd4a5ac6abd05499194949ed213ead1477324e9b988ad5991f49e2b0d) (br 88 (br 134 (k 5 11 0x8ba1f310a5a4ecbafe77c28a30be8b27d5a0f4bb49d37232468ba4e8fc5427cee569165594eb3) (k 8 15 0x31a53232629aa8a8a9312ab23456ba48d69225074555a246cfa76772469f52e9b1716d2862a87b5d2b6620f6b64cd17a68b793d3949e4623f238ab1c2a9923c8ff0fa9fb686d168ff27d0f0b71a1b597082a2e1573ae89fa68ab1e89f0da99268a32ac1e4fa70a7d5ab30de54d4991ab213f2316aff4cd0742d0f4a459ab3274666a24e48e9b4114b9adf432e4569ae8368622a8525a9f4ad8a893a964c52341d6a8ad4c36a325acd45a4a2d2afa32d764abd)) (k 8 15 0x615696ac71125a8dab309b15c6b244815696a42c349394f47cab49e2e2acb55e9661565d95a31c348122c26d5a4c9c2489569f13eb33c83cab4c92eca72ad1727cbd2ed2ca59431773b13e59d2e4e99a2e83a1612e25e9ebfabe2f93f1741cffb3a1c6487d2b453cd45696b49599194945a64a32afaa0d75492824ee931d454939fe3fcd57a049bfc8f27eceab937231724dc7c4eeb63253e8fc9c50e468fa72ada4e2ce770f868ab2b49115a4e5271d5224caf58e1ad9742ca7286a78c929e764dc7cc1acf0f27e2ea3))))
(br 138
(br 137
(br 134 (k 5 10 0x4f539485315bd0f47cb7aee87afe8fa733b4ad27) (br 99 (k 7 13 0x13916a4e9333f95689464509649c87d21c734ad128c98450916998de690d2a6a32449c40ff48d3a59224fa1f4d21bcff438e6b11194e9392ac9d5887d22d42e111d1f45526ce11c92b484de1fc9b386462baa0d1dfe99) (k 8 15 0xbea828cac4589e4a1324e113d5349d1f5626294e5b88726d3e29a83ac4ab2d4da29c9f3bc84878a793edba1e83a9d1624e70a7e8e1f48722e672b08799887a094e5a88f17c9f47c87246ffa4844d24772b507b38b790e7fd26ba2770f28e91bfd1f9089f49d075fc99a770f95acc27512509395a8b50da5a91219133b5a0e4926339a48891644cd314c9c221513810ad27512508d24caf26107d4c512509c2348c6ba0e64f936438fa992671918a3eac64223b3351e56bd)))
(br 112 (k 7 14 0x116599e43c92569465390e28c8619c84f9f5173ca740e2691e53a2ca1a85262aea9a9e9694d4793e86d4d48b31d174ea244e62e45a34574fa92895ac5168b91f3fd661f48d4753e166791a61aa11421acb1144308a48d2851221cb1b4af214643963695e4d220d330fb750c246cf6725653d49632bd0ff4f94653956246959b5710db5d2728e8c2595982cac487284a321e51aad8e48e2e99) (br 142 (k 6 10 0xa74ceb2bc9a4248722c96b490de4990528d36348d64144f1ad3b3990e484b37fa6445d07439fec9) (br 127 (br 145 (k 6 9 0x2bb595b4484bd4c95b1ac7f449427d15b574fa1f69e9295427cf2358bd4ed629097c8694f9fa4a939259ca6a69) (br 165 (k 5 11 0xbaa2331147b3afea7a72a6ced350bbb5a83271475ec1c6394f5ea1b1f) (k 7 15 0x2cc53e42aca629ca6a8ca833f2329ac7c90a0a88aeb2726aa0847d6645c8490cfc8faf45656250af30d92afe20c99526733b1475be7e9c8bb65d6f9384f6fec5a9f2159c90ab2b3a9f3f0b190a634924a93c36776b2728fa6a4fd394ed7a86d8c92a6a16b594164e839058f8a4a9a5ea1a9ad645d16686a6ab14f4a4c16775b))) (br 152 (k 5 10 0x23cc9d3d7f4944fa7f110854f91e2fa3e4451f95a7654d1f4ae2e2f52b45e0e9b) (k 7 15 0x27d0d1454fc5c9ea2f2b1532357f4e53f1f21a2f4a3314ab47a3e07f3f192429624c89d2658a2f54286a7c5a9924ca3d0e22d17266bf9764ad17a791e2ec939fa1cbe23d1f29e47932873491f23c873988f2429f13e27d124fd424ca1cfb27))))))
(br 144
(br 72
(br 131 (k 5 7 0x4a56a5b9628b0a1348974ca522c572bd2ba5e9355153f4ae3a81) (br 145 (k 6 10 0x1dc9b4ac4c8f25c85aa64b98ea6a86e1c9c85cd35354370e17293c3cffce94c5ea1a690b9328973b93f4e4bb25d367f) (br 152 (br 149 (k 2 2 0x47545) (br 167 (k 4 7 0x595755753551434972a2d351d) (br 77 (k 3 5 0x44c9727f1f49d17) (k 6 15 0x44c93a7e49ca7a5a6616ab125ca33b85aac4a31741609c2facebf9169fa2f930d35f2ad450e89f31c5e2f4b520dcc093739c8d3a9)))) (k 7 14 0xb9524791a434972c88ca2acf23fc7fa3abf972bb185392168bc9cbe3fd27474a33f1871a4ab1fe7f6927ea78ee24d364351d5353344f0a14c9b1ded27b27e6389f8ba562f481514c727e3e23c8bcfe4e97))))
(br 92 (k 7 12 0x6f4fd0f0975193225c8f2c49b234da234f21b4a127e8b8daa35aa04479024c897264b13687d284b151899234b15d84f67e972aca123c17c6f4b91e5da34f206b9ea3a992848d2ed6ab32569e8932849b5a87726d2b92c343f902588fa4c825cca828aa8f59159a64599f44b9463f90ea1102b712e50aacc2bd) (br 127 (k 7 15 0x15513b454744c8bd314b13693d284c907b3997643a653a2aa9ea64bd314bb2dcc22748d284bd1665d97a993e8bb4e46498a5d93e6137dac0c2995994627a83acd3a262996296e2757a133234c5635d13a274a15e9234c562274bd2c4a15bd3c598f6839074e8b12a8a1324c2166991e4da2ce8facd3141e17252d248cb3ac8b19c89b2cd924c46d23a5d93ab341d2320e918f663a6d32b5) (br 77 (k 6 10 0x3f91e8b45d2518a8fa2655a9c48d0745a1a20e3da657a63ad413a59588b1234d28c9532348fa8c191cd272ed326d0f64ba8a89a0e79) (br 142 (k 6 11 0x10ea12f4b51946d1c43245943a0427c8f1fca8892be9bc9343a46990da192874e9a429c612744e91e49b256a3898a5e8c9274b5508ab285327d) (k 7 15 0x4facc1f53a4b9324d61649cfc6f4510bc69b0a568c84ce569ea32b30e66da6887a3eb3166559ef0a21a69b493d2570f53c5327c7f918731335d52e0e0ff072be4f8deb343c4c4c92b41e2614650964995a913164899a410237cf48789a64c331))))))
(br 135
(br 90 (k 6 13 0x4ca523d14c63a1aab1fd07112649f41f56691ce495a0f4517a9a8932658e869134953f39bfc0fb3141c89588d64ad0d5150789a44918da112a323499285664162eb9) (k 7 15 0xb9264c22e50a93912a32564f98e2c5c214647932b35c9fe4ad1756c1dd2b2b56251cfc7b41d23450fa9587d4f4ad6397a869352f50d7f81bd4650932b3146bd5c83c9f48d2b4bd7085eae47327e86bfc5e95ae1308919129887abea9a5543d5ea1ab121a6b26a95a1b1321a2f55b91912a348ce45196224683ac4a322f057084caf5072cc61d3591b1c53a672b2576916663d162624b5d24b3f4d5fe9d))
(br 156
(br 147 (br 72 (k 5 8 0x224871ad2309f4ba4644b22a31754c44ee44be2f4ad44a46b123f13) (br 90 (k 5 12 0x434992f517988b921cff5991744a478710d4450e435362cd735b1724caac3fd668ba6345) (br 78 (k 5 12 0x2cdc228b2244936a321c59a46b122e8ccf4598f64497a95a2f0511f59a4713) (br 48 (k 4 5 0x5643ecf50527a829e48ba4b0d) (br 42 (k 4 7 0x8ba333d51535434a489f3e91a56a1a79) (k 7 15 0x4f50d2b289a0a16a7a568a35261b5d26a4d6ba9ea1b750fa3a85a4695a1f4be3dd146385951832c15355e87d9e93d2691a86a142051a5e9174961a5689482a7a868fa2b73355eba3147ba28bd4347d3150a310b9264ad9e926628b34c5235893182a263d11a92a0a9ea1a234812f48ba573d4350a49)))))) (k 6 9 0x45c6b23eb7ac69da9ee122e9da1c31c8b1fd45a689f47d6645d494ae631308f13c5f57c8cc7d66264b128c8ba457ab9))
(br 162 (k 7 13 0x14b08729c9922d3a45d0ae14ec7d1664fd5f8ba3e5a9231d0faa6a628390748c4c12e6f17c95a331f57c8f59922b9051a7a3dcfc9729294a7b316393510e48a5c589469ecfd314f89f4fe2e1427d1fe4fa268fa648b05f4fc5c45932928fa5052522dfe9d23e2751e7fad56727) (br 90 (br 159 (k 5 10 0x598feb906d48c7b1f89e8f8bb0ab86a4d1f2f83f47c5f6396f27) (br 147 (br 143 (k 3 4 0x252c74345c9feb3) (br 127 (k 4 5 0x112c72f40f6869dc3444aea3c97335) (br 167 (k 3 7 0x15b4c54954d354ad17) (k 7 15 0x22451d0b559324eacc2265f988891eeb61324ea3d675f0932ecbe5983c59a264f45c933052c513af87d231661ec892cd17af8bc1564c8be4393a8f59a478f262918fc4ad7344ebe9193c0887a9ea0a899576f)))) (k 5 9 0x1321395647e6283ad31326a92a3a9111f17ca159a9eb9))) (k 7 13 0x21c4fa8c7909f3fd1fa590dacc9c1fc9f47dc241d0e4752223ee1244879d847acd07898949935d525354ac7093643a5c4fa3e399fe52529ad8e112c5f1cea2b31414451daeaa69aa2f2325627e2ea48948d2c7524a7cacbd45ebb6993a7427d463c81f926449fe4fa8d5993845d0e51962e12453b27a5888724ab14883ea7c8751925296aca7b5db4c9d3b3f))))))))
  · exact (br 138
(br 87
(k 7 15 0x11a4ec4c4ea1c4ec843597a4692e4383f1ec43a2f0737d3a32439464da274aa11989b7d0a81192712065993350436a6681a42df45d02790814d90e4f956478e245d1a25c8d24c9f56b6411e87638df4082ac4c9b4fa844f92e1e4348ce3c9026d4d942b1)
(br 127 (k 7 15 0x4da7c27c976da6a8698ead20a31a764389b1f4871074ea9a4851a89a3a7312e4e90a9f48d3221499132ad64acc99882a3255166612153227db2bd17aa107d4d95a639265092e25cad4c92537c99248994282d73b4d90a4c926db2cc92c34f2b1) (br 137 (br 57 (k 5 11 0x2324eacc4796664a7ca10f23f906428856f9164394249d32b111636d32ab) (br 67 (k 4 9 0x1364cac44facc0be3f8f623a2d423e962ab) (br 52 (k 4 5 0x2acb11164c8c920ab1285be9b) (k 7 15 0x37c6f264cf28b272345693a5e9323c88b2149f265626c9f4589b2231922d0994f9561e49d4d8dc275364f97a589044697a588f26c86f1be8b4d92c5693a4f97a508124993f8f29b58954598f2589561fc4094258b7c939bd365f)))) (br 142 (k 6 12 0x5909b56b64409263e956790813c87d8289d9f642991b690b24a10f2649425f0ad23c934099241532509a4429565e942732b622f4b56e6e6da6652d0545e561574b192b4cae0e87) (br 152 (k 4 6 0xd90b13e8ad285b21a4d9368df2651f45d0a9b) (k 7 15 0x2d6339bf2b14c5f11a4c92eb323c8ba4e2723647f6dced212c72a2c49aa73bd20aa5c9c1b47f58933a93e92520b271254de771724303c09174ac8752d27416da56d3b5fc2a72557490b7e771f0df4964f2b1219dc8d03ac86caea509567921c5e94255c850524220b215a493c64dab1a78a9a7f25162909425db7ca4a6f1723f2b0ab43892b22b345cf20e6c8acc9f45d6290c9c9ba5703a2a0e9b))))))
(br 108
(br 153 (k 7 13 0x11753cff14f9890fa691943eb6b3a3d3729e98a7e23d2f2b13e4b9425d9565cc7d132f6254ad57895264af8991d44d194397b4e442aac9caf6975cacc2bcb959c8c2429fd3d5e2bd2353c932857215e5093a5ec8541515117f8af53e2707) (br 135 (k 5 11 0x156b93fcb3a426da568fa273123e7fcfd2308793a2622e92a54ab5cacd07) (br 129 (k 6 15 0x6da432522c9907f2849f2f4aba589e2e84dab49f284bb1ccab6da431d24a1424fd2c83b6e3a910a12993f22a2e3eae44ca4a172b353d2390c9c2651759a0f13) (k 8 15 0x136db21d050af47d66556624d6471315e4f9725d88ea7c1857a27d1aaf1314aacc40966b9274fa27c9d44cb3284ab4c913458ca8c246abc4695650ae62e41d2b262af29a95a2e83a62b992c843fd1fc089b3ff26265174957623b8d2626d2769647d239ccfc4961a9196627f1d4649fc9437cd52b0b392c34f226c8f1328cacd0e13f92c7d3548c4ee4b0d4652a131ae9f427566994964231c266b6bba5c8fa8695cfc8e89d9f68221a950fa38af49d9289b21c9d4cace0a2bd4b4ad4f8b846567412651753c59c8e2727))))
(br 144
(br 78
(br 89 (k 4 8 0x23b174cc8b09984f074651d155fe99) (br 85 (k 1 1 0x99) (k 6 15 0x9b1444fabc9fad291a0e9c9458ca042bc8f64a726120e3691d919643e95e0df45409e4710ee8390e40c955793e9126440a849ca0e1c6528c90721d32bd)))
(br 54
(br 94 (k 5 11 0x24a998728ba343e892b1144611c455420cd6329889b5ca042343d2c57291) (k 7 15 0x30335595556f979545555962e9997192ae45ca442555e4f949515594a53158971595594a494a4ba5195915a5555c846b4a32ad2aaae549408af162b964d7448cac92aa28faaf0aa1e4fb134c5624681be97468b14d956b3232aca5258b524a5593c992594c91e6ea95136588fadb5c8546068babcbb4a44d95e4aae5234d1625d894a16b92cdbe2ad1613b46b4ab4ae64b0d))
(br 48
(k 7 11 0x9508d4355e474b29111aa1264245325d95ebd07b5c4c921d2e254814344aaf55e24a0f63aae8bda6a5cbb4cae44b927434714fa624a97a12e8ca047503daaa32955c8bd1fe89a34b94cacc0fa971942ea54752844a92e395c932ab)
(br 42
(k 6 12 0x7d1364787a26a9a498fab92843eabc67a462e4afa6ac41e4fa16a1a4a48b892a12657a09982942bd24b0d5c9071444c50782af56291)
(br 36
(k 6 14 0x24d724c9f42e499a28318ee1fa0a8b9b6b926481c6a3425c935c902509331d17220aea929170d00f4bd2fa0e4ba6d765089541c5e895755155e26ca117a995c96291)
(br 30
(k 6 12 0xa107524d72558ab4c9431d08ea646321d66558935c9627d07d3fd135995645c3ed1441f429fc95728d0b92cdbe4593f92c3425d0d255725e9424356291)
(br 24 (k 7 14 0x196bb2915d2c4ca3eae4ae9645ce345c9634510d5c916488fa11a9c9224147426cb12849340c499fcab5c974589f6ba0ba26a3a86ae49112846c5d2522c589f45d0b19ca5223592a48fb5d1172e9163ec768a79) (br 18 (k 6 12 0x11eb905449572b4a84674825795637c355ca344d156579132acaf2c4a1a28334d0a16f8de45c345453b4d95e479569992a459331d12a1686a328af284b9468b98e97a91) (br 12 (k 5 8 0xbd254791746fc34509621d4a11457a8685c9f45d3cd744755d174f345) (br 60 (br 186 (k 4 5 0x7d1723ed3426882489170d) (br 162 (br 142 (k 3 5 0x45c8b2647d1725d) (k 6 15 0xa3916683a7e7d172210a4710fa9f96459a0e4115e599322ccfa458e228d343e81a1c451a6a544c8d455932459d43fe9a535723e9342e48d8b8de458fa5d)) (k 6 10 0x142459331d5348d2447d16655875166355c8af2ac59ac422ae4fa8e9424948b8684d9565893549542b9474bb5d))) (k 6 11 0x2e4992c4950ea2f48d19652414a12347d1957213e5c902bd2c5324750d33cb35d0b93eb3a3f92a86dd4a6a3a0b28d475725096345)))))))))))
(br 156
(br 78
(k 5 8 0x1132bd275a493cfd2325c204793e93644c794155eb3)
(br 66
(k 7 13 0x45a0443d278b8b348e6630916d0cd42acb38991f4d6b22e49b6d9635d159ae9a19a9f4a0889ccd0f4c527aaaea234b150494ad298d56da5048b266ca1626dd56babd0314685a3e86553d2b1626dc3d035ed3493a0645a830d)
(br 48
(k 5 10 0x2e54d1f4ad2048d2642658e4b93e5d8204d71323c41414875797291)
(br 42
(k 6 9 0x5090e3e9744d5342849724d730d2b44f9164088b0c4454955a24e87c157a20aa590f3f1be87cc493a5e1a91)
(br 36 (k 6 11 0x40d4da2a6c46abc5153543502411f4a688a3ea1ab9105c6856a6a25a68b905a32e361a234755e8fa15e4baf43dc347a2f56d5554d436ea2342d0f4751f68a91) (br 30 (k 6 11 0x2c4589f4990595ca6a8d13657ab4348825cc3449d131364692632a2d5a50972434ad2355e2c437abc59234971d57a91) (br 24 (k 6 11 0x15a910b358a0a6d9361725892305938408ad48b3c4dace2698d744cd723e94d48d3325d238d0790f2ad5759ea68b10fab959a6345) (br 18 (k 6 12 0x5355d4d45d16537451044d9424c91a6921c574ba1a8ca268df2051ab9162114352057a06a790b4451955a91) (br 12 (k 6 11 0x5350d0b12e4fa2e4ba56d743da624b86a3285cd74fa1688131c8b5695d204589d47d1657a9115a489351d69b45) (br 6 (k 6 14 0x162af1755744d409050d18d8691aaeae4589324b8be7d21a14a9a4697a16857a350d2c8fa17cca2bc9927cdb2c4a12e4ad434bdae8390754d0b4751f4bdba8ad262ae9054d0742d1f4751668a91) (br 162 (k 6 11 0x7d0b4591a4469b6752c4ad15a0a88bae48b468ba3e8ad408ad1041bd725d1d47dae8394d4569347da48b279) (k 7 15 0x4342b2b949d13414baa685891a698689920d74ae88157ab426c93589327d0d23283a3a85a4d55b5347f3e8811f42d5e833c41589765c9f4229022c4ea3eaf493a9a92ab49892f0daea442e445ae8452e4593e94d554bd0f30d11a3a8fa434ca1947d434b220d7523a521a5689a8b214ae4451954d434adae935494fa0ee4f8d4811646511422af50d1f4348f23e82d32dd5238d))))))))))))
(br 78 (br 168 (k 6 9 0x4ad1f15e439ff330913252a43949264c9a59692649fa460b272b2b391718f1d4ee96475b7032ce829b70f) (br 180 (k 5 8 0x89a0e918ad41dff3328a48d134ad222f54264c9c49e8b0f) (br 186 (k 5 9 0x2b2c4993355550552493ca4349923c8e2509324fd4d41d2345) (k 8 15 0x4b1f48d54e662bd138194993a1e79046abd138188d54e668792356da94a64e9112240a063c93243d9261232acb6224e7fa264910eaf648e21164950932176599bc7d264f24fcac9330728483a7ead48d1444d1d999234752526549325299382c9329131e063261e2bcab15e939be99a5c4aeb26dcfc4cc1c8c8f24cace8b99122414d24cd2743cf20f31d4c91d2bd9224f1d556921fe8995ec91c4a12644c9e440992312924ca468b8d13e5095e598a795b4d25d3f2cd0799847a0e59c744889e5092aaf2b659c4e0617b5b20b3f2ce4f81)))) (br 162 (br 60 (k 7 12 0x267410f5290de4c8a0d664e1757b53d4399c74a09353ea5226db44d61e99a3b4d22e999164ca342b4a12bd8e4a8cf4fe2e49c9aa7e9ba4f172652909336ab2cc8b24ac9606176939b4ad2361e25d075ee6691) (br 54 (k 6 12 0x44caf15d4aada4692e559034dae4710ff25caf24d92349728cac426d72248a214d928ca0440d7231c870b234a555e1722c98e34a92512ba3d5893e1a55a91) (k 8 15 0x811c5665c9571d5b421eb36496243d331bd728c8fa312ba16a9a2863a2849946e04948bb2ac938de99ae4a18e91ab695d5c69b691029aab24752b511264392e25559579760b128852188b2b93e8af4684c944811c4589a55a910991c63a1f462477020c51aa88991722555f1d2343b9169a862ad488f42674b36c67c4e3a25426cd69a44c81b69620958eabc9f36ca12e56d534b1142ad23522491414a6ba2bca18ea9a4748996218ab52255))) (k 6 11 0x4145792a829b65095a690955794256d648191d2355e4cd0f293274755a509e44b9261072b17a8f41d5e6d90312b274dae44147936d5a4f97299)))))))
  · exact (br 92
(br 90
(br 129 (k 7 12 0x2b95a4c4fe56ab0daaf10e4086dad87349d474ed431572667221d4bb6cad9e4f4794853791a3c4d4819e8aba5899284af908ab2bcb22acbb224ad264db0713b569420ee1b4774793248b3d07558559326b1b48f41d5f130a183a463d8bb0fe478ee35d2c9fa0e8720f13484da48c90a27074fcb29b) (br 134 (br 54 (k 6 13 0x7f224ee359238f88947a8ccf2ec1051eaf051a272743d1ead11155a341e8e644e4e6f8a39fa429b) (br 49 (k 5 11 0x13123e8987b48cef2755c95a3f5111291d2c67b7c8fa27094842ac934acef3f) (k 7 15 0x1531265dcad1f15f131468e89b2ac932f84d91e499775b4fc532acf60f69b2763da3cbb24e461be42a8cbb0c2ab1055f4489321ca1679dc43d174ad13988a144caf678959de7e4f0a609b2eca3476b69f8a6559ec3d97c1d63b2333cee59))) (k 6 11 0xcf41c499742fc747d2ec514faaf0f6a31466d23428c8735a0e5d95f41c9910b9fa46a32443584cc84df3fa6c559224daecef17)))
(br 132
(br 77
(br 109 (br 131 (k 4 7 0x12329b29046beaa247cd48fc94234e6575bf31) (k 7 15 0x44cff14129f3b0f6431443697d398f894a731f50c6b8b9294e6274d2524ec28dbea8c95398f9438b9fe466068929a89a968be1450d134ee5290a4b692729da86206af50e8e89a2e1ec35a3c7717c6fa783f9b2488f44c8fe851cd398fc8c28a6cd75995c5218fa2e47c8fb7d39899ff31)) (k 8 15 0x1dc98a7289a528e94b2c64a1be6ab891347ef6bd30e41a3e61c8347ef661d1fc7c84918cf29a67c7d4f1bc91a9e938dcdf3b9353fc29f434d4ef232733749f1ed1c345d491923a6c852a297232471f49c41e42a5c957a4ec9d99f1f2ea90a972386d4c50c4de4664b073b5888fd348fa9f2323ecf41e965757d23e228db4d2871d2f6424e5355143269aa2aaa750cf1ed073b97a66d1940df48fa1b3b89c5c56d1d45e9656e2658a422b74323d2e4dd212c6460eaa88bf4349489a3e0f03))
(br 131
(k 7 12 0x4742ae9ac6a4a8e8af2dcb114b3baae6a9554c5f66a2ee52a0a329192948e3a92c0c2bcad2dc9525cf62b6af2dcb6242a5cd52547556bd2964c6d6264ad1dcb15d899dac2fa66a8cd5571716ebe8da5e8a1ca51922ea5c751f08f9ac84a5a2731495562ac8f28294a4d32db)
(br 137
(br 103 (k 4 5 0x21aad1224cabc23e062773512e1aab) (br 145 (k 6 8 0x774e4fe2b677878a0c35178fa8c435212f5466d9328f17a9086353e1a0e74f585196d86b28e2eaf) (br 68 (k 5 9 0x2b44a92229aac13542b6cbd40d568f26449d1f86a2ea3) (br 152 (k 5 11 0x5ea1a4692a5196e55dcc45d21a6a1b9709557b2e519949aa2ead) (br 180 (k 3 4 0x8b86d6da1b4d) (br 187 (k 4 7 0x8f9aa8e4cdb74d11717b21a6a8c869b6b7) (k 7 15 0x36d0d21aa32ac4288e869064a91a1930d232bd5190e465612b495434a3479354344349edd899b6c368f9b5564850d36d6e48455c5c3697b0d0da589065bb6c6a5ec631dd1736c8616edb15717434a34d)))))))
(br 143 (br 109 (br 145 (k 3 5 0x2762873b0dceea3) (k 6 15 0x4ed46399dd1953c8329e4ca3239a3c519265b9563585596e2dcec933fc991cd1e0eea323cb7c995d4e533bba2411e5ba25564997c5d8ee478e6519ec24ca3b98a344890d348d2eb5d2f69f31)) (k 6 13 0x65234b38a32ae9658d34519414ac74588a691f3b48d465054f1b34d27723a5c3409520ceea9a9f3b4cc9dc369a2ad9e0e74d2f4812eb4f98c844ba9a9199e48ccfa58775d95717)) (br 155 (k 6 10 0x2970d59d212432342d0323a49d239a92748e1a48e062ae2e48e42679dc434bd92a3a908b128e2e85a0683) (k 7 15 0x4845792f174ccff0af12c6b1ecdf4b9b6adc0c262959aabaa58ab2467fa774b869238196110b2ad3b318ee4ecaba98cfbda074f29abec664211291d3c0d723a7a62af24ca7a62b713157912992adb62decb926a38dba7c8d33266a1c3c6da430b24703b38bd52ca5c350321e86a076701ad4791a634f5789da6691d3d4655b6eb68f))))))
(br 108
(br 139
(k 6 12 0x13d13d40a841fe7625c8395a6e2552389a0eaf15e8726e8393d36c6f56aec1b45f19caf33c979584491a48a22cf57caf1fe264863eab1331ae3e4dc873ba4e48e26a3)
(br 153
(k 7 14 0x6f8fa174d48c15f054f60ea6a62918db2108f4aa6e83d4d3f070abcab2b53d4acac4a895c1d1f4b90e1bd1e42882a4297244ad5b91f44d560d71f44c8f51af485a56a1a4608f19cc2ab28e3e22626db)
(br 146
(k 7 14 0x43a7b35098c34eec7905a9c9c9e9054f64f2b10d4ad3d93cfd454e4578ba5353f4c53b86a7a254751f4db2124223b274ad2341d0f486ba2629fc9d0f48493a1e651a4752b47a36af448e72284bb2acaf87b6c52cdb569834eccf21c9712e8f5088f558870be454853703)
(br 160 (k 6 13 0x4f52b2b12b5eaa72755d5152d4524f3f4e491a4ea5a8a9f91947e73351764fd56578de1356d534ad9ca8adb09723d5a4744b96e7d508cf25d3f558972dcbb2993703) (br 181 (k 5 9 0x2566da7e9ca6cb7262359b6af28c5b9764993f36d5e24f2b4fcdb4a840adccf21caf509467d) (br 188 (k 5 9 0x1134d52b36d232eab0a0e9c847abc9527e91a8ca13ec8444d0723d5e509570f1215095b03) (br 62 (br 195 (k 5 10 0x1b48190a1a9f9b6af2422de1a818af6da845e8da819b6ad1b6a3) (br 202 (k 5 8 0x2628cabc5eab45755e574972054242d1348d472121a28d7b3915b03) (br 209 (k 5 9 0x4895a51af44fc4f1669e36c34579469524251b6c48d0b5095b03) (k 8 15 0x49ab495272af2569ea84a30db578b72bd4b2ec97569425194c578db569466f27a8c895a7e6dabc40a844ba2691a8e4250d579392b485191dd459c84ba86074f2065750f52d274e53f36d5e102b733c871023ba5c838d641a4d4240c6d2f4db5692136d47db272a5a8a93a7e2f656465454a891a7eaf2844ba8e422bcad28db6226a123cad81f341dc6386a7e958da2bc49c6d57caca34a8af4fd0f49c91254ad28d7a484a36d84ba848f2b607bf0bd568869b640abc40a844ba8e425851193889a3e56946bd436722b5552549ca8607b1)))) (k 4 8 0x11f44c544754d96e51c8462cafb0a732715f0f))))))))
(br 144
(br 54
(br 77 (k 7 14 0x17c75544bb0a3c7cde29a56839fe81c941fca337814eba40a0ecf238b29887f287870ff533584b8ff434fd310f74d5fc672630728e3f1711a39832aaab4d745d8d68d4752a2347b4fd316d91d2350241e064a4ff86b7c2bd2a2b90e51919154fe5d8db489195890299) (k 8 15 0x244810fa3a97a40835896871d52a23d1a2068323d07488a58d71323d074cabc41d224680fe9893c8f0747d323baec47a56838de1ac874ca5c2ed03418ee3f8df1bc5da450e1fc871dd3247c29a0d074352eb10f21f4359e4631d47b07ac8ad28c9752a3f90e1196fa66790fe7d47865067358bb2b44c530a68f23f0748883c944c60e8fc5c8f8a647a0edf4694708fa6a0e9fb6d32ab12748e6e50d332fac8ad264cc42f69a6553d2389823aca86a9f4d05d3b8d6a7cc43bcfe3e0d74f47889d3632a3))
(br 60
(br 109 (k 5 8 0x4d4348d23b3f061559764988d24d3658c1c8ba6723) (br 64 (k 6 15 0x4b83a8fe8fa6cbb28cbb171846f37c26caf21d67284a325e2e9993423d2e9187a1974b1d04ba3f174ecff37d368d11a33dbf0d) (k 7 13 0x11323a8689b415479fa460d68d1f435934318de611fd2e24c611363d0fb758381d44d4d8f63f9264b91e6f0de9aa4693c5d9e951764d9be8b88e9f52537d0345d2e45c5d8fe49a560e4ed2945e4612e41c5d9e77)))
(br 42
(k 6 12 0x57a849328c3ea5c51a0428db640aba2bd7a99142194351f52546b3a1eccf48efa11a812e84b9f4df4961a0fadb4369a142149f5054357a91)
(br 36
(k 7 15 0x4b9463d08724c4517421296391ea542f47a991d4869064753d4352a4c8ea2510312ebd3e87d4a8ea378bd20c7540c954cdd48282a468a6a7e1aa468399e3d0d6b5a0a99e342f4db99dd545ac9032f412474bd4c96291)
(br 30
(k 7 13 0x24c3f88667aacb717a9917a3b956348fa409329709547d32bb11e47c8f4ba8c1fa52ac9628289b24c32ac66223c7f2ec934ac9b17c359183b9031f23c408ee32a6d2e10258a3a2e97b052341748725cc2498ea94a860e2b294962951dd4d234810414725d41e2e1a91e928c24caf59e91)
(br 24
(k 6 12 0x244654748d24a204c2055a462e92b3d0706e348288a5e851a052932883c152a12abd1145d0e52950992234818451952a6d97b590bd4d9468108d2e8b3292d282ac5235d1052e91b45)
(br 18
(k 6 14 0x1425d1028d2f50d0991328ca54a1268ea16aba24aa12049521ccf45c48a0aaf2ac4ba657a12e48a84812ea1a61)
(br 162
(k 4 6 0x5743b9028d1431d0a1254353e91b4d)
(br 198
(k 6 12 0x4da5646da4244ba9e97a8691acf0bd3092b3e91b4d0953e8829857a46c1c409225e93f41ca7922bca5cfa23e974fd07998611f533750fa1f57a5752a4c80447c5f26e7e2f45ea459e2645ea460e0d)
(br 210
(br 174 (br 12 (k 4 8 0xa129b7d5a5550fb053245ec750d) (br 6 (k 3 5 0xbd434c2a119269) (br 70 (k 2 3 0xdb204bd) (br 134 (k 1 1 0x7d) (k 6 15 0x1f4284fb3514347c351d4a1308ce8d2b882261084fb4d1429287441d233e8b569143550c241cfb0505e9b661508d282c74c9))))) (k 5 9 0x1350953e9220be7d318ef4d10281c741234f5a4a1264c282af4254c30d))
(br 174 (br 12 (k 5 8 0xa325c00a5464872a117a648ea9910733d2982aa23294291) (br 6 (k 4 7 0x57a849928c415514d48d5e9512354291) (k 7 15 0x1f43a8ba8d20ea699f050b2168521f7028e9946f845196b2a10a325cfa4097a2e8bd254929750d0860ba968f81ade66ab89f5421f45d24aa8a6a0888abdbe89aa8551aa84c942bd0753d04f164bdac9027d328996488ba3ec2a9a9725694c1ccf8298423ca325cfa12e7d5e88a3a8a1554654a8bd4f53201))) (k 6 11 0x4a9f46508f254912eca32064a902973e9844750d4a9b64090d48b7c254750b4bd30a64aaa7a8e98148e9a4e5275e93f48db733))))))))))))
(br 156
(br 60 (k 7 14 0x1365687a2691a9ea0433dbe93a2e3d92e146589be8933c9715f4492f273b8679dc97278b220cc70d0df1ae5689889a8b3519f0d3b847b3d231ecb237d03030ad0f44d2350dad90d5751750533a68839fa46db) (br 48 (k 6 11 0x43481256298be0f6a32ae1e1dc4717cab93af45ea1adb10e4d56943489899b70314655a2e4b93240820c691fcf6a325d7a2252317db61f455af53d45c99818226268f8bebd36e6685) (br 42 (k 5 8 0x45d451328bc3c4cc0c2657a449b7330a32061a29a9aab444c35b633c82ccd275e9132c60691) (br 36 (k 5 10 0x1031645d487a06853bc349aa1adb13247d131ad5b2ad2224a9b44e0644d1f17e1e44e66bd) (br 30 (k 6 9 0x67a464b90a8110b0d1574886f2654633e1e10a9748e66bd1222aa92a459e2fa7e91c0c9894d21646db) (k 8 15 0x810ea22932bd1bf0d1b6434db40e2228cdb5082d1d48294208974d2adaa89157b5d1174ad022c8ad3b898ab475535b74509128d7a28c9945e1e4091755c5b0b240a2f0f869176d82d9222c9f4998184c8523a8912648a2caf444a46db99a142052237e1a2642c96289a4606414b11d44508a0e974168ea22dd410902148fa3a8b22e962855e90d1425ed758d51437932856d834829116d84dc157a508db0b128cfa4caf6ea26687a071717a409bc9908a3289a2c9f50a10a8113c5936e8a1911a20445568a1868288ba2c88b252657a13651c5c5e91a99428943288b8de3e8feada04bd227030891fd7b330ad235be23e66dbae91347c81c5c6f494db4cf1a40c591dcdba291740c3b9f444ca323d7a6dccd0a31))))))
(br 162 (br 60 (k 6 9 0x91495172043a893429c2174e18bccc1f52583b6c4b85b9271d4889525c8d1f50f0558399e9fa16918b86d2564b03) (br 54 (k 6 11 0x48a552722f3f0b121c6f1d45754da0a3264a152b2b24e87a044d9062c4ad23caf28e1e23d1399b6c4748d5b6d2a08922c4fa4caa221c55976438ea9536c67a0f1302a1eac52303) (br 42 (k 5 8 0x43c44cb11145948c0c8b89ab491a48a0453c5d87a668194d41d0adb) (br 36 (k 6 11 0x3a96b2c62e4cc9945d0a9512a631078b9644a91a2671d2674d2350a2c8c73511d2b52a12a2c8f45d13d167427d2828bae3695b48d42c0c3aa1e99a062674d41d0adb) (k 8 15 0x9115651af6239c31709167891988b2898136cf48a5415a914aa5e572720ea899e2b5224ae2f0f0ea49a3e8b91743d0645d373f1179f94344d2b939dca8b022b48512a7d10f504a25d5f4a12352214246a4431604b20be942914accc5f4a148a2f270943131848c3d273bcd4476d2b685d9e9695b49a16cfa469324f56d236a2162359f49a850a54b13e88a2c9025d0b128852ad235222323ea3a87922df5ac87a4e48d3c4dc5d25188315444aa963596289a447b0313626e0e1772b47d134fc6f977071ec1f45f838f6858789ea6f0726e4dcfd258193f256a7cc666db))))) (k 7 14 0x12b4351707b28e3e83936db1678fa0e47d0b5e88fa169595a2e21688a3db73310d2f63ea1a2e1564ca147312a3baecdf9593536c8183c3c3b97aa9a7e0cf8ea629549656112df4961a8bc9c83a9661d815b5532964dd664a4750d43d114dd256fa2e4c8df45c99c893741f066d925556cf03)))))))
(br 77
(br 86
(br 132
(br 137 (k 6 10 0x22c9f40d1711e3ea628fa1a4662abd2064593eb524e9ca062662ac711e4353147cbd8b83faf4ee2f53e47d314358ecf) (br 81 (k 5 9 0x2548145c8b043589b240922bd2d48f848af62ecf2467fa3eada86c7) (k 7 15 0x67a7c8b246c741c324649573545cee325164093e6797611ac8ad2a0a4499204455e840916c933cbb2f4bb4b2065da3e24f750fe5dc351f4ba622b2c947d318387f2f4913d89712ebd1ee9636a5481a2e1548b0921ea5c464190f5153f919459b414ad292a457a0fb171dd3147c9f4359e0953f9030722c81a1a45a5d92b1)))
(br 138 (br 90 (k 4 6 0x8b27a9f2064f98ec909f3d926a1116564da99) (br 94 (k 5 8 0x2848d1c4690fe639b69907d205818c8b1349054c9b4494d250532d9) (k 6 15 0xa11a434a32811b640a643b9024f98e1ad1622cae22cfe4990336cc722d3a13e8b1bdb220532c91428fa1a98ac42bd3e408ee1a46d45c812658ecf132365162c4d986a06bb))) (br 129 (k 6 14 0x11307b44e8aa898e5da745e93a5dce41931d6da8a3ca7a4a9c293a264f49936c9544d8e5db641ed4b48d073c9230ee45c1cd614245c1e26b5) (br 111 (k 5 8 0xbb36c9fa744fd7664d142bc554349f6793b3913eb5) (k 7 15 0xc72d4bb24a4ca269eaf48b27c4cb6c8b8f2a49321bd1722c4cb1e8a132c72c43586f57525264d255af43b9163caec458f2559c9922f4c713e794f44ca7a8ca5437a8d136c891b1c8b45cb12ed3a13e63c8c6383a9e50524d3e7b132519b56b27)))))
(br 94 (k 7 13 0x1690f64c90e2e9630311749481ad64e8cce42d64f5112905d67a2eaa8683d24f5d929393e9294c4838f6995aa332116a45a2e117550d28e9353d494b59088b45c3f912b581a74248cf1ac7f45a82ae86b19c7331ca34c89ad24994e62e4e48ea64895a91d28c1cd69564d222e694f6725ac738c90644a2cb50d25ac953b15) (br 85 (k 4 9 0x19e7d93a268192140d1519e2e4cb1cb1) (br 88 (br 103 (k 4 7 0x45c591dc9f434409164f89aa6a1b21) (br 90 (br 79 (k 3 5 0x9e97d151747d) (k 5 15 0x994a642711f67a3d274fe958be44a2c3bc3503)) (k 4 7 0x6da0636d034850217c7f458fa9d))) (k 7 14 0x4ec8c35c543a9025f0871e58e1dc3ba1e061d4ba0ba5f31d2640c4992481b64f631d03135321ac48d152258e751c293264b20aaaea3a096269ec5a3e8be790ea870ea5d4f8ff22435a1c9f45ad44c87d4082f9e53ecf0d651923484d96d93ec9)))))
(br 74
(br 80 (k 7 14 0x19f595257a5796e691e41f56e519075588f578976396264a7413a349f425d3adf14d6e44cb76499e0973ea2e9d3c867abc9d2dd23450871cd7a5787d5b8b22dca3648b493294af4cf10d67abcb4a32948b2b730822d2545d4934af4af09d34adc8b9172919e59488838f6b72accf3cc8467843d9e99c4c67a0c8f41c9757992d9) (br 132 (k 7 14 0xbb2c4c927cbd31c41cc74b8b6519760ea9741c40adcbb3c883a5ca3249193084b94649b2479369a4475452e85d448e2368891be55902bb31cf229a8ed05690a88120eb717a55a2e2f69a4c46d86a8b411e8971b4ca910c22094634902488615b96236b842b69da1713919761ad4b10649aecb78388f4b8daaf) (k 8 15 0x1120721e8678e471a0a0b29252a48bb56529829a43593a5d8879bd9e79a2a442dcc931d274fd3aff04ed156e5eb842ac436d2828ca695055911d4ee0699a1e23ebb33e4e7911f4164e894884e891564c246a0a89514cf1b49970d444d63e85a2687a4e282228c23d05479194691bccf20693b4a4482ac8ad2388d2bd48889b3d072ec23d7a63ccc47977275790749d4b4fc1949ea34c2348e25056948af5c2d9)))
(br 71
(br 86
(br 87
(k 7 13 0x1d62651c247936418c7541502b52dc266620ea40ad66b52d2b8a90b52d2b919270f30f42d053db1c8498e3c86d41cc78996f0310b6c922229022167b48d314558e48d0f37d1564b6c1ad3236a121fd2270902bd)
(br 112 (k 5 9 0x829469f10989836a3ab4a0f135ac0d0d22651a7abd) (br 127 (k 5 8 0x2269ea0b0d0996c8da488912648984af48a9b62dc8134b2428d0586922b5) (br 132 (br 47 (k 5 8 0xc74ec812ac8b27c5e9164f98e64c4c6392e818c65e9226b) (br 52 (k 4 7 0x9706d898d924546bd2dd0310b9386b42e26c7) (k 6 15 0x9131c9f18e2e87a309b26493227cc7264c93c8bd31d231317b4b0811e4916397a64a8c5e9ac4092242c6b1ed8e81835a457a411222446b5b889b2214ad251a457a55))) (br 137 (br 52 (k 4 8 0x1027d33c994ccbd37cc9) (k 7 15 0xc73646d33c40cc744ad4458da6793e639e42d5128c8da812643690251af4a29b2c906120527435035b93148c8963946678cf264d95ea444887d9a840d6e9186899a06916d9464f8892d47926421932916390d27d9e648991f5155e8b420491638812649167881102915b99207d48932d95e9044899e0fe891e430a4e41e06915b8bea44a15e9544f89167881a2adb27d6e5e9925f)) (k 6 9 0xbe9d96e5acccdf089638d651c3c25e3e544b591a2a2649181c748284cb1ccf2dcbd18e5ea1b0528d2327))))))
(br 85 (k 2 3 0x45af4cf) (k 7 15 0x2448b2649d061244773d8708be7b1ddb2959161169c9747905d3b87b4f89f8890287045c0cba2693ee16789f102873fd2651ad424516929324e8449cc5f2441ac1b449323ca1d6a51b1cc9122256858d7135a8db998d29283dad4617f83d8f235ad5c2b707b2dc9921d6a2d5026489d21416465464c2244a6b76d895c8c35c558eaf)))
(br 68
(br 86 (br 112 (k 5 10 0x81a7e93a9689946d9041a0e8fd048fc656226a8cadccf899470916e9d) (br 127 (k 6 10 0x13b36c5b9265d9b65e93f3718e40a6a4f97a829336dc7c22cc7116bd5b8915185f2753f1304bc54914257b07) (k 8 15 0x125414519b30f37c50a1a92a0b392d427d6e27d8e146c70fe63af62a36881adcc94e8b7116ab28d6a2dccf28db206187a662728b4cdbe81adccf07f87a66a5a06ab28d2213a33922b7324cf31c8328cd3130ee5a84e4b5244eeb733ca327c37d5740d335b99e4593e5f1a48389cec58a0a518c71dcb128d052f63e0f64e92245adc63922a30918799e27aac9f1164f97c6989c9c2456240e96518b50c71b6b24f9e48cac4a38f8b72d4c72648b28c55a44519165b9ae262f513838b116e67c4ca34190710748ac44591a4fc4cbe14719234d309))) (br 112 (k 5 11 0x28c1ecf227481358819024f9f4df89946b733c0fb69094191250d63ac4bd) (br 127 (k 4 8 0x47cdf4949f31c8a93abd21a5eac489a0eb5) (br 137 (k 6 15 0x2ea4448a142eb649d454a309d1b64b19c7527cfa6f8d24349d36522b713234b3cc923e3f93e6793a0fa618aaf41f487454f21f50d42ac41cd031ec915b91610e45c3546b5) (k 4 7 0x1572b05d49d6e679275e8932dc874ed6a91)))))
(br 65
(br 86 (br 132 (k 6 13 0x43c8b42d0719e8f897a1a0eb113b8ba66ada161933b42e3e4c55b25e86a31226483b8da27a2abd325464c8af2c4bd3853e4588b5b8a327c9922d8f13) (br 138 (k 5 8 0x1e499276998b728e3e83bfc19d8e22d6e31d4634c4c41cf2102a12349d89a0a44d46af) (br 78 (k 4 5 0x1ed3f25c7f95ebb15e899fec9) (k 7 15 0xff2bc7933ca311731cdfa2c3c6397b33227031fe284a325d5e2568fa2631c43999332493331266639eccf25c9892e67b7c58a7e4b9b70348ce41ec9751a2622e85a3ea31312dc995e98e45c4cdb9c8af474e1a88c722c9f36e8a1e4db9f9072bcff44ce18793d44e06d9)))) (br 94 (k 6 11 0x2624ba0eff08736d2e4596e05e7f984cf518b2910534ac77525228cd44154737f90e4ac3490eb4984fa41c3d1663a70c549d) (k 6 15 0x13f2269f204928ee0be2192e3d9e53e4094635931475256dadc1b28127d5ec922c5ba32096af959b645b1c57a061464395ecf4cc974c672324991e62a3fe422493ab1)))
(br 62
(br 86
(br 131 (k 6 9 0x45509578973b9171715e15e6b64a7a24b0958895abe27030c2369412352208d22d03a59ad136caf44fcdf4563a7fa26db) (br 137 (br 47 (k 5 13 0x3c9031e4db48abca11dc7f274c707f1ed22235428a93aab11a9f14f3fc7f6393e8b) (br 53 (k 5 9 0x1b50d36cbd1223f91a4ea8c1b477489154e8fec713a4caac1fd8e8b156508f6b7) (k 7 15 0x13f1f0f6368b65595c518c62d9fc6390c4c9225e98ecf16a2bc9f9186ca2c8d204998a8571fcb5364da27c86244d93d89f2ad9e5309f1bcf6368ee218ae2ac91678b722d624e85c2ac9f2648f8ae778a89f2be4627cda27ca321855a7caf2459e230fe5587b1e467579464f9322ad3a2f11640909204b13253e27d320993f85f151467b1b44333cee3b))) (br 143 (br 47 (k 4 9 0xc727c5596e409424993eb116a3c92270c14db) (br 41 (k 5 10 0x972dca3156244a15196282af44152e3d8fe4cb1c8127cdb) (k 7 15 0x2ed672c4558b65aae6a3414db24e87a2a9c88a9dc5193d7a9aa56156912747f2dc28eba5ba869763855c251d3862e24db66b09f3cace5185133d62829b623058a0a519de1a2ad8e4157a4f9153fdb62f049d8f5b18f452ad223f8a33253a4c89d5d96e4993e3fdb647))) (k 6 11 0x9f33c8ba067fd2c70922b121a7f9c33d17a5898ea336c0d6a5ce499366629d8791ac1bcdf35d2cdb4163a1029127497284935784ece4b5365c32b))))
(br 131 (k 5 15 0x898fe1fd03475316d89d36502b72d4bd33c8722c36d6e5eaac5e992970359ed02af) (br 137 (br 103 (k 5 11 0x3cad4c713e40abc63a8c3091a01cb1c49298ef392650a48aacbd) (br 61 (k 5 12 0x1b6818674093eb721c8b28c5aabcab0d23a9328caf4c9) (k 7 15 0x912d4d91b33d12264a7a2f9ac5a9b32b16a6c9dc6c8d44f946430be275032348127d6e1e5622049f578615e9395fcd91e4df5a85e9468b2ac409166b0c855b1c9cad414cfe3a8c2bd0c73fa3e771a8c727caf21c5442d464591f4f95e35893adcaf27cbe31caf27c8723))) (k 7 12 0x49c638ab8ba071509f28c8c6d97c5597a4c9927b16a6490ccf1269192224c8616e5148cd613e49ad470ac4af2f59e4b85b9565e9b71d21e5a9b2e124421c97639026d9161a57a2f6326b2fcac5b99e5a97a246b1122bd2d5fe52cbd17a8ca8cdb8e94b13a5aac5c31f))))
(br 59
(br 86 (k 7 15 0x37c31c9322db63596251c3d0312ea59624ae0a51c9c4c9261274b4889724c810cf8fa456247c812454640cbd58e0e162912fc241b62591640d273da0eb71095e9bea333d224fc4c132c72d4932dc5f4d45196ebd27cdb8f86928c9f89848af60eff13a8388fa0f091233927562116b733c9f8990d82889af546e1) (k 7 15 0xc724ca3324ab2f455c547b12341c53234615b9564f84cb3ca327cab438ab28cb734c4c18e4fad50e3494621d7a648615bc741630328c9f5a92e2d4991fc28a2c9728d8e31c852649d5586f8a70327d0d4956e46883a2d250922cad57ae10c741d6a6490d27cc75b834a2c5f21c55274b55ebfc4593e1e5255b99e49467a2d8e22c6b13e49a0e871e56a91))
(br 131
(k 7 14 0x2d4bb45509244d6af0a59ad13578b52c5131152213d35abcbb2dd022f848a2a4c96a649acb1bc89b9ad132c53da1c0c899c23896240932176559acb1415222448ebd12217c8e7fa2c2dd22db0ff1fe9d4b9c248522679264842f923035a992122bd40cdb5b92545c9903ca166c9ad6a6f93223a055ea1)
(br 137
(br 86
(br 47 (k 6 15 0x3d8bd4246d98902338bd36c6d35abc45c6340d2240d6e7f1b65ea8481a742bc4b48942c719e36a2a2f4f65093aab1023d93a9f0ff6393e8b) (br 29 (k 4 10 0x4f8fe0f23fa649d28cd6af13eff22c5b93ee1) (br 23 (k 5 12 0x1acb533d224e8bd4c9ec2657a369fcc71c2ab28c9f) (br 112 (k 3 5 0x4593ab733c9f) (br 52 (k 5 10 0x288da912748d1224e8ea46a8c7f102509464e9927b2dcab) (k 6 15 0x3fb1ccf1bc22d8e5ea8c3dadc3d91a339424f94628d221427b3f8791029d049d9e98c5d03408da639b65ea44818da9597a6da64d6af15e3f8b53d96e1b47b4593eff))))))
(br 47 (k 7 12 0xb1324c72f4428f34d1571518e55b3c5b9be5793e918b545caf2acdf67cac67a4615645c552317a858f657956cf29d3c27cd9324bd2dc46abcab29cf4578f65897a2f62e17a7b12d2b5a9be2f485325166519e8e97b19) (br 35 (k 5 10 0xbd0ba5e94c6c90b3d1165584e21cd621c545796f23057a05464397a4f95648b3c5b9927b) (br 29 (k 5 9 0x2142bca73d4ac6f86bbfaeb1513b36d3e5190c2bc535a9565e9ec4f96f2315e258d2cf) (br 17 (k 5 11 0xd94ad3d16e57956358871548c16a4cb1ca32f50e4f8af27d0246922cf) (k 8 15 0x435455348d47448af42295eb19c33d1be4fcac45a564f8b55196e578c72dd5621c8d22cd61cc551ac692bc4e063439ad3b4ac9f21c5445cbd31d464f9172314614f4894d6e57840abc9121c4f9224391627d5e535a88727c8b28d927b0815785a9328718c14d6a4b28d8e10e2e8967b4f89927c8d558995e8d213251a2ec727cab70922cf13136443684b12989fbbad24e5452769a2acbd8a89f2ad9e07b2c44329c545e9624ed344fb3d23a78b72bc7313128a462f4f66794e7a2f52333e3217))))))
(k 7 14 0x21d9ec70ce2987e87a2c21c4b2445f5a99258a4c972dc214cf1e45f2458e33d026da464babc6d97a639024592613a8110231a443a97a9724d5e1be9893a8124cbd2ecb72348b2adc2ad17a4c96a17a6fb6c5a9ad222c5c231d3943c26446a457a3698f0903d92ec743523270639e48145cbd28b0515649a76db4897c4096e12e3fa458e6d9262f505126db2fbfc0fe55d2d7a4093e82b855b1f)))))))))))
  · exact (br 130
(br 86
(br 150
(br 92 (k 6 9 0x11127487a4e8f857b3cada265647c9b28e7e13b4332d1186aa416a9996c4d94e1942d528110b3da9a4cd135352ed1) (br 156 (k 4 6 0x4c8d29f1326fa4a5aacc9fa56a99fea9) (k 8 15 0x20443562689026d0da61166b52443689149566409a24f84461ac32ecc21beb330d3a429a41225aace92217492161b890da1b50f24aa223e9fa4e88acc939fe89a3e24c34938932bb481b51161c34c22d30d11688a6692acd222230d4284449d36acca8ad2248c24453b0dc4a24a49a221689d24b31672b4fd3a0df40a9b1f43d1123ea6282b4e74ab9134fd3b49d1fa190ba4d6c619a259aae694461a43d4b4eca6cad33286bfa9b1f42c8fd268a4c49aa934523f711a5fea9216c493344cff43e92266859feb3624a99f8b3535312a589226562a5a299)))
(br 156
(br 84 (k 6 12 0x81599452e6622febcacec6d14b953e6b1728a47aa643e0e21a7e679672b0b38b91e95a6a9fc9c7fa5713) (br 66 (k 3 5 0x31a9aa048b0d29f) (k 6 15 0x13f0e24c9164ec5c5aa7c1ac390a4bb408bb26d324ad27615351174455b408fa8c8d23d962bb0579ff33a4b0b3d4eacc4e8b54f916610999be89a0493cd54959849dbd4cd669fa0e811962e91)))
(br 90 (k 6 13 0x4c40914ae865dd162e89ccc15eb399a2e95a644cc3c8ba572710742d2ba294544e4e20f458791e47d2737d1343dfea911710b45e0f3344527a2ad2b9) (br 162 (br 135 (k 6 13 0x41c6d33d522e4b75650b2b4ec4ae0e3d94137d9e9fcd4a6a57334442ed3fa19be65a7699c5d27127176678db2b2933342d5331) (br 147 (k 6 11 0x34469125594649892e9f840acc971665ca573f3a87b2cd7667aa4ac89330ccf2ed526d0479a51956499598994b8a1accb7444b94ae7e9d22e95a223463245f32ac9173453224d5291) (br 153 (br 84 (k 5 12 0x20e4fc12aa6ced262257e864d53fa6c7c98a7e286838ea51a048d59c5d2b42c8fa171d) (k 6 15 0xbb08eb7c97599865da443d5e42cdbe4b8b35dc64c09229928625685aced64d52b8394341d22a692427d113fd0b474b5a2252e87174ad3a6d2e4b5a22a18d2bcab24ad172557285)) (k 5 10 0x24d524ed5328ea9599625bc7d3d0a6d0e3254cd531)))) (k 7 14 0x1354c52523e92a630f02cd3b174fcd1b4888a76b2bc9332715622e9adf493d4d3b3313a850b72763e85a0e7f9175f442c3455c8f98d44a8c74369463fdbeabcf4abcd451ea29ac449aa23810b2c35714fe629add64e274a6a7ab93fc8b927a9d46663fcb79ff3127e93a3f0d4444ed2416f0d5f51195a7699d3449e1aa991f516061ea9)))))
(br 90
(br 104
(k 6 9 0x37c8791f999ec4291e4b6226d17325146478a76fa4ab31be8ba3e2275d9aa4a8ec1c8ea7ab08923890a8891d4455315)
(br 107
(k 5 7 0x3fe7e9f4550722242e4a3fd468aa0eb31464f62292a0e4462b17)
(br 92 (br 131 (k 4 8 0x4ad1f5489d5992a2564b332bab68a94693b0f) (k 6 15 0x2543dc44939fe8f8256a998e85b3d2a59a63274b64a87a3c57423e72a1892590ba8ea05664aa6442d1345d66a3)) (br 77 (k 4 7 0xdf2ac9d11f3fd136f86cc1d3937e2a44e5ab3) (br 74 (k 5 7 0x169524d92a45849983879524a9265be15699b664ab3) (br 71 (k 5 9 0x11541c1a8faa915393a3e56cab89a1614793a3f1150c93a732595821cab2be5689c560eb3) (br 89 (br 131 (k 5 11 0x1751d1b4e22c89b451bf5319eab1851b4e2268fa55a74b5956ff) (k 7 15 0x1131dc4ccf6338fa45d139ec444f62343133251321cd2744cff3bb7c8b8ee45c7756c7d4ea16899fea31be27a779ca4a44cff519336109f245be33932518bc9293593a66638992edfe8594c4f622298ce2668629ca9274408ee996f9042991133893a3f11a1a4b2b)) (k 5 8 0x2ac9d0fa88a152513a55adc5b9be9f07183a4a5193b1716e3e8b2a9))))))))
(br 74
(k 7 14 0x4ad3f4cc26a9fa931f99a561631555d51898b935e1f4d16216eb94e887add4510b2754885276a24793249d356cd0c2747526566679864cc4ae2aa8a8a8eadda2225692a485274915894d214a6d14995c82154d5c9ff336c8a6a926ca2b2b173354c61f070b4c549d132a95999e2a47fa26b768986df17235cc310ab99394e999226896325)
(br 78
(br 92 (k 6 10 0x10723c3da76b732c4c94665ad283c5c41cada25532b111969466585b8be7732e1f0d03ead72d07b3e92f3329d6e41cb7588c0a5b5d4cacc25d176593251a229f899add1126566c7) (br 108 (k 6 14 0x26689a250703d9473323e225b895abcb74fd1f8385191e4c957112de4e1334ae2e93a273d9cacc88a72c730c9b16e83986d7) (br 84 (k 7 15 0x838daa1a1a770e64193d194f627c8322cab31cb78a8b74ba0e7d22a8392ea711f45cdcad6445027d65a246584ea298e57a3c47d434347d2259647a6c1325d1cc83204791b67a37eaa5361a11724da44c9b42dccb3b85e2ae0e95ccc9c936c73e94d26511095d167b390e8cb256b9d0c36b0adf26d070fb391491706324a22658ab2eccc6591e5b1b512b3) (k 6 10 0x4e58e9ac551741d0d132265394ad07268492dc992089cd250d38acc37ca359a1a9b1664c9868ba1ad7))))
(br 62 (br 108 (k 3 7 0x42ae4912649b35cb3) (br 92 (k 5 9 0x222a91765399e2a672850519765399ea9112589522f92ed1428c32d) (k 7 15 0x1394644547b4f9162b94ea91fe86a248f26cd704ad96ab1bc8116658976ff25a87c3428d668f29d528d0a9469ae911fe2cc732ac8f29d5222ecb2249b35d0a990b31d4c32c4ff54896a1ab124429aff4356e63aa50ad1))) (br 58 (k 6 11 0x10d136a919e44a0e4b672b9172d90da86b44292ff59a2e86883acd0d2246529d526c84760e65aa4b35c8a4c4485245a28d) (br 54 (k 6 10 0x244854542665a3c8b345e2a4652d2648935d0ab111145d664c91e2ccc32c499688a32ec519768333c8923c9b42aa4d9) (br 50 (k 6 13 0x2144350ab111541c976588d4491e1394468ad49168d23d0d538cf31d36a936432d524c89914ea923b170891ec9796b450ab9) (k 8 15 0x658b2a92da63ae45b5722e4a91eb440b5a2350b9535a3250772065a126a694ecb5484bcb50f112a968893ae5b24892532d630d1334b5724c92238c749c9228ba1a428bb0b2b320c7fa1a8923c47a1aa7548619624caa44cd252a5274b56691215a249d2b4353911e2630f83aa44ccb5720a93d91e86ae5b28d0b7235a2132915988689917d0768a15721a286a149c93267cb451a568ba1a4291291589342d2d11724d1a325968b9344d92461a8e8539123fc895995e61aa432c8f54a1a9294e59932b90a4a4ab37f9126b94e5cac448b451a55122428539a228d12b30ee4494ebb30c5599e2248f5b98e3fcc768a1552152a72cdb221ecb23c87c1d390d165a732d36499083a4b5d9c83bcb61a2658e23e8ea2e9fa5b6d1135543552132891ed0768a15725d)))))))))
(br 94
(br 101
(br 138
(br 81 (k 6 13 0x13351c2f10c4d15c84952611ac459714669e48e4a1fc6b41d2784bfcad8d63f8ae43d070d11a4b90eab11a509528f1195e5594e4c92151629a83b253968a2e9d) (k 8 15 0x21a83a2e95da57b312aca128cb1c37ccc7f12745c23d12bc9929cd2c8bd653a434ff59883d2d234cd4247cff559ac276a5a7c8d26ca97f826cfe3b9b49f234a9215560713e9063fa7ca113950a2d8e868ac8929c9528b3453ab111e3fd4d4e51741d2bb48b624695d6c6b15d8e41d2b3f88b8fe4fa745726a95a3aab99a1c9983ed3d4113b3318f099a97d28ec7274ff2128cd347fc1c54af28ca1361ae844a7464bfda25f56195a1b13))
(br 146 (k 6 12 0x624f6a24f4c224b522e54bcc9922c63248cb48fa4e8794b96859a8c96a1cc29ece483a169390749e9624683d4c3520e77655275881ae469cbfd2725cb341d4649d4d41e7b09) (br 154 (k 7 14 0x52493aa2544d18b95145cb187a74589132c61ea9091274a927ede44e9eafa3e938a387ce4435195890e4ad1f21ece23e68a674d1a2a7c8c99ace2629e99a4f1315b1da5cb45d8fe48cb35350758883ac72248d3341d0f45ece49e964cc5711e4fa0f5b12e7f518428ea588d76f20e572767f4ce270915b41c899fe8cd36123453b3d) (br 66 (k 6 12 0x12751c6f3fd2358821c8c3261e91a128c9b49751893c25334ac99c7e961934d3fc7fa7264cc435c8236a572389cb449d075190943a271d) (br 170 (k 6 12 0x4cd3f5d67a4a489476c35d43489a3a86d450f1162288fdd561535a22c4a354cb499a5b3913353d5d0d4453465a49e3a91) (br 58 (br 134 (k 5 10 0x4b49e8a1c24912754994a7e8788fabea9a869e9434f5ff0942e5b75) (k 7 15 0x49d8524e89a0e8ba668cc24849b49d15248a7e369234a53314991bfc84a670b47d0f15d53e4659c4eea113ba8e2d712e7f4676a094ae32356e929fdd74a2b4a92449dca885a335d53c54d495c6eb09c2cb428eea5d50e9ea271d)) (k 3 6 0x29a83c25514e4a9)))))))
(br 131
(br 142
(k 5 7 0x252b55a4a9364649526cc544f51e1674b48e6e10e59d2d03559035765309)
(br 138
(br 107 (k 5 9 0x9a84aa26b799a3e9d13553666a3a26ab13d2c54b99a26ff21e8f) (br 104 (k 5 10 0xa0a6a9ba5455aa6a313ab140c4e66a8fa4b4b23253672a0a6f1324a9aa2f2b) (br 77 (k 5 8 0x1bc95a3d1f2bca9bfc175251c4da5493a3fc9d2a56aa1) (k 7 15 0xff25cab0d28ca743585a96f3547d2b4e8a34acc32ce6e1169a9026d274a9558a32ccb72adfea1045bfc36aad42549f48315e2856e588ce3890a892568f94b21cab1ed2b50a3c8f9fe5591e4e881274b54954295))))
(br 146 (k 7 11 0x1332669ed753f52c958a352cb11ae859994b308b152d6a9ece48789ac8eba157aed4cb19b858ab3534d4a9d9e729e87f99155a7b354dcb7a735359e662ad534cd1f2a73748e970913943d7242d2b43d1ed9) (br 154 (br 132 (k 6 10 0x12954cabd0d3914f59d7d94ccd0f15694a6e5f67253e67130a32c6b61ecff17845a84d73f8ff2a739358ff5ae67230ff54e469bd2c9ba6717) (br 156 (k 6 13 0x95ab687095c3e265d2264f0ff89b766b113a78fe579fe55829a8647aa6ab87a8c2d46799ac4bd956addd4276675915ea7a2e95d2c4ae26a5ab303) (k 6 15 0x54dbd4703da7ae29745089aa36c561534854eccd4b4fc45a2e378c25b90b030c9574852a666aba969f864dd61eb5))) (k 6 15 0xb54e646959392a6522a4b58ba330325295a173f2aa32a726c82f9167fb652a2cc952856b3302a7755753645ab6d2b0a7525459ad65299a3309)))))
(br 91
(k 8 15 0x26ea79fe91a3c4553a50956d71b2b320d2b1094351d488aa4250a1666f22d3a275192cca18a84264a7f2756a952129f96a47d234ae2a93847c8c4353fa1a4b274ae7a6b12e59a62918762593331cb53592d9d96b454bdc249d1154266a456baa4a573315284a1a8ac3c50916c7109bf8ee2b4d13090ab2aaa4aa469a05e2293a972cd234c43fc652166b4d2f681a573d256599a3159c8655252b254b543442acaaa96b2d16a96a671dabc4c2747f3fca79fe87ae6261063da866e0d7134dda224f3f0fc4ea7d130c24893a45bfd66a3)
(br 86
(br 146
(k 7 14 0x85cb49ba170949d3307d48a12508da468368f66b15d0a1068526c36accc22726ccdcfe21a5c91ed908d8498447a14186126d3aa8c49e133d0918c89748c48ace121664ba469121672b10aca7b2711f0f6c83d9948d3261295)
(br 156
(k 6 13 0x44cb114658a268514658967a52ea58a27951312cd1951963650adb0b1348cb1b18c7c4d592c579178b12da7e204611d4d959cd489962091308ca5490b132c54b5666a216cb4d0899d4bb549b33d)
(br 171
(k 6 13 0x12e752448510d42d346ca6ab292d5943aaa264942b2c753d22e99cd686a313d9a97442922b113551d3311f4d84917535b295)
(br 176
(k 6 14 0x1624d5852cebaacb4342919328eb2d29ad91235362651aa4095648cb2956551baa8228e5aae8958e8959e8954f69b09)
(br 181 (k 6 11 0x519b2549d452e5acaa3a8527a952b69fa633522658a1a21f6f232ab4dcb94366a22658a7b09544a932aca2468ca3b093652b4d) (br 186 (br 166 (br 74 (k 2 3 0x64c24d9) (k 6 15 0x50a5a648fa0a913095741a9844265a915441a82a5daa4d923e9990b4350f51ab22533548cff32451505512a51d4362658a1426a86c26262e9629eacaa895265)) (k 6 14 0x1655745ecd92453343e273522648c742b698c4e6a5d5644355b2ae5a4b4aa45e3a3fd3f4cd1743e6aa31093aa6b3d0ca2a90a48a1a4267ab10c984917435b295)) (br 74 (k 5 9 0x91a4e43d332534d9aa3a9eb0b0910945e6aa6a1ad9) (br 154 (br 191 (k 5 9 0x14d28687904a697443e2767287592a27fa7e8ba1e93a8d3d14d43e1293abab1) (k 7 15 0x25a84aa247c4c12f2d2f7094cd0f0ba91899b34309150cd943d3389d9c899b2a1abaa8d647fa2e9fa668784dc7f89a472d10989a1a91d2d513653f4cd0fa6a8c0da8ca674d849b2a8cf415686ae90a50d22b1)) (k 5 10 0x54cb4d90a1c4c50e264f104988611fecaa39692d5896544e3a851b275)))))))))
(br 81
(br 146
(k 6 12 0x1064a89150cdc4896a48d0b1fd0f68a3c284a1ca4c791a769ba2e7fa6c0ef3b26c8b464b3c2dfe4261a4253f9490b22c9b2164db651eb313723c9b1d4b32c65a23c95215b2b9)
(br 166 (k 5 10 0xaacb4ff4fd3343c44d234650f9aa7ab29354fc9b3462a1a32d4550b39) (br 171 (k 5 11 0x8f53e5b233fd17276a5c9d0f4fd3313daa93d5a90a52e6b39) (br 176 (k 6 12 0x48c9710d93a2684a668b9feb34fc9b22a91a6e41955344b50ff898a68ccd47fc548493a6ccf566216b347889a2eb34dce445db254aa29fa4e44d2342e5a9ea3ab9) (br 156 (k 6 10 0x832bcd121229a32689135aacc509364384d9a313ada469f8d114c9b5cd1959cd491a7e599526ca120a6b35acf49b93756d364d53d13a9bb46263fd1345d6715) (br 66 (k 4 5 0x7d45d3313f48e5a48e1ad1) (br 56 (k 3 4 0x3650d43d2d) (br 196 (k 4 9 0x45d1dbaacca11748ea5b552d484a1a95) (k 5 15 0x4250f43425254cf54f2e4d14764e6ca7e999712acd196a1e4d49b166b51365c9d49375)))))))))
(k 6 10 0x11543d274acd942c858d72e4d74b127849235a9b33d12b47d0f2e5b249d0f48a5452d564f95e2447d588691564fb64c94a84aa7c4f91646ac443a5da222f4b1ae954d8a5a6c952c57285))))))
(br 90
(br 138
(br 111 (k 7 11 0x15910a88da40f44daea7a990814e8b29e93f3922627b61496b212a612071258511b48a317157495c4cf5134c8a34b5131fea3cf672b3226496b214892c4961446d22c5134f6724ad034d592a70e242a224f5136493d27a889e6d21629d4b53d44e72d1) (br 136 (br 81 (k 5 8 0x54cfc9ecd48e93791a1e93b449f20e2bc9f33d6622d4e4d9af17) (k 7 15 0xa914ec911ed91429920e9582e9c4c92a54e4785790eb34d853aa5a24e5434b2ba4e8b326c8f23aa129caea3a350a957662b2ac268a6a9c9f46549696791525793e4e8812dd4e2467facd1e1924ea7254acd366b85be24a2ce5a211e5baa4a89e5422ba4d104a14ccf49286a1b4fa2d61f8ce3dacc8f26cd716ea79e8814e4994e89b29cd7266bb59)) (br 131 (k 8 15 0x13947d3744c4c69658a269ecac9ecfc9e9452ad3798c0c116a5ccd0327b2b409033984954259cf48d2975d9b8c92653b170a38b86728c7723c4b21d662cd3613aaeb0747688649c4a32c446aba4ea7b4753d4c8b9174deba4967a265394ed0422e59a7f3740d414c6964fd37161a5c5e7a4c48bacc59d2ca13465653c9d13db0a6f2b346271d1a24d94254d6689bfcbe8a58d651a279dbc840e74b20bab696d3ea3a58aa73223a9ee7612d885d249921ae3acf47d4759914189de6c208f3fd0e59d2c58a96b6a767335) (k 7 13 0x4fcfc4ec5cd11a244d3ea983b1ad734de2e599ff331a24f4d14ec9b8b93eaf0d1ae8fa9691a21e91cacc72ba96b451e1537facd0f156d145d47250a33692a4267a1ac7921ca30739591f1acd94d92326d173fe7a955988987fa2f3d0b28dc28790ba3c9cc875488995f233fd174b5024eacc11b852272d599529b9ca646893d4b47d23c54a6ad72269eb4672b7))))
(br 142
(br 137 (br 153 (k 3 5 0x889466facd31) (k 7 15 0x2af756055d2964f5414c529b49494a5314aeaec08812e5314adb245d4952d4f50d314d6bb0715d83a644d6ba2bb35baad31120e218f6b72ba559ae819574de224c56f2d16610c6b29c9ac1d31172328e694b3e06df)) (br 158 (k 7 14 0xb3a5c1d3758d2b42c4fd724c85598e4aaa499c48a92968f2dcdf3465220e5ba23494a68a2929d204ab2e4a4d15b25d5890955cd5ca4d84a2929baad6abac2ad1beb731ed30327e518b34ad6916694a6f3f6f93f514a8e24c93664a5ba472722ead8b393a473322e52c28b6b68686254a9a3c0c9bab7494d60e5ba4b09) (br 165 (br 131 (k 5 13 0x2e56f4dc5cac226a98ae58932561bab024c5614aed303364a3a6b452925fccf9aa3e91a4b09) (br 111 (k 5 11 0x26e9497c51cbb93a6627f2795a3e81acc49d03599ec42d1e8f94e4acad59b3c4ee0685a6731) (br 146 (k 4 7 0x256aeab64de7f2742531) (k 6 15 0x4fd274cd1727e95a6e85a3e2ccd193935998f251c448191e518679ad234c686c9896d97122866bbf8ba49d1f4c523ba891d0ed633d6948ec251527425334a84ad0eaead)))) (k 6 10 0x4948f265090be19c0c8ba4e85a06df26291adc2828ba7f291933548e0650d2384c1c276b32873f33e4e24e84d0d3f4949fdd64653e164260ea3))))
(br 150
(br 88
(k 4 5 0x24a51a9c9b16e6fa4ad1)
(br 81
(k 7 13 0xa29aeff5fd6f33cdf08f919569ba66898b385a1f49166a59711fcd791a4e15a9cace1687cfc2ce26999fe44cb791a1f35092c2d135989aa16cf2cd1e445136ba7c4da161ae4dc4d0b3d888a4b0b4253344d660c24eacc9ea6ca753cd744e46d1)
(br 137
(br 91 (k 3 4 0x48cd129d31) (br 111 (k 5 15 0x4091a438c63daa51e4cb3d3119e9f26c818fea7344a59369da569b9394a53b5044dcd6b6b3) (k 6 11 0x156819feb335c4d4d1ba9034c859cd53148e924d4b334412284ace6a68aac4a53b67a6303a1aaead16698a462baa5d7d2b49d37818b312253b3e6a2cd8e0deb348da311)))
(br 67 (br 111 (k 3 4 0x85a9c9b21ed1) (k 7 15 0x12743c2cca75770a2aec2266b3958b31eda242d2b4ccb1a669fadf2318eff9e98926529364478d73dad2949b24cd9f2223c4cd4348d039eac268acc81a9c9bc19230c79eb2eb09a367ba891cf4654acd129c91ad69b3fe97111661b54b9589b639a325)) (br 158 (br 132 (k 2 2 0x494b7) (br 133 (k 5 13 0xff2e41ad669591e689ae53c449cab46bd5c1668f8893c1f58e68c946894edf) (br 147 (k 0 0 0x0) (k 6 15 0x27ed4a62b96253922214e6bc442a4d12cc7b88ab6ce1ecad9f96ea1a9f230a1c8d3788ca463bfd25)))) (k 5 10 0x135345331be2b4d192c7d0942c2cccf62d454c62251d1153e4684c0cc7))))))
(br 158
(k 7 14 0x53e2629eaec4e0e9f85cc1d3f31e2e3254991ccc94ab214283a6289ca54915aa4c5eea445176ca47030ada67136fc9c41cb794a2e93c2483a5648d2b42c91a6a45c1e666c8ff48d0b4ccd19c895acccf1663b9ae9fc5e4e42ccf41e1325)
(br 162
(k 7 12 0x4ad0f47c6f96e83ac259e7220e68d2e235d23e878518f25cc5d2947e0e23f07196229d22e948df8fa4e84859a671742527a5887a1295ac883a7e99c5cff4c50f4452751ab487a121a2a30ba9552cb13264ad9f59ae90922ea30e66fa4e84a5485a2e95d2c68ac45999f5946868a8d591742e891be91a84a555b25)
(br 170
(k 6 10 0x43d278b98f5d129aeae36d22e8d2ba1935dd0b7ad122ebea4a59e7298844d4b94975394c6ba034502b35196e684b152d8583ce483c453b35)
(br 174
(br 164 (k 0 0 0x0) (br 146 (k 6 13 0x45c12a459a3754ad6752e0f333648ba0f39296ac8d14ae168bc9c14e4db448b4ac5ca529cc5c4d962c7918d729d2b9f8a1cd48b56d3342c94a171731e6212a58cad9e302d14ae0f0f) (br 156 (k 6 10 0x674d92daaf8a159e0e41f425d10f445275192333d074ce26588b7ac9f488a2e24695c1c59cce265893448c4141d3389ab2ad) (br 136 (k 5 9 0x4c51781a6623e4f4b59ca3aa24c5b2548d92a64f1315b29) (k 6 15 0x8994647c3d031298991393a669f889b3c7b5de1edf07b87a26b7167919be949298b8214ad5cccdc91640812757333544ba429e4a7aa3794a6265e4ad2a4c94ad17a59615d5792c2593252981a7f07)))))
(br 154 (br 86 (br 74 (k 6 14 0x505714c4c21859d08451c086fc3d4b4cd27a8ae424ab9baa97790df50d735952449d331b6a24cd9d49d7d54702c91865b8f6a9041a199254b6441d024896709) (br 137 (k 6 11 0x43d4b1178393e2ad673349c22f7514349679a52860e694a159a473924e41d8d5f67299d449c885a1b645596e94a6e4de8709) (br 172 (k 3 4 0x1378ba1ea3) (k 6 15 0x43d172121172e4d73936492a8709d6892a2f395450919845e726ca13ad27881c8d314951749eea45d274450920927445092ed2c28e13912122129f9b3234451743d4767)))) (k 7 13 0x49459b7cd90a948e6693a1e43f324953164843d465b924c9a488bccc6fa0f0f22f03b681748591a2f0720f252de1223f07137231022dee6a3db6727d10323e0e5b881c1cb7b08491be4aaa35920e6fae4ba6c891ab68393e20566a323c2060e4f8b6a04ab5991f40e7edf2de7208b9ca1e81aa3071343e89ab34fc838da9f996229d)) (k 6 11 0x1174acb890f364df1a24f98f0936db498a4ea5933b689f26683b467214b83b3ac6b449f25468dc6128d10748da24fa7e95a2eb8826593513657d4252aad)))))))))
(br 86
(br 146
(br 74 (k 6 10 0x332c08b9a887f91f194a523450852bd7264832a7a8cae4b33264e99b642ada29a8ca26a85265922ccc93451b09) (br 88 (br 132 (br 134 (k 5 15 0x535a56355d514250fa311d465142c6ae2aeb4a150190b48b1f542852442923448a8b2d) (k 5 10 0xa37f9223fd4b36971249199aa520e53555acc35a5a8fa865991ad1)) (k 4 6 0xc49692459a1a96a6a9111742a6a50da339)) (k 7 14 0x27e9ba5693a170d45c42a7242d2748d335161248b44948345232726d56b321a2e4c996a7245ccf2cd2226ab32ac33e769a93753e46306b37fa1f0d11a3250d42b46120aca96b31de4e85a2f0d21a9aa0e8f2acb96ca8c5c9b29c8b3346133d)))
(br 142
(br 137 (k 6 11 0x32499a89229d5a41d495b4aa4959a2a48a7d0cb732ca7a46ada8c7f2466b2d0ea9aa5ad90d9215318ba562ad5b2ce6b33) (br 158 (k 6 11 0x1424add5a559454966196ea36b4a9ad4437d430de6d93a0e464a981a674506b4dd3341d0ba29455190d4a90d4dda51566b091574468a519434466ad9) (br 81 (br 193 (k 5 7 0x26f17434688cb8bd146ca5b6526683a12950cb33e2e4fa1a85) (k 7 15 0x45d072149522e83cd483d9422f43166cb9389bc5e66a6a164364615691a53093660f7522e8691741e8a45d079a8912752a42c9f45d0d42f2485a665d6468ba0fbb1b2424a9364eac2875a284a4cca94252a2e4c92850bad21699a468ba0f9f1a286a16424d98b9093660f91)) (br 74 (k 7 15 0x10352d272eb335a432485c0aa2b48c92169745206a2a4e999333291aa91278ca445154d3256950441d924b996eb09296938276ba8fdd66649ca5ccc5b1526d16e852468a102868ca29d92b4dd613bb181545694e8620d29d368c246522324655491984eb495a7e9990349d096f9035b854923034260f9f0feb49815a551a29194894311e55a530784e44489be2af4393a665d61383) (k 6 10 0x3644ae5a42d078488b204b3489b3450cf534cb41e8b8520645a14a2a6648d274ce12546925c9b33514596899489b365)))))
(br 150 (br 158 (k 6 15 0x1acb11414a61a81a168ca2213d52212b30c962571524c224ad284c3485a26b8aa46fa8703ba9d55121a88a66938a74de1642e5745) (br 137 (br 154 (k 7 15 0x5bce4b7a3f430df5b972658cb445924e4c937d11c2a5c2075ba1b0a65a2462cb750e062dd526893e659725884ea124b9f4819166d2248564d346fa221d48512eb930d525886d1fd2743c918193ecf14347d522e5a22b74386c8c8494d37d9f444da3fe666c8cf19e5d2c52219e6d19ea3244d91ff332a8a0a126d22333192a3244d90a84f99ea31fe55ccc913646a424df67cd94cceab3) (k 7 11 0x50cb74e49f04b9534332e464dd4994a170d40c12e6d2c61a4f9664460621b5b5c5035486d206a9364cb6505cd75711b4818184128d5247c4b96365688cb23511172449526799658d961a25d0d40eea85)) (br 81 (k 7 13 0x253274cd0b0cb59a7f232531943c7fae2b5853987434fd4f91a170d2324fe4e879115061aa4d144ecea1b2757fa228c8599d61687d94d1196549236885c99e58d948d86a1453cff13fa1a9f0d91a6e998b38ca2237d394464e50d4d33e1f35) (br 46 (k 5 10 0x86a5745344232b3a2a1a329a2b11fe4a599224b94e509212751956335) (k 7 15 0xba92299a146894186a574510d6450a3aa8a489b36526e95a66939ff3510b1256684a064261a47d034ac42d85a6b2ad14348d428d12863ac0c3463e9733c4251641922468eab3172a4cc50da28a1c25992e4599ff19049ccb022cd0d50e129c8b348dd4cc912a48318ca725d48584b67c9084acf33bb29b9f256599398f9fe426ff6721b4b9a88791f42b44b340c36ad29cc64912525cc36cab1))))) (br 132 (k 7 15 0x94a6e8fd358d4f42d3432c49594aa249c4b96667c5d3754cff9ea9b7529ba5058ca551508ca851415346542e1425d9645c976f8a5c8c55d4264ca6862263d15487a26a4b62a8a84a4e9491a0689b269b350a1cee3e81a1e9aa7b45) (k 7 14 0x325911234ee1e8ba526fa4e95614851792e4759a8ca274b94aaca2e50b5112a518ba90a9aa8c412d2a8a6a5d2866fb2a9aa564e12b956153526ac29744a90ac2da49aa8e1e44d4b4f595615355d4412d25d81aa498a167fa5626a88cfc58a5cb32149104b9d4cf519430f48d5a52aa99385ca14912563d946a98785ca9658cad3d44607452464aa2628b434464e44e1ed9)))))
(br 78
(br 134
(k 8 15 0x53d3f4dcff514ada7e599a32725aa2a6b0f2824590344d0f5394f50487a06a70d62f94ec3a1844a9c5764eb3b0add1515d51464966588c350c54d90a7918b18fa5295c3d6f4d1456897551485ae88a214c22873f1669f8b8fa0b358aa4c92e65aa6842aaa9ac8c6d1ee1e62471214832468fa6b4d29a9aa3e96dd42a6b152d1354ab3618ab2c4aaaa2490a28c911fea25556153485ae8b322e8f9fe85a573fa29512a545818898794b1a2b49ec5c9a26d226972249aace5a5d569224691353fe9abab1265b24d18ab7c2d2d12e65a6c9033645c94e6fcb4969b3953a92d364ca49d2d4292736459a7f2d9a881cfd434dd353fc6891661c9d1747e8b11)
(br 150
(k 7 13 0x12b37ccb2aa32cdf4466a42c4c2e4c929cbb659be8726aa28b93a90aa30cb4448794739166295a46fa228946488a2665b25a244c4ccc789add1121d5208b5498950561535394c93926632cb272a31391f5a24fa064d8994e566df0fa38add6315)
(br 138
(br 136
(k 6 11 0x206a71123c9469e86d66493d76b24fd034acc74d49a9a672a109930d5652c894e4991e55e1e5555981559c9cd548f1f4b32154655428e24c99eb443688f272799e89923d0ea9)
(br 111
(k 7 15 0x27c459324686d3e8e2b340c1f47159a6c951765e5395a545136a3598692262e43c7f818429e4694aa844f91e14eb74a93665b240f64fa8d665a459a7aa6a6a8b9e43ce65894e421d3d9c9242cc920c8f29ca329958895936b157992d1)
(br 131 (br 89 (k 5 9 0x25769162aca7a4ad146b8de8fa2654dfe57ccc6892aac96c7f89b5791ea3) (br 101 (br 139 (k 0 0 0x0) (k 5 15 0x226a91334e52b4d562899062ad0e4592e5195253992d1)) (k 6 8 0x214959069926ea315e479622a6d145d464cb0c26552518d145d2b40d5ec915295a0640ca95391640daeb7))) (br 156 (k 6 12 0x18eb330caf21e8f2eca70b3b5ac450859a843ba2ca79a8874f4156ceaaa3eb12cca7688b9a8e91ac53d2571354b2c286269e8b31c4a158adc59845b1d17509534ec47c8d0f1625398659c4da2a3) (br 176 (k 5 8 0x4f45992ab10e23e9320ab9a98f130fa32ac5525f5410abb49e579226a928e8ba469aa25a2cb) (br 101 (k 7 15 0xb7ccd8b20dd94745055546579689925057954a64711425a5192c5a264895c4d3d2d2b154d34b792359d3545d2b879fe3fc58a6a89c7d0fa6e7493a569aa3a48ca2aa72b47458ab2a5cd69b930495a459a25a2648a6ac553892468c9892149995a6a8e8a3c4d5348d1f0db354769b7f14f93a7e879fe8ba322cca991973575479aa3a48cff26b1f43e9b75) (k 5 8 0x1351172b40c9eaa4b131c9e87125562b318e598f64a9522cd4e31d86a1)))))))
(k 7 14 0x4f54b4ed2b42d1f0a2cf51f65a8645d1f6f96e4a91751cccd91669fa461ac5c94255a1c55a8d9627b5732ca35b854acdbe2574b88c9c4d4b33260e20f451b2a1cd67a2e4c32cdbe0935c98664b07074f52a31c7f1b33d5bc0cc28c99a93dba8df549076c95d554a1c5d2b1b2adcd66713))))
(br 156 (k 0 0 0x0) (br 134 (k 8 15 0x51471599427521443d521a327a2842aa529324b93465a1526d20c53a3f4d11720d53618ab2c84a5a2a493424c91523c92268d84713a92d328a95854da28a2ae4af2ed0a8ab7c43889519154252d215622c5a2146aca971512743e135d514a5cb59225a8756496ac4795cc941472d549b21a32da2865946a9244d93a8c93286ca5ab9428b93249192c44598a784a7e879152b63aa3e4990343d1553aa44269a54b2429cc30ee9ec269aa121253844c2567432e56e16e679874f14f9716e651dc94caccca1231cf229d0f6cb24b121ea68a5c9db2b99283d95695a8429d52b326c2cd0f54a2acf152c310953a2a4db2467a068784acd6268fe85a2ae5be95) (br 111 (k 6 15 0x15323537369337facc1887f8ba99464690c569368b38496e0ff3d1b47d3c90aa112e4d93e5194e2c5565791ed116ec9) (k 8 14 0x8ed14a2a2687a3c3e8c28495250966c70976896650bfc8caaa448ca28cf21887a224d724d5224ca950aac40d2b509036b88d1d4a728566142b3578b36789aa568ba849b35d8610247acca32a4af3fdb22048f3fd921cd372ac5bbfd622669fa6e8fa568eadcaf3241969ab168c1c2ac8f59986aa8f2328b330c5996e42cac545328c9b284b1d17508364bab330ca70b330ca73ccf459a359229cab0c34d11f3d1b5a21a419424312156325)))))))))
  · exact (br 131
(br 129
(br 165
(k 7 15 0xdf49622a3a6d23092c468a91abc27296a4335494c95955957a474f0a796b1748d2b485319aa224d5314ad254468a4465ab91712a65a57c53aac5794e55b3e6a13adf2656b5769a57490dae8e28aae96b35485398bc4c918b98bb5c5aaa29083e9224d9ae99cc854d84abc4891284af242abac93f516d216aaba429d6489d2d4991522acf26d8999095c908f26d88c9684ca44a9a8a423d24a6dd6d731d)
(br 88
(br 86 (k 4 5 0xc32149a8da169454b50291) (br 150 (k 5 8 0xa2a9e6bd1c2ae8e9cd344668a5c90a6bcd4899866bca523) (br 166 (k 6 15 0x4846b86fa2e168bb294dd314ad521e4650fa46cd4a9255220f23eaa6721e46d2a51990d15251452ad37619354e537899af15) (k 5 8 0x1454852308d9c894d7d69a2db45b495a2a429cc9451553b6b3b1528a9a8da549534462b7d))))
(br 109 (k 7 12 0x2a53532529169185115499250c74731298ea4433a8e4b91e23d52509174dd4726b4f539571308f4893a17c6f25d522745f2a54223c6f53853a745f43d76c31198895d27652484911f4a92766a2534544d3148d4f96894d15394c44cc852d928df53d1748d3f4963ab9) (br 137 (k 7 12 0x14d2ceb1aae2ad2ba3a8655cab8bca48b9beb5a625ee6f1117d2bb294868e8b8aba192198a9f1d0cfa1a6295945153434ae22648c94469a15743576532d23a98a9e96a72a69929bc5461cd3dbd77a1abe51543ad855dad9b26cafcac2368abaa2a9cd6e8e0a76791b450da9d0f64dae45ab1aacaae9e62cb788fd5a56ab3266f35) (br 144 (br 142 (k 5 12 0x2be2d4a737e53432872d4d53126a98d3c9489db0d1c2ae866266a98c5c9aa6323) (br 148 (k 3 5 0x57d14a2ae52d176d7) (br 100 (k 3 4 0x92ae495cdd53) (k 5 15 0x5c9ae04d9e4612d4d74c4bb5d1f49d4b5021e531272b946cd4a6a2a96a4699)))) (k 6 12 0x1291d565534989726bb248e937928812746d13261ad68ba4a79a28a2a348126495488a295f2b4c5258a9294d481266735922a25b29564c94552b67))))))
(br 138
(br 169
(k 6 10 0xc9152408967d1936d28a5aab55d20a2d32bacb061026723c5aa56df909474ddb6c309b549961dc4c9471b4e69b21cb532d662c54521c5b1fc9ba3e9adedb6ff)
(br 149 (k 6 15 0x139585634dc9aa8e4e4a9a693345099326ba8b846b72bca64a15a440932a932642296b4d157d586b22a54d4fe0a325b71d2725c55252d3258992afab24769aa393982c4c33d1f2be96a3a7e9ca8b31) (br 137 (k 6 9 0x2c4c928a4766f2114f4cd3790a2c8e89d23a649857f136cf9aaa45ac4e9569bd2d4710e579ff339aacc9aa725ed6f9bab6db) (br 173 (k 5 9 0x9f8caace352bebfe0b3599aa49ba96a0a3e9a9413263a9c854d1d86db) (br 109 (k 4 4 0x4dd1d1214c9455a682ff) (br 177 (k 4 8 0x14b08ed2cb157e6f212cc4de9717) (br 181 (k 5 8 0x4467e1ff3f99aa457a3a7facc474b14d66e2b282bfd314d6672124a9ba6717) (br 185 (k 6 10 0x135559764cd3fa5996a922caca8e14292bfd614de67210bebfe66b315e98a6e26f1d2deb0b5e9717) (k 7 15 0x4fd52131c5d3d7759e428b917d5966ab2eccb05de6e7790ace4583fd614dd6aa926f219f9312431d59854ab3451025895264b5d3726f1d8bd2c9ca6e32c5aa434b9fb1eb396626f4b8be0c9aa5a4b5356b9357f9113242acbb54966ff137909528bb0e677b)))))))))
(br 144
(br 142
(br 76 (k 7 13 0x20455972950ee3099ea927eb30652d491275720f2b1cad2db093f7f92b44e8b51027cb555414c94a55229cbb2ad0263c792a52a4912b53d2350d3f4def2c48b9949d439a964a55226c8748d662049348d7655a2c5a8922a8cf4a4f2a1) (br 56 (k 5 13 0x9d244a126ed0a9ab4b1294810e25292ea0a229615a502a9103590ba1c922468a279) (br 166 (k 5 15 0x9d0d4cb46555569625293aaa282aa44692a4e8ffa8b2454aa29112aa11428b) (k 7 13 0xc94142a5894a4949e4ea4689ae1d024eef451252152c393bbd5a451b09245652916ab916a30b249db08d43c9452d5725156d5556954992948791024eab2b94a440a52a92569bb26c226ad0ada98aa250929b4a0aa95642547f9bb27125d))))
(br 150
(k 7 13 0xb8a8b0b0ff4dcb923545b8d1c7f93a5cc8ca394791a3285d945c961514cf12ab94c8488924eae569468a92ecaf604b92756164d34124930d54d114b1548249265a91b7115f24c6a812c5722e4d744d3764cd42c4b320572b08b22ccdb7f8b1b48999b6ff2e553050cf4c8ea50d4f4feda2c4a1a7f6d33c992ab522547f35d221023a91a351524ed344ea657242e8b29)
(br 130
(br 127 (k 5 8 0x14fa5cfd2547ca3cc529098aa4be2974f554eaa8a4b33) (br 152 (k 4 7 0xbaae4a96349c8c25a8fb531b54d) (br 107 (k 4 6 0x2529512952ebab6a048b) (k 6 15 0x12906136c952049924529aeb1a12b8ba699d495650f4a69251a2cc7f36c954e93952c54a9b332e3534a69eb92529c845d6666959294e6c6c3))))
(br 146
(k 6 13 0x9993a48ae427498d356dacb12b8aca991d41335c6ba5a93a8d5c88d48cd45352a3fd4b42db60f33159b242e5453feda58452d724caa68cd14a5aae9ab11452be8f2b)
(br 166
(br 154 (k 6 13 0x791843c8f64885a8caa55528415d948c2b93caaa185425d1f42bcf20526d2b2390c4a112491275728d0c24e95235ea6564d7b0b2436892659195552232552b1) (br 140 (k 0 0 0x0) (k 6 15 0x4da847934a4e8653fcc32acbb1fe9d0b4b9c8942990a92e4dc9e4a14c9745107d1746d3c85228942b10ff599161ff29564f24e47fca4a1128624e4994a559284922cc8b4e929564da8d)))
(br 154
(br 78
(k 5 9 0x6249cac2464a124a044e47d12502451445c8ff30d025d23c24996c9)
(br 174 (br 100 (k 0 0 0x0) (br 70 (k 5 12 0xc8882b92523e9e4a10f45cad46114342e8aa9ce5b16245c5292d57361) (br 54 (k 4 10 0x814a42f39d4c450ae51940a52acb125d) (br 46 (br 148 (k 3 4 0x2e4b510555) (br 172 (k 3 4 0x131509e495) (k 6 15 0x6756a6a59d50aaab0a722c9755847d5e4a18c8622e49b44cff5b5313c85a9aeb94c4c2810e4511528c94389))) (k 3 5 0xaace47911451))))) (k 6 10 0xb0aa4b9325554e452cc8b0b395868a5a8a98c339624c9c6a34144b156555b6864db712d88812c4c9ba8fa6d)))
(k 6 10 0x8d2569caba9d0b2abe6dce575b6851e72d8b3a8d1b4596725573a5daeca47f8dab8857e724c9fe36ca5a15c6dab1)))))))
(br 150
(br 109 (br 84 (k 6 14 0x8ea63570d2c0a626d13282a450f13a9b8c0ca4ab4de26a290b4ad238e8ad4e66244d0b7f91d534bab24c3691feb6a62a28d4505fe8e94e619914ad396fc44bea6a1263a88a9a2060a1364ab7ceab9) (k 8 15 0x4e41a91a2551eb90ea4685b1fd0f40a144e9c43f94e4795a1fd0ac9136168fa469fe2725930d5d2053a992c423c9512a855c8e22647b2b456a1592588f4409724aa6a3fc9b1f51d26ab94292429d3a4d9665689b1bc7d2ec9329c828b29d5c89c892b9275325895420572389924ca1e2e49943d3a6116246a828294533218a236d22642adab1948b238889ac6321769d4dd294c45d90e59bfd92222469029b2ecc309b6f98642ac4ab08142976a72222ec7f1dca76491a9d5c9b42cc9fa9c774465208142a9cb12757247e3214f58ede9bc4d319c9291fe4517230a0a88a047f9653291)) (k 8 15 0x5a93a42ae49110a24ac45cca4c0a9629e268eb2430c97b388b222bf84f6797c4b91467ab6261866f9d51d23ac94a85cc4cff42e0a444091fe619dccf58843ab685d9c8ea17051fe458af22e16a1afeb1048cc6228ed2e7e0ff9ad9d4b4146797313aeaa42ac64a734b57c4e957331bf3748e2652c91a86afa329bc4d6d5c899a1d052c5fe1934b8e843a8767414b12b5634cc8ed2e7eb312a58a0a9b83495662d2a1578b54ae45a8b92652a45df4ab935a6a1737898a6aa4694e4cc96282afa5052a54ae6622e450626a92fa99235655348fa4a35a974714d2c5615ccd68a12ab92a4abb24df1226b17238932648954091651553130b52757254c163b2b))
(br 135
(br 109 (br 152 (k 3 5 0x54a0b2b48d39) (k 6 15 0x4e4a684790ec3949369f88151c959025488f8fadea3b0ea617259d4ee74512b51d254468b6b1254fd2ba2a0b5b26b232569fa3291d8c4ae8aa8a72a392b9a9358ca4713)) (k 7 14 0x186b126d05171c7a9ab5a6a82c4c2bad2ca68a828b553491275291224ee644eb244ec666a4d67e95045a1d3148ccb9aaa604ea1e522e86d40933459593182b064154d325230c25cafe67cd62629b354fd62a91439a843ac6a9a8657d9e8a514a958a0a55d05325232bea3a8691cd626b3))
(br 153
(br 146 (k 4 6 0x64a7464ad454dfe579399aacc619172b) (br 130 (k 5 13 0x368d54d548a95aa72a891347d59459194acd47fcfc9ccac16b6f89a62a99394fd7317) (br 166 (k 5 8 0xc922751226a5aa4b115259ce42c5138b8872ac992c5662449d4a888ad3132c55345) (br 170 (k 4 8 0x1135665258c5d3f06fc4cb32a6727faa335) (br 174 (k 6 11 0x14b44c2d2b5d04ba9cd64acdf5712352914530d6d35ece153952df175c4beca48d89894a8a81245392264aa36b259d134ad17a599335) (br 182 (k 5 8 0x1138b95259ce48fa2245eea2de6bc5d1f4ae962a3172a52b5a62745) (br 186 (k 5 13 0x1354e4ac953be9391ae899febe9192d77a2d75a819ab1a2cc89a967fcd62264a7489a5264962ad) (k 7 15 0xb522c954c56926b3922e2a532ca91a44e524fe2228b17654ab4a58163440b1aa92d445ca96450ea5887285bd89ce66a9d088933454ead27d1fe45d8d2b2b8aa335898ff58ab444c89c449cd644aaeeacca62e2bd1f9591114753e27395466b7d))))))))
(br 162 (k 7 15 0x1354a56546db44d51b8d5747d1674d252898872c69a2c5133e95aa908d285199a8b69b68d5a519408b1549240caa9a68fa5695426aa92ce2630c8d2657257a745895259ad41f54d2b5622a52b2bd43b38b1ac929445374948d54c21d474d94e59ae44e89d5c9531d4c5b73f) (k 6 9 0x29695c747fa3a4d4a5c75535d1fe9894b4ae3b5129e1528b9674b42d2b8ead42e4af2b6b7a971323f4f9aa6253caf4c64b39))))))))
(br 101
(br 144
(br 142 (k 7 15 0x5a95259b1cb9142ff22a59d16d6991ae55513b99234da579d0c727effb5a1a94e244acff9f8c73fd0d9190d2e4719889dcad6757093dcc4cb134f9fa6695a2698a47430c2389322cd72284aa174ab324948c2995485148d344f9be2cc85caed245d474ae9a7f8548a95a9765c98f4f26b7f49d473fe462467fa2e99a662b61) (br 166 (br 88 (k 5 9 0x55a1a8ba4694a6c3998e55a5286c4c24499548ab4fa1ad70dab9) (br 130 (k 4 5 0x35d3118e86966b9172a9) (k 6 15 0x28a39a1a98945898df7faa4a12ecb32e429cb3489533ea621dd531fe89ace8a2ce4a3fd138a848acd729915250973351424cca41b536899fe3fd135995615c4b9224c93ab3435728d))) (br 134 (k 6 11 0x1668aae25ad432d525585933b1454fe4a6fbfc35c91538715ac8c4e55d2cd6a35d4e2cdbf2910f42d2b9896705) (br 150 (k 6 11 0x98b25232e28d6846491a451524ed4b4ad1f44d2358d9450e7e584b95d54391967290b9989670513f48c92ba86b35) (br 174 (k 6 9 0x3fc7f923852329ac4c2e49b35cff82da45ad32c4aeab084ed648d3264b150c9929329ccc44a45c923615d4354e66b23) (k 7 15 0x4ad66409167916298a4ac4a6a911315883d966b54c4511e4c99a935a2931828998a8812629285594eb382ad482e344ba6345135599163d16645902491664593f151319aa4a9146db428b6d2e56227e91b0abab128ccd502175896496d829b42cd72508146c2c2cd5694951564829cee516324b967354082cc97acd152345532204c925cb3516524560a9d))))))
(br 130
(k 8 13 0x4c4aea2f1d21c868b922e59a6459932a9aec9c2a6d299b7c2a49993d4454966a88436d29b2e6630f0c74ccdf4b8b93d84eae487599312ccb954ce44c97212e9b3fcb95484b932a930824cab2c5367faa45936cb44991e4d91a31d351530d45cf649d3318f3145ca20f224d5331368ad29c558f64094e8f2a48b0815c9fe9914e8759ad42491a5a8f29ca325256754c276272b45d3249c639371329a88bfc7fc755315)
(br 137
(br 138 (br 156 (k 2 3 0x86ac499) (br 111 (k 3 4 0x23b2b2cd0d) (k 6 15 0x169654464a963a9286d352721a95b24568ba21ac9a6a4f351931d0c94f9668d1669591a93a6427c9b22d695891a6488d4ce246396651c7f31e562b61b7f19286a6b75))) (k 7 13 0x47c2a66aa0ccd2d10d22cc7969395751d1174d99a4e970b93248d44656a4a1a24f0d4bda49694d99a4eb49ec99a1e9c84ba44ff56886a7d35132c745d362beabcb52743d39146573113a5a93554848ab463a6d2b53e5a2566bcb6724d50d93c8c8ea6a8b886c3c874b4b59573324e5724eafc2d47958c70f6913fd5ab3))
(br 88
(br 138 (k 6 9 0x31c8b4fc9f37c2a55639895a4687cec92c9e1a9b132439274b53547e96266465ac86c9676ff09b29e1a24d523fd0d1fd3ed7) (br 89 (k 6 12 0x49e72aaa9a92ad24665a10ea5cacad22e9493243c9e8a21a39c9e76910fa43956638e648932264f226552ff0a29dc8321c29cb5220e6439657111532b9) (br 40 (k 4 6 0x93922c71311b52393c34133312e58e2e61b2d) (br 54 (k 5 8 0x2b48c9728553492a9a792325ccb41570f6ba4e45cdf49d367faa445d366b8a97fa46b5) (br 145 (k 5 8 0x9387d535525acd493c342a5fe939ae4352b988ff139732d) (k 7 15 0x24a91214b522cc71229f1fe3eaa40ad49a173193c3449d0b47da1b095aa7a324450b2b50d98cb49891a569278694b4cd0b96e144296a6393e54849e7ea931e5a49d0f86ddc4f86bcb47d54845c9d0f86d6c1f45d5498e92da4435ae4d9734d))))))
(br 67
(br 179 (k 5 9 0x99a5b0b35c99c5c50c542770b4344f956531954f96a2aff) (br 186 (k 6 14 0x1692ad3a4351132555193252cc995a84ba74b35b464c368b2711186a973912593a9a5c9af33094c9cff88cb4285923fd3315) (br 193 (k 5 9 0x14f13f48d319990d31c9f284b38ac5c88a2a6fbfd0b) (br 200 (k 6 11 0x21b273fc2152523a9993a442e58e86a744351d2ce4e85a2eb51024ea1a88a46a5ce42632786a2e27dfedf2229c932999ff2d22e508f315) (br 207 (k 6 14 0x2629fc5d2315d2046daca1a474a12e46d574aec950d48886ae4a1102ab4e86d1ed23132b35ac9cdf13e4296a598b331d3250c545593e539669d8b329e56999ff2d) (br 214 (k 6 11 0xff4ac1b53e27c99599565146d18e36a1ab92ad3a22c811b423d254cacd235ac9c16655c9e8a45d2349d3a35d6b3316a4e8b550859b24f249cff4cc5453cdf4fd2593a7624b2795a66435ff2d) (br 221 (k 6 11 0x2164956193d74c5ab6b9a56a784facc2fa9e974fd3193d145c94e5ab7c2347d264814450dacce45a9175396650859b24f249cff4cc5437e4e999ff2d) (k 7 15 0x14f08f4fd8e27ec7509165597623d66132bb4fc9c639673323a98a7253d3f37e4f2b22a9ca666fc5c918b51be1a6fa2a4fbfc46a1a3694e2e455c9d3a436d245c9aaba55c9d6a12ea6c5d2b16650d2b5767e1225f4fd2f27a289b09d264ee40ae4a722eb56f88d1f499205110b325e4f0d9c8c4a9a92b2493a76989367fa662b59))))))))
(br 60 (k 7 15 0x1be8ba872986a4a45e6b274e48ba4692ccc649327fc54859fe156812c245c8b9aa4a8d0da45966c928a99938234c95990263ae53135e661ae59b24998ad6486a66324993fe2a87e0c94959435024550f35cff2e592455337512347d0b4c52535e668aa1f67) (k 4 9 0x29e132912e5be47c9c939aea7ccc59c8cff)))))))
(br 111
(br 61
(br 137 (k 8 14 0x12303485172324da428ba043795e6790e4584094d2e53caf15f1947896a42db2b70345ccf4daa4489191948694c33d49a78cf8ca3c4b6de0d92d49eb64dd294359e9b54a7c4084f21d3e0a74f12140e1a4869a4a6ba9b1369d1231954a8441a9e238fe43854a5ca640d17434a915253578a940cdb1b62f1b719478408da4aa4f172aeb5ac6afa9e9ba42db2b7034dae41ff734f84553e531acafa788a94c654784fa075b45536b51273feb649d3b5bd1767a6e0ecadaa29d9bc3f1026d97c678f9273589babecf56c9bc7f2e45d2126eada4ecf12240a7cadb6e3227c9936c5490236899486e2aba6f0ab3) (br 133 (k 4 9 0xd19fec5ab693aa4c5ab6b52bc5a82faed731f) (br 129 (k 5 9 0xdb9b9379d85cb6c954eeb69b05ca6c9f2be6e8329eb3911485159ba3c2657298a764fe3ab3) (br 139 (k 5 11 0x4dc93a769ca424fe6f4b1668ad9c832b2a5a0a1733b90c7c9fb6c9884cae6e62e63e4766f33) (k 8 15 0x4154733c4ed2d634342cd1151c59c16975b1668ca3c9f93e27d8f22d1f4f20c599524fd15829392525ccfc4b60b0da59050c3a2899325275ca533b90c7c254599ae960cf8ea7694c9e43371314fd4f28a2fa6217e9f5b23c4daee988e6b35c92d4851561a3adb12159a6e12a82cd53f48417c535d926db2ce3f3313356d274ed1e4188ad6c27d3fadc9d3b4d92520a4dc5790cecb98db1ad213b8779bccd66ff)))))
(br 138
(br 88
(br 127 (k 5 7 0x2424fd376da6c2333b398f24bacc6da429aab699a9f13) (k 7 15 0x3ea9a169111934d3691a5687a325494e4995a8af42913534ad248872bcae5f56126a90a324cd3539444cb4503ea9a24a5a4696a524da730aa36a05364ac40a6d875329aa089691a5a8da730f2814d833cee898be8b1029b6195f37))
(br 80 (k 5 9 0x293352eb5926b39226ad09f22e264a90ec926443a3511) (br 100 (k 7 13 0x4dcff2429b10e7fa2621d2144d36b525c899362429b5da7c43c4363e95b0d31475b622c9920c4f89745a6e26b384d92edb27dfead0db4867687873899138e8a2a1b1343a9c11b1326e068b9134fa42af) (br 60 (k 6 12 0x8adb23b2b45d0322c232b37fa6f2107311d66a794e5aa54b6afab88ad48456c1539988ad4346dac89aab5614e51a2a9321b4ad1050d15486cc6824dcff5863a81) (br 56 (k 4 6 0xee5911a4e8aa694e44396a99) (br 52 (k 6 12 0x262cada421ed31d4d46dc44586930520a0fe6146945a890524d651910e2ace41368ca663bbfd1d25713599865395a99) (br 48 (k 5 9 0x415112b242a22592b22aa633932a2aa83191867f90e4f93653931474555995a99) (br 44 (k 5 7 0x5395e9d2d42351d44561aca1444c42a6d666194e26d6a99) (k 6 15 0x11d2c30544426c8744d4e07d22ce6409769b4ad665688992a9b166ff30c4da1c43a5a56a04655a8c321d3a10e2a93624a050a991325691a4e95f3926a2b49d215414ca0b19)))))))))
(br 89
(br 88
(br 84 (k 4 8 0x1b47d175029b2441b5225705f4d92eff) (br 150 (k 5 7 0x92389cc1cd363ea2c264975c8fa264971adfe8517321) (br 156 (k 6 10 0x82a05534a415502948924ed2b39c9d3128a9ac4c46a9a2447d1266a92ae426ab949d13468ba516da5169b21) (k 7 15 0x5c9fe26d754d234ad0513e894ab33520549164994695a910f42451a2ea9a49031606ba4889aa695a550955c846a1525534ad489b4265220f32512471368791f4ba2e44ca4a911273fe4a829e51a233454a69b21))))
(br 79
(k 7 12 0x4d91348ca412321948e42752282a431907d0b631a35224ece446833a449d32e8540964126928ca726108ee5cad42a724e8db1198e9020a8a28293a95489a4244a6246563b95a7103b92a9b5a91336d0a177050b71336d2299)
(br 76
(k 6 12 0x14b255132524089ba39ff210a58df2b2b49b8982ca4485136a96d91926cb52a52a11aaaa928ca44b590d148e93a568852269d3987db292144d6a2d6732d090c9d0f45d3698a3a4b51d485197fa2705)
(br 70 (br 92 (k 7 15 0x12710d4a51d5a53a4d5295a8a6d6672b39e414c8f40d71aeb1a2b27fd35253687a249614e5255a9395352512523210f2428774e92253b6c5a9251254d3ca54244954191e3992e358974ec1636c951646b4d84dd44494ec3c90a6f137a70848313) (k 7 12 0x2444896444d224e8c2414b3391363995e4fcadc15132b2c1a7e319ad2548ca4248db428c23689c95b050d71336d224a9a424656568ee712267f8ff34a3a20417ccf25d36579fe89924949027fab44ea3a949c52279)) (br 103 (br 55 (k 5 11 0xb91cc54a423c8ea1e46b408fa9b214830814da5635a548b) (br 49 (k 2 2 0x2568f) (br 52 (k 2 3 0x96a0a81) (br 46 (k 3 4 0x4d8fa811365392ab9) (k 6 15 0x12a908f28124a868e486d6448952539164b1154d0f3294744095227c442bd1340c144b50d409725111e358ee578e64191657))))) (k 6 11 0x1210a2ae9334e682bea3345252acd544ea1b1127286a3e14eb99490f88cb4485fe4e627052567f891998a996a431d))))))
(br 103
(br 144 (br 142 (k 4 7 0x12b50d3b0af95a870342ca1c5c9ba8713) (k 7 15 0x2e53126b450aed64c94a4bac4892389b494a6eb089cac24cb1a9133a6da2aaa5149cb124ca46ba8d2c22c529324992442e5228da2d340555cd756d58a9a64c942a64e57a630521e8fa164a53789a632d0af648175394091ab92d41ea06a994a0b0d)) (br 150 (k 6 11 0x8b42c5a94e59d5e8e9032052542e96952cea5a1c5689f2556a12e4a9370d40d7221c6f10e8f25c952569b549331312a44c854f8c3818408af4554d294dd525aac447d0f44d0b5496305) (br 156 (k 7 14 0xa4881a347d9aa4ab1046efd031321d0510282ab4123351f511536260fab6a82814a54d5884d92e47c4e1a43489ca489a3e0aa9029e1a47c1552610b13e89f4684f9524cc4d5a92a0a1fc40a1c8d4161ab5040953139485ad03135668215a812270322ca9226acc366a287274651345e0a79) (k 8 15 0x2b42e63e8b8829629b20a8f1231393889cd50587a06a926a4091d4aa1a2048b27c8193f1321c40a55223250f2e5291fc1a51a3ea3a56a446240c9522d0d1e856a9ab117440c4c95434921223125481434aa2bc9b12ab909b5889f8990e4aa44da256a1a76949179392b81c4c89d2c64932952da94a6eae84299537a6ac5534512a434f25896745d4f89854d2a54a3d172bc1f4911cd1e9f24d1f9384ae269da9cc324e1e10b52e56a747e7eb5))))
(br 75
(br 144 (k 7 14 0xda8d24448a3e9310345c95469754e50243ae46d916990814db0c5c932a11725092b26c71408c34aabc9f0775a55312a96902b93fcda0dab946840a341d0f46d48ac45fc35704619de8aa994d4b45d2d31d9491e24d1f4161a5c841c4c7726dfea9) (br 150 (k 6 11 0x9b2064aabcc327c6dab4990d64a90eb9226859fe8fac48292a5897244488aa6db21c952c68a21b133feae44d1f53d0d27cda27e66a9) (br 156 (k 6 12 0x2c4468af29ca1868fa81162829dc2455adb22c9f10e9897207532d148f2e69a3e95a8290586aa426d525688d579729d) (k 7 15 0x11747c7fda45355b4fc36d531d0ff54a2e57963054949faeccc99a1456a3a86a4420b1f44cff99d4447d13959131dd2b29db623f4d5de2e20d3e26d3b0db95c2d1704d8e6b958a3b1f9fd144a9723e93615a50986db15ab127c95488b926c7d162469023aa44da2445c986a2264f21fc899b64ad149aa4a3fd453a30c86a6b131e4952c55303))))
(br 54
(br 159
(k 7 14 0x5152120aaf8949031f9d90d9593b8ba6c8713e2a4852b46f2c4812349f4d89b2d4b14ad0f271434ed2b93a164de2eaf08d324b1538de13b53c2d4345d0e578db2148122e95a1d36b9276a5911466b62970d485199b84dad6adc346dc6686ff)
(br 173
(k 6 12 0x24f0555487ad44f91695d2d034cc9113594a7692d7443a76524b182cb44d6be2a6ad576534505ccad5343488aa646c0e8a27ca99985d95ec92c45895e54ae65b4d)
(br 180
(k 7 13 0x10f2be9490d88d1521554214ad648875f445549722b4d2214ad58a232d242a0a1a88c94868a9aa5b690c1436cb12e44aa468a4455282a924161a143a2ca53b496061ff254164229ec90e694ac46da4254ae65b4d)
(br 187
(k 6 10 0x43d335548695a94d150526a48aaaa2d7458a2243a762a4b182cb4ba8e32126aa59293fd0b43e8a86894d16063fd19252aca33454150d9087f95ec92c4c089230a4254ae65b4d)
(br 194
(br 166 (k 5 9 0xc0972589192e522444b154d141728d2320da29fe86a0b2115229ea9348c298962185212a5732d) (k 5 15 0x52a096a2eb6256b1abe94186d155541488962288b1524c943a7682cb4a2a535d0e321))
(br 201 (k 7 10 0x4ad4b40c4aeda2c55a86d14a292254d7422aca57d3b21d9288a0b2d26a64a0b2120a2c552818b92c48ba1a91162a91925496303a2a964352909b5393e8d1175cac505908751867f95ec911f9ba52b10b16d8c29aa4254ae65b4d) (br 208 (k 7 13 0x24a82ad49119288a534520b2113b6488a34a8288a9282cb481a96162a927494a445492303a28595294692a57ae4a90afa291a5cb25050a72bd72b190889a3ec94d51111505242512346928aa9ac65b4d) (br 215 (k 7 14 0x12b575034cc9112b589118992b4520a86c849da222a4b182cb482952818b144c5892b035668a1fc8bd166609adc5595ca52c4a928d26ac9252b1416421d45794e44d5a8fb24a2aa694ac495a4254ae65b4d) (br 222 (k 6 10 0x9a9354461a82ad49122294ae34524a82a1b2127688a0b2d15281a96162a932291232648b154c0e8a123459985c9fe86b24a2a1a8d0af5ca52b1416421fea9a3ec91a4b112a54ae65b4d) (br 229 (k 7 11 0x4ecff52c95a4a44e525cc4fcae67451254a68b030b932529a2864d16768c9ff210ff649624ad212a5732d058d75254cd055a92215ac96652910e4a962a922258ad41956240a468a2e4455954d09b535531125656b25059694d414c94ae4331) (br 47 (k 6 11 0x5753355525414912534524aa299282a1b212762a4b182cb454a06276db4351740e8aa59179985310458994619fe7716282a6d19908b911f44e9ea940e5b4d) (k 7 15 0x8894b49e6aaaa4a82ad4911625d5112b5526e5995e4b94a50a48d1410d3b21d9226e2282cb49a9175c505ba8e292c8464a0a0af64a32491a464ec421b62b92c494a325ca468a22281d150d4150f5485c5594a57230922252b93ca928d093a2a6ac92a694ac5059087515e46486c92a62be52b11354844e54ae65b4d))))))))))))
(br 47
(br 166 (k 5 10 0xd2a91e4a115296b248508554a423e9429324496a42b105dae63e4ee062e4af8589b2edff3f) (br 173 (k 6 13 0x15248b6c24cc32ecb58292794c34a9cd49dc0c28a96b6c82c34549b6ff40d362a4b94189b43858a6c874589b4151f4ecdb4dd33136ff5d95f3f) (br 180 (k 6 13 0x2175322e4e9ca1f0d25a308f2db25a8690d4b50f47cff82a3b2125303137a5a764a686136a5977274ec88c745dae63e9991d8189b20c571ad332edfe53d1f20e173f) (br 187 (br 152 (k 5 9 0xba86a9cd7458ab488a530d163052431d10e9da0b2d) (br 83 (k 4 4 0x4348ed3c8e8735cc7c4a9b703) (k 6 15 0x1273fd0349b7ea7a6c8321c53d369dabc36d034d9ad3324e99aed0b01b0cd3b1399db6d36475271f))) (br 194 (k 6 10 0x1032073759c439228e93699ae69ba9c486968589ca6e768ec7c8295120b394861aae9114ed0596a3b31) (k 7 15 0x5da168322d1f090ca686486a629690c9c94ac7451b71d8f94b54e6e10c6b23b1f8b8a1aa6934ddbf1acbb7f82a49da296a90c7cff2ee7681a6c10a931ad365da7681a6685abc81a6e36d212c57223b1f59e764395e99847589a7ae4af59e16a714e27694d750d4b48fc7503a7892d75454151d436e626e8ba1e81a270d24288c7442cb53630c2d60a930f2ac9b6c92c55b31))))))
(k 6 10 0x414812e49926a82935505114161a11fa5a0b3f40e3ab5058a455a2e891a6a1a494ad4356b4529a8ea1b211494754144505206992e56a264b14350b2d))))))))
(br 136
(br 138
(k 7 12 0x1234acff186a2a2e939fe2e6ada572745cff43d2c45e5659881525390a195ace5994e9943d642b4a72a586495354dd4b4fd0f26e3391e17d258fccdfe1a54924681a56a93263adb2561332723ea94d93f4b52752c536831f0a92663f337f95e1ec8f619af0511a579fe6b9252347d4b54d42896aa5494c95ab1)
(br 150 (br 130 (k 6 12 0x2873154c1528f2b45a9529995aa619f2b4353fa1c9d33034ce4a94a4995695731cdb4d856932c98cf4b57d4d55e571313f132ad1b7975868650d4b89bfcd7) (k 8 15 0x4dd726bc2d233fc43c47c2e632b0a1c9e7eb39972b66e28327474c34965699931476062b4a765d67859fe2ccad65c93cac9f4b21a95aae15240d32ad20686e5c4598e9b464a6aa32bb590d1165998e819329b272649575346730d7242d4d4ccac539864cc66f209156b0b0d24ec2cd45f54bbfb4ebdb26b5abe93cae82233351669892f2b99c4c1672b194a09dd521b5235a9134c4d72c295d04819527d0eeb0a56b52cea1a3295a1f3322d25428b32d45a91692a14ce4e499ca519324551fe855689719e999664baa45999e594cac424713103454c49891498aa5324ac5992f1348c55e264d9728ee8d4e4ad0f514ff25713a091d15a8cc4d2b04b95343598ad89bfd0f48e6659d034dc2655a8f3fd0f618a18bb9bbfcc34c64adb)) (br 135 (k 6 9 0x22f454aca1a56a8a733517da284c8e345a695a92ac445c999871fa2842d153192b6c989fe9396a35ea229b3135e7305) (br 129 (k 7 12 0x8bd144968b6926b3923a9cd4433e72a89474e5519a8c34d69aaa856a1a4ead4c5af6678b3d3597a5c5c4c55a2b6729a8b3aaf31b9a336ba292b2d54550d318ec4c45d6b4968a4fd234e95257d3f9cb6c86a4a2152526522b48aa21471494c336836d150d54945494852656ab1) (br 156 (k 7 13 0x2b46adea5d855a457acca9a93311ae2b73554e8b4d22661a6226313b7abf0548ca98c32d433d6a4ba2e61c4c5aac61a56553b2aaa09f4aeb667967139a895a44a94d415a811d4b15a9870d1f486a344ba7e59a760b27) (br 159 (k 6 14 0x5149d1fe5aaa257ab54d4d50508fd15b65ac74172aca9264ad56915192aaa9aa46965485ae970d55535ba9690af56a1b51829622c68b27) (br 162 (k 8 15 0x4d446a3a5926258477a68ff30caf568db8eaa4639524594323d2e15aa9988c4598f6548a9ada623d0b3526e62c6c28c924226a956a3a2a69a551723b967b9a3256877464ad549b44b9663d91f45d132c53e23c8e910ff2e4c36d90e166adab51989a7498ad48b85ce96bfacd370b530e1a8baa7434384cd4125d3e67cd58f2ccc705cdad595a9870d262c294b6156f67c5d19898ad4348b98e4a66a86a144ca1aa92fa4cad56327) (k 7 12 0x24f355552526aacac2a98872c6930d2469d10d4ce52588b164895c1429b1349ca9bfe0b3320b0d54da49aa4a82905475524756a918428d24e8b30d13786aaa56e4a56ccf9ad2d8326b7513a5699e30cb586aab131228c90d5496a4cc164f51))))))))
(br 146
(br 86
(k 7 15 0x6916622a6ac902bc8b8a93b0d4cd3511586d2d927907946a44274ff116ba9910d488c94365a9c8792143109b3cc34a69b62ab11451b4998aa5a47d0f1924ccb446a1a36933157f9154e6621b4649329d61a3adb1274cc6d3332d4893305)
(br 76
(br 144 (k 7 11 0x559734d1fe206d73fcb9a6a5c5a9725395da78792452e1731f1acaecdca7b995d5347b1b66390d37311fe5749d11926dff4d3c8666e679989313fd8eb3172489892352d5ab3c05da28fb5d276b230c99bfe9b15) (br 74 (k 7 13 0x4b48ea5287a9a96e0467a7e0b32e866ba269819691ab529a8e88d4756a49082d751d5a8854165b51096acd3f2069f91a87a5acf5a9842cc4d5a9e427c6f33c7b2acc74d91e17658b6d3f31dfe4acdb45d8715) (br 184 (k 4 6 0x4cc4ea5adb2c4185b658964456b29696245) (br 34 (k 6 12 0x105059a3295ccd2743eba9d159aea63390b148cb418f591ff4daec544152d4884ccc7aca9b5d1262bad) (k 7 15 0x21d1510f5925a308c38ab6c545664ad2f052b26d9594a5059caa2308c99688730cb935c9b15959c14b11666b5a8b93fc791168b8c66b48959167054e95909d59c1423522b12c8aca3a58c8d3f5343dcc4cf04a2b5d)))))
(br 61
(k 7 14 0x790b94a90e3c93f999b71d1444b50e3c9b67513a9ca5a692065989b475b62d66ac912a910495a87726c144ba3ea74552528c9b5723251d16a751b48d30840cb35ca75153484dacc819b6638c71b53625521b0a32b93c8e2275152bcb5156770ee4f9b69b23b19509192330550529474599a5228f)
(br 56 (k 5 8 0x254790f26d92ac91394a61ab11b43c8d25089f214a12bcb336d928f) (br 51 (k 6 11 0x2cca14c42e51a82c852d1665082ce4eb94a59eb54541364aacd6a5095ec913e34a443a8d26486948864acc7731ca13c85c8d31d22e9ab252a21a9a8da4694c4a8da9a9f4b522d622e5b685) (br 46 (k 7 15 0x11ab94e54d5042356a2e4d79cca49d15d5caa209d42ae519938c211793a7e51606b94a56b1d04dacd315ac145643d084b5414755cc8413a30c744eca5395ca0a6945426a8536d4d469392d4ea2b345206b54ccdb8e9392d60a1666392f054d475286428a9e45c9424a93a19f215a847acc9f284b92744fad437969124faa6a2a4ea550ac91418a8fa5a86d1dd196b89543486ce572b1) (br 41 (br 66 (br 100 (k 4 7 0x48d0f4544aa530322adb45d35) (k 6 15 0x36c86886a82858eaa6ae519969958a96a43672b10b94e5624e66a8d0b181a1ea2a7329172819224a9b71d)) (k 6 10 0x1d52d1728c8a32116b0507511a3ace43ac8572790f2509a515043acca72bd153ca5a1663b916791d56ac92422cd0e26d8691)) (br 71 (k 7 15 0x9ca424844b9669d2169a8d5041d56a4ea73290854690e6d93b1d095484fa1f53a8a87d308ea4d50ac90b34c56a4ec145995e2cd454e52d5ca0a6908d24c874153a48cb3414755a8691d6722d2a6a34759089536c8b29caf12e485154d89525ec23bacd92790b94e529468b58e9922acc32bc8b2d53625d1595a32a10793a8599ff054393e2753940e5221b058e88733cc32bcd291) (k 7 13 0x26ab122b5936c5c9b63c92225ab91e49aa5a86ce5195895d1647f93a9513b356492d0d75396a45ac44dd2cdb3a92736e3b6b09b4ae96ba8a1326b2208c9284f20de5ab252a6d95b4dc835ccb30b3a2a762ce4f2b25ab8a6b19588bab247923475256b136c7f5708736d1a4a8db8e8a2234f2508871a4a11e43f36cea1e43791d5aa54db4d5922766dd3c5a9045adcc9da4f2b4656343)))))))))
(br 156
(br 71
(k 7 12 0x8d18681166af11657c1426aa0c4cc35a9f494a6282a4e57aa46187967893b3cc382a4454a4236ca9968539e49d1aea912244e9236d532da682a626358b96dcb5555368219ea6c86b22a5194852714354d219388ca1e26b321e93a43312329098e939ee0a48444d52909874d41461d062a99)
(br 66
(k 6 12 0x48c4c4f9aaca811e426d0248a3451502349d4408eadb06f2cc9329c7d48ac44e8fa468db2365ab28a09529491b2d5895d206b21670f2266d8d754cb42a65a99e169a4c62a99)
(br 61 (k 7 14 0xab9ac4d6521a8ad6433e6acaaca7936c2a43d154b52462630cf26dca4434db618fa949746d9d412329184579367936d0250a3450e4e9990d4a4ab89a17051594685a3a85923f29be87db2a829884ec85332a69a22654b6c87969274b53342d13828ad24263d35414162a99) (br 56 (k 5 10 0x8d1669d1422a8655493a59d3431d2e989672d22659c14468d23ec545490d489051ac7957986ad) (br 51 (k 7 11 0x1564686b1e55e61a044098e24d9e36d3522d664ba444091aa10b34898667837a448b4ba2a2aac44fa3e968b90f27d5b4ad2272d598b92ce9a535055166211b21524a92272d6792b27661a6c82a6ea0c4e2a99) (br 46 (k 7 14 0x26a30a04b513540c544ec1426e0a89aa4548f27d0194c4551a4639f4f2b10f24e952aa8a2a6cb944d6623eb3c285caceb69fa621132cd6b5493b45a686196b2120410f13a6a52a967a465f489c14b12274122644cc3b5d362a99) (br 41 (k 7 15 0x33c2e566ad96a67a353119e598fa33cb336d534d12e98966678c22cd6b2d11a49d312e5670529a46c54ac9133e83cc54a9a28aa133052c6620f2810c5494d50d4152d0794daa64e03e9bcc73c879308aa9b2ecd21624697c63a4e35936b311a4ca5d2219e98a2a81435292ad8607d59a2650a355ead) (br 161 (k 6 10 0x4a5655648d1664ba3f45226ac9b661cd44c4cf24e89acd022752954c148691387a664350593a5a3e9862aac4548cf56eb2236522d5414a65a56d3f4c60a99) (br 171 (k 6 13 0x11b272623cd2c46c4cdb0c329d9e4bc1443535565059390589a5a1fcd231c651e4fa618aab109f1bd8559ab6a694b4859e988c75252b2d56752d13216db9686b35e0a99) (k 7 15 0x123899b6810799a9428d1223c92754c1429c691c8fa0f9868a8aa50ac46788144d3130e2a96887a26b382a6422a9194281899356549a9d4f26daca2263ccd6b2a6852d673c92389a04a1469152d47d6944999e59a4467926a910d2a59e8aefcbb8289889131c9f678e4b3285230fb15155622b2a695990b3d31043b3cb3a6a832d0a4c4cc34869aa0c548992759c15336b))))))))))
(br 171
(k 6 15 0x44cb14144e92254ad2a8c0c2a63a82aa33311d4c54523499245b62a499829632d0c353e268c8db2c6469591952d5b4c5134352d2971d4164e9f8ae9531d4b53599913879294d44c6266dc760743)
(br 176
(k 6 13 0x127535150aec9e3a3fe8aa688fd35239994d96899a9b1d434ba8ad2c8792d29b338e84bcb53f43dfe48d0343d868ab6c96a4e8ac144d52d5352242a2ab1)
(br 181
(k 7 14 0x9da6b134151d4653f48d2b23296a8245e0a5652356d058ec9c8ea0a9aa3295a4e8ba7f3326a58a0b0f1139a992938db8e88ec4d5f031355262695a168ba4611a4cc4cb14161e28aa8cd50d4c51d152c313a63abe060c33fe26a5b2464b6c1e4c33fcaf64a3449c14638db4155299186b18a8a4a067f89d6d913b3b2499244648d24c98e6b52c24c75549494cc1463ac65b4d)
(br 186
(k 7 15 0x990ffa7966a0b26262a699262c96d9695e454a660a58cb53f1b65150d2752d6493258c0c489524b966264c9414f61d4c94151f333524ceda26ec32bc86bfd921fea94c963150a5d15139499258abaa08b5828a7abb1313f7fa1a95a4698a26db21a8cac489a5693a1a9fc165a32ab4c4d2b1871f25a82a52ff49e662ad052c61e26a4ca8e94c4d2707b89abe0743)
(br 191
(br 161 (k 5 8 0x1194ad0d1b71d162a5a8228b4b8ea0b2722682c3c43535898a0af2a7aa60a29c9930d632d) (br 150 (k 4 6 0xa7abaa0c4c30d524cc1489986b1) (br 129 (k 5 9 0x4c53714e9bb6d67232a2945a7ad24caba8bc4c43522b1) (k 6 15 0x3fd1360c89d9cb1414565673c861a82c989848d2b43d868e84e936c3899fec96d86da26c946a0a22682aa53221ac326d631521f3f))))
(br 196
(br 161 (k 6 11 0x16914931e265a553235b62d246c4d194356244d1d4ad0d82cb44cd2b47e5aa8cfc86a6a829630f226b3917a596244d5f03) (k 6 15 0x1fe86b245d4a43d8ba75549422a532235231307d648e2a4a32948ea469424c922db22b59115635815448a9a47554a324cc141b58642922b1))
(br 201 (br 161 (k 6 11 0x58a27451595456a54922c0c74b4c1447d3b4ad236d94153d5d898992458d4fe0a215632d0a931caecd62682c3c53d8745d5d22f8d89ace26d6303) (br 129 (k 4 7 0x14f5cca7169a7899aea2f1359c86a5a42a2ab1) (k 7 15 0xc389b243fd92db1928d41431d52992468b986b11b61b65542c8228adb2cc9112891a16dbc18adb6f221fe61b6ece5e6963587f8eaa92660a58cb44d922579ff3f0994d9fe6189929cc389913c18959b66195713b3969829630f))) (br 161 (br 88 (k 5 11 0x96a4e8792943606c0a4496a0b6909948d74575225524e87a1a791221f5fe85) (br 130 (k 5 12 0x49d3f2675143c2d2d5a4eff24e8ea7553435524765256c7f489332d) (k 7 15 0x17748e3a94a83274d53f2528bc0c9a94f575515a6064d54523569999455455d5064f1311d93a7e87e0c868948d24899246cd54924ec729f0389cb44353b5753789a1e9aa7e4d6661353259eb491b1396d9c989861e5297f90d26656e8a2ccc748c764e89d64a295246aa2b48b2a9a25c8564da5532365a45c9fc7606db))) (br 71 (k 7 15 0x27cb35250d64899b24cf5492233d3246c4c5498e868991d48d818992361e79048cb51540e27670c94d475234993e8c9284994d89d2644c9e4a1618a4cb522db0579fec94762a4c923591524c867926a92665a23a57aa62b05) (k 7 11 0x226a5a0aa90dba2953032b2a5a0a8ea264dd867f90557c54a59622ae0b2d12945d13a2949b4aa221a6db2450a3505152998a86dcce7e21691b6c6da6b130ff31d524cc165a26e8b937d3c4ca7a6e89b6e067b))))))))))))))))
  · exact (br 90
(br 101
(br 89 (k 7 14 0x13f47d331ad092ec14d726b8612ee42358bb1ad0e89cb4908b23cc944391f151ae848e64388e9042f47912a70ea4851a429321845f47aa4ad102869fe0ee258d6851e4671613a90a40a3c92a25724fc49cea44a7653a6689a3c2bbfd0ea3) (br 84 (k 6 15 0x459264dad2b11e42ec8447c4c588f35b1fe2361aaaa7a9a8998ec8c49a463511e5d9266d0ba3ca267b23aa99ff0707b4d9ae88a0f15) (br 134 (br 138 (k 4 8 0x1367f9053a26ca71b4e36b2b4237422b71725) (br 61 (k 3 7 0x5b9dc8b204ad24c9b) (k 7 15 0x7f27439fe6b8d65ca74ad29c22d2b45d0e90a6c5188b1f536568b21151d389214688f28cad40cc426c8d9890c09295cfeea49e2228ce2569b4ae889984bb968b8a82ff47d35a592d4767e15a51bfc8f1af3f09c3515a6d939612b45d8b221a6e125864323))) (k 7 13 0x9b21d1311d29eff9f892a3aff989359184da647fc962a2127f5c4479265393a94ac31d2e2585278ecf48ed14918f683cd50321131909318793193883a74b99a9274d6aa4ed2717294cd67a4c63a4249d35e2a4c410ed635e4a88c568a22c2722a98d15532e4da2e4ad2631d5150317))))
(br 89
(br 131 (k 7 14 0x4cc54edb095448d212ad484485729b93540e124d49bc0e2629685ae5ae177217fcb49692d988d7b19ff5d07f9d4491ff675465b552624a6129087fa6eb0a53214ad494265b3d1211f52d2b66254d2140e1248dff251099b89ba99fe6bc5433a4ac84d74550917303be8813fea240ca34f64b1d) (br 136 (k 7 12 0x4b5351fe94a6a86cc44d95b4547492a6a8ea1ab91ae7fd9c2e60699a2a26cb9145aeae698a1c5c9744d95e5ca8e4e31d0d2564f0d43e97299c7e3b4b262b192d45e8a4b5fe35d254d66635d238aa3b3d14b86a6a9592d4753581b0e8f935476662b53151e4f13) (br 86 (k 7 14 0x13e158be478f62da564d444c364a11e7b16e26214d6af0f22e8d61746b929f4435462ea269ea6a4b51d40cc2268a35653d1764a041185153a95238a8cae4a85731cd69b0fa61d531d4571ad3623b6d61c9aa1b25212331046b44d5f57) (br 146 (k 7 15 0xaea6a870d6268de4759e44a5443a3446abc399fe30a7c4f8af27c7b1452921a754c4f233ca72e87b2429b29d0e29c4d4aa3c86a6a11eaf21c4aae67a22c9f23c43a14ee0f637abc86a42148e242dd51d47c16461454ea3895c950ae6b4d8ff21d592e498c5512a311228c5d2c846df43526289908874acb919c6b33c894a9092692b21295df49da5681a172131d15968be91ab94267a4263a99) (k 5 9 0x10f47d494fd2111e1ed0e084952242aa62359c536125730d0c24d8d667c742a6c21dc9b2250b35)))))
(br 107 (k 7 14 0x40d314fca7a5a8ec8cb08e242a244750f9fa4281a2e4fd312166a4d51f4316e994548e90943d0326335484f62f87b17e7e21f0d16f0345e46276a5c349da972115f1740c8523e2b251528b858c9d454fe1a112b144e0623cff8ac4421c9b525534fd2a26d254562e2dd4b2bc4ea6e0611e9b42d5307) (br 92 (k 8 15 0xf63aa6c8d09b4a8c6932bc50d4e639864a84f4f6c71751307f3d91a954d84da56954f44d94e24e953bd0d26ad23a9592d425278685910e3cc3499a1f3519f2b4844ce469899e9592a3c8b84a90ec745c959370319e98c864a9922e25a8493f93ab43a8da3c8b24a9261a21293c352145e4aa31319a912256a9a3c7f21d0f6790b28e7e1749fa65610af67a63452c33d4d467c96424c46d224cf8b92919e87a7e4dab449d2dc49249fa8a87a5a90c961a0da438fe98912a7274992549593ac326244a6e06df0899472d09b51a27278689fa3e35a674b4f513638a726c9899f1381c4443d4b4cd099a8ba943b09331d90921425338b898d2d211371359e0610f4cd094a903350998ec867a13c94a751f26289cad3f11f3fae25d52b2109b4aa962664289c0e5a24284a3b3545d2b109b38b290c0e4b07) (br 77 (k 7 14 0x45421d299889f4362adf2245487194aa64ec1c45952a31039196924612b238794503a1889a7d0331ca9218358fe4997c49946624355727e8ea629aaa489a7c3c92a52cd6c728689c0cf649c5d4b5134f4a38889317dbe27c8698e2647b3fd2a51a7b2527a35947118a87faa5032528f93a7fa560ead) (br 86 (br 87 (k 5 8 0x41d151be8894337d030d14e8389d234a789c0c1ec751ad1e23e264cb1c2993a9f) (k 7 15 0x24e819e53d0a70f69fa192d88867a3c8527c9d2dc896fa0f1324e8183c9464ac9d1743d034488f2231f11713989254b4a952d3349d039192b23e47a1b254462a2a50345e0ec307d9287da1a0f0911e519868f98e89a0eff)) (k 7 15 0x41d112dc40e6291839b3c89455bea18892348f83a2251c4c4ad3b2529d90d679128ac4c94a770f6fa4a2753d4a4714546fc760e20e88a4b2b4ec6b478a916c8b51a1c27a5117d155b90e1c48f83947091114961a4462e126988e2df0fc5350d2541e06af)))))))
(br 134
(br 74
(br 111 (k 7 13 0x9333c1ec9761a8cbb212b709d1318a9e46792ea94d83fc5489081145178a9129d2a5861fc3fc54618d26d25e12ad0add154d605755a43aa6b2d4ea423c8bb1ec5195a6d22e9784ae42a5212de264553743d1f84895c85372753f47d098ea16a7) (br 146 (k 7 13 0x40d2703fcab59ccc549391748e2b6913f93a060d229986ad1ec8f8a92428a439743e972a29d53b2d1fe47a17210ff908ad077569769b1ccd78a9e45396624e52e3e53a5d151ecb3568a72cd1e4ecbb5b8ad2ecb71e8b929cb33fd0f49cb08ee20adc9492d3f94e49ab4ab09) (br 91 (k 7 12 0x574569732d1e4c4c8509206ae93b4acbb9095924681b5d133fe2a23e3f94e8ececbb84d344b55d3e9165398644cff8a8bb84dd448c7b2253a54a124849b9ae899ff1520687a2709a6dac4b4a96b9fe618a2a7b4d84d843ea8249ca96194e0fe53ced6b1ae1229d7743) (k 8 15 0xc310f61a9c6791253acc4ba4eb914561a628e8c352e2627634ac78112b4d58745186aed649aa82acc4e2a247157f86b1bcb124ca7166b58f647d4687a6c3f9463d8a754b0c3fbfe1207a4bc253f5c8a922e61c9d031865494f2d1520492a4ea9b33691d2ca2ced2e1d4932a4f645ca29d4a6a8bb54753b22e87cd4da47c6b2c56709a18ff30c61c9d2d29a1a5754ba8a59c26c249d2d14e3587b48c972cd370915293bfc2066b2c47f24e124eae6aead))))
(br 86
(br 138
(br 101
(k 5 9 0x11f49c2349d5888d2c4d22aa96ff44c91a568987525d161d8539e47f4f9135d5529b)
(br 111 (k 5 11 0x9a95f1d4cf505371320611f36c9f4dcd6274d1354c6268fa4f09256af24e89bfd17) (br 91 (k 3 4 0x44d3d27a92b0caf) (br 181 (k 5 8 0x9eacf234fc4d626a29ff3745d2b0b1565fe98a4e4ed2352d0349e120ab694258725) (br 186 (k 4 9 0x9ba26879378b9fe9ea7e44e574d) (br 191 (k 6 11 0x4950345c4d5378f8db958554264ac34c527091a3e8b28d871326e48d3b92bfc44e6a53e561b6b353d2b29e4aaf) (br 196 (k 5 10 0x13156498d053f1869e93b59caa34ab236c6b5793d7f941898b14f6134d) (br 201 (k 6 11 0x52c7f2f72334b454dd3f2f2a7a133515f174ac514b89a46dde5599da62938b123e87b6dfe23edb2c58628d4b5661325) (k 7 15 0x3fdb689d349a9161b6c33fc9b2bd1e92eec89963b109b9da629395b57a125a509618b8ced4f60461d649a9869ba2f452831322e32f4b8f987092468fbfc849099ab2eafa689ad14ff49d132bc9ae04a6a4f094c762a3276bd9676968a9fa6eaf9134266a9587959c7fb6cb192e9c2c6a35150f706769fabe3fd13426465162e44d099aa579d)))))))))
(br 84 (k 6 12 0xa6c4c791fe34a8c55c8ba634d4451d898ff30d469ed145798625b133e89387513e5b1307b4da8cab6513d8494d4468a43d03b299424e84d16261d67a26cc35197528c899065b35) (k 8 15 0xff2523cc9c93a1f251254ad3f8183d8f35b5a49ecfe4e0db4d4fe1f452962c54b3fd1340e6e37cb0d0e521fe87ca494ad6c4a2f279e859d2cab8cb53e97232969da468ec0c2b74b5198f1309e6fc3c6fc9e6a56d5350d374f49bced0f40cff286ada7681c7431636a3ad2ced5fa6a866fc7e8a25d271949892e59a4693d2c1ff3b4a543308f250d31938b349e966f92ea31666792eb192c249494353e465068a2871328cb19a93b2c54b9284ba7e556246d9469f9633527693c94092589d4691752eb4a7f454e92342d2932c2228f5cd94505bea1a23450cf4ec6b37c4f32d11898b91a4c3519232cdb658cd4db2d)))
(br 62 (k 6 11 0x28a479be2c465889459aaa421725909e425d6e6fc2490a9a32c8f37d113a88a329610f68191e6fd34b4a7ea6c468a49c5bc0c6d9632d27f219294d4fc88cb66a9d) (br 58 (br 78 (k 6 15 0x2bc4928c7b2dc50a3c43b2cd7196290d4494cb37d358a9942c52544542149252c9a45ba2232d115095422cb7184df659040ee31b7c6130cf632d11369252dccb4452740e4643d4ba6a42b9) (k 6 11 0x2cd5224d34424a72e4934337c54a9acb16e479be65d846596e23cb784909455453c8c3250a337cb7849c41a552308f311)) (br 54 (k 6 14 0x2746514e8b821cbb8ac5c8b29d3acb02bcff46d3575174715091e4489d24ca129ca9658455cb7cb49034d53a4d53d5165b11) (k 8 15 0x12748612b48c20b93cc26ba0c3099691d4b5214ec944ea121fe87c252d29a288f69d92d1436cb14d41e4db2c64a88a7f454e89f99f25908b784914599865b8b74e884884accc24e96e8d518613125aca745e9a92a3596284cb6fc5451834ae4d73d96e09b610d5021ed110d4454d5120895988261c9445489508795cb7c35cff37d52539764d972cb0f2278d689946b728a548f31146954212a10d4b9224aa4447b1be6587ba29553a18493a1e11f4ad03a6ced0b90a7416e9714450996b09367b4e8e34505504b894453a38cb4a2a5b0992859a9e5893aa313ab714e62c834e8b32c4a14ae4abab2c53b7e2a5d28a16e65954a98a92740d0f24b212a5350cb35cf745117658b716ecb929bf154e88ab7e1265))))))
(br 86
(br 138
(br 127
(k 7 15 0x1bd3ba98be1475d254814d95e0db4d44507a4acc1474d2569283a222553a9faa49991d16733a689bd343493f338f835cdd332b699c4dbe4ed5b124a343c0c56647a3f3370487a66248c3ad6658514687a6695928c3494a32660edb167899338f8db5745750959e3e59a564a4ce22c7)
(br 87
(k 6 10 0x4cd6913ea31fc9d1b69592b36d0f54a3c1fcb79b93a812068b8a336c6b2cc8fa6a222cd4f27e4b452560d64dc4c87a2ea336e9a44d115ba4ac7)
(br 97
(br 146 (k 4 6 0x22e81937275b6638c4a2a3e31d1e84a6295) (br 131 (k 4 6 0x26695a635323c2f92b4cd1f37) (br 136 (k 4 8 0x45d2ba59626dc7d0f1b69eab695a6a8f) (br 181 (k 5 8 0x9590f639b68f11f9d26e93de4879526fa06a120731) (br 186 (k 4 8 0x18b54d372a6df089b1cdb4ad0fa6a3d31) (k 7 15 0x28aa9cac51d3754e3e87a56db1363589b95c5d0322e89a4645c95a2e9ad14a596f5316f275336da973707717d1652cf6448fe4196ec78f8a99355968b1f123594898fb1f3a23a20b6ca2d6495a6eafd2ef228c9d13641b1d4247ca9cac89a7a2e946124994247f4ab1c4755326b458fa6e4d54989a5687b6d1f4d))))))
(br 137 (k 5 14 0x4de6b4d31c4794236e3e1b663cd54926aa4a846b704b347e9a9b18eb732c4d93b07) (br 142 (k 5 9 0x26f1740c8f9423d91e408df444519fe6e40d4d32d11a2a6c1334d4d96ec7) (br 147 (k 4 7 0x3125537252dccb18333d175196311) (br 132 (k 5 10 0x26c534df8ba468386d516066523e26c9a97e0e8120e8fa3c4f536c7) (br 99 (k 0 0 0x0) (k 6 15 0x7b1b6cfab2a5d145c57b53d3b534dc8111f6da4695a3ca12cc59dac2763e5991f2532c24b453291e54d375150331)))))))))
(br 146
(br 132 (k 6 15 0x8f21e93a0e3d92e9522c2b24caea58a7b5d7f91e9493d2292a4a4146614299e2292a8f9aacc3089b4ba4ec70b1254ca11535255722c58f03) (br 150 (k 6 12 0x2147fa4e5c8a2bfd271a5312e50a312e29384542b324ec85ae88551a7a4ada4a2a4e98d4422907172854abaacc9245c8db4f48a61) (k 8 15 0x1729d9236195e95a167fa0f331b64a90737d86136db27d5e7fc3c57a768ec0c95a069fb272715f9a8b95b6a28e9865451d26d2a576b27fa4f7513343d27aeae24cd0f49c9b4ada4a0ae225c4ba57320745192a28962348db578cb6657231428971ec36d3d2c48a1a4710e8a3cca1493a0771195535724753a61a56d21b7710ca5c91d4e98695a88970ff4ba5485a4e8189b2e52a852488b1f4b10f69d02442a54f345)))
(br 154
(br 150 (br 88 (k 5 11 0xa6e048941d95514254dab90ea7d116408fa9b1be298fa850814d8d23e9722b98f09) (br 74 (k 6 11 0xda2a93aa8a826f1465b92eb2b7c409235cc241534fa6aca53543424a991894a4640a751d424a983912c311d44d0935943239138f9669b) (br 109 (k 6 12 0xdb4d41d8657d3d1d2e5230a2a6e639f4af898afd3d455c822cea94c8d868edd53b1365c8d218861936751a47d0543e9548d249134ec6d2b6a08754e8aab9474c25353b4a55241) (br 81 (k 4 7 0xa90541a8534b1d4a1a12549664fdd45797209) (br 137 (k 6 15 0x2a47547b174d5850732c8198f43212a0a66b30a94783eaa4c7b3a865982433cc729a8fba8895985d1f14362e065d511639666b0554f9431f6065990732d4319e948d4555498e41) (k 0 0 0x0)))))) (k 5 11 0x13f41d3b2a283c5c938ab997174ee7ead96667d146d93f2cccfa2aa2c2a62a919f09))
(br 150
(br 74
(k 7 14 0x28cda838aa6d9bc4b96e6d946df26452d274e8fe13d5752d27638df52db60d69d41e06c31b647d8e59bfc379166f87b25cdfbc8468fa6c475130d51f4e98e9891e1bc349d5fea908e9bc959b6df5c89f22d368513e8183a9623fd343a96235d0d8f09)
(br 66
(k 6 14 0xc72cc4d9723e90f4ad0341d0b48d1d2e6eadb18e4ad3e5986d2060608a59a3f85075710c4816d953130db22cc72a6eaa328a574a93e97284cf4349723ea12b1)
(br 178
(k 6 11 0x31d03102639fea90c4a1a226f82ccea49b6c95a071328d5242d11b8d14619fe5c86396799a283ab6c4f1743a9263691aa3549543e851b6cda61)
(br 42 (k 6 13 0x24914239b4b31850922651aa4223815056918e59e64ccad3d53684faf6659b6e247529a492b524274753e913a1a628f966db14989d2c61a8d5240e1345) (br 162 (br 132 (k 2 2 0x31d03) (br 84 (k 4 6 0x8191d0d6931313a2b92647cb33ab6ca3) (br 36 (k 3 6 0x1b659a06a69b435) (br 26 (k 3 5 0x349726d2043d) (br 30 (k 3 5 0x2ea9e6f9966d) (k 6 15 0x40cc388996a69b40d25c9878146531368619b6e24086d4769219185534da40911b8a9369544619365c8c41d4b930cda1b6d2a886225)))))) (k 5 8 0xdb690b331cdb8117136902490b91f5b6819666118f0907d89913278d26d946a9))))))
(k 7 15 0x16549d032167f8db5663e1166b24c432a4511ecb39991336e06222cf93d144093649d334a885255535110254845d722a9873349d034a903c292b12f172168fcfc9e97c6d9ec9f947271b689b0a4a69a9fc0e8a9d05ca146395465166958b89dd160709)))))
(br 138 (br 70 (k 6 11 0x1093fc2ce6e40aa67fc1c424d77f8e6478b335cff1ccf3250c321caa849027f94e3c91edf20e9296e899be23d5e37c7fc45255088b29d361275da1cff26d962c4b740d07495ae9d) (br 66 (k 6 11 0xaf1ccff32c9b20e92b5c4d5036b8be849424c8ff26cd7838536b2a2a624f4b123e12b3274d7929be95) (br 78 (k 7 15 0x47d1311d45d0254c1c28ca183a4a6f96ea71dc5194283186b395e1ed428912522d8e548a927c8b53a3c7f94e044a9e9ac35b946142aca3ac30c31cd4f133fe0e0d22a8b753b52c318e9fbfe4a951625395e30caf15ea75191e3da6c49d13438b129c47aa5364844caa5fecb1239aa7e90a0608ba6aa4b16590345cff8392118653a0e91c5d032be4ad7) (k 6 10 0x30ca728a47b5c4249b30e6e26d09536a62a699976b37f9af072123fcc7424ba10784accd796a7a09b3d3cc94a6858a12899cc8f3fcda9e89b2066dc248754c8123d4edf)))) (br 144 (k 6 10 0xcb23c99196a329a4cc1c6ba063511441d231ec975b86197307479469514d9f9474516e57d178390748ec335) (br 150 (k 5 9 0x14528a351be5b946954d431d5f4ee6a0fb072069a8e6df2dd2ab91352a5865796e51b5ccb) (k 7 15 0x10747c52e2e959b6b914654b2c5b8952a69a4d4db0db4da8825d2a92cacc745ed23feb62dccb9f85355f4ec998fae53542d1332cf631c4dca792b6ccb1965bcd6473315d6393d52c9531ca31be889b67e1e48708f1cd725ba552e4d6472703b9b6ba92ab91b6af2dcfe132b929cb72d8da2dd8e54911264a6b7c4bade8b03)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, false), (83, false), (98, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, false), (83, false), (98, false), (89, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, false), (108, false), (104, false), (94, false), (98, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, false), (108, false), (104, false), (94, false), (98, false)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1.main
