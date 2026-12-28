import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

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
    ClosedState 116 238 (0x1080084000000000000000000000000000, 0x57c770000000000000000000000000000) ∧
    ClosedState 116 238 (0x4080084000000000000000000000000000, 0x157c770000000000000000000000000000) ∧
    ClosedState 116 238 (0x80084000000000000000000000000000, 0x557c770000000000000000000000000000) ∧
    ClosedState 116 238 (0x80081000000000000000000000000000, 0x557c774000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 153
(br 129
(br 146 (br 147 (k 4 10 0x564d1334db54591aa97d9c9929d) (br 133 (k 6 12 0x2b2a72ceeeafadf430569935f2eb6fa1afc355469e9b65f851afcd13253a2fc41564db608bf29d5766d3c17ec999da755f0628cb5ba8d532555aca7a3259b370bf29d8229d9ad7) (k 7 15 0x24cd7274559664e92e2cd8e5788e2a8d73192f3a91253d449b9066b9fc35d394688eaac51265262b5312394d57cab2a82fd566b9b693318db3a89d56ca315e5193a8f4dcd73f86dafd372b683448ab2f697a9edb56d4f43))) (k 7 15 0xd7858feaf952a8c75554e52d49d2f29a6aa8a9c941555393562a42d414f53927b5f8882fcd72ce1711969554e4d94f64f370a0a9a9fad663d655aede334bd31cd72fc66b66bf1d9ea5e1b29ccf64f430a7aa6b2a7b115ac6898f4d48e165494b4f686a8a4f31))
(br 109
(br 143 (k 7 15 0x6bd7c63d4459aa49127d27125afa4f550893454f2fcc7a18449fc8b31eb628d662cf3e30464b34a931ee628693966c1334d657d512a5a350e377b127608814c4a34f89f66952304a9545436bd24638c327cc75ecfeb685398f512cd461fd6f31e861929ca867f608ad9675114e5997d3b22d5371) (br 158 (k 4 7 0x14f4356d4f35c6bd242cd5b6ba9f53) (br 161 (br 146 (br 159 (k 2 2 0x29cd7) (br 164 (k 3 6 0x51c9f49ccd35d39) (k 6 15 0x14e23da2a79666b97e9cdc42bd4e85a4e46af44ea16539665ff0464aaa969734b49f556e3ad29e599ae5fe8c2bd0a4ba7293e645dd5f556e6a79665fe3ca78cd648bf6ba3a93a7385))) (k 2 2 0x4a53f)) (k 6 14 0x7f22c9747b265aa5f25524a9216a8a4e92acc2bcb5a8a1693a62a4952bf15f60a16a89615497e56d5192b5c29c55d6a66c2e4b4f))))
(br 159 (k 6 10 0x28c9ec1d5b152d74bc29e8683a6e29c554547f5e98ec316b4ed4351a7a56d6b4ee5eb326f2305498f3da193d598bd44466a8651a7aa70e69eace6f0b) (br 169 (k 6 11 0xc72a50723c8da9cd74dd4f23e9ba0e545275e96b56c41c6d8ec31824aab697a7a47d8b53d5b4dcada773d4e8a92dd4e22d26b30a3a7a6baf43256ed1146aca7ab39b9254dd3d3369f0b) (br 99 (k 6 13 0x97c7cbf53d232cd0b4c42dc7f2a55156d4328649afe362dd5149c8f9b266d568dd0d732863baa35b6185455b49e3e92a869d24d662fd3d17f4385d245257ea7a8625f1b344a4ace3f7b) (k 7 15 0x2e4bf17e9ec2c30636ab17e97a7a88a528e8a1ada93d34a6c4441d314dd1f5b91f3f8ab24a838777ba1dc5864f85bdc64614f372fc2d3719ba7a8b0aaae6c5dc66f7b85b445497e2be5e45493a8650d4e85a8d9126f59286858b749afd2f2826a94a49aa446a2a54a4eafa4acc61a46598b3858a7454d91830b15eacaac939276095ec310b47ca75652f60ace92bd))))))
(br 108
(br 129 (br 140 (k 6 10 0x2f4c724cbf27a9fa7693a6f430cd4f54e15b3da18ad5045154656a2ac95f93d6bc6c649865c89b98e61d9d3d5ea3adf19246a9a5ea3ac1) (br 134 (k 3 5 0xb6947a1a4f2f246df) (br 155 (k 5 8 0x16d50d2f54485abf155646f9822fc9b85c8c55aba61a7b27) (k 7 15 0x22a5a94d37d4fa8abf1d2a2b1a8f2f0bd506368a94f0a5ab69a3257f8da2a13f4b53e22bf0bf8db5e1629b1b4bea331056a5f3d5fc9c14e5c97f851c48117ed12f5518e852b3567546222e6a5d353d2969ec46624765e11d2f55a2ae365191e1ad5b5fcf64f43)))) (br 133 (k 6 10 0x2ac8326c8fa6ea32ba8da86bf0c151a36879bf67236418a35b9bf53296669566f91146d275fb444c68626c953466f3f08dcc5115f89528cbf5668628d1128b1b50ca1aae3ec7) (br 141 (k 7 14 0xa72fc8e91f50c91c1ea6a308ad4c7749d46831468b14e51cfc98a0e9e93d4c67e4c48f35ca6aeb432c33d41ea69b2868e9ae98a7a9faac15abd1ed5e6f96e5f85ea533d29b1941d1f618b8c7d314f414f3d336873f55b4448e629e854cc324e7e55cf4a364d273368627b4959d7e22a4f64ea314da4aae3ec7) (br 85 (k 4 8 0x17b0a3bdc342f5238f4fcb1a229f982d131cd7) (k 8 15 0x9d6495e669572bd6349d7e26d6a252815cc342fcd683907a5883474ad4d85e1ac9bcb94b26cfe26d4e8faf421a98e0d36c723293893cbd0737e1a35d379f8c94a4605518eaca468991d59226c31d2d674fe5281112839365f9b463d7b59d3fa587628cbf4d951184c115e4da446717c7520cd6bda1849c6bad90f3d84bc749143e964dd0da213d254a34dd0d1f63b0c47ef6b38aba4eb750e1a2fd1f4f9432fd1f63a7f3b)))))
(br 133
(br 155
(br 129 (br 102 (k 4 6 0x64a9ca186d56aaa286a31b592bf14e4997ed7) (k 7 15 0x14ebf2224897eacb44bd354529322b2a1acc14b253595aa1afd9225ac95053d5c96a0ea4f8fe539932551d435e89191249afdaaa31aa13e56afcc951a740e6c1a55595994e5582753e2b91e5690eb30913273e9fa9d4609f5191f9f22bb71566749d7e4b549454d7a5b04609aaa9)) (k 7 14 0x2dc47da26bd4cbd119609525758352ca92d57a4555d2a54ba4a8c10e8691891a7acb49819a9f6096acb0c965aa44755288a9d46152a3558a72aca34d89b222a72ad1628c51b04a90c9609cc39d653d59cfc2accb2ce7e68860c7555a48c9556a727))
(br 143
(br 99 (br 89 (k 4 8 0x28d875eccb1cc51a7a7515aa3a74a3a8693) (br 73 (k 5 9 0x27b5527d1d11b5bd633a9228e9dca3a3aa19aca1ac6a393e8e99abf) (br 85 (k 5 9 0x237630aad751bafa4e2237ba3911b1a8c2776314eba60d59a4adf43) (k 7 15 0x1425a9525f98c3314c318d614cfe5bd4cb7ac7231cc275961dca6575271dc57543a395a48aaa8ea25710c665d9d7e0863d856cfd74cd0fa971cca9c9c334736ceceb5a8f8735a8c27a53a98e65f8531ad4691a2ca1946db)))) (k 6 10 0xdb444514915ed531b1832716697153608a9a5864aa63632ca70d55391b5ae92a1aa6c6a314646ca349db6598ad3055b24a9ec6d2768ad48da4e49db6cd))
(br 140
(br 102 (k 6 13 0x10354cd136ca0ae6688a1a54a54567e6da9c4fd4e6d95663d6c92a774f2823e9dc4952d48e068d9a2bf18e52a822873f5ee3abcb2c81952d7) (br 99 (br 89 (k 5 10 0x4754716756d928796f19303a1a7e28d7ba39ac8ec8c9d) (k 7 15 0x8ec0c9348c4c68e206988f6c9a8d5b58e7691afc2dcbd21ece5051d4fe7a49523ac889275466d89b1bc9f21c7b2acdb09ddfd8b63d5b24a6da63771464dd9e06aeade6b24d7f430931b69ea247fa190f474d643c931fe62cb)) (k 8 14 0x14364acc56a36b92ac53d7adb166d529a4c4c9ad6d3aee6713e864ee9e61d6b286a0d7e3691afc9f94316665cfe461a2bf9d8a1a7f610bd4f4dba19666597e812465a36cd113dae9b70f5bc515aabea829ecfc28e862e4bf8dc0c9398aa44feb210f4fd16a7056a1e0687accb7b38358a6a197a54a9c8e91da1947475439fa1eb327ecb51865a8cb36d82ce7691c0c2447d48e06b1a8d7ec117a6a9924596e30526558bd14d460bd51927435cc4592e3d92655d6cd62f4ee1a2a4acebd304c9478c9344ab2dd3627b3f3449eaf596df)))
(br 146
(br 102 (k 6 11 0x8da1f4328687a9cbf0c99da7a2aca35a4c9146b7ad25aafe8650d3d4b54e6bc0c46d4e60b6c32e7691a8e24c8eb2e86c7) (br 111 (k 6 10 0xa1a8ca9abb3d167438cb2dc932ac8b9eb4413f4311ebdba9aa192a324c9bb3ab29ec0c4f59626c932aca315d4dcf686c7) (br 99 (k 7 14 0x10324d2324e9d8a391b2cab8e6b78d1d64d1cf42b606a2a8caca7a5311d81aba4bb6d6b4dd0c4c92628691d9c934392740e7a276a9a1ea3d9c56a7b4351acc2756622ba364cc9967032771b13b4f5315de06b5abb275182cd925693a4fc0dab64c51eba36cab81c6e869182b676b3ab7035cc47606b7d0d2344947474a3a7d26bf) (br 96 (k 6 11 0x4ee064ba4eb321ea72accb19643c9d49d665389da5a93a86b329e06a314665a868da0693b6c50d230c9a1cb42b51655cee06192a1a9e8da4703518c9475475ce4ebf) (br 90 (k 6 10 0x9ea4ea3946bd27c2f6abd3e1e8da8693b6cc0b26b7a3693b442b53d4eda228cdb6a91d2457a2fdaf03) (k 6 15 0xbd244ab875a7a464ea4eb3192b935453a9e93b6cab0ac9677b9da9aa8a7a988c92b6cebbad69193ba78632cc9f091266fe44b26c7ad6bba9e6729eb393e86bf))))))
(br 161
(br 152 (k 6 15 0x9fab5614f4a995f5468ab682de8b716357f35d0fb2a821af655067a5c56f35d4157c63c3e9b1b09527aa527eb32fcd5638aea5b65355824b5654f56b1114ba49be2ccbf639a2a9c8cb3a7f29) (k 7 13 0x59ca0abe28ccd2fc4d966c717adf8194b57c8dc0da228cc723ccb6d8c0d54d121f9152c68d7e7f1d1a233567638d72ccbf28c972aeb1b1e071104d97ec72ccdb52c66c0e232d1b6639bea28c9107634767f29))
(br 164 (k 6 12 0x43c51cad2654d548bf639bf1d0b36594632dbf2717e6b97b2d12d2bb650a3889325ec54d5515821466db2c889aa49946b32fd8e35ca6a9c93548a9a076728caad2dbf31) (br 167 (k 6 11 0x36c889bea6cfc2ce7e6d8df81c75154ec28d11a59266daa637d6b9f9115ad4d48e064fd03206df3090f25ca3575534fc2d4a388a46a6c0ca9a069fb7ceb31) (br 170 (k 7 14 0x40c43cdf40cdba5a8e2c6cb2cd5b9fc7481a7f270bf889af2d16a6d98e59ca446d0f49a46a9966938cb2ce7e59d3d36c64d3f1aece9eaccbf6382ccab88b44bf31e064b865926c740cbf51851b24d52dcc732dbf31) (br 173 (k 6 13 0x444df1966fcfd4705fc0cc78ea7f1b4ed2754c4f5619f923a593f8d91b17e6db06064b88348c5c9924f97e6d983032cc8da4d5224d032cf2327ab32fd8e59d3d52dbf31) (br 107 (k 5 9 0x2ce5bcd50fea9306a71b236af903a3c74a5ca523) (br 101 (k 6 11 0x9dc6c59c9c59c7751a5ad1926598b0d9d154b527b1cfc9dd4c8a864aff538da1e91a4e28c9313d8da238313dae8a324ebfa354e7f31) (k 7 15 0xd136d5f1bea6ac73f8e8df27ea2c6d3b94a5a54c49906d116adb193032073b18364ae33f27d470939fc3e6291828f119fa9b3143d5355d3b29b294752359d9c4ed2751e365ba2252d23296afa469398e6b2be9351e62bf))))))))))))
(br 143
(br 145
(k 7 14 0x25e4a97e45a7445a4c4653945b862a28c986c632b5d43567c9830ac68693ecddbf5625f7155563a9896c3b2c45b0c598548fe4bd398cb2c9ca6e97dad7b2d67b10d4488d2dd3a53ceec62ccbd1663a926c7c3a8c50d4618b32d435496d544cb50d6aa38681fd52a32d57a689874b)
(br 141
(br 109 (k 7 12 0xc103aa658eb917360aac49986a524ea1aa66186fe8693aad829d2323891a4e54ba19473264e2732719d1920ccb63a8ca708929c93518a359f6249d19cf8d7326f6294ab63b34519474e4d73f96f52ccd54e8693ad4419ae35522106659436ba8cab31cfe5cd531cd3a07f61dae48a8c8353865906a1a5f3951d26a9) (br 104 (k 5 10 0x409aa52ab494ce4912f4c91438892fbd911b895d68d731cd439497aab0ee4bd825f99ac3) (br 94 (k 6 12 0x1225a98e6314c15a872e54ea31466b1824896a6b9cc518e68b0509fcc751a0c28d825a94ec307f4bd82305120ba439fd525396aab) (br 99 (br 85 (br 184 (k 2 2 0x5d4bf) (k 6 15 0xa4d3497ac6b5986b9a87115049eca44c94254eb41e99a4b9522dd19308d63aa2a3fe8ca6a2294e6450ca6d267256e3ca0902296ca57e2294e1449d4388943a0a537b)) (k 7 13 0x5f95283106294a75316e3fd0c50d5f4bc52d1cc195d97decc1a5f712aaa395a48d4c218f76744829471234d73920c4694a4cafccb4ea8c9c89633922299525f851a7b395559693048a270a3f8b746491498b92849d286ad418a1b34bec3)) (k 3 4 0x295155145c982d5)))))
(br 109 (k 8 14 0x83a23530fe46b0c11353398548c6299062d557431ccce0e641a7cc304e9225490e8639aacff27083448574c344b2d194f4532ce861135551d19a985a8ff5113d3fd0c83b0a1fe86c114f5cd43609865ea341fe0e9e996a78cb448c935c9153aa43ba7b27a5a8c419864bd7ba995328e765453b28444a3227e9eb98934ed7e19c7f1ec9f2fdee8650c7354cc322c9f13e19aa63991651dec7525297a86c5b06bdae6a9a4f2617f27b6be18632ad192fef6c9d0ca1a8cc317ba19875b13b44a8e64a3353938c319351cef0ec7) (br 157 (k 6 15 0x255933d90615a5a98d0e46471518a3338e69d13a6b0833356730a7aa98c9b1d4689232519528b021d0c831ccb328d533353d4e86690c8b14c7317a8364ca354d13272a651d2c54859e1d46a7) (br 165 (k 6 10 0x16b0d3442a6d14356a608912d55324d52141a4d0d0d64c5ab0d53938d52f55364c2fd5283c3546cb) (br 147 (k 5 12 0x6396a548c754d0d66929c88cd21eea31d0d5fa7acb1963da8c868a92f50db58c761aacb3) (br 101 (k 6 15 0x10d0bfcbc96aab63ae92f4b53958e92344bf86aa625ed9b06c5b4ebfabfa354cbfaa637db8dbafe4fac75d43553d5b1c5d58ec1e4c4a59ac1aea2b563979412f5295367b6f) (k 3 6 0xabb1ab651b1d93))))))))
(br 138
(br 145
(br 146 (k 7 13 0x59a8d3f146c7065cfc1fee294cdd45648bf56d594de726b965aad444c951649a3890b353cd75199632cd79799a5fadc979ae0df9b98e9fa769cdc59255d534ed4f5252fb29672fd2f6a99a40d49514d74beb319) (br 134 (k 5 10 0xfe49a8cb897a31cb52a4d794992cb19abab7cb1941649af2f2c6649aed5) (br 164 (k 5 10 0x159167b1ae2bf9af411ae9cb542fcaf37ccd65d278e8a9334bf59e822a2a3505ab37) (k 7 15 0x2b656cb8d4da164953236ca6ace55d197592b6aca7ea8cec2fcd781a7e63d0481aa69fd14506a66892f30539136c5916ada77412765fa5ed528abd8195d37ebdd5d6b171abadab5ac64aa8b833367f372075527e4fcb3ced372a741516334f))))
(br 129
(br 140 (k 7 11 0x2f5af5f5055907559a9e4e52d5f9254e5414482cd93252b69f8bf56e9e2fe833953cec4f672969312ce6dce5579dd1c54d3b51d9228d752fccdb89612b739a085997aa32fdab37059ea6c951c306cf6553a826a85e94f3b56d415f9af1b) (br 84 (k 6 10 0x46d2f4ed2d565410bd3565f372769b8c93556d97c341899ca9d922c2a7b8847a9cc1b2a82b692731) (br 175 (k 5 11 0x444df4dcdd3b4f45ad5b6bae63045797ec92f45fb566ea78bf53c2d5375b5be77254751b) (k 7 15 0x29d7ea7c94504815769ebcb16b9ac253cad92cbd1d46c218feab8ce30dbf37282a9a9ea5a8e4f65e9d9530c3649665f8c94e9395799b2f9ba1a2726fdf4649a36598d444dafa2fccd46ab211a60d7164cbe6e868a12d48d546636d))))
(br 141 (br 99 (k 5 12 0x4bd2523b3d23a1fc6b28c9398a4a8cb2cbfaf2adace9eb2692ae6988a65cd26bf) (br 109 (k 6 10 0xc94f4d12bccd2d42daa998a4e92844926a933632cb15e5a952bf14154ada98a3292b5cafa32304c92fc9d29c935499a1ab512a56b07) (k 7 15 0x4656156c519273123b3d1278e9ab491935309fa76cb29cd72fe6283a4a5767a17353a8d63b38b1ced47196d527a93c769220eaf2dc4f5525a9becb09e95ea7b38c9246e62860ea330ea6bd0418e6af2a5925e96e5f85493ac910666add96354814452627e5fc750755986d1))) (br 157 (k 6 10 0xada9cc104ea8d825ac1cbf116418e62f7531cd8e6f919225271aca95180dd3f54936a337d4ecb20e53854a0d6328ca765aac57a4e519275a95223ca34954e1be63c645ea526a993272dca929d96b3) (k 8 15 0x63e4d7b0a92f5066b94eb98a761cfc578a95b51964e7ebdacc9caae6388c88b31d96b58914e65f5b192aadce7f530bddcd661aa60cfd7b27e60b1eb74727e86aa76309320cc39fa3292aa628e5f070c358c832fc1d55e54aceb7272cead89eaaac9a7eb1cb60e136a8c1cbf56d0d97a4e126b9a2230511a9cdd3d152b6aa260cc42a73754936a30a0cfd5354af64756ea8c1c98a1a36d0d51cbd276584356a60b2d874b)))))
(br 148
(br 109
(br 83 (k 6 9 0x27e7f5a8b54b8b551d0c51d1d24ac9a1abc51b1aa2aba254b583945254b598aa425e7e2a5464595e9b) (br 73 (k 6 11 0x14f51c92a7b3f0a39fd0ca191651c1c2ce7ecbabeae8a383a1a87d8c16a57c3e1aa1a7e50e7b4b0cb20e8623d5d9ea628397f1b) (br 152 (k 0 0 0x0) (br 63 (k 5 11 0x594b551686afd9c4467e8db5d5d08fa19ae65c34ad8adcfd2fa1c949f8cb8dab707) (br 84 (k 4 6 0x145255650b56745d3050289) (br 147 (k 2 2 0x15d1470d) (br 77 (k 4 5 0x2bc9dcf50718e4b8c751d47432874b) (k 6 15 0x41caf31d2506395e4ba259721ab655525a38a3166af31cae25471224c2334c1a8ea331caf3a8c718cd611e35966af31c8e25ccd28ea331cab43))))))))
(br 141 (k 7 12 0x40b62b0cf449cc42359a56d432c6b699b5a68661d9c54d767a25e932fe6230cab3360ed10d192a6224e50d4f3f9e8a32fd2f52d3d24a6fcc6babd065d9e7a247255f8cd2fc9ca3ab3cf68621eb8d6cbf50e62c7) (br 157 (k 6 9 0x434c73453f24a2a4c98692743cc968886d6d4f515259f8a296aa950cb753b2c869829f892b1d3f6595689) (br 145 (k 6 12 0x254cd2fc63aba3367e938b531d0f5fece5fb2c32e1b4b18e57a6c28693b2c7b26ca1a4f4b5ee1a2870d515259f97b24d8ea32b23590e5f94628cea22ccb56d4eb3) (br 89 (k 4 8 0x1573f4344fd8e2d8e693946cb196a7) (k 7 15 0x54cfc9f49c5a91d105a33726ebd4c42c3515a99a24c9d54893274a95b965afa4f0d041cbf2555f7b37e1a2bece26e7e29c9b5e95b5ed8e304b50819ea62a915a64952df0c12a67e9f16a54af45ac3459d5a8e8ad27d394767ec726e86c9d961366593f0d12644aa427286cfd96bd31d4603fcfd9a5aa4e5192acb2a46194ebd04e51d56e7a98b2e7ec711d4e5554994e13d3f31ca761c355743))))))
(br 158
(br 73 (k 6 10 0x4b497a6f110dba1a07250cba6a8319052aa4a11a499a693988a831b0da1b55e4b8cb6f952234a92dd46a28cb26cb70818eaa4a55a865aa4b330e1ea7) (br 68 (k 7 12 0x52b4468883a11a251284811a55929a40afa52a645264e97a6e96a33410db97a6e51e4a96c448da76458f65a8bf554d74d9462d4d72fd5616a4e9bed12f4a928d9623255937032f5861531b1035aad31d49440c65b6a7) (br 63 (k 7 15 0x2752d49c4fd275496a6faa65e98663d0c4ea8c284a94ea92ab13f6595611da8abd31284812a4b55e8bd13a54b2cab09553b0da226c7732d8f1b21e4fd4746d4392883c450f96943938a9286a32bc5496b1b02bcc3b3c6d075263a88a6296d2d4edb18e5a8b930c814d89b3466e6b84c8ab22dbe4b94654af450da254ad45193a5ab5c92a32cd14666b0d4f03) (br 58 (k 6 14 0x43d1b4654abeb44a11a4812646d94f63b246da06a5a729b90396a371124e88a365099341192618b640dbe44569668cd32cdf2cd03518af3361e23c2870368a6c4595651add6aa7) (br 53 (k 6 9 0x2d287946cd0bd3360665b7c6d8992849531936af0d2408cb46d1152a824454108763a9572445414c8c727cdb32d929d) (br 48 (k 6 12 0xa5204692646391b4b5276d99654b244aaab4123696c44344b31928eb6d5e32cbd2aca32cdbe1865f8f2409a28d1549b466061036525552a7) (br 43 (k 7 15 0x28c68992cb2a4b31673b52c9390e504a54469a9db6c444999c9af030a3204a15ea923d842aa50619aa34585496abd658a9b2c8368943296a320db6598af6188ca871d1438ed1d5517a5f99a83172618a95eb5e06a7) (k 8 14 0x23449d335932481192d123681c445353252992408a5205591866daaa2cb25a2508a4c9c8dcbd2d466824b5258886fa36d15046db24a08e29924a8dc44376f13252887a36a5565a21b661b44416490250a8288d6c649023248140d424668246d5f88d1c6897e6b97a28a5261ea933445aa6b565898942a4af4116a98d8cba1cfd4646d562a4b55984fd464b916c6aa454936b523aaf6d868a32af619552f48ea72aa9ae56a8c928aac2acaaa94b6911d2b49f5e9ae5f9874501e94a42b45362049f2f52d54ad606a7))))))))
(k 7 14 0x23ab1a4aad9314b51d9fb6d4b23292ceca799a44a726f90d4c53f4ed2d2726dd149c982acd94a58c94f979435049fa8b198e93750d5188c0c594bf41d3957632a0a7e2c29dc655b5053fa2aaa8e8d55957f2fcd7978c12d4a33341a3432fd5e5ab6e4b1b))))))))
  · exact (br 108
(br 129
(br 111 (br 85 (k 5 9 0x476629cd0c8acdd2f14e264bd30cb529d2a51d0b1aca7669834e65f2b) (br 97 (k 5 8 0x26c5ed4b9b89d8991ea32be28e3a28c9788ae4bd) (k 6 15 0x978994ab153643a9cd133421c43a6d3eb90c54fad40c64cb1487539a29304ea1d724693264a8c21d365092e3d93e12a9aa6d5251b1c42d46bd17a669a28b))) (br 136 (br 83 (k 5 11 0x669441f8bf4dd31a1aac874bc534ab9590e98a72979ec97a8c97b0e8f2a299) (k 7 15 0x334b1255866892f4c4c362aac214d155ae411eab258872c4cd3aad42a31361a8c5a9169f18a58972d709b4c89799a4acad862749730d72c70136b58598b4b49d43989275566e9795d52e569a9279c9434dd274d6a2bf)) (k 7 14 0x2d63aaecc5354dd1949caa96a8a91d4652726e2aa7f15518b52e4f6256baa64285331d5548ca4f4756d1542919475274549947ce429ca12f4b531cf24e88e9e49ca753f518a31ad434dc35adebf5ac55ced2b338c331ca33889943c5953d7350d134acf622a994e50a1865fa766729c5597e61d8c792751f2f)))
(br 133
(k 7 14 0xd70a5afcb7315331114b4fe235d296aba7eb513f5b85ad2d7f07111596ba52d3f5ad0c2a2466629ac756355451c8e869592b839294d4c926c4dcacaa8a2adca964a571303aae4a9264bd32546459270796b7c2c4a1649ae44dbe37d3f4ed294de0f151115595b20eae2231f519bf27)
(br 137 (br 135 (k 6 10 0x24c1635b1326b5b8a9a96b7618b14753549ce45bd0c65cb556d6e2658e62d2b6195b4ad272f11d6187f129ada6d6e5a97a2f4a14595213245952c7314c32d526df) (br 138 (k 6 10 0x19294a5a46db4c4aa45acd419e724189cdad4f30d926badc54d6f5784c97a9add4af4b58e28ec72f139262c95b98a5796a5ea6adf) (k 8 15 0x14311626387a89754e888dd4ea4a52f44485aa8b728e6b390754d4af9c90a2be222aa9ace65f6f1835bc91aa9ae64851b0ab525f559cd5c5789ace58e055557394cb1e862bcc79785aaac9ca2d47631353275558cd5cac316dec988a3e244c9a191d11da8947325594eeda5ae877523a94a23a523a6954394a22b527695aa653e53550b3adaa3e1d465baf256d6fa78b768cd6734b28630cb59795917b712871d2d3359cd1422275aa93164a562a311474bd1865b942284a9948a92bd0e5ecd42890e2b72954d2f3a9299a97b551865197ab59c8aca6aadce68adf))) (br 145 (k 7 13 0x132b8a52a6adc95906df41c50ca8a6b4b1bea19523ddac5b95253a6aa1cee5a4bcdf8a8c1afd3793a8c958a337e5a8aa1e8b1be838589172d455469304a593434bcd72869bc9c97c5546324d730e0e9b) (br 157 (k 1 1 0x12f) (br 149 (br 97 (k 7 15 0x87d2d2d2c4bf2eaa2a6a265294d59a129228ea5ead5454d56249caf5fce487a8b2f12da598e29b399f85ba64b1aad4d93c4418a9d284af2f4b91425c99a39aac87cbc55a54d6a389fa1e8b1cd634183bd2cb722c952d536df1399f9bf07) (k 6 12 0x18f1105ac45294d59a5f962978bf5bce4316225a9a25bc9c334954bc2d67f2951e86b186b25a9ca6a4ca3a94b3506df)) (k 6 13 0x10706fd8cc720d3f558f637d36262c9246972d27e8385155f0768a3e47c9b63ce431f4b56cc6b584b4a155a968f1ac9bbd8cba6c836395ba9a7f2705365e5baa28f20cf62c4954da970f)))))))
(br 129
(br 138
(br 140 (k 5 8 0x132c4af453d46c9146a7a8e9fd0535146345415798ed51aaa099a649a2df) (br 104 (k 5 9 0x192aaa7298aa285c946fc8c648a2ce525bdadb2f) (br 100 (br 152 (k 4 7 0x14e58aa4c542c53d4662c94df) (br 156 (k 4 6 0x1326fa6ca9159bd8dfb6cbcaf8ff25) (k 5 15 0xa295f48ad2aca8c9931d36468a331d378598b2524b5737c4e9532f))) (k 4 5 0x1532f4949aa16619aea3))))
(br 98
(br 140 (k 6 11 0xa7274bf292a54c848a646d588a75cb34c7122324a94a896c453524cc72a4af30d9adf152579bed5) (br 100 (k 4 5 0x3cb7d111be9d1be599aaa9) (k 7 15 0x12d2d4db2a52f2c44b5324952d6f8494a730ea2915784b6264aa5edf2bd81132408d3754e8a4a84b10a3d4656546869fa6e9793f9288130c95a9f4796a929914e6fae59a1479693a990e24ca84b12249aae56b11)))
(br 133 (br 136 (br 102 (k 5 15 0xd153d371dd5649ae4db162b4a9c8ea8cc92d45894a5ab5cc70c75592641946bf) (k 6 12 0x92a9cb12cd9224a53cdd7f2d24e2652596b1cdf18e6fda4baa5a2fcd1b492b474d74b51213e95a3abf35d322744f9af2d5cad4555274757e6d8afaae93c958e589bf51)) (k 7 13 0x27ea0a76a7c65351925acc51d1725098e0a55f96263d44b523d316892d0a396a8a5153b4105f8aaa396cc593251194d9195e96a4d4c7668cd2a4c72f592574b552ccd68b7c292549bf2d648a937d5d6896ad5)) (br 88 (br 173 (k 4 6 0x11119b25147466725496ad5) (k 8 15 0x14528ccd24a51a226a9fc88952519aa9314688a9c8c9395d65a938bd979322a4d12d5aa57c992ae23471352d51349e723265e2a4b56a8ab88866c945fc4448952d5a8e5c2d54697a22334a349e4a244a92d5ab8d0999c8b5889196a86aa226b986a32449d334a9a8e0c262a396a324c8d15d55d2d5aa26d314653588a4e494275865ea8ca9464cd3445fc445ca468c9a254b56a37925e92947888a92d5ab6f2a2546222a5ab65)) (k 5 9 0x4c51d1196499a68b7c6fd3464952688df4d6333914164a62505a32f0cdb4b1a5196b11)))))
(br 111
(br 138
(k 6 10 0x1399a9aa4c8b32650b2257b1316eb68af56e829892d49e16c91394dd2f0cb9bb26272919642e8232e5226b134bda32328e2449f196c93464719)
(br 133 (br 147 (k 4 7 0x4a9464a54566b2cac99a5497264a632b) (br 162 (k 4 7 0x9699ac52dcbd28292a9298b24a1) (br 165 (k 5 10 0x2871d48d07054d849389b0a28cb527cc524c64aab134d8c9a18c924e0f2d) (br 150 (br 100 (k 6 15 0xc70a76cd6355d53b3afe839614c4a92968691a8ca9a2295a7f8328e98a83593345b95255652aca2250e6313) (k 5 9 0x838832e6565053555e2711524137434fd7329286564cda3a57190bd8ca822c7434fe52a9)) (k 6 12 0x2f4c74750ea9135acd4498a4647652b5126a89746b0a7225524e96aa32225494264a543265220d439592b32e46cd))))) (br 98 (k 6 12 0x2226484a53632b24335526197b19a1aa6cb2622a63288864a545d4bc88b358650cc394cac5052d4a5928c97249c8c2763296a5e9492954a222a52ab325664898ca4c987a8b13) (k 7 15 0x1114b46899296d0d2b1469794266992498a9324d160cc327e968b593d0c25ed14668763064cfe8693a1f5b659664dd0732cc32ce460b54d6c7395449fd0c65a6ca1d2d0f48c4e55143d3a5a99ac313943e5eb395897a742e489264c94e850c694eae4cd3264a5a9521464adb720d8666ae4d12a66b391392dccd549a2931525e97264cb62729))))
(br 135
(br 99 (k 6 12 0x139334b515121532a94648c8a92d4cd32d42464a9a88cb68a742b7135ba5e30e4a9da466d93b36d46890659d43a91299355a236cc32cd928cc54494b350cb75c86da6632c5) (k 8 15 0x28695b0c27d625cb6c8a8315154c94e61a4ab19494216329294b768b2c1a26498a9b24e2652c8b18b2b61864c554d25666a2b2522695ac48aa5649b55b6af226619b6163292e51966a8c659461a31357aa4455814b551534a89035d6596622b713553518f21ea2ada8f590714ad96a908aaba96aa3616589330d134ae5e36d2b92ca5620d5a892750e8e44ca330e52b19c84bd8666ca4a8b14d55c85893a8aa52cb04a49d89a6d96db22a53acda2b5))
(br 138 (br 90 (k 6 11 0x35c9f4e427eb2c49ae549252969dd1c4bd07495464bb5c5ba0e9f948c316d53d5fa5aae9fcc672b124ab4883ca4a9a39074f8a948857c4c57b6e72d1) (br 99 (k 6 14 0x4a68e19729aaa5e5b9134ee72264cb1fd0b132b7b88d2b2a6a26b134ecb342d236ab441364eadca98985bc4d661465794b5bc4d866d8bf146b3166b717ed585b246d986326463561719) (k 7 15 0x1855120442e7e296b7a7e55e4661adca9518a329d0757a4eb110732c9f4e562a12728390b2dd2330e7e4b8db578cb4bd2593b4451a4e2bdb66182c54693b2d2f30e46146cb85c644964649db606babade2611335d6f5741e16c9))) (br 102 (br 156 (k 6 11 0x135465475d6225cac4c947c2c4a99a90a2c4c9aaca451e86658a1b6ea69d9113253556e5650e5327) (br 159 (k 6 12 0x589732b326166190b494c34ae8f1116750d3532547859473265661c65492969da46619ae64a8f290a3aaab1315969195111161a86c5958cb4ae1727) (k 8 15 0x44cdb02256f5785a3e2c4a93265247d514a5578c9291632fe869bc2c85aae61d1e22a316230cdb9498aaf0a096f0b64a5228ea1aaf0b4a622c7119658c32e58a16ad1948c354c94d0d3708934686a9c7db61a2cb9d8b913588c7cc9163190db2d44dd32c388b16562328eb2cc54be46147474dd3b32465a232985c9c25661d453588a9225eb0d55474765242d922c4b904fac70b4cab25c96294a8e51e571105fa0e6dc46168fab2a4a52c996d2c49cc94d51d8ca8247da345))) (k 6 11 0x18630db630ca336d131f25251a96325116d96650c9b52d861871132cb795a469d05facd632a296a8e22549923265248d4b68c2c264b7446f2444a9b5897a525ca64b7356ba4464ac5)))))))
  · exact (br 136
(br 108
(br 129
(br 155
(k 7 14 0xdf179a8a832f4c55f49cb299aba94a4a98a5453952e56999816357518b574e66230e4f4d04faad2b35d6a4ad16538ab57e82334c56f8a8d35873506bac65595b8b66d5b8ca9618ab3b7dbb5fe564ae5f3d0d74fe16628ab304bf314c39a86bc2cc5998c526e5f15)
(br 137
(k 7 13 0x99e148c8aa46b0aa52beb51aec52be8ca624ad3935e7b752ba30d4a4f70a296ea62db497a6299abe13a45aac669177121d5f9ed94a3a96a1a822a32f9e9836e55d4be7298d54ac855ae4cd324adb28b9324c1264a3ba9ad616aa1867f26c8d52861aad8a204d15ac7421c7320d715f8bf519366f887639862fd33296b7b0c60a724ea5656ad498a2d5735)
(br 140
(br 154 (k 5 7 0x11b18a5590e4ad3fcfb349fa577521e18a5fa9e873d) (br 158 (k 4 7 0xa79af3f2fc8ed0d1b0c331d4b39) (br 142 (k 4 6 0x28d7549d2b2fc4fe56a1a82cd) (br 147 (k 3 4 0x146bf2acc3) (k 6 15 0x5f9632baead28daaea9a8f315442b75d46cd6d4656a3d042fd31ae95166d0ca8a62a6cfc639465898546c5550d7f39)))))
(br 149 (br 85 (k 7 15 0x7126d0b28297a66a58c3304bfa6a722963a14b519e9ad35046a17674292a52a6a591a25385fa9c994289929cb2b452a52a6a5ad0c306862c5694fd1d85a4e52e6b310d1264c3304d61a2a89be4cb1ca730d2a2349b24ca742d7f5518ecb89b2fd8611d5350a2e9643da7cc153955535850e6aa90a954c96ac5) (k 7 13 0x2c4a1a5e931cc4c9265896a8b26c2350ac198224c81304c64ca9c3c90a608c1a68675f9323aa7c314b93052624d7e58936d704fb14d14d93d13252916cd254d132506df09b5c95a2b4b941b1c498fa3390a289274c94d21499539825f9272656a2945f94e635c962c3)) (br 161 (k 6 12 0xa5a722e4b53467e08f55ad45ab14c7b1aa31d11d5a94b31e9ea0abb352a333053aacc7b184ca9ca35ae7f2f0953456a528c79a84cebab8a9b65254c510fa5cd58229d41346362ac8328d3535e7f31) (br 167 (k 6 12 0x5450f4e4c591d43d8a6bccd470a7c59372f0935bcbfa5a8ea9ab628c83324d709a9577f28edec3864a8e66bf8590bcb89799cc14fd8b31) (k 7 15 0x2b637575ad5357d4b26a4d69662cc42bab59a25adfcb9ddca3a5b170b49d3326209b5ad2d658592f5549fb1497d454f6707726c8f2631b4cd275f862916bdaa29accd274f8c36f88ea7256c6cb6a8f3143d3353d6cb5a72315354e6368786295b9aaaf1b4fd0f9888b4c666d7)))))))
(br 79
(k 7 15 0x639cc39a0c87d0c6f8c74de2a87a4c54d63969378aa1e8b0938df4a9632bb1847cc5254b1b1cad060d12d64e9f94f2ba1aac2c4bf95a7e9a98e0d7c98c549ed63156b3d88335c6b2c4bf4f54b29e866fcad561625f8c72b23cd750d071166bcdd273326628699c1d314de7e8f98ea3)
(br 104
(br 137 (k 7 13 0x33645ab6b5dbc26d8f7b16b55a5657d8c4ad7b5756e5e51f9a82df3555b1e862573561a1733094d76ca4291dc296a9e95d4f6675728e9585ac74bccd6734b0b5253359cb7c5d4952b6e25aa564acad16b4708955a533928ea1a629b30e6a4f541136baa73352d63b1b) (k 8 15 0x989674c5268fa8647ec73911f51cbfa1906b1c9c9592bb18bf23c9fa9e861cc9aace5f8b5264f24a963434d84ad0c8f29cbf2623e88e9b4192b20c39a6d1626c98afc8ea7213653cfd539ed0c35a8698853d2c851cd39505372b09b9a8734e67b1949c6c8f88ea7a5292a5aa6b432ea9ac7d3195a6f3327e23ab749d3599a1e43ea643e96131ada9cbf135665399ed0ca394d9ca1f1947e3631c535359c93566c6d5d26a26c999cd2c9ccfca1a6b3313566c9c31a662db3d4ca529ac3e56c314a4cd1b455561cc7f46d266f9432e422e9626562b74d887a4f2b1dd1f63845ccc99d2d1b49d7f0b))
(br 99
(br 137 (k 7 13 0x859464da64c329e8b26aa091f459565757154ed6554591ad3195ce49a8ab28c1feaa35b16b3a2caea733119298b0e5b4b035a6c835b833a6d2b274836298226c835c86b51b7c0c655a53674d5536192d26296d4d2b4c85590f3554e822dcc33044d94ab96fc6c4895a9ca8e46c1ad470b22cc325ea398a5be3e52cd661916ab287299aa5733) (br 133 (k 5 11 0x133098ccd56172cd57495499365fcad1912b4c85fcaca399d0c939171f) (br 97 (k 6 13 0x2dcb90b712aab1452995849cad726b04aa9499304b74a4b99591f4c666a79dc2868fb3495265565b97283135294ab254a3a194d4a49932eab256569b) (k 7 15 0xdf09f8e6274dfc1cad063188dcad26a5862aaa4e51b8fcaec6ab132296a9d06374323e98814d2ab8aba9ad34aea6a184e3a50955769a9922c308958fa876327435b7e573304c97f538fa7eb39364ce86a3))))
(br 159 (k 6 13 0x35d434cd3742c55926419926080935b8ceb5a36d766982ab4588d9fcab2bc9713655b7c9496226ef62ca6b554d7a8a328b6185bb349b256172b) (br 149 (br 64 (k 6 11 0x2fd565398630ca72ad0b459bf331563f8ab459be4d9874b09929cb537c6ba2d562647f37c3e9ae8b6188b4dc6c22d8685c3c5598727) (br 59 (k 6 13 0x1868b1562ad1616e9aa2d8622c9785ccc22c6690a4599c4f1fd5616e589568b618954dc6c30ca745a16df1865fc9d0f) (br 54 (k 6 10 0x15d4ce52b8932c31865a9ae4655d49d9aab42c61a6c1aecd30556648b74d58630d364cd0f26e168b) (br 49 (k 6 12 0x9512e4d95e5f96a2bcbf12e60932a74a972c309925caf2d49561c4c1ae5fa2d1b89a1e93226669332bd7e06949d9a2ead457b14bf4aaac4a9365597f0b) (br 44 (k 6 10 0x22c539be2268f9aecd12657afcc145aac4b94d1f54a58a5220cd72fd562946faba93aac3dca52ac313343d162e29aa2d7f0b) (k 8 15 0x156751555519aa52d46fa962ac5596ecec2e66136c387d746b933559364a5712ad8685cd46f846abc83a94b51ae5896a5f94e57a645792ea8a96ae935576672961833ccc972bccfb0e2f9162d4ce57c6cdf17e6f9872755861c6d5d25d6337c2acc362a6b33898bf37e169512a2fcd72549b898b8d44a8d35294653514a5a8df22caf4c95d4ce5295619332549b0fabf37d27859144a8d71f45a93294a558620c99906ad24c50e66314c38d8c32d64e6fa55561568b37d0f49e164f)))))) (k 6 13 0x5397e4f473454cd6b8bf8c830cb531aa73d59d2da18b525241b0e3f1b23ea7a87332866ba6e8fc2c2d4c38d94f2d4c3a59be13abf294af2c4b5304c530e6713)))))))
(br 129
(br 83
(br 85
(k 7 15 0x58982569066d11e225330bc9f6096c42c629b5821ed2f99906730591b6d25082c90236b151960a144aec6264a1a89434be7e164b14d65a7f099a7f0b465828b10a569164788118d0b46582910831d4ad4c9424889bccd829d1629708f4f9224590b4c537098cad1b85a9e9ba8f196084890acd5c966305a2df0449730b18d824a9b62e569344b16698ab5)
(br 76
(k 7 13 0x1b651a546d946324489aec3a89fc2a3255d4752559a9ca2a8d1228a9be9b0b9324bf2b59a4b8930ea5b2450f25c9ba62a3608c16fc2c43e4a4a8968cb7513a4b94725254a585892e34a343e7a254a5a3c640e73316d0f1b6619fd1b6682c9b64fb35224b89127cdb09ec6506df4e92f122931ed82c5)
(br 166
(k 7 12 0xc6a3ab646d0c9b26299cd4519a24d59aacc6450cc14d6675116a5993f53d372b266a969310e4bacca319a4392aa59669f6084fb04a35fc2c428854888f9696a2924aa329360992c52a29c8b5689133d)
(br 67
(br 138 (k 4 11 0x96ab2c12fe630b26c9b97f355453d21725) (br 158 (k 4 7 0x31a8c28ca223d6250b3466a721d4ad5ab44bf) (br 133 (k 6 15 0xb3cac6fd3d1624d1b50ce63d94f50d0f599469bb04519be668feb936c458fed72928ca3a92a6ed115abf) (k 3 4 0xa323cbf232c1))))
(br 184
(br 49 (k 6 14 0x14b2fccd4bd1b608c1334bf518af479be9319a629ec334a39a9368c98ac30b92459a2858a6097e9f12db285fc2e4aaa9318a98ac9) (br 31 (k 5 13 0xc125cdf262a3858a33368628d6916c914d85199b0b8c98ac9204a5136c3) (br 22 (k 5 12 0xcd24436ccd3d94a48ad453324ad37c6189b64a8c368b90e4471552662986c1) (k 8 15 0x3244d8b9326162fd8a8c91422451b26163f98a8cd9440912509a260c744659a5f9b7352942d5a2126b929491668a30d44894c8cab48cb34df648a35f89317e66c2d82126c13258a750c5648449930b26cc5466ca126b91a489284d130c8aaaa62b248a1829f30e3a304819a94a4e49e97e5199a6d8cd64c2c6d9467f17e9b29264b1428d724091268c64ea090d19790f14cad2848b24d9a5f9462164da336549555454c5648c928db626d863154a1b))))
(br 58 (br 211 (br 193 (k 5 8 0x4cc9c96b3d16b2527ea5cb4546ba92ddc46c752f) (br 100 (k 3 4 0xdf232a3232c122b41) (k 6 15 0x344305514b66a36902688b2cf533aeae4bc8fe6296495a4a60ea42c4c560d242fcf3691828919a4898319))) (br 220 (k 6 10 0xd110b31583491825098a6896468a9e4f8c55aae460a24609231928ec911a4d9478c8b5476162d58b83) (br 193 (k 5 9 0x12b13a669128d26c3066292a6e6a4899ea930b0a337ccd85a7aa3c64172936096ac5) (br 140 (k 4 8 0x5197e6d99b0b314336ce29d1d3d) (k 6 15 0x34496922aeaa24e93d4ad9a18a9360ae4574d12c4a55c92413ab9318aa2e481284d13f98a591825aea46690b2c4c560d24284d13c8d12cda415582891254accd85ada52e86245154d98ac9))))) (k 4 6 0x4cc5fc2cb509149992619b6c5)))))))
(br 138
(br 152 (k 6 12 0x31c9998655a34344b15f95610eb336c569662656abf16aab60853d224dafd466f98f0b05597ec131c48ad53264b142ad71a48c130cf335) (br 146 (k 6 10 0x15b57d530d73155fb8d3c246e2568bf304d1aa9ae164d164cdc9e862ace670f0c133692244cda88d72cf122ad8b3f09133559a898b2f) (br 164 (k 5 7 0x1ae5f9a31d4cd350bfa09866f854d830b3166737) (k 7 15 0x61a64b13453921699afc6296266b5c6f8a8de44d98ac337e5a9e8df2d67268a82147a0ac30b3153d23539999711e462986899acdc99a6a171b4913359bd6cad97e6b97930497ad4df345419bd544b6f6c592fa5ab685a669a8a8abe3353785a6434a2496a5f594e67b4f))))
(br 133
(br 102 (k 7 13 0x15b59d4f2673d46446d694d52d4cd565193553cd15044f95a8ec953d3257f4312227a86339165a9261ed430fa2fe865098a675582e4d6ab22c776f8b92d4ab2fd8f2b0ceaba864cc8b24d7e192bf519b73716a4b5434cc3fa2c8329a31a4d3ed7) (br 96 (br 107 (k 5 10 0x4649ba869f13e9322c2d51650c8f49afc256ce596b25f94151d334dd315b52d4d562b3) (k 8 15 0x4c519034567254c6b22aeafc952d4c4976da97430ae95b254c53f59d9c599bf5b2628e95d99843a6658acc8792256a3a64a8cdf162ab17e4b4f2e2a395a64896a7cad6dcdc4c96645956123332b29ad752d0b9525793aaca308b32ad8b3146ee25e58d16ab952519568b4a92b298b314663a15a8b2cca364afc1323e922952ce49ab28710e4b93eb1599be1ad9350c672c55618e99b6f4308b3593e63a862ddac4393e4599d7f2b)) (br 90 (k 7 15 0x2c4a3b443a969689424e8d1589e458942475a35912546ed296a244b56946d59a1966069b8aba52902754ac4ea7c4c52bae89d40a4448ab57e2c5ae17f712049562a6487a4a13e931349d2249a9d4f2344924d5224c51b2571d494628c540b0a9acb73218ab2a04451465f8c4492471a43d2b35c274c5368751fc89315029acb702b9) (k 7 14 0x122bf12d649aab32c42fd412647d96ae4566568c8428da3ca64a08dba1aa693c949597f3396b1c26e8ca44b92b57e286bf6492b11b4ad7e2fd0c246bab3023a3693b4491225bf116ba9b0b34ccb58e9d0b92c42758e41a5a5caae5647ab6df))))
(br 98
(br 102 (k 7 15 0x2e4b146d06af264d7092a4d725a95ec7182bf0a7cad134dca4ccd7526e958fea7a673d11daca7f2d4c8b10d6a488327d02999293328e99494fa2e4995aaac3a96a2e325465274b532a684c96a9f475562d47763b6c95a2647a3a19c2fd56594ca1e48962c3) (k 8 15 0x2bcc71725984da265897f251bc7d30d5e2669ba6b130ea4ccbc952c5be91091599425c82c8da912555e122b30b296aeab9285be850ab308de3e9860db37a44452e48997e6da658e224af2844c9929692b56d1b2c8da40a6b131374b0c64ccbc956fa7499a8e57d71534b5a8e993589951d33498b335c89abc4cd2b5995ebf166b1ad829ccc9937e968d823d663392e579af1309159a545992e5095f2f3d8b88dea69329f31c4c9624eafdb623a5c94d47666b79132c68e9913351ee24cf16ab8da7d55b044990a4e881255223054258a7a25a4eafd2f5e41b6752fa1e618db489ae8111496a7aac923851828da5a954c8c11ae1ea65890b13a9ae48a9a8ea4b6944889a5e43cd76ddd4898d76dcb572b5))
(br 88
(br 67 (k 6 11 0x294d55d4306564fa1e165932519a5fcd435d9a6a89b689665fcf443e7b6f24a379166f8b53367b6513e6b9064d9675b) (br 76 (k 5 9 0x3052d13a49d8296846b04cda8846b06b63367b2527ab518295) (br 85 (k 6 14 0x6f91630cd1a3d94352623fa5b334f45506fb34b3a397219a1da5b475bd656197e998b92fe7b350df9592ba88ad9ec9495136b5) (br 193 (k 6 10 0x11aaf35c9726c6ba8c6094638936b319a5a8c135c57afd6f334b9a884aa4a8d1fd27998d72ce8e75) (k 7 15 0x1272caa0a8e9ec646b96a7f1224eb666d96a9b15e419ae22d7e234712e56612d3617f336d8459be9e9ac95aa26f9ae7f5bc9e96b5b1ae9587159ccc6899a2d6d619d1c7e24a459be9eaca6b10c579fd6f27b5b24c3fa4f330d892e5c935bc22d2b92a8296a733356c2d496b59274719a5fcf45b5f)))))
(br 153
(br 68 (k 6 9 0xb531c304b6559395269a16b134f6f33512242a72479ae710c6d34ab60a34a8a6a939352267f49ef22b68316aab36e865355f2651e24f5d4d52d3e8d52d5429d) (br 63 (k 5 13 0x9d1568f0b52bd5f6d956458ad4ec4c89dcc89d6c2acaf30d3b2b19a6899261cdcd7) (br 58 (br 147 (k 3 4 0x29b3750d2b) (k 7 15 0x2e5694e4c90bfa59b695ab6264b9524c943d474e52b4e8b5545694e4c9388494a54eae47923b39524c92ad0c1a47952582509724899a524d5303254ea3436d5b24b434f52b0e256d435b53d4ad3a552349e9664ea8692a57952ad72166d2304915a4cda4831ee255c4e7335)) (br 53 (k 7 14 0x2b49f3252b43d3b250a2409936525463946d525a266a2133514ea72710a2669723195624b5f142609934d2ad3a4ca34b4969546924acbf9c9252754950ca89bf2b4f42953b952ad733516b1ed4395a6f27) (br 48 (k 5 10 0x5343c8b29ca92a898c9c8b2304f28d1c45f98e4296a38a644f67254692194b5214a54c9929d) (br 43 (k 6 12 0xc64eb06254b54cabe7113aa1845a76be4ca34256a3a4c7b30cc6af87e18f2a525393069b3525727) (k 8 15 0x254d51573509b98d4da1ada4b4e2244c12ae6b652cb8d2e220d5b2cd374aebea6957510cd30cab5c96a68cf4a8a7a4e49138a64409426a9514e44191e6305f20cc6a695655a18832fc609225c932b31328f2851a2273913e6194a46ae66a17e59cac2fe566dd0c4ae9b3793a74408b94e8cd2745f8b5a68b7c9565344b55598e8635c2651d536a271bd831a9b432a89d0e343af8c11e44956650899a1a751a17f3925655ae66a17e66cae4e4d)))))))
(k 7 11 0x256c7334579134acb363b7c5f966b52329ab0c2d4591b4e230cb53f9255551a31c3fcb6be15a87c9632990b9a8a722e59aa12723fa1e2872b272bacbd2514795a735f4658e2ccb92bdbe17e9bd7d196689cd0d6ad1)))))))
(br 111
(br 89 (k 7 13 0x15b2c4a321e8ea7296cf4ad93d55d3c4e6b655a4f3127ea4aa73706aa74539ab2d9e85b838a553b591d446a6b3d9989ccbd3d949191a5492642d67f2f4f58a0fa96b04b90994a58296b14d10b93ab55632b18a18a9cd647d4b562cb25a26b39949392456260c6b24d794d5654a58a344c5075314f635cd43544bb1529afb1e49462d669e58cae6713) (br 99 (k 7 13 0x9fc6d2f5aca3306b99738dcf51949460a4b5327b4b06b20d3a0ab25d423ba753199963197534ce160969cc7f4393ecb46c834cd8b2b256a9a2a99d3c16b3994893297298d82765a52a6c830914ad6a5293ecb6294b1871b4ae662e51d2a6c955c4dcac3b94695cce1713) (br 104 (k 7 14 0x932622a6b4907319f839af77351d6354e1e4fd07a5a4f0b1350839ca96ab9e88326e5254c831073f85cac8aa5226c932d4af16aab16acb9e8cb8c92995c6c5896e558ee41a0e2853926a92ab2c12d53195a37332526593958a1610a9f47539274b5294b12be6713) (br 79 (br 137 (k 4 6 0x4e42c65ac2e5b2b12949a5733) (k 6 15 0x24ca317328c9ed8d5787a9696a4e41ca34c45560f939f93fa4c2c42d4d499575b131535274d5074954985d4c9fccc18d4e359064cc539cc2e531999ac83558ab4d8c554c832c5972b)) (k 7 15 0x3048da67491828da5a89c646aa2614e5ad4c3dd8c2450f2d54e6344d9641a66284c54f4992c586244b54b4cd30d560299fc431cd5b6598655ac54719a183554d6729fa1f2919641956a7029a9d1328582668b720e7e9393655c2d172b)))))
(br 102
(br 138
(k 7 13 0x93b44c713549cc529e6e4194b24f5b54e3e18a9accd636b93f52ca383b6c87849da33741d1fa598e36dcb5c6a6cb0b9b6e6ea99299a937475416893754d35a784fd4b96b6d3354cbca66c4b45359e8d192899cf49eb2d8f0b132c48d19c9925f9ae2bf5359d39345358fac2ad89acf4b74fcd131e931b)
(br 135 (k 7 14 0xc729cd71431333d4fa92a58b724a4c9064f6869f9585393a58d0c531cc5b91e836885aa4c83132b763b2c3452b126419a2c765c6c4f493264c54a656286a5a56a712a994cd292c5a24a54f63b0c4f98ea315e6398627d062989f31cbe2b43d8ce9f3b82867a8ca4cc716260a7ca36594f4651e2c4ad2d4265625696a9728daedb) (br 147 (br 133 (k 5 9 0x22d072b2fc95ccca3064d053551ea6419471f14737) (br 98 (k 5 9 0x47e564354c8346c4ae86b1aa64bb6c25cc72dcaf2fc8395cccc3) (br 88 (k 5 7 0x50d3313568a52c328c51aa699a7c50a8628cc38f93599a52db) (br 148 (k 3 5 0x345b6a1c7d19) (k 7 15 0x12b0d12049f25657434dca336c6199636ca330c722568cb2ca32568cb6ea250d3346c63b0ca3106db4e9650fea52d5254d49a30ca310edb2b87f0a54eacb2b36cd1475254d4c22865bccc6314c8313531cfec322c3395a4598e61b6d1b0c7a1a6aa9b2c9c8fea33580ff432de5629906ab28c64686cb26a68c6ceb1f))))) (br 153 (k 7 11 0x8fb4485a869c8d7324c58fb6c4e4ad324c58fb1cae88d6d863ae5a94e4a8ca66a5898b132725749fa8f492be6ba8663ce4b95589735c4ba9caf6d98726a5ba9cb1315872b28618aa1aac4c98264a541930b24dae8b95969275291627113da18774f626959fc2d52e45937539470b2d2aca525cb15b653c53e266d903432546d9732b9a8c92269ed0cbf53ca1cac4c84ccad3daca525cb158f2d) (k 8 14 0x1734b2175727a47a0ea7a5e4f5294dd0b51937a5b6c618a76dabc57916a3a7a85cac5c94b51c5596a6dd0d2b0b2a18d6cb858912166b498b54d6522865f90689883a99b69922641ae58ac7119525225a9424a46bb1a5aaaf3d18b131ae64c7db623e2c516912548f98a1ad637b0c52c5325cad65610699284b91329d16b291358f996264b5a1a330b153525795ad321228ea64b95ab158e216c71b4b51291e56aad2525f98ec6a0c4a58e255293696b2b17289a56a4c75a31b13da586da9f292af3da181ad4641c1c5ad0c6dad664cde1627adb61892b2d8e18ab290649a870b30c61d1c6396b3d959735255b50cd70c516b29a6a3a9ecae373f1b69598e9a9650c789a7f3594a8e2c6419871f4a53d13552d4d8fa7a4d55194b6c214da5293d2c56ad10d1264c32d63e94b1e3739)))))
(br 99
(br 138
(k 7 14 0x4995651c6d4749c13f31a99470b4ccc4ab29c84d52651d2d6b27ec1c2c315274cab29cd4e6242d53a4b2c4f52f4fd5554553b993127b2d4d52955d53b398628d3d65acc4d4a398a66a99874f2e60ad5ab6ea661849d4c8336c2457349aac4d4b7a0932a328ea593a1d926c38d9662728e992db24e9ab0c55ad662ace671f098accdb99996065d4d7e2fd47474ce1725)
(br 135
(k 7 13 0xc32cd6a2cd832b0831ae571b11b30d539ea4a26c20e524cb0ccb95a8625665cf55359a7450e7aa993d8dd1c24d3d52cdb9582546baca7b2b12651a2d6733026e56b5305b616eb53059624aa7cad3359b142dcb91ad2612ab727b7f2fec9aa69fd9ca35985987349cad3610e4a89d9eacca352ca88b596a6e86274c127a4ad1b49db6b5345970b)
(br 150
(k 6 10 0x16e8ca644c9865aae489a3230cb5a1ca495a633309ba195d8c9964bc2c52c974c84da5d6ac5256a1af28ca4a0b757ea6d1953c1ac72b85a5327)
(br 153 (k 7 11 0x14661b055158c8f91f59b1636e8652cc336e569d186979b67f4a49591f6db14254ab156bf0ee5a97edb2de570b14349a9285a3e286a4a575d4f53a2569aabb1328d2f10a62a16bf6095d50cae92e89c7cbf5a91f5253d4c48faeeaf9b69ed0c47d876da272b28698afe731b) (br 156 (k 7 15 0x50d632ccc328c95abedb2da32d3f8ca863237f4f58358d2f29aa4d9ca0946a1ac75f52c57d1a93dae3e5745a986a08c3b5c7ea22ba5355f0eca39aa7b1fa3c6c3445551f4f6ba8559468cd49e8c35cad63729) (br 159 (k 5 7 0xae9434a67a62cacae9825a93da5b2ca1a524ae1727) (br 141 (br 96 (br 98 (k 3 4 0x23a995ac48a3ab5) (k 6 15 0x3245fa8689946145871f0d1264b5504eabcacaa88579d68e2c9228ea4c5fa92a1a3264875214952d4d51ab6d59495a4f4d1a261cd63e9d23e98a8649d970b)) (br 90 (k 5 10 0x4ba4eb2a6b1f26a94c4c8ecc53d09ea64b98f98a85dd44c4d1664b98f93194898a46175d) (k 6 15 0x1325c9871f196344c31a2cb8f85cc7eca30c649973da889930d3da393d35565c688ccad274d70226ab2d76522928ca875d85955284459a261c7c93c2eea0ad489424c9a261c7d0bb4a74c5))) (k 7 14 0xab30c305425c986db0ab609466189293261b047922db6891b644a148f8a3c7ca32fcb3608732b2b3959473252b98c2c5fa9647cfe0bf459566d9871f44ad45548b2aa52a64d110659b0c599b661ad4a1c95358fa7460836d82854c93abc8db42cde4bca1b6e4a54d6350c9aacd6ac5262576928ca8729))))))))
(br 96 (br 141 (br 104 (br 138 (k 2 3 0x9396f1f) (k 6 15 0x9592b50eaa5755a8791350e732926ac5b0abcae618713ad91e5f94e13a5fc4e86a4a633326a36cc3aaa8e16f5535497cd6561fc9756c7d0b)) (k 8 15 0x10f1e44916494af28ea25492ba87c6447d2d4ccb16185aa1e932fca7658a896eb10a74996e61c7c5a6ba5a8b161ca48997f3345cac22d3395cfc2b59642d295cd335f93542ca994661d54559877f24f3917ec926697b5c4691623a4e85ab63e2c52931455946938ff1fa18c51565797f3326a3f98b29133559ae5f9871f959635e49d11ab126a3fca499abea19163fc7c2ac4f5f92ec5898214c3b292a6aa6b1f1864cca50b31632db)) (br 138 (k 8 14 0x9991e6293322d275f9334d52f4dd256b89a98b3326aa3187278f87f25ca383b6c4b89398b49344afcfd3599862a4e68cced612760e6f33b185bab28b5ac17e9921d1ab898adba9893a6b3354d86b324e59a1e11a9a98a93b6c51a7c87b4696306db5c6a6cb1966b8db49d4b12798a52d14d66e197379f89fcdd0fb38a9cc6b64cd4b4fc1ae5fb6c45ace669fa4f37a49332fd4b0cb9fa6a68cc69e28ca4b32bca53352a69bb6c2fe66d1838b121d5d53cad59ca32fcdb3464b0b) (k 7 15 0x1334e692b390b58e6a49ea6b33454b30c9990b4c69e42d3510a62c95aedb16f85a4e9cac6a5b2c42d66659864a9a3431492df3534616618c54a50b6dc646b8a8aca9494e4ed64a1a736716ea1ac4ad9a32f59a960a1999269f0b63dafe4ba5eb32bdb61a34b4e5276589d14b358fe4eca4a72c5872b))) (br 141 (k 5 9 0x132db13998b4435d396d93968c7c26da26d9331292265695216d1098a4d2b6595edb5a9470f) (br 90 (k 8 15 0x3549527cc51432ce16d1098a734368899284d159b2cc30c55990b6b92d4bd2752d9627e93c2c9cd2d3398b6c689aa6b8c5354d72bdb61aa48972a724c94b156642cb13155b54493962a5d6444e24264d12cebb294e5964a4c54ccb161cac5f9aa26c54d0f58d3345936a72acbf6888592279565294e499598d124c24da2c1a2d5328c68a4eb36598624a9ca0f291d4ab17e618971970f62a649a92a408f24c8795a49998a0e9c9338fa4487a3a4954112563556d244a529cb45b715) (k 5 10 0x1434ac8b09522e664a42458668a74c595acc9b28cad9294ccb326e56db)))))))))
(br 138
(br 108
(br 129
(br 140 (k 7 13 0x2fcbd344c709ebaa7ea31925e8a098653dd5139aad64d4d12f672c127a989395844e6a731524989d481b883054e55dad7930eca14eb9ab689dacc3648a71aeb127681a097950455b0e6b1b2768787d234c556c4ed92b2a8367538c92acc730d3531536162c3344c13145194ec927abd9b8b128e26df) (k 8 15 0x2366fb1c326dab088d9833162a82bd93146cad4e4c1ad8c56257baaa9c9c860b14476369dcd415ab58da670b98afc18a85cc5418d88dcd50b31582d72723046fac297cd4a90a32adbf0b4e6634f10b31461cd6365b4c56fa7253c9b475672829a98b1b4e67b491394d92f1a31b548b1ab614254de69f399a93319d5e4d79ccd6c2af89daa42f2a7ce5531d4cd5f1478da7251e5e28dbf35a0854b248da5e6fcd66246cdf3058b1314b44e6a4c97a64a821139a98b31505be4d5419796d57e7337))
(br 97 (k 7 12 0xc11638dd7cab4a44cd464291e609be8391f23298a3e9ed24609bf354fe3614655c6483a369b31497a365e51e9b9bf3589af423f33214892842285e9bc4d6e16e8cc4d824e53116e4d94f192f250c4c48c7e3646ca0cce0ed1098a828c97b5316f5d16e6f92937d4298cd6264e49ac6e3ec7) (br 133 (k 7 15 0x262bf4dc51d8e5e9a31335c26e6e6ba262aa5663a8ca8aa3a7694a67135258f5710626e9e091a2d5a5098a499462b582c7262a998ebd34626df29626b411264194699cc57e6bc6c28d7e648998b721d474914689d9c9da668326c4cd37a4d4d7a15a4496a6496e50a8c5ea0c9b24c952a67e2969b89f2b666b7266a5afda307) (br 145 (k 6 13 0x16ea597ed12a4c717ea79ae17ebd49d352a53b9b89aaf4a98998e52c4ce929ace63ea315e31d6e5555a4bc4fd7a63ce5469b0a728cb731c8cafd36292a92f5af1b) (br 153 (k 6 11 0x1315faaca4a7e98b5c525419ac7c51b16931524aa7eb6c1c6f847e72b0a5e6fb1c50672baac297aa66a5ecc50a39ca36979bf355e97127aaedb55f16f7b25e6f8b12f67294cd5a313) (br 157 (k 6 13 0x832a6b9afcd741c5056b2d5355496b5e8992fd8ea31be1294c86b56e826fa6c5ad1b15adf4da2c8da0d8e4a541ae84db7e6a2dcbf16e63b7da31314e4d5418f9416b8a3b455d4d626ab) (br 85 (k 7 14 0x62a4ca08498e6d128e32bf2c61cc95b9a9cd729220ca39aa831f0c54c91623a94a82b72a55f4648dac3992da54abf8f2ce9e8d68fe15a231c951478d92e63939a5b44506369ca2c51e364b95e4e696b529697d3e6a55c63cbebb13) (br 81 (k 6 14 0x64a8256a3e5b9416b97e5aa6aa911fb597e83af447d31a0ad64db1c65d1f5babe53e325b454d4fcba3e49add196388db1d5216ebd2a6ba4e52f18e5ec6cdf9ac4c9f) (k 7 15 0xbad6c93263835cd5514ba98e649ae7492a629cc7b9cf422ce64995324e32bf35d070359073546494aa69a9624c5358e9312855a41adcbf689526b89918246932af2fca593245a84a96391b16a2b5a2aea6aaf15bb596aa78714dda22bc4dda28bb3aba9aadc21e8eadcb568b7c5787129ea0932c95b8873255a2b45b98aa16fb1d3713)))))))))
(br 104
(br 84
(br 88 (k 6 11 0x11e20c41d1c9fb3b168fa1ecd26659d1f4c6724fa1eb52cc9893920d0f979318d99210eb32bdab03) (br 100 (k 5 11 0x1ec2fe631b26ea7cbca1539670347c3fa3e59b1d07) (br 106 (k 5 11 0x29db6659668591213653c6c9721d26b51b691a365ba163b94e59b0424e262ccba2cd0ec716703) (k 8 15 0x126ad0af2cd2655d1c65a0e9f43ca727a8f8fa59ac29888da726093d49a0eab20e87a081dd264f4c2ab16f5f0ad49a1ca71081dd3d4993f8357c724e52f2673141c2bd0f0c23b9fecf139489f4f48749c46d079490e26e83ca58357c87bf9314dd07d5a7a9310eafa52a73489f21c4dd1f258c73ba7a9315c2ea9298a72610d2af90e4fa9c8928c7431cc1335314f6824e89d1263f93a1543f2a28e48a7256a1e819fc56a4cba1824e94e9f4e50f2293920e9ea0c9114e9f43efa3353d182335262be549d1fc4f914a8af77d2fe336d243c7f29cc13bca6e20cd40d0730526770ef950242b5264acf46098e9e83e81b2a7f49e3a99))))
(br 102
(br 142
(k 6 11 0x1431353d3d47cbc89f84dc4cf50747d274cd44939b68d91f91a074925e8383597eb789ca459c8f47d6eafa6b39)
(br 76
(br 148 (k 6 11 0x226b7362a8c649fae30b1b18ca16a8e545ba16546321f07723d6707d6e31a17ab16e4de177f11949555b88db2becf6926f27) (br 190 (k 5 10 0xb7585190832449f47e323f8b3a9eaaa6e8fce48327d6f41) (br 196 (k 5 9 0x30aaa955272b191fc6aaa250d4bb4104de8eb1854388b68395) (k 7 15 0x2ce3eaaa7571449d0bc2aaa49c93aa2b4cf54f5244e70a9eb1b1910b464fab3a7b1347cea1c4858c32acdb93cdd4f5245baa293c7c4e70b131756349216c64ba32c3ace49ca0c6596e9f22d0427c6363275a0e848c81f49231c5aa2c64a3ac7510ea1a9c68395))))
(br 148 (br 140 (k 4 6 0x569d4c11f42b4ea92a7495) (k 6 15 0x1332dc7f42d670b3d1d4552e6aa88b8de5675b94b85c4d5518642e274f524a38cb5b9333fa173716e4cd0f85c9527)) (br 64 (k 4 5 0x89524a4cd447cbfa491341) (br 52 (k 5 12 0x3fa9275568ba126ea60cd49ad858926a48a8b7d2928c88fa4b6916f494656341) (br 160 (k 4 9 0x1392af190b74d672496d214892a48190a632b1) (br 178 (k 4 6 0x44ac45b9b92c51f9ace42dd6349) (k 7 15 0x8cdc40ad3c91335a4b3228aad675251c51f8cac4125991c4590e29ac6562450b896319225499a8e459cea508899428fac5b99a8b3a6a50a3eb122ce443cb19aa4aa2883af250a3f359cac2512a24e51958961284a25d32a5266b89272b0ad2d089ace589588395c49c88fce66ac48e2b18c8b1624bb7d))))))))
(br 111
(br 137 (br 89 (k 7 13 0xd50ec7d09b465352193517dbc4d8c69326b33126570754992240848a4e3a5e9aa612a24ed619ca7a4ed514f6aea09264653591a666b126a0831937396a9329d10f4593926493a893ab18791163c954695693eb1) (br 101 (k 4 12 0x545164da1e4fac51d324c73048e962b5232bd) (br 129 (k 3 4 0x1512a28ca66af) (k 6 15 0x3f9229f15356b1c0fb1b22c6b5b839adcb5638ad9ad8b20d5e9305454543d5b9da5e6b42c9325d6e27d6a1f55b15b3a8c33128427c639da5e6b24d5e2645086746e62ad2d58e9b)))) (br 131 (k 4 7 0x13b216ab09325caf2ad631b16333) (k 8 15 0x94c2ec6a98ab9da6691898a7b0b08b24d622f5419ec6606a7206c1af6b5ab626b0ba982bcb553c0c2d4c781d6cab5ce7625f531555053ba9b073d5cd4914f190931cd63258da6c54c9358a5e918a8af5272a29196b1d29335505399e891a772f4f4b123e3225e93c6d6b56c97d4c5d4e6c9cee62cb09d588fa2329ccf4b9a9e92cbe462c54106958a1f2547443d5158cc5234be064c666b31621d8a23e8558ee53966b14f43fcbe064f459cbd0391a6737)))
(br 90
(br 148 (k 6 10 0xcb4e52f13927cfaa292f348afa162bd6f678ec4c4d6269da668589fc7489ab637310738d858b070b9f95e44d0b99c1c55d1b03aa8d748596f714fe622f68b25) (br 156 (k 6 15 0x226af9fc4990e9dabe5588a474ab28ae25c446d5f8e944ea0e48990e6da24a75e925a087d4c5629b11d65a665051d89956b7049283671644bde4a12ce26a79330bd48c6e3f35) (k 6 9 0xd52f56d13f3515a409634128a5e91f8e91b47465af66217a58cc6d2790d58e9820d31dc48d51aa754889ea268fc756d2c6a212351556d289)))
(br 99
(br 95 (k 6 11 0x89a469b4cd0302c9d4891ad9649a6685a7c8e99649d0b1343ba4c8924f1d4caac1169b3052746492c2d32216993553ab3) (br 89 (k 6 11 0xab2453d24a2bc45982b72530b2dec2923514d626204852667a7525e2848ea6a91898999ea4c40a524f5329d) (br 87 (k 6 12 0x9ea4a98c6d3b48c2baa9a6f2e3f9564984d9124eb251d4a6da4a51d326a226529326320ea8eb04ad3566b13) (k 7 15 0x1123ea6232579509331313189ab4284ad89c8c47529509321d4991329d56b2c48c73658ad8991345c2c94a164a90a474834ca4c2629b8989ba7c0c2844c95a4c592b789ae644e9e2b63ec30b742c498be9f2740bd6e4eb0d032b6261d51d26596c12724084fa731332e5232c9cc4d1f8e84ec4c8993b2925532ab))))
(br 129
(k 7 12 0x10f04ed373992a928e9258dd7c98a6e929aa26549a28fe4f53158464afeaac94d5b4a1f51064dfc675ad323d8994795a5143726f691fd0f6a8a9abea0a8f1323c64a82a7141a2ad22f522bf8dc644c525858bd35632c1)
(br 96 (br 147 (k 5 11 0xbf2b62ba8a999338593a3fcdc878ff192ca6ac949aa668e9ab1f) (br 140 (k 5 10 0x4fc918992f522a294e3fabc9c8812f52256c6c89826b2f4e5253aacdb6659870f) (br 133 (k 5 12 0x59cdb4c4838b7abd2c5852541c9f94a824ca924dd07a9ccc659565f9b692c6d0f) (br 91 (k 5 8 0x28a998ff1d27c5263a1d4999c84bc4cce87b0c44d2e9f91387acc2724ca6b1d898ceab) (br 63 (k 6 12 0x9ccd5796257b0a8c4d564f94e47d3729d51619b67711b619b6266279517a409266a90f4e66b5313589a6ea9db4558ab6d9135794f5f) (br 56 (k 5 9 0x83a6f2911d43d4594af22cd4479089164ea2257b39) (k 6 15 0x99a1f49099c4d413a8a25e9aaa4a3f39226a4a629bca4a0844d5399a1e75144bd356724cd0f9490fa7a9298a6e63))))))) (k 5 13 0x24a9a9aa569252b44faa6b74dc4d3348c8323c6a88ca4ed51f4eab329c4d4b752e264794ec3))))))))
(br 140
(br 96
(br 85
(br 156 (k 4 6 0x20765293892f3352645493341) (k 7 15 0x11330d03206618aa4399aad0db44d032ce8eab8db3f9d45ea822079507c5fa8c59a628d1469d47d27a3a44669032be8e9f0ea6d966818a3ab62189a859263f8d444d7a6d9664f2751f4890336d5a32ca737d3f63))
(br 94
(br 83 (k 5 10 0x2ccc348d030d79198681d6424aaec6d0f51a4681967672472f) (br 68 (k 4 6 0x5798edb12e41d5ec3116479324f952cb) (br 58 (k 6 10 0x5754f459be4b587311be2bca2409621b6a325caf37d922c6fa911be245865512e5e5294c5395243243cd72dc927d) (br 63 (k 5 9 0x13e47b2cb71ccaf28c4a9324b94644d5ec31465495edb) (br 88 (k 6 15 0xada3e8586da5ca32be8e59495d4b3642cc3d1f1a28ca3b2efe912cad6b42c49aa1f66b3924e819464595e9f1166f88b17d8692ab413eb336e068db5c42d66579b66b99632d870f) (k 2 3 0xcb28cdb))))))
(br 154 (k 6 12 0xa7a8cb332cdb13e6ba1e2e90241c8dc0cb0a5eb306b41d86dcb42bcb6ceb95226ad90330e362c4c3575b75f14f4de2691a36236c36dca46a887d5d474e507a78b3226cb6f9b73b) (br 129 (k 7 15 0x5f96749575314e4aea4a2a6737d1619fa76aba464ee4b59122b68a7989bd6a5952af6d1539da8e54abb3158892ced2d51eb3651222a8ea6692546d5757d924fd1b4ed5757dae4dd57b1a8e2a6734109d654aa4e4fab6ab22cc929329ba9ea0a8d5731e9213992d278218f49d693f48f3218c6fa8255046a8dae879f5025b552d5) (k 8 15 0x2d6a0a731b4ed0b252a0b2c37d0fa48af61cdf49c9cd4e46618a3d5caf43e2654d4735d0f8595b5250b43cdfb38a4a4e6fc8d13aeaccb3b16a79ae2ccd73589cacc9f459262e6a7acca91666299a6b9532356cca95b9dd4d9627ca34dccb04bd5cd564a1ea3ace16116d78d9873f11b48d4649864a1f0b59a9e6184e98a64acc5991235a8c9330d5d898c38f8994a596c71923a9222eab332e1e9c82bd32d5226a99337d2ce9faa6a2a9359277651f6d6236c90eaa39229910e7dae8c90814891f49d3e64a729924e9cd7c6b9665f9532ce3e2bab63598b3b0d78da5e83ca6821465f95e4fd275988d0ee14310d72b4af8da1e9fa4f490a3324ad2c68a94b02b28d7ac8fa81192acd764a18c33df44c8c75915b3a8c7650a231d044fdaeada6e5796689ca586db)))))
(br 84
(br 129 (k 6 11 0x2c5410a71fd46c931c29d7a5998e64a82990bd56cd7314c9b5af22c532324d7a0c6c2cd161a53228aacb2682d5) (br 99 (k 6 12 0xc91968f88da453943d262450f51d1b62859d04814ea6449946659666f272506365b9467d091cbc64c6d32132cb46cde46cfb5d167224c58993b28cde3ea474f) (br 102 (k 6 15 0xa332c9348c62c2c23e6bc6d392bcada0ab25e652146a76491adb2d6bca9e36e82468db64d4c5872aaca52a7864c6d57a0d2425e9e9491b35) (k 3 4 0x1aadb2cca7))))
(br 88
(br 102 (k 6 11 0x28c9332cab44c65926a99574910744d1b4e58625e9ba737125f59b58d728ca4c6caf49e826148ddc64adb035d5a47e5445b8ab26484f8ee87a3cb391e62a9c9dc4dbe44d5b35e3703) (br 143 (k 0 0 0x0) (br 111 (k 7 15 0x6a9929f2465392e8995e1230b2bb1348d465591b21e9cc4d86bd028d0fc5a6e9acec4d6775b6598a5b9aa618354d626b31134f92e51a9e28d4e25c4591a915995623d3128e9b53c91acd0f21f13618b36a89aa450f27d8a44c4894657d9d313159303) (br 147 (k 0 0 0x0) (k 7 15 0x15d4d9866da6b1329c58d7e0fe8f51e3646d86629922f4c54dcbf505aa4e5574c492af45eabcab36c43a1656a26aea4a4895d64a831b0919293953b5ca2adaac8555eb546b93135e7235ca78db0d4703)))))
(br 72 (br 154 (k 0 0 0x0) (br 100 (br 102 (k 1 1 0xbf) (k 6 15 0x1250bd4c889a6f3b17f0b62d6b35cb34c546276ae1315048951afcc3314d718662a740d6bf36cd75192aa78dc0c25ebf44cc335a6230e3e59b1c137035792a618a35e98edf)) (k 6 10 0x5f48d4eb1cdb17d2bc8d1d53abf08f91a9d63b2c10e87acd8ec52821d6e2c28c7368db40cb2cd054e269ba0eaf25cdf3f98abd))) (br 68 (k 7 10 0x31483410756693a7119a61063a069dac8fa8107d639b72914ed52f420925428df2a99a2b2551c438b36a22a255103a8b3469308af18e4e8d766a724105563855818d2669868228cc0a744ed445518502c9) (br 64 (k 6 10 0x4c63692b248793e5685198626ca330d6e8fa747f64b1c629aa5e85398b032f414661add3a3fb1d92df) (br 60 (k 4 8 0x6a98b032742069fcc4715e9aadf0c238a06cd) (k 8 15 0x8198e6485153a591147d9c892115712547566a643a99a4a8c728caf2069c9aaa0a744ab3419a20d4485ca9ab712f53251139a0d841460612b032f5be638820bd9cc0c5a46d81a7edf18ac71253331033b1e82628c7282ad43d9a2b53943e8a2b6622cca72bd31515aa28a208bf494ad2359b0313a8f8fec72cd92610a3afeb18929c87530a645b946820c54cb1c9cc0c2bb691246d185329ab7e626919a37c95334ea308bd254fe31c569b663b3417e5199b7163a7e3360636a7437c7d3faf53271))))))))
(br 100
(br 129
(br 137 (k 6 11 0x2e23697aa797f5116db897a9b2a42ca75a895237c992a58b310d6ad82c5124d9ad5b51ea2c495b51d33af95341) (br 152 (k 7 15 0xad2bcdf145710bf656a2b8a827529c7f14f25e5eab861aba6ba8e369c98e2bdbe26edfb6a6c2fd4f0af5fae6a7cbc7b5b497ab497a66c10a31ed365f95b1b5391b58aa42ba9ba672d5d5510a752d7e56c6d46638bf29d1b6083aac4a36fc2c29c9f30cb12f5be0838da6552c5) (br 164 (k 6 13 0x2b73b53d0f4fc6f8c78da1e5bd831a545566be4ed5343d234ff129b1fc36d826f94f12291a66a7afd470b14f6a67e9c98937d7159d91a299a4fecb5131499a5a26d576f8db52e7337) (br 146 (br 98 (k 0 0 0x0) (k 6 15 0x515a94d8b4e571285975a890b1fd9b71041488d266f54336e2a7881cab52aceb46a469336e2452179925e6698d5c47f0eb5157c8b850fe8596429f71116be566a339)) (k 4 6 0x2772f151b89513697a5b55339)))))
(br 111 (k 6 11 0x123089a7c8b2b446a16a7658cb4c53342d1351af4a781473b4c6cf0b20cada1656946474d650a629b30e26c7) (br 102 (k 6 12 0x9ed250731c5391b3052f4e63e2a5279b92583b6c63c8c548a9235b6152c7a9c4c46d076d91363c2c0ea8d49db6c3) (br 99 (br 63 (k 4 5 0x20d0b48cc311b36d871f) (k 7 15 0x12542c9ea5e4ac8cc3026e369784ed22a385a666b2469991e4abf028e4aada6d6d91a674f13b4ce4a1469ec9616b314699a46619671f0b7625511255baa2a7d9ee23697a54857966b730c545895eee2224992292a59d3a9b2a492a46496ceb5c2e8226d412a50b6d8358eab6a176794c4c28d3661a9e24f33598cb9aa33adcb2a53518984956b52ecea9c4c4d93ebf46e1731)) (k 8 15 0x5398ab31b7672a71305fc6d0b5193147d07658459cc92c8d3346d0b9f98623f2330c9c8b6a4e75a4ccd130bf5b9ac1465fc9537a4c2c54a16a72468593356ccb42e6f3f59885a8d13112a78e248ca344d5285a4ecb1293a94eb35e9075958947459d25516be4ca774112556d0744e1623e9d41c7f54dc41672792a0e89d649ba4a47d3744d25a0d4455e6ea4a3630e0e26f0b92ca457cbd468fe1fd53390672fcd53ab122fea232cbf93a165488d42cd63fcc5b6c1)))))
(br 96
(br 148
(br 137 (br 109 (k 6 15 0xc542ca94d44f95a879022ea3a5450b3a8c520f352a50bd592c2a63642ca96395e87dfc2c238af298aa341265335491d4e5515ed333f87faf96141d399aa16612a230d374ce6a77) (k 7 14 0x27d47166d70df28e1654ab4184a3449665cd47a790f2a4ee2a55a5444aa7d472b6bac709fa7a469b95f18e62d1665ab74748d594dc9899b51b08c2ac2bce846af0ebea97332666fabe72272a3cccdf8385ed1d392a461b5e3735)) (br 131 (k 5 9 0xa31ccdf0939fa6f0b2c66b97b330d7549335ec6cc3054c6d464993bb1a160b51fd273fad986db) (br 146 (k 5 8 0x10f4ed474cc48eceaca5ebd0c591a668dcfc43d3f46d8aa893756e16db21665966c7) (br 164 (k 6 12 0x14b2cd474fd3315a6ba6661c6cdf216b190b62d7b3073f2bd2767e469d8abe0ccd24e62b6d4b999bf37) (br 167 (k 4 8 0x4d53756d6326e9aaceb330c9bafe6fc2d23) (k 7 15 0x5754122cc319653a1e938db979874b4ec9f9bf0b1b663a7e6fccc5f93330dae4fe3b1b131a59619f89fac657a77672fd6617b99aa50b315276d94b51e6a55d4b49cafbfa726fa5f370cb989274ddb62cd8f55))))))
(br 156
(k 8 15 0x15441564cdb8ac45891d44af423b612255f5e91f5850757db623b1347d5f63ada7f1328e8b6abe81c74d5a493346d0317d476c2c2a9e44d457a8d26648d034ce6e36d034c5874ce92a789348cb34cc4c97e59b6e3e282a32ac9354cdb4ce0e40d532647d2a74f5e4a99b6a8d0481cce26a9137524c759d3f599568d8a923a4754fb8952c72f626292b361adcc3a665c4aba090f10e55acca0a8e51aa79d35ec22a76133581bc8a5a77335e4c337eda2e255d04dfb3861b1d412c6afab2a0cce3e1599d93b61d0f2f34b9993b2f4ae1d461156549aa93ba8bd112ab15cb09842b451356e2938ec4e9e4ce922accb2265199661af453d335ecdf89a7ca0b6e0f35)
(br 164
(br 152 (br 95 (k 4 7 0x4cc4ca6a8ec6d75236d51414c8f325) (br 167 (k 4 6 0x37d4b35485c95572af33) (br 86 (k 4 11 0x34a82acaca5ea3b0b234a0c9c8dcd4a9) (br 50 (k 4 8 0x29ee69f04facd5bb9a6e8fd1d0f) (k 7 15 0x51d1f56ca74dcb337c59b5424f3354cc340d0b5991b17c1713ea7658df9b91b6b91b5d5372cc8db7c93aa325354ee18654b2cd70e881acc93a3ca74dcd724a6f9aa771784fb2c93a16b329cd72a48373))))) (k 6 12 0x23adb6257f354df5ac9aa76349aa4c8ad54dd4aba7e6fa07671236a8c52dca98dc7c154751a61647ccb9396e4c84c8d29f244d535d8b25096a6f0b6d89da8d7354d525b9539a9359998707))
(br 152
(br 84 (k 6 13 0x13e8e933878776bd8499aba32cab2cd3340d1b3bdcc47c7722c7f4f96653a1e22dae6512f819961af615fd6b32e174f16253afc47481498bd32d4ead) (br 76 (br 188 (k 5 11 0x10b31412ac52dee26a97a538fe9f10b57d27a09d44feb28197b0f) (br 196 (k 5 9 0xbd5c495127b993f17a044092a651aa8eae242c3d29d1d19d7a1969f19d2b61206b892abf) (br 212 (k 5 10 0x28eb23992246c2c566164ae9427c6743f3225491aeb145d49143eb28ed44a3a1f27) (k 7 15 0x10310b3142f95e950e6538fe814f87f2c93f40e1e5c5222fe9faed644fd02316e2aeb5453efa49ca72deb2b8af442d274fa8e24e9f629234117ea78666c28dc2e0653e7f1d16e6284a9029f2450f4fcbedc55dac9595c57a6a999a0a3bb9)))) (k 7 14 0x53c54e1646a4ead145b893e44d3b52e1f351572345ddc94257e3a4ec872ba4559535588a89fd272dca75e93f40d530dbd3abe9dcd4354abcd50bd5935bfaa771135356e2235ae56d741fe6a46a4e5baf4d21153547436cfebd206a9aba476e29a87f2dd7a691c91d4d49fa06a993b57cab9a9a4bf9ae6ad7495248b14742acb143e5e54eaf3529c9a95a7f0d592b12b597f0b1965fc9cb359)))
(br 146 (k 5 8 0x2044f8ea48a6457b3251cad554d563840a769f2b555a9a0759) (br 131 (k 6 9 0x4bd3346cc30a35492f3fb2eaf91b628b3a272d85b6c5591354c40962a355d335482ae8aa9bc95f2aeb335) (br 143 (k 4 7 0x127166d54d42a4ad63a669acbc549331b) (br 167 (k 3 3 0x12f2065666b13) (k 7 15 0x13bb9ab65915f2ced5a92856118a6daa69aa068909f449036b9ab792664ccd54d5031a4b16b93e10e892fe3a1a55a10e5bb5c10e5d448ee34c74faa91334fac681a8e8ea642b51db0a5e2ce89d5d6b4bc476ae6aa5ea9152b88d26aabe8ed87121aaa91d51dd489f135668fa4bcad5492281356f227c752451d4ccdc314b749d324fd03bcab355)))))))))
(br 148 (br 80 (k 5 10 0x6b9969f0cb5a91366aa4b3083cd51630d6a4b89fb7d4654af42f4b36f95266d2489a92c7) (br 76 (k 6 14 0x2daaaab2a291b98ac5b615acb53d37494b398a61c1e7e59ad549137524c549db636d1354b3428d7a59b7c2c8fa5998a0a39fb2d1b98862c4d3fa7a92c7) (br 84 (br 99 (k 4 7 0x1022ed042b62659ad498ccc89d3d49) (k 6 15 0x13165836e9659a77314ce5e4cc932b6369c92f4e69e19656b6c35d612b6369ccd6261b649c6ca34cc62cfcbd83ad54913332e0e6da924d626cd)) (k 6 12 0x5757a19651b5d0f27d399a88d91687a4ecb20e6b98698a6ea36dad4b30c565861c1d314dc5195e61c4d7a1339ac4c7149c9b2dccb31566df21642c83a6ec549db644cdb53d494de6acd)))) (br 111 (k 6 12 0x42cd54cc132a35cd3344e169398abd1595e92a30e9335062d4d35898c549cab99acc9a97a85892cec992f58b03) (k 7 15 0x26b1329c30d223a93e2449f4e42fd524dd368598b716d90b25e8d8a344e7292a82dbb395913eb0aa6a9ae8c336c9f0cba5aa69da16998cbd4a36a9196aba5f59186a7ce67e56d532dcc32272f227610a928cc36b8ea3cc6e6ab5132aba928da724bcc535c6b98b1b5493524a8d9619caf4d75195b03))))))))
(br 146
(br 140
(br 148
(k 7 14 0x68c6c6495aa09a23445993eb16fd149da46344cb1b65cb523e8bf36e8a15edb1ecac5cab4d732ac98db0461836946a2b6d351412b5322868344cbf42d92c716750e562655ad18db345e9be389a22cc2cea2c728caf4e8b332d13126539454b92f429bf2b1b651c6c51c2d821695893560b6cc73459b0f)
(br 133
(br 129 (k 8 15 0x2f4db354b10a8b0e96acd2212252afd3ac90b293f434de5a4eae4123435251b2872b4f6a2b48c92468a4ec4c993432cd2b96b1c5053da8ad22f48531e8a192a6d0d2b96b7c5994e475411664493a53957591578311dacdd50e23d1b2568e95a96a36ab12d4891db4a2c5a4c7a1ad647acd7e0fabf25ca714148a1eb310e4ca4cc695aab588c94745994f0f5195d4b50f46db6c10851fd4e568a7498b1458a76d8a720c936f858a8252a6b2b2b42b56234a82a6a6b7128b1d5598e0da2a34daea64a523ad123ac13257e27691a9d4f1dc53cdcb8aba36a6abf1f546cd) (k 7 11 0x30a64ab252b1c5152da18d1658a2a5b5936e5628c991469714312f47599976f1b68560851b6cc7196d166c3ca899a6085cb1e5a43e8adf0c128d0f6d93a28e56a1ecd689be3249128c5c5226492356afc60b2d8f1b))
(br 98
(br 102 (k 6 15 0x24ecb48cab04f9ae8eded57514538b24fa44559853237c6d4d5622ad829ec0c1853256562a08ab2c5414d51d60b6c5c51d18532a0922c7) (k 7 10 0x17e851ed9258c0c81c6c2064ed452d5c82cd032f523511234558b7c266a223681a65222155d2f68a10ab0a6451d329196b1c659b632cdb8794331c2c52f59cad2344dbe32c55b6e362568e9aebf12655ac51323a5c956db23a878f613eb96dd6e06c1))
(br 158 (k 7 12 0xcd37caca7436a6a7113a81040d3a9966a4f411be43c87a730337d3a46d0f29aa0a6a46a759a31cdf49b44282c71be65b453ac90514f33927c30e5a6aa8a28b2d5ea8e060c32acd55197f034e84ee5a795a46113b515142ad72a2ce5be40cd136c4b551b8e5589146b4a76a5234c91a341146ab8a355e7e8793bb4cd59ab1) (br 99 (k 0 0 0x0) (br 88 (br 173 (k 6 9 0x27695b7c93a1ecd0df1be4cc0c8d8db41489595053a207592728da8b41608b8c0d3946cc949c5c60695d659b51) (br 178 (k 5 8 0x49ea296b7d1b0a33c93aac85ea8d2217a916fc0c96a1ecaab22ac1b4590e6065ea46a2c1) (br 168 (k 7 15 0x3046d8519164b94b2d0a551b06910c3519aa9d1472381891354bd123a9655be2446d25a81e548191481a959b71068b7e1e15f2b54cdb9399a27c8353cd73251343d2349c306872b2d32d30a6897b4581d64206a34e95e368452066d13ed166840c0cdf46d8341) (k 5 11 0x6d9830f09ab4aaeb6d45346364ae4e2b2db4ae5acd2864b543958c324e36df)))) (k 4 6 0xdb3459b1b23651b7c66a370f)))))))
(br 100 (k 6 11 0x6fb04cd2726fa0637d036099aa7051c0d1b43cdf4893349cdf4ad03609034acdb4a59b0b29268c7cc5) (br 104 (k 7 14 0x10f081a4d7236ccd44e722a30343d27ac846c0d3f98ccc0a5a8a72a0b348da06a0ad54f3d17e53887515396f85fc6d8e0ad28526172ab284a7468b7235131b66a1f2921e99a4e17e5c82ad448929eb26db04546b375819134f5be127a8a06bad65295a8992871b55cdf4cd272a293d6450d3d4ce372943d9b0b2931f) (br 148 (k 5 10 0xc7272b5226858c74ac9597a62c4cbf139a1a1662b6e36c1060a16db31e36cd27e4cd4595a92df) (br 152 (k 6 15 0x42ca746d7136c87d253f4cc1675055b56549b4a362864f61ea2c18585253fb4aa29ab058a4cc4fd35b4b156b0316946e16a3a66df23f39) (k 6 12 0x2e559a8ad2939bea28db8dc2c8d96693b151f0a32fccd0ab8193e63a369326a53a4edb9986f99aa79ea3f39))))))
(br 148
(br 142
(br 149 (k 7 14 0x6697eab304c344c11253d0d56459436588b2aec6364cd514b551cc561853cbd3d59829d4d2a59aab2ce66df1414cd5526765514a714ec560965514c5344a7548a9514d12a2a2b056a25e8998662b04b5515be24ca72aa8d6054557c16b9569555515a264972b728aa90df54972c5668299be5a94e2f7452d5a25eaac334bf55a2c6896a5f8f29b19a2fccd4597a68b0db31b) (br 109 (k 6 15 0xa75054657ae4c9141a1a26358ea49aa234616628a0d0d312a50b315831b0bd98b134fe37331131dcbf32e36c714966a7e8dc9c2a56aa79a22a49b31626a48b3a93515a6622c34f346330f) (br 164 (k 6 10 0xbcc9cdf43c515556fa4e2b34f49d4b4f61f0b216b30c72ccdfa1b0c255a2515521a345634d99e8d12a6631b) (br 159 (br 153 (k 2 3 0x11b4dd2f) (k 7 15 0x8728d263598a28d4edf49c147075b4545474f2a2609a3434f5316f8df0a322c9b6fc1d314ddb287a4f0b13d9ca5e1974398d2c37d27a1ab6c32ce668a931ca2b467a34468cf6862d49530551346631b)) (k 7 12 0xd90df172c5504c1182a0b6626324c13651985a3f2d28e4f696ada170f179296df899965f86faf3132fe86546631b09ed15518da1e27a8fd14b59c844d55615b250d5f4f4a7a2955a8c6c5a94b6fa1e515858dce6ced1)))))
(br 147
(k 6 12 0x3350f0df0df659666da7d0fa28d9a68a1b0e5b4925aa2cfc5feaeb0866b2c63afd1f8d88fc6db75d)
(br 135 (br 162 (k 5 9 0xbc92b525be15264cc4b1ae9a31b2269dd5c264bd60b2237ea34d) (br 154 (k 5 9 0xa7986b4b0485a7a9da8edf28e6ba7e95c6c2372d3658238b2298d3461a3757) (k 7 15 0x19a6cd753d2a2306634d2de98aa2aed8442a5a584d9ae86fd44d91b35da6e14265524e9b2caaa2335511b46faa4af1756253cd9988852c45dc28b1be86f9b2c4cc4b19ea9a32cdb60b145a55d5269a3667a9da5b65))) (br 141 (k 8 15 0xaea8268d14a2d4479062a8b5d4c94531551a0826e8a9aa4da2a9151586bb2d07d4aa6a629965946dd14c52bb352ca62a6a750da638f6562cb5d1574febb354b42e97a5892f455684ad526d8a75ed14551d4ae94f35315ae1311f6cac290b5d196619b689d14a2cb592c10f2575125498264a7a9695d305511522b5324e8a746b444ad52688a96dac68a0eac12e454ac4a2b466a16260d1424aa46d55ca0b1d8acd0b15497a9f92695885335864ad714fe826153d15aa3a83454d5a2d928e9583455b675753f19a61a26c951c66a272ba28ea2c6a1cad4910ac7b2858a7a66ab4689d44b55d56b12b0dc5472272b9a84d8f6a91063aa4cc32f58adf) (br 108 (k 5 10 0x145315354ad2330c28aa32c4cda1a2644eba539872d) (br 111 (br 159 (k 6 15 0x5752d4f4c18a1b2ec6599869da46136bdd0d5b4ed2330d4d64a8e32ccd2c58995d14750c765936575454b53d59986c525a59d3db1a8f35) (k 4 9 0x42c9d9435154d55e16a3cd485d7549)) (k 4 7 0x1352bd5d55d49216a7a8661cfcc7)))))))
(br 140
(br 108
(br 85
(br 129 (k 7 14 0x3f8da4bb45390bfa1ace25d1f631434e5a33f27450d2b3f92e9f93aa717a589a266a2c50d3123e824585fd35a24ad871b23a24f1d4d57e8996262b0460a7e2fd1653cbf61a8c4c51b4ed3919a5898e60a7b35a18c730d362f4d1304b1334955394362ca717c6b26e6e28a9aac4a09629ab3656df) (br 137 (k 5 9 0xc74acd130d5715b139ada8ed12b666b0e6a9ec6d2d) (br 133 (k 5 6 0x2568326c9aa7e28f35689434c5bf1b066a0c8f26dbf2d) (br 97 (k 5 12 0x42a7e60a3624e9ba7e97d0d4f6faf48b1064db1c1168f8d9829fb446684aa834d429626f9832b) (k 6 15 0x31c96b7c6fa5b3f19a4a9626fc9c29c8ba097a294bd2c65ea7e23ea3954bd4fe8660473b9cd4a3a733d26aa0d15a222cd15cc95d8ed6234812f5412c45c9629b12aa716297a632b6f93f505471b)))))
(br 129 (br 111 (br 97 (k 4 6 0x3a8a2b1534bd26e91a26a3) (k 7 15 0x4f435a3695a9c2c4d12f4c15389f47a268b14e899067325c4f98a5ca26609ec2c54e9313e58a2613d9aa7d7229ca944d8a68a6c2476b5ed3b42d7a5693a325622c59a217355ca8c4f4a34d8ee46d3b89a56c7)) (br 96 (k 5 9 0x57d89654cad04bd1463a97b4d146b2c74c508b29eea61a2735) (br 141 (k 6 13 0x2fc5ea769fa9cafb0c324c55398779344afd045f8bf28ca76498e6198a3a8c71aea352898a9cd15ed342a34d538bd534bf31da261a833d17e6387b23d41539161728f28d8735) (k 7 15 0x8789a4e9fdac4eaea2aaa37b26b3b0935f857662b0a8230922155351d672bf33516638bf0c9989234d5854e294a768ab4aea72b18792753b4ac9b1ec931392a8f24ea7ea323d4e2f53f3e8a52564d8f6a724da343)))) (br 133 (k 6 10 0x26e6a28c4717e47434ad07135536826f8c768c6c9593f31eba28c58a6c8f27e5ec1d134adbf2d09b24dbe6b96e22c932dcd75899b0f) (br 97 (k 7 15 0x11b5152d20d0f051c9d0f4d8a2ce497a158149d3f2729ecd4df8d91b4fcdf49e46272a325cdf43c9a9bf1b89af43061e3064e2734d14d2f67239cd42c5459ccf50f8d89ec6d3f49e4646e26d1051d469ba1a9e8f828dc4bd89b1c5297e5397242893ac5820c71b25d0f4fd272047714a4ea5e89b1d6e0a2b12bcb931c57a8e5caf5bf2b) (k 8 14 0xbf184831cd231525b8f642a9d7931c54a564596e63d044097aa0895528b72b562d108746902a099224d62df2564a8296e2af4ad8316f51e6a9ec6cbf688a5638a2a5a8da86ad1ec8f41c32446ab58edf11b43da260d8e46d7ab70d18d98ebf4dc4c4fd351369d94e6faf4c79ca4e1026493558aa4b2a7e9a92a42af42567e2fd8f4129a08553d9d8b5cd1f5ea829fdae364e49db1c2f69dce516b198ea7a835313b4f5bea0cd4b5c6e26a3)))))
(br 143
(br 102 (br 147 (k 6 13 0x50c834f92a65a363e8cb45cac2c54628d56db0a36db0c32cc34e8d611695294c3695122ad8ac71b6264a530d594e962d1) (k 7 15 0x2f34d474911c5323e8db61b1c56d539592b32b2fae8c75467a2c4c1162c09835d1623ad04c328a27522d131e6a10a4ad2a992e5a1152c128a2eb442554595a726bd04214954c9a269175689b66292a519d41d5a2d8b4260cd42658ea0b42514c768a969a30c5198685b1ca94ad931b)) (k 7 13 0x30d3935454e862ce5661a749e9b67f0db609aa50596c514a5eaca5c8c9a2848b0c55a4e722ba992e4c3968c729c689b663a4c5596e9c9ae731622b5b74325e6d9655053558b0d82254ab42c4aa5ec14b8953444990661b1d3a28a4aa6a6ab6c246caa29aa9aaf424d32274c151539a0986c75186b95a64a8c9588b6b9cc931266294354c9328e8228cfa68b1d531b))
(br 133
(br 129
(br 96 (k 7 13 0x26e98d74a086ba654128275a6dd451e9a5054d95a77851be2ccab36d3240962c518e6d97e51b546497a145a1175891d4d55069b650bdb2ab206154c9162b0a99a69aa29c8f24cab31dbf2d0b33167e545755a53f958ba8409d6cb51605694fcc59894328663b7e5b1d156a697a2ad5d61d1b534bd538baacc51d75634fc1af755756757a79be6568335) (br 106 (k 5 10 0xe69ba46a91463edac2cc8b26ca336d524ed3c18e41d0c8f51b7cd1) (br 111 (br 71 (k 4 5 0x1624caf4b2a6a62ae4d1) (k 7 15 0x2ac9325ca3135bb8a3b5858cb541236a3cc4649233bb392d5048dcc53548f2e1ac831564e94641d0d23bfa9c4d68698a4773262919163d92e4998f5b2629da469a98a29c7629c8b2ac8e29893314bf4f1925c98a770c927d9a4a90e5e858a9d31344bd4592e13566ac4a919ab92f55663cac5498a5892d4d4c52c5722c427686a7a8d922c5a29b)) (k 7 13 0xbd31cd10cd4893a4b98e2fc52a8a990bf29e5a9f8bd2fe636b1629ea629ad745f9726499a9d93a9ad3d4151d0ca1d5c326f222cbfb5a8268842a7e56916a724c5faad9a2e4b3afe6db2464a46bf518b8a65413458f1b))))
(br 135 (k 7 12 0xb328d524292ea723a9a91d42b0211d59cd49acc4cbb7d3c152a732d476b26a42b449e962344a920d362b763459354993551b7c182c5224aca7a98a375d4c916135a1a6d3b1dd5b4adbe68b1c548a74fa56639350c1a6ab29acacc726a8eb459614e3b996a927cc7519b636daecd) (br 141 (k 7 11 0x283354fc539566b996b5af45fa86a0a7e9ab6c56b440a74ed6252aa66a535356d93b122abcd5a2cd09b2dcab5491651e7e32466a45a22c48b2dccb5eb7c5cd6756d222774712363a1936147432fd5a4f5232fca336d92c7) (br 111 (br 162 (k 5 9 0xa3cd4c9ac6a1956a3cac9aa57491354ae86197354b52b4f6c62872b1832dc1841993434ae473f) (br 168 (k 5 10 0x31d69a1cad3b25723614d51aa9ecc458d4395a932d) (br 150 (k 6 15 0x55e8749306c99261b4a331557b1b164d91d5368665cfca39696c4bbd5e873526ab3957a1cec51a7a658eec7262aca9aae93b5366b130b39b47f31ec6334c7a1a272b) (k 6 8 0x135475312569e96351e6a98d74688b92c66a9d94f29e4631656cd1471ae6a98853b2c8b918cb1acab95a0ec1)))) (k 5 10 0x254b4d753228ed628c735392e41d2b45cfc659169ad5c4c916c7)))))
(br 98
(br 129 (br 106 (k 6 11 0x26c9f2cc599af6b03da65666d9844cb0460a74548c260b1caf27a2cb1325502308935891360b7c609627d) (k 7 15 0xa7214c30a8cacd724531a696264a64488912559a2cc814e93e3353d8e97a4f49d33572262ac9229927d35204bd548c3649455d4cd4b58914548a646697562df0a3cd55d4694740a3a5391d4c92d4d455588812c49943d1d12c33a872b46d260d6cba8653cac93398752048d16696a3a993d8a6d3ca6a65b625658a3a9929d56c1)) (br 111 (br 97 (k 4 8 0x48a1ea2a5a24562b34d4a2a5abd) (br 137 (k 4 6 0x15b25a9db1d351664d883adcac31d271b) (br 141 (k 4 7 0x2f49d2a48331c5498e9b0a93058e93) (k 7 15 0x1753353d9ac3d3749c8ea7a64adeb1ab73f13f5393e4193f12723582489529521e9aa5a54ac4545494d61f2f598ac96297acd43a3858a1e9faceb60a958a5eb31cc834dcac4fcc62989528a96ac5674bd3d5982c5ab59cace64b4f632d373b16612f95a7629d9649d467f23)))) (k 7 15 0x30c2a596558cb2e4ab156996d827d7f6d9974f5ac65a36a787b0457820d2314cfecb30e4e32d2b36cc387833a1e9924429d325c9629aa7adb0b624922879629a94aa98db3461e9a48a3a3e829b5d65a766d82e6a34d959aa8ea661e54d234742acb329aa1a8f2b2f53291d746f938544914c4c143d475e69a6aa663613d334c1659b70fa79434eca3cad230abad8cd1754c9026aa8b5159656a3c6e82c7)))
(br 88
(br 158 (k 7 13 0x36c264264fe87b545e986a33c8d52fd3a344d523653b5cb32fd5303091b448dcfca2ab25c9ab034e8d12f4a2b2c95325522ba54af4cb2ca9697a751392760689a36d53c854d766adf0518db40c8da06d13a8cb75616e22ae56a9585a0ab21234c8ca56b1359a290f40c2dd5ac4c6c8d9c66acd) (br 173 (k 6 12 0x43c40d0fb8dd481a945654159d3f51dbe37caf878ad55d3946c36cbf6a9be48d460651ca550d9b451822ad3ba2d9446d2b4edbe668c130d5d5149db360735) (br 178 (br 111 (k 6 10 0x4b428d0f96d9c9cd7430e5745103b3ac683a379f4bd592ea6a93a308bd489822b281b0495a36d54e57196848a63392b2c1256bb51) (k 6 15 0x11330d2b29c958db59d5d524a94ac5ea77358d895c6e4ec11aa13ac928e55b0c28eae9732d1f53507d22abb459c922bd3554626aa317ad5548752869caa21cd74b0a555735498cd58303)) (br 154 (k 6 12 0x5597a9d8a2b6c55aa53b3459b1b0c3608a730d9b0f2768da56df186608912a4b4a5aaeb044eae4c3c88ab4ec75d6937cf95d504b930e2646d5737d9b03) (br 150 (k 5 11 0x2660613695a37476fb54cd0ad3557581895a3697a26d5615756f97566dc466a066aaeb59) (k 7 15 0x24e8db050f2a49d20656a94a3aba4ae1e4ecc150672938aca46a0a372b159504af959273f247492568dd1dbe15e37d5248af559504acb0cc911b6aa86275be48ac351819591af4120eab9b96555f55e8264d1ca5669274e523b7d1420687a7275b88819d682306b224ecd40d4a0a96497ed523ca313e48b7ccd304526faacc3e8b752ea40d4a28edf23656951a0a72544f2c4c0c54682c4b368b6d))))))
(br 83 (k 8 15 0x4fd2b1465589328cd59797e514a550468a8a52cd59b1b0b350e563349b4be36df03193f43659662b2d12cccd61c3c4aa8a182bd5357110246cec850722f74a36a5428d926898745296ce14395a5a955041c8dad2c744b5418dd14a5183356684d54743186648bd51ce4bfa862065a9ac6db6614b2a8adf5848ed0eb30312d2744c94a4ece49cd34b4b1aa2c6c5e9666b9864e572a381898b2cab4eca32cca28fe51c8c2a57a449729ac0d416f8c94e481a7287a369ab448dd059b3d) (k 7 12 0xdf96b544c96b16edf6a899356b35114aacacab94d41aac730b2432cc329a9ac6d8e9394d594d54d4c92e5be14559aa25fb554d56606139ba94a4ad3487cd59ad10d5595353258e2648b54a046f975294c94d59a58cd71af03a88a1a475d40e4f41)))))))
(br 108
(br 164
(br 129 (k 6 12 0x5a430f4a2aa95955540f23d09532a6b1460ae2accd45a4c9a88c926636a191ba694b4bd5aac951335592a34b6f8a1d2cb298a9acbd832b186549726391b2b4df4e68ab28df9a8266a31b37d8b3d) (k 7 15 0x14e6fa6b394fd27296ad93643da29a9162871f63b0c68aac439864c4c11359eb448122ca953881504d118a9acc57e30cc114645956a96b8c55946d4d4bd3468627ac337ca93460f1b23624ea5ab25fa5eaba18a1ab25faad061becd2fec62ad1605b63d4d58da2a0c6d4f49a4617e66c6d2d1bf271be93a5a62d3497b05872b1be638c7438639af4b3c971536b253c17b2d83b7cc75191b49d7f0b))
(br 129
(br 149 (k 7 14 0x50cb6a6aa1d2d3f2873330eaaac6b589b22c5e99aab156c36f84c9a39515661b7c539ae5f8bfaaabf6b8d8204bdba9d48515653d94c54d5835127e85a664f5552aa62acecda8654b7ccaad71b2daaab06a3712d68d85398713d332f46c3351333952dfa8da49e97e5453d51e3646e860d73d06b4f8ee5391661b35136f8bf44d834117e89a5e29c449065aaac8b0f25aa269b30dbf59) (br 137 (k 7 15 0x147147b6ae34b554c52b7351be29eb3e1d0f55455a36bf978c16666225e6fa36addc67a25edf46e6b51055af64dcbc4f535bcad71b146dfa8da44cd354f4d1a184c96a68aad7b1ec9b978c32a245a8dbf59236a39575454f57e7a46cad9aa664cdbe2ea6fcd583410c735c4594655afc55e5d522376d4d8ad99d1b58ef646d63a19825c4b8a957b6d565a8861dc4ab2a260af66b39) (br 161 (br 152 (k 7 15 0x17d055b329add6e6a32fa228aa4296a62a6abf2aebe94da8cf4bed652f17db891b5ee446897a2fcb8b04d12f56a0c954b325edd50a1a3756954a2a4bd628a7dbd6d5655b6066b4b043ab4df4bc6b4d9070f0c9a5aae5c4d14d58255e3741) (k 6 13 0x14b181aaa96a6adaad96d93a8f1b0b95598e2e54e5fd8c51a36106bd334c526c5e99a5c945416f9a3510abb1aa2add6443da250aa339)) (k 8 15 0x9ad45594e4c5236b5b16978c54d58ba5a673115798ab2a2a829cabe4c4ad565414e64616b346a331978a2d45595045289b5a947cb98b3153d9c98a822375156446ea262a6a85a67315fd5451d3398a7e42d5148d45263354fd4151e3642d824c57b9cb5c3445398e4d586106a9345ad5c5355fcc44d5479ed06362fcd75445faa3319c89aafcc360d6ca88c2688c5ad75197aaea695a345519ca8228eaba663154e28d574db7cb5a972f13385d34adce6634f))))
(br 149
(br 152 (k 6 12 0x618c39ea27330ab50cad99a274b29689a7adf17e6385aa67a51c4344d6af97f4d37d5618e649bf131e439afd365c5351bebd31cd161c6c46d43a58a8c6e7b3f0c344e372f) (br 172 (k 6 11 0x41c558ab58d2330e7edf0b717257d0d562ad262ad82305860d6ab42dbe89ccc6896aa0986609be4da1727) (br 180 (k 5 9 0x14149c9b42cad12761ad69994b4f6831b0ce44e5a54a82df22685c1d2f) (br 184 (k 6 11 0x1512eebfab66556b57c9ed056d1436fd56a31b13f85838894792fccd536a32d09eaacbf5ad6e608ab6f8bbb34792fe3637c7985a2733) (br 192 (k 6 10 0x1514f455591ca95fb58cd2fca6cf547a0c6ca098658d0b544c3a1982175326ab5f506366fccc29aa5d44d63c91b5f8bf61a1727) (br 196 (k 5 8 0xc348d4142c6193d6f88537ca9b59472fd3da0c6c898f231ca95fcb45fb063c8afd467b27) (k 8 15 0x266a3ac6add2d6711bbaa9a5d545aab344b6daaac4c46eea5b6c6a5b1a93cf461a468599516d6672a6fd2d73506365b4cd9694b44e661bea19374b3364e41d2f5d466aea8d11bba90a60ae483a8697e5527aa8b9aaaa0c6c6fa268dccc46e9b279ed44a2aaa4f51327cb22ad9557d022173352d3f49d8d515a232429532ba9824588b6575a8127c85a862ab4b8d855a4685d0dbe236b713d55a16df3064ed10f25faf6a391)))))))
(br 159 (k 7 13 0xdf3053741c83b45352044db1c26f066194628ee62a5ae2a4df30c5ed44c702e96b519e99ad127b39a18d15060f1b0d78d91b98a6f3303ca6ca3a1a6e83c2c4da72051a6e86b98a92f49330daea7d4445d667b23) (br 154 (k 8 15 0xd89aea0c6c619bf2356496ad2a2a4637d0f97831da355cbe661bebd1bed131cc18d8ada8f1b23733a08ab19a5fdc45595b285795b6e2d1179358875e542c72cea7b52b68a337ef26baf67313087ccc57e674b89a8a14757e66a5c4c9eb452da0831986518da34dc463a5aab2a437d4fb89a260adabcaf6724fd0cbd9335ee72ada465052da1a4e85c7d371864594335e16174ad1c4619be5398256af457d2f56d57ba982a8b4430646b2b1e3731) (br 104 (br 189 (k 4 11 0x26d859c861ce6ca5aa8a65682acc4c61c1d1f) (br 194 (k 6 11 0x50626b2a8a8da473931aa2945594a52868d9fc52e2446e869ba6c46d564daa56d9cdc44cd6749e8a32acb59) (br 199 (k 5 9 0x4bcbf0b750e6687a4e41e36c31839c85296b3943d362eaa2acb395055961c4c26f3343ee30b) (k 8 15 0xab26d0f0a2acb139c82ad6f39534a9999078da2c99a1f0b28685856a959515b65516265f91348d0b8fb1c9f05cabe2615a60c4d8e2d6464f55514d4e5236567b43273072ea5372a5aaab318d826e73132adbe858595871342e1f670a5dd4a5d94b5898c350cb591939534b8cf595272b58d91348cc342e1e2ca9ec4d0b99aaa55cbac6d8d59d39a0a4eace8c91a16262a2d9d730a52fcb598d0d13505078d8c342d5987a4f99)))) (k 6 14 0x14130c9cab298a82a38c1918611bcdf2b65f1313943e26a5d3c18339565414c626978a39184dcc6164c5518dd0ca5a72a0a9ebf06fd0e365fcf42f6a89533989a171f)))))))
(br 143
(k 5 12 0x3046da16c90c12a589283592e569326569a868a83430bd98ed131541a1b04d5a49355267327)
(br 98
(k 7 14 0x5498e3d63485132999bea8ad443a266dcb428ecb2cdbe2a495b1c55a9adb2573f8d89999659cac95d0e4e166558ab54c0c81b6ca5a6640e5a6fcac37e563ba9f3f12d819694b61f710cb36aaacb532aca5446d0f5acd66229ea09be53e1f314dd45a4b0444c5ea56a28e63fa5a42b2cc36f9512846f95e17adf96cc606c9)
(br 133 (br 104 (k 7 12 0x17ea949d0343c4aa0e21c59548f289b7c81a1e93895d45372a3316ab0a1713aa0f51b28892366fa1f49694b95666a43c6ac0d27bab0446c819beb950493a36ce89fa2699b7d0398aa559ba92327a98c6c6fccc99966a1c3d27a8ad424ea24ad13998bf4de4e50cbf3060605f94e992a4b9a8ac33d8da1ecd) (br 100 (k 6 10 0x37d2b1bf03122a72a45d4d5a883fabe95b2b046f98e27adf31d5260903a7d24cd27aa89124f4894a881e154aaaa8a55545ca8956d44a8ab7519555514c741) (br 96 (k 7 15 0x10a4a96a9ac0c6d99b272cea1b7c5369e4d6c2568612d2752a23aa55654d4b55ac54ab25aacaa4d360626a6d952bf2b6364acb2d648f32c524c2aca542ae9e56d2dbf3127e36d3f8dc1c37cdb96c4d37) (k 5 8 0x35c152bf8db1c50d4f5195217e6bc6d6a18eb556c0c4ae5a8989b44c7b639aadf)))) (br 158 (br 100 (k 2 2 0x1b6cd) (br 152 (k 5 11 0x344ea6fa9ca50d11a29b4d6060b95653953b45696f932b5214056a36b568c0c68b7d4ea9) (k 7 15 0x151819b6a70a966a066f96a9c82654d8da66cd27e4dcb34cd234fdbf395844e596599870f145286b516ab8932a99cc0c87a075953b442a45b852d1539a8abe9ab35a34920616b1b66849aa5512f2acb366741))) (k 8 15 0x152558558e339564a95448d60c0c44aa22a4ab334b50a3704ea6a8d744aa2545032cd56c19ccd45a63650e072b4dc544a1952a8b06069f90395cc49c935a89435b48d57d518194b46dbe0a96095b0337d3f9883357254c6e569bb446f82fc59d1d82225934195a6e2e539286137b0ab3435b6678d0c99ca3696e866228640e673123707bc8db143819b640d1b4fcdb99cc6de13f4d6069589cd0c8d2dd5f99cc549b2898c0d0fad8a3d04998c181b4453c4aeca52e3569818ab24ca31be2a55560c0e6650cb332d8b52c9fcce1e8dcc44d6366fc1ea2a7)))))))))))
  · exact (br 138
(br 131
(br 104
(br 97 (k 6 12 0x97d55474e44a99a2232115e952c4bd698834e49135d6e62ccc69aae4e54799c4cd194d2dd16c7947475574cef65051f4c6a62c67f1b1a69f92e3b98a20c97549825f8c55e8a95894edb) (br 109 (k 6 14 0x232bd24cb12d4a9122c5232464a93990bb192953475499069f06923ac51f55a4093252952418ad588c52a4b14b8bd47b4c2d499315415351d2f636bf) (br 105 (k 7 12 0x60a94a92b45692ab52c42d8d61d8a641abc548b5568ad58a2c5a8752856757a3c588358f31106b1e6971d4a44993245ac5135688e98458c4483107535285695e47906a52657ab70569ae964bcb152d13ad8bd20cad284a92dcb1458a5314f697) (br 141 (k 4 9 0x16754ca5ace525395053f4c6a6336662fd270b) (br 133 (br 95 (k 4 7 0x3142d2bd2d4cd99a2c4ed3717b31475174b) (br 107 (k 3 4 0x266899268b) (k 6 15 0x931ed1320c7306b20d1345ccc25471264a1246264ccb7a671335876485132c48115a4c96e3b4983a8964fa2ce622d1e3d85291e4a95a8b41abc899263d906df))) (k 3 4 0x17e5ba2c62abf4b))))))
(br 109
(br 95 (k 5 9 0x58c42cc5a087344c935a9861528b53c6c418e6298419cc9314e82458935a94ebb) (k 8 15 0x3ea2c988fab52c442d411c58264a5c4592e2654122cdf41888c2ca9234834995d504992d5a6bb2824583b1ddbe5aa8c8590649a7c4192a254c689889254ad17a618c35db4acbcc51abd83ecf4ad25464d7351aa661c7c8f041cfd1b6497a5d986cbcc55213f54b2451ac4458b6988ad3254720dbe4b9639f95346d46bd30c5ed464ed1b5559db1aee32a70a309fad4a737d46ad09daa6ad6f8e713648a0a6261e9689ad4b1698912276b2645e55d52d4689a9d7a61a6c16adf8988e983412b49319256a643491a4dc95498ad4c90eb5698a9a6d1d46c912f464a3648aa586264a92956b13744b23411263d8933f92e21ce6b512631b7c6b126529a65304999c6b25eb6c35d9534eca9b7c5b1fc49aa629d2cbdc6c2eaf68d9862996abb538df236a99cc2f91f6329a9ba364dd1b94a4d3ec5))
(br 144
(k 7 15 0x14b5ec1174b5ad7b8e99241a9cd70af08b28e62a0d2d7e9fc2c2be164db1424c5253145afcc585866c2cd751ccc9f93d4c4d72846bc2cb714d2f51a88a7a9ba82c59996360d7328c27c8b2f58257cce96bb1be29cd7284b71924fd766bb1666c32f64c4a11c549254bda58b585a2616a4ca829bd2cbdacf131433313764d4d8ad3)
(br 94
(br 98 (k 4 5 0x57b4c4fe664cda6bb2a6c3) (k 8 15 0x2a4830a92c5a641a5c9f1165aaec9b30c8dd9c6990699a364d9873f1be2624accc4baa66f95f132c42a71362c6b6fa8c8385913226af35ca34d84aa6caf28c42d371c51652d0ba788dadc9b22d3222c5f99cc44c93729e994dac48599222d3351b05a629e6fa168314fa5a364c4b14cb4ca31525ba7f33266698a360d7576ad0c651ae6b1857a6d5d20c569068b89a661319d876a3574830ad5b98298ccd764cd86a711616b0b899062175d29cb551852ca32be924c6a70b998b54ce36095459394c6a62ab394a6f71b4cd86bf))
(br 84 (br 169 (k 4 6 0xa330ca713649a16619a749) (br 174 (k 5 10 0x1374cd3b30c62c2c146bb34d5a8996e539135f98749) (br 179 (k 5 10 0xad254cd15a4caec51a7685a2658a6c5d96e66a84b6ac649ab69da16b5314bf) (br 184 (k 6 10 0xb12645b992ad192a53544ca9e28586cd1762b546254cd284ad8d8ad315a612a5698ad3a5a762dccd316173f) (br 189 (k 5 13 0x534754a51d3554240d256d3145f98b612c452d8b11) (k 7 15 0xbf2548d30cd53345d9622b57e668bf61a2c335ae5395a3b1866b9926694a6a8bb34d5a4f0bb30cbfa094258ac24cc8ca9cc3c891d44a73b70958d9768593746d8d47d5a6b94f8f16e66986539dc4d9769f12a9895a5098a5195f6249e99ac58d8ad26ca1236c569898a22535ae5098ad3a5856942a33145198a9b9d8c52de173f)))))) (k 5 12 0x66a7b612158a5b9433324c20e369b28c4d96a5b9266093321c9b1294aa4d8b0b))))))
(br 107
(br 137
(br 151 (k 5 7 0x46d5b2ac22e7ab6a629513355986bd062ab4b3add56304b761926d1) (br 141 (k 7 13 0x4d45598630e6ba30c39ae3c5256355d4661dec2dcad3255228f3561a2d670b55588f61af42dcad559a6d115b65c469fca515d161fd6f1ec52eceb1ab6bb87fa3a2d4e5f94129cb5519a65dc9aa7b6f0b664d1c64d5d8703) (k 8 15 0xa3117330d5d2d16b188b99b443d93b2775b2663fab74b45ac7030b5344a5458346668b43d56bd17b2d08d45ab685858ab60668a4230ca72dd7a254ada76bd96e8c98b033445baf6aec10d121516bdace5e94b58e062b2bd55d036082351960c0d476b0ab4ed4a469214d56a20c772a468aaca75e88b4ee0626eb725c99a82bf24c68c2c3452ed31a6a4a6aab568ad0a55b96a61c0d213d89d90f03206bd16e49957672333517b214293329cc32333540c9ec851e4d48d30cb54844b94e61af58227a66c845a95b3515a5ac0d4739)))
(br 143
(br 144 (k 4 6 0x97a8cb716e5dccc99b0c978d328d833b) (k 7 15 0x8ccbd4d112236a36692a6295a34c5b93669c6cc33057b491875e6c641a822a49f0b7bdaec4bc532dd768b09527e368399852666a3c6d464d94736e62cccbd61862a7a97ccda634c526671b4e6762f49527e473506b14e6639ae61e53d2c49512a9f16288a5da634d3646c5bccd8625ed326e46d1))
(br 140
(br 141 (k 7 14 0x26d5581cec438f266aec5354591cfd470519633b55d3d48d31818a3206325468b9fdac81a6b7913d2c4bf818792fd3619c5b1cd562f4b14bda6d119aa6a7a33466a76409f4c52954d4f6924f4a3538d1bfd044f4b14bd4a688bf4bd7ac3) (br 151 (k 3 4 0x34ca31a65d94723) (br 133 (k 5 11 0x45ac2a0c0d2d34e6e34e76b724266ce4316425897ec1) (br 157 (k 6 13 0x2429bc0c9097763206b9ab45bac69fc8cab34c2b5629097e66ce46993655a3c4599a56a8c81ae6919a651b043454f5060653d415d95757) (br 105 (k 3 4 0xc128cb724739) (k 6 15 0x5e8debb14162d76d5b363d8a0aeef64dad6478c15196343c50576c5c8d6b5b94f50417b3fb3afea7a8e87dac9b1477b9cc0c48d6e6097ac3))))))
(br 158 (k 6 12 0x13f51e06486673913f10f0399a8f112e25c54b8197a5b67e0d1699875b59cb9cfd579ac6c4d6373b1358dcbc5067640d3b5069a2933340d239c828da73f27d212c6cdab656e670388a5f37) (br 164 (k 7 12 0x13f1292f6fe2b6b6b38d1ab868ab48d2f67656e662ab6d9fc6c3255a8ea5a4697b3926655a162dc69aaf7fa68b1d5d1e4ecb75189aaae61a34a5dfca5a8d6b4ec2ed7e51d35823252d4754d2068d182bd3367337) (br 167 (k 6 10 0x4d4d140cba8c560ac696d5c68b1e485398199c9ca233f21681856947034853f9c881cd6ae18b034d53f88a5f31) (br 170 (k 6 11 0xa0a730327297982a0b453f123aba7297c8481ad69fc4442d1b59da21415697abf13769a1c8daae88a54a3818a327297db55f9fa4331) (br 152 (k 7 15 0x1574bd0b1114bda6619578db1e46eced108d446b6b3a6e34d1b29d3330cd1b69334eebf3f068a8aa0b4c29c955aa82a3282a5b0e362831b51d37858699a2abc6e773508d2f6ea9998a4d4c51335fa7e58946b7ab86997a2d579346160ea43c7559b6d2c5e4c3a58c3abcd5452caacced418d8a3a833343ca2a833746d3f88828e22ad2c53b15a8d2948596ebd9cc0cae851ceeae9ca5f21) (k 6 12 0x1454e666ae8889334e51a58ab6c30310bb0cd44ce52bd48461a829090342e2240d216093b97b14b4b56bf8d34fe722ff294e69a30c616081b8ced355e5e2b6cda42bd9414dc0c69c2e22d1)))))))))
(br 104
(br 137
(br 111
(k 7 14 0xad474b7106af116859069b88e9f53128485314b55b85ab16633154e63a4c1ec8b4ed6e63c0c628459224b8f2b75692a12e49ab4a7255625a8c55784a531504ea8e94a4cab49563a6c5ea8258a6aafa1618aad4e4914754e2ce9892ead295392bcb531536db)
(br 141
(k 7 14 0x4cc2659a9e8b7304995ece42659a5ea44529326090a4a4e34709ed252f4a531628da3a8fa504afaaf3127b495289ca7a60d05314a56a5ec744c90a4a841abcdb2ad260d68f98b3527329474b53889322c62a3eab36ca72bec6ad)
(br 96 (k 6 10 0xc52d43ea94538ee94ab45748fce52f56cd41291f1d9192d4fa6453528af41dc56a8aa49854a59d1f4c56a5e885dfc61ab8b6ce4c54c65f1d) (br 91 (br 151 (k 5 11 0x54c3c912b51d07d4dca14c55a6698a3b19b2a55a6299a552829a9228ea243e97ebd) (br 176 (k 4 9 0x336734114a58d941f58b285315699b294d4bd) (br 181 (k 5 8 0x27acac750f58c8e97a5a953b3941474b55091d98a3f39) (k 7 15 0x13342c3eaf2476ce98a2c790614f63a42d5a54e1eaf21655d8c508fa98838a42d79f43eb5e474dd674c51f458bfd2d3314298d5d3713655a9767578499f4a147ec62b57d1331d2d4bd4f5a739141529024c4692653994941644292849ca94798ea6a1f51f668a56297b75)))) (br 86 (br 171 (k 4 5 0xb59cabcab10b2ae72c7) (k 7 15 0x59d3147c7d08326d5e10e85a2cd3639277f0ab2bd423589731e3e9899c9499a7b29ead8a7ca4a5596d2aea6aa9a7a1d4b12f5298c9374f6822bcd34de632f2828e8a9d9c8ecc51f9cdac2aca75895e15257a1c7142d8e5a97b61)) (k 4 8 0x27b414a4bd4748e90b5b4a15f59a4297b39))))))
(br 143 (br 145 (k 5 7 0xb7304a594b60a721c49530c5f97b4c2b5396996e9b) (br 97 (k 5 11 0x7b264529195ea6ac12dc5ea6a2f4ea2599b390a952a6a5ea4427298cbd3d5297a66a6aa49b71d) (br 109 (k 7 15 0xa4afe21a7ca78dd4d2718c56a3a6293e548569228ecd55f3154e156c9b04bf93ccc29ab52c4ab3049912a55ab46095a4c9ec56c6d3e12f33aad1635856b045694a4aaac7f2f51e23c4ed7a5ace45a95656aa658c4536d3) (k 7 13 0xce548535cce7632e2b1aaaa4ccc27a3caae6ea48bd3889f2b52a07f5596e4bab4a694d8da229f0762934b29a369dab7392f82ecf45eac5210ad31e36953b87d2f4a68e2ad02f1c55b393594b0bda58bb3929698cbe3ad312f4e462c444a8f258c6da63191117f4f9222d55aa3c6c29d7f8dceea69b)))) (br 155 (k 7 12 0x4d9230342cc30a519a62ca4bd56a8f4d2aec117e668cd0fe69ac55a484bf60ce44ec9b69aaf2f0a3a72b1204bd81881a6e7691b7c2a6df4fd2752c93ccdb69d97530488a536d2a45eb1455d5aa3a7319818ab2bcbf2dc68d3b5796e55a069397ec18596547456afa8ec4456a3a9cb0452d5a9c94b8ecbda731) (br 158 (k 7 13 0x14d24e331b52cab23763119a9ac62bd3141cec4e6330348c36d3e2e89b2b52f37e4623ca12ab4d9c9034ed2f2ad1b30c2d49f4e4b64bd3b439be9b98d6c273198192f535a691d3c5562297a8e9c85ea8258c6d4d4bc66ce632bf) (br 95 (k 6 13 0xab27c4fa0c9513e855e98a668f71b272a08bd8da4e58adcc1088982952d4fa3691114eb58e84aa9253c6d2f2168dadd7b31) (k 8 15 0x17a63962ad12f2c4af31d5b391631b37c2b562b72364192fa9a760ce57a4c6320db62725eb6cb78184ade45b21da661cc49c9be5b8df5953998d24618d352d2fad89a30cd34a939a48d359d21418ab304b731cd330c69cbd238cd3c36ea6398c546d2655a66314588c13157f8eae76d819862364b89fd4ca66f8c6db1b6931731ce361031b49aaca991b3068e9c922879539fae70312181c8cc38c890a730330d231bf732668da7331a484e6330348e9ea7))))))
(br 137
(br 86
(br 98 (br 94 (k 4 6 0x2666f8ab448ab2ecc491) (k 6 15 0xc91b4d54645aca44f16428238a32648c4591b53597a366a97b174988e2b5224c16fb6c4b94a4c8a65f906578a52349910e4ca5b4f48d0b4d9a626556c709b21c9397ad6ab89dd049128636a9)) (k 7 13 0x8d32499a768daf45253531e7231daa41c2c7b17a050ccce298cd51942d8eab1aa47a5e2a5352d541466364cc9e4ceae25eab98c3b1164314c4c555458ea7b5788b2bcab20d5d63b6c4cd5746c8f6da4c4688b20d6e16aaedb5194d6622dd19aa96321d1e2ac9313345d6d4303))
(br 98 (br 141 (k 6 11 0x99a82831229494a5ea835526660a825ad1c4c6062cea39bec7a4a6a505522a4a56d9294c57b1d18629db61bf294bd3b2f606c9) (br 111 (k 6 9 0xc30af4d8af61c8429d3661c0c20d6e26c9152b1cbd11d2454e47491639865e9821e4a74b5633056adb) (k 7 15 0x5594edb2f48ea1e48c0c2bad35d6629493d21e48d76829910619233aea36ac7575ae069a91d43d8e5eadc2acbf29e069a8bf4bc4ca1eab6392a6985fc7491295b6c114a469324897a5490615281b4cc7284bd4d8d3478c74997e5b854d05335794ed5))) (br 74 (k 6 9 0xc90c32d6361871b13a3c36e367b19241a16992a654a069a9af09e3626535575213da8c46a5a48992c1) (br 90 (k 4 6 0x11d23a4be8e2f4db40e733111654a06a1) (k 7 15 0x1495b5531b4a519585394bd5314335232c713d46672b0c849e8c94755d98a32368ee136aedb53514924e66aec2d192c58e23aa123a58a733d1419c9931981931464896db5446d6e6a95f4d4593267a11b81946b716f0b4d6625e54f30c97d7632bd)))))
(br 140
(br 95 (br 97 (k 4 9 0x1b62f50336d0a2f4cd338f71b23681a8cb7) (br 174 (k 5 9 0x94b22b8a829121691a0662b0426f4d81a4eb70a9b04b761e07570ada991e56c73b1a472f) (k 8 15 0x5dcd6a64197b1b24ca32ac4ed5e24e36db48c5e8a4a9aadc6c56ce4b73070f0318a524a2cd451a769196781b55292067520651b249a881c6d3958993ad56856b2481859dea42a2b569a0a16a92a589f5814c67a11b81976c914d46e0663ca450b559b41053a8ef6ab8ba9835758e46558abcdc909639bb542841acbbc394ead9d8a49529aab6eab1ce46aac2aba72a326a4a9aa62b04c9afeab94660c8e0614d24cd5306fe4e5462f6b199d1f032f6c3aee174f))) (br 143 (k 5 10 0x17655897d6d5369953525358da47411a655d3c2f6364ba46559b6a72369196ec3) (br 155 (k 5 10 0xc125e6088a5bd049f96e55a074f176579bc2dd766da06a70b781ac6b5a765d8bb91b7cc3) (k 7 15 0x56b4cb72acc34bc6a96e6fa5e1865f1be874bc791bedbad92a9b23626a9f97b1ba988d95aada5f536d9261634eecebb24e466189da46df23cb70bd204c9b3c6cc1818bb36d0309dd9c9737d772330f2e54c5daa65ec6c9323660c0c97b6cc3bf810931248ba42c6c669b697ab49da4681b7c5da5e91a42499b6d5306e648d2f2acc31be60c0e9ea7))))
(br 86
(k 7 13 0xbd17aa3099a36c79aa4e10f334ec9954aec1eeb6558d68d93549ca6b986606714d0f934bc8f318a9abb2741b6c978bb9a96f2313526629a46c72c298af576558bd4bc7969863a5e47a36ab54cbb2364798c5269a64a6e38b4ca08bb49eba53a0db6c5)
(br 83 (k 6 13 0x61c4c66a5ec6cc348cdb09a97b1b5d91b5bea64191b558bd61a4630c27e36836d8db149c3aee663052ec5) (br 80 (k 5 8 0x62d2426cc534cc363d4c3052a669aa2ec9b2d46f30d8b3518262986355a721) (br 98 (br 97 (k 4 5 0x8f6dc44a4a6a5ec6cb7) (br 145 (k 3 4 0x17ed52dcc1) (br 105 (k 6 12 0xa92f536c92ad1d2ec4c91e4b8ee2ed3e6397a5053326552d50d54fa3a5db0452535a08db5ac6c4da82a9932176db31d2120e6711) (br 109 (k 6 15 0x2a4f643aec356660ef3356e228da7c277334451b4f9321cd52bf0c15551d4be668daac2ff761cd1bb9e0c5f956630279cc674f9563fa3c9b08dad53e16b1b4bd7e47937531418daba83) (k 5 13 0xb1cd42425fb552f444c19983193f3352ec627ea635511418c72f5674d4b58daec504b58d9569b))))) (k 6 11 0x35430cab66961484b14dd7a5a8db48ce33d2aab6a9a2a6b3c6d55b0a4218690d5622235216083d9831ba4a5428299b1cbd2d5358d88dd4c6320c54a4f336d98731))))))))))
(br 142
(br 140
(br 147
(k 7 13 0x36d3da089f982db6f8db2f4c561d0c6f81b4a56dab4b737d36d10d161a068f0c12bda2618ad9a2db3368634647370c318261b45b71f0df355b64d942504df56893444df30c50d63569826fb6da32b18236e2240d23a092336d86304c348da2bf)
(br 135
(k 7 12 0x2acb725e9b2ecc304e5b74f47a5ed306dd3d1e66c2c314cd818fa69987431aa6f8ab629365047d30c8b5094137c8b56c4c156ad9773d18acd8186fc0c8b89a9c27b4f4fe06b194f55d3f336162b661cf461b344d8ef2fa18c5273315dc5298a9ab04979829caaea7adcdf8993d3348896e60b0c609bf1353b444f5433360689a16d7)
(br 129
(br 95 (k 6 14 0x4f450545a6946608d717b679c935505ab23098d75555055a5baeab4aa2a29aa505353355188cac4ad6b36d82989a25bd4f43) (k 8 15 0x1314a6eac89314a6ce9e99a36d311e452a8b3d335a3431be68894a7ab78eedf34686515552aa274bd9a8c152ae54f3f14d53c8c6f8b723cdf2eb1168cac6a94154460a9cdfa18dfab9394f69e3565625d8515b313044e5825ba7a95a954568c4c37d4e16e56a9c5bb44dfa18d537e8e918a1cc437e87294d54f2226acae2616f4d14f4327aa68ad976a79fa571112b44cf644986df48d9a15b9eabb433050b286a398288cc4a1ca43468614d3dc44a1b7d4f3f6db149ca8647a222754750d462232b4a5236685bdad3950d239ea26d7))
(br 150
(k 7 13 0x2f4cd2fcc70aed5d6337d7a9a98f132869f93615e638c14d5be61d0d7228660b7cc76297edb1161b6b59f441d7a4eb0d7230d8a6bb4cbb0d523c9b29c639bead6da266b97f2b1b654a925e9632ecc75f9ae3058a5c85e99a6dc1d4723c5ca6d2b44c66b15bf0b)
(br 156 (br 107 (k 4 8 0x27c89a7a4fb4c44da68b28cbb2473f) (br 95 (k 5 8 0x26a286ad6d9aaaf0d189d5c36d163e9aaa79a2c71b6bb) (br 104 (k 7 14 0x13d1359f8cd6fb6c11f52b04af30c83af5b6d30d331d5a2bcc35dcd33db0a5b82de8650b4d6717aaf14ac7609be34c9336e0e18ea5234bd98c4c6185bc4c874f5a64dc8c579be638c12948d2f5b64dca54d4a147d9b0b) (br 92 (br 99 (k 3 4 0x85c4c619be9b0fb1f) (br 79 (k 3 3 0x36cbb14b0b) (k 6 15 0x29daab290a4699a30cbb29d4adb0498ea4294a61d0db6698ee1f54337e1691cfc699365da1614b716d95623ead2372aafcd429d4a3546b9f90a3ea6a46a043ea3eb3aa238971545224fe62bd))) (k 4 5 0xbb56b6cb29be36d4ebd14f3f))))) (k 6 15 0x9b4dd2b0b6bda9e8649ac6db28cbb136c348c09b518eeb9a188350c9b48e570b0db22c9b4be5618b2b85a46d1053973436d916578db4f53613e5eae5465d98707))))))
(br 131
(k 7 13 0x18a66c2c37cbb5b42cb0ab6b145c55d56d54a195da5a2731968ad286a6a3eb5286698b5a8cf56d060d0cd35acc672db18a4e48b1cc9728cdf6d8db5da7c296d313e5397edb30e72d11862daaaa622ed5adb0df6d9325da7c8b96cac6297e5c9a6688bf2e4d72cebd9b6c53462630c4d98630cdb89b14bf35c61ae4d195939504b3b14314a5a5a569cdb4bfa27552569fb461721)
(br 143
(k 7 13 0x35c36d3569b441ab6d4f5315f8db5ed3562861cadae22c55cd57b14d5de7b2b27ad318a9ab6da33318a2734d9eaab5117159da225698b149894a62b446dcf6674b13331c9b15b898f297b4c4cd82a6a96db68a7aaad144e97260860af6db31c66cd58a30c9b42cd307334cc360b6da327)
(br 137
(br 104 (br 152 (k 5 11 0x31d8a52aea5accca0a6b5d15a52aea9ad2cdf34adeb1a529355a95b1b14abe96b39) (br 96 (k 6 9 0x56d14a19aeb52baa2ae2a53142766a0fb412354a5053562db4628521e8da07aa53eafa469454d55b85) (k 6 15 0xbda075f60c99a737118a45a644e70a4f577c893d4d7721489ae147a26ea1a8e9aa8ab6a9eb3abb85a084d98eab21d1a5aa949eaeac097130a4cd757599a8a28b3d4ce06504b52839166cb3d2e735b))) (k 8 14 0x31a6aa728912b2a4c7528c1abeaac0ca9ad96f29d8318f4756d8218ea510352d548d3370a15181a566da735b9eae49589b29c8d6d9352dcd329e06638c752cc44acaac0c8dcd6621b7876ac54c6cafad854cacdb28cf64d48d42d8220634d0b6da6a63cc5555cab416b315b55516b3d26a2de7a99ab4cd81822d03569729eccd511571b4b656294c133642d70ab3065a9897b59d515152d1334c556c79a9854c4970dec711b2a536df18e61cce5612f331fcd331cdf51460c6db614aadd44c1614c5969336e2af95735514aa955a5cacb4b3ac8af32f1716153536ca9adcf4b89529acc60618552a042e53d52aa426cd32ad4ac736c55a06264df639a66db0642c5))
(br 149 (br 72 (k 0 0 0x0) (br 104 (k 7 15 0x1ac792fc2873f58cc12c641d6e36ae862a874b1646294ac74d66615535d2c9fb34bf9389316d5558a5ad346296ac190aac2e4c12dd4a5686467e655053d534a566898a3453ab7556289b2e4df2fc4daac6b85ea75ac0c5a86296b4d3053f909275f85286aba96a62d355b2865a98b3f66c2c5f982555416291a5a95a2f91b576ce4fd9adb182a693d4bc4cc854a668b3a82aad355b4c58a2ae6ac3) (k 5 11 0xad2953d335164fccd2113145936a19873f0ab99936a188b61c6c6293d528bb46d3d5699b03))) (br 152 (br 106 (k 0 0 0x0) (k 7 15 0x8d9874322d5f0a3428eaaa94342c5cb4d6a28d4a62c0c56c8b556368593d5d607352aa9a836eb6b3a6c36d734f35c0b6339531b5ca6681afc46cd76997c24cf29797e6da6621e6bd0e06a727eb3a6a6fcdd6a2d4afa82aa8a7a59ad372ce872372f529556f456f0253a6eb514b8da67a510fa5a8e29e7e9be358ad1)) (k 4 8 0x9e99a22e424f9a3334d50b)))))))
(br 144
(br 140
(br 106
(br 95 (br 83 (k 5 10 0x9344e369da5691a6c9895edb0bd91a6260a8ca79828394da984f8df4d91946bb) (br 160 (k 5 10 0x284b91736f5453d9189d36d349d8b9a68da4eb0446d366d97707) (br 69 (k 6 15 0x10b5ed9348ca358d5740cbb0a4c8c6da694560a634f20e60a63b107b2869a83983a3095286463da0e5152d608b7b0248d76c9dacc798e545158253e6283e1c12abd918f64c5828399b79) (k 4 10 0x16f55cc7a697a55e77231766d13a96b0531)))) (k 8 14 0xc916e49a6cbb09eaf54d5d9272344c1d49f304bd6989b47c835d98e0a240a94c12dcbd3e89b95241aecb730898a8a5ea5b2b4dc6da6e91c1d136f83991ba9906bb15320d772b106534bd5dc8d130fe4b9be89b6c43a4d4e1770748c1b4611e54a9e8951b669a3e9eb4aa53e92b48d1b34e8b4d1a69da0b144b94d21d7611fa6a0e91cf45d1b535336825d56510748e7a66d0469b422731f41d2ba08d34d3e91b1fc9748c41caf41c4ca3146918c640aec9f43d4e4ad0b44c9ec8ca340dbeb9))
(br 102
(br 131 (k 6 13 0x4f5231a35524695514c50a7619b629d7630cbb4aaf442caaa8a3a98a51a6e545ee2430d53236db1770b28e9aa51552957b710b9b8a8ab105da2695539aec9) (br 111 (k 3 6 0x246a74ad3744cc5) (br 151 (k 4 7 0xdbaa94a2dd8b4d4d523) (br 141 (k 6 15 0x26aaaa7ad13145552b2f545b59725451f61a824ad1f504bd688c329d41628d14ad4a14b41345af4d061d35715e6573f0bf2e4c5b3b16b99af23) (k 6 12 0x314bf29ea09a2294c93454e49d7e29d8a5cd3428abfa69720a728ae2a0d358b6b17e6194e5c98b610c36891253946509720a0c2e46a35fce440d6e8f)))))
(br 150 (br 82 (k 4 6 0x30c7760b5cb923615689a9d82c5) (br 94 (k 4 6 0x4bca341c5d9871b17262b7cc1) (k 6 15 0x1921085a208aa37d07a28ea5cd344c42151593613045351a28b4db28ab890c29896f712046f97335))) (br 154 (k 7 13 0xbaa2d348d98246d2f30662183a15ca3497aba4ea7a810d129d6e2068b2fc8f36c2265fa1512c3246d18d93744dbe5189bb4489254a760af426e89b456e6092a2dcc123d4e518d15c897adc61af268a831b3058aa5) (k 7 15 0x89b6d231165b9931b27cbb2a44c45f2257748c8dc1d0a46d076244da292abf1658d851a9d6e4e49f83ae4a6a0e10a9b23c2e50ac38db5c534a6d549551636d1033d557268b7c41e7a97ac2274afa773d649651316fa3683d157aaa89d29452a4657e0e6fcf68237ee240c40d861925ca9cbfb59a2a0c6d0720edf05da354e11ab737d061828d1752a086825fc95504ea2dcdf2a57a37cb764d169ac5)))))
(br 106
(k 6 12 0x1769512d6084d23d671a73d83ae4608ea22610ebb44e6669cb49d1a73d83883cf63ec50bb4ce0ebf)
(br 102
(k 7 15 0x35c2e4bb35e7b2b089cac9ac7d8a44d1f4ac46f0b3d68a945aa820c54687aa096b2b0b5506574f688c336cb550431b5f65d6d95b454f9e91f5c97e1415b656c540c95b4495cf5af4d09ea36d74b6573f16a42a8a2ed2a6b836c63b184c96e296992dd3f2d53666bb44c9589536d76c3628266a3cb4b585a8c1f52a4298a5a94ebb5c8c3515a307)
(br 150 (br 107 (k 5 13 0x1134dc9fcf412abb99936049e8d4aaca556d2e656898c19b92b3b93ec5) (br 95 (k 3 5 0x2aa266bb62c1d4d) (br 98 (br 131 (br 79 (k 4 7 0x1630c8a6e4f2e36d2dd7733) (br 109 (k 2 3 0x53aecc9) (k 6 15 0x43a94b5264a72de6612b2b498872bca74ad525852b2a616bb26c4ad5e6496f1325689b0c4cd0b5d992d3))) (k 4 5 0x52d54638c7bbcacc9256c1)) (k 3 7 0x2ec9f4ad675caab07)))) (k 7 14 0x5b5372831320e9d2265d9ae8f92b2a25bc4c34d134cabf77528d315f959926b93f5117c89add6783869c1c8db5e7f3d1418fa9e15fd48b5326a22db1b34ece5bc7c6996d2e656d716e619a66dc1e7b4d085a6627aaaae4a75fd6b4d3048593342d8aa58f89ea9451d4a3a9aec507535d7268b0a62b062735)))))
(br 140
(br 106
(br 131 (k 6 12 0x1470df539161cd765fceca9cc5b629cdf5e8a9ced3d9fc6c2b49b24c972ec5cd24bd6f9161523f9164baf6db2ed4e37d4f2c73b34c6fc2e7f2d) (br 95 (br 83 (k 5 11 0xa9a148b5e95e07caf95a5a9b1315790adb0db318e641a46bb0a89457aa3) (k 7 15 0x1138db6d2d4ad6355c54ce641a46bb28c4ec752f6463698303256918bacad6f48d3781a7a5c55f9a935ab93da892b48d35155286b703a28cd514c11029ac8c6dd36721436da565d9465be074d4c52393d0426d7651aae26a8928a55d41a697a9daa323139a6a6ac1818bb55d3b50ca344e5b4f)) (k 8 15 0x2eb4d4d58d24f3d0cd5f4879aaca49d5743d394fe9a40d274dd1f9eae481a73135142270325689cb69e47d3f4dd134ad3d4d46992e4f976aba7e87d3d726f21e9fa8a1771b5bd574fc6dc9c93d153da0893a1e95a7e9cd04959276d97b4d5c9f427db649842d03518b96dd0d06041ae53e57b6c41aee560af5cb6c9342c9728d1e2ecaf2dd032566d90ba1a0651ae53636c81a4651ae5422bc894c4c128d238986da165d92691cc4a11848189b2bdb62249740d2351976b926291c4d5adf10e9792a588a927e4f66a5ea5e35a56c55d88db1646498970974b50649b7c9894b1b11b2d841b7d524288da5a8337cfe20c8ddcd6318d762b47b2ed5e49ae5b60f696b6d232ec812f5462f45ecf52d17a6db150f89a9c8b)))
(br 102
(br 150
(k 7 13 0x4449f568a75897661b6ca19873f162bd12a4a4c29a91336cab6f94eb9048a3461a96c2b8a52216899ec89a5ca541e2218f11a8b144fd5d4589f53a9ed707b084411926104220e8571545112165fa69492ee0ebf)
(br 154
(br 95 (k 6 15 0x18651abd5731cbb050c735592689b443451a348ea3b92a54b0d413d8752f5414489eb0d4191c6c10abcb0d418da4745236a1a2303) (br 104 (k 7 15 0x2b69db6d0b11e50a9a4b83525ce263aae6fa7e91ce42dc8f2b55616c456d98627f4247f26858634bd55ce57b27c9cb0d0bad92b30aa747cd70f65114e8f9ae5fa6853d0c5f35e7e91c6c959478da166da7f0f) (k 7 14 0x13f1bc4fa1e446064297aa713f8da06919431de16898a1d3450d4e9bcfdb651b7c235434dd0b6da769198637e1ea2856d842c6a190cf630d4a4e8a715b53b7cc350e7f112860614a9fc45612849fa474127e44a46c312b44cf69fa46df8db145d8a52bb4d48e062770350d232ae7e2f61e2ecab28d4148e36d7)))
(br 162
(br 131 (k 5 11 0xa99a34d9da4658a7a346531b444539a2c097e186d1285a1a6a2339) (br 95 (k 4 9 0xaea9e3d9a34d5048dca4a6a522faf511) (br 107 (k 5 8 0x2869593d8da9495a6e5dcfc8da872325c5d94739) (k 6 15 0x585a11bed6d44951812b52329284a52365b9bf4114f50d274de7e5292f112565dd1f31cb121481adcbd20711528a1a27291be46cdf31c712151b2b4e54129453e7f113d895ce5274b8c344e46d1))))
(br 170
(br 166 (br 156 (k 4 5 0x2941454a3ab445e5a25c86341) (br 135 (k 3 6 0x14125252d85712f4d7) (br 147 (k 3 5 0x97d0d5b28eadcad1f) (br 159 (k 5 11 0x2942f65697a46d1192b4dc4084751a5716295a6b972b4d8541) (br 171 (k 4 8 0x4f5a2b8a82345ae83c6cdf) (br 180 (k 0 0 0x0) (k 6 15 0x584df332a4ade9494a0e64fa468d2f4a513f87688952f4a5488c9296825bec2b8961505714ed23bd8a51d497a34c925ea0a47a15c6eb1b))))))) (k 5 10 0x344b124e162851125f9c5075e8b152dc45e97e6bb2481ca493a0741))
(br 174
(k 7 11 0x68a82889934d41c344c946856ce55115b0343e9b75194889725395a8394d81868e564e5361e9529a4ad2336d0b18e48d6e88c0d0f68a2683a9409d81b456120751a6ae25452723d2f43d07528df4fe82c5)
(br 182
(k 6 14 0x4e468ca471325514451f088a734d68868942b0d357112e83c44b132541c2a146517d234752f5a28988dd35032257e83a54535112851627cbd53a82505110d78d92e63a7e81a4f4d6894d4460ea5)
(br 186
(br 166 (br 135 (k 3 6 0xa595a5e94b14d7) (k 7 15 0x545415c5113241a2a4b1455468a8a352a345491a26fca5a11c46bd44ea52682b893f8899234463b14d752c6c09595a6f112858a18b2b254a51d43a94aad35da22b4c94457f0319247c8f2fcc92b4ea27ad109168ab54b39)) (k 5 7 0x12327e83a471b1299f94a91c0c97c3c346e252a2339))
(br 98
(br 148 (k 5 13 0x34a692349f863cfcdb32aa8943032a29fb45b569549be8d150712b086f9869bc0d2743ed34d) (br 70 (br 164 (k 3 6 0x1be489a2210e569) (br 168 (k 4 7 0x2064a986379be37c559a5a34d) (br 176 (k 4 8 0x41cb2212446918e81c45691073094295) (br 192 (k 0 0 0x0) (br 180 (k 3 4 0x1b62249da34d) (k 6 15 0xdac28c69ae95c6cdf5bd5749ca3cfda209fe14a234e446d34522214df23d075091b4fc8fb1ba1647134d0c8a6f3f5bd5749d0fa688dd354b79)))))) (k 6 15 0x47c4be4e879a131e36127a3ac69f927b4cac37d0b9fcdd3d47e234d1a55a6568fa6e6654f52d845ba0e4ad371bd2737d3d88d44b4d244446bc6cdf43cb7cfc9fe369b41)))
(br 82 (k 6 15 0xc2a9d4128481952206a7add7b3d09db4a858daae2768fa571b55d3f49d69a6846f0b4d9c94d97939505a56056988b444fd235a49fa369cd357d68ab49e8bd346720c39ece67f07) (k 7 14 0x41c5f9aea88c368af4346e258e55894281a5392c5a285469924e51f88a838517214ed72e45cb451a2e4eaa08c3244df13ed111d7a6494153c48e369fa06d1284a72b446ef6b791b28cadb186497b1b28d11a8aae1b606bf068ced3d4fd298dc1d2b4d))))))))))
(br 98
(br 150
(k 7 14 0x13744cc9988898a2bd4a522ad10298924c111e2fe5620e76a18ad30507699568992b50cd32ad1330d3c0f697aec7f6da264c4ad8da0e4796e60a9c898a195a39a6c8895aa70c1a184ba0ec639a7db642d314985ea3639c1d4f4dd2b11298a0c935db7c2ed1129cdf6d8df9585fc450725689b7d5241cdf5e96ec3)
(br 154 (k 8 14 0xa1986db1434ddb7632ed234ed0b1865d92f30cbb4a6569d89585897a2260cadb630460b7e270f26ea3d14bf1762ec932ad2a205522edb65e89d2f52331a4e8a51ceeb6f2d2ba923a2a145693a9e97b8113a36d5aa9688855353d274bd0e642a3cb76192b44d432229e97b314fcc148dbe2ad5f0ea52ab498aee9194b3da0c6c8dac2a189d43d3f15b79889135b98227f115855750c6da26c1a785366240ac260a9eba2546b1e4db2fd132dd8630c538c19b869a197adb12e989831313f44d0f46e2250cf5bf03) (br 166 (br 162 (k 7 15 0x4dc54c60cad2a1925e94aa723f916dc6cb5a226f93151d634fca3ca53b46db60c7a1a8f316253f4ed1b4a4953c96f03163a9a565d891adc8f2b51181afc9ba462f8f66084297a94b4511504c346ca1b7db727) (k 6 13 0x2a25556351cd76898e31cbd1aed1a991141e7ea4c6c46c6faaebd545719888f2dd4a46e2237cd15a531286529bc0c94a9e2a30346cdb98c3c6da923453781a7f27)) (br 170 (k 6 10 0xbd8dca4a53254144491cfc6da93271295c565504c942941296ea0d368af4c95055a46d3f40e233d) (br 174 (k 4 7 0x2dcad9ec9c32686b08a8cf5be60c0ca19bf0f) (br 178 (k 6 10 0xa4c6d6955c5d662b89024c62303206a4c9c53e864f5be88883a46c317a88dad791925ea22df5063637d414f64f45) (br 186 (k 6 10 0x58d4348ca4a5252a22a0c6cbea563446da7adf9494a46d538886494aada0d14948c337c98c4444d3188903712967b0313f9494a64a830f) (k 7 15 0x129504be93b110d1654a49a2ad9494a4fe222b49da09231457b1b2fa52a2237e5303252a0c9c1a662a8b120ada2b44a138a08568a8ac09a4bd56cc65215a98a0ebd206e2528852b58964829c9f26e7ea8b7d4550d5344ca898e6daa71b1719882149dbeb035b51d5f55da51bf4594c0e224c51b49e833d))))))))
(br 150
(br 82 (k 5 9 0xc31f4a7624a230c7d29d02b90915e86397a889f4a75cab44f850d8248cbc53987134f57ad7) (br 107 (k 5 12 0x9aaa453a7c16f31305074ad3f3285fa2d4f30cea2fca753cc3a29132fe6abd0c329d7a9d) (k 8 15 0x2dc5f28c2246d4fcea071b2cc53f328894a8912c66ab930451976255315b47dae8a3a78a32ed4e36cd34ad130aaaf54d988db2ed82df060b7d5d94962610b295288cc53f304ca2a4eaba9f451a6a6d9524f84aa75cab42fe162ca65255451be538a72d6bb34cc9b8abaad0a9574d356a6c1bea7abaa326ca72557ab92fdb6554ca9714e54d306aabd0ad53e5285ad745a4869898982df576165554558d0b9dab4a6a225eae67e2f53b07)))
(br 162 (k 6 13 0x11323689b44918bebf2a222642962c496f39246df46d296891b2bc40e6268b125117d7e27e94cc49f9c4b2a53812060f3d) (br 154 (br 95 (k 4 7 0x53aae57ab4b728c619a31b) (k 7 15 0x8da1ea727e97a7a8193f6da4651b7c10a89296366f946c325e12e129bedb16369aa661a5691cbc569bf132c672ab939304df4de7e53429c954bd2bc0885b6d139ca9452626c148e36d127a89a7e27ac327a58a26d18d8c316261cf606d7)) (br 82 (k 6 13 0x10ad7020a155d6b95a5ccc49393927c239a64d93e858d85344f4592e510a2852544295e591a55a1748b08b369131ad0a1aebad326c44cdaaeaad6ed116e8d85bae50a51a0e81) (br 74 (k 3 5 0xad25c892fd07) (br 50 (k 5 7 0x10f6252916e47b5c5cab44e6ab071625766246dae58da555d49262add760f65) (k 8 15 0xa8ac46941c9fa6283dc5894a44e6634d12e27e62c0851a3683055b8a9b3912e44a9b0f5c8d15681b6373148c614e25f662895f8b72b43e98648da31b6b8a6a9eaece60e46d076e4c94a427da34d6255d083dc5295366211b4195b23225721a371204c96e589c0d576a4a54dd2887a4eaeaa25470b716e4b8b0a4ba0eb12058932498b22a89934dcaa1498a9a838b4a4e87a72aedc5c1604b486198f3937d0f49f02aecc45ca0493a1e6fb450b65))))))))))
(br 106
(k 7 12 0x16b4cd27069a3699cc4c16d8b734ca5306062a4c734cdb4cd0362c4c6d93528e6228d826384dcac4d666968c18db6c4cd4198982c7266b4982a2c0e26bf034c7358e968984ba9d412fcd3a1b6ca1a7c1b6c522d0bb192636e862bd7b52e272b96898aa48b42c13196aec93b884a8a2bbc190b89cae6707)
(br 150
(br 131 (br 109 (k 6 11 0x2ec3a93e95976b90a334d92589821464fad4a72557252d2b5dab45a8a329cbb5c851a9c8b2ed5acd16330d0b9f89726e96398c32e4a727dbe2569330d7630d4169b14a5906ab98689a86bf) (br 79 (k 5 11 0x18b0b5ed4b03a933331636298d76418bb49cad4326c15a5aae616a3) (br 149 (k 6 15 0x5f94e7318a5c94c2658a5698c5aa4c834aaec9b0df5ed371304cace956286297e9566b0c37d867704998695628b966a042b5766b9332757e4da26669868b) (k 4 7 0xb0ad6c518a56dec4dd0d4b04daecaf3358b0b)))) (k 7 14 0x5693adb26260b1ccd0ab2a54aa992b646d22566260852a6260a56a9a646f135304b920eaa95b7d8e4ac5396b7725731305b6c50ad315822ba62b6d534acb598afc3149f3366e69a861362ecab26d6a9529425c4dab2a8a7abb4aa26c513f27e934ab3444d5a9e837ab49b4a889ab54a4fd3d66a2c9fa7e5618a669772b2aaa7a2c9f4de6ad7))
(br 102
(br 131 (k 5 13 0x27a569172b5d952899463155d618c368ccc4acdb9e8db2a57268ce45da7e30da345) (br 137 (k 7 13 0xc35ec8b59c5ee6ad126a61c0c9aa82949614f4c9a8ccc9ece55d15b5dc9ccd5a25693562a9494a7a6da729988fb445ba16ad3154b450a29be81b454a4cc5297f5152d4562da435da22bd8a5c8d12e672315614e6a2a58a32acdb272a9d6d4b9e8a1a3e6b9bed11b657b168a97) (br 143 (k 6 13 0x5d98ec514b4f52795b4436cc368861a165d9b663a96999a34d6282363668d35850bba6b5d399e9b431d8a216ab30da2a5) (br 162 (k 0 0 0x0) (br 149 (br 154 (k 6 11 0x5aad34d294972364ba7238a2c57e9aaea82a5ad29ca1e282ada7a5aaaca6ae2c3528df52d2743c93d853d30d2ed1) (br 98 (k 5 12 0xce4ba7e87aad0312a40aec9f852c6c9b99c9d4fc9fac3692d2150afb48a493a7f412d69ad1) (k 7 15 0xab2ec498955d93f25cfb3d18687a3657eb60a75ad0e7e645695047d2a48d0fb7515a850f63692e1b4521e89f29d1a9512646d0329c8d2568623cd754a9435d56859b6b5a6b44688db2ac6d35cbba684a8ca42aacbb4bae442d1b68a4ebf))) (k 0 0 0x0))))))
(br 154 (br 98 (k 8 15 0xb52a4a750453a7e362fe060ab5371a2b6d2bac6c9ea6f3f514df17f2768cc4a0a7a5face9789ec6d6309b36cc38dd2cdf4cd2768cac5a9bea78c3286a9a3446df455a5243a7468ab452cf6365b475244ad4f4dfa597d6153da890337c9da2846afaa0db4bea745a48db6887d6b3aad2eeb8cf667130b95a931295a22d34d4a58654d4d344a6d845c69b3d9989ec6c4bd6999aed1342c4aa5ec334ec61139eccea22d4d130d412e2a6ccc9da28c32a69990661b6e4f1f) (k 7 15 0x13328d7693a36aaae53d305312c6a984a9622ae7b1b4be8699893a1f316d89597f318589b43da654d431a73958d5d514971a7331b7278f856a57279bb449eab6529672fd2f5c8a6a7a536eb1b4ac6de7a23695a5471bac0d5f988ad2ff3d27b5d27b51514bace63e4a66ed7098ab49d14b3d8d8ad35eba1d4d11a2ada5aa23468a6f835c89b0ab495cf6661aead2bacade436c815cd567313)) (br 166 (k 7 14 0x8d8876bcc458c55abf3327d03958b99f8c6aab1b11bb396757e972b4cd3f68a6f3d1b61866dd45bf2de5625663d457d3445f2dca5ac6baadaa8d9e3654d67a2a4f1f013f874fd3752ea2df96f2b42cd33466707) (br 170 (k 5 9 0x27e2573156d3f9ec6c9b95b4fc8d9a69fcc67b0313168c3d27) (k 7 15 0x8fa0e27da37d0c9899134c5ae8fa0f6d0d12fe624cc94a6ea7a6703898d18fa0ead1a281a6e9fa0e9d2fe34d034fe1e2d6e2a39634cc8da67774fe56286afcfd7127f3354c1153294ae30315f99897d6d77b195ba88953267f2b6ba6e129546066d96395a5ea9d6c4aeb663aa66dc6c35d47819b6a993395cc4a9dde262948da57318f8282bb2e2a0b0cb795cce0f3d)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, true), (112, false), (110, true), (132, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, true), (112, false), (110, true), (132, false), (134, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, true), (112, false), (110, true), (132, false), (134, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, true), (112, false), (110, false), (132, false), (108, true), (134, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1.main
