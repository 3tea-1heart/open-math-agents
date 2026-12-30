import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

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
    ClosedState 116 238 (0x20000000084000000000000000000000000000, 0xdfc760000000000000000000000000000) := by
  exact (br 96
(br 136
(br 141
(k 7 15 0x344df27aadaaea394755a9b3523ab1a275f09930c58b7d1b5112f4de6a6fa7eafaa26328f431b3190bf3359f55d766cc9c30d76e106b35d5e3b97e2ad4e17ea74c8499564aabcbf5a841abca731dbec5)
(br 106
(k 8 14 0x652b6a390e316e28314c8a97c8a98ab30ab2cc63a86161f4391a489628af8cc7425cbf8591214c7d5d9251f4df2ad8ab913e5c98e578e63d8af2e566244af2c556286bb13f43d665fc2d0f2717e4f828dac3f1ec5093e5ad5c4997743af8c542c23526b315ebbb899310e28dac3f21e7bc1b5c4e55d4d666a38c54d67b1306b5792a5c86f18a955993a228c2558812749f2ac4aabd16274b925eab3e84eacc7d2e56ae1)
(br 99
(k 7 13 0x1c249499a8a4c5a9564c9bf831c22ac89a652537d8b3d1564ca4e899865c8ad2e493c1a7ad913561a626286b1565aa4dc31523293a6237e2623498b14894555e24c9f2657257d0f7090f2bd87332666ca2a4cc89d3cdf628e19bd1c49ce143d6637afe4f9566f8934dd272e57f0b)
(br 155
(br 151 (k 4 6 0x30d593351314f5c99a89b144569ee1) (br 111 (k 5 6 0x55ae455b348ca6ac31832fd8a6c85358a8cace6713) (br 191 (k 5 10 0xaf2422fd13629a92e566455424550b467174f59c5c94f66986243513650b93c94d1) (k 7 15 0x49cb92bc53d66579943e8de35ccd4594d4555569d3244d3d4d555a0890c9ccd35caf928b32bda26199c49eeca6aca8a9276be4a30cab17ca744e9e3851942e7e2ed3f2b325346be4ccb53454f2e51349d7f57070a4ebb24cee6196655d4e6b889a66c542d1938459a261f49c6710ba791353daf28667574f94f378732ad5e17733346be7b))))
(br 92
(br 190 (k 6 11 0xb3484599865fa742fe324f5c2a724a9aaaa3852fb2870a9cc3a8a7abb24a6f8b515e87ccd2537e7a29c992ad9a4e55115e6bcf6264e55197b1427e3a4eacac28bf5a93d629274864a5453d2fe6b0b) (br 211 (k 7 12 0x9eb06d904fa4d83599ae55b14264932ad8a70a9c538a63e9869eaec9fa1e6f8df5fc2c9fa1f331255b535a8aca5958356db24853f43e664d45da367a48498cf53526293afe1653d8f5fd2759c4fd7d3f27b0f12e53b7d8b99) (br 218 (k 7 14 0x2ecb32163187d344b5af90b39a4cc321657d7653b72872178326229c8da18fa59aac55d518591a9938492b0abaada98a72b2a6ac50ab24c61aeea22ccab2eca76cb062ac9adc58338666235353867a14149a9c27accbb286ab07ebf1563154f4c53e5fb7e178b) (br 225 (k 6 11 0xa72bc4ca32469c243acc9390ea797e6c98a53d9f21d4eab0fa538ab92aec53b0c2669f35caf2ad8a13eb330db22ac8730d76156c531ee15389f21ea72fcd710eb32ee178b) (br 197 (k 7 12 0xa730c578993854e55b063135149976c5166619565d893c18c560d4ed9061a353a9a9c2264df628c54d497b854e5dcf453d434d6e22ccdf559c243cdfc1ccc282935389f29c8713d6629c9f5d88764ca7a7f435583f5f83590eab17f4c5069f2fdbf0b) (br 85 (k 5 9 0x1c2a726a5a89a2fcea49c2c2a91ad92863e98698aecb1a26a3a4ea7abe9f95ec5) (k 7 15 0x57a4c9711a4ba7c3f15e4bd7c9938485a1c630d942c875994e4b95e7b0fa5388792aec6ba62c307e468c549d0b4c90e27cbf2bd26708511d49d12f0b29c9921ce141986731766189e37cb218aa725c8d18699409a23b)))))))
(br 85
(br 163
(k 0 0 0x0)
(br 204 (k 7 14 0x13d17f4fe16c7abf572bc9fa9e5fafe6764c59d3f999b2b2a2b6b27e42d1d544d94ce9e989c257a4f4306b2853185b7c9a9c32f0bf0af62927132c52199935a88c54d67a1192350f1d0918cab2cd49ce1859392662b7d) (br 211 (k 6 11 0x314a8a669ed24aca668a9a493a27392266189f70a4e9913138616a8a67190839f86c96b3f5fcee0fd7f539333650b22cbb286c7afe9fa9d3e232cd49d135f8bb1c2a72fe5e1ad3329d3130dbf8b) (br 218 (k 7 14 0x4c4d115d98a4249ce1314b268d64aeb524f722989a3390d1468e144d8a991139996285aa319216a198a16298c2caa8725ab84538725ab148d15d2c91590926b20cd4c61662d64d22168929e6f9274c4e1859a6d21c25942dad18ab4a04859c35d34532545831bf3326270c2e32262bf4bcb149d1330db38b) (br 225 (k 7 12 0x2bcdf16b3b93ea795e6fccc97a666fe0c45986bb1be49d7f0b1578598a70986a715f59d4f4fc90abcdf998466bb655d4c54d6a24d4e1314a72ee7a2662a334df2fcaca32a4cfc5651966a934f115a7cc4e117e4fc9e177d) (br 232 (k 6 12 0x9ea7f7f14f49d76cb94e49a676b2be9fa4f4303ec74cd85a32df18a9a9c32f18a3148a9a6b2544c59c8b5454e1315694c9254d4a0ab365546337d) (br 190 (br 138 (k 4 6 0x1c262a5e5926268ce499) (k 6 15 0x1625389fa9eafd5d43a68b62fd3f4e84fabe9f97f571ed43c7a4229dbf332725b69231633510e19c892385329aa933d2b248a62939c2c491d4c4e1a489ab3531386330b)) (k 7 15 0x13f14ecb9269fa1627cbfc7abf572bd930c35d9674fcaf9994f6b13f53e66c187d2bcc35d93f2bd2627e161b2bb24a68c2c93bf94fc999c42cd94f6be9f88cb369e9893f27ca77095e93d0c56499a88b59e8998a9b32f092c6666538bf1f4439154fcbeb69aca14c616df))))))))
(k 6 10 0x14343aec459069f25c4cacc22d764c8bf4f9be53b34909661cd4ee125e6f96653b0c2ccbf30e6612eb32fd8a4e67b13)))))))
(br 138
(br 158
(k 6 15 0x2bb61ab98e5a95299b8463a369acc462853dad3334553212429ae64be98e2af6b57457e1657ccdc292d6468962aca6b490e191ab2afce446dae4d586d9)
(br 191
(k 7 15 0x113176e1334c319a27ca7709869d1c2204a71038326abb19a70c2ec22fc9729dbf60c4d6c2bb42c938b186216a3b8535b08bb42f16650e153926c1a1625f13384c34e9cc6192f51e264e5c2485352455f370e15992e2f4892655e4f8e6858af3d97157c99385260d68d3851961b1c31d3762e764d5474be260931d69e6f96b213463a57459ad5c2d50e19fa929a94b5465e464d95268f1b)
(br 70
(br 141
(k 4 5 0x1bf2f1bf471b26fc7525)
(br 106 (k 5 9 0x12f17cbf25ea394790c4c564411547d8c9239cb5c4e516298c23e932aea66e1) (br 155 (k 5 9 0x22c709f49927e57b0d3318657a26df2426ccbd2525f39) (br 99 (k 5 10 0x15eaf9ec3de4caf97f57121b0dac9da47390d9619474ccbc6192f89b7c97a1725) (br 85 (br 197 (k 3 7 0x9f97f575ad254bcdf) (br 204 (k 3 6 0x1618e9c3214ccd9) (br 211 (k 4 6 0x21c9f19d131dc85926bf) (k 6 15 0x29e30d84990bf4d6af3330c475594d6c36b4e5251660d69899c872fb7ecfb1e579ecae9866c93292cbc50966df26a858af3d9be9ca4bd113542ec29ca4a2bcf64965e6ff0c4d6329c9b3b5)))) (k 5 9 0xdf58a3a5498c512f4e11929a8d730e72a4a422cd2f30dc235f322469ac6521387169d))))))
(br 59 (k 7 15 0x49a674f4fc9f64d0f03f19e9eb3a7e87dad2516b4e525a793b879ec62a6a548832ec87a9c7170cbc53a66df25e9aa8f1b23646eba4e56a61891d6ca76f9474e6662333b5452f92f0470aa290a326c9254bcdf4e96149461cbcdf3289d1872f399214e4b54952f37daa147b0d3d5f2fcdf18670cbd25638e13366e51e37ab) (k 6 12 0x29ea597e9f9474ff276113e639aa4eb7c85c943566a9dce45f9872f1871b19a709234ee7298870b1ccda89392c4992f48d99ac9354a4c749cb878261)))))
(br 142
(br 108
(br 141 (k 3 4 0x9912261aac9a98aa7) (br 99 (k 6 14 0x9949b2ec1a66858c9154ab27cadcca4410ac5155665e9f459ae446a4e8cb0c4f89155987c312630cc5559325e93e56973b511355987a7) (br 92 (br 211 (k 4 8 0x81244832ec9aa4e8ca1662aac8d14ec3) (k 7 15 0x13e5694e489426191a511be618df97a4a630935995a4f9d4978c36fe0c3a8ba6845ad656b51e862d66a93a32858df3451a4fd2f62aac53a169aa473b1be5396a50d3549d1942cc55598627d1bc30c331863b88c55591a27c892b4ab2444fa34ebb5)) (k 4 5 0x26abf4bd132665d94ec3))))
(br 133 (br 99 (k 4 6 0x2ce93a6abf17e931473a8c25f8deb3) (br 106 (k 5 12 0x68a4ab31674f166548fc59a4abb2ac5d9bd7f1332d56655cfcdf1665596abf) (br 85 (k 6 13 0x125314464a9524e1b298a4856a5064b7d24ab29256296b5929eaba9a6fa7ab0d1d3514f0b97ec9afe4fcce93) (k 7 15 0x19b3337cbf17e5b2ceac99a912eb212aea384298a5ac8449b369ebf89f35ebe384b320cbb9f88314fa1a7eafa4d7e27cc525c43a9dbeb902fa9c7b4fd72af843ae48b6f9ae5f8ec5f92e1c2b95389f334b95d89f25cd62ecf65d52d4592453859a7c4fa4d7250d4f57dae11a489324b90ab92d5be73)))) (br 83 (k 7 12 0x5455b4cc97cf54711938521628a9314e19e86330c993866655eb6099499861fa3ae4385215c84c9c2b999870ae67a7313da39419a93f26b2f7094721e3222c4f4fd2f2fd8aab0bdd5495595529a93f2bd2537d8b1b) (br 93 (k 7 13 0x25ead25c4298aa91c29f1214c4e118666584611f68219b199289761ae44393f4bc9f3b8c34942735833a2c7d5faaca38771574745b0e3094f3e9212d2a18c25cd4682506b65067a1525cc84c912b19386665458d4cd2f4f64ad5262909214f6825070e61a4b1b) (br 98 (k 7 11 0x3e95ec7126b913245a665aa6aab46c3e895489ae579725599b1919a56d4737e629ed241ad566b89122d6657844d263eda52d5a8ab2bd192e666e11472ad1b458fa51dbe5a8a3b7e7a102a9354ac952ab1c2558fa6fae66721) (k 6 15 0xbf1862cc630ed5e9f93e5f8bfc5ae42fd72731669f8d74f84f4b9afaef6b53d430fa7b2863b1cd5e5fb54a7aae4f8afaf97ec70c725e86b594353caf4fcceab))))))
(br 146 (k 6 11 0x3554d48676c54d54113b49d81b2972d911349cc736682a6d444ca829a8912e5812bea6d65ae2829aae6762c535504c966c2c5c99a44c8999b5f2f66b33) (br 140 (br 154 (k 6 14 0x1592aea18b4d6513335c257cc6385133a94f44d565ecccd90ac99b4f4dd57628c5d79b298d6c4c4cd2acd52e69e334bd87a6f0b0ab2e53746d9a4ce2747) (k 8 15 0x173413858928f591c26bc2c26e55d1d415d9626c8c7ad89bb34d785d342d6becccb13650ba0ab242d5b364ab31e9b752462747331d1b099668fa57aac6f9325d1568d9d4b1a6844d812869bd66bab592150d6ba7d1d3b0ab31ebb0b28f3370b1437cb12ee8ea88e14ecd137e16d514346cdf57e825668e858d943ca8d9c93a62bf5d69b6534e2b365616a256551628ab31d37354b9858689bed55ad4315e6fc6e8f2d)) (k 7 13 0x29a4bd7d50547aa8ca13a7d6aaec1f52d6a96ab11994dd1ba3b14556beb6a5a18f47a68a7c78de355395355ea7ccca68d72ad3331cb51bd0f6aa5b0b28e9b9274dd5e29d5dbf84995e4aad427efa57a728b30ebf3d))))))
(br 106
(br 140
(br 111 (k 6 13 0x1529093235b3d15314b158c5897e22b5b51c90b1455c2d3643cec2ad9e4858a1366d2cc7958ae488a4215e3eacd9e9995b33d358ac4ca299f1d) (br 93 (br 146 (k 5 13 0x454a189aa5c9326dae48d5e4e52d4854a93ac48947511242b9) (br 160 (k 4 6 0x1c25cd1458ce4ac9629992aa92a2a6a6721) (br 153 (k 4 8 0x1726b95e93ac4bf25521) (br 62 (k 4 7 0x13914f2e68e86c8490887d3d631522b87) (k 7 15 0x54993590af36a1eb1145a386496347a6a4721162bf15e528408c28748490a555244a225648ac85c20a53849b59a1a2515e4d9b50f588af49d1d35ce1d8921444e10a586a1eb1d18e10f2a92c49da230fcaa2c2af4f16d625f92b87))))) (br 99 (k 6 13 0x932251532490913485574e5c288993331c27d246a8a8e8aa6699059a7521166a9679238a89b24d1d85b449ca2a44a2264a43251394859f41) (k 8 15 0x1625c90f62acc9f13eab2824751322643ae4c54985b3b8c63d82af4549d4a8e9aeb34593e55b3c5fa421165293270cb4254a8a835944d666baa4688eaa0aa299c859e56c36d1d0f25b331aea911b5ad41a399e99c856210747595511625484b68e91dae428b1f488a43334958a5ac92d64c9113b5a3747243231629999270cd62aaf1364f95635d9e1214ccd64d9aeb113358a221f53349642c50b935d3390952cf192a3a369ac555e9719e2558a64888a0c9b03d9f4a1b8506cf35c28f1367a424aacc4cd062f9ae56936c9266bf22270b155e9d))))
(br 136
(br 111 (k 6 9 0x324d12c49a8cf85962242852458a2152db68912d50bb1ae457a2a5a90b315726893342d1521d931d1629999f13) (br 99 (k 6 9 0x454cf3142fd47858d1505254d98b1d0d14e4c9908ab346b24ccd13150b5fc9c6798a64c4c599761a4894e549998c24b499ce515689594e49ea1699d256ae1) (br 90 (k 7 14 0xcf42cbb121aea5aa0a6ab123b150e268d9433cab589024f49d509a25c55d3452d485c221aa12ace124d64136b16b850eba9aac4566ba9a9e450d63694864e2169ac553d8e92f4f52170d245959e998b1b85139e8e18ace49397e529362847b26dae26e268915b5953d5d84daed1249cb327b3515a4295652942e11c59e4f4bf48616b9) (br 78 (k 6 14 0x24559486935d1e575091a4d452d4e489136c91213e8c245a66e1292509a20e6831ac9b648b128445346b227b39326261e4d1185c2af) (br 75 (k 6 12 0x13526d066bac468c540c7212c52f64ab29c97255b1441b3c4aa5e2cca0a4a30b5d6249d2f47592242678d71acc52ce66531f572bb) (br 72 (k 6 11 0x8b1168312d2c8d29cb1444d2f6288b20c7521d62c9116bf1621f58a67ae411b4de0d621850e4a91b5657e45495cf9991e52d24aa09735128f0b23a96ccc64c551b908a8a2b255065ebb) (k 7 15 0xc94e45c8b95d8b92c4c533d0b90829ae6a29c9b490a7a731c224d9e50d3549c9b5882c48d3853d909bc611215ca3b251f5395d9e46b8c52b48d3251d3455e70c546497250852b2495224a1378a1308faa089b68a14284a5678c92858a2d72146d155889092ac914a8aac5768b)))))))
(br 138
(br 112 (k 7 15 0x4b42c68a52e5a9eaa455e7a52e8aaee249f93a5793255d2d16650ae635dad6a3e9355144c98a868fb2f55eba2772d51d5d55e9e4f55751e6759145a3abe2c74597a3a2d5339aa5a4bd57acda454912205592b347a7aba4c8af25e58aa48968d44aeaa24bd45548aead654e16b3212b24cc2ad3e6a5acd19184cdad4f3467739) (br 104 (k 6 11 0x5458957c2b6c9205234dcec5b53ba8a93471474ed0da89c44c94244a42a4949225531d145549922a5899cc4c5fa3b0b) (k 7 15 0x1474ec5797ed74743e85ab5c6291aa8abd13aca3a1643ca8522c4897a3b5f23b0b62485a34d235c62abeaf476922fe316d697a4aaf31d3309b5798e5fb7d9211da8af68588125cbfb26b5d1d1623b51514c34f15e35e17330d7b1b0eb554c8454a46978285beb6ced4513b9ac4c91b5d9339)))
(br 142 (br 104 (k 6 15 0x2924cabc488f2b92ccc710e4587ea92fd9f510a9a8992610a92d59f3d16a751525aa244b5225496b0b) (br 100 (k 5 11 0x142c551d0b2a207e31a2d8a3ea1616b57b16661335797ec56fc848908da86bba8ab6a391341) (k 7 15 0x57ccc62a16df08b544459849333c37c2e9e1766f2d6af27c89b3e661374716655b3d3342dbea90a99ead46f96a08299b15529108b4f4b567a1611685d3cc715f3362a84116af31c90a5ebb56d0ba78fa4c8a927aaf2ec5cc86664f50b09b9ec84615ab8433cb549c9b5ca925453d7084f55190adacf5489eb72716a483061a8a4e54936b92a359524e15d91341))) (br 146 (k 4 6 0x4e4d12426ba4f5142d65) (br 134 (k 7 15 0x2d2a918eaea9e2c5a3514d412acf54552488549b55d24563412d4c931a2baa09a25ad64c92e5621c2b11d52617c6f2fcdf858a92e42e4a9a3e34a3972b11c2589d59e2ea9bb0e96d1c1ed5e8b2b2649735d09b5ca16c5a26df628a08b1245a2a95649d9a2b9091ae59e85b7ea3211766289db46a339) (k 7 13 0x57966d12e4b514946ebaaa9415ad3746e5a2e68a28b4f5754129f492e6a2bb041d1cde458952c491274a96896acf149a38a493b47458fac529222cd19d947a684eaa4b9a0a473d1a23e96a378aeaecb55545cd169e16aaeaecc787c2c5f58d9c8aad0d6ba3a5a2e6aa8d254a9347a6a7a57ca4d3e1733)))))))
(br 136
(br 111
(br 85
(br 152 (k 5 11 0x11551c4f54db38c720ec645569b989fd9e662fe9ea3c2c9ea16a3cd4366ea42acaa3a6b19) (br 142 (k 6 12 0x344b32d42e59a6898e29d6b0b1726894e59b3c136995259a68c54b1899344b5297162c86b5ca36334d1264b58685fa42b9264b5296aa46566d9) (k 8 15 0x2fc8ca9e2aa59d65b2438b5688913457e2bd2d10a52d66dab1ae4c705c9ad0d286a2a78b1235661ad470da7f4d925214d98ca6ab1b0c365192e42bd0622d224dcb359b38a8a164d94f592e542d78d933ca3a7e9ac2e1a29cb1364b9172525374bd1b6d2ce9ba5f7b2b26797f5f1b253a6c99aae9fc2c4e9626ca6692c671615122eaeafa7f8b17246551484b9acd9daf437022e46ca325cd9c31d7db3964a38b58599f0d2869e0d94ec347d2168a95e831725aa9ec6cd)))
(br 97
(k 7 14 0x2a2d91663fccd1516657b1457c64364c54d8975896a244b15798c2749b2ccb52258a50a7a2ccbf18cb56c8aca626b18d1b485634d0d92c6a21dcbf21e40a6c0d6671dd66509628b25d8a17e66b14952c6329903db15354646f22d66578fe18a3f92f5fe6a8c9dd2ecf27a2751b31e2a4659e87)
(br 89
(br 103 (k 5 8 0x2e4a52bd1d1724093258b14471851f4e223cd42744f932b931e2644d6319) (br 99 (k 4 9 0x1c44cd4762a324da6421a344ca7515) (k 6 15 0x1354644bc6b488fa288b5484484b528a44814f94a204ea6ca9a4c56326d4f254364ce4b8df134c962c513a9ba1abf0b14d91ad1)))
(br 69 (k 5 9 0xa758b34cf236a514f1d44c3a90e40a6258afc46e4246c6299e4936922329151b4e633e1aaf) (br 61 (k 6 10 0x18a1e5b2b920c4385cb34d132536a713eb50913193e334993249f4d9a2af0a758d724f95ecf09f17c871313a8a24c90b43a6d7242c9d3156ac7) (br 57 (br 77 (k 6 15 0x99204a5629425aa2a5797e538df8310258933b309927d4e6310d43d5f4fcaba1e9f9ad3e2e4b56393b0b) (k 6 13 0x4cc871d59a3350f3f8f24e8511d5b2b913e102c511d0b46532a690ea72fc8aa6653abca792e4397ec7)) (br 53 (k 6 13 0x13a4f90eb913aa713a8dabc4f95f131725397e2fc9f183204875c96ac7ac95e13f4b5918589f6cae48da9cb52be3a28e6321a43d7263c2e6215ec5366269b) (br 49 (k 6 10 0xa790ea71134cd4f10f3f51d729f2fc8dabc1924cb14c1b649bcf5155385cd3d1d4c49fa385397eb9276169b) (br 45 (k 5 8 0x875ca7d1b31cbf0ae43a36a714e17f0d13e5fae4abb1e162e4b52c463afc969b) (k 8 15 0xa721ccf14e971723f93a43a7c29476af172c706d3455e638671b087538a7ae4a521d3e2949d5fc2c5c54daca3a89a620fc314bf6399c97043539dc2bc8e869422197c5894e871bf061fca71dc5f21f66041a9cb55fc344393e5fae49d0871dd725a97ec785a6c5c90e2aea789e8990eb94f8b1a8ea7a269f1d4876391b27cd1578af5f863c2c98b642e53ec52168a98a4fad4b110263afcaf4d92c2e4964383f92eb94fa366388746d4e48d5e1726386c8710e6395ea392c21d724c4c563c2d3653))))))))))
(br 86
(br 99 (k 7 15 0x59987330899fc7146455c9d061bcd12acd60d6b3a5e9ea0cf628535465276195150d314652d49d66cf17e4b925294d15589ea0cf6599471fc6b49536d90b92859a5fa5ebb29e618bf3663a98c54599369e9729386b27caf93e87a6cbb668b32ad7f0b) (br 141 (k 6 11 0x11522a9d244978912e57ebb2ae464da17f49464b948b3406a9cd959e2ee8e9e93a53a2ab52eeb19ae334d71aea7266d65553135d43a089b22d6a33da2d9) (br 92 (k 7 15 0x17d8ea26619c22ca9ab34b524e89b67166b03fa8e67aacafb38be5f8545b31d3845fc9cd62d5352946a2acbb2fcb34325a245495a93d9c9134ddb3551995756a5953566a7227f8b26b996ccc425c8744ccd27caf2994e4c96a3d986d7) (k 8 15 0xa4b34b32d48c9a2d917e9e976556722656a524994659a4ccb52ec50b34d99ba746c91506950a8749224449a270e24b2c64b3a8650aaac93653b611625f84892a2c515b4a6450947a1a634914392a629ac659a4b8914e44893661a64895a8bf33c45a6214f434c69e59ec6cd15122d9b1d1311ed4366c9c66c4c8591a59a9429c7f27d9a5a9669b4ddb2ab22a96899225375a8e122499465134e833f32bea6e4ea64692929b9e4266c2be92d9bda59a81))))
(br 56
(br 90
(br 161 (k 6 13 0x24ec590e6b35c332b95865ac4ab231ed24f6726c92f52e1ab308eabc57e2c8749cd633cbb334d92faac4fc9d85a8e9b) (br 141 (k 5 10 0x2fc9b25a5faec3664e4d9c2d713f61abe5798e2c52d5d9377717ea09a2c3eac6ca7a73) (br 151 (k 5 8 0x564c515e9f8f24ec548ab64c293943eb24e57f3d32347) (br 61 (k 7 13 0x13e5995e1d936b91cc36475266c29d3224d8e6ab176618912049526566274ee4db1c4cda353d41346b22e70a242b95a5393edf4314cd35cc31289f57d7fbb8e73724e0947362a6a5d93626d356c84eac75971c7d4b6170d) (br 41 (k 5 11 0x224912549f25c4b90eb318c7318a9a9c2c310b868e69ba2ca09a29b) (br 171 (k 6 15 0x22cc32ac438de4b8d6899365f8b922442178cf31cbf4f90d26daf9109accd5b51ec221d7256d478698f770c531d3e2f97e3f9cc4e9730f) (k 5 12 0x2d98e9f24e639ae6b1bc871fcaf10ec313a86a2c8698e619cd0f)))))))
(br 108
(k 7 13 0x335329293a21acd44d1d6891612ad1265860756693e9918497ac6c362aac22c7931d324892a18692c34c7649131329ab0c9b4e8654548568acc26cc3558b28eb254d53a25ec33461a30d1335ccd9b89ab0c99454d18dac4589224d93e2cc9f9b98e8d845a4e92b34c355aec1624eb3c4f9363ca7f5f19e379284ec9492cccfa26cb125cb333da213a44922cf61935494d127d56b9)
(br 102
(br 92 (k 5 14 0xbb31c872be4aa12c49127a58a6c9d2ac99902369f424459204ea1a88a62a64266164e962d1) (br 100 (k 4 5 0x2bca52fc5db0c86a36b1) (k 7 15 0xc56193aa12044e94ab138458b444e92118e86da54214d2270915689a4528a57092268969589e4559160ee41aad8e6b835aad7e619362fc6b30d3a2acd730d422755e588a50d60eaacaf2c6d29914a2bce167a1626ce15d9354956319)))
(br 99 (k 7 15 0x2e4d12650b1b4bb3142fcbb9986f30cb92659e2658a2652585a44a08912e64a2aa9e98b132fc794c94342d3d688c29d11230c9d5c8b93468e6286293a68d64692252d384b9998b9386169ec8426ac3264d153d9e3467a62850e74c54c53d4d66739059b44ab2edc24ce6315) (br 78 (k 6 11 0x3ea449b30c81224a1384b9162595725d97e628c54f49bcce721fd0f4ceea184892e499a89334f5392e642af1a24d97f15) (br 75 (k 6 15 0xb92ac5dc345dc6c2ad769109ec954130c7d34572be8e6408b13150b86a37211725d8bb4863633cd186ce515) (br 72 (k 5 12 0x30c8b4961a998ca8d972c533ca7a4a8d9571517e97a1a24a365592121d2f2fd72bb) (br 138 (k 4 6 0x3449957aac689c33706bdad5f1b) (k 6 15 0x13543487a669e98a46c649b576314bb45cb453d8a9ea66314bb968b9a8a142e59e62a7a33ea3ae5379981f50ab9625691a539224e124ab12669292a7918576224790f2b13451721)))))))))
(br 76
(br 108
(br 141 (k 4 5 0x31493afc6ba9c619aeb522ab1) (br 99 (k 5 10 0x59c4ccd1664aa6c79274c30cda8b0e3c93abf10f4d8fe2cc9b2758aa517e9f) (br 155 (k 5 10 0x435850bf559665a99249d87a90ca5052a19a9d13d02b8d845aa24d1) (k 7 15 0xb330c66ad4a71a922493d86a23166720c9fba85999ec6067b1b34a5244c39f8cd49cc3218c542d161875d16a45a542790681116d1ccaac3e927324c3315221d4c56694a9d14d51ebebd91da19ab93b422772e286a5cc55d55525c693f49f062cca7ad8b31695ae9eb386699d239fa86bf2c6169c91d33430c7e599623991a53ea493a2761226a30d))))
(br 90
(br 107 (k 5 10 0x127236e150c46d169b93e5f936c54ccaba6e5cc2cb1) (k 7 15 0x39aee772cc9b2fd430af22dc231a4e859365889b6289b6691b4bd7e7513a5c89d3ac3c63a365593a5c9694e515a489b2e6ba2fc8b2ac62acc85e1c3ba750217f0b86a445c9135995e0ab7098a85acc8b6798e26d7e9f))
(br 102
(br 92
(k 6 13 0x42ca72c4cf27cc721667962ab0c73450a9326c0daaed449d928d44f99e638634993645122216ab0bf85a4c9bb2846e658121a6bd46ea7514f1ed4e6b98e4f9331fd5643cab1fd36c5)
(br 88 (k 5 8 0x13743435c542519e8a9d455a36868c6c51ae1287f22d8a1d0c549515559258693a9f) (br 87 (k 4 8 0x8d98ecf2fc9b21a8da9c53a7470aa315) (br 83 (k 5 10 0x10b2ad372751b0e63f8732447f86a6e4ea36c513ac907f23719384b287992c3) (br 95 (k 6 11 0x5ec938598b0d4dd1b30c9b0fe498a19fd9e9e83f50e668a89fb4e8a98e6729f4385aac4098e42d331ad56434ab459369f) (br 100 (k 0 0 0x0) (br 97 (k 4 7 0x1ac9b628771ad9e48aac9d) (br 107 (k 0 0 0x0) (k 6 15 0x8d936c709d455064d8cfa8f4f58ca787f4ccef2714f1ccee1f93e9785c458fe2324e39a9e99a4a4724e998ed132d689b0e999ac4fa5e3fa6d8aab)))))))))
(k 7 15 0x935c957334f45c956cf0c3368c248ac449d19678bf8590b3c85fc2d220b326d1b27d7e911858ac703f87270a147922c9125d9e31d37999624f53362ce42452d215665f9511a264b855f150d63854e24c915f93e4648d2fd6615eab1ec9304fc4d72558be3c97e3152243a0d1530d8e9d))))
(br 51
(k 8 15 0x18644a749f216a53149999e62ae430d3a2e4d11c23fa859e31c9b35cd18a8611bc7d30d8aaf0a12458a232ab618a13455e33c7d34572cd1191a4794e8793354a33469185151e43cce461a754227caf285124847d30d72bb0d15993e5d8c33447d5c8d1166611bc59aaac363859b0c9f1a2618fab92ee1a57ccf2ee36d91a26282bd8b391e489508cf3157231c9c912a1216a52e522458ab4b857966d10f244a8468986628fab94e8331ad3d224792542accf61863298fab90b99090e97b857618645a84d11e4489a3190932299e629563e9a2b96689b1726199eb32ec5c83c8e65ca6ccf59a944e94a9f0529dcbf2cc9b3358633d164faadb285)
(br 46
(br 61 (br 108 (k 5 10 0x16a48b3c1fd9e318eab953430ea245aac62966c70cf539670d1564994a33d4f1b) (br 90 (k 6 12 0x2553d709a4512049113d8d8ae40a8434d6446d43391028d98e792169c9a2c689b4b470a2721137399e92742c9bb2857a37214e58ab9) (br 102 (k 6 8 0x1e469344812a23c855c56b264a8491142284d28c902c50852848d53965314fa1ad9f1548115ec5929a2b9) (k 7 15 0x3153d27a9b957330d11b55e3c92734516344b99e89babe6685c849092a438a11c2895794a1b592494c35c8c93cd441b5724acb4508af1851a3c9024492a688af64c5414a8ac84872552f5da445091a5d8f252922408cf57c875c9569712264896c94c35c8cf4e5a28a98ac7)))) (br 90 (k 5 9 0x344a1244baa5a3155990ae4142b936a627092268ce42e58a93a16d9) (br 108 (k 5 10 0x91254cd46d8645aac1cc97a36c35599ea719a448fa4892a64a7c63956a5) (br 102 (k 5 9 0x12d18ea1204d11e46914229d56b918b191763a99ec9) (k 7 15 0x62abd3342c44cf467a7a99ce4ac8f25c9921b50d9cd442ccab2949b30d726892a64cb4509a264c545598a46d42689928b19e5c97e4a99252a440af46e424367296aed7250843ae592970c3495654cd769e9331a27f11c99b859e2e4e1346164958a3462ac7)))))
(br 41
(br 88 (k 0 0 0x0) (br 61 (br 99 (k 6 10 0x32e9babc5c89f5a95e9b30c93986bb17c26cf20f89b968872949b57acc30d4a5c92e439667709121d5e4b93e4a97683) (br 155 (k 4 9 0x929ae5a9a3154cd0b186cd0be4b54e599aebb) (br 141 (k 5 10 0x14ecf1398a9b255cd99eaa32f5dc67a266bd1d2718a2d5775f) (br 134 (k 6 11 0x14f30d8a97abc9792ea724248d1d0b10b9092a669470fa5ebb135679762e5396298d85ad41d69e4f8b367a5ed9) (k 7 15 0x97244d13644f936cd0fe21a5a2cc6d5785993661ad49716a3caec67b6453936cd0f853a6cc31d8b525c91334908c39ea5e27d9abb19e2ab678633c8714e619365987c5a9b26695e5715e3bdaae42ccc35c9cc66a322673957457c855124490aec5d9264db35737d))))) (k 7 15 0x1e4d1334d94644d9860ea70a4cc92348757896ac66495f214bc3b8c65a9e5761a293204912849b66853b3c636cae4619925d8a16694d6ccdc4958a2163cc852f255761a479464b9668a7172c51130b5a8631d54d33db30d18a30d4e29c8b6781871d35e8f211733d5d99a29ccf6cc6c498e63f90e4a92e5097612a359fcaf27c874d89521caf2f8d9898971cc873b91931566254972849f2ed06c7)))
(br 36
(br 61 (br 161 (br 141 (k 2 3 0xaf33d5f) (br 134 (k 4 7 0x2ecc39274ea5b4709db2b6459a5b0b29751) (k 7 15 0x1271664d8b326c3eb90a71f4b51b4d14c572570a75c9363b1724d85cabcd959994599cc66a04689272bd2d58d51b0aac21d2759976a78461d88e11ab3224952f8d11bd063154f4db1c335694e59e25521335ab998cd5a521859399e8a71bea37d))) (k 8 14 0x114d13149ca2a5a99b372168a8b34c4c5cc9312bf86c70e19799e22ebe59cc51beff1b151a78de3fafe67a5f0d19eafa1e9787948513232cd254a22bcc73344b9b10b456c66c864972cd2264aad4d94e827a1e4f90e67aecd94588c9c262b3c6f19e4dd7e3618b133352f18a469372121d5e7d0f22c84eaecab2bcb0ad441a94cd488b0b851217666a747313aa891657aac5464aaaa7b370c5a3a16a8c35422924694b7528e9ed7486ce4a3a472154572434ab31c16872b290da68812291b616cd642459e99a7a46c99c85134f58a166619364f58ab93456a4f468ae53735d0d46d9a2d46f2947f2bd0f18a8a8da9edfc6290659a1b6b46d8f2d)) (br 141 (k 5 10 0x14eab18a6789b20cc3ada7a8aafc679b262a2a7d19f2d16a539a343) (br 151 (k 6 8 0xe14e4c519e62a874719e2753f1e6cad91b2449729c9a33d1b29b98e3853b152b28e8d9538c22ccde2fd8751) (k 8 15 0x8c9b23653b61194730a11e4e151d76689b25ac34579665d986c70c3439c23aae4be8d93361a6389ed5486b14a8d9515b0885a33414cd3f4f64a12ac533d3d0fa289275fb64538c23e9a261b3461b1c22cc3496b25faeefe51d334f455b648697255986cd156c70a0a6637cfd0f51eb24cd7ebbdd93314a5c99745556d918659b1c2ccd7ac97ebbd38af156cd31cac97ea3aecae8d92eccda7a4a68dff263f18e55848b3d5f2e45c90248a1c6696ae12aeb2254cd0ecabcd886d355f21ccf2ad7e4dc731c30d2e4ab3e95f22a9ea1c628fecf176e12ac060796c91248973591725998f9b1b2489726698ebf1b2439f47f5715e5c98e1fcc735caf29d3657ccf21d662743796ac71c30d2e43a90e7098e4e9721b21a4e972635d8d9384a71f457ad55743))))
(br 31
(br 88 (k 0 0 0x0) (k 8 15 0x1735156d474f4a74cc68957151224a8a730d7264aec7097222a9ec858d43d3357a74494d14d93333d864f956c710b4cc918c834a46b23c90242da22ed0b648a71f4d15cb343a9026493a236a1aed4a2953e234514dc9d1bca527c812e4cf5389f2956606d418b63bd3c9b0d252b0c6694a9298458c816698652a2a8b55b6424556539023c9a26497213ac91924e8a28d236a51e4890792253a52b4462a668d93a6199e55a44628a8a7b211fd4eb9578591a4811e48913abea36c91431452d53986b95d8951dcc52e4d10ec5f11c4eacc2acaf455a2a09869b63861966b92ec619a250c3bb0aac27d3659b1c4f8de3f96967abe97c341f65eafc6db27b))
(br 26
(br 88 (k 0 0 0x0) (br 61 (br 141 (k 5 9 0xbb5cd8d17635d13a3a4eaf1bc50cc54668e93b3c67a2a629775f1731bd6718ca2cd8fb2f) (br 134 (k 6 12 0x12f649c2bb19270b143c902689c2cf2be1d89d4d4a7abb7561e8ed909f1fccf6689e57d7f33cd6564f23852a33d0f0b19248ad215653a747922db3651c233457a9d7351) (br 155 (k 6 10 0xb9324c309b62933538a13462aaf0b957a743352f4869e2e479204a13264a15f9355e66bb0d23c97268ad48aa161dd2612876cda5ac7) (br 99 (k 5 9 0x1d4e10de5ad0c250ec64a32512332d23ab6e6c3357515d414993342d514f6877d) (k 7 15 0xd91866899a2cd76c48d19c8813463213eaf14366a5ebb295926ca74b4922a4a728c8d12c9436caac25b3342d5b4e8ead098ab28ab6c84f9b240a9ea249535594c556d0b2b351be89aa7490abd514b7860f21c9229d161b298aaf2432d0d95654ea0d476ab9))))) (k 8 15 0x2d8fe6ca741d5b2689c30d19e3a9c2b90b32fd92436725c9b2c7192489a22e4512accf6c8311c27922d6a1869d61c5558d516385caec2e59a3fa74434a267b64536c6c3916b513a5fb0ea8b1c565c49d5858b1a30d57ca8a2a9ea1c6298ecf176e113a45aac0757142184b52728ce9d8e2d499acaa8e2d725453d4749ed54c527ab52a365b09215a5392d3655453dbe9590e17056153a82308df5118aaad1c6cd961a15e6ca746c8d985aa2b90d1968aa26d3a57b1c2ce161846f506a2a3c34574313f1e5b2b48d9aea72274c7155619c3378a8d932490ae4c74de8e44d591b2a7504611c26fa8863a6ed94e4d19ecbc295b28c8d9465023c87d5c8af172b5709426491529da31b)))
(br 21
(br 88
(k 0 0 0x0)
(br 61 (br 99 (k 5 10 0xc506521d5eb30ec5993e4709d5995e4f97c4e95e688de4a93e830c2378935a9dc8a9b24958a9b) (br 108 (k 6 10 0x6333cf230ea227d131d46333ec6b914e9d14d18d3ed799e18ccf9784dacebf0d0c63aa9a67abf1b) (k 8 15 0x539aeb929453b0c30c49d928c8f25707d3a0aea712f2b9f4c3186538fe1f5c82fd3c53e426f33c9f0de678fe1f4be1a0ee539ae37d3c40a7d5f1872f9b88b30ca78daec4e9722e53d192348f2ac9a34745642164d1464b9c68b327ce12e4d1bd8d146c73b490d07d618de4fa74b948a1eaf102176698da1a6889d4dd0dac8709a29d1c268cdc4e9c268c6e921231b34468cdd0d9c8539aebb2bc8598ab310ec326d72b5))) (br 141 (k 5 9 0x2549b29c6897248abc578b69d192cd1a261b1c3453d348f25cad45a9365387533ed6d9) (br 161 (k 6 9 0x5d97e5995e6ca744986d419664dae42ecb32d61618ccf6c8d92bea22bccf2ce8f0d09b9689b2a89b4e8cf4f55ec7) (br 151 (k 5 8 0xc643abe8d10e678c75119229cea43a6c648ea67b148aaa2e1) (br 191 (k 6 11 0x9309cc35614dee24dc89c369aaf9445d98e89b84c58ae63b3c276c21d55f33ce186939324d9638cf385736b) (k 8 15 0x2fcc9102bb2e42e5769d14d57d0d2899ed909b384f245ad429ed11846f30d3ac394fa8b1c6ca322bcd94e85095e61966c90d3592669eaa296ce4d96389318649b3c46a323ea1c89b85721b23c9a250d357157c87216238a13f98acf3861b6b1925c9229ca2a4e87533db25a8bf6394f0d94ed845799e4f50e70ae44ea72a39b25ac3427d3a969474f55ec7b5eec4e853b64b5868753857220cc32cd8e2ed0d4e45d9c2b91769d15f434a267b649ca1a5cad4af93e5fb0ea8b1eafa70b95d94d6c8b95a8bf5458e1b29d19e70c34439c2b9166a894757b1ed793)))))))
(br 16
(br 88 (k 0 0 0x0) (br 61 (br 141 (k 5 9 0x8729c9731c62a2aaf13c6f0c54668eaba4ecf16a689175f) (k 8 15 0x1a2cf0916199a688f22ed921768919b4919a790775db24d9b0a74448d1b4a926ca3234459466faab25a4e8b5908b530cf22d4c3488ab6c879274b18f24e9a2cd18aafbeae426d86308de6889b5a8708ea55cccbb42c68c54c5beb1caa98e1aecd2d4c74f83b9666bd3d8f278bb31cde0d6cd21d1324e4654e899afbb22b7f5794f344999a357af9472733d4565f371133b90e2ccd96b85da9c7d22c628dab531d3e14e85d3cbe14e3e9165a98e9fbf86397651384de1215d8b645c9c61a4eb393c8c9c262d5c5a9564fb1d9e0fa45a7c6396a5f18ecfaf8bb14e62d1d655455e314abd1e5f0d)) (br 141 (k 5 9 0xbb1c2a1b3cc529aa0941b2b646293a6cd6c6693a6c98a53d44b6aa2a1a7e6798b3d1c26c98b15) (br 151 (k 5 10 0x6c8de68aa236686afa349c8752ad836c95ea88632ad37a3a6c6c9425c992c52429c8c78aaa2e1) (k 7 15 0xaa91274970a25599ed918a70ad45f93ec71b2508b51bcd16390231d3a266505599e8d9b2e2d722249d315a1634d913b473128eab33d594b2d46c21d49d273653155119aa8cf6fa2b30b2cad92ceacd1c709b35186d0c344e1868e1559723158e266a3c84872cebf1b28cad2cd3165461ab0d642cb6162d7d99a8f914f6876b)))))
(br 11
(br 61 (k 8 14 0x30ca513ec518ab91729ba3697b24a188962936154c322697b149b5c88dda5395648990e90a728dae45d936619e5c211652acc8725c9b2aca768ad4292e1348f21e63221c852449d24c9b5c89f22ca72949b30cd7649a2cd09b2447518ccf5c861ae53a30b61558319569f1bcaba4e4bb3d2f868cf57e36d90ab2d5331064dd3cbe26cb32961e3849b66e5e20c4e9264a90eb3678b9294b54fb1c99a7a5c84894a37a0cb9122528822c906b335ca77087d2e466b84892ee4e33ca72ece18c88ac853d16653cbc488e713104cd62866c543599ac529d36af) (br 151 (k 5 9 0x18cab6c8d99e9318a8aba3a6c5599e364ea364a264b142ae2aa3aa2e1) (br 141 (k 5 7 0x57c64630ab5fabe57a6c2d4d167a2ae10b9365395ab0ec5) (k 8 15 0xb9344668aa9117268a74972be86ac25c95667b6455a1662a4e70ad46797e4fa9ec70af3653a33c871366b98ce15c90b19ed91b351167478694766d8e19e5fa9c7d55d0c689722e4cf2ad8a938872ae3244cd77084ea5a9fc2c85956d931f334f43793f47a1eec4892e4e9a2435612e4ab33db242ce15a8bf6386789e5fae46c96785c345fa9ec716aaba1e9c2e54e639ae2f91367d3e3795161d7e5456367887334bf9fa1e3144e8e15c98e55cccc6b6466d4e308df5121e9f97f0b19e3793f47a1e4c3258a858c72fcea31e9aaf956679137095959c5c95663c2c2ecaf538c237d442d4a75c9a33d51e877f0d9344e1868e15c9562fd8e2bca735cbf10e4aa425fa7abb18ab32ae876b))))
(br 61
(br 141
(k 6 12 0x44c51f3ec7947bf947bb8d75066e93abc579bc7091d44e8e334ab30d1393b3c4d973318deb39633851d44f0a61476cd915365473e8c533d272f28222a4e9ac2f9dc9b4e5875a91533da21dd175f)
(br 134 (k 7 13 0xcd5644d59a5a864b34954852f5dd1c59d5fa5aaea6a722bc9d4b48ba3b145a92a5d99a1e46398ac92423cae4d1a3b3c9ca96af876274791668ba3b645d98ab4922172cf3159a24a8ca9a9d1767922db3650cd6299e63862d649560c496b23c973215d57627d4f33d5f6cd4431eb2b38d62ef47544a1d3ca3d34cf4b5419089f13cc71fd5f33d9a17cc727c7f57d0f0b) (br 155 (k 7 13 0x1667719a5f35c4db1c35ca76689cb14d75a8cd2eeae63a7c92885aae93a7cc7a7dfc5d98e6f14e6b925346fe7f06b51d9a43a263144cdc2d7a4e6b44c459725db5f7629c7944cb318653a4a6bbfabc99a4a6892553cd1bfd7c18c7db18b5345a37091554547a793daca272f) (br 190 (k 7 14 0x2e4c30f2509a22433356c92cf551315722e522af0f24898a6889b30c90b8572b515e30d3a2845994eb90f87d24d59464792863e926b92baec5a99a1e5194ea045c942689164892e464d14e85c9a26b1c268a0c9b5789134457ae56aab12a559a25a85f5c8ee17261a747091aaf599362d5252e58ac7) (br 99 (br 218 (k 6 14 0x5652d68b221fcb22d48f670e159f048ea9e93ebc4b5679d09b464c23796b430f28a9159695f3116ac5167358931c3594b5662bc8a8eb2d9898a136b51be8761) (br 225 (k 5 11 0xc315e399876765c37a4b4f0ec245664f91c5593e3786f5790e8313e9b08757c9e61a5e678de77) (k 7 15 0x16a5d95e344c35c9ac5d972831dc5916a419764708d49ca526cf2c3aeab188ab84c349d3a3849b9693d26d1557acc4e67a6ca2b310de5ca4a2e56ac529a4b8ab2d6ce2d66217c9b53e86136b52385c9869d4b49b11a4da2aaf598b93658b61))) (br 85 (k 5 9 0x4f47db195448cb466d44af142629a2245728c8a13449156468ae519669852044891b5950db361) (k 8 15 0x284d13644f9b24db34428da166cf35cc32429cb156a4b9220ee68a4c53a6d9a09f244a37157c750aa3fb3db229caf0973b8be2054e5987d760c35d99ac39e429db24899b5113e4d92266cb4968fa4896a68abf862bc9f0af538fa5a922689d4599a231e0c3e9a35f1264b93e48b3c6696a48a1c5ab876ab914e4f9666187d688c334479224a714ed9186cd09126c833189e345664fabc538ee5987729cb30f8b925ec92baeec29d)))))))
(br 141 (k 7 14 0x5d99b470cfb2b644fed65395528682aed44a597f1515ea399e9f9a33d0fa6888eaca3a9c38944844ad4d128479546d22ecc5648c58c9b3611a2455c23664e8c8c361d8bbb27e1c315a5921a38c36555d29ea211b6d5446cb167b7f167a395d345419eaa343) (k 7 15 0x9d1ae7090e67ae45a95e67c3421cd64db1c1bd7e539ae35aec3799e43acc1f4d627ccf539665faac2b32530c6f2ccc518aa7a88b4d0ce1315395459e4fc79186538df516c8a0a62acaeab6acb6147498aaa90abaa0c3537a385c912b0d75511a2cd09d559372899ed92fa9bce67a142ab0c566d5ea8b1c70a741f5c3378acbc8b))))))))))))))))
(br 86
(br 138 (k 7 14 0x44dbe66a8b194bd392c2a2cc455892d946c6386fc64d131ca940a36bd272988df4bca9409194bd394e86fced471670b4bd8e8db246196a46c98b648db246ca85be978d935e733515246d455a5923469218e8dcc5b31d) (br 146 (br 140 (k 7 15 0x15e934b410255dac9dd5c9d9b2df46d7e2cb3b4773655c7b46d2696d9c4753566a26590bf6c93a3ca668590e5d8d92eca558acc335815153a9b89330d7240a36d72828e95d5161623b8b31d1b516a2334b14d66743) (k 6 12 0x12751334b505e8a5b5a6b5155852a469ad458e343518d834541358b26bd45722e6d214a4daaca8b0ec746c85ae692d911b124a131db2c9)) (br 140 (br 141 (k 4 7 0xcf35d3150d5b28a70a266ba874726ea3ab735) (br 156 (k 4 5 0x13b2b7411b291d1457cc7adcd4a28bf44e6b33) (br 161 (k 7 13 0x5795365275a1634bb31e64ae2a6a835110b4ecbba29526c93a274d9baa545c93a489322cd522e4d76cafca08ab275b226cb36fac42e54531cab9aa8215663cd4a5163458588ea8b336cb1a18f1d2c57153493ced41a8b341be5598f352959a5f6cf47) (k 7 15 0x15136463c2c4ea265f962b330e1766cb1d37274ab3d85eea270b62d0a83450bdb075d2f68b612aed7671766696242cbb6394755cc4559064d95e61891d1475474a3cb491a5a6723a59d7f4de8abf359452acc32ca6a2049b30c539b2335132c4d94d986b91029fa8e9aaaca3a6685b1e620bf48936b136566df147a2acaae9319a85fa26b318e9bd9c63cc69b5719a515754d53ad7)))) (k 8 15 0x4d6a2912a49a9524ce8685ad4b2a372d2969e99a1c65e2ae9a2ac97aee36e1282a48b924d2d2a4b567945544cd9ea66245892a496ae54985b445c9023352d25ab346d9e194812e526448b931e662e4c785b2434523a8a9626aa3a2652937515589214e6f9a3518d8d128414cd12652252937516388d835a0c9b6fa662ada26bd45720b5992a3452a2c72a2b9b48c7514b92c6a8973430c7ba8cdaa90a5a94ba2d34a8abebba4e37e8e9ec6e822949b42d3527ea8aca9789b6f9514bf4eb92aa5352f50eeac0ad24d732c7151b294a5a8a5596869ac6e62d9))))
(br 111
(br 134
(br 133
(br 69
(k 4 6 0x5394ac508754abebf10ebea6aab1b24894abd)
(br 85
(k 6 11 0x2457e679314d59aa0ae4a115951e625463a2959ad126a565474d59a4ab645f58f61d7f53d5f51ea233a5b21)
(br 61
(k 4 7 0xa727c2e4b514ac7b39b33590e9b)
(br 57 (k 4 5 0x29cbd25c5c94e5aa6c5aacec7) (br 53 (k 5 8 0x17a4ba1c5f97c1d48d21c995c85cd9d5f5f96a9b) (br 49 (k 5 9 0x2549d13f1b90ea725ccf10e9f1524e89116d3f51c975396a3253e9b) (br 45 (k 5 8 0x1524a94abf29c9f13e4396755d8e1324394aa6d9cb3b1ec18995cd3d7e9b) (br 41 (k 4 6 0x10ea719a4a90e9f2e2c1abea690e9b) (br 37 (k 4 7 0x9099a43a7c4eafc439715353f57d7e21d3e9b) (br 33 (k 4 5 0xa54eafc6690e9f2ce4396a26a8709d7e9b) (k 7 15 0x7711c5f19c6f21c17c362383f3b8ce438de1317e10e528de4f8dc9717e670d85fa6c970989fabebf17c7f33c972ba0c15c9d19e9e6792e4f82ba7ebf2f82c4e94e438de67895484874f8ac4383784e9fabebf4d84da0d2e09d8e678ec538a558c6e438be6792e33)))))))))))
(br 138
(k 5 7 0x5eb65193445797a618cd4c4c397b242bd9266c8c56662326728caa335)
(br 108
(br 163 (k 5 10 0x24415697d3d35bab12b93342e4f23259a4aa6cc3) (br 173 (k 4 10 0x52c9cd7d6b48d19a7aae9bcd54d) (br 154 (k 4 8 0xcf58531464255133372e30cab3f8cd5399f51) (br 151 (k 2 2 0x2db31) (br 166 (k 3 4 0x23a6193751) (k 6 15 0x30c993245cd235fea2b4a32909593256ba1891d4662a5855a9c53eaccfa7abe29ccf9f94b57c48ea28ccff071d))))))
(br 98 (k 6 10 0xbf33426acd44c66abb2f98ae451d5d4b662c90acae4f22e6265fa3297ce42e63a0835794a2953661b2459936a92e68f21) (br 78 (k 4 5 0x22625632cf08b67b2539) (k 6 15 0x4cb12b92ccb515e54b2457af48c931308ea448a2a0c8b2ce9e61890a5a66ae5351255cd04a926539226d112b19a886694e57a0cb330eb6334c9466cacf))))))
(br 138
(br 100 (k 6 15 0x1193445e97e1cc572755e3d90b27643932a72749f2844ea5eaf4d898ac4af61d1414953b7ec1ab73b51d354d8bf66a262bd55285873713197a3aa3c6cc7) (k 7 14 0x61aacc71662cca762c65314e4629365149ca4298df455a8a62dae762334913ba4b64b0a8b212a262a8b31a38909b2c31b2cd9189d2ae1610b51e33454e4d94c497a8e4c53d33e16ab19e66ace9dacac49da16314589325fa4719285862aca7264d15793731d2f89af48dab2334a2d6463a8a8dcc5b29c86193646d8a2b2c344d6646e62b18ccd4a8a9228a63d65316ca431d))
(br 144
(br 142 (br 108 (k 6 9 0xa52d4556a23c89bba8b3ccb1c19eea554c5dd6a2b913dba8bd2a4a0dd5893234da8d1452d3db3abe30e8f1b) (br 100 (k 5 8 0x514b9147a29478d972c50b931d06cf172a298e45c2c5c98f33) (k 7 15 0x106c746cab19ea38abb3db199a1662971566c2b919e2a666859a414a8db3d72ac98a7118e1d4a52d4c55c9e40ea3c98ab985a6653a046798e55840d8453dd5728918a2e59e85a669115f172a0ab351679499e8a7998ab1365fb1e16d1))) (k 6 14 0x53d434ed230bd2c68b4716753d47a2b4a3270a3aaea92b3c4b68e91a9ac508dd1e9a92b6431cab4d8c7669515156d1e52d5cc2d33))
(br 146
(br 80 (k 0 0 0x0) (k 7 15 0x5ab3d33079a896b0b0afab291a6b5152569505722469ab33515a5495058e1a35152541a2a36d928a62a666cb249c8b32b2a6a46c5ad92322666cd51d6c8cd44d1d5654d18a59c8ea25153b16264a469ab34a2c7616564cd44c6ca8b1d42e6719))
(br 140
(br 163 (k 6 13 0xc56941f1b6cec1a54315869884ca6d72578a2a4479274d62e4af53ac4a6ab20e46d53d61b38a71f50a3a92aa1a62474b1628c54c66acd) (br 133 (k 7 14 0x8121c589a25157e9b33426e8a3a98a36545b28a727c9b9694f55e6ab90b92c5369d10e4f8b95fb1c3349721d7227c9d5898e5e9cc18ab94d8b93154e5e9ec2e4b158545ac8b92f4b140858e874f4c66aab0914099a2b8e63153a4d5568b) (k 8 14 0x534b39674509fe2d0f53f073b48c48cfe1233b2e535474cd538a8d153548f2e544afa7f1d48f06c527ea7abe2ae3a516829195f43d6712a55d6762d649dabe5169f13b28c92269ccd4b2abf4148f2e514cd4b4ac8df1d27f4118f23c68b313a5ca3ac319aabc1b3c50589a28c326ccda685897ec32e5833364628abf334c719aab8e8bf9ab64a08c31624a9865795f43e26b36785c98e9babf35534a0a76a698e8dcc5b22ae9fd14408cd44d59489575895798cd460e9ecbb1ec3afeabc8d8a364a6d06cf5b1455d565b58c333513d3b3e5d72e4e71e2ea9cd166eaf85c956a718ec536462a86b0a9f458e95f1a75998aa1d3cccd5e6b33)))
(br 108 (br 141 (k 5 11 0xafb1ebfa7e2aca513689aa6cea1d444d6a33d29652d43b3afe9fcc54113661a8347) (br 162 (k 6 15 0xbaa0c4f44ee6625735d6aa9ed44a3aaa91b444f555aba8e4f67f812b2c2a9ac8dc54b05ee75914f6a2c0da497a9f49175b3a669fa8f41) (br 92 (k 6 10 0x1751310c5a8a8298a176254541527124c541bae64aca462eb0a5a96b2953148d59506eae29495049f99f138b) (br 99 (k 7 15 0x13d5253148d4161d0b4cc10d9a1e90a29b512a95f53d474ccceba8f3991875953548ea298a82baad2295654d69699f442cc9f3cb0e33f0c6249953575a88995d66253e83b50afa9f5155d0b4ccaa42f0e42ec63c8acd7d4f4cccf8b) (k 5 10 0x17f65554bd334c3565a1053d46d6a4ab25aa04a5))))) (k 7 12 0x25ac533c4fd7f0b18e67a364d4a919b474f454ccc898f25496a9699ac52a22449b14aab9f862a6cab2fe9e4f68f0b5ccc4a3a7a33ca8a25934128e98889ab254b3d2d1e4cda88cd9e8a72ce6617aab0ca4b54ab9292b525a3583aa6c6b5fb1e16d1)))))))
(br 76
(br 140 (k 7 15 0x2a2bf44c5fc2c4ea26cf23b33454918bf2acc728b7328b5d8599e28b0b4ed1d5258a2bac5ad8aeb3eb9d64c918f1d99a2acd11da8ab65662a99abc324e18aaa26296215e54b3d33a08cf3169a2bcc791ce429ea2ad849e1a629aecd28a6bd9c6bc4e8f1b) (br 142 (k 8 14 0x14eab6696ae12a46798a5162ac915266840aad318ab44ac8a74094a18aaad45912a3712a3690bd666a2a1cc549638279a3515668a4c57186b642a4cd14f3d18e54c55a217e97dad9114e5f9ae61d443a94a8ab44b56c86c992c51b25c98668d4543988b518668b3c5ab15c257cd961d7749c6cd1d3d29e831b0ada178127a85a84a497a46d0d2ac9e2fd13418abc3d44ba90d2acc7a8d64a298e8dd05b25c849d5ecf29d0b2a285a92cd038a176b2958f48ea242e9218e86a8b5122d75acb65a325) (br 146 (k 5 9 0x1695d55b0bd6ca8a36646a6d44326165896b414e4a4ab29c8bab3359325b315) (br 150 (k 3 6 0x3261b3b5048ac6d4d) (br 138 (br 133 (k 0 0 0x0) (k 7 15 0xc7564abd142fd8e558c986a8b3b312a8850b56cc93a57b1cacad41ed9ea916b61eaa66559d1a76cd70816552e11525798f316493115e4893a668fa54b842d2d0b12aad16a2989c2c92f5a22ea3ca7f594c5b32f1626c862cc4cd649c20a99eb84bd325553668eafa931b)) (k 6 14 0x70993413653116ba291b11b535b266e94b509b4fdb2a3d0c324c76296b899884ed14b14c4c5708335c2a196a54b3cb1a0cbc504a92d59e629b297ce50b))))))
(br 141
(br 56 (k 7 12 0x484365871d57c3863a8cd358721b2f0e18ea1a8a8d94568eb50e18ab452510d476a2ad9214668e4ea7b410a3c346695f1d46586384d94e5215a8c3242b51bf0e475a236539455194864a2424668e93b3d2f4f6827b) (br 51 (k 7 12 0x639768a97c9ea2aaf1bc344d61775f2a4ee6bb3c47521afa4e9b9194868f7f04da1ad938539454a89c3216191d4351568a832f06cc668221a5d98a96d1d197090d4f65e28ee1365198a86ca62334af70b0c989c3414963a85) (br 46 (k 7 14 0x1675fc6f5dd5726f355945dd655aeaecf095a4a42a19394666b5f15f33e3b4d1216ca2a30e325396a22ab59b2a4c74cd68b0f4711d4950d5d9b3411926889890248aa2d9324d18e8b51f4d170a824e5475061a3155190cbc28a96b846c9a253c6464c568e294a92a25adb331325612d65ab0f2114255972549154856ae18e886a4aadacabb46490a5ed94f68285) (br 41 (k 7 13 0x13d4859f572bd37286385399ad7c596be9bd34242cfafd046ca9223ab5abd7f57e428aa33470a744d9268939708d92d4d13863a36539505478695190cbca398a062b854590d1d2f3661a14a57b0c70a426cad46c8cf90a9ca3a7e51d51afd063a928c94755f51e2a2269fd1e3285) (br 36 (k 7 11 0x464515c3211b25acc390c7490a7a9685399f2136464cc63b4d1215d99e485b29ed048ea432f1525da8e1b2a3a2a5faf8de314a74f55e47490a2a8cd1c359535723b27678d93249ea9a70ad2a4aa31d28f0d4865e7b) (br 31 (k 7 11 0x131525211a31d505191199a9213468e29cd18e91d4f6836118a5d94eaf99e4365f4d12f8aa4339232a0a2a3663b252a2ada1a67a7a28b21a38bb315c24353d97a2a36452b0c9ed049088e44a8220552a74963a85) (br 26 (k 7 12 0x61d5d4951919e57921afa4e31ed992c7433e3b4d0cf23a66b035f90a928aa33472a2a3a7a9b94f41061b262a344e15463a90cbc19f4186a62928bb31632979193262a282b914790ad292aa2a0b64c93863a85) (k 8 15 0x9eb84d13645c9b3314b44bd35709b3150cf8ea7b21283190324e16196a68cbc62d7ca0b3e3a57cd9242cf4be1a19a5155f90a27474d6334d068cbe2a90ce4a8a329ea82908d93463a8ac9419f5d51513a3818a68b8545909b3472a23868eb2d061a2d4cd4b467b84c927ea1b642e4af5fed6618afb0c70dac97e1e8f2125a2bf2ab685db0ed63654f510c9a3aa26c94e9ed063a1516cae2b0c764a0de40b84d93244c5455a986649b31d1c2649b3478a886a875156c484955b52744d5eaf862a1acd9fd1e3285))))))))
(k 7 15 0x5057105ca945da08eb512354d2f45796a85b4433d21a0ce4d9242689b2564d13649da8a6b99ac9534bd8596542cd1366461b2b38f6366d6a194f5119b5b28b0ba0c6410b17ac74098b5ca8a15631a07323351352e1b5128a63d05b2244cd040e657e66b66331d063a6ea298b3b2426ccbc6bc2d922429cb251b15))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, true), (149, true)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 0 := hmem (150, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1.main
