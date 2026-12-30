import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3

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
    ClosedState 116 238 (0x8100080001400000000000000000000000, 0x4125c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x4008100080001000000000000000000000000, 0x4125c760000400000000000000000000000) ∧
    ClosedState 116 238 (0x1000100080001000000000000000000000000, 0x4965c76c400000000000000000000000000) ∧
    ClosedState 116 238 (0x100081001000000000000000000000000, 0x904925c768000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 146
(br 127 (k 7 13 0x649a2a18c39589750d274ad428f28691a66243595b47d958a34859225f5b42d3325f2b6d98609e6d90e8927443985a2b313f4ad23256c35885da4f3542d468292b909b6cb1566192342d964acbb6a992a70db414c325e9e3b90b68a32d7) (br 107 (k 7 13 0x45d0b34c99885b6caca9ebbc5c1a4b19ccd521be8a59877d364972b2bbc173242c4ba4e246977dc5a7430d0525d7645a161152f2ddb636cd347d4cbab26d2ade42e964cd3f266af9674bc089730d059cca42de16919a50a49d1b5054c5b6d5) (br 147 (k 6 9 0xd550cac6998656c7ca1986858d330e566ab44a99622c49aa1c7d30d5626a876a8d3344959a2c34eacc9a98e4d53a0c723d0d2b42d335292b5bd86cb) (k 7 15 0x252d141ca7272539962788d2952e5d8478febdadb2334c69ccd43b7939139accad6f52cbba98894653911a8c8feb5a6695b2ca7a5659b6427976d35586d9773354c1a7599c9772b52e524ad1f63b0cb79391a4cf3649915d22579352dcd342d4332d8e4fcaf296c3948b3245ab31))))
(br 130
(br 156
(br 82 (k 5 15 0x54a3c8ba565911c2ce653a559fecb10b4eb6ccf1b60e29d61a26a99fed728465b1c6391ead) (br 152 (k 5 10 0x1865094e65aad3f22657922d50adb2cbb354db95a7e90bfc47996c7) (br 72 (k 5 8 0x4d6741c6aa268c3ceb5c9996a8bacc6399ead1326a98edd) (br 42 (k 5 11 0x14232cb32853a23cb394b0c4bd21cab32a9b026aa52d7166af29e2ce56ff) (br 22 (k 6 10 0x22c9ea86a8b0c9fa9d170c25a95b6756750dfe578af29daf590a732cd72bcd3950b529cad3762629dfe27aa16195f81) (k 8 15 0x56c899214bdfe949b7751ff474b4b3a26a1df4b3a864e9ab6925b512273d16e9094b50e6a89a4e95863aa694b0d3b49ca191e59bfcaf99857cacd749d21b596f54c8f31cd72be2e0b29d1b48d264c72b467c19c6b4a36aca452d40b59132579b2286a995663b0c5f66aa99ab1322ea985892e9d266fa6ab5caf34e545996a3895a508c349cd72bc95a4e96bfcc71535655789a56ad94734b355669e9eca4328d34c95256df493b54d381))))))
(br 148 (k 6 13 0x49cd70ff2bc1935eda53cd12a935284b4cf5553494f61eb235ca12b52b44d2253e635712d898972ecd30a16daa5862cd5e5bc972edaf07196999872f) (br 158 (k 5 12 0x36d170d21ae53d44d9528a5b4ab29d143a8b02acd4ca1a0e57aac57a266bb54c7) (br 150 (k 5 10 0x53976d92a453996569714851e2a4cb6f0d7a1aaf530cb35cd9a1aae97bfc529224aa74c7) (k 7 15 0x13f4bcb79fe63a5f6d1594ae8683acf7d20e97d94a5a7e97d548b9211665dcacdb7f8959fe8994acb36d56256995a459091bab32b4a25aa63cc4484cb50d561653a7f975156655f4acd4caca74ff25f51448a993a7faa289cc98e243072755350cff31ef24ac2ded129d3f55aa64e9fe5dd0c59ae65d99e6ea569fcbcc76c97914e6eaab3129463db5992ae97d455335)))))
(br 150
(br 99
(k 5 10 0x36d0b364898dea189a94b3949ca961a6697ab41f5232b49789891988b57f94acb)
(br 148
(k 7 15 0x1751af0729eadd34624c33284aa3aea229395a90a30d273fc6190acb4bc836d1a2a79275b468996aa5553922927428afc4d3b2ce90d5d395366a34533ba83fa1697185274e56a4a89aa7f074e42f2afcd467a7d370229f65186a3a549dad7527d0a7b2d333a88a32d6a4292a1b6c359895215a24d447a555a910ff4294f5254758d53534a7d5e6a49c4ce0ea79a36d246aa69)
(br 127
(k 7 11 0x4e462d3156c4c77156859bb434ac9996a61acc51976619562ac8b2edb2a712a30da94490b8c8ee53539a7a86d71ae4894aa389890c5751cbba789ac4d212c4a3538a54c92b4856a484db48d2b49d86cb)
(br 78 (k 6 11 0x2dea994e68ae25c589266fac332ad896a1288a42b5c2ec38b0dae22661aa50b1c5965c47168a9453d3d41c776b88544966692722cf122569a32cd19397691) (br 169 (k 5 9 0x8fb44b329c25d3949d8629e2629d4a36cd36ba3c6996353487618d129d5665) (br 183 (br 50 (k 6 10 0xc323e83b44890c36ca9c6194acb052b2cdd89a629390e1ec8b4cd234ecdb61861a1669cd52136dae8f) (br 43 (k 5 10 0x1062296ad132ca70dd29e266ba4e49e5e49e8e4d46bab6db9da168f) (br 36 (k 5 9 0x14d48cb6b0c692442466ab2a9a91d3d3b26b27186d7) (br 29 (k 4 9 0x32cfa5585a98c4c6911eaa88a5a92ac314ed7) (k 7 15 0x1b28f2326c9933534464c840c3134ed279a9674c54a5a8d730c69293310ea538fea51ae6186430cea6c94e588ac5692a3d2169a9a26dce4a949d1f7d29a2ad864890b6ba4e48e63b516653861a9c839fc2290a892c51e2d))))) (k 6 11 0x10b15554626a78d99d95e93cd46899659dc4262c32665aa4430a95966d9b22d5663654e135a1aeaa3a5e974e5a37d)))))))
(br 158
(br 107
(br 106 (k 5 9 0x14b16f0b14e85c8c99c4c4ca42a7a2ebb13a5b9396251944e66a79738ba62db) (br 148 (k 4 9 0xabe046069f4d5a5754e49ca4eaca63174bcd1) (k 7 15 0x50d1325e8ba4ec334c364c91b264dbc9185b39ca97db688316e54a3c93a5e8bdbd4a2fb395a6b212152aea4adf490aa3355c49cd678624685a95a95b559da8be9926ca739516b6d1066594ea527359d382d5324bf1258df4c925f716a44d6fb6d16a9ad67325f56d6a441a9559c5a742ed39ca8b5b685da0c7752939ac89ca96c334d1f53)))
(br 87 (k 6 12 0x21c95598b329c83518a75d93144d4f6db5428d1336daa56994571ba6d9a22ccdb24ea36aa3c89aac47906c7) (br 82 (k 6 12 0x23253952cb1192a5961a5a21fd27464ad6caac559a35308cb0cab689b66488ca1654a3c4725e83e2c9a94b4d6fb4359cab65a748991e2a44c9166127596c7) (br 97 (br 99 (k 4 6 0x23c834bd432672b256dd) (br 85 (k 5 8 0x41c9d5d44d555659b265302b68ba3ea62699d4b5) (k 7 15 0x1b71358c83cecc6b4ac292a5a927baa72652cc5ed4f48d6306ccd565a6a5f3b4cd43b7943a591353d434ae4e554b59ca3cc6aea5aaaa598db4ad3952d1f531b226b6f545272ed691b65ace6b216b522eb352d6da364ac9b3351d4d29d))) (br 137 (k 7 15 0xd514e6e95a68904b995a4ba735906c92eb332ca15a9321aa2696aa1254a72b69e16a6a98f351ab3b998d52ada27d1355c4aca72d54a52b31c99c3a673119e0b6d54a49d5998e699b6659542accb6c56aa783ecd53b999a25f07da78db1f53b999a269) (k 4 7 0x1336a91e55acd43135565aa5598f2b))))))
(br 154
(br 99
(br 101 (k 4 7 0x16b3e8975ac4c9ca5f27294ff) (br 110 (k 4 9 0x99c4caf3fc3651e97a868fa56c32966da8d0b) (br 74 (k 4 5 0x11f50d2f0c25365264a32a1) (br 71 (k 4 6 0x36d0b34cc318689869324ea4494aa1) (br 65 (k 4 8 0x22c4bd43508cac31433149caf) (br 59 (k 4 8 0x11350d2b1bc116a11f62693ccc55b0e99a24b5) (br 137 (k 5 15 0x95a1c3b308eaa1116a327c9d244972143a95a25cae5899e7d08b50a2447) (k 0 0 0x0))))))))
(br 85
(br 101 (k 6 14 0x214a925cfb1327297c9c1fe262e9275d56213c572747f25d4650d7d5476a2b5192b2652d73252d755471628e5290b0c6896a1fc674ad8653bfc8c9524e94ea5) (k 7 15 0x4b9f49199a3f1349cff45cc3041a446914347cee41a94a592e7d898c8a32250f49d0cb75619074ad1320d5e44d4f4ac8991e95a5e9fd0dfe257394be4ed10d24392298a2e9394a619b20cb750f5a2ad1227f8ea5287d2453b2952799a2e21d1f23d866aa84485fe2b50e2265da1c3fa9452b0db2588989f5aaa7))
(br 127
(k 7 13 0xd915589836e671348519a794b48ece2165db6e573916689976519962e656d2d2b6189fb23815d495ce52119e9e2971348c5d9872b0cf4f35e674d176899461dd96ca8cb58d2352d2b2ed863266ec4ccb48d4b4ada22474b4ad6a5ccb7af6b1ae651c4e672f0c365ae630dae2cd0b5a8cb17c8fa7d5c65a1632cd5518b5599a743)
(br 106
(k 6 11 0x4ac458b64a5391a519518b3699b7131766d8bb3656668abc939ba68a44254b185a464c6262c4955d8b32bc974c5b6d7)
(br 148
(k 8 15 0xa3a9ea9833b199f1322695e7c99a4695ac7594fc89ac66ba634b25685aa645e9661eb235d4f6dd5c4c6561866ba26a13257da6dd4a9a465655399947ba8b53454faba7f0716da78c4aaad2b1ad8ab34fa695383c8444d3b49d4fde94f4af0244d2136d75b68e68c269224adac8a15f48d1a24795425214b516895e046daea53d23b3acaafa9aabdb43495b591d8899b690aeb6d1aeba8ba58e040b512568d3593280a4d15e6facbdb444d653b39)
(br 87 (k 0 0 0x0) (br 169 (k 7 15 0x9da56a5b0c6dc4c69b5d270aa1128cdb4b16188cb0d27116a59b65db5eb21d48534861b5cb32d493b452235cd152a7430d4e30d1224469295b51a26cdb4954e8b46182ed87591876d1a53a47d2b9da4e898ec8f89d6b88ca76b230cbba795741e762ccdb89a4e4908b898b6a1a969991f44cd76da1669976570d7ac850b0ca7348d15282551695b0c44d2b20c536196e51b6d0b34d1e65) (br 183 (br 50 (k 6 10 0xacb5d27139366b220adac318644996539a41c5a253a9489a16989a62de4e3124bb2cd36b90e116350ce4588e3192c36c8b9ca8c9c9126ca349dc9d868f) (br 43 (k 5 9 0x2b2d72daac8d2c31ae68a446894ea5089a95966b94e5b9a65fd4b1a283a8cabc9d868f) (br 36 (k 5 10 0x16d1875912e54976551a45392e549f4448bb4ea329129aa1aaf3b186698911a56d4eb5caba5f27) (br 29 (k 5 7 0xcb3ec4ca735c34912539b2c31596b96d5658630cd29d) (k 8 15 0x464c92a443152b1186d929c46aeaa888d6c84f3651235ca564a321966dc4c89ceca514e69b5e725494f93df48393925ca9bf89cd3d8541cadca852b2cb727cd32ccee44cc329546468892b64f990d36b8a71f62661a4fb50144c9b6b5d272aab21b3595b586564d9464512c52224444ca73ba0e550824489485348831c5191964191661a9c8cb454a9d0c353a4e6c8a92d48544883a339d32b851ae9393b52c6961db4954e99e2d))))) (k 6 12 0xbad2539364c90cb34672b88a75c5b254a3264a944b88b30d9630c6f4791235ca55396669044a32d190890b5d270b314865bc9a6736d1ae939622cd2b224d291)))))))))
(br 110 (k 7 14 0x3fc42dae4e5219d922899fe98b5444cc394e1431cd59887f2de737524e9f9aa22e9ddf5991a2a7bfd89534c707e1492ec4b567249c90db422f3993d6652272b4932d531c8f4a47fa534f98d546a98e7fa621fe6acc69a2634d94a3365) (br 178 (k 5 7 0xd7244a1aecab1fe98b6cd3051a9d4f7f92248c5bb6c8bacdaf4d) (k 8 15 0x273595c45acd1acc849cae2c4ad298ca4b4a52c4c64b49b21f46555672948daa848d556625a5915549c9b379227598cd344869a53632606539d28669a262d6622d26cc869a15e89d354f24397346721ae8537ab4d65a56b46ba274d8ce5435c3f25cd93eb022cca135caa35d9d4a4d232b39365a1605891b35927658932c4b02acc6529aae348b9179885ba1669ce4d9a69312735594849eb38153633852629096a8b8ff44d4e4a9222ce8bce531485ae485a37d25e9f9b2365899c8d744cd91ae89ce69a13244a857d1666b94f559884c64e69d565375095ce626a592e7fa4e1b2af2d5663fd1354d4e25298b6d536b939465a36d))))))))
  · exact (br 86
(br 104
(k 7 14 0x29eab28cd312328e9ecb358a7aaca334d1e28c872be866352d8fae414a46d65114d529a58aca94511d5299cb0c5d63241511aca5250d3fb48db564a59cbfc4f5695660a4b51788951564d908dacce66b2718630e325c8619fe8d18a6d9a669948a9b7a9ec46b24454b45)
(br 154
(br 127 (k 6 13 0x4c5592869fde4a3ca5197348ca52bcdf494d349faa6bea9a1ea5244a33b1232bcab2a6e9499a8695aa6e6953bee64aba9aa9e346dace5399653d5395a8739) (k 7 15 0x5851edb314d908f6db1cbb063ce5b966450f4319ba8b55f6c24f6a2a6842a3505536b22ce8fb6c9cb326cd64ac9a6c7b6ae42972966519c0aa223f615467219252a33751b4b54f4c0d36b2272a5b6c9cb1cb3b6b0c63afa1a5594457242d5642e53312169890555d4b545595b53d95afeb98c32ecd32668590b638935593b2b59863ae53d6586cd4e3f27))
(br 74 (k 7 13 0xc750c2bdb65d94624ccf235a6b92cc6f88d1fd43a591f45d76c31be5d9115c92236d910c49f5295f4515134db69fcc4257451549159a62a78b3a18ee266db50d2b4794eff216599763fd059588f2ce2f27) (br 204 (k 6 10 0xd934d2714b64a0b6d20b8d1174fcdb529273feca566fa0c3113a8a52bcff4c429124aca260a1d6526d) (br 54 (br 224 (k 6 11 0x21cc314a3aa521256282b1c31c9f529113a8d21a652465296156282cac34d8e2bd673f07d295857fa62464a55c95e34d86db) (br 234 (k 5 10 0xa6ac4949a40fe93a33adac96236479464ffb28c745e22a50f214912349315665305) (br 130 (k 4 7 0x18695b4d0b18e8bc9c3fd311a67244a53ad) (k 7 15 0x144794e4b9d6b4245d4dbe84231c9f232c2c5c85a32dbac8d92e622a535a52a9a690d92e75ad0839536fa34927889d4294f29c91214a39124c5144294726528ac6a7319d6ac41a68cae5312bcc33a83fc856d946d342cc53496329)))) (k 6 14 0x3257b6daa636c779f8db32d3e3257b59a2e326a28d0cb47db63191647ea68b8cb18d1f63843bfd670b2568b9fc479964acc745d8648895a0edb31d72d31052951195a2f27))))))
(br 98
(br 150 (k 6 11 0x6d96319364b90d73fdb62cea65967e20aff49d4595a546da862a6a8bfd45958ff5b54549ec283dc4169a6ee54a4cb42588b96a569b8acb2120ad1) (br 166 (br 152 (k 4 10 0x1f77288ae469265a9365291b2d4a534f) (k 6 15 0x4f94b4bd2165969069d1569b8b5a9ab6c365b783342b8932b4c8505a7ae42169eaf034d4581d6836a223ea0ab91a4995e6e20b96da0b814a5199a8b32575334e42ff094b6e9e9aa425c521b0a32d7)) (br 78 (k 6 10 0x464484954141a60a529338da7ae46c8d21a5196a8db344959494f6760ad71055c9214ca5268a32ff12a90971959a28c8bacd5714bc95beadb27) (br 70 (br 190 (k 5 8 0x4a68bad09595a2e6de648b9b77134436a528ca72d889cd2f324c71b35) (br 206 (k 3 6 0x2cab4a42ff51527) (k 7 15 0x4d4d709aa1682d3d72a52bc8296288a6ab2bfc5c8af559ff310ff4bdaa88d14948dbb88d7295a2166b94e5299a8b9265694e6436d122262aaaa26d114979fe954853541572349811fe98e36f25163251653ad))) (k 7 14 0x6da2e95a5494e64bca52b4dc43c96a94a32bca73351294e66a36ee2908d74c44e66ab2a234b1a32f1424e4515a54a6bb6c5464e6baf2b4a5305484da20a1d469445294142f508949d56a6d1686d9666d0b336db29ccd571484d11e86d5c4d14849b6d)))))
(br 106
(br 78 (k 6 15 0x12b47cd12cc958d3a429a9a4994e434a73850fa8913319598bb2cca3539a2ff294598d18586b414bda9e972fb396d9354e646d7) (br 158 (k 7 10 0x1f41eef5614d44fad436c9f5c8876894f4f0b9344a7a796aa51212555e539a212a908db53da28d0faa187573450eea19a24ad5b52d4334c85a5e9accd6727139599214d51731aa2a54d18594b27353273331394bd15b64d4552d646d7) (br 166 (k 7 14 0x2549f31c1be4bae69e8f14f5dd6d515727fcac2a2a2a96db4fd2127d731f12b0f6ee1b26d4389a84f90ebb36d452110b9aa7ebfa87817f890b02ff4655e235911347d2e68a15f7322662b328a51521988b35792b50ca32430b48dfea725ea294f4d53185ab642d61a5a8636d3f2ce664fd172ce46d7) (br 70 (k 7 15 0x1b62e4712bd66459ae6d1664e46da5dae93899acd2342dfe52e8ad116a36b633512b41db61452d57257a627fc8445c992ad72578e26d2633559921605454a94509959a165bbfda245d61216d127264cd5af7d09f253392d46d9a649d3d722cd5e2e495285214d42cd4f295b6d17f8d142c358872652edb415af8d) (br 182 (br 38 (k 3 4 0x1f4d7344a1) (k 6 15 0x1714fcdb2e2c7051ce566639b6c6cd42ed4b14adf6d81bd124ca1c691fe7d51493a0f311274f8fa51932b92bd662628295eb314a9f538ff2bd2768898b6cd1415ae6d)) (k 6 12 0x6fa0e95b6c0ab0b34cb75ca6a4cc88a968bcad359397341e624d5217facc908ff4c5668ba9c515b6d7))))))
(br 130
(br 78 (br 127 (k 4 9 0x5cd8b99accd729ccb50c50d964d5b72b) (br 147 (br 150 (k 1 1 0x12b) (br 158 (k 3 4 0x12b25495dc535) (k 6 15 0x4cc63a42cb1968918e4394a65cac287592654a22e9aa6695a163fb2cc334c95b1d724a93558465cacc35994353daf7d))) (k 7 15 0x34ca5a6a9ee2c99aae8b89ace553534bb9597d47e96a1b0c6594e3650b50cd32dc8d5cd3c85a9e4c8fe468b353ca35b8c7256b332d8777256a186d92ad331d7253a1c619762e5a66fa4432c468fe5bb6c7716ec75c94ea5286254c9b6e9e42eeed7))) (br 70 (k 7 15 0x4ad215a58d2d2accf4a7cb44d6b2b8ada9096a9c9694e71b991a24593e2e56630e428bdbc35d4f8595949c65a5869ae4cb139acace576129eac8b94b64f5329a36e9e16b59619222e54a485351a29acf52d9395e36e62ab166658d14d6862e668a86b353e664d4a1b2cd195bfc9fa969e93fc0a7329) (br 150 (k 5 11 0x32d4a68da4b494a952d489264d90d22f2994a893a54593a9271fd4a5aae431cdb39) (k 6 15 0xd71329519435d294a8d24d1d449cd71ea94939ae1d572b50d922529266da196ab14e6bd4c65b1cff5281121cd657931cd9168ca94db47fa638d429294a9b46b8ff2bc9535ca5368952949b4d))))
(br 78 (k 7 13 0x875ca7294a3448539445726ca52750da5f6423aa52991ae65b2430cd76592ab10b726b2b47d076d88f17c774ad8e0b18b94390a57271214d68695c6495a2e6dc2c5ca359648cd922c26576c990b4d6964d672db6b94e4e5615441b71721cab2c851c5c875c8ab6c87f4cd64166b24cdc46190e32d4691956858fe46c45a2a5) (br 74 (k 7 14 0x324b90df598776b9a28d1296ba4ea2894a348891a995ccf4649632d0a75cd6b2874b22c53cac7f98f236188f2e50637d2648d0b5192d1f48d23e68d2c35cd93451e2b9fe63a5c30d7268b7db607f42d27464da3e92331a908423ccd51146a5ab929c6bbfd76a5) (br 70 (k 7 13 0xaf5c8e21be6be05399a9292e52d3246232642b316655a2c9f0ab1669f5ca8a445fe488ff949ae51b4434a72558ae32dfe0d264b6c9f4784847965a7c5646990b32534da566fab88919866d2638d2166adb5c845c875c9fedb22dae5f5351273fecacaafb3916aa28cb595a4196b27f9a46598613c876788788ae5a2a5) (br 82 (br 150 (k 5 8 0x49c858fe8ca22b913ea7171485b6d729e21e22d1) (br 62 (k 5 8 0x1176b9968b11e48d1942cb75c996db02ae56a1358ee47996c7) (k 7 15 0x4852f28adb232b8b2cd71fe31d6f54c6dd1d23ac8aca7290d7cab33e6a25f2b0d76ccd62260545b88a735cacb226cad30b16fac9b3351c4a8ad2b7c669a372d4ad34d0b6ae772cca73351c71a4849ca43595c4604db35d914874234ae33530a38a6a8cd36fa6d232147aca9a88c2c5beb3191fcda3448b31d8657899a84a3d0e4e18e689b7595f488dc4b1a28db22cd1515ae36c61b2cd135c9b3d))) (k 7 12 0x365915e45c945216857114697ca4978bea472b31d65aca64939866ba8a252939d5355645f4da90a657249cd726cf4485724489ecd65288853a7b21127599ae53cd59231cd7589f427cc76485c9b26d889a32d)))))))))
  · exact (br 98
(br 142
(br 82
(br 84 (k 5 9 0x30ab0ee56526549099a487d27712a3a625ccb4a4d54276e2b087369) (br 92 (k 5 9 0x9d1348b8de585f65388dd0ec43c92a4e9141fdb61e58e4a8627d0cb1ecfb638ee99) (k 7 15 0x3ecb43d6942aa84636c2b8adaa8845b2cfb44cbbaa955b2e64dc8939765f59ca2b28732ad670a87228a2aa65435930a5f9a22c2a2a64bb9694550d248d2ca0fb6daac5354358772b294550b1eb2226c735c45f42acb6e92790abbf8511e51a3ba4e22d3345cab3fc9f5db642ca796f6ae4eac22cab09e47369)))
(br 46
(br 92
(k 7 13 0x29bb92343d2dab50eeccd545996a4f94e2d52a548ea41d696a531508e44cda6658bb2dd2a32c7b33cfb2dd8e12a4e8b23cad45bad2aa91a7d598a12753f591f6538522a56929cf227c951e51a2ce5b8ea46904468e429aa96a5b4c2b3b69565432918e3b8b68c725ecab7e6442b92b7aba94e5427ec2584193ba0f9d5a9554a45231e93ad7221969f0e62d85269acc9546856656c71dd4299)
(br 107
(k 6 12 0x3451341c2d532a4ad254d84ac8f2d4a926c9534509d2647adc8522883994c7741d4233cbb29cb7264f232d6b2916a5396e5dbfc5a5912d482a1a5e36da337)
(br 62
(k 5 11 0x234b51292d4f2429492c892ab1b269a9c95156419762db99627221498f0a6aa3451a992d2a9)
(br 127 (br 47 (k 5 11 0x26e6dafeb359d4f29ccb2669bbeca79a31317707) (br 42 (k 4 6 0x36cd332c3c952b329cb7) (br 37 (k 4 7 0x2865229124689e453b64a9) (br 32 (k 4 11 0xb5cc8aead7125b8ea99125692d329364a9) (br 27 (k 5 10 0x19693cac5394c659dc4a93a5aaaed1177070bb4c8e23c9b2548cb29d4225ec755cbbb38ea87) (br 22 (k 3 5 0xa683a846ce4569) (k 7 15 0x99364a912e53a8463977671a2539d43ecb529d42286b2a48922cca73c8d112a3d49d321dca76c9527314e6d93e265263a96e0f0993656a56549aab22190791ad32389525093e4e8f62dca11251a3f92a176991c479364a924e5494ea11d50e23))))))) (k 7 13 0x17cc75fd6f25668a8683a7c69a66639fc639a265a0ecf1b2ac96b4c9526d8d32ecdb9b839942048323cd658f36e5214e5092ed332cdb2eca94e848cdb958eea11324aacc6daa58e274851d4346b2b49e43468697b643c9b7292a55687)))))
(br 58
(br 131
(k 5 9 0x94956971163fcfc2e4d9398a7278b95a4d9a58d94b87928552d3156af)
(br 151 (k 5 8 0x12b1a323129264a92ada267bec4b8731fe6663916db) (br 161 (k 6 10 0x10b48c5596657da66dd849da1631df65587db1cd36d89536c834f1b22ac6b9e48d4c9452d65254b4413f2769a76559b631cdb919f67703d49cd963972527324b6c294961352b0d768b2b) (br 166 (k 7 15 0x94a85690fb6c712d0b22ae85fc2d1325295972a4bef0a365694a6ca48cfb4fd1357eab2d29654898e5565aeef4a79f6b592b53d475256f2968bca53b4c6bba504d104872346c58e39948b20b5524c9726ca144a4995081d3c8a2551a15c8a24c9b2256d0e15955965345) (br 181 (k 5 11 0x95a4e7db1c95a4e7dcdcccb5254a93451f6ff0d3a7a564cae42d532d4a5ae88a254b12a4ad361) (br 191 (k 6 10 0x29cfb2269b9ae7d94f4f3169ba8a94cac6dafc6c87dd55325565254b4452df6698d393a766f4854d5696452d85a2e32b492a5692e64761) (br 196 (k 5 6 0x5aad2c74dcca91a8bca4235323ed1794ad24b55361) (br 201 (k 6 9 0x44cfb2267dd3ca79f667cac235664f96a54b446d9f6bf1a6918db34ee6344cf23d2b2fe164a54919e992a4aa22cd336daf61) (k 8 15 0x790e77236d4794929b89eca398f4794991a6494a924a523b4adcccb52b08f254ad22a5495a74249c8d1a6539666d93eb91736912dd48ffb4aa6e261555684491b659b643c87224da4a24ed334ac4396f0b36c99a7693a1695da53f948b944c8d22ccf11a67972d31fe54972fb4cd5c1ad7357572a48a4bfd232dd32288ff63cdb94ad24d49a9feb3137919fe9ab4c4699efb1662cd5222cd14fb6eafa726a4ccd145cf62165ca64515c4a3ca51e28a9d972e4a92995a5295c56e4fc53a2eb39714edf69bd847dafd2b11a5ab46af9d)))))))))
(br 40
(k 7 14 0x17caf28e688a4a14ec254fa491173edb65981cd564797c934eda22ad6a4a95e790b5398fa57b64938cf898fa6b8d70cb2ed0e31d226bd647d9778f0bb439236b1c8d1122b3254c7193559764918e5dd9c39d444392e39a852617c49167511f73b284de2cd6f1a337274598e63e942c791859a1665a265f1ae34cb313cee1dd8e4ad443ed8e5dd9c4aa85fe99)
(br 34
(k 7 12 0xa11722e56a14b2221cb950887969640b92097eb50f4b296a444d0c723ce6208d32a9224389a791765b8d32ecf2c8852969f410ab2a48726c9322ecb7244b92bcf2249291564a96a489e4af1fed9388126b2b8972949a2ab2548b92a5d996992bcfa8d)
(br 28
(k 7 13 0x5a92a1687a284b68bfd2ad6b2549613ff1216a3d0b495137325912433ce65a86a1e8952f885439222449a7914216f550b2338e64aad4a11e84a922b516954a2a521a329364997f81cce27f90b291241a6994a5175996a79489291e50e5785992a6d935728d)
(br 22
(k 7 13 0x3eccf2e47d0bb269161ea142a90aa10599cc7b2c85c964194a8592447a1bc6b0fc8242ad4284209223eae5495649a1e8b90ff358ce910915992a7d4c87d6c87d254db248509665796f29564459b668b64e28d)
(br 16
(k 6 15 0x7db6d565a966459264a86a579e44e8fa4d0c41f5564592a5793a490b20f47dcb5911e48d3e879644b52a842cb4549e4b56b87d0d45393a5a954594384aa34468527d124969657299)
(br 10
(br 108 (k 2 3 0x7d27cd1) (k 6 15 0x798b9f64296a3e852508620f3173ec92b90d12ccaf2d4f2249435916b4916668ca445d292bc9389))
(br 76 (br 70 (k 6 12 0x1a65d96e410b34a4ab1e83a16e7d2444a149e4850e61e876478d40bb2089eb327c955c8fa2e4ff488f24d172459223c8fa49) (br 62 (k 7 13 0x2265f11363977672dc34cee6964e7d9232b294a92b08f44a12b63acc9334caa246b324cbb2ac9a29c92790a424f615fd6b4c73214972c4e446396e2a42fa76b32dcab3b8c7a5cbb0a46b7d82928e59125732d) (k 8 15 0x6f2fd132acff35c3b8deb91e964439ae2843ed8e59ae4a96241cc8b5a82fb1c8b1ee64b28508f6b98e398c72e4b2951273ed666984887ab323c1ea549f5a849d66549a6791674a16e5ae64d9c886bbecd332eaa509543c9722a924214a127dae2c8a92ccaa1fe478f2b32ed2210b2d0de478f4a15c9342144d2a5595242fc77c49f65ccb4b24b492012967132d36449c88fb2a8a2a920e66be24b9969656a9d))) (br 196 (k 4 12 0x7d292a6acaae90a3e893295c45ada559092d9) (br 148 (k 5 6 0x22d172d43e85224b2c498decf1fea58de52c6f4890ed1) (br 172 (br 108 (k 3 4 0xf4a122e458fa49) (k 5 15 0x7d03d5592a4b83e9223d0e84a2accf269765c86a5b96a579e432eba22cb72bcfa49)) (k 5 9 0x2bc491f41573345cfb268fab91662adb62bdb2791722493b69))))))))))))))
(br 154
(br 88
(k 6 11 0x1b55d5346d9662ad16ecb329487d2bca59ca343fcafae863c4cafa694b190794e4458cb290a4fa3691ab51134a5a1488f24a552bc8a9b6929a28971e43eaa54b2d)
(br 58
(br 150 (k 5 7 0x6cdb4b596a6cd146d9663c828f45898ca44bc8de538faa514e5aaba6e4fa1f652b9) (br 166 (k 5 7 0x5155d3448c9b48c8ca2d1fe579b2989728d0a246aaa7d) (br 70 (k 6 10 0x492e45ab64a11729ca528cb135d173bd252579726ca33ad093c4cff2be8a168ff46449488fa4a5739d) (br 54 (br 140 (k 0 0 0x0) (k 6 15 0x50ae4914c5890822c8929c94a48972c89523c9714a45150db4c8b722e56bbd172dca53ad05a5c9239d)) (k 4 9 0x3caaa9491928b12464fa1ea635d)))))
(br 148
(k 5 9 0x1671316aff166b922e3e9165988b5ab2caf116cf0821ca8a488fad1)
(br 46 (k 7 13 0x3fc8c8927f9053105daac974e4f28c9f4ac85093e4a967598b8048423cd656a3e84aad742b91b27f9a2172639feba8ffa28dbb9195acb22d8b1228a845c8c69a64451234d94653a29cd10c4d92b228a86daa5) (br 40 (k 6 10 0x6d3264b9772d27632a50495656d2264895f5d4651a0fa4894a57a346da6853a965a790d12d5fe8995e24adb2ed4ad9) (br 34 (k 7 14 0x49104da3eae4710b91b5565295e5a9e4508e2d9aca34369594653a0b94671a4e96b5946ee452cb4a693a9684f92ab93651b7101b5726ca329ce34b546824aab2d4af36ae56d4c4911e6ba1b28ca72549b69a0b26c952a52465a39) (br 28 (k 6 14 0x24471168da539a32d0a722d2536d342adfe57531166972ecb54392222d2545d4a57857a262d4c4a56c8a58c8a2aa7132bc91296720de5a9b429995728d) (br 22 (k 5 9 0xd93448d172082b91f46c9251a54dc40da328fab90e210b651a8c96b59) (br 16 (k 5 7 0x4643d0a93e9732d0594b4d93287a9d0579043d3c8622bc8b1f4928d) (br 172 (k 6 15 0x254677250d349d0af208ca3e9421a2428da16a57e75715e595466ba214b5246da411665594ab08f4f220eb08f39d2bac6a46aad9519172a124889925b28d) (k 6 13 0x1431911ad92a4969423cb320d4329047d0b6de4821eb32790ccc5d251b66f1f572579251a0a63296ab944c3ca95b2c481acb55371)))))))))))
(br 146
(br 88 (k 5 8 0x6f4a54c56d28ab494a23533712728ce545a4b5ae82495f5d46d64ac9452bcd78c9334d) (k 8 15 0x25c72b9157256c734dfe4656154572988bb6ca640a38d4693227f5352c93968998d15852ba59765cee4288423c973a92c2d4b2b1917369a6a9496ada17663ade4b92b1dd775b54f4c5c95a51a234eab92669b712620f2a5b3a509b47d215728c82d45f1f5fe488939a699adaff4c6ba5ca347f9ae5c9b2266ff2e51a3fcd726d3429b9d585758c87a1cc872e51a5aa75325786d28a514db4d28ab6a34a6a3246a754b59))
(br 166
(br 162
(br 88
(k 6 13 0x4d1746d2269499e22ca7258ee1684b1dcfba50a41e6524c94434d4b8994a57a345653b899ae57c652d)
(br 148
(k 5 9 0x117268ba7932aa10d37f83e9f68bd2e2657a34d09472dcff46942d8a652d)
(br 76
(k 7 15 0x29e7dcb42906526a848d13f8582ec977fa3f3f7d9538b917a1a264fcd32ee763fcb0a951395c6452da65d8fb5fd1f50e7e574fb9591797d6454f72698958efb952a626bb6433d5352a2623edb63d47c894f4ada514a3990e6ba27191f48ca748dd09674aeb339)
(br 58
(k 5 8 0x36e323ca5a46e8446953710fa6893f2be323c91a51)
(br 40
(k 5 11 0x6da5da51b76f2ee32d4872564f2a50fa8b89f3454ad9)
(br 46 (k 5 7 0x1b14e4292729593f8c91ba11193ec7d5c9fe1e4a1326b7c654b59) (br 28 (k 5 12 0x1b12b2d10578a4d9459f68bb62ae8d91e6e2ac8d94e5a28d) (br 184 (k 4 7 0x3ed17172d90fa6ca942d1b25091aaed64a9) (br 22 (k 4 6 0x2c88319284d907da2e496c9a28d) (br 16 (k 5 9 0xac9f4550b2651b42e7722a9b2792752d0579e4b92083ed64928d) (br 70 (br 36 (k 1 1 0x117) (k 5 15 0xfa970fc6b7d88baea2e6883a45cd1129e42ec253cc646d36465)) (k 4 6 0xb3192e4793641c49aa1))))))))))))
(br 88 (k 4 7 0x97dec4d3b35ca5312e4989dcae331) (br 148 (k 5 6 0x3fd1316e54b5c5dd4f48a26990a75a47d3a932b9) (br 70 (k 4 6 0x3fcaf244a48f2a5313311f6b898f15d32b9) (k 8 15 0x65275493641f4a72ca66b48216c82154e243eca75c8596c953711fe8999e1b57fa267dde816964910643e9045498e8ca92651e54a11fa7a67893666213413722b8884328fa291044b964495ca64068da25df653919584d9688a3891268f2a54c4d9372b94c8e412ea387d6ca646ca26b4dc4b48e54a4894998914ba8aed58ee3fd13de8af12a972ed4b5294435cff52522989721f54b2a42c24d4ca5ca592fb1528da75)))))
(br 172 (k 6 11 0x4ac771756a22eb5976321444d244211251a990974bc6f1f51734425dfe99469638d0911f5292e4a5a3ec6c4cff2bd1a2575712b4cce54341c2e5322aa85192e965256329fe6b97457a35635d) (br 82 (k 6 11 0x9c9725cc4d14493644a11a29ca36db652d241d2f2ae53ec253e5f530a2bee5ea387fac74b85a4c25caf2edf6a3895d5d6185a0ca79ae9d9ff23b2cb49d) (br 148 (br 150 (k 7 15 0xa7aaab2b5c8d3fd3b6e51368442c538f46d0ee839f4b48b457904ea4ecffb28af46ef42448d7fa7634cdb6ba27a90af1b4578da9118e579f4ea2a4bb1feb790a549d45a468d73fcb0ceecb6d0d320e973a8b746acaa3d141f6ca1a66b12347ec283d7483d1cea2cd1ab9) (k 6 14 0x174176aa990af4987da4f427f96e8d0a12e8dacaaca46b522d48d57d555894f2fd734adaf2577733eae2af935dd85bf8b9d5d961fe89b4cbb2be0f5d0872e4ba5a85a1fecb3451a9d)) (k 5 8 0x8d664aed944c8da5493b3fecb6d2623c846de6da2368a1f6d22d269a32ff1f6d72becb2d))))))))
(br 94
(br 146
(br 99
(br 87 (k 0 0 0x0) (br 74 (k 2 2 0x32499) (k 5 15 0xacababed1d1712d3565a5685c9cfb2948ba567db0c9590b36d2b659f6ff)))
(br 127
(br 105 (k 7 15 0x4d7271f4dd3f49c65966bb09aac2cb254d12ceba2cd2e32cb398cec658a14dc95344b39ddcc586762cd679fa9e9ba0e4792a689436b11f5989d2ada2db2e625d5d4e68ea79474b5394d54d8f961254b33464f0b1a250976345359ca4f33) (k 7 15 0x2eca342c7da5693aa24ac8e4ad6e8c8a39f43e9a53185acc274de8fa84938b9cfd5749d8326a8ca8c93a6a8cace7655d47112b4aa298a6a9cc9e164fe56cb30c8f8af4ad0b26e95ccd575989742d197d8b32bd1e65b6c93a7e3325792b594d54d99b44166bb9d9f63ee7e0b385a5c671cc7f36c4caecfb9983fccd193ed86d7))
(br 85
(k 6 11 0x32c10e891a51965897d6535689b32719649ca18c9b2a527224831b2d128c8a76c97645d1f69b0c85a0eaf)
(br 78
(k 7 14 0xa11a46f34434cb3b0a7a838d3a788fb4cbb2cd2f36cae9b3171a707ac8194b3b0a9e9ea0e69b6b5c51d35659a21bcb76ba44342bbc9d1f5c54da39192442d1a66a37869565b6c30fb4acd1938a728cbb11d4f49e163f8d75b8e2a5)
(br 155
(k 5 11 0xa5ced472866da7e30da7174bd3315f074ac6b96e9dbec2ccd73467727)
(br 176
(k 7 14 0x3442c4b53e8d2389a24ab5d3b0b393a567da2ec31967da946594b61a9e6994f57869c2cdb32cc34bc57a96fb45dae4acd312bac94a649715f68e85a2e9ae4c59da47ddde4e8f16a32cfb9384b96efb1ec4cb2cdb2ecd329693a95ae36d5e65)
(br 50
(k 6 12 0x2dc6c9b465ad52d052b2c95a98cb34da3274c499a86658cb36d4b49cd322e97a8699976659b67d9cea6d71f6af)
(br 169 (br 43 (k 5 8 0x1f68fa62a7a9429e6669a2e3ece6d723e839f6c30a56592a53d196b919598d332d0b4d5a327) (br 36 (k 5 8 0x16d25e9aa2f591874f1873b1423e92a599a26b9595946f4d52327) (br 29 (k 6 9 0x36ccb28d4f2ec6592a32da2699672711749e322ecdba79a22730b45e7a83b5c999a693a56839f634e2ec3) (br 22 (k 5 11 0x894ad196592a4ad664d5a3271a26ca942983a8ca7a68a0ed728e9da2e4b72ab8a6ac3) (br 8 (k 5 13 0x142914c442d594bd0745dae6195d93813190a42953528851acb644692728942c9) (br 15 (k 6 12 0x14b270d13ed074c927449b3591596ba4ec925e8fa4f35186938c321513711f66190b51d2f45d076ba621972b2ccd793df45d93545eb2a790b53d07988d916689464d14ae4fb5) (k 7 15 0x14f23f270aad3cfb5ccd141d3216727449b3591596b88552b2485a5e8fa4f351869386db0c8544dc4959f645d0761868c2d2f45d076b907988b34ac9ab2cd793df44d517ac93334d3fa7865a7e5da2ed34cc65d0d0b0b3a3cae4e11253e5c859b74f41e63b5))))))) (k 5 10 0xc352d4314f50e4ea5a2ecb127284cb99b26a194659c2c449438ca7afb)))))))))
(br 142
(br 99
(k 6 13 0x12d2d45a9f44d07d4296a8927a153b5525694a49d293553a8892656a193895666a0ebb54ad4aa10c9264aa3e8ea95)
(br 148
(k 7 15 0x69a846b9a72d234d11073446d8fad72cf26b396e52d4236cd32662ddf66db44ea52cfb36c7d9b6751a89d29d67284699b67522d5450992aea5a5a42a912c9ba9332ecfb44d4baaa545552d23565659926792a53a14344cf35ccb29c8538837a96712152a254911d5421c46d1f49392b4763c6f3fd0b2dd1214b4a90a711d4551f4325547d1ae69bfcb7148551426d4c822cda891f592b5)
(br 127
(br 154 (k 4 8 0x234a12c2bfa0e48e5e89664a925ed9) (k 7 15 0x54b3375344d9292344a135ccb4c992344fe539b2525992246bb64eb550fa364e2ce844a26cb264db324d9aa8a72ceca851766594e5086cd55a2a50cb344c94493229db2b507daedae59946618b3699a295))
(br 85
(k 5 12 0xa10388fab5296b2d130c52a9216b3544b2cd31244dd55a1966a694ed9196a9)
(br 155
(br 78 (k 6 13 0x4d57529475166508326c241284896b95968d5414355654aa554ea4294ac68146b9a3cd0b3346c283cf44d0d74499295) (br 57 (k 7 13 0x2154b4d42bb7b9195dbbad3611a22ecfb6b94393161899b699a568b8a936df7891b695a4e8b9f77f25693a2e49d5f7ddd41a761599f6539436b32e35ec235cd34cd17b99273eda3431b6a5a767da572f) (k 7 15 0xa9a5a6b575fc83aef752969aa0eb9d0d2f0a527dae4a94e525a36112b2ee0e4d6ae9786db5cb3346c21f24e4297623d2f6b9f6539a39911a1f48d21592548449a96a2252a254b5509a22d0a72a74298ad2b0a5e838519a64f1a74b167272a485478ec2a9f61288a4a8ea4d52f6b9554b5a249)))
(br 57
(k 7 14 0x14f2679734489cf4939867dd0ca1dd489a876b14a4a90b4d0dbcbcbcb487d1a485648cb12ea7448b5324894c8b52946489365a4953610db6b8fb36c77599a250eeab5a5e0ea42a2499b0e6449d439ea9e52d23535a23254926453932892a6c38b0829a8a71ae8f4f4772cccbaa8c932c6a1b4451a42086a899754b4e29aa7a854487122499689422692a9d)
(br 78
(br 197 (k 5 11 0x29ca1254b31ae61922891af070a56c912ac932d1196389063254e5986a2d512525a22692b61) (br 204 (k 4 10 0x2aa5296a99124c91c48913495) (br 211 (k 6 10 0x1f6a5ac2524a93ad54b793264ad4104716ba142694e658e268a94649526caaa9ecd435d126999295) (br 218 (k 5 7 0x1490e248ad46c95264cd4549d46b996688e2a51126999295) (br 225 (k 4 7 0x64ad4851a2a513495152dcab26c92b35) (k 6 15 0x36464ad41c4416ba14659a2a50388938921512324d254b72ac9b3357341a6c2649124c9a249db2aca92e8d543454a4d1592d5126999295))))))
(br 197 (k 6 8 0x1131b67dd2c7f19254a8c68ccd2726a548a951897214a9998fb28cb3938b32a5a63ed1749d555a4aaf169761) (br 204 (k 6 9 0x2769ae4caa8aac6d2c44a92b4993271928507b50d1330cdb6b8d949c4ab25662666dac2a5d548d2d5a36f) (k 8 15 0x2148d32559244a12a46c9522247d5a90a4a8b429cd19a88a3a92a49049cd3aa94a69b4889ac8af28ca5254b329d9256452e2532132b5192cab1b65a48cf224a754d84a4992a585aa25493264eae96141c858fe5b8aa971f75d0fe3ed5e364c95193c4ba66325463d49ede54ed42148d6c95241c858fe5b8aa971f75d1463d2268593ca949f6a0d4448fab52149516955594954d49212a5994ec9264aaaeab2a6b5933adcb2a5289ec9db7bada45a94ab2d2453aa6c3a7))))))))))
(br 150
(br 104 (k 6 12 0x12341c1f77a2d7521f72a34a9e216dad72466ba949aada1fd4ac30975290a5e5235a6ca5aa522f3294666b3b0d94666aa68b6cd4952d65313) (br 89 (br 152 (k 5 12 0x13d1a634cfa2251a489323a8ba38ad48512ba99074adfe9ba5555) (br 52 (k 5 9 0x2bcff30c30c71129448d6da488c95e4fb3520eb0a7b5519285) (k 7 15 0x8509442ad43fe6ab2aaa08f27ce6c93fcaf30d6a42904255335d555214b526a5ab4c42932db32dfe47d61297355546cad4950e28589895264976b9867d0699d49524a564a4b734cb1448490a4b1214958c93291))) (k 8 15 0x1fe9d95e9ba6abb44cfb2ac4d5768986951b248c94a9ab0c579869894acf0974196e4a4a54dd5e464b7276a596141d4d9995f0b29a8c8ee9eac283c4d162553514a2dd2f5392aff26a4aa749aaeaaa88a4892ad4ca44bdf68fcdd76152418fa972f225cfa388eebb13d4d6529babdb61fc1692a98a773328654a6b4b13a5292abb6190b2da98a9a94d544c4cb6526e488fa952da4885daa4b13eaf22a5862976341e9f35276a5ad5a6d7122b6a522daff35d3db285948536922894a47126294cf4649f56a21531aa8ff35ca7a32c315224a0eb0816c8d5492e35449927d252bcad42d712dcaf28ca466a0d6ff0aeba9162245daa549265fe7d0572652944cb56a4fb3b024aa4993e8a72d482d73282146d2ec5d9947223c65692fb49324274392eccaa91f4549c54acb)))
(br 166
(br 154 (br 99 (k 4 10 0x2ae9e7d22c2ab0ca54c4ff2d6a89fe98b2c95) (br 127 (k 6 13 0x32cd109752da248d1347d8699aba332fe5b9234ccdb2ecc36b8d34ce3e4e566508d953e7c30dae508a34ce3e30d9667112549b351) (br 148 (k 4 5 0x1552266269fbd23e899876d18633d5d89a3f59) (br 85 (k 4 9 0x9cb46966d9194e5a7131b33130caf) (k 7 15 0x8ced48fa629da66978d74c61689d4cc49a29ea3247d0b44ea78b2164c53b30d334bd13a995c227538cab24915e989ae89919325394bd234c4a5c4ea66524699a5e899318bdf489861a2685abc42b7aaeccc89986d347d8430caa364c930cd234d6d0d2a9adb39466262ded7154c3346b2488a715265074713454a9d))))) (k 6 14 0x585298594f9188f4a62ed714f5b6468bb0c324a96954a25243294a94e58d31c9519285ba9194a6ab1308511748edeb0977a55288f294ab586cb3b1392aeeab2aab31))
(br 170
(br 154 (br 152 (k 5 8 0x2e6a7cbd070e432d1ebea6e63b24919b689b64a9) (br 137 (k 6 13 0x48cbcb42ac953a7a7b43193b7afe8f95e8c9936857729e9f39122aca460fa48ab252e4d964a99e192d594667e4d4e6baef6114651ccf6995f07) (k 7 15 0x5ddaf5668611e539974f31e4645e6655e6e196a1a9e47a6e63c8e5e34d338f8a997d2f1775983b0c4fc94d5e4648e6655d4b9b8a9a6f234fe5e176cfb725aa748f8394336d338fb5c15f235d923659564e5b64e49cc1e9623f59365294e5571ae2cda30799bfc9c99e2cc45d7669b16d70c74198b54cff36b2e461962f9a37316dc992a68d3d1f35c2facb2ce7268e86662e3574be9727))) (br 148 (k 0 0 0x0) (br 139 (k 4 5 0x3249c9a64f7d2cab499331) (br 178 (k 4 5 0x2632352c4e53191c9cfb) (k 6 15 0x2fb1352ccc9b254a325a4a9b8863d0d61364891a4a92c2d0ce519ca993234c4b89635ed4b89a63532275f)))))
(br 174
(br 154 (br 152 (k 4 9 0x19489509925ad64a9286d90cb5d4b1549b379) (br 172 (k 5 9 0x11326f1726f1f3fc7fa6f27272a1e5ca18a19c8ac4de87630655092ac7) (br 72 (k 5 12 0x275615f51224e24b11446916a50afb291299cde4bb8b34aada32caf288955e56319) (k 7 15 0x1631915ec94e4195121486d5a942084a123492194b50c4ceac4a19c8a2234a12d6521ff075dc7f944b18caf24ed27649f44e4ca148a25095228652648bbb27890ca50b82cece72a6923235d3b44d27a99235cca7aaf19b082a8d2d72325ab0d3a1395ac4cc32bd562d4c99486cad49ce45197f98f6d)))) (k 5 11 0xd74ecaf5b43126cad27d155315a8c936531badc44292a648234b7449427d5aca46ba4e9da6365))
(br 178
(k 7 12 0x13747d070a7458d3196d635ca72cd7649cff27ea7ca5316598f23262a78d74c6464e6c6b5b6ca7a2e938a8ef57d5b6c22aed645d1f9cceca7939489794e4d92a58d5293f53eda98c2c5ad07a7a6f4b2762d58654d376b94f41c9aa0ec316f47a52d7b68c31424a9a3272a69b956b0cec54cc347b5d4a54cab41cd94e6633d)
(br 154
(br 104
(k 7 14 0x14a144d2468b56972a6957d2d42acca5a9f45aa451389764a8ac3b92db7905aae6c8db712a996dbe8a5654911f6f2b08c6afa651f7733917db0a7abc883aeaa1a72b0af2b52869edf6db2904f9a46b4e4cf2744aadad92251a1a659b65290fa895ad6453c42ec5395e45bc85abe86da9e87325c9d216b319)
(br 107
(br 155 (k 4 7 0x58461c653d53d4b55d2f) (br 127 (k 4 6 0xa8d3ca5b0c50961beccc25d394497f949b2b5) (br 148 (k 5 11 0x14f52ca7af24e5276f5796856a64afb6d16d5e4955aa445e5426496b59) (br 78 (k 6 15 0x45cc31194fd2f41d7944d168b98653e7c24f7d6f55932959ce92bb91b645a2e6199cb0af297d4444992b5) (k 5 9 0x36cc32328fa8648d27ab94b83a7247d4f29c9c9b269ad4cb5329e6196a30c8b34caf49d1f61)))))
(br 83 (k 6 14 0x4cc6592e55267591a49ca0f4b0bb65bfc5ad0799a967f9767d1ff3107d9ca326ca9452abc28c7f25d512951965b0c5d894ccc8b11e8fa8e2616a44accbb28d5ec9116262a38995e2bd86cf) (br 89 (k 6 9 0x23e98a6e9ec9c45c83ad51e2daafd863e4fc4c24e2ba3d29649b2af0d35aa32ff09799a96578976584aa7ab5465b2c3) (br 87 (k 0 0 0x0) (br 74 (k 3 3 0x324ac99329) (br 71 (k 6 15 0xff14a8b0a455c5c53e7244b3a8ca0e9eb0c6d9bc44a0ecea7ab50225293256a378b561db45a836149fe379947da78a5192b50a5171bcc3674449f6c23fcc38ca7a4f662cb) (k 8 15 0x30e32949925a9accf0ff30d3d50e324f51a5a9c44596a52a4e7f994acafaa88a1c4ccb263070ffacc673ae696b2868994ca19dc89c66da20f133fc44d31439fe52a2c529bd1732833d8789295194a67a4a56aa11529c82ad64518ca5247c9cc4d8e64858976692a446833292d4c9659f493a626186b33d134ec1a952649573149cb68de49cfa989d455a95428307d50e268fa0e1b5065d43d1b4ea44cff3296a1165a8fb1316a8ca4455cc45abfc4e9fe5ab0d9689))))))))
(br 148 (k 4 9 0xd730c15653a24a11c4fa112389927ddaad495) (k 7 15 0xc74dc98d4c4a90a5aa6317049eef6154d3727531cacec6396218f2725caa9893a0a74e9a499324a146491a6eb095663e954a1b29ca645bcab06676a9a476d3126c8b098fa5649f44c992a54c4ca9235beda324d993a63b55a891a8ed72be58e465ae8f2714948e4eb79539cc4c91a2ea8cc6eb7d10a649b244842b24a152863c8d374cd2b3ed075ad5f297532c33b42d6a0c7a1a6f2341d6157d5342eeb71))))))))))
(br 90
(br 146
(br 154 (k 6 13 0x1723cdc4478ca9b98e30d3ac90e4649446392a6b93ab10b92acd930d3aa5162529b4255722cc8b658bf678a522415431ac8ea1cae5a264a3483992939b33d) (br 172 (k 7 12 0x599a642d6db2a6426441b2944b29f449d171ff6d50cd34c845b2cd73edf4c28c754dfe95aee8b9629d1620a359a644ca2d962e59e68a3432cd7be887b287d8fa3c8d649acd1a29cd74eb244f863db50b2dc713e8c946842e4e46b2c5b5964f97e932fa6ca8cab30d3aa5) (br 100 (k 7 15 0x9e8fab329c9d9fe3659d9390b3feda5b4aaa292d98df4bea8a4ef1424e4b9f6fa1f48552e5bb900eb4ab6df4fa2db5d2a87d9877d4b53d6154fa289de282ba10c73e84b94e7da2eb43fc939fe7d1124ccc54559a3411acb42d165393e63a942fa552953d5b4fa9691b65) (k 5 11 0x85cf44d0e27d2163896f2d2340b2a291ecb4593e32d8e449325b672b1))))
(br 150
(br 75
(br 91 (k 0 0 0x0) (k 7 15 0x58457649164f92a68a3434468a363a64d444c9a2344d94694a2ccc764963431a24697223473350af4fd666b9263d9165d49d9175789a567fa5e50cb17d98c9491a5894a710c94f566538b36b8b32e48b35cab839970b))
(br 66
(k 5 10 0x116b89629a966d71163fb2cd11352e4ea4a4b74c94a116cb58b1c42d3522c8d59996c9)
(br 57 (br 201 (k 6 13 0x4cb4cfb30ca31f685b5c49a9cbf19e23ad323471659f64a8b7325ae5fa2c16ea322d0b2c5ae649a69f132468d99a8ff4bd0711e7f93e95c2d92b3072288be96ea3c76522e5695254ad1) (br 183 (br 91 (k 1 1 0xc3) (k 6 15 0x3ec6597e679b25c93e68a868d0c34cd3f2bd1b5f11b51246618c93651b351926398655996295a27f11a5894a710a5a24c2d26aea1864acc8b83929295a30b)) (br 219 (k 6 12 0x42cc32acfb35cbf32c69a8685a3eb30a2d11a2af1626497ec71a26590b1c56650d351c50b63a7e2c2a1ea4715e4c3345a74b) (k 8 15 0x32485acc7727c57b4485a2c2cd92659a3331b22186f27d4f3fccfab8c34753523b292c75627853a54cb344fe26b572570747c95d873e23f07166671fec6d313258992c7216585712e25f772d9225a9132d0d24a4aa2b08d9b2e263a2654958889986b335ccb648b1312a8b247914ad91b3792e2b99a90b33d230fa8ed84c4d0d2f94d2c584c7648ba28859b24b91451a474b94c8c95e4b99a9622e6522623e94aaab245f5a685949aac74469626494a295b2bc973354a697c9)))) (br 174 (k 6 10 0x17264c1cdab0b610b99ab6b430d35b58954489a3f35b08b731d5f2569ec2c85cd6ae2571d51d2342d354a60e14571234992c6864f) (br 201 (k 7 13 0x28c7da1635e7e8b26ecba92979f75711a389a66ba162d90b998ab30cd742cfe42c5f92a689fd460ab30cfe389f646a168b1924be6a48e8646a16a3129476c22ccd183a86d32793535d0b50c858ac41d4327b4c334b) (k 7 15 0x2cc89a7abcad69bb2ea4a5e7d8cb2ccd1b18fb9fa8c91956679862cca727d9268abc6195665b1c4bd07af8b28c638c74c9a89079a91d2c5234a5554d68616264c1e162868399da644c4be3a64d448ea4694d0c89a0f35162529c464a342ccd183a870b129476c22ccd18391d4a535a1b4c9e55d1f41d1320f350ab83c2ca2aab4310750c9eabb4c334b))))))
(br 158
(br 156 (k 0 0 0x0) (br 142 (br 147 (k 6 11 0xc95144ceee658a5af7896a4c3af6a5acb492e646b4d842e529527422537569555b48fbbbd5cb893f9494a4c8994a7122cccb6494b215b343) (br 183 (k 5 12 0x5d5435ad370aba8cfb31cabbba62b4c4c3ee86bfaeab5c8c46a6b1715707) (br 165 (br 176 (k 3 4 0x28aaac1d69) (k 6 15 0x5c8c7b895fbea6aaaa5268555a2d0c94b3234d9d6669250c8567742a2a6ab29a1aaadade90b34c9d5b555b4a635726a14b71265725589936549a2a6f07)) (k 6 11 0x196c7177216525c9561325ca523e993434fd8e22eb328d232acfb18ecb12b3eeeeb4a476141f6e97)))) (k 6 14 0x6b92ab1024211b43927468a3422c9b98eb329c9fb2cfa5297d194c798b24790af448f2508688c485284fa5756f49edb292763a88d1d6e211ab28425519439174a17241cdc652b9192d9)))
(br 162
(k 8 15 0x2c495174c91b23cae2948721966b9f495589937d272949926c972688b33252a344c93e93a8d262619a15c8b1286725e6525e5396c9936d1b220f794e742366e20f27daca5256432873394a56264d741c9b2a4a52ac9594a4d95253236549528b332d922e4bea6eb2e85492c2958b93651b592e632e565f977b08d38396e992c2a488dac8145991e0759653b273a192acb4283df5915879a5852b3448d0cb2e8ea3451b490a4284ea6894a46b64084ba468eab91ae468ea68ca4659934fda15998ec93e84ad3facb42b910753c7329524699862b92624d3f15d8e34d0b67a6434d72598b968a344b9ae59b252a50c5ad97273fc7fa7e29e67d0d615ae4ed31494a64e9ba5e2df42fb17e94c4eab1d)
(br 142
(br 74
(br 100 (k 5 8 0x22477226459a7614bd071293fcc744926b32266b8d344c89439feb792ea7) (br 70 (k 3 4 0x935c966d3) (br 76 (k 5 7 0x7f2dd0b20e6b2165bb1c51a4e85b3c1dd722e4d61ccfe2e59ed3) (br 148 (k 4 9 0xa5a4e50aea5d6bab4aca41eaa39) (br 164 (k 0 0 0x0) (k 6 15 0x14f14d2b09369869b3ab290a390753528491216075a69a8c467a2ece966b23447741f424d4310e442b9))))))
(br 62
(br 100 (k 5 7 0x4b94e97a2c22ec27fa52cb1262352e42d27236527faccc7) (br 70 (k 4 8 0xff5983d155a2892e47907f3cb4cd9) (br 82 (k 4 9 0x1a2591e4d918f0b4d47f2dc71) (br 40 (k 3 5 0x14e3a964790ead9) (k 6 15 0x1426b94e0d13f8a6ab25cb335ca72cd654918e68ae4488e23c96e6b9a329172d902e3274d50b59b1cd1448a1344ff6c972344b9108891c65275)))))
(br 170 (k 8 15 0xd741c29e67c9e8698a7e52cc755c686969fc9e5e4fdfe4d60ecb0cb35e4e9fa6e7f8a4ad264d2e0ed31962d6b4d2d7b25264ad2cb0f6a3938cb31cd95591731d6153d8649d61698b334dff331a2649ae6798e34507698d761868d8468bfc68ae44c94ac765c8c6989ba9f574d494c1c9ba6b614585f2bcbf598d34f9612fcb763c4c53d1752d2752537346ae9492725c850d193aa34b9783466f2757ccc992b4d454b4bec227caca52a4abad131e86fb) (br 182 (br 99 (k 6 13 0x1491295456595a662de629aa7f575d457d3f6d4b3246cb958fb2ac94b2e9e574a568d0c2ccd132e8652696baaca9ad8449cff6595661a572f) (k 8 15 0x65afcd714e659564ea24225fe9493aa10e2448b96c9ae57d3f3fda62527f87a42a2592b320e0f6c25996f585354e87532a997f9565c9647fa52b08c92fcd935d663fc94a2d3f6593fba8cb33cd9979614ae8663055a5343526e6cb9a634e5630e0e5f8bf41c97a669fa6a93bfc93a7442ca4ab459b449cff4bd076b9f65397e508cb34c510ff69a6469a34c9599dc44e9e958d73252934cab53d2ba197eb587fb5ca72fc6bae6c225caf4fe0e9f13a14a57a5693a5eab3fdb215647d64f22c27f9d512226922be678da4e91a52d65721d4d2a349dd9652d1)) (br 230 (k 5 8 0x545312c3492a2b0993350b9a8a624dd43aca92b4993a5) (br 206 (k 7 14 0x3fcc713b488f2b926e2fec2584d97f8772cc89584bf638c75ca643fcc7525614c9445ca34449fe6394e65b2450c7fd86b210b42527125c5a14c4a8e25692d361524ea56549364a249d432aea1d450716761524b74c8b3172d1468ff31d921d03ca64892145a3fcb9368b94687fac28b2acb90c927b42b31612dd3264b1c3a05) (br 100 (k 4 5 0x224939a6b32964ba9ccb) (k 7 15 0x564acac3295c8b2a4a446d2525c98e79059ac842439729d0b2bb98eb08a1a574925307586ba31d5dd29614bc5621637964891546d1e90bb796155c2b50cb0b4d0ba587f19683c2cb74ba644898e4e8b332cbf28532510f21e4e2a5))))))))
(br 174 (k 7 13 0x2e5754e41c91ab69b251107234838e573792c24c5b37111abe832afab09f43eada4aa349d449b3890b32bc9f5c8fa50d2a4ed64328da4e8893e844db4951f51b29044a2cc74c5964a9ae5fac450d6141d665389d1f5ae20eb329d5ec9) (br 182 (br 54 (k 5 8 0x34cab09d659ae5f9428b2e422db269885469534a592b3) (br 70 (k 5 11 0x5584bae4891e59644c9f69946d13246597e8b0f294913449275c95e61929225a623c574a592b3) (br 46 (k 3 4 0x1729d4a4b1) (k 6 15 0x328a2b894238b6559244292e489031d13895e4b93a8a27d1124eca4295966b9666393ec90e2324c735cfab1)))) (k 7 14 0x658ee83b245d244b114a2e4a5b89124e4fa4c5614e4a536712276521c822d964a9ae7d588a5226bba62839f592625290e44aac4ba294b114a7d36df459916688b929458a4531aa864acc8b2e4d13e8b32fcd14a8a51c49117248e753a8d))))))))
(br 142
(br 74
(br 78 (k 8 15 0xf443cb42dc6b88e87548ab29092a4843b5e5a12652639a389172a11a69aaaa256594a4b9509a35913b4a43f5b93e4a517518a58b24114b16482a926a3ecb24526a369072c884b0a969a8544b9768925a5d9254e10e3e9dd3d0932b063070d683a5659508875fb249483fa4ec314e4f976870d325d0b1ec8b5398e5d9f4fb14683b5cbf64944b8b12296c4926525081eca42fe5a4928552625492c9894a4a275) (k 7 11 0x1febb27cbf29c91a5e7da86264a9478bb44d0b3ed7222cbb42cfb7fb5c398a3479173ed5926572cf22695946859f65097ec701ea4e5d1b4751c88d5547dac9911cd7d4b5323432d555491c49962552d1))
(br 70
(br 82 (k 7 14 0x22d895a41d0d44d1f420c8f3fc823eb243911e228faa904bb2cd94f820b2c7d5489acccbb6dae483a8a1f4a23fd921cc8f3fc721f4d236c9f1b4695ca8415edb7d8cf3789ecc62ebf24ea5b52c4917d2a6a5855927fa9a288f1dc7d1a5b236472086a5a6a1eccc2686d34c9c9712e415c95550c8f1f47d91e3e9a4b0b52c48e552d1) (k 7 15 0xd128435a863b91e50934508d469a867da275504ca44c326882688d91a8c39e8b49926cd445997c492dc37a86aa551a66c9a29e845da6b92fcd90ff48c6f4c8626c8a254b4471286aa750997f9724388b9f6b96d8b96c992851b236489173992a468d64c9aa94341cb3166c322cd1b68c92e67b35))
(br 66
(br 82 (k 6 12 0x3fcbf23ccb29c968f2b91b23c972a11c45097237879324b92a5f6614a8d54a18b9165391436d72c49521f645964a164ec454a2e659722e542539f4638da2dd166e47d6255299) (br 100 (k 4 7 0x7f8db24cbb43afc5494226639a2c935b92ed7) (br 76 (k 5 11 0x1ae6cc9c7f16d93927a88aa3f96e564b71fdae6c95355185c4a532d) (br 58 (k 4 8 0x17e5994e639a52925a548b250ae4d9) (k 7 15 0x36cfa53ca7b69a43ed175c94e21d966be14136522eb6d2c2a69f4d395053e14d2451122c8939955d6a25bda45b9b729364d203d3e9a6b232cdb35cd922d54b8b0a1a6ab911525ca522fcb929c5f9125c9f6d734cb4aca8449c4794e388c736cfb69348539a5b20e23ea5a639a65251)))))
(br 82
(br 84 (k 7 15 0x2dcbb3e8e23ba745d8ee38bfc5b53d13555d889d4b464934694c8da4184f17cff2ecfa38b2c3ecda1a53a4c8aa18e9d1b4b212ea3b2cc72dc7f3e8e28f13a229322a8f22c83a268e2bf117aa86d1d4aaaca7db4b521a5656e4f21f65ab913d54712d486d1f585a49a913ab0a8b499683d07a96d26aad1) (br 56 (k 6 14 0x5f6893e679b6beace5b8cb35cdb344d3550d2a14b433d3e2fca16d855a9b2d68d246d93e539ae79) (br 91 (k 5 8 0x10b2ac4797e5383d555a2731165f9a32703a8f52d688db50a5cbb) (k 8 15 0x18ec9364d10aa6c861956a12e4264aacb638da192fb1f6cb2ed3e2b2a4a56cb324fb1e4d745965514d915f565654c8720a8d25c9b248d43366935568c9cd88fa4c9171b6fb41d422851e1768b22e7db6c9f6b8c71b4bb22e7db6d7e27d4e364694d44cd325c9b3555f436499526267dcb5a27f1727f91e324b93653a28495b2c45e9693afd8e1736d1353d3685d92f1722efb6d8a7a0e8f256b5a0ea117664a0e67a9d1622d6f144545b2d4a8ea4cb5a30b))))
(br 154 (k 7 13 0x14e37986284fac91436cada7058534355ac8618fac2c5caeadac2ced92450c9229b2510acb32452a6aa968a25d4f44b4368fac9c4859dcb426c972326b2b88a2351422ae4598668d55855b4aad45b2172d9ccb12069164110554296e255275) (br 58 (br 162 (k 5 11 0x2e599364a58e2a88b954cb53d14f45d511c5b29e9729487d34a8457585555b2cca5251) (br 194 (k 5 8 0x1c4a15a44cda63895252cd34bcab30c54bee4f55) (br 202 (k 6 10 0x5f5915a4968514a5436d16db48a3611b25f532350b90c542c88a33d2eeb08a72852e1b34357c7d92eb71c6de50d07586ba2e4d1164348b2a1548fb35cbf2864f55) (br 218 (k 5 13 0x348d94c952534bf0d307345b926599a4d55912ead0a92c4cb46a4d2aa8b22fdb2a4b12a12aa51) (k 7 15 0x83ea56d584fa208e32d6445492e93da41f4d2389b218a844b5b2511b24c8d41a693952b925254a84a7a786dd0cab3ed6b5345c94e4a543732524cd84ee3ecc73645bb6d7e25f7d323696e4d9144994a60e2e4592a454973292645168d54508a22e5b1666aa689333d))))) (k 7 13 0x14950b22694b45126420e5fa852d3493235c8f164a14acbf64aa450afa28992aad444a55927a69508bf2844c8d4285526d98e7d6484996e50ca55910e1146f27c7b8b8b7539f66903d9c4d2510d1939a649cd31e96e20f495485f12567544a2991524496e32d4230cfb28d4e2a4db5fb26aa55)))))))
(br 166
(br 165 (k 6 14 0x648f25cdb63e8d5ed5122f430d2714d45cabe38a86fb26227d7b5bd615b5ad686b2d49b2b4c2d2b) (br 93 (k 5 8 0x1431ae4cd968b03eb64d75c9fe9517e538ff65873679b29f0ee41af6ab90b45dae1ac3f4c57edb) (br 183 (k 5 8 0x15e63c2d2f3fd1722ec313a32cc73988d2dc7a11a5ba2d1731d0afb) (br 66 (k 5 7 0x27cc717236cd122e66464c93667e2624d2758f93) (br 39 (k 4 7 0x42d2b03d55c9dc9b1caf2573f) (br 30 (k 4 8 0x1fe6d9a29722c4696f333273f16ec7) (br 21 (k 4 7 0x2693b931fe7dccd7b2bc7da2f3f) (k 6 15 0x42c7fccc8b4fc1b24da28aac71ae197191a4993668ac691931d333253a9e8712de5a254c71c4b73e8d14688d11663a752de4a5c3fc64cb58d1b2257193649963a7f452688596e38d14fa19))))))))
(br 172 (br 78 (k 5 11 0x1355dc659769ac9d2b41c9da72469723293264a326cc2c32cc393a568391723248a1cab859b37d) (k 7 15 0x12724e95d0c0ec2cb72ea64d07a28db191c4cb1565caea3b8fb23ccb63885a6b531b6ab1196d9a2b936db4688852ecdb5c8db558d13684f956cb2fc9536cd1464938fa2ed2736ae46597e4a9e43e8f2c91966d9a2550f6fa8d)) (br 154 (k 7 15 0xb9364d09631917d6b9926399631ccb3271a7d09d9ffb95c442884415c8d22e4f28c9922e51933cd1326fa8d05c4636d6496d08dbece4d25f6f25f48d11a695ca326c8bfcec6c9925ca336dde93b325792e4d9c6a7429f0b49d928c9b33d) (k 8 14 0x5a48d0ffb6aa232c8f254a14688d2a8c74f64e24f755144598e4ee162ec9931c758c86d89a4fb5ca73fa74238a11e4e6659f46b996a1a332d13e6d916418fa4792a0d28cd15428dbeb2483a32388851dc42b1d8d093e650b4c9726c85eea6a7ced518ca726db6868677194e4c91319c85d9864b9a2395c57264e341c96264df51a25685e4c852bc98a9ebb4fcc72176f276a7d2e5a51cc18fbb986d4b586a9cee7b65))))))))
  · exact (br 153
(br 156
(br 130 (br 94 (k 4 6 0x1134642de2692a32a715eb3) (k 6 15 0x45d254652b3748d5353d119c29ba46a7aa693de09b418a69a87173ed254657231e9e9d98631d6f2bc1f75963a774f29f2b898c77fd74a2a7625e50a746d28add236269295d5361618f134bdff35)) (br 146 (k 5 9 0x95a9428cdb85a46acaf42f6168fb55951ae8fa5691a3335) (br 110 (k 6 13 0x2268b846c4d2334846c4c246268fa46a34bd7b3513554d5d4ad074f52345d7b5908d89a5691a2e62a645ea2f4d2ea5a857dfeab535179a98b11) (br 158 (k 3 5 0x45c34e2f1346511) (br 94 (k 6 11 0x1551ae11ea1d655a1aa7fa5685db55d5a87fa9e2355f130b389c2d2f48efa35cb3189acb4523aa84795f134be3335) (k 7 15 0x1a31152489a462237d464a14e8626fb132bd3b56913444caa5f7db69592fa69ae857b125cab45ca34a2abf5d25e91df489a5685db4568894eb5aaec4446a956b350b547d2f3fd234666b5505c9af1f42d234457d9aad2aad34be89dabf6d1133fd5f446da9d9a91f45d2b16ad6b12bea4735ae85f5b73b5655308d89cd52f48d19aa8a12344ac6d46c7d2326e95c5e9ad5))))))
(br 93
(br 94
(k 5 8 0x1aea9ac2731059b99456aac4c63e85a3a82bfc579fe7d922d5)
(br 89 (k 5 15 0x8ba5e8f98a4c8fad541457374ad0996aabc9113e10e9327daa3552a2142ea7a96a54c582ae4d7) (br 109 (k 6 14 0x2aca35c8c55088756c7c2951d2e4c38fa467711f4450b98a0a8c8af9aa7a96a4a3548d8e91d4955a1aa88a0a858ab8ebfd8abf) (br 139 (br 106 (k 3 4 0xbf2e49ecc45c9071d) (br 142 (k 3 5 0xab2e5371b45faae9f) (k 6 15 0x4d5114be9ab91949a8216699752a52a7a27d674f51ab92be8a4653d9d91f2bd87052b4514ab27d5e619aedd))) (br 79 (br 110 (k 0 0 0x0) (k 7 15 0xd51aa2fd4b628b98286d4b463850da9ee643165a5925a929aabea7a9523a85a47712464ad0b8ed9c314a14690a4a88d6ad7482a762571147d237fd4c284b94763e8591d2944691296a56abc15ff3525b49)) (k 6 10 0x14a5c9ab1f42c82bfc8e9057f9862174d1ff052652a3fc49a0a952c8ff24b07318d554c83bfcb9369312e507474ef2b))))))
(br 75
(br 139 (k 7 13 0xb328cdb34c52a9a4d519829aa5667ab90d34e8ea2e51a1c48d5a88d5288f1c55f23464a23196e97ac325eb3891ad92f8fa0f3b069d14b958557af8afcf94922335b7846c14ad314dd2f65e4163f1327a6ecc447a3e538db18e5e91f5f17aaf15e9f14f3f2b264a6b1fa1839a3c5cabcb9d7d3f16695a7eae2bf2b2baafd0cb7d6c69c7e9a2e268d0cbd27aadcd49ac64519b68d3165f1d) (br 131 (k 5 12 0xd72b2919253753d4c6a67f9aabd1bb494fc4b52582ab252e22d11664958669a272b) (br 133 (k 7 11 0xbd31c31cbd8292a2b45f6dcac25656a1a0c98a764ad237f95e5cbec21c915cd2b8e85f57c9f23d723548f2e55eb31b66395f3fd4fa192b54559526ae167352e54537559b0c4c1fe57af49f458bd2e5a649966d7) (br 137 (br 176 (k 6 15 0x5e90a60595565454a8856491a4e95a529723248d2e4a52dd6b350a5514b99a85ccd4c99d8dd2f65f2d26b3d) (k 8 14 0x15e8f9fed12cc559f6c7166c98f65796edb1fe63a7b2b18e6da8aaf863d3d470896dd7d1e2f4b336d5e2f4c718adb1595166ad17f8772f4b331e3ea4d0c4169e57a3e7f95d59d494f6b2afa8e5750518f2d4f6238923e2f4dbafab22f4d18294f5bd5f7f8fba38c51b659a7ab7464d388dd463949b7972af95e345497fd5c2beb8cb5455653d688c52f5b656c598c72cd56285b79314fc9b6296f24aaa7a96a8b6f0c72cd566de066a16eaaa329e98ebd316932f)) (k 8 15 0x4bd676716697e5c7716661a0c9795f5b53ca58e6d70b94c4d752d66459562f42760a5a9928e9c43b97a45a3459946b7618479aa3ea6b1d12a63ae48297ac335da71f23a5c94a28688c154b5595f4656150cb761cac3448d2dc8298a5e9aab0b4e3e6b94e31c4d63e6bb4e220f2ab047c45570520aa59871f2565628635ab71d4152d15a6a94350cadb614645c7cc329e46ff096a8a6bc454962a4692911318e21b6688d146c46862f4af35e32fb)))))
(br 66
(br 105
(br 165 (k 6 10 0x57cff13e7f889a3c899ff575ad070fe7ca793e7f91f13f4f3fc83edc0e41c7fd5d178711e3fd563454e3fd176f2265c9fec7) (br 183 (k 5 7 0x8290f1d14e3790747ae483a3ed7286538a747c4c2f5565b93e6ba0eff) (br 219 (k 6 10 0x5f49445d2323d0f1d4c491ab65863f3b23a9eb5c4d55f479318fc4c44d0b445239aa621b71f35d138ea0aff) (br 228 (k 5 11 0x47c8f21eb29da9eb90d52e5b643a0a9ec7457d1e1fa9e4c63f1311e5cb5c9a8ad8ea62ff) (br 237 (k 6 15 0x1b68baac47acc7f90e9f17243a267f91f4ad0b48d17a69133fd4dc489f3fed61bc68a3c9f35cff88853c7d2b48e4a83e7c14e5f5b57758c8753d1d5c8a75ae76989ae7fcfc21e3a9894f899fec7) (k 7 14 0x3569ab695a9eae44edb69ea0a45d2357c8f43c7431cbd255354793da78b98fc4c5e98a8eb5c88a469888f3153f35e3a82bfcafa9e2ac957f8ff4f8255728ea266bc7c8bd7c9f3ff3e57c9f3feae20b1d26e8fa5683ae49db5cff9f91d2e51316e89bfd8f5d))))))
(br 99
(k 7 15 0x20a56a1d6629ed98e65b8671f6da4621c738590b2f4fb1d097aac932dcbd398b32ac9d2b4bd438ad2f4fb1322285a468996e14cbf1dd56499f6ff13e5b9567d86d2b4fb4792668a944396e49a4631626418c5599f6b9)
(br 51
(br 69 (k 5 11 0xd14ad7e2ccd22f91f130bf284ad21d565bbfc7d294d7) (br 73 (k 0 0 0x0) (k 6 15 0x8e96e5cafc10e9f2649d48e3a838955c9aeb30c9265665bc4c17c6f27d665ba9e7fc2c35a0c2cd7e6bbec5c91f4bd668b8774f97aab)))
(br 45
(k 7 14 0xfb4648d1238c91a85dac8f4bd070d741d66b72a69b9fe41d2f6c7aa5ac8d42cb741eba5779227c6f1f65bafc6dbfc6d9f71f4bf6e1726bacd1324cab42cfbc08dc59a26419267da162cd17559253754d475b124a8eda45cac2a99ff81e48db3ed0b23e8baaf6e44c9342cfb2ac3e1b67118c47a0ec52350ba5e1c48d0745d668589f2ddb62cdf76f09f6b94e5b88f21ca5559668b)
(br 33
(br 171 (k 4 9 0x8e9ae5caccff48c59c2cfb13edb) (k 8 15 0x4ec5ccacdb1ae5ba9e7fc2c7b24c5ba5eab3ec8390e3ec4b21dfe528fa2ccfb6ba2c54d663d926559f654d3726aff4593b5853754cffbd911585254bd07ccf24478a72ac9f3fed62ad0b48cff5b91348e5e83edc2ad1e44d1fb5a5e83d2c2ca6a375a25e892b45352f77ad88ff35ea211c7b41d2f3691942c46abe85dac7b1727fadd07ae82acff5b8a63da0f5de49254d4b8a6a689e4a9a568bae29a9a34523e7fa5f690733fd6e47ca63da8683d776e36c7b29c832acfb23eb30bf2ddb67d95659a2f02370b935d66499f61564fdad2f2ddb614e5bbfc871f4a520e47b5d1622652a3ad50e66523cab2e489973610db9aa3a98bff9229497a1c7d35c2dc8fafa0e2ae3e36dfe2ce5e73db897accfb24c5bb6c479ae5ba0e8b0f8fb2266b972b32ac59b6e9787))
(br 27 (br 57 (br 183 (k 4 8 0x5f93e9da16b32ac5590b4f96edb1b6a19a2fb) (k 7 15 0x4f96edb48cfb42cb31ae3edfe42cc5467aa29cb327cda3fc79d88db4ad17254d129a8ecd68b9f0c55992655a1617cfb298f627d53226db5ba5e838919feb714c7db5e8fd0c8bcbd07c3e0444db67d89f59d5c7d91748d073ed7e45c6da7c8b9f6bfaf8ab36dfe0f6db3ee3e3ee5fb717e3793e7f8db3ee3e2350b08e46a16531ec6ba2649956859feb741f3e1f6bf17e5bd7c9f3feaf5d)) (k 4 10 0x5f9565396eff0b343c4c5397c7d166d7156a5)) (br 21 (k 8 15 0x9f4ac1c6d66b16e4c94a4fb6c5996e7fc2c933ec5ba5eab16e919b6539f65588735d668b1b6859264bd567d91321ca535c9abfd1636cfb2acb3bd9611732541d2f27a8eaaa92def33c929a24cab5351eb088f928a651c4fd7cffb58ab2cc935ba5e83edc47b7623e4ab097344d1fb5a0e97d2c5f91d0e65fb5cb95985face262f448a625cacd5345d56037a84ab39afc23ce69f2dcb36d8db2ccd150df76f10e2ad4a7f9af3f) (br 57 (br 183 (k 7 14 0x1198bad248e7a1aceea98875cacc5e9fe8593ea9a2eab1664c94a5583bbfd3e5bb6c6d9a2fb1532e566559f66d9b41ac7b2ad0b599f6264a52acb76d8f46d9729894a6ba2e839fe2fca7898b33fe16419f655) (br 171 (k 5 10 0x23d2f89a0eb348cff1670b17e4f85f8d689a6f1d445fedb14efb) (k 8 15 0x59254d14d455af45b8fb5f94e27d5635cb95984c36d6e628e22fca72cc8f97e4faac27c90b76da46599f6858bd27d57b717e5994e55d2c599566d1665511ea1a0e979256254d5849aa176b41d2f2169ad173e25eab23e97acc599263ed4e6b97e559192350bb58a9a4685acc932ac52a1689b6d6e48e5e83e7f022c28f6ec7fdad4341d2f26a9ef244698aa1a169aec462a8685a6b455a48591a5f91e1671f3fd6e1b68593f5f2acbf3fed6a19a148e5e83e076e11ec52356b1b64fa46859feb741eba1f))) (k 5 9 0x12317e8fc4c21d7e5396eff0abbfd7e539665f16e6d9f45396ea5047afcbd2de167d966d7)))))))))
(br 57
(br 183
(br 109 (k 7 13 0x4d4b742ca5052cd52d8fa264d6228c97b2267fd5d6b4452f8eb141425cc7d1747850abcab898509564ec4c8f93a8ea2257bfd235f93d7d90b3ec8fc4caf59b5416eafadb1f42d3d45e9ab588d18d19314b7889134d517abc14155192dd0b599f6bd) (br 125 (k 4 7 0xc5aeb1d5352485a3e91a32d1232b3) (br 97 (k 5 14 0x395c44547469154479a9675b5434696f1f48d0711f35e6b17) (k 7 15 0x59cbd45c7731c4c6d69da964d46b26b6b4ec9dc64c589855e6b3b52d5f8ba0eb30abcee26838b32362e8317b53cf64c51d465179da97232cea7a268389910e5e9924ca3d5f2dc68a32b0a7c8e9ae6f59c2c6ba0e5b98e22e85c750718aaf216d759862a16b389a2c8f8c72f48f97eb315f178989f2ce16ab))))
(br 165
(k 8 15 0x3fd13156415b14eabecc92596a8a711862fdb64be6aafa34a6956b0a5e83b14599570b24a82a3a6a94f3fd2f9aabe27d2f47e864bd0750cc630cbf28cdb3ed1348d1a2268f5ad434bd07628b385e1c55855af4d52847d254e212a5297a6eb0b133fd239a8fb41d234688b9b75f51d3741c4f9b74f3fe162acfb2cd8aaf0b336d8a8b917af88bd7c9f3fe862771754cff9a8af45cfb28cdb2beb385d5c3fd239a8bd3891f2cc8fbec55c4d23628ff4de16c7)
(br 174
(br 99
(k 5 12 0xc9244992846d2547d4951d171255893a8d282932c504c9671d1b47d6296e85b54bd)
(br 87
(k 5 11 0x1b65ea34236264748d8ba4a91cd46aa9e378b29a9feb0c2c5ec644f9b6b70fb4a966a49a2c5)
(br 171 (k 5 7 0x12b36c859b69f18a5ba3235e6abf3466ea6b5f1b6ff) (br 51 (k 6 14 0x11a6a96a62ae45e95626e5e9ab1f51db636e568ba171d26e44543af91e50d618fa9f1335cc304392245afcbd55946618ab2f50b28db6ff) (br 207 (br 3 (k 6 11 0x13557e9ab0a344742c2acf6236d6c513e59add071865f93e28db65589f36d6e858bd8c88fa474d4956141d8a1f) (br 15 (br 98 (k 4 7 0x23e85a474d1f72524a8cd8507) (br 140 (k 3 4 0x1bb1158507) (k 6 15 0x14d5850706ab6cbd35e3ea3a468393e7fadd5f2eed091fa6a4614db9aaa6bc7d5f27d233fd6f353ec6ba26af9ff0b))) (k 5 11 0x37488ac24d589a6abe3da345191c6bc2c7fabe47cff298f6c50db8fa26859feb729f07))) (k 5 8 0xb727630e5627ca36da6e7dc7c8fa6eafafc91a1683a3e9ba8eff))))))
(br 219
(br 192 (k 7 15 0x42cd745ca741cfb1115862683a467da62274b55c9aebf20e7d8aba6f1345d073ed7fbf2aea19355dcdd55d43586264f9137d89f85d7c55505515694f56189a467da0f2f2da50d6d9aa0a928a2a770535531494d7a69252a311535432872b8e86bd354341dbb1f18695a8697aae44d2f55e0a98a0e287355a55920a6ed353126b4588a16918db2873529aa1cae3aff) (br 99 (k 6 14 0x3454a3aa0a6ac756d25e7d25edd1458e9253e9bad8f545563ab6a9a3e8dd476a3bd2f47fa5e5f97a3fd565993e5c919476d26d23a5e92f3fed23d) (k 8 15 0x1af20eff1f683cbcafa871f11727c89bed0baf92b48dfe13e5f946db17e89946fb35c89a226bace3e36d1741e5e6712b30e6a8c8d18ea4a5253545d2b1e92b42cfb30caa4c5255a8a9a6b5f51d074dd172daa9c7d2fa28dd49505257624dd1f57e5b9f1f63eca30be3e1aed11dd614f91d1aaaaa92b0a0f1335d7e2172b36c85d4ca1cd5fe45d07978dc44d5f3ecd75f93e126519f6bf1b69fcf8dd45d35979ff57)))
(br 228
(br 192 (br 90 (k 5 12 0x8ecd48fdb5695849aaa7554151126a5ba873d4953126aaaa6349) (br 186 (k 5 15 0x26a98a924cb756d1f4a5355554f5054948294b1d15f899f692a468b92541616bd) (k 8 14 0x14f4bd1f262ff47497a9e7fd5c42c71234c5d7a5ea79feaf11fa9a56a4a2e6717e2f4a1a789ecdd4717b4f4bcff5794f474ff17b2f47c3f7b26aa492a5eb1ca99aa7fa3a4747d314d5374bd338dd53c8ebfd2fab86297f372e4d5256ff578dd354bd26e5c9aa7fabc7fa5e8f87ef64f4c514a68a6b1d3747d2f58e26a46b5505374952f4c523a4a8fb25ea954a6a4a41525b5a5e8394d4948ecbd6b42d0750f0e42c6288e8594c7b4bd0750c6e54cb93feae18b3723aff17e83b54b9578d5294bd125a68fa6eb1482a267fc2d8e6d))) (k 7 15 0x475054948ea4b690bd5b4dd9aa9288a629289ad65315c63bbd2f2b8925476aa98a92414dd476d24d5315277a6d1595563aa484a8cf139a9694460a4d64ab5232b0a62a4ec42f4dd9aa928caaa98a4a8e8aab74d51f5252329ac74bd3386ecd55526a8caab0549485c746e4754955519315054948ecd4dd5855e1bb3555549465311f52520a6ac74bd63dd4b09b62acff9a96144e5642d1947ea64d6932d))
(br 237
(br 192
(br 99 (br 162 (k 3 6 0x68c756d4f47d29add) (br 186 (k 5 15 0x226a4a3298b756d2955526aaaa33053547d4f525474bd) (k 5 9 0xd123d4b1d14b3d24a8e9f44f51d55543deb74bd0d52f4a59aa321f4dd629133fe166d))) (br 171 (k 5 8 0x13754c61bfc7dabea7a5e7fa74d18ff9a8ff6edd459a164adf64953d4d5b650d866d) (br 87 (k 5 9 0x41d2342c9317edb1f66dcdc689b65eaac4698a82ae44f9b6ff) (br 27 (br 207 (k 6 13 0xaaa7b756256b4952f22f0711d565314f6222dd0ba6a4a97a0fd51f65f8be37a9eafa5e7f8f441cff42eee3796d8f92f5366a6ed14af9fe858b32fca644cf697a0e6d) (k 7 15 0x1aa8d1ab1d4f47d37423affbbb4e27cbfafa8ea7a5e475494f525b4a7446a3a9e8fa6e8a9a2e9ac44d550d2541d2f306c587d3bd525ea3a9e47525b4ef44953ab6a7a1d4a58e8fa34535525176e94f4bd7a3747d3cdd42fdb64a97a8b9663d)) (k 7 14 0xfb42c9e8f642d4636d6f116249a91f6adac35d2b8fa468bd349aa572529a91cbd0713552566a98ab30cb344cbf4f6564acee4be2e3ec93172b34f895922b335c934a888a334555452cd4a6c15251664ad7f1d4f5b62ccdd35d7a67)))))
(br 171 (k 5 7 0x4c525292b526e7fcb44dcff2c949bb9ba3fe6b51) (br 99 (k 6 15 0x8ca62aab74a69752514a62c74baa3a929f4bd23ab69556e8dd3e97bbd23a3e97a3d11d9aa8685a326d2aa92a62a4ec48e97a474bd1e91d464db691aa2650511ea58eada474fa5356b4bdbb45) (k 7 15 0x2347d13e59b751d2f4a6a4a97a0fd512f2f8b75f93e7fa743d6c4a395fa6a4a83a5f2d544a888e92b12eaabe9a8ab2cd8a8ca16495353151942f6215659b151942eea6d1a244e564a97a8b855afc8f23e6b3ec8fa2f2b44db625685c742de3e9791eb92bea1c4d666b8db6199c559fe292d54dcff218a6a92d53fc5a31525354b23552d2e4ff9a9baaf))))
(br 192
(br 99
(k 7 15 0x628d152c746aa3a52cf492a3a7d27a8eaaab08952ab74bd11942d4a3ea3a6a8ff4c5131f58a5acaad0dba5e9b43766a4a94aaa94d37519829aa3ea4a4967a355052963a5e89ab75052953d3547d4951d3cdd44d58a315052963ab6a7a474fa23b4d585bb45)
(br 171
(k 7 14 0x4dcd52e46a9664a9babf27c44db64fa574f2a6a4a6a8bcbc8ebfc6d8fb5f9254d6be4ae9e525174d65e7fa744153a9e9055ea3a3edba23b2b3ecb0a930b27a79ccdd495a16495f6b51533fdba9a93db0913474ff4e8bf53c8bcbcffde8b33ed0b5aa2c4ec938ba467fa2644db648d257da166d)
(br 87
(k 7 13 0x85a8e8ba0faf1565ccbc959b74f1b6ff0c5555259b89f36dfe27cbd6a8c55c9546e85341d439b8a1cd5fe29cc56a9726d08cb74c59b91e2f5aa7fac25cdd492855c4cc34952342e6a2e561958a1cf5058ba92b516a4c94a27cdb46862ddd613e8fb41dbb45)
(br 51 (k 7 13 0xab5f9872b0b21bb1f51d2f9aaa63554d314dda4acc95a5444d0b48e6a8c90782895d0d4d8ea4a9eb4457d668593e4990b5ed466b9871713a4aca59a88fa168bd360a92868a747d18a8d414d52963a9eb6c599aebd) (br 27 (br 207 (k 7 15 0x37555414a5494d54f47d47485af43551a294d58ea7a3e94d41dbb4523a9e9076e92f3e94d5852f4697bd513e42d4668523b5a5e838b336c9f5b8ff13e7b05c3f1b6b74bd0716e0ba5e83e1d169d0b78f8de2dd7eafa5e7f8f47fabe858b31c44742ca627cf697a0e6d) (k 7 13 0x1aa8d4f468c74a6a0edd1f442ed6a18bd97a0e5ba743fd6e2f65e83a2c8e8fa41dba1feb750c8bcbd074ef54838db2cd6ea1a17bd1b6c5ad644d17559437d86f3fe161feb75ad1f4bd0745dd468895958b728db68b92f5e91f598aca9a92a63b91aa929bb516147fc77aa3d2d630e5ea1a0e6d)) (br 195 (k 7 15 0x315172168b9aa8d4f47d49468c74a6ac283b7461946559f659a16b50639a98aa196e85ef42ace23fcc65b95f3fe166288c9c4b718d0b31517752569d93e2ddb67da16599546aa0e47aa65ad2f41dfe4f5726d22e959fe9191f899261feb755861cecab519437d883a7c5f3fd5f8592b18d5f42c85addb61f) (br 131 (k 2 2 0x45d2b) (br 151 (k 3 4 0x4754d3ed23) (br 91 (k 4 15 0x5566a68a92a99af1f59d472f55f27d2342cff) (k 6 9 0x1fea721c59a7cbf186899f635e168f151b9abe9aa3223eb391a176b2d66d8e22396b585258c8db46a16a3))))))))))
(br 99
(br 162 (k 5 10 0x10b45d25354b897268932828b923cd152c756d24a8e9f4a6ad6b0a5edd) (k 7 15 0x26b1d3754d2f44d5ba2694aaaa0a6a8fa9287d3563a475055edd4555316e9aa26a4a354a53163a374fa5e8bdd891d5b47d2f733bd1aa829ba3563a5e90b315194d7aa374bd47431a868ca1787de931474b9d8935355054947d474bdcc905374bd476d26d23a6ea9a5e8dd2f51d534da4947d2f51d537622f4b8c777a3d))
(br 171 (k 7 15 0x125474aaa9242e6b9915553746bb9ba3fe6a6d13597a9e7f8a6e8d774d4dd368f46ba268e9fe585491888ee8d773753536954a4a624ae3aaaad4b0a6e24ca33ed7e2fcbe5847dafd1e42d3e15e1f8be4793e6dcf935a79494d65e7fef48ea6a555255853552732474dd5554d1baa6c15352929a8c47a535254d498a92312a91d415773753536ec4aaa625351dd196a53cffbb9bab0da4b0a6ea99ff2d) (br 87 (k 6 13 0x5c5671fe83a8eb3a9f2b1ab17524959b68ba924318a929aa5344d4768a592ea9688d5c9fe42d1753446c768b3522692a4683a328bd8451a0e61966919f6dd) (br 207 (k 8 15 0xc523b191ff0b2a6b09729b93557dff2d2168c98a5b51942d5f96f548e96e85a325b497dc48748e5a9d25e7f8f44ad496291a8ca166d12b47d239a92562a16526324dd4753d5f9699c5666ab691a2cc9f5b92f8ca164d50b23b1926ea3a9f2d33ef45c55f59eaab694f536c2a4ec4525615666a45ebe2fe323fe1623ec2b6d53216accd54923ea7cac8fc5cce36d1727c951bab326a8f995b09076ea2c2e868db57d468fa6ea3a414dd968c40f451116ea3a2dd7a1aebf27cff4e9115352541d2f9691d49497cd4714650b3689ad4d49226db4ad1723a525ba5e895cd5a347d61292dd4e9613765a2acc35aa2ccf51) (br 27 (br 195 (k 5 10 0x14353c9f6fdaf41c8b9f683afc5ea2f2f18a30f664bebea1c7c44cfb6d94795aa6ff) (br 30 (k 4 5 0x1175246d9672d6f46da568b96799) (br 150 (k 3 6 0x47daf53d4757d2f) (k 7 15 0x35427d8a82a349aaeb1d1f495a2edd1aebd11a4d5758e8fa4adba5ef548f9777fb5e2f65ea392ba7ef444ca52e4d130e6a8c94f5554d8e9354ae4a3fc8bcbd471f74fde87db6d5328ea7cad4945e8a4176236d535252b45c3febe97a8ea793e8ba888fcad17526d29d)))) (k 7 13 0x83d3dbf2175f20e91a2f2f12ba28db62d1759cfb4ad7248ec31f1b653e56a9bfc3fd1f54da25e84bd1f89accc348d0b9a84b56668c4e921f6bf2cd1f9585ca628ec7d473fd0b1fefb135525aa88ac31311d3fe3f2b6d8a1cbc9f47e2e67)))))))))))))
(br 48
(br 165
(br 105 (k 7 15 0x57c9f1ae83a26ff24a4a97a3fdaa8291d4c4b9d891d2f47f93ed5414a7a3e7f856518f7022a8b94165a3fd6b9f26a8ea0a314ad4586da3c6f3fc9f22c3feaeb5a0f9f368c329c7a2a91d2e65a1bc8f3fc9f5adbc6a8bd314ad09af60b9abe04da1e97b2a85e84d5728c7fade51e056a2e447c0e7fad445d495a8ff1edbc7f95733871aa8297ac7) (br 81 (k 6 12 0x1174948b8889562692a4623cd4aca0a6497a7117a689239aa34195834787b1787dabc871f87dabc4bc78de4fa9e7f97f0b) (br 99 (k 5 7 0x5e9232ccab3526a711b691a26599f6c523a2fcbd899ff0b) (br 45 (k 5 7 0x11a31cd46bb1455c2d6f1353896b1ed078591a2cd8aaf) (k 7 15 0x3142366a628ab85e1c6288e318e2afa6a469876f21757018db655a5f171aa82c448d4968630b1348e6a0d282b6c92b44a7cd517526162cd8aaf18a29cb330ede2b18a2350bc390bab8db1b68ba930b154711fe5c9ab3523485a46899f659b155e43)))))
(br 183
(br 105 (k 5 13 0x35c1f62618f135c9866b85bae4c38fa0e8f10e618fd3f14e569bc9f17228e266ba0eff) (br 99 (k 6 13 0x7da2eaf27a4492a6e95b131a47d1b67d8f655946a518a318f6419f659ae489a46859f6ff1324a8fa52b0c8596ebd) (br 81 (k 6 13 0x11341d252267fa46226a2cec7b36caa23cd43fc8735e6a711b62f49f36d239aa342acd5578fa3557252a267f97f0b17a599b6b724a4aa0a11a52cd4956a9bb19) (br 45 (k 5 11 0x7d97edb20c4491e4caccc32ac36cdd579ae5f96e53956599868b) (br 51 (k 4 7 0xb32acd12541eef644a46db27c528fa6b9868b) (br 27 (k 3 7 0x5fa467d93edb2ccc3) (k 7 15 0x265aa7d8fb47972b322619923318bd59b6c4f9ba5eaac2acff48e6a4696ec30479aeaf2acb72fe16918772fdb62f5f62bc6921cd72ad6614b352dd868b05b94c636d9873456655935234b7618db48d1329cfb10eab156b330d161f0fa6b8a727c6f529862b)))))))
(br 201
(br 174 (br 99 (k 4 8 0x23a899ff0b4d45e972b712a4cb1519) (br 69 (k 5 7 0x21c7d35cc31ba2cac25151d3fe6aaf135579fe6bcfc8c9bab0a6b57) (br 45 (k 5 10 0x42d191af3f1fe2ccbd3fc864648d168b242cff48e6a466c22cdbaaf) (k 7 15 0x42d193746bcfc858db5ba3262ac2167134ad0b3fd239a8c9444b22cdbaaf04c85a3220a2d28a7fa3b35164dd578dc7f8d79f8ac5f9fe2feae18ab345c8d27c235aa56b6cbd5790c36d6e85a323146897a430c64696e8c8b44697b352336116459b755e67)))) (br 69 (k 5 8 0xd252cd48d2266bb1519125416165b98a8cdd43ea3a569bb45) (br 99 (k 4 7 0x314d51f462c74ad15e349863eb74bd) (br 51 (k 4 6 0x6dc74ad2f4dd15a345358e9ba3fd7aa3) (k 8 15 0x2dd1942c529fe6b9733f2339f26ab09ba42d6b57171a2a62a488eb55453fcb99a85a9131d2f4b2466c2254bd2cdbaaf04c5c8bf27cff1ff57de9354650ba291d374bd67eea1fe5ccd4171648cd84dd578dc7f8ff1e89fcf8dd0ca3d5d67e5a8ac5f9fe194a72f4ffc3b3e53d2f2fcffab8891aa35972b327c5295adb2f55e431fea28b74650bc390b0f73e2e67e2e46897aa490ca6a8aa48b4a2a4a5917285a467fcd48cd8459b755e5b)))))
(br 219
(br 174 (k 7 14 0xb93fcd71fe5b8f647a0f9f10e7f9aea31fe3fcbf518ff27c3f5726a8ca163fc9f698dc5f8dd2f46e27c4793f9f1ff576990c439ae6191f17a4abfc4dc877fa7da6671fe5f8ff23e6babe4f9ff9f698ff35e7e5b0fa439ae3751d2f5868b1fe61972c7) (br 69 (k 5 9 0x2947d35cc326a83a164650bc88d730cff2925d1feaab1ef6294ff35d3f4525e4bd8e3feafbd) (k 8 15 0x36d2322485ad44fd147f9ae3fe8b3f1fe354b92a89fa28dc7f97e42d6b5725e5f9237f8ff2e4c3368a51f6ff2e43e97ac32a87fdec32a564727e8ac707b4acff2f6f64f51d2e8ff919122ccc31ba6a97aa32a85f9ff7b48c5d22459906618d52173549546551287f9663fd8f7b12b9112aa49747fa7e8a2dcfb42d6a671fe5ea8acfa7e2dd6a5b1232b4897f9254753d414da35495314ad2f4aa1ab1d495054f56ad3)))
(br 228
(br 174 (k 7 14 0x1192168cd5caf93e41dfe57c9f1b6ffabb4c5c9fe6bcfc4966a2396e85a3223c3f5846f47d4f1b6a497a5b9a2ff1fe9f6999c8c88f57c9f3fda63fcd79f96c439fe6b8dd2551d2f586584d53feae9fa2c6e8431aa8291c591bd618588e98e6a5b8dd415354751a8c8fb62abc2658a3e9133fdaa3255a1f5316e97ac7) (k 8 15 0xdd18a32cdc6dbfcd52e48e8fa2cd5a6e97ac70db7f8ca479aa5c8ad1f4dd2f58e431fe6a9722b47d374c32f58e6720a255ba4d5aa5e8bd42d43466d2a315a5eb4c315053766a2b52a2b48a495315ea93751fe2e67ec3891bfcd52e55e1665eabc861952b2f4ce374ad2f58e2b4bd698ff47c56a3a5ea8c44a46a796c474ba44a9e6724644a9e82abc7f97a2ccbd5791f6985e966af0fdec555056e8fa5697ac7de8f4b5a5e8388f41f0eaba7e23262cdc8298aff3555e5c92f41d3f09f7f9aa5cabcb64647129a569bac5639254753d415a66d16ea1af61666195735172b0cac9ea63175255e30cb326a3891a5e9498596ea3338b71239a93d95a2ea4abcb649495c75054f45c9ff8713e7fd5da6b5))
(br 237
(br 105 (k 6 10 0x44cff10e619ff4d28e9ec452541c2acd78fa9e2f489b6dfe0be43bfd3e671727f9af3f18a3e9aa5697ac7) (k 8 15 0x2931942c7f8f48c96e85d14a48591cb5e3d8dd329fe5e99c8c86dadd0b464cf5d10b466bb57155328bd558b336d1e2549f2f5aa13f1d48dfe5c87fc2cb92dd193142b5b6315666897a430c65b91a8c8b4889648c9bc6a9567fcd4ddaeabc629ba5697a42d191bac5368dd1f4ad2f46d90659956619b44a4f4c514b1d1f4ad12add2f4aa294950fa4a97ed515ac54946ec14bd26a4a88aa49e6ea1f4ad3768a0fac4c2d352dc559f6c5466bac7))
(br 174
(br 99 (k 5 9 0xbaa1264951f43e8898e9fed50fadd15664ab4bd) (k 7 15 0x1192168cd5c47abe4f89f2dd3b7f95f27ca99b6ffabb4c34d727f9af3f26a35d1a2acdb5ba168c91f17b4f08f21c8d559464c97a4abfc23c877fa7da66711e5ba0e3fe7e2fcff1195c9fe6bcfc8581d465b10e7f9ae37495474bd6186f164dd4d561354ffab8d79fa2cb08d52b48ea8a3918c1c8b4591fe6f586164fd2317a4f96a8e98e6a4d42845a6ea3b051a51a284b95b8c98c8b33ed8aaf))
(br 99 (k 5 8 0xc53547d1ab3d08f5298b1d24aad0952655e34895265863eb745692abd) (br 69 (k 7 11 0x11f1baab23d6154c82bfc5eb541bc593751f9b92f558dd7f91d6a9b46a931475fe4dd2f54cd53feae4dcd53fc9ed855e5253533ef4a9aaa839614d47f9af3f1ae6199ef6344592572255507a79492e93f45) (br 105 (k 4 5 0x44cc335c6a95a82ae4828db2f63aff) (br 51 (k 6 11 0x3fcd52e46892a5993ea7d149b8db7f9aa5cef45692a3e9ba5e8dd2ae7f751a24a9665e8b991a9e448f45995661ad42ccdb9a87d2ca924d5194a9ba3fd7aa3) (br 45 (k 6 11 0x5fc650b0f4468d52e6325b8db85e1d7b1ff3f22e6d9664fa9e42cfb2acc32cd6a1672b45d49de85baf45cab44a9f45b98addba8ff4bc7fc8c472254f12a59ad47a354ff2e4daaf) (br 33 (k 5 10 0x464164723294e5e8db7fe1c4bd666897a6dd5d7b10643912314b9355664f8a56d97aaf) (k 8 15 0x39194a73fcbd156529726b9ff3f16e858d79fe7c829ba5e92f2fcffde90b5ad5c479aa559727f91d1aa52cf4bd2c8b72f4c5378a2c5d2f4acff44c7fc8e6a355555354531525466c2254bd2cdbaaf0a52f5b67d8bd558a761862a3c1ab54b95987c1326aa492a5e91917255e1faa2e6d22e47a3fc2e4ab9aa32a1a1799de8a7cd50b67e8a3144fb544fbfc5eaacb9166a793f45578dc8c87a2e4d73fc7f8f5759f96a2b))))))))))))))
(br 30
(br 183
(br 174 (k 7 14 0x172b330cab0c65bb6c4698a491667d9566d9e4254639a89298e862c29aabc6f2fcff858bd3fd6e35e32a31b65990b173191b6b71a26ba35465b17a4692a6d93515e8990e7fc2d191feb75199c42d178e97b53c8989a622ddfe5c986c71566da765393b2aeb0a23131af0b41d1e2271f1f8b935e7e11ab9474c335cde2ad3b2ddfed3) (br 105 (k 6 8 0x89a3c6f31cff20e479495363e7fa745e9a28b91d4163e7fad46194e47492639050bdedb1d4629d4931cdb2d) (k 7 15 0xb32acfb246db2932d1544d56661956b517a68a2e1fe918bf0e88f3520a7142c8d4ead242d432933596a8c68a2e2467fcd4829c50b2353ab490b50d35968ac559b65265a2473542c8d1259aa8685ad569167526869aa4685cb5465b0ab62a86858ab1587fc2d35518aa44c7fc2d433153ac7)))
(br 192
(br 174 (br 99 (k 5 10 0x3fd1d23e89972619ff7b1865c9748ca167dc8c5ea3a890fb33a6f4f) (br 105 (k 5 12 0x2249baaa919131f57c35525585078f907a7abe36dff9f29e2f5fe6712ba7abe7fd5c6b9ff3f) (br 51 (k 4 6 0xb930cff2f459a2e3ed2a5e88948db6af) (k 7 15 0x47cff11a85e7c5f9ff5723a5c8fb6b9ff3f16e23a462569e4493d234c519462aac62bfcd52e4da3fcd52e49242d19234b7518599194a9b68bdec559aa6dd3d23224f2af11e5fa3e7f891264bd45c56b6c5a912b31b6a35790c44a9e35cb93fe7e42d19234c52dd5e5b)))) (k 7 14 0x7fcd50b234a79fed31fe3fcbf51d5c53966225478722644cff4dc8e4f4ba1c512a7a46c716c38a166290735c6191c85d3c8948d5e0985d11d4f48c5611d4f225232188911d4f48cb61ff5761cc7699b485917112d126a95578c3216a3ab85981da6b5))
(br 201
(br 99 (k 5 9 0x42cc52a7352929aa74475133fe1647561495315258a53523445495ba335d) (br 174 (k 7 15 0x3fc6b9ff3f17a61a2e4a96652d35585b6234b9248d145cb336d464ad172ac56b6c5c912b33cabc5f9fe36c6dc8c8953d5e3717e7f91e2b12b45cb336c599b6a35790c7f91e345494ac5baf51715adb2cd5e5b27e7f97e3452b45c44accbd177bd91291b6d5e67) (k 6 11 0x8ea62a4a4a9a91db48fb2e468a2ea4da4da172b3254d12a8634acdb2ce5aaf2929aa5a4d50b1672d518b0a6e7fabed357)))
(br 219
(br 99
(k 6 10 0x4bcff225232f644a472d18a85da42e8b95fabe4ad1f2ddfe988ff4c74e47da71bd5f2fc8e2dd123fe475d)
(br 174 (br 51 (k 4 7 0xff2fcaf87eb08de8f8d1524bd36dfed3) (br 45 (k 4 8 0x47c892fc4757d230ff5a8ff91cfd7b) (br 33 (k 4 8 0x83c7d5f3fc7fad47f9b47911335e3e5f9fea3) (br 27 (k 4 6 0x23e3551d519743fd468923e5f9ff23) (br 171 (k 3 4 0x4fcd3d7cff17ea3) (br 81 (k 4 7 0x6f35cbf21cff10e6b9ff3f1fe07) (k 6 15 0xff1fe8948c6bad49184796e83c7c8735d3f57cff0f85ba0e7f87d6a23c7b41cdb9f246449e47f9ae9196a07))))))) (k 5 8 0x6651eb5a0e1f1ff5717e7f8bfab87fd5d6ab4a8c5b)))
(br 174 (br 99 (k 6 10 0x11d2bcb930cff23e899726188eddd5f51dff7b23a89972619743163a5ca6244561899fe7dd3c5e9a6890bf3d9b6859f723) (br 105 (k 6 13 0x1af1f20f4f57cff23e7fad4b5a0e6d23e7fa8c44cd78f91fafa9e2f4db7f99c7f8b5afa9e070b729e3e37abe7f8dca7a2eaf8db7fd5c5c8d54de3a6b9ff3f) (k 7 15 0x8f172bf3fc5f9ff570d52ae3a5c8fb6b9ff3f16a3fcab85a6a8c91a6296e2e48d464c524848a46631b6474648d2dd464d456b45172acdb26e6a97291912b33cabc4797e8f9fe244992f51717adb1aab3166469b6a35790c7f8d15244acac5baf51736c8ca6a62acd5e3fc0e166b51ff232267e5b10e6b9867f97a2cd171667da54bd0d5bd91291b6d5e67))) (br 99 (k 6 10 0x13517b2526b054f450d2fbda9e44a46af2c2a495498a9e44a4648f0e42d13476f72d23a41616a1a7b69) (br 105 (k 5 8 0x5ad071aea32be7fcb492b12b5ac283e64cce1c36e9eaf9ff57) (br 45 (k 6 15 0x4a868bfcb935537368b92350722e5e9a2b511c8953d23cc8713148de48b92348911d4f48f62234c5b48952f4d12a86d91d4f48e5aaf) (k 6 11 0x899ff3523f4342c8d5a4a19239a8c685cb4b52163fe864d4b342e5b571664a9a2b486dbfc88b54b91498591a62da4da45d352f4d12a89da3b7b2254f48e5aaf)))))))))
(k 8 13 0xd725e83b1492d7c91cd45f96655c2c83a5e8d30c439ae36d1a3fe6a2fc571bc8785a8c48d259a935526862268f4ed4f3fc6f2fe162473515659c2c55966c545dbc24b352aa8aae8db46a161fe92cd52342ede5b0ff5194f27d1eb5a0e16a23a3d4f48c6f27c89a0effb78b327c4f9e48b0de7f93f8113e2f49f255464889f3fd1154d177513e3456a2a86f3fd0745d142349529291189172d03b4c88a6aa487fc2cc5ba9350691d41511a29615265a374ad2f46d9867d9669d2a94d34f111872514c47e4a88e4c8f9fe4fa476b23e7f93e7dd0d2f3690b166d31a638aa23fe6a3fe1655519134c43ebfc1a69d8e95ab923a6e97ac307b7f9865c9547f97261a8c9215a50966d31178e8fa529f689b147fc2d16c7))))))))
(br 159
(br 156 (k 6 13 0xfb41c9ac2c92aba3b98e369a29a905acae451a46a99aa4d46d2ccd15c8d52ad5f3b27a969ba92cc45ca3e275f659a465d892bee6ed70d17d92d345b669a0e4150750e5685a46ff) (br 93 (k 4 5 0x651f6ab1f648d4e6bbfc4a9b659a4ab9) (br 165 (k 6 13 0x11f0db4d50b34dff112ba9a856a5668a0e88a9b5d25691e1c9adaee31d1556163b491078e869dd4c5556228fa4b31) (br 75 (k 7 14 0x2acb923a7d972c71b6ff1fe91a0e41e16246fb41cb36ddbc7f9ae578c55c91f48d071f70bb7f246d8b9515533fcde3ff4650d5348cd3c690bbb923b09ba9aa3fb713a42cb35c92342cdb4d5fe42d5793) (br 48 (k 6 11 0x8e9ae52cdcab13e5ea566dbfc3163a2560a52ae4559fe5c8b969f6c42cd336dfe5590529573c915648cb3578b348d163fda7b710b3ed2b9b8d336dfe3fca5559052957393) (k 7 15 0x4c4ff1b659956af1f64ee16a31b682a7ad3286a9a5e576167fa769588ca4a3fd0c932cd537d846a0e9da16b921cd73fda63fd3b919231726b9fed3246afed87d966af0fb36e867f2167da8c6b9fed348f9236c9348c91a2c4191659a46af2766b9fed3db93c6d8db519232d905338d73fda62ba9dc2c85c7d2f3fc7fcac92a3e8cbec9dc8c9f93))))))
(br 162
(br 150
(br 93 (k 5 9 0x2168ca3a928ef2b18a92a0a6ea7c62a3a5f95a82b6c56972b3) (br 165 (k 6 14 0x20a5c66b13179a687ddc55382c7c519866da162cf71b5b22a7c740bf4f5f68393261dc5b6a990768a6a36c7dd4e631122268a5725) (br 183 (br 48 (k 5 10 0xa9cd5434ecfb42cdb2cc68a929ad5c42e6a7d9a2415b6af) (k 7 15 0xd11dcb327cdb1b6a991da4b4c689b6af13562a3a829bac70dd4d4a7c456189864c4d1197919525f634cfb8fa0e20aa4bed352d61692a5c9a8b0aaf134bc4aa0a6e9cd8e47d2542cff41da6190ee6d966458d11ff3536d5e3447fcd553525a64dcb0c4d2f638ac3eda2a4a6a52461b6c89a3ed169889a173536d5e26b134952f3fd0b3ed8e4f)) (br 48 (k 6 11 0xdb2f2b0b45494d4414994452a59a92415a242e6aaf0b3222d14d49aa5f494be945993e6d889a0e9d9f6d12cc9f36d2ea3) (k 7 15 0x1f6d136cb32e2a991368a929ad5c7d9b64d553898db97882bed2585b1c7d91395a9242e6a6dabc8295a62af292b4cb3aa6599166d889b14954949a9a305256b518a9296a7f18641e9e92a5da636f0e1670536c5369e61a4a97bd9355244671b2b42d5e30ab0aeedb30b2b23288aee6eac2d1525352c29a8db254d152577584dd4d52e19ab9534ad494d44a8d1829b630d254bb4c959b64be929aabc9f93)))))
(br 164 (k 4 5 0xbe9654cb54634a256cd4dd) (br 104 (k 4 8 0x14a9a8a5236224cb153d23e8ca6add14b25) (br 154 (k 7 15 0x256b55e482af2ac995850d4c535442d114ea324ad6a1a98a6ad745e59d50d114653a97df48c9425adb462a0b4d117465114bd1f44d8a6199d1960a5aa34528de5794e45c9f2cd6aad2567f88d8ca3edd) (k 6 11 0x172d5234dd444928c5356b23572ab28dd4669a0d354e272b226479666bc2d198290588d74232d5a6afa5aa4a9ea226e895a33055f56553482c46ba59)))))
(br 165
(br 150
(br 154 (k 6 12 0x5a98669c4495c153b0d1bc8d1b88952ccc72f25cb46221a49d294c72e55317a63972ff9cc4d2f0aeaeab5a5f715463b2316aae82f6e2a8c75134eda30b) (br 164 (k 6 9 0x17141d0b131b8b43234bc5296a62a4697df4619434bd8a2de9b957b55556a344a75f5c5614c542d4b1d) (br 149 (k 6 13 0xa186d468992d58aff4c54f34c3fe9a98aa6a3c7d0729e7fc8c7f905a9a47130bb5c8c559468a9ea54158e2d4c353dfe9bc7525) (br 109 (k 5 8 0x2233130c2b4c58f97e85bfd3b18a574bf45a9e41511689871d) (br 104 (k 6 10 0x10b30d4f4bd23172a7c7cb89514e6a6174a5315719da471316d4f53989a9f110c2acac555505296e25b48fa4689dc6ce2e57d576a31d) (k 7 15 0x444c9147ae9f62735389a5e839312bb1385898c2d2f47d079289d919058eaf448d13d6a3a3151d416ba44f0a47485a4689ab4fb5e8752555531417e7525565414c5aea2c6f18a9922698becc3b888fcc47dbfc62c4ea6c7))))))
(br 164 (k 4 11 0x234a53557d8ba4610a16b6cd53d) (br 154 (k 6 11 0x6d9761a25ebfd5389cad2342cac8cfb78699bac51bad7a785bd3a5caa313356ce3568695c5c8b93b5660a95a4725) (br 104 (k 4 5 0x226dd3142daa52a695af6b325) (br 94 (k 5 10 0x8b9ff43186b303ec5e4aaaa7a7fa9ad72ca7fa9aad22edd) (br 224 (k 4 7 0x117c2a5e27b8592c1482d6511) (k 6 15 0x45d2b36d6d2347120b0b06394646b3aa6a57053753d8ba6234e4a8fe146160a629baa694d3154352a2259)))))))
(br 168
(br 156 (br 105 (k 5 9 0x1a26baf4ad15935e6ac54f4619723aa6b2535453ccf898d785a0e619ff05) (br 99 (k 5 10 0x565356e95d4d60a5ec4c82a4a5297ac3099284fb6ea0a5f9a2ff2e46a8dd5557b31) (br 93 (k 6 11 0x30ca517a95905aea93372ca9ad845ea9295a6a6515e98986ab08d5794ad512530db64f966b920a9697aff) (k 8 15 0x4ac859b6bd34485cd49ad249a913294ff4ecc342cdb5ea922f499688bd34535526aea32326d9a24962e4bd239aa922931342d19444b0caca6c5ec6105aeaf52524b1734492cd52bd58bd27cd136c9da471728f675246d9a248d3b9aa928b96195d8f3e1b6ff20b612e537166d50b26e91345d0b495239aa936fc98d517aff26b611b6689234966a4ed5f8ba936fc391734482af46ab6c2335d5e9119a9138b8d56da936fbd92b1fe4cb4535526aeaf)))) (br 93 (k 4 8 0x559febd27c4aa7b2b15adb2ccb9) (br 174 (k 7 14 0x34b448b2cc3f9fedb2ce6d9118990b41cff82a7ad31fe5ca6e28688ad7133fd2341edeaf1116a595898c57fada5c9354163a988c52f4ad69898b74bd3991d4c4ff2e44796ea188f2dcb653d43bd90b2dd464f17e9ea0a224952d8ffbd9161918a8ea4a8297a73c38ff2e46e9728e98a5e9cec6c7) (br 75 (k 8 14 0x7daacff2e4689f6c71076894e61b4d252a6c2a92959b6465a29aa4b5717230cd13ed8e92e1ca4aa6113cad4d494d6ae42d073fd232e55e20ed1699134bca1a9f1f3fcfb42d8e92dbc599b62acb957889a635314a8ea749aae4ffab8d153d074452569f6c5c923535111a3432466dcbd256394910b3eecec29b6a4a6ac7b7883dbcab3fcb957891dbd8b2e5615c4ff5252b4d6ae264a730c34b452569e949a972919fe2ccdb1b659a8c8bb18ab48cffbd8a49bb6f4d52b26b6154cb93feae172d129cc3495a793) (k 8 15 0x1dcbd2ccdb2167d9b7572a69a9b77b1565c8ffbdabc7fa2c898b94a9b682b4c9aa926d87fd4c8ecd49ed25a6524db292a99b7632929a9b75751935314b949495414bd2958e524ff54cdb4d46d8b0a23133fe6a91abc2e4d126626919b68596d2e5317db1c3148d2b4d24d63a989115cb4c9e3fd4f16c68a929a9b6af1f67f1867fa468b26a6d8dd494c5294bd639cca4a6a7f9723ed0b22d8f571a24a94e5ca3a6295ad30c9531b629f1348cff9a919a4abc68935b5a9e92b4c264c3344fb89aeeb68c38ea625269e92b1c576f26aa49b62e4ad698d12ccdb1b76f11a4a8b32ad7ad3398db2a69a9666dd5c6897a3b9666d885cd54954cdb15ad327dbc6d8b336eae2e2d11a253cd549b7e95463d)))))
(br 171
(br 156 (br 164 (k 3 4 0x5353d27ad521735) (k 8 15 0x44d610c345c5c82a7a96a4a6295adb0ff82b1c6aacc416568b92b4fa5e59892a5b05355b61b67f98f052944ae0a92d64d5e09146e93d6aa9a1867fb1c62b6e0a36d4a592567f9764f8bf2b4c56d96645d0b4951911330cff82d758e27cdb1aac72ecb3e09b495a46898c3599fe4955a48d2b2ccbb6e857c4d2f48d2542daebd16aaa8bd554dd2d65a62a7a2b29ea9435eb2bd92b44bb8beac33b2574f2c3595be2e414a336e1648dff35)) (br 93 (k 4 7 0x42d2f3ed23232919944fa6a59ae45e9b6ff) (br 75 (k 6 13 0x22697af4db3453518691a624be27531534162683a3235d4985a6a91d84348fa528d15bd8b8ea7441cfb68a6a4f966b910589a5e85b1c6393e9a9b6ff) (br 183 (br 48 (k 5 9 0x23cdb4d5613fcb91b65996e8ca6aa30a389a0e44e167fa46a9a2c85a46899fed3) (k 7 15 0x1352ccdb20e919fe5cabca99b659e4c6d966372a65997a6da6a67226c719e7fb4c5993e6d8b38c6d1aa6d1216d18c6a9af47dacc9f36d463ecff48d1644cff699371ff0b4bd8e731866d8fb48d0b2554954d352267dacc9f166db5187db449f36cfe18691b44b336c7dd253554d163fcfb42d8e4f)) (k 8 14 0x1b7372e4ff10c82a923a92a9a9b659a8c5c9fe2a6d12f4b336d46672267f9f6858bd2b4af1e42642d46c722691abe679fed326a42cc33ed3136e6e5c9fe48d133fda6076a9b44b38c6a9af4b32169f36c42da24f9669a9b7a5518c5414bd639cc42cfb36e6e5c9fe54d3536c91a164f9666da6b5d0b0b46ba4f966474a5a49b69ae954644cff3ed0b6393c2635d9b9fe5c8ff2e5a623a9894b373fd534587fc2c7b3ecdb2625cd744c4a59b9fe5ce954661)))))
(br 174
(br 150
(br 105
(br 201 (k 6 11 0x12b4e54d4445caa655a6e36dfe4320a9292a2d0ff8296464a3a898ff82c7c9da464169a64d8489a568ca2291a167fa3b35) (br 183 (k 5 13 0x619ae98a3b1f4dd1151c61a3b234ec6bc2c62a0e6ba76ff276919715866a8ea2313) (br 207 (k 4 8 0x9aa931f4648fa3a82d347fa3eb0c1c89c4525) (br 213 (k 6 9 0x6dbfd4f4ec82a231320b1d23e7f99e9e8ab4dcff338b95f5533fd2e226d12272b36cfe2f4c5222a18fe971cd8f63) (br 219 (k 5 9 0xff35d3b2769526e95a76afc4d3d10b4652a8e91d82a269e9b763) (br 225 (k 6 13 0x9bc4d1d3fc17a48dd43d51a0a6da7a44626672269d9fe7f1fec71a25e92a399766d88fae4ab54d373fcce2f4db2cc6e42cff1cd8f63) (k 7 15 0xd12f49517a732ecdb0db5c956a9a6e7f99c2e656a49a25e9b6598dcb0972a99fe9720a2f4ad1e9133fd0b22c7f4b8e6c726e5591f5caa62f4db27dfe1664692a5e87aa3276db4153d44cce2570514f1317a9ca8d3d36cfe54cab3fcb926b1d4b85e8fb132e4c33fd8f7b)))))))
(br 99
(br 177 (k 5 8 0xc5414416168c96e628f43f96e31a468598a972229a99262a3a8297a73) (br 189 (k 4 5 0x315052231318b4f17a62a0b1d) (br 207 (k 4 9 0x12342c22cd19aae24ca0a88c4c4169b1d) (br 213 (k 4 8 0x25691a86ff2e53120aa1a231d23a82a2313) (br 219 (k 4 5 0x12350c82a231315a5e98b3120b1d) (k 7 15 0x7db150b18cb718a8ea4a3160a5e9cc9aa325ba16414bd39dbc475652f4eaaa92a92ada82a6a8c96ea3111898c33fc88c4f0e8e87d33d1d4ba2c62a0a50c8f2dca3278633147a594c94d4c547525217052f4e63ed3723a7fc2c62c4edfc3))))))
(br 93 (k 6 10 0x85cdc6526a8e98a82bfc6daacb912b4d66e329053153536dfe55973931234edfe36d565ce1c4ed235ea922fdb62e5676f) (br 87 (k 7 15 0x9db070b3fd0729e7fa226dc4d230ab5e8fb42d3b48da2172952f6566d9676327661a267fa0e91863525352c29bcac91b6cb326a8ea0a628f6c7c3226afab69da8e9192345842d2b2b344bd36cb3b1edca393b2164a97b2b36cb3b1a479f172558db7fa6e63c9559c8b52491a7685cd49f2ccdbb7e4c899f641d2b5c923b0a164ad0b5593b555477fe1c2f4db7f8b35c9569b888c4cff41cfb48edf7b) (k 5 11 0x1f691a169da3ad122d49105899f6919869da628eaf488a1691b6cb3)))))
(br 105 (k 5 9 0x5e95a5acd54d0d55c9ae89b146ac945e9aa88cf44ee4a8c9ff05) (br 99 (k 5 12 0xacacaa6a32629135666add4f525226579fed512b466265c919619ff0524a9e9234adbabd) (br 93 (k 5 9 0x187535845657aa6cdcb917257b544ae77053fc628a36ea7a0c395a6b17444ff4660b63) (k 7 15 0x5696b3553459b753d41491a0e88a0a57e2e42d2341cfb92905446325247fac32b24685a56bd344284b36a97a56b6ec64ec9dc8cfb36c919378b9372f656689662f4b32b5b763cf85a97b35564994454d314d526e958b98cc1485a0e919f725c99613fc92a2f6fc387fc8d3720a88c647dc949e97a82caef6af)))))
(br 177
(br 156 (br 130 (k 5 7 0x18e858fb30e324aca7cde2f852268594d8bcd46b91930d66bd) (k 7 15 0x13511352a22b2b446266b49246b292342c53c4c89a472f1a259b6c32b3b599a8accd6aa5f69abd0d18893259a9214657b45172ce6a14aaccd57aaaad488a9aa4863a2f134ecd75666ac513b439f60ab45cbd63cd52d8989ac4c8d5f83466b133ed465db745b463a2e9d9a91751cff4ad2f48c95c2d1fa68b35eb5483a468ca933d)) (k 8 15 0xab2649529c5c54954da25e8ff6d966a3089b4da25e9b67f2168c9a68b1a25e9666da92af17a599b62f4b336f3e33885cd54954cdbb78ab2cca7d28d15ecbd1f691acca4a872b36d5e11d68d9d495ed531dc3443bb38eea4aa6bdaf4b31f659b6d463149529485c14bd639cc7d8db7f9565c89db4483d3ca730da64d5532a6d136cb3518fb51d2342d1313589a3e85d0c91d846da4659cbd8e970569ba954153d9584abfd372aca34bd3d4157a6d966bb))
(br 183
(br 150 (br 93 (k 4 5 0xab217352168ed2461b6cb3) (br 99 (br 156 (k 4 6 0x20b13105446268fd3d31) (k 7 15 0x3fd0b11d4d686b0c4c7fcbc2d6c336cab898db91a16444bd415f642c71465352dd46264b91bcd1494c36993c59986338c34754f496f653cc3497862276754c8596f714d75630d25699134586453d3237986688bd415f65b8b0c4d0b4bd2e928ac5862644e5e2fdfe25c7b36e46859197da4a3d09588a6a64a4a8e889a86559f6c54954a44e0a3ed7a73)) (k 6 12 0x44d230979735b55445d3e2691a17352267fa1691b6c4d4c9474ff89a0e51d79859f749226474bd2b5b6226d1b8889a1691df4452b51d9a9233fea626b1347692d3))) (k 7 15 0x2267f98691a5f3520adb061d3d239aa4a97923a6a7aafc5c89d244d49a97b054f6262266d97b3550cb7619173ee9e374fb355057fa62c714d4f62e6da921254e95a6ecd43fd316a95a52d24d11ba4eaf58ea30d52d46bab2bd2b66aa6a7a4d4d54f64a17b194960ad313b8b8b9598c5415b63fd234bd179a8dd4f692bb))
(br 105 (br 156 (br 189 (k 5 8 0x1113fcc335c2f4d53166a96c4c44d7aa6a226acf42ce266190744dae7f97b05) (br 213 (k 5 10 0x4952d0b345e266b9867fcd46a8fa9e9644d5ae56af44d57a5a98a92a7ad1) (k 8 15 0x5f626ac95954e767f98735534629355acb45c9af250ff9a8b25ec1422ea336ca3ad6adac31323e85a2ea9d666aaaa7a35e4a2f60b871aa41ece26a929aab93fcc36d85399e7fa3ea3cd52d8992b01f4ecd48d4b46153a592f60a5267bcf14f4ecff30e6a26aa336d13968d792859cd4bd8282b4d72cd7a6a8a32c3135656b354f5054970fc311330cd73fe6a3547d4f4b226ad72b57a2f52d315254f5a24f693b7))) (k 6 12 0x474ff30c83a9b4f4944c53b4aa3a6da0a7f96144543899612ac4aae5533fd2e44cdb255051fe5ca5cc3930b32f5b62b4b94aa7a3fe0abb)) (br 99 (k 8 15 0x44d4f0ffa6a6ad5226ad4f4aaa9a1a261af68bc4d239ab7498c944f62626ac2a7b133ee9e4d5474bdff0526a929174ad236eaf434517899fe8cabe2f4e21179aa0b134c58a4161644d2342d6e42cb751845e6a82a7b1320affbde7c4d5ba3757a534bd4d5aa2338522e85cd4bd828b930cbd4c64b931fe0e262d3e2636cfb42c85a8f9e2274f4753128effd5859b0cfb34525db87fa5e44627a5cf94f2fe64c75313ff9226a5ea0b1326a529325ea0aff4c6732d) (k 6 11 0x4ec5cb5c559731d26a959b6ff0d52ce76a9892b6cb35c9866ba6e1b6d5415ff3920a30db659a56a498554d172cc7f9aabd5267369))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, true), (94, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
      · have hcell : c 95 = 0 := hmem (95, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, true), (94, false), (146, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, true), (110, false), (106, false), (130, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, false), (108, true), (147, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3.main
