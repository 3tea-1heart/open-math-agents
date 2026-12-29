import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3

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
    ClosedState 116 238 (0x1100088400000000000000000000000000, 0x5c761201100000000000000000000000) ∧
    ClosedState 116 238 (0x40100088400000000000000000000000000, 0x105c761201140000000000000000000000) ∧
    ClosedState 116 238 (0x100088400000000000000000000000000, 0x4105c761201140000000000000000000000) ∧
    ClosedState 116 238 (0x100088004000000000000000000000000, 0x800005c775701108000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 109
(br 104 (br 89 (k 5 12 0x7d07fa277b4dada0ce9ba8a6a1246d43ce22aa748fa4a979fe8d1430e3354e90d4295ea5) (br 100 (k 5 7 0x1033f94d42a94a6aba2e89b2953a3eac44e94aaf) (k 7 15 0x912744ec5523f89205473f87344c8324d3a42a949493f1f697455350b6ba1e89a1124aa6c36a969a4549f25d073fc550e2a54e86d29489136278de47896a324c9aa529f3eac48ba0e8f90e4d46d26c8d4892a1fd4a5b54d1467d1174da7562ab13653a2642d135fabc449434ed2f40e7e3ed0f4b9698a8a6afa8d0c27d4351d5287d17562b7))) (br 89 (k 6 13 0x44d1f5b5976253a9b11f4ed45194d4af092a3463a892f45cafa1a6a50c8d2551d8caec1129d8fa1e2762621e895287d2ba850f49723e87a7562b7) (k 8 15 0x47c2469a8aa6252adc4e8a53eac44e8fac927e9894a89a5e7f93f2a6a5a871f4ed2f2a641bfc1f49d23443a1907075d91f4bd562556d5347d5888902c944292ac8d44a748987f44a948aa624ed0b52a04a687a2dac56ea723e9f99368df697a0ec1826e764fd3185a0e9798ec64fd63131486e697a2e544b12de3ec1cece647cb1925c1c2d0606bd58aec1ade296b73b52c9094aadd3ca694a8acbd0b1672caaa7dcfe0624298cec4a69a4494b4f14d515f616f738690298cbca7ab69dc7e26bf)))
(br 125
(br 89
(br 88 (k 6 13 0x2529d2da8c9b42de529892f8ca3f4d1418f96e899fe9da6e93a63150aab84512ad3b93a62979034ee3289a53350fa15d3a31c7533cdb25) (br 76 (k 5 8 0x22c4da8c52a745fa8a27d3f1370d51aec1b4f289b3c971364dc5dd253f93a32c7) (br 104 (k 5 10 0x13a791354e98f1313a4f96ea32fc518a34ea3441a1497a249792738546a5) (br 112 (k 4 6 0x36946ad25c5f92e951465d8da9d) (br 82 (k 3 4 0x14e5133c5ba4e89) (k 6 15 0xa7318e69c93e9d13a2289a2ae54850fc7513a5fceccf0da8c8d254d474bc5b93f4d1535b8db3b4a4ab4ea244092a8d0d24eccf1d502259fe2a936ad))))))
(br 95
(k 7 13 0x24b4d2cea515b31094a766da6ab628cab3d91f49d1d8a87759d4ad124a8c96728c97a529368cfc8f88ea6a94c9d3f27ea3c2d465351d3993589b1c4c68e8ea52146a5d34a54c65e0bbb9b272758e7e26252cbd2789c34535152951356cafc95354a676a58af96ea8a6a288bf4d126a597a7f03)
(br 83 (k 5 8 0x2556e589565d99f351464fd155d956254a3147135b99f0d) (br 104 (k 7 15 0x28c6d29425c4b91295a6ad249dba6495a8a88aa3aa344c9552adccf12a6495944c9512e8b28d5a52b1c5b895ba90e49d0d4d51d4a519ac8dd2965e67aacbe832ca450ccf97c651fa6832adb295251349eba4bd13295279a8ff51d3f113c8a933747c44d499ac9e2ab1) (br 110 (k 6 13 0x2b2a4943439274c7229faa6475314a8aec9d1554d1dbaace89b1c49d315b98e25592488bb529322549955c3503) (br 74 (k 5 11 0x10d4492eb74c4a54fc4484da949763ab4b10a556b2423a4693a8929536bb) (br 71 (k 4 8 0x458eb132c58ead0a556b24ab) (br 68 (k 6 13 0x89941464369e55ac70995da264887957d51385a55f5412355a67897a26ad28d6f0d056cbd5928d6e5899f03) (br 65 (k 4 8 0x4f93f4c49763ab452946b715acf18ebb) (k 6 15 0xa32955a3db24ab2dcbb1362945f45576558c95b99f0d043a8ca526d5a3d8b7a8e49a6d6e5599f0310e55a2616243d4d4359c28f2726d1947e2a9fa625292ea3137031365299e4c4a551c4d5ac7))))))))))
(br 93
(k 7 15 0xa9a867741d5a26d5b1024ca3aa30d6ad9dd7f1722c1331f3fc8b5391f45d7f2127cb5ab27f88faa695224e12a6992b44f8ae4cac4b62fb4954c4754b174d43b99e53c7cff5194b2c440a964a96252a6b174bca19c2588963854b1f24affa286954d1f23a992c64241e1eb30a345d5a45d2a9092122d354188bb753613645c869e14641c5c51c8449abe93ae6c75f850c7328c714a9924cc854f0b)
(br 133
(br 83 (br 104 (k 5 15 0x294136409b4893752220d134e94abf17eab2b4af14ac933ca6a6a28d5ab1) (k 5 10 0x24d2a389565793258c84264b12945192e9590b24cf)) (br 110 (k 5 9 0x22e90a06bf25c56b1ccf24251894b4451c851740d7e67aac688559369529642b7) (br 95 (k 7 15 0x11aa32bc40e9e4ed29bdaca9c9c24d6dac189931c953d89a96f3b51cbf4d08d2b4cc8ca7f275463d9564d5264192581a9440d1718d139d91740e72a3a245752151eaa4a521b3851abaa3d549aa423dd9c8e28c90a4c838fcfc58932648af1eadaa68653255b31) (br 104 (k 6 15 0x49d194945908f589925bd3c2c4c92b4c72aeb6499ac5b9dd7316e8359c52a7e2c5134309fd749d5356247493569924fca55bc7c94a6b13) (k 5 9 0x12ea38bb24b71198fa261ac9528d134d9134586328d56c716eb391e67a9f03)))))
(br 129
(br 95 (br 157 (k 6 15 0x59c15b19235022df59258bab599226f833254b5652f486a2afa6a6b1665195c4890e3994a29536295467f15e1a49129452cd54626aa32c4a54d9675b) (k 6 14 0x9a935adc5ca8a32a696eaca1a90a4a57cb7949552cc314366b3753cb59294d52652ede2b929adcfc40973204ad8685724d662bd5f2bf734d4c1d3cd657cb75eecf2f)) (br 110 (k 5 11 0x2731947521295a24a932b30ab978ab8ca3a2ce42c714611b215798ec9) (br 104 (br 91 (k 4 6 0x7b9ba0c2196249a6c5895ab31363da7713) (k 6 15 0x4b8f28c9464bc40a8d3a12e611e4398f251a751a42912908e126d4ab32543d94a26d6b569372cd56c72869ba2697865948a1d36424dd29ae9191672f8a8b34ed2992ac426ca55689b5798ec9)) (k 7 15 0x8ba4b7712d8b58d13adacc7b1174bd66ab0a34e912529322949956a6c277375cd66418aba193b1ee260b1a392121926b344d36b703ea1a9717c3e926a54d89ac54a58989b20c4dabe0ec922655a0e08d408f244a8cc723a97a4294a64851c2a525290a4a8cac566cf))))
(br 89
(br 157 (k 5 10 0x9b14aaf2148cb1270a8651565575025291529e6ad123270a6abf12f47e92b7) (br 165 (k 4 6 0x135214792bc9ab4470a529a916bf) (br 61 (k 2 3 0x1174a535) (br 69 (k 6 12 0x12f26a97a4c8b96397926570d1c19ad6f29c45ed693eec9aa528beac35a6c4bd295ba2e4863270a4ea9e2c9aa324997e4d5a35b) (br 77 (br 205 (k 5 9 0x2c72f5fd6f41d1f4dc97a4294e0c54e5e8fa0f15) (k 7 15 0x12f5fd074dca0c7c6b50ca1a6f6f126b7d5cb2a928694997ab24bcb7a9a9a908e15366a24ecf47d6f60d578bdac8f8d6499371475367f2c97a6a8b94633ef7bb11fa9a1a9aa5260d578beac97a7293a5213a58db5414566b5b)) (k 6 13 0xa2cbd4d24eabc5c93cd46898e5195e23c9319c852bc54c92b38ea87b36a32d89aa8c5f2149d24ea52bc360fa52a8c671e4af274560af2da4c1b25e51dad9b54c7613e5296247a8c85274975b))))))
(br 73 (k 6 12 0x1170d2dcb1045abe1ac933c2b5926e99e9f29e86ab6a9a4ea5a862fcb7948428d69b62d5b22e5ed126b211625297ec7) (br 69 (k 6 11 0x6b31c7f08a9126b6899247ac435adcbf0f64490d8aa62a70a7274a52c5922bc86a629da9d7e0fe269493593aad6384494a98a9d6e9b) (br 65 (k 5 11 0x2fc13156b3d5e5288fc5c635f8ad6396e9b18e5b94e6b22e7b) (br 61 (k 4 7 0xfe5387f29c8fced46bf33c28e76a0a6ab7) (br 57 (k 5 10 0x6786b47d6e638c75f8bfb5a6c4b62c136b16892a6e9923756e345171dd7f3b) (br 53 (k 6 12 0x58c548951a0ed1374a72bc122ad29d023790e4293245d2158b3c4dadc0ca3c92264a6d5a2749123d62c7) (k 7 15 0xbf08fafcb71dcec13ead2543ea3e4eb456227d5e56c5195e58c5d7e28c3c8ea4e992ad6391f13aa75ba6c27c5793ed129c9558853a8c856489b5f828c7f1d536ad2c58e5b0bfb796ebd88aa62a32bc9d53a3e0cdc355e98ab4852248d29cb16785391a6e95acf2fe96c58bf2de7663)))))))))))))
  · exact (br 137
(br 87
(br 91 (k 5 9 0x91ad93a35a6d3324c2c4d63d9064d942a3136db) (br 103 (k 5 8 0x97acc9f25f0311a4d4a559cec1bda29aa42868c69b326d5a4eb1a072b) (k 8 15 0x24c9aa4e9d2142433d8c94693a64a5276828992349d28536143590e5895249dce66a4ac95a429913ad12b44d916a18c90593afc4bd3524f8b2324ed4653d9da2b113d978551e49d28d36276b1a8cc0b3230a5e51d1450ccc9ba67219a828d5b6726c30de48f286324ae4ec92b62decbd149ac8435a449cd6d162561bd168193e6b65c4ed6bb485f6f01f4be5686a075b29c1794e8d49d3611627a1c9b18d054988c91a811e50549d66c5)))
(br 78
(br 149 (k 6 9 0xc71ecb70d64295f3866a60ca79d82cda4798eacc2dcc74bc2fad83ab1cc92c463adcd6116c51f54e9b16eaf82b1ccb757e76314b78e8c74ce6adb) (br 99 (k 6 11 0x314b724c70acc5986bad8ae5ac35acc863f8bf49a2c64851374895b88f2dd465f88118c931d56652a6c49d19a09fe3156d8eaa6465494e55d9abec5b98adb) (br 104 (k 7 14 0x7d1ce329393355d3b22dc2b316951493d5d6648a6c3e90e7093626d66a3166a529c4f91949c9b59ab42b4735193e5294ec913e1ec5720c9f1bc379e56632539265192cd4ec50815cd5da2851a6c828e89ca046f1d4992a8be439222654abf) (k 7 15 0x4d89326d4247451cd5f6bf3146295a56ca34dadc2442ea72ad26507629264494a26444a449da94ad5f89aafd621a4792c44da256edb07d569629f232569054d89b70887946bc9e5692a69ace46da069ca2428d0f9ac64519271b93e9dd256e3ecdb22c21ab68f9269b17c4ca957eb3))))
(br 177
(k 7 13 0xc92b481a566d87f0fe4897c3cdf54a1fca5569034ad42bf14a36d5a498db22d3650adc0da8b4d9f62dcb125e273459b91dab94d36a2db61625bb6c6d9f656c34fe16edb26256c34d148a9c81962cf1625298118532233332334543caa3fc30a73455a41366f689065391a5f9b50f458878a599aae853cacc19eb34dab62cc86345357d8fb1a25facd162fccf3261aa3)
(br 186
(br 60 (k 5 11 0xad3748520aa115a42b249929452942bf33c22d4267b14b7a1e908c52950a224ad29546b3) (br 51 (k 6 14 0x6b22c9b2258e4993ead15a42a8426c9356b24cf1266d936399162950a225491a522b70b75291626d4222d5abf24248461638a5368c52950ab3) (br 33 (k 6 14 0xc92fcc521e908b333cbf2dc5bce52151921368e62b4cf2dcfe16e9b3ecdb4858e5509f29cbf2dd1622cfb519845094a448c54c99285) (br 24 (k 5 9 0x6494a349128b15a649126d15a2dd42629fc295928516e5398a5f8ad31d1291) (k 7 15 0x8926581484529424c85ba951949c7d569845f96e190c9529422514a31532508f453a142fccf2b53262a928c885648a13443a90ac923a56a6497a2702264a6b24c24d51d908bf2dd0f4845b9fc5f99e374d15ba8e72550a15b95a678556397e2b4a727ca34c8d1294ad31d12910ad32521518614858e384892846494a8545850adcad33c45b1cbf16e5fa25221f)))))
(br 195 (br 60 (k 6 8 0x3244f562bf2846497e3fab4529212453649942b733c9e93b90a6aa089924caead2abb847541516b3) (br 42 (k 6 15 0x10f16c95a5ec717e6796e911b649b267f0c52254e5087da9d9249847ac4892448d24c9921aa1256ad3857e46505374a123449afd6654d2f4ad8e276829c33952432a2449b256e8b) (br 33 (k 6 10 0x136b314ec536cc91c2bf0a1629622256e2dd9267a147f1623854ac70b336ca1324bf2dd162dd8e61) (br 24 (k 6 12 0xa718ea12b411a44accc7324bf459b45391a4914a568c2249fc44a322c59285086dce7237ab229cd2284a74c4b231d1291) (br 15 (k 5 8 0x1665b97e8b09b29cbf459b4369cc2c4d28c8a1449928510e4984ad4ec531cb72fd1691) (k 7 15 0x589b4629925b97e63852ac4c936c5894a9b29c70936bf368c72fc5f96e569844a29c38b14c914ac72fc5b97e611e831cfaad136539b4928b18a6395a6794e309fc5991a6494a5b9622dca514a9315c8c912a745a145297e678935b856482ce54953b144d94258afcc714a44add1691)))))) (br 69 (k 8 15 0x1394f4fb2de4e50753b073b13b5bd7b4e55d9aa635b15f3866a376435329ea9a064d4b7a286b56cdb4edb740e7226a70d4edf2f20eb395bbdb6e8789dd6e072b2925266a4d50d9793d82c9c9baa695a5e9389daa72b575314d527ad92f54cdb41f2e4d46498e31d8a4ed665f90ede4d53126b3726b274bd260b162a7c93324a115ac7192a30936298eb318a4695ab73584be728cb14ad2244658ab30d244a32b727244a32bf2ae51a1e90ad236b254fab2ae93b02ae92b4c5936057b4d55d49eb64d48c946879194d58e43b78c931ca32ccb7359354c5374bc90a6b274986dc64466aec094687a42c95388cd156f26b8157487adf3948449d6f4bd929c94153d618c912312324c9199393532519b790f5be72ae8f426519a2b025064eb7aba9c92487ade93aba909e4a08dd8ca1733bd) (k 6 12 0x294a127c52942bf14ab72b41c2d1589125094a568ad5f89b284a55b8b764a8c28666528b12d8c92c5464f64285)))))))
(br 129
(br 112
(k 7 12 0x894bc7335946b32c41469d2c4a5599064dd2f4ad36b70992944593eb1598ee1468bacd06a78b14d5194760e47b3c1251925e99224a5598b36393729a9ecac4f6d32f1415991f3958895ac4a55bb442be569aa6626e5e4bca127cd65b545574599260995e16d3562c5)
(br 142
(k 6 13 0xb332410c6b24d7e5795a0d6cbaaea3cad1763835927793ed929b17e638ad29593351734bd335f99e64a0e7f18e6793e37569599214bcbf57b147d84dd1cbf15e64cce56b7)
(br 87
(br 167 (k 6 14 0x4ad0726c24d36cb921a893b8c899ced2b4366abf1194d57eb12a23254750632d111e5f8484d621b06a3cec35e2d5b4d89b3d9214bcbf18d065ad26c510655a0ecf) (br 172 (k 5 9 0xc920cb711641b146296e9b23c41c579da5e5167e99a1abf142232996798ab3) (br 177 (k 5 7 0xe6b2b322cc6d9cd144dd654e68b69272b2a1a91) (br 182 (k 5 8 0x5f6723ca456928d3312b9ca925954d4d63225ebf4ad9345) (br 187 (k 4 7 0x486769fa6c5bd5b9da6686afd07) (br 192 (k 5 8 0x147535114d52f14756d36b39355f947314a54d5665460f3b) (k 7 15 0x18a6796e9118a5ba942d2b128632465693486dafd2b13a9b649194c9194d49ba57cf257995a6734528a9a859ced8a4dd2b4cd35506325bea44d95b1373b628db26e99a574518a679f6325be7c325454d933192978b19c8d345629215a533292a8ad2b0ad65aebeb290b45242a4d35418c96f952669794528ac9164790cf9dc67224bd2b3989dc64b7b2a1b8b)))))))
(br 72 (k 5 11 0x9d16499035b06ad8fe50a6d7e1429b25c9f1ed8a1427da8e9b5b99f3b) (br 67 (k 4 10 0x1424ed4abf0a520d7e4992e4f946c933cc7) (br 157 (br 62 (k 4 6 0x7f58a6c569a24dadc5896e4fb14cf) (k 8 15 0x9d1b4519356da7a97db42dec19ad5b1fd7e6489d5bd645b8c92b3494e46da8d3a36d1426c7f5f99e6489d13e8b2cc7b6285993a4094279142895ba942dd166d9463d850b2449519485b656a5ec50ce4facc19c5e18cd61b4db06cfebf1499ba56ada8eb74d954284634d84ea6d664b9b613a9b5b9566797c52844a6d6e2dd9226c7b2cd8a679a4509926898a3f96e13e559adbf5bc589926d9465596f471fd3673)) (k 4 8 0x509a4639a2590bf629f6508a225e2ec918a99)))))))
(br 125
(br 142 (k 6 12 0xe6998b79e8735fcac324872957e5699e292912b4c95b98ad10a76295613b52a3e7324d335f93314c8328d6edb23e26b37519274d4c599b1c5694a68834a74a5449494ad32b3) (br 127 (k 7 12 0x2e6a9ab7351b69eab6a9c9431d369acc4989a29acdc98a6f4f18a63d1c162c72cc58b458a46833b1cd15b94f4f5499accc4cd8e2ecc92b6c79f8a0cf487415a24f46b21ca386a6b271354cd662cd8a5188caa2db314d1648a9acc59aa699b456f3b) (br 147 (k 7 15 0x1d426d323a956a327f6324d330ea4c9567318e629f45f96251a44324795a559ae9934cd63a48932fd5958e7e4c54529567410b3b5afea489f23eb395a7f3b171ba863a1c632c2ab4eeb24ec55a7749d482cd62409e4b596732567121468758c934cc43a6663063b9ac699d7c99ced9335119265a22ccc521ca2b44c72467f05) (k 8 15 0x58c36ec7332beb6a6a92cfd3d0ba2fe6b2b27e9ecdc344db3193e19f575a44e99f45598db4e5370db354954622cab13a4f54545acc59ccc5f9355ba8d4a16e47c45b3d36b318d332f8495574da8ab32c65998c64a7e68a8d333488d3144f9fc5f966314c94292e4e8db1dc9f3f8c929cbf51a6ce626a9b0b61d54652adc6d8d658a0ac516259b3cfa0fe734cc14e8fd8cc69b28d0e156678db27c7f589cc6328c4fccd233b1622c656216768f8b14d4da26aad1b4dd435222c45fcec6d47c913989b122b74d4fa1473b47d3343842a6c64cd448add4b31))))
(br 109
(br 127 (k 7 15 0x12f4fc1a3195453510ac559b173b098ace777f23c9b0bb598a65184fb1535a9cdc4d53159898a6ec5326a6b1c1c31caf4d91e83ac626d0731cbb419514fc9d12e9a9e4852bcb4a4a98a6a97a1e9daed675b04293ac54d5663166f33) (br 135 (k 5 9 0x13b1a31f23c8341c224794e4999dacd630ab26567592568396731) (br 131 (k 5 10 0x449a21cea621ac63188d23e4ba6d673b136308c548cc49a9632ce771d) (k 7 15 0x20c534eca34cc4d4c50ce218e651a6e76b31662cd1a388a34dabc20ec63994659a67311363f98a99c7461d3f546b6526a64fe661565b9767313a29d76b318c9f8e6a31365b98a5d9f4398c651a1cb9ccc398c651a66919d9332bab6cfd51988a2993732cc59cec9a98a64cce3b1f))))
(br 149
(br 89 (br 87 (k 5 8 0x4ccbf1194cd7f2724f3d0a13151d93c852f0995f8824cc6d3c8991e65f17) (br 112 (k 5 10 0xa520c9f29c89264b114a508b14664e2c53d099a3afe0e8b27a124a158a5e9d2d250a32c7) (br 142 (k 4 9 0x731674a9bafa796445298a1eda4dd) (k 7 15 0x4e54926446a6a5a58a5b8979b5452bb212b2b1aa65a7069e86d58c1c58b4ac498a9ac5d362342756290a6cfb3b28a5254a9a84ea6ca8a929fa669aa2279ac935ba9494d49a916a293ab135899524b998ed9d1d174d67a1544145d114d49ad648ba6b45132a528a8c9cd7e0991f5165d90b956a4595618ca934556553296432707a10a9b509bb31)))) (k 8 14 0x344c709d629125f94ebb135464b76885fa753f6389f484c75dccc2fcb76883d8865587b3b8a7174cca75dd8c5f99e5b98e18a449dcad0ab274e631afca75dd4c5b98e15a474e140c5d0d31d76830bf14ca75d835ac62f8b13b9125f94ebb398bb45f0618a4495a5f94ebb18ea645d0741a2c49ea6c98bad4e3e8386396e735581c38749d2147d77533190715a2c97e62c5c5347d0d2aec631d0d17568d834f5771741d069b))
(br 153 (br 85 (k 3 5 0xc714a41cbf31dc2b3) (k 8 15 0x17e3e8af418a6839122bd5a6ec5c0cebf2b54a4c93a41b1c2658a4493f2756743d4e9f0b79d98b58d3b13a4b8bb25ec69dc7d0770a6245c9918ee19389bc9e3a24aa4a62bb5ec909ec9fac73b0509ad9f3d93e65d2e47d6d071763596290cddfe1079d8f6d12fc4c9c2bb25e5fd6d5eb30bf3758e4f95a24e83b8423eb64dc5f5da0eff294af59a4c5fa426e94e4f8938814696ea509d4de4ee111a93abc5d8f69d94e9bbfd66a3)) (br 89 (br 135 (k 2 2 0x15b22ea5) (k 7 15 0x2a262a9535149bf85069290a4b7facaae466d69ba6b2724f2f132569121624c99ccf1dc409325f4da3a1b49d515c31f1365794a9a89b1f563072b6838a53caa24e93f4d521578ae0e252a2c7b0da7916cbe4f5072248396d4eff)) (k 4 6 0x13f2bca98e62fc9b51c5c54c738ba2c539469f))))))))
  · exact (br 144
(br 60
(br 137
(br 87 (k 7 15 0xdb1ba368dd868fa24d0b33f3e16650d34a5266dd41ccfe595423255a6aca9ea3a29064a6c8328c936e8f63253d839351bc93678c5599ac4da1a5f8fa12a916290a469664c94233d625bd744d92a5f94228c9b24dba24d4a24e0f7321a81) (k 7 14 0x26ac531c9f284b717c35b2eb7926b316e59a950714a4ed2b4a5390ca2c4a548cd5ba181348fa2aacd0733ca59e8cf2ccff86a3b8714a5193e12a50b74a55b88eed59f07d50d74d120495314a559dd45b852cf49eb7462c743fd666e99f0d2a90d4f51d148a1264c93149110733e7a369bab135845e6a86a7add41ee61bd1b66add5950399))
(br 127
(br 93 (k 4 8 0x26ea541c23b2b20f334ed3252962b3) (br 133 (k 3 6 0x15ec53456723d07) (br 81 (k 0 0 0x0) (k 6 15 0xc706295c752c42f27e9befdab1a26296347099254a1a6a0ed99ad66a9cad4b13727b2b59cec14d494f4afcad3741d6733))))
(br 147 (k 6 14 0x8e94a391ed67731512956651cdd1f167430a12951f59ccc119a3ae2691047d21ab2a4b5921aa521b535984c9a2b38e8b350d3354d772b17e95a3e2fca123d2b47dba53c6ec7d2b9f99f0b) (br 142 (k 6 11 0xdb18a639565b91e5983fced335fc0c315364f98e5997e5584dd1d335bcac5997e558c55d9b70709541d5e2956e4fd075f8bf28cb76e84aabcab2dda30b) (br 172 (k 6 13 0x14d1769ab757d5952514f5ccbf50e16599b69ba56978c3aa34d26add81a6c26c8fa788cd3e5628d3f5f84ac8fa6b14bf294dd1ba9ab3c2ccbfa6a6a575356ecee061170b40e0eaf) (br 82 (k 5 7 0x12b41c12335468c5284b3a68c94e5356e9493267b3b) (br 157 (k 7 15 0x8cd34dd81a6ca34cd0b0badb10b47d2bc394da8a7e17f032ed334bc9ea4b2b42d5e69099349042ed368706ec0cbb18a4c9425fc2d1f4d88243e04176b3142974fc85a56dd4d9f40dab126549a6a7e67881abdba91) (k 5 14 0x33e074352cdd2ecdb2fd3f17e9f9bb334dd2f0cf819bb2b20707))))))))
(br 72
(br 168
(k 6 15 0x5942bd2a8120ab2e2414b0d5348d5f9566da065799e2fd8e5d9a44348d5f95e6798e5dd642898a19440d7e629461a828551e85a415594357da691a99)
(br 159
(br 109 (k 3 5 0x276579fe8d17f1d) (k 6 15 0x47ca31364eca647f1614d1fb389326e9e838c63990621aa69bb4f47d07a98629774f3456741f061a283c75454c6870b17e838bf4c51d375773324ea194364e16496672b))
(br 87
(br 76 (k 4 9 0x85a3a868e29391abf33c828fad1) (br 148 (k 4 7 0x5158a589b46297e5dc1c40d8a58a5c81a3acf) (br 156 (k 6 15 0x3150514d629428d1f489a6e99a5e8b95693a565db7481a4e7fa2640c34a692b2edba0e48186864145a692e67c0c81a8b0b2ed8a688a45b88162962689245894269) (k 7 13 0x18a509a2839f42d234344bf81976dd434a6a8a3ea3a6ea1a5f47d4346797e9398a5db7413c17276bf21d8a8d21a6ea86b21455d204b106d1151d1f4b114843b151a508bb6ed66d2590513690344cbb6e8a1469272de1a69))))
(br 51 (k 6 11 0x50b14589326dafcab2dc1b6bf529364f8418e681afccf55889926dd1f45d58913294975be1c5596e58e6449a666da2775) (br 69 (br 186 (k 3 5 0x10b2a72b44c93ca499) (br 204 (k 4 7 0x14a4ca531d2344ad1398c3495a0689a72dd) (br 222 (k 5 11 0x18e5da72948bf4cc2c8d0da3d94a678b22c49294932c50cf9c90334a533514a98a52b7) (br 195 (k 5 13 0x98a0e6e9b6a71baa327c53932a52166da06ab0dd41d4d5fac4c733cb7) (br 91 (k 2 2 0x29529) (k 6 15 0x2fcbb2c4153a7cc5354ee166da56818bf89862b747b33c93591275f8a55dce441d7e62a649da4f29)))))) (k 4 5 0x2c462963394a46296299))))))
(br 54
(br 159 (k 6 11 0xdb21d322654abf216cf17e4d94ebb0af2569a52a1ac513281083254bf37576499462fcaf475b6c904dcecafa69feb1) (br 87 (k 7 13 0x41c6523c9737446902c50d211685a1ac564a947129aa2a1a16465145493246952b442cd0b26ca767883acc9b5d88d49d9220f0b1c483a3498c9d195fa645994a4993141ca55f8b367881a3c42e86aa8d6cf315a2950a52ce989926287c819b65d8d44b33ca3a68974c4c52feba127132ec55a265dcadbab1) (k 6 15 0x2945f9565992e2657667036d999da629b17f133fd6244c3756242a6d8a468c50d2b15284da267fac48d295022cca527cab2ec41d36bf4c8a72eca32fd928b)))
(br 42
(br 66 (br 100 (k 5 8 0x20f5d0b1268fa62d351d14a15f4d5d6268eaba29616dd) (br 140 (k 4 6 0x2c45f93f68cf45d0822690268a34dd) (br 148 (k 4 7 0xaf5b98a63a844998a63a64b1) (br 52 (k 2 3 0x32a64b1) (br 212 (k 0 0 0x0) (k 6 15 0x21a6ea84c534440cca5941fc98e7565634a526e255d10b98c347d508db828d121ac4afd1a4145fa0b0d47444d6657a36b299)))))) (k 6 15 0x5996e8323d5e2fcc7439fea11927d2528c9c4c5344810b320672688e2344d224ca364a94465664191e6399253828c7b1951a82a7a98a1aaf146a55f8b34758a99))
(br 36
(br 66
(br 168 (k 5 8 0xdd5e464d644f68a99132389a2412ba9e99331192690c5648bf315331d) (br 159 (k 5 8 0xa2a4e264c998cf44ed17579ff4d15edd1273feb298c3427caf2fca336d92315331d) (br 195 (k 6 15 0x6ec4d27474ff12789a9642c9fa1a76518973765624d2b5995647559819b6af1363490e3e833e9f0324c6ea8cab36cb311b651330d27d5e1f232408d268907649623107d948d231532688b76496243) (k 6 13 0x113227310b34da272720eff15653c7494a32262bf11acf4c8d2464e26284ba2c5da7cdb648629327d434dd6888d40962af0cf5a5319e868abd314153d6e82ca84994c61a324712663b99))))
(br 30 (k 5 9 0x145105311f44c9a51d1565da1c19dfe8ecfc7fa3b51) (br 162 (br 76 (k 3 7 0x29d5e7fa268d3151d) (br 74 (k 3 5 0xa6a3b591c4d1) (k 5 15 0xdba387e82abcff44d428d1f4710a11051a2e9ba3ea3a38b1475204d1))) (k 5 8 0x7d314d1204ac9a2952651d131509a23a9024c87fa26691051a25))))
(br 30
(br 66 (br 168 (k 5 12 0x2944f50d474c94d8c52acc93990e52a6447532528e4b4902648ca389a44ed364f5ff19) (br 159 (k 5 9 0x374a29baa54f4a6a7aff257270c99ecc47fc344ad32648e31d) (k 7 15 0x20f8319493a628e94b2b3fc898b341dfe938c998a3a3249952898c4d4b28d3b4ac9daccab36d03c382de561a4ca53a6d1d14e8713250992ff0d264932a5e7a2c4f48d4caf2b4a5264a33990c5aa942829922949934a52376322c4c94a51918852a633d1f55d3751d1754f29b6513234c348775))) (k 7 12 0xff1fc2ccb789a3a2046932499528b72edfe16eff474349924c90298a94899fe528998ee97568b142628e2689024c88ea652b7513956459204c92654a294958e8c52edff3f102314bf4c8bf2dd9212b42d1a9ebfe3351))
(br 24
(k 7 14 0x14a9893d09b4d1f4dda2a843251a2e8ca388ea3e98ad1204464689a68a952b2464294a5426286943475649021ba40c652b750dd5754214ad1234176d2b1349592345d0bb5d1763495e52b742bcbb2dd8a52c75921ba4b91a16ab2c9184691c43245a3ea84b19493d1427d1748d3763285)
(br 66
(br 87
(br 88 (k 4 7 0x133454c4a518a7d29d5d) (br 64 (k 3 4 0xc92344d11a4c8d30d) (br 100 (k 4 9 0x14b134ac50c0d171bad110e51a7cbb1a2db) (k 6 15 0x5b9ba08b59168fb29464598acb034d5753d4750d4c4a55f89b29d9e9911a3e9a494a32711322dd4a4358ad1))))
(br 159 (k 6 9 0x5146929498cf498a4e7d0a59d869284c97fd344ed36284c952b749894a7fc3462991555054c8a52fca336d931d) (br 168 (k 5 11 0x4163a20b1d0a785cc61abcab246a65690dd939fe52b24939ff19) (br 186 (k 6 10 0xa52c4ae8a56ea3ac90c9a6a7a86a3a42cc545a64264c989a3b29226939bb1921a8e91d648a54349934a523763243) (br 204 (k 5 11 0xd123a4c61a3e91a995e48ea0b69163291ba83b246ec64438b67f8fe11a99464c928d1643) (br 33 (k 6 10 0x60c654acff1fe98a3a5291336cab42cb63fd07879462fcb72c4c9c3853a6d1d21cff1924ca979e8b) (br 69 (k 7 15 0x53a0e5f8c6419270b4eca32cc529ba83c4cdb40c266621669b44e4e132b31ecdb41dfe8e8b13249952eac16f2b19e6529d361eca74389dacd077f8a12c4c92654a20e418c6519270b2cc529ba83c4cdb40f0fcf) (k 4 5 0x20f83262652528ccacff))))))))
(br 186 (k 6 10 0x16e3fa845d9ba50a32c51c434b44811022274d374818ca545f9662949f2cd8a22657cc46986a3a99) (br 162 (k 7 15 0x2260dba3a0a8d1f4dd57a844f63271139469923a8ba6e8fa8e8e2c5344648d2be9ba8107d34aaa8e94725d9240af25646920672a529a82a3a081579fe89a34195353d376323891968850d64b29517e5998a20a4babc5d94262bfd1346a3a99) (k 7 15 0xb37fa6289d34348b264a530d374528ca3ac74034454345d169a21428d344d2388c5344fa40a3a0fc28c7ec95649720445a7e578d24b86513503391654a0bf2dd42409a4068e2594a814a0d2be9a34a3a4d15f0d235338d)))))))))))
(br 156
(br 60
(br 127
(k 7 13 0x1264b91a4492f49d190fb0f4953ab324426d6685ab42749959a16af26606b0be1e2da66b3958972cca5684dd535f685adc3851950d354cd4b898384a2384d699ace56465254ad33445137d845946ad2c616232ad6db1c465f6464b3c3d114356629afb2569dacd36bb)
(br 112
(br 158 (k 5 8 0x5742bcb7aea84bf02ea86ba3e91a529645995e45c97589474c91ad1) (br 130 (k 3 4 0x31c7da173f22717) (br 146 (k 3 5 0x529b468a343edf55d) (br 174 (k 4 7 0x1134fd1143c275635d53389a1f4d) (br 166 (k 5 11 0x5fced374bcbb4ac2dc7e5d4d62ac4d2913f63c7c8194768c2d0f) (k 6 15 0xa14643514a6d0b698ad0b6ac29ac8151d664b94a9f8b323ca13475a9d2da2aeb33e92e2ed2b5b59f7d))))))
(br 137 (k 8 15 0x2bc85a6a8cafc9f162c708d578af58b145797e6389d264a131d8a13ea13456edd1624693a508a1344b16391f2850d5f845adc7d56a246883455e45a448127499284db628c52dc892857e7b20a31c5ba769b2088b2f84c90505c085b91e3ba6ca124ca317caa28445e6ac1a0a813485ba74c528449a641c89f053e88114d68a64a157acc2b45f4ed7e5996f21c991673b62828cd53d4356e2da4693b1743502a51368192610d2653650a044cb449f40c935785bc514d8c626cd64fa0626d46ad24d8e26c8323440a6569294a114252a823da8c348e652b1d6614657b448115e39a7cc7123033ec58d4151acd62cf) (br 147 (k 6 11 0x14a4c95eb327c414a559ccc5d97e564a51f4acabc9294ab159a7b2b13f56cdd126b321ca5869354963e4ae32fb0a156d1223ea31cc9354e7e0dc514ed175292b47d9f0b) (br 157 (k 7 15 0x1666ec7d334bd2b3ed0343c99a3f0b0c58ba17252066da6a9592b85a5e29abf4ad438b8b31b7358fa5226b1f40c9aa87174a6ba0a55fa96acb15b723edb57e4a6ea0a9b14692ad29996717cb9afc8f26d2b50e2e82a5256d434a51713f81a8639cae16af) (k 5 10 0x287194150d4dd33445290e62d6a0da53381cad2f))))))
(br 54
(br 78 (br 98 (k 6 10 0x17d1a692262cc9721e8b192942bca52c88d34a44bea8aa688224a524891322f051768d34b842c8c2408598c892d1) (k 8 15 0x1193745136c971fe4bca39384d8fb45536265355d70acc59a9459aaca729a0a8a214899245ba26529aea4aad0a329b1336d66af08c8d246a045923246a6428ac5664485891a1bcaf4ec8d40912b345d36204992254e167272bc896eaec2cdfe48936224b32c62652826acc7d1668323c529769b415c2c7055a245110e559a49dab2b12b281103454d88bc9d222329ad34dd081415369aace262771749c6dc4d0b5782889aaa962592654abf)) (br 87 (k 6 11 0x8ba1a958936d88bc2c9b23606bf1a242d365694ecf09b1ee2629a8626d4341a664bd2727d334982c9ac4f126bf104b181b148ba1a4f9b6bb) (k 7 15 0x2b4dd2c434b14cf34494912294ab29cbf3993b42cab36cc63fca54190b498bf4ecb133cdb518a726cad374c72c48593153afe262fe068b105444bb6d8c586a066890d41482c9d1117e9bc5c31d5a628b12656f26ca35f94f1345d8c4451f7da2ea1893a528ba2c754ee1642c8350d25959b681cfc6291e6d92e6e9325f9365593e17ec733d6267)))
(br 48
(br 78 (k 8 15 0xb314257a3270adcaab1442d4a2951229489282dd48a223fcaf2cd4259052aeb8544852349c2310b7314872fe267f95e18edd1eca54888c88295acc8f12b5993ea72b5c3350acc4c7d112a505224b8566558591663e9250b2455e1255a29459a7e4b94ae1638591258ad114114470c642fce126a2209ae12fe33550af1f469444e15dd6611a591a54a4bd15254171a1a499119c2945a0aea616aa92acc4694a7b224974142947b25e8a82da6fa81) (k 7 12 0xa11454d58a2957e04ac5195022949733cc568a340d2a533d3f409a230acf0ee408d2a519ec2df66a19e8182ab4116ad9a8c53e85299e8d2c91f45da34d06763a2e818bf206af68b7444c62cc47da57275f855a2c7f99d8e689770d))
(br 42
(br 72 (br 93 (k 5 9 0x41946a1a671720414d4395a170d1124d94e9f14a3d9125f98adb) (k 7 15 0x519264fa842273114b2740e1a28441204ba2953abf3742249d6d92b45d03262db5fab41ed7e6e93eaf08b568a55f9bab112e5294e6e95e56b444b90d25c7d988a0c354521b4d0f49d528f640cfb6eb1440d5e3447756962cf)) (k 7 15 0xdd2b47d059a0afa829ba4692e89044c4c87bfd666d95ea114eaf8c6288ea82a04408d2e10b32c8be2ccd63b8fa3850644936569babb07dccca326d666e8b393889112812654a059598a252a0459a855ebf105465026e942c50371247fccc3ec3d660fa70acc8b36c874f836d3670acd46132b3528a53854e3755a1466d93d89acd5e2bca5224dd4fd7e4658ad1))
(br 36
(br 78 (br 104 (k 5 11 0x5a709d42bc41226e15992e9fa040a2e15997428c28a6cdd5998a7d24489) (br 154 (k 5 10 0x6294e509ec4bd3f4089b292afadcdb2bd4258acc97162dd) (br 64 (k 6 14 0x2842325fd5470ab369c6949666fa5252b40d5bb69174ad1fae8a4abaff5060a3fe4ab318a63a5c2da4141536438fa8911f2db19aaa4b3f) (br 44 (k 4 6 0x40c4c94258b74539762457e89136578fab3) (br 204 (k 5 9 0x7d3748d22542224dda48743e90e578891ecdd489c21744d1d562311a114491509126e98a45) (k 7 15 0x2bd424c8ad709a491132489f48194289105349ba15a690d555374a2468ba375222cc5d589421f4534a29144d24488c73148d245c23a95d18e910be7d4485395a62b84d21a4911d562311126e8b327c58c0cdb5b9133fce1638911758a45)))))) (br 162 (k 5 8 0x6e8f667a2c45a066d9a36308d6294e5f9a2206cf25d5a345baaf) (k 8 15 0xd1a691292a1a40ab42d21a40a6a8d15a451d46d8db60d26a19173fd461a3271a2e14c4ff188c51465dab6559b681cfec6898b136d0307d28cc458a24689ec89a06dd33d1644cdb414ab1126eafc629bab1338c529cbf34440d9e4bab42fcf69892f0d13e68b755f5d19e38527176ff9f8dd15350ca3939c27fcff320cf27384ffa887d126819133f5347b374cf45862a342d114651f50d1a2dd57e346da5616262cc4dd1eccf2dd164acdb0b12f9ba3d96e67a2ec61ec97374d1314cfa885b97f0343453a1a5ba04db3455e3d)))
(br 30
(k 8 15 0x7db1c81345174ed2b36d030dd5f9624c4dd1eca56299e5ba2c2957e689326798b510bf42d2581a2e22c972de1a2dd022267d434bf0cf89a1add689b6af1227088222cdb1665fb1c4514a6ecd4938dd8995e7fa8452a442cc456398a1f4ad3166ae110559892acd3f5b92e5297e81349a22b4c518e5fac418a929a4639f66a166b70d2c722862a103e86b8d59a7e4b8b3be97e810b34949740b442dcbf25d02689ba298c90331c2be9b4088218e9b348811045b9a5fe2c4ab136813e8a157acc07ebf3b9064794e315a2349621451721c9da2e43cd52540a9468942dd2c87091ab316620dc2c716642d4abf0209646952b15329d)
(br 24 (k 8 15 0x568ea891a4590fa2b4bf1d467a84dd344c51c8679baad19e829bac53488d3145d194b21f43eab5135d0ad314a515a52944229a2752047212e6794a0e85aad174dd349271166dab4a544d13750b214a524ad0b36f0e19f134151747d114a6c61a4dd0a529ba8688e4591a434ab468b755f45142209220b33eac441384750a42cc7b25edabea04a18c8dd1664794e56b84c508b2ac7b23dba56a443e84668a82acca56295a81348208fa46acc5791add05246a94829ba6908f6e8a723d4a91284b236c639a25b9672727a928bf49676a51464f94e56882add665358e68c4c28d771bc9b599b64958e68bfd129d) (br 18 (k 8 15 0x6da8c631a26d9cc2961a29475a68bb294c56e834b149946931294dd2255a8b14a5699e4f84488a68902ad234571d56e234dd2b58a2b4dd5899ca2ada23e93a3355d695abe8c52b57d82a4a29ca12b4b11163858eb310b415199d8912cca58993d93afc508b248a8a56ada6ea9a82b169231c9f45cb310b93a929b16e5898a3d88b1cd671324aff0d24cb86ba05fdb52531542208a2176916e9a4384d225d3f40853191ba5994229502599a8511664ba0491102488ea9909b5990e48851528916e9645f9fe59a25a29d) (br 78 (br 68 (k 6 11 0xbb18e8b93e689672722e34549958d1928810fd3d4964ea516e26d4a5193e5395a0fa34adc9b295665553d2334d639a31317726cc7599b62cc9b5d9a2ff) (br 44 (k 7 13 0x10331c8995e7fb74278d2458632dcc510245c9ce62dcc53e87d1a2a30d25086e33b1d362047d0dc69264a157acc378d1625063b8911489139a8e3e8453489b375623150b4c9171a3550671062e8d5044d545234520c86a9294502a5) (br 76 (k 6 15 0x1a4464dd3485a1f4821a922468a222d2475119144fa489813ab442b4dd3144534d746894e5f815a0941bea3228aba25e0a81) (k 7 14 0x26a31c8aa11049106148214435104fab325cb698f3f40844d2f4156631e7e4ba05c21d45992e815887d0b4351347550c645f82a829ba37505ae8bf5f4dd9a852535598b7114c56ec4cff2bd42037a498e5183ab318f3f25c444a35992f5d12f52d669f92ebecd5c211628b74a54883794208345468a2a36ba92a0a458ceb31427b25c1371746a950269)))) (br 162 (k 6 11 0x14adb262284d152a9a2e95a164696ea2c4081ca2c99344fa2e9bb750dd33e2681a528292985a3e88d8c458c529d023153e6d9a219e98a04695689f345baaf) (k 8 15 0x2dcbf17e9b24cab36c7f8bf1b7ab16d03aeef44451f7d8c73451785a566da073f1a26d98e1589e2b4ab2c463a84cf6317e6d8db28cc7ae8bf314cf510f65290d2b51267a9a6e9174acdb40d3115a891427b17681b74cfaea2c56a9a6e91a3e88127cdb344ad0f69892f0d13e68b76baaf11abeacab6a4a82a9a3fd13869ba3e93b4acdb1b689a069f99c6d8e61589e2acb72c4cf63146a198e33d442fccf2ecb7468ca22a1a3e8dd2255a8b22e1d4450b4ad3750d1ca22948dd3485fa34451f4b2afaee94639024f9a28ba566d8a52c4bf16e5093e5297efb18e4faac9894aac9fedb33875344c52267d174a50399894a44ab489b7516414689f44bc3468b755f75)))))))))))
(br 162
(br 72
(br 76 (k 7 14 0x49c41d7e539a35507a6792f7d18a57b7444d1f49c62c3f3a314dd5346d42849d5a6ee66ca0ddcc964939b46eada81dc87dc9f5221ec526d6d384591c26dbcd0418b41cc8dda4cc4569ba5390b3ed1326670c5cdb5f9a30508e6893e416b2a39262bdb729) (br 148 (br 147 (k 3 4 0x27ec727cd1) (k 6 15 0xba99caf0f69d41c45d2f6da66958db6456923505859f73f0569a3134bc87579b6519565b98e2b541589074fd7f03176898ad22e630f)) (br 164 (k 8 14 0x4449dc2cfb4ac989fe83a168ba5641e273321642d1744e6a4ad0b8e90b88c9c8586298edd5f5558e92f476230307b3757e4c4975b99e36c8b5d85123a98b74a11770534864a895e98a22415314467e27ec71c3173464e475118186d93ebb2c4899b658b1498afcd1248a42bcad629565886ecfd275d92b4c56e6888e8f4a13748d19f05348e44c55e4ac95c767e2bc5519c9d61d3f93857ac69faf6bf2c4b731e0659) (k 8 14 0x551a26da746dabc8ea0e85a2292c0d0f1ba578f6c3c9c8e91da3a0b3f24a888ad495114693f11c73d2b2218e2e95b3549542344149a3356e889b1cdb8290f44d312bac70fb95cfc4c5435d9812861689c5c4767e87b6c474dd578c523cfb338cf2dd16b1850a5585a8c0cd1b498525418e818a5bb351b68bc1531dc92f47c6ec9d254450524e3464a3755d98a2369d49a41ba811b46ea549fd763a87a62688529c31f44caac7487d052512a6d8dd2c926b379))))
(br 54
(br 66 (k 8 14 0xab33c52b1c70b1470a9a52ac4c918a5894a648c49da9e708b1818c52acc9878990c4a52c4c9162629933b176629925897c649d67e314c92c499ba90c2c49f2962644e567da163751dba9532570b36c5b63288bee7e374b30a5386d3bd1c363878e1296068b0395894a6489b42ce11a259e053267256858db2ccd1999174d53b4fd2b166bb2ad0b93833d324a9622fcdd649246292a5296369141a69ba8e98606af) (br 100 (k 6 11 0x85abc4cd0fa6ad21f6b63dc4c8ca22ff095a9c952fcd19fc749707725d1317caf62906478d1539474757ea5) (br 76 (k 5 8 0xcc864492bc0ca9e4f9c230b1c568b2388fa53aec6d88d5794abf) (br 44 (k 5 9 0x24e5794abf31c5f9035889351cdb446522d2168422937519236b2d1) (k 7 15 0x6e98a5fa04146aca0abb08baccaf29e26c513624ad230afd022ece138c6426cc72fe32b1089accbf206b18c88118581ac91ad104d8c7238496291a23443b14628111d40da5b12267f95e8e91a68984718c85d98a828e319708a4444611c4238fa7097e62925a2124e12bd63291ba29d7e5d89b6385995a8fafcc7588b32b44ab15c269)))))
(br 48
(br 78 (br 76 (k 5 7 0x49ce115e1c4c552b5a590a52cdc4598db538a55f8a56e95a81) (br 100 (k 5 7 0x1a2509ec7f95edd18a46a1629caaa3a9443db649a0697) (k 7 15 0x872be2651a0a5fa0418a222fcc7899fe438a7315c2191c428cff1ff13598b331ca7254876295e5fb44a10b341cdd415022cd0788919234438c681416b23894259057b4440ab27d21c711a262b84a18c92415e89cd495ac859a0e3dc64972350537502528af1ba52a06f22a66da5654cdb9d90e82a2e81b48c518f691058cde5c2690ad1a4878989aa4ed12dcbb57a3a31cbb2ddc329))) (k 6 13 0xb3294953442053d5789eabe26204d14d5fe3246952a345d1f4294692bd328c85959571204d164a52dd20a3e959145418c8d2948a514add6488d5c4954cd345794a29cc54c8e264c743451a2ea3ae1))
(br 42
(br 78 (br 168 (k 6 10 0x105374713444768246a0a99127476829e91a82d64509c24c9a414edb42d2e3d94a6eb24166839babf28d0540911416922fcff21ca33eda319) (br 192 (k 7 14 0x89a86b34ecbb42c7b216a50db9daa6a19257d870b1e173f06ea0e43c4cff474a5387323455e2c46920a99baccc8ea4a8c838732b356d4d41ca537470cfeae2bca5b68688d2b3234dd314c92dcf6464c92649f03) (br 36 (k 7 12 0x10737441d3b1f51dbd8ba70d8cbd8ba45d0b579257fa3a315c33f0b3232ddde92b42e7f2728294ae241c7b16e9708e428ba4facce1d0858964d12643d92ec92569fa6b19de8e1524992e2c9464a25652952464c65bb99252a4a322e329525199fa1fb1) (br 204 (br 76 (k 3 5 0x18b4118a5132505) (k 6 15 0x3ab69ba628fa92a04408b3314bfbaadabeb45350cc64508534956408e4f8656643e0e10f133fcaf6e94a2c6922c48d1c4a1948a1465491c4025909b3fcaf6e8f64b94ac9)) (k 4 6 0x99b25a9267191c3292530f))))) (k 7 14 0x162c9464284521c8b2284d1204b1ac8dd4747d15e8d6493d5b4c51f44d344814ce64266062c4999f89fd75714d6b28c86297ea1204d128246a65191bac92c7320b268902991a4c946762490db4d592689c2588c9384b13481c8b2a11c469384b194a320b2689f42d23533810a1408e24c8d23754d23592b88c9374c568a6b51))
(br 36
(br 78 (br 112 (k 5 8 0x2cc9f16303111465661c4f6bb0b14649928c4ca0566d120e4ca5ec5) (k 8 15 0x45adcbb3242c4995997cd124a2dd072b4344992dd3eb389827d67139394d41c993463a7d21613d5994655b44db102689b64753c2048d2656641a7e662345fa0e59dec2356641e9c519ba4717f4f095629629f2de062565daccdd1ee4eaf1625585f1ecfb3757641cdd5fa1c5f96e17576389176492b589a237507192949a2588a232519d09bb9122e8886ee656389a3b7b1992c4c989a3a5d0dd64a934f8188bb7456488d25023892b5894968acc8b9ee4e9b)) (k 7 13 0x2ccdd4c4cf4746ea3a70c0c708bf2acb121d1d386062ce67630db899c233e4f8712b1a2509933b4da6249d117f8c52645fb263a475c33f192374732353234919324998e8469babb344ab439c3512568589f36c50accd19994d5744ca353d474dd2c6064d53b4fc8ca3b2b2ecab42e4eaf))
(br 30
(br 168 (k 6 12 0x27a6e8a2953448116e5794ac90e425532324a12350268c64688e2629a42dd022fc412b4bb314d20525da6c4092aaf388bb315c2688b314abf315321a27b53481a5cdd13268a95929d) (br 180 (k 7 15 0x6291a10872c91442bd422858b2946446a3a711a44f5115354a94a323892a62b448c8d25291a81071464c90e4959e89a2ea9ab10d2e101f5668392e6ea0495a165d8a2b11024a9622cc933eda27122ea18c82dce6a78ba8118e15e3eaccdd409c44393657a8429dfe5793652b44b2314c717629d7e4ed6e810af2c8b331d0545d027111995ac48b98e62b84d2374a54741888e8790ba7874c5235929d) (br 204 (br 78 (br 76 (k 3 4 0x10b3147118ae1) (br 100 (k 4 7 0x7b1367f95e3eb7497162a5) (br 44 (k 5 13 0xb1174711baa114a2ea041037d1369295f8558566839bb1909b519f7790a5408e218d246eca401) (k 5 15 0x731f5666e95a539765fa04899fe939c2b122693a3a7f9c2d117e6298ea10cc6559)))) (k 6 13 0x28c8ea32bcab22ca52648e1518a316c873f0a13fd2b0e67a708ba26c87294ff6ea3a671c242cdb44d8e51a068b0b2374c54748d8c8dd2959231)) (k 5 10 0x1a9685b9475254453113a2870ab09a3191925891b29135518fe638ba41e9f49))))
(br 24
(br 78 (k 8 15 0x451345d104512c4e16c41ba4badcaf3142bd666eafd02374a20bf38864416880cb44c72fc41cff89a17695889531cbf3154319047598dd5f98e1363995eb315e7fc1cdd5094a2bce24445141cdd166839bb8109b21d133fd1b596c436eb3690af1f566839bb296896446a0a6e8bf31cb72b632234dd41762464a53743fafcc75884a9471931cc5709a47d92626cff2bdba2bcc73d8db26d0324d2e1a4510be538fd4725d4ac9) (k 6 11 0xd108d296d2234c5689c2589a45a48d5469a9e9ba0af62a04591c63b1915d29a9e9ba590fa29508d2575a21f45d58ca45b95e52962c9))
(br 18
(br 168 (k 6 11 0x192388c96e89a951ba26b448e89a2eada814d43fcaf40a92389191bc8d4143155e93a84d2709a231452afd3212e810d48d1d469175929d) (k 8 15 0x2edba1691a2ecfc6e85a2e864345ba168ba46a2c6e8bb752bc81834942c94a51934468a644a8ffaea0a591fe93a3a465594a4997094a199f838c6559285292c4d10bac9266ea2949d8fbb9ab6c1aa6a19b685cff0e9d0d226ada6891a4a872709425881caba68b742d1748d6485098a34d74e1344b19484a8e31d5b53d3748d344b18c92b5251725440b44509626891729ad18c882a04c528692590e270943290b353d024a8a16d8a18b8b32551736d62166c542cbb45dc2690a56d93e688812549f3458a46b253b69))
(br 12
(br 78
(br 168
(k 6 11 0x2557d292bca85051c450a0a8120b590a517c628a226a1ce1a09ba2fe0a9912e6e94ac909b474ff408e2509a319)
(br 192
(k 6 12 0x374529ba3d9fcc70c750d663d9769d94a85c9c50962948a5649321447168870c652932428a16629c2388ea99ccccc1a529265c27f94a36c82bed0b1b85d53c9f3858e2ccdd295473f14a28e7f87)
(br 216 (k 5 9 0x3fd62709431912e6e94ac911338a3a70ca4268ea1688a99105284e1348d18c8d19489b3159369) (br 204 (br 76 (k 4 7 0x14f2268e9f45d992629cc40a1c388de39a94e1) (br 100 (k 4 6 0x4d9fedd1427b25c208baa5) (br 148 (k 3 5 0x136b113671474e1) (br 164 (k 5 12 0x113414a33e8e2148ba22a0411502d12842cd07374a54087d294e259) (br 140 (k 6 15 0x135039944fa10e17d3641429133fc3a1f49b14e4da14522fcea2dc7f26c8a21cba810ff18e9b1f566838ff6e9645b97644cc75897e7113b89a4e8e9fed11fe93a844a9621744d51a0ae1) (k 4 6 0xa481102dd414b110ea1)))))) (k 7 14 0x20a692541486a1a58ab6a045113f45cb226d2a7108e39a9ea118e8bb8483a4a88b44708e2509a3492568b99d9f93f45d1dc28a1a48289c2b324ca32acfb68c64709271c4e168ca4409a253c9f0e8db2549f3458ac9)))))
(br 168 (k 5 8 0xdd0b53d12a40c742eb2426d6d408e2689431923a389a269) (br 192 (k 5 7 0x39474529ba2ea3b3f12a68dd42d94644cdb42e1e8b) (k 7 15 0x204a10e4c94a46ea7aa6a3b6323a325ba14a36c867353c5d3848e9c2474a53843f03b1e646896619e1f870ae5f94a23b195e45fa65293248c8d294993691b8fb2cd8e204c9264b1294b61925894ab7192cccec75284ce23a70a64591632923ac91022c94264a5369d88589933b1625f2dc75284873f2166364e8989320cb314b132d92751852a3a4f9c25b819133fca53861e8b))))
(br 168 (k 7 15 0xd10a540919228ea374a216a7a144529ba810a3718e91a991c44ca6a390950e4d16e85a4685bb14a1114a52eb24628e13252a5a6e29a882b453546870a55352e9a426caf3fd5941441d7eaca0b1d408e22cc7b1bc97235050c57f95ea1294838bb316d2bcb84d24745295e70a044095a638ea5f9145f90e519b6d14c88e9ec68d3481a5cdd295929d) (br 180 (br 78 (k 7 15 0x23a81384d117e0e8899f635689c4295073750f40826c7d40accdd535078c93f1033327d1731c7f43ce218f0f444959f71968857acd07375425909b2bc7d2c8e215e4d964511f5a28e9c32918a6386da568b9cc63e44134c68bdec4392e5d0c682d3d0231c9516663a0a8ba04e22ba40db44f3fc63cad6222283acd1731dc269097294a218e8b97e569ba452268ea54d240857b74a3a94b2c9) (k 7 13 0xb32170f1c22953b4c4ff474e19991d38607631a21487240dd4384b1348a52c472508399489b234a514aa1344b2475922c4a52dc70a84873f2169380e0fa262cd3f2d8db44d4614a7096e063fca538470d8e1e8b0592049f9c36f818a12c44689a811b6c938666294b132546af)) (k 7 14 0x708991c4e12c4b6688fb42c6e3751d63cfc23a990e57911d4c8e270963294645db267f9903a9a9a3750b687a2c2ccd199abc529533ed0b9f85fa644b8f6c9206691c24c8db64dd6664fc2ce6489bfc9390b571ed8e42cdb40d2761cfe9d))))))))))))
(br 168
(br 66
(k 7 13 0x11d2167dd5c859f6a323a70b1c42e769591742dc24ad054d5fe20499324898e8af8cccc4ccb331e568ba168fd2c45e7a3ed2b8ca2216652cad5d4fe3a474c99ac9c4ac449931d4d94a579c3030575672b42c4f55546566d136d357f8b3264a720535344c9529c30f095294d1b48dd3146ea045f85a53914d14c898c354d3740c4674ac751291)
(br 60
(br 78 (k 8 15 0x23a97a333b50c8ca3f2b26b0b11942dfe70bec5342fcfc972bcb38ea764ed4a4acd141d0b16668c75fe2cd072245ba1657a54d122ec570ccc42c52cce3a1665dcccfb42dc29d9ff4b0a359a2e9aaae488579c252ace6627cc711d466662498eb30922cd8e48a6c52966ab959192d31d375f61a2891ecdd2961727029ab69055b958d26daccbb7f94a70c3c28cbbb1c9121e3a23ac52ccdd52859c753b28c915784fd078ea1e88de489565c303) (k 7 12 0x11d4ee3e9ac2ca19fe50e172b23a9aa22db3ec9d93f2954d37489265698eccc1cd434cc5d9a25b98e560dc6b4ecb9abea5d24991436985889375f72717662c3c525594d45298a2956e3d26aa49541a511bcab2a4d763a292b4c75175050f9d8c7315c303))
(br 48
(k 7 15 0xff16727474a53842cdfe14e6edc481528817088eaccbf68a2452a3a36ca340d27578c747481345fec910b28d27147035792b43dff192328e9029909d2b50d50a3a4360a4691d4954d6145357e63c34d1b4935dc94d43752274d120535c48d1436f223a56b526ea548e8ab991770d3445f95a6ea0668e251220634c353291)
(br 42
(k 7 15 0x42cfb1fe6da167da8c529c2c70ff20b1d448e14eca53fe924c8ff475922be33330a4a32b39985f90f3395882a32b34fcdd7d8d145e172711d4d91d528c956469103192655e42d1170c0c2b28caccdb2ed957f8a6a24c92654a70c3c0e9a2435274cd03a4840e1ab6aba5f63a4360b49348a14146e8a137505868b768a26b203d4bd7d19581ccab2a4c749d21a4ec148d5353291)
(br 36
(br 78 (k 7 15 0x47d3585a7650e5611931c7f439a28925e671d2168babc8391195a161a3338e90b8c91d4ae96ff23e83a3a13559947338ba16e113328d1224ca39f90b3edba26c692bc88a3ee159c9c4667613644cfc64d35078e93d1a52f2655970c0c1a4877f92270a0f0f) (k 7 14 0x11ae13fd1d49d03256859b681a2c4a9a233cc521b0349d33a4ab2374ad43549565121fe651d4452048d4c89468a6a8698d435124ca1fbd20a475054351f4dd274cc93cc692444ad3844a88b19cbaa685a5095a6ee245692a829bb594488199475235335d12f23a98a1b3f25f034ce92ac8ad374a7344cf31453abd323d))
(br 78 (br 140 (k 5 7 0x31c63c0cb4ccd0f13f7da6647657272668593b81a4e51abc639463f92b3461eff) (br 76 (k 5 7 0x24f55534938e18bcf440c15492926893f41d031d) (br 100 (k 5 9 0x51a0699c750f11228e7e6ec9c5b976ff06999946af112468c529cd2a5) (br 164 (k 5 10 0x13f8b852c5d2f93cf51f5548fc142ced242cb35cd434ed2b9fa071d22e8fa3a2964f35) (br 68 (k 7 15 0x13395a1ea7374a124e389c25bab4176e12966687acc3ecb3939c216656e263ac71338e8b345e4ebf11d5f94e14a3193670d048d59b448eab24752540d593752a22925408a7071529367091ab368ee449d179ea9a82a2249ca592893945058eea48292b49d179e927928b329412aaec17133f41e3b991fe9fa0e4ae162671d3862e88863bfe4a42caac449fc764e45cdb2dcb3878b32fda369) (k 5 9 0x8d4143fd6d929275c63aa6a7b690c77fa4ea11718ea22e1)))))) (br 68 (k 6 14 0x10324c206bf4588b6e84a8cadd18aac9f0baa69baa10db40d7ea50dd9fa9c1fc7149d8ead33c4ad0f36d038686722cba22c8324d0356adc262955250dba8515645d196babb) (k 7 15 0x56a848e943a515b911b686c1488a1a8d11d494a14152ac290b36d0f40e1a68da45a63a9888d9aee48194db4ea44451a476d38910d346d3791baa68691033284599505348ab3ab44452063a4692b3ec98c9d0f40e1a990b49a63a88a1a23a46aeaaea1a694be4e1079aaba699982d256e94d2aec75354360749))))))))
(br 135 (k 6 10 0x4ac8f2cc4a543a683eadcc79e85bb747b25224acd079ac4c2873d95a9a889439289dacd0b938b35dd4d9abfc9aa0ee1) (br 129 (k 7 14 0x29a83993251079290b95935525414f62f3b05c74a796049164541a68b3afcc59f8ad2bcab83879524694a489265671d1294ad1d31d36a18bf2bd1a126b356d6e29aaa93f293758a29b5922ea79a45093eaaca66b1311d59894a568ea22b312e8bac58e26b1315b1d5b8794d5592558ae1) (br 147 (k 7 13 0x5f97628689da58e4f95b44e5668a248f96b89a764a5f6526b64a4386b2b0a92949e4ccaae998c492e070a25317565495050522f252ab11069408b744c76d2b321659a2e45c993268242d1fa493328c4fa82b342d5544e22226d145e521a3293266add15b53d1f85892a7a8face56a190b50df73f) (br 165 (k 6 10 0x216a1a565a4c759c74af22ee13fc534972ce3a1ecb38985891263c4d0b0b3315771741dc21123ac75ff33) (br 153 (br 112 (br 139 (k 3 4 0x2cd0b13b5998abb) (k 5 15 0x1a23d56c6925566569622bf2b5b8b74489363c4c2ccad2c4b724ca331e26ff42d07)) (k 6 11 0x85d3c3156db4ab236cb394863a92b79e93d888415b4a0d64be9a5299ac4c5b8539a2892166da6a6a3ed2e4d4d1314a1c2d179f8b74d4ab2bd671d14d89a6a8890b41d05928449a24cdc4951fe3aff)) (k 6 11 0x10750c9dc75290c550cb78e9c32b256a9c4431e52a1a6a58d9350e570b2771724afb13b174732254fc689acef622a651ced224ad8f1f))))))))))
  · exact (br 127
(br 144
(br 159
(br 89 (br 153 (k 4 5 0x8e8f495a0e5323a950ef2f) (br 169 (k 4 7 0x5352d4dcb794efb1369baeccb1f73b) (k 6 15 0xb6dccc5b2c2663a25a99a6a522654a29529549632b2e647656db2f6c5b86b5b46b98de6393b5cd2b4654e0d8a72189131c972b8a6a5a992349f5d8a6d849b464a6dcd26fb))) (br 153 (k 5 10 0xa931c4ad074a91db890729a5ebb09f7da4c4ae5a8ec2cb8a5629a5edb) (br 73 (k 6 11 0x2f3bcbc4bd1a41ca6d3d37a9b6cbb21a3eadaa690d536e64352dd9b46536964347d2352d536a6fb3163ed19b3a0e41ea70b) (k 7 15 0x10b152cb0a595b6c658a721a5254d27ca98eaee564adb61364faeca77da977321614c8353d9610629d3db60539db2c8336ee610c585bb2f85f27ee62988ea7aec5729eaac2c5c6c2c5af292925aaae6a77d97136e6e32e0f53))))
(br 150 (br 100 (k 6 11 0x14f4ae62bb8bba692f5314e529624f90a5b8a96596b130432ee56a58972c4b72d46b89b0c8397689a1653d134ddb733) (br 88 (k 5 8 0x136a931ca2c1d6928a46ad29708a828baaa6cb310874d461c1552525693ca4aa5) (br 76 (k 6 15 0x1134ae3ab320aa9aeb310b38ec1c1e63a2aa948eaa4c2d2459a624760e64d6d544b74154b89684c4dc51912a3fa5e1346505a469843095454924baa17128cd3459a0f29) (k 6 14 0x46a951d4d483ca5491074c4b31163a2ce6a4a69a5358982899a26871d53b276afcd416a1b050ea82dd440b42b8a0a350a9b2c9f69ee2d080d58465c4a92b486b4d52aa519)))) (br 168 (k 6 12 0x1054d42325d564a5a2895a667db2491928995a5192a60a9ad345b60aa2aca26479a68799a9923254a8d13152656a5aae18659cae8e9a8fb52e5e4ad4f99c7429a992a4a595a4a4166f0d) (br 186 (k 6 11 0x26287c15254d545098b251992a523ee0a5e589565294666b5d20b8d2523ee0a133338a905465594a66b4d050a66b2b88eab292b4be9a44d0b94894bee0b0d) (k 7 15 0x4d453e4ab8db4296965c69e42e8ea4c7492ac295a530d4646d9064992b6197f8992b838a79868ea932b28f0b25e85bed1310b4ad36659194ad6689ceca6aee83d2cf232529464928e2b089132529a69054a61a8e9e46231c9f15236a94b12dc97a5630e965754d9d9e486535774553141ca6aee8aa0e2cd13989079494d9d9e4ab87)))))
(br 138
(br 109 (k 7 14 0x8130cbb2628e94a488a730c48accbbac9a44cd31475222ec724cd1d4b4b34907b4694a23492a9452a0b715651d409e42b66e4d67697903190a7274bb2b4a521a3bd0511979375342ad051196896d057156511988fb4dc2752d59a6e539dc5d994ad99a64295364f8fe4b9864cc7f25d4e41d335db24ae8974b4ae91a969442daf871494ad1e485246761f4ad2349121532b1) (br 134 (k 4 7 0x564504c997a6e3265a5266b13) (br 99 (k 5 8 0x564d28ccd5311332f26a9fa8e92bec1ad66419264152f5da2733) (br 89 (k 6 15 0x414a9cbc1326b2ed5ab0856a6458d2535b9953cb94954f162c66e24b3f4d60f3330c58b2c4dd1926699828994652a2fa56a449758bec98a5a83891624b14666a4669313) (k 6 10 0xbbacb0682906499633332c9b8b758e762ed079989b8991354c9b2ed863ed3b26ccb26650aec9dc653f35)))))
(br 150
(br 84
(br 97 (k 5 13 0xa995a8ca6ea7c4d63326b1ad66dd0cbb2274b167332664d9764b9672b1b65dac699a5707) (br 89 (k 6 12 0x1131dd071363bc45192565690a4d9623d8db1ecfb2ed264ed4b651324796244d264ad1144d0752b2c7d92a89a570d1054c8ea408fab5) (br 93 (k 5 7 0xa73ed0725697a168325686a1f531f693083296567da0f33) (k 8 15 0x20e4b93e52c2c899ecc716214a83a7c5292ec789a760975398f1320d4395a6c4fc7b25ca541a0e2162fcfc999339f9ec95a9e56cc49713f07538c9da44b44489d4ca19fc26f5367cdaab8ffab04753e26a18ad4b43d3612e3d8bea1a0c4712f89a16c5a56a1a969b63b6c3e9364452b4ed054344fc667e2769f264c752bec1629b0eea7a765f9882fb6c499372f2c67e44c8311f633d851626a9a7c4d8ca3ca4c835289ac4c89a4e0ecb))))
(br 100 (k 6 10 0x6194e4fa1652d7665cac659864bd770d097539865295a30ccb2c4ad3c97625d07136a530c83ab441a0ebb4e89b2ed0adb) (br 88 (k 6 9 0x4bca46912f1920e92a168c9667912624d66c7031479262cd0725e523c888acab4d16324ca1465986b5) (br 60 (k 7 12 0xee7db1d53167494ac85a528cb32296e2db0a739b7a8cb2231e9e2356a952625e54abeae294c344cad24350720ab334b7a1b4aa5a51912f59a0f61264ad8e83692f4153a46c95612b54921a995284529549264a4af24cdc45690b654766281) (br 90 (k 5 9 0x11d11ac493f8ea548ea7e4ba0e874bc4756698a0e9fc149fa969793f43ca569) (br 54 (k 5 8 0x8a4694a274c72ee0a9a9a44b96641d5b2915a46a6b19) (br 48 (k 5 10 0x4fcb35d44aa1a995a44acb34344943d321a459b48a2a1e818ca7471) (k 7 15 0x838c431d0d428a523421c8e2d91a8534da48392e348e48e91d42842da4d25912b3895b4910a4748ea16d2216a31910a4a88d25e2dd8ea28fe9dc0842acc9716637a95074c6a2992a24a8f4948e68689f2dd3216686ca5191665b986994e8b713a4c98e2d8e6b33489d38924c091147485417320b3991a44921a999497526692222992b63255))))))))
(br 135
(k 7 12 0x81414993242a9929709a9e549265195989aa1b491e4993254a98d442b54d436ea25eb3b1aa225c94a9288a324a51346532b309b64932a54e8812c44eca499151275664bc64c942d1494a622755d525294c61a4c66a29461996529676309b4b8995992f4454a9da291925e98a6b4d25e98adb055750da8aa45d4c92a49aa0a2ee1a795466211a79222992a566b5)
(br 162
(br 159 (br 88 (k 4 6 0x2530b0ee46ad254c6511) (br 151 (k 5 9 0x132b2992accacb99492c6d9aa36961e5699c745cd537da6711) (k 7 15 0x16314e569bab6839269d89320c5dd8c63d0df631c9f6588d4456632cbb2ccd76723a95a1a19246cad354cd114752b5914d325410a68ce18a352254cd63299a622baa6da456adaaea9afb94931889191a54928729274c9222a98e8409a5792d27da23293264adb))) (k 6 13 0x4a51d4949ac45070c72dcb3898639671394a564ad778592b4d63a83d8c8ea268391d4452541d3b992565253553d2b8984eadb494d55388a0e92dd495a629292b4d63b51))
(br 168 (k 6 10 0x2b2a5cad0541d350f264c94166fb50ccb36e4b190979b6b364c659b77350e5650e971d0652bb4f41e2695a6236ca59b6afa9f2b4d436e573f8e88112282943592d46d89153e0a839e46db264b33) (br 90 (k 6 12 0x12b2b62a56683cd4948576529abeca0cae1a83843ca52b2353388931255355561625e4dcad4332d0b8ecfc21b2941c86acb11555054767f4b) (br 165 (k 4 6 0x4d414a9d54c749590d4d4b4c74b490d533f) (br 174 (k 6 15 0x9ac4d314ac59a631d18e4a9b664c9431d0e4a9256d848c95194760a4c9920c7635579aa6eb4c650d4c53b4ccb39672b475533f) (k 4 6 0x13f53513464959334bd059fc7497a0b0d))))))))))
(br 97
(br 78
(br 129
(br 84 (k 6 10 0xad12eada6c4dd3c535364594b372b64acac444f64591c11db64d51d2e8f24752b072263c92ab30a53f916bf) (br 80 (k 5 9 0x192bf16e7b13525240a23455f96b0712f8bc5497) (br 100 (k 4 8 0x898fe4da0ead20ebf17ea515b4da565f92eb7) (k 7 15 0x8d294294b28113544503391354750256c644684da3220b265fa5eb315a5a9b70725d03291190f48d5995a528ad295026906d4694a1255109339164529a5027105ac5d294b51d295027911e95a9644cbf4582351639accd66d8a5acca536cf699))))
(br 135
(k 7 15 0x1859248a0aad106a90411f482da5522a5425aa5c96882152db4d90245a4a136a922c912066a53c9b8689720c9b23e564ad438ba9497a224452a8289b2b4b72edb625a97c4ccb58c9acae1a4ae2f1508cae3454950d4548d2529dcd4a54450211694a0aad113a6cad194c82aae6bfa4a6723d22b316609b89cd55244c959584e63e95a5296ced6353db30cf8709c4694a5f4995365288a6b45255b707)
(br 150 (k 7 11 0x267139aaba29511a9aa43da3a8a843d3cb714abf2b626db052c4e726592916a9cc4d024cacc3fad25aa8b0d1155a4b55163aa3a6a32469465391c4792a49989caca191347545958dbae8a2a6637aa66b07) (br 138 (br 137 (k 5 11 0x3251d4d44c836b2505204995696edb10254d2b47d32b32544ca72a0864d353921e6b0d) (br 131 (k 5 7 0x9554ccb22cb31164aaeb2b0b2348913c843aeca564932db) (k 7 15 0x28ab5a3b1f09b23ccb6d9662550519445af6bf8b91797cec6d8bf46566a7ccc204a5475114d90d515599a94d2fb5947545b097d264c9284bed15b125eb566c5aeac648f24894369464459664a90d51495c18bb6daeb872fa5b942a7cce3f2b))) (br 162 (br 153 (k 5 10 0xa52047b25c950db1ad7eb3167191358fcac4acbf23d664b94b1717e59895a1cbf549192a52b07) (k 6 15 0x14d575494d459ca54750d3b465254dc9aa1a94a232f0b32a45d204a5de91f4bd579d8d692a1a8ccac133855284ce156658d53a6c5c6d966b1a2ea985cd7e61eb6b1c7d2595a8656d6f5ee2707)) (br 165 (k 5 10 0x23e9b94b0d4d525227334bc506724e6272b26a8e892a9499aaeb326a86d367317) (k 7 15 0x5650541d2b44e6aa4a528ca4a5a63b5d09947566b4ad41171350d3b5662e44d175983fab6a9a23334a5b61a41922e2b4da44d1145d4a910a58ba0441e2e4a626a92b697aaeb39a95b2e76350c4b96652c4c4ad53a696717868839023fa66db1b652a832b43459c5e4b3915b535072cd223f96a12b1754cdb0a5246faa9cd5252c2c5ad2a6c766751)))))))
(br 150
(br 84 (br 134 (k 6 12 0x25e1fd69486ee56d3752f22aea5313113b4a42a2a5e9bd0d2b098dad8b4d9965da570f2264a97f03) (br 148 (k 7 15 0x1d4711f47f20c3e99e8b11d6da0a20962970aa9906d37867e9c6f3e8321b4369f4aa4d4d22659d2b68a5a63a810fa22cde2a86f1f490954879a5452d31d4087c388da408fe3e9061ecd38de2a92536439322d08397f13b69334652143e764e4473491120e67ab54d5068a0e2459f46dc0907534cf8e8ec899b6a3a869da6e4860e878bf8195c81aa6a49b61d48120c8b1629737b8240cdbd38db524aa65) (k 7 14 0x13521e90cec81c74446265897e444ad6d9412c2ce95a38cd51d4450236d111a4b126a4d6228ea049236cbf24287a866da04af45222a4833e27354ec9a9932f4cd2b2269ac842654a679670f4450340d4c24c7f33e2699a5e9592b8187b4ce3e0feada8e679768fa6c6da4c8322ccb37))) (br 76 (k 6 12 0xb66792ea52fcb710d87a67150ab89a610e63d5295a589fcbb17643c3716d214cc7f2ecaa204772552140f4e23d3741f1a7902a99f2b4a96d1de1a205476351159894c75454c606b5) (k 8 15 0x354354a5bb24710690e686a22c95286494a82a5238a2cbb568ad1a4a5599b43496e598e64b9771511f4d54924b214350324cad26d9243487484c925c7126e525b5319cad439a5247822d5a5b9764996a4bdb45511a28a953107f2ccb556c7502790fa4b8459a53910f41ce640b243251646ca464a5297369299086d1f469116469276d116439273110717d16408ca39a94b6a6252a5cf21270313164a556ab1)))
(br 60
(br 148 (k 6 13 0x4e481a66598411f4a19c843d5fb690f57ebabece52215b39575533513546c842bab1284a92b4752367261d4f90d3419e83c0d6a666431d17581a1e2073b5d59953e7325) (br 155 (k 6 15 0x292a8dc4ca92252afb4122a5aa96262acc5cdb9c95290c1497a43650a8ab453d5a488fabedd5618a952a5a43351419ca428aaa32508cad3518a9159c9534d1138aa9654a431d) (br 169 (k 7 13 0x267151698ac7c8fc84b54e4599070f40c4c91a4d5211167d0f44d235622c4911b542132915686d4d5032556a8f2062d51e549945d4492656124339ae917504a55c48acd55a294c919f35469355055d1355122a5aab48baa228a364a81) (br 71 (br 190 (k 4 7 0x206b5125b7ce420eb32fede5894315) (br 197 (k 5 7 0x1b681ac31516282a3a5f9432124aa08958ea0ab5) (k 7 15 0x13951cc90b13262e678c93a91b351338ad0499a823266b4d15a32c14a8aeb2522a90a671d1155469a46a3a1f56a4151d4554d33d5b612b264aca45539a6a82584db4860a45481ad4b34cd218ee9c2c4b53e8da0eb35245254155a4682ead45a8fe48ab63b99))) (k 5 14 0x12153d6d4966a648d2acb1a52a344d14f9a8c6a36b226a831516652a0e4ce2b1d)))))
(br 69
(br 84 (k 6 13 0x89a32195199cd1483a630f5a5210a0a6a64a43452ed7443d3540e0e59ab41036d89e8997e654868a4e5299bd3494c149bc742447f2630f52e2695a8a44e421dcb32fe070d) (br 138 (k 8 15 0xba992047d0fab12b44861a56a844c91a3e8995689ba663a534995061a910b2244d2234818c8652051d2b592310694891e32992868f4254812ea1a8e95a3e88d0f4ad1f51d4352249132265394348d5297e3e95a194735b88d2dc7d3484cab4a5408812342b5b689a42a5102bf2dd924348d2b542610208cb394454a4a97e5d93612aa52fd42568491a502256a7882ba8ca88a945090e4994aad2ed92165491a4c9192812c6bacdd626d) (br 54 (k 6 12 0x294ad4950543473391a42961a398ca592725d94256d74b1b0f0312a508594dd494a505589764348f2054a435692ec9712f86a959321) (k 7 15 0x46a647108d4354a5bb24294bf325058691aa11b69588f5994a6781f48d4356650a63991eccf294435665295a50d460614a73166811949aa4a82a6252ab425273525371951b4d07323d66678f67d0db44d05528d64156f59c367211a82acc89a1e8f926b71665b86b312ec7b07346a3acf284a6a3a4ca964291))))
(br 168
(k 7 14 0x4c8e264a948aa84b322abb4e41856e454952054a56a727f10733d5a20aad474399349ca328e9d566102694e486a3a995290e435422224915aa49a4348b33923b191889ca930d4745254aad2aa444b9364a88eaca88a069250a724848ea048aa1f0d154954c91725592b517e5349aab66e1319a93264ab511555028e8a6c7d0545d312570f51495a3b034861aa9)
(br 177
(br 33 (k 6 10 0xb7284b110232d0f868b12fe0624c8159ad4408926d9fc26cb35a9b46daec45d1fae95aa6a0a4ae1a2c49bb6cbf8192941e66a9) (br 138 (k 6 13 0x294b32c44d495479033294f408a7997494e51918a1a91069165226d2069586da94b32c4aa73095649024c865955625696e7f22e9aa1a6daec59a1ab5) (br 90 (k 5 10 0x11747497c3c2b52fa0a52888bf40d0f86941446aa82a3a55) (k 7 15 0x52c0c4ada62a6aa62e15218c5d2b8386db0686aa54b21d2f29a2e95a869544355261252534714459d549b61e1629136cbf25e949294b8e63f954489844a50d548626d81d148e897d150587881d15058392b476676921a8c8cf5349599f0d26e5999c7f286972ee2e45d334c52b29b19838a9574812cd494363f39))))
(br 186 (br 33 (k 6 12 0xab0d1f4ad408ee26566b5072648d26d28a989414d5554a6da41d1f56aba2de83a67454869a8284c56a3fce569575454861aa907353caa3697715) (br 24 (k 6 10 0x16297514bb081434d22a8a6d15319494d2b6329118486992b50fe514aa21b455a47f9c8a520666a9) (br 15 (br 84 (k 5 7 0x15a4a69b4541417e268fc34a6a1a95c844a61a4866b03) (k 6 15 0x434869846d1662b47d4086d6d81b41da2b6c65254812a859ce61a436ba2c22b8e75953d134362a5349946642912ec5050220419949292b5225885564881c355541532b5)) (br 42 (k 6 10 0xb0a1b592ec4ceb29110d488ff1333232a924092a86d14868da3090d20523210a12c47220b0d2b53241d92b515a1f4ad3296d4850222294ce5218690d4860aa9) (k 7 15 0x971b47310f194da24aad4d5024e4652050f8b87dae91345e2a1f46d90905194a186a44bb0568e494c356948502288c23894258945575214353264ad40a189a3345328659489a8ea508baaadb4ad5750282850c4d210825fc0e1aa9))))) (k 7 12 0x2434f286afaa69d94554d614a643172272f117486732b12f53e271522a399762cd6a44cbf4155244d4f4ae430722a36cb35159316d22398b35a9294352b54c3c4a50d488aa308e68e96f4346d9ce2a4355303))))))))
(br 137
(br 82
(br 78
(k 7 14 0x4442518f3943c2fe7208295a8b399d88d2fe2e6909f41c36ce45fa0f330ba38c3e0a4e67627c9331cbf4385360a86ce54540e2ea90b38292e20a8b90e41ce502790d288aea4ced28a83f0b4291548126b3b414879c840a0b390d4713ca44638b731e9e4ee56102b329e0e5fa642fe064ad1740ca99983c952c6d348add5694b5113681a94e47d345d2661ec9)
(br 84 (br 134 (k 6 11 0x2559c55b18b345ce5030828ca3cce71a2aa07510ca64a824fd142fe0a4148733e8226d2b254bf21e2253d2b674bf1a94f4ac873890f4ccb521) (br 142 (k 4 8 0x4458f2d4856913238a0496a4337286409b745) (k 8 15 0x63ce55308133b32188c92a941ba916a8d1505276888b312f9ca229b111b4a1e90d3c572224c9216599e652fea654f165a5334845fa567f9b97567440f2311a290521c993364b8fa9b13647932cb0cf3292a33d4f47936932cd8f2d20a19e651f49885fd4e0a2d24299e9e5a4b716055c8a866558d4154416af24866264cb569a28a2a663fcb4579b8551e55106d4b4fe4783a9323fcb46d25d0e3c8fa9b0f2cb0791b47f32a9e4786723c871e5369313649acd8f4d))) (br 72 (br 60 (k 5 10 0x26aad5348d1a331b6f9ca1f0d475695d521132569412661b15) (br 76 (k 4 8 0x555998e6dd449ca2b635d463926599968b) (k 7 15 0x10d23c8111a86e1d9915ab6a9a86d8ca6dd4b190d5362a2b481a28a6a3a56c558d15b450f6a20514169a5699eea1491969a46a1b39032ce69b75272a2c45166910d9c9540369a69a1951a4ac411961a56ce5160da20b394561a692a8a4aca422aa922350543432841e8b7325d05106c74d54440956725b7122730d4d51d2734523b33888c7154e259))) (br 60 (k 7 14 0x8aab44ccb52125a8aa428d0a4ab54d9aa821d44596fb1a043fa1e999c840a8339b490f5bd15a88712665a90c3445a722350d90902998b6730ae32819a6d024b54b40c96da5514e47f2dd2145cdcbeb1a9aacab68b7cd69a8684a88a56a1a99014c2f2fcb326c536f56932810814c962519685263abaa5a994d4a120642c7) (k 8 15 0x29a86ce47110d2851699086d356945b24409626493248430942ba95ac9192829a441672812c42d90d87a429945c544d65a8e8265168f28a9c9ce2a9b8f44c996398b2264de3a86f264ad348fa38902264712040de8b25c734c8d23896240c54aa96b1c4087a588474ad2a87a219171522b2d4c9fc25b53435375150212640d032d6384bcb4c73088b08287ec79687f56a04d238882a2d421628b05fc14556392f2d2c8594354d5d52d1fe424348f12ba695a96a2ca6c85926d)))))
(br 72
(br 78
(k 7 14 0xd2a72b44be3a94a229a911574994acad2fc8ea0a559988d07c4f91926d1a6d28b579c8994354d235054d61eb326a8882ce6b394451a1b6539668d4469a4c93382a3b0712b464574db3547c9b5994226d035b9ec1c539828ad1c63a2e637d34714686f5746d8de5923a814353315)
(br 69
(k 8 13 0x7b26f0755459a622f8f799135598f7510be1aa1a598f6a913e5895a0fb05516622a49927cb73d83991a3d8bf499b42354da2a1ba529a86d5d665155d63446932ad175a2d35372530583ce4133451ed1a4e47136ad2989455469a41cb35363a4c61b210ad3685be6b734160e59c3c4c8569328110249166569b65b95c409948fa9935504b1c766e0fb352b541474712654d15b51a28692c499638ad204995061b15)
(br 60
(br 138 (k 4 8 0x6d254398da819024ad4ca8aeb371330d) (k 7 15 0x1392649c9d48d54521595410c716634ab47d234adc36722b6a21f6422528b99f394cd211d6ea1b4e3351322a75d9a834ce541266ea4d6a34d2a231c5bb6cada5e20a0e8cace725a55123667050e24cea216699536431d))
(br 42
(br 168 (k 4 10 0xbf2ce733147e0a88c345268a63a1b1d152ad) (br 186 (k 5 10 0x264bea1a75152cc92b412048696b110ae9b43d16e59c347d9c96a87c1515) (br 204 (k 4 7 0x1f55d2b490c7488c342c75d6758d4367305) (br 213 (k 4 6 0x29a1676386ce49b98e86c5521) (k 6 15 0x1f4ad435554750515a86c544a52b4dd3152533a28ad5aa1a82854e528ca93452d52f4161ec0836e0b5d5b41f68b4d162ad1670d9c9054362b63)))))
(br 51 (br 186 (br 138 (k 2 3 0x34c1499) (k 6 15 0x1525996eb6899568fb395a441672aed2cb52a6aea6b5105a40952284d24cc341a42d0e4512669a264fa2655a2661b4516e23d66b9c3c369028693321)) (br 168 (k 5 7 0xa922282c3486d7429a6a1a60a21d32ad0652068a1bd8e86c744f9028d) (br 204 (k 6 11 0x204b12fa5ab1ab49f45889a249335d0534097d2c42da28b2d14a25f532ad18d9cabb0527281c342dd33b1c7521) (br 213 (k 5 9 0x43c398aecd652a6a6e2ce1b392a663a6e86c548ea1b21) (br 222 (k 6 15 0x5a4868b3a5aba2cf8639ce5034743e93246a3a86c8482a3b152e6e085096e6f565734cc236529aae70fa28a9c6b020a6ca68b0f416d2414b11d4a92ccb72867243d6a2cc954362b63) (k 7 14 0x3891b354750d13b1d57d284da204b12655a468beab55d2360a86ce459c3c253394850d9aa3b03141265055691a8ea1b15082d748d5f56d5344b9670d9c8b4d355b4c4b341cb79665baaa83ce68a32cb3a582fcb737b1a25ca1acae7456055d21b3981867a5e33cb737d158119e5bd74b55ce1e36c47a6eb32544cc362b63)))))) (k 4 6 0x10d47482ab45690546a1a8edcca691a6f))))))
(br 57
(br 88 (br 90 (k 3 4 0x3ecbf12a4fa6ccb) (k 7 15 0x12d5349c9167d0d8b129cdb47d575163f98e58e9a1a434ce463b2c3f0c9208aa3495331e62325795268a491379ca52649c65a6d0aec552d5347f36c8413315ae915574da469455a69a61d999094d32529264a2c665a8507d1a5319692da6a0a8a94d2e91a79)) (br 89 (br 60 (k 5 9 0x4e91a4594e4aa1575075abce463a4222c3d19d3626c6f9591d4160e99) (br 56 (k 4 5 0x991774cc1c2a89995904275b646916bf) (k 7 15 0x10a9d2d442a43190828a53a5a8ab3910a39046a16a22148dc08550f41996a72235190f64211a9b41d2d5a92b4ea644c90a369072056a5f9244296a4453a2d48ca753251099428cb2150f4e4994e89b2fd6a369644b632248b28e92d31c46a5ab5082a9a1a6da569d4c9844f91a5390d605321645f91ab8a053a36887a646d4598e69))) (k 7 13 0x8b1fc850f2428794aa64195074998e31d9631c8d1b536b5086a0640b2499539b69d1064599225a851849d4c832a4c991329b5aa7c4092a4f8da4e88a93282d754d18d42e570d2754ea10992842fa74b54b831cd6dfb2e53a3e9b0c74d8963d9169308f8d69b4652b4cb6e2a13630a22992d4a198adc1e5155084ce0e8aa853a5b96a08d42a843c902a70da83a7592bf)))
(br 77
(br 138
(k 8 15 0x28b1905d34da44ece416519a0d644293a8d09d56c14124ad34855276931d0fa102b327cbf2dd16538a73f88691ab311ab729d0a10e6758d2d5aa648691e2b298cd42730d5f6b298d050513b1d409e4214795696e2053b50532262c78291aa115a5b94e1392e4dcbf2dc8f25cf228a47902ad26eb74285fb6c9529a40c9554d35429424355ab49245b9426594f0f4e89f5ab240f235a2c7f2d51e15a969b4971e502b1)
(br 150
(br 88 (k 6 10 0x2cc8110f47aa4b6b032907f98cdd451329aa9b211391f545408a6a2256a9d4112e65948819b9b49492eb5) (br 76 (k 6 13 0x2a4a72d414eada168f97ea654efe888f73111b07171694c71e49518e875487953b3c4344fa050a3c9166396a2aea91e488ad4deb3) (br 100 (k 5 10 0xb5152458852348b4f97e5aa3c2a4b74295a8113156a230d12e8396a9d) (br 60 (k 5 12 0x8733c9318e329d49ab42b2ae2a0a0a235351248534905de8852a84ac16626c4ad6763a81) (br 64 (k 7 15 0xa2a32988d23fab49a8bf6b4cf21c3ec16224473a23c7bba831e6a411a47d4c6721bd1d41cb326a82a52cf1948356aa416745164a2925692d2691551d94867a1cdb2fc65104551a531475522dc8e9a632850a94b8ad4353959a0e5157532cad3690e9d2529aaeb21) (k 6 10 0x154438f61bd3e0b70f545270509f34c744153134c445f93125cb31114acb62392acf639112225690b414d529868cf2fcca75))))))
(br 144 (k 6 11 0x4d41e4b5284b19ad74409626d0654596a3caa28d252638c9a2aa34d0c913279cc9694c4cfc38c7a8c7413254acccf94a9aa89434ad4f4de3b0d) (br 156 (k 8 15 0x2b58d0faacd748d1059883d9a42d2a688cc5530d554a4892ae8445524cdd61b4d0cf878a91a4b1284fe2cd8f3510d2de83ea5bf29a2e84aa1b1867ba8536a6b4a2307434972cd1745119aea9a12f5743e1a15b29505114354da28fe5520ab2a6a16b45e0aa0a6b0d5481562282aa4ad21aa2a669a3e91a610b117e750d298a8432a1a82956c61437561cb133875262b68695666a8115a5fa848d2c4f26d2a2828a994a223c8b341d3246962b511a4396e3d92e1429715a2b745abacd0226a82a047d3c9050d2931b643a05529d) (br 162 (br 78 (k 4 9 0x15a81094ab29da575b40c0c81aa44bad2c9) (k 7 15 0x9932424d66838814b95167aa45450d23d0a6392e264b13f8b9aa47f25cc73390725cb31fd162cc8392e59a2c25ec66721a98d44923248392e59aa4aa264a13244c992a930c0c818ce19c408aa58c0d526d16620e59d8e06b5)) (k 6 12 0x8d4151d13b8e8a0a93295352f4c44c6d30d4d61ea926a2761f5118e4eaaa868c92655d5551d5a606b5))))))
(br 52
(k 7 12 0x15d4d503474339161ed072cd3ac3d1441535548993cce413a81264b12a53e5b5319c9072387b31b0733e9f2d13a215623c9331513e638da2a454a9c2db3d26454cf7d8f641854cc49692d4fa1f070c921a995392663c55b62747921499204a12c59687)
(br 47
(br 62 (k 7 15 0x5990665916a921449ad49d1331506722e8a9b93a63dcc458a91e4b5275151525aa2b891448556e5c5896a5b94c638c72d4b74bab63da2a31d9f4f085275662cd2e2756e678b12cc8b63c640cb96a2aa76d99f07) (k 6 14 0xa70b553a4c4349d56d17151ac5f952fb1ec8325c16c5492a868ec6349906cf0b1274ad45b1c206422c58e2b453284a786b2c1b55a31c7b549875dd4f41d4edb))
(br 42
(br 67 (k 6 12 0x454a641d155f8d641d155399e93116fb20c7d9ec538fe20ea72053a11e5f9ec93549422747f204a12a53e638474c956a0c6b41d2edb13a868c9568cf5888131d6acb) (k 7 15 0x1923a96b6d1637d2fa839669d097ac6cabe8b13a92941ccf4c88399f292049d648a7c0d195c5534ae232d2fa8c93a53e5b551623c9294cab35d1522a495648da9093a25279184a91d5113265b4d0c72d47f968cf5368a4c6662cd4d266431d12e3da72678db83ae68cc141949d9d90282a3b15))
(br 37 (br 62 (k 7 13 0x41d1959a7427c67455071bd3aad07218859a7cce4e81788209e0eb332c1b47516e5a4ea4c922cad4b4ab617475a6a6221cda598cb2cd9ea91e4458fe24329428f25a8b354ac40c29722c854f84ba7d5232cfb5a9622a44ea5d3141d4e127031e4a96796ec9) (k 6 15 0x22d151447b0da388f264ab44288122d3a9f0da3f8814e83da0e9d64a9c25c6b18cfb1b652308e23c9924f8f6b50db3ecf620d2e67aa431d1635996b1)) (br 32 (k 7 13 0x29cc725c3586b6788b53a4c13f1525d16fb15a479324e93e22d4e58b2c324995689d48436a62812654e1b49327cc725d52db14e549ec144ad4e84ea23395a888a75323089d2dcad3c8db04fb3c879a8db828ad2ce3a811165d1f667a655232c15b4da28adb4a74790c62d8f6819f645aa44fc84b71967dad59213285116a92d5627d) (br 27 (k 7 15 0x539526314cc727c9714e9314e509264b99e6b09f47d2e83041d3a86a9c976d9ec2b53a3c9426396a58b2c329029b98e4642bd3c4c9942cd523096a810ff3719e4cb1e5a2ccc732c5a98e42a4c3e19e59aa4b118831c8196aa45a8cac919e8aa66ea2ccb733854ca465132c73c85995a83a04511e42dca9a696ab4a0ec92653a7d) (br 22 (k 7 13 0x2a6626d09d21499538992155a5a963150a72b5b622d7e498a72c4b565c1c7b05b31c6b4989f65906cf11d5684f996b34ea423692d19c9d16494dd56a32c6d93e7d9967b1b4b333d5231c8511659aa4b55885396a6d1270733d9228a96aa515275327d) (br 62 (br 88 (k 5 9 0x9691ecb3ec7958c428b66396a3ca4c23d52b30f2638c94091e429528b) (k 8 15 0x2ea45a7c1167b25d3e639667504563a1c59b3c4f88292e9f2cc874597425c7b2cc9690ecf548ad474c78a88b13e43aa4da0ad96a4c9685e83acccb19c948ce54dd56a2568cce48c95375135415668aab53a810b31ed6a4ac5ac1cad4e86d90e5999e811022b98e7517552711e42227d99e32d672d5483d906a933a2a16e59cb51d454f21ecb320e59d4c9c96e3fc453a991028b84ea5c8f5484eaea40a9a3da634512e429532d4f8a967887aee83a748b1e4549163c89741d3a85cb54e0f245a9c9f9084ea2e908f29332d6a25d6ec9)) (k 7 13 0x13a9998f1552c4cce521196b52c43d86d1fc83a754e19285115408e26d5684f927071ec9733d5218e5397e9318ecb5a89695a9332d634508b12a45afc9733cc7498f6418ad18ea96d8b11b41d19294932ad41d973109d5387126479568cb5a89733d531d)))))))))))))
(br 142
(br 72
(br 129 (br 41 (k 6 12 0x295023291e1951963a1b512a25517e4ad8c408ae328339a4b52a559868aa2a4db94cfc549662f8f61a48f8a94a8b12e5395a528811d5215aa2a79) (br 28 (k 6 11 0xf516188aa0f4553cc8422d4e5b9675d056acd8741cf2b511e63c545292a6d895b1d144a56a1a595cbcdba2a2b3f) (br 210 (k 7 12 0x4d92645afc61d51979aca48fb5fd644eb0f4b15294b6c389323ed3ac090da8a2a79094a654d3c90d4a5172104d926b331c8b2a57e2b4b512946932bf35847a1b51605692d5153c93f41d314a5b6153510c48b14a389e6438b) (br 223 (k 6 12 0x13313b4cea2254db9fac7455f4349323ca32456fa9d0dba2ad25a95290ca497a2ec7216a1a7f0d0c7436a248563545153c92927d0d4593b58d5125307534a5293154ea7f57) (k 7 15 0x94d1581242525594650d2ad444788d5568a4c61a94a328b2ba204994856ab1855a89618a9e44bc95544b5276a5ab24ad75664a60e1e54a265498aa7436e8a86cfc2fd4b5992a6da0e1074edbc9799f6114ac727ea1a930da88c743479b4833cd72f09343566a6a0e52afcdb19e52a568a14adb255522fc9513b455a56a276bf2544acbcdb8a854966670c45996a529e44f95252a2e438b))))) (k 8 15 0x2cdb31fc95a0e599966db0e4acfc659663b99e42d3bb496999aa458d434cc67616932cccb4be7eb512b60d2f63a1a0cb24cdb2ce3ec712b63e2ca6ad36118e4ead2a6bee67512324bc9ad4599339512954d2a88ca524cacc872953a266cb20c9326aacb22c1aec859369526685afcb4afe309b15651a8b97f1856929e51234a556a9a88b6d2f9fd1465a76998cf2cd5116694a9f3b50c94ccc45cddf622c67d458795883286bf945a7a669597f3f1327922e1624d43196b383c84415219bae622c9f5f49b4dc8bd8c39b6ccb14c485f68bae66d996832fa5a9323cace561f68bd24399e49914cb4a92b39d89d3ec995e5692d2794fe6715))
(br 84
(br 67 (k 6 12 0x45c2c85a0c12d416429b859074324ca1cec1ed764bccc24c831c54a50d3b4ccbe4b89383a2edb13e4cc9d31d0d528c74a50d3d99efb) (br 77 (br 129 (k 6 10 0x638fe5aa5a7918e4ea541fd4a83966bf129223075368a9687dca48fb498e52b6c2970e43545a88c723d292d452a7e5b21) (k 6 15 0x1692fc9da8659c145ccb3b4b6d514bc6396a2d495414dba18fb4990659cb49792a0c2b4a22db4be7f4509f8ce2d65a82c2d374bd2b1b7073ee86b9845c2cfb418fb45d6721)) (br 52 (k 5 7 0x26e63cfd031b6a592ac3d146399e4f9672d2a29f9698189536e8a27e5aa5) (k 8 15 0x36d052fc4199663976599326793e27f45484586ca6593f2d2a219a74a2a429693b8b528dc4f93224245c2cfb40cf636cbb32e0e678968c790bed0742c5fc0d4b4f0fb36e66a188b36e065999e2049d4dd4b3b103b4875a6a625999e4349d0fa3c9022113a7128a90975115292c4cc5b0eac79696aa29314fd072ce425144468a47ccc479026393b2d0fba785d25a772152954408ea20d03648fb4c99e36c36d9647a3e5fc2d2f11196a1a51537434c790bec99c5d0740d4a5f))))
(br 100
(br 82 (k 5 9 0x50d3340e426114d175616361aa8a5a7906e3f8594d6669d) (k 8 15 0x1769d1e47d996b54844badca28cb5a94324e422fccb4bc5697edb968db2d48324e2a5152943420e491fd4e9d27c4fa42b52dcbf81a6c16f0b4dd2f41e4286a2e22aad2fcbb6d8b52dc485454549d5397e5b96a9b8197c26c8f428a2c0ccb2ec539767b207074ea2a6904e9329b41d4e4f9f6659073ed2f5d9b65f8bf2ed6e731438ba0e9d90745e5645e664c51525a8ac1d2113356a43176d81072ba2a829da6690c55f687))
(br 60
(br 62 (k 4 7 0x255491665dc845da142ee5b5d4549d) (k 7 15 0xc740cab98e3f8bf249072cd5b2d166214bb210bf5650a16c7f56a831518e3f8bb2de422cc7b4c5075a88f8aa645954d5258e66587b090b40e1a4084ccb3b0a3440c455258e56a665a0aac74b702b490da88994e881a662aa521642e964b6869d917999157d856cb515485b687))
(br 56 (k 5 9 0xad948b2b5145948b29d2624b8aa2ca1c2b4b543a642653a429a45147f4e89d4ca42a5) (br 52 (k 7 14 0xa889da07511841f502499fd14a8ccc2cca52668a5466624e344ee045150b9f94a1ee07691034e882a6d31248aa27532a8d74a88922aa0a257074c50e3e94a10e9d125320924ca74c32d20a26697b6d2b41d03b492b45cc4ced03a492f4153315) (br 82 (k 5 8 0x1871e87332a0a40cb318ecb2ee2a206569865a99087176bf415329d) (br 67 (br 44 (k 3 5 0xc30745502a7) (k 6 15 0x16a18cfc552748392f2d484514c0ad67e2549f968fb8a84b6c64da8641cad4b4ed3321afba88bb29e429914e4fd698392e275331902760ebb29d3261)) (br 57 (k 6 9 0x1765ba6494a324842ccb790a6d3285242207214cad41647f4d9329d0b230e409065bc847da2b054ca3261) (br 48 (k 5 8 0x454b50852cd365b96a5922a61c832de424560a99097a5a82a6d0319) (k 7 15 0x3d92e9d48481ad4176c71950a2ec5f8b327cb763915485022354186a1536256819667da2ac74dc8f4356a4153a990779f9055a93206da5e5fa05368596845a140f47f22d3699136491564212424ad296a6c994eca4819322fc4467edba2a662fd2f12e59b6e5b190538971ed6e2745559a053610a5f9669b2665a1329b2fcb39088513a99132bf8a85d4948aa656a59)))))))))))
(br 152
(br 72
(br 134 (k 6 8 0x4a69690c3c2ee1f2b0b314b6387b6cb4aba535119c925a5a8a30e4ac154d266430b0a54469a2a34d445322a65303) (br 86 (k 6 11 0x133ad1337d1522045194d9440ac4a510f40d025894b35129294992a68b4d273250b3999b685c1436d5da0a6a36e0b15) (br 166 (k 6 15 0x3294218aa6c645933baaf22a533450a154aba42e0b390aa36aeaa2c84909e482d4482a4a1468a7d) (br 174 (k 3 5 0x54cd492aeb2950499) (k 6 15 0xa7ca5695262238d15054951520b3928a8aa647920e4158e4e521369152a43c9524cc8551a99351529c9b68a26a4ce224ca4b452d6536d272a2911264fb8d)))))
(br 67
(k 7 15 0x4cc5321a731ec435764ba0c8b18e86a4c24c8b549324355b3cc2c31c734550d3cb2cb1887a5b638589342ee622b1f24229e7256e5b0b4bea6036d4d531f5cd6345c3ca5232c2d0624287a2e1a64a94c2d2fa18484b585d4c654a67654cdb5cc566174318e8395833252630f2435530b15340ced7614a5a942c74352923d969b)
(br 62 (k 7 15 0x11ec930e45a7e166b136e5ab4aa441553390829c5351753928a63d3553210d31513350d032cd52349849b8992a58e7919224282aa4589e454a2a993251e4acdb2ecca25a90a2b53408324a56da42a91528aa64950cf2cd525a8dab11cc444a54d5212c55236a2a81a2890a2e4d62b0347c45d52db9b852aa47910a8a99e9963840d3f2c68a82aa458ad6529b) (br 57 (k 7 13 0x1414d52933c265254e4f23096a42cb4a2a7296d346d99e2a6991d5114d44bd329aa234d4a606214b585c34508aca6e491a529589b4a68c92070d8a888a42811c4a1276a6a42c936861c9590ad287a0642f4a8ac343d1251ecb4f2a5) (br 52 (k 7 14 0x3241b69a0f46d96a1aa9095c35259ca5a790fe3c879b6afa31e5a86c5486a06ae8a6a0a88c355d4967224b39a894d5750d2b5391b65892b0727e8a21aa2aae87aa4a196681b1c7f2ec548fe5d984a692a889626d96832e5e5f92b4514d4c90264cb50a36ccb2ec4ca2f0312da98ca9bcee2a9b) (br 47 (br 77 (k 7 15 0x1528aa4c4b5158f894aa515498839ba5f5350c2a6e2565114c863c852d49511a686d2d55d2b62e0db45574b594c0c50ea687829d5ba9a060636d1e94cec06c2f10c6b24e06b329622b5358e3e9fa8647e7643e5e4ec5b8ba0ecb23e43e7683aec1b6baa964a97f4523d2912a3db1d0d5482954340d8e86cb5393c8bf5650a5752d5348f1435ce8ea5a7f0d31e430b) (k 5 11 0x2b2995346d10533d3b96a6a23c639b69a2ea1aa9193150ad40845cb46d63890c2d171461a79)) (br 77 (br 148 (k 5 8 0x496ba568bf43e1a82ad42a61a87aaa82da4214b156903a686d97e88962a93696b45) (k 8 15 0x4cc0ccb0f25a95226490a2b254e6ba4ac2ed0315214a92d55aa686da425ac2d3b23f2b40e5b53099819114bd1f45d2b16b0b2eea6650b1294ad54911535321634d446722b4328ab4d4b5922232d11754a726d40d142772d2b54d81a5e36d4d8ba3e599773711556aba1e84aa0aa916a7936852a224cc2d374ad0f2cd432230396b1c6da7e05318c83c3aea45a7f2118756e0aa6a233909957d3fa197e414db52eb695cb61612fa186314c93a5b2cb31265b966db879214e464dc44beb264aa685a22991534c9529aa2264d36070d)) (k 7 13 0x41a2a792a4368659dcbf5cd0754885a6e8ba1f0d196c7204f232d038addc21f2d17432d1e4ac652fd8f4d17f0d54847d8e9ba1b2d21a8fce4f24e4cb2730d8ad8c56e0640d07a9a96a1a6619e53a2e564cd7615ac723d076583cc34ad85d3c5690b1eccb2cd1e5366f3b))))))))
(br 157
(br 72
(br 82
(k 7 14 0x4e44e561524692647939865e1c8ad8d5147a6f4d0f40da8b25f3f1a53718d9aa4a8a9e4e628a82ce59d62454cda8aa8b25408ca8d0879cc8b6d8734fa868b8db0f67909c9ce3e19a2e47afd6681a746d916819155148b59859a04ae9b8b322d1ead)
(br 78 (k 5 9 0xb317e829b60e6bf17c17cf26d97e4959a344a5354155759adc7b) (br 57 (br 54 (k 2 3 0x1394a48b) (k 7 15 0x1b65bac5052162ccdb204f236c6236ec636c81516a23385bacccf45809234a2c7e5bacd071bc5f1ed7e8d09f916b319c5f9447b33d1a2d0bf36e6a58885d4e0a948f40f86da34cf2c4993c8ce1e4311e9167d)) (br 50 (k 5 8 0x36c2fe6abe96e6dd4c90d0c94858d163290a2b03) (br 71 (k 5 9 0x19c8b1e41e5630b5624ca0b4d1b46da0667a16ad) (br 155 (k 2 3 0x81a4281) (br 64 (k 6 15 0x82a2aa294c7b2145f8d65896182a524a53518ac6a88a9a5325454f2a18589668b54436a2a79818368932958505515250be369768b31a34819664d505454f218ab49f9167d) (k 4 6 0x9928a92a0a8d19f7d152ad))))))))
(br 67
(k 7 13 0xbb4cc9691a23c813693a204f2730c9309023c9524794c41c5690a6d15a429b71525d021d834953451b50f2d53a47864a7490a2a8125ee621e90a524790e86087cb4ad1f6a642cdba1a04409b6b1ca46da3ca69b)
(br 62 (k 7 11 0x3247926482a42264b1a29944552132cdc58867ac4f2469921b6a9485154ca3c1b562215327312e5d8368bab136d0554a428aa044087b64a7440847c85924c8b110782a3c909219aa0a814dd524b5211ccf228a96a2a4cb6d2f10254c153aa5) (br 57 (k 8 13 0x852d4791a490a8a2fca8c850a2cd6b5d0a12650a454f25adb43ca8a4696b7d099284ba176993089c88246d4d614dcf22650b4d055264b1454b5b68992d4b1a28852d4792c4bfc0cb446846517214b47f2d56208d5890234a2c7f214bb2d5426d0b322cb736d022fcdb64a741859234962485329c882a9a991c44d205159688b6757d25d2d1c4693251a164589a4814b4a2a0e8594d90b24da25a38a4a8aa353753440c8d4de425d3c8694148797e85b24409e46d8f282a653aa5) (br 52 (k 7 15 0x1453695a96952811944b5523fa3c414db1e4bf59a8681a742a52d43d024e52d9491e27f454b54d1ec4ec546d16d0f318a8a1e810da8798ee62b25894a811628f03dd147f43d9229cb74688152a745752d838f7298185dc1c4ea94cfa18790ba8b21454d8440a7254a5b2925a94cdc2d0ec45a3c2ec8b40a75669b) (br 82 (br 78 (k 5 7 0x4b50f1b65dccc8b17e22c7b4c8993c8a2c5d52b309b6d97f03) (br 71 (k 5 9 0x4552d3246d1fc82855484da1b6c89324aa0b0f26659c865aa9) (k 6 15 0x179163390c92c69a8d4b4992b4234c2568b6afb1522a85b3a8fcd525484554b4f225c9ca5a569e4da5146d54a0410b272b4a365a794082cb2141d0b40cb5536111545d212a6061e5212a56737))) (br 78 (k 6 10 0x45cdb1e43da0aa950c1075fa05923d8c94a4b543d6e092288dabf1e4b52851b031154b48d2973541502b3) (k 8 15 0x1925890416a4a036c927964905a996ca48aa4a828484932d49652552061b6fab0a535910a3691a2b4fb9686daa45fb24b147d1440d1f3722a248a1214da5689bc548a9b4850db212a482214a92fa6d1681b4ad428c240d5d909528b16d4bc6d25ead428c22c52f54a433f5468a51539013212a4549b42d20a4d2a887905214549c9b490aa487a428a8da5515a92d165a8128a2a8411545499258d14c60a7531544e6a7454dee60a69741c90a5ecfa188adb456962b0a9a9cd1494902649560665))))))))
(br 84 (k 7 15 0x11f50c4d63f330aad4d69585b72d0cb2cc6e4fcac5565a4ebed0323f0728681a7e5366a9996527c71264cb96c2c40e5a4b57e4cc96bed0e4a92d97c4481a6628288a757d0b13282a64d34aa40ccb4b89d40c5c4bd4b2cc872067d966bf1b91f45ede4fc34323393269a0aa1a1e96106a38cd54d96aab21) (br 78 (k 7 11 0xfcdb1445fc5c20c7e875248884221e4a23672811022e9a42fe2e288ba710cbac94144672969172832b4b511cc91f45d2dc2979b8828adf416452d86a92991f68185a47f4d11e3e9445da65176d89326c8b27ccb05965927173ec97438991b685a07730fc2e91e1faea6d51d7ec9) (br 150 (k 4 7 0x81b24715e4815241cc7f2ed92a49026d) (br 144 (k 6 12 0x2870e9f8a258d356155448acab6a1a2869a556eb3952440c81a349f9f49fa8681c34c21eada1f65da7f4d36b249c92f42e1ab69221e8fa99) (k 7 15 0xa13247da0659a2c81a66399fc142a0d64c0b253986864a830d2ea924341d5695436c56a2c9764902312c43d081afcdb86a6a2220a8a24d4a8408d28d0721488bb6c8727d16ccc367219e69a49171446521c2346550511438a24462f0d1255f451236b22c70d156734d2c814682c8c354d4ca4438843a2c554884a8756da44b1204d22c419473438a24e5254462e1162ace69a912c830d8c8b25c88aed926d)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, false), (106, true), (132, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, false), (106, true), (132, false), (90, false), (138, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, false), (106, true), (132, false), (90, false), (138, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, false), (106, false), (110, false), (112, false), (104, false), (98, true), (87, false), (147, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3.main
