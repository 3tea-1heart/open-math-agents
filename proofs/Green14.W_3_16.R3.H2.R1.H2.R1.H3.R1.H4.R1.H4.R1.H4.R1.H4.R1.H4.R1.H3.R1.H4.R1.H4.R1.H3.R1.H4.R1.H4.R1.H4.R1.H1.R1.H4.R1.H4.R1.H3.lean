import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3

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
    ClosedState 116 238 (0x800000040080020000000000000000000000000, 0x10090493c764800000000000000000000000000) ∧
    ClosedState 116 238 (0x40080020000000000000000000000000, 0x90090493c764800000000000000000000000000) ∧
    ClosedState 116 238 (0x100040080000000000000000000000000000, 0x493c764824000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 149
(br 141 (k 7 14 0x44458e229fd249fa8f210c1a0979504b0cce2227f331834790c742669fc85498eae49f8afa8e8eccca0a3b2545f3e455334776629aada7f41455252b717475364fd5f5a511bb95b45533b1b8499a4a304e1a0935a4d14a49638893d17ebb64e8327) (br 139 (br 111 (k 4 5 0x3854547454d76ada6cbdab73b) (k 7 15 0x2eec1a4c5f8cd2fd7f57ca79369f49aed732b631f0631766366c719c9b4f9934797e2ff1e2531d4580de936387f4f67c9f59ae6a9d2c385452831d15627917772a61b8b645a1d7e4788722c1f19c4b4fccc12621d92e14a4559c311cf98e20cc9b357513e63b674ba78bad3ebed3)) (br 133 (br 105 (k 5 10 0x10f3d27e4fac49fb34b91337091f7713f4547457e82bfcec384bd27d9aba91f4f) (br 99 (k 5 7 0x4e44fe4ebd8e14ecdf4123a54cb393a76b517baf97f25) (k 7 15 0x1331febba9e53db79993c4784aacc930de5fdcc21d3f335de7cb9839b851d9999c53d76af91f572761cc87999fc1824ea5b6170852569b9aa6d7a66a6b26c1326c9a0859ad54f4ce22494b56652d9cc9c29cb5918e61cd2647470a22a4ddd4f99a4f3f))) (br 127 (k 7 15 0x14fa5a7e6fca46fa8f4117358ea29684a94ab522d530cf4fa59695355b2cdbe2d56b5049ea2cdf9fc445058a9ec9cb1947c9894a8f1d54e963f8b36f9294f44756aa0ad67f37e7e4f64f211299fa4f252ba45aa6306bb29aaddccb3bd921b193d93c1523) (k 7 15 0x1764154d54cfe55c44c28a4ddd853046d4aa5b60b4d88ccc38667252e6828c92c2e14445570ad0c86671d096a9ac54ce22928a6a6aaac460a18b119cd6c17ebbccd4f37e9215505a6aaa29a6da774964a4a5955307daa98b054ee421bf614852570c545362b3d2fe6f8a966a72a28df494571b4b19be8370853ec653e7e535becd1bee18893f2c2aa973213854156c6fd1e3b23)))))
(br 144 (k 6 13 0x2a2a0d64a5a868db846dd3c46d9e33d699ecec4ed8267d1c67a8e9cc146da771542433e8f330167932eda199acb556353982a2b270e12f455d3d50592b4cecdb8aa12ff) (br 132 (k 7 14 0x94afa8ec8d1b49c5d8810ff46d778d609c242eaa33ce18e9294f50b49d93351354f4cf305294cd3e8b0ad95739556a63fd275551d6096a5c893d6cc124e91cd5929facc9fa969a90b166bb5ec8dd9d534ff362a70b2a652a1694bfc99c8c91d9d3f9c8752757933d834fd294ce3abd23623a58a72bd13e9caaaa9b844d4bf8eaa6c1858e12ab0b46ea24e67a24659aed3947652c7) (br 112 (br 139 (k 6 12 0x1a14d6a2b95e460ca4a59518da7e6f8df948a316691a865faecd322adfd4b245caf22bf516496f5153fa0ab3552ca2cb4b5050b94c7467869a2b4b48d0b29a7e34d3f34a8b39) (k 6 15 0x17a9f8b3ca4bb5e5554fd3963a3b234d50513e27cb14557a4551d63a7f1b04ac8d3b8abfc64a529c83faec7527d295551d4e58e56459ce4c751ea70b)) (k 7 12 0xff28f591e442ccf3163b6913b57db64762e49d1d51d7a9ab24b4992b127631c60e34c91b71d8585da8ecd3249abfccda66a9ae646634c90bbadd646458130659ae669b0696a1a171d8bca44559a628aca9ea2c5d273fd1d22f0b5c92349c5e9b70b0d3aca8a8ec5c5ec559339)))))
  · exact (br 158
(br 149
(br 112
(br 141 (k 7 14 0xc328e5d94da48c14554d99a7c7f15761d47d998651d1759f3e53515ca92951e8ab1a4ebf2eea2ac693a82618b1da577456f245d4130d4230ece504c3a1dfc5a5673e91ea195b5dd4d50e8292bfc61a86a4a673f) (br 127 (k 6 10 0x15d1632cd165da9c55547a6966ada7edf2829294e30ea55355b48dbe534b393891b7cb329e7f0b096b1e4b05) (k 8 15 0x106a494d9998e9f14d549114a87350d1163b7c63afc535156fad653a837f2fe5fa677733e3054d5a6c627333494aea22c7bb853e84df326775f2c256d77a9a8b4725234d4e5b4b9516666fcfca9a8a2ce9231c5b22d06456662528b2ee22d0e4daeca9aaa41a86c75f841b1d1e5155b17694ab6b30b3a291294da4326a663a8a9dc55be13355ea61a664ce6c22ecd35ee5261ddc27244d4d61bbab795afc5cb1a8618333504df0bf23d824d6d22fd7fadc5d25b0899a87176a95b5ac8bd953b51d3fa283052d8bd85414960a3564213354d84d55144d6c379163b0da4c98ac9cbfa2e52d7e19f43c5c8ba2ac34ed636f864c546d1aa36c467f23)))
(br 96 (k 7 15 0x5fcc08d1ca4ab29361a5a2b0f48ca5ac2588eab2887ca523485114555321e5faaf1bb1b3429254c6d614859aa524266ae40d32ee82a52e6168b82eec341335292e61f3b23642ca194a61c5d0533e5fa8f1ba08a1a958e5c8b990c9c204b12f2b2aba82ae487a7ec394aa345) (br 136 (br 127 (k 7 13 0x52d25291669fb0237cc3528d246d3f22542a913f54a52b105ac6cbba690f2eeee2a4dbad89f22d5d11652ad4df9f8bb4fd66c90a9966df5acc362ae443d1b2eeb62747322cc7598b55ad5d31ca92e67ed506d5393f6294a15ba0b14bba4af29c8c508b3da86524a4f24fca540875314a556d622d46d37d72cd) (k 7 15 0x4fcdf19255891a52c55cc3c43e9aad96a8ac6c43d3f57ec621f63a4af254e72247639487d1634994ea13c9234fd024e4a9a7262aa5295892356c91d8d7223763525794e4b1ca429d42791523ca7258e5285976810c554a7294ac4b1ae6ee152bca725cd8f02cd)) (br 100 (br 127 (k 6 15 0x58dbe5acfcbb2cc27e52aa453b193f29d86a18a9599770f2724fcb385c9c879be9fc9429cb55d9be2c44596654ca5514e61f230df61e4659a7f2114d54e42a88a516a89a085aa26531b) (k 7 15 0x4a4b946d2348515141544d530e1e5c8c394a4a1732954646908a9d062e8acec5c525624c38ba1e8591754d6517187cee92166b921e8db0e5254d3ba8d145753345ec26aa8a5161e8a9478d82c3174ea94b31ab4d42c4ba9b1ba08c4c5d4d9ca4327)) (k 8 14 0x123246599be4151b54942ff5142a4b387a2e8db0c1f61645d1ba091742d0242ca1a2f232c28bb149a93587a368ba256216b4d4d48d2168122e42e469fa9ab150b34112b166b542c51b45e5248d0f5342c64f050c342d028da2e828a141563296291716a8bca5aa20a186812851794b14cd18a6ade692a8ae449ccd247412d54a46a523fd2709cb1caba6a52cd588a54a5723fd274edaa27eff354abd8e3613958b349db562b21)))))
(br 112 (br 139 (br 156 (k 4 7 0x2da6868aa7d2d0b48c34d5fa2a5343) (br 100 (k 5 12 0x14e8d28c234c2a88f2608c1328ea8928a8d88244a943290246ae4a12365c902ad) (br 184 (k 4 6 0x53b127919eb912d414a15c8d2bb) (k 6 15 0x1290ada24c12b56711260acca1a48a134863a26f256c969a7493429ad45215c8a150652ac98b2cd79252acd0f52bb)))) (k 6 11 0xa4a87274851522b3f4cca1acea38cf252a3cfd154f947454bb638cf4fe431b11599a86938a4973471435154a59a2abb4e58e304bb5c4c92cd3933d1590c2c6392a176c73263631e1723)) (br 100 (k 7 15 0x1091413fe3699a4e21ec391a762b6ff49e165062a204a10c44584b6c858c12055184cd49489aae61642dfe4d6125062ab31865c5722e542b0a4e2e2aca6b612e29aa841b67d2b4a1529869ab06922e54f526a211bb890261cec61aa74f236b7c9e825b4b916260b234594c5c54d612e5278ba661355b6d2b949d618593f5850b54e1222b3b54d274fdfe4ec9fbfe3721) (br 96 (k 7 15 0x5652711743e929a962cd21eb8a8ec328e87a9e43e0a34ada18e8da282dc3d791b70b66882d3d595150e42e7641426a6dd3e968dc3d4761ca49aa524a45c9424a902459b7352ccc714f9acfc9a99eacd261e24e59cd5495dc242c54a9aa82216b9b89274568f21) (k 6 14 0x40a2e638895867f29081829422728194b144fd9a3fcb930c3fd0bb4b7a1a8db289350b48d20512cd94ac551504336e2a0a6a5cc84103352c5764d61e9cab2605915849fac65309)))))
(br 161
(br 146
(br 100
(br 109 (k 5 12 0xdf91a56474ff8d94f26e2f2923a9d9ff5b236c551cc99fe3fd468dc2c8dccc4858a99a1327) (br 89 (k 6 11 0x10f266859e45154a709fe508bb225723fd5aa315b49cbb8b9fe84a1c7fa161f42f2b612b10bb4ce1693a5721) (br 94 (k 6 12 0x9494e62a167913b504e18da4e7f933848bb29c6fabe9fd6e2e87236529fe504c1328513054227572a30a31fcc250a82708cf2252249dbebf1828d9c29f8e15462e9390b4cd3f49e1321) (k 8 15 0x5cb3d4f384c146d334ad094fd27292a0949a8869a7f499494985951aea6a1bebb272c533cada8ab89832914658c2d022b2a7d46424754f5149a982b8ca57942c760f25f9632918243cef0b228cf2c46794ee11630b2b258a972929e53ea3212c9292525d98a67a0487a4e5d97f5b42cc71704dc6cbf48e52998609c32951d1d4cc589465fc2c4dc3e6a276b1474872fe562fc8e949a2a9f510cf5a523a2ae260ca5278b8df4cc5a4c133d7326e771b425272a293c5e429f))))
(br 112
(br 103 (k 6 11 0xa38d90e5d9be91cd50b2525da1642d464a4a3c78b14a4b96fc5c8da6693a2f21082d452d5d946b3) (k 8 15 0x6fc5cafacc45d0f3fd7243eb29ca12828515bea7c5ca7cad1b1be60c3d775122e5da9c82a3656539415625391b4aca790d1c2fcdf46d769ca8e29ec14fe569d9394fd1b51e4651dfe2b650583170875e49f37cb34994f3f4ed2b8e8793fe13290b94a66aa4ab6bb9299f90f9593f9096693ccc8b98e59c8dc5d2b2faa9a362b52b4a8c75592b4e68b855295317651a1f1717ea7c8487cac1d4bfa3a3a87a56c7609492ae6fa531754cacb1eb62b22eecec717ea7d4c94cae4629ebb28c7fa56c74cd670b))
(br 96
(br 144 (k 5 12 0x21699aaa2e68f5930caca1667ced4f4ad1728e6696a61a2f270bb85a4f09) (br 132 (k 6 10 0x2cd0f236b798e5196f5d94953e1f0b4fc13e5ec6e6a6d90f36e0a1473536e1693ccc2b491b885fcd54f48cb35da3b29) (br 164 (k 6 11 0x1275dd3b3fd174750b236a28a5e2c51a7f7730e3a9d9774ee569991b4fd6f28dfe5dd3b3fd6f4ce1729) (br 148 (br 127 (k 4 7 0x73c0b1d3515f336372b4fc82a8f6f) (k 6 15 0x11b2ec8d976cd19a6da378d30d474cc669868dcad3b167564cd28cbf8b8a36d8cd52e7e9d8a8d2d5f5065699c7461a3a6da57052b28d9869dc8c66a3a4d4db2fe365198e36caccd66631edf0b)) (k 5 8 0x21e828d2ff30c67c9c7fa4e66913690adc75558bace9aaa759)))))
(br 132 (k 7 15 0x17681135414db8594e94976a1089ad94a9f9b6b14843fe0a3292746ca990534c2c9c9a73323b295088e9059cc2ca21430b4a4f25a45a61699a52a113585a665a6538140ae20df2752a2b5465fc2cb8ca496aed229089fc3c49d1291a7e4152d56ce43ca5a8292b7158af4638b8a066a4fcc758a0a908b896282a6aa9a430b23b332e28eca57ab9) (br 144 (k 5 10 0x85a8e999875930b4f066da5858599f3b14f85caca8c5ca394266a2f27) (br 92 (k 7 15 0x2dba1085ac57a62b52e0ce5990a2ac6724a5c148de42371794e045095f5f68a9aa0a314cd9cdc48590b46cc568652c0885ca5436912258d647fa3aa5ab219b173fd0b476535113f94922315424a6a349) (k 4 6 0x166ff4151720ac311734d1b919394ae7ecd)))))))
(br 98
(k 8 15 0x858a53fe0a8ed048ed44b91332ecc737e16828a0a665c96ac10b93356a99a2636149a59b71d137451826fb34c38b917334c34ecff91ca44b69643e0a5896d5e5692db292c751505496694f21f63618b9604c92a4cd1559fa9edb2a264a92afa674b8e96b2825a9871b0b1549664aaa30f296668c12cd6ac77f899b6c952c4a0a66cd14199c154793c4448ece4a59a6d8a7c5d0fa596542d2982ce4a38b0a8eb9354c92a63a6cc9f8b96f9774f18f6327e6fb34c3ac73b8593f30d638d90528e8f1fc586669f5fcdf4fe4f21)
(br 92
(br 148 (k 8 15 0xdf4cc85a474f45c6fa668ba9fc71235893345cdf449174cfa76722f7315fa7986416666f899d9e2f6d11db2b2a6a9679aa0a4d505569232d4d551521416dbc115fa790b52e66619be53d0b24d4b2c62e4cd1730cdf2ea6a99260ad6dbb51be8b9fe8d917b993fa5a4682ea491905b0869c5cb530d2a22e93558df3fa8b9110b2d55fa7a36516666190b6f8bf2c54b8be144cd4f37e1630e3634d1b29ec18b8835d647791be28b4b3362f49) (br 133 (k 6 9 0x4b50517e48d9a4b56382ce549304b3b244b96353e6625e7e639714754d48d3f6fc8433666639555256b11) (br 163 (k 4 9 0x111524bbc6c1053e96abf37e4e91aecb1) (br 88 (k 5 7 0x117484c337d75222a89119ca429fccc8299291a2365) (br 178 (k 3 6 0x45e22a893fa4a7333) (br 153 (k 6 15 0x16d4ec454913a8dc85390bcd352d4d49d8891b90a724d54437e4e8795c90a72611c249e2246e429ca24a2a1e939fc6fa4e87a425de36bb) (k 2 3 0x11146d0f)))))))
(br 86
(br 148 (br 164 (k 3 5 0x619fec12cc85a233f) (br 188 (k 4 8 0x2fcb12554b22ecd1beff30d1d) (br 194 (k 4 6 0x8ea8ac92d4c11a64aa36e1) (k 7 15 0x60aee9fa47652d460dd5454142cd3f48eca4a90b46d17ba9179aa0b6128a5aaea8288bdd4bacd505b0f344fd4152d235a6ca5a66a82a8bc11624896a3fcc348d1760a225159259535515c3b522230d17608c35e91d4d5456494570e7491a2e8ea22649c391)))) (k 6 13 0xbb4cd495a5512d2a8ac4a3a16dc8c1417323c952b49625a94966c4485a665a97b3911b99a8e25e16c9))
(br 164 (br 74 (k 5 8 0x1512a4894a4a88ff94b0490b5499aa21fec194af443cdf4fe6694a16e1) (br 62 (k 4 6 0x1273fc93a8b3328a8da0a7fca46da42baa0b0b) (k 8 15 0x42d474a53330c909c28898232587305664a482c2d3350db4a39218594549e675513b3fe1694927999471b690a0b0b4cca096b29508749984ba1f0b4cd1e0896620b0b2ec94921416162fd762ed361d508a2ccd0baa8a4a394137c61c5e5258d7751527998b19aa9dc857541616350e14ecff8591737e52998df30cb510585a66948749492799976858d452d69538de619be5adb5424128e30d275166636d21416164fcb3536525928e5dcc349d45998a2c5c6fbfe5236c70a77215d5058599451527998ff38652416165d87fc2cbb5447fa772924f333351271))) (br 80 (br 182 (k 5 8 0x253112531d51493c850524287a4f392d29f9058593999a8f55) (br 188 (k 5 9 0x61d3d77237632471d25285a8eff515270e1a3aca4fe664161755) (br 194 (k 5 9 0x46d92ccc856938551105486165da673923aca9926a9c329) (k 7 15 0x20b0b595474cc6aa6a82ca43057e515623059a4e4c9305b6a5aea90a0a4d242485929c88e902a0d948bdd4d54d50594994829214e666b2911a38c1384d5416527d082b04d5444b138652cc8e154a542ed92b29529c92141616325513853999d546498290864c8539999115a6caa891b45d1d4165391)))) (k 4 7 0x99a8ee130551444545c369)))))))
(br 164
(br 149
(br 98
(br 100 (k 6 10 0x1334544f8de6f91f1727f1b3fc7f9e439915224fe49d4513b1d4ed2e42d0f44517455be23b614a55346d6adb14d4fd3393a2a4758158e366761721) (br 96 (k 7 12 0x1b6c1a97254eccd117c1a4e85c742b699c9e967f9418e9753ff062451d3fdb649d0f24f1b3fcb966c44a2a7607743c5cff8e8ff4ed1154db621e8b9e445a2f7d24a8ea2ea9d042e4d288a859b29125474a2c491da08496830b216a8c750246c2a54eff8891d4465321) (br 92 (k 7 13 0x5aaaabec45454952d22e8d899a529588d2c46e96790792a5021feb325ee250887d3d1b3fe23051024894d4fc6d88b3458e0a66ce4474d529e7fc14722171d2f4d54150215f9fa9aa11bf55414b5888b34165321) (br 136 (br 72 (k 6 11 0x13622e8757e97271754abfd1d0957fa3b830d546e4e8e9fedb2be12a51a6a532127e329023d92e2d62a5054acd) (br 68 (k 3 5 0x4850552aa436d531d) (br 64 (k 5 8 0x6687d2545496acd9f9ec8ea5c5a5211450554a94b3) (k 8 15 0xba0c4fa368cd3a9aa0c42152aa4669366194214ca46694a8e87fc15553e96a0955285a8ede439354b550924242a9528aa8ea523e9445355f4a6422b4552750e1d47d155b63fe0a1b47529445d4aa1669641fe8ba94b29c882a94296426dc743a88b52b3552611860f63694aa9142a0874295422856bbd07f20d429f34d9a1ed15296964394f0f694bfe0a49cc723b156d9a4668c734c9f4e469528c31f46929505116296421bb355271)))) (k 7 15 0x56d4d2173f14238c54b320a669dc3fe0a668ffba92d5329a5e9aa82953c4a82504a1145052f4d5548cd504a094a5e9aa28aa4e2948a51f4f25a47fa4e8dcfcb340850a0aff1ff1b1478ea2a5ec9d123fd5349d0b2cd1548c8539)))))
(br 89
(k 7 15 0x304b9354186c15c96b110afb854f30cdf94a6693834cdf1a93b2949e3a193278a8b90a761ca61f4b06fc46662bebfa7f9f4ec9fc9cafd3e1618f0b4fd297fc8421e7fc2d33608c95e9aa6fb6c8b9297fa1f05)
(br 170
(k 7 13 0xd19a71d3fc8e9737fa4e21ee14e43fce15fa0b1117ec9ad92745d0f51eca3fcada771743ea2bb0d53fe4249e2224b21415c228a7fb6d2164c2c9394db6ac6a2a7f331632c69dd4d4522eb2aa74b64a4246cc928f1d31e2315)
(br 80
(br 215
(br 138 (k 5 12 0x1a393a3a931fe22cd2f494b05390d593c8461a4243a1ec9) (br 133 (k 5 8 0x13e9318c5297a929926ac8418ec1324d5939fedb1c305) (br 93 (k 5 8 0x4a4ff4451d1c25ca22cd17a9548470a2299a429497b05) (k 6 15 0xbf45d2528b0f46d0528e9982569a43b3488aa6db18ebf4152624282a3470c4482ae4863fc46a0a64a4cc20e1476b6c2a24972b8bf414ea43cff3fca48da1e7f9aa6f887a4327999c29d))))
(br 188
(br 100 (k 5 8 0xbd23a8a9aa305155497a4fafc93a528eaa2a3a16db) (br 112 (k 5 7 0x176639454d552bf2545d87b94b344494aa3a1705) (k 7 15 0x1152528a93e25c7b2949f5d8ff114e4d314a3fc2ee4ea530c8ab3622a291130c2eb3652c11334a51566c8469a425292760ad42352a52a421ec9730446aec611fd9ab90ff476529ca425caf42c71b2259aa2a727f8ff90972d5)))
(br 233 (k 7 14 0x20a4a73b0f37d5f3fc45d2633505325218aa8e4547f27666485055d86ac861611751f82a9ca4999ab0b6d97c4ccbb42d824cd4a37e2a126c137d3f243154cd0b20abb2f91c87a2e3a8b530d2622f8f43cdf8a87f22666416168f1825dd1d3fcc38893324cc3468e130ed2a7) (br 206 (br 112 (k 4 6 0x66a0a4a8db5b17685a0aa5) (k 7 15 0x948a50e62b1123a2667fd2c7913393a3abf36ccd8886db0cff33652c1484529112fcdb25434c8582b50cd304ff94a725a50545642bd085c9ccd3fe224549d90b546aa2a24cc35f8a9c2d296d88bc550ec9)) (br 86 (k 4 6 0x30e5266b0482b842a4df5f9b6c9) (br 146 (k 4 8 0x21ec150422a8b27d7e6db2482c84e1) (br 182 (k 6 11 0xc115c752ec9d51cb4d443356aa29aa82ca46a9931527eb4a2a6096a89182909c2334d538622456d2a7) (br 26 (k 5 9 0x182db0d5949768ab34ba9aa8ac850538464a425a9726aa0a70882ca4614559a7d) (k 7 15 0x8a9125db3466ad5394840b549b3652858c24eae44ce429c972bd0bd2a57e456426db24889154d4b594a42c120ae119a828878ab651d535514d5416521b75b22f4d3053f999654d488dd47936d05a38db48505859212a4cd3562a7d192609722e4cd2f4c15a90b4cca9ca682182bd1d4c930890a0a66aec4492e9f9833328a82c2c448753569a4b9832915266c54fa1d)))))))))
(br 71 (k 7 12 0x13a4f9155291153b046693a5a9aaa9252e11825386a98f0b21e415ff29b190ba990f19cc7499a635460b36668925214a6fafd9266a4229dc3250668fa5ab04a698289948933f85fa4282ca5474e860c84871c3052fe16b9) (br 35 (k 6 14 0x2daff30ccd60a3a389ab112525db84549029084a952bb4cc88c2ca5a7e87c5466a3b29485821829f94abf252cd41494a55c26a9f46f9b6c92169483eb0482885966f2a54fdc2908db4859325) (br 62 (br 215 (k 6 11 0x444cd1730525493a4a90a0a8793f8dccc46cb99a71d237055dd1c3054d4fc978da0a1265db34db4161e4754f5162f29179909334fcdf31d7e3fcd56d8bcb84b54a60b0b1114a50f609ab15) (br 224 (k 6 14 0x2367fa52c126a66a0a52b8494b248e9351d440a37756494a2449b2956a548444552957f654845fcd45da1699c15c26a8c166a245e59290922668c114ea54fdc32510f41652a38a999a16b9) (k 8 15 0x254cd5da6636d1185a421e50f23b4194b0417e66d6d255d9054861646e6694b8448a5290b545f9523fd1743d2194a8e85b240c7adb84a94844aa4a54a2e87a42c11175fb257614f3f0c7498e6a9a244ad34970db87a2e88a425ab065258d4553ca9a4a90a1ea2c9e661b6a2b04b5354c985de446c66a768eca521609ab1507324cd385a5237e6622ca90ae2e5265dca54713a3f9773320b0b2f8d58a88ba4c5751c4eccc37eb699aec70aea649b70b454ee3fcdf28e8ada45a99a619528d1fe618db8ec454fd3))) (k 7 14 0x52a0ae14e470ad28a96b21324122a5355c31116ac11411459248915608914762266a0a14abf14e44b350570ab48d9057f8926393a7116a294ff335456097a4a5c29510570a42474e164c943247290a8ea8969534ae14a4896a6692abb308bb3f93a1ee5224d2141616b9))))))))
(br 112
(k 8 15 0x8360d534ecd32cc56e369f91ba9a767fa1f291298ba7e2b6bb8daa7510adaecc38da4ea9d1c49e9618f5b486364fcb312e62e7f1b54e522431ba3a4c15aa31825ca54bf8ba4282a1228e954fc7722cbb3169f4863622d3f27e1ecf0a3234b39499e9fa76a7067c3d5b9a97a9096643d2193ccc2e5466997628d8224e53e66a3598b38297e14e44b04df34c51a6693acd2a3043594682acd3e295671575b2cca11464397ec163860b0a951223094a36b0a59859ab582a32fd7a1669c99385192c6aa2c11824ab3e430b)
(br 132
(k 6 14 0x10f9989536cbf8599f3510f52d6467c74565279da9687a362e36f64c90c9ca7c3c5c676ada8b1b85a7e5391b54d4b4fea252d3f46d0f678b8c2d1b26ab2a0a416b30f99af499aa2cd)
(br 100 (br 127 (k 6 11 0x47429d294fd155ea8c8ea1f592fc459464552760b6c5190e6dacc61d6f9d8afc2e4e9f8a8da4c14fe3721) (br 135 (k 5 9 0x13330c52d1b8e89f2ccbd5c94b4ce4e61a8c52d595ca4e619e442d474a63a999864ce4edb) (k 8 15 0x1673b36ca594ba2ab628b2945462d6586939276d94f4fc51972cf159a991e56e8b159dc5c93aa254e2b210285829f9a7295469652d7993a8e9dc7434d5f9d869a8cdfa7aaea3859d664e0fe60c9e422f57e49db70b0a52e5554b617331726193fa28db8ea4e136bd22c4da7ca5cd461c8461b6d1e2f4db5f85ed657522c9f24edb2fc5298721d793b49cc31b71d1b6bfd194b5d4bf484dbcb91d30c2fe3a61a8b3f5a49dc56ce2f426d7a5fc74c317f27159b0d16b71b))) (br 96 (br 144 (k 5 8 0x11545d4b5914a14b0b46e8f652168dd04a78a23491abee343fd7b55) (br 148 (br 127 (k 4 9 0x8aae659d4531e7eadc6d4f1470b2365062b3b) (k 6 15 0x13e59a4d5914666a04db8e935564cd5dd2c62c878e98b5cd724758631e8b1b54cb3a8f3b4cc2e4cd14e5c99ec3a59a62ccc336ccd998cd30e370f13e5697653d7528e1e348db53d3b2fe3b0b)) (k 6 12 0x14b3b5555930d2751c51e4e9dc6c2ed478abfca59fe8dc3c43e4e9dc2c8da2e5d9465a5278590b67a8f1d))) (k 6 10 0x33c82b142d479408d250a0a2cc8154446a444ba7e59a857b2911b2368797a8bcfe52cd05da94cdb28cd53d6a62a82828bd19b055657321))))))
(br 146
(br 112
(br 149
(k 8 15 0x42d33454a29ff5148453d041fe96ace0a69869a9469acd2385a7e3fd53a8890a94850bf60d4bb98aa61a847d8aa673922a9991b3fd53a8899d1d3552d3f2da8ed46f23fd1b9094729d0b6651da0a248595142d3322edf588bf22459ac42cd62a597f515d853e2f5142d339c90b2ccc146d3f90ae4544ff5951b4cd15438bb3057e90b24a9a666997d4cd3b51d4f43d4b8a915bb887a2b513d95f474ff9f93b3fc3250b50af22f4b729d1e42cfba120e4629cd2992a09f453a3d823fd17475830df8ba2a99d2d6729)
(br 173
(k 8 13 0x161545392776f22a511bebf246a3a669394749e1651e37532369da4e7fa3a51cff82cd499915424937fa1f3f1398aa3a57cafaed1d8d92946dfe9f929545094e450646a59bf674fe1e5153f4754b455094e64e9d93914669d9c9cd4e16c726aa9ace8e899c154b4751593a7e2cf154fd27415fe1b7a9b4c306a72731e16b32165459226ac9cc8ba99aa5d153bc48a2a76b9c08b0d153fbcae22769ad55710aac8d83a2c3eb221f6f2b31b54c64a3b4531e822ed5342cc1b26a7c3c619671d23b4131659aa73f4d65317)
(br 179
(k 8 15 0x2de5151d6345899f39949418ad2c2ed06a5aea609165162b3b0cf5e4bf5d939949a62f53f176c78a85faeccf84a3b2322a5ca3b332e2a38a3b228e914871468bb265222e2e53e5fb057717f235d9473262b1b22a13990c56762731546e7eb58aba371551ea629c9f976a998f1591bfc8aa1230c9fa2e63c8cd3bc93527ca5c5cc7c7822ca5512ee3614f9a91496cfe662f41834b518f269a3717649bf0f2a2566e264b6e64d6faa89dca5795450925aa097e54541a3aab535e91d5050f2ee60a2b4748d8e4cd4f30a4cd9e8acec305c132579a399f4190953192acced291599dcb4c9d062f0b)
(br 167
(k 7 14 0x17651c5d0913fa598d20e47295949ca7ea2a531526a20d755554b8ba4223b239fd454727294aa24868e8292991bfc94adea3891a7e50ca547d29926fc3d2723a8a90945646247354fe1f33252a0a8aaaa72272a9e0d75334bf5e92954c69ce53b1a7418b85be769ce147fc56430b)
(br 203
(k 7 14 0x14b4e53b11b8a93b46d5fbb99e9193f5317799aa69d9fe8d99e55e47350c1272cf45555a5a4e8da1691abe9dc5c99aaa52d3b4ce2a5e4b11f51552c8499a7651cff49d3b4cd239a893cccd34ecff42d3e216bda99534ed23276a0a470b2ed156386fb3c9dc54a9ca62e30b0b54485b3c9da97154ce438b)
(br 209
(br 185 (k 6 13 0x117575353252122a48d1763cc99493b8591767a3d3f266454b9425be51e1664a844ee1699a46a5acc51e469393f485358da1649d47a592799de44ed06afa3a2ae6755) (k 7 15 0x19f3f4d517082a2b2751cff48ea6bd9156393b54d239a8a5d05354ee2e19375212cd52e7f6122e554639f51246d334ecee17d364fd712771724735b088bab441276af9dc2fa6c8e2771748467cd51fa9246a9a2e9395d585094848dd467e96915425299da1785))
(br 215
(k 7 15 0x2671b5ad2342d3b24ea998e475059a93548d3b8b899dd487b367f6128ea2a7eaba2e87a4eb5a4649ea62aea8c861785266416a63fd3b54d239a92929e7e4a62ead063a829a987573fc8aa533f51e46939274fd351474fe2b214750548d179d88e993292b29d993152eccf486362f48b5ec9f2cc87cfd219995522ac2c84b313927ea6c7272939559dc5e1773)
(br 221
(br 197 (br 83 (k 4 11 0x48c43e529199e40a771742cab484ff) (br 59 (k 5 8 0x49d0f2a6454cfa0a8f0b27ea3c6c93a1e9fccc85a66aca8f23) (k 7 15 0x1792e4a1212aa8ab2dc67accca268aca5284a54b2425293241d0a4fa177295c5215c84f967295057150dcc519724a9424128e2cd9e8aa66192652e43a26661cd51731c5e2f51731c8361166b8aa69fa2ead27e9199e9b246426a64cccf48e6a24d159f8cf8b8cf57cff4fd662165dd1d15638651043fd1b1668e64aaa8926e425f))) (br 89 (k 4 10 0x4cc61577afb1eb78de67c2cff26723) (br 170 (k 3 4 0x13b48c67c2c9fa4333) (br 80 (k 4 7 0x4cd2318e8ba968297ca3a6685afc85a2ea7) (br 62 (k 5 10 0x1094a4bc9fea9a7cc942c94c5c9fa2b2125285b1c63ac23295a22c85b1d7e11663afc8e45d4fd3) (k 6 15 0x18e89134ad0c9475125696433cbb455458da4e85a8e91a667721699a46bf1567fa9c5ea428b98e474592fd2a2f4955c8d446d3348e6a4594b5e8ff46e428b98e47))))))
(br 185 (br 89 (k 5 12 0x49c2ed5f3064eabaa2a0a8b0b1465dc8c93a173319e93a674b) (br 170 (k 5 12 0x2ea66b06aca8f2349c8bd2d3b1059aa468aa7f3318e5de2e82c2c85a9699a7f21) (k 7 15 0x1bf3554d1742cc922b2122a6fa166493f456424fcc745d0b37cc913e64977213b89f31d1737d0b27f21324fa14a55a24ad1159098e7d2f92145d4f8b2a64e62e4a5479a94728ea5c553990a3ca3a6645dbe8a915d28a3d4ca0c5e1664a8451d214fd27a58a9ca4cf2ed1519e8ac5cc74863618f3f55d4791848e8e9cd4c9ca3721283178588da473513f3f4866779))) (br 194 (k 6 15 0x4a5355acff4ed2742cb7a767fa6b23246b32168ab1d7114785a4e91d4ca9a9696a6a28b4b42d5394c5c24687ac29ad2d5394ae2849233fd1b54ea33f24e0eebb8d8a3ced2d5461721) (k 7 11 0x54d3f45d3524e7f9474ccff48ea64558e2e34122b450c985acb3b8b93348d539a88ba2b7522a87a12cd22a6794f4b9fd84bc8be48d3329d1242d234ed1e27e4ceaa893b891cd48dcfd175693b49c9dc5d3326691cd44b53bba99aa5cfec3a9)))))))))))
(br 132
(br 102
(k 7 12 0x29e9f22c959a9619f9b61625dd564333060cd53fa59a64fe6643c63ab4b3ae7392ee4608a4395a8ecfd3b8d891cfd390bb439bf3b7fca459d4f24ca72ee464a67e2f4db1b65b5e5219992354cbb46dff510adcd6aa4cea21823e942aacd521a78bb5c51d5567654d3527cdb53e730b)
(br 100
(br 144 (k 5 10 0x58b04cf6864f335445ccb39daaa2bf3ba7aa22f4cf556664ed5596c2cff) (br 109 (k 5 8 0x166c12042ce52b129c9ac2ca78a64d97ea113a53a166f9025a88dd2d2742d8265) (k 7 15 0x5ca445ca0452972b128456a5250b04c59465f8a733ece28c9743e673f2f24fd424ccff0cf1d8cf28a8d2db3852902652b4a1ba82894aa33c891b3ca7246bb4cc2848f51c3d27a58c11368106b67ab6b223cad284df5faf487a4e8583791e67a52b7ccd3b55d4b49cffa9848d4ba793e6794f87ca48f162a5ae66a2c4ff49e7eb3)))
(br 92 (br 94 (k 6 11 0x87ac248969a8a429d050a54a32fd059a939a9a430b216489394f850c8cb34fe1e1b48956ac456a3a8da1ecf) (k 5 15 0xa5cd44cd0b4a52a509024490f2d566aec151d19f3f31c40c8463a42a5)) (br 90 (k 6 13 0x11d166bb43c859760d7ab4fccf49d6154d12911398591d4fe6648a1e1473554d76a14844fccf9ca1e4aae2b112a31d3f8e89749c67d2cc74b53f8789fa16b331c69568205b64aa4258cceaac1) (br 88 (k 6 12 0x7d266b299f910911f6e6d4b0a1797f791764126a9f98ead25a82a2459942142a7cd52d51450cfe1ed488908959a7e91a86722cc14b52bc92759ab6e2bd) (br 86 (k 6 14 0x3fc49ca199a169490b4a52a1d51d2056735102161949128e9ac449657908943986b3609222ed42bd0598ca50b0652a8a673f0a2c2d82c7) (br 82 (k 6 11 0x43e6667976166bb274c74092290a245390548576a1053a7d5b1675e57a908fabb18e9fc3cca5e52a2ed42c1) (k 8 15 0x645294b4bb266545d1644216045d9acb3309511ac8f2cd0210f3ce457d2ed2d48a428920a36c5d99f0532848cff6a53a10ea5a74eabb0d261c3c87a257a2f53f1d63a4143d1d48797640922659485ea5a46cc343e0b33276a98bd5668b0b0b35da3a61a1e48ca52a42d1d29c692eccf0bbb4ca4fac1105289769492127cd22473905fc9d239cc2c9f29c48d279cccc9ca96a2a7e34e670f09b829462452a90aed7aa1))))))))
(br 144
(br 141 (br 149 (k 2 3 0x9fbfd33) (br 185 (k 4 5 0x5054b2d2b8cec9dcfd33) (br 203 (k 3 5 0x60cecff33d69) (k 6 15 0x16933c4fccf5a6c24d8678fab4a746db244fd9267ae5a326f0b3b6045c6776d28eaa93f614bf64b0c4d5414ed829fb345f8acb04c95470a4ed41b48b13167eff)))) (br 139 (k 6 12 0x151192c322acd49cdb15593ab249eaeb385098327a795334c69d3ccd9c94f9aa5b0b1af55d9759d3e49cc728d1e6fa9e14659b24c53059e5c539b28a13045091e4eb262b3b) (br 133 (br 102 (k 4 6 0x11554455b4c91112c1182b9) (k 8 15 0x1629aac2a0ab371636cf3b167635714e6775f2aea0969616bf2b04ed6f1ceb29aae5824da2b4705fccd722e45cb270a2df3bb489d8a85cb7d574dd3c13aa15e8b12f5721723d96652da45e94b1518a59b3d921737117ea791227cc75cd1cb493b5ccac5094ac960c9c59eb259e82aba722731518e5cb068e4eca3b4cb4b7d57a7831f26b99738ab0b47554649712fd834115360cd5399392716c6761c7f17ac7141b4b7e56ff)) (k 6 13 0xc10a7d54bb4ad833304098a5dae58347266cf28e6097336d4b4eeb22f4cf4ed6f648a3ae3735554fa0c5418a27cb322459b159255d474e54214244b25833b27edb8a828f73616771593860d1e56ff))))
(br 156
(k 8 14 0x246ff30c45aa29f8bd8ab34619a6454894159ac5167b2ab252e3a22e638a53ca04a1828d358869a570f48c51a8e82bfc939ff1d0b14158a48d2b9499f1714f34d1d82c2d7a0cf8715585a2f5117ad322f3f66ae449cc39aa7e3fd27959273fdb61622e4ff51acd2b1469aaf428dfedb858c3aa2ccae6aeb0adb59c7fcfc59ec25ccd63a2c4a30b3589465f9b70b28a52cd34fe3b29172c8a9e8ed462e0a1529867f9b77110b9d8db7faf62ac9)
(br 148
(br 100 (k 7 15 0x2f56d14ba2a7e9aadb1722f5928aba9625fab29ac2c584812857b1b0a337d531463068b4b5662e5991795a66514a5b6c60acc6dccc6dcae1e5142fe8adb8db0c6d97a5c966958b385cec17a67d0460cfe964fccf27cbf17ebd36e369d8db998db15ba5a8a6dc5cbf95830696adc5c61936db878bf5053b85c742c67e22aadcfd1d42d6646d3b42db614187a36b11bedb2fe56ff) (br 96 (br 127 (k 6 14 0x36c9f4750f9f8db1b73559d5ba395ba2a831b53c5d9a64396682cec9dc2c53e6aa2a8227d0f9fc8c59a0a6189359cc38d9454d61e2cd2343e7f2b) (br 97 (k 6 10 0xb34acdb11552db61734f3366a53d452e6570f14b3366aa0a57054745053f1b658d161e8e853c3e571712b3e92b4789329d431b) (k 7 15 0x2f48da2b4743d4108a5ea1f3f17695a8e99a0a26a5b878db4d6174f26a48e8f59141a59a60a1b9ab6b3cfd478d869d2c21d26b99a71b958becfe662667d3361e2f4a7a574185c742095d234952f6f22f4695085e8d2a16a63b4518e21d9a4761659a5691cec2fb339aa56a298e31d2b8d93f4aca7cd61e4d53f09d46d15598b85122e95a063a2571b2570f8293f4d44d4d64798a50a7cd2b9))) (br 80 (k 7 13 0x246c33fc42c8791b349a8b2511fe2f59b1509dd753509a2e91abd66a243fccd8aa462f512c52cc27d35216bd10249a6b174b895a6ab393f0f28a99c2ca2a6b179184a98a3fc6d0f11d66c5cbd22eb11175ea74df9f89d2c566b9) (br 92 (br 98 (k 5 10 0x691e4ba9334ec8bdc5473cb0222eb55a6a281059a4c9b3cafa82ac45a97a91) (k 7 15 0x699ec9722491a0ab4a7c1e50258aa2c72a269c5c4991758cfc474d6bc88e5988933d020c2791948da889fc3c51912792561a9124aa7cad23667dc54769424659912796061f7d0b23ca3505588334b240a342cc7b25c89229e522bd)) (k 6 9 0x10b1668292a5a48d4493f4ed2b51d8aff09128d5a21edf62b0c3164621f69505055693553d1705731cfa62c8ca22d246a0b5d2b73520a478d6bd4487d154b5234ad2f62acd)))))
(k 8 15 0xdb5c5352f424e7f99b791f6161656102b5b6ff52de58a8a9e47f99a5e8cdbca2445f32d691d6b56645d7a42d156389198ea3c2d3bb391d5566a2365ed1ea75913e59a5618aaaa3b17ac860c5c8acedb60a5d6d8a67a171711b5950ea3a172b10f45d8a85b6d02117304938aa16db0c349e2e3fd275990b6da8c4f9b6bfb8895a2e878b8cee3619582a52568da1c3154a91171b9a572710b8bab25fc757a46d532ccdb4ad1742c51d0b36e36b0c74c39ab246285297a82c2c52922368a54ab15153c86697b794485f9b77114a5f90b93a3abd10e8124e61cd592a115a9a97a5c4bdb4945335696292a4d4bd5a45eb354f4ed1231e9aacf0f21fa92ce5ed1eb236cb342d17052cecc349e2e306563fd0f42d6618d174ed156ddc493cd592b1))))))
(br 98
(br 148
(br 194
(br 127 (k 6 11 0x1774f29aa3a7e16282a2526b529cdf30c9faa2a6a8ab314e5a8a5952932cc732ee9ec115216a54c3d6243a4323) (k 6 15 0x2373345cdf2c49196234cb1a7e60c3c87c8e9690860c3e0aa3d3c85a0a414a7b6e1e43d233b2965858154491284b9444950a254966b14161e53e2e8db0c6da0a27f5d20b3330e36304c936e2f1d))
(br 188
(br 142 (k 5 11 0x454505735a5b6c19415a4a166a4282aa490ae44fdb6c9) (k 7 15 0x10b4151751c4fd154cd57504b4a9a91a2b4f87a2e8db0c6484aa85715c8b942d1b58983450ea29e3faa495485123da2a53d825053952d47c08489425c9629308ba7c44b751eee30505485114551bb182eaa4b92c68acd0b33061e1624ac3e4690830e43655d56d12ab4d3547888b32974f51e0a16a9320d63504a730e36ff))
(br 206
(k 6 12 0x10f222cd45c619bea8a9e3050546e82a389688bfc7fa4690a0aa9cec505696094264c742c491b050f444879bea945d9aa284555288c3d2346d8637d0f48505444609871b7f89faa43ea66c13263b6d)
(br 212
(k 7 12 0x23a7fb245fe46a6a7e8a966b123a48ac67fa76c11128a96647517608ff649dc53565475053e94f23ab523b3330d2643d1d46cce6a8a7b034b4e4b18bae4918f65369e58d9aa394d2cdff110c0d9c1ec8940b3491c84a3a43055c8ff46d0519a61c54b3588b1485922ec498ce3eb35454ec7fb363ec7419e663eae582545473fe236d)
(br 218
(br 176 (br 142 (k 4 9 0x17d2a52114b54547206fac141460d04c9) (br 157 (k 3 6 0x66c3cff19b2348505) (k 6 15 0x870f4147b46c3261e8b8254c187aca88d2d21415734f0a7cfd7546d523c9124ccdf5c8a7c8d6260b024ceee43d214551b416c6cd29a6098691860c3d2132a539871b1bf119fa8e2d264e5682ff))) (k 6 13 0x1053348299a596044a8f240c8490d4491042f062a59ac47fc44c10b146d517fa3a3fc913358264a228907d549765396a6f91b444b1619222a4c98e9c42fa951e6ce30511668c92f64258a0ab9))
(br 224 (k 7 15 0xd2c089cc5d0b43cb1485055cd3ca7a0b772babe8f660a2a16f0f48d21445054569ecd29ea8a8e6568246cc1a6aca82bfcd2aca91a4282ceca097f5349f4cd418d9415dd69304b37f94b5062f1d2faa08c32e5624753b3fc8aa368e9fea911b3fd52a12c511305b643d1b4548aac446d1558a848ba36a8962b9305116687f2acc1909335060b6d) (br 230 (k 7 15 0x32448515445052c59aa2a768e9fe33582a11695f4bead2951e6ce60551444c1669339096282ae446d86829054451b7f8435dd058e9c48d9174850534a82ae69e24288a5c7b30460abb4f4141a4b154a4282c559a43d21147baadaa68df59c451b415fe43cd548d21183059d89096795305054563b61) (br 182 (br 92 (k 5 11 0x1050f2694ca64a0a7d21e8da3a90a0a64ad4626be82ae6beccc91b0c87b7d17) (br 136 (k 2 3 0x13351cff) (br 96 (k 4 6 0x11b28299942cd0bb3e94e5a91b4febaff) (br 100 (k 4 9 0x30e1edb2c52145d0b3fd1d) (k 6 15 0x1232f50510f48d1545d1b54db62eaea0e2c31f4ff3c844c3d1b1431566a4222b1b82aa445d2366a8a5998646dfeb1))))) (k 7 14 0xa9156b321e6fc8d1b22a87a2e17d87a22b2d2d21415734f21e5945bc3e9e82a222a4958aa4250539282aecfd570b9446fac1d3d7791a36cd1822b653e54df2175d9faa259505a793fa6891b359546d05a08935ccc3a3bfc25cb33061e595fe334db91a42484c182cec2748b46cd55955214266a4395355055c8a0c1565608db485931d)))))))))
(br 136
(br 156
(k 6 13 0x53c6196b58d735fd5f5054f1ab5b5560a2f299d4e43270b1204a9638b5414bedb57249d8153ea6cd)
(br 100
(k 6 13 0x7f9613fee34b60c36dd446e4e2a5fe8eb6c3fd525a9a6b108d9ff4dc3987af90e1e8ff3f961604ff58ee25c48aa1f3a46cffc28b93fedb21)
(br 92
(k 7 14 0x1050b0c9d4f99a961872724699d3e8e33290ccd6142f72414510c1246e252e42a12e241702cca177d105144a15866685ee6da4ccdf30d1731c7fa9e66c1499a9648df4a5a4e6698eb5bcd342d69b1d14dc09212cea5a0a58d36f2c4ae25353f1635b4cd0bb08ada674b54d0b16347b6cb443dbe9989d6194f8b8955d4cd19b85484224694aa43795ad449f91d49e8e204a8a8e95a5965157473564258a0b55)
(br 68
(k 6 12 0x2369536c55a37215a57913f51ce631d4fa59055d95b2cd4d6f853e9630b025d9bf21616d2535411bf6d54bfc6b5c1616f251d335054d6a6421fe7d24490a0ac2a955327)
(br 188 (k 4 6 0x6646d1a6aaa46b1614c1) (br 196 (k 4 7 0x8dd2ca3a7ea0c863a505fea9) (br 204 (k 5 13 0x60d351d504b49422eac1a16a3b3499b0a9529a5aac5154748e9632db0adaa9) (br 84 (br 170 (k 3 4 0x7d1866924461ad31d) (br 194 (k 3 3 0x4fca6c8569) (br 206 (k 4 7 0x2d22b6afda6c25a773412c32d) (k 7 15 0x505214b48e94f334b14848dc768e4b575ada2b6103749e82a793ea3a660c3a69ec972cc2c6c0b3569a6962a516bbd2464b94a7f9629fb0866b06b39b658d862a0dc9f13a8dd863a51d33455755b541909215865ba9)))) (k 3 5 0x161204c15c4a8a3b85)))))))))
(br 156 (k 6 11 0x1152c4dba2a77170dba2a770f49c6dc2c53cb18ba4666a4e10252a76a7c5e0a302bc8972cee2b09630533616b906fc9d3b336166166691a2b21) (br 144 (br 141 (k 5 9 0x15123a7fad4c35e5410a730d417fcfc536beb3a7f3313624da354dfe619b9664b96689f3ff0347) (k 8 15 0xa9d1d992c2b6ae4c928e8ea829fde4b0aa6ccaf264cccb4912ccaf264c5429eb1cfd475c956638a92e5aaa9847cccb537d3f5064e31ca7d4cd527e6fd867631c58ae59b0b0c2af2b9cc94f5453b5fd575e6c22776131e8e2c4c98a854c74b96aaa653d4151ccd85c8c2a4c9a585c99253d567ea0af24fd733049314ac3a38556829da8ec72833f16d554c9a096b272d2a6a7e4fe46df8585a987270b96094a59b1e0aff)) (k 6 10 0x5e4a7a7693ada42ce6a92245e5995a5616690f595477fc144090bb0ae257512cc8a599b61548a949eab1d1867fa4e918c349e2e8d91749cff43a961be8db6cadaa2a3d2e3ac9)))))
(br 92
(br 170
(k 7 11 0x26aa2d45474cc58c2c2fe171d4148d882aed1ba3a7e20b4d61430e0ac123ac0ac71b9989fb7c409aa64ad4b1a9e9f9673385c8419a90b7d172d61622eb1334bf22f0ba89170d385a1e8bd355b99ce456d7653cdf2d4c3a386fb84d52d61711)
(br 182
(br 179 (k 5 13 0x15185a3691a1e8bca50508d982bb274b194d152d2162a30b99c844ea17111338b9fe90a1f39) (k 7 15 0xcd1bcc3294bb42cb11fc9d2d4335052c6529ca221825ecce422baa8c45455a458ce482ca5212c8a2a7ea3ca52d1be61a2e63c446a96b394844619a58aea829832921f394b44a8da63c4449da199c846b79242318da409524a4c15151d4b4c93844f98e54ce521bc9f44cd263f93a8592358a3c42e424ed458293948551276964a5213fd1141562b3))
(br 194
(br 188 (br 148 (k 6 8 0x11b22ebbb843256a619beff2bea3a962b9054452199d3c2ecb18790f918d33062e306374517e90a0b1d) (br 112 (k 4 9 0x2368ea2282a42bb594589874724282a2f0b) (br 144 (k 2 2 0x42d51) (k 6 15 0xa6acac12c64ea7ccca6c2d472673f2665899b5d4b51d14f49d1158e663350585ce44469e6691b7fa8b51)))) (k 7 13 0x3fca470a74b11be8bc2c949334e93337cfe305763350545e1618723295624d54554539446b64cc8bc2c61a66b121658a3c499765897fa6a116224cbb274b15096437d1785a6642c9fcccc156c64a2270a73d3509f44cd3a4a551385391c2a15d861c8ca55893323a999f5136712647565415764e6b6998b14145714d5f5d46129e8ea8b3327282c5e16b3))
(br 200
(br 188 (br 168 (k 2 3 0x11d4e521) (br 144 (k 2 3 0x1294e55d) (br 156 (k 4 8 0x13fa79be5ac2c9d2c72922f33) (br 112 (k 3 4 0xbb42d1d12a46e6b29) (k 5 15 0x20a5ad35755964e49ebab1ccd3f4b51d25b0b27e354c92f4b1a28bd2a69a53e6b2926b69))))) (k 7 12 0x6faed3342c9520a9089cca53309f4ac2d1e2c4b3074b3af20aa5994ad11785a660e1a7c2d334a5667d0d5588fa1fc8292abb20a8bc2cb10df53d1794a164e5212fe6642d33e99f75ea106fca5764fe664fc8ea8b335aca6a7edf45e1767))
(br 212
(k 8 14 0x9ca52bb274b10b5416526490b4ce4288a727d28e85a6642d332c75e24ca52c52a8f06aca50b4989f2a5762a53a18460ca49d3e8bb48cc12952a1ab2329495588bb274b1b3a8448576b28df45e524a53921ce145d1d486661827d2a4932433345e16b312154547498d52f6524e89f31ca92cd761aab348d622d49aaba908c63697a548d430652a89c24d62254642b3da9292eaaea8a9694ac15a55121688a52e12a2aea53214a89d4a494893858c95da844993a44976164bd9488c90a22948d494aa249939415215d92141616b3328a2a3a31eba2c92a46ce19aca5694b44a94b5952942d479aa3a96c4499a5285ce4aea5a9cc84fb79)
(br 218
(br 89 (k 6 10 0x49d0f21e90a0a8ea2f2912a90a0abb1c29ca429d252a8ac490962828a613b6748505999058b96b0b) (k 7 15 0x41a66bb274b125290a8ea88a94b4bf242df2d49385870a5317185211bcdf2d5764e53a58de4949624e921445295ad1785a6624685a0a8bca545474c94b485a5299ce460c844fd234f89d2c52b11bc9f40fe44de56788a424ccdf45c708fe49de61626a828ff476f2892542a58244a469394923295628f))
(br 224 (k 8 14 0x4e97660a84b1105859628f25285acc85a6627e8b98333b38812a5424cd0b599f438521545474985aa4e522d53a31ca92cd7610ab348d62266828ae8eca52d10585ce4415668bc4466983213e8a91669aa425497b3313b1d1b57510520b3315d1d94891d752d4e6425c52145c6d889f46b791265d93a5e6524a43853e36a42384cd5498f793e81bd26a896b0b1842a49f49ca437d7a3698e9d19a90aed4227449a1d051764ec8566650973053f998da8e8a2a0b2944499ce4faad) (br 188 (br 62 (k 6 12 0xbb46cb12251794b344a9292249d9a975a2a5a52b044f966c90bb88a168e88ba373535652e12228b90f45e664152d4d4a985ce4829aa6698321) (br 71 (k 5 12 0x6a99a42a1693274b1030b05231ec9715e52a88fe8596295) (br 89 (k 5 10 0x10521e63a4d510b582aa21aa429d242bb20a90c2c6aac44a5822757aa890b70a4295) (br 86 (k 4 7 0x1514b51d304c91871124729) (k 7 15 0xd54fa4c9d2c4499215d8bb4853a94890982a945c632ec6d274c710f415214eaf54210594a7290aa5172f44eb1c466513e9a8da908cd305215497a334df2742859a609c290aa46d1764eb1cbd328d430595a6aea8eaba9684b83f9868d60a8652b48bd306c2a89292c452a85c24a50b4ce4295))))) (k 7 15 0x1bf2121c94c146aac5c70df94a66859f495085b34bf499212a5764e96221721415664cc999868bca5113852a414b11c260a5482acc588744e966652c95a1769748cc1182649c29cd6ca3a1699f4c90a0ab33eebc37e5299a1642cb121658a575e24d0b0d337d178592199ebcfa8f1be13f94a429cccd3a267214e46fca576216b348ca5222952b56242c858c14fe667d21699a3d1367)))))))))
(br 86
(br 170 (k 5 12 0xa3a17414752d455515a42748170ad28aaa4c913370a2b39152474ff649c311) (br 188 (k 6 13 0x1a4752c458c444451b618bf8e94a42dfec9252a8af43fe16998c0bfd6d33652a895188b04b2aba4a94aa8a82a2a223363a252a3d9e6a828304b3a2acb2954511474a0c16dae1) (br 89 (k 5 10 0x13361ca494acb695451112a58a0ae12d470af4459526992ec9) (br 80 (k 8 15 0x187292d4cd544b123a8ab2464ce42c59b112164e90e58a0ae10cd2953521d057084559a70ca562334b12d62221d3542cb15d4a54559219b2960f045896a415c23362221cb164866ca5995a4c954583af15d37e52549296096a187294e57a42c529a6b14559256d2329535415c39d0b136c876496a668b5888cd21cb1415c260e44385052f6529ca2211b6194a7fa3ac9414b5304cd24644a7e52a0ae1446c385) (k 7 13 0x1832932464b855144539152669c29ca22649c44751564922669526092970941888e19c964589223fd0f47592326221132944582594306ca6529505709f41867fb0652456d2335524a592a88b2a6b2910ec95a5c22d258b34e1889159c845652b1665392a44ed174765285a66c9129459024f952e111522b1d336522a4a570b04fb61)))))
(br 80
(br 182
(k 7 14 0x1332ed0b2529c9522c5925f1865a9be2f1fe88a9c2c4cd36d059486a99b2954a7288882af5399084eb6cb1485924a4c960f048aa8a9ca422cb29515154e505484965453932521ca915486a69394188e742a569908a92c4c9356224556949c859ff214467355)
(br 188
(br 170 (k 5 10 0x5c541414b48ff5ead4b11fed5152b4969a894b41672e1444a0a22c11394457eba9116d962c9) (br 74 (k 5 10 0x334b50a52ccf2e12c521304669fe1ecb370a3b2918352cb37092e5a99a90982a9) (br 62 (k 5 9 0x384c1222a0a7228f67415c236d9260cd426abf709b66096a66aa46698321) (br 50 (br 100 (k 4 6 0x2a49f2f488b6d4b17a87) (br 136 (k 1 1 0xcd) (k 5 15 0x35431c8aa8a3aaa5352f5ad5f91b51f0630cbd6695349e964d60ae14843365290aa2c1))) (br 206 (k 5 8 0x129305114847fa4e2c4c14459a45535415c2505358e854b868a4d) (k 6 15 0x26a8a94a82b84c9305214449096a6a962135b48f2cd8882f57ea599b155945e93aa3cd454a6aa3b54a596275415c235592335821853362aa0a6a152bf3363a82b868a4d))))))
(br 194
(k 7 13 0x2d2cca721ff1b30d1564c84c115145672afa3ae11aa609c31108eda5c26091d4d521305522372151535648b12d424f474fed299b346a952c98888aa1641506e12168ac86721fec10a5a6695595054ed831d0c342aea9ab24d510e1ed2a57d1d5f95f58b865361)
(br 200
(k 7 13 0x145474548e13565264a7367312b48cd4749ab848eb56529c9292c50b2959260e74272cd35642a092921d21648ccb3622505b1415c2609942430b1fe8eca592324794a5625a9112a59a4a571204a9709827d0e12d4d5484c1548bd2ccb123a9ab4a8ab84d594a544d4b14551138592b48e13048ac8511549214467355)
(br 206
(k 7 15 0x4564270b24889927098190aa4485fe8a8a3c86a6cc9c2a2da46496a42d3366923455c3391155142fc95708b31d506d217e216888fb156689ac552a59b855222a59aa5236648ada6422a4795a51554582474ff12a42a0a8ab34b12767faf4d51654d6a24e8b348da68db865224687a2a82a4ee12d48ac86724749f2f4a921694b6d4b0ca9490a6ac84529866993ab10d594a1d9361)
(br 212 (br 170 (k 6 13 0x44485a368aa2270da427e6ab349550535415c25f485d84d546e4220ae12d51b30622a922258a6a8a8bb42d334564270b2485a2a7f90f4151570a2339) (br 74 (k 4 6 0x1664b90560ca47913570982a9) (br 50 (k 5 11 0x609ab29504e1445992825e91569511355414d5c260aa45497a6d8c143a42c912770a4339) (k 6 15 0x1aa5a9624159b2150466c442fccd8a9292a66a82b8441652a2ad2a0b04c909a90290b34b394ad29ca8219b29226225491541444569b3a0b35205712a5c21b735204a948592505827d)))) (br 170 (k 6 11 0x26ae11415463a8aa6a49d6310f1d242ff889c2c90e15c63a9a93351d82a88e188e248ea368a8d530622a2915515352c31d70da443d051055497b157093f48c85d3cff30d1590a2339) (br 74 (k 6 10 0x30420b1d609626a9213059a1ecb370ca433642a0a22709a459cb370a424b96a1267b25d9a48582a9) (br 50 (k 7 12 0x82c84c13844159a609aa889c3290cd23ad52ce526086aa3b29a08cd4762234aa09aa9aca4cd70aa454a439910f42d0570a43390c15493e5e89d305b623a93d957535545a596623b6557575356422750ec9) (k 7 15 0x11d5143552194b32cd242a2ce551504b10a79ff295a59a8ec4429ad2ca4a9575994e62a47539a29299aa0ae123aa0a8ac13249485989d6dcd48114b21649524a56a21c455529aafcaeaca9aac505708908d240893291e47090290a2599243392a59a0c4a9485827d))))))))))
(k 6 10 0xa29f8f6e119a41535455c258ad2182b4b84b4ac642122c15a4b12d4e188a244754742d35217415a5c2454d5414bb4cd1b42e4222a85b84b530622a9)))))))))
  · exact (br 89
(br 92
(br 108
(br 149
(br 130 (k 7 11 0x53c5ec94c315358f1e57abea7ccc30ebe639775b22234d2731e9eb5949998bb538b19ccc761c7c57d5b939a625cc78f8b5d155f4e4a2d266717111a78c3af91157e7e4f94f27c8f2c6661873f23d5f4de5303) (br 151 (k 5 9 0xa892b4d18cc194ebd10a5e8d35292a475aa92c5c2f52aaa94a176df58cd36a8d59cc7c9da4b0f) (br 179 (k 6 14 0x91b54bd29414abb2ae2e2ee0647e4687ac4489114a976879042c6224f14a27cfa9295618f1f43c9f15d334a9740c69588a468b92d9d9654a68a6b11e489111bca54a848ac49b1e93e879e51d) (br 186 (k 5 9 0x37ca76aced6512a2ea1e52d34ae8da4a9ab290b798c451d) (br 207 (k 4 5 0x13b5346469ab8c8c529aaaaaa311) (br 214 (k 5 9 0x6144e6da93a6296b54a7adb652a22f6ca16f917053194d1525) (k 8 15 0x2a299e1493f1425385a6abbb51519da4688a94c6951c2a5ad50fa4ed2753c6f23d0a52d9491b42949aab28b702b8a9cd14b596e94a22ae93c9d955576e229f17b2abea9a9a2de52614d55549d1aaaaa54a5889175dd1f2074f4c64783276c294a5b5331f5c529b95635854b5aa24edf2949f266b6d3ecaaaa4bd7276686ca16f3b5769a596464c545576525554f88f2424f33c291f4cd4a5352d6a93b25b4f5b6ca594e0ca68aaaa4bbb)))))))
(br 129 (k 7 15 0x14e6199e28ae225557112669ba4e91b5493d7c355115167a4a9462ecab58c5ca884e54b715892a45cdf50d3759dab3b17143d6258d0fb3967af90f8baf412a91b193e27ccf5da1f2907910dab04f1e922419473f1365dd8cc1276ce28cd5276eb1d22261cd34fe72107272aee230ec620434d0a9129ea13063a2ad3e4d8cf29d7705) (br 145 (k 7 11 0x1ed6b22e9fcec9faa65e9855d565196e2910f65c6764da7c575624089dd9d2f5e84dcfdab5524e9895331eb64d93f59e77390851b562a6894a052a8890954c5192b1722e51ac51152827d4658a7b176aaecb3892aab2f21567638c1aea53d679d90949536a324aaaae699cbe7f1d) (br 105 (br 139 (k 6 15 0x9c983054f496b8852a4b2f4163a48a1e163395c482c750f1dcec8e9ac2bd0f33d0243d1f33d4a2951f25cdebb1224be3a87aad11) (k 6 10 0x2733f50c9d8d655976a713ba4c255d27e8ea233327648977530bd52676277536a8a7a9253a7f3ba694f496528ea230f)) (k 8 14 0x1053292a369174291754c651b485d0a048face59d3747e2ea794e92a948ea0a3076f55d6350e2e93dac9c963555394f64e8e84768727978be94b3b8b8ab26d1f25e9ecee1ec325e5549f1576314a82a22bba989dd544ed465760b1d23adf9f85ba7abeb55050a553d769ccbe92252afa5e17b42a132f8ea773f0b758a7a5ea2294ace97d4d49878af2524953753e0a2135b97d4d3d27b4993939272aba8a516a31d58cb1a3a9ea1f5b0dfb18bd4fa1e8ea72ab25a9e95b47d674e68a14a8728d058e95b93aec828ade5d27b5897b54bd416fa28c51d6d6747d2752cee2f33)))))
(br 96
(br 99 (k 5 11 0x1175947d24a228aa368fb29222469329d094a2e9549505486569190581a4c8f9273d) (br 97 (k 0 0 0x0) (k 8 15 0x13d2251147494a0a5da544bca3415214ca742470953d1222e90aec2ee9e8bcad03c688492b1f642bbb2840c956154948576991215dc5ea222f1d27d0f4ad2704a3e89f4bd0f1bd1228c87256a248c97c5d034acc2bb9990f102aca2291949484debb9e94920695a9293a47332469945e521766f0de451845d9f499a0691dac2a8fa994252612f4f5058bcccd327e978d72313b5daaa4fa3a7fd245453d1f5764fc8497a0a90cad4ed5)))
(br 94
(br 103 (k 6 12 0x4949507b245324792a5289143d1d16d3626ca53689523cf2d30b3a1c954852f9d8b643d033d89891a48a1c954beb625e4aa53234dabc908b14bd21414b60ba954152f4846f3d9369d) (br 100 (k 3 6 0x129071205295192ea7) (k 8 15 0x9751958f21e61e4f89f43c9b51ac44ac7943d621ac7b26d471f0a358ca42c50a248f28925687a52af081a46912068327655c3c35cac4a53b87a5681a475b588b120d1d4ac4ad630f9987b24490cad3943c2584b9593637d56b112287a3a95ab61590f558e443122244835895c9c94f37d3345d4595a3a6b8f8509629989945cdf8fa0c10a9c9c5212c4de229be4b0df415178f895b7c1941666914eb4c97835a453912d0f588b18f8a2a4a87ac652c3)))
(br 78
(k 0 0 0x0)
(br 106
(br 93
(br 129 (k 6 12 0x11b5b48ccf0432428526c7fac67691a3a82a652912e4155e1ec77679294fa6f171521f467156c2252af43d0a43d6333) (br 149 (br 144 (k 4 8 0x48d316fd454f29f6549d33) (k 7 15 0xaf54529099dcea21bf1f26c854487fa2e8124f1a94a543e9be5462e1f6ca37e3e37e524a666b12c669aca57864e9ec3deca795eff48cd309ea711a5892adf2c6a7c5ea2ab8df2a31787cbc34caf99a5305)) (br 164 (k 6 13 0x45c90ae29e9122e31f4853da8829ef66fd45394865e94ceca88e288a422768ed45214b55997d0c56c2ae4d2d8f9215c50545d2d84ac294ccc564c94a6772713d54676ff) (br 144 (k 6 15 0x14f58d594c42e6a9a9f654e7269e93d4e6633b2774d41499a9aa194355e76b1a9f172769ec9c53d3d26269c7e76ff0a333eca53d632c7c56a4c929f55a885b6b562535654ee7b23) (br 179 (k 5 12 0x4cd6b272b1aaf23276a7bfd0f28621296ab68762caf58d1d99840ae3654f4b19da4717) (br 184 (k 5 9 0x82c24ff49d6b1512c5651933d9dc5c5b4d38fb16a7a4eab9054f53b56e2f33) (k 7 15 0xd0a04a5445233064de5e82f04829a6919feab91f3fca8ac32326684c3c1eb16a7d8c3fd63554ad4c5552a8b9b44e6124ed1148e2fad266415318489ea05058baa43796b3e840d961220a9eced3348c5465e88943589b488a7a82aa62f9904ac5ca94c66645e478f15b4de12998b2ced2325e9ea0b4362c58a5e9ea0b378bae78523e53d577fa4eb58732352943e6612b091f5334a6477b)))))))
(br 73 (k 4 6 0x2567fabd0f15f032522ad5297) (br 103 (k 5 9 0x20691ce50f2071d1214c91a5392a4dabc8e9364e51d26d5edf11236a3a4ce1ea9) (br 88 (br 81 (k 6 13 0x2dc64a1e918c943d2f48e664e64224f33a98d38ba0694cec43d679d89635a4e918c98193b8bd6c9b) (k 7 15 0x36558972b12a43c9da0e3e9490f4a4c92a8539564c9144190e55a5464a050a14a4d92c4c9363d19c81a0cc9368a121c892ac9b3cb4c45ca7c7c8fb1a4b0975b28b654a5333fe561ad6f4cd3e23e94a672b45e1e06fc7c96b5a9e4ca668b90681cac9da564db2440ae290ce5a697)) (br 143 (k 7 12 0x45d49978ba8292a90b4c7925653a1e2052b56c6b2ac4ee569c9928969a5c0c63ba06764ecc94750f9988895b2770fa9ccd170df0ab33408f288d2512129286764dcfd5391a8c9ea524c5394750f12a82a5f2b449534ae46a9) (br 83 (k 6 15 0x2bd2f4fc6b27e77331ed5b4a4ab1173d8d6c19a65593f9dc3cff09f90a2e94ab7231527fa5e82a432b) (k 4 7 0xa4ccc87a9281b4d170dadf23a82a62a9)))))))
(br 82 (k 7 14 0x33cb10da2571f26d09978379b4614389914c7b2342510e49906469247d1b6420da7158aec5893d4847706d308e2875da144bd594853d5d9262be90aba85074469b5622ec9b67b1c8bb4a184211043090a369c51110a36c857610a449152113e439b562a3) (br 66 (br 73 (k 4 6 0x12b48d03242af10f58a5e9ea42bb) (k 7 15 0x489466b2668185b69ced2b08f95b1c2a2b2cbf224bc4a28a8704425ac8516a221a13912a2b288696d64255188b8fa6d2136521f335883d49c619091731c91d75219eaecaea5e9e8aed44434b5460714b92245266811b4516b695a4f5d58ca469946212ccd4d5d45c97cad215d8b11635da2c7c5da3e1c67a266546be4523c910c5621bc9936837ac471cca4289)) (k 6 13 0x1848d2c521112a8a7a9492621c1ae42408e28d5d9224f51f638a1245a6650451767a25c9134d634528c38830922814f4b1484fa1f561244b1228b12a8b133c94abcd32e9212349134cc73294725))))))))
(br 106
(br 109 (k 7 14 0x171526b6a9c9c23a955264eafd0d672473f1766fcdc33886398c9364a148d5e8ea1252ccc12ad94c54393cbc266a1aecdf2c4d94564f2b087474cf8d693a9576254d957c5c4ad7612b4c92a84aed5eff) (br 129 (k 7 14 0x608f244a74c9264a12544758242916056264cea1c9d76638bba2a1c1f4cf8e9cc37db25d92a4f5293664e9b1272251d5d87d4451d2253a51a94498951c5764ea22545294559250abc4ac49d371587e29d6d762ee7a53e2aff) (br 153 (k 6 11 0x12b48d1722e93949398bf09064c9d1d6090a49d161924993e4ac9d3147576871214a6465ea929f8c92849d454d995848c954caec50a762eaf058993275d899444c9519152747957942a5) (k 7 15 0x2aebb62c8495eab9be93c5cbd13984dec5d8554c67a49e2a67c842bd366c9173f0609b2bb24d294555e8ea624757b4fcdf8f8df2828e95ed911d5346126505a79bf1f4564e0f61fa5ebb2bd2718e93c7dff2b29e8b8484eacba3ea8ace8baec5da2ec656eaa56e723fcaf23e8aa2ea0c9c8ba4f5795d4c53ea68ba429f91f4a43897a90b0b512525f25494d265743))))
(br 96 (k 7 12 0x111176446572708b4e8fb1d2bd0928a1ff495752192a2a3692340c4a4fa2ac9c5da528fa2aff3a857424ff56b24849628a8732c62e2531d4c5095d8952a62c515959ccab93897a4e95aedfedb1b24989345a3a474ff2be561b31d2be06c7) (br 108 (br 129 (k 6 11 0x24d6b5352310b11035a752923d2245d565dc9c8897a2874153d494964e9b09b4e952648895e8bd4395a2229d1528f31cfb1d08eacec5a2c93a6d2b4e92b56c9d2f4959492b17a9b47956c3) (br 145 (k 6 14 0xa12b4bd0a9c8884a14554566e3689b9f5b5554ea9297a26cdb2ed2b4a9cc8488acdc5f20cfa9292a571259f91d425164dab68b861b7c9b2be569d1094ad62c7) (br 109 (k 5 8 0x14f4a48f2ac8e95ea7a12732ec2a73762c4b4af9baa72b39833a5a91424871cd5727) (k 7 15 0x19c9b4e91e399569ec9c9395f2f47c8e91d2ac64b0d098b85253a47d6cb59ec24d2288a3a43a12ab93ccc398ae8faec64a222ecc737e3a618931be39a225b992499769131c639766fa6c4cc2f2226b39b0c6497aaf9391d26c99a4e39b0e3f2b)))) (br 100 (k 8 14 0x73061ccd628b40cad33c928ff2568195c919fe6b8a84949329454618e28f49abc2be468ba3a848a9c8d2b28a9399e9ea6f17398adcbcadc9c9e92fa9c8d1f0851bcf664c7e8fa5e93cac264568a87e29c0dfe11233d7421475496ba7d94aec679175daa693a3e47e8681a52177234f52947d437f91ea312b8fa7a49d453fc6b8a92b588ff49d1d4244947b7fa3a93cad762ecad4ae8630e968ffa8aed2945606c7) (k 5 15 0x22c9b136848e6a3048b0d275884a8b23ca72418a148b0c994e8b144a3a5792384b7c8495edb))))))
(br 86
(br 92
(br 100 (br 94 (k 4 5 0x1448126cd314e948a2a3) (k 7 15 0x816994a9b30c48d4613a6b28cb1698b127e91a7586c7052b0c9b63cac4294a1a64293a638fab118ebf3348a2c4cf31c620554e95ebf28ccd31e92294851ecd336851a9c8933cb140c0c19e9d31d7e45d03519369f)) (br 102 (k 7 15 0x368df30d44928850c295a8ca4549c4308619489552431a2825aaa4a494aa31eb20bad463ad2a544551662474e240d2299033e061153e2ed8e16dc559047dc75ac4ab35d92863dc6aa56494df599a2ac4272456983691599526061153e6391b26d525848f88a28c5c6f062994a89542c444c5554a6064f98ea495305) (br 108 (br 94 (k 6 13 0x1c435244b125c929464652a8d2b17e97a36ab1255f92a49562518f64dc0c38955978914a822a5d62d3) (k 7 15 0x48cb8a3ad309ea34aac4492ae2b12948b0311114ab11e6072b0b8ac51d4a51122b1c4ac9b2aeba9f20658a4a4f865b88c44da221315c54a874a51114a2aa4ab12fe06295258b9032ad3e6d0c152a5349027d2e9199e456257d5891a5292b294a2c5c6f55622950ca08b455c488a149534a3a1949524d1aa9)) (k 7 15 0x556a294aca9cb4c2f8519324d9b44d97d2309b4ac8a47dbe9769ac458afc408e26f91b1070334c21b0d62c711f2c5a65f84b95e47b4dbe34d568901b5624aa0a9b31e6fa5c8f6997e11e5f9fc9113b59d1e8fb7ca96188330cbf81b3c25d9ea713b8b9564f8bf63577586060954094a82c5d0369847a56c340ca322482a758ec1))))
(br 100 (k 7 12 0x127334214692bd3a63c7427516539626088b5ed1b8abfca523a6f99a578cd304a52be362eb1d2bd3a931b253a2a124c79382bd8ed923d2929e3a2c4a7207157f94adb0f6458c71d4bd19a84aa6369989d3fe06a3057a068b45cdb0834e94ea99187fc0cdb2a62a2a4db3d94ac3) (br 108 (k 8 13 0x2f44257a88c6d33094a228d254b195a2e2c58ebb0bd8d8952228ab34ff95aac8d97655834a748f31cab8e88b2ad1d275222528edd450e3a8897b5524698a14baa5420d1d91d144697a8dc55fe454cf152a1945514c491284488e223ceb1d12b1166c0c46cea4697a4fd474cd374bd2b2532748e3a1172dca193aad4f47498a3d2231c8f24f1b5784aa82891295047ba2aeaaacc4a792a45a82c1137a0c55fedb) (br 94 (k 5 12 0x224911aca7284b10b129db64184a443588fe8f619462b956df1b681946c7106cf) (br 88 (k 4 6 0x4564e50d037f87552b6ccf) (br 102 (k 7 15 0x1fe55a2d112848a942c308b5d94661a471727c31ad18de27c5b1b28248a22ff12667a3c22c9f2185aab4c88f4487fc744f9568aca51117736c15823fcab4cd3d4a452c55430304451d91a621ed4a995d8818c2998a8f20954553252aeca344b1c2662a67867c6cff618cf30d46a9) (k 6 12 0x5da746b23cab8e94b032a49391746cb0b1aab11b498c681bfd769e8754f5122448e9fe24d5e7507d3a9465225275235058ab6c3f94ac7)))))))
(br 83
(br 92
(br 129 (br 100 (k 6 14 0x1474cccf13a9493648ccf25d634559446aaa239423e93a908cf278bb2753e4097b252464499e0fa44b3486284bd1f45a484cd50c6b4d9944e87d28576a5) (k 8 15 0x11a58a3b4512e678aa1f42d2ec1458a3b2507d828f22ec9b9e946651b41ac8a25c7b4085583e8da4ab12fc439a71d36843a7a8290d1b54a14419224fa745d89b9e90f1dd2b27d6282a944f8a1c45234c5363651d62559b08989b4cf589590cf2256250ca4a892247ac250c764a1529127c90a245d9133113f485314f9767b13e54b3e0a19e999b30520ab0c76aa1ec890b1235224a458a3634aad06444695da426d083369124f42b344094228c82ac449555918f619512cd0a34c6464494abf4189888258942cd8787b1cc9b1fc50aa4a52753e19aaca428328cbf6f9860b19da0d0f27c2bd066b1067b46d9ebd0993299a19a4e9a699928116bacd484a92060a414cf5dcbbb4d4ac1)) (br 79 (k 7 15 0xf239b3466a447f2a44ad2145d3348daa08195a2e1b642d52949d6092b2a5b246c73154a54cc6697e90a2f23649bebb1528301ed3133e368b9cc95c3d9a3f88299ecd4891b43d826f92b4cd175daac4895293) (br 94 (k 6 14 0x94a0c5fa3ad509658a624bb64df24a4eb244a4b128546549552c498ca489668a3879b26789d09d284cd3d8454ba8ca564c6d2b2363361e46c7f6a91f43dbe0972b4752eab09746d0f6c946c3) (br 84 (k 6 13 0x1299d9373f245210872046ac3d4626d26aea4248c6c66cac56d174ad21535234c5aa5f92119582354bf6faec146650a19fc149d05f43e7e8d93a8ba15b2c3) (br 139 (br 54 (k 6 10 0xa5215033b12f40cac1ad216a8854f5b25f8c166aec5799a9b04bad2811025dc8daa66840cec9b69a8c4090620576ab) (k 8 15 0x1eccf085698d395a475d082ced3369986335054be57490832ed634cda6919872112f4f5112c5050ab30d0a3d91ea5235b267820d0f48e7695b4c8ea6c3e882d6d238f8d6bb6a835ab64da565db548d64a041e49d24695b3e99b4d2e4ccab34ede276d348e7e4ae1e18252b648533c4ac6b6992b4d91f1f4188f66b5db542edaac9235024508fb54c940a661769db64c9618354a52151d259928107d40a66bb2ac6b69830502d31822846b41502bb30e564f17648d469f9864ac5328da632469ab63d91f1ad764db544157657a350263)) (k 6 11 0x14aaab4d0508fcad3948da646d23519314ac98c7cff277235db549111b4ad2f3fcbb277236aa4a4699ec9))))))
(br 109
(k 7 14 0x851b515414952367fa3446a82948ff82a8423a714c5b26fa4250531235215493250af42acff6c9beb12948e9361d515948bd426362aaa2d35157f91b3fc7f2454ac913914258a15155793346cfe3fd1628a98a64c9364ff5d85092aaf475bed5)
(br 129
(br 100 (k 6 10 0x88d14679159b9118d9152247594b344ad375d925516526c91b8abfc28a509553a7fa525255d2f4a192c743fd4f8ab0c4e81d46eceb6a4a2ed25a1912508faa5) (br 96 (k 5 13 0x12b1aca32ed05949164ad6b39857aed554ad638d9437f956cd20a4ea3ad9) (br 108 (k 6 15 0x2ad29c2aeaaa9418acc455ddc5e9636305f98a2a67d1439d3c9d09b4ad3a2f5564fd3133e531d2568da869b92b46f3e50ede16f2b53f0eff0cf8e922c3) (br 88 (k 0 0 0x0) (br 103 (k 2 3 0xcd274a9) (k 6 15 0x30a422ae62a194a3fd212c8fa1169f14a91946bb475421fe8d95699388a13c91b4a4ff284734489914a8d28d2223a5d9225f296224149526e95c553d4cd52cd))))))
(br 97 (k 6 12 0x82a2a4693a0eb1b4a4ff66aa43a92b3da548ba944acbe8bac45087fce51d20db2bd09d51854b34bd8db3c13b155494ac9) (br 85 (k 5 12 0x13309513e41a2d9a6793a16366cac9b425b25ec6c959826f9b2bb1769fc5c5ea86ff) (br 93 (br 139 (k 4 5 0x11d364cd15e3f8cdabc8c2bd82918d52bd4b33) (k 6 15 0x95b248737c64b04d91926087b44b541ab230a71b3fd2b4c8a550922133233fc31cad826f9b2951aa64a3e7f93309dabc8e569f0c98d841c6e560c72b20ca37fd241fe7545592325b2a9)) (br 149 (k 3 4 0x1632c67fd0c6c99293) (k 7 15 0x1b29b22c9faf43d9164dc84486c619f21212b6a8a9bcfe46192aaa8a848cf5ed24669926c97a9895f3f1aa355825e8bd6499f2151c6c52460d934dcfe375b24248484a629092b3f1dc364e69f8dd0c50d46930e64d95f171212f4af8da2f33))))))))
(br 80
(br 95
(br 109
(br 94 (k 2 2 0x244a9) (br 106 (k 6 12 0x304c73fc4da627f8ffc2b5a2bd312b67bb88c0c9d451163dc74ffa489f4ab64117496ca5229299c9dbe89098abcff294b24aac437d6321) (k 8 15 0x2654a3d8a5449439ea6631d1b5fd25918ffadaec2252342a7ebaa8a49a4b290ad8e29bb250a0f685a2a4a48d259491d49439a367f9f4ea0db4d15b3e8da89186488fb3f0e43e9d60a23a7551438a6e85137368f644c151a1d410872b8a352ad9036a128511e75496464dd1b31e7e11eaf3fd122bc42aed4a494850bb27e629fa46956cac40743985a7f932312a5213aa4a0b24ca12bb0af3ab652a07b57a1254d037f922bb0daa492ad9468a79cd030992cac284aed4ac1)))
(br 97
(br 102 (k 4 7 0x7fa2d17484950772c87ba49238b9055492ad9) (br 82 (k 0 0 0x0) (k 7 15 0x2469d09d214274b238a928d4592b2451d4147d10a5d27440eb626a928d54a2e17c752528d4ab64458592569545db2b10956cae410a5f4951617ca33b89590a8b1dd218a8f624626cea5f47c7b28a48c5552c9)))
(br 129
(br 108 (k 7 12 0x5d32444b548d48c95976559372719a5d9274dd3ca78cd91a2b451164d95626c7d3688b4498235646525231b64b1d24636982b908725646414c9554829926aa249512ac126f1548e82177374e51d1272b50e9eff0df94937a0a3b31) (br 93 (k 7 15 0x24688ca51b11651bfc2994693042a64692349216a7cab1125157555475496463fd1b5762ac91fe5592aa52a4939feb124682992b922a52836c1515164952959ac11fe8a9234c442a2482c559a19d1b52952589234c572c7) (br 88 (k 4 7 0x325312e49f2f4df156c7) (br 158 (k 3 4 0x2528aa7c75) (k 6 15 0x105214d50958e8b212acd4f9225c9be37daa64a4c751aa355127f112529526097a414a32362449f82a4c7f669b51d49367d0546dfe37e63151aa649be1aaff8aa7411ecd3549d95893275163355733)))))
(br 145 (br 93 (br 108 (k 5 7 0x24a8ba2c58a829511a64a828eaa4368ae64a828e8853fd62c7) (br 96 (k 3 5 0x52c5cc9484a9) (k 6 15 0x16322d2109d458ee90b249493b172368aaa49099254ae4b109927c5f4aa8a2354142a2a9288e91a855d545455256488509b3fa6517529524a51d44484a4ac95c962c7172df))) (k 5 12 0x1b24fb1d2108b8b92a4557a549be4548966899235252751b6382551ac76ca8c51a4d2b)) (k 8 14 0x48460a22649be254b952c5c5e89f174b12984fb24d5364e619abd4846cb1d4624263a7c7525526152d931d5629ab4a63210a62249f49946549625c9b2c75dc6c22ce61fd2622a3393ecd08db351d2bcff45a4a8bb6445e8649b1ca18a999b7d56494992227fa2d171168bb248aaa49899254ae4b11fe45d212647d22c1ce3e2ca559ac11153ea4a0c649bfd168b8ab325524ab64ab8ce2ae8649b1c64b7d772b)))))
(br 143 (k 8 15 0x132424998db1cdf18e934ac06094a934ca666fcad2a4ad3b28c4993a528da9b8b81fcac6346d3b45d0912a3294a4d90a58a658e45d4f4cd090a358b7c9d5eb4c24d9a5e9aa2f5621fdbe37d096caac1064ecad0f46d3b6381d0c44152995a548123a48c5c2e902a96c81553b5559458d1465414a55e9212948164b0c4a89527d17589022154a8e87b25e0a212c727d1752521668959b47b25c8127d2113ea514666d6d92334d94146999b1727d212a582bb) (br 149 (k 7 14 0xab324c334c5d51b1752a8299a699926aca457899a2e972dc6a99aaf6992617a40b4cb737d3645cbd3555618e551e44bb2586b1242a48da34c9b24a82ca57a998d360a745b9be4951712a58902df55a461be360c5492066320482aa42460a9561881a2eb122e4dcbda6d9125295622347b204a54a8a525e0a13e4aa652545d33668c72044b94ab1246cd267216489090c2d1bd82bb) (br 77 (k 6 10 0xd51023357a2f4df3691a52ac463a069097a9d0c990862318da4f90254aec355be0daa52048d37d8e4f952d9) (br 71 (k 5 8 0xab1a661b64819a69d146498c961956b108bced8640e46499a640cf74f) (br 167 (k 5 8 0x40c4e926919876b1a66ca533b24281aec99a063d92334d3340d7737) (k 7 15 0x34cc32ac519a6819bed90b1699567f18e4f9569311b6395e6f9212f5a681a748b92a6698e54a06bb0c934c2b40e3634d5624c7f3d89f2a5212465293ec734cdf32469b057646c7b1232951b6393e548ff27e06bb1b258aac5e236d9274b115f37e2e8198e2c53e54aec8e13f1b24cab1ec63a064faeca624c36606589a6ab18e494994ce06bb2f86493eb11829d23ad90ee8ba4263aecd737)))))))
(br 77
(br 92
(br 100
(br 94
(k 5 8 0x49444c7c9d23e8785fc95098d86695e48a64409222693b0945e46cf)
(br 64 (k 4 6 0xbb11f24cbb2ab548ba42499211ad7685) (br 79 (k 4 6 0xaf07191aed03354115215da06a5) (br 129 (k 5 7 0x22a24a50d7231dc22897a4831a16ba48d8e37cc7a1ca49299a6a94ab1) (br 49 (k 5 10 0x22e8faba90c8d760ffa8ac290c95098d89d61b1d2b) (br 99 (br 144 (k 4 5 0x52a46bb065a6830d354b1f236cf) (br 24 (k 4 7 0x2229d1c4990d238dc48d1763db323891285) (k 6 15 0x544993348d1c4144995da5267852932498d66798430b36e210882294cd214e237e22447322252933c41146ba45))) (k 4 4 0x2ecc31aa42b4c4ba472b)))))))
(br 106 (k 7 15 0x4742467fa3e991630937e422466b62c58e471f2ae91d0e2ebb01acce9695e9523e9f4c9522c6aad452947e2e4c55b6fcac37e3e9181bd2a29d3c4ab7e562548e9b4218ae44a3e5456f4f46b47d7695a3a818b8589b267d3c8fa7291a3b092568e99e94c5d7ad311f45e56ab15b5d91e14a91aee2e949b2364a1cfc4fac5bf0309f5d890a0d552a4579529f2ee131b) (br 108 (k 8 15 0x1234ac9f2a4bb08d194a52748a5150519448896852957a18897962bd4ad0223d3129e5da1f6720b2b2fe0626285194a527552414bd20441903489eca34ab0c28882c6caf4090559529588a2d9c52a3d55b094553c2064687c74476468dd96a325131a390548a1e2f5054758e30d0f2ac5e90ad32eeba122bda4892aab2346e7e2c52a27f1b2ed3f0908896295098c44b14ab0e563342fe228d204b1256064ad76df) (br 102 (br 88 (k 6 13 0x12b40c368ba9f2e2286912348994af41557a4f84b550929be67a468b9769f263031a655af48a1ad1451c8d9bd7b05) (br 93 (br 130 (k 0 0 0x0) (k 6 15 0x6f0a8a63234a88aa28c742838a6248a4323ac9230a8c74ad1740d2637a6412a9290a38d44914c5331d1314a90a37a2e92ca4262994a899428df11)) (k 6 9 0x1230994a63645e06252bd255a689117818998f95669a4c34d3294a233d09f2444fa1f254263610548af521255a6cf))) (k 7 15 0x10a991bc4aa0a90c25a65597e122d34e84ec742ba0c9143c6b61c7c4be4a8281fc6d21532416124e62ed327cb72ae3e5fa2420d2234932438e2244812ab5b615654a4aa40c2a1286a25c8babc2b22f6f1cd0307a39a652a829715649cd1d2992ac4938b663a1e4e49cc5d1d0b14849548c8c39a3f0f69822c94c3264579529f43e36cf)))))
(br 106
(br 100 (k 5 10 0xa522622a08d958964c28c4819b63e86371094a24a5456066da374908bc8d435da36819b721) (br 108 (k 6 11 0x4fca336c2c6066d8bb5253f2f4db23b0345d3c4587d22c894a8db19e95588b15ed041cdb681b7c31e365d9b709) (br 88 (k 5 9 0x4e5156d9158d91581abc2472b45a121332b4fa2e2bcff49e06bb206df) (k 6 15 0x11b2ecdb146545411095452a38c8c4ae467faa29e94b2112995a4690cc57625691a921b642bb2ac5da430336d2623691d0438d444de0695c85318a851c6c6393e8ba7e5ec8e3e236bb67a6511))))
(br 102
(br 129 (k 6 11 0x26299244c9152468fa4a8bd2351d41512d919248a4d3d2948d93e58e6e48e5617a46c8db216593151291f5324452a2654a46ce22644ca4a8b8fac7448956c84992a5722d22bb) (br 97 (k 4 8 0x918cf8daa52145c630cf8daf433e368b) (br 85 (k 2 3 0x9333cd9) (br 149 (br 145 (k 4 8 0x951228b097a52abd8d32889b2c7) (k 5 15 0x24c4a97a45a4ad945407f11d8e2ba368b8c69923491499928894abb)) (br 93 (k 5 9 0x254648e648a2c2cf2347c8da3f434c892c8ca547d15648956cb1c8492317) (k 6 15 0x364bd23c47c846cb1c338e627e4594956ea65fe46cf224a0b655224ad9116849471f283151224fb3c22495a0aba755e892b651547c6b63926324a99271f90c6d171253651f33e3743))))))
(br 100
(br 68 (k 6 10 0x1032ec9193e5e89f2f636364b14a6066dc9ca5176518991f58e90834a14751f5164f8995e9b6ff129819b71d) (br 62 (k 5 9 0x27cdb31c428eaa918e548d49ec8440d764958e4ea946ca3e619ec2a636cf) (br 38 (k 5 9 0x8ec8c51428ea590a2b688d144e3151ec5e93ecf) (br 32 (k 5 8 0xb12a4692646d9d4bd1526d98ea518e6d94a364a533d7a71) (br 26 (k 6 10 0x9d154b1174691d420d5263a3a6da94bd121189628d0cf468aa2e8ea5894a45509186a5548cf45d7a71) (br 20 (k 6 15 0x10a588ba4e97b23114429447b33c58a95150c72ee46619b616323454a581db431c9f4863648d7627e86619b73d2923657b25) (k 7 14 0x6ca3e852744e914511eccf2951517fc2a9a1d4a2565458a8f6678b12f6b62f692454679b2bd22a8538d542a484b1d218d9235d8c74851727e860e2a945d86295b73d0c714a3a93abb919231c4a5619b6162592f4a581db44694a33d7b25)))))))
(br 108 (k 7 15 0xd23a89ac337c890ce45867c44ea1ec6d33cd27d0f630e0a5bcea9507113606848819522dcda679cc5bbfc67a3cfa24a670ab33a126d0ce9f8a62397cdf33d2ab10ff8198612b03162a931e462dc8d4499e9d1466daba06b56c9545c0e9e4acdb09b23254256628ea2c37a3a53a0882a8a710b14147b38d5445a0c5f5242f99f6d0aa82a2a4d0f695619270b16764ea191e7124e959291b2acc336e12bd) (k 5 8 0x4aa5292952b124a30d5315020cff1547d32c71462125893a9127e36cf))))))
(br 95
(br 109
(br 94 (k 7 13 0xa93242952537ce24a9122b993150af2dcab8a98e6b152751868484499c23c8d44a8a7511e590ea1cc8595a54268572ac894a8be91578418eaaaa2a89134715488b2bd0963ac423c5f22523579310672455e5f2247b4a9273fc84a244d112955587123c4d262895496ed9) (br 108 (k 8 15 0x3ea34b70693e89f8da449f60a8a84547b398ae449f4eaa92ac0fa751b5155493ec908f3e861a4e7f9f4718a8228c79f9f4234b255a28398ae479f4ea92ac44749123645bfcc3549265b95630d093fd62851824247d4490a5b956127092ac17c713fc7949abc8f58b541fe95cc53f48d5e3d8c315636a0a3d9a42829151c716060a8897424461b8a52889d48d549094f90930cff45c93a067fc542450930cbf232623547d31d2593a12207317f9b562212913fc3fd153a86f0de5648abca0a5282a124691722d09244ff58aec7fa4a84a7d8295) (br 106 (br 88 (k 6 12 0x13345c4c926528aac9c91cc70a0b2932948fcc8a54544e64f31b89995c4629084c485b6a82bb1d449cad2aaf0a6d1e468b927ad95b99c2427c8f288c1455321829953ceaff) (k 7 15 0x11d324892ac9f37c5254a4f87b48c84cc4a890998a42a5262ab27d328883693d1d5211b4fa9913d2ca129527c84aac3087db2a7aa8a95821823da4638a648d2da1a8823ea948918291a7d92bb13231a9598e9944479214c957ca4988997f9331e54a448ff49d922bdbf15)) (br 88 (br 96 (k 7 15 0x12b45ca3aeac2aaa8acc41ad8b4dd432532357a568bd14122751551508d2ac99244ea8a8b5253e97f4dd2b20d2a63c9ca2a4a949038a929144994a929444953a88b23c512ac9946bfc514833e8e248e4a46d2745cff4ac244cc5154d2f8da067f909a694d3aa2ea5) (k 6 13 0xc73e93e47c8c4f9233f0932f91e41a4a3a83e9b44191ea938882a5454484a93e8da4d14a5915e529fe89)) (k 8 15 0x894291aa2a4abb454225235d8855d545496522462aaf15648a7a46a2a07d1c51aab08b44921559d46d165764a48d15f150492acfa84aec594c893105959231511a8489915c731d4b2bb4a96e12abb4f5291ff154fb048da0664a124c90a48917494a0a427d2c24a9331f5172cb04388ab3fd83090e2908823e82ca12ff2ad82990b24aa457623abb448711645dcc73e92a24f332cb062aa515e7f99212b918f68523448ab6a29fe750752ca863ea951507d1c49f529a3635614252a1068e9d5152949546b05761553e9d48d45512a9)))))
(br 129
(br 93
(br 108 (k 6 12 0x8ab24c12c433d23305314f90ab90ae910b17f99a489729508966992609225ca8c3fcb933a360e2ff24516a90a29848b4c526889feab) (br 106 (br 92 (k 4 5 0x20aa7a649ea52a8c5ccfb124aa0b33) (k 7 15 0x1b49560a42305218da0a7d11533e42294cd22aff6096466a8a7f94a3e984a89a4bf86a24652a64d6264aa506367111a4ac4424d0e3488d20c9f28dfe1492558228a7d9a52a228908b27c8d265fe8e9460614fa248d264936688d5794a2949927ce20a79f46cfac92a212aa1d3d5e4dd237f8a550e4eb1)) (br 96 (k 6 12 0x2c2b923691cc4949565ca3b2723a445734f0af244ab27ca52187d3792a47505b091b26eff2cb341647d46d299399a8e8895543522a45964459f5fec9) (k 7 15 0xfa4a8e227d4f989334ae2a4dd2946c9f28e466782ca554a9912a31e42388ff4a4c7a884398a24b6a4a28ece2bc6728eaaa187fe145799b5514b6d2c8a5234891a8519648ab1d612084750c349465799a5926848a8c9315e9927c8da4aa186aa53884493a52d6d3333cfac92aa5056b8daa41c68a488ada9523455fe93ac447511919059899e29499aab230ce4cb3d92b9))))
(br 85
(k 7 13 0x1152948ea4e5c94acf0c15794a5c8cf8eb542c5156f98ebd1229e93f46d5f11dbbac3432ab676792b8ab346193f33cc14c6d624526889fe1b4cf4c4c15c810c858eb1e49a22912e5313fd1222a4495c3aa4d3333d2ad9)
(br 149 (k 8 15 0xcda463189f35ca457163831627f0b93fe529d2526a9316f99b3316e3e88923d9a489722f4d54a8ff49cb918d6230447a668b4f83353111e8dbfd169f2e4b135b64a7a0a4159a52a63151be6cd23359318a8335ae6627eafa7caf13e4a9525b8ff49d628ae0c6ca622be2b33459cc99a3614a57ccdaa474ff4c6528a9294558e266af2dc92a66a8a7ca54559a12244c75313fccd254b91fe5cac5b293129589524cd15649726681fd334591aa92dcb923c9325456cb724e4647a75b2c3) (br 141 (k 7 14 0xc92c4cf1926699f5d5aca6b265299e988abd8cc9ad8c94c66f4113eb8993250934faaa2bcb93fd926b0d933e4a33d314de827319e33d223651524ccf4dd3e3fd27364cf64a8c5195e22aadbfd276486b24d9a3fd256c8afdfd9e8b11517db22b6c5a459e48ca545592c3) (br 69 (br 181 (k 5 10 0x22ed94cc335465ba4e4396257b54679aa9e93945d338e8cf325869d1b29ea4eff) (br 205 (k 5 8 0xd9324cd35493a6e9333d330df3651e192c349d3a2bdaa4dcd933527355ff5b) (br 213 (k 6 12 0x475632c69568c274d59f9fe8bac6afa4f7f267670ff1f592b1cdc3651e192c349d3a126af6a8b74c4af23d3749dff5b) (br 221 (k 5 8 0x15b8ea6257cfcb1ab737064d6d9f2729e9b88319dbf45eb733) (k 7 15 0xc360d573fc8354d2345c4b11dc8a92474934ad3c274d59f91d8ba4f7f07f4cd671f59337192669aa1f4475553149d8c5495e304d9478a32bc57ac5aa0c948c74871b2219be0ced937c992fa2a64b0d3a2f495264d5304cd1b266aa4af1933749dff5b12d4c67e23b3f2636391a4e998939fec958e6e162609b28f16e58b5416e64a463a439869d29e4c66e93bfeb7cb))))) (k 7 13 0x1ab3306f4f9221aa6f21546d9192b1146cf1336a8d94e89f5c85cb653d33efe930d92c4a533d7ac314a939fe53d2545cdf258c9556a62e4d53fed62dcb923a95498b92dca92c4c61fe5ca74930933698e5eabc67a942f6725154f3fd92b1359392e49116d2f63a9c9922e523271338ea7264d3c5e98eaf14a1929d23d222255e5c92d46054b3c954e9fe13a7faf4d6d9272b1ac41adb26fae4cd325875b))))))
(br 97
(br 100 (k 6 13 0x11b13f56e37232f9334ad1f52a2a3d8824549a2c4e2a907d41a4a0b142aa4be3d9414862a153231ece28b) (k 8 15 0x23d2991ac413248cac9591a74255631508b50c4cc6d3a8483a94a7117d52cf0ff346aa9f55205922d062688b2f85f38aa50a0df2be5723524cf4e858cac4ae367f97c7b33d494a92b27295c8e2e0eca9274a352448d3a7f97c515554945f918f624f1b67985556627107b48e4e253236faba54a2a4d122988be46d9e1223aaacf6955eb6458895a7f234e828e4628cf62faf44287b82aa4244833da55b217a3b9531b67ae4254cf4ca2e5ea1223715246287478db3d5210a5bcac2fa2ea48822691138aa4388ff5191e57956bd2225e8bd4447545d4657a55b2cd))
(br 85
(k 7 13 0x14347c6794b172a41f4fe4fd166388ead76350dbe446662664cb2aa0b545ca22df0df8f8b95da2acd24a5791131dbed9938be97466a4d1118ea58b858c935da52cd049d8d16d97fcac6085e982af2945e93e5dc248497ab96a94112a63a4c2639127d3260972bb6693122a3d913412e49f9119895f3328a93c94225315e98f096c94312766a12589726c896a967c5f4859f1b)
(br 93
(br 149 (k 8 15 0x13e4aa9418c9f4ca46ff0b24c5324692aaf47511099445fe8ea241aa4a3e8a95791247ca5445238e88354c631524f98f237f8aad6e4e49e2ac9126123a7a2e99b553e1238fa647d45d2a15e3bb55be5348fc8d5b63952b91222691a388fa2a49f5288b579298e9237f8529bd41264295323ea55170a8a95278b9dca2a628e8fa8b6ab0411a9f2157227c8b4889f2e4914a91d08525646ff2e55212258a4c82aa4d51626a8d549a555ed91311fd233046d8f891c7c7d4c58e252435851f254590e688a8e49917a1d3488da45ccc51511551eae47ec68ec8d3e3048ba4ac92248d8ae1fc44a369363a654a236990fa2c8992250a952955ecd) (br 141 (k 7 14 0xc9424b936425445295255345292b4129b05172771328b6689f1234c93ea0bfc27d3299cc44f9163bc2448dfeb109f99ae5aa2649d163a3a467fa7c84aa5932128210993a8c5051291a953228d4514691bfc92c9c5293b096491554927425624a511415090fa84b25255c8a4a434128288a24b128648e42b8a93096a909495b2c7) (br 145 (br 144 (k 6 12 0x3f5754768cbf94f5fcb9a3abb5503ba3aba68ece475e44cd15ae97f2e537a39f412a63a0dab310e64e93e5c8ee6b12753cafa39575ad7ba8a7b43) (k 7 15 0x28c2c6c9cfa4e6aa9422ec9528cd0e23ea95324e898a651106d0c6a238a22c95c8932756259d176a8a36cb1c45cc14e95e8b06aa12995293a58899425255c8b16c884ae49d2c4c737c1fa86d515ed98ba54d195753d2735927a19430ed8e9f1b23662e5c982a9)) (k 6 10 0xcf4c686334c99b8cd37c97b54c98fc8464895444cd274d51524fb25822b6939dc9f09f9ba8aadb34d5529b71fd5767ca1c9d9f17))))
(br 153 (k 6 11 0x45caf49c2f517399ec22e6b5e92a54d6c579212f5aa354761f51d4ea2c5e844b34b9424a39726a9933f19a649aa5ca63210a52e4a6848debd398d5364bd325631b86caf55f1b) (br 161 (k 5 7 0x1b267af5211176ca3e7b0d75b2424965226466c263e495b249d454c59f1b) (br 141 (k 7 15 0x425231926a973271927322a13ecd15c8f23e37a127354d9e3f8cf23d925c93f2e5b2a90718a9096c8a0b659a6a8a0c9c734259ebd1aa4263e2153a2262a3fc64c25256c894b2526c70cd4c449a7a98bfc738f873109c5c8d3154d9f21) (k 6 11 0x8b9ff1f13a7f88fb1ca913a3faf48ac84cfc5a2c6c9262bccf459211268f99e8bc5dec3651559c892758ea988fd8d278bd6c2e46c93a67af6d64584597b1533e4222cdf49e2e45eb66b)))))))))
(br 143
(br 93
(br 47
(br 99 (k 4 6 0x5750937c2950e588a590b2458e468da12cd) (br 84 (k 4 7 0x1bd5d1ab091f4c337c99a56d9) (br 79 (k 4 9 0x53d331054c9aa609b248d92378c1336672b) (k 6 15 0x1b532429624992ed53240c73b46c82ccdaa66846d32d5575331236ab7cd330c4cb0450d231cc91a1c7f2ad3299b365626684b54c333ccda989937d21a4a549d))))
(br 53
(k 7 13 0x439625291a67b54c906fced1b4cdaa6684389e3b92ed530cd907f4c92ecd95a546a99250c739592b364c99999e91a7c4a8f634d4ab499e132ac99a95918a32ac99274c628695a675134d2d274da48cdf30cd333cc9408a7b0f234ad334fc5c3fc9099ec99d90945d9a30e5642636c7)
(br 35
(k 6 12 0x6fa66d5132cd067ccd3b34cd0c8cee19e5593a77318c9354cd364db1722e9f18290aa448d434851b6499ac7)
(br 29 (k 7 13 0x1336683389e3f9a69930cdf95a5448daa5291a4ac49b4d7d4ac5c33532215264b93a51b1c90982619be63aa41f45a55bb1c5cc313a61b7e560ce6fb3c54d6d3199863c253330e362fb1754d671249f2a458cae462ac93275a677) (br 23 (br 59 (br 99 (k 3 4 0x2133b46ccd) (k 5 15 0x4bd594f4874154a4e96266c5d490f68da7ca32a4277091bcd34acdf45daa6699321)) (k 6 11 0x8db54c337d693246a99a1aa3f9a69930cdf95a544cd236a986699be2c5b264c5c45daa45d82619bea92463252d979be51a36c7)) (br 17 (k 7 15 0x28caea949998635451b04cd8b851b6498a2255946cd33cdfaea54999866f8559de2f49123246c130cd333cc98ba044167661a6635433d32cd4a8d530cc940c8445daa6f99e6191711490c247d30d82a9065514a564833d2aa2a0a9945d9ac7242b9a6691a569f) (br 11 (k 7 12 0xa19a699a47172549f2a48da46c709334d6b3e86324cd348e2e61a666fcac4f95263dcc334c337c999866fcad2a1a74d5a437c8c9190e9537c5ed339d9866fb3e2e19a9928c9d6390f37cc331c87b055283) (br 59 (k 6 14 0x12334c97caea2c9864cac99a572334ece043528b191b5452b2676274922aca366c5ca1a569f1aa87a564ad82a90a19a7091f51737daa2559a45c8164c8491a5633d234ad928d99ac7) (k 7 15 0x9ccc4c132418d4f6a99a19a7d246609336a9a63fa64c337e56951aa0ce3f89e96b552a6f8d96993b53d9e6185528cab2948d0ce30a546d609931706f1fd4d4c5236a9096098648cc36faa419455215922869928d1b4259ac7)))))))))
(br 105
(br 99 (k 7 12 0x4151d32440b048789d10a4a96e49ac50621f1b28c7b48c9625c8f28c65274a564b0c2549d2f50687893339452959220d0f19ca2b251e9908ea5447a967614a9c96c7bad8a9d6cd68dc244ec4b54d06958d717) (br 139 (k 6 13 0xbd419863192a50c4b3b8c5a0c913da5c6b06737ccd59d2f4bcac95a4c23a4e8ee7607e258f73b418d6a318b30d3358d3b8e87795840af46325522ab) (br 94 (br 85 (k 4 7 0x12110a5192a4491edf122c3) (br 81 (k 5 7 0x11b23c8daf6669ac20c4b3892290a7420c76258d6b1) (br 91 (k 4 8 0xec4b46c7b1324792a6b2946fa74d9) (k 6 15 0x9d364b10830b1364ce419ccc31d895906b12749620c37a249d8d8f64cc4be56adb7d093584ce561dac46fa746fded5b0b16fa126b2fa5c25cf68db3c6aa8a8292a529126c84ca66833249137d3a8f)))) (k 5 8 0x5899ed52aca51aab1aaa5599a48899274a515647926d50b16195699b6424c8323d3255b365695))))
(br 85 (k 6 12 0x33d3e54b344cd094f952d52f484b642a49325533669828b97a27e5492acd6f84c4e641a66df45db32b082af4a945db217d626099ec3) (k 8 15 0x2765ecfc9f9ad5356c1633f5e86b12c7b20e2edf1061fe833d909264df45e764ecbd47b1c485aa5497a6c992193091069963c6c484914e8961229d9584ea0d0f8d812dbe9d28ca53584b1ad1b5887b56c4b1ad1b6784ba944bd059590f20e768db1c5556297a0a52946bd12287906a923a95c5db205f1ae564b12a499523291a35a0c2a5068ea7499a36cf18e95c3c9112a5193a8bb65820a54fe36296562c6b65555d91b1c429623ea0592c3))))
(br 149
(br 71
(k 7 11 0x334c14ccd5364df0b12957a294792744193a950e22049d52a62b16c891a66b14a410a4aa5d62d96f84a562c74cc6320592c31612148b987051be30a4a8bb352f6c866b6526334214956c9aa66a5c8958aac19a992ac63a26524e882c0d0f4bdb2d3)
(br 59
(br 62 (k 5 10 0x1826a99abb37c51d335da7c63adc2dcb16c992c31764ba666cb4c2c59a619aaab) (br 152 (k 4 7 0x12f6c9a6c3176df28e991565d986699bf33) (k 7 15 0x4a5332ca99dd499b3469c15214bc324d5095a1b7c9d5d98e5b84ccbb6fa1f8b698d92ecbd304d3355562c5865d5054bd2119a97a43250936a86d429342ed9a90997821926a9436f93abb0de6fb1c5d97a609aaab2dcc58b7a7aee8eb4c58b0f5e6b1864ecc337d76a3a66246bb40cdf31cb71be2de9ed330cd7671862c6a2b289da396551db23066755)))
(br 47
(br 53 (br 93 (k 5 10 0x6d0c99095e5895648a044cd056a9824e8911f5336692364a7c619be3650a37cd330d629519ac7) (br 97 (k 2 2 0x36493) (br 85 (k 4 5 0xd5334c124c92a2e255bed9) (k 5 15 0x4b8feb136646819022c52a528954e90e5b98ed30d34a9025b93e93)))) (k 7 14 0x19abb19ad94cc2ed624e8b1416ca2c4bb94975414df335b2242c128a8ecfe661bebb2bc9f24cab34d123653320a97a43251b299d5423432a28ba662c4bb4a5474cc58a244298e11a1e2c414cd6c96217632d35232767fa24378b11a8468767054aed032ae8e152bb24d032ac81d0e52242c11a73f998b118e58d9eb67d1564998633576588a52f4ab60c6393eb1335b331))
(br 41
(br 53 (k 6 15 0x2545e85ec8e5299a2e972dcc712e5bb6425521304cd37cc94f89f4098ebb12a639eca3a526c98e32457d7498ab74f1b3254cd77030a53fc815d9176caac43b0c6498e5598693) (k 6 11 0xbb51d333642edbe4c8d343e662ed2330cd3a7cc5371622ecb119ad998d9c34e665952919ad94cc6998e4f9566186f31d762ec23671ad0c5d8ab20abb9492329562294b11e44b94b05335b27d))
(br 29
(br 53 (br 179 (br 97 (k 1 1 0xab) (k 5 15 0x311551b2bdaa60895668af6c9be63aec7b2dc6caac25d3f294c1a2a62bb8c72de9ed3)) (k 7 12 0x1a661927512744bd17a8aec97abe4f9264ed1c61a4698ca498983330ff4eebe87a5e43d2fe0881a46bb1ec49aacc334f5e1b26698ebb24d0334cc3988bc8b891a7cc75d881498c737cd934c91aee0612ad921cc92f5874f1a630e8e1a66193f4d3057660cbb0b1a8a0a60d9437ea2d918729a18bb24d514a461b66637f)) (k 7 12 0x3053329a9fa674f0c32ecd9a89971fd832ee525356948e8e998d340cc14cd3f48e9f430cd6c9629983fe5d8325291aed474cc6197658d4f998468767091aee8e51c9330cbb2ac55976a7d0e524fe662c458d9c58dfd4fad9f41bed353e5255986354c733576334c730d620c4c118461a66b1335b331))
(br 23
(br 152 (k 5 9 0x94903a3b4ca3aac9330c37d296a98e66986bb12733186999be2472230cdf588df66a5ed9) (k 7 15 0x10a58ca5474cc6f9326193a49861c15754bd516c86fc0cd330e5224263b4c9f2ae8e41521999ac4a4a51aa6f9835b4cd76364c96193369956324cd15f0337c972f499a7cc72dc7f99a60aac6c99263b0c4bcdf2de9e4fca53068ad335d9c1ac7d699862c5053348192fb2aa26b6c88198e31cd75b14591939ad983515d8c14fe6755))
(br 17
(k 8 15 0x1b243d77434cc6ca67551be5d9b3310de1873125d2329562266c340cbb4e8b08865898ebb34cab4485bac4619bec71beb767156699864993a22f51634c75d8df4be8e45cc394887cc4c19981fe9958917b09be63aecb71826caac878d99898e66b4c408a56397ac3b39ac60cd6a394730e521a6619ad762a6918df5d98622f45699aece534a548c9da8aa3aecb3aa297b06a3b6455a2e61ca6861b35d1a65db7cc398dfc2952358aee638b089f589be63aecb7162ab34ecf37)
(br 53 (br 97 (k 4 6 0x18e4092ad90c6c910ebd) (br 85 (k 6 10 0x5db54cd3049336435562223176cd9c669a65dacaad926334c19484092adf45db37f182699aa4c9be8b8fb37) (br 73 (k 4 5 0xd5252c706f4a91763902d3) (br 105 (br 99 (k 1 1 0x117) (br 91 (k 2 2 0x274d9) (k 6 15 0x244950bd2bc4fcb8b14a8fe975955b06f8debd2648125563474cca50975ea3a4aa744bb642952a43e06bb))) (k 6 15 0xaf15e3f92954533266d5324d937d3e4ce2e3346f932b145c853685793e46b54d93250222e57b54cd37c851beb14aaec2b6c9335768db1cb7))))) (k 8 15 0xc3176df20b331626cd9c6f9861d53c699be378589b3514a62e51d86998c3176df988b11624a99abb34d03a78c337d174cc5da4669a074f267c71868b9be98dff169b837a954d305231a64f956890c75d93a6c8c335562111be3798731b38d46c8c345d3309d594a95d986819b299d3c6a0cd5d905335b22acc3588d6cf5520a3649d176259a661956b1a38df30cab2ee521b3313053f53d37998d918e5b8c7619a655d9c58d56b67d)))))))))
(br 71 (k 8 15 0x57c5e864c9436fc0d330cf2be867b19e932466387b818d6d309ea0e2e979221ac976489ec5cc791a1e31c91324f625b0c17b4357583638c757521698c927ca949a0633c8799ec7485871b17a6c812adf98b64d52946cb049da4ecf81852b6477254c1484cf619034750f69aac55aa68b947818a9b0c6190f69912ab2369ba7697a3a192c346e4e34e1ec72a41ed8655c5c639be37d4637da703a1d6c87a66699fe64ca55a60619e6c93a578d9275463dc0c40d9e879be949626490345cb76cb0c91a42819b240d334bd9ed39d84ed6294b1c952a51718e5799f031ec33e06932669db0c54e467f8cf81b4eb74f) (br 155 (br 53 (k 6 12 0x13d33ed6adc8c5ad5b91a4f334eca39931b13f24636ab15362cd315f434ce2e2666fa466999e66c5d2a4f98ebb1568d94f26517182889fe98e35762ed294cd922634f4ccdfa39674c67303) (br 152 (k 4 8 0x15d63aa61aabb34e432349c999bf032671b) (k 8 15 0xbb5ac5d9a73b46c67aac9da3773176182bb819578b033cdf8baee667fa36818bb698bb47557670d98195263a3640c9f54d1748646698a927d4a9f95627d9e0cf99aec5dac73b162558c75dc6cacac6a2a7703206ff2363d8c745d76265174ce0723b382ecab8b9473b49c45d77331771b27e52983032363d92723c5a0c1fc9f4bd766f99e69956305034fca51ed2313ecf4183664a8b9bf03084c5d2140d773325e7fb4c579b2998de9f99f1b48c4645cc74bc5d95e6fc0cd33fcaea671b48c6a2ac639634ed058baec4fcc192a2e999bf0323893aecd32ac40cc75d956365338da468329893a06bb2acd317697a465e9fe8b93337e0669a0cbf43))) (br 93 (k 7 13 0x2948d2c491214d3274938af12e919f46d2342a8cf609b2a58ba0416242a12d98b9096099a21317a4a543b9023548d1b4772192a334d558d4f24a4cb4d99245624cd4f29f17b095b2953142c0c8b9b248582619bea910a5492e518851acb128d920f627aae992c59ac7) (br 145 (k 4 8 0xbd48517236adb1c4fdb264b0cdf276adb3c93) (br 141 (k 5 15 0x57af5a666992b10d34257a9d3649f2a46cb1c9319a425256caac5ea4264b0c5564b03) (k 7 14 0x12f43c53d9e57c0c27d612c59e2c55e2d9876b0af30cf73318e6f85337d5e1ac5b0b63dbfd875b12545d8e24aa7a2ecf4c53e4951757865d9ebf8ef2728f0f61cec4c55b639bea30a96c99e30438a426095ecf13d8ba4ad904367b7e06ab0af2527b37e0699a5e595332529999e33f364a7167b8b9fe15f031b29ec5e7643c7fcbd3b4cc4b95e6fc0eb6d3))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, true), (140, false), (143, false), (152, false), (155, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 156 = 0 := hmem (156, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, true), (140, false), (143, false), (152, false), (155, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 156 = 1 := hmem (156, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, false), (140, true), (98, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3.main
