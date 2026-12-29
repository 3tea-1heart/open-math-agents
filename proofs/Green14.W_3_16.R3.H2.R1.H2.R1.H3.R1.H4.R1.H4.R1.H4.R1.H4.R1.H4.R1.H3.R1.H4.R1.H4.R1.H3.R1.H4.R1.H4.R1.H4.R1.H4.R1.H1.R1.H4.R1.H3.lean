import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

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
    ClosedState 116 238 (0x204020081000000000000000000000000000, 0x155c774000000000000000000000000000) ∧
    ClosedState 116 238 (0x10020081000000000000000000000000000, 0x555c774000000000000000000000000000) ∧
    ClosedState 116 238 (0x1000020081000000000000000000000000000, 0x1555c774000000000000000000000000000) ∧
    ClosedState 116 238 (0x4020080000000000000000000000000000, 0x155c775400000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 163
(br 137
(k 7 14 0xd15855907b29c919ac44acd444d4c550d27496fe18b6955d2797abf5b22268aca93ac2acaaaa8a7a24b7f57eb7852df77186398ce5441cd4f39a98931ec760e655d4c9e1cc7f19cad214c6286b6ce53d04f54e73354971e54d6f5a49bd474654444551524c629cad24963354f52f8189ca6c4daad8ecf149589426889ace6e2644d1b48baad3354f5250cf9a93339b0863c9cb6ce6b315)
(br 147
(br 156 (k 5 10 0x1351aa9ad6cb10979ecb1b6a92ada7a4f5134d14dd1a073f) (br 168 (k 6 12 0x5645f8d5616b2a589292a50afcbca87592db4b3d8bf2c54b2f95944d342f4a3d1a073f19a6a932c1b22a6ab323) (br 140 (k 6 10 0x12f4f5451224bec2c92c28119a97a7ad09023352268af409f51e0c5d97f6330e2a596469fac433562408cd4f542d5) (k 7 15 0x123454c9064e66b2a2d342b3916269a91b4a2ca66d25918a9655368aa12b22938330c9eadb638aaee2b597ad8c340e7e2f54d52646b129a58de4c8ab650a5aa2a9ad117f55ca18a915a6a8a162ce9aabf4f49ed355ba4dc44be922e55b526e2192912845f9d72268da42b715a6841c555b9e98356cc392b1a60d4b56d25a28c558c2c71ab2c8d6f2cb3f53491b4aafb231522a9ada69361))))
(br 107
(br 172 (k 6 10 0x95a5458ae2a720d49494c189b22ccd67915558b15857aa91a288911346f6c509bdf567495864454611a62ce537526064b6a76d29ab2a8a9f96996a463167233d4d48e4b51) (br 187 (k 5 8 0xcf4d54d2229aa9b511514f6df7111159d4b4aa7b6927a3eadf6112366b06b3a7b19) (k 7 15 0x4be9a9a97a88b0c2c57561a0c28e9a8897a41e0c9ca6f0308567ab683a23531833f89aac53d0be0fb35516793d48eae2da4a972df9fc1f55d7e29a67ce53d4dedf630bd4f9355fade19b355459e20f7160c992ea83af511b6e7c535155a5074b53fa494d9ca22233354456f4f4678b95f99ab7ce523b1e548ca2251906c19355bca8a232d4dec78b1a2233234fd4d18681b3e22535079c935536a345)))
(br 102 (br 162 (k 5 12 0x1a2b098a48ea2afd65712bec94d4649639ace468b22a8c6430d0367aa6315514664654e7f11) (br 177 (k 7 15 0x149293354f4a4cb53726a96e8432ac6d2632b69a2b09193167a58468e24519a9713466f152c29b99f770a91632da498aa88b18cac2465619e8c916ab19cc1c14e6340d43678cf6fd6ca4ab64667a62a6f23) (k 7 15 0x123132588a340eb229cbf2ee0e40e7e24d436797b4dcc55454391a6c64b3e176acd4c9340d9e54c62d65038aa46731615266ab29325ea2229ccf19e5eaa45ea236d24b5f27e91d445fd0cc5ac8bd59511111bd97eb6abea19a262d672ac30c74d94e2a2accfd8556c8927f07518cf3990633d2633c5651961c1f060e2649bf7b544c591e2c4b462c54a1cf6b2bc8a1cb53db8ac227f5988a6a4b53f4ae3377))) (br 162 (br 77 (k 4 7 0x17144497a8c4aa4abf2dab3a9a518cf9a97ab9) (k 6 15 0x27e67c44b199e9faa7352f43f91e152509565f29cb94957ea5a7a33d239789ad45714452ac317ab6abe8c9f43da46838954bd8691)) (br 97 (br 187 (k 3 4 0xacb3d3f143aca333d) (k 7 15 0x4dc9cac288a32af9f46797eb91235fa446162a81a7260ccf2f5521a264a234d2f56152d8a4fd235952d4e567496a24e525af93919ebba1d649aa229e8b5316729185f0cd7d59d25136a5b155f50eb39519eaf8cf17aa93154b2975157eb38b26aa18b19c8cf9b8a6a34bf28cb5254810832452a5aac4678f6bd446b36d)) (k 5 12 0x12234902889a25897c58e9a96a73670a350d63a6a7e91a72b2a5b511aa40962a112d4e56325)))))))
(br 136
(br 68
(k 7 12 0xcf45cbf86fb7d9c33976419226e4959435d95ab5312a1d552d5c895314b518ec357d64a6895534cf9aa7a255830adc08d23ecf521bb8a909bbdb145358a2370abaacb51acb5c53a6ebf972536caad94d2eb5b63458cbfabab6a9d94adcf66a52d651722fafd5927eabcf6865d52f4f633311799c9799a93752d35a89434d49acbd5757eb6bb8abd0c64aeb5f98853cdd5b4bd9f13)
(br 103
(br 175 (k 5 8 0x66936a1d64add1449a8650ce73128622f06b1abca1aa313) (br 159 (k 5 7 0xa1aaa4de7aadd1448ea2bd8cd2e6875918640cc39a9596868731) (br 151 (k 3 5 0x14528b7b5b4abcd519) (br 139 (k 5 8 0x139139acac64f68b512af6d12661962cf97e9ecd45797343) (br 183 (k 4 6 0x13150c44ea2bd8d1b6a8737) (k 7 15 0x5346fc8b6df06cdd45352a2a6dec61a6b5b50c33663b1ad64993127b358193191a875705cc0d2350eaf8f1514d6aeb9ad6bcab77f1639aa878711330c8b6389358c7330d5e6f9895447324c4cd0c9ac0eaf77))))))
(br 145 (k 6 14 0x4fc9ea6ea686fcdcc6cfd2da89715557fa1d6465571a1a32a8a2e9b943c1a5e2cb3f5cd6b54d2f4de7a37eb7451455544f9bf519baa69ea9b630bf6ed594f68731) (br 152 (br 47 (k 6 13 0x322b190689d7ca6ac7354649f8b144e86aca9b6529a536cba1083afa32536cb832ca8ce342ecc32be3232897c65726b9a35b27e8ba873d) (br 40 (k 6 12 0x5a8bf6a8d524e4c35ca327d725a9a26498e145afae57e752b62fcc7af8bf8cada8b15baf82fd5a48b24b59a9458ca86cd) (br 33 (k 6 13 0x6b214b92b2669b4539565d972689866bd6ca68df57eb7970b19a936b6a325ae34a195baf97f831725f98e54d4d9a8d5336da8cde42b7359fa873d) (k 8 14 0x1654f56f55ca5cfca193da5aa6a6cd4539866a98e5c9a20f46566db4536ae54e7f190ad4e59a4f8755c9a22b49f6498f5f1355a9aa2ad4d45f263253927cd718e33be84f946b9354c90a35ca26bf27eb2b1cea50c355376d1933527eafc6445ede5caa59a2a427d4e3f927355b5167b08d428aa3aa6a4d55a50d355a855a6cad29cc76a8c72fcb91aa496a46397e752329a952cd2da9aa2cf61912a5a8328fa4296a6a9272626c732bcc335efa2e4c92fcc73a8d5174c92d45aa64b7972a96685fa9c931fd164e54b54d4d2a6a6cd44ab2a9a9ab4314daba5f1915e6f84cb34b95393e2bc9f6498f5f3689c1aa5a8cf265b51631cb9344ea355356686a91735493931726a9a26498e75286b69528ca6acd22cf635)))) (k 7 13 0x4dd432dec315e4deded7286619aea294b4654316d669866b8aad7d0363d7789cd49a9bf3d29a9aad6afce49ea972fad9ec5dade22f51624619261734d45ea24acb933521a19b4a1d7c33536cfaee54589619ae430b56195a64565668c55c9445c8c641b46a195e4acbb619515edae5fac85fece5da42aad45374bc9bcf49ad6e8b3f)))))
(br 139
(br 172
(br 100 (k 6 9 0x454b54c46195ea299b5f146495424957e56c9c98961adb1a9e86d336f24c56156cd4a296141cadadd0c4c95ac5) (br 94 (k 6 11 0x97b153549c0ce8763d376b853d84a341d762e4d756dfc67b068a94361d7f33eb6b7d8c4b4b59aabe2eccda18ad2ee4e30cb962e345d9575399f2b) (br 88 (k 6 10 0x12d284689765c88523c9928dae48a3458d255c90e244b9938a36bab493a869a952cd0991c48f2aca36b976b5) (br 154 (k 7 15 0xa135c914b42fca78aa7ab52548a96a328f296b14568a35d88b6b95b54483346c6544cf5dd31595154f6569ca342e51a388ca368714a98a4e59a5845cb9a5aa350a33d5a3912a6690a1ac68a1539468b52e4cd518d14c55a4519a4292262851b5cb946944335424a8b930ca1cacd728ac0a2b634e51a5865ab49744556a4ad3927ab54691596ad269) (br 64 (k 4 8 0x6bb14651b43349162a147d2e2950d727efab5) (br 52 (k 5 9 0x6196a9ea2b2b35d6322b392fe24531344ba2b483498c7334de99) (br 76 (k 7 15 0x865dd0c6b98c689cc5a91a5f92ac31ae61a0cb1a874d122669ae4a86320d5a688d7629744559a4292a5a8bf27d8a031ae3e8e6454c5254b5618732d4c328d5e314a93459a15106568e66b95e35caf98ae2316c26889c4c491344adc6927b193f4dd3150efe50ee3231224188752d6156a4c939ae4292a147272a59a6f) (k 5 7 0x454b9a2a9ecacd72de9ea2b390c5516a2adadf63))))))))
(br 152 (k 8 15 0x15320c49eca4f69a152bd234d08d2d5be974a68c6be8a322ca69ab516cd7d469655f55215ea320e4e6f2a22a751b2893af742334915fdaaca8bf4f575a697f3554da1ae3230ad336ca5492b4e69a9315e568c35f99a5f54d3564e548a6cf686c90ea64851b5c469925ab0c791ae8712b6b95e61a5456d6abe94264b36ea27f7550d7e1ae8add579dd957515492beaba929faff3e5255753459547a364cc39782bd87a1ae75756e7b35) (br 156 (k 5 8 0xa5a873526a4c8cf4fdaa64b342d4c5a69519a992d727ea6c9c2971550e6aa6a0f45) (br 176 (k 5 8 0x192a6d145f535a8b5c639763256a48d7a5f98a595352c6a327) (k 7 15 0x4dd2d27a5fc9c93b5ca6a0f6d51492a5aa28b3a97632969ec9cbaacf459a8cd58d815b6fa2eab3d149aadaa2a8763a689fa47276ad4451527a8848d45455d4ad46aca56ca2d34d21c59d4095151532544b933527588bf57d0750d9222b276adc42fd3d93a8a5c5aeb68a6932d70bd53696c8b069ec9c9ad14bedb6a369)))))
(br 145
(br 172 (br 161 (k 6 9 0xc1ddd5759c5096298dfd5519eb3aff5b17b5de7e83acf3d2e6ab95ebbb6654e8a21d8333c812c4d5c6ae351) (br 147 (k 6 12 0x5bcdf16268a624dd5b5ff724dcabd24aba92bdd170616a389236134531caa6456ac24dd511c59bd1533712de5567e97ab65bec6abd346fa5eaba7e9b95e4fefe1a57e872b6b797d27f5133576bd) (k 8 15 0x60ccf17960d6f90b2268a6442b06b13542f4cf5be7e324ad58cc335e7a33d6f14eb799e33daf3f15a29daf2f4d8d7214b92b4d53f8c335cb913faaac69b46dec2b69eb06d39a2bdb5c4197648b72c34c8c32e57a6a8d72e57b58e9ac5155ad9a768d9b64d6b9b95b456fec3aee69cbd5c54db3866972b1244a1344b2a7b619f867d96af350cf40ec626ea9abcb8b7eee58d71b7881cc5375beae2bc9eafd6fb38abcdc535af6717a67e367f51))) (br 152 (k 7 13 0x2a6b4ac36f4dd7f2ca5972a6ad5ca296a4f4cd5e9654f54d293452d59231a96d95625353d6ac9c526ca15364aff65a1afaa92c61ab3d5a6a6596ae5d4bab4b652544ab24bd3569aa2c64abac2a4a86a992fad8a9a9aadcbd75bca7b352c658e9a20e9bd351a5e963535aa29abbc1efa33e6a161aba4e9bd942beae9bd35356b86797b654d71b51) (br 147 (k 6 11 0x58cb1a7f3d0c59ed6c2659aa692d517061ab811aacd5167a2c74dc8d445fa7a4f6a36909fd94b5314bd4d49fd34b1a4d84a6b12b8aca4092f4f59259562335ab19) (br 162 (k 6 15 0x9f98aa1aaf61245816542c2a9316caa1c8458642b4b02a1af467aca5ec649bd44a1aa3712ea5fac290a5f4d26e5fa5f35) (k 5 9 0x2f499539773f0b899b675dc8cdbe7a19ab0d9c536cf515de6a334b8c866f63)))))
(br 166
(br 154 (br 138 (k 4 7 0xb3aee5ce7e9bb5cafa6ec316356eb327) (br 158 (k 4 9 0x56468eb29bab6b0a932716268b5caba5f31) (br 168 (k 6 11 0x1374fc56ec6b99ab592bea30b54feb2b114b49d3facafc2f359988afaeeaba7f593d93967eb4afa7f7513937eb254d77565ae1bead9ee8b67) (br 203 (k 3 6 0xbccc5815856924f39) (br 208 (k 4 7 0x171345612bf31262b135449e72a2ac75b) (k 6 15 0x155c0d64aca32b0d149baeeafcc4aca965dc9ca4a3249d19688abdc56398a8ab0d6c68a63b50afde662509a2b8a4ed2a8a555a949702b0ad2515279ca33ab)))))) (k 6 14 0x262939bc958b18c92baf9395564e932568c8952f55b93b24b6abebda4e5ef46adb865b57b57d5bb992751a069e95f22cd14c581bcd6464ab345))
(br 154
(br 103
(br 151 (br 158 (k 3 5 0xaf30cd752513) (k 7 15 0x515615a5652a7311aeaaa329ccfcb2a624e67e9bf25572aa9ba7eabefc58942989a3b526e8ca72aaaafab30ec5af6b98d74e67e9be842bf4598a6e9caaaabe5c9fad2b8b028c9695c6f25255798e34619ae98949556275b)) (br 155 (k 5 11 0xc32c65fd8f56e8661d64acda5134f4618ad35e275127b49) (k 7 15 0xa9cc56d12d66d64a9ab345159556a2adae431a06b5b4eb99494f6a6d72bc50e62a28524b253d8d0319253a4c7350d9a57955286add65862e2aaa86acab4adb26275f23222b5facb762a661d7f3e55d435895b131566875754cafa6261d4515ba9593262629cd756e7b77026d926bcc5514e59a588c335d455f90364c9b30d435a55f556b235e7b3f)))
(br 138
(br 156 (k 4 6 0x296aca57711636688561d7c669af3f) (br 140 (k 4 8 0x15b58ca9d5cd7525452af3d1beafa7ea29af67) (br 164 (k 5 8 0x54d5b173c6a7aadd5ca5ab7271369ecdcb98d55fac35f) (br 176 (k 4 6 0x89ab75954d3d0bdacabf3f) (br 180 (k 4 7 0x1710a11d55a4294b54d3d6aaeb31) (k 7 15 0x192289655175215b9fa4ebdacabf310b6abf4b56cafd653d2db4598e6457d3f59eb22633f59ea6a2e84d12ea9e93f4f6b3816242ad3715abae54a5ab69ba7f5f9890268de4af8afab5b13557555d37a5ace565379e8acab68b71))))))
(br 159 (br 94 (k 5 8 0xb926cd715b29cbb429aa890c930cd7556b62b90364d4330d4e7b) (k 7 15 0x24ea2ad2b0a32acaec6689ba2aee93ab5552e62eea653b5cacadabcce458b62326620a798d4d55346f2ad93149e7a4c6d25955b3a898adaaad6d3d8c95b9ce9cb09a2988adcc5922b45f588adcc5393a86496b31344b1c68acab731585199ee54668fea5a72ac92f52c5867281992aad658bad939b6a8ab297956e635f)) (br 152 (br 158 (k 4 5 0x296adc9c89ddc978bd5797f57) (k 8 15 0x12b17e57975afa5e10627ea5859ba9c5ca56619924fa4c4bee25eaec979614652f55efe1a26aae74b55d49b895763ec75b0c7d7e86acaae25eaba077f29771adeaca29374bd59ba97535d3749d632c745ade84ad971254cd2f4c956e8a56ea612bafd9557a18bfdd5695b563a5e5cdcb422b6518bfa758b2a286acd6ee215b56dc4b5655922e4cd2248cd6c431ed7b8d1695dc89d7d370ad49b0a6adc69615f4de9775ac9375dca5cbe8a52d5fa9de42ed5b4dd7a52d53dc8bd2b3b9ab95330d132a72b22633f2b27d4e67d13cbd8ebf51)) (br 187 (k 5 13 0x13eafd4427caf37c5f2ab5fa8af2624acab44fb56e22bf51369635b2b761066d8d5f516b719) (br 54 (k 5 11 0x15b0b9a7b5952519addc4ada44af8852b493ac666b551351604b1) (br 68 (k 7 15 0x59eb25664e89d44b09a258ea379171accf4a893d5cc5eb4561ac889a975f3472f9398fb1d6cc0951605195cb2a49d631a28cae6b7d927244ccda8b028cf2c93a265858b25f2746563ad9699eef4bc95949cc7d8eb7af15f44d27a8aca44cc33352f35d3714bafa5f2709fb3a6f63ade842cf5949d13a8927bc95949d6358519ade4cb18ac9ae93a27516c4d8b46d2c0ac28c893d6e7385) (k 6 11 0x1a2af15f8f1ae9f126df5456b3164e4c9a28ad524c9556275f049afb4e31c9d57326b992689a4f2f))))))))
(k 8 14 0xc92b25655b5e89eab727335aa27ac925a9eb54bd89a246aa722ec5d9932156cadce457af662cf6b2147592f4c9465ae264bd0bdaa96ac927a51b54a4ad2c0d964e24ebdabf592b33d2f68b3f17b57c54c934da569cdb59a177596182a6a6bd936b9d64c96b89caa5975b55f898b291b592b2bd5b55fa2a32cf27295975b897a27f7d64a8a5fd714aeca354a4a7aabd9545938d5324afa5765548d55955fac82656b5912b58d949c95395b542356937afa678babdb693d1aa64cfe3331)))))))
  · exact (br 106
(br 127
(br 193 (k 6 12 0x13d4553947d3315a4ad7496a2a8fa7b6710b4ba26608b8a72aed2d5798a328aa3e4b53d45666db0c79c86397e7519a6d97e639686dc1d3157e7b2b) (br 175 (k 7 13 0xbb0b5458fe3994b254b15d89aa9cb96f89537d132c536a913f224a50bb56adb1554a8cbf2668d8e64cd7622dbe4d97f2b0cd0a399a9d5a58822d5a95a9d6a6097262939455364cd7edb08a94aad316dabf899ab4b1315064cd2ac7) (br 184 (br 58 (k 6 12 0xf2bba5ace669435f8b9334c5304bf6d8a9a6d43177193167e25c519765fcc53f3058f2d15d1f6624c5519f98b45262b697f15) (br 67 (k 6 12 0x96aecbf1765fa7c0c6899fc7322d4e5193f4f46d5b4be916ad0db5d5daa45d9be5c8bb4fd4c5699a2b56a4cca35c97edb13a5b57f20d13569334a93f6297ec7) (br 31 (k 6 14 0x95028d5acd254815396a62976a90b52454e28c8f5c9365fb6c204e22fa264ab1c2b4c526cbf6d98e95b24a5) (br 22 (k 5 10 0x2fd2a3b98c53976a9045ab491538ad2d4934d97edb31c28cbf6d98e95b24a5) (k 8 15 0x9b2fc1e4e6299069f9469f05696a5ca9d9aa918a5195a2b56a2b5192059a6095d555725fb6c44d5a989125f91362b1c19a6296a64aa54e3257629ca94faa619abb0c14a8c924d9aa79592b4557e126ad15ab52e4c131414e37b344b2455a62982971729b2fdb613ead304bf3158e6313f5393e5d97ea9a563158e12e399469f15c696d8a32fc5fb6c5f9522fe6a63a7c2fdb64fa5663aa6c9051a9d2bbb97e639ecc61b))))) (k 7 12 0x224834c53f54a9c4a899aa67e45aec17d6722cc622ca314639aef66b5a7cbf2628aace9fb1c5665a8aa269ba328fa6625d154c66adb15a4a8ad26ca329c4a98ac79f863cb51fb38b4a272d455314cd1f0aaa333f44c5fcbe5a99a2a756d8a1ad6b1a8e99cb65795))))
(br 137
(br 141 (k 6 12 0xa53041135b12f45cc4a5538955597e245392b59e33d8f352626f97e63d4c305566f97e4d5394bd9e28eada94cfa2a7b03) (k 8 15 0x117262314c12c4b3419252fcc548898a46cd2a54b569310cf8caccbf2aaaea6a9e88f53cbf4593d464a94d65a2cd3aad11f59a4660b1672c715a98a3259e5a4654b2a54357e2e4e66aa304dacea6ae953575716da6a232db31c8ccd672df0a533cb19069c9393992d2b54a6f972b31665299ec79a8c72ceba2b498a9cab2cc559ccc76dccca38cf56ec6baad22faad2e6722e69608b58d5a4e972b3294b19728cb3e8a25361ae85999e60ca535466aa2fab333c2970ac12669cd6e7a52c458b34ee359b13aa5b0e60d5460b264b03))
(br 102
(br 92
(br 146 (k 3 5 0x9fa8a952569fc0cdb) (br 150 (k 5 9 0xab19e28f199faa6a919e4acd517152b0a046f8e6479269995622e7b48d46db) (br 174 (k 3 5 0x5692ab6a6335) (k 6 15 0x56af6b8acea9aa481a54814e51715a4c5239cb6c8b84cd39b6b0b416957d2d519207616788ca3f63515619f92b4e5174b91b5151736e6335))))
(br 86 (br 167 (k 6 10 0x5b55b4dc9a93548d2b8c9479eabb0327a9ace426c714a8a345ccf54aba33d179acb431e6a54a1715) (br 177 (k 7 13 0x1071563aa2f3f0ff5f1bd1f14ecf0a333c8f25d524d53d638538b93f23db633e068714e5da8e859073fb1e1fede29cde31d1e2aca720cbb67a3e4b08b549465591b63837a472d4a8bf92a9b94e55cfd5f23db648e069b) (br 77 (k 5 9 0x2b33f1e463a6a9593f4bc8f4adb72d25a4b49d546daaca8b39123678df1b25e9fa0e91aef03) (br 187 (k 6 12 0x67aa4639b681d852546424c8367abe5f91e8fdb49f8a1a325acfe661199f91e5fdc4cf45e5a33d1f8dcc41b99f59081b3c6f23cbfb891b5671a46efe87) (br 67 (br 172 (k 3 4 0x9cb1c9527e47a3edb) (k 7 15 0x12f4dd154fd1b26eb08cf4bedb710a5a2b248ddfc36d17b6ce45a5156389728cc754d5214e2e4bcc9819b7a918e47db68ba0795067a0f6db888cc0d1bc693d9caff9f083db6e2455514fd1b6f5a341f1abfe2c4551bc696d466e2bfa7381096d9496a2b912d491b89154b6fe36e7331)) (k 5 9 0x28b1917bb696b352a50b0a967ae38126a85cc559)))))) (k 7 14 0x408752445396249b248b936bb2464291a5db1c6d98e83988df4cd0331d1e7126a2a67a2a68a2c4bb38a4a514959b68bac4ab2ed4e1632d29d25328b140cc747c642d54e26d767d10e4b5194943a90f035d87340d5640d2341ca3295925151714a43aec39aad4e9518e2750b14e4ec5d033e9071ec988f6ab274a34a84aaac81274b592819ccf1ed2aab28c95a2ea727632bf)))
(br 92
(br 152 (k 6 13 0x13f2b420f716d91942d4795828d526d9670b297439f8a98bcb49fa5a4b6db5d10b9f95aae93fbed548dcd525) (br 167 (k 7 12 0x4648ba836d1398c96abcb0abb84ba35395e541b6cd436e8a9f9459cab4b6afa234a95b66b5d177b690352eba3ea8a19d5a48d2b5767f5524650cc5465554e67e4cd2f9a8b12fc4d8aa59952cf1449faae5652d3f19ca38b8aaa569cb7cbba4660a8db72d) (br 177 (k 6 12 0x1b64feaa2a481b0cb55d09567632aa96ab093518b615565a41ca59b660a3541b696112b193eaba59d0352d5936d5b45) (br 182 (k 5 9 0xcf5de566dcb49cd548b9b62a4becd4db5689722ea541cdb3051a45cdb3eabb45) (br 187 (k 5 9 0x49aa8cfbccb551575250a9d546dc965abe899df4fa40c9faa5174d4db56abb45) (br 192 (k 5 9 0x2a2bed145c4a9254dba2ab55d15d51e8a40cdb5655b2515aae98b35) (k 8 15 0x234accb55d25aaea4a4b47d574ad11a96abb552c3714e68a4cd5120e67cb51bd4a1c96a4a31a870bb5c55543cb68a10f7d3eaba5f12b5855596aba4b64a4fcdb4d44f9b6ad0794a9026d96a8d5768a2b545237529b13f15b6127f5596aba92919554b5584aacb441efa7d57481a2e6dab68b9f2aa27f5549559322aa9532b45e5a4942324aa1da581a2e6dd155aaee54247552566d9036196aba92852c0d1b4cc4667e555b68ba6b2d13f4cefa7d15281a6a8b9b6ad5768b8b)))))))
(br 82 (br 167 (k 5 8 0x136955841f5671925e4a96d4dd679e8ab96b141bc8f27d2f45acead09b9e84dc665a22d5b31) (k 7 15 0x5d94e67a6cb30b323cb253c64968b39ea4a4b6329515349459d9d835d50ea5887979354bcd64b5172ad2ac505912a911e50e46d3d4bc961e52522d36ad26a46836aa53514692b1d365747d26a4dcf48ccb56610b1fc91439368b26b2556cc42ce7ab093d8c859d9d5a0b3b3a7a871712ae5a3ea7a95628589469b096a56da9aa32b3116ad98d8c6295a92b52b0885cad532bea1cfe6359)) (k 7 12 0x3052d25abf0fe38a167d23454a564a8b68cd8e5893545d9e29d7e2c49aafd1692ab492935ae83d22c5f4d67a4ad37147635d4568ad5f4b15488b5f67a9acfe2a2ba95d8c3edd49ea32a1cfe7215a9ecd4afa6aa1a7b3f15a9ecae364dc8dd4caba8ea7cad5d041a6f71654ab33e164f68692cfe5a9b))))))
(br 102
(br 146
(br 163 (k 5 8 0x1151bea596199cac96a8b5d156c1d4ca2abe98cfc54e6735) (br 149 (k 7 12 0x4dc99d4ca6b06b4abab2aa25dd6757c83acb534de661924a94b9150642287655ad4154e5a2cb5352d3d2434d8adb4999034cd7237d9f69d7f19f7757d17639214b53342e6e266992ad17a9896a0496c86c359) (br 107 (k 6 12 0x9b9375d8af18a4ca2c6d1dcc8a05b7998b95167f2115199951a18bf33e465fd6f21d5f9b8b94dd4d4c67f031234de06579032ad319f93f96a2b17) (br 100 (k 6 12 0x25ea0a6e50cbadbc48d7b4a8b351a2a2698c0c46606b39319f9b6aea6b332da256be85c541a4991652a3ea2721) (k 7 15 0x6149a94a0ba5a94b5da289a8cb3f988a8b3d3129627030a19e43d286b5466068aa5a4c67e30c73455318b9319a8bf26cb927f2d908b6a8a5aa33034871abb0812c4e207ac6c851740d3223303428c728a9889bbb8cf4c4a589c0c6291363cb55a25ac74fcdf0ca4fe33034d5237f)))))
(br 138
(br 104
(br 86 (br 99 (k 4 7 0x57da43d69499a9e98cb49695265272bf92b41) (k 6 15 0x6519cff46c8f4989535a463d91b23d06af15238a1691b6c9b91e8da8c2be6e8da6c12696ccd1b25c7f9a899628974da16ab)) (br 107 (k 6 15 0x2991eaf08b999261c49557aaca31e47d1ec8121c4992a25556838f640b1411f3328d564a902b50fe8593662a9440d1e8d8a62bcba8391b2950725d46b1) (br 149 (k 6 12 0x90cdc85e44bdb22a7a0e9c85892aab45c99968751f481294a24e4ca4d49a8ea953cdb420d375851b5792e1be1d3225a94521559876316d4d50b2f8b1418792d52b31) (k 7 15 0x2aca928c9ab0cbf0a35597eb5081254b121d5e1fd8631cc3a39354c52148f1abf8a9294a31024aabee2830c534947368e23e8f240871589646f9b62c4b52fe8e750da2a4ea1456d1757d4b4654f4e2628c54f5023e9690e2a7a632d2fa655056219c98a9f2d0f462df5412d2a09d5322047d1c4a2a9e7527a4b4c56b39))))
(br 152
(br 154 (k 6 9 0x2da9ea34b119228aa49ead49585a99ca94d847b24452954e0dd7e95165324b58d8a796a8b2823aa54db558c92d54f4798ead) (br 133 (k 4 7 0x2b4952fea6c718f2b25631d5adb) (br 84 (k 7 15 0xba26c8335ceb6d4f483871b6a544f4e21c6da3512a6b93419229b69695b52a5917d324e21c6da6514e4792a5f9f43245d3298e9e865b6ab441e566da2e6b96d56a07a515a45d03b79174e52b57e0e2fcd72b4a397) (k 6 9 0x955fd5b22e81db44588d4a88f4dcab6da06a722e9fa06d718ead23e254db95a7e0e6419872b4fd8e5c6069b))))
(br 98 (br 176 (k 6 11 0x2d52d11a1e96a2ae5a2d69b2b4d4489765696f4cb1c264ad2a67a29e5495aab9aa9b032564895adb0ab29d1a54932c89a51e96a1c4a52643d5d9af21) (br 188 (k 6 13 0x958819c9ec45cdb31d564b96a538af2d45fa56b1aac8135d2a7104aabcdb2fca72d6569cb7c95ad2ac8c796a42a087a5b43d9c8a741a642ed4a5f89953a4449916488da31d4a2e932ad) (br 194 (k 5 11 0x14f419ae56ca92d67246e56488827b37c2eab4114951075299) (br 200 (k 5 13 0x22e638148c28d205562354e5b5525a9c45d046952599c9066b9ecdf27aad) (k 7 15 0xf62e8a72fcaf6f95a1eda54b57d1745397e57b7cade0964ac9716554531acad356a565756274a2c6b8a0ec4aed39be9396265a2b29c939e68fa4c94e8d6949aa736911a9acb6da7139abeb4a1327120451b493596ed46f9322ad1b12ab8d64ffd1a9e3feb612a289227b25aad15edf25a2891a711045492a99b6ea49ca56a6a42968bea9a719e93d4e52120a839d))))) (br 74 (k 7 15 0x42d331993a94b2d5654517196992b4cd42b4e22c971505799b8df28cad1bea520722d1855946579ae0854e8d5f448536a507352afa469feda0d751d1a52db7124ad47324a735cad0d79ba9654e5628e3e9baf864e44ad08a529647154846903b9163bca9ba55f463a36c904d95363d1ab6b55066b3d) (k 8 15 0x1b6a735c45a06269066d94e9b22e6de2458a4229e0648536369b61c4bf655024cdb41064ca9d1a28daeca8bf35c8aa909694aafdc481db5364acc7858c4cb4c95a4cce44c8d649cacb450ba21ccfa085d969413a933615491b47d334e4da23e9ba5a64ea5c118e8d8bda736914b9a3c99271047a36a931f3e53ecf619a94753d3922e99d155904c97432a82755492d2cd844dd2d32752e081d55263e7d67b0cd70a4d496b325a54f3252d9adb6f226d851b42ca94a78e22b7995856b350caacac2a09329aaa67aad)))))
(br 150
(br 152
(k 7 14 0x5c55311abeaca955d44f55b8b9b6a9d142548d6894e56a9427a9cd5d4795a6c5ca7aa582fd7fb2aa71b959534fcbf574b910e4693295295456395b28e95e0cae97f1352da211e5c9d45692295a549bad42467ea7d15b7432a64ce563452b152689716dae56154cb292a52b1c5cb6aad9b7459f89fb6d458389c9773f36d539bc2c51cbb6d4ba9d54f4a88b94e736445d4e54f5d54a1769ec5e8b19)
(br 140
(br 103 (k 4 7 0x4a94a51e6b4f18e8bdb48bd149aa2f13) (br 131 (k 3 3 0xd1187171bedb) (br 82 (k 5 9 0x8b46d33152af31c2bd1b959a28b98ead145534876895263a2ea3266b7b128f) (k 7 15 0x515352c699b7c2b585156a69b6469868b8d66a4d44a328ad23cd73a8c736d771bcc3234754a8ad62a5c0eb635b52aa298a29b634ad4735e9e61535de8a694da7cd465514ba51d2b35ce628eada373519489b16727b))))
(br 104
(br 107 (k 6 10 0x8f4b8fe25d0b45d5ca6ac64def29ea1625d07b7abc4bd2e5160e91ccc4c91752a9a91c6c1c55658d771fe864d8ab4dd8a4de6b3f) (br 86 (k 6 12 0x24cab2c499087288ba5893246d575b0ba4b9351bca34d02893345a18991a58a9aa173f06162a164da9413ac550c9b42d5e5189d2e5b7230a52655f07) (k 7 15 0xa6a952325d074fc6195626685a1c3d0c526d4a23cf6ab20e631865594a5196299b18df2bcc7bf96d107ab8f648ccab6d8ee2830f6a094da392c21d5e6d98e29556a68c62e4b12fe8e592daac94a264a52358a26d6a53d6d9a846b14b6cd47a4f56d44c9629454b15352cce441ef227f79b1b3a06785a548350c59c89434de7a10bacabc85a873f2feee50cc54d69e05152a2f6941edb2b)))
(br 92 (k 7 14 0x6d98e7b37c959764ac3ad34408d2cf15a51cfc67c852a3162e534b129eaca26cf638ad4ad4d17551c1db779075679561d4b54388395e39b3ca32ac872e91a0a9244eacf1745da34b1639352ec9126b2b19ec740907146911569acac3dab5b761117254dbad8b29335d66a90aa4a1a6ea7aba958d2950afa1b1d176789545c51b6e0f6d) (br 98 (br 176 (k 6 13 0x83cdca75b44dca7958ee10748ca54087a995d9af214d49fa6a4dca7958a748923295076b89956aa4558995692217d76daa56bf94ab6a6ec7186539379596a55899115231a55adb) (br 182 (k 6 9 0xaf29c4cab4df30a53921257794c8c756a942c97145eee7b2569ada425e2ea99b75b0ff5d8ff276566da2f07) (k 8 15 0xdf12b0eefe53a26ad851d8e9ada53948453a9063a572311c899cd392274f2b6a2f04f644d37568a72a4db21dbe5907b45e7e53d59a68ff31c90a64df2b54a0a75fdfecccacbfd3d1356d2e45e0f790bb2b4d74e547a7a0e0f656b1cdb29b21a194d2b5079b8db4feb653d3744c89c5cdb2cb21bce44469021714992b40aa4db2894a36cd72ed2b27e0eb1cb8c853229ca52b4bb4e4d7438bb4e4d74ae2e2b4ac937639373f56d573d))) (br 74 (k 6 12 0x970411a54f2a4eacf41c9902b33d8e4d889b1cfe1a66a8ba94bcaca26d022a4d22db71624710a5794689b5a8b6e45515e44da04a9152690b214af28dc282d0d2451568d1a89b2a54b3d) (k 7 15 0x36c469024e962652d44b99e8395b41ccfa295b5a45518e54b3e6a18eb89655d1fd3545d4a05aa5cea4cdc49fcac266e2aea6ac703dcfee21f8974396f07532a916b2328a2a66a5ab3c4d58ea5b08a54fc4cd8f352d45c535b6a0edb45ef2161a1cfd1736d7d05132d94551b646c8f54a2eb52967aad)))))))
(br 154
(br 152 (k 7 14 0x51cc902b5524592a68d6cb1cf51fd394b0d1aba2f3d15268c7ce615a95b445d992955a8beb9adaadb4515ab6e344a97375b2c6c28eadaca9ea9cb53891e2da716b89e9c4415f89b35cbf4a86d20c146ca9ea8e1d56aab1573753c6d8b442a9e5aa3cb297ea7b1d5a69cb553c4ab6ab68ad6d495e4d94a09412d4a258de41b5564996267d1d7303) (br 103 (k 8 15 0x4f4b6a6ec725482ad134408319376d53d5a85de46489d4dd5a590be8ea4a9936d569c44798e54d8456962528da27e9b2fca72b48f54839a069cdb54f515168b841a8689ab58e27e8db46359d4a54ac643690263a2e5e70ab0965634811524098953c811cdb4b10b1b6e145490361a088b952ad255b56a585d289c9636d61561be819edac29bf41289474fd4f0e236893228aa26ceaa945c3d90e58b1c39a5632103612556ab9) (br 75 (k 7 15 0x51d1f4bc8c88d24c815a43f294a2946e22268fa336964cb91ae5dd6c9ea328fcfd56244ad2ecd71ae5dcbd1f438af55d4f47e9b3345c539ae54cc7628e218e8bc655a0c554a9a95a2f195c8ad0ea4d3148be15a22277d54c6894e56972ffbc82c5a2469c468b1c23d16b195e4ea825058ead314b92168fa9b7db6ce42d5416b85069eb6a3eb0936b95da7321) (br 82 (k 7 12 0x29c148f2a0a32955844ad8e4dd1916d8c83a9ea0c9557939485865ab4431caa85941324344a731c8e2ec649b8d88f4647f81858b4672ad0b2309221cd398c87a53d39a0939b49035a55a26c9329c53d05bec5) (br 159 (k 7 15 0x2c4a70b55a58a3267a71085bd862a7a723527a428fc9e9244294c5d05ab14954f4e26728e64a7220d034cec6df30a4a95a68933a795b5952153ec258cd72674f1437fa37398c94f9e9ec628e2688c553cf6314851c4286ff9c9ee329e94453d8a3fd4f2e70a26c391d4c94a8beb155a133d3af69cb32a998f6318e4abfcadd3e3258c629ae56a32ff53e7a6d) (k 7 15 0x23699a72ad09b15e539c4df468955e4715ab14bcadab909eb5b995e52a638db45e7281c6436d0345eb64a88d0f4b55058a2fb6d0c52d541516735b485a246d0353521b094742ca786fbfcb9514db9cd6e3256d4f52d034867a4f54f4e519068ad5658d91b9ca064e6328bd6f0a16ab2aeb5b6053322f5152d4540d21bb9ec8c8464c59ca2f5b40cf769))))))
(br 158
(br 98
(br 159 (k 6 13 0xa537c7aa5cdc8be8d5b0d7538ad5366e4beb6b509ca3441a04da54539c2a9b7d2ea9c92148d39a184682ae2b2a4f55ef61ae9cc86be50cc73fd5f14afa1ae9cc851f5ae444e54ed1ab62ed2b19) (br 131 (k 5 9 0x57a97390ff90aec2d6432b36cdf0815dc0c5da0733) (br 173 (k 4 7 0x37d4b2c7335c45fc0c2acb59c95a81b6d17) (k 7 15 0xff559265395e8d1f41a5565393626ca28537cad2669c9ec6392b45c870b234a334d3d8611a55a5043d4ca944c8959066bc848cce69a9711a429be568a0a64df52895cccf64ad1f37d2f7723e8b8e22434558c8dac3595391b4bcdf9b95140d33d1a2723))))
(br 140 (k 7 14 0x712c4d1274ad05dc0cc736d1a6881af755448bc55495a1391970a229649d2b464aa4d1be84e43531cd2a9152689c4792172b450835c54735da244c835690353a9415ac736cd1998bda473f54cd18da0695) (br 168 (k 6 13 0x2d4bed143497d08abea9ac4abac91a92a49b1fd9240e54c2d14b21afc14ac5aea48240cc958cbacaccaa7e81a8aad388cf29f3f536f295) (br 161 (k 7 13 0x2b48d0591056116228ab4cb650f24690b310c954b4a4090acc8fa7115a5fb44548d72ec6db2454a066d8d4853e9310ca510d485568ad215a345054a9cdb26cfa2fa7d1149a1f4ca40cdb11ea95695b1351368ad48198e14463a34b568a94689b6958bb136d74acc927642294cf0b5accfc9fa2f3118e68ccd231536bac689c845f99e7fd163617690a376345d3335d2f4ae065768e95) (br 84 (k 7 12 0x7d11b64ab45f47a4fd1b02321648088e2c9504d23248335d1a95059644d16570a988a21a90709733e42838a37b22d143446793998d7eca1b468e1531be8a73451a1a3656548dc4ad41446bd04b5688caa5) (br 77 (k 7 15 0x4ad2f47c2547db1a8aa7c851325697a27030e2569214bc3694b1b40d2a12a568fa33f0b6316191a0e67d154f9b84e65691a5f59d192333e277b14d48ccf8dabaa2a96af8c94ae43a50af3449d908d131e725352333e379717d908db40d2a48da247d5b892560a54a90263cac5298f5314ad18d8959ae32a8264a54a6b464241c95a434d14a58cc6076d) (k 6 13 0x1a33912a5f9a32144c95a2690a5f03028d7691a9c834a857d4e65154b50be4ba54fa0de956b8106c74aaaca335cbf2c4b5688db254d727e4ba46d1c48d71574ad4a9f92e91b46f68d)))))))
(br 174
(k 7 15 0x91c645e6be10a5ab44ad56e16a88cae14a58cce54b1619594398c0c3465635e624c686a8a173325e28f194c45b513569192b5472ed72c7232469aea3b4411e55d8d5a64b6e662e51f5948ca62db15a3297e2b4bf2be624656d274af5cb1c47d234c6c6188ab234a9204bf2d5164656d4e933d584dc8c814bd3357b467215b9f8e6a7a2625eadcfd99a1adb3113f8cc8c8ccce07450cea874d5b5a2b0af321)
(br 178
(k 7 15 0x4cd212d541256628a1e44c58da8299a7290db48da669cde431d718da66918d790d8462899cacad4e5b6242a0db4998eb794aae42c32b4fe069c8c55b54399a464acd74ccb6b0b414e642d112b45d758db1a9ca07312468ba4245c33e6e89c8483cbeda14d81c8c81a0e6da7e52cbc9f937536071b29a6899321b090354cb1a36a9d0c6da2f5f2e6ceafa0ab2e55a3e92b914be873f1339fc2e6345)
(br 182
(br 162 (k 6 8 0x4bd1b4645be073147c5c5a231ea65d551818c96dcccc894a4648db46ce4bd315c5b644d1f5c62f3919ea0a9a645a55058a4a9a321) (br 144 (k 3 5 0xa0992952949ca82c5) (k 7 15 0x316a32b5044d8d12956146983c8ab669686bea831b464ab9372571bbaa97310c8a56569bc7c6b52a12b2bc292b325b64c60614a62cad3168951b8ccc22f75654256888bb44ad528d14ad69628d1d6ae339)))
(br 186
(k 7 14 0x2669ce44415048fa56d292bbd89ccae16d118e4cd1b615a2b90a7a56be14fafcacd1c2b2e4ad3985aa229f2b46c3456b5962de48da4681868b15ad615959cc643455b8da7248c47e571b4e63285cc40a552209334e6322666ba73195cae211a5aa82a908db8b1cdb16ab8b1499c66c22d651ebf3f5c431e7e9cc2e624cd2f4c444c87b3a2ea996729896b8a633923298a0c97a628cb5da345)
(br 190
(k 7 12 0x9ba6246672d2aa38513968ac242e62b523e9994f5c58156672c512b2110391a2e8fa364dc9ba27332675b47da246d4315b9facea99ae5d993331b654b5a4cda3398c881a366459f9fc65a565c4cd5b4be7ea9d7c9fc2e6345)
(br 194 (k 8 15 0x464a996395a2e47e7e50ca527ea0b17031b1178dab351123629a28c91998c0c2d57262a16566a3330d12e61662aa28cce42c25ca34990a539145416293947da32123e9b9199893f54d5b3451747d318d9075845466e5467f2327ed3a87318186392a5c8c78ca62a6cfc63d4ca395f50ee2215ae15ec52a55ad110b3155a64b6c9faa3039998922c8fa37671a2b1a3753119b18cec395edb2328da87179c8dc8995d90b6ba829cb14a0a544e6ded13264345) (br 162 (br 140 (k 6 11 0xa3a16a8ac33f332b7ac69f9bf3150d1b27ea99b68bc7c28ea99faa61aea3aa459819b668ccc6d9ad536a65bd635362f39) (br 152 (k 5 8 0x153664a3ab73f58571534b793f40e67430959fa730b) (br 104 (br 206 (k 3 4 0x44d212668fa4391) (br 161 (k 3 3 0x91d6c97a9b33) (k 6 15 0x1715a56135ab0b1a6454a3a85147d612d541a6b14ad8f683a9a630a2628eab08ca3c96a2d69a71242979fcb08ab2fcb562a346458a3f91ba523e9b15a9c9362669ce4752c6e2452a9a9fa0f5f))) (k 6 10 0x14d81dc459d5248ee240a9ab9266b8a06c7123b1992db11a12e8d534a55d9ae64c84549b648d9933e06ad)))) (k 7 13 0xc55c45fd1b212e499a422575246d334873a23e9ce455b161ac9fea7cdd8aea9214cd39da8c56972ad11724a94a2829bc6c6d4d195ae3334e58b7907faa2b1cad238d94f818a78dacab16731923299899e951981a7331)))))))))))))
(br 138
(br 98
(br 127 (k 8 14 0xda9bd34b69f4ad4b44de9a9a9334a4c74d6da968d15ec60a8b214fc9fca436d2946cd45497e6da6b2dd49241af334de42639b62668fa6e6746e6a5342d66aafcf67e137b19873f4d65a5b49fa373d0c39fa6b2dea88da3e9aa6f4d26e9adb52dc997c556b2a595f9e864ccdb68f9336389f35da217135ca934cf59512b6d514914b436cd2a29228d9adf42b66a94a5a9f85a9069f236a76f935485074fd5e2a6b9c6d0b4fd8f67) (br 97 (k 6 14 0x13707d03a5d32481236fa11b438978bcf4289f5291674d234be23492852362352d24854aef2651c83324bb2fa644fe068d93f1cd4f29f032bcbe7b0a6cfe8b25) (br 107 (k 7 15 0x7d234326da4a6aa9293fc8d3455cb48be0c45e36a285f5591b5ac670ccad9ba4a515374948227cc9266ab2788bc6c42aad2b3d15255a7e9589fca5452ad2b592362a49f9f9a227b6324d339aa1c2bd0239ade3052d2b4671ee524ce361024695b3324d56bf2aa648aba14919ed079ea9b21) (br 87 (k 7 15 0x9b9064aa2c3317ea5a429e97c4ad9c5f8be9f45d3267a9a899cf56146a9a306a9a67672fd3d4955b4527aa693da793d2fd2556e044ace64097f63892d4d8327a90c8d33a2ddca9a6615741e66a9a2e9e29e87254bfc993545efa46d534cc9b92b4f198ab9071746c9c9225dcccbe4ce4b6d08ba9f6760d0eba887a59452ad2a20e3da2c1d0cd6790d8c85a968ba7e9097f076564f555585254868b59) (k 5 8 0x2aac8a4a64cf464ac34d0612c852b0a344f6e268a6a2eab2ad)))))
(br 86
(br 146 (k 4 5 0x2eea527e4fe629b2be85abc4da16d7) (br 179 (k 6 12 0xb7aa683a2f6d2db9111a85a6a4dc9cabeb1cccb0cd55f4512b554ca1632968af29eac215ec92d4c133c5719e3b9ba3633d56d717e609a24d460c7d3f42d8eff) (br 58 (k 7 14 0x26ea2ab74b2fc9ab6c9520c85abe54a6a3885d2a59b4d4974a9060f23892b4b20c68b6cb14dcc4256a641838ab6b0ccd0747c60cddb631cb1688db2becad2d7b9f8bf2629bd2e6aff09f9a29a8ab0b1fc9ba589b4d562a51462a4389539113445d03b6a557e2fc8dc0d1734706d7) (br 69 (k 7 15 0x2c28d34468a6d0b4d44cd2bafa169a8a99b7374acc74a48f46eda4f4dbb1945acabc5b55d53d1a0ca63a355e18e8d528db31c651928f4d89b1f487245522ecb111eaf1f48712a91294ab8594b4f66b3113d28d52608af26c42e6683a3ebf305b642ca32a66312a85ccc836390b26ca9688b6a634b17e5198f3d9abfc4ad172d503344c19e88d2a50b4d57e45eb2d7) (k 5 9 0xc126c7d26285a6aa7a944a9068da6e63a9eaf1b6858c92fcd131d522fe6aff15255a16d7)))))
(br 90 (br 146 (k 4 5 0xd7294c34c452a42959af0b) (k 8 15 0x6ba9e7fd7c652bf5b1ae4d93761dec9b94f350bf4d4c97f9c4afaf62a48d6ba169a8bb27c5fb5cc94d95e2a535619810619a66aafab33dbca546da2e2547126e7a5f51a1369511246a9eba26cb3574db4ae1652ca5d74d197d5855dadcf66b310ba1e8da42c2c5525ed5f4da16d73e94f1236bd6f2a26d3d4d70226e2fb5d4a13385952af9f46d5753d65581295fe4e4add7460e6e55cb53d4d6624f55d27aa907165da50b7234d4d68ad1)) (br 70 (k 7 11 0x2ecc1224559265895e27a9abfd7e1765fbfcb13253610ebb2c4a73054a2ecb6a16c16b8a9352c9afa9edb5356188b17c7518e8b9af7d0ab31d16becf48194bc98d73a8c131d1645efb6d14bb6a5abe8d73ab5397186638a31eca95fcd431d366bc2e6295) (br 66 (k 6 10 0x13d5d9869b2a50b0b1368a926cfa4d69a555679eb442a67aa68fa894945b5326488dac4c9305ae2ba3ecc5221529acf4c113685d54d17f8c9624d11a3350fab6aba2aaa58695) (br 62 (k 7 11 0xaf3fcd70cf389313fccf5ecc34c845ac4a330da29b1626097653851932bb2ccd109292b0d36a5166449865d96d98868af66b9867f8c3c4cb43fe5aa0af6aa8a52aa90bf17f313fd2a6b912b08af262a53fc5fb5da235c52cc64b0b) (br 58 (k 6 12 0x54a6a0f264cc4ff35cda17e60bfcd70c736d2b858b333cd72fd53314d65a1b52da6a544c54d322a6a94ba2c459962a536b441b70b98a8b25) (br 54 (k 6 14 0x61962d14d4132589a3313fcd730d7b4d93d1313465a35d316b5295f6aa264ca64db57b5486399331494ff35c20d6263b46164f66a95) (k 8 15 0x57d0b14ad158525136ad8d126a4a35cc307aa6afa31d7c296bf894a81377d2947a64a56da5f44ab24409463cac66a16764a54d1548aaabce33d0d74a9a292883df4a5b6b125f5652944abfcd7858c4aaa85b0ab69a22ca44c2d97988518e269146455943a95548a59acb454a164b53d5b4996888b192a95b53522f2d0594c4c4b2541548e29acf45f47aa0a5a3fce25046bcb6164b75254b452a095c2dae989869592974192a94d662b6ac29290b0a56b8a51c69ed1095a8e6da96d12fcd7858e22da954dcc525968262449744d548528f464935360f45d9aa54714967a65)))))))))
(br 98
(br 146
(k 7 15 0xab959b72d11796a9a2ec8503045e5a818baa6a7a955293311796a064ea7aa54082ee5aa0a944ed54c99087d5345d12a90a7491555475cd1490a06206bb2065d95ec951e8ac320e95a6a26d2b534a2a7f3d26abf2b606504c91734d1565aa8264cf64248499a7d3f45e5ad7056d15434d53d81a6690a8f13)
(br 150
(br 97
(k 7 14 0x2bc8ba56bb12a25641922971feaeb78970beaf9fa96225238d895102959524aa6b5112aa9a6b7d12a9a97d76711fe8da9609221a5d4b9f9515f41564a9fea99f97d76990ce419ae35ecebe92b46d4b166afa88be7b)
(br 107
(k 7 13 0x1d4992ad2b2b4844aa564f84caacc12b4af295a24af4a970992aca6a7c45144a590873156611068993da258d1324e2f6f10e9797e3453589ce44853f4d52b4587114a46b049926d354aaec439a295a2e113499d43491429d0e27944e2528a541d3f25d3212eff1955aa9)
(br 137
(br 86 (k 5 11 0xa59c92e25f32a5b1c5793925d8ea5c5c1d58ea915e59956d118edb13952c8335) (br 72 (k 4 7 0xb336c57936599b67b112b691a712f2208e299) (k 7 15 0x17e55c842acbf2cca94c98238b1c6f98edb0f638cd4539565994f3fd3246cf6608c754c63d8d356f843e0cab45f1a2bc9b10ec72ac6bbf87b5fc99a6adf3fee2830f655452907716f92c52883106b336cd145cf61a8831233aa52df24849912a9294ab25ca614a7545d82389645598e6d92131cdb29f35aa99c6fa96133855c58e14ac75492f14b5359da2172df31db6304b348cc752e2e53d2f45e6b39)))
(br 127
(br 161 (k 5 10 0x52c4aade12aa99ea9697cfd530a72a4c7a5a7a5fcaca597e97cd42a58e26c7d2452edb) (br 169 (k 6 10 0x4ca5e970b6cad55b8b048ccfc6095a4ca944f67e870c752ad2609b7830bf95a6e5c569aa8dbb0a334d) (br 177 (k 6 15 0x3195641b5a95052912bb20e42332439f19390e4441e0c4ad9c4ad644a98e256bb4d4c739d2c9fcf441e4263853a168314c3dace639fa1c4f92e25d3353956db) (br 193 (k 5 10 0x4cc7705da549749cad670a590aa4db31c909b683) (k 6 15 0x4fcb38959f9b74b12aa5a6e97dec14d51265a753696bdcacb7c6c55d59546424a952297374f6e24898e569b69a828b7ec2d3463264ab2967520ea7d46564ad3f4be8f33)))))
(br 92 (br 172 (k 6 10 0x21d2f36c9529e95c8495dc44e547a7977959174acdb83ab76d64453d2b10238a46ce234a52ac90d349253cbf5511a2957d59d020e8892955361) (br 177 (k 5 10 0x734e4df29e958c72bcb8a56dfb3967c19569526a2cc73a7d2c3d8e21ed0f211be31c9b2ae9edb) (br 182 (k 5 10 0xa1a666dc1d5b51d552429598e6d86f9485da4cb354e2e55907d38ab4f) (k 7 15 0x2c21ed369f2c2bb4644da335551c58579546421772160c9152d2fbf95348d4b50d3f26b2faa92f9c890d34511364aaad1736d4b95a8f4f1234feaaa39554e52b4cd47a7e7c2ae9e9a8bfaaa95d3e425bc712a4a7b7ecea594f978df1bebb4395553db78b29e4ac53dbf674a894d545e5515fd76aad3d2b90a9637d334adb777)))) (br 87 (k 8 15 0x555394ac5d95a9c883aa89595ea4ada6e4192a910c72ad2aa5091242a5dfd3e2a69ab7c713057652d3d4bcbf568c1aa653c84c73453faad1460eaa568931ccb39ca56554a72444ce6e53ab68b9f123bf93f48eaa2557f52cbf9589f3269faa75522e9aaec2a4bb4397eada2e2c4deaaadafe95848afe9f18e68a7f550a99e97ead26a40aee8b7709f2b5a26390790a6a8b92f52d43243074cd174ae9f6d13f2ad7656a2e54e729596115b3d5568b590399be5b457a7d9ca7d2c5dc8490d650e116559c446b04df5652b63) (k 6 10 0x53aec9f119a6a2e1d43e87abb20cd14c9569509f29cbb6f922244f62ec913453256a1c45d355d9a25598e6b)))))))
(br 154
(br 86 (k 6 13 0x4bc8da5e5fa7aaf18ea5863db44bc9d59d1469244a5998a5818a55de371325e5fa7a89a06d7066294ea52cd12ec44aa636ff) (br 111 (k 6 13 0x2553712a9e9b697aae25ea224d63a592b99a42ff0ce1d8a7a54db4870a54ae44b94a254db4854b2fe9a17f4d464ba4653b45139324a54e8ba46a7b13) (br 56 (k 7 12 0x9088da7effbcd34b1a278d0697fa262d4411952b5c88d0e5229d51434a8ad13022ab2136e9a5153b611210a51a2899210346aab4d5dcc95a4f64e54d5dd69555034852e1a31330cb959db4b68449a56d7fa273d) (br 51 (k 6 10 0x15725f3946d210875c881c4cdb193213da744845c9227b9f91222d4a8d0b5464c942a062d5559096d4857e3fdb74d0c35da063fd3744f0240eda2a47325d0322d4b3d) (br 46 (k 6 9 0xbb20c224d2b6bfd450d2a2ada4b912d744c46ada4eae445881c645112ab5a6857ae430a951a27c4653eff30d130515c9a240a0d3a27cd74ae7a7b) (br 41 (k 5 9 0x15e7b29456c975a4f659db42d6360f9165788d22d0a2552136cdb4d103b6a273d) (br 36 (k 5 10 0x1a5452e4a5634ad992bedb4baa966da434d2264aa34535032ccd23996d4d94a57a273d) (k 8 15 0x3fe7f4311259a752f22c6b81a67a4ebfd459f94d44c9d44c6c9fab64894a2bcb4c6eda5445fa42a5c6c1f22caf1b6a58b9909b69a20cc92447fa9e46c7f89a06330677d1226497c4fd45cea9ab0d448b4e87fa9e819ae899a56d0be45a06a59e9ec2753d9f89d22d2e5991b22c4854b2fe3645d343d2bc9fada4894a4595e8d0c9244be227432a517199172a561a89169d2b689cf4f62b03d94a8d11a6dc686d25ca52b652a36da234bf36cbcd2d21a68410da469a4a59e8d456c913d94a236459b6da23464adaaa8db212429cd9cbf36e9a2ed031048d2076d2967a3f))))))))
(br 166
(br 162 (k 7 15 0xb336cadafc6459226a82468b52375246d72951036a4b959d2a312861332947f22644822d453a37521769ca35415cc844ce8648539a78c8bfcc38f9334e6b636e6e4e5712b69bb5cadda8d2b2f4f1064e95b4347d5bd4b44ad9215c88f941d2a879168e7499a3636cd15c6722ecd74e5a53254190db4206db60d6752d712c8db5a541688c88a7daafe6b9933f90d8447dbe35ca581a7319) (k 6 11 0x247214fc9c8af344b336d034fec6a7b0c94afa2f9034ac8da52c8d6439ddd4e2528d504c9b6917ad857a7f1b55d6b9bb5c16aa8cae663453f2a2b6b4668cae3634ab6ea56754642ff))
(br 170
(br 158 (br 137 (k 3 4 0x91c851b14aada5f03) (k 6 15 0xb3cfc9090e6dd8c4fc5a46ab6beacea8a6e2423d98256a9d57579372bd3620659a9d5714eabacf3756d4b4512b4854e48d065dd3f9bab6d70e29baaea0d3c4fd519093f56e36ff)) (k 6 12 0x30721156813449ba3e4bd37818c18da737d28697a6e2e2a09d483a34a5183a990a36486736d091485393245a264593457146889e354a234b8a06a5b691b32539bea746db5a688d754ae2ad))
(br 178
(k 8 15 0x9d2b48dafa1eb4a4cd474e6822cd5b64941242c92e89ca6668c1ca51a2c12735b468bbccd3946d5b6d11b4871a99941b690356d844ea724e4d156b1b1928a4bd194a51b7fa2627c9fa2e81b5cd296a8cce4afd1c29cdf2be7e3b93e599b6c9152598c335d138198e6d8d78bea4be2da83ab661d149b8c9adadad727eff53ece2273322e63ac71b1ae89c0cb19afb169464dd435eb2c0ada89ce468a7260d16fa4fc469921028d0a4a9b2519529374520e56d07428de4d93746c73bbb5c6f94aadaee91c4d173d)
(br 182
(br 158 (k 7 15 0x61c0c40d1746c164814693228992a0d9c649be4ca2f0aa50324be45c4d512bf0a61acca2ab208dc2ce5472b6264adaec128264a6644d476fa377716355d5e23ea8917214ad762a6af4acffa59be4ae6617695b0c95b5e0707) (k 7 13 0x17d32490a944cd1ba097d0ea695047a0837d328a22cd924bc6da073346d21d684c8f660d050332569529f49ca42649172370336c47d1ba08ca29593213e974ad8e6a72d2c84275726bc0d333460e484db3458237cc112240a2c4952a346392f688ff26db68b9132960630636ad))
(br 186
(br 158 (br 137 (k 4 9 0x192a51f44514a8d54499a36a5d6d771af23) (k 7 15 0x59c1f4c1614b52e92a27cc72551abe8b0b2519529364dd675457d61d14325634e4b8a73372555e4e5862bcc32aeb74f0b1c6cabc8ab613ec19bb5c4cc8ce8e7e4fd7dc8a6e59f0a59d4a2cea8c85338393336eb6ff)) (k 5 8 0x27321345191a28ca743e8489f52a648c9468b5464392648d275a37d))
(br 190 (br 158 (k 6 11 0x1a54e49fa366f983450caa531b9fa722b69bc6e2e6455b4de06d7192b1883d65956054f5167229ebb26ed781b0c6f8d781a36ad95158e46bbc4c94aa69b9139995331e36ff) (k 7 15 0xd72049d0c16b9868d11a2913b41094cfdbe899238da3e44e66234a99cc644a90236d91254b268885264c112b591acb8afe9c94ebf2071336cfa11a8514c67264819b707132b33043a1d48390a3da34c907d68882991e89127cd72ed711733926829184990bf5651f9fa268ba066d9f4ba103899036d964a9099898d66db455b85)) (br 158 (br 69 (k 6 11 0x56c27d1a3296a1ed925686b21c4cb242915a41ab6654654a4dd145398229eee419574be6e46c7b55d2fada0ed71ae569195287b37d6646d0345eb6bb8df4be4713) (br 179 (k 5 8 0x56cadb0d59246bb941adb5c9fab683bfc6b8a53068a7fcdc7fe8d4f) (br 168 (k 6 10 0x4644e4ba4699385183a5103ad91b48626d1e548baee44f2a5c70b81372c291740cbca374a2265d2356aa0d6444c990a51a2cd928c96a4dcaf30d132e91356f2b45) (br 47 (k 7 15 0x2b646506515792cce444e069fd1c57a827fa7c90a2e4a606d70af9f8ee4fa2e599b6c92b2bc9fe2d6bbd65811925ad846f4a5234c141d85a2b3371c89035c51736eb658cff2bf462be91c851740e27a92c6a799156d37a28bb439365e5715ad5f58481d6d376b95f56d7748e26485ffd5) (k 5 10 0x2949b0a953b5d4f14a83bfc516e2bcab29504aabe8a710afa2b8a6b9ff5b32ad2e8cbba4713))))) (k 7 13 0x40a43912469ba262adb6d695f5464259242b925e2ec7fa7cc990d844f94ad11853467319171c6ad2242a5d8c915c452b2547b082eafd13256329d11f1b7ad2c9522948d1d5a240ec2153ad087d6b463258585167264a522c8d3227589891c4cdb4199138b473aad)))))))))))
(br 146
(br 86 (k 7 15 0x18e8b9b626ebb2d15d63a5e8b9b651cdb99c4c999b68ba6b311339596f4fa2ed718e4654b8b9b654d6736cd799d144646bcce8a98cfc1e6ba4a88b52852d33679669d0b926f1b511e4575354eaa35522c6393ac9172a894ac1898bf33cc14dc67a7e5f8da4fae43d91689a8a4da3dae10e6b937430c68511e555aeb32b94dcab9fcd66303) (br 78 (k 4 8 0x9b2e54730cc927d2b25a99a8e26cb32e68aa5) (br 74 (br 82 (k 6 15 0x11f31c2e4c344cd79098e95a069f9754febe9b18e264a34da6743263351214d5ae98a9a29b21a28b935cb34ae5b0b0bb4ae6719) (k 6 10 0x1a4859925d1214ae86859367d1214fdae5c8d751cc926c4da2a634d14789ab2136d751e8b3d17626c992c5176ba8e1875995898d36ab2d)) (k 8 15 0x13d44c814d489089a053531a34d74ba1eae4968ba4c512624959376d1544f9fd43464968b25997572a528eaaa566492b35c3f9754a14ad74ad479e9941e5725642d154692e5ae98947898b6abe9b137434d44cd730b1348596519529b44cd2d98a264855da285c9128ccb45c9134d13144d72269b54a75242818bb1fc909c68640d2d4846d4d9214ae162e490a5681a7e9b267190bb304b990a570b529f4a8a6a85936269120bad6c84fa1c4892e5314d69a136a8a6ad79e84d9667d0fab92254a85))))
(br 90
(br 158 (k 7 11 0x1c489d8489294255ae528d74da277b2cf9712b574db2f9a24e4db54cd1486fa56ecf4332a328e226d5a6555520ab2a2d4440eb69ba9e2b4bf344417f95b4dd8615a69898ff0b390a0737133485ffa320713c082bd4e30cafada271b0952b5aed193689c0e6244ca71954b35) (br 162 (k 7 12 0x36d172a4599524086da42a9152909b743242409b751b0ae446b2a16a96951b650e7e8bcc426d3e2fe7b13c52d61b3866ad5544694ad7a1b44d6a5ace9766bb0a3294d25cb3a2657b3cb35699d35c652b41ed133fd572951a968db55cff44d5b8568985254d10826d97d33e36ad2066dd355d37e6335) (br 166 (k 7 12 0xb92b5611aed129eb1ac2988b96d9559096311b4f4c5a34329e9b921a1e5c092b9acac612ab97f93358cdb2ccd198c2c58573511fe2ceb9a786dae4c3b085f9b77913935c9ad1c28909a261966a79aeb9aa8ff2674f252b8af2b4b0355172605aed14a87fd9c6d97e4597668d2c9cb5d5a46d575744a6374b36e6335) (br 170 (k 7 14 0x27eb9225310c69a2ff35d4f5767e2e6b652a628d13e6492b46d032549f5c852bfda29d2267fa62c694f44c89ae5819c8b935e06ad1fe163956b8d72ed86898b10e481234faac8369d42fdfe53a7c9097f2b11a40a549aa16b307136b6ebaaa491ab637e7e60946db5c87f9a5bd1f4549b6b95655a53ca7d0d0b32ea7d65a25753f1ecff4ae632d) (br 152 (k 6 11 0x3d9ff3f13e6ba8ed11fe9bb6d2b3064ae9689899946b930cbf6d91352da3431a22877158db695e5d170895f4268ca22d2a44d745c9aead818baacac2e34a5ab63735) (br 104 (k 6 10 0x9b137591af4f2bd131ae89c2c90a5e15abcd95616157fa786d8660eab6274311a9687b11a4ebfd2bce9394acd74b4ca27d2b5a52a4e4d712eff44d5a4e57d1ae89cb425d72c0ab70b35) (k 7 15 0x1590d2c0cd442c9b4f8ff44d4f2172b27cad6d89b44d0b5984852b999b652e0e28d2b23c71ba94bcbaa4dab0b5112154d2b5955258db743b08599b72d12b96b5b615f48d161268d4d84ba4b4da204bf5849fac24b9c48f1ed1a27d3b9d272b0a566b99425d3e36a5e40db635a44aa49f36ec2ad05292eff35d1396b1a45d0336d1356e166ab911aa58ab4d8ad02144cc6859a48d2066a95)))))))
(br 82 (k 6 13 0xb30af68a2e3b93e2e49fd2d3925d8e59d9c95966bb0bb25d8e9586125d3e8b966751568ba6a4c54d4fd3925c3fc7f29a6e21a46bb639ae598c72c5a246455c2d828b) (br 154 (br 93 (k 4 6 0x53cff515172ccb6aab4b) (br 89 (k 4 7 0x7111c6318e689a49b18e5fa4545) (k 7 15 0x13f56e725492eb914f25cbc92f4d56d72b6d2d2f25ea5d14254ab36eb663c4c54a5ed7172a69aeb113953572458af4bb4444d45ada9a5167ebf04d956c746d338989bc4d4b4bd5e4bca952e8a4cdaecf))) (br 162 (k 7 12 0x167549674ba965db1c5c97e15ecf0eab93fcbb5489e97e51aa4bb6384b976af59cfc166899af6d4f531548a95bcbb5845de146bcf6a219e5d98ea9176958cc5c27e99aa54b5c966246a952d8e12b4b1851960822dfec72bcb34bb6c228aa194329a54d1368c9ae451366ba648db38228b9634d7beaa46119916d1) (br 170 (k 7 15 0x4c96365236588724ca554d1fe5d9146ba261953228962264952c6ca35cff46a9a42d19228db34489b3c899fea5b1cab671672a8d74c69a46874469622886ba630b464a92284bb1cd1304ca8b12a464a95c8b92fcbb1722aadac77f8b92a519586620d22a97298b1c9898e599824592edb8992b6b9d4c2ae2ae94f52caeb1d72959af51) (k 8 15 0x2a4499565d2644dac426ed12a5aea7863db4bbd86267fd9c5f9828b172b0d442a8a9a7e8bdf48b988b6a32bcd9c1b6ceb113e55962335c96d0b1b6a26b935ea24ad7115db1ae37d296549764cea451e9e6b96d899fe44c8a35ca7a97133fd622a5336715b53cb15ca329e96d2e53d899af510d1439b6558c734532229628bcaa5454867c4d4f3fece1af0b2a49b4596da88ff11a6b8d1899fe691fe309765514fb6866a88b16b94f68a26b90d7b6a445744f2ec972a56dbe97dd489b2a517314ae146b9fe89a32182972ecb693ca9989952e454d3631d992a5fe899af6d171b6952052a0aa57361171574952ed4f35d73790cf4b8c29caba548bb3220e8a29ca82a95c8c736d174fefa2eca9b0cc6ca2ec3056925dfe8991744daf6d1736113f51e1631cb954863ac4db1b6bf2a713a1cc70a75)))))))))))
  · exact (br 138
(br 131
(br 148 (k 6 12 0x2fc8ba7ed7152aaabc4d952c3046db54d2f4c9a782ee664dd3c99ac7377f8bd6b89baed032bd86c5126bea8a6d862ccd5f53d377f986d10fa153494a98aa1) (br 127 (br 155 (k 4 6 0xd1142c93149894262dc468d9541) (br 143 (k 4 9 0x2ed7b516beb5aa6acd8cb698b33) (br 153 (k 5 8 0x5358317eb0a62508bd2c54168c2ca0aa4a69ae5e992a9a82c5) (br 159 (k 6 15 0x50aecd71ecdb1ae4d8b5304bd2ed4ea31464314d6b1ae53e4c2bf6550547730674d8bb272a75192e57b0c16b4d236e685a4c2f2aad7c68db6c658e16830833254e85ada3274753) (k 3 5 0x5e992accc541))))) (k 6 12 0xd71124aa7a50b12bda34ac9925eaa464b149899a2c2b698a92b34d7408beac243937312669ca56d747846d65712f68b0b06ba568f516174d07d31468af54da28a94645db1586515af41)))
(br 111
(br 93 (k 7 14 0x27a92cfc53b044fea69b956948abc8d37216ab8b616dbd12cfe8aaf09b9f839d14ab4a55e60c9c9faea609674f96a5787d2949eb14b55093348cc51fd354654e13e408a7a9ad6419473f2bc8b42d274dbfc3fcda3e96a9e97a2f66b31) (br 149 (k 6 13 0xa7a8ac99cc47a8a8328a98d4cb3afec9a4eaf90b57d87a984dd4cc6c18a52d527315195994581cec9f95331d19a7a769bc8c3155f29) (br 156 (k 7 12 0x26d4a7d0ffa4aaa8cd353d1424496a8ca342daa2abca546929634a53eb3a51529a6a7ac518e5f956173c39473b48d1f4dc61e7691a3e9bef51626f670d161ce699d4c518598990691a6e8b36d5e26abdd4d7348e7ecd) (br 100 (k 6 10 0x28a7fc653513f5a98e4655e9b04958ea2a8caf6697abf0a53fd825f95e4d8a693f92afcb124a408daaf66a8445926294a10f2b54d89b49d7e28a5d28b4d4955ec5) (br 79 (k 7 15 0x5a966d12345291ac131c504b21eb14b78fa6296653af47f93652929b6ab2a28755f52593a635513b4669aaa8da468d14657a9ef149da0685a4e91a7e6056d51531aaedc14e92d34b697b595f67654e469fa6e2d4c59494d4a6aba924aa6891a4e731828131c49bfeff9b2068595f136539b75360c632cd0328e7653d374ec9ba5240abe46166c52f4c793e3429499629625996a6798229d7b71) (k 7 14 0xa2c2d2353466d052916554d7aac8ffa6a164fd752bcc1a0a5283059a0e7e2cc9b17a5291a75579413fd822f0ab5e90b5291a9484baf48d294ea4b1fea08b3419823d29a29545a0a525916623499535413aa5267))))))
(br 146
(br 139 (k 5 7 0x334d7262669af0b1ae5e9c42fd925d861d15612adaf2729a5e992c5) (br 133 (k 6 12 0x51a94b52c4c50c53058d5f54a58927a09f4504b19392b9d9af4d176629b451531aa931254bf315925d945959336baf42ed16578c937b392ed46cd) (k 7 15 0x2957d215952d67a628a4a2444c64c55e96766b244dd9a326ba4acc95e9573254bb69578cd948c893a6eaf6645558ea2a6f3f6683397e3ea6c8924e9dc64c55e98d9ed04668649ae95b355d2f495c9cc59dd649fa6e0bd4da3262b245295f6698b39119566af2b9dd4c68d8352e4e8192723c63aa72b0c723e3231e4e62b2455b5e774d)))
(br 96
(br 156
(k 5 12 0xa0b44a128223cb129c412869b193ea953d0c95c43950a346b94acea824a4d7a6a7ac5)
(br 176 (k 5 10 0xfaa129ad14653d21635c8929e32bd4a450a3427d2b93ada46ad43fc9935e9a234ff35e52c5) (br 181 (k 6 10 0x4f5031414ee929ed34b529a5e8ff4faaa95b44216bd264c92d55e61acc518fe38a9c514993fe9ac5) (br 186 (k 6 14 0x119a682851f4f52b8cd3559b68a6a7a63afab2c648cab36d3ea9468895a6c2c29b6d4c51950a168d04ad8e55a94ff35e9a35e7a31c7d4dcabbfd1346a52c511abd) (br 191 (k 6 10 0x4a9935d11942cfaa50fb6d314232955f54262a3435ca78c91a85af4a28528fb1942c959b64f932c59d8aaca4c793862ca5456b84f9933b5545554a62d05291329da53b92d5ff4d) (br 196 (k 6 12 0xbd12b93d35795b47142c8d11a8917a468d72554b1914947cd7a689ea94852549fa0b1a4c82d69aa52f65694b44514ff35c99a6a52c5) (br 201 (k 6 9 0x2daa52335d0b1d063285af4232955f5425ea34a0b142aaab93a8a5387f3458651493a1729315ae18aa0d551929dff4d) (br 206 (k 4 6 0x5553d4c48ca1698af464962b5252c5) (k 8 15 0x1aeff2acb6d14a4ca44f4a52f64e47d2b8c8ddd256d466162851a8f0bd2bd2a2bcbd4696a345866b8d752a8c324a50e6ba5569a9e8d15e8bd388a5b684eedb4d322b6a62bcd943e87db1d0632534b52f4d185844ce6c92e2565714aa84bd4686bd34812653d27b4162d5ca096531559504fa284c5468d1be8a73457a5052b45d539e846591aaa7a950fa284d72354a32b27acd24256929e9a238a168c91a344d752db43fe32a71769595e6bb169ba7)))))))))
(br 71 (k 6 11 0x1b4458aa3391926d5e2a532cd10231cc3529f48bcf415e63a8d9abaa34851423453d1928b27a509a2670ab459a259abd46b5) (br 66 (k 4 7 0x99529f54d0994669b3d2349ea26c5) (br 81 (k 7 15 0x30cd7282d15353d1fe5f85da16b7b1ca714253bfca0cde7e1865fbfcab283372a899294d1338bf2c4ab31d1632475055145428119289264a557b340ce4595ea122440a26a4afc7fa6ea766a34a4aaa325594ecff988c95367a4a5a2b5) (k 6 15 0x4d95285a827d161294b150992a0aaaa494168b342be85a8692346ab4d16d53e9b3d0b0a9b6d4f54231ca72a4fa44a3442d1242d2950ad444d1a4ecc367555a6a7a584b55b55528b4d2f2c2d059ac5))))))))
(br 98
(br 96 (k 7 14 0x1769a46a9424b4d2ba5d8c7b2cb53d52944289251766bac32d4f54a25a92a974239053d347fa5e9dcb53d44d4b8925a9ea044ea4a1b429b2b35d392e85a35cbbd6aaa24b4d4e5553e8595553b45528aaa945d9f67b41) (k 7 15 0x1125caf49fa6a81324af9fe978324f6ff5169a4d54d26aff5167e4f49ab344f67f4591c6c2726b8e46be25711445ca4a75a69255e8a2d353920525a08d729a40a83392e94d3348d4292564c1c68572668a294f4d604cd342b91354b5275ca27714685ca34baa092d1f5025349da4e7fa7d7129e939ff2b2ed7a1137fcf5351542bd2744e465353d9fd1592df))
(br 102 (br 131 (k 7 13 0xbf2bcbb0395da545390657977551066b842a8aa726d7620cbb4aaf41febb4a97b894942f4c32ee9aa504ea3647d54a54969ab124617aa5a6846e7a9fa6795614854a897a7b4daaa4ac914a5359d586ab71) (br 111 (k 7 14 0xb92253d5be9b710b9a690a391441c8a26754db8af4224a95ed0429cb92866aaaa8292ce43fe6a9e8ca4d52d3a90a92ac4d08a234a3ea094d58ae32b1351b55e548a0a9b45495355392a2a4c74d854b1d1b23d7ec9) (k 8 15 0xa550448e9a44e6aa0d5452aec2a54ad70ca2fd8e47b244f55147e9aa2a5627b4d9f89fd36be27f33634a2a7f1f4f4a1a7e4fc9faecc98fd366a615450b6dbe9b554f4c499f35a08851c45467ea4a82abac698d3450577a8d153591c6ca0a6a24735114754f4655144d9a2a551851a4667cd4b13888d324a5131a6c6c8dd1446e9b3d4291b47ce42da325fe93d544aa96dea893147d574ce6a2ee5b2f04e70b412f54a4ed174f451b1a2c6a3419f99e49c93a37434ac5dc5c93cbc225a7215933b1773d42e9a4ed135dc9c977796346b9773d42e6b25))) (br 150 (k 7 15 0x12b2ed5d4f55512b9dd3455cc79da666fa0e8da5e4ee4a0697fa5f551fe952aaa512adad146daab25a6859b0444b3d0731e515fe6dd371220eb2a376313659aec3054aca8a592a8ad7be84ed2fa6d944c69b55656e2176df4bd1b5366abd) (br 146 (br 78 (k 7 15 0x14527c41f0226ada16a8a141418f77d4d572d71032b1134a85aa2912c906560956578c16797a618851ed36182d72f4af31cc3478fa205121868f41c8527661a8a89b054e18e67ce49f1623dcad6619e61a5651af453a7cc70f2b130572a5) (k 8 14 0x139227414d45f6ae5d8855552f2dabfaab411925de26de4ed2f9991b1b489dd45ca36b0aa6aaa16ca7d2fa99a5e93aca9ad745bd8393986193575be76337a16a5895068a4ee174d24eaea6a304c9514af2acc36b842aba9ab254dd49764fe733d22e3884d97f4145e4e2ab274ad355c8a29774166d174d5862bcc14fc55d81b2a8a85a7f2b1825155ec99d93518267b262641cc11e4852c4294c9479025bd834f68a8d9f4324fa4d19e9fa0e57ae4379029a9c5aebd0a5a6a5e5bd7942d3da289f982bd14ac917aa6cad8d9d9353262695)) (br 154 (k 6 11 0x27cc929cbb4f533131aba7eb387fa8aa9694bb8f8a99315d99e29506ca99c6c999925dcbc98a267f8b93fd3e5d992df) (k 6 15 0x182d7325a92366094d2babb182c94a838e259db8e54086366497641d1b6bae3650a1a9e460cedf50a47a9d6b50ea6608a529d71a6a821be51bff4689d5414a40983234eefa41d1b37ecb45)))))))
  · exact (br 100
(br 102
(br 138
(br 156
(br 86
(br 152 (k 5 9 0x119a394b7127aa2d7c85d4cb894b3b157c4c5c2e94b59) (k 7 15 0x16e3fa163a9139a845ac68d8940c5163b9548ca36349d4a50a5ca96344c62d896a2d7033538dc4928a936cc7388a2a3719ce82a46d35c084dd162795236abd3f46cdf22661b1c624951b29e898d2c0cd503411355189d638b78d941554938cac43f981174a5859528c91356c38a8a89e466aa1))
(br 107
(br 141 (k 3 3 0x19f4726b17) (br 159 (k 3 6 0x9094798a329aa8d25) (k 6 15 0x1fca70fe53aa43f13cff26a5499cbfb18aa2cea791e7fd2d164e8a758c9daba8c0816d916a344e7628d078b99eaf)))
(br 95 (k 7 14 0x9918e40952910fe8cd04c89538ca932106d1dd4e2e29148531a4921245414c4ff9286fc2cb74d62689089c2d1931ca93693a408a2d65192e96d44efa0c66d244890da538f49d1466f9566a52a845490b2dc9b2a54e2dca91f89b2a4e665) (br 83 (br 80 (k 4 7 0xa323d1b2ec41aa689abcc31468da6aa9) (br 38 (k 5 12 0x48a8c831dd530ee9344c9a8de18a424f16a4e98c086488aaa31e4af46e6228f19a0a42a915edb) (br 68 (k 6 10 0x1271916f350a23fcea2de768ba2c85a6a3b085d8d35519268993c51a266198c5d9be77135579bedb) (k 7 15 0x28291484b112254cc428de5490ee264a9418df2ecc611657a36b12362aa82a9264915188b2dcdf28d26899c4909624897d4d5524e932110296e2654896a4e9521468d9c5621be9123271a0a421d232328a52bf7d5666261682908a4388becc4b148541548a91566a35)))) (br 71 (k 6 12 0x232af33ca930c1471751eda5b4be26b17237472df3ba489330d532dd7b625475064a30c8dd1d5329f419b96d4d6269b) (k 8 15 0x45c8ba8e98cdd19524a4c9513062244b5195161fca32dc67ac5026394a41ca3549c43c95e0a34cabd02639524d00d8f643abcc32eca951843abccf10b4d50248aee0e1fc85a32bb33ca531cc34c9bea10bb071494fedb519326f96e7714a294af36ca92683f1ccdb328c32a4af17643952a31ec9937d428316231cb1859855d57d8c889a8c7b9a88b26337524aca772544cab93b909223118c44c7e39b1c4dc8351a0e6fb6d3689))))))
(br 144
(br 131 (k 4 8 0xaaacacecfd254f4b71559fa7a95a4b0b) (k 7 15 0x187132af296988b7a8b594c5652cab6a62acd5caca62a2d2c93d26762973b23ea62af3b49d377f881a96abcec5bcde82312a2a92a0cecff16f9dc9e7f2511629c9b5790b57d2726e7e17b3f24849c4ad642e4adf))
(br 140 (k 7 15 0x2637561c9d15aaf0c714248cd64651d579e863a6b412467e1233f989454d656245313fe4edf2eeb795951ca09234558d895d66a2922b66b41284b19f94135d459e94751656048e35a567585a0a7b575155f28b53989471892668f494f5454c64f1b28e3125ecfe6a7f95355caf091accfc4e95e1c4ad9fcd6765257754cd751e3707) (br 160 (k 8 15 0x9aabd312165b863c2e4604db3d5f9fad2b189f9acbf58eaead6f433d5a5fe266adf29226da331cb154824962a99b8a331cb19896f17f3128a4c97b375b88bd15132a5852cac2aff31af8b9a7a712fc10e67a4c67564bf45cd633f46ad9ac6c57a7e5651327689a624ed7be4a8aac913b4d7c59e8a89889a63792377161569afe94afe5c4def69fa8ab4e25362f42bd97aba8a3f9e4264bd224bf2c636915a42297a9de656e1763ca966feaca59bf991fe6fa9658abe1725) (br 172 (k 7 13 0xe25fa7e9ec6cdf1754ee6a9fa7b071749d90758e24b8a0e9da6430d3b93989a2c9457a4e2eab1c0c2a886b1a8c9aa16af8bb28f122a4914c95b3f05ecd96251abe0e28e49c9cdcae267c2dbe2aeb7ced5352483d1d2745e4a4f4124b1baa7ac49b156cd42f66a5bd4e3731) (br 180 (k 5 11 0x13514740d2b44dbea9a168bcc41769ac5ca590b2a6c74798c1d25) (br 184 (k 6 11 0x13d49d7338c6cdf2370711b93a769914745d5b93a77252ea4d50728ea987f2d616df2ae5ac95453c9538d849f0e8dc94538e25889292dd44951b37d365fa65222b4ba9170331) (br 188 (k 6 12 0x9295241ca32b5258b8afaaeb2c1d256867646efa488a59bf752be57dbead2a6a5c1e6b310bacd66381) (br 192 (k 5 9 0x4d412335aba9eafc1c6266adf1752b66b1b1be8da465b883a7aba9c66b49) (k 7 15 0x92e8591058dd72335147afada93a92a9b5246d7549f6254907496160cf57e3655d5f53da95260e6fdd424fb1b2a7a6a5b1286eaad9a9b146ca9d0cc44f7537d0a72de3646e0e24e611e64a4fd3d5152546d7510746eca9ea9237d1b4ca4aa296d4f56a7910757aea5d4924d637b126aa995e26abac0cabac6a32be0e28b178daa66389))))))))))
(br 133
(br 147 (k 6 14 0x4fc53ecaa3ab215a7524c89b8863dd4a5595a54855d516be5ecc452d4598c955726a90922b0aba50836962ad35ca1ad8a356d4a28e75294acc946e4a1b8d1662142a370db320c9364e7f39) (br 144 (k 8 14 0x15f55d4f1bc6394aaf2fa91ab33f0bf29d1935d325a899aa931a2ce44c94b4ad43b4aee0c74c97aa53d99e98c944d97e24652a655ea59762667e28a9ec8c5392a5c9333f51c443389cd2d254c4b38c63797ea7d0d4650d4b28d5e59451e4d7d2f5435ac50d4f5f54e7f0709b31c95a46bf45893286a5a9c4ca8451942b919e83a6d5e3125a9ac3f0b5c4954b2cc45a8cf4aa067edf1161ae5f578da2bcbd3da6283a76b7) (k 7 15 0x4331e829aad2baab3234f414e5092a5cd154133d7f53e46afc44c9aa6b1a326797b31246585a326d06a1cac57e8ea7a7e26c4d94c539cc5aa8a436e483a7fa313f4d96e45b1e5641e6a555475143a93a67cd6328985c99eb5515358e8224454d49db89446333e4b39)))
(br 103
(br 144 (k 7 14 0x554b5494a9a5e46e829d9d44c91e9d17b4d8958ca24b111ba1a26a989b9191b61555a0a329dcf45d8af35d3d3f845a369ea651141c8f37d3608f204cb4511e5fa94955492f4ee338d1135b57b4da8626ca7254a15493b8c8498f6a91fd5f50d194ee7b8320e6f91141c8f37d362c4479be9bb689b319414ed6d4bc4aa2299065256368f12a50b7d5365) (br 129 (br 140 (k 5 10 0x9fa0f2347415a9da2cd52b4ed8326a83a3a95a77791268d9166397747) (k 7 15 0x4bd3b475474ac4198e49976142af2ecbf15e933f897d05594c4aa4eeb64be8e475474acc74328a6c479516622c702516e24fd1141ed2274a12c6c2ac8b28a741ab42e6cadfa090737e924fd451fef216a9320c7f22cc72ee8f3509fa9d264a9ae508fe142934398e44ca735ca1578e65f8a737c992fd16a9)) (br 141 (br 140 (k 5 8 0x9aaeaae93555c95c6d65312a69fa8ebca7b4528ec7) (k 7 15 0x5b2d4479329595a4a9429331c18d23479be5849d26ebba7eabd94adde49ba7eab96b3d51d27350ad23c952844e957b2af2a3cd5275f0af98f633198349a267b07125526218932bd5224cc651d3f6f89f9ecbf3993d2bd4763d0cbb2c6a39395651122298a873da29534f54912b114c6ae28691d1d136394557cbdabf5731ef231ca549431e225145ba4a7491ae689e1c55e6353b2891aa6a1d5ede9b)) (k 6 9 0x2628c9248ca566d31cb516aaaa4a8c92fa397b58c8bad8b55567b3925e959232232528f194ae7f45))))
(br 158
(br 111
(k 6 10 0x444ad285412222c6a2cc632a48a1d159f292b51437b8da824c48cdc4312be5ba32a294b112867246caf4fe42a7)
(br 147
(k 6 9 0xc65bd84a14e519099a1a732106555d4628c7f46dae5b9424e5314d55ab108ea6e729792f2be364a96e4e57ebb)
(br 156
(k 4 6 0x27ea2c44a2c744beb6465179891d83a7f1b)
(br 141
(br 93
(k 4 6 0x4fcaf4bc57cd456e5e57a0eb726abf)
(br 88
(k 4 6 0x22f6f0a98b90eaf26289cbd3f)
(br 73 (k 4 7 0x44ca52325b9362bc7b4fd524fcc62dd16a7) (br 68 (k 5 9 0x46414a71a0ac22885b9e66250a9ca1aa68ca8321) (br 58 (k 5 11 0x2428cd1513050e8b3f29622a0a625064214a9fc4531484a222ce2a7) (br 53 (k 4 5 0xb72bd8f1355398f3f14ebf) (br 48 (k 4 7 0x54994a52d4a0d0c83a8eada22a0cd519) (br 43 (k 4 5 0x5f93ab713acca43190bf4fd4f35) (br 83 (k 6 15 0x2d4a3514861c4524ca27315244c57a3193245d844c4a538abb410bf43a2e4cc444c65e5f9319fab24c632510c654a849195ea9a8288a7f21) (k 3 5 0x1352553f41ca5))))))))))
(k 5 6 0x27f432a658e4707162af89544e8629cb15496f11)))))
(k 8 15 0x8cc8c9f8afcfca557682287234fe2214b5958c4dd15354ad2f8cc6c92a329fa5e41d3f8dce53b2864dd2b14b35119b8cc5be4c44fb79314d4de282a4a2651662752f6a1a665e5b4999f93f0f2a2ac69fcc5195ea770308dd6e86b693f2f55b41e6a46c8dcfc4a94a9922228e30af33f2fe37458c87f2bd1b52cadd156e1458ca6a5bd6e724c498a7e8ccbc98a7f3927f252ef1b2325092b5b24a8d8b9add9498aee91ade4ebb2369396e2c652a335b0f228516afcc4a4a329dc8c92a5f3f093c8ca541d1e9791341ebe9fc6c44452974b7a4ab256a828c89d9e5634fe622b6bb03a3ac521)))))
(br 111
(br 138 (k 7 14 0xb396d5fa8aaf0c52bd75a7a364e51ba0a1655e4617b412d50b908915d54d2729b96abaa9b6d94c4c4dd3f90a324653d91bfc7f8b531642bcae2b4a6a2d491156532715e9a867c4d3d146db568915e93d4856b31) (br 133 (k 6 9 0x2d47fa622de3a4a53155e27390ff4c6524c55789a3aaed2c98850a95314fe73270af4658a1a44594c7f5291132d6b21) (br 103 (k 6 11 0xa7a8a36cbd5928a36cf46b05b1b4c79c8a931e071326215ac59c9e44794546d3f498874fd96b50f25487f31caf529724697a5a8b59ea5321) (br 98 (br 95 (k 3 5 0x51c47652b2db513) (br 91 (k 4 5 0x5346d2445a9ff5b0919096b23) (k 6 15 0x44c830be0f248b464fd6c2f5bd0648c4fa0cd613a3ca0ce6af043aa4571ad5e8b088a3293a42755949ea1c4e4a92b62693a428eca55e9336c4494a9b))) (k 6 11 0x22d4aa2a3b391654768a9ac654113193931a5927aea7e2d44e9ed074fe721274fd366396e51ad49d448b524c7f2f64329)))))
(br 129 (br 138 (k 6 11 0xa918c714649b31498ab4276a395b194c5299ca8c2bd8a5eaaeb72529ba569096d2dcbd2d66307089cdd31a0a471b) (br 98 (k 5 10 0x163479ca3294aa494c84579072a652a3a442b55e9d0d78895a838e226d6eb5) (k 6 15 0x2a498ad4574c720e754e8bd489691555213f2ce724be9aa1a22a341c589c44d94658adc4eab56a485692a6cb2909322c711ec49ab5521eca922cbf4e858ab51b6396acf))) (k 7 12 0x41d1b1624c55a5b99615f3544d316654626a98a8cad32e7e44d318dce441e9b2127256a63290ad4e85b947398590b4a467a529921694a8c554b585a52b790820d134ecf4cf8d848a6441a26a2a529d145295314a672ad2d489a4e9896b1b16244c7b5aade2ac7))))
(br 98
(br 102
(br 136
(br 129
(br 173
(k 5 9 0x1192e437d6e5dae27527e63113b7a9e9f9be991ae9fd7c579162757937d2647586cf)
(br 103 (br 88 (k 3 5 0x9920c8535cad) (br 92 (k 4 9 0x4749512a38aaca92649d2329331ca7) (k 6 15 0x12a4ea567b126df2b42ad2a358b23aac6959ae568ad418772552153a641fc524593a3096a18f69644512d5327113a124b54ca041ec992163a51d194189fa6b5160caccf6564655aa1))) (br 145 (k 6 12 0x5b962162a9524b9464ea2947e4bd374f4a38369c488eaa4a325cdc496a9258d4f4fd219e8aca9f3db794f37cbf4fea22f7696959125aa7df4d2e56ca99) (br 159 (k 4 8 0xb2a32992c6ab2c75f2bf6f25696d1c51ebf51) (br 158 (k 5 9 0x26519090e45374c8a7549622ae9aaa6a78cc1d49) (br 131 (k 6 15 0x1431565b9165d9ae2765ec7a9e6f9194debf4725f831699ba6a1bf2d57d3547519a3a5f790a79bf2d4bd1da3dbc4dd25695915f5325897365) (k 4 7 0x4b496d65495dc68b4a336992a65a3296365)))))))
(br 141 (br 159 (k 6 13 0x9cb0265541b2af2b79392aeb6a3aa230c7324ca1986ad51d2335d9e35d398babf590a8ab699525192e5764893d54d5b6b95357e8f45) (br 103 (k 7 14 0x288ba7b0eaad2423b96a2d52a4588b63a6435d2b4c95a610f66395a10ab5124c74c9a424cea2e836a4263d04b52894a5f4b531d327115a3532b35cad54a0431c599c8af22cc78e828902a91a499465399587131d3744d5aa12566b90a31d5ab113650d4795a32b9) (k 7 15 0xdf1beb18df57e8eb7aee2c4a9526cac9a949b8619ae89a5ca5978a296aab57c3da1d175791358d476fd6c4385aa429921da760e5e11d2459fa3a6e39a65a719fa3a6e18f47bbe0c4cd8c876f863e0d9557a2f23))) (br 111 (k 7 11 0x8b2e454972af54454e829ba969ecac4c973712a29128e9eaa24ad0b58d13678b98cf89aa72fad87354e0f3924669d7395aa69c89ea0c914ad35132d395f19b1cfc41cea4391367891907472c72b27e8394b394c8b72fcb50e2b0a56a940891aa72b16f472a689ce5724e52b51da32d) (br 156 (k 6 12 0x57d0715e63b3cacac73f15f8399e9fcf4216972bcbbadafa135b1b03a75647b45e7e136812743493aa910ab127e44d8e99678b8a8f63176c38396d5c448a7e5d98f8530b3d4d54b2d) (br 159 (k 7 15 0xc2a9f6542ca48cb3d2b2b096949561246b198759b28d296a992e6f202ee15c5596b2cf3fd5fa8a7b2b216910b9a46d29734115251196ca33ea29eb5c5e5512a36956532266921c885a7a992492254572bb1fe18655d8d9b2b69115b4ca325caecac965bca3285caf4ea383f92a4598e9928e5a95a54a045653256ac495a8eb9678b19af5b4f62f2d) (br 150 (k 7 15 0x91344459024adb68b9566794e991568b94e67aa42ad526892b1912a4e8e24093258ae4678d16bae20b540ae4a93453d958a956abc5c5a7a18c6c19062962658c9ecac5fd1e464ac832e456ac59ec71162fa9e5f95e2bd47ada0f4b14a204a19170720f5b29e53eb2ccc8c48af295a2e25c7f45a9430e0e28ab652a544b90691b1d322947731e320e655c1c40926658e32331d72bb) (k 6 12 0x13d27b2b4bc58d0b5bd422823294271116959ed52284d72c6922c72b41cb55cabc27b234de3a489434dd3d95b1c95a5e4ad4a488af83d2c58c9710b45c8d3d247512829d4ca92133515252241d72bb)))))))
(br 144
(br 142 (k 6 13 0x4e52f27244a149cb2c5a5612d5be9c91b9789527b37838a565aa4b28a2a895152682d29494e56a18f392729799c979968b46c83d45429914291123284cf5a507a8a16b2ae4644a15292f91a0ed1) (br 88 (k 7 13 0xd72452b1414c92241ec69c9144e52b50a82506a25d294751199da8220e92a64b732e162b28da659e9ee5446d036b8ea4bd414553d9ce24c49728c8b79ca4a978639164519eda9d445e55322950765dc417254cb492d05ae25b1b41c6653242a865765) (br 82 (k 7 13 0x4b5328ac64a910b9586fa0f0b9c9225d89fa0f392ef12a106bc2d321f93958e763adbc4c8e2133394ad4225f396fb3cc4cf4455429edc497a0e6fac602567e8dae32f4ca0ebb25e8d9be44ad32b5086bb2cdf4ad5365) (br 58 (k 4 6 0xcf8d9be5965e33e7299) (br 46 (k 6 10 0xbba8ae5152a4112a114519506164acbb8a93b5058918d0f682bba8a6495850cbd0b5d9ae24a8dcacd758e8365) (br 178 (k 6 10 0x10b13b95cb5632ec4bd1b9585a67e8dcbd76a1085495721124baec929b6d74c8994948a289a235d5341) (k 7 15 0x27eb4a0e67a2a990996b97789123016964712692a4e4aa4fe824ec2c26942dcad2a096a4ec55329ee5408ad6542c393b954c8996557371172a4922176b6f151558d3912341f8a969b960d79c2a4a37d074e5255b62b592464fe82272a13462a67a7b9512b2ed395095133c9d5cdc53245)))))))
(br 92
(k 7 13 0x46cbb6390346d422152246d2d58d6535099216a250c7416e939818da5a811029123241e5ab19a95142d2d25ab1ac88da5a6dd653249e3b39040932cf56d3f0c767a7f1b9c819e449d50263923852c525089408d258cd65b41)
(br 140
(br 142 (k 6 11 0x659be44891a64a5225713088b5c491d44a94889ca5e65ab5424bd392b691ab4df68c9c6794e14e4aced3d4d60e344895b9bf03) (br 160 (k 5 9 0x4fc91add3b063a667f39095ac497a2a99ac8994e52ba295fb1c6c514754fd394f52b4bd32df) (br 154 (k 5 8 0x244750ead123681a8422cc7569156596e8195958e36b1) (br 88 (k 6 12 0x93b2d4346c46d2d454979753241cb7b092d42d1c6590a4cb5c968cb50d2f93a36ad16e8da5f2b18e9c95e132b74e40da7f3fcc79194a9cb2cbba2aad9394341e0771) (br 104 (k 4 7 0x48c7b25ca54ca0c236c736cb72ad335b) (br 80 (k 4 7 0x46d030df4be4e41e2a81a3699) (br 76 (k 7 15 0xa2d1d0b257152ae4b443cef5a37d1bbe8ba1768a37c91c6d8e1847918f7d10d449692737d034b6a37125a51f5a24ebaa8b61ca91b4b5755a6fa52995295455a575b7a1649d2b4b62a28b5b45569e09430f64d1848aadf7d29485d895b5a57527683a571540d2db889fa569da5a452148ddf6a291) (k 0 0 0x0))))))))
(br 160 (k 6 12 0x15a6ba8e29ead2bca9a189ad6d699c94b979474e52b6fcb42655f6fcfc9f94ac194791ade4bc4b962af37eb64be7b1b09996a6a52caf5856e162af4fcbf8d939265bf15) (br 172 (k 5 10 0x56a366facb2d5146fcd4ada0f1d12f284794c90a5b84ca96365f4a55d4bacd65a4bd35475bf39) (br 178 (k 1 1 0x169) (k 6 15 0x4e4ad3128d912549175c4168ea28429268ad24912810e42b507409145d9c856a0f395e4a958cd42f2a3ab656f7a42cb12a70a44cb444a866aa51071d672992366fa4e2950737e731d))))))))
(br 111
(br 137 (br 142 (k 5 11 0x50e7aa587f5168250e529bc851b0755a8be4b94a5989096aa2d3d6f5351b2fb374bd9f39) (br 156 (k 6 15 0x51491ada1653d1b8acd55928b4d12212ead96691104ea2ab2a246b3292529aa9aac974549025156d3ac442cd2239a64a8a166784f96691ada344beb69ea2a49e16a5) (br 86 (k 5 10 0xa0acaa693252da58912d24683592a45062a5665b29) (k 7 15 0x16955d451fcc72d2aca22566529087326caf1e89d222b54878a4452124329db8a8cb51548d2149d29d48c7515154851bcda7c4853e752224854a5e8eb8d2428aa364a541b1b1a91048c8d354a62a8197596a2371)))) (br 127 (k 6 15 0x418b64d926871e52f9faa436e52abad459a469fd445464eb1aa631d2c36d4b4be4f4512754d376da7b150b320d379593d52d2f4de3b21) (br 142 (k 6 11 0x10348d1b1223c9524e96a2a68a9c9c4a89528d88d90a7211b2136efe27459a4521c8a0c69522c6b024e5294e95211b83ce6ba0f4796448d9094d5adb49ca4ea2a4337) (k 7 15 0x18e8736c456dabf1219b94b4beb620c5f2969ea475b4de8a27cadbb8949532b22294ce490a7eda1e4a2afec62054153511294bd1652fd02a694a5ed16b2af09a2f90620d37a2a6c5f96e0aa4eb6c792fd21598bf4862a204da2f51220cdb24cbf4384f96e2eca42fe528113abd5789aa52b345444a2a9aa0d374d8a6ae29ace54b27))))
(br 99 (k 8 15 0x24e89a44b50912bcb58eb1a9594b211624ae53154b451d3643a2a4e8bf4889d5282fa6caf2956e3d91326c912dcaf42ce44d9224b54a14b214e52d137035bd0c5794a5884fe9b512a255d0ca1afe58c6436ce4a5938a1c9e5a4e535069a6ca4b18aab44a62625c4de26a29fe9f14b55e269ba169fce47fcac5291a4e8d64b9325bc76424854796c442dc41a6c5fa463a52845536cf13652afcaf89947163514d51d4664f1b) (br 129 (br 90 (k 5 9 0x35e524863a35d62b71628511d564819c9631b09136e528eab4958af8e9ae44d3711) (br 78 (k 4 7 0x810bb11294bd08cc74ba948d74c94aa9) (br 75 (k 5 11 0x1e5112c44bca913d4f49e26908a52f4d6204f21e4852dd62af) (k 7 15 0xb129488a3a1854a5e9632112124e3a5e9e4a29294084dc44ba349625ea1494a371523a25a8ec4d21094b12fe225cd47a19474765e1212e97f112c45fdf51d8d9292b71d8395aa905ba367520490a32bd2955e91)))) (k 4 5 0x41cdb11244e7294a0434a36b1)))))
(br 102
(br 104
(br 138
(br 94
(k 6 11 0x28ccb4850709b244975b9318da0e8912238892989e451ad298a8a90a8e2ca5648a646592d4ed410d7c4cd5074e89aa8271093893a92141d6319)
(br 154
(br 64 (k 6 15 0x568927922424d53578b72f8a356cb72688da8c6324d6354c15e592b489518c649aa72d134e258d5330c9341a273915b31) (br 88 (k 6 14 0x2a41128351a365696e2f94119360546a7ac6a995b2d3893f23cff6594f89ce5310418e3395191b5b8a3839396591b1c4cb5055b19) (br 52 (k 5 8 0x3aab5c55d41d48757d52b4d8489093569524891351) (br 46 (k 5 9 0x791f465a0ea924454a245a57d62489d04a19ca62145a1624ad15b415a632a5) (br 40 (k 5 10 0x2249d24e728c9c4ad18454912227b90f25b91254934a08c6722a4a5226622fcb716e5fb7e3275) (br 34 (k 4 5 0x274bf2bc5c672b5272a5) (br 28 (k 6 15 0x1122ace4a9625414c4ad0ad15fb6aa2b59c912272b535db9bcb424e489b8939be89cad4791ea82988a52463275) (k 7 13 0x11339624ad585310f21eac2276a28c8792243d46565b89d43c852308928c93a4495215684389121e446d5eafaa4893ad0409a1885271164559ca6224e325c43d15235913414c5193a8848c8f20f28c9d6e24c5120cb57ceaa9226822d))))))))
(br 178 (k 5 7 0x9928521263692a496899658bfa65beb08b4a64895850341312665891e4ad659894860eb1) (br 160 (br 64 (k 5 8 0xb71c4ad16f8925b6109da9ea3adc9dc2e5b39099276f2388d260512514b744e731b) (br 88 (k 6 13 0xea6d96e47ce44b35c12eb1a8e8345d3744e72a31379cab5610af57ec698a271b152aa91b8c8ff36d139c91b2595acb) (br 58 (k 6 12 0x46c891a434c64a91968d85497e8b2726fd453f2631b2bc7e2ff2340d3f45d134dd3b486ee2a489abce699) (k 7 15 0x11b32cafa7655adc65aa45ba37191393fad2ad0e62bc670bf2a4a5489062955b7715edb1cd2620c910baad4e8912b5611066db2cdf1be579ccfe28ea7ac67fce446ca55ba0d12990a531dbe48ec28d8cb37d613f89930d1269)))) (k 6 10 0x75cca656110b26cb79891718f0b2be5a95a37391962deb18e265ced2b9c93b545554b60e57caf4c63719)))))
(br 133 (k 8 14 0x52a0f2b44c89c74444ea40932ac94b311398c88395a473f1314d5559cd2c5b9962dedea58be28d7e2a649a86ab2861f9072952365a8c9b14645afe7e272a313291ab429523abadc4d4ad51906a1a47072c635d6355ae24cc455e12b2b54ab2d053513a91c44b1639351079a90a5ac4456956a5083164ad5290a991465aaf5bf2d044d6672a08ea145912863a41d116b895a3aa5d2829f3fa0ab3392448896e83a7e6fcac2bd6e83a22d7ca86bc451d2f56a22283cad1d20e88b5eca5053927a9ced573576ab211352f6629194a0a998cd49929559475be908518da5699751ab889205552d4b9ac641a9428d135291335133714767327) (br 163 (k 7 15 0x11d4d496d056125b114e44ed2b22eae554a52d6dea7a5ea59234ad8e12d65a8697cc497abaaa94b1993897c9e7e4d49da94274b54b54a98a7e4fe6b279c92341ca52476f57c44d2e9194b2f14649aa691cfe364ecbd17a444cb652828c9d4a0a628ca5aa52d606b1) (br 88 (k 8 15 0x52a6a8332d132ea9a96b5113f57e3690a078d22665a6e41d3129e7fc8ea39715a32d21989359f9074c6a27f2ea52a6a5a89ccd4b5a8a4c899964d67e44e62bb9074c6a25dd315472e2a2854d4b529527791559191bbb8cb98842a7385555752b331a8e0cc2b4a4c6ea506aa5a95927341a8dbc96a4e6264226b2d4fc839972140ea36523293ab22b4d72ea98a6a5ac6ea2a592735d639f893a83519c939554b512341e6a32aaa5ad465a546075b) (k 6 10 0x50d5149ca0aa290aa448511bba7f795a4bcad2a09e4a0a22569ae49cdf8ea6b1911b4b68290a2539)))))
(br 136
(br 133
(br 111 (k 7 14 0x4c433e63634f4a3c8cac8b9b1caca99062643a875be8759ead6626145fcad4aa294f9aa2652d478e973515838cce48e93d95a7e4fd459cc8417e9920e8e29c83204cb2fe7218f6354d23204bf9589fcad4b0834c957472ea5ace5732d) (br 156 (k 7 14 0x14754c5667ead93d98962173715f60e67ad44e9725456a55162c29944c953ba95b54d4151f0a852b6a5aae40952a0943a3aa6aca942873f55d475c4cfb19aec094bb6a27350ca50ad6ac8b12273d5a90a2ae63cacb1d0ca7ab33fc290733e8b21) (k 8 15 0x63afe928af5dac74352c53d6791a97412ae5455db18b2d8e832b2aedca9654cf42668e6b95b48ec6d3b062ecb517663ae6e227841ca53faecc7bf844d2e5164652d5c6ba6f6f2864de57075784c8995c52f77197691632ae8e9ba562bd4ba1c1dfe2ec4c4afa1a56c752d7e31cd7286bb44cabcac41a273767cb45c89195f2d595a1d64ff16a5caca40d8e56488b11024ba64a1ae576286992ad7f143c9a472b32a91d1c489623d9022b2b1204a9528b2aef7928e4b95b954c9a1264812a4b12e557630c6398b14194591b3e5b3f)))
(br 103
(br 111 (k 6 10 0x1cd3f46d732369ca84a925640a724193950abc1d4a1538e655ad4a793748e0e8ca7227f0351d23959351fc9ac650625a9ca7e4ea0c8d9cd7344d36b9) (br 144 (br 84 (k 5 11 0x40d1327ad093ab2941a8c749fe346bacb7f27a2ac9b6bd8c5a9592e6ca9ecad39) (k 7 15 0x10344cb39ae4b82ec834ca845929ce220f6725c839c57229cb9588712c48e1c58956438a7eb92ad44a89629c98c9fa926843554495db45d8aa5395663a0d32142a55167210263d052d28572494a558a6c9c8d24c84da66a24085d94f58e568ed45a1134a2a4b8d275722ed2b4e56244c9ca667b43)) (br 129 (k 8 15 0x8ce349a8a33d0f29aa928cd444d6329d15a5f95e1ed3a508318b27b4654e3997623c95558254691d55a1d4e24b4b54298d26b91265a95e4a9514f49d50a042a2712e48f2a29ecad42539ae2e55a4d46529632b12562d4569725f9fe86514c72c45b23ab1a26589fea20da63d1455254a58ca649595625465514b55082bd3a4a9264c9d54e2647323cab5f83fa3c38a4c9d11e6390e4996c4994e5f98e6326a5ab0d5a15a57a4daea9) (br 156 (k 6 9 0x58a148c952a50fe54ad4ada8f351192854a26d43429519a8a94d56a50c4795ac344d8e2be9bd6e8b1b) (br 159 (k 6 10 0x1435cc63b0d232ae27a82bb1435e6b2afa32a8caca2d1cd70b2abaadd0d195c9574bc9eab743465322b4ad94e8ca65532d) (br 162 (k 6 9 0x15150c4d8c61fc9b51d8eb946435d5e45a8e63aa4a48a8944ccab29b4c95f8c89b45c4d9768ca8ec75c8bd98f1d1d463936ad35c4da2e63ae5531b) (k 8 15 0xa913220d02588ad2af2b54abc58a2c254b55c89b50d1922cb54caec5c8544a67513d144aaaca4a994d8c644e6a8c8ad54935464a958b1c6b97e2a57215a47aa49915ab1136b910a3a89b528a8ae5499aa338d28ebba6e97f0c3a92a52a329aec491a2e97a579f368b918cb1126a90bb26c63a18e64994352519919b42e549464da25063a18e6918d72b5623709b318a63d8e64996eae0929b4648f13631a6a8ca844753650aa4b107bb2a8e5d8c691a26b9638584c79e8c2d0962a91c55f0690d5524ada138d4454af25e572a8cd56b1b)))))))
(br 93 (br 144 (k 5 9 0x919235ba64a7d0c1733752543839414dd49b494529e3f95f831324b5737191892ee67f51) (br 129 (k 7 13 0x1333f53c6b9861329b30e5e2c69e2b2b1aae7f4712f53e8f8327e4bc9acfe8f79232b6a862869b9fca19bcb8932a1cbd3fa3dbc5ecab50d5b4cd942ea96c64b727e98ab7434c93148ca558cf4a18af2fcba9d457a1d71918af2feee2659b46491b4ab627b45605775667f51) (k 8 15 0x15914a4f56e2df4a5eeb66d5795949db6851a548b48d5b25ea229458e8e95aa36931e869912ba3a7aa8c648c932265366bac41329a8eb512aca8a6aa1a060e50d19ad830f83566a258a064650d5b4666263ae445d4a4d491d1c8ca6b5b9789e9b4495448bd155e28f234d5315fc6c8ca8650d894667a2333d11935eb6c0aef358d92d4f6f246d1726ede27b434d6ca2c68daac8ca668e2ad17a8cfc22e0e98a7e50eb6ca96a2b779274b15293f56e6a25e57a7f5b8d9434fd89132a1cb5192867a4fea339))) (br 88 (k 7 14 0x51d1712358ca5a3a8caf15a5cb1c56d236b95a9595b48e8eafc6c41d3157e8f4b16383ab658e4648e36afd446bac69592d2668eafaa33f1319e90a56d435a898af2c0ab33d45d4a4c6369aaa33929eb192d26a28e5a8cd460eb7aca2329aa5eacc1e7a25a92c1eb635c9acacc1b734798965494b516ab29d48769e4631a7515a8752c0c2a5496ba562bed72570725d2312f63a88b56167321) (br 158 (k 8 15 0x14a61a2f6f065adceaaf98655d1cabd6c83a62af8d72069ca36ad2fcaf439174d586a715a25b3925aa0cac28c745bb5c8325aad5396a991753aaca9a8d2528ad4c85795a8730c4b4c29c9be90a8228a654e7f052b1d521d55f26aa28ea870832d87537cda995395b10325d32a72073f4e49cb7cfe790ad5485b95a909d43aabe8b9949527e2d5179192e6909756a654e1a4992943aa42655414d4d220d32a73886ba9cb53ca4c54a04348a26fa429c89ca431d2a254a6b2b20d4ea1) (k 7 13 0x1372c691cfc508dfadaee2d56754c8b918994d4ab57e7f1b2e25a9862e94a146b73a95626c9faac935c9421133ab2ab730d524649fd45434cc0c5b9262e94a3a95617e9f9dc4fcab3a9ae56a55322dcc3265524d4b52a5732d))))))
(br 140
(br 142
(k 6 11 0x1454d52f16f83a865d8a8a8b072a49dd5cb79e8a1262295430726ab928e52a0e99678b0a63472635128f3d6fc0c50972264bd5a6a228b512844e6a252aa67b27)
(br 154
(br 92 (k 4 8 0x4e682989227525ab11629c99e96aec3aa5b0b) (br 80 (k 6 13 0xb14f42365dce461518bb839965693941c1dd0665ab54b150ad9e99ea3a2a454852b54b0337c4a8aa0e25c5598399715296c220c914ad0b2e9472ef12bd) (br 72 (k 5 9 0x4492aa08d2ada16752b6bd09c95ab8cb68e2b561819392dccb0d253a5aad8a8c725b3f53e16b1) (br 88 (k 7 14 0x2b67e63c2c5dac69f98f4733c2aea79da164ed5a9591e0a735cad2f67ea32bcbb838a9abf5741d6e0e256cfcbb31d971514733cb619ead215393689cc55794f5475184799ead63c6c28e8e959075e4cf4f5ae4d93f4b4afc6d5a55d2d5b867ab52d2374726e8703) (k 6 15 0xa2718a99e1a5b937e167522a67a0622a67a169eb5ac6b0ab6945553ad05810df46ceaaccc485a2a34ab20a345a0b0256662bd)))))
(br 94
(br 184 (br 92 (k 3 7 0x388fa3a92ac4d5585) (br 88 (k 4 8 0x62451d3d4c5418d83a88a3c9c4a165c5465) (k 7 15 0x14747388925da57156149524e968795a4c713aa312521236bb28e9da372b8a8a3a7618cc541284a3c2830747abaf651d44a8cb449d2b8a98f69124255065da2b21aa897da48aa5721529ae9904e9365dc553291))) (br 160 (br 138 (k 5 15 0x27e63adeabad7231066b9225096258d32cea62afc6c91a16b7142df4f46fc853b) (k 6 10 0x58923552571b1b54448ccf56cbb4c637451318d96e33d314f5bf0314333e162af235157733ea25567b21)) (br 196 (k 4 9 0x22aa2cc4639e449484cc8f290ac4b928aa1) (k 8 15 0x53942489125c9a4851a54854a4a891486aa2634748d3b2462a9913f66485a5f21aa96141d1b8aac42699e44945a88d75567a544a11429089948d15555d90729ccf19683a845090728e62909229916e83bfd3b8a9552c24ee0e585918dc556359048c553228eaa9aea71aeaab3c4852f4caeeb2455a52656214a4aa64b92c46a22a9909135e2aa2aaa58d64ba2a31556545ce8acd55a5516c3ad33aac92d5152133b15658a2a5acbb08b95b896a8d6951521838508eb150a78ad65be455452b24497256465295425fd9958d1e37a124213b8ac86b2c097225ebb51d2b508454d74c912bb1d50b4888da92b0c556395))))
(br 88 (k 8 15 0x11b4fd2d484568a32ec508ca56d5d616589daae4895b2d1af21838c799538ac7478dc54585964ee0e2c3475d6364532ab09234ee2a16f0b45642aea9413dc6c9c91544a1a7697c870a1752d42eea85065cf5519392f8d9538188b1b4c7147939764852d52531abac2cb2ae6395731e7695ce4b7aae81a7a4b557988af55e770716f57ccf48d2ba3a7a9ca631b8a89eaea1d6a32720e67cb497c8432d4f526aeb0a0e8d961bec56aa31c518daab98e909c4350ab98f47c2a428d91bad99e2ae63ced1b4ae2b392068db4a4b51baa91b24eff48e2aad52dc49ea5e133234f53f33e424854a9c8ada7b1bca9514f4cfc2a064fd3b51d310af51d31abadc9196f6113f31ca9d5e76d4b2a0cb9ddf59d656c6a395ba7ce4b193d98abe9cc6e2b41) (br 160 (k 7 15 0x13d42c65c544e62a9e99ea917d176aa3a92a3623c8ea48c6f2a46ea2529234c44fe4698c6e8a2aa67a8ab1c6e722476d53d59294955144fccf9c89ccfc9d659bea1c2ca292abb91b50d9f512373d908bb0bb55276989d49565521294adaa25b97745818539bf2315191b2c91b5a6fcfcb1ade9f8b7ae2a9ab4bb58e62afc6d3d1bf21065ab73f7fa9ea2a373913615ea71b663d6e7255cc765cee2a99) (k 8 14 0x8d92665c553d33c93a42858ad8aa84a2a5a818aae352d0bb488bb50d168e37d4508b9146da2aec551ad5da5575a89514c67a2435551490a959e24531089b0ae29eaa298cb46b9764ad4a175ad254a5a2aaa5153b22495de72b21858ad29c10e61c8cff9f86d9fcbb93a8e55e76cb246245fe2acb72b495d8589a3b7c58d615153f4f68ea99fe55d3f12256cc67690c1ca3a922a3239fa7a1c58f37e562465a98c6e2a99))))))
(br 144
(br 92 (br 133 (k 7 15 0x6f9969ca4b4106baf64a9cdc495ac62c9ae5d9073ad9424a891bea1c8ccf27265cfe82991252d450ad25a92a929145d9066bd9444e553211672282aaa5a63a143512d4cc94552e89934d64aa8a2a875132d074e48650d0728b39579394ec742dccb41da52f50a5064ab1) (k 6 12 0x3ad9446e469f9ff5528325022afb51a084cd44ea26ca95463a50c92a6ca95e9625053b1be9292395ac69b4755f2a6cacf17ba0962a19438e82d63b0746ccb54cff23665d04aaac433c95a0c96a2bb)) (br 88 (br 80 (k 6 12 0x214455892d4854c8992151254692bb0cb30a852945d93b2585a821461bc9320d3265c2c13b715f616ff5062a9ece497a364553224a9942b5208ad64b5495414ca0f0b4f6732b) (br 101 (k 5 11 0x24e83cfd3b54d23504b725a91a76a0d4491a62565419f93f83c2ca48995da733d) (k 7 15 0x41d4146c28275495154c952a4ab3550a983a5e8d88942c752650a5bcac16b3f8599e9ece44fe168aa4428d419c85aa664a15e2fa7f2333e365551514d0317c4cabd5f5b949554a52d420d6dbeaaa5296a92c2e0e2665e9b2924f515958a9418a0c553d9c95148a3c4553157a5a4e8cf25b595264a17d51a827f9525bc550b4f67242c9ec8e0e155a8c8d3d2a4b78da5ed7))) (br 76 (k 8 15 0xb51d4528ea9d05b96acb26e16930ea0a86aa287535d2aa70a0a3a2c9d536478d74a9035f89553b3c6593b1365f94f419c95983c545b47f141a8a7b4349c838a0cfd2765a4b0b20eff4bd760a2d451528b0bac9fe97aecb242d271fe97af485a7b412a2654b551525858a2c2d2552d3b8ad665630aa2a4a10759585122d6e30b058ebe7f2248329e76bda8224a6594e5d907590af58eb37185c553d9c8cf24c8926cbb595272869c9970b16a62549a2d463aa1) (k 8 15 0x12b184bb1766fa4a65a7691c54456725453d95977410bb52a936527a4493a4da4e5daca20f3913acb85869a8c744ad1d34885c1c8f37d12bd0cf4bdaeb1a5622b9d12f6be2432d4aa2a2a3a99e53ce68242c931a55133ca7ac9151be83a5e34a92b4a82ac9c432e168aacaacd8446d2f6be257a2d3614e45f9ae508b74a9970b1415645138851566c267497348b59c8baa70a7389124993a2ed440f7610f65d4e6362bc7f22c2ec0e0e26dbecf8eaa4112a52f44e63aa097aa98590b49cbd2a62a91))))
(br 152
(br 88
(br 156
(br 141 (k 4 8 0x35ac696b514553d6249e99f2f) (br 147 (k 6 10 0x2d5ad1ada3c94a52bc92aea5a9752e94b590b592d7c14232e14b5296b29ec5cbacbc616b252a5f7d) (br 151 (k 0 0 0x0) (k 7 15 0x28450b725d24aa51255d4ba4954b2d10b2de2a0b585a872d6d442d1732e2ae2972dadb4ea16f1552dc42e30b2a5435465a4b72217543ad142dc8ca5a89294a5a98f0b5465a2dc85a872db8e84217153aa4a5288a98e9296a52cb6b38915f8a883a569fa9f15ac885b138da9963544bb31c65d43b8cb4b1aa73f44e8f7d))))
(br 138 (br 84 (k 4 6 0xe307236a3264b717f4191e489aecb) (br 164 (k 5 10 0x15128eca9ac1c9ac6c6bc942a707a3907b19aea72849a96ecb) (k 7 15 0x35cad06456a4b512fa5a9070d4cb5445d49496ab5c92c8ad5d5224b53f46c935912d248da5aa3665e643f8b65a85696e659fc6595a37236569965b15aba9b45ea445be34b5ac8839fcb5cc9e4c495a0ee6d9fc491b4b53c8c7564b55f6a22b52215b075854146f3299))) (br 141 (k 6 11 0x1274d49795eb72f2596b2594b54c8d74ad533d18e31e6a2b5365496acf12b35eca5a8790f45da56a15f4b519e8ba6ca99a96e2bccf5be4751) (k 8 15 0xcb2550c659139296545e860862da97472ee5e7928e65d8c6593645d0b928ad2455d2ee5e8b2c695abca3ae2a085a98f0b5445f127a3a3caf33e4a2af7124a52d6428ea25bd960e28292932ad29ca92eab2a4ab952686595252d57f1465dc1ca517c8f65cb485a4aa185ed1d0b45ca3cbc9ac954393cfcbfadea88ad29257a8e862af652d4a5cd456535a8c8cb29225acb60e4f4284792e64e21a969fd1e5e5464b03))))
(br 133 (k 6 15 0x1be92a862c68320f2b35c915ecb40a331d7537eca928ba992d65b594741d5854963a96a8b394d44e5252d53237cea4957b27) (k 7 14 0x1325e94597a7f034e428d7aa0cb415195a2692cd4544eb1d15e4a94254af499818bd2651d694a2d048ea84c723a4cad6369c94196b3c4aa5a2372db28a1c2a4a40d6a25b43a09433a92545c8da5e9289b5e60ecf040ab4898da9f5b51d279a9431c47f18e40cd54b4e63abb)))
(k 7 11 0x48a830b2ec1b4a9a08e2cf2a2ada4e1079acb527859251079acb4b196aa2c6d9e81067cd5252d6a244d64a891219f1b1b6cacb68299216a0aa2678bb15263b3e3642d472855193c74224b7ad8a18384d9b59e33d8e33d0718e855d5552b2b8c9492b6e5a224db0ff4b54649ac6accfe4eb1))))))
(br 111
(br 103
(br 137 (br 151 (k 3 4 0x4da6b3928b1d) (br 175 (br 144 (k 2 2 0x17b1d) (k 5 15 0x4c407b54efeb8d6d6326d159aa6ea6a228ec6d03)) (k 7 14 0x2a3632cab5d0d532524a54556e7215b634e65a90a074f22a81a438f272569038ee1c4d48d42d0640cf64988ad8d9346e6f7f23a475719bddc91a52969110fe5d9bdbc4a50b445415c4a1a6a85a82ad4e65aa2a064de2a4e6424a5374d63b67))) (k 7 13 0x979459ea42b18b5ac8b598abc9482366a34a82889e4bdac94f4c545978a28ea8d27d392529c8ea88ad642b90a92d539aca2a2728ad1491cc6429e8ada1e5e1728dc8497a428acc4baa512f10e97ad4a54d672a8a8a4f52f8d857ad457a36a52f6431d))
(br 138 (k 8 14 0x7912628cfe2623ec4c42b6ceb290ea489263faca44cdb94a64598f29aace43946811194ca72266822fc599465fc4c9b2bc5995eff948a2a4e89afd029d11398a720696d97e90c9c6da42ff26ea6a7313226511b689cc6521fe8991398ca502b524e7fa62899315052110e2a922796244855e485231924e7f85521663291225095b133a836d217fa2698ca4909e4c22ad0b18c89adc7144891655454eaf444e6aa0891a5b414c88da5b41449695552b908b742c89cd672a5) (br 133 (k 8 14 0x95a474f29494a46a5bfc4ad6b3127e9a8baad55d98863a745a92254a245fa8c9c94a3288a3a49eaa4fc5fc1e6a205114d494a22af29ea6c4c40a6b2722683c756a25707568899138891340ad4999885589da6ab32714d5aa622770a9ac745fcad4b392561c63a156b92149f9c4ea4fe225cc795448b5750748d3f4689113e51a14b55557a1d4890752256e5ea2c34956af4fd4b211294e4a59382fd2155a95712d4bd9894b55d6f59e272d) (br 78 (k 7 14 0x1671d152afa6a96c456923a9ac65411695a93dae8ff4d4b92869ac4c5991327476722cc8ece69625eff2e5279f89cc4e062bc9b13e9c95b13081939f42fae65b291552d5358ea8a28cb517e3f9465aae4939129fa0691476535124e4e5418e85e889488b94dc9c9caa29ea969fbfc9cc765347) (k 7 15 0x87549d4d7922166675448395440a22af9c889e1d111a52f2ae422be0628c879f93996ad428d6e8516a16a6b6249790a5abd15e91a7ea8a069ca5a4fcaf136319f4b8a8e690af93a7f312a2969134d914969444e52757c751120696a7e815a921196672ca9a90a8b4fd2d46a4c45a5a1318e8b2488ce96ad4854495a7f)))))
(br 129
(br 138 (k 7 14 0x5045285bc8cadc6529569295ad345796aafaa6038ac6322dedaa8cee9a13fadced4b53d4744ca7c845bcde824ecd72d5a92f69fe556316f6d94ce42bd4a5e8af4e8b75a89ba95530717a4dd3d4b531a08a3ce52ba696d516471b) (br 103 (k 8 15 0x4844094a24d5f569fc274bda1db491a725697b510f69eab258a43192221c4ea4c8389d682b2a5258843a2658a5e8d9c45897e8f25e4392f5997e99528b1126222839d44b598af45a950a0cb1d2e4a52c5654a51a4f4794bd7f18659c4c3a986b956aa44e8a59695221555514a59c89ea949eab5470abaccad5490723286a3c4e220f74755e36c70ab1ee362e55b8381ec8f54c74d710a6bdec56c9c9c63a95d0e221fcb91c48d2a55ab5) (k 8 15 0x544a8a64a8aa5793225351badc642954d8ece447672b51526397a48451d5baaa8ca931d3a1723ea750a152d715290a731d4ac5ba729115a88a756a2746531c83a2256ad4d610a44cbf5bad42dd075a8b561522a8af45a95263a229d3a85b90246a2248ad48528e839b640a229d3fca4579465f88ece5115a842a7442a344eaa454891464a94e91a750b728e4e51e2698840abc9d8ead652931062f49d6b8b922c972755a214d72f442ab6ca2bc9d2a4ea31caf15e30cb49c9729d13b9caa49cc854a113a3ab644e53391294f54628d6e23c714db5c9ecad6ab1)))
(br 99 (br 138 (br 90 (k 4 7 0x113349129ccd4b12265b99729) (k 7 15 0x1fe94a644890ecb4d51b08765a36b12a2989459c898a731321d32297132274d4e652519394644ca32c313aff58ab42a4996594148e36a68b7162cb46e3232d2b9082de762de9e7fa274d0719dab665a8e85a269ba2e96a3741113578e630c73afcd672a5)) (k 8 15 0x11d9cac2476a29a891b2ca394a745a96e42932519414442d62291ca494a33654eaa32103fa32ad428a3a7b3946446572b6d453a5287521479274a5548cb5a85aca45a93a27d975190ac41228e95acb2d4b7a885ad36522b22e4a55897eb30af5a94a9ac4c4296a7309d09cab52a8e72111ba9d5550cbae8aa32d22a52463d946598b71c5132e4cb52a146594644e229d23a2cd964796eb590c2c465392d56214a5aac46b226b24e66a26a5ace45ad0e52256aac2caa96b2990cb4528a1abe85a744ad4a8521689ad622cf2b24e64e5aa260d298cd49d555132bcb5a8852abcbf4fc89ac67a15e5c9e46b11da894b210592b58645ac4a88a0a6e8eadc4d9f1b)) (br 148 (k 5 7 0xc3c9c95abc34922ad15a12edb488aecb1219f89fb5d47070578d6b13e96d408af4fd2339) (br 94 (k 4 4 0x169224448f33114d5b99721) (br 166 (k 5 11 0x2969e9a491225bd07157a9e7fa27395842263fcd465c2c9b2de7234ac2a5065cecd744e72b1) (k 7 15 0x15b3119656842a9656cc6d26920e8920ea914558d4f1c55e4fdfe17c7f9c50246cdb89ce428c713fccb15e6b9fe65a27359c9314e552b1083a2483aa4598a3aaeadced4f515466596e8da27399aa9521))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, true), (134, true), (141, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 0 := hmem (142, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, true), (134, false), (136, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, true), (134, false), (136, false), (144, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, false), (106, false), (134, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3.main
