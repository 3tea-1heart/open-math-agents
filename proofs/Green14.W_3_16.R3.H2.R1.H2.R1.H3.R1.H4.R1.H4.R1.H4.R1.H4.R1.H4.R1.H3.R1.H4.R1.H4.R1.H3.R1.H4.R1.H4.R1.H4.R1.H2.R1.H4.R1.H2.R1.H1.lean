import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1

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
    ClosedState 116 238 (0x300080408000000000000000000000000, 0x5c769205000000000000000000000000) ∧
    ClosedState 116 238 (0x300080400000000000000000000000000, 0x5c76920d240040000000000000000000) ∧
    ClosedState 116 238 (0x300090000000000000000000000000000, 0x5c76d605000000000000000000000000) ∧
    ClosedState 116 238 (0x300080100000000000000000000000000, 0x5c77d605000000000000000000000000) ∧
    ClosedState 116 238 (0x300080000000000000000000000000000, 0x5c77d705000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 112
(br 110 (k 7 15 0x4bc445174666e9b12f4dd3c8ea334310917c97abca54d94628d7a8f11d43d0d505174653d4d539a191e83126979564d92e2b27952d2f102a34e8a306e7921d3224697a2f09222b552857ad51527542137094aacc4d51d4d92f33c5f56c8f52c9b5997a2744ec54b526697c25571304cd45221a549265195153a2f4a150cb39c8b32ecbd2be2a2bc551329d28a4c9354bd239c9e56b2b) (br 104 (k 8 14 0x53c7b0b585a963d8bf3713a5296a5bcac1ac775196f132e6a189d07e5b97e261129d1e509358449ae56ab113358b122495276564c887214f61ad371ed4615e978fe448be3dd34cf1624cc55562c56e830ba4093d07957d752f2ce0e8ea2fd1417cf3514e9694662a25eaaa748122497a1aa58483da746787921d5e9325e8f25d6ab30b747a9e52c91264535234ea2a4ccf4a32555e54457912752de5e44cfe9b) (k 8 15 0x3c93ab52dc2326f478ee8596e57a8c5e95e275331f49995a0c1129d3eaac3e89a3a8da40881529324e5455748c913170823ba568c8e244a64478beafa5e7d4e88ca6489132a12c457a762a28d134bc97a744be828c93a8912f3b9128ca942aca521d9e2ae5e47ac6121336125e7723aa2a2b2b099164aa1ad1d578994e96f0dc6b3ccf56ab313a46517544891f413a894648fb795e97c2566950795a8fa4c90945cb52644e9325096aaf17c4e9325aa3d669b)))
(br 132
(br 89 (br 151 (k 5 8 0x50d5671126419464e95439adcb9a269ba864994324f169b26aa1a4e4dd36bb) (k 7 15 0x89254a514a7321c49c7321e163da26254a321d137d93642c9b21f3e8f0e609619d5d6d4547b47dfc569a24e97c9992948d1345d33ab91511f4155e6e4dd2926f0bb3afc38a3260d6d858713d875274934dabc9aaae8ba1628cb162d2144e4ecf)) (br 95 (k 8 15 0x97df59315728d5b4de6647533a785d9b715294dd9793342c8ba433717b5b55128d369acbc2966b27c59ac6e8471f9025a4ddae9732055d2d6ab97ca68daaedf4b22d48ba3aa519244d348bb74d7551369a9299b89a95b2fa789b9184dcd6262732f4d52948e4f0d15651adeab8fe26a92a955b4a64e26c7f0ff579192989bec8584ca6c7324c8336cfba890b14a4c97a56d46fa53d7f3eca7a666dd6e4a8f23a36cbb91a524a5239b85ecdd338585dd465f67) (br 110 (k 7 14 0x11945e66535454751797a734349c7725e47cdc97a4256e3222e97aad7b56e4f130aed064e8a87f08f51c9e3a91bed0b22a8b8951e4a344d0d4664e5055b525438e927455179c857a553928cdb9191d42d4d26f23908a09d44949d4f0ea2487f372428ea8b435465e9b) (br 104 (k 6 12 0xf61574d16c7b56c9741d0c3d8a317e1622a8317d57370cf45556bdab71316e33d56455294dd233d92323cb751bec9192a43a422bc892dd464562621b7b544bd91f4f24f1350e5e9b) (k 7 15 0x12349d4328693d7c4dd234ad3c4a9fc8f28647a1c94a7292a46db14d94c4ca31460fe5ba54b1286a34188ca4a91a4ec1956b12be43a9e67d9c938872953ea37d8b3d6d0b3ec7b4785292e36947754d8238d64552329537370994d9068f59c4b91252d0e5e0d67dcd5432dc2266a8c8a5a196eab0fb2ae6a938fb2ae32a322a52a6e26ad)))))
(br 137
(br 138 (k 7 11 0x5ec67cd49ac64b70a6b24bd9a85299335b68ad344c910d6e53d372b3418cdd4225a27d8b329a5ece5792e2a6d2452936c99a89b524c95b8bf91f4f4dc4dd1c55b52ac94a4dd06329d25e0fe4dce549282bf96ac99a93251c6dd063226d6eaf) (br 144 (k 6 10 0x2845ba328ba3a9aacc51d299e8a586a3b691178c8919ad343f8bf2f5b64d556958b5345364ac9aaae4e8cb741e467558b69aa32a5a56cf) (br 90 (k 6 12 0x94cd47f49c2866a689bb2b2d224cf24e8912747912689265ba2654a9b13a2654afb1414a52f253352a89d58caf4d4e21ae8617c8f2bd36b30996e9662944daccf226d5eab15ab7) (br 78 (k 7 12 0xb329445e6a68b746ecf47da2e26e6a51e325bd34a193626ca3132ab2fdba26cbe4d487b745fad85523cbf26d4a5b97b4e45d11caf26d674509b0a1565919aa874d4489b2dd661338bb06a6ce579265bb5d) (br 72 (k 5 10 0xdd26a4d96f6309b2dec626cb733ce449c21e723c927356e94a4ad9eaf26a4d96f87) (br 156 (k 6 15 0xaf58e9a2ea1a2cabaa11a48134457ac426d5e992f4b69ba9e97ba68a1344dd15ead264c61449f3f83fa6417cfe44926a54d8b1238a1204d12c44da956e79) (k 6 10 0xb126459a9a679ba7923233d4d9a96e670cf9a902349926892a4cdd4265ba1ac9b5986b4d4992ad9eaf)))))))
(br 142
(br 138
(k 6 13 0x1595248bb2413f3d21cab9a24c96abf2be5636d354862e11e57d3e5e9b1f65f92148c2ee9f2f4d98cadace4cdf67f25697992b7)
(br 144
(k 6 13 0x4f5bb4326a27adda1a6c5796e559065d9366ecac9589388faf99f2b85857d6995c2efe4ad2f52c8e2beab91e97cad369a96e42cafb3acc4d8b348e4e57d3359d7f85a6abf)
(br 90
(br 180 (k 5 11 0x19248856abb6d25f8725f5f3c8c92fd5e9b1664d97f0b0f2949922fec69792f57c9cb7) (br 174 (k 5 10 0xaf26dbd685662bd9e91d64ad96642caf67a474b24626d66bf) (k 7 15 0x4bcbf2169a8cf347325b9e44d5664d956af12e59a6a9d064a2529cc942142cfa8e40d64aca8299166c94f436ca4f22469b13e67bec85afc922848f03a4d47223accc37515e4e97d2dc6897e496c4509ba61bae345f93aad856d0cbf51d5b5789ad2ca5a1d671323ca533d4bc9aafeeb81)))
(br 78 (br 162 (k 6 10 0x42c9b0c924499568a32ada27b0871fc9b27d5a5596e9717e478fa4d96ea5081264aa28469205361a4a55b89b238bab3) (br 186 (k 6 11 0xb31f44a6b6a6a1c7db028b9a29b246598465123caf264beca6b453613226d124bd6d4d43864b454b51) (br 192 (k 5 9 0x4cd434d49e8c9a692e9195e528b72856656451464fb45c64b453751) (br 198 (k 5 8 0x535231a2916c599184b315e5293659932465a351) (br 204 (k 4 6 0x4d8fa68c8ca895d4d8fab309959a46a5) (k 8 15 0x52522891332332264d344fa5cb3142689666116691a6a79136122ad2bc9b3d9274650b1fc9b155c4a92914489b4b8bf4acfb1a29b918551a28b9f69b598689547f2dc9b52d445796e565234d5223c84492f5b5343d966af2f24cab29116ea5089325a29ba8ef44da668596e9a8959ed2325cb3296a3b10b35794b28cdb2fd362254f43963d895948d222b4d11368925caca324fd347d937230fb45d36b31a24da96a3a5)))))) (k 7 15 0x4ab2458ed2308a5374cf3c83aaccdd33d5e2dd19a8a8411d665f936349069915a689ba5297e11d7b2934f27d5e4bca4cd6c6254d106336943aea8a21cab33eb2514a692ea2d6772792b399624254a2149420da953cda46e9a25f8b715a508c4689546d90f1237555567322146d2b455b4a2450e966dace97d243b906478a34da66a291)))))
(br 147
(br 87 (k 6 11 0x10b2d62784ea42a323e16a0acc17f6b5fc8f50d672b09932566569ec2049960c7b13294a4d66284c9344996e93751c5aa735b4bd4f91a6c4d90d2857eab) (br 72 (k 6 11 0x42c6ed146ec843ed33266b250545c18dd90a5f51099a8912c4a53ab12f485ab6e8bf23cfb528bf23c9b3ec94cd6469d11e48c957d8932ad7e58a5f63) (br 82 (k 7 11 0x1ba79049a6c4dc2c5f9fcb73cce4436a2434aa0fab326cbf17499b750d3cc8468a92649322fa9b4950f2de7250c8f1564cacea22175760c7b4ae429d0dd2645d1b545326ea4f535204509ba9e8db753c975627562654916f393253ab5) (br 62 (k 6 13 0x9b9c9e422485a2e793250e97962b50b34dc8421cc95aaba90eac162919bb213c90c1550e9c87f26eba908791b487630ab6e92e3f9369d) (k 8 15 0x509a258882792b32119221a2e9bb75acad4564f23690c3f92e494d124a68d65369d0a12c4f21a2929f69b4e93909a9ba794f5377517e58a7b635adb426ca143dba598992c459a75211845ba1732274648f64c8b35083a5ba6c4e8c236a4243ba86493259a7521a8d141a29b4e8dd3c858d74599f654d763d85ba24d1324994ddd4325369d5a859a6c7b42c4dcae42551593ca422eb5927b955a8ac9e46d2185e8b5346b29b4e82fd594da742fd3dbaac6b5b685fa6c9e92a5fa422dd0a30e64344994ddd44e97e908c23690c9ea4351a2835888d647943ad443a7435a8a59afc48cb34d8f7212a97c136799c90d2f4dd26e4219248df69b4e9a4678992c4bd1846d9c92b1325ea6e4224c649329b02f3750b1ac934d9e56a73)))))
(br 162 (br 77 (k 6 12 0x214b525e95a42929765b925499e44996f6310a368f351272a4aa2649029d0a313adb484f615c932756653cc1a973745d2b8a91945dbaaf) (br 72 (k 5 10 0x90d8c56a9a6e9335117e68a7450d2b41851ab4dd1ecd120d2b4793542d7eaf) (br 67 (k 6 12 0x1112bc42a923ca4234d442b592aca929c8c9525394a4792ad5f3509d1b479455212a8551b5152748a93aaf15c645d5515991e4a9ba5692b5797f0b1066307da957e7f) (k 8 15 0x5d4b754442cb73c8ab4e8c9a892c7d91e22e90dd6ee2ad3b9f23295a2e5f91e7dd8c1e49d8c8bf3ec8f38d3c6e8f6498465265bb44a12b656454cf3746eaac5690a7b4188ba6e7f4645091f3542d7e50d350a3484f695c648c95d534ad4c99250c2d66af0bb908ab5f92a6d895a0c1ad667b2ac5fb6d5e5f07942aa2154795445d90a2a2fcb34e88f0f68323202b9cc5e1638accb6b0690a56bf579a45a8953c99e8a8792d5ba4569a3684667ab32fd5d1b44cb755e73035a146d454ce2cc773ed0b2dc7f3c93a4d45542cad0b7958dd558f6831a26ea3c9aa32284c985acd5e7d)))) (k 7 12 0x26a8f1b655c6433cdd15a7b41d0c9aa863d8569ee3229a8a9427117c47254dd55cac36cab388ab8cafc36d393a89d2d68e1b515178bf218bf254ae1ba792fcdb255260d2204d12ca3264c5486aaaa19ecd69b)))))))
  · exact (br 75
(br 87 (br 103 (k 6 9 0x1439d94356d3b3d917426168322cab1a25c93e318632c4952e5564590b0d1286428a8ec8b4189320ca72b) (br 91 (k 5 9 0x954bd2124cb11566da1695ab658a3c908d1458955592658c1c4a95a509629b) (br 100 (k 6 11 0x2cc8326c534dd8ca4e85883a84c650d072e51a4dc845c95a1168d42d6652d21839212c5370921ea28b318e6a8c91a2c53715) (br 92 (k 6 13 0x48487998d6630630e4f61f91f0b3844390c31a1670ac4a5a0e0ad3598d072365685a4c24caa23e167091ab311e70a7e8391aab09118cbd4f5213d8d2558359b5629b) (k 7 15 0x86a728acacd72128a86d6ba1a9b2daa19bb0724242a1a84a3c232d14188ca4e70962d14786da452a2129ca44b108c8a28590835a424b10527489022152a58b45362443683549d224c9ac95134419326111e2453641ac5ae09e4a90e91264db1347556af4848c249921455324090a26c61204993857ab3))))) (k 8 14 0x21a47c2423c7d9a21a4b13fa6e12bd32421c7da3c775c847a2afb4fd7aab27e24f2f1bc9f7d8a1cbd36b7063212bd47956cf0daa38fb26cae99a164294359d330737daf6a5d1c6b978fb52cb395c6b42c9e42c2bab77f1ac2da1635d9c7737893a86b38bd9f4bc385724d95d3342d1e4ecfb16d331ad3e0f290ae61eb313f43cda8684f43c9a5e442a1c5b2f22d90ea5c241acc691276a5c8572344992970967909212b9649330d69f43d66d7))
(br 72
(br 87
(br 103
(br 107 (k 4 8 0x27638a423da0c9320e8b1070b) (k 8 15 0x1734f1a256ce45c83a8fad10a568a5418c953ea84b95592f28516216d12e4a1121a785eb3e2d072b0ab42d296895a0ab42da25095a8315a939591c0fad1284b9558f6498954bca1c85065f0e1b5a7695829475358f23eb4468a549291a3e8f2a111ab9558f61c2d11f4b925ead4984191aa11f470a543847f358b23eb4517070b9358631fd2b4188317c573d893b44950fe46a4eb90653ea2ea15584bcc6939ad4713))
(br 92
(br 131 (k 4 11 0x9f3faad5b52d2b1ec752c455a4c499429b) (k 7 15 0x9b35c9f1848324c4190e2b4792848d10b3592683ad9ec1e536309064686b9d4619f9b5212169b88d2b45e95b350a1a7ae6b3a571d24b0da89355044ae3a2a91a86d4732437022162f48d624ada8c945fa571d436d22a3255fd6b446ba2f51d1b49acbd0d9088d11b552b495cd67323))
(br 91 (k 6 13 0x3d8be9583c9f4bd83b44a5051985a252926830db49da2528a530a3cb11a29503da4ed141ca33a9629b1393e8db308fea122622d2b979b64d926ad) (br 104 (br 94 (k 6 15 0x454242832acf6494759187536a0e38429165214e62a454021fd150ada5911239c92390a0f552422fa86c84a8c7515848b2624d6b86720fe9cc851d546b24cb7435aa28a8eb41) (k 6 9 0x3751d1ba4356d8e9fc1d485255ba369469b10d9194a26ca36ec9c0ea49d34da9f90d0f54a4fe3b0b)) (br 88 (k 5 9 0x26c8307d1a41d164499c932dd14a21a4b44536434dd4466a4353f2ac932964e434a51b616bf) (br 95 (br 73 (k 4 7 0x874a43f94693a164da642166d3595aa5) (k 7 15 0xab9985e8d1c417c9c369562f94b0b08b3888b1b48121ca52ae4e214651b4a14d836c8c6da96166b12f0fd071a48f458a622cd62f48d2950642c8d2adb626536431566d8a626cd657035b752322a91cbc5313240a3c0d56d1a66a5b469a8c1d162f499445360de46af495295062f48b2646b295567f0dd4588a369021a4714a4415e83f9e4694a5454a94275)) (k 7 13 0x4ad072123fa0c419b6d70a620cfe20a0e95a3c29e93882dd848d29590983a5295026e6b9092150c5e1ac86485372bc245a44b074d66dce4996e92f49d13254fe9b25689a0e374492fa6e9a46ec24994a4d620d1325487234fead)))))))
(br 92 (k 6 10 0x15a550f45bd74569af3909b42c571857e6b8611d49b9f9b424c9b9fa1e1dd3e7b16e3a9564d49b2d85ba889b2dc2dd4432212a8c347d2b66e2b61642d0e89) (br 88 (k 4 8 0xad22d1ea19061f483225aecf09f43daeb7) (br 91 (k 5 11 0x28457454509f6309367b2945f82868eb7ab70d1f69a4fcadd347d9ba16891123d94293) (br 103 (k 6 10 0x2868f24f131ae459422126ba274d4848b4691329e89c864e53c5569e3762c4264a94a3b3b142c5c9e16bf) (br 95 (br 77 (k 5 11 0x10909caf4751029935b753f10935c5420475264d66d0dd665873595c89) (br 133 (k 6 11 0x4f19d1d09993a3b234fc35b740da3bc247919cd6a505964d5b529ba91a7e5715694a4c9d9d4528938488e89) (k 7 15 0xd649a2ea5284bd29a9084de4697a2e9ac24a8b5cd615b84adf4d13784a766bb1f51486f6151849ae6b2b9263a80da56c2551515153753b2969a6b1d6da8d14a448ea4988e4fe6e2126b374a50bc7524e4327))) (k 3 6 0x7506a3e92a508c2db)))))))
(br 69
(br 87
(br 132
(br 88 (k 4 8 0x44c711ad072fc8f254868a336a0e9b) (br 103 (k 4 10 0x1320e36717e328397ab31f4d1132d7) (br 91 (k 3 5 0x254a5234c912aad) (br 94 (k 6 15 0x1fc9b2b4919ae83a7e6536a047d2548d1023a92a469a42166b145a285166839ae49da26108d215464a90ee10a33590a2b4b342cc299) (k 6 14 0x28ca52142b62668849a347161493d850b24251c64d159883345ae2b47f4db24950dd22aa09b4859948d4c9a21463f9268121c8d11a439e47128a99a655a0fe99134ad24d2abf)))))
(br 138
(br 54
(k 6 10 0x15a419666b8b346b244c90a46afc3493270af4469ba232b34cb3c1c4e168a1a1078cb44fa2f58b4d97eb1)
(br 48
(k 6 12 0x5e99e649fc35d925e97e544d7c4a3440a8a568928ca6ea34ad6499e68c6415b1325659a1a6bd1c436499e5ecd4e115ab7)
(br 66
(k 5 7 0x264295925e9ac52a4c509a25e932cf0fa70a1a5097eb1)
(br 30
(br 60 (k 5 15 0x11926cb71d4e1435a26797eb13241959ea1234a509aad) (k 4 6 0xad2645f96f3d1424c94a5ed64479365097eb1))
(br 24 (k 5 7 0x588e42914a5914252962c91a45699e709425894a79) (br 18 (k 5 10 0x15a5291ac90554c8815691abf2dcbd0995691a5e9d4434dd235426897a4cb3c5e94ab1) (br 12 (k 6 9 0x5936c3f9c3c0e345e95a52da49a8fe7096f3314a4cc845e95a4c9630f17e4096e1f50d6899226ce14c94a1fd5a79) (br 6 (k 6 11 0xb12854956458b243a8fa709a2589642ce64348b3812649b8b7a28b3998b7908db2c61f391622ccd76784da1a708eab12b5a226d356496e79) (br 42 (br 135 (k 4 10 0x41cd7509a24cb3cb1162bd324b7) (k 7 15 0x4dc9bdd470ce44da329a8b17096e1624cd74adc0aa2204ad9c96527ce119f393fd1426d194d458b84b72ba56e055113e709fe8bc31373fb0e5d539b4e345f97a5bb9e2de73331365ad078ca6a5b8bd33cc95d4b73fc84a89364e49f595595354119259adaacc8e322c66a2ccd77096ea3)) (k 6 12 0xad234a51925f868acd9e5ba8c589425295b4516f330fa4694b211cc6895a5b9930f1625284d2dc75568dc6788d9096e4f))))))))))
(br 144
(br 54 (k 6 10 0x1f47525451a5620f2b5f97a41cd767a64a517a6791a52a04689064d97e97a0e5eb06b1256c18f6c9) (br 60 (k 5 11 0x16b1ed2f958a5255ae8391acf0b326d1ac906b5987f2fa9a32a0e6eafcb7) (br 42 (k 6 12 0x30a647d2044c9363e9ba8d1362cc7d26d1ac916641a941951930843afe97cad0735d9e3f91e5fa84b1) (br 36 (k 5 11 0x855151d08ec8d7e5999e68a6481083a159ea11452151a4cb24b1) (k 7 15 0x28ea11c499344810dd649a240d144a97a689024cd742949b348b211b595151d295323890220ecf50832a34dd15c6b1d59258a145097a6493240899ae84d375951627d1925bc74a5428645288d4c8e2408cf50830a350d474a564962250dd4a87d5150a4091a2c94a232cf508599424da34a56496231)))))
(br 66 (br 168 (k 4 7 0x5a349c299294a10991a59e6896f45) (br 174 (k 5 9 0xa138499254cf344b72c449d0b26ce14c8cf5096339) (br 180 (k 5 8 0xa5234691e4e1284b114a33d422ccbf2dd2a2fd6345) (br 186 (k 5 9 0xd73844c94a589438d132589433317a4c96250c3c3449967962375921b4dd5f96e2333d4750345) (k 7 15 0xa5284b11425e984859c34b16643a178729a9a9879eccc6796f0f04d2547d5b53d234dd11a64a04f21ba99284952c4923451d2353d374c20b7269a34d1f48d19f3d37673451668590e4f535998a7a2f3d2351d23a8bb768b990cc9ac7096e61cf8c912468984aa324572c4cfb98cf40885a324d9c299234a519ea12c6738d))))) (k 5 15 0x6d4349b3746517e4085aad3847d234a11363e91e86942b127ca51ae68b3cb7)))))
(br 132 (k 7 15 0x68ac4c925e3b92f3388726c751acde1bf1e3166f28ecbcbefe2c4ad2f51eb327c34562ab0892565e2cd279f885cdd474bd364fadc10b23ecf3b0dd2721d662168cacd6255b3c59a9e4f91ed70694c9a2258138fe69448852657a4a86d2f47f2541b532894d95abf) (br 138 (k 6 12 0x9daccfb23cad12f1ac7f2fe769b0d65299f4f1365ea1c2fcbd4d96f1d12f23d6626d6e5fc4c1bd2f13c8f59843accab6796ee107f284509023ca357e7099e68868b3c9b528a52356ed7) (br 144 (k 5 10 0x1364792797a1eb32ac59b3c4dadc858febf19e239362ccdd5f96ed7) (k 6 15 0xde858d64799e3aaccb12ac1ad3634afc2c4612248d11e855986b90e1b8de4790ab353d9e112d15595a35c9b5b97a226992f44cb5d7f39)))))
(br 66
(br 87
(br 132
(br 88 (k 4 8 0x52b446896e8394a8f0da9519eb917286a4ebf) (k 7 15 0x2fc13685a8c8ca166121b272357e99102952dc598ca195364792a26cdb0d64fa8c8d184cf4caf442d66329363e89b0e24d926b34688ca0eb30d685afd4ac90a35e99ee11b659a4e23cb31ac5733d46204485b6751ad361ed154354a648bd4ab445590e4784cc8c419ec4dc1c4dacccf8e88f11e59c74fa16e7d0743d0be26c8a6dae95d4d51a1951923335234571847533d7a25e46c8cb333e1ab9))
(br 138
(k 7 15 0x565399a8fe4da32a138450936b706d1f63234b442a8fe8e88e9343d37542c90a12dce19999e284e18ba3427a0d34d36c64294e4796899e1f4b7465425f992b102916539688a32fcab27d62bd0a34d8b3194a126d1a2fcb11bac92a2bd8c9c299)
(br 144
(k 7 14 0x33cbd1365c96641c7f2c56e5e9f45fa1a5af5ed08a7cf55943493c76462fe9a2cd9e2fe0e2cc7d52a64a69666b90723b991952b5f97a234bd2556e1b47b11ab341d7211ac96eccc2944a962519f69a4ae7a2c4a58683d8fea526dba465794e4991369ca324cd642766bda5594e529a6a1ba919e8c8ca83ae57ad123a6e93b42d4b36cab2789bc18d12e4ca2e4d1294f6204b120eb94757b17)
(br 168
(k 6 13 0x16d368b0ae56d3857a6ed5491a5eb6ac6aca233d2b6959c29bd34a6cd487a4f0d1471a4b78e8aab691d43dba46a7a0c999c750743c99c9d1923a8cd0427a64d1b98b71a4d10746d0db6d2350345)
(br 174
(k 7 15 0x1a294da55512b4a59e598d12660e7d252a0d343e932c28cf2dcbf144b34ac745c9922fd62185326d07f33d72104b91e5328d37427a95acc832ad42408b3d6595514a15f9c21b48d434599f5725b84315c751fccf3841e97e3c8cab96887d0b7aaa6ab913647b449e89aae56daaa04e15e86d33d6339)
(br 180
(k 7 13 0xbd1a294db44be663e85897b5968a2eb091794cf43467aa0d94dd16250d344bd4d445a2bca521e529a0c34474dd5b68253cfa1925bdccb89732c9548e91aa69bb47999194453d20f4d192dd688a69ba9e9acb89a2558b92b595594746d0db6d2350345)
(br 186
(br 156 (k 6 10 0x4d55509b5c9626d0bf589434d119555a233d2340cf41f4d143eaab2a6a9eaf4264e15e94a50b742e57968a9f0d) (br 64 (k 2 3 0x11d1b56d) (br 163 (k 4 8 0x6d0995c96e64c754d3753d) (br 185 (k 4 9 0x4754f2647d1b4d10db6d3753d) (br 42 (k 3 4 0x452da8ecd4d1) (k 6 15 0x6e8dac92c4cf23ab91414ae3ad6b3ab6a7a6e8024f4ddcc8a14753d374c24f51d374f39f14d23ab6a7a6eec4d64756d377324759d5b53d374f21313d688da29))))))
(br 198 (k 7 14 0x4a46e925991726106b2c66637a9e4c9a24a541264d1cc8b91a4830a4b7344c3731a25882e6824c9a3912c6e65534ec893e7091d3748dcc90b384b7344c39f2da46a042b2a323da2528d24683690286afc358c2bd33d32708832344394636cfc2391ab333d7211a6e965ad4d50d21a46a05421b4cf2956339) (br 204 (k 6 10 0x10d27a6ea6a86a8c86a7a8593d1364542cff7b27a6ea6b33266a7a2e2e4c92943c892998e917474fa172518fe249f6da1bc6145c9946899384c9285bb45) (k 8 15 0x8d464c94a4508c912d7f33e9a469718e9599e9ba4909a24d2a324b9344fa565194a67a1a27d4f6da2651a6e9e4509925f9a2081268fa36ae43eb24b78e91a0fab92dcd19e9ba610a321cab23d725883099e992c45ba869a0b1a6aaad11424793659973353e8812e4994689911481232aab467a1728d464bda66564e194a6f5507d6896270d3458cd57a19e99234e113270af4a16e868ab3294d54f0b787cad2786ce46c69a468498e9ba1934d2043ec748d374f24a4a12c294adabd08d33d32708f219ed723cbf589434d1323c942dd18565565268589b6da3e91a6ed145357b3524ea7c3673a5))))))))))
(br 132
(br 91 (k 4 6 0x1133ecbf13e9f97ed706f3da16b317e9b) (br 88 (k 4 6 0x4650b33c8ca1ab32e45350d248ead7) (br 85 (k 3 6 0xa514ab9374cf2f4e1) (br 92 (k 4 7 0x4fd2f1924cafc890fe7b0faa511eb3) (k 7 15 0x8911d1fe7667a2e2948c9f6d70b34546d294d69b4c89b1a49313ea544afce10bf33d83a68bf868f68ab44db09b5fa544d8d23681a57e379ac75255661a26b3ec2fc6f35acd4ac917e2fd661a59e1f4c23a8b0a32b32fc9b4c9c2bd)))))
(br 159 (br 138 (k 4 8 0xbf26e76a7a941e5925b962d717a5bc74e1) (br 168 (k 5 11 0xb9294e133cab2ccb72f426c692957e5596d5c96e2ab963ee8f45) (k 8 15 0xb72cccf27a36a3a6ea045596fcb1665b9625c9548ea5e94a4e67a2287dcc859116b9367dd1c56d679d9176b8cf2f69e7085e95c3a9b4991564f3916e204552499933ee62c4cf207622dcbf16cc21f6adcec8bb5d4f3852706f1f5173ef6ed08bd6d8c6738d1667d9334a52f49d1143ee6148d12a8dd408fba38e153c9a8ea5096e3cc9e737517a49d4f9e8d11846f1f54f3eeaa86867accbf2ac9e8da8eae4b1a2da4386469ba521e64e45d1143d3319f1d2aea6ca68b5d))) (br 60 (k 8 15 0x409a33d2349e91b5d434dd27a68a9a869bb7509911a611acb159a9a52895294ab2fd9e325bb451625b9924d4e1466de26ca5474e1bac540d6b3294dd33eae294dd33f063d8ca163758ac845f8de4fa8e67894d9d174bc4da165b94537667751415b68aa5da48ba5291a3b5d1367096f15cf89333d0b2eb3352c4da175de785b99f1527a6ed16de384b987eac325ae2fc7723d363254a708a55b9562cc891ed73511425999e5597e46932529232cd726e8529ba67d5d831964387) (br 195 (k 5 10 0xbd2e4e1294dd137210696897a649424c972264a12acb7384b917270af47087e7351) (br 168 (k 7 15 0x169325192e46890d5c8e15ece464973451321a48921c99688896789b33c87508a5649c2344e12956e5e90d51572551323254a6b8d15c8c91a4992e68a708d1264a52dcbd3862a0d1a27d8d1a2a42378d128452b24e12dcbd2e4aa1f) (k 6 9 0x4f4bd3754d1730d0cf9ea3aa69bb451625e972709bb5d1b64d8dd2972e9792721226b6ab2a794a8e9c315)))))))
(br 63
(br 132
(br 81
(br 42 (k 5 12 0x2e44daf42084c9ac593ee8a294ad2f54d479babf21c1ec895c962d717e589aecf112528f6b7) (br 54 (k 6 14 0x8a9e519194478877d89bcfdae1ed3f57956b90d64d91e3762623cb9559b6bd1f63b9ba6b95e56b2455a4e4d8731a48926cab2e4bd266ba264d6294bd26502294691bd5abf1ba9091e1cd7e6b90ecf) (br 60 (k 5 12 0x235575045891a649331516e268ca4692a5697e8916e5fa944750d5c95a5596e7b17edd1aecf) (br 24 (k 6 12 0x1ad10475514dd1727b33c3d9128e9b62e4c92f57d2dc75ba8b92f4c9de9133ecbf35c5ca3cddc68dd33c7ba28b92f470d169661) (k 8 15 0x4d539172569925eda419512678f66ed745f95a254a5bc91e6ee345f9926e99e3dd145b8735f9af150d142d7e649455c97b4b041448bf15ac96e8893d99e22464b74449eccfd28cf16256de464b771a33e8a2dcbf8a9246b97e17258904ad448bd6e89b3d99e33cc92f4bf2b45697a649ba678f75d308bf26d7915add23f1a34489264b18a8042c4ad2e5126e8b73d99e294992b486a8aaeae4c911a6492ab70bf5295a6bb3c5c8b95faf4c20d22a139ba2b4b72c46544899224f6678ad21a56abaa2ae4cf32464adcbd30864105122b4ab2f4d1224e16e8f6678992b456a3abca16b92dccf0dd5faf4c921cc225)))))
(br 48 (k 5 9 0x7b1ae6e9a24786b5fb6c4693e23cd685a0c435725f91a529c26897aab) (br 36 (k 5 9 0x49ae4832544a93f48d075ca6c67b74588fa5e9024392ad12d6bfa0e408d6bf0d64bc9544d36ad) (br 30 (k 5 8 0x33c68c5456d047b19e64972264872ac8d5e8c9a086d90e3595abd324f66d) (k 7 15 0x14a7b1636d23ab2a9b4111a2f8a2264f6679ba3747bb4a435d15a2b6da528ada0d145894b150bd23c35afdb61ad0b4183aac495264ad26e85a4283ae5362e4cf2fcdd559b44a94a3e89a6e95a2c4a58a84c95abf132bd0ad4d9564790e4a932b9324cf3686417a5f9b536358c626ce62e4bd3d88f374d11729b2ba35afdb62e4d137556250f623cbf6d8b12f4ad3243c97a4092a68ae5362e48d2955631)))))
(br 138
(br 87 (br 54 (br 100 (k 1 1 0xbf) (k 5 15 0x5319d111c2a321c9368ac48126449a948d2b44cafc3e906569aecf)) (br 48 (k 4 8 0xad2f4226db28cab5f95a9917ea1) (k 7 15 0x1f499518e73b1ac7b24c6895a2657a9b1623e91a529922fd134cb6c114592057e5b88335d9e1265b9366e9c286ac4c92b5a27909f6797e4e50d689924094a385325684d9f4751a4ad384812657a1910635ad639913a58f62f5362948d6d956250bd4d85fac4b73248d2f5b6558c44995624c99324ad295a2132d12c89924c9b4084cafca5234b711ac96d881264ad2357a3d))) (k 6 10 0x26c1ed6ed73846797e648d12fd6e791369b8bf344cf2ddae8e9c33f21a4786897abf324ad4d90e7085fa948d285af51))
(br 60 (br 162 (k 5 9 0xbf2e4b71624695a3d94a6e8932168367abc2dcf6ab89f21) (br 168 (k 5 7 0x21a9aae44ed2751afcb710d529565b9721a27b6655f21) (k 7 15 0x35c50aacad33c296eabf14a3dadc434ddbc8b9374ad33d0e85e645596e5c8ddcc8f721132117a6a4ab13748117cad688f65b8ad9ed235c89320d9e3450d4946791a52932649a27b24baf23a6e91ab28d19ea1a92e6642af))) (k 7 10 0x52a26bf2acbd15152ae4324b92c4aa6d113ab8f65e8d744f32671722e4c93688f374d126cf61b436c8d0733c588e28cb757a1726b1337520545cc8b11b655af47b19e6e902a2e649220c9320e6e9a39908c9b0d14daf44d9ecaaaf))))
(br 60
(br 81
(br 138
(k 7 14 0xaf15a4c8992863214aad2866a294a122536bf08964af64c8890af9d942bf9a92f4fcbf2253626632b3136b10a117e991ae7b2ae32318bf1f4d723d1acf1624485791e4092643936b12ccbf136998cb4450902469322cd4a579562764dac481224ab2bda2e11374fd2f51d3626cb3589022054226c815291ab7)
(br 144 (k 7 13 0x2351d33c468faa53745791a4a92742d925590b5c89b5b99f83052ced4b26d7e2fc9b648599aed158885936b329572216b3294935b82c9066ba94b167d5c5c94a35cbf679ba650d15787ea78994f8de4d8a1234952ad9e7b) (br 162 (k 7 13 0x6796e391725b9ecae95aa6d041744c9f48d2b5662dd4a1f483344a123cd72fd9e2fdbb991415994a0d757c65294bd9e6e8cf3deac252ad346da504fa1ecb9296fa3467a3469a465bb75192a097e2bc5796e6f27c8f2fd660dab92dca6aba56ac456984939f86b5043915cb124d4a15eb92dcf62b4d1234d72fc992265fa959e2fccf3252f44dbb09) (br 168 (br 132 (k 6 15 0x6d4c91a449a24a95abf33c8eaca9aa4ac90c39a3758eadab2a4a18d4186ae4b715a344951bac92e4d63a92667e9452992688892fd5a5b97255282a1a729ba6a8b98392892e0d415664f5d) (k 5 10 0x14247b3c8929434566ad2ac4353268912508892855abf27a86ae45291ab7)) (br 174 (k 7 13 0xaf234ad29e449a2469325795656b3c56afc4491ab70b39a89b9e89b86ae42fcb93688f27cbf5984dae4ad2dc4d91a56a16bf44846932af2dc319c25ba7c6f3d88995ead344d72fc9967856d253944dbb09) (br 180 (k 7 15 0x10d1b49e9251290d30cfc67943386821ceaca6a1a4f50db6a83870ad86a83750649b69acaafac2b7a0aa68d357d6174a504649a256d36ea32529476da6eaca50d3f4dc5b9c3295251d0b794a9327869570e56d1ed3f1726d6f4b68723de964b09) (br 186 (k 7 12 0x9b3850b0cf24cd4a0a52a1a6e33cbf2de6b5711d2b726be96e3aaca2da3de4d7d1d4b7869bb272822de9a6ea6b331425f887b3ca12fd5abe9412fc52adc5bb469a6e8816143db467a5b4dd194cf1ee1b39) (k 8 15 0xdd2b4164633459e2957e2948d5b9723d11a568a1264a533e1a6e8b9704d10ba46a050d9e9355250da6881434b695a9ea1a6ee648586e5350d3755fab10d376da42e764969eac9c33fea9545350d375624491a568ad29499678ad5f96d1a37d4357233cbf2e67e6d29a9a96d9296dc096d60c395070e2fcb72c4b9ab8c919ead2dcb12e67e4d5855248134666434dd9c8578deb123495112689ba41a9e479aecf065375325692a68912bf26ac90899a892a8e9cdb5b1676caa09395061a8eae4da1a25f8ea64d34dd29aacc75350af5892a5f97325de870d2d8723a928929970f7b26e8ba5fc324b2724a9acfc9accc26b339f935c38d14d50dbdeac2726b2c4cf8687b5b51a43525568c96e8974b09))))))))
(br 138 (k 7 14 0x6496e67ab48d294b115d2b57e708b124d6e2b5a2256b32ad9e371324694a344521fae656804649a25b92b2ad9e499621315a588b121c8f265a2649b49a9078c8b12b5a2708ab5bccc285364684cb46329a87d2851d204c92948d5bc84a0926469328b96e649a30f) (br 132 (br 144 (k 5 9 0x374598ca859566d937af1074da165be0c235724c94a7b) (br 153 (k 5 8 0x1ac832ac4695c5c85240a4c6e91a4095a204d14d44a2b4ddba9842fd95a694ab1) (br 162 (k 5 9 0x6b24d0b2ac6e95a44f5e7b24aa3a5e8ba2694e0c9a94d8ca3a94d0424c4d1f572568cf23d636d) (k 7 15 0x254ad2c45c94a6497e4999e5884d8c68591ab9134572c4931065594a46926cfbd8c92e48d24cb133c5c9264699f4b25f270b12b6da1c88d24ca53da8369e197f33c8d28294ae4689733924b270c9a6adab29ba8696d92da7622e48d11b5d17246ce486a3a8c88d92da73e6d)))) (br 162 (k 7 12 0x46a94dd13e438fa468734192655b3c2ccdb4c9064d9264084d9064391eb356b443691a1b48d1f4615988d24c613459eb914ab712a41c7b1a28eb3c5fd349a528812e4c92c4a519267d34da324b9468a541cfa324cf254a1345bb21) (br 144 (k 7 15 0xdd23468932588b1a68d1204c98e94a3461a3e8b933ca5468d16e88d1a30d1a2dd19252c774a5532a5c8c92e63ab2a6a528649624da68b3294fa254a16e858b461b751724d52a33e1a9e8c92e51a2c495285ba2e4656bcb13ed7408d4ccad7e24e67a64499064da55a22948d648b133d726d) (k 6 10 0xd12c42657e26c8719e992b5a21629b21c8f235723447091ab9cf9b44c95a24c832ad7e2473d5c96f330aa8ca167091a5051720c932ad9e2956e1191d566992ada30f))))))
(br 132
(br 81
(br 48
(br 91 (k 4 7 0xbf08d475129523ab93244697ebd) (br 92 (k 5 8 0x1232244aacc2b4bd9a9541b6464d5123da866315b0b11ebf8b357a7e5f8bf2bd5b19) (k 8 15 0x23c6f16c164ae14c6b36a668d68912b309da268327c89a3c464dd4191ad114a8959ab446452a2566992ac951ba434dd40885e1d39344693749ac3485d354a1066935c46a3293a16baa95122967db5caf2953210b52a0455232469a55abf12a2bd022a8fa2cd0e1a28a8da8d21c95144d213eb314b1067b42d5a298d6af708b32fd32bd16120519345663b8359062c89a3284e8a90b6ea357e10eb3117468ee4cafd4a216830858a6af27d666ea34552955ac9)))
(br 42
(br 103 (br 107 (k 2 2 0x2c4bf) (br 95 (k 3 4 0x9911a44b444091273) (k 6 15 0x93a1628881486329923ad111949c7d42c874c8a6349a2bd0d13848959a3c5e912dd046a24d159ab4448ca568d644d1eb11bb4f))) (k 7 12 0x24285ae4c9374bd0b9132b19f88dbf94715a68cce5e3253e465121bc7727cd6b313f23d724c91a64966d71622249e3793e49adc294d23b91e5e95a5c9324351d3754d45c9190252a648bb44b914aad448ad224812e4a526526bf))
(br 24
(k 7 12 0xe12e4b13446f204499622e4b12b512679bb8d0ea589263d8ad2fd126e8b153cbf35d9f5d0bf448c91134d55566224f66e99f751ba6795a709a25c96345162126b168912528af4692a19e81164d12c57a294932b4952257e2b4a52c5922b47d1dc951ecb32c4aaa3232a25726d)
(br 18
(br 36 (k 5 10 0x2b4254ad649024c8995c9d42b5721cd7e5ba2444932b10d641a9e5f9aecf) (br 103 (k 4 9 0x43912b32b446a6a85a0d4f15a449568f2fcd7) (br 88 (k 3 5 0x8c8a244b44c9) (br 68 (k 4 7 0x93a6a8ca164dae446932bf) (k 6 15 0x1ec95234bd2b441384c909da2f234bcb35c91a5295a649f68119270964398ee46a645692a2c9c24c91a3499275)))))
(br 12
(br 54 (br 112 (k 4 10 0x89568a2a0accab2c495264bd) (br 77 (k 4 8 0x162af35c8723c6f10258af44a97abf) (br 49 (k 4 11 0x409562049f2ad123aae499324cf2f4b1) (br 133 (k 4 8 0x2659e44acc531ac44a3c49912bf) (br 154 (k 4 9 0x1ac4d15c591a4c924c56ac489) (br 161 (k 3 4 0x29ebfa7f19) (k 6 15 0x224c92c41ec93255a220c652acfa2c4de17a56a7e67a0c8723c952248e1aca797f3b3ecab36c1e2c45c9f487254890e8bf24ccf15c64688de4488933c8f51))))))) (k 6 14 0xc92f4b1112ad0ab2dcb12b5122acb71bcaf2f4f655566224bd6e99f751025685895a8912a5e9ecb337458b3eeba50d62f4f62b962498bf2b465449216e99f5d099679bb451125693315))
(br 6
(br 54 (k 6 13 0x119419023292644ac48f13244844acd5a6ea9e479aecf19e3a8ad27c75205624caf420459358688e469529265692a26d321cd12bf09f91e57acca2cdd218c8af2fe162fd36b917e5688d3a962c9) (k 7 15 0xb324c4092a499ec3447da68ba86a3a56a24dd17acf17e5c8bf2dcb92b5124999e58e341f4dd4a97a5686ea545c96e679267d0fa65234adc6e94288bf358ae5892613639a54b12b4b9448bf6788944d216ed742c59e6ed145e9ae5597e449a25696e6496315))
(br 0 (k 7 15 0x991725b95a5fa244c8d22e97a572c493162cf0de4f97e2fd9e24ccfa8d7417256a24694a8bd3a8cf3e85fe1c8ba4b3f19e5f81c67d46bba5095344b92b512679638d19258c544c97a70857a5e8327c5995e55a1c995897e13e9f87547a5e56ae44a91a4cafd121322991ab3194892b4589128353c8f2fcd7678bf2c5266d) (br 54 (br 103 (k 6 15 0x1ace1469194c88d44acc234474d50b384b15991244d0b1955a6ea0c56d3c5995a449568f08104f689a54a569124cafc5897ed7) (br 73 (k 4 8 0xad31a5255932bf384b1) (k 7 15 0x264148a64cae414d02708b23491abd0812348f27d7a0e681102a52b57e09b5f95e3b8f6a52c93205157890a16812657f23136a51194facd7229499254630735f9328d649ac20d5e4fa5e3b8992b4775f91e204ad264c9384bd3a9345782ca34c92e4991dd7e2e51e102bd3a95c5681c9f4995c843c64656888318c8764ac44645598d0b26d722e4ad2657e89))) (br 138 (k 4 12 0x11959b3cd7344ab102ad224bf2dcc916eb1) (br 162 (k 4 6 0x2cc7524cb117e4c9a258b3cdd) (k 7 15 0xb315cb109c93172688b15369e5690d2b57e890ab2f69e578de7b15a44b7458b3c589262fd12679ba1baaf1bc572c4932249f126bf16641a9e6b97ecf038a6c8d354752549c6897321a8d742c566204953d91d1f4ad448ad225ba2c59e1665f9ac572c4930ad5fa24689ae5fb3c9ca2690b74374ea4999e44d46bba5095598f62dd12174ae589262659e2c49329e5fa246bb3c44b76bb8d)))))))))))
(br 48
(br 144 (k 5 8 0x1992f441b3cb717e216b34c9aec93745b92a6497ad10b333e165ba32b9) (br 54 (br 92 (k 3 4 0x15b1942c4195663) (k 5 15 0x9321c3d90e4193ec91d4811f45fab42347d6490256a94e114acf0713854ad12f495)) (k 7 14 0x1ba6b97e6d89f41b24e133cb712ad10faae86b1ed5ab90952e68e14ae62fc9556804598f6239194769e919c24d6724744a94b35ba8bf2dcb9a28e12de2a0973b1ac59c2c2ce26439ec5cb6c5caac4a12a6dd1c558fc096264aa165fab403330b93752a4c8b92f495266ea254ad2648d128952b4992347a42c8d386ba12a35a64b912685ab68a49)))
(br 30
(k 6 12 0x8d102389a2952c46e86b36cab278ddc18cfa08f74507b498d658ccc5c97a648b921cab1f495294c9358c9235265a5192f541324b9588932c4a52359e6d)
(br 24
(k 5 14 0x19270a34952e4ad2c415a9b408fa5590e4792a385263a87d2047521d622ad9e6d0f66d9564f)
(br 18
(br 103 (k 4 7 0xf643a4640a6456a94ab) (br 88 (k 3 5 0x52d0cd74348f) (br 43 (k 4 5 0x2543d9569912a36a34a5) (k 6 15 0x1d487688e240a54992b4a2a341ac452cd1e4393e6495a324bf21d324a94a2e4993251a6d09f369921b4754c89b5686d21cdb2b51a5290c4d8f6479064d))))
(br 12
(k 6 13 0x99204b1254bd3745895b6912a589333312a5e9ba254b1b4d74264950bf20e4659ae4c93583aa0c9a2e4c9294bd2b9195f541325622c4c94989f264ab24d9e6d)
(br 54 (br 103 (k 4 6 0x9920ca50828d14a46a4cab) (br 73 (k 4 5 0x102bf2c442ed293b248d) (br 88 (k 3 6 0x26cab254a526487) (br 43 (k 4 8 0x204872acc915699254a51928d) (br 38 (k 4 7 0xfa4a97e9b1367b1924fd72db0d64a86a83) (br 33 (k 4 8 0x4393e81324ad0bf324b935a64a50db5c9928d) (k 6 15 0xb92b4693844393e81264c909b21d022c8e24f94a4c9924a814a6d726b06b5c8d2708e2689921b0ab144599ad72528995e97e6490d2f4c9468e45692a4688f2b495294bf359922f))))))) (k 6 14 0x17e5c9accf2c456962344dd2c52a4c8932c49999dd49092a6da16ad89935840a548d6345e23486234992b84ada5262b499679635d07d5c91a568511ecea18c81344ad6796345))))))))
(br 54
(br 87 (k 8 15 0x232ad232a52344d964e10689ba4d97f698cac46791a2cc8f2fcc29913e498ea409624c9172651ac910b26cd28c843afccf4c8fa1a45fc654a24e518c2991a4cf1d57a2fc9b46969068cae9b192329ab743e8ea4f90e94932bd09528ca54193243b3d621a48d294b133d0224e41cfa990558ca16a522e599328d6488311c9b234b591a97c8d07156cf5cc8433d323a8cf408dd2fccf5890d5291a11ab348d72119545665688d5457e992f44097a52852c66daa8b444697ae11065f9ae86ac62b39) (k 6 11 0x2e4a509b234d6858ae3a8a535d9e4999c4c902649565e8755cd448e9362f5c229444a6cd7386a226c58b5d1d3867f15))
(br 138
(br 87 (br 30 (k 6 12 0x1191aee12dcb29c34527670a6a5b8d12de8b390c426547510e151da451d418ca6a7096f331462b926359626dc3c50932559062b4bd264a11b9192dce1b48871c2689acdb878689b7194d4e12dd4661) (br 24 (k 4 8 0x35acc9312658a6c6489327c8f3455a5e94261) (br 18 (k 5 9 0xa117a4c9d4468c92dd425e95a234bd385326117a5691a2ccab4cb3cb1) (br 12 (k 6 8 0x932645897a4cc84509023eda4408a12dcfa4ca8c5897a5b9a2649330f14270992408a128d5a5e93261) (k 8 15 0x51cad1633316e344b799ce44c962679262766dc649b385352de72a3070ce59e465a25b9930f1363885694a91b46322c56e464d170da42654634519b48649acdb87d441433d545361d4bd33d1a1f4bd37559534b59a3238ca6a5bc845b85993e6da3481649192dc715697a19335545192fcb7508b7324bd688ab544a31ba56903194c9c2611b64d868c64b7386d23446896f3329a59c3e720fa6ec648d2dd35908409a3192dd35384c20d))))) (k 7 11 0xfa5ecd4d70b16badc9b16ea516e4cc745094a5b8c25eb841129b2a89b136c92dd4a0aa44accab2ddc22fccf3445f992a52ddaf5125e2c4b7528c9344b12ddae225352de3a2f4b71ddc214a5bb5d1d384c33f))
(br 87 (br 162 (k 5 9 0x1926894b1d0ab5d4f44ae0e3269a7d08bacca56491e5fa3445d924a9a2dd) (br 174 (k 6 10 0x21a32a6486a553d1729e8b441d724a9f44caf46496e33d325e9024a91e5fa3464af29c92a5e9a2dd) (br 186 (k 5 11 0x13e599b647a8495204bd20e5999eb912a52b448ea7a8697a99) (br 18 (k 5 8 0x46902b318c6b1727b20c1a34d26a1a5e881564a5469bb8d) (k 7 15 0xc92945c9ac8d0a45f9728108720c8f508a1434ea126c923cd73e8e22ccd72854a17ea51f50235c8f11abf4c97a295a2434bd5c954d6af2479ba00843acc631ac598c63d80483132930823a91e6ea8cabbd))))) (k 5 9 0x2654abf2cd1d166abc4c5bb5c4394a6b9722546375099324ab2dd4a2ddae25eb32957351)))))))))))
  · exact (br 134
(br 136
(br 72 (k 4 7 0x28a969322547d4b48d54b0cd7) (br 78 (k 5 9 0x75254851665b9766198f2d18ea91924b53d68986aca4e4fe5f45093d55355158751) (br 150 (k 6 10 0x152aab24bb2e4d11765b9922a5a216ed163a9431d4a851325c992519161952e1d465549762ed0aad) (br 174 (k 0 0 0x0) (br 168 (k 4 7 0xa56796e5d8951948d6198ea9) (br 84 (k 6 15 0x65442d546495e6b96e6198e951a2a504297399166af1676397a161532ecb97db2a68cbe7e9e861cc66e14a42cbe6a4bd3f215358ea4f452925cb32136c92acaf2dcc331ed375) (k 2 3 0x16b31cd1)))))))
(br 151
(br 99 (k 6 12 0x3a892b32dc55a565da0c95a3c9b11e212a7c55464ca844eae4295a250a144796e30c99425424d97295109274a951972bd) (br 103 (k 6 13 0x1665388b478f650aa4b492e952142ce12958c319c7f2bc8f12ab35490a4b956ad0ad2149553906b992d89a8615a4a9ed3b22d66a3096bed2b5697259946bb) (br 104 (k 6 9 0x8aa3ca52644a50a48945214a521e12ad0995290a246871755aa915e163455d52d4c90a2155a9d1695294d4b612ba89d2954da289694abd14ab7428b13245516e4ca947d21453d09b488164af62aa3) (k 8 15 0x974aa8c7d2744dabc22e1229d524d8a74b84dabd3a212a751ab4249093eca7112a511253a55464b8a557851cea9a92aa956acc5992a22a4ea842449d50a554614648a8a45967094b459a755a2549d095b4a8aad15aa354b0c30d524b92230cfb23c9b2cd3a5784d4ba209694aaa55a4294ab718642ae4508fa2a4a14c9363ed665c884a654a26ca55b95a42aec28caf84a5a29cb93093a54832aa55a14e455425ca8c96ab586bd))))
(br 161 (k 7 13 0x2bcb11725690a4b51352a8c51adc5997227ea904354a9c97568a32953a2d287d2c1d53a52a8d5e13aa32bd6ec90a5519524e89114709275a2bd146bb28284a9e5c8a5515a2294954cb1c28e8a23a52a1ea949d2ba8aba29423cb351a7a194a52162658ab65acf) (br 91 (br 176 (k 5 11 0x9d9f6a92bc2752d5195ec92ecbd152598fac331cd11a25e95e5d962ad) (br 181 (k 5 12 0xa51ec52a2c91344ad2f44a97a51b2421e951f552c324693a5a959869d1ae64aec95a26c7) (k 8 15 0x6898e8519268a645494a5e89544d9257489acf09638af2baa2a74a8a8a651f586295134752968d342a4bd4a962ad135596a24ae2a456d245485344ad4c6baa285e93b3d14c9b324bb3445da56c7abe742bcc74a9154c52721f8359d46344c32b56255ca331e27932a2216d2ae92b8a8a9575092f49d324bb34484b1eaf8915e518bca12a9295ae5d97a28d13649a230d093458e28c52b5cbd2ecd121268b1eaf7f1525c88aa8a9695284a8d92579765e95d4258e4547d619a20c34a976a92bd5b75))) (br 100 (k 4 7 0x1a46d26a89a3b095754515e4ae8a9d) (k 5 15 0x1525193a28dd5654aa6aa2b0c852c454af4bb145549234f52944e12cf))))))
(br 138
(br 136
(br 78 (k 7 13 0x52a8ca908950a723493223c4aa6ca75195529cb326552c317d6257955672ac932b50a329c9b50966b714e4daec4188328d1e4a9362a49959b1c96a8a1ad4e29d07aa8a74d85d96e6194e45d444910e4aaa542c9) (br 90 (br 100 (k 3 6 0xd73465b37194c7) (k 6 15 0x3453d2dcbb30cd71a25098645a8c45a54508b4cb475475a25d9866ba7a790ab5859e5d9ae68a3b7927a3465a46976679af391665d936539396bd64c70b36796e5d98e99)) (k 6 15 0x8ea7aaf2ccd72dc4cb4450b1c475423c969a6aa4544659b98ec918e68832b2459936c72ecda16e59b44a735e5a2dcc7272d19ea94639a26492d4f54a751865d9f4daaaa35e5a3e8d13252a8514a8d)))
(br 131
(br 107 (k 6 11 0x16b35465310b52dcc99a94f2be668e9175053f4f519476de4cd3d4fd1945d3b477169d282aca9aa38b59aa324f63b6116a4a93d5656e1414eabaa6ccd1d689395658745) (br 103 (k 6 13 0xd132408d51a968a235222a6c255accb7b229783e9e4b323c95344a1cc89daccd12870e265395849edbd53b193d4bd394d4a134612b50a7254d11a265a28272b52a56745344e6284952148d2d556af) (br 100 (k 6 11 0x1868d5744fd46bd214af2bab50a3264d610f6197a53a8c2a69aaf2154229da29d0a35e96e6196b53) (k 8 15 0x23c8113c479b447a2c954e91aa1024a1ea14e91aa904ad34754e49923542af09994e1fcbd3a46abe5791eb30935bd1e579934ee5e4f4bcad24f672549749950ad45b8655494e5884796655a8c51ac53a4744a8914bca35987120c8f58a755e42823d4657acca72acb7528a2ce49cb1aa09f458672a2af2a089cdf5413ca742f361a2a831d5756ad109d5d50929caf5188b4fd194251d26e224952c46155abc97058a8e32849129d6889ba844bd2b4de72d15a89d44ca329d52bd))))
(br 151
(br 104
(br 76 (k 5 10 0x1f53d11e28d4b599925898e87a744ea1453a3a3ea7a95) (br 91 (k 5 10 0xab09a3e90a9696a5ecdc3ecac2f4b53ec4c5397ab3) (br 66 (k 4 5 0xcf29c952d44251332546bd) (k 8 15 0x2f4b5156478c73e8a93253a5ed3416a7d4787943ca94e9535ece444ca72cd46156a33257a28d3b5a8d42c5465488ea8d6a64834992a35e9245188f5a88f529372bd7a5318e1565296259a75463a8fa28d2a26c4e91e55a6ea35a81c8b284992a35e9744e8b3297375192a0ab51cdd2b5e99c2bd091e56a4a92e4e98e2ad371379dacea5254bd17aa72750f519c42f4b525457b0840ace8a4ed4b9b956638a5254108deb52f51e7b))))
(br 83 (k 6 11 0x9d2dc8f2c44dcaf2748f51af429a4acdc7351429e5d1253644a7546274954cb24ab08d4b51d4ad6a0af1ed6a8123d464c94acf) (br 103 (k 5 9 0x8f44c409563e91a22695ad48d2c51e4f5734ad4ab316144d66a3) (br 100 (k 5 9 0x4e94a4697b3744d2b264a68954b4812f66e6396eb3) (br 94 (br 66 (k 0 0 0x0) (k 5 15 0xc39ba6c26ec34dad69d91655a3d6744c711ed2b2ccb7)) (k 6 12 0x12a59a849c93227417a3d66b52a44793651e6ea30952d49d4cd662749520ca52cd1e4cc8f3d90a13aa12c4a551b1c4ad336192b30d66b7166bb))))))
(br 91
(br 156 (k 5 9 0x9ed15614dc9eb44a2a6e9eaec6baf44d966c711e4d94e599a2c3) (br 176 (k 4 9 0x22cbb5496ad72ccbd31c4752b4a96ad1) (br 181 (k 4 6 0x2268323c5d986a71464e97ab314d4ea8ad7) (br 186 (k 4 6 0x2cca714e59b0c8eb4426cbb9b91e56eded7) (br 191 (k 5 8 0xb326e4dd45a6b5c5192e5e95e5ab4423cb34e8ea3e96ac30abab713a3a3ac7) (k 7 15 0xc904d5199b9755b9ea5647626b3e744e8e25e924515ae6898e8513a5aa644a9664f51927f8b1536f124651cc8f515ae4acb363847a54651467d2155d25cbd6896f43caf61d3423da22949d2f56629a9d29a89cddaf89))))))
(br 81 (br 94 (k 4 11 0xa71429b1095393659a26b0aa652e6e55b44c7) (br 82 (k 4 9 0x8993618e9babd3f59b44bb166cf26ed7) (br 70 (k 3 4 0x6bad4b3166cf) (k 6 15 0xd0d4d4534236a3ca12ac99b4496a6ed72ecc30c32c428ec7afe9bdf54d5791eb36883694247b0caf06d688ee4fac4b36ba6a27ed75d91323c9b2cd8e9d)))) (k 5 13 0x294a991cf54d2ec7d2148d1134ae7aa68fa4291acf29c61a74638c74e89d21cb15790ad1))))))
(br 142
(br 86
(br 100 (k 7 14 0xa912d549094b5a2aead42270752d2f213435856a9a92a81286aba5e126b340d146186f1fc9191283a9d464f89527d524296e3ec8511497cd415461358be4dad55e9d084ad652a88a9a28b74e8a29ac40aa21b68a875799451a5a136af12acf30d6ab9) (br 104 (br 90 (br 92 (k 4 6 0x27a612a5992534514689a5f2d) (k 7 15 0x27aa2aba5255d969841ca445855db282459f91585a14bd3f969432dc47ac7454b6924fcb741d49d490715697b3f322eb6552581c4924a196e4bd6d48d298394552c9548c24146cf24ca72dd1e22ccaa9)) (k 5 9 0x12f2555d232bec2425e65488ab2d0b9a889529b41a2a5aa912f107a2b0c955795659a744252aa3)) (br 94 (k 3 4 0x2a49153495) (k 7 15 0x27a4aa0c7b28c54922b32ac51535254a3488a2c1d7d4a56153494956a384843d15352548489244a8d3a0fa50a752926aa2a0552c32629184be134512a97d8c4ca6b5d838a7adf07abac22a56988824a5f2925aa4a1228f0e4b6da8f212ab67ad483a469889544d5257adc2bc4aa7e935a91127e93548a292f96aa49d25a4ead586b9222a2a9a4a4ab0fb4ae6a91cbca32cd9ebb))))
(br 94
(k 7 14 0xd113a5a8c70d1918c959cbec2a30b53245ac8d934fd132b69fd0d46490b5274c351922b49c451d34851464a942599722129fa46b56898e6badc1735d324d151ad24292217594b44c32c242d7494957691663293ac95a8b910a89b5d5307)
(br 74
(br 90 (br 91 (k 5 9 0x284274f62f936d7252a293ac927e83a46d131c97) (br 136 (k 6 15 0x2622869fd7535bc93d5e499dc9e4610311b461c4ac2a9244326b3afab9626ba575924c9522e4992a662a4e64648c94ee044fd924bd334ff32a4d1455902a49ae63863d159369) (k 6 14 0x34447956cf0c931cd1ba909c488b17d3bb08c938cbc6b98e8510997a6428aae8ba4c9ac9316184a74b96194e5f4949cc6523cab156b967826eea42ca4b9275922ac8b2125d1c5a307))) (k 6 8 0xc302ec4586a920e28d86b9097a8ca944586d116e429070f644adc61ae546c912b44c9b5ba5e34622c7))
(br 70 (k 7 12 0x6484c992a3445a25520f851525d99475214678c919e9fb4468976679872f5190a11e5ccbd3228a479ae5cb3c9b28aae8fa4d972c3212c91559da5e94aba06aaad8529a2b460e23ca72e4bb172d1226d74f622b5) (br 66 (k 5 10 0x5aae47d20c89284146b95a9765ba262e54da5b5c839325189f0d4b947929509aecf16ac7) (br 62 (k 7 15 0x344a11d4a91945c9926395335424689769888f2ad9e33cb9344c719ea39782e4f6298d44d956618abce9246888f1ccab67986a312935ca12acb967894dd5a2619925d21223c571ccab67986649c60e5a52f0c94ec4c791ae539a2a35b814531cc868e649235ca33cae436a62c0931d4aa5691569f93b4932622b5) (br 58 (k 7 11 0xa91115c942c7186d70af83a22d111e889695760e28d6e575071c483cbc978f289adda25b46d34451d144b48f5762224e0e4cae59e0b94797449252710a126cb997a64265426b972a31426badd8611f11136992dd8eb5) (br 54 (k 7 15 0x3268b111864bda264c1c2aa8c6791353c5d4354f545689766499f4312fa79a29eb3a4dd5d4619e64cbd3214213aa1479366b89d5cb0c55a8a50972cf28a32b3ad1172c98387b60d2b26aa4a8a651a94c572c0b12a4cf622b5) (br 50 (k 6 12 0xb919263c448f0c7978f296a26b717268993070f238992a4952c0a5a4c5114789b35d32204ab142b91ae61a3c9919e4449368d160e1a32f4b483c4d6eb5) (br 90 (k 8 15 0x30c4bb44a3b3c9d18642431a189203a351a25d3c8591e44930868976619ae810f4e22055250864d0cb34ea8c48d314fccf31c8f2849b97a64a2aea2be67d165e898cf13a8f26ca735c4eb24a293ba5aea97b46aa52d2f44f9a14e812ac5a4f257ae440a3ca928461a445591e4d9ae5c99299ce8b94a45d5a2811ae68a3c688b224aa45c9029d1024e9c491b684e91e4d9ae5cb0c5487a4cb3e7b0714228d136b8a71c49b6498e24c8f26c972a49168adc5598e1e4995c85ca04d1524ae8bc9e4495cb1264a93b51a8b4d24c92a4b9aa8d4932b9625456067b11) (k 7 15 0x18e64c448f2dc5ca9668c1c8c8b730c8f31cb31c452e0e624c797a22d129aa1aa89a31cd19e850cbd07c281a8b331da25091354d55854f6ea550b326d11619751c54208ac35c8b926ca15d592226b71c5af35)))))))))))
(br 94
(br 150 (k 7 14 0x26cb90b59c884992b5ba889dd54a29d23429135050b48ec2d131cc353448d4e598652952343d1321e89a15a20b3a8d7259c8d374a51343d8663cbc1534d2cd399a8a93a93515242a04b9648578fe53a941726b0bc431847f57a15a2ad22610a5296a538fed151a7a6b98eb7) (br 166 (k 6 12 0x18ea512931cd15a64689a335511984a54252a32ee12a8952212a8a724da8cad2eca9618a92edae28d8f35) (br 170 (k 5 11 0x8391352dae63ce497a73511274652930e72639139796e1ae2cad60e35c83b0d533d) (k 8 15 0x2dc9528cb39174fd1348e5ea196eb554416b3950d755449551a7428c83aa4ea14232ce4a94e92a1294dc9d83a84b35ab0c5a42be528cc260e4a4b79cb5c2dd4251b1c5192a598b7214408caad84aa22a284a7259a632f2b425ea32bcb39c9092a56b076184e56a5492984c1dae4e42556e51a858f3513d50e6a16a8498ea3146539666bcd67205ccd53a84a8d65254852264a8b2a5894b5e7ab4ad4c93460e324852ed5b5d))))
(br 90
(br 158
(br 154 (k 6 15 0x143089b3e2256a4683ca4b72ec5691161976b91632bd9f490cf4a60e5d96ea1c244a4a1888a1a8cb75497284b5c88b1c568ad22256b3cc794ab35d) (k 7 14 0x16f292532f18f4329e294c714acf9792f9cc4c7d96d4c6ce93a7e53cb92eccf31e5f2315b0b15a5c9664e4ad2642b49ec393247a72c6ac2b9678b92a45ca9dae12f4dc353d8e2b326d8e2c3675f459cb79baa6bece445a5e5ba26a2ca5a311))
(br 162
(br 150 (br 132 (k 0 0 0x0) (br 133 (k 3 4 0x19ea34acad) (br 136 (k 6 15 0xc333c1ed5b2aca3125726655256c8b64ad250d0f51d33948fb2ac8b09aa33cd9c3693a0755551dd433cc7a1943b3933b08cfa7a6f2f19e6895564943556534b) (k 3 6 0xcf2dca55391f2f)))) (k 6 11 0x45c6bc1d2b4a4ada0e599ae639929d094c4507a5ab35d1398b9729382e55eb1b3e96167395e4a92e65e33d2f50e125b97625ea5c5d2b4a5272dd1142592ad))
(br 150
(br 151 (k 7 13 0xa7a9c9b4dc40a6eb32869b93753e2253e4e156b389a1e3ed4f91b4489a4687ae49b966bb0b9a7a862ae26264ad7d851c4d272c31148d66cf2462b48f58d9e2c24da76aac4c9949d2344566c30d126d66c7) (br 136 (br 137 (k 5 10 0x344d7af8d193d0ca9ce4a9ac33712b57561b3a6e98d2cb0937550b9344a767ab74f) (br 165 (k 6 10 0xb92b4b329e14e51d955a5985c9576523d3995b3c4d96656b2432b3a56d6353d8b68453f5377b2939aab4455566c7) (k 7 15 0x13753cfb2ecc333c2ccab68932166b95bd2923d9e22d926198e62c4c76b33265464a45189294da5392d2c2d8498ab69ba86a3e54af933552e836902b95a4aaca53926436b1699932a3359334e53756c6bcfd530f6a33cd9c3d933b591e14eb90b33eb0aaab44bb10f5c9aec32aac933d4775))) (br 91 (k 4 5 0x43d0950c91d9c52a6313) (br 86 (k 6 11 0x59d4b087b3cb39aa7649e529bc4c9b923b3a962cd3b52626d12ec51a12252a98aba0a76cf898a0b3d3142d09a597624ea32529b9724ec4ca0a1695d2d9343) (br 81 (k 6 15 0x4db24bb53c93a1e89b4423da2cf089dd5231559495652afa9babd49689766185991ed12ad9f392a65d99e618d149d0942e876b252166cf8994333e1e59e4761) (k 3 3 0x52cb128313))))))
(br 86 (k 7 13 0x17533249273492eaa942591212952724c4cfaeac288a871319e84af254a732f2264aadc89a5e5589d58d3161ae49799ebb102949794c4b32269b9f6989672f252b0a6e89a1287d0cb7ba94352c954c6bac9) (k 8 15 0x19e9891f7512a58a965c9ae64c1c3c962b70f64d8a16791634236917756ba8c6796e6498f09087a128f9785597261a8e7214b4e5093e939479ae5cb3c5cb0cc98393f4256f6d0795092a41ca318d725985bce54304e5877594c1c9ca0eb96ba12444b763851dd5929d22242ac2a196e5d98e296bac445d56161c1e522c975094b3cc7a5c4561215431ae1ec9d35e0ea190b13186a35c8a5c4561214baa8cb76485d56389b3cb72ec3daea5b4dac331cb19c9434e6b35d)))))
(k 7 13 0x1614a49167acca72ac4f52f28d291f641a7a979959eaf0ca5295620c932a4ab67ae4b712fa28ea9a843aca752264bd673516684d155229a918f633b1353d9f350de2891a7551b0c978855c9432150228c52d2f5796f431f53a26a42a04ba8822ea7552c926a26488a32fb27b2b2cd9ebb))))))
  · exact (br 90
(br 138
(br 91 (k 6 11 0x8942489cb47d9ae204faae83d436e2b128a488a952d049d91224899ce6265957184af4579ae84a8ac91ae52c44978e64d95f5c4bdb08a9294c9a283b26d2b44cfb5598f1d) (k 7 15 0xa55592e6b97e49c1d392126bc946bc44852b41235e963093264a17aa0a3e7249492a928eac32d1e5395188ea4ac94e55a16244992af5ed1d26ed723b8988a6c26d6210a9b2b5076490728e3b6d20e14aab3124ba3e3a6496d21561625463255a21b411d4ad9c82e94ad49931d35c23cc78ee2622a9))
(br 134
(br 136
(br 162 (k 6 14 0x1432942dccf64c4c5b93f4d94b2f4741e6d3271625f9754f537899ae8ea4ea904fe5e96a4b994d91a2bb99a19524775293ae492a3a93893956b34fccf3cd645ba4f39) (br 142 (k 6 15 0x2b29e97d505615c579656ba575715074a792c2b8b52bc8f227f75aca7a610f29eec46492b48ebb992bb8d0c95667e97a869ee04a9) (k 7 13 0x4e575286af8e24e5554f5258591a5494b4f27e9293f4b646d70ea948ad1c48daf9755496956ca55b9950b7cacbe87132d21d4452e6eab88cace6bab088f28cb7acaae55eaa306abe55d16a4e291aabd64b9949592964b27)))
(br 86 (k 6 12 0x17d654849721c443aa4b9dc90a75071409145125e4a5615c67ac0a4aa2abb1d23a8d085ae5028ed0496aba8ea824752d54e8a6152d475450fb4197927475459296ec9) (br 91 (k 6 11 0x5f9d48d2f4c95044d94635d62288bf5b1ae3d8a22fcfc89a4251962bba7e972d29685197f254761254941282af9ca949fa5e476af23) (br 81 (k 7 14 0x1365494f9396967545a192150712424551cc7d35ed67114aa0a52469095e9412f6d6850818eafa589095edd489a3a47536578cf56ca0da53fa1d84a292950552bda4e33d3fa1d5c52a8a2345121cb12f4a51dd2d4d85ea536956d3f33e8647616324bd42d1d93c942c57d2129fa95412f4a09076e2c57d19ebd24e92a5ebea16a0a955e2f6eb39) (br 156 (k 5 8 0xaf99eb4d64b4ca54113bac9595889b42d431c47ba09092e4d71ee5325) (br 161 (k 5 10 0x4a4978f22f497ab293ca541b499e33cb3ada3d3f) (br 61 (k 4 8 0x11a8f0979ad1e898f29b25a90c2ca9) (k 7 15 0x11a54937610fe4da8254a145899e549242352342c79ac962a093b94849a34b4a5659ab69b941c48b324ebe9b276a0a5b0b162a7a8a97a3b274791d17a8e926589929b49c9224c6311e9b23b0b13b4beb28e9932729c944d8b14847911a2cd362ce4e54cbc1e56645d5d1e71))))))))
(br 142
(br 131
(br 91 (k 5 10 0x53cecbd175426523991e908a7a2a2c4ad5b94a4c4ecaf9792a8996142642ab) (br 84 (k 5 11 0x872349329496a42ab0872acc924cba3a92d46ca4a0ae45291b45166ad) (br 161 (k 6 10 0x23cad0ab0e866c9a76a308f55a4c5194a5e992678bd51c44a128129511559c45687b56d3b5195433cd7b38ad444ea30eb1cbe768d) (br 70 (k 6 15 0xb2aaab8b2b2d664b0a5256a4b6d25288a4b8d15aafd7494d1438adacec8494a43a52da4855d424ba92a222ace256e5c495294ee1290e2421252a3d564b99e6b94e485477b) (k 4 9 0x2221c4ba5691eab11655a4c9735cbf)))))
(br 136 (br 150 (k 5 10 0x6a44fcfe8593623d1a5494b991726393ac913a4fd562cd02648a3902568741f732408e57379) (br 162 (k 5 9 0x12717522f32a9127a49e499a4e5bb2433d3fcc8a95191ed4a4eb927e2b655acccf4fcf359) (br 192 (k 4 7 0x51d434fd3d18eb08c7aeb52892a4aea7ec9) (k 7 15 0xc75844796e46d74b396e46d24c90e4b0a4ac8972b897d4fd91ac9b5bc8ada7f5927f79324b7ba9e4524c92deb649c71678b791a7e49155c4ae2b0992d4aa42a4799e89d1d4811e48d296c9526bbb10cfc4af2a49924f45b913568ca92d74f25d762624c96a57154e9449682b293f9e93f2deb22cc42e56cf2165cc8ebb99030ab35d449926643e912495c93d59561325538d)))) (br 91 (k 5 11 0xd726ca355d2517c4da4a47a5c92a952f0d72fe52b79573f16f4feae9798f23) (br 151 (k 7 12 0x28e2354349f42116a5e594349f7a8f4944b575424ba24867b02bae8c59c2451d1e9b38884ace4b932126381d553751c52767ab431e92928a92b57b9696d2a5270d47190c8ca194eb38b959ca95f98b516573f) (br 86 (k 5 9 0x9b23c64acc499465395610e51a3d6626cb3136ab9f8c92bcb0a5247a4cb311ea32ad9f43) (k 7 15 0x3d97aaf15e558baa52b6970715791eb312d9488d2968a55b3cb3cfcbd8eeb095628cad8aa4d97a46acc97212449095ca94cf48d1e33d234fc94ab299a869fd7448e129f8f3812e97d1e4ab19e91a3cb7909b095781514e213b848a2d0d29baabb5b33d2315d4268685936a2a8cf725))))))
(br 146
(br 147 (br 86 (k 0 0 0x0) (k 7 15 0x55c5f9ae324bd8ba16a0a8c18e8559a9e5fcbc35ccf2fd46459563f0a35e99249162ac99297a82531622cd9233cb3ac93fa0974504c92f546559c425a4267a46a96ca27aa523452a755dac897c25395657a2cccfa0a3c4694a64859a8b696e4f22fd2f5cab31109756d1e5f9aeb7)) (br 107 (k 6 12 0x8d14b0b2dc5783dabd8b919231ac7928891af5112c4da23c854ba7e2b2593254a9b054e468b93f94a36da25d3f33e862956ea31291e546bda22a18854da16b3) (br 132 (br 86 (k 4 6 0x5c9d45d286c91293adc45591e8d) (br 91 (k 5 9 0xa717d072fc162a548e6e5fa0e8f25b5514a4ba7f43) (k 7 15 0x9b2164dacc859264695642d6617e43a94b14d89b25cb356e868f0bd2c61648cab24cb14d992491362fccf85abe25e9faccaf31e865313645a469f98e678a555974588b32ad4a649c42349d4797a28697a46aca3d71136bd529927b0b34d83ba7e2eca5532acb4aeeadcee862bcbf33d4f19f5785a8c9484a716ceaaaab2febf07))) (k 7 15 0x2bd390ab1929b9ddb49c9044593a444c90823faf4b757d6417b594a4225215e9d55e91094a72ac993431629b0b4b7579234521617d4ed64bd4f457a7f694b425aab2bc9dbece4c99d8c94e68aa5088946a515ac94d91a4b4c91023a94a9cd05299d82e3996a686b08b8ea6bf112232913741a28649e40ba9b074551fc7b4454a948b32fd1a64a743693a64abeb2b9))))
(br 162
(br 136 (k 6 14 0x2dc8d26d2735c5046551d4a46a4e56aa42c481b4924390bf52a4fa91432dce66393ac90722a9362e35f4688d26ef654a4eb916e52d33af864d0cb7578b16c43944d366b97250e4f29) (k 6 15 0x5d6caa351c87dc450d5fd88bea8eeb295044ba7e5293f97adc067d0c7149cb34091a5bca6268494fa0ab464a8361169b28b72a421d5a8d9494a2968307))
(br 150 (br 136 (k 7 13 0x57ca5083d953d55686b90ab26ccf2fcb3af9522956e154cab7a7d0ad0e8559fc552a46624ae4b7296871319219eb14bd555d49499254e542248d2a547a93e8a0a6caa204c92b48d5c9395e4b93254b2735221689a4f2927e59cdf2a209534df0252972d7) (br 131 (k 6 14 0x2f4c91133f9525bd05710b1d0d4989a9f2f51c16e3f91a549f44595440a46265c9436bca450d5b52eca50d474fcafcec8b2875b94c242e4d794c845c9ae325523896f23) (br 86 (k 5 10 0x2472701cb3cb389a134342cb72869ca3489a9e9b83e9365047b59c4d2742d09a196ec9) (br 91 (k 6 9 0x2268156d5d11e97282a54fc5894a5e92989afa28d132fd7557e833922644e4e909715054a9fa472f) (br 156 (k 6 14 0xbd4a6262f4a55f6128584092691a8f29655415f497a8ecaa82b5afa91af4a5578caac491a1289b2abde6a92a3) (k 6 15 0x4a45e99294cbc948bd324b92863e9732951a82eca1431d0b6b12784a1e594bd5c44268654ada5c9ae4248b93a1f2914a45a1f4151a177514364e744fe52a09a1283694fc93c8e5f61)))))) (k 5 10 0x4252733d0f48c11252c2521b49094ad0f9fab691adca189396f09576b24bd599492744e72a3)))))))
(br 84
(br 134
(br 86 (k 6 11 0x1e5395a529326ea7508d6791d3093a11679234a33283cb248d21c5cc4488c9d1d3ad144a4ea46a140bb2fa08f29686925f450c4cbe9b094b59315) (k 8 15 0x1b52d0b72645bce6aa88954cca129c9114e4ab451451e4b15b8bf2c5327512fce884a432fc48b4a8aa392e2cea1c253f22d472fa689da82a7a26a2a427665b2f4c8a0d5d1d0ea9913b5a5134262a4268b4d5b82be2aa2adca3264878a32de5a9b8b795d0451ac6724ad2f5552729e899ae5564f3908728cbf2c65e8ed142fd56678b7d95395553222d0f2d88a940a74234962888c4ae62aa8f2f48e8207f412571151e5a16f4d26452ac45cca4b4a8b1146a145291a8ea524bc97d35432c45296389312c94a51d4c8a5234994a50a214c0aaaa6a951d332d4a72a6d16229d))
(br 138 (br 86 (k 5 9 0x5d32489a8a2ccfb64812acc7d3ee3a88b1c444fa4e5f66505d8e8af21c9b176228f) (br 78 (k 6 11 0x28a2ed0452c74544a7a78ba91af6c4a644cb12a097f54c77588615063a0d56735d9307096ac5418387d276a2a94a6c4d333914725d5ec48bf2ccc98e8b1175892658711) (br 66 (k 5 12 0x20eb13251107d2222acb66e1f53da28014654f4256d28e9bcb5451b415d17418b67d4798ea5) (br 62 (k 6 10 0x4b5112c4794641749932858932659ca22b488ea7b5f04db0d4725ccf7ba08b72ac9da233754cc720e88932c319e63a2297968a3d3575264c325c4ca833929aa0c1e32a5) (k 7 15 0x9c93288888d54c261a9452c744752a9e9546b89944463956b33ecd7529343263a48814d35115b431d7d264531d1662cada6b9864dcc72a96d2ae8f2d272a0a0f193254a5d09952a221f66ba9509325112eada14a34992d7264fb268a53ecd723e3a6513258a2227a99624b15043298951c5525d1f2f156328bf2bd4f479af071aea2c454a6d0a51ec994449ca226da68a54e5119e86516e559f69531e3a75))))) (br 82 (k 7 13 0x1c4626a290aea9699238cbc2754597d3429b4f1925d18e4ec8e5e990ba55a5e212ab31d45a694523d32b705fd2c5929b09558611dc8d4e8b8a82d89c4990c54fa2973073322aa8e4b9852f6b2e057152493b1aaad068b11) (br 86 (k 7 15 0x1727d96647dd5a50939d58e5cd943e9f65992b17ccf08ab34fc6da5ea5c1c8e18e751148d3246208e7d994b30c23ab1c8f27eb9b284998651b3d5b5353f41e9f450795f48d0d319324329923153e8b0911a6494e268c24e89d31c8a47529264450828d0a346d944cdd4ca20e95a6e65274b931c8399f43256a1de43519e8891a4ca3c34ad64c91a33e22fb4a84508a91ca54d13ac92350b2d) (k 4 7 0x554955147123caaa8a83a642e48d3268b11)))))
(br 99
(br 134 (br 78 (k 6 14 0x1114bc88a3a5052d52b4a226ad2959229546444a3cb8c9c4a6c47923889476d15d5169a476b626d67431110f4794b566496b6bba4727125a0ab2494ad8ed4424a56d45218e91148e4f0b) (br 66 (k 4 7 0x5bc44b12c6a8893c944cc4539968992fd5ea5) (k 7 15 0x4c96365a2cb4610b192c2491163150495115c9924ca732d36a424bca32b4b78492f4e5152b5113084c9949c8d369272b4a8a8ad0425e832d48a948aa724c96e8885159309192a0c555a75091a28ea8a8ad28c992dd4a7d))) (br 138 (k 7 15 0x66497c7509132559465268a5792f8e8a3898ad4761228b114972e9b0ad594c94d8ad264a34be3a89e2426c89648c32262258913428a2a268ea6d4b6d1360ab56c4d091324a89956a6e5e31897ab4fe515099294d50673510893263ab6a8a8491d2265995459a454a42adc4dd214ae9aba94d1f6a2d06729289cc264719) (br 142 (k 8 15 0x26c6349c0eb5117e1e566994e981ae897a96132512f26d4a26c5f93659a764aa324aaa94da2a5b1125a84adc5196e7d16e929328885c9468f4ea549292e59a46c289748d2a29525275225252926481232a5129a68992ad2e59a768a10b49d2f67a54a69662a3434bd27678ab450474c8ba4088a328924bcaa7f01cb3c7f2052a264b72068a910994b96691a74a8922a59684bb2291a544793a67a8d83232c8afb3d29ea1cbe12ad) (k 8 14 0xb11748f2049924444469534da4e922954244265e2868ca4ecf274b388894a74914269b4519224f85514b98887f146ca589112c69a851192e4c9214d65899e42d112dd2f264aa1545f2de1259522a508f28d19265393692d4881ad7385a5e4dd34b7145aca9b3d848679114be4ea2cb46112f42d9226c8f0f653092524ca455a26d272444665a9ca421cc314e68a1ec5fa6e9eaca950a1b4911724c8f24292284ab52a5349748cb3425272a2909214e64e6185f9c54349c47a869ba794f0c539a29232c4c984a953b25))))
(br 78
(br 81
(br 138
(k 7 13 0xbf17e992048e892bd109528a56497a7f18659902264594257a6491c8e992388c94257a551864097a6498c9ca222c2abce4c9be92f4e676425399292f49539a88a4a7248cecaac251dc4a6c495923253928b110c997c7488d3485192a4a72a54ddb4a693ba08beaf460449545a94257b711099dada48a8b4d27648a8b419295a4ed232c45d5625e9455d5334d16da6e2444d3b53efa9b94da2d067319)
(br 134
(k 7 15 0x42c54646469292669a6d08d3cb2e891ec2451a4cacc96879265663d8142b488c8cba9f8c9c28ad8e91a5997a1ec892ceea551515d69a9f9125450b49e4665099235662bc7d2b4b93d89944a145469a4289915567452764b54524a9691b39b69454b5394464e2bcb913646accaba192553539a89394b616a5)
(br 142
(k 8 14 0xbeac3514645c9669fd0d4d24e2cf2341cb3a8cbcb0afb110c9a1a5ea694383839a64ad59d14498de232c33d9561bd9248d021ed075ea54c4aea4c8332e57d59d4528b3ba1945a682cce3511548b1169da47192360e59c8b88a9452d3f949725553dbeac22e5615e9274fd432869fc44a1b62bdae849907bea235dc6855613615f56fc08892cd07ba9835c517294992f4604f259d55978c94676256dbcab25e93a7b61a886469e9da6684c6499a5f510a5599934349e8b25)
(br 86 (k 5 10 0x109b3a8647c94851634d29a9fa0f4527ea6cf4b3) (br 146 (br 82 (br 136 (k 2 3 0x3086345) (br 73 (k 4 5 0x2fcc92e48ca4e4c8fec3) (br 151 (k 4 8 0x4244867684a2527112649723129a83d3d23) (br 203 (k 5 9 0x1394b52141c51632839374135eceace35eee83ab71717e87c8c5f91f0b) (k 7 15 0x5163285963411518c99284d35711459da72a6a8291840906bf43d362769ca83193f9212330932539468a5a733b50712485592e4c9b696f4cd5ba194f11f0985df4beae246551625092269a26e4620617b1))))) (k 5 10 0x12f0c31a90b26e4630cb9329b53f286418d64d9ec465864395e388fe5cc1c849365cacd27)) (k 6 12 0x3622ce5f8541c9ca5e96a0f552b34d0a2aa99462543a0a32908595e4c94665a8497d506721fd0ba6a0ea520e95))))))
(br 131 (k 5 9 0x324b9081566fe309c45f9629095a5fcb95e93f51d3b48e3a535411862b19166529562e57b43) (br 86 (k 6 9 0x11123285a64204fe94a328892393b0c3a932b9097a9b1da290a4bd4d48e5a2170d11d6710f4bd0e4a4662ac9) (br 136 (k 5 11 0x1450feaa92a968da0f6a69571926d27a2c753931a968a59c8712729b49e8b0d13715) (br 146 (br 66 (k 4 7 0x7b3fa1e90af45ea83150933f95990a1ea5) (k 7 15 0xb5afcb94dca735c15acc1f85c59957430b93fa4f2f12e2f9122662a5990b43c9b919152c52623258954849627f52a3c499665592326c8324cb34792436cea439265887f528b32e5326703292d4a498c6282a5288ea948a58e8b11128ca957a4ed0b48d29474aca8a8ecf53224cc32ac5992e8f938c27123a1948325d7a5288f35cb34653d2e5327b)) (k 6 12 0x29485aa293c344669acaa82c4aa31517d1e63a4765a8a90a4351d1513133d4cadb1517e7d94f3f3f87f3184cc753b2ae4e2f4932c5372f27aa282669abd4fe5f43))))))
(br 75
(br 81 (k 8 15 0x4790ab1324b71ae5ba12b92ac494a5215095899259ab4424b72b4c92e54b1d1225596e588ca09b36cb509154b72454a3e8b94285c99259d0d8949d5156c34234a54965a2a846cb5252945d50796a3a5517d5352996ce4da0da24994550c20e9365b91d2aa94308fe358fa7d91e4b51d2b4aa95848a523c5396eb910949d13969279f84e61289cb6eb2925a94d554d1363191a9396f0d16e938a74d90e33c6b2e54b254289b18c8d1546b23c18d1e89b3d22bd2fa92a762b4c91c4b3a8ada30d45254ad2ae3226cb33ed6f15) (br 82 (k 5 8 0x2048f21a56a4a88c9c8e873190e686962b716eab) (br 94 (br 91 (k 5 9 0x86a667504b18c7b3a9069109b20d125ca1455242be89596aaaa69214263a92a2a61) (k 6 15 0x26c26d0d4298d4ce12255228aab4249728a8743915a122ada195456c9d1922a9905ca1a94a6d0a06d244d6909629b479323264e8cc942aa2b07)) (k 5 8 0x16244add5146484a2a4292921ac926492126b732842b248e9a4995c8b7264a71ad1ead))))
(br 72
(br 87
(br 94 (br 138 (k 5 11 0x2ac479567f1028691e55a6c55902bc8728ea269ca124cadca695719) (br 134 (k 5 8 0x9ca158d4249cd0456885b0a4a9c84ca12a5bea532d25a2292d428aa3a9394b6aa3d) (br 142 (k 5 9 0x25ab917297a5a812ad614a4528b98cc244a94b21) (br 166 (k 4 7 0x4a4830a59287f3eca3239068f24aab) (br 170 (k 5 8 0x9b851cdcda28c7b3957521102d08cf4c897cecd72552794b2b2d) (k 7 15 0x20e4e65255e157d2940db9d84b4a8c884a723d466b2be8565725598650cb3bb9ae93b3b51a08994e493d065b251415f4be939a0a5ab92ac28e72a0a33299294b6d212909298cb22486fa21f395a6824e50711242885a05232de4a471025291e831bcab96d94a1932b0a724e5512b216f6994a4629645194b64b5d)))))) (br 74 (k 4 4 0x23a8115aa510241e3b15) (k 7 15 0x25286d140cf32d965a22a654d08a40c74b2afa8e9271e53222c948e90204523d16526905aa6881436ca8ec54928651b43f8711fe4a5baac8fa692520492cdd459695a0da56a3c572041e8da43aae3a13256a9aa199463545acce4a6da48aa7297a87414b61aa50da23e3a1bc65869d44945a8a929464651beca22a9a20496c354a85132228aa8a90a7d)))
(k 8 15 0x2468399e812cc5d534929668d11a2350b5f8bf5588f598892ac995b8fb23cb356a943d99e468d25988f11eb32b4812dc23ea28ca4ea195a8596eab52c745f8aa55899535663d899328bf2acc32dd4a132b329a439325ba94b9428fa2e55b0d0ab30c55932b75295b1506a428aa4a94a8a8ab2cc5990a2aa2a52a0ebf11541d7e55a3c528f66f3583541c35a3aa51549511935c5472214a5454950ab52a2a838f62fd666b2b9150f48d10d294554557e6b269094a484a26851549525aa525b5511e94d34948e71d232b0c559ebd))
(br 69
(br 81
(br 138 (k 7 12 0xc2a5212bd1022ac8f4a90a868c95686f10286a6cb752d445690a529372ad0d14ebd5b8a535d092051d23d37890ad5292a4c840d4c61a128f2ad7a53c9dd96e2648652ac529628fa699915a5ece479a08a7aaf374e55391c641669b214b72ad4a64a1b6d) (br 94 (br 66 (k 5 11 0x12d505294849690e3e94b395542badc8cc1c94d341ad023287126d1e94c9429d66678f6529330d) (k 5 15 0x96a4a8392d295259c9b48683589a4195a6492d0d4c232a04b121a8d928aa2ad0d1554a1ed2b09)) (k 6 12 0x35c811945998658a3cab0b1294c9968c9428a532612ad192599092ad4b1d059a94c9224b13685ba94892c6123c8fa2dc932c4a72bcbf429275455b0d)))
(br 82 (k 5 8 0x6f2c56e8cc544c88f8ca4e859b493a165bc2435c6f20d6e85a1a85) (br 74 (k 5 10 0xfaaca1483c2441e324d96e5e9328e95f88c545ea5242a12ad) (br 94 (br 131 (k 2 3 0x94c656d) (k 6 15 0x24236a1e9b5ac24a4943d0a4964259a2a4954d4e4da2aa3c7b22aab22a9ca64496128aab43edb635c6127a26b7)) (k 5 8 0x25a8aa051d22b1122a8e9448aa5a4294e20536c925a233454cc551b4a2c762a99)))))
(br 66
(br 87
(br 134 (k 6 13 0x5954d273111d4216b3454b7519121fd0b539392b32145532505210b32248f2d2728a824da6123d20d36bd16e858b727297a0d11aa88926402dcb4ac8915a09094e65a1267f42d7ea5) (br 82 (k 6 10 0x14d494a3cb4ad0a6af612908715b5512de2a2dd471acad96836c552d5fa3c28cb31ee6e81222b28da4948f2de9a3e87323c819695b45) (br 138 (k 5 11 0x23c814442dc9b64ab492891912691f54f4251e49539399254e50f42502546c2bd) (br 94 (br 158 (k 5 10 0x1668f1194b6133708f84a724be5aaca82aaa3329212227714a65a4e632a097eb9) (br 166 (k 5 8 0xc99bc2444d099bcb411f6932612aca5b6104a8f6d2648d2c25634665b29) (br 170 (k 4 7 0x1374a56d4844bd395ca6eb092f49e532d) (k 7 15 0x1372b3292c259465325729b81eadb69146c994c245ca6f2108169cb12fc8310bccd04519124db257241c48eb6a8c9497a47a7b885cc94b750d07c58b91547d1a51456d40993094849cb32b4a6741283a11434ee12998c371b089cd1d2f9b89ba273916e56a8e2df4a4ad0d0794cb44a6722ce0e121c4a7296ced0b05bc2559b49928cca64b5d)))) (k 6 10 0x4a45a51252849149488b2d12d4f4795c85cca68b65252849d54d096aca81b4a32949729cc442044dae65ac9)))))
(br 138 (k 6 12 0x1922827dafcc92b4b38c896a12bf2b4c94d834a9b0d204995ba946495a95232a8a7e0feb75451984aee29ccfa790946626bd) (br 94 (br 146 (k 5 10 0x282b99dcb52724f3f20e287535850d022d2ca76220eb9294879788f43543cb852b3c7f29d5b09) (k 6 15 0x10948443d36a8a4e594cf19ea5a190bbaad633d8548ec22947f5b95358537227299c88753d132960f2d0b953e5b5511e4b55994d345999ea8a7e50d695052958539968b333c5999f75296130d)) (k 6 11 0x1af372cc58a12810aa96a1259a3c36a125049921e5ab908d11b4d848fa4d9095289b194a5648a75cab49512d1065f8f7091324b512b752884a9562424875c8b12e55b0d))))
(br 60
(k 8 15 0xaf47cb46788ea04b95791d84a541b562296812655e1924ac74b1849942e4ab358af47909a1967251432ccaf9293288a9a9ea8b3905996ead4750215f57a562226c5ba5592232af0b74e68a478caad4c91226d631523a9c8b726c40c648c8caad8a9d42bd6e034cb5464c994136b14454715569f4a28ca9ca122de2a0b342527515928e954351946daa31551c349295623a4cacc5597e6d2247b0b76495a558692a8d)
(br 63
(br 138 (k 7 13 0x6ba3b2d276bea4b0914a4c9566495a475095ed44589326492a5e8bd2b6724ecd75146715a4ac24529869a5d68319064a6d1952db4b70fa8e8b741caa4dca8d14ab528a50f61a1948123d5a0e6992252a2be7da947d324b12250d2b4958485ba947d1364796ead254534c952c64c2af) (br 144 (k 6 10 0x2dc36cb415546264b9678af514b91554b1d0b92c5593687a41c519b43d5e85ea94b932475254c246c941b45353951984b75291b0d) (k 8 15 0xb92250d23426c6f2c5462e49986a94535075e8a54a61b550b92654a4685ca8c992361a4649956c94950a541d7a294753d96e868a52555a0439b51a2aaf4891f55525492a0e67ab45357aaa97d8e86d4b61a17e4193683eb43110d3686a18a3cc392892b0caaa551c245192f2865bd3612324b111c310651245529546c8a7a18c255a42417b518c4519ce12a59284ca956523456a6e0aaa52e64a58a5a46c261b451255357a565295361a2f4892344dcb954cda86a95554965b39)))
(br 138
(br 57 (k 6 14 0x8caa25ba8c1c5464cc944260e928620c22ce4a1287aa32642bcdab6a5b078c9071418cc955f444aa4453628d6ea51465bc344c8c92f48497b1951abe4da2295) (br 54 (k 6 14 0x264892b49517a889624aa6d6d08f4365a8490d0995f95a599924da9455a12bda8adaa305349351a0ebf5054a14a40956a3589922bcad4c8b115ead3e8ab44c40956af5e8b13252b19) (k 7 15 0x1625692a6493249adc11ea530c644a97a90a6c6497b0912a2f64a2647d254ad5353917e47c267623a84af43253620465434aaa5a8843536a51f6da1f495494ad0fa4a986320a5574ab3754d451947d2ad0d1024a95653af56e232a53242054a8e91e329547d4343891e5ba32bd232ad1ea8c424b7475024c8c34649b4a8545029b23cb11c61a328bd4656d3e91926d5a49)))
(br 132 (br 57 (k 6 15 0x1072dca196e1365bdf59724ecf24d2319f0b2e64098619172baae6618c64a2fa4399e85a3b252aa8c4a94a294cb86a06a6d4694b25255465baf424e4d96ea5194a1a725b9125c9547d12452af5470d) (br 81 (br 36 (k 4 6 0x2a86a3292aad09b408f63292abd) (br 42 (k 5 10 0x64cb4accf4529925ca7aad25240c7421ccf5296e449723e92956c34b0a728694a4752abd) (k 7 15 0x54cb936939a2aea5f4b72868c9365bd14b98e83590261863259694306d4b64a9cc9cab8f69b2de1aa50b7529f41926d3282a1a892c652742c8d26d4aad139624daa6a1a26c0d628a3d1a32a52559b4b92c4838ca1a835464514b57d1368d2866536a064a1ac9b4dc4d9854abd0c28e95a0ce7d2357a95))) (k 6 12 0xca24659a052124299a264a83a3c92adc1d442c9236c9443c75262f51e44d36ad0495b91e568da95125434ad38a4e8596ea5))) (br 144 (br 134 (k 4 9 0x1392a21b545155514b54aa32f4b7) (k 6 15 0xaf15eab2e4368a341c51a0e6d8eaf48386536828b478e986a31554b2d0af528e23a8af4a8464e293a164da94b91464cac4891d4953696d4b4c92a9514b51b25)) (k 7 15 0x5c96226c8a30c4cae4a6ac4ca15643ae4c92bd4aad0b9324b156a543490258858a8288a8d724ca72464992c52b250b130d39929928d2249c883a644cab455652a9a82bece48ed3483a9b8523a87a1693dd4ca1024c9363099ea3528a521657ae4c321697a832735e4abd0caa290b26d4a3e91b0d1465ca22204c30d24ca72af92852a8c51d342e4c349d47255e9254a84e54aa31f61a73))))))))))))))
  · exact (br 146
(br 90
(br 86 (k 7 15 0x26d0b07f22d3641d5e6190d205666784dc744b5373130c5199eb912e83967094add4b6af24696698931a1a162354342d02c28fb425792cd311458ea134342d2a57cb4d0d0b8683ccc498c266b4b0c730d072cebe25ca32bcc72ce8641d6e85d9c4e98e59857a354349cb740b0a19e59d7d432dca1a9f27868a2c753111aa2a3b094a853f93314266b2f) (br 83 (k 7 13 0x4bee2aed0d351126b9234c5155ec8925d3625b310d4891366b972972cccfa18476eb615ec77634bd99f094866a2bc9b85a8c518a326eda3f89b3889d166a31c66b0720e0e694a1b3156498a2b4525e9fa0f3b4d92f4ee3a26daeb7) (br 107 (k 7 14 0x9542c710bfa1f9751986771161ec9733d4625d0f48d876104e8e3350f64ba664a99e45c9c8d519351bd874f0e29a94649d35b0acc5290f1fcaf518951e4578fea35b4f60cb4511a968caa9cdd0a0974aaa7752c6221464a9ed6e0eea510c7b25d3a9b09d2dc8d2e5464a56617a9d4a53707) (br 89 (br 131 (k 3 4 0x1c55f13b5ca6e9b) (br 81 (k 5 8 0x49d3521a949728ea245caf69ad841ce4e9aa167705792f292e6fe2872f1bd0f3b92f2be6e9b) (k 7 15 0x2570b2343ba65855844ca243983ce6d329b1363f256b08791f487255364911a858954d84d8ef4323aa0c9d0b4c94c46a862a87d8583aae47331c9f265365d1026391d424794c9c4469364754342c4b4a6908ee44c9c1e52157a6d327b16931e3a2969ba28b9cbe4f11))) (k 7 11 0x12152cc3242af2dcb128c2f66252a472f146588a35dcfc4d6969789391afb1dc90a6d322bcfb1dc3198e57a6d0a112bb112fb0973ba6d4627caf30d3528c9b83ae48a8f69f9120f296a1442a6a4dc1c9fa123ba649f12e4f9f683a8cc733d7295)))))
(br 93
(k 8 14 0x18eb7ac2956648bcd456543aba662fd8e1ed475d1614aa6a12f334d543aedd451c244bd0a5b92e204f74525e274879da62274a113a8d3ed8657c54469324569a9692d1f51d63826cb21e47d4aa432d12196db42a321675092432d42a351d5c8a329a3ea3b07484790f31532846a1641cfb4d932b92aabc9f6bf29d3aa512728e12308fa0f32d5a58d5154a264651327b42c611f4a5908c3242892948597e93a653a5b49d1ee2a254a2a5a9d88884986a713aa15bc342ea52a9ca12cc598a33d9375d60e490a12cd323d96e3d84886c253b49e5a41e2a2122f90f5794a4d96ea7136a14e887254a32cd0abd)
(br 99
(br 78 (k 7 13 0x11517e8a29e9b3ed8625d8548d4d12f458e8a326c8a92eb5cbe1293ab461a4e908c34264630d594262a4ba844ac7f418af1fd367d8ee2554b564be30c9b4b9374acfb91ae40454298651a129b3ed72a51265193647527448be1f6852654a4262abf) (br 94 (k 5 11 0x12717e33a148ca6293cb5150b91d4a51f4a12b51530841a64a35f87b2dc7b09) (br 86 (br 138 (k 4 6 0xa8d15311245798499a5a29e9b5ae5f09) (k 7 15 0xaf2e4c31374f49c59cb3a94b325c754a9462cd0b5885792325cfe9b9797e26cb32d72f33cbf1ec24162b325c5f33e124914a4d89b9797e6109b98a4e28c9f0d63fa6ca793e871f467ae436cb133c8a0ea968a85)) (k 6 12 0x4b5312142e8a68e23d93279424599365ca165a15e96a1509184faa52129ac742643d2de123e89242cb7536423084d862b6a962b0d))))
(br 78
(br 81
(br 82
(k 5 7 0x10b5cb6c61b5caf21a7da1649d0b3b9361724c9fc853ed7abf)
(br 68
(k 5 8 0xad26acaab37526aa6d45211864395f1512a9a8fb0c2539e6bb1d)
(br 131
(k 6 9 0x2849dafcaf424d71094da9e438a75796728572bd27697a529f828ced294febaba897dbd61a8c7457986b3942ad)
(br 138
(k 7 14 0xa72dca7ab67db0c96abc9d90ed713b48ca6cbca7d45594449dab3892e2aca2216b2a4369b6d4d87da6ca72844d9956e5345d515592f6325108b4da325b8471aca12b4aa2b4a13d8ad4289c90890afcc335c958caa235cc32bd6e35)
(br 145
(br 26 (k 4 8 0x17eaf21cb7c750d6348edd52d) (k 7 15 0x55d875ed4b10b86a3a5ed742fc9ac351d2b61218935474f3bd2da8e99f5ed3352e13b10a2d885ed850d4a613a52ba29694ab2aec257a52d3f17b5d8ee64434ad84e34ac9ae8edd42b65faf61261ab22f4872654d8e9af511af2d))
(br 173 (k 4 10 0x102af3096e379869b20c4fbecd7) (br 187 (k 4 9 0x50e7e379f6579b661ab420c9526e9abd) (br 194 (k 4 8 0x3ec6b1dc8326d3714d4dd3cd7) (br 201 (k 3 5 0x2bc57972a730cd7) (br 208 (k 5 10 0x4752f555412bb4d29b8d0b75b519a6d15754b521) (br 215 (k 4 9 0x22cca4aa9c471ac7720cd7) (br 222 (k 5 12 0x26d4f4dc538ee4192a5095ac6a8a4dea34d35d21) (k 5 15 0x17a8e94435053e129da3a1aaf48b539063b85ba6c7330d2a46477508954d50d569af4d)))))))))))))
(k 6 13 0x7db6c9f24287893071ae21cfe848db6649f16481a28491729b4850f5e9454cd0f8a94a851127d97e2fd262252761a644d9266190e5f927978632fd2f2289e14e7dccc4943db64fab44d986b7))
(br 75
(k 6 15 0x29457ab421cdb5e94a254610cf2ce1a5cab4095539cea62561a949721aaf4a551c24528a9972868b996a8c3d5ec840d643ae529579ae2e55a52a145795a28c992de1b15)
(br 69
(k 7 11 0x16709081a2c55290ad84a2a2ce425bc345696e90a2a4a50f42af45690aa504c4cabd9b94a568851366121243986ad4089d98d5d66a1ecbd5badb0913b9396e85c844a97a26ca5b68c31586856c2652a3)
(br 66
(br 82 (k 4 8 0xa28fa449424d9cd5325a9a95a1fd7ab9) (br 138 (k 4 6 0x262bd0a2a04bd57ab553) (k 7 15 0x36cb325e2f63d912b94a5376d8db90a1e9b06b15c871fd365f81fcb73dae4ca38a8c9f0af21d025c481328af5c84d9266b1e4872fc13643acc7b33d0232972a3848af1f4579728196ab4950adb4ac2998ad2e5460f6a6abccf2ce8b1d)))
(br 60 (k 7 13 0x2dc4d93e59844c348196ab52121b1520e56a9446a5a2cc918f69512a89057b166ddb57b46c546586a3a0e72d1751d25a8ac348e9940aa53184c396a3ab95284093e7b1dcb3166a5286938db27c955c89224e85945032d13140a1ab6c555aa3) (br 138 (k 6 12 0x2626ba547521aa52b45688cced53534536a25bcbe6ebea8a53d6d2de1b0902966ea2d46129da326b96e610b71a5025b4b7869214354a2b5512dd7aaf) (br 132 (br 81 (br 82 (k 5 8 0xb3254bf2b4650ad2ab7a9689ba2c355317e5990d2b4aab9) (k 7 15 0x16e7b2cc599843d99e598aaad0cf21a40acd5a7507b0d45bc8cb386a542044128824a048d284ea264871a87f4a81255a75284990d4950c8a1234950d41a102544f72317e56acc5bc1d3133c585293d93583a6215b374a4b95999f5d128651a4752b459a5415a4a94eb39baa65cd746209b409344d994750fe43a845c8caadde94f2e50d4a74a29c9b2cc838ea24ae45cab4a6a565abd)) (k 5 10 0x4caf4b726624e5b93c99af65e3f8832cd7e43ab4a5)) (k 4 6 0x57af47d2342bd4a3e8a2946af4b51b0d)))))))))))
(br 134
(br 136
(br 90 (br 91 (k 5 8 0x1864d88951a2658b5c9789d22626ad14697a8a89a3aa7) (br 76 (k 5 8 0x93a628e94ab312759d4643a26d709b30e8aaeab423492b9) (br 86 (k 6 11 0x5cabf41584439953aabe57f1aa490b57f0ab884f67d14afa4e49d5e6193626d8f691b55169642ecf5d) (k 8 15 0x12a4db5c475124aa9c4dacc9ab1a4dae42895229cb335c9b03123a5144953a10d90b1123bae446acc9e1363a8eeb929d3a7b0ea45b421dc9e4e8a7254b9518ac85952350ee2bca5448ca4d84a8d6892a7424e89e2cc6b9665c9364e9d44b99e59df485d9c8b518fc5c9ae598b92ce56328951e49d4d89529c4d92ab309d4d92ab95192444cf21b65a578b335c6a254448ea871af424d47f49d0b2ccd7278a0cb4a99e48b24e4dabd465316110e4592e774ad6628c55474a54489f28c3597644acd2a23aa9a5aa2cd50b50d4e4a498a3a96a8a6195fa086ca0d4d3671)))) (br 78 (k 5 8 0xa72b449e7e528fbadd154d09395461e25a54a927aaa8b5d) (k 8 15 0x2c6deaaa4fd31d28da9517ea515a2947d254adc08322b6d2264c31b4a71f48d2b5522caaaa55352566d15e7d24cb45295a2a4ad969841b52a0f6551b54a14b691fc2e52a4689952a8c1fd4a1474f2651aaf2ec59932c7969e463834a628e94dde931c4aab6954dd42bd69a7a821174f1336b3c86d1f48d3085399f4f654c34b8b75d83ca64c3638679265509457a4e752de3699e650eaa6ef49f12e59a266ba3a2664e619274b541aa8cfb7a544c8d7539867da346b966534995fa955345172638c23eaeaaa85c986a32ed2b5d)))
(br 91
(br 166 (k 7 13 0x1754fe2aa325cbb2bc6195ea9095154754d89551555b0b0a2a57f0904dc257657861a12a7284d7549f4255354558512ac2d84bf84952bd0b184884b0c7d548a957ab415eafa3b455d4539af212535d3d8954d5750ba945a54ad76461ae954d5124b9132bd0935c26cfb51afe2a9d) (br 161 (k 5 9 0x1462bd5229cad5a8bb2d4ad28cc43d8bf3f16a9093a8925c2b552b3) (br 176 (k 6 8 0x2a49192ec3ad44d89b9192e9d1ae95a8b3f0b39da82a2a7f09109476464ba7e2529d95aa931d672f) (br 181 (k 5 11 0x1092f4618e66b8fa30c7d5697aa91469d25ec714e124996bad4bb) (br 186 (k 6 9 0x31d21515152a44d92e51c244da26959f62269b3ed5ab52ecc1a52af8a931d5a2b25daa7095e93a48cad4fc476469fa9d6b2f) (br 191 (k 5 12 0x1125fb5cad44cb917f090a325c9d2be76bd8f6959765149d7d96b2f) (br 196 (k 6 15 0x47569484a9455131365689d4d57f092e4095a0adb1559559475358490996a42264bd1ccaf5493a292ad29d6b2f) (k 6 15 0x1092a45ca8a8aa748aaf48d22a1663aa8c972bcbb849523e97a4553a992d42ee12969524bc8ea9d6a264fa2e63bc251a5e9c44ae5e22ac325e7d5492f44d6a1269b3ed5ead))))))))
(br 86
(br 166 (br 138 (k 6 10 0x4ed2f4ac8795b53d495190963814f09bade591525533528a58f0226c9d282a98490958d4b7b12f9ba575f) (k 7 15 0xaf30d3b95aa454c75351534357c54897a537bba91a5d686afb4ac2894a8e9dd5d3f2474b4bca5c4e6a55ca3185bd1b4af52897b2b415c57950d3f57d374c535a2c24548a9baabe253754ae864274a1d6ca52854a1ea1cbc4d986a1cae8b692beb2a8a46a875d)) (br 171 (k 6 12 0x4d52757c4d68aa915252da4bd88726c5f25c815999e63ad491a7498a12596f6af8bf4aca59ac5459d136394e2ea848d53f1467d99e59e1d535a945424a0da5524fd3b43) (br 176 (k 6 11 0x283132772949cd093a54c7459a8a9fc2430a9fcd49596a3a152cf5a53fa289ae05454756a5d5855161248d3b2f) (br 181 (k 5 10 0x53ad47f22c67a8c9d19e5eabe8d27698a3a84aa5270c72cd6a2d54616713475522ce124e94b43) (br 186 (k 6 10 0x14928a8ea52a4dec2f4cfb18fbb2aa73527ea2d7c7dc9c5a5495a91da2889a8a98ad49ad3e5aae9452b6a2da494a6b3117ab3848aed6d3b43) (br 191 (k 5 9 0xa2a12a92e2a4cd49dc9c4e98e14e89abca5518b5274a94995d599b743) (k 7 15 0x5ac548a89b5ad7c8aa748a9468d2d284a8a2f3414b5694c62aa929e898af2a56f54cb8d8d5f4fca9b3e8a2be67a934f96867d8d5f54e133529e9d9f72709da8d31a09324c5455a69e52eba5055d639355a5456055d8495d28aaea5a8486c96a12a28d44fd3659e1d535a898d944a9275ada4a7a3aa4ad345425525753f4ed0c594db292b2cbe5a4b5956958529565476d257e2a426bb89)))))))
(br 81 (br 166 (k 7 12 0x42521454bab0aaaa2abd895555151946dd289b2fd7a2fd4aa91211e5694548a915a2c251a549092757a3ec892cd4b6d1372af4f8acd425c9b2ce12548539669b5052a26a53eeb092a57a29c9517a63a6c894e94b43) (br 171 (k 6 10 0x48c2eaeab08e23fdb462612439362fd4a26ca5bdaa4ba96a8493b270b92cc9b248295ece2a3ac335121514f22f4ad99eb5baa124ea7f43) (br 176 (k 6 14 0x27e91943679233287127e655e93aa70a75aa5a4ea244da2661a54424af1129b5aaca2d68a514359a8ba424a90e24cad4ea4852d4257a4249b4aacc679124eafcd7) (br 181 (k 5 7 0x1891c44398652aa44fd3b5f9672713a248bd38cd45c997504bd599132e54f43) (k 8 15 0x5edb48d49cb2a8b4322a236da33c87234bd549212764e51cbd565355551529eb522a9d249092d4b2aaa5ac9ca490659aa5351a89d294476136509b969529093a49a1e242891226c67cd4a9254bd53877598952f54227f092134513644a9f2da19c453d41554b3ded524b50925e4e2629f97ab933c4d912a097ab32845e93aa7a1a645494e5c8b343c8b224994d8a949d2933d354a85ca652933c4c4974fd4e1127b29d6667ad6860ea024a6ed2ad967434a8a19ac24a909b53966b526a54c557a4549fd0d3b75))))) (k 7 14 0x454c72468aad45aabc25ccf4544693a8ee254e1f6534ac9b5989b30c8114a4c62a5354f5d5415861296e257ea911533d0f468fe5288e972b330e61aa69b1fd6a4b98e23ab30fe67afd524ed7c2bc8d90a8a9692e4b58e234bd54895accfb27e9b5a8a74ed0c3c8bb2961263826d2a52accbf5493a28ab32e56a3ecbfcd92f27)))))
(br 138
(br 131
(br 169 (k 6 12 0xad2554f28d1317a428a72dd5b090a156b0ca517e539cc97051afcb2238bf3595ab3835a9643936a350a741c5114d92626c9d59d5ab5) (br 183 (k 6 10 0x30d5b102528e6af2be5bad4bdb16a5ab6a936c6d9363d9865396e47461a1f4f1864cc4ca535d46223330d66ba8d2152c90a129b5796a9d) (br 155 (k 7 13 0x4d45bd54275418494a0814da8ca52bc51b0cd6bf1094e84bd355553b095f8a3274a91fc9b5296b7917627689e546750a575552569b094e84d55fa6aea9dc090944d7a2f54aa115e40851a66af4e96a13a369524fabc8129542ad2125a8a92bcb53985d96b0944caeb317a56ad2ab8bb5b9579a95d4b6a331) (br 76 (k 4 6 0x17d7b27caa8d6a71dc83) (k 6 15 0x555411465b85ea8ca92ed42418ee285364a8a1554b7538a330daf4d03fa8c5f2dd7e4192a4b52f4ad365547b2dd4f890a1555864a9366b94f751425fa3b11)))))
(br 136
(k 7 13 0x15f375bd5315a3ed555470226aa8e055e14656abcb5ca94b4f0a9d3d3a26cc363db45febe6454b15edb9aa8e879359f856cdd735b56b2ab4f59e5e22d3f274b6a6a5babc59b0e67450c7568aea34aeaa663ab66a5b856a5ac7b6cc499a5e7d8959466da5e9b26651932bf25a57b329a96eb36385b9329dbe9334bd672cd555268b1d26e4b8968cb375a9310a9a6b3a5796a96cdd4ad7)
(br 151
(br 86 (k 7 15 0x16553d174528c770fe6d25498942a92ceb52125789b29eb2abe8a313314b53515e4dd154616f455aa0421337409375796b6f29e1465bc251753e6e4b81ae26c326d6b5311305f4f4da6244ed653e960fec353cb5959b6c714f5b52b44d36277373face0b728e45429d) (br 91 (k 4 9 0xa931c26d464b9766395ebd0a14ad365fa74b5) (br 66 (k 4 7 0x4d91a0a29b2bcaaada98a9546bf26e2d58eb3) (br 61 (k 4 9 0x4697a2496b3712a5a994a2a04aaace4ca74c7) (k 8 15 0x9d07f2a51d5e93a2f53731c9dc492424659afc89212a2dce6e274a9b6aceaa8accd56da7d34549368e85798e9b2a57a5a84daa6731951a234a94ea6454828e9a8eaa52a28c50aa4c75e82894aa34e96a1678913a99468a50a2a8cd6aacdd3126f674acfe5d2a21424cc24c358d459bada4de6226c54a669e2553526e2626e9b2f5666709b5184d1951d26e638caa35296d3a8a325c812bd1a28cbb0a551cdcc75e8b32249526c9931d6a71)))))
(br 91 (br 181 (k 4 6 0xa295b4d1f659dbc59b1d53) (br 186 (k 5 8 0x2c684a63372b435d634753a57dbc56966c72b22b61353) (br 191 (k 6 11 0xbd0a3c490a4ca74972b46ba565395ab52ecc725a4ed2b4fe8a2bedea984d97aa32ecaf9b89d2bce64758f4d) (k 7 15 0xb54da12274bd2d5ae8517a5a93a992b42ee6e464bf3ec87a6d2b2ecaf4e98e35caf1cd5331d7a56d34174994e82d53663cc50935d7a8e8c75682fc772249b51a565d95e9d31c4e98e73a6e7409d426ae59a7e87a8cb531d36084d5d46bf43d862742a53a5ed35ae2b55f9317e9584eafd3f2bd319bb32275091375195f4db794d27473a998f89)))) (k 7 12 0x1331865286920ca14dcdc5f93689942b3d4c50aa46d87d8fe8cb0c871f63fa1e50a6d469d25c46546998c893ea7967354749a952afcce8a0a39a8fe4d9aca126afb06dcd5894649b51a669d9babc1f687465625792b4ce8a26e999ac99becb310659ac47dafd67848a7cd52b4cd2d506265152d4ce3ac7)))))
(br 142
(br 136
(br 78 (br 166 (k 4 6 0x2de952955558499abb45) (br 76 (k 3 5 0x14aa2afc36ae4ad) (br 175 (k 4 9 0x52d131424d96e5dd6cbf2945fcfd07) (k 6 15 0xa2adf3f41c83dac9396b232464b94a42a0fa72669fa4e91883e9e6a97ee426ca331ca94b5b54aaaa529274be8a5a89fd54b55145a2fc59d793d8baa728aad1f897a6d0b49ca383)))) (k 6 10 0x1451940c354acc9b63cb45994e4d8ca5b857acd8eb5146548b567a9a5286d4d496a1467aa44dad58ead1461f50a1e4a35283ceb4e4f041465abae641fe864da4f5d17d176492b59ecaabec3cd56ab9))
(br 131
(br 148 (k 6 11 0x136508a12e50a9d121576aa6513a45d0942dd42be1290d94518a94ea545492ab2ab42b56d469214d86bdb552243474bd49bd8b398797cb56f2bf574fc51a7e97c249593721a18a72b56eb5) (br 92 (k 6 9 0x852544289923642a52b42fe32469365d4ad214a5255469d06d5ea4231256cd5754eabc5d93b265465855d10a4cc85314687f9a8592bc9f2cd36b5) (k 8 15 0x2dcb526a4aabe45eea5a924aa92dba96a5d286bc96a4aab4243555f95a5aa645051730c50a9c9951861dfc8d1dd5250c7d2dca12fd76124b75adbc0fa4a9366b924b72b66a28d214294a2b4995ae9cd08a22fcba52cbf294b54c90a2df431f55b990adced75655835196e568b54c861932a32ecb52dedf8b14e2776d598b72a4af25aa0a764a9174ecb79a96aa712f506aa2a52abaa6abf4e8951f42653b3b2dcd72fc5aacc539957b61)))
(br 91
(k 7 13 0x484c2a32ecc72325fc2463aa455c26d42539af4d4fcf61ae5f8bb31d2aaad353f4496f31d3f2de63d345e9332f9192e9d25e166c31f55231e265f844c4c4f57ab44fd3148dae4c56148d4e568ad26291a9e5eb5)
(br 86 (br 166 (k 6 12 0xa9585854246048531d52c2842b1eba1ad142a4cf2258e9515d61484916950d241aa68a94994466bac289f0955226ca32a52a42a744b58ea5) (br 171 (k 5 10 0xc724d6733cb316667a8c426eeada634b44cdb1525d5314d5495156a31d298493b2f) (br 176 (k 5 8 0x2249a97b2318ecf18eb315e6d95fad95b448a32924a946b52a59e2a5094bc84ca56743) (br 181 (k 5 10 0x16a5194e52967431243fa4e49ca91fe86c710a8498e5aae41b73fa1a469d) (br 186 (k 6 14 0x5454518e409724ed3d134c45481889242cb5512a4b54258e5150251599254bd2caa2aa42498e4dcb509948af1132552651936b525345545095c8db2be94cfc574f6b6d6d3b43) (br 191 (k 5 7 0x9da8ca2a534b28b1336c42652329722d5096393b2f) (k 7 15 0x24cb315e539365989d49d2c59aa22cece95052a62af53ccf4fecea314ba2b02a88b331e1228d3f4ee4431e5a4e95ba2c4c9fa62db14a2a4a1cb4b54258e515025152d426524b5092d5724ecbca18a8a134363884d0d7251585596539d0fb4392651966516264fdb62cd290cf2968a6516ab9212c72765f9312a429095a56a5495d329092bcb498eb52a5024bd3b89))))))) (k 7 13 0x129056b931cfb0a7254b30b68926e521fd3f5c8a78d4cfa2ad46b87f53c9f5ca946b93636865105191dc9b2267e52a7448e1254885256526384d8fea35c9452e4a2a6d4f2524098e279724c536995a89931c852e54a17e95cfc971615e893afca74cc8d3b2f25e484a9aa90a4a85fd14852a2554950653692b45a1a8d3a2746531d4b4d)))))
(br 94
(br 166 (k 7 14 0x952cc29e9d2a53f4254e509664c50f44e5e212954c4b32fe5aa30a32a4c7849ae57adc5f612ba97dae9ae2870944d3194ac214e5f9ae9d576a6424a99b820d67c28a5aa9366b9124aa74579af2996c1c0fe94abc26e269797e4ab1e12212af58ca95944d94a26e1298b1e5aad) (br 170 (k 5 7 0xb725ea1a0f2112197d4449d4619e5bc4d2197889cdcb6ca60f2d) (br 174 (k 6 12 0x28cbaaca3e92a5d96b072b60da194a2a32d60e0b3255b1519765ac1d0ab088520e42a8d612fd6f3512da194b2532d25e0ead) (br 150 (br 131 (k 6 11 0xfab54d48926c952fc4c6424ee27370b32fcad848a92b4fa2865fd855b58d5e14e56d0d334dd41899af2917e4d820d0d4e4492a9d06d215064d9091b49906a56984a75193ab9) (k 6 15 0x254b08a7a7db444c9ba1ace9b8a7a79135f88498e952d5854ccbc1123f8ea6d294952157213646a1495409162e52e1f533264a1c258e44c9ad0d52ad0952ecb328e86b7)) (k 7 14 0x4c686b0c8454a14598a7c8ccf10b3190cbc89a626b8a32ecb5252af1422dca15396a9d90c1c4fc922bcbb16a2849b254b32e546498382a952a314f4dd1351924839ee5e2fca1a2683a32495b8989ae5985f5cc1c9baa72f1665fadd0b09054d3d2b1265e14659cbd0a1472f38ac35116e1724dd02a9a52a32da4092a8522c970a39ba52a931e12ad)))))
(br 90
(br 162
(k 7 13 0x15d5842bea7c4edaa9ab45694a9d1724691710949946cf25c206da27acd3f5693b2f2869ba9e4d8a7d0ca193a9b25f615189ac4c87d9d4b16667a4e9fa1f2f56cb42e5362b456dad950d54124e8595a4f598a32c5136b856d0d4e09e51df4b0a6ea1a9f2d5749f97263ab494abf5315a9d9ac446baae2b52d9885f9f92eb7)
(br 170 (k 6 10 0x5752f10b212169d86b9367b60ca18e2a788923444a79796e12f89a233713557e12caadb2927494b5e0f2d) (br 174 (k 6 8 0xd729cad2561749990a4e8bd0ca7a629d96d624b79194f15391a2f4b4866b07131baace58a962e5810f65b9f49498f312c431d5398d2e6b11) (br 150 (br 131 (k 7 15 0x11348450d4757d5b8495e2774357d4956e26618a3ab7092bca443a622cd5e0e2b324cb73e9864c5122cd3130d2a812742275b21281948b71fc9b4eab49d93230cbaa829b4ee52d70a324a2256961444851865d264ad468bb4c53b2bca735c98a8cfe2638713f6d27536b9) (br 151 (k 5 8 0xb90cf4ee9ea71725287b4ed9f1310948511a1a9226d3b52626b316737) (br 91 (k 3 4 0x226a1b5cad) (br 86 (k 5 8 0x1464d93759c4d0b21e85d9c95d2c1b5355c93b11) (k 7 15 0xa58ba9b1024ed3c892529da6b610afa54315c46d0d5722554344d4b9498e49d134e8952cc3692ab94a49d51c449491335cafaccc74a622711375983ca6ab88dab9888b96ba144d94159929282d712ab8ae62299))))) (k 7 14 0x23489a1ea7a2e16698c4e12958b34fc8ba6f3126e8ba4e89c242ce4695abe89a1f8197ab442463cbd6155d8d56a142796154ce24a4812e6da08e3eae4548fe815692946824dd489a1261ab53b070baa75ae5f49d5854e4694344d2f56adcdea625cb0e5baa64ec4441d0a5bafb21)))))
(br 99 (k 6 11 0x53ca7c4d23137094c441936519626d8db26e26a5d0c58a8689adca2a2693a1e91cbc89a62939722fcb35288a4d86d2a49d4c89b154a92758711) (br 84 (k 5 9 0x7d5b54525e27f2fa2a6a50d0a83a0410623abcb736c9ba18872ea4db6c8988a411e4fa9d) (br 78 (k 6 11 0x12717ea59b6978dbbc84dc4d2f36e87350feb3e14998fe40a14a188e44cdb4fd144da2297a2644d0983ace212af2129f92a2560ea722686a3) (br 75 (k 4 6 0x4fa46af0a1cd5465292ab9) (k 6 15 0x30c214daa2a6aaf04cd0cf23f8c21e47f9a9431fcda2292a2bc9b429165b83eca60e8122283a6221ea7a18369d418453a18fa84cd55e15f090d64d94a611f50ab9)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, true), (98, false), (106, true), (99, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, true), (98, false), (106, true), (99, false), (90, false), (93, false), (78, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 79 = 1 := hmem (79, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, true), (98, false), (106, false), (110, false), (112, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, true), (98, false), (106, false), (110, false), (112, false), (104, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, true), (98, false), (106, false), (110, false), (112, false), (104, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1.main
