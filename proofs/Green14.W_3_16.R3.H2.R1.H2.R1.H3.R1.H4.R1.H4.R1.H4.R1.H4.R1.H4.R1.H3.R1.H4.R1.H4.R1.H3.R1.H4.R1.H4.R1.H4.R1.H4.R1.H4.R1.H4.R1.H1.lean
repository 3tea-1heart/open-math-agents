import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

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
    ClosedState 116 238 (0x90800000000000000000000000000, 0x4dfc764000000000000000000000000000) ∧
    ClosedState 116 238 (0x90000000000000000000000000000, 0x4dfc764900000000000000000000000000) ∧
    ClosedState 116 238 (0x100000081000000000000000000000000000, 0x5dfc774000000000000000000000000000) ∧
    ClosedState 116 238 (0x81000000000000000000000000000, 0x105dfc774000000000000000000000000000) ∧
    ClosedState 116 238 (0x80000000000000000000000000000, 0x15dfc775000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 140
(br 106
(br 96
(br 81 (br 92 (k 1 1 0xbb) (k 7 15 0x9aa0d134dc27a7f091629ea648f1e44f51d408da3c91a1b50623483a4a6e8903ea74a59a88d4550236a4213f3ecd67a290589f6760fa834dd768d8d43688f44d154dc833e9044561258934224992059e4b51b588cf43d764f5375b54d4b62a59)) (k 7 14 0x9f276972bc57c2c4253e57c6cb707d504999592e85a4c4c94a5e9214f55e5b9ec2253e8584e98a9f1f493292b690620cca97529131747924ca55b85ec853d57a2c09e628829d25a992dcaf2e64229441a6e90a750e0f22bc9d909bc2d2f45906b4853a5b95f359e89d2bc8924c9726562bb0972649e49840a129323449a649d2f883524892c4a38d69327a44a74973784ccac6b1ed3e4855eb3))
(br 93 (k 7 15 0x133455291332665a4e94f4cd418aa1359115426b26b2724e84eccc9945e5a1fd3351535849414cca0cde2ab11093e91246821d0f419f53a4c95a13ab2c269215a419fe6e5ca8c5153ab4a5a9a88b4cd418acf4aa88b50509a687b9697a1334d4b53d12d4f69ea0a129d22ec52f722425332f87d22d174245fbf9234566e0fa62a7509a493d2146d4b57321) (br 81 (br 92 (k 3 5 0x96a7a8dac529) (br 91 (k 5 9 0x10642936b12252924c99889458ee599369d0d18aa524ea66a1) (br 89 (k 5 11 0x164891f6762bc57458f650921426920d6849163da0eda2733b1ee26cf) (br 86 (k 2 2 0x2c509) (k 6 15 0x2846b0295b530f470daaf4b5a24bced0643c455419db3e264ee929b8975353f11548d06af33e361e46d28536b1))))) (k 7 14 0x2da948b25ecb545212a0c54628ba4083da0c46d0647936c5286b32dd3a1c5374cd155e8cf4c9732122a102d11a4a1184994e84e91a4ca6cb93ccf40e86647a1e5b97209d13a6d688c28bcec68a922c8da5ec2c274a10d6976889f25e131b418970791d5a284a2e4c9b41b5a25ba7536b1))))
(br 98
(br 88 (k 4 9 0x11b11e948ae42ce695a36c126cc3) (k 7 15 0x11530422d3b2226b46db22dd5e9689ca6e5d29e2a12635cd48d9641ad3a1ad728de3582275372ec9aa6ec12e4821328330c26b1ba494e5ca6e6b2789b2e4f33d06195e99ced2b26a9ca86a6aed6e4f44d50b9ed5c9eb1b3909f2be9e53aa74d60857d74d130e372116ea1a228d8972dc9da56a72653345c87aa6b7a528da2d8313))
(br 142
(br 94 (k 3 4 0x13d1e4b71b296a7313) (br 137 (k 5 11 0x58582a6a752d0b0ad7556093ba1a227527219ea3a76c335067ab5b2969948d26685) (br 158 (k 4 5 0x28b392e4a4b043053a5ca2335) (k 6 15 0x14308d3a90ac128b39444276c28488490959497569615ad09bab042ea9db08b24da1343444ea149646124da746d1d68a0c14e5434ecccd99a891a750a2151aa314679))))
(br 138 (br 94 (k 6 10 0xa72af372049d11abfca4b7dac58a27610d1426ced193d1a3679b8e225cc1366271b26eb09138dce44e67a29cd3366264e642b7) (br 70 (k 2 3 0x11b23cc1) (br 141 (k 6 12 0xc12ec51abc22d3b4115e5dc2414d4ea8d623d9a66496ed11a2c30d95b99e5d982619f4459a2a08b7324c32ecc12bd3a85) (k 7 15 0x26e47d3426cbb518afa6a74177574edd45bc51d5d3aa2dad610388c92ed068994e9ba8d3a09a9f45da4d469d2150233cc34789d18519c934ea8d3da28a3b0ce4968819b90f245215749d976c5a569484dd0951a267d1c5021c4894f93d1c4a359d5c4f6af6b0aca8d132c4589d66a26a94a6ea344c89408a360d132c6bb61121206fa9bce53ac1)))) (k 7 14 0xa5236bb17594a66a307163e6a4294a42d3326660d9545b38b71831b4e73e42d654a533baac4478b15c8ca4ea1260cf41d48f46d464ee529ea6669c4c908ad5895585a5253d5544d4399846d6f6c94e94a67131472ed53a6a72b2a3699c842de53599a85895e6cb06ada286c9754d4e42bcbaa6a72b711b22db26995e84ab49885511b32a766a2629fb0a89d5c9a94e89d0cea5fd13aa853cd49d52b067abd)))))
(br 132
(br 158 (br 142 (k 0 0 0x0) (k 7 15 0x11150c67adf1b07ba6a7e5987d25583370655693a689393449d9b9132d2ea5a921ab95b16ac14fe361479ac6d4142d3315b29a6a7225cad2dc2debe0d6972defeb78952d53ec113eb389af4a38af2c4d130cbb1471675ee8f4d8da665d4d4d366ab70af4fc9f8daaea3147b0b224d6f2298822683aa54b23293544b04a3a2f391796066a54902328a7689174d430637474a8c12d4a146c466f15)) (br 155 (k 7 13 0xa3976ad5249a90b2ecb756860ca5492c50b4a8b32dc2de52a4d355d2428ba674568b5422735569a2bd25288a2635485962b5515a21a32942f0a16b292ed0bb084a4b7a5a26ad1a2b5aaa932d0af2ee3628c955ba2252c91d6c2cd522c55e488b35a97ad504ad2e5291adc2f5452da5ece68e0a330edb475e69a2f5398b94d85c6c5a8af2d47d4ac45a213aa32225bb448d44ca59366088d88a56ab15) (k 7 15 0xb72c51b09f599629516a5896ead1665bb44a49a256d745b966a495a14757d5567a66539b2c28a74ccd9a4ab56b352f45a97aa194b54c56d9ba9a86a5ca55a588d15566654d4b4ce932d1a24a542284d5a0a721a3475063696a6b15)))
(br 142
(br 152
(br 148
(k 7 15 0xab895d5d3d1b52a5c96a44d3d62b046091aa312a55d412d4c960ab450551c78cf648bb19d6f5b8ad96f4b15aada8d3d9f826caf28cbbb78a254ad462b0cd1b38ada8ca0cf5678bc6c51d6aaeaa22d4c56cd344eccf42cbb5a854dd4bd615656c98a2b4d9316a343)
(br 141
(br 139 (br 144 (k 1 1 0x143) (br 161 (k 0 0 0x0) (br 159 (k 3 5 0x4aa8c4d56badacb3d) (br 179 (k 2 3 0xa8a935b) (k 5 15 0x141ada8c13562583595715aa2a24da575545b5ada833d))))) (k 7 11 0xbfb645a982c542d9f2ec9daa230e96a1dbc3156a5d932af1825a826d5a7f0bc4f90db226c9f25cc162851ad42d4c334546ad16ac567973504cf5dd5c28d4b5a8d92267a16a4ca8d3d5d8718a8b95e8b50c92e8ef154a86cd2cbb26a4dcf58b3f))
(br 92 (k 6 15 0x182755553509eaed5a2ecd951943364cf609134f622ab86c99e859774317685c46de33c9ccf4bbb0ad4889461768744ca356a149e93d5aa345aa5424cbb608af5ba22c516ebd) (br 190 (k 5 12 0xcf3151108bcf46b1fccf2ed6a595794f55a52c9ccf58a4e5514b515444ca0fe67ad49eb14e761) (br 57 (k 4 7 0x50d0b0a71d4cf5a97a4f58b61) (br 50 (k 4 7 0x2dd110b531672a8a5a4e62b61) (k 7 15 0x13b0b53655a51d349da8eb716a69947434445e939569432ed6a2b48954911454a9b789ea16ad2f49e8ea3062ab516ac5478428aaaea7296ab44e4c18a99e5dad48aa6685976bd16a60976c50f89cab48a976b53145a4e52d27a99976b516e60c545b976bd0799eb14776111e9a89e9b285a3d6a8a8b52bc4e67b61629240a79e8fe67977615a8c144460977616296116f4d4e57a57)))))))
(br 137 (br 81 (k 7 14 0x444ad354b91128d8f6b70ad23495948fe5a816d5b33296b0a6b3d4e86092b3d8aa7c4e8d63f89d1fe668a9b2538fc27a99a75174553e4f1aa4a41ad6ad9116a7608da4b8c18aa3c5696a0ce498f743535394e8e63053b277434e652264b52a4ad305aa2833d284d12245056aad15ac132636cf272a69aa15a6a972c11b4979989d15c733559e1aad15562b0f) (br 90 (k 7 11 0x27d151d46b1822fa2ac5364608fe8aade87a9c60a7288a369708b9ed5fad91ba690f609395344b9531b12ba3a67116791b3062ac3129608b73d8c16c91b3462ad305ca7d5f4e9b25387b15b434459eb3) (br 105 (k 5 7 0x139166b7a36d92728d89545d832909f43d824ba9c9c98315) (br 108 (k 5 9 0x9aa2a5e98ac117245652b713a94ce5111864199f1b) (k 7 15 0x9f2dcbd12b6297aa70b66490a368cead08146c8f5697a5b932c314e0895c9021d652ad16ed519f2b498e629d06a922a4494e6791529d82b305bb562a5396617a56a7c4f0b636a3d0f60a2c62862b06528da5c264d52dd162dd86419662b4c5095ab899afa2e9f2ae33e3c4fdfc8ddbc45a2e4f093aba423696e8f106cf18a22d5a3bc3d829d))))) (br 144 (k 6 10 0x16ac105ab06877d1494f5823068729514afb1e176af49d9e2e6aed52da9ea922af8f57d6e152952465bd25aaa2d345dc854f56a2e457952956ac44aeaca1724fb3cbbab947c3aee306cf1b) (k 8 14 0x14769d3334f4d35427caf459363dacf1b0d557d6d526aea1943a7a7e8d88d9115cdb45c94f612235522454992a1346ce8707129e961ab4b5caf22a34b688bd34585629e46a99e8d9695b549ab8d52c2b6d3543af94950e7e50e9e1aa8daa5150e68a95e9d2228dad42be6650d6a36b06ce28e8aa66a6b04d528a8ac6c505826aa228dd9f3e2d51516a8d9aa9d292c134f221ed1b14761d778dd2f0695067ad6362838d264552d5aa5acb495eb5a7ea730c93d04b0ad288ccd82264b9524bc932a4a746d1e42751b3552a3caa6a218a9ac6c30543c0a36b4986a0ca5b2354b09aab8aa45b6af515e48d9616ada4d98a93f2ce9faaed519e8ac6cc2d0e8b3d))))
(br 138
(br 152
(br 136 (k 6 10 0x574b52372d2377516b590b55091a44cf44fd3553d75566ba2d4af3051a2e71b5167a9516126d1a5167ac5) (br 156 (k 5 9 0x1454dc9b17a52cbb9ba8b4746c8dd648dc2c9faa33b) (br 141 (br 160 (k 4 7 0x27ebd2b644d5b33cb5abcf52d) (br 139 (k 5 11 0xaf28cc12b6b293d67ec22b787accfc51d454559d632a2a2cdc6153dacb2e9baa33b) (k 6 15 0x5e4c333d574f53f27ebcd455d0b5aeaf22f5a261ca4bcabb715ac9fa8a9dd942f67ea897f59e77592ba4f4bd574aed6e7e5bccf17b3f61a6f3512e5da6f0b))) (k 6 13 0xbd2d4bb1775d28b3d0b52f6529b855d2a5aadaaea353d1b29996a2c88d38af52db088795247d86d6c1182a3))))
(br 137 (br 98 (k 4 7 0x346529b96f27ccf8dad44a56f46d1649b04d5) (k 7 15 0x1692a5593653913ab7a365191a528bd305aa8927244844b553946f1a9a934609469c8896a964b0a369c860a25aa652369c8bd18b5a99f1bb089ccf48d5188b11b51916b56aa845193713a9bb04a3a6f1b9ea540f6b5129a6a82b5929506c2c1182a34a93350a73552529b887a8cb312d51916b52f5aa1aa1fd7cb0c3d6e0a9519a65e9867f146cf2de36d1)) (br 158 (br 155 (k 8 15 0x908d5a0e053b2428885ab553655d1b12a62c4772285414866aa5981516c2242c128c3c98230a42d5444b2444abc8541584d379282506f2b8868b577258d45b0a42888a0a433b51712a92660b12f4a56898a30abca90fab56a963ab96145d5d27654ac7418dda45056e5184d702b6d8582276c14d6422de22d914f5455f8b96e14a469421758a9b1be22515635fd3f91891a22d14cd4fa68a123626d6e51b45bf29cc353e8f39) (k 6 11 0x57d3f0d14cdaa8da8a4d09d6aa36448bd275a246d1116649b5487509574fc3549db6d7f225f04ed8551485822769a888b4ab3478da8a9528e9f95ec5a2251d1e51d3f5ba8aa7)) (br 167 (k 5 8 0x3444852d9bc441c5a2162a5a42d19b857cdd8ad505dcdd8ac1) (br 170 (k 5 8 0xada96d129a2d29bd352a5853951adc25496a8d219bc4490a6eb09612c2abad688cad2ac1) (br 104 (k 7 15 0x2be9fd356b55d610e29490e58a42d51622bd3f4a99f1b12a356431112dada9652d4a51d4112a518a3bcd3451d85575b84d93a59ac4aec848703eac48748536b512d0b21d9fc4f4fd62548b15789d4b56a59a8daa314a923cbd2dc9520cc328a309614d86126d6e69986b11615353b504fe9f91e3086491eb52953a4e54158562a38d85aa542d561a6adaa31472d4862337) (k 7 13 0x7129cbd169a6a54a3a6b1b162d54444a8b52f49d8d91a9c895518bd6aa233716e6a9822249b4a8c1588d5446421828ddb585584999c4a729a4d6362d62222d82952ae30e366a98216a57c6cc14ad2c60a9a889ab212c656c5)))))))
(br 136 (k 8 14 0x176549833d27aa30b946e5299c4c4a895a68fa14745c3dbacc5811b28da2ea7cde7a146b1966cf29e26908438eab946d210a768cdc5ccf49e946ad0cfb38688f24d186b22e67b3111b67c4e5ab529a3e94d5b68a958b513cbb1b2a28b59ccc445abc5a9165d95ea8cac5acb49a9354af1ac109b5a92e57982959e82d4c19ecde424ac8b20cc6cf4968ad4ac68a5699cb437cf516b51319eb6626c528a568d1484c596a6a2ec689e49525a62c8535958b927e5cd8d5b25454db454a5a9098226cbb5acde7a2ccc12d45996acf1165bb1626d5) (br 106 (br 137 (k 5 8 0xc113a51a542c4b74ad2471162b913a5985aacc9367b44c5) (k 7 15 0x678b5a4952d125ac51665553d608205264dd0c6723d5e8da545796a4f5762eeae8dae42ccbd5252d6885a97a609f465246d12d23d9fc939e8b35c849accc194a6653d5f17c7f12d2f8fe57ae4715d9234f43ca5a9d3058b37)) (k 8 13 0x262b746cb6a633726e28e91ad445abcbb8d8b4aa6a5226a9a66b7d345168f31237235b8b4aab8d13b45e26a7a629bd2c4996ab160cf44dd724da9e4e51b237376288dad4304b348d6b375367a50c62a36b2aa35d18b3d18aa2a374d98cd48dabe87a9e22f1b57898a8d891c451e3685236994acb75a89ba36c526285dd58208f5151b62cc69b2d135b493598966919315169a2632d2633505d2de622493791a9b3d8d85c8d15bcf5359c88dcc4529164b8859e52a3292b448b15a48da26633d08998cb582bd)))))))
  · exact (br 98
(br 140
(br 144
(br 141 (k 6 10 0xc733cc3a3cf52d0b7459866fcd4ae8c94e5be48d3161cdc30d7719f81969aaa2cac9e93d27a99ae83292295a6c48a4dbf43) (br 111 (k 7 13 0x33c91a76a7276b326c4da5664513255664f513525624ad134b53d5b89544cb72c49f5eb544cd4351d0b45e5aae92d4ec9b9a96f62e7ab914f28e9dacf2b50c51e56a1ef55e4ad5f45d4f50e5a2352d4f6eb4513d9d9262dc9f2e53685b1cc594730c91326764e65737) (br 106 (br 166 (k 7 15 0x12aa4cac1e4c11ac428fab116261182198c2e39626f4184e8f283da8608f283c88af364c71f52a0fa2c92ac12c6934f09f2dd1622d3a308df131132cc7d23582398c23c8fe429164b8c727d3a256835257699) (br 150 (k 5 6 0x343172ca99cd50b29ebf9471733b95a276b041da68e4c889cd66743) (k 7 15 0x133133566868bafe91aea9ce35ad18dcc9654ccf6aba6f351334ec54a79728b88b4e9334528ea9a6a91a7612341a92b326d13458b327cab2ec970834dd769d216c74c897176c133d238b8a4acd3744e673d097565232c4de3e883255132c5165553d48e2ebd))) (k 7 15 0x514b927ac74dc58d5551e7a21f4f4de6a51d3315da39b28b8c799cd4b7b16a9cf6866349bcf5359c93508f1bc9f598a19673b5395e29d7629ce644cb350c479f49da9d576f276a1a27530aba7932c7a6b0426e89a8f3d516765bd532bb2d4cd45a193d5153b9c967256b9a874531cc354e9a14755d3d53a674318f134de6a4dd6f2be46b7))))
(br 137
(br 102
(br 141 (k 4 9 0x147ab9575598e67d7425a8f5ba2c95b7cc3) (br 111 (k 5 11 0x11514e5696267dbc0de9f9a88aae8b24591536ca44d92661cdcc7) (br 136 (k 5 7 0x53d63535752673d13a9998f1d2b663a5299a7b2d) (br 96 (k 4 9 0x8b4cc5a53d54eae2568687a9c87adc3d956cf) (br 161 (k 2 2 0x6d266b7) (k 6 15 0xdacf1162cb0c10f1be528e93222e8f4d4f6bac388b4dd8627d0f53a66b70ab36829e9aab54d6f6b))))))
(br 108 (k 8 14 0x4e48d98d4cd5b9cae2b4cd45ea725691155c414e4798ed94326c699a728795a1ecdb7507d45e862dd379c939609314ad395253745d296fd7488820d5caed0d118ea72bad54274c11394e97b35599366388b558ab0f24eacc55b063ad50a730cc7ad9114b969528ad58d474753923a56a73695993518e9ada58214e61d1d551bf392d29cc770a51c6f2376f37e633d17a9eaaaafaa6ae88dcf66a3051b3565315) (br 96 (br 85 (k 6 13 0x33c8f43c47a9eb7a1e17d0f49a2c23eae63a1e992ae4a61ea7155476be20cb10cc5f1153b29c8b4f88329d9e8782f9175f29d6f33) (br 69 (k 5 7 0x1be47adc339beb7a9e47acc489114f53a94973566a6a7) (k 7 15 0x1729318cb1093588934e94ac718e8da5c16cb14188317d8e9da369f11b6f93299a76b70952da76a71265893e47825a2a9f24cb16f8b94dc835387d2958e6b14e95a768d9cc2fa3ab7d3e499335694a1021393e2ca0d4e23d6e7b1be2b4914793e26a5c9ab6b358b3abea7d54ad51d3913e0b06c9c9acb78ee760914ce3a56a2a2d29e9994e8ba6f3512a36a6e593d853a7c3ed7c4c94e8f22a94b7e56b3))) (br 78 (k 7 15 0x2cd6e4293237d744ca234f2868896f3345c9aa5299a6e9e94d2b5b145d112569b9fcc743c9ea22a1cce5a31a9998f2dc093507b4ee663ca1e63cb6ea0c75999ed52e57d2eeadccd3d46d379c8489379aacca1276bfa7ab726ea726a9bca62adf) (k 7 14 0x9b1664db1cab04db7c509625e956d52dc6fc6d8e790639e55d4a51b6fa5c2ce5a9eadeae92d8da528b1174cc639265389b24ca7c6b2ec1ade50e5250d3b99b7e5a8512d46d8e911aa5b82668e9599f5d8d896d3d634f55f575575548dd6463a369bd349da9a9bca5bf15)))))
(br 102
(br 83
(br 111 (k 6 9 0x8588d770dc732bc1ec5f4e8e627d1e4fd0b15f2b94a2c948e6a791e9ba4c1ee52328b720c959b93a9b) (br 136 (k 6 10 0x4f44792d9ba529ea3a4528a47494d1732476e259137a298d9ea3b493229e84fa745723eb623c9faae9e1569f9b9294de57352d2c0aea2768a2449d604c18ea7a95) (br 96 (k 6 12 0xa53f3529a9e8919a8c43e92648d244c8ecab9222ac42a7e6a2ecaba493c4509f29576358f649956399dc27d56590a7d5d2b2d89d1dd2299a2c3991e9b93a95) (br 161 (k 4 7 0xa533c7b0f62ca149923c95) (k 7 15 0x20c7f1ec3d8a6771644e8fe9f2bc48a2c9f8a6cfe8e8794554d290fe47d9cc3735a39da6643d33b98c355c959b82894a7f63c4f27c8f43e562de22cc317d1ea9d6c1ecc23bcaed65a55307b3bad2a9d36c2b7)))))
(br 149 (br 65 (br 179 (k 4 9 0x5755e67a2c67a64df4cc6fcdd4f) (k 7 15 0x565435ad1119e8b4cd4f46cdf2b22bd8256a36264cf31dbe4f182a195988a360154fabcc76f9ac4ca9e2bccf458b7446666ff5c45911a79154c9494dd579989babcb76ff24565374ca9e122c1444b745a668d9bfbb048b05164ca6613eaf2b5be37e379f)) (k 7 15 0x1358d98f474a53328e94a6c6fad6998c721e6f9dc61aae938ea87a3c61a6eb631c2f1339fa4e3fa1e6f9dc533069bd19355145b9beacd1caead66f9875bbf8ecaca5299826ec2df2baa4a5a9ac6c4dd5d11ad94714d292375b11bada6f464b5451be4a6364762260d6efe4d16e11e99add0a4c9be26b696051d88982950c123d5746ebaa79be2227761a6737)) (br 155 (br 71 (k 3 5 0xc72bcb72acc3) (br 65 (k 5 7 0x15d2227f1bcaf2ae60d3ca3ccc26c7b46d6e1b5335795adf) (k 6 15 0x5baecc71cc99aacc346cdf16e4ca368898630c99a7a2e126adb36bf95ba3adcc3274a12bcad6fa6c186a79dd761dc9f5686fa6e8e30cbf9371155d432dcdfb897c57933559865d9112654337ee26b))) (k 7 13 0x4fc9fb0c9913fae98657c6d11129274c743d1b5b94258858d157b5a55edf18f170be23eb63b9062acc728e91a3a9aa7a96a3e2215e8f2c4c76f8932bcab60d3c264d63d8df26636559571ed0b0de63d3c5690a6096f332ae48a645696e57b7d060f648a642af676ed6e5096257b7c4192b4f45d3743))))
(br 88
(k 8 14 0x26d43087a2d3395a6e22c7f47936d546ca712a53a6e09a4aa2cb33684ccb4d51379ccf5153c8772544aa2ca724d0a4dc9511a1b55a5ed1439a3647d741a90a56cd426a6b3948b7cae856a1e8f4deea576b262caea92a7da44592659a45332530f166419b65a2929a9839caea37cdb4d06da492b9acb5aa5855926648d74ab92287d349aabb2d2ba4cd0f4aa362a2ad1b4dca70cf4193e5755a9c96c419b5339eb044791b4189c9333ba78a793299a0c6b2379f60e565753337ce62733b2446b2765bacf2b42d66106992cd56c7)
(br 74
(br 108 (k 6 11 0xbea9a87dd4ab06ad9e9a5ed155d10b48dbe8dc54558c94eaba2ecd437d1158d475993655986538ab26d1b2365f2373b2853f3d) (br 96 (br 186 (k 5 15 0x29c13f7d59cb73d8ceb5a768591653d8cb19d44549f19d66a18ea53d550f) (k 7 14 0x5a54d14e59c54a6b5499a9e539332444ad664e96e57b1eba4a7024cc9143e2a4754d595ab6709d2e63b8315e5a529164c74d458d47ab8a4b031dd3b12a6e355d5985994a5b8c74d51ec694742ebb5711d51d661ef1aae8efafa19479b91d5a58d4cd4e4ce2b3d)) (br 138 (k 6 15 0x2569babca72569fa669ab8a4fd3b4c523c49234d6c211f2b4d4c7a685b9672b4cf069b90f326ea58d7529ac4a7e7adf1be990c95b8df30d5e6391e565294d6571b) (k 6 14 0x37c4c497b38b4cacdaaf5d446cb729c648c241a1edf2666fb1e8a29c584c92ea6a88e04d51e6b218164d9f0607b46d064fa23459e84fd15551ab0f326ea9d1be578df22e368881ad351b4453a91))))
(br 53
(br 158 (br 155 (k 5 10 0x1b2ad3048ad351108bdfdaa60a22bb29ea9a9a8ba4648e8a93ce49ca22a6d1c6f9331b) (br 83 (k 5 9 0x1455746f91ed94b479454277333653a4d5564d57294aa6c1) (br 77 (k 4 6 0xf27b454bd1be61932b91b349) (k 7 15 0xc746caead26cf1437af46fa8615e61d9cc711cf61bea7a76939ecbd455061ecab31d292721ecdf2f68635545b5d6cbe2b543164bb1be5f17a8aa0c6f9c52f51541d3f2237c7b0c74a4f61c97c4e5454b4d93da0e920df32b061c8df5e90cc72bb355cacc13c869a98e7719e57916559868f)))) (k 6 11 0x5351b95cb55d274b4a67155142cd824c9be9114d5751b8a94d2f4d546e5aa2d1c51e5a8a97648a8771))
(br 158 (br 39 (k 7 11 0x1472b51d15e2cd8f391375a4922cca74dc6f2d88363b049ca8e569826d14f62d6759a8622d4e9bb644cd1b4194e51e6e33c545ca6e53860a366fa0c6facc33a3d8e08bb1a0d711d4bb4766a4dc2929cde79) (br 32 (k 5 8 0x26e5caaa6726b1d1d46f982273372e4ce4e4c13a89b17260acca75da3a79) (br 25 (k 6 13 0x15d18f3909d25c8b59a869b85953b64539b2611b23d97a419b459a8650d0616d4ec1236aa9859c8cf151764ccb22cc8f29cde364c11d4bb4766a0f6c59568d97a832ed8e79) (k 8 15 0x1b4bd052228ad36aaa4097b390c497339a4b0a9add45694f9cd7456d6717cab97a3da0c8ea72b9598b32ae869b8592b54ed90df1bcaf644639569497cb928f375994f1ed291bcdf2bc56a8f373029ca6e650b31bcb737eaeb38cb434183aa3b35106568eb8d1bc5953b0485a7655e8e8daaa2f491e16722733733c542bd37418df0bccf2bd662654e2722ee6eb323ca7378b725a9cb7c9d474d91aa8d932bb4d85997267102ab8f65ea0ca29831d0fe5ba36bb6386fc55755749d304595c4751155b9aa60aed1d9a9e417adf9c93956a3a11e6714f1d0b2ad6c82e63a9ba7256acc2ca9d8219e2a0994d937265662dcc153aec51d1b37cc19b91ea19665c86fa6c8f50cb32e6726728a60c74f225)))) (k 7 13 0xb1a575d1022ba9ab04c72669a1479baa75d61d6b8d853a664ccadbf2d29a46cdf96b02baa74256df53c99256a3cce5ad513658cbb5994f56c41dfe562ba96a9ac110648b7d4f1518e8d91e4c933265ab45))))))))
(br 136
(br 150
(k 7 15 0x4b9264d96e619662dd166d2148b92990929b49172def64a5314f666c10b244a4494a725c93d4cdbe9d1c13255b2e70a614ad26ede15a5ce149b948b4ab35bce8ad4772299a620db856b5219ead429448accd653cdf4cd3d9586b2dd068d841a655629e95b7c91265174db1c4ca7ac4a52cd)
(br 142
(k 7 11 0x2672f52d6757c5a93359d824d495525394edf43d91229d82679694c4c13648955dbc275b2144bed5582484c15aae4b5860a9aab5a8b56796f4bccf6192f6fc6c5c96e16c4bdbe379ad6653d364cd4f558ab26d6ac718263a662e5bed5)
(br 106
(k 5 8 0x364c71556ca752106564451b693a45eaac10c74cd82322c12764256db33d)
(br 158
(k 7 14 0x12f2ca6a53d1763a662fb79625595271a31d33bab042ae40b0b7d23582aace40fa6847b5564455a3582308c1154608f58e0a246b04cf4ec845292e55566be92bad9355d5395f662d914d56cca46a524c9316cb34a8a72a1049524c1186ea4cf02204992e64218381365219589ba56aba7c3d9c9854c55b18d60acc9b1668b3a840ce4cd2738d3655ab5)
(br 170 (k 5 6 0xa6c84a9a5ea7ce40e58b5c53ad914f2b4896353b51) (br 154 (br 152 (k 4 5 0x2d429d1756b64569b2cd) (br 194 (k 5 8 0x32264db464b229baa2bed346c9224e4d95aab4cd) (br 182 (k 4 11 0x366564d95a4cd13691449c995912846ca72c9) (br 200 (k 3 5 0x66d1d7113a90b24ad) (br 206 (k 4 7 0x2923656a294cf649429d534ad) (k 7 15 0x2d4c1302ba94f33e726c96a2257d648b550a7454539959794d912a7d34124594a4d995936a7b346693aa8a72ad175544c92269ac699bcd29a50afa524d96695bc1064df4a14ea9a569692859bb51495a69a4e5815a4d9be94d33ca56695ba9)))))) (k 5 7 0x4cf1a90d244cde45b65699a43691494c6564d95b29)))))))
(br 138
(br 106 (k 6 13 0x276aba5f2b58c9f51c4b7824d48dd49422a6a6a3b7d1e4a1bc92f51e7a2653d13a790828dc2ce49eb0a4c979286724e5b36927a5e93ad291ab48a3a3ad9c8c84bc98e26caccac9be15be5ce6729) (br 141 (k 6 14 0x4c8faab274c125c9b27c4d91d4ad56b50ab5ad749789b2ac934c89b4bcab5ab1c4da569e9354ed374f93724d8edf28e55b3c6f95f4dd474e49119d1e2f4a62d539324bec3) (br 111 (k 8 12 0x21e4d5233b1599a899cd672c5a744e4d9a789ca94b729eabadeb39db1c958bad45574c6769ccdcbaab645ad69c8aea6c894f54f30e775312d4d53962d3a1369eced8e4d5554b6a69bd3424569325394c66e14e61a2c09cc95396e9ba98529425a96e9b63cbcab896acc9326d8e324bece53b1d2764e444cbd37c2b2e272a8cdd4d55c358fe5654f3b272a6a6aabd6d364c5372769bcbcb4ab6acce49bab6b1aab4d0faacd5e5729) (k 8 15 0x6396a4e9037d13b99262a6a5b534dc958b529cc787922418b5364959564db1d3209b4c8de99b1c58a52cd3388322d29389293d85aaaccf274c742cbc478de8798e5653ab1aa2544c74dc4cd5db4b2aa9ca65e275635452fbf8cd4f49727499b1eea13d55e2d536657db58c72d42d4c7626f2aacad3da684b70ab514c206529aa5e9b9b32b4f499b1e72b728ea99318e92b9489ed65515e4bcabb29a698f2535f5bd0f2f2aed371215d2d51ea793eb316ab733efe43d2929e9ed36ea4c55951d53536d62fe87994cf0836397955aa69bd3c4cd5729e529bcad3d9c844dbc9d106c754d3711751041a9a6f394a65ec1))))
(br 148 (br 142 (k 7 15 0x63c33662449662d52d388c73373ab7049a5ab531d6f4d2f299a2f430b35bce46692e4e8cdaba869c9334bd434e5b2ad0ab4c4cf5a9b22d58f1b16e5c9664ea9a205494c55a5a531535361226c94da525f8bc292f1633ed5e562f67adf16ea388bacdb2d50b333c9f22ca737d339584f9668b126df45d12292a3874450895995653a0485568b50b4df45c49a5e599be8bb1e7ac1) (k 6 11 0x37cc11829ca3626dbf35139608b533423c9fb4b06ae2d69a20d394adbe5fd6f33cc337e373d15520cc943dbea6a372d08f14c9f6099e26dbe99a2ed5)) (br 150 (k 6 11 0x2feb5a36a6d453511b9daeaa69ab654cc9ba573d0459369f20cc96fc5c4495aa791b4c498ce6ca23749325694e6b6214991be8bb054d1be66a6cad29b2b34a29d3ea215a95cc6671d) (br 152 (k 7 12 0xa6dbe8e8dcf4a6a373525e5a551484d92aea1b7c4495ac1b789caaefa4e45cd8544a56695399eb0460a725eb64b55c89f43c4c90adf4bd4d27b3915651d7d45e7a4f58351f0a2992f95b058e5fcdf2a2a6cbd775bccf27c609b2a5ae6c3d5e371d) (br 142 (br 156 (k 6 13 0x20cb326c5dd87a4ada9e8b331f0ab493314f45d47a4b0b3d608ad14d3d67df4275666783d1e582d51725598e67adac28911e4c92d566a68b52b583990c133e8ebb95b306cf1b) (br 144 (k 6 10 0x28f3d4ed3327b432de63d349a8b326c9f2f58e30572df099a775750d4dccadca48428f2c11fd7213daaacdb2d515150d3da692e2dc9f31cdf6099f1b) (k 8 15 0x4ac8da5e3059b8d1bea695b53cdfab89ba18cf97d7499afe4eeae526862dec133e5e8d829d82bbab6d9326da6248dd6ccf9ea9b511b29eada2b68d33d952b72b4d4b791b6f99e97a9b3da4993811b2535434beba33c67a369addd5b536a3792c6ab92b684cf5dc9ed0c95adf5708d6099f2f536a3711825553dd694753533cc955b88ad9a8ada5630ea7d5cdf5351b9ea5e9ab049792f5752bab8c18db648d9575367a9da6a22e5eb5135b7afa63b369369))) (k 7 14 0x29a2defe4dd4d9594d182a698667c6c4fadd3731ebfa9e67d4e8f3d06099f9111769a3aa61496468ec14cd3d274dfa6b549ea6e184aea7ac12448b27445982d96ad54555399ec5c4598e61a3646d6d2f54d3294d4d8df3254d28f3917aa6b22d5a794d3251b4486aae4893667b35))))))))
(br 92
(br 140
(br 106 (k 8 13 0xb2a27354745e9024dcf42531d2f48da2a148ea7a555652c4ada461478da7cf4fa4f4b144c358f2b327e474f2a36f88ea7ab34dd2b0f251c4e6627f3d4753544e2ed904cc4c67a169528e3a46851c76da28eca1b25dc756d5666a06facc8fa490c5d93e2563b359eb045db1aba90a19ec136545468da9a85dd0d4f4dd13176679b38d0bb5992e67a46b12aa12aea4f84d5dcd49b9e9455553d5ec84b3a9e4853da1a6e2bd212c656898bb34d213048515b59afe89a6e618b859ac45591a4bb3c95c2dbe1d44d29443a26519626d2428990bbb85ab0b0490a15332d) (br 142 (br 94 (k 4 8 0x6c95a5b8d99cd9c6ca5a9cc4c952733d) (br 74 (k 6 14 0x30b6744d3510b6f987754eb0437cad4d5826114394a16851e44ed2b4e99e85e642b685a529edd5838d5a44f4215bf99184794453b45) (k 7 15 0x568db3514e7d2864ea6a4d9867513a8513a1469d3a830a729d364ca08ab8a750a1b4f3671b2266a39b335608569b549286c5a7695943134ad999b2a3cd53a26a9d4b6aa0e288a5a9d13b3932836b65291829d42c4c4d6ea60ad29c8a4a768b3d06d44d3a3c860a767a8d))) (k 7 12 0x9d0d9a1b1a8db0256d339cc4c46f3ab2a722dcdf99c85590b737d3946db20e29cb7ca730d3a2369ccc56990cf42528594e850f24a50b896f879b090b9c96e37cc38d8d315e5d946649b4a4a6a33cc93693e9d099cd465214a589935295469eb055b2d)))
(br 136
(br 106 (k 5 9 0xc14b437eaab0a7ad91a62d5661fca94f8b52854f55b3c23a56b3c509669f26ca32ad6a93) (br 142 (k 7 15 0x525551f53d19ebbab66519e639b2609d4649434e549585315559e585313066615260dd5219e935575912fb554f5b2b51b23a94e33d5b3053a8510a274a73656a8d0c15452116a60a43334f53a950c12a53967aa299a7a4f551555b2ad) (k 7 15 0x1552679d272b0aaa496b4a1272c6af2b7ab699df49c8ea4d09d3a9746d12b554ead925698841aa83aaab799c8cf28cc14fd74a4a624c4eaad050d4bb08dacf29d6aa8a6628c6d2d70a5293398cb46094a5f52d2b45398e6991724cb351d9e752856b3d)))
(br 142 (br 106 (k 6 9 0x5752d07934d66ad85ba8d82d91127f1560b6b52a49f59a4c5092a2cc9f2ae6a1669927e8e076c6ad46356a99aa526cf) (br 94 (k 5 10 0xa716e8dd6c6d13655ab689099add3551d396ca5a3254f310e29cac2b3) (br 90 (k 7 15 0x2cd1f2927c4fcf44e5214a5824867a9d1fc6349d2625769290ca490a6b3d60992a723646c790d443988da11eab24c478eea313d40a9d822629eb049d4b92b4bca337d66d92d290a92b093d9c861a728f31c8d90e9729c9f25eab2ce6a4e5432cd1bc788f11ec327ad2aacb3a399218db0b04a1a72ad46d26cf) (br 74 (k 6 14 0x19e51b04932b637d1b679661334f6c294a82a495150549ccd5585282c2a7b75149308837d60a429d) (br 70 (k 3 4 0x9d1b224d3a8512675) (k 8 15 0x364b08d9c296156a7433d334e9f4608c12a59e698a36c89ea92b0932b31356f93256b3c145859aa7ac14e9d43666a51952648b725e6fac21f67256983354e91496992585494f4969d53b651514b6c23886cd752d5682054e4793e23c9f49906c11be418fecf34c51b640eca35cdaf60b26366eead99e9d3ad54548da9686d22414edf5b9264c93eb325e8db3d3a650c128c9737cd35386d2a59e46d55195b21ec638ee9714e61926cf049d542a968931eb053a85)))))) (k 6 10 0x1311f460a369d1828d9bf3d252678b5555411f5859a929364519b2b1175636fa51cdf45cea9db3e7ad521e6fa3622e49cf4b16acb437d1b9aa629e9aabd))))
(br 138
(br 140 (k 8 14 0x53ca35ad575bc518a34ea7a96a3c9f09d9593ec6ae2b1b7c51d826199e64a346548db08c134d954f69a304c9366ae30546bd11e37869a75be4f8df5eadc53d6151d574e89f33d5663a6e46ce45554731d375196ea5059225466995b35eafad290a66b3dac9aa5290d3557a394f2d747b184de9b3b4a4a6d1d579585c5992f6fb4f29f5713e67d1c33e8f4d09f3e93ac697b41052d3cbd3eb6a50b0a32cd672d5) (br 152 (k 6 14 0x14b4d4b1aeb474dc9f13747dfcc2b2e9b94747535b0dbc5e8c72d5820d320d4b3d2d48d475374c88b26d472f17a9793e52adc2d58e94a6edf1474bec251d1dbea6f39) (br 158 (k 8 15 0x12f3553926a27e82aca129cde4a08d5338d95a63a1a53e84e448485aa3c4f17cdf45935be8b1274bd5bd840f6cf19e23a832f6a84eb1ccf2f5465b92b4e5be2d4974fa84a69321d4b5608a0a5eb0b648d2644fa8f596aa72116d5264a3509646a8a513260b56f223a97b64a956509c8ac218e5a952d5274b737d42652b24c8d2b491d9ca122f4b56c8b734cd92b2a0b54bd509c42052160860cbc8f5483ca5ac1364b737d7a23a9d46855b4cc7528a0e244cd2fa0b64a0de427e836928f596aa2495a3a33cce474e23d94725f2b4749ba7d8213ec12f4d933d464bc8f27d6e4ac9f475be95) (k 8 14 0x31cd91b29911ad5afe97b04979124da8cb08ca95936b70a544ad22d5326ca12df23a505292f5be5189d2f4955b84e91adf28c6993e6cadcbd2f6adad65594d4749a31cb5364fa2a48d364cad5b086f9332b19e51952698d96a8a35a8df28d2a5ed873a2564fb7c34d3a52adc8e93ed5c885eb7ca3264574a9365aa2d4912dca34e8df2dca34a97b61bc894b7c4e92ab727233cd34e91a2bab52a4d96a92a33d4634cd52549f5bd86daa1))))
(br 142
(br 106 (k 8 14 0x4ca9654b04bece43e8e32127a2754227254a755a3049ca752d8cccc8c8c122cbca74a999a2428299abe5593e97a768e4ccdf5b89f37d27290ad26549143394e850da5521a64eab4518934ea856a2de99a52ad4665a52642cf182635754e58533d691414cd6e9da92b4a267a5555d505110b3392d29ccf4b19474d4b769d255a50497a7abcce467ac749508bacf52b444a7ad6ada8e30575aaa52a0a7b331436922e50dbf630bda79be67ce632d9) (br 94 (k 5 7 0x37c8f2ac8ca7250a744a4954d5828904eb7d2f11eadb7832992ad46652d9) (br 86 (br 64 (k 4 8 0x2db049509f17d829d2dcd33244796e4499293) (br 85 (k 4 6 0x8b126b5252d32dc13c3725f6f5ab3cc3) (k 7 15 0x33c27c27a52b7b367b33eb7d6c9ca6aa3cecbf9be97cad9e14ba1a7288a5ecf6c96e37cb56186729645b7c94a7cc360a743053a2a5261293da569334cb76c8a306120d465a9224b0ac9d96d5b4acb79ed9e8f))) (k 7 12 0xd94e4754d46ca249a9294d67a3ab0433dbe5b87588a721133526a710fa7560c6433cb751a8431ccf348f2549696c92924c9b3666233cd924cb22227d264ca50ad43254e2ad296787922488aa454912c1051a23334a53d60c653a95))))
(br 106 (br 144 (k 7 15 0x33e563654d4ce9e4dd54a79373513a949620ce609064c84d4ab648b9165e5294e591524fa364e29d282beac70a2a5894e5292c69a31aae8aa96ac52964471b487928ca92759f3d2725e94f57c9f4269a29a9d9e8df998c137d260f6a312a9d678bd4d4c2cf5b319) (br 132 (k 7 15 0x554b158caaaba93d1cd92823289d3656ab4b229485accd299692dae8998f749a694d4bd295770a4b453e5b335bd4709d5497b29574d9b085aca5470a36796f3325253e66d9aaab456ac22de4fca533aaa544789d28d3e53d675a56f49c34e72b7a4f47678a3b3caaa8f4f25ac722cc1999334ecb1ad2bacd5b319) (k 8 13 0x274a930456a92a3ce456ccc2ab354e55ad912a268b2449294cd2b296a3a9f39ad85a95b392a42fafad9678d9224cfc2cf45aa669ecb4638a167a669e8ea49836a8cc734e5a1179ab3c31cbda7a2f3315a99d553d29aa38a331d4767a845197a31a6d6998e208df31ce32d4e93904fa76aa9cccc2747527e67472aa4ea56a3ca49ca7a96ac5824e49cdf49cdb4679a651ab44e87abd12b4ea7233ca3569395ecd4a38cf5a55a9ccf5b319))) (br 94 (k 6 11 0x27c6096e97d1d391b258a9aad133ada9b610963050951851b2b5d1b248d8ec22ae723046f95a98b65094e67a4f529a6c6429b294f6332d13953632988892c495d35319ea5b21) (br 90 (k 6 11 0x4ea86ad13ec113756cbc4a55b390c331d4251eaa275614cd5a2b5b233ca73666236575575339ec4488888b3c204c184a755a4f69229ce298cb49a9b298a923252b21) (k 6 15 0x4a49109a9129d23d4626a6d4a5176991728d22cf2dcc930c1bf359496232a7ac10d33265267867ca56b5c53b1934daa9332ad372ab299ac24a518628d9e9993333cc93a8933294b11))))))))
  · exact (br 98
(br 102
(br 136 (br 82 (k 5 9 0x31c558e64f93a8d98e7b29a8b8ea55a3c47a1e4955f4cc8b1d53e1a34d1d646b7) (br 54 (k 6 12 0x27f750a9bad6c9fda4b496353e6a46f4ac28ab29e989a2a71f4952a6eb4d54494af256c6fc8e9ed2aa24fd85c0823cb7309728d98a273d24653e9a228bb25) (br 145 (k 6 14 0x4318f715a5510a9b0ad2c49a24ad14a2e3463a8b851632b4bb35e8aa88a735cf77d5d49b94da7a624a68b3d18e5cc746892b25) (br 152 (k 5 8 0x3da9a2acb98e9d45c9746169a8ea8a29d1737cb99a8ad688ab2455251) (br 159 (k 5 10 0xab2345d18655d3c2dd3a5c9569f1ae58d7749c9b4acd74f8ab49cc34acd72e8a726cd74ae9e7b) (k 6 15 0x99d15275444fa9f3d4951d2368ba869ea5692a9e42d2b5163a93d34a3a86a891750d4fa6a3a95a4e92e846fade8d92b53e9b9311d49e9b8529ea8a4a8e9752751b1ccc7a6ddc49e9b69)))))) (br 82 (k 6 12 0x45aac187374ac4ea9cd7a6a3ab713526c432756e8f14e68849aac655691f432a28e9512455a4788f245219ac942f92515aa74f898cd46931d1f1b) (k 8 15 0x850775392a4e95256a444115a6b97e618912b56e55b44186b79a8910c2208ad2892290cd5be1be61cd6360be9193e3e912b7254bb2ac46c576faa42ae6228855b448b23d6194ab69a750732acc3274c7a684eadc9f13a32a9c90ae5be29a6d4c4891ee8637d1e18699cc44d95634b4429cc32769a8aa45612c2a89a29da26df1bf4323e52023d36b76893f1ec8f5388f619bf4d14d6f9a2b5d1498c544fc7b23d4e619bf358da34348ea4c49fa6291922d15b89f1d4b723d31226862252318491b45316f84e8d2d1245232264b1d)))
(br 137
(br 138 (k 6 10 0x1474e553245312726fdc49595a53d33a3abea9b546aaa637d7a56b24525456fa362f673351829297a568c1496bb29) (br 154 (k 7 12 0xb4b546ace4df0b91737759ad38116f5a64a9c939b8a36911171b489ad93d5291d1b4ad4f5665f51db4c442949b2e5aa9c8b96f8ad2751dd08b4a5f02a10bd27566a294a9eb0b2123a37ca75c91d2f9ae274ad0f28d488495563aa774f57d0f52b048b9be6091788a3731) (br 142 (k 8 15 0x31a4da3d4f5bd5f16e6398635539446d28924a9ca2250c99b7d39446eec28ad2beb74e511ada5c569694f492a7acea73514089ca04adb88c20c25cc95392b52268892d7c752ae22b304ec95395b850aac8f568752ae2215711285aaa50db949aa0f494a4aaaa75a52735dbb95d4e7724ac6a90f1a204d116852b544e8bf39aacb22dca52ad8e2ac94d74398aa2f9226ba050ac106890aaed0d6b569be60a225f67331) (br 146 (k 6 11 0x13b13d9d95ad5165515554f676a99aabd324caa7a1cd2eb4951244d14f5665f55d2b53d35583290a52b569a2a7b11) (k 7 15 0xbe93a31c455f54c52c5d3b15b2cd31be95b291be56a3650982409472b4d728f318893152cf44f53157d5345efa94929b8af448a5268a223249caf566528d12552128e64a528daf662b493b22287a8e9dcc44e662bd4a4c0a43855a67b651119e8c35153394d5451e8a94d74182b8d56762668dced3d5a521526bea98aad3d33a3a528b8444b9adad33d29521b2826eb71161569484a12968ad5)))))
(br 109
(br 95 (k 6 8 0x11b4fca72629dd1515152538c74a48f488e71d1aa48e3a4e4df4448f98a4e9b079245424a97a5494ec3) (br 83 (k 6 12 0x5b9be37e769b07d2448fa28a68d192a6c91949571d08f3d93e1e976489234c63ab90434d56f4fc9b27d6ea78a7a4a309a2ab46c9f5691ea52225ba369b94da791ec3) (br 155 (k 6 13 0x112df4945b936b7a76b191e9fa949d9bf4f09b5e85eb7d4f45e6a8a9153051b52cc499aba17adf9aa4ab9266a7c9c5b91ec3) (br 161 (k 6 12 0x52ddc2962e689bf63047a963b4f14b3108f52cec52c9c42d219288f8ba666fae4689be10ac6c751e11f1daeaaa222c746c8fa6a6a9113f57d4f42e4a23da22626529a9aa45be9b) (br 77 (br 179 (k 5 9 0x4e46aa4b3b54d0b43d4748c3d8b91ddbe4c51f4f) (br 185 (k 4 6 0x58cdf27f4f51d0b125a796f23) (k 7 15 0x216b764e7eafa1e5f09fced7743cbedf1dc9da168f0ad444f6354b9495114788eaa4ad6fd3ca7aba6194f6f92a5cebc9390f9da4628e7b276dfa7e8c6a93f1bd2343d0b5b9bea791f8b13b48e4a4448f619a24fd634d5114c5775356f42d0f13f9da17476f85c957114e5251163e8ded528e9d9865cb7e9f7f))) (k 5 12 0xdf5e8d23a9025093e912ac2447d4f95269956b91a663a94c3))))))
(br 144
(br 106 (k 5 8 0x24a6fcec8aa4649517a6a4ea5145555355c5235ea7ab9) (br 96 (k 4 6 0xb922aa51b927693e8468a9eaee254b4d) (k 7 15 0x2f44ed4b4d32447cd44f4a2b12bd556cab0a2aa1a4a35d7f2fd3750d259a8a524b4512b53cc5271125093a52b5cc3a68c324a9b64adc9e93b5169a2fe4614a91cf5354de631b29a9aa625e85eabb354953d5c572df)))
(br 95
(br 97 (k 7 14 0xa6ac32913b354f4a2a531d1a24891d5b87e474922e8732989d284ab33c949a93b27f354756e55ce45e93d949814c53d9a93533c6c5994eb59568d89d26ca75b8a6324d72e8b3122a92accf110ab44849c9511255668aa3c17a4996e50c8c4dcc4b3a28bd8a911245319aa7a4963adf) (br 107 (k 6 14 0x11e8b60a368888342a7c8593ab7053444b723d3e9308b2468ac956e11f2553d3e9b16e6088f49a848897aa92364eab4bb) (br 72 (k 6 11 0x5364a68adc67192df16e40a3c10d0a338b348d6e5688d10b2931d82478c723d131d10a9ca226095a8d84daf58e2548347cc4447062b51ba29113264a475293272327) (k 7 15 0x23c859294e1d5be81544a2a845b91e6fb442dcc9538b72f53968a9e8891e6fcc444531305064464a2694e0812851192aba6fa245bc8c545113464a34692b34d84fca440982d531c2dcdf48d43ab97a53a6cbe48c2dcbe3ea4644a04478a74dc444795731344d227ca929c59a5691a6ce71d2222ed8268892c444eadc928a63eb553727))))
(br 158
(br 74
(k 5 9 0x8b97a30676a5136609bf3149c639a6559764452537d66236bb51e6e4dae4c3)
(br 46 (k 7 13 0x10f6890f60aa234cec889a22cc4e93555a9d4552c74156a9a37351bd4b3106f31c6952c9c31d065b9a65585297a6b13e7b2a292cec22aad660e6a7a768331a9aa7c528f54e58d474e66eb90a6c74b737d634e5668785bc754f23d0f538a6ce66ec31824456b4589d2e5453d87bbd943534ad494d330e7611e0f85e1f89e2fa9d3f0512a543538fa92a7cd330e36d7) (br 39 (k 6 11 0x9c9ac5989fd3e8653d4e39c7434637a954eadcc49bc9cc5a6239a8a17b5b4c569a793793ae41e56653b0c428c322cbb46cd6d7) (br 32 (k 6 14 0x2e5365994f1d24a6f9826ac3c6a982bb23642982d71862acbd2ec8ea1e4f9765ee44619766fd6c309beb94d8a526cc35388537cd53056646d11214b9305ae35cbb4e66e6b) (br 25 (k 6 10 0x5eae430525539663798ea5236c335c27d665390a1aa88acca74dd4a444d53048f46cdf5c860dad3b2ed1b6b9866b) (br 18 (k 6 12 0x47545155311a4469cc98af47d1aa4c55a60a36a524a6fa36c3136514b94750ad709d8e6a722253acd37528b34dca726b3f43c8f37d7246cd537d3623cdf6191129452ab49b46dae6b) (br 11 (k 7 14 0x204bd1f440a628d982a51be8db0c13abd42b5c9194323ca711f4f1ce3a166a59d860a96622964e286c1a7e91c746a9bf3b27694a472714e6fcc53629c60acd3723cdf5c88523cdf6194d4c5394451b305ae6b) (br 53 (k 7 15 0x1230bed98bd222a5a7a86478a54a54e39c744dc2e2a79aa3cc724a68acd4b3b08f46cc152cc44dd4b271855a4569bf3f48e3a205234d6761f4a6c964e23642a9cdf98a6c1ec8f4c5458888d6088f26daa49d318d89f234bd6fae434551928ad888a717c8f27e3613b9aabea560b5c14e6b9763f9ee22479bec3) (k 5 9 0xa8942409aa9b1aa5eae440a628d982a524a6fa36c30b746c8f4d840af50ad7)))))))))
(k 7 15 0x6a9be81544d106ad169a204d1444c14697aaea9446e9a6097aae8df4dcc4911aa528df45d1a4c545ae93a4c57ab90fa8d9be5156749622c31be889826a8c392e44688c2534bd5754a4891b21e8f37d11455865f525274bd57572444c198e0d27)))))))
(br 107
(br 102
(br 141 (k 7 15 0x4f54d42c9f6445f88f2fccf5188f2fd365d94744cde5b54944c9ecdd174117628b9127a9aa2523116548da4d87c2f9f86fbf8be2dc7b2b48b4f8835fca3478a3ac4ad22ca567a9c324b1a6a464845ca56bda0891d5c9ecfe6a26b3f48c3267e91d9e53251364584694aa322c9b0be7e2f851a9531479110b74daf57ed1) (br 136 (k 6 12 0x1312ea47b2a94d351d1762b4a9344a22f8b92b4bb3d8a967d1448d6e5d8cf23d5a2eca333d7233d632505da9d4145c8b988be3d99e9fcd42b47b2dcca22ca92dd1ea5) (br 146 (k 6 10 0x7d2e49d1a23688f5362a67ac49491ea29411c4d15c90a50c745194e3d9155b89d1955ac913e5887b455365d91547af45b9462dd53328b74e89f2c4bd2dd1ea5) (br 91 (k 7 15 0x23a854545dab42ed2b5391526e8aa24ada0852a633722aa2ca48f68d3462d362d8f685937959779d123a2a2a2fd5f4a453a7444a3e9b9313f9d868a2c9bc5a165d9411c49da16d129e9b89094a6c7b29b3b42da209da69473b2ed4f7f17660d29149355751d514ba898412c47d1c4478e6d1a6dd447a7e4e8a35cdaca0a2aa295d2daa4d04a7a6d84a691d535454d6629f94b43) (k 6 10 0xd113645a3c710ea2a90aaaa6a9d0da949a21c4a72fd6795a162753614eb9194a55d8cf26c5c9ec5caed4743)))))
(br 138
(k 8 15 0x1829ecdca0993254e45b88f9bd345babaa6a4a9ed145950b504fa30d1a4d67a24abaac49f91ec7d9cb8a82b18f73da6c6ca6a42bf8f2b094eb5a7a8989f9a74509fcc9a69fcdd2913d44d16c38ce69a3e4a4fc5f91a89a7ab79c8a70715896e5393f6109aa94b32c49f9e91b3714e4fca5822aea6aaa6797f4dec6a2a633d11e608e268ac467c4c2c64a68986bf8daf45187d515315fa264954d272a6a4b3713751d2b57d63a6e644de9ab5a4b8b29a9ad84b19a74524aa69832947868b056b514ae8db254e4ca26c54a6a929a375282929a2234934914ebca4a689b636ad)
(br 142
(br 94 (k 5 10 0x1023e97238a145cab49ea5256d35391af10d7e89adc9e8f289a52c1) (br 82 (k 7 13 0x4f4812dcbb93642a6aa344c4f4a344d825ba3c30c59a6acf5191e6489acf447c4c1acb246a8c7d608753056e9d2169581b70ab890254cf47944ca3428bb1459da57131773d218a3a571342cb4cf66ab9) (k 8 15 0x344a34f51311669a8a5b9368f08b50ca34f49b4fb22494ca47ca42fc548d685498baa8b352154669ae453972093abafcabc4c40a4b3d60892a2735125609648526d460a33ab051e28c8727ccf0a360b2469568389823f0b49d8f2899d5712aec9a7e60ca56e2764da8c85873346564dafc9f9373d14e3dad713a1833f6f92afc92a8d3d253755543070aaeae254a142caba549a345a68a320cd32cc4b28a6b6ac9eb567b0a34399e4ed13a2a2c9b16660ded0b0d285ae6729d)))
(br 94
(br 154
(k 6 14 0x61a7f1b173252b4154892524111b4df125686b40a9582b8a8246cb998cf446d259eac4bba9a69892a673b42cbb5b9414dd2530e365dd234c4891c5832122e9c91792a8651cbf33e3713)
(br 162 (k 5 11 0x1393171b4a42437d1669fa47411634d428bf485135b89ea42a514acf4795f569293266725) (br 166 (k 7 13 0xf6a54dca088598a42242a568adc2147d52a62c6962c114a552b45bd1e4e4a564637952d29c9378d88a988aa56d94a7aff552a2caabab48b327c7d2b57e5ad5d5452358929085275a2a0e65519e84d9628f5851b2749d9c64325) (br 146 (br 148 (k 4 6 0x8f11e56afc9dac53d2bb13) (br 160 (k 6 10 0x17e89b3230642852469399e2468523cb75ca745c8cf3064233e263d0cc9648554d5157f0a56a473d) (br 145 (k 3 5 0x15abf276b14f4c9) (br 133 (k 4 8 0x26d6153e76a1c84aeac4bf) (k 6 15 0x27ea1dad7b2ec4fd5fbc867c85132c4bf2735f3234353eca55d534fec2b4aaa61453f13699ecec48676c9))))) (k 6 13 0x2d298a4685636764d976b5adca19434eaa69ba52c12aeaaa8e4eea630e464c6829489199ea7504c3b2c6c99889a0cb157e8e8baab39)))))
(br 78 (br 82 (br 100 (k 4 8 0x7727d82591f49b29cc3) (k 7 15 0xa32c5131399da1617258c84b2aded1206836d1624095f33d0fa0a469fcf485d74a0a160d12e54f90cec204c19daab81545171825c962175a240d06dba108bc84a34f582488c12dd0214689a7ac118247b3cb30d13050aa4aeeb92de8217990a733b242a2a734158df4619665b9738915d0b33d5d513609865995f5b89a4853d2c4c35ccd428cd1608a32c59e5396e29d8628c7b598b1304fb4d)) (k 6 12 0x14da48daae9a22e5139a9d53d29a1f4b9516928b8de0fb655078224c9b36945154b9688912e66ab12baa4a6ac9)) (br 86 (k 7 11 0x344753249a9a2136938ee922c4db1b088d1529ae860ca5a24a5139a93534636091d8b033544513163293699444489a95292c5820da9322d7e5ba3c296768d889cad0b49852a8cf6368752946d5d8b144da6b9) (k 7 15 0x53e429cced1715743d1757d3953d5590a27354449098258aea237212e4b142b3a226badf423ccfbcadf4511b90a16826486d889f48ba165162244523c4afa64a6b5d13bc2ad29198106d0d4b940962c130b219a88f27d3f48ccf8895f43d7533d23a0cf49e9461753f33c9f8d849d4f5947d90a7a51962c130c1764258add1f4d)))))))
(br 104
(br 138
(k 8 13 0x5697e13147956ad58a6c5683aacaad948ada0c4c58b0c569464a9523eb16aa82e88f29e9aad0b723e9a92a0c6f91e4c6e32b24b0f588ad37c5b986b13ab349c8b7257254e49bc6c5b97d9ccc54f4d9372ad1b2374723692ca6263041f672a3618ab29ca30714d94653adc87c959abd09cc6d25282a394594c4c8db0d7a812de338fa5550f21f2517b39a09254e55d58856ce4a30fa9cb049dc96ca28291a7739276a3a471bb88122a72cd5bb799e9fcec5bca99dd3c46d392b5626da434515a479465bb369aa5)
(br 102
(br 146 (k 7 11 0x88d9d4f554a123aaa88891ca19425d53e7e162aad34bd446d25354fad9b450a9a1231d534d22dcdb5e853e8b3f56c8f889ecaa94356c7327f0f24f2ba085598ead23cb78e90f4ae22a52ce508a6af4a54a6ab23) (br 142 (k 6 12 0x6f8f6a691eab4446f91ebf30c26c8fd3adc4c5bea1929a68ab550a1e467e1ee9a2b55528647450ab1954531d23568c78885598e5d48d6ea5) (br 158 (k 6 14 0x511a4b15051117a9525288a8258dd4a39625ed142dd1b4468ea50288d3854450a2a888d1d4a59147c2941badc4214511554110a4aaf50648d4f52d5491a2258888d3d1b48d4aad2225b9bf0f) (br 170 (k 5 8 0x38ac4af543246a1ca44296e56a82274a3254355e8a9246b72b4ea53d4b4d) (k 7 15 0x111234bd11b95a462628f53f4a90a942dc69504b144495418ea29d37528a54887d115b527551b8e149d83da636d254a5958bda9e752542ea9ea556dd4889620ad1ce52909ecd3a9f3129523b1929252adbf9412f4a51c4ad488a52d6abcc53f48e8e1915ed4fa6d1d3b29b231bf4195d1411e63ab4a48d4952759552963bab0a14a56d34a325656b7c91ac699a8f1150e8b5d)))))
(br 142 (br 82 (k 7 15 0x5bc9d17d27487a311e40a8a6f27655b1c47a6c26d1e136598b3b3b1cb95688f08b4e95634d72a760a1c2dcb21dd451bcc72e5664945ca16c71bd1e23c6f1fd36a30add3d7f57c55b3c7f518ba8872cea2b188669b1cc5af5450ceb19a6b95681f53b7d5bc812e46790c358a62fa1ec7608c5c3cc717c6f5155f5bc4c1fd0f5b94650d8226d1edb) (br 94 (k 7 13 0x5cab53916e6d9362748fb797713a9b5c8b2a042fd13a895ab736d5d94c94551258996f2e5b637d3926cb75f9d459d4650db6253251557e9ed5453a5689853a8cdb4ac67afeee16e451d4554d98935669ce422d371b45) (br 70 (k 5 9 0xad1be518e24795a5bd142b4cf899b66507123d7e67982618b92dd5a75) (br 62 (k 5 12 0x154811945fa267504dd14d22a84ea524391eb32e4d32dcdb3a8c7154baad) (k 7 15 0x23cc7ae8c75c8da5d0d41764a450c72e8ca4d95431cb9928ab750ab28d66479726927250d39888b931c5cdbc2ad222acbf438a317e5191e875c88f28d865d9289126cc3182519428740a7436d234f4d218628d0e9ea053b551860d45921c8115465116222e4548db44d223c86a2a9a55b4508f37d7e11192b0ac1898679728726cb717260b6d5a75))))) (k 8 15 0x44c67a46b92aa48e8a93a27111624f51311e67a46b15cd94588b134d3495a46478db21e76174b989ca49127248a1e4ad552aa9d4f67613956cec9d6755d85a464f4a1c4cc349c6753a5954356afb3915ab3ab6a193b55090a4d134eb3aa1cae8243d2b2eb558893f49d51575451455894546e432b24355a6a944d82fe36851c54d09b44d0a1751b48c9dd354ab710a2ea26df06f14e854c54a89b050626c47a36a513f33e866fa36b91669895713568a3e15a548d4d2a6a6a4765189a3a2f455567251c55a52c12ca94aaab737d39878a72774353d2744c266a1a174f5c84fc834dafd439d9869394190d5450e829da6685aca94a272b2668590ba09534decb3928285aca287418994193c3e4abd))))
(br 92
(br 106
(br 139
(k 7 13 0x2724fa1ebd3342c68aad2b6b797727285a2df49b97e4e50f515676d2da5697a16763544d3a2d94a19633051e5090f5b567351372fd6d4ed13334bead6889b78d21913273452226de3447954cd58847c3d0a21f4f4ed139acf42cd13bb9514f545dc844d026d90f1a23c9e946b344cbf428a1304db16866a4aa1273413066b1d)
(br 111
(k 8 15 0xa0955a3a1691d3d7717e958f6334ad5f5365196611e9f43cad26cbf9ecec9ea2294c4c2b5472150f9d8bf28eaa0e35566db42b6a260a36b18baac49b0f5bd2167a89d94256cf56d234fcc1a78cdb18bf4dc33d9a46a8555183439da262f5673519e1833542d1148e9e4e4ad4ae76304a389c9448cb3218baacccf2a891d3d474dcce25d2327a4aa2654acec62a4b325ca39f93f48ccf8dd149a9b658d3f135ba8c279a093f1e467645021673f27aa39e622257692873f33d23146b3a889f25d831d)
(br 146 (br 48 (k 5 8 0x90e346d5145567e8db34a0a1e9ccf49a8daad1431d) (br 62 (k 6 11 0xbf2cccf25c3897a909025b52960d842053e47a425995a1b5455292e4331ad28da2d28a3c8b3484aa3699ab1) (br 27 (k 6 11 0x25689d9c2b57e95a275519e94d0c4d63aa123ab317763489a6c2d4d63a368b15e897568952859a45) (br 20 (k 5 10 0x272c682341584368414aa7b512a25117a66ac48eb0521) (k 7 15 0x31abb24f0f4e4b4b0aa4a8a1771a4d85a9ac744b9b43c92a44af44bab43c92a50b349390f4e67a59d5527b4323d5a2763d0346d2569cd15135e84097a3d525451b42e8db8d0b49eacee4a269b4d63a33c95c8c896694c17e519aece1376744d3d486861b49529521aa851c7566135a4c754231a4d85a9ac746d12a44af44a942cd0d623ab48a1b))))) (br 153 (br 62 (k 5 6 0x4e53f10a50e7e60d54589392f50b3d145bb86d2f50b1d) (k 8 15 0x555454f51d15b59906486568997e9ba7f41226a2aeab2ada48e7a16777152858ee545856b4e6aa8eec49da8adeaaa2eaabced414fd235167a3684a9e5455553f66871146a10bab33715066a515027928295cfc4f4a59a8dac18e9844d51ea1ace4fe8a544c18e913aa966242cd1b53d3044e545555699a86254939b8c74c2291762ed6635a6e9590628e2633491cf428d6695a271d308dc9a851d9d2b0b78799f1336cbf8e89fd143ca7f356697a10a58a6a5eaccbf4dc2dd398797e67c4e7a45)) (k 8 14 0x13526a90aeacd26a5556723d9a59d14c6a8a1266dca6ea9cc741743d599828d91bada473d0514859a1a70b51e9e30aada468da23419e885d3ca0cf6eab68ba9755a53942cf6ca0db7727a4f7329490ccc8e23697a858e91d5f4952da81102bd4844feee446c242d115890b4f0bfbb89cd0562484bd42efc899612c485a7e568a7d2eaaa9478eaca50c8f58d5a44cbf56d239e9234ed115c54919a56afaced057528e85db417a909b7415268b652ea1e99aa2b1a1690b3d1a56359951486bb8bd42c74fb6b)))))
(br 102
(br 146 (k 7 13 0x4454f1425d0bda793e5f0a4d463a1679fd0c7d6748f8894356d7ab49ec2b4ab27c7d274958884ec4541474d215a47a0cbb5897acf1112231db39413e94223a9aaf529aac8c27d2ba08611c4918ea4289) (br 141 (k 6 11 0x952525e947a0d14a0d544c48f50cea9e93f33d236f96b5052333c67d1d3f4dc5da564889423662509154f35) (br 136 (k 7 13 0x48c6d2541ec56a8f312632333c8a2feb1a8f5d1884dcfc468ea33aeb3148ccf5493148ccf4ad143695237d0a53a8b1d04eafd1323e2e4fc9fcf51309128e7e3c8712c48d2a8911290b3133c67a3d4e14644cea4f4a258cc5bf35) (br 111 (k 7 15 0x5ed0456b1223549ba90b29041aaead2ae5c4cfada17750b156945baca46149530a4248963612f66213b56d29ba97b3144ccf486862da4aa3543351611c57a2b7632753f1466a4d51b5510aba8b8a4298cd4e25893e56cf45d5454d44fd54a8d0e7e6792b918ba9d451ceb350ba852f6631d) (k 6 10 0x1ec890854c63a2826145c711f4ea042a9d179899f3551562ad09a9d41b5233a8d31d2c4c24d56708e47a1465538fab7)))))
(br 142
(br 94 (k 7 15 0x1c47d29caaa6aa2ab43e8712054eb71224e94124531079428ea9a8ca710d73a2489892285d889aafd3d44c9fa6291b6ca3568ad244716c5a164712df28a40ada0a340a465bd9c59e46bf06b5391ea1b6caea56a2eb4ad99f132d33da8848eced6a275148c94989411c68b39) (br 82 (br 109 (k 5 10 0x4c53fa1aa210ab4a127655adc23d3f27e86c10a1226c143917c7a1725) (k 6 15 0x11123cad304598287754e70a6d664812a50a4c45993b99695699a93b2ed8e29cc34945691e30a1d373d08f1fd5f33e220846131d5a2046d31d8257d3b14eab5bc4c2ce6a4f8fe63a262151e23d36a3)) (br 70 (k 6 10 0xdb1d45c48aca952850f22ead29ca269ecd49a8e260dd4a88e29a83ca9c7d88d145f8f69199e4f9362fca9618b71c48523ca153a2e9d) (br 64 (k 0 0 0x0) (br 66 (k 5 8 0x1e5911b6638da61152710e2608da549d4388b31dca93aa74c298222f41305119a9525d) (k 8 15 0x8895a1146f88b7551422a7a9d9a975552829a8454d62226b412bb51199228cf57e6a1ac453b2506b2e85bd0431244712859110eb898653953114e994c593a4943515d5a4359aab4ba6d1410791a984714466a2828891ea91e55d0d68a92851555352a4315c44d64a53c44714e84466aad0d4da691264f94627c5a479132826f91e30ae238a63750c26d5166a146df4d84d96e6fc4cbf28c28ae2488a49ac5c26e264397e54b0d3a7509d3a8ca28a9d1b4929a492974114a94e9d6ee1824e9d4651686b48a549d4690b71a4958e7d))))))
(br 146 (br 94 (br 135 (k 3 5 0x1414d44f68294c4d27) (k 7 15 0x2fc7d50c17eb7a8641a090217eb7a874148d29a896760d13725ad488db3393e5953590d544d4a2ca4514892351562a8a82ad2aab6aa28593bb2941c4848a749eb4d3fbea6b3913f1a76b294b7a093f9da46ae91394a6b2b)) (br 78 (k 5 11 0x91ac4ae92a5754f1122647aab35139a0962b6a7aae9412c6fac493d2c4c39a95d4d622a5) (k 8 15 0x6745c43ede33a2f4f0db45ca688c9c42939a08216aa9cd06fa889f451622c4afa4866b5d2229aa8249e1e9ccf421695d06923048f4a895526a248c1b42d114d7411f48f50c8b926a188e47a5562ae94f1679fa869ed7460561ae9149ea67135146de644da2695913a1aaa554793048e47a56222554528b4957460c4e5253d0f4ac1834fbab3e5fa7a8f18f21cdf47c4c272c6b053f576ea9e9334e50f53e26282c0dd513bb93d9dd0c30471504ea8894a89d566aad))) (k 7 15 0x23c6fa2f31048cc53726251d0c38ac28d8f68f6fa666194edb0ad28c9d53a2e58d336f8d39c8a54c6371314e8b9862c2796f8df504c38dc844f85112ab11c55a1514fd065693ea71f56e0852576226a71ce8ba832ae4ed5ba1c3c9f0a26d93f55946ad30ab4a7f896f889b7c33e764fe624fa9cc38d9650a2a5556733d0ad675576fa868da72c495d9488f33d391be8dc4c5891b5854798b6c6fc866b45)))))
(br 95
(br 102
(br 138
(k 7 12 0x448a22e97b4119379156116c94ad4251b7c285be51a3c9891e4c5371868f448a91444d946bd234fab7030953414c533948254a929c76419471b31d92ad0e2958712b4a14859325135526826488238a4226c21c7f5699e932ac49cac24caba7a4a99a7d421924fa85334697ad5)
(br 68
(k 7 13 0x28261c6d430951d5be5689d5b92714e61cd636c9234a6a8641a3646cc70c39aa3d43aa89f50ca93a92a6faf45e95b3d256a084869a5ea6a9d246679ccc717942e7693c6d932513a5eac69a84daf4a1cd459288a0a7c8f28c8d254c208f46d3e8b24ca35089b2b4e2d50a1cd53a0bd28d04569c437a85aa37d8f1d)
(br 103
(k 7 13 0xc30b229e6a29e36a30e21a471649428ec9454851b257f4ad2a47c444451d3491115488cd4ba23735474ea46d92ad06f4a90e479161e48b4f822cc22ca2295518713e82cc4541484714e9170b2611447d54471468591f4a35e89323a2587d4953e8b28d42d5)
(br 145
(br 54 (k 3 6 0xdf31cad46d2515ad5) (br 33 (k 5 9 0x4f5251aa8d9bea10a74969e8dab693d545ba373129aa7a2292a3b67) (br 26 (k 6 10 0xd51aaad104b3934419f4a113a4993650952711aa9acdd250a12edaa2850a27c751fcbb24d5a2a4a16f96e4fd6749e365f) (br 19 (k 5 8 0x13d49431e9e95ab75511bb1a9e8ed9c59e362b91b63cc4505aa24dbea1) (br 12 (k 6 11 0x7126caa9643891a489ac5eae2909f48d8ae63cc464a828e9aaa10a924ca7285be92a221069d124c7568ad26c49a85aa26d6e5f) (br 40 (k 6 11 0x167125389235508cb38d5aa964504bd4868aaaa7a2b5aa929f45751d4d70aaaa7a5d4fa56cc456a4a8e9aaa1) (br 80 (k 3 4 0x8d0c68b936d5) (k 5 15 0x234bda2aea2a8ea4a8ad6aaba2b4bb9ea4a7d17fab8ad3569e93d542996e8dd9c889be5696f31))))))))
(br 152 (k 7 13 0x4445d27c5155d6491a5ea7a8ee4431dbe56d3c0bda6a83994770a2228d2bb29504bda29bd27d0b5b44697b3d2841d51d5598ead9a89f53eaa51094a0c8895d33a28df2b533aeaea2b4bd9ea3a4dc9ed3d179aaaa430a91f495285be215351c47d5b89f53cc90ea649755a6d) (k 8 15 0x49455254d50d545956498c95d91c928aa428ea6aa6a5d08b24c9b2edaa3563622c932453a3551155a7c13649b7d4349445906ad4e89ab7d25222ad55899a2c5320c9b10a9312a42aedab4f12a50521aa921545aa92a6a2aa9296eab0ab4ddbe5726a9da4f1b282a8b567e5553528250925a888ddbd5190d37422ad1b354559162ea9f4dc98a6b7c8f0b247aaa228ea3eadd2512a5eb570a53492831285be5baac7331ca0aa290b56ee1919fa446ad44a1b48a0b542dd3e2ea9e6ad36b66d))))))
(br 106
(br 77 (br 147 (k 5 15 0x48c12aaaa269e9f4bd475662f8da9fa474106da094c6d9655bd3da08a18ea2325) (k 7 13 0x1952ab611b67d0fa25549aaa7a1f702b6d042c4c9224a1ca89d5b6c21fcbbbd957251359c93595889455929eb7c508a1458a60a44ad425ee54de204c92924e95640a6aa1928b7926b35a54d6fc7495a829197a28d5316636cc98ac94df9dd14446aeb7ac68dabe24d6f126df13a3cc948b5991d2346d2c6d24ac833262b13)) (br 137 (br 57 (k 5 11 0x8ea849587daa91a9a8a38e851c75399eb044ec5b4ac2dd168b8c2ab998ae21acc959931523acf) (br 52 (k 4 8 0x7d094a2d3b16cfab31666d2568d956cf) (br 47 (k 4 7 0x2dc45489459b6a11269d91622d0eb30c2ab) (k 7 15 0xb308ba2d3b16d6627295c94a36099e2b5399e8a0a76a7ab5394ae2a7d04e5162daccfab48da1162d9b67d6099f1d0444b67d11d6667d1449a36519b655904598822deaaacc9da528badec133c2f4cf56a733d27695a53153e94f10e55d275b88eb333e8a1173eacd691b4aba728bb04cf8e92c608a18a99e5994145d114f4b1a731d13b59d1436d3b56a7295c54fa55)))) (br 142 (k 7 15 0x38a22ad2048515642b049d24aa113e4e87e3391e0868b2eeaf5b0a1228a66fd0c4f93a40af4164512044f902714453a1294991eb30de638b241a8d821c5115686d85c45934218ba715c481508a0a7ca32057a7d14215b4597637d5c2e1f8ce1c4a614e866f8445665ba74ad2f45b912c114f228c7188dbb8902a13e97c4e84edc5853246d2f4813e9a44e8b322542284bda18889029d304a12f49da8cfa73) (k 5 7 0x6dd6d3750ca6a5256e2e5c54da7d5c255766d9459b93da1d04bd))))
(br 138 (k 7 10 0x37ca313f929418daf46f9464687137d6e1f5829ccc4225be4e546192df15659a3ca34a96ec3256aa99257c7958c92a37532c69bca48da73355e89ca6abd46c4c5096637d399894126f2931cfa1b65b97aab26a4a9352dcdb89a3d22ad) (br 86 (br 72 (k 6 12 0x45aac5999f1314917a5999eab23cc70d68a165559555d51489b5ac70d29d18e459a92923d0b1d17a8884d4b759ac467a3663af459a6711224c18989aaad4508555ca40de5d36a6a9d31e3b25) (br 142 (k 7 15 0xa9164ea429929d0c94ed148f31c24d1155a8a22c832ad3a1d44697a854785da158e8710a27c892ecb328d8ea28472f48d1fd56370451b4bd92a6a275450e23faad293a86a4b0fa324874e89da28419768727c8d444bd6384522cdf29c8d444bd5595414238df53a14238a768a1be8720c7f2ccbb6388d2f4755597c6393a948fa2ad2998853a74c72ae22274e269) (k 5 10 0x24e871266497a88850db432581a48da5e9f5451a62725))) (br 74 (k 4 8 0x918fa59c9492a628f22644b7c67a8d3d) (br 146 (k 7 12 0x64d046d1466fa0428837adc8740992c1103111464d50a6091ea1088e655b48cc140b0a444c19a8da710a4a6a36a44599f455a6c87b7a244d90e618cf49d2231c818e8872451d28a8e9228510a4896245388246769b19f13094a467148b0c645ad38c746a44ca72c444a1493a26b728c4499e8f20844d6e47a249a13f9da8a9b1625194ec344c4790263c74fabd) (k 8 15 0x19eadd54429469b21d391369f042902ab27e59ca4c7515be2ca536ab295156e9c8710fa46b042c882a08fb11312b5a86a697d888712855d206ea5553d2247db28b74e49cdc4a1c28871f582850c12470a14b6a4a46a44c7130eaaba911182b7dd459983293e955509d46453d1f5be27d6e0d5554f47d524a1598df4e4a6c46464459f454ec746091e4296e4ae226f90e4e6265b6ea444df9e86190e8ea7a90a26df12144d469fce42269f94ecf61c6c246628ea26b72264d14e2451d4ed134cca75ba257b35)))))))
(br 106 (br 77 (k 5 7 0x22cb729e498f645a3c1ee9e49ade6f15b24d6edf) (br 82 (k 6 13 0x185251bc9d15a8ea2c19e3b3e93547511928de23d161ad6f15ccf8bb4c165351b4953088b289621467d1148b408cf50a423927a458814463a4eaa447925878deb7) (br 67 (k 6 12 0xbd2b49c8c10cf9aa84a98e8da61042a84959d8f61ed463c91d4448f699f51716b56e9e5187eb7a1e8b0a343d166791e6f) (br 52 (k 5 8 0x146bd0f46d0714870a67a7440c74388564597a6489328d6e22e9d255a67d) (br 47 (k 6 13 0xde458f69d2ac6513aa123c20a8a9506b4e8f2609924295a4584f18479174c1214814797a1d4bd1bcd34a89d1b48522d267d) (k 7 15 0x455be379775a51516db433d3a33d7b450cf1c53a64952195461bd431d04f4e92a3791e49867a74f6458408eb3b1ac12a814e9ecc922cbd1c8958769d8d69d58c8b3043a304c91dcc715867a768ba745153da3a2e950ce3ba2e2b99ea1698288f29d24c49c3c6f11649b7d6e7d0da1bd3a5e8589063091638ab4893043a8774087b1acde9d0de45a84c90ea45a4cfa55)))))) (br 138 (k 5 8 0x3053528cdf28e9aa52ad15ac929eb794151f2a4d67a3054667af49c9415be4aa5) (k 8 15 0x1be5bd8443d636fd0c45ec255ce46096e569356f89db5a733d27251d399ed142459e5b9824d4b74449b63867ca49d8fa4db1d922ad6f27b294d49cc5d7a44494a227d26c489459ca1e95af53a2ac9db1d4557cc95bc90a833545d1152c942ad9e2ac7d4a5825b88726d114acab2dd8e34cab30c408d33d1571128c569464ad436f89ddf4ab9c92b2ae22cf4e8cf31d296480df2523d8ea18c751a234f24b0f12561d7c5592b2ad1e4ec6b51b3c244a192dbd4a37d2530481146d583e9e99f4527aab14667ca57b1d))))))))
  · exact (br 142
(br 136
(br 137
(br 107 (k 5 9 0xafd6d571ac8b2beabcacadd1ca3aaea1d14b7afe5f99e4aecf1b) (br 98 (k 7 13 0x98ad36f62c999a2c7355452fe37aee305316f97eb793197a8e63136569524b945555254c706d3921336e27509db7898d5d474be3634f2b46c66a6d8e56d69a2a64a78c329497b484ed3cb4cbcbf59839cbd7f5bcbf23cb960861aa497b4451ec6cca36b4ae33598aac2b7450a23ab54b9598b94b8df1aab33353625cb526da661492da5562a2b33057f5f) (br 104 (k 6 14 0x173250654e6ca9e9434bd3353d3d5064a9d2b6c299f4528a7d234afa9634c9b2df220ff5f152cf53e822dd1aa52bec195650d9e50d2f4cd4f515419295b33ef29e91b34cb798ad4adaee50e62cd) (k 8 15 0x56c52e145b93a428fa194c9305aa5a89d324d538c9463aaa890b5448e2be8fb310fa6f851618619fc7d0fad32a44cc45af956b7528a54c51a37c52946389f5aa64c24d557d59c979bebeacf312fa98cf4304d3aea6a40c9433c7f328fa4ad454beaa92935989d56a66ae420c4d8fe5ba94915c9312451a33d9a6496aa725ea28aad45411f64a2a292b3cc156e7a575399889ed149aa5e92a669eb544db1d66ad2dea79251f48d27ab50c63e91aad60ad21323994655d7d4f2a59e1f4a92d45b952ad599432a4b7334b54d662bf))))
(br 107 (k 7 14 0x14713685d0c1a6b529cc35dab6d3a16b91cca18bb42ccd315737d0cdaab3d5054daba4655d39a193559d439fc6c33c68d156a649821865ba3c815288f4d58a33d45316fa34d512669397e8f5689f23ca334c9e97ead2166996ea5334c55cc945c4cf9e8c59097e24d9a30c7327cb334f4e2ce9f99f3d33467c84adada5cafe372b) (br 149 (br 104 (br 141 (k 5 9 0xbf8bf5cab653ad429d6aa513d56db54696ac517e19f474f6435516aaaa6315) (k 7 15 0x1312ca82cd30c4c51533d3f5299b4b08f29cd6274f24559a5fa6c2e8f63a9213332f5285ba9475468632accf24aaa9d56a4bd3d56853ad5256689ea5ea50cf56a7ab54974eb918a0d6a52b4cd2f86695b911e50b555414f64a22acd41867a948d2b4cd5c99113a569e48d24b41e1892d5469994569e541da899a169ea832519eb920f4ec7)) (k 3 5 0xaaa045a65e9e99b35)) (br 104 (k 8 15 0x3156d62485afe31c28cd35aae662b3166a2d545cada2169d136c53364abf1455967e51682139859a6b6ae485a7f1b98d6c4d8e2628a6ccd275761617d92ab70b054a3cbf26d6a4699a56a72b931e634f17d668cd52d2f5954a31d7d628aeaf22b74a2b6cab90cd2e46523d1b56a9d6a191c5aab652eec5aae34c7949d55b2b1c19ac7c88f25a9733356c303412ef6553696536ce5765e29697e0541aadbc408ab1669d1cc973a8d2275364c84dd95550bb411375d264692e55a62df44ea7ec69a64feb74592d0c629a6a1855b1426d6a52d0cd31cd1b538c5b689fc6eb634cb701e6faaba8eace9565a1ad5555c94512356c454e95a790f45d591566dea2975515595cad41bc9b5a98b7d29691d064b3d) (k 6 9 0x515690f57d3249fa8a5aafa4fd45b4945aaa04be96bad25ea599a9e9795b55155569558bf36ceb35)))))
(br 137 (br 107 (k 5 8 0x56aea60ca4b6ce56b5145b94ebb947b78ad1cc8328d7e67acf1b) (br 104 (k 6 11 0x4a54531c34e8a9498e31d5a51ce46298e69b04b9947b7a825057eaf99f1b252a2a36df0c7a2a360abce68e9dabeb2db6522da51a1f57576632f) (br 98 (k 8 14 0x135575595a49ed24516765669e99b7c284913069e87a8e20535be94728ed36385ed3d334ed4734e8a23cdf2fd0f94ce429298adcdf94afa2dcbf2adaa2b4b76392931cd52ac539566929491608d5515474e54fb1d5cc0942d098734cc39a6b6b5563b89574f56d9c822d6457eb2a3cd55d5558251d3b556522aaababa9ddbd7d31d2998cbc2645ea6c4caacadc0939265295086fd25394a5822af6f2fcdf17b2f4d6631b) (br 86 (k 5 9 0x1494e45ba6b312524f68a34cc16395629ea3aaf411c5495b5aab3) (br 152 (k 4 6 0x1a6c74a4bd14b2aeaeb6a6abf) (k 6 15 0x1528f5b4b69f49c834c793ea94a92f4b52ae6fd04c117a719eacc4854146e7b55112a70439027d1bccf265aaa496b55d2f28cc14a56aaa9214e4a7a7349234cd5557ea1)))))) (br 107 (k 7 15 0xd194929abadd755ac56aeac12b24fccf51e931b09ddbcac9a2bf16b6557929cc3346da565655055b9acfc2b2b4aea5fcd56d42eb6b3a77178d82fead1c66a63d6b5e4d130eda2f58b1bab99d236ad28c316aebab065331) (k 7 10 0xcd2f45f99f552fe67db43fa9e9f9be46cc75167a4f4cf5fa97490b530cbd336523352f6394d37e8b21252b798e3156d6096d18ec56f8d2ab669a9c5a97abf4ae36236c534cbea3651e536d31e5e29e5adf67331))))
(br 138
(br 107
(br 155
(br 81 (br 96 (k 4 7 0x2baa6a7a1a5312455a52cd4b7) (br 141 (k 5 7 0xcd17e4fdec8d27e4fadc5262ebca4b6d22e4594e61a8335) (k 6 15 0x4f222928d11f54a4a92556dd44c4b388ac292e644a48115d8f1376f2fc3f53c4f1868fba9112dd25cc99c4689f0d4a55b9e4bb98b4cc92ac35baf94db6a6b3f))) (br 86 (k 7 13 0x182a6a728b9774ed6d57e4b7f27261182a6a728ba342c4c99c939948258c3294c53d92846ca565b0a6aa0829a2ca713d45adcb326cd38899427d1627d6e5bc9f4fd364fd255057628292a2d7f1b2c63c886338fe1115b9d4a50969eaf51610c7f304674993d1e49544da68f) (br 96 (k 6 10 0x1f54d262bd0a53e98a27d7a6114d5289f93eb757d7a9a98b3d0c5a696d53e7b1113e699865e9765b8955888b27d6a4c54a8d) (br 91 (k 7 15 0x5347d4f44f57e2794f11135b68c955eba2fc4d91eb1a69454467ab52269e962aea3426c65136d14953158931444f24e5254464289a943388f0fa47aa447a9c9f45853a2c9f2d84f94e8b3988f0de4f91e24a6f57cbf23ce76f55c674fd364a4a0d352549976cd092ced4790a6a49453b465246d615349eb4539496822730b4d662bd) (k 7 13 0x13b48d4153442cc5ba94d4a49369a3c9499266a9a7129ab2a8e192b2aaf3b2f28bcd6624d4b797f4da48b4af54d3353da08b12949b1864da3cce495793454938c6c145afa6b3d3534dab93131636295352991a234a72fc6691a4a97eb12d439916c3186d347840a948f2345494ac5334ce0d13e8da98ad490b1462a34929a262b34e311)))))
(br 137 (k 7 13 0x182a094151e6b6118a50ac60b54aa34bd315825189323cc156ca54526a2aaad3443455a60b165255ca319cd3a2ce4a28b7314d394929514d3a0c943145194eb7948bfa08c35fca72b2aaa7a9a9476f14951b3e8e5fecf1b) (br 149 (br 141 (k 6 10 0x4d97661afc9f33c446af772db3f30eb58c3ab2a5db67e30cd1c797b67d1cc79736789b2ed7e33eef35) (br 162 (k 4 7 0xaba8e9fadd4f29f3919e69a7eaba9f25) (k 8 15 0x1354e5252aa46c44a3a9a5353118c7533e223353d5666a8f0b5316225ea729295c23e22c4aca33eb24e5599a994446beb895f9a8ea162c14969a5e9cc49b1e17e90b1468a62cd1a2bd16a6689f5ec956e2f4b117b259c87d0a127cb55352a8d0b72851ac51a2bd608d14c44d53f4aa4266b149faab258886527eb18adc362c3f068995626697eb72965312b9307d345625f99a671ec1367142d4dab96e3d8ec5254baf84dd350babace98a76a3a3d5b29))) (br 158 (k 6 14 0xa3d5c99a8f114e49a867cd583abab29d89ab2ed298b5b4ee2ea0c6d4502dcd3a0941a4cec9dd65115853318b174789dab691d654d506362475927e91c468b25) (br 164 (k 6 11 0x4fcac861cd559506ae56e2e9fc6c42d178dd148dce46294a57c9499252adcc56691b4a69a2caa6c6d45162a6ac2a294d94a3d5b25) (br 167 (k 5 9 0x31485c45574e4136bd8591162941585a7250c534d3f92d14519335164a732825053fb0a8a81) (k 8 15 0x1414d54718a0e33b322a0cfd3332e9a9834b2ed6f291cc1354aa3423652c522e9faf582518b6a6662b055b610adcd67f1122e69ac69faaf454e45be76a285fcec5a94f29a596556545444a5a8a5a987352b741aba2e296336b23356b2f6b7352b252d5b6bd7d5ce6a5ce536d9fc6c9ca8217a6684dad4cab74449d8b548d363356ea307549a7691895575921a695574999645955d588726d3297aad9490b29b3345c99c8ce64a5415658b5b485a9a88ccd170b7af93e679a5bf8b2abaa6ab367b78c14a587aba2f3b478afced5b445174cc2fd4133e7699a2f992768ba46d355c4a55b586be629a6b6cfe8a19f3b2af2956cacd2d4d584aba8b314e49da9b6f2f685d04ad98a27da71714db6cfe3725)))))))
(br 137
(br 104
(k 7 15 0x56aa73924a9ca8f651332b6721a731496cb2f17d2d4c59c97d2d662bd0879829c9f460d756a1145d574996288daeab737ca4a64a34959a1a45587b690eaa10758d916609a6b5568599a698ad5915eca4baac63ca362b56343d47af92f12931d53879f4df21f8524c48a72bf33a2f4a55990fbc8b52fd42b3d7c2f4a559e256e21ecd28c9498ead28e50c6d3954897a428d9f5852a5a741)
(br 98 (br 148 (k 7 15 0x19516afa9a8a2649ab6d2565f8fa5d302609429883ea9cbf2545ba6cc1284ab2d6da8d11a6a459524a1bd8a4a632b17d0f51c692e8595ad742a5225c58140a422a646e5d3598af4ba9312e93292b34669426097f1ec92ce522ad) (k 7 13 0x13909c9328d2f67656a36c917b7d0c15f6762569ece6e2afaa65145527aa5372a9b427d90b54aa94f59e72958d55b5924acd54e4afc6e8f592b2a489b8c6afd24a7aa664c85316f8afade56992a392349305318d887afa8d2e2ad2f6733502352264d670212359325355084ad6535608326db39574accd4accf555336e264571b48aea64c912256af4acaa6648ad5ecd6632f)) (br 86 (k 7 13 0x17a91116559294ec55cd54148a84499561fd228f2da224b59acc45248f5b8c928d52285319ab34505292528d499b654894a5e4cebea0a2c6a91eafa8283252935b9f4354c125f394596a4c54a185222de9b8b56ab248f2acbd26ac74d94724c1e5164292e639f45ea9463a456e4a535324d55492f51c9ccd49893924ad5a0a946a9254c537a09f5a6b3) (br 83 (k 5 8 0x135669314697ac919a4291a60a443e89acc57a92a0c6fa721f49ca95a65b952b3) (br 80 (k 7 11 0x1aab0adc5b89b6a96a4a9527d1324e50e4d84cb4c9b156b7528b712f6996ed53e9352a52a5acf434d4a9496a6d12b4e4fa4d55d273614692b9e88d193352a52a24ac955446a459a1ab2b264369d56abf) (br 89 (br 146 (k 5 7 0x9c9933b1aa5e9a7291a621ed35eb12afd0458912648895e94ab7) (k 7 15 0x16e4d9f5396a97a2af2b51d614e6b22724d952d52d4bd9782dca96a98eb0c3d3720c87cce82282a52f4b5484c19a8b54d4e33d0b725e5bb4d35528892acd34d57b3113211f0f4ae7a518d360aae26dbe95)) (k 6 10 0x64d05351826492f37cc1aaa544be564aeaa9ccf416b554d8aaa7264ca48f5052f5bc942f4c9a0a5e5a895ca571564c9b68c94ae6b31)))))))
(br 95
(k 7 12 0x30c2dcdf26652908a2ca57acd14f6696b110990995be5d11669625a84e66ead94eb75e8bd4458a25485305112c6db310672859a2aacd1559da9ebd488b76185baf51198826e76a2a62bd4f672142d54a44cd34489a290af4c91395e8ba64a23312222f5229c992c305a6b29937c8a2e95a4869a88b358b25)
(br 146
(br 89 (k 6 9 0x2de8bb4c552dc52a72aaa573b0d15289f9833b48b145054a4d856a95396996a2944726cb75e888a94908f29b62cc44e4914fd753258a60894b156ec3) (br 86 (k 6 11 0x1494e52b15b4d852922aad066e95cec48b1442d4a62d3c0d24ca8b2914fb398ac3a7f111555ba16a7a1f4168b346fa1e97ace283371369bd3e16d28a5446da4dda542da64a58b31) (br 83 (k 6 12 0x12287adc4e54a4ab4c564c94454a574bd325294466214298a4288aed3943cc96194d1f52227e99242a54459ac5) (br 98 (br 149 (k 5 11 0x28a4869a5ea6e6a992949233b29a5e8bd9499288b0c1765234a9a5652152a22cd) (br 155 (k 4 6 0x1114e5294ec2ee5264a2331222cd) (k 6 15 0xa56349130d0f4e466a7698a2291a7e87890ced1143d234fd3d4bc1e96a64a5479222cda7891d3ee644464a1e9cd3ece9b))) (k 5 10 0x26261a76a7af54d13f9b8c741a9ecd17a9da9e9ece4136cda79870f16d66a8a66e772b)))))
(br 152 (br 182 (k 6 10 0x4e4b5584cd2b42e99a569824e4ad58d944dcb34ad692cb55528a5255864dd2b1e495da57d66c440e6756695a2eaca15a58a6c853056b29) (br 133 (k 6 13 0xb12caa514a296fa7d14f2cd2b0e622b5ac262d744daf49ba1c5e9326fa369ca44504a3c466ea7a56cd) (br 105 (k 6 13 0x2b4b12224467aa55f452d748daf44454a5ea525f17a692228d9cc46d4a889f446d4a9e852ab57d88a53a521c4bcc146d7ac3) (br 98 (k 5 7 0x694b5174568b4a649566c445a54566a7aa5252bd) (k 6 15 0x7fbfade0a566a42832b45f2449b6f89cdd51b3065f372764d95a48a1ea717a9e95ab327697d9c94a8e9da5f2b))))) (k 7 15 0x535475244aa8a4469e4a58a5eb0c5b555a389fadd1b4bcdf30ca72feb4db48dddd4594929264df9094d145790791469b6d4843c96b3d29a6f94e63d3e22cd32266adaa693731cc1516929c92f2445693297b36533b))))))
(br 106
(br 137 (k 7 15 0xc11352db41959932524a2aa5acd525368599a638d55253e961469354959ab90529164eb4ca92dcc1599392beabcaeb64a8afacd373d0d32ad9e5288b1e4699164996e519f4a50da9b59ab492ad2bb8146b749cfb252573d608ad28c7320cab67895a6641993251753d045adcfaad59afc5a6dabe95a4eaf2272beb7d4faa8c92b64a13aa515a4eace8a1a75b30aaaacd7d3067ac5) (k 4 8 0x26cad275172ac56a953d2da2ea7ab9))
(br 146
(br 98
(br 100 (k 5 8 0x954d5211374aa427d095a6a434513f4aa9a9aca4a294a89a74ad) (br 90 (k 6 12 0x45ad260a045d1d46d2b21866ba425da2a273d0996b8d34fd874d09b4bd2b43cd79f8d745b344fa1e9d1563693aad) (br 40 (k 6 10 0x1274c45369e93a630f16e4b94e26d4ad71a2229ae36ab4afa52988a534521253354e945183214fdad3e95a4869b5515a244a51324295ad1668fa36852b34d1408cd5366b69) (br 30 (k 5 8 0x1512a255a8aa52426892a9d2b4569351b4d1348954c87d3445d3adf49a935a88ad60a7f69) (k 6 15 0x5a58d4854d4d4d12b49a94d345296758d368952959a19a951b4fa23c311146d4d55a0912e4ea52921a6a526d5147d1b6adaa86d35266a5456d57225347d17463956adbea7a29)))))
(br 107 (br 86 (k 7 14 0x2945f2cccf1a29927ea8d7d3305b608ce3f90b459431fc8b5193669a3c998ea1b4d14d6be345328b8c134d1f371914faaa5a98d575452baa2df4796e55527ecca8b913223c9744c8dab528b2332ca44b9623a94a2aa328a38b27ea8d7d334989323cf6304a52ec7b518b144da6b9) (k 8 14 0x131605451463c98269ae4949722e43a3048b408aeac47944cda30497909f4aca9ea289a689722ea6b3d15d36b32516429a85d1d4b11e5a34d089a3d372aa5aae4da5149b53d3f4ad3308f4dcb9c293695a9f6d3e85ab2267a3cadab291a7ea7cdc148b3450ba1ea82d109aad5a65bae67a1b48f2daa2b469aa50c91a4b13ea6a5748b154ba3053fa689b9e87d534552eac88f33d26d4a9509b4ac8b4c865528d88f22fa2ca35a8b5295920cab496a6d28c43a9a8ba9485a56cf5889f2d422d9ea35f85a8a54a8b238a05295d89f254b12eca32d572cd)) (br 104 (k 8 15 0x4c42d662b927ecd162669b7270be378a294b4349d9f1313f16b455c931a792f938b98998722c9d4fd236685131c3d2e4a29954b7f0a1d2d334fe62334a5a2858a5eb350e4e89edc2278dc8865be8691d56a31ed3a9069a17315ca4e26cb38988b2753f48d9a44d6952e6c14d5754390ab24ac9d4a1652723d4366893a95862cf4b4bd3353d3d89cac5655d529862d55d9395d03ad29a69fad66229e43cc4a549d5a287312eaa5275234fd9b0f0a7a4e752053a95a9a153a79876d4c5456b58d57498d354a1a652a53452db3149d5b55) (k 7 15 0x13d6b55d555732b29c9108fad98e9992605d225223eb4d9e608a7a62cf1fd7b1e44e9823caf6a7df4c6d0425512bda9f555cab420572368a7d758d4f6565382095dafa6611eab21c9726cda6d92ab956ad4504b567a62cd15ac92ba90a6a26a5623caab05312cc1feba7d5698d324cf4ad9abf))))
(br 104
(br 162 (k 7 12 0x46d9aa548cb309bbea9a6b89b35d5a2cea7e5d6d50c4feca5aa46a7ab45b6b6b59168db5cb6a4e9fd1d9b3114b5f446aaac52d6633d2d246afa294ab31d1b5695b4c67a2b53a4cca0a6693ab6a55a46ba8e58d9946d5b316699f13) (br 170 (k 4 7 0x2c72b53c35cbfbf8ad53846f73814aab731) (br 174 (k 5 8 0x1615e493cc4b086798ab74305296ab8d0d6d98cf513) (k 8 15 0x11b48d3f24eac95958d27c883aabea53149bdfc62b7cbfb6cac5b4f76105fc6c9d5852995d6c24e9fcdcc7586574f03da3ca75fd4f4fe565fd0c1451a58d3352e16315bd5d565b68acd8cbf4cd4ba18792d64f310accae9a9f96d50d6553cb6a5662918b72b4b6a62899ae8d11a29113d28f448e5689a6341528cd174e2b4b5919a60db49b9825f96e56b5d4f14ead9996150f52f7215a52a0d6d25445a9f4b3111bad92998c4c4d91615f94a675b89a1f912465b55b25456a366256d3189df58a35c5f89b28dae2953136e1e2ac8f56b356b3d))))
(br 98 (br 149 (k 7 12 0x33466947325374e54fb6af298c4c46cb94dd33468afa52a3e94aba96a3cc55b8995b2e53715751d4b9895757eb7135acf46049d2b58d8993726e8da524a54798ab7139ed544a537ba87b294515a59a1558dd6d294de7b4d) (k 8 15 0x262bf564bc97d24eb522e99d166228b315469ecd13166d0d2155413e64a1f4d5a6624c6fa1368d174225165dab57e16a8bcc498d3d9a90a8735246b69514e5455b62e45d2355e9e23cbb4fcb748d579984da3cbb16750e9a4c95b50e2e9fc6d4512a549324d9864fd458bca4b8a2e94ae6633d172529221a6fa98a9e172d4df4a5ce8448a36932455a345db68649b4854c4b55685691b7d1444b94ac92d53a2b6989677d166529174ce62ad1365597e5b859ad229569392ccada945492b315a4fb6d2768a5b49d13b9507554ae2ad53c2e644a9e6db68a7a436d4296ac685aca4ab4e94f56cd6aa4a5331168d92a2d66b3115aa79b4989699aa959a2ac991474e4d790a6a35e668da945f5299c8a25aaaa56a8eb30d758d4794a72a7a668dd6c9c8d74e54b556ae297295156fa38a2ab53997cc67b13)) (br 102 (br 92 (k 6 10 0x254b54d45a84a9466793eb59acc5372620a221963319e845e6a6fcc4da254b516b3524f5d14eab67c4c45d3398855b3c67cf4b1a36bacc62745) (br 107 (k 7 15 0x12914b3744c5a92a528a919e3d94a95a2894c2eeab6823d7e956144ab0a41b28952c88fae91753c2683a89ad453d765aa544a906599a8a59e8b1106a9254cb3113626d3233cda0f69b0da3f8ce9328d1e0b136abe99cf4caad) (k 4 5 0x2eb310ad98cd4952633d))) (k 7 13 0x2e41b4aaa8e9583ab0a748d5c9127504991e33041aaa62755cab4c92ba095baa268d1b662095a1e9526f85226eb314869a655812954f236b0aa611f754acc44c6fa4c5372fa1eb99e8a2973134c499a9e98cf55ad7))))))))
  · exact (br 107
(br 140
(br 104
(br 96 (k 6 9 0x294972a4b327a89d5c679b6309419eccca0a530f13d5297a145413ec844e8ae4b53d308d6498498d67d2a71aa3) (br 81 (br 77 (k 4 8 0x16f51c269ac0da8327694c9562568c95797e7f) (k 7 15 0x5054d282a6a6e49a474f07f649520d6508c63fcec935f96f7717e568d20a2679654d5054a5496e3f927a319254e3429eafa7e3b07f4eaa29f8c95355e96a0c4ea7e96c9457a1e96c4ca38b7379d8836d894a477f10640dbc1ad0640abccf8dac45497e20d1b44d624b5233089dac463358bf2cc874e92685)) (br 78 (k 6 12 0x24ccf2cc24cb333d62569936d09b1ac7333c7b24cfe0f615b4e479673b28e91c2d2b9088f99a1eaf) (br 75 (k 5 10 0x14d126b136ca3a1e99a57210d2a2893134dbb6838a9a94a92b121e5a9e95aa9) (k 7 15 0xf68dadaa6a0c2948358a3cb789ed1cc936cfe534bd908812b4da9b15a528f29303689a6495a7f4d91e5b99e438875992933c6da8aad49aa423ca11d4935b96620c42c431347f41a947b284b30d69b06ba68ea935055e850bd1e536649265694d33d4a508b71545d4b44f68a2aab5528b)))))
(br 146
(br 100 (k 5 9 0x29240ab54d4b4490ad51a742748aa48b2194a190b3446902c1) (br 80 (k 5 8 0x1e5211849d11b24d7e5896ea32365f97a1654956b342f4a34ba36c1) (br 64 (k 5 13 0x13b565235056513a3c8c2af0ba328da3e95a91a8c243594e541666fad6b1ab698d2c67a4697ac1) (br 88 (br 81 (k 4 5 0x1b4cd0c29d33e52a367d0c2ad) (br 96 (k 3 7 0x9d2bc9f23c9325d1b) (k 6 15 0x11b3cb350647a7cad11ea50fe1f48f1fd5e9b21c2fc7d2a83eb34bf3595a930fa4995a9d25cb30fe0faa54389b1ad0621c454e9261b53d2f49d2b52ebb))) (k 4 9 0x4cca3a4a425ea7479242a50de5197a8d)))))
(br 153 (br 181 (k 6 14 0x4e58b4f5455956155cc5d6433eceab94148e7eb7d249da93b513559d6533e8e9ca5aa4a7aabab213e3595e6d966b1284c1606764f4cf36e8313) (br 171 (k 5 8 0x504a39665b4b39acac9bc2cc5967898c12c4a95c6db3b16d44e76a32dada847a4a6e45952bb) (k 7 15 0xa94ec8b24c4b92357952db2da8993522d9ba4913b0a6ebd8892b4c96d8b0d25372a576a32d2b2ab215251b6d2b42cbb113a3a92a088d2f502c1286c2b725611e51d3e924a5419be9cb2abe4ee9e5654553d6d18b5da0d1316d53e929b90689ac485a86c3932b2b2967596922dc8f28c89946859066119a8bb095f64e245196e26a85d3d3d48cc19626dd1eda53e6e899474dd674f69339))) (br 160 (k 8 13 0x55d4753d0f44c579761a94f9ecdc33ca233d422b502388cd2ccbd2fcbb448cd142a5608a328e7764a2c5090238912335826494753d0f3794c5650651e2628e6e1e4a52249ba84716691326b375689d9b6c4a37379e98446e269ba920c65e9445e88e319644e97a496093726ac130889862908454866e4f4cda497ab13c8e228c61135beb1a55d1b5ae7a5eb050244c28e40a6b371351351a1ec14493b46c2bcfe90d247144c94cdd427d) (br 62 (k 7 11 0x9ca1e1273551b0459a425f97a2b3212ae4913b2cac29aa8c5650638c3d834f0aca1f4f4a5828915e669762ecc11b8bb2149d126cd36841ced3f4dc9b2ed4615e51976176819da0e1eb1157608909469badac12269f79) (br 69 (k 7 15 0xa393b186d75116d564cd5156153d52710a314b7158552810cd28d53211466693e334a3a7a84aca26c0a9e5185b6682a4b2a3528a587a42c1061226a2908a9409211250f28d6b508a343d8294e544f54944eae584a1b4a1e256a4d5c3267695c846d43e9f8727ea2850d6557515519d829502da99a304d656cec9ddb52b4de9e584a13069a2569bd3d1b85a5379) (k 5 9 0x16d4d4a6cdc64e56b5d1c9e8ba669210dc6d58912509575ad83231070f)))))))
(br 146
(br 104 (br 96 (k 4 6 0xc51a4269e42f6165ba833917b29) (k 8 15 0x1b536b1136ad0f2932945696630a842f7451a56d2953659ad44e56ab08b52f4a190aa2a6a822d4a194a2c4d96e3a8c26784d9ac932fd21253132426133d5e912523493626d6a9710b1b73b48d419c90b21e4b07c6164941948529229b324714a4245363c99238db45942d104919ca4264a530b5aa742b8b15792315d1e5f858abcbf35864a5a9cad35f58521534afa8a52d052913bafa536d22ea2a9a94d44fe1fc9124d6ea3)) (br 100 (k 7 15 0x59afab74552c455754d0e250922cc983491226691742e936919aa68cd1c4c5a4d6451693510b556afa4eb0a228ad3149da4a5b3916a51840ab4a699471af8cd5349d2845aa8aad5baa34103fa859abeaba1bd171848b4e98b21) (br 96 (k 6 13 0x1625c42ce15492f4fa629430b08d2f5024ba373b18a8da771719a31479286ba57d0b5443cb1692284c51c48a42d515eca419b5917b395253d8598aa893ba6a2f21022a425e902794a56f41) (k 7 15 0x19a5fb6d5923657c2c1f4712b50b6db1e1feb35f0e3510ada48a12b6ba5985ad2471104dab7142c505e9e4e2b0a929c80e33b534a357a829b42cb25053932aa26289dabaccad37d0874e99a5ed654d16ea8d0428f1ebec5d420b27d544c52ba4ba852321))))
(br 137
(k 8 14 0x9aca5392c445a6b2113594e744589a5bcbf252589935f44d24324b116ac1a49499cdb411a58a865214238b06820bfa5a569dadd35909f42f512329425666a2766da251b11e8795e8b548a1305352a64251e733d14914691615455b666ca857a1f6133c6da775fa0899d25292d541648a358a7aad09ea92c12c460c84c90b745ad6af9981f65230b04b1aeb144849d4b5292c4bf519295790f2d636efe33a36af33c3261ea35485194a54c3cbf14a509472b5521034b215467f08994a4261087a2c8554912489d451ac44ad5e3f8815fa4d6e276a6abe49887ce63a90a52af12667aa58ad1)
(br 158
(k 7 13 0x15756d692469d867ad5694ee8f491529692351ca3dd45a942c8d3557a4851a8b51b494551d63b0cdc5b6be87a46a28a7983175343453345edab1c8c68a9f479ba3b395643e95f58da2a7d04a38abde4bada4bad242aed11967789584a3b1291ce66f21)
(br 164
(br 155 (br 70 (k 4 7 0x2d54f448e262b04508e25698ac9) (br 180 (k 5 11 0x2d4ad1345916a999c499abaa131457eda96aba28d1b57d2da6acad15048dac653d1796ce521) (k 8 15 0xd15049fa9e85abea0d5d2d4e496d351b0b5648ad2841b6b15a94264d75175e65213a9b2bcb320c57926db52cbf688afd758d336437f162508c94e464a72c14846a388286ff29484fa45d331f58bc10b558a764ccb564a829c8c51f642635454cd2114ab6a8aa915e9d27e8dad5a24b1172a5332d59253d414cd629c85aadd82908c14e5213e8a0a665ab24912c55a15d474cc478fa2fcb7269067f0fea3a669d24da2a3))) (k 6 10 0x6096a4fd8752e672919a2454555e9eaea66304b15ab2469d9355e9e998a92dd6a3ec841a96690aeaa597e2fcb16788dd1d572a6d2d1))
(br 167 (k 5 8 0x27255ca3ce66ed113768857cdd8ac9565410c53466f21) (br 155 (br 98 (k 5 8 0x345291179ca52b11179ca52c117b2106d174bd58a6690aa4bb) (br 86 (k 5 8 0xe36d3255125299ac54109d24db64387f184a924cb3518529fd62d1) (br 182 (k 6 11 0x2bb290bf4fe724a49cac54bbf8b718cb124c7f0fea95195752c948fa8dd355d0fb454b6d22534752d5d535454b6c22755d129519b52d15e96da6a2d1) (k 7 15 0x51d2158d514e5415145ea5ab0951194a693585484d22a47f2749328c28d3b8514665489394a50b3e865485411f54a5057925a651f585c590b6156154521c092d485412a296c6c5bea34d9d84e53a5ee14af9f68ad1)))) (k 6 10 0x1294389b5a57e2d29b24d62d11a234562c52b6b69622a4b568982334bf61266bc98ac8abb592da6098a09abf52cb1688d12fce40c2a95a5a321))))))))
(br 104
(br 142
(br 158 (k 6 10 0x1895e59113f5089b2dca95ab23492fac898e5b591525435116e548bcadd892cc50aa4626fac8942c59c85b96654ad45be44afb8ac8a86921375f2a4a3ade8313) (br 137 (br 98 (br 164 (k 2 2 0x12ccf) (k 6 15 0x14d5c55d515950d4cf15b55ef2a6979da8c729aaf1a92de0b2a4ecbd2adb56257b3099ed49452e37d194c92fb79c2894a9b7f704ab0fa57e54cfb6ce45e68aaea9b21)) (k 7 15 0x59a0de52952428d8e4bd666d97a525291dc326537fafa6c28ebeae6a5ce453d4b9ccb55d58451d25376d15e6794148529514c92825aa5b6152496a936d5986795a97acf165144e6825aa5b61272b0db4b209351e72d4992a4db5422aea2a82a4c6ca12cef2a92c22c2a0a9289a388643cbf2beb69983ea2445c84c2346909f497a84b349857d2c6f31c57a84feb7)) (k 7 13 0xa298eabd45611a9292599ebf0c7a8abaa289b2dd71c884b33eda516c32f0c9c8adb4b3722e90e4cb32948a2dfef25f5a53885bca48596ec9c8c8457d4716e3512e422bcc7304b5c19216790e0d44b33e9749)))
(br 137
(br 151
(k 8 15 0x4ed3311bb696d3e8b55685baf2b5596ba5ed145b9b624592b1d34245a95c6da169cab476d65f225ad1cb688949b7ed5a8e55d5351f2e2cca6922a15e55224cdb51c5092252aa4fe29a7d157b6a7aa15e4a394ab35b84f6fb4f51d5725a9ed4c646fa96a7bc527aa9ee45e95a5ee7a55edb952da96ca44da7a4f4cf5a4c9b69a32d267db74b4d62ce46daf6549472cebcce4b35babf6127264ac64a5794e4b1a1f7b3256e14259ded5207f6d9665bc3cc958ebf41)
(br 160
(br 84 (k 4 6 0x2c48933ca6d149127aa5) (br 91 (k 5 8 0xbd2aa8a4894aa1093272b11d55e2261e4e57e7d1be51cbd51982b3) (k 7 15 0x4dd875dd672e2b1d3c63592b1a8e11294c3c9bd8cceacf473fd7c29a569367929485ccaea8d96b5d51b1068799e3aaf45e9438d0f2ad2be9bd3499cf55e2ad3b26d931ed1b19e5f97a2cd3d2f61e55d1b4f68e4e55a2b592a34e86797e2ad5e87a6ea3a8c5355d1b638579365533257a36b1d15be31aa6ce50f32b4721ea3a958319)))
(br 148
(br 62 (k 6 11 0x36c5796a598df471b62d4a36749ba3d7c32892348fe51c57ab5265b5620ea48a85915a4512d512b70cac525656a1e645571768f19) (br 72 (k 5 9 0xa91362f54d2b56e54a8451d365496451cc94d9ac609525799ec5) (br 162 (k 6 15 0x316366d574ad2f454d8c649b69d2c6411be6797eb7a1e4b1545493a6f98e5f2ba5e95a6929aae8ad8cae6a5963af8c91bcdbb79912d539a393987abc56abac4a1e9caae87) (k 7 11 0x9b13a51952609042097cb48a9276a66794654ccf28cc120abc49b42649b6872ba96a3228ca115da9a92afb69394cd3752f7a324db2df52146af57c7f16edf6f49ca43a94d84d952c936d0e5508cd1cada6aba9685d152629b52d06d2e96aadb694d5750f2f52d2b75269))))
(br 166
(k 7 14 0x96d9d4f2ae95a3646d6f55ed65b9b629eabd6c57e251b16f579ac4364c64a7a6f492ceb7abaa7c845b4b762464e6e95d7e92625454f5375b6c233d33484314b34cd5e67e267227aa7acaa2c8414aa2adb67314b3578a3304c7a789d3051b67ce45793a8d983371ab6658d4855e2bccf8d93a2dd1b63982abcae3347)
(br 169
(k 6 12 0xc943c1477d2f4b755e328d88cd9d0f96ce49c9932116d64a734905fd4fbeacf196242f632c59c8c533e3653e6f47)
(br 175
(k 5 9 0x26f49515330c943e8a595a731464d3e5a36d6b325474ae933b5842a567232a129ec5a399321)
(br 178
(k 6 10 0x2ae55e8a59cb32cebcd3e5b19524666b633e56b36a5d9e8aa4987abce45b92bb69454ac2bd7f33ecf3955e3347)
(br 144 (k 5 10 0xb096b89a3cf4a3a74a3d74aee8451cc95b82f672abd153d5d56958e337d) (br 176 (k 0 0 0x0) (br 164 (k 5 11 0x1924654bb5d3d6f625371374e72a9e946d092b5ae9e67ade4f56f33f1347) (br 163 (k 6 15 0x16b4f53753d330b72a6ce6299e2d259d6353e8b7d6a4a2b4a4e95aa50bfdc53bb396667db4284b3296e3ad171616b6b6ad2b1e5467e263205ba8efac4d9d6d5a4b3b3d572774f99ce55d) (br 174 (k 0 0 0x0) (br 167 (br 158 (k 0 0 0x0) (k 6 15 0x23246499db6fa5f58a54ce56901f4555b502c1df6325b666529923193654dc462b02082c5b8ad325)) (k 5 10 0x1691fd7f2db0f1875a667572aeb8d14a2ad3252732d4f4b3a1f4b))))))))))))))
(br 157
(br 140 (br 77 (k 7 11 0x2bc2a4ea1d636abd1c2c68e5296e2a4a36dab417cb241862a7edb1634748eb651d5b59820d4690d1e9f390c52c65a2e8b1568c52b40aa8121c7b51db54517ea54eb246f86d5786fd342aaf49d9090e31cbf9be9d19291abd7f2b) (br 67 (k 5 11 0x20d5b9c8cf95a1e56a946f8a32b54a8116614990abe576b09731d6651b24db) (br 62 (k 5 8 0x10656a1ea3256c1242518a34856651cad9b8a3c86566d8bea47391d52b36d7eaf) (br 57 (k 6 9 0x21eaf31ca30855198e4846b1e441a92a357b16b32466d8a36486090a833254ab1afcb3a8ab685796663ac54a1ad7f2b) (k 7 15 0xb336c5eafc284755f9666d96723d3d2ccbf36c5b6d1064f566958db5fd1431cb7518b15495e9ea4228d3d4869e51c63966c92b66e03fabcc19ca0c3fb257e2ccc729b212fe56a5067acd37192bf518cf5493943d2b60921107370c52867264afc5fcac5f94663acd5e5526e28e64d3d7f4aca3cde423c841956a55f9b65f1525794743cc9a784850659abe6e15690abe5669))))) (br 155 (k 5 8 0x2bcb8a74c1193414842bd629e983978bfa498332347908c951e532b) (br 158 (k 5 7 0x29f492f2b4b2292854a94872bea22eab4d1e932b) (k 8 15 0xada6d4102dcc56da469badce4872922ce72a515f3589d5098a2bd66c9244be848d36910833ca164cabc919b75b16d2f5368596e759c84d94a50abaad84dce6da8598a9d534a0cb592bf13aaea9a2cd6717ea5b167290a834f166418832ad5e1a44969a4ea9545908a2c8529b3945294732dd7e22cab20c62952cf129628c66b97939525293e8a9149529030b438579524b98e5b957212fc929172f488929073915b60c5bc2e72bf19252a1c94cbc6457ec1a5f510a52de4a1929dc8c844868eaf947b4d25372b))))
(br 146
(br 87 (br 182 (k 4 7 0xc9064c2d6ba7ce44f69e6dacf1917f29) (k 7 15 0x14d8598aa514b8598a91064d9d9d4d9664e5715352f163294858a5c5895252950436d5ac9a891b48c91ca6324acc95bd144a58a48ea23f92b4a6324acc95b8c529a9ec2c8cc8d414be9f9509b465669b94b48d2f9590b0c997a17515048590fa0c669f8b15a42d239c891d3e1f8110ba79679b8a6a43459594f28ac5272a14ad7f77)) (k 4 6 0x534a4864a7673172325bd052f))
(br 149 (br 87 (br 177 (k 4 7 0x53d5b24ccf1269099f2f25e87ca45fa430b) (br 182 (k 5 10 0x247694bc16329b4d1491a9697894a46b12fd4b4be8a4b25e58a96cf28f3d) (br 187 (k 4 9 0xb5c2d2316748632b0a9629b195265291d14bf) (k 7 15 0xb5d4519149afacab5a430b06b574ad85d34585655ae4248632b3d1c1c6a262952a6a732f147a8a329c83e98b19584bf4e48752ca3a9f21a689bd44c54e65e6444397f1994a9345151a7a322d699c86165454d515374f65e526538b)))) (k 4 9 0xa699ebf52d3d2c46b06ba8a432f23347)) (k 7 13 0x4dc51accbf2fe91a3648cdb5e69a46e8228f0b4b53328f230ab58a4337a784ce72b5a8b3d5d52158d664e49fc8d2913ac926691d3d7eaf085d3d6b10b9bd355e94a1c9fa46272aba9b370af48e72abaa73d0afa3c6d3f1859ba7eaba37414a68a9b))))))
(br 98
(br 140 (br 137 (br 148 (k 3 5 0x2a4bd5c496ac4c1) (k 8 15 0x2d37da7ce45ae9f3d2e357514ce93a9ed24295811627d2d745a7a6f3511b9a9424d4a1429124d52d525924c93a54935525835f27aa2a36aba562ae4fced73b889d2772d64ac759182c0a9e9ad4c37cc72bca9588553246b626421f559608a2ab34f4857930430559a7ae290af27d0855894260b7e6b4d090da5399d939ad869da4c1958408af2f5424e8ab69a2cc1116609f45493a60a66d629260dad5955e6747)) (br 87 (k 7 15 0x3d5346d162bd2b4958c72c51e5997ea50b3d3e564d8a55fddc508299be8f26d62690bf509838108190849cac184814187a33a3c49afc3fa6c67a1f8b14a4997e1fd3777589f414ac08fb21166adc3e9e6fd8c99831d2152562549432b1be29b3b90a66b0d1cbb3269f592425f84baf53d29a5ea3c6fa6cbf589212c59253cb14cd5345) (br 62 (k 5 6 0x204a5584369a63f8928c2d352ac440a6aa4a42c1) (k 6 15 0x2fcad6f8a645a846d8f29908b1e5be4dc833f92eb12a454a420b1485a64e97660ced239292bb59219993d5ac9da5691c9533ac9215aec6484b10c15f96251d4d90cee9ea5)))) (br 137 (br 144 (k 7 15 0xa527da52528d2749c88e94b71bca92ac8a237e52a11428123a4e9794954291026a9542991495353db48ca2f74a26b3d534bd50ac49aa8e14b3d13b855e516474bd535494f4a5246664caa4515695263a36949468d36255fa6a4ac9) (k 8 14 0x46b1c95c3c9127667b7c2d6af37ca58784a2d846abcdb2dcbf48a2caba1e48b0abca646e51250b525c6f2a4a7a9bba228537e0ccd250af1469212d5155f49588af5096d2f258e934d4b44ed4d5246157c75224294d2646fd24a14e84e8db496993b18d49265335484896250db49925b2514746aa749acb249683c8cb6d495492852d6f892aba96da55333d5e2bda624492ae2a4a346f93292a84a4a4abce952d608af2649b284911429d15ed364833d69b89833326d5329)) (k 7 11 0x9c92263cec5293a48a844ec9da4aa211b5d5349d908715457629290ced22c90f2a28959e6b29c82cd653950820522bf52cb12e2a6a76ac963490916351a2e93b2164abc574bd5889117ab157ca44e52b90a6e4ed592b32157a52c1)))
(br 86
(br 140 (k 7 15 0xa128c5068ab18a59d942af055515352046d2755ec90e22c94929e99a8335165421b45948c94d2532cd2c4408c729562648cd21ca531caf0fa8d95ea307d51aad421d49d22c9309b6988b26d46638b685a24f7a7d0fa499a53ab126a528d257862369842746158a043094a588d243a24a39264094a9918e57b244590e4daa56713) (k 5 8 0x22cdb244c70d2a2ada28cc734c8758acc9a96e505290e24094258d2458a6694a4a5adb566c9))
(br 137
(br 80
(br 89 (br 100 (k 3 7 0xa4b2292a356d1751d) (br 140 (k 6 12 0xa0d3d5757d0f27c4ecaf2961e9cac7b513b535574de7287ac6958cf9ae7c95852d3d5b515579ca1e4e50f27e82234bd9aa04c999b4cd465b92b5255b5b490a5699e7567b596b28cb7a6aaf47) (br 148 (k 5 13 0x266a0d1c5856eaf9a69ad742c4a9b097fb509a474cba90faa2a3b9d1bf911825a9536d5e525) (k 7 15 0x9c9a6468e26b152bcada92a9257e7ca493e57d1d5d27ae0b6a4f67234c8d4c969515524d6b24e571504a9567521a649a673a2a541c88a7a72a2a97355653b15341bc8a934cb7a493b92c8437da65ba6ab1)))) (k 6 11 0x23a564a524d36468a35b9399ac8426f494f66a18c9f5bb0415c934d96e505339aadac9141daa6e648ea4fa564ad398d89328d0319))
(br 77 (k 5 8 0x588932c567190b38ca4b21244a9058c9490962a0c6566c9) (br 89 (br 146 (k 5 9 0x204c12325bd052f183292772112b8ca8297a52277194a67224c9f2956eb125a5b91ac9) (br 158 (k 5 9 0x3eadd212644bd1d6096f392a44d54d55e1eb196b61d89505574de8e5ae7319) (br 62 (k 6 13 0x11ac113b4acab5889f358b14cd870b758ce55708b305636b2b741a389327c3a8c1b699e9d294bd23502182a32ac3934c9f2349d294bd4494d234a3df4bd2765ea053319) (k 7 15 0xc921c992c4a92949697a4484ce744693385224653270215751c6bb525a51e9a65ac8c137eda0756da28a2e75855b4652f8811c46522499324d2204c93047113a5ee156d152609955e0b1a6a5a655b54b19)))) (k 6 14 0xcf1f8992aa3640b161032b141265022aa373927cfb191199cc94305414d6329491dc5a244be4a2c91a910b74e64a33b2b27d398c92948519c5ac420632c9))))
(br 102 (k 6 12 0x529b54c8fa3073e44a372b5c448c934c91a528991e4b246cfa44aec484b23ea7cb1aa22898214a6b38935bc899b0499c84b2c90711349da67b510e3be7d924a50b48cce32636b188b67c63c6d3ea1) (k 8 15 0x266592a2a0a64c928464a8c1b47d408bb28e466d88d6497a1122896edf4953a2149d31c22d3ac913a45cac9f508654da96aec9d5889927c3ea661027d2cd32bb0faa312b3eb040eada92966c92854b3b29aafafea9962b38b12faa6a853f9d8a6964b313a52a8592515774ce5657d3f59ca0c6c3eaf37f5d86fa4ab1192a1306da5042868ab4b7ec62ce9fa8ac927e99cacbfabebbac93b4ad6307524e56990cebfaec18e7d59e5659d769cac428ab6d34b2c90c9cf8c929563da89d40a869eaf)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, false), (112, true), (107, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, false), (112, true), (107, false), (104, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, false), (112, false), (132, false), (108, true), (140, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, false), (112, false), (132, false), (108, true), (140, false)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, false), (112, false), (132, false), (108, false), (136, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1.main
