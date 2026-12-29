import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1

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
    ClosedState 116 238 (0x4800081000008000000000000000000000, 0x15fc774000000000000000000000000000) ∧
    ClosedState 116 238 (0x4800081002000000000000000000000000, 0x15fc774000008000000000000000000000) ∧
    ClosedState 116 238 (0x4800081000000000000000000000000000, 0x15fc774802008000000000000000000000) ∧
    ClosedState 116 238 (0x10800081000000000000000000000000000, 0x55fc774000000000000000000000000000) ∧
    ClosedState 116 238 (0x400800081000000000000000000000000000, 0x155fc774000000000000000000000000000) ∧
    ClosedState 116 238 (0x1000800081000000000000000000000000000, 0x4155fc774000000000000000000000000000) ∧
    ClosedState 116 238 (0x800080400000000000000000000000000, 0x55fc775000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 141
(br 97 (k 7 15 0x23a5e9624c8b1b6aa22c68747163830b6d1d52a89621b24c12290af4b13268f1913a3999a23a6533456e8654a32bd116aa2f68a8a90f2ec914aa4aa703a9328bac59a8e945464d35eb44a68bd206b22768118c6d1659219a909663ac5) (br 105 (k 6 13 0x5151d0bd2e4c598a8a4f54b21ca38e8bd1ec75204a32c51d325af1705ec5e6291a3aa2af2b50bd534c998ada48cb71d4c96ba8a2f63b25051d65215e9263a9022f562d1) (br 93 (k 7 13 0x246ad0b92fe8635ce640959419922fcc52b526071335624c9ab5117f43316471713b6dd2bb1a9a9183267ed7d0c7320cb7c8e2ea7091a2ed52f4999885698b59204bda285e94c5edc44dd163adf10b5f547324b7418c52b52623aa2d44d1aee9ba8eab93f0b2de4725) (k 8 14 0xd723cadd8d471aec9ac6359cc51d7a5ba0c9ba5a52d6398c8ca1a165b88e96246d443f99f430955f9730b8b8bf2e4ad27ef219a8eaf5452b440962b50b75e932a6c55a219f1d534b115a20dab5fc2c419125c942b792a8c3f8e25692a46a325b8264955f9925b972629a33119245d7e62c7462d16169315a33466b5445515153154e24d2327d3b0fc56a6439a4651a2c9514e6ba46bd5a96d5153b28a9da0d4d2de5fb1e54d070b4748eab2a68b733e7685aa6a30bf8ea4c5654da2a6e9d90b98c8e4a132cd0c9a5a7f315149e8e6419269097e35c75be9b))))
(br 133
(br 144
(br 159 (k 5 11 0x95aaaa4c7531515792aaa5a334f14559a64a99462ed725098adf0b52e4fe34a32d1) (br 149 (k 5 9 0x15353559125ab9beb1d152d0b5346c66fcc4b1d0c67d7f5651dabaf747) (k 7 15 0x14d2f45bcdf5ed63b9a321bf6d5854f1a65f2e54949697390bdb9b36c5b3eb185e992b30bd59a2c5992651ac69f2b26a9926fd4e973109f324d7acaca262b358e8f2d4a4a3a9216aa79936f54d872b2256bab0d2cd313e3191668d8e6294c8c37cc64c96aa98df2d57212a49b7c611ecbb6294f26427d72a492ab5598b5315a343)))
(br 138
(k 7 15 0x2c4bf4fd4b27f494645e93f5854754d7e439294a9623544cb245fea77151e97310aae0d4658a974f0d35893b5fa96d751422ec6c1873a988b4197620cbf2b546cd15a2fca3146cd6486fca51a2532b4969a524a3a5725334df24b4f6a8a324cb309559926ad4c96359)
(br 150
(br 162 (k 5 7 0x1cc9328cb328e2e4bf6f94734e4b110bfaca225cac4a4902c4a32bd) (br 157 (k 5 11 0x9b2e4732ec8ba4a68a0c68ac64a9724d97e9f89ba5a8c1ab595d6ae354bda598b9facd43) (br 107 (k 4 8 0xb5b19665ed1ca3cad17046a66b34b) (br 102 (k 6 12 0x37cb5344252df264b54d9a3631cc4dc8c51d436fa4a68a0c4da564c646399068b17e419124a9364a4b15c95aa3) (br 152 (k 6 15 0xb8adeb1aee24a68e0d71266b34b545651beb2d0ca1a973745c50ec72b09931517accfc3a8a1ac6bf2ccd14c97b47) (k 4 7 0x1172c4a5a56a4a72a3c94d1))))))
(br 156 (br 102 (k 5 11 0x155458e65cd8d830e7530bd5ad0c928ad45a0c41912358d1509365697ea32c6a1906bb) (br 88 (k 4 7 0x265175152528ebd1728d2625f9aeb5) (k 7 15 0x8f222b326c9bab6a9a629dc955527e4e95a5c8bd1756168dd411a88b15255550f5923a51e7626f1d444bda2919aa92b4456a17d3762a4abf18aa296a1465c8b9284ad2f4d14397eb561424d6a5fb146fa9f458e8c523a64ad45663aa697b458b851926a3aa681264c919262d664b4b))) (k 5 7 0x444ad8bbc3ca555252a6c646894328e62a2c74b1a872b)))))
(br 145
(br 135 (k 7 14 0x55e97431269b12aa914b24ca93895ac514ebf9724aa4a6296e11653a4b7b11653d44c529f432dc3e2a29914ed529e45a34cd2dcc53997953d2559c25676b3a9697a2f4ebb1524696e176669c58ac313154543958f64db26399522b72553ca730d76d3) (k 8 15 0x1474bd5b65543129b0aa33b18a5455b3157629c53d454f31536312a9315515995164d47631524b89ddec39d44c550d761cd4628c3f57155acaa2a7a862a38b2ee636f1869ea5ea795162d2b98a86d313ec38b322cc334ef618c8b286bdacc4dd7b5997253e2cd34d8c55454330c3f99e53894a9cb56a96ed3958d722cb719a6ba644c6f2a72c669adf4f30d772114f698b929d4951d2ba8834656a4aab59bd85cacf4f56686324bd12159e9e6ba62d31622cd3d6aa23510bb22eb935eb2566777b1672e69e97d0e5b4b2e268aa25b951c494b286bb26ca8acc5db0cd3889475c5651a759588699525b98ab4d65434c5a55e88b0c645a6d4b12a5a98a5eacc3f99e53aa2d3256c329e234bd4c94e316f229d86bb90d1454576619464af124c5514a68650ca9315191314a9435468a8caec20c9f2cd76932565db0c8ca8e42df))
(br 105
(k 8 15 0xb5172d130d170954dd8653a2ebb24287a2f8b16a204cf24d4e9b2526ba622f68a1a292ca6b21aea2a632f66c87dde9a4c52d888d12d4c38e9374f42d56297ce4a2a6e9ec562f2b23296a1e126d727e96b0d45476575b048531beaf65e2728aa4298cbd922632f6a971544d5bb921546ca1928729ebd12b4e5155e858c559317ac921243454c69a4b53951431a9a9fcc62213d8b9a2c51025997ab55152527b218ed2c5a94e14f8764d5743e56c5892a7e87d3cd7516f627a97d3c9fa56c327e92a56d7516b6193214fd835bc98c569656c988eb2b88859d87979aad7cae2f53)
(br 97
(br 157 (br 135 (k 5 9 0x2a4aa86a22871162994aa2aa72dc4a99ac517a5896ea3ab2d1) (k 7 15 0xc557551254b1284589a2b0a62ac86497aa6d54c52d57d565479c9391bd474f559a8d8c679592c5769c92d4755d4ad25a396f450a75ed1a4a58a8c88d2325a984a32b7539c96f3f189548b1d1cc92ee325352931b3f6296f15)) (br 169 (k 4 9 0x3156d544df51515b1a1f2b) (br 173 (k 5 8 0xb2c58e8c5286573918aa38c5516872d27e4b686d116f15) (br 149 (br 135 (k 4 7 0x12aa92dcc554543163545435398b4d) (br 111 (k 4 8 0x50c9e92ac50a898b3f5ee8ea18d6bf) (k 6 15 0x12d088a3aa6a7b5525552629215968647517a8a8a5b4c58a8cf45e5b63386c3a6e9c96d314b78a8bd1d65b3f))) (k 5 9 0x58d450d653cfca3cb4b096b0f19a17d371aca76292d43cdf4a93712aa750aecb1)))))
(br 81 (k 0 0 0x0) (br 93 (br 161 (k 5 9 0x2733b28e43d454b6775d2ba25b5d515399da6487d3d1728edf) (br 165 (k 6 9 0x13b264b691d45ea25cd519dd8c3186498d8a45ea2548f617b6d056cb6b29cb143565a8ed4676b313292a2e93) (br 173 (k 5 10 0x4b6c6b9a1e63053951aee9d174dec6b9a1f3b24a8ba1e93) (br 177 (k 7 14 0x12f4745492d62939a8d64989559ca429fc44c915262aa24c5394853f889921b12d45d8a2fd52486a2599067b22e9325a9fa3a8a8e661d7b4acb367d2f545454e53f5384e57769d61d7a5f2d515154feba4b52f4fe2f3b) (k 6 15 0xcd4c51d0a75490fb6aa33b2dc4764a4c9be9ddccabae65151d4bd3fd98f65c531464465aa94d44b0ae294aa3b3137ac97e97e4ca8a638715b395151527aaca5f0f096219365ccfe76b324a8ba1e93))))) (k 6 15 0x3549533c8893f5153bb0a96bba8f430e227783929459b92acb96da38df4959e498bf33ea21c4dfa18955ca6c2f4c9988c9565479d8a7a2a3ac5045b547d314ad2e8d51f4c5908994a89520d7ea9))))))))
  · exact (br 157
(br 135
(br 92 (k 4 10 0x21d2f2c4db4693a851b697b1442a544aa9ab5) (br 98 (k 5 10 0x15296a872f11b4b55d98ac28caa33d071c28be9692adb252cd) (br 104 (k 5 10 0x12f36cb1334bd17a7509885ab136d1a6693250d195ea1515) (br 107 (k 5 9 0xc8afea4ac41accf2ece22fa932f106a4cf43257b4dabea895295) (k 7 15 0x4bc3a90ab10993263e178d667a5433e3216e86bd262256a2a1952b519a132972a57a5453a0ba58af4cd2750a2364ea7e5865a7160446a32c0a042f65a8dcc5512444b936b14a84666258cfc58cb4558aa9c4a96a2c446952953344aa754ea1)))))
(br 129 (br 103 (k 6 12 0x254a709ec3d444ad1b4751b5f0bf1c4892847b2ccb9338d748cbb4770ecfaa4b2a9a5ea528ea7319) (br 151 (k 5 9 0x33b56bf2ccd5b153f18a0d96f83097b184f4dd3a26c95adcc59fa9c9b95253972bb) (br 95 (k 6 14 0x5b5250ce495375ed8735b9e4dc3e146599aefe27b5ecfe5c6ff0e28e7e9bafe5245f4ad7f4953735e0c1cdbf0f86e5189e0d64da8e7ea7) (k 7 15 0x494c3c555d23a58d442ab1da8a4a8a9518c93c158c6c386f17d3616aa33356e62842a2aa2ac44e9925ea8cc52525ea9a951535398acd8c8a354d55a8cfc2dc5f3167f9f06b14e5b8ce45b342dd4ea31165f9fdfc5b8db21c6b2f85f2cc6b27d7caeaa24552526d2b12a43acccdeac21e72a2aa35b1aebe8f)))) (br 141 (br 159 (k 5 11 0x19d7e2e8bb58946d72da62a62a8a554518aa4a62bde1c51d554e4bb2f69a5554d64c64c9aa75f) (k 7 15 0x29ccf22e51acea391622d678fabe22d1e45cbb67e7c29d7e0f8de47a3e6791f33c6e218bf57ccf47d4629aacc7ccf459778708329f3e2df9e2f4b3952a1ce4a1d64acd44c98f8d72ed1d6788b59d5350ebe4f045d1d8313cdb54d7e51ebe2c4aca46a32922fa4abf284b96797667)) (k 8 15 0x8b29f2d574cf19f511926b8d733cce67c3a90a5ae1c5c99e7221ca717250b3d1f5d81794f2f47c4da728faa2bb4bd8c5d8aca8f639cd14284b19789e47ec66782be4da3e9767c555394219d7e68d8d471519a29e5e19a3b26c7b2b6d5af6870b756593adcbe7235cd12fc29cc92de3e1acd13797f395187b4557b64c1ac3b21e72a32792f2542dca6c5a8cb64e4b5284b92c5473345ca8cce47c35e3edf8de5bab22deb64668f39458234bdaaa4aa730258a63152849880fcbccd9cb1458ae57616266d1d5b64c5884ab254e6b9a25fa8c46529a3ab68b1368c96e16e8cd8531538c94a48d4c58a5caee5b3f))))
(br 141
(br 142
(br 77 (k 6 11 0x35c5e90211f5b6293f33c6f43d4e6ba1c1be47a1d8a331032d947339be45afc539035f91e67a8c678992457d3254e5095b29d8acd) (br 55 (k 5 9 0x53946235726696b512aaa28509028d2f50a35d6aa91593269ab8adc9fa469591e689aed3) (br 66 (br 107 (k 3 4 0x4848f274a3) (br 95 (k 5 9 0x2aaa3afa91d44b8a8a81d7cd1b0f4312653b144ca8eb7) (br 92 (br 81 (k 0 0 0x0) (k 5 15 0x40a8428aa8d652121cdb5090248a34931424088746aa4bd14290a74b5)) (k 6 12 0x2743d92624266cfcbe67a1ea71f4539468917a669b68314e5196a8f0b75fcbe2991e87959545314848728ccd36d4ea1)))) (k 7 15 0x5c4628ea9e91b5116b214c45a88b62a4a1764594f3f48d3759d6324b4726e28491345519fd6c861424893a8722cb720ca329c2e17645a8462aeaa928c62aeaa716e8c2ecb9122a7628fa314b7264c94e9514c4c95a97a284911f47528c9d2d4bd3242e0eac52d4c92f4b38d))))
(br 145 (k 7 15 0xd733d0f37c5da1e989aec0a8a51c91516c74d2a2235452d69b712622fcc535d336528ac0ac6699d462a04438a767943878a950d1926cb75fac4466c6a293d494d33153721f43ac96f98af458d31539ae51d7eb79bec9) (br 166 (k 7 14 0x12a42a2a9296e62925af985255752c525a897b546875927295a4a45525314db254bd2c6b36d16d6ad5b9ca429596b9ba4b4519f1b6bf33c675bcdf57e72a1a8b6304fdaf592e9632c52650db658d3135d9317) (k 8 15 0x4659557c11b15254b5b19aea2dc411a69a4ee22fdb7172e266aef7d24a8a915255255e6be45495b88854552567915494469be852549d284a2a4ad112a42a4a4eb5c5d9ae48b2aafb15320d14698a54a4a851ae43091af939494bb57ccdc8b0e2fe5ab18bd6434d2d23569ac9b635cd1be89ca4b6d17137e72b097545692909499b8d72e4c59e921b2d8cb8a4b452daaf952a18bb43d4e5c9ae629a26f8c592d668ebd1695853d144995957157ec62a4b7315431444ad795397e28d7ca18a371ac88f2fc29c8faca62c535e2ec9))))
(br 145
(br 129 (k 8 14 0x12b59445214a453ab69597643d6f2fc5fd8d364bd2b26f0e21eb7a6ce22ec5fa6d1b7b14f14e49976ad90ec653d31c3929695974591169442a64bd26ebbca53ac50b1c74bb35e7a9ba5229d7e4a59f19087b4a8cd34994a53a2fd16b70a79794f27843a9cdead8a2ac72f1bede524a6cc52b878bbaa70f4de5229c8b67b4c9ea9298a6e2fc5f43cdf4c8ea43e9a5545dcdd474ac58b36e24f53151d2b6795351d494de5351) (br 135 (br 161 (k 5 11 0x34c59e9b512caaad6461d753352f56549bdace59c754f) (br 152 (k 4 6 0x45b152d19cb59b695b4c6d976b5a5751) (k 7 15 0x13d4bc912a3475245394d5b95229cd169b12a8d64539762555229cd16996e62e541377b2dd4e62b349eb5c56555b1a5651d25a995997aa26be2c58ef64f5a64be925baa3812565668f7714e4f5254b5a651d3d62aa34f06dd8d674be7aa3a4b1d))) (k 6 10 0x17b0bf33e5b5146433ec64592f33c2e6a25398b63968a2a86caac72d25a9597250b3ef6bb06893c6fa7949515438f8872f4759799e61c21d4f2f33e42d312b2ab0e218ce2cd19315163155150e5adf)))
(br 129
(br 151
(br 93
(k 6 11 0x1ac3b14c9309550952499167712a9b0955093697116b72d625d6fb18b72d76d9f8b769a9c23529428b24d962b9)
(br 109
(k 5 9 0x4e9628f28c1d8a6699369310c629a26b137471374eac6325a6a7)
(br 189 (k 6 14 0x29c5bd8743d3a29d0f25ec6339a67b34659a5669dac33ac62b2de6999e4b16c53a6c4d8ce19d8a29cbd2d5a66b) (br 197 (k 5 9 0x4f25c6729ccf067629ac5b0a3539269b2ded58bf17d262a495284b343d9e8b) (br 77 (k 3 6 0xcd4dd4f6359d47) (br 69 (k 4 6 0x14724d63111629a651d6f6b24a4a97fab) (br 53 (k 3 5 0x9f8b3284cec514ed3) (br 45 (k 1 1 0xd3) (br 37 (k 3 6 0x2c6b5a4cd35bccf) (k 6 15 0x2d69fa4d4733c9fa9c19b2b53966af92b24c4329d8a5ad6eedb96256b9d8f76699ec65cb734d5f95eac11cc52dd5f3d86c539661d4c96296e2dcbd2c4952d2b92fc548c6cb9376296e69a9e563b))))))))))
(br 142 (br 149 (k 5 8 0x545452d2afa8a5d09329e7e31662a2afc545639fa8acd1474f4b55157253adb21) (br 159 (k 6 9 0x17e4394613ab6e0f169b5cc66d0e35ae666946bb2b22855f28a62aff519e86f518d166d6ca6abe5e89998a4b6b) (br 173 (k 3 4 0x6ad633353d) (k 6 15 0x17d565315b549494afce409d5c92e5a9a25094f636d9164a485b98cf5d83b5ccb326c4dae6db3354514990a233dbd93d516d747)))) (br 136 (k 6 12 0x5dca5212d731252989314952229e9b56e8e2fd9219d7737132b1a622e5bebf97e544d367cac8c929557129bab2a7ad6a2a4a5465646487266633f) (br 163 (k 7 15 0x536c6a2aa2324a3275519ca7e29b31595459ec642be6f99363275518ccdca49192dd51988692e4cd35d315167a2f4b13257b22cbb9bc8443cdf6d8912e52a5895b2eb7b2ed51ac8589b68cd8f2a564a73459a2edae1b76127eb15c5db544d12b7bf37c46d76da26d5b37eee36c67aee632908b2ba9d4feb226eb4d66a22c4cd516dabb9514fe632b) (k 7 14 0x2c6be69aa359163634f4a8a7b310c194eb7abed5d8d36337590cd2fd8d762eee65656361d7366c12b83acac75f95cfc3357d3244e6bf599f89cac73f27f515554d66edabbd6c56536add4c15f9fcacbaa4b395546fa7e69b24bbac96f4fc53adeade8cb7ab75d1b6aca7a66b7cbbb18db2ee6337)))))
(br 149
(br 135 (k 6 13 0x14d163a6d655350c5ccf4a18c99fcc498ab33913d0954572aafabb3f54eb2669593356d536ee60ccf2b26dcf466aba8fb073f546c64fd592c74d5466329) (br 111 (k 6 11 0x9d26c9512a9091696aa4bd2ec60ec690a7a4aacc59a84286421639497a88977394b5b64aae44791dd58a2a5a8ad1d1f458e622a9c8d75917b45bd91f476c6bf) (br 93 (k 6 12 0x4dd7751c97d65310c5284b92b6a74de5f3927eb18be6b8539433faaa6f2103f25cb726ea716ab9978bf7f2232d05899b634fe721aeaad8e4296c7c4b552589364b572cf) (k 7 15 0x16319ac0decc099a46a2ca6955aca2298ce49495fac88ba6955485454c68f1526288cb421ac62b92651c571ac934599c8f833abb635ee869ea629b825c672d562444c51d4ba6dd8c9799f7b9c91d69498ab339a8939a291f2b2b6a63399f86723cb730f178aa5ad3))))
(br 161
(br 135
(k 6 11 0x4aacd6719b1d1718eacaacded532f74d163566f72f27e8fa5b6b16b8e9acac8a89a6a718ab98ea5a4b68ebb)
(br 150
(br 163 (k 4 7 0x2fc2fa3e67aecb1a9e90a62b2992df) (k 6 15 0x34cb5b073f059b258d18b395569e36c62ade8fae267aecdf176889b7892df651be31577b3b18a799ebb37eef291a69fab75f051a3e399a6c9b1832b34576c6c52c4b95d965a285d8cf6334e9f2f))
(br 144
(k 6 10 0x18719cdb11f9c92f47d52d31cc47da6975bc4d9463392e24d1f34c6bb5cfc4e4c9535366d8bda3b7c4ab0aa290a4a52f51d4d4456a8c854db469a5450ae5374658a25f3f34d4ebb)
(br 156 (br 93 (k 6 14 0x1451b698a3e8ba8e88ad41b653514e227ebbadf295c51d4654737eb636d729bb1469ade19ac55567ea7) (br 111 (k 4 5 0x17b51cb18b651b6c94a335b) (br 159 (k 4 7 0xb16997e339469b15960e5247519afaa75b) (br 75 (k 3 4 0x9ba7a3ed3) (br 57 (k 0 0 0x0) (br 105 (k 5 15 0x63d290a2b6d3d56d5f8edbc278ceb7d3ccf1455dd5f6dab31f4c51954c67c4517) (k 3 4 0x56ccf2fd1f))))))) (k 4 8 0x5453124e3a9b45c549365092a51aed5b)))))
(br 169 (br 105 (br 139 (k 0 0 0x0) (k 6 15 0x67a6c87b6d6b56c43d31545374bd3f45536d593f58e72564c92def625f0f525215451547d374c5b64bd875453f47eb72927e9ba3f11)) (k 5 12 0x90aa246a8a8aa9a88a3edf05bca5154668e4a692a6a3e929199c8b7d8c6b5665f0f)) (k 6 12 0x16f51d174bc8f92d11b6397aec17a14f29228bea4b27398f94f18a19da54296aaace65ed325aa2945a3a2edf0d3539a315))))))))
  · exact (br 102
(br 129
(br 98
(k 7 15 0x121244df34449536cf8e61b6ad2a4a72fcbbb1aee4f676545212848b142908e2bb0f32b1765499c274a21e8f291aca64949a44f9222fc4c93692aee5214465b2a04244489e5360ed5926d6e27dbe29d7e2047514e995d89f1a4811d5b71d17e2654e16a9b5b845a64812dd195d8a70a2ac8cea1a7c97aedb711)
(br 104
(k 6 11 0xd620d62458f64c88322d7aa70a71fc71a1aa22f4b128632db05ccec5f4189636ce63d8a9cec4b1cd1627e97cec7351adc8dade1fca745919358e623b3b1cd46bf)
(br 95
(br 93 (k 5 7 0x61cb5a4a53d44445376d13623a9dd74c74314f19) (br 81 (k 5 7 0x53aba5aa4b3b2768d9cc4097a888b737e3a0ff25574a737d929b) (k 7 15 0x5cd2baf8d5a8ada7f152cf29c53a231909621adc929325a8a92e4b53f864a465ba23831327f21848a648537d4e9b12b3f99e538671324322cdf5bca74d98c56ada4a5118c8325425a93f25524bc9bf372229197ca74d9ac549026a96e27ca74d9cc45936e98bd3249d917292431d4454e3596b5ed1bb799e83)))
(br 92 (k 7 15 0x11923254d3c46c862ca56318fe4447f6d82853e27ca231b544fa526a9d487205364fd4667b7c5e962508389365bae2ac914b12f68ab28aaa716e6f94e43d365d931b48d550c948e9aa5483ac44485b65db5536b5) (br 80 (k 5 8 0xc90b132536db28c51b3cbb1154a525589925496aa7) (br 77 (br 83 (br 94 (k 4 7 0x64a528cd845d93a45a37212daa7a868ccc4b1) (k 6 15 0x2b49f244bb2dc908714385ab8a76228a92887b28cae31838aa4ad3793e21e6327d6ec91435da369fb1246d3f5b95218ea29914f8aa8a4ad0f9296ab1)) (k 5 8 0x8b51c9790c2d68e21adca31fc2fa9e3fa1ebb1aa4c592df)) (br 74 (k 5 7 0x4caec9f28cc90bb2b4a9648a190abb2a5324657aa7) (k 8 15 0x2fadcdf07f2dd3245a32bb33c459be21cee92a8c2649f5d8f639946514c60999892222ca358cec27d6f45a1e731763d8e65f5b8888d2ad4a4bb26445946be8cab1a88bd17b5519e5b9625ed15158c8992445ea2d52a71be5199e465762449f2645f5b88a90a2ac64a198ca1aee1b8e67f2224c863495625dd44a2a2aa91511473f43c9f9d8e6b753a0ca88c248a624c9921314856e54a32bd1212d5258eab2690bb1cca35ba32c9286a8a654e8906ac647f569521c52114645ac57a5a85894f3b1cd6e8f))))))))
(br 109
(br 83
(br 141 (k 5 15 0x47c95031a1c9954d476fa2e9da3e4fd0c8bd7c51a3a91adcb1a8a176c93567637e471923ac5) (k 7 13 0x4b5531922de9798c97c8e5a41a5c4189d2c4b5648b11114aa32c92448396864a3a7f0de9baba8c2191621d4f63c5f119b1a472f47c9f96aec2f490ca51196b7c151add8ca896f4b64c2dd6ba3518a60fe8fa8c51d2ca8a5abb28edfa19455546fa5725418546c6a337d4ba9ce44ee5a4586f9469b464c5b185dd8d2b418b19165ba8ea715))
(br 98
(br 136 (k 4 8 0x5ba5c50d6a8ba3229f439689790aecdf) (br 76 (k 4 7 0x9727abb2dc27cad5d9365bd645095b65) (br 172 (k 3 4 0x1764e96e81) (k 6 15 0x4844d96f1d0ba4d96e510674b51b0c2bb4f9164892a4792e4e96e2dc8b4da044a48b2156a4a95a69))))
(br 104 (br 91 (k 4 6 0x96c3d4323aa3116518455f6b28e97b1b) (br 75 (k 2 3 0x8c8fea3) (k 6 15 0x11146499284ad21657eae2d4ad6f8b12651da886f27c7f0ec53a58858c8969fd514668a27d1d2e45ead6424662aa310b4fc6d0f1625e96a8b0352e4ad225468f))) (br 80 (k 4 6 0xdf46cbb43c9ca1e27cb58e885589aab9) (br 77 (k 6 10 0x18c674548314b4bd1f454de47a8c3aaa26aa528e922df43c5a89ca8a90a8e752731d14396b55be2c61eb9) (br 74 (k 4 7 0x88a8d2b46cbb43c5d946ad) (br 71 (k 3 6 0x4957244a8c9715ab7) (k 7 15 0x8549433842a8e2294ad428d6a8cc8441911355194fcb51b43c8fa5e24b0b4653ebb236b72c4519be3553e911be3f92d5a5465ba7446e868ca1622a8dc646fc2c6fa37430ec835188e9930b184b14453e2ed1b43d6ead))))))))
(br 93
(br 98 (k 6 13 0x91a7cb70c28d9595f56b51c5db1827b655f6b32d46d0f91a86991328b9d446ec62d4a72668646d0f91c744aec62d54f29d17a184095713d3e5bcb64711) (br 86 (k 6 11 0x2dc859751108385a965ac5d95863a8a368cd8c5aa9e53a2e4c8b245cc64ad0c47ea25b91f8589933c871d52a33e36254b787c8ca3) (br 92 (k 5 8 0x4949b94a044d9d49fa729599f110b54d89f21d4ed511b8b8a14b64ab1) (br 80 (k 5 11 0x28651a469914414699859751d325190714ca9cb1) (k 7 15 0x117a1a470b1434ed6b2768da8631a0c2546327e5a8dc8d32030a0d024fa64911cef213248c8d1646d2392a6c648408c69b4c93ea312a4dad5192868ea2e4644f6c7512dc6553d1853e514c68bd0c237614c5175ea8e761175ace6bb9369dd0c8893b4be86446a3639584ed4f27e8627d6e27ea32d4651b12da1a364ed4f5bc3e46a7)))))
(br 81 (br 145 (k 6 13 0x14e9b12fb1ded0b0a4d8d3bbdaa2a1a172d2dc17aa72fe5a5bd14324ad2f6a745e5b4b04a95a9f22d1796b7c2de4a68a2f1b) (br 133 (br 103 (k 4 5 0x254a91379d93620ec6bf) (br 91 (k 4 7 0x23b3b276a7cfd1b092c6d3f9dafc92a6cb9) (k 6 15 0x9689ccfd1f88a8eb90a290b3f0c49d485724dc7499102a392abd3241d50ead1250c645a64bd4d91d32450cfc9fdecacd2e76132952e28317ab9b1afcb1))) (k 6 10 0x95c8afca728426ca95389b2e56eb2ac45a8b76889ca6e4abd0bcced4e5aa4ac90a926d4e10245a6d7e2e49b5bc745397e3247321d5317))) (k 7 14 0x20c41a2c431cd1d50d230bd354c641a86264c93984c9cd438e89f2fe462f51d48d16a72a6264c939a3a43e46a1adc91a3a163539cd23b587318d1dbca4a2c516cf28e41840a8f1da18c9a9b7c568e64dcb692a9298c4fa0c8dc8d7e10620d173f2c65a91691a871b0a15f96a4741cc834fc444188631b557256b7d364b8bf27ca995a918778da2c7f25ca7b16a1b073f5b864952df22d9f0b)))))
(br 92
(br 157
(br 129 (k 6 11 0x4bd2328a4a90a6ad742c51a5e93a5768a2a8bb26cdb62a9c599194a56542a8ad10914c4d13c929474d550c9421db6525024c4813451a5c5aab5) (br 135 (k 6 9 0x246a72974f0d53154ebb27a9792ab526c2556b1b23ead8bb2cd193e8532ecb311a9b5ab6c5996ad1) (k 7 15 0x246b3055c9b6da9ab59ca8a2d4bd2b2a8cb69691a8c0ce2aad519408b5288ba4a51aac85a9068da696217ea799e5ad444bd4f59464aea9ea8ca4b196aec59a5611a58a9aa3ab3395dcfc3fa8e918a129a862da322d53e5b88314d2318d4e18c8348c5fd0c5fa3e4f91940a3a9fa9c409312b4a96aad5255d9472d61636cb732292a5a8caf492ac54611abf1e4a31aa46ac52511a6aad5371b)))
(br 167
(br 133
(br 144 (k 5 8 0xbb51c6aa845da8e9ce946f8de68a344fe3a4092588949948bb51daab517a6aacb19) (k 7 15 0x20d532525ea8c4456a8c911534bdba80b52b73a87bec755f0b5a896e88dc48d2f69621d25ac95758cb78b7c755f56696b186ec384091a6fabb4c5a8b52b4bd51b7c2d51746525a8ac621da6bb6d9115d5454956339))
(br 129
(br 136 (k 6 12 0x1a95456728ca88bbc1919ca9d48e9225693e2d5762d519d4919ca9519c8d52d6e28725e92d7c5dab6cf) (br 88 (k 2 2 0x48d2f) (k 6 15 0x97d1d2548c9fa5e2b48561545262b54950e345314872a102308fa851a6b6a86b5316e2af9215e99f1d25e91b6ab298a4aa4b59232a9a6e9fa4a91a5ed5)))
(br 145 (k 6 12 0xb11654a6a2c498b63163889a3a95fd4715106d1920c7d5d8cf2eda7211515dad6a595150e5adf0b5a6ece5989561c58dc55b5d8c52cc9b312b71364396e5db4db70f) (br 169 (k 4 5 0x24297a6c6f8b7ce5a64a5252528cce61edb) (br 173 (k 5 10 0xb1b0eaba9616f8faaf394bda651dbe1a33949416ad320e72a4ca54d51e1edb) (br 109 (br 135 (k 1 1 0x13d) (br 111 (k 3 3 0x2724a65b43) (k 6 15 0x30eb1aec96ac76f55c9c8552c5592c7215da5e8b8bb96d2c4a48d2f4b157d5945c15a5e98a42dc5778e962acabe97d2e7252e5ad3))) (k 5 8 0xbb1265aa6d6b4bd172429c97a16e49ce49ce8c9ccfe3a3425eab258ce62f4b)))))))
(br 142
(br 141
(br 104 (k 4 6 0x1394c4adaa3451b6819a651ad44e56b25) (br 146 (k 6 10 0x1492b25f9b64094b28cbf9f85bd2cbf36e561b6b59cd449fa56508f2911b92cb59b4b4a508a6b6c213556b31) (br 111 (k 5 10 0x286a38b8a9b5153b6cbf42ccf039a353e29d6a548851d55abb1aaa3ad6379029b) (br 139 (k 5 7 0x27e6797ebb176db1715467a57e966db4c36d6aa3) (k 7 15 0x27a4089336c81526dab8c84519b69ecc42f4cf428db629aa272db48d214c56b8708d5a481428db4858a5a5aa2bf3127a91a63512bed0c84cda056a26240a42b55a4fb7906dd35a63992691a062ca62d35b5c1b2a516e2af97a5442ee969e9035f94d6dcc41a69ab3c856a24234d5f98ad4fb6b)))))
(br 129 (k 7 15 0x27485286d51b65f87f234b6abe94b0e9b314f22b48f142b310e478fe9b6989ea8b112da629a7319f84f6f3112853ab51b6131a3b6d3626d7e4b89b5989b5199edf06fa1d1a4e99e5e9515c4cf2f68a13a3c98caeca4bd6288890250a1c6dca4cf5aa9c5b95259a8a4a4549a7315156ad104dd2ca32fe7e52d495165e4be462b25ed2d2f5165725) (br 135 (k 5 9 0x13b4b26c9ea5ebb27a26cb534686d327297a7aa393d91923b1ad614da8cc5394f696db) (br 156 (k 7 13 0x47d2f51c496a22a25ba8d3a14d6d92643ad49eaa3170815ab0aa2b452569d2c16a9d6f8b190c675d95b2ecdb1b65f1cc5aa2e68ddc5aa6da74328a628974fc4ba7451a42d35a82d6fac2d8cc50c54527428c732756b516f88123475615a216b5134e4b0b) (br 144 (k 7 15 0x13e4d951a58b32ec9b6990b2cc4d926d39f88736c9f10b43a5281518bb28d2eb504b0ec5b26da634d7634db651a9c9184d92ed52f44bb14f2149230976a98a791eafa2ec9b4686248cce42c835cca32ce7edf0d337d7d3a94d5d4754456ad1) (k 4 7 0x4d97e3d9070b10e5ea8c58cf2b3))))))
(br 162
(k 8 14 0x2328bad3a1144811394952d68b0290d640ab5968e2428cb36f92f48da3710d19ca623ca329fa4234caeaec52ee2b1a56a3c6d3f26e9fb7c45d792d616a99a73946d3495885918ea978aca93374f5314ac2ec75469428cce53f4b62e12e8d0db46a14bd538bd6952d92ac44b546246a1cb57616a52e2e68a4b2d698b58bbcacb5258588596656d4b91cb5be1374b2964dd0d5b2cca1aec909bf0b9c86fc2e7e29caf99eb5272a3ae267b4467b7c56d6a4fe33954960711)
(br 177
(br 172 (br 106 (k 5 8 0x4ae5a4ba7e87a36a724642e36a596642ca12ce7e8786dca51b48e06df) (br 98 (k 5 10 0x6fa3437f8ab2cb57d534bd13f4b5bf29142bea9a96d7436e729fa3717) (k 6 15 0x2f468b62bcad62fcdbae8de8b9be8d121469e44e55d4691bb2e442b50f45e529ca9b690df46a84879be37d5dbe9a35aed223543751a632b112f5be32b2d4fe2e95))) (k 7 12 0x1f4d11a46fa369f887df4d2d511b6aa725121e51d0f4bd176adc44852d25b716ad94246a36f8b2a15a28baf44e53f8b96568ac49b92b42e725e57f60d5f4e6969f843dc4cf81c442d4df3460637c58cac6f9a2db87a2f29))
(br 182
(k 7 13 0x4e4392734d5c44b57b6512ab12a2a5a7ea3a5e87b54256b7d2d4750e5a9cc442d5258192b87ca43328d57722bead240d0f46d69baaca2225eb7d174a81a92a4bd7b2d2737d29aa8da64a2428d2052511a34cdf96a0690c44b8a42bd62888a6296b7c87a36a714796c95ab59)
(br 187
(br 172 (br 106 (k 5 7 0x1764d96681b7c4ad42b4afa2cd2396c944b5a66fa36a7) (br 98 (k 4 5 0x11749446d3496a0690c44bd) (br 146 (k 4 6 0x2fa96ac48120711136bd) (br 178 (k 2 3 0x12146d2d) (br 74 (k 0 0 0x0) (k 5 15 0x5f5859caaea5a428da1ed15ad792235d2528897adf2869eed517)))))) (k 6 10 0x85a8e87d3440d7b7d594b294e8b92a5364ab117695ae29684fc6e2e5454ba3a1ed505a98b39699be576071121e95a1729))
(br 192
(k 7 15 0x951915a519438be4daf42ee42b8a1ed512b2f4b18192b48e1f29095316065d67311242a8a96c6a7e5692587a7249427adf6a92143d2f9292a629e772122bd0f24aac452354c5c884896568af481356d25a591288c543c7d2c49d13691a5e85b554359)
(br 197 (k 7 14 0x2d2a8abad0953576e2d51beaba3681d94a9aae43d3fa3a2ebd0abcad7181a8e87ca4a5aae5d9a64ad518dd34a592342cd39697551d7942e7f110bb1bcdf46911569755ea2e486ca175656225eb7c9fc5d2a25b111a4812f490a5b291846fa7e699bca6d7517628919b68da9c4f95a3194e4da065d89b59b7daa257515d5315a4a3aa32d2564f976be9432111195a5e989770343e4b59) (br 77 (br 90 (k 4 7 0xbf36c1d65a9fa071135481a1f29) (br 111 (k 5 10 0x44487ca4a18cfa3896b54852b49d2365211a43d0c694a4b328e9a235915f5394b62359) (k 7 15 0x23687a6279694515a4a12624b52a3a90a629314857a5317a4e50f2f6b234d2b2f73ed48bde386c50a5b951aa289628897a354bd988dc429aa629652f5251764f8f6c51626db56b2214d52d325d988d2f4b13575236c62c0d1bcf8bd2746db54c5caa9c263255e925589846a894ece4a6f))) (br 207 (br 47 (k 5 9 0x4e8a92dd3141a370313e5b94edb11b40d5a52d3f40d1b9589329e1ed31aaa5a2214ed5ac962bb) (k 8 15 0x42e96d52c434e5a81c452912a25565468afa9a67a532537ca76a8a762d6452daa469629484b64a539bed523495316b39513945d3f37e16919238da062ecad17b255946fa546fb54c5aca1c52daa46a525886fc2d2340c91c6d0e24ab594e6fb548d17a37daa8714e43b16b2231624e4bb88a522548d14ed5316b242d232471b40c6a90a62d650e37272819b64696e678ea408511d4cf45daa29d624c52b40e52234b14a46a91a4a98b59ca8db46d2340c919a681d650e4b)) (br 202 (k 6 11 0x1be4696b2d4e50f40ca5a72d3274acc6c4a50b37daa1c64a4fd1b6289ca1ed319c5254385a2e91cb491c6e6287) (k 8 15 0x34d3937d3f2a30343d1b122879426aaca4a90f4e64a4e42fa4abb1669f62d645ea5e4bcbbb28bb43d2f6a8a1cb57f4fd3988a522ed255949524ad513ec5ac965286afaa6a5a731110f9597685ca45da168d95f4452933e4a496d62754e68a2f59398288c7111d51733c43d034b6b32924a53ac48ba5e6a95355d2588a5228525594d5254c5aca1c9634c5aaec88917ac86dd665234cdb2ed62732fecc355bebcad64b569929a28b8d15e55d37c95594d52d296c9429d1749576b8b150fa9)))))))))))))
(br 142
(br 77
(br 89 (k 7 15 0x9ca1e81b62d1ad44cdacdf09937d8a5e9aa16b5e93e5d992b5264df354e240d6b21edb4ed0b1ddb497b3aa28b5276060e2b55561e0d322ee250aa2b59c9be1bed55155d2749b4914b5eca7a5f2325ea5cad3b81869d2d3b40e7248e1f2512b50d2334e42858d32ed0b9ca7737) (br 95 (k 7 14 0x16a9285f20d45495bf0b0be41c84485772b14e6789d418c1cfc590ed6758c9f498a958c8b51854b7e871b0a7524835d9462f2b5a4a67a2d8f27e37231bedb2923eada6f949285115a84c96ec508d4458a851b47d10a22d465ba74bd2d54e149b7aa34b64d572ecdb296a2cac5189649c6ca8c8c9894251cee4b03) (br 98 (k 7 15 0x2dcb51a73705a97d76b696e6f8bb2dc9a2dec2ab30313a91a374324cd34654e2deaeaa288a734b59d59929ac2ecee6f899234c92ecbcc84610993b91a9153893698a737d0b34cb2264b729d162349924519322bca32bb34c9d28453a6e92add027912691a1649442a9c8b699256fa1c495a634d162d43b0fe4fa9d25819be0d337cb221cbdbca62a74de4213491c961edb) (br 80 (k 4 7 0x6491646b4ccf11a49aecb7) (br 86 (k 7 15 0x16a5bce4df10e3c9471b053a929bad525649aa3548d28d766797535446a32855e8db5bcc421c388f28d2066b5d9466d9392a4bb6999e5bd441e51a6a9464997a5ba4449851c0d766a86d9a703648db5b99f11) (k 6 11 0x7d4692627cdb44521649aab5192234c90e29f5a9aabb0b5649aa6dadccf24622d25656060f703438662ed1b47ccf5196322db6bd))))))
(br 62
(br 104 (k 6 11 0x28ca1264cf0d33aaa424b124c9554668a264ca3aaf40aa3c9c53720d6e67966ad0a13a95256a744e49cc6d219b8b6a6ea2c85711668d9a7391b7293888fb4cbeb5) (br 95 (k 7 13 0x26288c2cb327e28499214d55d94721054a328b36cbb2f8d52644da493f48d3b418a4d0d6d4654e57e4b031452d49dc96164ed434f54b81ce416a9ed2c289228563662234b7246e2264b545d255086ae0571165022176b5e4b537e431b) (br 86 (k 7 13 0x3ca4abd3546490e81a362dcd55acb4a72b53270240caca7b3946762a1143526069fa365d4ea19228a9d494dc28a6fa55a8a5b4d5f42e4a43d0b46daa2f50b310b55fe62a4959526364dc8dd2559a58a4c6e8a176679669356450922b79cdc416e6dd6c9ca8a6a9c45ba9c6da0c69c960711) (br 80 (k 5 8 0x206b308138a6e9285bb4d25166d553ad4679929d08fa7f4515576679928d) (br 71 (k 5 13 0x69946b52dcdb146bd0b74650b58cd35e9224c952648996a93ab3) (br 68 (k 5 9 0x98a2290922bb24c5bb6c5a96e489324ea8c5e96a5493ab3) (br 89 (k 6 13 0x33c43946d30811bf21518b74b9310ed214faf4931029112e48926c910264aa4991192dd3e649264cb545b99e9d) (k 6 15 0x962ca05214456a48952d32642dda63d906549b6c906f947431fcb716ed35a92210e46946b554932428b5265aabb16acf0715d8c22ee422ec971ad023d92320c4b4588da05314854650cb7465b6bd))))))))
(br 57
(br 67 (k 6 13 0x69845b4d4e50ad46f86b22d4ec516a2e8ca649224c89a29ca91ed8a44906bb2066f976bf10b25d6a2eca322cd39c8a3428d387a0640daab3) (k 6 15 0xb32fcc90d612f81acc9342cd32ed1b3c8bb5f937444716db146da1427ca11d4a9688bf62a3429d7ed5))
(br 52
(k 7 15 0xa3264bd0a327d7ad11554645149a795e8651b47568accc9045a76a727cbd2ccd61169da36a72750f2f4b727cb36d8d3206b33cb141165f20cd54960628d039c8db28c6d916819478b2a33b8dafc36c8b5e844af46d1d48559825cc927d6671104895a82a4e220922bd222c95687523491264a92b456acda246481a2c7b20c931270b2cd7e0a8a631b5396a5693e87b6c43d4e4e96a5eb4c69acd8a87)
(br 47
(k 8 15 0x539762ecf2c5324bd2dd670428e2479aaa76288d3547b2ec8f5696e18aa76497adb0d32a58a6d97a40cdb5b86aa9ca15dcbc22cdf4984329c4ca529315c838191b40cdf6d8d55dafc0ca42a4a6aafc4957e68ab453ad5163d9061be24d438d94f81a9c9f25db6246a190649afc9733e1623e35c8c93194246720b54b27a3ead1dc2455a5493e8904f47e462d606a7272b6afc835d8204a921e851b690b548f53b141c465284d55393a47ad4cf08f40d4ed125cbd054ad4853554e5e9224992e41aeda687)
(br 42
(br 67
(br 89 (k 6 12 0x6dd8d3f22c54916928ea489424297ad31a66d9a292c3c6da1668854b4ed7211164c94e688d35aa4b03) (br 98 (k 5 9 0x46e4646cc687b6c9311b43e8619a4649aec46c334950f1454e5d8f6d3) (br 104 (k 4 8 0x16a87b6c5ac0c2f6729fc2cd333c81a16bf) (br 95 (k 5 7 0x6322c931b683272918838daec53a7241ada5a8bb36e4b03) (br 80 (k 3 6 0xca6aad485234ad) (br 71 (k 0 0 0x0) (br 68 (k 5 10 0x16a2e9326a92237d770ff4b47d5abb33c9d176c9) (k 6 15 0xbb33c9d1b6bd1aa2066d9a656d16710e22f1dc3b14d024e91ab514922f5b4dd250ee428ec888e232876a71ad764f99e2457a4c592ad17a679a621f776345c51156c7d7683))))))))
(k 7 13 0x1b65197ea8c6c4bca392c0c53c3c5990318a94c3cf2b389f5445eaea3a90b3940d0f6d94b50c95c0d7f7714356db63161617ebb27ca38d8df9f8689e4db11ab4afe06878c534c5d8db24d4e51c6d3f40d0f25d8ca5a865654352da69792f81a7e252db87d3c5d8bb6d86498aa753cd135525819493150b4e5471a28bd463636e1f3b))
(br 37
(br 67 (k 7 15 0x5aa8ccf27c2f5b68d9aa679260e281345a6a70d553a845399ead16a56942c908d28c895a97a1273948c85c6d0356aec4192616b4949483818ad2049f32576bf0a327ca75e9511a250946d327269a7f0b5a90356acc127391e576338fe4b87f1bda66f8db34e1e14e4fb6c56aec9334e36c5) (k 6 11 0x51892c2d7e978c50ce856d92f2976350c37ddda73909dade962ccbb97946525b61ab491bcd14957e41c0c5d94e0dea72f4b727db6518a71bd8d1773b14e26e2d7f1b18a6894f0f))
(br 32
(k 7 13 0xb32fc515664f9762cdb62ea5e518830d4a35fd8c4bd2581a7287d3c20c6a308bd214ad51cec5ea2e1c4a2c2cd34dd6a0a35d99e59d45112455a508819a6b52b45aacca9688549115692e35aec5d9b69f2da9bacd8a23681da46fa071133d7e87)
(br 27 (br 67 (br 89 (k 5 8 0x1452848b0ce2af0b459a739216a2a329dcfcaf9528cc3c549a703) (k 7 15 0xafaf434cdb22ce2b5081a2c6746d766797a64ab447d7669a0c2b576679925ea24a114e5495a67b44495be29cbd274a919da6458f644a1648c9334d764bb145b4a781926418ad24cb5274a16d8b524cad2a576bf)) (k 7 13 0x8d28d1633aa3030b381a173f1465d9b71b43c29d0f2cdb629cbd2ccf21348329d7e0eb3946d47630a781a6e28e36878a8a330346e778b146698de9784f19c6f8193942cbb6f8d39f8db87d3c2dc8f9bea72cdb62dca72ccf20ca6ac0d7f77)) (br 67 (br 141 (k 7 13 0x2eccf27490902bd1396ed6d3893ab50bb33ea21fd9d40e622ed22ad1464894e8918d5da0c64a3ca12d2af99ea1a7a2ec8346952bf17e4793e50c3348d7613b23458a74983f91e87a9c53926bb1eda6c5) (br 129 (k 6 14 0xbd33d250a75dc855dab49d34cc90a922ce24c55a44ad48f28422ccf24cbba48bb24d4e92906bf17ed12a26985d916b5214ad54a32b3) (br 135 (k 5 7 0xa92cc97a42c591aec2b49f5d91959b6ca19b6d3) (k 7 15 0x19217ebb22c30a4c5d97aa318b598583392e6f8c518d8c14c7f6455b19d6a92d445192e9d1468b6d89733cc92f4539264b906bb102549223150a5097ab369ce52309d1ec5b22da62cd4614e359665f907235d84f91e5f9bf431a7376d8b8a8ab3284514e2c53461721)))) (k 7 12 0x87a8ab329c4fa1edb59c539769ccbc5d0d5a4a6e194d54194ebf15a5e8eaa3183564c585a8604aacb14856da5e48d2528f2f81851c0e7e52c91a52db87d3c4fc8b545762ecc524abf8591916e3d90659dfc2ed7e41a345697a3aa4a42a8c33986062ec5e95aa336e364bc33b6e1f3b)))))))))))
(br 152
(br 67
(k 8 15 0x20d76d52c4bf2145448b5d9625fa34bd22258946478bb6a8a35eab45fa842366fa9ca12b4bd43c976d89328649db435a8649ce57621ea9a72a72ecbd25ca169b144959253532888ea5890a5688b43c8f5eacc5f8ea468bf27d7ad106f946b5235926a99e46d2948cdb5e8d325288db53920d7646cdb42cb5354df33c858994943729cdf41a72bb569421b691abec9222d317669946459124baf45ea144e553a48bb9ba4aad1a6d50d221f955a4cf446da2d267a236db0aa6955993920cc90991848b29d254a96a2350a6aaecdf5f8db43cb327649aec5da5287b4d1b0d2a9c8d8a9b)
(br 62
(br 77 (br 95 (k 6 11 0x96d74b537c4aad66fcdc6f8469ab5d37cb54adb4255326aa9a9cd242eed6356ba6fa0c28cdf8189f48d2b8d9b627d76a70df4fe8e5da7325) (br 86 (k 6 9 0x3546d9463b1b66f8f251a0c5168654abe698a336f46a705dd3d62519b66fcdc5d8bd5351169abe37e1725) (br 80 (k 0 0 0x0) (br 83 (k 5 14 0x2a446d2357cdb37d92b52c4b710697a8c9fb542d4f2978fe519bebb33c64976d3) (br 106 (k 3 4 0x3ba7b2125715) (k 6 15 0xa6cdd6d264329932512e25d92698f222ad8aea9e89288d3d5d4dd6d37e32952148793e64976698c994a22b5)))))) (br 104 (k 4 7 0x1194a62a42af4750ea8d) (k 7 15 0x6da06b724c194d52f8e22150692aeca31626489f4c88317d7a42850cca47a0c5da063d9160f97d49569aa92afc950d55fa84a2a2a58a4a2c5a64299236cd36a8d32c52aa7192589a621628da4b8cb4c94657a20d251c55ab3)))
(br 57
(br 104 (k 3 4 0x29a9498a8d) (br 77 (k 7 15 0x599bec934cbb2c423c9f43d925d9034b51b34cbb53ad4a11625a83abf1b45f826566c92a4b14a942751325f96a851be242bb25cd337d6653923325714ad0b8db541e8ce48a9a0e86529c910aa48a545397679135920f45a94e6f87ac9348b4aa6c93a848a369529ca3943256a892c0cdf34cbb54495a770f94892c0cbb34cdf0df9b97e53ce622c512a2d57e8d) (k 6 12 0x324a929d112c429cdf648631453b534d2444ea40d159486b36d32c512a850c92dcbb24d4e5097ed513e4b9423797e8d)))
(br 52
(br 77 (k 8 15 0x1a6a8a166796f251844a5a65b9aab52644954d4dd926793294b7c28d154aa4a57d6a4689291703116db46d7a5b8df46daa46cdf4ad9e11a2c9629ca1eb522ac969a9c465912d76d4dd255e9112d5a6217252b442cde8793eb56488b37daab310f91a1637d2d19c7f22cd343db621edb97a7a37cd34a84696f4d1d45395a4696f292e2a6b24f2c52065acdf4a96b37d061bf0348ca32be9fa466fc6d4e18a6a92a992366da9ca3ad48defd6b2528db7e6e37c6fa7f474e64abf) (k 8 15 0x852c4c90b7569125faf4750eab31665fb142fcc55e9629510342d2d5f966698c525488d14acc56c6252db42e9e4b4794648d2c52953459b26762d0accb5954657a18abd469622fc2cc5ac5235922f49910a62a3492b269a18a794648d9484421f2316e5318db6344ad51895315a61f1b6458db8da164acdb60d6f29c8a92f0b598d13254669a3c31532428ea3151a314bf889620b34454e54b1525648c94a99421e94b4d4e46d3f37d7ed5))
(br 47
(br 77 (k 8 15 0x324b51324596abb27c5e9aa64b6c265768d9a637b3c81adc67b7c15a8cc0cdb649621295aa34932c5a66797a264795d9035ba9c58a7a6d8f2a1085d2cd61aca72de5e9e869cdcbd11a4ca9c5edb4b76d831926bb37cdb17ad34a88192a5d9b6b6a647b1d456a345d92eb73cb1441883184a7958c38fe99858ce52d57919b648e362372320d1630ea1aa29919cb78190b4dd2b46c83216356b2a6a534340dbebf) (k 7 15 0x14e5da647518a3c97f1118ac914eb12544992e538df1065fa64a75d91618ac92f4b16995c2fcdb94a2269962648db1ac7b22cd36292a5e80c1b669916a72ecbd2a49f628c52f5a211176318d63d9162c4956987c2ee569d90f9194345c938d82c46f216369f9be50afc972de1643d1b69b54419a68f))
(br 42
(br 77 (k 8 14 0x91a6491af42eeca2ee2ac909581903919472935446b4c468ea28932649aa254a394899216a3dc485b24d514e4ac4487ca72ab50d53a91a888bb33cbf36c5da9ab34c862a9a991d48d444c222d1b43cd3378546471b34cdb53853af454b24d54456b6b0cf4aa6e2ee9240cdb12667b4d4e4dd422f45e90a4d3544ca556634c428f2a72225ea558b4f18a568bb29c3cb145d99451ab54d6496a324ea4fd4743e5234d034fe224fcbb46dab2515a679762b4bb2fc85b154d6496a3a8db1adaa1d4db3565240e22df) (br 106 (k 4 8 0x539425b97a56b6c6dafc69a9f2f) (br 50 (k 4 6 0x26488a34b29152851a92b2495) (br 71 (k 4 7 0x1168b9be68af45b97e5ea6511) (br 15 (k 5 8 0x142bb2fcb70775da9c56a8c96a722ee7e33a1e6facc5396ed3) (br 8 (k 5 9 0x25a46a32bd4a48b895ca89594a9ab28ba5e91ac9) (k 7 15 0xb72963785a68a640b59205a5fb272ab28a3acac9a68c93a8db948db4bcbf88b1462a14569065097e29d9268a341c5495690627d8a20da25faf42cd7a4f86f2f65288a54152c92658a2b483344bf0e2c55e859af46f27d294452a3451a03)))))))
(br 37
(br 77
(br 83 (k 5 10 0x4b946db37d2b43d3f24651aec5892667b4c51a8633e471b) (br 111 (k 3 4 0x94b545fb2511) (k 7 15 0x3791e67accc52fc6aa235d12a6a90a1bc8325296d255a62d3c1b6713a8c23c9120e2c94a479a489f9b8934452a13e7117669cdc955694253529111bcabb372557e4a5112558ab510b6490b5e8da4294d4a5115a8d36a885b258d545474e55a2b4d5215421224ab246daf4d54458a4fd0351cbb4e57f25)))
(br 106 (k 5 11 0x21e8dc8d535b4b721e3da7f4320c931624b96f0b25a9fa9e97a1ed3) (br 71 (k 4 8 0x12e5b93e51af5112c4c9) (br 50 (k 3 4 0x1d49512ac917eb1) (br 15 (k 5 11 0xc52150f0f26d9464a97ebd1d4928de6f88d53b2436d2b8a9a6a8a1f29444b1) (br 8 (k 5 9 0x17e3cb1431495b892d236b2bd11b291746291ac912ab1) (k 6 15 0x16658af464c5c51962751594bc4f2fd8a428428ad4ad65715e91923652214952e8ea254bd235922b495888bf29d622d0b33457a3687b2dc58ca5115688c992a68b4514a511628c54551a03)))))))
(br 32
(br 77 (br 98 (k 6 14 0x79214b72f4a92d40613aaeca92147953d32325116f9164456a950d5444bdb195a53c6f37d925acdfa38c99ccdc224796495aa392346cd387a7325) (k 7 15 0x991a633d3233d16951b43893254a228510b535926994d5e8d388ad44cb54df16a6f83fa648b10b535925db7cb54a8df132459be5aa54760cf5d96e6da64698fe4fa2c40d92df418a2a655d18469a2cdf2d6922648b2d4df9b86fb255151d0f4e64aad15aa11762ee564f8df224596486f966c91b4ea40e229495258848aec7f1b5aa0654ca550a4957a2552b2f4d54456abf)) (k 6 11 0x58ab4951a6d5166329aa17e54b14a135435506ad1188368d8c50d7a6992a649aa508979a73749495629a34f29a4657a589922652542dab3b))
(br 27
(br 77 (k 7 14 0x6f43cd507f5a9625eb4c878d651aecb733c28d9267976df0bd819aa698d38785d9a63f9789915a7b3f99e3251b2eccf6fa9c6fa6e929069ea84354bd34cde34cbb8799e6facc36d2f4864a4dc76184db5386d1d4910ea469852a29cd32ccb7194f2c510606d4c8c4612452a1aa5e922629424aa666e25a30aed3f46ed640c8b1fca3192bb53888aed2b5a83552aa4c2d296f82ed2a599b66a97ac94e64abf) (br 106 (k 4 6 0x14321edb48c5b9271b13b5f92e5bc2c87a36d3) (br 50 (k 5 11 0x5197659a645f966b1444c91d456a228516e888ea64b1495) (br 15 (k 4 6 0x29c7b28691aec538b75fa8c6f97eb312ad3) (br 8 (k 5 9 0x14f37ee2acaf446ca44698a42a644aac46291ac9) (k 8 15 0x36ca1aa3032ca64a52d31bf0b02d6857a6491b43e9a1bf034fd0f948b3888bd31495456b363192256b240d0b4fd0f94a2236d032ed0b252d3a7ecc81a166f8a720c7f2cc53afc8db7d0fb1e7c5d9b669a1634c38b42bd32437e0687ca497a374d1671118a42a2b59b1e2c429a264885a4aad17ed15e8a74a8bb14edb1858a59cec5896e1fc8b2c49337d4e40d0b37cbb5f90f599a7771a22b62a2fd455e8bd0d46d9282654e2ce6edb1e4bf628bd2c52a03))))))
(br 77 (br 95 (k 7 15 0xbd32a64354bd4cd240ae298da99189114a549309229517a2ed1b1fd8a4a4c9356bb3727e0654aa648514c615d89bc8d3b8ddac117876557981ad627d6b48e366d891a6529444d53249f5da9c354b2448bb27d2d51d5d9b8bb538bd116c3ac52ab50b54c8f6444833aa5246daa132b0a9a889229535592df222589aa1624891295194d52f5922ecdf4fe8e2f4c99cc945a9be3564aa1) (br 98 (k 7 11 0x21f254dc91a2269a9c1fe4a34e6e53b6c36d4e1d8bb51d0f928671fcd32ee6f2f1926dcf4928852a54f210c92f512224621c85d9d4854c831548d5488a6a64bd234c29524a3245da56ca2ea56b24a1be87754d3da684aa4a47c0c92c3d15948c94a495184ea1bd0f23d1a79) (br 89 (k 6 12 0x49499132bb22c45b3cb712a648f6d32141bd1645495215325b4b757d0b92af427c8f43c976486f36d7a445a6b512f4b97669a7ed5206df) (br 80 (k 4 8 0xdf2d45bcdc649ab251251d5629e9b63c9aa83) (br 83 (br 105 (k 4 8 0x15a4a8aec92349333cbb) (k 7 15 0x2868cab440d1b4aaa451a3422e0696a366daf43260613f81b26864994691a36afaa2b50f2489465eadc6fa36d5276918c68186346c0c73f64c0d234a86616d4a90a992d4c90ee458d6918a631a34f251aeccf)) (k 6 13 0x9caf49392b4ccf2dcbb24a88976ae9841fccf5d96e6da641fda643c4c9fd768b1764a511699aab50db28d9267976df)))))) (k 8 15 0xa129cd110653ab4a6a23451d48a8eabd0a76da5e5fb146d97e20d3729d62d50dba1a9634ca1c3cdf51646465435442f646d38186fc5462a4b3985d3c628a6b152511a59a15323a8512344aae32d4657a58d514fc59c3e522b44d254a75888d54ca32cd922c4bd2dc9743c2554ebb42ca310f628b143d2a42acc3e17e9290a62a64752c44a96662b24ca54d0b2cc6128d1e13e5bc6d0f0bf91906a18c2bb42dab3b)))))))))))
(br 98 (k 6 13 0xb68a75ad4f2a725acd8492ca44e502a2c645ad4f2d6551a54540dc4510bca369a92a5a5754f4965229d259ca32911452d4a59b65fa44814691ba991b5350f9ed445156b46e6e5aa4aa1) (br 95 (k 7 15 0x12324aaca528c8575aa5a94eb0ebd2f35e6796841a3672bb2c62648d3257649646a316a0c28328d76177632ce573f302489620da6aa64c92a49dbc81cd164c9574df46bdd8c9bc8ed617a45a8d5348d3992891ac4d5285515ac6c544b117b795386aca539285371432f4545bc8eba6049fabe30d849cac4a19296b03) (br 89 (k 6 10 0x929329511fb0ad497a7e8f93e2d61ebd1325690a5a9a71cc9ca1e3e255252d53e2d49ea1c9787aec52f2a4952f47e7e968bb52d1f4b67aa9b540bacb6dabb4e6ae25a9caeec65761ecf) (br 80 (k 2 3 0x51aeccf) (br 83 (k 7 15 0x10312a8191b48d4652d5740db6bd2a440d2346c9f5ed849154448cdb2a4975e891af5464cac41b739b0a5258aa2b514636d7ab7087214954c90210338922952dcb564840a1d4b4bc31a0630a557a1fc6351aec50d5357d3f8da56919b6d508b8da56cf) (k 5 9 0x2eccf12340e9e2dccf928cf57d1936d43b5ac4514b55d99f5114628d7691))))))))))
  · exact (br 78
(br 142
(br 144 (k 7 12 0x704aaea4715e454acca6a6caf932a6afc4be06858af898af9b95f22685a1daa2ab5f322995368ac508b53a6e40d364dd8a598db2cefa8916aa294ab28a559471236f26284d16a52cf4c5c8941574a714ac3b6ae4594a55d4ca3e89a62b5225f6f4dd7db684194f6f4deaa5546dd968ad1) (br 149 (k 5 9 0x42c5a94a3aada5b58a334a99b8c56acb4346be344a9678ea4f5552bacc952ad315aaa693303) (br 129 (br 106 (k 4 7 0x205ad1b492d74a92ba548ea67acc4bebec5) (br 92 (k 6 11 0x494c51192a6ce3e92f47a868706d574d12a50f9516aca9a2369527512f315254f696ad8b54dd7c3d8a934e96cf) (br 162 (k 5 7 0x344aab149ca7f190c56899540b32a8c94af932d699e465533d) (k 7 15 0x179544bcc8d395b519314a0c9457c871b5021b5533d0c597a4a232605415657daaaea52aa67b6f16d565393454d62a4bc31554e56d496ba4bd39688a53153954ed46898a8ca4a6b67a46553a727ea3a5ea18c520c8f29cad2a57d9ee645be7e898a90af96732369555d4a554dbe7a465250a9b7cf6462daa9665253465f8b)))) (k 7 12 0x163287571674b42cdf5150f246a7983a58ea56e9a978c5554752ab4d968d1a28b6b448118a3aa8aa99cb6c96a5e16abecb52f25aaad2da29285ab46723468b5d14b68869aa2a1a1c929d54d6d94b36d6650d864e4cd37d19556173f))))
(br 106 (k 7 13 0xb331485885c853f4d92169a56af0df2b34b1be69d0454cde5637db615d3e936b733c5b92a56a324ae4ab314baa99255e56bf2be94a2ec58189ecad039989e906b1941959927d192a715e53a54c590c4c1370342cdb5694ecd) (br 102 (br 146 (k 6 14 0x42d2d08cd743d2ba651e4d18192a99ab430e668195389cac90a7f471866d91e4da424a89f5757ec91234d8d1315b70f) (k 8 15 0x192689036d584bc91a4e50b8c891a8689b6c48b0c9b96b148ca5a548d13a8b6b14d13252a3147540dd46293653a32a51a23e97262ac2bc89512a52db487993611b661de65b651753465a256ca186d126d4b5d056d74b915521206ca15ac92052a40d0f4b4328a24daa496a0440c7f4687a32a5b212558a314a352cf481a5a13ed14653d2549b0b92bd1f41a9cc51a24d9d6c62336348862c0d0ba3891a5e9b9a3032073f42d3356828db636d86d12fb3d4667345)) (br 146 (k 7 14 0x10b117968d1a090f4cd5a62887b6ca340d3342d47a7ae45997268899c3cc951c8192359628c95ab0c6d95e216a530eaa4fc69aa661c868e1a24ac0d5b45296a092d33268d042965b614a55395aaa64a8e2ba6892b0315d81d5547a289e96b4731419ea5b098aa9cacc99092b3266713) (br 90 (k 6 10 0x9b36d0342ca502561e64cf58a5f8c525572c32569c95a648679332b2aaad1d4c996c4c18a85ae4a54fa72568eb45) (k 8 15 0x3452b4a8eaaac4c9f9224dd143468a3a92ab922e85854a433912b2b1524ab244ab222f94e52c3c6da428bddc87a2e9ca8e506576d2669592bb692252cb44b6569c923596188745c4b6564fa7248d646dabe81a2f4f29e4aa42acd35722072b2b4c937c4de573315290afb391929c95a19cad68a4245d8357c4aae6572d2a6a58a899cc990a5b558984dc0c235555064246552294af68ce457a7c5548d4b561465024aa442a6262e9322bc8b68ab68ac5))))))
(br 106
(br 86
(k 8 14 0x16654a2ed30a3cc4cd95aed0b2965d9a6db045a2e54aecb344c89962d39586694b8ea5c672e45c895a465f4bd9abb11748b4db72d12a598a916b2d85837a6ca1aa6cd08d5390649ae449a2db60f258a6c9122ea52e4af69cfc95896a4a89cad2a4bc9522c4a8dacd44e2e4f895abd4544d67330cd27cb76d88eb6da6475670f1766296e67a3250441d74ae8db2510e92ad63a09351d664bd771d33e9e232a0a67452f2b511ea7af3250fa5aaa31d5c8664875fa2cb32dccf0b345e1c5b99f6324a5a95d4d96667b4e2626c9296a99adc1f5364892abb33c255165dafd9b03)
(br 98
(br 142 (k 6 10 0x2ccaf1847d29d2530a17541549554b54554642751136f94e2aa96c85913a885a2681b7cc77111334d0b90ace879258182ed8c9b9fd7c27ebdd2d5b6da865052569a2650d1342e4287) (k 8 15 0x4853f45c9b42c27e7e908b8ac6bb48cd38b85da1c48d035dc5d4722e85a069152d144844a9b6afcae5a21edb242a9ccd0342e9e206bb2446dc3d475664a17199a0690a5a1255146aec81aa69999c9691a7525b472468ab91b68b852d4736c5555516da4555546864a57332566dc3c54c567a42c9f2fc5cae2db141318bf36cea2e4dfafcac6da571796cc49ea8a5f48d4f60625664cf64227aafb072b1671736e5b13))
(br 92 (br 150 (br 139 (k 4 7 0x27aa954656b336c59a5666a62bb) (br 109 (k 5 9 0x5ad0c2447f5396a92b4c123434c4b35388d24d6abb2c6399664ad1d89a46df2470f) (br 159 (k 5 8 0xb5a1a32bdaec8eab32b0975989ea1d52d316b0b) (k 7 15 0x12b2d68698aec12a9b95c4c5e53d49642d328699a26858928eaaf37c9f43c6fa4a5ad7c4ab3e5647513c791329cb5486e253d25bd833d1395ccd4f4944fad499a32dfb3943675614f52511d44d524956d4d9a65bcaebab3)))) (k 8 15 0x43ca5aa2a3a7ea7a635d6356d27e5aa32cd2a64ac919665bb6c2a656a99b6d387859a1c9318d530c667cad1722ed39989b1be5ad8cb8ac687a8f4f25691a525f64b5981852c9b81a6650db74f34e4216f2b20698d2d3351e273d048cbd1916b291192dcfb2317725818cd95259a06bb1175753f5da7c8ba16a9d8d47998795744f90348d76a3cf45d99aa3c954190d1485867accdf23d4314a8c9f426ca99ea4ab58182ee7a91a5f03131438eadb8797d2be5bd057110332b3b5128f5d08761ccf5a979a0afb3d15fa0ae2388719ee44be8b7a09915067aaee16431d)) (br 95 (k 7 15 0x12a5aacd1705bcad473267a40c91a295596a66448aacb5034ce4a8cc4c8c8df2bca1cfd179691715e5bacc9f9985da6caf8acc42256a648a1cfe6292a331d2422da952569fcc5195d919254b581a16cd) (k 8 15 0x263172a492ab32108b45ca998912244a52bd2aaaa4a4963b2b48c98a4a1128ccc552a2a2e90b4c34caf4ccdf95a8aa987d256431308ca4a4ab34872629144d1d9685a96e69cc51d225258a817658a4a431548b66a3a7d90b6c92aba2d65a3e92b54dbe5b54342cb72543e8ba96c6425656a99198bcc54a26d0b12a64982255525acc4549835910b4a9195498227d6b455789ea323264b0351433caf37e566dcb44a83a99f2b51cc992c86262566faa4c92145ba164c50b5a992609f42a67a8920687c9481a1e96a5e6dc663ab3)))))
(br 102
(br 92
(br 109 (br 135 (k 4 7 0x1fd1f1be92a3e9b23c629a292adcbb) (br 129 (k 6 10 0x26297cfc672b6949e46fd445d95f4a53e2d55b3d2529f8b59ed74122c52154e4fc795a9a31d15a5da3b25) (br 111 (k 6 15 0x8d1e4832142146720c73b1a26a9a6c2053646aa4b1244951368f24696a429fa7c9b93f4fa422d5459c9224c48f47d3748e3aa3) (k 7 14 0x2dc8318cb291f4c4555aa8a09c431fd2f0fe9f23e5a4e51d90a8c27ebbce52d5193c23ec65b1434fc68af28b96b63518a3235254d99ca9a96908f67314e2b56a14691ad45345d251224fa9e5a11a9f2c442a8e42bb)))) (k 8 15 0x2a427ca7475252c6b629cbfb5a56145475254fb7d4f2d443962a711992add370313f44d5325a8ecadbe5aa4b0b27296a9652e424d92d154b50815a90a92b449510e5f96ea954c96a3a92c86168b8b12a49545e261373f1546781a8c16b2b4944b4b51e6567b28d3e25651a46b527e28e5a57ccd2529e4218a8cccc15f3d57457d16674325a92cae2e28c4f95a51c5ca2ccc18d21a293ea728a94a4298ad413e4d9e4672bf3fa2d743156b1d18a8cc9606bb))
(br 64
(k 8 15 0x8d264a2a2ad72d45aa3a429223289b2ec7d42daf2508d5d93d42d6a2ed1326cc340d154957e9504c93652c8452a54a92562c923176189f11a9b8184596a94c84a924aa2d4d3f85892ccd3710c30d23968714dd2527c955a91b2124a5153799a96a1c5cc891a27c8d2556b0316a57c8d2d6c2496532b5d925264b513717c955a91a9f132458a24891a2d48d4a88aad4511dd2ebb2a5b6c529692a3a50e461328ea1eb72568ed0cc561892a8d1d8196126e94cb525476162d4a323a31a2e8d25451ac4c530db6d1)
(br 71
(br 109 (br 98 (k 4 7 0x29c9f2a422c6726e064ba1ead) (br 86 (k 4 6 0x1364ba2aa31163389b35c0d0f) (k 5 15 0x4c90a48adca30a1b45194f6724893e95a1e90ac48aaa4c92549b))) (k 7 12 0x16e4de561aeb737c52a9c2d47954532bf0a95f96acf4588b3d892b5cdf2fd370312a29552459365446722c9b81a8c2654a5b95e43c529625bcac87d0d0328da22d4b75f8234c54a92e87cac2c9230353936c3))
(br 57
(br 155 (k 6 11 0x2ecc340c4acac12245a9e0661a1648c61a672b5d8c326cb72a5b6c52563252b81afc4648ade4fa42e6262a86d1) (br 148 (k 6 13 0x40c314d1495872b20c254bf61ded1312537d7b81a6c4aa064da8c132af37ca368c2c24abf99a7a9ca1e316424962ebb05f62a4a899064a936db) (br 176 (k 5 11 0x35cc549435d162d8f64daf6a5c0c61b442ed2562b6c4ad7b22d864da26518435ad4b819b753) (br 183 (k 5 8 0x17e8b28c81a6c40d16c30d768c2c92a2ebb136db) (br 190 (k 5 7 0xc55d56d5955d133819b685c5435d2a5390336e3240d8a47da345) (k 7 15 0x45dac6297e68a4b2b52ca1a969b2731328c4d9af0b0b727ca962b6c29cbf57cb1aeaabd2d16bd82fe97034d94b26d035188b619335d892b16164951320c9526db7450a59b73d3452f49642878db42e2a2d622e9703206a330cbb42c44d8a4db6e8b9908b619434da26859466d84cd170329681a8c9b42ca5a16bb36e8b8b))))))
(br 148
(br 50 (k 7 12 0xad254819866db44576064aa67191036da17310872548d2c60640c95518c561895315b73d0a32c4c36889590a2e2b4a337d3943db72d045aa4a725c872d5a24a8d15685d2358b1515d1b6068b9b63252a255a325) (br 29 (k 6 11 0x2daa714398a16954951908547d2abf031255214c8b226d3330d52c51035198643d396da5685b44c4af685a329288ca9d2a29cb72d4a962851a54a95f8a944ca3146db45d5a36d2b42da257) (k 8 15 0x5a90aa721e8aa7a96a5442e62d713685c94193030f642a3ea74aa4a6bc640c49548532214b226cc354b1481a2685a562dca36d93943d2b61b4457d4e8c89b928a92328fa9d2a146952a57e11a4a9224ca9cbf0ea46932b7132b5136a96292344d332672b177175689ca1edb4ad0b6895c5d92a92a3221ea72ecb762885a6ca36b895a54a95f9134cd5a4ad0b68854a6c5152da1952c4abe954944293330ca74aa4b1912a92a32d709f36c96a55214c88d174b226cc354b144292a6d986d12487c23ea735d2a164a9629a214e6ba542654e5f88d484995b96a26552c5266ad25685b44ae2d)))
(br 50
(br 169 (k 6 11 0xb6a16afa2f314841f4a243a2e4a97e62cf443a2f2527226262c0c9536d212dad1b88db44d03af8a344cb130e2f45) (br 176 (k 4 8 0xcf0d729cc581a421d4c3689b745) (br 183 (k 6 12 0x1031b690a077122a689d485d7ccf1b661c5c29cd733cbf116a888b1ee7ea3818a322e2632a92a9f0348d363448733d1761a1623ad14f51926c9514e48952c514e4d9625bab5b745) (br 190 (k 5 10 0x30c62cf515474cf0a3818b733cb18990344d36136ad3148d11ab72c5b6486164758745) (br 197 (k 6 11 0x53b0c9b0d1288ea67a8d0b146db05399e8b52c6b8185bc0d3619f03255173454761a1624451ab5b745) (br 204 (k 6 10 0x4b50348515b89446da42296068722a96c5ccf2162b5b625f0342cdbaf89e95b911c46dcc4d1b89036782c5b6ad35e2f45) (br 211 (k 6 11 0x465251b6819529b254bf344afcc422c911d606c550c5b95b48d214fd03519861be3fc0d36859392449b2545a952c527e81ab5b745) (k 7 15 0xd10b781a161a2516d8db10a4ab45863448a314d23154a484db344eb71242858c52b5b6872968182c55a9ca9db661c5c4952f81a162b4834e5b75f20690b3c4c53d464bf286d115e3fb14629a2750bf81a16689866d8fee248451b6d0e50d2b18b0342ebe296a3146db8b99f37))))))))
(k 5 9 0x2be7d254afcc4bcc648b8a36dab4988d6bcafc988fad12069f8ce17f0330d763f9bec5)))))))
(br 98
(br 92
(br 142 (k 7 12 0x13925adf1be69e1491a3e97a970f21f6710bb3a869b86ddbd994def218c875367a34cc342edb211594bd2127c29c9f47d763fb6e862c669cf5254b6964854b36cdf85cfc0eaa6b0b41234b5909794dd6d27edb52d1396cac28a51b88b537c63496be494eb03) (br 146 (k 6 10 0x44e569f8afa9a3acadb72d1536da7e95c3c9f92d5b657330d743d99beb1ab6c0c9ea9a5348745c7544c3910e8ba065a4f4a2d356b21) (br 150 (k 7 14 0xa909ea5f615dccd4b1bf0b34c919a611abb27c13f9b51d767535e6634e9635e172144c59986ad8aca626bcccc327a90c8d771729a3a8b32b2bb16a9b35cc34a8df14b992be8b9524ab0b3789cac2cca724659a7dbe16aa09be9f2448d10e46922a75d8a926c4891ea76989fcc54f56e1edb) (k 8 15 0x12113135d396a49ce74fa256337d0dba08a24844ac0cdb46db414e8d515b689833ce4bb0af46ace5bcacd727d41319410a2b520689b7c6f98ebe43c40d67a29ae89ad48c87a2891ac324689d3c4d90a6191a89b7e5235d6b56c9f2425155935ea21985d0ba8d256fabb0a75db6ca8aaea5cae2e1b66756c4de66a58338b9396da42bb1b699a7c9093ed70db48d33a7a626bc3d0f3d0b19af2b4fe1ea59174fc2d52b2b9982a47d5a974a51b68d9c94f504d79093f36c4292a3e91aa0c868b4d))))
(br 148
(br 137 (k 6 15 0x5f48526c3449b81a66ad1be0b54596f855f464dc4a99c8d74e6aea28d74ac6ba2cb790cf42a672a283ecf643552f6cd8c35dcd3ada1690861b4cdf6d89c992df4dcb42b60725) (k 8 14 0x8b14f4ce2ea1ac29faec9b13f56d25a2c2c46b4d2b2b256d235667a29abed662a4cd2350e5a2547d2db7d12143db64850e3252b3d234b0aaa1a4992367b4d15b6da422449b5de864fcd1486672db189ea42b6a9a9690346aec4687b3911a91a2b0c5150fb6acaaa9155696d174d12b64a5150fa6895c3d450672ed87039ecc45f96e958b5358bf1ad3dad8f6256a92bcb5699364ac1f5164da56a9242b76193d1362f95d252da1c51a81256735d9254ae16d7))
(br 155
(br 142 (k 7 11 0x2fc5991369d2d4537ca5c544b5155d83aa5b71535156f9a6db186b188b304af5d913699836d8d32be865c5a736d8350cbb34e97211b617657d8d7b3269ed5e4237d3d68d25a5890aaeb4a5aa6a968b2de2b2b0c32be56312db34e9636e8652cdb60c6350cd38590b36cc32490b30c45b6ccb3f) (br 137 (k 7 13 0x2573955c8bd2c5c499958cea3993211922de57330af1fe9637d166998657c616e2afd5cbbab34b958ad2972b688df6d95952cc990cb434e424ae969c9b6a98ad81d546da061a26d91e5494b81a662bab4a5ce62e2caaca833951e4345) (k 7 15 0x2ed0b48d17099c5d66a1a4625a52a057648d4390a7e22c6b5ed5b2ed1981a1640d366dd144cc2ee669fd667a4e53fa689fcae5a8aa8628695cb443d544c8a236c51b890f3db195b1be578e6bb11a9151e8ac31178a857c56fa54cd140d1720745b68bf36d8529668d145756aca2a7154fd03aa8db45e9a4cd0345d3f928d330d3327c61b4469ac6c7b0aa1986db45e5b31)))
(br 169
(br 64 (k 5 10 0x1332ca5049cd16fa7d1453e974bec5457d6da2a3418c87265175658627e8a34dae2bd4b40e273d) (br 50 (k 6 9 0x5391ec34c55b35ca5aa22a67222d5190c4c538e244cb24f44d9b6ad548439b6ad5b47d68838cf56d90d1453d4ead8e315) (br 162 (k 7 13 0x5b4a744c6d94e89aa459986a1a266da069529a46c84d12fa5c4d74e69a35e7a469cc9c839a2d5b26d0b6b92336d3e4f68e2a5253455a3b0992345dbe88db695f45e7a242d74e69a4927248a8e6b95a57) (k 7 15 0xa0a1e81a676d2b44e53f12a53d8d59618c334d034e53f988d36b8d70b5959926bc8445d4bbece6260ce995c48735d592069ca7f3128e4acc935e425f673131d881c4c4e74b3135c922569ca2ec31be81c4c89b5caf3d29681afa56a7e29d7f1c490a72a5c4d5b9ed542c64aedb3d619256b8297a55b67a85ccd3998d3453847a6cc3244ad9889f244adac8b342e9e30d0b53d5f15))))
(br 162
(br 57
(k 7 12 0x29e6ba3a8fc2c69d0c5553d4a8af53c8c37d66698994d96737db74988b18c9546c4c53ada45ad692b0c6992351d33458b62cca73d8d3bd93658d752d692b4e97032468fa66a1a262d8d645533b593334d03a5b4461a3a2fcb32de26db)
(br 71
(k 6 11 0x50c265164a96649c4ca1b0c3d8a745933ad8d3a58bf56d254dc0c485a6294d781986d108b599871723a4393634cdf89986db)
(br 166
(k 0 0 0x0)
(br 43
(k 7 15 0x26cdb52d6d1b66f931818b32de4251da3130b2164a9488a93453f56a9c619c4164d146453e45131c5258e965506da0a28c96a7d9e9134765a103c88b2389a28ca4b1d5b45da16a3cb49a121438ea4cc74c335cba1451718d1a81)
(br 36
(k 6 13 0x4e62eb88ea289327d1343193228a331d5b4476e2dcabe8bcb4318bb35c9f8ba34174db1d51d54991584a71c6423231d5b44d4b5a21d4b20ea4ca2c7736d1a65)
(br 29
(k 7 13 0xaf9330304e626b32cc5cdb0742ccb730caf8990e5f9b6d105918d0336cd18989ab68e2474af53c84898ba5f91d30db6a92262ec90b5c9f9e8344dba09f6da1449a10f2140c1c64268a648fd7c688e289dc63a13e8ec84afcfcd145e5a1b6819a2514cc631ae4fc5d1a81)
(br 22 (k 7 13 0x11798c4c5f15aa758471117096265f89e2fd0b9f8c3475b6a90a92d4af29da6818a7599866db4481a2e4e4db40c46b4626590be27b913462638c84a0ad24e6fa25e90a6668db51a2e9195548ba367a27e6daec465258ba7e911a3479683aae30315ed110eb8b6caac863a81) (br 15 (k 7 15 0x81a166ddb55b1666d88d215a230d522a4d190c4c2b50e8b93248a9c21c912dd66819c4898819b6a756c81c4c714963a34521b692516a8c9f67a11390a2e689f65a0713450e4953234ebeb8c756d216699366da2661cb49a12a5994e4cb0d1313eb3abc909b71d2e8713455f1226b93f1718d1a81) (br 8 (k 7 11 0x1525291a510ad3491a2e98c30da22ccad6da1c22652964d12a55a2a5af171ae36d52992269c9214949fd7c990e289b23718e851b685a8a232a327d15f474995a8ca8c9767a2beb89331d9686313e52c5d1a81) (br 1 (k 7 11 0xa744c7114a4c96a24c8b264fa29d1ad123a1c8a22e94aa907129e3a6bc846189123626591324febe44d91b88b89327dbeada16a28aaa8c9f67a2957d1b631abeb8c765a5f4a51452d0d14c8d1af8d1b8c749a35caf44d6d2be4cc74ba1453318d1a81) (br 183 (k 6 13 0x30da26d92f4ce06346431310389d6c6da7e8195268a42a715240cc368a427111944d5b1c5258e917b688c9f67a36cd145e5a1a290c756d22f2d268af1b71d2e86345d1a81) (br 64 (br 70 (k 4 7 0x9f38a32689444893f171225793663) (k 7 15 0x35355345914655b44c71494b8955465253edf4b4a836d16a4ca4a2c2b5115d3d55193ecf4688b2a8f214fcd145cfb2d0db48468dc63ab68a3c84a3cfcd145e5a4d27212ad744caf9eada40c9ec8443b6e3a5d)) (k 7 13 0x5f44c56a9d6111a859c44994a618f62fe062fd0b9f91d6daa462d474ce2691a0644c7129d66619b6d12da346263894f211b64f519346262dc5290a548ba46c4f2252ca8a8f13bf896a424f5034e52fd3c4eda21d17ad9644cca5c5cdb484d151e2620713ad8d12a52152c7b42ce21b6ad51c2cc748ba7e6da7254a454fc3)))))))))))))
(k 7 15 0x8745e7ab2aaa2651721c5d89648d64a1db65a9284cb072d45c5d2369ec315b16aa0a545aab3259eada4f51ad708b85936618c6a2c7b5ecc6d6c8552c5fa6e0640cc36888726d1330db640cdb8b81b681cf4439b72db1a9ec312b45e5aaa917a68959ea4b3116e69a2e4d93d4960648616d7b091d30c61a26db2cc26d515554da1a5e99ac3031866bc5efa8f))))))
(br 142
(br 86
(br 155 (k 6 11 0x44c5ca274b51429f2d51945535a65db6c34cbb6dc5452cbf85976b1ab6a189126db62d525515733f346bc8a72d465164a93462b2b) (k 7 15 0x9cb4d1516e5fc0c81a173f17edb0c12dcbf818c12fcb7899668584d9d5835349121db68f0dba2a7e574ac2971342d0f6893e09b51ad48525abb4945ac3db62cb31344b548d4127ea5a62a0c945acf452d4798a7a92e942d56b9ea4b452caa2ce450c8f53d460610a5aa4b9954454cb656b9))
(br 138
(k 6 12 0x10342cdb0b3959b65f90b36e6337216619b60d3aaaf74b4852b16edb30e6e0bf85a426dcdefad110330da26da1745)
(br 70 (k 7 12 0x1454dc3ca26346beb91729be0c5cd345c9ae68a1c4c43eaaa47b466e408409c48735caab468a207311a2988d42a66268a8a7d15236c9f137034aee259e424ad13af89cb6c9f4852ba684dc0c9f1fcf572b5) (br 66 (k 6 14 0x8cd148ccdc89166369414095240f2210e3ac0e32b908733c40d2136d0ea699f3d0d57228a5c87154cf4fa51481aa881ae537988b9205454de4ab5) (br 155 (k 6 10 0x55cd348ca537d450b926252da2aaad61661cfcaaaf66893d9c9bedb4acbc9a250cd15a94b50cdbaa8b72d4bf2e67b21) (br 162 (k 6 14 0xada3e0ea1d1a6a191f3fa972256d1fc2b441164f966548349c4b9b899eb53eace40e7e6dcf49ea5a9fc6456cb516b3d5460725) (br 190 (k 6 11 0xd10811750e137793a99e594d2aca90aa379ce939504fa1f5652730b33c34b4d5f988b38d39f9134e46990a06225b54da1ccf9e89b42e4ab9) (br 183 (k 6 10 0x42c8f52d0f1365f84d96ea55cc0c8b1728785aae6062e6baa9206296162d5533f0812a572152b95aaaa30c61ae5a32113147d46619265f93d4d94edb) (br 204 (k 6 10 0x10354cf43292140e7a811462d4d1226a7af879a689b2ed0b4399ea51a6239525ba324c451b4c81a5aa95a9f42d46381a1f25) (k 7 15 0xfa52d2fb6a7b2143d3f0b2a5ab703233d52bea6f1426e0627f7590ed44f64237da29fa1e81e14baae2a8a9ad48face92d43d039890f2964dc84baaf3039ead496a96a896d4bd3d90d942d60640cd136e1f25))))))))))
(br 138 (k 8 14 0xbb2dd0b0b13ea5a81afc5993369a5685b5c4c5a62bb3135d4585abc2a531225ae59b0c549034d89b859a22a4b326c47cad0b6b86b849b5da30b579534ac3db12a961a544a8a929cb734d86489a212a8f09b4aa17456ba146185b54e4daf6c3216af4a871216952fe4acf5ae8d044c0d172545bacd86092b4cb730d67535bc96cde6213e1a68596f2559a627d16695a28b6a5a9bcc49692b238aaa7952c30b53ed15a223469ac285a3c99a17456ba942dcca2fcb7a994f9491e4dccaa9f2923d3626d5f438d342c42e62a7cdc81a2e95a3d4a13f599a30b2ec68a2e54b4d2b5792b129819a64e6566542c4ccca85dbc8ba5685a3daead) (br 90 (br 158 (k 7 13 0x6b8d73264299c4ca896f4f0a55db1a4cdaea395b450d3545722ee218deb94a5ae48d17172dba786bc5d5d1af210ad35ccf5ccae262de6fc8cd352d130c35d93e6bc5d6736e6fcfc28659aecad5ca26dba282890e67a2e234a54e5a6b916195a3e632d) (k 8 15 0x42ebb4f133aec4cafa173127f8d26289ab4624ad8bba1b6d335c8679332b13795aaa752b4c98984aec289ae5252fd86294689414fec2929434e626a7ae4858b9b0913aaca5ae2568992b3445db6e861451321ccf45da60874f9763acfc32b71a5a82db4ae16b92becb8db52d13a196f611b650d0b57e7e8bcde632d1515c9615e5556b8db10f1d5615ccad174de621a26dd0d5fa788596f3340d4f0d169abe85cc64b4d1a6858bb35c90a0667a535551cfa3471a1b681c84afa16953469a40d5a4cd5f34d0b04aacb314957289986db24b172265c8db30d1392c845996eaf8d72a4ad52da62b6266db465b45)) (br 146 (br 74 (k 5 8 0x44c6b9729b20691a2719096ae642958a368c2c9b9034ad133f8b94da324acdb51616ad) (br 86 (k 6 11 0xdb2ec689176f2966d9a34525737085b5d676893e95ccca2a633f262a7833eba2c994d1a293f5153194a6e1f48f5e495a669fb5c6996f3153d73031032ec8f6ba6235d3136c9f345730f) (k 7 15 0x45b4c17745565136996eb316689c645991eb7a6e40a24899211968a9b20642c7740e429692b28b0327d174791916e859367d1b502d72429984399e9b34cb79e917ae92b48517a6811279598a2d342cba2dc90a2ed342cfa504ca13f2134c5bacd3f45e5a40d178cae423d5550519186812e537368aea96d326f0b2dc89c665a555194b69ad1))) (k 7 13 0xdb45c898d3b38ae2cd4b48ca5b4cbb8b91326cbb6d8db9fd1442da2898a5b4cbb8b9136d9559586dc5d2b47cdc999a656d0b2ed3f6b84ac4d55489361a66510b3292ad14fd5f290d368a16518da4d9b645c9f07d2343554a965db6c519b6d1a289f514ea146d127d4a1b66f3452ab9)))))))))
  · exact (br 140
(br 129
(br 106
(br 145 (k 4 5 0x58c5cb6ca09726fafccd) (br 146 (k 6 12 0x2ec1b71a2c8ded98b32ef16204a1505373f27a6d99b4f1b666c3d130bf3367ebdad2204c6a53416468b3b) (br 148 (k 4 7 0x171184c12a232676ab8bf36e7ea3d0517) (br 159 (k 5 7 0x8727c2f67a66d3c2ce7a2e57e66c5c60a76df17f41) (k 6 15 0x2f5835743d512a2df043cbbb1dc48ba1e40d44c19ed3c37e775513ba8d3454677492a3472a2a3a9f4509ed45638b9bf430b9644df43d5b55d51a195b55e2655e2e30eb3cf45cd5d5b515519da8f41)))))
(br 148 (k 8 14 0x5554956c57e4aca95b57e8345181a2da4d8ae2a093d314bd408cd64d5c6698a6dd449e9414f68a3372ac28aeb6d671e53d62d1c58d579e9926d8cda3c3c16564a8f5714268b2aa0d146295a60b63519dc4cb799e3244f9665f99a62a6c6297aa2b6dbe3155555d45689852f683431b636ea25bc9f1fccf19e61d6cb2e6c7b27a64decbbabc5c9298a324750d1c8a748d24acd28abd322c52385cd6ccd06f92a8aad314ba2b545183252f4c518ab92769d13d62a053f3f) (br 92 (br 77 (k 5 11 0x28aa51b6439465fb0c27599524ad204bda093fa8c9440b7c3358aa7) (k 7 15 0xb2a74c52f43491a2cd7124a9e89a46a04899b66d2a54a36ca9629315e8676682f68241284c14ea14b5939495b629ccf51e764ed4750d39ad85f94edb34cb316ddc4f58a1a4bf4e8c56696549492abab2b1732494cd664c5da92513f4ed8a92d4462d6cccd974e544d115b416e45fdde8a43)) (br 162 (k 7 13 0x1135942f5b651d1c22f91488c2de5475094728f77272bae35a2204d153468dd5ad526a33b22e56d8d546774108e2a549204ba4fcfc27eb6cdaf65dad66355ba78afd6c4fdae7e10a5297a81244abaaab58adadd058d644d19dc94186b1a76b656f2237d6f17a92a0457544736d8adba92566c8c0d2a96b54914a62a06a25245298a81625433d) (br 78 (br 197 (k 4 7 0x11744c5f67b3f50d2315bc0af2a09a3a8a7f3b) (br 204 (k 4 7 0x2456b5eca0965a8a1eba941b1a7f3b) (k 7 15 0x13d48c6697e33d8659939635755453f215473b0d12a5859deac9fa8e919890a3bb90a8119f41282699da2c4ed82388aaceda2508d1204853d866a7b3b33c6945e6c2357f9d97f918856367b6b149a8951a1a8e91a4a9eab77b151409424ee829b0c6dac9b66d7b9ea476f))) (k 5 11 0x17b4c58b5ac5ae634756d492b6a4c5cc690a4da92add0c8ba8f4110ac693725))))))
(br 135 (k 7 11 0x12f344c33341864dae4d55e86b22dab62d662b7292e5a3132926aa7f3b09ca7b4fb7b162834f9489eace5ba5b4f6a866ca4d5a384d97a669a32920462aceb7a3ec5ae456b56b62953f615a76654918aba94f4fd495699b2928245b0a9fb5676db) (br 156 (br 162 (k 7 12 0x322912858115f55e865062659677172765d8bb6dd9c5e99ea6a2eaf8bd6094229adb45e835d2beb2852e0502d089dc4cbf4f4a5234ad3354236c244714793abd08429d7a8160d24aba4656e260df506ef636d856b6cc6c4da6d1) (k 8 15 0xb317b0b34485c5c698c56fb6c5d4bf3361661867a82d122e2633c8b918abac717524344a9619673f9d93614f4be277b56c68965a48cd8ba7f0b1854956568c8ede9d0ea4f9a292aca182a32ec8b99ed321692cfd4a42c51da66fb6c97cfd8a1a53a3459a17559686db18ab2a4a2949dba8d14959a4957f0b15b68885d5d6758d2f8b8d36dc4c29cdf6dace9292547da323b78a5334856558521637db642e7ec527b250db2f5176294a36cd1ba92392dbf862ea752744ea7e6dc945d63e36c9f4da944f9a292b3412260b4c7337c8fb1abb6da5e2ed9ac5da868d8caf23e91b7cd32eac2a4b3f0a73451737db636d17858db898d191dbf4eb914f699769f84f97e6f9839fb6e861be69b6cad9b6d11bf49918bf524db143336ea1377536ccd5298b3f3064fdb6d355e1645ca4a9ebdaaf0b66ca49be9b29e6fb6e2737)) (k 8 15 0x1665e99ac31515c9022ccbd314cd9484dacdaa4a4811315454ed5152489865994f6cd63539365193eb952537a1b6c4e9aa2a57e4489f4d84f99a4edd4a18fb45355726898b0b22e2f4b33444a67e8bced8650c6324ca29aa9722ca2aaa152bd3342c936a5b1a8c354b91aacd9fcec3571a8faec519666186288f912bb4f2c69f59686df6d8d10b9569025e94a6a85298ad114aa730e86db1a22b6b613c972a57a4ea8da62ccd326e94d74176ad2e5466d98a6b97e66c5c5693a6a8e65799a36d363557262b7c26e5c952a336ccd52929aa98ad1858b8aa254d24a48c1a2a6253e6e1ab579dc5c15a6f1654a62a8ad126ea78b2d0d4f4edbe514a7a76df4bb6e272d))))
(br 104
(br 148 (br 198 (k 5 12 0xfa54e84ba16ea39b6d0974c11a6da1d54dc887d1a56d34e62b50fa6996abd) (k 7 15 0x1a6b5334c52f4b2a9a2d4c32446d922adb68bdc2869ab6622627d06a258eec51466dab45b96abd292cd218bd334aba9aa0a62c529a2d4911b648ab6da989645ba32621c469206da4e43a1aaaa28cdb21d5a2dc548e23f96eb53e8b765c7f42d9a30caea9a351424b1dd8a5552d34cc55e8b716d54ad45ac2cd3262cd142c518a69af7726f09da2ebf818af2d47d13785abebd2b54646cc5499a777)) (br 141 (k 7 12 0xb3abec29b1264c5336fabad2d5717e6694e41a6f5529a5c5474feb6988b7316ce52ebf390bf52d13ada7636cc54fcade166e9897536d77aad046d92636cea2bcd768d0220cdb44caf35cd330d7a226db1b64cd2d5a0b75199f4b528b76354b57d9b49) (br 162 (br 144 (k 4 6 0x44d2b2be28722c2aab4b20777) (k 6 15 0xa14dd7d052984ca608b89955a3885ba95225e91340d5f2b65eb4d022b6d31d5422b6d328e445698a5ee1430d1340d6e26429144b528552654a344da749113c6aee8f9134ee9741)) (br 64 (k 5 8 0x1394bc61746bb8abc2d6344cb6d2e7337089ddc6f2ab4b296a53366f49) (br 155 (k 7 15 0x14aa31dccf29244c89d054956b62504cd486ea3890b58cdb26262d2d5b9c8ad315326510e5199e629395a99a33d1e2d296618b22dd5a2948921d6a4e4996290b668a333d1e3b11e85913a5a7e3f88f699be4910ba590b2a55e3f8db699be265415ed394ad21628c3669cc44d7358cc336d3b5192b69895b15be57) (k 2 3 0x10b40ccf))))))
(br 98
(br 144 (k 7 12 0x30d0b29ea3a73131034ad4e4aefe52c60d3ca3ce4609325ecae27450e24acdb5394142d4b51d595752b4c626d52568592b89b2253d2f4fedb2913f2bda65e44596f6d4a4bcd74b597b459583fb4d57182df0ce64abe2737) (br 160 (k 6 13 0x1794a53db1b6d0b46c8db0cd327e948adb6cd36aa365f1b6619a68da9c34d1b4fdb69ecdc44887ced3746db713) (br 152 (k 6 11 0x2f51757445ca92f4e236cbd538df45d572a55db694752d5d2f626d52baab95757e7ea3a9f290d36d90b57ccd9fa2f3722e6d89ecfd674ac61b6d175497b1b) (br 148 (k 6 14 0x5c485686dace964b6a8a5b5695654553ee210254db577dab52711694b5d96d6e2cea442090220577215a9114e2c130643a9e9bacea114f272acdb6e25c48ba9f85489439115db88716095d50a9f55) (br 180 (k 5 6 0xb8cf55d1aaaeadb2b4b461522516e22857d5c60739) (k 7 15 0x5eace8bcf52d081b6b0a284c19eb54305025e95345296b688ba067a9697a54c6c137c2a7aa13062e4f985598b545ece13f1b5f56f9f8b6a04455f60636cbfa065e5b7454fc85ac661ab645cdf6da2737b8979185a2dc5522f29111a9bdc57b39))))))
(br 86
(br 106
(k 7 15 0x9b2dca981ace8bd0447d37d08652d48b94a4ca842dd428f8c4214b46d94a51b88a1c099119e795a449a272d2d38147ca14891346cdb20659942b72266db4e83490b344ebe11cb553da6575a352d4f51d590ff4985cc42d52da4ab244c54a2e5c566b51528927e620a7a5a7aa3cc559c886d93f31c08db2a51740d236d)
(br 148
(k 7 14 0x29f55171a4a842348f675429115d61d424894e6f9938110b2dcd336e93410d31a777a4b04a494f0bd38d2451b8b020ba2891b494894f45d439109fa0a9e4fd4f1666be8c5f9b6591429b5de93851478195e8d851c6d13af8afb0f3f4ad3b44d378589b4dd4f2bda73116aaa851f32dc949caad49f5966211b71c8871c0965644826057b595914e54f48832746bbd25836d)
(br 162
(br 158 (k 4 7 0xb716ea550ab371604565a6c1) (br 164 (k 6 15 0x11b19445d032a4ca8d91ea106796e8d564210b467944c897581264ca52e36264bd47a4442cd347a36c1) (k 3 4 0x26e8fd0569)))
(br 141 (br 160 (k 5 9 0x13f40c564db8594baf9a74916e69a6eadde434e7e819b7551a73d) (br 152 (k 5 11 0x5f9ae5a9365b99e60db449a2651a2f5f12645d470b22ed3) (br 156 (k 4 8 0x6dde4d722e646f2916053d1ae47b045262ea1) (br 180 (k 3 4 0x1222d664a1) (br 164 (k 6 15 0x4697a6b83e9366ba34468e4512f4922fc9b34cbd3345a328894b52371604c88b2a105ecb53f4de16af9a6c1) (k 2 2 0x4fd3d)))))) (k 7 15 0x44cb308b2ce930b22697b6c5b53185c5ca0a5f0310b98af21766f9a7316daf68b898c2e7e42d139ca5658cd31fc3f8b4a08ed991a6c1a493f45c3899d2855521d83494e46d9a689cc493371b68ba06a091750834cdf98b6d175052b1a62a4ff499b9944fd171b61b70b9fa2f319b845e6295cded245eb38b)))))
(br 80 (br 106 (k 6 11 0x45b4c5ba3e95a768993f858679368fb4c21da681cfc43b04b1a2695a764d952afa4acc2cd1b85afc22da609b8189f93d1fa5a56d32a4b75984d8ff5f46d7f3d) (br 102 (k 4 7 0x11730d7e53d7cbda7a98aa50b) (br 70 (k 2 2 0x8716ea7) (br 66 (k 5 9 0x81264409333d09f5b88da07396993685966a50a9484ba4c94b31) (k 7 15 0x54974515655c6728126446e72d8994a6933550a92e933a905994f37343450bb1ba4e74408bb911395c499243375bd1ba4de45b87f1c4b7409333d14146c71304ba94933311174793e8d93940845902d32dd4e34d3742cb716ebaa0566a5))))) (br 68 (k 8 14 0x30d130db52e42b4917a0cdc5b55f9ba173112b36d4b44d0b9bd24ce8d6b38a4d7d0b988668fa46d24a5bc82666240982c8ad6da5b50b0a942e9749aa89894b6d5eca0aa67a17a54a07310df2f57e8124452d05371b16a5b8b74f8988fabb36c6f9b647c4c935cd4ed51525290226c4da94a92de9242c85a057a1691e52db8d24c11495b953411b6899525b8bb85cc5aab31414c6360bd5baf6306da85c6e92d7) (k 8 15 0x1c4354b35ad2414eb523692c10c1b897159903d8ce42dcca2d50230d1e46ade2cd7a2fad31fdab210e26091b9c8d390adb811032cd6e1aaa74dd1b698a754d04526e29c8a5234bd356424dd1ba0a6ca69329cab22f49990b022de82608b76aafca491b6088bc6e82908c125721a2b5c15c4f9c529194995a97a6a8549924694a94db4d52528d94649a2661d7c5a982649324690336d4ad35385baf4cd3545babe36da6a7478b51875a9be7113927e3639a5236cd36aa9d36337372e2349f5291526490a16d379b7714f56a608859a6b5304b73eb54478614e4992b8e634d6d42cb76aa9469869b168f858b29490b2ddaabd598555578dad4bd1b15aa9ebaca5af31)))))))
  · exact (br 138
(br 107 (k 7 13 0x45d2f10b459273328cc344c9e92f42d47336ca14b7d634c5336b2a68b8b2a2d57dc4d1ca7aee98d95595351718695cbd7b610979f4cdb2892df4cdac8a12d4cd1a6a5a695d5368252cc34ac95c0ca0c4d7b45095336aac2ada13695a54bd3369219b2b19b0b688b69f4cd534bfaf58b29) (br 137 (br 148 (k 6 9 0x26685d543e8ba5eacc5565664a9c6a91ac890b668b5234cda4a842da7d5756a2dd0b6697ad1195b68566729ba8b6d469556697ac5) (br 160 (k 6 11 0x344bf2d4d52969baa654d06879ab5d24a2fe324a854c3d8a68895314d1a28834e4c99b8c56aaf499883b59360a3acc9b879bf532a6bed5db63557d3269620c6db266f3d) (k 7 15 0x59d9462d64515575c54f9ca624e66695af4beb242fd4957d3395992d512baf8b7cb98bc490f324db8c8d52d46ad745a9ab3d11942ede0de5a9d440a0d0f3eab22649b6aaf56622c992ba3267ab350842d2b57aaf251aaacd74c30bd334d58590b33e325bccd7e2643561ebd055b89aac95658a2f5a347))) (br 102 (k 7 13 0x1aa94c2c4ce172b256c322f03119998af61858cc32668f534ad174a5b64dd2f22d174a58781a9c43e0636e5699894aa4a161a321b72985b443393e51576264469366da3e9a9b8bb26c556c6c3c0d0b36e52c5) (br 97 (k 7 13 0x8fa2cc529c9b1170a7a3a5e9bbdb1645947b58c54a5375dc0ca38c59b853a929bd1d4d17e9fab2a2d06a694b6c9b8b33a883554a7d1d593246bbd820cc9b1d0547b585658aa4943295dccc58ea698a7e54e8e32347a294740a6e29cb312a9bb14a1346532b) (br 87 (k 7 14 0x6798a53a629b131648a3aab453ad2c2f682b0a7e949aa52c9c8a6c953fa3accc5a2ab258c6517d5e992acd2d175153f0bd144a1234c52668e64b56630b0790dc431fd39a2a62355292fe16bb09f32464acca134616355374f576a58564c9478c9329ab0b21642cbb5ed1e633310ba99aa5b4629a2ac96d3569a94b4caca9a94aec59c2e8b2b) (k 8 15 0x9fd1d4b17a5f98adb2eca29476acac5ec0c6a93f5998b0b2da5eabac58a3d4d1742cd114ebdbe88bd4ee22325aaf4a997a46d96c20fa5f58d5ed1d179b93342ca5a2eaba9285d74a3cf5aa24b474bd170d32cceaaa93f4b13d2549b284b333da6bb22ea9a9a4e555978c54c5553468f0308d2f6ca6a8d16456da6cac534bd59c2e8a22f5342cae97ac518ab697b61354272d4982629f54d2f64a2f48daa88d2f6c2a4d16b22cb4550453541a2c0c51d396990345c69dae6353165a29a30b4ce9ea5))))))
(br 106
(br 137 (k 7 15 0x9ea62b093d63682ba90b51d9b636cabf88dd1d17b8a0c53cb5a8a52d050b48d07550bda3a2f25282a3933506aa51d33929d4a095f48d179e9312473db2a4ac94b42cca527ab9a094137d7b5ae8698a5b0f) (br 102 (k 5 7 0x13340c4daec819768ba662ee4ab915550d31918bca676348e3651c5318d1748db6a7) (br 152 (k 6 13 0xb1c8d470bb0bd5db7cd3919b6a98bb51cdf85a374d2466985ec8d762e61629e6fc8d0ba3d144f76a28b6b53cdfbfd546d93337e164ce2f2d) (k 7 15 0xc1246bb176aaacca127aaaa8ec5069cf54755646a997b2ed534f52399a1648d4123685d1c91aa77f283551669fa292350d3342c8da8685adf45b1abc0df29d255e91b4515fa2cf52d5368eb8891d35254cd2d216a1a0691a83450db815d903878535472f68345123a7cf52d4cec6b9))))
(br 102 (br 100 (k 4 8 0x9d23ca553d352d25e85c94d7) (br 184 (k 4 8 0x6fc6cb927aa69ae52a6e5caf4a6aaa96972b1) (k 7 15 0x13d19d5c8e24e4d2e2b13450aa344b93151a2348a2e4a28aa4284a973a16296daaa3472314bd2e84a8aa8dc494516d8d97f29c7d5b68a2aaaa29d8a8d288d12e45caf49cd1555494d246c5ea748923c5fa06619769526c5e8d2b935cc53ad344a9a2314a7584a4a4ab6c6c4498a1c8d29d25e8fa6a9428f2342e8a96a5e1b68191b2752585b449b13e87a9c2ee8a92ae69ab1))) (br 98 (k 8 15 0xa3a17655c4bd0bb8ba8e1ae98972856c4b8ce5175e917c487d35ca54c45dc5d9230c87c4cd70bac90d72e9f45eae435cbad8a94c1a0cf42352d5c88dcf57f2e6622e5af4d085d3eca20685d3da95e8bdcaa9a53e82535415c95d4dd3d45d2f507020bd57e8f6545c9eb1b4189c949ea5a2268daa685e25611372e4a7409a3395e92525452976a7072b91728da68bfd345c9529caf42165d2729dae99d2ceae94b39495ad5ea068345) (br 150 (k 5 10 0x1256c589a3af4a3b2571236a2a1692d346ba2699c5c999b72f) (k 8 15 0xca6bd4d1b0d79ce056d2373129a9c9ae4fae443e2646e6243c9f5ca5432459c3e2646e62137532ed1b1929d6b97d505655c53920572a512389a9e988a0993134c56617d136bd54204712e67251ca5be95527210d973a35d8236d6b2ee2e5f7134509cdde3651e16818bd51d2f998bbc6d0b40ca3a5f334e90b40d1b5070259503206db2830b1612e45ed1ecaa9a5f33a782366dce57a2f5624a9922f4c94ed1cb28b793a5ca366baf4c9a3cccbea7a1727d2fd7b4114159d4f36e726bc5e265bc9fa2ed3df4b7a8e9d05aefaafaaac4ac31b2df13a39538b8df45d1b0b9a3a36283398bd5d4f85af4a3d368b25))))))
  · exact (br 140
(br 138
(br 102
(br 95 (k 5 8 0x284659769f0b2368c154676a9a9a3266b030d727d42bd) (br 107 (k 6 13 0x1354f5314ec60cfd2f28458a421525ecfd35484b165a165ad3b819773308b4b46f486062ee665599685d3c9fa426d81e569185633b81903608db42d9325) (br 101 (k 6 14 0x4c57913158af5494d44ba1edb16232c842aea79472b666a2a1f3f36c51cb297c84a7cd6624c48e46c56cce3ea905ea2c97a3a6a5294e559524cc6725d1b2ad3e17b334d4a94861e4d55aa1) (br 80 (k 4 10 0x42cd3059059a3b42a6d25291173581952ad) (br 77 (k 6 12 0xdb41a3eb122447d629f2ecc9090b249f98a3ea904d5be92c0d1f11f3692edb588e2989924c552ad) (br 86 (br 84 (k 2 3 0x5954531) (k 6 15 0x265565b8ab294892dca725d0f6d91e8fac436a7ea4d453108f59d1f2ce47a3edb58a629f058a626d43db6c9)) (k 6 13 0x2ae426da0cfa4793138a2c6d9329f17658a24a39762ed7a2ed3ec11b6c908dcc51f23db62628332616a9)))))))
(br 107
(k 8 15 0x2ac5fa4299913485a264847ced9b2831b26c935892d5046f23696a42d153c21d173354c0c5aca3c0d1615c5fa1e8b07d346dac8933a498d51cb192ace7622d2f5ecaba8e59cee265ac97c4d260bf45ccc2fe66b31a290abe162af038d90f27cb344d0b40c2fef6c6a8b1b6db046d92610e8b242599f53a5b95e40d2152836a7a5e93a36d213295b251032f47336cb324e4aa7935484bd999f5624bc4848745ccc1e4874bd174f12f484db45d0552bb)
(br 137
(br 111 (k 6 12 0xa1304bd18a1f5a25edc494ab2a6a17630bf29cb3459a64e8d2314cf4d859b44a157ab45350b909a26db2426ab336e770f) (br 105 (k 7 15 0x2428b1534936c24a99dbdb719e97e7c37136af242b4a6667a39354858b5eca3b6e1e36d0b26d92b313540d5b36e1e36d0364b1443e425ea92cb1424d95e284af5e8812948b4c99226d5246d374b529496062a5b6ad) (br 96 (k 7 12 0x1666d8af2fcdb85a5f630e62d8feabb2622d0bb18d12f49f15eb3998d12f4db8d857accd181d1c8192d6d8ab36da25084c57a529a290aad4e28eabaa73b0673eaaca795321e76bda2caf59c3c2bd0b599b6c9) (k 7 15 0x2f49d295a25493247942ab15754e76b306f5994d1752d6895a5293623cc5142629ed8b4ed1b17eab1679dacc90a6d5e0832855ed12fcfe15e5b9b6d12fd0a09f204a10f4ad62abcdb2ccb70285625e9663ad1d0f2b55ed12fd162acc927cb721cad26c59a768d9564dabd3b03))))
(br 87
(br 152 (k 5 8 0x1332acd346c5997b0b1562f5a75334453c64d4e1636b7d4f66721) (br 157 (br 151 (k 0 0 0x0) (br 93 (k 4 10 0x9943acc7d20c9b2b4a71654cafcb1) (br 133 (k 2 2 0x324df) (k 5 15 0x14fb3d1d06b13250f6893d5697e564f62fd37030a3c0c9f21da25faac19260cce7a4397eb3)))) (br 151 (k 2 2 0x34cbb) (k 7 15 0x2c651d3f4cd63b5c0c28e9fa6703b59ec5897f5b26c6897eab15a5f8b150666b6ab64a533b1aec58d3390962d313d34666369474fcbb13ac9908a3c85632b68b0b1625397e9ec6c26aa0aecab99ad6b1ab681899d3d474861640e3759))))
(br 152 (k 5 9 0x264b14846d9a296b04a928a87a662673d90b4c325215d9b68d92154aa62824195a64d4da69b) (k 7 15 0x1492a4c95997a41881504b12a5472dcc981a6abb28431485274a12fcab8185d9b6b128566df1924d98a2766dcf4cf4842cccb4593b656664ee4a32e9ea8a42b1162c916662aa5760fa9eb6d0b0812a5356294227da253cec5dd3d822fa679f4549434d5b4a3cf450ab5a6a5))))))
(br 135 (k 7 14 0x13d2c5635655e1a2a93057226aa1b3cc58e87b6b99b0327a9aae2668a2cf45cd645cac45caf26bb3606bb14e26b3358d6645aa650e06d318a94a3a6687d336b6304d312558b36a6db13135c9d162cd34666cb) (br 129 (br 102 (k 6 9 0x156a1304a934c8b07f4cc4da6a6d5689b36d336bac44a9621f4d75c992bb192348e23c9423243c9924a9527f16d5a9d) (br 96 (k 5 8 0x2872d5453f14748e3a6ba275715e8eda410e8b5ec96aedaf33) (br 78 (k 5 12 0x18a4faac7b2ed5e4393745055abda2344c5548d1c0aea64c4c3468b1d0df57a3b51) (k 7 15 0x64962af2ecd313d57a522bd62173455d94569a14578a395a5d9af2d5891250da49695e5c9a2509be699e49e91a50a3a2e4c996d44bda9e35e6618a679767b55cd35068a27b4556496c4cdb2c71a4a4c51beb5a673d15a6b97268cb7024f48d1726bcb6ea2e49b294d71726bcb46bd56a22b48726c99aaec1b5ed21136f9a2c528ea1aee3aa9)))) (k 7 14 0x54a4b0b32d1345c5db6c458b2a9db6929378b82b4bb51e8aa9a7e4fccb96913514bb9aaa46695243a6289a2c2b547a28c198a26b399b4caba9ea3a164d52d0bf4f576a3d15594c442ec664c4ccd99819241a6ccd28441ae5529a9a30b147a2971a785facf2d4f66266cce7edf))))
(br 136
(br 135
(br 102
(k 7 15 0x5ba44a5122db2049f324a903fcd5432dd3e5488193ebb2dcaf2a51a4bae4559728f0bb5ca545ca46698ad6da8440c5ca5576548bb6d956d71333f9624e89f5db2c12b2b5da4241a46659a614256cac50b2d52a7)
(br 107
(k 7 13 0x16e8b36c9aa5aa89338a891b6d218f8fe2ccab1fd9e58ad45296a1f4979666dad5722551216e9ac94909f4b5588998f2610775989aaaa623895ab5549352cc4f552bac0d2120697b6d16bb1264fe0699a861acdb95858a3edb24e46678b92665caa497112b15d8b125693152bb22d66c126aa1a424f46b0e2b1a55212c6061763dc0cd19181848b54aed662da98cad56af)
(br 142
(k 7 12 0x15918b2127a8a8a3acd15509213049ead525296df5c9432dda2224a9324b962c0c629665cac64beb62b462ae67a2ce2a2e6c1d2e3edb0b55cd63a59a6cb27a8f86d9a290ae4792246d8f244de4a8a8f693a8b32eccb3459f23)
(br 152
(br 109 (k 3 7 0x52d639eade94ae523) (k 7 15 0x2b22e4cb9e94332d2b332bf4b05c90a81114959e922069a7eb92bd533daead25655d50c37cb1548c25a9822acd3438bb34cab2d55f3d5965a575571974b18a65a462b2b25627b5d5a51569a87350b94bcb159a8691996d1))
(br 92 (br 172 (k 6 9 0x4956d0de256cf2edbe5395336c79a28db1024ad454560cf41be60de4b229cb10d154b3d662c51f2d) (br 177 (k 3 4 0x32ca59b636d9745) (br 182 (k 5 7 0x1b72d24a96b055107d37e064bd4b9a9514f5296d9a345) (br 187 (k 4 6 0x10310e3ab6c5db2c4394bb8abe67a5345) (br 192 (k 6 14 0x5d481ab665a466dcb49ea4a3d5f46d27a7d2b45496f5d091cb64ab0b0aae869a86a89b6b5644c110336d6a609449487a792c2b8cb47d9e93d3455b45) (k 7 15 0xadc0d232d665975a59cc5995b6994b6da1c2ee066996691abca59764f5354957354d5b4b5b6a18c52c458abb2181a462ed974f081cf642b0aeaaea4a18254cf58a24699cf5253446467aa7d868b9513534666b5ab6a9a862ee06919960c55d8e659c0cb58f6adb4d230b7629625d966db32e8b8b)))))) (k 6 10 0x40cdf304d10ab32d8a68aa46294b5ed66a1a52558a72b57660d2991894b14a5a86b32aca5aec5b47b2ce525dc8c59b4e8aaf))))))
(br 129
(br 103
(br 84 (k 7 14 0x21d4b2cc4895e15ead286cdc7566669ec4395e4ccb549933318af244cd3dcac21c89284932cdbe3795a2b4935aa2ed305ac749f5295e4884392b3d475ae66a2c8b850b7d175c91d4ad556891359aac4f5ae488d74752a2d51d5c95abb) (k 8 14 0x3cab44e9bea14a48919ab90af558ab4187d14c615d8914849d28ab4ad4cd388bb1c4358e65997655abc8e16a96ae4ad284d12ad0c4a68eadaae898ab22d2fa589127457aac8325abba18a12246fae6a27f0a1244f294921334b55c912252912243e91eb917249916a123aa2a26bf1262bd165db5cc6162794a46696ab92246695e448df5c97e6b98c8e19a57ab4a15151d2243e96a6fae445a8e89a2eaba86d73f87d2848913d335455b572792daa2ca5692acd4214b92c4a1579162e6428a817d163d972af489292253a2bc9d294b92848e93eab1ae564898ea2d82c51220fe915594a498912ac935c85cac6ad479122e4932ad42459132bc5295e50ae51d5994545c8b4758ad3))
(br 93
(k 8 14 0x54992c52b49282965e589b6915698a5984d9b6c52b553450c192a2a9e9664958a4bca956c74628db5687d254ad5892d2c5122dc8d0f295164893158217c0fe2e951c43c92a6dab44d92645b1552d70c16b8c94a8b11c67a07d2d522794f44887d50cf2d2b22be96b4914948ca55acd17e668eac1a5214a22b5c6488ac52ce4a5fd710e2909660a55da1d142426db168b6317e2a4a6d713da19aecd1459e95a254d7669162e2253d0d715e40ee59a8d18266a437d28b4109566ac68eb24fa29e8e9e53f58cd304dcf68abba9e8ea934323aa7de45492ed709e4f89797acd6ab9)
(br 98 (k 8 15 0x9554af25c5176484852268963290ab4a4ba4aaa68a4a52bacabc89135565254f582564a5ad2a7d6d4329692ab2a7ccca1ab6aca67292673d969254b44b4a554cf6420df4894268ca5590ad9ea52a3a6668aa68b131662f2c8ac32d2564fcf5be2292d16655a7cc98b8914acc99297d1b485324fab922e44c95459364ad291ec284a994a2e8b26d5e26668cac6b5ac998ea94a2e8b2468bb6d82d71a95498244af2558750eaaf9568b1927da793f4f5152bf476f945455a226b514f49d5164b1d) (br 138 (br 104 (k 4 6 0x1b65588e9af6d57aa46b9214be3ab7) (k 7 15 0xb11ac8f8ba662a5163eab4634b1569675a457ca6e254a8f451172dcb566d8c27d9b5927a9793d5b55b1d15f4f0a12c68a16aa18eacc16e48b04b5448e2234cd2428ba6695cf5420fecd36c54cf4b15692b1fd3f4ce4ad7)) (br 88 (br 86 (k 4 9 0x434d91321c9b53d5607f8ba6da66b96ecd) (k 6 15 0x64a8f13226bf28ad10b760952125224a99ea5a9b5ab5c166df34e5a3ea7ab909b36e4a388a3a6d2b5092912b2053669b7d6b53d172ac7d1ae95cf46f907474cd72cd)) (br 78 (k 6 12 0x1135654f28eacd144754fa499aac952449592cccd295833d1a228ea12a4aaa5650992b9afc2ba92b02b54895264ab4d189864b22645794f54254ab59b29) (br 73 (k 6 15 0x27d4727a928ab9ac4c4fa8f4516655a8f4f08b244ea4b952c190ed7068a4a99d157225a92a6a509a264ad48b0bf2b52d5aa445f9a2c11a2a937e261354f656358b7459b6c12a5af29) (k 5 8 0x4944f58216b5d5b52254a5b130b325c9b5a8b326d52d7))))))))
(br 138
(br 105 (k 7 11 0x524c12a4608b56495210e58aa51736c5a8b636cad373108bd154264856d1552af0a4a7b212d56616a65a84a0b14ad54854a84c56092f484db64c741171736d5a22e99ab5256490223e98ab5526092b20cad45ca9205421628b2a596cd) (br 101 (k 6 10 0x85cc4b196685c74d723a6b9fc98ccc58d3342e622a5212c5172cd0b6b8c98eaec5aa4a54c286976320d16284834b8a142c8b94256aa6662668b27d76cd) (k 8 15 0x19a5a89b6fcc45b9365798a54d64d712e579066fc7457854a6e5395f1d26a57cc56a4d44ad256bb06666facc494c52b4d7b98ab96b315988b494b549862d149e8e25698a92b5c549625bcc4cd998979629ea666bcc48e94e8915258ab4909aeb6a56c5b186ba3b2b27c4cd8aa9ad85396b312c6cd135a29495766266cce96bb18a5246bc953d3144cd874fcdf989635ce3a4cdaf2b4589b23c53a848916a20d9aad176c5548871acbf2eca512e5497664c74d711d4c5293256a54abc1f446a84c5579336bb056615e549833109097f495e51654864ad55e6fc74d768c2c21d2e4587d5d9be29c8f514c5176ad4885acc559514a94d8b1aec972d52b42dae24aa7106a9ab59adb)))
(br 111
(br 153
(br 102 (k 3 4 0x54a632b152d3) (br 137 (k 4 7 0xa72ce15f714fac69314b4f5254d6564aec6b3) (br 152 (k 5 9 0x5caecb302a5672d5a656c515268c2c0835ca4657cf4b154966d3) (br 92 (br 167 (k 3 5 0x27e90aec5daad0b) (k 6 15 0x5442f2b0d5d4b56d4795aceaea7e68cb4959664fcf42a4b35d843962bb4fa8f4527a4f5672c68a69a1763)) (k 4 7 0xc5344a1296b32ac2a4b15da8e68d14a297e91)))))
(br 159 (k 7 12 0x58c9323ab1a6266862c75594c5a74b0ea64855cc19ecc492a628f93acd6dd4c988934a91d4c58a14f1d295124c54209169906a9aa495106a99a65db6d7236c8360d7e474b94c5a30b09298ad312162a7a8facc43dce3a0d185a7b1db196366850b4cb328e94da462a5357246632b) (br 162 (k 6 11 0x14f63d2318a5cad294c5c91b4468cd42b3472831f595a628ed3a98a9d2d47859a96242a5665ca165db3d171a25c92266ca64627c9ed549ec762721) (br 144 (k 7 12 0x17d4dd41256a3a1691cb426cc5598c5b9979555494f5a66d93d24d2d4d54b859372aaa0a6e9e9d485b3e471d21696a3acd23a52e16143512345d9b6c542e474f03f1555d1ac7f24c15552bc972c59e88eaaa26cc534e573d5bd9e54c64aab3d5252d2aea4aa6b3cae1615395992aacf52d4d65313) (br 154 (k 3 5 0xb334ca5aab133354f) (br 139 (k 4 9 0x13d4dc1fcb59eab667a5313544cd) (k 6 15 0x14b44c9284f566b928e9ecc4cd19a98d8d2327ab8a6f13ab931336d24c4b94956b2b11319e58ae4c52fe5767057e2685cf5472d56995d74559b691a16d1)))))))
(br 144
(br 105 (k 7 15 0x5488f1fccf2bc67abeb332e2627b493254a576b22ac52e7e9ac2ccf0b23caf264cf63a28a2a4c99ea9d9aa1226204db0b195a8e64c4e7a9a83e92e48e2eaeaec9113d5aa52aed1d41a28bca832dac93d1574713d5cd495ac2caeb3e3ab92f22752d1533d8996b1f5175068a1364890ea92e4c927b415e47d14154af28b8eb14ae8f26d8af95e67acd1736e260cbaca928b45d9a544599b6b9624aad268b25) (br 93 (br 102 (br 146 (k 3 4 0x1625c99333) (br 92 (k 5 9 0x322be96a48e8a6bcf53516b1d09b5a94e8b9af2d) (k 5 15 0x4ad8cdb474bf64af2a48bf4d9ae6590258cf471))) (k 5 9 0xa79ea4aaf2fcc512da797d4b6c64b6b2b912a1f5724ae4a45d251f58ad727a5c98b1d)) (k 8 14 0x2bccf4a445a573317165529578913f92e4ac9e98b1d15ea793d99b5d162bc9715e2a6669fa2d070b0c5439ae42d724ce2611d514eb0b12b85ca425d4b859ac0c9a58ac3985a6a54a9c5ca5254a3ac557acc4884b95f1d9586893eaf15f578991353e66ab07f9f8d1315252454b4ba26db0bf578952e52527a14ea159d5228ea5d664a8b858954a53d2e4a910b92a3b2b125526671355899a8494cf49fc94b96588ba4a45cfc2854e65a9292a5db6cd)))
(br 105 (br 150 (k 8 15 0x32cad304890b92b56a13db5cac66a27715384c5726295acf2bc21e633f9991d44cb14fe822b42d4bb9e8eaa8a52b9aeaa4136b94759e19f1321d1e2e4a9578bb1334396331266a1d151d9facc5995244ac257466cccb55e57244eab3513d99a961933d5945c95b3327b2989933555374fc95abe9fcf6622573d32d791ac40a7e54993314959b1719a8e8a7166bb2c453c2d722d55d45d41b0aaa14e8b96ab99e89fa56a722d5d0b95a8fea2cf66229d412629fc5d8a2ecc5274c12c64adb) (k 7 14 0x14e9f996cd4c45c56315a62a2e8a112bb6352b3267b172ea578c96059a336a23145a94e45a2ea9a7ead15a62aed47a29495853127491cf6ba0b52255a225726598b131495698b459aaa417257aed4714aada28b52a4c1988a0afb5d1536949456a8f4530626b3)) (k 6 13 0x4cd6935ca63082ed92955396a2c46945cac58499d0e1629ccb2b4b995aa42ee6691857a6ccb57e27171314952e1af6350e7e29c58ab576db22627c7122ca9998b94a8a72d6c335)))))))
(br 104
(br 111 (k 7 12 0x11d4ed1b08f47cb38eb6c8ea7699a060b14fb6c9333ca7899fcbf99e2431353d3b3c9134c6d214e5f96649c4caf948db64cd4b3aa69aa3a98a421264ca94b115a9f25c3246989a3a52a9db644caf295664a4db5852181b1424e26b396224d134753b5f99e4c53b15aa5475562451d256abc4db70b) (br 96 (br 109 (k 6 9 0x2f52d282948f21f477a49531d16a5996e0d46154b5ca99524ca94a095751662a4844aac9927cb387a0713) (br 89 (k 5 8 0x10342c8786199c4c26529859499a98a4752d54abc81a6644d6d4954995a16d7) (k 7 15 0xfe4f89957d2d574cc908a4a2d6116acfcc498a4b21a594b35ccfab8cf2775399857aa6a7a4d331ce7e15e67ace5fa2d3f41c2c54d35a092d94935a4849afc7985c6c8e8f2057a2e3a4fa8f4b0c3570a1a4af29491d98c6d332f25496e9aaa69093594c3e262fa3099f1d0c3478588995d2f6629dd4d1d23687b3e56ab097284ab1ae93184895b8a4b0ab6c749d549294858b03))) (br 90 (br 133 (k 7 14 0xb12a496aa6b1d25690a98e8b358daf514845fa9e9d94a1665b97e89a2cab6bccc246622cd838ecfc2ac9321d8315333e9290c4c2153589b07292c4d24a4724847113589962c1a43292c85995649d25513c992af16732cdb39a662bd271b) (k 8 15 0x44c33cbf89a4c43e26db1475f4a5558ab294c94992e6d97f0308b81a26d723a649124cc8ec6cafa4843d57132fc8997eb3226db94969476421474750f55c4ca992646e26db226439928eb2cff351960972be3a52cac3494adb598afa982fdb67324c49aa6cb3fd444492e58899a068d8fe57c4d264bd031168d95f1355887a37132271d2959621f1340db6b72062b45990e56c7443966b0db4176ba26a3a9695b31104989425f10e5095a69898db2ac8f4b54d236559b681adb1d2066dab5224b54d4746d23a1d1124d5284592e4f95adb2ac448c20e28b67acdaea9)) (k 8 14 0x9da6290cac52d3b0d254aac8b9a85ecd4fe22c94aad8a252b3586da5bc4c0e31d53e422b68a516d2515692a97d324c650549243292c4933256e5a5450b194992a4adeda14db4d44c913a4acc942923296294535c979b71d1135146a3b8b167aa7491172674d6b922a2a276923b61055142696f62648893104872c464926db245ae28f1321cdb8e8b72868b2928a4894a33cdb8ed04a7a265154fa6afa4ad4f5052f8ec855303))))
(br 144
(br 98
(k 8 15 0xb8925acc0c5794a22c812f6b2d30f298b7c6fca49595614e9b8a789c752b43da619517504699b6a74ad335d889a5f4f4dc9bc5c89cce06a90a56990a4b9134c552992266b922505254c4aea349d226a0a631dac89ec4d3147532285414c4504bb5d4f4a09429d5482f2a793fb92854189d74d75851d94b04ac93217aaf296c2c28c11af692a4a59ea62b10db4ad038e91d2362625685c745490a4e9bf139e95992853a6e659b4959be85a271d2353d989aec9)
(br 146
(k 7 14 0xa09411c49dacad21035896657d654228502590cb45ed25a8ca525170d337cafacd1d42690a4a868a51e266590325cbb6b9e41e4fa2d4af50a4457a62668ca44c932946597ecd40c972ba5ea6266ad4af50a646ba262a285a84652344697a7913a29d9a59506b251d17506922cd32c11666693340dae51ca3ccd59535418986db348bd7662c9)
(br 62
(br 152 (k 6 8 0x5653d2845aa922bcb4a6ab51254269142990a757cbfbe859a491d5748d29f59348598ff7d234a12fd32c1) (br 158 (k 6 12 0x35d4f189a3a2ea0d240e25ba6ab537ccd32cd2a11ae5069235d45589e4668af50a641891a4798ead4a15069242d32c1) (br 188 (k 5 6 0x4d48ed644e9e49aa7f2923a9928244caf40e3b49) (br 194 (k 4 7 0x21eb332c95a16c11a65ba6aaf2fe65b5ccd) (k 7 15 0x4749d334d713a6b87a66da4cb2d48e8cbac9e433535ace6469a1665b32992be858919a90bb8aea35ccdd2b2b290752449f4ae26a28b5305ae2d58d34cca8eed2b063a34d9b4929699b2a539be32d0b94b321a479b490b4753235ccd29681c7693b510b5399642e522171d35ccd4d6d234d0ba4ea45ba16292691e49969a6b9d)))))
(br 80 (br 152 (k 7 14 0x1671d2dc56499459492656a22d5226cb735d2e2ccab2d55e669bf0b19a26ab52dd5eb1aae879bf1313d679621759d095a1e3b85192609344ccf457a34cd5397ad319a475176996ed2a2652d533266a85b2c334a5d74649af3d2f61634f2e3374a2f56f33) (br 158 (k 7 13 0x113664990c9699be57e0442d3589936659a4a49134c992a52c6cd057b4d6343d665f94b65865b4d5743caf898d33044bad65616b696e4995e46996f492fe071d0dcc755f54d4745d524c917cc91d5dd5345e934510342d33504aba494bbf9331574189996d7) (br 188 (k 5 12 0xac9524ca5240a6acd29494a6b1335c9aa6f1d19a6ba168b92b44d038ea8349) (br 194 (k 5 13 0x15d5f42ce9e9d04de92c5d2ccb4ac9b69a1e81c7465a065f93340e92cd26695996d7) (k 8 15 0x2c6cd2529ac4d452951d18d899ae52a8a66a3b490cd548f26957b4d6d29492950693a9136a59294fe1621e4fb341a4a559c4d1d2695d1826f9a6bd22ea6b3481a171da4ed44d6d2cca524ad29506925a5994a49499685a969fa8349dae448e9714753589a6e6594d2f485a9acd19b7d26f1db48f20d3a3a9a5ec4cd73351d94932cc869c4d4522e94a82a6abc9f95e14e1d2f5a681c743248169b369210b34c4c54a52cd25234d2b9bc74145534511d514cd69aa223b6951617494d49b9d2264dcb5d6481b02d2b1b498e8caab237cc12469313469292a549669ae23a66ca48ea9aaea8349ce88e91a66ca4a689a2d44d34e3a66d272265))))) (k 6 13 0x616d25a8659359aa90b529d52bd069ad4651134756ab4acd520bb5aaa5965fcf49e8b52cd5232a64910ca5ab048d)))))
(br 100
(br 152 (br 109 (br 98 (k 3 5 0x9114a48aeca921ed3) (k 7 15 0xab8d35ab346944c38a7aa50e2910a943d4a30626b31a659a6c8da1e2cb2c0e29727cb344d6a8bb5c5d92260afc898a92d4d3539366b8c15f994608d7968ca224c135d2dae8a8a9d9b2510f669a626c59b5d6a24d0f34d52ad)) (k 8 14 0x19a5794a5098a4db4c4954e4d98abb32c2d4af44d36314ad2853313646ad50f24c5299a41936b169858ad5964bc4cc59539064da1cb15daa415a499aeb54d8c510e6698b6312539afd3324d7624d969f26a4cd0f69899a945393292abcaba6d765452d2bcd32642352d474e2928ca56a1c21c5d389133d1a623a711a6ad958af9dcbca5912a4aa69ac4d6a0a95790e69a273315e4f51321e6669ad495c3d82b3)) (br 148 (k 7 11 0xd72d454abb51104669aeb111e6b996538d7598d754541334b156d24548ee59a8420659a6e76152912dab12854189850a82a8adb5d164a98e9aec5196524455745981a7e18a5dc0cee53e2e335b656458db56725) (br 164 (k 8 15 0x23c36e776747ca699ad732c44f2aac94a5aacc57936669ae659642ec7f274b534d36488bf32cb334d4a0c169ace2640cdf29d9a136b512eb316b03335ae8916735e066d96633411d9aa916a791676919a810cdb39668f86685ab56b8c45a99a33559408db2cf0254906e235c26f0281288df2d4d323a9dabca5206cd35c5a946a237d5934c69c4c6991e59abcd71a6a5a08cd35d62ad0549fd36859266999634d66a1) (k 6 8 0x226d31b68bb7c5a63a5295ea7aec35db65655f9a8d78b869c5d358ecf49da9e89b0a40ab26152325))))
(br 96
(br 148 (k 8 15 0x2f51d2626694129e99b4a5fd5fa091b4912e98962b56b839c4c4ce925ab5d6612d89acd4e891b68ba064c51d2bd660b398ad541539416b9f42f51d3346b9376a4d47f2dc5997b0b0bd8599ba93e83ec4d3b35ccd328599af132fccdce8bf1af61c291b28256595a4c4d454ec5babccdbc92f44c650f44d2347d23b9d1a6bd33662a11ae35ca7116dace8af284a7142d7ae95d4e8a129cdb668b35ec50c2cd35ec9422e4f8ee59a34a395e6b922a1506ba6944d2742ce6ad4903b8a36da22ea7b5d131af619696129f6d4c63ac5) (br 164 (k 6 11 0x6bcd4a72cc224716b94e59adc6b94e8eaa42ce6a2cd6e54a852534c66aba99917968d3a089334d6a45ca9b6c9f5f8cd2f4bf508df152af4756655d4511a67ccc3d2be9ad0459ad466c9466a85af31) (br 168 (k 5 10 0x1b6599a6c5264206d79e922894941b644a0535576b2c493255d0f1948d2855331) (k 8 15 0x12d2f454d3589922891a69926a4d4e62cc8f2dca127dae2af2b3e92d2f5226696d11d5999a52b4c8d14a48a3ac54c90b6954134cc511a14246e658a99d4cc4585634ec40e7b1d2451231532102c511d09b2d234cdb888d45f5a5c4cd4773234cb2504b53348d45e6a35ca75ea2663890a78e8a7a95451579eac31d6291d508bb29c6d91353cb443d3396acc9eaba6244d96b1435d125398aae85dcc99a652342e97a8e99a1ca82a198aa413389acd3b2bca52fc5755f448fe9a942d79e8bb44cd327a96a3adb2cd8a3164a1aedb42cd30b3194a15491a4758ab69539ad5c27d56859b65ea4450aa69f9539d8b9caca985a83330a737d33959426b8d76dc3e6359))))
(br 88
(br 160
(k 6 10 0x24a62c4c2a4d3a495e62d8d4f24b454ec4d44d95ed31ae53aa4c55e88926462aa67a27aa92dcd33165a4d4c52dc5a5454d8c252b4d5b31)
(br 164 (k 7 15 0x18d19a5e8cd23cbd4956a28a246524a1ae895a9f44e97a66aa2a114f45c8f2ccd7c88d350ab4898ca2fecd2ccd756cb46f9a6369355a8e2508b50f469994a135d9a2d4a12d232942cd3e96907ad33346999a6519aa1568a724499b5cbf0b45d166650a42c8425104d96e44ad52265966cc9f4ad26a3e95b69b69330ca56c2d592d299c5e5b31) (br 152 (br 84 (k 6 12 0x9129512b523c2f4715aa6c67471668da16a2ca2648b2d7a5113d65a168b917cecb48b92d4f53344d6ad714e479366512d9eacc69922c5) (br 148 (k 6 11 0xd332ad26d22e4f84f9763aa6caf35cdab50fa9a9ae45cca50b3437d256d93e1e8ca50ab469a6a50869ef56abd) (br 76 (k 6 10 0xad284c51a65d96adb0cd245b63bcfc3699a2d5b6451a662a16bd2a262a7c22d2b44da6429764bacc3697a2d5b717) (br 172 (k 4 7 0x12506d4d922df34c4fa6a6d8d35eb34af) (br 68 (k 7 15 0x22eb51448bcb455d4b958b5a9a2e334852ec6d2d5179ada48b96a36d17b48ad9a9240fb690a59ad2a5a329be4b4bd5aa4422a6b510b5694ad4b569b886dd6862a457a2d4659af2495966c7a7e34cb5a99ad8ba5e4bd7bb91699a96a228b521462a457a36ea499a1e4b9be4299a36d172f56b99) (k 4 8 0xbb0494db4caf06996f2b539226b942b5)))))) (k 7 12 0x9ae745e9f46519b7116634d0b5e850b347d1ae50e36e325085af64ad6b1b85051f02a89c44136947584fa1666dd68891ae289b4b5166ce96a7db8db4899ae2e36d0a2d48ca2082cc94d7667226d052c0ae33566ab426aad1f52d6f8b6a9a5ea5adf899a627d4d322b0af52d579aec5))))
(br 98 (k 4 7 0x2ac8ea1e5794189b4c43a5e6daec99a2f03) (k 8 15 0x910db21ca4c4c6d5ac745aaf416acd988cd23466cc5ae478d74d82359a5b55d4756a5d97b3123d4e16a7116a46cc566890cd476c2a084d4747914e8b96acdda866ed722174246268d23a79644cd329134bccdce91321d2f1619ab36f2c284beba8ead4cd98a84508cd5d6a24768234c89a5edea6a1768ab5336622eb515076a2854128331ce866ad51729d4129ea096b31c89512845d9426996b31c295936c79142284b598b352fbc846889926b545ca7c8a446b96638d446997636d2f226913356a16b791135ae5517c886d99ab53291a20cc6daad)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, true), (134, true), (87, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 88 = 0 := hmem (88, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, true), (134, true), (87, false), (97, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, true), (134, true), (87, false), (97, false), (107, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, true), (134, false), (136, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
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
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, true), (134, false), (136, false), (142, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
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
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 0 := hmem (143, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, true), (134, false), (136, false), (142, false), (144, true)] hsym ((((((closedAll).2).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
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
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, false), (108, false), (134, false), (106, true)] hsym ((((((closedAll).2).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1.main
