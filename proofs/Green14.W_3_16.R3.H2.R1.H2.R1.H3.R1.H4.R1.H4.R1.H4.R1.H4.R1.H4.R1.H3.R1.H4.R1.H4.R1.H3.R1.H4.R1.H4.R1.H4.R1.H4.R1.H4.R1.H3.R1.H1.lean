import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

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
    ClosedState 116 238 (0x4000081100000000000000000000000000, 0x2dfc764080000800000000000000000000) ∧
    ClosedState 116 238 (0x44000080100000000000000000000000000, 0x2dfc765080000800000000000000000000) ∧
    ClosedState 116 238 (0x4000081800000000000000000000000000, 0xdfc774100000000000000000000000000) ∧
    ClosedState 116 238 (0x4000081004000000000000000000000000, 0xdfc774900000000000000000000000000) ∧
    ClosedState 116 238 (0x4000081000800000000000000000000000, 0xdfc774904000000000000000000000000) ∧
    ClosedState 116 238 (0x4000081000000000000000000000000000, 0xdfc774904800000000000000000000000) ∧
    ClosedState 116 238 (0x4000080000000000000000000000000000, 0xdfc775500000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 166
(br 146 (k 6 12 0xa32d4912625455b9193f8898b4c54b56d2394b5c4fe4e9da135508248ab68aaa2162d794cacaea525eab2373514c5115642b4bda8a23913c9b91e84eb154213b112f6aa2df59323114c4aeca56b1d) (br 155 (k 7 13 0x1432eaa2a5719544a3a72265294890f3114651672aa9119589cafc37a9e5f92655b6ca3488ad4453943c9c52d3d2c56e11eb121d3d568ad162b531622264bd2c53f2fe3648c892cd1551b5c4acd32450a5e85890e8d2f4ea0fe49adebf26294cbcdb62a2ac32de51575234b52c6e25145ec54b5a39234a5ae236ab09) (k 8 15 0xb58e9872b59c9391949e7e4ad27afb5c5a98a9da8b4329eb3a8630e561fc3f23dae18aaa8bf3ec7495c9c5ba22c317f0907956b5cbe16e518ee598bd5fb0d090ad2fb5c764ac1ad6630d095f9ae5f26dfc3a97a234bd3888d4468a1c446a44d71431d628a337c959ae35d6e8d9c56a2cc35d0aa298a5aadc8ea8a84b7c6bc6ca3c44be8adb42af2b50d7f2569da876716327478d7474478bf2746d43af96735d5f50cb324e8fb79231398cadb3b4ae9e6fd6c56d1a3c942b495b37d515e7222b49b23691a22d71b6914285f9232735d09aa8b12ccb7214bd1626dab4ea36c6f97e264f29b09b5b92e54b5d8a264d74262a83)))
(br 136
(br 86 (k 7 15 0x4e5194a52553d2b2b692a6e23c6f1f4d7bf91924e8f1ec698f67fb782dac643c4c8f4dd2b978a18d6ab24cdb35ca361c8ba7cc435cbe378fe49d1e26c872e65e9706f4d9434dd2b09b9ba578351d5649d1d699462c4871629726ca36bcfc9fa9e53e566bc8c4d94658a4e26e2624b1d44c35c9d0e17d4f1bdaeb3) (br 90 (k 6 10 0xb1234ab1312cd5bb895b2ccb7af8bf34d0e13692cfd3155c748999a44e3a988db16e89b4cb3ada5249ca2a631db7889a6eb737cb3a39d421c8d4d88f5f9664087b2cd464b8a323d62d7) (br 102 (k 6 13 0x4ad251453158950c7b16279c8a32becfc5194554da41d5523e946428959ae3ada45b97e794c963310d761d3f22d322fd524e89b2a5725894723) (br 98 (k 6 11 0xa9274b32268c9b63597e4e919599529b15b53c90d1cceb1855953692351995898aac632fca92dc998eb0c26c8b5fa425492ed7) (br 70 (k 6 14 0xa908322d5247926bf0f26da6c5b9526397ea3186ab17e9d13f36cdf4d9865f898a6c8547891a75265b9522dd2e16dbacc5555149755ae42e47d3aa4625e8ab1) (k 6 15 0x41d954516725099599525590e6385126586166755cd5424e75216aa92ee45992591e94599525598e618935c8f449cd36195b899943290a56e4a3a9e42e48a588ba2c4eb19))))))
(br 142
(br 146 (k 7 12 0x4e97b655144feaab2a8b5b123a2acaa7a5e2be93a1f5ba1d64a19a62d4bdb696f57543ac8c5334bdb2cc49895b4c6862be69d74bed967f2914b9f8a11aeb5adce424e7e2b6625de86036ab4cb5b0f2b348c5698a94cc74a17e51cfc5697a62acd23c885697b3f4a46d95a66d14bbad694d0eaa2b44cb344eb154351) (br 90 (k 6 14 0x93898eab6cc53f56d6e2e5466fdd42cd2356cd7aca4256e52710972dcb3ad8df2de7e2deee1d4acaf6633927a2375b2bb1308f69ae662a285bd6c6d4fcb34c6724f612ad) (br 98 (k 7 14 0xada645d1c49fab64b9662fcb34fd6e2cce23dce4266628f097136b34fd6f43136b69318991f2f2724f5454e67e908ada666291c6c4b9364e97a54b7c89a5e6d8db26259c4c834d85f56d3f48d9a46daead) (br 162 (k 5 8 0xdf27257e868dd6caf9438ca12accfc4bd7a54532645191d4a19c9394251956acc4265e8dab723) (k 8 15 0x1431f4cd2746d99a938cda1ab495a8e9fa4698b7c98ada89cbc908712733f1b75b4691356cb915198a12909e4cdbe843ab49d50856abb432624b966df4e6324c44c575568e28d08d5b662d0df45fc66ca4849ca3531285192fa56a5e8cd976a27284d6d3f464509528cada5ecc48cd972a46494a3365c29d42cce22f44e99a713a93f2cd5b096ea1236690e6da5e751448d2f55a1c4832527556d321c4ba95a4c8e2752375b1a87512499274426ea4e92f3aab48a1199fa46bd09d48ce2ad99a3e912488d48d123a8ab694a42990b3a8a3294ab4ab55)))))
(br 148
(br 146 (k 7 15 0x918bab334cab36cc7069899b6b7264b122a5a5151eb4ac883d694ca35d3b456aabd27691a629f8d74ad55a89374bd3b4c4b3b1e58cfd6e5552ba1b3434d669fa46d287a17b5b2cd23aa875175429d156568912b47a4e8a21d49950b14262ad35c81284b1be8d72e4aa9af094c4ea1c49d28d7ab5) (br 111 (k 7 11 0x214b52c61375b5dcf62c7374ac9bcbd3f8aa46cd18a568a92d450a64bd6690e21e95d6c28d5a42933375b5362d5733116e63946274bd2d5664f52f3d83aab4c51a4bd2d6628ac4c234adbab2ab2aaa2f62b09) (br 151 (k 7 14 0x28f1323d2b286b2927aa91330d27426d251f965a4c52d77a50d474ef5e2b4c52d742b30a3a574334c87db6ead282e55ab5ca9434deca15a5bc4d6d4dd8b311635b59b2cd7b2632ba3a729d9371c57f5b4bfa993b1c6961639badacdaac54a197f3f) (k 7 15 0xa8a133125d152563635b45626712fc569ae5a4a354e2aad8bf91a7f3715a62acc8ac84bf92b4b85bd6e1e2db5b576be16e9757eee5f86296b0f15a5a98b5f146bf5985ca4e8565456ad456b167e15a5ae556d8ace48a92e44d27424e25f8a1554c55993d908aab5cadada51b0c5fc9c5fc4c89c5673610775b9463d8699b64bad259ab493adca34789e16f3128cb3b788f2cebe4e5634ae7e28d7f43))))
(br 94 (br 145 (k 5 8 0x43c5f2fd3f0c559a6e5fb7c5ca6f2f1ae4dd7d5fc6c5b96536da662b2a556fb25) (br 151 (k 6 12 0x494b9b4947becc55522b2117298ce421f7d98aaa90a73952738922a51d4349d6d98ac2244ad84aab7116651d791e922de90f4ad390f491989475be7f59) (k 7 15 0x4c5154dc2d577556866fc851b49417f1337e628aa428da4b6b2a2a29279cac22ab194ad27a1a3610f98aaaa8d0c8cce495b7c6fc6e8f71139545558ca4e56e3646d25bed7c276becc50917f1922aaac849ba875f243615b919287315855a4852b6fa4b652729b92b4ee6250e264e64249d215193f2b69fd1e3646dbe4c64b5928e4852537d2e9f9214951251e2b53))) (br 172 (k 6 11 0x9ca373125d252cc989672f24a51a3697897d16e243c8c9c9be4fd3b8da4250d275946fa76c516e6fa36cd98921a9a4a46c87c94df9195743c51521495134c4cf2b0cf3924a9ca465e99) (k 6 15 0x147bacc4b551498aba9eac29cc5456acc12e8d5b89dcc53d5455a50ec292d94b2965514a19a69ccdd6d134b917395494b598a7f2f17e9fa5e8da4b232728da5e9192fb2a2a9296b7d)))))))
  · exact (br 163
(br 107
(br 102
(k 3 3 0x484b8a831b)
(br 81
(br 71 (k 4 8 0x57ce54a5a9aa56ac4c3) (br 167 (k 0 0 0x0) (br 159 (k 5 6 0x5cd4b46c94a628dd6c4a55b9da8a7113b6a93a83) (br 39 (k 2 2 0x44caf) (br 31 (k 5 12 0x6aac4b72d4ad1063874644f7eaf07c3755c97236a2a6291a279f2b69ba275f) (k 7 15 0x471371c31bbf9fc5d5395851bbf8afdf8dd5718697052adce14655f9f11b5b95270b3eab92f8f0e12768da6e7fbf87c13b1944d29a6ad6b0aae4ed6144d418ddbc89ab6126b73871e2373744ede2f16b55e764de275f))))))
(br 78 (k 3 6 0xdb2455e5a9871b) (br 90 (k 4 11 0xb746cad23cc52c4a525ca909a9b95a8da6cb3) (br 75 (k 4 5 0x162d544cad0f64796924636af) (k 6 15 0x16e830528fa7f4fd6e2fa2cc326c459871b16e8da3c6a90a61b14ad1064d8adadb3958452c6f1a4f4db14b13b491b58539a2895a274d5853990abc2d34d23cad4e51b1855e91))))))
(br 137
(br 141 (k 6 14 0x1395754516756d91c4adb4d099a6992bfda4b6aff71584e125e9b9c341146a9aff5114d84a5658e829dd7c84aa36f) (br 106 (br 149 (k 4 8 0x1535f53cc5035da46157abf294f4e1) (k 6 15 0x2a55fb48b75b4e15bd5fb08dbbf94b57e9aabca4528fa70cf53b136b698a3161ea7ce4cd870ca6969d9b73716d314e1cd93db59b72f)) (br 151 (k 6 15 0x314e1346534e1cd8f6458712ccc9b596b6d8b4abaabca53d5153195adcb5929594a5535411fdb32f5a524cb15b8b4aeaae97aa6ca58aad09d24c7bcd96d2a6d6a3) (k 6 10 0x12919a5a951424a8a134d3f8de2a32b4f537425295795187adc1fcb6ca537bf97f3156dcf96d1bf1e15262b25712db298785855e87adcc590a9f39))))
(br 155
(br 141 (br 160 (k 4 7 0x5755b5a4cb8eeb4a7aadd8c669b777) (br 156 (k 4 8 0x171589021ddaa5e9930929a5e99345) (k 6 15 0x352a2aee61aaab695d55676c8d348cb2484b54ae99a9e9455d55d212a2cf712e127aa6aba2db4d55613710c9b46a5d353d556136917f5a49da8cdb58d06958af57cdf4d95f5fcef51))) (k 8 15 0x53d695444ee423ab8463952a8c24959b64c45e9aa64a7b0948427556adb86eadf0a5b856598ae233466db4b4aa6b1adb319482ded2aea8a9edec4a4a52f6f67b22c94a639b262a2d2e122c6a7dec8b36e832f1695b58997abe37d6f5ed5d5a4b4cf4db8c8b39bf232972ba88d4b3f0930d7736e534d09b22cab232792ceb1cbd3d2a2bad2e122d34d504b6cbd21a2884a4261ded5ba788cadac91b6a5dc66339))
(br 149 (k 7 15 0x19b4f4c53b2c52f4f463a9e97a360af90a5f4f4edaa106af6f8bba76835b8484b1a7b85314ecb7599877f12f3369e5468a4f676711215468a356779123294a635b15e6f96e618a94a466c649618a52a36aaa8a98a9f2f336d36d) (br 89 (k 5 8 0x5ed3b2d651962a5db4848e130d6391123a7dfc48e7a4ecf22d49d518a327487b1d635b) (br 77 (br 173 (k 6 15 0x1393553d5341b7199ccec6fa762f6733105c52961ebec2adb3b53d3f506726fcb4abc8c9ca5a4e6be6fa7f1b) (k 2 3 0x16d48d3b)) (k 4 7 0xab29b3b27691db49eaea499466199b5b)))))))
(br 148
(br 73
(br 137
(k 5 9 0x4b57f52d575bca0d7c55dbe35e9a2b4c39ccdc57abf2b12b58e9a5fd37a9a6255e7257e832f)
(br 151 (k 5 7 0xad9bafeb6b3455e6ea0a9695cc454d5d5354b9b96709) (br 149 (k 3 5 0xb6b5ccd38531) (br 145 (k 4 8 0x4954d4d9173752d2d2973f) (br 165 (k 4 7 0x9bc24c324ab0b34e158d31) (br 169 (k 4 8 0x10958d57669c298cdcbf) (br 171 (k 4 8 0xabc5ab66dadabdac737) (br 152 (k 2 2 0x50561) (k 5 15 0x55419a5197f55849af255fcd51c34d58c54563c5ab655cfd2d50417f37848a336daf39)))))))))
(br 63
(k 7 14 0x264a325eb7b6296ab49fa5761256df17e9588f2fcdf559078f076389061dd4d4c93935d46314b5928ab2d5bf7d1229c848a2c7b2ae2644d5b2f889d6dbf2ad062b48356d39479395f89128dae2a2698d4ad92ca8ada98da656b72ae6f88492261a6270a6e6e3857b56d0621298a8cb14854b43c6acedae425315fa56c9139495575be7687a962731323e5edb)
(br 53
(k 7 12 0x48c98cad671091be5f4da32bf071569466ab5c97a769593b54d4bd5c4c6f92537efa4ad53c78a9c4cd72fd2b649b691e5c52d4d8991e5f93f6bdbca98ad2655753448a12d537d923255737d0255d4d37e4637ca3be9b75b)
(br 43
(br 183 (k 5 12 0x1311c2968e197a62a9a7ea0b246fd8c385639ba8297d550f29ab093192a1e89a76d7) (br 203 (k 6 10 0x192adaa2b195795963aacdc87aaa6bac7412a64ad0f979466b9aa4acd792cec54e264be126b862ade7739) (k 8 15 0x2fcb9a3c4c5924eeaab1a7226f0938531b9a6cb195ebf98698a76b3136559b643e771309bc59b69db5c4c4c2ca9394c6d32b22648d0f4ad31505134ee4aa690958d139c9094ec8736d136a9136fd6c5ecdb4ecee4ecdbbf8df3093743d2b48d57b486db5d3b5184fdaea3334db43d234ad134eeb7bf0cd2d4c50e6fac79395550f35d2b5b89b54d0f4bd135ec7b2632b64a46263374ed2343db64ed231bf372775f4feb7ab)))
(br 173 (br 23 (k 6 14 0xd564afac7c4c5ab6ccd192a31aa568b56d99a438e42bcdf8999a6d90c518976a99a4d1b62b59a5198432563b7afeaf939878a357a7eb127234e4a36dbe9d) (br 3 (k 6 13 0xad354df0afa9aad18ad537d924097f35d6ebec4c2b49d579a64dcd75ab6c4dd414fdbe92b343853aa3) (k 7 15 0x5f676a9c4c63e274b1a657b6c37daaa31be92b341dd5389a9634cb56d99a3916a1a6b56d94666934569b666946612ae9daa6669b6c51ae87a7227abe324d59f89b35c9757ac437c9964a4635db69d2ae6f8af4fd0f2ff575897d2de960d564b1ebec3cdf5bd57898d34dcaf37db616f255859a43))) (br 183 (br 13 (k 6 11 0x4c58930c44d36ad19291a9652ef6495579d8ad265b6430d5648d5b1a1e28d256b9345695251984b1a265997e28daeb1099979bec79b69d) (k 7 15 0x4c52515737c71534d5649716355a426aab1cdc478ee41dfc52d4d64b1ebe8d56dc4cb31b698adab1a269da7ed7192bea46544d33857758c7144e964257744c7bbd91335db64dd1335ca9c9489b567643)) (k 7 12 0x29b3749437e6eb3ae64bd3b899dca5a566ddfc354df9ba2634d5192afe6126e91a1e2c74d57555979635fd7743e9636eae36d4b3b93755d2f52d394c4c22c74d57487d2d5762da416e6da6dd31b6539b88fbfae636c6da6e2753)))))))
(br 145
(br 173 (k 6 15 0x58ede24b3757925879bea7d0463cd5495bf9bb0ebbaae58ede35525879be4969f5113755d4fa69aa6f93759e3719137b399a6da8aa5a5b09) (br 53 (k 5 12 0xd74ac1be61cacd7709a68492b8cdfc6fa376d056d3d0f4bf562fede831a64b6a234e8325) (br 73 (k 6 12 0x4bc84a832555d36424cd386362138b33517370bdcdd2f52d2d849c36714697a962ced74f1574db5c6a8d5a8a32355c32b) (br 183 (k 7 14 0x5ec424e1b8afe5147737d3f55d92426aab1884ac691213550d52761261b24ae15e63a0c178de57a7e9b2cc37371aa3164a6fd3c8c9324ed4f4259220cc9b196daa9513164abf0a6b98af4188f2bd3f53d0f4d9631329297b553257e43) (k 7 15 0xb712f2be6e92ada9b34c4db6c35d2b5898a29e9dc8519426fe14f2c546b4e0eda2132f46cd50df53d73a69675fcc958d558d9099796928cc9abe0e6e19253daea89a70929f41928b13146aa9e6f909978d74ed554ae9b371aa70a9ab4a137f0d5465512a2a2da7076d282b498a21f83a8c977e4193b22d2b1471b36c97e5f5657)))))
(br 151
(br 183
(br 137 (k 4 12 0xaf95270d35535152d64a7ab1c24a9aaf31) (br 95 (k 4 7 0x4ed414c484a63715fcaf98a5ad8d55) (k 6 15 0xaac94832626289d3549da1298dc4772cd926ad954f5314873615f55d4bb8c24cd2e33b4c498e6d5a5154b4f6c638569aacdc58d215566eb0dfc28d691dd7f64ae2b1aab67)))
(br 73
(br 160 (k 5 10 0xbd96f3730c36e6e92b3531036ef76359d365b963afc4cbda9654d3c46e6ed3) (k 7 15 0x6aa44ad204b1137a6adaa7acaae8d392a5ac918ae29b62b4831c5136256244d4f30efa2a4ea408be96f4d36d32227ab22684e4489b6d92152b6c4ca7c25ab392ba4ba8a53d8666c84c48abafb8964acb31))
(br 63 (br 193 (k 7 14 0x1393256316e6f9a62398e6195d43c59558c33bc4c6198e6b0deaa861da4772c4a354d924081f942c92b5636454a16dbeb673989a6c6454a4096e8f19115fbe8de599c85496eb6c25414c592aaafc44e7290a632b) (k 7 15 0x354bf6d27684a8298a0c64aab252625a4a32e3531dd92326feb184db2464ced7f58c54cc55a2ceb1d06aa57d6752d634c57b9c8c5c6d634ed062f69d96e8f2aa9c99251afc83e9cdc9895a4894dbfa1e55e7215b71355413845ad7ba0aae9ea7670c3ca9aaf39cbc4c64afeb4913226a2a774d17ec99c9c2b095d5a57d52e632b)) (br 53 (k 7 14 0x324712b5554e4bda1e5754d53da63257faf8a6ce58a70c4c5b672aa95a92a3c832264e53162889ab4df698913248370acc294ce384fa13739385ab2b0ab5794a618aaa57254d906bf0a5205a67082755a6fb4cc58990f4ec52a72aad3d3619c7d3565620d7fab) (br 43 (br 213 (k 6 9 0x23c28cab2de6e9b157130b73253631946bf152485314dcaca793b54d4f9c94f2fd9253eaa8794f227394c65797) (br 223 (k 6 11 0x26e89a9f395fc2cabb6355428d363daf6b5a36c92fe9ead270a632b43c1634153d92bf9319595753e72505694e6aa44e1f97) (k 7 15 0x58d7f0b6abf7d6cd8f5acb22777d6cd6b1f8c522684a76b1c8ce49cd544d966699462d8f628ef6b595328d7f8d89b5fb245554f4ee725a64298cac2ae26479470f2761634526e5fd4d4f13658d0592314b59923f2fad9b1eb5964a0e467250539aa826ca9a7aaaa2ce4e12aea7cc65617b55e82b09c29cc4e1f97))) (k 6 14 0x1412b45693258b24324814ddeca9ad36d22658b84325365990f47b4c3b8be559552a69fa96b3ead5d64536479663257e2b4c943d62b72762cc6f34c7b899862f662b09c232642c5))))))
(br 166
(k 7 15 0xaf9c8db6bae270a9f374f41625f9b7452aeafc4c6b962e19ba7eaaac69ec6c44ee2a79696baab251af2129e9f892cfd4f2b8bf232629c34f23692cfcd62fcb3e7d773069bdfc2fd6bdfd5c6bafe92a573f3f85ba7a6dab435cad3266e5c6ce466db1b494b3a9f2158ede4ad875ddbf5fd4f16764afa9e9b76f496b73b)
(br 169
(k 7 15 0x9c94f57e5a62464d7c9cd464a98c4c43e274b226b78c955539adc6d3f24b37192968c95545bc84b2a8aaaa63099280bbaeb2dafa1edb4dd6d7f24a41afc33e6dadd7f57a1e5fa9f139c8afa1eb7c4cc1cdeae10692dfd6d44e373b)
(br 175
(br 157 (br 173 (k 5 9 0xbfcb551425412eab386a8a35ad922c6832d6da5739145849675d67325) (k 7 15 0x1756ac852d2da90dad2b0bf5fca35d66eb6ace89c6c51555848c94ae43252daaa890e8c83bf8d720d7fb3a5739043eaf972136b6a96d20e724e4aac264a20d138d95c4aefeab86ace6da8985fce5093164a8d9ac13251ce4d635ed69b909272a0a126b928c94de37ab2ae89ad6163a0a5b375b6364264b6f)) (br 141 (k 6 15 0x1b6b7cdd5b46489b24c3334e12b45bd89caad36326eadd5470cfc6497eb1cb417e58d14db9bab739) (k 5 10 0xdf5853d4654b2d2a5b72c4c94a7ce5571ab36d5b9c8648bf5c672b4d14cd272b4d3e4b3724b3f)))
(br 178 (k 5 8 0x4b4a7c95314fc9f97b92cdc518a8cb5416a864a137b624d35b64b3b) (br 181 (k 6 11 0x2a234d25a7c4c89c6d3f0a7dc451b577d22690d0672504e1545090b151c65214adaa34d6d3164a3073f1adab55d9744d6f23e373b) (br 157 (br 146 (k 5 9 0xb6b2455557bece4beaaaa2abb8917ac494f69c252114f56e72aea42d516fbd955c49a741) (br 141 (k 6 11 0x1af14b59e6e89e7d872a2aadfd772822b563a8dbc6b98e0d747ada9b44ede17ca36bd7f57157554835beff3f) (k 7 15 0x26290aa2aadfc84cf490a8c5d563324aba96a7dfe42466564265ad516d59f66adb8aba9b6a895728aaa95b5b54587e25922ff5b5ed8759cbf52d635155730ea5d3ee211336c83bfb5499654a36aefa2ce6dd6d134868339))) (k 7 15 0x1ed5760d377b2ac9cb4ca9385212aa6d94553cd78c8a8d153153e4a58eaf372f6c5ab70f0bdda55134e4a43e72abd2caba729298363eb6a5cfc152bf2bec626292afeaec38aeaab3735eee4c4bf58ede60c4f66f8f37d6f26f7744eb6a58709af833354b2fe7f1b)))))))))))
  · exact (br 136
(br 70
(br 167 (k 5 8 0x491d4c39e5630923a99c4dd3dadad221c7560e47510992ff06a6cfc288da4f97e8b) (k 8 15 0xa696e2fcfc8f27c4f9624fd765f8bf51ad45a9067d12e2fabe4f8de5fa2c53a6456c519aca68564f0bc5b97e7e147b7e1d7f478fe5fb0c42a6a215774d4519625f8b45f9621ba692b44d235bd27d382fd0a37ac258d370627e47d349f2fc7e25698d846f18a32a14b14c85fa2cea1352feaf1b48c34cb1c1a9a9acfd0e266bf6b15157e7e24cf248d1d42d2b49d136985ba64611bc93b0cce25d5342d4744d175d))
(br 90 (k 8 13 0x21ccd44c5b9254d9865189b30ec64dc4dd5d2158f3229c9f28f0e552162de7b57c6954d362465fa6cbb5b9474dd45939e4255765f96e4794e4f92333c4f9ed465e59523c918f69f2fd371b136484b14f87526cc327c392051ed30add7d4f2fe56a9a265fc85b3cbf5bc85d9e362261944f8598a698bf312bea7a24b39ba2c95b2a9496e6293d2c5a6a68a3254cd16e94afc4bac64e24a94d6c8ea4f6b4aebe5f52914e54936cd2de54a54679464bac467a9aafa533d2fe6b3f) (br 102 (k 7 12 0x929fc2f1763f13c27d16265764197c64afa4a55f2667ebb80ed5a6496f3f51535b49ec16e8bc194e2dca7314b9326e2576522b4a329cb12a4b70a21eafac54c8874a64b310bf4fd51aeb0e2d73f5386f29cb4afa64a669e4dd45544a8cfe4b2314e4c95246d4628cf6418995d8a72ed16cf) (br 98 (k 6 12 0x1915f51924a4fcbe132a94949f13661adcad9189930d12bf15253adeaf97f1317253b2229c9f2fd92950cb21) (br 66 (k 5 9 0x5494e0a4408f44d9e57661a64b90cab11725b94e2ecb7288a758889c9447a2ceaad) (br 62 (k 5 9 0x89a6e651d444eba45a6e53967a7d1434e7e89c943ca52a2a6e163279fa7a95) (br 58 (k 6 10 0x4c9265facc9f262bb06d4caa4b12e43f9364591d57c22e4a4aa6e995f8994656251d454dcb9b39354de26ad) (k 7 15 0xb90bb2fc8f2e6d62e69e55146264915f96289c944962658a7b3515a6a53218641a64ad2fc22452bb204b9aa85546c2ed3240da44cd547a55c3f46ca311654946671ec53ab41c68a98a65922fc59946c929cad09b4caecb93ca541e4a98e89733ebe1664ba2c7b26d320a92c6ea41933314a9942c4ca2c513928b19a84c9524daccad2c4bb1323db0c8f2e52a6d))))))))
(br 141
(br 159
(k 7 14 0x1092f6476516f59676c918333f125fe4ea88b0d24abad7454e531545679dd64a8a46b9ab753159a8a32939194e581585519dd344e6c249d32465395ea9a49d6d2fb1958979426a3472329c95a4e5594656216a64ab6cdaab5946525b096b33c52e765e97d5a59f7f19e84dcd37988addad5517ac342525a8cd42e7235653551c4697a9da06a2256b9d44e2308adcd4539476d26492d46631d)
(br 103
(br 147 (k 5 12 0x23c7b13542525534c9a4b164ecae2c5328ea8c4c85747499518de28cf6bb) (br 183 (k 4 6 0x24a84cd50b4ec8ea424d57b4667b47) (k 6 15 0x5856d4d4a2a57193469591653ad684d44549354648d539325f9922a29eab33551d3b24a412c29de2d1d2654629ca32e4f614656ad485a644cc9577571352a3475d88d1ed4e2658777)))
(br 95 (k 7 11 0x13547424702246e2b08992b56290d34466ce89a6e2ecabdbc496de5dcde6a2d65aa976729a9296b378594b5455924b574ae3b310d62590e3b979425252dd06399092d52519ccbadd36424b549546036259369b9fdab61c8c55d4b30e6aaca9a9da165355942ede426cf15) (br 183 (k 8 14 0x15a8cae6b14f492b46b9c84b5afaac97317b3749e6a4ed73a68b523d4b49d3785813af2b5aeed7b36b9d5e3b312eea6ace4c4c34764ea993185a6f5b0abcc459e6292d6e3a93898d5d4d9a94d59c1fece898bc4f119b3a266f27d275de76a39ec98a4293884d5d379a8b55ae16535374868e5ad874667626ea3ddc272eeb5aa685d6c3e2ecb7214ad276a3178b729ca3279591279aab2859328ecc49b94f4d2175b478c3a9c53a645cc253e892924266a5e53b9b89dac4915869a4956b8593d59c5c59184cde8f15) (br 79 (br 199 (k 4 10 0x1852a47dadb0685d5d7724a5aa133721347) (br 215 (k 5 7 0x56d0b257472b65195ba3dfc33776c1947cf92b7714d4d50bcfa4b37) (br 155 (k 5 8 0x264288faaca9a66d59a3c24484c54d91651ad44da5725) (k 6 15 0x92d6c34eb76b131add5c93e8d8b4ac28eb6b1829735566628ead291a9d8342d5babdfc4d55bbfddc26b612c6b65ae5747)))) (k 6 12 0x26255d4749c7f3d9129b20c4568e49e3ac328c5c95258869d5c1f1322548f618f67f07f419a63f17c64986699bd4e4f5214d44c8a2b15d8265128a8bb2b4b93d9fd477f))))))
(br 146
(br 154 (k 7 12 0x2dc5aa8cad069604715b6ea66a2613951b2555acd845fac22b47a214cd2f4a2d2929185a556491328ad17e899d55919eacc743892abd5a8a30e2534922c975474d232ab41a6ea19f755248351a549164cc49ca628490934d3f5a8ad2542fe1269ad6fa2d49d2545266266ab592b12528e9025eb5a162bd898a325c43f364ba9b4b12a5cd651319aaca3a29b48adaef1316b5ed2eab51) (br 142 (br 64 (k 4 7 0x28c8f17a2fcb71642c9e53a6458b51) (k 7 15 0x95a2691d15292fe519912f4c5b596f3f0c528a53494e41264b9370b48ca8c3cd3a585aea269a972344eae1832f6970b34b5134d0fa796d42d4f34e761265bd456d9fcc4554ea6698a5e8512d4cd314bd98e046994b4ee1661)) (br 148 (br 81 (k 4 7 0x277612c4ff5f246aca6e89d444e96ab7) (br 71 (k 5 9 0xa9a1eabcc50915fa5c4c8a92e55e6267cec4ba2a67a76a6cac26d5b17e622c62b37) (k 8 15 0x31467d453116262a622d29348ea21f4bf1fab45a85f25d3f1dd8a24cc95694caba6242d8957d5a629743152b2a65c99eadab9c42b58ab6aa21510fd5b3757d578587718aa8ab4e37f1364ed318598a24649afa64ac45db34bf44d5a6707762a62a890b31469a173124495a4751569ec2887d2f4ad48959a890f4fe6226d2bb389b1dcad2929dd855115a369333166827e351dd53c8a925ca4459d8448e9695d4426e6ea9aae91a7e9dcc57e2cc513243cb4a594ca3a9929d0da28b4a64b344ead5624554954d3b4c626b7))) (k 8 13 0x4fd159cdf4becc44c537a8c8d890a7d46629ba92a28b51e555644a71754e6c290a62999d9454dd4914f91a2b3b40d64919512dcc896a2d53a215a73bac949584aca62909e44aea2c49a64ecbd3cc8c5692b7db2ac458a6249d3148467ce5899d867c84915855b5e539af92710f91adc4ea4ea3ac8adc8ccfa9b24acb02b096f596425b6622b65eb4c9ba1f7b14958e245e945c8ad35191d3498848e96a9cc521be9310955996e5ad653248490922b4a9269493e44b59885e9e569a8a669a13a9923c95214293914e89dd290a4ad3469ad4bd16a2d5a77d5889f24c9d16e5997a5ab129916598ab5930b))))
(br 156
(br 81
(k 5 9 0x13a45cd54518658c547d1212c53a8514e45ab48ea62484aa5c5614c4bac8516585212c53ab5)
(br 91 (k 6 13 0x122b09554d6a298a16bf14d4556a29cb55e8ce698b34ec8452c469733b2771d49d3554e1ecf88b1a6599073b1ec3f17cad8aea39bc7fbf97f1316a516622d4ad19e2a4d4a745566b1) (br 71 (k 5 8 0x2f4912c46289b30cb12fccaaa85fa268b2756a99) (br 66 (k 5 7 0xa8c75474d45f8a248af4b124244e8e486164c53f5463a99) (br 61 (k 4 8 0x62a8a5a9ac4144c87093a5a7a33e26ad) (br 56 (k 5 8 0xab92643ad74b44c53ac45e68a2d759475315a92144d8a99) (br 51 (k 4 5 0x9ea268b1f44768a44d8a99) (br 46 (k 4 7 0x8acc4912c493a3a0c29fcc4814858a99) (k 6 15 0x48a2ca892258a6b572d495a3a24240d8c9d2c5314fc4bb155526345aba64989622c42258aaaa8b574c924539525f8fa5a8c551495dad323f21693aa22258a1729bafd1321c4390451544912c55a53)))))))))
(br 91
(br 176 (k 6 12 0x9fcac8f26244a7e91a2a524accfd234ec58cd746b513253a26ad893cc5554659258de44fcb345652b8a429891558d750926249d2b455294c6b227c7f4c5465fa7a2f4411c64215b152cd634d) (br 181 (k 6 13 0x1092b284a93712124ca45910a74263a9ad442768eb25792cd16ae8c92f56a848bb49d33310965da16b10914c5465ce965b5494c57e0a29ad45499e92b27e37a1e5f93f23257152cd634d) (br 186 (k 7 14 0x20c7b1bc5f27c4d61e9fcaca90f68f089b258f1c537989914096290ad42663aac89fa575926290c756b7909dc8d1590b22b8894932311066256d312cd1558d7509186849592a33d26e95afca398909b8849ab33128c6229c98ad50928ce21b453932ad27491a624c656b55882d6ff3b4ae434d) (br 191 (k 7 13 0xada2cbb42c9e88b5ecbb909796694658a9c2b685a2cbbc393a9f9a62b72ab513f49eb6bda463d97685d74bdc24b995ab3a322d54628cba296bda7693a1691a45315f893aa284cc67a1b4ad2748a97eb55893b5ec2997eb99732ff46b51635d426434d) (br 196 (k 6 9 0x15d2d57164459932b122b212b2bcd444fd3645b170913d2fea21d48545484a2ab55892357d2b5ce434d) (br 201 (k 6 11 0xa35a49daa691a52a72629493f4c90a56ad42753f4c91d4295b5d13694b170921eaf88aac5512a331ac8afd6f064fd5fb38b51627f27d462a298a13371624d17c835fa434d) (br 206 (k 6 11 0x4ac8f12b4ca3a45a2a85de498a42b52e285a535d246bdb170914e61a124f4bf28e6256495a16bf28d224256728ce221f234643aca515588a7526434d) (k 8 15 0x4096a84af5354742ccf24c4b34588b2253a9f858ab379a8a129916a24e51ad3792d532849c444cb1538b1246ba26e1219a9ea265fcc56aad2e2566625747542565516a2545714c6ce245315184c94961a12911519ba924127695cc57e30e2096abca13319e8ad17e87c8c4256a6d11a3888256c541d93a53acd6248d8f57d7314eaecae434d21ecfa7e9591e4757159559456f24c52927e992b56a27e99ca8995c4b120521216ba2fc8f52d8b5ee121d498ad49fa8c5758730d09488824ed2b98afc56e633d1094674acaa6ab29662b62ab127693a5721a6ec42469aa161e4fade2156acaa12ae90f5e52357491c24b5569312cd234c98f19f63e6ea4906bf5bc9bd7c53906a4c3e9ba7))))))))
(k 7 14 0x990d3545274a9099e96fa59462654f5249aa3243946a74dca3311320c53c8a264a64bea6a64a2c9aa4f091328ead662412b62652a53d84b58f626a85aa3754a93a5ad09a58c92ed467113798a92525293e9372468aa4f5b524958494e4cac44c98a4793a91))))))
  · exact (br 102
(br 136 (k 8 14 0x1369f37c92d9d6f49d4f57c186b520c65466564d94e20c2ed7e4d8f59114eb52bf19194be49d454944f8855395a54923691944dad4a79871928cfc50d5149e52af8c63a86f987295652753e7e6d0ab5482ac494296a612a53e4fd1b48838952b522cdf3a8754a49522855a52852e8b18869f9674fed23d64430cbb3dad492b4ab298db8aeaa28a1cfc152c69fd9ed25a945333105ba0e5627463175292d2bea654e1334f495364a475029b496a991912d532b8a523a9457f23) (br 142 (br 145 (k 4 7 0x41b2237e9292afc4ca9c8d8b4b2a994ee4a9b) (k 7 15 0x4952f28629e93a8751929518dd6c94a322fd5b50c59e4a6fda57d466a22b49950850a7751465133f0852a4ad145560e4519da5228e144ba37e1c4298e3793c2e8de832365753d3c8521e9a5496d25a8d4498612e8de4328e41926379ec890f2b74c85aab45fcf2b496a44a64eb31)) (br 76 (k 7 15 0x1915a43d19c914a444dbe928bb24aa125292e44b5ac92f49529d69140eeceaba509455a1e8918be44a856931b91ac9745756950892a86b2c892290e546472a644ba44d1594e24b49d4122df55e528da5e4a6464a4f68adf44545f1ed0b48dbe5683acc5232765e0eb31a19137112349498ac2a8b3290ca722d2929be892cc55106366d2598ca6d24c51365) (k 6 11 0x42a4a9110449491acac29d956b88aba882d56e87c952f50c9fa2a2fe46df23e5281022cc237ca371988e21c522a886f98651245219490275))))
(br 97
(br 136
(k 8 14 0x5fcc49b97f3f27f5b1364e92e2424f166539766b1925db6cbf28dc48c96a484df2fcb76488a3249d2e847a9c5fadcb52751a484bf36ca92893f28b372fcc74d1474fd63489595b53158e562d45397e8d9c8912dc7137d92929375dca459952322b08e345104a2a9b1d0a2a2f4a8da4e9fcc59248c971ecb32a52225e90acc15d66bf17ea9338a726d769913a4c91a53d534fd3758ccbcac97a7f47339474ac964fd2f2fc671c4b24dd76ab)
(br 111 (k 7 15 0x5c56d98a7ec912ebd0b0ab7394c5513a8ba9d6e257d713189d2a57b3517e6da7a4dd0f4acb397d34648599acbf48656256b315f95a7b5b25e95c56262570f98895afec72912f4fe56152bf64a1f2313f48d7e43cb19272f13d9fabe87dfd664792f4c6261aca6e0c91afeaf9fe571d13756d66232b39589ba1edb2553747) (br 141 (k 7 13 0x3693d97a6e59efe59e7ea723c2df3d23d4f5b28e5b4b94de5e23d2a90898cbc954854f2b07b4aa6c17efe51cc9b795b456be257314565f1314d4d6722449085f4966244a14672dc8f44e3a4d51d9581852b3f926328ea9919d92bf) (br 91 (br 151 (k 5 9 0x9b9365997ed599c4d92e44f568b0a74dcb3a6a469d09f3f) (br 146 (k 4 7 0x54d3b49c22d9229e56285318eafc87b6d21) (k 6 15 0x52e2653a570f2626d850a749c8be8e94f514c48b5fa434d12b4e57f3f29a4ac8b5f9b61fcbf89dfc44d5994a6a36cbf4869b7523a9daa6aca6a36e9b6b17f61))) (br 146 (k 6 12 0x4c8a248a423f0c94593a9f9a627e4ea64bb2f0bf9f8c9da4a1a89a65311d4aca21eafa265426499c408a23497a1dd3271256909224fe725d8b329d327b1611324ea84b5959359c893d44d32763a8f) (br 166 (k 5 12 0xdb484509565994e126755a84893a9fa9c9552537149908e389242b09235f49d332f) (k 7 15 0x1565096a53cc43f88653a5c29d7a9aa3ab321e5e923151474a4ce3d8adc7529479491760e313d5a2c245319b8db2fd4e4ad8c9d4fe5e49c5fc75531b72951cc898d2154b2536349d3f9893a52c9db8cbefe2b3214ad532b234ca4a29712eeb234825d16c91d44db464292e674fe632fba92149c90a26a5c755351c9e8a75fc95c68b34849d42a972fb59290b3bf898b24914fc9d53b22a4cbec299)))))))
(br 92
(br 90 (k 6 12 0x4684da7c8d2ecf627c7f1c4ea1d4924a4389d4a7112229f8f21dc5f29e3685088acc9f3a90209598aac9d26c9f29c9746a3c1ac4f2553e0f646a6d1329db6df) (k 8 15 0xa8ee471244dc977314844b93e564bd4889138879408531dc9b53e63690e240a237d02f11652ac8851163a6aa8448889acc4f9233148d3f27f391372f5b83497a7911e5117ba55f4a1928ab26297a7e91af63626cb18be89936a7a351988a9c262ab1d49f2064a8d91b5e9aa610954853e22690af49f53921113135b8894fc123594c51d3ca2290adc89b549f25536222511d44886b4b94e645194eaf41d52a2052ed512a90a7d6656ca70ea9497b3114f53c8db6df))
(br 77
(br 147
(k 8 14 0x4891928a42a8942d5226ad4442ccbd6aa2244cbf5b95a23cad26f4d4ecbd379915f4c91e43624250b551117eb7226ad2146e1b689ab48f309354744797f4d4eca72507b888a18d84bb6d2f44d5a36d6e2351eb510b44529226623d85fd8c409e545253515991b91832a565eafc952873d4be7e2924ad75252f44fe924aa4b4f24a87cad5b2e295cde9a16aaed6469125aca2294cc45ed144ad7e4a94f4ddb69e94f97d342a36d2f44c98a9abf2a2951e47b25f231435f92a97cff3699)
(br 137
(k 8 15 0x6f1fd0f37cb704caba9360d475b899559525a86b1fd4729d2f6916e6f8a72dcdf3d88d444d5368879beb72f4a944d6c5f92f5bd0f2fd6a16ab7444671ec8f1163c8c98d91bd9aa299bc897c74c94e49aa5f0f928b1aa26d98e45c7492ca6ba4445ba22245932927288dc4546529e8c2a9a3a88a65bf31111928c225e888d592e6c30a22494c8c95a44c9e516122408ea88a4cd52228ea65be264c94856ab325223cd549492a4461c0899272911225129261b88c92ac8d26542325471be92ca4bd4d662494d52732951e4315)
(br 142
(br 109 (k 5 9 0x92ab4b52ac91a76a7246bf29a4492529e634306ac8d474ec5f23e9e4961f5b) (br 95 (k 6 11 0xb537c6a96e37cb5b697c6f9329193455d3b62d2b5753250e9e2a5be8315f2972f23691e8d974ad4fb48a7acd3148c965462325111988634c5be5b91b2de46a7) (br 32 (k 5 7 0x37cb514f3ca7b5b0b55598e6f9596c59116e56977513ca5f25) (br 144 (k 4 6 0x2d687490ec988b79192ea71be83) (k 8 15 0x9fa8eaf9dc615a48d262b8eec6a8a156d4929eb253d2b29f5a2db430b39296b5b4ac95a9c6aa874f3c88911a5ecc44b4b016d5f4467e87d2e86576b7912564ae9e46cdf3ce0c6dd0f5398e24489184a15c411aa39446153956639173111ab4d4491ad23091b593cd9c46cdf354592cca23090250830a2240a9d4935cf4274d353d6750e921d894d0d674ad4f928992148d2f48b2a49150d4f205115392529c92944612044b2f)))))
(br 162
(k 6 12 0x53519325352d49cd74ac97aa6c94a48a6a73372549cd6d49a78b2a9ac92f45696eb0a3735bc97129ab8c44a6ae3356f869d3565ae8c9634bd4e64b31)
(br 167
(k 6 13 0x4bcc6a732512290942485324858192b54ad033b4b2f42d4d545434c8a6a7ec943c8f4e64a24aa1b6d2f4f4411927956885a654d1d5356f92b51d394fc535834a882add8e2331)
(br 172 (k 7 12 0x4acb34dd4356c486f2a4ac2a708d90942b526e4fa86d4aa6ad92395a732516e222bb3256a236a6a5e994d4bd446f2535434e6ba10648a653525e9a85558652a6b25116f83ca645d5323d9be69a36c94e64b31) (br 177 (k 6 15 0x569335d29cb517e26511bc8ad4454e4d4c90ad94aca9aa9a53b6c2510464afd11255be2a6c937c6f92a97ca6bb31) (br 182 (k 6 11 0x242a98c943d3998c9417b31484db5ba36888f6a7094a37313aa4216e8dcc51a64ad464872534d2b88c994a22df) (br 187 (k 6 11 0x2d4929954a56a551a450d7e4a9b6912568791137d2ac190fb38a3a1e95d2d8359cf25bc7f37d0f6d864add3944464a72df4ad7e2caa6b248d2f64331) (br 192 (k 6 12 0x1714ac878bf2565628491b8ca49b90653a4a4ac442a4956f8955a895194a92454ec91b61e4db5baba338f68d91e88a34bd1aa1226dadc6d922ad539351ec8f5a84b1864b3b) (br 152 (br 111 (k 6 13 0xb8cbca3a32a8d3464a7f0b21e95a8e12882a992b97a7a4dd43545b65fca44acbf94a9a1d6e25c54d64cd45392b5f94d4a9b711) (k 7 15 0x97a72991ec45932429225fa42b721e4fa5ead0a9255925e9711169fc44bd5454d4cde42154e29d7932b3525ec93c879208a79e8d36da4229d2b5f8992152a1925fa9c1e67b5b2570eb52225e8bf4fc5fea515485922ca994471a50d5b87a732512b43d6e56a4a97895cbd259488b0f24f97eb74fc6734c7b12b104d32ce5e6dab5935d)) (k 5 7 0x4553990c94b52c2a89a44beba4a8992b54e5852b4e64a91))))))))))))
(br 142
(br 72 (br 137 (k 5 10 0x13295a9cc71264c916bf2dc6d8b6972245b9527b32264897b485eb7c8b258c25a57d32622b3) (k 7 15 0x24ab32eca129d4f35437d5d22d2556d661665097a6ba7859942569ae564ad4f53d2c5398e419776717365d4f599259589dcac3cd3d4f2f08d17d162a5be24ca8d24174c88b132b30a259b7f220be8b37eda17c890f250a2c7312f49d3b50f22be992b315abb92898a46ad2244c9be45acc5691e9d13240992a94185f1cc512ec2764aa79166f85eb3268bb17c8b53afc2634f37d7e27e864ed2925d4edb)) (k 6 11 0x2aca12a41ac8b4c9be5b91e971ec4452f8529e9597e66d81b4b4232264c8511c2acc4454e6f551215a55e4b54caba6f85b95659942892fe4b31))
(br 147 (k 6 13 0xb318e59a65252d34f1b656a269785994249976bf2549dcbc4bebe5ec4e4a12691afc5faec2ecc95facc7b1ac47cbc2fc7753e6ea18f6db44c6da5d3291) (br 137 (br 52 (k 6 10 0x992d4546d2257111870ab3135958a7a3a4a1d48d2f6721be92ca4894d61e64cc44c9295b535988c24a5031514e638bf2f469ab4952a6623d875444812f4c9265662b51291) (br 47 (k 5 11 0x51ca38aaa2a62599d48a9642fd66c906fa3a0c6f9ab0f0bd3555ab992fa791222c892cd7e91) (k 8 15 0x25cb32e290c54b48f659a2a4e547168b8a42508b5935909ea5ed22f5358ad1495a7222e8e1bf2b4e5473388d26492ca61e43cdf2fd933108b26e830bc4723d6e549a64549922236ab54f1b62da5d4e20c7324c8b1aa989b449a257e264c92f44cc446159a44444c9265291eed243c3aa1f393266211eb72a4c734e2a16a750754d4d51e96b3943c5ab2566126b72fcd31114c91630acd224112e3d947599215c62a12f691ecb7a8eb34545aa288f192b55752537e6216e5f96669c94569524e966df1155f96669a2d224b192264b353cdf5e9aa2845ecc65e37d2594a222a699204752f4d529f471664c94eb4aa729075288f644c452255))) (br 74 (k 3 4 0x9f2226fb24bd) (br 109 (k 5 8 0x499765093f3729eaed0ca79be5095a0996391ead41afc9aa526482317d4f888b72b91ea7) (br 95 (k 6 10 0x214ad2649f31c14a4a538be47a2c539527306531d5a22d4e264c954a0c4997a4fd3e6492b5353b4cacc468654c95abb) (k 7 15 0x2648d31cd32ecbd132b32842b4991dd662cc7b23cd331c9f284ad2f4d615a509ac820f2b322c9f4b0994ed4e6397a2dcdf23c9734cc72ecbd2b4a13cd9c265662b54e478a72ecc72f449accd62cc8f4ac8211633e1d1b4fc9f2f)))))))))))
  · exact (br 89
(br 97 (k 6 13 0x26f112c4246228e90212233adca94c8654d4eb5511195aaa8e849adc9b48e446fa8519192951362a9328c9bebd1272a4ea445272a496b5) (br 132 (k 6 14 0x2f4c93546a891dbd9760d3733e7610e552457655c9c2ec9f2f51d4c96a4e864c9c47687ab5a5aa4791d2ed466fa6c49daa5366e479464f4a3a19bf1913b26ede3249d354ae35526b7) (k 8 15 0x354b729e92a865a9324796f9516a479845be4a5a895a7a6ea34f43e8a7a7f0b0be9dadca94655a37d2a4ac50d6154532245466fa5492af537310992b4b53557650e764956b23e1655885a64a30953e9324fd5192b542164abd24a9ca7428e7e4ead53623c95214ad2f458a226497b2514c338aab19842b48a2a8da0d69d3e945495623a97a42a65232715a299be10692c2ca928b4d4c8ea428895e8356168c9525b97c8892240a628328aaa9996a96b4916e2624ea234f49e17253e87d398d51aa88db41bd5a6aa0c2ad3b9393b50e17254386f0ecdf2d42d542e0b52354852772217a4eb3351bca6325125509325a93b494dc743253637c54e0dab2b85e11e8e896649229b22c22d3a4284dc9e1ba5e8b3e936b7498df4ec5449d8eac6339222f5929b2a52722ede2ad9f13)))
(br 103
(br 137
(k 6 10 0x26a93272734451d23ac313261a1253aac9aa3b4f11d3248330ebe324c397cec4993d18656a7b514eebebba9e4d64f2b)
(br 97
(k 6 9 0x9948f169d93f4ed5f8dc756313f3593f49d1b29aceb9ce43fa6a4d5279288ed7d3f8d8479644b19e224949529d332b)
(br 92 (k 6 11 0xad2349f2750929c23d4f1852529e568da4c419cc4253e589425488d2a55abb252228ad848851cd4eab) (br 132 (k 6 15 0x4d52714f555616454959e764d652b6858a0d499fa4ed511da494f2f13b9aaa25ad3b93c94929514d51925eab2eeff1b) (br 102 (br 83 (k 2 3 0xa321499) (br 146 (k 6 10 0x15114649906558561cc9c95a869aa4ea89fc67d275d9165dd4549d519598c53e8691a5694a62566769aa4f0b) (br 65 (k 4 5 0x51a2c9921693d3c4ca9f43) (br 164 (k 4 5 0x1274d493a32d516b431528ca871b) (k 7 15 0x6a9328b30ebb2ac1ab2b2ecc945977584854c8de2ecad5a897dfd6753c97a372be3a54978b52b4991bd2a3b116399562046ac8464c452a4d25e21c7f24ea7a8c7324c88a2c4caad2ba30519269922cb54ae442545f45aba3796b6d))))) (k 6 12 0x2746b4ec4c9524955abb1cc930d5459762eca74191924a41ada53953112223124a26a9241146a13e8e71d))))))
(br 138
(br 137 (k 7 11 0xb795c4c95aa7212326db2f2ae5656197e2497ada7f1213fade5665f5f0d7a56a760eaeaf9375557f1875b6635357e5eb71792d54facacaa914b273374db122a6a4cdcb7ced4baf8c922c4319d095b8c319d532915f8d9374adbeb08afd155397a9e53e7335) (br 132 (br 154 (k 5 11 0x3245e8bd56a444aa325696eb11766495aa10aba93375fe369da7ea78ad979bf31) (k 7 15 0x5563692ced4d0b164ae256b0e31cbc142a323e7694864ac3254f65e28ac958d552ec839ba9e2e32faf85de85bb25387cb961144b1c4a6c4c6e22b5924a6aa30c538868b36efeb729a9885bb2451a9ebb97db45367620549aaa8a5366e9ea6319)) (br 97 (k 6 10 0x46cbd2b294d544ca37631be499325ba362de4a53cac4bc99a6ab294a6a29d7b3914246c44a356e1432546c8d518a36f8a337d2ac9) (k 8 15 0x29c6ad74a9a565e90a4ac9495ad43cac68de5c6a94697a378b1495b5aa4854992a5f4f0b1dee42488ab246528ccdc53a9e6f9329286fc2d6d465354d86fa54b52b48237cb549496136df494aa2b485a64be5b5194d4e617a94c2d195b4fa0bd8d9bf0b4653543cc498a16bb92b2ecad5a8b72b499539375ed2b257351365ba6b2f48c98a6b0b6f8df5849d9535726b2fa78aca5291b129b1ab6d2b2a4ac298a42b727698a8a9bc2e4acd))))
(br 145
(br 54
(k 7 13 0x12718621e1229d7f4dd094c885274ba4249930ccf1b216342bda656a4ec94a694d9a899328ea27e4a494fa2e50a46c90cbc85c959a1369f30c9294f1d4ad6ab71162469a264a72d5098d858cd50b2de4a2dd0997ab44c481285294ae6abd8a7dad7b4ad1b36e3285952df1763a9364ecad2652942522254b9a889b12a26c9cb958894a5f5719485cae42d5)
(br 47
(k 8 15 0x1351329b2fe33c2cb9a9a4fd278e9515ed0b2d65ac9d325ad3b58d5749ccf1b2f693a6a92cbc52d3f49ed605eae264a72d4c38da5e13661aa4a72e4b52989f29ca930cb92e85daa4c32e4cf11119132cd0a14ed3a8742491458638a68d9fd0b24d064bca76d848a64db106875dab4419514455a5e89b5c88daec6b24c46a4e4f20d3e5a9514a44f50b54419354988e3192b25649a97574bcfe4bef61226dab4b9284959b6a78c84754e8b20d521531d29e438fe49b34b985b7c85a128d8852447933e939cc9f08617cdd2b19d3642ca927c9b24d064bd276d92b46cdb26d86b7)
(br 40
(br 146 (k 6 12 0x26f9713b648eac4d9ca59b77f4ac5567697a6eb9afe446577b05e9ab678ea9e26cc353e57512b464a3a14d596ae9fced77bfa9e95cd42629b21e6e24487334b926e9f0b) (br 92 (k 5 8 0x56c4428dbe619d4ba95a37cc3889546f851b7d5b352d42c6126f96ad5) (k 8 15 0x9aa9a84d3d274a53d59d2b2365bcec48916246ba5a95d2d57b4d92f4451b6693b2aa4caa2bcc6cd516f2f8482dd9b1b5ed2b36d096f8a6a5e9158cc94ad87372761bf2b9fade8493b42531b3a4e2bb27334aca526aa5f0937c48a56c39be442ba919398622cbb84898a45271beae8a9a7b346f96e5dc250613256942cd1067330c76106cd106c1a5309474c326dfc4c87d2a826d331b37cb71f4ca9a8ea2dcdf5a91d49d096a8c1a1c93a629156d24534b54dc5d9518ea145d0859adfe36544b58888dd44a94c848a2d2b0ecdb1226493e95a6c48992c35b86dd3d3706f2b6f91d3355aa7)))
(br 26
(k 7 15 0x9b30c245093349b4c8ea9490b5ea0c6195a3b1b66190b1fcbb419345dcc35ba222e89d335326f8fa56a9c84a3a989863ec948d94f568bd6a9beb92226488d35463a6863b888d23a8110b2510248aa2d59d8619be95234a92b4ea22c4b18c6b1ccdb16e6aa6cc35e88ea129b1f498aa2cd30d3289)
(br 19
(k 7 12 0x13758c6f92c54d639baee95a6c2dd3656ac7671372f17a5c94e29d06499364cd3c419729ba9f27067325321fa525eb0c6fa4a6a90949cc318e9a334b960d4d49cea46cad214d512250a63259d88336c9b30d7a285971877b19a61d4441c9d3289)
(br 12
(br 33 (k 7 14 0x12759d2b4dcbb1525b8bd15632a72f65ba4fab0913f97653e845a95a6a8879e97b9710e6a8ad356f25ee344f632bd96e93e0c5b92759d4f4ac8e59d4f4ae624ae9751087334b926e9e2e5492dd2bb38cd2e66e5ac4d9ab4f93c2cb1ace5caae58e6284a4f29) (br 133 (k 4 5 0x1374fc4ae4b1d17ab917b27) (br 158 (k 4 5 0x484a120440942d526311) (br 168 (k 4 8 0x4d53b2929aa769591c90a554b26b31) (br 193 (k 3 4 0x464b75ed27) (k 6 15 0x26422c9d426ae4d53fd789e4897b6f232a70999892250a4288efc4857a12b1953e844de32bda4fab0952224ca75532deae27b5e53922484a75ee5c9aa3aac881244a16aa22b890e4c92129d7b8d))))))
(br 5 (br 68 (br 149 (k 4 7 0x242cd2453b123311265dae4c3) (k 7 15 0x13b42c6693b5c92239a4e8330c2f57292927419acbd94e5e9229b12741ebc9d8c3186bd1d453b069ecec99bfe8c9d986858c32ec93d184fae525358914de5c4467e938df123095766f8b11d4c45dc2536b1885354a3398b79d8912f587671aa92a2242ae26f97a9d9334f)) (k 6 14 0x4b1ccc34bd271094dac639a4e61cdc39907af137476ee93a5ebd89b5dd1d49eaeb5a97a30df30e6e97a4f9718692a229784d2856e56d9c2f5aa97ae2534d5889326fd3c24d2f66922988df5c9872b)) (br 68 (br 149 (k 5 9 0x5453d07d26d4e92c74c18dfb897ab924b3b2226fa5f310fe53926c3) (br 179 (k 6 9 0xbd24c85a651111b43a9e9dab49fa76d50c3a88d58c95285a8c4fd3b8e906489316495ab71975baf72f) (k 8 15 0x33527177092eeb1af62f5229b2126fa7bd31529d92f4dd3c0a66e4dd0626e4a55c912f51d5c9ac6fa124d5271bf0ba78a94eef3bb051c2d274193b4debc61af6bba129d95764d6b37d2fa7e8c22c9302327aef464249f2444eaa74f4d861cdd2526c489768eae4d79710b4a8df4be925c94e1235527cae9bec9122ad58e6f8b146619265da1627684a2cc32ec93d1823c588d97685a7acd1ccb944491418d510727234ab9225ecd45ca4f0b35dfc49f5658ca8d5d27cb8a331648af69b29edb22ede27e98a6f512dd27c18870b9a8b775760c9113d7626ab1a92939aa6fd3c8dcde1773))) (br 91 (k 4 8 0x20db67313d1062bcfece4266e9b136c318727) (k 7 15 0x5ed2713210a5acc53f4bece266e64266e5acc333c6ca8a6a4dccf8cf4f85c9427ca929d325c89327c752c432a653a13298a9d372e51a42d7b5ac44aba6e4bec6424cd2e69e2135719c9fa6f1b4bd0e5aca28ea32a650993ab4669298493f4f5358ea5e4dcb993b5446cdb8c8a19a8c3548872e616df))))))))))
(br 152
(br 47
(k 8 15 0x16918536a6a762f616938b59c8bb1a53924449652b2d0e5e990b92d5094692f4748ea5ecd2d5331b152176428ab29d3e954c9275ac444c8eaa29099aa4a2350a21653a6cab20d7a1d53927d6ab7142559322448b264a75e84c9872b3252a17b1d264754a52b5ab7c256fa122a742e6a2596e266221727f11a85252b52452613284aac3f8864999494924444fec7418439e46726a4aa445bad5b6444559d484922995d82e99242d32cd44d091f49aa4a4a93532a4516ad)
(br 54
(br 70 (k 5 10 0xa730d0914d6191632612b711b42ce4b52545aa128f091324ca5092a99) (k 7 15 0x2652523cdf1191928c953571326522654a9d0e06585a325bac4c723c4298e32c749948925214fa10a4aac51d1d572ad15a0357113d574ad83534ea2b456972759491d44d0930d32226848d261a6562b524a428b94d4b51be5a987293a84aa4b294753215a549227525456cd592cd))
(br 33
(k 7 13 0x1a4993249a8f2329928caf464932cd0ea9aa345e932548cd2e4bd858b99ead4889395b833976651f4894c89a90a92a444ca4b2744c53a267d24ab9569350a941882bac445d48324d5ac924aa7a5f1d10aa2a659a49492cbc2b54f352da92c2d7a23a959773517695d0c5bdb58324a26cad9b9730b2265ccf56a51)
(br 26
(k 7 13 0x2ba8d11a7515488d15354945e8b23ea143e97a429524cb3450d0b8e9764cad46684cb354e938d25153516e54a9d221beaea466e0faa724e261f47537cb55cab43a93264815c8351a2256b24994a9711d49966892cd51d2e30b0f49a92b1919427d6e4c95ac95e95d1327525461cd51a18711234992f56a89)
(br 19
(k 7 12 0x424912e23a932cd10a228ea3ca3232992bd26a3aa34889864697a4cad417b65328ea9a8b4993755164a1f4411646513650a350a1745ea3a949428549454c4450a8a996691910692885194ab53a4493c4c20d1d88879648ea4cb346fa4ab95689b49d3724f13334c31beb94256a51)
(br 12
(br 68 (k 5 8 0x1a499132bd16a42dc45e91b590d25e91b3516a8c93546c442f64a42d2a30e6ac9) (k 7 15 0x61a34a11768585095b192134353ada565119b8ad5a4a189a1494a3a88e959513f46d3d88d14459be84cd464a7217a64c2c6b29d5b251769e9136ad16b18df44c6697261e4c9aa17af8d89b2e4c39fa12b5))
(br 5
(k 7 13 0x85334b50a75e992215325891a4951329d6a7d1625496a4114e2d6269289966a843a942468a337d6ab90851d59a93a26348ab31c8f489252d572ad09b28c8b29d0b2ed6a2648d508c92a285a9f1d27e45c4450cc942d7ab8cd6d250d092134f4bd67286a8a169ea133fa591117a56b25a5234b59b8ad334bd1355ea22851d4a19be88a563289)
(br 40
(br 215 (k 7 15 0x46936b294353d139a8b718e4a5aa9d8324e92ada4d8b55cc2c88992bb24a29d0b5b525889925e9518e94344d2b9ada450d135392b49f7ed5927cb951c1ade5da179b2226497a8e8549365b6ca9296aa760cbb42f0f910dbd58a6c6cdb22ede25ea1a4e7fcb8c95370649e165ddcca2a6a36d4f19) (br 187 (k 6 11 0x14e5a90b49e4a2469aad4e461c8b56c44194bd9288d42892c2e8a5aa645345aca55153911c1b2e1564da57292eb1149943b789126cb985adc4dd5a5e96a465354467e4de26214b52f616df) (br 229 (k 6 13 0x24d4f49cb9a6f6f24fab29e8c94f9be8446573b2e5ca9a6f8d60c9aa9e8cde49aa3b5142c53a6e444eaca8a75b53742888ae5375a9375b66a4d54349e4b3f) (br 159 (k 6 13 0x2b53b9aa8a5515a4519a650b9669d492a8a7d0991d59a8517542a8a9aa348e9632b50b9aab2bd1322b499ca9beb5) (br 133 (k 1 1 0x137) (br 168 (k 4 7 0x236832e513494baa26a6cd53b) (br 178 (k 4 8 0x3e95ac92e7a566c93b0f9126a8eda45697319) (k 6 15 0x54e366db169dad76f22253d579aa864d632a70cd56932bb13b55e6a5ba868ca9e93efc4ee868ca4fab29e4ee6ebcb2216b27c3a33a12e2a9ab288a3a4d5199de5c46569ba8adb1a138d2da93a3383))))))))
(br 215 (k 6 11 0x19222e224ca9d8310e929430b192bb0a95b5518e94f8892b9ada49aaa69792b8e93f5d6239b2ca9eaa2536dec197649e1773172b694f19) (br 187 (k 5 8 0x14d50d39192acc94852161dc8d8ea6421e7f111574fd138ea22df) (br 159 (k 5 9 0x2d69daca4cc74c92969bd6458cd2ac993351564393311) (br 133 (k 1 1 0x167) (br 168 (k 2 2 0x47535) (k 6 15 0x2af352dca92369bae688ad3432de49c9c55e6a88a3b19111b6a4e9aad28ced48ca4fab16a5092564a33a11639aa3a88e5cbaae68ca138d2da93a338311a31d9253ed25c4c95b63365))))))))))))))
(br 68
(br 166
(k 7 12 0x284c3a972154426e4a3084aa6d6a17a9b1a5322ec9326e9b3ec9c0df4f222a8c964e9116f4f5429ca3229253a46e228725a88a1c9475234b588885a7b552f4852d6431d27a2855192a6a3a8a1428852652a5a8df23c995eb0c232bd48b02b08c24be42265352354309)
(br 187 (k 6 9 0x4652726ea1a568ccd493c451d23292959596560ce5ba875116e338836ae063a0ce5bc755949cc38892554dbf3f) (br 194 (k 6 10 0x2e29e86ada48da89433519aa8a765cc2c2867f1d26a61a3a15a46c7559183929325ac9cc39fc4521) (br 201 (k 6 10 0x44ea2bccd452559b8a7250cbc89a4e61c449399a8ec2c9aab237e16b288cdbd4223b6554d3b56535a893b42ec2136bfb171d53d2730e233f) (br 208 (k 6 11 0x4e4b8b5eb0af2b2927a8cd45464e66c2c97a5693a9e50aa31d13989a3a93c446497a42dbe6a92730d09b095954d354ec9aa3519a8884af4d5325223553516a9ac2d4210f1d30c97c9e233f) (br 215 (k 6 12 0x53adf3554d0b2729ea9f1d216a116b4d67aa1d456129e8e987111498590b9aacaa8919354b5aaa4988d40a6b512a2a4a728c992912a2b7a1664a863a07d5c94ebfa4b1d10ec325f2788cfd21) (br 159 (br 136 (k 5 9 0xb50b55c94e26d9f92aff1d10e4cd3c4cab2c318bc192327) (k 6 15 0x125394944a97a5a8eed523ac4ab2b2aa685b7c5ae3a2d65ba4f1d356caacaa69d9251066b511846a91934ab264a44c4a6aac93217d4929c4d6a3258e992a12b2a790b4d64e61a1361)) (k 6 11 0x2726acd45f1714e5aa64a4466c2c9ca4a26539b88be4e5231d1359e92733616a10429026acf5498e95f4dc92d5cab98e6b511279ad84a8a3ab6ab2a791b5464e2458711))))))))
(br 54
(br 180 (k 6 10 0x92a3a8ca16354adc0a44496528e9929ab0256a845e63aacaa63566a85d444749923a93ca50b4f54249c4891a5ac7722286e2254ad356a34d) (br 187 (k 7 14 0x2134310b392568ea6450b02475895ad5fa8981b2aa628676589395466b25017a4ab3d44a7e05223090242562d52526063a9292949542df2321364aa65252d48793a9e23246d45212863a2c4b1d4571486122dd2537d874d) (br 194 (k 6 9 0x24b294e5192b264a6ad8a849caea9295a6ae0450e5292a32b112594a6a85d4424a9b9d8b132499849352148d618a1c252794892a6e16284d5605714863b4d) (br 201 (k 6 10 0x4253946525216b2e048ca6a85ac49aa3237e16a118f8e962acaa69ba169ad4449d4f4d8fa272915452126e3a31290ae36f60d79546125bd795444aa458329d874d) (br 208 (k 6 12 0xb12c68daa32726ab2a4a3e90a4a96ac32e256993090569d48d32542a88c990c74252515f43d3248d425225f48d4646693a6a93281a885aadd1b324648eadf212992b54249539545192333542d633f) (k 8 14 0x50aaeb7a6ea8a4ea7a6c264a8c964e49e9e911622551928592aa9222329160d65b8a42a8c249a8be5389a928fa428c94a8755ab0cc8a129cb02469914648d166a2354852a4c92096a192591044d356422645d234c950c7449e92a6a4a49652494b6ca6129ca32244832ac49d6e9b24ab92c664c245ba4a4cb0d62495394a51916a6aac50227a424954965285e45422d48489b1f4b55ba846119ab29299292a912125aac426ab9588b148ab493972495391be92ca52230a32136b9234b527d02d5c081956f654d5553349512b252aa1225d9628d329424aa648eaca949629aab427693a455a2692a2090258a325cb56a33f))))))
(br 136 (k 7 11 0x12b2ed511be5396ab924b45256a6a8a9aa4b4f192b2a3655887534ab2654e1aaab5347dbf9915e64a0a94d9278357cab5cc74a1936b5a3626c63858d61365ccac915d91b5650655c9c475392c896339925b86725532c3) (br 168 (k 7 15 0xc3425270a7cd9165d8a1a731da5ddc94df46aa4abaa976b0df46c992b4b78e9ab6509359cd5ade3b5f2caa28df2545cb5653591755963aa291d939874d0bfb55655563aa7a8a26d7229e9993c2cb597685a9eb9cd4618a5ab3092e4c3bfa9f3b) (br 80 (k 5 9 0x22cc309ad2d2b94a4ca72ec2dc5baaf5f49d191bf8194e0cb5a868d96e4c943a79bf0b) (k 7 15 0x6f92a5d1246f96b394946692b1b1164f96ad52f2aca76a6a929ca323549549652252d5554951bf458594d494d52b46fa4b2914d94d9702474d52f3594d4a4b0365e08a949d795b50b4642b4d58ea9e5ca4f81d8929335252dcd52b4aca9a9da724e6164949594e4742912ca5b55914ec349e52a68bb29cc39a92915ca72ee7633527858bb5e50b2085759a84a4f2913b49e528ce357919a93c2d2361)))))))))))
  · exact (br 89
(br 90
(br 97 (k 5 7 0x939368f12a54936df24e54a6493c44222a949d32c9) (br 92 (k 7 11 0x28cdf08f4864a519be751be37ee25086f9467598cd443a266f85f2047510e7e4fcbb18847c2c9b1c4f21d49326d3a1d44b2eda7110a926e428992158caa246889429b13e5d8427142cf210e3c947110f251a867e08143a84ab13543a6c8f6988148612d5) (br 132 (k 7 14 0xc907127cad6a8ad9ed3b64861d0e1a995764c57a176649c571204724ecab16c3a992c58d6559ccbb23c9c25ea1c9d46479ab6d09f6a91e4bcadb8b4215ac92f66250cd46aa5e35976518d528d259082659271b0935132c913ebd989429b24a6489b23c9f205aa2855ad3) (br 137 (k 7 13 0x131284649351e56322d0e4b9c458caa2393b2712e154e645aa4285aa56b4c12a4c9548b274e293952699a493875204c9354bd699527d06fa85212a91d2b4f228c8710c9764899458871bc8f2ada64e9214bc4ccc57a9b) (br 77 (k 7 15 0x21c5d9e49ea5ed34fca327443a428893e50d0b4c850d0ba5a5ead2647b08b4fe5ea3648a35e8bd23da7310b1a7f31649a65ed141bd324fa6a28d7a6992f28d9228e64a47216a887355433b0a11aca3ad9215c4a1a494f1e4219566b28cdf3895b5e52f147311464ca864b1d) (br 142 (k 7 15 0xda87549a63b13e518a3478472b6b69dc8f11f43292b6d3d0e6f9c456e865d59985a4e4e88769c94439a654a9c11e8733c7611e5369e873894e6f851932a14c64a5524e3c95232253cf58b4a54356cad86c56e856d4397c25cca20912445294c55a34c51aa4fa6924e858d6324573c946548711132529d0e73) (k 5 6 0x53d5b42c5d9564bd8cac92a9e98b2ad3b97cfc4f9424a91ed3)))))))
(br 86
(br 72 (k 6 9 0x264b11be4b90b5582242c432251ebd17a2e8bd24e2658adc5ba225e92f43d62d325ec18be3b98ebb) (br 77 (br 111 (k 3 4 0x2ac9923a89adc93) (br 132 (k 5 9 0xa10c99796e3f26eada261763fa79bca185d9c5312865e9f97c309268f0b74f4f29f) (br 146 (br 137 (k 4 7 0x11e87d6d2f11f835bc93) (br 142 (k 3 6 0x25298a232f21ca3) (k 5 15 0xa3097cd54342c996496e6397a53d7650d2f87a733151458a6a53e5f27))) (k 6 10 0x1bc8f4dd1308f4bd8e5e92f4dd875d952992623e932a2895d763a89a2c43888cc4de4c92b4bd37444fa264955268a50e4e4f5491aca34be3a0df3547551446274f)))) (k 8 14 0x1111a66b1115269e6fcf46f95dbfa4aa4cbc38952a30b128e322c5a64bc28d2f679927116251a7b1925e4f99e47b4cd228445ac56e4bd3d28c312544119228cd3310e23cd44a12a8794f42dc82254e2464c2692fc24354e26996e2f47b2b63da572705e49adc6aacaafa3a33e22d313288a526faa4fb130de458bda588b264a7de67a9794f0f658a5e9925f259389949d5106b37cd44bcd59aa2c45aa55d89813e67dd53d44e6a6a9c52f0e34313d3896250c9ca1a6a5ea3a6ac661287)))
(br 106
(br 132 (k 7 14 0x3ec84611368ca04a5894dc65e89b42c8955466421d4852469da532128f4ba8ae4464a5d4572890d25c869cecbd21d02644814d4a6a6b19308bb38a542defac8a32464d32dd06254a30de9b5d8792469ac653eb10d327c819081fcbc9aa526f12e5193c4da7d62c90369c64e1c8208ca24c9c892a86921ea21dc8114d938ee51c85512c53699) (br 92 (br 111 (br 137 (k 3 5 0xa123c9b254a3) (br 142 (k 4 7 0x4d9e44f1366b4bca30f321) (k 6 15 0x25688a96465259aa4697d3d9507b3393e4bcea9b67c42a964de2ca5937812424addc94a228cdb41367948eb2a5a5e26d2b63))) (k 6 10 0x731949d0b1544a962d30513c8972248f255a75d0f22a84ba8521445a64467e18d8eadb4b49c50ac4b494359486a325)) (k 8 14 0x4f69e9ba7c8f27e2f91e8b146990b12872a51c945e932ae8992f64a6f8509126497a30d3d5d1594bd425ec9485926409929943881485252ba525194869e92a848914f27f2550b2485a65113ec744469e56eba928d321e37d3ca7a929baba9908f446b258a422ad3b97c950e574a1aba9791e7d2ba9912a4796251a7e97c953727035b4cb7458d32deba12a50b4c69d0d272dc509564a23a58aa5274c9be29e6f25e3791e8b11d6497a9916edf4d89b22327067509166497ab71425e91e4a8a123e3a88b4cfb13)))
(br 94 (br 111 (k 6 9 0x51d296d4492c2988b913a4ab0c9138cd41c5721c52289a134318b5dd728e93d848a760d5b89adc425519ea4319) (k 8 15 0x2255521693d151508b1be9e26d325384d8fb4f2324dc2447a7ea7a1a8c23d43a792726c4894d8ea3e1257ccf6194e22623e86afa6c4eefe89c9d332f23a978b92c45124448a4255a3da6476161945123cc94d8891949b1362e6ea4884893f594d481af9068ea14e212230a42d342c2b1c49b3d95149c489629b42d32087329c4b0c2c9b91e9b51c944c899898a2a2a42a65224d9724bca34851326e4a13e4e946b944d4e4bd3d24a44c844f94ea310664c4e12b7)) (br 66 (k 7 14 0x2e4a124a519be88a0426d095d99e61a648c94243c654ae4ab1226509358483aa3adf4e438a4e4dc94466ea464825d6722a45d464452063b112658619d0f47499136389628c9d56e16262e228e932284eac324a3ea6d8e222b0942589f49b698211c4474cf3aa8484ac5729d) (br 62 (k 7 15 0x4749b1321c90212d55a51e4a1051554a1474814456e4da32699148891128d622a532650c333c654c954485098e8c32e6528886f94638ca52553542589218c9d41e55f26ca942d322443da6d1333cc32e622519be95) (br 58 (k 7 14 0x1224d9134bd216199e69d54146489632522895adccf6f986b904be2658b0c6f4256e28c67a5f135c54d6fa85191628c89b13638c24c31a5320671f92e278dec92ec9f33cb95189893e63a6c87244b98885c99f3517267c45be95) (br 54 (k 6 8 0x11123c1aeaa50a32550712e4a22e4f22c54325122908d6588911cd32651865c89b30d094c899479be95) (br 50 (k 6 12 0x694da1261962990c94d9225d99ea315d51c678dc6b98c44df09948936445291a4888d648a6448ac58609794622948d24c962c34259e08b5ba449b2c5a69d) (k 7 15 0x58ae46f8de848b18ccd4a10819a8d3552644a53b5c82249b28c44390ac94622452649099e81aa8699e44d947222c5432508ed5519349132dca340813ce21e912c324532551025892f0795d9929b0a12c65f1325e64c2445b0d321251c4814d87b205224be86c927cbb33cb9518c924422d9263a6c2659267c4c64922c32e62233d4d265be95))))))))))
(br 83
(br 92
(br 90 (k 7 15 0x549a73156431184494851c66228d2594a7249539c0cd451a4b2123a549a614771495819aa0421481486366f82112f46e6b31645814a55a8d0514395609e491fd1a1263f936699531d1566d36c8e9b654a355a53c1366a8e8ad3488a388fa23d1b312873f33d232a53f11) (br 146 (k 7 14 0x27e91c44692c4444b78e8aa42ab4444918e8d29d26a428894acb722af40e2ad2163a9a812ab2ba8fa51216225e90290d540a23cab47d214612463a1c43c95a3e94461685815e87940da40aa790f55b7d13a58902a1) (br 42 (k 7 13 0x4ac67c8ea2509222eab708aad216628d13a0f3312759a3359e5554530cc6334cf55c44aaa224d51a3e93a13b11668a92050a6188d84ca4409b608328cf25491b354e485988511c4612067e07b464ad41b7c56c6d2f36e460e68346d9ebd) (br 66 (br 94 (k 4 7 0x33c2f912679c45bcb281184b1) (br 78 (k 3 4 0x710f64b99ea1) (k 6 15 0x1846dac43d9566785f1ec972accf15cee1dc9e41821ccf9fd0c930ecb20ab889be432225bb4c229be67c6d0910e588ecda6d869a1ccf1a7b154a343c8ee50a221426d36d62cd))) (k 7 13 0xbd1514863a8d17a395c48e9a49cd64812c4918be3db2ab88df3199f111a533d19888d21298893f445be2ad6e45175625395b91e20c91285bf95113094691d2c467b4a4a57133e32bec4589669511c419a4598aa248c74aa95522c441b4a3246321aac44c49137f2a8488a8d5688d5557b35)))))
(br 72
(k 6 11 0x12f36c84ac5131293482ae62369446913a5bc8e224547f0da8ca2a650b48f58932cd0439462232843994db4686536ccd4c88d26556bb)
(br 102
(br 88 (k 5 10 0x1514653510e0a2649166a1453526b19428794d64a6d16e8c8879ac8c4a56e324719aa3315146cf) (br 136 (k 7 15 0x21d4f0831511963ac6ac66d438a7ac6a28be510b43928a9aa325d55a533f09f93e512ad29a195210a1694f55a52519a855a52becd4a92e93d51633311714a49fa896e8cc8c13d194994646506cf0795464a1e4c92a52a99) (k 7 15 0x3287f214a92d4d21be92a8751288928f21ad45094c8c223251185a1264852d6631d0a3a3b430da38cd4113759aabaa2c66620419e4592a416a246d9a9474753ba19458ccc4a2309351c51942531b0b244c82a53546592510a254a2a9998aa329)))
(br 132 (k 7 15 0xba90636b249aa868caf49923a1545f1a47d0b59267976710b5b8932056418daa493371474e39107d648ba34a3b810cf2ea4c906c938d8438d44648ba4c99e3497a989843e9a66786944d6e2dc6d4d90eb1) (br 77 (br 93 (k 4 9 0x87a346f21cb72645b9319a8c4379326111b11) (br 105 (k 5 10 0x9a89336e5244cdb8ecc418a520e29f24ca230b2464d855125ea28d689c44458fe4ba26b1) (br 91 (k 4 7 0x1be4f9e458a5e8ea268b274bd) (br 90 (k 5 8 0x1614751107610e3d9e4a249843926511ec97a188e9a47d2555331) (br 88 (k 4 6 0x1163c94498a8a9744c6d) (k 6 15 0x1c4519b6512626103b1c454c833c87925cd232944930513c8f63f93f4bd0c21e6a4aaa44a9b719988c21851312f9aa2692cc6c225c9aa4b3144e22c9)))))) (k 6 10 0x34c8d2151905a4e9c450ca946662872628c9926114346535649a621c8d264ab5d96f112865e9438899f51054cc51164962a8943094a92c57a1624a4b15ed0c4c483648f6b722258b4cfb13))))))
(br 80
(br 92
(br 106
(k 6 10 0x36cd32dca30d395a6e2d5373f16e4f91e519be4d96a9711e3e84856b2b1f52624294b7d25418d316a92a4e264951355b3c9593723)
(br 88
(k 4 7 0x31a3aa732519e4ba3c23d8684a4a4badca3)
(br 142 (k 5 12 0x11b12b3a828d45494a55922c95091f489a5684a9e3ea3421c8142b348d88147946b5) (br 172 (k 5 10 0x4d489ad47d1259aa5437d0a4a89199edf61d6b13f6fe554f9a8fa8d) (br 70 (k 5 8 0x952369793750d136f89fb7e9f352869796e94c247d) (br 184 (k 3 5 0x48c7d246b533c81) (br 190 (k 3 5 0x6f94640ad4cd) (br 64 (k 5 8 0x8b250aa37ca32290b351f44ad3d94ad42e90a28e5295) (br 74 (k 3 4 0x24a3908529) (k 6 15 0x272450a410a32c34245d5816e52551662b4a929c872b52628ca143ea12c0a7e9184fb7c8f28d6b2927294a129096b95095b0e528499e1ec6d48ccf6c56b89))))))))))
(br 72 (k 5 9 0x4da57234558e8d11abb334639a644cdb37d6ed5) (br 102 (k 7 13 0x85c945a8ba8e88a21d3742c91c74b592a8a8aa64a1a9e84cd4d6b2a8a82ec959545652be8aba57250da67c25159aac42469b6da5636d3e0da5490e8344c4ca2a9b28d8e22695a4cc721ca367b24aea2a9aaaa2249ac56924a515b893f455232c68ea4f29b491548d4328729b083c8fe289129922cdfa883ed3c85a5291b7e32d5) (br 67 (k 6 12 0x4bb6c9f09726b1548d362ae25c9e8ad6d6f4184da5e2f42c9751889454df55b1c12e832ad8eb10c741a1631a36358f649b3cb5) (br 132 (k 4 6 0x64cdd130c9898f2519629b) (br 137 (k 5 9 0x3fadc9322ca30db28d9231d4724d6e589a65a9aa9b) (k 6 15 0x28c854ac7717612537cea46932c734cd5132b513ab76d83692ec72d44caec37d6e3e92e63b54f2518878febb2dd629b)))))))
(br 77
(br 92
(br 90 (br 144 (k 2 2 0x48d31) (k 7 15 0x28cdf3db335b25d2310e4a52b9ea5e1b4f26692a518ad9d52b2b46f9b69f3d8bb4494f27e462b4bb2752f11184928db28e3aac9251631155a3894642c766a59c9ca8669c74a9cd57d13e458889aaac9a9b691ced830a3b9156c1e844d55a10a739511b9aa73711353dadb7d0db568ad6f946428db38ca45d5396d95649d39abb0695c44ea1a66dab53926b1b4451b31)) (br 111 (k 7 12 0xd5494852548d60451c812de8687a2644c8716e4090e51b545bab495b4a5c6190e46d0f44d3d0d5288eb2b494878cd95a8f293d895a4b1151d135b15954d29a896e2532ba39379a885cd702494acb02b1cacaca8b372729ba4a95d3e233f0455e66a929351478cafb112ea48aca42ca4ea55d2b0a394519aba56755692b31) (br 97 (k 6 13 0xa20ac4519475352c422a3692af451823751244a2909ed3a752aa6d092a7251a363d4657a8516e36c5f23e22444bb2c6368d14695) (br 48 (k 4 5 0x9521458a3aad2f43caaa9096325) (k 8 15 0x27e22cac22ab2948e2d2842ab6631d43c288511d52215a511c4f2214952f5021d4cd254bd98da443cf24292a5edf49aa522990225351488512762290d5456c88c8d3faa81ed44914c6d22f4cd2b5111ab692883a90a98c74ad43cb13c8dc49d3b6a9468da4a4d52f4748da4b5b4494f44d5b4b96f4bd4f918b728cbb9f8ad13eb7252289625ecbc5897b1b496621aa4e9447148452c7b6a92a812e2d0922146a33512240a42bd246b126a2897b31068d528cb70ad98a469fcbc8e8a25897b250d82b66253e469fcbc6aa4a8da5e9f96e5f0ab6a96e56a7c8b09)))))
(br 137
(k 6 10 0x11e5eb4c671fcb728c6992f18f6f928b734eba1a636a6b2f5be1231d3506b28aae95b25bf3118e34d925e888d3d0f37eb6a38fe970bd949aa9a8710e34f576e2288c92dd624d5224d66315)
(br 155
(br 138 (k 5 10 0x21ca3b8c24cd0bb1b612a299aa7a4a9cac442d92469325e8d32a50b4665253c28ee294b7e6b31) (br 145 (k 5 10 0x17c6d96e9f1fc356ba5aa4a84a9e3fdbc519a73f2132f) (k 7 15 0x222cd4245aaba2acbd245399283298ea69d499153abb25be2ae5e9a69f1fd4f16f2f4fc64b7cbe27d2f23c6f1924cb7cbb0df6d8836697c4e53cb527f09574ab922df1a84cb3466adcb12d46fb24d32ec87312124d5112c488962b72d4a7aecd398855b344252b668f2b7262bb34e7e6d)))
(br 149
(k 6 11 0x2d4df0df27d9a9e8d653d635b1beb1a9ea2a7a1bf5b66a5e5f18e558de45898b4d112ed6a6fa54cf8991fd0fb38de3e89ce7d67a78cd255be8309fa46cd4be3a93a8a9d89fced1194a7325)
(br 161
(k 7 13 0xbb34c49d3b9296a2b6715449184a9e4950f53f0a53eee24aa7a8aa8a234db49ec84a4e5ba6a48aa257493c954f88892a9f11544a2588ab2dcbb34cdb3f0a8c75454ee4aa78c92de124456a324b56fa5c8494f2650919a9a992df418b525c9ac24df4a975215452544f91e87ad5090ea6395764b7eb632aaead4df42692222c734cbd2de9788655d4d6fb245eaed0f4e64b31)
(br 179
(k 6 11 0x98c8c92ced1b16e519a73f63c9dd7c8f43c98a8a84b7c455494466244646979114552fda9314a8a8e350f4e64b4f)
(br 185
(k 6 14 0xbb26293a5ee3a545dade85d2435a468aade859115dc9443d47988b88bf2351d3943d3fa788da7f31a290f51ca7a1ebb2969e9b6b71b6d38e90f31c9296ab734ca34f64e31cd3849bf5b)
(br 197
(k 6 12 0x42ca337c98a5e919318a92e9529ab0946ab9be97d2445497649765463a44515aaa1f2511b48c7f456dec791b28cb79f91baf8c736d8d5c59328e9e879bf5b)
(br 203
(k 5 9 0x131454bba468ad248790f91ad24ba2b2508fb793b51d1b426be34c8f17e9e49539879bf5b)
(br 209
(k 7 15 0x37c4fc9fae9164a9314456a8490f929be4724e9f8feafa1e6f97c4f8de8784a8e2a8a229f1bc5f3d86da972343d3f4eeae33463956b7b6f262ecc7518c931dbe51e5f4f08ec3d2746eb64ed1b4be4a8f)
(br 215
(k 6 11 0x111126b7af69d90f4bd3b5ed7685d24939a6bd8c72dc9db6d3221f5d4593d5d49da3b4d1b7394469e0e2b734c8713e2fb6ca3131a6a5288a556a1629eb4e1243dbf5b)
(br 221 (br 71 (k 4 8 0xb52dccdadb2331444b1) (br 167 (br 146 (k 4 9 0x9cac456d0f9aa1693cc49ca1f6155511) (br 74 (k 3 6 0x2c53137d2f6d511) (br 65 (k 3 6 0x36ca34f4cd444df) (k 5 15 0x97d846fa5f31444338f651b3aabac232b8e49d1d6a9be97a222c511daaaa71)))) (k 4 7 0x10f37c2dcd39fade474cd879be77))) (br 173 (k 7 15 0x15f4fd0f37c4fd9f5dd473793e879be7704bb4eae668ce639575da7e8783b92edb2ecc7c98bb31d466fd3c6d9254258e668a78fec7ab892b1cbb8d84767e266becd4f4db5b9096f97c639625e96a698b55b92743e4a8f) (k 6 12 0x545111319caae4c69a6f94d48d31979274bec3491a92c511649769c9518ea1e54511aa98d4e50f4770a5476b25))))))))))))))
(br 74
(br 92 (br 137 (k 5 8 0x58d6c2acb588aa258b3c4696b3126248902469ab69) (k 7 15 0x2aa4874ab4c948891a56ad488a36c30d555b7c51a364c5211f4a8a4355694aca437d5a64a4d44d53e63caca36f9354a612832222f4695648d4a5111865acacb1988da444612c55b4b861d45811b4610c331b48aaad3250cf83c2355b7cb5256c367a3c6f9a66186fc450b2f85f1a81e48d2d51e5f53c6fc64569766b16277988d537ca39186196a41c44d52f51337)) (k 6 11 0xc2a89622c4b547c2458864a5331184b184cdca896236c7b22cab43c4d2b22a448e2a886393ec94a4999884c86a36cc495a6e4f9473f1674cb3d2388b3450d6f5e9aa889625d99a91))
(br 71
(br 92 (k 8 15 0x618c2ab28cad1be61d448498635535b8a4448a1781088a8c7b6d9a65c5915458e5b83d92288a7586152c727cb730cbe2dcc32d49f2a4da58d6c1e4a344dbe309864286f8f6c3ad8b15a64a1be84aadaa5aa5c5e9092b4ea0ea710756fab4c39a86945543cf2b487aad928891b50a4d492c75112f4b16689f2b4c31f51a0771b5565492e4f9868d13512d1124d5651986755acc442c95a169d25cad6f8c22764a37e120868d8f24ead44f9027d4252611156902b5425a609ccacbe25a76938130ac5b49c97a787934c9789ad4b125e92a2709079b193da7b7d562a290a229d1acb10ea46aad86cf) (k 7 14 0x31c42a4a5b96a34e2693cc4699b65199f112c4106bd265354a46198aa22ac43156cf58c246395649946678db2896a888a324cab58a1c44c3190e3d93285b6ca3638df44c8b5586d916bd2ada612e8a9b6c72ad6228695ced272129b93b135ba444565219e8aca53222522a8823335b8b421e5192d6527524e999883a9333116a92b3e2229f1910655b3d62cd))
(br 137
(br 92 (k 7 15 0x8ea6b71544146893f8c328cc76f854962b731e1e36d6c37d0aa29555f64a5a8b5b4a5c28cad8488d619694e64a25ca334d6a21261a4a5a9ff5e425252d73e28cab2dc83c789728c9e28ede494c32d61e2dcdb30cb56fcc422258ab48d2d52e424b511d3a5485aa121fceead274a9498a92c46b275861868d16a9720d56cf) (br 103 (k 5 13 0x2147f18ca9668fa4391b4449d4256a9310e9707d334d624ec741a8c3eb4c0ee992149d28d9aab) (k 7 15 0x16a3f8de87adca30849c46a97a4ea45115b8871fcd36394655a2424c9936c6f9068b668d24897a1fd8e519092c4b70fe87ad4bd558b72ada7310b132686498c728cd3444fa0d64c956c718e55af5221be51a5e3fb1cab324932d50e971165590937c55d3cb59ab122dca3bd8bd1224a4dfb0962b728ebe549a715)))
(br 149 (br 92 (br 65 (k 6 15 0x2449727c9d53c2aaa29aa4c5239ab34594f5214f8a7a7c85679554f521514756392e62d6edf13a3c962908b3d46d325) (k 7 14 0x85354b753c3eaaad2866d46d32524a61093559524e8ab4f92e24cad2a4975d9a6b50b7468d6c314b4dd3f2629fd3c7311ac35596edf0ad2147d2f4df2d4c34b9252d4c3498b70d6c32d51a2d4df30d3a3b1224b9524f98e9296e6989f25cd35a9be6194c5d9514864a27c9d25c568f6ab34d6a6184baaca9274c72ddbe5f)) (br 102 (k 7 15 0x8b2d4df1274c9166f99fa7a0c4c9166f8c72a69fa311b419bf5b26a918cf48e229da532525291a2a44cdc26485559165d8cf2dd263b06aa0d37aeb2a2ed16a78cf24f514ed299296a156832ddbe4703b9fd8f13d0f4bd6e4f83ba4c9f679be11b4f976836394c4950b2acb7419252d49f16aab498b52657627e98aac8337cc927d165f1114d5155599e63976499166b) (k 5 7 0x1766b56cb120c359221ad2597a7a41c7492a7b27))) (br 65 (br 92 (k 7 13 0x851d4d5097908949d545988a336d594f66adf02f6366dac639a7cab28dbf371234c53f8d8ab2449d28dbe1bf5b1be9726ab79bf312529acfe870905d1b4752149d3b9555a51212325d0f3cac4db5697d5a555b397d5a55515a9ccdc88a2573adc944252526adf4448d98925156df6791142e7eb489cc950915f2f53e55b7e6f4f) (k 8 15 0x27b1d042e453d93a3b5d0cd25826662cd2f9352c50e9d8cd2c4a348888a9a8eaa26de464f2505feaf7717cabd8d9a43898b6ca333522df1beb793e9f8cd3893d308975892309099489116695d458325114d59b3149d3b92816e7d8a8da4ed5f4fece4890eb11565d96ecd28d3d848649322ac9fb1a8acd0ab26529669229ec25bf370911f4998ea6a849394455136e4a938a8a22cd42491bf8889aa6f885b6d5dab9258ab34494cd58a7b090df66a466f4f)) (k 7 12 0x1431255d89937d6e91048932519884f194913694f4962a24512cd1924c8cd38aa2308cd21c639a66d58923092b29aa161d4852d4692345490cb198861976911569f274da2349aa8e97a7ed51bf114486a93a91186231639934e46b9))))))))))
  · exact (br 98
(br 136
(br 88
(k 6 12 0xf45499453a9f192d4af83d3ad6c9287f27ab794fa8df45d595325ac6d3a987496532314e0ad509af25265063988f29d8630ca76985aa5254a332b29d16cf08b678eaa5)
(br 92
(br 103 (k 5 11 0x29e50a329327ca290a36a42a714e47a26df25b251024790a4cad44ad6a9294eab24ad3) (br 145 (k 5 10 0x13d13e4b451464a14cd3c4cdac23d264f9324b652b51325aa5b2517123295a6529419a6df) (br 152 (k 5 10 0x5aa4c812dc2d4ea40dc41456aab0855aca496c94df05517451248624b57d595495152299) (k 6 15 0x9b13e579a66db7d6b53cb8a52a725b251ae27d7653a64b592dbc8aba792d928a7a6f451a7576f84da9275254a124481214ab37c712656b3f12950afa5aa32252df494b52ee7e1ed255b9566d))))
(br 84
(br 97 (k 5 10 0x7f4d8be898915397e9917e2b49553b3c5393f5453595935a39372755b290ee4d97eab) (br 111 (k 6 11 0x8e9134f89fa36a731d327b0ea25f6351d2b9f9b44ae52c192b4c97f23126459b12d49127c9994cc427d4e95a26cf038d7d4796b224c99ea5) (br 90 (k 5 10 0x22c27d4e639ec1d52149916cf17e812ac4d8cf26d2655a64559c461d028f) (k 7 15 0x12b679576b47829184e256a2c1ae9327d9e6397e2fd135586325a1515629156b394435eeb1926eb193f7da791335cbf092bea334fdf8b1aa233d1769243915f7622fcd70922432d0a967be97d4f5758cd3f462b74929f195f591ca8bf33c7b31c95aaf0e991193db060e2930f68b23d9e1d4d72448326d329488f11656b3c3da670ea7))))
(br 72
(k 8 14 0x2d228937516325aa5a990d2751255bd7cbc9165aa4a6fca44655a4f9255b942145ada65494a56a27ec331c9f1163aadc4f91669aec56976a1b49ec2d2d2aa32957c759f9b44b4a218cd226f714fd458ca924dd49514a8916b2da4b514ba8df52d4c8994645a97f493a9255b54b5252151d2d94c8c0eb718c9650ea8e925516b647616b297c2d35b51f5a8e89f8ad33da496d66ca511864f9767b4c84975ab68d2da6ca5116a75143b2a4a9994cc42d2df0b2bcdc4492b519288ea17e24cb5a512635883399025d98e24944498f66188f30d1663c6532a5)
(br 64
(k 7 14 0xbf2cb3c512ac44cbf4ac49679566913f37cc32d492ab6d230ea290ca4516b294a4217cad4accf2941ccb6a2a423f82aadca524ace51b48adbe860ed25b0adb4e7c2ec9ee2a563d9fd210f7459688b1cc8561c67c845d8e64909e6f9fd42262510b49d449475c51855798a7e5f1aecf176569ed6a99)
(br 56
(br 76 (k 6 15 0x30cab3f9dc6136cc72b48b274b50bb2d46e35ca7b78192ec9d2d4a22952390e6c4b4a1332b5b78d6664b5288cf48e4224277aca93cf0eea794553d1d569694b4b595ed422c5f1466291a7e63) (k 4 6 0x67abe31956690d25295749))
(br 52 (k 7 15 0xa511b4f8b28e9067b14e5a98649106c7a165319ec1abe949746710627a8c98f2b6785a28f6954652df1694a64a6196aad14e5a8458f67f124b59f839a9c9d24ca131c8b2fcc32b4b5918b3a32ab284c32b43a95a4f9aeb5124a76787f12449b1d4a99) (br 48 (br 76 (k 8 15 0xfea713ebb1865dad55f1066190a30cbf2488b1ecfe42d6b3f14e378d62ecc7418e6154673f93d42c639752aa8a339695653d52d45969177117653e0cf64653d42c55ccea2a5a45dc497a4e8ca17832fcc40fea72b6322fd425a9a796850a9cad27e8dad45acb4f62fcc326c9f31cb5254b28ba851cc969fca32305a8e79b59d195598645b3c4597656863e15955253d516322b4bb1647b22e5a0ce3b9ae7f1cca2a5) (k 4 7 0x2be22d9e6195652c6459)) (br 76 (br 58 (br 24 (k 4 6 0x28a90a532d11e4599eb505b91a622499f19) (k 7 15 0x827b33ca505a976569ee5a458ce1af2d19c9f2f94a4b4b5585194743dd143da472920da425a14da57d0beb59883d4b4b59f8b59187b21845da483678cf2494b9907a8ca5a17e52b7e8a638b75116b21)) (k 8 14 0x1194a4824c529494a369052906d32d14a3d86319c6b1bc3fa0ca3990a3510e64596a31484b4965296431d09586a8b918219fc9d19c731dca230c8b67818a2c7731d4a09e009fcc74842da4255124f65916e509ae1fc6b5d8ce484288c624da490a849fa63191ae45ad63a14e559422aa0cbb19c2a25a4911dada536927e67d4431be8290e4490bb9690431031cc8bb24a42a88ab2ecb729c539266196e5d926d251b2a145d98636d4e5687f13a7731c8b678a12eeb622c28a327f12661976499f969145428e618d193f944a107f35d4e5d92431988a112424c654a5d)) (k 6 10 0x679641255167c655f0b2ab256568bf6f9161654e90ca437c61ca4b2908325a4191c8c319cdf4849229c4997edf30e3251056b3cb228a32a5))))))))))
(br 140
(br 141 (br 154 (k 4 8 0x33d3753ac579294c3262df) (k 6 15 0x4ed4e8530c489766b9512c4a10b15853f5155191a2a914868ea98df4fd5f6b4cf6545d8597f30d674dd439da6448491285314cb3aa5)) (br 111 (k 7 15 0x912c29092395016e554248a6329142989220a148491539864c5235ba66b25c9142b542428625c923645614c43c8ce9113150923294cdf442e6261e4221f31949742a57d2e662489d44fea214e999893148c7b225224c4915cc74988b9488db30d4335) (k 6 13 0x589224a552a70998ed744c852539350a5634f1315642c55d5aeb2bed5d29475321534f6aeb1484a1a454e23b5d6556b5cadcc3)))
(br 144 (k 7 15 0x1425ac6c85102b096adf244b725ea191d5ab229685d24692a2a4525ea1a4b9528e8dc7542991691175a2d5698e8b4a672a0cf4ca84508f4bab9061e5e8ed65324b5737115212f66d325bda5918ed944c952132a95a969288ca7509930cdf4bd4396ad232a3a22a20cbb8da644ad32df25f25125acdc542a52869297246d4349450a14652dd2dac89894a92cb6cab10cf455be284b933c9dadb1597a8729) (br 92 (br 148 (k 6 12 0x12299050a3cb5408a23496227f692d5332508f265692d64b431695452d4ca8616d0b29c9992adc4c4cd931a3cdc47662204db4313ea3a1f5b4fd36d48a1494cf21450a64d395a7adf) (br 88 (k 3 6 0x9912d5f532b753d25) (k 6 15 0x37c5d5254b75a284ba2d5692de3ad091dc492fbe92d476e223a6710c55054290a3916957d4b6ca992d23f96a5a57d2152d2d522264b537e3a811325a9d44951b2dcdf4091b10a67b7ceb35))) (br 88 (k 7 15 0x30cb525e9aafab8de48da8799236a1a4a25b715bd6415a87d9547979595964a2b6365c4b89d45aced6f49142a395a51d2333c8a978ea2e92f50efa4b491a8e97944978f2cf226ca991564caa43c916c3912a8a7e54d874fd5191a2a35d0f1143cb02d899e8aaa214e4423dae87e945690b95a1ea126a429328aabab5929b92d57d694912a45be049bc5495b3d3f978b515a67a7e95c968729) (k 7 15 0x44d866794ead1694566248a6e4ea649ba6aa4a7e67887a8e754742d54940882ccab440dd4144b5baa66621449910495ace5fa06c211dd896c7f5ecc7a88ad2652219e98ab40d12415a81ca97542df16a4c8489022ecc4205368ea573f2629933dbf43))))))
(br 102
(br 107
(br 136
(br 103 (k 7 14 0x236951847b1c47d29c51ad44d526ad106a88ad1f64e20e162944194f458ca64859068109929d26214752329924d76b913549eb6464998da16958995dac44396d4c53f48d5b49d478d8a319c9f2647723c47afcaf4592b22d26a9) (br 88 (k 7 14 0x29d4f26438ad5251224991e29e36d1565215252d53227d0e5450b26f3d21f4e2d52594c8c4985a4787e51d3d42d194c9834390bd38754d5252d6533111e46d234fd0e23ca711e87c18a4993252d6bea5) (k 8 15 0x2445ba32a8e0cc1aa495ae4488c65cdc48ca6414775596ba9a8bf2bc992e64a232ad2545b96a912e4992a54f290b51e48516e98aa4a50a58ca654f3d15a4aa522d532408b729d722dd224f4a3a7aa7a8b7126ea7e9c2fca7a7e0c874a66251c5794e5b9227bb48b9aa73751d2728f7f2e24966e94a4eaf13e26c863389e1ed5f4f13649afe4619275204a916aa797e578bf2bc9b5b94e991528752c2ca48ea14a3ad46324d4b5496522949204f4669e2555e18c435fc8c578fe389362bd6e5d5454a6333106d8cb362497e26d2aa52b6dca520f33d4a6321fc910a23c85a6d4a6a33f4c8591e5290af2fe4666d4a154711fc9b2de624a5519fa6502091465333129e57c8c539464a92654420d0b194ccfd72bb)))
(br 146 (k 8 15 0x85d654115985a4eb299ea8a653522a67aa3490b551852e1e79695412d4864c4ad264a21e5a5146652d4da67ca48594e16a8167aa2545325e8cf1b5620b74093f33cd24c962ad0794996a69cac5ba16bf94ae4a09325cc84a797e2bead2dc5ba8e82b4a426256d98898cec5fadd1b4aeb216e69d064634d3512b9189d2c62a20cbeb726a274a75b9ec1feda15b15af8a5c8d3f2c5319aa8c9994852a62990b198adc52a62ad2628a91d4c55b29132989625ba2b2185856ced0f4ac4fd0f51a373527698a428ec9d0b67b245d858cd59e8e9351925c9633f0b156b525fcdd13949295662b09) (br 141 (br 132 (k 6 11 0x27a90a62a727e989352d646b10bf5a8bf51aec4dd3fa0aca64ab25c4c9a382b56240993719a9572d57b151324748e96264cd45893264c649fa7a2b4c99aa3347119589328e99327518a33d976cf) (br 144 (k 5 9 0x85947a0b0e5a869aae85dfd4f2328e5da16b793f7717955d1d5767a85cc48c8a354a16cf) (br 100 (k 6 9 0x8c8de5296ab15045396a98821f2aad1c44f97ea3a0c544dd279888aa636f1455766eb7abcbfa0c2c2aeaccd53f4c52746546cf) (k 7 15 0x3cd645aa2549574b7a5aac8cfa4d04a0a1699149308428e37f4fcaf1128f28ccf5388f2bd3f33cfaae8caa9575554989228514aa2d04bd28a42ac5331916a4c94114733e6a7514ebd294998caa45e9629a99e1628e97aa757485a64b533e62b9)))) (br 93 (k 4 6 0x27a94cfd6f43c4c96ab1) (br 133 (k 5 8 0x1292c4b954519484bcb2aae96b7f129546b652a2b6f) (k 7 15 0x4fd134aca8a4644a7e29cb552ac416331a3d6c98a7eb4ab73d2dac4932584992e509b28c92e74a1192e6f33157509546ea5452356eaa282aed9555131538fb75464ca4266a0a33120521244995a88496a32dd5a565453a82849336516b3558ca464a6290a322d2c9506f228d954f6d60d53d2a29fd056b5896a2533751d3f48e1315))))))
(br 95
(br 138
(br 140 (k 6 14 0x4253f48d2b2f284986af89eaf3575156d163a0a169ad7ca0d466e264516f2c92f523426ce95c6c4d6377512b50637610bdac9375265246e82324915866adf) (br 144 (k 5 8 0x1252be26e4ab69be2641fe76a0c956e1672de7695c9616c91894c5325b9464bec2a9) (br 132 (k 6 12 0x1535513192a3626dbeb69529a9414c56ec915213a49a05415bae2648814a45d9a8b752ab428264a6b375fe36b0a4aa7a7c4da6abb) (k 8 15 0x2ad2b142a0cbc276b6d4d4b5156e55d4f549532972553cdf858b8ab66a14b56a6a5b95f1fcb74ccbcbda6a85b7c57d0b2dc921634489389c0c6c12d51ded1b37d364c46fd3e165bc9682296a7cbd3526eb395a5ba5ec4ac66faaf41b489de244ed6f6d4950b37d4f4d4979bec8a3692d06b250456b3adf1bf752be6f95a505315493b565315badb2f276aca625c531b68df859414c56f259485b9331b09b5ee5291a6a8db7c28cdf4d9135bc9692c9))))
(br 103
(k 8 15 0x12928426632a30bb13253c2d2951b242ad46a90b529c995c91d2ee122a64249d2950c51a5639aa535256ad64cbc6488ec252b2e4c92b552212c9939434d5414ae3249e171b17a26541474bd485724ed3542e52143358492750c45c2c93a869a8c694811597b3a9f3b48d274d616a32171b13b42d1b51926ad64c942b6528ca925286b30c9522c2f9671f69f0b12b55d3e45c9c28d2ac2a8a52c65320a3859272aa32164fe993484f9565d9264a916993c8bb27cad1410e447859272a8fe994081e55a429f4530fe85a329929c93a52858e6b55c81fd4647c744c94e5a8c661cacad54841a547724c8b2a450e4e20e9e898e6a310651ab59311)
(br 148
(br 145
(k 6 10 0x8b52d2b131a8a96546ae9f820a57574fd9226c4d6ae9fced4b2ee13250ea5d50a2db2b0d52a5a8852d5862a33752d494fe4b11256ab8851872b5ee6edf)
(br 152
(br 68
(k 6 11 0x492125ea14b4a820e56d64a3250552429d4624a997b6a50509a1b4a9517a84ad4a1a1261af3350b5409325e8b4d0d352d2b742d9250a1325)
(br 54
(k 5 8 0x29c5aa12a0d0c4d5564d696959535749ad2d2b85b7c6492625485d296a325772f04caed7325)
(br 33
(k 5 9 0x9fb7c654d4b5287250df8595695a4c4d6965a93595a9c92a5ebb)
(br 26 (k 5 9 0x4243ab2453a12a91945ca145b9466f8dfbc98684cd48ea125b5351262badd0b649772517ab5) (br 19 (k 6 15 0x4d9fc9131c54a825117250922851be42ed46385425216da9144ca22408b248973a5091b290a65222b513f88a4f3511da589bcda768597725) (br 12 (k 5 10 0x14695194852d54f752969d95185c95352ea9aa4abb) (br 47 (k 6 9 0x37cb714284aac8b30c92a56a1a5e465be5ba4cb29169b8df50e7e93c2c575352d5438890b928992b65ebb) (br 93 (k 3 3 0x2bb1124f2f) (br 133 (k 4 5 0x2d55d50c4296a9ab7d25) (br 63 (k 3 4 0x9b52d2b212a7) (k 6 15 0x85124a32d44d85d195562de9695a4c8c952072568e935195921b0942ad2b498bc4284a328e44c85e6127e5716a6b172489525aa6a75)))))))))))
(br 187 (k 6 9 0x4fd6f212a0d0c2667e4293f5b8b784c94a1a16244b555e7edf286ac9bf11286504b52833f6f93f4264a6d) (k 8 15 0xb290b2f2db25444b737cb2a6a92a445be7c538d655a5644577572224c9be5b952b524e859428c87d216a9265194256e1532f256df4971e214b5256b224ecaadaba9d456a55922a248ac250993259a85a9325c95281244a124a9ad446965e4ee4b419f895a16b763ca0a4ac94d4494df2650248942a0aa33fd794150c5acfd3527e5ab7c8ea2697a7e508bb4ee1325d0a249f9095068609d462ea752d450922a0cfdbe284c9189a0cfe5e4fd9d6257527f2fd089126b3f1519fc264a6d))))
(br 133
(br 136
(br 82
(k 6 13 0x19b3b8754752a56a64958c263c6441922569a47927c25a4d164ad4c8d2810ad559764da842753218e7f26ceac90754196e5587547546a9)
(br 145 (k 7 15 0x4f49d1d4a296a3a895d3c4b49ca21d4c7951535dc95aa69b2bd274ce9c4f52ba7a4e4966f711365190228d6f83176419374fcce8d9be872eaca8b6d3d37a296a53d37928645c8a1326e21d4c6c189c164955a45d1d5194c8bb5c89894592548d43a893a9ea2a4a9937c4dadf2a37cc65acdf438a5a7b4f49d37b888b26ea7aef065f) (br 152 (br 33 (k 4 7 0x928ca428e42f94f9b906b69d46129f3d) (br 26 (k 4 7 0x244c7152488a27515225184145333d) (br 19 (k 4 6 0x172649437118c50952ab) (br 12 (k 4 4 0x4c984c69452f9d49fa9f3d) (br 158 (k 3 6 0x5f2ba5a946a2cfd4f) (k 6 15 0xb4823a9516532549436928b422171a4898e39192548ab12371136318d655e0cbe7514112a5a8ba514c8998c8f25095261)))))) (k 4 6 0x1698ea4e7f12a42a6a9126f45))))
(k 8 14 0x23a9a96aa0c6c8eab48dadc4c95aa097a8ec94b893253d3f5588ed3d2b4d946df14f4ded236a3653d679192b46e7e2832d4ac5ad41574ea31c72245131b5841325bda4792451252d2753cad1cc9451535496e228d7a2f67edf98b2492a4e28a99215611beb5ac34f1932549e6209964c951b24aa323a852dca9528b0aa2df2dd2791c8464931224a551a8217b6757c6497a9aa833f48e3659cb5ade9babaa0d0d6e135a2922369133f26a958b1cd545a7cc4555455d535a794fb194f2eabda0d7f95c8dbf19))
(k 7 13 0x27d2b88a43230491fca32952b8893584cfc9da822b51d124a2a64a998a1248e420ea429533111998a644ca57238884cc2484c85115284cc749f50a9c46d7290a12283099793528650cc44ca948cc8e2224a8da6b0950492c849189ba7f1ba0a3b191564dd4f2d72b09c928d48d90e463368ca649152c46a2bb)))))
(br 83
(br 92
(br 103
(k 7 12 0x13caf0eaa28ad6266a42b7c42a6431a172509d21473ab86342e8a90c444d6569dcbc16aad23cc6464ad4f90a4a43895b1123d529309938911214451d4b19a8998591b444738caac225be24c9d5690a478852b4b237ca1adf1146cee1d552d3)
(br 145
(br 151 (k 4 6 0x16d4ad4f2a443d36b72233d) (br 141 (k 4 9 0x2a55e4f4bbb793e6fcdd574fc2d55e2fa7f67) (br 111 (k 5 12 0x15eb1d1d6f43c9a9312b3891acad0fa56a8e162f552698dba3d3c3d9b7371525b935215072b) (k 7 15 0x8ca572951c3742c5f26d77131ab885aaf4f4fd9762d7f27a58cde8a60d710da288f2be949a09d6ca2eb57484aa0b669906509b4594285793f0b34d6b1104f9b6ad6a49fa1e9b2ba56cae523249f2657653ca7abe1725))))
(br 152
(br 146 (k 5 9 0x2649b945a7c2d5105196ac924484b0ea8a7d1d43f2f29) (br 90 (k 6 11 0x5692294cd51d11b9ea8e859472a50b888c1c468227ab4cd4a951c88a370b6d63a14511216527506d2253b8593b60e8e2b652c9) (br 66 (k 5 9 0xda499d43aca436c44244a136a642b883284dab10a151532591213d8bebd) (br 162 (k 5 11 0x1e52d3aaca9ec4442d473ab24a1a5e88886b1282bd2e25597b3513753d2b85ade44535a3aa235) (br 178 (k 6 13 0x444888a0d5c910549455b69574f2122589e6a24465a1b4b144521579438492d8d9d41d71a3253551875506ae2dd2fb4a4255) (br 194 (k 5 9 0x4451d46437eea568752f67a5c54788977352d25a66b0b26b51) (k 7 15 0xbd2645b68e85b243ca325a44dc650928963290f228a371d0b152d7d3ca5b1116e479be2dcdf4bd1b2e88d944e24bcdf21e97a372b53c6a0d41a89250b7c47a7b2f46c2a11952479308dc9e4a275051c8a828cac494a16c9568ad53d750c98d95e3c9d623350ea1d622251113c8752c4c94a4b887994c466a450519492d8897a151288c275193292f4b895728d8d2a653119a9549491b588ab5c623a5)))))))
(br 159
(br 68
(k 4 8 0x4dd0b8da5e92d04b12525563351)
(br 61
(k 6 12 0x17b194952923692a5f41096a7aa3977953a895c2c8eac695cf551438791fc852d55624b514c8a3abb6394c444948a4296aa1)
(br 40 (k 5 9 0xa08fe489b456a22a19114b69f35213551374bd2d889921ad141566d88a5284ad525) (br 33 (k 5 10 0x1b50e2155694c4488a64b70852653b369474f73e26a45215225ac6c3257694c94a296adf) (br 26 (k 5 9 0x91216a3eeca890b9b8a6244b1bfa87a9222a3aa284e14a892588cac446174f) (br 19 (k 5 11 0x932ac852644513c649649f1565b8913a9252156234992554290f4a1325326d2a4bd) (br 12 (k 5 12 0x2a29ea524f9624cc4488dac4c962add1cbd0beb712250962c9) (br 5 (k 5 10 0x1764997caf58cbd4ec46e32494b588cac3b8991d4da5497b3722251a4b4f) (br 54 (k 5 10 0x551d4b14d4438ea4f96e12275559331110a2aa6a9296b290eb0925269976c9) (k 6 15 0x4a493214b72644896aab10a1d10a31222308ec488fa4390a4526a4ca124293c64a125927c1c4ea34aa4bd))))))))))
(br 173 (br 54 (k 5 15 0x2524c89b28c8753c991fca3114245791f510c4649844c9c44c992a11923a9224956289) (k 7 15 0x504214e31942492abb296043125218d449110a8da4ab123284929a889f23d0f37cb717694c94abc6e822d54225696aa29e976389d44b4eb712165da1c42a4a9916a51ca6227b0f616e56a36a396fbf9ed3e278b52ba8da8e7b6f885a4adf13e9e4961e510a238b02a892222292a36af53cdf43cf65f)) (k 4 6 0x494849c4146528cd444296a92c8491))))))
(br 132
(k 7 14 0x98cd45d22a67a6255d1294d04679131d2948ab4a2331528355154498de954948ca951d30a648a8ada6f1b4a5434bd6130b243a8d21d44e9a5523c877528ab275326357909328ca9168cb15649c49baee4da26292d313689adc8a99e9eade89cd65e2ea4eccf2ad139a9b436a2c8525e4799e42deca38d8793252d929252968da253f28ea8a9686b1)
(br 100
(br 78
(k 5 10 0x8a87b33c8922d46a28921f4992261e610b6518ff11)
(br 36
(br 148 (k 5 12 0x1d47d06fa2a5a64aaea1e792a43c9b669b72aead41b4aa4992aa39894497a4ab1) (br 140 (k 4 6 0x1fc3694a750da549443299e5298446e8315) (br 176 (k 4 5 0xc2cf17c33cea10cc4b1) (k 7 15 0x8a8fea38fa2f99e52de48aa8e3a8a51b515679c48a8442119e518c40e616276678e68e29471106cf3a8aba5a792aea90eab51fc8da5aa31463f95211084679c62b3113e1fd3643926b112b678422658333e6369))))
(br 29 (k 7 13 0x4d49aa16a189960e8e1ec8328c9967d048da86b0a2b192c697a4a8eca43185e42d4733ca398898b3d0bc0931b88cfa493150e323113b3069dd1c4ae6a2d4a3a1ca451b3c5a8db0b98854cc632512e2c19324fd4f2be164650b34ca36793f48c92cc653110f2308fe45946b1) (br 15 (k 6 10 0x8ca86859628a9d448d15309632933c870892c4ea2a4791fc894c90e21d95144998a8a950c1e66251444b19489527c891e59e2d) (br 8 (k 6 11 0x328a254915b4cc561184388c233d1516d042ba7943cb528ca919663290ea4399e948a5144cf4a45b1107f43cf251862b1) (br 1 (k 6 10 0xa533c890932a6828ca624c4a31505acc50f28ca288ca444ac48599e3096250454d25198a845984512c65265) (k 7 15 0x4ec28c2c188a275119294ea2898430b3c2e23c8c6628c83c9c682548c22e33128c544551130a624c51128ca43c8fe51ac4294c2216a54c4ea2630b449620c2989d441de4892c59e26a7108519184b108733c992c5264650b12d04698cf2652612a6258e1497aa416a51b037198962aa9462a33c896742eaceaba7926aa943cbaabab528e62b8944b1a63112c6522d)))))))
(br 136 (k 7 15 0x10b27c6d2dc1d45d1452661a17830da3f93e578388a27b11e6d16b239e85952b28a3a16cf45d23e6287057cad1b4998646d0b1f48723d46cf12a5196a61ca48c9520ea9284f529e4a92bc9da284f18cdb0b6bb19ea9276ae0a29b1c4b72a50b28b1923cda25436a32612944e9c4fe9914742d29919291948f3684a4a22d2ac8f9893252a44465291e4650ca8cb0aab3688528d9e4642cb1a8733d4ab1) (k 8 14 0x11b55d0f4b52519f491434bd470f52da4965616fa9a96424b324889143cf21e975288835265a8922a1e52d3aa644f67689867b4cb797a6a33d3fa18d322c9a9e54144e4b291376f91526f45554a8cae36a18551d63a061c6aa2d2d0531246fa09155e37151151db894328b1b5294145531246524f433d319a92d4d54aa2d0c9ab2abbac65068b1b58c64a2a2a4ac9da8f432de3a1224cd5498dd6fa1d4655433ad04184ea38a766913b3acc4919a94750cdf0ea4bd2a48c515aaaa8ad046f986a0d441412aaa23c91632944ea455333124652a9)))))
(br 80
(br 86
(br 137
(k 6 14 0x448ba4c94b090a89a53d1e4992a52967a6f111290e59e9894a252a3954a544b24114c9678a2328c9a290a4485152ac45162254992849129d1311bf358495225f3564931546e2494df4d65315)
(br 149
(k 6 10 0x2a285a7a5493a574834965311252b111185a622772594a2ac91be454be37d1b445065053557c4cb7d11ada6f19)
(br 77
(br 161 (k 5 12 0xc90c6ae28e92325554b549ca44254abb145368ca52ac49d) (br 167 (k 3 5 0x15142458c448acbcdf) (br 179 (k 5 7 0x109217115d5572e2afc6cdf24a6fa36888dfa98b14453b37) (k 8 15 0x425193244c9865ac444576ac2c944eb7c8ca7a888d6859195d925588b14453b3711b37cee19b94aab2546d2f37e6e2c49d47eec8c95264a12504b5576229791943d1b4bd0b275bfaf35e46cbe4784a64a97a226fa0c58a229d9be8cafa1e93a1257e228d9be2c50b2ec5259258a1288a766f97162252931fcbb26aa28cab136a4625f2942cbb2f8c95c5358a9094451b37d2f52e2c46cdf858329b515144a55890b2c5154e8992957773))))
(br 71 (k 5 9 0xa58c95284b3c50d9e4494ab11276792544927b492598ca5152528c93252a225893b37) (br 167 (k 5 8 0x2233d24f8d14b475450b4942c49d5a622979bf37) (br 155 (br 53 (k 5 9 0x4255d49cb519284c9492d5c849931b141a2a4e5a98711106df) (br 47 (k 4 9 0x125499063f93b292531524b0b23228932bb) (br 41 (k 5 8 0x10c34d62831fc9309341c54948a24caec93a770b) (k 7 15 0x4244bd92888a4978fe6f9c44a52f49e868da224caba49d0b34c84a62719289d2bdbe8313e9789d6f89f2bcdf4185c9792951d0ba195f1fc9fad9be222948df412532510e55c24df418bc378773f8d39795e1b729294992adbe3b0bb37c9e2247b348df4e894c944ca2255454558f68537d0647)))) (k 5 11 0x37c4e9628490994aa285c942a4c94253f2ad543264a6fa6b4510958a3a8521264962a5)))))))
(k 8 14 0x2653f1eca32222be4a8d8a7a8f314fe86223412a32553e6e445575ac6fd0d25958a349c2c26e57c467a8ca9e252a8c452f0af9fc6e56214a33b85798e408e2418fe9924c9f4daec888d208a4a9ec114953da8d925e83db246924cbd9fa7442a3628c9905d41a2691a14da114a2b125e6f8ab1ecd31326f90b1be772a34f92a0e861331b26b110996048f9489aa47511254188a43252d423c9f2bc85418f64a5352148f55b7e562568f27c9592b97a369311ed322292aae26cf))
(br 77
(br 92 (br 88 (k 5 10 0xea28a6509034d5b5696e6d84cd44c479144db2506d1453284a6a1e4513252d92c8c4ca4a89) (br 78 (k 4 6 0xbb1129f9849e9129fc249f856cf72964912df) (br 93 (br 68 (k 5 11 0x2040c6552546d2d64a3a8af8d94349e5e990634c8ea85) (k 6 15 0x5a9222ea650908121d5aab8b58892942e4a8d8c727f0a55d4346eee496d213e5319d4327e57c6eb65f1112f89f8d90c3087f43caf4c9024f9b42a325ab9468d9374f65f23)) (k 8 13 0x16b4326e95a1e2bd9f43e6325212a096a92cbc98a4b1111143d5e6996f3f08192a2323057a64d307b5792263a8c859289bc943cb02a8dd5434256e132ce9d43add4aa8d4b5131648aa408da5ac944ca15be504911654c90b2124a5acc53f97a2426341191a0d6c5359e3626242de6222bd694c686256506871128d572431b5a8a18a71128d57a789f2bc46d2da0b251148494c8c3259b9bacea7cc64a4a41fe224ae535b1412ae8650e9e44656223716e68f312525d55795895c4557a7894cc551a193126b29324c228cb544cfdbf0b)))) (br 100 (k 7 13 0x1ed3f48ca52469f94a610a9184672be5291857ca48119cf652a4c42cbe42cf6529fc1f46f464f61ec814465228888ca6469d0a252ac44e92946494a17312df416f9624eca4a26a7d05694a5094c64a125a2a7689d04a0c2519147312c52b8d93549416e7116f799ba9f41113a08b258ca4499623fcc65f15) (br 84 (k 5 11 0x1430df98d8469d5d2f1ec57c452318e6fc2c889029d25f15) (k 8 15 0x16a358fe996241026398ca187e9795f9b1f532bb0995dca40b4a8b3248c2c4a8916d56a92ca53293274289555d5452945453da289f8fe63aed4b114a46f94a5dd498dc5533190ca929115294745551446921c451e269aa22be8e21ea5b492c87548c51495154c9311411e6632524b3548ca09314ad1392c565248c1b623451873511661a95158cac4a0a5207f2f46d298a8504794d52d4f5758aa532f22a529912966b1b08752a7f434956309))))
(br 74
(br 92 (br 137 (k 5 9 0x1ec350af34d5192a5e8926a3f91b938f6549272a5564a521325a6cf19e9d) (br 71 (k 5 9 0x2fcc523099418ad2a521698b526488b3eb1a3611b7d56cf19e9d) (k 8 15 0x29f311ed3f13255a6232676bb2aa2b61292ca49d0c21fd323e9becf0b5a18c992a222265e0fe8115a51a227532497a65764f53f224774e94126288c94b553e173719e33d32264c26f86d33d193e8b7214992c83d93e932dcd32ac5690abb3b85796e832ac33932bb11885184b52dcdf17869a4cdf2164e9beb72bcab13242aec7616e932bc418f6cf34c3b95e4faeca62ac42aec429114864a2b4c21fc632dd322247f31c9d6fa0cbe252b514c6716aad15e992a2c0a2264a432524e8c9a64ec6c698f66387b23a88b3d564eb7cd72b))) (k 7 11 0x50e828acac95cdc8f4a420d764655112655906cf1070b106bb4cc449b91e4c89ba6248cbc3a96a4cd0e5233d0b88aa42250633d3a28240cae524c62a144712533151c9d29e98c2d119b8a0902891264198e2a546cf2742a682948b734e631589b24294a914a990931fc6b38902c98a86111264a065214a40a0d7709))
(br 71
(br 92 (k 8 15 0x12526a92cc498da44ddb62634344e969da5634cdf2deb689127232129089988925444baa2292c8e522f49944a7492a121d51d5a9322f498a2240ab49288aa28ea2c9029922293a3231a7d0625e3b9114844cd5c5a9332f959432a6cf630854d443a1acf3b49c97a22929436fd3c93952a1899424ff135592b47440a22ad24c94a563aa228ead45ea742b5023497a8eaa5a6cf0429f475494994495613235c4455a572f46d251cd9eb1) (k 7 14 0x11d2942de828ea64a1d8479282678c44c94b310b54d5254489badcd353d358a99e812524a5320cf5aca494c5502135455024cca662a913252a3a949531907f4644c8d2a96793b1122a44a4421295add198a87f16c3d4647944855a5663256a19fd196783aadd4ab1))
(br 137
(br 92 (k 7 12 0x7b0d45b90ca18518bc5b3264a27caf28ca934dbe24ca397a2420d6711c7794a744ca129aa4a428326532526512b103fab431b7d3e4c8b52a693c9493a641f525264853dd0d2f1524fafe238993bc6d2624c850fea1a4e99559a6cf) (k 8 15 0x1372ab2f50c639a65bad4c30989d4b54493a67b7c969474be925053250d3513b2594ac425f35679152761471b4959f3510371275121252d50230a24cf4c652055d056e54c54b5495322654a22a94cbd5750d2558c241a6814492524a3ca249a9d46b9888b2645b9a6891841456e38a6254a4c6f9a6929ae2a135a08a984c553a45529588425318d8f66307b31a8c26a6d499464c9c497a532712b46c7749aa424a7b4ac5b37d1b4f93ad367b2424ca527cd32a293a64204651c477499a651aa4856784cb3ca55883f98e3250651b3d3b11))
(br 149
(br 53
(br 68 (k 4 6 0x8317264a4325147475731b13e48972df) (br 92 (k 7 15 0x26b11223410ad42c7b498bb4fad45d85ac45564985ac455e992224e962858cf4b6a24d50b34e5290c941553e10a38ad5252659e588af31cd34ec6c33c7f5585518c4452185a3231a7a94a6e831fd3e489a631d3adf) (k 5 10 0x5296a9915124d33690a5445328ac652911150e6250e3294ac4858f649a2a58893679a663986c9)))
(br 92
(br 47 (k 5 9 0x931ec4cb3c8727cc72ec4caac8890a2ee365b9114bd1b2dd324a55127f114864a275be83) (br 41 (br 105 (k 0 0 0x0) (k 6 15 0x3b9fc851e59e5a95285962931069f03f9130b33d3e48b7c27d6249d26b713e54abc2b5265a95e4c93ebb)) (br 29 (k 6 12 0xfe858c6bb1cc7b16a58a4c0df44a0c6d4cadc31abc2b511264df678bb485129fa469d1265aaa43b8772dd265490eab) (br 23 (k 5 10 0x24d1b55d2f24a4296b11112b702261667a7c852749141956df) (br 17 (k 5 10 0x27c42cb12fecf4f8995d89f2a55e5ba0cd30bb4199e5895243922ab) (k 7 15 0x850e6a2aaa42b0ebca6456a366125e88d04506525062290c946793a57acedf1574be46369126fcdca0a2219e63c45219284cb3e5e19e9f24489275bf4f0c8d0e828d8a0a36ad1c56a46e4a494710f6248e2b58890a1f56e216ab21c9331cb74c84e8fe4499e9f34c4eaddbe7716ea0a9e2dd32252cf42e4a1130b33c91275be43c5bcfc2d62242932cf37cee17))))))
(br 47 (k 5 8 0x50c83145295154a53319252294b54c8b554c4420cc78593a18e8367a2ac9) (k 8 15 0x111325b50af45855445326f84c916c91524cc452919248952dfbfa0c459524c8af6f911a7e8c33c5baaea7a0c1f88a3616e57a0cd330dbf5b0a548e224bd7794cdc2ed3258ad220d0b2c5156489aac51194c9494929236b18c9293469988929445520eecf24eb737c3f916af31cc3648ec8891137eb637e6e2625553594a2ac924451e5eb12a44593242c45064a55119294c464a471be25288a654f14fd1d045b8865d95e8b0895494a48b7d0645448c44b119e8ab24e246d2f37e6e5a46791258a2ac94a64a53))))
(br 65
(br 167
(k 7 15 0x2c515545094849e93d5449fa74b1163255cc452f0ab8ab7c26aa294ab124632b4a225489db3d0b6497f2c49d848c94276a216c94264a2a22bca38589942d2554577312173f13a558ad4f8c74c89f31cab6fb3d7343)
(br 173
(k 7 12 0x2ba84c6c266831137c4c935a0a12275be37d9e21535448991f4df424cf4470b4310b2eee7252762fa4e9f8c9545294264a2ab4158d27544a3933092e3318d8afd0529496222628caaeb1ca53d6f93b23a9da5221f654d6624ed313ed04a0b0a4a6aaa294a9912d5890b64a52c2c9426a42a4b2933e62a2b7c4d6525893f5dc2686ad)
(br 179
(br 86 (k 6 10 0x4ec98a8a64a13251a65053154abf2f2cb1b37d111625a62254a3233d0b6489dc9652545254a61343) (br 146 (k 3 4 0x216679dc8599e89) (k 6 15 0x13b58e870b2eccf1435196e8d8fa6fa237519e44a47c5109baed46fa23a56544c4cfa1d9467d1555)))
(br 185 (k 7 12 0x13d2752912712cab58992cf42c579be46cdbb78af2ad7b3f9192831125f092bd7658cafa399f5fd6f57caf85cdc43caf2457685855ade6da36b12ed0b989299f8bb2bc9f2ad9e1fcbb1766da745066291c2e6eb9) (br 191 (k 6 12 0x14346cb708933e869919e9bb7c28b4398b2642f0abbad29199e7d19e94c941fdbf1931b84a5e4c5095464a4a53d6fa222ae48a6529253251725492934d92df0d3589764ec2686ad) (br 197 (k 7 12 0x4fd294f49e8be94a1731222928ab6fb3c94a329ecdc449be6495284887cc53f2950b1be4cb3cee42c859766d21642e62891776928269b3c8e13244992cf42cbe22a6b22a9d0c72dcd3b7ac4589564e8df2ae2a7f11b8a962439329493f4552f37d5693262b490949e7e9795ebb282c4aeaaba8692957aec2e6ead) (br 86 (br 209 (k 6 10 0x19e9fd54852126fcd44a50b98aeeb49113259e4254baf0b921d11425568d97c2bd3f8da86277099291548d3197a224f5bf37) (k 7 15 0x4a489324df27a64c24a914742c912ecda3d912b48a4d04992532537d9e4713b5de824fe1233dbe42d3b49e4a7713f5a44cb3ca5c89294276a4a69242e4a5f0ddb376f57e76283155750b1455dd3fa0abb194c46ae2aa39769ec263628f094a531979312953f25309a194188909213152f3295564a4c5194a5632bca2cf5bf37)) (k 6 12 0x51ccf30a37d9ee390b4a4be4a50b37e6e890934442fb0a3b9d535516624a5119f8df679234fe6f3d1299f9355166267941222caaea99424df9b93133ca0932849bf37dd93133c88a6a6fcdf4719))))))))
(br 68 (k 6 10 0x1479aab3095754119284869ca50b2ed732513e9fa62b29731b2524a592549732f2524ea5e9e972df) (br 92 (k 6 9 0x27f0b1fc9faec3c8d316cf69d2c42ee7e6d1325ba2297a32495414fd4f85849ab4a3222a9a7d7629e97914752156331) (br 138 (k 5 8 0x94b25090c95b8c92466b2f2a519109495625dcdb2c53254acb1b08b64922df) (k 6 15 0xa2309024c9233113f0b122458f655a173f216489ac859fd3d274288dabb2869284c993254451b4be6227d4f2c73fadac422c8727c9336d622c51942576a5))))))))))))))
(br 138
(br 107 (k 6 13 0x2324eac4ada969ba264e9294d55b392963d8af5d536bdad69cadc9fa9658d6556cabd153f9a93faca72245a16053f4e69a5a4a34fccfa085ec64ada3c6c9ba629f97b34e462453f4a69b25) (br 89 (k 7 14 0x4dd474fd354a456a9a2b676a396d9f9419bce4499526dc839cd5c2fd1a2b296a774f61477389894ed521c4952ed132c53624c5a95f3519ed32a55b2f1a60bf4696b6d51c94b797e5093154a32990ad24ca79793e9f97eb7) (br 83 (k 7 12 0x67a349c95e50af436a54df0cf2f49551c6d250a0c6d398ca64468c317cdf26d2a50adc9aa325bc932a52d12696e0428d06ba8da49389695755506d38dc5a11325917f19233414089faa697aae6fcd4b725267b4cbac666222c9b30ca325d62ad) (br 95 (k 7 14 0x4c42ee76b9adaa5a6e89a8c4d9524687f5e99e528952748d2a5314ccbca0ace588a3bd941af8a0cdcafacaacdfe329ac6c519622e2a3af9714c6db2508d4655e6393133d52ad1198d9b613a6b4d91b48d5726cdb3fb7c459064d89b44c7f518ad49962b7) (br 137 (k 7 13 0xa32bc4b6b6a3d042ca05312de54a846f8b557946930a53894249902611854b4939a8afaf871204a1699ac51d294b5465796a087b5a774f4c66a5483da369727da6cf15e25b716066a5496e409429d09722c9b5eda66193a5b98eb1) (br 167 (k 4 9 0x2c54b09d33a5ab794bada8e499629b) (br 65 (k 5 10 0x952c40fea3abcc72de5e4c4814a8c2952754bc6b1fd4628d6337) (k 6 15 0x12a58b0c5f294872769492f9a92f28ee21fd472975ba087f2a5025081dcff310f2711c86fa1c79218294e292a8cc20e24adbc92a5f2d19cd62845f18481494954e840a5487498d3274972dd629b))))))))
(br 103 (k 7 13 0x49d1944d29518bb14b654a493a665e25e9dc9d3534e4ab304ea8e4ad708d294d74a5469cafc898d32cca3c4cbf9db1644cd72fed61ae35a4a4194eb3a8c9392992c4c5396669ac6b6ad049d1d6f5694e15aa36b88994ea32b57f1b113ad8f615b138d916df) (br 93 (k 6 13 0x10e1f89e4fa86949274a5431fc9f5ca8c4c82be8693a65660a74ca6eb394cbc27d2951c944dc6c4aa4a9c93a51afcb7) (br 88 (k 6 10 0x2d5354949da52b32e49d0e24bd72a50b3949862cca50b39aa4b295192f69ab428d5b1b0eec2a324d93a5f8d322c9d5689b46d6ab7) (br 78 (k 5 9 0x26c77265190b59ca46929332904dade52d71293086d4fd025553550ab49a9259f8b737e46bf) (br 148 (br 63 (k 5 9 0x20c9b0815c54114b28e6b312aa929855aa714e9ca4a52d6ed714ebf) (k 7 15 0xa30b94acbc5198e69c945f8a334d4e14e45afd855ccdab71f45c946539ae5bad45faf45fb7c579462a4d328d1628cf64d96a4943d8da8112f715046989528d132fe6b3153ab44955a26aa0ab4da2b4fa4d5255e9842fd4e28caf2d4579a6a7568a74c89a8ca92ab4b92f5be6b11320c9b07bb0a822d6623686d40a9d5a16aad2dc585465b8eea7598b7495ae75)) (k 6 14 0x57a7e978956b8792d572a311a4a94a9916ab72324d94adf15b14697de53b52e6223275d0b22b0a821086d4091328ca96457968481584c2ad)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, true), (103, false), (83, false), (133, false), (108, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, true), (103, false), (83, false), (133, false), (108, false), (138, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, false), (112, false), (108, true), (107, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, false), (112, false), (108, true), (107, false), (98, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, false), (112, false), (108, true), (107, false), (98, false), (95, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 96 = 0 := hmem (96, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, false), (112, false), (108, true), (107, false), (98, false), (95, false)] hsym ((((((closedAll).2).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, false), (134, true), (104, false), (112, false), (108, false), (106, false)] hsym ((((((closedAll).2).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1.main
