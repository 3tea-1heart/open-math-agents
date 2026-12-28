import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1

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
    ClosedState 116 238 (0x8100080008000000000000000000000000, 0x125c769201000000000000000000000000) ∧
    ClosedState 116 238 (0x8100080000000000000000000000000000, 0x125c769209201000000000000000000000) ∧
    ClosedState 116 238 (0x40100080008000000000000000000000000, 0x925c769201000000000000000000000000) ∧
    ClosedState 116 238 (0x40100080000008000000000000000000000, 0x925c769209000000000000000000000000) ∧
    ClosedState 116 238 (0x40100080000001000000000000000000000, 0x925c769209008000000000000000000000) ∧
    ClosedState 116 238 (0x100080000040000000000000000000000, 0x4104925c769201000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 104
(br 133
(k 7 13 0x2953a4ac94ad4f505153929aa122c996eb35aee65749d272b1b072d3763e1ba7358cab4cc2677764d5b47afe5bace5633aad8d255a949b24597270b5928a3969ba3560ae10c513ad53756609acaefe5bacd161669196a5292a90c94c5375362b45b922d527a35b7596ff)
(br 101
(br 137
(br 161 (k 3 4 0xff1ab2325b691c2dd) (br 151 (k 5 11 0xb7b0699acf4558d3d1663596b99d44b7a67595242c70d545353ba924d6cf47) (br 181 (k 6 11 0x41449e825266a7fa0b1524e99a56968ab26cdb7720aacda42762a5aa5a8920a7fb74b89c2b7b0723) (br 156 (k 4 8 0x6aa4735246a0c5494b753d151a3a56a5c352d) (k 6 15 0x994a535385192242bb068f92147ca2a46a4a3e90e64949868eb3927484ff66d292e28fa9323a5a56246b4c7c591ad79a7947565294d6676129f7f)))))
(br 127 (k 6 11 0x27a58a7f253753527b2728b2f286264e160cf220c9b22dab60e5e1328b2cc9f58a43232474b0b301c2f48eb626caf2b) (br 112 (k 5 12 0x2a5394653ab116254a8c96cbc9184b50ac4ae49952c352509d518f29789d435625bb546ac14dd) (br 92 (k 5 8 0x15a46452c9c9b4ec945296e9493258c342e8d690ad499a9705) (br 77 (k 3 6 0x29697a4327414a3) (k 7 15 0xd51aa40a5b291d42ad3a9924e26a8ce2c8cddc47cb3a88ab47d3a45c9e66ad9339588aaa37145d2d918504a94ea5b27a193350c93d2d23b189c96a82ccc2ae4f4b24f4348eb228b4356d2b20b3348e9ea5))))))
(br 137 (br 106 (k 7 12 0x872248b5c462a4ea1a64315454d65e52e869d041b3c89488a59085a9228b2be2a454892953aab232709154e4d690849ea6918c75b6edab1c36b4595358c8aa8b755ac9ea6691db53950ce1a58e10ee632dd56a3) (br 161 (k 6 11 0x1baa31ba628ad12d97a8ea3359075b067cd5592827fb24a5568dd28ac54c84e95b6d2449ad05469b13251d2c4d4a5568c54c886a949d5153525546ab) (k 8 15 0x15244a949d31422c9b52a0a4a88b2ad8a6ecbc505454e95396a7a274fa28aa5868b34360a4f49d4a8b59aca909959a1a9b6e94113b352cebcb84a0a6a94c342449b2a49d2654a2a4a570a52dd9ca8c375053153626cc63990645886d6c9aa1aa09229b22c869bb3951a14a5af6295593fd35bf867c98a591661dfc55e4ca626c52ab2abb58a5434b14a54626cb3314adad70d26ac58d1d4ca949d355995322cab6295b2a4c586dfc5995628eadacd3626ab33584ddec55cd4a9869dc4ad665184b98d576797ab4434c54d9669592d514b535b061f455acca0a6aa3ab2a2c34ee12d58e82acaa2a9d6efe1ad6315d332387721a8f98abcb1e90a6c830892955690a2cc314aa3159ada6618b5ba3ace72b7))) (br 145 (k 7 11 0x29f5b2d91145a3c21b4393ac625525455c2b984351d5ba7a6d1f16e1515252d97a735b15b4da97439383542f9782f5ba875b4cdfeb30bda6c4db565996d4ba18a5acece2429b52e9e1374f2735958e3e33e56c3) (br 149 (br 97 (k 6 13 0x13d8896e92a5f154350522aad24a49e2ab322a9c882a2b3365e4b7716356a22cf272979394551f2cca58896edd) (br 77 (k 5 10 0x54d4325e90a0a24a88ad49d5c86b578b750cab938416fe5b8bf5b65d1150dfeb3) (k 7 15 0x15a5bccc3396e730f65496e33dc27fa4e831273fd063b0cfa1a664194c338f639888b84ad49ca94197c6a95a5ba22a1c7c4b93247a86458b110e58c5d114152110f2f24297d8c5a93a90d654a485054bd222b3395852550d05047678d647cbc47a8727578552a4b75c92f1ec17adcada869790c5b8f66ae866b1af238b14172e1527b2fccdfeb3))) (k 7 14 0x5188fa964a5ba23692544952d59ab493a4a86b3c9c88323ed64b4914853649ccf4e52147e96dd2226ea725b8aca8aa79ac88a5f8b233674790611edd4942ddba832ae864e454d2d5b0d7cbd17adb1622d83b9a8727296cda86ad88b60d4393abc5652750ef6a594355b0cb90c98895ba72a19dd9717eb6b9bfd6733))))))
(br 112
(br 101
(br 84 (k 7 11 0x13313b131174eac4a31324b4fa8b87d12f3b8fa41a65174ec345469aae933968a545e1a2c6a53e8834cd1722eb9284418c67d4ec1489a9682a5e28d13273052c32f998309e52d25e89a75322670511f2f8bb748ba6629a9ccb49d8987d45c615188a9f4894cc4545d62bd) (br 138 (k 7 13 0x58a4c589565e936a315d4d54d45d6229b4f1cd4653e0a2cf8b9795d4d64f3308b2752d82a5f2b13625a4e272bd5184e98a9925aa6da53958c8c2849d2c4ab44ad2bc8aeda5793494b5ec2ae6a96d3cb0ccd2b9c899cd52b8c84eac4b72ad3313) (k 8 14 0x10d58c4cb54c537444a92bd42c4a5116a93562889adca36ea1a5360a41495a4f0d4d6a24d52946482a1a9ad46ea22e93c346ea1a82d76d29d0d5a6a6a5345d6294d828c5416ba256a53154386845a9ecca928ca94d5314b76e8dd3150d20a9794a58947171338b9146a98a6ea64a59468b4ed142770a5dd232873f29f4d9a94d4fca6b56ba0774653ad5aa949574c2aeb4d4d68a0da9aa934d0f75d25e3d94a42d2e9d828b13148521658a9505928574f282a5ebb14a50a8c1f5494e94a979323095d4fd2f42addba1ba26a6a2b976a311713122b111630a757b3914a5caba2cebdc2e4a44c53626572ec5c8ae8ca8c519562245948ac49d5e92b48d334948b26453c9b3e9164ca671324689a4a99cbd8a48d292f45e932a32672f6e89c9393ca9489a6685ae44e4993cb1485a6645a760b2d)))
(br 98 (k 7 15 0x8b25645add4316ed5115275aa275252d52d889325ba3e19d432dd2f418530ec8322ad526626ab25e8296e097294fa4bd165aadc9ca8697a66269b0a6a6d2b5b85b52e862dea3a3e5e6ac8c959064c8418ef2b4cc4ca6e5e26d2fa58b782aec264eea19aa888d5444d64ad434794b415370b) (br 110 (br 133 (k 4 9 0x25647d751f5d56a96c44a3) (k 7 15 0x2a44e95217a9aa6c98cae72b716f4316b2f07723d6a52b544bd4f4dace17a54a97393552f8985e9527d22699a195b59d4b2a54399a8c4c89b47c8f88825713415368f91347a744da844a62697ad56e0d6b71ed4f2648f5797a23d3316d431ec509ac4e52f52e264b52f256869b51b0c438773da0a26c8313661c156e9787720daa26d46bb)) (br 77 (br 80 (k 6 15 0x30c214992de56bb28c9790e51c8c5b9325a828d2b2aca94e94a4596a4cc54bd9ca871320a4e97b0b) (k 5 8 0x2d4bd22e4c98682a8c4150a51aec82a5a4c96b1312d92a0b0b)) (br 74 (k 5 10 0x2265ba224caad23111479325bb0c89a46a31470b0b72658651a16b9) (k 7 15 0x285763dc94c32ad113544e81f49d95aad424ad1649946274b5414b928e16619ac85a4624c7b2dc5ea225da2c8a97a5493aab959dc284c35e8a153ca330e0a17a4eaadaa830bd52d4641451956b71465acbd432642ae2a4e96ad550c4c13aa12f5864585b1ac8b30d462f4b928e168f))))))
(br 106
(br 137
(br 90 (k 5 9 0x12b67cd450a0ab749c22d424e9274c94acb2b49389795a44b2e86b313265966ab) (br 144 (k 6 10 0x32d2b2dcc51594e66a2c7124a64e62a875d0c5a690e5591949cc58aa4628caf2f5bb4f14f4ad8a32caba1a3299) (br 138 (k 7 15 0x38a2c3966447274284ddac9a57929e99ce41426ed64d2550b3438c6a6b24998813e916c4af2284b12067219c8b29a5e9569d44992b712ba7945a089ea8b355054799c6427a9932519ba88cec581de8a34ac9332c8c93224a2c599b7322327d294914e8ad24c95acd5f2729a9892b53c9accd419c845a44851549d4c8b126632c5) (br 156 (br 78 (k 5 7 0x1332a695c9c32cab31d0c31c6415cfa4894a57adc408bd48942c5) (k 7 15 0x16e21cdd93a2c62abc57666436820ab5b88e2ad8b350c45928693c34fa31519459194c9e493a865b8af628ce16e62a32a114a8ca24993c9844d4cb2ccc6a184f95e916294d266326d0a15b96262a324c87d17c87294b1264c53c8c5458c52cd5e85)) (k 6 11 0x62d35432873d0bdaca53351ba12b659f4af5994a4642ccf233e528ca8494a32b132462a329942d1482a6a6e9292bb270f294cd5432de8a91)))))
(br 127
(br 101 (k 7 12 0x10523383075499cc4c8e65adccaea4f6328a9ca425aacc3c9212c56e2c58a93a6b2311651b6c4e66a5756b9398b4b0908e7255e4b55983da7e37a4eb348c9fa4d765b9470b09daeaa227f5b515199c858a4c7b0f297acd6b43) (br 161 (k 5 11 0x2672b56d232470b4e93d2c4879c87908985ab63da1d2f5aacc9ca0c4cd66a3) (k 7 15 0xd6db1ed3348c4492a62a469320c62aecad8adaba7b28e8e9f92f2dc3d96e97a729d1454f55f4e53f92abb212724d4c52deba8524e2737f85a6a97ad6562555b24f2f2dca3918d7a5e4765c5f09ccf5053d9975bcae66b30f6315774f)))
(br 87
(k 6 14 0x8f119314b1c9e56adaf6256a3c9cc5a592ba184e64ea1a6a62cae622b6a1c9e46b31265197156cadcaca3119a193fad88f50e57450874156a90cc5670b0454cf418bea126656ab1194ad1e4a95adb)
(br 147
(br 67
(k 6 12 0x1635fe56458a5254f64ac3b1ed1e9792ba1acc316565d856ab28c28cee3591e2d5391475122d670b)
(br 62 (k 6 11 0x1212d447a9e45d968b1213c8da8ae645991e4496e6e98a9d58c55ac61e4909468b1ba8a91295a748aeac90ad3636589d58e3e25ecb1966ea8d1e91) (br 57 (k 5 9 0x116852d47916add1b491c343256b630f22ad1691) (br 52 (k 5 9 0xab1322aca38b8a345b2caea1695a8677196519268f1354149999a171f0c94e5214562eb3) (br 47 (k 5 8 0x4fa7a791ac91c8459ac495176918b16590b32d5691) (br 42 (k 6 12 0x1ec9999a42b324ca322e4cb2c67c8c90c2c146534bd5b5148bccc44d0d96958cb24c8b4ae16224dd3157691) (br 37 (k 4 7 0x9ca3264c5ccf2ac4cd968fa5691) (br 32 (k 5 11 0x2b4c51dc245212d4f225e58a45214548650d1f3153ab1b2c528f25195a49a3c5a9193262eb3) (k 7 15 0x284dd4350a455393696a8b272430a28b14be6aad3753d43672436422ccc95a9e43256b63166358e228d12479ba62a7482a16a186b1ec939592b42d569190b48445d0d29a42929325a9e43d926958ee9d14695a668b0c63d91763658318d6cb28d1e91058a459632cd655a1614acb2ee3e495235053345d6637)))))))))
(br 67 (k 6 13 0x772668323c55d0c2ac93388599124a95b2b465766d85aa72b316a4ea3e1612185acc8f464464db9591ec9158276324cd156362a9412962a6a91989565186b20d774f) (br 167 (k 6 9 0x47a3edb28cbb0a38b932cb0a8d0d5b4cd962c52132ca8a6a62aae56484b59184d68a434dda8a446d4e5b731) (br 82 (br 172 (k 5 11 0x9d63499ac6b5d3495cf44ca3c952329ea84b5b742fac6ad2429ca2a1a66a5356f31) (k 7 15 0x13145e16b348c8689aa9aa096ba2cad4b10b4f6568fd4d23cf822eb323e166d9979fc09152d44c9928ca7b45b69cc22d326488ba82999431912a6d8e6990b159976519b68fb268a1e519624c925e2c29b45265176d9762b5562f95356ca6d1c8bd2c4e49da296b3348d6616a4eaccdb28d1e4e4992728c932a5d15977716a5a5193268b63)) (br 161 (k 4 6 0x86731216592a5195763) (k 6 15 0x2ec1dd85224ad58858cad3362d6727a969792b90946cb2666b0bb6296e9aa0c41899cac77659468f0dd4fd5139b164cec71f)))))))))
(br 100
(br 136
(k 7 11 0x9d06d9872b50d5a50d3610a54ab5672d13691a164d44c5459e945b3a5f2d5989b48d0b56ad423f4f59e466d893b0cdb958a48b193cad2359c542dac32bcffae92b26c4cdfe93986b396927267313fe2add)
(br 146 (k 7 13 0x16e30d5a519ac5197677048c634e8f2ad619b685a3c2dd3a1469d4352d528bb5a89d5e896a3f0b4ac91b6ca1a56c356a6c28c61ab4bd4e9212b50a4ad1f48e2aa113342d5a5144c50a93a965a30a1a48e2a12d85986a54564226a30abaa290b909f44a94a5d2429799f2d04d9e93196a1a9924e6183c9d461a2a628f15e7f86b61ab56ab3) (br 151 (k 7 13 0x296c31324585a9ac9351d8630d766da6c2966b619772b22a5297a0fa9b1ac4da2ca322a54b0d335689b434bd5c89b36d2b256c31b7336e84d99ead5ac4c8b98644c61cae2a22f15287451e61a504bb4cc4db0e5a45e4224f3d2470d1372d1474dab444d2b4d9333886154a3d6ab3) (br 91 (br 90 (k 1 1 0x10b) (br 176 (k 4 8 0x534bc8a2b0caf3fd13a1b745693b0d) (br 138 (k 4 6 0x37a74bd0f644d367f95ead1feb3) (k 6 15 0x9b44c899534d03fd2b75286d2a4f134f65a3089ed0c1ad1f23d8693a54a344d3a2ed0b909522ea89cb4a918721b5b744d65a5368a2265da764254c344ad3685976bd)))) (br 86 (k 7 15 0x48d5352d6747ca5b0c61ccc26ca923d8699caca29fe4ad8699accbda56a588fa969ea57515b519a08c322d7f19ca3a7a671325a2d5511365295ea2a4f2d0c2a95984c9315aa6e2645d4614b6ecd491ad493cb44d93aa961d0c28c8f0954587161c4e6aaf89aa2ea3a829f95e7fc55454b53628cc3548264b54d8d713152c3a1dac50d3a54889cd5855255d19ea91455994661d0e5a2a52d8691330d6b61) (k 4 8 0x4da7442d320494ea6d1f23d86dd1368991ebd))))))
(br 94
(br 98 (br 137 (k 7 13 0xc6ad1cc8325c4292e4eadc4ba672f10a09754922ad2dcfa4bd39122434ca6c29aad4782653739b58815b89b4ce5e8b28697834d3d194ac7d478975b842a647d4d9514b53e4e897a96b7a3f7f12f8a90a4ea4241672612d691c9d16cb1426596eab) (k 7 15 0x10b23c10e8347c5f5d84fac5964e54d4bdb6912462dd251b697a424ac8c91a0c4ad0e629b1434ce721552d455324bd5250c6591f3348e4ea512d415216596ea1a5e286cb42e4f6310565939495b6558cb48e4f4f121175052c59620d254bcb721db6b92bc5ba5e42e8620d234bd2550d96ff)) (br 101 (k 6 14 0x24e3914672911a4594a4811365192e429164093222d4f489212d54a1555122e4e11699154a94a626610399375124e9ecb48b8984fc4cdb4bdfe8910528d3649d0528d4a28c4f1769ebb) (k 7 15 0x244a12a45d92b61a3e1054cdfc5456d33d274c9536b2162613250a6a8cb3654a9713226a5a9e619766da6d462b48947ce44e53651a165dadc4896a9085b98656a6e260c23a919265869b1ed4628cb75d89b47e174328615e9b2d4c34cc61a5adb898c3959772f)))
(br 92
(br 101 (br 54 (k 4 8 0x1f936288ea8ba944cdb689a7cb1) (k 8 15 0x794848524517184994143a9223c90a1bc85a0a4a2153220a4d91e752056b2d12242a4a4c8f44ca0a25ca507349d1e8f82cbf94e5613eff516c225c5f2969e1669323ca52a48525c993b85141497294ca7d0c22cd2325d0a28a42d355d415525756a5d05d1a45f82a226d88b8ee9323c499f54a24c9123c851f4694c8832448f105194fa748294a48c0bd5b47882268a6b325c274a13ca96562d70a0ba3a90a4ec946110a992d4ee17ca525d370d)) (k 7 14 0x8f47ca5a0a9b136a589392747c9433e4a97a64989ff111214bcfa3089347d324152f56e4ab79585bcac3b16e6b9992d1749d25a9f93a992ce4ea9658c44969229c93a82a42b785acc2753297a221b523428278c24e9444ea956edb23299833a5a4ece532a192336c95acc4ca6d6f13222408299b77f1376b29b434444dcbd32bb))
(br 98
(br 137
(br 101 (k 7 13 0x2a5291530508b8aa420fa9b24c8f54a9427345556826e8ab9a898ce60a94a0428299a969a5346994a443991e5b9664f899a4f2b32a93995732b4fa2d2bfa4f2b2b5194596ab10e64849d5283c9164e94f4cec6ebb574d0f24ed0498c14c229eb1ad697a87836ac94dbc3994a48a4d1fbf94148c91ce5434be4e99) (br 161 (k 5 7 0x16b52c9aa9a52896d05325aa6c4d502a694a58932ab) (br 151 (k 6 10 0x2ae0a58ae221a67cacd3a6c8adcef29910d4d549568ad26f0a2a36728aa8d8d5b9593558e334111e598b72653655ad44cae6569065995733) (br 91 (k 6 10 0x8b48ca4a54145252130afe56d1fa9a6442a428a966b109b4ba62918996e9335284ea95562475b4cd4759ce4b484893aa54c523376736b) (br 71 (k 5 9 0x12b22cb30769b464264b54d8bfb6cc63589d4590652c8b4acb54cd66ad) (br 181 (k 6 10 0x4349d52a2a6ec149399f4148c29496a72992d5360de418a54dce5162626794b3955ab41566da9b392c55a85) (k 6 15 0xd63e9224bb0e4c9066d90b39155632bc67aa6534555cc4d9b7a75699c5593621d661325aa6c8b23ea7b6ca9a96a6acd5b7f)))))))
(br 87
(k 5 7 0x919372b50c4cc98c951e116870f2a55692b48d0b2a622b304ec44b795936ab)
(br 127
(br 101 (br 90 (k 4 6 0x13294cbd2141449956b1) (k 6 15 0x2a482a94b15752620d3e599bca6a5ea1ad6126b1ae9f41e441175875ae5e4b5b6466429392149d2f948bfcb5454556288896cad1552e0a990a5176b3958b356d278592d28b2fa18b191a5325)) (k 7 13 0x12552d2f2dcbb48c2973355a466d885b2e7316e9348d360da4baecab418b72b51135cac418d76712520cbb26e56918536dd3c4fe4a99a2222256cad3397899cad0b25f5b5b888979625694a64b2bbfacc16e4c95b750d656d9d2f52e564da46111598d7670a959ac45ba4c9b52e1743))
(br 147 (br 101 (k 6 12 0x2728ccbc9cad30520a9ac8490952b10f228a5a9e48b4b56352d622cd634cd4348e5e90a4497a4220e0a9b) (k 6 15 0x242a520c12192cad1e23d5a5b8872c6224969656e5e4ae86b320a50e9690a6c5ba964468690a5ebb2b6434b1a1a9f232424ad5b4b6f2b484aeb705486724ae230b)) (br 167 (k 7 13 0xad2dc23d6e56a9458eb699a86a5a4252c53526a2caca2ccd4352b2c4859723056a94ee3590648596bb2562f9b6358934cd4365aac9c94a20d7655a1c54d6324db652cbb2229ccac6da9690c8c65d0e629b) (br 77 (k 7 14 0x95d2d2f48490b2cb1926db1325b95a13256d1f2f2dd3925b11598ad2b7254461612659cad5b52d7652d2f486862549ccbd219194348cb48c34b29a9ac8452ee652ec658e170565896c8c9329a97a22add8db731) (br 67 (k 6 14 0x2b616ad836258d645acc8312b42d3242a4c1a55a928e24caec5db6c116b32ecdb4c86b216b348c3595743568b336d1ea5166a1a5f63) (k 8 15 0x56d7391907311234cd43b9b0a5354329a47cbd1121ab79588324cbb50cca32c5165647a865ce3e992229ca632525a8a96b52d53a2d04614e285ccd4a494a5d053329691a668fa864e4852dc488913ba651195921cb9332d70b31b69cc95a864ad6650d25444e64448347d43222a1ab58512c652232b98e2c4989724d11988775d8ad5592b0ad52e4d7f0adcc522b75990616691a94db4781dd69294f3311330ee9348d4adb12249a2e12348cad732b662b126659c159777056ac52165a1624c3b95acb6d92d0a995d1496aa24be8b331966d88b55832e6288cad262f854cad1ea1a3f6b45d4b63))))))))
(br 136
(br 152 (k 6 13 0x15d4d4811d4b3a5eb2881acb1a9e9e529079256baaaa6412b5d555338124e3896ea1ce44a83cda5894e54a5acb430ccb959b649e6715) (br 127 (k 5 11 0x599464dd0d4b13a48a5a5a89ca5b33574b5599372b13359a864d9435ac2c28656db1324596acb) (br 147 (br 151 (k 1 1 0x143) (br 140 (k 2 3 0x12d274a5) (br 52 (k 4 7 0x4aaab494d49a95f154e52d) (k 6 15 0x29a6a969e49197685a1cce915a4a6aa3257050a48f35d415354a4894e844a762a96833cf65b8f3492b2894a56a164794a5424c94a95)))) (k 7 12 0x4cd4320d2b115ca96a4649b4889b5290525659adc284b395a6caea9aaad0d19ac92d454448b74cad7024cd2b2ceee2949aa75154b6da5bc4153b5d6358126b755a4a196e4dad46d9362456695cb6c6c3))))
(br 161
(br 76 (k 6 10 0x2929cc8d5f25753186a4a332f2731742c434cf5a91354ca314acf9c91218cb71c51942d3b5911353d31969594668b4d) (k 6 15 0x525391364a89b6591e4295a18721544554b4619969d2153345c42d135b996b54483796acb166a788f61996ad0bb61a8d2245d52a527a45eca4b55a09da296a5491396ab499a8c3aadc8bb2e6a81))
(br 101 (k 8 15 0x2644caa4b514244932518895496a2648b28cad2d5362a49928cb32d4e71320a1a4895649d1527d4c93f270994e89956946265661127d15182a2a99548ac8be995abfc9aa9a91316145051d4fa2ecb3112b7465162a4ad0794b49d5495b6b4c829b2ba2a929aa73051229cd64a6d3c9ccc42a66aa4c9e660ba89a1a99144755c4afae3355a9212b4598863997767d274526d2353c4593a2188b23d6691c9e2ea5) (br 151 (k 6 14 0x1172d4bb1272bc7b62d4b514bb999862eecebfacc4d9535ed71b5ace15250de5b65bd7314a829336b62c5bb6d8626adb9989b5ac4c6d8b32ed6a52cbb176b759c4da65865162f2b) (br 91 (br 64 (k 0 0 0x0) (br 176 (k 3 4 0x14d4a48a96a9914aa9) (br 181 (k 4 7 0x4c8ff54d35590a9a6cd44ad5b4ce7254a1705) (k 7 15 0x5aca4a54d4599478989badc1425b4f4cd4a3a95a4843aa7485243050aa9990aa55092d275323fcaf54d342be664ad86528932325691e9d455325a85d29485a64b5549139d0a13a857ccd4f8289cccd4a171a2a744dce5324e5865ae4c215422254a275154c96a574b554e24414a7d36264e5865d88b264c36da177f085224a292a9690d4ea669a1434d9a8adce48aa660b75)))) (k 8 15 0x23351119575224cd144ccb48506127532a90c3528cf2ccc336d329f898acc91a6c95b0cad8ee8fb6cce2cd5b54d4b11989a4c1ce56bda96c32ec89a3edbbf84d9530529448d3636d5293a66d613333256b5936a5b0cbb1064db6c93c8cf60a989a4e8ca66919b69942857a62db09989a6d231194cb46cbafeb3a3ec32f6a58a5ada66b347ce4152a8a323ad35592663a99f354a42b4a98997644d866dc1672a3)))))))))))))
  · exact (br 81
(br 90
(br 112
(br 133 (k 4 8 0x12d4146aa52cf252dd68a2ea71ba9b) (k 7 15 0xcf083b2b5d948b74e46bd466a545356a86490e26d74949928d2b64a35c8f22c9b4ee5a505393262ad1125648c3ce5a28a99e1329d6ac5ca4a52838a741d9229daabd09ccb4d5455051aa4eab26497241e533507b22e6a6e88b96d9da213a94aba82b46923446ab3cb94f92d344a1354dd5ec4c0f65292f3514b2d455a227d2d2b59e22a94b45aa5eaac9da26839ae4d8ad26e2e41c4ea6d7ac3))
(br 110
(br 133 (k 3 4 0x4ca949b17aff) (br 97 (k 6 9 0x204225494094a16e819492b21040df6b252949165399a93994c34658cb22d1e22d292653626e0ebd) (br 101 (k 6 11 0x9497b351665e933435444c8aa2657a45966ff0d5525114a50244927435624cb5c68902a48f2449322f4b3a1889264391c64ea513b68a1a94a223a9295e9329b) (k 7 15 0x4a54240932132af295aa2cc90addae4ec9d917276786aa22af29426d6626e86a7c9da323252285aa56cff1cc354a568a424ecec755b93b1d5295989a96f0d254b36b93913927cd76b4a4544d75b1ec96aa33b678d54c85091658ce52914a995e83faf53713))))
(br 106
(br 133 (k 6 11 0x61eb645accab53c8b89922566224c968a94a71a210d3f1e56626ab33449a4ccfa2cd21344da56ae426a9fcf585224ad599162657aff0bd538a78b91645c8b35ab6514ad27f5b34566af) (k 8 15 0x45b5c4cabcff11f56da247ea64ecd78bc9c3d8c68fa77351a28ba6a9fd0c5e8cf2f56b19e6b22c3b867966af9cac33b9a897ceca595e35a773110d98acea9a6697d6e861666b1ae7b1668b1475ad2f8697aa9d6e4e0f2508ee53993154c4892956f1308d6893222d124795a5c96eab14f8ba525e9391fcabd44a893a57d0c23d664f8ef270ae7613e9fceed64a4bd03b8bceeb64850d4d414e818b8ee4f9fc2cdae528fa8d15b579356b98cd60b346a6a45cb393b5c469172f64f5b22e5e93e7f3d82be42d729d6e2bca72ccff2951723044a527d11d332342259e9497a559a85993a909f64e33c8948d31a18b31423c9127d7f93d2748d2869384b8ee819aacc3e93a3f8ab9a8aba8c844e64e9a899a8c35ae164991923c89d44932551279e8fa390f2649128d528931668ba6a5505125c569b61a689fd72cb))
(br 94
(k 7 15 0x8b2769b197479fe1d61b4322685d5c3ac950704dc4e5ea1a0e9296650d2585a9c4eca5918b3939564bc86872a9ce54913ac91595b67297a0f298992785b444a536124fa52823c9d4a6468aa0e4ba6c599154d8aaff0e27fa1a3093aa564b2c25f135992a8394e85996cf284c3)
(br 92
(k 7 13 0x12364a9c68a2e3695e4aa6d2724e28e35a3e43626c94dacc40a0a5284ee5a4b64ab31664a9a31164c2cab0ba26a550df0b26d4a4944da6b17117938974dc344094ad113585acd92cb21a8bb0c344aa45d0d344fed7)
(br 100
(br 133 (k 4 6 0x253314ec23d66a528a94abc90a7eff) (br 97 (k 5 9 0x13b22c45c85171169b089459232951525e2e4d5270a2711b54318c4ba061acb) (br 101 (k 7 14 0x43450e8ab34bc2748d9aa2a45a5a4a5661153b8ca9ec9c9eac292cd61ad708b9c48d22d1e3284c9c48d868552353aa50a535e1a49e42ff0dbb1f234fc1c5252651610c769f8c715116a525e1a435454c53b14f438b820a933b44da29b) (br 137 (k 6 11 0x2ce5d541515272de1a29cb1275275ad9b26e6b2f26290a824ee5ab2a8a435219e93b276a5b3d319ad0cad894acd3707) (k 7 15 0x1271168f1cc408e6d711ea53fc8393621a4a90dc59669b21b6b2a2c0a0ea1d2c2a9edae27aa8a5ab7d0d079d826daf2f4441ee1b4393852d3516e6be56ea4965a90c3529988d726c4948d1c61a47acd4a2865ba9cd727cb3485ff23)))))
(br 133
(k 4 5 0x9ca4e9b14962e4ea5156af)
(br 101 (k 6 11 0x2045d0e653a34a1ac44b91aab085a2a4a25a86cd551234baa5b279c935a4888a742ad3a712268d44a9446a8a898de2254a9b) (br 137 (br 82 (k 5 12 0x117353e91a4ea7a54e5a86ce50513b26cb39ad242ad0d1389d455054372689) (br 130 (k 5 11 0x1f6928154ca28faab434596242de0e97ca4c98aad4a2559) (br 70 (k 4 6 0xe64e88955cd50d1079aa1b29) (br 148 (k 4 5 0x2db2d26c276a5ce50335) (br 46 (k 3 5 0x35c551f5592b2b1) (k 6 15 0x514274952b53d9aa5a429242b66b651aea28a4590ad1ce6ab28aa79193b6a244e66b59091a0e99ce66ac4a9244ab2b1)))))) (k 6 12 0x27c82abc4491e4ea942dc7b1128d4a412e7635ac5116b90d50529445362048f435294455e24f3922a96d2492d6449e72ac9650d52c8cab))))))))))
(br 109
(k 7 11 0x449925e91c2f5fc4549d649456889d6ad6c7f9aa5c9a29a864973453fc898cd9c1844d274b94c666a58c9374b14c4bd2e4d5ada3c2759246533618ad5e972162d1089928dd42e22c94dd3c4a8b7688d55888cb55052757213ad543592324b12cdbad7)
(br 133 (k 6 11 0x24a38482cee86d10bd4965a9093a52b249f8a7242b3131534b355d4e47c5c2f4d1539673fa1b548b9a25b88f28ea726d7a708bd26d934f) (br 97 (k 6 12 0x13133cb08dd4c6873b5cd1309d6897b072ac2c34314c6b44e96345576702468689a9c6ba587655a0f8f1924cd2344d1e2048f385212f4ab83a2c6899250943b38bd3254f17) (br 137 (br 100 (k 5 11 0xbd295270d55991ea49fe5e89b49cb786c543193e9d1676893e5ea149da6a9394b49e865ba0f21) (br 110 (k 6 12 0x5284c9126b20c8b26d62355294d4872950518566d11627f91e2661a94af4d71a268e969d936344c2298de0a69fb596743532cf) (k 7 15 0x1154e88ca4f1529daa22d4a1059aaa293d2c8ca2c6ad6c9b5988ac150d354a55bb440f248b54ad2753e4649b59ae445972464b95995a1aa55a1b152ce4fab72329455a0a8ac1ca3ab653acda2bd027d22d522495689422d69db44ab5290d414a521a50922d556829daa42b44a126d62276d55eb3c68a0a869325094a3456645890a2d6e434b758972d7))) (br 85 (k 0 0 0x0) (br 145 (k 7 15 0x4a41329d4a57a588b32f52993b4468adc4da4e5bae441d7a5b93f45d72e121a4d4bd494a52744d9cc7fa15279690d9085bc362ac91296890d295925c9bad71259493b4552186b3c297670d63da774353ab659c5b1925e98c8b4783250268c5c68cfc63255ae50c23d7f9da9645eb7274d566d5) (k 5 9 0x24ead88cce55b9db4452d5b25f3b68b546a94ad71aa6bae43aa2a44a5ac9))))))))
(br 78
(br 87
(br 109
(br 106 (k 5 11 0x17b42c8d1fd1ec90d646c4c1f4a164b5c5092a6e8a14793d6badc6892abd1351af0b68942b3) (k 7 15 0x42c2cd3226a88b451ec353c4c90b1322647a16ad10288a6c85936b135c89899c4d1e265ae4dadcb91ae53cd726e4a42d32bd0a111ed724649a6e4a35c7b5ccce898d744d324bca2a5f1312691a269b42d5a26e22c9))
(br 85
(k 6 13 0x41cac316564d9331625e94b1320c7b83932d12562861ed062fcad0744da2d5284d7115435a24a96a5e91320d8ac3)
(br 97
(br 100 (k 5 11 0x59d1e56a5ea188aab54e8995d4951583b44688ad36c343453b478ad9590317) (br 112 (k 5 8 0x50c954ec689022dcad4acac256222555a8311568a1a4aa9c8a92b455a3070f6bd) (br 98 (k 4 5 0x1a30723c4a51140ab4b7) (br 94 (k 2 2 0x7b0e307) (br 90 (k 3 6 0x1594ca22b341c95) (k 6 15 0x4ad192b53247a2250acc2dd12488ea9503ca323da0445145594a55a4790d1bb594a5324d515888445321647147a0e6b0cd1352b442dd2a23c91a651322b0768942b1))))))
(br 89 (br 110 (k 5 12 0x1e47b1bcb68fa756aa22145a1b551949d29445322654ad135cc5) (br 107 (k 5 10 0x264791c4a141c2947b1e5aa8390b4b50d4c936d10828292a68af4b9) (br 98 (k 5 10 0x8b9e5894e48b97b19226978d51c48f5297a908f2d1244b9) (br 92 (k 0 0 0x0) (br 94 (k 4 5 0x105052543550726e26d1) (k 7 15 0x790764ae4e46a16990d63ca8456a0e56529465214bc46502378ea464f713232ac892d0d19133ac85aa2cd47d31a1612c7b1bce2796a959516221136aa5a86d0d1122695c9d191aa90a5b0b4c89388e8c9ad0b13283c4d4ad1)))))) (k 5 10 0xf642ab53e40b2420d3e4ab54d71aa479af0b0ad688d1899ae9b)))))
(br 97 (br 94 (k 3 5 0x24abb074b515) (br 112 (k 4 6 0x94924993241c4f25ca929511e97a864d9af17) (k 7 15 0x1072365212e811766a88a0acb041c9958a7a4a62643cad162c4a5224b088938a06421628b204a5224aca65298688123ca50c662a643cc456641d112c52add1666b92ab91961273151e448cb4d95a8b1123e98a56a045b95a959182b5372f35c99c9448449544191634545b2d118a8658f64ca228b52839a560ec9))) (br 101 (br 92 (k 5 7 0x264499361eca51b61ac90734686b4cacc4789e3f889a352e23566d1) (k 8 15 0x44d2729422d32574a19ca523cc844d5ae3e87724c8f29c8b7f846a2485a654ab3053a048b6b88591a88ce54b171256ba4e7f9130938aa469fc85160e6ff246458e6d71623ca6c4c8daa58687722c47b5c631169b8bb242ba9fa42d7156b235eda26489a25fe1dc4141c8948839cbc5526ca526b1364af4b39428fa7a4a4499e4899086ba2ca725c9b24e2e1175892735115711d4a4a72a50a5aca6529868a521631a6566dd11e1cd4308b9392f234d8b31668aaac971564b8fe7d1ba9b8988ad8c6ed0d131164d94f2309eb37f892d158d24b510ae2c666afa0f3916290a2b890971cd134da1646b249d88b93a268591a4da254ad107d8993610250ca479324994164251455282914161a8b888a447d3fd66c5)) (br 85 (k 6 14 0x2f5176b95a1ae8911a33a947d59b546b9fe2b64e31897a8659b54ad115709670795929234e126aa3a7244a52ac8ba52b543cab62685b44889ae1247970932c5) (br 73 (k 4 6 0x44ca137447942d50fa5293648972b3) (k 7 15 0x116c92e4bd344dd1c27f9365b88b6bc2c52a2289a0e56894933454bc3d8992251685bfc2ca52448f238a167d11228a2e226723c90b4ca95aa2b63ca4297a3c9719d075c92f41cd55e894a340fd07358ba3c9270e645a362614a8d156461e4413448985b54b96b87fb5511264a52442ab5c9b6e98ab3))))))
(br 75
(br 90
(br 101
(br 130 (k 6 13 0x21a3fb0c9b2842648d59a1a8bae4032599f652ac8b24488d5c93652b448994abd0b342c59d8c4699d72d5) (br 137 (k 6 12 0x1228125244a349ca92a50d13994535d0225ab3478534bcd7362a0d15218690d41e2ac905d469363fae4688c9868fe47956bd1022e97a52932dd0dd435024d52b2b566324d749c40a3516c5) (br 53 (k 6 14 0x31424e7791a761dce6a1c342357239846a16388b939d452719daa26521629ba0e6c52ad22b30598a63988633a5a8d0e67f49d72276c912d46a4eb952b44324dd225669994a8b) (br 46 (k 6 14 0x4fd494d424ab9525024c925455926a9bb211dca29565465f171ae4b515649aa6ea2cbd08b137172ccbd649bb3d) (k 8 15 0x166a8ac696c9c5ba9486a2e369666e97ac321a62b5c2ccaa9f98a96ae42cd72388b32f53217a8aa645e9172535592688b9144408fa36b258a6e8529ae5c90c8b0c56ba4e5294c435729394a36916932ccc3278411937517294b54618aa458351dc4f47c8b6a98a99216919169fce41223f272dc9b1bb0b29c29986cf0b924b0d64a52c50b8994a4b917a59b24d1314dd1286ed0d2b48c4d90d2f4dd21bb6bd88939d44529ae4dcfc9da5291a16958e6bdcb44da2c6721)))))
(br 97
(br 112 (k 3 4 0x374af20e92af517) (k 6 15 0x2550d136959339292f224b935c3b4c89b4ee863d8991ee2226c7b2560e22d6ec92f44d87b22d32254bd83a2223c9b5bb74cf))
(br 85 (k 6 14 0x1722dcad4452f58c56acc9fd0d079589ca52449c494b147f2a645adc4e5293aab626d122685b3c449265395a388c65b838b5c992a29fae56611633accbd85b5415a8aa0ed120e679329f2f626e1) (br 137 (k 6 11 0x649ba434733fda23251f5eadc8397aa704db24d79798a688712343d12f9aa5a8ab24bd35e0e1fe97a0ec910764a529c9224cb14dd56acc41ca707d248e640add927090d4859e93) (br 77 (k 6 14 0x90a5f232e92a35b247fa1c1926b2250a47ae44397248b141750547a0ebd35cdd1112dd926b9bb0b) (br 73 (br 103 (k 0 0 0x0) (k 5 15 0x29c9f015916d52be5646a1642c8d3e8a1264897f92226ad541c1adaa8d42d722e58a6eaccb7)) (br 61 (k 2 3 0xd72dccf) (br 89 (k 8 15 0xb93542e65ea1ccc5c84b6b84792d83578b92f4d724ed1316474b1211adaa839074be662733341c973b10e989fe3fe461af3347c6b9389929c6b4698a8b0992043591ec9578614cc64a9dfe4881bd055389a399114fd2d35a35275c844b557a4ec8f14543ab6479232714eff11ab96885c95e7fb258a354bd315bb2b0871aca73248957895aaf21254877f9222a257a7ed55c857b557a1439e8ee44b55ae629bb0b) (k 3 4 0x6bd5c5795b6ba3cb7)))))))))
(br 138
(k 7 14 0x1664d9b689b44d733cc53843258f45d864d8dd598c314a468e640b25b670d144d8ad598c92f4dd2ddb62dd870d13348d666194e26b2f13eb74e626ff1625e96e0da53a64812144c8f24090a1849329d1ac92844caf48ca46c559b54528c36297a6a9c2ab)
(br 144
(br 106 (k 6 15 0xa723cd72dca688b53a8e1ae5615d45e7a8cd5d2b23c38d0e16b31ec9124c95926ab246959471ad664996edb) (k 5 9 0xab36e5e2f56e83859cacdb92b448396e36d7a8694ac90c324cdb5ba0edd))
(br 150
(k 7 12 0x61913558ad599b61645e95a34a5291308b914558b150d264ad3c8b717247acc5e962db42b4423cff2e55a928db5e94a8687f972ad226919b70d294f2c912b59835c4d4733ca74d93b22d2b61899444b76db748593ee1)
(br 156 (k 7 13 0x2ccdb0b36e9ab75186899b636e6636ef75d1ae5c881628d5315a2709e4689b6598c518ad1384f23d18a6a859b14ad2e4d11b655b54e13c924619666d8c52e4d10b9284c5599b6d5384f25510e359b62e4c51668997262912d1384f2611ba6a8d52e46ea4a6a98ad1384f26d0bd0d695a26c5374d75985eb54cf35e1655858b44d52ddb685) (br 72 (br 174 (k 4 7 0x2b45b95ac5384bd374d5) (br 180 (k 4 7 0xd1384dd1b641b5482a1a6d9c26e9ab45) (br 186 (k 4 8 0xbd2e4c5374d521a569625c9ba6a9c345) (br 192 (k 4 8 0x6899ebd2e4c5374d51c26e9ab45) (br 204 (k 5 8 0x3445c887b726a869ba6ae94869726a954869aa6d1c26e9ab45) (k 6 15 0x344b9314d53746d9564367c859b77b2166da14629726ad2c869ba6a8d52e6966d1257fa1a5c9aa552164350a434d536c9c2b5a2679b66e9c26ad1486972629ba6a886b44db374e13568ba5)))))) (k 5 10 0x95a264fa1ab30c933e269b1664fc2cab125649625bb6ce1)))))))
(br 72
(br 87
(br 106
(k 7 12 0x20ca735c18a5395a6b96f1345845b14b72e61a2e53e930cf0fa6b2b23697b13688b94a8b722d42344952f449a2dae2f616ab1155b87d254a12e4b124dae2e4b153cbe958234cc5ca6658cac53173134783fae4d6db)
(br 110
(k 6 14 0x8b568ce4cb0c9b36c8b91718ec2459668993630db6154b3629ae5ea3c25495accbd61847936ad4bd116d8529c2ad265a262bfc4d9b6166bd17ab535c9cb45330d)
(br 112 (k 6 14 0x4a50d2255a4c92b2ad060bd95c548948d6750d1e2b4d12f60e1a28292aad4348d53b0c9b35c4f9ae6897b0b) (br 104 (br 131 (k 5 10 0x135565054b421461465672928a652528f25a3291f61232b90bd89986ab) (br 91 (k 5 9 0x11308989a6d2342c4e5ae17a9e9591e4db6c4ad4347906c3) (br 146 (br 85 (k 2 3 0x8a9868f) (k 6 15 0x96a325a906874be5699a16908d7828f2b310b5990691a6c45447d2e5652e8699af6b58962d88f458f6295052f532c3)) (br 76 (k 3 5 0x33d5b152f44565f05) (k 6 15 0x4168a7fa1ab342c9b0a51b4bda58b54b55a2b62a2ccc32ae4e11eb336d0b2f0b93fd454550d36d5a15b454358a0727fa1aad528a542ab22b4b594886a2a6dab57a56ceb39))))) (k 4 9 0x44d054a566ad1c44a4b0ce566852e4d7)))))
(br 106 (k 7 15 0x112a733c9910d5393e67a4c2e84c94a774ae1a07fb18e289544995e9a221a4697a990d644ab4a50c62264eb1458a129486ac56e14b5f33c99ce46bca4895384cc849483c9fd27215330d49b2c0c54e2f243a175d22a52df43d27294a3444d9e45a7e83a2aad68841d15ae8fad1908a522e2e35cd132e1a226cb5e91329c8f2e53eab) (br 112 (k 5 11 0x10b1154b51342da26b97aab19e55a2e93041d5a4a542479564dcad164a4ad4a97ac3) (br 110 (k 7 14 0x1c8a22e88f436b24083b86b0d0bac48b2815881aac45d27244bfc810b19c8b30d5eb2c44a144d9964587123c65a6cb327c59b5c65966bd33eb22cc9f204bdb2a64619965ec1c3c932ad12b2ccff61a166799711) (br 94 (k 4 7 0x59a3c1fe2691a16b7227071564d8822ea42cb) (k 8 15 0x25689acc8b0e2c342c42d66ad1663b83ea9d0d226ad408599e44db132144c408a2c4972410f2398827fd951a49459a630d4c886a5a9921a6b44e824844a53591a2b0d45d622352d2c622cb10d235024a91685936d71290e66aa4a723ca828a844cd5153ea1a2dc39acc96c2c16f35568fa44e5a86b2d022e4596e4814e440b43496f45b95a4868a62a1a92ca4545216f5a19ae242432d3154549652a48f36515d4e5bd9aa4a5bd651a2b5072dc8b26c459365bc4d0b82939485454146591615e730d10f2d52486a254ad1))))))
(br 90
(br 97
(br 112
(k 7 14 0x20ead15aa126c41d5a50a3c929bb292ac5c992264dd1347d234f241d230b2dd2a92b399292b4993251641d5e4d6929525e3d892c8d153751e48ccfa188f22dae22a6ba2d434dc5c4e4615751583a4abd)
(br 110 (k 7 13 0x4a4ad4445d28a142cb26c957f8b190f5d0fea2ce65219683a2d032b1ae658d70e2c7b2d1626d2b1720e65a8a11e9b24ca1948a1295024ac846594a2964da572f32e6a949ad4a535296730d1298895a21a7f91f271fe479c4c526d321eccb14a4ca226715a8b40acc4c4a54bc4dd0d320fe44a3c3fa6c4cc35296592926e0ebd) (br 94 (k 0 0 0x0) (br 92 (k 6 9 0xc9132a793664c3467c5c19c8d6593213c732651e4d855234a520e9b1327364acc1e45526c3d9127f6499e95) (br 100 (br 89 (k 6 13 0x12d49495a969d9963169b4eccb3393b1ed5e225168f0f66591619d264692a41d5e81136a5a76958e23d91e6592b9283599667a1c3445936ff10e164712246b256c54c84f1ad4a1ad2a73) (br 74 (k 5 10 0xda8f35c9b1ec368f68b2244ae5e6ba4a88c54730e707) (br 64 (k 5 9 0x1150ba990c24bd1650e2ead41c45d772dc894c96283b2cd7) (k 6 15 0xad35ccb132c291749d5a52d2717c894d85f1b58a26423d31959968fade869fead15a7fa1a469129b21ac58a9ae1274d91acb4454a8b)))) (k 6 10 0x58a651108149942ad1324a43ea5b2145a2e33c51163234561a2c4a116448502793688f2347302f47a6566cb12d90a2e2661ad7))))))
(br 101
(br 104 (k 7 15 0x674b4ff23c46ab42347f22a737fa9c93a5e4ed1f42d15374e6222dd4fe862931589845bfc3cc352991a6c514ce45a7e496a21ad132c48526c191514b51e4f1668b09ec7916858a67223c47a732744c46b54ab3fd124ed13112ab516923fd0d086188ce8f11e2a91aa722c50ce689a6d92a5093a3caa23e1611e3d9cd1a1133f8969ccee50d1333a348f5595b48c7f4d95ab9) (br 110 (k 7 13 0x4597a86a84b325e990e211e9929ca11561a29c995e89959bfc44d0b499664794e7d1163c88f22d171e542868a1584775988117a8ba3d0d1dd6211686a3d1706339a163d916b34cb5c23e1a8b94e4986aa1a9ca149323c99598995e9392249908990add16a503c8571fd32778691313f589fc2e99d7a21a90c8c9594e7344d169b) (br 98 (k 7 13 0x20e91d742e5135594e8d1f52d22a4c55b48d151b5fe2aca76b895a65232848f1b57212bb8cc449c5523139525625c9b5370d11548e568683997d2344d071626d4d9ae8b14e4593624c8f1b49b4cd235cc5c5681dd4742d3242d1e539cdfe0ba792ac8526423532479cc4352d485134999d72b3) (br 94 (k 6 9 0x284591c445ca422e268914e45ac43f91699226ab1217f94e5293629c9ea4a8abfc7fa05292e88f21a2aa949b14e44a2e26c9) (br 92 (k 6 13 0x2949913256c349b04c9dcab86b54264ad49a2e55a045081f526478ee39954508ab479e52d9386acf49f9f52d8586b1dc8f2ad1a1548f0a12ab54ceb3) (k 8 15 0x3fc2848f234ab264e6b3113235668596226ab35c54222539409f4225664ca9455942d70a53c9ae2e9633f11a08b235fe991e5299e8a1204fa265ae4f49952c8429ca51258d408f222c6e48533d4a56a067244c79164a55083f8b424cb37f90422dff311172719e2cc8b7f95489a46d708b2a87938a953294c344c9565391624e8591b3952c5c458ce14f0d13d1dd4e4ca2c08295c3532b33990d0e645912b315459a1aa72c4ad7f83fe5a92acd1724f0d1fcb71134588b1851aa708b4354e8f2c5ae24c26493235aa479feb308d067389b51e4cc341dd26434aa1fe591051a8b528959cd130a5454e63f92314f13459151ecc70d098a528694f2345c5d36c9))))))
(br 85
(br 112 (k 7 14 0xc54b422c9b2966a9692d8ab449aa2a952f45890e8982be6649a27074592a20b0725b3f2949cc55a220e47b457250c9344c53d8d9e14a47b44ad29c7722daa4552d3557b2b12b679ae494ad415a26a97b0b) (br 98 (k 6 11 0x26c8d9ca52ad495112dc23446963394a6270703fc1c99445722f8e685889927074450b57b3c26626d7) (br 94 (k 5 10 0xa1a953f4556e2ce4a2bdaa44c4319c89abd4f83b4411257962d589a16d7) (br 107 (k 5 8 0xd50a55b8d12bc8b6ac4c9b16211652b548f14a3d8e6b768c2c89a5a3395e0f257b5616b9) (br 103 (k 5 10 0xd124c893994ed5294599265452d898e63fae42cd72459252b5a293c2c6aa16af) (br 92 (k 6 9 0x13f95c4488c2d1321689ab4a2a2659c1c4f95e1ccaf1dc9f95843127a1a76790d62f8ee7344d6634423c873c886b32be16d5) (k 7 15 0x1ac7922d66a51671314a9920eb12b4af2761cc8b938c61cdfe09b59a2b270b74fe66a1a0eaf27e59bfc438ba2bcd640a0a20505224b2a5958a545444a2a5295ed500ee6aa1b1a713e8b12965aae96e5452d46c1c1ac7f438fa4dab6261255994b2724a52bfc4dabe16d1)))))))
(br 89
(br 106
(br 133 (k 7 15 0x9911e671ccbf8ee8b135b69ba93b3aada76164c90dd9e8da99a2a944486f21c8b1dd972253261d5122c77225421128b53b5c9c9922250e1d49359cf22848b24ca790bfc4f6428293d1cc49df56d1b6a22249323c3ea84f24f47d2347924e7eb9242828b915d2054752e7a790cd051ac5e0fa369ac5ca1c3a2649329c95ab68f208a5688308ea792fe6b4155aaf) (br 137 (k 7 14 0x56d2b1cc52a2caf116478a3a730d484f695a5e25267a77451923d14ed74be6a52d7b56d2b4bc4aeea83a5f35af9543da5635a5e14e4991eb0a77451a2648f4d74be6a6314752e1a90a561169db252915a899a9c424e56ad8aba8a97cac3b1ed5bb1883a9c9345887073959055e8d057b5d45a5835c3567346b61cc90abe7743) (br 145 (k 6 10 0x13b1ed2b1aca5ab69d86656c9335cf62649f1549335abc1edae7f93c6b8e21ee4e3199c989fe38a4e8b) (br 157 (k 5 9 0x5793d45d4a7fa34aea73430a53599e8fc9cae9279ecd447b063ca7a8292765c9fdcd5b97a0f33) (br 161 (k 7 14 0x12735f2683a634b28a9c8a2d7464d31a2aa29fce5fe2c6399fe8d5c88b9fe55121c99ba79938d1264649325ca1c21c961709482cbd210a62f8de49a66790933c8cf439eca2a96ae8e69c9725051145e4e6b57cad5b) (k 8 15 0x1ad1a9aaf693a2c25eaf9a89aa2f15a89359881eebe8d25f357f851672c9945ae8e68d5c8446b2bfac690d4464ab2a8d05395155793cac938266872f66a88a0a90c9c93aa245afe97bfc57c7346a4eb995af753097ccc8b8d688a5297a8eaf9385665697882af46d6c57a6aafa62a889932447d0f332668b2b264ac67308b43ac67d25664abd299393125ead857a368b2b14556e57275c9350e657a352760daf4b))))))
(br 110 (k 5 8 0x17a8598a99159205a25299e6bc443a9023099ead) (br 98 (k 7 15 0x578674ec3b5c8e30744424c8d5790e3cab44457239a2645a6489a1a7f88acac991323ea5a850fa479367fab65e10b4c91e33ae49b136af26685bfd3115e939fead9288aa352d2b62225ab94a53b44d254560ec90858f290a0a8f27d5e4d9117f89f1027fab626d1) (br 94 (k 5 9 0x9b21a98a52264d77fc95390af495929484dcbd12345255392f29d3b9ca3d07) (br 107 (k 5 8 0x44507115132bec2d33928ff27b0b888992bca526e0ec9) (br 103 (k 5 9 0x2623468a1dabc731921930739c4c85902a515a4594e528ad495930d0994691126616b9) (br 92 (k 6 11 0x9b27c8dac90b93a8b2524685c4446c1c9a84da3c438d6af0fa4295e7b19e4a11b254c8a595e8d26d231fe9395f0b888a5a349b4960e4961ac9) (k 8 15 0xad0eaaf10b8887542d5aff1ac8922c4350b57a9c205074fc4c92a0a978c2889129b2263fc814a4291855a4494e8d09cbfd459293923d4583a22446b24e511a4a9408da2cd55e48d2b869fe3fd2726cad0d189a7699cb426e2693a86a589b2667626d439594349d5b0d10e40a2e44d2747cd65e3fd311217f94a57c2c50d0b578a2a875d29dfe4cc934b5512bd1522ca5d6e4f2b15b42d3329dff23928a54a53114a85d144b49585a2aff88847a52469369ea2b132bca54c60ec9))))))))
(br 77 (k 7 14 0x22657b24484951ec8912a86ab621a4acbe2a3d91283c4d92b711589a0ebd0c57f92358d432e55e1feb72954e22a1175b7f9151ec89514e652ade26d109da52d15b97a08b1cd6ebd252358e656b4626dd07755c9522d6e1296897b2322e4a34622d7) (k 7 15 0x6e8c95154a35525247397fa9c0ad4e48d1e48eb6af14e3bb3c5bc7c5396e57911b18a72dcdd99b5c434814d4c927e2613f135c92a3550b216b95390b708434af64933133fc224c989a9c89a84e15b94322b0713ee116f0b6287095e2dd3f136e92b1aa4295a64a7c838a76ac843dab6282d595c359e93))))))
(br 138
(br 109 (k 7 12 0x2961a55c4c82a1ad75b905224a559b4444cb368962c324a13256a9b132cd257f956bd0b326dfe534ff5689aab49b5b499868ad2da6bc3459bfe4a88b2414a5e93313688d14782350d8991ec9102b7568c9234bd6b9191848f3248523226926a515a378a3d446930a3249a344692735081344c29aaf566d5) (br 85 (k 6 11 0x83a26c50a56890ab710723da2bd162295a24cb5449a26a5a7683b3c9b1aaa117a68b5c6897a4458ac3) (br 97 (k 7 13 0x16353e56b5a46a5a26d1374629a26eb8489a423846eb249ca4a3865ed1206560d62f9032b20ca725707c7856cae2e132d1324dd59d14648205925e9a2ad2665e266724ae4a4ad6e1332f4e4c30d08b2ce26ff) (br 77 (k 5 12 0x9cc35613fc648a0c353956a9a25ec9344bd5bafa8391e2dd2f4e5fe346c313) (br 89 (k 7 15 0x1acc18f644ccccf24e23e675b2f24d527688d73749aa2ed5586674b1ae4e54d4be263560f3b226b98d12f4c5ad89cc4cd7a58d54e677230c53768a099678d653d949f48c29c6b6495a6893948d325e8611e5421f14e1328cb3ca7b2a4699e2c29d0e82983358f241e66736a864ab24c8d13cb553918a68b16ad4961a2046aa8a908f242b25050f282b149da4ed12551f2b) (k 5 9 0x1aa4a93ea4a427f8b186b144ad164f8b74be1ac9))))))
(br 144
(br 66
(k 7 14 0x22c9b105a2a62314c97fa4f2b24f631a2d1aba8ba4b4b0d543647431432babccadaa5e65f3b0b92ba68acdaa2f4dd8396e41c994dc4c3fd296899e14b252f59229cd71179e9a28c9579591ea1acc46a4dab0b0a523c934ad1308f68a2eb36aa5e1a2a5284b12e4bd3556e92b6c2e5aa44dae5e9b6ab)
(br 54
(k 6 14 0x14da59329ca4f2f09fa65a3251ae28a9ca9693cac52b445365693c656649868ace2644d2b559132cc68d74b996695d2c59ce5b6d512b52d3959936559292ad8707)
(br 42
(k 7 13 0x629f4a54348d20edd0db6a93283d2c838f64c8b336d0b6ad745c881629a3390f64c889a56b342dab270dd234bd5ba4a2f45e95d494d195a46b344c4697a5cb6c5c94a936a91330e0e21a4697ad530d3261)
(br 36
(k 7 11 0x234c90933e91a26b54dd0b36a93248cdd83d2c235aa6e9a339068acc6ba9f0b2adaa6ec9c6d8bd314dd5ba4a324bd495053760e11a5092ab323268c4c932ac3a9024697adb6a82350746566499b655b553261)
(br 24 (k 7 15 0x13b35d2b26cab36c6b9261175d21717345665592b44cb36db5406152ee68c9a24152f95acdaa1670ba19362565eacd736d987251ba468dd2548dae8dd938bd314a55f54d3248d374c2b712359936345564a4812ad8707) (br 18 (k 6 11 0x125264d50bd5b8bd838b92f5aa9293261046accdb2adaa4c8b330cab838a3acd432acdb30e4b5d1322569da16b344cdb2adaa2ccab83d2c8595622eb344cab6a86aa5647acc832ad4330e4a2ae5f27) (br 12 (k 7 14 0xb33e89ad529486b145b9aa83b74868c9a6a7a5e8b76e83e85a6e97ad54e4829bb071b725266ba610c95e905a6ada4967a868c517ad5ae859a8695a262cd2655b552f4964e21ad52f4c59c86db55bb750c25292f2dc71629bb2d) (br 48 (br 150 (k 3 7 0x16141d4d1c52f49499) (k 7 15 0x374db119344aeaf268cad6622e68ace46346262952655846b24b92f5b6d502f616d5599264d956344bd6dc9414ad15e9926291a252c36eadc374bd4a62618ab326e4644d56324bd61c1c11a6b94e86b3daa829723557a99)) (br 147 (k 4 7 0x31444d2b59a1655b54dd) (br 165 (k 5 8 0x22e68b546ac946496268a641bb3589a470710b2acb333daa4c9132ae0f5d) (k 7 15 0x20edd06b4171abab5462a0e929321667d3748d6ad74415aa38932928a3afe9ea86d555d0725725266ba4949996f6c62a1a469ba2665a494993571a1ec46b5499aeedc6ad440fad55c8db2cdba315a339)))))))))))
(br 150
(k 8 14 0x30cdb18b2509495671629bb111ba649730712a5ca4a888ab83d742c4d1225ba828d14a8c936ccf2c4b73854a12a68a3cb76286eac4b915ac916e56b14e1ae9e42525ca1a6d68862ca50d3fdba30dc33913944505959391332f23cb724e262af2b58d4348d6b4ed8630d56344e1324d785c9c346264aa0a1c38149e5e1c2ada685cab67292895414db888c9839321496194a86a64d715d2055a6e94ac92e459a1ac520a6e8ad225923748988b44e13c98411ea2a525cb44d727a97a265297ac9132dd598b92f52f255050b7688d12b4c56e8bd64c4d3617a689af3d4161613659a26ad35c6ba945ea1a8290d528ad414992948f59b445e992dd6d8d736d5685)
(br 156
(br 54 (k 6 12 0xc5344c31a24fccc67a1a6a9724358a7090d4f5a2191aa5c98a708c5688f41325ca1c3318a6e9426b41566415362c505858d555822ae46aa1ad11ae50b75b685) (br 48 (k 6 13 0xc50c5599ac2e5664124c2f4d12e4c559a1cab27b0b4145c97a568ad374d54346f194bd2e5a2db022d4240b3daa6d9ae618b34f55d4347d2b57221a812e58a708478fa5590ad5434dd224c5385a279) (br 42 (br 66 (k 6 13 0x509a292a0a26a8c91ad55c95a5e9ba62acc62a6c2cdaa568ad6897a62c2c529625c88691a5091eb9294b12ddaa354b15e9badb) (k 6 15 0x2b46a95a58b3c59b0c14d1959a166dae40754c9024391647972b336daa3561a35511225bad11664095a68b14e1)) (br 36 (k 6 13 0x234679aaad2c459ae4166992c5aa6eb448696668b1468b840c6d52e4ad15a44972d110e82af435b156613258b54e149867b54b92b4d12f4c5859563545eb75b685) (br 30 (k 6 11 0xb324daa55b3c6d966c32e459b146e98ad13840e2d12e443af4c55993633cb9344c52f616558ad166d50992957a50b75b685) (br 24 (k 6 13 0xd533cc3166b921a59b14e115a62b4458972628b11d4c5689c35d1a216655b54d736cc3374d138456384d139d14314a52b4dd34443af56644d36354ad344bd31616558bd14ad1375b685) (k 8 15 0x8d1a24fccc525664f8c568a1a0f6b342ebb7b1726198a689c221ad53743e98a58972d1386ea1a2b34ecab1c23753d495a2c31c30b1a2dba28cf30cb91bad138468b16ba2b0dd678db2cd861f49f235724358a708dd1aa7d4950d204892e4c5689cc1424cb548c90d5291256b440f28d4647d6aae443af41ac796a9ba68b15661a3134d8d51aab92b4b7344bd316163155608d4357268b542e4a568af45eb75b6850a59a89ab54c556a0a36e9a12689b567a35468bfd296e862acc52aacdb868b12e4195aad115ac5386ba42c9b0bd285aa4798a40acc589aadb0fa56ae4ab15a9e95d315bb611aa6d9c22f4b76ebfc354c559956374b36dc350a19)))))))
(br 109 (k 5 12 0x322b35cb54ad4950d294b114ab714d5753d11e8d6a99127d4f56b245696edd) (br 133 (k 4 8 0x4f54b59b54b72b5251ab05) (br 85 (k 4 7 0x314b744ca541427a9595a2e4fb54d7) (br 77 (k 3 4 0x374c90b76899313) (k 6 15 0x6497267cac9f4349aa1a0fa94a84a51a499344ad2e4c515a62b741e5aa4999e6287392a5e898d6c9958375922358a7318a6b9bb9127e66b3))))))))))))))
  · exact (br 112
(br 137
(br 106 (br 78 (k 6 12 0xab344a52ccbd18ab393d30ec0cd5a2566f249e825052f99c644ad5d5998a5054d4f51968902990aed353db4a324c9a42ce2cca1316a6958fc921253de289aa84bd464523446d20532264d339) (br 186 (k 6 11 0x133395a41b5325e942491326894a5e98445838b128b4493934932910a54483f1a5535de72224a18c87c2866ab385234a32311325297a50869294994890c29512295322963255) (br 204 (k 6 13 0x28513595e56906ea1a97a2e828ea6519135b6899285ba5ece5610bd9ca32b48c4c4a72b09392656a432d24ca3255) (k 8 15 0x244c08c3590c2c092299926991a4c08d3790a544ab3692d230c6498933acaf2b4a324d53d54e725056130230923595e44753d44da5191ba3e97a9ece5165a49cad43d16a49214529841a13d2f4b2bbce450926495a4509a436a3a894643f87030a2d392c939c4ad25a4d2186323113630a5665862962495a53928299a4e95a3a9aa729108cacc9f4c94a5e9844cad44896bbd4590c60461ac8d2302309228b4c9615363261ca5466d255)))) (br 101 (br 78 (k 7 13 0xb729495a66690fa535b930aa49911f49c8fa3b474ad334c9332ac7f54e64549337907f4cd644ad2d4ccd1ab8992cec31917a688d234632549554cd332f17a68aee22d192a4d19a899344a5af63fa9a5739) (k 8 15 0x23b331f49934431532bc9714beb2b493d5352b4d52f4ce32142bd13d9c8b24493286a970e14a89265792669aa5e9ea9b194e77a0a19c912bd132a5ba85e94a8914a99465610c5b69ba4657b39cca2c5b53d2eb4d52a1a1264faa5ba464a9a57396299c2834d4f44cc354a166a92845994245a65ba6295d1549c9128b5ed443fd7a528a5374c52453269452acd4d548a9124dd316d2294912a4ba98b41264d19ca332d)) (br 91 (k 7 13 0x14722c431cca3ace17a5bbf0e6b3aa67f13695956399165ad4f22d6721eac4d98a26c8b0d645a8cb3128c92a559c88e77b2323147f45957270b0cd69ebd94753ecf3314f54ef639ace2f63f1cd165597bc9a565ed2b99ce49a94faea562ccc53442765e9b29f2b2cea7a2ef74d11e628ff1bd7f2328f5985724d472bb5b4d861d1d5353cb34be5757) (k 8 15 0xab33c5351633a5a4e8b655d4d2b16b2d5169588b504b54d9061195e96aa1375860c5ab75359a2c22d2da9a6c22ca1a9aac4592d4d9570d0ee3089d55d9c61d37a8aae4ecad3216a9b0b51cd169593699142ab38cbc19c8322c9d1553249a140fc59264b129516338b3968a12cd3a688dd2f4349569db3868d44a89ac35cb4670ce55e5a9b1272fe5aab0d12852a0d6a3a66b32ad4a0d6a15ea2c559062241f986ab50936225194e49caac996e8b11d444a949959a765ea3))))
(br 145
(br 97
(k 6 13 0xdd13a22d4f4dc509a32b26d1e23cce344f72f19225e4aacd6a5e8f668c945091e5652f5a857a647b4ac44a7a5657a3e2549d2d5ab1ce5e27962b714f33d364dd1ea3)
(br 101
(br 88 (k 6 14 0x13ac084b5a232a7492d498a48a642750d574a1315322cd6445b0eba8bd4b4a544da427522b4b331910aa686520d3a2754d5eaa539) (k 7 15 0x5b976a5bfd271534bb3f4f1523fd4fb4a3249c7f87e2cd4d350ef3f4ae5e1737f957a7cbece0b3449322ccbeb228e4ba6d2753c5497553ed33da59744cad29ca325e8bd2154213244a74bd08919846a55d8c51f4752848905537a9566872a2aca724ea3229e6f4fc37a96ff5d85dbfc875985b5346108e4ba94993749354a8c1339faeb4d4f49ccb54a294a15a61a112a128d7a6e85e94a4553552bf))
(br 81
(br 89 (k 7 13 0x939feb7af68b16cb7a8e67ad69b24a3e86e294dd274874cecebb52c7f8ffb3e5ca9a8e929272fd9733d16b58f61923755e7f90e8b2676b2667bb3e2c6be5e4797ea38892745b1ed5e1b8af51d174d90e51d3526aa98b32f2de4f5b136a399e998af4ccf65da4f37) (br 95 (k 5 12 0x112af53d27ad95ba588e869ec6e9426a97a8b0d52c93786861479429b1174354a509babb) (br 77 (k 6 15 0x2deaf33d472ed8b2de9f977770a155d4b4bcff2b886cb99e5d92ea3d3c57952b5976bddcca795f5b) (k 3 4 0x9f99ebb296509168f))))
(br 77
(br 74 (k 3 5 0x5a952991ecb7) (br 67 (k 2 3 0x31532bb) (br 95 (k 5 8 0x1332f18b25444d51aa7323e8b1329787e294cebb) (k 6 15 0x12f3149f99e7f8a9aaf5b68d1d62c4e9ff734dd3513b2b2e6c588f3f97acc1163393a9fcbd6759054cd14363e8e88ed1b16adcbd674b))))
(br 89 (br 91 (k 5 8 0x9dadaceff49c73099d6d1f7f80feceff23f1693a2d2b) (br 106 (k 5 11 0x284b53462b6b9a2d4b13ede4ccbc22d4b4acbb4c98a0e2935291250afc3ea9a3693ab1) (br 136 (k 6 15 0x4f49babd2d27425f8b49caf4de66d5b2e5d9268f9ec4a93a2bcf66705b2eeaa1ecbf1ba643d8cf95aaa9ba3e8f) (k 7 14 0x3e9ba62a1c7fafcb108b1ed2b52d87c5b3e4395e9397b16a5f9624aa2c5b27abb0b3a578b3fd16969cc5da564ad162cade31a1c9999eaf49d332f03b8de578672f21cbf1168f5289e8da3aa647d3d8284da2ca656a06145a9695a647b3fd2b25)))) (k 5 9 0x832665ea1296c50b5295274f5394c8b5314dd888a52c5aabf))))))
(br 149 (k 8 14 0x33ae63da5e5baac5b9768354c4fe22275aa9cccc3448b222b4d3db368d26a98c3a1d3f53e66cb11d0d7456888f5a89b2dd894c92d99acc2647b9787b23e229996ec30bf37a5671235ace2211262532b3465aa2a25795952e22532227b2dd560e64197e9fdcca7d4c8faba9facc8fad733659116192d15d4352d4f5666598664d1e4b271365f8dd39926998d513d4c6229c8a893b394c8b53264a264896ae24298ce3db7a929052fdaa3727a5793a4e4896a8f66b59865d0e4da4ea7a2c8fa9e97a74a9ae659d45962728f17b2506e4e525c4a658717) (br 97 (k 3 6 0xa985dade6b1f45ca3) (br 101 (br 127 (k 5 8 0xa354d2d0bf499462fd31a9c9c51ae63da7eada9f2f0448676b346a71f) (k 8 15 0x139514ada7b354742c4ab2a49f13c8f2fd2622d3f2752d29e5fdcd4631e49a7cbf2aab5a6292b473fa9849ab68f13d67270875de7eb793e5bc9f63c2fa3abad3c4f91da7a764e96ccc45d46c188f5fea65998b21c4583f4ec9d6799cbc2a622bfad2938d1225662324b2ce8b9114667e9aa1c45a5a2c67e730ce126874ea5bb311d4b6ce9f854a724b4466b4f26b27998991a4a924e591baa6a5a73112688d25484c929a28b88c5894a5e9a2331272ea6288a8e6311268acc2c9a254a4c4e89916519438674b53f3989dd989d93931a7ccea71f)) (k 7 14 0x53d19509131f23e7723edd0dd889aa4c93d5752d7fa2e4952f93afc9395e7fa3e47cceb384497eff08e5fcbc9cc5d3759c93c7daa22d5b1165793a9bc9d1f27e27297e6d5d20d168fbfc8fa2e93aed3249c22eb6ff5bacc5797e5d843ace2e45e6eb3a9e2cd4f7fa8c4953924b7359a9e264c5224dd2fcb38f892a5eb32be4eab))))))
(br 106
(br 137
(br 87
(br 109 (k 3 4 0x1191226eadc9b) (br 85 (k 5 7 0x9126cd118a4d96f390b162a4e5909d6887d5349d50c645093699) (k 7 15 0xea5ba669306d3148f374cf2cd266b0b710d275b062a4e3aa4cd74b0b50cc754996c10d262da0c1227d689690d5274658a5f88f4bd194d443a0ac559a2c21d921ac8b9c8589268b1ae4e17a6b22e322856ea3142648913249d688851a519164fa2f5055a98124e51a45391a321465329b)))
(br 78
(br 140 (k 7 14 0x20b4d4855951495996559374f13d97a462ae6a116628fea526c8708e309f54514a4c99375a6b444d95652b524d527a2ab3410bea9b535267259d5351e6a93bec157772f69eb7a721fa8e82a82272a3cd65f33) (br 154 (k 6 13 0x68962ab05aabb5914a5155a2456512bd2fa589134d5c45ede43eeeea096a6dd24534bd9c8aea8591aca92690ad2fc9b4bd0e318ad3449b2969ac9) (k 7 15 0x26f494e4890fa69324b8a56918db97a3e9cdb4a48b534657a527aa2a3e9ba7295a43970c6a697a5596d61d99a4891225a55b6725247fa9a9787471293a530f6d102448e2d9b4ab6af3ab34992b70a12c9a2204a1346722946ea04a134842d04512a67dc14dd4cb143e94a5052f5c53d4aeb29092124b52349121a6d25052f6497533aaeb2741171a0d5e9327)))
(br 69
(br 204 (br 90 (k 3 4 0x14723b2f4d4b7) (k 7 15 0xea55a2519324bfadea79fe464c92665e266c2192eb2117a6293339089325192332f0c8bd9c89434632aca922c8712f51214a58a1c631d59231050955a960545296322c4b264852c9cc54e5323d17e7face14c3d56d192ad6ba79274d6fe26c871f65e565311f6724917f4be4e3266a5c5052f63216471629b42ca32389a22cd126493261)) (br 195 (k 7 11 0x1234ad2f0aead8ff7b29eb7e5ca3adf892de5f939a795954d695b65ec51a29096634a921c4b344992b70619eada569ba248dd428a55c4da2857b190d225e8718ee227244a32a12dcb10e243ab57a2fd5735) (br 222 (k 7 11 0x4bc52c9c9b097d658a4d9644bd8ab696f790b35b8e24da4e4ca244ce4e9a96ec907d1cca5264c218492e4b0290c642667229531474689127d309311127d4749229452b24b698a991a29ac65212a8892652375) (br 186 (k 7 12 0x344568eac90adb4a24448d3812648c9a24c993211a25094b3917e5596e6297a264c51924c912ad2dc4caf4aa490c92255a5297a49d32629b441469938ad318e21a4993f8ab2fc1fc5552b02204faad8c8810d2d162840a94ad1c4bd0ab5297a893256e610fe139562f87f14656a6cb79c862a84b724ca52acd226d271147144890c9c52b153291) (br 140 (k 5 15 0x68a832f51d3d4dca9a6ea3cad814d495aaf4548490e4c9aac297af27ddbc90c9d33) (k 6 12 0x4c52b25e9ba577b1025e96225f7b5b58944992b70611347524d3234a5e48d2f449475052f64c9c5896b4bd4d2ad12bc84dd35933525e23d893489f5bc85484abad6bfa6eb7e2532c5))))))
(br 186 (br 33 (k 7 14 0xc51127f90649adc659264f946529055ba44314922cc9f2fafa3a9b46d9965e93e59848ab49328cb32f4922243a196ad2f4b32f8b328cbdbe8ad1fcbd3a88717a731841f536659267f1f626d693491291508379a4d1204893256e55) (br 24 (k 6 12 0x8ea84d1294c52b449192529b4156499a98a5b8de26cb7ac85234912910b310e59ab4a5345123489f294ad64864ab63255) (br 15 (k 6 11 0x893245596e629842acc22518a568f4491926d09b2dcc50a6722dcd244a445b94652b12409a2204a117cb3296921fcb71a49b15a91294d144890a848118ad18c89b2dca52b59255) (br 6 (k 6 12 0x993244cc843256e318fe9a98a610a5308944c98a3d1248ca6a629b42b532629195097a64899464c93083f98a30a6456a2519324a5cc82056e8c97ea13446499e68ab4a5316d246499324d12964255) (k 8 15 0x294ab192b714a408a14499226a90a86322058a4c9844c9422b4c5264c2251195094a569026485f26c754c8f45698a4c92426cb73167214867ab4a5348b726d124ca44136a52ccab2f8c9314924d4c5be8ea6d14268922284d14147da66409a369624d21465b9665290269ac8452ccbf087534699a96e30ab421d5a91344a5449990ad50afaa9a5e24461a0a0b2720b6d1426795a5994ac54c92729b352dd92284c50daa50da6493268941ccad230ab63255))))) (k 6 12 0x1394ad2f15a599924994b7b25691af797256bde24a0a565067254e5ec51394392f3186896339525564e59f350bebe8a50e8924bd431909b1fc93244ea24ca5b891982956b7)))))
(br 87
(k 6 13 0x62acd4f2664997e52d3756cda869314fa6be668ccad672703ea33275992641a6ca33fc16d1e5f80f72751d6d4b598bf02f9393a2bab28e9374759e7fa8d3695c8c4cdfedb)
(br 127
(br 109 (k 5 9 0x15b52ca5afc28d3a5ad253eea23ed6b60d2fc392f4e6971f093ada96b38b7d4ca37dcfc6297f33) (br 153 (k 6 13 0x2f4b12fe6a1ec9d9398a22d6e2c4b7419354fcb751bec9323ea78692649d4fd8a292c54d57ebb1921ecc54d4b74eb0e13afb5ac862de7e2b7272dd16b3) (br 125 (k 7 15 0x5ed3926a9d16641e1c9cd2c15343c95314d5a39e8a9a1eb2a5898acc835ad622a659cc60a273191773551cfc21e7e5cdb364d7b27e286a24edad665ed0d527062eab5a4a550d28caa35726a9d22c3b9773f51c9c5e89cd5d27176d5cfd464f5394d5275f8bd60d6323) (k 7 13 0xa7a6ca5c7c8fa5ebba7e39893a6ab527ca531482ac52651849d7e5696262a6421ab63fa3ebd16e939d44657e51d3646cb24e8f94613258b2c9b3144f53215dbcd5d4ba6afe46bb13d4e44da2c58cfd322b68fa6cb7293273a85da8d1f56c45afe9ab3))))
(br 147 (br 153 (br 78 (k 6 10 0xa134499126219464d5f6558fe31a1c32e3e32d1e7d91f23d2517d7e6285596566a50bb3ed124c8bd1468905949566ba3ef5691) (k 7 15 0x167596a469225193244493232cb312651873224cb5995f5a51160576551665587c3d9265d87359956310f64993e51956434384667ab68a35695445afa6d08e5b8aa8552843b1e38a43595a438a42249029bd243eeb2d4a929948dd407b224aa429323ec8f64a33750f6499465590d0e4bc42dd54bbd099464c92924ca3264a2c5590d0e2b499525193249099259a2d4b99)) (br 125 (br 145 (k 5 9 0x8f0fc9f4fc5ad4f4d94b3d0bd51d644f2ae8c87b3f89d488e652afcb1) (br 89 (k 6 8 0x5e9fa0a23d461ecab5fa6c4c956a523e47cae5d94b2ec3e5cd830dc6d2189aa0b5b2ee7e1bd1687) (k 7 15 0x4fc911368b5449f916873242fc9b3d86610f51192449329d1373fb59192dc875588b956a526e9121f6614a8c9369d32432c9fb58f64da1ee6a334a439920ad294bb2a9365ba7f6b0ccab22d4653027c4f65d1f4151743936a3b998c45d0d576ea29487cc88f0fc9f2fd1621ea383))) (k 8 13 0x8b132444a0a3b93438ea55a0a932422651f4e9495667e2fd16a32b2a4b2e265595263f5313a45a7eb326ead9614852f13e50a1a22d1759976bf07e1ed7e45d1e67a8d361669b398add24c911ec98be509169911ea7b3d4a0f73756c4c97a8bb2c4be1a62aed232317e6e95a1ecb7275562229aa0ab9905d1a4d9616ebb0e629b2ea6232cf11f5f2fc9ea6a52e2e47d59b5890a6d1daedd443a7a9097e52a335117e58a3a242994660a3462292cfc344894653652a75672b))) (k 8 15 0x8fccc99a2edb266a8a7e2a29a98ab34ce2f2b0a6a8f8799917a98bf599464cd17cc99129b5936d3d28e7e4f4a354cb34ebec45db647d374bf065983266a5b8a12658b1f999172cd3518b332de564f48709b959668fa825d66e31aa38326aa396e26cb79ba8c2eab0d657910ec99a86da24a53256e5649962ccdf617e51a5e6da4236ef69b0ba5f869295b6c5112284895e8dba6992b719f3591c74265259faea28e2e314cb16b5157e9630e992a33f2d42a641e1d362ce6a62c5cb79584e62ec514accade662a21b717399512fd05598db419462a641caca8aa71f20a67cfeda9b166a9ab2bc94ba491d302a564cd48b951398c641a6e7f26ec3a56b70a55bccdf731)))))
(br 110
(br 136
(k 8 13 0x146fb16e62c8c2574f4d8634156e9ab0c6196651a662f6a8a6c50932c52de4621d5f4cc43b15351493266ac32de3f1d0c54d6569984daa631a6e99d7cb74d5f6314714d4b730e3f311328ba0a2ac5596f5332c4fcbf4d89948acc26566af958992dd05618b31325b90e8bb2ca9cde462eac3664baa6a5cd374acb361a74af99c9c2d4bf499466d986598619671f18a93946c5afd4f99829295414a35ba6a36d8b331314e6be62aa29acfdf6ff)
(br 156
(br 130 (k 7 14 0x56cc55951457cccc30fa98a8a4d4bd348b20519ab0a5eab4851648c8b2a34886d164b3a5657af5324d49aabc9d2635154c4c53ca928ccb2de6a2de622b7352de6654cc34ce5e3ee7eff09b31662a79964d58717) (br 154 (k 6 14 0x2b55667c4c28d56afbfc08b4cd4656a44612d6264cdfe232a31a4ad6185195a8b123514fd4216a99c4cff54af545) (br 172 (k 6 13 0x5957d1150d0da86a6c2d54f30ea2bd07f9fc9b2f53256d7c8697ab713248a8a57b141165ead46d5d532449223ed674352ba8a7e5d0da57cc52dd7a690da868a8aa71330d7b41) (br 160 (br 162 (k 2 2 0x274af) (k 6 15 0x36c869195e8d6af591d497d1c90d2897b464ba17ba9348913a9514677a6f4fb130b789b0c89ddc6f553899f74f)) (k 6 11 0x48d33122264b5b2c4ca39ff816846911989b0c8bd3c57efa12f4ca577da8cc45962615596c4d4b97a3e95a2f89)))))
(br 101
(br 130 (k 5 10 0xad524594bc7f89b3feea97aa24eaa56109b21575585164ea6454932d1) (br 142 (k 7 14 0x1f68ba1d5a8918426d5a69164448ba2cad4c50ad3488544a92a112256af2d114155a2e5e45696d215e85d4fc8a1b690a26674fcd2a913639839923674ad4921e5a23ea3c8d5b52d339f856a1cbf28d1699) (br 154 (k 5 10 0x2b29115a38a8579525191222a8d215626a92c25aa5eff152a4cc4569360bda5c9d31a4af275) (br 58 (k 3 5 0x136911f531112bd) (br 160 (br 152 (k 2 3 0x9fc9d2f) (k 6 15 0x226aca9e9121c43a6c47d2f25e62c9d595dd4f488e63484ec9d1943887244faa292f4b5454d9270fa48a7427d4b91a4e99a2c48cb62699)) (k 7 14 0x15193a9f474f53345d2f3fc5493331044dd5994bd3f5464e546269886d1c4892b5424bc98cfc1fc937fa8e8bac28b10e4bdfe9d4cd64a8a623fc7d21c4b6269b4c57b7124e89895a5a97c9ca3a5e96c4c7fa2e97cc57b65))))))
(br 151 (br 149 (k 5 11 0xd12d424b0d19039c4c9121cc3a88a15793a9fa6464c732a24edee269fa3eb7) (br 109 (k 6 12 0x2452d27430a1a9eabd32264753e8992b6662b4b761c4c3155159c754c946ff0bdaaf4130e26b6a668ec8d17) (br 137 (k 6 11 0x57a8cc324c112ad3251930682add860ea318e682add2646489519ac30cb53446895464cb49da989986941192c3344b5192b71a25aab66a9b0e654d32569534d6de93854ab256cd666ab) (br 145 (k 6 15 0xb33daf6a5c742ccf6a5bfd27127ada3aa7a6e9b0466b667a8cb72b43f26536b996652e3e9bb0c2d63a61992bb) (k 4 5 0x5ba331f1fe274af93accbb))))) (k 7 14 0x26d5328cb31354158649c83d1b0659a8ea98c32ce5623a9aa0aaf99bec146bd2663a146af565219389961c8c3a8a2a63414c94753d7a2569953eb263ea61b6bd2663a26e93a5a95a8eaf53e4613a992a60b13051bed6b56cc344e6659d5b0eb13918fb93a7eff)))))
(br 100
(br 136
(k 7 15 0x2fc9396eb314216a52c9caf5b51d59cac8f8a8c7cb723e579632795b0c9985fcd4a927459d3d99a2ec1a96afa292547c58cad86152ad1866d98828d525bccc98a673f7f9371672b087265523188718e6a5bcce3afb16d7d85d93d4bd37515b44bd377b18c7f2de3a4bca896f4f6184d97f4f17ebb2cc8ecde4f2309b2563a152ad619337f8ad1b662db)
(br 146
(br 145 (k 5 9 0x29450533ac8a69a29d434b5b6896a7a9fa6c7f4654aff050a76b2276da5296ac3) (br 109 (k 4 6 0x2bd1723e9fa66ff08fab4ff4db0d31) (br 149 (k 4 7 0x15e67acc61bec9e8b3a295ea7987171872f) (k 6 15 0x47c51a9e5fbfc59aec28d1957cb352986516da45e6228aada971747eb29988bcc533a9a9a2cc51a66a9a944dcc4c3a393d59541166419473f13fb9987472d6abd4ca0a62c3c7c5bccdfefb))))
(br 151 (br 109 (k 5 11 0x7f95e994cd17186578a557ca6abec350430a6495c5d363fce223d52267133fe32ad) (br 137 (br 149 (k 6 11 0x18b53d6b5cc6188660dbf15c9ed6c93458adab4a52653b7b151276f79f2af9304ca6c86178ae16ec3359472656616a4e8e6992dd2787) (k 7 15 0x51b44ad0a54c96ab315ac302f6d65ac364e1c44395e61ab66a11ea5274ad2f6322cc735ba2c5ecc35691e2b48f8c94d1ccbd5b9ac2b5666ac6891fa7ab4bd2d49d1864b4b52f532479645a97e73a9931041ab5a261aea4796a4cdec5a93ab715e9693b2713a5adb61a5ad4133d4d10d47d4d5696ed129ac32d66a9b)) (k 7 11 0x16f1d11e5fc9ca7bfc15f5b47dfe56e4eb3057c9d453fd6747d673308ea4eb329ebf4c8ff9996ebb046516ad4b63e464b747d665ad4b15b56a6d732a686a6b1f171534992deb6b9ace469bb0c8e91d2be2e1521acfead16a4e8f60fe54d2d5b1f6196e34eb59575aeb2c330eabab6b5d3e46265772b))) (k 8 13 0x9ac8d474f53325654e2e99d148ca3e95a6630ca95b6474f123256db2bafb45d3624652e3ec34ccff1d15359d2ba8a32b68d153e6a2b3515b4b5ab335a59191c52d19ea7a6c3ee9e47b0ef647cfb52d2d2a6671313d1f6549673f91a5a8fa66ff0613ed3630caf045d35f69b4e81d586226fb4da751e0bd7da6d0a5a85519c89a74ff27d1f07526586a14a896954852d50d6888ea629e895ac91f3589d58b0c1574e96a8f3fd1f61c4c7f8abbec3b4ac8b89abc358ad8ae35a8f5789a6d5a1ff132a41ff4d264aa95226359842652a39a1566b7))))
(br 94
(br 156 (k 6 13 0x45c26ccf96854536434c93a418a12644e94154d22388712153258b2d165aca9aaf416d8cb2dd5611625b2cab99c4c26e26af) (br 146 (k 4 5 0x3eca3ccc91a66ff2bd31) (br 91 (k 6 11 0x254899316da44136954151336ccb48d24b494244cdba4a0426d2a82890a6e9b4ac95a674d276264cd2b2ee5e13695c4db6990416ae97c9cff489134094319) (br 101 (br 152 (k 5 9 0x89a67750e210e24b4952ad15154a1422d514b62644dfe8b8ff93a64a9a272f) (br 127 (k 4 7 0x20c589f4a993f4b6466da26991239fa4efb) (k 7 15 0x41867230b191a56431f673116cc93b330992b26946516188aa2653a505354665ac49475052d4d6fe294910e4216829693a990aa96aa6ea4cd555052d4669a28359133792a5194ce5f1329225b3312d43a432344d3244d214155227449265431d))) (k 6 11 0xa92852d22d37132ec5da6644cff6d956246ff1366d95645a5aa5c4cafa6ab42bc831b699cbe268f)))))
(br 90
(br 104 (k 7 14 0x22697adc8e962cb1632512748cb78ead311052a0b5125eab4fd2d2c59632cab24d6e5689fc748ea952d88aa429e93974b1224351138ea0a5892596568599531d516234912332dfe3ec9d2be8a282ab282cb26a54ab62739) (br 84 (k 5 8 0x9689a86a644b5054c962cb196ad15126665cfd2d8ec4539) (br 44 (k 4 7 0x2c5224d98944c9b97a644c90a57ce45895f25) (br 156 (k 5 11 0x16655ab541408ba32cab58959415331326a588ba4ca234513258a2331) (br 76 (k 6 15 0x215664997665a5e8716637122246a224cb34ea5aa4c9c91966998cb2b4b78e97c196878e8952c65a869cc2cd16968b38ea6c4452f95a673108ecfc9d4b6463ecab99bfc22d2d275964365f13) (k 2 2 0x2c511))))))
(br 98
(br 137 (br 101 (k 7 13 0x4148b1165590ea50a52cc9f2b51621aa51f47f2ccad2a8569f47f22c874e845a5ab72cd0a9920a1f4732148f348de4988e9cc7f2147d23b2d2753202f4ca3cab1f54aa904b69b392b45152859d34b6a94a6e257d0fa5995b591f71d4ca443e96b4bc8cead1622f3228339264a94665ab1) (k 8 15 0x29aad15b4f3fc4eaa2578a6a2c992b2c694733d32672be739313748f26a0a6a528828391a54a21a8b27533939cdd43e916599b622c5047eb336ca089d82a66737f0b134932549351166d95705122a52c44b682aca0a999cdac16267cd54d25a999ca144ac9b1ac8b20d5a09d4b533396d9268f0db3ed322ccdb5296212d435334151ca8a5a5895f4d2fa25adb56c167357266459b626c24a2c30a62ab122db2a55a1b6ad174b14750a5449d1ccb30a51cd668b0ce45a5a9b1164eaac2b50d274c258aa6db4ccbc5894a8ea0a1429a9a4b15669a4ad332fe26d3e26c93a789b24dff574c85296282d5e3213556a5aa693b195646da665e1634d09d7d8c299332a4a6b0513a42aae72b7)) (br 109 (k 6 13 0x29454c934cd4b1f15d496628ba6c39bec53535414b165aae888fb54d3f9284fd275b54e5e4bc4cc9492d6c92bee66ff48c157112dd2f348b2126cb267114bd531d) (br 125 (br 156 (k 4 6 0x2dc735cc4ad17c393a4455f45) (br 146 (k 5 13 0x5054551d334fcb148532ff5a45352351dfe95a67192bc8ba8327) (br 101 (k 5 8 0x1211358f858cfe425052d4d4b191bfc4fd575990622eb14864699c9c264a91fd1f99966486471d) (k 7 15 0x16634a951d264b129a4caea0a14cc7535908d64ccb382962b70a9998e62b6462b2a496f3345d374d68a14a4095aa95e42cd0e995245d043a2caf99d6410f33aca926b1579189999afc266674b8e89ab12bc932aca7e1ecb7a4ccc159a6dd49d99c7dff11)))) (k 8 14 0x1314742ce2297a4b272bc9393149caf4e5671724a25b112b5255f911494b71ad66ff09fa5ab37fa2e4be4e57aac46498a9f17529362747d4348fb2f5309f49a7f73116969cc54922b30fa242a54e9522752333938264a98fccc24566245692a59999c9e3a24f7360c266d62c6bb537fb2c4ccb38b9114bd3930e99aa317988cb2ec21db365ccc99acc59c5e3a5789989695a531ecb7559694b5671123a9a93522d2d8292d58a429fb2c88a2f2593cac4c8ad2dc88a663a4bd5b4dcb79389b2b44c94b252dc13a998892f5696f1d2c456e5e9b96e67a2f2759886a645652f4c94288a6a874844c93f8bac44c8acb3230a64a143a429a89958bfc2aa50a66421215293e992ccad1a4a143c759723))))
(br 74
(br 146 (k 2 2 0x12b1ff23) (br 136 (k 5 8 0x2dca90a4ccd1f7f851cdd338ebec6192d6463a30e4f2b0b78ea4f23) (br 151 (k 6 11 0x11f20c2a63a2fe4e7fc8cab23aa2cac02551c64851a4993e852a0a5690a5bc648935a3e15b19214892647f13) (k 7 15 0x89a4658c64992a44dd474acff47d86a992660d535347b30c93998ff30d1d49e4620c6b12d2b1f68fa2c7d88e35a3e9b10abb9529389899bed5324d1355adc8ca8a8e9523ed1311f898617dd34a6c8d6ea3041656919fe89a3eb7618b74d95629a91add4761))))
(br 86
(br 156 (k 7 15 0x14d26ca6986264c90aa506121627a91139a9325894b9514a13b134cb2a9126a88e042669a588a54fcaf30d2d0e4a99aa236d091464992a70e4e8a08e4a926511579415351112d144096244ca9a0a234f1674362777) (k 8 14 0xea82962cb1634d162312bcd4497a44b1a08a213b995e4b1968c49227f2c60a991222a94d32d11a49415e6bac89a4589022dc5354a58a0b7549d2d096c4e9a4be0b5134da496a2230cb33eccb82865a234118705194ea29b13444599f68707e12cbc89e94651f6658af054caa4829624d53747c89cac8990e4cc8c89986b1a6896a6693bed792cd1f658b1316b397b56c9b2ad671332c53e268fa4f332268fcae5e1ff234ce4b19))
(br 130
(k 7 13 0xa91222aa6561132599528509aa94b12a458952b72a6a790a998991f2cc5b9331361a962648595cbc23a672268e9f7514b5525448b4b692296321163e9d47f4c8428fa8b5d4a4cb562cb2562573d4b54b11)
(br 134
(k 6 12 0x1464ae5e514ff658ff928691523f96e6516e510fe54d569a266e2a51f616eff30e461977b273511222aade27410af4b5529c8a949d3ab10a54b5520ca96a96f22967335)
(br 66
(k 7 15 0x16efb45d2b26c26b5b53e5e88a660a94eb1a96a9452ac5654d5964d511959f72709ec44b749df69588ca7aa565d142a54a14a58c94b70291554acb9198353499444b77d85bbee66ff03ed353221ccf0ea43b2c4e8fa9eae296a82991754ccafa69323aadd4b13)
(br 62
(k 7 12 0x515270be1e9131572f4ea6413a4d8da93a951626413b1351632a52a51db39392651d24a8c264ab549275887fa8e4ba5aa949c8b26d4acb1563a851a2d872bd3fa6844d3469c6a7a8e87f23cc325d5229a8926b490e519095391047ab7)
(br 58
(k 7 11 0x650c4510294fd525d0f46113914591b28a9a689b1a4a9be9b44cad2a4a72309533d0a95359607a32cbd321525d1046b5b832aa46188c749c9112c852936cb54828b9d6e6828ed44528aa57986a90a0a9513244b165a4a88c9d329d)
(br 54 (br 136 (k 4 6 0x9905f52aa58957c52d966193791a5727) (br 142 (k 4 7 0x23d523f936992245493628845d2630aa54acb) (br 88 (k 4 7 0x4e5452a52711752b2d2518699) (k 7 15 0x4e5255552d054e24464654b54a998982a49b1fd4a48a65257fa8b4d12d5354a5124a099899864fd337fa4aa560545a6dc43189ec4cc32469ea664f65eff27ac6a5b274954a29e89a95252a84954b4d24a515768b41136479966905b6cb394954a81)))) (br 50 (k 7 15 0x7f0678fa7e2c95eaa91ea911e312272d0619741d54c743f8f42663a550b223254d349a6112796aba4647f2a69a1fc42228a207f52d04ba32d254e54d588cb25e54a966a152cb264a38e844a932705d5253944cd461aa6229d) (br 46 (k 7 15 0x1190a461cb4505894d511939fe898998e954348a231141485323d1190f62649d4196a3a9114d4d5117fa26938a4b3355145792a63a6115207de76823ee323f95258a647b267117f8cb49461a5691c4535938a0a9481232548b3154a5a0a6626166cb23c595e41ec7f65aa465a64a3155c4af254cbe3a9d) (br 42 (k 6 10 0x2232730d2544c1ea229acf41d26a889342247f135331d0c344c7b4ad322c59619661a2459264a9889115064a9d) (k 7 15 0x34a469b190c4510b23494d4d54148cb4269231d23a3d07a0cb5149b4d8c8cb464a292aaa0f5492a63a61024632448891ed52cb136938e2a349424e711fd1254c454a07f52a2579114a98e821c772287723c5f19cc30eea921d4a590c6890ff29ab6c4d2748919554515054a889c5324e46752d9ca651d0518ff1d448b24cc4488c95020835788f0754a71205629d)))))))))))))))))))
  · exact (br 93
(br 112 (k 7 15 0x22ed522e990b497ed51aa50a662e92cccb730c4de22273632cc9cccd996243cda499a65aa17f110995a519599195fb564e5bcac3149ec5cb114b4f51949cd658af4274f2b308d116912c4f2c4ad30d6a84357e8b9361b566d5275323548b2a62226cd75bc8c355115998a58d4e24b0d2a57ea58b329d352fe66ff) (br 106 (br 109 (k 6 11 0x1f4d71924c92bafa6ab32bf331354657e3e96653935465ae5ba3b2313b14d33598ca358fa5694eff) (br 145 (k 7 15 0x1391a4119a79ae569f96686cbc4e8ab3d2b2a4a728cc8422e812ca32bf1164f82b4a5459ae59cec6ba4f1733d02790a545890d5c6749e2e2754ec92a23f8bf4f58948536266b38c8b32fe4e991176b97eb1) (k 8 14 0x14f631af5994f3f082cfd66b1c1c5990db1ae73721a4fe432f2c63988693ea4a72c54d53f265671704fa044fa1a995984bd677339c9c9390749d172c459a0e9913258af4e618a9aa6f179c8bd5b45eb1f27a7893accc54fccc838e6325271e42fd574de4e83a65661665e9cc4ed378bce493d3c59a7e674b09b1064cab446ad221afc4ca9c5e94e531cec65143cd5c9952d664d51d27e662c649a6c49a66bf23227d0d4c87b14d92b3938790e60d88e692c499b2446a660f2b))) (k 7 13 0x1374944fc1d1124a88d145f89941d4e4da74b724a4e96f0d1214356e54a2222e90cce0e3fc7fc449b9ff0743445a1a4fadd92c52c49ba56929368396e41c8c8e234992b762af4ad1ae4da722f50d2adf64ccc33129ccee0e28489254c516eb12449d5845893e6daae2219482a755add)))
(br 125
(k 7 14 0x1c48544af2a4b44c3374459ae4daf46293656b2426d9261a642ccb727d92133a4af264cd49b2924999295a46b76888d3fc9d2c58b1111328cb729426e6a5bac51168911102ad1658b391512daa88d7938fe5bebc2ccad46936a896e433159325)
(br 137
(br 106 (k 7 14 0x90ada994e42090279242c95994655a3427e564ad85575a25261a5acabcac8d2aeb1dfd612572fafa6cb7a9e4ce5eb08a12cc8b24c6baac9b2367228d3d2369216699a0f3b2935f33c38936ab3c84dcec6364cd482a825ac86d86b2c49055053257d592b389595414d6922d747505356493597c9c569365089b204931a2ab3c992b7) (k 7 15 0x1355654147441d12bd2562de1a990854487109baba256ea4845945409613752d2894a5ecd49b26a26cd7b1ade724e44e48952696428896254999cd4b1ade0e0519ace55ad110a5682b59f350cf9ad0467a35050a672a48b2c5136909a25e9ae141568ad4cc345690a4dcd455d5a429332b9789d3fe0ec9))
(br 85
(k 5 12 0x1072232768841d793cb4539265aa6798662cacd7)
(br 97
(k 6 12 0x276568ba4286966dd2f44c9258ba0e5148f45823e571149495a7707599072c82349d40c5c23e2e83ace72273119a89ace57ae122e90a1a113252b51159a0ec9)
(br 149
(br 147 (k 6 11 0x11e516ae796255922e9da0aaca64acb124cdaca5a42c91471e5696a98a6883cd1c87649123262f251056a9326299311) (k 7 15 0x2fd2f6aa2247b877d57c98dcc5165e9ca236322297926ad95babe1c64ab29298a132d523dc28ed2c264c97098b331c2266a39322cb85356a8a58b29cb85356784ea72791658a4ec8126a4db55930726e193514d5aa13264e24371aa9b9adc24e67723))
(br 157 (k 6 9 0x273351aae1314abaaaa4a4b272429aa72ff1a2325c262c1c6b94e598adaceae17a68b84c5928895b84497eb35cc59d6c6a91ed79cc8c28eb36a8e12dcc592a729b) (br 77 (k 6 12 0x2f4d125464a6e2554b9f98c6bab69bc5c22e9ab549d434ffad911494ffc58b593f70a3ad5434ffb99254e52f474ff49e6e29250992d54e525445aeb3) (br 165 (k 6 15 0x24ed53144d68a6bab3394946ba4a9aab72f0d1314e15f8be1c2b34788ea4f5bd1870a22bf56716223635dd1db38c94755953847d6c2f1ac531c2a7a78d51aa86a8daf231c2629925b5ae98c1cff) (br 173 (br 131 (k 0 0 0x0) (br 73 (k 4 7 0x4aafc315fe8b88d132e161d3349e46b3) (k 7 15 0xe1374bd3244fa2ed71a22657a8bafc70aae629119392797a4a9c95d7f91d1ab352345748126b9f55d333d93a4589d61cd6e1222c515751957314d6d58e13fd16385473148bb1ecc2c264cf5596a8569ab3551d0d97c9e46b3))) (k 7 13 0x929ae47a6f273fc4c9130714e9b97e266e149d672309545dae53868b848d3140f72f63d25b9a6f27116ff0c970a6a62c1c158d74de4f2359dac26f8b2fd73459ae49d1135d373fc88c8c9ba476b41d6763)))))))))))
  · exact (br 93
(br 112
(br 101 (k 7 13 0x21539534a9a7a2675352e2e45d3f958cfbe9cc25aa51f482a34dd3997b1f12b3997a8fd844be2e4f8b11e495a8b058fa741f6769a92f17e97ced4b8ba9a67d898fc344be6636aaebe84690a5e9fc53a82d756c2ab3e93cbe1b230991f48b53d4a59a6a29d3a8288b29d7a194bf1323e916a514ebd27646ff) (k 6 15 0xb3194832741cc8d43566328facf20a5aa6ca730c9c93716aa095352e9e8ecbe466192f999564ed33938d77f92f3fe9aa31920f69d2d49b619af110a16498617a9fc8cc327e5eccdaeb7))
(br 110
(k 7 14 0x4ecdb0a76ba3b2312724d361939d192855868a2f458cd541234c98693acb1625ea0a98ce4a2ac29b90e9c93aad039926519612b6c74525737146ab8ea66045aad175166aa097b3332c58e8b3b16246a75af0717a55a8a6589aa3b0732c83ced2721a4ec8cafbedaeb7)
(br 94 (k 5 11 0xff474fb0538fea34bd217f93a3fc9d2361acb2846d9f64ce0e5684f1747fc1596c5) (br 100 (br 91 (k 4 8 0x12f508ee9d214b50ff539f695106cb) (br 131 (k 5 8 0x2d49b4c44ea949bb0c5267665ab6999335a986ff) (br 101 (br 127 (br 125 (k 2 2 0x26583) (k 5 15 0x1cc6360d4d0a319c9b27c7b2348b5290a5393a62863082b35acec295325396b23)) (k 5 8 0x4eea6a509d29a6524f7352d144ed4a132a593c344698a86cc42968b1d)) (k 7 11 0x24e8e9feb310a9191d62a6c98a3a36dfe24e8348d36bf11a98a3a4da9c938b58e9863ed4a1337da5e939ccdba287b2653a4cc5fb6dff1114a8e9337f94e2cd363fd335f9423fe223fcc311797986a54369aa3)))) (k 6 11 0x2665e9a8bf8887324cb329e0eff23e21d5783b0c91a9a2cca730e0e60d71534ab88c74a51321bd4a295353c93e22ea52664227d314744f9f6ff82b2c6da462951d11799c460e10311428a544596d7)))))
(br 147
(br 136 (k 5 7 0x3849b344c907fd2d92cb1029bc8c6491dc38f24bec733) (br 151 (k 6 12 0x26cd721aa28cf2a296e5ea6264ff4fd0d91b2c3fc811cd0d91accab1966b923649c25eb0c30eaa9ea1b3b166659693c8cb53f0f33070de5899a97a68a1b13) (br 171 (k 5 9 0x192fb24cc319e4352d5296258c9ed452d44d922c5134158a5e8b1265bacb) (k 7 15 0x314c911d195926297a6ea1428d0a49282b8992589c43270e316a29fec44f4a3485136497a6ea6486ab4a496299a3a2c4b7265ba1234b655134853d4757a2e2b14758b610ab5c48b4ed4a3aa0a4f46d435622c4996e93d28d135e93f3fd1d64e2489a8a9f8bd316c27f8a2b261b7f))))
(br 81
(br 112 (k 6 13 0x97a6d5b4ee6e2f477324d7409894453947c8cff1a30730cab067993631934b9a8dd30d675e907ae84aaada313) (br 110 (k 6 12 0x810ab33d624092d5448b5e933130818992c4c84112d7a5fbfc679a27da1c2f51d265965f9f668a6c11e44b2cb758a3ad7) (k 7 15 0x20f371f6ab0724f6824bd0744f12216e20db6d4b6ca1c4651763aa50919763aa2c44659f64d8ab89c1416ed77d936295964362627a86c4e8ab128a294d726d1e264ad869210da4ca3b3f7f89da9eff47d3330c68a3a9aa67131866b8852654a8ec8e5e5b83991e7fbec9baa7238887fc4cc313f44d217fb2e0ec919653af4a1)))
(br 153
(br 69 (br 101 (k 4 5 0x1bb451ae629a36118753) (k 6 15 0x82a8ab8a826b92f8e91d516222dd074454a58b44c3166539425f9aee12f42ae0edd0e1294c38895a2ccb730e5ec9)) (br 75 (k 7 13 0xbd324d730cad2dc8fb2c4ad66619112dd567d92f44c6297b0565d8c2cda27097a6b99261997ab0c9599f641c992dd864152f65e6424c7b2ac718396e585960b33eb44c332cc931622568c4479266192f44556a99ff2d2467d9973f) (br 51 (k 5 13 0x2acbd324d72fcc332c6897a6491e6b97e4f96e499861af117d8c53259673) (br 159 (k 4 6 0xf697932b332c8895afb) (br 150 (k 5 6 0x444ad1870726a5e9a32f2a6cb1f6659114bce65b) (k 8 15 0x20ed130ccb324c53748896e65a5f9f156659fc559f632d073f8ab3ec558ab65a0e7f219133eccbab87b12d2b44c930c93168aa9b2cab3ec1e4d754d96498e12f556619fc9f6320e65a5e4ecab099a2956a9b2cfb1f665d5ec7ab1f61a295d1561658cb2dd563448e95ac9374e13ce1c6b986658c33ec93c392f2dcc332c649a2629bb872223467363196619f64ecfbb1dbc6b9865b997573996c55986658cb30f0e31))))))
(br 159 (k 6 14 0x4eec6adb06a98c549bfd1f45c97145435972b13743656b325e889ae3fc9765c8c192ff35ca525d96568c931622fb) (br 165 (br 69 (k 6 11 0x86935475ba4c51d5e949475614e5a2514ff43592cb192ad1969190d20464ab4ff384bd619572f22e919fe474ff689c3110d1384d72f4cf55a764d966374ff2f59707) (k 7 15 0x41ccb444ad4346595a32cff48cc397aae3862283870c452f55d07de92f55c55a1acb41f5615b2f1c31141f3232cad1967fa4661cbc70c455741f0e4315a83864c8455c4d0565870c45074bf3220a70ce5074bd11a899c35d8a5e9a241cff649c32d)) (k 5 11 0x44d23445926e9a26baccc31218ba46264bd89a0acb1a26e97afb)))))))
  · exact (br 159
(br 133 (br 136 (k 6 15 0x24d1f0a6bf8f68752c6b2b2a5accb109bacd2324c7b6bda362f26d395348ed612ab8acefebf15348d7e58b2c599265f9632b) (k 7 15 0x1532cd233261f95348d964c5512a2ada8a65d64ada6f69326d607aadacd6319332d6632d2775bfb542d665acd5348daaad19691adc1cd2354c32cb7b1b06a98cb59d6c57aadb36a9725e93515a5bc158a12baec14bd16655cf5c339)) (k 8 15 0x47cc7630fe8f8bf1ff267f91d1ecff62a4c344beb32b2bba52434ad574d13762217e2e4a63e1a2a7d2d3d4be3b432228f92568d1f45e97530b7b98931ed561264dc44b7b1888a3f635cd961595a4c9b5c74aca931f14b2fe3a4c61a82c44b5868da4b932766c9c944153d29956adce49eb2d664942cccbd3aef1d3fe872b05dd0d471fcbe50cee4f47b2ccb19b8bb5f8bfa790d45cb10ff8b4bd710bf4353d97231aa0f6d564ca61fed545d665681fce6d1b270d45c8ba3eb36587b22eb8b2d6b4e6462d2d52e4bd3264a3256b2951748e86fb))
(br 168
(br 100
(k 6 15 0xfb26c4e89a5e95a3ecb32784ea54d12f55d2e91747d0e4755342d17a594345c2b5670b3ee7b250f25689e2cd1747cbb43b54b715ac1c4459cbd13)
(br 106
(br 156 (k 5 10 0x15b26b0b48d1115b50cfb3c95f0d16b85a468bcf4919f626b0badafc599967dc152f) (br 76 (k 6 11 0x92a62a292b8e9474753186d6486a933d21691a3a7da5614c7f47e1a32d935fd57a4afc4ce932f17a3ee1aaec1492a1a2bc7f2ac9e22ebf4eaa64360b89) (br 60 (br 164 (k 4 7 0x14b2ba86dd49aa1a8ea46b8cf52f) (br 212 (k 5 11 0x4997687ac9c255acc8ea1add1665da16cf48c438e6565fe5052289) (k 7 15 0x1253753d4151d43486a8612656976872ace1598e15289ea2285a1a95d7d9560ce16e99e91d64868da688b7a1c86a94ff306ca99ea38bc4ea4443ab6b28913543566368ab1eeee52911435ba67a465c4d12870db489ec3467a47352b513b9))) (k 7 15 0x1112fd3d09b274552cc73a589d5293d56d711fcab07c9d438319275b0c67f5fa248e91d22c9d13a4f6b5914482750eb6a62899e83fab6895157e2eda4294ab2fd1222591b4a7a2e8e4a991da4a472f4144893a2a9663994a4cc931967d8e24d94c7f2ac9d438879e8bd5fa5f59))))
(br 112 (k 6 10 0x10508faea6a2fe3aa2a0b1117e8990a23b2344d1f2f2566193199a8623e7a4acb91e63a5ec9461976b7) (br 104 (br 130 (k 3 4 0xcb92d64a9) (k 7 15 0x494dd0424e5bd224b940cd4244b99ae2432d2f4e66b9514b4be6b7126b651bb591142ccdd33e6a5d08f92a5e112875645ca04ab6596f1d10d2c31d6589d434595a439966b927b391729c9747121a859296ea5)) (br 94 (k 3 5 0x18956cb4e52f) (br 92 (k 4 5 0x24a1d5971d24667c4499) (br 110 (k 7 12 0x4f5130ea318795250e4f513274ac9e53255b2c9ad84aea56a49498ea1b432829ace45066a5263b2f23a1e5832669626ccb898995f95d47443abe67d2c5dafc67c4cfe1227b284b70de4096e891e4994a8ac90e475492052a892261cce49955a5f11) (br 76 (k 5 9 0x2b4beae23aa0b0d12b59916bb9774ba4667c7459a464b90e9d) (k 5 15 0x565799aa4aad275022e8fb828b4c94b78e9e48eae34923a8296456996a910d47552aca7311)))))))))
(br 186
(br 87
(br 125 (k 4 5 0xa1986b716262a0b390b16497b25) (br 97 (k 4 6 0x35a561d4a589b74bd12f56a26c9) (br 85 (k 4 8 0x8996ed10996e97a891ba9531444dba62a6d0b) (k 8 15 0x25e9cc5c325aa97c75112d6ab91e264e256a72928a4992d52a91162cac4751752c9595d0c24cb7ad893a58b79588f224c524c6345c4c226d54e52f445672327288a5e4a92325282adc28912c92f46ea7c3f87f45dba64a642cdaa5ba4e269296b24c4c992b395a6c48ca507522d1e3d97eb31669b08f5999ed16a847acc7b26d575683f92b0d5145994a91a751d8895b1c26495bd1acc33166631cc59927734ce4a26d6f0b))))
(br 78
(br 100 (k 4 7 0x92a224cae47da261ed2344c9b61ab4d1) (br 110 (k 6 13 0x1111d4d53842dce1ac935a49793868ab4a1a9e9e49aafaaca82889c252ce44d5027094a29037a1d3d6a9861f50230d4a892829ca8a9ea1a99) (k 7 15 0x8e8f24496252b2d2514b112b42455d5a53da48b1246522cca53c8cb42cfb137132943348cb34488f224ad08b52acd32d514a8895ab911321d124caf424eb62ac1c522899729959a46c507b48e224c84cacc59a3ca16a96ee1)))
(br 69
(br 100 (k 5 8 0x12511d88a266aa5eb309359a267d99ed110e3f912ad) (br 112 (k 5 10 0xb32ac6aaae92a2247a3f0b30c97a22a796f231aaaba5e8896f13) (k 8 15 0x1d569204b1162891265591eb3294cf11e5f926244509627d0ae4ca6d123fc9b4b91d23c4ca6c7d3fd661f5110f24ccf468c754a244b120458ce44d94a891fe4d94ac092299988a4a73832a69945c26cfeadca6462859ed5097658895f88933d42bd1026a91e569965b9134f4bf25512113132fd3d9c8a4a8b592045ba94565aabcc744d8fe4ac44f2136bf0ea4f863175224e47a7f0f2249345714a8933d32dd1ba344b11e433d23869bad8b0299439230ea49acccf3752210e8141529344792c4fa24659a6536c5)))
(br 24
(br 177 (k 6 13 0x32cc920ab7192ad1a22690d2fd3d44cb14bd124a53d5245252458dc52f2489364b54344c3869bb110d5568d5314d186aca153356e8d1444e13552982868d65354a63a14ad5374e13467a79) (br 60 (br 110 (k 4 7 0x2dc75294cb292d5444e1) (br 112 (k 1 1 0x13d) (k 6 15 0x475354353d12356ada128872469186acaa28a59ed2421c9186aca828baa28da9ea3b290d5598c35694ac915ab923a475494f5255999ed120a40962c5))) (k 7 14 0xc53751155543434072a1384b16a9a262a2329222a1962284b1384c534652291967096e8895aa914a3895a1f459c3443a82ad375651239aa531d10e8993652cf5aa44cfb2cda28915ab90b330d5a5ba22c9)))
(br 15
(br 177
(br 60 (br 92 (k 2 2 0x2b4cb) (k 6 15 0x52adc4d924a120a9a91d4d5ba689c21d11318ccb2ac9b2f85f0e84995661e4c923a8d537505d496e196a1ea4b747576511965b8d5444b74bccb308dc9885a8e9fe284d1324c5374fa529c285)) (k 6 12 0x57cff2274318a5e9bacb23e44cb1448720c287294e126c914c85f9ff5b2939d5c49264b5482895868ba8e9bb112661aa5ba6ccb45e2691aa72f))
(br 60 (br 93 (k 5 15 0xadc3458cd44520491efc925f4be24c9f5bb55252e456a1a3e9bac50dd99a4685b8459972c9) (br 153 (k 5 11 0x1265691e6b48c59c2c4ad667b0dd314f635bec4894a5c9a26eb2c7094a4faac35956c3) (br 9 (br 213 (k 5 9 0x506b2949937d1aa65987a9494b71aa30d238e8912e61a2a5bb93) (k 6 15 0x1971348d5324cc316667a466a89b2449a529865c992689c248cba19654cd50d6e95f56d472acfb53d4318cc348e3b93)) (k 7 14 0x95acd231ed0b166fb2ac25b2c70b0c6e855eb6a2956b3858c1acd43959f6294dd42cfb25eb332e2642cfb91925374e161dec286b31eeb6bb94a2acc3678c34f5ba918506b2949937d1236a99661ea4b725685c94b7ab0b350e567da2661a4644c6328665abe7dacd5348c85966a1a469330cb793)))) (k 8 15 0x6a97a709a3291a24cd6424c9b30ce12f53234452612e449966c91434bd6614a9b2ce2631aa6918cb1752661897acc5cb2c85a86919969330c57930d656892cad66918b32de16166d52e4bd314dd658b37d889b24bd375877b047b5495264ad50d2f5992b898d51ad2550df61aa894a4992f4b9314dd65987331f6264ad5999637586162490e449b246595a89196b9b48c92c47126489c09112dccb5496c82a22092198be89264d4ca4b76a9725e8b7708952dce12845ba24a96e992bb)))
(br 177
(br 60 (br 110 (k 5 11 0x4e43aa8670cc46aaae6596e88a5e4acd44cc353d27b1d) (br 98 (k 5 7 0x7d2b46595a5ba62a1d7456855b2cad829494c9630d) (br 112 (k 2 3 0x5bc753d) (k 6 15 0x11114a6784494ab324cb72ac9b1b923136b31b4a533ede15aaea3a829025f20ba90cc269d4b72895d4750513638c348142b54b923a23b9317da95999ed1)))) (br 136 (k 5 10 0x5545258a5c992689870d1751d097a1d1325512dd) (k 7 15 0x3153d37485a26a1adc16e9b24e272f23a8698a5e8892a5bacb142269c26891d50458ca5a95648ea5222b0a68a1a9123a58da5122e297ca494d644be5369148890a569a495962433ee297ca4b8d24924a5315053d52443a267093639a5e4921a82a453226d92d5)))
(br 60
(br 110 (k 6 13 0x1454f49eb544094a0818ba3f49564cf57dab353846a832eb299be8ea9ac349c97952539ae939b295f266a9d24894e66b1110d3453545eb2b4af31d) (br 112 (k 4 7 0x494b7354929f58d4f485a471d) (br 104 (k 5 10 0x1f49147421d3621c6f225524095664d2547447ae47d49922b3216cf) (k 7 15 0x2064a88acc61936ad1224d92626c9109b2b4a186aca8eda5120932aa1638a1c9787517d1e9b13250926ff0be479567d5989945cd9ab7291367f8fb3d4d49ac76462cca167864cd53d474811b54ad510d1ec5d92a2256ae432d252accf2dc4c4cf0d6fa3aa64898994dd394bd6667c149199eb18685cb2cda0bb43a4689a645528459a469b20a91568fac5))))
(br 100 (k 4 5 0x186ad226b9344929aab3) (br 110 (k 6 13 0x444c51d4e112a62a04889c2d1111475230e50e6796e6189a96ecb44cfb30cea565695254a284951850289196a9) (br 104 (k 4 6 0x65a5d5b0a98ea94cf24a6a8cf2455ab3) (br 112 (k 3 4 0x42d1330c6aa4ab3) (br 94 (k 2 3 0xcb26cbb) (br 92 (k 3 3 0x32c86cbd11) (k 7 15 0x2c53d21aac95a308bf15b59248452b47d43522124a5246922630d20549595115046d47553b4a24249815a512308e24345d2b51d489632929226c8121cff248ff294c22628ea530d136ad48a649493258a2225299222a917d114494cd661a5060a435712064ac5))))))))))))))
(br 213
(br 192
(k 7 12 0x16150c5bc44b5931a196b5f4b7888891130b2acc33ee4aaf0acdadaa4d51d4c6224c68656d31929e464a3e86a3ab0a624c51d88a4a8b16b6a92388a8616661ddcbcd6e4a9d0c3889aa92a5e166ad99e6ed65a93252945894b55254452f1665299e989bad499294a2cf218631ddc4cb525ca52b328661a4b5b3753b45)
(br 198
(k 8 15 0xa1a2261129325aa50e2292abc5ca524a4b957a4423e98a8763446b264935bca52929e4b095a325aaa1a22928b3244952acdd1935b2495b374f29d252bc9920c9abafeadb557932cb8a62b09976b445253c9112235924b7919e98ca5228b28688aa4354dd4cb525ca5264897ca4b93255e4a4c918862a646eca4c92a8b9327624ac4996f1326d0b3ecab30c384994a4b95994a6ea74f21665299e989ba4bd2544772375322dd25d48cf64a52791ba988d54ca52914595345)
(br 210
(br 174 (k 7 15 0x9513da18dd889243853235511948d14a5125c9929d0d52b4cb62525aca22266f22f49937512354b70f6488724cc465264a2c4c912446525c992af2226e9c24d5aa565716453156e4ab08dd35532448a1d6498ab72558752385721dd61565834f4b1648b0b549aa8ea2c465279286193110c959936559f7251329499255b54b74155e19311354ada63252c2a1d8cf222638567772f294d6cb892b233753a61) (k 6 13 0x2e4396a5792232935a4a8aab8a1a9927a97b248ba0a86a2289936446167d95661870a525cacca52f286b753a790d54952f444f24c8cf64a528b))
(br 216
(k 6 11 0x9aca52b2e4c90d544652929125c9935d06aa2329ae8d1448b1648c918a2c88a4a6a9925ca5e445254bc65a2297ca499224a5a2697b25167917264af2c491f555132c50588a8763)
(br 84 (k 2 2 0x50d11) (br 174 (br 48 (k 6 14 0x11150c22559344c98887098a64acc9b2acfb928b342c59ca4c92adaa5ba0aaf0c9889aa6155b4c64a44543b19e4898d52e4e1315662cd1330eb656c95919ba9d) (br 60 (br 148 (k 4 7 0x48c436aec2b54cb5fc6e9727099311) (br 100 (k 4 7 0x494d52dd1160c98cf4b1) (br 92 (k 2 3 0x11132cad) (k 7 15 0xdd436628ec4543263250dd48d7d5fdaa4755a4c622a196e6153192d6437622444dd568cf48daab093192f245b925629aa4c53d585ba991236aa626ea242466ed6596375236757f6aa86274ab615915c55b2253192ac3a9)))) (k 7 13 0x950b9b09aa4768625571889246e8d52b424b2d25acaf2888d52f4dd2651232cabb547f92311948b164a2c618c344eb644899314e15991135646255796e9232cc89112dd48a746e8c98895a92849936992ad29325aa19e59ca4892e522af))) (k 7 14 0x1291c2b9324384aca1a5bb7532d49119497264a745c9119499231125584b25c8d52e4e14c9925512595a8688a264d9252dd11859257d95661870a525cacca515a4cac2bca1add4e9e43751740a1a375312ca521c2b3294cf4c4dd0d559a62679bba91ba992625899ec94a4f28b)))))))
(br 177
(br 156 (br 60 (k 6 13 0x11144d9160d9d2fd5b0679fcab56e265897ed6a5f3509b26b5b4bc7f6a972565112c5a22c58b0d1aa95a9235531869733d13133d8a385ab05) (br 87 (k 6 14 0x1054f42570b478f62f9054d9f6619fc619f6536cc9a9f64d6262c61b5b089899a262936ab09b8995661a472f) (k 7 15 0xbf4153d2b29aa475b6cc11d967d9363d9867f135436269ea0a58aac4d6268baa661a472f09b2dc65a46224a5899767f6cc59a472f2adaa32cbf2ad7a23cbf345c22b55d19f351370d6287f56c4ca1c5d176bf4f5ba8b087294435227f94a439fcb710e9b6a9132ad7a2f5c24358a44cbf4f5ba4153d26aa3a475b6cc3192e198b63d936499867f03789a7a82962ab2a691cbd3a1f))) (k 8 15 0xd52c32917a86a935518a6adf44a54f52d5586a936d595412b2889965ba5f1d21a88ac2aca3aa0c141ab5955d6195a86978448f2579a2d53261aa4cf498949316c25e9616e867b0a9193598d64c90852f65252e9264d85aa5fc8f32d0b48c6aa93131314a43f9e5ba8ed64b141622159a4b750d4753da1d7498a6ea7a92355112dd954be3ab29294c60aaa9a32c2a1cad8f614a1dc5499e8dd123ac992b8949b0b545dd1f4c523a59494362658a0b111496ea1a8ea7b43aee3450d618690dac9bab6acaaaa3a4ae7a50e924f50d4c51d08ea6729524c96ad84aaa628ec4498d0ebb81))
(br 87
(br 156
(k 6 14 0x17f0b48c1eee699a4689a862bb0b4d52b50ed6b330c85a8691a6cfb22686a46531121124c90e62c4dba4daad2f)
(br 162
(br 231 (k 5 9 0xd549656b32869b1ba4daacc324a5ba222cccfabc2cfb) (br 180 (br 92 (k 0 0 0x0) (k 5 15 0xa1a26b326cab42daa62a1a2ccab3eda26e9e54913661a167db2529)) (k 6 10 0x88ca4c92e489a862ccb795936355254461655986495f67925656d2b2de264d925444b726e16559f63858661)))
(br 192 (k 6 10 0x55986859f70d1aa92a231722220ad12e4bd92cac56d2443535475055b8e13262208f5999ee12f64a24689acc89a6c949930b2adaa4acab44d2313744ce655c2cfb2626aa2292a2f9f5d) (br 198 (k 6 13 0x5241fd7156eaebf917b5b546aab54323a82c445262661a472f17244993252165c5aa55a8688a4b5d) (br 210 (k 7 13 0x91a271150cad22655b55250ad2656b5856e374b9384c988929524ab6a93156e4a791aa48e2292a87b116e47559888ab3ecbf4f64a2b2b344cab6aa0a611134173a4a9569118641622b095aa18c348e5e344bd92894acc9b42cab6a8c323b112b543156d517e82a7b254bf9f69) (br 216 (k 6 11 0x82adc64c4494992d5193251055b9058892b42cab6a94330e4a97da444d2388923b0a8692943496de20a89e745b8e6955c6ae444c5c4cc311388ac2abcad233ed2545a5fcf) (br 222 (k 7 14 0x26462d0c64ab44ca2294992d5494326225b8ab3ecbf4f64a4a4c92adaa829848e98ab0a6aaaa0a6a99d5c4ab88a4a1c264c443597e9ec9455b550530864265615b8dd5051d4d5052ae2256cc92adaa56e4a7924a86a0a4ae2297a864bc6aa4cb78988eace4627a82c4cbd4d89497ed544459a67258591326d0b558e1494bd32586495f769) (k 7 15 0x4ad0b24cc33ecab25661a167d956791712adaa88a4a8b18655ccc61957c3222569aa9293d5668650f862ae6661125445164a956e1a445f8dd89a0a27a92acc59ccd4348cc33eee220a56a4ab330d13138d5494a644543494ad4a8d555a5f69))))))))
(k 8 15 0xcb18689d6c891c2b32226ac8c356b64ab7459ae24a8d521b43496b62fc2744571256461f4e1265ba611c21ab5b2ac9561566449353564652511255ba2acdde79e4a18c54151d658dd4155a2273d4149ea0b41475aa3750d1931d41622224bd2e4c3324c592da422eb8b55499e98a86a0a3563a3264b8d2c24c95a1f68fca51d6a90da1a229286acf4bd315054355544470c746a98b25526d3810e11293c8b24cb5566344c930d4a354c94b9295245921a996e831566529e52915ab9324dd0629e5292e5664452e6e92945f3ed345)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, true), (99, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, true), (99, false), (93, false), (84, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 85 = 1 := hmem (85, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, false), (138, true), (99, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, false), (138, true), (99, false), (87, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 0 := hmem (88, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, false), (138, true), (99, false), (87, false), (84, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 85 = 0 := hmem (85, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, false), (135, false), (138, false), (150, false), (144, false), (90, true)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 151 = 1 := hmem (151, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 0 := hmem (91, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1.main
