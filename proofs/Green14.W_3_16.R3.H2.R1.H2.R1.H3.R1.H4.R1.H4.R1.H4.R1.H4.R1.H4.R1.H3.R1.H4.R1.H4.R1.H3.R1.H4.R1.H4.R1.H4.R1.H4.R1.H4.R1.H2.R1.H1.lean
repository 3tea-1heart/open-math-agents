import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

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
    ClosedState 116 238 (0x20000084000000000000000000000000000, 0x20000dfc760000000000000000000000000000) ∧
    ClosedState 116 238 (0x20000100000084000000000000000000000000000, 0x20024dfc760000000000000000000000000000) ∧
    ClosedState 116 238 (0x4000000084000000000000000000000000000, 0x20124dfc760000000000000000000000000000) ∧
    ClosedState 116 238 (0x20000000000084000000000000000000000000000, 0x824124dfc760000000000000000000000000000) ∧
    ClosedState 116 238 (0x84000000000000000000000000000, 0x20824124dfc760000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 138
(br 151
(br 112
(br 85 (k 7 15 0x20eca6a97a544ba26509564891e9029a8a92a309564892593153d415cd372cd1c1f5075526a54535a3b3628eacd071a2d49d334c1b1aaa912cacd9536259b0d1418da9998b6b258774f49bd099317ca1c796b63c3b937a16b5412e9533545ed86b25466b392664e5554c551a39a140a6b1d) (br 89 (k 6 9 0x4753915260a6e62b249992c2753760886dacd11927751947475aa6b0a34ea7647a1a9b9ec51a769b) (br 103 (k 5 8 0x11eb50c98d8b62c4c93584394d4f4ed1e3da8c83) (br 97 (k 5 15 0x9d2b296a6411f6b62d3b5bd97358fea38c799a8c13a6b51a66a1146bd132b107b46d464e962c1) (k 4 8 0x4da7639aa4c5304b506b60a364d952a3)))))
(br 98 (k 5 10 0x994945486a96259166452a5359cb045793a54b242cca12acce3c96b2aec68d982d9) (br 154 (k 6 10 0x2c6a95e5591595895331166bcce458d47a0aa6a7859ce6b21374fa88c398b24a2a824354566cf628d395059b4d85694660d0460b0cb555864a72a3d0636d9) (br 175 (k 6 12 0x2d6bec745acdbb1d04a29528e88d99a6daa4a29469ba0b2559282c1234b599261d7558cc1acb6417e6197a60dc58d2e26ae6d22bf88d19ea964971354bd3255b09) (k 8 15 0x324d919258b8a5eb2b411b2531b26f2d4b28b164a3ad10cf5e992325270913dac9062fe361928eb3cbd3d9b636d0f1a22b612325b26b159426e2d3b2a9327256a3a53d5364e0d6f4d8d92c69eaa6abce5590a99cac656c24ff7b13724e126c84db64c11374f55309bda348e9aa5491d6c85995a5096260ce4a964971625651d4abc7466d474d9b6c9688b1564c9304325868d9894f15345575594b46d95267b26136d2b29c99a53cc30bd4dcc59226ca2955593368228298ad64ee9ec9548714e525504a960965225390a7df56b51d32448c79cc74245325895aa3a7341136bd23a488c727536c909d64962a968831d665691a54b24548c91d6fa9baf4c297b61567a7b229ed061351)))))
(br 146
(k 8 15 0x1aaa2b2464aab090ae35ade09dadb24b1344b78af21afa6cc5afa5a6a6afa7a57d5b6268a2ce59b249f35eb22cf59b7aee28ab2aeac92ca5899b712e26bd66ae4e4c95669f1909f58942609aeaa9694b5556494f55cc19c9b298b144b486a8b51a794f27cdf29f51ab8c956414258c34b335545648adb24dbb88a3486aa9b35ebe236baaa6abdc456e76bbe35391aab8a72649393273a5d571634fb4f05199f539caae4ed7ba7d9caba3649b5e3257d4b296af9aeaad9cff41)
(br 111
(br 142 (k 5 11 0xd922dab26c4d58e6aa8b3b1414d545b5b76d5b36c59459dccd1b) (br 154 (k 6 10 0x1714eca8c6d532a77f58c28db2648a8ce6b624c609b35b4595b57d36324ad2b699ce6774f13d2bb319dac60ae21dbcafa72b5a4e9e5ae670f19b4db56459414f5518d8a2aa298dbe7737) (br 160 (k 6 11 0x276bda6c0ff378dd448d937569714f8abccd4f4dd3146d9222c9b56d3b5dc51d5d1b4de723173756d3146ec719) (k 7 15 0x11b113210b798e4ec3d39be89cdf48ddaee23045d205aa18258c3c9fac97959d311ec35a62c364c6426f513588661abe2bb069998c356429ba668da344e56255539ac9216a8bf64b1464862942c917140992acac4d546ede2beabaaac9354b7d646aab3ab35864cb5315f6b69b))))
(br 141
(br 154 (k 6 13 0x2baa8dcd4b58c3e96a559466b9a36181f51ec3574b5bf8a0ce4a918254c64adb255e464d93259f4719f77151a3dbc2c2d9385795a41ad5e6797e61b2682574a3d04c38c969326a35f) (k 8 15 0x2fc9b3845fcec36d1e2f8d53257e52d5e1515cd7bc1a76c7afcafa0cdcaa95eb7d9c64ac65c4db18b60c935797ec9193635566e67859d5ec933d555be775f2762bd6fb38b3aab3bafd4c8cac20fe57abeb7cdea2aa8c2b66b0aaa51d7ccb9af635de82425419e8c3345090bd2a5c2b8aca58a828f0c3b596a5ada22a2c984951a0abc545652c6da2f6c2a0b3e73471615a5514e696aaa8a9d8c39a22f4c92bed73955545545414ee8e29731545475153b17f41ab9415553b366bf1d))
(br 106
(br 142 (k 6 11 0x26454ce475132c509316acf54845a66a931d8a2b29eb147560c8444a4262b2454ada2fc50966bcaa672d119e272a0e658719e55d8d2d5a98a19c87a9f2d639392a4c522582e1) (br 154 (k 7 13 0x10f53c2b34f4f6d721087b8487d3eb2c4b04c9060dad165acfa5654f5154799c64b19225699256d636b8e148545465693268e9bb1341162c4ab22d48b54912608e156682116a938443c7ac18cd8456e8299867a1b7324c2cd563d936ada7686d1c324c159a1a552b69e5e4acccc63d3e1f39) (br 163 (k 7 15 0x5ad5718aa7ac211eaf26ce119e639827d141b3f0453eb6cdad6b33146db5e333905af5e4db36a5b85c1284c535e433d0c1bea8a272caadeaead74f4f6433b272b099b36d3b8ccdc4e6da276cda8e32dd86da7739c9b3a6ac70d2cdbb086b56fb2abeb48b9d949fa2c648c98b85232575c3611713856558672aedb6d6586af33) (k 7 15 0x145594e15752d42459eb659e96ab9b51937da7ce4a78a7aa6429985147d127675e6734f192b0ab7332c3370add3d469ed5e3226e9f0aab9d3ccf70d04969c2848d0b1e55db6b5b5cb0b12c9aaeb59b77130284aaeb5b249ba9696d8e835f0af99ed74e6664e69e424c95052124319232b6b0a9ea1ea7aceaeccc3266757267399dd6463e32679c2a7aaeafa7a36e6e57e5a4dcb3a9f3955e7753))))
(br 171
(br 86 (k 3 5 0x1314e547283332731d) (br 96 (br 142 (k 5 6 0x344ace2ca8ab36f13162862d3c8970b1c469c253d5361) (br 160 (k 5 9 0x464c7e25975ec4f8bea95449baa6b094b4de675f15b8c89eac48954afd4f) (k 6 15 0x1331b7312beab31c98a676f09edbcbd69d8b2acc732642484c9546322677d9ca623266f3b32eb786dcc68f53))) (k 4 7 0x465594dd332334118f1d2a2465374c612a3)))
(br 156
(br 155
(k 4 8 0x52cdb424d14cd4f28e49af66dd0436e8353)
(br 135 (k 7 14 0x2f4a2a1a43712c92fa23e8eb0b8423d31584b5d168f6556452d5b36d8e2b2aadf676b0b045196b61e8f532b454d0d4ed4735d865aa9e5866653d3b51d515656154d8230cd72f4a9ac2c14796156cd44d5827082f696ad9b69db04ada669da64ad63a8b1d) (br 179 (br 142 (k 3 6 0x60946beb1ca8d8545) (k 7 15 0x1193145889d36cc7146bfced5b8caa371624be90dc4b24be88f30561a3b84be919a28586336b2d4649c30917a649c333a3d9433e77592d647a42a78aca9ea39dd4ca8961305c263c558f6bdb3c67cec9dd3e3233d8f65ce1998af3064341)) (br 187 (k 5 12 0x31cb0aa77f27628cc555b3c2acfa1467d63aa61f532d78a326542132c754d8aaa95556d3d0d) (br 191 (k 6 11 0xc9be8c9b29655f50d5e89d70d1d5914f3468f214b4c38a9e746cde50d18ec1a794f2d55b3514fb08c7d3a7631efa39a8b1d) (br 195 (k 6 10 0x2a633b04991567b64c36d4b2c26df3db34788f54d0d299b32ad0d3de3c9db3c86919126a3b051e4eca6584ab434f64ecd5b0726585535555b4f) (br 199 (k 6 11 0x10d5ccc33654631d5b3556445d4ca294b63c742c34b212a0b6d5b478b4d6d9b18adbc9852ee7355b54f26a68a6284d6d4747) (k 7 15 0x1514cabc671ec1ef3e4eb04a9ae6a32129996b232a8d05334255e8f2c656f3fbf2d635b265ad7351b363d862dad73a5a76cf099aad1a47547b0a7a0ce47a358e2ad5b5ed3ba9867dad530cf5e535beaa73b474b5ab28ed6c2bd1db5a4d330c7436d747518a8d055918eb0a8b1d28f332a6a3c6532514a3ad76154c9aa66a15555b4f))))))))
(k 7 12 0x1c25acc498aba21ee1aaccca8c843655d2d68e30d7b9b94756d599988c9b35b5ecb8ac6aba7cd49aa3299a6eb39355782bd46caccd534b537af94b5f93552d2d59d55a7d04263996e55250531ac92d50535c48994c4c256499358eb1d))))))))
(br 108
(br 132
(k 8 13 0x4f52555497a7a3068e4bd1751d5a6baf448531465334bd7aaadc46fa5e28f2f4cd22929af5916b52e8ec2ab6132ad614b529e5ad1ca1b5e7ab28912b54728f1935e8a2fcaf97f1b2b498b7c4cd4793b06ab4115f0c73a9af215066e5454750d3793a6214aad554afd1cd79e8a3ab74145d4b4f49ecbd31ae9311565299f7f35d5592c4493a4299a765466246c2f53646cbc57e5f43a293307197a8ea0a3298a6745b289b1214d8e28cced11928a2a4b2f51e1ac9)
(br 134
(br 154 (k 7 15 0x49c474d754ea2b4a9687a62545795dd0f9cc95432b261a72a7a4b2f0afa6f514c58657e4a5ac6c17eab33d86458aa9aea9d454b92947585554e4d75ac44a592f4de6253d53889719c9114c6ca4c51b296b5d3d37a8ab6df) (k 8 13 0xa1a97515e56923631525a8b06bcce521151a58bfa1cc49ca629ba422c4c94e63657cc592cec8d99353242989452d4a8a6e4ea4e999c921325654752717f8e99eb896264ce63747192a394566d8b2ad3b46e62aa84eb250f928b8d154f51d3146e3a324a7aaf1d2c5599ccbca38c3a88c55d4b52aa6296b2714693a8e58c6d219c86fd44aaab2a8c85279b8aace65e2aa64d0cd79285997ec526f272c68dd0e6311))
(br 136
(br 85
(br 142 (k 6 10 0x332b7939cdb16671a2264d133d8c3592fb7b0699a8ec1147338aa608aa8c46d3053351356a3b168b14b55d86a193250d6aa09a31b) (br 146 (k 5 10 0x22d33545b716698ea4a8e6c9aa96a1a62a0b1ac1aca50ea355) (br 158 (k 5 9 0x3448b09936a42ae9a217252b14b3391a24ca668ba0c2759a45aa2ad) (br 170 (k 5 7 0x9ca62990cf9c98b26522c327298a2c24ec1315313aa72b5) (br 178 (k 5 9 0x1414e4a1aaeb7cc44cd448b282a3a36a893a459396196b35) (br 182 (k 3 5 0x6098a8b30cd1) (k 6 15 0x2d4b196a9c836ad57122cc3a38c32d6de4e666272c3a8cd44d68e4d5415455b952669c9474e55353d41187519ae145ae34c2a9e5a8ad4e5335466b7d26a266bca33359c90775)))))))
(br 77 (k 6 13 0x571fd465896abf2b40d65290edf4957223d4f56b1c296e2324912c4b54c8b543b0c4e5274df06df8bf37f2e57d43cd85766f7653d27d5a8e4f547a5ab6b3) (br 141 (br 142 (k 4 7 0x1826896aa32e46191a62a945a9a2ad) (k 6 15 0x1314e49cc8498dc44bd4767916b88b537ebf352622d48b37cc39ae558d0c337cb59a9338516a568ad2d66b7d1865f9725add45295a37e6b6d12fa0a629c85a9becf22d5f5c66b6526e97899a399f3d)) (br 61 (k 6 10 0x48accad2d435d26529be618cf11e628e293295664bd46b91726496a23c8b5684e8f2459c49aa4b1959d846195a6b8c92d4c328d9f6f) (k 8 15 0x22ebf37c2c5069735c67a8c4eb0c5cac2b31866b99e33d17665a76393350ede50d33b096fa98b333ca1d856f54eb623c63a4c8325ea32cd37d592f49c59d0c59ee26bccd5319e59d6f162bf7d66499d84a1dbc8bd4ca1aa75bbd9ac28c6322e6296d7e4b98e4d55f29f43678bf09667a8c9731ce633cd626335097513148e9926b619630f24ecd55f2db511ac31d7e9e92e398d6c559d2ca7b5627666a393358696c588f1cc9db789cc85254c535a9859b5d6352d355566e8b)))))
(br 144
(k 7 13 0x35d6343d4714360a724e64a8d90f6fcd455d4f5d56d4d5339cac6a3d044e5bf71266a3ada29eb6aa6a2dbd479ab243458ea28d13385add462344f2a884d98a7909b3c88633ae42ce764da96c7276a5d148b6f88b58e722ccbf28ca113551b1c62a869caad8252d4550d3b504a0a96aab06a2aa35f59caaace5d56b315899e9829cd1e371d)
(br 146
(br 142 (br 141 (k 4 5 0x1512a2a0d5c26b79546835f) (br 162 (k 5 9 0x68b2250dd5995a5395044bdb75e94353da22d74f4bf3351) (k 7 15 0x59ea2abad298cbca8b3c459837d1819aa5e9e89ad3d5f59d574bd43a8ad24d4a1993518c8d198dbc4e5a298a82cc8bd24ccf294666d63db3637ef64dab62beab4d57b56f1667a89512191917a214cdccb17513c851504a8ad2a0a3281314629a582b92821a3394c5416ad993384dd6569464f217b4b1325ea6c56932aba88752045598d1931582c7))) (k 6 8 0x294b117a52cec9cacaa8b24aea6664a72a795353e1f3506d23660af5359c9396487b22d3b46daf41))
(br 142 (br 141 (k 6 11 0x147aa9be68ced434d497cf49da865b55150eae9a95155e5f3128e28ecf90ec3479be6797e51d5197ce4a8a761859aaaa9eb3e8e6f8bccd6bf41) (br 156 (k 7 13 0x5d4a5594b5314b2aa33518a9a93b5ec3fdac4d6a3b556cce17aa55f4754d485ba94bb18baa64df166ad58c8626a7546445214c560b1c569466fb5628cad2fadf346a2b18df2182296a62a6b7d60ae4ad97b51d6b52d5b2aec653d4755d5b4ecce264a337d1745) (br 151 (k 7 15 0x5c4a15d4519455d532d1304a2e845b586598b5b42aad156f23dcb16667e6cf630cc75bd459d8b7a8b7b72cbdeacb79933b4d83130456982d114a499829955d44c8ae2608beadecd9ec61a9e9b2e33b2ce9a9824caaea369172639571325696568d455628ca8aaeab3d9365467731) (k 7 13 0x266672636f52d45262791a234455ad662266ab2e682ad0a5515a35128a55a825147951a64204bd1d455ba9414c6aa5a9514ed194c58a233335be6ac11439897155d318c93b4d6a26084d94a791369d90c4d99d63305724cd434654109ad46df3b409414c4519aca5a9e5b09925cc15990e59d473b2625455710d4160e769b638bda8666d8b53d4399a6a9dd443d9369d99c8b58e8adf)))) (k 7 13 0x5d6734551c9c93b1416897b39a2ab44e56233d5fa09412f48b8bd74b195b2ac9d99898dd479275638b93b53d5351ca7a875b116baa8e733522ea7a669babe9e89cd16762c6aea734f43d174ec4e4f69dccc9dcde6adf15757e829e93d2bf413468e2bf4128e9bb0c15abf30ebe9cb7e6b1b0ad9166fd8d0f28f1b0b9a3a1e8bce66a1be9ccd49aac4a3d06bac1)))))))
(br 103
(br 85
(br 132 (k 7 13 0x17f23c472aa4f95abf24e8c92788a4a8d88da5ee149d196a95149d19569475fd2713f4f1064751b1c9391a8c8ad555c250893c451923572cd0a5a88c6b684724a529aa5f93a32468a8c44a535506af28e11c5697c56a3cb393ada24423e7aad70ad4264a312e724edaa2a29946c5fa8cd54893ea9) (br 134 (k 6 11 0x9ca3a9aa774f59d271c2334b58891e20c8f2a54615eb516b216a9393851d4845acc7369d8d15b48ed85558dd1c5053151532589a24497227d5365) (br 140 (k 7 12 0x121132344990c52d5192e2fcc78da4451d394c9aa1fcc356a361f448ac4ad132bf51a74344b91ec9948a42245212f8a31ec5cb5506af1224c97253d4749e22244ad4764a133478db345cc9f51daa4e636a9) (k 8 15 0x4e49cb44c346c9c82a5463da3656d4454aa3394b456946b5689392a48b96a68b542456a509a261c6e42332b1aa2485418dd1c19d635451ba392d2d15a479468da4c549125ccd5c31d11b2d5a3250a12e50a284d12c4b990844b0c7d4e49905546cc261932c74892e344c317ea34e83158e4fa2444e5d614f4d11326897c28512328fa275a283578554d44c9a2589d48e92c4e65a4e95e9f1c244972ad0fa9c9323591e59a456a2bc3fa8670a4e104bf6295d4b4afb4a658916aa88c54c8773eae59b11))))
(br 141
(br 73
(k 7 12 0x2a31d344a8aaa4d555a083a99a68cb6871128aa0c65092132548447686aa8a1a32752868698b7d286549c262a84c2aca62d467246509142aa98b211115ab2a618a12a5a250e831d9e863972578a63ed045c95ec31218e9392e5a917ccd88a1ab59ad1c5bd479a94762abe192c8a83512a55f848c596a1a2c7394c63b2f)
(br 61
(k 5 11 0x15a488f24a90eb53344c8beaf0bd2d4af1793516a668fb475bd2fbf88e2128c993476b952a3)
(br 57
(k 5 8 0x1775bd5319247afeaaa3b5f4f486992aa93988a3b2f)
(br 53
(k 6 12 0x44509545790b59aa3b5b11950d519c8d9ce63a9e921425199d8a19aa3ed04b59ad1c2333b4d68f6f08f3a8ce2f48f2c52256919425ae4452d4950daac9c84a5a88a3b2f)
(br 49
(k 7 12 0x5a98e6fa3c6f1dc479fcc2a5a6f8ce9712e48abca3825d7d5351d2f1791d25f393248e15e3ed1d6f4befe51c2b90e2f1d8588e51d28f412f4446be5055f4be3a4b11da3a5edf96d1e109368a92b4c9baa3a57d1daea3)
(br 45 (k 5 9 0x1be939ae9721c2b4d71bc470bd36a3a8fa39534757f11c8723cb5a76a9afe5ea3) (br 81 (br 13 (br 107 (k 2 2 0x51c87) (br 67 (k 0 0 0x0) (br 55 (k 4 9 0x284c95795a528fa2685f47) (k 5 15 0x14761d6f4bcc72bcc92da270fc2787e25afc3b05c2f0963391c57)))) (k 7 15 0x15a2b42592129d1d55af87f368ae16ae1444a0abeb7a5ea98ea3c2247d25c2f33939438ff9727623d1d0be8e4765f7f0479bc872591c5ac6187525d7cceb782599e4e12c7d3f8debf01f8967f13e8e43b5c9797e1d88e096bf339ae4b8de0b)) (br 37 (k 4 7 0x2d49d37c2d4c7a3a4e97a3cbf) (k 6 15 0x17d6a4e98e6fa3c5f9bc872bc49d8e11e639be1b87e532fc5f5a8639be8f378ee2d4df4b95e3b0b121d5e1b)))))))))
(br 157
(br 97
(k 5 8 0x28c8f25a8eab42bccd8ca3a84c944e50f8ca3adf0e184a3b2f)
(br 65
(br 87 (k 6 9 0x9ac348d2726393b1909d184b98cb543563246c242e46b8ca1246ab48514611ab92755a465094d5aa7b) (k 7 15 0x23270a8c17a3da8d518c88ccb68a869e44e54692c8428ea38cabe324a52b4bf19cc7469c3091c263a14516324b64a90899a885195b193861226b2d545092d8f6911624650d5e9191c4e16398a971aa5682a903194950d424c732486ade97afcad51886a12b33da74569414c50992a5ecd))
(br 61
(k 6 12 0x2d4e135c6491ca90a315a4797339152d521e4f9459cb7e32274df928d523e3a08f195ed51386124248527487aa4b51de1ab3)
(br 57
(br 81 (k 7 15 0x5992a4497ec9152709929ac74a7acf391a26fa6623c3c42519384595992a29f3311cfa4495f4751e57d2f5f92c2a87e98aba53d671d8afa5e4b5f86c244b14797e2b1094951d97864c64a9b3a1e5b2a2546be9eade4791d978af5bece6b) (k 5 8 0xd62da64a1952b58ce97b54548768f09d8ca12df))
(br 53 (k 6 15 0x2bc85244569aac7212df0e22048f3541af6f9699a90a72b2d9c689bf0f51e32235358682b6cea3c6612162d523cc7435c2a3) (br 45 (k 6 12 0x4252547448932df12256a1a8ea3c23d3248a4a23a8f6f99c37d25479bc215be9f063a8b3911edf3563223d39356422eb19929355461a59d474bc9eded5184863ce4d54bdc2a3) (br 21 (k 4 6 0xa153cad35c2988e1f8ae8f0e153d474797e6f) (br 41 (k 6 11 0x1124a92c53cd71da1c43a7c1d8ce2ba5c5fc895bd478c942849c28f1bc2b8961a30d3550e4f8de1b) (br 81 (br 13 (k 4 8 0x6a84b638a986846b319cbf17e87a8e6f) (br 17 (k 5 10 0x102449847d2599c3395c2a55f848ce4e9ae8725c9c9be92947a197e6f) (k 6 15 0x4b55142496b31095993c1526507da7a5f415b49124a4c84d66673166ba7c25afc5b49113284a1d665f95c4249624a8492cce1f830a12675bc8eb7cae8f11e97286ad90d49543a788ebba8e8797e6f))) (k 5 7 0x478de43b1c6a95aa908f8ca3a379094fb7c6f856aa4b695ac72d51e25ea925eaf2d50e3b))))))))))
(br 165
(br 132 (k 5 10 0x4cd514f54f485312a24cd3970c455327a9c91198d1c2b4df35552355c317) (k 7 15 0x29ed530d390c723ca39c847ab4c728e86514d1324988d661ae5be284b9152d113d49a6a28e8ee16ac742e4b59ca622d5a3250b929e8ba8ec3478a3cd55f16cee45d5f5f85acfe2dada8f2bcdf50c7628e8f21c3348131e863391e6fa4cd616a3391e6b16ce60feb537cc5324c311e6a93a4bab4af3d8c7112b4ab29ca3cbf519215d539161a7abea3d44278916396d13c911ed46e129e5fb156711))
(br 61
(br 173
(br 134 (k 5 13 0x2d34f43e731d57d45504a1a8b2d29f354c52727284a829aa6347) (k 7 15 0x46543b3ccd314b54f1aaa19bf170df2b4d5a7a868bcd41aa4798b398ca6a98d1c9aa132515a59859986b5244572a37d5bc4669eb3a2edf1471dd26cd5c82455f6f28c572c24cefab31dd3a1fc9737d1e122af166a337dab111392a29cc4457c94cd2a5723451938470ad4a96a8a925d1f1d))
(br 205
(k 6 11 0x6ac46675f5bd0f1735bd5e50d6661aceb1c5c28cc388c9c2f4c9a296a5856f88a4a5163a86cbc9ca5e536629096188a1a3351f47)
(br 221
(br 181 (k 6 13 0x28c53efa9ea66a389f2748337c419aeaf28ede24cc328cdf266b52bec228cdf6ac444e69e5be4e87a66334afa3c64a0a661ab275b519a392597c24a1a823368f0d) (br 177 (k 3 4 0x25e87a4f3d) (k 6 15 0x49c222a6ccd176a8aeccd17505352d266c76fab0a1b4f43d7714d53e669aa1e93dbcbeac2869114364e4761ebb8838bd0c8891dbeade86a132f)))
(br 229 (k 7 14 0x272929254666a515518e925b2d3c8e8d55f51d555459a90949464c4488c76be26a96a3b4f5aeef3317ba1ac6556671743c286a7c6509a0abe9a899a8e232708f88a4ad38c98e9094968a21f6b86cbc5191e4196747) (br 237 (k 7 15 0x4e52f4f48c9933542525484193112b66653e7293866abb114b5099793320d2fa18aea7b114b52528f2122254b85091354f62292a13b5b592f5af4eb908ecf69e87ace8b88ea875f23aa6abec1d3d1743e664f64e4268ed5266a3abe4bd3d4c6a250cd5334df8ca4a908b9ac73950d2f8ed14a7a5e5468623e8f0d) (br 181 (k 7 15 0xd519a4b89d578a2d0d462648f28e722a47f20c54a7454a8daa2733543d176fc64516829aa67254bc99a7a2f4a2a5ac95bce19794f59e9a4bd3924ed5a3841b54df4be2f090b320c774e8ae1669d3983b96a9db78c3314df2cd1e28259986b51b4852449727499b7c4f8ae3b8ce5787749b35722bc9d2448315e48a8cdf6ac449aa62a2a72a6a825be86a89274d48f48459947113568f0d) (br 151 (k 5 9 0x204bd25ac915d5c8ad25d1eb0adf1138418aa8ce4e15c8d1a2c7464a3a87a730d) (br 147 (k 5 9 0x4652d4250d1c256cd455517a1ae6b1a66b791f11) (k 7 15 0x139564df2a31128a4451d23cb951666a085f66a96a9a8eccd6fbb899b7d41c1d3d0f14d5f5459e88ea12a6b5490a9adf0a354593b89931199d7d630df44666b1c5c9996f4cf4e4cd6f25c6a8cebea8a99e3e9e15b1d8791120e2f43)))))))))
(br 53 (br 189 (k 5 11 0x15b12d88a1a8ea42878aac464e4851d8bd0d5316a9c93d84a1b2f) (br 197 (k 5 7 0x22e84c94d523a90a1ea8d0c28cb3aa9116ba1f270c984a1b2f) (br 213 (k 6 10 0x14154d0f5bd1711198a6a4251190d1c418e62bcc735d672716a9ca1a4464a49e132f139889412d4938eaa68ba1e272a2c7509a384790ec32ce4f5b) (k 8 15 0x10d43edebca7a2ab6f2ab2788d0c2ab4393d056745c5461e56a828bd4c0cd5190659c9e221ab27848a0c453915e84b5642212d5336334715596951666724e56a28b5157ce149e122d5099290925cdf2d61b2f2de49993c7aeeb585fd5588a3aa0cb6be3278f87a2e2869cc4488cd64e3543564f1127266c646a9c2afa223564f090af5067266a8b1da389cc648cb548bc94a3a2e6aa4b09a9d6c4250d97aee8792f4f64eaf91123c992b490a32d521a59cbe8e4f55551d0fa194343c57622a1d1c50d35445464394759c9eb7cb)))) (k 7 15 0x8f27c5cb1cdf088a4a8f2336ba7a1e29aa7a72aab7ebbc464e435114768e29a9cc9d672628ed1f364d547a9a8c2226fa7292a3d793150da788f35ece8791da3a4c24ca333eb7dae9e476ce8789cc6511435354768e06788dae4eb3097298ce668bf519bec3)))))))
(br 98
(br 136
(br 90 (br 107 (k 5 7 0x4de7a9f13d4f9128b13e47932bf2bc4792e22d7ec3) (br 72 (k 4 6 0x51d331628926a2c61b3924240ae432a1a99) (br 79 (k 5 9 0x5a410a696096250a1b3906fcf573358b32ad1e298969ec9323d36b912d275028692a99) (k 6 15 0x1854d46057321121565724cc744481828f1fd565093663966755cab24cd1c1325c8fa70e15354850d3ace43d890ae63a2acb330e8e2fcdb1ecc32c6724b)))) (br 102 (k 6 12 0x4cd471164d8c7529824749f51d33558c15096214c9b1aebfb4a65891564e896a4aab29532488591b5254d562266ab30dc31924a4c9176392545d3612d4fa6dbe475475789f6b8aba66991f556b9) (br 96 (k 8 13 0x11d35c205321564a22cdf0e6ab8f66ba667a931195cd3d928fa16c914c9574bdbe6b1711b67297a4a0da90ce497c74d79ee0c2fcab5ce4a4d5574dd164d5be1ae559b46bd5c6db1c45a4aa6c867b6f0a791eb9355666d9ae5f8b946d5f5b2b2bc9124c93d5c899122b93a93d53cbf418af28490aac96ae63a665211aa6395690c7431c9d2c88a90d348ba5f359c84cb6d5b20c4f93241afc8b25caf6bccc579666b8c7244b335d322acb331d5ba796f5353752e6747) (k 8 14 0x5c46d4351b1171f57264abc4dac68d8c3535170f64d9175146ca688d2c4c9a8da55e910388eab1369721aa869127b11e6aa2c9b46d2210b17123251146f172599229963cb49c972494c3324b951c5370acb8aba797f33139535425ccf55f210da1ac9b46d2226c895087d5c89298455a366da646f63a7456c8daaea7a3a97a4a9ad44a8ccd2227b334d49eb82b6aca36aaa9aa1b3910d9cdd53a324b1192589b65a12264aab374954d4d44dcf6536973317258cf642df))))
(br 134 (k 6 11 0x66a645aafc50b0246c6fa66a2589434d5534ed2f1874798ae4968d5264df9cb24648b5a2daa6fa4b2118ee1) (br 140 (br 163 (k 6 11 0x11d13ac729a2c49f2beba8e94d23a7da795926f4d4753299b046084f9aec12bd16378c1275454c9655654599b542455e6d9ae31c7b15ec1ae8d75bd5f4c9871b) (k 8 15 0x31c48a424096264b7c909c2d5494c11456f8b1385216aa36609455964a384a8b5c4faa37143e7b3b09f20cc958dbe58d8235cc96ad649288baa4af6aa3660aa35321e4e545b2aa243d6532551b78c16549cb7cc353d25ad9392c664d6c4ca4a6a963658bd34152b92054531dbe2064a31ca92bcb913999aad8227aa6a7296a66c15c460a5ae16ac744096229e98d6cadc5d3b4dc2b73948a4258ccd3d6f858992af31c9d102a96a8328f77f66d8158d1d43c87a9eaea73332728eabf5b60a3735)) (br 146 (k 5 10 0x912d4b8ab6a8b04a1182454d4bd26a5ccc49ca8ac9) (k 8 15 0xcd31c22cb555845d1d514f566c118e459224eb54b8899a896a46c995093351c2c88a54a6ba70c25c67aa8973992e222855685471170a9adf51b608619be9b4f42676923781545399e85a9568dd5d175fb06622a5514c59253c579225fccc45c8b4cd47549025ccf454b1c2e56a458c727ad562e662b357535431525ccf6de1f48b2d68ea8b04a28c15c8b9354c79994531cb93067adf15e6d97e4f56a619bf1b908d546c559ae4f566c125a9ca42b5335c31d)))))
(br 88
(br 134
(k 6 9 0x93a6b39336b59b72f0d151a4270c6c5a99b11264368f24886d6355215321635114d56a24eb5aeb548da725064a46c95495394ca2222492a659a1a31b4e55351)
(br 112
(k 6 12 0x53d0f9aa9a9ece5692452d05a51f479aab69992a87b049994acd0b335c91274b56a85494b472d67208b30d1e5ad1d0f6084a96aab1bcc357e361aa7f99aa321)
(br 144
(k 7 12 0x6b95db8ac7411be45d8246daeb1a1e9ccf457d4d60d926bac627cd74e67b1113543d6335e7a8b8d758c6ba9b3d88dbc609354b5aa6f94f4d64a29a9bce46692e5ab5e2333055ce66aa68ab4ee8a0c347ce4a6a26364a9415149f28b4f274a94f45e9a34d6a89dba2ca99a98cd4d56098357cafa733d11b52cd7af957355362347)
(br 146 (k 6 11 0x3042375f2fcdf53ea341236abad2a2ced350c95654f9699a9ca8a9accc334c156a662a2999ac6696adb6b8506a3353459311) (br 150 (k 6 9 0xdf334a1a3627365566a33b064cedbe60a87335346fa9ea1cd45a982669165b5610b240a946fa54b0cd6a20cd2d5b635b5e6711) (br 136 (k 7 13 0x13a9ca944e531a3ad49cabe99b544bc9cccd3137ebab496a1934d66d9445d4d9c9396b828eba99b3455a9a99b0466da4b48f2b54e68f350b22fccdae95d52899a5ec14a86fa445ca7430cdf235222ab2ac1141afa9a55b3437d2266d866b510345ad4eabad56146d9caa24d58226466632c0a82a89335ccd4a5668d74e56b3d) (br 168 (k 5 7 0x9c9be2a49da6d946093b3d1be99a76a3d1446e9a28e72236cd25d5aa5) (br 153 (k 5 11 0x9d1354f672a309ace546911aa4caa457b7c54da428339519bf5d2aecd26a4d5aac1) (br 173 (k 5 10 0x5c56343d3909d2e430d468f9c99a568af2a49d6a935355822f230e6aa1a829ea4eaf57e3747) (br 178 (k 5 12 0x6658d0993454557443d5e9d1844e9b68e6fce4186a39c93a4c95a91051af4b33468ec6ad2a9) (k 7 15 0x13d4c6bac12a41569da8c51a3ca92b49da7a9b8a99cc6e8f451d414d4ec75a3a83395754656a945c945548d14e9392a67ab4982d52ba29aa9e7ccfd749c9b4549fccd33eae99b1b2bb0f58c645398d9ab450c13358769a3cd42949133535b4846e8f35614a5aea8b6f)))))))))))
(br 153
(br 68
(br 73
(br 112 (k 4 10 0x4fa1e2b8e69bb04b90dec331cab) (br 132 (k 6 15 0x27a88a9a8ba5ea3965294d55654d45d2f51c7223911354a52ad0c344a12b69a529aa8d1aa52aa519) (br 136 (k 6 11 0xb9326deb09aa18d4b2ad8f3517e559864b9375798e6fc64b3a866b91e4b8ab639be710a69568bd5d831ed828d26ab5) (br 144 (k 5 12 0x192c11563d8b931cab5d56b60c743063b5711e63d353937d25) (k 6 15 0x18266aa25457264d04265725588d638a94d5ab390a0adab0ab2b4b05511ab393363aae88b98e55b0463ce4d59ac641735f45e8253d35564d537d178ccb44d48d9c9393349ccd63325)))))
(br 136 (k 6 11 0xc32fcd5304b931645a7cc5ace50a0cd4942ad0e196a42c92c2b7935559165453559e974715d4f5aa5ca6f39) (br 144 (k 3 3 0x12524b09182e1) (br 146 (k 2 3 0xaca6b19) (br 150 (k 3 4 0x15535c558df9da2f19) (k 6 15 0x2d6c0c9c5ca6f5f50d5118ee1aad04378a96a94b855b42d5aa97d942d58256a5e9ccf46aa7238481234a5aec649c9ab35))))))
(br 63
(k 7 14 0x1512722b4dfa8b445ccc44892e2ad4b12d8e6f87926ab96691d51d394d56b110cd4b4b588a7298c9415711545726894254c8413eaf5c9224b89155d25669be5498f1926e6aa7235d39888afc469a53555a38ad287118b9471ee5f0918e3db8428ce11c2ad1a25fb549ca8f2f84a4a2726bd053551e322bdbd1cce11724cab49f17e36d4b639aa5366f3918630cd62d8f6459514d567a5d1e229d)
(br 58
(br 78 (k 7 14 0xd507d345475c9474c95a5f470cf54d18e5c97f359c8bf64c445caf23052d648b8ae4c956c948889cc44afd052f51c471a255a19394bd41445654953d93921354d14686b94b3d29e9cd55c309185a094a649aa4e495244ad594d532622a3a7645e5a30ca3adeb09ad8b2735b22c9ccecab9a8a7b24a521f354464b19) (br 112 (k 3 6 0x3049728ccd30cc7) (br 140 (br 111 (k 2 2 0x35537) (k 6 15 0x6656d504651cd3723c619ecab1835b5573588f27c7330cf66d956c122c60a442bcc3359163d956a325c4d5729b956cd)) (k 8 15 0x2e4d1316a5a82adc443259a609c4244a7d0e232d0d1444e2b2a9a97c942e5691e68664c849c9a253d2f1c6222871196a4a90dec486723c9936d0b5ae46dab638c4490992add06875f02d96638c452511d51cd788a4b215c8b2154f22e463c467231d93351394458244542688b2344f226ac1244c73357264a34afa9e97911354c9504669827129a97a8e0f15acbac2a78d79e9a2390de2b155a391c9e9568649555594c93551b09))))
(br 53
(br 78 (br 136 (k 6 9 0x774653d27a83344848f25c932ad1be61919578e1c6b24be9aa5454356e7aa692f9ace45854d5bed645a9747) (k 6 15 0x139a2851b24d5305574e6763562e354c14e66a26ab29ab6b51460aaf3ba3c652f165515594d6772528451d3b45cab9b69b9575f4f89ea7d17c7ade3791e1726095a70dc53951cc9978a53255f09)) (br 112 (k 3 6 0xd71ae6199a5f1bd0f) (br 140 (k 6 11 0xdf11ea2a6f5f15f9aa83a71839560c37c6babe3a20e22a3a642ce47abeb66d9be63272639bf1713969ca35791eab) (k 7 15 0xdf2acdb27288a7a60911689c4888c138a5b7b1936d1b6444e35f156a6a5e30551afc94195514f46fb46872125e194ad4f4a3b4687092a29e93d389549c95198855c45314e64a5b5519086f4bd1784a345e5514f6229c8326bf11929514f64335))))
(br 48
(br 78 (k 7 15 0x2f639d54e113b3854daace56515f65d52a8a87452726bcf4a2a2ea3abb19272479826a9bf352867093b45e332d2d41aec9355358cc941a25ab55c2424c9a6a7292c849a9aa464792655a4dd65534a7a86adcd6722ac8b52e8e2fd9311) (k 7 15 0xb54d672a8b049cb24a8b444d67264933111434d6232d18268a23310793249988a7298c946a9be32623211222949ea64c9354e257d5b4f5975ed51468d523d4f4bc5f1bd53093368786a8ce47abc97172c712e56b04a96d89636cc328c28e3a6da22a3a65173d8d545c6345866a3c5f2bcbf55c64ad8be37a1ee1))
(br 43
(k 8 15 0xbe5368e2a987392f29eaa26fd04a1a6a545224d5822359b111be88cc440a6260a862a9119a9532d15646a9a97abe9ac94549352a6f21731d4e4d79e95f53cdfa8c8457c2fd0eca284a9bc92fa893935e7b0929e8ba1e28c51a64598b4a0a6b5b45cf6258c6458a545db62bc8f2cc5f25d571921ee10de11f39272a39932f2aac2b0417d8e579926897ed5849be4ee4a14630cb60d85625cec334c14890687a8e649ec8b2722be8eab8c88b14d928aa9a94a4a9aa9116622d1e670f6265395591683324b5916a5d1e229d)
(br 38
(br 78 (br 140 (k 5 9 0x96318b6399873b1ec35d7e61a2c9c8c1a395aab) (br 136 (k 5 9 0xb914a914d463a0cad16a4293db2aea9a9ab3926b4717ec9) (br 146 (k 0 0 0x0) (br 111 (k 0 0 0x0) (k 6 15 0xd514358477a08591c2a8ce69a30ac1504652d4a5282d54ee420bf586ab393552fb285ab04ad4e53b4be7a54543a2c244be1242686a8cb535))))) (k 7 15 0xa895341286a8ce46a8e2544c146c442d62254993352821c4555d4a5354b54d6232d2ca52aaa88cc455a9a4465e46911afa6b250a8a15826a9351575188c8450db6a58963daf62aabe4586345d1a36c8b54c245f98615e4b9526328e88a6488c5db6258af30cdf28cf63551610656afc8f55c645a99a519866385f5bd56e1))
(br 78 (br 136 (k 6 13 0x6dae450d4d928aa9a94a6aa4455916830e1306323c8e15c932ad0e19aa7a2d45c9c335be89a96aab36d8e5e5a94648c9c33d6a8ba96b4d9bce4578b6458ee50d7ec9135559164d69747) (br 140 (k 6 10 0x18e60b5435d5151676c93841af2543cdf356775906f37cc39d8c1354c93d8a7a2f3945957351c24092a5288bce4dfa2a7a4e66b411826a8d555d162c3399da8b47) (br 146 (k 2 2 0x3253b) (br 111 (k 0 0 0x0) (k 7 15 0x51ce4d51414f58228741132becf5455692153d4528343565aa2bea19c34153d5114160acb3d566ae1c3554f55953e722649395256ae6d52944fb84609aa56c5e9a304a79a2d5505395168e139a7adee12af5f546760b954ada46a87454b49ccf65f09))))) (br 158 (k 7 15 0xa1aa3392a3412722e4cd468e3110d788cd5314b435c8d88a6a9cc941ab691be6aaa4b98ea73212e21b645956c0b0551335458e93745e724dd576bc6456aca35e2235e8297c244f8ab30d4f2f8dee12869ca62a6a5f0f) (k 8 15 0x6ac442ae23350ab1c6235f49455c85090a33d9b655c64a9156e12623353919a2fcb5352362227d4f43dc219b9696b115648d4e5359287922c6d24459c5f43d35a1a9f2d2a63228ed545c7091b114bc46a332584d94295a22455d306222c31d575559c85cac31129f39534ab9a8594e29ac44a912a52b465a37e6226457aad5f5352f4d64a11663534ab908a6a732f50492c461256cdb22c8e9166dd7c6323aab504b5a8b478c94f27c6f43dc351))))))))))
(br 132 (k 7 12 0x574a9608e2a8a656525e811a24093e90acaa52aa5a86bad4852b7555950220c9f51d4b412724195a2ab214b52f4968655547af955496a2594a1306db110814856a4a84cd1d392aa8327d8e688c1668ad6156519d554e586305aee1) (br 136 (k 7 15 0x1432cd510df264c130eaa2d49937d3e23c592a35550d5a344c3a38a19669f2bea8a6ac5ab547ccae4a8a8692a243fade1355a9be4c9d6aaa68e14f9212bb2fa3de41ecab22d3e2a6a7c94d54d5432cd5aa3c64a3d642e5791b52134445afab31c2a1ba863986e150eca284c1385aa0eae127d435aaab39) (br 80 (k 0 0 0x0) (br 146 (k 4 5 0x59559534b8d0487a3735) (k 6 15 0x60aa4890b560ae4304df46d4d45d479b856d04e1304d55654d45e4e51443da25fb546ab0643191a2608d1b28c1a6890d1d7159553535c2acce45c90f183211bf5d8ccd52f0e18cab2a0a5f2d)))))))))))
  · exact (br 83
(br 141
(k 7 12 0x9da22bf2c66ba3c4f4bf9da12bbdbc28e76a29aecf0a8ced4d5050bba9b690cdc35cbb9e8c9295b2276bf23cdf85965654b1e057788d9c544d9dbccf55d8714a9cb444f53536536df9d8909b36f37ec62de6fd356584d1c1b3315166aa6a233f)
(br 111
(br 133 (k 6 11 0x1831d1464397a6797121d364d5563355148525156c1beae4bea129d17e668812748f51881275364d55649d842f53b64ac63349d878812463b45) (k 8 15 0x292b0adf1d5654d2cb4143d472665c5319e89a99ad933d3d8e91daca9a2ef7b5ae824d44a99b6312a5f0d94f4bd9a90ab2d3e8eab0e62f91e4393523a9adad4755b365b26a9e8994dd4d2768e334d12fd5629a55d1f369b15eb19375b087264c95c9024e8c927481b08d95450f4f68a1ae6e28e9a992b911a8f4dcb60919aab264ae44f9a33718a5fb0e51da28110e9d4d8c533d3d398d933d3d5ac9ecd5590856c8af475584893eb9475092bd673b))
(br 96
(br 85
(br 159 (k 4 9 0xbb2b2abae6bbadf1d5fc88a6b3927ab79b363) (br 75 (k 0 0 0x0) (br 71 (k 5 12 0x214651d67a85a1c6b2c40710e1f10e2b0d942d0e9d93b21ede4f) (br 219 (k 2 2 0x2fc5f) (br 183 (k 5 8 0x11d16266d1d6315758d4fbf89aad73d8e8913346b2c68e9f13bbfac6bf) (br 95 (k 3 5 0x9d98a01d5c2b) (k 5 15 0x2c7574dc17d9e99aac8c288c75634e45f586aea9d3c2ef534dd3f7f)))))))
(br 93 (k 6 10 0xbaa8c364854398421dc284887b6e8728daf5313e4ecd740cdc58d92888cd28c8758dc2849ae9d26a489020ca8590a548c68143a2227dc2b9) (br 133 (k 6 12 0x68945413a88ec5d3b4089aa1d2d889c24cae45897e66899594e14b57217f355754db48aed3d3f2fd476121ea39ae43c6b4ed7735c9e518e75327f37) (k 8 15 0x121254870a366ab24cdc284a744093d709325189aab288cf55143ae46ca8f61172b0e6c84ac73713d2c50e1b83721e873d9665197f2feee57d6c1cc875dc2bc8738572b0c7559b5857daf56172af21eb66b21e278de1b2435de9e1b8b14b88f43d465784890ea31329d2e4b69b89f3146cc3c8ea7264d9c4e972b0d1d37358d9314b1cf4e62748128c8792e57946b918b614dcf61ec4393270ae49d11da39b3612eaaccdd673b))))
(br 136
(k 7 14 0x2de55c9537172a9a6e2fcf23150a2fc6dabd224b9572d0a35c8e626efa9b95739151254c5325b618a58e5ab99eab2bb1c2bbac6aca749b937c282c92b2d47447d6cbf628b7aa687a834f26f594764a4cc8f504bf56d6936c70cf66a0f68f2ad3752b34334952c4bf558d61eca34d91dad97629e21ec6b90a8dbec62c6851767eab19a9d54e7ad9)
(br 86
(br 85
(k 5 10 0x11d364b1163350b1669fc851352543166a44971b29d10e2d8c64b8db9f8be5f8febb)
(br 78 (k 4 9 0x324d12446908751b849920421d9240a6cbb) (br 64 (k 4 6 0x8513f2fd47092441168aa0a6a2fd0aa9) (br 71 (k 6 11 0x28db2b90af9d831cecaf24cd624ce13d946474a5264912c5b6cd27a54a16385092bd46588f6214972a4b16daf49da163d926cf) (br 155 (k 6 11 0x15e9fa8cb12165ddd4bf27e2795e51976db10b98a82309a27087c48976549b22d0ec2bd3f335465f90b2edb649) (br 92 (br 82 (k 1 1 0xbb) (br 93 (k 1 1 0xe1) (k 5 15 0x872648926c9f97ea31fd391b64d51d669e5092149125c335096490eaf28e1166ad910aa097aa9))) (k 5 11 0x679b26da7b1d1b69ea2f652cb5353420d9e6ccec5dc2d35)))))))
(br 81 (br 155 (k 5 10 0x17714737dbc8f0aeab36525535a3a66af2665da72bf2166b9773f) (k 8 15 0x19e6ca7b3b5ed6b0bd87c2c2ecbd4dab236c7b2ccbb6b9c28e93f2fe128119e384d742576334992bd095f8d72ed669d0e14257a668589a270b34bd1ad5e59a3cbaa5aae842cbb27d3d7f1fc4e992af2fc452fe3f996ca17a7092424dd4969524cdae5f99a6c974a3acaad9b3399a8bec748ecd559504a7aee6ba13535bcb797e57cee4ab90992f4e1b596b56c9b36eee55caf43e7629e6dccd394f53bb2867c76b25bd0fa9a9a33cd919f339a94f0cdd9936a7a770f29ebb2aea7aeeb5c761745)) (k 7 13 0x1764e99ab9244d1282545418e926d90d6558ab6692e4e8db57a3c579224292e4093b2adb25d0cd27c9d25cbb5c90248551505b2689927b28e9ea828ea8a4dd451d4a5579564e88eabb5118443d9ab15044b47966a449d25c819292a99)))))))
(br 95
(br 160
(br 195 (k 6 12 0x58cd70c12a48dc267a9caec4954d57577510b1c867aadac48e95d4f6ea24f8d4e51d929754a96b56e6ad90d55d95119cd68db3c21371304d790abab1a370b2b66da165666b33) (br 45 (k 6 11 0x5c4d724aa6aba2e4a94267a58d39adaec549be60ab6b123a4f6ea4f6ca6dd1d4e52746e4a4f52a4866ad90e6939af331634cece58ede6366e58e9f0b) (br 15 (k 6 13 0x11d4e55637ca34dab61ac5756e768db64db2deb2925a894f49d179e96f45eb6bb156ad9275ad766dcccb3aa658ede9ba9f0b151669522ad394ea36cf) (k 7 15 0x17557565494d509b85a768d8a96db5c848d54971abb19eada16b2a66aea6ac92769a95155e9eaea6284dc41d6ca52890c2eea6a95b4f66b63212da909cc97556551425723650916925249512b9354cccf398d92a5094090b364bb6390933ec26ac7499aca9aabb39))))
(br 94 (k 7 13 0x4949f354ad2ac4de76bb8c920d1d4da9e3aa8c429564a9324ed7753c7f51b7c56912a91bec51325495a2adbeb12424ed5f54d175349dcf4ba474d7408a346cdf2b5924866ad908ea4446d22a551952cf) (br 72 (br 144 (k 4 7 0x968b1a691b528b1d3e6b0b5449aa2f33) (br 172 (k 6 11 0xb4a8aaeb14b123b512a2a2ac69fa768e965476625754537d259ac2ca2aca92a6a45d35aea633322254976cf) (k 7 15 0x295851a32511d8599e99cd4c527628b3b45d9242e9a2ca5292b0b224bb16b92aca42b646091ec533cb98e89fc2c92a2ecf2768ed6c6bcce6b910c953ecabe9624b6764b50ba9a2e24a58d94a55f517b896b42c92c5e9a14a92a66a2c2c51982bb10264b6425b145db3e3a2baa6cc44092b1d53e2367056b049b8598a49d622b55215b3357855b044a94aad46d76db))) (br 171 (k 7 13 0x2b33d4cd5b2b6a89b2355599ecec53cd758cdf9e99e35ccd6c91751525576b653d5d37db7b7a673529ebba4e6357135eb3111b2c5ab626a64b66762b2cdaae662acd92a59e2b69dc947d1ab174cd771d) (br 172 (k 0 0 0x0) (br 39 (k 8 15 0xd554c6bac685d34b1a724e58237cc1589b33524e4e69f111461a2d930509558d9258c542cb622f8b6ec296ee2fc2cd6364c15d9b71d2eeb1a4e599391b26299f1d58d564d539316b38af49cb3adc74d626ad956ccf9da36424335464f94a27d5659c7563859b62e51b2c4d923a58b042969ea9a9a9da8d115debc6aaa6334c13666a4c55f53d2788963514c72eea79aeb1c2cdb8e91d4e4af49d632cd3b23ab19670b46c8eaa69da2e88aec354ad5d98257b6f5fdb0adaed0b274cf5c91d6c939688bb364df588b121262aec5db3cd9163499665d9b75b17636e3a9accc5163ab18ea5dc2f5fc5) (k 6 12 0x1515c58da7ae4a515142d8da79a2cd1373459b632223666b312ca88c9c45d92364c9a69ab090b328ccd858c54d85194a4fae4c7355764cdb71d)))))))
(br 107
(br 109 (br 98 (k 3 4 0x2a497304bb) (br 133 (k 4 6 0x2be13e9ebb23c9f19a9b) (k 7 15 0xc105f45d724f9325295a5492e6699440a454103ea6341266a8a4582515335454746d9a66541146911353568ea8a7aaf5c8a3a5c8326d7ab115fa089fae64a8ba1229f414fca0c9509a88fa28b5f4fcafd3e6653c2f92f334268ebb))) (br 93 (br 102 (k 4 7 0x8894b1b4dc588ca4692251ae49d) (k 8 15 0x21ea7c2d5133c6089e92a23590631b4a95650f75060c9517424f645d331bf32ab8a55e92545c6f4250e13a7b267572f5412089d2949f3d07d45d41314b92f5092ae5e91743aa5aa24c910829d2bca960c84ab97a2826f45c611f86f24c409fc4f0de875688117aa089ed5299331f5175053925a5e9b325388ce8da2221c9724c1d4de3ea2f8f5fd3f57c4b92615c3caf60ac44755951cca6649d27947ab9222deaf9847fa08cd93d0f1fccf928912a4d92ae48a22a0ccd473ea12a3)) (k 8 14 0x2cccd242274c92b54666b3c2cc9d5167a9099a1fccf5194558736d9117908a566b142b82bb654615a57a8c7b03ea8d3a489b2548a925acd9e2668f3b023d459ea8e4eb3562294812a5b25997a495112658a9b084d5d9908cbd6a8b1274a91523c90e5897a9f09155d3e930995c95a7b0936a9729b848ac53ab36089b24aa2a6ab1163750b960c85b230499214ad1524ea6ccf66c2c3257f1bc47b35369f8b126c7b3155e678bf9fcaf4fc5d4a53e91e5499256b3d471b)))
(br 89
(br 144
(k 8 15 0x19b4e50f15e8f1a2a28bb6385db1d37274de2e5454dc9d4f94727d394789faf852a4b7166d3951d9e13acf26d5e28ed187a8c85a6667870972795d8bb8490a0be37aec5da7c8f43d2e117708fabb26d093453a4cd1722e3eae509266d13255e2ecd1424c9638d145d334255727a9aa734154b543791e5643ea82379a284d1cc922f632c339a79634ecd1af8b9878a8a6ebb3155ec10a3cecab5c8c5364934d86b24c9b57a12df)
(br 158
(br 162
(k 5 8 0x2a270c74b3a4a384d18edac709635f5648e976b1a1f3b1764f9654ed3187a3b0b)
(br 183 (k 6 11 0x17d2ed652adb315156e3ab2ac76b23b5f2d6bed3459d7158efab5cec939c26bcd955e765ae628ea134721e495b2b4abb35) (br 106 (k 6 14 0xa6a8243d6351d1ddeb324771a1771dbab046897a4753354d4449d82851829d070b3e3a66d6b8ba233928e85b332d) (br 99 (br 204 (k 4 5 0x2bc5dd8c5d9574f28e55c9d09) (br 197 (k 4 7 0x29eafc757158cbb2770f) (br 218 (k 4 6 0x56a74d9156cf0f64967649aed0b) (k 7 15 0x1095f4c7a6a58caf274c14e551be9ec629394278a3929e57a4e4f2b61ed113857658d09cd95685ebca7abe6fd5c8eae2b1976a3d049cb4e4252de289b2acbb42f5e5455d42683d12b62d9365d956cda17c3)))) (br 85 (k 5 9 0x18242df49d33ca937c2bf1d58d826793a6f9538b) (k 7 15 0x272e110b5ee9ec093598ac651e129386fb6451d1d9a9a2c12a428e7b2f6d64d97739be8bdad685d3c9faa25494f6095f1d38559424b5c9f862ec9d42c8ba76d91524cb3cbdda91d5055f4d4b19b2b4aa2549119cdf74e2770f1826f94654a131d14188946bb58f16b9))))))
(br 172 (k 6 12 0x37cd11518589bd95515d9474758a244e158b043057662a1449d3737cc5aea4a9a8b960a741a3518ea829aad2a92ae4d51d5189d929bf4529e9f9bf09) (br 186 (k 7 13 0x56a1e3ac2c98a735133c56b6454902709b22bd3223a64a1f0b15ebb274c5365826fa5427d0910f6099275276164ed6b27d9b57d3f43d761c29d4b49932452aa59e1358ea72a50a92963a81325b2a305ca8cdf4e8515769c992a32b44d5415cb7db2968bb54899b8582b1) (br 81 (k 6 15 0x2a24e9b2aeae545276dba1ea3c9d3128ae11315150923a5164b4f19f77858b63587bbd858a1eb65ad5f5354151c5ae9eaf8dd7621e47c2c7b4d8d923d5f37cc3b3e76504a2a76cf26d5f67) (k 7 12 0x2cb314fc569bf454ed3321688cb44b58a31ca98599e5dc74a0941a888ea1ec131ca9858912eca9678b9324475724ab056933cad445b28715a889722e49b6f8ad3557637d524c58230545708b28c162a8b31176b915a88a9460b86ce3551115a88b646aaa443d675c936df1c2c1dd92d2ec9d2a4c13875ab1))))))
(br 77
(br 93 (k 7 11 0x42457d04ab97a3368248c949eab248c443ca82359453e9454e5218b8c9928aca42652f54184b541bd0e2a4913c92a365622c4872949531d9aad282929474f50b02c97a78a79bd094967eaf85497b09504fe13a6f1fc5ec961ea3) (br 108 (k 6 11 0xa3ae4444df245724f4cd568812955237d461f57ac72221219a902b92ae64ac4a9504916fa7c47845928889fd4f23da251e1226aa3b3440b1dbeab) (k 8 15 0xaf224a9354639beb929eacac6a6887d352d9da223555d3345c9aa5e9b7352968e3449115e4f9b6c914145d52bdb295d2835137eb613a4b952ab28ca0abc369a2b936cd52f67ab102269ebfb3572478b92445c912a792ec9335460a33f922478be4fae4cd6d821c7f27d5acd2a49704ca229f18cd1669524bae4d5558a327d7a37cd5122a3a1e1bf2136d92b913d225be4c95288a7c06b4090e4eb7c8f5ca8c4fa944faac9e84fde5514f59a37d0f27c254a88f519b62546b36cc23353aad1213fade4793e87af58f0b22e92a362649f24a4cae4bd132ab6382658eb92c5224b93a3551b5486f2231746d5d4955e1124cb34ac92a90a448516266aa43692125522af102204995cb1dbec5)))
(br 155
(k 6 11 0x22e45db285a664cdbeab1cc4895aaf31c6c93e4eefe9ca8e9994556533276c785a8c579459993b62a16db)
(br 53
(br 71 (br 109 (k 3 3 0x21c51562af) (br 73 (k 4 8 0x2e45f9996262abc67a1e8ea1c8eafeb7aaf8b) (k 7 15 0xcd0734f92edf24a68868a457a12d27676b9475093341d572736fa8c8da663f98a4b93a19e2e4cd6f8df3b21e9d912679cd46c710f20d62106b19991262abc579ec49466982d12650913951d728e8d2848b151d9adf45e7622f8b2f8d933d179389cb648942d0e2c55eab))) (br 179 (k 7 15 0x5f15c9731c5fd5f4fd56132cd4992e379b66397b64d3f67ddc55a1cbb2ee1beb928a84b54a2a7462b1eb62c4a9a8a489b4a0922952f6d63455d27341494370f66137d1723a62eed7b558a51bd7651d458dabc4b9b655a824c9473155eb79472c4c542cde4b4d52659f3b) (br 47 (k 6 14 0x294af1824b9264f95f43d8e5799e4c9092bdbf3d222609326fd64559474cd515fd5e4fa1e679bf210955593e638ab295765047b57b34db) (br 35 (k 6 11 0x10e93a7d6f2ec4764e4ca8e8bb3c5dc3c3e8b59775f99a8e848cf2c53368a1eaf0e64395edf15e938b133cbb2bc995e8c72eeae564b121721488c757d0f19ccf5dc3712cf77f) (br 23 (k 7 13 0x51d1727693a2ea3b3c9d90ebb89523a7d45d0913a58a36d157d7c8ea4e849a36f0d1578e6939fc8ea4e354fa8ba1260a7c354c7578e69dc3c3995edf18e36eee5d89f5acd145d5f1aacf43e76162d137d09578db1b6c746e4f7f) (k 7 15 0x61519aa4ca2ecf43c4cd654f6be67ade87a2e848b168abc5189739aee33d0e57b7cdb19e6d8df05c3f15d5621b660feab15c6f25c6e638ab33c6fa7cb5a5cc72d6cba3685ddce65d88b8fa67264571328ba7c5d8fc4f9bd0f9d84c9fca315c9731c1fd766f0fa8b98e6da7d0f9384897b250914459e58b448e93adf4255f7f))))))
(br 47
(br 65 (br 109 (k 4 8 0x29e378fe9faec2b4ab25d76c727c2b5770b) (br 93 (k 6 11 0x4246f4e95e5e956c11354953a57a7a52ab3110a52786f1f509438531f4f22bd2ad514a668f24aa14424534a8f24250ead) (k 7 15 0x6c8af678af99b1c570d9314cf2835123aa0ccc52d1d9a33caf354c52f52a304df9085ca4d0eab0d967909a3cec5b12537d8a4b98e37db31b027d5a52b34d50912a49f2b50ec10ce47b14bd5589f6792f0b))) (k 6 12 0x2450e4a99a1fd9e182616caac73048a1c951b2cd33d5639b7c49abcc70ad5793e2ac9f628c753e16db))
(br 41
(k 8 14 0x96af17acf15f2454751c6c2c4d133cc15198f0b18e5b19e27d1d43e168d9cc7b049a8c4f18ac7a790e9d89c922b157b6c21c68992a30c95cb361649a3618b1b19a27a367b11e44a9f33578a33345ea82af1b228d9b0b15e7b678bf9ed1b638cf048952b93555e47058b551b57ac61ba762f32e1ba8c9f8de3399e12ad5093244c654ae55e63d3c9d86eb1a4e57dfd7627c28c9693922669fc12d623fa3cc501e9331c9daedb683)
(br 35
(br 65 (br 109 (k 3 4 0x378febb17aa099ab1) (br 87 (k 5 12 0x33d471621aab1274df33e822c5225eaad5b121495090dc6fa09225eaec5d9bf1b) (k 8 15 0x4797a51c2d1b09aa82b9445b24e856a224ca4a3ab35621d4932744aac5a26a9634e5471266ca3d3f1224499a4eb7c6f9329f60822aced92c57aab0df1fd3e4984c8fa6fb3556518b92449364866d0491588912e4df27d7acf037c57558763db66de366b63f9261ec355c2ab67839a4eab56e66c701b8faa9a8a21c935c9aa63d3c9e07d9aa2249a1e1e1b4a915ac746c8eb54de1bc308de3e9c243a8c5c90f111723eb559e49cfebb))) (br 109 (k 3 4 0x90abc57ac50b) (br 61 (k 3 5 0x5499e3faacc7) (br 73 (k 4 7 0x9642d0e57aacc733d1b) (br 57 (k 1 1 0x11b) (k 7 15 0x5e98ecf0ae2e4913368e10c571fd176c9272be661fd9eab0df5b0911fca311d56511438cec15589614633aad3e6798f0b0cd33d571b0961d93b12d4f15d174cc589b2608470b5599e638ab56d1b5798c6697a15c7f4ccb190f0b5590b3653e6393a5b))))))
(br 29
(br 71 (br 109 (k 3 5 0x4b95eb13150b) (k 7 15 0x13b242998b62a497305b23f9122c47f344a910e58b06164949962aac1b4a925c7f2bd567b1cc3d8334da54a1caf55a4c4ec7b184cd37d062a52d55b3c3145eb3c3152157a4cf610e832bd278d8d933e7685b1c1728498266a4e43b64b133d56365471b2572746397acf9d8cf2be36a3)) (br 167 (br 109 (k 2 2 0x31c6f) (br 133 (k 4 8 0x13c570fc670cd219bc27aacdf156cf) (br 157 (k 4 7 0x9089951d9acf11d2ba8e4b92567a1ed9) (k 7 15 0x3f1bc4f2f54119e9f98c6a9824295a93033abc3715c4f19f412f756ab0c6a9867c756355e2ca98c65dc270bcdf33d577b15e67a825e8af1bc3f2226ab3d3f5ddac6792c278865b19e3654d51d8e10ecfbba2e33d560d1164bd5799acf366d67b)))) (k 7 14 0xd1185466a9328bb3c3ea1e8ba1233da2af15edf36c1bcdf33cab5dd0e258df25d3f43ec6314378facf66c8ea6692a2e6faac6798b5b15a1faed1b578e6132cf1be77672caa2a6a528bb42cd91becf3e86a9b260c5d5d1632537d8a2f)))
(br 23
(br 71 (k 7 14 0x19aa31626299a304b1334c511862d3c96364892c4cd316760c2d9224932c4cd43aac2f546398a5474c58585e92e363d9262c4c555b3c19a3fd1d3924556ada3646c7b3553a628ab56e66af0a324cb6398a385b1c294af5885bc97a7a8cc78598adb) (br 191 (k 6 12 0x18aab56d1b1ed0b10ba78e631cab35452a3b25424d19da4e57a8cb18ab56d1b2ed5e31caf1be77670de3f93edb) (br 203 (k 6 11 0x63a36a2b445799e614248db7c2bc7f15e8ec9533308618b87f2be121ccaf6f8d443d766f8bb9989f859b2176a31ecdf3559e7d182aea361f64a4462e229bec5) (br 167 (br 111 (k 3 5 0x5799aab12c5b) (k 7 15 0x2ca4294a9aaad531b6c726a9cd14578c725c67156cf43c5dabcc242ccf8b89f25ccf1766db1c8a2ac5b28e4ba1e5899f3b42cdb688c73788c42ccf8ba6613caf848c715a55b3d0f2bcdb3081ed021888a5e8c6bb24cdb27cc7378d43559e2acd916c44776bb99945354ab27ccf859b67d1aa1bd82c5)) (k 6 10 0xde8787b67aee870df6792c519be549562da367327ec78de4b98e6fa1f630a3ac43e9becf31556ada361851b5dabcad98aa39a2282a31ec96b559eb78a0aecc751cc533cdf3b)))))
(br 17
(br 71 (br 109 (k 4 5 0x19a62d1d3314f5198f0b) (k 7 15 0x27d625ea8d9e3f8c69995e4b09e10eb9518a36798e31c2c0875cac48933546318a36396c28e1637c7f2d9cc6ca666795e7b04324e21b6489a386cd1cae19b6349caf3f94727d8a2a4418aea33048b9be87087609634f3161610d2d46d9eab)) (br 191 (k 6 12 0x219be9f31c9719cbb1bc669b23f96237c571bc678587f1bc7315c6767976a31569d896ad8f62ac7b56cdf678559fccf19e16332c65d8bb578b7b3e77670c54f8de85976db) (br 167 (k 7 15 0xc5558b69dd1c55962570ad314af3d828c71354df1fabd3b31c5755b3c18cab2782b4868715c676791719c7e4247d57aec63d7b06d76c58973311d6786a93c5ea7c1cb7c5733d564fc670fc7b33d770b176db) (k 6 11 0x43aacc70ab6798e4b9cc559b63792f632c6bb0c76788bad66fb3d7b5bd568d8ad46d76af1875bd9f3b))))
(br 71
(br 109 (k 5 9 0x9095aaf04b25e9eb18752455e9dac45192e63c2c15e76c5) (br 85 (k 7 15 0x11757c6c926679624a89092ad92c4c533c9633d3366d3c1263fb64c525d8c1a2a3254916c8a3355124f582122b9385626698a2726728c831ed9f3b0ae3fa2e9989125ca36793d485b32718219b474e4915891262abc474ae498bd354d12c4a79c24f87b56b061687) (k 7 14 0x5ea8c636786fa2ecf4f93b315335784fa3aa31fcaf4cce64b18a3546c8febd0835c92237ab41e572b1518b14b8a36788763c2c28ed9122b13354628c7f6396c51e36b58a8ace8790ec785a4c629b29990e2f59e31d2619a43a74893155e7b)))
(br 191
(br 109 (k 3 5 0x6f1224ba4e7f0f69f) (br 179 (k 4 6 0x63ddc5dd8c4268e8eabc31c6f67abe4255f3b) (br 81 (k 6 15 0x99595755141c266aec2b9767b46d0b574de182589bcaf1fcc22be124c83716caf6f8d42f59e33d8e4ed275d9be5796437cc11be16639b2156b131caf679767d) (k 6 13 0x1f8ae67aac8799ebb31c0df66a42cf19ecccf4c52f556ad8c531cab15e25b3cf6314b18d83faae1633))))
(br 179 (br 98 (k 4 11 0xb13255e4e95263b5455b051b264df) (br 62 (k 5 14 0xcf14758cfe43aac3551b37ac64392ec7abe9fa1e678febb0ab3259e58ab69d8565da36af) (k 7 15 0x11b19e6cd942127099541b2e54451545da1488a36a52174510b1ed9e8d9261fcc11be8755843aac5b56d3b46d8e6d86f31ca7a128ba1d630a51be9eaf99f3b5d87b2ec3d9bd1b17709176588dcdf578d41fd56379b64b92643c6f2747f638bd678a0a2e8758c67ced7619e23abdb466692a2e1b9beab56c58c6c7b1828daed5e59))) (br 167 (k 8 15 0x33c6351d1b347218c531c874fc6cb7cae21caf1b257b7d264751151ca3e3c5668e5671f7b0c58ee2e66354df03f519326f86f8d55a6715e51a7c5767aac3395e678572b3330c566a42acd1c31e66a3adf7745ef618aaf10e258aecfb582ba8e1fa1ed9068abcbd5195a6ab3e767b126c59be5b26a52a8a1bc21e9c578de1c89fc522e998df5715190ab266a4437af46a2c47925448a12a30e1519aa60c8463b34354de8b88b592c95f0ce4b95f47364cf3e81babc3f1bd8abb17a66825d464f4fc3f19c15c863d9bd763245cb14bd4f93517662859314d98eac64f15d4723a56ac6a3b7c6098a5ea7d5619b712b4c919a6cc759f0b04f5d912559261626293d2e638bb224b1354c524cc73784fd72a2c2d3edb) (k 6 13 0xc743cbb24a1f68228cb9309a26a9328bb3c33d0f45cf65d8cf55a368487d4cda2af13e2b8ce36489275561470b33d0e21266a7c5733cab25ab62da3657b7cdb))))))))))))))))))
  · exact (br 132
(br 147
(br 133 (br 107 (k 4 7 0xc5ccd2d0bbacaa666cdc57e3a4cacaa6ab33d) (br 155 (k 5 10 0x17664a76bf21d55193750bb5569acd2fe64aab592b33d) (br 167 (k 4 10 0x56546b31e4cd36cbf17ab2a9aa9cc5493173d) (k 6 15 0xac86f6d9594f5675b06ad255d565559d9554ee9a98aa29e955475514f6d62b33b555515353dafa664f6e6bf)))) (br 103 (k 6 11 0x11f5b236559764cd4988a9acb8d19d8bb3265ebf08f8eaa631655acc8f97d3cac9922e4d588aa6d7) (br 108 (k 7 15 0x35cb353c3266ea79aea1b3450eba5553750d0268afc9ba9a99c845566e99d6470581644a13467aaa96f2ad1ba88ab46e9a566923346bc6c59aae7e566871d11d264c95557e27aacd6d5559b162febd3266e2fd6fa1cec474c92ed7ec591d3268660cbb4ce9f2f) (k 6 14 0x325554e4d706db54a52bac92f6b62629be0d951d55f53448ad6a18f733888d7159a493f525035b2f63a276b397aec484b5afe9be0c7b5d84d97e59a9eafaee5e5263b511591834d0ca5ec75773d))))
(br 133
(br 155
(br 100 (br 102 (k 4 5 0x6094a5117e53a6431ee33b) (br 165 (k 3 7 0x2fc9f519b33b44553) (br 95 (k 6 15 0x28c9d4fb4e54646a7dc5d529ea1ab3ad115b891488ab399060e0d994548b85246acd74d114f5198ebd) (k 3 6 0x67d59a7abe2cd3ea3)))) (br 94 (k 4 7 0x14d205233549eaec91b5c27d4627cd72d57f71) (k 7 15 0x5f9669f35c6cd5419b7135d552eeb231ccd2babf918a1be9a23ad345faaa68955266b2a51515fab2668c1a9f535643351abe8eb7117e9e9671d6e35f4085f99ab3ab371228ace64b3dc4b21d45c4bf2cd5abf8ea6b9764519a9eaceac9670a2e29f27aad172d7554da15653966ad2fda31108f53d4613b408da68a446b93c5d995c51825de0d7e166bb1775535eb230696d5)))
(br 175
(k 8 15 0x9eab33b52cdb11e99a9aa49339ea8aa5d3cc5a8a339b66f93b4f84b1ccfe2ce7f53c48b7d3619c7f25c9f176db2966da6cbe2b2ab36c2b58e5a93e6d946325596fa6cd628c9b304935646a93b6097aab27643911565363d926c736d1f430a55f53d5655511d31d46d38c75651f679d864afad3ced3dbfae6159ceaceaaced45a7833c8f31d473b06747d3e661933b8d96f51464ab33b192acf6cbd176bb92c5f28a5ea3687091a2ade5ea6d4fa1afc9e95ba289b2ec5eafe86a786b20cbf2ed6768d4f50e66d7)
(br 171
(k 8 15 0x644db5cd5923b4b46c2df11b89555d56752ecaa991d326b3431595599e1be37b24bed3d59538b095acf2b251a434f081294c9486cfaf2ce90ab38b056d9d46a5a4233c5f35dfd665a555a195d6dd7167cb4aaa64d9caab36b73b05199aa736e9e15a2748f2e4d5a7a8c6b5994f31d8b565775be87332862e6b328b4f50e3a53f522cead9371d50f3629f1d50d11c698519c9350d5b3d09fcbace2f4b3a799e568b8ab34f2b6862fea7b049d172cd9e8b91729ead68ad7)
(br 183
(k 7 13 0x8329441a6cbb9d84dcee9691a66bf063afd211eda723e7691a66b305dd4f66398c99dd0c9994d2f6868db5c37d67b49515148ed9caadd686515679188d29b439986c9435d9bebf3c8b3c74d75fcd6d56962d65edc54d155a1a92a5c46424eeb20ca278f6d7d0d3b4cd9b4f)
(br 187 (k 7 14 0x18e52d33b5b2603fb731e865f55b48d4b0912f58f3b51afc545466697e6ba96adaa62ccbf5fe76cf1434ed4e63856e76a324d4320d7edf246a5a86d394b1465fcccd750cce52d431b828d595997e6bccdbb52c5997ed3cecacaaaa9d0f0e2cd4b2865f1dcdb2ac608b91cd46d38f6a733ca1b5d2e0ab5fced235148317ea8a8aa5d0dbf4f) (br 191 (k 6 14 0x1af6b2c207d611aa3769cc75f91e29c4dafdbf3b30ea5d4ca5832696bf23e771b33231f4ea9a36236bfc3a97432a6a5b0f230ac99b6948498aab4b9daba91aa29e99937d5319e874f) (br 195 (k 7 15 0x2961aaa39daccd726635f1b9d91ba1afc9da965353ba1b7c1466fdf490e2da7090a9d46d3d4e7654d4b2e64628cab05650361354b9518f2b326211966bf35c6de9e669e8a6a76d5169b8ae436d59b4955b9acebad4e874f) (br 199 (k 5 9 0x23b4b5657154ca5d0d23166a197f330dba2a969e88f19c5f146d3a7ab32fe6652e874f) (br 167 (br 111 (k 5 9 0x2d2aaa96bdced235153d159326e6d1b2eb3a9743) (br 51 (k 5 11 0x155aea42b4dec38eb32fd971bf59e0d46d3ccc5d68aac8a39999b2311d5199b4b28ab5a9743) (k 7 15 0x27cd73649d3042fcb364666918b3a5a8caca4628efa2fe96b994cb9e9c8eaaaa5d0c28da770ed29097165cb8d9cb89b77347555a18c1a8d43998b5b071d35d55a5a5c50c53c5afa3db4ee1ab6b9ad65ce96371365a55d09727d664197f3328b9148c8e94e4dd2d466b89fd397116199a92b4a7aa2c74d747ad79f))) (k 7 12 0x51b1c9e93c8f9d8cfa8e66a5acc478f6d71655aca3a594b918372f4c723ca39986b1779f07c294c952f3f1b69c4749e56a3c56d46d3a36c79d9b313daf4ecc7a1afc136a714647536bf9d853ceea64755b55696564c94ee86df))))))))))
(br 161
(br 157 (k 5 9 0x5aecebf334db5644754d242c92caadd6536535592a8e2d92b24c91ba6b1a56a3b3d) (br 142 (br 108 (br 56 (k 5 8 0x165c11b46674eafa04304ad24556a68ea5150ed1) (br 49 (k 4 6 0x53587564a2a935f19288cfc5f976639572f) (k 6 15 0x5f9cc5d94e5f71c5fddc8735c1568dd2db96459b556ca51549af8c9a68c72a345aca6c5ada2ac9022654da8a22608e4bba5ea6abe54622ac911c8992566aa47136526be3aa9a55))) (k 6 11 0xb7a3660b23654bd4556456732c5adea5aaa52d4535ebe1ed5b36cab53ccc9fade565654f56ba78accccb7d4545978adcfc99cbf362cabd5c549c895b4f6be2674f57eaabb)) (br 136 (k 7 15 0x2fc9797ea6ab29129c7b56d5f29e535515699b5d921648b96b8a6aa32152d59aab644896b56cdb5f9662acc72fcb35694edb9b253cbf4dc6da9cb36dd762fcbb4dcd929cb36dd922bf773165f1cf3636daf33316c09996bc8955c7b29efe2d6bfe2c4df1db31cf3629c7b66d762e5af3d) (k 6 13 0x534bd35453ee3af694c915a6ae3444af79b644ac99337093a794e53d5f5654d2f5765355a29ec5dc592db8a5e2f37332d65285ea6c71648c956b645db1b3d))))
(br 175
(br 107 (k 5 10 0xd51aa5cc454d15754622a6ccc0a647a4cbb55e675353d4b1a18a9b25c5212057737) (br 77 (k 6 11 0x2f47d2859256aaa4ed5b53e3a15a64cdd3d52d3f88b64ada7aa78912f53d9d8a11f65e4bd3788aec6a9b649868cec38d4d791a355285922b650a9f3b52eb22e2c29a3374f54915b59d7f3f52e2315) (br 63 (k 5 11 0x5d98e558be3991f112ce2ee6e59c8f99a962d6adcfd39272bb4f54b4ce3a1f48f1b7674de5ebf) (br 155 (k 4 7 0x13d36445ab69e9b22fd855dc453b) (br 95 (k 6 15 0x13346d2f19e33cbb56c2c2a35ae76a59459f9be33cdb2ee5e8d9ac679f6ce454cf4794f46c99afeadaae2bac98aced4d446aa8d) (k 3 5 0x9da9a88a5e8d))))))
(br 168
(br 151
(k 7 12 0x9b36c56aec5ed9b3d97624d3d27491aed36b32d6a5891b0f9b5ed335acdbb3afc6d9595c6f6c1ad65fd8dc8a4662d233192336d36476974f1712f62a6c9713642cd379b64888dec8948c564d650a635353d763269737)
(br 142
(br 153 (k 5 8 0x53c5f9ae7155c4f4dba29566acfc6b97e9f98c6ba7e7f) (br 141 (br 171 (k 3 5 0x4fc3467ed95253d) (br 183 (k 3 4 0xd76cad33f) (k 5 15 0x1675acd756e7e9eb5e6fb645faeccf65d8f19ea5dfd77))) (k 5 9 0x2b26dd146c85ed1576678cdb78b35586baedab3f16f3567f4b)))
(br 145 (br 77 (k 5 10 0x146abcfd4f52d4929f454e44fd4f6b93f5bf36222bf53f1aaab64147679fa9ebb) (br 63 (k 6 11 0x2fc66b5c5797e67a9aa5a9262663675bc2b4a7b3b465f8bfb9cfc2ecdf5191b2ed7e444bdba971534bb66ab337) (br 49 (k 4 6 0x9fade5fd9c99a8a98d3cb3aea5fab337) (br 42 (k 5 9 0x11123488b3d950439a28d64864b3d4b71564d5167b8abb4d) (k 7 15 0xbf2ceb32cf8b2ced753d37059cfd315facec586de2d576b94ba798b9becc6dab633ecebbade4c69e2ee6f9726eb39766ca677b075a7a7e264752f62a4fd4f678a6afd3735cbd5d9831646d204d16c8ac5c58934592ac93f52d37889aaa686b2249329caca968db3c2f69e619aebb468e46493f4dd4b88a9a6a9a227e9ba8b1529e5faec8db3d1a47))))) (k 7 14 0x2fcdb59c5fea6ac85f99abadc55954d762eab3dc62b372d6b48668b35ddc66f4f2434b167c5adeb2aeea5ad74905dd4d599bb0ea7a973d26eb095e1926ccdf1e678db4f67e17ec935ece0f6abdc69f33))))
(k 7 13 0xbfb3b16a7ced1b1665357ea7cbc2f4d1a6a233711d9d9264ea222765f3d25e6b9119ed9491d6c344a16495b4b5395253bb893bb2aa655d2d2cf3bac9378894f3248314ea7ab65f150bf53d464851114288c5488dbd654f65ebb))))))
(br 138
(br 133
(br 107 (k 6 11 0x1aa47c84cd1769b99b11111a48b0ade9e91ab1444d5acb044dcd546d82c911147a6e504b1a2a36d9) (br 102 (k 6 12 0x88d9dbe3799e8b93e87a9c5d9560aa9893b532ad4ea2d3c4c54f13a4566585649b2182c93664268a22bf13164982505b26895352c64d3e2337) (br 162 (k 4 6 0x1494855b11b64a82cccc551) (br 152 (br 67 (k 4 7 0x2369bdc59b223552ed0f) (br 62 (k 3 5 0x12127c88aed5518f0f) (br 57 (k 4 7 0x266a59936743c33ea655d3ca59b737) (k 7 15 0x4dc364c94dd82c3aa34f10f31d67a5aa653e2e3245d9e4d99b864d25414dd4b8da6c366fa31c5fc6c5f93f3753d923048f2acc7accec52d7e1926ca6e6e236b798ebf56c3257e4fcde7654d37a79042373b52d7e59a1e54e9e324593666e4b11b4dcc8dc54f64971a49b243c3069e63b26b229ec9164d9a093726e225513352ece87860d4caba78304bdbfa36bf36e6e5f1532ad1b4dd6230696909b669)))) (k 5 9 0x17a911a55964d0464864a82bf8dd24274c71a592d11925d93e1aa59b269f21)))))
(br 98
(k 7 15 0xa2dc55911424c912349d544a16a84d89b5fcecc36f977492e22aeb24ca5e17e8da6f3b4bcc32bc46d0abb64cc42726ba67594bd622c52f6a83549d9dad697abc7b137516766ab7d9321098a44d7aca724c897932b1be857a733b48d2f6ab041af5913697cc57a4dd1b64b641a59952448b2497176c3a794921e993644f9775966949604d93243566696a2f596b99918f4933222a9299364c96266311)
(br 168
(k 7 12 0x8d99ac9066cdd92b4a72a5d3c589ae669b6c889b908b1334db8dd15592829084db44c119ac9a7941ac89ba9ec921f5998cbc29ecd0b8d070697d155964a722b69b514cd68c8c9b89111ad71c464a92cda7b0253ccd35d4b506b311)
(br 70
(k 6 14 0x2de8dced4554ebe4ed4f0bd526bed0b13459c86ace54554d0f4ceb291a5ec91399d9aa2733bbe93b5150f4ceb214facd7ccd2b33b5165e2cd67c4c846b864a92aad3cd7afc4531)
(br 77
(br 152
(k 0 0 0x0)
(br 196 (k 6 14 0x5bd5b9da8b5f15535ccd40a8b411aebd283592b3392ce1933b43d376bc84990525694e52164afb5f9d93baca5e46e46d90aad9d8b4dc56d92be9b75f9d8a331d8666b4511) (br 203 (k 7 14 0x28cdf5885fcedab5916958df4db17e4f939484a4d16be5e58651521668bf56eb24ec9ccdd422f7550aeb7976a1a785793f3b45d2346daec90c95f6820f245ceeb21e65e5151b91b64649b628cd9618324dbafd24d948464a47399d99ad11675569e2ab4faf9af11) (br 210 (k 6 10 0x15948d852f4a9ab291d245657d4bd624bdaa276d543d1764c84979869199ad1045ced0fac95997b6425b7ba7ab311) (br 136 (k 4 6 0x87aab4f4fc5c55543e9f7b21e91a7ed7) (br 104 (k 5 12 0x4854953d2f1466cb0c56d6764b72d4aaa57e926c94f2b62bd7e722bec990ceca0a42cd) (br 108 (k 5 8 0x9d9168da7f410ad99c7922e77590cdba8f29fcbca2a3723) (br 100 (k 6 15 0x56da15be775f16fafa47652e2b3aaaadb526b93b579866695525b7ba795fa2d049da5a87a2ea0d642df5f9da1e8b9453365f2115b9daf62935f54d3b48e8a615212f6b339) (k 4 6 0x518cd6fac4204db9da5ed515ebd)))))))))
(k 4 6 0x2bd7e9799b4515945d926ca22d7))))))
(br 144
(br 147 (br 133 (k 4 10 0xd72fc56569aa9ae87d3d7f1aeacd35491af33) (k 7 15 0x26cab1fcbb22f9729a9be35832d66d95650ca19745f93659a7c59a866ba1eaad3d7635cbf1ccfe106a9aed121555f966bb4e897a935f60cab5358a2879b14335d7659e2d6b2adb3510bb11e7b2ae86c19aecf05dd0d37c6b36286bb36daf33)) (br 167 (br 153 (k 6 13 0x2cc1a6b2648891b6c9578b9c2d8b36cc2aecab33c6aac2a9d7c62cdd722ed87711436d95f4d51654d9157e16d7) (br 133 (k 6 14 0x2c2aa9756a6e2b933454dae5bc62d6fb8ad687d45555cd0d4d52d4901af51c3b0aafdc4afaa70f5ca92a5cf541) (k 7 15 0x69d4b2ad175053705ad4b488cb5fbfaaa6b85bef737b882e576b4b0f711b355a196b5dd592d6bbdc55f5252d87d441777f35c9b9b3552e6c3dc6a28ba1f830b7aecaba18a8d0e968bb06cf15f60caed4d4d8796f5af529b8b9525ae2be87a2e9bae6e33d))) (k 6 13 0x4dca8b06b794385dfca18ee9b8d250d534b5174bd375cdc485d542e4cf5468696c3caaa1eaf17bb8aaa87b0cc5ace36cbb26d8b4f6863658b4cd3d9ba1e33d3d8b9174dc9bd6702d7)))
(br 136
(br 107
(br 106 (k 6 10 0x2c48728c51b025cd9d5912725cb35d962286164f4bf62b045c992315832d13f2bd6250a5a608bb42d72b5) (br 92 (br 108 (k 6 10 0xcf071a89179a8832ce4e629ac67a2eafa866292ca89334dd179aa862964e62aeca1a2e91a4e7b1433c9434d6a22fd830b) (br 150 (k 5 10 0x5e5514f5591651c8eaa898a9eab37129ee095ac29b55d) (k 7 15 0xbb27e4f55e1465dab55909f28f0e28d06a99328131abde26a2cd13355c9ba669ad446d9773f66e044094e29c99588411dd8a474999edd449d3327b0f48d9b5d07554576186bb9e8419269f126b325cbb858aba1e999230b5394f36d8ac11759f95e42c7149ccd3c827db70b315820aabb29ebab5))) (br 155 (k 7 12 0x1593244593e39b6464cb4b490b314b54c879335594894242cc564dc4ac95136571a7a7a3649923d7156964d4a7a568ac8b57d1970a2b3854f7825f465b89b4304f2182c524ca74c83ca7ab53046a304d25ecc5585272a6ea8d29b4f48bd3c16b5313d3243eb5b2810cd545754f5b23359335) (k 8 15 0x45c53896304b5859b76b0fcaca6293d5c364bf4d9b6a30bf28c6d4d8974309966851ac46194e99315b24cd1749c93a6b3f154795a8992c4910ad8588a43a7ac11224ceb3510a3a7a868b93f5053550e4e21645a658345eb2d9a9a04609225a94645cd650d273d927459431a53615a50b04b58598f2ba96d3d9f2673113645a1727a99274cd4326c5094a5ac2cc79334b69ecf9339888b56d0b93d4f3250cc790ba7d4d1d14727c5842d83695d43061667d7435a163d9364cd1745b66fa08b99a4693b349728c4c8723cad49eb0a9ab66c28f))))
(br 142
(br 108 (k 7 14 0x9ab0a68afccf30ca198aa717ea78c1546862cc9b29c9faa343c5856722d48e2bca05852865996485a4ed1ccaac43a4e4d98614b85a4ec1244c327e9b55df43053fa0943286bd90d2719ecabc8872accfac8a7ab687a673557c5f8f30bba9314d5795d555d293f4c5655d4c1c682ad03ad1645997f3513d5990614f8720d029ae66a2b9099d9d7e5358763449d0e5cb04264ab408db51a18a8a6c9ab169ec7) (br 102 (k 7 14 0x1a2bf14e14e99628692659e8f0cf314a74c94f50cd250c8f2c949b0aac3153d9f95e608b8b82a4d0c5cee2e0a929aa9c41a6cbfa8ac249d0b0a0a0e8655d4e4d88f5fd473210a32cf4b0d46eab918a5d8c3a8351a18a895ec533e9ec7) (k 7 15 0x27ab298b596a45366697a4e9f8ad9b6c51335fc2cbb29d83690cc9e572bcab24c885a4f99564c9608c7586d3751490ba594d52233d0b314bb097204eac11e8751348d17eb9ac291c686aa248130ca4a455918e59324aa19255634c130aea17255966c1182c7354da17f0b2ec5ca9c1646d525358594e56576913c86398a18ab960964451b45c93218ab916582815850b51)))
(br 147
(k 8 15 0x554a88ab858c5131c1922abaed0b366b69b0bb10ba7a8d2f87951c6aaa556b24befe274d51aaa4aab59adacc28cab67a16589b22666c9f4b5aaf5b1725598f311b2c52cd764c4b3315923656542d511535657d48aaf5baa82de9155eb6bb332aba6ac527ed929a6aabf0bbf86295b5458355d764d6177f21755a7afc99823d5a5fe34c943d9e628ca956bb155559765f966d92d6c58832cd7664a1ecdb3cc517655cce5e3562af2e5db646cdbc5590fb7b3c5d95733c8859936adc3caddfd55ac95126cc54cdb74315985aa26c98d54533183559465997ed95684088ab91648933ed9156a6b46c5af6a1dfca68ea1ed564d57f9b5d88598a6ccd4d1648c1544c5366ab37)
(br 152
(br 133 (k 6 15 0xaa9934b54c4b55d56993432e264ccc56992aa8a9ab2a6dc5ad14db895a5de6445164569b4d1968a9dc4bb326673706cd75755a6fe334acd76e2aad3c296b7b052d5cac21664dd0d8f0f) (br 154 (k 5 10 0x536fe64b5287aaab2b642fede50ecacf117b48cd36d4bae971326eb5b) (br 196 (k 3 7 0x4fd9aa5ad2c533d2d) (br 77 (k 4 6 0x524c915d3467e62b6465cb5629b35b) (br 70 (k 3 4 0x2c59b33182a1b4ac5) (k 6 15 0xcd0db2d3046d99a2649bae502228da2fe9397364d6ab219aad244c966d0f21e7f2c4bb998af14bb798ea7cb59e3175d53cd16c9332d4b133cd938864afd4f3658b43))))))
(br 102
(br 167 (br 135 (k 5 7 0xa11f4c51724f8c54cd8e57d0c3652d4e9435ca9c3d9b6365368f) (br 212 (k 4 6 0x2830b4d48f27e91a165a491b88a726d76c5) (br 100 (k 4 7 0x9b936a117233cd94cd8ea9d0d67) (br 93 (k 5 12 0xb4a92c52d34307d102afd0d7229cb25295934b1218a69b4a93712b2ccb1296ad3c5) (br 86 (k 4 6 0x9be65895256918936569a19437f) (k 7 15 0x3150b4cc205723c8bc6291e24542ce8b96468614e5fae5895a54919e53a647926ee22bab94b569644a1e2a7c1566da9d3e1b2ab28e86479644d8c533d0bb899c0ccdba1a46102b91e4629a440a64aca92b4b12aea46e283)))))) (k 6 13 0x13345d2f52462cdd4326c5c48d57c8f3166e4f68642c875f89ba2f5313da9dc5369f15fa1a4648d4d5252db3a5e8307714c9b9b97e2fc9ba1aec53abe31d6954e870f))
(br 97
(k 6 11 0x4ccc526ebb5550f27aad8879935d304d95566a4cd6946955324bb26a539712653659c3c285365f9661b21e558a7b8976aa93ea22d4d94b58b4f)
(br 92
(br 187 (k 6 11 0x2866d97f7f59c6c99e62a1755306dd93fb3aea5d56aaedc485ab696a670f143526fe2d5575752d524a896abdd0ee2aa93387a8359) (br 192 (k 7 15 0x25a9edfca8a8662a7b71151a1a963067a96c3ca0d5436cf65396545d23ab92256842e7a99a87592876b161caad73545cc1d7e1e43f8a2fc9ec3f525d44ba749e94655087609b4609e460ab42ce7a9fa869a98b0f17eaca6a9113531582b526aaf887cf559a19375db88d933cc521ea8c2eab4f) (br 197 (k 7 14 0xa8aeaaedc58527aa5a66a1c3ca1933adaed551626d8306a26cc2cdb878a73068babf0f5d88f59d5a2675de2896c3f52545a95d468cb59226b514b55daa831cc6b389d4be67512b291266b50fa67a66acd76e34f) (br 202 (k 6 14 0x10f2833513a1d4b131450d5556b124b8976f9329da782b4972ce9f0b315835109b87afe42c9b6a4c5a7aaad96349ba9f2d) (br 207 (k 5 11 0x21ea0dd4aaa1f2d57418b33b8a7e2bf334fe1e649b2aa89b59d55aea5b4f) (br 212 (k 6 11 0x1734dc544d94dd6c9babc62966315554e937354da3149d428bfa1e8f2cd55315822ccc55556a554c56ca5b4f) (br 167 (k 7 15 0x13a9695eb12fcdb21654532af86cc2cc5c1a2f0f16650951a198a57d8345e1ebb15150686b3ab487aea96b242b70fae993c52a296951aed544092e9f90b224bb29cc514e67937b987e56b126652e25d326fa76a22d767565224cd3d4d55f26cc55a836d7ba19673d56d3333ebb71) (k 5 9 0x9b2bc48a5abaabb7122e4b50e4dd5ebb09b4f9065de6c59ab62b751a1c3d55))))))))
(k 5 9 0x33d2256ed26396b7f0ab5d99e6284cd453a5adc4599365894e5d98b0f19f55))))))))
(br 108
(br 162
(br 156 (k 3 4 0x2b69ec6d75) (k 8 15 0x286b3abf3f46c265898d9231bf3f409794f73381303a10c550cad9fb42a1155b3b229ea5e207822fca18835fdd5674f52f5e96760d3d4bd235ae922ea5aece9ea5ebd524362d3492d399155bab22bd48f4257cb3a5e9ed246b5133220493294a7dada10a3c197e9ea5f23a8b44322858e2796853d34732346ea24e97a46d0af445133b9a479928693a5e91b46a3590adcfcc8c6ea253c5e8ab7511633e655146e1617f515664f41))
(br 141 (k 8 15 0xfc6f23d7711ec72ce37cb39fea259c9b3358a5accf48d7745e6aa704d6be8baab4154539ba8afd254d4e551b386fa6c544874daaca333c8ba9e96505399ed0c2d691a64adc090b3158249da256c8f4f56724ea6d0ea219a56e0551bc8c129b51b48a4a4e9ad44c1346722caa6d44aba2eadcd49dc2d439889aa17792bf551f53127693d0c4db3e61d6e82bf14628efe2ae9399b413044d8ef31107511465d93c9dace6fb78a4cf445ab456a6e7e28d9e26c832ecb91023ba8d7ed7) (br 99 (br 96 (k 5 8 0xc541d0c770ea40a4e2b61662acc558ad315222ccbe398a33e972bf) (br 60 (k 7 15 0x102ada7a207325e814ace6b51036d44555d5664497256b44246a2a114224f3317b434d6a38115b50ea379135a88c250b03691a1324a59a8b25e828d335150da331093b4531cc82b4dfd3a1c9957ea349) (k 7 13 0x3fa6ab48bf85d0464cc456d361548fa18c529ed49a29e955662b49915a555f85ed0c284aab32fc3f510d9a4f4353ca1d6c4c9bebfa890c2ea5fab298a93574cd392aebbd46864cd3926751ad9755450f4cc9c95ba8a6c97b169e67))) (br 92 (br 96 (k 6 10 0xa88e485a6a93d045a84542b1aba949706d214e6d14e85316a21465faa30b4d527a0a04c6aea42d27a08c5aca725126aaca7ac693d4c6d2296ac97f0b4fd27a0a7269) (k 8 15 0x1a54e498a8375262a0e642b57a0dabd4085d528ab0a4c308a3a94a5ea8c7b08a68ab42fd7a8537c2ecdf1e8811650ac699b9933d445f81e84a56871114814299b515d732430d131f8d0946898653dd4cd04f40b728526a91b7c28ab6a29c9b931469988568c66fd44baa966fcd527a0cfc565791995e66aacdd5699885ad953d5d531689352f4a518a6f8f621c45294752f5462f50a811021b6929a8a55e8ad2974e511a262d7ac1d64568bd1c48f1e90a66e66a279)) (k 8 15 0x1273150b24e62a163148742d674f26c26e9ea72ae93a9698a92344bd5ed49a8a7e24e85a1d834310b5994e4dd9ca48b3182bf50e6a53c2ed0ed60fe8726d263149b5292743c43d33cca2c689425656598ad279135a0ab226692c10a5a1f359882a9174b45d3ba0dd4529366b93587aae4d64e978a4a9687514788b14a551163c833d06ea26a91144bd2945e91699a8a3cca0bd989a2509e48b067a0ab3750b34d9162f4d785d443493237926c12a242d1660aace6166a7ace62afc62a9c2f6a2bca934326c344a13c91627b8159497a7ac9ab7596345ea6a4f6936960aea4ed4318327a08a0c9d4b216b5d0d2fa8a3d036f199459593c94152559265824d49926b41566ea042688d2b4a62a0cfc85b321c66b7518a8b0d224c4ba088aac9864cb055627aab26a93a7f415e5690d16092726f0e18ac1166b555d25037d)))))
(br 104 (br 103 (k 5 11 0x12f17e4794e59a8c21655a8d4b4bea28db1c538feaf1592fd2fa8d142ce8693a16b5) (k 7 15 0x2a2b329ebf1fc48a8a66a73430ff311222e4c956539272aca833da18912a2a4b351a5245291b5170543383394da9ca4ab2524c9564aa564b9609592e462d73192acd0d4949ea2914c74a224b9564ac91224532dc972c1368b9324df2925cb071a2e45cd66ea52531282acdd56a17e53956996a44f543a8ae559172accc59b0b)) (br 100 (k 7 14 0x6aa5ea1d25352f42e66a408a318ecfa4b344d481669512a846ea3495a459c6cc417666a46a233662792822a299a045966a14a08b99ab32c2dd4678bd166a26686ad442fd674bea2cf42c5db14544c5489e6934514e62a624d565236cf29c9ab15332f5221762ed8abd42ce419b5159461859123551b5d94ec1) (br 152 (br 96 (k 7 13 0x1510bd4e559a8aeca895735266a7027946b32a266a9c28cdbc6aca52499566a28f2965199aaba7882635650ab565029aa935145d7e56c2cb4ab25cac24bcdb63956264b79566956692565510f24ce04cd40a6ac5) (k 6 15 0x42c314bd1eb1a205356698d248cd308bb368bd334f2156cd164451b4bd42d4440a6a4d6b229699d453542d9b692a29add426ac542ed226acf2370bbaad42f6666798b39)) (k 8 13 0x13d0d52cd735117e5a94255a364f4755457236cbf20d434488924c6f48d3228689546b21ae5ccf444b32228a3a12d38da4c2c4f66aa8836ab2b4917c6ae424d594d50e6697eab1735146e16a724e5aa6a2d46d17a79388a233cb8cccc548842946bb3142d67acf0c53c93557ccd42122518f4612ed756346d0c728cbbcca36b0a16a22b25fb3e821334357c55cd41088aaca824f4d26aa3655aec2c88a2fcdba4a6ac511b2acbf62a9d8339)))))))))
  · exact (br 132
(br 158
(br 93
(br 136 (k 6 12 0x90ae4e117255a36c130a6392145d3f46d39aa8c75a94aa1027d428d983954a9c257585256ca5287b29d6acd30ea0aab51) (br 96 (k 5 13 0x2a4951615bd53bab4a3353b2a6aa8123b655654d12aaaacaaca3455a36bd2c2a98ca55a36e1) (br 86 (k 5 10 0x894395681172509567523446e82c4a94284a961682bd22eb095232aa64ea374d2365e99ae1) (br 151 (k 3 5 0xb918ea2933afc752d) (br 156 (k 0 0 0x0) (br 81 (k 5 15 0x13f04192e599ae4fa797f3f93e5357f2129e6bccca0cb53113a55972a3a772728f1b) (k 4 7 0x15f6f63ca0afd7f4fce1)))))))
(br 133
(br 150 (k 4 8 0x37cb1b1a6baaadf963b3a8f11) (br 141 (k 5 8 0x35d6754d4728e9ddfc485654ee8eb3b7c596ce9dafd3f) (br 152 (k 3 4 0x35d6351d21) (k 7 15 0x60b22a08a330460972df2fe8babe8fc58ab9595aebf8b69cbf2cd335458e13f7537cbf57c99a145fabf55596c231cdfa2c74bca8eb6a821514fd56cdc59634cd512ccbf63955b0c44c5aa64bac22d4ab2ccbf63863a8ab0c75552774751850589534eadfa77752c6a39aea9ad46be1582172b0a8b1d2c347555bf21))))
(br 108
(k 7 14 0x2825ec85314cc2c6a5a094da3c9d2f2831713b93a6299a5e8bd94b2aa2978a0abe97a04a2a364b28a5dc78668f251a6c6698e7f2354a5056f282b931d45b58ab5ad3b56cb79bf1ba3c748e94797a765864f591176d5726b9828d84098e2293a4c92b6517e539aeb52959a2371d5fd63121b9abf47236d7b3985a8aab11)
(br 78
(br 144 (k 4 8 0x5ad04a5384a38b96fcc12fd51aa8aa9d56b11) (br 150 (k 4 5 0x1aec2d04e10adb38ea18f4758d9b11) (br 151 (k 3 3 0x2236324f47) (k 5 15 0x1552d585384a5a086bd06ca55452d069aac8aaac7419dc9c2b64f174e51115f5355a9ca2333))))
(br 83 (br 141 (k 5 11 0x5499a2ad836f23ab2ac77f276c3aceb7afeb1a7256afc334c12f68edf23a45e9b3f) (br 144 (k 4 7 0x334bf0e155a969db04a9ac2a2a8cdf) (br 136 (k 5 10 0x1a2b525ca32bc2d59ab916316d724db5cb32fc5caa6c1) (k 6 15 0x5d6822ad174ff162e4812acc7a8e9db04dfb7859d4736d1f8f27cbf5bcdfb09594ee8b1d0b95456f266a8acb615163b2f4c52d)))) (k 5 11 0x579a26d98e53caf5f9671d15f8ea424fe6cafacab5ab2a6a5a2b62f55223391b65ca8ad7))))))
(k 6 13 0x85971cac454110b399214fa9e31d2746eea46d27265115aa82a5d3462d5345d3b6ca36a8a163650ba08b3c452f46d27a6d9464a662cf651346110bb3a96752a6b7a9d4f323472ee2293cb48ba5f45))
(br 136
(br 152
(br 154
(k 7 13 0x2f2b2a8e62ae4c90791a56b690ab5c5175c8b92c8b2ad54145f1264879164c9b4b343259e8582eccf5aae4591a4c19ed7428f99b1a7e337a15aeba27eabad655e9eaea2ea0b349fdf44798f0f9e8b8af267b4ab6abab914eab46cc750696d9)
(br 98
(k 6 14 0x63b65812cb3919acaacb3d0d95659a327034d2ca2fd33d2cb46696a07a488eb995b5656ca5ab499295051f32b8cf56d595895659a665b913658ae46996ad281096dc5ad9e9b49cad349)
(br 178 (br 150 (k 4 7 0x11b316b0a377910b6d87bc8da4a7e2539) (br 166 (k 2 2 0x17923749) (br 142 (k 3 5 0x17956549364bea1f39) (k 6 15 0x5f58921f3912763716b7aa69fa36b3870aecc935d632b28d9b739be899979bea73ad316a9d653d59d57cd8b7a363051b55a9d956bd57c88bb2b685b04a9afaabcfd1bb4a1e0e48d876835d)))) (br 202 (br 82 (k 5 12 0x132b5184a493296af2309628d9e496a3781245690f29fa36d9) (k 6 15 0x6652a68b64634b1342c6962995255912f3ab22acae56a3053f6cd756d1724c92a2e2a0ad6b5566ba6ccf40ab8aa8d9e52f4f6e39950579535816cc7451ed232369385a54c9922b6a3dc541575732d)) (br 90 (k 7 15 0x22a3668b6581075184e12bcb14fcc1999535642c4f235d0f4cab3b5858bf58539ad8d2ac6794fcc16cd74335393a8d2a3645236d11b5b31d132bc8b92659aac8951a3a56c8d1237b59c8bb43d39564d92a6ace96bb3d14d5e541ae92b2d) (k 5 10 0x3332d19b5d27a96ec4969e46259b815a49696291237390862a8f2c3a36d9))))))
(br 172
(k 6 12 0x2bcbb43c70ce4d73021854fd72bee658121e99b1db22facc9a26ae15bd56e7269495a8c746cb0a6150fae98543d1da88d96955d17687d467f2f)
(br 112
(br 156 (k 4 9 0x59490a5ab6ac68eb546056d90df49fc6d53) (br 196 (k 4 6 0x15114e8b9a28916a68a2e8da3ab9) (br 76 (k 2 2 0x11d23b79) (k 6 15 0x11b155604eab3963bec845a94e68cb5512da6fd675f5856f6422cebed3d6360b1a59f02a892f4755166de43caa22ba50aa279336f2592da2d495615bd90b1a59f02669a454453b06f289))))
(br 142
(br 156 (k 5 9 0x99344b2ad4485b55a8d1b29712d58b7d266688c15ab1c5c96a33c9b68b551b) (k 8 15 0x5e58a5a99912572c497931571295b52e6a23c8a0a6589c0b345a8af33c4999eb1a3657ad46694657a9c236755a91a52b4572146a733457ad4bc9e54d50b122d4d12a2b944c8490aa208594e62ad4d190e65515c9514cb044d866ace132cd17487bed8c21ca562f32deb623471b3f3055627e60a9d411bd166559373f30732b516aa0e342b56ad15c83c982a5a65333458e29c408dab5345418d853ae24cb1429ee2aba42a0d56a2d9))
(br 102 (br 76 (k 4 8 0x2a36321eb1cb4d73651746d33) (br 108 (k 4 7 0x795453f4cd1b4bc5396a68a3763) (br 196 (k 3 6 0x25ec6aa28da5ab9) (k 6 15 0x11b2f2a7a428da5e5f9352156553a8253d17999a251d0f5a9172d5aeb904da42d2ad5652433546d2d345736306bad4a74b55b17990a6697a5a5fd3d73c9)))) (br 107 (k 6 14 0x42d4151d72b7aa627385b6a9a3670321060ae6426ccd444a7253d412d5724ccb45fccf53a2f1b1715f55f5054d9085cc84c13666a16ab9304bb4e65b63) (br 82 (k 5 11 0x9cb449912d2856a344a79c98a4ca6a99a5e2752f4fe2eb9) (br 77 (k 5 13 0x891a2176b590a8253aa2b9264d916d90ce45ccd4626429cc5ca89b32f) (k 7 15 0x690c5bcb2a8926739264b3b7ea8a1e628b3176bf0b52ed5725d5667a9c51cea87b464216bbf14ea143e6a2165ddc45dd7d2d998ab2ecad243551770f2d6a9ce62e5755558d33544d997ae45a9b217654e1eb990a7296a5e87)))))))))
(br 142
(br 152
(br 141
(k 7 12 0x1710cf4d67aade1c68a7b4b13dba982325794f5b2add045d4a50c252e7ab559616a898737d8a28ce3aee930c76fa94c96c82e4d95aafcaf5dd9cbb95b545571f6f22b7754e56a6f90b33cd95dda33f175535495861626b575367ab2ab65953dc893d42c559ae538f6d933ee62c6b0dd68317)
(br 99
(br 93 (k 4 7 0x2847d2fc9b50436e9f331b2ad) (br 103 (k 5 9 0x50676325353da9685acc932ac315359d926c595683) (k 7 15 0x1a25fb04a36ccdf62c6dd3c730d12a5266668e6486f9269b10eab1365317c6b2cd4a13254a4cc9ca8ba8f25d6a2b3982a4df591b2830676a5b7d179ab64518f66d8b517264b7d4127a4a90e9945c6fa1ea34d96f1470f5985aacb675fc2c1c33d1049d9566dd3cbf6092152d519784094a9b1829320dbec5)))
(br 92
(br 98
(k 5 9 0xd69d90629536df19a990a3a6b21564708c64cd2ccd36ca6c1)
(br 154 (k 6 11 0x9eab24f55960ad4cd0cf569466f85aab4a3504df6c833b6552102b5504a337c35668a0ab246b6435595837517d584af6f9612bc67518d951d614f58321) (br 82 (k 5 9 0x1065f87f0e54e3653659b7c1e5b249976a32645d5b242a5aad) (br 178 (k 5 11 0x4fd33beaaf752eac12fad92b256549bed44c98a9526fb39149a8e44bb8c9b7b172d) (br 66 (k 6 11 0x4e4d90cf234e1326422355204fccab3714ece1408469933b26571384da1530b33cd95edd45d4ba484b5a39752a5264ccbb4099395) (br 50 (k 5 10 0x484d9334d10ea9e89e8eb754b55a6c8ad97ad45a90264b7c99) (br 34 (k 3 5 0xb1c84c14e43c8ead9) (br 202 (k 5 12 0xccb046897ad94b45042e85a3e8ea4ce64c5e26ea3330b4858253e5a1e4a0b05b2b5) (k 7 15 0xdb2d544519bf212e268881344e1cca72c12e2cc99ecd0da5eb64a0afa2ecdb5fac24d933199566eb0b2eccfc68ccab3752eabece58d2bf422fc67dd6f20ad304d254baab88cf26571ccdd4549a3394867a15a49b6a431e4c16cad496a824e6ea6cf1467ae25d5394849eb1a38b044997160b656ba5)))))))))
(br 85
(br 176 (k 4 5 0x17662aa462ce4314b5609a299) (br 183 (k 6 12 0x19a96b44c53042fd9e62976a90b5304c5d2aca9ad2417a4cd5a51a5e55ba85a8cead19a5990e5e97edf266c65acb2a95359f8d118a99a889e94646a1d82d9) (br 204 (k 5 10 0x5f4cd1d49e932608ea1553f305b2b52542ccbb2f5b290b6aa517d6c98270cd4c5) (br 211 (k 4 6 0xa8a432f1b285b0496a72ad11e99a16a3) (br 218 (k 5 8 0x1591462f166cb8d6539046c9464c9c2651b2bf1be9b) (br 190 (br 144 (k 3 4 0x2b37565535) (k 5 15 0x1955d539272b50b5594c55c6c6a4a6a4d6eaa5a6628e7e526a2d92caca96a62a6ac12eae1)) (k 6 13 0x17560497ac660c84ba98ab2d45b90a54d5656ca93af175acadab1acba50c15aaa270acb9b1b2909c39152c5e6eac0d052d)))))))
(br 71 (k 7 15 0xe118299276a5ab66da668598a24d9ea926b4915b32e56a5e55ba85edd5213c92f37ec6316a24d54760b6454846aa5a24b5c2608d2dc8d1305b94cab229d65276cf316736113333d3d28e96258b59cc4b17c873594bcd93519e51dbe165bd366de64cc92dbc92d34932ac84d5b26299f3b26d0b36edf8b2a290aeaac9653167266551485b95e4595355f9415c4a52656a6288d26582d92a290d26df7d) (k 4 6 0xc51a270de42fd8268a64b2a6a62b2559))))))
(br 112 (k 7 14 0x13551c93515510cdc0a8a14ea92e4990a754b46a3890a9334548da66d4713411356a859b3c612eca714ed122713211a1bab02152a6b0b7560682b8a8a4fd4da882e5465d1c4be95751d41deb0ad590de4598e6a79ae1431729e6bccc56a7e8dad5761323a8af46d3f35d6b7d57d65176ada36b29bd4767971484bd629612ac4cd154f39) (br 144 (br 166 (k 5 11 0x8d9aa2e76f46d6157e8e52b42585b78931ea3ad6d9) (br 208 (k 7 15 0x1518da8a712aeb6a8ab5a97c12ea5157d3563779724baa36a3ee46f9b1519455e51bba971127412eb355ad4772457a37796aae45f56ba59476256ba7ac6abce42fe36e495119c5fc6d72810a5aa3898db165d5c95ca72890b95f545ba941cc9756151b5171219ea96ab44be81d4d53148d36ee2a09170c48d9a955a3ae73231672c1) (br 215 (k 7 14 0x1be538675194754636a919e538a7449aad110e5d98a66b046fa364498268ce45d94e34b76c397d57d479c8a74e5a3b9236a386a8d6a54d4db28d1b51f7240ae42bca316a4d54753b04b3a8f1b26a52a36df5c8b99c8afa82b94e5a3990552fab3a1edfba862218df3c96ba8a72b1868d5d6737d178d88d14e5da1d82d9) (k 8 15 0x8de25c5156a29898ddd48d8d42e547614e446ca75855244b329c8714e5b25d5614e572df0349e5722bcbc9e542c4a721a27b2eab1a36a8a735750552d518e6aa36b089a2e2c6ac2b9547322e5b29cb0410b872bdbe62d7951599ba8a2dd5ab667129c8bcb32b8a82851c5b128f894e6362368558c79266a0aa499a82a1345aa2366398a6ae246da8e9a9aa62ae49a98ad94e5838517172599504815c98544b122f2b8ee5892361edabbd5486da6aa3a82c2ae58228adf46c8def4c16c837ad66ddc5476e673d90a7152df4e45cac29cef6ea2e539665aa5c56b584d5a88b5b18893145457214e62ae70b991353170ad94e58263d7f5bcdf45e37cb)))) (br 108 (br 156 (k 5 7 0x2e23470a614d11967f7d22eb2a8f1b05db1a3745) (k 7 15 0x37d4b5f46bccc2fb7563599aba4e6f99cc5afab5a969d832b336f5f4c7568cc99a69c67174a5deab58d56d736309dafccfaba4e58d5ba3c6c9aa4ec11a2a08ba98a63d9ba2dc5414ed4d5294546d6f59d9b61d0f17655cbd4153526182a714f4114ac3a64df09952b455bbe8d2a95b5654b7a4eadd54c52aabed16d75113fbe8a337cc1639634fcc15caa26268b59)) (k 8 14 0x36cbd3144ca36a116d29dad2d46d2f54391126ac9b637d1b54b5a43c75cc8a15ed845d6e2beab2539326fd4457a9eab9ae1d5765a8ab539172655f5c4a935d8ac10c72fcb3858b92bc4cafd9e53839956a7664b95659a2a4d52e5596082e56a2d68a52a9c6a96a2a8e64394acf9cb442fb75529aa2fc51a9d336689517275369750cf29eeaa906aaa6eabc95f812eab95656a42c9a92a6aaa473236c8ac2d7334590bb63485549a485a4e54a642ecd549c4d4a9ca932b8abec2e66ea356a2b95658341)))))
(br 158 (br 156 (k 4 8 0x2bea7a4ed551d1b29ec3abeaaafa98a8b53) (br 141 (k 4 7 0x1634ec57b568ed145ccf) (br 96 (k 6 11 0x2c4752d4a705ade5aaa998e7916463aa6891796a92aa90134ea62de54e0ea2fa7647a7d5535d6ab91416a92a6296b89) (k 7 15 0xd72a48909b63da4b495e3893eb916a68826c9f35cf6c0947ab97a790f2590f25793a69bc8689e46bad468aa6d222e5aaed6351c7510654a7c8bb5c9b5cb543137d54d4da393e6b85aa2e689e44faa45aae5aa8f)))) (k 5 9 0xba8b5a694f3465a42e8a9aa8d3946ca6a5a53e6ac1)))))
  · exact (br 164
(br 152
(br 132 (k 6 13 0x14d1aecf504a6a5b474cc5569aa0b6463aa6558b2a94277675f99e56e4f4d8d8b292a4cd358246ca5535be31c9fa8f1529ea3d34b2a4ea58ab9fa8f5588c2cb2aea595551af1588875366836d23751) (br 144 (k 6 10 0x16b89535393046f99246e9a9c8a3a05b956582c511bc48d960a9b9518355151979ae14ca6a5b4f35d8233e36e1064d65be8ea7315) (br 138 (k 7 14 0x51ca0a6aab31d532daa5a66a3a162169ad3cb35595b51d0b53d35a98bf53d8f1123a56d739aadaa8a165f9355594f2fcb3639334eea6df22e888c5546a6ccce5450af37e2e5467e276a9ae2b296558a22a7b397362d5b11756e6ac1935a9935a0d5c9adbcb2ae6a0cfc264a3315511466095b0b6490b31623675f9670af2fe2f5b52cb5a83574fdaf1b) (br 162 (k 0 0 0x0) (br 150 (k 4 6 0x14f28e55d3539062d9eb6b7a971b) (br 142 (k 8 14 0x5c94254982c514ee1236236c5446b65bcc75f68e2b5110c7889becd6789fa8f112e4df0c55fa9ec1182a985da40a2a0ab7324d559504c9608b5335991998dc2d3225e9918ac12370bc690b5b69ad90bf6fa9a18a9ab6460c2cc8a475b8de042974f2fd6755dbe5ad6535d5b2cb6755e361a2cf1658d8a7666d767062df67691ad2a5af2abad6b3d3e5f5118a5f6a231e8ead95b5a8636ce6b98f7d1519fac617ec5546ce2cf3f6b967adc6ecb39) (br 154 (k 5 8 0x3c8d2b1384124793aae2b914b5a61631d53a3b04ad9ae910d767969ada8ecd) (k 7 15 0x859c234b0460b1c6118f7d1e4ab1af1b28e6785fdd4665325098248e958a695c2b6b3456e4eb69c33916635e662ca5296abf2cd4f4e59e4cc35d6a9cb3dc22672746936656da27f1b0d12ed6aab31e175d0c2317626084d97ec5594a3b06d242cc1ae95b31d7d33e7355))))))))
(br 132
(br 107 (k 7 14 0x11d70a8290c6c4ea16274a770b05391c2afa171113970ab288e14a0a72a685cc853988dd48da3aa6a22998e19cd94121b0a058288aa642cd98d8e12b54d4ea545863a96a7242d47506364ec548dab345) (br 95 (k 7 15 0x18285a426fb02a6c749f2ec4854d42e3a5ddcc18288c2cd94563a53511569114fa728f176444a2c749f58d1e9cf0454a4ea8a162ed634e782b304aac28aacaa2c2c8adb5518e959b18889a2b0d94a55d545456725dd9c9098257d5142e2379) (br 89 (k 6 11 0x8d45622a0db48ea6696a2a90aa55b3168ea2e99a5a90b8497a429dd4453d3f608a5ac31d2ed4731e2299a5b0b0b555d755358297a7327) (k 7 15 0x475174ec9cc9d2d216a8b16444534ad3063aa09024caa4295115c9865da6c99a5a90b84609be679770b546cea71522e545b3967c58c137d423166da768bcbd2d4cc9da2a8ba670b273274786cb1cb922aa12ed374f))))
(br 138
(br 107 (k 6 10 0x5851b55c6357d0b2c2aba832111b2c583392668ea8e6556d5651d6a96d1ab59476c22831d5b637112c28e9615c4b150636a2a72d9) (br 102 (k 5 12 0x47475689829096d88ab2a0a6aa71a288afc4d5be26b5331e234f) (br 97 (k 5 11 0x5455f3149a98ab309aa6779314a72ce2229c6360a734f15abf) (br 87 (k 6 11 0x9d6a8ea4c962a08fed10bf2ccc18ea8a58ce46a9be608d55171258a832132ab6862accbf56d4f8eab311) (br 142 (br 57 (k 5 11 0x26a46accbf2229cd3c11eb531c992cda25095248d3b909b29b) (k 7 15 0xc12eccf0d6478df55eceadafc6a923b0a720bc9723622b32426c9be42e229cd3c1b655ad5a263966629425d952444df909b29b13f598bb31d3659cb326d7e55c9b4e545a797c304cf2ed4e42ca93548d485394456611b68ad4c5284c72a4bb4853669)) (k 0 0 0x0))))))
(br 150
(k 3 5 0x9f51c9b35d1b)
(br 136
(br 172
(k 3 4 0xd756d850d591a5f5d)
(br 142 (k 6 12 0x17ec526c8d385852948790ba58bea82b1d9cd753d47918d72fe3721090ac6599bec16284c972c56694a4bccd9a9ab51079528c687a3a8aac16285fb14e15a9ab39) (br 177 (k 6 13 0xa9c3d4b10f316c71419096ad52eb53a7828a3cd51eece5ed6154c6737e8f231be70a173f0a9d9d3f91ce4b39bec399ebfadeabc6d35) (br 112 (k 4 6 0x2728ba42b335c979216bae2a39335f6734f) (br 107 (k 5 11 0x27eaeac26a96b232beab8ab9aaa9c2d5126e9f214e5352731b) (br 167 (br 156 (k 3 7 0xbd9b6b5cbd3f45d33) (br 184 (k 3 4 0xa9c8d352a32f) (k 5 15 0x29b0f0a5dd61ec3a7eaeaa3232ecad45d3510b546eaaeccd2f2df47))) (k 3 4 0x51d652fc629a373)))))))
(br 154 (k 5 11 0xd72fcb36042fe366f82cd026b954633148d60b64d525e8d9aa35f02e1) (br 142 (br 107 (k 6 12 0xc095ab8aa2a0b64c10c16c6365ca8b2119551642a0d8448636ccb0ab292152ac246d99a2ce4a0a4270ac34d0b9216b570a822d6422e4993c8552d582d5) (br 95 (k 5 8 0x4e4519023358230573212822650260b648590bc590b33cd9b38a92d48b42cd947966d1) (k 8 15 0x57adf1b3553916a6c982a6a7215ec1629a5364a942ce1304a6a727093226582485bec5141484e12af2a9534a9099a5aa94304e19c99b651a270a423855b9cd16cea721637d8a183213845465e9c982d929a9c93b97b3c90aa2a2c2d1e5ad4d4bd392737d2ae314e1a6dbc9799958e734553d3c172c52ed821aaa6a733f6f451673631b55129ab0aa22554e11a5d1ac9562976c17086d2d4a7544c129b0b68a820abc2d275ab0a5d98ac10ea305764999e62b5467b7e4237cad4e54d305b2b3))) (k 6 11 0x58d47534a3a8b390cf5bd478d8a3c6efe5055f51eae1ab4130d33a694729672d7147c4947a08d551e9a51ed65aeae9cd3c4e582a7))))))))
(br 167
(br 152
(br 132
(k 7 15 0xcf19e5dc8d2115628315242b09574d3258211f612e2bfaaa9ea82a6a8eab11f531b29ea66b9889755fcc95ad1153423cb95fc8cb8a9b216fc2c536b653565554dba392f305399e93d99897a9a9ed94b5555b24449eb06172712f48d27be859e2aaecbd27b2a7351)
(br 144
(k 8 15 0x3852719e5d98a31d4508f559774770863d44c56c8ab1c2566a29aa3c5451e858acbc0d1a8cbd395ca16544a9156c5536de5441d6eb8d059a05715657254a72c5b085995646b14d96393342c99a178b2664f4c53269b6f2175314b2ad8ac7708ab31c63cbd531b25ea3aa885d98f0f9ad85398ab045eaa236487d64c99a8c914720c6924ccf4e5526894d305b28f14b4ed8a4d8bab62b5ac27910cc185ae44d952c493b4bd619aaac2ccbd2967b4ed8a4db1e3adf)
(br 136
(br 154 (k 7 15 0x10bb78a28f54cc72e6a5a16a3a4e8b85f485c3d1f752fd3d52ede2c72fb094b6393d4bd4da9b658928e6299a51d2231487a8ecd5a853a2ecd181c58978e98ab51b4a5e95b215eb51545a9b57127e2a8ce490c42eccf5a9627918a27ebb33cc55ae6427b0f85a8e5d8db62b041d4b187a7e498ce5fb66ea22e87cf4b133c4db66bab918e45d72c9) (br 98 (k 7 11 0x22a9923a54e7b9962424532477335923aaaae4456d2968cd214c73046b93eb54c84c8ea8ba3c4daac60b1db264a54324d9d69b4a589145463956d94e4c95f90b6947111e5598e9927ab9668cd4e5b771) (br 147 (k 6 11 0x67a675d4e433d0b366bab52bab4e542735d5adf45aa7233d0baedd412f6cd8d0faed94a39b685d54a38bb56d9f2d) (br 196 (k 5 9 0xcf555654b496cf4ccaec2f29eacab916aacaaeeab4aab0b) (k 8 15 0x9b639571508b51d1e26d475c956a719a2d4ad2cd1e5598e156b531d72cf1533c8d2305994e52d5c8b526d8e55aec9c8ab8aa8e9989eae4c72ad77cf11e4d95631c5190e9eae4ab5d9154cd3da5e941be999475d456f2576b2556d26c93358c6795a6d9ae665755f8bf28ce160dbd1e132ac8d2813645fa3ec2334669a247a8cbb146b4b04b51a4535551a31d1a4875f94a29566334bf4db655664842b042c7a51c5416cad4a51a365199ba999126b559582accf46cd55730b)))))
(br 147
(k 0 0 0x0)
(br 150
(k 5 7 0x8a96962c74acaa2b09995863b391524d98a8ab7d4d)
(br 112 (k 7 15 0x3153f18eb0c554716131cab8eab2a9a8f33146b4abb0b1474d454a8e9a9931db097263c3c30e2a16b1557569b0aa6639731709ad4475316c25c98f2302c5577d1e5539d8a5ae55b2ac51cecbecfe3a18f1d565475161e4ecbb2b62f3919e628b4ad6a5d8447936a3976c7182b1d4c54b625dd162a4562e91cbc55a734d) (br 138 (k 7 13 0x4bc97ac51d1025ea3adf0c725445da5aca063a45d3b54cab58b04c9152475825892f6554564864ad32fb292f2c6b29f92fa38c75bd5d9dd44565b9b799263828efad95e55931c56d14aed4e5e4bd4745d7d43ec217e5e8c78eb64acac4a2b25bf350a08814888bd663a66b06c20d960d855a2aab9959b0b3adf5aea6a28acaeadf28c6fab5570b) (br 156 (k 5 10 0xccd445459e5d8c63a936c75845cad436ca55c57255ac2304dfcc97ac5) (br 166 (k 3 4 0x1890c155ac30b) (br 151 (k 5 10 0x14b28e317a359d996c94b4ed9e2e4c72ad77511b267a8ea8a97352d2a58b9a8992305b2c5) (br 171 (k 5 12 0x5db04b5a7660d446ca342ec5c98ed960cd49b0b92b2b2ab6cba67694d454a6aacd4582649b2c5) (br 111 (k 7 15 0x30572479562d23caa248ae455b04ea30c2c306169a9533d05393ec12fccd859929321654926c9ccc64b3cb8a766397264b1426d353157214666c2ce6ce84dc2d3b51d35558c56393b317260ab351c4c542ed6d9) (k 5 9 0x5445444dba9753ab6a546cb0b195556d2a8b1535)))))))))))))
(br 132
(br 111 (k 5 11 0xcf29d6b51e769f82cae54585c7426e5e9fa17150b5c75479dc852d) (br 136 (k 6 13 0x15f35c8d4e41b25dded36afaa254dc32f52c70d1c6baa333266a8cfc093beae55552e3a4ea8ea991d54e670b) (br 156 (k 5 12 0x12f1325e55663b3257e8aa5a8f1d4fc708e18ec5d2d13a4757327) (k 7 15 0x2ed563298e4ec9cd09a2cc8ca63c7428e9d364bb93a96475539fa7649c42cd9384c78ed5cabcee2e4ec4e98ea9d36428a8bab231d4851599a5ac115f5468270ab22faa2e24ad56454adba16445d6fada92a8aa8b51152c128ae18ea5a18e60972bb2ac9b2fc559368f93855d4549da2afad2c8932609c31d5fc59aee2f2f))))
(br 136
(br 107
(k 7 13 0xbd9b6ada5b17475835ad3351c8b85a986db2ec7b6293957d352653345d1a2fa5aaec7b708b508fcc9265fc8616b92462e6429686ca6cdb42d1e48d46b5d4c60a2a5a885de4bca6c8d3cb324ce724b4b5ac9172d572d5)
(br 89
(br 106 (k 6 14 0xbb58d473cb848599e5dab31d1334b5474fd2f5f5c252a3a4d98a58ce490abaa8a5a37cd160851cf260c2d6ab9) (k 7 15 0xc54d4872949b6cc74e10d92ed3645cc19a91a564b162849a5a8bd2d6b266bb1769b1826f96aabc58c28974993b755444ba8e25d27218585da6d353848d09749ab30bda8a8c748eccd394d45589385c85174bf4eb91364d5c236539273334d45d9372f273175c91d23ab8ccc5ccbd1755df487a6624c4351d36b588d4d4c53849b5acf651d17558b938576c7))
(br 95
(k 7 12 0x1154d50b10b52e3a56afe26e728f11a8590e4d94a4d55f2350b5690b2be85a3e3a42d778b2469faf6af9173652f9aa175509641955bdada12c834d82590699c755585d9c474bb669865295e164992bcd960962c5)
(br 83
(k 7 15 0x4bd1726a1761bb34c32bd8a2655970936314db26cca398c526ca5264d923d036f0af628c54d9214cc8f7094d9a9214d6175311a364996694a4d9352b49b619212d5c2ab185605658594a7081d63a32a1f75594b5216b28c670966ce2fb3526d5316ae142eaa594a5554559b73538408560aa3758ea430b4788d09390c2ce15086cc8d174b43d9764dae610a93276172127296cbcdb2c58ab9)
(br 65
(k 5 10 0x509b2b91266cb1cbb0d436573550ba6d962c50c72bc62b3d5b3d91645d5624d1d6d8a5386168f)
(br 59 (k 6 10 0x4fcdf4bc5cd544ea165da84266fe639aa3d9be3665ec50db28d721beb94d8b9528db28d2f13e56a1f3345d9a26b3345d472b58648d17708b9386168f) (br 47 (k 6 12 0x4bcdf51d0b1725d98e6aaa75513a44a8e49a164bd76a10d554e429799a4a9b6c50cf31d6b354f62d94b4589333d474cd561be639747915cbdd1d366da168f) (br 41 (k 5 9 0x354639aaa10db5c90236d8e6ab142d8e6618f64595b62d36314b16da168f) (br 35 (k 7 15 0x1353850b10f48d4b46abe546aa1b3af9a9c262a17a315e6189f23a4fccd56b59166da178b062aaabc9b34b5ed8bb786cb1cab2bd2631ccd27f1d2469f8f70f2ba8e48523858a35da6c30ccf478cf2ed8b5b) (br 29 (k 6 12 0x264d91766d87b87a7e2ed5e379bea1186688de48d3343ea218e519b68daf8b53346f9b65799a9d21eb1365362f33345d632f6a5b170f51c4e9826cd566a48c56c5dc2266ab36e168f) (br 23 (k 6 13 0x36d0b13345d565acab3d9b685dcc0f266a74b1364ab18edb42d1e33451e42568db97a469d4550b0ce5793e37aed422a66aa253916a6f986b93658a9b099a3a8f165726ca735b) (br 71 (k 7 15 0x8b2acdb42c4cd564cd1615db6386178b09cccd17558ad5acab3d91d18aa5385164cd1d6da177312625a9ca42c5aa6938b8adc184336e465ed8b36e5e474519b70f2b92f48e8e85a6c2e499566469ca5a9aa2e998c336d8b5b) (k 6 12 0x264d90b9589262e53a8597630cbb44a842e53936642979622659a6d8993652a2c4db334ca2646ac5)))))))))))))
(br 138 (k 7 15 0x4bc5e5456ad45572836924651e5eabd64bc95725eabde68255cdf4bd5551cabb86b24bd0bccb041234dde6a2858d52c552b49c2d12ae978a9a0b64bc9b29a83158666936d91b2795a5be246c89a15051dbcdd5570a592eb9b86f257b736b13b5051dbaaae51d41476d769665ab211268b82ad826c9a2379771dbe97d45ebe28a63c753f4b6d6474e1acaa6186c13444db865e346e135e8f39) (br 150 (k 2 3 0x1a95a4b9) (br 142 (k 8 15 0x1463149b6a932a11aa62d4435ca95c58a354ab5d94ec126a6293215691e1c4f5b65e2f45d2645ca8a51305be182a8df5459cb64216a554a8a154a56c98233daa19e6ca94b509b56ebe93d14679065f936d59cb442ed52608678fcc16a8b357c6a982bb0796a96a58e8acf12fa2956a716ac59cb845a7164ed835ad69b78d9638b4a46abad76f2d6ba9a260b1c91a6aa3ad6abae46cd15be2d26cb05990d960b1e9a665459c8ab36d575341a2c137d7254c2d3914d5ad39549024e582708df5cb142cd52709a25ca725fb3c2d6abaccd7549822d572bb6ac846a94e55cb4a472f535b26157d31cd53645a9aad19cd643853b538873344296a9aae6166c98e29ccf48d4742dbe42c85b7ed6304df31e9a1532121470972385913055959aedab41) (k 7 15 0x51c3da825eaa414924bc9a427d52a3dac5a8a3999a245cd1b5ae42c4bb6bd6ba3a83691722d723bcad37f181a3ae251ed6b4aff891174cd0b4d6aabfac757017b752d49d16a590a752c89a2d554b9228ed5b4d342d6d58baa6a6a6739)))))))
(br 170
(br 158
(br 107
(br 138 (k 5 10 0xa5a7e91a8ea0d849d1b25054784c6c366c223b09366371122339) (br 132 (k 6 12 0x98a5a908b9938a0a9a8ec9d3fabb044751742efa506d6a9a8eb29414c521a6c6c42d478daa670abe9fa2e96a631122339) (br 136 (br 172 (k 2 3 0x12d4e541) (k 6 15 0x47563c3b12dcad6ae8c161a828bae48d9c28ede48ea62990aba471b43cbacfd5f51e3a4d55d98b6539)) (k 6 13 0xbfb554d2debe8c52d25cb12e12d321506c25a4cd5445e6a2d91476cd04439b262aa2a0b045f6aeb3a4630d41a3c86361b2c146e9a2d2a8a8a5ab8559141549c2609175cc85ab1d4e52d))))
(br 173
(br 136 (k 6 12 0x24652d1d48f169aae491a7f6f1c28498942e629ad4c6ca7284ac71b3545c9b29c95f84ab2bf091e2d355c9aab3) (k 6 15 0x2a2daa828490f49ede63c7493a626d5758eaa74d17d51d6b8ea9a1b284c76a25bd4748e8218ab49b2a8a171d989419ac6ca896aacb54df4b5392de4e9be474d9515694c48ead7098da7315))
(br 95
(k 7 15 0x159504a0c6c29d52979aa608344c1bfd45b25449998a5db04d126ad9988d9a0868a82a8c6cdf306131d0b9d5cdf5351b3563b214b437c68a126cc6d2f8e92fa0939364a94857b150d955d2f57e3a25f1d61a724feb2236a5d5d3f42d5f84c442a31d68ad2ac8a8a969da831d48d1b6c91531491d450b98a72141a8a16afc753990a5a2a2af95a60c748da3a90abf4d565418490b425315662367)
(br 89
(br 191 (k 6 14 0x1395e462551305797095130662ac8b95a579909216cc752d0e1345513665e56aae6f9172f6731517b49d826fa730912f55884d851e4e88bdf5574bd215c94755d17639596a92f57d4b55f1711) (br 197 (k 6 13 0xa7548c198ab25468254559504df535b24fd8151551172549265db05c25aca3534d937e431d4b4a08acb8551504d13665e59d69366ae569bf1513147572bc9316cab3111826fa229fa4f09) (br 136 (k 6 11 0x36484a7485a5eab30a8ba12ac8e15ed5f5449bb3a16b9216afaae52e2e3849b2ee5ec723a84a62aced48eab2d5) (br 132 (k 3 7 0x535c2bda4ec137d39) (br 138 (k 5 14 0x384af30c565c254a82689b24d9769dcbc6c98930d7936583572b4df2be918e1366b339) (br 150 (k 0 0 0x0) (br 142 (k 7 15 0xa5976bda775728d6b2426cb7cb0d342a4b5708b95e4d4ad2b9aa642ac8bba0b5470aa29dcbc708e1b49416ca8a5a5615aca3534d937e43bb15215551305c2546826c96b28d4d364df90ebcba898dd5c21b485a88a6b86d259d575aca3534df908b931d7d6ce8cab9615bed616ae156541485aa484d96f9514ee5f97) (k 3 5 0x1675a4b4dd54d29b39))))))))
(k 7 13 0xd93063b515344daa2859be97d046255142e3b310b25d8b4b132f8e9892e56945d0baba9ae112f48dc33912f4e5c32d0b4d854d8e91d2f5829c8c170c846f91d504812655237e164b5215353970aa30923aac9212d5c238539426a24255933c5ab161711)))))
(br 107
(br 136 (k 5 8 0x955c68e8f13f4aabab8c6cb897eaeae46798a85a2aa3a0535) (k 6 15 0x5cab254a768b932c52eec2595675453b504a8cfd178d885c6d61a6c75390c954636ab86c9931ba6a7309151b0885b24d9424859b3418da7315))
(br 173
(k 7 11 0xbb46ca6a376d364b2a8246e9b0b17554cdba6c9c9dd4428ac92f5416f9535c4b5595418da73153844c936848bf29d1e136c5d2c6ca8cdb26abf5c8c50875f99f0b49d358d89b3458b59c445c98e88a9a535515053526b172da9aaa212c8733dc785cfe371d)
(br 95 (br 179 (k 7 14 0x6898eb698ac92f5510b2c6d7564c2d4122ab299e9996b4cea226469156d9236c96293b4cc9dacaa8a7e91c6d6b5854d85c745454d8ec848a846e7e99d954153616b6aa3091396299e2ef4b5048dcfe1711) (br 197 (k 6 12 0x8d956abcfd172caba8c3346a32f0a8a16b2c6d926c95150583154b491a668ba1655e2a93c84b29b242d6d8a923a8c2460db23159e8a85acfe1711) (br 203 (k 5 9 0x22b532133b4cc9da9699d5d775bc182c55b62aa8a4288cbc42e2299aa296a4327) (k 7 15 0x9ab64bb31446ed3651695d67eb9a9b0b4cc8da66ab8d197d441925aa82a9192d1c48a2b26da31eaecbd3ba88366373f85c548aadea8cb45451542d3345e3b2149cb2ada1738dd9616999b22e70b5b62a4eea3090a9c9d8d6cb06315836789cb162a2ee93cfe1711)))) (br 89 (br 191 (k 5 11 0x19e629b285c742551e2e72f45d0b55d3b638aecbcdf45e8b152430922a85856a56cf11) (br 197 (k 5 12 0x535825965e364a73149b6fc74504bb4ed4b5465eb592f5953b506ae6fc55091418aa1711) (k 7 15 0xef6b4ec38696cd977739795a58545ab8c75153b9c9bf152765bd61b989b584d16f8dfa6831533454d92ecef7314cd16088f2ac85b1d5a2decdace57aa32f2b4459564db7f2f1d18245e726fc244268e584e15b62a43d4749d3f8594b42f6b11))) (k 6 13 0x2b5518da8ac9216bd50428d72479565450b8d86cd456d3165ea68c560c745a447c551743d2397a72a6b8446d4d3063a70c844d9c2156952057136d8a85c44325414454d8591153541b6aa309))))))
(br 173
(br 132
(br 152 (br 168 (k 4 11 0x32abad9d4591a674d5f5274ed15) (br 147 (k 5 9 0x46d3917e579b267975478d933d8f4d28e9c99f2d0ccdf69b3d) (br 133 (k 6 15 0xa3a7e8bb7d2328f4d13d53491ae2b29936761d7e26d71324a76f99e52efebb835ecf4d504cfb786495a9b21e7f1b13d8daa61729b21d639fa8f11) (k 6 10 0x3052d37ca6a831b147baacb112229fa8f1514731cbb4ce9a9ea5a283655e48bcf63654d474ed6d4e62aa9)))) (k 8 15 0x55c42ca3e3c59deec242ca92bcbf639415848d2a4b55cc742669ddbd618ed34af9c2a893f51e3b110abc76673937c52d474fd0b889be9ccb427d3f365665d93a5f97d28cb2afb6131e9a9cc9cb2a9a2a569a3885a8457a6cc7ade5794e8f222a5ad2a8d9c85aa2bfade93a7e604d1445515a6cebf0c2e3e82a68b490ebb535413650bb5842adea9322a0e16fa59d6f4fe225068ed78e8d761d3f49d915ce731b))
(br 136
(br 152
(br 141 (br 83 (k 5 8 0x62aae8bdb44f54db5aeea99754f62f352e237d7f4dac66baef0b) (br 107 (k 5 9 0x4c9356c9934d1726cb133d0c345d539a9c293cfd391699aa1741) (br 71 (k 3 7 0x62a6a8b95abf49d39) (br 65 (k 4 11 0x264d145d394db8e4393993afcb4abcdf) (br 59 (k 4 6 0xbb334a31766f37c62a164e64ebf) (k 6 15 0x7f17f3faeca34fc8a97662abcdf051b24ad1331d4ab32aeae29c93542d272c97223a792e4994092768afc3155e6f84924e813457e6b)))))) (k 7 13 0x3133f51d3d21693a644b4b53cd6449d6a96ab26f9a45be1e8b8791649991a6610b316deac9b34d938a0c8d4b4cd27c593349d3510fb7a6b4b506fa9ca3cb2885adf274788162826e1670cfe2a9ad4cb28a5cccacaeccf2eb3d708e1c493d5f4d9474a39999edd4a528f65858b2cfd5351e4e1b56110b0744536ee240b5b3d4758a3145bd875f67ea0aa6a5a4f5d0ccad4d955e7e6668e93dd66ab9))
(br 142 (k 6 10 0x1aac15446aac3592c29909ab1268ad4f2133b89a29add58230ea2b90a3cd4c58d89add5515cb64689674fe3739) (k 7 15 0x29cd1baaca62a669a9176b986b9099b5e2e87a8e8db6433e37390276cf2d544bdad499b05895c8c14c8a9c8d3f69d1b9cb8443e469faaea3a3630f329a8a8c8db251d574fe73630969b28aaa2d72c6b7aa26fc3d47918b9384d71af5f9f86ba1eafcb53f8b8a99aa87c8d5f4fe722bcc3166a6b5e6759)))
(br 152
(br 142 (br 156 (k 5 11 0x5dedaa8b1e22ba331597a3d853f0a72bd525e5365c4c3ad36b9fafe33dc2a88bd62aef1b) (br 141 (br 139 (k 6 12 0x2da62afccd0b2982b5b86d25c9b33d02fed263b04b9365759ecd426e7ab9d5c8596ac8ada708b9365919a864c559b412db4d) (br 159 (k 6 15 0xd13042a2ad71f6e179165dae632485aa2932a2bb5f8a725ca32ed4111d06870d153906af0d13f9c2c32fa365929ab1e1a2a785a6c5a93230586324a5c18c55b551386d6d7) (k 6 9 0x13d27a7f23d711ae26d1f8f2a37f14ecf2a29aafc968b9365699e85fb1eb7c8d915a6a26245797ed118ac361e9767))) (k 6 12 0x364b296a62ae4a890b544c0aa38954b722d57545ca8cd6d2ac99222ec52d5355cd8423cbfabb1c709926c8d90ea6c98ac76092d546c34d))) (k 7 13 0x4d50b5067ea5a6643c8fa3947a998f6116b346769993fb099222ea3dfd6ba996550535a285697e5aa6cb363b7c5162eb28e1a988f2fc26d925f96b6bcfc3667aa2c5e6a1626c96564cd49ae5c4d89b64ac6b79af0b386831b276a2a3739))
(br 150 (k 4 7 0xacac2baa36e1344709af39) (br 154 (k 6 11 0x2fe37692e559282acb646f8d956682a8c54a8a36a693352d474fd2745c60c6ed20d7505aab51b4c1695515cab2e1) (k 8 15 0x1270538b2b394253567895648d982d98ed44b0aae17b42eae2beacc5569b0b0460d34d98e82a56d545b268a8f1d8dd04546462a4626c2b8ad6d58e9455c8266d5b0c76d223b614cd17a082c94b4cd3f60c745063b1749eae16ad5a688ba8ea888f2bccfa0c75278d923acb8451dc26ba8a87a36999332d62e493b84bf99893acc9b68b5499ad6c7b5a454a168ae36117f59d3f2ff0e35cc561d6751d272fed668c6cb397599d163b39))))))
(br 107
(br 158
(br 136
(br 141 (br 163 (k 4 6 0xcf1873563a84dfc61abab5a1367) (br 159 (k 4 7 0x26a5cea2b28e1a6c7431535a9abab3cc509) (k 6 15 0x30d6b217874b498a9ab595d9a85a99a6097f09364994d6fa4d7220bb70a1662b3d8f2ff0e23ab1d453119f3542e835729a366da849c3172c723))) (k 8 15 0x42c53a836b55ca315f43d3f59e66a99534fe4621499304671ee2e54c3b5668e2433354d0f45c7b51ede81136315352a64d6dea6dad9b16d7b2bea9aceb9b6d0b999535ad3345e4642d6fa3a3c2ce66a9a5a91a2ea38a708d415fc6726687a8f570fe2a9c2a35d89aacf3f51cb624333167486671718b236d9173d857eae87cccafac34785ae4566be9f90b26d355a8c24cd473792d1129cccd4745a825b62ed5))
(br 132
(br 156 (k 5 7 0x14757c70d9496d4c93d6452d518d8b55c95751e8b1d2a74d) (br 141 (k 7 12 0xabaa32745c33c70c5e435353426e166c94e5fcbf0e1beacacfab957585515356bb78811ecc3534db5ae2e385519f95793c746790b14661b3c67afeae18bc7d5cdb5aedea5aa654d278bd04beb36b4890dbc5f6428ea964daa6fe0ec832fe578bb67aa72f47) (br 96 (k 6 15 0x17f0b99a6296a422bf4b8b8d993a7e49d154c521a3d8410270b12b5c9e828aa5a90a74386435302d617578e90b4c95246ae4939214eaa74d) (k 0 0 0x0))))
(br 138 (k 8 15 0x2f33b4cd47216a3a6a5648f70aa228e91e25995e56328e91d66822a579908acb03354c56d315b36112d546c22c6429d2aea38a95a5795447b305c22976755d3f989354ed1713526eaea3d05b31b1476095a565474e88ed2d4558d1751e37392f244b124d547b494748c9dace9faaf33ac88db8523091b8696afc5d479caa22a5815e454ad2e10e199a46a3d66821332d6aeb1a8aa95fd610b554e25991172d63a58ac6c095770da4a3ce642d5) (br 150 (k 4 6 0x28347172bfb12b4b54c1) (br 142 (br 106 (k 6 10 0x4c96aa28c52ecb59cb848b89945e725ab042664caa5c22e4994e58351564384b96797659c9dabf5752d395366652d4d8bc84a8982152609c2bb24e4341) (br 166 (k 5 9 0x2b26db04ab9c2918e19f951484e1b385adb3413846da4721c5c6c28e60aa569909c262acb61) (k 8 15 0x1274ccab9692a642486a222f692a5c25a49a9322149554dd6822434b545312174139ab361061c85415aeea6caca9a96a4cc61265172d58ab90cf3156a6087099a60d5e62386a21335713261d45476c85f5695a97dbc9875716ad89874b2aeb0af2b39874716758697179081bede4d59e5fd5d612174b45d47183384cf42eaeb6ac2a8ad691a4f73a0c6c234c52d582294e1519322d565316c2384d94868a59d8729ccf5fcb9b76b3aa33f49cb5d1e3739))) (k 6 11 0x26aa3a6753179ab97255ed255d69c485a6eab545efed505d1ecd53056a51d73a085d3058651460d4e2f1b051ad4a74cd52b4d3493a663562e30ca9c5e3739))))))
(br 136 (k 6 13 0x28315475352d6859b68f11f7d24e2168f5fe5aae9029ad4c1775d9393333dc26295351e6a584bb2b4bfd593526b47cd8f66da16b90a9cd51d6c93f4e54d6794158d398a94d506171b) (k 7 15 0x11b26c56848676c52969da2eaca82a3c2ca8ab2a0a8ebbb08c1a6965314242c162aa3619c86ca6aa8d5d4145c29cc3a8a833f2cea899f4b0c3d2d51b3a830b8dc749390b45d412ae93d36364fc93d352d6093349d519cc24a3a6687a2e4267e58473ab9179ca8a297355ad655146797f3b26a4d8c970d042e65f95a61b24d99a935386829dcfc5ad5d9d94585d9c9fc5e3715)))
(br 95
(br 179
(br 152 (br 136 (k 6 14 0x15954d4b5349b2ba06cae56b1d644ad326961714394d4dd2d658d89b21d7791aa617c8f99c2c26491b8a7264841a6502c5) (br 132 (k 5 11 0x115534bb33ca6a46a0db452e366f94ba6c2c236c5adeb08e647d364690a2b51) (k 8 15 0xad30446cc764de4b53449c97a5d88da6592c5192b2ab36d5446495932712b6c5c588b2c6d7527ebaa969b64ab30b217411766796948c456366fd2c609bf595046c99f4db68a92ec64b65364ccbb33c549a24fd1bb2b6515a885d4bac894a5ad2d592ca91d856b09b58d3b61d6ba5acb1b2774d858be9271b08a335024a952c115753636c962c7445d928593922b4b115a5a6c60b15635850b1926ca174d564a58d13064699d463b21))) (br 136 (k 7 14 0x544c33144d884d2d3f4ce16629512d699d7c5995e52b150b2c8469650b26c2c982c51088d3155f42c6c98a9b1789fc2ccf314971d05f1b68d9cc872bc9b8ea0c3044da7257a644ce1667ae63a7510b8e98646c8d42e12ad) (k 7 15 0x11d0c12a4cf2af1551462a8ad98ed44bb2b42e5a16056113fafaa26ab44548a962b063b390d5216c10d52d582b93663b410558a71c552545726895155d471b1129c9526c972df0b54399a5cb04d58ec852d2364fc1474b4fe16b6aa31b2beb695fa8cbc85952c18e860c754d5055a5351b5d88aa36d1132c15467309)))
(br 176
(br 152 (br 197 (k 6 12 0x4f4cccd5755a49ad745c66a93ad4a693d546baa2c252d193211414d4b7aa6a5a6771489652d55a162b559577152aeaca9aa08a8cbe9691a7685a66bba2f1d) (k 7 15 0x29a64a8291db50b49d5117ab2ab28591b42e82182a92a697b666b1519242d358ac848a8bb3258ac485de7d775a616938b4dfd713266b1125eb5a460a751a59359da66859334ee2f1d0c94e51d4252197a4685a6608a99f1da5915486a72f48d3b42efe5cd935ac88ad72331f4b42d634cd3bb7aee54d334ee2e4b64f97)) (k 7 15 0x484d9216a6959536f30923aacc444be3ab8a72345393652123a56a73094451f7323a9685c9825486b1d9091da09b22165392612c832b59e264ad3046b1d58c9f2ee12425592bf1d88861ab284a231d1b2ad2ec8f8b2729a96296a426c8df4e61288acc909b247622c5))
(br 152
(br 197
(br 136 (k 5 10 0x267574bc4c992c513d5beae52ebab2a9aa9cd42aea70b2bab2aa696a9b27) (br 138 (k 6 15 0x6797658ada3066a62cbc97c5d0b4cc2974531c5eb2aacae2b2b628bb36c3d4e5f7f157752ae5c51d506969d9734ee2e2e6a2aaf519fc6c9da668da5edf) (k 6 13 0x2836d2775142d232aea6c9cb9a765353b52ca6a97739786f95a60dfd6318a9ed2d57173a8a82a5c6e7e0609733d4cee7575054d8bc752d11b37d338ea2e4755197a4f21)))
(br 203
(br 147 (k 3 6 0x1512babfc45215152d) (br 139 (k 4 8 0xbfada88a1690d4d332a73b) (br 187 (k 0 0 0x0) (br 183 (k 6 15 0xc95c4ab474bb5ac8ec6c54e5f3b4cd0b48d2d15758d598ec8497a829da17092824bccfa5a4699a1711) (br 191 (k 5 11 0x54e2a9ea6a90a133b48c88ab22a31b2e545a58aea96cdae6c3c5523486a62a715476772f) (k 5 15 0x23ac695b3d8da7357515512728ea7aa8d2ca0b3684d8c18a61c556d4d65e90d4d2342d33))))))
(br 215
(k 7 15 0x2476d2e75142d272feba864ae2b1cd50b173abaa717217418d85dd4d631925eacaa0a6b73151a9cee5e2af895b5514ee73154b45e99237cb1a669dce62b2127a9989aa4f539fa82266bfc9c9ead6a9cd6ba4cd3542d27a6c44b59735bcb4ae71b9f897cfe7691a66276b1a471b15158e3699dcd6f31eaea0a9b1d)
(br 221
(br 132 (k 4 4 0x4548adb50b27296a9b27) (k 7 15 0x14d93b653329b0b3145d5b2d0aca85cd43465e8ba76564a2a7eaca97894ec9cc458a5653b446da324a337cc1296a9c466a2973f85c5488a4f2d1be9cc848a9769993b52d4d62893192c52ed363151533d332ed5222b4bc48a5dbd4168559595799a93f5ce171d))
(br 227
(k 7 15 0x5ccc3166b9aad155140d6c8906b9d45418ec6d2d23aa9ce50915d5a5539aab246e171114b26b516455654572638b19674b4ecbb296cd9b65ddce2a2bac95b5352a2b1c748326aa0a3b738da462969dc55519082a68a6ca7b6352d5d22ad0a42caa9b518493d2a7352a6c588cbc9fa82b1915a2a9a91a769997342d21a9c5c5a89ca675d4b54d88a4327)
(br 142
(k 7 14 0xb9a233f135a593937d574eea26786fcfe164d55142ee6b90d924ca5a7b15296cf97a16999519da2e8f2469993918a6c9732fa5a8225e85a769cdfea37d16b4567e3143656f9ddb45ce7ab799b48ecab5cd6ae26b574fd6d42e82344835e56b5b5655a4b5dcd57186484d968b372fa896d5450ba6c6c97a768ba16c7)
(br 132
(k 6 12 0x27a8d4545cd9e515575953b5062a9994d5daa4575929da42a6ae75127eb9c2c9faa2ab86ca175d546e727)
(br 144
(k 3 5 0x6091f2f37c62adb39)
(br 150 (k 3 6 0xdfa9a2f1154527) (br 138 (br 185 (k 6 11 0x4d95e66cbca0ac6abcfcacc5c649826fa3620622c52b245d3388db4aca8aa992fa58ab55d459fa2f355450b) (br 171 (k 3 6 0x1354463663e1d4b) (br 139 (k 4 6 0x13d5653b34acdada85d4d69) (br 136 (k 3 4 0x52d3d54c4d6a73f) (br 133 (k 3 6 0xa9aa2ae8fa5459b1b) (k 6 15 0x13631966a93148397a6448a3c2fab2aba6c676b4b26a2b6a8cad4d42ce5e66b04b8acaa2965546a6acce4df)))))) (k 5 9 0x272c55350b49c4e4d94cd7f93846e7f7f85d7454d4d52d69bfb525a56553557b896542d9335)))))))))))
(br 197 (k 7 15 0x97b1535a884bd57bfd450260c74354b98ed040a98a9aa609b3512bf418eb452d0df18f4d2af1b3563b210df13f53636a32645cda32f3046ca66859264bd9e8f2ce3a534c1166b1d055a1ad7f2cd764fc244bd336c9a25c8b9d454b095666e6a5a67574bc1733fb9a16a5d7e3a27e97c758645cabdfeb2173afa171d266bb27e1311) (br 98 (k 5 9 0xa89031d305392c52d18258c8426c996694a5784fd2f2bd568dc758711) (br 89 (k 5 11 0x23ad906cb463b392c4c14d43563b214b44e98e19e5ddfedea2c246395e619ab11) (br 185 (br 53 (k 5 10 0x2171d51497a170923b27097ad75f4d52742e3a515279c91d516e379) (k 6 15 0x15149da285902b4ab2a09516cc74c1484a697b092a29aa1711067a16d1364c18ea6a4764221646d9f1d182ad4e61227309566228f)) (k 7 12 0x364a71d4b53923b212de85c25111398e927908afc75655654d0a6a58485342e237911746e129a91d90a5a2be2a88a0c3649342e3a3a93e9b0d93054b8e8afaaea5c767296ab24764224260de54b8491d29709566226b))))))))
(br 179
(br 77
(br 89 (k 7 13 0x4bc424a96397a629116ca171d24697a2e909868491722ec524cd98ece49c96270a5a3862284ab415ad942e3aa2a5a9085ec762b0f23a6ca5a90a12bb1c231d925e8a6a731d48515445b22648eb7c2ec458a45511588b95d822d2d878de9fc461731) (br 152 (k 7 13 0x504978f64289dd4dbe731be812ac3155142d1764c6c4c98a6f99b36d8b4ee5e324d912ac542d518d854c6cbb37cd1408df365571d14656a9ae10a5384c525b0b3655d5c9153150b8d8d937d5640c44325418aa8e5c93d36515b688ab7e1648d15a8c2497a165450b25e57a16361571d425bf21) (br 98 (k 4 6 0x484b10ea409624cc44e1) (br 26 (k 5 9 0x264d92a4ab2c456a1eb5075849c28ea42bd30cbb) (br 17 (k 6 14 0x2642e4818ea168da46968b529622334b52f62aad23a8ba5a908af8a8ea8315b0f075295725a947444a566b7cbb) (k 6 15 0x2fab2c6d411b22e42d15c73514ab68902a0c744767291b852d16a2f56d6c9626697670c54474af8d91d2c4a56fc840e6cd594a55c96243d6a6c8ad3658711))))))
(br 71
(br 158 (br 89 (k 7 14 0x1474e457b1661956384a9538a9264a8ae451916a8b859e12ac118ee162845aa4c56c9510a35c90ec12b6171d4b4484952c58a4c4ab468a5c8d5f55d474bcab7087362c8785c442f2b4c754711655ce5c248d47152a29c34b6ad8b22cacced5f151474e4ad5493b4bdc2a891151e1709) (br 132 (k 5 10 0x832b436c8bb987a22d5a1ccb9344cd41aa499d449da5ee114b45d3b4ce3a21d5a4ee8f0b) (k 7 15 0x57890972a525545a89822bcc110a5aae552364579862f1958a0c560a36b92961618a5ab05391572f70c752d0b92bc56b0ccd4694720c7b22cab708b296ab9294e133e160bcc362c4446d52a891a162a9234c566860aa48d3155e4bc97d5d1111655ce5c315))) (k 7 13 0x43d11474e122270a0ca89c233e177315246a1684a2228c9d9572f4447570b4457a76618a910f0b385a21d8bc625521b260c76a22e4a5859155061288885c754570ab48a9620ca6cc7509444adb68a93891d456a24ed1748d1d444ad7091d2969dc551162856b0421e96a3c4616b3))
(br 65
(br 158 (br 89 (k 7 13 0xb1b54c115e5048b5d8e1538b9295213858a678c1859b31d4b45c90e57852b16622bc8758d8b22cab7098b21e1711216468a3ac72f5bccf709be4e5592a48b4ecbb57c54b49615bcc725f45708c7548a0cbd314cd21a8a1709) (k 6 15 0x516a25148554a162a5821cd3b2bd8a305c31d4b446d9a57854cab9795ec170c544ec871cc399bd3f2bcdf548fe52941a893b858c170c246698a70860c2c609bec5384e642ce14395f11)) (k 7 15 0x68db42ee3a8ad449795a8ba4690a22e11be88b1443d8255a9aa2c2c9792f37d0e9d88ea42a2a2b5122e2be3a90a22c5156e12370b06d8dec63990e578bca89c285906e6215955d4b2a73152a309384629031111544616a88c12ad1170906c237cc11d445154852952151485c5458c878595f11385a22a4852946695f15384a8c2470c455aa7))
(br 59
(k 8 14 0x8d932889831d4e451982bb43c3854a5aa2a23515514a9176e142ee637d1b1877f66d632ed0fc59644691d48d2d45521445c251d0f859ac30539484e18ea5a0d71d51c7543e2243e2ac50accbcdf10f33e72979beb9182ab29652e7f1b8e840956c12b53937d1b8a85c9b6679930b08148a1e64b1455b862219f0b29b5184cc49c9463653921e7b27e37dac6c9c29dcbc9da8c3d9169db7e3a9684747543d72c523b0b272a395ae11c2a395ac38889fb8451a5a90aa55142e1262c97a1c4be3a879cc1edc36313970d153b37c6094656a229c9bf098a8b593b9795a518c76fc74a89c25195a516726fc5453552a8c242c52f6288b70c441eca388c2e62b3)
(br 53
(k 8 15 0x314e11116291170d850b0af30d8a0b9c285888b1464a3aa3a1f0b386c2a72b24451a2b31d51cc943c88a9ab38588519a9946dc2d11465350921e51c46162ad0b59859c7509a88b954cab5151b70ab48e94584a2a1b31d4545da7309a88564d5a89b31d4b511af9114bc3556191a2e90a133912f6aade67a2e49c746a88d25c3751aec8e89d84ab5c20af609331d4b44fe3a3aa8e87c442edc287c558a33c8ecfd4710f0f8585463a8d0c18eb148ea830b1763054d8eb8470cb437cc18e9c3212a2535c285c24a9a364bd23615598ea8e14699b855142d5a3150b87c454f3d)
(br 47
(br 89 (br 158 (k 7 15 0x13951c8799ebf8d5a688b9ee7215f394fd4d12685a7ed5b5867b553958d513045da173fab8811c261aacbb4ee5e2a4611d49329cc5235bf1d4b446abe9885c9326cc74529d50f6284e98f3951cad7089727617111528591a176d5274c7578e651460c747525f470974bdaabb70c54639524754531dc2a89764fe1709) (k 4 6 0x12f304386c31137c6fa2270a16d108763a8aad)) (k 8 14 0x1562bd847310b56c6c5d4b52963aaea12b9222608ab6f885c6d535146da22b91c2ab56e2c2663a7095184a225446cc74e1192a0c5511569945ca362350b38716d1182156c197a225450b8d91b2adbe304df178e16890944455a8ae156dcc5685dc24d948552445094ee164848e8ea87c458a212ad2edc22752f1ccdf1beab0cf3d909979beb904caa5178e8a984885c252db2a231bd18df216549c2968af8a8c384ab444521559866d8df0d484a2270ab476591566d9d50f10f608c543e5e8daef1615237d8a85c7442d176095ae118a859c3111166197709486e73d))
(br 35
(br 89 (k 7 14 0xc554488b850b2126fa2270a16d115663ab45189d956cf29c70b145caecd918256c2e3a968c34c43d8de4595ec5272a395ae110f0b88855aa50b23454ad29c8eaa3976e1146459be97a765dabe2a1872f51d1722ea3d2c8b4ecbb42e133d) (br 158 (br 197 (k 5 11 0x33d4137c54a1670a5a2be2a30e12ad22a5a54b5052333e3a5922a8e9be7543cbb) (br 29 (k 6 15 0x609be304df3ac74708eb390e1204ab225458e85e986659c964102a2aa4e15463a85a2e91a5a42e224ecaf8aab445a170f13f8d946bb) (k 5 10 0xb7a2e2ad2b1d4b5094448595284d946fa1670a22b51c29d95f15))) (k 7 11 0x485111a31d1a2c910a7543cbb19e6f95e9de5c55ab4a9972a282e22aa2c2ca9386c23170b234a938752444c137c5e1b661a04ab16aa2ae55a23192878ea5d82063aa942c85c2511172a9956a2b855a3b)))
(br 158 (br 89 (br 132 (k 5 9 0x2e5450c78ea5a8ba42a92c2b7a8a63b84a0a2245a9698a6690d443999f0b) (br 138 (k 6 10 0x909b2a942c8d0c11ab215498aaf0d530552b4891a7f4b22cab9c8c11aab098f393a9634ed2fa3821cb297b54c594e43a8d76e1) (br 136 (k 5 9 0x9caa35957d31067aac7b5c90f6195ec507b22cab9ca8e56b842971d2b50f0b) (br 150 (k 0 0 0x0) (k 6 15 0x2aed5534a3ce41ec8b578d5234df0a51ccab5491ad12e40fdaa51a5e56b859e384c12e5762e5452ac51a9a60b854e2a5b237c70b54c11aa609c495628c127e67a1d3b2b6171d))))) (k 8 15 0x8d932889831d0e13ace4859170f14660aec48552888fe515c24ee16222b2a2a8d22a4eaa4b1a770b38746445151522e6a285902708e155a8b1d43c8da42bbc591551422e3a90aa4a2b846fa370bb996442d562a5512770b8d909444d11957222a84ab42a4e156994a122a42ca9384b98e964a89c2752ca70aed0fc587326691a2e88a42e15450bb9cc426439a7657b04df8ea5a3862a334e151cc32bc7543e2244437b04df43c752ef16c5)) (k 8 13 0x85c75393250f2ec46e2a475211871162915a888b2ecab70a17732a27088ca89c28588dc2d514742eea30921711386c225e57c6cdf4472f8b0a31826fd863a2c2a318e55b04df8a9515b6123156d88887a236153616b30295731da88235731db691d8588ed450bb98a6c2c8adb5518491542e221755cc75c20d954a16c7514ab59ab448ea22ad3b859452ac29b69c22ad425143862a5a94aa29648591a549c24d10b8daa6409569511884aa511156e11b70bb996d15658c55110d9154758ea2b5115ae114151e22a6c2d6646cb913b2ad52a88ad7094d85acc5ed1)))))))))
(br 176
(br 152 (br 136 (k 5 9 0x2ecab31c9aa4e85b646794e5d98a4da6a93ad49396b09) (br 132 (k 3 7 0x90a2aa926d5149d0b) (br 144 (k 4 6 0x17542cbb0d9609466fa7315) (br 138 (k 6 15 0x70d2cab5ac70a64852ec4fd16a3a5e3d941a598e2a5565da16c109b2be5e9fa66a32b497a669fa2f3918a4daa2df) (k 4 10 0xa923535315655453333c9795abb1830b))))) (br 136 (k 4 8 0x8ab12e136497a430945c5cb546ca1359) (k 6 15 0x9196397b8470d6470aa34522a304bd346724e56951551454551768594ea9272c170a831d0a9565c2a8973353642e4a95353928cdf8ec842857d97a969faa25651d4e64e859398ba4309)))
(br 152 (k 7 12 0xc14bc54936a8a4e85c2462c3d9374531c56aacbb978c5545be2ae99b1cabacb4545e731504daadbeb58a5a8eab978c7dbe9a9c88b8c597aaefa2ecd118a549564db7c333579ea8e5be972f09b2ef4abaacb395cc7460a12459224bd6a6f96356470d74ababb35595725654b536fa55d2751c85a4e5358b5945d8f11) (br 136 (k 6 12 0x13f57d2f45c296a8e663a8492f7098baca2eb912f61936614abe6d724cd2370a12aca2e22eacb85094edf44ccc3ac9477094754612c70306dab1ce5892e559708bb26ca5a8f0b3163ad5) (br 132 (k 5 15 0x2aeb5aa31d59559535410a93856b97d1d4b29a9cccd1742c5f56b62e5e2ee73271bf21) (br 138 (k 5 7 0x978d94d8d55155f1d1212b5364698ac3132b4ab24752345e721d65ee1) (br 142 (k 7 15 0x859b2316965dae499b1645a96df2b2afafeb791e9f8a76faac9f8d9315bf6b2b455d352f18a132c5364cf2ed723154b26c2e90eab47ce457d6352d5743e72344e197d142a4c1909c24cc90ab2b55da826887098b3927351504856792156616d5) (k 4 9 0x12748d6352d472c75728d4d22f39))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, true), (149, false), (137, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, true), (149, false), (137, false), (134, false), (140, true), (161, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
      · have hcell : c 162 = 0 := hmem (162, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, true), (149, false), (137, false), (134, false), (140, false), (146, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, true), (149, false), (137, false), (134, false), (140, false), (146, false), (155, false), (161, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 156 = 1 := hmem (156, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 0 := hmem (162, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, false), (110, true), (149, false), (137, false), (134, false), (140, false), (146, false), (155, false), (161, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 156 = 1 := hmem (156, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1.main
