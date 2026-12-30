import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1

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
    ClosedState 116 238 (0x400080180000000000000000000000000, 0x15c775404000000000000000000000000) ∧
    ClosedState 116 238 (0x2400080100010000000000000000000000, 0x15c775484000000000000000000000000) ∧
    ClosedState 116 238 (0x2400080100000800000000000000000000, 0x15c775484010000000000000000000000) ∧
    ClosedState 116 238 (0x400080100010000000000000000000000, 0x215c775484000000000000000000000000) ∧
    ClosedState 116 238 (0x800400080100000000000000000000000000, 0x4215c775484010800000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 111
(br 142
(br 82
(k 7 14 0x5598e8da8a2d61b51086c8531c69340f6425456b79071236c1a8a8b3d071305473a84a9e88dc4d0d41ea221a83d46b227ea6aeb512a32d306621164d966750e224a9a6154642a92f226d0b8a8fb4c64242c43926495a88dd444d45522534714f55154d242c286a268dd45754856a96855accaf2d4492425ab1abab3a71548b32f4b548a247da6e5452742e3f09)
(br 190 (br 90 (k 6 15 0x244254fa5791b44d032cd2243974488d2272ae3e95f47236819666f0d2a8952932162a9522d1968193723d46599931747f2a5263925238a165491475) (k 7 15 0xaf121454ba24e2561494cb3049e86d4b6520a9baa5b2912a6125a4d5e4a2cf4d20d3bd0d4c116846c8e65a1a6f51c3291e86a4c7218284dd457a132d2eab43ed1f4c5528c884d146d569d42a4751f68cc2430acb2d56a2a7d)) (br 163 (k 5 12 0x4bd57536668a92f84a9286bec435f64dc6c24473425f68c87d86c0c52531454facb) (br 73 (k 6 13 0x1563d98e8d982911cc9b10e579364686526cab46d22ad1825488dc255a7515a449f41f698aa5155795a63982950490cd251d6862bea22447d4683eb2d1b93952b5) (br 46 (k 6 11 0x15a6096b2931d1b43415291599966089121caf5a92d424fa2d49eaa4c1225194a8b55d46d27f2d3050956a1b59) (br 37 (k 5 7 0x2d5274fc3495a36834ad4913e8ad237431fd1949d7b59) (br 172 (k 7 15 0xc7304b32d4244875a8fa28ccb2cd5a3915a4d96629ca930426d8e8d91e3986c5a9830b1c9568d24e8c8fe2068f4351b3191b32d9b0d8f6bd0b3468488363993663f66304f68d18caf21c7222d1b2368691f8321a478a24693fb30cc7b5e80c5a8fa1366592d60cde6927d5a55865a3d1b4357a1516a424911cc9b468fb52c8d116a59f68de3d172367de0c868a23ecae46e6d7a4f95627) (k 5 9 0x1133ec7da368faae9398ca1a36aba4e1b20689e0c6396b0b))))))))
(br 137
(br 135
(k 7 13 0x8d2a5663f8b33582d91ab331cc141d6c47d5b599ec0968131c2b0ed662ccd6152b3304f74b46c54a4e27cb321ab5a8cfa2f88146d0d52847cc6cdad6a325431a9c1da5ce6cb0912a46f22a84a95660bab293ec72051b4355a5391b45596454a958a6c2ccd6a58f703)
(br 86
(br 177
(k 7 15 0x13eb331ca306515c813ea1a2f8811825aca48d4350e4348d52b2d5b20c468fe548632cd96fb11f20d075189f435970b12d45509245021683950491638a0a532d86a6c1f50d4998e2953e57a067d8cb31c63a4e9f435371b)
(br 191
(br 141 (k 4 8 0x13e7d17ca50af5bd07949528ca4cafa3e9b) (k 6 15 0x15cc70da6095e4dca47915e4daa569153a7a4a98ace8ba3e9b8fb42ccbb784d966659475347d4f96ad22cccb26e9709252a0a7a969194a66e4b5515bca35ec79a9ad28fc5450d3d52e5303))
(br 205
(k 7 12 0x21b6b4a428b8f5f6523ca3284a041f729a9a3646e0686a4c5151b86acf592b2a2a2a4c612a508124c4da953e4dd4326f4549d3352e9e2044992f0917c12f0945652871028aa6ca565849b1e81b2a1b71)
(br 212 (k 7 14 0x109544b14548a8f2609529f1464d89b42d5e4a6964ad3c2c51518329439362354acb1276543426aca515752d51525a4dd4481a2a8da4441a06c1948f246d0db49271e51b5a4c1456324dd4d5149bd3e1231d0d595538d) (br 219 (k 6 12 0x51559a9a3e99a048fa4e99b1c32d367dcdc65ca481c6c54a530d136598fb2cca31ad0b26d1b4f88c99460a052946d964a61b71) (br 226 (k 6 11 0x10946d172bc7da164da369f07d8d8ca21475305026653194b2c8489b42d5e4ad3d0d159515094650226d199b90b32c84a6e521acfb42c41a6d8e16a91294af26e364a61b8d) (br 233 (k 6 11 0x25ab4aa4a2a2a60a5a8dca49ea629ba8aa69294de9f0922a84a4e9ba37190ce579828d919183294dca9c6d9646c85b06a9a04578fa4da4ca54f89bc25452a4c1a792d2a493b2a1b71) (br 184 (k 7 12 0x24cb326c8c8af2cdf6ad9294dcc728e96859091e4af4dd3c24e529bab25288d1fcc14098e3ee369f12e19457204fa2f8812128a98329439492354a46c42a0536cb25a2532d2a71e123292a51949d945650a948f30d) (br 134 (k 3 6 0x2632d2950346d45) (br 141 (k 3 6 0x2446b2bcfb26d03) (k 6 15 0x49afb6724b534d45b5854c561496524a459ac8f249e3284a04465033712251561535314de123c9274de325499431a16a9a2e5714a3f92e4393e3ed061b49f20d36c7)))))))))))
(br 177
(br 65 (k 4 7 0x60cd48d16657bec544a1519154cd5e60c2c9b) (k 7 15 0x7d29443102579ec730f665a4c1f4a6658f6a30f6b312a46a6c1ec7359926518b3254af4da4449946599964d89318eb328c57a6d223d1821f4a5658c6399464987d29473599360e6b3304c71fc8725c3ea4ca326d224b0b165946599360e6b3304c71fc8725c9328c9b48964488f61ed666599c54912849414252275))
(br 184 (br 65 (k 4 6 0x9523446a441cd22bd304c7) (br 58 (k 4 6 0x10a4aa326d07237a350d) (br 51 (k 4 5 0x1f50d2343e92a5291a91) (k 6 15 0x12530424b095947959a3660a34a52547d10951af41cc7f529224a89315e54a94953e8c129ca931d1a868a55ea7c31d4a328b33e922868a3122ac94a9f5e92c424a55e9821f4bd3052259)))) (br 141 (k 4 10 0x16a529525798e9326ccb5bc5799707) (br 138 (k 4 5 0x5ed67129bda175f26e96a5353) (br 132 (k 5 15 0x5e952589f4af4dc919a91a52a2265204a99ccc7) (k 4 7 0x4da1cc9a86adaa6cf94d3d))))))))
(br 132 (br 129 (k 3 3 0xb346490a5efb) (br 141 (k 6 11 0x1f66598e578c72bcadb9a4c4fd2732d2f8fab6a486d524af9e8cb92d4c9ea52a98e65ec73197535263f63) (br 125 (br 151 (k 3 6 0xa5599625ed1cad) (br 133 (k 3 4 0xe641cfd4b) (k 6 15 0x166a9ac7352c6a59635454bba92652ea6c993524f12e394724ec3292532d4452116215a49ded5229a58a353d2b4bda8a331f))) (k 6 12 0x1310a956c7d2f43d17056e629ec9d3fa793f53898a5a9ec9d176584d956ad244735cc26c8f29d5a258cb2c922a38fa330b1278fa4ab3)))) (br 147 (k 7 15 0x1512a4b51e48ca4aab24b4b2bc465294355a4f906564892a498d0d3d4dc44c9454c354a2b244a94e63e8ad45536cb057a6e862c69b9b89126e3e0be3fab45693e88a95971b0a7cc59765ae620eb62ab4f56e4a14aad2463f0b) (k 8 14 0xa8c7cfb44465a067dd2446ea2819f6486863f937592668193d43551484ea46d038793e48aa42433750d192333325b2f7d93f52c8cccd2525286c86164951981831b1999a429bbed2f45c24c73465f612639bee863590d4d94f1b0ad7d9334863303a2abc10a5ad654922616564aa9a88fd1d0f27d522a5190631fe2a8ca9a90bec1568aa8aad28abd8c8fe54c0c2acfb2d4c728d5a3e90747cfb22c9f5ec2d22232fb45c54c0c418d62f91650d4b4cdf62b50d53c2d5e2424861697a2eaf0a34347385b1cb314387a3e23f2d85a428ab2d3731)))))
(br 99
(br 141 (br 125 (k 7 14 0x3bb0489a3aad0975c922426060ea27cbea95448d8e89140d5e7b12a644b9284b14351e0ea11d5a1da54a12445b2ac7b5788e8c50d4bb0c2b485318aca128e97442e9c5690b7b4358621442a1b4789a6c57a3a8b) (br 137 (k 7 12 0xa109f93c7d0d568ad28582ab03ba84a3a5e8e9ac48c7d82338951226b1f50a9304fe751f4355a294b91742a52da0aa30d15e9f42a6c4f87d8688e90a4897493a3b7b27d0d3588d1d887a3a6b2384743536a3) (k 7 15 0xab24d0b2328ea1ab19194358685a3c5f2b642a429689ba8e5d27e3211d43d863e94a49946a915a87cb5215ce1a9b146558be1a758d7b27d5b094d831a6c56982ab24a23d224fa8c48a4e4e10a245269b5c888a6ca324d270a323d5a48848a129b8797423d2287e4456a1f0d61c7c4f82155a4b972588a52b4ba86b0d1e24f0354c8b358932e4af08f49c9d1d15a47915484ba86b0d372b))) (br 136 (k 7 14 0x529714295a47c9e5649e96b328c182a908f60c9d2d45486a5b219588aa4296a4f2ba5b0c4da6a5568a61899abd3115ac38a85988f20d352ccab99ab42a55b1f15a4fad6128cbec3ed0d1565991f2b54899a8f2b9395d294ad5163303256569468c8499864d94c3f28d2f938558fead5eca93ec9394a9b2d61313) (br 146 (k 7 14 0x853055d2d4a0872309632113330d2123b03a8972268ab304ad2d4b9b2860c9d2d5467b5925a90d244ae069fa43192069991340d6a9fca41ccb326e26b2756a8c9bacf33859862acc342c2455661936ad21e41a9e2949ba393e25d5aa3899334bcab42c2ad7156c4e0709) (br 151 (k 7 14 0x23a55c7c2ccd624e87a5a8a9ad4620c8a8fe8ca4ead55887d152d29e23c9c28d7356c548aa1e93a1a714d896a6c4dc550a10f5ad46499ac3b906ab60c4d4b22a60a7e47a432b156a58ad2a5272cca30adb58fe939ad7b8988d11e55aa65703) (br 171 (k 6 10 0x84a328bbed2b49d0b40c08f61c9e5624e54cae068585d1bca54548ca8e85c248bc0df6c113747936a3) (k 8 15 0x8fd2485c6496a628fa328b899b26ab1acb330c9b8989b227152a6170926296a8e85a6642d1995c0c53d375551f849721371320c95b0cb316655c2d3340ca61371342c634ccc340c7e10959c2d1f272168988322df68f92b053559871347c84a06fbc9833aac8b1f8fb42c8cc0cf622b2b29afb24c12641cae4f0342d1e23e8bc252143c4692b45e9b0315681c2efe24e87cac90a6696a2afb1f68cc0c45a0655c2c8a92681a1e4b51543cce3ec7320f262feab1cc7f13ba8455872b52c14d563992b2ad064550949c4c147158a7272a6262a657032a254bec45c2ed6c124e4262649e5a44d1747e2a4c6964258642e6644e0612a2357d43ca135c4d3707185a9e81a3c2349589a0d82a3))))))
(br 96
(br 129
(br 140 (k 8 14 0x23c44d2284986ab14721a7a84ae4972563aaa4a315e44d2748888ca4ab989292ae3a05a8d898a522db496946c878d2ee3d15321dd5724c54d46e12ad127559724242c91d236ee51e1242716ab1aea3d4cb9a78a31dc9122c8d12246d0d111171b2e4ba1066d1168dd1c8d155a889a8aa444f509559731d39a949295521743a9851d0d259488b28e36bd2525ca9a8d892a232946c61ae6ee51d2724f2928f5346cde95) (br 125 (k 6 11 0xad2ac569065095644d4d45d1d4f45ec855138d0c89a568da4294929486be4a48325ef628475a1aa28d0a39d51a968b99588f22c5ca345ca563a236931dc9723d5aa9) (k 8 15 0xa949c5cc2c4764e85aa32515293a1692cf44955614a5c91f0b14a57aad06298aca37272b2b947529087c2d5b41cc4d620cef43055cc686474ad43e16216ad54a9c42493aa254cc6aa2e4a54c63a5450b49c8592d93cc498d0d22bf27ecb93f46c6f5665296aa22527b46e8646c9ec249ea3690ae64e25a84a528b8590f51d1750ca6ab645c9c948a1234a541c2e62d71211ec71155724785cc753135e528d8a723cad295561872925290cc51a15e61ae4b0aac12645d1e831b938812b52915eb911a5695e52aae161264bae44994a45a3cbf54cacb3af26b86b1cca3c6c7b0f6a9b168315aab0ad4f652a68ab46ea210b29ba9c48d95655a18810f2ab46c8da24559262ad02a3ca4a1ae49497255a36bdc251a204b94a4568912b52661c6c5a95a87aac558ab8dcae4e50d291cd5346d0f28c46aad5313)))
(br 135
(k 8 15 0x3594f2b12e488a1ae49146893ae4a117c8aa455a1754b130a725d721ecae11b2b9485b294912248d25c7f8d88fa0e8d25ca555b0c5ca521852b266a1c9d1555a0c47c6b20cd761a2c2970714a84c7ca98d8ab1524b89130ca5358b620d57531564f2a69f13ec89137189a8c959aea1a3e24e53c7d470b226a2909146458ff1b057ac88d9aa232916b1751aab61841aac6516420d576912509156a95287711a93c4c899fc89a4f4320c5695244d434851a52906ab12e41b0d72cb)
(br 132 (br 125 (k 7 12 0x5346bad53d14a6d474359066598647ab42aca52b4a18d91b4bdb30e652e26664b8509171b52d33bda344b91e468a54f63a4f89f4284f926af25c8f56aa48f95eaba264765e989475d51d4be671915e20e7e53571206670b) (k 8 15 0x47d2713398aaa8ea2e8c8a32b45697b8ec9d198fb2c49d19659195f92724f554666e15b1912256c9c3691a56aa63e2b4b929c46a8daf1b0a3a591f35e365ac2dc6c23f1b4a64a50a8cd623f1b35c6709292a8ce60e7332bd1b2f61d93e8ba8cf6418a72e4c6ae2ad35d8625aa52f428d1b3f8c628d528ca4ead65846a442448346d1c9f1428fab44c66a8fa4e8bad557131ae4f90699a3ab1852a4ab891a5ea7c8aa4e54ab5632528dc754616b6311f1751a9f24e8d8fead4755615a8ec9c730872a55aa346d970b)) (br 138 (k 8 14 0x14655abc98a5713146d70fec308dd4438cd46bc2c284d789a6f27568a142d278e87da465a49c4890228ab43f91b1461693c747dcb52a49c586628ec2c98a8b355e8fb32cc342ca4899ae44c61254a124444d4aa2e84226a5246566b8bb895069a554d79e8578a240d142ad2e578fe51a9497cc42e92659d02915691b49d13216a312233b0c1c54a39b2d7b1910a214ba294554c4ea174989d52a1bd4717490a62a58e849b0c8723d5aa9) (br 147 (k 7 13 0x20c8c8a54f94d2e68ecb35d1d172528b961825d728d1b51d30caf23ebca95572b0b9959ae8ec2c6ba56151c586b35d5e69b496d15f690d295de51d4492b2b4c3474af548af5c8bd23b3d25aa2de4579255b56348a8e34257a8aa330dae8ed46b215b1319661cad1f8885c9871323eaaa869135d1d948912b53f0af51b5c3aababccae331b) (br 150 (k 7 14 0x11f45c1b485294fe46952fb1f68fcac98a562e5298e9af0b0fb5e46bda529a8945294579866baa7295a490a52b949686224a1a3f292e66a4a4619ae8ed448b4951a352b91f63991655abc56b0c23ea23091323e531d54a171b) (br 153 (k 7 13 0x4ac2568fd74ba469592aeaab92c654a3e95a2ec32de54a56aa97b3151c12eb92bc4aaea97df4a57da2f1d0adc9b529287f25c53a44752de5490aad6184bc64a907f2155ac31cc9115aaea7a46ae4548fb42a6aafa28a71dcafade9aa0e8fa7c5748d2f53e2bccb28f1e244ee234bd9ad1c509f68fab52b89854d754524b5128b29256aa8a99bc863b1b) (br 159 (k 6 10 0x9ba5ea8a52fb47c94a3f2b47495a3b0b073244a32e68a4ad861ec92a32465252851aa306dbd8ba39912c36ba3b1b) (k 8 15 0x7da56234bd8fa5d0b1174bc9710a7f13ea9465f6558fb2ad479588322cab85abc50d868f894c7616a32563aa325489322cab18ca3578af4a4e64884695b9325256ea456c9456aba9e87546d15724845905b1e94bc68da42ab42154b568e74515912479466a21ce5244a442ab51a288fd8d2b90a32756198f1dd5328e9baa61f67311ab9af8fb2f4a32ad5e2f60e9f125ac9125c9452c75d949478ca448f947284b4a7b4347e6a32d9120e5794a9fb8ab411a8c9429335cae260e68ca9c7f2842091a9741c3f8e29a96f52d5a5295d1ce3230351464a14692ea314b1854639a2c39a264651661becac9194f51fa9ac70b6b95f0a55cab28595242e535d153811179e8a1c5e4b512aac884a60eabd0edab0a5e57ca99b94795c863b1b)))))))))
(br 129
(br 81 (br 146 (k 7 14 0x186899af9111a7317b652c34f2242fd22419565994a589314757a35c472cc499574f56c248d89294912244d72b612850d72b5a9664aca44d24490ba48d784cb4848afcfd1b45d43213276b92924e85c255a4a61eb51612ad0da7a86879af21) (k 7 15 0x23aa38ab87d0ca794ba19565fcbca1c442e3515f4a153450c6d22156add1d11418a8afa2f236a1a625465254dfc55d3ca75694329650ca75468e9ec6c51ec32f8e8409ac7b1cd5352cbfaad2987c4ca184928622143278d91152c3dd0e62d72d235d0f96929236baa890f2fcd790843d0a3c96b695668a474852b50f54c3485956869452c46bc86864586bc9d218da2319)) (br 87 (k 8 15 0x49ad4a58f650ca743cd785916485299584acd6a1a4c8b256fb29c49d0b48516a1b5e3652d2b14f1b97a1441916106632cc909c6862ac8b1af1b0e290a672b9382e52639bec8b2ac4292aa392c95a8e558855999d0f54a320b93a8ce87aa47f0feb5464f7111224a4714551923650d27464d71311b43626a797c3890d46d5246d098ca9c426322e50d4451b2362f0ed522628e91cb508e6f0ecfefb24aa6a86d7498a1a3232bed2b1ed0b0c638a168124e8ca1684ae485a330d418fb4452908e2f94f1b25b0d61840c9d192a50b21644553291528ca1652c3566ad) (br 84 (k 7 15 0x1264b972fb12655c4ca729a3c92ac302ccbea790efb4363a0b92fdf71d8d8b10a55a962939731b9587d3ed2b095c756a84a4e8c9731b48a3c458c64989329c8f22e368543c5c886956c321aa516596a42b99582e656852c89322c9516645a144a9ecea87c445f4a15451e21c910769f93f58d114b509c6ae52646c37aae88bed4f4ac94a1a8da9d8651d4311a48994438fa46c3448a3d66ad) (k 7 12 0x23a3a90e8d0ff4349c4ad1e50885a4e8f45891254973d91d4992b55c9445852cad13af9452951335e8693847c94ab85885aac8b3883a94a84922932168b42c6c4692e51c98a9e89a3b4349d0b558fb23c92a34a792d46e2646d0c95c9d262128d1c50b59ab4458b91c54543cad0b91c55b1335e864ac1c516d743c59ab64f11))))
(br 132
(br 87 (k 8 14 0x28cf649e2228e4a1463d8fe49c9451c469607b28e972544537130f6ab07b52cab89b0c4d9728c889d2d3f15b33888b8aa688a268c9ae8eab65efb172087a66851f8ce3dacc8b2ae4a2525c47f4666e55c9492c4d470b0ad27ca78c97b27c5692287856df4754995627d367d54c28cab26d3e87de44d98655a86261155466ea49259ea32a31575308551c4dae2f4173914a5264fcf661ab4187372e6aa6ba15f71b) (br 81 (k 7 13 0xcb2ac2b596c342c4fa1e9e8fa4695b1b0ad8d966858ad65c6454d2946d5a4893e18658c6e1f1323e47c1f64e8bab50f6588e88556c961621e56c7e360aba9c3c10fa987d257b0e23e96688a7d171271f515408925588143ab6261572f4951126a2151549d1d9b93558d539ea924d54989a3f1b21e93acdaeb5) (br 75 (k 6 11 0xb91c47d6593c872c48f2344a49b2e596ad02347f49d56ad216260f71b126ad0d72b66b117d8712a4872e499a3692854aa36749e270f47596b5) (br 72 (k 6 12 0x22cc349c2e50a5291e3ed534cc7dd6c2aec699cdc9312655c4c49a16855ac6c93855ad63687ab4998f656a7e87916559268d91b24e2725) (k 8 15 0x32c6723cab93d3432e4e859f75722693cbc56a8e93c447d95685a4f3f0851f53e46a8e0ba9b0b924c9b3fb2cc31265393d5a8e8ab1ec44d72931268997ec333c6c4f91a3aa3a2247d47596731118f894b2c55c6e270f1256b9278f9112b41fd5a930ad51d2727899334bc8f11349c6c9a95227aac1fd3e4691e23d1d49956737d856aae1626b1125e89a1727598fb49d1f0438ff270ff1b4994ead6585ca2256ac297acc55c4c54c6c2ad1210a54a2443539423fb2e1eb511d43c9f6590f4291a13347d3f24d3e6bc4449e3e17a9f474d77d9271b494b30fe92a4e4951b87b2d6a08592ad6168b)))))
(br 135 (br 84 (k 7 13 0x42c868712150da18712147f25d72cb197571292e5972f0b965a3a256b327ca325aab89c1c214869c62648a3a1c4855cc6c59ab449e568dc4444d0b428434f68da149522cab838b94ac9b2ad1b88897c4d1130d0b2cd5aaf) (br 81 (br 90 (br 133 (k 0 0 0x0) (k 7 15 0x1074f4525aeacabea1c9483a9c4d5af1f1438d87f0eca712949d2fbc9ac18c6b4b95e3fa2aaba99073325ea831bc7855a5283e3c9e41c8d91d3f1304f94ca789ccc89894c4e9645acc0893e98c551a446ace265254acb)) (k 5 11 0x16b2ad2226d59295075ae5a4be2b1320e45b0c9490750e5a50d2290c6d0b)) (k 8 13 0x94a2b2b257330b31fe0ea1a4b1322683c6c59a368b24a5ca224952b8d8ad1518d8ba854951589a6c2560e3daac92a370b20e205292e48d07f83a22ab223279592b25e46896d0c3fc9556ad2561c48d0e27f55c1e26234b79c47f28639a668e92b899ed110b92352ea58fead8d883a4e88acd1b4585cab48fc6e1622d0b2cc49ce6468712ce734b942285662248525d4f1312e5995645896aad1b19c8b44a92a5113468710d2909fc8d49d2e242975288d59ae596b5))) (k 7 13 0xe35122665c9d0b11ba882ae3665c4d319a88d96665c4d319390746e1729156599963eccba88cb46e161967f42e62908d788899c1c95cbccb46d11c490bcc9e45192d1634ae26989e47d96646ccb41e2652a62499a91f4744753d38c4cb320efb32ea226e55913a9a530732d1b85d244445052b27cfb4552851c1d2f2929ea571b8e92b9394d1467d942476a294c6d2f2b626a9)))))))
  · exact (br 131
(br 111 (k 6 11 0x5ea5a9f039a0440d3d3eb1b344d6aab1cec3a88146d636693354521a7a7747292548eaa515613f2940a3652ab49995aa589f5be5b13) (k 8 15 0x20c98ab4a0ad2bdaaed75ca532d0ad4cca35ccfc95a625293144ca5699af1510d2ad2969972132d3215af210242952655e55b4dae54c6c948995a498d85192fa9aca4139321caac2495a38a062a2c3512b455a64a914699ae4a8da499849216c64c95f58d51569af29968d332caac3465dbc448b74cd845b8b4869248cb12549949593eb92aa9aa57291424fb5c2344e1caae422ad6d155418ce5693f195c56127729484518ce4595f6313b55b5e36cd))
(br 89
(k 6 11 0x2b50f21a2b4aba688ab2c79486c20b79497255c252192b4c3a8cb45656879134255a29513456c211a56c264ac721222a938ea9db1d134259687aa487887c249b44d5343)
(br 138
(k 8 14 0x49946ab22695b1c8f0cd2a4a32566b902b59b84595f133ed8e44c56cac66c665216a51a633731ed64854918e51ca531b0adc4f84faac736685693ecd5191313ecd13e56c258e18b89d856b6992b5a9574f61ecb2aa90a52b08668fa751964a94e9f43c65ab6624c50926498aaf29a7826d5b31a4884d4cab31d499e8a6aad2931e321492653f53135bf8ad16475abca428c8b56b1e26df19a2945e9cc7d58c9b2bc53a6e65b3469b5e331b)
(br 82
(k 8 15 0xb534c81434c72e420c9f43d4e8f97e34daf1b16a8798e54a3c84a1e669525a9f64dd0c87ac681a26153034241fd16cd4188cc350909f4ae26c7242b921e8fc6da620df64dadc4fac2a187726e360ee47a7e4a13f092a4b9c68b22dd1bb18af34eaa46c57a128ca36cd2a457c0cd34194326d1f87a8c968b910a5ca4ec7908a9484b98d86d18e95aa61e34c9f43ca324a87b1e1253d1f10286a36639529f13148552b4a33472332b43d9a1d50943d6acb039d04d38fa4a13669c24590fa892a4ea23c9b29c5265aaa99b253ec5fd8eb0c4d3e42527149519a71f18eb0cc61edf08da6289c242149530946b9435a62266999649d4681c248563823d46339a645d4c65b1d1b18ea0a366d215be18f1b4cc495198d8cb63c259aad)
(br 68 (br 111 (k 5 9 0x11f4949886d2663e929d4a39651315e29d1b669f6206269f14950d3d8499a2ae630f) (br 101 (k 6 13 0x5c8e6949275446d98b341fc7366ccc66c851b1254845ca5253cc59b0f2aa2153e29ccd87c2447cafa664ca7c8343d9a46a8c46d9aa919a3aa3684a1eb5) (k 7 15 0x1248d2424a8b921a4c50d66926eab7046ca50d19ab95b9c44a4655ad0d146b95ba1413f4ad03ab91f87a42b76691369d844b5091264d9a651ae50d5bd342a56e8f094a1a4c572b716f4d669a69908f849a62150981903518338a6d3081cb997a3926a326487ad295add9a26266c3d2b5ac945585ac24b929acd35e3e2bd032d4cd9294d19b514861b1b))) (br 152 (br 47 (k 6 14 0xcb434d72dcff274fc4b52142596c719633ad663c3c5693247a1e8b16e53d0d5681b66684a42932ad0f29c9f65b4c26d6e47932af1964793287aa453ccba389b878b0a5263b2c99d3d5adf) (br 33 (k 7 14 0x31cb94369ab0adc4697a479091a50d4a50a3a933250a6a9f271bd9a5a92b31c42a7c8f96863a52cd214b587863b36424dcc784b2c3358e9497adf0a3668cd42ab426d6e4c94343d4653d43568c74dd0d44c9b6590f2b5be6d) (br 26 (k 6 13 0x925c8b28c9323cb3443d3f66e042e59a5ea7b6921aa948431e1ea68ea6bc2456a8653dbe548a337d6a4250f212814dd9686a426d) (k 8 15 0x21442b350f081cdcc7092b94356f4d0a34850fa1a6428d2111f0fa1d842d51a234a6ad2a4ad65a8684292c395e894a14a1164792e45b87249a8e9966c9418f276696a266cd2a4b513ec796863b3466ae61e21acd26e4227d5543e12cb092328ea87ac25058e26acd2a4b51f652df0a36690aad25a84a42878ab204c70ad40cd784cdd0d29e8696b2992856b1c1954f24d5b5343456aae9a12b94a1ab7264cb109a3a8c99a5aad43e861563290263d1c63c3c4cd96425131a49b96ab5be6d09339a1a63a524346397286d356e31ca947887c954649521b09334848f2a44193ea343e8618f0943c5cb4d960cb535850f31c43d9a3eca5be37cc7569292dd4324a5baaa87a8c4db2c2acc7a3a1edf10965a5a86ab4da27)))) (k 7 13 0x49c6fc4cd72436d0a95a6822acc723f1b37e322ae42cd1962d4cb8d93732c8358cd7398ad35ea62b58e51c831d4d755c2429d1f699368d93231c93b4d5a2b5be1375359a6392b4dd5e93a12b70ad8fa1b1b21e84d0c51cea3ec9b49d2d56b7cdb3f)))))))
  · exact (br 135
(br 149 (k 6 10 0x2d4a95cc9692a4555a2ad9a29e54ca6ae2a6478f645d86d6c10b354cab608ab56d0c5a98160ab6a795b66c9466936cb) (br 152 (br 148 (k 4 8 0x2a2b0d64b732c99b7c92a2a6f944a9) (br 92 (k 5 8 0xcd27cad2944cd49968a32b5338ba42166c1b3d0c42521d092dda91dc68eb25) (k 6 15 0x13329ea3a66a5c941e5092659a16a9b244cd424a56f90352d834314625a8e95ad340d4328d82578a5598699be2da94a326d96254e6668cb14ac12cd5761))) (br 107 (k 5 14 0x14314a3033d40d294b53550c7b52ca5a2d822d4c134cb759c9515) (k 7 15 0x5e96a4392266a3a5ca2446cb9698b52e4ada9a86a5146a1cfc29491334b946da6a198132d46c12cc94856a42c14b57234c8b2447b28caf2d55b064ce68f50c7b32d6a172b5518a557accc093550dbe2cca350e96c1848b2aacc6c6c56d12dab1ab92b729668cd34ca1a2ec12cc84aba66e163b25))))
(br 129
(br 149 (k 7 15 0x2932d2954d1729482e65a8aabab4a457b486c2122bda4361b5937a685ca7b3f5fd212434fabb040b928652a4d5d4d03f668730fc6fc5d0c9b9f97f4788b26d7eb71a64dd1d23b7f478c134ccda788b26ec15f8b94cd374b55f25) (br 107 (k 6 10 0x73224932d4d31a64896b7f1475ba361377f5a8992e4ad669fc8692527b4d29b1b50e6e54d4b4dd4363e2eaf0b0abcf6316adc954d47ad616a8acdeae54e86545574555b4f) (br 146 (k 7 13 0x1732d4346d0ab34b348d2625ca7637caf8484494a83668b92ccbd2cd54988af34eaa7502f94a7fbf8c1295be2626094b3757909293335469ead051ab6698bf572ce7fbf886a9b4346d3b4c5336f9335f95e5f4b95850da78cd5462f1d) (br 134 (k 6 10 0x53c336fe9f95e4c51b4b55b6fa9f470cd8da5290d5456e7e478a92d4afa18b72bca5a685e96b3116b3f6fa371d2628d89fd5e525a85ca534346e5aad) (k 7 15 0x152a4ab33f2bcbf1726faa73329ebfc845cc749dab22cea4ab73f11f5737e3b290cd4291e5a91a2f4305724fe52b0d0e3a2a6b0d0e8eaa816b3f9495647a9f43568478c59371d9f95aa3d0d6e18bbfae65f98ba18bd2b6c2ab2c28f24296d4c2b67ea9a96998ada1ab7296f86f91e5fa2ea7aad53a6cc45366209f95eb2d454b4cd2d46686a6cc55a15da1af699a36a7c652da3aab37)))))
(br 111
(br 142 (k 7 15 0x13d26c5ee7e31ace96c7cbdc1c84c945e6628fa3284a4aa48a4a333f48509bf8bc9a571caa7b7d27a9091f4f67e4fd21838a334cbacce628aca450d3d84a2a90d84bba6634e8e50e0e9ec6c52d9f989a69494f41d1f2a2ae95194a4252ecea6a334360c5ba3ed39f890d0cd34f6370d) (br 170 (k 6 13 0x13150d0794b3466c64a9253210cd5590254a333f27e9da6694a929ea331524a232a0a52cd454a99d894b36b31b26a9492198929a1a7a244ad8f83da2b1b23e330919a6c5252be424d6370d) (br 163 (k 7 15 0x22a92a942b6325e716cd287092969b1934252641891425a61ce8699e6419b2198a96999092bccd96a7a9f93153d3f8385ec254f8f8b4cc54f525094f62b5309897aab41c8f90949928b4cc5355262b610a1d664a8f89b4ccd39d95e50d3d12256c7e131b1362f8bd3982d64331489311cc8350d4a57931bb92d46d19b6a9f0d) (br 184 (k 6 10 0x5bb34b52548d434488c12f55e4651b4359a5850d898c14c53f5451584ab44359a4566289898ab612750cd4253144d0d56a0c2ad0d46d9a4c5364649184839ca481436269f) (br 86 (k 8 15 0x12527e4266283a2b2925a94a7e8ad8484a4a426328faac849225796a8f11f4959a5295e84c6c8fa5a8dc344353b8c8af30652334a52bd3b968a1c9451c7d198488394a911b4b520f3b27f098da2b7f24a4c5094b51594915b091947d564251e24acd294af426364b51b869294652d23e8cc249fa8650e7684c6d15bff148aa26545154b51322b092be524cd1e26d095589db349b2bd098d84d95e52cfd1f46d1386edc59e52244a38c8a3969292ae66252914ccb54ee363057b244a38491944e2ba913520e8fcfc8ad9c84a5a8adfe5219a4d94a84a6a6125a84dfc8d55933478c5a76cd424af8d8cd4b5512528fd3d1346e1b9b) (k 5 8 0x4951941c21c9b9fa973119a4d94a8ad3c46cab4d99669cec5ba3309))))))
(br 105
(br 141
(br 131 (k 4 6 0xad0aaa463e2655ecd27f1d) (br 87 (k 0 0 0x0) (k 7 15 0x28ed756cb3913250cb4f827c996b8d6c12256956e4b7f1256b8e69da3aa389e32c2fb26b4912adc96fe8f0894fc3418cbbd4d4b6b8a3d659a2b4912e4d79d94b28e56ced2956e131f1699dab65de3ea4a1b5f13b2b31f4359aada3b3f)))
(br 138 (k 5 9 0x20e6593e47d4c28cad5a4af2cec28129e9fa0eab11d8399729) (br 132 (k 6 12 0x5fc29a52ad29652f3e3f95e496662bd5a8f10e46902a307f8f84f2fa40e1e9e4cd3b47e52b7252cb16e479464ed474c53d608c1568ad65d84a3865a3cbfd9c4a582d75564a54e3357) (br 153 (k 6 12 0x2de5689a3252ccd9294b262cd83ae45c996810cd5754b54c8f13e9e3f93e41e7eab182465499f9312cd6755e4a2b52b5560f29) (br 159 (k 6 14 0x3356998cad1f4a45658357d4b2b54798a3aa4a530755d4d23a474a7ade0e2ce8cadeae4c94620f471532b4758321) (br 165 (k 5 9 0x12543489c1cb3a1aa9cc483d252906ba3c9992aae519314754f47d822831d5560f21) (k 7 15 0x474a3a56cd19ab0cec2ef4795a529a90d9dd5c6693e98abe5fd5f9d98524e3f931725a8f24685c8f25ac1ef2b28992cd073ae04c9c5c2e5294359a5a92aa920eaf8a9abf3147447b5c8744cb3996a6cecfe56d3b1734727823f93609465696f6111757f26a4a268fd341fd1f5c93b479414ee1b2519357c8fa3c1f3e23ca341d5e2c2bba9b2b5055b545295253d13e57c4d0d41eaf2d)))))))
(br 132 (k 8 14 0x13c371fd4d2a689abf572ae5b8e6cd2a4928b923d5a4895349513aba8ca1aae3d9431ec47a2d932cd82518499165eb0515534a556859b04a32b70e55ca32b6f6af0ad51ca18991d2b4a5b047f28c56aaa8eabcaa95a8eb364a28c736583369e5f996ccaa65c66f2515a55c4e9a15f8f27cbf073bb90e4dd5e8f62d4f17198ca4aba1ccc59d7f6095e51aaa599375b9372ad53a18a3147438f8a196ead27d47556633f09f2b59a48946244a6ab5822fd5e1cc24ebe5fafec128c1cd3e20d7ecd2be4a1269f244ad2a44895a49b0456b34a38f8cd454c12bdaf1b) (br 102 (br 141 (k 7 15 0x934cc631439f883a1a9fcfabe8f9cc4fd1f454e6458ad51a6ca1b0641a6613f2541d1f20ccb398732791f2b5478b10d295072655a3aabc579379f8ad51e3f771566590715f77534bea833f456aa28d5a15aa364d33a3cecad8a336e86b985fabf4351d614ed4192a6e24ca386c74a9a86bfa3ed7) (k 7 12 0x7f53ca9a5241e424b4ad51d2c948a390921a5abc50e629488305b9cd564dd0c932bca3a3a94a8e433f2625c9564dd2ba995352e82948aad4c5cdf4a79732b4744f94b3f916ab20f2990ccc9995e3049928c51c1ccb39898a9737328c4cfec227e99aa6bf946c11b70732e521fcbf4fd5715)) (k 7 13 0x8b0969cd728eccc2a6a6948a95cabca30559fd8241cad3056b5844a5196096f574591d9f847ad552244b551849c1ca5b0e9faae55d4b94921252bcd5d3fb0b055f15056946b92bd7124aa1a7a9bc7441aa68fb5d831b)))))))
  · exact (br 90
(br 107
(br 85 (k 6 11 0x4fc430fb84a1e9722458e567d9a71522a44d438791b43d1a0d2ccb121ca5295225a70721e8da1244e2a0ee43a25a6425157da8c46e1287a2a456568f) (br 105 (k 6 15 0x454a52bc9f0848fa44c6c813fd2a4c4891bc771cd1a4f94ab7044a54735b99c234898d81c63e89a249244d31408894a61aa308d8e6693fed229c733fd1223e92c6cff84a142dd2a5190f07) (k 8 13 0x24a4551f112528fa1a224a5207154788f33c6c22443b193fa194a22a21e0ca756c4c51557abe9fd1e06b709bc6d1e9796efb2128aa6e948a5a06b686909454b64851119b4920f291e5692d249e7e47d2f091494266e9ea5289a0f158d9151494a62a87c6e765256909aa271ba4ad294c548d8e62150227d1e46d1145653097d84ba630921244e934716e5de37791695268f6f594a491346e8f5b22292a622892f2916e8dc5606a3)))
(br 135
(br 101 (k 7 15 0x1093fd3d4949a952108b251d1334c898e6a31784a5091add4851131122761b181a90b751ff115848a2ac9b44cff6f8d350d2b90cc411649a48484e68f28c9b22d52227631c52184a945484b6d6ab9c561446924b52b94c543e8d25e8ab2dc892a4a32859a2a54b07) (k 7 15 0x11b434733fd6e5395f130e6a1a4a23e36839be24b35544a989aac5dd256695e9da12136732c242a4a8120ebbc6c5395e52c343baae26a314e252b716e51a3cdf4d889adca7458df55c0c66a1211655a9d1f4ac51a6c5f9888896f31c291146eee48549137092a54a16e52a9d1f26e7e23f114be2a1f45188d29d56cd2bc54a960ed3))
(br 149
(k 8 15 0x25297c541659afb047a52cd88a4a0e254c560eab115999339091f4ccc4c564ecb29288a4e4454956ca4ccc5b693150928890a92ca59b1b093a433129494c55967d956c724e53a2644d31294af24e0e24a88da429e3686a24a94c529428539264fb3527152a512a898ea5293eaf5b85298e94c54549122c8972d4cc668ff1b25a99c4c26e3f2765b4c8a889294afa4e8f888ada528aa3e3611f299284ba247927e8a8da4b8751b54a2a442225292a47a8b14e4d9cc5f8af2348f1f5369334d6e12cd342921585252c238a4b294c4b303)
(br 79 (k 7 12 0x1be5b8a518d158da6c49d1b425f69315e425f647a8c445252fa0eab0ff4ed0947d635592644493d355d4f484cb58d212939ff47212bd7dccc26d6e4294613649adc8daaea38a8934b60e46c94a6cfb28dbe424df4555f41f1a2dc792a46f96e9b21257a8cab15707bfc4c8987d47d318a8861f54a46c38c44be46c7145cdf44d4e37d36d3) (br 44 (k 5 10 0x107b49694858b41c354487de2d1327e98a2b5f2430794d84669034b662b0ad290d3525) (br 37 (k 6 11 0x20689a6c7341c5b9be279fe638e6fb09247aac495be63b2c3ea4ad3107436369991b52c8ab1d3349cb6a2aa9c262641c379feaec4da667) (br 30 (k 7 14 0x98c0d3309b5b90b1341cfb107388921251eab0df31e36938894a62acb13d0763e3ea0ed324e838a0c7d615b5494f537436364244fa1a6622a8486b52c7c2ae3e47c6b139169b1464995f0769835a629ba2d855750d22a84d4c49b1e2667) (br 23 (k 7 12 0x49d0723e3fd965fa6e868cd83c6c7f94d25d078dd0c47caf3998e558ab7fa5e1ff1f8d8a32be0ed32361f62a1574984915426a663c4c2ae062ac852dcc77d8df455960fa9b294b729c5b94e8d215a675) (br 16 (k 6 13 0x1152624c4cd296a20eb6990a24446539906434c7594924262d340d120cde4392263aa1a9e90da88cd9490d90aa45b91e428d344ccf09) (br 58 (k 6 11 0x4256f1314e37d370316e63bec93a1254d071cd3350e3623e0689aac252cd31e36294894a64e4a47d8ab2c5363e4967a22c9b47d9a4688d224fad3) (k 7 15 0x24f1f4f50d495371beff41c335093fe3e47d7e9b855b360e86c6c93a6e7f8ff49537435078dd0d3316128d2f1dd434454d46c44a2a9894ba91fe52dc63e4a64a2ac95294a324caf83b4c699a9668d3939a98a84dadc558d645a8c8554e1222acd4f48d22a84d4d5d4371b13)))))))))))
(br 84
(br 79
(k 8 15 0x224af212879be4798ea50d332cbe2bcdf2190922cd33fcaf448bf1cc6504a1b946d343caf1a639b1c69b7d4a839f4439090ee39a14698b34d08988a9a23cc7428f54a084209c432c44659f669a14fb2d0cb28c751f5216988f94690a9428d4ac78d8cb46d0787c3432c59528aa3088f19c553483fb2cdf2dcea112cb22c1fd964924c9b1feab19655cac519bed3086ea16e51835659a655994379141bd966f96e7522617cdf2596e379f69a11f3119695a3f152270725c1d50632d1e4da962220e2f92e7522232e0e3fc6a2f9f532cd)
(br 135
(br 136 (k 6 12 0x66a2b494a5554f44a99614acb4ad9a51c34e6694b350946929425159e97d18f694265b310c3426aae0b0ac89314567a425312373abe869c54329b4a525d311a78566c7c32d4b4ad9b07) (br 76 (k 6 10 0x11b22caf07d256264d87d5550d6688b41d5e6f11a47caaa9290a8347668e440ce64550725d9a57adc1f48d988a1acd3145626668cb3361aff) (br 56 (k 6 13 0x10711b504874263e9591b23cab83b358d0bec7d076690ac69b42953f454fa0b347d4b89369494a51595cf4196265ad1b0cd4254b13ce88de752195a0f2d2f29e88d99683e25b1a8a530d) (br 66 (br 216 (k 3 7 0xdf41c8d5450d48509) (br 196 (k 5 9 0x8f9788fa186d6fa373d23e27acb17c8398931899f45293d98a34a89434be6290a530d) (br 132 (k 3 4 0x1435ac96cc513) (k 6 15 0x1575f4bee049ec54fa4f4da31d1a31e5b314343fcc714ac0c6e7a43531637534148450581556d290ee418ec34b66230ea2909074395f7911e4365e658876f8af83a3729)))) (k 5 7 0x32e3e32cab8388389b341975152c34348b2308ea36a1b3d)))))
(br 149
(br 102 (k 8 15 0x7511e654fc7d0fa1fc8b658b224e90b2cce4860e32c671651e3511e4669a2104ba0c731fc3f8c239a4d6e4d89b658552251e49047d352f50d6e23d158d8a522447e9290c5596525693fe0e7119640ca531d1e4552d32cb70358a94a8f0e88aaca94db50d9088da1a710a78fa5ecb69847a6265c545b692a6a1b214b60f110ce34c9741d211298392f9d0da1d0d50d889114cd1fb5875484d319cb70fa830568e1f4b723c5e66290964724fd3349d037f92699) (k 8 14 0x44c7f9f61371f69c8450d07445a72d22255a1a14a7fb2d5726696c458e57a7b2717b43586499566589b21aaf1333ea1b1327b2769c6c20d32888af44dbd42863db54a236c74473a4471a23690a144926511ae85b95e2dcfb1944549a6957197494467a16eaba0f315265b1514a3ed8651d1531c8f4dd0da68beacb6956d294352d4f4a7c56223fc94a7b11a196d4448d4354d22688cf51597851e833d4b575515211132928a2c9f647c563703))
(br 163
(br 51
(k 7 13 0x1a65fa2ca340c8987d43516b32264691334d9aab14a2892a37ca369a269b26e5fa0e8992128c493985917f1f41d1231e1b1b127698d33fd37a18d32ce2641e5a3fca6a4283b36360cd7fb4d1b44c958a90a99883b3452a369b3fdbe46d3353d133fd8ecb)
(br 44
(k 6 13 0xfd06b7222d337cc702186a4b8da754c852a2c4c6dac086db492db2aba90a0e22449374cd0747d1319644a9688a431ba6b3432c8322441d359a19b0737c8f7f94a8d)
(br 37
(k 6 11 0xa7699f659adc46b7c4ab2c85113086767d8e22273b3ed0a40ccd2ad434ecfb47850e76559370334d135187d23cfb5ec8918e66c363634d9683)
(br 30 (k 6 9 0xa30e25b90a2cd068913613655a2506471564d899535112dd0741d3c998d331d06cb1112645b996756691b0d) (br 23 (k 6 14 0x132248a66faac4ca6c8da2acb08f57caf5ba264c9fe83a3619a4294a84adc7fb1df60becd2555625536236d331d9683) (br 16 (k 6 13 0xcb11e65c6c3690a17cfa59c4c6693652bec1f4a51b59b0714a66c3426c5f1f6831367d2259a9e8993692a428cd3fd092151a31e1a75) (br 9 (k 6 14 0x32cca228239c54d19711369321fc8329438a2c970e2893ab344c8e295196850ea52cf4424e64c4972259a52a343352f26df63353b83cb429499196756698e206af4291b0d) (br 2 (k 7 14 0x7d88e47a3ecd1f53d434950791f48d66aaa1a54a4a8712dceb1116e4f50d388d48894a2284d912cd4f50d3a92a49071444a5668cd968fa092cd0746d3aa1a444a546dd42a8fa0e2379d4491b4551459a1b52a99) (br 58 (br 134 (k 3 3 0x40d21196cd) (k 6 15 0x539364b91229c9b37ccb1c489b6841b2cd32acfbaa8cacd1965b8a24ca540e86a8501d52cf41c51610d320d50717d2a449f40d596298354456e3347d4c90a8d)) (k 6 14 0x2544850a889327d20f9d0fb4d57432cca12471368fa4cb348893242a345299b0d0e24291e4c857c0c4aa2cfb5b8d3658d383e343288f32e9a0fb3285a2291e23b346d4f47d3891b32d0b711a755))))))))))
(br 170
(br 51 (k 6 9 0x4263e8690683b4c47d07699974314d93a866fa5e8fa0f330e626c738fa6e2a290b361a3356337e0f1b) (br 44 (k 5 8 0x30c8898ea5454df1154c529c484b96e75674394ca9acd) (br 37 (k 6 10 0x34c63b2c69b7d1116e248e2428cd86c6c6590d3890a88bec43636a1a7697a669ba6222309335f683) (br 30 (k 5 9 0x71214389322490a6f2123e95eb74444d99642a9438a66536429491b6998e46d4d445174c61283) (br 23 (k 5 9 0x6591a4c90a6f44465a948d9f665966b711b6691b41da63ed174c61283) (br 16 (k 6 9 0x4451b45c5291a4d59afb24e4251537df73d19a99cdc1f54a4291a32c9937cab66c7c20d294d59a6fc1ca8a2294a424a59b0d) (k 7 15 0x1964cb347d2348507f25c86a2d9a398fa6f871534851ce1257adc3891f4569a24a7a3690a335194861aa519aa6a7a8691a42cd46586d5290a8691b111274cd1b41da634e2a26e909942d1b47521a839c54d2659a334855353144612831be528559b4652643796e4c9d59a1d4a59e91119a834688dd148d48490b361a13)))))))
(br 102 (br 168 (k 4 5 0xfb0cb8943498d348691a99) (br 148 (k 4 6 0x131434451d48aa0f110ea3ea1a99) (br 134 (k 0 0 0x0) (br 173 (k 3 7 0x8dbed434dd134c507) (br 178 (k 4 8 0x4b50325d3f88bed4322b13) (br 188 (k 2 3 0x1074c499) (k 6 15 0x64497a26839fdab0a332d1b50d3f7d93f9b91b3fe0e28e2644e623fd133324c839337de0c83a268d90746d133fe676f))))))) (k 7 15 0x11b56d1124c9714a39adc9b2ac65a363ed134a622d891bce8becc551c4931466ea46d13a686d0f4751f4e3090a52cc9b2acfa36846cfaaea1442cf52d44495536131507f5b91ecb8b721926af2b69d93665a0ed322265a364c53f4a92ec7)))))))
(br 102
(br 163
(br 125
(br 107 (k 6 12 0x991329b1368f24c224fe3589e8d936b724e47aac8d88da4e86a3f1ebd90318c8fbfabea790952d1b9791157e7ea3) (br 149 (k 3 5 0x3fab48f0feb7236c7) (br 58 (k 6 10 0x8b116631ac9b2868da0e248e246d0347aac40c7355b7c20eca35a9e868e646d56c7039a65164690d2951e5691b23d56cb) (k 8 15 0x25b0d3f8be1bd1eb726628e3696b2c36aac26cc732cf21a5311f49b4c8b711ca8d3c9aaa6cb436322369741d7218e5bd3c5b91c52dee12ad07f17c8f5ba7e6388f31d561311e23c9b11e1211d6532ed2249724c84b94644adc9b0c78da5acb0daab418846598e5590951a7e46c63946b7236cb0beab418bc498a340d6e1967f5593125d3f63863d3c5b91d0d12652b2d5a3d08b25d5a4788322d6e4d9be2ad0d1cd8e6592c96a2a9a9795a4992266213641a6569226a222665ab4569c4994463259))))
(br 129
(k 7 14 0x1194ad2f49d210af37ce6c8a971b0f290851b4951486928497224ea8a866da78852644ca1ea7944df399432a294a326d86cc49886d536573f11b899494a6560c46f932735ed4f8c8a89cd1953e63152269ba564ad3b50d2f37e9e4b52bc8af61888da159d2b51186a9445824d6e9b12d2b1ae86a6886a6d7b52d2b979134363643dbe89)
(br 101
(br 131 (k 7 15 0x226b1c6cd337d2d0cf214cc1bcce1dd5f87a8c5090f519fca9a7646d16831164c8ea4d59757d8f5ee1e95a9c25a794a4b94651a53844cfe3b9fed3545194c92b50aac46e6a1fc63a89338ca7c4c91a959164195a5293eb7) (br 82 (k 5 10 0x2423fed28911628cc71b49234c7134d24ab8a6c6ea2698a8c6e8ab4a6649642106ad1c62b19) (br 138 (k 6 9 0x11f4dd134ac96a664ce6e98a57492267f8a5e953b2fa6d8f92195da4133631162690a6e95ca4418ea5553147d5a4852b46d3208b50c4e9b19) (k 7 15 0x3e36a5b1f44c9292b5151b37e32a49459092144d348ca9249d135b049aa669c9e961445c902869570f10d879b6862a6a8a432799a769b893a4269d2c90d0e5e2665f1b4899592143d2b4ee3e0da448be97a3f2716727cc73c8aa31cce69c3e2731))))
(br 105 (br 149 (k 5 9 0x55c8da4e6d4cc7f222516327124e96a5e4cd078dde4c5afa4ce36b0a8b4d24a8da0f21) (br 131 (k 6 11 0xff2044550fa98af25e6659c812350f89aaca1a5b5b1be3fe66b1ab689a2c3fd32449734b15b12957a7e6fdb5770734b95effbd9295c5612e46652e535331952722292666536d44d213fd131b) (br 137 (k 6 11 0x890738d8974c51555937a30a7449368a94b8f097295158dab6536764d89755a7ca190f4ce369796f6725e92a9a8b) (k 7 15 0x1ae35ce64fa86adc6d334bc25c93295156bbfc276a1d957b1cd4f15a9f4b89f1b52d1467e21e9fc6c35b7d2f5351223749236a78a89b28aa752c7c938d729d1f9f894d6d1246d334bc8dc7e9a46cff52c9454e3ea1a7650e5e9993b47e1f31)))) (br 137 (br 85 (k 6 15 0xe32515aa8a96a2a664ca374d21f8515a4ca1f6924ea5a8a8da1f5b126248ce3897c27e4e84cc4a7a3697c54aba66a589f8da1f07) (k 7 12 0x31e4e99a2b4b56c6ae4e99cac3393e56c6ca692544507a5ab64267641c73224358ee9f43636a308916e46a8d0d8d91bad8779d83ea1b1b95a0c5788131d2746d0d51a2c4553212e45c9ca2aaf1b4248ac3d6e1dc8b22aa6916af2b5466154324d4e9b)) (k 7 13 0x484ad23d574952f41c93d0c398a54553f4d8338fa9b419371371f41ec62954d0e6a6a0eaba18732bc39a1aab49c6c20d0711252a0e87d0e373b1259386f9cc9f8dccc4b9355260e9f828c1c4bd353f454a54dce620c41ca557a7e97b5cadbd847a7eaf8ce87c1c1ac7d54c776b91f1f4951242460d3b83a4a8fadd1923f271128a98d3e1845151f555358ca43074fe1aa3))))))
(br 138
(br 140
(br 76 (k 5 8 0xf27d151486aa75149b4aa229d8d3ca62ad1a634dfe5ba7c3c9272b) (br 56 (k 6 10 0x12b4fd33484c4ad290d154107d569414cc39aa91b6b8b723ccb46e57490a5114651f5066ba56569a4bd) (br 86 (k 7 15 0xea8b21c4788f2b9033fa3e4dd294ad35d899c4f9460ae558c66d1d479459363fd0e0726d14a590b2751944a22c751e48726ca39b07f4f9461fea50b47f9d479458833eca34b91e43dbc26c9b91d910c54fb593e9a9fe5b9f44a5423485b28c7f3e93732c831a4a7283914a4da93) (k 6 10 0xea228b23c9436d1942896e7d08f37cfa3a87223d4a9a884658d344d3e4dd136b83cadd1b32e5635))))
(br 132 (k 7 13 0x24e65ab41464dafe7d292a14c55b13196a6a228d8b6cd4b6d4499a6a4bd353156985262ad3abeca4a6296a9b1f0abade669fa764fd3b938df46d4d4cd274fc678f8cb37e635514d4463e46ccea3f4d89a7ca6a5e4dd29555498d9a68f91b4be26d7) (br 148 (k 7 12 0x24e9da6e99cc434d5a879116bc0cff46c1aca30a296b4d3599a7634d632de37071262a265b086a3eb8a2247dd8961ce8939a78f143353fcb756887add7d3fc934cc4c2053624da619c931f56e5b43eab66b2b) (br 164 (br 76 (k 6 10 0x43cd30ea4ae6e6390347a367dadc4f9311a76d0d65658d5a5ed5f87c4446d063393e56afe87bfc93) (br 52 (k 6 13 0xc303507b113e94a3a8751fd5a2b4bd294720e7631e4af4b48e37ccb2b449388ab350d738ac256d44aa90f8f9ae46d334ee2614f0746cad32e56d3) (k 8 15 0x1424b91ead1a69f1032b35c0b57f47d5a44535204b7959ae3f15a3a906959aea70cb9a8ff5babe27c8741da70f111878b67308124d114d8a326c4b99c40ebea6cb4935b8cb1271f2571312d4b9470715640cc5a61c43d114a11e4b7a66389d43891b3aab41d479568d66a4914a3985e95a71308439c4aa0b4528f4bd1150226cea1145550856a1e5390e459265090c568aa3a8ca5f11e2b54245926353c8a41e5965b83d1e62221c9323c81095911424b91e795691b535110e6796b83ccd4b726c4db4e1e390d344cfb1c60e479464dcff6585bd5c6d13ea34ce361ff0f6f8d3236b74d69a89))) (br 180 (k 7 15 0xc723c2ada647e4f111036390347adc5598e39a4c7da26ff0ad96a8ac28ab03a0f4fb110811e8a2ad093558d66215b3135c879af1f3ee820daad0d6a2790833a9b515a1ab6ab68e73115a1ad04f2492566b9f68fb6aceb0a28aaba96a7c45351bc73206620d6a224e69c44a8bfd32590c8cae6a6ba3e7da5aa7a8a6156d556a24cd034ecfb4ae4247cd7674fba09a440cd741cfb4ad1e049b0cc541409fe89) (k 7 10 0x33a79664585aeb893ec2871586ab5148413f370ce8f24aea1acc487aaa7da5627d0f30a41bec43ec313a08478e6b724e6207fe17129f16e49ab45b8727f92755a89616d59d26290a9aa2db585889851895ba4f310b724d5a3fd3eaad44b6c475299))))))
(br 143
(br 107
(k 7 15 0x16b50d2f41ca5aa6959252562f94b1115707276b7909434964e2acb74ad3b8793122612d32f644a4212f112950d204318ee18c4f2da2546264a3538225465398d6e13283a8d3e29c9f27e83a8ce6132891cc9f4d89727e5f09f4b8bf5b27707535571b14628cb65351135a7612ea32954d8d91b3984d4e68693e974c5560b655c9d2713)
(br 135
(k 7 12 0x29cadadc4b5634268656ca731e36a34ac49572b0a522dd274d66228eb65248d22509528a383b2c26ca1e747a41d312953fa289a98d273491132cfec324a205354fd122893f2f9114966222440aa7694254a83b4c699461034349d2e988d3838a7a77074c4436fe98a5e6aab)
(br 149
(k 6 12 0x54c2ad16294a6c45a69991963a7f211452269a83a7e516ee7fc6c484e20f28c92628cc4bca948965911ad8ab34d732710d1e95a41d4553cada48a553e422be31e4ecb41e632d)
(br 79 (br 170 (k 4 9 0x2dd4aa6a6283b2c9b2ac92a9a9fa622f92ed3) (br 205 (k 4 10 0x63b2c9b0921b8b684a363faf690a66d3) (k 7 15 0x28c8b26ca70753b8fa2f94e4db4cab0a349ca6c85c546d33449312f8a31268b2154acb2c7071332fa364b53344d1b5282fb4d2e83ab446d46998e645852b2d264d9564847f28d336991b4ce264fd274cd5a32cb746d11494ad848ab50edc49d7b69a8a9f8cb2ad0790907999275153389855a5ca54fd4d41e37a9))) (br 177 (k 5 10 0x9923c8725cab26c6992e5edbe93a3621296cc469a1aa521a9741d46b993b425333ee7ead) (br 51 (k 5 8 0x212d31a6ad028d5aa52259743196639074fcbbc355b1b21b13) (br 170 (br 44 (k 5 8 0x13322c611cc18516638fe53132a69b4871be94a36ad) (k 7 15 0x46cfb34c9b25cab09925cab699367d91b41d8665e6c26da6559967d9877f1561a4da46c813fcb784edc28ad33ee4e34d3f22e66232a7a95314fc9f97c978493f32d0d8dab446d8625cab69852a629f8be4bc251b568bc558892987125cab23cdf848891a449369270a73321b1b0a54591e4bc255a3d10a46916479365592e124da438fb1a67d91c52a6283b2d654355a4b)) (k 5 9 0x83a632d0fb5ee7f270a5658be18a7ebd92f0927e29507869971b))))))))
(br 153
(br 135
(k 7 11 0x46c52c45291a6a7aee9394f32e1294c94b489aa8cc34b90952c4c34cb76948be2527659272ddbe4a64a514be9028892eb911153c8136aae87310a159d5508eb3aaad32dc2ae2661a568dac743a48aacd4b79485bd95294ee6307)
(br 149 (k 7 15 0x10753498a524d4d31de6c988da8391b449f455d0629932478d344d6e4fcff23e366585bc6c8f32c991e90346d3f1fcff23d5a32c8f4fa4c7d9fe6584d206362dcab81d0c6595f699498dc5c9895351591496d220f11484afcc4a5224bdbc9174dd4f4fe932d) (br 79 (k 6 13 0x4dc8f0a316c73b890624e369d91616ec71320e8daac26a8993a0e11689a36a541e32225075b88941cfecb1314951b6588d95771157638994ed3) (br 86 (br 177 (k 5 9 0x23d353ed2f3fc2228b699bf072ca37e631345ca6a0e65a2f1b) (k 8 15 0x29d3b30d1b40cfb2ac6fa5ecb1a69386d2960653c7d91d6520ecbb88cb8d892a266d465072949719731e2a0c309295e4b9526ca49d0329cfb239195946229507658314c44720e52b2f8a4b24e1b6067d85f11c7fc1c97bd93f5ecff189033eeca17c52b7c3ed4a83cbd97b716553e2641c5923d31929318c93125e4e32e2e8d8a7a5c8d9f73f12969a3707212a0a94b2996a7cc489a962da3665c5f1ba91073ec8e4a519bd93f54e9e54529b28fb1f6472267dd3c94a2f65b8e6c69a6a8ba0e7f9f63fc8c8c51732e3755)) (br 184 (k 5 9 0x3ec5cc64a6a5e7f8ff89a0e2bc618d9274dd1941cfb28b1baaa0ca6a4a59) (br 65 (br 129 (k 0 0 0x0) (k 7 15 0x13113f88a3293bed2f1a7073fc7fc4c578c31b26e988d3839fe29b2149df6156af20e618dd5489a0e8d90747a5e9f9fe3fc93bed1baaedc98a0e41cab7f897c851149df6898319a6af8dea4838b731df631d461b507559a62bc618d8ab89e6c49df67f92183a268d943465073fcfb15e30c6eab8d)) (k 4 8 0x8dc1c8b4dd3132c4098e55996fb14d4860ed3)))))))
(br 173
(k 8 14 0x11b40c9ad74de8a32d0d332d139391341ccb226365747fdd4ad4461e2260641c86a5c5110a8996e64baaba9690f5152d16e7fafb750db11cc8c40ceb7b4e1e44e4e24f315ec8981883a9e44ae31330ccb40e5b6910d368a28db1b1a70f83889c9c89c3c86c0e6261206879274ed0398854d3f31226269bc245be36698995364e84a0632c311f73f0bf3126e2c8cb8ca6286a94bda1a6990d8da5c58e363ed635c65b0756894a4b1b19644c9c92c244bd254de3683aa8519072a9564dc6d3b0b731d4655937130ab93a7684a7e8d9137fb4d3e49cab34d3f424fb13f3fe8652529968a3156b5d5ede13ea38bc6c46d12a6a6252c0daf51)
(br 178
(k 7 14 0x4c52508555662a6a4ab4b32891966992544d074b5695b8d7556d640d13be8ad5547235d550daad49a64496065564349262898d75564b0921e92a5650d55496d29b8c7aa7275142226fab556449af0343c81a1f3b28b2b9894313b6bc0c81cdc30b32b4a8a87a432b9f92d4860f29)
(br 183
(k 7 13 0x49d1b2328da94869f73f4c48da5d0711952863946a2ab66232c732269a83d8c45d3f2b4df425f669a964fe375513f8d8a30d6a58194b0b71b698a37d881a5e7fa274b29a9f92efb4988f41d56d713b9393b4fdfe558449332d51527898698aaa54fe3624f1346d2e9f056a1eb1c4cc32271b4ba6e2b50f514a5a1e5257d9d95703197279886bc0d1b9f889abe7fac696a7e5bc6c242d758cad8dd0e0f29)
(br 188
(k 7 15 0x46d0f213132064acd72da8989da519435371355d64ea2a561cd0d226063327d4261f312765254396943908b72f64499797277831fea78dc1c83b12224591e6c22dcff24d3240c52e4e96a073125cfb434a6c6d075693743496a124cc4cff41ca692e83c6d3e10ab0933431375156f4d206ad1f689cbc63d9f27d2f2b69b1b41dae464fb5a490c1eab51)
(br 193
(k 7 13 0x46d074b48da4e929034b662435319f9196256918f091654a0c54f4b91b83ab444c84c6d4a49e9a9f927989134ba0e9f0fb90a768493f41d2f8dd549390769a128994d4fd0720f4345e362d72546c8981b5c6ba564652b4ba6e43d1b40d3720687cae7e1ae3991295c0c55a97273370f9889fc6d3b4ae0f29)
(br 198
(k 8 15 0x207852066745c41909464995693f4d6e22266745dae46d134f9ac658cb939a66fa8a9f91345cfb3fd7d8493f534a5226067f2c60da4bc65315a44ba62995689b52cab3ed136b8a2c4d1b4fa4c4950d465078da264fd694c4a522606a712e23690e6e0e448ff2dc6f28907a1907d89310cf3f25c90c1c6fa0e41dfe3796e510ff4ad13369124ba0f436c4fe11228e6c25d071fe51cd9fdb12b844cd69715ccda87311534ed438da1f07cb91b40cff1214b91298a0f4306fc94852b66a7f96e5120fb15392b0ad95a373f2ae30ccb93a7e35e0695cc52729)
(br 203
(k 7 11 0x41d1b24c41e86425f69da375524e4650d5292753d0d4b90d988df4b60ead24e3fe12898bd9134d41e362251b81b5c2945f41d9645a764d95649cab3fda69f2266ba561bf134ed2b2f644c6d2e9b884a8b1330d3b2770f0a286913034ae622a25eccba2a76a194f1b2772d25e9dc3e0f29)
(br 208 (k 6 12 0x8f20689b5d7113665a7d5522686a0e41d1332d0d5689b2ad0732d3e434ff6b927aa9fc969136baaa2b42b5f669d54d73f95c8d90344daeaa91b4f88dc249956a4c69a2646d0d5691b44dae46eaaa7) (br 213 (br 148 (k 6 11 0x2dac8c4d2506fc4cd6a1a569727690a5a54d2b50d3b8dc1c4de0695a373f20689a56426fa4fd279a89741e233112b4ec7f8392e9f9034ed2b9895c4ad1b9f92e30cd34fd034ae6293) (br 132 (k 5 11 0x155137a6aeeb4a6a9fa624bab446e9a44a624bb5c9892e9f) (br 180 (k 4 7 0x89cb5254653f1ae4fc8555) (br 68 (k 4 5 0xc4d5481a3696b5c899329f) (k 6 15 0xff24c6b95a6d24a24e8db5d7158c9fa68a7bb8a540e7e49d0337e6227d1b37d2e46e0f1918e46cda839e498a0f89))))) (br 83 (k 6 11 0x25d0720e27f0f4251b9a9ff9b0899f9214ba6283d0c839132d12e98a4c41e3669a2644ca6c6c52a630356844c0cab4bcff44ca6c6dae4853b4249b9be83c6eab51) (k 7 15 0x8dcfc9720695cc4262b4b12a493f4c49784d0c9927f914a55a4c6aa29b1334d1b4f8ab24e9fbecd314b036bd44868cb20eaa32d0d5693e6b963097a1b22ad2268da7c81a26d749896a2efb32cd344d0311334d1b56a4cae19649ab489a768da7c752768db5cd624e87a069da57312773f25c95c1e53bf)))))))))))))))
(br 111
(br 86
(br 132 (br 54 (k 7 12 0x51c9ba4e7da4a2cd5b4563e17e8e94a7f7b252979fe9391f56d37255f68992551e074f1298fa86538a78188b40d6626c957d91c19526409fe34c7126d4a24d6621ca5b79492865ea5a93c7eb649cfb4662acb) (br 60 (k 5 10 0x23c4288f27cfab314e59a6c5989c428fa4d90c8708d69a268da7e5f11343e9e97) (k 8 15 0x10e40d4a24d1b2acbe59a2c24b4c1f4c223ea3a046531c8f52857524862048f19566a3026cc2cb2067d91e2a2193e09232a7c6991d4a7f1664389b17c6906487a7a5c5091621cea146659a6a54fc6922669a7e5f14a2fa5cc23104697c408ce2f91a3ea94b34585f08ea510cfe4b8f411c5192e47dd4d2194ff17c8f3e9754394a1a4871a6899f6a510c65a9f31063659a65b97d3f25cae19669a9447a5ebe85))) (br 150 (k 5 9 0xfb0da3c9293ec4c2052946cda17940cc48f46c7d3ca6c46d0a368a7a626da48b2a5) (br 168 (k 5 9 0x791a64588645d464ba9a40cfb44d1b3ca6c11e8da1525526d2bc8b2a5) (br 60 (k 5 11 0x11969a067da369b23713055d4fb49333158549cdadeff0cb44e629aa9ab091346e927d) (br 66 (k 5 7 0x46c3e9fed30d33486927e49438a33eca5790d334818c4cfa32d0f19) (k 7 15 0x119165312641fed319d1b144d21a532196a7cc4b3692d21a401a4e042369b8cac22c889a6e5244d31a49315a5955244160434cfe639a47d7f9844c8d21647d102693083ec64994a4323d23234ac293a82438c43686d11b8985ab688124e63494d93212b494a44d9b4d249d0e490cb1fed346e9212569a08b2a5))))))
(br 135 (k 7 14 0xa1a949b14384a2a54c811954ad34cc4f6129692ead94b1b1292250a3c969264abd25298a81b54a4a9c44b9668584c4c2149544d11848a58a822cd3b4b02851e442a2309484fa2645291284a165a32d031fea2a52851fe995ecc4a4912428f2938ff14b5352c63c4c3691a5ec6e1240d1b90c948a92da894b07) (br 79 (br 94 (k 5 11 0xe68ac4caf51c2ad3310ab334c7da0e498a9153087d3c8b334e42ff15f2bd0abaa4b09) (k 7 15 0x8507a0e70921caf42cf40e6858490e3ec6b579372d20e968d2848518e645beccb34c8aae31310d3f09334ccb329fe47a247fa26b32267fc1d0a7d1118490a11524853492248527aa3c265a0e8a3c2485268214657da270952489164faa5)) (k 7 13 0x988aa89264c088584cf42161290d3436a42a511234e128d1f44d852c1ca992945a6da634d3149ca5999663fca5659372ce0646438a4b090db2118434dfe57a144f46d84912a5212909094da3442529309f4ea136d34ccb332d0315e42489528fa1f51a7525d1c5297a59))))
(br 99
(br 138
(br 86 (br 66 (k 5 8 0x12d19d1b262d3b49a4989319492444e9aba8a53fd9619d3f1a5519787d8d88da945319) (k 7 15 0x14f17d671fc9f284b7a5afb29a97a371f4c48d889a3f7b1164a87f43b2cbbd3d918491b2f628d96a7b2309b489718c871fcd22c8559f4874c92f46e5210f4d32c89a6665a572f0fb1b8c9b45192e4789f28ca123cfa28d030d695b4c14319458facb52869164458fe4192b192f7094a5861c5fe61)) (k 7 11 0x492922ca128ca941c6922ca128c9112644c9d48343d2a6d212b688316e4ca232b36d344c469a48b24ca5284cb4948aac25295b91eb08cb2dc2c8d2715854a4c89f43caa7d09536931444879b5322665a27a7dda432d3331133213e865a367d4b6522374711ba39f43ea5e6583132e372b09b8ce7d8daae65a7e3285))
(br 144 (k 7 13 0x5354758471529f50d23294a342672b20c9f8c8348faff30caf4c8b32949743c338eb1f5c8b325e5285129869244284ca528ca151a4a65a5507528c8343d1a28ea54fc553ea5a24c2415f4747e1a96833cac65c3d1a3288d3a8b3164fa79) (br 132 (br 86 (br 75 (k 4 6 0x2de4c47996a2f4f1f69f) (k 7 15 0x2ccfb07f9868b21c12516a5284954fc1fe268cc5cda0fa96a2eb34fc519426d3cc9c349464a9916191332c0facb458de3591a3fb4cc324e3891aa323d4a4c4a549d3f2f9844387928c6d59a6253d4b03)) (k 6 11 0x970a6a7c9a45e1e27c38c3c690f65aa508787aa51e65a650872561e0de2fadd066d02a8622cc8f1ecf54a2dc79369d41964796e9f1d46d43c369c54a7d16e3391e519311466d4192523d1146e1e8d)) (br 60 (k 7 11 0x30cb951c4685f618d214646a5d72ad1545c99421d5a2a8d26d2bc598da536627d10d4448795b2d598a215a87ae4c33fd2e25cb38c8568ea4f8cb95c9c88c3d0311f4964e87abe46cb6622cd3f25ea285) (br 48 (k 4 7 0x9599699a071905329262948beb9) (br 168 (k 5 12 0x265290ad46d4d4a50d29b2d3488d1b44f926a3cb53246e32851325694a2b6929492446a5a55) (k 8 15 0x9ea67194a56125e223192e5295d4552be4e9f83694a4bc657158511265298d8a54c607992dab0ab64ca9e8f91b32e5221e93b2e628890314aa692f1b446336914db4a1e8dac22e62253487cc5114ce042b54715aa3c448d4c92b43c8310ead2648d1a6924c41a6ad19c43c3d4a53d654352e19d0f59947cc8ab8becb535251a662b914d2cd3f4c5995bd652629fcf5731121e4f8afa392643d4788a650a1696650a5a55a248aab34fe532d)))))))
(br 105
(br 132
(br 146 (k 7 14 0x22451acd312374d429b443d475350b3d032e1eff51e7a32a3646e9a5ca944a9572d0da3c90f42a3635d4d5b9468d0974c451acc21428b365af48d94d98889a067fa534f2527fa7d2e2143113f1b08538bfd4a1a49b40c4f6d287a66ff11a45aad66ad) (br 140 (k 7 15 0x9f35d0b1b09f9d91613f1525ca58dadcaa93e5eb2c8a91793a064b852a2a2f9ae812e45292f1b3fd0a2954d14679129152cc621ff150ff34a94b325c7a2367fa9428e36409ff1525cc22068faac81d1497bfc65c6cdaad) (br 137 (k 7 13 0x14355d2f444cb17a52d3b5b8d78899656ae44bc8aab51132e8a32c5991311c58ad55d11bea04359164694788996731ae4f88127c8b2e55a1ccb965dbc5b9964c6ae2b623290a1d3c9f569962b622ab22238b6247c51d1c9f2b69a222891ccad17a9f4b9470fa9f2f428cfaad8a89f40d4b1b) (br 107 (k 5 7 0x2b485534a6add1113db4ab6a6a2b1b14f27d5a2351743d4652d6f31) (br 143 (k 6 15 0x7d23450d1b5b9474703d9e8853e92a9697a9f1334bcbe138a7cc4da15332d6f409727fcbd4a2e69a4554d14a9f8d845d0a93a968653c9f32d664bca3554b750c52a7d2ead1532b7452ae8698a370f) (k 6 13 0xa694d55d43a9971c2a6a90c9d3b12756cbc455335693b2ad3f1716e22b4f56c0c54686ada525ae670f))))))
(br 144
(br 60 (k 4 6 0xa31469731a1ea64a885bae51b3fe8e8d) (br 138 (k 5 10 0x266dac694a889b4615743e94ab0a8b4d0972660e5184fbfd96bd) (br 42 (k 5 10 0x1f48d1651917a2bb49223694668e6d0b4b129536a325c97b6528e5ca367f8ea4fccc36a0f29) (k 7 15 0x2e45946529092b5d3222469051135ae338ea994a52a5144ccc51a28e99c6549529b40daa51f60e5b86d1fd964c8494cb4c9b57a250595284ca55254448d294da31035534715c8b28c9471a47d294da2623494a6da8830bfcb99986d948f45146ba4a95acb6d4a4da1965b94a949b65a868449b57a49))))
(br 150
(br 138
(k 4 6 0xab2231b1648da6453556a986ba57138dd2529)
(br 48 (k 5 9 0x988ab1cd1b34d245901554a4bae50d98a228510b29) (br 42 (br 66 (k 6 15 0x989990d7cc92682b914727f32890878ce6ba8f315c93e40834cc68a5c636b082dae48710a236911f8793f29) (k 4 7 0x99224254bd248d24cd2529)) (br 36 (k 7 13 0x7132c992dd29132948994a5316bab44493294af4206bad16923986ba9b498da1a2ca949891b236a54c4569a6d21cc20a231b4c98128f9914a98b1aa6b7247d2b51f334127a92a62b6a6b692628fa6b6128e6ba1f115c8872be5285) (br 30 (k 5 11 0x1514c51113d1a441a8ac22162254662992c2988190412043399a0ae44c8d349332a897329) (br 24 (k 5 13 0xae399a5118da8a55da4590e62b9569952442ca49e90f51e52b9) (br 192 (k 5 9 0x15a2ca644cd245a4652096934b322e6f24caa285) (k 7 15 0x2e48d90227ab6a4a1a4ad98ae45c9331b0d28142da42e4991a6d361147b49731106bc4d3d436da2b7134fcb4c1e8a41d73292d220e9ed14b994ac3b152410a69b48722c8514ab988d26d4c899a4889a1b6d23ea4d165351))))))))
(br 138 (br 94 (k 6 10 0xb5bfd290992b5fe8ca8240a532f292989128c9024c5197f856d153194c1ca4a521257d59d51c78ff2077627cd7d284fb2ca3224855d499228d74acb71b) (br 86 (k 7 15 0x9f0daa325c312ca5151b4f54d0caa21f4622953130c640b6a6984534c23d0c4d214d24444b234b1a30ca4989864592e99095a6b0753412c6e92b0a82988b231a8d9b6524c92428e9aa229b132c335d562aea616e459869925c9b27dfe27d021ae9f0c4cb8d9e4189964f9197f869408ca2046514b124c49230cff3c93130e5285) (k 7 12 0x851d42a2858da5e3ac6549071b687543d320d64aeaa59883989af6d429b45452942ac231e858da235d0254d2b6c6cab11f35e323c9334536d348c93d46d4d292a692a6912a190e45914d0c885254d22cc64daa50891e4990ff4c8d244cc48d9320cf1b4f9471942842c647f95639a652a7d))) (br 129 (k 4 8 0x8da5f2b4c54f26288cf48da5f510ad59a6329) (br 135 (k 5 9 0xbd6757d5749fa0e7944488a6456e6288ae4b4aded8aa329) (k 7 15 0x1190b4abaa52f4d2248f257a0498a3258e22b94a4ff23e28e8f9e4b9266621e499a8895a1ab71fecb8c91f4ce2294c9c7f88b4ed2b93cfc95aaa265698fa8e53465d1c65a1b5b4f53308abca0e51d5ba68c4798c907436c21e4d2a9a9da4f1920e99a88aac7d334f48fc36221551893e9741e531b)))))))
(br 129 (br 75 (k 7 13 0x4247dadc8f12b44cd73ee4e24c633ee8621b1b4963244cfb5b8aa8516e84a948ca4a4daf417243a14a5485158785ca14a54190922aa3a224092685295ae4c51321d49294b94a459a151515694c255aa3) (br 81 (br 135 (k 5 9 0x2e5291325ca524352936cb46104dacd3f28e512265a7917a86a8e94c8515) (br 86 (k 5 7 0x969b4a510ab3166524da7923653e7e4a56629e6d9894b092ca23a9e4da3315) (k 7 15 0x651bc434da8308b46d5e5993f46c2b22cfb5ba141849b1f5068d166ada7e8aa36bd1641b48990a2a2bc41924991a4968da86a24512a2a52cca8a135b1119692d23e133d2128cc550a12156d6ec9a76485428aa15293e86d4a48527eafa9e4791259c251ad7))) (k 7 14 0x26519429b4792632113136a1a2a8496db6953488a4b31126b996853cb4f23ea2489a7e9889b6bc24a2a5e4c87dadc9b888b723c0d285264da7369c898dc540fa7f428e2a48718a85ba4a99c848da9f158c81fe5a8aa15122de12a513298884a251e46e2abd))) (k 7 14 0x2548da572120e791864da265ec5490a2a44a94929158993144d074343c93294cb52125653a2683c5586850854f9066b88329c45445a153e33a1f131154f636d72f54643c5bc6cbd23d3623ca3559114dc389466d0839ea2aa5086559f416e279473d4550a5eb5c5290a889465ea7df644418d0a5b9466d19c4c68689c3d8709))))))))
  · exact (br 73
(br 111
(br 142
(k 7 14 0xa69830929a60c9c304b5a59366584dcfef652ee62f6cb2dec6d32cc93aa22d4c1698b8a7e86c9c86a5a9fd3c8bade87a18a5b05852873fbdae65858b5bc734dc8f436d6db0d393a7a5157d31d25a88b38c92598ccc9ba5264d4d9398396a66fb2864dd6f99a8b13)
(br 86
(br 132 (k 5 8 0x44c9fadd7b095699f689b04b309215e529b8970c67f559021fcca25c814a546cb) (br 137 (k 4 10 0x151488fa5aacca5252329032d4cc52c6cc1) (br 82 (k 4 6 0x21432d3234b3445acc34c8faca62c1) (k 7 15 0xc11251ada60bed32a4b34cd376d9f62a5292dc6da6692acc6d3064e91055cfd6a23ccb3ee625b89159a6c0d32f936a785f21c6f14e96db50d331b71b3ee7e232db2a6b199729988cb4cd1b3ed2e1f67f053559969b91f190ff292a582cd))))
(br 72
(br 137 (k 4 6 0x2ba8d1f50d2528493193a6763182b1a377f) (br 177 (k 4 9 0x2fa86b9912b79371b28c5b96a83936d3) (k 7 15 0x2d72762c9b1825ccfb4cd6e4cd666997c42507ada868d9a64d087aad2446d4566a1a435a993a12711098da6659c94928d35569a129aca9ecd42545de9491c525ce8a7b3531426fa86e6c98a12436aa28acd11259c9d09434e2252a2a63554266e46d332ce4b8d06997f3ec590e4d8aabed4346cd3938d398dfc52892a930929545468fa545195161b71)))
(br 137 (k 0 0 0x0) (br 44 (k 5 12 0x182a2a9e2a48904f93da46096663d654fa3947b1a944b68e9ecc47d21ca3942468fb09) (br 177 (k 5 8 0xb72d4ead350cb314a3ea4e51d9a2947b4dc6d33) (br 184 (k 5 9 0x29a4690ea9304bec2434ca593ab2a792d9885ba552d848fb47) (br 191 (k 5 9 0xd31a7274c44c6a6b9a86c18ca69b345a5552254a3e90e304c72d4b71838b6059a32e6275) (k 7 15 0x2a290ad2a2a9e44a947d06d938e61b73e26ca643b02a7b349ecc4608a96998e5b966158b3208b36dc24a0b2a698bcaa48924f695254a1662654b27c085bc9eb21f66dc9e9e4f6623e86306b6d9f62788f1ada6b5183659a6c131c4d9f6b9a8669adc6995b8d844c9d969b9d59a50c3ac6c35936d384d1c8d9667d9a628ea9bed4319a54e131b19b3313365a4a5bb4cea4b)))))))))
(br 132
(br 107
(k 6 14 0x49c54d7b45d49569362b58628d4316c7b5c95613f4b5ed6ed32cc51a9628cb71232760c4c6088d244cd2ad46db)
(br 142
(k 7 14 0x6696e5495a25c7d294b511ec759ccc3d916a5a8c9b18e8baac9e99952d4616f4b4b8ff3327fdc4b59398e31c61aa4710c1ccb077159e66cb1434b52f4955d45d82296c14b99b52c65c5d49a697b28749ad8a1d6c49556aa925556b6a59974d615175ee66d312552c8f5ad611339387723da7436094649ca5a8d3365b6c5b92e5854d939615352f5257b5197159e66fb)
(br 86
(br 89 (k 3 3 0xb52a45a95297) (br 97 (k 5 11 0x5f1ec8b06d548b93fd82236a59175345da6447521827f22c45b4f36b19743d9676099a51a2ecb) (br 91 (k 3 5 0x131116549eca4a5d3f) (br 101 (k 7 13 0x9b25e92a62d306d69a8c4d972a92a68b8699537127d5345d2e28d4a3dd0c2d4a3988a3528941248bb88ea50c71464a9c68a9d0a7a236d31c4a9b38a7b4e2ec105f21c8b28654a4e43d4c335a654d9d8254c9f22d674b8d325cf729) (br 137 (k 2 2 0x2d4c1) (br 125 (k 0 0 0x0) (br 77 (k 3 4 0x3d87b9894ad3) (k 7 15 0x972d44bd431be9e25ea1d3c6d1eef65a88d916258d248b04434c45c8967b29e973b8338b91a4913bb049510d31524a52395b52ca6a4a7b2e63de4c94a7a93c6c92ac72f2f85cad4a9a92ab2b6a1a4e5b14b1b07f2f9ed1ed3))))))))
(br 72
(br 90 (k 5 11 0x494a6a5e9296e42934c69139d24a5d5f458582a1a5e92cb45b90a7d) (br 62 (k 0 0 0x0) (k 6 15 0x51aa4549a6b7125ae84955546a5a2e9cc6d24aaa94b5d25f1a34cdbb2912c10a931ade92546555aeb051a750b3295825195285)))
(br 79 (k 7 13 0x14d146a9c6c5f96e4bd0c5b98e4db4cfb14663a97130ff4689b36d9a2dd52638a52a4c726da75528626da67da264f42d574699528d1b6cd256ab8d0a31ec2b1c6365b98e4d8a5194669d4669f485182518f242a559612a3bb0460ad4b769d8c63952494255296a25cd31947521434f4aa8a5ab516b7d268b4cb6ba2a4c71526393c3b936d31951a3edc4b3) (br 44 (k 5 8 0x2baa50b48d1f42dd6a4b8a5609466385ad6d31305a747) (br 177 (k 5 10 0xc326c429163eb2cb325c65b34c727a99b4c4d9465f956a9a96a196650d4b22c4b26da747) (br 184 (br 163 (k 7 15 0x2d461304a914663949255255ad3444cfb16b1ba6eb41a657104db5269a2d0d34692a4292c6384d25469c956a3d24a888ca53c92ad69a6d14ba6e745492e5198e56d4d69d745adf4a198e5b9667dcb47d) (k 3 7 0x999a6b498f4d5f47d)) (br 163 (k 7 15 0x12f0c15597e56c63a6d27699471b0c12dda651d2c549566096e182d32dceb432866990a34d1e4d87323d465fb6cb3236fb15f56d43546365764ea5c4c3054b5eca4d6da628d1ba98c125cb72fca349e8624e47a8cbf6d96654cb328df61831b49d4b898bc0ab2fd83276d860adcdb2fe3636cb33ee7e4c49707f21572a52a4ab304a1adda646cb344d8e3d226a19662dcbf2cdf616e7726da64b) (k 6 13 0x609666716e7315230d1a7f0fea52145491a59838b05565ba2c60a5ca69822ac5baa49b4690a4f54ad313d2363646d251448199b1c7d0b96590a2a497295824fd6ecd))))))))))
(br 105
(br 141
(br 127 (k 6 13 0x9b2dcb94f43357241ca5535215a88d335822586d1f4714f4b34714d4f68e3edc4b8a44548a55a96eaa8c12a6e29ea7c5492263525515296088cb04a50ee4fa5d29668c141d6aad) (br 147 (k 6 12 0x5347105f9f88f30d8223d4a4b996ad1124b94a6718266a9b550b956e9a2e7695353fa08d0b934531d8d8ccac31c92ad54a2d59a9f06b388c15c86b928713b936ad85f56c9b228a556cb65469a91) (br 97 (k 5 9 0x294a92f91e4d99b2b244494b91948f2e85f334b94961aad) (br 102 (k 5 8 0x6da52ad2452b09fdfd5a1835923e56a3e2c3392227f45aa93e7327e529129b) (br 77 (k 4 6 0x554ad3d84b1d4ad52912b9) (br 72 (k 4 6 0x17f16c0854b025f1df3eb9) (k 6 15 0x5cab52b27c3539f95afe2d4c1b88b513d4a4954292e908855756a0eb9f19d52b9a284f50da2a42b9aa93e5f28a7d17221ab91f4ea258a290ab92d4b7338b9aa93e73)))))))
(br 144
(br 54 (k 5 10 0x12260a949b2a4ab296b18fa4aaf69986795adc2de56cb0cd3fca5338eab5) (br 197 (k 6 12 0x9b11e51a9a52e2216b4b4fe0eb18c141e874704a99c8f60847ae4c383cac6098e9f0a55c95661b5ca9a864fa66cb) (k 7 15 0x25696bd9966da87474ccdab3a8692b2b08d609434bd9a26ccb5ec4cabe2ca0f4b36e8e2d49526c60a950708f30c9560a7e49d4a839d46096656146839ac5a9dc5b8f697a0e5f2872526d23bf0c12959a3047d1e54d4a852caf7ed727c41e966da8621b791f5b54a4bc912948f44d99a52e36562c89b30ccd16e92c9cff3a94326c2958217d6e4dcad220b91ca226099aa5182956b93fa5)))
(br 150
(br 148 (k 5 9 0x2c75b0f6449825c92f4323a4db2c6ba8a52cc18ecbc30db707) (br 152 (k 6 11 0x172db524251725e6b62f2b925759a68a6caefe536eac10b6b18b1cad855c69aa494999adc95a3ab192b474ad27e9acb06bde46bd3696c188f5152bb18b7ac6a7ae4c324667072a6a5a6725) (k 7 15 0x2a23891227b41bc91dccaa52516f31ef29ea4a99133436ca9298d5fd7151cd749d1dbc9129eae4a3a4ec0a8a54d33a8da4a1aa64ad791af69a7895ae44acd75cde569a28918e8a9a7b69a8d8454d822f34b4ce0e92a7a53507a8d64669ae618a2d0d6941d4dbc8cb58507496a235c9f44a7b49)))
(br 159 (k 6 9 0x17c6b2232b5cd6356c35d825aa229296f43296b9ac6a185b58eb6559b6a30f6558b7359252f8b92573130e0f33) (br 162 (k 7 13 0x2f2c14c5512961698ca8393959315a519a9aa34d2568692e52ab2a9aa254eb694d0c54e9a38c44b4aa2ada9215a95aab8d14932d5b9d1f4a1b237d5760e2568ede5515645cb3227d97bcaa331a694997898a92ad4f62333) (br 165 (k 6 12 0x4ac9fc592331334c353c56922a4aaaff474a0a7a4f551436d2c2ab698979584a8cc51d4f50da692b43529a183a93e8695ab516b5d2a6aea1acd19aaeb06225355d4364b27) (br 168 (k 6 9 0x9b50ca9b2c54e8698d6c4d6b61dc9ba1b6c4892523ab1d352f41dfe334c33fc83d8ea6294c32458f33) (br 174 (k 5 8 0x65d0d7358cdb2d32b14d4953588a535b141526aa50d07959414963b33) (br 102 (k 6 15 0xb48abc687a258ea4893eaa9ae35edeb1d4c50f16a9ac32b43422f43286db5697922475aa8ff5553e1828f29abeb2d4395a3b33) (k 7 14 0x1315c99cff30c56e1488c9c2a4be20f31a78ad27d637fa3a24aa6a7b3110d27e2292a94a093d98e064eb508ca14970be5c986a95689a3fc91368a6cc51a4c4c39e94d505198e85aa52ad15acedd44cca32455a4ae646394da9a6a5d1966da566d0ad5562292a6a94a34bcb42b28da46e049aa573d4764ec1))))))))))
(br 99
(br 141 (br 159 (k 4 6 0xa5a299a9b0914d93e51c9cc3) (br 96 (k 4 6 0x27d271724fbfd1312989946910ee47a56c3) (br 61 (k 5 10 0x14b0d4f52d235595ca6c11c9fa68a6d9bfc9591ec3) (k 6 15 0x669d55521a911fe2d4a94f53e15266a42615cc4d64cacda58d4f6562bb7324238e9cb4e3525152593a8a321522a512b658a32d4ee97)))) (k 7 12 0x4ccc34ac8889f5044fccc99a1b1d6591d445862cc47966c12ac58f1ab0931aca32cb098b2cc32e59a27d6a60c465632d733052518292a446088299a7e272705ca5226a92b3256564f9463fc60a669f08d26d19268b330555b28a525cc294cad9655460a2297cad8721))
(br 141
(br 90 (k 6 9 0xb915aff1224f95b13256544894a523272dca0a564895a32c850d6b728d2e4f92b27c9152894c9e7ecd) (br 84 (k 6 9 0x3aa5c2575b5b9b661a24a882fadcea949133f12b6193ea505c99b27aa99f24e66dae562c8aab3475294854f8ff1469f87f378a365b0d5ac1) (br 81 (k 6 8 0x2948d08f61a265cab48c8712851a56a442252917e3bd8c5368b47488cb1c44718d5a17e65a3463097c5add3ecd) (br 75 (k 6 12 0x9587635a7eb7284a522642891214595c94252b0455a2686ab466a7c235722354a2b449d631beb6a6d15334859acb1422c922c3) (br 96 (br 86 (k 5 8 0x44d273f8b647aac3f91647b0c30d1911a37ae4fecb) (br 79 (k 5 10 0xb9469fedb44c39c9c52972459c47f226b704aae4fecb) (k 6 15 0x49c6d23452b3411e37b0cdb32d4a1fd422e4cd5596f2b07f33542558bc5594a3d0ea5c875335565b8ab2dc5e1ed1c1c54a59094a328d1d542449724c90a2a3591d4994654a91))) (k 6 10 0x672448516e5fa64a12b44893e50a241cd7e2452b618852448b56a945156e1364585f55ade564f95a1452f912b73169f36cce094ab5565b99e4f3f))))))
(br 144 (br 90 (k 5 9 0xb926d35352dca1a5614d3e529228d1b52d2564f922cd) (k 7 15 0x2e4cb5946354a4d61525256634b9aa8c3c295551e4a8d2566b89f6594627df69505d4a858e678d46ef426aaa9292546eb428e4fae451b0d1a2352b9d1a14954d614a8a949593ade52d43b1865a352e3ec91235465552b99d745c9866b9252a54a30cd74acb4147275ad4360a6609f916b73692e52a6297982ab959271fed9931a9ac6a192722e56670974cf1650a7d962452b61888a5f2b18297a45f6cd)) (br 153 (k 5 8 0xa6a62a8d5465d8ca8c743c8ff62d45609172b12f8ea572d) (br 159 (k 5 11 0x9b050d564f99c4f156c99868b28e4edb0a6a86ab938c9c9db72b12760a22fb) (k 8 15 0x287af54cab244c360c7d8c3448915286ba8b412458254559a6a6229b1d58cd74597b50e574b129504653fea6868ab14a98c44a9a6b4d1ae56a8f252823295a4fb2e260c62853e2d347556a6cb26c65aad0da18a9d0d136181bcd72b2ab3387f51d13278d7458b91c4cb51b04a895250e32a51722458294a24444cba9cc5b62c6a9d35430a54c71a5353154c8b1d912cb2622948965a6c45b0cbfb265068630622278b6db9595d193a6cad352ba9ab2df727)))))))))
(br 58
(br 68
(br 102 (k 7 14 0x44d36b72048708d9f69b5ba448da66878d390a64299ae9f090a2c85244735ba941dc8b3ecdb1cd6ea90814d9225a8ee5490e18c9b4fae425d6e22d3e65972c111b44d36227271cc99c6d96bf0cb244774b8a94591e4388b4750f4c9365f890a2c9b43d4ac3) (br 96 (k 6 13 0x16e97244a12426f84fc944d04a5499434a233d2421b8db5d84890a1ea923c9927d72425270a9c6c3e622670937e3a8d262489724c93e36a544c4b9268a9369092e67a85) (br 111 (k 6 14 0x43aad1b43552282626a2baaa4aaa511d4c52265a546d1e4295228509144d1d94a2298929a8ad2b528e87a9e98c84255568e99709) (br 105 (k 7 15 0x5b9164d93e1750d528fa4aaeb41173114a4429254354921aa9528d3511112a5292e861d2f42a94a99e8da1b52a3e88f46c24172868baa95285d2346d2652b2103d9aeb32dcab528714681cc4f3e85a86a951e1f52222cab548d70943ca34ab36d36b5) (k 6 13 0x244792a58d24b995448dc8455ade9987360e1e2da4e2ac9e1cc5f6230f5484d952b5255162dc6d1fea94288ead52216eb530c952152f09)))))
(br 105
(br 132 (k 6 12 0x26c852349513e4a9812155a7b018aad1a398735a92242885334911cd3e4ab04619910e25c974b51cd1e2dcc30db47aacbe57473214ad37ccd4da94559365295a97) (br 144 (k 5 8 0x14a4696b4914a4c9825a9c5251364fa54479224c94a4a936b9) (br 111 (k 3 5 0x2944ca228cccd1b) (k 6 15 0x2a292a22c122292a9507083aac8d27c4fa944bb0cb9668f22e522264b94658252452ae56b3323aa1a7641e673f1721746d2344bb0aad608f22e4c114d2227c9b2956b1b))))
(br 111
(k 6 10 0x5fa2c732369b26e318e64cc638daac5496a439164793318c7355936db06d2d4ad14d9a4d8fa438a92ae12cb)
(br 99
(k 7 14 0xa896efb5eca9b2ca8a8e4896f1306309e32c4d9655a7632e5644c735cdf61834d49587271369a9f695cfc4c45bc259632e56223097d95b17d134ad873309b5293e6099626ccb2ae264ed1314c8b32e6631895a7e86aa45490a46a1a511f5871b0b7305f62ae364d9554ad8721)
(br 102 (k 6 14 0x1130ca7fa5c2ac9b32e26021aad8243b2c53a18c6135134344bb2d87271873f29a54686888ad5551d3fe133311e21c8f27db64593626df64bd3761c84a18e64cc7350d96899ae32db64d860b2d870f) (br 96 (br 144 (k 5 8 0x46b6c8b13346aac2551ac3156459b661d7492a6e6192a6d0c327d2a5d) (br 135 (k 4 6 0x61a345d1b44f996ad2871d) (br 147 (k 5 10 0x4291a5ad3430d4a6d174a0a533d2b427b13558a6399ae2adb64f51d35cad6199709) (br 153 (k 5 9 0x9e95b41257111871914d32c5daa92211b559e8fb32e3a2ad5b09) (br 159 (k 4 7 0xe6a1b6d2b22cfb0ba39acac3) (k 6 15 0x16a42839aacfb22ccb30d9d468559167d99661a36ba36e7a4acd7368534246d14a5ca133d2e8a5aad0735d5b1b1868e95a97)))))) (k 6 14 0xad2de26ab35c4db6ccb1b65591e4d99630c30cfb3fd2a4fadcad13ecb548d72dcc3428b526ccb30d160eeb72d52f2152523d222ac9b32cc335d2f09)))))))
(br 53
(br 68
(br 111 (k 5 9 0x34cb30b589a12608c16690f0f1f64362699c742cc8b2fc8f5e90e91) (br 105 (br 72 (k 4 8 0x1214d96f49c735592e59af451966a5) (br 107 (k 6 10 0x5192ec12a689c4489a96848974ae432f296ada5b0714a2dccd2e4c116d462d4a5264b92f5564b9371b) (k 7 15 0xa325cb710294aa6b3059a945ba5612428f246e426088f22cb328c9526c529361319d6a294c326d9b0f1664d8a526c60c4ccb17e1e5924e8d94356d3346e1f5545c93a9e3349b4849625c9b3384d97cb32b))) (br 102 (k 6 10 0x2dc4f91b5ba8cfb22651a6628c9fa39338e89f284b5294b787b2c2b6a49722dc6d46d713322c8f5b90e065c24feb9294b74f90f4db6c8e8a587a56c3) (br 132 (k 6 15 0x2dc474fb4b8972cd3e6b8ce8d1b436d3e952142cc7b306278f62ccf4439b57d1f52d878cb26cfb2ce3a46c7d489aeb50c3468da474d75a922a3) (k 6 14 0x266ff2e49130cd71220b646a8daf1b0c349d1a8ea5a2344a984ba0c293a34ca3690a26c4d966519b6b905e59a428890a7d1514845e59a94871b6909664399c8da26d7182592456b0f)))))
(br 111
(k 6 11 0xd319a848cb5cd1718c8b43936ad1a6a18994666684a4f1d1275596a25c7b5b982439370f13350c63109bbb4d563ed8e4d97e91)
(br 102
(br 148 (k 6 11 0x11325689c4452d82a9a76bbab698b2c36cc34864e4849b4ad2e698da9fd0c4c61e2d92e43aa29fc9507) (br 168 (k 6 14 0x6dd1cd7a9a6a2961b275ec92b1cd28a6d34fc34ccb4ee8e4f9af2115a4f94d5acc7494ff8eccc568ffa199709) (k 8 15 0x9f8cb9894b270b65cb4a3890f0f196929732124298c244c521ac853284f213ea53053f4c61232c718c9722fa4798e7fc2434d4a2f8da84d247924e84a43192e7424c49f9b48487234a32a511187a4e96b048cc1f9216e284a33113e51942c12128c8d2a517b84a322c9b48cc1f6a6126260856b0456a26a5a18aea6ac1213318888996b2734d0923b33a690f2872d4ce0e13356a1e4fa3acb0a525cc193a1e90a131112b2b5822d49f52d0c99c1c9a2949730499a3307056b04a5a190d4d55d8892d4269a4ce0e39128a69b493a1e84a5ac10be38a26a509f998d387c1cc3790d3213430a384d34da34cb722292909a69b46990c65946620f28d21c5c9ae9922c9111aa3284298e651a569f0f2ad60859e1e4f95acb15ad31a72b26cfb4b869a67214b60f65)))
(br 99 (k 7 13 0xc332c5bc4d7b09126d864acb7559f644c7347597271251ecb74ad867daa73f1963d91649d117d89124e97aad8695ccc15a48c4e4f2d0cb4be26bda3aa3a5630d552452b99a7e2451d4ce12d30ab2954d3042b5246d898c632e663fc9b2452b69c6c4d9966998721) (br 105 (br 144 (k 5 8 0x5296a9109726d726189b98cac5b9464d92ed72bb0f) (br 132 (k 5 9 0xb39b6a68e27b146c123a1c61e4885d56a948b96ab28e665cc4568b74759697) (k 7 15 0x15344d431ae4da932b132535314f572a49434be534b2ee4d97726e3a1cc91899af7b226618e630c738e9532dd076bdbc28a3c96a33ae6ee2e5224d8ad246262e43ba564c8e6a5adc9726dae7fc6c489362dc9125c9b6b95350e5b3f13144cc33fd5a4c5198e891aa8974c51d30e573314a56956659724c5072956a3c92214a61215830f))) (br 132 (br 81 (k 5 9 0x2e4811c46d284a52a69fab48ea42bd09749c735597e6b996b5) (br 75 (k 4 7 0x1512dd6aab13ecb26cd7) (k 5 15 0x39aacbf35c3db6ccb05a89e9f21db64795a6b97e44c735588f65986c11865aa2c4a461d958291))) (k 7 12 0x99b6c8b3eccb28cc335c5f8b92953e2955a0e6ab23c973ec8b2fd2211a3695a83a8daf1b1564796e6b936658d721c8f09eab15a5b94a55b0ccb6091611e4fb0522226b50e6cb26cd74b8a522665ad5470f)))))))
(br 48
(br 68
(br 111 (k 6 12 0xcb25c9b0559524da956a6696e2dd9325d7a60c3c3e99a174455b8ab3ed7a910a327f436d9f6998c14ce271d) (br 105 (br 79 (k 6 12 0x714cd0a95c6cff12744ccd8d8ca529fecb0d78d8ca4cdfe4789511502b71fe94aa465aac46d29668bd7f8ff46daec1) (br 107 (k 4 8 0xa516a6198218c7722d6ea320e51a22ab25c9b) (k 7 15 0x136a5204cd11eb53044baf422d963badc5296e65884a9521335726097a5a871444c130c8b548771cc8b4a85296a8f13c5f1fc5a97a775592527f1b32d114dc3c459362a465a229b2589b25cce304cb2ccac11e5d1350d146cd2d54a2d48a3489726d7a91))) (br 96 (k 6 11 0x35c9f154b90551a4852f58628dae35e3a215730f0ba2dd0219cd727d1a27cb75e90b091967d9865c96e11a4f0b71fd3e6ba1e655184f4acff19552cd) (k 7 15 0x11b44c5c94acb36c32f063da8c13e50a66299fd962d88dadcd7284872fce62a4a12fd16196b77d822e36bd07350d967d9ae6d96e97cac5b91e4f9b6914d89f21c35c9eb513ebf2dc4a56e4099636942439726516e5290e34a45462378920f592f5291a43fcad1d0ff0f61b34245292e8e2888289751d1c5754454a328da444fa1feb730d1a1469f26cb708b4faf48989b4fafc7f97ac335d9b09))))
(br 105 (k 8 13 0x6097aa32444a922b925225d22368f2174cb5ec978498266ab48c8c88e68f44e1234847a270912e47a13215ca944891e5288f51ad4568e23b8a517f2f97292ab51e294ad4b85919cad32c2f94a7d468208b646e56329723e97d1308b2f94a3192e50cf68f48aac3357242484af4813355a15a6d4847d27ecd558368f669174511bcbd5a82e88e39c2521334b552a6c2dccb4b88db5c731a582214cb304652b4f64249b1a51935d4a9f) (br 111 (k 6 12 0x635cc736da767da6689c74898ee47943659526095622d1b2ad6e4dc3c6694a4dab455916898bf6d93691) (br 99 (k 7 12 0x1658655b0489b2c95c452515a2dd117d9962b49f24627091f73f09f65a563d909525117d9873304dab49f2462626c811eccb298c60a93055a5d6450d1649161c6c46df64d99613f95c6c95cbc594458721) (br 102 (k 7 14 0x5ea5b134ecc33ed071469497b1829894a5ea8e134b14745147211867da564acfb96cfc98aa28e865ab49f8492b28c9f90ccc6b83889f2b5967da8c5344cc36089f9028696ead4acd7368c34dd134954a2fc9c4393e6b8d71dc8f519368986d30543658c132d870f) (br 132 (br 81 (k 5 15 0xd719c9f4a86190e8d32b043525c6b8b26d1f427cb935d824bab45693e2ff06a515a7b2f485) (k 5 10 0x9f26cbf30ccb2b41af136d9962fccb298fb32ce62ac59196ad35d86c11964d9866ba5c91)) (k 6 12 0x2e44a5729f164518a6116cb1748f61ab45b929465115191661b5c5593641d43658b2b0ccb6092241d111371b44ccb10e529295cb0485518ad44425a9ea3a95619725295ac154c3c6d99721)))))))
(br 43
(br 68
(br 111 (k 6 14 0x1093341ec7d2d5664b97e2fc9728c87c98368fa5aaaca125cbf28d1e2d85f9750d1f4cd2cc872d44554a4493a5a49d3f6d860c9d2d7d95199a271d050e12d346c52b2cc121d564b9464351b2ad6f0f) (br 105 (k 8 14 0xa536c11e61af5567928c5a99a3497a23c971f4a9558b3529532e7272872d13693d6c5a96f1b2371333925484b344c3364a89a44b3472a689845adca31565199a42b050748d8c8d9514fca6c6c52c850948d5423d6e3f91623d8622d3223d131dccb5185296b5d13c65c9c83aa5564fc8b36d370f3164d8b762d9a236cd6192d43d334fe622a6cb50d1146e4e16f2143d3f9dcac489860c627c6d3b1fc7712c2790a7b22d4613c7349d5633536d7) (br 102 (k 6 15 0x18cb751c6c5b44c5bbec51a2c9b36c2fe678da1296889b2e4e3ee7f470619b699d750d93a7f1d0475fe369f8c336d1b93cac51a264b85f6193623c9b1b631a8d970f02dc6d4695838c6d36d7) (k 7 12 0x13320f2b14699a86cb0856bc6c30cb5878b54bd25488b749d0f4fc65a5ea98e8bf2acb36b90f24452c746d2148d1278ea1e11bc1c9c856bad547090619664baf4b52152228c4b97193953331873f8e861a43276b84a91aa315651a44a98d861c9c619169711aa92161ec1))))
(br 158
(br 107 (k 5 9 0x28e124d94b1b4ed2b2766d90e28d534591b4258628d7ec1136d3) (k 6 15 0xc734cdf13324f1b6386196e46aa48525d27848cb136852129769887295bead0d337c6fc246faa55b550b96996a294b91b6b3aa6c321d829fa630f2a293a7e534c14fe1259d3fa2c74639a72b))
(br 148
(br 96 (k 6 10 0x12734cdf1b669986911968d9a6619230f0d2378f6408915e8cb438969ff6561ab432c5d899a667146899a65f986d7) (br 131 (k 3 5 0x34c659a70f46cdf) (br 152 (k 4 9 0x212a8a2292c3d4537d3f1f727) (k 7 15 0xd331cdf24e8d9be32e1e4acda43ca226c96a3684ab50f4aed24bd1b50cdfe589b212ad43d1d4af7a30cb4b2c3b1866994c699869b3ef5e212ad43d1d4ac279467b257423351b31cdf34f2637d0943d1dc2a5c84a4e31cd38da4a34e873f))))
(br 168
(br 38 (k 6 12 0x34d071566d9a661936910c148dc469936b886226ef626cc320ecd3059634cdfb28875aab4939be4fe131d17a5b9864256a30d830f061c6d0f60a126999ad7) (br 18 (k 6 15 0xa51361dc9b2f850a3452334e2868ca92883c36e2910cd43523550a5304b5939a649c91295be26ca58d93129612ad0ad1965a9f8df93a131d1a65b92e4d99634d870f1a66d97e4d986d7) (k 8 15 0xff2549b09521c8f2adb6619a64da444249b30d9619a6590ac321e4a18298b2c7719a9b8992aad1336fa7e4fe4e0d34d186a54fe131d1a64d99661952425492a56a60c3c669a64db5c8985d0f469936bd05d1aa1a92aaacd2c2a48e286a4ab52344da552209e54b1ca32d446e4e4b952c12669fa12cd21214a40c259a27b4c266cd2451b4252e60a0e52b7d5a18e4acb499b7c86c9d3f29a4b94a9fc263a16a5b9975b153314fd0713254b061e0e6c1424d3335ae39)))
(br 178 (k 8 15 0x2426fa648d142569522a4c326cbf312568ea1e6b944368bea1cfc54a3a5a9a66fa1e264bd568ab30c9b48a5c2ac8b6991d658b92d491284852a5b67db041ff33698d790a1e6fc1c1b654c3cfb60828d1aa91967dad61229a98983271233326260c3c61a4b3f41d9a266cb3ecc347467244234c193ab58e244ad2564ad1d999339f90787a5a26c9784b346b93c4d96a736991d19c66ab423c7769a26916f8e4485092a4da2f89b9b45f9f8ab28cc319a429bed33ed8243d2137e0e34cb543c5c91e4dab44da452e11a4a9530f1526096a590b219a8d16552879a65acac2fdb68988f1dda661936911724d8fa5a99c6d98669936d72b2335325c95243e228cab472110a32d61243d091824ba7f27109659f661d7c9b6683044b246628cc9d094858e19aad19d2b47442c3c4bc842f2b4ae66290cb509698912b5be4d) (br 188 (br 18 (k 7 12 0x792a5090b58795a6bb054d237070b54852e838bd2d583990bf2ae0e35d824725a3c9526fa1290c5c61a262b50f1a72b47596334a9424d739cc434d0f37d0a3ca42164795a8d34b48b669312961243d4d2b4669a6429865fb5d824d) (br 8 (br 28 (br 134 (k 2 3 0x107534a9) (k 6 15 0x31cdf34c84a1e4a8cd4b521426623d909a68873fe0e04e6389ead19d82cb1a6255963119a90a123c9825d23a2a61e2c9ae609cc35d8212ed337e0f7b2225161254a92b5)) (k 5 9 0xd342461a266991c438a65d19a609cc334c1568c18790f46cd395a3acb2430d0d23c8b2b5)) (k 8 15 0x49cdf12e37d119886760a0f0f28619b5359d3565862334ba34c63bd8b75aab419d9a30c97d8d3b69cac6694d84c7404b1ee3639a26a322cc32fd826999ad714a83a623d84bc244bb0499a8acd2a4df186a1cb4848a9a6acb99a867dc9c4d8f6619828394b1b56899a4f4d0c7849a693d6d074c63a17a66b04659864da5cbea8ab0a233141e1e49d2146c66c3c87a36908f25ab4e5608995aa330e4e39b04d3335ae39))) (k 6 11 0x48435e42c1196608cb4bc250f0b256a1e6592e39a8c4695a2e51942b4c35e42444474c61e32d259393132e12cd1634892d4250d8e8b78795adf2b214872888a33c8cd5c89733612b5)))))))
(br 38
(br 68
(br 111 (k 6 13 0x24ea50e6cd424669962dd31334a521c495a8cd5e95660c3c849831d11d558ca1cc692950d19726438b691) (br 102 (k 7 15 0x32c658e64588b4d82f1c52e48adc872fcc10b724536b9256878c6488d2438631a48735d2eb511d43d9621d6a6b9b661982a1018c775c83f0dc5919d225d2056e3490d20433ae4bf35d1d4c8cb2d54a32d0e1970f61a8c8d85e9fc630c6b76585bb2d162dd362e4474d49b2944c85e9baddb62f4a505eb1adda69f) (br 105 (k 7 12 0x2fa5bae51b3fc136b58d84f2146d3065a1f4b52964284b5c426ba2949b254e64464e60884a949b254992d4c142c3c4c50a2acb75a85a956b960cac84a5a428d71a5829f0d228e4e26ce64b89726cc327c39a950a91) (k 7 15 0xf64595d2353d535b6d72529ea5b2b16a4957a9116a428aa3889f46c8409e3dae4d74685ca4e8d328da30c55a36915e90a44d271110b55624b5c8710e6b9546ba4e899f455a44558933121aa512e295461a45f5591143ae56b0f16e0cea327d1a3689f5e90a2370f124b93fc7fa36d710e5ba456b09))))
(br 111 (k 6 10 0x459a66d9564da4425c912ad7a25cab5a9821dd1b2ad6f0f19a3c922849831d1f6518a64d89b31c8e34cfb306ca4c4975ed0730535658ab1bc8d2dd6aad) (br 102 (br 132 (k 5 11 0x18697284096cb18c7334d2e9f0a32b48b2fd023890a27d42c11867dcfc4fa1ea5) (br 150 (k 6 11 0x2e5595a44ca1ba14fca5099304a5bcc8434d9683a4b3120e97d246390e60949d289929d444b96160a0f29) (br 135 (k 6 11 0x88de50d0c33cd6455a1a990cb30eb2b49326903e429221c90eb95246087717c9b5584daac76264bd2de81248ca3992186d9430e22658d316c87928cb34e0f29) (k 6 15 0xa330cc71963ca567d98613e56b2c534acfb2531330d82256cb44525988991251952c9c257216d92b2b521619f73f2a2a1a4a4ae43330459dc5f14ccb5693e4c63a54e561832b2d4a5244d727e42d3)))) (br 105 (k 7 14 0x236c12d44f987091ae4f8b54b479245091ed746b93e245511b4794fc4fc84659732d1966196f091ed2c558adb293625ad717c9bbd87735d3e4259686a5c4a895095608e24b9dd3e4d9cc48a6216e659867311a528ec6519681849092c8924ce3208e4da12a51748d5c93d14d3285) (k 8 14 0x36ccb28cc3146d707316ab92953e2c87b54c732dc5296a46a8c8b0e6c36b85093edb2dc9722cab0a6c3488a335cc356c6c6595666521244d24c507bc8732ae9213d273c8d732d7230cab5ed432dc5be4c659865ba5c32cc3b8aa695a4327215830f09f295b6458a522d7e4b8a535cad6199616e43b6c6dafc971b656a6c8b32d6a1cc33a94a1142bd12a349428d2b44f8ce46dae0f95a5cad54709256305f66584292260c4c6315ac38d8435869dc6e7e2accb30c42c6e6630c7d996494cb989724fe53279684d9ec99a2c25d5a33a3acb15ac384839a668da22fb13ecb30e42c7)))))
(br 33
(br 68
(br 111
(k 6 9 0x4846d1fcb514a428a55e96e26c872956a2dd9a60c3c9385ad0db628cb57d8c12a6264dd31546671d)
(br 102 (br 105 (k 5 10 0x9726c9d9b6258674d997471465a922529370f14a549864bcacd70535b8c1548535e57a9f) (k 7 15 0x1471b22646d4699adc7323a8b4ac4d8e6122b751bec2931b49c9941c8dccd3e28d274ce3a242478b69f13c6359e1e4d5274ce56cb0b727ca516e364d8e695b5c99a862e42e48e3291ac116c6be4ca93ed4622d2b65851ae4a1294a92dd3e49ca34fd0943d36db0e21a66e92a2627e86c9d2d8e92787a56c3)) (br 96 (br 90 (k 3 6 0x17a4696e9728ca1) (br 66 (k 4 10 0x99236948a97fb3a5ca5a9e9746d0e2bd) (k 7 15 0x1e4732dc711a65b8e23d21e4f9728e84389e9719ca31ccd24087317c8a1cc4b19ca338a3417d3e17d2787a3a399544f9468ea1e3397a5d242caa62848849729f0e65199c5c9870f4699450843cad1d43d1a6d))) (br 84 (k 5 11 0x4ac9f2440a9b64f52d2353e4885d1c63b091b4699f42952234d074fa568523ab5) (br 132 (k 6 15 0x2447d1b699a145590a6d23452e1e2ca3a6b922559424743243cd7244a1b78879aed3278db4cc6d2850ab510a468b75a90e970da4684f2156aa3) (k 7 12 0x236bd0ba328fa4a53341ca8a650b2d1072649b429548d17a469b47909f12e93a446d5e94b21069a86a8b2cb721aa8c1c4b72647c95118792b1365b956518d727a96d3908d72452b1aeb188f5e67689c3e36b5))))))
(br 158
(k 7 14 0x9f32cad0ad9995d2b64e284d727cad8db0427f1d2b49f136d784ad46589faa4c113eb5576364ae5a4ac9f1f4a593b1c608569ae6d524db4761216aa50e2c14c68a4251d5549f4ae669f8ad51cd74ad3f4c65ad327e9894b50d352dc61a5d27215822bb3f4c4c169c3c2d4c12de1e196c723d5a5163adf)
(br 148
(br 96 (k 6 15 0x14247a3427d2b19d1b5d4752d1c42459a969945d0966b9b4508736591e38af44fa142870a0ea4ab51a64585f559967d8cb61a56ad) (br 131 (k 4 7 0xa8a5a90b4ca91a696b34df) (br 152 (k 4 8 0x26acd2d55124469aa26d8dba9c253f1bf27) (br 159 (k 4 8 0xdb3ed0949c5a95263a131b23684d8469d0d25) (br 54 (k 2 3 0xc743cdf) (k 7 15 0x14336ca310ad343cc737c34902288cd37c48c3d21a492b3eccb1588d1f4852b48243d278e887b35212a48521ca14c8cb26cab34cc31331b4ac6fa4e8795d84d6f4225b0f4851b37cc7242d3c9a5c619a65f15a5e896a135b36d6b8506585e6b9723b9a4714b8a937c5495a97208412f887a5f6e34cdf4c9b769))))))
(br 168
(br 28 (k 7 13 0xd341c5a942528ce31e4a284ca86c74699098ed5426cba1e88a2a97a26cfb5a8a146a446f9821e5095ac3c6993661b5c26cc76991651869a4e5f26d5628e2613647975654358644df626c8d18298b0d96ad) (br 8 (k 6 11 0x6da8cfb31c5b946c3146639567da84cb1226bafc49e3a878c33ed228f25e6f94d25d969b0d32ae4a30c9b8989b30d96ad) (br 131 (k 3 3 0x46c56b4ccb) (br 82 (k 5 9 0x5d1324084917471da8d41d1868dd5430c8e2e93ead1530d) (k 6 15 0xb713369a7e93a422b636549be8798e524a95aa5c30ccb4bcc449d9a96a428da128798e549b4468ba328da23d7a429790a4795a898d65192a55ac1)))))
(br 178 (br 8 (k 7 13 0x3341b5a7210b9265a6a1cb42e59a4c52d4fcc163c9c4889290a923c9825ac3c56b7c988812a45d244852d5829fc241145524459468b928c9b2e8ca2649b35cda0966b9226d91a43986cd3e8cd424a3142c137d7a524b92a56a44c992e4a921f114655a39) (k 8 15 0x25685574b513c8eb345496a8c98e26c9f14c6d69c842644924292ae5a6a1cb415699124a1aa4b96694d4c53f3058f2714624861b3521a48f26096b0f15a2661edf09f2a4919889f24485284a960a7f0905519a5486259142914685493251ae47126cd72e8a135cca0cd5594699256a935cda0cd4255637932cb19a48952b931cc33e8339af212632d49c90a630f28d0914238b045b94233b7d7a1074c61e6fa4ecd15387b04a917254907acac32d568a937c6fd0c6f8e66b9224db4d6a39)) (br 107 (k 3 4 0x28cd326cc3) (k 7 15 0xcb46cc744cd3061c9cc734d330b32d668b934cbd294b51e8a12951b2a45c8e2c134c972b0b51e5a6639316f9432dccb37e1293c741a70728b31668c32f4da84899284bd609073056b0f13683b463b88e0b68f1dc9b5c8c3a48c39b84798e4bb4c5322c9b15286b0cbe2342ac7b4b9324696e45ccc8497b631a66350ca330d96ad)))))))
(br 28
(br 68
(br 111 (k 6 11 0x26cb31b466ad45b8a91e5662957a0fb13295075a8b52a498add9a21cb5255830f0b32ac8f5e895a68da6685a97d133e90786a44425319b94349d1e3ed1394a1b1d) (br 102 (k 8 15 0xa3284bd1a48711e3985d1689286a94a1a4aa6883ac729546362dcc18494315154d471b3ee5a1164db4cbf16ecb1a6a1a36db90a7e2267d9bc6929523472c6baaba5ee969f90d46e5a48531939862dca528666236cb56d292c8712e4c148cac4364e9f9095453199929186656165b1d0992948dadd4624a8f17d864382fb0d2e187252dd1b4d8529365bc6c5a9524dae46d8c6a365c3c0ee458b71b518cb8b5a4a8db634d36d7) (br 96 (br 94 (k 4 7 0x5bacc99236a110e12e8f1742748a56ab) (k 6 15 0x475324097ea307b51adc97043c3cbaa9033c852d46e5642425ca961813d6689a5c672a57284e3455cb61e29aa3285ae147098ea34284976ba564f46d4b61e4885bc263ab5)) (br 105 (br 72 (k 5 9 0x16649ca94a9750d1b4b51f423e4a8da5e2d60ebd) (k 7 15 0xb70da5a8f35d13c44d6a256123cdbc4796e4c99688c9c41cba88aa429572598529a4631bc81234b75a8b51e57a670495292a5e8da3c9524b0da54907495635a96443d52a8854c3c6d2561355039a9495548f25acac5e9661cc5193d274456a3c851966b72f612d7)) (k 7 14 0x12f32c911234d0912ea55b11237508d1f61f1111d35d4641cb7444a8b2c5b9971322265cae1e212db3ee7e5454d24a83a230f2452b998cb4acfb9690921e95b2c879225ca832521e86c464e2770f32d2b4ccfb908db24e4bb5c91107a5b2644eba2dcd728d2e54c3e36b5)))))
(br 158
(k 7 13 0x63947092d4a908da5d6a295be424792d5a77711b4cd2b3ed6a639a73f065ab50f35e1296cc42bf8d69ccb5249fc7459ca556a7f635549fd1c4bb5e134d212699be30c872e61e234a52f50f4765637ca9338b212aa32949730c46ae48dafca16b88dd2c619572725ca937d5ac1)
(br 148
(br 131 (k 5 10 0x28d5387b6ccb0ff90b4d2d3ec6b9fe69c6c34e1e7da4298a36df) (br 152 (k 4 9 0x33491544a92a7095153f0ad84b7c88ac327) (br 159 (k 4 6 0x42484a4f1119a93a134317a5685baec6d25) (k 7 15 0x31cd337c475be6392d668cd485a6476122b5251c4953690f4acd7288cb30c84ab44d986911871d35d2bde92b32cfb30c90b4f5e4454346d2b19a69a135bd08df33490b4cc7c9a5c25d6a25d216998f85051d7c412651d46834a365a2e86ba34ca12a33a8ca92acda284a35e92b35c97d55194959a244972aca15a851a348994636aac65956872cac34ad5ac1))))
(br 178
(br 132 (k 5 7 0x14d3053f1525593667161989829fc3c6f8f660a44669a6619224b936d7) (k 7 15 0x2a298c9c93cfc95a8288ccd490cdb58664d92233a8e519ae5ac8418660ab5474749193861cad4790b1c2ac7b488da132ad55461cad1d6696a278671564a96a4da44d790892d64669799893158cd790ae65ad313f0cba4a430724b31668cd08755d64996088f1cd495a91150cc154c3c41cc18793125d073055a26d2744d22df))
(br 198
(k 8 14 0x95474912b46f9425eb3483a9a3292a49d0f4870a132972953f41e1a12adf41e63590cd244c14c8d38925a90a1ea929a659474fe4a8ea8a32e63090954892756a3a6bc648da266596a8689528651b2c51c6c4b9be66b4c609526699686b0d5a0da338b256b04a92d416467608f25ab4c9098e93b36561735b3346190e5c9355159ac11be88ac33119a43c1e1e24f4d2c2a6b2c2d69adf4c5078e82b6362f64287b0509212b51a689b35af79)
(br 208
(br 168 (k 7 15 0x1130715259a0d57a2851a4aa4a2a4d3869492a6e291312a4a335527e69a929695b5353f84c74ac9a626cd33ed336f87b4c497296129f89b28ca5182c38dab432d076f8974fca541d6a5491d585830f07946582849095a99ad7) (k 7 11 0xa318cd344d0d2428d8cd1e5a62e467165832b25669a366fd5434e5a28cb732cdf84a4f1d11b4b8cd254b52f582585119893b4c4734748783c3c2d5a66fa36474c3585319694d14a98a9b496145adc460ded1784ab44b4bd2b582848d35a8a325cbf26d9ad7))
(br 218 (br 168 (br 107 (k 3 6 0x3992ed317edb26cc3) (k 7 15 0x18cd33ed1305d2d59a968355e8a146a1a9292a911222461b710cd5f50d48d54438de5b93221acd49c65a2f094ba7e27e4bb4cf608f0952896d65192a58283ab4b098e999fe4954d26692dde129fa1a93c745a9525b996618df698619232d475830f)) (k 6 13 0x24e88ad4cea9a5eb048e8a2cc511879314464ecd2b6c2a0ea691b5fd7537d07536b260ac2182d349e632d0a5305315348ee25a654a324c51d4b64e2235b306f70923631cc1958b241e1e445af21)) (br 188 (br 107 (k 5 8 0x60c6d093346689e3992ed3182668a38497edb26c1b4bd2b582848f2c3) (br 135 (k 6 10 0x28cb717728d96c9b0a61a5c21d2a21d5a5159a5eb04be8ab515be306c25f623310a31cd634ed9a8e90f07) (br 142 (k 5 10 0x28a2e5336696a3cb4cc714a98a0edf0ad32eb6bba9a6fc24639bf27) (k 7 15 0x1b4cd2f47d20ec28fab533a328facb0c77b434286cb31825e128db2d460a337d0e3499a5cb2d9b999454c42f86e25936a1cb496c6c6f8dfb1ccda614ca318df624e6999ba714666b2d0d61ab48da12172cd292bda22a2c255b5524219c592b5825a9332c661a872d669310b25a89b33c846694a61ccc61c6da72b)))) (k 7 14 0xa318cd341c58cbe8997d38a1a16abea5a5d2f52a928bd5348d436e2910d3304a9425235528e2b32d698a514b336fa7e32ca32a4c12d4df938c3182a58d9314fc7b19abda949784ab455493c6549a289fd16fa30cd3638a6c26c27fa1b1d107164794256a5496e658d325d864b51d60c3c1cc976993628cbf26db642586d7)))))))))
(br 23
(br 68
(br 111 (k 6 13 0x93a95090e6cd05f3e846952b32f4cb2acb7528b76688525cb532ccd2dd370f10d2956e4347d558b3262ab5ea448b8b327f436d8b37d886c3e263352d5bd31546671d) (br 105 (br 107 (k 5 9 0x33a8c531cc4b21a328674289e399ec5b0e64b96e4caac38ab628d2a9b) (k 8 15 0x4346d1f4bd1a4a512e549465b956528a5a87211b7272a72d17a5bc6cce2aca52583b46cff32d13226912cd1c2dd962cd7b3fcf60b923cf655adcc141d236329e7f9334fd2746c5e8d26d5c50948d54265466189d8c63d8967714c8f32d6e44d430f75b36c4cd5b5ca52cb4ed66226a1c951146ccb4d8b513c730ee2faa5570f16ac593625c9b6688f26d86316b954cab2a655cb50f4fd339885bc850f4fd33a78c325cb72ce4e49d3f9dcac3347d25447a456e528a30dc973055217c7723c631ed7a2947d599562f4ab2a5369f)) (br 102 (k 7 12 0xb711b26d6ea31cd2b0914fd46fb1461fc9710aa34f8a5a8d274cd178e91b11b31c9d339588f28e1ecb05b8d93695b5c13d4132e7db04a912740932b92454628d3628d3e236675bb6c2e94a348478be65e14330fe9b8792d1ff3343e3a1ce56c3) (br 96 (k 7 15 0x51827a5c671ccd23c88a8d0d74acff4687f923098e9543f8ce5186d922a332cc34a9742a6ba9689f19cd70b32dca34ba9654a4f0f4699409ea3469b4425658e85aaea5a368972ad1a2548a34ad4878b39388e3896ebd16685) (k 6 11 0x25b0f244854746d1f497a945ba3424ecb2de3a489ae4ccb7136cb1965bc4c8396edb8789116e659b70f8dad496a7a2963a3e8da428b346841db6899970f0db87c74d746d6aa3)))))
(br 158 (k 7 14 0x495434fc8ea1e93a7e32cc34b84f71428e647b2f5470913f28c9784c6c6b8cb14a6597e6b9ecb393cbd848cb30d2b938cb30e1ec109e7f8cb93861a5cc14fe36c70a512f52c2479b496a2156f52c971cc39e158235d634767e32c84a7e87c452f988b5292b3c269ad30b73061e569095163adf) (br 148 (br 96 (k 6 10 0x438e6cb36c42626ab197430cd2d4bd6da262b52d2e4bd8d9f6a313e5688f41c911c5565193236b4c23485334bd2b6ca39996c3) (br 131 (k 3 5 0x659a696b34df) (br 152 (k 4 7 0x92c3c84b4cc727684b7d3f1bf27) (br 159 (k 3 5 0x1271a71b58466d0d25) (k 7 15 0x12242b4d0f28ca937c7da5665986425a62567d98669dd44d9025496a8cd7c99b48854945a9be6f63c4c8a2b744535de8ab1ccc30da66a1290b4f5e26cab50c6fa8cc311a28932d3d08cd46cc737c90b4f262b4bd2126bad70a970c31b6124ad9a25dbf77))))) (br 168 (k 7 15 0x26479485a6638a1669522a56a970bf3f0d766a36879a630cd3639b46998646d46c119a8e90e6b9ff071a651936525b643586a523617f1323d5613f1328cab4d84dab484c749f43d962d428d4a3da0edf33439a26c16d91d2448527c1a83ab522665ab5f633456b1d860ed1317ccb0f29b10989a3265ab4a48f295265a611) (k 6 9 0x4d986698bf311365095a548ad31cd39f9b4669be32cab26da6971966989961869cfd7151b04699bf07)))))
(br 18
(br 68
(br 111 (k 6 14 0xdb2664ea53350921215286acd412dcbd2d54a2dd9a43833accb74dc3c4a68650db632cb39d9f689a671d17a2fca35295643855942bd2948726d1e0feb72aca51155291) (br 102 (k 8 15 0x3ec292a0c6d554f9228e89125f1b5b9f6a30c65189746c84a4ea3237334f91b49d33959274ce3a4a4b91525296c714861ecb14916e364da56d708b5b9424790e35d49474fb2454632ea4a8ca516ca910951a26b94f93f4250f4db6c43d2b35d3248997242b758c5f4f8ff4354aa4871305524d92b35ca92449b5a92f41c60a5e83d8c4c9365a94b215e90f12d554acd724572d32669685b0f45987894b2d5b1c549958692f438a9522c3) (br 96 (k 7 13 0x4f84f55932d311c489aeb70a32cc9e1866b8b330d730f46d214b887a429713c7f19c6ba8e4e1743d13e771bc55195528d03d55942518a128c9e549b4439564894246d214bad44fa7a5e8db30c7f2d4d24c97285) (k 7 15 0x2acdb2cc2cb2d11042af44f87a3a6b9522d5230914a4691d3070f35c4096f9950487c6d6aa310a13e2aa94d72a67a02d52a1521172911565a1523494b5114a2acb5218690d3290f13ea9091968b984a14fa3686d1e412ca38793ea94690f4cc6d12441d6622a44790b792a3665c24495074885d3c8da4cc857a2aca32dc14a3318c8d2dd464d99c92964294ce2ccac55936d72456ad3))))
(br 158
(br 96 (k 5 9 0x5854344423572619af1b31c13d1a5a94a4294b49c855ec244292ed31a6df) (k 6 15 0x27e98b4c295854fd3169cb52728d0f37c551e4988df4b94ab51bea915a6b85ec3c4da7cad528b944d179885a93cc72f67f09))
(br 148
(k 7 13 0x6592d4858e4b53f669be334df4857169a5c9099a548c746d259f9b444d96198bd6d89ab2cb5558aba188f244850e29f19629a5c996989f12cad1b6d721cb9518ad32d86c10a99b6c1146129f93f31cd39290988a5e51c69c3dbe30cdb3ee4f310cb879a6969f634e364853146dbf07)
(br 188
(k 7 12 0x194b912da69b42a6625f16a6f8f24847969a5c2b59a32c3328cbf439866b8ad5cb044b5a634e423347935e1e6fc1cc2a1a328a541ccb1c49b4f89faa927195554363a41e1e1a661b045f6b838a92d30be86b0cfb13661b2d5b51)
(br 198
(k 7 14 0x26293a5a6fa422d45359124509453690a5e95a9911660aa469ae2b924f192622a4a1244bd2d5822f4db090852b64a9b996388875c46d1826fa6479b4886e25995491b5346519a3366aa68a590e14214ad4b94a83c34a69be83cc6b22365f19a569c4cb4de321bf314fcc2aaa56a961351)
(br 208
(br 168 (br 132 (k 3 3 0x13f1033115aa5) (br 140 (k 2 2 0x474d7) (k 6 15 0x15a974fd4d24a329022eb0ac141c6d0d743e4a2f46d2970aaa95a991421090f2b5338917a4095a869552b4df4cda44915a304df5e9254fd315aad2791223c96a24d24245312e88a4c8711b54aa9))) (k 6 9 0x5491d4b4a3311425e95a548c734e7e6d19a6f93317a5cc85a65656996a5c4cdb66590935cb9698ad619372e546c10b91e453265a66fa3307))
(br 218 (k 7 13 0xbd4b51d17c50a9a5495a6d0be36cfc485a6264491e4b996a5c6d8a635cb9698a92658635cb951b04242b926479699be8cc1c349528c92d0cb5ea5ac1182a4ad636908ac93254b061e244a526dbe36c7330cac9528cc9d3337c30532a48d32d6688ea9269464591e426582838be5294c66a426d2928cdc5a64fd312aa56a961351) (br 168 (br 82 (k 5 10 0x26496a048ed5434d5651986898622e93ead2330d) (br 131 (k 4 7 0x9fa66cd43c9fc74d7236ff) (br 96 (k 5 10 0x13e6ba346d13e6bb34b5169928cabd23254ab492c74ac9332d) (br 54 (br 99 (k 3 4 0x102ad4748d) (k 4 15 0x2825e9fe994646993b34794b52146d0943ca9)) (k 5 10 0xad69946878ad638b72b4a166952565492a56a97142548c334d2f31))))) (k 7 13 0x34c5694254866a5a5e965715551d28cc4264a1a68cd56952132a495284b34c70f2d39f9b44b549668cd2a6425a92d1732169a1e6fa5c559161097fb2ca635cb9698a9265863351d4650921cd72e546c10ff4b5a61565ab4e4234cb5879bf07)))))))))
(br 68
(br 111
(k 7 14 0x152db2664ea5167091a62dce6cd0bd2545f849093e85490ab32dc42af436ca3a4ad54a2a49514ab52dd36236b726d9a43c3c424cd304b54b50fa1884a7f436d8a6d44a4a870f2a3274fe762d451cb5f62a4c14b6265bd31546671d16a3799a434b53354a43428cca8da1a55974869156e438a12cc971664b97eab0c62997e599424ba3d7a91)
(br 105 (br 72 (k 7 15 0x25455952146b7304b330d0a5d1b70d0de559b47d0b723d464d93ecd2d45596a6907b22d3e59972399861fc7b5bd271cd5612cab4b82e99a8f46cdb4daf4558a9214ba5996a2cd27214735e8a36695152d1b49d212a50736e1aa5) (br 107 (k 6 10 0x46cc10b58dd7452a6351236cd09b57d6a60c9c4a8732e5314296a2e59a125312e5832d0a533497388b5a4836d64694c4a54a8b55cc84254da26ebe4469309) (br 79 (k 6 12 0x8f264908f266c6c5e9324aadc4299a908b63fa94a323686a527faa4ab10a9092e468f24cacc214d208faf93299b2c791dc5f0cb134959ac1) (br 135 (br 44 (k 4 6 0x334b719acb16622c9422983131565f) (k 7 15 0x399fc51956b71dcaeb32a88b714a4dacd318490996895575279098223cb70b55c9dd5228c9b668f45e8da2a8f249d5d5a98211a5ac458917236b0552264a311e9b668142549b4289e32d434464e2aca316aa530ede46cc132c61d0d075489b6684c3f87f5b8ee2d4988fa6d4842ccb752937091964f62283aa4c113651b347a211462367732d6e10aa528c529b683aa56612c7b36d3667)) (k 7 12 0xb32f4b71b64c8da51c9c4c88f2e4ff4a69654db636c7ba1c8426d724952fa9cb44d92e5e96f1b11621536598335b84bae49b136cd06d659326096e86c9c4dc6c1fd728dccccf2b1962ce4a899334b5210994db2e5659))))) (br 102 (k 8 15 0x12f89adc2316e914ac4d84f9227726e3646c19c5b504778da7c34a451d5fa8c44d6e4b936399354fd1d1649151bec31a2651893a5b1346c2fd273287f49c9ea0a8c60cbdb1ccd3e0a71b11b31a87274ce562a2a5a8c95c9d338e9292e4a34844d9467109f265725494a5b87b2c45a7618c8b16e364da56d70869824f504652a4938fe43932b9245462f51e14a7318c8b1169928248a8d6e16ea322c5b07960aa41446916c6551a26b94f8a34fd0924b0f4db6c93a7e99a5a19452d04bd8784b92d1d08dc852965ab6599588b08f45a1e438b63f975292f4519164b94228cc63f9a522c3) (k 8 15 0x9143c87cf497cb51d14a7d1b44b61e48a3a9521e4f8ce8d093b2c9fade3a495226b92b35cb726c8396edb1662ccce2cb2c2ac5965c4e1e1b6d724423d564ad966dc3e36b510a43c1d96a7a0ca9693e87a94fa8e8da474914a8b72cd1a0b7c1b322dcab21c79116823d9252cc3c84a36d724a11a55e0d991ecd784c756aa3242459099f8d74253f96846c2465a272d2d546172aaa445ccac5e8972a63a174bd48c266616a5ec7451a7c6957a9135c4a8da5a867468b335cc35ec864e11ab9142a9a864f8a661836a549723546d72b21a4557f93e939ae35c9f2d5732b0da3496a27c975ea463616727a4e8d15146cf52d09e5d0a313d2e93994469b42e5969509e938c32ccb722d2ebd18611572a911e5ca161ec1))))
(br 158
(k 8 15 0xa54fd310b7445b67d9965353116e56cfd5216a5b97aab32cc335d2e1b4972947b2f5470913e27ca330dae568cb30cd715a4f9ae4f04b2d4598e93e6b95a7b13e6baf6122accb11ec387b0430d8265a4a29a60c4c6315a60b0e369685492e93ab5555fd4719d1d84b1c99a124265a2151913e50eef0952b0a6156a10ab7d155d544794b5259f884a7e87c452f988cb2e45f164ad2129fa1e99d8c7110aae91d3996d822d435ea6a489fb3c269ad30b73061e13684a5d31294c1568659f709133bbd163adf)
(br 148
(br 96
(br 97 (k 4 6 0x28ca91226b95b651cccb) (k 7 15 0x12b46cd73ec2369f19d4743c994759649cdf6d87db2cb555c4c65957431567d9967324e879274d5094850f658cd2d4bd6d8732e6367da8c47682bc8dac28db2c2a1d8cb39145696c7184a7e4b4bd1b4838daad8d84795acd2161e2e4cd1b6422b665aac97265bed3))
(br 131 (k 4 7 0x23696a42d32a4658ad69a5acd24298a36df) (br 152 (k 5 10 0x494b5245512a4659a6b89b636ea7090cb2f613450d387b7d3f1bf27) (br 159 (k 4 9 0x10949c5a95263a4e84c6c8dd8466d0d25) (br 180 (k 6 13 0x4250f37c63946549be8799a698ad334df2a4821f709db8cd31cc319a96a42d3466be4ca5c879be35d2e6d) (br 194 (k 4 6 0xcb30cd3424968b5a8a12548699be7b17d235b) (br 173 (k 7 15 0x8db1c96b34df12266b4caea3b09167576122d49712429a14916998e6f9ec669be69a12122d331cdf3de843d9be30d5d36d8f54e122a4df43cb5b89422719a6f9a65761242484b4cc737cf6350852d47d8499a5112e214df25da646d865f1a6618c746d0f37cf66d) (k 4 8 0x1be87b2c9b30c88a42d31a68796a6fc6d2b))))))))
(k 7 15 0x13b1947b1831b0772b4bf89aac6389f899461331355a6c49d098e92244c955693efb16a6f99a26d7a1228ea0edf5f85097f2517c8f25582db1098e909132cd26d5a4f90926cc187b2c46d21608ad668ad63b0c4d95a4a8569ae8e8b2a4cb53f4ccb1c3d21368a327ca526ccb1968cab4b5298691b4b5625791247952519b8851896b49ed3117c970d240a9612d3))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, false), (133, true), (88, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 89 = 0 := hmem (89, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, false), (133, true), (88, false), (83, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 0 := hmem (84, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, false), (133, false), (88, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 0 := hmem (89, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, false), (106, false), (104, true), (103, false), (133, false), (88, false), (83, false), (138, false), (143, true)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1.main
