import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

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
    ClosedState 116 238 (0x1800081000000000000000000000000000, 0x5fc774000000000000000000000000000) := by
  exact (br 86
(br 105
(br 134 (br 148 (k 5 7 0x1374f5310bbac96e25d93432ae2c4a39b8aea6cbb98a5b2314397a4703) (br 142 (k 5 10 0x5be9651cdc919474306d24461b8b42c0942514b568cbd3d) (br 139 (k 5 11 0x5da3645971cab12b15f422d1b58d64589a298afabd26e8fa5a98a5ed52962da36c9) (k 7 15 0x5253d2869b85a0c74597a621f99e16f47e8b232dd7aaf94514997ac6a77112f3199e2c496b457a3445ec8d1b592625255d2448acc65ed525a98a7ac914b5e55198a9243caf53e8633caf28d599b8c919245579515623248aaf2b130dc41d63264e84b8a329109b58992a116246b445da973197a7b4d)))) (br 104 (k 6 12 0x8898d4d45c4babb2911b22d625347552c945c91e9488f2e53746d4d1728dc8d2992af496ad45891b5ea2246caf94c5450d4b56c6b97847af55916aaca34f22e52946d471d) (br 129 (k 7 14 0x1292634525e64a9a44d2f48e522e6232512aa4ad4648a9a23314bd2547937496364c525554d794c541624aa26aa9fc5f23e6ea191144caec565e2d246a8345534b5227552e6524a44da9f2f44e4ad505c9b459665492f67a354b94a65f1d) (k 8 15 0xa2a7a5a9944da3c455369eca42c4951621fa5d3626c4ba58a51f516d514d48d2998ae225291cc4c25b519474c8a33254886523d29608a5abb6d23731464589829894aa2cf426d624bd2951e6253d2960c9498a9aa0a5315a9af42b3452871d32871545312c48325c89295aa3551e22b4118444daa52a4a9111e8db0425daa9b9728dac57a17a6517a8f0de478915eb551612e5794ad523c4b52335682b88b322d6223d1b0b4d54889160af52b492825884c4615e962889945dae5299696a28ab696297aec6128a3d916972da88a92a0aa34b29696d745d96297a974d6a86554ca5b55292a6a5c6e2a1726ad2ca19465ec6e3b17))))
(br 129
(br 91
(br 93 (k 4 5 0x10d3546aa1ab105f26daa26e1b2f) (br 77 (k 5 11 0x1aa2d86e4b8faa1d1c218de1f93e1b11e0ddbc45a9c93) (br 89 (k 4 7 0x17a4b0dd1308649a2ca3b073b2267b) (br 73 (k 5 11 0x62c4f50c7544c5f8bf89c6d6b25c9796c949ec6b93e8b) (br 61 (k 3 4 0xd50ed132de83) (k 7 15 0xfeb943446922d523c130feb78ac370cd3fa263b25c5f99a5b13a3568eb7a665389daee89d1c3feac20c3b3f89e8992f9713abb86f6f4cca73e85f88e3bb54a727689a3c9d4888f276d5529474cdae8b))))))
(br 140
(k 7 14 0x1254349299a51e2a2c458aec5e646bf2f61a4ed3486b244ecc95561a5e93b57d53294bd575550bf9da7f4d8adc4324bd2c45e9ae6797e8f1962a4e9734109d2e45d51cc9296762967e295459189d23cb948e4b1d13b48d7d6568a86a4a48d43a693b435335551db8b025c50d0b1a6a56a24cd235b545a0971504c2d5)
(br 161
(k 6 14 0x8dd1d452941646d2f67a16ab9978d125f47326531d09da6abaaaa7acd12628aa0aba8edb549555764d93e6f8a49c55559b54326529da6e4a65e2ed3b98a370d)
(br 168
(br 70 (k 5 10 0x14d5544aca4a4aba86a52478a55c9a31d32448a22d5) (br 77 (k 5 9 0x29ca319cd724cd50fea7a5e2f926bb2cc46e4a8e9aac9) (br 49 (k 5 12 0x4bc1d652979328e8bb88993254f45553a8d97247b344ed4794a3b0d0d633491aa86a8691ed5) (br 42 (k 5 9 0x49a2252992a6c94b8a9268c74a496647b548e8cd949ab0d) (k 8 15 0x29b2392ca45c8d22e8654cc751123ac917e1a566d522252a9a648c93463a9e84aa748f2e59a27ea3ca51d86886aec9325cdf23ccf27daa7f14e2fd461ad2621a95504a116576245660f14e4750d518b1294d53451643459255764349d35c91598740d791ca64a9e99a1a63a889922cdaa193294445fc753d17247b34a6a3b0d13e47b54fe2b1923263a9e87b2ed9a244d12c61a27daa29b251731d3348eb2459b54e23924688a9a8e8bb2e61a668bf27cb36a91d6488ba8c9322c2c51651afc9ea22444b14a8b23baecfe47)))))
(br 175 (br 77 (k 4 7 0x9f2e45292688a5e1faec4349f23e52d7) (br 56 (k 5 10 0x935ad471af113245b5494de369e8ca5ca1a445aa8d) (br 49 (k 5 10 0xd1284c11168d976adafa9326f8f2b6bda966b99e4bd77112769bae689d1c9ba76c9) (br 42 (k 5 8 0x93106cf252d711b498d641946bf0b24a97abb1a2a4aaaa6a7a8d) (br 35 (k 5 11 0x56cbb9faa65cd7b6cd63a3ca468c6c2ed1ba39933b27e9dc94276439fd4f17d77371272f) (br 28 (k 5 7 0x28c2351651afc3f9464ed1349506cf12fa4b1692aaabb0bb94a4ad7) (k 7 15 0x11544d3d4449eca488c952f09328d7e4b99e4f9296b8b95de249da6e4ee4a2fcbb97e9422da72249f8889f5885e97489489a36d1aa436529e849a22bf28cbb9b8bf2ee5e8d13b46d4646d26354b946cbd5d83c4457e6792e51d462d6c7a22bf25cd74591b11ad511a4aae5761d13f1ed1351d7b2ee522fcbb44e761a3298d8bf17e9322ea319a5eaee6e4a4c927ea993e9bc464a2b))))))) (k 7 12 0x955c45994a9a2fcbb889931527b1d1554895588b545e8d72ec8e16688b548f2e53ea796a27cb917ab30b958922a7222254bd3f92f2fa9ebb35ef610eb8a525ee448ea7cb50fe2f91e4f91d6fdef2e4752314f2f09f2d51394a3a97db7129b))))))
(br 137 (k 6 10 0x5745ba93252333d2d48c96f154b4bd91a4b632a18912c5314d8bda6c96a4aa29ab192dd66bd1665287f2dd199296a2cd7a66a2ad10b51bf5f5ecb34665a669ab17) (br 89 (k 7 15 0xa3a6cac91f43e8f431aa86a6f1928aa50954de1a4dea6b38bd54d37274d5a48d1555491325f8bb33c912fd626ac351da886461ab3a2ea99c42c491868b124553aaa542f61a4e9aaa9d253709528c3b86aa617b0d54c9d356929ba6e861625e9930d4949d2ae6fb56321170f25d6f23117525aa9e8c92ab7150545097588973892530b549d8c92d2f5194f6860bf275226ba2c52cd248a5d6f33) (br 93 (br 134 (br 157 (k 5 10 0x51c4b1742edac31ace8bc8c8c8cca3286988918caf4b7046d44b746646546c68b) (br 161 (k 5 9 0x3d8914194626d171628753cee17c9b2bcc6354b32324629f23588d52154515d22bd) (k 6 15 0x5e92a45ac45ea44a128e8e8accdc5c4df9bac6b3a9eadca494cc6475114253858d16a3890a6aa2a4dd555514d5474bd91c642c4cd9197ab716250923a885eaa3235cd6f4b))) (k 6 11 0x24cb1d7d432225a9aaa8a868cccd3b0956aa5b2323620cd52d5514666691a2c46e8616ed54a498cdc2e9128bc6d0622f374a4c88bb1b518b745e6626e5ba37494951945e46bd)) (k 7 13 0x672bc58a0d430a14f8d55646919a5b99e99369630d2465aa2c41a544aa7a43962bd23a2c61a8b93b53c45e76df21b4ba18a8c352d4691d2f4cd4963222d364348e9a22c4c986e048e96a50cc98689b9294330d2c51cc9296be4d8bf325418cc54324e252a324db3636a312a22d190c24290d345198ac6d4693232a8a8733))))))
(br 95
(br 91
(br 129 (br 153 (k 2 3 0x489933b) (br 73 (k 4 6 0x4a49d4951508b31a52d5132b5) (br 63 (k 5 8 0x46cc944cd7099489ae8b1cc5e899b59161333b669aa83039a74a18e906db) (br 183 (br 23 (k 0 0 0x0) (k 5 15 0xc69b0ec4b0c318c4b66d36599060d96c649af7b5ac35c4b4d94e478374b0e6db13c8b)) (k 6 11 0x4ed2f4d91e419478713c459862153a27cc96697a274bda28bd928bd8a839a865926c2f27d6aa704308639a4536325464fd236b93e3254f83))))) (k 7 12 0x36c41986498375bd1627c6c20c938d89e619673f4cc22cd1106db24d1313e9b8d966999cc23abd2d5a2ae8bd5753e18787909662364f6dd430dd872cc4cb0e1a4ed4311d5361a334b54544b4f9a2455455ec6cb39fa8c344bd8da260e689c6c476869dcfc5391e4ca0db67f))
(br 140
(br 106 (k 7 15 0x4596313d3e9f896a556619f0d29b2113f1791aec4e93e649172cd7649ccc53523908a8a873b5352322c938697b1b1625987f4754e4593e5056d27c58acc2990691992a710e935d96d2f491a7c4eec691a9c938db6c2c4c1324951728d334bd1929d9d8b8ac2a8ced21a689b92c6133cb9a089f2cc8f2762e13b3b4963b032468ba5e36e8f13) (br 102 (k 5 9 0x17513191d551509d4fa2e8690345d0d5c52a36b24c2a2a92af4aaa4b1d) (br 138 (k 6 12 0x5c48da074d1332cd1336e8e16747162db489ae28cb34faf417b1b4ab24b897a2c49128561a6a5e8d2ca4ecbd6493b4f537a6a5f0d) (k 7 15 0x20495514534df5bd5da39ae1f593254b42e48142937928aaacaa28a2cee4b031495bd2f92a8a42c8d3b1d29ab0853435d0b728d11a3ce241451a7d1a4812c68a0a2588d25b7422ecd7baaaabeae28d2045093b1d428df4744ed2fb2a422067a8e8832449f35d1da2a157a2cad892d4f521c48a34ec51966a12469a40cbac90ba6853f5c50ab111b6f9714289f81af52b0d))))
(br 161
(br 106 (k 7 13 0x48c48ed246d345991396cc46d9269193b48d1396ae44686da0649a446da06bb12148ce681a7d7236d172ccbd27d6398d146da465da064996a4f95e09b6da06b91f6931d2d246846d3327d76899672136c94a2289a4299c0d3f4ad543193e27e9b8d92613618d3b45f269793ebb9185da9cb5176b127c9b136df6d830ad25c91b294bd1b476064ecb4a6d670d) (br 102 (k 6 10 0xd69da8c23a9ea35471b13e9f91181a6c55c2737d1b51a23230c68b91d8189b18d3e4a45d4744ab261abb242a49a28ba071316aaa92a418954c51743592c3) (br 134 (k 8 15 0x5844c9949694e2fadaa485093a58924a49121aa65615349b916aa8d04ce45494dcb91f63a0db3451ab94dd6da684ca354d58d14419624f8c32530336c4faed1a85050aec8327d32534ba349225548327d02176819fc8d26d622374747d3d55458531244b196d95921362cc8d5dc0c96aaeb7c8cc336e529523a37d034a91dc289f4746fd1d0a4749fa2af426e3a33a8e29a8d4a57620699204bd2a8db26494aed4719cfeb5) (k 7 13 0x9daec519be5a8b2d1cb535c9f3267a13f3da2af4346aab6a7a2ab1b4de9244572345494f4b9a2853ab644cf461a06369b63f936b9149408ba4da846db456a2848d0da40ae50a12342a8ab95245ab457b1d))))
(br 168
(br 134 (br 63 (k 6 10 0x9f9162537b5ac45a2f3b91851a473b24e96bb08b5d89951c6c4751f9d97d98a7a94b6cc88ca50aaa515554693b4a52a669ab03) (br 49 (br 109 (k 1 1 0xbb) (k 5 15 0x1eca70dc4f61d7657a7eabcec930bb9dd2cb32969dc0cc3)) (br 42 (k 5 10 0x9dd15752d49546d34812765d67a5a99a92c74919b659a06d5) (br 35 (k 4 8 0x4fd3d4c5234a53b0a330d039da7a9fa528d) (br 28 (k 5 6 0x5a53d33c5aae45cac481903918b56193b4c5b62bc912e48ee4d768d) (k 7 15 0x1b64aa644c92a810512d572b499ed516a4eac49d8bb1af75277452569a277314853fb289dd1565ac8db24daa2ab3b29b31486062933b2073f8e92394a348d8af9da9637db61ad7627e2c93f1b2ccc32770348cdb4d83c195aa5a93a594ac933455548ea525899494ad46da06d5468744082896ab95a4cf6a96248d2113ba2aca4ed6a4ad349ba437112ab2d649fc746da06d50c391ca51a2b)))))) (k 7 14 0x68d345d0d1aaa8a5255d0e2d19294b1722eaec9b5a8a113b2513ab942955514851a2b546c745544dd0325818da132a12253145881c94b94c5554f52a52c35e4a9ea3aaac0e7e40e9240ca34f864cf51d8b88d4944693e61c75a2cd05cc8ca6a4b339091d8b93b4bc5b48daaa554d2baa28bb311372526247ae5b613f252549d2c4b981881a6632c94954c566d5))
(br 175
(br 63
(k 7 15 0x7321ab1a6c22c6b26d6b129adae6b5c967e13d8ea828bcfe964963621ac99b84dc756303649ad6c997c0c2d71d142c981cec0352252b1547494a6e5cb3458b560646d4b90aec39a8e21906b188d976d1a0c48976ae9beb19ce76ada96142c9554b52ee06db1154b52548942aa91b52e8e51daf13)
(br 56
(k 6 12 0x44c2e59a4e8b96a96b0327c4e96adb04f52aa4c0d1736e2a4e8c96693b44d036a92f46d4b4ee3a8d)
(br 49
(br 137 (k 2 2 0x51cd7) (br 109 (k 2 2 0x40cbb) (k 6 15 0x10d9495b92827c8394af69b56cbb5066ea58bb476764de2e52d3b0fabc94235aee5f0310337e7640eb6c3)))
(br 42 (k 6 13 0x9ba3e6da631b0e66fced4b115336366fa96a32ec2ed3b8ea3690c0c8a9ab1309f499464c6c6495375052146d2f819039d84092a45c6c5caf55b1ae64c0d8640db636e262368ec0d769b) (br 35 (k 6 12 0x11d9ea42978a5c94b199233cbd1b4dc0c22e073b092cfd1781864c0e76bb236474c99db0c2c4a146d924f976db117649af13) (br 28 (k 6 14 0x11b0e66fced4b44c4e93258c0c4aa6268a8c4a972bb04c61a5ed8c4fac69328e360cf1b28cdf4855b618b391eaa9af255245916b0d05706c4b1a93e2fa54b9819036d9554c6269b) (br 21 (k 7 15 0x58c930362049649c0d3b28c24e0620676c32069daec819bedb0cd2d6062d57a6dc4c1768bad73f484356528aa2f371772f21a8aa5f3b81897a6e9da2f036184fd8c930d1a28d24ab0c9dc0cbb8d890a5f03a58bb40db628eaab3515356268d) (br 14 (k 6 11 0x2ba8c819ac431467313b81a0d131294c636898c99d864c0cd6c327e6fa9681b6c418e651aec2768312ca38d8c96186fa0450b2497b0711819036d90336e269b) (k 8 15 0x24286d8c4fa4ca32221ac4356c964dd4b4bf3660d4b4bc3649c0c06c4b24e06a5aec2f67eb3916204933260626f03adb0cb19865d8409637d10d3592a5db26073b2071313b81a7e2750d6fb6c0e76324c26e2a66a96c1a8c90aee3613b4a515a3aaa489213463a64c6d861738da5e96a3e37d873b56c49d2db61aa86cfc6aa1a8aa23370bad09933b52c9da9a94c6c9ea771d4842e63a1aca15d86ac35932f8194b36c97c0cdf28f1b89a3424c4b06e06399be2b7039d82bc0d4637ca36190327d76898736d8499864f0dc4d9b6899867312a48a3a41b7c32676a5a2e90a5e14f3b4a5318d98689a8c6daed1a0f)))))))))
(br 182
(br 63 (k 6 12 0x90a6c8d8d54589ba23834bc97e6c1b16a934dc0c515111169b81ab6a5aec4c8831cc3a2f8934593f20c7325f034db6ca39af13) (br 56 (k 5 9 0x81b549d226b533440d1336e2a4e8c951d9a2671744cdb40daa1866dad4854563a8d) (br 49 (k 6 14 0x94a6292ab2a6a8227b295654d5066e8b84d94e51aee5f030c9819774b2cca39af131163d881b557733) (br 42 (k 6 11 0x6ac5c6aa1a90a228ec0c22e06c31626a921a693d8ec6c39895458bedb192aaa8f1328250488d3497a363f2f60646d5b619b651e269b) (br 35 (k 5 8 0xcd2ec459335dc0c8db0c4fb6c455ae489b664c4c94a829794151e36619036da269b) (k 8 15 0x5a99b174844559a28fb365d771b1164751533636adb0c5d9114bd1dcb94b23a94c6cbbd991b2eef7032068db6caa8db9891268c4c28aa0cbec6b3aae24c4b2828ea638b9f92950486d1e36474476071bad8a303625927032ccbba58a0a6297c0db64452f51e269b16b5ed5b23a86aee063d88b1ed8624d0d4754721a5c92ac38d903a59732366b56db622e9097a9536cd189897d8d6755c4349fc5cfca0a8f1b1414753f81d6c06cad92c9381d2c81b6c41a8e92c4d362b0b94850d5d835a4ca322c5caee0617268c6d3361888a2d932365f6d915346264fd212f4a32b28893f52d2f2592f0d94d4bf3621c5149c0c9f9418dab6c31314be06db27a92c4d3639))))))
(br 137 (k 2 2 0x911b6c9) (br 109 (k 4 10 0x4ee4aa4a7aa5a42325494f65f034fc6aa1adf) (k 7 15 0x6322d931cca30b1869aa5aacc9f2de4b549494b32d4bd51860d454094e48c349f26e5254532b5e53c857723123519bec356c9194748e422aa51986c3ced2127725192a6cdca2c8e1a4eca3d352928e7f1b10d2d566132428f651c349f2f4aaa932191d2c3266ea297d0ce9f2fa9baec284b192b26762b73721aa6a8b291465d9832ed3733b3f3b919372e54b4f62230ebb27b6326ea5b265f03)))))))))
(br 107
(br 102
(k 7 14 0x26c9297a16d3e4aa1a9f89f1dc9523ad124a98a470d45d464fcaf23e5791ea341c6c4a56e5ea2c3446899f2345e373322e4a9169188ea2f1b4a57a2a25ba332386aec1c6bea191d445234d92923c9b2529d1364191627a656e50c4dadd9250891a6d7a09f51c6c235195193e6b13f92a2291a6d621467b46d4b5c88d1fccf2529916a51a545ca84ada868da46a7a6d7703111525234bcd145d4713)
(br 134
(br 141 (k 5 11 0xa891b3f1254857b2b3514667f472972345c90ac25463a8bcf45464731) (br 129 (k 6 15 0x2faa6a6264c85154fd590d19fc746197a5c962a68c34fd366996ea889b22f169ea622a33f33d77292a234d5198a5323) (br 165 (k 6 13 0x43d377b16eb34c55105ecbc5ecb6e26482dd7a469932f4b53db2897a4296af48d326b20b526ea6599172f4c53da68bd3251f48d3d8b92f4f63ad3) (k 6 15 0x17a4296ab5ab645cbd171a657a1eab8b1a8f2f4b6f625e3fb4d0fb58a296ad330d51ad92f5554512d1748558a3a9494d53c851ed7a5ab4ca7add1925351057cbd2dbdd1d7723))))
(br 138 (k 6 10 0x46d465791ed3142206a34fadc4a60659a6c46c8123d29325a64da5440d2a4fa3497a2e34cc326d1e34519a2941475178da52bd) (br 142 (k 7 13 0x265295b973031664f9a281c8c5b9371b1173455b6985ccf45cca45bc960626c81a869fa2ec328c4c93645aee36524b949469b450391ad434d7292890c0d2346cb94ea1481a2e6888b27c519a6d15aa348da52a289f68a92929128c8af27d72bd) (br 146 (k 7 12 0x102b327a48cda252b748d030309b88a5f21524d1048b4c8b2ed5e17247b4d194b832b4c7f4c93e4a51b52d031029496e8cc8c594daf42f5363252915d2ed0394a3647972bd6993da8a545b93626c7f2dd7a9d) (br 94 (br 162 (k 5 11 0x22c6126d4b2ecbe83e9724ac851f4b68e978b994ab33d) (br 166 (k 4 7 0x1235754b2ec5255b8d93a25652255733d) (k 6 15 0x8ca74a5ae5292ec1951744c5f0ca7d4c4898be89524b9b2aea50529564c94a8b326c2cb521665264a5531121a0a5e8b89bbea256b3d0d330d72948c91836561575114a0992aca167b5d))) (k 5 8 0x5bc9b24689936599734b1369713190a2ea4972bb)))))))
(br 104
(br 142 (br 105 (k 7 14 0x2cc40a9ca128c5fd1128e8a16a8ccbcafa9a8bcb5255c95b9b9378da9456e8a11796a5ea55c95b9ba367d25a94c54518e62d4b710e90ae51b22f3752a345c8a72bca128d6b0d11e5c95d46d4b45546434b94a52e26f4b56d2346d5ebd) (k 8 15 0xa2c648d5445ca6eb715ba58c266a2b1b09125ca15b926244bb8e653926b7518cd294c124dbe16a528a55e9735f5451967c0c1512ea229d3288d154654468a4664a2429d3a8a114d4695f55494b71d59a8a8cd484a35451919a97946b75288d5eb0c13e49d0cc35b4e214a45aeaa34be325bacc968a313b1d4fea51468d9264f92eb514ac109260af43894ab327e8fa36c3a18a312624ca523546b530c2d4e252acea229a3aad48d16653af42e676494b93a97aa55b9454949fa1ea55bccd43632db)) (br 138 (k 7 15 0x254bd418ea488833053edb24d1340c509262bc51912cd21450a95114183a912429428696b4d4a511aa8a6a525ec6d3324cb34f896af522b725aae93e19a71214bd296e25150db28478faa2ced2d4dc47a5a9b942cd25446e8e4893ebda6a5f1922e6d94d4452925419d1ebd17a94a225908123d7a2bd2a83a3929446aad3) (br 134 (k 7 15 0x1374bc91a5f4533b314b498a1e2365aaa93e928c340d9b65090a468327e8a9695134e4b5913eaa8b903f48adc9f1d460d6355cd33aac49b9635546a4a1b69fa3659a7d6b4d0aad0cb5388b55b85c96edb24c4196a4fa8cfe2dcb927e87b0d1a2d5a7290db48d0aa2830d1b41aca2ca1446a325bd14b54968e30cb316e619a6972bcea51451966854952230cd38793ebd) (k 8 15 0x10f25d4b088d2db659a7c8783f9669fa6a5a4b5110a14b55f075511b6699fd19a383f9b519aad354a54424db689a065550f8ca953b2528699a461235292ac11745283a4ad35061468c8fe4ea5455295228793e04b44cc3296af2468ed311e3aa1e48adc5bd674b4b7a46aed3496aa6b7d968f192463fa369f92af443db68189f43d6e388a5a8a3223cc325cdf2bcc294a4a8a192a0c578b10fea52bc9541d545296e2535557a067511b4a4b95b9be4ec5cadc5ca3447973196da7e9a09d4a53e5bd29a3aaa2aaa348cce87b6d3316e8c92333b0c87c4e5acd))))
(br 89
(br 105
(br 94
(br 165 (k 6 12 0x254b9226422896260c94a4a2a92a7a2b9029b8af1ee1abb1455c9452161a92a4423cca4084796f2f45e1ac90b75ca4b1d) (br 93 (k 6 11 0x87d3d6751d3712f61ceac9ace87d0c97b6c21e869b9238f99f631aaa2a6e949194f62f331251f92f25ca52799f03) (br 109 (k 5 8 0x4f136b1a9f2f153a3a268f0c2ae90acbb0621c3c53d6fa9a2ab994f2de871f) (br 181 (k 5 9 0x4b40d13459374724a86a444790286b24a1a471d) (k 7 15 0x48d1343d1d24412353a392364a1e8e895b188f47d0fa1a2610c8f8193d2c4955bc571ad4340f163250f4758bdd91d40d13d5a6c40e42b088540d2215e369226112a89a151540d3621ac9474d624a4dd1c9148c8558d1521e439233344d177b)))))
(br 106 (br 142 (br 76 (k 0 0 0x0) (k 5 15 0x2239b54442d35723ea3292a6c8b2964291691a9c5ba5cc92928caaa92a94c1)) (br 134 (k 6 11 0xaf3250f33c438871f49b33d625a89b10e952d59287cbc26cbb4a90a5c89b22ca75aca429d76254af2d59317) (br 150 (k 6 12 0x1b45d92e9520571094d552a176aa9934b44e4a98a33210a55c9135d28e4194736c5799f2350d774913352d195d99317) (br 38 (k 6 11 0x293252e421e6d92a068ba925cdb45d906a3d151509598af2a49615e54992931324b1214e2294954486da42bb43d734d) (k 8 15 0x11922294db487a065246d28e67954fb2511f13caf33d76aaa8f45131495493ec54486628c92a9496d92a2a6a45955547a2e74a2a82aaa2a496db8d24a2c9255152a8ba06a48b4448a3a53554a92f60d1151ccf4a64a5cd7441a1e465920eb4723e5799ebb2f68312ac943cfa0aab6aa33112b49262a8c942ed2a52c645dae489068a549519192b49038ca8295224a5936b90e9314951906d4a93271224b95245b4d22a554aad744c99f2524b1522a5153792e34fa0743359d4343d51262a8c944792e42c646d892c8d03bf8c220d0fa98c9caa544a95e5391e4ba964dae69a3d))))) (k 8 15 0xc952cbb1032ee226493d2dca6d1481cdc5349e439466da3c87976b952a53250da1646d2e54a8514228c9b23ccf5c9499292514ba6a2292ae49ea328ba4b3752840a6ea545d0b1d14a17664a946d9e8a5968494ea1ecdb41976a53e87d16247902a542a3b1528a9b97247814e7d1b56264a5a7315f3727a8128ea69928f25b298a8bb11ec90e4451a43ea056a95047946873a99e475020e220a1c754847b28c8123d9207533946318f613d0f4394e43d173791ec907b23c3a9c592811761792219c9e1366d99e3e538de8789142ac52b0d)))
(br 91
(k 7 12 0xea92c3c9140cb90b9206c33aa22349331d13e2048195e4aa488f98925455454dc9d8c90f1370304d87946db869134fc48ccc92c0c4364b0f4484f44c92c0d3343c4da5d72bd112206895e89a13c831aca3214793e94221e51a072513a399471d5ca942d8d63d89d9092114a6093adb4361e9f839b6c36d3b92a934b2e44dcfc35ccd2e10687ccd1345892d2cc923a64cbc4fa5e27c844d916b144e06d5)
(br 140
(br 106 (k 7 13 0x204b1254a5325472aaa494943562b396350537908a8ded8758e5f2317b37d5791a7f4315eb1d4ca2a2a45eda19f4745c9fa5f3b968391557a33d3b3312a27645977374cd255894d4950d90c0c4ed2daa89b4ee8e64a1f1304fae497305be44ce64ed138783721c4f94a5392f3b14a4a97a4bc8d76db) (br 78 (k 5 9 0x276c4a9b475ec945ea9b2d10f5ec34609439ea5f1d) (k 8 15 0x3245d9724284932a9e9c5b16259240cbb131caaa69e946c92e69b0d0c986a9b2d4942ca8565662a48a9a1a5cd944dd82d8a55899e898b2ac2c369a2cb613054d968a0a14c18e89ea154d50460c768a1164da766d9928f29b4512497a76304fa44a049da070d8a9651b6908a258983475349127c60922c943d1d92af4a6a624087d1b440ac248af64a1b47d08940a62bd8a93b45d4d9689294ea4d14a8942b94de3aa5)))
(br 77
(br 182
(br 137 (k 3 5 0x28a96af5151bed5) (br 109 (k 4 7 0x43a5a5c7328c5cb7c355bf43) (k 6 15 0xdf2c6bfaceab894cbd114768ea188eb2eb7cbd4322a8ed1ef64bc9337c8f27d6355c06cdf27f06259273f50f170300625a8ea1a9e50d474faed6b1925ed2d53)))
(br 168
(k 5 9 0x4864b4d5f46d1ab5d4f41725a93ad52669240e4b1d032aeccf6a8bb30d6a33d3b0d)
(br 196
(k 6 13 0x4744a96b0d574912f42f4d5379474f91e6fc0c23e06679be87b0d5304dd2a5aaed0f86a4281c8c519bedb1231311d4f5724aaaa2461991f9da549dcdcb98694343)
(br 203
(br 161 (k 5 13 0x10f44e7abd21e52d5727c5cc3ca391a526da0661c345c899a4a6f1d23e4793e6f95ed5) (k 5 15 0x1711cccf27ec71f474af43c0bd33c7ccf27d76aba1e1bd472354cc3086519bedb11e6fc0d13))
(br 210
(br 161 (k 6 9 0x2924ec743229564c345c90d328af27d1f37f062e531a08f6d525aa2a3a192494ed0f868b944e7abd) (br 137 (k 2 2 0x2450f) (br 109 (k 2 2 0x43cdf) (k 6 15 0x23e87a3b4911f4388e2b99e8795f0d058c94952e53786ace0678f93e67aec5de1d4b2bd0fa492f2cfa161d294de432319e6ad4cc30c33390e3798751d3e479bf03))))
(br 217 (k 7 15 0x23f4b21454d5e87dbc51e1ab3947a491d4f4bd0b5b4ea7a1e1f4395f0d9daec3390e3793e479bf030df81aa69fb0c519be35b6c87c4c5d93d5157a12ac930c57af45a987494dcb98689dc35651b47d21b55514bd275aa2e5494de3b43) (br 224 (k 7 13 0x2bc67c3ca314751563a4a6e434d5474a52f67648e96bb30c5bc6b379474f91e6fc0cb78e6519bedb1231325a5a8da4e97a25abd2d4d514735555b8a3e90b24a2d645566e5cca61a2e541555498e89544e7b43) (br 161 (k 6 10 0xbb0aa3250f44e7abd1725a887a53694b4b55e84393e954dd930d10d274715ca6ea4c749fa3e4f95e6f96f59d3b40d76d5) (br 137 (k 2 2 0x2450f) (br 109 (k 4 5 0x16f16f5c9cca311f5c8d6df) (k 6 15 0x11d23b495744a96b0d2f42529da8b252c2952e45dcde1ab393790833a1f1f51c5a93a7103f4bd0f5d91f60e9655a4c8c679ab531bec328e4386b3791e4f9be34234a7d875bd7703)))))))))))
(br 56 (br 138 (k 0 0 0x0) (br 106 (br 182 (k 5 7 0x274bb4750d12981d0c4c50da596725cdfa1b6d13) (br 189 (k 5 8 0x1b647a064ac346da071d2744a8db40e1a27d7343) (k 7 15 0x1215c49522e40a461a4956da070d13b4fe1a40e4b1d24a4aa7496a92b2a8aaa949554da3e8b9c682552f5dad69dc8cdb40e1a434c13246dae63a4ed0c48d0386aaaa2a3a4e8398d24395f0d0db86e34949f486d55452466dd34a4c749da1e5c25464963432d61a435724764b89))) (br 142 (k 5 8 0x4ea84890ea40b0ab92a3494945a9036188126576679930d17650db76d) (k 6 15 0x4f4a6972162bb4a94d5ac34909b6a481c9266d90e992046da06c90871f576b110364ad48795e6fb0cb98690a1730d3053b43)))) (br 106 (k 5 11 0x4aa623d972af17b5bd76aba977762ca4aab3344c4750f919933b12edb) (k 6 15 0x43c4c9625e9925c887aecbd58d579d91f37db661c346190d5157a9d1292c52a2c286a525cdd445155371945ca1b8516186a625cd95455ecb45c90d4f4a2ae57b1d)))))))
(br 80
(br 92 (br 102 (k 5 7 0x119136a18afad63a815348ea9a4aa3453529928cab1) (br 134 (k 6 10 0x288e2109d4850c340ceb2921eb11b6588e22044dca4b14286d90fa129b89204b1a2a34215624085534c8d94a5410a524298917729a68a8a7a2eac4d463a7149502b5) (k 6 15 0x204fa28b6d2140c215b681a4a10f030bca335d615415269a9db6c46903171032152c749506d93e8bd449ed0ca4a2e4a642d326e3ab5))) (br 102 (k 6 12 0x11311764a522bd32529624f89531d44a89498ea2a8d05527d92588ba52881a931d468650d41695e46a54c74308bb250f61976be8af5289f4350f58a3b19) (k 7 15 0x10345c8b36c5b9a61b6d30995d9827f132b78ea946195e2bcb752a3495121495491a65baf2a4a4a818e962b50c3132bb2c4ca29a4caeccf2dcaf2c68a2ec699065da1ec321d0a2ec8107d0be711547f235769912228c5534d1923586c90bb28d32af1924593eb14a8215251963a64842c0d1ac32bd3a10b1d2eccf2c56b0d16e5d9a65a845976d3283198193e1928eb4e2f15)))
(br 77
(br 92
(br 134 (br 142 (k 6 15 0x3ab5413e71084413aad44f8da892149d2e2428712150e108628d2f4610b4d45aa28a325e91a8106d6a93a928712146fb55b651a441e5aa4e97a1d51a29a753556b21) (k 7 13 0x335915f52d2d4b8a52c48db109716252936ce248a3437db62356a4e99a5124a38a04a692d5352aa2892c4887c648d4292192af43891a2349259551c4b0a5ea9a4e85ddd589534bd2768a2352d4a97d92ac44dd1f4ed25a384fade0651d039193b485234bd252528ca4a96a968fb7db625291b1a91699035ac4963667d1d4d4a53b037c19a64896a53c8d76d5)) (br 129 (k 6 9 0x2144927c21511528914857b1d2d44a9764f96a614b58eb34478b727d7a2877923c2ee5f6d4663ad5176478b390a4e94a47d463b25) (br 109 (k 7 15 0x7352c856a96a2157ad30ff3f1aadf2c6495be398b12946f47cdf5194769a0c1cd4b37daa5a841a8d9b7111e3f8ceab8a690ea52148d2f4a590ab56982d519a18838f9fe7e1996a93b4313da1d2dbf1d08e91ad337daa07a3090ad319ca35ea4429906498530a53fa0dbe39a7c4954a4a87f24492a154b5e83add525102956688eb354b2156b0f) (k 7 14 0x8e91ad5494cd19a34cc346d0635466d1cb24b6e234cc33392221491a53252961e10aa5a8cd346ccd1a7218eaf41a68da534737ca5a3692aedaa4e99a5a825cce3d90ad328ca38ce87abd7a9511b5e92a5dcfc4f52519a47c74bd8da469f))))
(br 134 (br 88 (k 6 14 0xca919c4990d5251a6d5132bd2344696a3e96e6a902c903d388e63fa544aa4439a7e818fe40ce24aa7c6996f0f) (br 94 (k 6 14 0x11d43cc91326a90aa2a53710812dd760ca811f499154952dcb56493f61171518d65114748e3616e51c8d76324bb20c9f81986325b7210b7224993546228c6b36ca21b6a6d0cc331) (br 90 (k 5 9 0x27d768d0ee4f90e19495188a290b244f97644b546a85d93a712251a909931d) (br 87 (k 2 3 0x45aecd3) (k 6 15 0x4fc8c274a902bb1469d12a43b54d333c1aa955d93acd22a1c481484a3097234e2909466faec914a8df3e840922954bd2121daa2559a4eb2424a9d6481c4aa0aa2a42a649d669aab7))))) (k 8 15 0x98e8d8f2e2b09637b2268b0b7649863352587d4c1925dc6c98c4d235e88d9769522d9a1194c6468daec4aa62c96a845c6d134be4a8ec8420c938da8610a3d946bd61cfc33495324cf2d439a76bb0c641af6362f6469f0feaa9a65b9be4fc40a6f2f1027f5d85a962cd2f4814f8a52349d12192ad44853192af44697b15649220e2aa8fb250bd8da4a894663b0307f53d7a8f8de6986f5b9866f8951c47d264bd0a340c975ea04d5275924946aa25198e92208b5ab54df324812dd3edb)))
(br 74
(br 92
(br 105 (k 6 11 0x2c41268e20e7a8792992af41f52d12d8b90ea55d91e2ec7b4b8bb25d4b296bd45d5ed511e2ed1b4b45da1e8d589470d102b5) (br 70 (k 5 10 0x535aa869115a962bb44c5aa2211f4fb558258b6cc30812470d335765a97aaf) (br 140 (k 6 10 0xb2a149eaf45d97a96d34a517a47c94cd14725a8124d23295760e4650723da7ca56da26d5018441a6aedab41) (br 97 (k 2 2 0x2f511) (k 6 15 0x28c7b07520c20c539d8e643a7cfedb12d494a1d34504153fa4a3c9f56d545aa2a99a2c61a23e86a82815aaec45d0d494cd5d946af)))))
(br 79
(k 5 9 0x8685b8cabe154910e68196e861c4f25a86346aec93)
(br 135
(k 6 13 0x1aabb2d4c333429e43c8c29cee86192a69634312e8d19258a5b1961916498634a5a70d10d494a561a673f119235761fcf689916bd)
(br 72
(k 4 9 0x24ac36495e58c34c10438e30d5d96260b5515)
(br 163 (k 7 15 0x8da8c7344d0324c4c4b186a4281b0cd303f2646390aba0e69db5537a4a7e1ab194c47d5e93150e0618638b269d99b4317b195461abb0976d94640d86698bc0cd762ee062ecbd294f689886a2a631eca53990311a57aed86498db40da63d0639091f1f57a3561a4b1a65bc9350d866097a21b1957c334c62d5b681d0d5134d7659) (br 170 (br 44 (k 5 12 0x2f69f916bb44c93334b5494334a55d96adb40c232a6a4b616c59160431485930d) (k 7 15 0x19a6fb6d3f40c4ed29496c2c8b0218a4258c34336e2246cd4964233515aea9236d419fa064ed4d4a591605511bb91c846186aec47d9240c48e1a81aee5288a82132f6c795d5edb6a9a929fa0647850d332336cb0a4258b261a2f0909b69db564652a9a40cdb94a823d0cdb89625ed8f22e4236ebaa9941a4a7e2469db261a4b)) (br 177 (k 7 13 0x2f59a39982a340c237432361a9e851c34739694a8ab0c932b6d31034869a889ab512beb983b1214fdaa8adce6234d51c5929514a4cb466a373d37e864fd2146e3e4bcd5325595346dca49fcecadc8e1abb) (br 184 (k 6 12 0x8cb34bd3545ec541fd1940a369096a49962619a91466ae4da70d16a66a2a27694d0cd39892d45632129d488dc999a9dd0c6497a6ac64a69ab5134e1abb) (br 191 (k 5 8 0x1aa3561b511875f08fc8d1b5da071911598a3e326d4a4a51b261a324d5504b2d3) (br 198 (k 6 14 0x9dcc498844929ab512f5414843992661ac4c106694a6ad0c8d34d1930a82a892329f039094940d0d4c5213894346582bb) (k 7 15 0x86a65293546aa95591aaac9047110d4f5192fa7692a045ea06c12be92c445353d6693a5293d5e9aa8a8d39286ad0d318c8466eab4cc4234d35b525b0b028ca04b1868a1abea6d84312c4a194bb6cc466a773d146819fd252caa6963192a68ba06d3cd9154ed3d2770d4652534c88b3e2fa4640cfe9d93b445be50d514ed199fea76ec9)))))))))))
(br 71
(br 92
(br 79 (k 5 11 0x5350d5b47c354752952581a0c2951f6d96b1b125a9ab629c3d331aa4e94a5aa3699a4ca3) (br 135 (k 5 8 0xa9a76c34347724c23a92adcc352922226b72353adb) (k 7 15 0x21a66c6c61cecdb10a17a46a161a9699a2051192840af54a12681962db6a8d517aa54971a83081b0c9336cb74e84654318cd3a3af4cd2d5460bd9289a5aa07475295e750579d5452d4d586881b546ac3451b3507710a55190349897c0c5a94a51c6c5aa1a5eced862f5a61beb1a06319a6a730c931865ba7452a1a4e99aa36dc74434355ea3a42a4a04090ed353b6daa91)))
(br 79 (k 4 11 0x52c657a449823896a46aa267d6f03) (br 135 (k 4 6 0x8186b0cd322c8d8f6bd) (br 72 (k 1 1 0xd5) (br 100 (k 4 8 0x1a70d132928fa529aa4eb6c295b6bd) (br 142 (k 5 7 0x45c0c932362dd191ae06c323286b4c529215057adb) (br 170 (k 3 6 0xcd589864eb6d03) (br 184 (k 5 7 0x36d1b1cc669ab191c4214c35e93210a94ac499669ab0d) (k 7 15 0xcd22a9693a669ab191c423246af47134cb730db6336373117b251b649a06679866989daf440d7aa333d1b1ccb72bcc3a3c344557a66885454cd8c9aa2f64a214d5868e3a921a459a62c4d330cb76da0688a2f9b1155e8b10f2bd8693a929aa4954b8d)))))))))
(br 68
(br 83
(br 105 (k 4 8 0x115097a4abb245b6d5043aed556a90648ab30d) (br 91 (k 6 11 0x186a52352d2066d8db5291a1651f8eb3466c545da1eb50bb20d1b1068b6da2649b543348d4c9ab0d03b204d5434795d8bb4750f2d48312d168983fa0c4f22c6aa3686aedb6bd) (br 140 (br 106 (k 5 15 0x5d9bf0d205723690a5292edb22c475b697af4c124d13) (k 4 7 0x1410baa698242a4abd11aa5)) (br 70 (k 6 12 0x65454b52951108ab6c811722e90f0d5da2649b544c48144daabd121a68ba518c2408e24ca231d17b0f0a55da064199e5e9269f) (br 56 (k 4 7 0xcd454850db33e3a87ad4176b56d91649a26d5) (br 42 (k 4 12 0x36c8722cfe89b549d0fe5c94acd33cb5304c3) (k 6 15 0xcd1766693a5e98289926d50bda199a5a84289f45daa5a99a354852d61b435d8dbb6916898bd2d606518a52bd0d2d452b346da5e4599a5ab56a27f)))))))
(k 7 12 0x2428890292a9452cb445d031b451926db8ea5ab514d2051d6da0649892b6c8324d034f92ed511f8e8318f641a069f6ab3425da66189d21c8d245b6bd09f2d51a2d5254097a048ced254c5b649a7cd32d5ab0d))
(br 92
(br 134
(br 106 (k 7 13 0x1475ac235194fc8d3b1225892ed31762d8f64f8b134e369312152d3e698bb1ccb734c9124d625ac0c4a5316256d4b4498ff432468d27696c653e69881a7c8d2156e4c442922df1510c638ced1a3d93e43aec21d7641a3ad324d4edb) (br 90 (k 6 15 0x277510753890b430852bc9d388928875195e539264b9875157d021c43557e431d1465db4c36ce25449229d0a98a3490a52698db27d1b4d) (k 7 14 0x2dd0648a8caf27c1c53e58a3416e8cac4afba9024391d38b3461a06c4a7429c915e8b717c3890248962a724c6997697468712c53a8509f2057a489264682457aa31228d24d0a624854e9545353e5794e2ec715c47558898a4258d35895e8a327d89234812a84097aa728c418ea235225d85da36e2b14294d2f58910ab14ed145a53a5e9a6bea5b25)))
(br 94
(br 79 (k 4 6 0x46c2993d4752541c0c8d) (br 97 (k 4 8 0x1aa3e92c64471545194a4bb4c8d) (br 109 (br 83 (k 3 5 0x1794c49dd0d1f2431d) (br 70 (k 0 0 0x0) (k 5 15 0xdf25a9e94aa290a6fd8d064863aa343c10aa2d8d06b11218ea1c51a443fa3a4896e9d))) (k 5 11 0x29ccf10346c7f418ce4890346e3aa32962bb5b6051b52d465891a5291d19c5f0ed5b20d2ed3))))
(br 129 (k 7 12 0x445791f5452f23ea141f5519e8b3b0692bc86a2dc8d2ca942eca7a193d5251a29da6b51464e93e2d5678eb344648d165765b92152c8cc753e5b5620fabb37cd30d52ed50b53357648a3a334a8c7491b3a6325) (br 79 (k 7 13 0x50d3b4fc6311a9094a9ea4a66ccc90a4b230df1ec8611829d1a430cd761763f9bf4354ca61f51f08c5f0b25d94ce6db15d37cfe0df3e8b27f47ce66087f4693a1aa2e93a8d2dc9f9fd2566a0c6aa3a5a9191fc736da46930db48cbb545192325bc754a1d59a17699a366691c7723b6d57d6aa3) (br 139 (k 6 12 0x235516da3236847232c140a94276bb14351b6cc313da1b168fb4e3ab513b5d891998bb918af8da260fe418c242aec5355d4b576a514f1d176912c5b6d508525caf0a36da9d76cd) (br 109 (k 7 15 0xd343d5125ab7464a18833f94e5b89329c43b4ca4a4b512de28e7e879a66194e49c64b75286090290a951b1d06f21d460733fa8d264693a14c931eca310e5291abb53ad418c75475265a88334d0e0a29d90ebb4692229a96a4418cd320d0e23e87489271d07f2d4a52150e21d22534874ed2d46aed4e5352d2948d14b13d1b4890aa75bb544094347c7d4288328d0e2ed1d4688729d3acd) (k 5 8 0xa58d348e3ab54944b51d698a38eb2d99a268db54cd)))))))
(br 134 (k 8 15 0x335235e99e5ba0c4957a3bb249107da190e6694521490c642c902b75e86aaf4648a287264af4694311651adc4394629a356a264a321522bb24ca1aa2286a8aec695a8814648d146b5648b54659a4e88327c9158842c644c6767f27643a3428c63afa868cb2443a321f51abb4757a28c9117a669322f922bb5bb6c58885554c9ad545a18516fe97a7f3b0f64997c735b84290290af45e99a48992b18c82152558b349da8c0c0ee9932a8a204598a8591c4db1b665515254e96205ba331d409069d11a994299a0b242a2a8d1628a89b195eb0c878871aa2a9465ba3432a4a26a444c4912c5aa5ba4a7d648469c42c87a4a6a2814842d8e65b92651b248dc3c4688543aed6ad3) (br 140 (br 56 (k 4 8 0x6aa1ecd0db45daac94744fb04911aa9d) (br 50 (k 5 11 0x182d51aacd0bb9ea5a6a93b51e4abd06d28db681a2e5eb250f17a66c74911869d) (br 38 (k 5 13 0xa690a4692260993154b525474cd19a5ea742f64266891aec53324cd0b28eaf4b16da2636da6d5) (br 32 (k 5 12 0x5167a8e8598aa4a6aaf4cd32458b04910555e9aa9d) (k 8 15 0x36c21545456362f31527b4540af45ecb44846b5ea9a58992aac951d0c92f63646d25588e6cd19a2ab23908419f4468facd324bd2c5b68992617664962db69b5449485518bd61a7413e7d1028dc957a96a3a1772144cdb182852c46da2658af5aa16e2a8c2a524292962649f59a474cd3553a1123a24a5290a8124aa1c6d7a46858c6c73668cd4e921334669925e962db44c295b6d36a87428a2ecc98aaf452a2acd8d8e62ed1324cd36a8d52453a29))))) (k 8 15 0x4f8912dcb16db553d0db27dab150db45daacd09f5295f16d5d96e5ab6c4857664c5c20db649a7daa16e2ca8edb44c5b93f155e96d10a6a8d5a1abf4d11a5b97b15668739691513b5d9b6498bb27c4fa7e8381a26b70bb8e831aed1316edb28e8ea8d7a2748d2f59b430bd2d553325293349d6d92689d7c46d378e85dc5e2ad39e9f420c9f6d8a31cd76898275b64fa0671a88db4850324281a26518bb27c9d475b6499f56e2ecdb40da725))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, false), (110, false), (132, true), (108, true)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1.main
