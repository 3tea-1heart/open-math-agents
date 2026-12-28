import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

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
    ClosedState 116 238 (0x400081004000000000000000000000000, 0x4835c768200000000000000000000000000) ∧
    ClosedState 116 238 (0x400080044000000000000000000000000, 0x4835c769200000000000000000000000000) ∧
    ClosedState 116 238 (0x400080004000000000000000000000000, 0x4835c769240000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 147
(br 96
(br 93
(br 125 (k 6 9 0x3324d190da6ea9b211dc19d2624cb0cae868da7c4868641cfc3b9062ad271713e2e5264a9324889335499b5a5eb3) (br 139 (k 4 7 0x2fe4ab0d0c59c6450cb3928af6ecacd7) (br 76 (k 4 9 0x831cd338fb6ca9922b34848e8558fcacd7) (br 153 (k 5 10 0x1b4dd474484db2ce3ea18773544747caf3fe565311f4f9b6599bc8f8d6a197e2fe569a90661) (k 6 15 0x14324cbf4f9072b102a989f2fe56b34d4a69bb2114adb13e6d9375986c9092a598a42869f0fcbf958dd90a6a3713e6d87b25c93599bc54d632569fd0d3e61)))))
(br 109
(br 75
(k 4 6 0x7d906a53fc8714f57cbf13)
(br 99
(k 5 8 0x2fc6f45d3317ea989d5c94b25055d3511496671f1634f95641bec95893a7ade8f97f13)
(br 63
(k 6 13 0xa19acfb47cab58c34922831f67323f1321c0e69f245f689a4c958e6b197f17d1f89adc439638e922bf)
(br 141 (k 4 5 0x4ad194dc2fea71f23f13) (br 39 (k 5 10 0x245f63ba4c832fcb713a4c89948acd1311f5593e2649d5996e73) (br 33 (k 5 11 0x43a646f256a1a3e21c91599069f24c2963e68a3289adcab089926734387348afc8f9268c9f6ff) (br 27 (k 6 9 0x21d66499079344c7fa6a378b72fc538fccc2fe327da27630bf92a322fcb37d84890eb322292cce3e126bf47e2673) (br 21 (k 6 13 0x494e79399a7d5350c1cd434f9ec4c94a438e6ab14ab70fb465222449943acc27c6f33a4c21c935fa3f13) (br 15 (k 5 11 0x15733122b3157130de9304c8fade858872fcab2dd57998b3c19262fd5f0fd1f89aa673) (br 9 (k 5 9 0x932dca52ac9f2276323e9aaba2a8646113e2457e5b895a54912ac9959a2673) (k 7 15 0x13248acc4f9fe37a6a9318513048a7c6f2fc66438a621d135589f2ac9d264915986f49ccc2ccb72aca58c9f689d8c4acbf9286f586320ed2b21cab07914d2a5593a4c922b3256bf20cc9ad63cd4e3e2669f20c932fc4e91248acdf6126bf17f7747e2673)))))))))))
(br 125
(br 89 (br 87 (k 4 5 0x2aa95a4c3dafe158a69f) (k 6 15 0x4de56aea2e9089d24d72674bc5ca5e43093266d6298f69793c45d264c9a26944c4c9265f8974f89e911474ce569792268a2673172c7)) (br 99 (k 5 9 0x2fcaf14aab057b2690c94f6abccd131424e92e48a264c8af1d4791542aa84992755683) (br 85 (k 5 13 0x1ecff46d9351d43398973fcaf999069f1273f12b5295e89b4414b619ca563b93f17) (k 6 15 0x4ac833752a8b895aaa9368abc0a74b5ec4dcffa5af68db4637abd261fc1b56d47b1a661ae7b344e61cc37a6eaf46d1f41a7c3393e1213da7caf344e6bf))))
(br 89
(br 137 (k 5 8 0x9ca564ae2e4522e95a6424b359ca7a8b8672fc972be56b513243922d1) (br 133 (k 6 10 0x2447092251c90cacda5054796836cb6724e95d5a4e14e63b2512243a6edd282264d1b09aa4764b1f) (k 7 15 0x9092154cab50d5b9c94ba3a3b254dcd12d6ad9571911d558c73dc7c4f91e4492a2796a2dd3a0b93389f29c944fc5cd12652213a479566718e913486b09f23e4a5b8deb912d2e264b70d655ae4e645c9ea5a8ec945a93263c7c2646f23e4a8f9cdc21724091e25a4c7b17f5c8e6a9a6e9f102d557cac92a324763e0d6730d6911569b8dc4331c972be573b)))
(br 133 (br 65 (br 75 (k 0 0 0x0) (br 57 (k 2 2 0x2569f) (k 5 15 0x57a7e27aacb72fc91959ae89b4457c5c9527d1b))) (k 6 14 0x4cc7344c33917264b0b465615e31d565b88f53cb725ca72b2575b2b2a0a3a9ccdc5f15ebf0ce4bb5e4a4d5294e62693)) (br 141 (k 5 10 0x992d4d112595aa657a7e8c88f2bcff44da213b2534499639254ae2eab) (br 85 (k 7 15 0x1d48354c4ec94992731716fa38d6d11ba4cca79cc8347cbf23d3e25d1f2fcb21848fad4ff294da0831fd3eb91a4e1294ee8985092e5293b252658e2be2e25c8f2d4a111e8fa94ada6eff17e57c4da32b) (k 4 7 0x996392a68cac639ac7b))))))))
(br 106
(br 137
(k 5 8 0x2fd2b2ac5b45c5b956890e288a5a22e6724b2b4e8a791f2b3c87563886d1d394ad5eb3)
(br 89
(br 125 (k 6 13 0x12d465172724f82b4bc7b27d3625c4d926792a572810823497221282311254be82949445b5594096d188e6348bb1d49f28d447115643912498674e93927d2e2644c8569f4bd76e1) (br 134 (k 5 11 0x2564f976952f489025eee39c955d9592b2f5766d9bc95a166dc5c8e93e5a521545c24853699) (br 140 (k 5 12 0x4954151c2f6a690ccc282b09f4693864aada6e2f5728ecac5d86d5492edb) (k 7 15 0x1412a6a0a432522292a87334f51705d96f3b177534ce3ec592513697ad89f25e9ea19259eb6c4e52192c2c4957f50d765498e57cdc3852aad8e25054f4cd721b51f6c2e15a4408da5ece45110270d04ae97a4ec844ec464b2b))))
(br 159 (k 6 12 0x3f92edb3ec4864a4ca2e7daec549364c97e5b8504a14dc94998d9566da1616138686bb2acdb7da4c26e368594325db625d2753) (br 75 (k 5 10 0xbb0bb959367d9b619d0c6d9f6a19cc8f91f331f693) (br 173 (k 5 9 0x11b45c92a2e7d976db176859566d8bb9598e932566da16559251f49949d4c5d9f733) (br 187 (k 6 10 0x4947d3ed171763fa2e89054d3521a19cd730db2ae9b530bb44ccc8f8db23ebb3ec7d9ce86b987dd36667b) (k 7 15 0x17aaec94889c3191f6929330d0a0a5471369173ecdb13e54a428b9b6bba18db2aea618e90c950d264fb4991f3ee660e2db435172a4389b4874d1436da66859f65d94446d0b86836c34a1ac75d2a53331d2145e9a5f24aae8998683fb6caf2ac8baecfb1b67d9cc8da167da4c7dcce9a7b)))))))
(br 91
(br 89 (k 8 15 0xbe41a26811366515cb907b27c9b3e95b0f52f2ac934c87b2049b378bf61a7410ea219483634ce9685d2244e52595aba6da5e7d0a24f8b227d026f11ec30bd4850d1ea5e55a653a7312b4c8adc7d0d1729bab7193769a242b1cad4b257434ecc342ec256d3f27f1d2b68e8b77f1874b42fa7a7e47cae4a44e5e792764da9ea59254651f999196da161b69120d39899251723993a47d84ab1a24c9870d2338b95a5c3d8d655896d3c4f57c96a231f4fe564ad2f9d96b4e52f8996f4b5394fe16c7) (br 97 (k 6 12 0x9c9af3f051236225c542908a170cac5f9ae4f037a5ebb10c4f1cd424c9dc509224684899d36335320ac958ee9fd8d2f5288f44d2ed1092a371f5da7e4dd4a5a8a54c93a4d92edb) (br 109 (br 137 (k 4 6 0x13655ab68929e8fa944189697c4fa7abe97) (br 177 (k 4 6 0x11b50d331064d97e39a6719) (k 6 15 0x3446b26cbf049686bb9fb5647d0d9685dd0ea2296365451bd1a0c218cc29f1f0bf17c9b688df0d41e4c5d89290c5b52c94a1abba194c4b9cc1bc5f9b85b2acbb1cc538f97f33))) (k 8 15 0x5d82661a6897aaba18bb56ec61cc3995d1f31cbb58d5b4d8c728eaf0ab50cc792932bb419371dcd70896896a4c92eab49cac4963ea1857a3e4797eab958bb49ccc68a821e4c72bc6895e63aac4ca6a86aed064344caf49594ad14d4bb3984dc9456d4d92c34c71f4990da44b45271b1ba15f2b4fc9f418bbd1b261725f90d35e6f934991fb18bf99c2c56e565e9a21332b2f4294bf95b4556136754ac85a44836389912ed131d2713))))
(br 71
(br 141 (k 6 14 0x18e2a4792d4af5594c112529ba43aaca66b22e7b12b558f7131cd0b20c2a51727d120daab31c7b42e9a52a4c4ac7713e1a2bcdd2952a56ca55e839a95a2c3) (k 8 15 0x19352c7f51e86225264182b25c732bc1b13ac3a9696d1cd5a9609543c998eb4a4c40922689c35b59c942995ea5ac6ad9264182be86b4aee39ab7a92eec18ae49ad2adc95671115eb18f2242c892268aa32525655c4492cbd660af19e4a8cacd27331666b95614195956b317a9b282ada4e4a26eae21b252f517a18a5a56b3166409522658e48a6c8ba5659aae220ea9b1ec59aac9135e5f1317a1572b47456d7a4856625d2a9d073a1a675109356ce195a732d2a659a969d8a52cd694f533958b39c8bd8eabe4a2d6add0d4b4ed139785a8ef0d09b48a4a95acc95a542be4a66b4622c313a242b3284d72acb0b22bcad29ca832d1664da7418e93a69064b8bd31d36bb89559abe4b0b))
(br 76
(br 141
(k 7 13 0x23f831564d9766dd0c5d9b6932568b8fa7f89d21d0b9f89f45cc736d0d2a69a899ec2f49f5d8869fc4f16d56508e6668ab30cbd4e866a049b2556a890d145ca9255566b83f922d12a5264391f45cdb2f4a95d879256a935cbb4e4734d98ea50ff1cd564d9ae2acbd5f986dd)
(br 151
(k 5 12 0x10d598e6a1986434c75f9aebb4f5331398695268a2e27ebb4e642fb1516e8de4d98f13)
(br 136
(k 7 11 0x14320c731254894ab31ae931ba31d669b12595a72489aea5b0c4b4d725a9fc94cd95aec2ecab25c30d2e39976b3868bb5564a2ed2b8fb6c929a26ecccd299a3356a2a854ce45994a9135e5a21b3951d5535d17a883f85e8131c912a53b13)
(br 161
(k 6 11 0x14d29b6d5744761aa9ade9bd45790b58690d2aafa9b8f24853b59040aecd7556a36914d376a6b7a6f4127e56c7da573f5dc8624541484b3295364ad5b4dec22cc9f2f5bb39)
(br 166 (k 6 10 0xcd68999336424aaac9faa3372a699b1c90a749f93a5aa42b48fb4dd5b54ea30d1520aaa186a4339) (br 171 (k 5 7 0x86d6c89aee9706f899aea5374b486f53d4a546b61569d2f55130dbb25) (br 176 (br 146 (br 61 (k 4 10 0x8724576b30bc7324c488ce3993a7d25cc3) (br 31 (k 4 4 0x5dd4ca99ba7314a4b9bac3) (k 7 15 0x9737456c9540a6e5595b5dcddc18dd398b32ad7b2ec73b9873a995342d5b4987f1babf6199c7dae6499554e58b21d6661e4c2aca8e0c21d679312ec99ba7324cce4ad5b52d3b42ee647d877f095acc9354f0e56d4b1673b54cc336e7e4ac68cc3576fe95aecd72bb39968fb56d53246a253))) (k 4 7 0xc2ab690bec33459a452e2cc930d4dcdd)) (br 181 (k 6 13 0xf3994b49d28ead86bbee7e9ea67512a295e05795a44fd8eb79569b93b4112b9fc8445d534ad024acd7376ba44d3d4dd2b375525057a9095d634cd474711664ba449f9b66392e6ea852186ce4ff) (k 8 15 0x4b5214fd6950489a562852186ce4ff2a2ad9516ea7e4353fb48a9ade5593a67a093f908fb35d2b375132b69f95bc69374ad13bb8a14d9ba6717e63ab617e6731cd2559ae170e1ada6e898a56e8ac1366e99d0636d86a9a662fcc7898fc96a7e21b252575b44c52b74ce539ce9ca9a5ab6ab25674ac6b02564794b6f2b4933a892b35e422ad7d2d30d27ec72992117a63921d28e46ea26872844864a89a564fd516394e7393282bc941c394156d79969414ea7eb488bc4ea213ab34fe4221a43642fb26e86c2c6d98e86a2f1310d92aab3b26e86cae737f)))))))))
(br 136
(br 51
(br 61 (k 6 15 0x15b47d3e52acc13b250df0d1d5666ba4c9b3fcab12b59952c31665f90d9589f2fd43929838fb6c3e8db61a2f1b23e9288fadab93fe57330ab4a461a4b0d5998b46e562ccc335cab8b8b325db713) (k 6 11 0x8fd4c4b4f8dd2cce155cac15e4e8deb395a4c55927130d6558ab234cd95b0c559271b09f2456644d2edb))
(br 46 (k 6 11 0x172494cd1d656ab0b555c6c496569c9aec309f369124bb6c9ca562993e97acc578b58d8e649a66254b52bca9618ab898b1a7c8d2a4976d84f94aaf5988327d3a7b) (br 41 (k 6 14 0x2b62bcc74fd5b374979592b546668daac579725496ac336c49475126b5986af95a666dacc8b96620caf1cc9326cc30b91947331d5eb395935434c7257178d8a1a7cb36d8b336e6636e267b) (br 36 (k 6 14 0x15e558bf4d186899b69706961ddc61cfcdd0ea4fa5eb302ccac8335d860dd57a3f2b1cd5b59857cad761863986eabd668fcae961765fc351947cb36d925466661b6c31f5178d9175dcdb2ce267b) (br 31 (k 5 11 0x6ba56c346c55c4c5fb6c6d956399432fcd747cdb49454ab68fcad8636e6636e267b) (br 26 (k 6 10 0x9f688c2ab12edb24ac3061a5cafa1a5eb316a2d4736d95615f2b598b399859c34ab5bd29898b51b7178d89fade57c95867b) (br 21 (k 6 10 0x37427d2e6395e97acc5a857c9475598b352ccd618b558cc31ccb36d9172d4c38d8db2ce26276667b) (k 7 15 0xc336c2ae564e52b35d86346266dd0c5a8512bccd619bb1b2268dcbc6b9ba9299a4951958db636e9616a75034a32af59936558b36dc9455b3492a3ec395895c6525998b52a2c31bb178d8559872b12f1736c57ace267b))))))))
(k 7 15 0x14a9fa7ca92f57b136579765ac345dc5c5fb6c6b8af60d0b2ec9fd0cdb928db3e90b36e2e2acd72bdf68326abd8959593f47d195eca0cad521773f176771769a95f2b86951505592962e47c7f2fdb6c315b5f9434d82c9b6a1c965630d258c8bf27c0be9d9f94aa6abdf69305fa54bd95895d34bd4f87da7cdd868bf6d9cc57caf959b713)))))))
(br 141
(br 156
(br 157
(k 6 13 0x13f53453986998a53053f92d9d5517ea6d248b9525f93661b744d97e6188354cc38cb5c52a82929ae8b9822a5176ed0ca3aa25ce7e5e69b0d0c3868bf6d8c336e2e9fc1c529ba5fa5e60a0f13)
(br 137
(k 7 14 0x30efe892bcbf15b44dbc56e6aa995b95a1a5e98f2f0c344adf774dc59efe9b8bdb795e31ca92f65ea508f2658e2bc8b5bcbf4be1a4ccfb265525057add2ce4be5631e6a5bcb72fdb6c115230d7a0bda9a56bf23db707)
(br 142 (k 7 13 0x484bd3042f62e909214f6924f686dd06ec5e926d98e4fcdd2957b252a26eda92fd734f49eb6abed467eb486b9ee9a244b7285216e89ea9abeaf3512f32144c342f5214350b36e864951729cdb499434857b59cdb3983d14cd721a5ed6d8707) (br 112 (k 6 14 0x3ed41495771767d91630aa993f45cf58d3352d40cac0f69f7da4b352569fd244951941d9acea9b2130ab1aee495779fa0e61c5c3064ac7) (br 172 (br 107 (k 5 8 0x13718283d4c839cc929f64da6a831078ba569aa422ed7b4321a908b7c35214d5162957ac3) (br 102 (k 6 10 0x2dea3cfd4d56c36aa2389024de42b0c1c4fade4dcbf26d2b9f93f3692b4dd5156d1245c90b0e0f0d26a52a4254cc34ce0f25) (br 87 (k 4 6 0x29afb4944097b073045361a7da0ec3) (k 6 15 0x125046a7d6f57d3f5dc1c5595263bec548b71ed6f57c4f23cbf17e9aa966d1765397e1a56e4a17a9119ca92ed7783b0c8383f91e5fc3486cd521132a92f5869b24230e0e494c7959f6a5)))) (br 107 (k 8 15 0x10b30d6310b26d632989f22f63419212f586a517a494b55589f30df645d0d5dae4a193e45d0d27ec6cd2a64c9875ad362e52155a162f5216189abecbd5ac55a171721ac3b1ef455833a6cfb2acbba98bd45d0b3ecbba19074bce641c45cfd2f61ecc11e39aaea641a864fd3645e165bd7f6192b4349930cbd5ac95c5c8bcbec7a915b5cd06306a6304a0a2e7d98c8697a732829ba2e83b190d20ebd61e7c8b95b839822573f2955b30461c1eef9515b41907a996f17d7f2573f6188896edd186a522e61a1b07306c781) (k 6 9 0x36cbd17add29aadc3457becbfa6e2fab7072924be56a18c344488ade32132dd869f64dd5b83b344ce0e7d88f17b2f61982b9)))))))
(br 84
(br 106
(k 5 9 0x29d4122c29d333eeb2b9276af0a74ce0e41cc28c9f6ff0a72651783c745798f13)
(br 71 (br 109 (k 4 5 0x465131194f98ea517f07) (k 5 15 0x374ce37499534a519e3a29506ab42c9126c4491633a7c1cd3685afc4da2641b1ca7)) (br 76 (k 7 12 0x25668c4d1f1a2fb45c95a3b0d1769592223f474ad9a1a30d8ea767fcfc3da6e8e91d86d345393e5d9916a486de5362ecc3bb8ff30ccd8f8db2ee9707156419b6a590e49833b0c734d88724c91639075653b4745d5da94a0a52c88e2a894129d22dd) (br 136 (k 6 11 0x18648972a6a247fcfc7d858e3e53a32bb1172b618a19b7632ecb6a5a4ea7b2b13aa6a57197f8fb645194359a58d555dcdb296267b) (br 56 (k 6 11 0x83544752448147495a3f3f13e2549327da248942476a35b27a30cb98f8a786d34dd1176d94e579f629d264ad55346d8c758707) (br 46 (br 61 (k 8 15 0xdb89c745ea7a6ea1abb282bc93a50a432b129467024d5296889da0837703494652922e4ad6d83d0591d28458eb41644d1b4907376439d3024099d3751d5b53da0941d28b688b1d73b41644d1b496d524dd4351d4d642474752eea3c52a24767e89913528bb6eec41dd0d374bf5d94e24d33a387f95e5ca84d133468d665641d493750d8ed346382110290ea6563a8af3353b4f88394ec323e8397f3b3fd7775) (k 4 6 0x1215dcdd0a55d9166697f1f)) (k 7 14 0x14a5e99a9b47cdd0da2a35b41d3f669514861a44d7a28551485ba7b0cd4da3e6e90d1b489af4dd334f65308fa332142e7e151baa16d11046128481ad8a8aab756e96d4b490a528ed653d838baa848cb44ba9bb21ce924bb8af4d8bf8f9ba26cff14e4a9ba47d0dacaf250d3b47e82a892b4ee33ab15990922a0a32b91a28ca82476a33d2a2c087d435a2a0da4f74d)))))))
(br 93
(br 96
(br 109 (k 3 3 0x2e51d232ff) (br 139 (k 4 6 0x4c84352b5c6ea0f3b1f695a4ae12431d) (br 154 (k 5 11 0x9f485c27f9ae6d234dd1254f8944f8f48fa6f2d) (k 8 15 0x294a7264496566b9374f5258ea768b09921c83295ae1f64ca6653cadfe9da54465c2385639595e5349356d4725721264a74cdfe9da3a9f1c26b8469172d694250f4469b47094253a3a6b9de4235d3b0937d94eff4a9194a51d3fc7f8ba46a9a8ec853f671c26b853cb5197f8bbb84ff35ca7256a1943b0cb45d17750df64ca668ca34709fe9dd34dd90d4c6b88d3751d1c2469ba6d90843b84a994e99bfd3b4753e1fe9f1bb21129211e88ea7cab3f))))
(br 106
(k 6 11 0x17f254ad191c31f1fe4ecff474bf3f29ab482448da6c7dfe14d4f95e91709b413f2b1f65264a4cc351770a7627c997fa3a8928227f414a5514863a45d335053f9d8933eca74cdff07)
(br 91
(k 8 15 0x6bd34a71ec4ad6992a32a537494a77070fa538a54c93f2bd1f9291f3ff864fc17c7caf3ff465ac990dd639b6b4d07268320e6e844d049915f254198c1b707a091f4c96a5049941d8c2f4dbafade494db8f95e35caf9f8b529c99098bd36c4657d1f1366bcfc861f49929d7941d0c5787faad5b4be3e294a72bca14edba8c8bd4ee0f331365395e4c8a526caf458c3a32a52d499285b6c30dd4d8dd2f906484c33fe0e93)
(br 76
(br 131 (k 5 11 0x26c4a916b393b6da1a73242529b65e92a6ba774308b9fa3e4d9fec31fe8ea4d33) (k 7 15 0x23b0d2f4db12a2f88319a3ea3a5f9091d35e6e0be9b27ca74385f1431f51d2fc84871af372188321a8f9ae5f28a173f10d1fe9f254bd44d6c31df6309b68890d1f67a33492a7d0d36c95448a34d04386a4a1ae966385eb5d3b30c910c7a6ab6ff8f9ec328a0a233d29663a3f2b1945ea6f4e45c2790e30af4db25a55a55122548b24abd0878fa56db3991731dc2a5))
(br 136 (k 5 9 0x30c4f98e6d8a0d36423867f1f08b5593e5a94f0d2c71910d45dae2bec6dd) (br 61 (br 146 (k 6 12 0x17e95a3e838bf29d0773159669ae7089f45e768ed0c41e7670a3b3303b906a52acaf29e4247caf509c248b0c2bd7e4760e93) (br 166 (k 6 13 0x504e148416aa1104914a8a75053e3fdb663c7c4a98edd22e6d8da504914b52a254d790c1c47542b0922908c324caf27dc30d186bc9fe4ee8250d4f19) (br 36 (k 5 9 0x20e90c5c36d424992a1fd4a57b0c839bb3320e85a7eb5) (br 46 (k 6 10 0x1436bcac3850e30cb54a6c65859d2f4dd908b585c7ca09428ea525b52959642486a25452925321b094154529bac1c8b8a11fcaf6194f0d) (k 7 15 0x4354e5ad0c489425794e5a9c2c314e83119ada0e6e8a13845aa2e63d86c638519bc91916a53a2e61a6707376422d61628e8ea32a8a5299a7b07232a537490cff625845128499a44e14652927e6ec873a3856114e5aa2e99c846ede48fc2f1235))))) (br 139 (k 3 3 0xa52bc2bd269f) (k 6 15 0xff3351d90a7c8b13f7f9ae9da5490a82c2902bd092a7c8b1fcd71ae959090250cc3b0ad230d25948509754d496832b09fa18c6619264ab6ca19870d))))))))
(br 102
(br 131 (k 6 9 0x2dc53bec86aa62d5793ec81a1a6d131214a6568e8d11b445a3321aab0c50d3e5c89f22d195b92b27d4edb) (br 110 (k 6 13 0x810b3115b8f63886b9f629a33632569b9aeaadb4a3ced1d90a2c45902888e25b91d445330d044cce4ea647b5594924a47435368587b265f6c71ae4be5688a4317) (br 159 (br 76 (k 5 8 0x36c9f5dc9b47c35cbe36d4a3da2c218c38f93c52aa6c7) (br 91 (k 4 9 0x9330c3ca66619268b1ae4313c959aeaf126c7) (br 61 (k 5 15 0x688fa53a0d0b3ec7d94c42d5e934ccc317e619264315e4f97e6b93cdb256619ae8b2565f9f6c7) (k 0 0 0x0)))) (br 82 (k 8 15 0x18506129cc347d855b1ae31c837d855c7c449c31935d1f4d06da7cd72ace14788fadc942aa6ba568f56ec24acd747cfba698f5fd6f2bd1f9294c58642aca3254c8d3ee9aad92445a568b8ee6d98e4f83998edb0d270aac95a3ac3479744d98e31d5e4f8ab1848b45c95a26c34799c6ba3289873204e12451e4fc4441861b189ba18c7998d131e26858b1c652b47c8fc4db64ad1d4848fb6d86b706babe97c8549458539cc916891f44d256da2e4ad1d2458e99) (k 7 13 0x68b0a8d2444651a3c8fa20cd7509228f0d1464d7468f23e8c336d22b711a88857eacb99292b6b8d145cc77d96318f3b8c86723c33a7c7dc5d0d13c2f8aacad175f91e4fa2c859f6c7ad863bec9dc647da264d61aa0a868e91396a675bc292b494fb06722d3e7fd6eee7b16e2dc9968a2e4f9b62fcc32e4184774588627adeb689)))))
(br 165
(br 57 (k 7 13 0xb72bc4f89f244d55383d4bd6e1253d9134d375076ba6c27d5e538a72be2685a4c898af4be3a2586b17cea132891ecdd6b87b3549923ec14faac41d7751cf64d801ca19592b556425ebfc60b5d135384fb85631d51314ed757bec5b98b50c5335cb7ddcfb448be4ad3d224d12f48b3d895474bd22dba1d51d52b0c474ab30cff958b92dcc38f93b13eb7c74ff24e0edb) (br 48 (k 7 14 0xab41c57a6cdb3ec35d567d8dd41c990cd366dd4c6d870a2cdba989e430af3182fad46d304af172579fd564fc868587b10ca718df6475633fdb7431ba6098e4d8bd3d857aad167dc4c29cab294b73f8f25a82caac9126ca12f4165122ea95161d51d2dd5ec3) (br 39 (k 7 14 0x2bca731c3fce195913566aa29d138e93e6baac44d56639ec5593e6ba2c49c2c1feaca4e5645a266b94e63bec27f1da1aa67fb6c1ecb73fd2f595ae22cb222caf3a88b1d4af86965488912bc8b709131bb0d3863a4bc6dd96aac3) (br 12 (br 30 (k 6 15 0x1873f2250723b210a721dfe2f93e91304488939288929532264a6248a736cab27c932e9ba88893374e2838db24c9f5b9aa7f07f9c29344df685956354dd4d986af12549a26c7) (br 99 (k 2 2 0x24d13) (k 7 15 0x5f149a9a3a49a7c6d936299264fc6d374a52dd867f09f36c932dcc32acfedbaae1564996e61aea7f9f90c6196e968a727c9326cab354b76952d3f8da1fd8216e6b94ec117c6d41c838dd6a5b2167d986af))) (br 30 (k 7 15 0x36c4d926899ae9d30c60a0e27edeb52446d88749aa62d5873f14e29cb52e4b7112a56191318c9f5589b29cb927df62dc9f4987b23c6358c9327ec36d9fc31a167d9636d8a74987f2746d2d4911c5112dd862f43b0fe53cae263716a1234330d539f84e94ac31ac539aa9b24c3aaac9f186db3f90c44c9f35d56858d11251144c5323cd54d87f9c29344df61d51d61abc384ff49a26c7) (k 7 14 0x11330c899b67d9876f1873f06324db67d93f16e3a9b4dd295867f1567d93649848a9c9b24c872dd86898dc4d91e4f8c65b926619b65590c524dd29cdb2ace118ea66192689a2c24d134d8d7559074dcab35e161c28b26df629586af0e13fd2630626c7))))))
(br 183
(br 39 (k 7 14 0x17aab2dcdb14e578d155b1b1323e89b0c61a26a3d64e10fb36d1f7f9c29f26e23e466e6ab4189911e4caaea62fca70d13ec575793aab3fd8ba1868aae2613a7b0f65b9333f144dd41c4bf4ebda958615f5326f7350e16d715692a2624b415a559c6913bb9174843d635bb1d) (br 30 (k 6 10 0xff4743faad1342cfb0a53f8da3c96ac30f2671133755685986af1ae8e88f2dc8fa654a2a6ab4d489b6d82434db83921435ba73) (br 57 (k 7 15 0x6dadc8f3545b8db24d1e6a91f4c8ab2beee891b685926511ae48aaa8e9b647c86af645b0c9342c90a1afb36e9a50cfb36d13bb9ec30d1e36d6e245474ca3aa50b2b0a3e58c935554742cd7476422ad1342c93a988fa4a68a26ab35c6bc2e6a44d1f6db0490aa6868b76dc1c52535164672457a4ee4230d3b42d1324e1a4363add) (k 7 14 0x106af29cbf2862fcfb57aa6476664b506374b5338af20ce1474feab0ab20dae9da3a8b0d12f557130d73f8ce5a8294fed74595e58d9b2238d5fd22344bd596aa282dd8eb0c19d565b97e20d5f0b28e47d0d4fa3adb))))
(br 57 (br 210 (k 8 14 0x46adc8f354958af99a7692892a3ed12770d36e9a4ec47da2869b74dbba24869b61172b47492a929f1fe61a3ad125e9dc34dba69eca38ff2e55944e564fa3aa5121435366192b6dc1c5351f4bd3751d1395aa61fefb35d1d42e42282ff475134edb6c11ae8e91395b744796e6a88b5ec7da7c36a3ad12770d36cf626d1312ac328e8ec844cb6cd14360e1f69f0757f972ac9c32b4754a27a9ba92a6cad0d485ba2ad1311692932db1fe8eb458381) (br 219 (br 192 (k 7 15 0x2fc9521a9f344db0f64792f5b9aa6d068aac9f42cdb30e3e9ba4a8c8c327caf7da944a52a6d93e465a25b54d4dd339092b4f61b0708b2be562457a9092b4ee1add055688934a93e42e6a2ad133fcb9475b6c1) (k 7 15 0x23c9f2bc58e6aa4aa61a32d635759583da54a51b6424752b458d11ae6d8684ec84b1c3561344a54f9b74d0f647f166a90e1228d444fb3688f27caf52e142548cc35214d88b619b7072aa95a3a6b870a266b9b4b5477323449f484db13358d7e8fa5f2b1b8ab42cfb36c9e4ad6127d3557b0486a6a95a42dd)) (br 228 (k 7 14 0xdba6c7d7f57c5ecbd370db30e3e97a9447d2f958d74750b90a6a475b6c111f9595f45b7454e825650d9690d9da6e99c1c90a1a4a9b60ff386564f9231f4652509b29c914cbed4a28240cac95d4ca6a5299c84d12430d8382652a5ecac4acd45e9ae8ea7721435ba36d3530aa98a79aa758381) (br 192 (k 8 13 0x46cd497c344eb1a95344db0ab2bca73d8af29d1e122d127cdb4356e6a9b4aca3abb8ab36c1d65641922c38f93b30d6d26f1d3864a5f4a71c3374ae3213653922997da94485160da4ecad2a26d0b4face53521a987d475a22dcb930db62428ccdd3b86c1c4e857a3e8b958d72e53b4764223c995e9494852544d3b4752b86b74a98aa14e6bbec8b20c5f95e8e93e499a2ab9584f9a2ab42e6a44c4ebfcb9475b6c1) (br 110 (k 4 7 0x834850d24486b5c7f97289cad1d) (k 8 15 0xdb30c35d2f4894246adc6da3c579fe6db544e9264889336d1e1c5611b7111b74d2856e2ad322adaa26cfb30cdb1fe4cafeab356ee890a66a90e28692a33215ec7dd24b1a8f351af0d11fa1ac6999164991f4bdf72b36e9a7b11a2369a8e89127d2b47457a3e539288f2488f2e8ce2bcc38890b36cc35b92b1d49147532a51ae7da2650d374856754c9bc3536435864ecb730db7070b94ed1d92a322aca9bfc91294b91fea72eeb0abcd7345f62ae2647cab8591347c5593e3713e499565f9fc8e93db6c1)))))) (k 8 14 0x23eab26cfb36c4ec4c8ce3cb5d56858994d9b75308e972dd1ec579c25cb04709b55627eff385f616eb9a1add1b47f93e579ed534d9b6831c21ba95a8eff4eca3b855612b55b8516859b6375258eccc4758250519435ba36e0f130f62dca1132839365b97a52a2c9994eaf959194d50d3857f488ab41cbd2dca5047529fc9e89e2d9b4912fabaaca709e5ae13699d64e1505498e85798d458db7b6445ed96aac3))))))))
(br 153
(br 143
(br 93 (k 7 13 0x48427eb93d8459ed865d5635453d7f99b11090b84cd30d328ec945769a92a862e4ab22f3770a762ba96ae5378e8db0da46c452f7fb0466a3a7085f20d3b638e12331d9b98627cbd7fadc44a7a95858e7e95a7d1713e53932b331dc2484b99d8b6aaa9ed355b305fe6546f4ab3d2e52d8eb5425aa0a4292d653b5c99a16e50d053d444bda56aa94b4fc84a92f5ff07) (br 99 (k 5 9 0x2dcd523a958e1b197247676b31aa88c4c4ecb91858244daa4764a88b6c5c87b58e226aa4afb) (br 69 (k 6 15 0x44ce10a0a336f488b2306a6335569bd548992e5b9b65599caaa0c61a6e899f6558c13ed076327c6daa261a4a97c7460a0f2b) (br 51 (k 6 11 0x7311d9d95653caa90648ced1d3988ee655395acc68a2f1309ad5452a7d634ad664bd56fb13b2a31da6a4a44e22db) (k 7 15 0x5b9cc1ed221cd4b4fac62dce11595cd8c70a234f54c919592b5294b2ac731ab2b8e883a4a43a7c912948cc7676b31562f6aa345178ec4c489518e8a9cad3b83a4a163b399a9fcae221fec5a7f2b1dd6e5551d2db0c4ad6614ab34f89f2452b44d2e0b3959cc9153906558ab29e5efb13e59956474ab6a9325352b5b8b7b592b88a4adb)))))
(br 131
(br 93
(br 127 (k 5 8 0x2569a9e85a5353da58bf29d532b0b219a599b85a256d4b3777b697718337a594b2f6ab21) (br 157 (k 2 2 0x17317) (k 5 15 0x12d90a7ca917c0fa408ba1e983214fb74b333e2bc9ec7c5d4b5bd3f27e4fd2194a6e4cb34c3)))
(br 97 (k 6 10 0x2b7394ac9c9222bd290af9baa6bf142ff4fe566f12b458914a8592457add2e23988b4ed5b9c89bafc9b9739f282a6867a9a52af3fe5777) (br 89 (br 75 (k 5 10 0x27c85a767089f5c50b4e572898b9959bc899c25929e9da2644e574b) (br 69 (k 4 6 0x2442bd4b95c4d3b0996a93ae1) (k 7 15 0x5fb854f4ecd144c385634f848b857f2b29652c96c4d3b126e1294ea14f4eeee379cc4f0de21ce470a76a7d2d3e1ecc148abc4ac9158ca94e55eb797e9da26273250e63d8b685d3c9c92b39b849fced13378a91c289a76731694f256b944d3b219134ecb267))) (br 137 (k 5 9 0x45c932961393acac6734526af17ab70af95a2ea7) (br 125 (k 6 15 0x979cc66a2c17270c849d3fd3e688ff95a7e0dd90a7c952a467244d11fe70caca7ce5264e47fa9e9f2a4670e13fd3ed1a567b344e64ac39a7c9129f294dd16af1c2669fe3fd26bf) (k 4 9 0x24c2388b4ac7b23f4645e96bbabc708cebf))))))
(br 125
(br 106 (br 127 (k 2 3 0x9f98f11) (k 6 15 0x16f57d3f2228cd3c4947b59a5e9693f888bbb16bf67d5f12d3f58d4f42d1995b8451dc33b18264da74bd665e98f13)) (br 76 (k 6 13 0xbb88a1692a5ecd25610c6f52e424ab845d81d72666cad632567b51e22aba8697bfc4be9258c6f51d5f4becf13) (br 96 (br 137 (k 3 5 0x3feba2becec728ed1) (br 127 (k 5 8 0x1769bc845d8374a79369e22a1cac374d188aab29) (k 7 15 0x256aaa87212830b4a495cb4225bb2507b4bd666d98e2875963d4b4e46049752e56b193d9cc455e4852985a3215f114bd194894b31cdb52d3c8ca433b14d52cb8ac7779094f0a5abd5fabd4cabcde562af771be7ee1))) (k 7 15 0x2ce9fcad3912b4bab69f91212aaf2e5bb5715e4d6d251f0a4969a51e7e2453951d2bab89493f7fcad39c99ec4fd562d94e5f8ff1673dd8c9113f7fa532b4e55f431229ccbc70ab2384ff27e64dfe949ed439595769d43b187b4bd43a394f69d93294a3bfd3e5d2ec27264c7b55c1d95abc7d21c91a794a27c9107bc092f2b51cbb7f9694fc95a727b709474e4c736e2667))))
(br 127
(k 6 14 0x2aeda9ec44c150c60a8650ed71d36cad9474755628e4993a66a7b119582ae22b5cacf631d0625cd550d116d92f61c4c639525e8255571195a3a61b74bb)
(br 139
(k 7 12 0x11312b2ec31e731d8c92b475ba9d84de72af15952e736f57c9cafc57d0e26c10c36e8bb669c28c89118f2b13757b3eb797f3989c4423ac123e326891d1bb3989cbc5463a2ed2b42dc20a945accc12be26d5)
(br 137
(br 87
(k 6 12 0xb319359c449d9572f0674088238a22d52dc4ae225ba5c4796ea518ea1a22599711c5116ae142ad399a8b4a22d114c3aa2d3908d559858e1a2599d491a5b044a845adc8f6388f305665497add)
(br 99
(br 151 (k 4 5 0x25d668b4ec2fe72a3a3aab) (br 95 (k 4 9 0x21c46926509cd82ab2f4a914f9ea22b3) (k 6 15 0x654648324d5b37485ad6ada96b34f423d8213c8f4b88f1bd264590613c6f1168f59957444abb04d51662648d20cbe17add574f1aa132b593a5c90649966c1494d54451e4f47e354df6f)))
(br 75 (k 6 13 0xbd16e53966a19955a64a4acd158d4788983290ea33a3a95aac599525eae44ca22608df6f0b330cdb479292fd7c2466aa49a32f) (br 51 (br 110 (k 3 5 0x2ad7f2b254a9) (br 154 (k 4 7 0xa3c45434e44ae9eafb04afadc559172f) (br 55 (k 3 7 0x95a5eb324cc32dcdb) (k 6 15 0x5fcacdb5bd2f16e6186db04892cd4f4dd7e2fedeaf85e4acd11f95f2f8b32acc347ddc2fd2f5992643)))) (br 45 (k 5 12 0x992d51e37acc8321d0b24c59906a72ac1bcf62991e8b) (k 8 15 0x2fd5f4bcdcaeea5b54b92ac6da566894bad94a17e97b44950b2db6084dd7f2b6ed5caf91e978a594b5b0bf959b6c1376af9f1aa88982286c19a9ba2f4db478c156cdd9781cdaa478e2b330ca737dbc354c266860966bf4bc97cd45b9574b1bc4797e53888a3cb750d66166bf55ddc95b74e61f2b6c797e9786da3c9a9babf1bede2de97a94ddab8aca79b64585ba2c20e56c12cc95b74a1a9f355f859942b7378c13765e3708b4dd5747abe53d57166d54dd7e9790ca88419228b4ca863746e916aa8dda3c9495dd56b1b6949723766e5fce5435b96b2ac8b9793915623d172b36cd1888a09c288acdaa4f))))))
(k 7 13 0x524c12562e45c93296b851d5989da3a8f2de57add4a29f2b4a5392752d256b6aba9cc75822568eeac90a6ab954d795269a2578123a9cb04a4a76d1b4c9451eee9d972c9a3a53d1d4ec66a77255b84fcc770ac75d274b92ae5ca4ab4a829cc753b6089d2345caf51d6ac6424263b343c93a63ae56e4953217663ae582dd)))))))
(br 144
(br 133 (br 99 (k 5 11 0x2dcbb23e9ca56173392ed663eec6a98c73b23eaaa568c92b929829cb845bb351d) (k 8 15 0x14f5bc459265cd7c2adae9f2dcdb126559366d91620e60b5cdba98c61d4b927d1d5988fadcdb2acb314f838b37d94735e3e9739d2c838992d4599268b5b8b96a82cc832dd728e9c2976085c94ab32acbf2dc9e2dcdb2fcb64749c9aa5fb8483b34cf3f2de9c92e59a961cc3893f55cbe52f7e92a4c3391e9b0953891e8b27ea5ab28eace0e4a44ad729295647d3495cb41cd56a5a72949b47da565f91e22e0e8d4758222d192327d45c9da97256a925435432c72b4fc1f50d2d4d149917075babc6b8a19ae70bec6b9c31f46582294b3177536a6559726eb064a2869935d294745aa4a4951d60ae60e2d692d84579af0d4a56e13246b84b9475aabb)) (br 125 (br 131 (k 7 14 0x6b94e59d2c8f94e26cbf29cff3f1ae29d9a8b102949fe137b78974f56672b18ac9537fd2d7b19d3f58cb1e0d2995855ce6932f4a56b8384d72834f26effa5a4d3eaf031d8c937f986668535434fd1f5cd6486b5c20477a1986cd30661926ff3384993e59ae43989f49bfd82bb) (br 96 (k 8 15 0x2568bd6441154aba9a55d4b31e6e4a6869fa2e8f84fabc9512eb336cc7a7ae458d2b4e6b2b59b73b11a96ade31e9e8f8b1a3e7323e8350e76a51160daa6a5b596549d154168aa5cdb5264c8812754ad7176ab8a5cad3b4bd3739b0612e538c64c92b4dd3f4faeea629aaea52a093b5553d2b27f3749bfc235574b841a345d5344f9b47745cb35d95d13e4d2bab69754d1b49525aa6acd5e64d4d4fc6523eab27516e1) (k 7 13 0x15ea5b74a5accb7b1a94aa230e3e3fcabd8cff3f117aba5e8b1ba59b1cb19635bc1f4b8c32ce96398c1a532b3fd2f579632cd161ccb3639ec5bcff4dd2f578fe4587f25c3ddbc6eca55147e7e3753f295532cd8e5d99c5dd2e599534dc5854b1bd2f6f25e9cca55147c6ba723daae97a2e7e1c247d9a4a5ff3f14b7713f4d25eb35d8a54e4b34958e99))) (k 8 15 0x5793616f294dcb95dc1ca59112dd771f23e8e9434dcd51532de4aa18a691aa538492ae5822dce121c4dae5ab1f5d96b0c15dc7e5e2334d4fd37305ff3b1635da7e638b1aed06444c14bd1631c979aabb4d89d97663ae4a527e304b55db85662eca1cfd8623b4b4fca522c25eb2d2d5e9fb84928499673729cdd2e63a2e5ae2c67350d9abb04a85f63578af57d575d8a726ebb2bc8b9f8a0aee3ec383823582bb31c5798e504b54fd769305c94c5cb5cbf5dd8c6aa0c60d4c83b0e53577a585d95f07265119fb0dff2b13b30c8b9f8b930c88b35763058e23a9752c7322c4fe3a2e6564754a50d6366986bb838a730c8352429cc383982bb1824ae0e9731dfe2ec9cced634762edb)))
(br 159
(br 156 (br 133 (k 6 12 0x96a52c129e3862e7d88ee1450e3a70d7535608b350d6f1930250ac250d6e071b0942cd475330d09b5988ea56869529326c4766e5cacd5e6d8b796e86d6d532cd37458b94dd7707) (k 7 15 0x10d598bb252a8a333b17a9dd6d5361c1d371532ce0f2f04edbd5308b4da4ab0ca461aa7372e48ea767f27694aee0edb15d2bb634ecb386a4b2b2761ae9da9f0794a6e6a8dd30d4f35c9e9ae5ed71accb4e1888b1cdcd54a54f27ac6c36569aa5e3853d525651515bd3daca9f3709bae6a0e255fb7a87634ec9dcbd358b85cab653c1c9da9eaeb045cb56320af25d66a99869acee4afb)) (br 133 (k 6 13 0x60a871f12a47d2b70a76a1bed0d061cab5da8e95c351f45dc29da3ad52822533b2831d5991d49a8707) (br 125 (k 7 15 0x70ac294b54d10b3b09a2a1c1c2edae6688b70a5e58d6f4a53d51dfe51d5b4f495ab69edec86a7b89ac92ba7c44a09652c670a6b5b53e22a6a5e41d4f1c35b609aaa48d79ec5c166e16a8e160c7c504c370a8654cc350569b6a7725) (k 6 12 0x88c1cff0b350cc38f959868d788861c451d51dfe92cad5314329f1123b17838cd30d4f8fa4adb15b59986a0ab2252c3839ff3b))))
(br 165
(br 150
(br 99 (k 6 9 0x889aafb2169d9f697acc7fa4cbbb0b53356cbade8592b4f4fb609663545fe5725ad83ed8253caf5bce70b13) (br 93 (k 6 12 0x56d4d5dd3b92a2297a6424cffb18934c89936ce647566474d7a190d2e4ff29c1ca690b535c22c707535fe9da3ad50acc7d254765685a76384d74753b8b9b69ab0458db69d986b7) (br 87 (k 6 11 0x23d534f44951dacc1c869595060f0b4ecab3fc608c1c2848c5cd1839072453d959498e9072adaf1329a29e1edfe93256b325685d0e0e45c7faa69ecacd160bec88a26928ea8e96ec3) (br 63 (k 4 8 0x9593e45aad3b22e8fb6c6bbec92a5e5ba22c3) (br 57 (k 6 13 0x8fc4cd72ad2f27d3b21a8fa0f0b3ecdb30c20eb32de26499ae559399d91f44d07859254ed866d895acc9f35cdb30df697) (br 45 (k 5 12 0x7da4d131f6b354cc3047acc9b35e2645d569da162cdb6474d7618b329cc335df697) (br 39 (k 5 11 0x23a95c4cfb35cdb30c2567fa3f135588fc4d664bd112dd8644cd7859b636cc335df697) (k 8 15 0x30cc254a3d2f25e83c7c48a3a6b98630eae5f1269f0de23d366b9135591d12205c4d669d88eaccd72ae164952f1feb74458641cff42db6226ab24c23d0789acd3b16e97a22c311d599566bc2c85b6cca12295acc9f36cd730df69727697a0e186a39ae8ea3d2f1bede4f8a553507ab84d91f59c4cd74ecab2eec31fedb2264fb1e44e3f0b16661bed2e2b13e47d395348fc952f22711167073ec70a768e9fed54b8dc47a9e3792541e3e9786eab93e11f59c4cd71feab0be7fa3e97a76c313e2cebf0b1fedb2726bbed2e43))))))))
(k 8 14 0x9914f4f65697c45250e15654f4f65653499494b1a9ec1355f62ee76495b71712b53d2f495f65646bcad769d92b6d85db6e3b070b3a7a86166b09430d2f470d24c192860c94fb9a91731cbfa6eadb030d21b255263a56cb335cfb4dcc194c2c12586a53510b29da798245c23c5f1bc96b188f1be574f458599ae5592661a3c2f1cc619bede3048b3f84e9837f116379262e6b74f17aabdbd8e0a93d8c1aba82839d4869bab2cac5b9826aa448ba1a5eb5d5f13))
(br 168
(br 99 (br 125 (k 4 10 0x44ccd534dd4c8f7394949c89dce55e7fb04d5) (k 6 15 0x993063a92859aa6ca8dd9e91a9913d4cc94cd9b7111164f53292adc575714d5162288b299359284520532c19cc4d1f3fcbb)) (k 7 13 0x116c59564d93941c6fb7c4c2b89cc1ede4ed253d855c5cd160bec21a5eb5d1d057aae2e61692ada1b39898869a31341d17a18af5256317ad751c83a9a86952a4a6b397d84a5539cc4d474ecff3ec61c5db7571399da4a13986cee0e20ecd30c83c75b636cc18f9fe4bc4dd4750e1a59c1d39166869fed5096c5dc27fb05f6bb))
(br 171
(br 150 (br 99 (k 6 8 0x256b1c2cff21688982929aafb1f78312f3fd6e2ad324792511f111566dadd4a574c2ae33917b5c6728edbd8313) (br 93 (k 5 11 0xd7434a1aba5ea56474db4998707061cacbf928c383c5d2f3fc7f8bf4bcff4c8ff6a8d73fd82fb) (br 69 (k 6 12 0x226839f68e9ae95d3ca3dbc85d7c306268b9872f27c2c72b4dd07858c6c2cab26e26618959a2c141df6af) (br 63 (k 5 9 0x4dc4c60becc30c32ac9b8991397899304d54bdf67fa0e97) (br 57 (k 5 9 0xa1a6e86a0f0b20e60c4c3453960becc3226959b6839fe2bc5f53cdb3fdf661a5e97) (br 51 (k 5 9 0x45d2b42c5497ac322685adc7fb6c9f0d74353741e1626e261ec68b05077d986af) (k 8 15 0x30466a8f630935dcdb26e26a98b76191342c7f93e49b6cfb126c3b188f4bc6daa6ff27f5697093859b63ecdb41a266189351c6d92661a5ec6354b741c85a8f630394d41cc11177da1636da31bc9b89829df689a16a3abc8f95a5c27930fb8392b23d0714cb75289b24c8993eab42cb7956319fe4993edb14eb7ac649b0d2e2b1aa8398242cdb20d830f65b93260c4c9d9b68ba56c34b84d92b5593e5b9b661a5cada8e611aa4caa6c63709f9c883ce54d158fb30cc2355523ed5320d174ac95a4cab1a254b0c2f463578de54abf0b27cdb4b90c434d741e168988b9a2c141df64752b6184752b55aee37c4d0b20c4e4d74af26fb11e118c641b6c97a2e95b0c2f4c336e724193e6ba3a35d1330e564312b7da863ee266d92b858c383ded2e4f))))))) (k 8 15 0x60d53c0a046aa846daeeacc44e122e2951d6d97a4f9c3ab22642cdb3ecc339897c4cfb45d0bc99172f433b6c9f21e1c2ae265b9b6619f7630875593e6db0445e164362641d2f4949eb05f6619074bc8f355522ac41d22a08c2c35e84d906609570b4fabc21b1322ec3a786f306de18313182fb97abe36d3e2568398354e6f0b0a545e229296e6aa0e375831316ec325e92855a6f2b60bed5e8b04ea6c4c91edd1babda4c52ac75b136970458e6abae88b45c99c2917b8b06260b96092b4954b136d829cad371824bc4e162569bb052525699355f6c72c6a19866d8c34f6564ad3b83854a2eaf1bc4de0e9f85a5e384d52c68bb05f6bb))
(br 99
(br 156 (br 125 (k 5 12 0x4693e48972dd534b313b96a5644e52991ed250a54966e858a59d94f11aaf2fe26c1226d5) (br 133 (k 5 11 0xadae7474351305cede5797ebdd4d6389c5c59abf2b23aaca2737) (br 93 (k 0 0 0x0) (br 109 (k 5 10 0x16e1f91eb78812649d244488feb72e5825ec7f5bd4b1314f2fe272b) (br 137 (br 183 (k 4 9 0x97848accbd45dad9b1275b4ec32a5ec197aab) (k 7 15 0x45d4f23ca78cd57a5e8b2a69daeea796b4ee8e7330622c4b11e5b499831fc934d87f45d56a38a7a5e9945f36252a0a6a5cd3d47add8c53c7f59cbf4beb62fd2f9594f4be77c32feb5a762fe8e8b97f9b9636fd4726b5b97edc498b75ad7759d174bd1659d4f23cb62cce62cf5b5cc6f2f6c79f117559161328baaec614a59a652522c6aa2292a74af4de4c2bf06ad86f1fd2f2fd2614a99355377b)) (k 0 0 0x0)))))) (k 6 10 0x11f36d3b1f6898fba6b548f9b64a5f689b044ad4f51d377da1a29e973356f89c44526ba4ecb95d99a498fbb78cd89c9489a9b2f))
(br 177 (br 93 (k 7 13 0x2769ba87615054d0ff4a5f68ba82d51c27fa828e94183a648b96150e3e94a3ac12dc4f55b4d54d95a6ea392b54db6a1c449dcbc60a324ecfb15b86cae0e4dd49286a9a825ede4a9e0c9d9b76f8b899256c12dc305730785895c1e5f39) (br 125 (k 5 8 0x45d835bc39a2f0b46485a7a94a268cb0407b9c9ff2ed593941d1345f0645edf11) (k 6 15 0x13941c0df3959a8e2722499a5ba4e571302dcd541e728e93948a4c8389a2c445072dc59b56269b13526c54b76267faad3b25a89889ce5825b9471173926e0f0b20e41e225b9fec3))) (br 93 (br 174 (k 7 14 0x4ac4be0f3b38495ddc50d5e60c74256e14753b5998349986476864952f2768f9fed5a987de0c59927a330ca6a4a97d4d43db89daccc325f5350f563fd1f50cacbed072a6ad9866da869da6b6fc9943276b330c7fd4f0f2d) (br 150 (br 195 (k 4 6 0x7dd0c97a225bb0c47eb29daccac9ff53) (k 8 15 0x45cfb23e42dc28e8b5c1d2f9dacc9368c979f6c31f74317f6aa9a9ca76a1a5e3ecdb88897a6aa1b84d74ecff60d4cb5a3ac1ab62db173fd1f4bea6618d74bcfb47507a191d3fdb61ae9bc5cff9ddbc24d0750c70a0e8eaccc33394347d073f8b324cc34bd3b54d433ed5e2cd5b54cc31ae83d0cdb2871d3fc869ff3bb7f0c7d9fe42d5947483ced6641f464993b476862829dc1c7fa3e992dd865a54d50c9dcbc7fa571126a95b06a7b713b4756661a865ad434bea7ab10b3fd1f4c9594ecff475aa1ff2b45d3536d825b93b474c34dd5b50e0e16666a3a6ba0f0b1593fd326a982fb36c8ba5e7fceedf93)) (k 5 10 0x51d4335d0d27685abea1c5c306166dcdc3562f2b4bc61ab6a1adf070e14c9aa35d82fb))) (k 7 13 0x13920e89a2eaf98327e9f0b13989a6e44e0e2730b8ba5eb31165dd2d4a53585d4c5dd61576174316e18229ce4d5598b38ba5e7fcec8ca26978609bb138b9feab1118991341ea69db0c9c8acce55583820673173458230460ce6bafb))))))))))))
  · exact (br 141
(br 153
(br 109
(k 7 15 0x18e35cdd131824652e5342e6569c95b77af94d6391d6e95f37535cfa3c22da21971934552c9889e7d8755c5debc89a5793609134b9475554950d374969a9f13b8c9114a54989dbc53a26a49ba4ad2992a86ff185689528c8b94469a2b2a8a3355232bb2332b609bb1f08ca4b77374c7959435b53b4ae3f3f)
(br 139
(k 5 8 0x1392590e9f30c9ca9295b74d10cb6096296972709a307)
(br 104
(k 7 14 0x14d17e63d6c50d3741d13a39075254347d194deaa223134dd1f54ec62924fe3294a35411373fd1fa6ab69fc444797e57d4e5644e3aab11954c83aa91947ca9d8d2223cc3d355b4fc94c1e5611e8b2bd5a6363ac30e65b87b4b89bada95a337725656cd4b1578ff4fd1f2bd8e555474ad1d5fbecb3a869b8bf2be0f0b)
(br 99
(br 133 (k 1 1 0xcb) (br 101 (k 5 7 0x95a3c2c4a95292e9f119568acd8e571f0e18ca272f) (k 6 15 0x17e57b74a525ccf0679bb2b44d1f7088fb8642948991e4ad8c8ad265422647b54962ab056a7299106918889b9ed1118c832b5525896344e324ad7346572fb12e1bb2b4dcf62656e4655abb)))
(br 84
(br 142 (k 4 6 0xdd4a433df64deee6ec853f) (k 7 15 0x1472b693112b2a0aa3194a4a4a535512f51e269dab24ee933923288a9367139266329493960d7483919293558fd4c4dd194192241ccb4649342d3e535595dd3b9c865c6507a3c845799e6e8529ba6793c67d5c8391eaf11e97558b3a6e56a0eaf29c5794f5f47cff2fdf64448cc85076182e6ca970e625a3c44d2e45a7d972b025eb2ab2bd77156ff30e56305194eeab3f))
(br 79
(br 159 (k 6 13 0x20f2b51d1d0b78f99f62c874ee324a51983aec385192ecb783a3e9716295abc95a3e8391f4dcbb95f2b2da8ed6d568b0f68323e930acd9e32a1a6f0b) (br 144 (br 133 (k 3 4 0x15665c1c8399f19) (k 6 15 0x928535cc1cbf47c40cdcb288e218b6a70a39fe73839764492e992dc8f20e2ee329a9ec8fa3211e88cac88dcd568b1823da0c9308ce152b49582a696310e0ecb)) (k 7 14 0x4e5824e572a0892d654120f397089cc4d1f8897741c5571a9cd6e33352228c933ad1375bd479caa2244c4a82c14e49954632505594e49ccd49aa72a8c651f88e14272c12c551272e1445199a9512675a4acacc6496c4551c2d9c5fa0e8ca3e25d572be575d12b928cf56e322322d1852b8fa0f53139ad89bb8511a699f49)))
(br 144 (br 59 (k 6 14 0x2c89e8e9063aaac0f617cad1d1d556489069724d0b182bb32c23d2f5095950589609c2386f258865964b1a4850d646118247a44e12c632275124fd4d41d7747cb14ca528b) (br 54 (k 5 8 0x2442cce5491221654258c64894a42c460922588e67244a5281) (br 49 (k 5 8 0x991ed2e43aeccf2bc33cb77d8af838994663e8b) (br 44 (k 5 9 0xab2fd0b2eccf0b78fa5ecb20e619f62f9494dcdd4657e2ab59265494663e47e5e1c50b30d9e8b) (k 7 15 0xaf2fd0720f5315e14d7665cac4ca9294cfc58b1220e6ed8d1d4ee7249489ac889a48910ba41a84b18c92f2fc3ac7cb14c8dd526528b1766587551c8342ccb1824caed1d458ec1065d9972b5cc48c1d724bccf9ca524c858c6441a3e58a6529459146596267b0e4e52926556978b122458c648f962994a5164f))))) (k 7 13 0x4a457535a0d6444d833952409932f02d8d65135088f4886070a496ba65d653944d8258c64496b28c8a3a7e5799f81576929c8d683b849fa3e6591930b590ebae4e6921c3194a5395246e2fd1323cd711))))))))
(br 99
(br 137 (k 6 11 0x3fc97911125a3c64db4d16e4787dbfd2f23d2f5b1a2458d61558d4968e498ff10eee4e519ad9118fa9494aa2264b94a6224e4691e5c24455124632dd15a499252d51ecf) (br 65 (br 110 (k 5 10 0x559365fad6bca645c8995e48f8c9f48b126a9c94fb) (k 7 15 0x558e23e8f2cb2dcad244659f6b12a45b91ed11f668c44266b6bc89b28f3724da28685fd6c93928af7d9ec5f8d1958c1d6d651ae6e5763e9288897d162e5762d71f4dd256d9267d888a771f3ec71a9cfc8f8991f525659b64d8ff4fdf697)) (br 73 (k 7 15 0x495191194ca2e68a4aa50e2409225893254891295a25ca535b13226c775bcfc1343b2e6324fd5b869370bf4da4e7fd6ca50e24c9734d929ec2648b45ec64a6da4963a2fdfedd05d8eb1f1529f65a5ccf) (br 169 (br 33 (k 5 10 0x232889326ea6c2b63e95aac4caecdb23e63132569fefb) (br 25 (k 5 13 0xcb0658e2a6c7d0b52aee47d2e32cbb6e84da4f1f3ee7e6791e53) (k 7 15 0x45c7c5699e7fbec6eb2c588fb688fb10ea514497375324fcdd888529bb1f1adb6388fb155a0abaa6ab66ec7c8ca7d2f3fd9611f5292e679ba9b4794c1c48f8fa16344ffad91f3ee7e32c9923dba6784c2653647e1617e67ab55614a4b9ba53659b623))) (k 4 6 0x27ccf19e6e9a31f25a56e72fb1bacb)))))
(br 144
(br 97
(k 7 13 0x10d22c9ba0ea912b3ee7e4450d23d9ea69962ae4a4fd535352d1b73983d9519161496aa4bd222ad2f4657641e3b511522a52f464ff16f6348963419594644ca0e65aa454b6cd125e8ca2e560a655a65771f196839bb29)
(br 73
(br 127 (k 5 7 0xd146495c9454bec8fa92959f7851a2a4a32929f74d1f73f) (br 142 (k 4 7 0x4a4dd344345419f9ba67c3467aa2fb) (br 177 (k 5 9 0x9914d2b22d172323463ec123e1a31f95d342bd168bb74cf) (br 182 (k 6 14 0x344dd4dd251722048b21cbf26d3294aec2649b5d96e67a4492a6e68a1a9f29a44b32a4ab2a1aa62b39354ecacb899c699f62ccf2bf06bc8a0cfe532b) (k 7 15 0x12b1251929a991f69ba3e9594b5849aa9695e4f162594d17e5dcfccf4d92b4393747c5de2c67a6c87e195e23f8525793137c9cfc4db3f664a57b58485a536730a67de68655539086c118393536e63049b2aaa1cfea759)))))
(br 65
(br 148 (k 3 4 0x8fb053f14ea1af2dd) (br 133 (k 5 8 0x6154d29b255dcdd282538dd928c12ded71f2ee6ec353f) (br 178 (k 5 10 0x23e928a758e6e4ad2f4e5a164d537db04b59ae929f74d23e6ba4aa99f73f) (k 8 15 0x4349fcdc4ed4e5dd0c21a99525195d93f530995dd8c26d2bbb9ba9f97b0bb5791f775855fa19375056bb1d1c7d90daca9244a5e58d3b3fe3247555548bb06d559766d9ff2b282aa9254fe926ea1ad731eafd0c27cafbbcdc92a82cba3e0c4d9f6163190d18ca5f47528458a66894f194952b3ed82494fb6ede43ecb14cab2a495255a5e4ed598c8bf32c8cd0c5fa8665c94bbcde8f6f058c64892a5163e8c14fc97664b1a5a2d91c614c8bb25c9b5392b5bd2f4ed2d58d731826e8fb7f186ba3064a26f632a5f71f))))
(br 161
(br 41 (k 6 14 0x24a8cb1eaca235127e6099e839bb2904daee70a7d3b58cbbac72b35d571f0a54c8e26093f25c5b3dc2c5fa7e446a294a3e3385298283a0532bb0f64791f5387719d76db159446a2fb) (br 57 (k 6 14 0x8f94eb72326ba3c9934a3689fa64b5408ea17e9f2051a4fd4d41cdd1b4fa43aac5fd5fa388629cb567a52b79ec2acd74c89b5b9824fcf70b27e52a0e41cc1408ee5051986aec6e982a6b2ca89a2fb) (br 25 (k 6 15 0x21dbd1e4e89e2d4d120e430dd1720fbf1b52e47d0eab1570b086cb3ec1ae8ba3cb732ccf4ba6c41e8e35a5267a16af) (br 17 (k 6 9 0x5da3a9b17c2ed02689b633e3ad7176659b7634ec4d8ce3763eaf98b4767e25d9e2ac6735c40aed5e3067663) (br 9 (k 4 6 0xfb26c609ae4fd3b8caec65a2e7d99caf) (k 7 15 0x4bdfd5f176bf23c54a3285cfc9f97e47dbc9daa658d3b35d5626e160ce995d8bb2dca72ad3b6d93b65c7c9f8d1839bb290d64db3c19ce10814bb5c5f0bf6311e53a3f3b55a162dc559ae674d9f6658ab32c9b20e6e9b665c7c3d9969f2d894d7d6f2533f1326ea0e65c7d7624a5a9a3475452942ca72ed5e63))))))
(br 169
(br 49
(k 6 14 0x5c95233cdd5351e5357333a224c8b1cad82ab19e53bec41d1f47a22534894ca6c608cebb0bb6e96f57e0ea6b2c4fd76ff)
(br 33
(k 6 12 0x216a505f114e18f97e7dcfc27ca7102735d8bf858a73ed2b5592b6db0427db66797e539f6305564dc1c3ecbf9f89ca6aa68daab36e0e670d74e52b558bf858a725db671056959972fd1f33d368f)
(br 25 (k 6 13 0x6b33f6647ccf15aac6792f0b12e57a6c4aedaaca767fb2c55b6c4b897608dd65aec5cc6b23efb4ac2b55a16478ab6d9364ad476589932d7673) (br 17 (k 5 10 0x29c4a6722648f6ba8e95aac39c2c33d1f51d1e889329b36c3fc8f6ba56258cecb) (br 9 (br 57 (k 6 9 0x4f93c8c9f695d349aa8eb1a522bb591f7639cc1cb595960a224c8e33f2c64e676dd20e7da164d91ecf) (br 93 (k 2 3 0x7fb0499) (k 6 15 0x2ad3f33c4bd3faab36c6a569c9c233ccbb1a768b107294cf33a7e2b19e58d573fe0e5b13c7d936af))) (br 1 (k 5 8 0xc11c4991165392edb132fb11f3ed2b608cebb1194ca5e9b12ba689f3fe0ecb) (br 57 (k 7 12 0xa51ae4d94e29df73f14e3ed2b5588b23e9f5da166db045656d25699559f61329f2adb635d37070fb1467e4b94a33d471ff252576d28eb983a22671474ad56488af858ab6d9c433d3653a3c9592b6ea9a3fe0ecb) (k 7 15 0xbf15caf2562795e182278b71f1aca733f661af1f33ca715aac304994589e338b635c2c5c8cf47d1e889329b29a4e4ff839bacb2566594e3fc9e6b8cb4ed3945b6c4b84c94e4bc7c9cbed2b6089b3394d37596bb))))))))
(br 57 (br 193 (k 6 10 0x46567232609ba67cdc559971f2529ca6e68c1c57ecabd8ae8c8b732e3f2b27ea693f839374eea29489f35c8b2dc8f29c9b8f9394ee1773) (br 201 (k 6 13 0x312afa0e5648952519a8aeca8b1aa75e56f0b95d9367dc7c83ca50b1a372ccb458bb26d0bb391f41cc62ad3e959b763) (br 209 (k 6 11 0x1f67e5f9fe6daec549a2a7159b2dbd2913f959ae265767d93b6d91f1f15e7fade94907a392b51cd732cfb244bb8f8fb26d9f63) (br 217 (k 6 14 0x65c7d0719f373ec8fcac6585fcfd071199fa6a9dd45764e58923351c6951bc90715351539354ec83d96de4ac4caec4dcbed8b6cfb26e3e4fd4941e524ee1773) (k 7 15 0x36c626969c95faeaec5dab244a928cd449c972466a38d2a44eea379116548992a6a2a726a9d89dcfd4d41ecb6f2566b85ca329f5d8892a516297414d5374fd3b6d8ab2edf64dc7c6eaee9fa9283ca49ca770b312a4a1a3754d41ea241cfbb7a522dcd71826eaacb5aeccb196fb8f93732cc15dd4d19707a3868c7c9f2be163ed0b26d9f63))))) (k 5 8 0xa69ba2b99f2b19e6e93268c7c8fbeca5aae95a729492d3468f07)))))))
(br 90
(br 112 (k 5 10 0x16e5f4cc7d3744c9ac1c9c88b678a227cf64e60f2b1f64797e56e869ba5683c5ca4a7e4ba0ed1) (br 104 (k 6 11 0x44492ca43ed1147e92a0869224a94bea285d34a08ab42c9b3ecf6458a492559544592a52e116b735d135b16e8898d56929b992944686a9cfc15685af33524b5d546524a6c307) (k 7 15 0x26cbb0ee4d94e48a852b2b69fa9a67d044fd845c9520d25cc35491172b2a25ca6aa4c5ca4aa6b645c5cac3350c54914189a3ea9a68b926e54a9aa490d5bd479c83894f1f30a38cdea35921a5c9529cc9cff9f854bec8b0e23b952ab15a48b0d9e435491a4508e24e7222734d4fd59a4aa4db1109b5852e9f99eb126a24d62272b1959795253f888cf4fd1f41d5214307224a9445b729)))
(br 171
(br 148 (k 7 14 0x4955d2a6a1cfc28f5350e6b0744c4fcdda496d5656330e6a54d1330eba4445db04da49458a275d40cac2c4a1306ba2b2beaaaa8abb1941d136192bbca82a911a8887327d2e56d0b44896aad0b608454acc342e7e13ba9a8689aacc383b4492a2650d35839ba50d494ae7edb) (br 140 (k 7 13 0xa99559fa925feb656ede2bb274fd634bd3ba395d4de16d113b58e1658d8d50e8e58c8badcd485ab6a3af2b093ba0abaa493b4fca0cdea30d1fe89a7693aaa435535253542ec64fd594ed27a3aa4bba4e898aed652716b5dda1a6a931350e8f2b) (br 112 (k 6 12 0x23ad143517605414452b1078696341e2e9fa6a4b5115358d4d657591598692fa9aba4462e44657792228ea5b89097d6d3f8696f8b9134dda256d975e65749) (br 136 (k 5 11 0x1374fd2f117ad94a60cb54d0d1a6ac32b22e6dae489a8e95aa49ba575926e89a7e97a5749) (br 92 (k 1 1 0xa9) (br 164 (k 4 6 0x2267dd6ca3ade9aaa74d28f3f) (k 6 15 0x9bc951d4b49ba8a1658a964d50bc4b44898aaa3a36d454742da2a911d4346d21aa9d05a3790c4d457968d84928a194d928d79bd450b68a5759)))))))
(br 72
(br 189
(k 7 15 0x13e86afc5ca9cdd33c5b9ae2a57e6785397e67d0d6320c3d99e568ce93c5868add112a4ad1ecda2fccf2b5429b09326d7e6794e24c8322d2b5bbec2fc9f2dd2641c2c5b847ee67344d3e49a2e2b4b9264b753b6c4652fa8a523ec9d29c68a2e45afc5f94f2fad894b44b14651136dfe22d9ec3)
(br 198
(k 8 15 0x813ed1736c5c912474fb44e724e702c491f41cfbac89f2828eb6ec2c122e6dd44b1282584dda689a9a94fe1accd054d58572c490d614fb4dc7dada27f2b4de1a36d054dac8adadea3c352b44c86a56fb1f79d37673112a2a6a82888568e260cd511536b20dd33d172b45e72c4b844799e3763e3eca708fadb0c61964539866314e6d86853cd56322d1324a53a4ca1cfc53c353e13e868b299286b992689a9cc36dc6429682c488ee66a20f3354756d0d2434f341386b227c5b91e3d92e61a6c60a842656e6b986ad182a78c96156512d1)
(br 225
(br 207 (k 7 12 0x7b24c67b0c499872713e6d8b74999e56c9333d866706d96d2636cfb898db618dc859f63d9b63fccf61906253392a79952c8bd464e2a48131283b451727cdb3390c6da167d90658d2b6193ca9a262fd0627d2620d3966c9491f2b475868b11f3fdb62572541d3e444b986a2ebb) (br 75 (k 5 9 0x3fd2f27c92a2e95e0ccf183651a25493f1f29292ca50b) (br 93 (k 5 9 0x27cb29129c8934fb6c83c3517216a3a53871b695a1a8b9bb27) (k 7 15 0x8324d1330c47e86a98a6898f636d17499f661e1cb1a724ef3c4e69abb9ba67c9c3ee0e6e8dd5f96524d296199e670a72ddb6859067d9864f126679863ed654a45bb6d0b30c9e44c631f66da164f30c3e30c6199f1914cd74bcce47d0b51f0e8b))))
(br 216 (k 7 14 0x11130519233474a441d764d88cc94611f54111ea79a94d33e929f2929a8a730d2b8c97241e52a90c0a4f1f23e93d450b8c8dd88a524a4a0a528ca6582db1c247eee385396e89ac64e183c34384c1b28c1a8a17170992252fa895224a8e93351c4a16c09372b2aad1c9bc2c36cc326e6e92a5f518cac229b1f5bd51a48c141e52d1) (br 93 (k 5 11 0x1071163e92b41d3253986db15170a726ea22839325cc34494e6a992549a7c8598717) (br 57 (k 6 11 0x29cbf30c14c83619f64da16d116e4c91e6ea0f0d23ea3cac33d36305269f226309324e93e49986db) (br 51 (br 109 (k 0 0 0x0) (k 5 15 0x4dafc9f27eb733c5ba4c22447434b14e511adaca948a93448b2b88bb792667a2ec3)) (k 8 15 0x24c83276c30d143517618ff27db627ccf859f76f22661e1c2fd0661cfc319f63d9b63ec9b36d262dc7b24cdb3ee2621c3f2dc7b57cff33c4ae3e4991f1ecae67a2d861f1367da263192622d862e49f9389330e7e2b1f64d9b6b98fb434db898db418bf4fd2f33cff618dc2dd36859f63d9066d8bf0fd5f3fccf618a726cb713abf1365fb0ccf12b619068f4590c19e5b9bb134988fa4e1629cb76d9061068b2c68ea569cd6495c9441cfd864f))))))))
(br 189 (br 36 (k 6 12 0x11725288b44db0d1a4af25c982ac8d18c9475262234653a51f636d2636ccb45e8632e26554ad474cf61e2c589826da1a384c17d8c2444e136d863e9118b824c9ba6aaaa4c650d20e9f98329445a26d) (br 27 (k 7 13 0x434d136c8b91f6dd0c869966dc4cc321a505371b7475352636d0d45e863450d36e2647587a51b68b90b36d2636d0d4ae26475878b1367da2e6d92661a1c56a569c8692253e4e52b27e2e13e6da1aa11e4898ca521f68b8c2a12dc71206222330d45d6256549444590ab3fcaf5684326cf719224ccaa3296889332d13216465569f13f3f232a0a2294912d108344c93458c268b6c49c5d826d) (br 54 (k 8 15 0x2b4b7186a90ad534a2308fa1968b184fb10683a9d4244892b2c45ab563190d23ee324343f19c9f45cb758852672b1388b140a523ec8c9f6b59f456a56c345d531103aaea7235a0e232ad0f2a888a30d1caecae1a0e6409132557492cfd3e14144ab52b445398bb845dc52e344b9b6459645f95e9b3d8594449fca56e17d2f47c2f3fcaf5692983b44549b68b87da0c9350e7e24d43c3a4e344a73ec9e45ca73ecd11b67d9a28bdbc22741445199aa5295a7636e739f12689e1cb62a49f45cbbb455ec1) (br 67 (k 5 15 0x2bcdb1cc43346c9a0c4f8ee5494e3ea2e658c64193647c6329db67dd0c6da4c8b9b6c3) (k 8 14 0xff2bc57936939feb19b6930fbb19cc689b7130d129e3e579ff43252aab0c4455257ca4c7d3b5bd2942da24462e47db7bf1268992b464b1445521164ccaca74faa623e89a32c14a5116d879224b12a4b94661a3fc8ca6ea4c7d0b4a5a21c3412cb118be94658f66d895bed0b36d264acdbd98e6256459f76341b469d8bf0a741c334f9fedb1b631a2e39b2e8627ca71b6c394e67a4cfb14ecb89867ab468a5355475878b))))) (k 8 14 0x1137922e9d84fcd4db3ee27390798f9f64acfb9cd6445d2bbc8ad5d4c109f4351341536b2495855042b35b33d166eaf32b24a838e2c2a566ec5e72e12823867286ac421a709e4896268292b4493a56d4af2a08c1a88922f32b37450c36731113fa09351827b163419289fa84ad2c54e2ba58a2d2529c50581aea7f471f71f958892855d272fb29e1a14e4ba8479225b611eab24c174473867e959075061aad16e88a0e479266092e5094e8d2c5a319))))))))
(br 147
(br 97
(br 104 (k 6 11 0x1313ed131322949b48a3a8cc94b7a32265199b9197fa1a94adc0db5b26f3347e5711179564a9a0a1a888a998a521fc6d2324ca2caf5286d1e4a52bca2ad) (k 8 15 0x13347d4d6f088d6d654a497488b64456a23296a52b114a5a95a58c44e13f8ad445761a4444b234a62a10a188ca4891219ca52b1384db0d1398984e95686b84a7a6667a3f190cf2feb61ac3799a3f119582662270a328fcae7e273114a66a24465b8455ac49995686c662e0999b95694ccd3b1968fa672b90a2c9c886a0c911c53347d1315b869318ca6622e3f2b88867c356d47c7f9339b99e89c644661a99cc486a6a8fa272956894adebf9fc94cbc45c7c3d91252bfd96a91fe274ad2ee222ed4212ecb2644fcff33ab552db))
(br 137
(br 69
(br 148 (k 5 9 0x304a39aea8a5b1118265dd5551ba60ce4989832f) (k 8 15 0x47d332b6858da23d22bd91736d2b9992b5bd539bce495afaa0da43692245e664cdb19aad35112b9c86dce5824890d448c1508b14c8992bc99b05533108f264652fd8e29eab23cb732c9d31e562fe2e4be1ae10895b94197a4a60b449aacaa3ab66da1a13eb7aac95b2cdb34831d2b559366da1b392c9474e42ccac54672b19af1736d0d21ad14c86dd4cc78b638aad372750d54c44be93eccade36c9915acb2dd8e31ea654d6f31d1e4cca3a672b31d3a5754f5466f19))
(br 99
(k 7 14 0x2ac5cb6c2e53625e8fcc4a78d697498b96d956b71b620d56374a54d8971d4a549a5e990fe0ff11465365f8de2c491358cf25d06859f66dab43a84cc451912eb94d9068f1360c27f1f53e1949b2e4ea1fc4f23d3353e564655acb)
(br 87
(k 6 12 0x1526893eab0ac5696c8ba1a4a5a26b13e958b98ba1a7b2563d8345829f55a0c1858256c2c4795a5b9312254d68a6cfb)
(br 51
(k 7 13 0x54d7b0c1559261f5969f156574c1548b236814d5665a7d032b1522d455926990db258889fa89534ac6d27d8713f259885aaaccb948fb70c344796a23c9f13e5b21a4f9fcb55586b1ed0b678ab6bc5c45d2b5593e2ad6e5f895aad067d84faacb74db449484eadc94aacfe27ade3785597d970d73757d6f5fc10c5bbf85b2f94c6f4f931444b94a63edb)
(br 45 (k 6 11 0x32d72589c30d1c2196559267f4fcac889c28cc5c4791f27c8f6597e67aa42a4b12a9b4559194bb6c495326b95ad1) (br 39 (k 6 11 0x3fa7c2ac7f4fb169bcad531f627ccf4bc5c548cb88a525e5c30d060a252b4653e5596e0915696e5595311252c14652edb1514461a2ad0b94a6ed1) (br 33 (k 6 11 0xdb129435b69122e32d1723e56689b73307b4ad3e5b82987e4cd253da7c8c9a2b76d97e11e568fa94b3cdb4d9f636d0d26e86cad967f) (br 27 (k 5 11 0x659362761a9f34432cbfadcd73fabea799e5fcac5f93665c5c2f85f47cfedb) (br 21 (k 4 8 0xab2fccb40c5c86cac8fb6c6d936558d6d1) (br 15 (k 5 10 0x55b6d0d34465c5c3fcac36d5a3891e9796e3ed97631a2346568bd2c8b81fd3f7d4de566d9a333) (br 9 (k 6 8 0x83244689b679122cfaf627d7bb48495acb46d922c105bb6d0d344aa2a4db344f21c24faaccb3ed827f) (k 8 15 0x9f3441fd3e869a2ada172b0b555a56858ab35df64dc5c57cbe3787b304b732cfedb252688fb26d222e43d0c56a4a4da0831ed6edb3ec4c95a9b32cff7b0fe45cdbab9220a67f1bd6a24cdb26ccbbdeac1fdb62ad0b36e2e13edb32c9bbde4c4f89f23c7f9584f9fe2e0df292ac8fade7f4ddb668ccc4c5354f888c36a65492d2a53138541958e18b8ab3ec9b68d2c45d2bab8fbb48fb2771a36c56a6ccbbd92b45cd1a58b94a48f4de6607))))))))))))
(br 73
(br 125 (br 91 (k 5 10 0x14313c9bcac7722d3504b95eff4dd122489bc85328cb450d) (k 7 15 0x204a90af36cd72fc55a2cbb0b8ab3fcb929822d565d95f6152d1f33b042a5176097286cbc6d9021032145c55b6d832511722d5e5f9b64d9ec70962609b6465a254ab41dca522d4d9087f25c8b4cdb62961a4be2ecb)) (br 133 (k 6 9 0x5fa661b390aec7cbf4cc9468a525cadc2764a2e49d4a5ae55d339b8bf35cd19588b3445cc963ec113395a6e26286c5c7d4f8338869997725434be2539358e3ecb) (br 109 (k 7 12 0x18f192a4264be4b8db110bb88a326b9ec25cc735cbb4c899ae5694645da66993dc941a49920445a862225c5593e8b6886725d52ad0bb1ac8b9b841a7cd11ae5619d3327c8b125a1a66bb1255d93e838f85694a4eaec976bb0413d294669ebfade4f83a9ae99157251f4b53f894c7d31495194351627ca109f98ae58e204892d48b45ccecb) (k 8 15 0x11f31d3545c2953133d1e4444bd0d314c9435696e2328fd548fc84371ad822a57247c24a9f4fc8b6096e56a3e771323da86bf20d76294cf2ed372b04cc864a63952253215763e2d49957498ca61a4362e13245a2ec12355d2bebf963a78c71fd1e7fd6cae8458948d57563ade345858298a9a57cc991eb1d3d7f3feb77907fc9abea78674793e4588b75ee7470da46982aec7e564845a6ba98a43192ba22cbb90c9423a6e2e53731d3e22d5d278c722cae93e9e14ac7478bad4d7d8fcac4864a8fa533525698c5e663043ea7c5aaa42ed325ac344fa5eada665dc5e86cb))))
(br 65
(br 125 (k 8 15 0xa6c649095f39242869b725242689532f1ec4bd258ca7270ab4689b62ad2b458b96b92e4ad5e48576c112e639762e51938470ce56e385395684b917214fc5592edb344a9608bf9fc4e58f4f176ff47d976308b5d8b93856e568b725caf22cbb609214e5962a321434db92a5fb307e928bb6087f1bcaf47cff5b8c716cf647d9697e8c544feb790d26e92a1b51c1ab632d258fe4c4856e6590e4d8db4ace143460b45215595e4fd2b5dd0c2e5373fe429a952485196393731da333) (br 133 (br 101 (k 3 5 0x21a9292b99a5cbb) (k 6 15 0x156949ba6ba6e5fe3ec11a29085597236c849f36cd16085305c5d1c746176c1b9a663dc94434db9295268a3ead2525592968840a2d625c91f4e557b1a66b7)) (br 109 (br 161 (k 6 13 0x9f53c4d8cb26cb73fa424890c32c9b2dcff7b0c132c9b2dcfeada8ea7d8c1c4cb3f93c5b2564e94f868fa929fe97099378fa2f9411f55d8fa4a5767ebb) (k 7 15 0x47d370ceab8f65b93e4b98e4587b55ef65dd6c23286d3c86d74d1add8c344fe2acb727c5b25cc7c183fd56671ec9727cc72dd63ad87f3fd76a39113063f2b05388829a664a2565d94d5a23eb7a9f6b25c1760895a64a52b48f91f3faac9726cce28f4f56d5f5bc4598f1f152559fcff659374aeaf53)) (br 93 (k 6 12 0x9bcec3b17e7f95f2b13799a5e8896e658558ca4ec7c4cafc5babe568b0da90aa6a1cfc90cd45b95aa9897ccd96284b99db1c5baba2732b22d32b1899a988b658995746f1b6870d) (k 8 15 0x13524b0d24aa0d4c1ecddc18ae35b2e23cff1524f9fc27cfeaba2cc7ad8c1678375ac5f6f663e0cb5b064796eaba2d53a3911116576c74d8f8a99fc15c7f3fea75b08b9888b9aa76aea831f2d296aeaabd1c27cff5feb6a3dcd972b0fe2bc371fe8e67ac68f83fa7ca9435974305313e90a3cb74588b2785fa6eb5a86c11ec8f2dd5e2b4b76391f2de94a6e53d198fc85711194863e5b55792d4ca991e53c36a3d1f6385567cfe25c7f4e8f260847d0247d4ca9ad73731d172b1163ea564ae3f3565ccc4f99e264fe5792f47c8f8ff2b50d969b)))))
(br 153
(br 33 (br 109 (k 5 9 0x9d4f8be3fb2cab252558feb723e7d87f1ec7722d965bb1c4ad25659f697) (k 7 15 0x12127e4a8f50d1f0f647a86bf08b9092f54a6a2ada21ed8efb256495f70b18e459522328fa865966e94c85714f9218e8ea568b6c957d3ed299a8ab23c88a628ca5c27ebe1ecaba7b1c8b063a64a91f4fea788ca427b5ad17379592b5be2ecb)) (br 17 (k 6 11 0x18e5fbec22d1d908a9a2e568b98e1829f21c9716254b1c60ae52929b2c4f853958da14d163ba6a1325363a2ebb2524e853638b65d92edb) (br 9 (br 25 (k 5 7 0x42cfb36c5faec3c98245b2caf0ea0ea8b30596579228f) (br 87 (k 1 1 0xbb) (k 6 15 0xbb1590ed172fd8e1a2c7b78ca55a528b1f6a19754ad968f9e44651f494652ad2965a865f9f75111947d3523f2b65a165f9f76312b45d767d9b632cfb3f92b33cbf2acfb5f52945b048f))) (br 41 (k 7 15 0x1feab33cdb2be7faec1163cb1c638b6ab4a63222c5dc84db928a9a7c8b53c4fb1c3c98eab95b2d4309f6592e679762ecb732d561966d977114958e2edff1f1214d5175dafc689b6959763458e36dfe5cbec929728f11e5f976af) (k 7 11 0x3057e7b50cb71254dc963a93e8f1565798efb1f61d5570b26e4dc5e4dc76238be31c8b8f8c77db6c3c93a0f71947c8fcad2e1569d1e49e2d92f47c8f1d416d1e1f465238d69f45b2c4fa5e16e9f3fe5618e45b2e3e7d83f4d51731c7b4bd7ebb)))))
(br 161 (br 25 (k 6 13 0x2d3835ecb51ba5cc7ccf17e7f51c295ae3d92b359564bb6c2ddb69b2bc1ed6e438875593657bec2da568b91f908dacb) (k 7 15 0x15345c2d99e1b4cf1fcbf5ecd72185ca630d5d96d374b98f8432ecd147d36a3cac4f97613256aec7f0a6b70ee3faae3e958bb13c5b1fc2da7cab6b8d74b864d3e2d92e5b976a3cacd615b2231f2199cbfa3e929fd36db16e6d83fa42435595145cd136cd614f5b956dbb79515d821aac232db21adcbf2eeb6a3bec8fa521f63e9fc976d87d264fb5489097699184fb868bb95a2ecb)) (k 7 15 0x47c8f925555294c51fa5a9ecb13ea799e27ccfad87f1ff5b658c1141709828ca428889ac4519bab2c8f12165a6e3e56cff2bc27d96ad9bb1f5dcac0ae8b1fd96958cb19dae1971f35d3f0c18fa2d561726732c7f4d95b47d2b6391f2b55b4ad575db6c484b9928d79caae2ecab55d8231ecfa7d6f24294c7cb1d3d970b)))))))
(br 153
(br 144
(br 127
(br 109 (k 4 7 0x4dc60bec4dd3e47a8e5dc9557) (br 97 (k 3 5 0x1a32b12307494bb) (k 7 15 0x47cc114e4f91e25c941824e95f5924b474fd4d229c30718e2dd4d496562fd228ebec31caf29c6395eb77da0c474812a5f69305c9332583a921645c94eb6aaa9fc1c2d52e561325cc1e6e4bd072ddf63063e304da1ed8ebb)))
(br 148
(k 6 10 0x3049932d3915d51c8aaa86ea2e164acb7265865644b8fe9f4ad9651d3950cdd4d4bb9ba9adb5555dc1d49)
(br 155
(k 7 15 0x8a57d6539384cb1023052244a32205321fd3f1dd72bb2729595e5db0c95ac65c4bb15244972c1ab88ea9ec9b0672614891c4d1a19394c9393755750d935dd6e27f2b2264a53d96272591d4912ee0efb222499866d997170564b25c97f115d99692943496ab1f)
(br 169 (k 7 13 0xa79634fa32cb25e88996bb18160d965b54988cac9c94d4e549466ae2323b9b6c11764a554bb9793955c5d94f2f4c89cd3d19232b6aed96fb2d646567ab92b29b4f65c2c65a33171c257b0e4e8a711695aac55a5c55abe1619f2b245f62ac54cad8653ca78668f8fe9f1838fcad9707) (br 183 (br 143 (k 5 9 0xc314f466c6cb36c911969f1961164fa74db204b960a5abb) (br 139 (k 2 2 0x41ccb) (k 6 15 0x1251a25fb048ca9ecb1392db4f56489465822764a4c8991768ea756e565110ca4493fa7a04db5c911494b7639632ed96fb23c3a881464892657630d2215ebb5c91f07))) (br 99 (k 5 10 0x32cc5c452507b88a4a2bd1f5b8a6a229cd3d1f65bed2f42d17) (br 71 (k 1 1 0xc3) (br 78 (k 5 8 0x1f6c1495110e19597661c1ccb01ee0e9f5d9967d952b9) (k 7 15 0x20e8fa7c2453ea76095e0af60c1d1f4084fc1d1f4652f4caec83902fb08fa7d2e8e8c11dd76cb11f2be56a393e5d85ccad4727cbb83845906811c46d28441aa46eaaa92c6413f9597653839068fa2e538817dae58214e42d4147d3e734ecc30dc4f16c41d3ebb17e4b93e8b4c88fa7d96ab)))))))))
(br 148 (k 5 10 0x344264912b5a2639b641cb1b44c736ef2a4a3b13) (br 112 (k 5 9 0x8fd644ccc4b8aba68c945a48d33e267d867cae3e8bd248ea2f89) (k 8 15 0x1ff13162448c7b4b12ac8b14c8bea6ea9b0553312268f883dc483e1483aa662b923e92d2447531bc892cc6d242d073eeb250d2f25ec723d6f2af53a091345cfb51e92d10d17da2683a4a07da04a52ca632b4fd172e298a448398e165f66d986d1ac883e1579125bc8bcda54d5b5252ccad475644193e25d5aa3b4532181725795055940bab2b29b6351c44cfb32e563b9174fe0f710c15b6563ba0f355c86da6a8b9a31341c569a248bec3fedab4a82346fb56d07ac9415657231d696891398cac50df683a6265d1d5311))))
(br 156
(br 144
(br 163 (k 5 11 0x54d43286a7a4a35d4f50ca5c95822ed4f658af2ed3f58d438398f0b4dd2f) (br 148 (k 3 4 0x13f256859554d68707) (k 7 15 0x182a1a5e928af83bec4ec97a769fd4ca4a4b6f0be67b1c8ed8449aa661860d8e7f377d8b19b67d9cc659b75330e0f651726b93e6d90636d4e2e4db274d74649f5d91627f190bb36df66bd0d3118d576c2a9cad8216160ade9717ebb2be4a256970fb5cabc55a1abb4fd6e5bd4f57c2ecb736d73632569f88b26d5f530ab36cbb5c94f4383858d3ebb1cc6f53d9613f7da64bf32d8f0b)))
(br 99 (k 5 11 0x222127a70ec6f42d2e384a94454a67c4c33dc219f135cc943d99e4dd3f4ae22fb) (br 93 (k 5 7 0x48d8d594c485a227d91736c98d0e0eb91f68bb04e1) (br 87 (k 5 8 0x889729492960c4c45952569c245d830b0abb04538ba1a30552fb222949c2c3) (br 159 (k 3 5 0x3ed2f4ad1720f0b) (br 63 (k 5 10 0x25e1a9a9b7134dd2f41c4bcac1574b30d3b36ea225d074dd254c6cb17) (br 171 (k 6 15 0x2531330c13eb7c4d2f32d0b41e1a9a8a724c9f33ccb42e2e19f0b95929618812a489b05296da5c42e1a9a93e6da5673) (k 5 9 0x10b36cc322e959f6619b697083c353188972949c2b525e6794352561b895350d0f7b))))))))
(br 159
(br 144 (br 133 (k 6 11 0x534b92a61b6fb29cd1b08b1beca760d53ab8fb29d1734686c10409b6bb60820e3e8c9f695b051663a64b8a32608a622eab2dd6314e55abcfb36c8baee862fcab51c4fabea707) (br 125 (k 7 13 0x12f2da9d8b9ac72b5c45cb5cbb888b6aee9da664a0a7a9b5cbb4ad7326e88d8d822e55930d5383d9441d116b943aa85a52f41d02aca3263a64c15dd44458bb29d06498c14acbb8895330e0e132609076d4ee4b1f) (br 109 (k 6 14 0x2d688a645d82faeed6c12dca384592e4d9cea6319870758c5d95924abb53e3f434ec8898250d6383cac9298230d5383bfd17) (k 6 15 0x24b1f4bd171323d96e2ed26c9906b18c19485597263d345dae6b194970c463e4d85c9528fa52b19ce0f2b54c29f595dd4d4a4bb8fd0c5356e928b295294cad5383854d95fe8ba76c3)))) (k 6 12 0x286838e17fcac4ae0e7fa2ec3286839297fa2edb0ac92b54d94acd6e222b6b7c451768a8e8f8ada8f0d47d17345c2a4beca68989a2915ed57609293460f0b))
(br 165
(br 144
(br 97 (k 4 9 0x65a2e563ac7d173fc68a5245952af132bb) (br 161 (k 6 12 0x5b9b64dc2d2f1634a63f2b19efb12b8fa2ecb0b78a6c14b5638f917a8a52bb06d1dc9f0eebb8599609f559771f959cc2ecdb8f99e949fc45e1694a56af) (br 73 (k 6 12 0x18e4949f116d765c7c13a969726096bb1b2e3ebb25622cbb8fb6d1712f24b6918385534cf45d37b28a9cbc6ea925499f37a8845cacbb8fbec14f1f609f6a7a1aab88fabea7a664b0b) (br 57 (k 8 15 0x35d1d23eb1cacff1534ae3e83aed3b23edb2deb199e277638fbec60aae4c60e41ec70b2ae88a5e83907658fb42d2b26e95c1c8fc4447d969dcbec7b32567f9769d92f23f2b31cbb474ff658cb58df7a30b1c7d766ba3a958c725dfe55a7647db613bb1c7df647cc158d072de179320e6da7641cb72c66bb2d3b36e3e85e0c65a5e27d3a2646f29cfb609073eea223e47cacdb32c9294f4a4be37c2cfb458fb3f8fb42d8e3ed5f73) (br 33 (k 5 9 0xcb42c6095697aecaf2166d89294d4d5ad2f44577532163ed9773) (br 185 (k 5 10 0x25247ea68b5bd5720e978cb0a665aeea6670dc32ea6197534a5167f13131b1caf) (k 6 15 0x1965dc7c22d96a79a3074ecdb45c83bed0b08f9f68ba5e959fe530d73ed167f31d9623f2b4dd174ed5626257c1cc185883a76b8a2db624a535356b55d2f444305bab4a9a98b2d7753)))))))
(br 99 (k 5 8 0x65a2297d8ca6892c7e6267d4c88a4ac28b9a68b7496b62a5115299f13) (k 8 15 0x24d3b4acdb2531330c89b0667aa661dec45d2b49936859866d94318d831a294c4c979975330ef6970e14c4f64499e8385c9531123f29344e11c2fb4bad43ecff42d26a18d12451d35d7f2932b8992961d5c619b6344494454938529bd90b51d2bab929344fb3856a19e9130c989118399eb5459cc6794e4d8a3a3f2b4ed56256a91dc8fa0e9f659176d9862acc34ed2b4bd1736cfb33d07459fc16b51595574a6269d854d45f6494b72d50785986af11736d3243465c5c88a7dc24c5729497955cdb4d4b1c5d82bb)))
(br 168
(br 99 (k 5 11 0x1525c54d88a524966267c4cbb36cfb1179d93b4ddf721) (br 87 (k 5 8 0x44552102928a160a2460a22a990bec94a221fec634529446f6444c1ab96b13) (k 7 15 0xa4dc5635fea69da9f1351cff27686a6b072c66193e8ec5c68a6a8ba4b2f0fb97a86a38fb83a2f211c24fa866da6294943888b1b2d1741ca18c144ad2a494345d37435328cbec8f8b6ab31fa1a2edb0cb2bab1b063e8bcee42bb)))
(br 171
(br 144
(br 99 (k 4 8 0x1377da5e7fd95474a46596f0b) (br 87 (k 5 9 0x14cc32ed174ecff09354cc3182a9b2bec5c85ccac55ac253973196085cb064a14e38d0e0f0b) (br 69 (k 3 4 0x3eca3a770b21717) (br 63 (k 4 6 0x45c41ccea3a5245d82bb) (br 93 (k 5 13 0x4acff3ec32c1cc6353cac9b41d3e27cfb37c2c85c5c85c3460a2e869b47fa2edb) (k 5 15 0x4356724b434ad074fade135b1d0d3ba799f0b4bd173fc58ecaa189dd3ccf85becb799ec3))))))
(br 93 (k 4 7 0xa9987173fc61c1c31dc25cc2d29) (br 99 (k 5 8 0x222a4bed2f3fc70a822f8e12e531adc4d0b11342d2e9b99f29) (br 69 (k 5 12 0x27cd72767da0e5b4accf51d2942c526b6a3a1694894689c2b5113b2a1694a8eaf) (k 7 15 0x4bcb1d0457e27313849593e97d6c565a2a4a2f832622e6237915bb893e27dae8e89793f5bbddbccf20f471434ed5352626a39fe1831397ca470c2c44529898e1858a97d986af20e89a1697a561f6d12169f1867da16a9579cc2e4a988ab20b9b2c4d0798a927090745ede67907a39134bcff30e5222661d952951d5e7f)))))
(br 99
(br 150 (k 6 13 0x11325686a2622731589525bd615c9534c54d5bd6190a52cb159525a254a52ad12b44d534decaa3a5311256b894d5a55b28eb4cc4cfa9af7250cf899772f) (br 151 (k 3 5 0x58e3ec9cacbb) (br 146 (k 3 5 0xfb2564e92b49e1caf) (k 6 15 0x42cfb095aba33a9e5ac7cff3eec618d3a47cfb4587dd8c8b2169a9f787b0b2c65a3c7da8e5240aa6eab363a4c7ccf4a53751e5711))))
(br 177
(k 7 14 0x566f6436d25ad943062683a772951c5ac2c41d174ed8622283d95f6a38c141e172108ba6529122b98890d45dc24acdb45d8221625697a2e3e8b9f6c104f8c69922cb58f90d7f91f50df6cb0ff3ed8270adc4ad4d54cc345cfb8fa52a3c442e4dd4a68697a6ea3c1e42bb)
(br 93
(br 144 (br 201 (k 6 12 0x10b41c709024f9b69d21627cdb4edbc859f69d8993ee561f67320c93458c6224da8b8ff42d074ac934f8b6a631f4ecff45d074adb6c112960a2220e7db04e1445028b9112e61a4f9b72d) (br 207 (k 5 10 0x17b8fa567d92b85dcc85a8e932d6bfa9a0fb60dfd6bb7a5e889695353165d4cc3) (br 213 (k 5 10 0x137b9cacdb42d3b2169323ec195ebc8fb27ede94d0cb5917a1a5e889174dd2f3fd2b65d4cc3) (br 219 (k 6 10 0x27cdb2a661cb46596e88a0e2e51196dbc42d074c8de50df64f883a56992166f6da2ec108bb04b741d294093eaf) (br 87 (k 4 8 0x7da2e949164fb047d98707182b7) (br 96 (k 7 15 0x196839b6859f77324c3eed2a6aef530a0afe4fa64a78fa2e7dd0ca9b46a1a5c8f9fe8ba0e97a6e23e978db7fdcc97d4e765052f4ddf613ba0abb1f4c52529d374bd073ee876f11f41cfb45e8650ca62165f21cff4988fced374bd2b3ed07cf1265dea61331f29d173ee8610b3eee66724d431b8fb4ada350d2e4ed0742cfb23e9ba5e8394e7dd0edfc3) (k 6 10 0x1eccb2dd1141c51e9a4454a6e94330e0e54cc34b88f9f67fb2cb744507b7a74b4a62a69535ca232d))))))) (k 5 12 0x4351736d29444c10c350e56a995986a2e6da925c95350cdb88a537b))
(k 5 8 0xb9aa6a1c84838a19f6c12870790c2c7da76c325298a9313))))))))))))
  · exact (br 141
(br 99
(br 137
(br 103
(br 77 (k 4 6 0x1e5a2a92523ea4a68ab438525308fa8f) (k 6 15 0x27c6712d9296a3e9ac3e91c4b94c10e51c5e4b882b5464a3a4ed12aa4f82f5fe8e8f94d82339aa3e870ad47d47a4cfb))
(br 110 (k 6 12 0x95b842acbf70ce529444a10fb26d3ab923270a445c97e4ad424588b52d5e20c5947475204a126556659f6c10fb1f65248972245331f632a9) (br 96 (br 109 (k 6 12 0x2ae54e7abca5227d392e491a3e3c438fea387f4c8872456a2964a2f8994951f7f094d5d374391952afc464c25492eff0bfa7d47244ada0a231f) (br 125 (k 5 8 0x46abca99228f97e59d5357a2c59d294cd535789f2bd1f5ca0c23eb3a7cab529fecb) (br 101 (k 5 10 0x13755d5359d3f8f1324788717d6b7f27aa3a3251e568e95b2f1329296aff15d9e95b1f) (br 69 (k 5 13 0x24ebf04749c7f418ea8eabd2f47c47d7e2fa1ca505fce54b3892a4b84febd5b25d2f35a4c8f) (br 65 (k 6 9 0x2866693abce12724b8a94e49799a4c4789e97a3e5f9569923a2649d708b12851d23525579842847920448a3a935792ed1) (k 7 15 0x21d1f2bc9f1424c8c64b94c470e13f92543afc5a9322ce21d2a508e37f03d2a53f9f13c8e93e8f0953a93e48abc4bbfc689231f298750f450ce4715fa4c16a99a1ca510e4bbfcafac8b5494d19688d345aa1ff2513e57a5e4bad457b45266b)))))) (k 7 13 0x5ab84912c4a9152d10fb9c953191965691e2c47e2f85ba6c932aaae87f7f23e5e36c934f9112e4e1136d18f86da64ad2ddfe9731e689192a5fe18c430e165936419b67f1b68f1b6ff4bddc2d4531747123dc2549a247c47d26459569909949916559c445956ad1528f4bd6c4e5c2349a209e2f95f393c82faea9d899a8c64b11564d9271109724d32d154911474b91324fb853a36d22a5))))
(br 153
(br 157 (k 5 10 0x2cf254642425ab84a92948cae5766dc7c294e12b63ecb) (br 127 (br 109 (k 2 3 0x1254f51f) (br 93 (k 4 9 0x1291492e4f64bb0a52ab71f242fb) (br 73 (k 3 4 0x23f2b20cbf) (k 6 15 0x2b4304b12e6bac989e1ec234b952fb1f75b07725d5613c9729cac5484629afc574a97d98c305564bab65f9ac0ee97375f6b9ab6484e18f97e83)))) (k 7 12 0x8cd7c5cebe8cbed2b2568f0bb7d8ee9ea573f12e49b3c95aaa56ec71f15533cbf7da7a32cdd4a455b465662e4b1d1f69583dd657249a16af0cf4fcbb9586113d394b46eaed7e858b18bf5f4bd9607b3550ed994d3755bb1aeccb4ae3ee1)))
(br 73 (br 142 (k 6 10 0x2a4912d4c14b4908e19597f0d14a60b2c60952dd1399ba566097e68c944d8e186854a4e52a6da22a5bb83) (k 8 15 0x4ca2f6312e9f99e8726c27c9b51e22244b916a3e916caca45ac463e4ada22d5175e4b93461a18248b2a995047d346324e49115333e72b92e6a9c64d192c9c1064dcad3793abc95922a392d3042d53685d74cb1e90b32c9e20c45d8296b2c4fc2c91938a513245c646099e9faa725196dd9c87b375761071f4bb8426cbf32d329e860922996e890a64532c4c18f919152dd16e7da081b5363baa491305a211f3da6cbf4f4609525da7acb5a8aadccb9c9c14e4ec3d4cbb25e4aff)) (br 65 (br 185 (k 6 12 0x1a2a94e4549a2ab2a254892c7d5190a734d1c22e672a89222651754a42dd0d1445524ea4249d22579726d92b7fcfc8b8bf47dc257887162e1659b6c1) (br 169 (k 6 11 0x92a4e7fd6c32cff92ad7672fcd115b4d9b6b391e4ecff56d794948b65c64485ba4b88710ecb36d832b169d18c1386d62449b3fca63e916183274853b3feba4a64b1f056a5d3f7f982579bafb) (br 201 (k 6 11 0x11d27f7713747d36bbb8495a6e8f9f68b9b7272569b9f6af4ecaea42b59a28f9f6ff2b6b391e658ff2735b4a549958ff57df624f5b9b95d3ee3f63) (br 209 (k 7 12 0x11f4fc47c9f7d8bf5dc9c264971ecb793a6c65a6e8fcec6e9831d2764d92e939768fb846e9277dabc90a5aff06db047fb749797eb3aa34d3f8fb4de8e3849b32cfb2e527152689f648bfeb63fd76574ab22c93bee3f63) (k 8 15 0x4da928bd6c4657f673450d06d22e1acb1217f8dd306be56d3e57bec6e8a26092e1ec975daf2948ae1c32f5dd5745cb949c68bfeb72b28eadcdc4d9826e95b306ba458adbfc9b49df71f1c24d9767d95d5ad1f1f4d13ec244af458fa7d9a26da69193444b5274ad217fbec49df665c7d2e4847fa77193445ca431f9f8fb1727fa75512448caa47dc85ba0618f99629a2e22f27475f6b92ac132dd14c8b47d568bb8449df6af60e0c7d9835ac7bad87dce48caa5216e96b45cd1494fb6093747e7fd3068c650d5f845c650d6584b9fcbb0d17fd6e5625a90bfca385e3fa7caf7d95b9b95d22c7f93693bee3e22cfb344575418ca2e689f67b2328b9a23fdf64863e970b94e8fb9c95290b749092e9c8faae9a28b9166dcfc47ccb14d173ed7255895a3eab708fb57b0707c3))))) (k 8 14 0x12b5a55b3048f4fccf0b5355362fd1f5592f47d963544ba6576e12bc9096a294b54fcdd25d3615a4fb2c6b1dcbf6d9212d53f15a975dbfc4a45ac44e18f91f689ba17e8fb84d192868aa4911b6c18cc9c374ffad85da8ee10a6659baff2e63e15e3fab626c8b679833708cd6d366da3c3fdba6096acb1694870ead99eae8ff68c7ec64649b54ccb2ec4bab69f9966e9822b67b304dd25cab0b94baeec64f706ff13e4f5feaf8b93059f1d7d86d996b909b23ccbb1a3ee12bc6ea3e1bb1fb1bfc3d9965d84f957632ed3f7fbeee663)))))
(br 90
(br 93 (k 7 13 0x2b2d730cff1971d24483a5690a7265aa44852a4840761a814c81af2b1dcf72123e894a4205292664224b21a091d4ee73076d8a90774ba0f214e596b90c32e4ff8f895102ad112b70d622d12434ad245024a936992ea908aa48a846d8ee4aae5ae49cff65c444c8a4c7cf61ec9790814c6b3da7c3da2e5625e2ee1) (br 109 (br 92 (k 6 10 0x95a3e8390729a661cc6b89847d0739a27b11ae83d8cfe9f08fa0e899cd3e4387741c5f3fa4c1fd26cb) (br 127 (k 6 11 0x9332cab4fc4999655d748fa26a1dbc476828898495d2d270389423b9cc6149d3e1c49f559fc95a2697) (br 107 (br 49 (k 1 1 0xcb) (br 41 (k 4 8 0x2644f90e45a3f1302fa7ce645d4c2dd0ccb) (k 7 15 0x4ac27a9f21ccbbf86893294a7256a7ccbb78a3cd4435f9474ee3f1311f4fc8722c9ba3ebf3999773047f46c38be734f84f9cc961583b97e7343817d3e7321913458a3dfc8b5bd3f4b997530434f90e5bd7f17d3f4b99743))) (k 6 11 0x11f024a7cbfabe49d7f2b2b6b25048fca6da093358f65f9429f13e9595a8734c4c83a6e959964a56f2fe271d09583a6e9389f2244695a4ee14b725c3996e4bdb62691)))) (k 8 15 0x2fc971271fc7325d3ecf1298e873349590e4491e4894a52222294d2d3557b443d8c69992924f39446564ad6d58d13a9894a5a88cad2a1cc4b653434cc57a3a8b908248b29f12e89b3c22d3e508c293afc4a53eaf1163595eb7688638b84e4b94fb849523a7fc85171fe57a264ba4ed149bec54d3392a7aada6e35ce18f9270b1f653a3e83851d1f398fe5787723d16e19589c8f25cb866a2568eb86428b80b50246a7c7fcacad1217fc744a63a204534fabda2ab1ae89a3a282d71651d545114a887102d74e49594783a6f1d159475ae8b90a2ecb)))
(br 87
(br 93 (k 7 12 0x41d2a4fc841ff0790aa52946511107bba968cb048c92145c54c75825ca2225654a2ec16349193986dd05ba46221cd21112951164a913176089098248a0572d7016a96c119df625d3f24d338b92545c56becc3868569aa8321ab08896eafc9b2a6418e6d71064992b45d8256bed161331cc93608cefb26d3ee1) (br 133 (k 5 8 0x92b5d3724c1cd3ba9ac69991d3853549c1c27e0eab) (k 8 15 0x52c0b95353f359294e54a96cf152dd12e8c89f474ad246962d35d5349113e5292295cb4ad9ab441c25fa261fd0647cad1649414e0f330c64717c8b4dc70a0c4cd9f134f8dd33c67a2d52374cf8b84d6269da4eb1aaa754b49593589a0c1065daea9a26869224a996a7c4cc79aca4244d5294c75a2ab2ba52cdd0e6999165635cff09cccdc26bcacdd36849a529999e2668b41cad020dd49d262c4dd4a5072b4a84ac744752eaea725888ed9551a5b8445906d711636b76422431d2c5132429fb755250c3f94e830b92a63ac5961aca4e938b91d245191435cd53358e667894c76677723aaca4294d84486a29e91394d2da2fb)))
(br 84
(br 96 (br 127 (k 6 10 0x2825da332b4849583fcad2153911309f6cb11995b749589d3753244d1f99b6c539514863aa68a73695ad1) (br 92 (k 6 13 0x19f132ed756d534dd47489cb46ea7616c2db6cbb094969ba7fa09339c9840a567c74dd90a7efb0fe24a4288c5c6ea169d976a7) (br 137 (k 7 15 0x4f9334652995a8e9c93a2d1b6949a24a656b69046d95d4f5a31d09723d1f6d97e658fb67a946d86d689543991f0947f1b5336d84fa72aad64411a2a59a97c6899e658cb45845b6c4594f350aa36b44e66911f0fe4bccc8b265b687) (k 5 9 0x1074f52b4cc8fa428c88368883d043ef0ab4adb214e63aa5053294fe1fc4a8e89327)))) (k 7 14 0x13f49cffa8ad25ca671924f291727fa3b211fe93c4412519546d288aae16324dfe8ec1e422768eae6663fd27368ff2429f1dd4acb14e9f856b0c51e9aff187278f9192e5395285cca461c648e9fe61c860edb0cb41d4a0a51f64248a823d1563a26683ced72464cb4a64edd))
(br 96
(br 104
(br 107 (k 7 14 0x185271cc6314e5fa0c1124911a5b48446a44419fd3e4a83fa4248a7c4fa3c4846d154e6bf1229084a478da8b50845c643f9064591e692654a2948d4b89f56b6c4f92e17e4bc4d162dcc6359062fce6fb) (br 127 (k 7 14 0x4ba9ca691ab19591054311e69154a59585f0732fa34348e6aed353e4863a1a55aab0e6368529424651a449cc398b26d55afc49a565281c5273f92f6d5fd5b17d13558611135594a735fbec0be7f1dc8f5591d1546d50895a86ab2852e13e4a9295094a735f95adb) (br 82 (k 7 13 0x14d4dcaead25a66b130972c8489024592e5989913484735909320c8b33ca72aea2888ccaf38153455af3514464e690fe899229913723db641a264b88c9cd271847f5f94e51cad55cec9696dae925a88acac2ab42cfb4c899126431d) (br 142 (k 5 12 0x2a359264a5ca41cc8b5f91a2fe524492e4c889155425395a91) (k 6 15 0x36a84ad0952c75d11a4c92b2d07a269542848d256b2156338d4f94e1592e91a3a8835d2663d266551b68e57c506b244afd194a6560892653e94cb48d25c6d0daa125aa74895b1317f8995b3b)))))
(br 109
(br 139
(k 5 9 0xd72e46bc2d6f1279c8daabcf46bd446ea4b2144533)
(br 69
(k 7 14 0x11f59d3741d395bd2d13e56a722ab594e4e60da73b68ab13e3aa1cd2147aec64b7ce54a2ba5a6829f11a41add23130e26e87f6593d1771f4dc92e4d0632c9baaa8ca3e83b9937b189f27495264cb25cbb132b739894b3e96a7c3fafc296bab5dbc88c7c97898bb25c5f2b53f31b5c3494a27cd71a487294da35ca53f849c7c4fc4d37489254dd11abc9c9f84fded3f2c35d9c913949374ce431d)
(br 76
(br 144 (k 5 9 0xca2687a8d2752d12983a322ee3e5f996ff23e5fa869ba333b07a2875d2e87320d3ad7) (k 8 15 0x13d122dd2728886e9fc969bb69a08a6ada969bb4148941ab85c94b8d17252da557bc8969ba8fc4cff9982a9115c94a7f177330ee1448ab2154a54eada9e8154fe2da66b9274ba6ea04bdaae9992227d4729757245339494b2448127aa5ada6e87f16d1341b494bbc8529fc5b244bd92329b093d4a48dac9332454b37529a882e87b6916d8d24533376321fd612449de349d97f33376735d0b9634fe998925287a1743d2a8f232ca53981cc615ca7ca52dcb695))
(br 48
(br 136 (k 3 4 0x1591392b62733) (br 160 (k 7 15 0xbf092ae53e568a523d561a4ff2957e54525ab8835b96c2da5c2052d4d4b6252ec14b5d2e8695467a5763a25c956e8952965a7f28e9c97656a765bd3f8e91f7fccc9688714256bfcd227a56c64591a54a6d) (k 5 10 0x56dec95da58d1733304f25ef6b48369bb99575353f8b797e3f92f1357d3b4766739)))
(br 146 (br 27 (k 5 9 0x1134742b6523ca3290bfc5dae4318e6d708fa7cd713eab32ce6294bf3f899bfd27474b935d7653) (br 20 (k 5 11 0x4b46d13b20cd7476ba1fd335da972915d4d6d2bda673915db4af644cbb99c647f9af21) (br 41 (br 86 (k 0 0 0x0) (k 6 15 0x735291a3f9769f2248732c5d8fe46afc8f176932529531a94a72ae892ab939998ff90a84484e63fcda93976ab)) (k 6 13 0x94a3256a7313272a0c744791246a4e4b92a4853a2349525c9d5d94256bfc2ec63a18e64a626d70e66e9424e5214e976b9)))) (k 5 12 0xaf8be9f899ba8f97e659cc2fe266ea573911332d1f4f91e5f9fcbb))))))
(br 139
(k 7 13 0x7dc8426690b2eb221c65dde72b1a22b9133658cb5cac6a512627c8b15a97658fb5f8b1aeefb494dd5db84659bb3b1966e9514e5f727053a7d065f87dd4c83458a7256634849ba7a8320e95a5f6304e71a7fbfa7e90d0d762ed96d7)
(br 144
(br 69
(k 7 11 0x1bab6b166593958df68388930b59265192d76351e3e2fd2f4fc5fa7f3333c4fd76a5c7d4795b8465896d645394b6d4eea6296c6284a72dcc6585795543b97f254dcfb41b5c374d7958d79b93f4dc43a4da31c252d8e0f1d)
(br 74
(k 6 10 0x2dc39afca70d75387f4cd3e3eca74bb2c25d965b97e8342c384e63f90eb18fb3763a32dfe932b25c87fae4871fea5659199d9333ee3a264a76b9babb)
(br 59
(k 6 11 0x9f14a7f89f4caac558ab4bccc3fd96a71ec55a0c7fa3a489c24fa4c27c9711f4f94dc26ba3a4754ebb0ab2648faee9f2dcb17094a6b9fefb)
(br 54
(k 6 10 0x4fb2c559765b9225888ca729f298831fc4fa25191e5397db8417e5332e4a53cec13e7b20df685976d7)
(br 49
(k 5 8 0x23a6e9c26baec4f94ecb2ee39ac69da3a7faac679962dc889625ba7dc24accb7f839a7daefb)
(br 44
(k 6 9 0x47d4d475193746b88ea059649a9c9693aa68d78ea642265a35d3a6ec944b45d375c2528a58e92d174cb7f89f33daefb)
(br 39
(k 6 13 0x4749d23e9b9066b9969f1634ad397092233cdd3863a1069f2fcbb2ddae4bd3f7fbec2fcb77099f6b1c28e8ff16ee17dd04acada529ae2ec935cdff2523a20daea7)
(br 34 (k 6 12 0x39a7c5393a0d65fb853ebb13f0b11d539725884b9ac7f1c53ecb04b49d40963a3a6a9f70a768e8cb7faac5c922b19fe93) (br 29 (k 5 8 0x9710c14c334fb2c0e6fb29d3e931ae8312641c2c3754e4e873274359fd3ebb) (br 24 (k 5 12 0x11914b5352d4e5c27f9aefb5047fa77251960d69d1725d40a647fa76a7) (br 19 (k 6 13 0x27652a3a7faac20d3e4b91e5b97e6ba648e94a7f8736ba9c4fa3a5dc2c1cd32928811fd4ecb2b2c58e1bb87362d77528a58e89f6b9337fbec2f8e64894a3763a93) (br 14 (k 3 4 0x70a3b2b23b3f) (br 9 (k 5 10 0x55926859967323a9dce4538a74b10c13eab20c9332ce6ae91d4ee727f1ba14e569f8e132d3ebb) (br 159 (k 4 7 0x8e9773320c9342c535c24e9fe6b9bafb) (k 7 15 0x1cc7f9ae974e435912328a6bb23e8ca3a14c8324c709cc91232a514a709971d3fc41b5df614a9d9fe8d2324d2764a384d71763f87acb4c8cb20c9353a7c7f9ae4ecff11a96c94ac922529fe6bbec659569929d3f53)))))))))))))))
(br 149
(br 74
(br 150 (k 4 10 0x5ba7a92b1341604a0de489a3b69125a0d6561) (k 7 15 0x11d374fe14acb2eed219e5bae4a544cff998a53fcda14c8322d1348d044c8cb20cfb5c9265f8beb2cdd8c8be89d5746d47682cb3ecd7ace04658cba0ab36108b899fe4897255d136b8a1b5c5892713b4ca44953322d96106b733c39916bf7db84de8b4a823dd29194a489368e12e53b11))
(br 64
(br 69 (k 6 15 0x27c5320c8f5599e5b8ad274b71fc875d996e10ad70a4432c8f7099ea50e11fc8f4bd5653997130c639a26d727a949c31d) (k 6 11 0xbf25df6678a653a4c831253ec9cccc4c9f63b9fdc2ab08324c979293923a979993253b2c8e92570996bb))
(br 59
(k 6 14 0xe6384fe4baac8324c184fe2e52735d2ecb0e61f637b190e3ee4e8eaec11aab23c99274cb13abb2b5c22ecb729ccf4889290665b854a2bb41565298e9ae8b)
(br 54
(br 69 (br 107 (k 2 3 0x732ed13) (br 137 (k 3 6 0x12f23d56e1374cb) (br 82 (k 3 4 0x1964191ee1) (k 5 15 0x4f9966791a3a926438f25b9624e84b21d5a47b845b99e5391e91)))) (k 5 11 0x7f16c6794e89a4e3fa4c831194e535445c243a4e7faac4e64a53a66cb1c26594e3ee4ebb))
(br 154 (k 5 9 0x11a5693b251766129c6349d4e467d752d709415e5114e64e44dae8b) (br 174 (br 49 (k 4 9 0x899ff2935ce14e49cd6c5b94248d04899ae8b) (k 8 15 0x4fc459fc9492424dec8e9fe70ccc37632b0a535714235e528c94123c692e5c25dd279c8c420c8b7d8498fe8b659574cd763b17235cff94941aca325667227c4d14cb923dc245226a1906398bb24c419268b3f91320f860994305cdd47c6e2c25091341115190fe45ca7623ec3722ef61bb194a4924a6ae23e41bed224f1ae7fac216e7f22c5b917691ff33246822ac912c4a525a9ea3a9f7087f5a4914ce7259)) (k 7 13 0x2828ce3444f1b39604b48fe9c919abe942ace18e9542ab32bdb62475194e71a968a73ec8bb494d4752dab91348a66196a73ec225c28e9ae8b30270a3256e737b0b722e825056baca228cda4b4a33570bb459f69123a7fcccb229c5da648b14e3851779116fb1f7571f6914ccc785)))))))
(k 8 15 0x3fd27a19ec7f916634cc18daf531ae83081445c29da4e8e9feab18b70a4e7fa4c8e919445fe2fcc5aee7fa4efb24a99c7dc2bb23e67c2c27d07709225c9fe06d65a7c63899ba09789a4e13936aacad70a166b83693c3d27497659769f928d724c2e626859ae1fd965da7d4e11923e8cd04bb1392c4da5d95b25709ae9f3082333d24b1f41d3ee126e6ec9c28e8f8feab2dd3e0b6368873fa669f659bb13065a7ea632d06b188fa7e265db5d1735))))))
(br 150
(br 136 (k 4 6 0x484448d29c9b49b8894e49986a44b9) (k 7 15 0x9f30b2c26a643cb544c8c46d9961e5aa3d2444aa74908da48456a7a2571f57c9f52d656113ab9bb886a6a99d64acd84b95245cd5eb62424fa640fb185126d86a42d509986ab6d208f9fe9bccd57a4b0ab0cac526569293f21a6b8435cdb4893a4ad1770ce49aa4329))
(br 144 (br 54 (k 6 11 0x2325291a3754d9c83da94f226c752dcd51e47d2c8b70f52f444533552227c459024fadc30c9f5bc4512e10a55351124b076b8916e8d73fd96a1) (br 72 (k 6 11 0x973845ea9429511285ae474bf6e91722c3b9169d264972323fa7dc27b0ff5093e4cc1c6ba3a25ca55351d275c2b7026e92491e4596e92e4347d474dd5ca22d5) (br 60 (k 6 13 0x35cc33fc54dae619fea5474112509264e9edb63b92a2059626daab917a868ff26d95136a51f6328ea643ec9940a2e12eb724c81234ab3547b26516e1) (br 80 (k 5 10 0xdd2c66eb0c2942d1057a6eb5c5ebfc6d99632e1a6eae46d9bb1d15320dae7f9868e9729d) (k 8 15 0x6194a9d1f408e41d74ba1696330cb2a16bad661a354cb3e8255744cd963d9ab671d53b8e8d526dba1076db5d1927c954e86753adb374cb12e3e9bad51e8395644991acb354275b64aa6492b913b1114a294812348ea644a534a1a66a51aaddae845b754d4346aa344f91a99ba87d8974ca04b945c449328b0994e5358ca7d3a464592e49918845da486a3ab6cfca50890e4c2288c62c972dd1e88d3549726cb91028ea64c6916a545d0d21a8ea7c7708ca5f333ec99409868b91f4ad16464ab4fa7492e1))))) (br 156 (k 7 15 0x22299384bd0e12653e9797f331636b8db5a5655355b939ba163869b68bb5c6d9ba97b0e2294a3a2044f9b6d52657212e5f2947b2672b45cdd70a4425e938beaf93e9188a521229f12317709b4868864d8914cd421b67f245335ca524bc99c5dc279) (k 7 14 0x43532d737497957244cb2661a9aa2e32c7b354994f9fee11c2b94a4999421069bc9cbd15a5389f3fc734ca66db3752249436aae30cb7355491e569265230d21a2dc4ba646948a7dc29482661ae129236d358f9f645cb72b4d526e995261a35e326ea462351)))))))))
(br 144
(br 97
(k 0 0 0x0)
(br 93
(br 96
(br 127
(k 8 14 0x2834b11f4de833b0a5c7d79197654a6832b107a58a3ace9496e999591f9dd741b6734c865a0e21c974fe569959dac9f91f35e762cd9628e9baa75d5b54d5a435d26c19677b2cb3f95c9432c53a9a969f8af0d51154d3f9592b32d66a725e9387354e6e5289724c9fa0493a6e9fa7dc24fd6f4a5aefb0b995a6ebca622cd3747c5cc1cbf9285fc7d374ad3108146a5a25a891e4db25708b94946b2fd370b9294bf92cadb733)
(br 147
(br 142 (k 3 4 0x9bbed2b34add) (br 110 (br 139 (k 0 0 0x0) (k 7 15 0x1374ad0b0532757227491196972adc24ad37578af22ccc2e4894f96e579565093a0d8ab2849d1487736cb31b8734cc4f95e4bb848b252563549ca75c236d0b4ad0e6b88d1d481355228b11a564814f85cd64815596efb)) (br 182 (k 5 7 0x1335745cc945c8b9ae92543a9a36b2c2252936a9ad7) (br 166 (k 5 9 0x125287534c45653ad2d842764a4ab548fa567daac15d61928ba45cfb4953adeb4a465313eeeab9) (br 152 (k 0 0 0x0) (br 70 (k 5 12 0x3842eea5b844cd725f94adb1ab6932e4a8f9f6386335d) (k 7 15 0xfb4ac5cb2ac2ab31f1253ed19488c2b42cb36d4a264d71bcdb5c919708d71ae732327da44b9232958fb8fb873a172104fb57d2b48a9612e142e491c2ebd3fe6a7447dc25c9ae5f8a5112b9354e11f68f97529aeef4575c248973ad0a16b9aa658b4d4cab52925465c26d)))))))
(br 125
(br 107 (k 5 10 0x24cb729420e3a6e93a8145c4098c5094a6d2da5f93a4c96e52a5477) (k 7 15 0x46a9a9692f8eae40378fe89164a1246b23aa7c49aa4496b2815c8b34755157b741cc5f2beb2224afbbac6464922b9193293f4ad2f47c5925e631126d25e4bd038b1dc4093288a7d5658d1d4e8a725c5f09d3795e8d24c3a8b24991144a7c96aba8ca05722a28fe14c29dc99cae6ee1))
(br 131
(br 107 (k 4 6 0xa0cac45d2c95c951722f43) (k 6 15 0x4ad4150ca745c264874692545ca721dba4e933969178e91f42c4fa3f33bb91d494a7b686d9423aa6517b1ae48ea946ea3aaf1335c95245c8b495b6658cbb68a745e3b31))
(br 139 (br 142 (k 0 0 0x0) (k 6 15 0x4950e16f4fd671f50d339d91fbb91fb194d4b662b926e8caee98ac6a51726a8ba4ce6e36aba9691f4653ae128685a4aaf0418a76319652d4e762635385937a585ed4b8fb6ccb60d7942e86d7)) (br 143 (br 107 (k 5 9 0x22c9693a5751145b2a4a902991023692aa717f25) (br 112 (br 146 (k 3 5 0x448ee5fd64b9) (k 6 15 0x591b49f0815c8f28c8b94654fb114e290a72766685e54538da3b88645266379aa5316e0975ca6e6aa349d4b4bf5989dca8b240a644f8dd4653a4bd562754e8b13e2989d5b52d4c91741)) (k 6 12 0x13332c3752da094d275419d93bae82fd5519285674ee66045ac8be969ba8908ab686e779292b585195b54eb90374cb466b3335cd8c29d255c88cb2d4b31))) (k 6 10 0x13a36a9aaec644adc28eb7495b5c4ee326e9af431ae538dd224bf466673115f5994e659ae95855b8453cc53e35d5e13b6f4cd7f25)))))))
(br 91 (k 5 8 0x4c44b9ba0ee7dccc9152a85110839d8ff998a537656e1) (k 8 15 0x16481294ff13ab92a4db2168b91d7d8b326d2b25ab92845ec649d9289389d8fcacdb1fefb8884ae3f4b23f1749c8fa333397a6452840a953a12a3b93a4993ea50a595a327dbfc529ba9b54a222a4614443ca5a9712e5f0f2b1926548869693aa50f2338922653a54acc96cc5723fc3984ab74bd174f2a55088b19d51133979314c84d8c8fe792d225699466626e8f4576d26e9244ce5eb894d8ca75c2cb26208cacd32559e4309329d7087b2749748820a628e922991bd3345d52244ff2a622d5)))
(br 90
(br 96 (br 101 (k 6 11 0x16306750c9d729dcac96cc45ca62a6ce495a622969783c745748fb2ebca8f270c750acf4b9592b4dd078ebfc22ea622c4323ec6a19535cd4323cb1938c6d7) (br 109 (k 7 12 0x9d28e83883db49195a6eff08948a5b3126e95a631d13783a3e8700b6662aa8eff958994fa629cc947d8de8f8b8a8e95c7c4fbec2e91a8eaae4e3ec7747d073f8a7a629ba7c7747c9363ae41cc8b2dd4318e7e54cb750e4e24a7318d2ed7) (br 125 (br 107 (k 4 8 0x29ee67fa227310c8896e8b27e63) (k 6 15 0x95922ff26f1d252af0533dae441d724c82e57939ccc8b2bd5d49e562649d4889d536728eb8418eb995a72489397096124d918eb3c225298e93e23522d1)) (k 7 11 0x1530b4572049d24a8fb1d2920e8f88fb84d131e56ab1a2638a72acbf3442fd3192a3ec785a4c938ce8593e9c84fcce3e15f334fc9713363c9c63c2c564714a498ae58f1f9586d2751d838910ce8e9227916446a25a2b3)))) (k 7 14 0x51d2b11d7dce413233ace5612b3d936b925659bfdf61494e4a9a6a5a869ec976dc44070ace3e99496572f126859f6b725688a3a9ca2e1723ca73252de168f0b949cff08719d724cacc5487a4ccc6564ad274c6724c4a92045ca62992863acb))
(br 87
(br 125
(br 96
(br 89
(k 5 10 0x935ac4092d4748ec2d335c9514ce6e27c917fb8449b44c7)
(br 73 (k 7 12 0x52e9f5d1b54d4b4a7db427d724595694ac31d1723984329d4b408813688d1746d49d1d4a8ab45b84ac88252922aa9298eb4462d024f94a6892a4a5378e8b9a694d368b996b5c1cd1d948a95589713c732448e8f2a945d72dd) (br 65 (br 84 (k 0 0 0x0) (br 75 (k 2 3 0x129204b9) (br 156 (k 3 5 0xa122c6d23a8123ac7) (k 6 15 0x12b2df434fd2f06f374b14a98e68916509194f94a539cc70a77b70d75c51db788914cd14af07a50b9c1a1694a861e49badc812966727)))) (br 69 (k 4 6 0x95a3a4f840c9d23330ea8e9ae2a53e73) (br 57 (k 5 8 0x89284638ea36a34950fe408a11d4a517c813da7cd7) (k 6 15 0x2ea24a517d3e4092263a7e7b102369526390c5b09f1b517252a931cf6530810f72725e66219ad53))))))
(k 4 6 0x2a61ed5799d3cff11641933445bab7))
(br 133 (k 7 15 0x19ed52ccbf2dc9495249ca9989274adae27c6d2a4d145ca71a299efcb712a58529b694e8b1a245accab8388d24e6d11a36a2444b3b3908a53ae64a25d392a463d74a99566a9526d0da3992eaea3632c1) (k 7 13 0x11124ab5a6e306332724eb3cbcff27245c1c24ab363a962ce662dc929161351d68b04d70d16a86ec948eb4447a2d82b393a5222cd12628e933475397089168ace0f2b24e49c938d155ccd2995a2f430c11472cd826a96f274a6568bcec9b)))
(br 84
(br 96 (k 7 15 0x4eb6c6eacd0b21683c748ca0e49c7f25d0b31ccf0bacb3784eb2c93b6cab228679969736cc71fe2e1cc9d374c719e225562249332d074453e5d12749956418e427c83aea5a574394b63a8124e639d5f612e43accfb1fd4eb90d14c5078e86387d9764e4ae775d1b495d344cd0b4e5f683c777256468cc53b4765a2752788a9425db66397e538c727c97c75f618f2b4756613f2b264fb29d96ff) (br 136 (k 4 5 0x7fd349b9a32d1fe7dc344ea1b27) (k 7 15 0xfb14a6ea6255547276999432b3748bcc44ca2f1914aa0c369a4c4ff10b5c9ff4dba83e8de4ca672b1fe8321699c76d62c727474529368ea7672cb22e13639a632b27c75939178e895acccb7f84ac9b6eb6d22d523e23e9923c52dfecb95a672f)))
(br 99
(br 125
(br 136 (k 6 9 0x6eccd2947c99b1a53e9a2049125cb36ea5ac123e99a6aafa7446a5a2a34d4b50d4893a5249d434c2ff) (k 8 15 0x1734d14b0d4749d13e599621ec19c7b398531ee663189994d069f1320fc534b8de40acd72166559ec6729aa5dfc8e9225cdad577f88588d4b63e730f25c89da2cbf2aeae9cccd4ac11724d9334ed2b7f860ccc830a6b39382752d52b0459936b93dc941223ec9c3ec7453d1f3d94f08d1f4bae4534773da4aff9983c8b98e8b9204993e93648a5c5c936dd14d3752d5c8918eb05060831d51d26c914ba9652c563fc9f4d49417e9e294df3959adc106972ccc119c4ba7d721bc14d1999a7d4a7f8dd2744e966b91332cd727fb063acb))
(br 133
(br 101 (k 5 8 0x5063e37cac8fa8e4352b9c92b989366709760870a4c634ea7c95a1b1d) (k 7 15 0x49d1724eaadbc9989e93d7c2969d99f252dd228ed9c11d608ce4ea4c3464eb336d1e1aac0a4eb34e46b9f8934cd3f0c149a3d3e67cac23c929269f33e569b09e4ccd5309254a64e496724e84c4e19cc949cc6582bf24e9d972253274ec93a76a52d6e12e582122d1575176a870ab25ca93471724ed5449a7e4b1f))
(br 109 (k 7 12 0x53d824ea647d1844c91692a673125699cec1bc7d306d1a3e9395a7614c60972cb55ea61832b24ec613e8eb2c32e9e4fcacbf13e488b995c7e672713165a2246582378fa2e69fcae4a1dcbf1826aa231f99bfc92a3f17) (br 101 (br 139 (k 2 3 0x1334ed1d) (k 7 15 0xc69f0b1a32a7c7d064fced3908f13aae97b19375062d246b1a9897b193753e2c74f555198fccc93a76a5cbd1d147af89e16639a624b98245a4d47a793e2a79351d632e6b5d7e661f48b1c29913352899ae52e2f6626e98449d4b70933294b35c9429d04d2748327d3230b2745b063e94cac58d064f859a628f9e4c118452982bca63270c1938c3474a65629426656c114b0d4c696ff)) (br 157 (k 5 10 0x58d530bf182979ab1f4a6562c69fb0247d474ba4f2b7fa2eb309749d39599069b) (br 77 (k 4 6 0x14a992742e63e948977f93ab3) (br 149 (k 7 15 0x182b3354599262da6ea92b3a5b8453c874cae4374cf7091f5291f4396946445983475e41a37fa399f305268f57c3dcfca3afc478de5fccc6ab3c5c8992e4d16089d264b9346226ac7d67274a424cd6079609332547e665f906495111255b899978956a9e492a3268b042de4e4ba7566ff) (k 5 11 0x11914f4dd392fe4a68a628cc9c2664e5c956a5c7c2ae4a2463eff))))))))
(br 147
(br 63
(k 7 12 0x264d122ca1943465316b89295668d0c4fcce3e2ca8fa6649956b9584ff95b6c4cd435c9fe5289d384d13756e13ee10b28b93eb9295562c29bd9424d7f4fe87296b97efb10e708e62849f2c5322ac9f7d8a12c4a60a646a848338516cb)
(br 69
(k 7 12 0x32e564fd64a69bb31085b7566679f61f69f2649d20cb76da447d8ab32c8fb792b4ec8fc2ccba986ecad3b42daae114d374d55093219e41a84e14e8db5bb5c9b95647902b08aba6919124794695953495a9b3929a7dc653a0fba6c6479d686d534991e48db6a942ad6d4a5614ddf66e86ab0737586571d)
(br 75
(br 142 (k 4 8 0x7f99670a56fb34495b5cdd) (k 7 15 0xa52e47524495e94464fb4fa724953b2de56488ea47cd71bc6bbed172e84ca2e5d0e8791aa94944751ae8fa325d1e8a515465ae49135c9b5d1567f9174949922e5d0974a3ecdb45c6d87455b4437a2e6d88a2dba96146525ae8fb42ccf36c4fb2c488951b4d09594e66858f6419966d8b92ad297da2e09f19c3d5c90eb335cdb37b746b8fb22e7d906952cd722cccf35ccb2ad0b7088fbec991bd4a9d))
(br 39
(k 7 13 0x558f6b18ab418ab49b6c2751d4c8db379a2b31ba494dd958a58f9af0b1562526eae566b9ac6a18265664092ab9244a1419aefb125475261bb25298b93fcd77db2c1a28e93ab3a3a3e4996309d504ce0fed6abd4db6a186eacca796e47cac5599f1f35e162645365833a16b3172ab2fcd7126a1a7df673)
(br 33
(br 57 (k 6 15 0xbf14b11ea1ad67fcad3b99acc7b24c26e9f3fd6641afe107555c63e0ee41a7c6f47cab959ae4cc8fcad635f926db1666b8b38f88f35c932ae570b16647b2c13a992c5666b97e2fc5f15d56fb) (k 6 11 0x264d109d5b90e1ad3e49956db42c3ba568b97efb0a68b9f6cb09d5c86e13ab92f8968e8530dc9934419488dd4750eb3))
(br 27
(k 7 13 0x13e499ae5fbec2aca60f4ab35d2641b6d0b22e29906cb0d54e9baa696d534dd5ca3a439292e522b31962babad351d498dd29906598644cc6f264d1599266b9472569b8b34ae3f3358d3b6d8929ba68accd724cab8589313eab156bf1258f8362ba1699acc41b5df6678932cd9673)
(br 21
(k 7 15 0x2995649b6c29a2ecb0ab08ccb99906fb04ab743d4742c9b4a61756d0f49d4753268acc048b6d0b4f92b4aaccab20ccb298495b6659af5d125ae865c7cb1bad34559969d47532132b32ad1d688db20cde08d4facc8335d4332cab2fdf673)
(br 15
(k 7 14 0x4748daea4cb30b32e85a5de3a469ba48ccc2e91a6edd424db67da16658462351d374a63751d1b487598f449996118a62751d2e4875981c1fe8eccc6f264d1599261579ba3f3313eabd4c936d82facc4ad668f47cd7858dd156d1b6c265b67fa5eb335df6678fb14d9673)
(br 9
(br 57 (k 7 15 0x36ccf32da52322964a7d8fb42ccbc28952ccd10e88d197851e8cb3ef5e2568f8de9a9628dd08ab2cdaf5a49a67d749baa67f9aa94929b69b4a99aa7f87dae6c213e3b9a31f68cb14d6ea2cc5a2c49cab35d2684a974aa1f7192253936d3424666379f6dd0a5ccd0b7d90b959bb1d) (k 6 12 0x6f2cc49b0641a8659e9459dd432cab20cb32ed7465a66a58d53fe9a4a6da6d0875599632ca68d266418531bd66dd34aa19339b9434debb1d))
(br 57 (k 7 15 0x51d1f264d1047cad4b4ecab9993b1bb2b379252453268acc931565b88fccca627c3d8ce9313ab337844d351d6885b9568d24b4d27532db0dd598ab959253463e24c8333daf0b2661593fefe9f1dc4f99d2f5992617c4ad1d33bfc338f6a1a7d5620489465394a49d5f89f20daefb08d254a1299f635d32cb) (br 12 (k 5 8 0x11a35e3a931f6cb1962323a6e94c235026d92a68922831bab3) (br 189 (k 4 5 0xfb126ab32c83132439a2b3) (br 165 (k 5 7 0x36d0b3ec8b9f6cb196231f627cff6594c379328e90e489a2b3) (br 201 (k 5 8 0x256db13e55bed0b32c418dab8868dd49c9b69a245ba2cca54e8dd2763b33) (br 213 (k 5 7 0x99b6c99b2c7da4c659b6832661686f5c8964393323d22b3) (k 7 15 0xdb42c59beccb13911294db4dace8709fe6dae8cb2e89320d1a6e86f3763a1b6419669d134251b48d6b45cdb51d3747b331662992665846a2e2ed751d37491094a6ada6e9b48fa4ace92bb6a3a6e8f667c3))))))))))))))))
(br 153
(br 75
(br 127 (k 4 6 0x23e95a76b309d4f92268bec68e56db) (br 142 (k 4 9 0x5cadaaaa56fb374d14c517) (br 112 (k 5 10 0x14d032a7d7267a3446a04a7cb442d3e27e7242d069d1192ba4ec1d3e9caacd5) (br 92 (k 6 15 0x14d4f838de6aa7ccf1dd1f45c832544adba4acab4ec998fa2e83acc8c8a3ac698a7d394ae0e27ca7cae3e8bb2c5599e5389cac69f6592a09f4e6b2cb59a76fb) (k 4 7 0x11f46436d4a439573135529)))))
(br 63
(k 5 11 0x689cc13ee139a721ce3a2e6c69d9fefb23e9591ea196e5fa72db10e39a3acb)
(br 57 (br 127 (k 6 13 0x5fb4451d9f61d3f959569d892b56ba41edeb30ce3ba4c598d1558994a53e53a96fb157b6a6e27e4adb) (br 142 (k 4 8 0x14aac8bfab85994eb92ae9a979432fe72fb) (br 152 (k 5 9 0x4fb6d632accb2c6a5c2c85cad3910b1c248acccb46a5b07) (br 157 (k 3 5 0xcb58cdd3ed1f) (br 167 (k 4 6 0xcb1b659996fb41c9ca970b) (br 177 (k 4 5 0x38432d0b70dbc6ea9b39) (k 7 15 0xa9a6efb47d0b12b7d8fb254b332e0e8fae4a393f2fe57c72168f9b626ee152d6f7dddc2755dac84fd65bb95216948ab2ccbf52e5642ccba3aab8b12b55539aca1c2b2e17d926859b6910bbd749d5352d70a943857227e96528ae996e1aa98b11f57dc35313f55d5f7dcdd291678f91eafd2e576d))))))) (k 5 7 0x10f1d13a6a8ab274d5a5b843749d355c2385315353752a3b39))))
(br 159 (k 7 14 0x42cfb1c2529af4b29a8ece447c87599061c3651ff511ff2909170c7df60b36eae51d21c4e5664754ee1294cf858ff12641b5db69723e499fe14b7fa3b0720cd74ed2b22db63854f4eca51fe2e4e1b28ffa899e3863e977d8b31ec8324cfb36c354dd989c28ea2e167327241892b5ca524ab94752b45c95bfdb69d9432b2d7252b2a3f63294b1b846b94b3b12624d5653bfdf67f) (br 63 (k 4 7 0x1c2cb0fb58d26418ff45db625f0747d9697) (br 75 (k 8 15 0x57e169314d95ada70a7698a5e8b9f67fd4c24c632ad17254db858db838679a36154d7f7dd0c1ff2947df62e62e559176d91f858cf1ae70a629db2c9daac55a0f0b2169db6ea610b4be52fb0958fa2ecb36e8623e8b94e7da166eae45caa66ab85674b18385a7636ea61b70b4c57b41e860d75de864bce6fb54c8b4ec272e1345f6b32ac83a2ecb2768b9fedba5dbc83996959f645cfb9c8932ac8fa62a1a567db2c8bb6c7dc2e9763) (k 6 13 0xb9c2ccb4acfb60c6590b2adc29d88fa6e97a2e959f6a7295af532b28e8d77d94a70a620e68fbeca538531958a72de16558a12adb6931227098c11f53274ab355c2b3))))))))))))
(br 150
(br 137 (br 149 (br 103 (k 2 2 0x1368f) (br 167 (k 3 4 0x1592f2b49a35b) (k 6 15 0x85abab29cd634dd5726e88aaea0a9a7f52c989a35b0fc479bc85aca0d5499377fada7c5fd825497268a8288acaaf0dedac564789f56eaebf))) (k 7 15 0xc1222b70b68f2229791e5b96f2e559b192fd48e1cd8d5c686b20c9b3eefe911824791138529489d45fd824c9aa6585bb469a5452933e222664a9f05b0e4491a5a23466254932589652a4998891194ab4a895116f5d3ec5cdaeb656ef25755333e6e2e61a0a52e6bab8a2ec12bae19e8a9b04e192885997174353702b7224db0b0b59551b59b665a4b5316ba9d6e6339)) (br 169 (k 6 11 0x42c2b6c19caa2296c1989312e5624dc85afc5071ac5cad4f7092b88c949baae496569da5ed11825497242d2b70892c2cab68a531f) (br 89 (br 125 (k 4 8 0xcb2bc57b04a92c5511966aca46a96ed1) (k 6 15 0x196a6a72ada7a8f8cb34430572acad32524b794e4cf099ac9255cad298a735b1731fd99393445b972609ab1fc1cacac972b492b989a24ae822572543672948d543539c1c2c95a7a9b9414e64b3b)) (k 6 11 0x36cbb4ec68a52fb0cb36e1a8592b26cbb42d298f9a2304a92c551106659ab29345f611f65cac8faec68a52fb23e65c2ca7631b65d895a1acb23ebb095a3d964a63f0b36ec693))))
(br 96
(br 125
(br 148 (k 4 8 0x4197f5d07b2debb395ec41a733f32cd5) (k 7 15 0xbcaea992a44ad3a8eae55d1174895d45d3d8e92545d7242d2545d4a53ca0d751789ce492a7a23a5c9aabece6ba95a7f6924a9f8ad20d1d244b924a9ed7492cad174fe735905ba44ff2bd662bd07611228e899ce55e7f8918ba7f511634cc58ce4b0d053dae93951c92cce56244b92962e20c3d956b39fc64534ada08a98e8b335632d1))
(br 109
(br 137
(br 143 (k 3 5 0x5a55d544bfc4529) (br 95 (k 5 8 0x8b11cb8a2e5c547ab94c16a929cca77f15b6b15a2b16b13e4a8ea73459563f) (br 63 (k 4 10 0x9c8b4a7319a3aa26667a6aa537f0839ea336f) (br 47 (k 5 6 0xa77f0e648adccb67cc995b446d61cc915b9974f) (br 31 (k 3 6 0x1977f4dd9f22c47) (k 6 15 0x35926535ac2b32cb7094a837156d2b64d53a7b8e0a66b22c876594f5ba7c32e9e9be7c184b51b49124ca3a16439cca665dfc5fd3f6f))))))
(br 65 (k 5 12 0xa793e9fa8f2b2fd1f1a456d3d95d8c8fa2f8305322d96b5aaf5323e91) (br 177 (k 3 3 0x32c6597e93) (br 73 (k 5 7 0x4653724abf9dc4c511b5b26bfc7c0f9394749e3f9fe3fd3ecb) (br 193 (k 3 3 0x55c9ba3f33) (k 6 15 0x2d6bf09fa7866bbaae5fad65596f2b47c8f9721190ecb1330be8e8d28b658cb1acb72ae562d68fccd7e5329e54e322fe5632d5322e3f93196ab8bf32c489968ec7c3b996b5cae662571f32f2673))))))
(br 133
(br 156 (k 6 14 0x14d2699aa655cac57acc2b52298a3a7094a4cafc4789f5bcaf11ebf45823c5f45e3c49a7d6f5fccf358933997f13f572dd562de5ca3caf2dd67130b9a7e269ea6e988b927e56cb) (k 7 15 0x584795d495a9a46a64b917d586b258513b4cf51d15a12c931bca52de9ab0aae16689cad3554e4a17254b749d534adba895a6ec8ad34d55c6ed86bb4105e5a69aaba4ad1152264b92a4ea2e4a94953e5f4dd594992e522564a9568d52449f58525b4cc4b0aaf29))
(br 101
(br 149 (br 156 (k 3 4 0x15b13ed1ccd4f) (k 7 15 0x131444928a122d25a09c2196329d28250517349414c4f28c9526d0b9a0a62b524a8895235b255363260663bd1192a879464a93fcda5aec4989414968e53531ada7a8fe94a388cccd615056b45ebe45efe29b338f9257fe6450972bc86ed64b9a09599aa4a45c992a4ff44cb99894d374ad8cdd4aca7ab4a3a51d338c854e3e89dad6151e835d)) (br 139 (k 4 7 0x9f2b51d8cccd4b0933aa664f95b13) (k 7 15 0x1029f20cad58caaa54a94e427297c64dd47e66a58b6a7ca09d6275d13d47e2623f13a9ab69d95f47e679911f998ad29e56ccea629a92aa69f2ba752b6278f1412b6264a63e8c822e72a0a531309cccd3e41c651dae8ad5ae142db2547e66ad88fccea6a587527cad89deca99134596a9895b54e4b712268f9164e4b9928ad4e56b35)))
(br 137 (br 89 (k 5 9 0x8b2ac4394f278a3d3cbe264b98f9392e55e1ac8b97dac45adc2d6561d86917d168f) (br 69 (k 5 11 0xaaa0d394acad5bc2f8dc22ed3a5653998363fa3e9f17e57853aba5e5b92a35a4c8f) (k 7 15 0x23c4c86d57499a97472733d2997f2b0ad2987f0dcbe4b92614c9925c8d1fd3eab05399a96272a98cf95ad495a66374642be9623e66532564fb45266b13d95a962dda24c86b2bab8a6b394ac5f897264a69f559cc299a24ca8e13350962284e6439c2498734c94cb58ac4ccbc1badd5624cd683))) (br 157 (k 4 9 0x1253451947c2e5795a5413444796f194e5672b) (br 165 (k 5 8 0x6b2aa56a3aa38a0c951f344929ba99a3f114c656b3) (br 149 (k 7 15 0x17f1fd3f0ff9985349aa66b2ff1f03593ea7d5e66a9926bf09f47d3f33cbfabca621caf3d96e8324a4643754d8cc94da4645cc953a2e488c94d15a8d14c492a6e98a9b19de892a9bbd0f254a326d24ab5d891d29b194f525d2899c7d173451928ebcad2ada7a99c9732584d113254af268c45174946e93aa695b19ba84ceb32547569504d116ebaac319ae82e6b699c9672b3) (k 6 12 0x3da5ec5aa7254c53747c3455392b169bdac4896b1bd2f4391f4d5173dd6c4e4d14464a9ba6254e326b17e979feab)))))))))
(br 90
(k 7 14 0x4cce52f0f29cb2c4e5965691397ca4b71564c596b10b92a2baa7e9992a3e979135bb84b495214d98a7e79585295b91e9787992b441d5666d8f6569965a6f228385534951b689c35322bd3f1229d5c9692270d4fcad5486dc3652435292a6a244d3115e67a570d4fe7311)
(br 84
(br 174 (k 5 12 0x151a0943395363258a52cb2f228258ce5574be32993445d52f94a72d5) (br 156 (k 6 15 0x36cbb2ccc6aae992987e27ea88f24ea64f6978fb2bd136a91e13a5ea949b65c6444f3abea7a8e9ba196fb53e1b2917528250a75969fae42bc9d8991999a622753f95a1b11) (k 7 12 0x34498a52d51a25cdac29b518c97294b2c8ca2644da286a632f23e4669a1d55a53e1a4e9335792b9f84ca2f6d53d37275554650da8c44988a8c6499a27296a8a8c64b94a5962a3194d5294c50d9796d2aa8cd457d0f49d29ea8c362375)))
(br 78
(k 7 15 0x65a5f81052a04bdc0ce461684659f761113aed042e234932719c9394bc2fadc8f4885d9ba8e88344cc223c2d2f52238ce682b9033d23395cca411e9ca5d3f33e3294a84132a0d5d96ba9414669a32d0bb0a5e6a88baa7191654ce332b0b92ad3e48907134ed0b9cb849f86ecaf324aee253d915566a2652b45e1b1119e123132acbb36ccb88824517999f689c65294c90d44dc351)
(br 156 (br 54 (k 6 12 0x24448adc5d23ccb14a3e8e25796e6a90b1a4599271935522b11232914f4bd96468ba388f66a91e2dcd548b8436e265d8db999334fe5711) (br 48 (k 5 12 0x2047d10d4c95e911f64195665ac425cb7174711ec8f3ca7e57ae4375968597648b8511) (br 36 (k 6 13 0x5d54a67a844ccc47d2e234a4a478812f5329105ba4a911c4f257a7e4cae443481488794fcaf5cac4264b72c93d5851916e65964f21891d2d28e91a91408b732ee29ab8448ca436d8d8997695a6711) (br 30 (k 6 11 0x22ea7c344c5628e94a2088f2ea9fa6523194a41c4cb3c8fb9f95eb91724743a2c8b342d222dc9eb2ee29ab846ea1b11) (br 174 (br 92 (k 4 10 0x16e92b322e99e3d89b32d1e794fcaf) (k 6 15 0x95942991ec8f32c85865a16992eca12ac65a94f2226794dd19ba9134eea29f95ee111a32e32b112329)) (k 8 15 0x13b36cfb085a279970a52546228b256a992b6da167dcfc68e3294a227093e386765cd8c7da32af06794aa112899488488fa5290b32d2b988956232c85a2645f7b8508f4689abea3a817049ea3a3edc53570a520944988f4fc4ab74bcccb2d7279122168ba3eb7ace95a22692ae4e14466a0b93851a796748c9f43edf4adb8848c652944c9799692932b94461a23294ab44ca537d1f5025e82f66667a169490c3ec875116270a2c2050d8ca5232cbb5c9c2791284c963194a4a508f48ae4469bae121a6e9766dc446375)))))) (k 6 12 0x2645bad60ad55146963d8d6b31a24ca6d3b1337094298a5288aec5356e929aa94bec88a526aa62db)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, true), (138, false), (135, false), (105, false), (129, false), (111, false), (108, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, true), (138, false), (135, false), (105, false), (129, false), (111, false), (108, false), (102, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, true), (138, false), (135, false), (105, false), (129, false), (111, false), (108, false), (102, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2.main
