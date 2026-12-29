import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2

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
    ClosedState 116 238 (0x40100080001000000000000000000000000, 0x25c760000000000000000000000000000) := by
  exact (br 99
(br 145
(br 127
(k 7 14 0x296c32c48728ca58ad16e729688b97c4c9c89347c4392b5b3d843d6cae87e56d9cbdad71f45acc5197b22d66bf18a8c95b55d5352d4d9aa4a9394da48a797f5d0fcad12c62a44c495aa5968871dcb328cb3a9e28ee69329e1b2e67f9f9892b672cb151a687b2c458adca999a4e29a6a96319544a99c8518bc7f74dab4ce7efb)
(br 137
(br 125 (k 5 7 0x57462aa293cdcb0a9b3d17aa6a7b2d1a2a4862d5e42ac95339) (br 109 (k 5 7 0x14d5252d4dcc99965bd7ba6aaf5d17e6ec242a55ac3) (br 101 (k 6 12 0x2b8fe49a3e871092a4c52b4b558a3a474a9374c54c91f4d4a949d7a7d24e1952d549358c98aa529ac19195e8bd9aa3a91) (br 149 (k 6 13 0x1fcc3aae23cc5344bfbda969316c689ccaba1ebd887ded86831268b0fe678eed3157ad85e4f77ed5b2ec1a8eb3) (br 69 (br 165 (k 3 5 0x7f4d4c549d57) (br 197 (k 5 6 0x5853d51d372ce21cbd9acbc28d3db788f2fef74d) (k 6 15 0x4d69ab0a7a9ca5f6f2dcb0a5f2761c9cd5c599262ce4e2cd6e30cfe629a76b21e18b6b93b27cb27aa3a6eae8d3314b318a69c7c939aa43ab08f5093e569a26290647d662457f7b))) (k 6 12 0x8f91f2f65d7759ca7ace9ca7a30e5f6f61d0f273573140eed1265465f927618c32d499599a628cb334c774b))))))
(br 147 (k 8 15 0xa59dc2f65c4595b24c62d4b5ac7151a2e9e698f68f12d45848d6d6622e91296f62c29790e52d6e96bf27a4855931eb5d2d3db08bd4d51dce95528e56959b9d87264d51d087478faa526a52dcf1213462a947d475092969fa7b6bba8be8c59ad3ca7cb5470c52ce6aa3dceae265792a50927e9adcd194f44bae699a8f4f0a52c4bd9ad6e5e21d49147a4a4622cb05fa2dbb519a6598bfcdb16585bb5ac9ad5eb7371328b88a5e8525465fab290c749eab2d52c490962bdb089fa95964a95d29e5fd242f642bdaba60e924a963374b547ab93d4b4b7cfed6fb) (br 132 (br 105 (k 2 3 0xb332cdb) (k 7 15 0x658cc1d15a755f42baa3ad986067d9e9b3f4e5f6354dd2f5b62c4a565c64c58737d9b636f8ecfaee33d877b3326886d97e9d549ba6a96b6d0a695a4e99f19529aa7117e7d926619967f1425f8f60e28b598a6d6d490978b16f3e91f4f659866dcd428d594e5f6589b6b7)) (br 142 (br 105 (k 5 9 0x2c2b59974f12cb314f65966871667311f509a2c3) (br 91 (k 5 8 0x52d3caf12a969ba50b0c6e942a30c36eb6c47d86b3) (br 98 (k 5 10 0x11695a1c4b24caf354565994d54943a42cb17efb1f6db) (k 7 15 0xc3284fb32c6a5ada89426eafaaab32648dd3274a21cc3cb84395e6194b2d0a57d324ddc48b330ca5bdaa4548cb2926c993951fd0e32ca2192873194966559364a918c45144a5b891f36cc3284cb5e99f35)))) (k 6 11 0x9aa328f2fc2c4bd8c98afb24c8f88fcd51934d5a0ef2b52d422dd197d95b52d2b2326996e8f0b18c9525ba0c8cbee9e12ba7a3c8315a419bb1f0b1a7beeda2dd66c3))))))
(br 137
(br 151
(br 149 (k 6 12 0x5b454daea2b396d5869e585535468a60c7f6fe738712667aceb9ad6adc3c478b530cd62d97e398bcb16c3419160bc7f659677b15211e59adc7f2a4c529a9cab319309ab1fd47a9a7b57) (br 109 (k 5 10 0x1352a5190a94c8fa2a61261b7495266849bebf1be618c68c952ad17e8c95ac5) (br 154 (br 101 (k 5 13 0x187d59bebd8fe2b8b3b7a3f5327254a334705a47f32bfd3c5a9bf512a34d) (br 85 (br 95 (k 3 4 0x45ccc57b4509) (br 89 (k 3 5 0x8b64ca6a8f3343d27) (k 6 15 0x284c50d13598a569420b847674c51f2d73707f5698a688bc4dd426e9a2628ec4f5195096f49da222d8a471936ed9b29e93d6d3133d4247d315687d47da277))) (k 7 14 0xc329a82accdf20a6785aa137b49c9ca9b3316eb62327d2b4dd424d1518b50ee44a7a8ca843fab4d116eade2c5095a68b177b6192d4650510e82dad666b2a2aca9aa99751876f0c79337c82c9eb624e8ed6fb62666fd6f960834758649d6f762848323cad31756166a8ace9b98b4d187711b305bd8ad2cca131487416d62b57a8b))) (k 8 15 0x62c75053540b39396e3fdacc53592718c7f1665eadcc528e39a1e93c64b7a4f5b45868c64c547cbf29e5997f2761d0f55868ae254c14545194c963595348caf597531aa5299620cb330c346323f96e9398a5ea2c314b335ade8fdac1fd6f47d16b592c22e323fad65496c82ab25897ac18aeb78fe8fb2ea77b0628ff6b35884a675b518c516e62a32b314d2f6325ba8d16272d12d4566a2b6b138743cada32c4ccd5629abdaa2a929e56b159767))))
(br 142
(k 7 14 0x2af2b4b53d12a649aa828aca24d93245597a996e9052d52d524d9689314f459cacab50adc96a569992d25aaae2428e5aaad24c9ab94948551a693716ba5aeea6a9ea8a932d312a8d56c2a90a91b66113254ab37f6549bbeeae2b254dfd953eed62a54925759a6b146255952456966c9a6895344ad524a9b086c8d24ca9a64a92a1315aad32925483147f43daca49b2ab2f5aa679492a6c233dbf35)
(br 154
(br 156 (br 103 (k 4 6 0x18a8fa8f6b0d51f5a34b1a66f9872b) (k 8 15 0x294969aa3929ba129a6ed643147f4394a169a4689ba2fca12b54a5114ba69b6630b3354892fcad3169ab11b6699524b41a542549665f9a29d21428a5aada69d451cce6596e848a5212449d4b732f8211f5097ed515a5fa94b1518bf52d0fa9aac99aa61a5592c55616869365092d4a23191f1a50e2857d4b4284b334a129d2d4eb95146ca89d376f2704a36566643d4f4cdbe5e4b36196b052120d2aca848f3eb0a47ca156869565babd)) (br 111 (k 6 15 0x1091094659616eb656d16959066d9868718c58992325093a8c7712322852d2b5934d1426546120cc356966284a536db253d338cc14cf) (br 176 (k 6 13 0x4648c8aca259936496d26d68b5e46597e8fd3c6eafa8c94f96ccc1bb4711c8fc5af28f966c30dd4f4954b4ad295b2bc952a4b44a4af2b5) (br 166 (k 8 15 0x5e496d245ad7b45a564987d2bcad5582c517191a5592a58a5f9974f2b217acae257941559186335d2b254a32275925ed4f47d5a2f4a7ab51e2b4bd448c92252a59b0c2b60a968b7a94d58c9194b69244b441424a97e65dcd05aca9228d52648ac912a49934f292ff326c5ae66dadf1f51cce47d6d5753d198c52926ac7cbea57775bd474f6d7330699ac8b5bcab32e9e292bcdacb7966a9aae6e149b59b76f57545a3896d3e6709) (br 106 (br 94 (k 3 4 0x1128ca8509) (k 6 15 0x3e9ba29695b12bfa4c8b36ca334f4e18a9d37772872e26d98c5ad3aae9594667a297594659d6e89d574ddc98599f4bf4f4ddc4aac84a7a8c9424798acf)) (k 4 9 0xac96234d243907d5e8ea892a5091166896b05))))))
(br 127 (k 6 12 0xd32a4ad8892c4bd28ea62f68f1914bac952a6c7c5ad42599a25b98a5494d51539828c50eed7a9ed3a3ccca885ed46a62fcad82856b4d513168f3115a254dd5e96264a0b2d) (br 166 (k 6 12 0x16b9caa2a2c8571574b0aa2ae9b73716bab8c9a5cac9bc7c5b8a164555629a6b6ccc2c92a4ad334f4ad14b2d548a78b795a8b5d47d3dac9471a2548aa52cdd3d8ca7305) (br 169 (k 6 13 0xcbbeaf44aeaebaa73591499398a8cb5427cbfabb24585759392d11665957271549698d324b58a6c898af4c59c95721cc318739549374f45ece63305) (br 163 (br 156 (k 3 5 0xbed9c90d650518b49) (k 7 15 0x1527d244a5525051262ccd15b927388fe262acc9efed2859add7fc4931526da5258a1593ea84c5425a68cb54a48a89977d254ad5e8ad3756d5152b4f6b228aa4c9d6d464d36a92b4dd1982d84a495d8c8cb52cdb9088cc867a988bd4165757)) (k 4 8 0x14552d514f44cd4f52e572747d31133b3a5739))))))))
(br 125
(br 97
(br 147 (k 6 14 0x5c4be8ad5296e64c74b0d6455e8a96bfc598a5a568f1fcffabd1c578ff170aaaa296a9789664c94263aac9fea3dac8b9ff25) (br 140 (k 2 3 0xa3cacff) (br 91 (br 149 (k 2 3 0xa7ded1f) (br 163 (k 2 2 0x36d1f) (br 127 (k 0 0 0x0) (k 4 15 0x149266d682abf6f1fd1f62d5b8ea9b3754d11)))) (k 5 9 0x54455b74ad2577b1a36d2728887f33e6ea39fe8f8bd2b4a595aa463))))
(br 169 (k 6 11 0x23e99a9a88a628b931ac8734c69ea525a2de6218d5b25cadace7e2cc9f1fcb71ac5ba2e66ff0ff99a3ea6a6f09) (br 153 (br 140 (k 3 3 0x51493a1347) (k 7 15 0x3263a84abc57bfc4a94690a0a23a82abd093fdba41484a0ca350868bfd66b720a711b6185255b668a42991a4a6a5a5295a55942d92ae6ea5a50d25fe273052c4ff5155e1b662642ae893596a5991a63ac516d57e3a828ffa38ff474af88896c74b1b08ff42672a928a574d12aab0d268e2b29ed5ccb2ae4c992df1462a642aed863a2b28ea8f573560b27)) (br 65 (k 6 9 0x549f63b8305f8eacc47c8f5186f967052931d48c9c59a567322e4ac82c9f0659abc938b326f83a3a9b09) (br 89 (k 6 14 0xac9325ba629cc15172c54d4445b847e4e47a8c953ec7428f5d4c54993a7e9ba9b091455252d938c1ad6b99a327a38518bc1b162b595cb3a4b5b9fbfc46532af) (k 7 15 0x578ba3a7fc9cadaa493add1909fa9327a3ab2a6a2249ca947e2e49d1f1279e97b4721257d3449d199fa62928bd3254d5f68e8fbfd1115198a4f1739dcca3a9a889254c51f7fa121492668e82a3a23a2f271fe58912a91feb724f1951e8c4755b93890a4affb9a2e9b98c8ca6e13abc9935d28eb2a3b494864e0af272a62f83))))))
(br 149
(br 147 (br 105 (k 5 14 0x16132c24ccf2246b344b3b5afe0b87e284b347935494934cd968708f569a2c3) (br 101 (br 82 (k 4 9 0x2f4b3596257927a589a487a5b4920a96aa519) (k 6 15 0x5e5893a8f9263f8e22c4ad1c89224c7f475114c9124452da4a32872224c97a8e9494656227485374ad5fa4291)) (k 8 14 0x4cc18a7b5acdf2de666b26677052b7e66bf32692853496d66f96e830b1b59be5bd4c419125097e931328b9562c51706e90a64ac9b28cc152222e7b22f7f23ca28de9fdad1149447d5d0e1d511414d5242c90f64496a9957acca48b5449922aa32548a5a0b112232510e458d911cd641d5d1927a8293ab72a5420df358eea14c4416231f6e88ca3d7947da2132952228715a4ea2eb10dc3aa3a889566b163210d92dd19b0c1566c3))) (k 7 15 0x152cb2cc55d45599b6af2665fccf628ff1d126a9d3c5991e2b4dd3f8b354b0cd30e66786296e734752234f16a784c952a8a6aaf8ff1d4393328a9347499a3adb529190ad514fe8ce1db723223953ab1453fa2cb734c41519a796bafb0f3315a68952345a74b61c7c28aacacd5e6d996a78ab22c9332d4a6994f514479a259adc23c832ad5a68b4c9ac6452aa5870f))
(br 109
(br 155 (k 4 7 0x296631f4bcaf30c99a5f1d) (br 95 (k 5 8 0x11f51c57ae64263f334bd4b0e6132a4b148faa666ff12f4cdff53) (br 71 (k 5 8 0x2b54a5753337e3a848225a68cab5871f14661a6717) (br 65 (k 3 5 0x23a2b5871f4bd0f) (k 7 15 0x14a51a7f7762d4b0a3a9849d4ca359e7eb5a9687bfc2acb730cee17cfa2d692bfc34d163e9124890ec30ff464a9298868e855bfda66197c699ad5a2941565f4bd9399a4aff4758a1257fa6284d4c92d2d3365c7c18b3352d9717)))))
(br 105 (k 7 13 0x5694262c7d372cc59dcc0f628e9f337f9877b0ad0c312d46a13163e10f3359aac65d4f9392d4663e8ba1299b2c848b64fd1d3fd0f6593f5bc2adfe849973345d7f59d669bdac54d1d4950e24a8f47ca16186596f2753c98c7c828a9e6c2f59ccdfe32d1f51e1f5b09f93ecb5cd5b2cc88cde4e446625363e23a828ad889a31f45d8653d5b2b72751c3446b3d8d1bfb262b4955193965c7dff4b) (br 97 (k 7 15 0x11f1351a241adca949e3f6b5ec2cca98fd2c414b128cb355af62cdbba5e5c8c9532aca94654b8fe2c4154b4763eab89ac7e5e564b14bd4b7f893916b38bd6ca5a2e23aadadd27105569a27f464a2aa68ce2d4b8fa3cbd87b34ecbadf5b93843cd1939ad8ba58afa4e8cd6ca92ad4b8fd3c2c26fc9e3aa4aa6a6a22a3a2f37) (br 101 (br 169 (k 6 13 0x11f515354bc51c5765c5fc7cbd4c899344d244952a4c9d17052d1d35445055251952e4e49e624be1220aa5c9e2f33) (k 8 15 0x49d2f45c8f9054764e8791f8b87fa8f274bc48a9b0f45ee649c61d983ec9cff477469311f43d176288ba4d538317f27b734151f65d47938478faa53fd5245e6aa31479392f45e3ab31358e9528ca6284882a3a9ec855d2c2a5cd4566234922255d112d5619aa3a4468e153352972197d3c8ea6b1f9389e955a4c9cc52a4c5a4e5266b0914b93a6a62c753147e2e4649aa928fa9f27054a964e7d4c61f3324e24b2743c49c7d17c98a931706105498f631c9d3124effb991d5993514f5154b9aabaa4c9c8e85f9bf3d5154b5264e16282c9ce25498b1725ea6c3e675b)) (br 127 (k 6 12 0x1529aa3e5f9ecb5e2c2dcc51525b9ef3693a1e2dc5e1d905354c92c4975b20a2a50e5892f2de3e5faac21f5b93b162ac4762d6e8b) (k 6 15 0x12e3a57b155f4d5092d66faf64bc2f17d5f2bcdfad88ea0b5b5ad8b358abcbd73a586f97d562be48aa75b5ecab5f890c754954d119bc9c56d5e1625b99282d6e4f0f18a548e28c8874747d93a131f))))))))))
(br 85
(br 125
(br 147 (k 7 14 0x4853f45c28c9fa576ba3a762460a8bb5417e51b54b15f565a38a4acc9faf52b486b252468996bf2f468a92a30b5689bb21243598e95d4fd21828599873d5162f6112159a56485053fda29d873424af4f882a4258acc9fb5b7c9fa428b9ff25) (br 111 (k 6 13 0x212d127cdb0bf23c831f4892b5b64f8ff425668d13f7f92b4ecff8e95f510bf68909599b6b70ad7fa6657a5719) (br 93 (k 4 7 0x8ba2c629469f2f48ea2e88b7452a12d515acf) (br 159 (br 132 (k 3 6 0xbda6a7aacc64a9) (k 6 15 0x44454a0a8891920ac52a55f9d8bdac8b5cee9e98a943443f1ece6344db1cd260532b5b69097a68952671ee6619c7b4592e54519364a12b546ff0fe67906498a95b5191ee6646546af)) (br 87 (k 6 9 0x1063754661a4b3b44c889512a5a25098b37116678e65e9b72b20a5e9524e5116e97e508b762a3333) (br 153 (k 7 15 0x1b659e4c59b2ca312b2f4ce3d91e3446e97edb4acff5f0a52d5052f5a22f4bf2cdb658539444ff6eadc25a3cb44bd3763a58aa69ca22a90d12a6762a5118e8a4a434d29a82ce6260772e229b0a5f9cdb6549116899c7b25cb77fb14aca4a9da0b19) (k 4 9 0x5448f9b9399db4498a6e9daf52136d17)))))))
(br 137
(br 147
(k 7 13 0xae84a6662cd5592128c9314f55fc4a92484bd2cd0f28b6bac8a4a3375a9b541b284df4d15e85e9f48923cbf47cb36a8bd29447d13891e42d5a261a9e43e6749166d91ba5e9b3799a93554d1f55579acd84689662d4992f24cb46c24ceea27cbd345ab05039cd56645935266cb364d55c57a28b791f4a2aa6b3315a32f)
(br 105
(br 97 (k 4 7 0x47af423d2b5eab43e8d64ea0a56b44a7) (br 57 (k 5 8 0x53d3d6f097a38d6ff16e65c7c689b67f28e8f8fe53a7ccf) (br 67 (k 7 15 0x12b34412e47ccebe9b8fe4f87f4dede11f3309f2a58a179a35b1ac959a2a7a785993f334c52b87cd4a7a1e2f4c52cc4b6a99604ba7e6a90a9295d3e733b2be25a0e27e9f1d0b33e96a4590568bfc999194dc4741d16849a2db) (k 7 13 0x5d56b0abd3545698a5988f2cd165a9a21b6ad2ccc52648b344d215a8b344b525bfd2b21e5b91e23c51e6b0f2d55d1674ed5b87cad6613aa73fc8f2345aacc23516c5908971124292eb323c1fd164294628d2e47ab41fd12908ba8794645a857a2f4c55484baf4c52d4a928c892751d265a25344c9748911db67d))))
(br 135
(k 7 15 0x196519a2448db3455a112d133cd95a8b3628db588d12a4af1538d1a26591ea352cd4624519ca5e2a297ad6b1cd5966d9b22a4d9b8af4598234b54f66a95a32bd27d960c23eab5b667d6429596679b62b5a30517a4f9354bc44d1c9d2f53d688bd27d1e468bd5081c4b67d5988d4849aa5ea3d153162b54629664d52b484a8a32bd27d962b42f55a4ca2caf6d99f4d)
(br 153
(br 151 (k 6 12 0x3545b95a6598b71344b389edc5b6a92e268acc54af4374d91469eb44c63451f23d67284ee316ada9a9eb45162cedd32d521b2a6a8f71355094f5b65155f56d3d5354716d9f19c51cc29ea5d6735) (br 166 (k 6 12 0x484a72dc52d5f50af439acc5253d9a905c4ada54abed130c90966356a94e549265a2c50fe9e9622d647b148fa8f352dd5f3088f97e7311e7f2395edb14754a6a62a9ecb) (br 131 (k 6 10 0x31e4f93a2c4691f553354ac4f4772a66a564915ec843f95e9ea56908a15e966d52de5fb2c3fc5ea0a61d59053b8bd4ec9941546d1) (br 156 (br 130 (k 3 5 0xbea8e7fcd52b) (k 7 15 0x149292b086e97aaf2b76fb39a16e46e9a4c52ce62ac69e5ce3f35045c7cb759d4b9ad6432ca2ace8cafaa3b6e6a599525e989264bd689592db4f51e422ceb5b33355b59551555a4cec16f8752e6a4d6b2ff)) (br 176 (br 142 (k 4 9 0x3549ad646e9a2496a59916479264a9) (k 6 15 0x5b4146b993ecdd1ede5797e5263e59d1fa7a7b3519d5568e9ed7cafada5153d9ad646e93557da2ff)) (k 6 12 0x47c564c282861a3a96a4b2a465469e98f4dd1f1165e9668d119224b36da42a4e54afcf4a3b59192d50523712d5))))))
(br 165 (br 81 (k 5 10 0x9f1791f66ad106b15cb793e579fe7f9a8d938af45ea341fcff33c8f2fd4a6e97aa9) (br 87 (k 5 8 0xa2b44b53645eeac6e9b25f98a8d1b25f9a33d142cf) (br 63 (k 6 13 0x344ad29cc523e4fb2c7b23c90a5659c6720eb5aa67d47c7b4f5a26198a5bc9f57d6d234c52fdaa585b28b) (k 6 15 0xa48cb83aeaa688f17d4f2fcff30cdd3648d45cd4374cf83b26a6ad646d7c468c6235175106a9a3214596a6cb149ca9ab08cf9087fa3e49b7516a9)))) (br 195 (k 5 10 0x18e6aa896e62b452b1a29099ea90fa849a2db1074bede3591ebd) (k 8 15 0x374bf1064795a50aa25baf41f509265ba67aa414a48cbd4f33ece2cf352dca98f87f53d1f33cfad127622c9aa3367315a233d5216ca34f84ec4e7f9f43eb44891168f5e9374bdb64acb3831d1cfa62b444f5a29099ea916a1f5a247af45f9a2dbb19375bc9aa325b98ad124267aa451a7c2c4fa4496f4790735af4b797edbd5858ece62876d14852b0d1b3a56bd2c65fb6c9fcf820ece3e8d662b4468aa43fede2247d1ada2bd17e68b6d2b1a25093ecfc9abc5e95a6887d225071ac8f1a24fb155e5396697)))))))
(br 149
(br 147 (k 8 15 0x27b450e669d4ca486126448d76b28c859d64d9466d62928cb44bf2cf12d517e1629130d6645d35318871ccaf4f9a2df14a2cab8c853d2c57a37eb233ebf64454ada529b33d2f3599a93d2c55911e58af62e11668a0c9931462abe0a294b714b486e7491734ce246ea5aa914bc4935a49528924282952bd16b59a3e57d7d62d663b611792455a6a94a5483daccd613e912bd7e4ccb560d7543c790b327cd1a5a24a943854d8b4ddba5ad2479664992a562302872bca52446ecc60a2cc87d4c57696a9aa37dacc441dd4a5e959588bd8b8593462325) (br 87 (k 5 9 0x2a4a11bedd314b1a666fafc22cd1499066f94537cd19998707152689430f) (br 142 (k 7 14 0xc31cc7f0cfb1986bb2bf3317667b7cc9ad6659be6db4c6992f1be8d18a5b9a6549b71133f1621cc3cc8699be8d33ec22f69aaa3616746cd368b1f0a4dcc5318e7e41966c18b34b8a745d835d8aca93732cdbe1be871b74915a5a9a2792a4996998707) (br 97 (k 6 10 0xa9152bb4ccd315a47966df0d35e8d33448f4588d598cb34cd12cd530f13337d3b9aaa2374a7344fe549a7170d38790f999bf07) (br 157 (k 4 10 0x54ccf10fa98a9b0603ab25ec3d3f41a94d3) (br 82 (br 167 (k 4 7 0x29c8f2b4a2aa717196a9344bd) (k 7 15 0xd122cbd0cb315b6909524f5a25ee7c07335a2a9236c8b3c9528ca1c839b68b95333d3d689525ee2c2b5b64593d6897b8126a4cd4b43d3fa2ddc9e9071cc87458ee549a36d21e8b90f1499aaa254c5e8b6328a26aa4ab5b6908a121c8f314ad4597b59)) (k 4 6 0x11720e8d2922ca6a5bc44cf)))))))
(br 109
(br 87 (k 4 7 0x4cd2f26656c5324d338bafd0f) (br 127 (br 153 (k 6 14 0x23c9743d9337c569ba15a3eb4c5b1fd1e314a9b5a5e34d6651c7c688c5298d64495a6e8731ac532eed65183bdad2f25cdf59dcc314dd3448f339469f9bf372aa98a2292ab61cd5b22c919791ebf) (k 7 15 0x26e9796611e5693ab39db7c8b0b383ab63b91e971664dd1e3441feb656cbe8f8f8ad83b4c569125faeca312fadc3c6995b5994687dac5ac875993728d1e21f5b6597f630d1224dd2b4a383851dccee0fe48c1eb627643b4d6328d1e31419da69fb466e28d093450f6597f4b)) (br 135 (k 4 7 0xc5ced964ee0e32eb22b662a5) (br 131 (k 6 14 0x52c6fd4c314cb399073b196a3125a58df9dcc49aa326f8bd274d56889da977360d7e598d56ec249fade6988b9a2848a631dcda360c6e95aa315a84b4cb3a587f244bb27ea320cb337e771d) (br 132 (k 5 9 0x2cccb34c549334bc99ce5ba10f335f996599a71f) (k 7 15 0x151196a552cafaa26fa6a5b8ad0afd352599a96a9d154b1f032cdf5ad25356665190646525a9c7c51cdd4b3b099a966fcee3eb191f98cbc4c63e56e7ea3851d2e6eb19be2fc364e648aee2a53543c7e662949164d89524a6aa6762662962ea91e4b1d64d92465f1d))))))
(br 105
(br 169 (k 5 12 0x4fd7a4fb2cadae6b34dc41d475e91a2c55a6aa9a9d8935662e28e3f090bd4789d6894ec3) (br 157 (k 6 14 0x2bb2c8f4dc5e8c51a25999705296bd2669a6f899a3eb332e7229a5ec853f3464aff1662ce2e938a38fc2432d3f26f17b5a3f1d23e4794ec3) (br 173 (k 6 14 0x525070d14fe0a5893347c4155a4496a4eb44bd0c528666a9a58549e4b13ebfc9984d55f3fe66b393a9e13359c9d1e4766e8791d83a1c9993351e0e3463f09082b45358fa4e838ff50952c3) (br 177 (k 5 8 0x99c9d0f47c9b91ea7a3e273371971fa5bfc93a2e28e3f090ee4794ec3) (br 181 (k 6 15 0x4fd4729f374cc111999769fabe6fa1ee6a79114d66f2729e478531ae6e938a6962aca0acfacc17cb7599a26b65d8b23cacc1e66ff28e99937939ff0926e53a66c3) (br 185 (k 6 11 0x14d13f33e96a7a6f2719f0747c9fa6e93a3e0b3acc1c7b37ca399bfc83917569168f94e65966548a34f5a3091075e95a6894ec3) (k 8 15 0x14f4dc47da29f9acaf8ffb7acc6ad072cd377fa13a332d6710720f3320f3732dfe41e1224268bfc51c263e21c8f99659c262e1ff1f4de4e26fa31aca761d2c9ba126185332dfe93e4c16654933074cd2747e3a266a3c1d6710753697371ac346971f1a254b2cb37f8b14f4a38494b29d878b13f4dc1f51e5660e41d5f17d67337f859b36c588ba589f2cd672fbfe3e41cd93990e8791f18b1acb3496965f1cc8753e4e5761249d3361e0c99a2e4b53516aa7cfc53f46c58d73717c839464b11e2f8d1359074dd67337f8ff45ce64cca5c7d174f49ba3e659a28ba8e120d653ccd877b)))))))
(br 153
(br 101 (k 7 15 0x14a84986a94849aa32d10a961a6284acc9f08e8ed8f09da2908a3c94275e83fdbc92d3cbf3b8464ce4792f1f11f6f18647b7d6627482a22874744397d094fc9c9097a30d09598d14841fc76bd1a29aa427712e6face4e9fcbc54a425e8a96185e9525093e59cd6129898b071868ea124244ba62a530d5227cbf37c6f97f8b9398b1709faa4d12f54a2a5171fd870f) (br 97 (k 6 11 0x2360e3fa4e47c1f6324d51b075e883a3f3549e2e49d1959b7423d1a93a32df20ea791f9385266a23e4f1f24f373f81ccd632d11064e966a9) (br 89 (k 7 15 0x15a8c9121e5b26885a99c4325c8f0c5338e69f43d0e2b46f9a26ea457e584b5a1e3e9bc9c548df23e4e8f8d63655911c6cb148d2a50e26f274451f2b2712dc8d48c7456a5e5f92725da23458a879352dd3741dbeff1fe2f48d23249b550e5f96309) (k 5 7 0x45c2bd8a9f2f42fd5e2f612dd24e2bd3e5eb54df))))
(br 93 (k 5 10 0x11f43cff1aa319be28e6a62a4f170b7539ba41ca76aaf493aa61febf51a7ca9) (br 101 (br 169 (k 6 13 0x316baa4a88a6b2724e9acfd0914aa6a733b0973169652e4f2f151a5867cee4e62c5c848a59d9870713edf) (br 173 (k 6 11 0xb598659a5f2758c45d4a7fc3c59b7c5498a3f986316bec452593a5e28b278b843a8e0e24e9330c5b7fa1f4b) (br 177 (k 5 8 0x4ecd12cc18a97a589fd2d471f37c908ee549669dc9c9398659a770f) (k 8 15 0x49d0f1079fa5e52e2e4fe3e87a4e4fc68a33a32ba68a12a9c5884a5e8f884aa49f7fd2d27bda8cbd9936fa1e3274b93accbd9a28b96643c7f4bcff2db1fa5a4e6fb0c186a9544c5a5868a7f4b978a5aa5197f93b232c38788cacdbf831172fc9f51cb0cfe9605ea3d2e5e3f85493ea37f8cf585475d5254bc2964b3b938c34bd2149d1727dbf7304fccfa5c7d2f2971751839a9f7320c9330cb3938a324cc38789391ab330c7f27dbf6b)))) (k 5 6 0x4845e9668d22e9398c49d0f6894e7f09d20d0768966a9)))))))))
(br 106
(br 105
(br 83 (k 6 13 0x264276df23d0f33e56116b72c66a1f445ac49990c4c5994d4752b324b389a1c5250e3a9924cc5c26aae9754b0e68b89a7ca6a3a16a7d5993f09) (br 98 (k 5 11 0x1357d4151908790a35323fd134eacc9f2267fa84b1) (br 89 (br 132 (k 4 8 0x4f92e584894d5468d13eb520ec913e1f54719) (br 127 (k 6 11 0x1374752747c47e7647ea62d6278548c2d4c6963259d89727c472d666a9dcc3ca721343a9f4594c9a5a4d84128924d5464d61e5a82ea8cb5438e68909ba0b3345a2654db65dc1c266d62f523929bf19) (k 6 15 0xa11e49903da6e5da7c4f1bc8f9384cd7f2ee4e9f0fc4f1bd3f23e562ed3b87a0e870996f8509f63e0868f8fa9928d1e37d3e2f87d23cb1264a33485aa7d0f13))) (k 6 10 0x83a465191e5ec7423e7d5b88751917131264792e2c851d2cb756d3b22d7aff0797f88f4ac8b43a7d17))))
(br 109
(br 98 (k 7 15 0x8b45e6aa4a428d0f48ba425d106459324391e4b9267d2743e94b310d123c9d1324f93adf25e9fa66971328cc3d66528b3275075d89f2c4a52744ca4abb5fbfc275764792e2756e589194fb5c4e96e26549464df132a4d5d3e234930e633a7c87598b387c4c6c8f2376931d) (br 104 (k 6 9 0x15e4f94a519fc848ca44a92225ba4e4f33513e424af5187d4894ab70a24f4bda8a51d354a27aaf28ca54c97b19) (br 107 (k 8 14 0x8927689a0e8fa47492939961499a629293b91d7424d625293e45d5e2bca5615492f51a2bc9325c8d319333eca497a8d38d7c234bd8baba928448ee47a8c452f5f751226224a497a9db7445a1fb911a88a72bcdf48fa46c99988d15e59b2448a2452a8b392b7318b899d65995e48ba3e83b26ba22f5b5252341d1384cd44583cd7d234bd0f47e661e539928aea6b2344d07848a519ca37dadc8993b4bd2351c47af666133a4a6a5ec8d1384a4a14991cfd332f5f719) (br 110 (k 6 15 0x15e91d24598c484912aeb0aa4a425e8fe2ccc608db897b31484e35f2ba44d1d99a2f351328e9f7510bf41e128995eb71328984c8fb1348d1f99899e15495161319) (br 125 (k 5 10 0x11f334fa3519544b70bd8c847e921897a8d465fe8ea26b3) (k 8 15 0x4cc8b4853e4c92152889cc4486268ba468f57a340cadf4f46145d09529622351d57846ccc8b4fcd42654a5793f5108f17d1a5293e2e9629ec642133317d3e2323fcccdf52adc1ff7352d23a4b0a0fa31224a3616ba2266fa2e1f55e1f56d84a349991d6fa2e7911a8eb266a45c3c89325c9d2429946bfc0fa7343caf468e313af84e62e91a347111a92a6aff476a20fa43e4a485beff07d99a1e1327d6fc4c132a35e8bd5251b098c82351991a0f0943c87c4d6eb3))))))
(br 125
(k 8 13 0x6bc14791263dafd3d1193b8468f3494191249cb26ea8c09f2c932a4c745f9264b96e5dc9d222c48f29cbf52caca898a175525465db5e4e264c98e8a35295320c2248f93a8d3f17149464dd51976678972dcbb6b86b9fe89c6451add4ebd0df44cbf5295149d6a5e85f17ea525d6e35c535123497a4894ab75444e8f24cc6546d11462325b98a2eb4793d24d154e265248ccfc595749996b05266b1176bf232a9c4c464b7a482f633493eae2ae83a0fa2e97a1cc64b2a37f92737c524d18c96e34a8d4b23264ac439afe12b3)
(br 93
(br 149 (k 6 10 0x2751f2d6158f6b3374c5132374fb1d13e8e8c50eebf9397a9117e24d661f532538b329d7a0f246acd3eaf043a2d2f4858a3153e27d7ea5) (br 153 (k 7 13 0x41cff49ca489ec849dd264e49ebe2fa792748d15edd3266a20a532fd076289ac24d72be32b3084cd5662cd8a2ccd793c5c2344d4f48c9c45f5f814c6f9aafcd6212bf41caf6e912475114f54e0beff21c46abd669f057a34dd41457c65662bc91235ae4654ebd) (br 165 (k 5 8 0x11728ca99469f2f493a5e49e2e174c98fa1eb32cea798aada3e6b9092bd6723) (br 169 (k 5 8 0x9dc5d3511748d7e53a7c465313750553af42fc53aba6fcedfe9889aa4e6cc8e12b3) (br 173 (k 5 7 0x1b22fd468791791acc59a469f10f48d66839aebd) (k 8 15 0x2f48b27c4266a4252f49d0fac8b3a3e9bc65072fdfe2bd09648bfa6e87ded8721f5f26a9ba4297a1e8bd5f2617eff174c9c1acc276a745d160d6bf224a74f857b5c8ca9d7a47d374bc5451951a5ec3a1f671128cd5d672314e6ba0e2434d2649a92737e426c94687ced66276b33b9271be53acca31fe9394a57c8d3e212b341c91b5c54646a75edcc41946147192250720e90cbc6ca431f45c9ea33275985ea2e4fa9d1f314848a77f95eb3166d791dac28c838bae617e8b91890abb4d26517146bea8a45d07d3a6e25ca714ea37fced661234ca2e36612b3246d72326ea9d7b63))))))
(br 81
(br 137
(k 7 14 0x93d248c9642ccbf458b5af2ac94a8b4ce323b845a9667d1e4f21276b8a9a5f8a59168721f3b1128c97e9ed35662125aaccee67cd44197e35d124d51e2d509265ba08d9a98443a64b559a7c3e9223b932234b74656647919508a10fa0927d45c642d4fa399424eadd4ebd112a48891e6721c8a3a9f4b4cd0f239492a8828d289244a55b828b122c9f4992f49d8c86ba2e4ed1)
(br 157
(br 145 (br 146 (k 0 0 0x0) (br 171 (k 5 7 0x68d9d7f2baa8cdd6d17a4595d35d3c5466aaea2f5b) (br 156 (k 4 5 0x135292b7544a3a66a8c64b7a1f5b) (br 191 (k 4 8 0x9fadc631fc8d5b49fc6527) (k 7 15 0xada9f9f27b5d21e93dccd907d4f66abd93f8caa2b6d34a4abaa89499ef149aada4fd214ce3293eec5266abdadaa89515ed338ca4fb113749d3f598775ed278b8a73757a535192652768e9c18e6a524c94256e5ad79425338ca4f9d14da79ae45e3e9be4c4266a2cb32aea7e26f6b90891425278b9272651918da389))))) (k 4 7 0x8f9fe87cd497aaf2724e87c64b7))
(br 165 (k 5 7 0x5fa6e8f9af2721f352a26886bb3ca7c5e6a56d4f22e67b5e4f23) (br 169 (k 3 6 0x45a9e528bf93c8d5b) (br 173 (k 4 6 0x2932743d17127688af5e8d72f66a49e2f23) (br 53 (k 5 11 0x24e87c8c49c8b91dec5346ba6ea7d5d7b5be468f92393a1f6b) (br 181 (k 5 7 0x49d352dd190af5994e45c511d5ae29c6cae6b345c8c4648d22e465b) (br 45 (k 4 9 0x7f9aeb311a5e89e8f93e8322e477b) (br 177 (k 5 9 0x22c5255d48535599a25e85ba9c7723cbf2cd1723) (k 5 15 0x1273fc4794e5997f231fe6b873244a50a71452127cbf1fe9a3aa2ed73fd2722e477b))))))))))
(br 89
(br 149
(br 87 (k 6 14 0x13b4749a414b5168b55947aae8616e97a264fb2716a428fa5ecd43ea9a5ec648cb1447a6e514b51868e57d1924e8c9866626461218afc8431184bd2698a57d4d415268d) (br 137 (k 6 12 0xa1538ce5a9a30f4cc5091a4cb7d272be5f85aa9d834cdbea585fd1d35939cc6fa4e37d2f399a42d4d187a6639a4e87) (br 67 (br 147 (br 75 (k 3 6 0x187494d645dfd57) (br 69 (k 3 6 0x1623ea3262a4c99) (k 5 15 0x5d444d63d856c4a323198a5891e49932670863598a4491e5893273))) (k 2 2 0x4d4c5)) (k 3 5 0x1e48926450b64b5))))
(br 145 (br 87 (k 6 15 0x2d6a5ab6a4a7e3197a8ba772713f43e4f6d0bfa8949076da8d17eb9ac3353142fe662d88b909b319) (k 6 9 0x5897f0908f22cfb2743d1312e2346926516ff0b1849334fdfe4653d93897c9ca7899cc24cce2d87b3994b4ed2ed7)) (br 157 (k 7 13 0x234c50a127c9d264e6224d226507344fa8493557b7c234c557d2c9aa4268c3c2256e8398a2be327045fadcc5464c22dd19ca8ff45d0f26a52e930711e4ba1e6fa24849ae579bebf0acc4cbf9aa9290c651a48557535074bd0f45e7a23effa996b35d8955c6bc951916db59bf1f5264f33) (br 165 (k 5 12 0x2bc8b89a5e4f53187a2f3513389d7c43f2e4797e8fa6e6b8d154d35416269fc9c8e8bf89b1551) (k 8 15 0xdf43c2f68e82a5f272ae9f8acabb6f55e0e9b937b3ccc8ea6a978e68fa4e8789b8ce9310983e6c899fe849ee677b0bf43dfe84893a0e87e2d1773226939ae8792f25e82c9dab1ae5ed264dd192137b3d88cc4d7341c973321e8be6d17631164d5056f8459af4755d274bd5e212c59493451989ace7320a7fb7c346267f93793abc29a2e9f8de41c255791e7fa2e66314df4bd3507319e268b9fe8495e45cccb61165f41d6f27c6f16d4698aff135416264cdfe84b7c899fea898aaf0a6ccce6a3aa31f26ea8a8a47d1368a6b2735daca3a3e4d55d5264e879874149aa7e68bfd1f43c9a98b171594f66a68abaaba6f2724f49466675b11f4dd73938ff26f0959c97ad624d6f1cca76f87d21e1f134582fd16ff4c50937c6fc4c2fdfe8996eb753)))))
(k 6 11 0x52d4d33c2662f90ebf127628be5fabc30aa69ea9d163bcac3a96b4ad0e679322968b4acc622cef2118a316c6cf92bc388f9ad5d415be4d5053169618482cf66616b3d2764ed1)))))))
(br 127
(br 94
(br 147
(k 7 12 0xa3d2d2d2b6a995b314fc2cda67d8b36893756d4b2ba68a0a9fbedba159a59f7474fd3565d8410f4b4eefe32d332f891ab6cb4cd1e56d4b4ecbb9b8659b3615ccad4652119659b45f75706b2b5a6519767d98654d5b4b53f2ba90ced9668c946e94b2b6dbb173b6589db2d1f2f)
(br 84
(br 82 (k 2 3 0x659f48f) (br 101 (k 6 15 0x8d55cabcd5514649da3e899f77b0993e8d298dbc90a4622c9f2348f518e614707224fe0fa8ec874a4266aa8d2c45a464f88d51cfcb1aa67da4651aec1f64251b4c1dc892b4fad48d24d4adb4e630f) (k 5 9 0xfb26691a267db5cad242389072ed42464a1425124795ad31123891e4658628c8f56b6c7d9b6dd)))
(br 154
(br 101 (k 6 10 0xa9cbd4d14989c1c9ca928ca12a312351d5c9da9691ab73f30a1a8a323cfa56b4ca49395369e98a330f05694e3ede45ba7aba28e12bb) (k 8 15 0x7f2cc8491fc594f35cb347d49999334e6c6d31b24dd4f4e5a72314653d515353969c4c346665783fcccaf618479673358e261594aa2658a0b33364b51629c93a8396da75b11361851c1d4d69d2c43cd1375662b44a8a33e8950455b4d69cec599230a12c51b336b8a735db2bb332bca3235d1352d8644d1f35d165f4d320a6ec7c59dcc29c4c55c535993a52b5e66226af27244acc9d68855e76b1ab699acc99b5e12db))
(br 105 (br 101 (k 6 10 0x9cc7d5b44d0f15a9cc8d2525a4952da987f2ed1991cfc9fa3eada1e89cc448ebaa49a21f6423453f52672274ada68aea7ea34864b3b) (br 104 (k 4 7 0x36d332aa4eced3f41d2521339) (k 8 15 0x113358eea32ec8525c9f27214725c2899c96e64ccb510ea325c9fb08970fa4ea8e3227d5a54d135ac8736cbb83acc4b93e61883a5c9f21c7313b90a1e82add66891166d8a335a0a0e62fa2c5b275668f09942499d26c28c91236cbb8389727cb343c47a62c356a540baad77baca8f499991f4dd0f11fa4ccd4ba6845a969da8c8744e7228c879289dc7c83a9b4b9094b5de7ea1035cceb29d93330e26a59624154d41c9dc96ba5256141d25b895db393313f4b2ed3b277259084f9765325cb741e7ed7))) (br 91 (k 6 11 0xa72849992e8786ec65335850751acc4ba1e51c4c344a7414b3374c99995e1f4c946546fb1464a9ae20a51a9db2bb) (br 140 (br 125 (k 5 15 0x22c9728d772be9ab0aaf3f14d585579fc8d1327e6dc954747c5da7f2d) (k 7 14 0xa712159942c935c5da7e878bb8391e4fcaf9ba3e6bb6c6dd6c42490a92bb61d6f2a668d5d0f4fe76adb2c87b0c5758b52546196995d96f578bb35cacb2e7f23090abacb4ed4658cb355cc328d5e534c95661f13)) (k 7 15 0x8792ec32bca72ec4fd2119349658bb6b9ba07357bed256d989524696892519565a26619b6891af610b5285464ba1e9f9dc5ab44ff5129a928fb5ddb910d4b47cdd4486e91e4aa65390d28ea26c20e21466b20a92cb2248f30c9527edd35e9e43c65cfcee089b24d79984bccd0f6dacc99a1e6cb0cfb16656942649b27daec44c47b6cdd59abebe8d)))))))
(br 104
(br 130
(br 86 (k 5 11 0x127b8b33454d429f35b693534acab08499a5a11468a52de434a3ab2e2448a8b19) (br 142 (k 4 8 0x698d3628ea529ba9912a2e8ea529baa91a6d9) (k 6 15 0x6748cd544cb12b88a99a9895e4d9aa899132b88a234a14911568add1ba4d0fb155ba4889a9512ac52d4a525e30cb399a969f9a6214a2a546c98665a949a174692947b4d)))
(br 136
(k 5 7 0x14b4bc5f95edb1b661acc49d39a5952cb191695675696ad314999a728fa7efb)
(br 76 (k 6 9 0x2a4b7232699529d16669b145b95e0f51952b02a2a5434cc51f6659a63daa8a21f669b14f232d234cd274fdbb1d) (br 142 (k 5 12 0x1ba5d2d45753561935659f66d9a7091e4619a6d912aaa8b76ed243754d314d2372953a94aa9) (br 52 (k 4 7 0x7921391144931b2dd214195550f69a2e95aa5) (br 46 (k 5 9 0x14b350554247d2966a515f41f73f4ccdf52d341973f4ccdfa68db30e6b89) (br 166 (br 82 (br 101 (k 1 1 0xdf) (k 5 15 0xb1aae6fa9254c4c8f47cd72fcaaa4ca9ccd23091abcbf8c96efb152c3)) (k 3 6 0x3228c8a2ad0f49d)) (k 6 11 0x36d7d2b465986569492a46955a5a87a5253a6edc4569ba51113af8a59dae257d3b6f5716e8b51e8e4eb35))))))))
(br 109
(br 86 (br 84 (k 5 11 0x21c5f47d3744c8f2fc2f91e57a2c1a51d446ba25ab344c8f999f457966c320a51d458e992fb) (br 154 (k 6 12 0x565996248936458c6444cb18c961a4a722cd22ab91332e1e6cb7c9ba5e8fa1e89a96c3075414ddada928e8af22d7e2ccc58997366d5f375054b63f33) (k 7 15 0x514d922444d7cd3464c52668fa3a9694d4eda6388c337d2daf8b1324a5566322c51162d2469959475be47d8634cc5998124d923af62e9135f1466cb4c5251a34962c516319ae874c4a228e8874ed5fa498b852924b4b2a9a88a3b491126c8c5a771292649b2448a514ac92c55923f058c88d1445d1d487ac505475a695))) (br 110 (k 7 14 0x11f23a4c53347692525090e8624c6ba4aa342bd2aa4aba3ecaf3f8e3510afac41f49558a64695f6e22346321eca82a3aa90b32a4bf9992e87b14b291faca0b19222ab96123eb0ce52f29254a735799899a8cb8ac58735) (br 98 (k 7 15 0x41c2347d34846a54f24152d23eb0d35110b24157153642772ba82a5a88c1d324d47723a794b44b69a9aa3b61a488d4b45d4d5058cacc5c44cc1d669d0999f6d9495194f97665a9427c972ecca83a32a907b4be66137585576c966a493a3c95252ccce692afc2cc7f24c2fd328daca5a9a8598fe499f6e2b1) (br 95 (k 6 12 0xae93b52d1f84890a351992aec9894a2a443a74524a946a96da1cd6f0ac4316cbbcb83d91ea9bd87b2ae55d1e33a34bbaf84ee3e899cc58a2e6b3313599899a34849232d4752a24a8d4754aaf) (br 101 (k 5 7 0x147352cc1c53551d44a90874d51a585075493f8ca9447c9d51a1e295bf05) (k 8 15 0x1929721c8f24c9aaa2a307919552bb12e5d926b127c2a507478fa448ee9d0fe0d34946832d8507548a94e5079aa32a51770509a8ea5a464a6a3b2123b990c44c9128cd74aea67352a51a15d8ca7254a352d1751d3a884b7c5d24462484d651a2e9512a53258a0b6104123e554c51a849222ea3a890a3468fab1a5a8ea27070df2ecaf28d0f4689aa36fa48925ae8992c4fa43c9196c652a34d352350911d445054688d445054ca241f5a7a926a2251a2660b732a44d5059d9a689c1d3ab3))))))
(br 89
(br 154
(k 7 13 0xb54246f94669a3e2a6df2bcd3458dfad94747d5365c4c47da60f65bb4cafad95b524ad2937341dbe6b90716aa6b5cc320add45883b7cd75dccc998cb468d2dc8391a4ea234692b4cb3169a1ba75b893758c8c4396e1c90916a84e846fa138930a45aa2ae96a84d651a1beae96a8d2e91315aa3484d2535074e60a29241e72df42533575633b)
(br 144
(k 7 15 0x4ed0f2ba1dd169294e9d1f4b504ca76b2b28a2a569a8e95d4ce0a5ab4c698d3a688d1cae2264ba3ee3a34ca74ccfb82962c530c4669a2e88d4aae25a8d23aaca315622dafb4ed332775d5f44ed534e5f699d360a4dd311f69bccd138eb7cd70894751a2ea0e5388fb1a8d25f4528b4d17e83c752ac9)
(br 164
(br 100 (k 5 7 0x11d4b461ab430d5a969d4575166188ed35074452a8d0fb516aecca22dd) (br 136 (k 3 6 0xb7315bb3332cfb) (k 7 15 0x26218a9999a76dd1329d07da648757d3b6b5ba4ea54ad087248f21bb6141c83a32df4ca344a93a5689d2b4d2374eb711ba56d9444c870fa95c497edc93f4651fac84eb4ccb4c847eb28d274bf228992e86293a8d3484a97e61a64eb4d2b25f8a32fd59919a648d474c6271d)))
(br 174 (k 6 9 0xa6a2249d92fb276cb34c8cac32320aacabf332ea232b0e0d625cd2347d19ac9334b60a2eca3374c55fa2753) (br 179 (k 5 12 0xc915a6e98b2332c2b97691b4d5b23282bec659760a32de7683a8e91dbd87698b734dbe48e1f53) (br 184 (k 6 15 0x2be62ccc58a76d320ecb26f233ed050bf4e87d165ba2543c8e258552dd17e9d2b562b28dd2b4d23aa9a88959828ad2d59353) (br 189 (k 6 15 0x414c505e8c97edd17e58a751d1a66e8fa3756d4b60a31485348ea56562b2a222325fb75928e9654d26669ab6919f6133594154d4444495a61a0ec9a9a5464aca58a0a88a3aa9) (br 194 (k 6 11 0x34cb6937586bf332cacb20afb15a46869a758d232dd25532272df272dd32e0ab2896a54dd2b592374c332c56b4e2353) (br 84 (k 4 7 0x2250746561099c15a6619ba375072b59353) (br 74 (k 7 15 0x35d072c33348c9398a6ebec21ea2c655f2dd276498a1ba56b1b595e5096f90769d4cb995a8cab66ba0e5149142559a9eb469a467d8c557d19324d3a9e8c828dd4c9472b4dd64a228ee646193f7d91d91a278f) (k 3 5 0x4445fa32dd1f51d)))))))))))
(br 144
(br 79
(k 7 13 0x2d4c532c35ccb55449632549354a227192dd3534d2a2642d4d44edf6699970562d345197669905295971d176899be6985141d1d21c28c5f4ca0e8ec1596464991f6d934d8a8d176899f624689dad5d0714154745d3c9fa4efb24689a9d2565925628cb6b892b2da69d)
(br 84
(k 6 11 0xc526ab8a3a588995291d628619f68d294c52751d82b2c4ccc33ec4d2751952962314a56957d0a5898eb5c10475154a69a5454e9078e8cb428cb4694ac9)
(br 59
(k 6 11 0x25f1d1341fc7165858b2ca169a74589f4851ae6f94e65a94126a5264b1659864b96e5fa3452d3b5acc56994b35ca7618d7314d937df695)
(br 49 (k 6 9 0x5852f8ead47d16a508fa8d127465356598624acb1bda69d29a3e94e29d2541d926285395e83aecc36f91d325056b8a135da695) (br 44 (k 6 12 0x3f94e9a97e938cb23ca1698e29d1f441cfe35ca1698e2b5232a50a730dbe5f9b26b8932ed8a24ad7285a695) (br 39 (k 6 13 0x692c54d1345d0874d53a651d47d21442c14a5234295054d51ace8fba693a8e8fb62898a34c95f8a33edae95) (br 69 (br 95 (k 3 5 0x16282b2c5bb24d7) (br 83 (k 3 4 0x294659f71d1929d) (br 107 (k 3 4 0x4745ab247dc14a5) (k 5 15 0x11a26a6a93a3aa52c441d4a8e90aa10a153d0765a74b513a711f4890712dd3a3ea3c4ea3a95)))) (k 5 8 0xc348d133ed3b1266fa26699377dd9c7d8935f98a6f9a7530c97d9a646b3a4ea3b3f))))))))
(br 84
(br 159 (k 5 9 0x35c57daefb14e5288b29cfb6b98a56aec0faad2954648e5e2652324d62cb14b6b996d3) (br 169 (k 5 10 0x3ec9d9764455a4ea4ecb3146596262b4c7db7423d5a62869a974d1a7052af3b659bb35) (br 174 (k 5 11 0xc9192ad16d515928ea229d14dc48d24c99258cb519314dd16d4771251531586f284a3335) (br 179 (k 5 10 0x48c933ed132b4c50ad51e5aa2a629db2c7db7464a22d314f6597669a1335) (br 184 (k 6 13 0x9d0cb254795298a7d4746193e6290ead3746289a2949d32cd33165a56896a94c52b45213acb2b4ca50861ab4952954d4b59232dbb49) (br 189 (k 6 12 0x32e26ba97f4d2c56526693c449191f48d4589c745192a58889a974d18d5f4edae8298a47d4b42484ced9657dbb35) (k 8 15 0x4ec84b2c99a4efb165a59625faea5349bc74b189882a76cb15b2ee66a5a76d7196dd9aa2c889138e8ad116d732cc53766b990bfa694a58aca4ce2244ca31fe3a20acb34cc5246dd9a91d27735cc8b5a767da8d9f2229aa775726b0f278a349cd34cca4c3cefa323a58aca133132fe9a8892344d33184a74266a9f12748e3a58a22b29374ce9a29f130a5a6b2b230ad23cc54450769cce6b8f1138e962b2a222b489a76d731423676cb3766b85)))))))
(br 69 (k 6 11 0x53bec46a3293b2c50aecd30d937e2644d469d976376461093ab0c8d2c4a6b5ca16986fc4c4eea68e94654d4b43e2691b2cd32ed3f35) (br 59 (k 6 10 0x7b52d231425694d37cf6a5b4c618ba88a0a2896e52a8d3b0df35c7b28df628d9632d3769844cf625a9649e76d31a6a31136f94e84b2e6a9f) (br 79 (k 7 15 0x4660ab3ab258b7c6735c999eca341c6291259cfb53a0ebb2961627f43d2791926099a4a351949d46cb1969bb4c6f95e87a966b94b44d4601f28e267b12d4b109a695b49dbf3b698d313b54e26df14b091bea765891a9d0908d4757e53cccdf34d7735) (k 6 10 0xc33dc4d5352d23142568df3da96d305f94e99a974d919a6a3031b5d1f4fd539986b97e8d2c646bb0d941cb137d76898d72c5a73b))))))))))
(br 78
(br 155
(br 105 (k 6 11 0x11a21d3239890d24d22852d2355264c7429cb63f96a48cc936d0e2dcdb264b13ec4c36c952851e4396e3f87f6888ea54a953b0c9a8a98e9332257926a8b97ac928aa94669a92a72d7) (br 109 (k 6 9 0x37d333eca334451a665d9bec30b75186f57cbf47d763154557d4799b5ca491a62846a23332ed5264c74afa8e4cdbf13) (br 111 (k 5 8 0x599a3134ac9fa5668bec8494abb26a31aa65d91341e568b9534ad171fd16c3) (br 104 (k 5 7 0x26a8c91193b0c4d64e88acc4466a44e4e4d632a30a38e94a5ea22fb) (br 110 (k 5 8 0x1866ba270548c61a9695a27352469aa0e97b2511) (k 7 15 0x39a8cfb1f6a28d22faec425275da1c29d76519167da9428d272ed2a2a55a45ca911ea145b0c4d64ea4a5e8b91751e6612f5ea428b9664aaed271fc5893e4aa8e4626b4b4cc9aa0b278985b976bd4fd172769caa5f6d71f6c5))))))
(br 162
(br 132 (k 6 13 0x534c95646dd1d1d14b4e4599464fb2c59b7e6a29b334e51f17f3537db6a49a3130512c4509a5592366a529328ec1c2b48b998cb9d9b63f98656d4953e6a36ebf1723afb) (br 142 (k 7 15 0x11a50dc430d1b594445aa2214b051866d946b22b288974511bc7530d42590a4aea6a908a1556924ccb0d277252752691a63e89f2cd3f6e4b25569231493294d32ab49909a2992e249e92888cb2fc0c241b8b5d1a32cc535d4282aa447cee359064791347d4e21d2a153135095a284ad349f632d57535ae4f454ab5862a54ac9) (br 107 (k 7 13 0xdd2d692a6afab105acd5633929b1926a346325102966a65554dd5489aa7aa9469170cac322fb952563710574b59a9a638965628c85952d644d62e11f43ee7352fd4f4669a4846194b53da71736e4a4ed274d6ae36d1397b244d4d31b7592ca3305) (br 137 (k 8 14 0x19952490a929595d4cd2ba397d6d890a92994694b5913d524b72a51949eae6fb244ae768f9219ca6668d34a69924a952324952a65668cbc1a4496e8ca5a91a52850db59d586923748d5f4349b668a1cbeb3b95322be91b4d0a42ccd2a19c85291a58994872e262a84dd548a51966fac63217f2c8d647a3e50b7c62d4e4191e5f942ce95a4ad345e5526dcbd93352322fcdd2b456acc8ca54a99a893a32cb14e56966d3959334acb0c7db705) (br 82 (k 7 15 0x45ca92665db6c499f6df13d9391a9a89749cbf0fabb43c7da4cc3549493242e96223e0aa9153192351626b33525072664314990a6aa31167d9be834f85f8faa9235b6cb0650a48d465967d8beb22655548d6db1427d9661a9c19519a6a22d1) (k 8 15 0x121314ad37424d16998831fd3e68b2c34596a309f659a2d308f41d423e9061632b11b17658c94e51956829cb359445792563763e4d55a539f6c926a58c652a3ec97a4229c832b60a19962cb14b5395ad35491911a9729c8f23295b7cfb15a8c932dd599074ac7d0b11f52b9aaa254b2c952cc69952ad3edb668b0c22f7d575966e91a5666a82a227d8a12b44794e5bacc59a5e82b7c4696e5995adb232953458691))))))
(br 169
(br 132 (k 7 15 0x30cbb3ecad064c6464cbca5233235e927112c2a7abd9a848e6abd2656655c899fc30d629eccd5249e2ecb1f63fa2edf19244e6a2352d2c4bd1c5352a5664aabedb22e36d1764b74c48a2b89275c57ad1) (br 137 (k 7 15 0x2f495324d10cb2dd7a5f93e4a9ba598bd68d5c53505a895241d4730e6aaf8cb2fd8a4d5a228d934b28e83abe8f891a33815b49793f591926918687192a51f6ae970a95891ab8932828c32959262823d6656b0db668c3c2b25ad1d2d4d5495d5964b549ab8cb9798a55d2f649a3271b6a492a4f94d59a0a21cac9933d9a9a2df) (br 147 (br 82 (k 6 14 0xc5908acdf4c9485498b88fb25194f97a6883754b2cb712f4152155c4ca44a3658a95faec549a2c3) (br 72 (k 5 11 0x53d4b47d3b4ac978998ba764693b4bd235e93b9aa22cb13565b14a493e82a6a4ab7cd1) (br 62 (k 4 4 0x4cd64be8eb11112aca7735) (br 97 (k 5 10 0x6e9432b12b4654235a5465c5c12f2f1fc9ac7d96bd196a926ad11966f9a2b3) (k 6 15 0xc53740aa46ccd3b18c6e20c8d18c923473e34437ab8fe5ab2c484b555c7f65c8c45cbd34596a30d1484b5658b548656d3))))) (k 8 15 0x68b6cb713320db6bf29c5faec47d0745e6647d2b45e4220d225ab2c659b6879a2a30cb36d525b9a647c838c98fa2f3b3ef2a277351668d2dd193452234cafa334d16234cd5113e8a911a549becb29d4a25e344b3b1c7c9dc5d233ef021432b47ccb3ec41d1f87a2e7dceeee2b4cb41c7d996a9196569f6db1b66f9628ca6a88accd1b68a907d54a2ea72f48bb7452ae254a6a88b4417a95a3458aa666cb37cfba790514247996569114152a43cc72b1076599269942325354152b2108d4d59656b6c0d68d4c8c682a6a8cacc41d9669af469c5eb2c3))))
(br 183
(br 125
(br 136 (k 0 0 0x0) (br 142 (br 111 (k 0 0 0x0) (br 166 (k 3 4 0x266c942549) (k 6 15 0x52489265991b709292c915159d7b45e7aaea9291a5a645054b6c38964c9ddfca3a5ab0dd493a976b))) (k 6 12 0x13b45d250a52dcdb3457aaf8bd91a2f7106067aa8ceeae91a2e45e4a6fb248c96e5255d51d23898c52de9e2de122af3b18b336ba2e2dd874d0df529ae61a2705)))
(br 137
(br 109 (k 7 15 0x4151d273232132f13951d0959ca6cbd3d9a935b68a92afc11668daf9952358b331665f98acbabf6317113f3d21e6622c991dc7f27ed62f446ac463112a9254dd11a47accad619a30f0632466a122b3294bf468fe62b7c878fed3) (br 104 (k 4 6 0x515f5710a2beae2a513da6ae29916b1d) (br 144 (k 5 12 0x93b0c295512a5199d9195c68e51e4e224a94666acb31421c736592a5097e6b96a61b243a992dd) (k 8 15 0x4f54749c9ec8c5493e4b8a72d484cf44f666245be84a7c52a123eaa59629c21ca5475161b96a9f2547d5188eb250922441e1e97a3e998fea91099e92a69af5862349ca126947434ae2752129cac4c2a7a4a9a6bd0b56598a69c8c30eb22f4d25897567352669ea4e12d4f57ab8a9acb14653596c33145accb2d7022d6b2b6b4c184c3a696a83b2459abedf9a85ad7987a3e8cd34df2da52ce6762cd471bf354ee3b49))))
(br 145
(br 132 (k 5 8 0x14f9aa324be4ecb1a2c3059ccd529a96e2ce7e5cc7f3452edb) (br 142 (k 3 3 0x34c5297ec9) (br 147 (k 6 15 0x4feb22aada689214d5174fcc55291722ca5348a93e8aed65354452245c45e8d8f61b2cb70b565986d310e3994abf186b3) (k 6 12 0x45952cb344c529cb727aab97edb1a24d44723517112bd344484fea96594e12e8d2a4b759869c5e9ec3))))
(br 109 (k 7 12 0x10918684b2c619069f9664fd2f1c48d51b5c4ed4b518c32eeb6b5d1d7645b95309999336f9a71f1a211e5b9665190f3308d5196717345ae23cb327abf92fb99673b1ae3596632d1f3313957e76a5c7d870f08b9a34b6b94a8498707) (br 105 (k 6 11 0x32cb5a2ea39394951f20b0f49e76d71cc93a0f1d0a92f4d145907bd91f29d279d8a741e2ec31ae3990e31717619054760f4b) (br 101 (br 165 (k 4 6 0x9f51966d71a2599352a62e8fb0d09) (br 173 (k 5 10 0x2ccd19ea932753c8bab2d9b5c54966c30b3494d14fd4993a5e29b33245572e6a38b9493461f3b) (k 7 15 0x157306319661a254d3d4947d870f24a8fc9c8b84ed1145a2e59e2c22e8f4f9395951d4d2b31706c87a2f3b28f836b935535178488b344a945c2366a54a4eb361ccc84a9e2fd3b4fe4e60d3b978d709a962c32969a9ca5f3b878c383dcc49d46599272cd8649c6baaa61a1293c7d0799dac938c34fd4f35d091a32fd16c7967279993b87a0f63))) (k 7 14 0x6727c979d8bd2343aafd16d7314d137c35d4f1a30747d1641ed625e8bb5d7f1a28ba3d2529c6fa2e93c7c2a4bd3461e6f9578bd3e76097a2e66d1a2ed72cc3451799c7d0737eb6c315b53d1f61a0f4b075474b16b845cec6320e53c5cd12f48fd2d86a3)))))))
(br 197
(br 176 (br 132 (k 4 6 0x91949346674d13d7da4699c746da2f59) (br 142 (k 6 11 0x1554b4b54148d22e2ccd39097a27b55145a94b5a2990db37d12692669ea6b5926655d33968d72fc894697b23732a916d4d5c526b955756a24f852bf6d5365b49) (br 147 (k 6 14 0x1965196e5d92a59abe32cbb2cd3f44e5e8b9a668af44cc91a673d67d13a4b3244af3352f24be3305) (br 107 (k 6 15 0x3748d294bd534cab521d57db68ba4687521d17529554b48da697aa929a469239a97a29b2d376926911a9a97b790db484b327abd348d34d4a5314b3591591a4912a57a8917a549f71923305) (k 7 13 0x45cbeb12a6a0b81246999f65257989e5454af28c8dd2a519589327d226525195e66a82a444666a91a0b77292a691f44e6b6d10595a6a9fa428b85999656b0db64a97b5914e6f8d136cdf89ab2a51966f9ba689f74f))))) (k 8 15 0x1115349ea9aae8aac74a5a888d57d4d2f70247527889215b51d49d33892426d97a4762e879f64ae4e3ed172547daf487b6dae4acbd36da9898bd11ecb1acbf29d4ac926a82a9a444a7a0b4d4c8a55b59379185192952f65630cdf59d5d27b2521f2b475b648d2f4ce4227b5f8bd64414c929642564c94a9525eace51d23536ba2da52ac4c99a89968c6448c5da4e91af66a4d5666e9be4d52f44d236d8cb4ccc32cd2336e2e17b895c5a309))
(br 204
(br 176 (k 7 14 0x1554843148a2e84f4dd4cb0d0935d1a52d64848d3acaf44e4a92bf19589a537489b8919288baac8d71ae55564b8ab2c34698111b595e88d2f59d2d51952cd48f8c3599ae62895a6b492246297a994256a18a8ddc8a5a9f332ba90c9c93a129ed1cafaa244d3254cbeaa567231d0ddac8a5a272f51d3f4caf29ca3305) (br 136 (k 3 4 0x16d5651d26b27) (k 7 15 0x2335153c99d555d14f91b0e51d4f99a7653d55a5a5629ebcaa33559cd14ae2630c8cb5d134d61e0fe87d55514f54f192bccd452d33aac864f2f2a2aea325b55f5d55d5466a52cbb34e3a44e424d51d4ee57072268e9863e94a3266a84b7c4c91a52a4236c84a9f174857a564d744e0a625519ace4575214c8acb4d195e92b36c95cbc52c5d9325)))
(br 211
(br 190 (k 8 15 0xfb17f231a2a325ebfaee9d853dcca8a965e6b32b878a934e2e22f3b83917a795f7db0cacae288a46978b33ec7f2447d179658fa7d9be62a962e4ed3d23cbf3ed2b908c92ce6b2710f9da9eada6636c9dc3e5e53d6334d5b1598793f338b89d9a699c5c99c8464cd64e294b12f49ace55917a894664657d27415177db5c34c69cad7a25f2b59f0a564c9b8887acebf97eafcee421aeb3942ecaf2c914f34963394666a5c5a3132c221cc34445b9a48d0fb30cfe99a4288aa71224268e2532555b91a66da2695d45a9444aee05922666daba36cc995d2d4f4f6b31d10754ae236ca59bf132ae6fc9d079a891a0f35ae93d2b6a79336067b3506dcbc9f998fea98b85297b8929a5edc5a309) (br 142 (k 7 14 0x5344696b2f4f53525a9a91a2428d17505ac9554b50511595b892d349354b772565332d52dd4a24564bd6a4a5659be68a6435e7a23f6d1a26fcf56a2266adc9571b65e9046d97444ae29596d244ce4e5babf091b6699ae4487f34c46cce5a26789486aaa9) (br 132 (k 3 4 0xa4d64346474d24f17) (br 137 (k 5 15 0x97d64a5d3424f2d2d48da491254a32bc8bd9c8a6de51fa7aa29ecd44e5199a9b705) (k 7 10 0x4ac6591f234bd052b2829a2911f4a697a23517ac88b2ec99b2c56666adb4c87aae375914b666db9aa0ad71056598a688bd16b495e4829f7391167daa5196ba9452a5e5eabe234a52f6b21a7598b94f2332f3ed17a69394be0ac3)))))
(br 218
(br 190 (br 132 (k 5 10 0x17ab72a4b897a29ebcc4d194f69b35574d10a96596661ac66da4717) (br 142 (k 6 11 0x45d114148d1174ad5da5a9ea3a7b5915daca4268a6445d0548712a93729a9b6ca9334acfb8b932c9) (br 137 (k 5 11 0x28e919514f656b3aba51e43594d41a482ac66a909a3391a2aea6b19256908a55b4a8e066ac9) (k 7 15 0x26acb2fc658d66e98b2b24ea788bb2cd153e46699b653e96119ac8b5c0ada93acd9d2b2349a3799591749df6c3139589594c9f423656a79f60cb90a57595e4fb4664e91196ac9f65389aa56cb3ecdf3164ea52ba53d595de2e45d7128f595348bb266628f336988bccd574bd472db076d8a5465592c453d3d29469ac9528caf64645df6d7)))) (br 132 (k 4 8 0x29a8e94a36cfb5eadca6a3aa917a52c9d19) (k 8 15 0x1811ba29cad4f4dd61d6430eb21868da68c39adb4699be7d94e415ba32cad29cb32f4a9619a4c091934eb2b6971163351a32f416268712da6a6a7d11a82a967d85ecd50589a442a5966888c91a548facb37cd189a9425b495e519a69794e5195297a12148d12114d22ca32bd0b28cac49097a2ca728ca96b20471851799a344e7228ca94b114d21d3d998b187c4e6a3ee0ad727a564a9465621ae2245965a33595e93d5b4dd4fca9225499aa0b2724264d672c8929a834712bad5446e45052d52d26bb96a51234cdf3452d4c93d61448e7a95ad5b94d4afa9a5e92b2da485e9332d235531d)))
(br 225
(br 190
(br 132 (k 6 11 0x24e9da46898b361913649bf3509acccdf8996d2a5359193b7db6c3faf653c99b033d9a93b93abf170bdc4ae2d1) (br 142 (k 5 10 0x5848288d57d054446944e24484d1c4a6490b024f5cd645b95b6a296abac915da5a9ea3a7b59) (br 137 (k 6 13 0xd16152116161d5153cdf3492358cd49193337e56b3aba4ee43590bd57521349123455d4cea4534df41e7682a725466b792ba5ea0a4d4952f5624853dacc649592a5e93b4d4fb9095134db6c9) (k 7 15 0x45d2b43c65c8c9194e3e98abb1965fa8c6fbec29e8bb2d1e4a94e5e5a241d23508a52459560490db73a0d6a3cad3356d0748d952478120f6d5994f4ecbb7db0c658c55d9460fecb254a91beb3619114d4fa25e58a22cb314df4d5222f2ce8d63eb2cfb37cc552c9c1a4bd62672d4935bc8488d2bd2a5128c91958ae22f52157446abb17ac861ceca324adb34cfb649395e5594660ad7))))
(br 142 (br 130 (k 0 0 0x0) (br 200 (k 3 4 0x1352d45aa2509) (br 90 (k 4 8 0x16d655b92dacadc48917a99424b6b8b59) (k 6 15 0x2ba2a5599592197b0a9e9afcd314a4a56688bdaeaa299a9ee2a6a08349224a94252f4cd3553f0a2b4c5a698357d4d2e85ee24514aaeb2d)))) (br 132 (k 4 6 0x8ba7a4f5195e94b59059b6d6b46a334d) (br 107 (k 6 14 0xbd4b491abe8bd25792241675aa5b49999172eb49918b589af257d172f6722f5128ccd4af88d9e92152a2e2d49ea4a8d4657b591219caf2aca3305) (br 137 (k 5 10 0x515e4bcd7cbd2928caf34d292bcdc48f9bab3af35909f2cd3d9aae24aaba5e9b705) (k 7 15 0x2b3793151f059a9f2336cfbca8fbbb882e564e4d54dc0846a334d0db8fcd6da4ac65a966d9beb314e56adb1f5e6b2c3034b0e6aa6ab24c9f48c8fe5b86a2df2a5191a7d959414d193a442a596629a22a4d129d86a5))))))
(br 190
(br 132
(k 7 12 0x9d94f466464cd3b838bd32d6349e262a4b361913649bf352768e8a6a3aa92f55d4d6464d54b4be0e13d32e6b3337e26db2ae2fc9f2f68f65e663f8aeaf35b53c99933c0cf66a4d54f93abf170a52f71216a52cd54d2f6e2d1)
(br 142 (k 7 14 0x16114a96a0a9095f468874b46ba355f4151257d0511aa934a23890a916d4f59721347129909ec5d5d4ad35a8b42ec93d57551c4b522db355770288b245cd7f56d2344d0736c315c18b9872b2575da592b59d5d36e8e45e9e2567b59) (br 137 (k 7 13 0x4ed2d0d3544dd4f6b22f4a5684b18c9474bd922f6732b05ecbd23ac959234b14bd472f6722f4d364b6c5c557286b264a7a9c9594f55d4e67621e5fabe8caa347a69394657991c842a2c0b5cc0d9ca114b79648695234fa42599b65e9a4b0a46b19c96d2945eb02c98ccd42326998b4d4cae2d1) (br 107 (br 104 (k 2 3 0x5ee2571) (br 109 (k 5 9 0x2caf4b15353526a48d17a697aa920ab8a2416ebd1a505448b35913d4961e839f6c9) (k 6 15 0x13b48d0724e97a662d4bd296468393b415f7212964e519918b892a5ea9f239793356cd352e0e3264f350c352a0a294c5235359c84ed2faca724884234af535415126a47d295524ecd3649f717))) (br 147 (br 82 (k 5 12 0x17ea7ac2a8a7a549554ec2a6969dde4fb90b2c5e47d659f72b4d4df26ac5) (k 6 15 0x242bf3149a8fe5fd2b9096acb16a90a1ed31214d596a30cb90aaa508bcaaa50b2d7a5492a32cdf599f6c32229a9f40bd4cd648917aaec64691d48d2c5116598a6fa6a91)) (k 7 15 0x11743d2b1965f94e830acc3d9723266a59befb1964ad8a5faec659a2a31114d4fa11a549becb29d4a56d23ca92b48f0257cdf43eee5cc879432b56d07b6921196bd36c3496e8caceb222f791465aa8555a795745d4b53cbb57df6c31be6892b1fd3b53c4ad1ea79a22bc3d173ed8691))))))
(br 142 (k 7 14 0x4acdb4853508d95a429a97da959cb71353492482a5a5a9594688a2352d37cd226a5e8d3896f595b893534772234b54b7528912b484bdc48c4c8772d49be68a6422ed79e8d0db535714b8a6b955756adc84928c4130b35174957145ed754d96d2445e4e37d6eafc24659a66b9122965d9a65b67cab9a6491f6939fc84a6aa6cce5a2ae99af789486aaa9) (br 132 (k 5 10 0x244d72fcdf46a334d1a545d4d4f692c292a32cdb5e94b59) (br 107 (k 7 14 0x2f48757d1748c2f646afa2f495e4892468ba5a5eaaa46a92bc88d4492f8cd34348329c8b28c9552d5195e844a32488d2bd46917484bd4654b590bd11a449529ce44272b18b8a23ab7459d0fa4af29c912b52f32d466664b4b516a8d22e5496e9cac4bd2ce6d97eba8b21948d54af27546646534af90e9691b49224a95e53946627351219caf2aca3305) (br 137 (k 6 10 0x46a5aafd257929297af28cd34b69396ea7aa6a5f592925259ddc88d4492d54af22f67257e333509f2cd3d9a92ab8aba2b2cb5e9b705) (k 7 15 0xea58cd468af50520a166a7aef2336cfbca9054d64e23e93a9e53d8958cd54dc08a90fb46a334d23e93a9f35b686fa0a6eacc5999656b6c95135659a6bdacb0ca6a4e12ac3ac8ac8d2c39a9f49aa0a4148d2f6b24d6da37cfba79a2525791ba9a97b59414d193a445657917a82a65192a596629a24648d36ca9344df29d86a5)))))))))))))))
(br 71
(br 169
(br 97
(br 125 (k 3 7 0x55d665894a8d464b7) (br 109 (k 6 15 0x2b4a320a2b4a356cd92951a0ea43a3456c14721cca322c8f350b3294ad46d7c19c732f49728d5b2951b510a3c4d1f25c8b28e1f19226959a2529fc59adc41d375692e4c96ed3) (br 101 (k 6 13 0x9728d6f55d4b546468984b48c91a64972128ca8c95a84a593af431a3246acc3e94ad114f4ae4f17) (br 53 (k 6 11 0x27a952d451a34116518fec94a99ead0a12d5a66caf4415354a9075eb74569ba9097aa717a569bad1) (br 37 (k 6 10 0x62c3b2cd4f28eb7c4d231665e94e56927689bf2b226918ff7b0b799a26959bf5b0c9346564d54d326274b) (k 7 15 0x16668c3c8fcccdf49cb734c0de8d4a83fa555a5e87d2b4bd45d4e294b768927242df59cac9aa42234bd17aa71bead9587f34ca368a2e59e2c83a268ba4f7b11a5e94e569a23b9676b12b699be59d6c56a2e689674b12b649a68b97a19282c84bd45dba34d420fea52dda20bd9391c692dd668b))))))
(br 137 (k 7 12 0x2cca72f63fb2c26a62a2d963eca757d1f22d6649d2c5a94e45883cd445aa551a5890c64a914f51aba8c2b34711684cd5056589aa0acbba8b5d1d05ab853d7a59b2d5b1265b9ae5f270a732566519b70f0c5546b252a9a6485fb6c9729ccf32cb39aa0adf) (br 82 (br 125 (k 5 9 0x17e659cca725c2a5966794e3fa2cb712e45d2cdf) (br 109 (k 5 9 0xdf25ca31454c666519bf1f4244948b25ad14f92651c3d23) (br 101 (k 5 15 0x4b54b37c12128e32389accf52d7ab6a5a46c9c939272b18b170aa8fabd2364f23) (k 0 0 0x0)))) (br 132 (k 6 11 0x52d5b1169385f21eb6b323f3b37c4a8d13590e9db4c4649a89664c9d1f5ea2e325bacb1ba2ce4668996db246a3ada5653d9995fa59befb) (br 147 (k 6 15 0x9ba568708c8e44b5e9594ca22264a11dcd127c4f37d0ecb0142abaf5113389e3f92e9165a6f2324c2f511658cb43a76a31969d8d6d3) (k 3 5 0x13345cfb32ca3))))))
(br 155
(br 105 (k 7 14 0x4ad3353ca7c8c5998a538b3264a329cb73ec4c1474d898a391a4b3b13989cc489a772725699a26a7a8a9da624953b1ae4e8712a4d57a26adb1928ca5445a329c9123faf55a6894ec30ad2baa15e87f5150737d2349e6a68c241ae46152a5d85214e626d7) (br 109 (br 111 (k 4 8 0x20a56c4d1d294899f6af27c465355694ac3) (k 7 15 0xb330cb7b796f2dcb6db91348eae35cc333a333313c5bd4d4e6269dab697a568b897c864615c6b24d5b4ad2f48d35ab854c5cfb48d972dd1999a96af0b7c8d0747e6a294d720e8fcd51a998d754a32a3)) (br 125 (k 7 12 0x49cb719e9daa48295f51d05b09272ded6a6a4abd1274aa96294bd5351154546ae8a982b443655ebd945366666f90593cac32457adc579936b37e3a1925b94b5749676193276959724e99dec4ad5eb75453991c8457abf17) (k 8 15 0x27c90b7c37e661bf13459132d927bd893cce96ada762bc8b37c6498a6fc4d3b0f699927279592124445d5d331169da232791acc344b309599c7fabcec33d16ada77232471393848e4e8b116b74666629c59a2edd0498ff2795a96998f68ba46d11668bb255e15a59cad17415212564d567134cdbec3076083abb1692cee464d52345eb65991945e66375230d2c92953b8989d9271330e9615eb1cec579af5b52d332d88caaf1347d2752489c849f06e9af3552521aba4f234ccd6a3))))
(br 183
(br 109
(br 145 (k 6 13 0x2347f2dcd3266689863a9358f9333457e7dc742df12bdada8c9199a9a7090ae9a34d8face8ca7a5f9f6119a6a950965967abcec1fc914855e6985866a458fe69b0e1f13) (br 125 (k 6 11 0x13b13360d5b5c677572f6a8d2c5ee67470abced755854dafa8f13111999466fc7c4c51f4e6a2bdabf17) (br 131 (k 4 6 0x1466997f4b2d669ab6ab9bf13) (br 139 (k 5 8 0x35c14da330daf33146bdd6c5194a5495b52ea262b2c519bf1f) (k 8 15 0xad314a6d9c6466a30e429da624267269d1caea3a9c97159d7b475219dd5c30da62333b6fc7c1be878e85ba34a35295f5b4b734c8761a122c2316ae9ca9b9517553561ca92c2a916388c63f9a67729a82a3a55d4d9dafab38a3a3b615355724a344eebf3d89ccc424c39985f9521ccc32445b18a675995b332bea88c322d519a919194892b6ceaf89cbc32d4a14a4890f330fa69dac59b7e262b427335255492355a4c94b1334446a3e5bacc9a91a52b2d8612a528a65196f331335192a5e88d5296ec3345af0f)))))
(br 125
(br 139 (k 5 9 0x297515ed5f2aea2a7659555545315164aa4ac327) (k 7 15 0x9dd5c91c95615348889e95eb76948fd7d512af27b89274e71e47511c28a6cf4bf52ef6d11615fd1d5d64e96a7299aca8fa9a535399da234914f37e665ae4e4943246f2dd67574e6764ee9a55d2729b334e60a4ed3d4e64721))
(br 105
(k 7 15 0x32c65a978f1866ba3a64861ab4cb35d7b7b05e9ac7b5098a30c7d56996771ae398fa5ea2c3990e6ba7c22443c8b3eab495315059aaa448d07399133e90e43daf6703a9327d89a4e24f35848cb43acc30d1f49e6a04f35564993262628f1347e9a8e84651da6a7313232afc7d279d93b47e9688d2432d3b93ace8fa0ea590959e46d1)
(br 137 (k 8 14 0x51d23296b5a763b91635cdd33d5235ccf4f8ad90ea6a0ec9314b0a7264b644e48d27e763d9168fb7d6617b7b59c6316a229dc2947d5e9ba8b37c425759ea3262acc46a7d961926f97b7b29665e3c939be770fe5ea2ca5a766591683acd8735069295163e94e16ac93145ab7425a6adf5989da96631ba539fc3b9668d49d86192aca9a91a6a3eaf45e966b526aa3a4664b74c565c844e596b58c6a7b7116b659b232cd99ca0e64af4a59bea3a4ecf57e6a53d1957c99d1e9a4f55d17b3937cb698a8cd36762cca5aaa9da8e3b49) (br 101 (br 145 (k 5 7 0x62468c64b393593a2ea50a329e4f938b6870aa468fec30ff09) (br 165 (k 4 7 0x6bc5d632cc3191a3fb0d0908d5296661a131f) (br 139 (k 6 10 0x2cc9aa4ec33144157d9a98a62e4f33187832faaadec18b8b47e676b18624e5520a71234a9316675b) (br 135 (k 4 7 0xbd34666a52665991ac32f699b5d5b) (br 151 (k 2 2 0x26b27) (k 5 15 0x2666fa94c34249aa0a0c59ad6d8b5fd6d345214651f495499da2327)))))) (k 7 12 0x47468b1e8babd270b5a4f2345b56425270d191abc4cd5e87ad95b49ef64756342531a59274bc61eb71743c87e2d6724a6898a56d1f4f5bb239dacc47cee3188ba0eaf98c59adc7f45845a2f1f62ca75ed4f3d8bd3443fa2cb349c59c7c37d579a8febda4f179d9332cd5b47e9622eb09a31f33c8bd3e46c3))))))
(br 190
(br 162 (k 7 13 0x11164a0a3aa545360a88a7a4c8db45c6ca1254c754a5a934c505498a650a468a6b195289ac65554a8b15a9f46d8fb548c328d1334c649be69acc5790e52afc1e5b68bb5d2a1a6b335ccb5a8ae932db45c599a69562a3426b139da5e99a4eaea0e4cc5fcbd076d8db8b94f7d9a2dd) (br 154 (k 6 13 0x5eee482a44a52a4d95e444d4f9c9526c9a4366262f5052a5793664f8929a2274735d5753e32348f2549574ad4f9cac436db37111267a8f1d) (br 139 (k 5 9 0x49d234ad515354f186c1ac695cbc56d2b9395262a9b332b262a0b39) (k 7 15 0x51d055350729b33186698a5b2cd730cd34f64e35d6799a0e127a3a7299abebd267595351d89923535057dc842f3276598a44cc49531d30da62b31d4e54d6fcac6e8ac8d35ed1c5eb0ab8cbe26534ac9a4752e2a522691a0ebd6b891af4a584a0a4263adb11d534bd91a567da1ed1))))
(br 197
(br 162 (k 7 13 0x8b30d3b34c53626698bf9d9f7210ad2dca7618ad364cf2dd1629c458faad6993330df72b18665c5c45d9648546485a624ed32bca595895d5d61445f6a92566c82155e43986ad64887425a66589aab4bf465bab30b58e8c5aea9a1f5199ea0a186b334d5a414996eb442bf134b9132bf175791f465464ed3151d1f2332b6f86ee44ada57651a28cb2e1e12b61a26ad315a6db) (k 8 15 0x11741441712909a73527a9a96e69d65770ad6d96668db42b2abd1e5699a5a978d32bca3c3ca3abaadab29ea9b339a8a6cad1f4bd3582c4c48d4b3ed17619534f2b6afa9ea5aae9786322e6636e0e14fb890eafcd505879f63ee2ed712d5eabe51eca8b97145d13978bcb2cb334c99c4d2b9a89ae247db6452de51982c9cb293351d3da6ab215eabb6e5e8bc2456a0a468974cd272b57a17b2b16a46a0b2120a6ea5ad119995a43b945c82a5ba94c8f24bc5bccd3d4d6b26e4dd0d3a5a66a8a9b2d2beaa9356ea5b8911a4c94b995485351b2b4d49194b4ae4e44d5955d5f9aad47da4660e4f2d24e6fa2edda48b3a9f233ed2741d3d1b6b3cbd174ce131d))
(br 204
(br 162 (k 8 15 0x4143a96a628291e46cc149b1d09a5a98b5d5b427d96519a60af28d3d4852aa132d8621caf35ccb6d8af12658852c3598a52bd8a8d16daa91a235554aa32254d12cd6a264a514b1d5b511629f464a1223edb42517276839a6b327e6a1b6af30d09c28c942519ae833e6ab114b59474c94469229228db659b0d0921caf4a8a5415a254ab427d6647d6356d9647d076d858cd451474c926464a3b21899613256b4e5f6dd) (br 130 (k 4 7 0x49d3947c89cd52f26a9ca8f2b2569ea5f1d) (k 8 15 0x155127655ba9e95a2bcd74251a4f56d2b54b5927aafa1234d5f49eb236cd197a2ebd2728b91736e5e95d9414f89a466dac5ba53d51ae8dd9e8acb0caf56859b0caf1b6d7468699f489e054f56453e66d72bd275e88d2b4bd52cd444a92849520f284ace5bd651a11b590a82dd1a2cd64ace245a09f2b57a891e4a911b091c85b97b595c48a1350a6928d424a215537712891e46eb73493a846aa54a22f3315d45e663c9bb2711fa5a272f16a52cad331d)))
(br 211
(br 162 (br 110 (k 5 9 0x30649ac699b2c90a2ec32b6bf8b387a3e83b6c8e9331f54f37cb59a91d90c4c36e3a82a2efb) (k 8 15 0x1173148bc15110d1214955a98a644a11d4851e4954149b1d23a5a98b5d15262a236d1111329ca330526cf428c95b0cd34a8fb45d2b0a3529aecb34d3e192952fcc534db617e82b6c52b2cd3548579be649a6952730515cb124cc559a341f6d73651a8c88cac49947511628c51869e9942955484a351952917254d12cd6a7d2561e4c95e509b8b0aae9273162e4751145e9236c8b28c458d9326768393eb334e6a1e4b546505688af424d31f552ad)) (k 8 15 0xaae2459d244ad2f5554b4f646bd57c90a729592b97d64a7a1e959139ea6618abdb1edb485674ae5f4d59484a9e2569ed65659398aa8c5c5b8a52dd324f5a126436cd151cb4793748bd5499a5696ee55222e646574b53493cbc8bcf6b24cc5c69659c9d2f4f517848d32bedf1b6959f6838df8fcb42de5b2735e49e46afcf6931d034e3a89d2e5645d5d4b67a44e7244e5f051a63599651a462c49ed64191556d1a46999e6e9966d9f62632ca336d221196594e5fc4d4a32c7b22cd31971311799aaedb6b8b312389b6d5e2d4dd565b92a42256adc9bb89167a4cb59157e3b35))
(br 218
(br 162 (k 7 14 0xa5b25914144cad45531458cb3659866997f2f71f41db630c7b32c6598adb2a4b35262645cdb7d854a1c691967da94af30e568d1071ad4b6194627cb32a44e66b49898a94649a9a254ce4475ec89a7db6344a97d86d9a2c369ab49a9f618a54a95112c7224a8992b4953c84a9451a47559446aa2c56a7d1354cd636591f41db6474af8b3ccd4f30cdf8290f355748ec8626415f6dd) (k 8 15 0x195095526b28d11a56a5e4f4ad5b521aca941bb8752d55a3abe257474f549ac867b4d27465955464649e2ebd2668f94f2674795a5a4cd0f4ad139794f4262f4d17a2a95a468d145d214c8aac856736c2d69691b232b534b3d1c8baaf3dac93d4ad2d54967575178482bf8d5756b2b051294995a8f33d0c5348b73ed332da4c745992337d5758d86698df43c93a1f2334d9637d236d865a34969595b51a395c41c9145e94436ccb469a430ccb46a32a54766615a5f9968d31493af48ca9496b22acc7657350c32ce566991d35db64b5397d85ecac6194e6fcd62705))
(br 225
(br 162
(br 110 (k 6 11 0x17b45e76c324ca310565ccc99a5e839338fb6c99accbd90521d3b9aaba5993b90c4c9da8e82a2efb) (br 86 (k 6 14 0x69a54596e2bda72db27c4f9a6b361458a3a88d7493aa262c5c8ea23490af6d94623e51b6d1719f076188b41c9f59828db645b0d0969cd488a3a3c96a8ca0ad115e698faa9) (k 7 15 0x5ba94a921432d4ac54444152a5a98a254794149b1d23a5a98b5d18a88db4474aca728cc149b3d13e549b62bcc3598b32a55d4746a4849a9e88795ec328cd31a6b33ec43afc30e267d9a6d74a86bb6d2b28cfb30c54b2c2bc7f3ed2a4f996a1528b335ccb5a84fb6ccb34cb362a343651a8c85115e8d4658a0c3a6a7a650a48d27b195288b254d12cd6a7d)))
(br 142
(br 132 (k 3 7 0x14f51d3d59d4957517) (br 84 (k 5 8 0x1a49922ea4932dd0b746ee55f132790bdae95b2d) (br 164 (k 6 15 0x6e51b2b372afcd491cf428f2744d6755d0745d4b57e7a34e5644d5f9aad49ea2e9aabe83b7451afe7da4f2d) (k 5 9 0x65af49ab74388fe5b91ab54b50516a829ba96a645d66611b33a6a8e9ea6b59))))
(br 132 (k 4 6 0x93a5e8bd94b8a928bd6499a2f4d) (br 107 (k 5 9 0x96af55f4bd1727aa3a9251e428bd6497a5b6515b32cdb918d332e6621edb5eccb89cd47d9a705) (br 137 (k 6 11 0xdd29642a4d1d5f16d4ad67a3a7b5928e9ea674d2b645a564cd5d37db653d3365cd49c8cb9ac146da3f2f) (br 147 (k 5 9 0xb347c26ad937d672b246cb0af91a3ea32468bbec4150ed3) (br 97 (br 167 (k 3 6 0x48d1f34d3352cfb) (k 6 15 0x243354142de9a4866a910b395b2eada0e8faf27dd6469aa3a921e99a967de7c99a0e7de5482a0e35f2b56d075e51fac9f7811f7771f60b38948507599a36d)) (k 0 0 0x0))))))))
(br 162
(br 110 (k 6 14 0x11f12f55d079dad645eb6a5b0c5992661b06b190599b2c9da8e99a5e839338fb6cc2a8eb8a0a8e8838d64fa34511a4ac9529cac51d3266a2d6b0cd6ba4d4c94764313131ab9beb0a72fb) (br 86 (k 7 14 0x69a5434d2a9cb6c52a129f2e2b361458a3a88d7430cfb93aa262c5c6492757e3a88d24324c537c9f41d664594623e8eccd632f64fc4db637c6b23edb1be99c1ccf61845b0d0969cd4848d214a228e91d3c96a8c91982b4436cc53450757a12698faa9) (br 62 (k 6 11 0x27b191e42a53d32852475596356d446aa21f4d4f632a51b68b87337cd3599968d166458b36d88d555962345169b148b92a68966b5) (k 7 15 0x1ae95232a89a7212cd172a4528ea850cb52b15110c94152a5a98a644a11e4851d4548f2954149b1d0a94649a5a98b5d2425993254a2262db4444b52e30526cf48e8a1579866b88795ec328cd31864399269accfb0df8995e43afc7d8c33ec9f899a6d74a839b6c6b20c9328c6da26d712ac30d24f9173ed522a4524649a38b2c15ec34a9f66593ea1528b335ccb5a858a1e4b96edb32cd310eb32bd8a8d))))
(br 142
(k 8 13 0x2dc8d374ad414b5a8e9a96e2b5b6bd0db5e946569356e9a4254bd959a290a2e9913390ace6d862d2d2f9592fa692159e8e5c67a48cc8abf3d9ad6434932dc933265ba30697d2d335365a296af932dcaaa8d0548bac6a3a4e9ab74a6a6b2dc4aa42be91a365630e8d57e6a48e7a22614b4bb8ab32b226919232f4a5266973d226afcd56a2bea5c9d1741d356e91334c89b6d074acfb1465794fa59a72315fa597f2796d242be97ab34b536e22dd5fb38a59f683abe93cb53da48a6cb6ba36e2f09)
(br 132 (k 5 10 0x93a9699cb55f24f6516752e8f59266aeaf6a3a7b4d29a565712cf4d6dcbd17) (br 137 (k 7 12 0x5252153d554f4ca94ab6d1d5f1494e52b5b68e9ed649e8a4ccd3d4668f4d2e2a6a572f1625a94a51d3db88a4b5c89566be5646fab4a8a969a4accb2a59e11a9e947331336d98651abc459865ab4c6191691a5b275ecd42549f32e6aa58a72fcad32ccf959b705) (br 107 (k 6 14 0x43d4b45c5ea4268a2e52d47231174153593a1e24e4baf49f91b2c56d574cd6791a96a3a0a48d4b58cbd978c3575058ba0edb26a5ea0ad32b2b2a9a82a2efb) (br 147 (k 6 11 0x15d45d5952460d47a7a3f331a21b25ecd5174156656517415972b0b2a6b7f6599e32d7e152cb5e4aed54c5a7c8c5768e566464f62efb10ed3) (br 97 (br 167 (k 3 6 0x12b14ed35553352cfb) (br 182 (k 4 6 0x15adb059c4a4283accd1) (k 6 15 0x69a43354142de9a4866a910b395b2eada0ebcaaa5363e7dd64829a6a8ea4297598fa0e7de7c41e66698cb47e467de54829791b66cacca732cddac9f78111751e5651e66919f777))) (k 0 0 0x0)))))))))))))))))
(br 155
(br 57
(br 109
(k 7 14 0x226a92bc618992bca989accfb35cd11ae3ea62226b335cd19a9134c545246a22628998733266af28d522671330e321b2b330da69513144d667d8a9245aebd05dc5cfb2de3a22d868984993f21514a35795f46666dd04f9265fb7cd3898a98e9aec52264f68a8e93324c8eaed8a27264b7c61345174957ea5)
(br 125
(br 147 (k 5 9 0x6f24ca516658b7cc92c7654953b0fea797d596c323) (br 98 (k 4 7 0x9dabc91514d744c44e931d) (br 168 (k 4 6 0x1252faa3c151153464a8ebd) (k 6 15 0x9dc852b45c61b444f9766199e6b9668d24652acaa9a76828a5888bd51ca5b0a724ed0514b114e78214b114e7662c2ddd28c3294d133f2e5acc951d11296bea9))))
(br 137
(br 105 (k 5 9 0x49cf64ecb6959169f33c14e8e9d96a64a46a717ab7) (k 7 15 0xb0c754d51c4f96695b7c2a49f9585b59abc91c9c2cd5e93d2c4faa63ba5616b9ab7d572bd272d72354d4b599ac13f352ddbea5cec6f95e1d8b69da0c49e3e57a5e2ddbe24299a96af49c90b7d268b15eab8d725ebda3e5facc9f24f4b3d9531dcb327cd61a23269ab5d2c6c993574be76a3))
(br 105 (k 5 10 0x5a92b1d29647e76919630930cd11238491d4390761a9c47d238eb142427b2ee46d7) (br 149 (k 6 12 0x4ec91294446664d4af21cb73591126a88b65251624c94adf3257727031acd838ea7652c1c29ebb8e8bb58e772318a6ea4c6f8df4ce0e12a578deb393a46c3) (br 145 (k 7 11 0x93acc49d667b13f2bcc33172759a2c9329a92cec599ae1877b12a68b5d8b2fc6b95e93accf6106358c64f9675749676a30af648c95397e5298647527424c345d3b6e98a12250af45f4a19aaa293a54c56b99ebb) (br 97 (k 5 10 0x2ccd10ee1acdf59c9c93ccd2f12759c7c37e77172765dad75323f4b) (br 81 (k 3 7 0x999ae97a2e8394abb) (br 73 (k 2 2 0x41d17) (k 6 15 0x35a93274454d51d0745c5ad8358cb1d5d2593a5e4d60e2ce2e0b0c85458ec9d3f53549445072bf1799aec24ea6ced2f45d775326a8b98a93a3e45c88c9e674b))))))))))
(br 36
(br 50 (br 132 (k 4 7 0x35d2a5acd4dd0952d5a6afc5cd1) (k 6 15 0x1766da1c68911a4912bca32910a7344914c4ba968553ed311a4a1414912c55a152ad1f650a5489468fa2dc992c4a76e96ac304d234469552d15d46a5b312452a4bd116e8fa628b13256ad7)) (br 137 (br 109 (k 3 4 0x162df2a4d3) (br 125 (k 2 3 0x8eb44bd) (br 53 (k 4 8 0x6f946a59a7355243e98b211a6bd) (br 61 (k 3 6 0xaba8c64ccd2737cd3) (k 6 15 0xfe1fc7e27ade34d4d8fa9e244d7978b3345216f8d355d2737fb62cc488fa61b7cd34cf9630c5335ca728cd3dd92f34d574cd2737f1647d4fa5a2ca59be37da73b))))) (k 7 12 0x12724e49e6683a2ea5b0c6fa4a9396e4451799a5e4ee0ebb1769da4e2a44aa4cd16b85bc253b49d665d5212d58723166688a1224b335d7a468499f55a62b4c448918e8df61847d2a6ea8cbb48daedb1275e5222f4db345ae3461249d86fb)))
(br 29
(k 8 15 0x1bf274651741c5787b518b628c93a66b31477b45935a5c4c6fcec93a766b867a1c952943d8d69db5d4689c8c485be57a2e1a26baa4634651799a46c324e53c54a428b966d749cc391a0ea5aec8eaa691a76318ee18aaf30d660b55b98b1d16f05445a22dd255355154d055e8c58bbec1aca384a262f4c524dae61b4c2fd133ed5e9993348cc35d8b7314a56f9a6db24e254a9345ae2c693cd5210ad52932d189a6629cb7266af1a290a2ea37d9174bd3524e6bc8c99aa693a472b5d8af2ed231172b127679aea924e99b446fa6717618d727c89a2eaf1196b90e6195ea314a57986df6d83461261a22ad35c569626894e2c5ae95315a665)
(br 22
(br 50
(k 7 14 0xc352c939bf1334c7d94a2be4622d86899a72b26695a26375f66998b212562b6a21872352d2b9a98a315a7170635794e3d85db5ca72b4c541a2635c7da95461f4a512ad7618c569aa46e9ae9988b1ec6b95aa37d8a73157669a7c445f61f6af49d8669b446ba7661a264ed131a47d30dbe32e9ac4d170c3afbed5e1ae9d9877b2b42a4c96ba0f35519a6db)
(br 109
(k 6 13 0xb7294c31bea5a7e8b15d67cc337d574ce268b9f6af266918c383aec8f89e978de2cc473ecb757a8cd3)
(br 125
(k 6 11 0xfadd31462c5c9396e62acc25511214b5295055b98a264a593b442ecd73256ea8864c753b93a4abd)
(br 93 (k 5 10 0x2d6b1a4a6fc5c57e2e5ba33334bd2734ca8a6a9095b8b91635d3b49d6723) (br 105 (k 4 7 0xb335ca924c58a9c61ab4c5) (br 137 (k 7 15 0x1351672159d532f437ca32bd66b38df0e523319ec3f92f18ab1dad93578a4aba90afeafab8b3485be48e4e4754d99857d8d274cf9630d2728f7614e52986df35c9aaa6aba47274cef68b23aa6a6b4b12f579bf3b) (br 97 (k 4 9 0x8eaa6888f62cc8335e772745d0716723) (br 157 (k 2 2 0x58d27) (br 165 (k 0 0 0x0) (br 169 (k 3 5 0x45ab6988b6b3) (k 6 15 0x10693a2c8ba0e11d47d2f43a2caf49cd791845cccaf37f36bdacc49cd791d6c59a0e5b093c8d0759923ad97a6b)))))))))))
(br 15
(br 50 (k 7 12 0x1231ac6312791aec7da5691d4c55d3f5be46998b77da8c909624d46896eaf1a3574cd4713093c4d4b48c359427dcad2a2bcdf4ce2e1f48929ca535d5226b4b1f6af4cd2768b0c2ecdf316762aa7d9aec31aea3a28b74d4c59887ddbc57b7d3389b6c6ba7a4286b9769a345119689a3e8d7468c31f49f5698ad3) (k 8 15 0x49d1741c2dd868c91d54d1193a0e8bccc93a2e9324aab95e99a8c2cd7b8b9be9993393aec998b34cd5ea79ae28d7b66676939276193f4cd275dc8c6b966688d135d7a628c349d5ad30df2bc7f28c9334c9ad2cf616668b7cd39d95737cd32ae91c9c82ccc999a693eec519665b94e6b8cf7b23e57a9f4b1be69ced1628cc31dcd311a8e93582992b31a6bd35c4c6195e28cbb2bdae34d579daa699a5e294c3838c335e462deabb7d3334e26db0d11dcfe37c1f4d74589eaf2ed6e54cb344d8a4853f10968a931d1a3234ee4efb))
(br 8
(br 50 (k 7 14 0x6b44c6f99e16264a0d5e538c63594d1af11459512dd2751beca5a46578a1374a73ee564d62e2b4a71f4a535d5229511223351230568b0c6b89527ca98288352d5312a45952c3163239a85f95e8d214a737592bb099d14a34c54a2ecdf618fb2fd5e2a539325196b8af4ce26db29a9ea5a2691a3e98a262c34255ad3) (br 125 (k 5 11 0xb5295056897a599b6b71235798648d445d95ec51a257d3ba4a7f27) (k 7 15 0x2ae92c9d1741c4464e83a2f33062a781ecdfafc5e669789a9673b83aec213174a8238ee53aec831ed522ed3b49caf459a22ae97a1ca32ecaf35d3b0c957a7e88c9d661673d16264a732161c8c37c7f3da7614edf3590616668b7cd72dcaf29d165252123a828b6d151c4c619ae6894e628c356b4c9993337cd38f8a347d5397887294c383861c751735d3b9189cabd3334e26db)))
(br 50
(br 109 (k 6 11 0x1631535d9bf3b28c8b97e6e9f7311311ad232971f569f628dbac30ad57df65fabc51a3e999634ecc5918a957cc57db5c4e52fb784f90c572dc6bab8ad2fcc56f9472c4c9999a713) (k 8 15 0x14d2b68487bbda4e49c52b5d7635c77484d64252745c8d4b24e4f95297a0e54d6337e2e24268d5d2591cec4ce8a315054ce4f2b08b93eaf4fd27419762626bc454d51e6635d3b4252791909a98a91a2988d248d4468a0b2751bec68a4215eb1a4f3526b210fb4b47d2b54a34932d151c4c8fa26a5a461f449d16a1374a724efb958fb5449da47358b850916ad20c8929c7d2948b9174ab5d52266939746b9355d1d4519f47dab44d622dd68b0c68909344d72122aa8b3d4b44d4a8fa24a98b5d1a12b4a95268b0c7d5698ad3))
(br 162
(k 7 15 0x49d0745c83a2f3317b8ba4e41cb74652799aec6895a62b4ca59a68f8d346666978b728cb334cc383b6c324a98ea760b36f9a6a5a4f7b213a71be93a97912f6c7a974f9a98d296a7c753ba48dd32256a9f0566c23862b5e2c5b4eda22cc8b30cb72bd3334db713082b44b336d6e526a24758a475054fe4efb)
(br 176 (br 109 (k 5 12 0x2467db5c90b3e6faae999a71302fe6690aae8d5fcaacf59928d521a5711452d376931d) (br 125 (k 5 8 0xd715e6798651b445263a84986b323aa9a9aa3af517) (k 7 15 0xd147d1751c15e93accc33d92753cc345867932a945cb35d8d1adc8c93a135352c6ba4e84b4c93aae6fa666986cd8d7b242df49cd34ced65ec7f4cd5737cd32d93337cd31be699ecd649d7b4ccd315e699af962f65fc7c5928ed72a755dd83db7caf23b33cd91d535534169713))) (br 204 (k 7 14 0x4ec4cdbf271395797dd4c4c88a0a4c97a344dd2f4518fe99ab45e864b5c0b0c26b81888bb52e5e92911d495d0cb5ca3a5e30cd782a6a2b6233129298a6a978fb36cc36f93b30e0f1d1715257a8e9924bd239ac241a7074e5175ea5e918d749eca44d1736c8996e9dc1c89a972f8e87f484b59a8a4a6b1d35d4f49e227d11799a5e938a928d1d344c3918bdcbcdf898a34cd2344db624ed145cdb2f5f6a5) (br 190 (br 147 (k 4 8 0x19267c85534d4a99928e91334e6adf49511) (k 7 15 0x494db2bf331be62b4cadaf6ab8d66d9163f9575ed764666669c8c6da472f1b6619a699c1c37cd39a864a54a5908a32bd3334d7a15e8b5bcdf4cd9b5ed3b34da22bc8b4ccd36dc4c37c4a97aaf36d6e345173f8c94c539a898afb)) (br 125 (k 5 12 0x6f94636d5e5dadc2131d4151168a7e8b91a7f2635111d6895a3bb148ead691a4b27) (k 7 15 0x13149c93a0f4b1a657d7b30cd38ba32495119390983ccc458579868b49d6669927bd88b1af7b2d893acd2135829ee641aa48b2732145cb35dc8c5eaa65248ed7535484f62a27b2d89cabca4aa7571669ab7cd349d3348493a67cb2ba909354872235d12a7a73bb23e9a93582a4697ded164145e69b35a5c4c48d078e9ae988a89165bb7d3334e26db)))))))))))))
(br 57
(br 176
(br 162 (k 7 14 0xb359cd145c2cd5e488dd3463a5292647459c9d9629cd1375872b15945e4e9ca4a474c395b4c9788ba94c32bd1995882d2e3edb1598ba8e5751722e8cabedd9a869264aa9baa94263a57c9aabf17a6ccc4e60a56505978afa0add6755d9a99146505a689ad64aaaa5498ec4c2b3274cd2b8e919a68acc9c93a7f5f545394660afb) (k 7 15 0x1668fccc57d665f96e6f8fa499972b48cd30b54163e8ba0e47eb2bbadaa791f939f6c317a9685eb2e569183e8d6cb3ec9529d86a525e26a909a259b2d462a55fa5897b2cd91524f9064a97ecf3764e1669ecd5bf13093a971347cfb51d175e88baf69a344cb528d32d4dd2951b09))
(br 183
(br 169 (br 147 (k 4 5 0x22669b2c17f25b9aaf3b) (br 137 (k 5 10 0x9f19e3fd2c4d5211dcd12cd969d96ba5a8c2649f598bf264972cc9f6d90557d1f4c5f6df) (br 145 (k 4 9 0x197464d15cd673eca553cbf) (br 131 (k 4 9 0x6d946a553c48a2e68ccd092cc6db0cd3) (br 139 (k 4 6 0x266a511f9d9f75157cd3) (k 6 15 0x37c4b5be51b6c14a849874b58e76295096fa22fb34c9d96604e5b67f5c55f52ced117da1269cfd4715557d868481bcdf6597e53a949ca9aa3c25f733186659b72f)))))) (k 7 15 0x1355462ecb23edb26a29a3da7cb729a92acca332cc38fccc9da9ea3a7ed32e6475a620ab328c6330e670711f24b33659a72716718c7727d464589aaa5965351d23283cd566475a2a48b6a7a2fe5eb597957571a6ccc5993edf2ae97abcd36dc4c4ed31ab9059ca4a2da6893f8caa33ba6a8e535338e9474fe2230cb358e2efb))
(br 190
(br 169 (k 7 15 0x1895455f34c1baa79bf3334d8622e68b2c97b6d4b0722ea78a3976df1fd4f619232b0974ccdf57d4f9da8e8b9179898684bec3ee12a797f231be69843a9f2f13c7f33cdf6589f4bccb5992328ccb196a55fc9c2565e4f85729c7f24ca6abe9dcd49ac14cf6f855d7a90966cb4ed462fccf57e960bab2d7a5b97e59cbe4f13) (k 7 13 0x32c92a6b1711d4d52583cec297076dcbc5766a57e2f330df4cd4a5798627264cd55134e2f2b266699172fd5d4d67637c22ebb4d5475994f61d5c8bc965727119b3af632cdf34e56272d328d3e41cbf46437f0699a4ea3cad665344d1f48d2949db76421094f65e9ca9b3355c4758adf34db6475a31312b49539ac92b3759234521a68c95362e55c752d4a54f5395360a082cad6744eb3575ad098ea22fb))
(br 197
(br 162 (br 110 (k 6 9 0xa9a0a59a2e68b7c57e2e4acfb93a27572b2b293f36e3a8b8899b7595e5199ac1c99a769594661a265989930db72f) (br 70 (k 7 14 0x11330cd322683913658cb5f88a3ecbf278fb31c845d96e699867d8c65fcac99b06b1aa69da56619f6af8d769c5c5f8bf7d9466b996db1a619ebf24e69a267db5d2a0fb4443132906bf1f49552aa45d8d6588e2269132bcc337cd734d2a1ac9a9856a2fd192bd8ab3) (br 62 (k 6 11 0x5345d4d511474511915549ec65a22aaa945cdb3459653942a514d4f632444f2950ea5894a889a24a966b5) (br 38 (k 5 8 0x82ab288a54389192a57e4a942a51595b54a88b14b5) (k 7 15 0x9aa0e88a549a96eb53145255942464a0a5d4a9354fd1717f2b2ccd15a8a12554a2949912a54a842ead451628c5294db3441a192c8a0a951444aad41456ac516c7462db46286ca1264a32955b454a94484a950b228cb14bb4d12a0d95660a88a54ba2a4db3442d52917484b33456b3d))))) (br 137 (k 5 9 0xd12cd7b65a76a310767a3f4b25eabc9c6da929596668a0adf) (k 7 15 0x36ccb1b64ac1c468fefb45c2a4d12f45397efb9d89dc7db617b3b97a5636d2b83a2ea548c2da6ecbe666f9a625acdcccdb1534b34cdf8f95f34e2e20cb3919f6c328e27a95294dd838d357e2e9194d48df70912f37d968f85fb2d1fa5892a6acb47e765986494abf25cb724e56919a727)))
(br 204
(br 162 (k 7 15 0x142a52c4c52651120e888fa0c65b9756a9298b5d2ba4d11f5ad259d90799935978af959f68b8579af05142a5316da37c6ba630724e7dc448bc9509aea344bd0749539ac9076752f4e60a4bd92266fb88cf49f868a64d952509325be1b6519664159661cecd296aa5b2282cac9ac4e0e13264a4e95414a5979335253d49cfb88c74415176f88bccd2b44cdb979171866bc14991b661a271d83882cd672dd) (br 137 (k 4 6 0x15519282b7c57ccf83a734b25f27) (k 7 15 0x8d254dd2f41ac4d5994213246accdb345ba445353e99e1668d1be83b7457e0f3d4a8dd32c46acd6a49493c8d3945d7a7db0c27b0745e76a78fb45e6222f3b5b45092ac34697a256cb2fe4ea50bd3756d576ca49eb2b890748e6b09)))
(br 211
(br 162 (br 110 (k 6 11 0x4d4a5c4d4f4fc4d60f332272f133899872b0c3838df97a731f13bab92b6fa66898bb30ccb44d4bbf93f97c9c36e3aa9a0abfa72fb12f9392b32e6b17) (br 142 (br 132 (k 2 2 0x4ccfb) (k 7 15 0x5d1a65ac14a5256b3b0a9e9e495a7a294b2391674f4f24912a3a8a52c8525c451684f288d243151a3a90a829a4aa911a4ee48face9e8791a693a90c2acac6976b2565b93796e8894a25549d49a29911328cc35a9b63151a214752360a52b64a88c544692a91130b52a2554ac9)) (br 62 (k 6 12 0x2c52a8d2e2c51d4992bb112948898b9d0d1284a7528a5314cf9aae288db444e6a92a769fa6697a56445f68bd34aca233d) (br 38 (k 6 10 0x9e99e8bd643163e99a5e4656d7da2f4d14d1655dbc8d254527ac89529aaeb46329cc14b6aba9ea9b11) (k 7 15 0x50966b895290aab0549465a4a50a942cca135e0e3ecd7b5aae57e5e92a5441d2f4ad1f9aae288b142854a464d98281a672bccd58a88db4264b1325114a8cb2ccd715e84a551a4d4b717e4aa356a26a8d2658b5d08fcd626928c9b56c3a971f55e769f94f9788fa4b7353cd1998a5a671330e566956d2db05445f64954f8bd344ad174a94a565ad464a94e4d18292f6491741549b8a233d))))) (k 7 15 0xcb2f46d9965f94efb41d1719651899c7d668b8a97d9a73120e36ca32ce6269a1d2322e599964ccd337e3e34e0e7db0c57c932dcd330daf32c99b7e564ad9724ca332d235f892caca334d232fe9e32d4b62499c452534d3b8fc9c97a6a47e4e34d278b91f53e4657d237dc242f93e4ed05167352ddbea5865d8d464be4f13))
(br 218
(br 169 (k 7 15 0x7da2f112f595415350cb36d1ace91753e7a4cd2f45e9a5ea95232be9799e0feaf92f3337c54abf4b34e3e1fcd38b91f5cc95d3e4647d4f2edf6c311f999a6918cb30e56166bd2c5113e88292661cac8ba6a88b2d222f48d48d4b270bd60ccf45eb22f4ddb892332cfb45e9a9ac2457d3e2ccaf99f35415be1fccfa589aaf6cb23f4b518df4be4f13) (br 110 (k 5 8 0x4bc97a7283cccdb0c383a2e93cac4e66a97c4caf9928ba72fb) (br 62 (k 6 10 0x2a48d1c4d129ca1162889322c74a28aaa46b142126cb5cc546aaa1b28d444a526542950a54263a58a22b5) (k 7 15 0x11715f89a568f91347f2a67a2f351599ab5ab897954aab051f7110c533e6a36e5e2a60a88db4255929aa220cf46cd49962d7436ca9528c94652a44d334acfb444d76289ac4d334952f4fc2ce272b2bafb26692c5d1b4d2b21665e828fb88cf4564991b946aaa50d2489b247dc252a1649911ad9242c94256a26a18a3495265492a58a1424adc47de040d12a54a354b1d))))
(br 162
(br 110 (k 7 13 0x89a6626b27959138f8c954d057d95f8bb7c4ed53414c349e569f93557e2e47627572664f56745d219da564d52b898572fdb72f22e35e0a297132bca4a32c39a92b4eca3146db30d138ec1c47d1757e6a4d559b29320cb35829a339) (br 70 (br 98 (k 6 15 0x292266bb5915f53e26a3a7e99a5e959398fa4f351494e66b6d1ae659a6598991b659ce519899477dd344ac44958d2aa911a48acc853236db31d) (k 7 14 0xa9152cb2da38a3a9e93926acc659b2a135c6195e98a1289a3a64913699a915c44e32a489284b7c5d8d6c920ed3598df36cd92667d9bf131beaf09a8ec257e20f3334c9aa931324efb6ba548b8d734c2683a3e9d5665f899132b365ad47d9929ca12a889a679be1946b6589f38830aa47736cfa1e4c933cdf4a87d8876595e8b0bb6c992950fb649be89a7d42a5)) (br 62 (k 6 11 0x14d175351320a85a28b231d4446455529a4ca7b19688aadb454cd42db14716594e50a944c94a2274d4f632444f29514a88a2e445a24a966b5) (br 38 (k 6 11 0x11d464508952e9194e4eab68511d5399ea3b051a42c9526f996414a6c65a24652a22ccb508a18ea94285194756d52a22c520ab2a22b5) (br 158 (k 5 9 0x35e0a5d12b2c484c74acc15112ea5484895164a9484baa515d2a4c31d60a8e94a2d) (k 7 15 0xd75548293258992b59358393588a54939116996e9aad4c514956509192829752a09934cc94252aaa9756a14295212dcb22d08baceb03555291115f33cba3494b592b2992d688d242eaaaa9629550d505614c506864b2282a1295144688994aad414491214d95ab145b1d18b6d02d6286d952a50142654234d5f5460a5455f649138ca54529f76d1132a54213552a3b1f44f228cb14bb4d))))))
(br 36 (k 7 14 0x8bc45054d44ec7d65a66a78bf37cb71f4931be3eb2e56919a7271662ccaca547d1be88b74a59a693af46996eb58f92734c6ea9f1114e933262e374d129e67a9cb39188d5b47d2d46fb760e7db0c97896a5e9ab2d3b518bf33d1f57e963254d2be96cd5056f95737d2f93c4c9eab29a9622544d4f45132469a857a23228942bd3e8d31c4b75a869accb533d1a325bb09) (br 50 (k 6 14 0x12511965d342a5965f94efb41d1723e839462a5f73134c8fa0e41d4e65a2e549b61f4dd688db7db0c26a509754a968a5268fa4291a5a9bb0926632e56918d1619a7270a96590637d167d9b713) (br 22 (br 137 (k 5 9 0x9aa9a2ce5e82b7c54883d2ea29aaf65bac6a32ae6fa5f27) (k 7 15 0x4452537ccb2a2fb45d071356592a5f98a49437d3e5f94efb41d179d85f92a8d1753d2f6b2a527695a2e5182fd4b3b7da474f34c47d176592a45ca9539a2599f6c323e8b8b52960e7d8b5659192d5a2564c96ec242fa5615249caca348ccb2957e37cd34ecb9abf1125b258f8c328d2334e9f27)) (k 6 14 0xa79332ed4b34cdf8f94f918df34e0e7db0c6592a5f98a41cfb61cc41f7655ea7a2569aaca6b0917e8c8c334d795b6562ed2b34d23a7c9c4f8c9415596fa9632d3b52d4628e4f13))))))))))))
(br 110
(k 7 13 0x618e549292493648995ea918615e9125ca36d8bb36d3e525194a8db32ca31f51354ac45796e4f95236ca9589a418adb4bd17aca6493a2628cdb578fb23edb45c4c95a48b458636cfb44daf0510e4ca2e4d517ab84cb0dbe254a936e5ec9)
(br 86
(br 104 (k 4 5 0x29452944694440a3d18c95305) (br 84 (k 5 10 0x11125ec91a63e7d942c30fb61c4c34a227d26a3ed9309) (k 7 15 0x6598a69c5d3f52430d96649b2698a3276a5b0cd38bcd42271f4c47d9aaba26261e3f3523f7b23f5fa4857a34a3238c618657a27355263225cbb628c369b6c18a8fc4d96315b619698cd4d33ee12089c7ca1315962f33337db7350475448d31519658df6dd254a36d5e9f06195f2b1866993e6dc4d2735927bc8145923c9334ae32c31866d9b2872452744d098f8a52c565445059891736df695)))
(br 62 (br 90 (k 3 6 0x88c5d210b2a52c4d1) (br 70 (k 4 7 0x16288aa4d9152cb314a1) (k 6 15 0x5ba32548d128454a9284dc44592e509a4519a962aca222a4b88d228cd4b156511c69172b24ca3284b6c84b4420cb12650f2ed9632cbb6293344cb1445aea9a69119ea9485))) (br 70 (br 98 (k 5 7 0x484fb44ccb34c34a32249329f1312ed224d5595f54d529aedb) (k 7 15 0x61a943ed1328d164f95269a847109f1b6899f60a576a952a0c0de8b2dca318509154af6190e30d4a1767da266dea4649f79926a44e9a4fcdb64de46d9875915f8b9a65366b091f69fb65ae950af6da262f9358490e488a9424fb44c54a8d4abf0b1619ae062488c28b2321c89a5d8c29f0c2db16230aa54acb)) (k 7 14 0x1226ba0eb0a22950d914549427424c96264a227522661922b531411368942226d14ac645f9334e5196baa54a8887dc851736c5917ea915f5459244ca154932848fb8ca54ba4646923269a64254bb594e4a98285d1a491424af4288c952189a2a5444485192a54aae8a5445ae5d62d34565112e86ca32952a60a4285d4456b3d)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2.main
