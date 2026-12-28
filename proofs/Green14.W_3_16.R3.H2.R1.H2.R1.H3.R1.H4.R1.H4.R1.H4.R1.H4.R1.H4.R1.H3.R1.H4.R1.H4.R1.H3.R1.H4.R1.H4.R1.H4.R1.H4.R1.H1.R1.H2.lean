import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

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
    ClosedState 116 238 (0x20090000000000000000000000000000, 0x155c760000000000000000000000000000) := by
  exact (br 144
(br 102
(br 93
(br 94
(k 6 13 0x4650a3e912c11feb71824ba8c5153526aa2a371f4ce3255545a4889206624664a3ea1acb2324664a29a92cf51f5b9469b)
(br 129 (k 6 12 0x2233d2464d512a6d4414aa6a24594656e888a54c94d4f51d60b1499a7a113514cd465553d31582dd0d94ce5e3f95ea7) (br 64 (br 110 (k 5 10 0xb7294b528c8b93d33d3324873495a4518a360a24449a4c9) (br 101 (k 5 11 0x2253118a55cff1367a92a1a434ca44a94a30411dd8a44a1a9d) (br 95 (k 6 15 0x13536751b4a586a4a236a5628fa44a644c91a6705797c712ac6d62a141648524d564893252b0486912a3) (k 7 12 0x56549968a26c9930d1224699325194329f43e936aa96e2ee91adc4ba46850651454a48b04b2b49555a4b59c89ea564fd372d13d0945d14d2eb54c88548c4ba64a56cb146293a52a4a1d4a5236c54c89d6094689)))) (br 69 (br 101 (k 5 9 0x10d13a5894a449333d1635113a398c622353d187341911b1c7c25cb78d93b33) (k 7 15 0xc52248d8ca4ea1a9b1565aafca724b2f18a86846a6a5a922ab5146e9224dc6cff4349d38c440ea3e922596289d449fe2ad7e13d8c98aa553b04435196291b275127f891bfd4e2bc6f2751f4dadc3985f53d234ace24357e48c974189d2fd1218a448e27321a6295d3699)) (k 6 15 0x1964996a5893651a8a7319451a746797e6cc6c4c94a4885ba249129519629255f9ba6592546d112dccb3b8d92648a224b12649e265250c9364911f622772c8cb2fcc525e889dcc70d)))))
(br 100
(br 110 (k 6 11 0x23693adca9294af12a45a2ea707f4bd3a2755e2753753ccc11661a4e9d5b94e52c7c54b3c6099f0b) (br 95 (k 7 14 0x2a47323e67a3c8ca929284c5354aa2692a8ca96c8a52a63e67c6c14e952267a47d0b8ca4aff27aaa8d9a48b2a5482256622870b364b242e3345155595454ca4a88857a65430938fe999fac76b27f07495118588396e9946c8394b119e88b29d9f0d) (br 74 (k 7 15 0xc32dc225075ba7e5494b1f42c4cb3c519be5156e4789f8a34ecf56d1466196f0d888a34cd3f9288f3fc29a7f4bccf4e87d54491479fea2d2c9ba8a28d1e7f964499864f50b5fd46819bd1f608619cc39d14ff27f0d23d32a7) (k 7 12 0x14e5b853a2cbd2064a650a52654e29c81494996c81953141d52a72f6161453aaa49d29454a9c8367c343fd3727a9aa750d40d4e619f42055e818c65b97a5286099486c94752953553a2412b48d179ea2ca9538a7276a222641926a749cc38f99e8f))))
(br 142
(k 8 15 0x89444a929e9ab2d3934462459525b13889551582246bca54c137622a68a95141e956954ca72a70e21869a6089d248c1b29415552d2d5994c899376f221a9ba66d20b5409a33d9c89ec6c9ec345b9969d057cf6364e996c115ebf448c121a304a72d523a4af2995a44e8ca39902609965fb1686a26a2c514e112a90994da555e5582c9329513a9ba25825a8445569914981a1a57924894e58a5253954446d371ed5e47a24a96e844d5255c6c7f29d7ecf18a688a94e5564c49dbe9119b93d344dd4c637331a13425d4457d559071334332d11868a94e68b0b)
(br 149
(br 83 (k 7 15 0xff1cd835cc930f6559869196348c9345cfc8308b62c7f2f556a08b74e8495169f8fe54c1cb77fa6f3308cd14573fc8f459254461a4348f2793210e734cc67a0cb23755230c9b24d2aaf041d4ca291e3adcc859b2c1a7b2345a6648d4323e830bc3d1d57a26c7350d330b3234a88b20c9b54b7c5e5692651962965679b255d379ea6703) (br 110 (k 6 12 0x2445ba36892a488a7f3d2223890acf0ab30cb7224a98d8fe41e7e93c7c5242cd653988ccc2a5570b) (br 95 (k 6 11 0x186a9a46a8a7a7f0ffb2aa23667a48a4c54d4b4fce6b192661c7c9fa4a48dbe93c2c9fa36cf0c54b4ff1ff0b2c8ff46ceb33) (br 104 (k 6 14 0xa6a8a91c1d434bc2bd3a5496a8fc444cd5f1b23caea62588af8da4c85a3e9b18a4d96255b7c5458a3167a4b66658d3324e3eb718a9ea3ec3) (br 74 (k 6 15 0x679264e89385abca52f4c311b37e3eb708d5a549464d95788b4c93a5a8af295362bc458e6a51ecb526dbe3049d2d59e2bd862dd113651914a9941d56c5) (br 71 (k 2 3 0xd947ccf) (br 68 (k 5 8 0x2949d1ecaf15e8f93252a4ccf30c3150b579be2c59e549869b) (k 7 15 0x40d1b217250b16c91154c347d23f1911142d07559be679365b9195268a2d52d5052f8d8b74e84590e2dd4a4d9225911a4894a5b925295559c9256916ab4a5a9915e55b648da23494092d164d94661a4444ea76a2d352f48e06c5))))))))
(br 156
(br 84 (k 5 10 0x16aaa85f94e40ad485d54fa197552d4cb3d514556665567add) (br 64 (k 6 13 0x4d93a529372ac91d155d2456a164a52d4ca21745aaad2c51135aaab3510b366aa659352768d6289f922c523d6b252169e90647a4a3e99731) (br 104 (k 6 11 0x155a6a8a9b9179eb1448d179ea6ab12442ad13589fe9ba364dd8a132832453b3317e6598624d6e122ab2fc935a87f965622c53b1f1569e865cf5fe32d3b0b) (br 69 (k 7 15 0xcf28cb72742c5fe5593a4193d4d4609565ba3f458c89fbfd4520e4a4954598a9c22f3d5393a29db267a3c1f5254696a4c922bf1629eb2c389224950747d1144c58c64293644da64e62d51922741122658d8713643890a3ba64b120d56132ab26ccb2dca72453ac512746e3e46c9d9994d4467add) (k 3 5 0x6597f1b28d27)))))
(br 72
(br 184 (k 6 13 0xbf26cb52259e53c946eac44dc653fc9d99892b49128cb150d182629625a8d24490d4ca3254c2c2245ab150dac8c5c4ad2224d254840b153351) (br 191 (k 5 11 0x1251193749b2feaacf0995a54955489a8b1420f6314d7324e7e939be8dc7c6296a4feab0b) (br 198 (k 6 11 0x1196157d5b41bb0b33d119fa76a0d14a1a0e88a370d2233533a609ba86a6a27f1f4cd0ba687f91e86a244921a994664b55) (br 205 (k 6 10 0x11196b158518ac2d3467a174526688cd50d1353fd8a4fd796785b9624bb14bf376664bd178f8df41d6b675255361755) (br 212 (k 6 12 0x6296ac2d34c2cb535434678ea4e9624cef2274813fd8a25e7f8d68b3448145e3e5ad0737c4ed352585860da549a895355) (br 219 (k 6 10 0x2928cd34a4a332d23e679192a4dd85d1488953354346093a3450d4cb723747fd35352650db493322ebed448bc7e9227f0b47d0349d338c95355) (k 7 15 0x14add5f5795b4d14643fe9ac5614c2cb48da3e254a93759e464dd85d1462a0e8da230d4d44dcff628fa869514b4ddce84dd0d44de48fa66a0d2493a6696d65199293329234ad24cd448b8df97c7d821ff1f12eb9c2c4bab333a6d54224a96e89aa24b6af2996290b3153546d338c90b868ff4349d1a286a65b912ecf98642c993144940d64a6ab24cda485a67192a6abc5)))))))
(br 65
(br 184
(k 6 10 0x1f4894351925485b2c4c9126ca32c5152dd0b2348c56c8a726d322a4924f4ddce885aac8f274ffa6979565199290341d8355)
(br 191
(k 5 9 0x1511be3191681b3cd926293c2d1f11e3f86d48ede539b228d278590767a3f63)
(br 198
(br 177 (k 5 15 0x28a4a9bb3d8399688c8d434ed1f222c4a0ea1ccca786cc8e0f0328659d5f3fe664d63f1b28727) (k 5 8 0x287234bc53e468fa5edf2a6535ff3324aa1a5f2724697a6b03))
(br 205
(k 6 13 0x20e609338dabc8f25c9b28c5bd8a316668fadc3fa3ec324e2231f2c4c58d946cb089629ba83b3c6ca7a9991f97aca48e9a2accf2be1644d07535259a90b32cc5495ff55)
(br 212
(k 7 13 0xdd0b2449526ca944467a86a54aba86869fe5ba365252d889b2c511f8da864669a88cd492b626099d1134d306d229a60da452304922c889ccd1f54692434c542d1f126b2162ab2a667a064a9a28f18224a74ff43632315b247d5355)
(br 219
(k 7 14 0x40c7f13c4658a6c94e85abc3ba075f16e559466594eff14e6ca3c3fe3693c7c83b3c85a3e5dc8520e99494c1bc860de4d224b79dc93553499304819250d29a609a6d241d853469224657e86aba4f3d42ca9ccd1f8c883936bd2050323c95315b23055355)
(br 226
(k 7 12 0x15f67d4f33d1f24e631468da4e7724e8fa464450746f468b14f5190757a3e9991f8dd9c86a7a50d4dc29855bd0d50d8a4f531b28a99ae3c62956539b267c0cb2a168f8ff4bd35bcb722244926e99b490b41d0d40eb248d274bd1f4ce321fe85c1cdf4948f254c56c95355)
(br 170
(br 96 (k 4 5 0x1331bb0347c91c4c4f64707) (br 146 (k 4 5 0x3fe179726643aaf0726719) (br 166 (k 4 8 0x989866caac6523c3592e619b29d23e999b2ff) (br 206 (k 4 6 0x5451f25eaccb4dd15741e3254ad33d) (br 66 (k 4 8 0x47d0b2470750eb24cd1f8c9b3b1) (br 76 (k 3 4 0x2dcb130ca1a5ec5) (br 108 (k 2 3 0x10737cc5) (k 5 15 0x41ccf37414aa78396e6f91e659a31925fb9664491642a9a483a8759))))))))
(br 58 (k 5 10 0x29488a1b6523248e634523c9525aa1a1a88a36c528a61b44448d2dd22335) (br 30 (k 5 8 0xdd1a32d43498a5a8694f652ca86b148dd148da2335) (br 2 (k 6 15 0x34486a6268d9468854dd2ca4cb3a450d4551a28c9ba85136689ba86a548ca1a96ed44b5415a6cac515e45a0651a368fd146591f8da2335) (k 7 10 0x10d374d1112da9b2a51a26ea1a95112249326cb6ac510d449326c9536514681a368fd146ca2254cd433cd9528dd4352a5350d4b496a1bb56293d2b32d0a296d36ca2068db147f42cd947e8a4652d375112a66a59))))))))))))
(k 7 12 0x145314dd25e5b9be33cdd21667a5e8fa671918ad9d89c4b4a32315b28521a9b93a435530a0afe1b0b3fdbe50d6e42c8ccf44fe170d8386ca6268a3f454365e992628ca8a5a45fa8b1954c9bd067a22d8a5a5bac1))))))))
(br 108
(br 134
(br 98 (k 7 14 0x19295accb7c8d4d05dcfd23695b94688dc8838a243da349d0b35da969fa665a2cc44a65931113f25d4d4c90b2509526d3f5393259849cfd232cc59a9c19566995d8514fc972cd3e29c4a9332364b7c3267e9694d9789d91c6c5c8b8a343d695194f95164d6722c578a28d8cbb92061ea3632e9656132a713e4eabcbd2cd9307) (br 78 (k 6 13 0x26c35ca34a952368a346d3eb92ac51ac427ecf888baa693251a5eb31322bd2746e56419aec310352d3f2bc8b8388327d468daf45e95e194955154ec9) (br 94 (k 6 11 0x14d24612ac90ea42aee5ea30c927d46a596f6954b2a55e27ca74b92f81c1c29cb31d65629b552146f4193e296a764842a9d76df1766b965648b34c507536164ad3f28e77252471b) (br 66 (k 6 11 0x2cafcbb1948323c2aca7535459587946d76aaae4b10ca5d90653a6435c5927d7e27eb1a563d46c79465721ae2c907554658695) (br 74 (br 100 (k 6 13 0x45afc4fc3f9274d1273148c2a8f29e8fe49a16895fa8c9f1be28d3222d5247a9c4fd1b518da4d952c314ec6a969f91181a4eb3) (k 7 15 0x34b1113bd2d35253c8888bb2b468df4bd4d494a323eaa5554d17632b91ae9929c4cac48592622d0315f2b20d6327d9eb31533fd2f4c9434a6222c64a2a4b119e539269995ac628dae33ca72c53ebf106555aec3)) (k 6 13 0x30cbf2e4c91726197e4c837d4e358ee41b12591f4896495461864d25135f91e588e227c4fc44715c9d44ad7e4d906116a726d92588a92c4bf46d7665))))))
(br 98
(br 154 (k 6 12 0x14d1391e6da5ea7a2ed39325194b69a52a462da4ea469ead52d38c6c4e53a5a9926165a42c448c94d4f6aa4dd45b8891c6d11465765351964a72df) (br 146 (br 141 (k 4 9 0x1070bd326833f3058d12ba0cf52d1af4d) (k 7 15 0x12d4f5435151f4bc579664ac8960c2d1944c97ab2a2c1c5ea225665a9e8df2648512b96a7ac117a9ec1c8ca233fa9a04609669f95583a2e4e4c99d907ac883b5d55bba2620ebd22e8ccb54d4f68b6f1175aa82aaaba215074445da689b27f2b4665a5eae424ca56094d4b53d888c18ca26ab09f9672d4f622a08af8ba7737)) (br 150 (k 8 15 0x95c2d4b44d17156b313fb5a962ccbfab93d35c834acf65b45c9072b4f5132985dcdc9eccc9ecfcce4fd2316691cf56d38c444ae164ee3224695d554f88d341b50b46513608ee3d97b430412aa9e9c49eb0a8988a9a27d13a1a6416691a7f5535e232f06b9cc49a2e0b55e4c91f4faec4f97e6bd2d82525192f54ba694391c6c5997a2468ca044d96a6d1dc9ba7a8caccbd5d845abcbd2cd0622cbd2ce564dd2b4ccb7a7f0b26f1b4653edf) (br 166 (k 6 13 0x1e4469929520c88a9c2d2225d6d44f9665eae4d28a21496a712228d9118f96d5c60f9116b608956fa0f19106b694ea486fbfd1b2f8a0db549b3855a3711059889932948d1664488db4a7a8a773d) (br 170 (k 6 11 0x169193fd0b0e26e7225cc451aa0e342e307304a54fd1b6d1835d0e242af4445519b9564459157e8a44483a2d67a993f48d077f85eb7cc194a833d) (k 8 15 0x5e5492323d16691a23393244e5712e51a23541bc93b5c51150579c8883a468d8c8c148cc96448dc66938d111164bad271a8ceb49c8b9a0b22648b59fe88b049cc1cb1a573f2f2a53251b6d0976f8e24289f4ad1983af40f6a52cd3f48c6467e59a4671888991fe94aa73f48e365153746cbbd4d292af41237236092954c9f92eff50464a8294ddd236f8304b2192592faa23048b17f52bcdb4545aeb19939116d95a727108b5465622c5f9c992a72a337838df9dcf44acba42a7215ea5a4e5d974469349d6088b09546b04bd6f84a8c953a6f0750c9baa694ce494b7e7b5d))))))
(br 146 (br 94 (k 7 14 0x1415654d4d45288341d030b44c85a0e8b9358da7c45cdf28d272bd1e41d3f40a6e45d7f27b19a2a36c929a2ae93a671944d2e989339f84ba366195e5893f194f5824cc7b30e0ed728a55a6e8f889214d78ba36bb2a65ca8a9fa6e83a372b) (br 74 (k 6 12 0x958bab930419582589565cb5c2fcda3e94d4d5112045d0ee4d8b27d2229acf5ae42d3d153a6a7b1146e56b511e8d91b222b2cf5355356ac9156534a53eabb55) (br 66 (k 5 7 0xfabb4d97e8b05f9b56a2c4bf3e9129f0b53689a81) (k 8 15 0x26c5d0f44451ba6a7a9a8b935d392e8811e9c41662e94ebb11e8db25121e4611545917426d193057695a0572a51766496a182bb20cd79693512d40966a51e85293240912c909ea1697acc8929d328daecb92e9942ed2b5989f47847a7c9924d7e4d8824d49a2c840a7cab25c9b5c86526c8f2cc106df35d3e305195da2e59ae54a449b42ccd71dd4a2ecaf2c48f35cc113e8b8ba2c99940ae435cca2e972b59682ccbb528a520536b913489369d483986649125885fa04c92c4931ae49a95824c822d4e51b04539ae4d93e5f89f518d74b9be93ad51e2228fa7c3c8671e53e4b4c12c88aa518c4f94a619626d0c15ab1a2d555466ba3049f2a911555196367e4ae5a815c85ac45414ed179b85fc5e367d)))) (k 8 14 0x67a6f1b36db4b6d754d272a6abb552baa6cc41af1b37cc94acf4464b95189f324bb6f88f9765ccc5198d8832469fb5c3fca5a769a248d74aca7324ba5bc7fd2ce30708bc0c9783a3c5993e64976a30fa8c91229d2a5fb7c0cb55296322952b19cc92ecfa0df6493ea74a8955551210258a547d13e896bb067abd12b14e59a7cbb6f91b2e5469789ed9555514228faa56091345c2edfe8b9af1b12b88a2623f0b46d114fa2e4ac5d4450244552b90c12ee4da97113ecf56b2d))))
(br 111
(br 98
(br 93
(br 79 (br 67 (k 2 3 0x7329489) (k 7 15 0x91286498b926482c127a20573368a33f08526ea63192b50ee65dc132142993e661184f49a2486a324355d0fc9eb321699a864998259a941cd3324d82304816267e0fc81598932cd4a171129f93324d825296625182599333054a330c146666a1a7e12d7318d126b)) (k 8 14 0x42a4cb724424eca85a944293f4891a4fcc14996a4b53f17e93b05322651228a8cc345d10e379b4894d83ccb47d2355d2170d52a04469824354a5b9260db0d295365a9dc20c17e36c1a4e17e4693579111271f42d4a16ec12954e05fa9cfc8929452a0d368b17224d29297122d52d105024f535514b9b984f1e4449723cd443ccf5298693d0cc4f1264c94e48c35fe3fc4cae50d8cacc419715154a5991a235192154ebd))
(br 156
(k 7 15 0x615074657948cc29114a4b55060e91db481a325a85960a375d13783937b4a4642d65c29a2575452d6f242e931d0592e4d14668aa9d348f8c1aeadb554fc1829f95e248af119b93f48e36a691b8e84596b45858c10e2b52c6533d08d8c994a8b6d464da14fb6aab2954cfa2ab294ce9a8ecd4216aca268da359e8389ac1eda9fa7b25)
(br 142
(br 92 (k 6 12 0x2512f2d2bc5b95e3994e4d9968510a3d17a4915e4a936a6966389e42556657881444b74f94ec112a48d3559936b5) (br 148 (k 6 12 0xbd22464e161a2af26cb52cf669314e4d96a5997424d33579666f0d15796a5388941d022e899abc9b37e3c449435bd334ed2f4b8a722c7727d8230566b7055514b5a690ac9) (br 162 (k 5 8 0x645997047134460a466787248ccf24d245448b46d337919e42a9ac9) (k 7 15 0x3052d2bcc9c1c344b4a9295579322bc9741d364dd9e6584aabd3e15e21d2439164792658226d7e5e8c92974926d6b1b15e5e881254a69e44a17a599e47aae83ca64c9524aa29351488a0a24a0da453a650b0d))))
(br 100
(k 7 14 0x2e45d2348da6e5c8fa9f13e9b9dc8122c83af433c6d31b232951a1b4ba2476dce88f9b48fa525da692942d1bae8a529d7b450b946e0e9194a2e5295169a1036d57519368a547ca75ecd457a1627ca7264e642cf2254da295223f8a520499116790f27f16e409724a94a6db28a6a229115e5b9025c9b6530d11b458f229479578a52fcb713e3c94a9babcda515291956b3d)
(br 149
(br 89 (k 5 10 0x4596a48a7a9495c2caca9496212c9f18c37a5a9ca68da3c96a48b3c4f54d88a8294ccd1f) (br 69 (k 5 9 0x1074f49fa829193f85a7b0d2928cd1439a0641c6c4f6a681a4729) (k 7 15 0x27d2314d9dc0c4294e43a0c41b3c246837fa4e9dadc4f91a48a46539190b6bda4b0b0bd3329c4346d0620cb1244a72469535abcbf04b20d4e4889994e819ecb14f97e7320e6794a4fc8954ca539885a5f4519f535e51b4a53da1857b3ca54194d1fcb729d07296069b)))
(br 170
(br 72 (k 4 9 0x49265194a4bd5747d53494a3335) (br 65 (k 5 7 0x5ea5c7f0bd40a2ccf8d6ae8ff174954ba1496a9a9e9258993d81a32c1) (br 51 (k 5 9 0x32c7f22c9495e529721354d2353ec1182aea7a5e9545b972850993a972b5) (br 44 (k 4 7 0x2e4894652916a578fe458b7429829f) (br 37 (k 5 8 0x892e4449724f53ec1154196972148122d3e610e24d972b5) (k 7 15 0x264b911a5ea143115e3f9162250a9f1163f84dca489264b929a4b9129f429242165a2e97aa6a7a552322c579464992e51a3e8ba5a5199e9294454d4f5414fb0438932a489b5cad45c90a1884baba854f846a7c4f97285248b93053d2a8af1fc8b3092915cb95a88427d0a2155e3f8852a88127d822cc9b264b95a8bc27e5a9e916224992e50a13e5ca5c8b3096a3d))))))
(br 79 (br 198 (k 6 14 0x8ca4ca1e5c7f286a711a86b3c9de0d791039da227fdbc86a9a96c2c2e4bd3590e58896ae5895a5594643596249232ac9555e52d335455f19d2741cfe459454892d4f58371) (br 205 (k 6 13 0x2368c9fe88a172d216bd57494d34949433592a43d14bb90b0d07f949728ccd44665a2e69aa288b86a6b71) (br 212 (k 6 11 0x4a5412269da367fa169fcb441e1650ea32512d646528ccd4b3ad2b6ab28caa62251992a6a9e94349e1b71) (br 219 (k 6 14 0xa0a9288a7751223794d5191359ba7e9da4e8cd94868b368b2e4351283ca4a1a7e93a1b0b04dc952d6450d5cb0a9e90dc490d266f2b4896c953d435123fc914363371) (k 8 15 0x4ed110bda0a92536229dd445461a5eabb794d4234759697aaea9a939796166a204912161b2913f96abaa69494668a215b91be1a4666a162972bc55214c1029295e5895a489265193ad944fe1a50d3f96c2c9ea1a4b6b2266f2b48ff204578fe458aa48c35122bc85cfd514b432954a89fcb5305723fc811fc8b2450d8cdc442d5196b2a4b6ea53d6756519436ca29ecb9a32db693b4697a50eba4369a4664a17b292e5199a88ccb54d4d53d15e3f91648c36e3c5))))) (k 4 9 0x5454156589225192a297c353513345))))))))
(br 134
(br 148 (k 5 10 0x4b97654af45e9722355355192248e25557a75095b3d1d2eccb5c922688bf29ccb2ed7a85) (br 103 (br 74 (k 5 13 0xda8326d5e4b8f24ad1d42ae4a732c3793645acc25f1d4ad6665aa432d52c9) (br 66 (k 4 12 0xeab9049a6c711dc8920d765399657a94d1) (k 6 15 0x246389d4bb937451325c8e2a6d552512b325b5308b93a9121886dbc8c922513b2a7a2276542d3d248894f4aa0e2bb2bcb332ca692eb93c8af32cb316689c4465a6552a5))) (br 93 (k 5 14 0x4fd4d0146819fa5b452ac7f5f916a51973d14542d4ac919644966bd1452cc895497b51) (br 168 (k 4 9 0x474914ad7e578bf5cc2c2470b5faf4d1) (k 6 15 0x324a52acb72cc64af4cb2564ad4a088a55255193f52afc4a94aa727c9f94a4dabd924ad1d12a4695e30b25721163594655afd7a2bc55946bd689751e52d1924fcfd970b)))))
(br 82 (k 7 14 0x7d5754d4f49c97685a7a236ac965392ba46ae42e91a894f59e12479254b9608bb0923c912812557e26c7d2e4609125c94648a547717657a2d93250b95f99e6884f966b90ff5da7aaab2cc12fe4b2d2068f8ab197252e54d5152d8590b27b1b2cd76bd) (br 142 (k 7 13 0x204c921452d454d67a98972a71551d57255a52a2c2cbb0838e65d966cf12955966c117694afd724a4fa1827d9e92913e5792e559c149b3c26d7249a5255c2da2b517e2e4ab858932a22aacd9e0f2c12fd4e42d7a95) (br 74 (k 5 9 0x32458864c2ca72c67abd1720c11e67aa72e5925f90b11f6493e95a9c448d2959723aac57b25) (br 146 (k 6 13 0x67acc204756794659a3eb92ec9b166bf0fa27d72c9052d929590aa72fccb8585a946c94ae7a8f83aafcb932d6247d1b2cd76bd) (k 7 15 0x29cb9172bf2e295b3c88aaa4451b95b444650b20eaa338eab88d1958b35d8648ab65097574d1948d1bc9928c8aa54d567a2fcd15a89ec64b93468abd0cf2fd4d5c8fa1634d23e7d68a7a344bb5e8bb4665b35)))))))
(br 129
(br 98
(br 96
(k 8 13 0x50d495b450e2297e14292bfd4d3797a874f26691a772b464b79119ba36a9ad22c54b948af33d4f49e469dcf48ca5697a9e2be93ca51b9ed3425a67a26921c932293654cd3d55a722569da739969c44732d3ccc5251220ae683dbd725953950c4ad435ce93514f6365553d2869ca9a83a4c44a5629a0e9eadc9594344a0e9ee3e531d23aaca2e9192f4ec97ae49dc5883aaf33a98aed452d9ba3620eaf4bc6f27ede4cc99d76f24449ba3749293795a5391e67add)
(br 93
(k 7 15 0x25cdd48c4ba472925a95a6ea483aa9569536ca9494d4a5239e8408c6b9324a6ca5654cca692e1709495922538cc64a52999750b1114923ab4d465e9baaea692f5bd5f27e36a1a729993946e7a99232a490627b370f28309f4944849e9aaf1bd6f29a9fbb893abd7f1374ad27a8cbe4626693abd572aa86906a4cbc9f4b87948d331754ab7)
(br 87
(br 91
(br 153 (k 3 6 0x25691c752d4f537) (k 7 15 0x30c8b2944a69a9194a2ae0ee9b1abcb2e7f24eb3b3e2534dafb7e25f2ec6af29321aa6aaa96e0c2db294669abba464bd1b52c3dd0d378394b6f13b4bd27a694dbb89d5292e1167f24d6f83d94b4a46b7939939399b96f254b7cde0f3d))
(br 131
(br 51 (k 5 7 0x4cc8694a389d427a493892a4cd3d5fcbfa90ba4f6ea54e1b51) (br 56 (k 6 10 0x2573d1ba37494cf6564f5298e9654cdae4a53348d9c8e9bf1ec934f9ae4897c6e94e8e893959ae45d3e435228b21a4497275) (br 46 (k 5 8 0x429163acac9ece45ca729ea531d13d3db5c8694ac9) (br 41 (k 4 8 0x2736d2e49524697a6b5128a86a6b294cd3d) (br 36 (br 88 (k 0 0 0x0) (br 66 (k 5 8 0x435371735114e5ce349ba73835bcb694e9bca533) (k 5 15 0xb2288ca2aa724eaea791844d9b4911753c894488cc6ea6e539ac4b912599724f))) (k 6 11 0x1236d374a709144973111ba539729bce4475452870da89164dede4754d233455d497c36ca4d6668513e54526b7a666193d4cc9ea676f2471b4dcf635272888aa5a8da489752870d22d0a3f))))))
(br 66
(k 5 14 0x1354cda71519bc6d6b5351914dd592e6eb2e46d1753d9e4471abc94eb7a67434e4b4a466ea372f)
(br 136
(br 51
(k 5 8 0x4a53d2e22448136a7b511225f1d44cd294f752184824a8ea71)
(br 46
(k 4 7 0x1b4368be3a9c4552d4a89929d)
(br 41 (k 3 4 0x234b524495) (br 36 (br 32 (k 3 6 0x23455224b92049d) (k 6 15 0x224812e43693ea8916408ea5c9ac55292949729ca3a4f9929d11232936911393253a5c9224082494a7a329a21713a2a88919522250891d4d64092233)) (br 74 (k 3 4 0x2448b1d459) (br 32 (k 3 6 0x890e26d0c455274b5) (br 25 (k 3 6 0x274751b4b52448b) (br 18 (k 4 7 0x4a5334f41d13a2c8c24688948d448b) (k 7 15 0x1a32f1d48b06b369025984f244be4f53317f522744d91291a88ea459ec459378dafed396fb586d346869788440972528c9544b94e85c4893a2b0a6d9eca998592267a4f752226a23a8d438916538b522cd63f)))))))))
(k 4 9 0x1295654d5bd3548c91c5c95cbd37)))))
(k 7 15 0x9726cd72ac9f12d9487511a3a9c57264c443b9ae4b8fe13cbe198ea4584f66a58ca4591e49a9bab9388b91663c97271299332533d2ec1c4a559325163ca5a27cd7226cf8da145263a99899c76f21d52b35c9f9ea643f94ec1a669eade9792717d535151b4f84da7d2f8389f4b92f26e46b7))))
(br 110
(br 153 (k 7 14 0x13526f395342e59e4d5922d5a311149c5adea9cbc16a54aac9d574812c59e6b9536497a2e252dd4b51ae5e993355cc1c1d53a4b66e27d2d5c956329374ad1d4a96f1565cabc6f48d1d1572faa89d2c56ac1) (br 103 (br 93 (k 0 0 0x0) (br 90 (k 4 6 0x41c4752bab94d4e47183a233d) (k 6 15 0x1072153d4e44bede38891d054d5251752d4507b55471a0af34328a5ccad3583a722e4a2a6a7b1c63641c9aa8a7b46e7aaf))) (k 6 11 0x255351394e9622745393a950af5393ab50a9a7672b4d55822d4a32c5a2224a928d1b5ecf41356497b2f534225734ad8542a6b1b13a9ac46a21724e957554f45cafaa9a6e5591d1aa7b7519582bb)))
(br 134 (k 7 15 0x30d75234bd2544bd1154962214b728da22c497b0d7a12aa32f49d5344ea9a5eabd92535076bca46b99252aec4e97a5d911534bd618b168cf457aa6a7a5e1a307a191e2e4d18d8a9888a9344b1458b92c4d142895a76a6a22a1a36af4f54a2148f4ad5712983a56af44d3b1734319258cbc4a9af1b4e92e222b92cd76cf) (br 142 (br 94 (k 5 9 0x344a3c78d15b993291ae60ccc1af6f4a5459ea9cbb) (k 8 15 0xcf26d293aa663249b329559aae53d0afb2897c1d1b949755349946ea25567a99946d11075bd72525559485556da78ca95ae6669e82cd27294cc0e34b888ab24e0e21cab1652324d1ecf68ad44e53a304c934489949763453d4c6667d0ea329a29e9122e45cb3d3d08f67b456a8d19e236a913d3a85135b2872bc868a4e524d49b9ea6633cc13254e554d15e42dd1b41dae598c15c8931bcc968ca4aaaf219ec14469268d4419f2f41e52a70cf48d4daaaf268ccc4d56a6888960cf53a95)) (k 6 13 0x2e57919f334c46754d445ae67cf435e66948b11069593ea72ec988b3ca69aab8bb8d8b183b5c6b92b35d4e519768db0cd19e8d1a2af43463660a9a97894ae4d15a8d133d4b2d)))))
(br 96
(br 110
(br 158
(br 146
(k 5 10 0x22e8da8288a4ebb222d728a9d9af4911a1e8ca29cb33a8f240b2539)
(br 90 (k 6 10 0x17146d450f369085d351b4475246d55bcca45912355d6b46d4d2c84ea9cb334d2462962388598e2690e53b39) (br 98 (k 6 14 0x83d554d352a0db55d04ee55c5615754a6238902ea24518887218de418a5b690b7174ab13eaf44962188a2127cda2f95574934917988a5a4dcab5144ac6d4da496446ce479) (br 162 (k 5 9 0x204592a4794a53924ea190baba728fa0e2be36652aea1a0e94a3695) (br 170 (k 6 10 0x44507d4ca5694e4256a7ec54341e52b48bc88264a74b19c9d4275a55752764ad22868ed2d279495295) (br 85 (k 0 0 0x0) (br 186 (k 6 10 0x2c51f192ae952282c95e4395a5393aa7464b4aae9525da7247d4c324a94760e88a724e4a92a9272eccb37) (br 210 (k 3 6 0x29a8db5d8d27d2b) (k 7 15 0x5756f23a8bd5d6b46d4d2ba224814ec4413a411035d49caea4e51648724dd1b5e4b2312f43c8b24f8aa6484a2253a1e9952752e1923ca53952f6ba50e4e46d53d52d294894adeb5c1c9bd5d1b536926f48d91b5d11240a76225ef148da4ec4a52b4953b5)))))))))
(br 133 (k 7 12 0x12755d1747c8f89f2ecd726773a68bb5c4d73264a4465a6514347d0a2e4b12ad8a4a5535d51d4a855a4ebb3264a892a6948d710a459665eaee9a2e4ab4a63a5456722e8b4f2962ad2599a7f071165484fb148fd15255d95d2bac5494a9998a2d356b4964f2b) (br 143 (k 6 14 0x4964f414cd3b0ab2c4bda692a5a9a12dcc9a2a4b1b09713a8b46c7762939ba96a2ecc35992a4ad2f4dc95cfeaa4fd4b44e4b1112f22cbb4feaaba93f9289cac6bad3d3fa2c5c9fa4a99a3707) (br 153 (k 7 13 0x1374496d2ee9f9514388b140d71162b2b2d15da7ace96a6f750d4b1a64a252b5ce232516abac755524a55525448494a9afa4e9f0fee62375f63c7f2f814e9a5e68688ca4b94de9f13088a5e94e552a5a9234bd8a15f4f26e9fac74116f4e5bd94d64b7a9e9fd4d575c439a9e57c8c62e52a99572faa92f2c64b07) (br 98 (br 183 (k 4 8 0x53e6e97a2f112869ba4b1b29f1315e6595707) (k 7 15 0x44d2322291a3a89a3646e529325ea9a6e948818d9555762ebb0ee83a2ea711b5c93744d45ac896c451d44d0746e53ab13e4a9164ba0e2ee2e93a265fcaf4be37a120ea993a9ba8a8d84bc4d0715e65a5f1b49e539733283a3aa2897d24b98da278d12e8da0e89a4e2bd8735ca6d8d1d44d0715e97c6d3b49e5383029e235594a0e89a36b6aea45e8a44c7946e4b79)) (k 7 14 0x12546d071515a52a29693e16ba46d3fb684ac6d1d2da9cb4b13a689f968a6ac695d25792276d4b51d5a9374754f50d1314e11707446deaf13950e2e97a568e94f89d2c89a3b27aa864c6d1d1263fc5ca7a2ca44dcab5f497ca445dbeaa4aeba48e9aba9599282e657451d5258d97546e3a50cc2a14655162ebb))))))
(br 142
(br 94 (k 4 7 0x1494aa9ca4a74bb04eaea959ea245da1731) (br 98 (k 8 14 0x26f39382990b2c6d0b95a9e2cb1b83ae4838b942902d18df290ee2871b516a218da791295ae545858bf237696e4276d22c9445fad6ca50d2f2dca5c6e53492d241d7211351594772a2b7d3c8dafe9391097a2e93b3295ae545a89176e59941eca41d135365299d544f8ee4450729a146931bb282bc9f5da4eb92744b74288aae16224a1a9a839b38db8a93042a04955794e0eb4b2153e41cdf8f29297a2683ade5385272558a5a22b28868916499524a1ce6362bd332ed274e66e4e68a4e50746e533d) (k 7 12 0x19eb942c2570b554cf5cd44555732902528a958594e3a8e22e47194824d73291d4fb4913352cab8590b4cd1b2aea33103f97ea742cfa28a94d2d2725ca2a364ba4e594acf4264a93a96a0ee29616a4f3d20b244f482a91928d92e9385399ec9208ee1dc4ba4e8d90553494a85565285a6695252655cd645550e693b2427cc92de97410b52b3d448b52149530b2b19f0722467a6695d55729d)))
(br 94
(br 150 (k 6 12 0x1574a54346e7a7d26685a7a5891f4cd3d5391e42d3d6b8a6a5e65598a72ccfb191654f632acc948da3265b229e897c5d1325ea69ff19aa90b44eea0fac8d9555429a94ad3d4664a89) (br 162 (k 5 8 0x32b1a859768fc6442ef2a8a7a8cc941464ba9e7a95) (br 166 (k 4 6 0xa744cb142d192524a6162ac9d8ca373d) (k 7 15 0x236839b4464ca9d2ae25cd7694a98399638dd45514b49c64e553a0e6c9c6b4a5c4c9baa545393aa510725d4e598e2b5192bfa564ad6223e99b25714ac975390b4bd414651746d761779b2b264dc5962bc9727cff1199ea9cb127abb6bc94528aa5a92a2564a4f632237650eb75119539972544d74a5a7e839074651399917a89190a714eb157a669fa97072de58976a09569bd5e7b55))))
(br 146
(br 98 (br 158 (k 5 9 0x34aa08a22d51495d2446e923cea5191275962f39) (br 150 (k 5 8 0x13212692bf155aca2442eb32b2565bd5d56575a4ea46a53e46cb342e56b92169993346ecb19) (k 7 15 0x51479a09025ace44914ab922e559172925cc468a9da262edfe8d8bb26495a3683ae485ce6da8d2aa9cae2133592e539b69f485aa2256bfa728d059dc94519172b5ac8750c4a52f25ca728db883c9729ca93b9144aca72a4ad591466ca2d45c949464928d1e8bc9e53915524d24b2c649a2776542cfb5d0895151bac91bd4913256ff46e921b446a7d722776542e334d))) (br 74 (k 5 9 0xe44d5f47d23446de45e6eea5a3f3d2c467a3e1369a29d1f3e91a24ea2b25199e962a5) (k 7 15 0x14e3d1c54d0b55d1666d2b32d13347cdab926e19596408b1162d73b92d1b51e2057e26e26a333d2332d53896a7a9f2040534fafd26489024191e6d3890b47ccf4455d119b28b242d1f36cb54d5ca944f453a94894088fa7aa735c5391e6ba951624d3d599f45c8b95aa9a2e458973192265a3ea1427a49324792c54a27ca55c871599128d)))
(br 98
(br 150 (br 89 (k 6 11 0x266578888a576a5e24858752ac9f20a2627c91128bb3c88d58a5c556aea6a5f5d2ae39a228992e81) (br 69 (k 6 15 0xaf4feaf0b47ccb44c208d69d2a681216c5a26ab13b8ca9b45227292fe6ba66a0aae8ba4695c6ca9a9e9da3620e2e91cbcc2a7a44ab2565452c93311) (k 7 15 0x32d2246caf5754b9591b418a896f650a691914752344c94a53afc2517e528cc226227fa326b1e57605a4e91a4f4ba0442d1944e9a4ad13227552c689e153d888bb4cc95a333f4de862863ba6f85226a1afca4a6f2b22f3d466369f))) (br 166 (k 6 10 0x4ac592e42aea72e4cb85941b2c648ce44c897288a52446736d16b48e1688888a2c9f55893c4e5258d7744c95a56373d) (br 170 (k 6 11 0x1295451f08d8faf252579164b9a8e3488db55d26e5588d408b2a291141e5222283ca459d49532f3115941cca41c8b3a99c889b06b2d4d412ad458cad33d) (br 174 (k 6 10 0x8b4ed5e50d76a5a4f0b29e9b9278c919c8a924ed94a794f8391bb6a93291778da26273454dd1b8b88cacb53516165267627479a091b41e533d) (br 158 (k 7 15 0x16f49c2ef23505178daea506aea19292645188aec2c488a874b2836f222bb49ec6222bbc6a7ca9a8a2951748e36ba93bab8cb83a22d708911214de51aa096a3c8c8a2752b4dc446d3755d115da4f2b236a9a169194922e919656a2924cad43d0c8b5595711ca5222f6527c5207b653c85d1f4411027913e294694554d2346e322cb2948ed339) (k 7 14 0x1329c973496445cde48dc641e47fa65b127294f351a4e4919fe8d5a97926589c8929a084ca528d0a4512d5915045a17224a528d17946932790a451126919feb53139125341268792728d2edb4a096ac88a7ae63ba34b54ae925945d244a58c98d5c75a2d541646da9d))))))
(k 4 7 0x4f47d2561cc5947c974f966b9))))))
(br 94
(k 7 12 0x1069ba4a12f254dd0a2bc9f4fd23294e2c530c20dfe92a6e4c65e20d2357862a4b5142b5c5292e2d53624a891a4c92a51f16b294292938b744cc7fcf44192f1f5291a47c43bfd0d4e96210a8b20d521fe5350c634fb2c4951965992545294f5baa3)
(br 134
(k 6 12 0xac9873f54d4d29b2f474116a52753235d964dd4342a4a58d5330ecacf28c2b265cfd8a2a5ba17ec55c49bd164627ec53749d2a545889455052b8ed448e86560e46316833d)
(br 110
(br 84 (k 5 10 0xb7b5c0ca1add5399a83294a77a2b2cb526a5296aa311da8a6694a3e85) (br 139 (k 3 4 0x4c5494a53d) (br 59 (k 4 8 0xcb26cb7244a3146b510a40a94b1) (k 7 15 0x1254d9574fd1f4c52545a14215166713a5296a6487f57d1f45adc5cd3d5288b4e962cb27aa3040a74b1659464f0a51928b428b5324b15b8b9a94b1659465924a26d0a658895184ea14b12dccb4598c224e23250a9285b91a4d90ac533c9d324912c458b2d166d))))
(br 98 (br 79 (k 6 11 0x14d26aa6ccd431129329a2f98c5169b771cc24b6d42a7a4c887658cb289133f1772bea6a1973466663590e13ccb49a5c1ac876596ea5) (br 139 (k 3 4 0x9ecfc9ec8ca5) (br 59 (k 4 10 0x1564d8be9193a40a14a52dc4e93d528fecb) (br 54 (k 5 8 0x4f41c64652a4a2bd1f1fd16b7232928974953f40a144e93d3fd4acb) (br 49 (k 5 7 0xa0c7d4327a8eda54d11224d33225173f1fe978ff23) (k 7 15 0x429964c89c4304ea51069709d1244e890f24893a4bccb2dd4a2bd2e91a2c9aa4aa691132e7b3f1022dc7152cac25d6a5b85f47d3a578b72754a3b13d5344bc75254c88925c3b4ac91a2d6e2949127596450aea6a894f6d2a6a7e2329d2be464f0cb25e974593d9f93d918b71c4992454a59)))))) (k 6 12 0xb6a9a27e5ab91ae5f9926793333c41b5c6599e9f1964d9ae7720432e7b175294d46c949d08527d722e56b1d))))))))))
(br 134
(br 129
(br 108
(br 93
(k 7 14 0xaba873d29ab133426e5cab67eb78ad6793f1b18a26e5c94ea2883315855aa4cbc2b4c58da8615991a62a729f7f4dd4915b1b49e5e9925e4a58a9e8a7a2d514bd5a2b4c529d9b1117a2f6462b48d27d124b91159a8c17e7e449994fc5f53d2f0be2d9192e13e1f94697ac481224a925e99599275fd5b0fe8325f3756848d4749d293cd6491ac491a8c5566b2f5c89eace791ac9f1324895a4dcbd8ad5)
(br 89
(br 151 (k 6 14 0x4f489867244c92f8aea8a671e53f274ea5094f44d1747186324860d92b24462b24af830752848ba3922255073142f1dd9256dbc2753f9599256b3c2f592a7) (br 106 (k 6 13 0x13d4fd5b52c2868eaacec9ea7eaa8ea56c8c13f293c953370ad9fa9691cd494a9ea5a7a9ba6b11276a5c4c9d93d9fc646297327161445353ca9658a7a51ce62c5532b) (br 111 (k 5 11 0x20c912b64695a32951295e92b2b59f3d07994d2c5ea524da8d13) (br 136 (k 5 13 0x1e57d0f51928d2ab912a89a6491051e6294cfd3748eeaa5a26c930cad2b2a5a26c5) (br 81 (k 2 3 0x91c1cb9) (br 131 (k 6 15 0x536b29552cb109fa569d9bd771269b60d2a4ed3f9e96243ca44fd2b6552a3aa8b3146437837a54b12b59f23) (k 1 1 0xc5)))))))
(br 83 (k 8 15 0x2264399e4fa7e264cf3169aad1325188323c9f33d5a2b95626575275862b57212a66cfd6f27d8b110569233f51d37949354a6322f4b9314cf95a2627ac521ccf2f4ad2e646df17261931555454f45e993592c46197a58d36562c53d9da9212b5921c5ea8c6299e61cf44aac6524fc9fca5434ee3230c5c9fc5f18a64972df33e470718a4589d1be4c94683aa4bd24683b15923153b44d5a314ab2c44a5359fb0d232f) (k 8 15 0xa309552ca34fae4cd0ad51af456b1425c43569355252f2564f92f56cc4972564fcfd7212eb95887f15b2f256b195b3f15a9712a9f628ad1ec0ca50a326d1be439455a5ecc59aab15a0e24aa6e89ab54628c9f11b1b5c96226d8a2470728e91c6d7ad713e3a83e88243b55062269320cb121c59cb195906ab10697a5c5d5834a90e58a7d726b9134bc3f906b15681c49544d2644d23418952768344d56ad6683356744d26ad64b3c2c447a8e520c99f91e67ca6321bc5f33e464653749c9f99f3554c9fade67c8e3635c912853528cbd2acc5a684d5425c98a4a465234ea258b248d1c4ca0e47cac5cd545198ac997843aa4a32e451972d731622c3))))
(br 102
(br 103
(br 83 (k 5 7 0xb12b43a95a64907450c62c952ab924588c324d521ecdf3b9165b) (br 110 (k 4 7 0x1323dc6c8f07126469559771127695a5f07) (br 98 (k 4 9 0x47442932b18998e906ab256a52c438a26ad) (br 74 (k 4 9 0x2747f499061fc835789d55ab41fd5ac90fec3) (br 71 (k 3 7 0x24c651ee2655906ad) (br 68 (k 4 7 0xd507b30c29ad8af41a26ad) (k 6 15 0x256af2c493132bb324388ada4c5b3b8fe318851fcd63d87b578930e27bbf850a4c87265765589332626ad0855792610b115d8af12669204c92655a83)))))))
(br 98
(br 168 (k 5 10 0x25ab2c445d624839569f9a54916e6fa248d9be7909fc44b141cdf3f8bb2c4b699) (br 178 (k 4 8 0x99224a2a6a96d657126b690dd4ca6b112d349) (br 173 (k 5 8 0x5bc9fa6f1113b37a7e57d0c579870711d57c6ca3ac65695edf) (br 183 (k 5 7 0x48d575a44aa6f074fc97a3641d4e6f93b5dc4dc1d6e2dd0746d8747) (br 188 (k 4 5 0x1194455952429d3783ad33d) (br 193 (k 4 9 0x28e97a76a564ca79be5655f235dcdd23307) (br 198 (k 4 7 0x93a7749475454d42654e4ab2289a933d) (k 7 15 0x83a469fa9cb4a7ebb1112b51b5d9452926d20e7f5596b41cad2932f50d4e2d283cbd5f5b9bf4712b4754e48d3f5df24223599584ae8a44a7b592d2cca5b195268fbf1594668abeaeab6aba96a6a8e93fa4ed458532449458c92d516b241d3f5a5459eeac538f69588daec36aac9fa9cb737e8fa11121773daca3397))))))))
(br 93
(br 110 (k 4 8 0x96a4eabab651e36a32ca42c4551) (k 7 15 0x98cdc98db4a38b1d1e9228eda9bcfc4bdaa889467f53caf292112989bd4f4fc7fa3dbc2f8da4bd4952913650b29894944d44244ee3192f5b93251a9c5450a112a54c88522546a107136857a9f5b5fd3729d121c4a726e53a64722c369624922c89fd6c7f53caf15f7f15e8329e32ad))
(br 88 (k 6 15 0x41c4b28563244ad10a56cd5950652168e56dd45b92651a942b56ed528e2eb473aac648b2a2dca3529ab6f0b72acdd29e8e55e5656d945694e46d8657d6c4d4a53568e5686ad642dde6573d) (br 83 (br 168 (k 4 7 0x9da26b72acc32f45be0eb396faba7f3d) (br 173 (k 5 10 0x12354d4b4d53b59c9dd5d374fc41d2d50efe9f9bf47) (br 178 (k 5 9 0x11d41d314fc568a2aaeb6cfe5641cb1cc4dd8e8b1cc57729626445415665b47) (br 183 (k 5 9 0x15517956d8c98c7426d6344d3b568df28d7a0de9b4ed6e2932f23cb741d8747) (br 188 (k 5 9 0x233075a5314fc44d3b45b0eba88cc1d773753ab192f4ae7f47) (k 7 15 0x17ca5374a5ac69faea96a2452519839195c541c2912bb94a6e9415267e9d26e13b574b65e2468394aad2acbaaf5be4bd5e4ae7f3d2ce9f94b2626e94a5ecb48b58c2b65e839be51cfe8fa113b5dcc3bf913979be15a5bb7cb4ab32f9e95f9725e58c9dab8ad4ae7e3752328aa594a6ea749791e6fa2d631565697b3fa3e34979458ea565fc61a272f246b1b7e8f83)))))) (k 5 14 0xa952415295285498e91d8da6e97a57076148c93254a93230a355d5a95cfca5))))))
(br 84
(br 162 (k 6 12 0x1115245789fa5a51d1e5e2dcad28d926f9ba6ba9c979464f48728dae598a1649babb13150d1d4ed594aace2b4bb1e456992c6a3b6529e398a161d1e5e166569865d9bc538f24329256d867acf) (br 180 (k 8 15 0x30cd1325350a35993e6b9561e4a32b4519d56ed51f42dcab6aa1461992952f42b4a16a8ea3e90a4a95e68986649fc226ad648c92b5512bcb32dcdf23d2a6b9ba4bd612f4d737e7aa712f3a9139a90a2248f214d72e54a6e95944d2f27a43a26b32b5aa3246186712c752b566649b4579867f4ab3c6aa224cace137bc8b6599934721d299788215ad59e85995959c7f5cb54c92f4dd3c8ad14c7729d2f53c6e94253992619bc619927f27d46bb) (k 8 15 0x23c5f33d4f4bc5b9864452fbd9474af867f292578dc9e9559790e50d2f58924aca229886ad654194a926d27a898aca62a4a529e9b46f9fd0e2c2a18dad54bd638d16e6b986344c35897a504dd35cbd5d94ea30d53465229ca4ac68e911620f2bb226cf2c50a2c451963653a8bb37c58ab2cf2f4dd9a8abcf54b44ca3aa9292c4b32e4df3743f93536b3d2a344b32f44ada25eac53d07f27d464fd674389b2cd624fe7abb09521c7f55eb2c1957b3a7acf6ad443567a135ac9b5496785c95ad5615359485697a6ecd432d5467a545653d5d9793449558a52d5a8e04588659e94e44c871aaa1ac71a4a46ed2559444c8ab26dbd8bb2c43d94e5eca53d5191319e53a54b127a2ed47ac8b74a8bb58a2757246a5a8e9ba86346537b13f53c6f30cbd27d769e94e58a8ea375)))
(br 150 (br 111 (k 6 11 0x51d2b27c958ce4fa5e8990e8519e2d2cf5c96e2b4932ddaa44c79629b4679565b9fc4f59e5e92f62d144994ea3) (k 8 15 0x88b1467a1d3d1e4b72c49e99f1b0da3c9232f0889e4a8acf6b5844898aa290e67c6cb7ac96129ea297a6ea4e61d1ccf18a9f96667ca65e07e466365b8dda1a5e6d12f1fdaa5b9e4569666ea4562445695146198a6d9eaec88a365b9622465e15a5ba226d27b45245769d0bb27a94cbcb717311619a22ed116b8ab162b32f497adc5896e7f24c27adaa096d5048d294992f4f213cbd2a9272f4c249d0a2b522bb4f5aaa3)) (br 78 (br 162 (k 6 11 0xa4a322328ea6f756fa545255e2f36150549b2a8f2f14962d2c8891b37e3227cb730cd7a4cf45944c973479794916f199eaec4bc9f5d9195267aa3) (br 186 (k 6 12 0x9329c9bb7c60cf2b694e30decbd924bb16c9e977570951b5866f9ba26d6125275374bb649a2a32f614336ded5e0da4ab0cdd2f4d1519bf51) (br 192 (k 6 9 0x6bca4cf1494667aa561424652b8a928c976c527b5511ba59499e96248868a45be5d935254bd3454751) (k 8 15 0xb946494a32a49494654a4292f55d13629294f6aa491ba5290a4a929629e44ecbb2c53d4a494e15466115a4a94a4a4ad4658a911a24d4da2c5225d8916faae26a46b0aaab0cdf374bb2f4d151d444f54a55d13628a531495d88a54a495232c53c895294b095a8cb15221765e9a2a355ea3a518a37f3e5d8b6ab84faecb14a5461136297a67aaedf2ec5e9a2a3a8e648c8a527a52d54c5248b12ec5b17658a52a3cc955254a51b5b5614c53083a92b55294c54891d4444295ab0a237927b89222b0d2483a8688ca493a36b2a3a62a66a38d)))) (k 7 12 0x6eabc974a8f297b142575959cb7cbd5ecf11b2deb2165aca22c5374cf97aec35d762ecdf5e9a2a312f5d8af26aa3a574b4bca59e43caed8a252568852052a3cb14a718a5eac453a8c6aa224c90e27d4615ad54d562bb0ad29c4c9e49544d8a18a51addaa226c55eb7ea291))))))
(br 111
(br 141
(br 108 (br 145 (k 5 12 0x15a57a2c830bf2555e54a4c26f3d4bd5a5492f4f542314a91d47d214d52b5255f972bb172cf) (br 151 (k 4 7 0x33ccf95e21d4c6360d13) (k 7 15 0x56d726497a5f8865da6f312625f0e641ab649a267b17e2b5765855b4f686a9cfcaf99a89a7a54e7ecf1764f8bb4185597f4d4994db1aa6ada0e2e59e9fd1c23246a548752d135c99a649762569fabcbb6297f11))) (br 103 (k 7 14 0x17544c4f4526a72f44c5795a95b488edd52f48d13bdaa44ea262dd442b2a94a9479e8d697856a552f42d144f68ea2a264385caecad44e5f2d1925495631a4da326d0daab5684ba26ad2bc731ecab1b8368b240ab4af2a426cc52047749dec6312e91a26579ac731ec9213749ab4b6cd) (br 93 (k 6 10 0x27b691aa6497ea9544b4aee91a62466b69ecb4b497e314bf52a629185694b69549fc4653a4297a5484f53591a7592247475453d2a57f45091ac747a284397e8948ea291) (k 7 15 0xa51a260d97450ab6596e689b45b94a4d9fc24af615aa6d0549369221fc5f4ad966b2248f22fd131e449b485fa276934a924ca46a20864dcf44da5452526a1d2d2f3062fe8eada144e97e6128ead89ec65494e9b42fe8e52c952deb691a2891ab44d97f471512966aa0a8e9f4ae5a464695249928e8ea565b102319a24912baca8a8894758d2b8ca926d0a54ad6eada459ac5))))
(br 150
(br 149
(k 7 12 0x8c96c529aa5e924629b47f11a4c98a9aa4ad913f6299e4c6a2a1a46c1a1c4fe8651ce642d479192559afca8b0644523679453fd4149d314fe164c4cf4fc53c8e8ecd16698a7f4b0d91fe93a0f2251d672175753a6f3d)
(br 93
(br 81 (k 6 11 0xb915a3ba948c93f1dd369189f22477599232cd4e2cc41a6e929b55ad514a53966bd24685a4ebf112224931c4b32ad5a4c8fa5e91ad9) (br 108 (k 7 13 0x1acb329c53afc49d0e33d232ce5e3597ead2629f9525995a5594e4fae43aa4a7d1725f92659c75545122b4b99199e8d14324e7e2fab62664612f4c972792fd66c505f21c895395221c794693e62966bd) (k 8 15 0xbf14a3e98a5e9e49797e850611e53226d526645faa55a1e4a3a7abf528a54e8892e519664796286290e35d6454d365989b2958a65cbc5298a56afc52cf6d20b656f2759445312169ec65290adaca5e315295f8a59eda7626d11956cf243a969797e52cbf4288cb14a3cbd4b21c5298b3d24e9eafcda09f2f2fc261e453d3dac92f8ca926d12891a1d2f2ccbf1bd5c55e46224a5355379899e2e47d17ea52b42467921daa3a8fa6597e52aa43590e85b49fc56d3d33d512a50e28f2f4f4bd2e8cf3586d4c4c517c3b952a52cd7f45)))
(br 79
(k 7 11 0xc532cd149d2c2da962349d2653d6c8fe791260ab9fa4ecb2bcbd858972bc7b2248f2cdb2a3039c2ca39faeea796360d4393a1c5996e628b92a4b32dc67ae2d527acb368458e6b7a97672633749cfe42d4713)
(br 86
(k 8 15 0xaf24c49adcbf2ac669aa5fa8c5195632cc536cfc3346b21ca38586320ca3978b728e26971aabf99a5c88b5789d5b9255f8b7226bf499595a4a92e4ad8ff296594717e5ce3c7725232e7aa3cfd472313fa389fa8c92e34c49728cd161617e5cc8d0b0ab5ebfdb3310778988113c774189b3188335843a5d9621d1349956cf14628d12b48539fc491b53233ca722572a51b233e5e364cf8984591e38b649d5197eb3)
(br 65 (br 163 (k 5 10 0x2f4b729e8c9363149b9e9e5671ac6791113d4562cbc4f51953996679366296ecd0a759acea3) (br 184 (k 4 7 0x1433fcabc8c62c9c27b6388aa69acdd2f) (k 7 15 0x15756ca9a6a94cdca7aeeabc8c91c2d4349c5e9664e9278589d1fe52678b92cdb3550c63b916b396663c7722cb351489a9f67b1f14aba862ce4e2ce6eb38cf4a65fb72a691a1667a5248cb36c9375855753d232470b50c59c9ec7a919a43946a1a16938ada9cb31b4b728e2697e6c899fea795753e46364c593a5f8d2ce2de26519162ab1328d677f))) (br 58 (br 177 (k 4 6 0x1354451917e6c8ff290bd32d466697f47) (br 184 (k 4 7 0x335192e45cb645e8da4e9726ca3347) (br 191 (k 4 6 0x5443fab72946442d7eb38c566a9747) (k 7 15 0x16133cd9312b92ca9ad449ac645493a3f8976cca442d2f4dea632e4654d8f59cd9a19a360d2351837a6a4dcbd4b28cbf59d1ca8ac28c8d994897d4d230d9a9acf4325e5face8fb727a85aa28ca521975324cb36ad8b60ca31470b2a298d2cc7b6ea9acf43a3ea4335b285a524652928ccda3e6c3657a4c93a5282a57f0b32cbd274d933c9eb168f8d)))) (k 5 9 0x1cd2324c9199e630ec4f2c68b4fc48e5ea597eb3)))))))
(br 162
(br 159 (br 146 (k 4 11 0x244a3aceafaa6a696f97a6288b646cae549) (br 149 (k 5 9 0x18d4d3fc5ae16a6a5f431ff7310b5f92a66a5e5ad379ec8c2ee4747165979379e97eb3) (br 147 (k 4 6 0x544aca5f3d2875b1265197391d1c526470b) (k 7 15 0x176488b9a3aab7364c9ed4c50c2fedf61525b22c375334aaaf2b0862afe93598585fab2bb0bf336ef55a88baadb8b5ccbfaaeb9d8462d736ed7e66961acddd63a38cd1b49d1925dac6a3a9ca8a5466b2d499ec8d352a29ecdc364593246d27d2a4299b3128e678bf21ca31418598acd33d5919eacde466ab34791963565479e93d21667b366319)))) (k 6 9 0x6595f23294b314a10a8b5ee4659b149e9234c4d651887314b9648915faec49a9a3194641b0622c635ee470b0a34f8c695a622fcaf918af27b5127566d9))
(br 165
(br 147 (k 7 15 0x13d18b2952428cb35d8fe1ab294993a44c9385aa4499763f82b526898bf27c9559b14bb42d222447f28d9f4ed4418aaf284a9354bf2ed26b18f68985d97e891ed462ec4f93b471aaceb26a6ca52f59b6444d8a4fcaf859b2cd) (k 6 8 0x6ca54a5334a3ac61a55b8595b9bca494992a3aaa66cbc51cc0cbd776ca6e286d924cc566c942ed4712c7b59a872b))
(br 168
(k 7 13 0x6a58d2b4a359cbf51c4f57662d59a38bab229ea56ab230a3adad94a9465f99b2525331129a18cf2ee465649d4f5672b0cb85aae42cfe2cd2621cbf5d82cd2a4397e89b145997ebb27f0b48885c4c3fcf4599123da8d3a26295a7f0b3159a2cc4f976579665f48d5e8b362d64255663b90b95891e45ad9fafcb085eaee46a69ff3d15b60c934a5671315e55b35b327)
(br 108
(br 171
(k 6 11 0xff166298c6a9cbd0b4dca3aef25166a1cacaca16a3c8c959925d848ef64f2cd2b57895abf565eca3a6ab34aec64acb32ad3b27)
(br 174 (k 7 12 0x2fcab4acb3156599264f99c9299a7912b2cc9f62acaaa8ea92abc3a99a9d2624953123292a63755f93126e92dd5464c59a4a494e0494db495cc4a3c9e5e5ad732fa9bd8d2b50ece4ad2f1ab3130e55a5f2925349ac8ad4457525656aeab0b1495976d55567b3f) (br 177 (k 6 11 0x28cbf4f4d24dd56adca42fd3d94a6b1914e678c91d547518913d875599772309529d7eb399a9ecac17f9330e25506a15f6b2293474ad37c198d585439ea262b4bd314bf2ad9b27) (br 159 (br 186 (k 6 10 0x649773115356d76bf95b4bd92a3ca4519224f8a35dafeaa967193029baef2509333ca32cd5a3a8a72bd0b33c9328d924652f5da8f23) (br 204 (k 6 10 0x495315255535a91a86cd2529ba6a98a222ce56255b34d6475907b25d46244bb64d553272b5cd6691cbc92a6ea18c9ca52549ae767) (br 180 (k 6 11 0x252b9a8d2b176d4992bfaaa9390b3fcab2ee5743095cf5aaca875aab0a4a66b2325e9e87a128bf26b2f4f4da4eacc51e5353) (br 216 (k 5 8 0x8ca532f59cb29aaa6aaa9ad64276ab3d2629aa524d5114a6b2233435cece18a4ea9d5b2567b8d) (k 8 15 0x4645655b5527a9f10a4bd674f4dabb12f4e8da66b2492a329ea46b99672b262a4aaa555355259a24e91d245bd6daac65114d4adaf2b0a93314a65e4c5534446aca535ac853b558523294a62653153556c49d1236a5698a55499e9294948ccac94a4a95e4d7324a93b3e349793525592564cd59efe50d7348e564a5794451925ebcac3314d494a62b0cf494a629a992bed64919252f5764fd271bc92b64bccd5656756d0b19b3daa967bf8c54d5922472942e564a5594c5352b629d5baa9594ad314aa6b3d18adaa4aaad271bbd))))) (k 6 13 0xb0c95194a497a6a9ea86564bf4be9a2ac9f173a3b065dacd233394d4f459a269199f4b871434f4f3811664f99a1565f18aa11d4cd3cda45ec9e314955993d4fa56af18a314b32f67a8999a9d)))))
(k 8 15 0x85a8f234c40daad3a93a2b49d4289f2edab2925eb3a7a4a8b72b1925f9614fd4f5551d526162245ca165db545d912bd9487f1b5494ec9c95a4613ab2ab6bb42e4f570bba490b98a3a2aa752145b97285976d5948b292a4294acb10a52b44a1a7aba92a89b153a294d52544999e949b4938c9594d594a8c91d5c10a3aada93cbc9559ed248eae49cb94a4d151a767f5d113b08de4d92742c21475356bb2954a4491912528ad11649a94af14acb62856ec33d4ad2528e95a9f318592b48c48c9b32c93b492bc0923286b1aa692a6ccb24f1a32ef64928e9eac648d27858cf51cab959926d0b1a9e8e283234452785a4426288a9e7a27a22683234452785a8e7ecd)))))))
(br 108
(br 141
(br 163 (br 131 (k 4 5 0xb7cf4a2a93252972b1864f94737) (k 8 15 0x24ec33069350d6314649986a1aeab18bb5bd4b287272ce9ea5a9ba876344ed28918689893176a2b0d43a697c2eedebf93f7712f1469f57d135b0444da44a145d91299619473f0bb22ede22e7e15abb97897aed364fcc3519610a32b592a6d64bd8ef2758d7e20ca36bc8c5fa269796225458a14d52b55210a9b172589927330c8bb78c30bf46495274ceab2c423cbf2dab59a19a852e51113248d62549255cb5458cda54ab576cf)) (br 145 (k 7 15 0x7f2de8b1ac2f9161ecd6af116730d65bcb1178fe8300eb35072e4bf568bf64a4c45a7e5fa6c4092a5e97219295494b92b57ea30a3254a96ad9724b6f56d92c309b13635abcbf56986cf0256c6bf4fd7f26fab3578d3f8bf28c9b4bf2e26d9e4dd2fc19273167a2bccfadb5c5147d4944db15322e4b12a50a0ee715fc369533725a50c9457a0cb956883314b926ca96a8775192f35cc52bd7abb) (br 136 (k 7 14 0xa890689cd4a8cdd2f564b7cb5192a64d551a1ab25fd5fa29359e94b979639bd6c649aa15ead5d9ae6189544d7e1d4951aa492f2a5ab65f5ccc45793eb397e4ad63af931b7d344ac9f3252a4e8bf6a93757d2b55c57977431777310d6318d2f44d5acf2629ba562eee613d7716ca2a6a4ad2a19abe8635cc92ed861724ad5c91a9957664911ed473f) (br 151 (k 7 13 0x15ebb19e9fe34a6e5d834f55b07f60d3d959ae2a592232855db0c558bb2accf4d84caed86c198cc884e1a89b289124695b21dccb9b4651726177735bd3d5969a28b31536a62b29ab5cc9679cc648c92e4ad35cf64d4c920512a32a69eab63259f13) (br 166 (k 5 13 0x146c990661aa6b19fc18751959929327ebb33c4953733ea28cac3972965da929bcf55b) (k 8 15 0x67a93370d79f8a39bcf42b2b0b3e8b2b1775acb5d96a2596925154933d5bacc945bd7fad8c367cb410b6525525ac96317683176a33788328ed62fcc315a4690a5f972bb4ad262ea95695854954564cc45872e3584a5d92644f56a18c32acbb1ae5da7c1ed266192751abc50d5ab899261d7eb630c24cc357d6cbbbb8abaa2931aa7f15ebb22635d2ba8e5caba86a5e3418e96aca8aa4de456ae6b0a335b15e4f97f3d98821d6db9aecc917e64976a32b2c0ad2b0a7aadd0c5d972c317651ae6d79f87364d3f12a2b4736697e9ea4c57ab69ed0c95976c344d9f350acd45435a6624c68aa5858ab3319fa7a2b298d154b4f6564c55b33e5a57d772ec54597abaeebca7acf56c50d77569ab3f176add9e6b53))))))
(br 159
(br 147 (k 7 11 0x1372e49517e1263dabcbf2ed5a3fd334318a4a9565984aa44bd3fd46324d73d85fa8d0a56c952e55b2f048afd46172972a4a3598bf334574eaa899a3517e5986c97a8691947870e25ca6e66eed76d52baa585e92f62acc28e8ea6a6a93166c3b0a864bd655e55b4ed4d2b6b9d1e921433529747536a325) (br 146 (k 4 6 0x9d977b2ab761276a3cc549) (k 8 15 0x9eca453ab7614c4adacaa3ad248cb31b47d336b25fd5b2e52350cb356cbc859fe91aaa1d56527aa3d165e28f2f9aa8c5f972116be8ea9aaecb32fc2bd5236a6ab9568aaa8a9aae4c34e89aa6ead26aa72fd9a2b27fcbc2b4755d8ad2ee9687102cd2fd8b110ab2cc5397e8b56a8e4f9224bccf334bf3386348c933f8b9334bf15a4ca9d462fcb92ae298875dc5fbfb669798c85a529aa5ea7d0c1365319d43859fe930994492ea30ff3fa5f2327a0be53466169ba4621e5eb35d855d653b48d3d51e56d5)))
(br 147
(k 8 15 0x2ec429724aafc4b94612ebdca5174ed235797e5d8b36442ab24c50bb9b8e34b276ada6ea8cf4b12fc4f8dab917da8a569aad1316189151cc95985f8bd59d1c91166c935d465d8d7324f6428bf254a13146295e4eacd3244c952e4ad9732d274389724aabd5b2f12f4ed6660e9aa18a1d355b18ab33c85d8f262acd5b2a89792ac2acc51555acd6c25d2a369455e98b4d57862a8eb3614516c35b9685e9474a98ab3312aca175b0ad3154b508bf30cc5c8d36a253543192669e4bd166619766697b5115a5e99aaf28e66a2f2d9894d2bc98ab75118a66cb693251564992e4f8859325447910e9a9891791afd46093a3ac6671d49f27a3aac65693e970bf12abda395a1bd352053ea32a5660ea9299b2d6042cd46a1d442cd4348e5a2ccbfb1eec568a35f92f2fc9f28d678714697949132674957e52d2f629515ce8576d5)
(br 165
(k 6 13 0x4acad5fd0b4dd574952f1ae4955750cc9cbd5a4bec29e963a7d6caca922ee22adad6ab8b325daaa1ddc5464b85036ab4b325c9f2ed2b6ab0aa289bd1d574ed1392a8731)
(br 177
(k 6 13 0x2bc438f266a27110cd88aec4ba6230e22a316655d312cf4f4f4ff27b2b42d471673717ea7d0d761febd244b7a9e7f93ebb2ac5264698afc5c95a4793e5facd46d5)
(br 93
(br 183 (k 6 10 0x15b2f1515855b2519a2fd2f56c4491ab6a7a8653e2e50e6e2cc7350d5b48d8b3fe5ed512e3fd4f919611649b448ad53d66a3) (br 195 (k 5 10 0x55d673fd4f51c91ace98a2f0b4ac95c9485d0cbd99e5a566c9a472f) (br 201 (k 4 7 0x1372b6b2a8b2f4949bd0ca18b3a88a385ab757) (br 213 (k 4 6 0x28d6149491cbd432462fe4a97a8757) (br 219 (k 5 7 0xc533497a4a3e99a99222a1a5ead366bbb167fa62d5) (br 225 (k 6 13 0xa333450ed2bba466799c679fc92932af18b3fdaa28f3133d5b68c9350d232cd5a22e7fe8c6aa5f894c9232cd4757) (br 231 (k 5 9 0x12fedda4b31ff2333c4097acd24a88a6ea1a7a978b3a398350e1757) (k 7 15 0x48cb333c2cd239799e7fa169715a4b8fa25e7fa5d8a4bd7a1f09748e5e92a864f0ff91b0aad99e7f25e92932af07fd4d5b60cadc8daa1664497e53b547d314cd4c867d4ca3e0d23569a35185899acf28cbf92923978bf53e8757))))))))
(k 7 13 0x29e6a98a5cacc22cbd2cd5a48aac56b3c48c935693288b5c10f571e4bf3362221695c44f64451e4453255459a86ad35e5e2b4c53364aaf262919662b47d274b792214e9756a8e54af4cd24698966bf35eaea3)))))))
(br 141
(br 87
(br 93 (br 72 (k 4 8 0x35c9b284dd324bf0e25bb145897f6f) (br 63 (k 4 11 0xbf27c4dc261386d1d88a374b24593f2d1e4a9) (br 162 (k 5 8 0x214b72b42b4dd66a975b19a43a5ecf2b26697f5112f5b97e4c8992a55b3d) (br 180 (k 5 8 0x2149ed449f2f44297a6e94aa90679ba874bd3d2fcdb2d) (k 7 15 0xccaa2cd184bd274142894655a4c95b33d6f4f581968f22b6ba0a144972ad266a2224991724ccb519429514e8bf325526d15b324ca8ba629b4bd66aa254552490931194289b4c95a6d094a8a044f55b36924bd669539f))))) (k 6 13 0x1a25296c4927e8394b4514aa312b4d88b48cc350837256854a83290a40a4c590da7b26ca90d661a555acf036a24694655a0da7912469282894f519958a0892895263ac513d33e56b1))
(br 84
(br 93 (br 162 (k 5 8 0xa352c8715a95cf4918cb9ecbc509369f165978ad9eb3c659464295abf) (br 150 (k 5 9 0x16f2af2f27cbf1629797e1795b4f50e7f1579bb4a4e84c43a4428e7fbfa5e4f97ea3) (br 174 (k 6 9 0xbf27c2dd4a428874ddab5713713ea36a8d51f4ad374fe52ec4625112dd4a429474f5ab692928eaa291) (br 186 (k 6 11 0x872fc9b90e7f17a6ea8c9a9464397e9127488aca8eab298827736bfa8f3f27ea24bd9e15ad59e97f69) (br 192 (k 4 6 0x11d5255b1ab3d27e5f8d5214fe2fd224fd4751) (k 7 15 0xb4b545450eb297e13e9fb54a559546489549e8512e66a3283d505911e451a969795b43da5aa3e91a29697a62a4b5455195ba2227d2e441529b4a3ab2506a2889518e94a5466a0fe518f25fda6ca85097926d29d27a214fe4d54626a5fa140a9ba64a94a5ace97b56d3a5159a397fad8b3a1c9aa7e4fa8c9a90ab12fea399)))))) (k 5 10 0xc3226ad374b6cf113569926d04db24ad678cf49d149128c354689d68e488dd34656b1))
(br 81
(br 93 (k 7 15 0x22e9b2b43c9dd3d56d1916751e8a8c8c349eb654443a8691a8e61b349d27cfc9f8a3cfd9a968fc2e4619be7f7f0cd276b63352d5170656e46b9850b3569514794b67b2f16713d1716f2f1de5a7f19a3c93f45d221b547968cd3ba7abf24e5f992449729f) (k 5 11 0x52cbd3f04cb752341d3fa396f5fd5fb18895693f9eac4bf))
(br 102
(br 72 (k 6 13 0x32cdd0a1376b654cc3224a1374c9187479f88c9bd5b13d3fb797ebb1365596e2649fdbcbf5d93b5117e2ecbe9792f4feb6c5) (br 162 (k 6 11 0x48d7e2b52b9fa5ec513a618b199d1d5592519c972155acf2469893d56d51325474ae7e51d512b52fbf8991329bab4dd678992b57ebb) (br 171 (k 8 13 0x2be49adcab2fcb126e2fafe5faec5592618a5fa2cad25d3617c2f41eeecf17e95ac64653f17ca9cbc9fa46bf5d95b1976f5fc95cfd5f5884dd4d43192c1aa6a1a4cb1c8c649cd9e6d0b76299e588cf11664afcb72f576130c58c9922ecb13089fab6bb163a3ab6b2b3ca3ab6c5cca5a2573d56d65c0959a88944bd3f629623996556ca9a472f5fd6f2f5762ed7e2c69723c24c635da6c731ed9e4916e6297e12691ac63dab4bf2c59e5b) (br 54 (br 207 (k 6 12 0x15a52b3c95ac450ade5f8a5284ad678bba8a7a15a649babb3a8b7448873245b4984d9426eaec751328cab52b58941445195258b8d) (br 216 (k 5 10 0xcf2ec5658a5d9e4a0ac45895a490ad286b28917658a6467a2297aa6a09274ad3d66535a3c64c9) (br 93 (k 5 15 0x1254d9063e9025f9ba629427915a50a24a08f250a64509124cd2493a8eb3abab1c64c9) (k 6 10 0x48cdd5bd5f4fc8cab56316f2b11d5594a58899124692824b942894655a11ead2947322d92cf26a928ad2fcb7448d251d2b3c92b58e3251e92c5)))) (k 3 6 0xb70ad58b2cc52fccf)))))
(br 72 (k 6 13 0xad1111d4dd60d9330e5e525195a6de4f97f2d15997a7e4f92358d7e21c9f52eb745079265499f89fac6de3153e354ad2257f51) (br 78 (k 6 9 0x9f62da4ad214a59359e8cf1b963511279799e4fcb48c95a5b90a4be5a5eaa35727a2a7475244ccf65e4f59e2e53f45) (br 66 (k 6 11 0x14a5e913590dab92b65298a991e5190b95f8f3690cf256bf4bcda58d165ed5c0c67f4399e4f8a52b4b6a4ac55fa96534a9d1c4cb3e5f45) (k 7 15 0xb70815291a4c8d532c99589724f9fcbd18a4694a27aa5234c53c8d51d47d2341e6b2a54c92b5bcacb3c9f2ce9bcbcbf5c95156d3da4897aaf5b33d318c8cf51d3d2c69bd47aa52d5151ccf4f52f24629926bf27f862945fab44fa64a8ab6b94676218a56d64a490e9bcbc5698abf18b3db48cf52d3d2fca4cbe8a6d))))))))
(br 159 (k 8 13 0x246b1c2c3a916b128eb1b145ae46b1aec588a397e5e9fea348d7662cbc32ca38ba463165f431464b8cb224ad5d93185b542927f97aa330d435d98b2527ab7acaad99ea492f12365d5c978b2a3444d54968e126919fc32d5268a5c56d2540952af12324cfe1ba2c51e32acad214e2b1055257a8d5a2462992626489604794089330cee7f2f422431604594097aa35d8d0a8e9ec44d54965628fa12249d125a3ac44968ec51124e96262dbcd098a889aaa1c2d232d) (br 147 (k 8 15 0x5b9969717d8515a65ddc5796e65c8c89196a516e959192aca35684191695addba5092561822e8edd4c445a9596578cb284a8ab52b9eac49281dd065fce29ba4a8914a4b8da991063bc655a50d23116bd8ee4b9fc48e5e5f246ff658528fa5593ab72aea332dba25731295235faecb985fa2e468995d515192476917f4917699a184f22c5da647b135aca328523289ab65e12357cdd458ee7f50ca3a965d91345cbc5dbfd962935b294b0a56dd92b143f97e7faae4c46ea8c632b66ee0d731374ef06659268319313928ad2f49894abf25cab2edab0b) (br 165 (k 5 7 0x5552b2ec85a7adcaa485b26a893742eb64ae635927b49) (br 93 (br 94 (k 4 6 0x122b70b64d922d528c979fecb) (k 7 15 0xc5524c2a52b44b94a6ea4457856da4612454aada622455b4c4be1f47f2fd9e4ba649289b6a96e2dcad3f8bf3fd46890c5529324e9227922e97b26399a52748713b514f50b9189d42d2648c9d42ede28e959fc9132ec68b23231661cbd1742ed21fc592865ba2485912ad99f19526f622425e5e85c65461fd4528d1132ec677)) (k 6 12 0x126ad5498a5ea9cab2aaa3a7ab71525595acf15a4ed63a383fcbf5394958d8e7a29cbd2ac65afe16a34ac9796e92851a2469265692324ca2c62a16d117f67a7aa9568cf65d0b4f65621695c46c6af)))))))))
(br 142
(br 129
(br 93
(br 102 (k 6 13 0x5255b4c4dd304a68af91897b14ad6088c94e56b04afbe99e9d19e375034515a6518a5694e525baab0992d5424492f57caf4d98a56c6c8c836e443fd6d5ad5) (br 158 (k 7 11 0x35ccf568652adba33ca18d2105a93cb74652b6545baa4a25aaa92f24ca9235672549232cccfa2a741c549b08c5c694e29d36292d52b4a36e86ada5499aad4ba929376aa225191c45251740b75aa16cafa5ec28823cd5c3cccd8ac1) (br 81 (k 7 12 0x11717375151a1a6691d9ca790e2d5ba2474f29d439a94f21c2f50a9a8b96ad445bca45f2f02ad1ba894f99b74b694e94ab42b6a294ae65e3f2624b96629d8225f456e95b525196a8c93049d1791e5ba3ea928cb569e6f1aa5a8d5978aab7489af9fc0fad5514816e8d52d49d305729f) (br 79 (k 0 0 0x0) (k 7 15 0x33e86ad0498ba23b3e868b87eafad6d546c9499e61982264c95e5114a543629232ccc150c895394315a55d3c26e525499355b68b6d3d4329d425142cca9679866498a60d3c5a95260d5467d0d722a4b38ea2e4a1aa6a2d546c54ae253d4db4b0450e5b111aaa2ce5ba264a92dc62aaac1142b517245d8ad516f45daadda4867ab4c9374c14e494ad6632f)))))
(br 98
(br 102
(br 141 (k 5 10 0x5595acf37c33aa69ecb73069244abc488b7510df2bd45a4af311) (br 85 (k 5 8 0xb7444265198895acf095126d2545328cc1c248b2a4b7420437aba66c1) (br 64 (k 4 9 0x2649520c225495092a4eabca2a4c9b112c3) (k 5 15 0x68c654907b5b91a359064d9266798624d82264d11a4895694257a741ec93538a7619455798273))))
(br 137 (k 7 12 0x67a9b511e45348ba8a156913a48ce4998b63fcb4948dd9794f37cd733ca72d9553753d1666b99e55e0d6d29e662cc56cbc5c9aadf2fa6f9aab7d3eae464ad224568a72946cd548b04524b9b4aba64d69374b956ca39be97c6e725a55b15a9790a6fb3cb330652b5) (br 158 (k 7 14 0x12916f49a2a66af099a755f395a44d545266d2095b4c6e92254d1526528895b5b57123697a2f492b6b6a9ad19cad44a539464ba16cd617459d5c5b272b4acab50df356d29caa22d9ae923c85ace45a8b749544b232a6ace5691e6e229369c2855d335471ad52d49d4a52ac1) (br 151 (k 7 14 0x324dd57a72851be3ccb429ea2c3a3615da75bc951032946d5e911366784ad15394cd2d598a4923514e448ca5651025e92441d494092a7f4cd5e9d11b575c11558d606c29689ad86d251caed96922cd075a52d949499cad45242dcaf29e92aeae3694a492595392374712aaeca56a584cf46cd51ab29488aeae24aa535550e66c1) (br 74 (k 5 6 0x91122df1be792ba445196fa744cd29a5b0441ca5b065260622b5) (br 46 (k 4 5 0xf29d15e8513a4a4f2b515e57539614f2c1) (k 7 15 0x4a4815795a53a44a4cb53909ca9a7b25d0757a7420485579334a52e538a7498e64d90745ad45794e27c633db04c32baa2a5a585434cd5b53e724e6e24e6d25a4dd2d2c1a88c150d2b949e455d693c8aed85115a85a9ad8241091514b529a6eccd5e3f92e679ae538e6459864cd434b53529f394a4f24f)))))))
(br 103
(br 102
(br 110 (k 5 7 0x548a9578af45c6c54849917875aa3c4445d4c9269a952ab) (k 7 15 0x2364eabca923cc93541cad41fe264a84b5aa4ea37132261d9124b0dd2607f4aa4c71438d52744a9328f4191b23d8612a41a755e4644f632491649955ab42b43520cca2d4c34786337caf1cc4f2547720c8b4e8569753524d56a7))
(br 90 (br 158 (k 7 15 0x53aa45923660d249534429d135492a30693470d19cad2a3e3c8d93a60894a72a4d2c57b7561304591d8590b2992a4c1c689c9648daa4952aa4c4caf2a48d55151b9c9831115e9892b232f2356d2a48b335) (k 8 15 0x1434c5475bcaaa62a4ca4b8a53652ce3549937cb0af3114c66625ab4a8a47d95799595f8d8df24cc94ad1b41e5291a1c6ea461a2751a36516d9ca229d4a69679292bcad2ba88d98579988a1ddcc146caaa145952e5295093252972ae8615743556669d858d5a3b8ca8f14cae95b9cac74315aa4ac2688e655c6e8e1298daff472eaaed0c88ac2b4983334eebe50e2e274652869c9be32ae499dbc9990e6fb54aba7c4c5e62214e5591711b79929a8c32ac8b07b1ac7318c8b3a95b1109c21f26b3a763a9162cc8b1ef662deb6dcd8dd092cc9b29672848ba3859b26532f)) (br 110 (k 5 10 0x21455a452d1561274b44d2f2ad722e55a2264a90ed512a32ab52f59992a9) (br 106 (k 6 12 0x87498974aace24c8f89a5e58c96c4d56a909328a251454a90e898dc4aa926d2265b548255bf3355c5492aa4a326d16d3ab324444c954bd72c1) (br 74 (k 6 11 0x5c91e61966a920e27a97a0cb330d5a4282ce32ad1112145d3d86d59ae453b25be37d4909ad1599a4c448f15e6498659ab4a2a15529d0b92ab194f4569726d2453ac1) (br 96 (k 5 12 0x89a5e9d15a5c84e957335a48d2462635a7b5559411e5593b131ad5a85) (br 87 (k 6 10 0x48952652e51b2372f0b35c8e253912508b9224a120ca7438ab1b4b319291b465e9d0ada9253d14b2ce53b3d) (k 7 15 0x12644d674bd72172a2a528729d8651566a92449713510f45248fe4789e368831cd474f89acbd1326a489e56629d2f22d92214931ccc332407a9aae48b284d12e95a64cbc52d794bd723e9121d5a27918656cf4bd8bcae4b32ae6630cab3fc4d529d))))))))
(br 148
(br 83
(k 7 12 0x254b509583a6244ab49e8a9574815690a25e9ea752a27aaeab4955ab042149d2d582b916a28e5b9925b12aa3233332d582bd047c1d4d2a4b34e95e1229d2158213b2f15f4d4a85191f475eb0ca6a869c9394c62ed7)
(br 68
(k 6 10 0xc935cd123464994205825b9867513a64982850d14e8aaa329ea758254a542b58254922428ca304914aaf44b4b4a5aa937d6e2555a5e8d2b1a96aa48528c935c8451b5494653d1669526651b5d82d5)
(br 63
(k 6 11 0x4f4afa7a93ce49cd845b972d51be5b89d6b9863255a6ad346ba9b69186970a32bd2f649be688b96ac1d31)
(br 58 (k 6 13 0xaf15ac137cd1182d716e599ae5c94660b549507bad861ab4a92d4b916abd37cd53460e12f89b44c35988c8e2ad2e48ca55829d) (br 53 (k 6 11 0x11e4d9425c986b506d2e5495a9aec107b25cc15697285254d51925e8a36b9866a82155ec930e9a15e5ab0c5195e9c96ac9354a2af60e4b8952e5829d) (br 48 (k 6 12 0x6898660ad485182689ae950be5193e379bed507b4e4d5ad89c8dac590ea32aaa4cbd3d838d52f4c9a6889946d1254b72e4bd30d6629636a66952d44aa32d5215829d) (br 43 (k 5 10 0x5aa3caf1bcdf11e9786f1868f1aab3518d126cb9254972cd5e12e83b44c92e5be166952e5829d) (br 38 (k 6 12 0x35444cab2e4b737cc156a147d2343558254a54324431445f37e9a2be6fd9d3928a9ccbd3d838c3598954f5829d) (br 33 (k 5 9 0x379bf1321c791822f8de6fb542d6beb78de2dcc9978bd2e4c96f92f21d5e2e5829d) (br 73 (k 6 15 0x12265514146af23c7137d1320cb75697260a14839662e49d4cd82a2952950ad28c4a9468f689be23caf618952b4b960ad457d7f2f9462ccc16f8de15260c4d3d28c2e58242a553ed5) (k 6 15 0xb3172c141c0be7b18d6e2e8de2dd5e13f6f49c4f25c5190aaf17d6c11e4f9aea32a4df83aeead8bd2e4c35992e255192b4b96097756c35d4697c1c6f8f29710ac117d1c2dcd725eb6598952e58333)))))))))))
(br 83
(br 153 (k 6 11 0x9d5149d855b04cdb3b7c60a8ea29725f2de5c9ba6b9fc6f8609ec93a1abc9f19a2f4b92accd6f8609ae9d37d5c274b925582555436489d2ad9b2f) (br 168 (k 6 13 0x5cd07275751466f89d60ae455ca1b7aacbaa9689df4aa967baa6a4bd13ab86ad8397d564650d8483d145689552535584ab5159a156cd6e8dd5e9ae9c84eb12b4d54b7a55833d) (br 173 (k 6 13 0x13a3faaa5adbcaf584b0a337516f47da5392decfd149f058f1f6147889a3d7227b612e53e4ed0727e8b47) (k 8 15 0x113374d725ac32928ca746193a8109d519be5a885274b5608c12752d194b5e192f44f6ab9262aea5e9697250aac96896c65494e53a44d72254a155df45c93a5e98352c4793acd2df131862e4e64d96989cbeae334b55096f37ccd645674be47610ad376c288a72336334508f5a956a28b7dd44322caf58c9d1be97aac8ca92b49bb456694558caf28a519e5692a586275452bdae9c89d3528cd5475233755a4b54e45a6aaba83ea043eacb49634bd5d5895a56b611395aaad833d))))
(br 153 (br 68 (k 5 8 0xab09560972d5192dd3344a8d16a9ae2bd92254b944451c648ccf5822dd9a9d) (br 63 (k 5 7 0x2dc9f12ed724ea6abcdf05b9ab5b3d92e35e469d) (br 58 (k 6 14 0xb5598555b9466bb5437cd11ed66b79ae3b124651cd450d72a4b32d53e2795eb915a5a8545398995e9ea5eb348d5b689ae66854ab4b90b32e63254a55829d) (br 53 (k 5 12 0xa29565cabc23250b24952b697a46b92f4cd579829d1915b55a8992a5cb7c24657a8d3ad7) (br 48 (k 5 9 0x3744a9a26b9bad515eab15eb90c18c92a1194ab04b52f5665c843095356337752da29d) (br 43 (k 5 11 0x6e99aaf1bcdf16a4bd4d0afb08872356da26499a12b19264b9609ae9d) (k 8 15 0x374d7304cd0d72f8de4f95e6fd442d4cd6a956a2cf44f96e6b87b2dcd7ad89932539a68bd0b557b44d525cb735e4622697946d1254b72e4bd599192b41aa88ace3254a54b960a74324cd3768a3985aacca3334b735daa2d5721925e99aaf2dc9f35c5ba5c64a734d172c10ada269924da25b9725e844632a8a54b960acd3a3919a5b9ae578de2cdbe17a649426b972af3048b2dc5b9725e982b3182ab4e90c6092a304df6a8af668af1af231934d12d6aacc4aa726ab053a4d))))))) (k 7 11 0xad15eb337c54a92d5166a6b4454af4619be6b95b6897b45186688b76ace430cd52b6d11c5139c88da4932b51192a4a12b60ec2895194d5615122249946549a68a952646cd11238aaa3a95a5a8a952451b1b192d52ac1)))))))
(br 111
(br 149 (k 7 15 0x27a8350ca5abe97ca43993d41a8698aeca1d1ccf19a0a73d95e9527daf608bf52f26192cd4f49f52e9a083b3a969f106af19aab2ed9e3353d52e6252cbf4f5673319ea6862c645ad4d59d478fc2d1b5f88b344a94dd496696346d43526972d176536168c8c52ed6727) (br 104 (br 147 (k 3 4 0x46c85c8c8da24b3) (br 141 (k 5 9 0x12329a91a6333112a4a6283ca41ed49a689d44a4683b1498943a5a7a2d4b92a4cb26d3789a5ecf) (br 150 (k 6 13 0x14d2cd3133c9499e47d296a8cd629291e4a9605514e5315256a355379ac4c1728cccd6f51d3a468b94e56a6698b112cf0b) (br 162 (k 4 8 0x1896753d29b390b3a7acf48ccd99c6467a5307) (k 7 15 0x15e6a98a56956cf276b35352304ad762264a6294b02b5232912225aa4657662a928eab9718984995313356ce9ad449ba9a98b3441d3a1116159e83a469d3a99a41d0b23e2ae174916191a0f7b2175d29a83d9d6a1725ab3ca396f4d48c5256b316a89bd343c96acf26eb0c8c9bc1d8a0d589a9697b3d6148c62c1e6b39))))) (br 154 (k 7 14 0xf2c78ec6298c7718a9f2a45ca8a8cacc274cdb09aa2e5692a6225845d52b451aacd8cb3ca2c8c52d514bd9e5d866cdd2f9e83359f63a39674bc97a7acf48e671b11b29ebfaa31351d9e8388ccbc629ab1328cbf598ad1959d6156d1f54954ce44f9131265da8e8fc65660a5ae6662a2b93ca6ea3a7c8b0a8c4d2fb0b0a66aaaa4aa59e91cb527) (k 7 15 0xda32b548d2743548d3365a8daca891f49394e8fa545396e3997651889ccd4b49c629771bd1841947271771b458a34f5134f90b4cc8f8cd99c6485c9d0718a5dc6f1e2932d5145dc6f0a335755255152d1341c62c6ef64cd4947ca4ad70b4650746ee23045dc6c25d6ea39922b58333b3af418a37cce26838d52a46296b2f13d6a89162c4c62952bf28c544a34a6272d23e9ec9e92b3))))
(br 89
(k 0 0 0x0)
(br 96
(br 153
(k 4 10 0x9292a4f952bf1533d336571b17b27)
(br 147 (k 6 10 0x1729d24cbba498b1b05f99abb16e5fa8e66a7ac58dcac4a97b0b1ae1aea34bcbf1bacd5d8dd272a2cf6520718d93a9358c8362a1717) (br 156 (k 5 9 0x1ab17097b3c97b152930661ae6a88931ccc3a59afa1cf62f1b) (br 141 (br 94 (k 4 8 0x17b5a4911966b95aaf95e4faec9d) (br 139 (k 6 12 0x30cb928a096935fa5e9eab4b535465b0ab08b2a8b3d569729d0854955a2b59a2e55f4e8bf375aa4faec2be86b19862fd2664b3c418953342bd432d8e2bf4985fa4d7358ed6c5) (br 149 (br 84 (k 3 5 0x2fccd19e95514d5) (k 6 15 0x57a4c24c7f1267357932978f66b97ec52745f95ecf0c1ace668b6abe975f41d5751c2bc9da5a8e83ecd9349ac641a2c12a39abcd712645b3d47a59763c94b1cda51e4bb9e8c9a4d4358d7e9f)) (k 4 5 0x2554512ad533425ed559576dd)))) (k 4 7 0x979026ac5c772a429e32bd)))))
(br 141 (br 93 (br 94 (k 6 15 0x6ea8d3d33415b6137567ad8cd9ea629486ac8c735cc284ee9bacea330e922aea299251e0cc38ba572f1925bd7c9e89e4395a66abc31a663990e3c9469f) (br 139 (k 6 12 0x25a66e3445d5c3a90a4f5ab690abcf4bf548f29693d5a9572d59b3109fa1ac661b3caf95e97b745793e679164bcee97) (br 149 (k 6 15 0xcc4c57e67b6637666c9a4d6315e7320c634bc2ae8767abeb3a5e5faa42d4d54b4cd989ba8118a67a629f) (k 6 14 0xcf25d3118f22e5ea590e172d55147d234b55197e133c79172f28c5aaa29795f3d2fe6a2753e2fc5c93f35b894912f6a96ab292f2bda39ab76ce5856d4c46ad26baa9)))) (k 7 13 0x1452fc55d5e5fcd4579565fcac95895abd2f6889a94559da25ea2e95abca4aca8b9ab6f29b2f9ea742dcab0979c8d22b6491a6924cd12af132c29122dc9991afd07688bf5252f37507958a8a929cabd2f32ca4a8283afe2ec505697ea92ac9e15aaeaa4c612ea4aa4ee2749ea6248c93a4abaa9458c309b58cc34cd2aaf16c57d4764d26326668b958dd12664a544d9dc49a2e2ecf)) (k 6 12 0x17a68a5c45d9eaf0bd85a8c146d58b8895eaec68a5613a6a97e65aecdd3162e3451785c9c375278ba6a2bca349da3392569a856b73614acd12f41957a555454c5a3196265b33))))))
(br 146
(br 136
(k 8 15 0x1473fe66a5d6455ee2bf922958d23cc5c774fd894642bc5f93ebb4fd661866171abb26e4be7f7f35e2e19b572eea6d2ca3cfe5612253b5d473244a94da397664cd49faa628d3544e8e5753564accc5aee6b89ea5b4b574cd578ce67c4a94aaf3345a9aa66afd5f399932a659d5d435dcae66d913d598c92353e15e9ecac9e89ee069a98cfdb21733f2443caaaa53249f8bb2fccf5989a4fd2b508914aad6ba4f54b27ea589f5a85fcfd8ab30952cd8d4f4bf99933a5cad825b4d91753d2b2574ba2551a9ead44689ab6a7ad5a882be569fa559a27a5353d4fcfc4cd5d59a7b493368a52c3646d5291a608b95a98ab30bf315661e4874fcae5adf)
(br 102 (k 7 14 0x1224f547325b25758b1b1718daa66accc49e8297a6a15345a7f1b0c545ae6a1987274b68e46d394b59e4fd359992d2553385cac659455e5362ac2ae8e9ea5abca6db24cc7f9b29ecb54e27b2d8584726ca728562bd27e1cc8f354bd96a4f17) (br 111 (k 8 14 0x27e9f28495b149e94695d24305124b571589424acb16281758a892c4a1102c1a49293fd274e5455352212248e72a2b151ab30d95990b4ccd99583acfd2b257456aa54999462548b48e560bf254b19fb05392572d0da4aabad959ab46446d9f92709eb64db3f1559fa17022524ab04c5aee7fcfc7fc9c589771bae8489b28594ebf2664294e85a54244bb9f95ec1a8c4ad8a53d653d27a5db068a23659e67475fd552b67fa5ea1a9a9ecfca6a7f711b3492672b96af42f67eab92a4a4b9629aa5d5138d84fab5131e43cb567335) (br 108 (br 94 (br 141 (k 5 8 0x5bcbb49c59cb19fa5685127a4a6a95e945face9ed152d) (br 147 (k 5 11 0x13d2bab12fc51983134bc4bcbfa3a7b4d4ed411af1725e3554d9ecfd2b) (br 159 (k 5 12 0xbb2fc5f6c2aaa146d1ae57b222e7295f4b954f3ec5aef5d10ab7acf454f46658997a772d) (k 6 15 0x1174bc85a2e95abca30b351abe538754b57e579474f95a4d5532b7362adae304af64a573315b48e66bb0aad9d474ae6745)))) (k 7 14 0x1925d973174d42e5454f45d3254647acd2b1664be568b88f25f2b45eba27d1746e6aad25627e6a8b902851353252b568fa9ea4e2b52b8da54176a2a4e9cacc5fa5f2b28a94c5d824e51b45e0e24f5d5350a4d51b27d1756b14a2a7229aa0a726d28e91a7a97a05859f94327a96a9ab3a48aacfd534a93917e40c9c56a552f959394acbb4fc59a565dc9e2e27b334fc1b6da89ce66ad5)) (k 6 12 0x17e58a7ac118a915d4a1aa73905faec95182b1a399e5749faee66304d59482b5832957cac2ec63d6b536bab160856d0e51a7abba2af535)))))
(br 140
(br 102
(br 129
(br 158
(br 93 (k 5 8 0x28c53aac9a9624dd4c652874515a6295e55d9f1b1234b536d5) (br 86 (k 7 15 0xd531428d4a6291459302274d546d452af1a48d31dc8d546cabd18a733cb22753695136b89b458d56479aaa9a364cd5729c591b49229db246d53d291b58cb694f3f48f0258c67b558b23cafb4cd42aede55ea6a2a361578dcd53b5d13ad1) (k 6 13 0x2dca71353571a314a7d48c529c4231535514d51787a314b133cc3258c52c4cf29cb34728e629ab7112d5a45ed14d5a38c5b89d425a9aa74ab54d455398a688c544ccf55)))
(br 153 (k 6 14 0x227432dd074442755a5ddd43648b2f464977754ed84b095c7362c5696f530bd9faea51e2253d6f555478385dcd5594ad55a1d149aaa69da8f2d0b8ad2baa27355854113b454b55ad5) (br 108 (k 7 14 0x4a94f8529493b15690bb2b4b23152a41d1b5ea93452477504a97b459894595db498a5693d74314ab6fa864c5434fe0f551275697a5d927aab545fd6d29e7e33f3f9da56a193fba93f5ed9f5d53b50e9e8b88f54d9f17662c6c56b56b653d17898df1445db548dc4e8f35) (br 173 (br 106 (k 3 4 0x48d762ed9ead) (br 71 (k 4 7 0x29c1fd5a5391658986cf) (k 7 15 0x24ec526296b3cbb1134fd6d58c6793f24e8f459a8df4fcc52c4cf9d9453465a9388333cb128cbbc5a7493a6296dbc29cc51228b2f66a93856d14ca2765b6113f4ed234ed4c2bcdf0935694a4595e5db3c569929515e5dac6c59a828e7ea6adebb9894793a5b1b))) (br 163 (br 150 (k 4 7 0x224a9a8aa7106ad156a9a36a2b1453af4d1) (k 8 15 0x61493a46b0a36c5294619315053b1bf2b5391b1b4bd5d8bb8de951b59f4514f16f4595a86a091b2554523e4f5d1076ae8b55162c09275d8a1a2b5433e76619765153f539774ed8a08953a8d36a78abab4b1d844e916b1a7e4470b4554d1b1625db573e5fc678bf913146294695524a9879a2ac6a7eb8c8da55d20ca7aeccf524952c2a9ad2a2ac615e7ea7e489db0e3567f6958d1b2dabbac75d0cfcfc9353d177619f5d58e2735)) (k 3 5 0x27f454c53b2ab2d))))))
(br 139 (k 6 13 0xa4d1456b546d1aaa2cd41ccc35dac627a85b55455191e2a6c9cfcaf23e859cc4ea4d13216a3458bb245634ad7a28da32d05edf58b9e8bb3168a6c8b1478bb365ab27) (br 104 (k 8 14 0x1552373528a274aa92aff15b45938c31d4af246a2ab5392c636554935165b3d1394bd2b2c69c93fa3cd6365156f5d45b9bf5d5564e28aa9a369c9235b1bf8325e48a8f6f96856a731b0ad55a36a29fe9fc9c52a7f2d9eb14a289113f628a54ed14a3a726293a58d349ccf63629a98c6cdf4be5a12d64e569fae69330e4f1f0658b124d5735316fa2624455a95922ab968cfcb44db792fa9a4e12e49962c0cd49cb149c92256dd4274c52c66abad7495a62a3cb63609db1a72274c5a3a564d0ab6296f32d2d4ee7e8b3325a9e93d9c92d99933a99ff0b) (br 94 (k 8 15 0x12f1925fc1c61555a6a6a4adaa4d495a7ad5998af4aca1b041d5965f8c9539b33fa2b7c9b12b6a90a47cb1a68bbb68a32bc9aa6db2354c19e8649773dc085fccd4d2553dae9331964daec5dcf44db668b1b28e2fa7e57a7a354b730e3e8593525e8fa0d7f5c49f94699d1c6092f4cd0a5b946bb26657cad4e28e8fa56a74782947bd8a74b12933d0574ceaa0ea7a8913a9e89d29512351aa9a912c29048fa16449625928a99a7e656591f244d94f57f2d0a2d245dcf49e9aab14cc99c7d9695857b657f27) (br 149 (k 7 13 0x37d5d10b6fa93454d485e0c515554d5be5dc7d470b8abb6385aa642f06a3cb42b48f26cb72fe3e6299e54e8f1b0c5c1ae6b1c9c51d4996a8a33e6b3311fb191f33caf91a865dd3f29a5353fa3b02a2b64a3986cf1595cd4959e8ab1a7e5153fa6c7e364d451e3745998c3364a29871f4ce4e95) (br 141 (k 6 10 0xa355d633245794749ccc266b7448c34cd271f0ad26d7e0f652ab55628c5f2749b2ad862b55ed9044a5caf23f7f56a8e64b3c338ea2ae6ca8b4d4468ec5) (k 5 15 0xa1ab54554d2f15ad513ab195e12667ab56355499d1c753267e399aa479fe266b1a8e64cfe8adf)))))))
(br 106
(br 108
(br 150
(br 149 (k 5 8 0x49c2b449ac5766fa4f912668da7293e0c31449ac5766fa7367) (br 139 (k 6 10 0x2cccf0ad5997ea327c51cfc28e7eab89facd53a78b354f1617eb318c96398a314a9aac567b1aec518a32957727) (k 7 15 0x13325e53aec598bb19ca33047f2c862dc4ee0b253acd1614e38aff71228b12fd2f368a53149d27d033f252534274ea27672665772f4a567491763c8b14ed665189f5f96d2daad97a27352da55eb65c94eb18bb29b2699a8651851d1d4d0ff5da8ea6cbd29a493f46c2c49f29dfe25902bba98bb1e4a32fd2f44e6abd)))
(br 162 (k 7 12 0xb92b51b5e9770345c9ca364e9034cd1b4a899a36952e8d6254f2236bd2ecc151d9ca485d554ad4add49a84aa9b2b45d1a2e9662cd174d49556883a873346d275eafc2b4bb9f8a3b7d3349d7a56d6d33cbb81a2e2ee933d) (br 158 (k 7 13 0x1034fd1717e5dcd48da6644e4e37258c0d3f45d35de91b49f62551275994e46d5740d27a389faa89aa073346d066049556a745597627cada92b6c0e7e5252fab9352ec60c0cd68b6bd8d8a12fd552b4bb93e342c4c12ee06ab93540cad26abb20755998bb8ddd42cd6d9f84eace9244d278b8bb3060739) (br 154 (k 7 15 0x1754bc5851150ece898ad2ee5e1bead15a4faeeeb3325697852852a7c8120d7627c815c9b6da2e95a4e8df2ed2f44d7b1b0b344c8f5297209a41a265ca866d1a4a15682e5625fa5e6d214a1a68c54ece45887946e26146ad5c9136297d26c8b534a33142d5d97b03) (br 178 (k 6 10 0x12f5252b49d57163a4ce42f4b933e26183334e6cf0325697a6225f2b9c84ad7e9528cbd4be4e49d6b6854781d3517) (br 182 (k 5 14 0x304ea56a74bd97b13335d495d5c95c0d393322c7674be7eba9475053b819039cd3517) (k 7 15 0x12f6b57d25e6b52f9f97da4a573325e4fa2695c9c2756656ce42e499a5295a546bb390e12993a669caccab33e270315759d2f95963a48b490a50c93b38f2439464acb35fb7d2f9f88fcfc165665de0d2f0b3a3cae4e4fd2b4be722fa9da724d942b127695a736781d345f666c695aa6aae2b44f95a8dd343e91aa6a36959f812ab333cbb91a737d274ad2534d81a2f75)))))))
(br 111
(br 96
(k 6 15 0x13a468bdaaf395a527a684a48e3dd265a267499ea8ab30baa924fa8f331b5575341d45927e7f4549d66952728da4e99a8a96cac589764fd4e9591e4a885a568abd05ecf4b144d664793d4a97303)
(br 156
(k 6 14 0x21667a2c7f2ec5da16a3058a7a7d314ad59a7e31606958b128cab22641ab4c568a74369424e85994246964672ec9f13f3f4ad03a693525f3f4ad03968ff59d032b62fcfe7a79)
(br 150
(br 66 (k 4 5 0x9faf441b4441a672b18b03) (br 60 (k 5 7 0x17a81a0c7511e5c9369f1355997abb13e4593b2b) (br 48 (k 5 7 0x1666d16228d3b3515a46889accb14eb445187b36c0d2b) (br 42 (k 5 9 0xd14d41ba8a3f935524d14acda51e645e93e4ea56492524498a2ccbd2ed3b81) (br 36 (k 4 7 0x8b27c9728c539465596e5ea752b) (br 192 (k 5 11 0x56972c52248d26468a7462ad20d165448811c5451fcd14e8645685facd3533d76252522ed3a31) (br 180 (k 7 15 0x2ce6a9597a68ccd4528c7f09f9f8ad5e84d1c4b12e66a0eab121ca38184c972ad13a5ca0da233d0b4cc9d959b45899e8598a0d1359997a959a2a28fe09b56a2c5eaec7f1629d368642ceb8b45032f55a5d8ea276562503fab56262a523a8d14ad3a3106a4ad5a628d14ad3a3d) (k 5 10 0xb15147f1354ad9f60d625f8d197a266d0ad99a8a3f94626a81ab451a7c751669a97abb4acda31))))))))
(k 5 8 0x13f3f13e5dcd49fa622ee472b40c2dcd1314bd4a9461773f2dac8937035267a9d))))
(br 96 (br 129 (k 6 15 0x16744e925ea5267da5390b15e966899472d5540b2b3a49022c49d5ecf458a52678da8f08d5352d8986d4b5621bcb1165859eb1462862da69a4ce7a5199e9525ab9) (k 5 7 0x5349d4f4b49492065a1274fafe8b2b0cf95a545892ebd)) (br 129 (br 78 (k 4 5 0x2ccab2dcbd12d5894628e8abb) (br 66 (k 4 5 0x1292f45caec2e5764ad14c5) (k 6 15 0x27a62972bb4d42f562498b6da5392b2c1aeab38fe999e4872da5e8f2a314699cf41e562439469e954518da615dcb41472d4f57745))) (k 6 9 0x4d5454f549274214ad27559a2cac7f93133ca3a3e9899e47e669f95cb40f34d0dac08f2894c65a5153abd)))))
(br 98 (br 108 (k 8 13 0xb34e5170b345eb62f51753a92bf1e442a0e2cd176091788a544aa9a56dd44e58256859a9c46d3e64a567e8989c9beb346e922728d9ec37b044fb7cad8182e86adf1bf4d41c53a26ad5e8a2a9e89ce5278bcf427caf4e9035ea7a2546744d2f6754d4f62227c8daea9517abf4bc7fa37132527fcf5be5d53d4bd7f13446e7a832371356cd4958bd27d2b6fa364bcbf29c4d10e8344d5a44c5fa26b315a59cac0e67faed274cd1b5fa7d832d) (br 111 (k 8 15 0x11b2e48da725352a46d398991353cff97a742e86aba9033455a2cc9f40d1b9ccf4819a25e8b4aaf4d2527fab489c445cce4da12e45c4d2f2fc6897a959e492162569266d2a8409b49925681c6cff3084b94e4faf53f0f3030f69fb452b42827c5f2f6663fa1c599a32f1a25ea2220c4d3b2d0bf17f494f5664a9132c437b168da533d81a56c12aa4899240e9a4693320c48af4d14ac88982a68c1ae91a5ea56ce4ac910db691845a69a5e91a954b4a491ac1ac8a691a9511ad109145af44aacd394b459b057e166818b36897a9d14959b067b45) (k 7 13 0x25ab38e69e97e9f0ad2147996a8a9eaf42653a4f4f24b48541c1ec3d8ca53ab4b74e8f33d14d444b32768abaa7a9525ab157c0c9e89512a56afd2d95894a3655a66b125299c4c4cda72ad8b2551bc68b24cd622546b14ea4b3f2937cf606c1))) (br 154 (k 7 13 0x2ec81a7432cc35e99e4a53351ca533e072d0b128cbf4f9134f45684b56755ab6672f5348f326a68c9b02bf32b6744d0a2b53d5dc6c8da27035eb64b0a9a44d3d4bd432867fa5e9ecfdb24f49f8f691b6636226d9818a325453afc5dd668a1ec970d4491746d0f34d1722cd9e658c25fab4d112e3da142c59e5c96e5d9966c87125ed15ea765adf) (br 150 (br 82 (k 5 9 0xcb35c9b5daf4598a32265cab51b15ac15eb64d1176679226097b03) (br 78 (k 6 11 0x6f9b3712568d97581d748112b6fb4468a1432dbe4f52f57976609b35513d68d14126c2a685899582e6aba688c140ca3428959a2df2dc28e7fb64ca42b04bb27b03aa8a33040a4a36088a68cf68abd) (k 7 15 0x35ccbb295763533245765195e4f4a3a2af5493445854d2cd828d8a31469eabc17b3daa90abab055b030959823aa07652074536858ab2979574ceaac1514555e83e9722ff0aaaa7ea2acebd1314fd5ad117e68cad034285da14429d4f2df22e9fa56aaa8a37ca32b43fd5ac48a3608c12e460ac481183adaab0a751824fe5e4fd2b595be8d8c146c5dc299445d465f8ad30479204459ed157ad9))) (k 7 13 0xa32aa5594b6955e0654e66162a6c0e4e5749d1945195a9529636c10d1292710959facea4b05be81d14b2860a7569aa94a14d60a928bc9d1b2a733d28da51d7127cc912e8ba0693e549fa4f55c69034cd27ae856b130355d274cc8188ab3c6e8ad9))))))
(br 111
(br 102 (k 8 13 0x526733d5749ad5d5152d3f4b448e7ea584f5312caac83999aa524c5515314fe6a950b728cab304af418ea12aa709d57a8453a6ac54b65626ac5488a2ac2a7285930309e9965629cbf5aa6aa481169281d152b154b53543eb0ab6a629ecd542325474aca2abb493556d0a39fa8e8191b40d8195cf52aa90b7628c527ea9a7a9ac7c96c2cce11a4ece46293b45575353a81e55e9d51cb742c57936c5418c525b0b13357a7656d1) (br 106 (k 8 15 0x1392da50afa5ab2298ac268d744e6ba7d1134bd5728d3f6898a272d12456a5da746ca628d91b4fd294c53e4fd5752d1ba395d525351dc8b46c8daa5760b781a36998a9dc9425ad74be9425ad465609f5a96e5fa8450cc457d5b5256a5f96ed105946a924e9a250b16733d13f1c4a1254d1469614c495346ba2553a3049f1d4304b554ab26cd1c6898b392ee7b4530a9ea629a972548b51529d688c112a9b94691a5e8d25e9d25e98d7421cbf6caae5196b3d9f897a633fa2889037679369516a5bb44b909d5996e5cb16075509b59a7e16dac9e4872fe568193f4d50315c54ae375aa8b34acbf08b6162841aa4811b4c544827eb3aea5681a24a99e844972b32a55d4ae62113291295c96acf42c2ce523c91254a745fb15a32d) (br 150 (k 7 14 0x27ca940ec221d8595895b6662b926267aec4fb0459afc9897e819c43049b2fcfb3d2166a4b7a384eccd4733d3d42d3e33d0b95b44399064fd3346d0e53e262669fa9645a1d3d2fe5613a9cabca513e34a56b52fda213a68a6a53d1d893649caaa4f94eada6a68c4d2b2fd660eab52e441a732f2d2a796a99c4e06c5) (br 154 (br 90 (k 7 15 0x2cd312847714526a544e49ad140c819a22d04d68aaa4a8f49f91ba6aae46d4da597d818c534666ce91b40d33c6b025f549556727d09cb14b94acbba689f294a323ca925592989316c9b4399264ad2a4ad1ba5899a7c68936c940c68ce555899466365e9d113cd9525f8cf325474c4fa2e6aa4a87d255315088992b33595472ab2968d744aa6e2acff99864ae3af3fd2b8da073d) (k 6 11 0x364b68879c96d6c9b450a8a68b221ac953649fcbc6cc4cce4bc4d9a313cd89549a744bd554e9f53d)) (k 7 12 0x27f2f1494e51abf11a5a93ad112952d394392a9f1234aa66948b7b0b6d2938d97c0c1763a93f3f4e44fa72a3d256622cb31826ca5656524c6892aba66c15444ad145393ed90eab5818af284b30c224b022cc9b9cad5a33d)))))
(br 129
(br 102
(br 150
(k 6 11 0x1659158453b74d0cc4d12c2628922066268da41c6d268a7a79624a8881161516e2cc9658a68d6427457b3cc156867ab6624d9a2a9)
(br 158
(br 86 (k 4 6 0x936794ea95e447a361e8a229c9b2accad9) (br 93 (k 4 7 0x1f43051a2896ac50f2d8aa251a8460946dd) (br 149 (k 6 15 0x18562a366ad645094a9a96a8d93ab0af22d532549ab8d02c9066eb14cf0b238ac2a7acaf3811a2a4ab35d14e67906d9) (k 4 7 0x4dd3544d1b09ab0c50b14b733d1c3168e75))))
(br 154 (k 6 11 0x12f4ad3f079bc992cf2755b1bb51151509ba56aec44d426e95b332b61a47b2de922dcb2c51693251b5845591e64cc55a4a98ad9) (br 110 (k 5 12 0x97a67495642ac16561a8df53795aa65664647857cad238dd344cebb31) (br 106 (k 2 3 0xb6ab4a1) (br 174 (k 4 6 0x13aa8a84a3a5464ab4d1) (k 7 15 0x1b3595a4c6a8b491b213662d268b510becad8a898c599de44dd6962ae25aa66a48409533750d2f4ce8b61097d157db0af2ad1b25248d902ad23c951769b2868b311595258ad1051592a720d2a3e942b094d58d8a68dd436462ac35195a3691a6212aa49a27529268a74b492aa4d44c512a62b668b6d26217653cc533a28a2cc5514a8a7a493316995a374d6292b315a365)))))))
(br 110
(br 93 (br 158 (k 5 10 0x79ae89234a929ca742b4ba359463cb04accb4aca92b5) (br 151 (br 152 (k 0 0 0x0) (k 6 15 0x37ea79874733d6f29f332679314f6aaeab2aaa2265a9ad44a12a29ca6a2674f96ea4b0a56aa95d5a66b9f292aa96a9aa5b9516da896a96e2c96aab59)) (k 5 10 0x116a8cb54d05add49e564de4e4feaf93e53c7f57f06a325ac195b546b287))) (k 8 14 0x30460acca49124cb44c30755a93eaf09d6089d59972578b51d5a225eaf648b96b8c93f8c944ccc6496628d2f60896b066612a97956c15a897a665196ac19ea9c35e26978994a855cbc971bc9f12a97a9cd76084f8c19e9166b2cc36cbc9557b14488a4d75552d3351593ca9256cf44bd3d44ebb8d6044092fb4b12ac8b3934391d4c55ccb446cd52e5ae4cd3f7526a9698a25b9908bb56a95644efa8dce56a266489e48725446e7227d2b1c497ab5724ca924aad53acf))
(br 106 (k 8 14 0x1529312651a7ab712954acc599224f9465bad49eb045b93e2dcad51956284d10d2ad5a889255829d07535da21273d509132ac7156856a264aaa4790755a9068b1124a95a2b56a9d5992d2b496ad48516a41a5d7260b3c4ce7a96b14116b3568b35c814479194b59e9125cacd8244d3d17d4aa26b327d8a12a9d2a48958436ab456ad4c12da2b6aaa2ae59ed915525ac1a8c5a87aaa89a3e91a96cbd720f2beb64b527459a2441ada9b1c67a0e241afe48e6e5ccbc27a56b6cf55a3052d13d4b69e297162745d4dcbd8abb) (br 98 (br 150 (k 6 12 0x4a686b5d54b8d856d304aa98fa1a6e3453a2e58b5654f4dd6a224ad50d4f6089d304b520cbc28a9b95aaf22529359392653a2b24c9ad6a1b4b54cd833d0b9c2a7a6884f66e9f27b2f53d8313) (br 162 (k 6 11 0x46d354a53319283966136a7d24d14e88329d376355a344972745793a91366db2f25f591a227cbb2de924c89926c83d2d615a89194b71615b33d27a1229d5353d5a89d2455e95) (k 7 15 0x5d45ada53953d495b4d90b5ba8afb4aa29564456b1ab6cbc8d89b4e95a14ead6cc4c9c85397655986aca9e6b30a9a975132aa46a55b22663fce55e4ad2f1ae2653e5ddd58d226a5b1a524a744d37395a8af095c5a5eb7a526f34a28b22aa96495a3699d2c2ca92c289d979495b4d689e35833d))) (k 8 13 0x5757d25355284619b3315246793a53a664c5b31309553692c28bb5355d98ac3750ad67976618ad6ca672f0d76797661929ae8ad6ccf44482a6529e96aad618d713d61ab5764f53155465214b5608b2b1a94ae53d167438a98983d97889aa4c12d67aad678a34f4b509923c9756b3c89688ad12f56b3cbb25ea5a2651db442a24328e244cf415265215452725cad48b56b449e912c14e8b94f4710b95a582ad13a44b454b2d)))))
(br 108 (br 102 (k 7 14 0x15a3ecb5855b4c516a5298a2b4b33d02c88aad9698a3141bd4bb8ab4529667b170ad8bd745b62ec2ac29ea633522e479366d05793a52b148f8ba040ff46c9d3567a26a629bcfd2b2da4fccf46ec298cd55aa923619241a8f3d315319a93d3153118a98c6c8da633f95a2e95) (br 106 (k 7 13 0x25e5f93e8faec8f8a5cbd1396cd451862a6e9ea632d58d762fd613153d4e6971725ab192da5cac5498a2b55b5d4c59ea6a2578b15d753162baeb551465fcc456aea54cf45fa5e9eb165a4acfc15b6d2e53d9a92a2e53154931315792b69b9773d0f24aaf29ed8d479f83ccb4aeaa29ccf657331315b55a4e8a8a732b45c952a67a45ca94d68a45ca94d65b1b) (br 98 (k 7 15 0x1fe9b94f3d2664a52d5569652eea9ecd42ad1b9f8e6bf11b4f66a9527a4f67ea6aaa1124a4ab568a64bcce4c8f68724699afd13968abccd2d0e6579ee6ab312a5fa5e68d6d4dd1b2ecbbd2d3f63440ae3399e94b2fcb396cac2ed4b9e846d57c2ae33d9c8a54fc52c6e6a4bcbf14b2eee33d1134b94a44cbf59db49e97e89e165b17) (br 150 (k 7 15 0x9f45c7b23cd74ac2e67e8b94b95cc46512b45e62711354aca95cd544acfa32cf49e97e161a2aaab91944da7552458bb33d66194646e236952caabac2a6275296b51765ca962e08ba59ac5493e59afe560824bd84b52ec15e5db093eb9227855566aad) (k 5 11 0x14b44d2f98ab5612753d0ca5352a2567b33554aab0b39))))) (br 102 (br 153 (k 7 13 0x324509065698a33d2a255355f8c5254dd293353b84ca929ccf4679bb3540cac26aa6ce54762a561855a28ebf32cea8f84cabca332cad4eb44578de3453a8f8a12b59e142b69a29c9466aa90c52c8d24c85a9aa98a8ead24456cad5227e46d9ea93166a127595a430ad2c5275a32d) (k 8 15 0x5489557935619965b15e6596e4928c68d14274b730e562b49d688d14d49d548b726cbf3ac7c2d4911268b9589c95a64cf4d52733515b458b8a116aad5142b4a33554b3c58e9226afe419ba544dd1a5494a84cd65490db392d459e72a4d15a21452d6725dcc195cf4dd8b94722e68ce66ac50dd314dacf8dd5a9225445b68a5196a95aaf3d574d54d4dd27a9aa2e2ebb0e2988b23f9225a8f2314dd348b5074854c93fb4856ab35b54531059574819cab33d256204779cb1227ab1966b2c58ba6a4f46267b911645196a48a569ad848bcc55207f514b22493f1fd454cad234b14165632b48357a96519965fc2da32d)) (k 7 12 0x6296b3d12a2dcd718aaf2adba6a8792fe5b2b25a2733d3552d6289d315bb172a451460cf5aa2fc5acf4d54d58a5b462d852b2a2b6a56abcf5319693d52dba5853d4ad352628ba7aa2b544ad5a5a92b62a6b2d25651d174d67ac1aeadd4585cb5418c73438b59e8c12d57ec54f85aa56ad27a96cd49d2944f55aa492d5cb5552bb))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2.main
