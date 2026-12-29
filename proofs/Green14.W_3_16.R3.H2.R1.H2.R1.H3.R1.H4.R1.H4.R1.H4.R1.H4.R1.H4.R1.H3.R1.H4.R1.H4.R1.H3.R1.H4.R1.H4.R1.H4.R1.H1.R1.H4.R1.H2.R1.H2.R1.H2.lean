import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.R1.H2.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2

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
    ClosedState 116 238 (0x100040084000000000000000000000000000, 0x2080493c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x20000000040084000000000000000000000000000, 0x82490493c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x100000000040084000000000000000000000000000, 0x2082490493c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x800000000040084000000000000000000000000000, 0x12082490493c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x20000000000040084000000000000000000000000000, 0x492082490493c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x40084000000000000000000000000000, 0x12492082490493c760000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 145
(br 109
(br 93 (k 7 14 0x93d3d2f1fc4c54a578a52bc95304a984922bf084a0d430ed7e5f058a94ad27d7e6b0b15295a4f9dc27d2252a5e1ed7f46d2f50d7e66cdc294cd84a52224a3245922bd52a717b49c84e9cf649e864246f51a5eb3) (br 98 (k 6 12 0x2668b1fd1e39a36b108b47a369904d9965fc9d1629cbf8194728f27294cd9f8f22fca78daa42dd9ac104c9026aa0c9f5496e52982c7) (br 83 (k 6 12 0x97b0d31424d5057425464cd169f822ca3589323f9868f81821d1f6f4fcb3cbe36cd1152559a46e12a9091485116482a51e51b2562445664a51b61898c6d295f85293288b25aaaf) (k 7 15 0x26c4d952af33428d92598a68ea8ba95965f840e9ea1a3c9b618a50409d596a348865a8659b0d8211ec909e81a4e649d45fa8644ce49f0c947a369116e48a6d5e0452a51e3ea62a1d15855d45509e1ca832506dba9d59ab11962fd374bd1e0ea48cdcfa28264c9cc3bc8adced592fece30c61ac56715))))
(br 144
(br 106 (k 7 14 0x45c4693a1a4a6d6552388f2af2b2b13044d96260c9c4d90260cc43068e8a9f4504611fc939e93a6294d1a517588f233c5145d0227b3b49d1764a9467aa2bea7a53e9a8bae4acaa2a699e0b95d99e8dd368f09) (br 100 (k 7 12 0x2c56d392daccd3d0a8a959e545765c559998b35b46918693a94b99edd499a7a14edccf4dc9135152e5499a7aa8e144cd3d27b855d93a851be4eca0d3ea249c5cd3585a389bd64acd7541999272e67ac50a737d5e2e7415fd4f4f56d5664e31d9a31d8715) (br 160 (k 5 11 0xa52741773d51d792754a2eaa6a958a8aaa461a12c104ee7b6327b7f14f52dc6ea6a5593362ab1) (br 166 (k 6 9 0x13d545472dea99728db1451d3a51d622e58a2eca322ea907253ac67a2e4b1a8a9427aa8dd48db15627514a214b12570a546ea8d) (br 88 (k 7 15 0x2a2a5694c551cb0aa715059e669eaa2a52629eaa275ba96fc28b732d8a30d3b3362b71098dc6eac2a7a1737151d3d629592049d4de2bad2b3a12c24ea36ace242b2cf0b48752951ba8ea2cd674de2b7d) (k 3 5 0x1472e4a3a74c537351))))))
(br 129
(br 95 (br 141 (k 5 8 0x4c5514953d2624c6af414fc2ee7a92a7f671454c6824ca9b37) (k 7 15 0x167672e24dd33648ff515279cd6c2c4a7ad9715654d5051147853d59b8b0a2292ac33fd3a398255869d1b253bfed6255aa8b06d2a4954893f505712a5921537f62d4f4f9711626a9b4a99ca6c6a88b274ad354c1ab8c71f857acd31338b949d46bb)) (br 155 (k 6 13 0x11ec515ac1324a395a4f9b227d7262a72237675e4c564a9c629aa335925cb7c8a9b262b1c5c8fe4f85798b5d235361eca353aec568a7d5ca35d85da8d592c5922ed674f672b3) (br 89 (k 7 13 0xb1d6cb18cf23cafadc9c49d77adbfc65c470c1ad9368f29d62acd5cb5cfc5693e64ac78b05cac2cf2c656abd3f9d95958d865be620b1649aa63c553d315ff6702e49b5889e438cf51a4462a7ee22bc5895f715d8ae952a35649da8299dc4a2a7e99a763fee2b16497160d274c4ad9165dad73d1373f59ec74f) (br 167 (k 7 10 0x4c5451473258b5b1fe8b18a32547b3a633b1722799a51aec628c559d319d8c5ad833a4f169b182639464c56351c8b95260ab49f45863a0cad244f62b4c730d3616199987ab957a8dc44cee2a3d9e768f) (k 7 15 0x8f18a64abca3077204951befe2b4997fb0c62b1e57aecc7aeeb7864b148f7f9634f62e3fef22e47f17262a3c9c91bb1bfc51b762b26b4eed68dcfcab9164d976b5e3c9d916cfb38dba8e5d9ac7fa6c8d8c94e5fe33eaea3a2f5bd78a3cc5790ff3daae4c63767d18cf37cff1314e5fe67d9f2e535474f53928eaccc57913958d3a7f939ab93b17cff1ac7330c8b47a3767bf9575bcff45c7fd9ee6a7)))))
(br 139
(br 101 (k 5 11 0x33c9c9299faae8b24e849866099b3313b4cd27529224da1266aec4cd222c4c96199a84b7cc7) (k 8 15 0x1674f457ac456c9ed3ef23358a4254fb385cb049d2bd09a1afc5797e6b24e3d89e3f9be770b5afeb61d8d6a1cdc1fefe998d52b6ae56c831acf655e86a727e15ebb2b258d8d39a289521cb128b3d9d843b24a52b76327b39938bb29cd933e122ec5dd9cb15cacc50d7e3b89cd15092e5669324e1cd635798e4f4b39663f27653e8a9ca535713aae95e84d0c53e86675da6c9da7e29e662cc45afd7b29c9b4eec656ca2ca4a2cf45f94f3356856d7e59a2d3b26d9231cb34ee7213663d0c7729d76c3))
(br 99
(br 159
(br 101 (k 2 3 0xc144509) (k 5 15 0x19e49acca18fa02f64ae2cf2749358d3959a8e62a6ca1b0d1b067b25673b))
(br 179 (k 6 12 0x495092b422d5b4ed1b948cd8a9371dcbf6c99ea319e8a98a6c95ab189d916cf64acc28d9e4fa9e4948da7658eeaa584a6229452b259a2b32517552c2572bb1b2a38fe67976c3) (br 184 (k 6 11 0x11e5d66262a6c4275ecb95da78be574c547d0c17664a9aa1d769eab94362c92dec7b24a98aee5eb32365db2ec5898a235da7afccb) (br 189 (k 6 11 0x4dca197e9bd1ca6ce5630bb58d3959af2628bb51d39a18ffc5897acd43b9884aeb41545613066f5d) (br 194 (k 4 8 0xb1a73510b1d654d4a6a35d129aed8511) (br 199 (k 5 10 0x1630cd4f43ecbd363b8a52e5095faec3651533d929c8c92e576b328659b0c4255243982cb) (br 204 (k 5 8 0x4249f3176351c9491a32529409639898288d74ad99739) (k 7 15 0x14758c9c93284aa45d8cfa3a5417ed924ccf4554619eb3459861474e59ea319ec34d82b5375b4dd4330e360a294993515053128264a5281445762a511305975d27a55e8e16144736bb252a6a234714aba8aa9492992a2ac9ae91535673ad0c332e8e204a964888b36bb19ac91766199747ae8cb4ee73a3))))))))
(br 89 (br 159 (br 101 (k 4 6 0x146ff424c3272b1adf271fe61a12df) (br 157 (k 5 9 0x51563534a8e0c4556baca72aba9b670b94a59e5b98a618cf2dcc3568a921d934f) (k 6 15 0x429b257b248497eacacf71213390af3fd2729e5fae62b146438fc9399d572dd7b649093fd7bb89335ed7359ca7b19279ca2c4e47358d5e162c9354bf1ac64ae29cb3d4603f55d929cb3d169b))) (k 7 15 0x212a2adebb22d57177331454c59e274a94c945a6ce42ee43dbd4fad93665857d3d1632d2f2bcaca636f5d9febd96b22ccb2eeaf7114f63d8749d2f55d7627b4f3fd96178bb32d2632cb7b794fcb8939fe8b26f162eecf63)) (k 6 11 0x2fc8e3ea6c2e29b24d9256a8f1b01654ea3b3cec9f21299927424849bf8b3587f304cd49d1b0ff58b7d8a2a4cf4a495a1b2cc3)))))))
(br 129
(br 163
(br 107
(k 7 15 0x8ab349d2a4d93545793a678a98a9b2455615149d14666a428aaa54e36c7fb355ac913a649051e4cd6c8b8a0491175314f52133552236c94f4cd1e4a957b1428cf6265339d8a78d896d3d335ad1b459262ba998fb15315b6c10af609b22048d28d52bb16b46eba1ec4b16d6b24cbba7853a8c934c8b3cec932ee66b928a29ccf2eece8a8a3304bbac8c19e8bb6da42c3)
(br 155
(br 59 (k 5 10 0xc728a7fd741fdfe4fa9c2ecdb6bcfa9898a47d3c7fa628dd045191f33) (br 71 (k 5 11 0x56a9c914541ca7ab10af5895248b14d9354a7a767f8a79d45919cad57b04aea9e99ae4629b2c7) (br 53 (k 5 9 0xada36a71fe98d04b91fea2ab35d28aad9162a24eb7e9b22e7655b7d33) (br 47 (k 5 9 0x1731fd435fc3f14c57a771b37c19d1b629bea0af24ee862ee629b) (br 41 (k 3 4 0x13131cb913ba1a62a7) (k 7 15 0x1ec9da8cdf2e66f98bbb46c519be8dd6c6dac6579769dd0c639760fc670c95398e57b7d1b628cd3fef219256b7d5d506ce334ff1ab3ba18578dac5364c72e4bb98a6c1b2c550d316fa9ea08c23791b172569929b36cab4f54e2f17650d3b3fd3153d363b0de46eb62ec762e4c92ed3ba18b1132c53653d3546fa9e6aae4c92ed3647))))))
(br 161
(br 83
(k 5 10 0x36c5da5a60aac52a742760a52ae4988ab66e649994d98d843065a14ac94f5059c99aff2771b)
(br 77
(k 5 7 0x15e5d9b74f26296b7c64d0453d5d3349137d8a99)
(br 53
(k 4 8 0x266fe47c9d3118aff5dd3b)
(br 47 (k 5 10 0x11b4ecc736c4c4ff5587faaed62d93d414cd5da369d9b683) (br 41 (k 4 4 0x4ed1b18a99b6c57a76bb) (br 35 (k 3 5 0xcd3fcaf23cdf) (br 29 (k 4 6 0x1313fd274ec5da766dd3c8da76559b68f) (br 23 (k 3 5 0x5046dd3d331bcdf) (br 17 (k 4 7 0x46c419ec6f8df314cf47aac99b6cbb) (br 71 (k 4 9 0x57a4e99aad5b46d3b53cdb) (k 5 15 0x2bcf648ad69d9fe258b6309b74f19e99504a7cccdf)))))))))))
(br 167 (k 7 13 0x23c446733d0acb6d1f312ce989695bd2d0b990a5ab397198a0c584c390a925356d1f3b0b0a0cc39d9162e629a3db6445773315b3d917270db98a7a9c8c51f42cf4d4f6deb0c8490aa32d2b2a6a0b319d862abcc336c51aee4e9b) (br 185 (k 4 6 0x13e9c8c35dd3199a42a7) (br 191 (k 5 14 0xc337d5d09ca7e44ab6bdadf6b654c32fba361e7627690d9e36a7) (k 7 15 0xc337d8a471dc8dd9d311614e6628d8b5adf3b2d7334fdcf64c4ed3f226d63f13a7f972a31626799a26c7b20d7255b7c5165a5ad6f9da7f1bb3a9c8793b4197b59539358c35e51b49d5d506b68f2d65da665acff9d93b8d92d46eb797)))))))
(br 160
(br 107 (k 8 15 0x40abac10a319d574989d56489336d6bd9b69d94e102a9305773314546d921455994e8d986a32fccd4c843d94d554b3c5393a27466b3d32334810aac0ab266b05120675d97e66a94850db28d7660b55533d0914c55951ace6da429eac65149da725fbfc6da773717f1b6495d4860a13aacb04896a8cf26e8db24acb55531514a8aa0a2945197ec92c882ace9eb04c32eca5146c94082154643b2410ac92ed469ea0552ae888cdd274c6c64c505b8a72d9) (br 156 (k 6 11 0x26e2bd5d99d1499b0c1931515d5fb64d59bbfc5991e4d97ea7c9c5d8b89536709754ac5055994e45551a7a433b127b2abb43) (br 177 (k 7 15 0x57c9d9056655da88a9abc6d9aa64bfccd8a888b353b3fdb23367b370611dd4f54cc130cbb4ed1b8a9ab1dd53514a5445b253d1554d1b9ecc46a8cd30cc13567a4ecc38ac84b78fe50d3130d762f3055953d60db327) (k 7 13 0x2c4cf30c6c99e9120a609b288962cd154656b622b99a7abb3119ab290a59551929aa2ce2abc93b26e90a768dc5466a4e9dccc4098e8db3f52c90cd9ba2e99a3693857ceca797e999365667a6cc9cae92a58b34a7cc4c3c6aec1cd652d6b29b29eaa34356e762a2bca2a2067b21242ad9b31722aadaa33fa788d8c92fd1b8aa7b257f82067e99a371529f75266a1c166371))))
(br 157
(br 155
(k 6 12 0x159324595b2add84b2b12acac3ad48452515485c56b95a485920bb6291e2edae98a6c6b91e9894d8bbfd3c16365629b29ea43170c51476f1dd631665ca9d3e568d931592df)
(br 107 (k 7 14 0xa2ae26da046198a6da4551152488af334c122498a4acf2c64eb1533590a5549824f5514cd3428d59b29214e4a4c6d458a94f30ea22047522515040dd5674855951a76665bc7fa8c92dd4cd6c98ac9117103ad615216088127b49485723153305116649724c93d2cc33d666095e5ca8c51aecdb1545dace6b133b59993333e2ed5) (br 161 (k 6 12 0x10f225392eca69aaacb3ca6a0ad90b32ad7536d592730562975415b2157baac457d9d5967d943054eb8ac653c9b29d764c61e4155b3d14943d77b59714e69e334c70d619b14d9325bf51) (br 167 (k 8 15 0x24a9c8f661df4579463decc518cf22c7b4fa1f593fc62a66db18a534a53fd22568af2aea55d9332a52d22b21648aca7b334c61e5f5613fe72b31866d90f2ecc93fd665f1866d882992b916bb8a1e9ca94ff30d667710f4e50532572578b9354c94e54a7f84e59ea5334c72bc4fa1f593fcdb47a0c36cb34f95a9c9150af58a9a6a94a87992c5366de43cad4e4c9166988beb643d392b8b359cc54c5769b14a6d8c9484c14e8b1414a5242c95c9652544e6ce5998ac953505b09315452d4e5fea7) (br 89 (br 79 (k 0 0 0x0) (br 197 (k 4 9 0x5355b59522bddc45ad57b3b24578bebb1bf0f) (br 203 (k 5 12 0x2c2d39476749c61a2ecf2aeb3dbc5ada7b3d7ca2abeab97caca3c8baca9cc3cff) (k 7 15 0x58c15e4741666939712b51f9130aa4ae253d943161e5d4e4644a5b8cc4a694ab09feb297d35545584ff9c95a2436b266679b2a318290a675764917b184e972af5dd9c478af30d4e19e52a7e7fce4ad133518cfb58c1abb249cd8ecfbb1715892a82a7a2b44cd463daaec958cafaeecfaf34e43ccf3b882d857d1df5e5386fdf4d5586ce56d3d29dffa3)))) (k 7 14 0xdf0c72bd8a5dc5c3fdc123cc520562b0ae3254c4565054b41b5945d2e3254e4ff628b94e48f3fe6212258982b0a4231736c929a529923a8a53277a55eca56dc4a29ff3922a9ed8c578bebbb3864cb5394c4324c12b6ca4b539ad855dbda356d9e28ac9594a2d65058aa7a2bc5f5dd9efea7))))))
(br 127 (br 138 (k 5 9 0x9fb24d54151b4c456d53829ab3713935cd53266e8dd949f992a4a8b59) (k 7 15 0xc3495314dc37e6e87a36303434de4a494c393d940ab58d6505a195360d5996a369f8932b7630df58b24d79b8bf30d4f5b6725366221e9fa6296d64a7d954d53d4453532ac8e288a6227502445312054e444a744862aa73154887a4e8db0c5693e4593919c9f54afc9ba22cd58cf4a895357d4d3267e14f459bf8b5ed5b2ae6e87a36444a554c62dc4b198a4ed9)) (br 130 (k 8 15 0x13d1b74f28aa7d0ca89af3f28a3655b2ecad4559a564cd53d7222ac1316bd976d92e4996bcdcafa9b1b2de5399e5bd65545434de9e4dd1bc08aecdeb3251515666e9ca2f211395157eaf8fe50d5353d4d56cb0a43394fd8a50d634fd4515b156c64ea7f396c866d766bd0ca1a9eadce53f6796556430d764e9b2c114a92ac67b270af17c9eaa6d4c9d4530d7614359d5b5c987591166dd3ee255d532b66dd3c58d1673332c65d9ae53cc34cea62675350cb1b894353cd7584a19af53b593d5645cdc62227b274de9b31) (br 136 (br 152 (k 6 10 0x656ba364b1264b22c4994a93d65495da902a51024ab6a3674acab1a5ad599e8b1a569ac52e2aca7a9b9375c69b75) (br 147 (k 5 13 0x1394dd775b28662a7462ac49fa72cf0a7a86bf1e4dbb2aa643cd7acac2ae99136e7333272d9) (br 102 (k 5 7 0x15345ca7d3456f0a4ad65492b2ba94a53d8a4accd1b) (k 7 15 0x4cd3717258e6e1766ddc46dc3e66172d59cd3c5da2e6c88f55caca7b6b12c4596d9b5ec5398adb0c1519b6bb99a361733333cc52ecc1968b935672d713da7aa29f85db5c5cac2a9d3cab9994f9ca36c3)))) (k 7 12 0x1b681244909221ae810c561525b8a4499b053359139938a9575c15868a4f5254de9e5fcab94f0f2b763ac94f27a9fa66cdb8ac49086dc9d59514c33356226eb15c425cb19e923215295b4f5334d13f4b4c9a866fcdeb649db2214c52b345286a9e545c99b7199b244855ea1a7e9b8b936e72324bf1dc8f26e4eb182bd16596ce87ac561a28629665f9833d152bb1773333daed5)))))))
(br 141
(br 99 (br 101 (k 4 8 0x19a5297656a12a9444c1) (k 7 15 0x4e99ea343c7b31487a4cdb126254a34853a495b236d0f6282fd7c6f43d76830bb419ac5055d5e4fa324ad43d1e2ed0f628bb43e625d4cd28f3d27ab2dc55d4fe86908c54c4948bab286ec3a4343b984ba1254a74d93151525ebbb3a6c224d9518a613260912ab2a4b91b2a336cb1dc506274d945484a4cdb648db5694122c49931a1c25255dafc2fd4324cdb64ac61b6b3a4aaea8d43569674855d11d7737)) (br 109 (br 95 (k 6 12 0x4c4ad2dcd742414e663fd314252662da350d67618d739abc0628314c7322d336288d4489151d434cd6253aa4a39ae4cd254be1251d634dc84a4b4354e4e26e7311e62bb) (br 101 (k 6 12 0x5694ac92ac4c6ba8aa4eb1116314896b8de31522146d72454e35e6622c931273352aa50914e11e50dfe9fd1cad43d622e2b15352288a12cd0ab949412a4ab8a898c5565495622c4872ad8ac1) (k 8 15 0x2c4d5324af08f58b0cafaceb7913331ac55992c528e93927c7ade37aec57946619764ecb7cccc3d198364c97a776330d064ccd627aa8a8ec2b34d50a3a5dfe4a6be9fb0cc52be57e8eb7aee8620d9358cc31ac6a986629764a521af93b5de8e9fd0efe2b48b2bc518afa1b24d5314b725ebbb9a9c23ca7b19475fc6f4fe8a514669aa5da9d5e18aa1a43414967698a4f370d5609526499a4a4c0a12a6b544fe77452b42b4792a4c648946af2ac4fd2f51adcc353829d52c912f1fd465495ec12ac29d3354adcc38a8615562c96e53a641cd3245a664bcff23d5621c9953aa41cd334c9021fc8b5b922c162887a8caf15e971aa3491a4cda752aa43991a348ea8291252a451120a66c2576d7))) (br 144 (k 7 15 0x15317b9da63431dc950d549682829415252d4dd314ed162c6c3335315c5094ad44a8de4649aa6b96f5ad4955d5f4ed5d5b682a98952fe5e5c4b930d3b82ccc2866babd6fb3a6e57430234aa4c16b98666a1357a0cf46aa0aa08cf0b4ced4e84d9c67e5d8b109a1dfc9dcdcbf1925c98228d52d7bd8a54942bb3750d67849ae9dc14b12874d1aec9449432673b30cb1b5d9747) (k 8 15 0x325290bb5f9378b13ba0a6684b3a8f0ff4ee82b5a66c503f2cac5454d5a093b4b52fb5a124ed294be66d7175a0a664ce13431aeb994d57d5b4dd46a189b4986ba8f414cd096586aa9aa1b5d573f10947b3a29440b55ae42686262cb2fcb9a66d750e7f712e6a1864a9aa72e298b64892c5465582ee7682ccc8aa643554d51dac9ec2440ac220561b5a129b266aba4d9c82a9a3feca94893a12b6d04b6b0561b7945424a2415722aca0a0aa6e4499a7a949cc56a1e890d7a0a8ea6a86cb9fd74a0ad635ccb56e66252a3a669eb5cbf2635b50e7f53))))
(br 127
(br 97 (k 5 11 0x16629d539fabc8b25ca318a6bc3cadc9c56ca7304af9faa62533f315276dd0c364b3a1a2ac7) (br 109 (br 83 (k 5 10 0x4e59b4358c66a769722c2528aaa59256962324b16a8b12b59aa30b1445926a97eaf) (k 7 15 0x56d4314713f51d976f15d464b85768e9fa534356d53938cb56e1e24eb18e6bf57ac41564b9aab131d064d8b143d966b9fc305479f98e32c9b2ce1e9baa69305fd4e5e196419675b35d679fa4e9b9474dee624e87d4ed6167372fccb1675b5aec6264b1a4e63d05259dc54a1883b18e619693aa4ab3052f3f8a1a9eadcfd2e29ea930525878b1aa4a527cc143d8ec5)) (k 6 12 0xc5152629aea3b173f27f4356c9f92737cb7929b9b173f9d8a1cfee211e9121eb6b315b9fd743167e939274f4c59dd4c9daba6f98288a12c7)))
(br 135
(br 109 (k 8 15 0x324c130e669313b305864959a57922b1186c50b12dcc722a48b16b6314915b5159da6c629264ed7649caf23c5dced3117709ad8425aa94d6f464cd2945d2f2135bcb862d6cadaef163144a5463daec3db4e47a4e9e25ebb31515b3acc888a29aab19d892b353b9493b8a9611628aced174454508b58a2e49a12d50c166ca666cb1aa2ccc12a43047228b7332922d1859953292469f3349899aa4b7629112954d585175144091220553295d8a4ca62a26661c545bb14a694a48aee76d7) (br 101 (k 7 11 0x25333535112c26aaba94a9ab324a9ca7a12b591ab3d24e61ac4cd999275dc9ec24cd26d4fadc5c152a5ac92a9ea526684e98aa92545293661ac5753367e14b59304d53242a54a4d986b1133a29ab3d3362f3b182c7) (k 8 15 0x12f2a32913d2735b53d66459af5310959936459bec714f59859c9c9b29d39a19af171438baa6a788b6b845b3cb7354c10d554e229dcf4ad8c1939ae544c8aca9cd6d972929fdce7659d5d45d772f0c1264d957a1248a549da4e98972b159894894d6cd753ea6458c89afb2a735b1628ad3c52a53499dacc304d733e7645cfd47332662dd1725e8b9ec8a99e27a97d253f54ee62b29ea5f492c72e1629eccca7a7ced661b299a04526764dacd3fa1867a5e47a9eb3136c589b679479d89b5dd0d8ec3)))
(br 151
(k 8 15 0x15331d2118235d3753d436794f50cd76c860c9d572868953eb62e2b354d439ec5ca18d71926baa74359943909290d793a42b1a7e6fa044950647b1cb31656298e2e365678d7325b29ecee2ec31394945d911305922ed3b6ba73492eab1d756615d5654959dcd8b2fc1577dacd0d4f909671926b2765b2fcd750c9d9ec64d6c4ed3958ece2e56359d7e1ab3b334bf539273368635444a72a56baec5da4c538812a5ae1bf632b53935d66ab1029496323e864ecc12edae5f8a99af3b2c664d6d66122ab54d292b4bb4ab0e2f330a196661aeeb69e943334d7948c53046bab76f664d519b299989898b5b18e94863922c54dd0c3145692343091a1b277f558e62ecc16a98ebf17654e9e9cacc529aa224d5948a92ecb713354aad8a8ab5e4edb)
(br 153
(br 139 (br 101 (k 6 11 0x28a84b2437d92c327684986a533463612a2a765299abb0e64b97650cc5a86bb849092c5862ad294259b7127666909336864266f390576426d95aa94583c9b6a9399216087366976d7) (br 109 (k 6 13 0x12653abc4995253afcb32c457b546ba7693b1494b0c9728a94a862bc739b8ab51529315aecd192315aec12ceada6ea193713c77c78a7af8d73f893d0d7ebb) (br 97 (k 6 11 0x25477276cd95a64a722b539559711749fd8cc9adacc5588bbd97158c59b26b6bf0bb2ac7b4a8d62f91e2ac7b5f9632b4c94e5674311ea1976d7) (br 85 (k 5 10 0x2a686bf59c7717f374eca70a6d3a8633b5c84972529aeb3) (br 73 (k 4 8 0x1092e4d756c5c95e66a8625943399aebb) (k 7 15 0x1454252735c33eb26148167ccf5ad5725c5cb7ece6bcec424a5569935b2c6588952c55e0853171ab8d6450d7e90963635c8b1ab6b320ca72b6bf0e6b1d9cb18eb4384877668a18ea6693ebf1dc3aad6adace4e1be6796b55ccf37eceb39d921335aebb17e58caf9b96b19dae0796797f0928aaf4ecadc9c5fa4233b5d668b)))))) (br 144 (k 7 11 0x1966d94355d6465b5456686ce8589835d64d8a27ab18a863d56c18bccdebf63ba8a9304b14553d6ad0458e86a793753ea615f5bec7375cd43a08a0d0c8f53ccba394f54ca9d74b950673052a62c6cdd6547b986da7caca729ea835f33ca9e2daf3b) (k 7 15 0x954ec9da52cb1aa58e829e8d63c9414a97e5ecbb2c633daf3bac8952fe22564952fe529c85faeaacb5d4f56c82a76a0ce6a631ebbd051114fb1ab69cd4ebab3059a7d8f1676f1bc5dabe6e2cd0551e9e2bd4fa182ee86c996eab354a7ad6c996e735f9414153b4a51565850531548a92449760b1494a768892284aec9bc55aedb)))
(br 109 (br 147 (br 138 (k 5 7 0x2629ba9329263471ae599414966e526b73b064d6e8f53) (br 98 (k 7 15 0xabb597e61d1d291625997eb7048a2d25a3986b7b2c2ece73720aa682c5524898f631aec11e52db2917506521f460a6525a398743147a98cbb18bf25cc72ee862a4bb599875b073bf858e9290d051754edeafa7f3b) (k 6 13 0x196ab354415656ba6e5f99645d4133686ada7650c955947535563290cda1a7624b4315f3b58cf42fe7f2bc9f1255598ebfa188b98743948cd9e88335d479d96f262a1943a9afd372ceb6bb))) (k 5 7 0x53d37495775b1aa9b98eb7a773d14357976a28bb669af29)) (br 97 (k 7 13 0x2053d1592c65258d294aa7a37d3f92a429cc5c6f95e2b690a7b39324d758e4eb327215992cf46ca7a66ca4558b26ca72cf939275db1c325666ba7e4f55390864e445d53c58a0b650a76494329d76b89af3d8bcec6fa424fd4319294b7e2ecb) (k 8 15 0x35c28cd750e8245a4a6facc4f566b799ea3947a19af2121292a422cd43a0af6c715b9cb36b191684d4c828ea6a94a35858ace4aacca9cdcd750d9e1628292ab329cd76c863a4eab9beb3157567166aa8b4354e7a166a9dbd7f166cf166df2aea9d3eb7171095493f42525a1894ced3d0c967ab68aa2294a7b495998e4feba50ca1a9b3d5e50512537e87472af15213639092528294d0d09a982ccd75da7e4b9be2c509b2b3ca991e2aec3aecc749cdf599af3d2e64785da4e63a948759d6c1aabb4fcc737c35c9e7a25cdf4f59e177274dd71ad85db34d794d0e2ecb))))))))))
  · exact (br 158
(br 144
(br 147
(k 6 10 0x204c92953a4793b63d0427cbcd1da55ab0b291c25dd415377e1934d177292ab41508c74a4b9668b4dfd575867717169356825a69b03)
(br 129
(br 156 (k 4 7 0x16b3334754ce11c3635b531) (br 204 (k 5 10 0x2d2cd02ed4266cd4b8b0aa8c469eb90a3d3d7381222a6db42e66ab4a9b31) (br 188 (k 5 11 0x59ccd2ae5be83631355c98ea9adea3abab4d3cb8a82b4db453e6b31) (br 84 (k 4 7 0x8d294e114d3854e57eaeb69353368369) (k 6 15 0x5b4cd35d3130498b8419e5dabe4e9633b284cd9a8296e2b55d5955549dcd5c253d631bf3b277c96a93345d8188ae42fd3ea39ae1365fa7d4735ed27929a9aa8289)))))
(br 145
(k 5 9 0x325294e44a4a93259a9cdb4a38db52d7652cbb85a2f4f176a3a73310c98da533b)
(br 141
(br 159 (k 4 9 0x15332428cc336dae84ddd6d4c555) (br 139 (k 5 10 0x424579873b07f2bf1e5399ebfb5c832aeb4a96bb21355) (br 179 (k 5 8 0x5a5092ec4255db4d1c64a125aa66a926a88a8e2d2d751cc94795dbfa045a986c7) (br 183 (k 5 9 0x13b4a57f325550a1849c2385412c670aa7af69555668db5867747) (br 187 (br 83 (k 3 5 0x55db77f5eccf) (k 5 15 0xa0af2b8a9aa9ac296d1d33c7a3ccf2af7f1ac4795e679869b)) (k 5 8 0x37f472c658d094b68f8f063aa747d79475cf1eaf2f6a98c663b3c9d8b6a629db6c84b1eaf7f))))))
(br 153 (k 5 8 0x2ae5c53553732b929a9ad845c9b6548a564b54c5b02325418499a709ab17) (k 7 15 0x13935c8499a6f98e6bb2c668d761aec2ee126b99adb1726097664864ca45dae69e2525cac29f98ecdb1863d8d3f52c9f93fb1a9652d771132451d8e519be5d8c7b1a974116b29849ab1cc60956bb28c6a95f63d8c54cfd4b708b92a45ce6470da50998947252b0d2db716133e978714fab92958696bb6bc2ca38cf639be31ec655cbb35e2f3b))))))
(br 145
(k 8 14 0x59d8f4b51cdf0cd51431cdfc3b4ab938652a8cfc5c57fb3992aa8bf49c93bfccf639559f894c9d3b515514c5b71b4e449d3fac9534fe72534d529a2e4d92bebaba8c78da973598c3c4c498b0d6b2d5592974f50446d764c5b285d758e2bc9cb84a7b1c57a7e7e2974f177594c5b71116193971a2a7e6e57927f59708c6c9c64ae24fcfcb2ab25956d5654fb8d154b948284a5649aa94d152737eb3ac359386722729fb849fd644a6974f888609b294aff2724eb6a771b2e2dbd2e8317)
(br 139
(br 156 (k 6 11 0x109172b2ab264a1270d146496270977566e2aed842edc2d51aa6496b70961386b327054d5ce1cfd2752db61566b95aa95c59729) (br 148 (k 7 15 0x2a52737c314d54d4e1508dfb38ea4d59a36ccddbb245854152f2ac29926ae343367e6fa3653e977115752d1bb386b36cb332ca5a9c53edca2dc54236d9abb316a795f3148349d969f17f33e365791b2be7e1b6c7ab3bd939271768dd2ca5cfca22cd0b5c93ed7) (k 8 15 0x49cc3155694eccd2c263aa75926a63841294c16aaa614a66c9d354ee36c90b3a7693ee579b0935282b2ad7274bed249c93927a2ac33b59ca2b3553acb8449d2f4cd4a2e9266494f9a85c99a6bcd443d7f9a9aead956c32ec4eec2a2c9cb38bb87cceb2d921e28b5f4fc5acc9508ea66d54a0f148d9738d16160542df99b9b19282ab30f9985756d0f09f508df9da1ebb176879ac4a976752367f0bb65a366da245cccc9990f35d868d992d99394d325592045d94e99b84938c963d065f090b93569e708d706bc3ccd5d95681986b92b270887a56136121235d026dc6cd5999593166accd4f4fe5f11)))
(br 147
(k 6 12 0x324e1a0a635d12f2853a4a4a5534ea9988335cbf5d831cb3a09c2acaeebb090db94a9a978ff619b21af298dcfc17e9faba20cbf5dc25b70517e505c25c8bf265b298c0c4e6070f)
(br 148 (br 151 (k 2 2 0x36d05) (br 141 (k 7 12 0x51cbf5bc262db2c8db368b7b0d874082ee9a9da8edb4a882a8f0930ea72d5536716a6596f1865ab0f6751db7712ae63caf2fdb631e8e51cdb4ed6754d4c212ff6b8c361c8498653b5db62a5923258f3f169b3b0e9faf6409b615cdb2bd6a20d3b2bc64b6c8131d8735) (k 7 15 0x51966c72bcdf12a548cbc8b62989c33f12ebfa9ec38b3a1ccd5daae28a324bb2ceae504dfa5d9d8e37c16260b3466b1eb93fee2566fe9f19a32d2e638cb31dbead2125c99a70b267e1775737c5fd9b3fa989f92e5da9d5727eb50c99fa9663b7e6b0b0cd314d7325b6598db27cb331d9658d5761461d4fb8ac664cfc9fb02abd4cabcd61711))) (br 151 (k 6 11 0x31c55532ac992db112176a72d57258d4f4c532266b929e98a8e99cc93151d3f556b22a2ad2edb30310330cbbac98b2ed5b4ee6264863a0659a6d332ed5b88c3c43d862770fa9a7e549b709) (br 141 (k 7 12 0xbc85896aa9989926c8cd324ab992e14c46c9c2ffa081cf7ad3af6d922623351114ece14c467a3d86444c12a5693856a192ff5dc9ad1e825355d5053b4fe12c70ff51d9219adca6466b262228e5dcee122b4a95a50998b6c96888d4d3b1533553662b4aa27084ed4f31545b24c5554ec6cae26baaaff1feb6d1e8303) (br 136 (br 154 (k 4 8 0x30c2860642e1e7f8de61ae41fe55a9e06d9) (k 8 15 0xdb197311052e240b1462ee5324155351cb55c967336b2654c5505b21feb19ae98a64c1224e114fb389229aa25aae65a29cb518a5acc4d2d7673031762ee622b65da8ea6cc60665c3c18e995e509879aa5c57f1aab0abf0f9fb0231cb9584d5b19093569658d4b21f5334aa5cfc989aedb131bca822656d2e7330396c2c8590b30ccb3361e53ce119ab38bb314acad5b517705b89674e6d6a6a833181896bfccd40db733)) (k 3 5 0x9cdc44fcc184a0765)))))))))
(br 95
(br 141 (k 6 12 0x62ace4f14159cc329c9f3528266e6b534fc91a6aa9a7f210a754a525d98a2ec5dc448d9994da8b6ca9a9a2ecd99a8ff49e82a8c0c36576c7) (br 129 (k 5 13 0x57a7e0391861653a64cf3c85aa6b0b29ca4956c52ed824e4bb58972315356cc4482a9a97a6b21) (br 147 (k 3 5 0x36c9fa931148d09) (br 127 (k 4 8 0x1334b44452d64d4763a670b056b1e1723) (k 6 15 0xdb54d354846389f31e7e6f85c95633aec84a9f4b4fc3856a6097284b1cdf908b13865a28ec714663cfe222ed7753d4731cdf91c2c354b927e429f9666da5a88ccd2f)))))
(br 86
(br 130 (k 5 10 0x30c67a8e99a5e7fc450942c2e6169da1297ca49fa1327) (br 136 (k 6 9 0x36cb14fd031635d4b4818c32ed6642cbb51c2648faeb658e31e5aa532a2655d3a879654c294a5ab5067de4b13c90ba48b15c91b42e5227db335) (br 132 (k 3 5 0x6cd754954c4fe8b29) (k 6 15 0x27ea998e6dd14b51be5acd494a822a4b13666a4a4b16d8c13658f1b266a28db31e36ff4b4a58ff51d8e6f8c736e37234bd270e12d6370327e2a5c22c4d91b30b51e6b0f))))
(br 77
(br 141 (k 5 9 0x366cf3526b534fc42ece9fc846caa3030cf59d769f9fec714d4453b638c79aa7f0f) (br 135 (k 6 10 0x6c8ea46d3462c445db8461997492c6579475465e9391196c0c56e22aca0a97aa33f0df6c911366164be8f35) (br 129 (k 5 9 0x4ca9ec531cbb18a9aa82d910562c84b1a7e37ca75745cd3e424465b0b1b327) (k 6 15 0x9ab7cc74f9355d9ae176a5ad42a522b6b7ca720b092c6a5d3c5854f426e2b1cfe424fce19692d29f6313ebfcfe230b4bc6da0a90c9c1715da73093fd8e549b690a6a2ecdb31e1723))))
(br 167
(br 32 (k 5 8 0x109217694e488ab29cb14ac932b4a72b118ed95449faa6a6a6b29) (br 50 (k 6 13 0x21e4450fa5b169dc0d2314e819be6785aa9c8f364cf5193340cd743d670b0acc861696a5299a5e93a1e81aec63a0ac3066c2d334be4296a469390b31622db) (br 14 (k 8 14 0x2ecc719e63a526c964618ec3661e5da5440d7640e7633cdf8590b6da0c6798e949b22ecdb4190b36cbb4a8c72ed424718e579864a50b59881aed0b36cb8ac63661eb34a8e24842ccb12befacaa0aa6c458a5f0b63d8cf8590b6da3c36d634cd1185a067fa1ed72167fa4687a12cb176858bb6d891a0693a7c85a5e93aed634e49ac3d6642d2330cdb2668596394accbe30c7b1535999f0b216db479113652f41529424ff0cf90a230b43dae53) (br 41 (br 135 (k 3 6 0x22296a77034d53f) (k 6 15 0x5d54d90a734736453622a3ccd514b4277596a9c25bcdf828a95669a19b79297591d66a40d3f36d4d4d622a295314eb1cfe530b4bc51e229d8b320d8d35d4785bfc36e2247a0a84c9c85a8f23)) (k 6 14 0x15331ca3c4482c9d29424576429a8672069737d1e2d6fa2b2a69bf214d53f6a93fa9a8a2a6db2c73f1af3594c2c32e2240cdf634d751e16ff0db37e16a3c8c8192d9f98f0f)))))
(br 50
(br 203
(br 176 (k 5 9 0xb3a36a9b1c82c0c3663688a5282ab335172ac9529ca13211414161294a22db) (br 107 (k 4 6 0x13f3540cdb2669da3697a4f21) (br 83 (k 4 8 0x4a4a9252b327d212225da1690a8a8dc0cdb) (k 7 15 0x217211bf0327cc730cdb1034e49f559866da3c1d5515d9b2171b62a457c850327cc736cc3418bc9098e4f9b63145e3b13e63a4223683819b6531114a51b55976499b66197c46cbb42cdf81a426d9ac445b252d2148e16a8a52b3))))
(br 221 (k 7 11 0xc54a4d91036c99e3fe17670c7399c29ca464ff1c5d9036c99e94a662ee165f18a948c785947679474e5b28f2464ed5b8790b315294f881d9c85a1e5f5d90fb1a72b311146e0646d2f4b527445b646e7e9a93342642d7) (br 230 (k 6 13 0xc310f6099a63c2c48d0f85aec4893284a23471597092254b3c88b1482d4454d116da7e9aca462aeaa2a6ad91094a55231b0b4ccc55449aca582889392a5c22a5b361) (br 185 (br 107 (k 4 8 0x42c9a9b71b43c85a37294bd2726684a4f21) (br 89 (k 4 10 0x999fe6dc44a5c2d512166dc8d2149c5dac729) (br 71 (k 4 7 0x49d0f46d0b48c63b6cc3) (k 7 15 0x4a50b33cd90a327ec62590937d5e9d9fe61d9c9da366da177f15246e422ad3e4850b3651146e0646d219f9b6a71632bd3b3fcc3b393f2370327cdb538ec8599e6c90b36efe364679b22f0b891a7d3f40cdb5394c31d764f91b818cf27e16619b61524fa06bb24cdb30d4e5f17f8198e4f9b613e6dde54d37d2142ece4853f177031769f36d4e6b)))) (k 7 14 0x304a54e4a9444e1364a0a666f987670af33e429f9398193e639866d97c2a5594166a4f91b818a94253348d1b909b6a72b25490b84a529c9c26ca3c919b29490b40d76939358789dc3d29b1a72b320646e7e4a5055666a6d90542642d7)))))
(br 203 (k 7 14 0x2ec85d8d0f247474e494a8e9c97c4d521599026d9ac81a4248db6a7206909b6d711b9a90b49d1b908acc45274851b818aca42831acb363893a7c53966b548db64d461c849f1bf03236c7186db186559b68f1565d98620e066d97c819b66b1fe97a5291a4e5dac64d61e9cacc97a5291a428d91b8189f6da9c42d215991b52e064f9292d49f6db5ee653) (br 41 (br 221 (k 7 15 0x5046cc24df4ccc328e94a6685dcc36ce148e8e42d094fac69ca1e8f17699a166790b33cd90894130d8a171b61b691d1ccf4a53327f0b4197c5597661929638bb6d8a927cc740cdb4791c9192236d3e9ca1e6b2c68793321f0b4a4be485232830b4a48eb326643e164468e2a49f6c93f4d652d7) (br 230 (k 7 14 0x11b42d3b36c559866da3c67986639b61721e6b1b6818ab4fd0333c9f30cc736d065f176b1a1e9cacc88a5290a468da9c85a0690a5e9390352d2136e3687b5c54a062ad3e335594858e4e5b633cc331c8e42cab30ca3a72db478914e50f358a927c8dc0c9cb6d4e48cbb58c82c3c70ce566216db40d35236a8c85af61) (k 8 15 0x8198e7327d2338539176819866d97c67976638c7619b64710336e8e40d274fac69ca1e8f1b64f9229ca1e6b2167fa465db36b19354161e4867258d0f47acc91a364e5b61b31146d39818b8ac6a3c2d2346e42a721636e364d61ed72364f9569d8ff859b640d2342cc336cbe4ecdb13e6dc2efe2364faacc340c85a36db478db35927485235452942c94dfc4fa4eb1a7287a3d6640cdb4246dc2c57e169fa5f214a440d769fac687c6d2353890abea5c2d294fc85bfd2f49c81a96908bb42db71b43daf73))) (k 5 10 0xc12c551087ac73230aa463890a84c13aaa30956482a9a9aca48195251d8ed924339)))))))))
  · exact (br 152
(br 141
(br 95 (k 7 13 0x1e46954529364e12529aa82174b54c94a4cccf26b2970aa470cfc4197656b1c31e168a98a5d8f22e29a91b15544c56095211a61cd5b25cc0c2b48d60872348f29494a2d4c7106c14c95284b6c70a9b21) (br 101 (k 6 11 0x296a94fc8aa16db31c4a5153155263a6d211671e494d2c53b35a95498e6da42771155491529ca96d98ead) (k 8 15 0x1725a90b4a5c2a912950535295b2536125c96a70b1c6c9c25dc0c45a7e818ff43c90a6ece58c4daed0fe6854e8c8b0bb42c9b54d9d3f163adc0cdb486e62cf0336c94aa5730eab556a9c2a5463c8812950366a5e314bb63d4d42db6908e112f33d565d946a94fc9fc0c2ee5299a2a85a12db484ee216db4fd034844555261a7e8191542d096da4277d48e11c2a90e6889c30348536111819526d91c8893294ad485b855ad7)))
(br 129
(br 144 (k 5 8 0x17e6ba9e5cc141aec550d34c11362767726dae5469ee1) (k 8 15 0x5347090b60935515b25358b272a32f4144d55d5357519f050d72ec21baa0a6115b42e6a828e6f24cc9998e0abbab04c78599e5dde4ea51c6b9365f973752ba1a4bf2e6eaa519ea3d571a56cadacc7fb52d71666ba6c669b697a0a54cff31e9b4f0b537cc74c88f15eff48afd8b11146a98a354e82468c754d4729e6bcecab9a810ea72cd826b98a5fbfc5fa8eab54cc78885d95735548a38c754d55acb42b8a64605699dcd5b315))
(br 133
(br 95 (k 7 15 0x26a611756369699a7e75684c50c72d36337e8ea9abea794fa5a7f2136426a6aa448735d8254a42265356cc54ac9c32d2a2b1a6658d339fca41d4d227ada2a52136c9f13f7341845d8c6cb2eade4d462da5bab55535cbb598a3b052da98b9aa4b336e6727) (br 167 (br 144 (k 2 3 0x18d4555d) (br 138 (k 5 8 0x4d553514d52b2d2a6aceca494a829ab650526b11) (br 136 (k 4 7 0x5f54d5d4a5354a5aeb351756d96636e9ac5) (k 6 15 0x54cb9355450c4b36b8af363a5aa227eccaa37fbe836ec74b4fe8ac68c5356ba4173a355634d69b29159171b1cd55d31545416530f)))) (k 8 14 0xb5384db0b563976b329c639526da0acb133b3a0ad704d4a96c9c35b4d90f1054d95b60eff4b49d33598a8a533f51d271dc94ccd96283274cdafa915a6397687abea9a769989da96e1acc4d927932778354eb610956a8cb360d531dd3365eeca5a668789b49d534ed47ad93b4ccb35fd4e49cbb29699a8e939b243d767724ead90649aa69da8e9b6be5c36c94acd6f35d21a59fe52eb6af911455213fe66a9837d966bc850f4468e58ca3a6b7560c60a12b1ab74b4864f73)))
(br 147 (k 6 15 0xcf17667c55214248489cc44ff4250f59a4333062ca5338895218a5aafcad4a46b9a49b252629e4812b6992a62a90a12db) (br 144 (k 0 0 0x0) (br 151 (k 3 5 0x639866dc3d11) (k 7 15 0x6a9b214e62acc53cad6095e9cb6e22968b6c554594a0b33129a5b2ca3c242ee527fa5a1fcc52ec16a61b055194894b062acba58be9872914f94b6e7ea3819a70ca596a930c33cc53fcad88a5a64da767652a6acc304a12a652a29fedb99c3c9a9b6628c4b3ab69524c9432936432d826cbfe2a1532982a133b)))))))
(br 101
(br 141 (k 7 12 0x276939417fa8a668cd26ac360ca452a52a08d76a9832108726ec652863a4363669ff1120aa69ae54d2188882b5e830928e2eece2b4bb5091e212a94845dc5daee11821c3331c252a8c609e4bf54887cecff49c939ff452a250a95b6294c338642c9) (k 8 15 0x182848e153d09908cd2c2d794a6b4b14f4fe2e8a8d794a6b0b0df908639bf218ba533b1711c2a299a84aec61cc19da8a70b245cd9e274cf23d169f976d730e33daeb9ce62e1ae61a1317968304bb6ba76a2c5ccd8accc30e96b98c19d8e1305399986bb24c1266e18593316a6fa670b909218a93b5654d2ca6bd0613271021ae61a05924a5334b515b885b4cd54ca53345542a8a7216a8bca49da66c33358242d3919b338894549d2d84c3c5c56194aa2a0a0a9aa727094184a2254d4b96a2aff))
(br 95
(br 129 (k 4 9 0x66a4ec1236b92a53924e6697254c8545182d9) (br 141 (br 107 (k 5 8 0x266a9987174fc84c84848bb7098290aa451582a8a4284a2229592db) (k 7 15 0x242a336d5324cc310551ac66daa66194ca39b6b7a7eab92661aa6b1a0c64976b8ac7730c951986999630a370a8a84aed472b4b3671b6909354cd1730d2136d9236cc75689330d5326a61d6d67a3a3c212a314d5324d8e9090949db66b24288992c5)) (k 7 13 0x24e619571aebb2acdb30c9caae7b23cdf99c5c9993393aa72f24eff06aaa6e12ea5a9c2a0c24d79097f37d2196a6a1c25ca8b4b4fe528a93f28f63179315166f96f73109384c9338f64796eb3116a34ce4f0b)))
(br 107
(br 133
(br 93 (k 6 12 0x14b51c81c9d1705a9750570a425ca1288b3cb9ad252d4744533455172789567d3c24ea9a967fbfa9e678f6abad75f0a9d3ca745d5d94a130f) (k 8 15 0x6dae659a662d8f3271525ca1288c3c5395a5b9566dc6c70a8288c0c4f96e5699e5c9fc90890aa5928889096684aa4ab4459e0815494a5b942c94851162a2c28250b2521384cf42552569562ad7259a5c142d54a6428893349d8b4a51b2ac9b708b74461212eb35cad42b443a9d16252a2a2d3e485355b9033d881a9e87d2d4745d334992746d0f4cc99a7c87aa699addb640d274cc4e9730f2d6a7d7c81a7d66c1))
(br 129
(k 7 15 0x7fcedb29fc6c4d505515b31543c28ba75ae2e87ccc2831b515b287c9d2d23682ae5391174ecff8da7e9c837926acc5d473fe5a5ae6669d7f0b52b59e609724198628d771b9391b82b8423d354e62ea3a371114a34abad4c9351dc2354c13869a46c5494260b5515a0a2321)
(br 141
(br 109 (k 6 14 0x7f8c141b662d4bb2a54628cbb29c7314e835cec6506a661ca44d58515e60912d5457024559aa294a62b2466a8eb6a768ba7f210c1266da335ff1104cd9682a2a0b09) (br 139 (k 6 11 0x56d679795e3faecada7ecda969d8c944706c3135c0b37b313bb7a5e60d41bf945d7983b3ab7532ce9faa6ad9355ad5356d675d957330e641890a236d6053b49d5773) (br 144 (k 4 8 0x5053b15d5bd67b1a7684d1d3f) (br 159 (k 4 8 0x51a9cb54248b2ac8325f33) (br 84 (br 77 (k 4 7 0xb52c2a0942c93645ab8509) (k 7 15 0x2124c94ea311a4a90e29cb5424995198c4256b59d463baf6d983ba8ee65ee678b087e3d4699aa6530eea984adcd7611876299cc4ca12538a742576830452e90e3fd0f33d468b16a2d5c2265b25ca12ab)) (k 3 4 0x186d919ac1252e1))))))
(br 109 (k 6 15 0xa7aba58ea6a5a7729253114e52d424a5a7eb5a7717087e9d3f5ae2e96a42a7ccc56d3b87cbcb1a661675b52d338ba42515414862a84c9c8aa0a88a12ff) (br 97 (k 4 8 0x22ab39da7f0f48443cbb0fcadcbe66bfc5cff) (br 127 (k 1 1 0x12d) (k 6 15 0x8accca5aa6173678be3f89357a7e670fcb994c6793e5daac1ab5ba0ae72f23e67172522a6a2a772f23c9da8e670f)))))))
(br 89
(br 179
(k 6 14 0x14594a428aa6a25e2f0b30c90a52b1cec444c91bf8d4e62e90a2b330c92ed399998737e772f0479bf174b4a2cbe66426170f0bb43d398ba2285a2a43e5a505114e643032169da2aff)
(br 173
(br 133 (k 4 8 0x12718284c3d115c5154b535) (br 129 (k 2 2 0x49d2d) (br 109 (k 3 4 0x10f2128ac9cff) (br 165 (k 0 0 0x0) (br 97 (k 3 4 0x267174e4ff) (br 127 (k 1 1 0x115) (k 5 15 0x4ed59145305093857721e47abe6717445392af354b5294549994d84a2b27)))))))
(br 191
(br 133 (k 5 8 0x84a9f274445c93f70a767fca5150b94257664c852d) (k 6 15 0x1ff3b08b33ca787a0a8aa2e819294d521455035ddcc486067fdac49cff9da7f6321e909ff5327f4b25e8aa2e90a4edb))
(br 197
(k 6 11 0x13336d2f49d0b40c93aec1bf17999119793593a530f22e7fa5e94dc56325290a2a42d923ff3645d15b8ac649d2d4ce1f4f)
(br 203
(k 6 15 0x1099dc9d5f55c87a5288cbcff45d6b52d5322e90a4f0314b8ba42db12987b36b8c2c5acff819453fd4b99aa654cff4bd299d99b2f70f5c6174f)
(br 209 (k 5 10 0x26c8aa52bb5ad4b54c3fe665dcecdb24f0b276664ff8184aae32954cff8592f49d0b3fd8b4f) (br 215 (k 6 9 0x4be1e7fa2eb5ccc8aa1290a5e25f0f58e4e7fcec8ba1e8aa5a909172ae4e3fe7703093d3d764fa7e42511878c164ae30b) (br 221 (br 167 (k 6 11 0x4cd9b52d6b54cdb31a64ae287c2cc1cec43d71859b643e777328290a22176b92bd82c51175dad6cda96a99b65c61779) (br 83 (k 4 6 0x12145cff4ecdb276bb9ff0b) (br 71 (k 4 9 0x8bdbc5733c43e76cdaf67fccd0322edb2e30b) (k 7 15 0x5f49d767fb37335ad6326694d2d5321e7fcecdb2129daee7f9293061ecdae30b0cf8790f5d9924a6e240ec649e724cd4b54d3b36cafc2cee2d66a9ff3352cdb54cb8c2ef21719b5ad4b999766d9274860627d5f3fe162f)))) (br 167 (k 6 12 0x43d2f3fd174ec97a969dc0c5d8c164ae287c2c8ba064a676486176d2669da063257143d7b8593b36d0b47f348197185dcc2c76b43e06a5aa66d90f5c61779282a8a42888af608a9365113046ac5) (k 7 15 0x45c325639da97273fd031fedb21eb8c2c49d4543cff99aa643d7648527819b6859dc4ce1e21f33939fe819b64a50f5c4b75ae1624ea2a1e7fcccbb24293c0cdb42cee26cbb5ad4b36d532be7fa4f0bbc85c4d976b5aa6a59173fe766d92755d5f3fe162f25e21f3b52e4e7f887dec9b22d4b8190f3fdb649d2185a3c4ce2e979b67f917486064ed5f3fe16a7))))))))))
(br 167 (k 7 15 0x1fe45a8b032530b36c58ca385a662e5453fe0640d3b619b76722e9ca4294a5ea112d516066d8b93fe16c51678ba5e7f8e1484d981888a42849529d24ca76d8db33e1612750c0c3253aa392653b6d0bc5890c0d0bbc890c0c64b6c90c2d8a9b0a5c5c61e8ea0a2e88c85394b5274be061398aa5a93c0d2199822cc387a5f292969da0717267216d86a98aa716a5cb3cb736e168f) (k 8 15 0x1274d51736d5330c88c0c4263693a6aa5a2e9d92745d86445398188ab2511425b68f1094a5274d6368b9175591b45d864d51785a066da8446cdb4ed064ed464ed0fb198681d9c30cdb648c95ca066ca7288b1460d1b42e2e43e066d8934ccab45cc325b0336d1e40cdb27687c5d2f22e55986859b681e2d4245cdb40d3962852d0f99c5d6313b94a2299a2a3850990a6a8bc2c19a5ca12a32ec9b54a424cd738bc6c3258d43d1b4e62e7f89799e57c5d299da7e90b0c102c95463682a2e85a725662246d1742d2d84b6c4cd0f4e62e4bd3958e2285a2a8da5a90c0ecea7)))))))
  · exact (br 152
(br 129
(br 144
(br 99 (k 2 3 0xbb314cf) (k 7 15 0x2fcd726a829c254ed216fb8971d4b1a42e8eb1386b226d4b36c8ad4c48e2d529ca3c2b2a54d505549c2652a62e2a3976b1386b2415352d35354a0448e6a828a3976b1ac942b493511f4d54a73611552d5c238562545474ee6a35d554d60ab9))
(br 136
(br 99 (k 4 9 0x60d6f1ed6b36c33a5abb33c5dc5547) (br 127 (k 6 12 0x59ac4a713351d0b539b64cd66c1053a16acccd1560b5c538a72c586d9216588876cae44b9825c9b2c509b4f95aaa86ddc53999a5ebf) (k 7 15 0x455331470b10b26cdb2164d9c245b892342cda0a3858f66de652a42d5b36eba9aa8e36c60ac70ba9a3c16a5694258b12795645895a62b651f6111e349533c8acd4d32566c28126a428a5936a742ccf2ee7a66436cd49a4156221c43dd5352155560caab3db219b711b58ab9)))
(br 138 (k 7 14 0x2d4cd2ecff19e5d966c70954d4ce8d2a92c234d6539478be8d2ceac2a95a539a28b0aa759408832ccc32fdfeb121614eff42c34ac4c52ec9a92b6154cc7ac961069acbfd5331c27cbf35d417fac263ea5523fd611d4e11fe97a655331ef2c111e7f854e7685a5e8f5845f9be629ae61bfcc7ac88f17eff514c7a09715643fee2a09d4469445d1866908347a8a7fac66ad9) (br 133 (k 6 15 0xb895aff0b536cc53049926d1e56475408c57fac4e10635553389ebf7fb649a94a4c9c2b90bf166c535ccf384d947860a3ea6a29355cc9c5ca8a166539fec1334bb2e4d9386470f) (br 130 (k 0 0 0x0) (br 147 (k 4 7 0x1764597e6d93628e4d8b6b133d1f23) (br 145 (br 108 (k 5 11 0x4da96aa8cb4502b15cc5529324190f28d2f4d97ec714e0ce8b26d7eff2e25488d9a93551562b9) (k 7 15 0x7f98ec52ec1e43ccd4951642458a5296a9aaa4991366da6b534786299e5daa462a668a3153516a62a6aa9d650230cb8b15feb10c13354e638ad67856a3d625db8452aeaaa8cf70853cf4cf9a887cd559a8935114a558857ac58ab9)) (k 2 2 0x1591634d))))))))
(br 133
(br 144 (k 7 14 0xaccd5894156915993b3eb792e2a505294d7998aaab26b94b61a58a16fa3c82c2411eb1386b21829fd657954915576d284d4c51d628a8a53042ec835554758a2b59384d25085d9062ddae8b0ee35c9b458bb5999c6bb053f5497954612d50a7304bf27d46498a359862b05095d9aeb9) (br 109 (k 7 13 0x4bcfca358c848976b95ab1cccbb06e5ba66279465d85d946a9ccede35cbb4b9634cc972b67f2906099b793c93dac8cd2d4bb4f612182ff4fd5d335320fa6ab045a966931525154d60b14bb0b57f936b194c3ca38a3cf8b75d99fa58a5a8cbbb78c1334b8abac52ee1f231096a832d82c5424b194a8a2fac1a0b635155551ea60d742652acd771e58d559f8949d66b27) (br 154 (k 8 15 0x1632933ac4d64b93644fee29390ecead682aa4378c13e9be5c902538d9458a9aab3f5cd471165d9469dad70f21eb7a8b231626cc9d521292e47922efeaac9caacfcb9a770f59a0c6c85f8c153926a9564d91526cacd06411ae87a8ea996754d3f27eb34195c1feb13c93d5457219ec7d8d7114758c9d3d548ff37db23662a1b2b988dd49f92e1965c9aa60ac4578797649d0f2ed6a1766caccc21272ed6260a46a95668258cc3c8d4f8b) (br 159 (k 7 15 0x244ad0cb7fa8a5ca7c444d94ed670f0d98786099e62afeb32fc6fa6ccb4fca4aa8d5aec9c65849b7d3624e3562aa32149125ca9ad566810b72d4d933d365f9552b4d959a2c4d906659465f8bf33c4f95a87b04b536566950e6709027f9aa2b5615fcc7856e3d8dc4ac2d5d8e521967f96f291b3595ae1e2fccb2ce4ea9) (k 5 12 0xb789e4bb0e8495a4590922d766baab331768498327)))))
(br 145
(k 7 14 0xbb252d9041a9caf948ea2eb6f588af5d57618329384b9a88c318eb36ccd410294dc5624a4ea15245aeaa895eb1ae9294f66a5db6c355764cccd4bea65457f4bcbf29db70919633d55ae93358d2755494b1ea62ea6aaaab114ebb13294b15b711063e369abcaa321)
(br 127 (k 6 12 0x5666a4fd0954888b158e4a56f56c94cd4c7415099daa6cb15b25282a133b1169da1296d4d67331835bcaed6c62ced339489cccd2f2b69aca463b1622539292a4a78285fccd3d5755329e12db) (br 151 (k 0 0 0x0) (br 153 (k 6 10 0x88a8e82b6c8297284c844ed5b598be96f29564acced96253710d58898a9dd75670823b9664a67eb8ac4b3aedb70f) (br 157 (k 4 8 0x32663894aed673518ec336c539866dcfd2d) (br 169 (k 0 0 0x0) (br 144 (k 0 0 0x0) (br 109 (k 6 15 0x1293144f5455455d4fcaeabf5b13d516b7639495b5aeb2a69295466b0f51c4fd6756e529394f052ba49d4151d675d94f09) (k 4 7 0x5dabf299ac3c18b2987cfd09)))))))))))
(br 129
(br 144 (k 7 14 0x9f51cd708fc48bf638e1626a6295892c7328908f1fa8eb98e64d515408c8840b5f52a530296859dcb84d49426926691a8f796a93b102b9aed476386ba8f89a9aa4a38b12a4c1322c4af2e1505aa354e13058f6917f24d4748d6b55daa4ed4748d691afad709514ec53dfc5fdacb5d5e6a177231371752d3388ae4a6aa6b598e5ad72a5a4e3568f39) (br 136 (br 151 (k 5 10 0xad0b9c5b326aaa6bb1734b5414dded6b19adb1366d9fe7b) (br 154 (k 3 6 0xbcb3252d726cc5d33) (k 7 15 0x1552b6a9acaacc3d4b2d73f51ca59b656d6b1779910f58e16a58a728d8319c8f4de2d7230ce10c52c8dab94e94b6ac7b5ad472ecdb6386d97285a3cbfa98b96ac8c36ce44e5feb7939afaa62b4bb11e5697753356462b25cc3e5b33))) (k 7 15 0x2ba5764699a5f711726ba4ec1166b127eaaa66a3a5e859334fe462a46d96a4ee105da1eaacd499566462aab1976acc8d2f4cd2d42dc3510bcb336313f4b5664697a5a828e12c64e5652f2b3358aa1622aa5c8c5dcbd2745db3410e136d2d8b9b2998e193a2b39)))
(br 133
(br 144 (k 7 12 0x9726d272d6bb37ca30a588aaea6962708a59aed4305766f947a733ec392e5c58d5554d999be9fa2f5331235cd235d47708d4b5d6351d4a386f2cc971626d21ae692959208d60aa2bb37d72d5246b992752ca3b185192e6fac6cd2e6e2334b9385095d8c56492752c9315d5364f6354daf29) (br 139 (k 5 11 0x306a5b464997b5755752ee7290b9d9652a2c2493a974154d3b25335) (br 154 (k 5 15 0x9386d93e59aa7816a4556b8bf7f853a84592a6d7668ab9be8362d73292af5954541) (k 7 14 0x4a47089b2fca332ca5acce1948b896260b6270ca50954cfc21ecb2fc2ecc187a7f0913643ca365b343054d4461e52d635d989535874b963abb5e52db4ed3327ea0c5436258aaf5d94a821c3294267f27))))
(br 145
(k 8 15 0x4fc9fd6438567639aa58ea7411c22d6c73575244b925b4cdcc8d530ef32114163a8ad908b2eccb998b7a6caed2d6b2eccb196aea2b53638578bb52dc3292527084da8d5e66b244d99689176b99085994a669868b5ac5993e9b32e7e2cc5398a5db0c57a6c5db35b7111b2ff1b6b599630cb3cb55d5157636c6da3d6b578b917656992c6ca4e1365593166d97741938c927d5549cbb5d56ba58a5959b58a6b31177f36c5551663b2e7f1714d59ace1726ca8418b7fb8a0445d4e279feb1316bc88b2bd2dc4e04409b2c88a713cff58ec452cbb61a7657a4e669892a535d8b04b7ac654f02c8a7f4d948b32eccb1775317665c5c4d9973f09d3158666976db8886fcd53f27e2bcd56dc46a30f)
(br 147
(k 5 8 0x22e82ca459c248ba0aa0a2a908db324b984d2d33)
(br 139
(br 169 (k 3 5 0x90aecaf4bd0f) (k 7 15 0x2cc59859ca5391af2d4d59655509334b9d1d2c6b966979294e4aacd46d98e5cace9773176aca222726ba7f290ab9a581336526ca730f2ec94d14c7a5972c31b661ae69a9553158e4257248573385ab3b))
(br 144 (k 0 0 0x0) (br 151 (k 3 5 0x4cd5731e22db) (br 138 (k 3 4 0xff88a7333) (br 153 (k 3 5 0x54e1e9fc453b) (br 157 (k 4 11 0x2d37169cc4d4d35575579495d84aa30f) (br 154 (k 4 5 0xd7278ca2ed5f36e970f) (k 6 15 0x1454e8cd60a129f8a5af6b320d5f28d472daa5abab8af78368eb656d5753547b1b6e524e424c9d2ed6f518a32996e2136f07a38a4c45d6d47478712dd661954724cb14dca6a70f)))))))))))))
  · exact (br 158
(br 89
(br 133 (k 6 12 0xe1424ff26ca51115a911ae89fa7665ca52d49e12173298bc3c45d7270dc470a4e4ed27849277f94a5cb241172754d4b40e2ed7) (br 145 (k 6 12 0x364b95dd9c752b46a8a193ce4ff0d9ae9be366063fea66dc3c9d9fe12653b24bb70881b86726cc545295e5c98632456d65c221e60eff2721ebfd14e1948c95357fa0c5ca99b6bb95387a2f11) (k 8 15 0x2128aa5adb31c35e5225d4b2edb69ac5d532ba8aa62057aef676f55cdf43d358bcec4fe5a8a83855ec90e1445939b5c484972578cf37e76bb22257c3c3387e87996d78bccc84a2e5649ca130f999862535331c5daae2835999c5e772f13352c3853a3859f0926661a96d90432bcbb52db7298b93b63884a2adbbda6a9fc9c4150f4253549e6665864abdb6ff0ac9326ca731599a96366762b2a6cc53b8786aa72b0a97115065a384d9445358b8acc5e4f03)))
(br 107
(br 129 (k 6 12 0x4548ba2ac49334c50b4b527acb855126696a2f412668ba1e93b64283318da2e565999694d99c4539) (br 109 (k 6 10 0x1294c51515e5dc244eb06a9ad484a229dccc42464c4666419863354b2bcbbc1c5c186c2a7533848c34ce2e8ac9c87a0a4be228abfc93aa70b) (br 139 (k 6 11 0x2eccb2ac3265297d4c648c12ed1622d42b3b0c2232f2136b5d90929a4eaee36445564fd0f65ccc61a674b1c2a0cec2fe3660a1e43ea6a59270b) (k 6 15 0xc3a12b59fea390943ea71b4cc2baa0d8c832835330e369991b97a7646cc37fa0a1b294c6e2249e1735))))
(br 101
(br 139 (k 5 9 0x5bcdf43c70a2284a1e30d926b27e4461ea122226661e2c61d9d928f0cd30e5260a22c5) (br 99 (k 5 7 0x33446e5296a4f0923685a12e112743e12919c2c1) (k 6 15 0x10f57e530b4b52725293c6d330a9504c3304e18da7699a4e91947504c18588da17298899335094a7298b3533295098793f48e164e5099388a8cf3f4ed0f49dfedb)))
(br 95
(k 7 15 0x2acbb42c5db6cc7283032468590b549092bf0b639b610b64a2ccd1d59b2477f5c62e81a728f11b4466a46c8dc8d8e6d885b259b5fd71266bb8b93981d9c31d538da1648d522c70b30e7e9988da7e99a4e9196aad1d48aa22bb4e6064a50544509305b731152609b2818ea889769c9925162ec5)
(br 71
(k 7 15 0x37c4256755e3697a1e93a761c31b28d419192361b1c3655a444ea18b239ca1f03222a0b0e61866c3cff30e12db0df61a1630c9322323c6b6ecd91b2ad0b36d23bf885b85295653bb8a0646d1136d2340e1f171b215a9cc8d334b4a3aae7fc450b1b30f2aea3c6e0627296a1687a37035490b30cc943e2e15f1115e41c5ca5bfd0b40db6a7)
(br 65
(br 83 (k 6 14 0x10b21699cfc19eb93fd4791a0a858df4ce1e3fc812ec9d3062a2e5615165a4c5418dc0c25a766191b40d0b43cb21650f1a8bb2ad0330cd6186bb43d4262c5c7fa06db) (br 98 (k 3 5 0x87b6c6fb1d0322317) (br 152 (k 3 7 0xa954d3b42d3f40cdb) (k 7 15 0x87b6d1740c4eebaa0a126fa2e8927e8590f6da2e81ea49da1681ae42131b30d236391646d2354a16445b68188da76c745c7fb6d033b827515366361fcdf5d986c722e879fedb1bf03d78c74d53b42d1722edb40ecea122e9faa69da1643cff6da0645cdf4251240d721b67f4fcff43caf37d438b))))
(br 59 (br 77 (br 98 (k 4 7 0x6da070f4e41fd0f819bebb1d4c9) (k 7 15 0x8bb250f2ec2ed46918db61a07a9206b90c38ba7e30d8e6d8d9818c75c8c745c9330d2336d03c59ac11597c6d3b42c84c3cdf3fd8e30e7e8b8df819096da8461a462c71b4ed0b1d5479a90ba98c39f89c8eac331cbb819b731)) (k 5 11 0x2165097654cd430d5a1bf234552d4ce72879770312f5d93b56a1f171fedb)) (br 53 (k 7 14 0x236504df518a35ce7655b1c63a4ebb2369dc5c21e64b1e369330c2ecaf30e2f2315a3a87f2bd76878df9cc0c61a4649a06db0d9569762b5394ccbb42d0f1771521ea2cb51b81888a1270942bb18685b2445a06ad8b91748d0b40db6a7) (br 41 (k 8 15 0x2366197685b1c61c5c88c0c49962db0bb42d8e8191b40d0b548b16d8bc2bb1b5c53542d8e9f9238b92781845ca50b6debc70a72918c32ee06a985aab475276bb9a91b30d039f93943db73111663a066d8819b640e467096aad212752070f2ee621be7fa848192f8baa647cbe2c98a5a8da6648e6a204b93fc98c6c43c75989778b819036d8c943e2ea71113661e9c8ea22f035d992273033245da1f1736d4ec5) (br 83 (k 7 15 0x5697654cd47fb6c4587f5da1f1728a7fa37030a99a85d992c322d0b8b91b81929514d53fdb6591234ce6a6da2e81a244e6069fa6a20552b91b68193f36c8dc0c8245c8dc0c84952db2c8d49a9394d51b819236d861aed0f8ba844b616998b9514ff46e0642d031d5479a8bb6dcc41d5398190342db6565454ec7543e2ec5) (br 98 (k 4 11 0x111058c8e52a8a226cc3d39206bb222751b6c9) (k 8 15 0x1fec7246db45d030bb30d236392748db630e2e8191c46d8e9aa2e559172a5760cf1b37d176191785a764e52781911425b7af2365ae4661a2e819632d68bc8c8b9b6c31b303d48a322f2340d1231d3545ca95c88da7650646c74fcc3246db45d03508c345d03117918db61a07a918e9f9b68b98681a846b6721e43d2f46ec631cdb45e46a98db1bf172ed862ee0640d1240d7210ba097270a12c7246a919256a1edb40d438b12661a4646d3b42c7551e6a4ed0ba9887c6cc39f89c95a3ab0cb7a1e57aee062c4a9425b731))))))))))))
(br 129 (br 95 (k 6 12 0x54d4db89710ba5ad3511ab911b3c6c364ad35e365ccfc2b4b92ee2282a5b33163858ba4fd6b2706fd5ec633963364c73a9115691b2e55931d769389a94b717fc8c5a98aa2a0a8aa7f39) (br 77 (k 6 12 0x30cbb28a669028d9233fc814b52746d865dac458a1662a725dc44ae98e5a8bb619beb92369390f4ed27c892743c362e4c73fd0f91a72d9) (br 107 (k 6 11 0x11b49ca2c3c54cff889275161e8a94b8ddcc8d91b7fa8ba928a46dfe41276d39c22a4b95aa736126a88a0a2e4a95a91170a72ad) (k 7 15 0xff49cb1a1e5d9b29cd84aba969fa4e85dcc7f98ead1c254ad261a8a15a8887b69d2659b04c37f824ca956ae65dc8d3f4150b15a82c3cb0cb5720ea41dc485dfd632ee36a70c591a6696a2231cd987a16938af30c1d5395bcff91a5a85a2a364c587d851b0ff91a0a6ca168aa1e8dab54e8f)))) (br 109 (k 7 15 0x1332cc6ba8ec1266539629ca969798b1116abea6a445ae41afea3ca42c55d54e2a99939629772713f93c1493c2428d5a638b09965697f3f31ec610763939276b9274b509a3c2c5d95a9c8b8a9e129a8a5d9cc75bca3c9e1723276a5a469caba5c4888ba9cd85ae18ab34793342460a12530ff58982849dd96574aead65aac511425365697f2b42948ebf95acb22284a6c8a98ad79f851a4659a6c5dab6cf0f) (br 99 (k 7 13 0x1364bd4b3b89b1370f2b6ce43d1e7f92fa9a6b231155696a7089a953bfacf2f33d760b9aead4e15c53f87c6c5996a918e1246c9967674fe1e43ec6a3c2c1526caecad8da2a82875172ad85afc4d9fe21e93aee12425825750b505c2cb) (k 8 15 0x3fd0949d5313656b0649aa61be8495acb419152c32920d4e4a57f0b4cc17eb55891a529aa4a4e1568d5385ae137295ad0b4be1f1b1274256799a5e91a1605f96e8b25d5a16a9b5861f0b212584b532e1e5fcce7eb31fe828c9911b1cfd53197471aea9c9cb38597661a5e14e61ab46598653aec5aaa661b5c13661e8d8f97aae61ecf632523c8b154972810c1948f2162949445de2552175b28b8d86fc2cc32ee7615a352ad54963488d919653aa57636445d5d67b8c6cff2ce4735)))))
  · exact (br 179
(br 158
(br 101
(br 139 (k 7 15 0xd72aca51114d61e6bb0da312184dcc2aede6a870a1339305a7a2ccc13970a126fccd57a2dacb794e514d599b6c4f97e67ade5bd5f2fd766f941424d71c284ce6675310f59ae699abe5fea70b2aea9a671b15390a8284b7e478c92b4d72eede54cc34d4735eefe8d9bf3b1768da1f23) (br 135 (k 6 15 0x1094cc13a66ac65299a72448c34cd926094b4ce12db236a5a4699aa4a5a6691acc52d4794854a9cc38d8669872991ab2a8982648893262299cd4c7) (k 7 14 0xdf31d3519239966b1cfcc3a2b532a7470bf1af3f51d3b519090badce7ed71b6752ece64256f2fea64ec5fa7f094184fcbf94a62a8a12db1ae849932161c6c48515a99aaa293b415354fe369cccc94a229c9152ecc742c9fa671b70863b86b242c56c6e6246e7646d872316330e228a88acfd5785aa64a52d9d83265284aa298b6d3531e3646e46ff)))
(br 107
(br 129 (k 6 11 0x2671542c99acaa6aa6a5c3c4cd3f88cb4a0a2223e6717222b4a7610ba9aba9fa5b1198c6c8babe2a7a1355955c6765768e51e9a2958f51e824e62321) (br 133 (k 6 13 0x484909734b5b6486c74b0db94acab592d486a69aa76a3a0ca5b069dc5c8798c22cbb55d1b909595062e1770f6dccc176cf3fd0fab899c5ed652d3b3d96eb3) (br 127 (k 5 11 0x111545094c5b69ac6d531116db0cb30db54e373b) (br 135 (k 5 9 0xbb223536d95354a7e54e2f1b1b654a2a8b9674b053a3d1b8ba6b33) (br 141 (br 139 (k 3 7 0xbbd4d334ed455354b) (k 7 15 0xc114e99b64e116a5391132612274a72ed86999333b8c3a8ea5ad36f5fd032128e99a6b3f14ea9857a9e4299a124a53551d339faa42ba5a986c128bb194992147c2b7329c085aca6d2605022d4a7b8aa229cc5455054b6224a51142662db)) (k 5 10 0x5da973b28a22c5b2ec7f159b65585d9b655abe5e2ad1f33))))))
(br 95
(br 129 (k 5 8 0x46d212228aa2e90ce49c982750ff88acaa0ab45354141662a299abb) (k 8 15 0x515095dd76559866dccc2eca345cdbc1971b9909484dbb186da64b545ea626a849b68baec75324e636e663852145c5ab6d871b166619b613370d8c5498e56cc4c336e361aa639768db862a46d598bc8c52c8fa9a2e9f8b1cfd064849ad1d5346d4b60ca5a8e4fd0763152419769b518a92c4c1236a998ecd2362ed8e9fb84b99189f5dc90a7e6dd8e6628a84d2ca5c8d3f4cd670b084a62db2c6c78d86dc6e1646e46ff))
(br 77
(k 7 13 0x54cd491a7c61977032068dc8461b6c9da164f8ab46e428b8a32bdb66183ab0cbb8191c85a36618a32bdb62ee0645cc336d032086ca2270cd491a7d03484db988d490a2e364b5334752ee064f9b66b2365591b909868b911485391d4bb819036db1424284aee2e33cbb0bb70a766cc552119ec1c4517918a592e9faaea2b244aa8b0f2ae87aec9f85885c3cad1726caee062bdb6b3)
(br 71
(k 7 14 0x48428d5290c6d172ac2370f51d2a20d3990b0c8d897a376319506113112a4e15a55150498982d95688b87a73030b11fcc38d91620d0b4b8cd42484b0d46285112c55e81b6c6da2a1929ccccdb48e2e4e48aab60652c8b212db879fe384c7294515c29997252b249f2130f3fe16b3)
(br 65
(br 89 (br 133 (k 4 8 0x99a2eb951499c2427e6691b844fcecff) (k 6 15 0x8b4c4bb04255ebb15e7b22ca29178b30cab99c5c3db56bdc3cff097aec7b0f73355e2e7fcec2ecab58d72316b1b54ab17655dbcc7708c758cad9d90fa29ff03246db)) (br 109 (k 4 11 0xcd294c3978de3fc6c5290f0b45c51bfd03) (br 79 (k 3 4 0x1166fa1f0b) (br 129 (k 5 15 0x2c670ade9dae42c71197a72a3a669da1696a428baad1b1c34518aff) (k 5 12 0x2bd3f45c6c40aae4cccf2be76b591655a3685a471727e97a669da36426428b91b4250f45d76a9)))))
(br 59
(br 89 (k 6 13 0xab22e27cab326162ee06b1ae452cdb8ba6285a2a94d145ccec56a765d890aecad8192354d33858cf5be2ee126637e764ec87516170915a64b0c91a76859b6ff) (k 7 15 0x272878eb03246a38ea2ee1f3527c48d769c93f2136c999b69198681881a46bb4e48bb250f27c7643c0f2a517246d50df5da1e4f8ef4636c8b27d3f40d211035da1e64e14a935517b9a84618ab40cc31d881b353b4c4b93fcc3b9b144c9b6618bb206a336c8bb0ee624681a2ebb26a90a8cc322284b6f7628cbb45d0322e81b0c81b6c9fc5964186ad565392ed0f8190342cc94e6422acc38b93e30db66b))
(br 53
(br 89 (k 6 15 0x4440fc9ccbc7b55e666f93337e96619b691c5c4c666a5a470f28a2e4d95d8ea5688b52d4587c0c919b6ff0c725cc1648a325d3e262b9515093fe1f0b) (k 6 11 0x46d0b2ac55a8e46ca145d76951468b4fc8ba1664a73212364b517568ff1d6728794546d770324661a06db176559b69f))
(br 47
(k 8 14 0xdb2a481d6517156d512340d7640db65591740d4536cff618ec91a06448db40cb962881b6c8b2c8d545c9f5081d1a92330d5a40c61a66819334497298ab4618ab449721d118c943cbb27c61a6681a846da0643d42c513f312066193340e62ad05e2c579867f97211b90a06bb206db1b690a2ec32c854a2e6a964291528b9aa411a86daa46db5662272db40ca93551750dcc36cad1d49f43e669fa5e37e764451743c8b92a879ecb74be4662c15759bd97799516065fd7119e4bb253f12e9f28aabc3cb7858db42dfeb3)
(br 35 (br 89 (k 6 10 0x1171116f55d76459bf1712f999b70f0af5694b22caf879770321e6dbfc43ce62e4e1515094393f14aa2c3eee9d9ff0b) (br 197 (k 7 12 0x216c943c81aec9f2e464a1e5d93e27e625c994859566da0689103519565d9866dab430d9222e1e36d035d93e22ca32a49f1573f2470313edb56861b250343c8b9b681aec9f0e88c48e2e9fa42548bb6da0636cab40d12186c940d0f22e6da06bb5093536d219893e0b) (k 8 15 0x8bac6bb40ca32acc336c90982408b7708c336f524e49f98972146c94e50f27c70aec708db84ab3c12e43a4a5593fc90c2485b844fcc41640d2f1eca32acdb4488dc0d3527d1736d5a46c9d5bcab3fcd51fe292843263655a5230dfe6a8746a116c91870f1c2bb27c5d93ea12e45493e8ba7e6dab44f9b681a42116c91d470aec9f5082c91946619b626ac1186e1486f21830327d174d4db4878240d2328c81a6ac32acdbd49032a49f5c99437d763d9463fdb655a27763b))) (br 89 (br 133 (k 6 11 0x1728492a384a52e59256b3c528a2b84b9295933f0a325cbb325c24250e25ca35c94a9f1315fd7284a8aabc3c3267ea9a76ff) (br 127 (k 1 1 0x123) (k 7 15 0x56a2d4b36c2edc3152829aa423d99bab9becb8e15c475424ad09797aaec9116bb957399998b55d3b37e96325866da47170df0a56d9772f998bb4c4c391c3c6ab32a28e1485391aaa2abcd92e5763a9155694b2ec8b5161f03))) (br 185 (k 7 13 0x4e53f27cdb0ff81a6a6da424113e2f24281a2e8591b43d035d92145d3b618b730cbb32509445b65920640d7645d86424a96d8a348d033fcc3152db016f22048b354a94e49f4fcdb48662351aa2ed524fd3e48cc36d90b46cc390861aed0f4e6068b89f4850313e3b19a70aa4d545c6aa10bb81a7e8b8ff30db6c5) (k 8 15 0x6daa5173544fa546aa245da0648503518ff6d986590919fd5f37d769c90330cbb8793e27cdb56cc4878bb40c7b28c5db6c6da469db0cb22ec8b1866d9944fa558a1866d9644f9b7310bb508746a27cdb0998193e8b8a92c5b65913a55a523556885a466faec54a2ec943c6d8c655a7c85a06918f64845dc0d46237034d5216190b48d036d964648df5da1e1bebb43d2a4f8a32ad03449231ec8d976a3242c336c27db6892c88c859035d9866d8bb27d42352429f9b6c5dd8ec40e1e5d8e15693e424e1364ca10b6da2e81aec8ba070f22e619236db249f1566da068950819a5ca131b54a1690a8c48666b1aec8db068ba46db2368889d8ee2e9f8ff1fdb690b0c282a2dc57f51916879b65dc0cb22ad2330cdb40c2a57640e1e4fa5445a066d9658b8b)))))))))))))
(br 95 (k 8 15 0x20ca34446f89b2ecdfb18ad2ecc75989b58d474b19e6c929354bb2e4a38cb28ec6c717626d476f858a5a72aeaaec736e232313e486c6419673f0db27c6daed4735d6385ccd2f105589416c94188a9a96899c155153642504d7486965155152e162c656a728f31cb9918b942d459fc0c14681d2cd7859234a65e42e8eff1b28aa662d4c3183a8a8aa5d75094cec6122db484c73a891946c7212db24617309a8aaf2154d3340d761d499294b140c81aa69ac44e156854b6d2140daf1b) (br 86 (k 7 13 0x22b034d4db27c22d0f2dcbb13652b1e1697a0642dfe1b3952d5754d646b30639573f85aa69d92954cab9993b27ea3aa70b7f8c73fe4631d092a636cb23628f1142c7fc552346ca92a32d8193e163295a4d95648da46a92469f9a845a5a4bac5b6a7) (br 77 (k 7 14 0x4445dc0cff27e5d93f0b24697a7e6d92385c3c85a5e87a362ee06d70e123691aa66a27f0b48d3e2969fc2d6f2ad2f30d1b90854b14a3a7287b64d72d48db0cbb1c282ab254ae60628f0b48db638491a37032369191b81abaa927c8dc8485b6f2ea712d4252951c4fcfe1618f0b446464fd7313e6d98e61d2c63c8e1e0a754cd4c727ea8c8636cb) (br 59 (k 8 15 0x7fa16db27ca94847fa1f0310b6d93e54a4246e07a326651a06619ac859863fd0b6d93e54a7e4cca330d2f9091b81dcc2ee9d9af3385a7e979034450b9194b4cd2f4fe1e31d0f4fdfe42cc34cd034ed3f4bc639aa94c8cffd4acc618a5ae4ab5151b8188dc0d524f85da1f03598d546e422ec976d91b26697a468dc0c91a37212373f2365db6c61a065493e46cc39f9b6908d6e6237032a49f2cc5d92edb4848d98646e069091b9f8bb6d9032a49f4fcdb4846b73d4a9c999b663a1654cc79195342d237f848ad48b29d094ce36cb) (k 7 15 0xe10ab22e2285a468dc0c8591b81aa49f10f81a373f0b958cab8594697a068dc849489988b6c2ad45819fe2470f2de16b318a859b26790343d474e49f484db53a3c4cd1151d3b54e164d484b6e3613eafc2d2f9091b48606d7))))))
(br 107
(br 158
(br 191
(br 129 (k 6 12 0xff4b55342d4749ca993b8dcc48ad4498aa2d94e49f9574fd474b6368bc44a39475364e1aaa95a4b99d94e4ee2f21) (br 133 (k 7 12 0x49c8dad69da8e8318c2832752ca0aee9dc6e42486bb6324ca38549aa4995d5dd5ca5d7e435314193ad63fe969da8e498ff43ea7350536a75f4550fa58db93acc1675f5356b93a1ea9852d4d6b49e3717) (k 8 15 0xb88a6dbcbb97a6b0f094aa30f3fe6ab8aa65355343e2e90cec27e55d5d6dca61e96a2a9d9734ee4243d53425ff4b0c994a8e16b45b1ebd8c7630c9a0d4cc39a85a986a0ae2506d2c109de04a533682c954460942182c54ccc4415515053a539770927e2eea7116d8575875e42a52d36eee9dd0509a9884b0f535ecdbb18b1a7741424a741d5c25b77426a69dd1e4227e90dcd6b30c4456bb68c9cab021fd0f4feef534eca9ad69dd162f1b)))
(br 185
(br 139 (k 7 15 0x4a5215d5394cc8d98699c9d6b2d64863681a673f33eb7a66b2ae3411334a6dab2aee4e6d64856d9fd345bcab2e666b5a0694d7cb7a53590ab8d966819869c996acad7531566d9274cc60d3636a9cbc2be42aca1f3b) (br 129 (k 5 11 0xff8accd5352d4742c4cd4b8ac3ca0c9c535634d6ae9fa4f1b17eafa8e2e64f21) (br 144 (k 5 9 0x13b29aa5aa6a3aaf0b4fca99162bcbf6d99fb1894c25339fc6d39) (br 109 (br 133 (k 4 7 0x43cbb93e5fccd5757d47) (br 127 (k 4 10 0x50a8329565514c505424a9c4515) (k 6 15 0x98c6d390a9a6b1bab9b15c53152d639fabea3a761931b58d3b97ca455d632633f57e52342c8ca48158d315065e99a8f0921298c14314bb29e3646e671122315))) (k 6 9 0x11126685a1e49cc34ee5297a222a571152b54cca72eec7a4e8b8dcd429cd920d330e1949b24a53598aa6373f)))))
(br 215
(br 197 (br 129 (k 5 8 0x8da2a8bd04b93648ba37111692e6762e64e8b95758e3721) (br 141 (k 6 15 0x1715a55144509b1b6c6daa45d59b61d4db1aaebbade9dc853f28fb3147505116daa290e0d3326717) (k 5 9 0x4ed3f16f5da1e4bcc3dae67173fc99c9ca9b6c485359390f99a2f0b))) (k 7 14 0x455091b70f3fc34f6f99b0697abe28b33b5c5d532428b917a9c2c4198699864a524be225a66284eec446c651d2fa9b0683109326a6426666b6d864a6284a5254d3142506db26d5228299987575a5872a661ddd6f908a0a5ac3d4e2f1b16b243478d9feb7abe48676486668795f5162e5053151d454e64f03))
(br 221
(br 197 (k 6 15 0x2a687845a1ecb23d6b99c5cb5cbcff2c699c9c4cccb87a2e90cec43ea6db186999831862fca509445b655d33909339f93360e2f1b276afaa6a3c2c45d533fe8245d2d46e222775754d6349e4303) (k 7 15 0x13b42d3323693a8e97ad69da16db21698a5284af64cd0b9aaa49f276a5acc1febba8e97b6e375319b5ec65dad4b999b685a365bcaf57d2fa99535650f9dc5c2bd9f5bd178d95f9998f5dca5d7d47858cf2bd8f5be4f2129693a2e45d3e49d3b5789da4f1b69d9945c4c6368ba77536791b4ccacc5d27b79fe4461f03))
(br 227
(br 197 (k 6 14 0x2d6a3a5e5ad2fc1c6c186539166dcd57b48637634ec879ff532c69daa649c2c5ad2f43d414ed4b8b92d9f93f54a433325a8da4e45e8288893e9ca346e4303) (k 7 15 0x4ed0b24d3323682a167fa6258d4b42e52848359973388b6c98ae299af643d3324e6aa927c4be3685d4cafade93c84139a2ccebea59266658667d2fa9c5c8da7222a90d7d0f2d71751d272a31b3596f24e8b8f7a72a6a322e93daca8c6d06385214453703))
(br 197 (br 129 (k 6 10 0x3fe368a91b54e2f41544b922a87ab2d926a8ba371115f9da66938b954e2e52c6797eb7ada9dd5e3721) (br 141 (k 6 13 0x1b254a66d98a0b65292fd87350c30cdc7b3f634cdb75eeae5b67f2124e5ad0929c9941866298e622a539776351b662a284a429d45450a9cbb61b6c33ec1d2d3f4bd86d9a9a5756b5166717) (k 7 15 0x11505db2da760d5353696b5c5c153ababb29455175461f3b0659568f070d65114570f6b8baaf3309ac3e669dcbc9d996b5ac64850943e672710f54d2da5a7699bfcab966b5a6a55d773fd0f99aa657d0f9d96b8ba8f0b))) (br 129 (k 7 12 0xa5c6d334e445926618ffa0a675728c46e229095751d5f43d8252d5349d6f57cff7091b49db26b1535ad1643d3243d4e4852743e6654d5f8ba0c8da4e87a22908c370a6c45d39485116a972cc93954531a29feb3) (br 144 (br 147 (k 3 4 0x22ed54a56f) (br 139 (k 3 5 0x14b5353b54d5f) (k 5 15 0x14729a28284e3d7b36c8330eae0c0af7635e531c7ada96d5ea6c3aeeb7c6c2e6be5fa36bbadf33))) (k 7 15 0x1063652961c6d3b42c6cccc4be36829fe85a622376352d0b9491b42d33848abc6c57e672f88b6c94a6284af69991b4ecff42d0f4ce6aa92167fa7c9d9fe4ee16b314b58e523652907fb797e579febba8e97b6c6da5ea98dd4c27329c19599994b8da1629733b593366d832ed6b42ebe307335ae5e0c98d9976f5ad5f4bea654cb7b7e97d067717)))))))))
(br 185
(k 7 14 0x10b444a9927a59fe16ab59874b87a5e2530f3fe76152b529caba1e8b8dcd499aa643ccd4167697a4e18a8aa666caa6373f054b14bb8da8e8293357d478584fd3b4cd532927f098791b43d47979292775906adc65246aa427e523a9aa46d75352462a1ff3f0c59fc6d2f54d0b88b6c28ea8ccd4b2a72785a7e97a37212a64cd3f8893f52e1e4cd3f5162a3148aaa35718aa8cfd278d93346e4303)
(br 95 (k 6 11 0x24ea3c2cc3243334bc55d2f6da431b08b2a5b651a6aff10b9387526666a5c0c22adb486367f96f58d2746e1649e077f094a2adb486367f9274fe062a72757d478592140e67af) (br 203 (br 86 (k 4 7 0x22303216c89115a9c24fcd424cbb60a22db) (br 50 (k 5 8 0x88a370312f8da7685cd44ce1681a37210bb60a124cb6c819096da429b) (br 41 (k 5 9 0x9f24e87a768da9703236267534be2254d5d84b6c9993393a5e8dc84619b6908ff81a369b) (br 32 (k 4 10 0x5357f4554188936db2366da17352370323721) (br 23 (k 6 11 0x1ad8f0d753237210ff6da7ca92c73519e87c0c35a22a9a424f9524ed0b9a8ff81e8c7fa06b32768d8b530e069b) (k 7 15 0xc327c7f88b41c0c24cbb6092284b6c93a5e8dc8443c99c45096d93e54a423fe07a30ff8193e46e42424bb484c16d9ac939fe97acc9d90b4bd3b909218d8bb81a6c46d4b818629265db0509245b646e4218284922db27d212a47fc0f4640c70cd5213592f59903484819feb3bf8db4ed1b40d35213214d85da2a54b6d03486da1d)))))) (k 6 9 0x3fd532429da8ea9c2c9aa431b16a5989cb64e1619770313b46d0b9a91baea7e42ea6454a3c4606ad)))))
(br 101
(br 158
(br 191
(br 152 (k 6 13 0x11b18e59909a5aae52d578da475d1293061ea3a4e55d3b30e368894785a4735237530a737d0985a96939355c50b54d118dcfc84a7321) (k 8 15 0x10f3fd6b42cdf10963a8c9328ea5c8c7fd4c8bb0c8dad657d46a58ffa98e13fe4648d4b61de445db663952849479086196b3557491c84c745f52242c927d0fc8891a7d631fec922f0f448a3cd491d4c93b1c93a132145ef28f1358d9fe4d61e8aa2e9c8c345e4e3853944646426422530f45c61ac71b15d4fec6d9c9c4faa69fa2e609c288c8c45e4e84c8716a11c26190b849537f91722e88c8c84c3cff0bb8496b0b388db48d4b42d271870f3fc9199e6fa1e7fe2c8243cff5ad274fd6352c7fc8f5242d0f186529bf233fd4242d2321f4bbcacc8593e8b9be598ff549174fd92acaa29ca2246d4748d17236cd2168ac9e422d2aca7ea8a4288b3582c5))
(br 203
(k 8 14 0x246db1bf1731d2128e36d3945d35879456f9fe1867fcd55336d174846f9fe9bbca848baa6a391736d367f8df3fcbe2bea3cd553246db24f1721321bca3c889534861249d5757dc24a54554d23619fe42d0f2a7233fef2b3129545394452166a8a93953485867fb148b93554d172368bb2445cb37091b66986c1a0923534618ff49db71b54ca5aa6a6c5e52a88cd2bee13fe2229aacabf1722e63a4f5d54e124ed535c4a5c9cb1d5d5f24693d1e438b)
(br 209
(br 197 (k 7 14 0xc9192c4a9b474ec17ec3aba7f1b4cc42d159fa765dcc74fe36ff08f51a9aa39068d94736c67a8f631ce969d96699c9c6493eb891546e8f23166548a72fca15d8a99a587305924eee31726a9f9572cd3f45e52252c349d82649293048932622a89174fe130f) (br 95 (k 3 4 0x11b48d33212619fe6b) (k 8 15 0x117484db18e6d97c9d9c2619fe27eafca4ab3555346c6dbfcbea10daaf9b6999dc3fdb6ba93b42c5f41a6646d0b51d2748d33486f28f13f5bdc2619fe3fd4e294c3384ff4792730cffbcacc46e6a51db6a9a7e90a129c9212666faa5093047faccee484c72bedb27c90a22849c230d82599dc5e18684b6c4550b87ae2a3cd5534851e23691abf354fd2153cc44fd21444c1988e6aca2e9388bca4c148511668b8ca4c9445fe45d2132586c5)))
(br 221
(br 197 (k 8 15 0x6fc8d534cc8796264de4a98df91a66a124288982c526a99a7ea991b90cc485a6642dfe9193f33e3633cdf2a494dc49f99e939be8db262e18729564c1324afc4461ac699c261e5f0a927cdb5891b90a2231dc260a1248d531be93a1f3330cd62c54148511324c16286fc5d2349c55bfd0f599dc2ee2e909b627c5dc5cdb4854236d216290f27cbb59a9c7f86fc5d6f49d5f3fd9248ec62431b42cff49e8e2a6999866fb24afd8c6fd1d0645c6dc44c131d314261e8f) (br 83 (k 5 9 0x11736d211294f9b690a2ea12f26da4222e2e8f212619feb311b66a8a619fec5) (br 59 (k 6 10 0x1ccc31b6ff1b663a4237cff505528490f60cc44fa1e27e628f22ea0a72448cd30e42888c364982c50c95298245dc2619feb3) (br 227 (k 6 11 0xdb27cc72a69fa426393e31d5a35cc44f9b68ba6a908c736c9f2372198a84afaa6a39fe31d53486628f21e4ee2e4fe4e485114d98631dfec5) (k 8 15 0xc748455d339f9294e511879be7f87099aa92826d4d521bca8463aa64cdb646d339fa433114a709867facc4851130662aca2e93a8a4a5535151b6698654dfec51928898238909384ff2427f8748793e9b508e11930930cff18e909b69bbc8c927c84c3d3937e9d9168798a711c37959885d1d6346c9ac3d3998a3c63a4251d3321288c3c99a7cdf57c4fbfd4245cc74845f1b69b182678ff448db4dde51e384c33fc529c2619fea11ff7923d662c50b2469ca4cbb33c46d33589268599e8f9885c31d2145c811fedb27d4227e7fb6cc727e625dd635654549d3b2946fa82ff30d8a384c33fd6643cff14a619fec501448db68b93e63a437913e9ca1f3113e87a729890fbcacd1e2f)))))
(br 227 (k 8 14 0x27c7fb6c6fc5c60b1d2113e6da428b92746c63c3c53a7cdf57c4f9b6ff2fa8493a2ea9a8e7f91b42d2358d5f54d47bca3c2bedb4e6ba42d2346e6aa991b4ce7e46e433121e2670f48e7e43d3b8b93f939214453654d862473f54cc77fb1450a62ba92145c7fa168da4f9b6493354d7648ca2d2d334c53b42d6f57c82a22ffb886da7ea5c9c85a975fb19113131b1bf4d2169ddae8e2134b45d2351d3313f29f4f1b2bf8911284dd61f8b) (br 197 (br 71 (k 6 12 0x1173fc93adeafd8c48d3b54d3337e2e45d3baf9172cd35939fec929a1929dc84c7282db8da1636d537f93593d1c64a226098ea8853cd4db98899c5d5d31e130f) (br 95 (k 4 7 0x177171769f36cc711b414ff548cd60a1331) (k 8 15 0xbb21e9da6691a7c669c28498aa913e5dacc8795a4f977171925693edb22e8d9772122e9f98ea889f2ecc990a223358219284aa493b6c84b1c99a468dc84af8c74f91187c5d424cd1b24661cd55316250a2260a12db31c84c86622ecb899e6fa1f1721e4b9825da7c8da4edb2a6c73590958c60c3c9f2eca99aa7f976c95997c24d3e54966909236d8879ccbb8b91748511186c13842ee368b8b33053387aa43fd1bb197687c244f8b354d52609766fb24be47123504c39a93ea998e6da428487324d231ff5324e6fa1f3330cd637c87ccc7fd4cc318699cc48e4a551485111fea2986c919a91b058a1766fc5d5f27eafc2d27156ff43d6677))) (br 95 (k 4 4 0xc736c8da3c8d92193a7f31) (br 83 (k 6 11 0x11736d2128a45d21849c2619fea122e45d21bca3c58dc29da1e849867facc46d9aa29867fb1442d2346e6a9fa4331) (k 8 15 0x36cc74846da2e384cd549273866a9092718f0f2669f37c46db64fbff82a121248dc2619637facc48d1b9a95f51db655ea646d339fa433127e21eb55051730e5246e422262230cff64982c51c2619fe1fedb4d8df3fcbe384ff30c90a2284a1e60992651c2849fe890da2b8ff6da6ef2236cd49d45242c33fd8a325714e48793e48e72629c485a467fa1f79598abd8c85d1c2a4c19ac3d3998a3c938e6618db7f89f54d3f484db988db27ca954d1731d2113f3147884a2264a94c1216e130cff599415453922466987214447f986c93058a77)))))))))
(br 185 (br 144 (k 4 7 0x4cd0928e9994793c2d3f28eabc8d1b) (k 7 15 0x10b3155145443d5799a7621f4b5bd6b5455f4edfe55ca7546462eeb7cce162530f42d23a3b6c1ce169da375311b8aaf2af9fe93aa62d28daa7159da4654e164ed0b4468e48d1ba886dab2a5d7436d366690250a2260ad49190f9db0e5335147a58316972936e1e4a53988a12a98b1aa32935666454db42494a2a09baba97294ee1ea931c84a463633d1b4264f3f)) (br 95 (k 6 15 0xb1926c1aacc73567e31cdf17727a995358e8f0b2fe90a134b28e93ccc55efeb78c354e4e2b67f1b2fe99a8eabc8c8d98eff) (br 212 (k 7 13 0x2767fa4e85b6c13f2985a9630dfe93a373f2b210b6dac6524550b46d2354a233513b4fe1691a372128abaa2a27ec1244a1445b65995225250b6cb3385092a6ba2a4bb63894ad249ab2b1444a99aab449c639670b21e7fced3346e7e136b1445096d885a7691a36b124458a369195aa94466a42d2346e4277) (k 8 13 0xb32a4a09873521654b6cc710b6d98faf1b6a710bb4ab246d6f42d522a49f36e5284863c3d1e21f3f28e8b2469f24688b6c549c2c72468dc8509bf8559feb327e82aa494adea3a173531c49a16db13e42db663ebc7fa4657e1620b2958976a391b2a6ff31e2a67dfd5a46d7528e94cd491a7c70b1c91c8491b6c48e528d885cd5537f95663ab747bb13f5493e639b622aa927cdb4891b908db31e22504c370929848559feb322c951c246a0aa939a59a22489c220b2951d0b455533531c27d7f22d0f5894724d3360b6d5a77)))))
(br 95
(br 152
(br 197
(k 7 14 0x54c94ad4e148c52d2748d0b9aa42aea7f632c69f0b5c6d239791146e7e3fd0bafdc4ab8b527e06a5aa693a6685aec42d2f90a46619b69aa7f470a9cfc9f977154b5218190351e4e26a6dd354112781ac6a8cfc3855a419034fd4d5f3fc9f9b69a8dfa9a4f47858db2a4c75c4b8c0d21103124b156cfe362972754c81a426daa72f51e477f)
(br 203
(k 7 12 0x58ca9d1d6f06dd8d4785c9cc33fd0305dc554b4852781cbc939fe58d5781a2284c8c459b66396381a4222cdb484c72aeb1c0d0652d451b741dd90331d21358a940cc74dc6c49cb352e1697a462bec7a2cbfd4caba5e7fb6c5aa46c7486363fd4742d230e65ca3721999632a3232c7274cd4b0b55d95aa5a732f28aacaa6a8bfe0773)
(br 215
(br 185 (k 6 15 0x2ed6958d578a9feb7aa299a430349c5bd27819fea392184c8c8a8b7c0cc7486c6574db40d215d90331cdb5443aad4e156c6c5bd33a3a4e819ff0b) (br 141 (k 5 10 0x364cf42c31d2140d06dd937631323a9621d56a36e4648d06708d6ad1b690a06bb) (br 145 (k 3 5 0x1535acff4bd47) (br 147 (k 2 2 0x40cc3) (k 5 15 0x9b63aef5309f13e6f92641a1cad58d512a74785cfd5f55cff05dc554d446072f)))))
(br 221
(br 185 (k 6 12 0xdb4fcbb8aa9699a4e90c0c26cdb81c8c6ca9a33d5a31cdb40d7631ec627edb99a431b336a3abe51dff0b) (br 141 (k 4 8 0xa998e5756381a434b207452166dd04a5ad33f) (k 6 15 0xffc98b6a8282a5b3f57ca5bfea62bab4cfd53c1c2d2f58cc30db2ed3f8aa5a9093f4861693c0c9494b85a8f23)))
(br 227
(br 185 (k 6 12 0x15393a8f0b3fd2f30c7fb6c90ccc1771548d2197a169995393c0c4452781cfc919275d899a835d4fd5153521c6881a432f49ec71b) (k 7 15 0x1535c5354bd473fd274fc8db0693b6cc348c8d8e64550b6d9764594e46f0e619bf0313f51e1681947918a8aa72f57d274fe368315349d838592d2d6a6cbd214fd278189797693c0d2136d47918db40d218d9ac81aa657e167fa46b3))
(br 185 (br 141 (k 6 11 0x3654d4cd2142c6da069398f632c6a5aa6c3963136b1c0cc736eae2432fb7953484c7af90393aec40ca931cdb918755a9c2ad) (br 133 (k 6 10 0x5dcbbcd4db12c90a2a6fd8c81a66909214ce96a2a8ea9c9ca39be63a4ea9d7c33a469994b49d335c606ff) (br 145 (k 4 9 0xdb17635916b59b7033fd4724309) (k 5 15 0x1271769f9535656355c6b22cdb2ee2a272b1cbd6f4f696a89712ed3999a4e4be4303)))) (br 141 (k 6 13 0x10b2a6c994661a06919c2ad58caba4e81aec458a96da42639712651181a7e8304c94a58ab60663a4240d766b20690ac66395731d2740d769b) (br 145 (k 5 11 0x6b0ffa5aa68b1b29b36cbb33c26e964850393a8f0b24ea3c4509) (k 7 15 0xa98d659ac62d4b92b454d8e5b8ce51a7c5689f41d8e7e0db41d8d930b326d6320e7e6de0e4e222bbd4e8f0b4bc14635d2e1659a4eff30ca9a9a54d3f8aac64be96aba5a9084dc452d2b53f58d2185a4f03)))))))))
(br 197 (k 7 13 0x111425512a661a968d9b685b2485a069f1598ba5e5167eaf8ff4fdc491a164f98e6d92181a7e4858a59d8c40e4e85aec91a16a5d1c25b3f58d5f3fc519669fc9c51d1e1624e6fc2cff444939b71791927a58a36cc932436348cc31096d98e90a2e8f22e90b1452e466b8d91149c93c86077f) (br 89 (br 203 (k 6 12 0x21684a668b14a752dd51176a59b649cb78596491a96858e14262e4e64fc10aadf95745aa2712968ba4f7915781a46a5a177f) (br 209 (k 4 7 0x3856321727424ff29645d27424ff85a077f) (k 7 15 0x2a288c8cff45d5352ca29ff03176db1fe93c2c9390ba29fec51034250b45855294eaa89c445d5352d0b70927a2a137915345d113fe46a58ff818a9b85093fe177f15345d113fe4681a1648d173fc5dd4d0336c939370b26642d16294eaa89c6e7af))) (br 98 (k 6 12 0x819b29b21ca51219494a30622cd24281b0ca8d1481bfc8191b40e4ea29fe618a517726e22cd514ff30ee7af2068db02bbac61926cc6d3340e4e619037fe8c8b8c1445b6819273364397) (br 185 (k 7 15 0x46cbb30c8b9fedb1feaca8b0311b939feb1c2c24e167f9b6818ff6197ca896e61ae48d8f66da1640cdb448ff3844fa8e8b33551388b75c8db1b681a43632c67526c9f2be8bdc48da66859866db2493ce547bc8ab36cb895b1b42d471176da468d8ff858c951c91a7d3779e0a3c639b631d0b64953b8a724fa8e4255d2ec63a6ac928b712073951ef26b) (br 53 (k 5 10 0x12340d0b18e4fa2e46d5345f065d9b636cff9192352d86445394860779) (k 7 15 0x10b36c61916559b65308b85956619b61fe49c2d1b1cd032ec84b6cc32c8a39931b1fe939170b48cdb14649a46818a348c9345cc340d3230d035791754cc3af8c3425b659d1de4384eab191748cc336d9248cdb4fa6c4863645d764998646d236d9218192954cd53fe1646cc348ca9a8f0b36d1e83)))))))
(br 158 (br 133 (k 5 9 0x13f172ff5f66d712525c992a894a8893b49d334c6130f21e4f992ff) (br 129 (k 6 12 0x1314e44e62b3352c50b7f2f13997a8a7fa629fa970f2d6546de7fa7f231314e61f2716b6054b9cad2a095a93ab31724f21) (br 145 (k 5 13 0x4fd272a649d3b6254d94aa29c89da4e97cd4db4ce630f3fd2125e989c29fc449faa717) (k 6 15 0x4d52145c325398b9174fe1ea29ff3321e9fd2c4a551455174d61f53242a9aec4bd3f545394d53158c499774b4ce1e8a8ff88a4242487cee2edb)))) (br 133 (k 4 5 0xb7d7d4b2fea2c9c91a4eafa770f) (br 145 (k 5 12 0x99aa3035c4db06ca533b55cdb87a4e979ff3554d21) (br 157 (k 4 8 0x21edb4fd354155342521) (k 5 15 0x6c9635156f28b578aaa2157159fa662e4c788a4e90c0cacaa299bfc58d574d53f87a5e90b6d53)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, false), (140, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, false), (140, false), (146, false), (155, false), (161, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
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
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, false), (140, false), (146, false), (155, false), (161, false), (164, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 156 = 1 := hmem (156, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 165 = 0 := hmem (165, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, false), (140, false), (146, false), (155, false), (161, false), (164, false), (167, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 156 = 1 := hmem (156, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 165 = 1 := hmem (165, 1) (by decide)
        simp [hcell]
      · have hcell : c 168 = 0 := hmem (168, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, false), (140, false), (146, false), (155, false), (161, false), (164, false), (167, false), (170, false), (173, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 156 = 1 := hmem (156, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 165 = 1 := hmem (165, 1) (by decide)
        simp [hcell]
      · have hcell : c 168 = 1 := hmem (168, 1) (by decide)
        simp [hcell]
      · have hcell : c 171 = 1 := hmem (171, 1) (by decide)
        simp [hcell]
      · have hcell : c 174 = 0 := hmem (174, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, false), (140, false), (146, false), (155, false), (161, false), (164, false), (167, false), (170, false), (173, false), (176, false)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 156 = 1 := hmem (156, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 165 = 1 := hmem (165, 1) (by decide)
        simp [hcell]
      · have hcell : c 168 = 1 := hmem (168, 1) (by decide)
        simp [hcell]
      · have hcell : c 171 = 1 := hmem (171, 1) (by decide)
        simp [hcell]
      · have hcell : c 174 = 1 := hmem (174, 1) (by decide)
        simp [hcell]
      · have hcell : c 177 = 1 := hmem (177, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2.main
