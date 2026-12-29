import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.R1.H2.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1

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
    ClosedState 116 238 (0xa00040084000000000000000000000000000, 0x2000493c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x800040084000000000000000000000000000, 0x2020493c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x4000040084000000000000000000000000000, 0x2090493c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x800000040084000000000000000000000000000, 0x2490493c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x4000000000040084000000000000000000000000000, 0x92082490493c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x100000000000040084000000000000000000000000000, 0x2492082490493c760000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 99
(br 97
(k 7 15 0x324bb20c508bb5ca5a55452946c91b30f4791515d498fe6cae417d1521542bb16349adc2eaca70aac5d9572d41cf45c956645a76c827aca17469206da8aa84508e240acaa52d4e110628c851ed2d9eae576176e112709364ea7708f20d92a38a3879655dc6441b36a1a5a6151950d2db28c12e5094d56aad)
(br 81 (br 76 (k 5 8 0x5753b4fc7521d0f1124e90e5ca0c3fd31668fa52a4ebf) (br 146 (k 4 8 0x2959282d24305718299309485311ff29) (br 132 (k 6 15 0x4a5113241fe831646743ca92ed125691e2ed96870a1828c16a9f42de0aa6a2264ae4878ea224532fccb6bd7656992a5) (k 3 4 0x131284c119a4394a8b)))) (br 73 (k 6 13 0xee5faec833242a4b7274ab849164c8bb5a82e5767720c70b2c6e152278ca3dc246122c9763055c2525265065ca162e4a95d93d2ed1960e1e64a1c2fd553a892aad06ff) (br 65 (k 6 13 0x525539389d22552ae99a2543d8e29d25cad0be93a76a15d91f0913b5093a55c940ba5f7f8fa7099a9913b55927574cd2ee125ad095c5254d55d7fa2c2b4a913a29aacd515ab7848fa3864acb) (br 161 (k 6 15 0x14c5567ab997e7516a31ab4484954f6121c293a962ad9a635a9274ee4a21c93a5c7f178762387b49d7e49c3dd8ca6bb23c4b91e3f90ecb) (k 6 12 0x4e94245aec2fca61426b56c4592e22ec6535dd4c334e15d8cd3a95a276bb49c2ab275d94c2fc6513d7643847632c7472b6a6ab1c22eea6cb))))))
(br 84
(br 154 (k 7 13 0x7f9af293646ba77210bb1cee65f95b312f29eb4658931334b968e52a49314ee4235c911fc5faec9370ad42d6626488324dc254c9320e42242a364d732ec9353dac9eb6ace88364d5324cab252b516391122cb989921794f59a52973630b9294cd9eb233b27a5caf33190d74528b1aa6d74ee427f84bd7665d25c229481324d3dc5b333) (br 159 (k 6 12 0x29c84922425424a51542c89609621930935d3b90856ca662a314e28ea751a4c98a76574b531652a3b2caaa5216f296b95324e8eab) (br 169 (k 6 11 0x914c49da2a3860a989ff33252b5185b2931bc93a38505448c1246329e95b092da8aa5a7fab699a5e98dac4c5164a5315553d848cf1347dbc8bb555472456a4b4aacc56db59094ecaac166721) (br 174 (k 6 14 0x4a484a4494a2a84a8412a6aa8c7324e52c14c44499e5898a6a9929eae225f79134d0902894a53d8494d4f529252b8ced7216b475fd554a4c96694d4a4c96b897dc46bd366321) (br 179 (k 6 11 0x14e5a8bb23cb72fccb84d8c292bb84a1e425a364d06b59ccaa848b552932692555475e4b5526c6a31765352264abeaadcc34298ced2fa4abf33) (br 184 (k 7 13 0x5aa673d2fc5ecbf999314ee122fd4e4f105569339e9338c98c4c50553905b596a8493b99a2c5d9564254628ce11ccabd99262fd2fc992f4ee66770b199333352b5425695ae9aa38208db635a4d0dae96afaab21) (br 189 (k 6 15 0x2d2afd8d5516aa2884ad33b57d2f4cc41dae0a6a992484c9386fa4f7121339eb86ca1fea72d65349) (k 8 15 0x484731ec832ec66e14a38d5a4c2458ad49912fa49065dccc4269a9ea8eaaaf22aa7328c83d194e1095d94648aaa6bd36661aa5396a4ca8c51a167314639aac30932378a353a0c5ba4c24d77932b67fa76536c6b5cce927709daec914ccd73269a82a52af8bacf569a3905aa8a72d4415070917685b276b1055e6c6b59cca694529592828a72d652a3216949fe9329a64acab59feadcce928b098c269a2134d57edab4af2b58b6b0ba94252d4c4c94f6661c290a62b5163a3ab6b2a5f0920a97dac1652e5455dc156bb195a8799297cce938f))))))))
(br 76
(k 0 0 0x0)
(br 74
(k 8 15 0x295237988902509e452a4eb4a2430cb560912304b52ed63290f244866b0e52e119a28d4e336660ee5a5559ea5a5fa867361b64889ae708e1244f2385122a2a1cdd3b51cb6acea1a8e9dd3499d553103ac454260902c4889529c33d8483eadac14eccd30c6ba1266a84b116ae194891304d5262b18cc844cd6348912938bf54662948a893b114a53d508a74ccc2a7a5fb0db20d25b9424eb0cab225c20f24091a6a8bf3560b094a46aa52c11aa5f9822456a52b8482a526a8d59ea84609ab1990d24384f2448c1224b13865230db214e99916419964f5532fd86d72774717784ada98d56433f)
(br 59
(k 7 14 0x53a98a139850c25064254946666385261ab3153aec26609dcc530a64b88c935da8e54d254cdae184a7274c141aac5d8e6439224d66252894aed4755491669092d5254cdaea30b99a8b594891589c28cb0c418559ae19e768309e488cb5310c5b86e194ce735d82459a98aed261cc6ba0c93858bf518a528c2328e6b8f63b20d868b)
(br 54
(k 6 15 0x58d6d619ae9899a4454999a4a4a61270cf49a8cd2c4bb82a4a3a98a890c95191e489264b8bb5399458a0b1930e338c1285ae4a6da4a4b19d8a14a4c984a62274b17087b2fd868b)
(br 49 (k 6 15 0x19a325ae4a61270866c24e145a249d96ab69534d529354c96ba62326127099a424e14e9094c4d7384c345cf40cacc94ebb24555669aa3345bc24e1648ab14253aec2e49140992a36bdcc649ab19) (br 44 (k 7 15 0x4c5825094a6699e649625c96aa30c9385128cb2c1c2892673d466ce1c252a253d466a6bb0ba5a9c28cb0c99aa68c97e29264a333310c29c911f6762ddae2fa0c284ce735d8b5384a54c5261ccbf1765396e5fa0c938586152c3397ecd2154623cbf0831f54a3a98a82c65868b) (br 39 (br 69 (br 97 (k 3 5 0x32c8f20ca3c64bf) (br 81 (k 4 5 0x1aea5b0498ac46ba62bf) (k 6 15 0x19d6d1ed4a469224994ebb1c2b12fc20d9a5899e5f98aab16255a5c5596231542c10ab2fe126b9c29d))) (k 6 12 0x2663794e929855f4a53852984a244cd25176949830944e5c848e192a673d0d7518d75598f24b535ddcc6096264a8f19276a3a32c3)) (br 34 (k 6 12 0x8342c930cb29ca35da8e4199246587670e11c8ca5567a2ecc935ee641633531496baaa64cfc649066b884aecd7556da38451b04c9328c324ca33d8c92c4cd4c54e8b) (k 8 15 0x106bb32cc30aae0e7a2d53db693d3292223cb720c9328ee64156b5747d30e33531553251261909385315b67a554c9b99478ccfc649c21ae5bc25291e4c9b98a52c4c92847b212649c385162508f66724d2d9e8b1adacd0ab5096e60992d72fa144669d69a528b594c2458956e144864c2484db455b5cc32c4e14c57e244cd0c566a62b120ac114a62b26328b0cf3249ea32d7518d73259654d196193330c44a329e8a532d4d7620c730d7668c24297ea324c465ae38592cb1424b89d464c9304ca53aec118f65fb0d163b)))))))))))
  · exact (br 133
(br 139
(br 111 (k 4 9 0x615974f5765f97156c2464b3420d76b9) (br 99 (k 5 8 0x499962053555a7cb317ebb2762f93b2fd66c9182ad) (k 8 15 0x17e4393eb5d4d8719da305d9ed66a9ad64785b70e8753e86252b318cb68b6b5d4fa1aecce35d5506713ca7a1b2649aa6bb39d2c9d8b3c9896b2da72777f5aea76f1454ed3525a486769adfc2fcad948ad9dd0d6b5dd8c5395315396a96a2a869ad8d7620ede7f29e9aa76176872534f2aa7316667956c98f73ba5af6970911cd934ec4f68664ae566678ad2453b294cd65956326530b327cbfa9a6f6b166b193e4999d16286a9aacff3f)))
(br 99
(br 127
(k 6 12 0x5cd4b1c26c832d7e9ed4d7350e8e51c70cf5732fec6750fa458a3146ab2ba935f8a1aacbe4252565a7c4a4a584a4a2cd6a2cd32ad2a6918a52e5464f566c9)
(br 61
(k 7 15 0x50cd232c821b8c92a9232b4a32cc961127d9da4e48cb32f9432cc5d12ca348d0e43cbb27ce70915d36662a893749d31365358888496a6faa449d1c754464264a94398ee2fd461cd2659ae459963192b350e920a58496a92aec498569f32642e1)
(br 193
(k 6 12 0x1322fd1605d206fea197cbf5589e97f0965a7c24eb322ccb9e8cb4488b59ee70f1234449943931284d94459a27a98c454a5cab458d2345946c9)
(br 182
(k 7 15 0xcd0a76349cccaf62b52ab38bf2b543a4ae2384cd49ed6c3a643362252a4264982324c13ed74336229099228aada865f8d6a35cb7c524b9cc5294edc22acbb5c55590ad490855e2da30ec6b2cc94a272ea1850aec44a7cc9c28afa8eb2a52a2d8c32d2696905acd4cb32c7439e98b0bf9f49d635c49399321b9893a7c70aecc95f8a2ca475173050cb113255b09)
(br 204 (br 39 (k 6 10 0x6595632d232fa4e43cb1b66bb27a9f3988924f3d43c2450912549b22864264b34518b3479325a9beb908a61ca64c96ae1) (br 17 (k 6 13 0x5c5552ec4ca22ad438a9304c9258aa48cb32fc245daaa4f9cc4c95264a42cd099518b55d966b90ab2ce12458ab9296ae1) (k 7 15 0x334b93843267ab997e44911568a332cab2cc364c5714fd21228a92b4c929c24226135d0e62f8c9385661cd56990e63259a31572df0738497270ad4176871665f3261243cbb398a337c992d493192b35c8c92d59a28a96c2499494b1ad5c265))) (br 50 (br 237 (br 215 (k 5 10 0x8c5350ccb09f709826c93588a428715665843a19665f131878ea4f9cc4c5215196727) (k 6 15 0x9ba7ea6a5a9e8e24f5234de222ecc990c25450be398fb3114659c9c2fd46918e649966b9242cd126a1a4632566e1)) (br 215 (k 6 12 0x116a32dd4337c530dccb15a28d3e485312e4d95da1c2eca631a4637d9654d7358d165997c6ca622e4a9365763a93e731922cccb848b35a9354864a485bf27) (k 7 15 0x24e9d89f2b4bb43896354aa2ccbe64c2487976732126c9927d0d536662366226489f2251132642a51091f4992fd462dd2659ae4326426ca6288b3488a6228b63495432ce9232ece117634949ea4b432ce42e1))) (k 5 13 0xb32125cab6359665f8bf3e8b34ca8da710e48535b1d0c50d7655b7cb1a4e8797ecb)))))))
(br 144
(br 69
(k 7 13 0x13b4d53f2fcb99be4f573b68a327889488ae1676b0fe9fdfcb728cdf3296b2dca34e97f5304fcecbf28f2717f63a9b326fa3cc1912336e65f92737c6bcf4bfa9aac58c58aed9ab899220c9f32612255c254c5b8f76364d8725ca990549d2daf29)
(br 111 (k 7 12 0x2123c97353d035319253d033f2a6a18ec33976648891774f5cd024f1711fd464243119d2d5d9265929e55b0ab9884b5e33aecc9245526312219e8e3a9925d9b41fd46358e63d8a341ae6499dc4894a4ed2d614cb2dcbf8499a95) (br 147 (br 146 (k 4 5 0x1af8329eb997f532929da7ab3) (k 7 15 0x554bb182c392a59a8cafa96aaae6608f262549ba97360c60a8cb3a78b3ca94753f0e51d3fbc953b59f4518c3aacbb4193b4c53d6586092aa3d1b2658cd73270620c73b994f2ad73a99294ed3d59c24a985fd4d9627cbb518338a665b26bfb5c9728cbb55566b5)) (br 159 (k 7 14 0xb752d9319a21ca5246122ab4f3e85fae4cd5396aa32c628e125a90c2aaa3993091667d0bf5c99aa72d5464f0b95199629d565b1aa2d4e194956671634194f29d3e53d2273064c24cdc29099e97e27d6a7f) (br 177 (br 165 (k 5 8 0x424424a75db0729176a7dbc68d739ddf49e97f53) (br 63 (k 4 7 0x13d51c43ae65f93f4354c5fb0aa3) (k 8 15 0x59c3313b54d4f6584fc25795754fa193c4a4a993f3b50e12b59534d53b50d6aa7dbc5f6a653c9e318da20c9318d2b9f0c28ee5fa7b092d45c99aa726a94d3c9e33a53173712ac3e13b8b07c8496aabc394fb7a8c8499a2529ec25795ac82aab5d1bd4f252be8b555db450d55525474c612bcad6a78df995d99c2fa94ced531764793f4384943bc93dca93d5cc0e2ecd703bc2576489ae810f854c955da24775cd4fb78c7902a793c5d91e631dc9f33b3e73))) (k 7 13 0x13b51d5319753ea628ea7a8f463d93c5baff7312d51966b9a5c668c64a566b9ada6729a98ae694a6a19b852fd73a18b9c24d4ae7259d9734a5435253526b55a7dbc59a9e4f498a769adbea6a3e7c5cd539da6a495314d492ceedf9316e324d7598f623cb75586a972bea52c9acc3698b731aea7d0c29ad65bd4d762a6b9aecab3f844a7b3b0a6a1a1cbf53d474b))))))
(br 154
(br 84 (k 6 14 0x13f1e4166b9a44bf338bf458f27fac429c812857229d9a7f8cd2fdaf2927a5885ed06c5d3c5dae26bd7652c10df94d24c91274fe9e22c412048910f45cc529ae9294c5bed9) (k 7 15 0x304892841aea72d58244ca498a52b10bb2fccd6fb6422559324d94a439a0cba9f482d269e43ca4c9e4a22252ae479565295256a246bb4fd4e9f0cd24549608a535ccd8889f294cd35db26492725dfe8b1224596a5394fa2aba9685cb649e9536bca51116f9db2691acf318797f55549444c9125aca0a30b664e2e4a55d67eb3))
(br 89
(br 159 (k 6 12 0x10f32993092133b385271432dd7270916424a5146a1ae61e4c54d516aa2c5934f0a393ae2aa865c24a54c61e295933d091266126c96e6784bb04cf265c26494aad2d65b8c95564e29546bf) (br 147 (k 6 14 0x52d834f4a6aca9ec2470992b2c9435cc9c1d3c196d714665aecc9c68b5a4b5952d055d5855ccbf53eaa425794957353e1f5311684982ba93b56d75664adb33c331abfe0e935d) (br 135 (k 6 11 0x52d5f25296d6c9ea8b3b64d4325a92922528912968a2133d5c832b0648c26764f5434469f53326ad94553ea767252516a75d) (br 183 (k 6 12 0x29f6b2dd4324aa58fa5a90552c952fe12494d79695353ecebb13b5da9e6714f5cd76732eaa4d742934f5c9fea3) (br 195 (k 0 0 0x0) (k 7 15 0xa9b674b5dcff2769b8cba986481f33cbf21cb76bd4c3dad629aa6bba5e7c5d82dea6d7296bbcf9cca794f658bb1cc5323d43a593ca2a524dd2916ba5ecd3b50d766719633856a8b314ed434b53d4a44799f63ed65bd4c2b51e5bd9c48d76969704ad4e125c8ad4f47353c6aa1cbf992a2a94a7ae696a3))))))
(br 84
(br 169 (k 6 11 0x30484dc4b1196e1364a78cb56cc470a129124e87882a245b9dcad2973d849094c5295a94b43ed643e9e29e56cc4a1245bf49) (br 174 (k 5 8 0xbca7b091ab314a428612609b23fe524a4d598a8749) (br 179 (k 6 13 0xcb12965a0cab16eb5b667364c5296264a526ca8c94a7b2321e1ab09304d932529518a3218ab22c5ca8c87a0cc6398a31cf2628c7358d6f37f0749) (br 164 (br 161 (k 3 4 0x1294fc96ab4bf) (br 193 (k 4 6 0x1168332c7313eaa92256992a3) (br 201 (k 4 7 0x262a32b4afad6b1963add2c84a5298c14bf) (k 7 15 0x8297ecb2ac8b0d5324eead8c95397e65a8c6fab6458772fccb5190c6a91e55916295465325a878ac95a9ea0a5fc24a72eb4f19294b7c6aade7fdaec683098c254f5ad062af16659cc4c4c94a6c69329e8794f5ac9f4fd4620c3b2accb3993f28d27b3)))) (k 6 12 0x51d7f65a2a9a304e19ec2427b4584a5ac95a4324ad8499a5c96343cc92b54215a5fc253bb88cd5886a96b8b1b4ab22dc329364659562accb418e615a5fa8c73d98ad498659174f2fcadc1b2731)))))
(k 6 11 0x194a51cd6eb5a0cb1a9e52c8c1959a3e94a5c99e16ab95fa8c5c94e5fa4c458e62e4b51dc88afd46d38a3338539ce86ab0bf17e55a0c649b5498493b378cd2754ecb)))))))
(br 145
(br 139
(br 101 (k 7 13 0x1294e53b2124a5c266a773f61cbab6e3698a9d85d61266a1c7099a84d3d3bb784f68a6acecb79ab4bc3aec9d93b5dccc8898219a5faed3970b1c2fe125559adf2964786e94b0e0d627a1cbf17e7e4a50928440b25bec3) (br 97 (br 93 (k 4 6 0x2548b077359067b0d641b7d43) (k 6 15 0x13f31c7b27edf092a229162c4b16c7b6f8df4e4b3998e62b58e1ec752446facc6b45d2c6fa6a232df22e6663a875b0b36f82ce8adf1ec6fa3d164558f3b)) (k 7 14 0x35a776b52c8f15b70a7684972c733e2534b33b0e3850963a7e26e63dac8f5fc568b06cafe1220d72df2320ce60a1d9f25288ddc2c567acd8d7218ab9a78b928b194e6760da99d2c63a6e21c6b33b762b4811acf621cb1bfd649cc449ca972950dc2565670e1a2a2296dd4baa965fedc446ea2b12ab39435fa0c4a97f33848baa666b29d9abb)))
(br 154
(k 7 14 0x5dae4c3334669525db845d89531d862edc233253b2d7b2ed9b29070d3d3d659755d9755ad4d0b327cc7b7ad75155466aea9ed74bad8e77310b930eb25668a70ace31d9b3911231d0f28a63aeccbac863b86726cc5430422c6f30d46d9386c616665986c7b78a3bd8a330e66ff)
(br 159
(br 97 (k 5 8 0x37ca997294adf4b1be1935345dac37d6f3b10659b36a5a76c7) (br 101 (k 5 9 0x152639672fd061aaa931c82354c7444da99c244450263b344a5395498ee1) (br 157 (k 6 15 0x29c8ab1c31cdf8ca2a132a359d4b21c956dc4892d33849c2b3084a2aa343d664a9be6b04e612b3254a945546879833356d4558e8318e51484ca5668b) (k 5 9 0xb304b59c24cd38429d9a4890e528a996e37ef6a5c2431cce2996eb5b85668b0439c36b52d666b))))
(br 169
(br 84 (k 5 9 0x2128ca2abb1c2cb043aec45b3c9d849fe8aa1eb3) (br 79 (k 4 6 0x2eca59092136f2864f5da1eb3) (k 8 15 0x22ab7b2c735ed5b109455474b17206f27adf2f0eea32ea878487097f3352e228aaec9882faed4b32c7984a2adf212a5af653eb70f0c328d55b7a1e1fe5fa8c7324c232ce9664d6f1bf7b58c2fd3a30d463353d50e646f96a3357584db484a7a98a326545576304e146596c717320d5b61976658464662a5edfe232c34c44ceb2b3997a5c24e11c28cc5463bfd668b11625a9651cad65884a2aa15d827a2c5b0dd6f28c65ab6a595ac737d0f08717d3384aed6695)))
(br 184 (k 6 12 0xd93147f2627fd6c8a98b3b52ca2a127fa2c3dad645a96932229e93b56ee633d5a8cb0c5ca123156d52aeccb2b69da9628d165ad395bd5b52d3b6182b506d0adb09465155d8e14259767) (br 189 (k 6 11 0xb33842b51959cec4b0ff384b75b15da88b960a22709eca29099d99a70a0c519fe6694a889c28b172669fe932126694a45542889c2bb) (br 194 (k 5 9 0x4a457632948994ee126cd449484f3fe12a12d65997665c442ea9d29576e1) (br 199 (k 6 11 0x1475b52c8b2dea5b0c8aaec54a12cb0a7a2aa3ad91643f163fe9656d4b618a530d095d8a9305975d) (br 204 (k 6 9 0x30c519ec9316b61a2c56d39556ba45a1eb314242652285926a8b1b0fbb5ae2270aec8c982849aa889c2cb) (k 8 15 0x2136d464a5bfd834543e9661fc84a336d714ff6187d2d59645576951064788aa8cc53d867a2aa39d91533cc3a58c12b267b0cbf4595b22d4b49828cb75b22c8a98b3b22b4b598c9212810f6b6c4440cc4b6a85155d919305975d0e16dcf69d8d933d46a5926424d5294e16584266250d75155daa44596561a12928a5db456bfd83455023642d4c594a226ab04a13852a424b55494d22c7fd6cada874b07751cec45a76a598ab31513d909b68ca8aaec54a2250982cbaeeb4b5adea58a9304e1658a3b2d8b4990f2b6a5a775d6191521232d9a5fd7577a3))))))))))
(br 101
(br 153
(br 139 (k 7 14 0x13f4649d9864f4956ba744f5c24f6128ca73450c327a3c67d3f13daf3705f84a762b5c26691961a5c53539a291e9b93b2de449aae14b99c384a95fa322233d225196b890cf5852feaa464a93349ba2e727303324c9ea725fddc2860a3595355571409ce121ab099d839b1662c969dcf5bb27a2593f97162ad2fdc212e81515396686b3343599c4f2dea76baeca299adf) (br 154 (k 6 9 0x4e54916f54458b55c29cc3c27521335c22a6e149ccd549622a6e1544c360c1448982459661ab0f2b5713c8a56a4d7448d7648d522e7311) (br 130 (k 7 15 0x109564a946422c97165c28c981645710bf53d9e46aa69eb8427dc287a94cd4c51954d255d1c259cb31fc8b187458fe9f1466099ec619a9f2fc93e14c31ab4faa9190bf84a4e70a745455fb188956553aacdc70b557721) (br 166 (k 4 5 0xb894f90a7f0924245a6e4dd6711) (br 136 (k 5 8 0x274cd2baaf9562974959d5f9b8ab3855fa9acc9c9924495f273719e8d554e9e2557f21) (br 144 (k 5 9 0xd554d915f4187714e5626099214ea92c5ab191c264a7b09) (br 159 (k 4 7 0xa899b094953110f54545588d76a99319) (k 5 15 0x9ec246a9ae64c645c53d25d39548a9245aaa8a62509824f4c36489ec24cd70d24a4d9d5d))))))))
(br 157
(br 140
(k 7 14 0xa716294a126a99232505a4acc4898253cdf4267ea904894f6b30d0921251dbd3a29cdf5582ee0a64c248b109aca932737e6e2c5ab2114615248522bb1236f25d274fe12115b8cfe9f53165a2953b7a7222e7e6fc5c2428984982c7)
(br 68
(br 161 (k 5 12 0x9ca521c26ac25392b52963d25534d44a55349c5be136337d4f82c84426f69c9bf17) (br 81 (k 4 6 0x20a48c8454951639055352990c24c9) (k 7 15 0x18e2ed6f4fcc74e6421935d2d490a7f0937cc64853f31c9f219214fca61aa949ff091bd076327e4b921938b1ade93a7ccf2dc6f25c875d9be638952a4c718e8b49d3f18f6341870a12bb2c6912129ad54e753)))
(br 158 (k 6 10 0x37c64aa260a122ed2770d24949c27fcd4608aa977094552570b1c64a923261321153243435d8b330d8745909639bf17) (br 86 (k 6 11 0x58ca4e1252a4a72848bb4fdc264acc425159f9669f143539767f870c14d71e53aa92724b9094e5766fc5c8494ac7) (br 41 (k 5 10 0x8d30c64a8c4f937575669aaa654c838baec54992cf31487909949066193fa99ff4f) (br 50 (br 203 (k 5 13 0xbb314cf54c1856554470a0a9d84a7294992384c98a84eb8529304c935864c250f45d9e3258b85) (br 212 (k 5 11 0x10f041552e14a4948c2469fec13270ab324282d8c48582638a2c253954a8c64a2ec3) (br 221 (k 6 15 0x485394a4385054e872948c9308af491394eb1ab2a53c1182549c47090290a52609926b1c31525270992cf314518c63998a67986a994d4e4e34f) (k 7 13 0x4a4c132454a8c94b3d530e194a129c939b69c4aca4248612486529c8a94a42760a66b8453a2a62b04c9a48c92a5714255124262ca4549928798b3919260a12a88c59ca5229242a8a129ca5391e08a913a94a8aa8c2539324e3852b26a8c8a740c385565764ea94538eacd70929608b34d51748593cd)))) (k 7 13 0x6fa12b4929679feb31bea322f4327f5330c84a4242521c5909948a34fd0f6a8c5639fe2ed3f324d7a990418e6fa347fda4cf5990fa193f1926b906a645d860b1fea18c7518c9ca92967aa63fd43162a330d9533c9fd4c5e1d)))))))
(br 169
(k 7 14 0x109334ff22e9f14aad51c8489f2ccc788959334c78ba6b3f12da786f35f6e45d2d4b9114d6de12da790f7b63aec35cc9556123fd6a0bf90c164a2ccad61c9c415292461264b7c96a5222294a5ab32a494a7e6f9764bc5cc756888ab456a8e9145776213174144270729c2888a43095143262e2938f82a8e3262383212424c34c6222234982a8f6d4567a27cc72a438587175f85ab1dff4b)
(br 173
(k 6 12 0xff4fc44692b3182529c2c7192b8aaa1b94f59859a2dae4fc9761c5c414ff598df9a9114d67e09ba1e96bb4fcdf8b98e27f3531c70a12bb9af17448c745e322ee61c5c70b1d7f43)
(br 177
(k 7 15 0x9ea4e66c44acaea829674919288a733514788a0a20b29849c226a8157505399093f9864457d5652951e4e4453551d1963c842ba9f484c7889112fe6b3f137888a994864904d52d46a96b5f16a32a9e6aaab1151ca3ab3152d6a7987059092926305599211671122282ca692444c13858e2528b49caeb1dff4b)
(br 181
(k 6 10 0x13f112fa9b95663c5d473fc56ab2a79ae4f622a68d782accc312143d3e59a6a0a74f967119f86aaed3f37e2e18b8ba8e92b84669426a94f88a9b0949d8e31dff43)
(br 189
(br 161 (k 6 13 0x14743f16a296f5169e2eeeecd090a72bb8ba929f98e87b844a506ba92945f16a79394fcb3526ef09040c5ca95d946a5a1ea3b5c90947ae98e9fc9c63a6aff) (br 89 (k 3 5 0x9bd252144529) (k 6 15 0x35c908cd94a6ed1a2c9ba5a95094a2d0f64d11a79ae9f12d64d378ba52a3aa494d75492b294a8f3f14ac73fc35d4790a7e3058ea3)))
(br 193 (br 135 (k 2 3 0xa3cfd67) (br 165 (br 99 (k 2 3 0xff304e1) (k 6 15 0x1050c66f9294dd17212429f222a6acc88a8f3f1254e68a4786689d4fc9f6ba4e5219b2929a6e2524e89d43a4d2e21cc64a4d562e865146bca464a7adba5d86554459533920ad7399092cc94b0dbf17)) (k 4 5 0x14f61c31e22354c78bcfc94a9aa3a0adf))) (br 197 (k 7 15 0x25c9f31d3f366a39fe4449bc5d3f31d473fd27932226357f5c48332652a386346521575522434b49d0f4f9116385ac3e6a31f0915d29d3e63c45359f8a5a4c730a739aec56b1cdf8bd0c192df27a94a2e2e87a6ac3) (k 8 14 0x53c8b98f5f5fcff20a1af2951cab908ff63855c454d51e7ea3242366e14243576645b5e2e4fd3d4de22a690924e849ec2bed73169e9ea8a98a12a79490549c949ae93ab494d3f26b30a7a7a970d79ca5a9ea528b8b91751d299f96f2ad29909fec312761e9e4fcff16a9f9872743efe18abab273f61cbb49eeeaf84a547939466f91151d8f2118e6f9ff3545c3156d49efe4d6df3fd59354854f22edf14790c9cbfade4f6ef3f2929fc3f964fcae94f9f98f1116d53e43050b699ebe53cc315b934ba7e639be27b455f4c335f0f173fe9743))))))))))
(br 97
(br 153
(br 89 (k 7 15 0xee5f877358f69d8bf55a4455d8c2ad3a6cce4478b69796e2fcd64bd56830ff4bed6a5b5c1f89ca756e408f60b556c9e93d4d1e2fc7723c7b5584d5b293a3cc12de8a4d4c12d5fe8b23251553a58b75ac3265eb58ee764e4c935d16244d755a5c444b94c521276a2c6490a338d488eaaa8795467256b7ca995952d055f44256e6fd4d5d273354fe770f) (br 144 (k 6 11 0x23c47aac5c9564d67a52c88cf6a6a785dac4c98ca049ea9e5f8bf4eafa4091e2fd3d55a329517e7094211f3d1dcbf22f19a988f28c8ca1247a0d568b) (br 139 (br 69 (k 5 10 0x2744e9396c96a2b49d444c12d4abc38ad325391ad553f92e8f) (br 74 (k 5 9 0x1631d49727abb35ca6c24b1976569af1111155aa6a2c64e1) (br 54 (k 4 5 0x4f4ad1723d91e12f2f23d5677) (k 7 15 0x2aaa18f647cf573222849c229d766fab44b977190b129ca15d860a5abb5c850aed562ec5b5153b2ad2e1ac3b5cc833986092eab4ec7347858d2d5d93c4316c3761c8f4fc2e1cc8f1f840956bb3d8d9445194e5be77)))) (k 5 6 0x1e4e1305592c48793d1ae771aebf399554ee9ed9))))
(br 165 (k 7 13 0x1732b53d27b491c294a7225d938525237ea77159c39a9e5ad74559163b95aa7cfc3b8c93862a9ea9e35ce153e0b212529e856b24e18a8bb2b60ac70bb2b4d7ac856b84b14085337d9262c6b14d973254b1725282a7e14ebb11e3285e298be97102df8b8a2ade55a5c94b7d0f599fe32475222ad2ed0f3fd8f43) (br 169 (br 157 (br 139 (k 4 6 0x24229aec4bd7763242df1be529933f) (br 144 (k 4 7 0x8cb246fa7aa7a32bb35c645098ca7b63) (k 6 15 0xd93852906ca52849225a9cdab13a489825b878b716b275fd93458b71162dc3ec612ab79f884c3c912b5beb3182988326a240982a7c64e14c505b690f554c92b5311d4cfc1951465313862ac7))) (k 6 11 0x2de939fec7484b30bf2d9475b0e63f82cce6d751cad9398e2d946ab1934664214c4f1945f63a2ebb)) (br 173 (k 6 12 0x22c5bb7cd8919a48e2b068ad270ab8909466ce9fb1c4a52a1b31563cd431ec6465be9fc5c102ad37c974fe2e2b48f638c725d664fcb8a7ec70ad6392e9cace3237d2728d7f43) (br 157 (k 8 15 0xa7a546fa1e37d274a6c6a1d24a4e8c516c66f8b75acdf9fe142c4bfad7599fdc45ad7422c48b7d6b9fd9c948ee3667eb38275296c9825ac3d3f0b655a5cdf599454a448df517351095593a5ca529ea9e1727753e0a5f469d6281324c12e6332126270839b655d608832b417d72419c2bb1c22ea6acf0ca87a0a8ca9ed93d89d30470aa217664cf5192b53a679b27b279495c53f18290c6505b6919414c92bb0f2b4909b275262909c2cfc18525214e9b25db24565b335243053862ac717315b6f53d8e1dc56dbc8c95ac71768bb189eb6456ce4b11929cc65216f831856df14e7f17) (k 6 13 0xa6a42a4a6a7fb1c63cfc09e2f91eb322e9aa55216f83acfd6f4b8b35264e2c629a32284e68318250ab58e51aac2233d53d196ad9337d276de42233212135d4d58e08156a32a798f6337e2ebb))))))
(br 93
(br 161
(br 157 (k 7 13 0x21293ebc915b431aa62d66fc65972b5662cd3f492929cd746f86498ca91194f4d653a7c64d4cbaa92b38492914e929be650c65493ea9a245ce125664b971bf1982c844e61f3523290aba2b24f11ca91bc9f29e129c80f9578710653a2444e5cadb19bf1710940a72909c212f4f6128121242517b1a4f21544848a7c26422ce5ee13d9214a6dac7) (k 7 15 0x59cbc4244faf659c957d544cdacad62f70920a7098ca929eb397c840ab4f8c6d192a59c1642aed3427449ee6848892a293afe0a4ba7c44a9e9ea042fe6eb390860c86bb110e188a1e2e45cc3eb2a29ae66cd4bbb166b8d7386fa28b3d2b542424e13a9095d4c1212ba983375159b17))
(br 165
(k 8 15 0x14d6354c3850535612949925be1e8a9252eaa4c24dfa9acc9b87d6aaa60fb5d29c5ca62b4a932537e0a14ea358d532cc53ac6a9d7ca9ac74984c8437e0a334a38ab1c29b2e569ae4853942515213850c7b5adf4f2b4d99bf3d5992f2b5a74f4dfa9c5c4c60a1729b9ab0932515445052766fa5e88a2b535995357ece446ba4b4b5d256d534b8cec84ab293a9f110a8e3555449273370a5656d49d3bb9c144f53970a624dd9a6bc564268d9f1713261232559a292f668ad4f4bf70e2c3b987299661df2e568df9ecec4bdc23654a6ab5e2f33)
(br 169
(br 163 (k 0 0 0x0) (br 157 (k 8 15 0xc951acca796351c851769c424c1546f6b1cbc8bb7c20aa338484dfca7a66b1cbcdf5993d415199093337e2e365292125c6c6bab2281117ac9925ba6ac126aaea7aa794d8cc8499abb31e299446642d3860aa254ded6397a2e6f8709824eacc9527c4eaa46fc5c45d356094953d1990a63c5328e437e0a105c9aea2a65e5bcce325fcdf8bdb482a32424b5b1a1e30a372cc909212ce136f2d5255ed0fbf90fd3821c97848c23eacc193091f5669f25498cd4a9518a7acc95242a7a32bdac717212a9979172cdbe910d9464b7939635459a25e5bd65894c5515a5c315) (br 139 (k 6 13 0x66d5b27a8c97e25ab1ddd673f9775656335ede4bdac12ccf1fd6fb5f3c6bac7bb2ee6be9c299550ff8b67ce609ccf2fcb3b18aa99f9f0df6f2aa9693cbf6bcbcdf) (k 7 15 0x384c92b4d941433ce184a2a37c4bdc25f1c2849cc6fddc84a326fc9e0ab32634d25412f6b59b4e8b29e356328a85364d2f12fb1ae3190a651a5ebf37e0b210b32a5469f115575025fa7aa795b17e4b89e48a8da712e93dac2792f2f37d15598bf4f54f146cd87eb5accb74fc4470aa2908a4a1e82a4622365595262b35))))
(br 173
(br 99 (k 5 9 0xc99eca891c832bab8dcc418a4c24df51d8c41572714c557d4a939c2b35b515) (br 139 (k 6 10 0x11929d15bf8ce3da5f6337c4ed716c8bf7085fb0b494dd4d51612166b917e9d355354de224ed375163333) (br 89 (k 5 15 0xa7cbcb19aa0a8cae5454dc28a94b4e60a6270d6494a55054be92526e33b277671359da6f5d) (k 5 8 0x4d40d54a74749548a9b3a8c26a5f8ad464bf828d797d255333))))
(br 153
(br 139 (k 8 14 0x14cb38292a5fd8c84ab2709ae42429b345397ed7558930d67b2cc4ea129685c3dadacc942be99d72272afaab09384d76a81aeee399fd630fed71ae679bdac6b8969d87e4ec4deb2a2a9aae9946be6515338849c377272aacec599ccf7a72beb3af65ed6f5154dc59595158b5ec53d7dae2b2424cd2c70b45243552db4d466c65d563614ad0b3aca92b1a9b8741519556772f177a4949b3abaaf85cddd5f33545a694d576779312d5ca76df) (br 154 (k 6 11 0xc10a766572a2b849d99b49544182b9336aa9daa3210b1524cd709b26a8cd9cc3c90992be9566ca8a9c8d5a4c54939aa4e8a792253a7ca7a929eacd7311) (br 89 (br 174 (k 3 7 0xa8b322a982b94dd45) (br 179 (k 4 5 0x5655f4bd6b1635ae933b) (br 184 (k 4 6 0x9ddf54920b6f292a6a0a6d676d520b45) (br 189 (k 5 11 0x5656fb9ada9ca7aa7cec324d5386774912fa4c14355a7a4a6f11) (k 6 15 0xa8c14bbac611759b5a5f4913158c6a9732182a8a87d3452572525aa2d7499bb0b11322a6ada9ea9e06fe6eb2c9b4264997b5dbd7da4927a2860962d5d697d2e5b5d18d55170b3b))))) (k 8 14 0x28c950cf2fdc248a32508916ca63050ad84a0a53d671db7629cbcafaf6b596bb1b3e0d5b5d66a21ab09334e12e6922fab68893270b51574a8cf4b197db5d2427daab7d3e220c7dae0aafaac555492ae0b6f19328d6b82ae4d5a6909525192b2aea9aa8df43060a84dbc3060ab9081324c6424c154ace5cc5329d3ed59da5a5cd4f276a8a72a7dec5244ed3d026314f40d9c82aba5452d575495554f409dc29ad5849ae66a565f21))))
(br 185
(br 154 (k 4 7 0xa31beb14f4cd24a6fc1422ed6aea9e5a9bf15) (br 144 (br 177 (k 4 8 0x16a3556f31d061593daf9594f6eb09) (br 147 (k 3 4 0x18284d6547) (k 6 15 0x4bc4f6125aa4aa7a2ab699c9723266d7f2ce136f17f28cb7ace122135951e4bb72baa8a9eb388cd655153ef79f14f51d39bde4cc70c90ae12df))) (k 4 7 0x42498942a8d75715b515)))
(br 177 (k 7 13 0x3878ab6b1c2de125aad7214d5171bea735c09fa322c9f909159a8539ccd78b94c2125a94e7790a6a6b929255352993e63a8c4853719e2e28e12455054a4ba945a4c270a0ef375bd7d51529298bac25159e8a4c24df0dfa4a8b17149849bec78c8c756acc252b7c256b908fa4252a458a4c24a722d669a95970d49187a4aba4654d6f6b36f029ada53dbcabbf8ce3d90997d162e0f70945d6d22d8e83) (br 89 (br 201 (k 5 10 0xa4b54526128acbc95293052c5352728ca9f172baafa9a57e32a798e53dbf21) (br 233 (k 5 11 0x516924a53790a6b7b2425acc737e329aa2e5160aafdbcb59bf271bf0f) (br 139 (k 3 5 0x5754fb7eccdf) (k 7 15 0x18e2f6b7c2525a29099ca2a424b553e1e4264e22ac722ad54dd29d1d2487929326f6979beb587b5b51563d74b134e6f88cdeefa5ed599ba526386fc655f416de57d194f54d93c84568a35fcdf878d54dcc75162b35)))) (k 6 15 0x305024646788e244ee53c256718ef619f566f8cba33b725c40b7d6fc9c843bace6b8bda4f0959d060ef0929aa43ea6a90a7c1acf61ec8e2430919c9d13a47c5ada8a8908b93dc2506c7)))))))))
(br 127 (k 6 10 0xc92229d455272126b9928b4ec5697e93d6c608c14b8c9458a722c5393b3b51d24526229cd7435d2e45aa22fcd72acb988a7335) (br 112 (k 6 15 0x1054ed355246b9aa67855d8c84d54d74e4a90f64aad67a274b1cb8a7244a92c4cf29848b04d73b97e7309f2ac912b5822e5ae64a5c1ecb725c67a768a558530fda72dea68b) (br 107 (k 6 14 0xab14aa7a1349484354c95653d4bcaccfd218c8a13262b3b2769fd349ca9287cd49baa60b76cd4d1655c442546b2fd56a585319d1717) (k 8 15 0x6798b3b21e6296ed948487a2ec94446798231454b3c4cb060a6aa9a29eb1d4cd588cc45253d8ca7243cc94e6224454d90890d8d5543e0a18264a466b272b21cca782a2249893a947520454c15110ad3c91151a659e45d4d4444893e56a4e87a95b25b8889b27349d7e33cb524c970e6aaa1e49b04a52a5aa2426aced2f45d9309276a7a3226a911475b5ac4bce6488d5519bf3b1226f962abb188ccec9da974f1052c6765589e51d8d3e1471148484ac69dc5d359c905424a5d3eaa4449d8d6a5d4c9da873f272a298288cd61e29d92b9)))))))))
  · exact (br 144
(br 129
(br 100 (k 7 12 0x10b217172828ba16d72a28a9156bb346bb0c31c62cdd43a89378a93554d3799850cc667a96a4a6a8bae6174f21631d6629f0ba19ae1bf0b62a6e31d5328266cde2a4b57d172d72ce673b1415253b858cf2cc9db5d4399a6f27) (k 8 15 0xb530d15524894e444aa2998f29ccd4a49129cc149e912525024683caf244c2c55571ac8f33382b0453c36b5ea24493b53e7a2fcacdfc8307f9a92e5a946d7635395289aaa29ea96e256481be88589d99cd46a491acae3512e33d4692f46c3166e2949f5f98666a629da9f3309d4f89d46d761e43b9669d6bc2e0ab90bf8598a416a29ea2a15fa7aa2a1d65796242769e4d966335723c97e9fb893753c9b172bf2cd762a69bccd794f672b1))
(br 139
(k 7 12 0x4eaed673b30d1b286a98a9a86bb0df649aec39d9436d8a1ced7726a70b5e373d2869692d504a5d65c25659a2a6b9b2d7f18eb31bf439d8c92ccbb2fd7f939531776f27b2752e9e4ec9aa76c9aa72752d432a71b6bc2c5cc5daccab9d8b98c9a79af3b61859cecd753d4b1c33d5261642db715)
(br 141
(br 152 (k 3 4 0x216e10815c8f335) (br 132 (k 5 8 0x19e9ea6ea1cec63d1c659ae35ccf408bf32cd76d98f051ae416a2b893b33eba35e7ae1) (k 7 15 0x9aae485a8ec950444885b1cd75c9624dcd7bbb8459cb493cabd4ede4cebe679339f8cb5cd7f27ed74dd16225732869bcf4b2186a1d1cb78beafc2c6bcccc6524a4ae46bda4da32c67b5d373b850d92a4d1d336d8cf42d8f3b)))
(br 151
(k 2 2 0x4ccdb)
(br 133
(br 99 (k 5 12 0x1c29a93b648f6a0a6ca3ace51a8666b0298a1293afc4ed0949d925c576b3182cb) (br 109 (k 5 9 0x82ae25c74e50505ccb16bea046b936528a584a74999468f) (br 69 (k 6 9 0x8f274ab19eb31be9990959c87559674eafca985fd4d3347866b25054d6c255b5c6ba66499331274d9266bd4d0254d1e4d48ad4d3b4f) (br 89 (k 6 10 0x2fe9f3264e27b0493ad45c98aaa9ae64a5caa8c929f55998a7b24bf3045fdfe4ea312da999254e1235d2d424c15c93abb) (br 59 (k 5 9 0x1465da4ea5a6c5d9265193a55a9c2764e294cd99992849c2cb14643afca9a66d7) (br 54 (k 5 9 0x48a74828ea46b04a15044097e5593ab10ab35d821cd62e113d225021229b29cbf589c2b9) (br 49 (k 6 10 0x8f17655a6c9da665da96bd94b2ec9da7a9cb79be54d4f93b2c93a66d70bb26cd72fca35c8df4785d4d5561965fc9d3a9f) (k 7 15 0x35c52cb7aee862ecdf4189eb2cab998bb5bc9b52d47670df274a32ed363252755464d1d9629e65aed9317757a19272ec7f6bd4c4787f28cdf1472724eab1828f275963152720d361434cd725593abb538932ac9b6b849aeca35fa7c2ecdf23e8628651d9d4f5384eaec849c35532464c9d965f89e97eab29e3f99ebb6b93c6b88f35ede37c8f1ac55547a78531cee6cb29ed7a98539aebb28d7259))))))))
(k 6 11 0xcb36c9a8832ccc35c8f253d5d9c848a9f5551d39386b333196cf13bacb122b33b708dba0c5429e66d56b2988c9384c3a3a764ed9e6267b09))))))
(br 129
(br 108
(br 152 (k 5 10 0x116baaa260d7487a5f995243688ab11365f9ae61982488d743d4a2ed0f58cd44c94ac696341) (br 160 (k 6 12 0x8f46c304bb336c24da7a8116493ab3350d749d052c3c133502369275669229e61c143499256b352f5666b5529e418669aebbe64a1ab6bbf0502236a527b81336938d26a2ca8b39) (br 156 (k 5 11 0x31c479569ba8a8b13751562c89424d6c2e0a929d13b58b233f29f51) (br 168 (k 6 13 0x52d3d4cd354bd2330cc943c828aac159b4f0afc3d559a887ac487976a5acae427f05b2abea988129ea520a5fa96759a99214a6498b375bd352e6b2d70d75feb2a4a5f45) (br 176 (k 6 10 0x8126a66a8ac9276a48d72e4cd1725d9ad649da9e53d5543cabced3d52d49acc145da1e615a922a6ab1) (k 7 15 0x11b48df49797d175223e99a816c48dd94a7c15352769e89ea674f49e6b811272e49140992c113a368c5334ab2ed02665872759222e0a172815f4992acc722caadd435c8940aaa9d1ad40b0a9a9c7025550f2ecc91f44c90264a6ad70b38797664b0c1949d82ae58224e53e1cabaf2c1dd4c1454ba9168a92260aec9ab244dc3d635904c99359608c2dd4c15894369))))))
(br 100 (br 156 (k 5 10 0x4d422aba9ba8a7fa769ac8c382629af59b8a93150c7b8a9317) (k 8 15 0x8a98b451f462ae496d64cd2168a92fb2881c494542d1b4b6e29a862a6da924ebfe0866dc5590cdb8a0535d88ada6d855cc97afc89d0a445153b49cd7858c57f8bb33e2e35cb39ad8428cdb85a2aa10ff35e1654c6b9673b4fe2ac123646d9e4d562b289395acca05ad1fe9dd249d9ae66a9ea2dc4b8cd616555ad1238d069cab526697da2dc4336e24491430cd7cc94535ee2590ff4891b66ab3498ad0426f4fa092f122529022cd05fe4bd41a2ab351)) (br 96 (br 164 (k 4 8 0x1154d4454bb225024f6e2aa90b4f53341) (k 6 15 0x1534fd2f5a429c938aaa2628479562ad22b0dc4832ed0f588b897687ac50246d645654f408dad6959b8c14bc9765cab2a895958cd42ab5926732369559a88a9629ea64859ae9ede6e341)) (k 7 15 0x27a62d650520a62a453526aa113d82d8448eb29ad442ed39a898a17657b143ca7e618297942c43d9e52957519acc4515665384eacca7619055f98a6b4bb43d3914f56e769fa3687939514a7cce463fd0f312c39734f85a5f712a697a7640c14a8887ae59f3598ac44cab341))))
(br 109
(br 132
(br 100 (k 6 10 0x176aeb04710e351284265823117659859aec9d60a04c2b5a565824087714d3d706a2590bb29c6214441194c12c8bb29d0371) (br 82 (k 4 6 0x1714c432d02288e289176c4afaa1) (br 130 (k 6 14 0x15e30aa4a6634a74af29d8609ed72cca75d98ea110b50b346397e614814ea648d91b9993314244c3e52284b72ccbf858b32fd76c1) (k 7 15 0x8138a62992d44496a1ac931fcbb1dc8927ea3a869da3697cf4093350222532c12621d4931f451174da665613487d50c24ec2c0afa9e961606cbad131b4acac0e650213e5d90a81c28b327aa2c2ebaa108121e896099a428895a85fa25490bf4ef0444965a4e84bfaaa9ee44710948e22097e40a76facadc44ed44a74cd64225823894e8d))))
(br 100
(br 156 (k 5 8 0x9a9c4c2ae29aac4a10b335eb351159516529dc5d15) (br 160 (k 6 9 0x296a2ca44f6765fa8b1b11b9ea8f2724eff12945d02a494fb8a6b0b2b224e8724f174a732d693b514cd596e25669315) (br 168 (k 4 6 0x335fe35c6bc3d15ac991285715268b29) (k 7 15 0x13d9da8b1b4bcff1ae5c68a52c2c5c67a62a1717145b8c543361e1f4cda5aa6a1a6e99a5e336468587d23687b35157f81890b715e58510b5098258df458b22451625da28cd1971b9dca4be8e29a8991f4811c4d0a768960b221670f3fc6193657c5d0b5889aa7aa3c3d1752ec20b32ee1e8ba16c13328bd869359))))
(br 96 (br 160 (k 6 11 0x11b5648a97622f5927a8aa64891132940e648da168b959266aa6d0d2594722896282af22c91b4cdc445d0b228b09153d94afa334a5d66cb49044c1555aca9335) (br 164 (k 6 15 0x10b4086199a81274792248a2886b915323fd1742ca32168ba06fa42caf11b50f023ebfc87a17314eceb291329dab36523446d3b0e666bfd0b45e5335) (k 7 13 0x5a51521697a4e91a1f5924e85977051625dab3350b34de666bab6a1865ab4832fc4e98ad72ee3697a46166c32b68dbfccd09d455867fb2c53d4599a7ea9a36a5a6ad7878cb4dc5da1e4cd5350e9e2bf332ed0f46e62a2b5c8da869bbfe16176c3334566968aaba9fa36d706e28d162f29))) (br 156 (k 4 8 0x2cc9b2bcff94c3c57c5d27) (br 160 (k 4 10 0x12925f5aad27cbb635551298da168bdc535) (br 148 (k 6 15 0x4fd450a7a74b56198a5d93f6695f0f4dd2f0b387a669da86ff0b5275962b6865d97f1b11b43d9a6297e5dc2c6696a5d95f17) (k 3 4 0x2f2acdc535)))))))
(br 139
(br 156 (k 6 10 0xbb15657acc2c4cd67992116c36ca2b3b29618e9baedc25658666894d0d37a29439dc8c2ecc77093550d2322b3b2cd92cb) (br 148 (k 8 15 0x3254b2ecd71766f93a9f9ae43c60e349b30c385824d9bec91825d96ad71926ba74669af3fa5b2c2ee9e9f8a2cf453e1e5dd2d672fd864d8add3d5e43ca7aeccb669612aea5a8b0f2ae8aaba9ea8b711162eeae6fdfeb266d8d1777f15ead27f0f70c8c55d6f52cc743ccd608bf3373217ee1c38e14d93a0bb5999a5fb049d5c8a991ea1d2ca5aa70f6bc2c2c596a1865c3cbb66d715fcbfafcc9aa7672e219a8164d0e8a5fce12fc87b3491dc70226a9f97ec32d2b3d0c64d4daf1b) (br 112 (k 7 13 0x1e44f64631e3658a16b96249eb24588bb4493b32eca0d7415375dceccb12d5d98f239e93b28a9ec8e2a17263cec58d1493cf53721ea5d0e175925e19a43a5e9eb258927ea2de6e227d713689eb25599ad04659275163633d652267653829d0559ced7354cc31771b9e843a0a5faecbaa3696b1cac8de4991b5fb061749) (br 108 (k 7 14 0x46d0b322a5584a7cd4991924ce24c8ac260933650bb35e76a7c142cca735c6b97ea795d5a66a9bc2c85d0efe26ead9aea5accab24d73d49274b61e16653b24d718f436185299a6193babdfc59c3e475926a0bf93c2cc350c9da8b1b19b23bf9996b49da3685d271b41) (br 92 (k 2 2 0x30d1b) (br 88 (k 5 12 0x136bb276769399a8124f3503e9233b294af46ccd51592bc93371) (k 7 15 0xa4a7a669128141491a64216c1be9996b442efb494d53d28a4550b4f6929ab9375a099108116676a2d07124d4c114393a8b41bc86297659ceccb27e9da8b2313da2a7663c6c66c2ee219b714d461881939ae66a8a9ad04b8e449ea16c1b48bea834b2fccaa4ea2cf6c2c920a4caaa1866b99a816b5351766598a67a7a49ca535e16a1d259359)))))))
(br 99
(br 101 (k 6 12 0x10ead51d0f56652a0a0aff1cc409823c9422e8bb828a152c24558f221617a6ea7aec872acb350885a7aa3454b8aaaab2cd8243c5bcbf85a9e4248991884afe3687aed4ae1) (br 141 (k 8 15 0x57a8c7b15ac31b261926629768321233eae57a4e1de7e4fd53879fe24e9fa1f3d15e93aaa87a7ecd52e864c4ff27b536cca09fea5e4c5067a505274fd5543d9aa5d0efe21e93b3455d2743d9b431712ed0fa1cf54b416e61927d6152d1b24e8a2c3cf69f8af4feae30dfe5dd0ece9b1b260686919053850649d31364ea454d912950549575fe45a1293c2c1f5094d90e9364852a8cab568e10a570e04d9425312a6a1c9d76bf17f3256170a624c66a176e14c6ce3267f37) (br 133 (k 8 14 0x24c7f99f230f68aa8267a8c24c7fb7aa6af99e48c9328c424e14eeae938bb3255567d4c94993354dcdc4d9553989b918c12e5462babda6a43cdd268f1463d935324e1171aca7656464ca61270d5c52ca3b791e67935879ec386b239a7a51bfc989fe70d0537430b3a6e93a86a32aebda4f3d1463599f4b64884a524cb6493a127fb24c156867a4ea3414b3a6e8719e4f17c43d7d7610e51a7b4352d2787acc5994b48cae8da9acdd4714a4bbb9c5286adaa691e64a2d051538acca2aa0aa69acdd3609fb3d0c9348c0d505aeaa69acdd0e28aa4aba9ad0c38531a395a64973531477b2b7237f9614c4a5ab7495cd35182326b69bd4e4ebf) (k 7 15 0x7b5daaea0acd154dc364cf26abb87d0cff0c32e5294e5454c5663b91e4c4e11ed3632a9db257d564a18bf598499ed472904f59b3cb3a5e15a8317e865d66e4d97ebb84a82315fe2d4544812142c91e894a5c2206829cb245059244af2b0a7233652a10b370a762cdfe61b045799a61b662b23))))
(br 141
(k 0 0 0x0)
(br 154
(br 130
(k 6 10 0x3056613959b664f3350c6c9c33b4bc35d3b49db298859b5ccd245823044cd3f2913a94d25315cc2c65986ff)
(br 133
(br 69
(k 5 9 0x69182669e498d24a12246091250ca452d0f9894a2fdae66b6466a4ec9)
(br 64
(k 6 10 0x2e4d70c11833b5c9fe304a1325ae1e43d664c12d59b2926e939ae192aaced2735d66d92e264d0420cb35894b49d8331)
(br 59 (k 4 7 0x1291feb15041e5623aa5250cc459a4ed9) (br 54 (k 6 13 0x3043051a3e8f256912508ba3aca47f9565c89f43cbb94ac45c583411575453124541588d749cead9) (br 49 (k 5 8 0x2e4d9325292a34920c949626cccc588d72e592b3) (br 44 (k 4 6 0x1af4920c6cccc87a4e3069299906b3) (br 39 (k 5 9 0x5c912649b37517e6bd246fa0c3fcd7948d76cccc364c9a78c9c297559d4bb98d9324ca9e97eb3) (br 34 (k 5 9 0x71364b1525414c46b99ac113a10e49364792e4b132582b3) (br 29 (k 5 6 0x263751265fd24830d72fe526cccc3052e4e96a2fd76b3) (k 7 15 0x9483a28b04a52c54125258b64c924e2757609075545821ae668eac122433582a19494a1e4a720c41ca562a08339825337db209d94ae4d72933b49d929f13b3fc9b35e5220e62a086094cdf6c8b150458b645caa2609aec95989c679319d8b93fc9b35e5231))))))))))
(k 6 10 0xa728c8f2c29493a4a4e17fb2c53c4d95f294e494cc4ff918a4b6539186579ae7fca6664a53350d3932596b3)))
(br 89 (br 159 (k 6 15 0x29d466f9314f54999c546485195ea0b247958529709b29c8515295195e6fb3c97a9c9d0af64aaad94ce1323056b04c599a770517b52e46ad92f1468b99929246adbfd970f27632e8727) (br 174 (k 7 15 0x28b67a5ab6a79fea1adeabc2c324bb35d5585a0b334bc51561859fe978c98ac9c99a1659505a1c3c37d5752e121c264c55fe4264e19699c9e0a2fca8a1298e3498f1499aaf712af7f5561621294c8d4b1b30b2eaa8cce1f53) (br 179 (br 145 (k 5 11 0xa8dbc99c255752cff136cf95ebb986c5a9e7fa970f1ff15) (br 127 (k 1 1 0x10b) (k 7 15 0x414a363e5252d0537ea73332ca79852f264aa29494f5bd0584dc45fb5c5fd566663ccf22d7f1aea2aeeae31a4f6feaaa0585a582ed9267a9709296d98785173e27ade35d7f5ad765552f4b0bb56ae65fd0c385054a6e2649aeaaccc50696a1d5c4166694acaaf852d3cd75fea6adaae4a4c9a5a870fa4c2c2b349516672f))) (br 184 (k 6 13 0xadb16b99ae2fe133332d43084a0aa4d3d7350d5f998b1abc2d2f2b252a5282abe29e6bcccc3a9aae26d4f2c53da19334c65f0f1332ed578a9be29eadca61e266a7d6499cbe1323) (k 8 15 0xa321c99c152f0a35fe167fa4687a5f4f10960a833d20a7fa2a918bf17651dfd55859052c61e6d2122deaba978d2aeb7a9f7f55616425319793337dfe4151521684a0a97d564e161d6afaaca0b092672987893a1ead1fe93a4687d847fa1f3de0a0452e12424c97fa0a938949fe828bba7ccc94c8e1e5452921294c3cacf142eeae87dfe17851054a4c93151599996146ad92f4b129516974f051d3e976f50cff0648f2c1514d74169f3310938696386665dd5e161433b5044b5c211696a8cbf1e5926c93a2b48d384bb0ea5db25830b1c2a9955ac9ff0993a5e19f595f5650c1546969eca5052b27f88a976c11af4b4be5253e0b332e6a7a0ac325284a0acb2ca82d0e1f49))))) (k 5 11 0xa9c55431396595e2526794acb84c8c9b49c48d4b50d970f2ad05)))))))))
  · exact (br 141
(br 100
(br 132 (k 6 10 0x2caba4cd414f552369414f5031708ba8a8e999474ee7a4cd3d8b8da355532121642ca3679b238497c8d76c7) (br 147 (k 5 10 0xcbbd94363a7e2fccb50db635e074115531d3f36d4340e82a4d744d4d74fe82889b76b) (br 112 (k 5 11 0x2c29b2eccb8ba7e4f535a4aa48ba67210b1c5c7d265365d946c713703) (br 162 (k 5 10 0x4d6d68baba99d246b8d235ccd4ed55548da40aba45d5f33e6b41) (k 8 15 0xa936c51a06bf1336da3c6396e9b2422bc90aa4bf489032a4db4859a40ca95288b9b76313f2fdb685ccc6da42a31178a9b285c0f52121c18eb412654d4cc4d99717cf9031b65f9179ed05695849ad4499a229a93d8bc872a4cd172c632e42a92c685b6c57a7e5fc0f1622e81d05612066dc448bd2458d179e8cb99afa888cfa39479ac8702d72e48aa6a16f33d5fa3d745bccfaecf64209e5bc84c7a8923b59b20639ea874915f6dd749ea46a1c5cc740c9ec86833b)))))
(br 107
(br 109 (k 6 13 0x22549264628a32b58249d6d2054214eaf122a89836d49e92b49153c8c542d33110f24ccc44c91aa90a7448f25053b4d5119e9054ee8e2ef4151e6721) (br 129 (br 93 (k 6 15 0x45c4862e225653868259531ae9112e56a29c871b29b2a41e306859fc9b28ca70fdbc504b545edf8f0549bd0e6a91a2f14e4f17c5291aaf11abf) (k 5 8 0x2bc46afc33622549b270a6c7b14e334bf8a9b2a3)) (br 139 (k 6 12 0x22290aac9b32c12f484c6bb23d020bf5d9cd2a4595b454c54dd8c85909445b343052abc9099acf2fd7617eb1c44a0c855633d9f4fd9733) (k 7 15 0x8d294d559499a164eb8484cfc509c218c6f6c8e14c4d95484bd05d198c5a902aed9ec6504d9a18a1364a91527345cd428d9e4e815263a3d8c8b5d831b1ebb1468ba898a4ec9a9c288a129d97ba0d8e7a2ec19e63d1b6f6329ae633ce1445353149a9c288cf4e6314cf2a6862e667a7a5fd04e1157a0c466721))))
(br 93
(br 101 (k 6 12 0xc7c849099e9515f4cd2351d314ee428b28e9d93b90d9c3851228290cc4c138552a4cd4a1abe26d7f170fe14ae12a57ec7) (br 83 (k 6 13 0x365110d598a8284aa45052351d514f6124457222cb9668d598c8417f3310254d0d2384941a29439dc5c5ca76574b5988d92be8b030815a62244952db) (br 95 (k 7 15 0x7d574b511616a99d9c7722e92a91829896259cb548c8d38531548829ab094c5172108b56ccf42cd94f4772a6124268a246a1aa5c317098a87751b4c5918662982154a4d96ae12e4d94996349c9b51b1c88a4e2d662a2c0c88a922c4a998a8adb) (br 53 (k 5 9 0x18c6d22c3f95f031c284a871731c8b9031c299c5cc73f891cbd332786cc0c5328d333799e77) (br 47 (k 6 10 0xc740c36ce6484db499412d6062aaa3c86675f1bca096a67cde84cbc5553154a4263b3c379165799e9b) (br 41 (k 6 14 0x4ec731313859b5aec60d8ae1c3934258f56d7757c96938e67f0966f09522d17b1963bbb4658d77b99779988b5cce69db3c8b857d05172d606458674bd8e9b) (br 35 (k 6 11 0x2b6772b69d9370324e48ca324efe354d931d367f0de9d93cb1b16add7c638aa8fa98a4c389cd2322e54ccceecf2bcdb) (k 7 15 0x17356d3b1634cd2328e127086324ca35c8e1259212553545ce6524c752e4e7f2c6258e627741425179793c49ede4beb64bee6c7afe6f1634ec734ce929a933555238ba42cf103a096a84a2e10997c8d4304c930cca31ccfe504b542517b790322ca9364de40ca9579494d491c5d2150c90cc59e9b))))))))
(br 86 (k 7 15 0x5aa7ee10e128692a098305152304b1136d92a68240923b5aba5a8d92a5173508496b434d9562a4c1574b94254645596c71b25c9054f48d282992961242466a6ccb889c31724e2953b49db25c8a4d04b51b327888b948cb5989c3031411e54916299cc56949e22db) (br 163 (k 7 15 0x122e12e49db64c10918497216240a45c2414e19dc8429c8b2accb14ec6c992619e40b853ba1cd49d99a8a915314b9aea6a90b1c5395e5748b1b26ad04cf030bf1dc5fa765c8cea931d4649a06385454ed9659242a2b6c524d9818d9639b690851996c7485037096b5a549384d99d8d533caeb1e1275) (br 72 (br 191 (k 6 11 0xc12e44c67e81b65114850915d506a23050345ca9197113862a8491740db222c774844dae6a1c5d9f63) (br 198 (k 4 6 0x445092625c9b303222db18a4c66721) (br 205 (k 5 12 0x4452142426abf11c53559032a54e498ee485466d9114259763) (br 212 (k 5 9 0xdb4d4c1364b9445091338493598c843666a2decf197339082e4cd2bd9e9b8b8d9818a2ccdb763) (k 8 15 0x13f4d498b04b926a81b646d9728bc450921298c845ca928193540db288a129099c2c4a92d6d99a95131465cce422fc90a129b8b898afcaf1b2ab81931524a925e57a4f11277216dd8c5153b539b6658a732ccf3b90944931445214257e29c22d4e5fa06ab1ec5860640952931dc90a8c6098a5fb6cb39679a8bf6db2ec7d31626ca1617e4dd8e2e9f9114c4e150606524b1cc5b626284b0b3390f144c5825c93540db288a124c6421b2ad8b12e4d954cd499c845f92142537171560d8af53c0c8a93199b6ec7b7))))) (k 5 8 0x5b5274c49b103a0ad699b64a494993c452118233d3d63a4309)))))))
(br 133
(br 163
(k 5 8 0x13331d0927653d6b52e621af03192db99c545e46bcce069acb426d7bb78a723c4daeec7819b723)
(br 107
(br 129 (k 6 13 0x1430cd2eeea13eb32fcbb23d8217666c44315825dcc4a932516384b9324d94ec9d510874ed059a8e199c5426ab52ee232d2864f505455c2304c9a0915505b317) (br 147 (k 7 14 0x16b2bf5732cbb12a3c97e52cbf556a652d3319e8b0f24aa7a4d9ccbb59d24296e19165dacda34ce935d06b45827ce6c121491284c92a49d2ed66304bba9b6c549412d4bb1928b5556622c9fd185fedea735) (br 153 (k 6 9 0xbf0bf59e52b327a88c54a4d7411f6f67ce63f8bf23da75ad1657ccf1706112cafa9f5394a62454855bccd888bf53d76db) (k 6 15 0xcf8cf1754c53cff94b6c3fe53351533651684cc52d1167f08b59c540b7b9b06c150db64ea96848b38ba5a88dbc8bdec4d4b326a53d5f6daec7f94a2b57))))
(br 100
(k 8 15 0x24f555d4aed1416660d250936d3f93cf433d45a0a929dcd454ea2b2ac2aaa822e6568aa5298a6ad255519f3593c44aa8e1514ff1b6a9c9c93ccd35a09414d6d218ee14d6a228299c9c99bfe931520670a129a854e2270dad0993cb49f966335b631cdb428c7da8c736f2a2a8669c2c736cea0aaff53d3b38463952cd8a8b96a98a335272e66b290cd4fd16bdade2969b22c5faccdb638b354d435da060cdc59cd9f29294ab2c6dde6717)
(br 170
(br 139 (k 5 10 0x1410e62fac333166a9af69fa8631d433360699b84b1212b9) (k 7 15 0x6c9b741564b924e9faa33d4d454e8299a7a16754d8e9f8b7cff0741167a0d64d553647092a28489aa7ebaac5492e4d94264f312a670a926caf25261281cb484909a4ad22558596a6a2b2b331d8552459b6c53e97352eaacc0e4e4f454e1298a558591c444fd52b489d584a95e49fcc569246b4d45c2a48b38ff4eeeb41415b21b7272d6a7cc62315))
(br 93
(br 198 (k 6 10 0x26250aa266ca4b92eaa8a5ad9172c11858198e4c5b617327a4c4463888a826ac9d2da49335ee2f09) (br 212 (k 6 14 0x1294556f4b56663d2567025ccc9b2d4a751b4e33aaf0331ea4a9f3519a52b6c14c6799a0717146c1ae625349445154c52d59ace2eb7368e6a49db68b8a79165ac9d154b517818abc0cdb426477f) (br 219 (k 6 11 0x14e4de7d6f0bcb78ee4f2de7f24f5f13648cc593afc63a2ecf08ba6c73cf8a4acd234d4db40e4e5ed5749c93a7f16425179d99f7f) (br 226 (k 6 13 0x25b494545c99a70ca449e6a6d8a350e0696cc42b2a319d4355ca78198e6da6b1122f091c25c9b222529276d9458b354c53c0cdb608b93853a8ba5a2e7274b52954d2345e137f) (br 233 (k 6 11 0x59c55d66658ee93a7c6f266a590ec5a4ebf31645527a49b68bd3ccf2523862a9692daba465cd2316665d24599477b939b62f6b4aa2abd3caba46a781a2f7f) (k 7 15 0x12336d170db29a7a22d4f425174d9964cd173b94e9f196299094d94e2f136252b54cd0945cdbb797749cdb45f1e4d4db45e9e6f14328d3653935659fcb58a6c992948d2751996a1afc63a2ecf0a8ca5154b42fc6f70d66b9c9e924c459ae691c9d3b9a845a13294b51549d8e09da79165ac9d1511533aaf234b606244cd295b615d59dbd0350e2f7f))))))
(br 72 (k 7 15 0x4156545d154b4a4c444c5111fd0355c2c4a936662b6cfce18a8db14656505d9916b31cc9ae4c4fd7e29251a7d666de0c27c8b59dcc88a0a5654d98c0e4e22254a2b3f222db40d3515d81a1331919032072796a2f7f) (br 86 (br 205 (br 198 (k 5 15 0x14394a5a8aa469992a45a4f3f2cc91a2a93b1c60a22db40d17) (k 5 11 0x9322c4fe52bdade96a46a331c4a5354c646c9b06b9c9caec0d17)) (br 212 (k 6 15 0x91a4e519533f10e4d94ab3166b997591b1c54982db1525c9b303207171964d91649d3b424a5638b331ca936d3537682b43314b45f9531551a2eb98a3499274fd35918e145e077f) (br 219 (k 6 13 0x2fccf32d0f274ec1a5826c996ff1b663a062767798b346ca129b1466ca9481ae49dc5c4d98ebd91627eb7ca51551a969d9fe2bfa364c28e92c29b7835cd2393a077f) (br 226 (k 6 12 0x3349d28488b644eac434a1245d0366b04b91052dccb5982d67e9f182b336d46424a526cb7335160e19f94693a7cfe173294b426d67274558e8b8caa7a96c46077f) (k 7 15 0x3fccd54ca4595b56165296a2ed92622a8d24fd0345d9ac118e819b28bae46165231d6782a2f0902ce662a49d09c2915a4c442ac8b2926da96bdadea32125cb1e52968b7cc54f4ecff8a84254645cfe4611663996b32929ae4c364b731d666de0d732c29a9316dc8e4e4fd7b22e2e2d55d364e145e077f))))) (k 7 15 0x28659cfc3fb46c1ae6a196629f3f5189b2e4e14253b63ca431c8b28e62a7a76709ff152232d0cd2536d4267f23141304e14c57e5751e659b62fca332c98b6e46070cfca95fb0a6da8f061cccbb98d09c27f97284b04852746097262ad4609965c96e9da8d672729a29aafac2a4ab311414a78c1d3e9b314f64e8a8a9cc64696c0c18f5350e7eb79664588ab860717))))))))
(br 129
(br 138
(br 112
(k 7 15 0x1471ad3b27caf05a953552bd4e7b09f57a6c608c133aac2453254acca3b54136a3a64893a93ec713a2253b2a582d70a1336f22c4b5b4853b04c7146d754aec13f54ad5aa5458f39176548bb1ac93538af2f2a9285366b93345c3d8ee35a9c48902bb24d66c9)
(br 152
(k 6 12 0x14760a64569762ee8eb106cd045b52779272a395a99c194135f4e149c1b4f4143899282a3d24ccb653955b2b11163654bb438df9d8cd2fcbb51d57351429c8c74c95258856976a928e48a658305)
(br 127
(k 6 11 0x132bc8cd1f552a49334bd3b57d555259341282326aa9e8c151cd7354bf9a86ba8f495853d99c442c6bf2c49db04c9a08c931692d904c9b55f664a9525926c96b39)
(br 162
(k 5 12 0x19b6319d57a7666ea5472bb5564963415245259339)
(br 157 (k 6 12 0x4d5a159452593415a5512c4b6952506d22bb895f569545413356d6485d5926dd04d54169321292d9) (br 107 (br 182 (k 4 6 0x13345d653544f62290c1547) (k 7 15 0xd54153517f8babaa0a662ed5b4154ba797b52d4fd997f28c5dd3f3e911778ba82a38c93666a82ea4c19658babe3660acd2668bb26bf941485334d69f8b1422f289608a7d45415e5924d48d325539513545d92509496094f6ce0436e8253c64953951b75f9a95fa38c13660a19c531b28f2b793222609ee2f63)) (br 102 (br 182 (k 4 13 0x51c451d692a8a7b11304a9594d92c4c9) (br 187 (k 4 5 0x1a764d7f156df28e62aab4f) (br 192 (k 5 11 0x2c6a3b53414f5555a561544649834911264a9321) (k 7 15 0x55ab6579763257f41156a70998895258ad4285675f5a952682b2a6a486ab1722264b7c21d76ada974f1634fcafa094170582b08a4ac26be6a9ed8e225057953e439f2829eaa22a64253d9395192aa89a95349484c9366c78b)))) (k 4 5 0x15a9b12c5f96653aeca8a735b))))))))
(br 144
(br 158 (k 6 12 0xb95e42e4a955e9e53e4e5a6773514f9a8d53368e354a56be2429d52a48a11d512292813558251d63410d7448d751e925c99b1111729efeb19535053b6b969aa94f5068ee128e6ba4e48d4758dc339) (k 8 14 0x70b04d5112cd2e45c99ac91b6558c1b25414d8ab3b858972a895ecd156c10ea4d4a59d9c2c953d1c29d3b298762634fb993ba183fabe979dcd62627525a57b850529f3b4d8278fe2fabf935fc3fabf4328dae385594d50517379051a9c9e2e53ab6d3caea9264a2c8296d555125559341a8aec58992bf90558d55a7905538c9555be20ac4ab264d7441482ced36b9d3c989059db7cb5a3b145d815ebb828bb8babe2ed3955d65722eec12bc57d1c416b35532457d478297664a234f6682cd775954d5532464aab4148e4e5553951d239883b93162e9ebb2bca7acd4b2adc2384755051719257d5929e22a0a2edb0eaa3a2e8b52daf33))
(br 139 (k 7 14 0x12d0cea1c445d95bac9594fd4b8885db8692445612c453d7b48d534b576a5b86722c6833d1821b65a977114f5396b85dc44c966a8a70ccc2669eae4c92669fac6d705cd8d4ba4a66ada7acd88a8a2c258ae53332672c5162a0833a2d9b5ed4b286bb6ba762c660d2d3b27256a76ab111b1aed724d53d515491799aa7ac6d059ad9) (br 147 (k 7 12 0x364648a0d8d3f6c9c3391b33518a6ccc42e6daa63796282bd775ba7a8214d2bf3659aec5db5ca4a9ac90db162c5614b2d68da36e93399985553655a65414cdb3111b2ca976a083173257b5a36ce66705) (br 130 (k 5 9 0x5453958ce1147bdd3d4b2ec4e68e5dcc4c6a7333) (br 150 (k 6 13 0x8b594df172c518a5d8c57f8ff59d72304b5314bb6b9c3851be989c3c11c3ad18a314653870a6d132354bf4f5337f9ae2ee62951475569e999be811565897735) (br 145 (br 136 (k 5 8 0x7521c99534505323269acd10e4ca72b92b651e665d56d556c69ccc45da66e1) (k 7 15 0x53cdf2b33b32b41176e115d2ed8ab6947bab2aaa86c952bf8ca63aec99aa3475569a28eaab6682544a6a76d99a8c770cc49d9794cd415445dd65c2544c1585416ccf4999b2364b57f8995ca62324c7709b739)) (k 7 13 0x37651ef62d8f66da974f0d9526824c9be5a97f51e9eacb34a398a4e67a14e6faadb2ff14f1f4b55db84ada966ba72639395d8951b54962869eeab6a9aaaa5459156a6cd5b3311b6629b2364b95d94b53e8e56a7333))))))))
(br 127
(br 145 (k 4 8 0xcb26c27f41585394a62ab31c335) (br 132 (k 4 5 0x4a5494ed5315399a76b3) (k 8 15 0x2932951ca49c3350a716aa79bf35a5c449aa87050549929caba30655b04a932693154b482abb29116ada932799acca49be3866b3b0a34ed4b179a0a929c8d74e6222234950593330d788cd62a4447355d4b979333165a58d3b272abccc09f60b5cb34e4c999a76a3276af2c64fe6653d335189cccd5f119483253a58cccc5088ccd5bb1aaa2ccc564c564e1a955682b0aa298b0539133609966694e62c460adb)))
(br 145
(br 132 (k 8 13 0xcf22f5b16690a2f3b242638a2b3ca74a4ad192d959a2c599ec242bf29c6b242b345a2e366d6ada4c33d296392990849ede2a6c745eb694b3c932a69fb65669b064ca5339f8cf4a6428b98ecb2ce9792f12a6365e3fac75119e9d955bd9be26cbadcec74730a5aafa355855f55f2914f3a9c2615473565251d9f339089c9bf29514d956cada53630f633997338b9855f4b5514575432fe8e6c87fa8ab6a2dd58ebb) (br 139 (br 109 (k 4 9 0x4555e2c68f32e6663976cd5153b) (k 7 15 0xee6fad633d6c3b50c45a76579ac50cf6a716bb7a862736f5fc4f99d435d8bbcf916639be2e4e19988b9facc63b3e459459f8b198e6750c33dbd769b0c14ec9f33c9d515395d84a6feaaa7263b34e19f9be38666cb)) (br 136 (k 7 13 0x5acb532c5d99653c93a629927b2929f4d266e15994d4fd4c1c27715ea75d8cd17727458c719a5c90e29e52679c2bb4d8b95ec53a66e125327599293849cb35972124e12a49acd360cf59c9ccd45929334e165cfc5894e5d8b5252adaab4f22aa6d04a695f33938a0ac4c50c92b55e45a9cbb6695559e62db) (br 112 (k 6 10 0x18e9cace9a9ec63a6b5b2429acec2cd3551aae2cd5e1f4b563a6c4fd2754a6a5998ecb1662aa59c8552102a99a98ebb) (k 7 15 0x50565354a0b32a919a54a6424e54a9f3590d840ea67cd4d590a8b79089356435129e939279eada66aaa30667aab275153b0dbaab349d99b3da0945bc82be433b5b5451b6cda8b2490b061419098e575416dabe7614f90a7ec19b77f634c1d8c6db06ad15d4ccdfb6af2c99389f9b76d18e54d95352429a98e6d96227cad54d859b2913f4d53da0935516f2516c2d91b663a8b39)))))
(br 151
(k 5 10 0x56cd9b7a2b9352d5321290d8d430b3ada86a589dd8d76db)
(br 109
(br 139 (br 157 (k 2 2 0x50521) (k 6 15 0x16f166676b94b332ecc702b55547eed6b17e5ecbf12135ddf9e60921d38c0c44c1b5b5e6608f5adaf3331d3fac95bb186bccd29a1abca5d3c64a8345)) (k 7 14 0x15d2754f06293abf32d53330af99b04a796a176adacd8a5bc6b1634e512629625dad432ea651a2cc19664e4cba9a974f948c6aecccce563324a18c959abc5d95ecd2422bc5f2fd762d4a1334bb2ad8ad799c453d26258c94d6d6a9d8c92c658ea7295e569253612a73127749ae905444c926531b598317664ac753a094128349292aa9935315e5755b52d852cb49444c96bca448c166715))
(br 157
(k 7 15 0x37c1775d5acdf908aeabf2155553a0864aed35a4c542ed494867a2c659a86bb2b4c954e5254eb6525b30912d425be3158e26cd756c3267a6c99e57884b3cafc98af33ec65bc956399f0dd635bd9333e96425216facca4a7ab2ab75350d7717)
(br 153
(br 139 (br 101 (k 7 15 0x4271a9cddcd72125147517709aa87723cb3634a56482cede6f0fc4f67c3249e1f92659cfd5f23dae152db9ae59c26727311e5589f57d76670278ce9f9ce126682b5524e9829f19c571bccf23c3591f5f6ba2cdf) (br 85 (k 5 10 0x19c4f1fc1ad55298f6a19bebf29c1aca6d38afa18ced733eb78ce479beb3) (br 93 (br 111 (k 2 2 0x2e4af) (br 51 (k 4 6 0x12aaf2c29ea7cb5a86d716f4fb1eaf89e77) (k 7 15 0x16f29aafaa62bb8d6a56fc58d763e962beb60fe25e3daf57cac99a53dbc60d5f598b357d7eaf2bf632965fb5ed62bc5ad4b458cf40b5c7758f765369c398963795e17495598b3358529fc5492659abcb5966735f84a99b6333c6f2fc4f12cee7b13e2bc57a12a927d7e2fcd66b85fabd6743))) (k 5 10 0x6b3047b05f87f6b0c5b599d43358c156cf6af08f84909578676ba2cdf)))) (br 164 (k 5 10 0x1677555459996bbaa6326cb1517e6585da8cbf484ab32d5952d6711) (k 7 15 0x14119735d3d2fd735d8bf5999e5656b2735f52d5337c52afca094faaa72b328227ccdaa9859cb2e0a504c9416532102cef264d064248653150a5e35635d9596b96317ed7a09926156d9c963324d70b236ce46ba8264a732159c444a4b18bf6095e4e56665c16435d)))
(k 7 15 0x19f115bca9d6d3d13f94ab624263a7f29a1c240f244a52c4ad264cd505ae8a4cd56ba79295ac5419e47f3c2ec8735c9e47e3d4f17e24cb34fe7c27d265991ea199c67dbc67a1266cfc2edc260b1e962134b515bf17))))))))))
  · exact (br 158
(br 107
(br 144 (k 6 14 0xb9d053530eae1ab8354e8f1b2168aa1270aa74b57c98cfc57e173314d385118494b57d3fbbc5cb1a63032bea394181941b994d99a9727) (br 139 (k 6 12 0x335933b5dc4be6693d6493a6a22b6b176cb5d666978d554e82e1296192add054d564e15ae6696c244cd5d70ce511) (k 6 15 0x4ee36a3a1682a5e93a629c885a67274b61288b6c8da4f3f0334a9a0b64c92e5318da1e70a23350a0c2e4e28f4135636564a29ff31365054e51b8a898c6d0f4552d4e62303)))
(br 101
(br 132 (k 6 15 0x36d3f22e9fccd3943d312831b24ea0d952d2c2a0a5b592669ca6245e4f4d0a6c5cc399a72969fe4fe4ec911799a5ae122e8dc4442e2321) (k 6 12 0x4845e53554569708e190a25112224d5c3591c290ce4ac95356676a288122335485c237dfec904fd36b198a7264931909174d5394c52d1395062e9fc9c8bc844693a4a8bb1522e85c15c2a9))
(br 95
(br 173 (k 5 9 0x49d034147097264923a0c2c81a5e7fc45090d598992a0a2284c6c84a2317) (br 191 (k 6 14 0xcd3fe825ca8a35541988b94c62284a431b1454263693d2ca293a485458da228b9ff2319a48d1770a1224270ad6afd0515939352cdff0b14d41662a89aa9c8c4a7331566224464303) (br 197 (k 6 10 0x15f51c93a06516368b212425327091564b34b48e190a224466275216a99b6b726691a16afd448b986a59b69790b455179185d8eb31425458d90b7f911484bb1d60767) (br 203 (k 7 13 0x91bfd7758c85c249aa2e979fe918ff819b685a0c42cab8b9118190948db63fd3e639ac8d9fe8ba5e619b685a069b25e4262eb30a9adf31425453fe3659d455de46a391b97a2e22e90a068b20690b364f73) (br 209 (k 6 11 0x139272cd30cb9217593fd112d6a5a16e12367fa2f095444550bacaee48cc34cd2f45dc246dfe3fe1367) (br 215 (k 7 13 0xb1c6c61c8cdb40c7090f0b216ff22e4f8ff6d98e51521819ac99a463fe06619b6186db31c36662c0a8abdc0cd6232468d9fe8598e3fd458191b30cab36d033fc7090e7fc2d063b2aea3a7e97a2e4f9fe4fe16425b61d6069b28a7fa12b31176ad6b91976a987fa1293b1c84aa52145e36424ff6d85798731335272226dbfd458195f49cff51e1773) (k 8 15 0x2c71b36c8d9866dc8d033fc386c67fc2c8b93e3fdb66391130521819ac70a127f884c6d0b9886d2648f5c91222e63aecff216a31ff0330cdb2c89f186db31c989fea2c0cd62322e4f9236d98e564ff5160630cab36c6dc8c66c0cff1ff0b418ec91a7e8ba5e7f931514ff42636619176d8bb1d6069b22e38616849feb30ff99aa64fd2136d115ad173fe46364b949d17484989ff118191757d33297631c25c99a5bc9cff858b7921aba7f3118e6d992ff117a0c9d4526290c263773)))))))
(br 89
(br 173
(k 6 14 0x50539366469fc0d2d49d052830b172609b30f04fefec4a5f5970c5c40da742d7255aa67fc444fe4e9ca6296a2309)
(br 191 (k 6 9 0x2acabaec97dac7fd4cdb22f3b52cabad6a5aa69d9fe91c2c9a90397a768b8c32735d5ad175064640e4367) (br 197 (k 7 15 0xff81c5527424acc45210ab99c5d4b54c27e995acb530d174d93f45c8ca9a124262f3b1fedb21eaf9ff0b1232e4d9819fe96a0a48e1654d354bcdb3fd0b888c14ccd98784cd6faca82e14462e848b958d995a4c94264367) (br 203 (k 6 12 0x87a1688a970321e85a2335212db54c4bdc29ca2284c5c93a172121e7f870a133336d0b57d538b9034ce5e0c923ec284a97179d8b1a62c325ee14ec87bfe4767) (br 209 (k 7 15 0x16b2a73b2d70342c57d0f4fd57b0a5e40d0b6d5aa48cdb42f3257d3fa98db7f97c9d93b4cd0b708ab6188b9ec85e6572506124fd097f9dca5a5ea9a469d9b63fd7785a3c91a2e87a7684a164fdfea7097c0e4690a224ed778b93b858aba5f318790b43e1248dff67) (br 215 (k 6 14 0x10b3048b93b48d5385b855121e8ab64819b73944485c848baba9faa688a430913b516067fa6a96a0a0c9b0ad25beb2e11b691ce62e38616878db42e220af99c5cff446124264367) (br 221 (k 7 13 0x2769b30c8ab8442cf627a76b9212ff2764ce4e4451791961665458190f57e164fdfe5f1362ddc26187b13d0b4ed724fdfe49c9fc8ccca8b0342c85bfcbe2f26697aa69d9176d9779195f3fe168f21e8893b8ba1290a9c2bcc38ba5eb18a0c552d45d21446066d8979bf174c67630cb0aa6e14c53b918aca8a84ecd774ee1643d0b5bdff67) (br 179 (k 6 15 0x1414ecd905ad2faca733370a83170cf99c25114845ad3b8193b8aa2f23262a2a130f15355d0f4fd5951509d995f54eee9dc2c85a2284a1eff) (k 7 13 0x5ad7b52d532d64d93f2def7232a73b212db21eafc2c6dbfc45d8649d174ed0b505c284885a1288a428b9ec8893d72444c9425fe7713640d862771525f4170885e657242dfe52d5348c91cecdb42c6dbfcbe2f29697aa691a763fdb657cff85a3c87a2e84a16445fea7)))))))))
(br 83 (br 185 (k 5 13 0x3fe4685a1e88a370327c8da233522284b6c81a3684c84bba3684a771711146e069f9b64ee2f5b) (br 191 (k 6 10 0x23688cd49f246db2372145c8da1e96a2ec307fc8d0b45dc245d594e62290c0c4e52d46e069790b565119a9b64262f5b) (br 197 (k 7 15 0x1313fcc98da2335266c1a3685a2291c5c9fa2e3a97687c0c84b6c46d119a93e4cd4b2ad0b46d1148e2e4cd6330d4b46c98c8e42385113654158c6299a8348470a423d0cd304c5419865943c752ee064c511425b767) (k 8 15 0x46d3b42d231ec46e065da6a90a8c91a768da6a90b0cab212db1239093e42d1b48cab8b945384cd3fe061031761911425b6831766d8db919173fd0f619463848db04d944521819ac7fa5e8ba766d94145d3b918dbb18db6194144521386069b091bfd45262a2a5b1b8190b415119a911237098b87fc45096dd6cb193b48ca5ad6abc5d0fb09562c70343d23b791743daa172b49b3314253b8d8669c30327cdb7f88da0a88cd47fa3703109b79aa9da37171567fb6eb7a310f4451b819524f8bb1ec8b2ae2e42d039093330d2340db623688c0c99a4685a768da13172c684c849f212db4192322d1b2ad0b28288c0c9f22e4fcd52124681b6cd622270c0c9f48517206db4d8445fea29458dc0c88a3684c5c88a8a84b6eb797)))) (k 5 13 0x98ab2a09929c9c284b1c93a469aaa484a231726a8b9873f0df6ca222edc30319288a12db))))))
(br 95
(br 129 (k 6 12 0x25e99a164ce4ed922a13f23455b3411236ca2b59484b90eb35173051535353f6cb12b48a5c2d234bd3fb88c127ed94e6ba5ca6b11) (br 141 (k 5 10 0x42db2216b136552a8973351356caa28ab1c5a5114c95284b6c54ad2a8a1321) (br 145 (k 4 8 0x1626da64a9364b9424639b711) (br 151 (k 0 0 0x0) (br 127 (k 3 4 0x52ca326b2721333) (br 153 (k 4 8 0x5ccd70a3dcd8b909b6adabb27) (k 6 15 0x84b6c213211723a9b33593abe18eb326a63a1296a436360c486feadd4c57514d52e67e24ea322293dcc6fad6a0d4e8f0b)))))))
(br 101
(br 132 (k 3 4 0x29a88e3551) (br 156 (k 2 3 0x11548511) (k 7 15 0x9aac4ad6349a95a589c2608bb27d2131c8a98e9aa42c1ac9a48da1e217214550f48923709ae28e9fa5b0b52d054ed0f48c99a2b1b3b89fc2d3b4cd0f22a99c6c8dd6c5e36d230b1354a785c850f41490c54e14d95aa9)))
(br 107 (br 86 (k 4 7 0x88e34849d4c8a6a4fa72d954515) (br 77 (k 3 6 0x1594e4a94850926ad9) (k 8 15 0x4551115385a7e81a5f211b690c6c4451b819519a9334bd1b9095948499aa3096d8819b71145499a7e97c84819b690c6ee6772166359e265093a91162a2a6c88da66bb31b0b2428db3c88a725c9529fa42c51114c9215ce127527e9ab64819b690c54ee212752229c95290b148dc54d920eec8894581a7e9a90b40d1b4ce42237035748dcfd214d4a7a921e999112e4d927ce185a764454d8d915445212166dc9d1b1788aaa442ceaa8c24d94e4a761))) (br 173 (k 7 14 0x10b4445cc0d3f36c4556a36e469c92342dc243d0b5390552d2f36c7f9be67abe978db87e5c4ed0ba98ff818ff6da7e9aeec3fdb681a7e9aea4eeb31b62d53938442ea69a9b67759a3c44541416069a9b6424ff2bc84b0ce159ab448d0f1aaa0c6c43e478f0d55063687dc470d758e24e88c2d1b9f858aa491b64e1445054ee6a385112469cb6606445594e4a9425b69b) (br 89 (br 191 (k 5 10 0x2a691a770b13b48e166c9dc9dc54ad5444fd4154d3b3fd278a93b85aa373) (br 197 (k 6 13 0x109364ff10f99aa28a9dc85a6c88a2a559fead05054b97a7f034ecff49e2a49d234252199aa24ee1773) (k 7 15 0x9fa770b1b71526b51216a9a7e9d90b99d84859b243cdb8aaa248511456c277222ad05bd4597a7f034ed533fd278a8ff48d0949d2199aa254d3357cff4ee17732669d90f3fd2f4ecee43d2f4ed3654d4531cab3fd5a10397aa69da4f1524333332c39c25c9fe486130b546e797))) (k 7 14 0x28a55a370328f3536c365398193e216d54164251e6a6dd8454ab29ca126c86fa5e8dc0ca927d354fcdb3bdcc40d2127cdb4189c953031aa82c849f4d4db1392a6064fa429a9b623b0909364819524fa6a9f9b677b98bc366064f891c2cc34bd0346e429a9b69b1412a52d8193e9a9b6ad)))))))
  · exact (br 152
(br 107
(br 179 (br 135 (k 4 8 0x25a8da22aba7edb40d35) (br 141 (k 4 8 0x2aea99873511594a6a52a22db40d21) (k 5 15 0x4cc918a97696a2290a064cea69a911a3c2d3b4fc9faaea9a76ff))) (br 203 (k 6 11 0x8da222531543d11426ba46d0b43d474eee2db10f4ed1b70947888b95c60b031578dad6858ff4150ba9abea3a773510b99a7681a3721) (br 209 (k 6 11 0x13b2230327735084b6d75a5d749da37212373f54ca5a0a364812a60640ebab8aa6206cd415599a887a6a81c551b28f09445b62bf0b40d3f46e4373) (k 8 15 0x5752127ea3a97033fc939feafa8f0b54c9a9111adb681a431b26aa99fe81a0a90a173b11b43d3b2cc9f9f9530a79faaea9c6cc34ee6a43d0b25284c6c99a168d92315216a9c45b62973f0e1a3aa70b43c85c9c70a9b1b818356670b40d1b90dcc939feafa8e9faa64d503486369d89d9664fcfc8d9669d9873521e85a3642d1b8a95388b6c9fa1e938e18dc0c81a7e8dc86e7c72067faa64fd4b26b03486369d98354d3b8589d987354cc425338dcfc4551157666a9a3685b6c54a726c972878d92e6228dc0c99a769fa068dc86e7bb13f54e36a3a76af9fe4ee1e85a4e0a78da1661cd423687cfe66a3aa69da16db27cb49525c89f6ca73032669da7e8dc86e7af))))
(br 101
(br 179
(br 141 (k 5 8 0x14e4598735424b490f9490f2b55284b6c84b1d21) (k 6 15 0x4853515ab18e658d6b419664a4b3486665d98da986d98f634ce46213214b6765053344523a3c2d391864fe16abaa69da46ff147455b655cbb9a9479f8b1cfd5f37d47859292529cb6e670f))
(br 197 (br 144 (k 5 9 0x1099fa8f0b52caecec51ccd49d0985ccd2329b1b) (k 7 15 0x55caba7643d2342d474eee2db063c45154a61629cb36d9472456da586da13299d8539b6a320cb330ca3dcd6b2533b7f859c2d095ce4e2a53331e373f11551e169da664cd4793a475313f43cbb49d6357e3627aacca4ff416762a30f9189f9fea3a76a75061735)) (br 209 (k 7 15 0x4ec5451555e1e7fa8eb7abe48f1edb1b6afd4c91ad6a9a8e9dabf3517544509a5a6693a373f24e9ca468dc845d53b5ae1e91a128da1642d232173b51d5f9a98e23691d2eba51d5fa990b55d534ed2346e42106bac2d4b2172746e7f7f) (br 215 (k 6 10 0x24f534eca9a775d2a251d0b6daea82ab33510f8dad6b1a7636cc55d6173f21691a372113990a7f33) (br 221 (k 7 14 0x237532a69dcd499aa6db2768da673f237211334ed2746e7e51d0b9a891cd5114258f575536d923909dc4ce7e9094763d3f3fdb66393e27cc7384919feb311b58a5260a22c53b8bc42e8e5750987a722773554d213b85736d368f23699a46859febf2124ee6a5bd6b52d0bae8abc6cff51d0ba989dc3d09141696a70b9f92346e437f) (br 227 (k 6 12 0x2130f2fd9f3fd5f26693d74939b6a3abe9dcd48dd4c424a3c3e969da6693853c3e373f23721212859479a88da474baeaa612db1aa70b52d3b49d1b9f8a3c2d4b4ed2346e437f) (k 8 15 0x15713b5be1e5c6aeaf90f4150ba395fc7b6c8d90f4a5575ae4657d479dcd493abecda8f531292530f426969d9299997e276ad14f0f8da4f3f28e51d8d93a4653637214e491a3684a161878dd5d5f236b5a173b51e6a2ea9ca9b272475723691a134bae867c6d0b48d47a98b1aa70b4ed2746e7e28f0b52d3b48c41a131b90dfc85a666d8c13858e4ed0f49c87c6c8590b9390f8ddfe7e237693848a9c3592368aaa48dc446fca66a4ed3348ca6c6e43d3)))))))
(br 95
(br 179 (k 6 11 0x51d2ca5d4cdf18eb78abb1d2184a2323146419673f17758e17332468aa8288a0b0314b85a8eff10991aa6999352c4a5385763a911488b53855b1b) (br 197 (k 6 11 0x2a69fa438d24e9fd8c9fabf7126a9fd1c5bd154b52781a8e7f89f6f4e154cff57d478593f22294ad45d386363fd5351e477f) (br 203 (k 6 12 0x1736d98e90c6d4b24682c0c29b639aa42a5aa69cc9c8da1693a72ff2975f09f38616919ff4724293a0733) (br 215 (k 6 11 0x3072706fd4d633861693cfc56976b1c6c26ab1a431b40eae4d55f485534e64ea3a6646d2149e7f73) (k 8 15 0x42d5f3fcaba42b1c0c48e429aa072703396651a7c5d386166192781cfc8aa1624281d5d6b52d6f49d762d4e156890d5d6fb1c6c4cd5d5e5634863610b55ec735485539394b49d337f93554d2142d27af8db48429cdf85cd68e40d1b51e7e9cdcc57d47859867fa06918e12ed638d90b24e90c0d2346cd648d6626690ad69ca8aa5aa7275dd5f51c81a373fb9f1c51e4642d039f9415153f8d94b4cca9c9c99bfc90aa693d7ca9a6b4723693a8f3f4e6e7bb)))))
(br 89 (br 191 (k 5 10 0x43cff42c7fd4c879fe88a126c95394a172309f85cfd27) (br 197 (k 5 10 0x48c9fc3d2127eafdc481aec91d8c8196a7fa4642d5a42d3e5d9332eec652d3348e1f67) (k 8 15 0x3fd23246db4ec87c2c4ee1e7fabe9f9dca9a464cd574fe1e93a969d95f858bc6da16486768f10f81a42919b67fa16a722a8889da96b5c0d119191148cad27c9da46c9b36bb859fe18f4b4cc36d473f87d9c819fea9a4654db69da162770f57cff4fcee4ecff57d534fc559b69da165f1794b54d234ed1e27e5693e5dc2d0f10b6795787c8cffb3eec4e64e52e1eababe9f8ff57d3b4fcee4ccdb48d3b21f0b1792748d3b4790342d4e48c4f9770b3fcab9bf0fb3e8c33d1137e469dabe7f93b52cbb18ea5d7e1655d4b4ee1e43d634e64f97))) (k 7 12 0x15a41c2c31646829593fd414162a08aaeae4d988a37030df2dd36999569f14b48e162b30b999860ea9cac4bb416068dc84312c5d8d6b64e7eb9a469d89196aa94843eb0e37352522c54248cff46e1227e22db)))))
(br 107
(br 179
(k 7 13 0x819b684c6d390a5aa6db8d8a5c6dfe52e1659836ebaa99871b506762e71b9fca4444d999a731513554d478d915a5a7e42e764ed0999a069cc8442cab2be5da1ecb30eafa5a57c3765dae668d899a3664c256b51515a58af27ccf365415fe7717)
(br 191
(k 7 14 0x15330e6a163a9a7f29307276da5a4a5714d5479095349d458bc6c90858e53218da1e7fd2c5c5b6bda6a96a4e2ed0f8ba433b0aea53276d929545119a94757d27426422ba87d4c87cee2f0b11b4550b49dc2a8a5a4b55988a725c54d4464303)
(br 185 (br 144 (k 5 10 0x54c8494f3f27eafa96a9c5d3b51cafc2c99c9d03) (k 7 15 0x10915759d39116357143d9656511426d73354c8b8ff58e6b1b51c8bceca5a8e9da22152aecfd7127f534d6364d61642d4b57e2f291c24cd0f51eb2a8a2243d0551d1746d4b6cc55390cb2ae6661a169da3642d0f51e6a43d354e6ba3650f4e60640e7f27)) (br 215 (br 197 (k 6 10 0x46d2127e59ad6afc5cb1b66c1b6c5062e90cec87a2e90d4c99aa654e2f0b24e4b52770972a888da4f416ca224464303) (k 6 15 0x8dad69da17356658f0a98da675d5c43863687a2a99a5a5caa26ca229cc0c93a6696a76afc84485094b6369da66bbabe7fd4c40cc3bda1e66d7b40c531ec99a071bb7933b5890cee4e5ad87a9abf17)) (br 221 (k 6 12 0x42d1b2372116b99933a590f9dc5cafb1f532a6ff15e5e5595a5c25c9b288a7290c0c22f3f55e666da764ecdb939fe28e9db6d2126693c5d3f8d95351e162bc85a3696a4ee12e4d925b11486078b) (br 227 (k 7 13 0x57d474ecaf9fe94a1288b6c9f54c93a372116b30ebe9d99fa9c5c5be3699946504a745569418acad2e1544b9365114e521358d94dc0c8dad6a3b069da1646d0b43d3fb191742cffa99534fd2199896a4ee1564b954493b6511486078b) (br 233 (k 7 13 0x4ed1114755d338d92985a77355c45bd6b99b069d933a5c5c8bd4c8a9174553330dc25caa26ca229cc0c9da6693a2eafa9ab4aee45e2b2111b36d3b42e6ab8899b0d832668dd2d5f8b94b9f9174a535a987fb85592e55124ed925b11819334552740d0b426438b) (k 8 15 0x1094552d4a5115c443d1199a5249e36a395f9dcd499a768dc84c1b66999b35ed2726693c6ede29733b596f6fd0f9d84d6676b42ebf172be18d8dad79f8b9ff5322a599334b5157091743c99a8f15ac91746d72a8959415b24b62251d05366724d571446430324e878db4849aababda4363243838d84b58659d2d3f5ae2e484879feb330e7628f6324cb345e165bd6b52cb5a0493a2e87cd59914b8bac6879677b16f5ad4b8b9ff7157443e2e96cfc96a972199894a6a9da1699c3c9dc5cffa991745499a5a93b855924eb95448da4ed922e8da5b1126ab8a9a88c86078b))))))))
(br 101
(br 179 (k 7 14 0x335591871b4146fc2d1721696a5282a366192d4d5234cd1b8bb85511598bd047091238571ac9931121e45ce199ce454e2eb1a22a5a7e7f91787a722731758d0f99882acb294ce37092468d99a619114a61321) (br 191 (k 7 15 0xdb45cc71c28899335484b5abea3a96485463fce1918ffa99878b14757e6a49d8e8ba423fd2349ca9c5c8ba22a8a130fc5a3c2d552b88e19a866ca5094aa4231c9daa73545d151b68bc8c91a2f2724e5d61321c5a84177179da7ea9917446464ed2785909879fe48d4bbcacc19aaca4e8b8e67faa4c994a72a8a2249ccd908cd51582c5) (br 203 (k 7 13 0x7fb6cc745d211114e61e4cd3e515be7f88baa55d24f351b6a9a2e95486f2a110987a4ea38be449fe1fedb4d8a3cd5532b317486f28f12184a8a425393258657dc27facc94aa29ca4288982c51867fa364d4b1d755345e52252c3514cd6091b42cb89771731dc2a88e1334ff888afa671757553849274ecc3426438b) (br 209 (k 7 13 0x2129548451e6aa998e5662e90a3c9d8ff6daea999093fef23fce14487fb6d362169da0c87a2f754cd5f1fedb2f95f36d212771753a8449d0b84a767092748d8648dfeb324e217294e5214459a6192954d117fb149fa3682a168b9172e32956592564cd60aa21be63bfd593362246d3311f1729cc3708879931731d8f1ff534fc94d761258ccd30cbac26438b) (br 197 (k 8 15 0x8792e6fc5cdb12e609769f31c918ffa990f999867722e909b6a722e6d98e49e6a90afc49d3fa5a7632527999174564666d7185a1e7f91748d0f30cff53acc54e52a8a42889c2848ff6494530487384c33fc91a1e619fea75991c54aa68b88bd0592a88bb3264288982c5246618ffa9a6636cc745d712be7fcd46698284a2a70aa49d98684c84be4d5334551b45cdb4854ea10b797ec79be60c5d5f22e9ac9cff6496fb18db4d5214ecff42d27a39113055131c63abab1c261e8f) (k 7 13 0x5c4709933521260a55211479aaa66390f8ba428f14a708db619fe424ffbc8e13fd121fedb4d8a94d5211b6455523866a4e643c12f8549933527cdb48470c5d4ea1087cfcc930d1794aa29ca4288982c5121849093258645d2742dc249dfeb3))))))
(br 95
(k 8 15 0x17751481d74a3cd52114558d6f8d9fe81903939215dd6f54d4736e4654e2e8f159b89279aa42216a5c9c40e4f1b0ad27d171747dcc939fe81a1648d4b2127fc2d03bf87fc8c7fccd0b40f5e42cff40f4621317273272468bdff2eb30690d3414e521154a593ab2668c97fa8ac512a548a9485356497657ee249ec6a38afaa6a3c2c85a228bc8d4b26a90a2e9f8d71b24303bfe2c2e2384c3576731758d15998e1425458d88bd649fddc8ad8e4646d237f911819034548da2e99c264367)
(br 89
(br 191
(k 6 11 0xb1a77232ecdb22eb5aa69da470b2430352c9da728aa2e4ee4e90b149d8ff4ee460bb37e5b3b5ad0348e2e8aa4367)
(br 197
(k 6 15 0xcd982a2b2452e2e82a2285abe7fa2a94a43712ec57d5355eb2a8a227fa4ea2a130f2066da9693d8c385418ba229a93b9490343e468a93b4264367)
(br 203
(k 6 12 0x6cccc7fca52127690aa7232429ac9c9cae233d8f57ed66fc5c99857977af91f335bcdf8b9174552181885a6a8accd57878c33853b919ff67)
(br 209 (k 6 14 0xdb5ad3b42c549925da72b8ac65c484b7c3f14cff55e1e5f24e5ae2e85a1e4a5097f9dca59b6a9a464cccf9d92785a3c94a1691a76a7266a59b69fa4685aee6186fc5d0542d2948e7684ac6879ff67) (br 215 (k 6 12 0x5ed214fd335acbb36d5321e909718b9feafcec8ba4e90a730321eb8c2c40d0b58e662c6bbb846dad65bb0cff918cdae31740d2958cff48e7767) (br 221 (br 179 (k 5 9 0x9da2b3336c84a8abba770b43c90c0c709869dc8cff) (br 83 (k 3 6 0x1174e5294845dc8d3b) (k 7 15 0x16351509252938df90db54145484bfc948d92a494dc55a649763fec62af2944499c261e4a5219c97c4a5274840db689e3da828a9097f854ae2ad246c92ec889beabc3c5dd8caea43392f9093fcb91fe5161ec6977b1a725fbc85c3fcdb42d4242f7e3fe1e42d6e57e763247f9b685a84a58f6299beabc3dbf2dd3b2f8bc9d9fea9971859b652e0663e468f))) (br 179 (k 5 11 0x45d0b21e90a0a81a2ec322a829638197785b845062e85a0a948a0c0e473b21687c2545276ff) (br 83 (k 4 6 0x1453fc919398a93b5ae2e90f04949598ba4379) (k 7 15 0x11736d0b252939759094530d8b6d50461c5494bfc87b1e26b0f4e64eaf9fe5c493b24bb24282ce6d640d3b6f90bab90b5b97c364a95c55a5c5925d957b18df55e1e4a55d4867225293a4206db44f1ed411c26c98715126ff3b89b2e4b897664a1e9c94bb197ef21722e8592727687c5edaa0a2a4a5fe43dbf63d5f3fc649769cdacbba7edf55cafadcbe2f296a990f3fe76918ff6d90f5c6168f)))))))))
(br 144 (k 4 6 0x40c2be3681cec54b348ba6709) (k 6 15 0x2231b0772ecab99ad6a5a3685a47172469f11b42e52a09c204643906bb26e2ea915226691c2d3f3f066c6d0545e52a8a728891b4450b4e5334b51784b6c564ff91a2e48d0542e769c93996a3703)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, true), (141, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 0 := hmem (142, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, true), (141, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, false), (140, false), (146, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, false), (140, false), (146, false), (155, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 156 = 0 := hmem (156, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, false), (140, false), (146, false), (155, false), (161, false), (164, false), (167, false), (170, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 171 = 0 := hmem (171, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, false), (143, false), (140, false), (146, false), (155, false), (161, false), (164, false), (167, false), (170, false), (173, false), (176, true)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 177 = 0 := hmem (177, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1.main
