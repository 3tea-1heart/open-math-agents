import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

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
    ClosedState 116 238 (0x40000100088001000000000000000000000000, 0x4925c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x100088001000000000000000000000000, 0x4104925c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x1000100080401000000000000000000000000, 0x4925c76c000000000000000000000000000) ∧
    ClosedState 116 238 (0x1000500080001000000000000000000000000, 0x4925c76c400000000000000000000000000) ∧
    ClosedState 116 238 (0x100080001000000000000000000000000, 0x904925c769000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 110
(br 97 (k 6 11 0x55cff2a622c977f87d265679b95644455cd4da2ecb52b4973bcac4ac842dc8f4c8892d5112548f20d3a2548f56956c712a5a91349d1f1d91f378952d71ab3) (br 87 (k 5 7 0xff24c1d63a93a22fb0c94ee429aa571322244d32b3) (br 127 (k 6 9 0x11329d0714e4f98e89a4c8ea26fb1134f8ad6389354b2c43916548a958a5eab058cae32257c163626b3) (k 7 15 0x4ec4fb2d43116499662a521325965d87dcbd2155883222ab12abb1614a61697a4d0f1d26a2668a2dcbf2ce3a4ae62132549f6b732cb52c44caccfa1667320889152649627d258b731cbf1264cb1ab32f849adc298ee588f64197e7d9cc39b1ab3348949624c89f88992cb20c63a4d0f13))))
(br 90
(br 104 (k 6 13 0xd92e4951133e95e27d1353d721c9693668a25479225818ec44474ba579146c87da5eab2fc5597e5692ecb2ccd35c90b49cd343839ca47d2e6268d082a2a3a2ad5f0512e14eab6c9119ca92a5) (br 89 (k 7 12 0x27cc315e61a4cb89723ca9247c27527133fe528d0892fe3a1a71d83a3e89a6431a8d89895ac2b93663b352be9a84c55ba5cacbf4bd1393844d1a3aae5394a499629a7110ad13e4c9cdfe484c74d5864d55f05) (k 7 15 0x42c5c94e5bb4c95bec9aa0a44446a23355ca42c316e18c8917e992b44c8fa8f10e971ecb10f64ba959644c65c9c658f6733fc9518b0b2fca5498359fc6311ead61856a24c355b1c898252751e4d64aabca54987dae4484795c9f68f0878ea0aad5591349cff2b5a69f)))
(br 130
(br 97 (k 6 9 0x13d49489112951129d1fe23aa9254c8acb716d92763a6aad24e7f87faa58525283dc5b6ae8050b4411e4a54e66a3fe42cb) (br 127 (k 7 13 0x27432d3e195525858ec518e6b09f2a5965b9dc529624b95e65a3c52a628ea548926649a6a55a8665a26a714383b0a54c4951b214491d23b2131d45b088d25c79264a96289be15252253a4a91341c895784692b612facc18e99e1495495b649d259f91349ea6266b68d2a294a9cc4e6aad) (br 87 (k 6 12 0x1332ce42aea4e9fbed071434f52794a8b0b252a2aba9a96713137574854d626b084cc4d3f47521a2a5285b6c6d9a2ab) (br 82 (k 7 15 0x36c314da56b1cbeb452106544d7e418388c2cb478834a89d1f737126c762893de5a10c789a4e8edc5115a5a2a924e6293344c83127bc98e90ad2cb25463b14a2ad2d1549642b58e908c72ac2db49527927e25489b6d3f484a7c49134452149ef2990ee0f6d14191e4a94ed906296f1342d274fd8e217856d863c4d274fd520d931f5e53ac31349e6b39) (k 7 13 0x14353cc728669cfd3b4cc53c7d2f1a66590b2ad8f270c7d3a1615adb15ac71324491a73b6856b458f1b3530a9274ad948b26ccd68a3463a31ca90e6db988b329c9d1524a5a2639b6872f827552bf344a7099225665894e732b4d313)))))
(br 98
(br 87
(k 6 10 0x68d2d5b13f0b0e685a768b4ac2c47b2a489a2e423fe5668bec2e52a548871ad3ebb036c44454a95a3ecff49c9aa529ca231346926b3)
(br 82
(br 93 (k 5 12 0x4451f484959b63b93b195161dd3ed913f57e565f9fe83a4e8fa3a88cc4ad) (br 109 (k 7 14 0x2a479524147a2cacff858c75543f25d312b62692824e630b51e3f4d0b92669a2c61692a0f7d05c8fc97364ad89a7e07e4b95b13838b6c4d458f9452e4ff85cd41fea2b424ccae169d95324e4254d4360e3f650b73e8f2364792a4b93a8b9438691e441ae4cb2893350e771d) (br 101 (br 79 (k 4 11 0xda3891a29c492e9895b1308d5cc84b1) (k 5 15 0x791c46d2b50e14c431ccfa3b9324e8f64791345926c709320e4222c93898f224d62a9)) (k 6 11 0xa741c1cd0e4c93e5396f1320c33c9f29cffa58f6458bf27e1699a4c4fa2613e5694f13458954bc792c4bf39a863fc9d49839a54a71e506fb))))
(br 92
(k 8 14 0x83de453c77bca546393e651f45388721689966574618e836c4c8ec2e6a954f9d43598e3a99e5b9662cd4e5353513a4186b1d1116d9d53e690f2444e62548723a2547320cb38890b9ab6c6da6aaec4cb2ae29aa53214f84a8d689acc9f4b81ac4141d5d59c4d2f21c366268fa4a4d63a88b6d3a8d11f44d2a2553f8e9131dc5bc76e2ae8b751c3ef1e2baeb4d23b715e642476ca31cdb4e41dcd6a3a62958886d96ea3c865299)
(br 127
(br 52 (k 5 8 0x69cfc5dcd4774ac5688f5883f93f075db6c49b1c1ae228e8f29792b2b626b3) (br 67 (k 4 6 0x5693ecb36c54b4c46996bb) (br 47 (k 5 9 0xbb34c486323b95ab31191dd666595a5db6c498cb53d3224d62a916ec7) (br 37 (k 4 7 0x1961e6ca39accc727ca9) (br 32 (k 5 10 0x23479252990ece6b30995993ea707d94a3298ac4ad132a9) (br 27 (k 5 10 0x58ad22ca926c93345166538ea5bc753111a4c8b1236da264752b4a92ec9e5b93a7d) (k 7 15 0x1493649d0b73a8935888a0ef4d1f63ba4f2944532092948f24cacd1a7d0b120e99444fa1908ca4e65a0e889f5321f51ba90b13e8b327d1a2227d4cdb40c9338104a9cd322cc9d2dcad46c74475274ca221f499445892a54958cc44f844c951ad32735996e5392952519589522d)))))))
(br 137 (br 57 (k 6 13 0x1165f926b1274b7132589a28397eb30b327d1a23622514974c5638d09aa8b2b41d195893a264a72749f31cd15fd7747d2724d6f0b) (br 52 (k 4 5 0x4741d391a653d3c2b5b629d2687) (br 47 (k 4 7 0xd131cdb08e838c79c9962b49d29cb76369e7d) (br 37 (k 4 7 0x459a624cfab14748d34e6391e31e1675) (br 32 (k 5 6 0x36c3924c5fc44438624f8ec6db1eb588d9aa230b) (br 27 (k 3 5 0x11d4c432a6e6393a7d) (k 6 15 0x11d0a7238ad65823d26b1444992744caa4a70a6b71628ee369e4d6727d2229da3b3110e65821d624e94e6b0fcd96369e9c93e2d))))))) (k 6 11 0x34c2ecb332d3223d1a1968f274c7438752586597659a6475234be1a65991c7dd3c9f3484aacc9d29c4bd4e872fce71d))))))
(br 86
(br 142
(br 82 (k 5 10 0x688da6c8f264a930b17230d1e7f9568d1a24f9fc71) (br 74 (br 100 (k 4 7 0x29aafa76c327c9308f619b687) (k 7 15 0x14911e5c8a92bc698c2b9224eb890699d5720c20e8627554912a4dc49b9feb383aae5373fe56daa7e2a58e0eaa3ae4a9a29a22ce8fc64792a66a3917154a9230c878c9148c8b91724796c6ddc85b1246dc498e11ab931ed23ca925109727d72638b95bcc74386321dfe0dea5a3edaae461b1cff515351c863e2498ae7a2135a8ae569524a221f425d)) (br 66 (k 6 15 0x172691452e4d26d0b327c5c8a4d23caca18d7434aa48ccd431da534a6a5c8e4639b61264f9a5524486d9a6528c914348729aa323c944949561dd728d18e128f2c9) (br 154 (k 6 9 0x5d524a4b642349d288731914f349b2548518c9144e98ec90a931c9f23f515c8f24ccdcb434555e3223e89dc5512cdb275) (k 7 15 0xa92ea464d9596ba31cd9da90b7071edb1755488b2b1b65fa5ea5cfc5d48a4a5a125298dd6ba5776a6d18954531aea7fa51b658686a68b94a67e1a654862db68443bfc93b28afb643fd7365d2dc4575b65998e2e37531d3f54e5485ae25a4d9958d39f830aa471234d36de1418eb9464da1a6db1b65fa5f3f4ad524acc76145497e97cfc0d34f32db6549662bd3f49256a4dc457b448b45)))))
(br 140 (k 7 12 0x2bcc30eb295949a828b1294cd525469f42bcc39aa52689354949a9d4fb4d2929aa3e2a549175a7acb353eb249a8daa4864cd5493eac4252c39a8a93e89a9f5923fd2730c7d588641d66a0953acd4a21134fcd4c7c4a52b9) (br 137 (k 7 13 0x255455d45248da6a942a6ff4bd0b6d8ff1249d9598ec90612bc952c4a5a484fd14b0a8b3313e85b1ccb648d330c4bb2ca55c8529638d29aa599ec79c94f6c9673518e6d8db3250a328175a154b6d71524d1a286d90e579729f2cea1a3f4f28a63a66a5992cb4e66b29) (br 143 (k 6 15 0xc912f6494a4e66a34c654d652c305c4abb2997351445d1a68a1a735a790b528d330c8d94ae458992948a298f759ac9d31) (k 6 12 0x13b1b66884d68ab912aff4c49990620ecaa53247fac6560db31c8da2ae43ed4b4cdb663bfe5254c9334e4f0b)))))
(br 142 (br 74 (br 78 (br 100 (k 2 2 0x29cc3) (k 6 15 0x618be3e86da6a95d4561256215c9f65397f892a22e4c3248c2464b2b495244c44226224517f71059976b94f92618eb961a9251)) (k 5 9 0xbb2429a85b985b6858bf7d8c34c576b9176a712ed1)) (br 82 (br 104 (k 4 6 0x6d932971734728f49216d9) (k 7 15 0x1dc4ca74571ccab31c1f66ac2a422749721d1320d5236cb236cc3368ee2ecfb1f6834f8cb30d8eb90c730db6558a922cc736d2121d967da3c4389a4c87ea38ab4de6244c9363afc89926c18b92753ea7)) (k 7 13 0xff0ff5997e6914e6886a870d2649f4c307da49926c971584d9525193246b350c31dcb72267da7d7231d1e20e20ac23bb6c9fcbd135988744d2f53854ae4715f9d45c89f36c22499464c9c28fb2b2c8db228b322cdb1fcc7ae8b91a47d21d5216663ae5193266a85))) (k 5 10 0x19649bfc9d9b2989a30b49c42e8a98a4f1f277072569f9a311172c3)))))))
  · exact (br 147
(br 146
(br 104 (k 6 11 0x50cbf25e5c93523b2b4895eb320c8b24c235192b4698ea224660a25eb91a5694e54acb2fe95996c598a8fc2c9c8b9124594663a34a223fc874660ad3) (br 139 (k 6 13 0x28658aecc3043956a52b4c595a0c15a889453b554b961a1649a3c2e491cb91e1052c4c9a19a6bb069923434e8e6933b849a747323d1650d8ecb0d52c505ad8b15d926b30cba98e6c190b49966bf) (k 8 15 0x82bec1ff054451d65a6e1871f4dc5da76bf4a8d327c693253945cd4659f6a594b2ecd69e8ad315622ed430bb8ea0d534450b13e5bb4c8ea3256b0d2a1f6619965fc745892b113b8fb2acbf32c5fa0c6595ad354cc345cac1697f95efb52cd350e0a8ea2247d1d20a88a3f330be9b3338297288d6c82d2e6a4d4b496a998d34893b61c14d52e469a6634f0a5fc46a61571d4ec468ea6a911558ab9ad2ca5dd49acf4354758ea76952fcb11631995acc47c8291f9ab2c7f94aab99832d6705466b69f84e4ff82b2ea6a188f4dd1f54d43618b330c5598a5f9165999664c7519958cb2e68f9cc6327a4f51d5fa4c26acbb9aa6478cb95cce164751f2bac9c2c48907054fdf6c7)))
(br 142
(br 151
(k 6 12 0x618b3166d116a48c5c49a8ec7a1b2d4f2fc45d7b599762e6a1c5d9632cbb5f8471dcbf30d8ea78cb5154f9accc32cb759986a1cec2ed474ed662ad61296c99bb4532775545a2fb)
(br 95
(k 7 12 0x25629aac55a0c2a6568baab3322e63a4c998a63198b42d0622e3bcceaa358c74fc7722d174cd2615245d56e6cb1528baec22c63689339586b2ac7318d8efb2567d847d572b22e9a96b333ed2915649b1c8f4887daac952bce6b3)
(br 130
(k 6 14 0x30d0b0af295f6658ff69a1615efb4ec4696aab34d0b32ccfae93d2969da6f5d3670a09122cb72bebafb4ec52a76cb42ef6d1087a1a769bcfc244c359afe478c3286a531d9717)
(br 158
(br 125 (k 4 6 0x60d6d4aca52bc5a4fa52b1349) (br 101 (k 5 9 0xb52cc9ad549f9a34311e2671731d354feaa4fcc7346868714342e7ea4a6a6b) (br 167 (k 1 1 0x143) (k 7 15 0x1a68f62c30cab47ae49f9a6d13742ae6a8b9971dc8f08d2ded29f9f46a91eaf1aa5aae6561732b1cda6515a328b6123d579d85dcac2e657334ef1606bc1b2e62e8f2bbfacc1a68f16b567065dace562cd35346762eaa5abeabcae67370bb8b98e1a3a13765634e7f43))))
(br 165
(br 67 (k 5 10 0x42c27da29f91614a934ccab638932ee2e61b2c5d86b32d6355916699872b12667976859871f) (br 53 (br 154 (k 4 9 0xaf99e4798b2b554cb53d37) (k 6 15 0x4ec659f685986c70b5375969d9f6858ab698d3a4b44638c713255ae419d567d2bd6627c8d264259fec3aae86678b35d8bb7d9162ada62d5872b0b92acc7599fe31d2918eb93fd965da76859a73f)) (br 101 (k 0 0 0x0) (br 46 (k 4 10 0x771726184f8be379172b224ad4aacc5d926fb) (k 7 15 0x55a168f0f6479164998e2b4dd619dc638d26a95e5c9862e45517c7d2bc914aacc4ac95525664597649bec2ad0b478a60ecbb2ac8b24d662ccee31df6170ab42d1e2ec8f22cc730cee132b52b4c535456a55662ccc7345f6251661672b7d8c53751e354c537495688c33b8cc30d0b478ee2545517c6912ab912ac3598a4acc93256bb7d904045e0dbf57e8e21ace5655a76498b3515a6858b315f2b31df64f)))))
(br 67 (k 6 10 0xb9ac759292c325665b4c23d8b3165653d5565a3f331864f98e688bb4ad0c18abb2acc39588baed2b2ae868fe0d3b) (br 53 (k 6 13 0xa1a6ea2cacd11a685aab3f4d42cdaab291e5c91a6e95a31d8a428afcad0b9a895a86859f66312b319f7a71f685d7c64e5668a7e9925685b3d2b59) (br 157 (k 0 0 0x0) (k 7 15 0x8f266b324c4faecc318ad31a6619774342c63916598d5594c568a92fb22e27c62a3ebb1af47a3ec3376a39165da3eb39588f47e162ccddaee86344b32e24debf2b525f6950b4d46568ba7e326ba23e5f55122d672b2ac31656bb09f2cd7655d0c5592b598599572b63951ae9456955da4becd31f68fc2c5448b59926a1956619a64fe164f12b5992b62a3e69a86254d1525f685976b383)))))))))
(br 130
(br 139 (k 7 15 0x39956bb0c58c7ada6291998c34ed83a19766995eb313ba19168f42c9eab64cd76bf9332bd66bf2fe4789d23cee6891615b3322d4b638a1a744bd3999906196873d2b54a42cbb13aa53993d2a7334ed7f15232d0d5761b2c11291599a615abf2bcc3122b327cd345862a747328a8f1665f94b61354f62b5976fdab0399ec6534e8a27c9363ccccf6589f294932bc631cc7b20cababea98e6cb34e1713) (br 159 (k 6 14 0xb347c64ca5a2893515939496d2b45ceba56b3a912be32fb52d5350d110639a2bf498c6398d6419f70b153465662da5baccd18f90ed3) (k 8 15 0x4c444a6661c442447345997133fc16649a2c8f92654b2e264c52915b39858a59f7132729ec2ccb13d8985a98acb9989322d1f859568711e4a9bac33feba42c9d28a88aa29ed76e2c721616f132967a888d30b794c4c8c90e54c7c9daa2a3c2c89c46ba44d0b446a6d10bf3454f998d169a6e2cc54b0ca9b32baa8b3318654b4e3e126c718c5ed865b9dcd127cadaccd3091498952b4b32a58669d2c17e911cd66619a67b2722cc93bd975a5849ada2c2750e4993e689665493952986cb89824c731ec99aad8e44d574588f4fa1c4ea7aa50936392a23d934c53e911a3a7ae689abe1735)))
(br 110
(br 158 (k 5 8 0x94cd52f166658b321e26564c92533561c5d4726689c64418b732c83899f70b) (br 170 (k 5 8 0xc34cc99a76a1c5cfb0d94e5299a929aea2f1325227d5b45cb38997711) (br 154 (k 7 11 0x1765998655cac2ec7f95c5c659862fd5694848acccb2ecc38bcccaca973b2e6599862ccc39d99699a6f1f11f639a24f9524a517618a5ca4add7ca5a731759c4c58973ac8634cd7ea58bf2dc83899ff0b) (k 8 15 0x222caa62948bf3a962b52569da3e599f64a61689b549ca323fe52c523eca8ba469aa45e729899245d0b44d2f94d141868d4ccd544d39a291322f393fd93625614be522ecc332d0b44e238522e3552f8c90b988ae953194e55344d620bf44e8b191d4d56488bd74a9217499483a962b565459a1689b56237d19227f1145e620d5acc4547a486ac451f44e72286ff8c9312c4c9a2dd494a728986893e5d96689b5498a16225d63225f29a2db4a3a52978a9346761874512c6f8b93b4c5534a63e0d545eb2464fac0a632b889f64c5454a61765))))
(br 98 (br 154 (br 133 (k 6 10 0x45afc952c461eda569395febb135d4564a9ae9ad2a55a4e5792e6db910cb4ad6213e4ad3c5d4d9ada674954e260dc6b4ed7f7d226499a65d8931ac7b2ed7f4b) (k 7 15 0x4cc2b51a4f962b324c95aecd313e2d64ad3cd12b4d63d8a513a56a7c32a3ca96585f95a93459062b4d14ad664cccf69c4cac996438d32b5624ad7e34ccb89c7c4a8d32526b51cd94e85c89234af2a4a537d3653f468a5ae5794a469a57393644a46d50dd6db11)) (k 7 11 0x16695a2f4511342c599a311a2db48ba563453f4aeda8d12b6a8688b345efb4588a322fb4551e52516da9d065be8873a96213e68ca51a52ab42b289ce445eb27fc648bab244d3b42d19ab913bfca68b5d)) (br 86 (k 4 8 0x1291726c88f32cb346c4d0b0eb1f196c9) (br 158 (k 6 13 0xc32ccd34a44694a5899294c4c64a530b0ab4ed352bd6645976698d12d62ce9645cd52b4bc9ac5c22cc933e2e9ab4cfb898bf4fd1717e55b1cfb17e479f6d12e6164ed47227174fe32d5) (br 82 (k 4 5 0xd51a24f8b9345ab6d1aa356177d) (k 8 15 0x88d745c9a2598b3368d5324689945f963555a8acb54b11d4c94a8b33443b9664797268b54599a2953ecd4575666897d4f93514259a3eaad75aa1b234cd12fc932cc6b42d6b354aa328d1924693e59a3e232b331cd11a62ce2685a3f356adb4599a2186b93642c9b25fa5e75172388926ca34b132444d7e689667fb566a9d2fa5899246929564bf324b117e65256ba2c4c9b684acd469956599f645d727d18e558bb3ed135f959154ff599a29d10e58a5e0ab859f689b1cb35f97244d1168db48b8abca517898ab2ecd388863a2e4a95ebf85d75ab45)))))))))
(br 159
(br 127
(br 133 (k 6 13 0xdb3ee8b294ed3920f3330e6ecac94a76b6a73190dd95a769ca674d232d514334d63354a78ca97350a592a549b74358cd38384aa976350d335389f36d971d) (br 142 (k 7 12 0x2a4d3156a58c71523998e5594f2f18e5393e8765d0c2987623ac624d960d6b316693126cb16759dbe86db1b6444b92dc8d2e65ae8e539772f046a570759176a3b6d6615262aecab14eb336ec614eb36accb36e872b143494add78be6bc5f21cab322db958495b682ace6ea792b24cab5381ad2f59dad4f4acef33) (br 140 (br 110 (k 4 6 0xa2acd4328ad59cc8b276cb) (br 130 (br 105 (k 2 2 0x50d3b) (k 6 15 0xb6acd370b0ca52fbda72634b5d756d68eb6302caadb25516e64e6c6fb18364da362c5f5cd5b59a9e3b94e122acadab4a8ab37d8fb56c7741ec73b0aeaa2b5a344b5a56743)) (k 6 10 0x8d1d65694962889292c51192b1458db69dcd4aca5e51e563eca6a4b2b5d85169a516dab341db6286b341da6d5))) (k 7 13 0x19753166c1aa73b4ad3328a1f5ad929339a869b5535ae895b155952e9a554b74d5bb110bb36cd394a62a6846a9a4eaccad166770e2fb29c6d95f99a9e9b94e315f6a1ca412298accfb29c48b46d28933aaece64b05))))
(br 142
(br 133 (br 105 (k 5 8 0x18b315315fc539a256a6262cac568b7aad29688db5cc7ccb) (br 153 (k 5 9 0x20c559264a4ab68a565492aa71115aece6296a5369ebf18a2fd172a4dbb49771cd634eebecb) (br 73 (k 6 9 0xa1ca46597e9d1a245aac689b645b541ad965fb1c45c9f5a4a9949356a98fa30ab2f8d65157e2fd9793) (k 7 15 0x22c9710e5595ebf29c4ad4e731b6cb2563314e8397e6594c5592b29ccb5d96d6e4b398b8764505a79673151fbb95e59db912a6da2f691a39123f0557ec636c57a2c39b2fa623fa92dc98a0e8fa2f864ad0747c9597e83a0a8fd8f662e4d54a746831528b8534f8d131ca9327352dd561764b93e836d87318e4193e6b36d9743)))) (br 131 (k 7 14 0x1370a7559aa5c90e5ab4c6895213e43ab495314558de4fae5b7432ccaf1b645d8c5c966b1b2c698a75988d1736d996c52b29e9b6d350ce61578b17352d4e2acd6d3438b9e4c8b59ec62ccab57cac25c9f6d94e354b951576658a39964bb6ec62526a972db4d5673b) (br 149 (k 5 11 0x2e56b4a5a74ec54aac8b2e620e8699b6ca1a966db2ca59b6d31b3398bf4a676b3) (k 7 15 0x5ad8d4fa5c7c870ab2e449accbba18d32cc2dc37bb8de49893a785692662aed0f431ce3edb05da1d4b36e8667855966db126699674b2fe3eb1b2c5f9766599e0e63791643b6c6db4e3f3b04762d3b598ee36d3b6597e2ccbb36e6e2a46396e2e556db26e6a8bbb195d544bdd14d558ce636d722e676b32766db4c5f9b6cb8fccc62cdb4ed962ec7732e872f))))
(br 92 (br 146 (k 6 10 0xa527ad525f4d21caf0db6a91752e6a5b94b3b2328bddc47e7695a5e7da336d1aa52a22979f68b95b3114b9aa5236cc78fa3288a574f) (br 86 (k 0 0 0x0) (br 98 (k 6 14 0x2229d4a48b8d6b0a54c65294be8b4d111a6b3b75594a2a5e9cdb425319a2d74a6d542eccb21c5ba7659b6e3e98a5288a962754d5b54b858a536d4b8ba5f35) (k 6 15 0xd31970b26295841aa6a1a6617c9520c991bda6db0f2a5acc59b463e978bb34c974ed318b82fe9a36e8a4ac65117d84c9425b95edb45c9eb4616d5)))) (br 87 (k 6 14 0x444514ab4ed2f8298b191255d86aacc4d52559917299d95695c1c29ead23468b16525a9566aa7627cdb98a22354a52b4b54f6570b1455d8f6558bf8595b5cd436d95b2ce7717) (br 152 (k 6 10 0x13544525135556ba928dad524b0522e95b7492894a8a3298e6d253352560aad0db8f9967da1697a56569174ae7aa5) (br 162 (k 5 15 0x1332b5b69da0e7d8ad4cca785c1485a0ed53153d4452f4ad25) (k 5 8 0x1ce3f354bd2b139324e7250cb8f9f697a2e85a9333)))))))
(br 162
(br 153
(br 139
(br 142 (k 8 15 0x412325d67a5d0c565a1661976870b95694a6a98adb1435dd4b57d6765a76464c5545935d4b3aef436d8a1952832cccb2fd7632c832ecbf85e0caaa7a978cbb09675f95114bb5d9d2f554aab8ab4d86264d63e5750530cb4dd66ea69ec265b9468a1aaac2ac28d8c8776c8b0b1abeb0aa6d6499685723672a42ed294a444659b5a57d546d65f56bb1a962d71952d69b0a9a5656752d3d29adba1cac4a8b332cad25cab5ca0a4ad0e2b586d3) (br 110 (k 6 11 0x598a1acce685906648914989331cfb1312a4f932649624989389956af2862b2b1325298c90532495ac44aa366ac3) (br 106 (k 6 11 0x399a224439cad7e6392e24556db20c2bd2a4faec95a8620a8d534828aa6d579133ea76988db25572b30db5ca26d3) (br 98 (k 5 9 0x258c28888d48c4c536223a9354a4973651a0b35d25532b90b8df55f9aa6288a945d966af) (br 130 (k 7 15 0x68cf57d2b55d04192a68aa4993654a988348e6cb20e26284a5254ad619942a55f4d50b528a5274d244d0e2733d9888f254b34d51961842accd1579eca1a160a965a166d9773d274ad528a1cf465464ad618aad7d5150d0b57e0c4e94246a9a6893956a4489986d3) (k 6 11 0x1432fb671a695afb9d2ce599428fe14c2a0e9597fb92bbaf1512aeb79b584dcab264e44ad99d34cd1a1ac35f))))))
(br 164
(br 110 (k 2 3 0x1194bd1f) (k 7 15 0x1f4655b6529dc4d2f4ad1f0b8a773589a0e98a52958c7859358f8aca229490f6753d3711aaf8cb5497a573d2b42bc870c7beb1aa8adb13888438c6a5a77139aa622fa46c4cfb55652958a7c4ca1ca52b859358f8b5a6a9dc4d3747e32c5))
(br 149
(br 143 (k 5 8 0x5c58f60d9350ca1836ce773a8d342ad8f58cc3b9cd553) (k 7 15 0x5acc7ae335232b5a73591bab4b36ad8c7d9d6956696bab27295344a9b68cb8e60cdd4c4a1ad77d24aa9e44a1ac3692d689c66ce17298a2657dc499153292af1f0b11db8b0657a52a98a6c75534a69e4a632fb162a5a26ff1b65fa6a698af1f6b4d34992ae168cd1c5593292a8e5f54766e53070b724abdb14d38eaa28ca0f37))
(br 109
(br 137 (k 8 14 0x1aa6d1aa5d161345aa7d0faa6a14589196aa3498a5459e22948d16aa74a6a62b8a949ba7697cf43651a508512341b49db997ea11b29c8b994df58a6496d5754f8ccd49a9625291aad161b3a6ea792f4d4ea2d7673fd1f4d50e0a4b4aaa5130ab49a68db88b0d9d2f9d943948dcae45cda4a94a4c9a6c7463a3e2ccbf548b3dad115352a29a8510c5947da215b673fd3747f3257c636beaca3ab5d9d1fc79794a49eda53108d4456954d36e256d4d286b5ab69ba9a850bf32d0a43196c747eba50d6765cff5bd4f47cb3a9e8fef49ca2246e849cd366b05) (br 127 (k 5 8 0x3ec97acd3711e7d8692a52959a6b1d23a94c14b9a870b) (k 8 15 0x4a49d5348893b252b45c87f1c8e6544f650d516146aded231d4c494a2292abc307431ec918ea9488a32928d52766a568870e443a0a7b276d320ac1a76a6a6a918e8a1c14d5494535b3eda0abd9432af0648c746c96db9cd54a14259c15192b4464ad82cd488c9586416631f0ad4d4d515a914ecc38f95e2f67b11a68b1ec2a45358ecbc27df62edaa568fb32c3dafd478e8954f4ad49505989315cc9ad0cfb578871d54d2cf1d4d54b0b)))
(br 104
(br 125 (br 169 (k 0 0 0x0) (br 184 (k 5 8 0x3660a88a77134a444532349993fd11548695c93b94c7462aa31f) (br 189 (k 4 7 0x2cf132232909492a91b3c748eab2a3c651f) (k 7 15 0x88a764bd3bb3c4c89a5e5fa0aa1ca42bec195682d9eb254a531d20a6a9115d63a4a69ea3c64a8c7c28699574b92a5518ea724be0a59e52474a93156d88882c4494d3d478c9518fe64476ce94a228fadaa8a3385)))) (k 7 15 0x2fd671f23ea52bcd30b9469aa4c8975b85bced5b0b8911297e59d2f41c3b84e5993eb3b167b18f4b26a83a3e276ce63d6d2657d6f41c4dd667b0b331ed7672ceb7a6f8b16759d6d064a5192d53d14b0537596264b7415a7130f6ad91326f1d69a4a558ada769bc4d2f59aa6ff))
(br 99 (k 7 15 0x1325f9223ec753120aa51839495bacad6a6a6f134bc97a9b1f082a52cb126bf1967b14a89becabb38bfa3c2cff17259986978cb5ecfb52d6d196261576751e167fdc46199659c4befa8cae649b2d6b196499674b89967858a5a5eb79671342dff3514a5c9867fa1753) (br 154 (br 79 (k 6 12 0xca8ff57c91468b9414dd6590641d612b5661dcad69c4c29c62b2cd32ce27110af276859ce265cc6459d615cd6f2334f899ff1d) (br 89 (br 127 (k 3 4 0x2b69dc4d1d) (br 143 (k 3 3 0x2e51318705) (k 5 15 0x4646e96a8295f1a75eebecadaccb4ee325695fb097e2c25fa34b1356de4ee0e584bf2b65f13))) (k 7 11 0x34c6e9728eaa45c9a64651d23b112e5523b0c2548a988972591111ba8eaa6ce6d15669986888b0d3d438ea5e30d3b42c93899fe6323e94a175302e52ac329cbf34ccb8988e9ba82aec9334d138f9fe77))) (k 2 2 0x2e4ff))))))))
(br 146 (k 5 10 0x1a43906de6585344bf52d642c9a395069acb2ab111faeb32c2862162ad229a329) (br 130 (k 7 15 0x1076195edaaf34344ca1a16b1abf972fd610da548d336d4f51c6dad6ada77139a88993b3585aba6391330c899873b8bc646d86da274352e2f3705697ea7cd62636cc785ca46396e2c2b5c4e6b2f22e85a2331) (br 110 (k 7 15 0x9ab0c468ba2bb29be9623156da69176a89da96acafb29257174be6b134c4a19520afbeca52f9abfc68aa697a62fb0c389c1c2c52f9a96ea5a8645c9dae73589a631f0b1a69130c3bf91ab12fe6a126b9c4cbb2adab19) (br 106 (k 7 15 0x50e631708b36d3b89a972f22f2b51c67d69554aad76272904e963351b669c5e265ca8f191194c51722eb3899565d9a71125298a3295bec1b55d535b66895d5b54d8994d1556ddb54a98c7c58aae44ca52bc9eae5b622e2e284bf63c2c26a6cc4cdb2c63297a6288a16ff) (br 158 (k 0 0 0x0) (br 98 (k 8 15 0x1f4aea6a3e9a4ae9d46db324a519aea34991a2548692648d6e54b9495d165992a549588c71b459346b20da488e5590b94696abeca45f6522e69f2cd1a6917f0d4cf8c96a46ac66a0992a4ba34a74b12fa8d0b18b99f8d1a253d4b9aaa68bd34a4ad6a5a5f6d88c4c534a1926b1cd63e47e0e4ac8fcd53789868952a4a6b13978b1943352c450d94a9d362e26a68c7d1788a94a6cc4888bb3ed4a21c9f46962af) (k 5 10 0x12f3fd2b2272934294c1d0b173899871f0fac28cabeadaa5185899a685c44b1))))))))
(br 165
(br 156
(br 146 (k 5 12 0x14a6a95a167079daeeb92bd3d5b4b3a3e63a574f0bed662eb6a9ec32a731) (br 143 (k 2 2 0x534dd) (br 133 (k 4 6 0x26a9eaa7292269dc5d31) (k 7 15 0x535652564ed4d15a68a9eacca49499ea6cac619a66abfe2697cd53d0a8c4d8e979fe1963d9862b5a64595259c4d2f9a9b70526aa4a626da57070349625291a5692931dbb35056b166b4d4f44e98e9b856a74c79ac142e56652b56262aaa1cd4c28da9ac16b23754d17e11f6f2e4d589a0f354be7717))))
(br 146
(k 6 11 0x27d5336d7331c63957431676893ea9a9c2634d60d3baeaa6b3c7c2bd3b6d98efb15f2b1662ce76a7a6307)
(br 142
(br 154 (k 5 9 0x5546ad0c5cade6a98f130d58bcad2f151a7a8689c2ca79715655fa1aaaff) (br 149 (k 6 12 0x5f4b4afaad3244ea54dd32669a62b4ad434c8d5af145d6a21fe86e29691e4c95491aa50b3a18b369b54aca8eb8a5298a9a4a6d26e8dd6ab14234dd3a8beb395d666fb85) (br 139 (k 7 15 0xb5214a5554c527b0535464cdd4bd5f5de865fae62ecc39b8b330e3f8312a529ba4f55d829615ecd96293d59d55a8abe859ec2748f15cee5c95d1b4d13651a18e6ad0d1f59d61556a2b4882d0ebe85a44829935de865f8bf62943afa17572768989732cbb2ad7243986d3) (k 7 15 0x7d9ec89b2cab30ca18fa62b0a27caf31d7b7da3e53c63d0e1613f1342d1f6991f31d5655d474bd1f6584997e57bed1f44ccb216abb3b447d8af1ab134bc9dc7da2b329e2f9519d8b9578b09ab9f53d375bc639aab7e3cc9a7669e149ddecb5a77678f9575ed859782fabb432fe16157a1a3c53d375ed3e63bedfedb))))
(br 143 (k 3 4 0x414d50db82cc549) (br 139 (k 6 13 0x2de8d294ad26a6ea0a2e4c7b5846963354f4d54156685935498d5415a71313d828b7aab356eb0c524aed9d575be6a4f60b3b) (br 133 (k 4 6 0xa6a0b29105689679a8ff639a713) (br 131 (k 4 8 0x59cb334ccb9aa93131fe9ea632b) (br 130 (k 5 12 0xac923295453d689664a4a5556ce9896f4a44999659b1c49986ff9ac4d2f) (br 158 (k 3 4 0x57e6b1315f4de272b) (k 6 15 0x88a9294b755514eb989f11a9309f5ca5663b2c5cacc5c992ac8b9d3ade7f98e346529dad463a5230dfedd0a1235265c966d589a5f35))))))))))
(br 168
(br 153
(br 146
(k 7 14 0x1356aac256c2cae95f9aa9a2d30b9e95ab91b66396683a56c32c26d8cb50d8e1aab0b6d4d2ccc78f97357e6a979699585cb1c952c2db2bdf71d1354eaba36cc74d4d15b60a85a0e4d4d141c599424a9399a81a5669a90b5968c152f468d15c5354acb8a574d257693263aff23b31)
(br 142
(br 154 (k 5 7 0x1b92c2b5324acb1264e4495a9e9edf497922ab9ff55152dd) (br 149 (k 6 11 0x575931713456a56dd47f956dd16a6e92a750b55c9feb0a142a495346eaa51935a54d5c98eb095f44dfec507fadc374991e8d51f2752a3754d68abad5) (br 139 (k 6 10 0x465555a4689cc62b2a4c6aab92c2ab0b9a1a7a98aaa315554c6e655df4aaa16556868fb1c6d9065da3e698db2bd66d5) (k 7 15 0x364a51f685a547daa57123ebb91925e89d7d55b391f3ff1e3275f5cd555c6f63ed2f44f5e1557f95f716e89d5d69ad10c61d91f44cff2e4c3638ff3b861b1d2a20afb2eccb44d0b4f861b1d5257d473fd66a695598d748fa5ea394f42d1f6a9769e973235690d5b49ff5518dabad37db88c9c7d4d23f7744d0b3fd47ae8ad2948caaa8f9f6c76d4ab23e7db54c190e55d86cedb))))
(br 110 (k 5 13 0x1352dc993245f638c747ac29bc4caf1311ecab4ad114658ec3059a77358993544e5698a16ff) (br 106 (k 5 9 0x22eaf9179e93daaa9ab90d14ee168babc9ecc4ff) (br 98 (k 5 12 0x9bc4c6389d2e475534ad1727fa362654e3f350692e48dbe9132be0ab6905a6c4456cc519) (br 130 (k 7 15 0x65a6a9da3e32d2f5b54f888c732cad8c93583b0cc292ab8aba9a8952944898652a754d14aad27abeed42b5b665a17a7638c7c585f62224557a6b6d8b1a2fb9bc4c44d194466eaf054ab46395f3d8b9f683a1689cc4142db1673529cd189a62ff) (k 5 9 0x9dabeac94a64c4c326265de76acc5c6388d4f6faa99ff1118eb0aa71f)))))))
(k 7 15 0x4e888a269d62897a22c5be8b95548d56446b16ba072acad55a47d176acd423eb92bcff4bd3145d196a95b4d4f425f2b7f93589a0e8c9134ecd58fa62dd045996c789a764d44ee272f8b8ad16463aa6622a4c7574c2aba918cc14565728293541586b69057fa6325))
(br 171
(br 156
(br 137 (k 7 13 0x94b1457469c5d496ad542a58a689174c48bd7436c9362a168c9a6171172a8d6988d3aea3daa56d344aca1a175d2168bd24a1b45aa56cf48c8c713a639aa6d8b90ba9885a2e8cb1eba54885a87334a4a1cc5b705) (br 139 (k 5 10 0x12514b3d53482ac6c3186578b2a954d376a6b78ac97f35534995c9ab3b1436397234dab31) (br 133 (k 5 9 0xb9acc94b14f45ca22a5414acb0682cec6aa9aff) (k 5 15 0x2ccc39d9a6b9ab6a7a6e99c1d1124a9e9bab1a632b4bc3fcb988bec9da6e99a5e7da5719))))
(br 174
(br 127 (k 5 9 0x3ed5b2174323b3723a92a5258acc82c1c286aab6cc78ea2298a9313) (br 137 (k 6 13 0x173555b668a5657d31a18db344fb5555f9d95f4a66f1d23b4d13794a228cb749d8d588cf430d8e445296d8c73562f05) (k 6 15 0x1314ec5c86dd0d4d8ea624d4d39dc5c31462aa49dacebaab36d18f5f50e3a6ea7a62caf4c53b92a0a8cbec1b695a6b4f51d438ea770b)))
(br 108
(br 180 (k 4 9 0x4bd3b27a98a9b174ad53344afa8698dc549) (br 186 (k 4 8 0x4f525314b729b0b4654912b859ff35) (br 216 (k 5 9 0x1355242570a68ae29aa14b0aaab88ff9aa929d1359eaaa98a926d2e2bcac298a9399) (br 222 (k 5 10 0x5b4b0aaad125571276859ff3552445e3a9ea32b08ff9aaaa98a9399) (k 8 15 0x1173449f23a5cacc7fa167d922c724a8ca629eaaaa48ff9a93d525353c9b452626839fe859f64d5254653d5553152492a329ea62a49e4da2cc82aaa9ae9cd39749a98e95d3c891ee648b93e688c94a90b3ecff638c3172b342cfbcc93d4c485d3555524859ff352629ea9aa4a6a79369548ca4a2e32b45e3a3fe6a85166859f661ad42cae24a9a29a925465314f5555248b9ff3527aa4a6a7924a8ca7aaaa62a4e64da30d6bc9)))))
(br 180
(br 164 (k 1 1 0x13d) (br 169 (k 3 6 0x1ff254c4dd45d4d) (br 139 (k 5 13 0x5d4a52d63a6a8c73560b3d44531233552ab434a485abf4d) (k 6 15 0x5543071d638a1b16adb1e2631d3d4761683d9c3149dadcd35b63a2ab1d82a9a9e9053454d94a2292869b131d7f8aca534f50d4d4f616db1295853151d4d8e90730e4a1f71d4948ed367b2b))))
(br 198
(k 6 13 0x3fd43aca9a98c756d153227496acf48ea7a98af28ca53050b9c2ca530e9e9d92b8e9ff351358cd544ae32d4a52bcc944660a14989b55319e8ff9a86ea32becacdb45c98d9cb8abe7fcd63a4c64b75)
(br 204 (k 7 10 0x2fb594c48e949465ab3d11d8ba76839ff352a6b8af2aca529ac144c62e7fa0e89935526335518e7fa5e4d567839f695c948295a22f3541555be9556e9774c567614aca5298cad35195a1c5e3a22ebb9f71d53c8ba93134c67b75) (br 216 (k 7 14 0x185345714d5295249aa3aaa92a5694a62a4a82f548ca52474dd496623ecb9aa9192e67a4d53da49b44f62e95aa6b88ff9aa144f50589a4a5297254dfe4d5298ea748ca0a354ad9e8ff9aa4a5349ecac4667b174d63b75) (br 222 (k 6 10 0xa6c5c88a4ad14ad532c298aaab6e14aadc49d91d4ee2e2e54f8391d7fcd5492562562ea99676151754da24753153555b888c9874f474ff9aa9375) (br 228 (k 7 15 0x46a3a2eb549523283a26ad31505226619fedd16d9aaaa554ff5b54d9295a4d4d154d17829059e93d555ba45d2b4d63a6d0d5a6953b68d52b5259e8a54163a4acff6ea149eb0abcac2b8ada98a0aaa97992a6a94a92b51774c63aa69ba1925aafb1d314dd4953d9593db394f30d1d3fe6a4f69223a98986c7262d5585298baa775) (br 192 (k 7 14 0x8bc4445d194ddab3d27a8ca530522e618b3c5e767fcd4b6a0a83a7a97a6a525353163355286b6aaa4f531b3a1611389615593250b6d854b0b3d29a8d6562e326d0cdd474f5315365623264996aca87174bd2b9a9554d5fe94c746da325c616839076a5196893b294c34752f3fe6a41d4f30e5725) (br 213 (k 5 11 0x14d23a5a98a6ea4a9ecac9ed9c94a0e7fcd4a6a6a9ec5d53) (br 207 (k 5 10 0xa6b6cb359d3d24a9ecad4923a839667fcd46aac294c5d53) (k 7 15 0x1114a4be8fb5f6566dace8bc7483a2e7fcd435626a79898ea633d22eb3a6aa9c14b6ac298a7b250bed65315363a6e91daa98a4a51759e0a53cff11945f42bbc766a475cd5b64a465355267aa9f545c57d45d678ea32949539294f3fe6a4ad1798a924759158d4f525319e97d3754d24b2b59d1754d494f47f8ff8ecd7abdb)))))))))))))
(br 174
(br 153
(br 142
(br 163 (k 6 13 0x6392a4f9665489d3553b276916d8db3ebed350a6a54bf36df72b2bcc30c7ac94353d2b6adb629e0aff) (br 157 (k 4 8 0xb09ab1f312fb45d5f07dd85b69ad3d4d) (br 166 (k 6 15 0xbfc2b8ac5255250c521525acb92235b2c4e44290f4c89b2949e4d532a6a8db92da49296e6ab244dc68bfd1a3b8acb6cc77dad305) (br 161 (k 7 15 0x4d45c9b37122f5922f051f62175f655054884659d1fc19615beda4ddfe95e4c9aabe14fd0df48d2d6e24ae325c60bcb2b2b891f59f067fa563658941482d6743bd2ce899f62ce8ba6f93ac92b47e325aec3af10a9292a6a9715a99331) (br 172 (k 4 8 0x2dd7d4d49aa5663a3f2564d891ab11) (k 6 15 0x5ad675bd7b13ebd94ea934d5f2225c57d23f2564d8923375445b636d2a495614f8baaaadb31505445525c57557d7d4451f958c5494ff47d8f4f232b9956b8abe1b37157cff45eab35))))))
(br 130 (br 127 (k 5 9 0x276b5a9a8888929e73131435cd0759a6a638db0b323d1aab6894f25) (br 97 (k 5 11 0x8fb6d352a4c72d49ea228ca4a951b6cb18edd18e4d4d3ac8c1acec69dc5c659bb07) (k 6 15 0x4a93e6dc2cfb09bc64894e5292a865e0c7b26a9ba9eb24f543b6863ce55b53d555351118f354a5224e53d4d52934929354d131c50b6d0e53517252db4d55f1306dce54d4d62620eafc4e5292a3f3b))) (br 110 (k 6 14 0x11147c4d4f657e76ada5649a161ccc7659f64644798e6acd51148c4c24e267dabc4d5294de2644d8e2faafaab3550d198ba0ec30a7cae2283a525ad3b31d2b42c9498eaaa62fb30e26ff) (k 8 15 0x31e272941d1f11f42d299dab257d7d556267f89da52afc4c44e72bba764aeb3171ff0b2b2556271f5acd429eafcd62698913949134ee2e173354dd313263f4d19288a5683a1626f130d34d62698c5c899f7116acf44d5294693d3a9626489a8fe69c1d0b1729bc7daa2e53b252e6af9920c97f95f0b4649aa6f1f92a9a4d4b19eab4a6955949298ba0e8f8aaa331f4a5170966a85b8fa75166d5275722e459b552946c4c59a165dabc57d5589a56ff9a8fb20eff4c4b91731f4664ac5))))
(br 130 (k 5 9 0x9b9f685c945666a2dca963aa69bc4d110db31d231913754e26578accd67717) (br 146 (k 5 7 0x22eb917e2e5b73b2c4589aa8cbfcac962c31ab31) (br 158 (k 3 4 0x15922685a2ed5) (br 110 (k 6 15 0xd14ed5345e5295a6f134c454bfcfb13589c1c4d626839f698a2ea3c444dd1750e269da631f28719) (k 7 15 0x5651911a58aa694c4c94abc556269da8e1666898f1f9a834e9a9bc4cfb95a2236cd947e161a659c4e2e5366244d111b668c2d5e4ad0b7fb544a49d89ab422e4a511caadb13166bf56453ac66a2e58ab5))))))
(br 177
(br 156
(br 130 (br 139 (k 4 8 0x30c54a6a18e6d4d6b2ad23489b745f9a74d) (k 6 15 0x59d294c52f153899fe97b1c0c763ccba79ff3350d5389a8e44e5e9dcd494a7663a630b089a450b6566b19)) (br 158 (k 3 4 0x2168ca92d5) (br 110 (k 5 8 0x232d52a4c518e8b95268a9355594565867f92b32e2735) (br 166 (br 86 (k 3 4 0x233134ec9d) (k 6 15 0x1733693b132bd3b1fe36cd12cd774ae2698a76a3a5e44e521fd69364c78c86dc4cb334e2e4a63ed5)) (k 6 10 0x1134ec44efa52a769d13aad0cf899729ddb416695c4d0b45efa1d55f5f55a42edab51a29a83fd3badb0b35b691322f350b333cd12d66b6d469133fd3ad5)))))
(br 180
(k 6 11 0x15312956adb314645b633555242268bc16234d28e9d9294c69e4ee9a4a54d2cd5f4ed59b894d57e2e4a46ab7e62d35594de571d21668a5e57d3789a9283a573d)
(br 108
(br 186 (k 5 9 0x8ba3eafa333526a9ba8e51eb2a6c743fe6a8ea3305554a4a567da0f3d) (br 216 (k 5 9 0xafcd5314f48ca7b0527b1d55482a3a9710557eda41e7ab0aaaa4a6399) (br 222 (k 6 14 0x28ea9ac2accd495d35494c53d29a9ec75550d53766a8ca7a8ea62a4a5c8bad49aaf2b6a3246507aa935b0a7a98a9399) (br 228 (k 6 11 0x13d29b1d27b05554971315563a41e7a4f60b9926ab6a324769a98a929eaaa5553d4c5491e9b44aa2eb5) (k 7 15 0x17d464dd369ab3528e98a9b1d23b3d26a8ea329ec14414ad9a9ba8ca7a98a3a8526a82a7a4f63a9d554375859aa2298a7a8ea5c4aa2eb516d2b4b5226dd9aa625b54f4c53b5563a445594760a41e7b99)))))
(br 198 (k 6 12 0xa6abe8cafb3555531252aaa62a6c14dd226569ba61a633d1614f4dd4c6865869ea6c744657d9a9ba9894d829354c4ddaa9074ae7a5853d57d4d4ee3b81) (br 204 (k 7 13 0x1594c53b33a8e9ba8cafb351ba4d4c58ca9283a63552ab0512f585774dd4989a5685a0f3d063e9ea4a8f7314f89a2f5f464a9df66aaa9172eec2cd5295855955498d1e3a4c51954c9aa56a4c4ca4aa6bbacf0b41e7b75) (br 216 (k 7 14 0x1ab3d254ad294a6a529ec74c51bb5523294c1498a6a376aa9ea144d5556e95a6291d6a929829554d53d429354c5494f7862523294a62a4a7aaa8d5699b49aaaa82a7a465298e90569a744469a8ca52535555e5194a57182894df55f22661c666a9e93d5c52b29b1727aa3cd63b75) (br 222 (k 7 12 0xaca629dc756d256d49728ccf445d536ab2262afa82d348ea9a9eaa698d54536b25671245d9294a0a51e322e519aacd5490aad0d4f51e3ab6a9a5357182a7a5c4c2e25594a50529eadab29ec666a5569375) (br 228 (k 7 13 0x135554a523a9aa2e3fd8e68b54c51bb0511a3ea7a5698a4f4572fca58e92b6ea1462a0a6a93d1a3054d5551ba8ea5d0a2523ab6a62414d54769aa4a7aaa905314d5699b45f5559a9554c5298e9499e93d82ad45b54d9a87fcd5ba376aa465554a531828a1cd5312faa3d654f55495aaa8bb7f4d8e8b94654941e7b75) (br 186 (k 6 14 0x2268b96d222a49aa64d36e6676fa8ccd42a5595f66aa4a3298b7454e6a94a9a29a9bc5d675b663052326ed5459eaaafa626266a2fa5bd0eb24d531a7931a39714acb8ade9b1d2933d) (br 90 (k 5 8 0x6eadabeaab352aa98a531d41442d6f44d2faca933d) (k 7 15 0xa6a3ad5554952b4aab745563ac51bb0523a829194766a9e8c53746aa531d4b93526b1d2333d3c91d69a146ab2ac2aaa4a94a568aac758a3760a30acac7505555352333d428945b5599aa3a988b9992becd5314449aab3054769aa4a7aaa85999705314d5699b42b5473766a6a94d8e8d54eca52e4c39e93d828aab753d1ff05354bb92ba6b0b1d4b91d2c53d19705355a69d)))))))))))
(br 180
(br 153 (br 142 (br 139 (k 4 6 0x2ea529aa82d349da32489a755) (br 149 (k 5 13 0x15f63d1f0ffbaab255b62c9ac2948d53169a92d3c859375f5614a54da795e619ff4729b3d) (br 179 (br 163 (k 3 4 0x2b2fb4452f) (k 5 15 0x25ec5e24a7b8a764965298d3c9da17614dd3d57c4950ba7a7b59276b0abeb3)) (k 5 13 0x10b3fcd324b55b8a534f4eca7a173d069dc69eb5a6f595842de6e7da165bcd38fd3547)))) (k 7 14 0x14945d1947c4bd536a889b555394a2e8f8ff30e234d22e1594ee26d1286db54e5254d3151e2245e9a44cff41d0b54d179c8db31cc345e33050d34ee2e1a717829f683841dab134c61645d496e80e4a789b55059783eab25cb55058c94d95cf47f97223eb930cff6391f42c85bfdb62e4af41d2f3fd1f6890b41cc321683bfe5725)) (br 146 (k 4 7 0x8fb6d0b4ad5345c42d1f3fd4ad1) (k 6 15 0x8bb740fa68973194a50b45daa2172b45d4a56913345194a4dd629534d1496acf44a4c789a2297a324c5855662f05)))
(br 156
(br 130
(br 139 (k 6 13 0x34c31cd5aa9559bace31d37acac25868697aa7132b2b0ade6a889dbcab3569aa9a873b09ea770b26743534da42cd3c28ab31d5331) (k 7 15 0xda6aa8654c4c32c592a4b7899317da4a8ca16c718a85a5288a3212989b15252dd0b4670a13d5366713495192c9130d22a98b2946552db0931cca7b6ca92cd9931ca6943acaaaff1592d71a31b595855abe9596eca62618f1328ea1bfd958c93b277535654f1337f95f4750e4a14f566de94ac2a998f13494a6abd4785832d8e59c4e5f35))
(br 146
(br 152 (k 3 5 0x1b42955ab6d64d5) (k 7 15 0xc6b063eada7350d331654a5b636cd15f8c513a3e9079e95aa530a6915b35356b220f591a6dab91666d9f68babc5c95e1629ea7c52a869eb445cb6e168ca3f4f1b631e3e8c9532b3438bb0c589b6528db26a53ac616162d527632ff))
(br 158 (k 5 7 0x4ad192ab134c445d378990b59e9e2d6622a6a6a168bc4e92d5) (br 110 (k 6 12 0x46489a2e8cb54a922654a92c5186949f6839fe888c2b1d172a6275559434ebeadea9d344af0ebeca4aca8645a571789899922b330e7612661c4d5e34ec3aab13226a3a76a1c65ff35) (br 166 (br 97 (k 0 0 0x0) (br 86 (k 3 7 0x4658ea9a53134ec9d) (br 106 (br 139 (k 4 7 0x2177354cd32cc31d676d96669c4c859a731) (k 6 15 0x2e53b3fc9b89aa926898f4f4ad774de67134c45b91a36e6b2f12b3453589ca4a49b29985cb6e6a959662171363c7c5c8899ff6d2e6f63f8ff6c98f19)) (k 5 11 0x18e5c8c72e5534a4da54d7d46529ba91129450b3e694a53b132de94d6456572a9cec44e52af)))) (k 8 15 0x644654655a468c750d55be91145d5931d3a4aea62ab7d94c4c6369e44d8d9d88dac91f4452fb6ae4599765cabc5993e5b8df86d9da53134bcb11726ce9430d726ca1ca14e86393e59c4d0b1555862717be84f9671347eda17d5b4eb1345d1f56ad48ba621b4d12262b6a997c799d92f7fa92accd489a568ca165562f7d4682fa8d9aae4af3fd31b286d9b549344142949671f5c95e4ed2933e267f8b322cc73ecd6da22e4ed174a66a25335b6c4c95a3285bfd3ad5))))))
(br 108
(br 186
(k 6 13 0x2228c9aaaaa9a9eae5171198fa2ec31439aa3288ab2a4a0aaac4caacc4186acc4e6aa4a6282aaaff22e959a23456e53d47536168c8beabeb8d3d5951e6b1d)
(br 216 (k 6 10 0x2a6aacd4aac7525232aaae283cf49ed853152456aaa6295582a4a5363a44cff4c51d4287fcd5114c53d494aac74da22282c4c52b0cb93fcaac753b81) (br 222 (br 192 (br 164 (k 2 2 0x4f54d) (k 6 15 0x1314f51dccb6c9f1b6b354d174acaaac38523a98a7b7127a92a32d124a46a7a8ca5427b595b56151d4db9aa653553be92f475253feaa5863335)) (k 6 12 0x1614eee6becd49aa0f5527aaac65251474deb29eaab1d22f315245666a46507aaa4a5648cd563a98a9393)) (br 228 (br 90 (k 3 5 0xab30c47e6a3898ab3) (k 7 15 0x13d555354152526aaaa0a92e4c5663a88a3214282a6b594657992919496aa3767a98a926d27ab0a62a4a6a2b3254648cd55315253d368f49a94a8295a62a4a5554d8e86eafa82aab35465314f4a6aab1d0e2859f683a572536e04496da5563a6e8b94767a446622e5134c4ff29aaac770285)) (br 192 (k 7 13 0x13525555414a52b4c5494aaa9b1d135898a52b5727fa62928b34ad172ab358ea14374d55f5199aa3a4d51d4660a4bd4d41eaa4d67a4d4c542d3d3ed074ae4a6d059cd5552ab058988cc1525295862b53d5c9fe20b4d4f5558e8a53fcc32e52e9d15661889a3f3531566b5) (k 7 15 0x22f354151122e83cf53127aaaa62c2ace8bc752515f5f66a8c87dd65195e64a232a7a87133ed079e95b49507aa919496c2a4dec2869ab0ab5c76b288af28c9195e64a1666ec4c8fc750749468a6b19aa91d496624d525b0a9393))))))
(br 198
(br 186 (k 7 15 0xb9d2456d3626618b6c4d2b57d297fab33529e7fd5531179465599aaa688a52aa8acc469a2b3175554f59d6d98c14aaa32dd04a95f9a9a2d58995a6ea633d252aaa7a98c94a7a6294ac2614beb36b5abe9bcad174d6b25c5a94ad1717e9b1d) (br 142 (k 5 10 0x30a828b8ed687594d56d2ef5f4c464cd317e2e49656b8d353b) (br 146 (k 3 6 0x1196a4a7ca5793fd31) (br 130 (k 6 12 0x5647f8a6de52fa7aa65355341d0b45eb33555426f596a6273d16d5554f54af33129eb6a6aaac64a99b729) (br 110 (k 3 5 0x989873d5b555) (k 6 15 0x445172768c971a7ad6acaa6afcd49adb4a522e1f4b98ca7b550b9a76b5cd62644e168fa534d2b42b2549731341d1747d119a935265118cb1531))))))
(br 204
(br 186 (br 142 (k 6 15 0x11964571a7afab5abf354dd2929e9ba2e6dcc48295fb8b0a95a6e7062e9ad64306afcaeb2b3ac29ad1c18f674c4db4d69eb0cf45c5855ed1f3fdb623f675c4ff6891916bd0d0e2f55) (br 158 (k 4 10 0x4bc56d6d57d616aaaa5696d6ec4d31) (br 146 (k 3 6 0xac992ff2e4b6d3d31) (k 6 15 0x2c285a9215fbeada6eae31341d1fa78b9ac8a4c4d074150b7fcd457d479aaa6a49ab2928f311bb55)))) (k 7 15 0x1131fe89b56da5296d5a955294bbb16fa47d19568ff2ab132fdbb354c445cfb5549d93b196a95a6ecf4a9a8e9aab2565539e931aac1414b5935535585555b5726193536e76585557fa632517d20b3d616b2b5a629aada4a531afa7626b852deafb2632d8f57e6b2f22f43496aa161374acddecefb3fc686b2b6a632b4d68f1d))
(br 216
(k 8 15 0x171345354a54913d1751d6aa4a4a95a629298289ab2482ca519525bbd526a9895a466aa29b314d5554652982894d35554c64a5b55b525556e8a9aab05465252e5499e94d4d53d5563a6d262aa94a928a9265194a60a2530556905294ad4967a2534d5553d6e9175c5354f5558ea146ea568b894af28ccd5495553d41626529724a549555fe624aab25194a63a9d24a1ab3537494c15551aa5295b3d899293752561894b55255c9054a555495fe155354dda6a7b171aa6ea532b29a6e95b499892951cc4a537129a9ecacaaa9b17192a3cd63b75)
(br 222
(br 186 (br 164 (k 4 8 0x252649ba8ccd53d4c555) (k 7 15 0x16729a88c5d531ba565615363aaaa7b7113d554c5464db8504cd65675563a8caa68895554e7a4769a6289ecad5392a5426f595bd6b2fab9d3d675345cd563a889555b6325655592a7ad1113beadaa6a3a475924f54d3251d5c7128294d32553ac9535365223aca9ba82d3cd3b2a8bcf63335)) (k 7 15 0x1554c5615b4aca7a4169aaa9b44de7a564c9aadc45353158489cf58527a8edc5b64754d4c62e5353d95aa6951598e9721ab5941537554b99e9558c8b3d652b6a51992b444743556ba6a7a6ea3b731255aedea99ff05ac8beae71218657b74b54759224b555dd3d5b56150d4717261d3e3259d714ed474155954d4d94cd433ab5555193766a9ea6349))
(br 228
(br 186 (br 142 (k 6 15 0x1594a5554f4a1a9ea6adac8a6eaaac29e97d556e2db2da94a8ea1a629e9b76714f47d3751eb294a626469a9ecac50eb2a6c5ca7abeaca8f35) (k 6 11 0x113beada6457da694d6acd4a495230c54bfe6add5545657d9a96d8caaa94869c5e63050fa5854f2325ca536d56a63250afac2aab54ad899ba928aab56633d)) (br 90 (k 5 11 0x9ab1c951299aacc9ecad531434ee3a9ea6a8faa682c5c494a5226b2d4af24f56d5cb44aaa6349) (br 66 (k 6 11 0x4d5194c49aa3355294469a24ac9445c8da6c1492a624c60aad22698a0a5295a92cf49aa2e45d3529d2b5f93dc78d552c74245838b9a27fa56dd) (k 7 15 0x9e8ba7fa624c529a694d5c5358eb543ec949511992ab450d3b8ea4ac54144d592416529ea32a4b7464452df5199a89594a8fa33354c6da2267fa0e8bcd46ac66aa5b4bca62aaab2a59285355992a277d285193255a5b57d55559111bcb124d50b44d17446b24cd360a233059e9494c53d555ba12baca6b475346e94a69d563a6d))))
(br 186
(br 142 (br 154 (k 4 8 0xb7c657123264d853d57ca1d6547) (k 7 15 0x9bafb592a454a9ba96252914faca9aaaa8e8f991556e2db1524a90b166ff15285e0ee2c70b8a634f5867a684a75b6aa899198fd9c342b8b0aafd3d1f4dd47aca5259d1f53e621ab5960529644dd3269a9ecac48943aa9293269a0c23b8bf43536b317)) (br 158 (k 4 13 0x2c2b99f69bd2519556265cb54dd49445dab31) (br 146 (k 6 11 0x7f94a61a7456529325fe5cab434535aca876d585550bed655a4e9115ca3258519b6d3c36ee2ceadb31) (br 170 (k 3 6 0x252a4c4d1f464dd) (k 7 15 0x11747c3569a29a36c4d17af8d54e9925356d627228c8a49496a94b1330c89b1294bfefa44cff5699d292624c9a79ff7d5acd464986287132a4ff5666aa494998a32dd2f244cff16f89a2ea9d666a1895e69aacc5e6251d5394831cc39ad3e3305)))))
(br 90
(br 164 (k 4 10 0x26b1326a6eb371747d293ed3755531) (k 7 15 0x2acd317261a263fe6ac726a699f695159624b94a66ab354c6ea3a98a7b2b0e2d65558e9aa82a229aa62d49354c57264a5317089a573d1aa52c95111353c8e6b22ab1d495a924b11449555b5114f572d1))
(br 78 (br 105 (k 5 9 0x414659294890f1d159625299aa92a9bfca49b650b0cb9) (br 75 (k 5 11 0x26a3495a62a0b1321c95aa62ccab9aaaaa490eff0fb8ea9e7f9a253a9482a3a6eb0cb9) (br 225 (k 6 12 0x2265c8a3b14c952987352b44d62661b744ddaa5697252cf49a922529ff050ad5c98641d057fc94afa76a6a8f1d) (k 6 15 0x23294a448726a8ca929e93d55549da949b995a4a60b1320b4f20a4a63b3b1b695aa6475299aa92ff29264a944151d2966a4ad498c91a5bb0c4d58a9e95ab9)))) (br 66 (k 7 14 0x13182a534d554a526a82935aa94a8d26a98a32aab145c92a52c949aa624d519aa94a929f48c9794c4b94664aad2aa9b9134c60a5295a92cf456555535b6b88a58b8a59595f4ed5551cff9ac7498a324ae3aaaa7add) (br 54 (k 7 15 0x1350589e6fa5089ad65a95e54a8cc948ea0f551539e8a5aaa6a34c63c2c7faa735ac8a9d493556555495312b6f24756d2b63254d5947653050afaa76d5266aaca6241d1f45d254c6aa82889cd50b45d054a482c94d1a68b3344bf3ed118eb54322beb13351fe9db525cc9529a690549662a493549519aa8bea333555525ce92949492a57315549aa6349b69254655ac523250edaa4a628ea7a50eaadd) (k 6 14 0x4dd1126b199e93142d1f4a69a345358eb555511a3ec949526a32250d65294664aad1715b5314ed558ea4ac527a94a3b05094a327389a923ed5e4d555415864a505525fedd))))))))))))))))))))))
  · exact (br 93
(br 92
(k 8 14 0x28ca548cd311a4381cae3171147d529460f63f9355d1f48d47428c722c9b5329507d4986d92a2e518874a842a1c975389ed540a4fa42a7b19415321bc99aba92a2e3b84d3ea5c3e906af10e4ba541dc9592a4d1ab323e8b83e8d74d4155d06f418fe5f8d68d2333d4c846afd4313249b5d5e4942347abaa65664946ca631707fa6a7a995291942d46db0e6838fe244a53786d57426a353d475320f2b31dd0748e2e117368f28d079468b48fa568bd353d928a54f54e9f)
(br 107
(br 153 (k 6 15 0x26449eb2cc90794a929ca7b5516153d074f6aa290989a579525294e6abb924e9ea3a5129a254995ea7a650a6474295fa0e1a5499eda428d69a6aba2e9295a63a9e9e4aaa7a9a94b19) (k 7 12 0x12659c9d1f2f247d2f45d0645d463fd351c5673b1fe97a4e2dd9358d5749e168bd4c14c9317eb385d2c255172ce1693d0c42d1fa79434dc3ec7d07ae91f4bc97a3e9fa16ff41e4a2bc99294a38bb6c1955e7f8bd25593a79074f59353d3223ad6d3cb35394f12a59a9c99bc95d4c62f23))
(br 89 (br 127 (br 142 (k 3 4 0x24f2b2e65fa5733) (br 62 (k 5 8 0x1451325195e4b94c234f629a5f2b26b072aa9a8d629f3ec492f19) (k 6 15 0x494a710b4d5741a532534bd0bf0bd07164d29d928c5ae94f59064a69795753253aaa412baaaa4a0ce5421c692757d1b532a684aa346d22eba2fa8d5749d9294f452baa697b31))) (k 7 11 0x5d24c8b90469a17452772b0713150a4a8ae8ee5f5bd171bd2f3ec744d49bb5295c9cfa085494fb27ca89ac8c2febb2741eb220e9590c3ee5495316622865fc2d2f4ac24e170749e8a13e53a149524e9ea663aaf)) (br 95 (br 142 (k 4 7 0x1593647f4d4aac9d0b1b24c8f2c5) (k 7 15 0x9a8a326695a469f93d7493a1662843a7c6946bfca290b4ec46ccd2324717ae832a35b636c5aaf11aa284aa35febe87b8d18d92a2e37a949d8d64cd2b48d0b21e6218a9aa329f29ca37f81ae464b18a239b68d578a51ed341266dd155e2f8da3488bd357d6246b52a4e4d07725522958a70d248869464e28b36c48a55fe36c9952a744c54a1355f3d)) (k 8 14 0x65083a646f4f9166b20e8ea9a5317c22e4e8ba0e770be3bc7c2bc8e90e55a449d2163fa3262a9516264a54f452a744c8db1d4f8ff10e5192e7d0e21ccc43ec743fa32991fe9d5ea9c52a4615f2b0fe57a9d1613aa5475b61f4992757a831fe4c846abc9f266ba0ee99a46958d698a94af3fe9a2663a4e89a92439264a9a56299531f51d999354764651bfc919231ccfa2ea7a8ea9427dfe8e8729494a9123a528fa36abd4e95)))))
(br 105
(br 92 (k 7 13 0x1ec8faac358fa9d84b8ea7d45d424ec378f74b2268fc9c975187f0b63fa4c3f906a34ca548ba162d491a643ea9d1e379470bea74ce7e2c295a0f5d14b3ba568cd363e5748cce4977facc2845193cfa3fe4a8b8de4c83228c562ac872448f26493398ab26485a2ea1a468fa8c4cace961944c8de49a345d4f672db) (br 83 (k 7 15 0x1a47d174a7a3e6788f47ccf1fc9fae83219e47e7d87158afa9e67a3e731a49ab0e25992872783ed74aeaaf4d0f74a27b4f47ccf13a48a7e9611e8b1fd1f33c9f2ce731313e9f867a2c438be125229527eb31e8479f45596928cfa20d2c9f8fa4b1543ee945f1666927907296458ee4fe1d1711e3793e67d5c7f4fc478de3f93e0ee9144d9e9ff245752a5993fb71664fe94e622c912552f1d) (br 89 (br 127 (k 6 14 0x1acc51bc9ccccb52c64ba7293a7e49d9b58e3e9b9b6174b527c974e6669194c27856398431ac6e6dc8fd8e7263a7e48e4e4b9dc8989910e95ae93336d2f072729392e42e4b19) (k 6 15 0x1332ea5664a1d3f938e65f0b52f93c8e9bc1f48b2d5338ea3c588ea95a7d1f0ee1dd5f22cb521d334785ad1d1721d334f864d4db09f63f13)) (br 80 (br 127 (k 5 9 0x41c53ed68f93383a9b4b23e466269bce44d60e8fa5d27) (br 137 (k 6 15 0xb5264ae93a9ea0ea6d141909f47ce73107f27ce61ce971d2664592c479926d93e45ce65509f4596a9997c678e6690fe4e5274ad079987741e2e1956a910b72ae9e3f8b720cab65e3e7d) (k 6 9 0xd2bd1f44893d9b8bd4f6563ea3f2724683a6e5a9378b8a1a7a8f20e6616a934c82fcaca5c1c838e6831073f1fcfb1d))) (k 4 5 0xfb134749926224cfa2ea9ab1)))))
(br 109
(br 75
(k 6 10 0xaf68a168f3fc479063bcac7fc1c47a1695a0e7fb148b9a24ad337f8ff45d5eb318a9aa3251c62ccc6b1fe462bb4348ca79174b49492cfe0e4cd632bd4b5a4a594f99cf616d7)
(br 99
(br 95 (k 5 9 0x899fe4d5748994a9d13345c9d2aca5629339aa171d) (k 6 15 0x9ba2e4de66530ec47508e218a8b3595d1ff930fe17dbcfb13049a862635c7c7f89922e267714f47c9f89a3a8314a17a4ea86264cd1722c7d8e8994755e8f))
(br 81
(k 6 11 0x1390a68c9161fd195ca3d3747c7fa3e7708314e168fb4485a3e8e9fe4e962b32bab79fe1cd395763e4d696d7)
(br 87 (br 165 (k 5 15 0x50c7342c5cc3b1274385b5d3f0d136616b32fd3b29ea1ccd370ff2f1aea1967234ac5fa56ff) (k 8 14 0x1673f2347d2f51d09e178a1479a244c68af3234cd7e44d2f45dae21457365664757d10a7d13265d0a8bcf4bd0c868a3c6b35cbf2cc565fcb31666b14259a3c359a34f29e9f9338ba5ed71febf39dbc45dae235665fa5611e59a34bd4747d428b329ed393e91ccd43246a1e1c6b97e59d8c0e10a7d2f4321668d474bd158abc2d3554489add431236b9665fdec5ba86499636327d74265195c88ba7e99a47199e89ec2cffaf9133f83aa3c93216862cc8536898afc4ca3cb34697b39)) (br 69 (k 5 11 0x3fd0b48c464d189a465596e9b89ec4c3990a9ec7458a6eff5f89f6bccc5093a4cd234f9574b) (br 153 (br 57 (br 85 (k 4 7 0xb94c4664479aa33134bc5fa5f17) (br 89 (k 5 8 0xd6a11f489a348f2c43a962629b2992768e9ae9d) (k 6 15 0x3785929a849d2c446a6a479ae2aa82aa2afa6b4d5749d8f8ff466560fe9c94d192662635ccba3e469f0ff44d7e9308d4753e44d2b47d4a5893ab7))) (k 4 7 0x27c8723c932ac44c1947e7291afd4b)) (k 4 8 0x29a4ea7a8ea46bf2dc9f)))))))
(br 133
(br 89
(br 92 (k 6 10 0x2648f57d3d4fc4682315cd9a593d2346d9c93d42abc056af23d3f9e92b4f63b272567f8b7236fa4cca745e9a2c33341d178ea7a9727aa3) (br 107 (k 6 9 0xaf9fe8fa5c51ebe41c977f97f331a23789e8f97f2715948d321d52a508ae55d7f50cd7a87335387d25526af) (br 127 (k 7 14 0x51d314e49d634bd2669592b9f9334292e9c96f98d3499a6375262acd94a8a769ca622e691ad33331d57a6d7444c59ea72b63aae9f9732724ccc51f5256193d142334d5c6b22d4a74668a98cd4ca93fb4afe519454fcc95264f1d) (br 87 (k 7 15 0x4c4654aa52529a284cad2b5326633d276bbb52ac93d988a5a7f3da29461273d27aaecacd1939f42d533344bfa596f3449e614c5256ba4acbf4f50a4b97352499cae4f1d12a4ca724764e12d27429b45a85a9f45356bb9a7e83b06a1d14a6c4c3ecec95cc4ea1f53162a343d91a0aae24c896d0898d1efa91a6abd) (k 6 9 0x2565fd74358ea8d08fafa7e5fa6b3d2f4b9a0e28d27bf8be24e5f21ebe2672b41e7e5fc746394645a564cc9ec9ebe41ede8f97f13)))))
(br 69 (br 107 (k 6 11 0x2ae3d92624d2e5f99f4b2dc58e8e9da2e44c93a5abcae97a5a553a6a3a9a94b4e67b330b733da24f4ca18c935f8b7299355162727) (k 8 15 0xcf2dc5595e8c93a256af294ff475a28f1fe95d9d7323a2aca350ae6b3a0cb3af23fc8cabc9328cab50c4c0fea15792e5b99f0715d1b468c749d4788fb3ae62f847ae6af418a2abc9d1571d4c60e1692354ba6a4e236ba8eabc4755e93adc4793ac789b1444cff1073e8da5eabc7f95e3fcceba429934ba7e17aaf514ff4c4578ff7313d2f55eabc4e72226af2473f28f4a3446514a7f94c32a7b1315e298febfdcc414cfaca9307a5a9c4e6964d51d9998e938ff2627fa352712a62ace9d33a4a98a4fc9e93c75224cd274fcbe2154b4f49898a26c741fc85509312458a8d24e6d5787fc4d331bc83a4d0ebf)) (br 73 (br 99 (k 5 6 0x15e6b18b1f232509a28f27aae9223fd3a2d63abf) (k 7 15 0xde7fa7ea72ac559fc670cf2713995a7e46abc9fa8cab93931f4b2355e9f93f55cfe44cbf47e4e4f0a72ac7f4fc6799a4e2650514ed14fd462555e5908d5793a509461fe9f9cc4f2bd4e2bd272fcd729ca36898c28caf5393f2bca349c6bc1451a4f1d689b497)) (br 65 (k 5 13 0x34468abc17f6f278b3aa68ba7ed1284a747ce629d7a9ca8c97) (k 7 15 0x47cbf0739994f47d131ce4e21c8f5789d2658ed114253af4b3a3e19e579ae2612e8c9f4b52649d2267f92257a5425539a7a326d15ed15391f29d7214e5314f53a338b14e6b50c32a331347d4223d1f638912349d13a414d95c98b44d5e52a54529224eb1d7ea3)))))
(br 85
(br 137 (k 8 15 0x68cd5434645f92626a62dbda21ad3e5eabc344fe214e25f9660fb3550d8a15e8fb44a12cd6e345178cb1caf85eafa8d2e4a39a9438e91757e9a23c7a5850729a8edac4f96b8b29b3b17ea191e3db785557d9aabea19cc518645aa9e2b286af96a3dae8ac94a51973351559ad353d9cccc1fd16579592b2235b25cdad072aaa7ce66a10e528fa8b1a2af31d8a1acd94c45091e912f4a7a1d2c556ba2e4b3be97a172689665ed1e7a57445df53d2f66a27b6b514a2a63352962f27) (k 6 13 0x47d2f4d44b60c931318fa0e93ae493c7452a66494b51f533125a3d749d0b921c5dae93b052f450cb3a3a673d0bf23d26218b350e8e64c8f2dcc55ad439999f1d9394b2628ea5caf4ce0f2b))
(br 81
(br 137 (br 165 (k 6 11 0x5bd7f1dd4f27ccf344a68d1a193b124a12acd433ed6bfa7234477a19fc59a868d1895c67ac293345efa4a555aea8a4ce6b27) (k 7 15 0x8cccd571a2c727a9ac9cbeaae4f4a6d5ef6c9b4a2877b2fab5cd6ba0f42b1cd199996b1fc8d2d651f7719b784e97aaea8a9917ab51f64e4cc99b4aaf2f76f1af27cd9ec4d6d60fa7b4ce3209f31e8ea9a6b6b93e2c1566a2667b4e6324696c1e89e5ec3d15e4f5b8a3d1559296322c5351a36b93827cd42c68ea9a529ac9f168b1399a8fe468bd1b5454f6322dc9ec66ae4d49aad339466673b)) (br 145 (br 165 (k 5 8 0x13153c5fa86599af3517f4bdae4f69e2ce87270776b97e7f057a2c955f9a2a19668d) (br 69 (k 5 8 0x3fc46a443e91a8c96eaf1fe98ce4474913fd7e59c9ca5) (br 157 (br 158 (k 4 5 0x18d57dbd5d1aebfa8727) (k 6 15 0x18d8caf6a8a876f2c4488ca2746a2752a3ecd417eafb794d2f67fa517aa191a5aa5c9ace446551a6d9453e6aa8a875d49c5ba862ff6150d3793a6b1d)) (k 6 9 0x97b1ab2d72668bc9c99c744ca6aa6bfc8eac6465fea786b50c234d6b323e4e24eff2e4a51d94d2f51733c976b11d4c4d73fcf65b)))) (k 5 12 0x11906b11cd74dd5e4f91e50e5e35d7f2747c24f3b29916ff)))
(br 89 (br 137 (br 99 (k 3 3 0x8b52c8ca4f2b) (k 7 15 0xbf23e4f4bf465573d87bc593561d199d8bf47e9657d874653d9586bafd6f2328f3fd1618a9aa864f632732d85f27cbf47ccf3320e4f66a3889350d3546846cacbf3458a2f48d27a5ece48569632af16b4d4b54cc5fc5cf627aa3a6694a6a8b9ed5e47cbf97e68abe964d4af23c4eafd16154bd5665727)) (br 149 (k 7 15 0x516bb052f53d13d57cbd17b0517b2144322cc5a38d73b93a9a91abc27485695395758e12f454e5319f8ae92f4d2bf254e666276a3a7e7d2344eebb45159516bb0524a3e93b41571a2a749296ebd93bfc4f5325aa522eaa1c9cc52deba64d5d15f3e9374fdff27b586bd5f578fa545377fc9e671d11d23f3355c6cd2d2e31411a35195795f2bb3b3fc236bb051a2b598b1d28e9dcf64eb9) (br 157 (k 7 13 0x359e57db796f25d392d935b1abd4b4fc26eaf23cbf2febdd0e7ab2a6b270713148d579fe8b25e5b88ccd42f9aeb795e5fa5f271af57ad6cf97e9fc8c5be9a92a6a2be73aea4e4bbfee626a9ec8d2fb39615ccb919cd749e3f33) (br 161 (k 5 9 0x4cc4f55e47e674b31c0978ed2d3131e466b96c4c4aea972731e468ba3e7b) (br 165 (k 5 9 0x4742f65e9bb7eafc9d0747c4d63a5ca4e49daf23) (k 7 15 0x4747fccc464bf99c9d1f0bf4de4e7f8ff4c60e15f27132a6bfe468b0af55e469fa3e4ce4e1feaba5f275bd3924e25dff2345d8c8e893938a77f9275c95f13e5789697a6e8fc9c29c9d3998e45bfc4595e9bacf1d15eb9999332e4af31cb608b9bc9c15e5f1bd2f4dcbf93863dcdfeb39278fa0f3335dac08b4d60e8fccdfe6b97353)))))) (k 7 15 0x11a62afc2fc9f62a9c5f8e23e9ae53821c993e89a369e4b5465a20e6429e5192352a4fabc539ae5b95e338fe15ec51fd3511a3fd2d164ac1915e338ff4b4f8b727f6e4d53d9cccc5ad1634a9cb147146656695b362447cd543a5b1c5765252d2b33efa1a2a7dcc5535ccf4a67a22e461ee6b27))))))))
  · exact (br 78
(br 99
(br 97 (k 4 5 0x8f9ff2b1428cbec95a32b3) (k 7 15 0xc6cb2568fc2ca334c658b1b2cbf2ce16133592d5638f9197d92b3ee9e1329296acb1324196665cad0b0a35bbee4eb90990b445ac8b334c516568fc2c94becbd93a44ab9421dca90eec55c92b42d0f1d09ca4b3349d1f54ca37d8fb659a632cd359a3224a97a72b310c9ccce56ff16a4598a8e9fe5f9720ee358e2cb36c6597f0b49946a5))
(br 105 (br 92 (k 6 12 0x7b4eccb2ec67d338f856399079c877a5976db14e61aa41746f5a91f3fcbb4c9b65c56eb30ba438f61742d1244d2a4594a5260ee455b9714a4ea95) (k 7 15 0x4f91ecb25423cb759a44aa96162907599971d13f13fb0a9e53e4b4b58e4e26a4994f4b32cbba195f53e7628c9ad0cb728acb5d4a9d34ac959a9c963e10e49d2d632ed43838932c6a7e549cd6494a76a5a725da451d2c34523e92c9e16d727e07759c954f14d92c7e766d91f254c5a58b323c59c7d4f99bfca5a869d91f144752a54ec3)) (br 107 (k 7 14 0x14b2ec5852547d4f1c64e3f98a13f274bd17a1b2c27d46418ab94236c9d17619665dceca19768fa7e9da6e1fcc57f8a1a8cbb8bb6c12b5752d46232a39f9194fd2e22c418e69f28697a4a58a545baf64e314b75dbeca792624cb3a588b29c9ac5cfb1bcbf5d82ce4a7dd857347c49d3e4f0b) (br 109 (br 97 (k 4 6 0x25ca3197332567f946b92ecb3) (k 7 15 0x65549511fd35ac98a1175920b2a2a535a2a3a2cc971fca32a8bf32d0eff30a628c52cdfe9122e8588397f1711a3198a7fa7725216995d892afcb71973352cfe03b0b13ba19fcb74d546b91965fa9e99a4a0e73325ca37d916a5)) (br 72 (k 0 0 0x0) (k 8 15 0x52972fb2e24996eb30a2994ba514b52592614e9f2f48b464991f6a2aa4d688b264aaaa471be96b27528a51363a04324c63229f6174bb4ca7c4cacc7d94aa95c84ae4e5dd8c5d8fe93d4c14b4b459525da4cb314f9daa64b53549e96a37fb2c519452e52a369424ccfb12f275991625c7f28c3f9128b232839164f164939168b98c3f946839166d26645867939feb3127c2907aaaa596c31f6565664748ea4ea50fb4945da653e59952b93fd96c5))))))
(br 94
(br 99
(k 4 7 0x9c8c33fe326b1fc7fa628e91952b2c8c93295)
(br 85
(br 80 (k 2 3 0xa532cc3) (br 83 (k 3 4 0x474a512ed1266cb) (k 7 15 0x2d44792e51b0d1d186518b569bfca5035bfcc3348828e899bfc1742534b0caf65441cd36d116579862d107b69f63eeaa26c75124756a3ec1c43d1ed1215cd236a3c831ad1948825cd2d90db1952b44224cb93a3a19669a25fe116896190a589b2b3)))
(br 127
(k 7 15 0x15f3330c61bec2c2bfc7d0720f2fa581ff26b4ced3193969684a54c54b5d8a3263272edf628e98a72a5c9ca5aee56cb13328cbb599a265b6c3ed76519b6d913b2dd769f8b77d8619fc71a5b5c6585dace769fa9e32e3e8382a596891fc6b4792a12e5dced074fdae09f448ff3b689b62d6a796acb254d1a5a66d3)
(br 148
(k 7 15 0x5b458596599775909f2c4a7349424c86da64aa2092a34cb32ed3736cfb41eb2d70a1c2cbb36cfb6b85d9f6d79da447d8fb41cb342dae678fb6dabcb69394dd334ad1f41cd3ac9b64cd079ab0c99a765b9374cd3b2dcdb7da5e95a0e36e171d)
(br 155
(k 7 14 0x4ed27474a51169da562bca52ddf6d12845da56cf143618b77db5c509a26bb6c678db3edae689522d1465d9666d9ae344d7bb99e35e62838ec6c9a2508db6b9245399e509ae285463656628db68f1a25090e16efb6b9b665)
(br 169
(br 50 (k 4 7 0x364bb36d3f143274c47d9766d94ad7) (br 43 (k 5 10 0x17698a9434e3e7da0ec30208ee5da95964a8c359943272b29aa8e6d8d329d1ed7) (br 36 (k 5 9 0x68942690e76d0b361d646592a68d3caca6a6dcec50a444f97645d2f59962d7) (br 29 (k 5 8 0x11f45d072ef2715961cec939b669cc4135964a97653942a524e69976d7) (k 8 15 0x9ce549ca6b595b4509935a597272c34f06f5658649e6a6dcec2facb36cd36187341f333108f1c425134bb6594e4a942a50cf225a250a44a58fe8ba4e699434bd170914c68e9ac2cfb36ce6d70aa98891294c38c85235ca56c952110551b4891a531618b3488a349d4a49cd36b8cb2ec3eeda34ab267ad2c31a693cc468942912fa7da169a8d3a39b6d70cb688e25392a50a94e61f0cb3664e28cb161839a84952c5ae464d9529522d)))))
(br 190 (k 5 8 0x1aed4a2493c64d141c979a69594b8592b3ecb35a57793a0f61) (br 197 (k 5 10 0xa918699a24531946c9a934af24cab2b4b4519187070a334d27c98a334d27bb8b330e0e296d361) (br 204 (k 5 9 0x59996d4a24aaad2acb4461c1d1913b4bd4b4d6da5dd1f41eb22548552a3b61) (k 7 15 0xd92c4a14e4a92442949f28d25689ae598a54c5964a8b430da26b9b6599964914e6790e6b9b635d96651a61354394b271f6c322ed7117acc772649c58acc59beca735eee31e6da8e694e5196e4b1b48c383d84979075a6969a9432cccb30cfb47d174bd271b733b7ed45999642e666194393957495437d9438fa5e30e0e1599da5696a729ae4c959a693ddc96a7297da495c1ec3a7))))))))))
(br 70
(br 101
(br 127
(k 6 12 0x186670849f08b9d9f630c8b27ca9a5a8c51a0f57039916b39daa647d31a5a5615c52d31b6a658b3173a8ec9c4ed5352d3222cb3b5859cee4a4bdf6bb0bb1fc5cb153153e76535258fa0ed3)
(br 97
(br 147 (k 5 8 0xa52a517126b319e3fa2c22c7f2a4d18f99f9d2531d) (k 6 15 0x24d6d47c7b4ad5733c52cd18f8d647d17a9b16b79561dd2b478ce94ccc8f9fc8b9b654a8c67a528b))
(br 82 (k 5 9 0xd12a4db1269f0e655893315728eccc54a8c344792a6db271173ed523693ebb232548f28b) (br 142 (k 5 8 0x4a459a764bd2b45e665d87f214494eca1938a9125a6b9) (br 92 (br 147 (k 5 8 0x2fcb0aae5867650974929429319f3509fac925124a1498d12d66b6d) (br 105 (k 4 7 0x7f23d564cb4447acc49976a9) (br 93 (k 3 5 0x8727643a7c9daa477) (k 6 15 0x5324c49aa47727c95acc4c895a5d662296f6d8ee24d3e54893158b327c6e11e5f93f6f664862a49f1acb627ca133ccc6893e3b8d12a49f1de667f)))) (k 4 5 0x2c2a2d644a6db352b2cead65d))))))
(br 105
(br 89 (k 6 10 0x14305f2790749cde41d1e3452541c4d2d63eb90b9515299f91e4fc742fa3e4fa442ee764ed1d9389db448b2d451d313c857258fa0e2ed895ad074e666ff) (br 98 (k 5 9 0x23e58bfc910994a92e47d5623eab1ac8323c9124db6b9) (k 7 15 0x8f4751f1465488f55b0c276999525bd35258f8b52de0eff1075593241849e3e83aac831568f24eb711e930b74ee3e95a0e97689173187b1769902a9ff254eeba8e90eb54a81ce3eab20c912ecb724db60d3315543399b4ce86c9afe6e4cfa69071f14f224de68a3d52b9)))
(br 103 (k 6 12 0x972bc4194a4395ea58e68b15e9317ea310637a5645aec2a4a36884a952bb25d72c30972ed4a8e8971524faed722ed865ac7329427d729330d5efb) (br 88 (k 0 0 0x0) (br 109 (br 87 (k 7 13 0x1cc99a4c3685f3a82f17cfea11c4559725492e89137398732a5123f8ea45d2b3fc39bec995ca3c1ec5315f7dcad7f50d729b87b5fca37f82324d1e3fcfb2b8ff23c7338acc10a54bfd375be66a7893153337d8fb95a16bf) (k 7 15 0x4dd4512247c744fc5341c8923d562ae55ccc8b509764e499272a12a465d1f99a56a9ac649aed7e0f62dad69c91f3325d662cc8f51bfc26e7f9e519628e24184bb451e3ed3946469509192a4bb5fa9428d4241892a8c992dca147966c30ab39aa6418a6a19262653e5b87fce4a913955df68ba3e73999171bc9930c8b93261a848f98699a567fcec5754dac9869d8b37fc9576b9)) (br 104 (k 7 14 0x55c9c7b55c4b8c3459461cca94752725cae9524ba4ec355ccc8f93747d17619fe83d2c8cace26651a4f1f45d873b12e529521fe8fccc8b24b27558ff4f861ccd575b97e23a4bccd4b16db094724e4b2727ea5a4e8b59cac499162c28fc9c39a8693a5f33559334b93e12641c9c8b5b84bc9c348e68b598a5519572baaba865865f2728d86fb2c2ab8912a63a464a95285597e7f23aabc9d730b) (k 7 15 0x14a438ff5fa7c2fd07578bf2bd0b2f8d243a3a2ad4a3b9068b1465d8aa4394a9515e2d5fe1454a42e3ac5049d2a31abd263d96e1f6af1f69f1f63ed3ea14ec49d3b4ac5c6f5d8b55585d96f332d4eeb9093ad499a4e57976a14a916c3)))))))
(br 142
(br 90
(br 98 (k 5 9 0x4cd3b2525c93263bec50e525c98f0b25223cb35c98e7fb4c22c8f3c8e24caac22d074c532cb) (br 74 (k 5 7 0xc3172d309394ad219e395c974b286d3cad22c3592c9446998e99) (k 7 15 0x177584c7161546fa42ecaa2d2c3891214489168dba515e9f98e6993c3d21699dbca1a5e2e489b0c9c488e244a5cac8d132d56566c2143434cd3b4fe520ea448f252b447720e85a7d724cdfe545314fd2f5858f6d286b09326c91242cd35c96131e521e4a12148916f342eeb4d864e83a164ad31698b32b296a8ad127e860ab458aa5998e1d0f40a41ccca62b7d0c5be87614eedb9d)))
(br 82
(br 180 (k 0 0 0x0) (br 76 (k 6 14 0x18d1b6b2baaabb91a4c692d15527217136115968a4e639977d5145842e935a22fc5d638c56590b990a330d8e6b90b2dda24aae45db64a9) (k 7 15 0x13e639b269142791b627c7749cd23cae4a90c51e8aa38a8a0e8ba49cda5450b49cd24dc8f31c72514691b5b2127859a4955c8d4e84717246962552d1049c72509d4851e7721d4951e6e26a52734b9220f556c9551453a90ab91e732c49b955553b1)))
(br 98 (k 7 13 0x2e4a91ae43a54910b74c952551c4264d9598995c94e558b9549d45d9442bd266793e5085087a751e5725589135c664eab94c9342e46b93532265520f2455085496e6ba64a12a8a22e45ca644ca84ea2dc990b9266ba969d4510a2554a874509224b455344ea284d9288b4438964a94212b1a3fcaa1b6ff1435d0d97fe340d0f4e64a4ff6b9592b24cd740f55d4c942548f38d13254895725d) (br 58 (k 7 12 0x1615c49916153d8e6b99e4cd3f3fd0722db76d11659845db5b63518e6b99e6d934679b245d073fdb7551275cb125353268aa2b4863aa4ff0d326ae483ac36910bb09f683ca6ba42cc734c85b3e5a664d483b716e43ec3ef274bcca642d171d4932a91a263ca68a42cd333c54b44da95) (br 54 (k 5 7 0x1c4a91fe94db4349321d132350724c93468853b44a228729d890b276859fed734d3295) (br 46 (k 7 11 0x13f35cff33c3fd966c99e284b3639af6d0b9244d793aa22e4d7858fe4d0d77da866d8cb3fcc799d542cca95c9fe1f7294dc5da76859f6b93fdae1cc4fae59e41d2b3ec575464f952b926695cdcff68869cac3f99efb2cd8e95) (br 74 (k 6 13 0x152c321c9f24cc7256a3b3c7da76d718e67c2cbb14ed32ba29cb327cf203a1eca492c4ad22bb592c9441e89a4ec93c2dae134b969885a4d8e99) (k 7 15 0x10e679570b50cb0c9cb715d458453fe660a9388b25c9a5297d94f6d152639b2991425108ab0b2a2a4b329eda2a4c736532288f4539425b9320fb59a4c9133cb71b244a7c28a845a1447a350d71e6b26c8db5c8b9949291e4d928842284cf1c8d94c934a18c77d8d999907145b64cd4336c9b55))))))))
(br 150
(br 98 (k 7 13 0x2a4b1264d70b216472d0ae21d4a20f4f2b48ff548b0bfcd74ca9436dae9d9fe4a46d3c8b23fd896e463a9532912d22948b29caf5484d5e533310ea329ae16a2487a549d465168549d465244722d6525944a922988652687f98ebaade99a623d3aee41e8cad8ca532b9) (br 90 (k 7 13 0x1fed31294d5733f1a3331432ddf6838d7858af31c322bcc715dbc528cb254b342d325142d295b22db896a4914483a9124adc4b6a1698a6572516534b0891689948971265735d1a25599e6b996850c332cb3a1aa231a6a41c898596e97) (br 82 (br 84 (k 5 8 0xca4cafc831328f25434ae2b92da4c8fe9da8ad1) (k 6 15 0xb4ae545364d71a33b09a2548f29db227c5f6f25d10b1cb4bb909a995c5720d1494d2b8ae6d23c87fb65451e4993681cae45a7f1615c573350e64292e5dadc2690a0b49529c6d3cb1271)) (br 58 (k 5 10 0x1292a435d45b8ba23ee5234d914cae494972912166399f311b62cca95c94e6b99e85) (k 7 15 0x5c99e6b8b9688b32a4ab0ea4a692544c5454aac46b8c72a4b75c831d33310b2b94a8f47f95e6b8914a914989225c898abcd73fca19294ee16b94293453d314ed72224a77f8bb25dae166b935cff26863a64a94a43ecff948b2910fb94ba207ad32dd79073294cae44ccc52a5d0db31ca95c8cb7fa622e5ae0d9a2b5c872bc3ca444f932b8ae52a6519e7f9ae98868d14994c52a6d)))))
(br 166
(br 54
(k 7 15 0x548ca5b46516bfc7f9a5452446d9ae67abd310d99da624cca32bd1e0a9689b265cecc34c55615e51c64714d4a97f8baafb192a5390d1286336da2a9435cb6d167e2a4853fd45578ff4c4c336666519d4d32a6344a934dfea2a5435ea69895e2bd315581e54359295191764a9a6d92a5fec5)
(br 30 (k 6 10 0x214b1144690a95d92e4598e262ff16e2ed3254ae442d7248b1d2a5d087152852e9626509a17258935314a9d44192a539ae2154b2a5a24ad3b1af0b545431549aa5) (br 22 (k 6 15 0x15e5c92b5902421194176790a4d942944392c4690b3345fe285726b8d12ba68d6421624514a974312589350a750390876207210963192e49a172852a5a292a94464b94e4bbba959154255d4bac5) (br 98 (k 7 14 0x244997f9ae52a62264210e4a55ce345787f2be96166b94b8e69c9542647346539328921fc911d4795cdd4265fe6b95908439265735d1fe6387fa945535c6852a508ca4e532264a51e6b2b9172559ff31c6898e344a265592de5dbfd3135eea0a1266b24af42b935eba5d0a17f95e0ea9900d256b257532264212aaea5d5c8135337f9ae5ca64ba84ad14954a2e47f976621d) (br 74 (k 7 14 0x143544679864bd8f19232a31aebb2cc639b2689256bc2c98b4c244d7a28fb3443ed866ba9e4668ba17444652bae88a68d6468a32995c89935cd12ccd37f84fd654f1f745244959f669bfc7da958e5d065224852ed32288ea5894a1a6ff1ff4535c1c895d7445346b22ed32b91522aa8aa54c4ba1d) (br 58 (k 5 10 0x35ca73446c8d25c8554c9a24d494b6932dcb12288d74c6aa0d18cb729cd1561232b926a14d3) (br 50 (k 6 11 0x7fa64cf0975c90e489ae98974b12723449909ab7977194e68a548134b9264e64b952d12325d953b1ba9192e539264aaa5) (br 46 (k 7 15 0x16d1665d9966d92b99bfd4f172b6d146c9173b2442cd724d0cb7fa9e45d55311764bb5c5c89a2c8b9418e222cbb16e5da65422654e22dae0a134932c4a32208e36d2323f8e24d557621cc252154b2a5a2a5) (k 6 13 0xaa590c722cd185aa2a19a4344c734a8a516329c9c4289621735794b196a445e3285ce46b966d90a8bed6b346336da28af3fec21dcd113b6d98e3b966990ab85a32455ca14d3)))))))))
(br 190
(k 6 12 0x35cd324e8b2ae83a7cd11b208ecb4594b2edb6515a234552a52ae65a0eb08da4ad0750d61e6a4a24499564958d783ad624eb9245452bf592b38926686b09752b5d)
(br 54
(br 198 (k 6 11 0x99a4451686b592292a54c50cb7f9456b8af48a6223cab3fd451b3350e67fa8a551c4388caa95287914ad92a58b6d) (br 214 (k 6 14 0x3fc9131494d14b5068ed42d664bde2d4a14b533289da6a98a95562629acbd0714b2534dfe0cb3450b994668a36ccf948a1164a52a4d9628a99567fb6529264a55156b6d) (br 182 (br 98 (k 4 6 0x1e43fd4a50b644894258ca4a9) (k 7 15 0x5082d1a5966c9a2ff132859b667abc6da446d91e7fa8ad70896bcc493a76988459b668964d9142692658b478db3455654471465357f8d0a65a94668a23c71312d119552a526aac8d7294c3a98af559274d468b4dfe28469a65a9a28d121652b5)) (k 6 11 0x5141a2e0d664a6919e68a44b485d266b2949554659150d7f5ad07a2a541145a4a539a2ad45092919522c5))))
(br 98 (k 6 12 0x133957f9545a943591594a8ea50b5c3c9524a957508b336cb72aca72a4652847220e951665098e79ac8db23f3b20f650a649cfe3a9346da8532b9) (br 90 (k 6 10 0x344a125453bfc9130c94a6e29dfed71395864e264956980eadb590e499a185393e4b90a48e84954a66ab9) (br 58 (k 5 10 0x1fe992a5a9464514a491166b5a0e9483946532b90c75c8997f9ae2e49a49cff35eaa85) (br 74 (k 6 15 0xd712795863adc9333df68394e41dae7fd5c9ba3295a0f895fc7f94e83dac48929465355c8caa6535a2d84ac8d7a28ca2335920f3509a67a6a392657343) (k 5 8 0xb32843ed8e6d99eb91b69da446594eff1764ba4ed7)))))))))))))
  · exact (br 156
(br 150 (br 130 (k 5 11 0x1074ac605bd654b929ec79a8c36d97d58657132764fe8683a57251af0b) (br 98 (k 5 9 0x11a4c96288a6e2bb4f346531326a54ae489962d7) (br 146 (k 3 6 0xad36dfe619aebd) (k 7 15 0xae9f49953d3b4c442a6ad70913a932b322661b445e96218f130911f6268ca0f4f4eca78db44ebaff2e66a11347d866917a3fe6a889f565152b93a8ff2e50aad02e58eab9d66a42a225886b9a57a9d02f7122c9721ccd53b898398f91fb293244cd729d6222658a44c31a2b9948b331c9f2573534622b5)))) (br 106 (k 6 12 0x2de2863e4fc4c13e5f1fc50a3e262276f57e2e8709f89a3f3b22e44d3ea708d4f8d22fa3eb322624a9190e88a0a8926a5359bfc6da562baa691ab39a8535671f1fe2eb9) (br 130 (k 6 10 0xaba8e2b487478fe29cb314e59a1c43a3ede314ad29e9f130de2569ac4d0747898ac7174eebe36cc7a7ae48387e378fe44d25b7a2eaf94ec31b66398565d0744d662273554d5aff) (br 158 (k 3 6 0x1af174652349511) (k 8 15 0xb11ae68ca4129626275d2c4afc456a117445232c56a7dbe839224b908f439ae48972c5468b90a35c9d444c44b111a88b153b352b2589526b9a21a295c4c236268f9634f29e58cecd79ad342449f8982e51a4993e618c357cff88cd56aad0c7b78be2d4874788f344ada7a3e23cfa46489a2e9186ddbe3ea123ed1619134655f53d1f54c8f6b859b6cb1142599a256c4c344ad2ce2707296aaca423d4b89c2caca3f237faf41fea336d7a15aff17ad7588bdca9072b26d962ff29658946d70d2b99a8d729e5cb1e7fc1e5325)))))
(br 159
(br 150 (br 127 (k 6 15 0x24abd2a492b6d5a13292b6c772a58b071466d9112d52558d23b3a0a12a4b95a5bc2cb10b585a8d0536d63838b7d75252d48ea0eb0cce86b32228ca46d710b48d622d5462230748e96cb) (br 107 (k 4 8 0x2870528f4b297074cd3716251a228ec8d3b) (k 7 15 0x11f5245694e658a315a5992968b6cadc1464a92b7d2e0e998db4154b9596353ca5a0a4b2966da0a5f1a46d9cccb253078fa471d4ec5994e65919494829b6a5c746da4b3124b4f8389da3a88c2e5632a99ac3050a1b6d6752e52a9a9a56e6b4f083d3e0a51a9763083e3cdb4d6e236d4794ad25bc75318f91d4ee46b9))) (br 127 (k 7 14 0x5aca32ec5ee4aa4c44414db554bed78ab3bc742b63a5196e3bcdc0b98296f254a56155d660db92a22b32dd578ed6c1b658a0b254a56626ead2e6771524bb463b4353c2b35b22cbb28e3ad7147345114d64a3072594a1707) (k 8 15 0xd52ac9d0db2f8ee53d0cb58a355af65d9b7370c79eae651b2c21e6ea7c2c354c7ab96e65cac6a92a658972a53b519b71f29e5dd4f9b9ab230952f60a6aabaaaa4a4dccb0db348d53c9328cc7d2b26ea7c2c6ac8e3a9da44a7a76519b61467741ccb31c5e2576729d4f32c2ed3b59a56549b71f23ea799653c8ca8a77171668b952b1a9f07378b329d3727acb2862ecc725d2a166159bdb636ec0c14d55b9971f222a69972b12a415528bc1c36d76357030b2f84ac7d0b48c25d2a368ef2b45c2f90ec72ecdb3fae4b386558891a75298e91f465374951d4a57a47c659856f2156ad7)))
(br 162
(br 153
(br 90
(k 7 11 0x47c9f2a69ad7d4f1a2a9bfcb0ad683a4b9f2167fb1c44d0e9892231c95345175c9176b9fe2cc9f13f2b13f171115ca52d122e689fc5c9fec7eda14839a28fa9e3793e7f89497335172c745c5cb450b6f29eb0a0e7f94f27cff15f9e5ad6141f3e5a5793252928683a4a8e9ff8f1ae8b15d0b5d)
(br 106
(k 6 13 0x21429e8589a1d3b4c45094e9114259bfcafa9eb922653d0734a6241d227f9736f18e4f9fe0fb134ed31107948d24ca44b93fd0b5d12b45e3a4f90e41dfe45d2b53d729729e4f9febb)
(br 130
(br 127 (k 5 9 0x4d50711e89894c466a63ab55309f468da2155a2b48d548ad8888d576525c63ad1) (br 97 (k 5 6 0x1754f0c78f8dea912a6894e97083ab4a78fabebb) (br 92 (br 167 (k 4 7 0x12b4c51d31f4329b7542d07) (k 6 15 0x42c639b7132ea8394d50eba3028d2551d2b49d29d5218f8bb78254c7c597d6744e9659d769dc7c8994d8fa175f222a68a9239968f)) (k 5 10 0x4294f4384391685b7887ae88d21d2e54c4d3b15ba1a9b1d))))
(br 98
(br 93 (k 4 7 0x4463ea7ae447db695a2f1d152d720eff) (br 84 (k 5 7 0x11114f23d0f1320e2c4fa68932ff162d723a888eab9) (br 75 (k 5 8 0x53494a92255728d1ae8e88bca69a751a22ca92992262e91941cd1439b711122439aeb1) (br 174 (k 5 11 0x53d1f3fc7fb1c838286268fa2f4d50c2c5fe439732541f1e35d1685) (br 183 (k 5 8 0x47c9f3fc27c959a8b323c8b6d9312e62e68a144a9592e66a68a9219) (br 66 (k 7 15 0x44c53e268711e9112b310b29aaea4aae4d70994a5b6a9a6aff34e47996b5a4a838b10cf35254d1ba8db4acd1d48d14d6b6344e223f4d5ad6732d2514292dd471e78953440e45cdb344fe3fd314755b1c58fdb) (k 4 7 0x9f53c19db6ff0db8fa9e4f9fe1f1fec7)))))))
(br 146 (k 5 9 0x61c7db668c742b5b619294ab6ba34553b7976ff41d2b) (br 142 (br 74 (k 4 7 0xc30eab9244ad8c9a6aeab5ac22a4ea9d) (k 7 15 0x1174ad352b64d6c2ce935586ea889713469a9726a5862f6f18e4456150d354e9610eb4d4452f5d1261053d36d3a36c2a45d2b12a6a5351136c61972ad22aa423e59ab5b69aaec54a32aca569e9134f62e6da6a24c9f3255a8512b5c5355655a5c9ae689354ad7756e86585964d73a36ca90c96da56ad3469a2ecffb58d14d6228d)) (k 5 8 0x1132e4ff2267f9729714989a2283a3f4b1726183924dfea9222bb)))))))
(k 8 15 0x29f495c52b36c6bb0cd1256193352a4fa3fd3b4c4a7c4c91458912e54e0a754c4cb0af254c7d074ac8fa234b23e889febb6188d4751168ab4888ff64c94a49494c86da96a1c7c4cc4d07a791325683dad4e26b134a50713319bc846933134ac89c7da2535114acd192b141726bc7d0744e9e23eb923ea954c8f9fec711d5cad32b35d862e4052a95ccad5353894af2952a53208d5c9226bc7cb8c753b0fec794e52d1fb8a6b130955cad248a268ecada30526aa49134754f49656235a24ad5319294cd461a3b493470214f948b264cd55323a85d248fa92d1b79795acd149696b5))
(br 165
(br 150
(br 146 (k 3 7 0x9dc1531545115e4c9) (br 143 (br 131 (k 4 6 0x474d71b6b92baa796a99a92ff) (br 161 (k 5 7 0xc72baa8b447f9a22b4d161a9edb252afd2461ac72b) (k 7 15 0x48a674d1a295a92a992bdf87fd36ce2ce95d3553ceeec59523a7a662e4c94a69ba70ca56aca54d4d8296aa322660d49ae965a7965bc889b4494952519935d5e69b931618e9635e561b29791b74d82aaa2666bd84a753d8b890d15e69b7f0a9d7652bc8152ad61afec715a5ea0aa329cd15e58d2f333a6a93750d79194d54d497f92b3468e35d92cb))) (br 133 (k 6 13 0x10f375b56156c48cc5a4862afe67c1e6a27c7f68c4c89a0f6313534626b9292a9a23314ec4ccb5569724ccb5314b983bfc5d46521553595353457a62929828b341d6ad7) (k 8 15 0x13518aa4a6a186db1ad733735ccb11d63ad618e2b8bd3fd756f7f992474afbfe920b5be975a264cbbb9aa79294dd4f68d0c604b9569a34d9ac4c0ad8298a5ab444a5a33589c445c98e63e6ea78afc44c9abac32b05a95a4ea6f492e66a649357f89a97254a935d2badb53c41572a4b463a344db4c4ff88c1c23d77c7afe2e59eb7935a79fe0bd95a6aa4d3ca7b3c584b9abdfcc5ddd6f26aff51e3a23a9d1cc914c4d72e45957a21d792f66aff839133451d30e2323))))
(br 168
(k 6 10 0x9bb5ca190792a574f0b9586261aecb8bd7c88abe29ac75858b8e8c754e0a6ac7c2faee4388ec7d235dd8630d8950e9f8f0db8e9079a91d47d314460aff)
(br 180
(k 7 13 0x2cf5750e263fe230555447cbd42e0aaecc4af957a789bbfd7342c88c7cb36d86b8df6f155584cba6c7d5f8b95f32d1753d1f95c754922e4750748ede226b930f1ea7cf4137aca9a9dabf5d1af5359e3e35e1683a5725)
(br 186
(br 127 (k 5 10 0x9d44d0b4a42f5556893747db650d119ac744a66aa9ad4c523a98a528fa2283c1483972d5) (br 143 (k 5 11 0x91b0d1335e9ab09ab1d1871152457ebab3aa725) (k 7 15 0x2cf131355553d899ae98c1c415554f6268e9af1748c32c8f89a6248d863f1ae619bc2f44a97a8f2529eac25f8995930cd78bd7c6cebe1558ba6aa492eb3922314ad474d36f898b7c5d236ba7c256c2a7a8f26aa4ace47abec2b427f1599aa7a8e92254a7e264761691e3c36eba9ab1e85a0a83935585554f54989a574f)))
(br 198
(br 192 (k 7 14 0x20ea6c4d2b48c4fc5c619fe4ad4f9aa6244d0b94c145355748e6b5516b227434466a98aaab52265ca568892b98a92c5083cd6268ba468fa0a88b54c2ae6b0a6a415356891763d1f95c7489a46a493ec7a9f3d2626ba5295a3b25) (br 127 (k 3 5 0x105355a915a6aa2d3b) (k 6 15 0x4751335d5b216a4aaa98a7a82a5689a4aa1a0f4f14f89a468be3c4a6265651d8bd7c92aaa98a931f)))
(br 204
(k 7 14 0x29ebecd5855e4b7b1ea79ff4958448e6ab0db53123a98d5442d7998a5244e6aaac149193ec7a9f3d25725123123134ed3135d3e6256d42d134ac92d854341e9e5dd31af94341d114c5498f835eaeb5a871d444d5415ff5d)
(br 216
(k 7 15 0x29abc993351931d20b2949489a2e3263a92d54a9a573112b8ea4b61105357125ccf4142bd2b4c59aa7b491858ea0a928aba86a69aa5cc753d447129883ccd6f24953535492d54899fe92b0b05948ad3fcd564a935d)
(br 222
(br 174 (k 6 13 0x11348c48e3a9d848e3c97899ae9f41c85a0a89a56b0a8683d3c117592e4c98ea6a415355365291a0e88bfc29b593263a8894d98c7d49) (br 143 (k 3 5 0x64b0b1d49549) (k 7 15 0x2cf1348c4d6268ea2292a4626b13445254c4d78393741cd78b8b3b44b331cdb45d49178a4c4d25474c31f8d730cdf6f276525674d49125c5f89917495ae9f14352626b0a4a83a4695d3c44d11475299a9b6a9a92ff)))
(br 228 (k 7 15 0x494952f294c14c51fe8eb544fa9e7f9291ff3554cdb526de414d533aec62aa42b4c563e6a9892982aaa929354ae3a35e7a8511d7f9ae414a1488489fe94c14c5354da3d17a629aa354ff5d8c5549114d5254f50a552daaaac282a4a88a5298a922e54927d8f53e7ab504de2691e3cd74fa0e31255c2d2b44d6150d07a7913af9435350541c89a3b114c5498f9292aeb5a86a6c751125305355ff5d) (br 192 (br 158 (k 4 6 0x10744cc49929f63d4f31ea7957c29ab49) (br 164 (k 4 11 0x44d533fcd583a5295a2f354c55d) (br 146 (k 4 6 0x8e9af0b179aeacf1f41d2b) (br 142 (k 6 12 0x1612aa5aa2c56a56a15f48ba569a924aea2e95a6482a6a6a9e482b6a9aac2aaaa4585554ef0a9a9aac910554a62b0993a92c219785a6a8729) (k 6 15 0x2bf4d53cc7aeea68af431fea7c1e269595f27e2e91cd45ae268ba530547c9aadaac8619ff05a6c445360aaeaab31))))) (br 189 (k 6 13 0x53d3b44cd73fcaf9fe3d0ae57cff1e802192d683aec47ad665a0e6126e839074ae9e8babe26eff4f91d4463ea499cafa3ea48d730cff5d9fcb3abea791149507cfa5ca79fec7) (k 8 15 0x26b1348c356264762f5f1bc2b313c7a7c89ac2a1a0f4f0a1d65618ea62919059490535622ff0aadc56d8ea622e57935e4b1f52441e4a889794a5595ae6a2e6c4aeeb6afb59585298e89aa7692afb596a52982a92912264dd678f8b5c4f1e50d0717d3b7f90763e9fdb12ba793e36dfe57e3e22683d3c6bbfd1f458ffc788f57c83a869bbfc98a9292c7f6e3fc54d057fa3e3fd1d72d7748f1e610c2c4cffc7a14ffcf16b8e95bb0af229b1d414d523b619491d888b5c75559888e9af0b47d2b41e4a9ea939f))))))))))))
(br 168
(br 153 (br 93 (k 6 12 0x36d17262828bb96edb4163a9d8a196e55c74bd415866bc7c36e3f4f0ab8ea7c5666aa9a92225574dd4f6da0aff) (br 84 (k 5 7 0x64a553513d6b996bd1865eab488913254998eb1444531474d17f98705) (br 174 (k 8 15 0xff18a6aae45eb0cd717a2f52a8298a29daa9116e8b0ca46a0a2e58a2e5aa5690c35cb96292a6a95a791726a95a5199c89882c7d4f57d862ac354c531cd22facc8e8d2a4b44c37f91d26ea1af4c56b9895f5715355918a692648b9b6d55c9848f9feaf91f53d5f27cff0d55ca9264ad44f9fe37cf91f30d5f53c9f17aff1ae5c986b53388ea7a9aae4ff6384ee471f21689a8683d3d5f29e91bfc7f9ae9f4b8ac57e2612a50db689a771f57c8fac2a1a0e6ad3d7218eb33145cb45fe12abd474c56ba141ab778facea3b1e5aebe12d5c98b4de266bc7cb0a0f4f22ea7d7c5ea6aa498a5c9a228c8f6dbff3e2574f57c5ca0b1f18aff338b09566a9734f45c5caa6829ab1f17a689b6ff57d2e3d) (br 66 (k 5 8 0x21ca9bfcd722621e3a56499344c97f959534ad27ad55c88baf4c5475af81) (k 8 15 0x15f13eafc7434959624899aaa668888a3aa9d64892fa92ff11f53d5f5694253b0c444bd208d298a3ad70c59aab26aae42e69e475fe2b63e27abd47525414c52b6ea1734f23aff15b1f0691d4f4d51aabd2b71a3fc82b0c8eb5cb94e8bd494ad315059688d0bac5286b0af4d52b42e4d78fabe225237f8f421dfe6191d6b9729d0c5899b69ea0b2ddb86ac7c91bfc5cd3c5e92a6297256cb456f548ea4a8298a56dd79297))))) (k 7 14 0xbd3248fcd5110d243a766898623288b06c32e55a8e8c317288d9d6aa30c99a9854d54f30c9ab457a054b0ca75ca9264cd55a264ff4d51162848cb7a49a31d3245ca9264cd5115ac4caa90a599a2344994458a928d15e88f98eb2b0a8891f9aa4ac32229156b6c9897288cf4a9a6254d3244d0720f1f4450b548db224d123e9dd4ed23446db2ab6a641a56d89a16a94c6f305))
(br 171
(br 150
(br 137 (k 7 12 0xdb4acd12bab594959e666188b265335987525685659a2bd091344a72e47d428b94aab42a5b65c9322e51a3449923652588a74ccd15554388b146d93d638b3ca4c768865d0ee231d6195c145c95d4ac94a46a7d24e634549b78aeb1cd14ad0ab5) (k 7 15 0x173194cd4f51c6dd0ccb0b3056b0cd153e3adb23a6b8be3f99f5ba1a4a49667074ec98a4b2b05696ac30fed7286a4bfd318389add4262a4d3d2b47a0e59b6e3b2326a2c635d9c5e96ab14f5056b8489729519683a6eb12ba5a9524ba8c9ba8edb7f89ba4695a6aa3dd445a5668a66db4163b0b))
(br 174
(br 127 (k 5 13 0x1666bc95494d411edb9bab6a795ba19af1d48c6bc449a90b2a547070d12d54f8ec4ca1a0f05) (br 79 (k 5 10 0x4398e56ccb31d37919aa8bc7427488a3e3a9e91136daa2152222248c74d31311d85a26d7) (br 175 (k 3 5 0x82a3a6ac4c89a8717) (br 167 (k 6 15 0xddb06db32d3b4794e6bc744f5af0b4ad0713d6dc4c4c4c395889a3db63f105c598a2aaa6c15494653d89a0e989725f) (k 5 9 0x27aa6a3a65c4d0b48c61a624f51d8991d8593b91a2e11ec8c4c7e45cc341d0b35cdf6f)))))
(br 186
(k 7 15 0x4752330ccf922989ae9f12595a2ea9a6b5f24695a274f26aa4aa6ff117af8d74f94d48e9e4d54954dfe0718644c914c4d74f92b45d534d6be48e9e4d54954dfe1923a9198644e9eaf9537f8f435d3eaf913a794954dfe970d14d52b45e3a628c33fe0a4767aa913536d537f8feafa2e474ff4faec3fd239a9054d5b64c5134f6cea4967a991d30e2f6f)
(br 198 (k 7 12 0x15f3fc82a9a9ea4a8e94948dbc8eacea9a2e95a14af8bea793e7faec4754d82aaa415559eaa49da3a619ae899371f8a4a7b132272b3230748d1e42d234ad13a788bb1e91c753b53c526dea79524752e48c4cd74f88bb071d5b505495554d6be36ca1cd54954dff81) (br 204 (k 6 8 0x415254f51d24aaa8d59ea3a972bea78be4f9febb15582a7aa90db4ae4a5666a30d133fe0a4ad358e889dbc9f53e7b81) (br 192 (br 90 (k 5 10 0x5553d4744f5726ba264d63a7f98445d13b78d71787e2fa9eaf9fe3d) (br 66 (k 5 9 0x9ec4c8ba569ac744eede898bea7abeb935c36d059aaa6ff) (br 54 (k 5 10 0x15f27cff1358e86bcd57a474b96a98a30cff829846b9721f8bea7abe7f9763d2aa8298aa9) (br 78 (k 7 15 0x1135e98a829ab9f20a6aee4899ff852471d186a787e379aeaf8d74f94954dfe61117cfb7245f0a8e98e41d1744c9f3fcc36f2264f868c1d134ae9e5855549535af882cd54954dfe3251722ec713e7f8ff63986de1922644e9e35d130fc89d3edeaf94954dfe3d13ebb23a628c33fe0aa9) (k 7 13 0xcec2a6f4f2ec6ba261f913a79776f26aa9a92ff04ac4c9fc792b4d69e49535af935525537f85ed3c7f57c6b95a9f26aa9a92ff0c8c54951d09f6a98a3557a30cff63986de44c6a98f4f292a9bfd5f18e53cc27fdbc7a4ad172ccdb27d763155255))))) (k 6 12 0x16729ab3b6ca6a3b1729b535246aa7a8e88edbc9f63d4f35cff428ff1aa8edbd3a972926dabe2fa9e4f9febb22e958ff82a7aa9)))))))
(br 174
(br 153
(br 127 (k 8 15 0x129444565752c5118fa1683c94254b3ba91fc2aaa35cac9b658946a6c7c51c1e4abd18e5e9a2b508fa0f5992a5258b142a489df57a36d134693aaa8ad35d9f969592c58a2262c8f4b15656b3526a51d756256b584add0d2a1ae675ad43c194f23d0e5ad112b743898ad2d5352e4d751856d0d312ccd1554a6ad6a1b1418a9e68af5b71d088a465324689a229aa250759888a9e89b6d72d51b6a9a6a54888c7c3bd0c6b688d14492d475255acadd0d2a23ea7b451e24ad18388f44cadd0d6b41d8a5558b56c2b71fa6a77732de4bd0c5dc1d6705) (br 107 (k 6 14 0x286d145c67c6f53d1f23f6f25c7f4e92541e521fc6f47cae48d1347af48f9464f91e23cb94280e338bd27c853f96f47c7ab508d9aa4a8e962c5) (br 97 (k 7 14 0x45c918deb0dd52b1d2be8f9238ecd44aa2e83e1468d553d15a5da5683c949292a47d4226a8ea7aa14791347d2368af431e3e83a2e45d1a14654956a998f1f41da25e88ba754f051722568f57c92c7d42b5) (br 92 (k 7 13 0x45c7f29d5b50d3741c639b7130db31e260c56dc4e6e2ae0e95a3c5f0db8e8db31e26356561568f32cbb838bf4f28625c6592e7f53e2692d7c4ed259a96a2d5374c6b255543564a1dd4628adbad35258e9322f24e96f8ed352d464968c78ec950782905475258893545d2b256a7b6dab1f) (k 8 15 0x29f254b447d3751d5fb183ed36ee23264dd43563f5911e2acd58fb6d054acb0c2e9e354a360ca7b6d05348ac9526da0b1f29f0b2fc7453cafa863fb1eb78df1729f238ea1c45c2a4c93563ea3a2edb4163b3b29e5392e0a6a199651dbc599966714665906c714253aa4974f8b7cd4c714259b6d11478b5d9d074dc65d7c973f94d42d3b13a9b92f5f2b28c8b331c976da225ba3ca69aaa4a6296a231f08946459216de4d5b3445174ee3e4dcd5af8c54b9fcfa444a6a8683a238f6a41944bd5a237515c31d118f856c4455a8d1e3d11e26569524798f8ac8ea0a62a5d2313)))))
(br 183
(br 99 (k 6 11 0xad3458698c7d470a1b6e3e82c7436e3eff15b36e9e535315553d91a22b59235ae871312989a4aadcdc7f937446270b) (k 8 15 0x6a4ad226b69cc5e6267d27a82b5c88a0ac320a928db56ae45f7125875294a0b1d2ab4912a33ed72b57aa490b47da2314b96d9fc8897565565554bca53351ae659d57a928d16291926529525138e91182a44314ad4148b2caaaa0ac36d8d732cad5e9132e5a2a4882af45cb6d1352494b452215abd344ff690ca4a98668848973350fa618ab5c9d42e58648a555a2f4d192889a75b51a25edd41f49156d9555193358e94354d4744d3b42e0aa30b94a4c927e6aa492342d07494988fa4a522cb5e8b916489525a2b5))
(br 201 (br 90 (k 5 8 0x2526493f351932b131bcad264a52bd2f2b48b244b4494a3b49) (br 81 (k 6 13 0x34430c549127d2466a5c86d952c32e4eaad1723fcc34ed7b251223e9ae5ca544a8fe30d7a2e4bd30a742865edd495568b93266b1d23e7fa2685a7705) (br 72 (k 7 13 0x5caa69bc7c1dc875ea6a6dbfca49129f33c6d8c5414e636c9db450a7f1626da264a60a5699c264cf5ea4a8e9256292982a5c82ace95a26a49b668da45ea4a8e95a4a60a3150536c629ccfe1b660e271f57c8f1b6ff24a9f1b64f9fd3b9f) (br 63 (k 6 14 0x14d50d1d9ab0aaa98b130955e98b7521c1a5315e98a95ac4bca525cc1401d255cb6c5e93b689b769) (k 8 15 0x1737517a5698b132162dc8f5eb6c61ac454d4fc4af24ee53051628290521804589b6898c26720a4151359c4659cdb2b953c787fb6d131fe5c987051ccce276db18b1359c9da0ea3c1433c462b8ce459cf6f692469d8aaa6abd2fead316262f52a5acb75894d54d3b82862b6c9513ab118b1328e9dc16d207d5e95a62c4c899fea7d9c9297adb253050c56d92a8993b82da4c244d05184cf9f1298e972b393512abd12aad1aec58994f27cb76d8c55889da9f895e49dca60a36c62ac462c4c619fecaada5ca3b05b48c32264315a4ada46ba265c87ab49b4ce3fc9f2266da0a61226829623990c3162651d3b829624942b9cc8769cf8dc97))))) (br 207 (k 7 14 0x9bc4d2b3fd0b4ec2c63e4ad4f8991321cdb2c531628db8e84ac7d3b42d132469dc75465860b4d2476b28e98a7a9ba570728f1102c4dba3a92ff859372e4c3a989bc2d53173258f91d3fe46a7a56197a6a0eaaa7b3756d2347ca6aea9b996bf94d60ec34f89867996afc4cff5ad2548e777b) (br 189 (k 7 14 0x17536d052fec79374f6be8fc4c4d4b736e274f2473b14358e3e9baa6958db9188928c47e0ab789a76b929e8f91f5c95f4eea627b0b57d4f4951f9bb5c14f4f4ed3789853c4e5659ccf91b0c50d258fa0e51d83859435ad535de469d9234eece48d11494b531562464ad17acb2e4a93149a92eb32aa62d24c78981f4998face88a4a9bd0ca6aa70b44d3b6d9134ee0aff) (k 7 15 0x10b24cbb20a89c7c8fd7ccf1b636ce636d767f2229d9498e89a67a5c36d7a828fe6705cab4ea4a4991a91a1729dab567234db9aaaa2e52a2563a0ca4a97a4f4e869474912e60aa31fe6792b5248facc8e8fa4a9866baf4a4b449e2f4d12ccce0a36592abd292d13fad463cb1a191f5dd375ae268894731f1f33d6b4464647d237f95f3fd3554d3d51e16c7))))))
(br 150
(br 90 (k 8 15 0xb93ff3e33accbd1356ba7cd113e344b32277b338ff474c32223fd8d8e2ccd11666899c899867fb1c89a0a9edef6e22685b1c959a2671a27f24a388d154c61b1d177bd591f42d2341d114973e3452b1254ab065893b828b5a47494ed5589e7c6490b8292b8996267113689ff26732563fd664f97a68947414c30b99aa92525a295e4ce6414ff30cb9082906263ea767f9134163a5c986731494ed4356e26829629eedef64f0c91729527e6a4a5535e91d2e6563fc95c4d1d638b968a14898c34457129ea3e257911148ca441d6663ae66a42d11a992922246ae51d6881cc619aa531314f89c76936f) (br 130 (br 169 (k 5 11 0x143c5ae69e6ba631f23f294942e49992ad699bfd11) (k 7 15 0x57d6ba1a76a6c4d2542d1f1673fca6ac34f8994351e0e859434c5475363e2c3435353d51f1e51d3bc2b6c47cc34948fb46869ea8f711134ce9ec705cd36f2b8943c48b9b09334ed43585fe1ae53a76999ff4316789a869d9fe99d3d479485869eafc4d5b4cd4783a161ff4351e233522661855da4994891353c47d13a6a769ea0ea3abea7e2c99a6aada76a7e9d7223f4d4f5432274fb09334d53d51d8f2b)) (br 98 (k 7 11 0x83cc44ca5246a551d2464cd4f223257f91198a762d24898f4f276a6ad6a1a23333463adb13326a91a9d4f3a8a734652196a1d25292e51a36d322667fd3495a875f56d5588c4c27733495fe29c5492f332534f8984fcd5aeb1) (br 94 (k 7 15 0x264a4a561f66b134c51d1620619accc9989a7ad70fa4caa6951fe254a34c875114950dc672de33a147fa7650dae48a3a98a5c50d2e42edcbb99acc9a90a1627d7f81869e9990a7d8991d0fb133484a93b42ccc7d22d22ad2ce8993254a7aa9824d2469225192ec51aa55ac32468f93d6ba76525194a43ea54858988caeb358eb4442d3354cc732dfe6898654daf25) (br 146 (k 4 8 0x31cc31b495245192e4d1) (k 8 15 0xba97259a548c992c4cd5493458313326ac35c9a2db03a9866a13cc94aa8c949623fc912e427cd246a2230d931311d2e4c23fcb94b9766b030c4d1a889943491a6488d32a8cb19a8612269d9355263a7d051a6735615656d98ec30da9998e95ae45c863a57751763a18e7d2e6269eaa444d653ea3a1f4d253a5cea13f3322ca726624c8d5c9223e916db226d10fa48a62b14f50a18e7fc7d3b0a92c58713149464c923e63aa4bb61c7431d87310bb468518a6a90c39aa5261153333aae458a452aad))))))
(br 186
(br 93 (k 5 11 0x2569aa468b90f1d0db8f94f378feb920ac335c8ea7cd38a65b9666ba0eff) (br 84 (k 6 12 0x1135bc8736c7f9176ba5298aaa0ea9aa863a2c53128d1d65af450ede951fe98875114852563aad07fa4c9f30d5a15b354651d4a5695553a5ec1417313162d79aaaac5) (br 75 (k 7 14 0x95a4692a2e98af462d355513ab695a6897b053546aa2f3d0ad35d3e45d1f4159691c74b3a92599a227d673d9173454f27d562f54945e1644cd72e596167131868f6d8db42ccb63834bfc8730c4f57a62b5d176f1494c57aa6aaa2b4bd829aa9e8cb48e3a0c99aa629eaf45ea2f1d15a8e97b053145cb56dfc9) (br 66 (k 7 14 0x9aa0a8caaa9ec4c584a6ae66aaaa7a92d3c8bcc48b9175c535afa3f1d26ea9972d71299a9a2a9bfc23a3b9734f196b5d0c7fa1694a2291d353d9a8354ad31542d4917133fdb64c51335ece3fea65353d474d754e2f6f20aa695a3fcd75e95551cff4d63a9e86b88b89cd422ca1899fedb2aa9ed9c7fd4c8eaa66bc5edfc9) (br 228 (k 6 11 0x1aa5ecd5554152528e9ac74a7cf49e94f50cc2d353d9a8d5315054f5b630cff35ea64d5315553db394d4f4c354cd78ba936f) (k 7 15 0x15f47cfa619297f8d55c9af3526a9485ccd69a9897b055547f9ae98c94a6a62b0aaaa3a6b1d29f3d27a2ccc727c9ea8e8b66c43a3a61972ab5aca6c2e6a2f49ab54c526b054f5b61866ba86adcd5315553db394f27ad730cffa98439974d4f4c335d538b853d424a6fb352b2b531531556936f))))))
(br 198
(br 192 (br 142 (k 4 7 0x2872b1053569b174d53b22f3d) (br 146 (k 4 10 0x10730c5356d585556d9299abfcd729aaacc52b) (k 7 15 0x564b1a6ad683a3250d4d2275f3fd7a888b9a32bec4cb96a9115acd42f47fa3e91d3489a2e91a0ed52d5439ad553123298ab6aaad647d5f4ad0b45ca7cc453e6affa68bdd356d565194a53588c1441c829ab1748ede105a6aab1346543a793f3d))) (k 6 15 0x4154d4f525475490b9344954693a535492555a233056297a4967a6aa3a9731e7f89eacedb1ab5345ede85256a9905474d58b9fea4aec4f56b4454d82a3aa9))
(br 204
(br 192 (br 158 (k 4 9 0x48d1db095b88a4aa1dbc9f2874f) (br 142 (k 4 6 0x1354c5715b53b22ea1a4b55) (br 130 (k 3 3 0x54d4720f55) (k 5 15 0xb5b3abd2d4c52b5ad35651a236d5f6265ad116d883a5291af6b3354c4689b69aa5725)))) (k 6 12 0x1551724150b2522f3d475490956458328cdb9289d829253567a8ea5c82a7a8eaec899729da8e8caaa8ea7aa9))
(br 216
(br 192 (br 66 (k 6 12 0xc964519898ff6bcd531113314ff9aa63551b7251554a6264d5297f92955573051176da569ab22c1a0b1d262a78d55c9af3d) (br 54 (k 7 12 0x3dad6a1b6d8324b674f50527a8e9534d5497f8bd324fa6193d49495315ae5c98450d6b6db06b3a0a9e931555355245ccf4c22b1435adb658a0a20b4d5554930a7a3d1fe8e92aaaa0a26aff1f4d72e58aa9) (br 78 (br 84 (k 4 6 0x26ad732d1d31483a2305) (k 7 15 0x9f4ed4f1bca4bfc7d20ac335c949a2b907fa87351a5255e98a2e60a6a89ac4d054f63a9710ea7a76619497f925315ae5c887292ff30c9298ad72e52e191497f9ae4a4d15c8ff28692b5cb94b8ac57cff354ad3166a23335aa935554db8ea4a4a60a9e8c945c4169ab0aaaa4a7a61b78f435e3e4f9febb)) (k 7 14 0x17b1d1295ecd52529a3aa228397b0517653972d53148e9354f4ad315054969e54d35525fe8f8b114e5cb54952b4c520eb5c1525b788d2b4bd1fe3728c7fb1c6a97a9715a9298a6a8926385c9fec730dbc5647482a4b4f22658b0682bfc56c7c9aadaaa98a56a0a5563a929195267b6f1e892b22db60c92d9d3d41577bd)))) (k 7 11 0x4753d27a92a3b6f24a9ea3a4f5052f4d54b8ac82a7a5ca3a4153d3548ba231d4ba7452662d49728e9b47fb1e534b3c948bc7458cf6de8503dc7d6b2dd436da56474d58ba92bb22e95955534a6c760a28683c167aa9))
(br 222
(br 93 (k 5 7 0x1370fd071865c9af1f1436dd3c9f1059a94f6da92ff) (br 75 (k 7 15 0xb956c14d54f51d24a26a7a6aa3a9d1255e8929aa82af4c51f53d172ad199253545698a6a8f4ce0ff3566ab6a0a92af4ad4f70a4d52b45e3a17a46cd5054945e99c3557b852b53d2531d4285ea4bb94153d3547fc746aac29e93d92e153b81) (k 7 14 0x5554d4f4b0a231d1aeb3c954923a619ae31d6a216d730cde30c6f1f8a4acf1348d2b41d1e35d1722c6956d2363d3e4d5554153d26a68ae53b4c4c335e9e1f5252e4d78f892b0adb2525ccd553525ff8113d6dace536a663e2e13e478be4153da788f17d4f3e9318fc4c23e268f8c7a7ae48fc745ea3ad71256d88ed65292e66aa9bff0285)))
(br 90
(k 6 10 0xcec95554f51d524674bd5f66a828a1cd525aa88b8df6f27d4f9e92b4d63b8127a8e96d4c4acc15551726bcf49ac770285)
(br 228
(k 8 14 0x105314b88b2a4b546aa0abd27a8e8bd314d54b8ac92a3a9e94d29ab8c949297a6bcf48bc76de8511f50db6958d58ba92bb11d82a7aa911d29c46ae5aa4a85898725568aac7505629354f4d5415075e8c52b4bd5d883b0abd255053155226aaac4d054946d9aaa988b15e6aff0d5468fa56ae4355733d17a92972d713d9a9438b91f95c750a3149aa0e82af49197ad50ad2f60a629aa36d2b4163a9ea147b8120a8e87d5548d2548e972d515ac513305c09254151d4f45e9aa3563a9e8ff82e050a32d4348c3f41d5f1ab1f53c9f1ae83bfd762f4951ff0515a82b15526d)
(br 192
(br 54
(k 7 15 0x26b1d26a92af47f972d5222c50694a4997f9870524aaa9254c57a535aa3563a9e913474ff82a14afa9e36d134163e4d5554753d4149ac96de4f54929e4fcd48eee4829ab1fc38a7a8683a47352877718a6aa0b1f0f8ff30cb96391d4ed4f44ca9a6aff35cb9428ac6a95a9ea0a629054753d428f48391d4163e2871f42ebea793e36d4954dfebb0ff9aa3a4aaaa444b1628c347483bfe0aa9)
(br 66
(k 7 14 0x19d5b464b234d9a8a6ac283cd531aa94d5560a53e7b134944ee3eaf9354891748d0f1d088a4b4d29b555b53d8298a5b5aab91054a4a6c45b617a8ed64a94a4b6ae66aa9bfc44e6a8ba329898a928ff4f44ec5e3ad7)
(br 30 (br 78 (br 75 (k 4 8 0x1fe92af4c520e65c153d3547fa3e919971d) (k 7 15 0x8948c92a0a6ac7c44d7c9bd3c474c5414912e5258f8deafa9e475257fb1c6b907a7abe41dfe47c871122fd7d4f1b94f3fd8e1f1866b9722e63e36d53525fe4153d54dbc2e4d761e3ea795336dfe2d66f0fc6dbfedebb)) (k 5 10 0xb19ab0a4aa0abd1f4325497f94e5cb54ad1618e95ac5)) (br 84 (k 5 9 0x6b9867fcd4aac744f53a9523a58b140b93fd6e65a769a1fe9d83ad705) (br 93 (k 4 6 0x2e4d527ca9bfc35e3e47d4f2f93e41dfe9d) (br 78 (br 21 (k 7 13 0x6bc7d5f166ff27c32e3e4f9ffb712332d1e1fa9e379fe4f8d54951d24dbca9a5691a9e6593e49492c7c4fa468ecd483a877724943124471ff2332c9fdb87c619053157244cb37fb1c5b8f6659133fccb638c335cb909883c15253548bc749297) (k 8 15 0x4951116c48e6aa49b6b71ff6b20acb1ff0712547ad65b9963fe0e490d78f8de4f8a1a0f3554d497fa9e3723e4f8877fe1c62a0a6aa4ab5a6e3463a30d1630c7d2e4b617ac33fcb935d476f10ea7986414c55c9855acb37fb1c2168cb5cff4957a6284aae4ff30e0a6a92b60d054f4db45e3a9723eaf953525fe4f86f27ca9a92ffdb8ff30c82932b96386f21cff27c5c8b37fb1c3790e4f96eb591e65a0f9f0f9234a51d2b4d53146dc15251865cb1ede5354326a88c74ad1b658c94c520f053552e19)) (k 5 11 0x3e963356153d1fe5388d5cb55252544a91a8e97b0523ac287d2c4c392ab45863a92a0ac5)))))))
(k 7 13 0x27cff1728ea747f9fdcf2be4fa3e7f87f8dc92a7a6a9178ea5d3a23c8ec7ca4bfc560ff1ba7453525af9497fa3e97094c3b729e7f91d4f79e3ff6e6d1ae7f91f23a89e3c6daa6ffdba14465555351d82a7aa91114660aa68a1c1507465239e8c72f47fb464a2f74d4456129ab0c5e3a4154d4951d22e8ea5d236f)))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, true), (150, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 151 = 0 := hmem (151, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, true), (150, false), (144, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 151 = 1 := hmem (151, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, true), (110, false), (106, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, true), (110, false), (106, false), (130, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, false), (108, false), (147, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2.main
