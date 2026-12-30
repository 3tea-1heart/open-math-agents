import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2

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
    ClosedState 116 238 (0x800040080800000000000000000000000000, 0x410493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x4000000040080800000000000000000000000000, 0x10490493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x100000000040080800000000000000000000000000, 0x2410490493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x800000000040080800000000000000000000000000, 0x12410490493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x40080800000000000000000000000000, 0x92410490493c764000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 149
(br 144
(br 92 (br 141 (k 6 15 0x29c5a94a29d0254aec5dd43ae96a53a625eb4c25d6acb35212e9fa623d94ac5304bb274c950aa25bb0c558b1d35655dd3f54e2333) (k 6 15 0x4ccab30d6318662c9c7f326a895560aec59b4c274c324cb72cca7698d33f8b3b18c39f8ab30e4e2d4b3574a71dcc318253a0577051631529306ea7b3e4baccc35da66ff29e53cb5939a70b)) (br 98 (k 7 12 0x264c910b32d27a1855a3694a86a769927870a494ebb34ccb6091b49d5264d74948b1aedfe49ea616ea1917635ed87859a74f2529c852a85322531b143114555246d271dc8b34d92c31864995646cd53fcab57c538e24adce2333) (br 152 (k 5 10 0x17654bfd1b11ba6b04306a67f9570523682b345c5a155549534955493346d42d51aa7fa36e1) (br 158 (k 7 12 0x4a51122ae13249f8949ab11a187f4fd6e4a54d3fcbbd1e36a726649d3f4cd6e52d3f54e37490b55753364929294816698270b2c53977456ba44553998ff22b6dbc8cd268e135470de55d4cd96650b55753364952454b6c45824cdc28916d266e1295825a9114a59a4cdaa95) (br 80 (k 7 13 0x222354faa7764335052d4bd3554f552be9986d5d55f4ceaacb1aa54aaa9513346daa2be99d8593850bd35596c8de4555055ea2252952273615a8afa676166929455936d105455765f89999c82945432fd7a5496d244a52528db356a265892947fa371129729608a54559246dab49) (k 7 15 0x99224a96645a94abaa0a8a933aa9154145d1b4a52a4e13370a304b54a505252bd35469a9693a9e99b852a252c1334c93549a304e118249dc2952c8e12a4cd252c1354e22248893a7094a94b0470a52a92d4cd35452b24fb49))))))
(br 151
(br 141 (k 7 15 0x6f1dc8725cb692eab17c5ad24cf8434547b3392e13c975599f6cd9764ca75754762c67cc1a9dac53abab5dcd767317236e4b9575316b63bc94e2e6ba630731164d94f9f116bf1b84e9b26498a8b0eec2aac6498a8aa1c55917cf29c9e4a46294f113252ec314ed3) (br 105 (k 7 14 0x54c94a2b5b09326cb30fc4997ca7cf80e0fa8b45ca72791129d2f9309766e52a9d7c54d164d8b91265c9666f0fc9897ca7cf80e6bd172239f6ac8ba9f8f68cce18659a2cab29c9f630aed268a88afb7b) (k 8 15 0x1530c90faa6970c1d15533ff6e4a4c5cf862ca51516b314e52e67c6ca729713ce6c309767db25c9c2ab2be57d86a99314e6e6a18ff5f5435cef6bb05cef79f5d8b9a96bb29c9e03996b1d59d2d2f9304598c3b10ead90c530fc416daad9726f17d761fed785310e599fe3decdcf172635ef3e444e14c76ebb2789896e2fab6539724a53129cb74aa0a5faec5d94e4f1b831f311c43b2ba5a97eda4a45acc5c76d52a5a54d4c5722e6c8af3294c4b3adaeccf63)))
(br 102
(br 100 (k 3 6 0x948bda196e5cb4d1b) (br 108 (k 6 11 0x13253a2eab07354e369fa668b02dca7b19cca68e2add4c2a76b29a365bccd16444a54a52a4c57abb2c687a4f0b) (br 96 (k 6 12 0x8b93e8d99669ae4a95a4b4abe43d3fa785095a8b172a7b091bc38b92b6f261e7a8bca461d3f43e528d98757d4b64576b4aab4908b5d95329d9622d261028b698d346d324466731) (br 92 (k 5 12 0x972dc4cc994b8da8b89f25d4e35aac8ba4d0b1335ea7253a2e88b4c224970bf5acc52abb) (br 136 (k 7 15 0x4e66a1fc4b94a8ba48b222cdaa108da2d42771c4509e43e89ca528b2d47d50a0454d439485d9ab495a52950a548aa67170e26293132a569b4a54a93e2962e9907fd355f27e8dca51765899a2ec524d5649e16a9) (k 3 4 0x45d1b2ad0b))))))
(br 130
(br 112 (k 7 11 0x5553f4553d16a8b9171b241d096d6444fae7161872734d0f1a687cb54baf8b52ecd38ed842c669d34b339a7e0e6b34fe9615a44a2c8ba045aa2e699635ecb929e8a61e96b35dd24619275aa7e878cb64d156996b2d4a730d7731) (br 108 (k 6 12 0x322b9186c52bb3d0c5254b91c7022e48b9c4d0a9e9aa042a76316d0b30e2529b089fdad1b14c672dee22865bd8d0f52d3f0bb315164093f1b50d242cc8145c9f5ca2a9494d4a58a4551b4fe7b11) (br 136 (k 6 10 0x12912745d76991175da44d3081939a6878bb5765230cd38d9fec10c36093e2d4a7599a68bae45d982d5) (br 164 (k 3 4 0x4c5172f4d5) (k 7 15 0x153b4a0545186ff3542ec30d826990a992d4d54aa6a53ca74093e5eae4a29fe6a8b32ecbd5ca849893d2e4b515a5cb0cb1a1e9fd3d5d608bd13fa7985aeb050253d5d4484f9665eae52212b313145b5824084fb06ba5eae53218629d764b8972ee1e30e369fb054329)))))
(br 95
(br 141 (k 6 9 0x4daba574b9559cc1cd156c93a16b54d16335da7f330965c96e4587b455b2314b9398c55a8b9325152953ac3) (k 7 15 0x2ccab06a93b275ed6352d3f59936498c31f49d45d5673055c9c599573f5b8b318d0b33827a7ec324d0b49cf68b0a550c7b619fca5aa622c6a9b24eacc33966bda4e7324ed62cc4e9723fc987324c7fa22949b2b33d8889b2952a46cace86bb))
(br 158
(br 74
(k 7 13 0x1292944eb549a90b45e52c154446d826ad24949522a2b94a5495aaaa27ea8abb9954d291871b608bb45dab110ba988d218a59cc54930532525319a8878fe4b916a8b0c9b2a2bb2ce2230d5d45e52d9266b4a361ff3308b1cd871b549173fe96275a728f1b5162a46e4ee1)
(br 53
(br 92 (k 4 10 0xd3275275ba167f927b58bb3dacd17) (br 68 (k 2 3 0x8b27cb3) (br 152 (k 1 1 0xa7) (k 6 15 0x52492948d23c9326ab84c936488a52c11c29ca52889826c94ead099709924a582888e1444c136579568c12d4ad26db440a222d53f709116094e592523da3629d5a65))))
(br 67
(k 7 14 0x8d93ee1444d532443e864fed6304c98da9c385766493470992608c156a63b51c250986648891f583910e631a16498c16185dd0d6b1ed664f94b8bae44ccce30d530ab2e4d53ff0f334fed61fe30f1e5cd8d834cd7b4fd4b54c9f8dd245da96324e14588b2ee2e2cd3ecb)
(br 39 (k 7 15 0x22c4592ea92ac9f1a6559dd3114298acc893144b894d0d6b1ed6640a2e4fae444539386862a48b8da9c16661e1d2d4fed60c56194e8b1c26a98a5caac9f8dd248b87f13f5ad53a6956971872ecc18daa67fa2c45c3e22b483e97349445c23166294b2c5383db0ca745a2e4f9114ecff59a1646c8b69951284c1183294c4e10d5c3c459679) (br 32 (k 7 12 0x11b42c9326c69a2d171922ecad708791b58226256b85392ba61a2f2954b2c1b3611b264ce4b0c44fa98ed46a982304e145ca91826ccc54e304c9364ca19311365694e4549766a9b3293ee4460a2235489709294d5b22223c9f4b22d4c1364c9354a945c795095b491b29486c9c2c0c450b3fd664fd0234c7f28abb4ee2eb9) (br 25 (k 6 10 0x236a4b4cb92accb0ce4fd6b52d2e265762dda6b305d3e8ce968a11d8d92b49a266b769c9fdad4e304c9385968b1159998f3269717) (br 18 (k 7 14 0xb3304d532434dc24a565444c1356daa12629492932b2c3392d142bb4fed6306a5a849f8d8d52d597491152d5554ecd370929609296c9f46a9114a59621eafc4692c5067508a1264924a61e5ba764ed3e1a6a14ee2eb916e5495a5a9826a98a2b4b5304c518a44b254e1f531da8c135464982a7c89114c4c1385964a4c936511a48ab2167facc9f45d7279) (br 11 (k 8 14 0x55a2c932244d27c445493eacc5a9aa1f5824fdc2a70813fc9d64917949aa324a5275c23849acb1827089a444be102e132529659945293331126539121f489215522147b2c9a94ecb7318da24ca72dd3b408bb4ee2e276974fae4888c2608a99893b4c50f2dd721925cc45694c59632569a4b1429dc2608d930436b851230c44acc60986a72c82d5c26a9b2309827d32a62224a91b48145c9f5c881304b93655a22cb945d8a79) (br 60 (k 7 13 0x8da1f635cd5308b54d973334c69e227facc3f9a7170ff57d175ce6615d61a66a1e1c9f5ce369388ac453b4a53923665a2e1f831318d9697fa8e22e2f4b1264fa16699668b9113849f4cd1765870d85312665ab16b9da8e1305312ba8bae72215270ca470ce47fc454fbb) (br 221 (k 7 13 0xa94d6c2e15a53922f2912655a164fa2e69888a53a943d3b19cb7ecae49f8ff46e22b4889948d59c89fa1e8d8f7114e45a9332927d175ce44386529c9773fe224ee63b510258d95384b1aa7813fe22b48c5988afd759545e52cb) (k 7 15 0x1695da7f4914788a5222b634cd53a4c6c8da9c619ec30ed6a9e9cb5a36b90859ff6334d53a6a52cb10b54cffb59533fd96b305d9576b32e6669c5ca1aa61662a98245c44a48ff17999112230fb18a1c45479f947939532a7650b936579526234d2aab4d1d2927e37832bac39691c34d27dfe4c68e2a7455b62f4b)))))))))))
(br 165
(br 74 (br 108 (k 3 5 0xa3b0cb328e94c6d43) (k 7 15 0xc52b4b50b78e8894c499526526aae4bd065d34d57f85a9026aae561316521965a97262b6a6ad859d0c52d6525c9fe6acc63a1aaff4765a8a84751a474b55caa729a4b040a934f13612c3694c469abf498e88b96ab916b31526525e62ae1)) (br 53 (k 5 11 0x34cbb1274fe3aa6aa6a39feb721e4b9267b131d396e2cd82671a71b) (br 46 (k 6 11 0xd55c8c162ca5154b4d94e496a72e129a7091b3fe52a38d38ecc43863a5265a126b9182c594861c76624a67287) (br 39 (k 6 12 0x102258f2e116669b24d904bc78e1be8b334d93292534d23753186558c3438cb64c5c61976ff0f747) (br 32 (k 6 11 0x182a49b29ca849cab44e41db095a4a5533fd172b4a1a4ae42a4c194a72c50b360871225c26ccc4b0a9264a6263cc943d1b948e14a69aa98bb2accb7f81f1cc671fe2e87) (br 25 (k 6 12 0x384d9b4f2923b5f2534d54c5c93eff18264c5c9891b6cda79492938539b28a1c76be4c529a6aa632dfe4c4b9a3833b4c7f22e2e79) (k 7 15 0xf6b909649b8459b24499928788163c4b3263729262326529cd3463e37531968dbfc458b63988b338ff170b5599560c9afb2da72dd8631f3158e362c2c897160d7da4ca4d938494afb318e93126262ca539a68a4b1ed3b3f1ba98c332c98aa71b7f88eca4e14c68e06e33b4c5b1fc65a2e2e79)))))))
(k 7 13 0x1864ca5ab92945ca2e172bb4c9424eb54bd23a6aac219dfe43e528ab04949324497245489295524592208b61aa52e58c3d8a94bb0d53113335a8c55cc87a675362c9fca4524c399bfd8214e8baa49992685b05ab1113240a8a3fd4798aa2312b4a5b492d250b43319a861cc4b3304b93162234ec327d5d45e52d9))))))))
(br 139
(br 133
(br 105 (k 7 13 0x27c0e63bd2d875fd662b4a5498a55599c530a53054da589dd2e9e16635d2e6e2769568c27b4b62e9abba9e9dae460cdf767b13e13b1badeb362d214142e69b8dd666b3d9454b53b4dca7932d2bb982254cd416decf93757f26515555454d4ef0ecb) (k 7 15 0x5a95264982675988649aa7a714c314a639e4c4ea7aa985999e6f6b1374b6d6afaa619c7f67c5e9b2a69355298213d9f431052786e3f9ec9ca869adaec624c732cd430e6a9b1763c994368d9314c930e20ed8b5c92a41d8f0e2d6bfd8c96a775310982a962e6424d53b4aacede1219ed4da358ef6bb))
(br 105
(br 157
(k 7 11 0x13d4d51529697a74326c2336fa524c54f66e5597330d4f27f6129f494f57321095a48ca564a5d35b33267a2e5499aa3a8ab644e8cd5c862d864228db3392924be7aaa93d47539b093da985249982a72ad13a95a291d455219b8831fcc329d72e1)
(br 153
(br 151 (k 4 6 0x116c12deb1ae69ed34a2ae6b795715) (k 6 15 0x2ecb31b2ab11659888e0db324c4fa8b5332866b04b34fd02126c93053a2cd7255b2c20d963f1454df06d9956530a765966bdaee2d9775d893294b355a7f430b3304b5334b96584313eb3a5956a3))
(br 161
(br 159 (k 6 14 0x13928cc5b3670a6c6c8cdc5b36ab17256582649b270a0a9ca7a8eada4a58bc38a7a7d2c2ccbe0b69f1cc8328c9e1cd4ecb) (br 89 (k 5 9 0x17cbb1b244992659365d8dc1f2965dac6559b267) (br 96 (k 5 12 0x27ca30f6379263b94ed58fec9b0ebb08124d59326529784f9ee6f4b09f29d4b28c9e33b0ecb) (k 7 15 0xbb2d5c26ca04bd1c266a542f889364bb2ac5f33ac665d3753d632784dd2cbb3f8bb17f0e112e1364f7692529c92f52e4c14655a949e26c09ebb3d93649946a514b6333852aecff770aee1d56cd8f61056cb56772f576659374f6964bf274d))))
(br 177 (k 6 13 0x62d7b4fc4da9f2f64ca313f5ca6e142c13349f972c95189cd54c529ab99798b25e0dca31cd66d18a6c5849ca66e7b316298ac97aef274b) (br 185 (k 5 10 0x17b4fc8a97928d939c8a6a7361614c5948c52e5795565e2da7b28e7e212a7a8e7b4b) (br 189 (k 5 8 0x22b391473f0ab65946b2cf4b2cdc62cbc979454f54a4f545177374bd8232e7f53) (br 193 (k 6 14 0x9ea429bb2c65cfd8b15ab798a5a572474b78ceb328cc1454b0aa7939b85c98b39a28649b25cb26b3305159798729eb0b0462e156994890a725cb2d939f89b18261566b4a2a9fb2c62972519ee7b4b) (br 197 (k 5 14 0x9ba8a27e7ed5b2c670a982f4994e4f8f6c15a54d454a9cfd964dca6cb74e4b53f4df274b) (k 7 15 0x13d5fc65936a304f5d9572f15d5bd9b65cfc9fb465f4c95653f159448a8d65095b55a28cee22b3966d2d4fd75a7e8c5594a6093d8aa7fb3b78dd8ff9730ad5a2bb30a797e6d8f17297a53a3af89d534b94f54529b291973fc38cdb66d5b46671fc94a7b6f4fea74b12d515374fd96109cf92db6a8a3fa7f531619c9729793ea9a521ec534a4ff5f28a5ca9a5e6529fe1e9793)))))))))
(br 101
(br 93
(k 7 13 0x94887457661bd294df265bc7b53acc49a8c4f6debdabe19f093046ac449eb86d6305150decfd984733c6f49ccc59a6e51911386675b12199a22a28e196867db5999e95994d4c99aa627b5368d4b2deb34ce42386733b15b1c2669825ed2ca33389ea0c8728d4b19eb4a9fcf14e51a97b7278a593f264253b4e54bc3820f0f6b24e6743)
(br 69 (br 153 (k 6 12 0xa928c4498ac1334255523254666d145aa125e99a60a42304762d4921263799cbde7ccf17a4f2bcdc4a98a3167a2546b448e156a745496a5e99a73) (br 81 (k 4 8 0x19220b094a49f568a53256b4b296cd) (k 7 15 0xb354c9b98a9f8cd062ca537c1a7ec1183534993f0dc8629250a7b533984f5394a72e4f539afe0d930dd3f598cf314c111c870a54e98a6793c3705f159373f61d2c274c362d45a5e1c306c1334c554e977b))) (br 81 (br 153 (k 5 9 0x9eb0f110812755a425514ee7a50b244993e27ae488a421134984972d51124994ecd) (br 183 (k 4 7 0x5844fd02ad92a21d6624d3f4b) (br 157 (k 3 3 0x27b2117339) (k 7 15 0x23b8353c2b53d5854f64c3e55f2c324b9304949d4294d521c9f9fb37060b394a6e9fe0f261669fb24cd3070e19ebf4b172568aba5deca48a5a049d3559227e89275726698288dac4fd2d848a49734b94a235b2c29e864982cf36f934fe9753)))) (k 5 8 0x2ac936a4cd139a5ab290d8466e145c8e1485116096a485116a99b3d))))
(br 97 (k 7 11 0x14c81c9afe1829edbdb797aec4f5b264a8c3d9473f04ba586cd2cf64d816e969db04c9296559373f518ab3994f64c7f0ffb720a4e6978730ecf5dd0c6dd762ecfe6dcc5b06b1ae79f5bc5fa7ad59ce5e2ec731f871284b9159adae6d5a9645a76c113a5cb254733) (br 153 (br 85 (k 5 11 0x3549d2ded922c04e40a242994617a9456b3cc3c55b22c65519c8b888a350e4233e12bb) (br 81 (k 7 13 0x4099309486967506bb58d52d8c75128456972a59435b13a5a99e5fa2c908c92e49fcb8c73b095284ad40888b666e1d8c152ce64e8a52fc4c94ac15c96a2e5456683052d4ed13494f444a7a5fae5aabb) (br 93 (br 161 (k 5 11 0x223094e462aaac2955cb921b0a7a812421aab3536123f2fa9b9724eab55d0cedb841ae70ed9) (k 7 15 0x10611926c1454cf14eb3276a89094452a20c33d064f21c5b6d68aacc59a2a6b9e8c1454e1a58832cd5d1ae421728acf4954877667095ad94b27a96a235315b7098262a76d63f1776ed5f6be6e6a94c5f99aa58cd2fcc52b4a79308ae5d85172ad2aa8acf4ce354ad6153d27bb765c9e314ad614b5d24a9d553dcf8aad34a4e4c88d6d85166ad4f6df2f)) (k 5 9 0x15260ab24b1726c9ac56a6ec38d910ec1324cf33b2626f6b4eca6067cbabf535165e8b)))) (k 6 10 0x2973d5845c95a9ea9f490a9304d5a496d5c94b62a7b2112f52ccd27572316433902b65f6fc9b4628a8ac1521b19214f6a60c6b1b6e5393d9361e86e1))))))
(br 144
(br 98
(br 153 (k 6 10 0x3552f2e6565739dc6c22cd527eab2ef1b508c32ec45b2d6a0cf4fd571b2a6536becb328d52e5931113e2da962231b559262e4bbd4d7b5d986ff) (k 8 15 0x27c1e54aa9324528814a4bd5091b42ccb24c49a955234d928b116659a66f19650840aac9f5c95254d4342cd3648b93250b88ad4458549435d26c41a861735da9aee362e42a4c15d8ab5ed1b4594b4b8d554e4f5d8588b27c4fcfd31304509922ecab4f5735d6982febb1b0e74b17f4324c2ec9722d27aec2c616bad3d1a64324a64d91b0c9bd8c6d30d32ae168da2c859a69fae85499e4eee75dd1a9c18d52609a646c7f156498c94f9364ab4d4e34d27378cb1734fd071b458539371b17253b4d320a9111a1ae6b98da4eab22ccb098bfd3e6593655b4d6b87286a9a76182bb16e3db0eb1a2c9750cb1a874b858b907727e96b1aa6ff34e65c2c285ff1569d3c2f52907fe1eb2a694a94929565a92ff46a98da2a828584823bc1498ac31b4f5721a3549165fc6d15648bb27a2a67e97c6cd354e22c3))
(br 92
(br 95
(k 4 5 0x4ea8c2a636bb30c5da370b)
(br 158
(br 79 (k 4 9 0x1514eccd275471b24c84b2d0b) (br 89 (k 4 6 0x2ecd33fd4b30e93c2c8899309) (k 7 15 0x26f1b52c5594f0b2c6b79122177713d824269a42d099891b6793b42d31534cf2cd4c858cd384c9a99b4a18974c4cfa998c46d0bbb91b678c94d6d37b061ddd6d8da133f19a5599e4e8952d49d69976176c13258624cb7859dc4a93330ca72d5c250850ad4a76a8cb42d9aa9)))
(br 167
(k 6 12 0x9aa62cb4fc5353f274cf659865dd0c19dfe8899733098b2cd382a5e998699dc9f7fd2c5da96658bb275a614ed382cec65b4e52d87a196f0b)
(br 176
(k 6 11 0x2bea18bb85883525758d83faf47d444c969c24a5a7ea9a36699959dad45e9921468daedfe8488988ccc30a5242d664490b46d525e93ea712a598ee2747734c7f5e992c3)
(br 185
(br 32 (k 5 9 0x1aab32f49fa5460a7e651a69993f8da175517a2d52a23779574b54249fcceaa892ba9caa391) (br 50 (k 5 8 0x2ac34e966b1ecbb09d5195663d535dc6c8db0e82cec2dd1b50ef250e130b) (br 23 (k 4 6 0x2973354c5197655c6cb6a6661cec8496f0b) (k 7 15 0x52aec69a4c9d42c444a7425a64466616aa964e36426161465d927936b4a9e09092d75289326416d2bba7e42d3330eab9d129a6aa2aea739111b42d8254d1b4ceee34d0b46ed29fde442cc24d6a2425334490b46d33bccc42ee368589db6895594a54d4aeaf3051e4b5325122f45aa0b6dd497716a3cb04aeacb694ff3a424c329a6acce621d))))
(br 50 (k 5 8 0x574b54cc5ec245ede4aea122375550e660a944b057733ef2575094ce6397) (br 32 (k 5 8 0x554355665e8b5176859dd2a46d5d424c34ceab9705aacd8f54c619a64ed66859df2f49) (br 221 (k 7 12 0xae96a99a125ed545aa1299e74b489f3e885d0d3352d2a25ed332cc346d33aa8b542533236999dc1dce93952c85a968da6755c889993c5bacc9f0d38da167723699e749ca97912a699e2d3b17e5ca691b4ceaabf99dbc90b46d1331) (br 203 (k 8 15 0x4989c2957665895294c95193c4a9b4a92f4ae96a3fd4b99a12b326685a7c2ed33a5a863d8d32dca98f6a31763097a67b0e362ecc34ccff9d8b5859dca99334190959899a1642d6633c76d1db59d3b953276a9a16999df1629309576fe2768da16775ed53a184ada4a9a177733cb32f6f224c85a0cd1a2461e3c85ace621d09e369525e90b4ed664f8d330c9f216b31863b74cb499f8b2168d8c31d933d191b42cd36a59dc59796d4b30c26b98f6428e369da16699c4ee2f) (k 4 7 0x52579223331666499abc952b520a8897b09))))))))))
(br 152
(k 8 15 0x13b42dfe8d94b4d12a32d3b1d5fe9bc14456b244cd42651229f6952482a65395d97e5a48ad654927685a3653a66891129ba3699608859d4852948d987354555212da6a54850ab69c1612bd23699986328cb30ca9b4d0b4cd1b5087fa8e40b3a89112652542a655a244d69a17055c6120894ca2b5929452d342ccc3266969da17052168dcd582b511b2ad32455895e8bd456b223685aa66a2a655c2ca9956d34ee0acd099aed2a1469fa3699de44ab42754f5155492746d334ed324cc9696b1b14e5996b0b6090b14f1b1fe49ccd42d50612044c8d2754556a5297a6091b4cc29d529719e8aa663f94eb522a4994ed34a885a377929d4f237333287fccc52d337fd3d12e1)
(br 158
(br 74
(k 6 13 0x6597e46d6ea934cca8813847594ae2142b4ca69a46da5556229a896c6c652054ac1179525c2b50ff4a532228ea4094a9a85a9431b32c8dc2e22cd0f24093246d82555c2d5)
(br 68 (k 7 10 0x1d555166b54548a96b110b55572b35116248bf2a54a3066a264a12d53594b3499aba60845c6d0b1dd6a5f88529566c90a9274ca9a8a98a8a93a9322759222c7f065c8ad296aec32d1b1e52d99aa54ae1) (br 50 (k 6 13 0x16e4f956a92748506598333575529ca942ca649ca1254ad46592669a1659b2464b54cd1324f89d455925290a2656a324812959a32d1b42daaa1) (br 44 (k 5 12 0xa2148aa8a8f296b042049f70ad429d8649a16599a6c933464b545290a5a8bb669aaa1) (br 38 (k 5 10 0x304b5334d50cb549824094e59882a4b24215156496a4559a2cdaaa1) (br 32 (k 6 13 0x25aa513a4c96654b2484952b511b274734a5168a8da3b952c133432566318eed508b6093a409524296a2d4c1324a9668b31dc66aa5aaa1) (br 26 (k 6 11 0xfb35142a522a498a5538499f666a789d6548511612c90a727592b510b46c7727d4260952d51422858254b34148a535692e1) (br 20 (k 5 8 0x16ae12649f885a6b24d50775a8da548aac1454455925a8a9609aaa1) (k 8 15 0x81424992aa96aa41a4b31e58240952b5334d510b3a88a46c9d529aac915269855608a72ed6a8a99a6ad8422c9f608855496a116a54d52932477204a96688ab2d1b42daaa11525a99a6a8d5648b5334d5324a7c884a4eec1356c2051424dccb52442a6a66a2a52a85922d4a527481608a1304a96a8b5324c1294a95e45d2fdc21121288852b2515548c94556a669aa0ea69902c93045533460ad515356922d4cd356f2166a51d4552748518c77204a92d4205762b8c24994e3b952cd0a5599523bb55421d)))))))))
(br 80
(br 164 (k 7 14 0x52a2a9492abb2fc8494a27f6d2fc4db2aaa829658aaf4555155ea224aaa4528b2da4b34fc8dd3529415152daa55ead4348ff4dd32c49655291b42e22254cd94b04446aac291b52a2ac914f26d968da16d5) (br 182 (k 6 11 0x554ba8ff42eaa5553f82af511182a52a47fa52a694a8284e5fe85af6aab5102829894e54a88a2a2ca8ad3505aab343fd1142eaa5353f3290b42b0a52a2ac9) (br 188 (k 5 10 0x58482a224cb34a514a8292a66aaa4cad4a928685a662fa8aa7e695c499aaaf485a36d5) (br 194 (k 5 10 0x2fc416c2c11129c982a52a44149966ad42750baa90b9a99a4294a8ab2499a7685a36d5) (br 200 (k 6 11 0x4142d204a53044294ac9212bd3549987141575a7aba306128a99494a66cca129511142d9242d5221799217694c915446724161355) (k 8 15 0x146889948da777f0cabf9c48317a5994a295829fad28ab2caea1299cdc8496a54915669aa9527e46d0b64885b2512548c92d4bd336d2455119c91141613551095391b42efe4a8649aa8317a6aa54ee4d864d4cd5a78c35f93b46c549665299a6a91b60a7e8314ba7986c3d7c84a733308dca56584a0ac0a22529ab75456c3b517a49982649aa454fa4493bbf8c1659094ce6e6ac6aa8d111829fb2c8da777f4dd15328c13548da9699a16a729699b2c99cdeaba9))))))
(br 164 (br 62 (k 6 13 0x17669929a7ac25fb05052d460b54cd09d2a54a14daaa5a949d4291e5828a96a6687513ab52959289) (br 56 (k 5 8 0x17ed530c5fad4cd2f4a79293b97ec11328896a848e14a582254a93059a89) (br 44 (k 5 14 0x99334b517ee113a5fac2c1019a8113636b52951564a224a9523251160854a94c1325c289) (br 38 (k 6 9 0x304bd354e117a70a6c3063685986bf1a685d3c60a2254899305112ad6a25505709920bd6096ad32ed9a89) (br 32 (k 6 12 0x5a99b654b41d57a2a93b7513a85a2270c15150408ee59ad515649522d45d1b4cd609c3850a92f63699a175513235509565296096a35529668a79aab0a52c15e88926cbf53dc295) (br 26 (k 5 10 0xd53845e99a70d3c60d84669c29b0a7352b51d495849114a58253d337099a2ab3314a8ad3d9289) (k 7 15 0x1936d0a9264cd326dab51547093264a22a516d5e93a52dd42946db6aea2af344dd3f5e8ea08abd5a93a889c305267150b545592548409663bad45d1b4cd609c3851a98da96a9a1699905c291b42cb55fd546096a5e99a6a94b4ed0b2164721677a7894b06c213240a2294b04a52a482b8452afa94b3512334c32d482a9abd16adfb0ea7b8536146a9a671b2cd0b30d7e95))))))) (k 6 13 0x54d4b69a6622c834ccd330e36414e122ca954596c142c42dc2b50c18491b4cd524cb5442daabea9a9ab348d8424090b70932bd)))))))
(br 154
(br 152
(br 133 (k 6 14 0x14ecd2f48da1e43e9e2b3a56e45fa84ace45375a6ba27cb3538d35ab049e97e2d4a734d9b111664f97a53ae42d68da2d2a5f99ad9) (k 7 15 0xc34fc41566a985dc56c6166bb87a7e14a4fb045caf49eb84d9698b79615beb30f4545d9aca34f50561cec58da30bd41a93531826ca8ed62c775196575255318266a8cd35a8730e665e8c9f4fc8327e45a8cd35383296e4296a952b4d32eca10aca5506a4a5ec119e5f94eb91424bc8b3997d7094ad90b92b6b2c897d2b65e5faf5871b))
(br 158
(br 74 (k 7 12 0xcd88986b91112859aa914a16a41c6d0b4cd7244a9229f3b1871b29f0b50e52c10acc54ff99a8620ab48f68ab0cb54ce3646c6194e971cd1569b8430e7654ca70e6305c24db0e361c2c35ad5d53e8636a8d55470a8450b4a70d2666d9) (k 7 15 0xa495361aba53c6c4a4e1a18a361aa6cb0cb7099a6099232eb26ca93330ffa98e1bdcec5d98264a4ea4c2c136b58d94e1c2aab2e66364e12d4a11f5a685a7c8886194e4fca58226661c6d0b34d534dc6598669ca55110b54a9f116491b5cd5330cd37093323699986a96ca2c29cb953cb5354c938676544e1445965ced6619490cb356b2e12a655c44ff9986cc4456666e14a68649e16b3))
(br 164
(br 74 (br 112 (k 5 7 0x5fa5f3349c284c16189b5aa671b13326d4f3094f4b8e6d3) (k 6 15 0x5a986a797e66b04a7ae48d96685a9e25a87dd5ad6852f33496aab592046f9993328cd32cd4e1cd6124ebf26d4f61b6419f3324f1b669ab11)) (br 92 (k 5 7 0xa34bcbf3344158653af465a7c82a5e4152fa7ac2b3) (k 8 15 0x1ab352f17b052169bafc1d03b5fd54146c9364e1ac93346e5e196a9668858a57e82ab48299a4557e325112b282b855a4d1764ccd353e5e8297e414cd22abf26830481649c3593352f4155a5903a1dc9b1a88aafd4f26905aa88a94b592b2bf2372f414cd569c42fe524bcbf415c22fd926a99a4f9f428e66a9851ccd0645a7649936384d52d55665a1628cbf4bd055991b1b2cd23b2f2fd055e91b42c386b25f99b331a685d3ca74153e89)))
(br 170
(k 6 13 0x9fa4f050d3538d1a549fae55b99a9e4cd4f61850d6f659a695276a1c1456e66ff708e164d64217052d32f6cd442e4c9386b219a5fae72297ce412b2f27d058d99669a1711)
(br 92 (br 200 (k 6 13 0x8dca5692375113f4a93f114e423a954eb6ad0acaa889d6860a5f8a1abe85e1ca9d3e529c8894a62361) (br 206 (k 6 13 0x216b32049f2f422333574de1b288e957d4b5863e8e14fd6a9517988a726c992a3176a1a16bf2526c8b5444b3205c24f97b0513350eb6d0a372f) (br 212 (k 5 6 0x3851119685a7c325468293397acc4152f6194ebd) (br 218 (k 5 10 0x42c9994ecd09d618fa539024f8a71f65288c144cd435997b2f) (br 224 (k 6 10 0xc329c8d92665a7cb094614e619960a25b3350e5eb314332cb097e569971b4ed8625b59545119982bca469b856a95) (br 176 (k 6 14 0x13b43c16b1b4eb42448c361d5d53d0b94aa21bcacb0db288a5488929324d9aca8c33d865da16bf12a5eb3409d70b0cb51f52a4f97b05) (k 6 15 0x10f2dc4497e5689f2cf024897a416e270ca4c95a470b64999968da1664d4432d0b4a9054bd671125f39))))))) (k 7 13 0x1525eb345997b052668da169bafc3044594e51afe9bb64e1ac8cb196a9668b3334bd4460a46cbd4dd7ead14f20abaca9222a99a266a7d64cd6c9052fccd1223e96a5e9aa66ca46950929548a94a48936450c159f6445aa0b59286bf708e1354893662295))))))
(br 159
(br 89
(k 7 12 0x17d4a4c1cde3a325151125d69e56c7676a9b2d110b953d612b53d8885192a8953cad8e88e9591749382a22972970f61d0c4c5298294f5763a29682ab35d172b783f4f9d84ac7494c168641531a995388b4c366625c8bf28eaa2acd297e56d6ec9e6c4c70ebe9599bdac576d7778890fa9854ed655c469a263154767733)
(br 84
(br 141 (br 157 (k 5 12 0xc5c2ae6b0ca4d9324e115a57652b0d254d514989c315) (br 163 (br 169 (k 3 4 0x4f55517994da57d) (k 6 15 0xcb2522b5a9c18aeb2dc326d8b5567aa597e307875f7a6c3129454d92aac2ad311c1a8c575655558639a97b322a88e8c4a50952d8793)) (br 166 (k 6 11 0x5cd4330d77193531939b0c3629595c8bbad6c1e1d375cd099e8b5a875949e920a3c3ddd27426ab11) (br 169 (k 5 12 0x66cc44399265cf41150f2dd5952d6921cc9ae8c9bc95952e1329) (br 172 (k 6 10 0xaaa6e30cf44d986a74546a9c2892d6aa9864db64b593d21d86335964db148790615a4da7a5fe0c45892dfa1f9b618c3b35695f68729) (k 7 15 0x354b92fd61a2a635d4cd090c55b6baa195da29739e90fa484c54661d76960bfc1d754bb4ac3292ab9b0b99875d5165244575b4aab771022b4c5648c35b9554a45697262ac34528aaeaaa4dddd2788d94a4a7b6b)))))) (k 7 15 0x424668b964d6b2ad4661c754754c618a138465b063a2ac518f2b098a6687f3254d1475529b0f9eb2e23432b29ca96668e18a8a29aa55a8cc59974b3363b3b0a34586cc44a3558e11465ad0f9e99a16b5654d9bb0f3d1879e9954f2b706a9c45964767733))
(br 94 (k 7 11 0x5c9368354c54e1294d0c8ea5217256ca5154c6365ad1b5bc871614c63759253059db0c8eccc46d6f18a5cd648ed0cf238445ca4a126461932b93652a668c3264c14c4b582b4c4c52951cf24ecb5439290caa12e5094a91d4a4b9ba99acb) (br 101 (k 5 9 0x8ea2270a2c8eac6a1a22a9d3c445a6a1926a723a5accd2ad5388ccc66a52147434ce3b09) (br 153 (k 4 8 0xab2e62e4a4ae36b51aa650ccd28cab69c451d) (br 105 (k 6 13 0xa1b0511384cd3243151d94a928a91d525c25256354e223159222298c6d63157435cd53d1ad4988b588a2a8ede4132539931b4165298a722adb246c8b2ae235d2524a5619dac6a1aa74f) (br 77 (k 2 2 0xb50e6cd) (br 81 (br 90 (k 2 3 0xb932575) (k 5 15 0x212d4a7638b04ab2dca53342fd326696ed932466a76b92b43195a98a2c5c9aa7d)) (k 4 7 0x22270dcc9d3647093a6cd0c83)))))))))
(br 164
(br 94
(br 95
(k 5 7 0x1fd431362d6a6a1956274b561c6c97966618ff33)
(br 130
(k 6 15 0xada998615aada37515c5a6153515776343ccd30c51ea6d398a86122892e5792765a1025bc2d3133d1b9bc2466ca448a2a174994a895388911a69dd85125c572d9)
(br 102
(k 4 9 0x1158da66699968921264a8484a526ca54b9)
(br 151
(k 6 14 0x2b461cec11ab49368b2cd53a599321353bd87fa134bada869db4c0a64d95b092d6a6515294b49b2b586424b530c9b69c6ccb856c270a17669c24c3a7a7333)
(br 165
(br 74 (k 5 10 0x1596ccc5154746952d2d583292844e9b2b92522d63ae117185abeac92d4de3b09) (br 53 (k 4 8 0x859a6a9a6689099425a64a6a661a66ad1aab9) (br 46 (k 4 7 0x9899270a733b15329966a1c2c5c98b29) (k 8 15 0x10b4a53b32c7350c2961665acd330eec31426297229515354c544875454c5166d92a55a790999a68b1664fa1c599a7a9448c334d5a30e9e170d9b0aa2289094a58270896ab662325094a5423258a5c8945993e458ee2da89315851125c98b6116665a6661d3c449426294c60a125c8b36cab4f23303a269424544cd663ba250e21e62224352c844a1ce24548754d5a5c9041a7312cd451b3159daa61a6a1912798e90f1871b3fe5210e8965d6153e164f))))
(br 67 (k 5 9 0x1773b32cbdac70b21254d43426b31b1664c4cb2e545325399dccc5663783) (br 74 (br 193 (k 4 5 0x5bc974549d96685c9c8aa1333) (br 200 (k 5 8 0x42d1d4ed2922a8ea52892b294d849da3a85a534f1156ca129b) (br 207 (k 4 4 0x2531b25a94c2c3b95b33) (br 214 (k 5 10 0x2c3294b4a3c251512960ac28aa3a98a125c9c359) (k 7 15 0x13656a9f3b42d472f2c3ca4949732d29aa3c25152628aa3a46d43949315c94784945425c3592b2a89c2266b7a2b59b093342e9e116d32ccc34cd5a171a68d9592e5534ee666b0a1b4c73b7b0e1cc8b456c6939531dc8926cad65e364ee67d7276276c3213538d97d4a6162dd1b4ee67c9))))) (k 4 7 0x1ab29475153050922b31))))))))
(br 79
(k 7 14 0x28d27286418c9365461cc7f4d8a350d0929d971b05320ca31ce2245a6e9d85199b1165ccc3c88b20c9b4397f0b24e14655bfd11998e60c9a5a5e1620a8ea66d94e52928482c25112d425c734a86614c9ee1325a6b3)
(br 74
(br 89 (k 7 13 0x1feb0d349d20484a771d13ba78a1ae94e61ca443e6643e17110ab529029784eb4ccf2fcc382a52d914e4ead44e91d4a5a544a7ab09296cae42d5a361d09136d19cda632d0b04dd3d0255a12d34b8bf9970b30d434ee4e44666e1296425314f4bec46669d853aec84c9e16d5) (br 133 (k 5 11 0xcb136459cc5fa1ea5d0c2ec972accb279227f89b32c97c1a868314e93) (k 7 15 0x4589b3995b558aba18c13549926d0644529424ad2d4b935494b65471b24c2dd06a18d9355461164993252c4488b04d5365773313a5696e4a473454ff5854f2b43993b3d608b6b32c19fec15c96a26529385b229427b1b889b25d11b889b29962b0ca3a6ea9a124a6864a4e19d851a2d7b54cff4ee9627a4491656c4666cb)))
(br 69
(br 89 (k 7 12 0x2ec4cc814a576ad10550a747f9564ea943a94aa915a444ad1c531224ea8ab045390b61d2758cc315a98942d34cdc244ad44ed29415536994b21d052fe1661a66d92664f5154752f408a11c4bf1d8b5948a742dfec9) (k 7 15 0xe65ad09a987d27a5f89238b14a12b58668c6356c8327a5a9c2c355915294b5364c951c6c648e15595b28cb727a56cbc8361ccc4d8a9c6d7b4ce5e2b5a326d0e25f335faec9996a266569433d648ff47696709336688a94ac12d4c951b2c4389b24c839e97f0b))
(br 89
(br 106 (k 6 10 0x4ba252720aa9a7a94d2c4c5293057693cec5f512c297e1776b5ed3b56dfe8a8bf27a5f97d28eb3874de23330a61f8cea183d94f4b173051823eafd3d5d8a7d2cbf4f64f0b) (br 100 (k 6 10 0x216d34cc5fd0b9ea5e5163a8aa0442d022ab0aa2ca429d6aa29271b54a51ae499a164555942da6ff) (br 108 (k 5 10 0xb92b429553a78829f4adae8a514d4e84b4c554a5a590e2e60a5fc2c4f61e39b0cac946979c333) (br 92 (k 5 6 0x13a53ad4555542d67a978bb25d0e34d632ee0ae1) (k 7 15 0x9d3a84eab68a2fd422754a21253af30b4ee0abb49c2ed5a8298654a5c2672f2955a98ab29e94229ead82b4c988e20e6949fe8d1452d284fa5693a18699a128d4b4794f488a8531a2889275852b4bfaaa2ac10c3949328882fe16bb58d2730c9dccc9ea6250b4dc2b5)))))
(br 133 (k 5 6 0x43c871274b09e7f94ec1cf4558755f4b7418c6bf) (br 101 (k 6 10 0x9ca534352c9e93d3353b474ff27dec271114b666b5a9e7f91138613530a9cf4a3336361aaa33368663) (br 97 (k 6 13 0x28d2f2fc2629edad3342636a5a869dd4c8da869da2a6311b28d3b978a34bd5a5fa9fa305ba5b473fe7a46d7e46e5e46e978f) (k 7 15 0xa198c531324bcff51d3bbd8b529c99425a33187f364eea30c12e4b784ad75319e4d9cc29d46832a618d932774316a35613538daec1726698a70ad43ea646ac2636ab24c314bf29a862d697a777b2b7531dd462ace643c3ba8c63418add4d7b21e51a7a5fc449c9c33b2129ea7288cbd7733)))))))))
(br 94 (br 184 (k 7 15 0x2c28aab430db2b9314848b9364a9a593346eb246e5e5fcc463d0b98a0a64d541791e487a5bfca5a372f2fd470a9384b52e6970b98aa24c551828989735d2f2a3b0d4f2d65228e99d841b34b4aa0b3125ac8ac298ae61353) (br 189 (k 4 6 0xb0aa30918aaaac3394543865a2c25ccb61353) (br 194 (br 98 (k 5 12 0x48d7452d5998a0a948ac97f31414814a551aeb65390bf4bebaa1216c9) (k 7 15 0xa9426526ca736114f12abc94782ab652a6a8b535546a8acb4d2758c69c6cbcccca599a8eb2b0b6089bac27fa533b29a94a9f0b6c92f2965faeb29356121163f9fe4b859d7d974b30c61cec60a0a26da332e9661a77630c35d889254cd2f27fc16124a542709b2d30b732e1661c9c3652961ad6ae841a24ad256131b2125fccea731)) (br 199 (k 7 13 0x52cbf98a4ea388349e6e9cc2cc3296acb4c26e659727320cc398a2b1b212a8a734314f1095754fb6ab652a6869cdd4353ec2628c353cb93165aaa9092ccad0cbb1b0625e965fc2cc3084ad72a6a98aa2c6e6353) (br 169 (k 7 15 0x30485d85511612fd86ae97d58ed69991b19661936b9d2c4eedea5a372f2fdfea38cd179a697e995754f2d6173113b34d272e6630525a15a65d2c96a5497b6a4aad4d533451e166194769c16630916e6482876184932618e2bca55452f30556840e455138461d85722ddb33555951d05988c353d8b29) (k 6 10 0x1ab293253914545539b0ab4a889fb0af250ae494b155511655976659861534d15329354baa2a6ad65824a5371a661ced3317f0b6c8d332c9f1a6b35c9452149565465b561331)))))) (k 8 15 0x69a76a1ca494a128892944882a5f1125f295669e53d5196929297094cd11b0ae424d432776d384c9366524bd2925f114168a2c3291525870ae132499b665aad12d4161288d5469a8687a2297a762ecd343e1642d3b5bc9dd8c2de1661a770f02eebecb5ae229dcceee414b7a1f29544499771112e44926c9045c14b7445a69d85dc4666d9222d52a296adeb1a96e1c28e11b264c2485ca499a8685c469a354a5a66e167cf4a7a664b9a661870bfd1141545095a5a4ea2c2c9314b17f27859869da667521261a66ad60893c2c264a94a57667b856a2d4c312a32a8a8296ac15c888a12a5ccd3b17693c2daa2965fad6a7c2d094ccc34edb331))))))))
  · exact (br 149
(br 92
(br 144
(k 6 13 0x1566984abfcaf1dd765393f3fd4754d0229c9d4fc6d3b49c69927bc8b5ca859d5cbb34c9f5395767d670af23eeeb1a4ed09935f2fcff99c2c28e9da94b8a529da8ea5b070a16ad5386d303)
(br 136
(br 187 (k 6 13 0xa9364a7039a561ea1aec7b24c5a8bb5acb5548f70b10f4fe665a986cb34c509332d6be2d595575332ec93364c3879feb321e659665d95e6988f29caf8dc5c9f) (br 159 (k 4 8 0x85584c1abeb5c0c25ccd4995665966ff1fee1) (br 96 (k 5 8 0x574863794d56cb363133576c73526a29b632ce2c1870327cb36871b6d) (br 173 (br 154 (k 2 3 0x99d8d17) (k 6 15 0xc32d4a8abaff58c87a360c622cccc3266dac092fb1a14598c3b0ac62d2162d49930d3381966430a953ad62ccd39993261964618ff5992a6f1032a6da46dfeb1e342bcbb336db17)) (k 6 13 0x2549f2a4b534c364e13352a2ed0f2bd522accb4fd344f89527e9a9704cd754b70b5f10a6aabc9f4bc64e86da3646cc0cbbb18971e5feb3)))))
(br 141 (k 6 10 0x13553461c1430d5d45d423022cb14d9408cb40c9f45d83295444bd8655854956c34cdb214a50aa5035db84c9) (br 135 (k 6 12 0x4154d0b545d4234f5d2d4c345cb340854a9ccb30cb50c3a5ac2a2c5d83290b3a6d444fee2528b340e0aa68c23370245c7fca6c2a8ce42bc8924d66c9) (k 7 15 0x5db842ee64aa35f5997e4fce434d4e193575aca434c69abef6a587f182a1abc8f286bf57e671715f5993e4e54952e2f054fcff14ecaad65aa67030cb276bb133b0c2dc26c93345d4d9ca062b650a729dc5e0b27)))))
(br 112
(br 86
(k 6 12 0x2cd3f1a634e962fd5b99a771727eb09ff031972709f8fec334d034ea66529b21a72f1fc54bfcbf5dc6c27cbf3fd664a58515377608c932cff2feb70b)
(br 74
(br 133 (k 5 14 0x53d7c7f116af27ec219c7b50c8f378ababd33bbb04ab2d499afc93b2c9b) (br 138 (k 6 15 0x46d3b5e428e52a22a6aa481b0e2423d7954964659a46093a54a242949ab06c2d926aaeda444d4521) (k 5 9 0x18261c0c4bda69995f171666a997270ff81c841964fb04b52bd3a99854b0cd32bca5305b31b)))
(br 80
(k 8 15 0x42ca945c85a2e82a2a888a922e93acd151b6b656d4d1b53f4578e4d29a9f9054450b2a517ad8a488961505114a6b626a54a2f5b14e444a5418da0a88a2e2ecd5324bf85861a6669c6d1142d17ad91b10f03414a2a371549d1742f8e4fd0b49d0545cb0c5511c897c4f95624d3f2ad5224d332ee061a70b4451759cdc534a54fe36939fe81852a7f1b82854aa2bb4a6222fcc934e174928a949fe2be3f9febb326168ba9c8b92746c8b1fd5269976cb)
(br 50
(k 7 15 0x17e6497c2956ca732c9087954a746d08b549d453932a8a528d15260932d52828b92162d29152d69029ad8490a8294a2e8922a6aa0b79252448a920535b0f1c44b7237b829a82baa5ad20535b0ed42a5ad20535b0af2a0a5245643912f8bcad53345d419b890c0d054544f9ff0b45d4e34c8ba4282a235f1fc6f27d3f3fd967d)
(br 44
(k 6 11 0x2ecc92fcbe53a94c10ff4bd765f93252582d518220485bfd1b528aa3266a16e5fa960a305aa136bb5a873204d546e2a7d)
(br 38
(k 6 10 0x1354146d1d45b91a4bd765f88160932d520a8a9554fd354555216e9d235aa4547b5a9922aa75355152d5827d)
(br 32
(br 62 (k 5 10 0x12719653a6e9490347d7c6f24f3f0d988a168dbfd2f) (br 106 (k 1 1 0xc1) (k 6 15 0x29d765b99664a9555454075351dc815289d4c983050611e54a54932649144d50311477196a9529742cccb52982551b4751023b992609528d)))
(br 26
(k 7 12 0x2a52922e2acc34d49b5489b8193e2915222f5f4ceb64cd5f9b91753d84182a524a6a1a5aa354ea4456e9da0b4907fcde66236699669dcde2e5a54da09335044e99317b694145eb62ecb71aac13254e57d3f3fd9689)
(br 20
(br 62 (k 5 11 0x5a9a66c9926094a8b14b1722a448da60855997334ed4aa91862ecc3afa7e2edff0316a5597e9f) (k 5 15 0x10b32e66a19a681a955514b1514a5f9830514a609546d1d42ad528d15f4bd765f982d5))
(br 14 (k 7 12 0x3ca95291a4d5324b522a3caa4c114a648d560824a94c13256a54d248aa0a6a8b345c5aa7c5aaa66e35454a7f37538b52a693791aa5f9826493350459c5e6e6056954529506b6354a52a4af2fcc1326922a47516e64a94d55382e8f2a93248a93e82b059689) (br 8 (br 101 (k 3 4 0x13a6097505) (k 7 15 0x4c9ad611745498264a250508a9aa42318a536917193332d50254cdc54ad29495f15ca9b0845a2e5f1b4a944d6cb5a8299a2e25e2e97ea50bb324bf529145522f85152d522335414b5514bf490b73254a5a9564f9523b)) (br 68 (k 7 15 0x2ec99274d534cbf304c9111545219994da08bb2ce2f3722e265414cd172fd6c42c2f9a71b445175282fcc92fa948a2a8c9c29119a8bb1cc8b2a4c16aa0b4915f8590b325fe8ba9c4f911486be9f89d325fecb) (br 176 (k 5 9 0x9d35529324d91926927e5fb047918257c9f8a8f23657ea9) (br 164 (k 6 15 0xbf17c27e7f97e3693a2e82a747f24cc69370b3642dcc9528f660a7e3b09b85a2ea714a2aa6a6a8a51a60acb) (k 5 9 0x115414d513e8b9523049d34d673713a6aa521d8513a917912526aa9c54982949aacb)))))))))))))))
(br 108
(br 138
(k 6 11 0x8120a409937130458c97a8f6d8dc449ab126091788cdcb8da4b8a9a4dc61a2e87ddcd2a0b6d88d854528b39)
(br 136
(br 127 (k 6 15 0x8b3255a3b9025498a4f85d6449f4aa9426533ad98a5f992892b664a5c5f9922949b29c9f2a4fa9b8a9334bf4a8a74dd8b4d0951ecb72a5768784592abb8d93777206619564498a4aa6f3f) (br 187 (k 5 7 0x13334c5793e699869fc6c5688f46c892f92923d2b0f) (br 159 (k 0 0 0x0) (k 6 15 0x4dcc8830cfaa5324a9334c520a3ca56db4d25c5292a56accc6a6ac16bc1a681c6c8daad534a4b2a0aaeaeb61b68819a71b2ad29ca9414149bd8f035b))))
(br 139 (br 96 (k 3 7 0x6494a94a93774ed27) (k 6 15 0xa1926504c96989561a72a8a94b5a6e5aeeeb3149529929aae294aa3851929a93ba0aa294d6c29699b02a51a50532682949374a67293a764a44dd4b412884adb6a34d)) (br 147 (k 3 7 0x534a530cc18dd0539) (br 130 (k 6 11 0x5ad615745ae368128e97a6e2ecd32dcc129a60b0d032ce1f411032ed1b27f0e5a682aeca430dff39) (k 7 15 0xbbd044a89acce92ad95ba8a73532829ad84ae8c16292a9aca426f495de6aa3863d4a5b9934d56cb5ab669cbd3751c4a93e53a6f77a094194c6c2944d2aca96192a254a95d8c94d4a6a6b5114e4ceb6b484addd2f3269b418d94194bfcb294d56e829a8c1575419488d4d6c24d430f0f295063703))))))
(br 100
(br 98
(br 101 (k 5 9 0x24c7308f24d4a8aaa44a61e90a2a88a369734c49c874ed2eb68d23da2ab5) (br 155 (k 3 3 0x42c8db4cdb) (k 6 15 0xc334c45ca961926859b6187a96f46da954527ca12b52e12e449f5815a9534cc93579a7491428aa4288949859a76d0a5a1a664991727da621e8aaa4d345d8616a97c6db6a7)))
(br 62
(br 133 (k 7 15 0x698af5ed0f34d2f7721e14e26a929bd5d6b50d5e93937515a6b310f598b349b06485a6a1ac76915d606eed0ae26a97788ad219a93b564255d0f94a82695655c5412bb212cb29b093b9ab0459a4ec1ac6a99a75b) (k 7 15 0x17eafa8b335ec69d2c32cd34e93b514d553c3c284818bce424c1ed2f2dd4e49accc30bacb87ca42d54e6693aff49c132a6a2e28d2586a186daaac353a666989b0e6a734d121cd5350c5a8a2c394c6c4fd4e65a6f2127214b3f4bd0f45d6d059aa56a66bfd4e43d2711))
(br 68 (k 6 10 0x1973324d4323665e545393649a36658c1274b529288a431520e04445aa8a93649996182d516db446d5e6993aa5216939fe87a428aa36cd) (br 50 (k 5 8 0x56cb332c6094a9fa9c529669fa4c9d4543f8a5354cd539114862a4988ae056d5153aa1) (br 44 (k 6 11 0x5ee8a75237152d45299b355947fc4452d04a296b2918269a2a3fa5222e9491745104694e945454d52944d4989d354a53354ea1) (br 38 (k 5 7 0xd51d4d2a10d215e6950e541d542412168a93669a36cd) (br 32 (k 6 11 0x515373fd2745d1b28b294e446e9315302368ae7f967110a0a43813aa8a8a89cd15aa2bcd35299aa1) (br 26 (k 6 10 0x145294cb11753a5285a2a4ed243054e8a93a2911153a52204c18593b6108d294cd53a2a34d2606ad25514a517a28b53aa1) (k 8 15 0xa0cdca714acb115c085a305514568a1a68f46cff5291546d9b4919aa29514546db3692514ff52e4485aa29ca527fa2e8d8a52cd3f88d845793669a2a26d1b36cfe948cd34d2628a2d0ea694e81d485a28b5151a4a56586907516ac2a8a728ad14a53354ea11154793a9496a4d6a242e829c91b4a4ff8891b45d11146c20512e6094a8a9415866e658699b67f4a49328a9d32d42110ea949261a53a3354e10e9d214a565874529824467e4fcc14e9494462a4552914a66a9c3045a34a754229)))))))))
(br 96
(br 136 (k 7 14 0x2a66ad24294692855244af24dcd5a4ddd291770b4f24c952264a9524b22c7495e66a4d51794b346363615554b12bc9131bbb852aa5796a9795dccd45e53a913fa4a6e113b564494d2537bb84c952a56a4a4b34b24a4a4af294b3446e92a59ae2c14357896aaebb87c6eee5e589a995d94e04a49158da6e22b8966499266a0d2579c698d30d5d9495f2fd8f43c87b55294dc4f95e4a61eaec6eef6d) (br 144 (k 6 13 0x355614a6bf7715f4edaa574b594a9b5751c57d8b52e52abac25066ea39619dc0c9badab0a97272eeb6c6d15) (br 138 (k 0 0 0x0) (br 168 (k 3 4 0x4bd0f42d17) (br 164 (k 6 13 0xa1234c32d4b1a7703574aea8b0b05ad2d45bbc5c19aa5aa6afd8e1e9d91b9390f818a3e34d2acabad85294d61649d5356e2e34cb1aa619b6394c3d475aeef41) (k 7 15 0x15234a76b2a05352b753276b1966d5286adac6538bb32cd39ba8e1795dd8cc334e5f1b0694c8f244c146aa37031962eccb316372719134f5b2a6cb4deee236cb93c5c2a579b0a6a5e535a9c2c2bf5daba8a177636db795063651d5f4fd374ee064d5451024a9534130e9aad45a996c319aa298db6de61e29632cd354d5b87a3663c81a2dde2f29))))))
(br 136 (br 106 (k 6 9 0x14ac2a7eaa8d28ab1454a522d4ab2dcaf539262aca962a84ca9fe18a5bd6cb3615151568ba955289) (br 90 (k 5 7 0x972246926e4aa92990893fcd2a112e40e2a5288129542242a4a84c50f64da5532cd) (k 8 15 0x9524a949b873391155da726912e61a2f291814b8a234a7e142aa9a47d8a92d52414db1d85969bab74152aa49491529552811029099628252cdc52b2d524aa245d8bda547722d4a9f8ff4b8a554a64528a2468ff1449ca95422340dd21a4b92ccaf29497758cff9ca84d214a53aa579a08b2ab4a13c852a2aa91e5394a5021765594e5f8bb2fc9329d4aa11d442ca752ab4295362c90a952b69f8a24bb1532cd))) (k 7 10 0x4492653c3d0314f1b45c4a885a04994b881225719f8da8bb142d51750a82d52168196a1378db168227244b14b5a694d4fc8da06c5948bb25c7fa3681b342958aa918ab54c8951965253781a369fa2aa1265ab21)))))))
(br 129
(br 144 (k 7 12 0x13b2da9de34b9141b1a773531f4b28e8ba76336ca70a6a28f4b63454b1294cd5822ca9ab04aab84cd44e1416e9d276a724cbb709424d49aa97a160acc295823066a306ca336525c8a5936a724c52aaa9a9825a972bb7085caedaa14b654a58b6914160b120a560a2379625699a85d9825ae25694e5c2272a1304a96a9174ed8b15) (br 138 (k 6 12 0x44c4453d3b5b58262d25895a49a94a45d4f312c18896a445aa62aa4a7aba99ad253d6346d3ba0b646aa8f3915d4cd6e364d52a49d5d9515854b1b254cd47d609695aa72e1) (br 141 (k 7 10 0x14d4fc9689b5867eb1ad431ac1ac985a28bf5fd77170ae94da4e3482d848bcd5822ed9b4116a4d8b55053a2d260941a6917addbc5f2bd76e128e334c526abf34cbb8b8acc5d3551d4d4ed4e2ecb7b049f2fe82d9) (br 136 (k 6 9 0xe1354c12b2a69666098b9f94553d3f31a4da8c5fa9fa7adc5d3527ea68ad9ec89534b33056a4e62f29) (br 147 (k 3 5 0x305412e5392c2e1) (k 6 15 0x4e5691594ed835d5045354a5466ab2951586b226abb2d55926ab0a96c12caacda4a8ab35b2ff3f708a15a53f5367256d692a4d9536824e49cdb55994c5c69db25ca7270ccc565c2386532d))))))
(br 133
(k 8 15 0xcf34d4dabca4a694fa59a652c678e14eed37328284e0cacb0aa6cce4e888a0993338a867edd7f282b5aba84a0cbdacf338dd24c7883b5926166cf57caf0fcafb7e6715e4f97e679568f32e6629ebf93e57deda623e9632cab0bb708c984a0c849c2a0ccc4fb1e57b4e371725288976bda2e15bae96b2904a96667dcd8266c2460993419382cee729a5864c2464d05118d860c251518329444b9325a62bb57a9cd493a2a45d1ba0941a8a724b4a6c6e225356956d4b49e52db)
(br 127
(k 5 9 0x1a64d6965366628262b25b7154b52913f4852da5a6709018b3f6dc54454b36dc866711)
(br 147
(k 6 12 0x58d6b415655344872ab5a0b3b064cee4282b6c324e130682aca9a849632129f0cf56cbb609aa64a2e6a9f8c1d05b71b196909b733)
(br 151
(k 7 14 0x17b69b573b56cdb09b42546e1b66336bfc255915636467956a945909b3d8dd308b59ec7c308bb1eccacb4e6a2bcad965bd8c94d8c6a311131aec576fecddcc51ae7c3149554b5ab2addcd47b30c9b4a2a60a9ad38b963445b71b)
(br 153
(br 139
(br 109 (k 6 12 0xb699a5372ac09152ce8b11565512de2aac93555e5fd04324d557ade5fce42df775662215e5fdde82c128269d1bbbb0321) (br 101 (k 6 10 0x2ec518e68f2cc1064fe78bb28d67b7b3c126d328ede9f212429bfc1ae627f56bd870e2d7b6aeef3f166455772cd3e5ed73356bdddca98fe7f9f13e1cc8b479775f) (br 71 (k 3 4 0x5bcab33cbf) (br 141 (br 105 (k 4 6 0xbbb5e9f2bcdbb1aaacfca094a95) (br 93 (k 4 7 0xc1454c6af2de7f2d622eeeadb3cbf) (k 6 15 0x6714a6b1aa5356c274a70dc6718d5e3047e454fe544cd6797e1acbbab3734f8ab0ff7354a8c6097e424bf55a0c3f95e324a72559e5f9615058d5dd21425568b))) (br 211 (k 4 10 0xd7dec7f73d765599ca333c9f) (k 7 15 0x1d5665186bd8b59abc7f2fece668af19c9fb4d176b1465f99f4b146b795e33d6c519aaab0fe5797eaf8cdd6d831833fb3cbf518578feaf9176b33aec45a96534adaceaf1fccf0ff5f0cd67abecfa8d77bb))))))
(k 6 11 0xbb595590d3b5b06bb977b2cfcd0a2b4113ebd9774267f4d574bb85167e5fb149fa9cbb88b6c2c777a0a7f21))
(br 141
(br 105
(k 6 12 0x15629e9a9dcd46c8c1ddc7b5d88153936364c95a464c554d578810813fa9cab2f866c44e19f8d918a6c90c5796a629fca08c1888c56ca12a74fc5c5791e2953e27d824467f21)
(br 177
(br 109 (k 4 7 0x22ab4983314bb60d04bbad3211415ae2b11) (br 144 (k 5 8 0xc2d1d354ed415dc5da9684da426cbb31946db8cb334a3e2ef6cf) (br 79 (k 6 15 0x2bc7320c3656f2e6cf9aa8c67a2aab28284b2c364c9314c1a09323056ad8b2a84e64b5b2a84e14cf99e4ed6bbfdec84d9c70a135d) (k 6 11 0x165565474ed794245f8cf56f6f3515284e142a4431524db5e6367b3e5f96bbfdec26b0945d74575099aa7767))))
(br 65
(k 6 13 0x4fd5290b14e1334849c29d27e9ab649fa6a8b972849c290aac2e53a669174fd8acb0b7c5c8bd9d21c1aec307416099290b6c15f171f499b78e6429354fcc16c917575418a9172a4db53976a3)
(br 49
(k 6 11 0x4daa4d91928b30462982cb15290aecdb2de2791e579726a8c0b2aa2b249aa7ee18a8a0b05214245a8fae122e9aa4254916c967864973172649ad05096c91722e90ae6cf36d76a3)
(br 41
(k 6 14 0x54c5c3f97e57d9c18254a8c7b26ccb8bdcc88911b2ab2a6a0a9acfc2bc7f51ca733d46b3aba304d99f8cf2ee6a8b064a24c127e9a98323b3c238ca3ec55469f18252a7e67c84325465d94edb)
(br 33
(k 6 12 0x19e5fc5c8b59c9f2b282a9a4fcfc9f97667c84aea1250509576fe9f8c1a765dd3bcda8cab26e2e66cbb3164214957737174ff8a1822c97262c5c5dd469fc6dccdb)
(br 185 (br 25 (k 6 11 0xdbaba8b27d6704726d7f51c5c9a945dbcfc9f98b2136c4266a36ea38b9b7c51464a8a34f8d52ecc5909b78d) (br 17 (k 6 13 0x2bcbf0fecf51c5c524bf33d464f0a38bcfd2107f19c9615aa414f172a521285468b0c93162e908559cd529b116bb18a5d94edb) (br 9 (k 6 12 0x4f27c4aa2c33cc139aa427cb9302a6edd46324e1284c54d8cf22c9f65c5c6369a4aa6b3f277210e6db1b74ee6a29ab3a8e2e6df143062e909b632e7f7f) (k 7 15 0x2f67093e9f9169dcd40d99db3c9f2765dd3f65736bf9fcbb951acb36b58cf30677b32da5bc7b9dded46142c91cd362e47355c5c33c9f4fc9fdfc962fe459776b22eb3a7f8322e9aaac12d46459565de6ce6a90a332d8252a7f2118a4e8d65d94edb)))) (br 109 (k 3 4 0x2429d29cbb) (br 144 (k 4 5 0x29cbb192708e14ab3d3f) (br 159 (k 3 6 0x11756488d954d4149f) (k 6 15 0x17b27c2fcc13246a99260a2a6563555284b9c084599a6b15f5b26cfa19288aaa6b597362decf27d971707f5ee2f67)))))))))))
(br 109 (k 5 10 0x22260aa3835cc57a236f5ecbb05393c8f519665dd2c28e973b) (br 157 (k 5 8 0x5af5e5656b486dea9aec2b2a8b648ab84acd06ded30ce2ec6cb4ede28cbb54d9f4b) (k 6 15 0x9f33d2624d6b20ab5921b2a538319e4d53fb35188b598cfa98a32136b08b24d9624d46b5a8a9f17c4d5293254d5197765ad6c5cfc279836cd9f4fd3da74b2bc34cbf54e96bb146599775b)))))))))))
  · exact (br 149
(br 92
(br 144 (k 7 12 0x25ea5aed33165628a7e4cb755e8e1865ab05572cd93948abca4ab96f4799c0c54d3f58eca948bcacab0c758b6068e51d374fe671b0c340d8a40e67271a65796a57d4e153aba8e5babcbf3fe6669cb755c81c169f0b) (br 151 (k 5 10 0x2a6afde55d94ab70f2971d09329da643d769a95156c5db04d3a5c5c2d6a656d47619a71b) (br 130 (k 6 12 0x45d4742d0f4b450a971d0bd0fa4a97a65ace1e8da172909d2d6b6c18d9b29454b616a3b8429cb51a6b1d3e160b354e1eb1c2d835962f3916353eb6a395b2ce5311) (br 165 (k 6 10 0x15f5da67171b2abc0c9aa67272529f9ff1b2662c68dd14bcabb7527e60b1464ad4abcd6530f1335a62e7fa0739) (br 95 (k 5 8 0x2368eaed0b0ab8b9fe8593e931b2948c242e665a8e7031176c926c3) (k 6 15 0x10f40d0b112628b33781756a3eb16c31151430e528d97b353652d0c52d61e8b8d545c991fca72d445c81265425ab16225de8a544b52068da2e5aca66a22f298e91b40d1d6c99245e72cd))))))
(br 98
(br 136
(br 151 (k 4 6 0x5453f0d343ed36d4754f) (br 130 (k 6 12 0x24425ca548925390915d9a65912252984adb2e45706bca8e949a4579a67127eb48b534e2a4b94a8116a69a245d94f4b8a24494a99) (br 102 (br 90 (k 2 3 0xa11ec97) (br 160 (k 4 7 0x2947b304bb8864d94a290e469) (k 6 15 0x264a906d952a753c8b45cd21828a9a4c21c87f9654a4085292edc90d77206699649b4ca841b4a545542290ff4c953a794f69))) (k 8 15 0x2d4a91a491294619bc5ad84489024ca6c4777254c5dbfd1ba684f559a95b652586bf210993e8a1528c3264c1112609924c9f4550a250992a51871d909746087fd346996f5f4a4ab909aca08cb37936b092742cff40c2956150a82aa96a9590850a94304afb68aa284c95293f8ec84ba23685926c1324d7830de4d91b4fcff9091bc1a1c998fe46c868a8a55d894a2e1640ca54d8f64995661afc48912288f64b9760ff49e6649ea582454c12a84556a913244baa4c13e9694548aaa449e9eb58faa092745666c1b6a3adb))))
(br 148 (k 6 11 0x11d15581244cd2546697e46e4245eea97aa4908d6439b65fa5ec9151268e24ab646da36699764ccb581b043354b4be1e9092f5154756e36828b2b054d3262f53) (br 96 (k 5 11 0x8ba36db5d54b3544cb42c4902193a9c2e8225b0b46dab2129e8590b9390ba0c75454548ea2ad9) (br 144 (br 100 (k 5 9 0x40cff5453354c5a68eb1aa299aa71b266a0c2d15) (br 76 (k 4 9 0x2ca6a90b54da4a9ddca995393d353f1ec89) (br 72 (k 3 3 0x1dd2723753) (k 6 15 0x57a94cd2a7890c29996a515040a2a0da57723693d350b8e97a9f8b4a5aa5369378a851295aaa9141206a942d51b49059fa2a29541308bd3554193aa68123a17b6d474cd2954289)))) (k 7 13 0x1853a9752d152071d34caf21657a2a8eafd2f282a890366a5e5f9710ef4128238ae2b0da485ab7538289720abb49cbf52d5196864a0aa12457116982b12a6d862ad90db1b54b6492f364898ea2aa92cac49534de0a2469a2c6db45d4d4ed4b4bd9339)))))
(br 74
(br 108 (br 147 (k 3 5 0x22e46e9666cd52d) (k 6 15 0x11743d0b20aa68313355fc54992f49f92f05a285f1ec9725296b04fa0fe6995ea1544813054a45d1b40d9a70a3442e6a46e8a4165a534a2dc62b6925e19a97cd52d879fe82a2e64cbb2a5832fe1753)) (br 112 (k 5 10 0x43d1b46aa688ca52717f331416096a5e9962c9368297f0b) (br 94 (k 5 7 0x14742c99a2b210c330e5ba168d21e90a168bd4d8329) (br 96 (k 7 14 0x11d266b4a0693a3690a3a5391da391d4d61741454499124ea6a296a2a5e66c3d0345d1b0b5a599a97c750b46899912a796b0f4850b12717a9ca41fe6accd7653a8e354aedd4b5858d51448d2d6524a62a4cc409fe225ab0b10244c545f6db293787507d2451d3ac2cbb123510df1500875295851843ca82895446466e50c54b2059669b6ba9d49bc545299a8aaeaa9225294be6b11) (k 6 15 0x9db34949276ac842eca54fd2254822a268c2a8aec2062a4ba9b299a8b2a112653aa499a529966c44ad2224693254912b5)))))
(br 86
(br 108 (k 6 10 0x45c81a2e879a71b21622dfe8188f8ba3611b29474c92f62abf23a96a2a40d7e7921e8ba372f09f52992cd) (k 8 15 0x1152d4b31172ce527fa0693a368ea8e1b6a5a045fd4466a862a15e4bb6e16c917643e664753521e1622f1b8a8db1ac79334bf4bc5a94b3362a9aa8bc10f246d7e2d65e8d0abb6c793352f878bf85a2f5394b048e922b69552d491c1b225292997860a9c3aa0a5aca45292e1d582bb093508ea32c935488160c559a5b4a52367fb352f64c442353554e529988f3fcab46cc35f8599fe94aec699669d29d47978225028b94a59aec81ab659c2e0ae1))
(br 62
(br 80
(k 7 15 0x176998bb26a8d2062b114844446697f299aa8a3fc85932733a81257e66ca5218a94a152754eb044f9021a45d1d4a560ad424e22224a7a3a16127112365224d1b36d0b29d82d50a799890ccd3a29c7f24c9d5148897e66cd44eb56520f6af2752134cbf85b245f92934d4797854eb6bb42e0ae10af27cb316646ade0a28b1d4e459a7f0507794c557e0d3a5b47179799ad9)
(br 108 (k 4 9 0x5d9225f8814c99b0514a2fc9d2ce0b1d4e515) (br 100 (k 5 8 0x1aa539034eccc2355e6687b2dc8f5a9119a9ab2913a53d614a4ff9097f0b) (br 102 (k 3 5 0x22a4a51590b0539) (br 106 (k 4 9 0x16e479224e94ec12949914a48982e1) (br 90 (k 3 4 0x4a5111a48d) (br 82 (k 3 5 0xadaed3342cbf) (br 130 (k 0 0 0x0) (k 6 15 0x10b5351d90a2294b2252cdb46a5a4cd4742ca74a66a46d474ceaa1b729485558ab042aa528aa7446a5a4ceaa99)))))))))
(br 56
(k 7 14 0x11d17a828a56a99a8ac848ace42f4eea99535a89342d5329daa46ca4152a72acbf24c6166abb66c4452cbf99a52334bf8a8a936cd385b244a54797a0ae10aa8a88d828f20d4554159ad928e859331aa8dc550b64a7209d609dc6493a6ad4cc0a365242d322d4c1334a54e55223a8aaf48ab0499909294cc60afd2f48505708bd274794bd05335b214ab52a46d94a979a6c93862289)
(br 44
(br 80 (br 182 (k 5 8 0xbba0b294846aa8a8ada490c9c3796a61932414d5149dc4bdaa828d51fd9b11) (br 194 (br 38 (k 4 5 0x46c546697b051c266b54b5) (k 7 15 0x1926aa2c4eb0c612d424cde99916618d9ae8c25a860aec93364a63b22a599864993a27576335b21fcd524c9d19ad91d8142ec93274d917669a240b371b6909768299acb1154e521d88a5888bd414c25aa9c5a8c24e4d91c26ac454e1d)) (k 6 12 0x414cd19a5aa0a529aa2922a52a7e36d0565cdc6aa22a72226c8f22f4d597a42828d56696a415c23520a6a9293562a384c1a28b5415151a86aa5246a0b1d3645ab3446a4545296bb90e82b873a4d))) (k 7 15 0x7b42cdb34c9312d5d9b6499a65a97c889c29099a82b2c96952499aa88a9ca7ad6a090b8ba665a8a9444e1484cd415963049124d2d354a93844b23511538d4234bd8e99a4452235521415c24d15164a722d299b264232582415b2708d530623851614b541649229c88ab26422d5853551560866a9515415b2415c225e82b56236d))
(br 38
(k 7 15 0x918aa16c92da16a776092230532a991b294e45a97a66c8460b225a99a9ca4248aa45fa5e8291a66b64649225ac443557e4d4d597a423560ae11aa20a6aa2abd909215a92966a7216a55976cd236222d449e428aa523546d2d622432426da8a66a2b770d21aa696da5e4563aa29bc5da2b4b608550945fa43151d4b6b54cd64849afc94a8f2f217057082049f2dcc382a346d192cd1d5b2a1)
(br 32
(br 170 (k 6 10 0x182bb4cc70a0b0b19290a231519ad9029a3ab64161652d35998551b475335b2052c9484d94462a4cc6ac2c90a2315364be2f475334b5354709528d4454e89) (br 26 (k 7 15 0x6119a8b1bc54ad442e2e5aa67850b34ccd38b8cd499526a896304a93870a46a22a7116308de2a56a22cb54cccdc281464952889c2ba9159099a82b2cae8cd52e6634cab8b8c9364e1618d5a096a22a6ac84792163fa52db38505335965055d2d44ce2e5ae14afa7e7fb2e6e1b2609c290da45aaa493354668ea5a9c26ac4470a354ea1) (br 80 (br 14 (br 83 (k 4 7 0x2078524ca9354368ea5a9026d9ab11) (br 101 (k 3 5 0x16a8b2f43fb6ca9) (k 6 15 0x6ca949d2f4b535488992709b2668c18b88b36cbd5f9526a8a52a4d92f4cd3556519a734e4b5384762f4db45c5eafcd52a45e99a5a9aa708ec0b9d1822950bb4a2a9f90334d122672754f0b37))) (k 5 10 0x8296b0b2752919a6a96b1519a5aaec6693ad90d952a6a82a2a6a96b371aa669c2cb)) (k 7 13 0x70a352754d111328b8a95a97c889c290a0a66b2c88aa6b48669cc96ccc6a9763dc0c96b4c521d464a94cd3542a62a5dad4be1e57548505335964b4a93551153905266a5334d52d48299acb222a7c28648f2a545505354b532c88a9c505b24caa294a4254982708d588e776a1d))))
(br 26
(br 68 (br 83 (k 5 10 0x18270aab1724ca928e85a2a6cda4499a64b15270a347098311) (k 7 15 0x85a2d33282999bc85a671719254982b51b299a2a6a51d295b63ca5e45642828a96684399a97a5ac9485112a4978f28299ad93876a266bb42c8895715366aa4ccb545c6d8b54b1bc82d4c8ada4909b327446da2910e13e49b05112a5b6236b545642829212ed393059acb)) (k 7 15 0xc14e51109d6ac852f4146a93a30976b52429ca0abd25290b344ea2a85b243ca0a66b64e116a8a99a42d92608d5889c2335b35514a6c9c28297a36d2f415aa3659a2ed6a45466c454f6d0bb275822ed9a5e9c24a50b6485b967053349d6c9174ccb52668b96a5f9b90b27454aed9632521364e10816a94a36c446a97a949c26ca354f85))
(br 20 (k 8 13 0x53b34e13647099a6714a368f660c5c3662a3d98252afca914ed51925496a6a99a5d91560a2270905335b355115b48c293a2218273a98a5364e133666334b5324c11ec66aee0619d174b5a62229ca42bb2433342c90a2255c548299ad9aa8cd1c266d4ca519b3319a529c30325ad30cd4bd9290952335b2889c355daa24274d999a8e3fa165d915b48d99386aca505a9875356222d45d9669790c549b22d1b6699bd4b23a82a7290a2b6911794a0a90d4c6499a9ca426cc9c4bd056ac45136d) (br 14 (br 68 (k 7 15 0x4fc8aa17692672754c52c4442ed225aa693a226b2ba8ba66294cd5a9051b475192a519297a0ad53342acd38a976b5ce86f184992d4324cd30516574de4c8c25ae776a5dc4316e5f9bd4b22f6122e5aa2b691269992c82d4c6cc9d11b68e1324d9446aa5f0b5908c13c864ad46f185b68299acb16a24cd340ed235622a7) (k 7 13 0x10b2ec499765321699a52498c15d9454e9c2182a5275b214a931c2bb1c29d19a4eb670a40cc34ccd322b691a6b492c609b32723690a2e82d4c3a9ab11b68cd2d4d530511384d9aa8ec1ee2e384d9b48a51d4b538460b5622a7)) (br 182 (br 83 (k 4 6 0x147365150368921c90d9b11) (k 7 15 0x8aa4cbb4cd4742c99a8e85f5c8ea428ada46cc9c514d594a0b531828a992669ab112663fa8e4862a6c9175d8bf85915b4842cbf6096729486a63664e354c3888148a90b93aa6334d588cdc8593a41576cb27290a2a4ee4ea9a222ed0b40cd31328b96a8ada449a664b20a326168bd4c6cc9c549ab112f92132466b04e14459689)) (br 206 (k 8 12 0x70aec82c2c8299ad94548aa7f3720a66b2c6c8e1b48e146a22a728e85a66275412830b2d5174cc82a23152f9053359620b692351153a244861694a2a5d8e14e9b22ec90a0b0b13a66b6515aa9154fc264b517e166e4850533494a165d8bc1846d1e70a3b22a94a168f1769b6590b4cc2d7027fa67852169985ae04ff4cf0a2322a52a7e2f1328ba66454bb5a8c1444d93548ab351d20ae1aa97c94a223c9c290a0a66b2d1205) (k 8 14 0x3fc66a4c6a96a70a745e99abb20a6693a8a94ad90612d53a34ccd2a526335b28f1766c96b2d4be264b5178d917d1e4fc7b0bc8f3722a858fe33576cb0e15d905859458a861aba8d335b212f0b19ad928a5ac551e22a5aa2e9997c8aa7e2f11c9b9b882c550b364a6304d910b4bd9253642709b36912f649b28d1ab115386ac8490b251138597553063fd7685a8e999174cc5e3654724f3342eaa49c991336b1a631c5d333025299ab52225aa6632616444ab8a8cd6cd548ba664c96a444c942c889571519ad9aaed4be3051138521414cd20a66d5596304e13646116669a664b1c28d4454e89)))))))))))))))
(br 129
(br 86
(k 6 15 0x42c45eeac2aca9a98a9fca5390c93862f2d4143148f2e62f1121727182a0a7eaec6c5496522e88a35352948da234160a72205293fc50a829d64911324c15a58a50529325b315)
(br 98
(k 7 15 0x4152942d2746c90a7293a5a8da229916e69976b503f4f91e4997717117c2aeea6a2a9fccc9cac652d1ec9afeabd3cab9172d46aa0aa6d754f44d84253332d54f88a8a9ca0a9690590a2a8b9172d55d8dafc548f644539484c98b94e22b11484c95a91145d154b452a2aabc869eae9b29b)
(br 92
(br 159 (k 0 0 0x0) (k 6 15 0x10b51d333644ccbb90a4e85a369aa5a45d4f88b044ec9a99a89c2921b0ebcc697ea78bf2cac39326696a5285894aed0b88ddc2fb4790da457ae6b087e278be7f8d9a7885abc5f3fc82b3))
(br 74
(br 112 (k 3 7 0x23512a7b049b2d4b7) (br 108 (k 4 10 0x2fe2ea0a17354153317e4dca52717f1b) (br 96 (k 6 15 0x12904b4b5246b22aadb0b94a2a8da4288a2499a4e969115051590d3c42e528a88b2ee222ed4b90a36bf) (k 4 6 0x66aa426d4f2fd9b11242b5))))
(br 62
(br 68 (k 7 14 0x4b45d9b6a58755958590a4e828e13047b2ecdb88ca44871635af6485b68ba9733222969424466aaa94a5a952829114e5aa70c2c0d32918434c448114f88a35825285093a4089da8e82c16ac548aa4ed9) (k 6 15 0x8db648a8c98b93522b17d194e5ab6245521ae9155153f999153043b6114d1b3174cec3851823fd3f17773298bc8ba6693a434f22a6ca6c46d82549926691545d2746db2bf))
(br 56
(k 6 15 0xb54cd415b46ca8e85a0a88a669390590d3c29d846499a5d9b29b24294890ed57314a36829b2bf040b2499485112ed6a4e94a54911264c96a8c97081b4818aa4ec9669b289)
(br 44
(br 68 (k 7 15 0x88c54c14fd69176548d9528da304d94e91a3659a2a56a45d332f94f850b72edaa5295d4cd9a5a8b2b2511244a9304d93854e19aa72d5335770a274cd2d40a304d9335063514a6691b45daa828a0b24a93056b6d16a469aaac9224a5354159a6c9c24d) (k 7 13 0x5b45ddcc5d88c6c9aa66a825a9114cd274869e2974fb68b51b34fc28b53545a9ab6d14a4696a6a82f85b994ca096a16b61c29b5029054453349d21a79454d4a2a6ba92f217e173a4110b6496a5d9c2669b29b1525a982669b2bf))
(br 38 (k 7 12 0x1b4669aa575174d8c10e8c1178e151483730cd365378518288a6693a434f16a6a8bb66a8abf22a46a6a828ea0d2992344e966c95a9523044458269283596a905709271d5156c82d62a94a66c92a42fe52c13659a89) (br 32 (br 170 (k 5 7 0x51d0b4548aa9733364a3a2a6ca6c8aa66859b2bf) (br 26 (k 7 15 0x141575330c1336c25aa9c88a6690a4f4f36a9b0c98b8cda0a662bcd32dcbb2d4a9304cd3654e89115a78bb8ba6622e94b24e1364cd53e14324d98b916aea8299814585738b90b51e82998c12ee9e45c8b57533c28892ed6a1722e9996a4cf0a5f) (k 6 11 0x1ac6f08c834d46086b5a9774f14c8aad29fa6c3694a334a52a512bf27eb499b610d9529aa5a8e13046d22e99932d5234cd22a85976b516a54a665f29d1385))) (br 26 (k 7 15 0x1aab6d862e2954e52e66a096a1828d334b5ceaaa19b5d2d70a455114cc5dc8527a794c669766c85e9b13556592183815651a5289d96ec92856a54860ca5392b282c445b96ac96a885c5ca7575414cdc228254a4315545332ec60a6a5a95282a43296691b49db289) (br 170 (k 5 10 0x1058aa16a3aba486666ca248baba99e148aa66859b2bf) (br 194 (k 7 10 0x3676222c5ca72d452a22a9a4f330da6694a364e125a4eb4d742ecd94d8c1478b7418be23d7e2d4668da5308c669ac8b8d99997c2ecd58ba668344814478a52d4d5298b5276c22d4a54d8532957e304609525da0ad5334608c654ad5121d) (k 7 15 0x8a9829fd3c60d843346d8a98252afc6a9b2c086dac9c26691146d272fd4a8914f6354b584a6177175045da2cb54d8c113a52b24cd3657e53c6c9c31718b4ed0594a5a454a5414e190a36a310b649526c9c24b5a490d4c859b28dc9c5493345d416ac45136d)))))))))))))
(br 133
(br 105 (k 6 10 0x2dea79768b93e27d674b1c25c9174d52d4a515449294569e2ba5db04b34555a951c25e9722f44f8ff172cd122f45e112bd2e4a61674b14f0a297174569e87) (br 153 (k 7 14 0x314ad25ab321317117ac97aa396f1fc9f25acf3fd1232c93178baca541425114555a4a4bd4569e950cf94a8a848cf3fe5a939298ad2c8a96622a56acede22515095d4d84ad67d9c18c629923187629a2c832ad5222c934f91533ca55e8b759afc4552754d92196aba96cdc9d53948c6b04b2a82b3ad6a2c55771595dd8d60d3622db) (br 141 (k 7 12 0x53422d7eb390f691b26a9931508b5fb04889aa5e992db117b08a65fc53b9f4c4162ab48b2da51551d7e45537c311149e9a112528f6bf59c87b4a2a116bf60911325b7a31122963860a6da26e627ccf2994b4153622b4b414dbd994b4172673) (br 147 (k 7 13 0x33d69459777334e2ad6e49ded9329f53185b9a76a9909c9dd44da1222d0927c5d8f6bdb265bacd535fe0c55cb7598aea1385b9839acc93c9a7619f8d556a69ad6445569159bf976bf27ccf5990964d26a9d2ca78d1b16c12f4c952d6649aa6db) (br 165 (k 5 9 0x23a1cd7994a2f7322f8304fd3b26bfaae4a5171292786ebf33d1622abf5a4ceb322eb5a1353) (br 183 (k 6 15 0xb5a524e4cb5fd112dd29c18aeca6e6bb23a8adec21c4f255665f84149b2fcf6bfacd5f931265b2229485eb9b2667847a550536d5e7310536d5e9aa2296a2b570835d9267f) (k 5 9 0xaf324829b61b682abeae0afaca0b57c9c744554db9b2650706a9ca494cb517)))))))
(br 127 (k 6 12 0xdb576529aad7151b6aec748ead64cb4d091b628c54992db34c949926a97ab38a8a351c22cb35d9566dc46429692184ccc4ce435308ad0642978a7c56533b) (br 147 (k 7 13 0xdb3646db07154d553424396db5ed4bc1b3636d9bb28db5857b53e9a5ed532a4a32542caf655acc58d825bd7b58e2a59b6ccb889591974184ccc2dea3678629352f4cb36d83410a332cdba0b255d8a84d5465dd05096cc6c8a976193156d86dd06373b) (br 151 (k 6 11 0x64c615935a696b5b4c5db6c53585a397e628bb36546364ad28f853054d6988ea8b69534698862f94dc994a60b66e6485172a49b2fc8baf654ab44597a1b366d464ddbe2f7367c6d53) (br 141 (br 153 (k 7 13 0x19e6da7f114b4315755b622a2a1296d64616226852167888d667ea2d9458d6b62d6d889b3150c55b58b426228aa5b4d1119fb26a686dea5615ccbf8a93f4578255d73306bda8cc1b2c65aada75ad9f4117a8a95a4452dc28a33359e2acbd5f8b097ecf909b747) (br 105 (k 5 10 0x5e851c5cbd608449369528e9a9fb64b2aa253a8e56b14505b22f54564a231509aa555e908bebb) (br 81 (k 7 15 0x14d081545658b864c5d099a8a527e42182cd45866a257951d52425113249da42e1388c127cd5276e1424fa1aa4dc844fd833a93abcb84bcc4488d452acf212a094e19e4adbc7352ccd5362e5be7e14b354b552d90f60c69daa52107fc1afeb5ac7176797e6daecb097e9d853a2ec12d622284a96a935182669765fc5ca76c85f95b174fca394ec2ae6db28aa922e53a859315) (k 8 14 0x4d52a438d982a42cf193150f290b0457b6cd1a2a13e4ab3cc5456e618acf544d90c567d8c6cc553617a890c567a8ebf14c6794e33ec69b458cf62c3b14c9b1093857a54a43732fd7609b45b3cab1052559ea8a2b73658c1324b9b14bb51db67331ab08c94d8bb27e9b6c8b4a7f1757509a896126cbf53585a384db64b694e8ba8b11142c98a89f936d9276c51371509b1ed73578af278be3f97ebb17edbd18bb26c6ca2264c54a0ad684d1d51c98b9444a8acb690bf5d996c1179505b232d9229d1788c56c683)))) (k 8 15 0x484a6bb52c29976ab69c3f2d6670a5b3cbf5da8c8f05ca226b2ac7f27d3fb58bb29ccfa7d8f115316d6498f651cfc4da9e30546598a34fdbe96d30c54996623c9f18284992cf5188b4fd3914c22f66892b4678ad5bd3fb5a8e6613d335d85d93c49a7c274ab4485e5696b5867f3369b2c13c8f5197662813d46b5cfc5f2d6af30615ba31ad7332ede8f2fe66db14b6999e34caf1fc8f33cbf99d4c4850528c67acd760c98adbda622a1789e4859e57aecdbb18671763f9a76f176a9b3e973b))))))))
  · exact (br 149
(br 98
(br 170 (k 7 15 0x1534d29b11152226ca42d736922299cfc88c54265698ea0a8a8a92e5771218199693d1d1588b049baae889618eb06bca668b92185a2ac923a8aa1e8bd444be22d912160d4d85a7e5162a99aa3392ee49e7f41) (br 194 (br 144 (k 5 8 0x58cc34cd152c6c18d3b178799c2d2d0975dbfc7f9aa3069de4d575cada4ed9355e6f03) (k 7 15 0x1174cd1505d9834b414c09825bb6e1e8e85db6cbf414d3858c98bca46e53782992c4a9a414bf94b6452cdb94a2ea39fea2a5a81a2b51136b8ada50ad2b0a2aa88c326d0b32ece2d7032730b30d7e2e551595612a4d95a51547539668c3455394a4cb829514b53f12dd1969dcaeec16d82d4c357ea29cad2bb55e5f11)) (br 176 (br 92 (k 5 15 0xabac70b49d0343d172d294c7490a2ec95452d3644b87ba6a7e52c454522f39) (k 7 13 0xa93054111545d53294e45eb64c91fe8b8c9365398199f60d75416166d9a7371b6698bb42cc334c88a7264b6ce35b04bca6224492150529549415446d97669ca582445755752d515154a5516ca54446529c8f24452d45db24848736d922f461a5d3f10d5240d82a727e42cff4fe42a2a5a45d059ca82a886daa62212edb52d214fca51ed924a51d5152d4555148582cb)) (br 206 (k 7 14 0x151504c144460aa290a226ca546c8c136511ad9c430521b4b56484c24a622a71175da1669a0737242a8921545824e62221d1164b2c64a5aaea8a8a836ccd549b264c3d1d42d179493b45d2740d0b3667242d154a553908c9c9d3340ca0bfcd525a90acb534a6236d) (br 212 (k 7 15 0x444224d58893aa291194a42549b2951b26348534eb67124288a52a72a28896990ae494982649293fcd588b2c22b711723bb055194ad24a682544d550672282d525aa0bfcafafa64a0b29888ff42d514544154185ca6436d) (k 8 15 0x544c113642c4481911506166d9a6505510dbccc455b3712181a16699b6304d9446b6710894a622549116ca4295252888ff40e6ea72069f9a654511adae436cd321d925c88aa0b292955160a426e49b5de22cb11506f87a3a68e16bbb0482aae97dc551948336530f49d0545d0ba08d942d2740d171b3159c90508b6697e97aeca0a730b0f62f3276092edb24e8ab0ca6a5a9cc0e2240d0b49c85a6e40ea36915399a534d4fd1590db4489538895324642545214466e24596608a0b24d90951952e529518ac45212526cb04e2217415446dc44649b2889c4889526ca546498288b2d122168bca52d2532122f39105adaeea6c45725c46494b4110f52d0545e5296a2ac13645353fb8a833922b512d2bba7e8ac846d99a5a51d545295052a546e22a7694fdb14bd1590c46f3b5))))))
(br 92
(br 170 (k 6 9 0x90e156922293a3ad9121365118199669d1c55e06475453664e9aa7287ccc909214469a446ee4e6d30b) (br 176 (k 6 11 0xbf4150b1764eaa285a0b21242a6a8a96a6ac90cd5d8cd85c4499ce418259cce1618669a54a5ace1e2fe2f2911157caf82a66ba97ea599ad9) (br 194 (k 6 14 0x266aba7f4d5951d1b25dcb46cd748790f52e2e8ea172925f692164c94b99ce4a39751872f88a5b512a294a17211b244a5aae8979b311a8ad2a29339c90b909b910d8d5dd212fd054be536d) (br 200 (k 6 12 0x955d94f113856948490d444e62290c2c4d61e90a3a34d6385a2f2913988ad2a8b6485a1ea2a728290b41642272d942e22334bf4bd0548511474ff1a687c5e536d) (br 212 (k 7 14 0x1390db112eb2110527d0b476526caa232e22909944751794ad2a8a2247870ca4b4c8452c476a40d0b2ecd39b8744d622a2ad220ab327e52909f4709b2a8ad24a64295252b4a9aa2a0a9695140d2742e722fccd4bd058893342d054a6436d) (k 8 15 0x2e2c0ca49c90594c4494c855112da8ad2908bf4bd05948af35673a30cd22616998bf29666c3d0521e579a71747652415b245d0f4b49ace6a24cca751d2942cc319ac1aea59a5ebb32e2251c60ccd2942d3f90de426b0f414a29aa9ac5d1d949b24e6a229d474a50b30c66b06ba96697aeccb8893f9086cce51d414aea72a8c45211aaa2a0b29b6f3488aa29099620a8bca52d3651d197115449fc84ca22f2936465c45213e9512064fc44cb56882a5e43e2f294b48ba4e81a173925e82c4494c86dbc1066a970f41517476526c89160485d46725c497d7496aa29512fada9b35889695dd3f9088bca54d515054b48ba0693a17392a29ca5a97a0b1121694c86dbb5))))))
(br 86
(br 170
(k 5 8 0x26b414e50545c70aa2a0c2d1522a1febf4bdb311)
(br 188
(k 7 11 0x66ca4912168aa4e96b04d912f94a0ae122b39544597324a96541652415fea9c4460aa2889c26c8c1544e14448aa227f93ad94a8d90af2954c94a0a85a3aff1b29d388c924511384d92d2c1538abe7c85a078336d754154b9b88aa2f294753954425db643b25113859761)
(br 194 (k 6 12 0x2668ace55116aa2a2a4a97e82a5f2909ac3d1542d176090f4d5174759217e66b24bb8894b415c2324e14567240d6752d75335b361) (br 200 (k 6 11 0x94a730f40d272531741494a0b1125270a2260c2c25e4aca4a5575b260a8b150bf415c26692945d9288894b2511386164a5392f62a6085da06bf5d54b335b361) (br 206 (k 6 14 0x21e82a2a8bca51d4b48ad448ba4e81a168ace4546ca8aa0b1108bca5995a582a89296659a9c96a52d0b2fd0570a2242d296488aafc4ad9d4b335b361) (br 218 (br 176 (br 112 (k 3 4 0x2169521661afd05) (br 108 (k 3 4 0x59d4b33575) (k 5 15 0x4155d45d154d652ccad2c1252b5544cd10b45d3594b2464a0b390a964a0b11))) (k 6 15 0x1394a43256682c4488ef49c9b488a5c9c9b2a522294b04a0ddc6ca22a8a8f694fc9ca8b152528ea5aa8a7288a2bc120a8aa3a6ca5a326224a6a2325113667289)) (k 8 14 0x13934b114151525282a2a8ea5a42e82a88a541515889c442d17948b59ca0a8a91588a842551541652a9a242daaec3c954d652829298b8b2a0b295445159282ce4e1859298a8cd171b296ad2a6ac988881afd4b59ccd6cd8460a22415c26c91533567414db53905334db1926c945ab8d933ad75b389294ccbb2751525ed9105948d942dfe4e9c4a296abaa0a8a934456d2d589688a9eda252c10976d90ec938597c1)))))))
(br 80
(br 182
(k 6 12 0x11522a6cce5211826ac444550f45e52a8a72294bd414b53364270a2217e66c2d471ab29649392bd335d5b361)
(br 188
(br 170 (k 5 8 0xc3414d9266859b3371b2950d930b2a486d246a22a722270992cb) (k 7 15 0x5dd4d1b6a54fc7b1865d9b669d6c61a8e82a6e6c9c44eb261f97633aae6c86c9ec8f55cb71d8db52d754140a2dd571b2719bf646c9a64549d2ecd99b8d938bb2291c26a8cd4993a5d9b29528e6cb125b8db1b90a698ff40e6e444d364da70fd572dcc9b4e5baaf371826ca57b2a7296909294459a829272170f6d860ca5514e4e1325114873a304d5384c93e9113852acb))
(br 194 (k 7 12 0x22a70ce4c11ab212a66ac44d91925d9b24a4c92253920a44b84bab66b6274bb36449976295b23b9b8baa1c9cc146ac84699769c9b2cd36d4e384c1545111825a97a70ca494b652a1056096a5eca4c9445393859761) (br 200 (k 7 14 0x1292ec9d3649c9b23b0bc36ccd549263062e6aa9c649b2711527092964982205376655d2a5b27d1924cca6a2b0b2ed9632539ad86da0acb9b8c9029b24e4c92b638952d91d88d1931153994356526ca54a8a82193159c91d6ca2355) (br 170 (k 5 10 0x709826cd84ff354939158ba17371fe6a93342d47414d99b9c4549326ca54908e1b48e19c992cb) (br 74 (k 5 9 0xa5b84c10af52d3560a2270ca494a2a90a226696a70aa48aa6ed9) (br 101 (k 5 7 0x36d754cc60a2270992652ec6695226b2948582649c27d) (br 155 (br 50 (k 5 9 0x324d916b8aaeea6a7e21d823d8ec4fcc246a22a7) (k 6 15 0x6da06499a65d86f331b2859265d9b66f216499766ca2c5dad4a59a7170d309e2aadaee34d4a3da7e3b216699766da9c819215d9b66981494a725499250582709b27d)) (k 7 11 0x42cdb2ecd3085549266aa2ea70933d911abad65b8e0a426c9846ca3511539948284f9b67b5ac3f2dd4e7d1b25d8d507e5b9f54e364204fa215526aa2ea70ebb229242829b64e4c9366b61926cd6cca1ec54d6cfa71)))))))))
(k 5 8 0xd544b849926a42d1590aa5412168ac443fd6188a2ad9)))))
(br 98
(k 7 14 0x2793f4b8ba7ea9b4c04f2e5a717a5a76cb36d3312199aa62b656e6711475b727099dedb636cd3a98d352e2f0b09fd455b51d5788a16999392e5454b505938c18a8ac9514cd47889795dd9351cb982b04c6b06b7b22bcac699a7223e8ea520b159091755ca2c9db303)
(br 92
(k 6 10 0x6cc5e96adb4c364cf8bcec90aa69fccc99c9c599a62ecd39a8d352e2f0b139276d98ba66858d94ce4e277472bea9a8f3352e4303)
(br 86
(br 170 (k 3 5 0x67c5c67aef0b45511) (br 188 (k 5 11 0x36d5334ca9ccc6da2e9a917a9c2c2c2d942cbb1249d8ba6693a5b03) (br 194 (k 5 12 0x22eaea2a5d6c34b4ec94a22db1b7334bc8b9b69aaa70b2666dc9c96a4f03) (k 8 15 0x69ac6a5a23172528ad755322a99a4f3f22b031b69d953998db93869d6c99ddd158589cc5607612baa9a7e456061398ed2cdb4eca9ccd2715345d6f52cd3adaee8ac2c8ac0ec3b516134e2e9fa6a45d414152945676979116da4e45cdb4d61699870a0a9aa73174cd274b607a9034ec31757535a5a766d95d998db978db9391736c69cd553858888d9b0c5d3349d2d81e744552957535a59159d9b654e6636e5e93917575534d6161b3174cd274b60791))))
(br 80 (br 182 (k 5 7 0x14b4ec9fccca59b32722ea9c2c93a43032a697a768191554e2e475154461755) (br 188 (k 6 10 0x2cb211769522a999fe4d553858fc8aa6685a075d2170551ca5a6693b6436606659b6a3aa6999154461755) (br 194 (k 5 9 0x49d1d3052144499c24d92ea6d91d9daa654e66222db3664e36d1754d35859274860761) (br 200 (k 6 12 0xdb27ea9cccaba9669a66a9c2c6da17271929c9b303216a893f4d54d94a2a4a5b2650c154b32aea424a66a7d252609524fd5d849296ca542970332d3b8aa4e45616999b355) (br 206 (k 6 12 0x252adc74db54d3b27ea9ccc999b32722e9aaa70b1114e62e99a4e326430309ac0d534ce426ca3a97a4e20665ad69dc562e4561755) (k 7 15 0xdb2a73322a6cc9c8baa69ac2c93a430314b36e2e90a228ea2a54e669391754d3585921819944ee2e9fa066d88140f5acc8d92d4cd454c1549299a94b4ed1740e427d1c26090b216a9c5cff948c1485112d4cd385524cd0b848bb304a56ca5440d534ce4236e228ea5e9391532d6536d3b54e2e4561755)))))) (k 5 10 0x8a932b4ab2e154452e0665aa699c848aaa685c4485c244ce4e96a5ed9))))))
  · exact (br 170
(br 149
(br 92
(k 7 14 0x10b1513663a85a9a879614166a52e5ae13245a62e7fa0682a4e14e8bc14bf85ce44d52d5353951c4ade565545762ea954bc9cc158a17ec329db2254bf85c446989334c24d4e5ac0c4bd3fa38a1124f65bb0d8a177a3a7297099a394e61b054d2cd7651d2f304b34fea21669fc746097659bfca3c0e6628e7f94f692d4b3534536be7fb265fcce1721)
(br 74
(k 7 14 0xd52642663a315794d64e90ad28ab0440d5f54d4d4552f42c85d049990aa44cd6942c90ad3154490f117b0c550b54932e10b52ccad2a28aa6ac138512182c542c619c260c555229a9f8a254b14c14cc4420b0ba0ad242ea2a294b968ab2a4ad2bc6d4fc9715640accc31124b8dac518659a6ac18889bc462ad9)
(br 98 (k 7 14 0x45d0b11d5a8cb5b586ae93fbc96d5361632ca74fe664dd054e4c98ac8440d1590ab7512ee4fc7b64d044489729d3226491409853688ab248926e99908c9266e22369fb6c61c848a92e9fcbcbf54c4454af22a49990822a4240a658930a90a24a988b049c95122539ad91138860d05115466e2229cc152f3354ed9) (br 68 (k 7 15 0xc9264a90cd4be82b0b656920687a16e14152d454859b28a95282ce45da2a8596a9c99226a54afdb31120a9b94e6597e5a4bf29d7a17e53af4995a885c85351fe81a43392428dc55926a88aaf55224e53d0515608c12d4d5888a0cbcbf415c2334a0ac2669830526a8ea368aafdb2a1) (br 62 (k 6 11 0x88b2488a2ac136442d7e978b34fd4782b84242c9444e1a3a72193214d53938666334e185882ce5213362a4150f46d15475b2a1) (br 56 (k 6 10 0x4e4e14445ad335f8a79799ad92168a9394149935642889472fc87415c222aa93258215339545b2a1) (br 50 (k 6 12 0x19ad93844fdc3390bf6cc448aa22335b3611aa2a5c2889824cc9ca36b8a2266a431522b0b6493223ab0a728aafd6d29c29e8305335b2a1) (br 38 (k 6 12 0xe1245695c46cc44c1544548d9889119ce44a09224153f709822fc8736d0588de44ccbb42d1590921a890b2ee822fc8aa82a3a3b2f27305708a72ecb5356222665da2b215058252ccd41539455b2a1) (br 32 (k 7 14 0x304e11c26088188cdc60a226c8a4a89c260a222ec9cc550b3666ea11b29fa2a608d95a55130511ad8909833342ca0b646cad28a8b5334d54d6726498288d6c609926ce8d42485114e4c9088afd4b3355ad9c897c9c8d59090570a22609b2444e13055aa7) (k 8 15 0x282d95a4e119270ce4c889bafdb282c4460a2a888bf335b3611039c83bdf5658a85eaa539264c9216d5908a0a9cbb45582214b53562228f2f126bf26a4cc15c219aa9a72b4945a8d6c668a48acdca76ca842fccd6ca72216b2aa533445513854162422aa8cbcbf415c29099b391174454e336164dd4546e2ac91395f94e66a0ad9509393646085e385894e485b24d953a8490a72649b2445894e4c93654e44539324d95697ec235))))))))))
(br 86
(k 7 15 0x282bb31533267392a6141adb0b174fd47999a7093fcaca129aa821c264ace2e2cd9f0b26a4fc9db0682b490bac9b226669c5c6ccfe131d14669851b3e6a8293540db2193410bb3654669cd499cfe131b1526498a176c13666a3667e1c2bb314d98199669881aa6c529cc96d8db4d4cf85c445e8bd54af236d031b681aa5652f5929c89fa07416c893a0685aa4811b285a562315)
(br 92
(br 95 (k 3 6 0x45d771b2f50b1b303) (br 176 (k 7 13 0x236cf5348d9b284b0467a166cacc51ccf4ce4233d0b889336ca72446128927669a165a5335dd3f8190322f0b4ed6651d0b24288b15960b29a46cd3609339f8936791b3fd0b658bc8b8d3909524fe065e8bd3593342ccf365664113f53666a399e8593349d5d425b253) (br 41 (k 5 8 0x2733351ccf42cd9103a39399991b40db2678873350585a24425399999e859b3bb) (k 8 15 0x1511b267a17110ff59a5ea6a7f3919e599a6a3947998b34ce07212a2546721b30342e2251ccf28e64cce42273174251b23651cd981a171147428e36599a62ce063266721c290922f390d951d3581aa685c451d08da4e81d655f3fd5399a8f21e68b5c45692d3092233928e9999f21dda249fa9a26721424d94458224d9e28c8da6a54aec9ac2c5eb4c8b917b4a7f030d390aa68b97a4fa060b276859a64fe078b10b34e6a4ce062ae2e5ed6c858d38bb2c5ae22b4a12446723153333e43bb448bc9f9115991b909525e92745cb5575338189999f21544d94e445e0685c4440a23094489999f2136485ce48bad71113a6cc277641))))
(br 98
(k 7 14 0x4445eb64c11826b0cf45642a0840e15211b4a988941609b26512164899c7552a09416088da4edb1cc9354cd322e548db5ac0d0b889b28908b8e669c6d0b12b03152db8893f454cf9088dcfd036ca6c4452f45db658d338d9213644ca4254a2f11818d944616bf)
(br 68 (k 8 15 0x22270c5488c2ca0ad2b5a12d91c2b292140e8e4e5218a909545394866642539446166cea48da3a42e224ce124553390e14425394866642511a3911859394462a6cd847f88aa2eb34cc93859113660640e362ed0b6d8bb36c49e2cbebf07fc852d4742f64296ccd5b1338db3c2a5791bd27a0c54a0ac35160851e669dc552f3fd27266ada771d42dc216b384d58b9fe93ccd5151c7096b0b84909265472a414665cd46f60b3c37c550b2d4e18891b425334bd2d444a0ad288c55b295) (br 95 (k 7 14 0x11b2ed471663dc2c889c29cc5481b642eccf454d98da0622ad944616709b6952124cd036c9c23fc5d9b3031b31b22a3dc2c5db6d424d13a5496a6697a445156c9c21b3031b31b1663da2b0b36d426522a5d9b214699c6d0336d2a711fe22a64c5d35486364560640d35859b67d) (br 77 (k 5 8 0x1c2d52d4cd2f459a2ad9166368c922f3944481997218a8cd5d9b2a1) (br 41 (k 5 7 0x22b2138511424d913f99a8e859111c25a99b398a9b361) (br 50 (k 6 11 0x1c288aa49928e85c2484a5e96a228ab646ca4e9aa368e8d984947456428886cb04609b31532c475033fe6685a2a6cacec2a11054d64270a22849b242d1522ab3366c27d) (br 53 (k 0 0 0x0) (br 56 (k 3 4 0x365092a4b3) (k 7 15 0x13936425642849b2c111b36e2b3f22a7b0938a8f69f97c2f4d98a909324f646d0334d82a70d936d8246d0b36e2a8f216cf1b20b0d960a7e4e62a67a0c45d27425592a5c290a226097a649b2b3182152e1304d98a99e304c9454d933d667d))))))))))))
(br 176
(br 149
(br 98
(br 96
(k 6 13 0xb4a94256d30524e698d3b4c74a99720ee5cdf44a916a1998db32cd35a869c3d1b42d53a090f1a6b9539538bca45096a53a2eb4d442e5695e54e294508a31d4b66634d6b21282a694a8aa8a96aa2d9)
(br 138
(k 6 11 0x1228123ab692c4a9dd6928e9ba4e85c85511215c522408a144ad212199d3490d1cb1a5293a433f54c442a65282ad68bce441569286529cb6545)
(br 82
(k 6 13 0x254bf4153f1534d4741e4a127eb99998653c8545223510ff42e42c922e85a0a90ce4334bf5490f42c69c7511649179cd04a0853a6f41829754154b96aa2a2a72d9)
(br 61
(k 6 11 0x10b45c9d8b9a69229f9132122f395042d4c345e5230d175c8b545d12a0c4488a1657b2496a2285a2ed9)
(br 40
(k 6 11 0xb5284c345ca693f536662d51744a3a2265b1122296ad29fd44222976da965fb244ce9a4ce7e3e99261c8452d635d43352f114fd5341)
(br 159
(k 5 11 0x13b3fd2f294b44bb16b1c4488c15270c319b775b65282a826caa2a2c6c2ef332256d8da4f21)
(br 166 (k 7 15 0x1962a4e24aca5512e5054b4d915311192aec845092232cb4922a731eb990aa26492742d05a084faa491224b9414c98894b6ca5c64889888a3a4f3329d5d30e4227152a08b9888b9649116c91132521254b9448d494aa2a0933506226c8c9544a136511484cb2e51243) (br 173 (k 5 13 0x23685871254a144ca5454152d27645d12b90a144d44d92a2a0a8f1129681a0b39) (br 75 (br 194 (k 4 9 0x1214754b4b5454e551364a3aae96aa311) (br 201 (k 4 7 0x11b55c6cc9daf12ad7abc88c3c51d41516eeff) (br 208 (k 3 7 0xa5ca4b94e55136511) (br 215 (k 4 8 0x444d924296a769caa2a2ae49499288a42cb) (k 6 15 0x243474b53b51490ce541364a3a83111724aa2482a9632a65ca50b4ee3aa8a5aa2a72326826ca23692429da968ea5aa2aa2486726ca23bd))))) (k 4 7 0x121283115b4d91c45aa54b9))))))))))
(br 92
(br 108 (k 6 11 0x22f355152d252a2a5a88abb7560c8790327cbd53a368594556d5f535118bc1445e529ca8b4b0952a576819174fd5661afc9994ecd) (br 133 (k 6 12 0x5eb35054845465257ece9c8a6aaebbd7caf3fe4253494b059a5fccc6697e82dac5f9454d55b5360b17) (k 7 15 0x30e8ea75446a99b11266e14e4486669ca74618b3a97332d4c3274a595266a9e1e2ce4230d332cd514ee3a267032acb532c7f30c2a4b5819566192e3fa9dfe4ccc3156a78d869d2cbf8bca49ca4214e61a2f29608819667fa1cadc14bf7092116b0329d9abb)))
(br 74
(br 80 (br 108 (k 5 7 0x609874115b3368270cd41f4ea4091a70ca466ada2ccaf34dc315) (br 84 (k 4 10 0x1aa4756d94b05151ab21444cd2d45997ee1) (k 6 15 0x334b52d2bd5045a8b4a4e3bc54bf6654144485c14f2c48b2e13045e9aa14e49c74412447d1e44f97eafa7e879ff4b12266cd5822d62227459b4caf2fdc329))) (br 108 (k 4 9 0x1412825f99b352342cd7e66c451513f29296e1) (br 136 (k 1 1 0xe1) (br 112 (k 4 7 0xa596b29252d2d05454d505) (k 5 15 0x5a41968d1e5415a515414b58e91d224b52a8b48ef1db692229d1566ca49491a3496aa9)))))
(br 68
(br 86 (k 6 14 0x2d48ec15354542d4bd94a6ac94b466d44911352f652a8992a12525a99aa914a42a6a5fa0ae110342d93394444d5155f8f25399ad9) (br 101 (k 5 12 0xbd16a82a3a8ab04d55453917a60c8490b251120ae1) (br 83 (k 5 9 0xdb0d5386168be544a5826c984438d9668bd909b76923511) (br 47 (br 182 (k 5 14 0x2969ce7d0f4fc3e99a5297a6a9c288a726cccd6b1525ed0517182b5) (br 62 (k 4 7 0x3243b916c1364312a521) (br 206 (k 6 13 0x9088f19e66e3ad68b14c459bc88d0469c5c88ad44a4d93851148666b5911a0a2e4456ba317a9096b91) (k 6 15 0x90a66b5a2c6f45cb5133bcaba1b8c236cde4468234e2e5a849d539ba23330dc611b66f5ac88d05172d746324c1485113672265)))) (k 5 8 0x204a9484b51525e96a90db430642889926c9c21d1aa88992709b27d)))))
(br 62
(k 7 14 0x28a9cc549707b25cb39493a85b2454a4429d923cad22822ad95854d5152d652c1129a5a8e8597e82b84ae860d9471215454557e3c99ad9252454498695389714ca541668f29c9522caa75e4750af3354e3fca493275922a454a16870695d952bf415c20db1dcd24d4b524ca4790b723652a913594b249ad0582187051c246ababf334538e266a045faa5b2a1)
(br 56
(br 86 (br 108 (k 3 6 0x11b99a2ebf1e4cd) (k 5 15 0x85aa294b2429c5528282a2a5ac745ea44a9db652cc929b492964935a8b0464c444a6965fa0ae1)) (br 182 (k 4 10 0x1211826aa2270ca599222a94e466b24d9) (k 8 15 0x26ae12f4cd252c132466952d92d68887ed38c93da36182cd1b305272dbad8cd21d0536c2583e30a22a7d186096a6aa2270ca59919aa94e4c965894b05513353948466c44e1324d99b87494a72609926c929324d9385392d6b61926cccc64a73171b2c313ab5c29291e4a96a5393245fa0a66b67460d9308d945ccc649826cc5d412d66e4a47919aa94e4c93654e350bd20541384d2cc85e903214a51154882b84a93367242d922fc79335b265)))
(br 50
(br 80 (br 83 (k 4 5 0xd91826c9846da34649c311) (br 101 (k 4 6 0x9d19a9ca431510f99a2e37c2cbb) (k 7 15 0x22c6f30cb5484618bb5aabbab49d534442da48b04cd35652a8a726488aafcbac14cd6c88da16bf21d057090b88d6c42d1b4752149d534446c982616c6664a4d96bcaf4feba446821b68d54d118b89d2ed6b37))) (k 6 15 0xcd2cc42cf652966c9244414b51544ea456d334a794b325492964b044a5415499311296548935fa0ae122e8a8b34557e3c99ad9))
(br 44
(k 8 15 0x3853920a66b64859265db2c6ca73910a5306668b96b371526d97aa71b2366d2324e1ca8d5308cd888d9304a54553f1663d89352982a79b90536c5ab36b6384c1325961d0bd5f90e829b66691724cd519294a72709b3851393672a366d246a239120a669b75b538bb2748b9526aa9c522a43b24cd52529c905709b38519a829b7a307f24cbb5f90e8299a6dd6cbe1826cccd6b5055d0bc8b9266aa9cb522e5a9213350536d4e45cb517e166e3502922e66a0aba52d058b89d5a9172d40a1761dafc8736d05336b61aa4ea2c4e97ac345c4ead42f5866a8de668c15a8bcbe4550b2ed961b682a4395243691c31153db426b2964a7209153b362227e52afd057090b2ed51455824a515166bf335b2ad)
(br 32
(k 8 14 0x13536ca9153371526da9c2d552cb2f4304bd828b5669b61b690da464a43952426c985115390521ccd36c36c960f8c130a22a7d18d945cd52a43060a6d99b5b1492144482b8494952c114ac96585a94eaf19a6dd7cff2233f17953a668b93fae96a57597859b874445162f682378db8b8db6196a364bd10aa924c43d5f1fd0e829b7173554e1b33327f5d17b17504b527236d528b9266aa9c909b65497a059b8d47f91e4d8c92f4a9384596525ab045e952d91d8a9304c93645220ae133470b05113242f57e3c99ad9192608a96ce44be204a921c54b350536d4e18266ca5413251138596ad)
(br 26
(br 86 (k 6 14 0x4546488a5eafd7536ccd414141b2b04b59499a8890570a7264845666bf60caf5d479335b35b06da0ac133652889c29c99222a47afccd1e5b3371826c8c9438f2668c138539829b6a7) (br 83 (k 5 9 0xbd36c6d99aa910e829b71724c55b54415c25e99a4a582649b3850e1414d9ca8cd36d21b4a236d) (k 7 15 0x3853932466b648299a6d8c32d4312f57e5f20aba90e6d99a36ccd2d552188a94e4e13257a05116999868b96a304c92a4cd2f52113ab52fdb44e8a95d9b2444c13249ab66b6290709925e8df95186662bdaf4feba42c9d4a4d9a08c12f4bb8b8bb2756a22c5d9bc612d44726c0a2f52116a5ea439d1172a5766c94c5d9b29b1489c9926cccc6ca7f5d17a64c5c4ead70b37)))
(br 86 (br 108 (k 4 5 0x45459a2a2cc8f9bafc4594e81952cd) (br 112 (k 3 4 0x94d2c49afd05) (k 6 15 0x454514d44525cb52cc85a8ea8a5253b241029ad94b527c8bcdc8299acb2d28ba9e5229cf24a52d69535514b1adb15549296495d454b54d6a2c114e4555229d9311))) (br 182 (k 6 11 0x34d6b4ccc345cb51212fd165a8b5478bb24cd929cdc948cd90a22274f23548554a7264905274bf334a96c97c4ea2a85976cb192609b2668c92f6426da0a38622a7) (br 14 (k 8 15 0x6097b0516acd36c2a5114e52120ae13248e0886f2d4c317893152bb044a64550b47b2c304c94853a5d9b2291b24544b10a25e16d20ea37accb4a5c3e17b2120ae13242f4c9598764b87f2a32433652c1364c21ecb3296221264b1821f182614451ea727e7f94a10a3ca2ca7184b545c1854eb5aba5aa2e3fd978523866926829b69f1bcaf3fd3f0c12954e85976498ff65e14d9298218a3155344e96ac11a649a951f37) (k 6 11 0x20a4399b35574db10a5aaa45daf44849b4589d5acdc4ea165db2c46905484d2428aa2a51736cbd178694448d19a2e98455214791d897294c10ba2a97d1ea7))))))))))))))
(br 98
(br 129 (br 96 (k 4 9 0x15917faea661f4b529d33908352b62a8bca4d9) (k 6 15 0x891115e6528ba3696a8aa92e4c93653912d2e56aae9929c9ecaec846a899ad25aca55222f29665795a427d6aa98888bca5454e5b315)) (k 7 13 0x4fccf446665db2c27ecb5ae66a5b4c4857669cec2fe66a589688afe5db6c534d38b945564d39f93334c82b056933c99ae6b6a0b3f908609a71757488a0b3f2f4c9a090526669c5db31b1b6a08a5c855399a7636637270db99aa69d9962ecfe9f9212f5a6ff1b22ed4b46cd38baa68893354c93aa729252a14e4bdaa711325b70b))
(br 92
(br 129 (k 5 10 0x46c42cd9ad921609669fc5c3662e93a375d2969d976a3ad485a96ad90b49d2160a7f33) (k 7 15 0xab0ce51aec8f0a34fc939993f13d9e5db2c5d8f665a96d3135475212a290dfd7667cec539174b459204d32a4bd1a637cd5b2242ab157336785492b17575215dc6c446669da37272a627f4b65a76ff2a2a6a5ab5a222ec7f2de99abcb9c6cd38ba6b0b))
(br 74
(br 80 (br 95 (k 4 7 0x9ac2c36516859770314681c6cdb) (br 23 (k 5 12 0x10b2ec1f5172d65248612a0b04949273f08dadd0b2accb70a4222f29505825ec54d91b2a5) (br 14 (k 5 15 0xcd30411d1cb04d5444cd384823cca494a82889246a9c2529a460aa49f99a58d830919ad9) (k 6 12 0x94b34b52f45995e5b97a5ab84266aea2e65906522cb042bc69709765a99a4a583690fa8b9aa5d96a66982a90c18b911a9894b04cd90a7f091821fcff5d99ad9)))) (k 7 15 0x4491dacad25489ac2d2740d052d51d23b1794917416a2c126a7fa169392745682a894145d9194b64454cf5491b3fd0b167036c96b110d326685e94878b9114754e33d6ae12361ec8d959a5b062e20b2d444ff49ea646e7f09))
(br 68
(br 86 (k 7 15 0x15336cabaa669cd45d956478a32ed962ecaf8585667ea5aa2c125285b25116da7652da71726a454bd4e4c9445b69fc9c4d62a9c9b2649c282a1288a5a8ebfc27ca94fcdb5186da2341575514b66669c6c4d4b5949c26ca7282a5a9389497a82a6ac1335514e4d98a9354552d8da2303) (br 108 (k 4 6 0x22b4119b3554493ce509) (br 133 (k 5 11 0x82a6a4d682c113ad554494aa2c94e45fa0ae14443360b09) (k 7 15 0xbaa3b4b0ab90aa628d2152cbf2ecab8bccc25247a8caf2ee2e88b6d3b252828a5b062a45666a88a352d0570a7264836cea4e96a1cb12c1414a3a664d62abd326422d5213262303252a0a2284911426668ac9c84a22334bd5d911998e12f4b5335514462b1b))))
(br 62
(k 7 14 0x79505394a50b13e40a6a28cbf21d52e109359a1652b244862acd22a45d3b40cdb42c312168bcd4aea8ea994a8284b04304bf3262e40d1794a4e2cca5409152cd52d9135594b594a12212c14fca5126b333d92614815751b4fd3527c51aa482c0dc2304cf0751a55260a7315669172cc88b0b0308d8aaa48ad75b2ad)
(br 56
(k 8 15 0x8ba833521266c84bd0c2caad65aa1236ca92f6b63656785109c29529097b6d1112a4d53262e324cd309152ed6a45a126ca6c5e99a5a90a4d54a2739916aa92f521b688529494db453976b5424d9c294c0aa8e9c2bd4d48194b32305522a4cd9c9926ca12651173fd030a1579a70b46d926685e9a95663aa91e5691154157a54a6b293248bd458222a67aa45994a67b26222524ee149fa0682a053511b4397ebd7085eb3c4a5358ba2281a4eb326a93a52c12529ac55b218240c5ca92367fa4ea5cfe12ad)
(br 50
(k 8 14 0x1038a99ecd2cc8ba067fa4e8ea36c92449aa2a549154d4b54149ac5e524a5275151b64aa2c122a678cf649231109ac54c181935598a33355246d7ad91034397e82b842f4659a6b317c7b20ac18b8cfa99334a52746d059fc249ca129085ec2c9d24c90952bb599294152746ca2c245dc858225317213214151140d2746e7e4e4932ed4a305211aa4e95a5a9c22a493c859b2913f70a4266ce62a19b15304a522e85a6694a129394eb316666aa5b2a1)
(br 44
(br 86 (k 6 13 0x4ec5197a69c6c214b5598b5679114e54a609294462a66ccc1971799a4e45e169a88accd172d6069dd7c2ed0346d7e2cd035199aaf0c13862e9ac748aa52a8a7233622db) (br 182 (k 5 9 0x2ed0b46cdb266a3a16948cd484c18a9266c94c365663da2a9b) (br 194 (br 2 (k 4 7 0x16a8b2a4db2f49b216819b640cdb11936bf) (br 95 (k 4 8 0x9a97b0b1471b16a60c0c5db6c5da366d97c2f) (k 7 15 0x1eca522aa68f65298284a0c948c24993a6cacc70a728496b5b1154a54e3f926335b22947b305094194c354bd8baba56e66848bd2cd4d4fc4346c7b3041c9b2a5538bb274930b8a742cbb24c9d658743d94a36cbe16a5ec554d304a50eccb298bc8ba125a9969b))) (br 2 (k 5 10 0x51294c10b5325166d8c12d5525e8bdad86cc54a54d8d44fa065e9b6bf) (br 26 (k 7 15 0x5497a6122eb5abaa09bd091828b116a08de8ba125f13ab50bb1ee2e2be167f909364a98da9c858bd30576498cd2bdb21825ec55064ecdb46c8ea666dabf0b3fd4e530c12f62e4855b99aba36e8284881a765d8f66dc5c4fabe3f95f0b3fc3da2a54c6d4e1bc8b424b50b8743796a4fc5ec54c12954e2ec932f8bc4d61622d0b2ee068d8bb6dafc6c87b578828e9b64185e9b) (k 5 9 0x5a93ab31447b2126cb04669b6a514a2f0db598f6529969b))))))
(br 32 (br 86 (k 6 13 0x13532491678f652a2a810798b9828aa7ea90609931799a766988157535859feb32165793393a3627e8da2f4b69af44151159a36324f6444b54e62a385830319288982db) (k 8 15 0xd53347facc8a944429ec94ad2549925aa126cb045e99a6da942a4bd30a66242b336c812f4de36516153458496a48481156a92f4db176499b25313a499766caccbe36d2122a5aaa4bd1393662a52a6c0a1765ec5c2f62e531025e9bc66a43331b28b425061b62ed464787e3dc5c47abe57c2c45521549aaff1b254c6d4e3519a155aa4296a3654a26a54a43b1121d8a9d9526a88dac949b35d42488a12b51a8db182a92f40b85)) (br 86 (br 129 (k 6 14 0x7b2529aa5a93a0a88acc8b9179a96a82a5a93a36c10bd9484fb23292d5654d48d2f54554a724d5b2266a93662315) (k 7 15 0x34cdb2224294b5314e69cd45d83593ab3519564784fa8cbb6588b5bcaf17ebb8594b9d894aa2c1325116d8a34d5a71710b446a69a8c12f539325116da7f2715d4d62a36d358ebfc8b917408e1ae8478bf1754830552a334e6a4ccd35e9b71b)) (br 95 (k 6 12 0x5aaa4b5a83352372113abd2066d849c2c8d927032ecdb2066d9275b1b2b32f8db18303478bb26a93364a7851b22ed52334c99097b6d) (k 7 15 0x2222f4cd909b3152944f9feb31821e4db355050b4555e99a305095a90a4d4db528b516aa92f5214d46da069da367f8db85a9c2acdb2f8f69f94a2f12160929bb90bb48f6a6939529299f885ca4795a5398a8cd6ced46a1a66da7681a36a718266a0a6dc2c60a4266aec5399a4694a931825994ad9c28a8ccd474a452a2e9319b0b22e90c5454b66da53)))))))))))))
(br 98
(br 173
(br 149
(br 194
(br 156 (k 4 5 0x276a2c3c4fe229dc9c5797f0b) (br 136 (k 6 14 0x51c99aa661aeeca9fe8e85cc144497254ad4c9c0ae34d5a53f133a6ad2a3a7f2921eafa5e9f9ff51) (k 6 15 0x9da7e43d1545cc0ad230762d0ae31d5169612d71544c12a2b8da5530b8b4dc5511692f1134b24571544b220669c751742cde4142fe9acee045f8a297f7d2d583b168571bb8a15c5513653729)))
(br 206 (k 6 12 0x968f69f92e44aca4151d609934111d5b6ca304c96593345d51264a132513290d92961e93a068aa0b390c4aa6829c8355166da065925a6d2a2a3a3aa0aee94a56f311) (br 212 (k 6 12 0x173815dedab89771a74b60987a8ca5690669b74d2fa96d5e66b4929a3a5e9fc448d85299aa95e6224448dcccd360a534122339) (br 218 (k 6 13 0x489334fc9b685774094552d824bc9ba8ca52d0a94fc7b94a5a8287b4fc97225b254c615a5834119282ad2968a9a08cd36cb4a823653642aee955c6f31124e81a0a8aa2339) (br 224 (k 7 13 0xa3a7e4cd515c4b2544d94daee13f2251554972b8a84a28d3a5b06f32921e93a0682a2aa8ce496b1243d2f4b67220ab8a2cdb105334b30312f45a066dbcc4499a7e618a525c896ca7243d0b45d1b64a2341) (br 230 (k 6 13 0x5ab4e6582e5c9712caee365362e47152db126ea5b0571bcca417e6d8d94aae379a697994a7eb497b0c4cb2d6a3111a699a965e47b304c9bd8a9b051132597411534fcd387a06829052fe163da2b39) (br 188 (br 136 (k 5 8 0x19a8b25e6d0dadb20a5fc0c5f99a82a5e6da2f7116a8294d8ead25d65a9497d3568295) (k 6 15 0x28b815a47754d42d896554ee226661ad2a9aa47ba0ca4b8ae45de522ef29a6a4ea2a5a8ab04a9b655112954d4587a4e81a0a5462b39)) (k 7 15 0x414a1a6a3aa8ad2c4c45451b244b2a548a1b49922a62238d044aa0a1dd426ad53444ca51d3f2557e0b9415445a283652d45244429255125c9415451125eb9224b25c541bb88aaa4d944488a2537290d340e1e93a1739))))))))
(k 8 13 0xbd54c85c5c94a8a88a73032065db6c60953a0aa28887442e2e44539818bb6de443057794a82a8a7288904a08c950aa29c8db5e6222f5036ca6c1773354c938b91742d276d9a62f311416062a4d940cd35eab445db645e062bb0345d4b85841c5cbd40e36bf08aa2ed0a849127e8baeec194897a0a7fca6a20b593a5e85b6c564cd36c954c94d32569564a95a97763667031338daa62fe06659b71788899abb034bc6dc2e7385))
(br 149
(br 194
(br 136 (br 168 (k 5 13 0x115334a534e2e81cdc8bce533147c3a6e326fa96ad36d62d810b511333c68d95a50a2d536ff) (k 7 15 0x2cab8d1c24266ccd475c8b1abf3351dfe324d94156536a65de499c8636be855ef3031835d4db2def236f333334e6f4d1330b93648abede465afb71a6cfc3fe8e9fda4b2a6e59da1414d932499a17995e69ab4d4c3035f45d632c73f4de9a536a6a3ad3292d6b396dab9375a573939294dd2fb1a7e2949732ea739)) (br 156 (k 6 14 0x22a81a16c93648ba4e81a16b92668a9b2612524494a99a1693a0a8b9718aa0499a5293a06829578aa4499a5282a069390585a2b811631ed293653b8ba068ad4521) (br 108 (k 4 6 0x43c5ca6e5f92a30e0b29) (br 168 (k 5 9 0xc929ab6a531b1830f192b6c5d450a2ca59260c552d) (k 7 15 0x29ca6e0485dc4b4ada204d54152914a44a66ba2a5293550526527a6a5b2120a2434d948a6c86ba2f3215c63a11329b48a15a5714fe8a5e4a6cce5ab912d9996aae95d49ef22bb6d32c34d755c6969da8e34e9aa2ae447696b8a8a5c90565945b695d5b52f5153b219dc87a2f539490b296b8ca44a6bb1d5152d5aed2c111748a2a5f92f36cbf5090f42d17b8812e9a5ca6f1b2aea6c0d1542e42c9)))))
(br 206
(k 8 14 0x15d5454515d5f541bba3a1d51d2f68b29364a8a52a9c4414b415452128a6caa290b06d2304c2d5941595294e622a7066a3b69448c93d92149d118a84ac454a18553604ff49d4560cdcb4a7e8aa42515154855160939888a99a7294448764b2c2e2c12a682ae854d065aa29928a8a0aa3692a315282a89b2546d33f1531deee4145a1dd5337b06522176920a94b0493cfd15908d90813c942c948672103a8a736964c94acaa3a7377456236d)
(br 212
(k 8 14 0x2953244c443ba232912760943212a454622a2b646ca729490536c94a72a89b46ca52955c52188a9c3065282a5ab4a72256225452d5a53990ae44a489889715444fc4569485724a52160939549415451164b2c8e91d42d27608ff46c8dd450b90a2a4fd1532440cafc869a8a92c992a29da8a1bceec10bd4869abba7eb994820542d299282ca52d49d696c951505219c894d1c2fe36949fe28f293fd0f57db95f4c999d34a6ad290aa3392665356951e36559aabed06236d)
(br 218
(br 188 (k 7 15 0x282b8a2a25482a1e8bd4d8228ac11834125ca423682a16c194a5a8ada4574a96097ab8ae421697224a5a0b248eb655114d4fee236571a0aa33914e5aa52668a54fd1d455529c91530512488a98eec14c9474bd334fd2d4e5515cc849f94a60a2a4e6e216a82d357d474bed052d4a4a8a2a94f55714a8bbad29fa4ca8ec52f4564311) (k 7 14 0x44464941549b34d1b490a72a5152506236909d64911485526cc54a8a433f0d9a0b0425d15949395a47b456224a541445924e5b2283295acd9609c4a8a424c9b249d821b6a948622304609b2a9755ad664bd1b521388c12d31120a8ab652a32490b051165a245c4c12166f5dd1794a5a5a5514b55d90a724b52f4e622b9))
(br 224
(br 182 (k 7 15 0x1175c48bd0581115949694fca5455529c8a1449225a50b49ca94cc848e8db2fd2f9490f42e72216ff54e42c913f2e377948a940e42b912f4b94a9fa2ad929a30e999bc5759a90a0a5fdde526cb04a9854cdd0f5f54148505a6899d35514b5822734d4bc8b9875151e2b11) (k 6 15 0xb4ca4c120abaa5e909b711171306526caa22648e9829fca64245e22b925264a7e8aa3aa6a5aa2915486726caa2a09152a29c9b52188cdc3fd3f5c4c194aa223ac9a0905888c145642cb))
(br 230
(br 182 (br 92 (k 5 7 0x4b485c854534642d1737971536ef2929a96c4442e9ab4a7f39) (br 56 (k 6 12 0x445212154b27248511949b264a5c9ca8377082b65213269aa5aee7b27290cfc88a72a8a4315192a50bcda47754d77949b2c1) (br 80 (br 83 (k 4 7 0x9caa264a43951fe455526ada4a0a7311) (k 7 15 0x111304c922282911324d94b9113d911bb92149e7e8a86d48445aa5824d2221b2a93552eb49113da7e4862a354a9608a42d31d6f5453352ed08f6bba2a49e7e1b4a9608c1444c9658ec889b20de971ec82c5481b053f5de5295)) (k 6 10 0x29a9fa2ad948499222c922290aa454b049c9159488aa0a454df2936551608a8a5a9ce644ca557188894b064379)))) (k 7 12 0x1455352d544d92a290ce5111151b6229095d2a52160cdc3694a60951445219b9c460921549416c8d9445729527e44521528f660882c0d172f4a95ca9c8aa42a8929545215c8a54b51554521609392e622505514e5115d592cb))
(br 182 (br 136 (k 7 14 0x99d056551d574a436eaeb3ce45c9121b57125237a54a950859f2b99112a9be992a09715060a4e505506434d137a6b0e5452d998a9a0b0426521bca72484a9a094761da42f26c99333a6a5e4a5994dcd59caa25468f15) (k 8 15 0x44a0b4d3259929b0b5e55d454258eea99722beccb434d57642456e217290d370251437ae451cde7754d83291a322b5dc0895575816092942d2d90da42d587b4af268d3f2431530487a2a8b9bc9b94a5b5112f8ea1e535774553f5c4b4d4499b0652d921e9fa3a8b9895e56954d0549c93c2e424850b45d9225d79225b22671b2d30f42c8d8b587d4c68e16b2a666cc9d83410a54fd692e4d987a4e818a0ae34d8b8c9365698a85ca9aaeca52742e4339)) (br 101 (k 6 11 0x8ea5c915c53f4548ac84c0922a8a42b90a9255059494aa8a42c127245652449825cc440f65ad05516d8ba43a22c9) (br 155 (k 6 14 0x8ab6260a83293648aa833954445d9a829b636d0345cda182489b244afa5cd3529505517552b112d2938ff49d829fa2b21) (k 7 15 0x2facaa9a7fca52d47452ebabaa7ea0a5b2154454d7d4ca531117588a5a8aabaa8b64858d0a8652c09454fd2d488d360aa228f692945952d4c96ac154d334e5514fe424e5b227ca6a5622b92d29f91757d8f2433fbb8306d32928f117fa3a13f0345cbd2a572a7))))))))))
(br 194
(br 144 (br 95 (k 4 6 0x2671b15152d8252a2b03) (br 77 (k 4 8 0x24e3da7e67a64a727eb519f17) (br 32 (k 5 11 0x34ccb36c5cca7574e64fe6669c6c5d99669bfd274ec8289994a226a95952a72b4a2b03) (br 23 (k 4 8 0xcb34cdb0cfb18cf999a71b49d3b22a2d51303) (br 14 (k 6 10 0x12d4e5511535d10281ae4548449ca84698b2a951581de422e8334e3627f1b99a764edfe4ee4e222abaec64abe0689) (k 7 15 0x999a65db2cdb14b8b87320e0a0cf99a2f595754b8e8cfa3c6c69cec699b65a421a96a533e372f1b69dbfc52d1599a772717293a222cb5d45d33529050b5aca644ca2e99a9512b49053562b030a9304992d4b28b8c12d5334fccf5c867b04b92a6f25752f3fd27206b523a819fe93ccc60c5d120b)))))) (br 136 (k 7 15 0x2e6999a61325a9cc4318c8358db71b4bcff29aabacf0b1fe9fd4c26e362ed9646d634bda66d897b4ccba9c5c5fab26d99a4a9294552d4e4952a56a4b54e15fb1b02b6d454d54ca8d65458b845516bf1ac955ec3396edb2ee6703) (k 7 15 0x14d4fd15685420bfc0e96a695b0b2bb534fca9a9a206b256c5d1d608699966dc5d053fd2748ca41b717414ff94d4434d638baa69f9b645d2933d1599a5e9391581836d926cc5d274885da064cd032fd926d94b6cc5ea339)))
(br 95 (k 7 14 0x93a5edb2a6ff16a9994a82a2a93844952db5ecbb24252a64b588857982c9a3e2f03222649b2908d9b18cf99a071b2826c8bba968bca5416085ac0ca988c2c6d9fe444c93652158d338d91b4cd172f61611794a0a6ca22c14fca5456079d1b654dfe485152d490d7447a7f1781929504c120654c461640c81953114863791) (br 86 (k 6 11 0x28a24cd3cc8c1ae9031727ea927e49aa631b6c549b24bda6bd0db94a724a54566a2282c0c455b25058240e23bb) (br 68 (br 185 (br 200 (k 5 7 0x4e515272b4c8499a832922f11236859117fa4eaca3b79) (br 206 (k 5 10 0x4fc9cd74b5217411539fa228a99f175ac949b28da2a9caa25a53f4551b9088ac849588a3b79) (k 7 15 0x22e82ca4d949d1b475152a33911b4e5279fad25462b2122eb5c44a09b25c92949d1b3651560aa25a53f4551d9085d9a65ac849588de494aa28a9519c915306424862250493a366ca2ac154521446f3cd13f998d94e6ba42e822238b29aa9a22a13562e446d62431b54cff49c88c2cbaa9a8ac0ef3c113945569908db64929609b25ad178888bca5053251d365392829cad2ae93260c855111d90c46f3b5))) (k 3 5 0x8ac8485a06c9444d9)) (k 7 14 0x4853f33c4469a9f94b8a99f17252b511590a735d276a9a17412236b09150551648db40c67a2aa9152810b2912664222a67c5d6b889036c81bc5cb594a36a2c992d5429b11590a526ca7ea69823054d5ca4ea986de65218899e4844cc44c927ed933d3779)))))))
(br 173
(br 92 (br 149 (k 7 11 0x13b2173528a709931d23ab194d4dd47bb8b340d1b4146ac5e9640d0542e6a4150f42d172ba414bfa2aeb772662feee6fb6ca4264b530d2a546065462e5755126682a8f4db6c444bd4b8794b81a4e82a1739) (br 95 (k 4 6 0x22e9fc6d0b1b29cc0cbd) (k 8 15 0x10b46ca8a8a9cc0c217356656642d03369525e860b0329365513851d4452a89085a566a8b91b45e0640d7a2f0a99aaa68b9454e6065e840e6ab31b448aa4a8af488911546129544904217738b97a4ecd34bcff42d664e6076d1114a62e54aa64e5299f917575338193f0cf4ce3685c5c94a4e64da723e2e8dc0c84aa4bd11b818c1a562e5497a0b206859a62a6361dbc93519649c5c2d6228da2f032f45e2cc85c5c8ba3703212a92f483850cb28c938b952545398197aad))) (br 149 (k 7 15 0x11d0c13663ab2d04a0d150545451e5a8a905a0985456a311216938ff88a2aa2ce460ecacab0a8a92a979b654eea8292f36d754145a1b6c9444bd364e14d8e125e8ba8fa33794569d894e4bf55d055d6ef29) (br 109 (k 3 7 0x8a95266c44bd30529) (k 6 15 0xa35ac8f32d4b998d92f46c98e369da17173fd2715f99a16979fe93d4c4566693a3669cfc5de8aaba8ecaaf21b3174cea2aea825454716a70a6e5252e7303))))
(br 182
(br 80
(k 7 15 0x153b2b2ac285ec3cff40d0b45e8a5aca5050cd41653151b293a0685a2b390ff9ca831122e81a66a390321e169492951ca54544eacea59a70b6496a22b114259a4e55146d094a5156c8b5c4541425825ecdc5d9b240d0b5395d5454519a97ce48bc4521b98c12533f29a4a67f8b32c5e40d7e34d1740c7b1291ed0b599a655a9c4a5824849566952930952958270aec94a8a9c8c990a74416529cb6656b9)
(br 74
(k 8 14 0x25b5122e5a8de84ca49d1298baba84b644c92d6a50ac6a964ccd346d0b848de5aa245da168184634d0b40d121bcb5658bc42d3b40e528ea8a4a55190dcc2d606bf093ca5824c9724a5454bd1b475c2565296ca2a2bea0ab2a9c5cdb8895346ca945d3f84ab451c911dd79949524c8aea5f29415c2504994a5156c8a8a52c1334e1888a8c455d365055a44cd7951d5188cb5452664ee172127e59870996c332232afb33264b545eee54d475471a32cb324d0b37ca5732b)
(br 68 (k 7 14 0x384a93262f2d25e96c252721270c7485a12424a95aa0b290c98ba528e95284ce4819b66090254c446092254a226cc5440922608a570a0a30491264cd2f45aaa4e141652183298a875102a545505888d9253119ccac1762bd671799917445a6476764ee5e939214463610248c5c9f2f6164e5214a60629b115a4999b293a0685a233911199953546172119abc9328b8cd325aaba9212a56a82ca656b9) (br 149 (br 92 (k 6 14 0x14b25e6cc75453341671799a4e818cd2ce1739414a8a72a6c4453553446662af3985c844fd672fe66bc93261a2e4bcbf3356a334a9ba8b340ccb2ec936a92f2fd0342c4bd7759c5e8a54d475160b29) (k 6 15 0x2ed0b3649690b5fa5ee14151502c8da38d448a96681505925e922504916c8a0af2770d5535a582304bf70ca42962eb4a0693977386162a2c9244d98ace4c9aeec28c132466b654a8aa0b11)) (br 86 (br 138 (k 4 9 0x193175ae8a8ea52a3c448baf2ae98351) (br 159 (k 4 8 0xa5a066dc5cff4752720b1b) (br 103 (k 5 10 0x99ac63f95e85a77170849b2a34ce2f1b49c97a4f53) (k 6 15 0x4e4c2a7d5d09988922a0a2c8ba048ea82bd36c6d9a62bd262be579a65193b174bcff40dc25e92922f094742ae2f114bd2740db2b31b25454b692a66d92d5a4bcc4606c1)))) (k 6 14 0xcb8bcccbb17ad314b8bd4d3b4bc9dc9c5497b1b0e18bc2c2ce2e9f9825aabb0309999e85ce51d4a62e9faa646e061829fccd2990dcc85a06bf))))))
(br 179
(br 149 (br 108 (k 4 6 0xa6cd51d2a296c456922e7fa1f39) (k 6 15 0xb34fe666e70640cab30cd630cff2925288d1d510515670f474ff46d032acd394aa2a3a9c2cd0540c9ac5d1d949519090548672bb157536529694d88a430b)) (k 7 15 0x1331531b3fd0b0d659907031332ee36424bd699fe859775a53f81882c2d6642d1b65e148da5e7fa1642e0640d0b3e90b46c8dc0f0a5326697a1626a8ec5ca94fd218d97b4450b46d458190346ca2a3b0b0e8a32ec8da2f03179334bd0b2429fc6c90a228ba37032091b236a2c0ca77313e9f9525ea06ad2367f8bb8597a304a54fe06bf))
(br 149 (k 8 14 0x29b515957609527e9acd29e6629acd2fe17115a41775d57c4beba4eda68ea5933a9a7e47563a897123b5158d5385c84a5a42384cd2fd2185963a8a7f3915351d455a52e22e87d2d354dc9bd5c576369ad1c6593f45609394d497d1458e1e4fa434b5984ccbad5e8abbc3c8dbfc5fc2c63d912feef174451da692152d632d42ca96952428ea3653b55459fca44169a9a8bf9691d4d52da8ad22950514a82cdcff51672d9) (br 95 (k 5 9 0xcf236bb2f4a993e5ec2c2ed1b42d513658252a7f03) (br 86 (k 4 10 0x1515152b172375d54c69cfd032a469a06bd) (br 185 (k 8 14 0xd6b75f4cd2435119a710c16a8bd8296a4d13e216b712566549f48d91b69a164d4b58191b42d96951173fe66a9976197334bd4b6992127e3620b3554e1642c28d3252a4ebb46c9ca8b934fe06650f65da4e24293aee064ccbb33e364d4acaa31754e161d2668d8d38b93e1a71754e165ea062f10b598c6368b31b4a9819215e90b46c631b45dc0cbd2688ba0b29365094455128eb4aa29ac851d4a8bb34d0b2431b16652d3560a7f03329045d9a6a9a162a5218d8bb46e0653) (br 41 (k 5 7 0x46d0342c88a427d0d359a1652d1b8191b40d0b5497b85) (br 32 (k 6 12 0x1b4a92f4598da5497a4d266858b581a54939279995322e8eaf5a645cbd2a535858c5997175753f4d4a98d855d76a5c852746d5d33631c5c85a97332d60785) (k 8 15 0xb5354858a8ddd3f819946a90b40ccb9d11749e66858b581a544f9965490b599f45e93354d0b40d2a40c858b581a54bd3590b19aa8c0cbdc58a922e42d518493237a5506216b725e90d45664cc8d9fe85d44b73359619693ccca5aa65eb4c6c93e54c6c46e2e4466b0b176698d6c58c14194b59a7f033291b2527f97ad3176a5a370326aa9c2c8191e5e93e231521bd2a2a4bd27d5342c9fc0cca8322e4f97acb21642d6e45d2f486a2b305e1481a164790342d0634c8bc2c5dc0c8f0a92ee3669aa685935215694fe0683c290b0bb8d9a646d3f81aa654e1785d190b40c85a6647e8c858a98d9694fe078511933297031b282c2d661d2168189f42d031f4bd358d342d031568f266a993e85a065e9af0a46c9f42c8bc0cbdd189aa55032f5a32168da078511869a0b173fd1b22e9ac2d962f)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, false), (158, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 0 := hmem (159, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, false), (158, false), (161, false), (164, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 1 := hmem (159, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 165 = 0 := hmem (165, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, false), (158, false), (161, false), (164, false), (167, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 1 := hmem (159, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 165 = 1 := hmem (165, 1) (by decide)
        simp [hcell]
      · have hcell : c 168 = 0 := hmem (168, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, false), (158, false), (161, false), (164, false), (167, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 1 := hmem (159, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 165 = 1 := hmem (165, 1) (by decide)
        simp [hcell]
      · have hcell : c 168 = 1 := hmem (168, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2.main
