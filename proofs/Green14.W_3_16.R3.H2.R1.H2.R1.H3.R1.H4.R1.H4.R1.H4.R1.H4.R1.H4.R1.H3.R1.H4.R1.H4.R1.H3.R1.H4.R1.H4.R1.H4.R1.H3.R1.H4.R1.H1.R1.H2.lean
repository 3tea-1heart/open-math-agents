import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2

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
    ClosedState 116 238 (0x400081800000100000000000000000000, 0x15c774004000004000000000000000000) ∧
    ClosedState 116 238 (0x400400081100000000000000000000000000, 0x815c774804000000000000000000000000) ∧
    ClosedState 116 238 (0x20000400081100000000000000000000000000, 0x40815c774804000000000000000000000000) ∧
    ClosedState 116 238 (0x400081100000080000000000000000000, 0x2040815c774804000000000000000000000000) ∧
    ClosedState 116 238 (0x420081000000000000000000000000000, 0x15c774904100000000000000000000000) ∧
    ClosedState 116 238 (0x400081000800000000000000000000000, 0x17c774904000000000000000000000000) ∧
    ClosedState 116 238 (0x400081000100000000000000000000000, 0x17c774904800000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 89
(br 82 (k 5 7 0x8e8fab9116ab1364dd452ae169915e87c1c2153f338790ceb981922b7) (br 90 (k 5 8 0x1164f90ec108ad2cbb859370720631a4e4d976a30631c50b2e8813689a99) (br 62 (k 6 13 0x27c46507909a222d145b947372e290ae443e0e42d130e70f07b26c2b1cd6395a92674fc3a8f6538e633c0d6e40d469d) (k 8 15 0xa297248d845c903193444d494849565c9614e5455649c982b92e85d1050716cf45c85d20c999e88ca425d5d45b6d28a3444d494ba9e82eb0cb15c87322d574d0b72fcbb4095d2ac8a204b2d6881146e290c74af9068e8af43e0e1ec77186859cc3789344c7361a12674fc3da1e278e637a1253c0d6e24c8c92638a167b090a7e6740cf6174ee498e6b7608389ec8b26cb72c5469d21e0de6713ca71ccb7c3d6e2dc6f22c93175822564daa687976459cc4251d9296e83a04338e645aad0a6d28a5c890ae5192e9218e91d40953204da09a2e99c735586f424974748186740c9e398deb70f61cd86379060ad264bb050728d3a75))))
(br 129
(br 146
(br 82 (k 5 9 0x11626d86609625ba3c618ca5b95122d1e16e6d60cdc4fccf5d9162dd8627d371b0fab9) (br 102 (k 5 6 0x11b1333f23ca31165d9262fd1953d46cf1729fa9a102cf265767b) (br 78 (k 6 11 0x1824ba4c732c48328c9b1864997e1fc499374d4fd6e30c22a4c83609626d17e538875a90b1c5828b09b1cca35b92e81) (br 62 (k 2 3 0xa32dc85) (br 58 (k 5 9 0x424412450a6d1378485ac24dac09221b49116d34a68da0c8b52094d204aa505224d16b1d) (k 7 15 0xa24ca3c5558da6ab22a8852c479b69231b4dd2920442c7460994474d08e68da14f628a7a16a5d9ee9a11e409a15ca159e1c52e329744f8f66087f5b9325890254559105950c134551b6afa5469a305a1ae899206aa2cc24914750a6d))))))
(br 96 (br 78 (k 5 7 0xa320c6792620d1a234e285a2c95a6e2367abc9f62de326d) (br 90 (k 3 4 0xb91173d1b51d) (br 82 (k 5 9 0x1265d9548c9730b0833d93e5dadc8c82d194b99c93e1a31b194ff2e5392e90e8d) (k 7 15 0x452649eaaa08984a2e6309230a2c9f9a84d186ba61477464b927c8a4ad194752968a344d521b689a2e6ba31a9c8b31b2e67a8e8b918695cd4452ba8ca9a9ea3ad146974574ba0ae8b13c451767726494b451a6513d554652888a4c84a6329c9099e8948ca729e9751a6d04d5569a36a3a13e4f2fc8728d1a75)))) (br 91 (br 137 (k 4 7 0x10ca724c8328c42a725ac54a5) (k 7 15 0x26c9311aa6cdc5356d5051d485fe9495d4e484d3468a528d2766f550893e8f61ed1a4deaa454891ed6a4ed84b90b98da42949372e51b275614e54d95d242fd3f8da5290a574309f2fd1556c61ae29acfe369c94d4fd5b93a52225850bb8dd34a528a94c74b0a731595cf4848fa2348f3d93927e7e2da1b66e4194e85448518ef4d4f42ea724f8ee7d106849b4849868d8a9391749f5293b19)) (k 7 15 0x5291abb29cb12d49fafc8e8f64e5274747b9f92e6791d8a9194de9aa304315ca724f6f4fcff6193e1f661ad4a32959e26ca33459a294cf5888f10b429328b22aad9129f9329b1cc67a8d7e5353f2944fd1533e7a50e564deaa85464448ee67a8c9f94e7f9398c9ed761193ed764fb3ca528d731b))))
(br 79
(br 85 (k 3 3 0x1cc4c91aaf) (k 6 15 0x11b5b91a6697e5895e46caf8a925839cc7f15e2fcaf8585ac2ce68b08f609368319a9317e578e60da3e9c485294429fc5c9fe3e98cf61cc7f294b12bd3608d8d88d3991ec12c4b941926fb))
(br 104
(br 141 (br 90 (k 5 9 0x20e474cd4091247a8d0b0929cc8ea8d6e52a6c8b) (k 7 15 0x264a71461cc9928e7a41c5a858734dadc22d8685b040e6b749c9b619b4b10a326c6149c51a0e735f8a314d1854b42cf6915594e1cc7f28d6e30c398f641a8d0b6087358a342fd1a4188528c9b42d6e2149b5895e7d020c8f2249b6199d0a4648d458fe578c360962a50e6579155594a53962cd)) (k 6 11 0xb70ce4b8e6458fa22d1ac30faa318297a4a5596e305072de2a87a4f13097455464c88ca4e8d608632360efb09392a8660a0f0b))
(br 139
(br 64 (k 6 12 0x2bca744c89a2c7d94e7310a29c8b2bd1e4caac8324c46d7e5a96246caf2c4ab6697233d0789a8c3f8e641846a0d2524e0e16a3791663139a194a8aa0e5354c73428a542c7f4c88320f1b3ed46bb) (br 54 (k 6 10 0x11b41c41cb5da8d44c9347d0555d8fe42d3545c944ae3627e9bd443bc864b6d0fe13283a34619273544d173d27f19) (br 49 (k 6 9 0x214b522c990ba328993e99a5251b5908da2d1a3a88b2c56a46d2566cd423d166f1f685a263e8ea93) (br 44 (k 5 9 0x23c931cc83982bb43c7f0ba49a8c49956619766696a19b0b2d4c34654a41d1a8b) (br 39 (k 5 9 0xbb0fe46d642edac4194661a27351764b11e61a26a51bc3eea28c87320e1630c7da8e6a52e268b) (k 7 15 0x1132328b2bea8a8685a3228c99295074543a4e51543c4f490c38d87f43d1e6089d518c320c9328c9eb052544d1619ea3116c10e9253044f350bb7da1626afb24b0b30d164d50b8dc8439a1e3f907305765190b4d5851f4a696a3e93b615b5252bea8a6b3d17719458c4558e63f9765187319e8324ca32568cb0d13458ec41cc15da1e2fc3f518833f89d23642d564ed249ac953d4651645))))))
(br 144 (br 59 (k 5 11 0x20e95883c944cdb483137497db3428cb95a94a7d16e44a751d0e64994641935465868b) (br 54 (k 6 12 0x2dc8390745aec8aa0e494c141d2945c2c2ed9e17e55d4ccf45c6c4e4996693aaea9a10766aba4ea064a1765fc96da60a32fb0994da6ac3) (br 49 (k 5 9 0x2d45a9f42e96a3ed351d10b4c95643926146cf2567b216971065aa247d9625ca4b0745502cd) (br 44 (k 5 15 0x6094e5597e409729d13a5c93475102b55b4a516a4ed3422e0e478fb22cbb51b351d) (k 7 14 0x28d9e5291b83d4c28c838d8c6871b7a2acd19a42a75f73f17614d362755641d152ace649cac1c59a2e8fa182992ace607f4ca0ebb33cc141926264bf24cab305464653561a2c8d98224d4a475321768ea573f146cf455023b05d4749d1947d4587da568dcfc51b3c95c1d151468b6687d972a31369aa168b5a914558e6418b75d85d1f44c9cc5da0d1633c42a2c5897260becbb519194d5864f))))) (k 6 9 0x4951320e89abc839830f09b87a0f4b14985a32a5d153f1296092983c54839822ecb5304c61828d264e611b6d0c146cd5196182bb0ca71fe271b)))))))
  · exact (br 102
(br 131 (k 6 15 0x831cd372428a892a5290e2d7758c4a6165babe36455499da32a31495451951c4d2b24a4fc9fc6d6e2425a9c52542d195e92d4fd1b5cb6c4a5492e35157d438da5a8aa3ec3) (br 138 (k 5 9 0x266ce8d943415252f2522aa712654da4cac6fa5f1f) (br 166 (k 7 15 0x45c6dc9d0b37d2f2664ca5e6fa171f1b699a164ceab3746cb3a3e4793290a928c949089c8a828ca4247e92b723690a928ca3ca4a673a4665e234b949c9088d91bbaa3527485992e6b2a0adc994beab2b24e998711e493a6699284b5558afd0d5b59d2b8d909505199b823cda992fc9f2bca328481a66a563844974691157325) (br 159 (br 143 (k 3 5 0xa325c9926725266df) (br 149 (k 4 7 0x286525298dadc93a86994bd25) (k 6 15 0x49d2f15585c846fa5e61ca45b94617f5f8195b53e9654529a198646db69da665465e8b86fd454193c94566366fa4b370b7c48e2baa4a9785f9465497b0342dbf19))) (k 7 14 0x36d2526cdf28d130ff516861ff432e89244d2b3d92b479134ad321250b44dbe8d8439276faacc713693a171b1271feb2aaa828ccde4a97a94a19331e4939747b4271250ce20bf81d0d2d426ea4348f9fe93a1a81d0d1e21b434c84494b030c74a6069ba170949e4a425274b4a8a52b2a5b134ae5e4bd2922ea494b25149af941bda4f2b4dca8a5ea2c36375b)))))
(br 94
(br 146
(br 132 (k 5 12 0x10313f4ee0699a5e8f94985aaca4ae442ebaaccdc4bd029996a85ca4292a54fcc1a194e5fa6f1b) (br 164 (k 3 6 0x3793622696d296b1b) (br 140 (k 5 10 0x1024d977b7aac9fca53709136b4a71156379339b9e4aeae426d569b972a5) (br 148 (k 5 13 0x518c2b71bd5948c0c859a7331231b2e4ba93f40d22d287a712d48194b99a7a99) (k 7 15 0x27b1b103cc9a7332865fa3e86a6f2724eb7a075d0a5a7a97c0d674fc3b5644bd3d81a4f6f55856582ad99f4351d334fe3656d1b33c5acfe1b5127a9ba1a44d6f2271b436a3811be4fa3e296bb8df03b7a7e5ca6e23ca8aeb435563741)))))
(br 96 (br 140 (k 6 10 0x7f95445134538a71ccaa1ea041543d409c42aa26aad224594e6d0e67f9373fd45409e420d566796e4b93e8d09a40897aacff4dcdaa5) (k 7 15 0x3fd1b5148da5f914f581236abdc49eca5411fe9787fd45295059d2829492c3ba4483a183ba4483b39665143feda9ed44b3131b689a1614e9ba8294d54a0aab9d1293fd6e9de153da1a5f1f2364fe6ea293f46c8ddb555948b6cb6b21ff6d0d59d5564307)) (br 76 (k 6 12 0xb3252a2a36469fe2ba4437936831158d96646e865265f2b16e6fa5e8dc34999be4565f1f0a320e1646e269590b599293fd1b6998707) (br 56 (k 7 14 0x276466a2b34fccf0f62f9122448f2248144c7d26d668aadc4b6b6206b351a7e67a2b2f10d598b32253d8191f858918999e44e2adf2b624f3f226569b8819ee2656547678ce91eb3aab498ac6c4b489b7cac8b34b4554645519488b330d4e2cd3e4b46fca5151be8ac86eb07) (br 186 (k 7 15 0x41ca8a16df06d44882b713717cb9a0aca17341ce8b9aa8a19bf3341d1b4b6b284aa286a445c91f4356e41cbe1bf3745aa26710d456366fa0e9f23647889d0d0d5192b25f1f3385192f215c45192f298391b41d3e49) (k 6 13 0x4b93617cce4f96e7d0671ccaf25c9f3eae4439364f907465095296423749485093e98414a4b164553e99423d4a6d0a32bc9f3e91b33d075c9e4a4a4244e36978ab6fa0e89))))))
(br 90
(br 134 (k 6 10 0x2dd2f37c5469a545125459e83c6c5ba4a979518da0e42cb36fcfc5194d5b9be50d5749d835be4b032dab193d81a4f29252a2aa25e56f167595b52924e7fa37513896d6059128ea8a9c5f2e69b21) (br 146 (br 148 (k 6 12 0x742cd5e43a0442d02b91365920e5d27e524ea610c13a9a44784b1dc613a9b441cba3687a545493a9c443936a1) (br 168 (k 4 8 0x1b689aac59d494fe96b789b6fa4f1b) (k 7 15 0x93a7eabe3481a6e8ddd442cb734ebab3a568f823d3da197eadc5d2b59e365bd3307b99576064de4f5912756556be9274fe6f8110359cdba693759f0246c8147efac8aea2e6ca40d674deb30904daacb98196f2e53f848ace663749))) (br 131 (k 7 14 0x11a54cb51b456536d0a692f4359edb212165b9a64844ae871b2532db6d04a2a2a3737590de41c6da5b4b92e8b7a6f6d5dd1fa6d241c6da2368a9743553682b891546c90a36bbdd449948699bd4b5dc34cb359cdebba96717151f27e5c94b56e365d26e8dd36927d2562e45f90ae21135c8a5cb53f4ae365d536939d) (br 143 (k 6 11 0x12da4a7aaca839d33adf4bccea7a136ab515373fd6e4ae5e42dbf4d0fa6fa5e50d3ecedd428cb334d139eb5213da0ab3435373ac1) (k 8 15 0x23d292da5b6822e5373392da4a434d0a195e93a3ca7559b66997454a06a5dd4a2ab290a5271115294ba565214a4e25b579ba8cca831b156ff0a5acd145b5269ea673748549a6929524a7a1adc8d8a5c6c81a4ae25b53d5d6532f10b594a196650d652d6048dab771b694346e52236a1db68214eff51423ca77fc873a2065cd65299eb045249eada5b6c67b8da5e4556e5151b3fdbe4b5454f5815e559544e24bd434acbecb48d95b2956e6fd64a291533e366fd073a55cdf5048d8cf2cedb292dabca3751ba84cd374b467acb036d286599432913746edb4122aa8cf4a186a96a8a9ee758313)))))
(br 62
(br 82 (br 76 (k 6 13 0x30c2373da4cac61c1c4bd3b51b221aa7a41e831320e28c351dd3da48bc939d42193661a0c46e2646d43958c3838b737d07178c341d6521) (k 8 15 0x5546f8bc4b6148fa0f414850946447d135b91e485499787b5d52144e364552d313214660e6f9241be512375996a7a25a9f9ff07a0b028ca124262a11f3fd2ba1a264865e6fa0f5d11b37e9290a1315c492b27f0747c8da568f91b4560f4120f2142484a5e83c66ea5d276a29455c55b5649f9fe8ad256e979be2bcb918e9b972a297f2e53d2ea5d4b6825e51f4f5594b6e2206c74dcff2e69251642b74be562bcc34ecaccb4df45441aaaa2c8461966bba3f498381764e81add2f41e334d)) (k 7 13 0x26d2e4c912b720e38a9a2192e4ca8c5b91251a0e4ca84cf31c20eb74c82fadd0726542c30d23aa5a1942f8c383913591a521465292e87b25d32a905b90ec334cba41c9344d030f2359274d2a52e36d3eb9))
(br 58
(br 70 (br 76 (k 5 8 0x12e44a0eb72a4bf1fe1ccd248a42c121a89a0ea49071ca4223eb2b049741c83bfe52c3) (br 56 (k 4 8 0x89a32c1186b726c9f1564fafc55936b9) (k 7 15 0x12b44c4ac48942350e69a1b543536508d4da4492e94842b719e4ba3c46d7e5cc1c4d85f4dd075fa2654b7c618f63f9064399e5f87f6d92920d815c4948c2488f31921294c7d1355913424c31423ba456e465720df8cb02a8ae284b6c8b252ab34d3e23d2ec1))) (br 144 (k 4 8 0x10b50d2f16e41f121436d51555609332b20f37) (k 8 15 0x267855b51b2868dcac6fa871f22b070975371a27f0346eeb2511b266da44c9b27e8bb1c81a4e89dbc26e8689c6e4a49e3e83d4447d175bd1b92a0e16695a369bc951f22b07a0e0446d2f266269b91b50e5683de4266c12871f37c6f9831341e83710b992a262a3254ad322e551516361dc6133e2b4918297a4a164b947e6630533a28f62569dc9d454781bd1ec10de4dade0683c6460a5e6f8c4aac81206c72e51b08ded4b9c4b334d16e63a37519288dc96923052f2bb2537e6e2074d4952f24a53d37aeaaaa2b063309)))
(br 54
(br 82 (br 76 (k 7 13 0x5d1ac871339293342e3e838b3179dc52732beb22c6847aaa598f51fc091b40d33bc8b79bf1b4cd03ac91b44d1fa891517cf48d99912b2cc9b1ee055d92a3e46cc747ea290c9c2dd0b3b8b350c6b1dd1f5464e91) (br 96 (br 144 (k 2 3 0x99a172b) (br 132 (k 4 5 0x4dca714e9bc649b8ee539031f) (k 7 15 0x2828fccc92c0c6664a8fc9cacafa2f759929256269a333597067aaa9855557d6277ad894dd2c6c8d96723eb28fcb42aab1adb1b11b47b1cff95893abf5924b0b9ba3e83e049e93d28626838498fdc450d5b42e3663a268fa0f5123e36cd3938811bc7fa3c47b1e0719))) (k 7 15 0x22697aeab71274f56e67d0d1b37d070c8a9f1f46599106495b88f8d8cf2ce0e6fd34535434bd6e44c8f8d9136f8b730cb3838df0e884a9223c8ba0ab2b72571b37e7a5d048916b34dc9b8a0964672448159b1c30abc6198f1b4783bafe47e4e913124dd1b1c885a376f50ea2a096423c8b26cdb2ad37aca928c984815b8b32bc59c2459d25be46e0f25))) (br 96 (k 6 11 0x2da5d5434a6aa9e8ff20d919088323e3256d3719c918f8a5d0d1f89aac61a6e898e65b52224506a1) (br 99 (k 5 10 0x41adcdf174bf25ca923c2de9a67a84899364794299) (k 7 15 0x40c9b9f853a330da6adc53b7d0725c34d6e991224593653932a10489756e4caa41373f22447e7e7125c4ad196156d11faca330d489534d5b91e14d8ca3e9125dbe3fc9b0737f8aa4d89748add32ab33c4345bcfcab2e99e17186ade9a3891e1234b6351326d1f4c8992860ec3))))
(br 50
(br 60
(k 0 0 0x0)
(br 70 (k 6 14 0x484891644b0342deba5c906311be83a448389416e45acf4964579485095665b9d186398ba31d4a30c5092d5219d075c85b8a551aa31b2b32d37d0948907750b728ccf41d227120e4492e41d2299) (br 76 (k 5 9 0x4dd66a316e16e3d549dc635555764aa8a43271465464e2164d21cee9118683) (br 146 (k 6 12 0x1594fd195254154434e4e81a7e6f8db40c63c2c7b37e124269210eab23e89a7ec7a8d74a193fa0b628ca92a8954574d399a064cd1ba893fa0a3240cdf46e137527e938c746ea2ae9515d6138d) (br 186 (k 5 11 0xa323c8323e839434dd2b47e8290a1241d1fa892f41e325d11e6f8ba5459d4652235) (br 196 (br 26 (k 4 7 0x2dc7b23c28d07aeb6aceb1a5d) (br 46 (k 6 15 0x46579504465415250323e86979be83d75212b30914944eba83d4483af2aeb521670790a12a8b3b8d19da495da0a1315) (k 4 9 0x83b0c459424781a3dadcc72363da0eb91064d))) (k 4 8 0x8fa0e8ad042887246e832d20f5942519)))))))
(br 46
(br 82
(br 92 (k 6 12 0xd659a4c1fe4a8f0fe8323697a0f79485192060ce418e4291656e44e36839594252160a349098493a3e8483a1064f27cfe5b5854f5494855289) (br 99 (k 5 9 0x8f92595a6e13f2b8da3c47d1e6b44c2862647a3e7707321d22508d2b3) (br 89 (k 4 7 0x5495e4c9228f26e731224591292867979beab) (br 96 (k 5 8 0x2851f1dca7124245418ca561263eab2262852195c6c5094eff) (br 103 (k 3 5 0x8ca3caf41cdf) (k 7 15 0x61c951941c6194e28cc383a7a2448b4854995a271b0912650761a166d9be20c8f5193e53cdc46d07459be539266d9a64fbfc7f85947cee47aa448a369293251884a42485528928428e9284a3291112188825488f48943590d623d2250d0435906995baac51a0e1228f20d6eaf))))))
(br 96 (k 6 14 0x18ea5d9d21466569ba26ab0ab21926a5a13430c35596e5c9231f0d683a862263ec093ea8a429923ea327a8c96d6153d94b6aa1) (br 131 (k 5 9 0x252a4c6c48cb48733d210598da5ac30c38d9a6b9) (k 7 15 0x2dc4650d5bd34285214a65686c6c96a9b2f37c1c5224386d9a68fa1261a5eb721b1b18e8fb7cbe2891b50d2f145733f0a923c99618a920c7907647b0d095b87f27c5b19ca95ca2430d09244b98d8b9979becf))))
(br 70
(br 76
(k 6 10 0x439febf2ac23eff24556c1182838c12fd07284a97f8ffc78c141ed6c30e616c6720d863049748936b7)
(br 56 (k 7 13 0x8fadc9f146ad8adadcff559ec898b66d91336d36971466994e4b9bf0733c39956c318617922244c3484a1986a8a531f23f1310319558db46c8b18c8324d0b21cd34f90722f136755547c8f51b0413634cc38fa269712e7b2128913e735b8679e4918d85b555909594a63e89a32ab2369f60a0eb9) (br 96 (br 137 (k 5 7 0x14b6747cb6a7aa112dda8a559c85a86da9ed446fa8b19) (br 143 (k 5 8 0x34c5f89f479122fd6c4654337ca36da1737109558811a5195293eb9) (br 131 (k 5 9 0x10b46cdf11eb3a86c2cb57114650ca4296dada942aad4519) (br 140 (k 4 6 0x42507434dc5093e51afc81a672b) (br 148 (k 3 5 0x16d2e49f25d3d) (k 6 15 0x14311b534d65f92f5351e20d3ba19436d0d45b4d64786bb514db6ab641e74baa8a2e56590abb5515b81cf42867a286ab812ae8dab649d039ea1771)))))) (k 7 15 0x12e1554ab711f2f21a5655189c6cb7aba4b92da5c1c5b97edf0c3519214ae36236c3838916f91b26edf6392b21a9dc6c33a77075c8046eb550753d00a590f62f9227904fae4f20c90714862528b944942244a11e4721363f94e3ba443120e4b9e4a12248a424b9484392c8d56f4d))))
(br 14 (k 7 15 0xe6a2956b314192a3283a42b91bec705534d1e5392e29cfe2169096509418d345b0441cdf06b19cae17c67258deb72babaae483a139d2483f96f072368396f2ba6883b0cb30d6338de2cadc51ab2a4a1234ae64a8916ea1172154b32bc4db1cb9928b737c921be8c965090ae2f8863f8d64fa3c41ae28ca12b929d82810ce19d1211245accc1348c130d0699) (br 6 (k 6 14 0x5c8b9929821fc8b20c9a6906a0d4d220855c94c127c692684d30a4462d5734a641a8a720c6b26884a335d5444da3659a7c3537a552a2a0e364a28a4d42519332c0b1b25ce89249449ba93281) (br 38 (k 7 13 0x1071465595e5ca24691855b6864665e838498d9076fdd48d8b3839be224915bd3484a32a0b5aa88448d35142519506ea1e91931c8ca0f37ae95123640d071b251021a69f3f91612e84d0d67418c322ccf08e4b9dc464b284a0d222048b464c224542c110631cd20d6910f502188af2cd1299) (br 76 (br 144 (k 0 0 0x0) (k 6 15 0x2a8a234b8359764a08abb96c5a9041348922884140913990822dcb344923890691248123869244e7810c7408d3791252a89234d44105022dd1349)) (k 8 15 0x2e4af2363398657aa290a24485126126e558e690964577129e85c9a489ac884b42811a56d4f6320e5892269246d3fa088146ea2564ace14aaafbbd6c48dd25192db51424aa60440d046196751c6c9428d6e6195e4f51f548b3124c720e90a32b9348822e4df10451a1683966579526fa24a2152892c8b92bc83a1290a4a89308354944251992964639a54548d3423c831eda62a8732ac83106931ecb98586f27ca71465793e8f25d0220ca0ae2a8a1227e93d05194264a590d42ca32410594194e811a616435859a5221dc156b2566e281464c2c1))))))))))))))
  · exact (br 146
(br 102
(k 6 14 0x4cd1b42c81a3611957b0f274850346cdb4d172b0a82a4899a5b5958496d06b640d2d4ced28911b49d2dad92799a16a514d51d5b93a6690a5c2dd5656d86a1937536064857f4a5278dcfd07)
(br 137
(k 6 13 0x11b4ced2c9a0eaf1bccf4bcaea5a85d9c53d4999a7a5ea962a66d16b3d2f64e2a6a52d65ab3129526669ea36a124e96a365ea530d)
(br 157
(k 6 11 0xc126c9130caea94a189ee0557574a9da6b2294bd8cc9c93cfcac8bd566ca2b2a1a96172124e31d27aca432d)
(br 147 (br 90 (k 6 11 0x5ed94551568daa7415a5611a45356143703112364f90d0844a8f49f57d6440c732a6b0a36d34793654e8650966a50b346caf33d1e388b350cc1287599e95996a1ab9) (br 94 (k 5 11 0x62d0d157506a68da1b692b2b4cb46965aaaab361574a9a369bc645794a6998267a7f21) (br 74 (k 6 13 0x162528c32fcab4795948542a19415575ac691156543ae9b447932509433690a34d3f216ba5d147c5a872d1729b8b926f165668650959286c33d) (br 58 (k 6 12 0x22ea1a94119699428da7e8511148526cda875d5297434922067c0b32b4d35192a69bc854152831d4b11486ba6d172b49230d) (br 54 (br 82 (k 6 15 0x99ab74d6249baa68dd65954654118e8dda49bc844df028cb12a0a4250511aaeb4a3ab78d0c1a998e4fe6f5d2b32d0a150eb246ed33d) (k 3 5 0x2329130448a84b1)) (k 6 13 0x5d1724f93234eb290c34509825885d5ccf450966a1869a369fa1451d5b6995e9fd74ba166a1da5c96f4a6e658107a608a150cb342d655d9e99d2838b1594796e56e22b350e5aa50accb54a65)))))) (k 6 13 0x26ea9ccd1725d4b4fc8da06aea9a46cb4c0cbd9e825f16a5194bd2d4aed9c52ace5a2d48da161a111869830345d2da7ae4437024a69614a9b11ebf97eb734e0634e0e8b88c9a699c0e9ec3)))))
(br 131
(br 157 (k 2 2 0x13f27f15) (br 137 (k 6 10 0xaf14161942ff33c56e96aba66a49595268a52e6f2d066a5b9d6bcfa5845925b41bcace50c6c19e7d284b3a48bd33561a2a5b15) (br 127 (k 5 9 0x8b57c9350caf0a950d1f99854c867e2a4b757d4315329153418db0c50c7f8d84fc6c73a592edb) (br 102 (k 5 9 0x22c678d846cfd2e2dc974fd1f99853aa4b757b0c27cb78dac6a58fe9fb6c459b70b) (k 8 15 0x14316a235825eb4cfb2cc55d4b12147a2e8fa5f454fda699829da79f28629da78b1a77758c17cbf49906fb8d8730ce418969fa66d33ed2eb91825e91a2b28d2553314f1b5ca440fa5ea5a86d15a6516367da16af12f2431f56d456995e9f93754d295151f99886a52a98d847a8a8da52d357cb78a8bda9a38abe549f46d2f50dc09152531b16ea1cceee34c94a8b334fd2d21a2bec639b031b28a5bc56da25aa2b4d5723e90cfc4fccf4288654e3f3328a29dc920c67548bdc0c6eb2c3)))))
(br 136
(br 102
(k 8 15 0x46d331fd03232186a9d6e5a998fb909334b6d297186a3a267d95d81a3e2068f1651fad863af2b0cb5036d6d2a51325e44fe2cfb50c970b999af2add6449ef2ade9cc58bf2e5f6a1dceda56d3729cbf94ead9727b24299a5c6d1a8af0c38d91657a067b25cfb4d1f68f94d4852da198b47e4e2c3215752d8694d8ccfc1d471a68f23e90253c3e94a69edb4d597225b70254ed252c38b1a5aae74dbc8b6d36c21323e96a52d8642948b696ea50d43eedab12d66b15)
(br 137
(br 158 (k 3 4 0x11b21a59d6ccf) (k 7 15 0x35ad09b6d2de969d291bba927aed0429f5d99b3aa5a372915da0a528de3494a34576668dcd45c833d5753ef26b2cc59d6d4a5a4a7aa69ba94fa2f245ace6b1f52a5e4b359c7d5acb45a68ea7a9633e522d65b0d))
(br 127
(br 158 (k 5 9 0x2678125d8d1816369a4bd2d5b574b1a66aec0cc785e9ba66afa873f) (br 134 (k 4 5 0x1632c657c9c2d6073f27f21) (br 174 (k 5 9 0xa3a5ea1c0c90d2caf2bea39432def248723331bf5593681986304af5bc9ca6a52b0aab3f) (br 198 (k 5 9 0xa5a7e3054d908979394a8d0b52169a5d2aa269b48da9693a436d) (br 206 (k 5 7 0x485756943ea7eb4a4229495d2881e65216056b4d) (br 214 (k 5 11 0x266a58b793a068ca4294aaa8d2dad8a8294975aaa326d2665355593a427d) (br 70 (k 6 15 0x1336843ed43b686a605914a8fa5a4bdb62d2aeb91da9034853fb086daa927bcd35194a4bab4b3516d24f79a693faaa3294a6bbd) (k 6 13 0x152a510a950c12c52a24e99a436d254add554a6d182528ea36ad45296a5b51936b922c699d374a2d6d2ca8b5baa6a4d17e5c9620da90ac2caaaabab0c9f2bd4a2fd2a2dd035e56a7d))))))))
(br 147 (br 58 (k 6 15 0x2a4b72348689ab52542cccf2261a4796254824d3ec1468ba4356a4aae47d21a1f52aaf106598b312a8f2e88f2b640d548ca424d2555d368b716690c54b5574faa5) (k 8 15 0x2a4b12e43053f2269aaaa6a23e5a9516196a2aceb1a86a6ab5058c345d12e60a34655c92a09a869411eae44b5a88523cfa30495578b312ac12654a5f09b2e56a1f48d4b52a2340b45d1f5264096246ae42cc9a2e8b33e91aa5428a54c896ae452abd8225ab91f4b50ba3e93296982a519e4c168aa4693612e44c348f9124b9828d15446995722e44ba34fa578c326cb3136671569ba3657d3fcc95e8327d4a2069b2956ab7)) (br 97 (k 7 14 0x2944289ab39173d29669a7e8dc34a785a4c8c32d0aedb4356753d53d4a5d25a869942a48930499b688220cb31629b136a196f4f529b4589322e51b4dca1cf52d5284b20cfb45c99d3eda7d26e9fa5e8f92da791746eda5b9162676311ea7a0ece8d06d234b6a872dd4ace20d16952da69a862b71f5fd034dd4f5b85054dc0b4b1b45d060fa4cd4ad2b2ea95b4d32dca7a2ccf59) (k 7 15 0x15d4b52a4d56afb2864d9a619eada7f4b6dda540c4cd52c08e6aea06234d326d060e2a95753fbf1525b536c49a7932f881a3e8d1947d14a40a156e3ed1746c9995e695818da2e56e0683b38b6cccc755d4b4fc608e246cb517242a0c0e9eb9))))))
(br 96
(br 140
(br 94 (k 4 10 0x28aa530eae979239b2ae6715e4895552d0d17) (br 70 (k 6 10 0xc34d506998daab2546185a514677f8aa6253720d136052948a842ef5d90a8a9a82e8da41a84612469aa506d9574d46d5793893c6f029f) (br 54 (k 4 7 0x16d4994e9529449d3b5292a579234d) (k 6 15 0x55d430c342a8a579724d4ff0eb411143948d349782ad065394248e6d4345cc495d0f57906429a0872488c29511b4191e53e769aaa8108722e4c728e6c0e451a6a6aa0976daa5))))
(br 148 (k 6 12 0x2066192285a276d2279d1214fd15b091597d7446d1f7fa26bd1572be428da2b5511b2bd334fc85a8703b6aba6d2073d) (br 144 (k 7 13 0x47cfb11aa19a65bb0c47d0b4550352cec389569b92a5e9612b2b0a865d1b423d5950edaaad349b92abd52c9c2549b9b4bd938ab31e168dabc4292ab68852244f95e952e979635a92baa2b8ab2e4427f59c6d844ecd2d0eb44aaab4d1553ec8f1e6b22d4971c8b38eb335e4d36d468a51c4892da8d2565ab90206a5d3666bcdb51a234529b4bd5b8b6aab4d2f64eff) (br 176 (k 7 14 0x15735ace59c4d5d3ec6188d49a7ac199ead93d2844b6f250a7b4189c9cac85ea5b5993c7c14b2796830eb4a9aa593852c9d7b2d24f5da0c2c49d81859ff3f14334e9ace97a0a5bca3f272ff4b96aaab695b5b66a605279e893a973d14a5acb4bda0c6c5062685c0d15) (br 160 (k 6 15 0x1725f96ab4db44d93a7696c2ccea7b1712669a2e1f76d24eacd54da16e50c9d139e97a30d1316a5296e5ec9e5b1b2daaadd4968b4b332730cff8d95346e2e85d0c514bd8da868ba3f2f) (k 7 13 0x15714b5ed4dc6927b6c6c8da9693d5493aa6605032e49f2bc5b89650c9e368ba273d193674bd179c6e054b8da4eaa812cb72f64f1b34b439eaba24ea1b3a4d09aa52d451d1a95a6d1485a2651d6d1f69ea3e5bc9c7da3f4b8daea2168fa54264a74a96bb56745c8769b2d))))))
(br 141
(br 61
(br 137
(k 5 10 0x5b53d58d4286d6c27b5b7f8a0d6ebf772eeb195e2da9457d47286929ec5426ebebba8ecf)
(br 127 (k 6 11 0xa0a32a48732c6c350e3ea394550549999816350352e7b4d11aa494546561505492d69a505351b45b916b3cf48d4654b6918e152539757b22586106a952d564dd6ca693351e433f) (br 102 (k 6 10 0x2b2aa889566da5b68e57e674d4a423ca76184f99d3681d6c51692b0a531516d51d33908afccd1550e9b3f) (br 97 (br 172 (k 5 10 0x1426727e2fca53391f17adc47a2c338f567116911426395e83) (br 182 (k 4 8 0x8b67ab76315f4fe82b0a934d12a5e9c521) (br 187 (k 2 2 0x48529) (br 192 (k 3 4 0x5353d2f50d) (k 7 15 0x734292a5ed1491119b1a42a529a86a9639a068af442dd7252f1c29485d2b6e39a068aef452d9e52ab68aa7fb329290a53a9152514bd52d414a66a23632afe7c4a4cf456c6bc8e290e5467b6ea585ed25298aa7f8b))))) (k 6 13 0x2f4c712631906818833ed4340eee17c4610c5320c9340c9624c8f2fcdb31f1624c7f31d034d88fabf4d3989336d0315f55d1f64cbe62543b396f59b1ae45e94aaf)))))
(br 91
(br 138 (k 5 9 0x14d44cb5d153512758e9a9aa8acd2f4336c62be7d28626a2d246697b29) (br 82 (k 7 13 0x9eab6b1e3c63ab653c7d5f32a939723fd1f4be7a52eb7411379eadaa0cfc6267a4c8accf69a5352dbc963aada45b4fa49d4b9e97a66a5aa194756d5f47d3f31eb3612c62da7e9b8cda6d24398b1a7ebaad34d2e8d34fc6496adaa6a7f21) (k 7 15 0x2447fd647d23296a83272d4af334468479e95958521868ba3290d3a8c32bcff3e96a30d03668cd16aff28327368cd1164db0caf14e35bfc24cdb34cbf271a9034cc41936c336cd31fe939b4a33f25aaa93347d5b9a8ccd6e825645cadb4d4b67a282ba8cd96d3561bb88995e6c51f93a073d2b7354b44297b41586d205f47d37939533d9f89ed35694fe922da5cd364289)))
(br 76
(k 6 13 0xbdb0caf2becd49c938913369a535495a529434ea6d09f5f9565e95e66a2414245d04cd5252d4f521618915e89b23c9163a9451692898afd256166a4f15)
(br 56
(k 6 11 0x8d1275e8ea5a99a90a2493b3c4d5775156166a5293c5416236c34472d49f9f8c322d9e4d53d4849f44a2a85)
(br 51
(k 7 15 0x30c26e9a34c3369a4f5195266e909777a4f8d35aa942e537a6933adad25a69253642891355859aa2a4e94c5445a4e61b3c0bac336c9f9f847b0c2ea4c7326c472d49f36c2f8ead3528c334cb52fc9f2f50d13e459433d485121b5292f53d5862a2264aa4c9f22d9e85)
(br 46 (br 71 (k 6 15 0x234b533429b414b53d52519de93e5a8deb0d193348cc9e6e334ff90a94234cd5869a4cd75586b62f6d25a69290a242a59a93c5461a4ecf) (k 4 8 0xbf2d463a2c832841fd86335266d91669a9c9f)) (br 41 (k 6 12 0xb0a42a55a46d454cf16152521528cd49e2a679245a8b12e49b27cb5528cd2d5128a99f4d1212d49f11e7e47ca722c9b27c4714e69ad54a29ccd2d4bd4849f449298a85ea6d033ecc322d9e85) (br 36 (k 6 11 0x186699364fab65aa9493a428919a61a4f1524ecf0bd528bd8a8da27aa50c3528cd44d3466cfc61b3e8211fa6a955b23f3f33ec22253f33e423365285) (br 66 (br 148 (k 3 4 0x63d2133d15) (br 144 (k 4 5 0x186a522499a8f3f186cf) (k 7 15 0x58d050d2aa2f28fd069a23f599a88b59e7a2d6b6a52b6cca1a2675b9e866a1b996969abaa2431d36819f62247561916cf26ea6a1a29b6722e7b3f28a9a89f12c8b9e96d4f68369186a08d326cc711c9f1b6b5529412f50d2d33d448c31d48b67d851529a1f4c73349f11cbd5294d368619f5131b4aaaf62b19))) (k 6 13 0x15b526c290a95691b461a4ecf161b1a8a93c542959a9691a4a99e368751b5125aa1a5553d0e62393e86c6466d85211ff4909f5299e488db591a9914341b4d))))))))))
(br 91 (br 151 (k 5 9 0x16652c4d4d053c0d1f51e9a9fc8452a7616a6697b294d6268fa7b15) (br 161 (k 6 12 0x27661b4d3f119a2ccc15f4d86a8a514b92cca54fe4225d3f2cca58c9615b68327127bfabe5f9194ce7f03119819868fa66ff13b81a5a57a670b) (br 176 (k 6 11 0x4d41431330e2b294852756442cb596a6aa2a0652d458688fa1b7f14a832ca8adb4a7162aaadab99090b40d3d456920a53364f0b40e834d) (br 181 (k 6 12 0x99a92a2a6b1927f5927f2119a86a9e435331a628ae258c644de169ea674121aa2c864e31c9096b0d819274fcb1a9ec74363e4cc90c0dff4d) (br 186 (k 6 10 0x3353b0c394a42a4ab2a28cf0328a96a2b131459092196a2a4dcc756490d150d818a4a8290a7e99c0dff4d) (k 8 15 0x1194850d4a449d2140d2e525214a62aad90b9f9c481a1a89a7a9aa8a8aa4eac93f90a1444d3f42eb290a4e9923e57a7a938b689aadc9d0b40d8e0a58ca16acc9c52a932d16dccc857224e90c7d1516556e4f195b49fc0e8a4b519293159b93b19952cd3acc9c5cc84af2d61a15f274fc8fccc9fa1a90c0dff4d13f869038593d8a91993a4224eaac34b1c7c34ca52be4ea2a7f195242e956a4a173309152962a4c54bd91a5b64f21a6e2490a2a58d3f27f672fd4b8193d52d594b62626b694551956e4e5051f16a57c344998623da719332a2a1a7fc844fe3286a7aa4a43030c723e32a4a6f152168aa42a4cb69b7f)))))) (k 6 13 0x294cf5345297219a9dc0c8cbfc52d4a7fc7d47a68a551d9f2156c90cfd170cd8190a44e529aa3315)))))))
  · exact (br 105
(br 146 (k 6 12 0xb36347525449d1e8d98ea524e8724e8da6c23cab4a4c78f87720c55a52b385a662b6bd23f4d8d85d1d446ce693ad71b092bc49d0b47d7aa6a1355) (k 8 15 0x938b114a7f922c18d8ee8bd0c9b24e85a22b30589373d174958da9c2554a23cc70ee47bfd4329d6e0e6af8539ce9a34a662f6eb091224a8e653d0c23e9aae92a5e85e8e24acce86ff1615d4be53a958212a389233b16eff49ca69099ea5a2d4c72acb7c697d4f6aa5f0d23fcfa454e64264e2f5227713f5a94a55952639629b13d528ba46a5a48936a78d90958c2e97d3e852b04b746d6c2d49a3e9099e91a7129e231f14323d1b48936579ff0d))
(br 125
(br 136 (k 7 11 0xb314a2a8fa3a83f9f56a464a92ea1aaf146598969347d1752a26a7b1374f5a852a0e4bdb54f46ae411b358da0e8fa6e4d4a98a93f58e422353d13db1cd5435c666ff13526c8d50e6e1f53d2363627b352354799a3f09) (br 131 (k 5 9 0x2f4b325aa2a1a5eab2af11952cec85a4251e6624caf20ca38dae45895e6d9434ed7eff) (br 111 (k 7 13 0x11b4b5211191831b4a9451bd7a5290d26ca942eb2af1661466b4cd0b5792152cec1822892e8d94929859299695590a322f4a52acc72c49b2be37090c1226368685acd62a8c97f90bfc5a97a3fc912bd8224c9b20d4a4494d56c934cd6727) (br 141 (k 6 15 0x21a3e8ea5e9ed9e5f98e60946b91825187b304a9a2932af16a529354649b5857a468b5234e2235434658251849afca342c24418af49860a1351454a551c9c3d9126088d2f55620d8e4cd5eff) (br 161 (k 6 14 0x10257a94bf0a55c8fa8691a890bd94a9a2548d2f4a596a1649d3b4a632234bd2955590a2ec11194b521999fe9da2e7b21493a3c99) (br 186 (k 3 6 0x8d25a4697b0b54519) (k 7 15 0x2cc9324e85ccc4a91a5ea8c58616a8a327b11a5ea3c93aa2afa1614b4d234bdb8e4c24f1956d1f4cd71a69294651a5ea7b8916385aa28ce34485614697b5511e294b951d1c5549390b1914659c7c8aa2f37a6895584a5968913fd1a3fd7b7f)))))))
(br 109 (k 8 14 0x85598be4bc9cff46c2cd826fa2245460a0c6b23ca72125cafe362fc9ba7e47b04df2bdfe26a99c2457b36171925a21b432fc9b96686dfc6692b559392799860a0c60a3c5ca9cbf8dc944dd3b454cd3fe36115399fe9dc6d3f222929252e63727a985284360c9d4b0f71ba18a52447b454c123d3f5182964e6724e60a4a889cd6628a47a76b72767f977424ffb8c6c2ac8f51a374327a46c452599c7c4fd6ea794e5492d50d3b58d4f5a96623423526a1ad446b05fe1cd6350c3ba8ca58838d91b9fadd9a19b2d2949523e28c6747cb350e433f14539aeeb188358cbe2874758e767fc6d7307) (br 89 (k 6 10 0x4ed5e84d2c84cb5154fc57c83265552be4a24a9baf57160c9c276b7264c114b118fa162e60e15393d1ca3e6d0747e4b33) (br 153 (k 6 11 0xb731c370e66386ecd24ab928692c248fcec83abc2522fb34b924e0e0b983b3509a1883b34aaa9b4f425279b8a322d5592c2c3342f5fe84a76aa99b1f8d9472bd3b42d2747e4aab) (br 85 (k 6 13 0x679128aa8c9911a3a96ac10b52353686b7c1225094e7b17d9a6091a1ecc15e839aa651d249697b75264cd8f85ca4eb5244af112bd3361a4255527e60af47524e57ad43db364b1b) (br 77 (k 7 14 0x6fc645c93f66a760cd4f509ad9ec16f3b5e95e66c545b98ea533e331b1be31e5a08152912a6a7ecd19a2167a5ec24a3a7f3b8dc946f97358d4354ca9c9467c36372705299e738da229288491eafa931b26511a983d8e62d8735397e67c6e871f14e5fa861135350e3eff) (br 73 (k 5 7 0xa1d7d492bd0711e94a6e4b45fb355592a1a14aa7ae60f0b) (k 8 15 0x7358c6320d4f424418d6af04394a5cb063e86867c9c6697ec792847cdc6bab9be102a3a3e20e5a92a6ecd0cd2a54f9faaeb98388aa4e35adc86a0c8f0d693b3c33496848cd398cf4549993afc58d7766820d9a528e6b72a5730720e35abe362371f4dc9b9725789fadcaf8dc1e9615e47c848397e9ba3e92cb48fc2466ac6a2a121b866a8a4b0d6609cd095f8a59399e57c6e864951723d0d5cd5b11f4f11b23e866b18292a1abf0d6298c15fc7c8da2a14d6e19b1b4556355d7e6fc1e76a3)))))))))
  · exact (br 80
(br 93
(br 96 (k 6 12 0x14a9f14a8b2cc4fa544851740e6e40d06484466429f40eda4252a8d05552852c851a5d12b485fe6d095a728ba07274654a23231c5d0361a133d036a949ba555d06d5754b3d93a1325) (br 111 (k 7 11 0x5993e41a6c8d2d4950fa2551a2ea7a27cc72cd2193a948c95245527468b352abc4d69a29529be92f49d2941e7a2a649a7c8131ec224e9fa36322b66d242892330786bfc24c734f8cf2958e27aa54a96709) (br 131 (k 6 9 0x14d4f43592a8d27a5d2645652f869194a952c309922c9516133a968aaf02650721495021fd254662e11b409634acda992c4c386b345449b19b199095257ca9959514661aff) (br 81 (k 5 9 0x4d9fe53a04559dca909b40a2e8198e4aa5c272c7224a945d038dc54b3) (br 146 (k 7 14 0x9b13290a9626b214667e9c8739989b466364849926d0bbbb34af08194c3f4bd439f939484bac389930c7326c912cea24dc334734c9870d2acce5789ad34a6cfc8ca96372716d29d9a14f4d4f4cd1f50b09) (k 7 15 0x2347fa4e4ba8a59ab70d5e457a52a2a2e8acf44359a619ff490da66866a73152254346aa22947d2367a454a5b08af30d5b2261a26a4ad348d1b44186f265862ac897f94a84cf4cd242669029e91a3ed846191267c350a12b27234a526a3692a9088d86a147faa4ba1b4751f48d22515254a50ba669023e8368fb99185179e92a5355b2563286a14cf1b11252ab66786d224972955b2cd332f))))))
(br 149
(br 96
(br 158 (k 5 8 0x1b694a34b5095939320cf594a51ac30595853993a862e8ae8c3595851aa5) (br 146 (k 4 7 0x294254b593abaaf24e8cb0c9d) (br 78 (k 2 2 0x30cff) (k 7 15 0x10b4a4505154849ac2d341064aa94a72feced169b190c6132b8c842e98950643195669b6d0ca14b214a6da0ff296da32c87321fe52c870a485034e75ace8579fe52c859d6169aae95d229453fc5b6424aa94918ca34535212353952aba6d))))
(br 106 (k 6 13 0x2d56b36c24d162a4b18192e4fc9763867aac7b204a92d493338b12a49329cdb41b348198e5896a19d9b2719a9395253a4446d275f98eff) (br 131 (k 5 10 0x8340916af2a431a6649afcdb2cc21b4557b3c8d95ec3) (br 76 (k 5 11 0x2fca72bcb110a97acc618eab52949ea3692b1c40d3f4e64aa4a1acd20c9f) (br 141 (br 61 (k 5 7 0x3395ec30af6194e4fad46187722c9fa69339fafc19d86488fe4d95ecf) (br 56 (k 5 7 0x510ff204da850a7619264d95ecf1494e5196690b15) (k 7 15 0x1b489454cf1864494a49e2a3359e8519a93c948a91231d4a67915294cf21acd428843362a30e7e30d4a678ac2fccf4696a36921668c32c4b52fccf242cd428d4678fe57986638fc638736195e4f8c32bd06490732bd862958e6794c5299a6791627c8b20d8e5a95e5d17e5296a0de529ff8324d3f618c36795e67))) (k 4 8 0x4cd39669574e53f9d8972247b294b34fe4f25))))))
(br 156
(br 146 (k 6 13 0x4353d1f4a516a6a891304af4e86aa471a566ba52cec56cce4189956c9acfd079db3428caf31cc32d67e30cb556d124b8a3a827d564915994a275832716b49d4759eb650cd551d176798313) (br 134 (k 7 15 0x3b89741db6a320e4baa4a494e89afc6190aadaac36d864babcb12cc2b657bfd831d586b524e7fa2658966d50da4b966c70af898c18b253c6d0761b3c9f9623691237d2e2c60e44d9e525134dd8541d5b33893a6e97a2e8dcfc8cb3c8ca3697c1c4228f494dd851575b33ca71783d92661a373f25c3daae53b3d072588925c61c1d2231cc344d2746c7b2bd06cd) (br 158 (k 6 12 0x232c30a5a4abd273fca498e679828ba2b1325e94a3693915898c77f91541cc1a28c152964899fe41cc1a288d52883b0caf49c8ac4cff3392c639aa678a52bd828315e455297fa4e9f) (br 140 (k 7 12 0xc28c13284d1968a3fc751944d48a74a2d346190a638c344d9e7d0c12c4b333cc3a68cf368faa50b329cfaa6b54a2922182a51f545a69131f545ae86518290d15812e291c6a3430a591f5528b8a32fca563883896a936cc76186ab1d3545d625785194ac72febf2bcce2c47b2bd06cd) (br 188 (k 6 12 0x26b49634c14eb7a28eb8d86babed143051abe8daa513729e429a9b64d4a1a6aa8935c496259a486aa0e57d35d0b1258d249641b3485a374d) (br 194 (k 5 8 0x9392252a349d574939b6cd2429aa1622ecd5f54d29b818da2b49) (br 200 (k 6 9 0xcd1b54d161ae9492459abea9a5253b9d0db45d9a36893a42d6e351a49d21aea9a4d121beaeaa291a66aba48517456927d) (k 8 15 0x5f46d6b55d127639b68bb355953490b5a45d212428da277da4891115909236166a9a7d2924559a48561129486c35d3e921c6f046a89a369074690756cc74e8a294b5d60890a357d2771a15f50ca58ba4289ab68ad259a574cd22a90abb49e09943fd132969245d13484bac545f535909b761668cd175212771a334ff4ee9bb504cd259aa688da1690a2b492435d534fa26e53921a4cfc66a935b454c132ea4225714e99a49d2f41d17ae92742ca79089d9a94529b214bd4f45d0b16713456939d))))))))
(br 163
(br 102 (k 5 9 0x10d0cf4555652952c72d4b1092b3d564b90d58a0e83) (br 103 (k 4 6 0xb34894a4dc4c14adf5998309) (br 96 (k 6 10 0x13e3ab6cb331cc28cab6a124aa4a9118e57571236c2928db9ec4c27c976d94e22cab63a06a513f54e32ff) (br 90 (k 3 6 0x92c9cff22b13424a5) (br 106 (k 5 10 0x15b4564e7fa26bf29c9398e89aacb1063c9e1a898bf44cfa4f906b3) (k 6 15 0xea9fab61d62a52b7c52a652528ca91b613e63a6b27515094ce9a42533449274267e31d3f2a4df8aa0ebf1132958eb10c793a969fa661274557e9b425be37d4a97a0eb3))))))
(br 79
(br 184 (k 5 7 0x2948f2fc6fb1c1f5194348d93b542bd1a5a94a7f8db2967ac1) (br 198 (k 5 10 0x17e8d24e8fcf4639ab1919f0d0d58cada232c1354c72fd1a3048536a4a3fe1b7f) (br 205 (k 6 12 0x6aa0f4d23449d294d632839ab5d23660db49da6aa6afaaed8430612b6927ac9275b677251ff0d07340d7e5791b638a53fd8246ca54259f63) (br 212 (k 5 11 0x83a2a998f68dabd09116bf0b1295be47932c724e7fb54ae88d575298c92936a7ac1) (br 219 (k 6 14 0x90c6579a684a94b4d369194684a8a2529aa46c6477b68a592a7ac111b37d338c9369eb1c58e127fafc2cd638495ecf) (k 7 15 0x632a4232732acff608a5638c75f9ab4d0c141e9a304b533cbf6b57d92a9230507ae9b4679f46395e57491465828d15e7fc340e64dc6d3f22d035f95e46cd5638af424d5678aca8247d218cd343a9228d12a4695d529b53d60d8c939fe4fd0313c8b5f95e37cd54958e2334d12a8d1b5254f58218292c2459abd9fc5))))))
(br 177 (br 58 (k 6 9 0x236c730c31d868995e52b042ccc7aeae246e6a46d073569246d072bcb30da4ab063246cc73561a91) (br 51 (k 6 11 0x28d172cd1b354599468d95ec730c6195e52b045f91b639824694a618ceb34a1d7499d347135692234512954328cc1356da236c740cb3b091b3561a91) (br 44 (k 6 14 0xcf41ca52ccc3304668da5495d1b4a5234cd26866d84ca1825d2952ac88c13570a15252b7d43304d5b68712374d3569218f4d3561a91) (br 37 (k 6 13 0x2bcb30b36f91e8db1c63b0c6195e294d5b0b042a4af2cca515652b34cf6f90a174a547a0e2fca96a8a5254b8d858291) (br 72 (k 6 15 0xdb5f98e59b7d1b41caeb0a5292ac10b7c6d076699d50eba46e9a6ad24524f65290a22abf2a4cf2bcb3295be46d46a19826adb436cc7296ba3fcdb296e24a692598df46e6b611be6aa0e41e370d) (k 6 12 0x86952af40cdb12e479325196257b1cd52cc83b3c2be36c3186898c325ccf5295e2bc853546da96c2c1)))))) (k 6 12 0xcd18d145299b41165354a4515154d59a356faa6d24536938529a234cdb08cd6a9836d1273fccd6fa5e1cc898da0f1914d12aa32249741d865998e669ab0d)))))))
(br 95
(br 134
(br 137 (k 5 11 0x111544a8a454724e968c9d3d6f4ed539c8d5b192758e8eb30b393a077727233a06cf) (br 83 (k 4 8 0x5928a9da9a44a44bb27cff) (br 146 (k 5 9 0x19eacb349aa8685cec5452d4ed2f51d6628f51a68a6a6b512a36551e7f27) (br 74 (k 6 11 0xb31ec89408df28e422ec9f26cb35890328cb348c9c95922222992c576af11195922c30bb4860eff) (br 164 (k 5 10 0x11b48976af12f4ed3545d02488bb4e642cd0b19c922c320e9daee90a9aff) (br 200 (k 6 11 0x15e459873f1ec61acccf24e8399a7f9866796493a0e669fe6199e4115e669fe6191b256aaa8f3f122889aa58d34589aa5a97a85acccfb6934205112c49a3b) (k 7 15 0x5da16a3cfcb30a951e7e67a0ecd4ec399665dabc9398eff2369fb0c27c914997667b0685a8e8c8ff30cb22c4a9208d54bcaca433f33d070bb51e7e3d99e83d8467de4ca2c43355110d212d6c2355633f15ebca326fa37070df9395e618afbcacccf2692b2ed4727c776d)))))))
(br 140
(br 74
(br 93 (k 3 5 0x5498327182ff18309) (br 79 (k 5 11 0x84b047d49492b5428c7349e131b21c9b41d112365198eff) (br 149 (k 4 6 0x6a9832718288abc88b0cff) (br 58 (k 4 6 0x1223e911a2d546adc445626939ff47) (br 72 (br 184 (k 4 7 0x22abd1f46d1154d13b11) (k 7 15 0x1b43d9824b17a549826714341d1b429279298288a9b4722a84a8a7fa4e838714454d304608c4a697a73226aa8bedcc0aa260a2221493c94c11474d4468fa914341d1b429279298288a9a4a481495892c5113054daae6c4097a4d4db4fe8f8d2a68998651a068bdfc8da0e41d1b4288d912bd27551388b1a698363)) (k 3 6 0xfe7118481444c1))))))
(br 68
(br 102 (k 5 8 0x2562c9223d95ebd04eb0ccf23672ba8911d4e2a9) (k 6 15 0x839be518a22285d494aaa4a715e8ea42a445eb548d0855e8ea44c913eaa41bd3ac108d9fe92a452b27d7a469aa60e541469d4f98224abd214c14897709))
(br 56 (br 96 (k 3 5 0x242ff243092bc91) (br 88 (k 4 7 0x1f5792352b4243549d849fe9f13ab691a75) (k 7 15 0x306539ff394ac679d49f09d2be5633a8e2bceacd21431d1740c45165491b5564d83da92c740d07518b333d071b53a42a441ec9b1b51521cc320ecf23d9a9e8c327d3aa908a966df0f63699f1b19f2f41d254891b4bc7fb565649d073fd3ebd))) (br 38 (k 6 13 0x175224f89233826c9f4896361124b2bd0ff4256246b548520e678da84a7440cc74889d4857acd21216284a7522c1) (br 32 (k 6 11 0x1528512254af4cd1be6a9824786a8926097c60e8eaaa494e2ccc189a742f4cd928d52754e2726ac54cf152671d6267d) (br 26 (k 5 8 0xcd17a6689f3e8a927eb65f0df3562a5999e60c4c27d7a6a99b25) (k 8 15 0x1367f9862f5222759a8497c6199a2f4b13346f9aa88e8cc12fd5461cf45885f609536d19a5e95258923492126698624cc32eca37fa9c091aaa74bd5990367881a2e9d60860a74cd2f76a30466ce4750e8bd306da4e4bd9ec4c215525e9624e8ff2f48d335aa4ac9127cbb5389395e61a129d35461a12bd3364a0b1215aa5eacc5497b15206cf899f4348ea6a99a5ea12244bd2a4b1306da445411b49d354bd2c4c19e8af21423622a090a90aa4d512254a74bd1aa42ac4fa29)))))))
(br 146
(k 8 15 0x49c838c138a92b0dec668c45997a2052b912663fa4e730ab819665ea242873b1cc9f99e9b166a19264b8493f36e4e4cd1b49e2620ebd66d1c30d134e9aa565216047d5a98231d9a0fb2730d59214cd48ce420f59669034fe7656448d05212164b93cac0da96c9c939f536272a0c9d2224e91bb8914e55e55495a45776187d2d48712aaf30d47b68304e29d1f52d0fb39899d42d4959f966608c7122b3194cf3061225a2ec247d245122cd092d4c1ac9094a4b354d5e10345d2146d3248a24c71959abb0b31c48915942d414a89d42d124e4e29127e288f6599129b93820b22bc887244bd44c9c9a9126326a519165d98f0b0c74aa6c584b148463938b34d8c7859f4538951f49daa927a39c6129f)
(br 74
(br 158
(k 6 11 0x141444c118688899c1dff2b0b14a541184c1938c1849077faec50c8d26d4549e366a9824550988a0e9f)
(br 182 (k 7 12 0x1791824c84d8c63faf341535aa6d2829095219c9f1d4913893f5345f1b51533f22282b4a5288b54a92c9f43486727ce2444339c722354b28d1223393ebd06fd34da3d8d5598bb2445d952ff4ecc38382ec1d575351b8a93f44d9f49) (br 188 (k 5 8 0x5dd6545177090c14eafaac9a942559a689a8d34d4697b55) (br 194 (k 6 10 0x4853a46b0484ab2bed3424e7d6758d2f682a6b5511122a0b3a2d4b1a6884c6c27dfe61c1cdf4c9ab49) (br 200 (k 6 13 0x115176af20e44aeead9575362aff2428ac24839464cb0c1fe578cf2b2169f182389d4914e8b333c88a435d22a67df4fa505a95a44e9832156511a69591835d5351a30d7b55) (br 206 (k 6 11 0x60a7490ab37d2f4ac92133cc14ea9a5e8cf469c44f97630eb623627a9141625115a5214eaba4d51a5ea24455218488ac84914268a485157f8cf4562628a752458749) (br 164 (k 6 12 0x2449f4b4750c38392b5549f4b57d8d9bf8925ad2aca12db197695a446109fb197695d07125d0df4e9634d0ff425769593e514ea99212899fed5) (br 68 (k 4 6 0x1326ad34959229d234566828aa42bd) (k 7 15 0x889f46090a9d2f4127a0a52d519f113053a4d46d4a521be893afad53e91a4856944509a68d55e96494aa2ac94d306425348d88ea42a2b8d15355a521445095353a4a521535ad3e86d6351a49d434d5292c44d5224fa53514857a71)))))))))
(br 68 (br 170 (k 5 7 0x5542484a9c61d6d130914e8812659a46d0737c995e9094e5ab49) (br 176 (k 6 11 0x9f1d49112d8d9be9c9ab8512284ed44bd39af917a1a169ae746697a650bd2658950d363f91a859f49da4e89a133d) (br 188 (k 4 11 0x10927284c4c272714d431544614854166a1349) (k 7 15 0x88cad4727d091fe9da12a72129c9fe61d6c9cc4c0eacd2575927d0917a911225116a61b8932216d519b39408cd534991be4caf440d8950d363fb56823346697a6aa45092133da892f2ec9f1fe66ce64349)))) (k 5 9 0x1133fd272c24e46230a22a099c9d95e7fa4f2b1fe8483d9677d4ec5f93a7c57a4ebb))))))
(br 89
(br 134
(br 93 (k 5 7 0xa34e44fa6c5193290cbc40b7c37d2f4c946911324897a2f64eaf) (br 97 (k 6 10 0x1266da749b2d458922958914ad332f04e96b3993a6a4d9274d6572508cea5259589fd4525489071127f07) (br 103 (k 4 5 0x41d2f49497b7c31cb19ca0713) (k 6 15 0x1bf27222929bf132bc28f515fd2b484879395e89851d2593a450344dbe2452b97a0ebd13e89ad45845ed44b131e4e2d4bd20e26d5))))
(br 140
(br 94 (k 7 12 0x15593a565928e7122426e4e28e4fcfd274ce1289b541f6c24f53b485358495e89b7ca9a764ccdf27e6dc9c4cedeaf99f13a384fe8f274f9274a4af5d93395c941cd2726d4f44e8e2124db55295da572f0bb4bd5e9d98707) (k 7 15 0x4e54a578a3a3ca32be2684c9457c444e89158b7c4e8a3a725798f114bc99a7297b7e2640d4522d07528df1bf2f84b3c4e4df272c78990331e1293b544e64a31c95c0e2283b0c899396195e12a9116b93db44ac24af3686da68c32be7a1623d9024f87149a445893e49c2448a8a84b0d3a13b096ab040d528d36b12a491294c19395e0c8ac4896a9f4a530612bb))
(br 146 (k 8 15 0xa527299c2cb5354c12b241959a38a59c93f9584dab35516fa8ab347147b090b9bcad7a5a899a07375f56f1466fb1d761374154496a72a8ac4716a89531c9cafaac90249a4583271369faa29691f56c8326e5598f2b9385bd5b478a53795f2756672c324e85a6a4d91124f730c736c7193d84aea9a9f98e9acf45e99e9ba384f91281444b12458931aa3c9d510bd4c9aa609470b0ca44cd5761f4639861f5769b07563986609225ddcc4ea9b61aac2436e4e6166614b8bc2d3d5ec9b49d359c8bd2069ca6c5ed86ab13) (br 74 (br 164 (k 5 9 0x4851328e959772f1be85d34242a8a6471a2a7661c1c1c61295a528ba26d5) (br 182 (k 5 8 0x24c8322297cac9f151306125295293aec33cc32ecc13689b49d0b3e8df41d7b55) (br 188 (k 4 8 0x95a429b57c4f6233529ab5a5f272a50b) (br 194 (k 4 6 0xdf21294b5444cc34d93d54c4507) (k 7 15 0x21289a2a90b7c6fb0490cbc5794a61c1c2a6ba3ec4493abe85a6a88d344ae2258a2644571204b12caa2534df4be4e4466a548bb27f821ab113051238cf441ef6afa4e859a9485113053a269274d50b5ea9a30cc1534bd389124dd13225352a5271c67b9d1092bcc3545361865aa6ebe4ecc3355521769eb7cd54be4e4ecd54261791))))) (k 7 13 0x97c251f22a84d247144c6198e5daa497a72a0c9c57a2654913afa16a8a6a2724f97684d44a6a0f411866a97711212c19e9272a49b273132950921349bc95142d35024b04715053b93aa29acf6c22ecd51866a9765e85e9ab2760cf6aa89)))))
(br 74
(br 77 (br 90 (k 4 8 0x908a3889074356284a4aa4aec0fe9928d76c3) (br 103 (k 4 6 0x12e489c4a5063a46368ac4c6f92641a26af) (br 97 (k 6 14 0x910fe4b9ec8512f071061fd0395a6448a8c22490b22b291286aa24104486984448c3112c53222448c350abb) (br 99 (k 5 12 0x3548309f41cfc7b2231525c89a74a31be37d2546ca340d76a522a4454aa90a58d9aabd146af) (k 7 15 0xa71462264a838891b515112368a383a2aff0ff2fa9a83d142267ea6a2b094c83088240a229910949d25908819ab7c7fa06a352aec4c90e4454a2464ea904490461444814c88328d7aaf23657aac54c36a643694aff41c975dac45393e21a8fcb51946c27cff4888940c9d095d95255884aed62d5))))) (k 7 14 0x4ec60986ff2bc29586589aa60a440fe52a64a330586264df4d55e4bd474ac9ea1a95a3219d4d83182c34cc306a219b26a37f892aaa46a3321233034d612bb17a5899e6092230676304b12ec7f2354a9f))
(br 71
(br 83 (br 79 (k 4 6 0x895e9825ac245e982ff) (br 72 (k 3 6 0x10d119819b6c32bcc1) (br 65 (k 6 15 0x2c4ab0a541d558c852d1c7141e4a86b1a4650dbf919b8a56bd10d5552b5eb5421d9a84a2655b3c264e61cc471fd4a57b045e9b6c3) (k 5 12 0x33c4e94a58b0cc103991b25eeec5a8a4b6687324cc15798625caf4cdfe2be772b)))) (k 7 13 0x12b19c9f05592f495e8bd578bd22d6a89096a06cd4ec6195e63c9e56488c7a390733e724fc945e9b65793e294af5358e44cab37cc767852b1cdb19ebd61c642f4c331ed236cbd30e0e30cb12bcc7a6863cac7527d9f0d))
(br 68
(br 77 (k 8 15 0x29c9719ccf36d0a97841a9c9f2accf6a9324ee0ebd20e67837a0c59538549d4bd17a459468320f2b57b34349275e9522f4a34889f10649946ff528bd24b27296b2b195e13ea5234d52444c891495aabd848811cd0d0994091a28922d517a86916369aa67214529030728d9abb14628db62747d334669d55214688aa54a0ce5dc1c711ec995eb0c2661a9289cd45116a86716475618b0a432b5e90d5fd2552576b5) (k 8 15 0x10aa92f4c12949110648932528a55d886922a96a9514850d4647d2957a2ed6a60bfc30d062c9225da1a2bcbb8c8af30c429326acad474e4bb146429be6aa46b22a5354971608d4657a549868328347164bb1866a94a91bbb340b2c312cb5354c19ca8e959224fcec182bb81916a385dc65714d44c8f68d5e9b62329a91abd33cc14f923091aa6698222abd2acc330506354c1b888d8f64baae81a0cc1a3842b0cc151d2313))
(br 65
(br 134
(br 77 (br 103 (k 3 6 0x6390a61a74bd226b1) (br 166 (k 3 4 0x2bcb12ecd5) (br 131 (k 3 6 0xbd354db37c7faecc3) (br 180 (k 2 3 0xc32ecbd) (br 61 (k 2 2 0x31cc3) (k 5 15 0x19a2c9527faec8d2749f2acb12f4af30c619fe2f8fea795e6fa5c589866d)))))) (k 5 10 0x13f28d1b40c7faf51317aaf15ebb15e5d92e46d322bc973db0c89986cf))
(br 140 (br 83 (br 56 (k 4 7 0x2a49d244668af9d9fe89af48db0cc1) (br 62 (k 4 8 0x242bd2749114652ac4cf2ecc3) (br 38 (k 4 7 0x2caf4b1214849228995ec12ecc3) (k 7 15 0x5d40862bd2c4848a5a292289b043db0c519aa60a2e0dec1334a3398623d8b1274c1b28c33067230cbd2e994589822c4c1b68bd334b12ecc39291345c31146731756517660ce4ca1110a6a8ba2ed4612139b3f094ed1330caf6087444c916097a58986305650c5391cc5d328a4174d527d2b5e9626197630caf2458241)))) (k 7 15 0x28c54aecc320e109aa40af4b114a40952888a927522309627d1465d9865897a2f4fa110bd2a522108a588a4230962291aa4692541d21204d55e94a588d43da222f5074450a2c4a96a9be410c3529073557a28d624d0639625d9873953e7e838a92c62a1ed4a679946396241d7a6798671)) (k 6 12 0x7f1135e9867120e274b1266ca39a72264bd38a6c619169d943928b11851121261a2367176679863319e63a2c494ec9fa1644d4942d270f73a3f8db4e49f348bb81c95367d)))
(br 62
(k 8 15 0x13ac32d4187194943d66ab29d91b4cdfe5295f2b21a2bd529288537cd58caec25c6d4558657899205766a99e9115258922528ff4257667a7c5897a1615ea8cdf19a4693ad5a48c313ebd388bd2bcbb538cf2f6264e4b527c9593e33d075d8cf9cd949590725ccfb2e0c84a27290a349cc35d9226d93f1f1275ea566d98f479286395e678d52645e31c7b2b07349d032bd7a63a7c3896a6a986a0a2267088df56722e6e31c8b2688b539092bcc392aee7a2ecaf31c42d9a6198e30d2529cf73f17a579769709f5e8a7495766a9870717a58b3e1a9b)
(br 134
(br 59
(br 77 (br 137 (k 0 0 0x0) (br 147 (k 5 8 0x1c46397a7b0df31e7e3d97c51e7f2514692a5c58cdf9f94737) (br 127 (k 3 5 0x46b0cbd31cdf) (k 6 15 0x2c73f1bc7f4bd4f11a58b3c5daa2a3a161773f1cc8b4bd4f28c7f1bcdf838f625685cfd2f37d2e31cdf2ed9ecd)))) (k 5 11 0x4ad5921cbb27c669325891a4e9aa5da8a9113f6197a459466fbfd13))
(br 56 (k 6 14 0x2d4cf15e7fcac1b5869127c4b93a09d29e7e4baa586107668d2755348d5893f41c33b0d6a4f84fad5aa1873f28caf5358e187075e86395f2b15e469627527d9e9b) (br 50 (k 6 13 0x1aa31dbe0b12fa9f6126cfc4e5479fd245897a61c1c49e7e83c942fa16a48b230c5983cdc5da8a61b3d1304ba4586589aa5e841d4639bfc5eb0ccd5d99ea7) (br 83 (k 5 11 0xaf30c2a2855493a5a9625e964519865789966aec25d9a4693a6aa449f) (br 137 (k 1 1 0xcf) (k 6 15 0xdf3554d33c5a9636d1aa6fd244fc97939869dc9430e0e6a8a2368c364cf64baee4bd1bb4a9a2c4a3cfc5d97a61c1c6196a589ab4db68cd4ed279285e9870725285cfe6e2f47b234df2748530d9e4d))))))
(br 56 (k 7 15 0x12506aa8b1966ab29d88d579ff2b186609aa911fe9f0a92348b256b1669224f90a6a84eaa58e13a42aa58613ed550ccf4bca341d7a2063aac4852649f244c713258b0c6aa8e4fad467af64a9b13e928ce49e573d) (br 140 (br 59 (k 6 10 0xbd1be6ad246f8f637cd5a499430d4a4893a589613557a4d1222ecbd31e4e61a13251625ec4c588c3304ff958df33cc1488b14f8a530c40d0a51b3576a7) (k 7 15 0x489aa42962cd2346390a9d2f43d9466f9ab49176338ea48db45d9865897a28cdf356925912251c9f84aee2f4c39d8b12f497146a593c946199e5ec4c0852c946bb33d4a489865793a58848a8d7a2f48d2149d6a93417636889826a8cf3052230d0910a6a94acd5d88492b7fa26c1234a9334445526db0c6a89b4f946bd08d246121ccff30d4a2f4d566aecb2a7)) (k 5 10 0xbb1fd514d483927256a525d07bd8a533d0739841d02bb19c9d2c499b2851e4f3f41e729b))))))))))))
  · exact (br 134
(br 131
(br 141 (k 8 12 0x51c5d790be508a38b9395a5495a8b792ada45ec6b91461524ede45bad451aa72508b1cec76b4d981146a12c5733b083246c62a66da87639ca564aeda555634e52b19e67ac883244a74e676c309ca575324a8350d362d4a716f2545d462a5192dd861cd4346576cd16dacad2a4949567024e5574ad3db88afce545217815c4c0a8b49509432d661ced711beb8ce525a8857d8d5155161cfc30c86a39bf3728ea1cae431d) (br 109 (k 3 5 0x33a5ab93fc8ea5adf) (k 7 15 0x28f394dc50d719695d4b6529cafe92a6ecd22e92ae4c0aa2179a4d8d4345c60551a4b0abfcfd379c85acfc9fd1e431d1469f848d44b122e8ea4a8ca5f3925ab9d149ccfd773b276b32d64da76c3116498915c51150cb11255c94351d3f8e99a58c9b7fc84aca22499ff395d9664fd872b)))
(br 103
(k 8 14 0x889472747c45cd5495762a519669254d8a9abf2545e4e1564d92651a85218e89c9d4a1b16672431d61c6c2ccd59391627eb19ab274749b5d855a4c539169b474908ba509628889e9fccd4785f494cec38dcac27c53cac832ed9a24ea7c9447ad4a75c92546c95c44a361847946a10df218ec0c207251471b3559a46d362071b5c850d64d5142a32b31b2377d24e8ddc5218ec2c9c836ce44d957474ae4e24e9bce56316a53d1c6199c33cad1d8d883474afa9e6acae0713)
(br 89
(br 137
(br 129 (k 4 8 0x11d2bea896e93e0c2f16ab4a4d6f) (br 150 (k 3 5 0x5e9633924493ac72b) (br 162 (k 4 7 0x27297c9d6331c93c44df) (k 7 15 0x2e250a22af1aac714251c1eccf390c3254ce914aca3c3861e726731f564a732494d5147392a90b4ac83244a1579394a4a34d52fb1c9c24a5ba22ac923475c4b89573993916bd98eb1d4447d225bd695de72df))))
(br 97 (k 6 13 0x11d4e52520cd649d0c9c895939634e66f0324f3b17b81aa69dcbc398862225be0e06b1a7e45897c0d2657cac6fc5c2c68ed0dbf1f) (br 87 (k 5 10 0x4990e3dd0d634ee4edb03da644c9429eb548f93cac255434c899518bd2d413a324aa85ab0b) (br 142 (k 6 12 0x509192a5222a519438a7c9537034dd1747c5cd379c92114645a85aa40e8692c2c5da16db1aa97a4b2b) (br 147 (k 7 15 0x1465da646f2c4bd2d44f8de5aa543b0c74c96a5f222a1a733737c4b5514c85618f2baf8df6dc948883907cbb2846d928a68b86393b4d10ab11f4bd4c91926cb76fa446a8b52648f81888aec911cdb607b5db561687) (k 4 7 0x85aecc728c2df2a51a7b034e52d))))))
(br 159
(br 61 (k 7 13 0x1254bd6747c21d6393a7697a2ec315e30d25aa969605498ea8e5cd279c93b2bd251438e9069ca3ec39088ea72bfb0cab2d89b24e57aec4da4c8fb0dbe50c538509763a8fb0d0f1b12647d8661d254845b8dcaca492a4dace354dfb18df418c0aa283c189520c6b26c1f276bb0b56a8cd2bdbe8de2c475be6aa734f518612d5214b457a64b746e870b) (br 54 (k 8 15 0x42d2b30c5fe3b030b5d449dca54981a5725149606068bcbc0fe6f4d493618c3c3a2e4753b5a52192890c74af2a6a191aacad3274ecc34c8992e892c0cb550cc320ccf1b0cd255222453b40c51a891b42e4225290a33272d6a3ced62d509322d2214f0322d36a79035ce764dd0b4859a1fd2b22c29d22509630347d86b712650a42b9841a44a14861642ea62430b28686244a15d91f4bd172731b485860a72a5231d53cc328606df) (br 40 (k 7 13 0x16d4652552421cc32299a4984dc749130e935113b30e3693a565da172112761a9f11085a0d36318df22d261fc6742cdf1324fa4c631ac53a228b15185a0e06142328fa5aa651116a53b54df5d8589fca11ac9345c4ca9d865f) (br 33 (k 7 11 0x29d6b1aabb0a645e86264ce6f96f0b1564a53d8194385cacaca86a2a3a2a32545e4f1b1398dac68ba56c31864e5252da92d85494654258469488872068da4e912bcc3a8843c6cc34ae4249d772bcc353e2289) (br 26 (k 7 12 0xce5bcad170d549a863390a181b1a0d4324dbe5bc2c277914ca4a8b9272e51d335262ec166a3834f6e65953d42e871b1252d64e3e9115459a12220a64b58e90b5cc0c4e62258a4294b0c618fa66a4a8c9021bebb30d57909224ecaf336a22bcc353e2289) (br 19 (k 7 12 0x1265bcac37c4ddad2549899495071b24a6fac6a78ab22f0626c8b538a12a4b92d4d55dc0d171176a9036f96f0b12b476368b94ec30a337e42a89222be2254434a44b9445aa2569b216cd20649a44af2564cb0d4254457a9ebbc467a89) (k 8 14 0x19d772b45c22d26338d519c852ee861777f53cb0b0283107831218e99b436f96f0b1561326fe0cc1c95174185da0ee612a2c93e9b16b166a2bb24e8ecf46fa4b4742d271b0bb9296a3e90e2c7295446fc2d9a49e760fa6ae0432862208b3510b72385abfa863a29c42ad5730307f474938da2e53b0c558614d99a579862ad034bcb6a4b61272bad24109031918657ec5420ff590bdaca33611a5224753b2063fa32cd1a46fa1caf14ec320685a76a1986518bdac89334a46a21871b49d2b2868dc2c6199c2f61661b7c852de4249d2b2bd7727295a4ec353e22891366695e618a340cc3509614889b1a51d334af30c92845ac8d291a882bd46a9a871b4acc3909272bcb953e220b0aa290b7d0626cbba196f0b12545d06b9c6c46c2a4ab8ea8adf8594e2d5255dc0c3f8d653b0cbe19)))))))
(br 61
(br 166 (k 7 15 0x12b4bcff2c636e32218b557a232755c36d0b93d44959b68596e88d145164edf127859866d90b5e6573912721545aca329c84296abad654525739465422c6aad651d4ad39c08514d5aca728ca84509445c9068ca9261b88448faa2b6359254a12d6c220c9529d25a88b92a2c32bcdf4964228727514af30e231b) (k 5 8 0x3352d23649d2db8a44510bd9caea19b394b51bb0a0493a5a566371124ea4a6a50e7a44e5b51))
(br 166
(br 162
(k 0 0 0x0)
(br 47
(k 7 13 0x8cc9d3940d815945ba4a6f9394ca84928ff30d6e6ad4437d42411aa6123649d1ba392785aa3211439395ea7986b12a24bec6ab91d3fcb944576579be244b0a8448a6f512071193858e7aa1277512568dc46722e47fd1d0b5464289)
(br 40 (k 6 11 0x9ba5f7b51ca8a724bd2b90c745463a9ca444863b4f139445519b91b36ca39284e922891f507272429cac64dd2520e4e24539485be5b490cac9129d12c320688aa2ab9035192b9098e4dc8393bfcb9) (br 33 (k 6 10 0x2e686b1c9c4de4f0b30c93ac6ab98f2b1272e61642e573909d54563939217f893a7b518ec0c4dca8c964e4e4412729ed45218e9731b) (br 26 (k 5 8 0x12a2ca329116a4118493a9e57986b1132549720462220ca92e4d5208a92e4d5308b92a52289) (br 19 (k 7 12 0x4e90a6a8d55c4fa2749a4aa44548a9489044864a5b9be9c8df2649b1f42d81a843552157a36611259395eb113750a72b092737e220d548c9d11a8893a729ea856154461446062c2910b993adb118d92f28f2b13c186368fa9c81bfe4289) (br 187 (k 6 12 0x22edba1aa6b1c9c5dcac5bc2c93ac6c30a8a425dd0d0b93b7c958832e617391fe5449d58e4e5c5512863b03) (br 201 (br 68 (k 5 12 0x274d5103a889bd464e8ca929ca849caa37158424f5924542b098493a068dc4461a3a2ed7321) (k 6 15 0x2851ab4aa68cc6d5d55c50b03270a750ce4494992dd422c925476069cd445253956542229aa349046a8c38d9166124ea798657ac493a3a29d39619ff21)) (k 8 13 0x30d272bcff272a888210642550d22a8ec8e95e93c2c1432730ea3250ff108222a2909336d494a7508c2355711a52212257aae95c9d6d256ff88a242853b4663632250af359938ff29c839c92540d39a88a92a2a4ab29ca8469208b52349d2a49909b4ca864248461a4f1b22cc22bcc358850a937124eaed8446e4ebac4453925355226fa23512a230a2303222a8ce49ca5e6fa8e518df259fe5b93988c8513af)))))))))
(k 7 11 0x4e97b39214d5132c486a8eb391a52361046a8c6737c8dade72255aa1fe66ce519b0a042ed5592a3aa491b9a8bb4767a49d4f30cff44e5b51156619166d94649d766f8a1d456d30d598da0632b7951e7311)))))))
(br 140
(br 74
(br 149
(k 7 12 0x9f9123689395e36acccf478f72522a368a12e48d1874d242bd3d8cf47c6c13a5e9f46f9389d2f626225fe225724fcb357b545b48d898468b4191045560491578bb44cdb7f88d27572c10af3fc92c9d3fae86095f274fd1b3fe9b11)
(br 93
(br 54 (k 4 5 0x9126c609aa83abc3e94eff) (br 70 (k 5 10 0xdf28c45d274255e439037f972c10b9c68c1a2b545c9ff11) (br 62 (k 5 9 0x284a95a4429be2a4f73f136489168495eb3172579ff0716254c54cf) (k 6 15 0xb12125c9aac1444204aa305072250a44423b224f8e74da2a2a222a6d1515d696356c836cd9360d43106db42c60c0f1a2bcb93fefa47ca10a1a290a8ad36da4d20699a175d))))
(br 79
(k 6 12 0x36cb3112598f66387b224b36a8599cd821a47d51c243d9465991b939b691099b048933e0655873245b685ae48198e9b09b1264d9470929e36454c129e06ff)
(br 163
(br 137 (k 7 15 0x554849b74319e7d24e8aacc31cdb99a363062a9399c4788ea194249c9b5984c49e7a4697a212863e96623911b29122f1091a88e478fa425663d0612a6368a86da0e4e4b20e525aa8898259088ccd454551b9a98e46ea6a49b6910db999528aa4e75) (k 6 13 0x49d3747d070a77f97258c9328e1254e4f1b1098d8db28e4e90d0cb18c64955636e864550751cec8dccc93a6e99a3eb30afa78a0984854541315e349362f0f48a92c59162609b691848612a5730b))
(br 170
(br 65 (k 6 15 0xb135451a0e60a74891346d1aabd266122b333c7b305093fc6099fa70d9254446242cc336e9e2cc9b36ccf399123d1295c522a896b24d35588d54090336d825362369) (br 51 (k 5 9 0x514692e4ae9f54d0af59a0e679825ca74349b421cab4e8fa584854957a2c4da91) (br 44 (k 5 9 0x369a56d302d6adaae9f44e89a46d1411f11304714e8fa369612157a91) (k 8 15 0x1a4b91895862aae9f54d1455999e2f9825ca742bc9b3feda349b4428751a69a44485ae867966a341c8f304559c53a41d1b1551526a7f9c4226368510b255e869182b136a44a687fdb469368b090a92af46d48a7a212ba3e93a5b4693683ec4caf3fc6230460a754d1b6f61f4b9b291257446c55428e292af444934c122a3ed34518e2479829d1b5222f0429bc7b2057a588da0915999e2f9829d1226d3a8f422d1a3e8b341c5f3053a1a47b3685e93aa6a8c3da3ca6c4507305224b))))
(br 177
(br 58
(k 5 10 0x184812c45cb042849d1fca92e84236d03a68e228d8291)
(br 51 (k 5 11 0x1026d9ff4323c60de51f2cc1746f36c816f86d2cd1e97a0e5198291) (br 44 (k 5 11 0x5e952410c461204b130450b023f846ca341d7a35b089d38859af4a9429415c44e9a4b1a698291) (br 37 (k 4 6 0x1668fb0439b55071468398291) (br 30 (k 5 8 0x4ea04b11625195e5cb04545714a57a166bd3049d1f50226d6291) (br 23 (k 5 13 0x6113a812c45cb0403e5793b695fc6149dbe1b4891ee36838c72cd4628d8291) (br 16 (k 5 8 0x1330da3da3d1f2cc504ba3496228d1b41db12157a1a4da91) (br 72 (k 6 15 0x83af45993a508bd1f55d47c9d1847fc0ac228cdf46f625d07f2257a268daaea1441c891fd7a3686f2ad3a71282b88d258d342e93a40962c1) (k 5 9 0xd530440962608c11ec7347a3e59e34234b160903a90623550371)))))))))
(k 5 10 0xf62f50b1b08b5e93aa6a8c215891c57aa68da4eb7d071274fd4d46d3b11)))))))
(br 89
(br 94
(br 44 (k 5 8 0x93cbcd54fc6ac0d07093a1291558c34250344d3adf04eb7c53425224d8faa3) (br 62 (k 5 9 0x7b15d22af21489116818969b0348ba81418e21c4ce204b71cd22a31469f) (k 7 15 0x2448123a4f92247122b718c2be5627489114850f63a13a44abc87418b741c6fd54d8a0f6d10a4ec95224f9c437cc33888927d2b0e31d4264a112429c4b127e7a110894e9464f9621d0a2a3a714e8715045142838c956d48962290e245a26849861cc8b4d84790291578915193e588d46a89d475476f851ce2914752b97a0e41)))
(br 106
(k 7 13 0x2bc2bc8733a3a178a33a93e7d15e2d1498e95e5d33225733293451413ece527112389a6261278ea730342c3ea8a8ecad360fa4da046922471848959be712855e9d0bb4d8429f46d0faa2a76265b58d5349d84ac42863a1be5910e811b6262249d8495ec1)
(br 62 (br 78 (br 87 (k 2 2 0x204a3) (br 139 (k 2 2 0x5052b) (k 7 15 0x1274f69a97adc8537d07257112668589dce50927d5558d1d81aa62050b28d8e909454853922d7b58d334bd1131e576527697a3e83a2685890c952f44657b312581a6697a3e83a26495434be565162399))) (k 3 3 0x18eb118ea1)) (br 58 (k 5 9 0x23a36a84b11226181258755074b29d2bc30caf2453a7111e89) (br 54 (k 4 6 0x122a12a4b11361ce12348a14947148a74af) (br 46 (k 5 7 0x284c31829127aa922457986204a10a489928892be7a9d) (k 7 15 0x152449431d1023488a26cc309e719e881a4e9ca131313961a135b526aa60d2b2464a25641b0d450e261c24af0e88495e1d4945221257874a48e284d548215e811dc93214915089f4745793d2b245129d)))))))
(br 93
(br 102 (k 6 11 0x11541e425944436a0e88984890a341d114f91a42842a428933e0663ae44494688a0e12523a7cf645a441fe9f2350a51a0ea1) (br 106 (k 6 11 0x29c51bfd09234af0fa3a90a4691d146579f48d4085195ea09f48da487d90ae441d154253b3fc8b2bc9b3e8af3fcdab1) (br 62 (k 5 9 0x11113e1ca848724c8887fa8c83b7c7b29d428d2222850ab9107429beb1) (k 7 15 0x2c4559022a936439225c9624d1fe4da121be67a0e9b2bc3da0eff0eca75089b3fc408a2b8c2469448b113b60a23171bc27ca12bd829790b0929d728d0aeb04855095215d2051ac141ca35cc740c18b8de8d5c9365788b9be45a36767f8b93fc7a10a40916c141d2537e3a7507fcdca71367fa15423fcb1304b26d))))
(br 149
(br 96 (k 6 13 0xaa91e91155454e89123545ae88db6c4c859b689c742163a4693ab92824e95640d454851b4594eff06122d1aaf) (br 103 (k 5 12 0x15f458fec33d936898c393c6c24d138dcbc46d134ec44222cd45972d5) (br 138 (k 5 9 0x11ec35760699a4eb70b1162a936cbd61af244cc3336671b0b76694e514cd49e66d5) (k 8 15 0x428fa5bb0d165497a2dc6c7f2372731cb186aa230345eae26e6ac0e722749358e4e578b1b34bd31a5ebfd6d49c93a26b6da63615b81d5d6309bd6e073913ab1c9cafbba428909badc66b560657a166d8a74963649d214e57558c62cd581d5cd5ad288a2c7fb16b191f30d2593c6caf4486ad8c2a4cd1dd8653a4b1b55c8b2bcc73dd341365cc0d1f49daaaba86334c349e72266948da2e5ab0392a5e2dd4749ca3a9ab5d16360c331e3ea3c9e233f))))
(br 97
(k 8 14 0x7b23cdf2dcdb27e3b8bd4589341e2e6da062a45c9568d1528bb34335513890742af49db888d17433e068bb34388ba4556d42af49d4971a2a289a7692af45e99f0320693a2aa917adbbfa4411aa93e8839c4850de9ac957a0e67f9564d912bd2a59a4e84ec0c5b8e20a93a428969aaa415ea12e51adb3a85ba6a88aa437a6a7faf42f5524994edb41d54b88a25894d456422771b4867e2367faa66a22d3b8b83a91a8933c46a7a58c560611b4eefad09bc4499e9fdac9fa2b3511b838be8abfd7a234a89433d1524794e57af5b73916e9790345cdb2f51245cdb2f4f667a0f1d)
(br 109
(br 94 (k 6 13 0x8ed456115e4da4448a125c9124593946d522e54e58d53578d54e5254dcfc489096f8f6539535b0af29e3629c9bb096e6aa73150a78d9bf07) (br 106 (k 5 11 0x22caf9f88b31eb62151283a84224818491a899417f89f485721729f22c8f44d6e5095ec1) (k 7 15 0x7fa348917448a0e40c742c9b4449044d9127523a711252dc7ba6831d23274251d2be7e4fd1d83a84224451b4714890e2251a02f89a5148a35425151d0da448e2913fcea21c890e29118e8dbfc754f8468de45a450927d6e1c491122a157b04419258e9822dc8f46c8915e20612424a12289f2bcde8bb051a8388eccc83c5c61494eab9088a3552498b95395e4d9070734fa15427d)))
(br 129
(br 96
(br 106 (k 4 7 0xb236903132c6aaa3b093fcb9) (k 7 15 0xb2448e291898a77f8489075558e125ca744253e5ca733d102164b922b5a2aab6964a1226ba1c70a13a38a05ad145852ac74419224f94216420522206125c9345ccf53a5d08f1ad224391b2f2ab398899fe43a751622487419b4489723fc911c4b94e9d4474a18490922dfe284834391223b0945d728d))
(br 103
(k 5 10 0x13f49d224fc6c284b92f6ab25113b8aab111272e53ed511b2ae4e89ce46a9471d)
(br 138
(k 6 13 0x236856c57f1745b9638916266dd4505558dd848dd348da8c4dcd7b3b354cd3b555222f56341b7c425334fb549aafa4f626505ff39)
(br 68
(br 180 (k 5 10 0x1a46691a37d7a6adc5a12044757a669235117a48b1240d8511) (br 166 (k 5 9 0x50c256d141208ff508e31d0b72ac874ea443a9228eb34519364395646aa511) (br 187 (k 5 8 0x5ba226fa6c6f9acaba228b1725b5aaa32dec193585a673f) (br 194 (k 5 9 0x93d0d8b2c69ccdc22d6eb1927671aa1228b5b9be1ad064d546334b922c9149d6d11) (br 201 (k 5 8 0x2d69ddbca760c9bc2c9dccc20eaa20ec69c85c97ad53fe3b5b) (br 208 (k 5 9 0x109635831d51d4e48499b5123b331364592624ec61ad069c8a0b556f3fe3b5b) (br 215 (k 5 11 0x14f26c93146ab22c4953b4cd39458c635a3a44546245275b) (k 7 15 0xafa6ea1adc459568de3c5063ab1a736b283354445b9029a9fe494df354a1458d537cb62dd25318d62a454922591ad0622cb921491498b724d355189d88d6caa94235b169b94f58d27a1a222dcaab1650a2c4598c6b26a88a8c48a4ca1aaa35a0eb7cb15f4ed6e4771e9aa2226c45adc8328c931aa8dbfcaaaea9ca4b35446b7bd))))))))
(br 54 (br 173 (k 5 9 0x593544695258d346327e6b29a8b19a9310a5b916a1) (br 180 (k 4 7 0x151354b10bd5b8fa5499a2c5ab3f) (br 187 (k 5 9 0x9b9fe26e7eb726e475635548326d399fb7c46a7ed5) (k 7 15 0x143539163e8de85add2523adf0694e90a58b54475556fa724e63626c4dced273356e2ac853348d2c5ab3f24e5247129d364e5a55591626c631acab22c3d9febc4e8755095258843c752742450b367fa12aa8ea7224a6ac7563555399fe4c2748d5ba72929374e51d6f8692c4cd235aa2531d49ccd3567f85)))) (k 6 11 0x1ab1d17d515614ddbe20cab6aa234f2c62f4851f54d494d52e63b9123624d336aa2226c835ba7c59e7693a3b39))))))
(br 137
(k 7 13 0x8b46a8cb12ac9b2741237b1dd4655851906244967d4590733e3abd04191655c6c51a8a1f62a44abd275ed4c27b5b8da8a679398a84e4df47c54cf5ecd49324ea286758363999610b94e8da6a88b4688b9eb04c7a2249c1ccf9c8c133c6099f332bcdf8ec5c24546418b16f9aa54d359c8592e4559aa2ad1a519268ea8582c7)
(br 153 (k 7 13 0xcd0e70923f3b2bc60a9e6a8d566a3a57937454c133d07518a92bca1a8cf620f6353d3b2bc48a0e2355e66a2d070b08da7cc785a5e8ba0e9324a53e72304cfa185c91566d9d43212b1d6e3697a3e8baad27) (br 157 (br 133 (k 6 15 0x8bc1ca489ccfd7a4f8a0cfcc163af69a89f90a2e22f5b14c9bb1a8c2a4c71bd7b213175196f8327e8b90945ec62a517c1a0c46d3e28cdf8bd0ca7a6b53) (k 5 9 0x2767ebd2a4c72ce4f98e90d8c92a83532425ed0c2a4c7a691f54e7e4de2a60a0ea3)) (br 161 (k 6 11 0x66c5d0911753c619ca133f2425e952af041a44a19f9126094649936df242838dfa28b7a7cbd848bd7fa4f1b) (br 133 (br 169 (k 3 6 0xa0a2e92b34b927f4f) (br 193 (k 5 8 0x1559ca133f27edf212b1c6c4e5079f9bf17146c7) (k 7 15 0x9f15f4f13f091be9cc7494a6a2be925c8e22e51d426b62a4c74d89fa8d1f4251722c9aa128bb7c8b91eaf46d0763066aac9b6f9728d90733cc12e54653083b34b947509b1ab68b89fa6b638fa6e6315e1468da7c9ca36c745ec69323e41d5b45c2e67e9ac7d3751848a3ac74852793))) (k 6 11 0xff49c4da4f3f0bd458eeb393e63a4363136ad9063fd1617220dfe9b53a4b530ab639162153e930b1d059a579417fa4e31d634d4b1a6abd486121fe832454e49e4aa3)))))))))))))
(br 131
(br 146
(k 7 13 0x10b36d3315e46d3622e4fc6d33519335db34546b2c3059977394b45ec6d364b6da46e165ba673b0b716edb2f636216a8ce5be2cd2b96858af55199c4c2d2a4cad178dabab7aaea88c32dd2b36d6d5467f1d)
(br 92
(k 8 15 0xbb908a3548a94a94327ca32a62e5056b45d7b1b16a0e6a926ca096a53a2f4308d33d524d90c53952835d84f936bb49caca48a313e8ea4e2e45f0e09f5d99b17b6857d8d6f09f8bc6ef22ec93b58a324d6b0b057906bd318a3bdaa695a2e8dc4c90a729d85b54c8324c298f649d056b45c89926b58d91b3396d2d454c5ce650421ce6b524c3d8c6398c149a8446a169f29d76db16e4d8a9338675ea2e4a848af49551847d524ac6ce6c30bd2dc276a94f92627d3f5bc6d469584993ea3858a1cad4915933687174845193f0b2ee284593d88d4f45a0fa53a34b520e3e518875e50aa95d89122f390e65ecac51a558733)
(br 80
(br 158
(k 6 11 0x8da667f9450b4ff9c9642a2a1b6d1713a46aa6368ac7430d52152c39f9464092a5999c579febb10e7fa669f)
(br 170 (k 7 11 0x145bcad78d2275d266bcad74d08b95976489524fb348596b8da7e8ac742ff0b30e4221cc32dd524ad132a52a2ed3342d3e204b7598df2edb61f13f4ac812dd524a861cac644e24ac2e424f88ec6c8da3e90b7cbb6d8c344d6787) (br 188 (k 6 11 0x4e5151ff2113ecd28aac897a434560559ae9395649f2eefaa6890aaea32de7faecbf9464dc6e3a45ca927d9b49) (br 194 (k 5 8 0x11530219cfa48ab2c3149959b6ff0c3a4b349d9b68596616577a1a3f1d) (br 200 (k 7 14 0x4849f5ac89b035d5f48da2a90d3490a743fe424fb342a4b75ed0b148c35391736e2623b5d5346fa746d1d46fb54b53349a3349d13a669376a099a2b02acd746d121459b659c757d35490952cd328c33fd2b49) (br 206 (k 6 12 0x3fc5393ecd22b13045ccd1b4562613b39618a97f9a122559be88abfd59a692145c4daa49f669394545aa6c51964c4a166f5de3b49) (br 212 (k 6 14 0x40aba6693466a9a7d28aa6a3abe8da3a9aa5a99a2bcc33fc28e371d26651986cd3e8a30bb5493e6d9f43a3357d23f1ddad2490a2a95) (br 218 (k 5 9 0x17d2434d3342a52127d9a4e6fa33d1f2363a1ab1d1525da42cd3292b49) (k 7 15 0xc33fd132424fb344ed13ae84fa371a27d9a3528a8ea9abe8da3a9aa5a91727d9a2faaf30d133fc9cafa9d1ff4d136a1966b38de456ee8fc745493ecd3e8cd0dbbb85a27cdb4d89f379623351d8f89f2eece7d0ed24486babe99a30d131959c9331d23b7d35454b369265166519fe89854cad86951868992b2ec9f66afa2733f2ecbea8b1b8e89d9b661a275d6342ed164fb36c2574aeb346a51cbb27d2bc1)))))))))
(br 74
(br 158 (k 5 8 0x17651966af36c9597a6dbfc8da668ba56a3c4c5ed4346d3f2be56c3) (br 176 (k 4 7 0x12b46d554ec4192295b0c46e42ff23697a5b13) (br 182 (k 6 11 0x8d8fb4153569565292531544461ab226dff2111e599159dab2515154b52b898bb36dfe20d7f5c47115f2b2458749) (br 194 (k 5 6 0x123634ac3062a96cec90933959766dbfc52666a8a365c65b13) (br 200 (k 5 9 0x11b4b42eeaab386f26d6647abc4185d5552215544552afa2caf95b0c5ea424ce565d9b6ff) (br 206 (k 5 9 0x90922c0d240a9a4a4521b1ab2c30b154a86ff266264a09769313) (br 212 (k 5 7 0x14d204b160496d4461c8494a2a29ac33fd0b90a2355) (k 7 15 0x1f49d2f44458650dfe54511899642ca751b6fa4857aa693e7122290a241c77ac0b2a6f68a44d595165abeaba5f78a544ba242a8d757d121ac8fa3acb5324ecff44daa46d5328290bfd81187594ee9b490c39097a46b1aa695144521449bd1fe9dab34d5f462569b1cb693b5))))))))
(br 158 (br 56 (k 6 11 0x16d09b27d7a6a8c3468c33fd6b7113937d3f4d8bd45d8659ac4958b39c93f6127e4f9b711043954ceb69711fcc1418bd3493e27f513063a89) (br 50 (k 5 11 0x234d5274bd0b4695b444e8e46c5ba87334fe56162bd45cb39c9f4bb151a0c74c1) (br 44 (k 5 11 0x1f672aaa8e46e57132c258a23452566d97aff07d9c9414453f95b0c46d51a0c74c1) (k 7 15 0x2737105babf393554da4a52b123699a5b41444506d21fcb78aa9b610b78da6627f1d5b5591a6a2146ff2bd13475021534117a5ad84c244e222bd82892368a8c213ebdb08a927ea2176a927e221bd3f45cbd27d62608a4504b1446f2264b11063393ebdb088d1b57110aa90c2bd3051235081b0962a0a225445ea0430d7a5a98461ae311305124d)))) (k 7 14 0xa2acaf471354a93340cab69c57a469aa4756b7119a5aa048991342e5a1f4411c4cd24673611524ad6e474ffad8d53fee2474af44cfe97d040654e9fe54c74412d4cd245559c8b396d444774a369873fc5db347a2eccd3fa5f21))))))
(br 146
(br 137
(br 103 (k 5 10 0x51d3954d665ea2f2706793cac9c853a74cd4e5568e94f49e570317a95895d7e071b) (br 96 (br 142 (k 3 6 0xa1a82a8c0c50ce51b) (k 7 15 0x634c6accc736d5326ac6d1cc6cac51d6f49d179a9033922248ab299a56556062455928672246122dd7212a912bc694249b5d2a69a8409179aa76724ccc7272b0cd553a3df4255223a9aa5a94195db4574a12e67295cf4aea72a1a3f2d)) (k 8 14 0x1168eaf493cac6fb6d172725e84ac0cbd45d2247d0622379554a1958aea3f698e8a3a38912371d2372b51f264ac7520c914754750d1fc28adce499cacc8aa31d51eee8915d5b6a25253b84891999512a3333a9335e9514d4a9a6b2740cc72533305e8594f99ddc9aa936f217179c831e1649ab72724f0333333958c707364ca3c39534acc7d5941447322df8557953a8c9d0926a5e9b6a4a5733a38a8adf032bcdf4ce3ab3)))
(br 142 (k 4 6 0xc72773f1b6639419da17272ba9faa333) (br 163 (k 5 11 0x489772731d670b54c2e54f2edb7432f66f8db4d5215864f3b2a73f306c9927a18adc9ea71b) (br 198 (k 5 10 0xb9a1a372724e48a36c32533b2429f92309334136992d64e5092748972254b58499abb) (br 170 (br 102 (k 3 6 0x2253f33d332ecc3) (br 97 (k 4 5 0x2254f1335e9669113a75) (k 6 15 0x13f57448569545592437d369aaae93a5e93f46cfa2f4b342d4354d5d4cd232719e4e97ab928636d279993f8da164883eb557709))) (k 4 8 0x1224d8fa9ec9c3d982b9149a6ada9ec24cd))))))
(br 149
(br 143 (k 7 14 0x23648a7727182ff222c323660a3a9fa8aa0a2a50535456c2334ff30da3254a790a52a1266454990e644b34a6912b4bfe3646d335ba5f490959388ac6d3f49d862d2b1a4f4d7fcf416b1b1773331e9a46d454cca235511bb85d98e8dcceb6354b746e7e16f3354d4320c4faeca742cab6081ba2297aec9b46d9e1131b4fc2dd113d91b21aee7333d86b9) (k 8 15 0x3548da5e9c9ab7125f415844d4a9458553fcc35b51d5b8592f8b322a3d93359adc449668aa3a339068b3e9034b4c79dcf460636ab88da5ad4cf622304d54be8223688d565246d1522b3db088a91267c6d2fa4a54599824e56145497ac329566ba275150c14ed5442e729aa528dc68cf669155650b8e9455747d3351d31a8eabb59bc91b50446e8361566da2be8595f47636b096e9cc546a96f772a6b333e921aa5b95b8d983592ee679838122abbdb44e62a5998267d142d22a2dd66bb99e7d266bba2b1d19e60a2a599ea84338fe1868f10347d6c4995e7d4491b354674cc8d9ab036789ea855529d82b9))
(br 137
(br 92
(br 103 (k 5 8 0x4f4cd8d9833523641a66bd45c4f51d55939474732ae3703) (k 7 15 0x548ff3517b51af48ea231736c5497b1b10a9cad24e45d3550220cc24e509388a92f49548a2220ca1a447d47d55b090911bb0cd51d4474228d6920441984aa9c45e92a9125a8bd8511c989540d5b28c5eadcb0b54bec470a49c5492aa30fb03446ee89048907091844e4ea8ead5b651853a748d1073d47606244276f339127becf51d8b89d2bca342d8ec1))
(br 158
(br 142 (k 6 9 0x17a4693a28dc49c90345ea289089818898d99e8ad042160657a2ec10f66796660aee8a86099f0331ccea1) (k 7 15 0x31d571b66399f1b1b7272928b966aa85a97a5934ab22dc8b3e90331c6099e59455433918250cb347d12454cf584585112a8d284a2444da6aa46d8d4552d2aa88d65815b44a9a545b891549e8e2863056655166699c8bd17ab347d6d1a5093889c9169396eb31aa6fa731533cfa83))
(br 80 (br 176 (k 6 14 0x10336c48a135d5f448db4336c0a82914e47560860ce509bb860ce547ad91b6789144a7445549255223a8c736eaa9c9f44d62a3d99ecd) (br 182 (k 5 10 0x455772cc67d1d1d26a06d6099e8d3552228294a2a852648d2827d3a95146d155263b55) (br 188 (k 5 6 0xa295d3e8cf45d9b390cf46d15a4c744548ac7692a8a8275) (k 7 15 0x4748e9ec67672a3939aea3ab323aaec54122955188eaa63681b3c429466a84aa44754e58240d9e10a2749523489609aa9107d22682a4981a89d46aa8a3ece6ba1599c9094e5751c4d548848accc13aa746091267a2a8dc69391222cc6d304ea9d272639b64a5153a9f6fa31d036685fd8267c0d1b4563b55)))) (br 74 (br 170 (k 6 15 0x15d6056956551425494d5152528ae357d0693a922608b3524be369115257d4499e9d03a906d54bcdf207115992f8a99e7d19e608cf305068d0df4bcd55991246d036790b4be2abd) (k 4 6 0x713546f8cf8d8b36a84ec6cd53ad8c8da2b47)) (k 6 12 0xcd1aa2a47517acd3891d5b4a37106fa457a4696a612643aa3a6a91d3367281139668a2b69398e883848cd48d4441922b88993568e40e3b410bd33522a3a7361)))))
(br 92
(br 103 (k 4 8 0x90a2e46d52bb20c9b30d0b) (br 96 (k 5 8 0x11abb31c8baac474c72ee661148e8acc73984fe5cc71851741b6c255175198f0b) (br 159 (k 6 10 0x19ca1a66a330c6da6661adca196aa98c752546999871b155a1a7aa98c65198699c443d96e45cdb6a95531e2251) (k 8 15 0xd52dd2f444a4c6c1de6a1de424d53e46ece4cca1906bb6da2e28d8f4d127619432ddb68594d17431e9a7d2f637a1176b198e9d81cdb6b398f4d8d84fc6cc74d946244834758650d1b85e4c585414263693a222233513f212ea84a42aea6635576db45e9a28288ccc6d97b1b23aa0c9c46c874246cdb42c489064fa3b332ec61a8f26891b68b88db6d3545cc7468db6a97a56511575634246d97b2744944859b66aa6653443354515d8519873388ddc938754ec84a82898d8895846dd356e30e5f69))))
(br 158 (k 6 11 0x11557551514b336c8d89b6da672713f8da2ea1966177430e65dae71b6d85251a93aec9fd56670908acd4bd31c44da63649d33445436dbfc99933a1933183436dc741ed3f8d96e889434ed412863ac3) (br 164 (br 74 (k 6 12 0x9fc6d150d585a36999336d8834cc4e8a8da59c248d91e6a9466dbfc28cdf5846fa376305d36dbe47e6d5548906c3) (br 62 (k 5 11 0x3fd09aaae28ed043350361184910fe97c845d84f9b68d276127f99a61a3aa1) (br 56 (k 5 9 0x1151426a96b095144693a46d12ff12241b0c4898644b351d) (br 50 (k 4 6 0x5846697a5d264d51224e9aa66a3aa1) (k 8 15 0x5045dc8448491122a1b18a13fc91236cda3ae22863b8523bb511a6a97a2d4a184a8a11aa12f5fe51d9a619158edb44e9223a99a5e8bd335326a827c928d0b4454746d1d49d35543552423a8d54894226ca136cb342e8e5d8a18e8b499e9d334bdaa9044fd352f4c78d8bb9996611259c24ff475b6244835c51d6189b2454f5151d859342848ea74912c4b53369ace8cd285632ed47674ba13a5d96b09474ff244cd23aa16a861a1763142a2dc466d1ec259))))) (br 170 (k 8 15 0x27cb8a6b4d4746d1f4cd35436c8e36d1246ef63553f5b0ea4fa3a711b6bd8e64f9155346d166619b67d0e69d3373230cdc8e93ea729a66a3a4d4319b471574859b661a351d1f446a3a3b354cdb68db4d471ad92153e1c4d54313f306a6b59115aeb6a1b6c6d9464cc6c6fa370b4ce4e28685a673f2cd5d0e62ed0b59a66db16699c86122434d1b57725f1509d6da8651b05fe46d3f2743890a4788951a5e88a44a7a0d8695) (k 5 8 0xbab330493a422ee1266c2c3064263c6c399665db6cc3)))))))))))
  · exact (br 131
(br 135
(br 93 (k 6 11 0x14921aa4c6d5b52c69b6ca587da090d2a49f2cd4e92869cac8d10b3f99d6410aa92870dac9b6c3081284855498220cfe4dcec4da66cd) (br 105 (br 137 (k 5 7 0x8d936bd136d5b16b32f24ab16b39672b152528576192a4d966db) (br 142 (k 4 7 0x912f55d2e30d287212cc1c491306b6db) (k 7 15 0x24ca912a9b12c4790ebd16c7b1ab95b6c9f93f4957950426d52a78dae6b5ac614e59a1b3d2baa0c7d299591f4e52510e4da9eb62f32b2bb1fa1847e56c2af21c692a916e57af495ace675912659adea394792a3e0cf1f24ca74dad631686a528fb6eb64b56ba193f56e674f))) (br 109 (k 7 14 0x1f47f398b65aa34a907f5494c9da9eb98b7a8e7353c43b1843086a39ce26b71523fa4c1429365d6f47d522a6f6af8934396d19d1e23d6ec312d8f94b49a8e2771f51d6f5baccb68debda4a2da96d1c276a696c7ce6226b5494fe24d869b) (k 7 15 0xa91494fd6e8987b54d135494954ca4a7ea9cce7625a12b33504a7aca76a90a7b89828985b13d1f25e76b795acc2ccb529e269b0cf2dca1aa689a9cb54dc6c2867a4ed2f26e928893f4ed5326d6612eb719e9b05d215391868227542489635b622a99589b4ac4b6daa4c6e422dd3b12d4f636c0a569d922a98684394e4baa410d2e33a6c8d5e8c110a8892ea911f4b92667a6d2ac3))))
(br 141
(br 79
(k 7 15 0x2bc539261ecfe45d254ce16102439267fad5524363245cb54694316aa923486c65aa4648d60aec8328650d4b8589d99a471dd7662d2147d794950d5b91ea312a6a8b75387f99caf29d6a24d5392a6c4667a8e8b72a4fa3791942d2a4e8498e67f0a62f8a149aa4389828d07739b16b6ac666c2d6a139aca3b0b2dd199285dd0c8324d4edb)
(br 94
(k 6 11 0x21a2391eaf0c292adc565134764a62c8f47e668b9252dd714754ea324ab5a2e4e51d4ad4edb13b44d2b4764a53a6c24ace92a7614b39474a7278a72d946c3)
(br 109
(k 7 14 0x17ca0bfc3fe721fd1f1de8e4753ba093f8ba4aa314692ad68ba3c9d9465089528c9321c439264a97c772856a464d3928afa3ab7a7e9d9fe2ebb048b4c3892250a35190473790aa9498863fd764ae3ec305920d4a229aa4e8de92986b711a6a88d1e4a5418f64ec47a1b392272b2831d0be912d85bb347d274b5518c31229c97d1d44d256986a91a6330cd328d76a7)
(br 84 (k 8 15 0x7d3348f86a428cd3885bcf43362e9994e819c8c3948a191f390d45a99a712887130a33712663ead661a3230e1a11f49435398ba44276726689fce5855d63a605b95c67a5353d515756158186820c9333b0ca342c9b0539751a4992abbac9339496b4ce32a11fe3fd765199e57cff2936f27f1f4a586334a3a725920cbb5394d464acdb4cd9992d5356d8bc844ac8fd25179694d244fa535494e91709d32d243ecad3f1aa9fa73858e88f4747d0fa6aadd3bb689d8c8a14ed1754e7b41) (br 74 (k 6 11 0xb50c328a7fad5334957624aa0d64b55168f2107f21d3f2bd6330d3b5d8c348c5c504b5a1abe0e6932bc8f699fe899362ed872b) (br 134 (br 49 (k 5 9 0x2042ec91606b29da3b251024988dacc5c28ca7ac96ec3) (br 44 (k 4 8 0x2434530d1d58d6928a61aeec099ab1ce53b) (br 39 (k 4 5 0xbb1a7175ac69c9428d0ac3) (br 34 (k 5 11 0x19ca599ac0962a2cfd6f1865aa4b1f1a6519bc33b3c428fa6a8a33562e66a4a34d6a81) (k 7 15 0x23ad32ec176699dd53aca3a9dc944990250ad42856ac310228a8ece526b58205b150a34cd276b317146c3976273215a9864764a284b18b874309464e92226d0230d62271768ba4a5a9863109b4650230d25909623b))))) (k 6 11 0x9296a6acb48d2daa494e28d6b1d136cd041abd5f1027f5d83faed462ce8d6192511c3aa0457987676983faeccf146d330cb215e53aeca330c6f24cc717)))))))
(br 153
(br 93 (br 140 (k 4 5 0x2c51f5144291a9ececcd) (br 146 (k 2 2 0x5653b) (br 133 (k 4 7 0x25b494e52910b593353b) (k 7 15 0x4ad4116d5e657110cd88ad2ac851559b6c45692d33d1ab4950457ce6871714dac99a2549f14a5193e47b6c84ac90ab308faeb494f54248891968a1c7e829c9634ad1f2cd8510b3f88a522872d4fc6aabe42a925e8f939525294468a27e57924332425fac9fed3)))) (k 8 14 0x45d2b0af548a9b59394aca9a58a94ba764ec7b27e89cad6e4e4b59cc4ea8e9c97a9ecee32b315e53c972453f33c9f1833925a5e93e9f99f2b13e4894d2f67244cbd95abd670b13f5b8bd8c95251e9651e7608f41af49527c4728eaca764ed599cacc4f95e465479fade1658c54aba66d1c951062dd3b49522bd2c71789a8c1237b19ec645d213ab162929fa2e908eb63858579ff7b2929fa430ba392145c8b91a11f7d2dd255ea9b0b9c9496145ea4aa6a7a48ce547a58a491f9fd8d39ad91f525394a48f93f23d1f2cc33d491f5b8912becf59494968a76795f1395b4c488912f517ad8bd2cd5b9c8a11c43daa5252dc4a97a47b4c6716e549ce5647d2f4e676c3))
(br 144
(br 133 (k 7 13 0xa4c754557c598932cd5e4e56769cfd1f51c9cd0c9f95e69ca44e92a42881284fa2f54d25485464c3411439697986a9252541256b38afa1de63a4fd674ac42aec9fb684d99e579d54727d67a78cf2bd9ab513e335768e85ed851910258d26722eca7a3aaca72a4ac33fa185d974854e4c1a08b3a92acadabb10659a7ccd2cf1d96c5c1764fcb466ce4ab9a72baca9f25) (br 149 (k 7 15 0x16b6330d570c32d4a7468b324c6199cd54d84f8a0de51f33aaf6328f3f1aaa6a232d54aec28639ad54129cc1495767f0a93e94e929665babc8facab396e595472ba5e8fa32de4a6c34aea5b49a28aea82bca5345b6a4a4fd392863e91a4e97ab694586de58d24ab0d1c61a831f4a6b2524a4a83790b7bcd1e3ad3) (k 7 15 0x53ded8b5ac8ba824a51d5a94ebb07fde5479c85aa8253d14ff3057651e3b4b13e9fa3e28edea38b293f30672a3a3aa31ce9657d3f47c8ed2da634cafa3e1fcc1b7a7f435d8bb8875de867faeed651c5a8b5b7a7ea7a2f43b1b6c9fade28ea3b18e64fd47a584da4b4724a6dce54b69d4c36e7234d3f28c4d9469fadf395ac69a3edb1526d91136d419489536ca9b783195269d8d598faee86c3)))
(br 159
(br 156 (br 133 (k 5 11 0x166a1c650d4dc86ca45c561a7b02b199aaca77172e260ad4286c341) (br 149 (k 4 6 0x30cff15b2ed8669c3525) (br 157 (k 4 5 0x86a9a59aec5da2e59acedb) (k 6 15 0x29d6f24c5ed6cacaec5d81673db8a831d59d0d4452f4969617b43adb4c565a6a5d4c92aa6a59760c18eabb3d4a56129f1945e862ed25b394354c672ed66db)))) (k 6 12 0x16159d1f0b726d1f5191f3f886d654f475a74b30ca48bb1fcd35ee3e2ce2292a1b2b0ff3354553e22a4a3e0c3b8d24c18ed0d3b0b3a49753049da96acd85852c749a0a1a52585335414ecc14356b0b))
(br 162 (br 156 (k 7 15 0xb529db65998688a264ee2e94a5ea30c18ea5697d2c24c9b504b58590b598b395abc2f99e30d17504aa4ecdb4acce5788d60aec95a5288a3a22f2b42c42d41b8c76f22e31da4845e7aadcad0bb0943216a9c5e322e2c6a16ad92245ca72dd632b10bb8c75194461ad3) (br 134 (k 2 3 0xa5a8f11) (k 6 15 0x5a4b5a4b5430d75a49c45c692912565dac45c57f6b4b16262e44d2bc3a9eb48859666994b1730d4dacd844ad2ac10d357e2e2c2c8c7ee20e65487d5db4d4b958ce9ab17b6d04a4ca426e8baedb711))) (br 165 (k 7 15 0x1176aaea4756b7108ec2cbb27e924754f4ed256d9133fe5636e2f412fe5da576114e8b92b12ba4e64b7c5d5da0859a3f2b22ebbb082962f7160d642ee566d9fe36d9aa792b89c44a7896d3d594ee2e1436da2f2d888859529bc5e2617a96a1a66aa6acc2c9dab25db6cacb4c8bc4e4a0d336ee34f45c2b70d69a5a102d357942b54f525305418e9133fe5653d1d4ee5f39) (br 171 (k 7 13 0xcf859865da771712954cac85a564e9174952b69c3442d5e9599e42d5345d2b6993b1369da8d86bd0af2ee162ee569f1413063a86a228b8c19288f5fd4f57c7f286a9a8eff698d33fd76db27644d0b2ee924f85799f0b5acc356cbb4ee2e23ad30fab3aecc350e5642d3b868a3a3d6f1bd4f286a3bfc4750da1a8e92a2e45e7649616a32767faedb72d) (br 105 (br 174 (k 5 11 0x23aa7d0d1744cc9a3a89cac2f54756cdb45e265d9134450d53d5928260c7517a1aa644e5739) (k 7 15 0x14f23aa7a2286d0ca3c2c8ec4c64eb261a272b086a5b4f47486a8288d6549a1a2e9795b15b5be9ea3b6ca79b697c5e26179bdc5d8751e1642d1145d254bc8cbfea628659b275995ce48e92b4bd864ad474be82a79414bd4f8b837b6d0d4bd534ac88a928ea3295aa6a7a5ec325685c5cb0d067363)) (k 7 15 0x29ea9a2f0b12b465662d5369d89b8593b45d5325a2b74351d3b8e94354e228ca2edb2ccadc4c8b86f4b5296d96f0b51d8c50cc34e65650db62d5178587fce5614449cc5d6b15b4bd434ee5b412864351796a766db0ec61524da86564cd3fe732b1fe5798296cec8ca8696a3edbae87fb6ca0a4a8bc2edebb))))))))))
(br 134
(br 68
(br 144 (br 103 (k 5 7 0x13f42903252b253986b1a3b1b1766994381a3711) (k 7 15 0x186b71771110a4e96a2291a254b516e8dac85ba3475b8852d595757595a4b1f595474e62227cd34d22234887518750aa694292a444694e83490b254bd7ab318688a4e6854992a9e2aaa6c6d25167aca9b112de3e4ec9daecb3b791ba3a173f)) (br 136 (k 7 14 0x5aaaf3559493c953d564a1a9aaa9038ca5e9ed7493ab6a6ab34b1579aa5e8cdd449d95b2a6a9eab2d4893c9535d0aeb3f2b2a6b4b1b17624f2b30d1359b0a49cc353cd350d1367889ab2835d55f5c6b64ad5945e7f2d1b67f895a367fa26751b68d99cbb5a8572bd4f3e8ff53d135386916654a74b51f45da358612b93a6ea7de42facebea9e89cf62f39) (k 7 15 0xa32149506746cb71bd0aa492a3e9d4bd0aad50db1dc4299aa719b171b6b58d82cd6a75274cd51846a9cc35b896a9daa17b1b2dca33545acb69230ca745e327109d9c8fa3a97aa69aa13f1b28c3348d53986b7354e2510556a8d52f4e2610a75d6365f4cd16a752727d255461f4a75b88daeec691ba58de4dce453a2f2d55433c75aa46c9ca8cb7354a7dd692355a56355d5d50346e3281)))
(br 103
(br 136 (br 141 (k 4 9 0x47a272b1a6774f51726c4fa9c958ce5db26c3) (br 137 (k 5 7 0x9b5792b26d8f3951415e7ba792551e57272572d) (br 129 (k 5 7 0x23cb353c3a8b34f976b527ea7c941ae5659976c313ea7) (k 6 15 0xbb62c07b318e25487b50d3a4f91eb326c8b96aab0bb92ab6c39385a936559872731d3f8fcac30cb5939274b62ed3)))) (k 8 15 0xd340c55cd39ca3251e432b05e92b2117647a84b1619391c4a123f215a92b23e2e45c30ca72ed64b9a7a4d8c37114e8ba04b1117b8da450e564dc850b1b2ae939a6969592729baaea6a7f815e569303498d91b4fcd0b62c491b10342f428d976b220685e8652a142903216850b29a72b616b31b908a7a26a3a15b148529525632524e87a0646c4f94e4dce453a2e4dcb52552519408af25c93c4c929570342d1b26d4211349d4f69502a3ce5194a56242c2eaa6d651d95a4e49d674df0a42e9eb5103a7c948e99aa7a9e42d5))
(br 89
(br 136
(k 7 14 0xbb5a94e6194f2ee4b030ce3997657b6c139ada4ab593b4c819872f16a53a4a4fe9eb694fb192f618db2baad9f4a7de56b1b66fc81e2da54e9aa26c394ac949294d1c4d3bcab6b516e9fb0e4f2b135938bb1a72d4d4add353da58d3a2a7e34d3d9cc5cbaa5a2d4a74787e1f5852d6fe49ebe24e63a974f3795b978d56153d57c4c4ac6dd3c899a6b5494c3938c35d67f1f)
(br 146
(k 7 14 0x2444e8672bd03395744287926caf40c3d3f085ac9032718143d3ab7ababa95d818aecfc6850b751aaaf03b936b71eca3ad83b936b724d0b81a767209fafa5f034fd0f949394fd0fa4a845555d25687dd5b19c9134b692b12164ed0342ca6216d52770a5353f2078530cee216530dcb530d3631a684b120559666cabcc9d0f2bea7c2e5721)
(br 91
(br 97 (k 6 11 0x9d52519484244a25c491428a12ea42588914b4b7a84533a8b12569ea329d3ece44bd0c242589229d4fe4e25e9d4fe1f4d) (br 83 (k 4 9 0x14f62d3b95a270f4fca310a5ea5f03) (k 7 15 0x69b5448a153d4644655b93a1e0ba851d45890a7d4f672a19279793f162d34b5aa21f71484915e89f93aa10c441144912c4522145d0d36a9f49d2e290922bd1bd3ca6a7a4f672a49398c8d331ca186f9ca33272733f07d9c92b4ee9aa1a930fa791442c699f5aa53)))
(br 106 (br 139 (k 4 7 0x5084ba1ed3b8963392722867f19) (br 83 (k 3 4 0x69c3c96c4d19) (br 90 (k 6 14 0x93ce5491a6a494d43d2d524e37127aa684293c7b2172b9ca92a12bac0afabc90334d3f43d0bba937b8a5e94a5a256811f4852867247ca3cae9a40e9321) (br 167 (k 7 15 0x12743c87b6c96c4ca5a7e93c2c8c962284b18582aa04512c5a610b21535a55a52927e81c653d389f413e7d4b4e248462208a2508935886c42c7d908a1b88a2588a495a26858d342cfa37094c9d3943c51b892b50962451a634d2f378754761653) (k 3 3 0x49d13162d3))))) (k 7 14 0x1c529c42ad51710ba7a268189d2f62e538b894290a1c9f5ace416a53a2f39a78b11d449284ee5f4a14ee7b7f1424f97a58e2440d6aae94e8fa277516a8b837d3c5ea7e47c5c89a9c4850eb59cdac4393e58a3e90d3424f39526e229d2258a3230d4d908bb244b12f5472f)))))
(br 75
(k 8 15 0x34c48da5194854d08142861902855094d2eac3a15854fe420d34fe7294a15632514e8f885a07394bcc096325ad925334b5c285edc4216c9dc67281b0233226cd496d2254b54e69aa322e11a4d92258cad7651892c8492c9c4ad439ca4e8fc5cff6988fb4c9b28cab2ee162d606d5226102852f4b14d8bd29895a868fb4ca30a1639a651c4d03494fa2268fa4ad328cde1fd2f09146b1ca961adc45d255d89d15c8fdd48361895a87273fc4964f1f698b516a9b2be7723c8329e0620d5f12241abf5b12549e969ca8ba12b695e4c5aa0646e162711)
(br 159
(br 40 (k 6 11 0x1a685986b716e672ec4f8b55d94ed505b9772bc08e253851b0d0b2ed4218e5d96a3eb0ca340c5aa2f1b1768fb4e227b) (k 8 15 0x2b28ca4258b0cb545c90c946998630cc7176a74288533c441772522238942b54d9254f8b55594f2d55e8b88ea9e9db4c9353b546994e499364963629d6b2232581863a849d40d862ac9b24d4385adc16e8dcac8dc7f025391b2365b9ab5929b492565393e4aeb240ce46197685ca42d5178d9466a8c345ca79ca9294e454223e51b0c5598651d3ca1a3f2515e519255da9e4218ec311f29e56bb28c53c0c49d865654e8bc6c4da3ed3889ec2ad171039296a9b1a71f29daa26c5ea9d0a2067d1bca730d6e4ac95c7c235865aa6ca694f90a9cf63514e61a2e4864a2bc2ed4e61a162247c444712bca15aa6c4ada65d95649a9daa09f53c0cc342d6e4945596a618c33bcaca7a7a9591741c7c8896a285869b1464998681a9cf643))
(br 180
(br 64 (k 3 4 0x6aa4b8114e8babb71) (br 184 (br 48 (k 2 2 0x1aa91) (br 40 (k 5 7 0x1aa81d3cc345c6196aa7a2e6a9c427d3a6a96b4d) (k 6 15 0x29aa2a1e81d3ca6c5ca6b0c5a995618d5a7a2e274b53569a7118629a453e89a38852244b23c82a2dd1a214723484429cb58d90a5196e211aa5a8bd3552231))) (k 4 9 0x30d171834bd5f9ca32a4a8b813234d)))
(br 187
(k 7 13 0x46d3b10fb9911b191b4452561cac30f0eb5a2e92d0d4f16f8d95ea72068b82158653adee2508285865a94f395ad43d094d050b0d6e53ce7021868ba85791868bdc48be05198d82acce3fce4bb15957e72a7a9a9de057952529928c31870346cbb34e235b)
(br 194 (k 6 13 0x15d24446cc39594e46d0b52d6fa1c849594f394648dc4449d916f58d0a34eac68dce54246d3d12b46eb29d91b1a69b39c0af25d46196b39b88859aa51ce5434965230d5d45e3244d6f57cff53e235b) (br 201 (k 6 10 0x23e8babb1929c93a1e9ca172b13943e574f0a123688b0c88c94a74d8a12457144487ca656206c329d178c94543d03206a14469f5b) (br 208 (br 173 (k 7 15 0x12f9cb0d1727613b251f48da5ec32d4a79c91ba2e0440d0f338671fca314f0f4e92b26c5aa2f738da8442d274d52f16e6aac72b46e737112f87a8a49535819455ce3749034d6e51b0ca74954f9caba6057153d5da592f8794393ca4236a16190253a2f1924e5d9a6a28a74960645e3711) (k 6 12 0x9da3ac0c6d6f256a7a2f6357490a3288d144ae4288d2c24b434d92595897c84912869e26d2b53e2223ec345e33270d54963ea3af2a4c3c85a225397342e5739)) (br 166 (k 7 13 0x12755d455746aa36a2e0495a9e53b63391aa51a8a49caf5be3653c5b9432b29e737122eaeb02a792b9c91b25739b8a448dae29cd244bd39488c32ed0b50a36a2c64286a2a7695a9f1f29f0b5beb2256b510f31cab95a5f4f12f8fadec329ee246cd30ff8fb0cd32105aa57434d5472ec5bafa92b0c45e86d3938a7c9e8a49cd39c8a724e8bb0e3711) (br 136 (k 6 10 0x16361cd34b51b62d5f29e9aa7aa2a7296875334b78def45b9468d94e61925698a75d944959368ca9e35) (br 184 (k 6 11 0x46c69ac66aa37394b5291394be4e879494663696ef413a50b0ca75b9034b54630d7945e3622e71184922d4a745daa512ea8da5a35) (k 6 15 0x97a36c345ca4a726a840ce53b49e4a979198de04356b2c0853d6440c7f28d3ab190b8da5f812067213a3ce065246e324e529ec9490a240ce432a1))))))))))))))
(br 143
(br 140
(br 141 (br 97 (k 5 10 0x5e98f6308339d54549b675152c0a4e4693ad6b1a5ecac9e90a51982bb) (br 153 (k 3 6 0x555714ad634eccd) (k 6 15 0x2ec9f3fc699b6679761a6a3a92a9cfc95ae34d56ccf3e945182ff27ea69833b53867b34a69f53d30d044ecbb3fd4e3eaa629d476b58c2a73f4f8d34a89fa4f4d5b4a4cf4cd6d8cd639454f57b09))) (br 136 (k 5 9 0x5d93f61d6b53db67d0db3eb4c6da565db0c2ad3db1ae23365733) (k 8 15 0x8d2753d2055d13b42d2b5069b2127f6b060c85a612160c2576212bba28c33043354661c267f431a663a3c1874d50ca1987099fade485a6574c33050963adc166db54d0b50e7e1673fb7ac669a6e21695cfc58e9a4699abb17ad390b54504c395a7636d3b30ed32ec51d0434c334ea2df26a36d8db5dc248e9763596ec323e8614d585b669c246da56289bc50d2a90b0d82287412836b256b1aa6b59bc23b436d9a7096ac9c42566619b615b5de7e8bc74afd8c9e99abb51921504be9418e91a66dd5aa27a8ed0d825dd632dabea3aaaa7ad5186519b61cdaab723a6ab06d73317a63a7655563182ae99abb27b1d99a564ad3b4ce432f)))
(br 142 (k 4 9 0x4953d52d694a5495152f1aa979832d) (br 135 (k 6 11 0xb32f55b16634d8e6d97a388bd3d93531cbd5bc9431ed2ad8c71ed9f1b16649db64d65a36cc79e8db46b042ccab305b6d5) (br 163 (k 5 10 0xdb2f4c7aeb4d631256d98e496a69ac9c97d154b13d5497a6d98f1b) (br 72 (k 5 9 0xb746cd528a31d7796a37610db4e9a6608c18da6631c8d84d5463a6a99a2e46e9363) (br 170 (br 132 (k 3 6 0x24e8da66db31d49) (k 5 15 0xc14f7028dade83106b7e657527b6952563574a9a374552d33)) (k 3 3 0x49ca4ccd1b)))))))
(br 146
(br 137
(br 142
(k 6 11 0xbea74cd2058d574a799e31cdb878a533e3618e8ba17a74a51b9cd046357529c55782a0b328535485ad50250d995a5193828cce6ba615995f55d554b2c1)
(br 135
(k 7 15 0x49c7150cd326d664b85ea7487184812c4a1528b357481102bd245128f15d20535b09352d22c87a40cf5ad1f4cd2f68217ab32bacf25f028513a5e8c72f52e1f4509494d491a09629d2f56613a3aa82b336c812f5122c4a12754ab7038a4c952856667912d51023294a4292aa9827a95cd5265b906b319724e6adb0ea22a12c713da0a12590b284e643a8fe954ea5ac1)
(br 170
(k 7 15 0x14927299aea8495f5d2066da562de8594fa3e050916f5a64e2c5419ca138d9a844702bc8b794ba11a4b19cac335be97d5a54b342b4ccd09cc97d4a4b15069236c57decb7d3c890b7d866aabce6ba9d15d93aaea595d2767299933ba8cf578cf224a58daf4274af5ead2639b64492ecd)
(br 163 (k 7 15 0x13b36d0b292639b6d35bcbea7a668acd757a42d8e1f4cd2f6a6634cd2f4cce05112f26aaa6b0d75599587f2bdb72714aad9835719aa0ab24d5539cd2c444c1698639b75d4d64ebaade306aea5c245266a18cd32de562975d42d8e6d89d216c736efa4acc72937d36cfa2cccf2c57a66ccc33ca55e8cf2bd8e6d9831b) (br 191 (k 7 12 0x2b2adabaa7c9d7555c5664f4b0aca9f2752e8252d5353e232d15fa0a7b1b19a9e93d22f2d409857048bd04be90266e84db2c869a0c58cb51b5d4db2bd7a284b1504bd5857d142cd9aaba26a5986e5a99eae88a9d4b58339) (br 198 (k 6 12 0x9da0a7b2755ca793d93d2ca08afa7696b3aae9ec6c49c40d7d4fa0cb43048cd74599b6590bee854258a82c0cd53a66a7a22e63a065b39) (br 205 (k 6 11 0x81a4e99a375f59d172a6a4a2eb3b3c2866693d3c306ce45ede5be4e2a71749d9e142b0a74d34b4ae99e96a7ac1a7ce52f) (br 212 (k 6 10 0x88a2e5aa747142c8ba5f8b25e93a6696accacaa69da5f7927a668b367579c095d4f579b08466ba22a758339) (br 72 (k 5 10 0x99a4f5d6b442ecec598b59cb444b343348546cd56792e448b721487285660cf22a74812158339) (br 65 (k 6 11 0xcd64c4b4bd606829ec9ca7c0ca7a933346c33c89294b3b08b329562236bd27467b36821469d2bd1b5086194e52a75833915f4795e2259e2de8f2bc93ade8bb3e73b7) (k 8 15 0x11e3794367a9e5725a8dd2460ccc529664f582378fedb2bebbaaea794f9682869e2157e668d94f9c84b53346cc1afa3c6f26693ace8bb3cd699a9698250d3d2f2c823e4e9ca3741354851c45999f8119a96a663364f1127a9695ec11ecac93aae141afabaadaa6a7c9d5731e5a4f54f4b66655e362666dc9c93abc57b3ecbd5c2752d4f5664f6068bd3c9a98f6f9c99c2c4c0953becd463966999b6595253a2c258a745dae9615065a53d33233274e4204bcab6b2a56829ca932d1412c4c196eb65675)))))))))))
(br 142 (k 5 9 0x2ea93a734107a16825ca7e0a8281428a0a054a0ea5390a449153ac1) (br 132 (k 6 12 0x2870328cab36d272869bc2ca18a750e369b8a1acf65526669793355c7585d1c9110a304712c4516253ab6a9a276ba66d542cca73e99abb) (br 147 (k 7 15 0x2f4db418ea488db4fa8f4319a9ea6cb7ab64f54356e72275393a9394893b36d3ec6855aa7334ec306b6a1b6e8eb313f2bcc146e733716110b655a69a30347ae961625a55a4a3d753a33caed1d7a5a55d0aed95668da069d2d29faf56dc189fa156d3544790a5ba22286b346e8e9dc699a2be6dacdaf29b55ad82b7114853a579a660d74aadb4cd99cac28c4aa42850aad53e99abb) (br 167 (k 6 11 0x9cb4d57139bbad260ccca195d4f6724f4cdc6890a756d5749faf4cdaa89d2ca9ad74cd95c0d2f0c18190b5753d9ca5717) (br 97 (k 3 6 0x177034dd2b45d2f) (k 6 15 0x29b1b5a53f4cd5d4842bf2b50e16089bfd6ca53055f4856f81ad22077d6b4bd33672139ad92995adf0351d2f4867e51cbb24543182a6cde362cd7342e673b)))))))
(br 149
(br 140
(br 141 (k 6 14 0x5151350ca6ada36d7a56ccd274bd35f4d3e8ada52cd1f4c229b5553a87412865b683952b6308cd1aca153dacad927286a936e9ab6a525eb0c61945b699b33) (br 151 (k 3 6 0x2ba6697b1345d21) (br 136 (k 6 11 0x3e9875d335630c36369a16f41ae87da394d30eaaadc9c66a9a94cfc93a9e3fd53ae8d5c699b3907d23c9386f5cd3f4eacd43aeadb33) (br 96 (k 6 15 0x1170ca499574a94a4e5635854316d211bd1746d748beb431cb3286956194e8ba7461ac26a94f6d0176829557547938c329e434d2da1ab852286250c94d5d031d) (k 7 14 0x2bf33515274853f14540cbad04fa5151d0675ea3b4155cde2f55b5062e539415c4a2b131d234cd2f45096357998a0af4a74cccd90b543e94e618cd476662d2cd6351d6ad0c0d5a0abaadadc1be9f4793a2e85a7f4d2062bb03baac69f97f49d4f4fda657a16998429f54d3345dc2c58a4266ccdab39)))))
(br 164
(k 6 8 0xa2a6f39584b31a6aba1e43d571eeb667cbc1ed61ad9395854a51c9babe8f67c6c26cd340d9e1f5554493340d66d5)
(br 158
(k 6 13 0x12710f679413054ac2ab643da9b4c6c96a362dd3bb4ab7612eeb4d5c58d81576d28dab72f2ae5a55b97a8a8dca443d66586aa248b333ca5305433916a2ccc12be99d6d6f11)
(br 176 (k 7 13 0x2f269902596e285ce461a9f29085b04212c70ab892b414442e2a9de58d60e72a38c11a7394d65288d74599aa8da5ebd2223556634f41565825e45ee4cb36786794eafde58b60eee50557b4893a0cdb57eb6304d585cb414f0331d9e4492ecd) (br 194 (k 6 13 0x13713729d54506b65059e52c6c11b799ca52ae8b89673996a3ac10b15a571aa91259982ac91b8ea52d52a6aca3b5715796aba66aab11) (br 200 (k 6 14 0xa9d756525eab9aa8d9834515b9ca372d475692af59283111aaaba5e22636609394ed4746d574be8ab8ad28e9573551b9491daca2355) (br 212 (k 5 9 0x46d354b45994a2ba66e85422dd1bc09833927297a372914b56d594e65a66aab11) (br 218 (k 5 10 0x4ea23352b74513aa0c2d290d5a09622553588b632d222cd25a94af4a09831d) (br 224 (k 6 9 0x167713054125aa0c455919aa2aba8ea5a55eb2889f48d88119aa1306724e52f19e59b568215f8dc76b25762355) (br 170 (k 6 11 0x55d2f46cad8cf56e36609635754597d0497a376919a35562574bd6c43e943893568233cb3c0983390d55e91b3063b5914e4089cca54b62d5349ebb11) (k 7 15 0x1b150412e50adc891415b942a52ce7217a8eacc8933daa4b541609948daaf59059a94b596862e6a389953a4686566c456928aaea3a5065a356b24b559506227d1694b636aba5e1372d15d96b2ad6cd62295)))))))))))
(br 155
(br 137 (br 103 (k 4 7 0x1170bd45d5ed53052f26a6397b1b) (k 7 15 0x4e4b15845d46d1116e2dcd54451ebf943b790349ebe13cc71f92731d1124ed55bcde1713a8ce41883b0a8250b551157a5eb309d4b672b086f8d903888a5a4e63a3c3f14f99a4eb79bd67770b74bca3a08a35850288851a4e81a3c3f1bd2f2bd66892f29c93324f4b4ed1b42d1736d3a30caf254c745c5ba751a24453a2f39968a3a0d399ea3ac1)) (br 89 (k 6 12 0x15ba7c9c9ca2284857ce5434464f3318ec34ec3e94e84986558d64da765dc0c819439982bd4647d3cb7514c19cc2d2f) (br 103 (k 3 5 0x619771b45d0b) (k 8 15 0x40d0b4e53349c84a4f1b11bb3871205614851b35511a184f976a71acfa49c85b5539127b89769ea731b2cea1c44bf3f12745d134d27aa693927d1e23653b6c26d3ea3a730330d6e07d41c6d4d4e430cfe0f93f27909185174f9ff4326c6da9a8da3d464cd4388a5ea52068588d9568d4749d12a3c862aea424ea3a835088d0f51d1a8619775d5f54d2751da18bb1867fa9f39474d61868d28e9ccf48592a9d4751e4749d3554ec1))))
(br 137
(br 96
(br 142
(k 5 7 0x2e240d64b331c31d1740971615412ccf445c479ff03409854a52f556bb19)
(br 150
(k 5 9 0x1842998653a443b8d349caf6d96614ac363ce49a9396d98f0f1b663a2f3d)
(br 158 (k 6 10 0x1092ccb513a2851a26a59c24a7a3909186c6832e25b9433909cb6cb214f034092a5998ea98a5c6d2f5866b0f) (br 70 (k 5 11 0xc740cdb119638ee21f27465b64ab0c618d6451b68194c4658631ebb3310f6da06b50a19c92317) (br 78 (br 140 (k 3 3 0xc327317166a7) (br 170 (k 5 11 0x31c952cc273619a8db4cc591169e53c658189396e38d3c655994f4ab0c89166a7) (br 194 (k 6 15 0x3dce5864e62f274ec5f672aeab33342445cc758d0ec5917b892ab4ab284b5a4e6fa49d1bb0cd4115865a94f29) (br 200 (k 3 3 0x2c35d1b745) (k 6 15 0x33b71065b989cab284ad688e75ad6369e10fceb0ca72d6c33516132d742c934a390987a542cc699a92a89))))) (k 4 5 0x4e50909a4a94752c644d67379))))))
(br 103
(k 7 15 0x7b1ac9c8ea48a3aab18684a6c4cc7f42495a489394e9b5e85095284a4cd31a654a12b316a84aae062451d8bb5426a7711e42e3c499a66a94e4d90b7b548a9a9849c24b516aab27a8eb0ca78182789281e4ccd43d7a13661aee93a3d8f1b07d11e2c92a9d14ecd4f6064f5521274e53334eb6a59369d1f53d4b56652d1b6389ea9eac956a5ce4bcd8e2f11)
(br 89
(br 136 (k 5 11 0x2453908f2be4e819035165e99a729d08f4be06a99b67d1229ccb49ca8f3d) (br 106 (k 7 15 0x139425590b19caab495147127697a4ea1129b0a921dc893ed744d6342dcaf124a19c9034bd53879294cd1741cf41bc38abd0687af42d5412c6722d55387cb445e7ac2aaaa4a321bcaf43e82d89494cd0343d294bf42507221890f2092d389431d) (k 8 15 0x13b3e96a53a3c5f59321d3d284de096b18ce6f0f8a09bc5e0bd4f50220d62509bc7e2c6835d51dbf891505270a5172d4a747ce45eabc53986a787e2774940d35878618fb711633d14e3e94aa12c6238fc6194e0f8b19ea3ca79877f27a6194e52cfa4f65a5ec3e72b70ea249429d936244b115b8796c8ccec9b4789d2f4e2244a356cf61d44908796eb62d5564da3f7a56c9b4ec2f5564da768fd78244b69d9368f4750a4ec9b27a96cd4ad95b8795b4ecab99d25032f56e11e9d13ab72ba7d4774223b4926c4da3cb8a82891375509d574bd47666579a6b1a1293c67272f)))
(br 75 (k 7 15 0x47467543968ce1242457b352a41ae9ea194ebf8ff1769ce45ed675e842c9150672bd5866a1fe531868f2ac9b8194f1bc7f25a99bfd0f63adc45d03254bd5598e699862451d5184e8cf3943d1d5288f65c89467262acc734c9b28c8ce4d0a56cc726c6b5bcbc19c83246064a8918b98f11) (br 82 (k 7 14 0x1d454cff9c9029dd0431e736118eb1083274ba4b6ea4d5694294518eff9c817ac73950d0b0de53a15021396dc9d35464bdb096331d0b508c758adc476f217449a4a3210aa5c3d3b9e88f2dca24e48ca150227adb31cbdb093d4754258c6c43e7a21539ad84da3ca32dc8540863ce48545c95588a489dd0b1d172f6c250cbc2753d81aa64aa2e1d58f11) (br 173 (br 40 (k 6 10 0x8d274539a62451d61c0d530de539a73509b28ca730cf6bd08f274a72849b5b89ece49155622db45cc7) (br 33 (k 6 13 0x4cd1b26c538a74cd6e27293a7b1b445870354c4e58653861947715051154cd44d94e61946bd1273fa9e355337fa1edb45cc7) (k 7 15 0x2f68d93614f7b9aaa4698fe87d9c30ef625f7b9a87f43ecebd16e46d614e5116194e51c0c26d6e538b71fd1e4ce22db0a348a3b170d517aa9a066da2e849c4228d261b88d519a51ce50216e8da5f8922e6d922d517a6dce481a09032f4db45ec224e998fa9ec0c95266db45e228909b25b3554d5214f7b23699a1f6754d7a266b729e06355434e4aac45b68b98e35))) (k 6 9 0x2049ed0481a449e99b6113da0922408b5b0cd4b890247539a0927b0a36db14629dab172c2429aa95)))))))
(br 89
(k 8 14 0x48484a2e0fa5eb6ea636d76446e727153484fa27caf6d97634d094f55b8bd0c19f439398ec3286619430c1b7ce62f3b0bb2ad3b53d5b9c8a7b6d2133e868888eb54c10d5b3a8739167a2ada4ea7b118bccca9953486669d8a7ce62e0ab99a7727619434ed1d5dcbc27b3eb7abe1791e5d5614f89ccfc14ca747dbc4da76a1d7c4da7d6e27aaf91e424a74ed0c1753b61255824f54f1829caeb332c2b5c5c50575515498ea425ec25aa0f65d9f427a7b3e8d64da74a7122c388c0c2668495ea312e57a3e86103a795e7d23c53d6f33057b56d340e9f179c829e58ae77d3ece4bb2676d5343e974948af50c75aa10a4ec75830b)
(br 83
(k 7 13 0xaba7e9aa434354c5dccc2ee675b1124b8832449f5b846a0d6d3349f2ee2213e9d21583030a95dcbc27e48c44c18192e12e60c0d1d5195e6197697bfc578815293b4e512608db2ac9326d3e33cc1488851f4cd444d528cc15d848d34a5304cfcb8a1cfc42976a533cc1bf8c12449f1aa51982bb4e6e62a4810cd5b66a9ea73032f6b71b)
(br 77
(br 167 (k 5 12 0xa3294739398edb56cadb4d3b40c84a070b2772f) (k 6 15 0xcd4753d0a0cd6365353f4f451d4d3fee2a0cd49faaea3a4e81c86862b71b356ce97c2405bd0e13276da168ddac6f1272ee86979434e51181d7431c4eaa4bd8da76908c716edb4864e49d3f4ee06c3))
(br 161
(br 59 (k 6 14 0x6d9569f97669c2435612ff0a33551d84c2c274bd4f52184c6c67ccc5da161fc236dc5c468ba8e97ac30d52e9174699a4ea846da168d8ab23a99a167fb6cd3848db3ea2e475868f) (br 53 (k 6 13 0x4fa3b0945c4a984c31b684a767f93f21357506162aa3eae21b9225dc26364750334cbb49d1b998851b667b34c228cdb23d118b98683) (br 47 (k 6 14 0x2dccf2acd336cbb30c671aa7b1868511d2746e298c261b048b9fe61c442353d336124e93f3e98699c6c428d32666995edb849270d91d334c234cdb3ea2e2f5868f) (br 41 (k 6 14 0xfe7fa8c9f2851146c8515e7b1a661a165da5c3fcc349d6e428cd519aa88a244f8fe57b048ea4e88b3c699469d9568b903534ff6d90328c67cce16534a53058733d338d9868f) (br 35 (k 6 12 0x9f3fc102a33561299a2e8930c51a228da668b986a515e214c261b0460986cf0d34bcffdfaba818dba790349e6656d4d1eccf3e8ab36e2e36d868f) (br 29 (k 6 11 0x4530ccf10b40cff8486d97b27a087f57ccf27e2e61dfc7f9098d98667d9c42e7e2ded2608d530d1167d3c819036da161858733e369990342d3927e2e145b91ec9733c852c4fa36d868f) (br 71 (k 6 15 0x60cd52184a9e67c0c81a72ff4bc5ad4f81c9cdf8cd308d3c399f1b11b6d9a653e0697a4f332062bdb7172065794646c7b69840a95b67d23693a428b9b6c3) (k 6 12 0xaf236ff30ccf24e1fc6da7c51a4eaf1b6ff8487fc26d613e57c254128288bfeba1827f57c9f33e2e2dd1b2f4ff33d877f1b68190a8896e859fe30d338dd9c2855e67a0645d56698b76d9874f))))))))
(k 5 10 0x4e5034ec4767281aae88ccc475826aa23174bc36e76ff0ab81a6727))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, true), (74, false), (80, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 75 = 1 := hmem (75, 1) (by decide)
        simp [hcell]
      · have hcell : c 81 = 0 := hmem (81, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, false), (104, true), (135, false), (142, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 0 := hmem (143, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, false), (104, true), (135, false), (142, false), (149, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 0 := hmem (150, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, false), (104, true), (135, false), (142, false), (149, false), (79, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 80 = 0 := hmem (80, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, false), (104, false), (125, true), (92, false)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, false), (104, false), (125, false), (95, true)] hsym ((((((closedAll).2).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 96 = 0 := hmem (96, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, false), (104, false), (125, false), (95, false), (92, true)] hsym ((((((closedAll).2).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2.main
