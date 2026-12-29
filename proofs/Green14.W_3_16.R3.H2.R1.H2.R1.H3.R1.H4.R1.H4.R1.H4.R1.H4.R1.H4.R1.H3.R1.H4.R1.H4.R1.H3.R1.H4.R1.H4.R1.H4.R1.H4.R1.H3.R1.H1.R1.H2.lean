import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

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
    ClosedState 116 238 (0x1800090000040000000000000000000000, 0x5fc760000000000000000000000000000) ∧
    ClosedState 116 238 (0x40800090000040000000000000000000000, 0x15fc760000000000000000000000000000) ∧
    ClosedState 116 238 (0x800090001000000000000000000000000, 0x5fc760000048000000000000000000000) ∧
    ClosedState 116 238 (0x800091000000000000000000000000000, 0x5fc768001048000000000000000000000) ∧
    ClosedState 116 238 (0x800090000000000000000000000000000, 0x5fc769201048000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 146
(br 159 (k 5 12 0x13e649ae3ac549097ad92c5462c493559871b04bd3d8aa2c9ba8c6894e7325e669ca96b3) (br 144 (k 6 11 0xa3922649af4b604cd0731aed52ad3759ccc6e97e69b0c66a9aba99ea88ab28cd39e86baae67131476b88fd1d36244d75f9bb1b) (br 104 (k 7 12 0x5452924c6ba6eb122a4559e35c772849358c6c59d9e5894e59ca149c4c6b9531628ab5e26aaaac28d4b47d264bc8b2ad1352d4e14e49a34cd2f4871aeaad35375886bd343aaf4cd8ab4c4bcbf99899b3d294555e14e2b4b94617f339d8a3899a6b3) (br 154 (k 6 10 0x10aa5ab49f266b309728c51c3e26918b369a9c236c32ac9b28dae4f97eb10bf5191629d5626f4b4ed392ad66cf) (br 79 (k 4 8 0xa9ced292acbd99acd1b) (br 94 (k 5 8 0x11509b6b97ed90ab6bac46ca6e948974cd664d9564e50f32626a7) (k 7 15 0x15b2f28d131aea3a726d0a33e91a9e95a811b249a5448d3347c9325ed6559114bd3d476964cca79dd2425d15b5956c5e3ca5a7785153b7b0225e9eaff53a58d38fa7223d1f8adec4565e5197f7109dd4d1d6c8a5d4d3b678296af47ccfa9ccd1325d2767)))))))
(br 110
(br 83 (k 5 9 0x252bd4843aa3a56840c752348517030cf56cc181a4c9b13d8ea42ab) (br 103 (br 97 (k 4 6 0x2bc508ab3b88f4593d40c0c478ef21) (br 85 (k 4 6 0x22299a3690c0c4cd1b81a4313) (br 137 (k 3 5 0x99a4297c0d17) (k 6 15 0x94a8a8ea36d14849f2369d83364690ade8f13aa11f4774581651e56a8cb64ed3948d214bcd62468f13e7d1dce6484a34bcf627b1b4451748d334852703)))) (k 7 14 0x25e90b0ca8acaa2a7a45cd135490b0d3a20661a4c9a2acae242c322655a4cd640c4eaacfe30ceb330bf2bc9b4995646e8699a769189d13949c5c752f58729094aa6932dc67275a28b8d5274d724e060cd819fc9355827a6d819024f591459d49d2544ce7a97af58613e6bc0cd189c5445cbd61a471f)))
(br 104
(br 142
(br 145 (k 4 8 0x12f4ee0687a3654546cf21f1f) (k 7 15 0x1529b9358a87125652a3071525465390e15651c554797a429f95b645612ac2ad5ba3d56530302b546a72dc3254697b3e0640d573b10324cab94aa34313a4ed9e51d29484a353a92b347cad94e26e9ad2d1b8a92f4a63ed3))
(br 102
(k 5 6 0xb10b155cd46995681d551f2363a86729c7569a0715)
(br 106
(k 6 11 0x11649ac521135a595251d5752d63498ab8ac4d5548c2749313a49d24a74de6629e869d845cce26b30ad679564a52348526588a2a44d78aaab03)
(br 94
(k 5 7 0x2acb114659a7446d4689903558d7324756996715)
(br 70 (k 0 0 0x0) (br 162 (k 5 7 0x34cb325253ab491a7446e7227cd723669db561a68a74dd034ec55c6d3b15) (br 138 (br 78 (k 5 9 0x4d5ae648a3a5ed789a8ca70d789aaaab0978991e51a76b3097db59d9c929b08c9a69334a6ab03) (br 166 (k 6 12 0x44c89c6c970febf9ac3249f89a4c948ba4fa9c4d567898d78189b966c935da644c9fa73674de376d1134ed0355889b4233ef3352551f4cd3b8de742cd2244d3e4fd2f6bd8499a3e9d96755) (br 62 (br 170 (k 2 2 0x40cd3) (k 6 15 0x89a6f3951c2ceadc6d37a3b72b8abe97971237399adb5695942fd6744efb612269d95635e0659b7a5b71b29)) (k 3 6 0x236afa5e8bce551)))) (k 7 15 0x29687c4c8993cada5f394e844efa9d4091e21f1394a6ea319e5f979544abca43eac45b55b9caae9d51c6c4fa1e5694627d53a583ede5512c47f24ca69139ca748992aa5ab636ab0a9a74ab99a5244d262754eb30a748652588fad3))))))))
(br 86
(br 106 (k 6 14 0x19eb334c25d6636493275334a60652d1d8b9ac4a535819525d2064d9568da1c2ae9294a6acd2fca484eccc66953299a9b3131664fa066c9032ad9a4385066691a746685954ca4d98997f55) (br 102 (k 5 10 0x459945723cab2363b95246d3e236a38190311e6194ea969956cf47c5551d81a2ed9) (k 8 15 0x69b3ca72369d89d4eccf47d87171a64bacd3f14643a5e102c31022ad916056fa4b045bd45a48b2cf2a467952a79e89ec6c22a75b21463894e97a0599142a99484ecf4305264eca52b0313d8da8a559332ac4f91747523598972cdaec122687899a2f3d4be069cb0c9eb253a08bcf587034e49712abca7ac13245d5791533d619665b9562553d6997e60a4e522a58163435cb38990eb397f290e220b229791eb39669d15b634ea40c7727cb34e89f2cea9a8d2413f1b43d11a5a5e2cd7f79087ca4752deb4a1e9d5462643859a74a95e6965fd54a588f1649f28ebfaaa811c440a52a1818998fb1b2052954cf59e08f458b70327c9311d4a606ab48c40b4c34d7994a7ac9102699565493ecf2fd4f35)))
(br 80 (br 164 (k 6 14 0x8b246b3678444756bcf5865e9a634c9b5892633cb15f92334cb72fcbd53cd46997a67861936599a73d4bca3255ae5f845b4cbd2fd4f1d14ecd) (br 176 (k 5 9 0x1850d75492b3d2a74d08167a748a8b32dca34e94ebd33452c9369a369d8a733e0629d7a1c6cf1d) (k 8 15 0x664a94d49f9299ad3430e6a9d514b397e9fa6b1d14ecd08b2de065e9b2499a624c9aa3acf3649ab4cbd5991b4ec674cc9f2cd135f861a66699475b0b34e9b258a542c5119aa2b136bcf44762e29c935493e2756629d7a4f4b344ece27c9111d9eb5cb381e744e8b319b3f54c889112e8e33509f9a99aa90babd9ee446689f0c328cd3ad9432cd2ad79ee141634d274cd9aa2aa2a3a9f8d924cd311d679b26997ab32fc46d5389b5e7b79))) (br 158 (br 56 (k 6 13 0x40c2d8d6668f64d9d4d927c8193ecf3244aa42d312a364cf3263a12b0327c81b3d333266a61acc89a6659986bf) (br 95 (k 5 14 0x8da6c1ae8ec6db22ba523592645d9e5393751666a32ccc3) (br 83 (k 6 11 0x27c953249ca8e4a847a8d924fc4c205825499a334cf3053e334cf2c88eb04bd334ea9cc0c5191e558812ad2ad3266364c1819a665) (k 7 15 0x28d332acd31a68889b2acd38e97b49206a19a65f13a559626997ab0a2b1305e8d4408a2649741b516c14e935646528f864af5516c84db0d1334cab58a544d5463da264d9a6455355252a4d069c75b28f8ea2ad9e591a64d89d2c52a651a6474bda4a6e1a7352f62608b5eaa2d924d2ab3)))) (k 7 14 0x26653a52c1444c91a99489d29e934d2f45454e40d3b94c7410b29539b2cd2265991d47d3f6b97f1526aa2a2b8510394854d1b6b94e9d2c4d4b23299aa8a54d3f26f0344e2a1924fa9d9b6d133ce9235263a5e99b61)))))))
  · exact (br 110
(br 97 (br 76 (k 4 5 0x113274488b30323a87a542552640a2317) (br 156 (k 5 11 0x2420fa288d379104a13691b2acb30311b4ae269e9134ae428b11e44ca1704d747c618d956bd) (k 6 15 0x12a4ad17459025ed84b0a42356c4852c3894448197a4903a9ae79819031c97b791642bc66a2e568b8c1625119086f28437ac4814d57b29))) (br 129 (br 76 (k 4 6 0x11e50b3c55b54c11564f936c5) (k 7 15 0x2c3354f54535c979ae8ec848d8679829d30acdd153717b1b5186f4449da8ce628d35444f64744798b350fa538af4798acdd1d1155853af53629cab23695b3c4295647b144fb0527391aa558ab142d5578d5c3ac635ccf214d58d9350ea4f94e4d9466bd85113c88b61d6346d41248af58c67c6cd7156bd34673690d54992e17a6aa2d3f4f9464d91b4fc9f559aea9)) (br 133 (k 6 9 0x4cc9746c9fa668d946791642fcab9985ea7d1d5191d2ad2b9fa37290de89956a393651926a922e99) (k 7 15 0x27eaf2564ad47a9c6c35d629e99a09558a4266ca4594e49912aa995ccc4599e5784ca54a98d857cae66931538d9269b27e59d534fcbd9c867b18ea19ed12f454cd63a6ba8c4ba1e8d84c91f1b5f8bd344a11213a926bf5190f2a62a6571b2969da36a3678a96b89f2f427cd74593a60a36691a25e92423d164f97a5908b306662f6372916754d2b8d84893e7f2549345aa4995589f146bf2ad3713))))
(br 98
(br 89
(br 129 (k 7 15 0xb088b6fd934ee5e4e67a90db42536d978713ca422904ca752938dfc484e2648ec25729364964a4b24f92264a544a866df9169d8913265e4ee7a22e42a707922cc1949564a49909fbe877394ec4c27cc91e49526b13bea7737) (k 8 13 0x479234f26c51eda4a94e92cad3b1571308d13a9f3e8c127563b78915f9132269294f391024ea449294e89a3f2b45cccb78fa5f90b4cc4aa4a53cad1d2728e8f44ca729145cfc23d164e8a79f92522e669d98612264a3c6f15694a7d634cd2f89a5c9b92a19a529094b9291623c9d11e951c4a72a3370e694a7f259592b9d82ca726487b4685a36a04652766624b2b4ec9561abc12a4cafc53a4b3d2528fc86562432ba98a3a6a99afd3d9d890cdd535bc4d4d260ca626df))
(br 97
(k 7 12 0x4a4c921e23e366f8d957892a733d21f2f35649a6628ebf8dc4d172b12a4e90257aae4593919a9ea0535326362b69bcacd74e4c99993925ec94d6771724a9b89555898a55254de5643d3337e272124266864cbd21334be2c242a2329364993252a244b4a733d2c6b64bc9c964913266e11e55a2c55e1c9c9329d2629cc6e2703)
(br 85 (k 8 14 0xb4a735315e52c7f2724cc3ca3c6ea72b4ec1291e4e66b879439f65651c88a8f2bcdadf33059d21949329511ed195a4c958a3a7d2ba992b4fca38e69f998af49c2c43c23e1e97a2e5626687a6b290974cd0f9ace4994f8265170f25d332544ccc194a6e4ca7e420879aa8e49ce4690d23cda42c8935894d9aca4459ec8dadda3130608ed3f948779c89fae7294e4991e96101dc74f3690af304768eae7292262f88b1ac810ece29bce49607d616da4988b3051b89a6f391022351d388f729264b20b1b9a7f29163392653f03) (br 77 (k 6 13 0x56d2b49477254958ee930b227cdaa98ef830ef1758c589922548b1b56e4f84aa429f6f849a445922c45a7d4e255af0312a95a2e1dd270b08dac6df1cc671be4c9fc8b43d3e9092a116b729e0713) (br 133 (k 6 10 0x8b1ad4a516af37c4f8bf29c9545cfc2fd2b1dc9f92ace19e47d4c9d4a429d274545c8429ce629c9d99a262fc4a9629093aaf23aa749b442fc6725c47abc2055e4b91e64a9d2717) (br 129 (br 61 (k 5 9 0x15e538ec48dbc539f49c93e4ca52adc5c4a62623d6e4f92e6f879538a723d5e93) (br 57 (k 6 10 0xd72dca70cf29d3e5891a7d05953dbc62c67932479ad13a5913b5847abd8b33cb744e3611ea72be5693) (br 53 (k 5 10 0xa70fa89a7c970c14f92ed711eaf085304812748f578c137c8f5393223d9e93) (k 7 15 0x13744caf08f5792e4f9be67b1a4b16e6795f1b12624c972a649adca727c53c4cd74ee5214e4e9f490a263b24289a4d179c88115c4fc6c4893e8fb48b735c9f6c89727d328b16e6794e4f81badccf29d265b)))) (k 6 11 0x1396fa6687a7c4fa2c59e3637ea69b93ad104a9a2bf27e3646d6e53867ca53199929274cf87cac22ea64ea5694a6f21)))))))
(br 104
(br 100
(k 6 11 0x33d2a474e28993b1b0754793a23c9d51825a54a32a56e2748f53b4c11ed32bccf29c9d51c2c2751b51c0c98aaa4ea3e44d0b3b91b23b2b42d1e44d4e9310e4892e4991eb3)
(br 84
(br 102 (k 4 9 0x11e4aaaca342cbf34ca711675) (br 142 (k 5 6 0x69cdc6997e5f19e2cd271314d6792144d2688a5489a16519a6a7) (br 62 (k 4 6 0x8b15669946b108f559fc75) (br 54 (k 5 6 0x24c7511e5f87f24d2b6d0b35e4ce1676d9c8d32cdaf4d) (br 166 (br 22 (k 4 9 0x8f2fcb328c44cce9c9229327c6129cb1) (k 5 15 0x5d11f4aa6ea7a26bcadab8ac6aa99c16465216daaace44995659a4467962d71569f)) (k 4 6 0x6715659a44599a6d71a68d9d50f))))))
(br 156
(br 60
(br 146 (k 4 7 0x24c5f4ba378b334e8e5baf4cd) (br 182 (k 6 11 0x262ada6ea324c8d88daaece9ba43134ac2acb73e9268bc0c52e62a39af0b11e3a9265393ad31472059e3a8814e9261291d2754eb3) (br 152 (k 4 6 0x66a3a8dc4c66a3aa719a5ea3b37) (br 194 (k 5 12 0x90c4c8f4dc8994e167131c53729efae6a75ad19b59c9a4dcfabd63489a768da16cd) (br 206 (k 5 11 0xd340c292f26b85baac33a74fa275425f9671305b9f48f5597c2fdfc4997e274bd336c2a7) (k 7 15 0xa697a4ede4c699a1142d2231d1b449a74cdbc99435a65534cdbc8d42ac9d0cdbca3aa0a9b1b51e2628e5baacd32f94dad88dde4b39b9f4bc93a2f561334fbc128a44f1a8f90a5f5453351d4bec3b509ade49a13b5b4dcfba9))))))
(br 44
(br 102 (k 4 5 0x5894eab1623f94ea311ed3) (k 8 15 0x162a51d4850973891b9b91b58531898b794bb0a2d3f0fe67126d32162690b1bb68b3afaa3135a5aceb14bd21e685594151e3669c4c5f5fd5bce8bc92e98c4c948a344cb18ddb71a7d04d21491b6844d567f2c4fa1a88526e7d3284d17c59d798d957135fca7ce97f56d37aad341fcb129d4689966284b169af4bea6a8d8dcca56f46d37b68909f435287522ac52d4789c6d45ce91b98857c0c4dcbb1b34ec31d))
(br 36 (br 146 (k 3 4 0x24cb316253af4cd) (k 7 15 0x2068dc7435134bd274b13346c51b5bd1724c8d9f4bf1a68fb392f2fd130fa3693bc12276759855b3cc0a74b16bdb42751d29cba668bf09d3e9ae5f96159c4c6997c4d166a7b6e7459d2f2c53a17c9793aa6cdcfa1745f17ea74dcb15e99b552269b94e4dd138e99b31)) (br 28 (br 146 (k 3 3 0xb3162bd162cd) (br 182 (k 5 10 0x11340c930a3b3ce220902b3093275677f08dc4c4d4dcfa5991e1169fc0cb18d71342d1b38962a3) (br 170 (k 3 4 0x81d6c5f10337) (br 176 (k 4 9 0x5d1134dc65589037d6351d1b58ea6e25) (k 7 15 0xbf23695a3e46d85ad8cada9c42923e2447524c9dad93446da65597c27450c6c106fa66b02813e8a69f46a2748146cab0d46693b53184ca1ae51d41b3a9f7d634cdc298d61782634b1da8da93466e17531308ea043f46ef228d4252d8559963370bf2065f0a44897e4dad87314654d669d0d33eaac4d51d506f25fc6e279d))))) (k 5 8 0x38db4bbe1466d5450e34408c23a922c68b48e99b6130b35)))))
(br 60
(br 196 (k 6 10 0x11d54c99a3a9ba5f412ce5f69a6ad44a0a8a38c8429c932ecc490c44ae8ab42cb324d22b8888cc55d5371a5b4eb69) (br 204 (k 6 10 0x597532b635711614c752c6ae2d71615b69a5e849ea53a66a7c88a5e9d8b246d2b42d114f941535611c4d54463a226cf1467f275ae156d54461f79) (br 212 (k 6 11 0xd5a6ada66d4447d33a687d5b66b61504429aa3554d2fe53e76824dd1d544aea1ece99a3ecd6c2676437911329c8f4dcba2489b9f4bd42cc525) (br 220 (k 6 15 0x5866a9da3aa8a42a084d2458db48506f39d135851f78a5d1245e89a3ea14ad941486262fb5427c9d5392a90ab68ec4525) (k 8 13 0x53535c8a632b2578d262534bd3371a9f13ac2b229893b4c71ab6b5c444d798dc46693a0e89ad8485356da7514d356a2a0b0a16346e8f4d545175048dcd6c29111d35e9a6a90a25687cd49ba6b1db08934d487a3a6b42c69a163f13aa6a3b1ba085053589a16d51c4859084de3a879ae5d17a859889f274d75352147623791455063ab49315049ada4ba244755c4922627d2f50a09da0d84e22377926b61545aa88a4bc9)))))
(br 188 (k 7 14 0x1134bcbf334c88ba44d2f3499a6108b46d63276269797e66a443349d2869a536226a90b991456aa2242a6b210932cd2223c6521d3a428641aa40a847d958cd2f53e1026a9fc3eb3c756b94d446ab690b1c4d2266a5e51885357322fd2f334c24d64259) (br 180 (k 8 15 0x11b09d288c2509555b49d388da408a11ecac2c4d51c6da446aa269d410228d852a0e89a988752c481b6aaad716e499022699a910ce4f9aeb68e2488d545c6712a50b5ca6a44ba35c519425992e6715640a7c753e91b42cb334ca35e8b316650cac588fed71d4da24475669a4c687a1b4bd12a50b5ccd348692f4cd275224f86435c8da4471268ea24c753e8753697a668b313e36a8448ed4d70712c69a244316e44d4e8753699b6d4c4350bf28d2f458ce44ca38d93a51e62669f45897e66d565249) (br 105 (k 5 10 0x254852842dd2a5194266ac48ea9c509d4aa951b0849c4a9a88a7459d219593a3aa3a93) (br 89 (k 5 10 0x554d799a2d531170324a9b94e89a5e90cac97a0689aac5fa4a6aa6b3b1470b) (k 7 15 0x8dafc8db3ca725cdf15e9f93a8d853cbc259aec8922952c51333451e572145c0c8988dafcaf29d270b177164a3ac6062992b4992ba9ab60770f2a667a232b999039d911858989aeb13363646c6b8fa9d54626ab0d7458ceb19614e857d73b3a7ca88c2a0b5c98c76362364955424b5c8d98521818a6c7616a3)))))))))
(br 80
(br 107 (br 146 (k 4 6 0x95967294e5171a63ba7a3f962bd) (k 7 15 0x4a5114e57f2bb13256898959a91b22c9b9495d4d5556373222c7f26d52476725754d6cd84272b49b31313a3f962549b295b0e746c8a94a4d92c4750eabd4749db0e444e8bd2745fb0e14388be8995b17a9ac4ec3791392a4d928eb6256a92f55d4d6261a4a9365114acf42baccaca9dc6d354a4bd356260ca39aa529364b14a83a966bd364e331)) (br 95 (k 6 13 0x15324c2369997d254589493259474914a88b548df22d7ac3137255474963699a8c1ac8b95a961d6661028b67926b303ac5c2059abd519262bd670b11b4ce566f94646d5d5e9614f66b13) (k 8 15 0x4a49d334d945c0cb72f45197b0b24cd503ad2d2b27a94c2d021aa4291f2b102679271d0f50f459693652a24c8b818751648b54b4c21c99204ea2954e2bd3a093292526512b4e4752e88b3e8da81256a99613cb3224a721176194a759e09d67c4c4ca54a36f9374a481252474ca2733d40b3db2275374f4958b23a93e4d2568ea7a4fa9c69e6aa09618ea524fc4c8e92f5393d26a6e89cc44ca53256a89d0f2248b294b557a494950674ec4d86b3)))
(br 146
(br 95 (k 7 14 0x8f46c810a410258d8511505b23911b306c2a0a62491664ad174091b5e898d4d3790ce42f6f246ec298ca413f1b2f52151a66958e64852b899134d87322d3344d0b33d66710da4089dacd1b9fa2e4f86fc2d3344e4265090b5d5510249a4288cac8d9829f6c88db5c9f2447219c9f5c46cb5c913c93295) (br 107 (k 6 11 0x14d13995af5170d95ea9b211219c96146db22cca34fd17949f422e561f5668ba42268ba45ca3ce4c99e8c94869a6511e40a3634cc32cca30fe58cfd1794840a22d93c92946c7f33d9295) (k 8 15 0x4ccd54a495aac85a4c3549385a6c8ba8c27b2157529354d9335164a8c14f8ab28c9b5ec4c4e4d99092b3262e3252945d2ad328e958f24f9225e43a93f31586724be52129354ea538751e5b2bd0c94f53999a5689a041d4d2679aa1f43d28ad6ada75175b24cc844f9b4e2276b0cac7527c9102b91e6a9d4a72c2bca7298b657a0d55b4ead909f6aa6642369c49a0ba9918339364c90796a9928d1b44690248af467a7e538f25e9b264d342ba9fd1c9f117b0a9b2b6c9134853d9ca527d2c873205114a46c9a66099c2f4936c9a661ae2790c133a649f2444fd464b9a6c94a890cac9f4e44bd132c93967502b88d5909f44851195a8e5857d505b242e724cd933d19e49af29489364d34cab3)))
(br 74
(br 158
(k 8 15 0x22651b64a9113a988f9b93ac90ba389026997a6188eb3c93304c327d322772b27db2256cf364c354854503534dd92b3166619a6518c25b8fe4851b2c297a77452e297a7681445b2504679531d4d45b9a60b7b0a429d42cb13484e9a712624816c97490a0642cd25887f549b34db48a6c6c60a36a8a751164b5c24ccf8e8ce4f89a8421ad847120499b48d6a9a88cac40a22d727db24ac28d9e53c7447b5d52bf)
(br 176 (k 7 12 0x9587919e3a4ac671e4964f8a948b3c22d679593ed90c334a742c6522c47f549034fdb21fcb12bab48f4bd476624a53ad71a64c4b72f4c133591948cd19b0f27db219a5924552a719e498af4c5862f5358989330e36bf) (br 182 (k 7 14 0x264a93649bda4244b2149ae5f9173893353e9a429832913260a535119e539865f8b16b97d1ae694d6d235ca72fe52649b21ae694d43cca4c9364e219e5892653aa46b8bad94a4c94295d544162d746b64469aec96091d19c9f1266cacd3331) (br 194 (k 7 14 0x11a5e99a592522c9b24b1b13898288926c927c9113e081649225d596bac68da2a29db24591829f2e2b4e351a364a75e93ab30716355d949926c952209b1305110d94a4ba4698288d7494af662d71263994661a2627e36bf) (br 200 (k 6 14 0x29a88ca4c9364a9182888c9366ba325295ea3b3119260894974711346d2354d678bd5346d6c8c1325264eacc24db2548d3b794d2f4cd9493a1647955a9c24e16958a91e58627e36bf) (br 206 (k 6 12 0xc9625715a51126e478a75593ba91b254992d4b42c0b12486e25f9a9a896464911305378e97a2a4c95399a264a95f855af46d475af31) (br 212 (k 6 12 0x679b27324d3719e49a3c679865eaac9d1672c52144e524e9562088eaba88ca4ab2bb1b98b5c44531a98cd44e6e44d219492b42d29334ae4e8591e556a70a330d1e30ce6474d727e36bf) (br 218 (k 6 11 0x1115a44a4d9325ae22d2f4ec9b2538d47d665f9c460945379368f92f10b13538674749f5f855df51b51451712b898242e346d1b260a235d475af31) (k 7 15 0x505895c5694445996926cb72f426cb194b5ccd3484d90b291c94d16729335116c9924c97e711521c5b2c48a95f85d534852fe52a89646483e9c511678c3325266c97a324d923a6497a5d1526c97a8530466a5f1153853cac3f92653c749f5f95d2f51d1634f1678da8a4b9637f17a364c1aec4daf31)))))))))
(br 152
(br 107
(k 6 10 0x1927f2c4d935459a065553b53e2e8d207bd12968511c28da5b57db8a6b8d102b8a429ac745993e6a9024794a55a26bd)
(br 95
(k 6 13 0x13f1b03aa3cd55e8d590a6a4fc4c5f146a706b62d1b518f645d2199a564847b4d52b898e644c9f4d84c9d4a3a22d933d667111d1b56615237e429ac4c5f29cfa65)
(br 77 (k 5 8 0x1391e4699c537086308d7131aa64c2c930b26c9aa6493e5497aa7) (br 168 (k 0 0 0x0) (br 71 (k 7 12 0xe2858a9206859a67167db469a163b12f2ae8ec19034bcab67a17134dc81a4c37c972bd6622d4614c932cd562c63ab3c3cb34204a52ca1e8b2bc27259124d93ea52c18194b2bcdf858364fa9485e54964c96983d95649a16699f4caa7) (br 62 (br 141 (k 0 0 0x0) (br 83 (br 105 (k 5 10 0x22cb36aa6ed95a40e28b214b2165569bce4258a32ca0440c3ca9) (k 6 15 0x519e4559625190397a2c0b23ad4d6f257614dc2acb29b9e6721e4b194b04b7252bd2525eb6455946cd12f949b2d5)) (k 4 8 0xd51026c9aa94956711be4fc4c4f92737))) (k 6 12 0x204bd194cd45c0d2b3543552945c2c289aaab05945a2e909214f502d3102b4932649b228c9f19287485352689f0e694b24c11d41653294b551a1332b1d4c92e971205214d63a368d53657ab3)))))))
(br 107 (k 5 8 0x16f484d5116999a65597cb0a2246db22c761b4a7226d6c4ce069c961958d5908a93066b13) (k 7 15 0xcf2f4e2898c31266f39186698c33cda438a269bb64a92c64e87533c9f334492f67228c40a6e55b04cf2f4cd2c844d0345cac69a7689a071d27db22ac9f274f254a9c9c8793653b9b8d98995227269964791a6a953a368f13a3c9aa23a4fb55b25e93b6189f2f4ab274d553a6c4f854d022b91e6fc2c95c6e721e449b4853cac8dc742f0f46727db21676123a10de4598bc4591e5927d52bf)))))))))
  · exact (br 138
(br 110
(br 85 (br 129 (k 6 10 0x1624b9125558b5398a3143f2f19a438a73165e0d661c8491af8919f97c90a72aa8a38e90629c8b205228f13355c8920c8f4c9162054e9f) (k 7 15 0x14b0fe4fa3f3315359c9f5182fe8ea0c4cc3999474761613ecfadea7abea9a3b1323b0ba5c844f93920c9127e26ab9868ecd49d8e651d1d859873f2ba92a3e11654a4d8330e7e116bf08151d165493f8f252a3a2261cfd1f99cac8f89ca3a8f4fd1f5e92b475531b)) (br 129 (k 7 13 0x54e769584cd21a9a049d23d169ba9c2047323d4e8da4c2a4c54590618a47a2d6124d3753a7c8491db0933b78a9a6f3b276bb9ac4091e8b53a36a32764593f23e3643c1b4bd1223d3746cd75889535c438de4788f2252aa34e93711e8d92aa35e823ea69bceccecad4ec3) (br 97 (k 6 9 0x112a31122256e9d23294ac4a70a32dd33459972104aa75163988da2d6253cac8d8814ad4f172361f49523c6b5188f2770f4ad4ebd) (br 101 (k 7 15 0x4ad2145c1fd0f25d2a24d16a70589cc6545a364cafc41872379129a9626487f1bd4f47c5f2248343d262648b5f85947c7d53aa40e64ea36931d48d2652a1f53f4d552a315220d1354c973288b4249929d3a9ba7c0faa31ae46ac4a929c51a1e579489fa8e36bd) (k 6 12 0xb711684a7cbf12e2f33f11637a9f3325c999fd4e41854a562529dd4d3324e7e8b5fc2c85c6c4ee66a594b9097a1334acd4bd8d847953515295fc849f11e94af616a3)))))
(br 98
(br 89 (k 7 15 0x24452e9e39a771d14e47a3e62d3b58e7f2b32c5f89147c4c127392c89d4888d2753e1c47920445a1c892549124c9f274cf3309f2469652d3b45d6f23b3f8593911a10239a553a9f246661228f4d49f4cd2f89a5c4ed35898cb59d2528f3b99889a6495274d527cb11228d95b7c49879464a392655d544ece4ce4dcd52ad392c9894e529273213663a2429d1351d12a8d4f9294dd2303) (br 101 (k 6 14 0x4ace64ea36a5059398ae8dac43344d5748d276a6198864d62626b5919e6649a7c2c4e62b93a9514f17) (br 85 (k 7 13 0x1fe668da1e1cd53177576fa46aab3329699a5f1313b0f45cac8e889a1e8b95cd49f92944666879535bd4f25d0f4cc9992e87a7e2622d2b474a3a229f85c8421f332644b9644ca7c19c79334be5b93e47a2e2653d5d27287a564fcceda4e44e99b0f2531d27d4e242ab8c2674cc53a7e6f03) (k 7 15 0x9f09d4a5172126687cac12a935286b2c53e4b98b5ac47cac275228e88caba3c89a8ea04b12c93e8b5389327cb11cdae1130dd114890f4cc966b8b13353e8b025a3cd727c6f459cd6f0314e6b91d2957e5894b37d334a53e13ea708b4fafe7e2664ce7e8b9588b2c497274a509345a9e2f0b))))
(br 95
(br 89 (k 5 12 0x12b42c254a92ac8b9e827645a54ab39cf49a254fb3312a8d08b4a92249956df094cee6685916a3) (br 84 (k 5 10 0x79156a555489236aa8b1234c914699cdc98ca465192b1a271b6588f28e1695) (k 7 15 0x894a6168b95a7ea72dc9891292a32ab092a7e8b465565399651b353511b29ccb669631723a13551a251966a7c3ea328b93ea5037ac3314962e4c66a28d3337c45c86269584ed638ba8cdf1473f4ac8b8584999e6493513159e36a5a67175182cb25194254a2356273083475454a642276a38b95c538b24f9959695)))
(br 107
(br 146 (k 5 10 0x11b4843293e5b9664d22e59a427d21416329166c94252a8d35434d6665986bd) (br 140 (k 6 10 0x1968598642c9fb3af44cd3b3566ab30934f9673f089cd5414c6d6bd935665852f4a0ca4d59d94128f354c5394ec2fcfe370308b42d3a6aa8b21) (br 152 (k 6 12 0xa92ccb123c9f1c45851e4fd3522f2b32d0b9488ba6aa32dcbd27cb18d851b646991146a83892cf29a2a544cd1723d454a90232a94d5) (br 74 (k 7 12 0x14164b1227695df6b284a744ed7f32cde4ad3b58a132904793b91475526ca134525e28290e24bed64c90ff094e91742c85e1c8ba6b412baa5c25518d991083590ca5936509a2cf44e94f42652a2884a751b5167b6d0bfa748f54ab26ca129484e902891331fd3a47a8a506b2a923a8fa5e9fabb093667b61) (br 162 (k 0 0 0x0) (k 6 15 0x26b1b2046b58557521aab4ac89852f335486822899222585484ca9d0a944a340ff1b549665293e30d1e2428988215234c94eaf426646c0d0b2cd12d5))))))
(br 101
(br 140 (k 7 15 0x1854cc8d2549d4f44bd6f47e66425a68daae112ab46c8fa767e55d3fc29795551fbdaf45e8bd22cb2274734ad74669311657a2c51f43c9f4c52b3517a29ca32aa8fa744faad379993754e26276172106139a7a26a24ca4ab5e84186f47d924fa5493468752449f11f426a690abb554e53ab3) (br 146 (k 6 11 0x8dab28488db2415c8727d6658ca51a4a5093ea548b8912948d2253e565294252acd04fa12898d8358fa4915cc994a8a4a45192e53913470e4a555843caf294252abd) (br 152 (k 7 12 0xea5191246aa41f4e651a8a8da2c9f1c487a6e518a338a8a27ca3162718d8a3079acade54a248d28225ca3aa84b469f556bd13e2a4484e68b2f4faa50bd2a5174d6528789f2a51d1463fb24578d91b27e8ba573311f9996c06b3f4d4de9791767a8c1648564a6a959fc41a564f5928ec840ea8d505525754194d14e695) (br 74 (k 7 14 0xa5966358fa8fd4d6f0fa8fc6c52cb14d509598fb37213450226a7b52a7990c96f99f7d133a99a689dbce626f3d334ca192ccc8511565090914f90e891c53a564591c68a4248793a328d6892127194d544dd45275663e945b3a3e242b79cc572129d514aea1329aadb44c8f22cd1f549174aeb284895a2e9923aa2b32a909946d641d47d54a750922e95ca49493a4267a66994a9a2e57aaa6b61) (k 6 15 0x1413257a90a6a54a74251545857a8d1d48fa6a35b34aea6a9087554966106ab23a41c6d7a7d13a648ea3e91a0eaa94854a6511b324755e8fa6694a71)))))
(br 74
(br 141
(k 0 0 0x0)
(br 89
(br 140
(br 133 (k 4 7 0x9dcfcc91bc64b1a8f2449f) (br 69 (br 72 (k 1 1 0xa3) (br 65 (k 3 6 0x44d1f30d3340d3b) (br 44 (k 1 1 0x8f) (br 177 (k 3 5 0x11330d334ed03) (br 198 (k 1 1 0x8f) (k 5 15 0x27747073a3a5e8f8de4792c1301421253c513a47edc3d6a4439869da079b)))))) (k 5 7 0xc5cccc337d1340c50652a2a0651e6a1922453f3344ea73b)))
(br 146 (k 6 10 0x8bd652b6a49bb25091d427d12265093a96249a344183d235293a9224a6567d10b4090b94a5642c8b4acdf34d1ebd) (br 152 (k 6 15 0x6faae5183647a3c9933d1f48d3990b2bd4c484c9234d9a99942f5b24694b40cd337e424ed468f133a5a7685cdc13e89cce764ce564ce17291b246b1254a5345) (br 176 (k 5 9 0x13308b5b53599dad7b15553e6689d2c4695751533267a93667b2b2b30b) (br 182 (k 5 8 0x5451f2b2a8cbc84c75112b33b213292be9badea293b3d) (k 7 15 0x282aaafb3d2f51d5143ca426c846cf51d84a5271146699be3988fa2684d553a2674b4ed2b42e6e94a2426e89d2eaa54d454dd299da17c123a81912b58e222656634b185ed44f94b4ed2b42e6e3248d26edad551e4ed2b948848a4848f53ba90df27e6e3292154509408327533d479094ea8a94e744cd4b34d2b42e8a52d2b4ed0b9b8650a4a94ee444d6a64ed2b42e6e4ed2b42e8a4ea5385))))))
(k 8 15 0x16e8f2740b72dd2d5b4ae064761e6f916930a28ba3ea3b216f9312748f45c2c87a6a5497b22e422529bada8ca7b3b56c8b818511f5212a4988fb3f45d1d24616a32564c55521e7d475024c68a282409f5190b7554c66e3365219a268ba8ba535543d313286b4647d4e8334b32b27484a62aac7490a56678fe6c946c91470f47b4c698e63250f4749d5144e97a6b4de761ac7d1644de77312d8960fa5b244c91648f17a6b12eb62426cb4d3343e56c32560e64793b2b56da6294b1459271f)))
(br 89 (br 78 (k 7 11 0x4853517990a3a2f4a948513556449095599d045ea4254a349a9212a51265046af4a3505214d51284a727110b4ec7a27655a0eaa17a71d496d554309f4653a913226ab4ed0b4893b2ad0b1953e2ad0b2273b24c7d9c93344d034eec719) (k 8 15 0x366faa08d9565411e67a7d1473649f1e5419ea245f5413e83c9f6daaec942fa7d1768e4d71a51eda4fc64408559343c879558ab4acba64cf49b93e4f557554492203aa3d293552e5593e89112910eab192851957411aa41a832533ab8a57a5075a38799ca577d0ce418a39b9aa4dcaba0cf428d1e94a6e558558567b553e8a9a7f3b146aa8ce48a728b1024888344aac479924fc2e32bd1621563790297448894942f48144a7c4fc65aa8d)) (br 146 (k 6 12 0xaea2c5f6429eaba40a7e3ba951727c1a4891132b4fd1745848932ab2253ecd2a69988b8584c61e43d2eab89864a670b51986bd) (br 140 (k 7 12 0xd5087d4da65195644e668b0fa6693a27b476ac2c4ed0b5184861f13558a361af489ab290aba4e67a26248e15214d5296690a204c31ad6b13b47a528b2ad7a24220463418493a9227d1168f4ec0c14a5e9acb0a528b2ae06859269f) (br 68 (k 6 13 0x32a6a3c9924c6ab5326b614dc95a6a85ca42051609f9e9e43d2069ed555616d86bd07a3ca145195647a3e3ea746995634e82d5) (k 7 15 0x565564594685a2ebd354cd059264d91b2d5336624e52b43ef22429aa949db6ac243c910835591e20d1d9eaf443c8355ac29b8831ac8b5ea94f23351d28861956bd35485a4240e8e8ecf6822623aaa4205295191655af4851394f55d4590228f3190a2e5ea94909529daa9f4226858794255642ec28b1dccd3e90a1168b9f5aa2a53a65)))))))))))
(br 142
(br 141
(br 98 (k 6 9 0x27d2b08b5bc0c569ae678e65cc2c24d3e8b91756b2c0bf1fe571345890c4c814fc5ccd5434f95d26606ab) (br 110 (k 3 5 0x424c34951722f0b) (br 92 (k 6 13 0x56d15412145fa425a67b354941be54535a0cf53a0c214a74bf67a522ce6b8d750d5151682c8a74a25853d5947a46a547919e859b2d5) (k 7 15 0x1093266a0a49ec24c92a4cf42d2a388a94d48544a74d524ab299a224cd42a8a25545212649095a52a283353aacaa2cf40a3355967b6d4e8a945c44c9149c0c42606872264799ac3064cd54554a2e28264cd49581a8c51a7cab67869c5c55af53f858a36cab45484faf53f45d2185889ca526668256ce448df3e89f6bcf53a2568bab59ecb0a36795615255b3c28e2e54c2d5a6c9aabf))))
(br 129
(br 98 (k 7 15 0x13e4a4b949a9cb7a52ad1554649727c9929d16b7151484752dcb61d567ab89d6c922354d69489d584b6b552945947595294f494b64a3b2e53d5c372467651c899ac9329c9aaeeb0dae56b32de695212748cdad4e34a5993a22e436b4c890a9d6d22666d5e9e0b659da557486baab) (br 108 (k 5 7 0x42a75290894ea52b30754e929479292750aad27695ae4224591c67a21c6b8c89727d72d5) (br 103 (k 6 12 0x4f495464ab2569dae4a58c39da5611e538d669d2ede1265252d3b5c86f93b351519a91489a1556ad1194796f56a5221556cd0a92547521c9f24d72d5) (br 148 (br 106 (k 4 7 0xa928e5b92b498da90acc6fa2eb9) (k 7 15 0x14e892144ac8b53a5454b5c4254ecab0ab28a74a8da2a90a55ab454521bbac28481bc7142441aaa828cab4ea424a72baa0a133b1665694e8b4ad2a5c8a090264a32ad2e52142a7464a925255a98a32116a744b342b44fa548515ad32dca72e6b62b6562b55693)) (k 7 15 0x3347306b22d2a8c95a9d29645dbc334dd2a9572291942ac2ab1ba4eae42d9164655523254a933535caa8a8d266aad31a55d2184952954e8555194a941525519aa7475448812a335089aa8a94aa6a9db084aa6a9d3757226aad1199a8dd336d290a9d562e4ab109524a34652a12a8b4aca32ad5a4ad729d17255b75273d157334bddd5512da42d5)))))
(br 135 (br 159 (k 4 6 0x30cab28cc59474b50cd3) (br 144 (k 4 10 0x1494d42accb62972a49bb471972350c559974b) (k 6 15 0x47d2955494d141695d54e9cc4d4352e8e33ea2b2a3e62cd4062d5654926a7a38a737d3b67c4d4347e6a9f1566a93a949b2bd))) (br 132 (k 6 14 0xa30b39dd8c8b12adf2c64d4519beb1cdcab58545a59634fcab8f99e94b2ca5ab6d3292b8ace679b229669c7cd95bd6690a6b23) (br 144 (br 105 (k 5 12 0x1353548d2f44e82cad24cb549d4a54e9532c6ca522c8e2d74c4b68525949eb547a3c91ab9) (br 111 (k 5 9 0xb32543e8a733d2a5cb5455b3452d6645a564f996858cb42d72c5) (k 7 15 0x45c429bb1350d2304fc2d16958a8d3c8f4bd1306f4bd3a525136aa8a8b28a315724f5312fdaa514ce39c2d2b598112a7276264996667a2c67cad563154551c8b33d974b10ba59567f316918b32fd312e419b4353b7616359471732312b134d5965582267a3252a5ca744a996bd37696a30c55ca6e22cab0a5a2e9ec594139acc6ea8aa3858a2a8caba18cb2acb3959873f))) (k 6 12 0x11713ab311e29e6e4ea52bd3144c4b919b258b8b919b25a491f9a90b6284ee56b30bf599ccab24d430e649956a1c2c85a5624696d32569d9266cb0e7edf))))))
(br 132
(br 110
(k 7 13 0x2f52130d3f2acb2c0c97a2ea5a7665a268d8cb44d1b49a4b3d1534dcd52aeaa484bd928bd45e8a1174ed4f89a4687d55454eccc30c9ea8acb28b1b2ae4250d0f4fd3e2257a32d1b8bca454cab515632aa92a8b332a6418e73b43d1b6590f918a72f432d3b5395a45c5d871f)
(br 106
(br 107 (k 5 9 0x12f3335a269facc2ce6667a2c91a4294ac28cc0d1b) (k 6 15 0x4aa3292b4d3b17a69aac03e882754aa757d2535d236aa2fa7d25244d74bd2364a48475555450de97ccc5e956a708b4ed6daab651f8c899a77555754b51ec609d4bccc276aa94c0d3eb3166bf))
(br 102
(br 95 (k 3 6 0x19e4ac6ca732cab) (br 101 (k 5 10 0x2325ea74a7112bcca435a3e47d5a3e8b4c7c7db19174a51947d3f486aa9ccf4aaa3325) (br 146 (k 3 7 0x4d48b4a9565e93ea7) (k 7 15 0xd33ad54aad8d393249b9164ec4b52c3aa2c9f9ea245e88b1cd6f13eab4de6b190a96148cd753faa94a0c34ea3655858c651e2ad332c88f36c0c81912812668ba528b11b55a7c6194669a968d916a99aab423d29619a648c51c0d4b34c4795a8b53a3e95))))
(br 94 (br 154 (k 7 12 0x4648ca268dab52525481a9cd711e2cd3e4a9966b889d1d7f1569f3254f3d0a7484cb13eb355919a28cb8dccc255662cd396594e35ca3a36659916ba54c99e8d72cca7040ccad7c68a7a3cf5129d24a4a8d72b67a1133d6149ede6d22759329) (br 162 (k 6 13 0x29ccb0a5692345391b5a63e94ab4a18df51e771902ce8e9d97191ac491986a7186d94a4ca48d29be88d9af4729d238c854d3f5692a6bac51b25) (br 174 (k 5 9 0x48519594a52aca3c942264b291374a52a4dd2992b642cccb35cc94a94a9d) (br 178 (k 6 10 0x6594e324d73e9945913e5599653a2445d1f4e91eb0a52274b727ca38da54a51a6949966b8cb0f48530d4f25) (k 7 15 0x11f162539552963416ec28eb41645696ba8e64a7419569144c95396213e655a48d4488f5853716944b5264ca52b750ab539964ea94316b12cd1f29cd7a391b23699a73539d8a3d2d334f65e3248d9489cac51fb88b335ccb4a6ce1af1b4cc859f89ed1e4325))))) (k 6 12 0x32c4f6424fa9c4a4a323c8991eab4dc49c6c99a52959a851d3355a6e47a52b11131f24c9ba529fb6566ad)))))
(br 136
(br 110 (k 7 14 0x1968992e4e9865c96e4e453a7d573309ba9d962268fa2d562ae174b216b192baccfc52d2a4cc8a3aa4a2552585a8c52cab22d2b1473d5392f1bca327cd72f262cfaa1a9e6613e95aacb935d8b030c5819295bd970f) (br 146 (k 6 11 0x295be669a7330fa9e91a3253d2e46d2354a0b31d57244a347d2db55628349948d324c566c8495a4232d3f0f) (br 102 (k 6 14 0x10f1654f311034acf432e6b191524f4cf4a4525519aaca9d81a7230d4f87ab490afc5399687a164cd2b2b53943d56c527a32d2a5f82ad298c93a28d93034e55b5d35491986559a687a4345) (k 8 15 0x43c5f6666fa1f6d12a9f848c4c954be06225912e64232e1e9d2669c84dd6655d5c959af331577b818994a539132528991e8da2651a28e949b93a9cb5294d5455932d4973919090313e95acdb33d12165a7ea191748e66859566ca1f4504ad6685956df99933514b9698d94a479234bf35cd4b22a4a169510b2ae7a9aae44eb16424f533112d946427d355999e5b956c52666798ad70ab1f67a8bae60634e1ed50a8c4d2f2a26ccf6065161ead))))
(br 146
(br 144 (br 133 (br 89 (k 4 6 0x69a3d452ac69a6695b544ba66c5) (k 7 15 0xd74ac6ca048528a40cf4204fb5d1728d12a8b9ae6d11a51a7c3e8959f54e46a2c528e65894e5c8a76589f4ad56c51196592a628a2c64c92ad4ecd045a9cb92068e34e566bb542ae962acb11729f9994b5fcc922d468db74a59466491b659ba14a9727daebd)) (br 139 (k 5 8 0xa735cb916c514b9a5b2cc319e6c98b1b146699514599713) (br 151 (k 5 14 0xd73250f1aa4699a5eb4cb330caa992a39066b96669986a7859a4483559726accc33da69fa1f2b) (br 160 (k 6 9 0x12b2cd1362db4a5aea4bade35ca5cad8b3d22631b4b25d6f9e8dad51134ad4e6ba7a28cd335d1b6ca3ebd1514f4c58d8c54f6264fe56dd) (k 8 15 0x139559ab3323e6798b1b155998cda8a7aaf8d5a7c4c5c9966b8bebb85993ecb52c5e94a6e97e62966ab2e4235666eb566652cdf2e4d90b3c58be6b9866ed6499987779584c8d28c9671dcbd2cedeab1bb990bd2ccbf559bb7d18a6eae4998fe69a1ed58985eb2ccd354bf2e4dd15989895c4d3355b163747033666899a6891a6aa879ae4cd3d8c97233d9233e7237cbf13112f16a29ae4de9ecb30c14e4d58d9edbc5194ebf33e963761f1318a4f53559d49575515c62630e8a5f4bd5fd49acc6c23633dfcb332e969998b30dbf2b1ae6a8b11fcd935cc35e8a7a9cc366b4e8f53))))) (k 7 14 0x28eb5abea9b2d414ecab0569ac8f1f4d5334c58d8ad354c51f4cd87899aa70f196558ae92ead51a7266c6d3f35236669be27e87ab4dd4491b43ca2b7ccd5893f1970f538c329db2bd17a9c9aa4e49c98b5d273452673f6c939575452765f9a69ecfdbeb310b26edf3353f34e7317))
(br 148
(br 144 (k 8 14 0x2ba3e91b551664a97e6bcf446a8242e7a9aae428e9196eb129e6f47d779e8a72e4cb1be9facc53aae8a4f44e90a55aba9ed5432d3a9e994792bac2ee66ac50a79e8d55b75229ccbbc895a484d5973d27abf5251232d03145bcb52ab62b349e93d3886acf42567a715b752bc86acf545a48cb135328ea25d5d40d2b3d0cb9eb344ad2512bd189149b7b4a54e1429d9685a36c2d752a46c2551799a375d628ab6a92b1868bc6c95c3e8a48c53e66cb0bc912a32c4b92f58699a2f1b13eab9a851c4c17c7f30649a7d2f2fe664cea60fe5fa8c8b91b2c27e66ab15661cac48d9695c3eaadd) (k 7 15 0x45c2bb132c55981a7ea286fd1cd78da1e21e81a1c5396681a54a30b3616ceb167c818fe6fa3687c4d7b352365393e0cb4a8fa62cd61e8b88b27cbc91e98a86a4ab495316065157a2b69d95662c0c5598a65c3d45aab3459a2e51d0f35e6a40cab34c6999b4543eaad5062d6c6b5ec6f986a0cec5e9aa628a358aae06a285766aad2fd45315413545055a6b9aabd8dcf45768e648a78791b5e9134fa2edd))
(br 152
(br 106 (k 6 12 0x13334d3546d0f14baaa8e6b90f89891a8eb3998b34be568d9132cd513153d515354bd5625e574cd2a50687a9c2f56253acda651d454acd75761721) (k 7 15 0x153819b28d8df3651b40d7b3d09953d1746aba52caaaca52d4cd732c4ad151b2ac18aca196b2dbd45a39b24e4d75562e06275364d791b167b2102ae0661a9ccb35e4214e6b99655c867a8d9218f9035146bc6d0f0d75567b2162cd45e917a286798b0347d4523ea2c3d1b9a8197a94e6aa42ecb53204ab46c8f88b52ccb4dcab53cd42171953d148d91e55a8a9aafc55a8a32cab9ab1642cd))
(br 154
(br 140
(br 98
(k 7 11 0x26689a1ecb09565c8c4f92a19a9e95a58a2cdf65c6c539ae5ba362264aadcdf33c5659b56ea6b7ac2a745c0c4f845a7e36658999166529e99d5c55d5a878854fa9e06ab103aaa7ea2a722accb4f642b3)
(br 103
(k 5 10 0xd72fc06356a3c479b6064f9034593b46c8b4a97ecd)
(br 143 (k 6 13 0xa72fccb2ad1727c61890a7b3334d2354d9630dae30d4ebd19690a86254bd8d95691b74d52724cd439095ab3) (br 158 (k 7 14 0x51d6b5bf0222ebaba95b9fad2498d758c0c55844dae5cc0daa569ba669922acbd2e4d5325bf3319a6e97e51c9317a6aa9cbf3749f35d163359651c9f55c8432d21374a5354329926f8e24aaf53a1bf69485631b) (br 88 (k 7 14 0x32c6e99b3935c669ab5519a4cd6b19adfb48d3254b3a28bbda55553d4590d1c43cd73e94535ccb46d7a254cb4e945568a732d9b8d2d25ee4254ccb5ed1b9ca7ea2855a2e4eaf4732944eb345f9aed546e677922628b6b998479aa6ec0cd32cd564cd964e6376f13ab68a3c848da434524297ce57a46dbb650cd555399994762e075b) (br 73 (k 4 10 0x514d52e51b2ae66dd274a5266ad) (br 173 (k 4 8 0x29cdd354b999c0c32cbf2e4d599b7d1b) (br 178 (k 4 8 0x29c37d666b899997214bd4ebd2b481a36dd) (br 183 (k 5 8 0x55c0c90a731332c5389caccd7156a75e9ba2ccdd29dab33) (k 7 15 0x97a266a8a732c659568db74a52cc5396632ca72ccca2cd0f4aaf437c9f599ae6eb54b999a749d9962748db742b4a732d3aa2a36cd999d42cc90a3687a0643dba5699a6aa7666892066589d23d455382d333bea754546d7a2cca76ae3450c895e8fa1f53a5295a6e8a66a8a7156a2881b5d4329cb34eaf51b0cd48d3a8db74485666e90f53b566779))))))))))
(br 92 (k 4 7 0x32d03272b327a4faac81a3655b74a51bad5) (br 158 (k 6 14 0x1c56d065bc86995681994755a57a6758a1d48327d9a8919a591795e94a6a98a790ddbc8a71f57a4ab3aa917a5299ac9) (k 7 15 0x2b2bea8e64a74b147d375ea24592a4d50549929d0d25e73a5ea2475998ab2729d3551b099c4d4f516f2515b56167222779616d347588aaccc28b9dbcab2b4ac6a228b1b50e3edd2aa6b85d45d412caceaba66d54dd4486bd549221565b495d374f25b5851452cabb4133a66aba2cd54164715893add2da6e9e672c5))))
(br 156 (k 7 14 0x819b28dcf48bb344f996aa91e5f8fa21659a755d1632ce8297a476d08b37e36256b340d1b32e4646e2e5151b5a6173d156cd62c8429c55d5632528909be8dc659646c7d165ae1b3452955556851596aeaaa3e91f1966af422f3d8199a878a7d145052f2aeab3347c62cf642dd) (br 158 (br 144 (br 98 (k 6 12 0x13325cdf48d1717e27d4e5cc2c35c95a9cdf53e8e8bc0c4fa5644cdf4fcbda6e95c0e8e464674dfa5a07474ae468b9334ae16b31160de6fae4994fa562e4b16bb2c40c67a3a1614f475053eab) (br 102 (k 6 15 0x8fa2d4b145a3cac91b25a648d065192b61956a708fa2c9f3254e29d65324fa29d2a44c2c5390b46d9261c5c448faaaa56464894fb2ca4862aa9795268add) (k 8 15 0x2aa64acc64aaa529f42ad1b54d0b45eca13a5595264a3265aaa246493e1123ca927520c9f4ad0b3256695163554ca22d2a52a8acb1194e8c34790323ede5948ca9636524a9a2b5c44d0b52e8e538691645996247a64ea958d96a434da6aa2643644b69cad0b27cbe96e4ac4fc4e8e4cea620d2b91a2e52d3f4ae16b34a84fafedf1568ddbc227475558b45957038c94b2ac672eeb1a8a91a172b20655a2e9f5c89327c85accab5f92b42c8346c4e8994a8ca8ca2daed521617a18a935332a3aa748c99254a2f1b237a5237854dd2a5e49532569aa9192329515665a28ab40daadd))) (k 6 11 0x2accd5e9aa58c8ba7f55325be354c56cccc629065a4d54596f35a762e4d72ac2766f1655d2af1b55999639bc0c4b9be66aba3155948c679bf3b8194740e7f1b)) (br 110 (k 7 15 0x9198b0343ca59aa11b4aaeb413552b858ab2a69ba3695156d59990332c95aad8a274d529e97aac45a56618734dd962eea7d1d2f35556a7156b792a3a9aab128e58abe2a4c9a0a5f510cb2ad03acad2c5256479566ac7eaa12a978bf5bd232ad2faaccc574b9a0a5ec52de8d95695c2d1fb689fa9641c2d2b43d2346ca32ac4ae1665a4651a2ca1a3691c5c8fb0e8b21) (k 7 15 0x6caba8f9f44ac8b5995249820b66066ba748d166559795a4abae8b2c51665584e9572145da634e7e878c535e0615399acd03b68b32ad1b190b92cd1a4e89d576aa121599aecea756d8c95d266b345c4e89d5745cdb596234974fc95b7d662568b29d572162d1459ab4116b3aa83649d99a7e37c59a2a06b335e32bd04ca3244b4d4e132c514685a42266d327d218b93329d0b2548f5ec668acd))))))))))))
  · exact (br 81
(br 138 (br 82 (k 5 8 0xa9b4cbd3251e2546996e5ec64794084d1f4892dce6b3) (br 89 (k 7 12 0x284418e69927cd712923e9a9eb24d306f0bcbf1171342d2a5895752c9b4ed0334c34e8e64c2d1e1292de323ca7a7d248648f29513645a171909b4ed0b8c9f502bd084a54756496e6b99e28ea5dd59917b3f85897d2c7d19243c2c8335da70d) (k 8 15 0x5ea0d1d2dc9133c86a3244b2454922950819bc4f23d929ca3ac310239ccc1067d5e92b1334c45917b19175067e15392a12bd2a44aa4b170955cd3784a2e98873262c992c36364ed3713d8ba7f1b62c409528bddc7399894cfd5717a8b9173261b1b17a117554c52b33618409f47125494c841028b4257b5d2a626bf1625b892c5c53c35135f8fa3a90a30c8ba1a85a26bf4aa8411e67942956191b44d7e5896ed7))) (br 102 (k 7 14 0x46448c348d07d5e9524fd2186d5440e1b454948195248a545d632aa8894663a04cc8511649064fa567a4644aa668b9c5114768a22c3eaf53f45c9f92849592bea331b23661c261abf119255092370d5f95258a84214c923cb181a7299a262370343499a54a96790d22c8da7d7ead) (br 142 (k 7 13 0x17e3aa84a93246193e10ac35399e284856483ab3cd3598619d4855ca744f881a12cf599a62a49f5c88564ab44c5219c95a14f0d2728da42b919291ab48c92186e948ce550a0fb314353d0a2b9ba8b35a5195253d10ab911b91ab68a4c4ad21aa4a6321aaaf45ea364291b17a45b4cb39fa1246e1b25) (k 8 15 0x48467a7e2728f69acc47b24b12668d92150672254bab91295242969dd4e128f59a2ead0a74a97228e9d88b4525c4ba5456a963246e622ab0308b4aa8b2194929204b907d2b51623da7394fc4e67ea4c6c34d1ea2a6e30e365dc7919d5d27d7253c864a11695294232b3a399253899ace94a7e8db255b2584af456e5ea1a2ea588b17b5b0bf53d3645b56add5c5265ea7ab6a8a874b9189752cc92dc428e654696bf53ccf9d8bf35cd36182f4a734d3635916a5c8c69d0c324a7b19a66b916c313a5f9730b908c0aa2c28bf2b4bd2e52a52e8a262bf34cb92f50b172de478a92f44ab257e50972c3095296851cd815f9af090aca12bf649425c8c956861afcb95ec96361d4952b45684da5566c9214b129e2b4c953af4b719223dae5097ac318653ae6070d))))
(br 89
(br 129
(br 134 (br 98 (k 5 8 0x9da9e9b88f4aa641e5924f922a712b4e92f48b0c1c4cabe8f28c8914a94e8b) (br 106 (k 5 10 0x13b15b2f4fc116956796e5c95b5d1a6549174f1264091234d2a56c248ea2a90a8697a5699) (br 86 (k 4 6 0x21248a6ebd3242553acf) (br 94 (k 5 9 0x1bc11f471aed68b0754e92a21d224bb0c4ac242dc7b4fa3a648c24592ea7) (k 6 15 0x2e4959451046b2c5865b9a6650ca2e9428c9548c9427504ca22751964230cd7550d6cac7535c8361d1625e8b2a5324be9e5384c9524b9d44cb5c91618672763a9e4a925d924a48f33ca76997295))))) (br 138 (k 7 13 0x339924fa64474f289a4430cd39b836d347d18a5d1c6524f50226f3d328a91224fb14d347a5445d2f4652b5bd1e0e253a3e8a2aab0b143891f314665227c9134e6ebd10648854cf54d2f68a1e48f244a99ba9422d4a4b9621e4975e9524ac650f4594749727d8a4ac9f4754227e32d5) (br 142 (k 7 11 0xb9466ca9d0a69336f4a53b551492e53a3aaaa8cd14479131746b4e883a2ab45e9524bc8713b135683c952cf2dd424f5138c87925ca945c9b5cb549092127f2f22f4b243b51aa94e8d6d388915396f23290abad52ba8bca62626c9d27d72c5) (k 7 15 0x13707b419ae9593f21565614e4a2972b0cc44ee332915b090bdaa8834ac9f1c54d48d179e84ae8291a2f3d5c8a3cf5174cd3748c9bd3491d5632505195751794895b22becf5192baa7d562215a4de9b192424ad5612d508b9e8bd13f3d90a9a9893d26d3b9484fc85296a93d4dcb944e32c5))))
(br 105
(br 138 (br 94 (k 4 8 0x4790e40a546d2c447a6c5892a41a2697) (br 106 (k 5 15 0x4b58d8b1d6a689a162d936a5a7f47434c8b4a58a62b4a1a26d3f47c73509532b1531d) (k 6 13 0x4d2a451cba8ba82952aa92a32255435d117484e625e679cc81ae92e3d0734ad345088f4a9b4466ba7506729d4a3896e44c95408439372f4fccf9b84dd4c52cad1e7d2c66b8c91d48fa588f95c351d))) (br 156 (k 4 8 0x21690c94ad275294444a48f56890d153b1d) (br 153 (k 6 11 0x1090a9276aa9e842d2f554f4618c94525c6d1e6128892195b54a9a929b89594972226a5d1c89abaad6aa5725) (k 8 15 0xa3aaa4dc8f56d4d1315d4dc8f92af44bc6f2971f23ca74a84f2d6c5a5c4965e8bd2d7b0d1535254ba389b22d5a41b545e9325095b1d15d3e94e22d0929d2a28a3aa5d5d5e82dd2ebd2664a0c944d2b3988f45c949d2a54a26c5b44d0b0bd1b58d5764a4355d12ebd2649d2a6aa7515da3a7a59116a18f685a0c2f4b9ae88f2648ba593a435532b6a84dae4869726aa74c9264bd8ec845297a474d7458d74e8d54b9533f))))
(br 57 (k 7 12 0x23c9f2468991d35d164ae2a2428eb148ea767284d2c64a563d96e5c8cf5147b2dc54d17679ae4259261a562a13d1f4f29f292aea8aa6d1d5523e5fcadaa45565495454f54d13f5d13f2b62842d06cf27d474ac95b153b33) (br 153 (k 7 12 0x9093a84a2b4b0799ea8a8ba122f4d58acec6ac2c314ad948c52f5024e925275450de5b99e5fa0c41a32848b3550978cab41b97e9fcadaa8b1924f46ac5597426762f4ad274d5326164a44a62a24b294f57a6195c1bcbf2457a8112544cc295aba8a8b10d26f4b952d50974f5395e95a62a751667) (br 165 (br 159 (k 3 4 0x485394ad09) (k 7 15 0x8bc752513a3c89d546164962651d2350513067d5d8713c96a0cad392271d12b6aa3a5923a89b5d17211aa898d7475414e427846cc86eb19af2b1aa8ececb798aa992b61dab1345c5410e53af4869026aafccf14729d7a4351d64a5e4709)) (k 6 12 0x18b89a3c90a730b48c9caff3b22e2f71342e429cd7c8ba464853985a766f27c25676524b985823e539e4a15562a9ccad5329e4b9522562a9cc2d173f))))))
(br 105
(br 92 (k 7 14 0x552949511740d1b418ea4cca795a1ed51aa4eca4ad2068bc441f56581a8a5494129c7d40d176a89d4291a2dc85a5c43a6d7a2069594e8bc4c3562e5d56c7425d1d5e84992ea52563da6d192b52b250d7a798653a4a4955b2867b24b2b8786bd2c5b56d2b10a4ab0c4da9e064950b1252b51d49c5e370d) (br 107 (k 7 12 0x8b86adc2a5214956ea50b789a5e8ba1a92ab4b11224a52e25d4a54884a169fc345892a9b5693a112ad2949d0de43a1e3fa6d1626ca9a949d47823e2aa524486aa499a756ebd095a152a4351d4e9324348927495265525096ec3) (k 8 15 0x3548525612c2f429070d234a511d1e916259221630d275210b6a96a88aa2d0352adc2dc8f4e92a2de2a9294ac90711845b56c9b234972a61a2564dc350a1224bc364a8e921121958b6ad9370d4eb0c04c94f1d44509899630349458a5f0d11d89aa56e2370345c358ba40d0946d174ac3486c95920d6a5a16d547428aa59ac7b84a169fc343e9aa293254f61211a4890b091f5258688dc4e3a9b1aa8e892a5248913094fd0f86a2c1ad368f0972a67a9784bc750989add7aad)))
(br 133
(k 7 15 0x25c24b1b5e95a5898a9b1155249f26d4a5095256a2c92a8254cfe22f3b56d4729a8a92551e1a5656b51c8753458f6242995052591a861fc3fa3e31a4689a2e9661c4f5bc435218d9fd2604fc86a69ca2c9dc6c2849f16e2a9c88b8da4d439f82a4b69065ea7e2a9289f2a64288a2e66bf0fe39835666a5afd16cf)
(br 97
(br 98 (k 8 15 0x8725c4746d4f6068692a9b043c34da4aa744c9264e89b25e423b9134dd394753123b2919b1919a4ba27112265ca6f218184ba5e9089966c0d0f12b43c9966c6e1ab713a0bd22a791e1ecc951c3bc749112c9b4b92b2789fc0c952d81ae5e47c0d33398814ad254349d936276569587a9c23a9fa328b2550d5090d2853653afc3393d555294e52b2450f11b42892c4a7243c35a2ce31d09ba5721256068da1f0d4e90313c879e487a5d4ebd) (br 102 (k 7 12 0x22c58d170d25445545264958daa4b7143331525b9cc5ea56548549644da444eb241e4c70f10f3593e060f2912064e9223c9530f4ccb627635a570312b2145c4ac9d545094ac343da1ea91dce622e89a467b17a869533b0f638a6d2ea7) (br 78 (k 7 12 0xb9254a74244a96f2470325d7a2655222c6d2a56e21c952566bc853f25c5492b0f5c9034fc9712b0f5084da06a3a529da570f09181cfc2544f879069753c342257a5094554881a365d61ebd10aa2aa420775434ea6d5c842a8a6492303081214a9819cc5e95290c3d4f1d) (br 94 (k 6 9 0x11b44c9512a4b936b122c429754f54525d72a90f24292a5c8a2a7a8ac6d522a49599afca98f24752b2c69f8f30f8189e54892c3d09474831e425a3d2ea7) (br 142 (k 4 6 0x855caa4a11524ba9c2a636bf) (br 146 (k 4 6 0xe6bf25c9b10f86a9cb9) (k 7 15 0x21e48a56a727e8dafc3992e2555221c8326cb125d725b89525d424ad53083548a90ca9924c9b285161428b1175496d2b1b5f809510d0b0f35ab64fe564f16c8788627aa442922849cc193094a96290a5d4f0d0bf479325391b554954fc419ae8b25e1b3d)))))))
(br 129
(br 103 (k 5 10 0x3692a4f94ead35cc921a53ae44355a53a2a5289d435729310a4a94a8b) (br 107 (k 6 13 0x9f47515264a5284a92c4c92dc4b92a529525c9622b4c54556e93086a74a95e9325094a2555a5896e62a6c4d94a4f8a92943891e9b11e389069f5e94920c41c84529e4afa1e8ac4d6e8b) (br 83 (br 73 (k 5 12 0x458be58c9b9f9214a49544e1e22c914f91ec52a427d8ab72c45694ab9) (br 69 (k 6 13 0xa503ea352b3d94a4888d5695945d211f53ec52a44193e4895ab11228e85d214a51455a4189d26c734f8590a566a269127c489e58ab70fe4ed4f5a51e136b72953e0872c6462e96f0d23d5abd) (br 77 (k 7 15 0x214a566ab4b110f21f3f0918687d39a7d9ab707f648b223a8792a409e47f102914c90a0f2992149114a592056e18c9d44c41568911cd3ec50862f2a0cfcfe5492e2a46221497848c920d3abd21a5298ab9) (k 6 11 0xcd4f44291e5b10a6b10f2186e4b9ec8793b2b19a43a26ad0d654656b103f91e8796e76958f6b7121868cd44e3a8a94ac9085868858e94ab9)))) (k 7 14 0x15b1c4434cca4a3c4bcb1b1aee7711f1308b265334259a8990d58a0c99a12b788f1dd2f44d167b1136aa4c1dd320654cd9b5b4847919a90aaac38f2999c44788f1345b1451caeb06434259a499620f289a64576268b62a6c6a98aa1090cf442a8a5693b1da093648666b9))))
(br 137 (k 6 15 0x998972547f20d335399e6b97e3bc84284b12b57e47421e9353c858a4847f18a9b2fcad5b9ae8b0d54ae3a8aaa425d4e29d2508b5391f1587a36245092131b5faf517) (br 103 (k 4 7 0xb91cc07240d4d234ad7e8b) (br 91 (k 6 9 0x13b2113e87cac3e87d1b8de3146d35cad4c856a64870d17e3593a66af4628c5398bf43cad41a468b) (k 6 15 0x106a193a54af45ea2aa52843590f91ab448cfe4e952b115ac521a468a9a472542491a2d7a09299e3e219161ad1f39d4ca08e7432ae8324d3e27c92c3542435725ad1550552bf))))))))))
  · exact (br 102
(br 129
(br 83
(br 85
(br 69 (k 5 8 0x4799e830899fd2f23d6e9121211f3b4ce3294848cfd2f28ab44295a9f) (br 57 (k 6 12 0x9f9fc4d531525294847a0faa1cfcb30f0a2a18951e89d5bc744a9629120c0e5322491521562444f69f) (br 33 (k 6 12 0x4d90e178ff0f0fe4d91e43ab4831710e4a131a4438a123c8c21e52259214588851fd5a9f05d0e4e21fd1e5b9194350abd) (br 27 (k 4 8 0x870ee9b9f88318ea23c8ad849fc91) (br 21 (k 4 6 0x792442449f3cc3c419225684da26798793e7f) (k 7 15 0x27d0f02f8799e2153e9d21e4f9e49111d5e96262a5245511465550f51d2b43ca7eea5bea2264912f494a2a8ecec8726e7e27c88ab43193b11a26b72f53a2b49f849fc43cbd0fc9f33d3a1294ccb30f4accf27cf217b1d0ee2cc3cad10a3d85e2da7cfe1f))))))
(br 69
(br 86 (k 5 14 0x1192a451e769fa5e4d94a4f90e5898b0d21a439624fca421c9f868d662a744f9628f) (br 88 (k 4 8 0x85868e620d1f472432b11e86a448690a9f) (br 94 (k 5 8 0x14f27865978713f91e750fe2783193e9e10ca547a0c9f) (br 67 (k 0 0 0x0) (k 6 15 0x42a7ca514619473488ac8fa1dc352921a94ddd632769d44cfe0b69d4f88e92265144795a483978734ed1347adc4349d3f93e5bd1ea9)))))
(br 81
(br 77 (k 6 10 0x4fc3252a3197a9d21a9492a2d93a39c243993a7f0924e8e6274fe1f0358762987e5218c772f53b0f) (br 61 (k 5 10 0x3ab0cb70734a9324ee5e2a4fe67b242dcde67a0c4fe76a5c3c18c773453aad) (k 7 15 0x2b6124e9fc8f33d2f13b0f0b12b4a24a49d6491b3f04f22a4ec3d9723ccf08f31d6d86155095893f1fc8f5e887b2eadb0cb12f7166b086c249d3f91e67a5e26661e774f23c1cefe7f33cd77b0c62b91e2f4d74b16e064a76debf9bd0f13a54b3c8fad90f4bccf23c9799e50dbd879229d11e9799e319d89d56d4b454cfcc8aaccc9999f3b52f0e33d2f23ea22f4ad152cf4bc56a3e125b)))
(br 97
(br 39 (k 5 8 0x86a474f17a3b8c647cec318acb7a7e4fe1e23a8ac3e76ad9ac23ccf3588f1d8ef2b) (br 57 (k 6 9 0xcf1326791e3b21e4799e3b9acb98c92670fbdb469d8a67b2664fe5e2769aa231522242ca5338791f2b) (br 27 (k 4 6 0x2b4c943c5b26e790b691) (br 21 (k 4 6 0x26648cfc1f0f2319224dc3cc399e97a1e5b) (br 15 (k 5 8 0x2b4792f49b1dc569929d2a44d93b5ae1e1f8bea799e5b) (k 7 15 0xa91e45687b45257331924da572129e9d8d6b58178ae2f8d69d23e562c87b1c57a4d86b26d0b0f07e298631647735a449799e15a26d6e428f62ded66f113ad8bc436b6b5b3ede13a949bc31b3eae4344a8b26b21c7b062a2a9d378869b8796c434de178becb894a6e47933cdc4c3b14c9fd6cf62dd2f17c4343d3f4d93f2a65613))))))
(br 61 (k 6 10 0xf29f1151e43f0f1315e95a629fc730dea793eab96f11e4f96d0f5e85b43c855696e43c565bd9f43c6e83) (br 57 (k 5 14 0x8f2dadc1e65684ac46b1621322ea447d274890bec92c4713187d264a518a854f8994a9529b) (br 77 (k 7 15 0x10d4242956e38a745737a9f6f038a74de4fc3c3197a2f85687b453246491a58952919fa1e2b485195374f90c2b48610d1956e5b3c93a5487c3161e2dcbd27ca9218ac4265e152919fa1e370ca3070d4de7e2f4a9ba876a8aba24a2e3c8b12f61221221ab479948435524a90ead3153a7f) (br 53 (k 4 7 0xc2318992c4694fab4c910abd) (k 7 15 0x27427479bf91e879fd57037c3d7a4f21e278dc4a5372873313e4c8ba6494b3b48c9d95b8986e43e6c3265286a5e66c1b8ea477b5688d14a8f27699a157a17f3f91e97a1f3b5dc375b96c91a662aea8c34a8d149d9ddacae88aced13b1b0e44ea22f53b2b)))))))))
(br 103
(br 98 (k 6 12 0x7527d1d03c9c4dd44c9f255329486ec6529444fa47447cac9f45aac06b44cce4751f475553309d33b3eabcad0f5595ac3) (br 100 (k 3 6 0xa1854c253345d46ad) (br 86 (k 7 15 0x53d531575b4911fe761325bad8f695a3c2bb19444fa2326ea7b1b4451d277234bd298489d2052946e2e46666a309ad7465356328891d445194c53207d2553a4cc66664ed1b4451d27a8ea1b2f2333306589ca612ab0ee0b75b1ed2b1dc6b43867424ab1bc464dd0d66ab2aaa2a92a475193b1ac55a7635a566716d3693a4890d1ec3) (k 5 9 0x8f24477224518f2951569904743d469d23a2254684a849582ccd5518a94727d0f8c88322642b1))))
(br 91
(br 104 (k 6 12 0x4aaa4519320de4be12834752b244fe30841a648b2f4912548f294eb1515b1c49544d162649561b142b51661946b1) (k 7 15 0x12430cab4e91627613291fc22cc34eccc22c7f20ed64ca6620e12b10e62d8f623c478f22c8ca568fa4d1323c962569c49544d16a18994cc47a2d5610a10cf299079aea2c0f28f17c868785f2db0d36c5))
(br 81 (k 7 11 0x7f43c8f1a24661242666ad374464464a19ac255a07f53d3f43c8fa3c55a2b108f11e9143d3a998324994e8d623d3f43c9944c544e8ee44ccdba465213450f5890f0de1bc1b4d8dd4790e9d0de849123bccc28b474ce324d47584ac55ac3) (br 79 (k 6 11 0x84a6645932267194a494c3562ad2f48c90251c814448510c899fd32a78852a2999985f10d3323d16c5) (br 77 (k 6 11 0x18a58a6415a9962d7456c2419c8f62822dba8f06e95cce359bc6ec3d625e9520d6670ce6f23c8ea1a2448b8c932c509143e3284ac55ac3) (br 85 (br 98 (br 71 (k 5 10 0x36a42c32d74f4ec9d89989cac94a33551163fc74c3c3c9badaad) (k 7 15 0x11d4ad474cc8e95b2f061916d1a26a1a5e1b48ba7a7f4710cce26621a2d5a5f129358952147d264ef0f11a5282f8c63b99c212a25943c8cab532264c22648d3e8dd44c4fc763eab23397d1643d2b486667f)) (k 7 10 0x1c54723d330dd4f4ce43c85508e24ab0cab8813f88b30cd112a1feaa6ac2652464994a497c2666ad0fe23d224ce5607fa3a67194a44a4fe9791f0956887a3611f478ca4294d1455099a391e51c4b41ae287c55a2b1)) (k 6 12 0x2744eaa40d7452453a05e22cd729438ee23284a7666ad08b56942b110f5884892a4588b44ca48ca12b156a3c12f4790f151170d48562dd045a44a143d1e1dc8c8ce6f21a8ca3d5ac5))))))))
(br 141
(br 85
(br 103 (k 6 14 0x4ac9c8254a18ca13354853e2a651a7d4330e1a8e8c34cc61a2e56bf2c44fa724861e8ea5621e8eb0d7350e1ac5033b0d4328e1a4aa56ad) (br 88 (k 7 15 0x1331a30b0bd9286e4596d43575455456889babe8f4fc4bc7d0f6190f99892b449b28613472422268b27cbd1863990651a8689b45334268e51d339d92c0eec320c87c4d33a3ab36b0e220c976891e345424d9474e50f4ad8a13e99d5d6d2452b5691f15a8f6ecd415a774586712b20cee8b1f86898a9499c430eea3878831f492a34912a433a2cbe15aa34792e5d) (k 7 13 0x47c9d90e399369f13e1473b19da2bf13ebd1864251542c61a673f27a85dfcbeb78ad8f8ad34468c7c8ccce1e1464390689b2c464c23493240a1a8eab53e9d23c4e5a24d53e30699ca54795887af69fb444fa6294cad358e93513e56a1ed115a44d3e8b13e87a56324a43751b3928e87a731928e27a3955c7b8ca6642474a395a95a1f5315a95a1e8eb0c68d0e1ac5)))
(br 101
(br 98 (k 5 12 0x45a2e8e97d7f5bc99c7d0f11744d4a9f28417d168ba1e4fac486a32ad) (br 88 (k 7 13 0x9b1dc870c689a7c8f890dbd3f244de51d1f4cd3e8b08b3796e178be22e3e3713eb78de9f90c2a625245951dd3d0dd234593c1426f4584189e37a2d6e425174d88b19c9b20cee22d0e731424850d464469373f1ccdeaf8514653ea317a2934748d2990a124d49ad1e1b0f) (br 133 (k 5 7 0x4cd4726ca3a7d1f23ead2a69988b9d454d339d9ad46344cebf) (br 78 (k 5 12 0x9b10621a6689a7c7d2844650d2347d4fa1ea329456aa48f8be5690e43d46c30ee4593eb7) (br 143 (k 4 8 0x51c8aa4a9495a4ce3221f3b84a246b) (k 6 15 0x58c35925214d550a631d1674aa6b2117b1921a8b8b711a519428b28e9b21c5b90d4190e5721a8b9857e2b6575bd47bf8be2a75b5bd474cc619f844a6b332ce86d1cb74f84f942bf2728eadcd715))))))
(br 133 (k 6 13 0x4d8f6c5136ad03a99d4320d3e9fa2e48c56ccc834588aa629c9595853992a52325b351d438ea333b106a18960788b4ccbd345171199f6308b9282ba1a5e9163711e2e9b51afc97) (br 97 (br 98 (k 6 11 0x45a6c2451e2fa5c9592b43e1a8b89722c8f43d2b68ac49d21a87a84478be3d8e624499435194746750afc508a2564994c61a11e87b4632ad) (br 95 (k 6 13 0x8ba8c3eaa4262954963a1248590a320e6a1264b726a9f9528bab64aa32a38aa248c8a18accc1cc5b44c7c4351625517435464c515425211330d548a321d5acf) (k 8 15 0x147194a51d19e8f8952053b2110f4759e8fc352b21a99a52a145c525514661a496428bac44292a6e847946cf116b112287c7e1a9c84ab3e624d485254dd94828d9e44a3e64c364a05b9ea750f1524ab3e3a47ccf14543e3e67c3632ad11f5485bc55325e94243d3f4cd465693528aada6694adaba91fa697f4a64b1926a8f9b35fd1f92c242574549535a3b06b7ab68fc344191e51c556212987a668325c43d628fa3a8a9225095a8f06f2351e99a8d3ad1))) (br 103 (k 7 15 0x2464fa2648ab4c911d44d5aa92fc2a423e2e84a7d7e588ee629cc25427aa484a3a92c344ca4a99d4c929214ca669f042a04952a5923aa724888f11e734fc5d7e27ca91426ec2411e9b8ba4a84c342748f4f90986c655a58a8c48c436761b88fb1936a34ad7e27cb12958a8b) (k 7 11 0x454b11323e92e13f5344d2345b14ad11d4652110689c55122c6a9a86898f886a472526427ce689a468b45d8abf08358864a3b3f57d0f6e9364cd170958489521475126428c886c246e942d149435ab7178a864a6f154652199a257ea3))))))
(br 135
(br 101
(br 98 (k 4 8 0x89aaca519d2b2463bc844ae2699a7c61a470d) (br 138 (k 7 14 0xceab29e28cc39d850a757599a973509d4a55555d4558d5b0974eac74b68d9c519865645593aa93566631661a76a6cced61524fcccbd356c61526accc63ad8ab356973f1354eac69894535697210ab2a96344d3398ae614e419567319d872b27e9a9635cc1cc97bfb0cbc986a39d8a358e970d) (br 153 (br 136 (k 5 11 0x4f952a71d429cb71dd2b27ca99a9aa59ca1a2a9a9d) (k 6 15 0x156978b3d553f53e533526b4d26ad51615f5299a8b1b0eb5cfd8f51d355768a1dcbd5eede0a72c46d2f6d3356ac653109aca561356129fc952b)) (k 7 14 0xa321b3b44d2328e5265e27f094650d27eae8c386a136326a459dab663d67918b1a7ea795ca49d92189a4648519425574bc8ea32565472dd3586cecb3c8c29e4286cae524a48348d4b4aeb69d2469d93f0c39da470d94a4a4ed3f8485e4d153e533b1a36f8c9234e52552d2b426b6b113f5ec5392f0d27e76959060a99fa9c8325c4f090a22a7399372b619674ae471f))))
(br 85 (k 7 12 0x1cd4e62d1ccf13f18dbb398b71f28e4351533ef6a986b28c679fcec4b943539065e95333131d1a92c785b52c73a9a424f89d2ca84a4ab1689354749f4858a1629298a8eb444249d4766a40a7d5b1307f8aa3e3148aa4ad1444f212968c552126b114e8a74cc88d0e7f2b) (br 81 (k 7 13 0x5893b1326c484d12b53a2f4a94795b1ecada97534ce469fa9c5696253a66cf28633e469f89aca4b145417a54a8b2953828652952f4d14e96214ec1de5a38a86b99cfc1924dca54ec199e1ac8133c9799d4e76c3) (br 97 (br 149 (k 6 13 0x48515434418c63d8d60e2952dc812a4e616e54c46669d0a93989490a99a9c4f2b4f65b9373f14e688d12a4bd8aa4a790a72b47b23da24097a431a2568d66299e67) (br 77 (k 6 15 0x1134ec14e9d2f456aa4b615856a54812f6ea3b09d1da876359c9d91f4ecb621b3b07d53b197b16e26631e45e90c9dcfc67) (k 7 14 0x4c4a399e8f88fa9c672dd7b9fd0d2313f2754f332f62f6a7222a2a2aa92f6661531117b53b3e864cd67919ec9499eb8abaa4ac240929455525e9ab5fccf868cf0e64ba9c53a3e8f086a9ccf23d2a409a26ba988f252b0b44812a4bd2fe67c346794e47d4f4629c4cd4e569ec868f66b19e7f3b))) (k 2 3 0x4ea9cb7)))))
(br 132
(br 159 (k 7 14 0xa1d5c6d484b0895273359496207186a9c9d2c6765593b2ac9ba9a8c67146358a7274b147e76b59cc8b1ba649554955b332a63984fc55462728ec549cac7290e6bdaa6b49871f9d845eaab1a7c9493e5192e3fae2b1ab666cb) (br 153 (k 7 12 0x22e90ca5614dc4f5151d6c64a4419633545cbfaa84ea3ebd2fca9a529bac672344256522a5aa40cd451c5d5acb1a2418a73469227e4227c83658a325450ca19ac4d5aab0a945d5a47cb1418ea2f5213f890d3494cd45899f2551c8c2fca733d0633cea1bd1f2fd5a4ed176486f2fccf5189ccbc485069c9571f3252ec3) (br 165 (k 5 9 0xcfa9ac2a322c92a42ab23a4952f4762a2b52f5895325c734e63ecb50c5899e8f89cc7d9723) (br 183 (k 2 2 0x2accb) (k 7 15 0xab27caf99e8b8b3c34d152517b195b252c5ac29bd5e26a984da9d5b187571865ba74b1a195609d2bcec9dac6a71ac2feaf5b54d9629ebf8ab89ea71ad7f29274a7afe97ac417e9d9635729e1a9084dd5c7529552cf91a8c06f205359d963107376bea697b2d4644d561174bd515397e43517136a967a8ccb47e467f1570bfabc4cab2c2a9a1a40b2c0ff7f23cbf9499f235185f99f2332c29eaf132aef68b)))))
(br 153
(br 144 (k 8 15 0xd558a524e98aa713e4cade54afc2fd3f4ac862a93a4fd9f21c94a6ea8c4d3e4185bb1458ca44f922d524689a744e8be1ba9e834589121c246c61be8e8b4ac4593a8308b2a54ebf39854a249d29c2953e5393ac54bb2c07a67a3e7f4f9060dc67d5c555a2629fea25552b13e95a770e25f553174729a6aa6e9494712d29c5cae7e20c9f0d5cf8bf17e7312f164a50ebbcac62898a9d0b3157ea7adf1345827596899169f14e58a452eab04393a9120d96192a72dcf6152bf47e562753f55862a74814a45f85962aad161175313b6f205292785b9069d2a48b08b48aacb6274812f665ca4ab4bb0c1864d33d3a32d021169199685b749faa245a16d15265258d514fd4b9b8275969f1fccf2fd56a3) (br 81 (k 6 10 0x13f408ae9bafccf27e458e64d4bd29d3acb0d14d53a1965fa7e7e45aac4d517489174d4dd3a8a964b0c4593a13e64a766b13) (k 8 15 0x2fc9727c95b3c9a9522a4ca2b9474d4a96a93a418c51529aa2e95b548c8cb29256572d6958ea2f5069d45898942a923e2957ed117e9517f173989d1aa4ea2e41e7c730cca73152ecb2563566a41c4c6884f952793f889b451607b4f922d14e89f13acb0c5bad1e6a5547313f4722e7e0bf3fa3f870d13986a9cd3e258a9438a921c4bc598b21dc745cfe56ab13f548bf17d1f20da21e4a3cfd1f95a2e17e54a644eb2cb7458a72ac4c9968b2dc8632cbf19654a1c7b2dc2a4b112a2c9e4d5172f4b633eb590275252a990255a449aa3e833252ec3)))
(br 159
(br 149 (k 6 11 0x5494eab2fc9f2dc92ce447d568b08b658ceae822d4f0b574e61cd5d4dd8c0ab9095a5f2fe8e484ab8fab69cb0d43) (br 97 (k 6 11 0x55e343ad155728f7b09d3797ea30d6658f64f2a6468ee1ac9d519cc3599c2feb6df925a3a3e8b094a9cb12ad4721) (br 161 (k 3 3 0x27c5f956a3) (br 157 (br 85 (k 3 5 0x7342cbc916a7a4aa3) (k 6 15 0x1cc29d164b91f13e4c6aa9cb4668a4a7f19c9727273a987310c635aec6cb04bab685d4d96c18cb3fa6c659920cf7945d7e9296ea3)) (k 7 12 0x376a69f90a2c484c62426345a9c58d16649cc5e921243634e57e5895aa3147a5a9e33aba26e9c93b0b2054651cbc89119d1d346436328cb198b0b39929316b1d2caa8a3a3ac625ca34fc8485a62b1ce54fa9b2c4e51d19c68abb0b399162c44f94f256425fc2d46ab)))))
(br 165 (br 156 (k 7 15 0x4948f5594e04794e8b90aac6fb7a9e4547529d7e67c4c45626399630e75344cb192b1cd174bd5fa9a269d20516cb48c22d4e515235f95347497029e26bf45c854355c2c5399e0ab2949d65b4468a9e92c8453adb3545e2a4951728453a9e37888c54a75fb44ad85a46a3) (k 7 15 0x14e39a26cb17e4bd2b4eec627c97cad4728e8f97e2454725e5eb7c54978cc4ae3e2f97e73a993512b4e91e6ac851189a2c62a8e67c8c13d53a4b214599f0b2a63197714c2fd1f959cd3b459354ac314d14588b126d254c854989a86ab147539622fca722c9d2c59e558a2956bf29cd1858b129d96276a2a6ebf33c868e64eb2cb72ac17eab275a2a78d14ecbd92c4e2aa3)) (br 156 (k 6 9 0x30d630b1a8da2b3a6b130d12756345d470b4ac4d996918cb29cc5858689236591917ed185a8c65b0ec628cab12951c8d0b45a5721) (k 7 15 0x10b44c1973d5252349531898aba194385c84898cf4bc43a268b30ec630ca92dc91afc91a9d362c77b62cc31aea6558b12ca9aca448a9d9626c539376348caba1868ca54717f3d49531858bdab6d14d4435294dc9d53ade5fc2cab0d14d62697a2ecb28e9baa6c322ea79164e95345d8654d1785886b0d67344bcc2d17b1a273b8aa8ca1a2a0a72fd362ff16358f7232ac94b2c5fc2c85c554745)))))))))
(br 129
(br 78
(br 81
(br 94
(k 6 10 0x8f09e9c91e87a9c0ce61d1d392450f8a80d58f94a5484a731548e3ad10951063f8f6a12e421c26a6e2a90c354ec9)
(br 110
(br 92 (k 3 5 0xc3344a74450d) (br 100 (k 5 9 0x14f194244ec9792a9b56d1b8a884ced5b99b0ca5) (k 7 15 0xa123e2a46e1a90b3c68c8da77135cc6b26c848f2216324c9d68e1329ac54b14cc4794ecf11f9b2428ca1a88e35224252f244a733efe27f1511344542478d64d99c90916369d6723169b1ec4e63297a4686cee1ec308f22a849b426e1e812558652b5c1024ac6586465a22251942622ad)))
(br 138 (br 100 (k 4 7 0x4352a8c8d6a703db0d4ea127e97a1e9da36d1) (k 7 15 0x46d3b89a6e4a9121bcd64789153b443b91e3884be8eab56d1b41a1eb126c2969dd1c936889511ed12c58652b5c464411350d9da9652c2b1068b50886cec8b588a7b3e89d2d8366c8b62c8bceda22964ab3d3f27dae4dacc26661a8486a95aeb7)) (br 104 (k 6 11 0x42acaad94ab1056d1646a1a4297b3c42ca4598c6aef292e68a07b599551b2b4ab3259e06f29c49a3e522259ec32e4ab4ac7533) (br 100 (k 5 9 0x30cb72e5351424a884a54949d5354861aa714e86b3d33) (br 103 (k 5 11 0x831ec2b22d671d29c8d8da4092a4ed8b52d66ad2ac545664fa3655916b116690ab68d956a5) (k 6 15 0x22a8a86a6a9ea9e8b932b9294b3172b12b53321e0de9aa1244cf4c0a6a84ca55a43d72212ad35d622129c91211f475f49394ab43d8b650a9c97a1e36ae63ac3)))))))
(br 94 (k 4 9 0x90934832c53661b5c30daea1186b9) (br 106 (k 3 6 0xf25892a90accb7) (br 110 (k 4 10 0x15647b3cd712a5093e569064b94e4db24b9) (k 8 15 0xeb0d1f4a12644a84a99e3a1f4a1264ea41accb10a78e91250a1eb712b0b7214ea33c7486c3d86b904ccf5869996259893264b32c59e22f1d48572d70cf2861ac912121eaa23d2a428b34a68a58a66d11725b992a50c39ea9633d29978c334461b3cc94388990e5cca449966cf16e255391434561cf63aad1134dcce4a9066b89714ea110a3e9d4b311ad70d7509361e5135999c99618c327c9b35ccf4f56212a44942d729d6e35ca112e538ee41b459315)))))
(br 84
(br 138
(br 110 (k 6 12 0xab10e122892e8c2519335885d4dc8153af4d513658b5c1dd564394e1f4a751b3c55490a829ac34a15399ec9) (br 94 (k 5 8 0x434a1146ba96e50b248f11e5888b44a62508834d986d7) (br 106 (k 5 10 0x434a103f23c93598b36b92e55b4450b3c2ada26ba7a4d99eb1) (br 82 (k 5 9 0x8694144da2b3166d726c24ccf59b2422506488ea21aa2a368b4cca36b966b7) (br 74 (br 104 (k 5 10 0x12261d34a723647c747d2accf0a15569a8eb24b1) (br 100 (k 4 8 0x11b530b72125d2129953c34a135d1b) (k 6 15 0x914ac4fc551e61e8e8ea4887b2456629c8b50b0d1b12b2459eab1664dac428d8630d6647b5c3788dd04c3425336b94eb7))) (k 4 7 0x9d8f695b0cb307b1954e41942c9166d7))))))
(br 88 (k 6 13 0x1093442ad2b6788d9163547d55d1d2b43da246d2b6b93653c3426cc36b9aabd089908868fa8b2ad9e4ad0f4e5a2dd) (br 103 (k 7 12 0x23aad2948eb74569a2a794f0d08e91ad537452c35a2998faab0b990a122774712a53cacd78690d5685ca264ab54911f43aa342567695ab63ab30958694a205354750d6eb24428ea32886cf52f44c86a8d5a23645c352ac3) (br 83 (k 7 14 0x1461ed2b27ea7d6d2a2131d51c4bcb643946ad4ae7a2564ae52ada55930d1298684a6b64be7695c35868d021c355ab921a90a3a9990d4850961af421d45868ea4292a99b444850924284cf5335e992dd) (k 6 15 0x424c92ccc312a3e84ab0cb90ca935690a0a35692ac315ad71a355324ea2e4fe28e8a0ad37a5ec39e8c99a83d91622d26b727c9b047a4da2ab126b36a86a90b091ae42c857b29)))))
(br 94 (k 7 15 0x4250d2728c8f2dd0a3a153d8ea329084f43c879e49da962da3e2ac384ecd7151ed3904c5930d4de2b4b26e7e0b0cec879f87ba790d15cb6125366f14f9d92fa5a7e4f06b6e9868f848dd23d16a710d2e48726d4e1135de8e4094a5b88f53c550d6898b21c4da9dba7f21286a428a8438ce1e43d1b46f2150687c55a24f46d4842449f5594f15435bab1) (br 110 (br 92 (k 3 5 0x9c99290a9c90a1ab1) (br 100 (k 4 7 0x1378a91249a36277534de66c3) (br 97 (br 88 (k 5 11 0x9103ae758b43cd72292f439474e66f151458d957212430d) (k 6 15 0x1152159e4994e91272425394d5154450d67915425119e91544926515372ae6643c7b53a844887950a1e99055c2535465116794ead)) (k 5 8 0x22a56aac273155595a5529446e422ad1b8a91586b3cd7)))) (br 138 (k 6 13 0x18655424794ab248b33c24d8664b5c6782ad545d5094a9370d64acc2047d24d6e4799e2454e5587f33ca764b44b11a244886b3cd7599365588943c9121a27e3699b5cb326d6e2249f33d92a5) (k 6 15 0x58b44d72ccc919e29cb333d925ca54678538b124c47b3ca786b0c61a66d721aa5acca2926539624650a4ab44236cf86a66c9848c32ccb929e7233c9329c59c3522ad1a2212b32ad9ea5))))))
(br 141
(br 88 (k 6 11 0x5157a4291a32cb72352a2357f0d2943e9125048d4ac5432c9b2261a4ab545b53a5288d2961a21aab22c86b2daad1) (br 103 (k 6 10 0x374a511545dba9a84f922a326cab52afc51a265f9aaad13586886a95ba8ab2421e9bc355a4ea2ac3) (br 73 (k 5 10 0x27a9aa2a86a3ecb0be89a3ed11964db54475966891eab22ac3) (br 78 (k 6 9 0x5bb5cd11aa1767a48e964ce422dd2a45626cb115649aa5e9569b27a4854147e1a998855e90d3462ac3) (br 143 (k 4 8 0x2fc5fd3d9da52cb1926aa6cc313d4a59675) (k 6 15 0x4d4d506ba54a56497a0de5b9324f8912857a6a9fc3fb1e2f97e57658d5325362fcbd4355661828d332267ea9a2edd254529aad1192659870d30c544347d254a13462a75))))))
(br 137
(k 6 10 0x2942435561652484d14e887c851767b75350d151a96998d19ac5455535456662b4bd584dd3461ed5)
(br 97 (br 153 (k 4 7 0x14d1629d12a4be7e9acf48d0d74e4a39eaf4ad) (br 145 (k 4 6 0x8fc744a96290a5e33d470d) (k 6 15 0x2c490a1a46a2a5ea5c9e93b0bf1bc7b26d4e449266ba54cb8684bd5345d4f0d24ccf568a72c57aa314e8f90d4bd359d97b0f))) (br 145 (br 89 (k 5 8 0x554952b4a599e14acf2c4a752d470d0cfa59471d) (k 6 15 0x88aa745244cf55d212c494a3e2f5630f2424763e9715a43dba2a6dd45e8a5ea6b331a2224b72fd0f94a8a4a4b7498ad1d54567a6633d4a589572c54b9a8851d5354ccb15e856b3e3aa3)) (br 161 (k 0 0 0x0) (br 101 (k 8 15 0xdd2f535948bd295358aa2ea347c949154a4fe554b38fcfc2c52f94a3a19f638fc3c6792f4e4435473721b358a961243832cc4dd3f33e3a88a2b639e848a2290a5e8b1cc8ea22a2c3c9727a9312eb38fd2c25363205872ad4647c351dc58956a39f8cf4751f8790f25c8690255a8e975b11f9f9294fd17ab897c54cf0814592f2cd5a515214bc7e975328a52a422528ba1e8f93b55295752822f6528bd1497a433d6ea6a17489554d12c4a6b22b693f4d67a952144ea7aa527ea9a2edd2f62a0c288a54bd081a999edd1114aab5ab33) (k 3 4 0x952aa4ab54ad)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, true), (90, true), (132, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 91 = 0 := hmem (91, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, true), (90, true), (132, false), (138, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 91 = 0 := hmem (91, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, true), (90, false), (87, false), (96, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, true), (90, false), (87, false), (96, false), (111, false), (108, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, true), (90, false), (87, false), (96, false), (111, false), (108, false), (105, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2.main
