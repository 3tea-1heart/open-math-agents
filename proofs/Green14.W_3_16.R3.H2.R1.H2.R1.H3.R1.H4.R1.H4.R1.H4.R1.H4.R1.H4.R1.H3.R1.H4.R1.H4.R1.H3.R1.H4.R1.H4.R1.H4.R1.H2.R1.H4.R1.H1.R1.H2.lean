import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2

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
    ClosedState 116 238 (0x100088000100000000000000000000000, 0x5c761201000000000000000000000000) ∧
    ClosedState 116 238 (0x100088400040000000000000000000000, 0x105c761201100000000000000000000000) ∧
    ClosedState 116 238 (0x100098000000000000000000000000000, 0x5c765601100000000000000000000000) ∧
    ClosedState 116 238 (0x100088000000000000000000000000000, 0x5c775705100000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 106
(br 132
(br 129
(br 66 (k 6 12 0x16f2907d8ba27354846784f61cb79d8cf9f93b9094394a5f1d234505554d48d949434d63a8ca5f6d0b74d4db94a3aa8a430d) (br 72 (k 5 8 0x11d4945ddf6c2a5c226de85a8f3f26a4d65289a4b5b2428ea4b07156cf) (k 8 15 0x4944d97f0756ccf1669721690936358f66d966550cf1543d3f99c2de3a5985f9fe1a2fcab56984225074d9064797e1eca55599e20eab33cb34b9b4296d2bb8bf8399e1ac9521cb14b9cc5d6ae36a4224b6d234ad28641d5b33e6b5d12ead99f0d1f697a871d3f9e4b68fa86892c351d448a0d0d4f2528bd6c2ddf63bddd2e42d479f9435450b26cb71e4555288ec649b2dd66a325e5748d23a8ca8369368b32c50733ef609a1e9d4cf2c461a290733e422cd46af)))
(br 133
(br 109 (br 142 (k 3 5 0x147495214a535) (br 70 (k 3 4 0x10aa52253f) (k 6 15 0x4d49aa4a17e579b4919886d2152544db49f94a989123ec9284652a6c378f64a94a4ca3cba8ae52a9c89abcbf3689aa73195f5690e9354a53f4c539168579b47a43d1f484aaca4aacc49b4d))) (k 7 14 0x234a1c7450e9a8ea4e24289a4b4d4766a53662534ada99219f91295036a6b6d2b54d2868fc754656d9e578a6a8c8d2bd2a2fd7655c5c2247f2bc854d863244af55935294448da52a8f4d14b1d2b546d1))
(br 125
(k 8 15 0x15315a534ad8ca4e89a3a4951d4648ed0c8354c3d90651c4d3e474ad23a9f40cd4b392f52d13a989b235279f8a32dccf2ec7b2ac9e26cb226267cbd3f19f1327f273189aa832f4c53f14aada7f2724f134a851cdc2b546318e72744d3f0d2729a867c4d3f25c64cbd3b948a699e9fcbe3225f198fa4e26e97d34a533e3ad123a9895b4c56d5151d979fe20d4b276a350e4a14642a6a28e5f4d56c7b8c8ae906a9d355b2a3318f827cfe6d10d5b25e891ec97a3ea526a8c93e730f6529e48fa6a3dab652a16261351747d53ab6a34a51f5748d2467edb12947db6466264a9622dd514d49b29a4d6da8ec65461243689a26e1a3ea8cf22dc8929c36ac52e1e4952c4a351576b3)
(br 75
(k 0 0 0x0)
(br 137
(br 89 (k 6 11 0x8d1031949d351845ba4e9aaaa3ea322434d4688daea145286b2055e791354da4e5b89b868fa29e32a3) (br 109 (br 87 (k 4 5 0x8c91a236b66d121a7a627b) (k 7 15 0x1ecbeb2ed5a5e2dec6550f4838f61f5129111a2966a8c97e5b16e4f99c294fa2ea1a61106438890ea9da6c873f91e1fc8d4d5195f88d1fd3e6d10d4d91a9aa325b89d9fd3e7307b41d368ca6a27c8f4a9625f96e529e4294894d94e5b8ba29c8723cfa4bd1a4a5214d61a85)) (br 65 (k 5 8 0x464892dca51ec1fefa18c9f5391227f2628c853a96e9b) (br 61 (k 5 8 0x13549c3e94f192aa9a9a24e4b747cd1a691a4a5352de1a9b) (br 57 (k 4 5 0x224a526a0f69a468cf2961a9b) (br 53 (k 4 8 0x45c9f4da9a6d0852be2e4f9a286b3c5b9a289) (k 6 15 0x26a8c96f3b2325b0ad23424479214434659e772562e4d44d234ad1e4af4f90753452a36426893129c8914ecf294b786a6c1b4890d14890acf41d3663)))))))
(br 109 (br 135 (k 4 7 0x1764f9228d0b351ac7192e6b19fcb7) (br 127 (k 5 9 0x13b50d072b61fe8683c953113fa1ab655d5192a6b2f43453e769fa9683c8409153adf3f41e871d) (k 8 15 0x598fe35b065dd0d4b1676726a8ca7e9d89b65d6798d6c2e67f60cbb9d88629ab641afc9f9193694a26c8d2ed660a39d936b328b4d23aaead6b2a9a94cfe8624444afa52a9a86a6c8d1fea650d53234a198cb3a585da0ca8a868ca8cb3ad9512de631f14155d66146598d75b0fe35d0d365f94b276b329aa524b5b4c63f2f0a74da6a8c91a2b73b4851f386bda97430e773263633f84863a46d0d4b58d5b5d94d1f450495a1a6a4f9371d2352307))) (k 5 9 0x9b51a86a990754cef171023ba3b211469f12f46a3ab3)))))))
(br 90
(br 89 (br 77 (k 6 12 0x1e54747d2f23f2113d93a426b28e8887911d3d93e4cabc9735c0cad885234d68f8861ac792349b13146fb0674ec4723cf25183aa775b49d2f89a06890f2358de42932449f6bb) (br 112 (k 5 8 0x22e81a3e6b27a8ecbc2951a8e903479427911e5092e4ca8c479424c91b13) (k 7 15 0x1214f94e51a04a528497095957338ba76899fe25e6a6313e3fd320b67da3ca3294a1264892a8a1224850e87da2667a3ca11023ba645627c518da4094a50932449547227a36a3a57cccfb44c8f270bb0f6af4fe4214f3d484ba0eebb2246f1ec5d8ea9f0ea44aac47abcf21323cd8caf8994b4ec4313e7944cd68d))) (k 8 15 0x89afc89a9c7724e3c95e9f0c62953eb1a7e4bd212fc3d9ad5f030795453f4f90327d364b93f25d9e4354efb0bf47c9b44e2e0aaa54fc97689434843dc9d35294b48f2578af56e729089b47d5b9fc2e1a45c90c4e661e4af4f86359d3f14a9fb448eaa286a7e9f7d84a6eb5b2958725c4dcfcaf81a8c318e65189b42c95a7f432167318c3846395ccca3688475a2791746b08e90c734bda28727ea37d86326c51bed3e0fb6788d26e0e529e43591e9ba0eaf1373f81aac3e91a1646b41c3195a519de2e0f29fd0c53d4ca320e35cccfb4f89fd8c93a1e90d4c9fd0c1fcab9ca42544ab9fc2c24a6d9f93e2949f93bee1abb))
(br 156
(br 72
(br 134 (k 6 14 0x8a6295a790f55517440c774ba3425d1ba1342510dbaf90e8ba045048dad90b40e7e98c4494a225672298851b4afaaa87b25d1b810db1dcf62f92ea1) (br 166 (k 6 11 0x44c47d1343d0b1625db14da136afa1e859b5312255adb23e519fe485174a61647c994bd414a5f689b4489a2e9f) (br 86 (k 4 6 0x22e89c0cd136c40d9e1466345) (br 70 (k 4 6 0x7da2681b3c81ada92abb3f1f697) (br 62 (k 5 9 0x27ebad55691e4a1176b2a2250d74c0a2250e342ed9eb4a637d) (k 7 15 0x33c629fd556928410face66aa8891743d81555419a9414c569a29555a47924b65446ba6d27e3cad2b294226c63444578ce3cad36d36eb40db354c4caa289fd76d2a09421d103aaa22556ba33e6a2d282aaa4aaea8b8d03c9b4a167a62b4df4222af49cc51e4da3d))))))
(br 60
(br 158
(k 5 11 0x45d2195a965660628e26b3242a10ff51da2aea5290d0c7fd9c5d90b40cbb2aaa30d)
(br 134
(br 137 (k 4 5 0x3d89ecf2d2a6a8c2856626c9f40d9eaf) (br 147 (k 3 4 0x15b4ad43252fb) (br 127 (k 3 5 0x87cad114bd21) (br 177 (k 3 5 0xabcad2f47d17) (br 187 (k 4 9 0x143484b32ecdb4dd0f47d17) (k 7 15 0xa325e81a3e9b2067d9761ed4151d3cad9465a52928c67c860697a2eaf11e4dd1f56d3633c962f95f33ce65792143d6927f4155e9fb30fb40d9e59887d3e9a235a5b4ea4a995b33e06519679f24295a5e3793f5d616c6a1e28d2f3ed0fa790b8fe54a1a7e9ba5e87a2e4a606495f78119e8f92b47d363329f9b5755750e4ad1fcf92f578a324a8fa1f4326aa3a2297c0e9f6d))))))
(br 146 (br 86 (k 3 3 0x25cb4a9489) (k 6 15 0x15daca529aaca8ca824675a505296655dc69b4ada7e528b45994ab4df43d12e44a7e8cad2d2893d95951a5a138529c697b43d8dd6921ae897295692befa8d2b6b4a7e7d)) (k 7 15 0x33d3f29467a7ec088ba533b56527c89a943e826d12173519c6855de98d129851f74a5b42eccfb698ab28a579369191b5a5d6a3425ccf3e8c3ddeda14fb69b5a5c2df4ad8ab2ed9e28d579fab4b1aa628ca1294ad23489ace6a47d1343cb244f0a465334a5134f8a9cad1f2573544e2e4ad4f3fd139083687aa32667fa428ba5da34d0bb679775992740d13ada7e2cd1343d2145e9b5d))))
(k 6 13 0x1b685a0655dd433a5c8c942a32ec3ea7a86836c4146acd6933d3110b4c8ea469634d1253151aaa8cb5d12f4a54d46aab0d36abc5ce9a86a7b3f)))
(br 144
(br 60
(br 142 (k 7 14 0x1434ed365b8ff4d1272ec9b9fcfaceb0a26c7f26d64a18fe5ba4f5d21ace84dc8907be99d4f46da070db484dccba25cc6b25f72294db08127ccacee957d27a1ab3b692870db894d5757d695b5676b223d935112e5d8973f8b33595967cd41029b8399e1769b2bc8323d664b94ac5) (k 8 14 0x1075a49d9fed08ab2ccdb44c3ddc66a6656917657d6551be9251b695acd0344eca8d5d42bd6683aa255cff1770725ccf9ad74a1a5e8797b858245b71f4cc54e3ea1ab30b43e7642cbd93bd393f599595320d331dc9f14a4895edb28c9faee9e20d3313ebb28c27d65959b6a9a66b37f82bacccf2a699a8694a577589d344ce7687a16838ae8ab3b95883ccc59cad0b7f82352b0ba7867cee0619e9b1eca515eaeacc5994aa389cf420d730cf4dd0c9faeca385a1e93927598318853aacd0b7f90b5dc9bbfdb653ca52cc97a7a59b3d778184f56667ca49bbfe270d))
(br 54
(k 8 14 0x15d324a6c644d9066793e55a0626d331ec832ad0348881a66ab20d2e0f4974656613f334ad766724e858aa8e5272aa92a6c4b9361d154c51490b45d13256254bb4dacc43b3c65c5f2090e4a97f071569746881a26cf41c8eabb3120e85a2694d34ca28d0b41d0325d9228f075a423d67beae2b4acaaaa6a8d216a1a274d8cabcaa9022a92e12b595fe41e9ea2dcc99a174725e9a1070b277352aa32a769b49e3a234c942e1b3f)
(br 72 (k 6 11 0x86a041e94246d648392e36d1a1687d554658ea1aaf2061edb65195433e064da2641db66711d59525b4865c8aaa2e94236cbb46a1b3f) (br 42 (br 66 (k 6 15 0x166b2e14a5194cb8c2e5d294c54265f22329974fe322668caccdb40cbe22cf47d57441c7b11aa56d83d13da895e8d59d349f889acc59204a342d0336d4253531d291328cdb40f230d) (k 4 7 0x4b93225d4b3d07d2bdb64f9674d0b3509930d)) (br 36 (k 6 10 0x9928c7f0693253f3e8ba8ed142ea1a250f4a68b398867a54d136c86acd5e1dc59344db2cc861315da550d34499acca387e8388659b6e7e85) (br 30 (k 7 15 0x59a54c91a4a12045d90cb88ea1a4348c4be1672b28c8ba3aa694adb40f2e23a315754d2630d22a5e850508323497cab1159719e5c56631428b342cab4b9461f06296e46a332b0a595e1c8e91a86e645997e6d9564f194ff4290344cff3f8b34b99c408db2aca541c85aca86d1c86cc4814290b4b9b14bd473f) (br 24 (k 7 15 0x3e8b35092a1928fc34cf40dd43e88c9f4a50a4c9a6a3b45166437325d828d925985232c7426d355d2ab0d103cba342e91b2fa890311ab32ecab36ca3579470a5b50fc97266519671d234b38bf3d4367e85) (br 87 (k 7 13 0x1f69b750743e9322d1072cd3125cfb3d065326eb1d0bb9f49928495ba98b0d044e9b19325553e87d9ea3b4527e83966678b3a3a624b88d206999b6599765f02d14942649144bcbc264351d4c45d9665f1152f1b92f51a1419555054c98e85aae836d0aa13261a2cd1a25) (k 8 15 0x12e672a3451b6599fe5350d474598b336c52aec865f1762cc954da06518676de5c8eabaa6a1a454bea21952b3fc9eabaa6927294b38e8a12355586a5f51d5a14a28fa86b4a54432465a8c747d25e8d13d4c6a30d42e64ae832a163a2861a4344a1195999e36d568526695aec4da5ccf750634d8f6419564ed334bd664ccb30ac4091a0084a431024f5d846a05472d92f0bb36cbe97a14e6102db10298aecce2cc9b42d2e23215a8bb14bd473f)))))))))
(br 162 (br 54 (k 8 14 0x324819664928697a9aaea3b6919381184a6a3a3105f9256981a1e308b9a6249184750b1aea8eb9cee7e431355051d23b936354d10c759fdd46d895858a3898d19388ca824923a6291ab6da48ca86859c26181abc27f3b17c4d956589027543ed2464c90b246adb690be31cc919c099c7da16518d1111819b668d3d652066891c4da7d5e19f0349c2fa4b3f18a1e18a6e5a9b695aa6d057d234aa2ac62b6c6291d9fc0cce91) (br 48 (k 7 12 0x56494ad2be8dba0852ad1564c895164fa68d346d9b96744727d5e1442933c744a9a225caf0540e8a44ba0e0c56719554c98e8a132495119188ce149931d2e859344c9294b892a8c9929ac74fa504d132494a0e85a2f3f29e70c3ca0a3264c769a85) (br 42 (k 6 10 0x5b59d124a091b5d2327d0ba2c89a0c51a5447a68889b46333d09b4d1423e87a688cf25d1a2343da68db3455a91) (br 36 (k 7 11 0x162188a30fcfc9f8ee8786799e076312a4f9b6af15a4ca22628ba468eb5134488a3a49d11476ba07e8e2c52e988b303ed767edb09a3e91ab4c0cd1218314d4175311889aa687a95346a20723243a8ccf56d5349e9344a9b71d2355e85) (br 30 (k 7 14 0x10c93a7a509935d06dc76826710f40ec6536ea28e7e31146af25653a321c8a50b2b1c0d2712f3f8e8812e9712559d344fa3451a22693946af4feba22f3f43e9b691b64a9a29884ba0e811664ba0e67992b4a563a46a9b51031b6d17344a30c67e19f0345cd136d5e91) (br 24 (k 6 12 0x3a64a54595c4d10d63467a8d13d8c9f42353d9fac6578fb5d1428c99246d342cd354fe3264c74534952888a2357d544ba554298e8408ee3e9457d2355a91) (k 8 15 0xc90528c992b6a7a5d0014663ab6934509f48791d1771749cfb42e7e4756d536ea07d9fc748d2836d536c7691199e95d164d13e82c934818e8590678ea54812d35d2e88146ec4325692e8b34685d23732176eb8122268ae23155513433992955c5358eada1369a3453d46d448eada9e89a688fa1a240d8d7511a3ea3a476765bcfed21a369c09350a38eada81346a24306292a26da63ac6adaaea9a5a51a3eb02af1175d9361748d2b5b67d8db1de16518fb26d130fa46b6c678ad9fc0cce0ea428672ec742eab46e4a22090268a36a2144595f44ac5341c5b289427d1b68d0a2228fa46ab55e91))))))) (k 7 14 0x8ecad174ece7732166dd4c36d0b6955555e3a98a4b431354c511859b67da8c8ba6292885cfd315a63a204d125d071ea9a102316055a22f354951b3311242cfb9f8448a30d2b66242d9f271079aaaaa68bb36d1a86c3c5a43c974b4a821d8e867c7425d0733e3b251e91d56925469254dd354761b03))))))
(br 98
(br 150
(br 84
(br 82 (br 136 (k 3 4 0x3ac4c06a5487) (br 156 (k 6 15 0x57c12f4142e269789ecf21d3b17589a5e6da1bc51a4979b69aaeb8910f7d25e44e8234d345062693a3f65) (br 26 (k 5 9 0x5850d0f46daa69fa1b41282b093b7109a4eac3356743293a268d34d) (br 186 (k 4 5 0x49d0b4844c63e1d6265a6434d) (k 6 15 0x1968e8fa2766dc88624fdc46d8f24ab4b4116621cdb4cc472cc831e5022a92e61830cfa4edc4691864b8f3415e69a2108ea793e36c20a1c85a1a9544c4389196c893f9d))))) (br 58 (k 6 12 0x36a528894f32e3a7b2228ea05b610ab0a9a8e9e5216787b33c9a903390a66da1441c450e9b08340cfb898a69ed3f4c481226a1c1db636c8343a7c5954129f4d108c31a8cf24a2295) (br 136 (k 5 8 0x30d4715f33d4d10a73410bed7d296da26678619b4619350e81) (k 7 15 0x25e3c96b352fa9aac23567589043b3d3b57e6a6d89dabf35b2ce4678db43a1483a320b310df5350352696a328fa81b081a4673ac4826db68121d0a36c6dcd4be8b5659cca489d346793e10e852d4651f5031d))))
(br 90
(br 144 (k 5 8 0x9dad3650b4750ea64ac2ba96523533291bd0d53123532b0c74b0b3a206eb35) (br 151 (k 4 7 0x103196cf135b0892a34e126536b323b3f) (k 7 15 0x1775153188a529da3a92c0c4ed667d9872742c434c94d98e5393a79136618992ec9b6393e8726a49567125512a2818883549443abf1146846acf112cf1d4c90d25c9f26d0b40ccf6484091a4cacd0b26cc3cf867c4486a67221024c892a8acf1150481b27064d4595352890311266ea9515e3289f31d362644b8fe4dc0c4dc358665856cde475113871a2acac469328fa6d6713)))
(br 78
(br 74 (k 6 10 0x8727c21e9a504c0aa34d2a2249871d288439865bd3c5b1112b61a064fd2b5d92e5b89739883b6cbb4fa1ac9) (br 109 (k 7 14 0x27242828d6d3f41cc388cd4b4df4248aa61aa34d0d31d18983a7e0f7712e35d52d89a68b31ee3a5353f41d2588a3455e6ab4a1a222c28ef4d3691d4953b9f90f1fd0383b243ba0e3da1a991351b69ab090d92a72312831cd3344d0e43532a5) (k 7 15 0x27f033fd274949fc350b065a727091136abb2b598832b61a48d8c8824da0eb39a89989287acc631558888d9c9b6062954f868a563c4c18d46a3b1329566868ee639e47d9964186310c4ca0d8e0976587f355747354c8314ac7899861ac9b3b89b5a4774fca586a1c8993f08d8c8ef3559831a6cc71de1a4fe072f)))
(br 66
(br 75 (k 5 11 0x44c6d47502819921dd1a9b1924ca0c889fe9a86306d1a5b8314093286acc63966cb) (br 74 (k 6 10 0x33c872dc5991d6d90e4446f67a0466461446ca595911f45bd3c73a68b31bc838ea641ed363699e4796ec901e9cd664395eb1) (br 87 (k 3 5 0x40a6d0323c4d91eb3) (br 76 (k 6 9 0x2a2db2c487061665b65918e838a3cfd076d83d59c8440cb3168b326a428113f33d3120d3650656a791b0d) (br 88 (k 0 0 0x0) (br 89 (k 5 12 0xf4434330b43d16d6e678f6348db44d1a9b19e8f) (k 7 15 0xdb094a9aa0a3a20c65889edb641c83a228e8f636b6d02103134854d4a51d444409a59e31d2f1023dc4d037083db6d0364a6c5390615d113244dcfd5b14e7b14ea3903076d881659768d067c34c740d3610383a6ccb31db641a3c23edb40e7e11adba6a62b7)))))))
(br 60 (k 8 15 0x64a5c9512a90a944b8af294951e8fa2cb7912a578a29fd751a2ccaf29ca51ad844b92a52a1a268e124f6542c40d1b295046d8b32947b1d14a7d136c3b107341d91386c28ce749fa4211a58a5cbb598ee26cb7594cb2edb6294692c58e2bc9718e419664795e294af4a9f42ce423b8fe6da34434d1666d98e3252a0e14bacc771fcc718edba6924409474bc511d4874ed921f47fa4e97a76a5236e25c40c51936852248aa3ed956225459afa348ea589b44bdfec1a9f0da085db6cb314f4854ac7a68b3435c32504943d2e5d8b12344d90ea52edb65a4e1227294d50f81851cdb0f6813687a9b2c4368faa5638a74a444e52972945394a4bd061b39) (br 54 (br 93 (k 5 9 0x10e90a7c4853e4856657a344f9f40fc7b19d0e49642a501a0e4695064a88a544aa429b) (br 87 (k 5 9 0x20697a4225e94c0d2b89a168311a25467589029b09f3e88d50467c452ab3) (br 99 (k 6 11 0x36d134bc8726267a3cb31363f9b69789b43a94438d6971f42069f10675889664951152a541cc634392a5992eb1) (br 75 (k 6 9 0x494a51024e5115290b46c4c20d3e8713e469666b09b1ed4a6493e2356695095205867d94e4f837a6a889fe8d20566b1) (k 7 15 0x1dc6b1ed3e11346d350627c835287b4a90edb1b68f08352bec1cdb69a8db52a42869111ec494a92523d0225606535f69b10d1247b4d91e81b3c14a9aa2294b6d034846b21c954d833a6d62c31023a87530d2120487588add35074691ecb))))) (k 6 10 0x83b251d0a51689a3e92b4d19240cd43e84da1c99495024aa5c2963a2547da6a6a64aec5d52540992af)))))))
(br 134
(br 149
(br 144 (k 6 12 0x166af4fd511e410ccf4fd424fd6a99132752044e4f2b491aa529a9f84b886791b6ea5a932c91661375096f595b4ffba94d578b39fca4a288d1d481103a55a4b5429331d) (k 8 15 0x4ca2e9a9c35112e132a52cd3a29a9d664dabad149aa529116667ad44094aa91665654b28a5acbdf621d968f94585cfc51eba48ad2265754968a246a254c0c2cd3a4884ca2e0f6b342d9e95166a19ad6a51575c18f2548475832656a46ad2a98f2b3222c350e964d51189c9c5651146a8240932544b7265294454112946e943d14b6911136a7e4ba853a444bead2811d4a0a95522045f45510595408ea46c44409323aca43ad042bd9f355a8db1673512e59df4a50cf9491a52d345355b36cb38995d4d6c6b6d042dc8d94a6aa08368baa11a48d2ea5acd5021b48b9549d52d65274c4f339))
(br 59 (k 7 12 0x4844fd7327f4f56d364dd870304dcbd3756e06b32ec1ac7993a424854597a721e54521d674be2e25e90d0e1ecb14325450d4f9fc8429e8fcfe42734d8f62543cb068fae65dc8506565216583c92a9b486070b262296062067b2cca54c4799c97554642db) (br 77 (br 144 (k 6 11 0x4e4851029f97492ad22e9599ca944094b1d2642cc59252a8a04db428b325d221599fd34a536a344c8f44c5328ead425cf29f9765796ac9) (br 156 (k 7 15 0x45d31216a5976599f60b79494b594c606ba9e4a59767d9868729e989868fab665cbc50ad21e867a056b2dd59534a0cd4a094129e6aa6a948d3c8a54e8995a84f9668d2049948c4c295296388d204992cd31488b32953adb) (k 6 12 0x23e94c4cbb32ca894a98b6c19e98c452f4a448cd6262d6167dc9c2556a488f214aadd15294e947aeaa229553030fb4a959438fb42cb322303a58a2952fb50d5b32e5f3f))) (br 41 (br 194 (k 5 9 0x54cdb27c8ea4efb56c83242819b6b309f65a06619b641c4c4752f49df652d76619b74f) (k 7 15 0x1274bd21599766dbec97a2e879b685b2c830c393c4c4bcdb7d8db898bc4fd037d8b72be264721e8b90648626a1d9c85a2627c9fabcb77d82f94afb43d76619b74f1277d92f658cb30cdb8989f2dcc736cc32ee9f97)) (k 6 11 0xfb359ecbb30d1f10e61a063996e5792e5f0d66da168f2164fd274bdf65d9864c5b62f1b661a2625efb36cc347c24efb419b66189b1329c5e1d)))))
(br 142
(br 144 (br 87 (k 5 9 0x32467a0e5d88d27c8159d8464aa25b88d0b46bb11379d19249152599934d) (k 7 15 0xf4751b65987a93a144c53242ac2b52a4b8b3a24ac24c532528c9a6865a5cb78ff0733c3f952a5c382dea299534492a491de9070f4b349ca5d599c4c892264ba2d298d450a263515a99d5844948e6420d2e59951296c2a68c4c696aae88d16e4bb2475428972946a12e85ce89b29c451d4924bc6de1c5492f9d294ba3255d30e85a69e46da16999434dd07ce82159d65d0d3320c83acc674c8855169b3f)) (br 162 (br 147 (k 4 6 0xa54fd2f1352bd6667b0f4b) (k 7 15 0xfb47d172a2cca265489dc295e47d4bbbacc9792f44d67692e2c29632beba5452254d3445d852a5354ea9436c5999c43428674896a24a4caeeb3295074e8679ac67a551341d5f03216658d681885a0695ac8408ea3da0e59a6c8723481ac641966a7056b198e9aa74ce94a10892a6a22a929a88a45b62569ac0e5f3f)) (k 8 14 0x13249da5548f42bd029a92a4cd27222a6cfcaf548a93ce3440c5749d023a9324fc8740d2733d528524e25e8cacca5256529b7695344da969d9966da2e83cfc9d8c72456652a0e9fc0c59ad29fc9ea29d0b34c6568b8b0ace6a256b31cd434cccb42e7e30e792bc4dcfe06117c9a5eb35dd6925f3f93ad40ee954e8958ee8ca756630cb31e4854ba6225d524c56a08faccffa5acf2b0792d6b33310e54b2c4e883a144953552db9f88126452d1331c91599b683a7e9d13a52cf2aca26b58185a56a54acca5cfe4f5d)))
(br 146
(br 78 (k 7 12 0x2351130cc91862b2b31599aaa3034694a649e41cc8342cfb4f8a5639868729e504c90c4a6dc68a166aa94335505299c97d5c5592fa2866aac9a4c9aeb6c9f9974ad1953ea2b496a5466b2f29abe96a1ec87a070725d9295) (br 166 (k 6 13 0xb3922c1a5f3f09519d1a26279589925286e4ba79465550b47d324aa2e2a7a8a8d294b1324cf9fc842ecb32c4c990abc42a6a308ea52a62b8885a292351) (br 190 (k 6 11 0xfb755a45092a3e9e44c5990f47d3cce45aabc1b48ba56e10cc9e4db359cdb441c4bb321b54ab4ce4f257a34468bacd672912ea5d522468b345d5f45) (br 174 (k 7 13 0x9aac4694a183a62b4d64db1314a4e1326963852a45eb2b514b325590f56b510f24392a851292d4e159e7e57d143cae22d47d2366a4c4cf6497133c7d2c4c9ba8c92a88d324b1578c9236a3210da9487a151ac9e4872a321469211f6658ce6795e9fa3457d156291) (br 62 (k 5 8 0x5889f6494b215a4b4ce5451624fd6a579214e4f28d) (br 46 (k 5 10 0xb492ab54854515990a8aa8a14156da3c84a4b29b799b69e672284176819f8f28d2c4a5566426d) (br 70 (k 7 15 0x2d2b51692c58d4093f664da4a923453329a9294d4875ace49f95e27693a14578f21436d5e5555967e6d0afd0ad66a0f25acd551ac8409b6852d59210e790da1e92f3f5454552c8457922033f42812c435b6cd57119e83d643cb24a5908b51e521244a5a8eb4a8a8a10eb59c84099335655715647fa7ed595ea2ac6439d) (k 5 9 0x1295bc565a53ce641e6ca15e5c4b136e7ea19ac84ccae29094b451211e4399aab2949c2b5))))))))
(br 166
(br 162 (br 84 (k 6 14 0x13f2bc30c6d1754232ca5715044a90e3e84cd0f10812248529fa84312ec44888e48990ea092a889a4b8a2226621a7363275755453fa0941be89fd06d2a5) (k 8 15 0x135575295a430ad3630c91866b75166af30a2fb1f41d174466ab8d44639294444cc65b613a9ac7c54e3e9ba67114aa2e32d6297cfc184495a6c619eea0bb635d4aa12a385619aa3261232bc924529b664aba94a33694e89d12a9a9749792a8da8c3c9f8552be523ea8226667154af2ceaccfc9d1f6224d49ac447d1c9854d4398db42ccb99d8c7d61c95996858fb3f2bd622229d2bc88d446dace58a5f3f13aa8c3d1a30e0767f5d4ca44369324691922e8cd8d3a276ea2848d191469c250a329d9a95e2c499234312b26d93270a74afaece4659076d9865984a8aa488daa1464c9ba81b47da1ed49751d7312e64ae75308546ace7e264654d47523232992aca6a529748d2b291a88fb2ec3ed132548546acd5f21)) (br 144 (k 6 12 0x244a910c7fa52a9862219b4599b6638b1489535d2143c872b8ab2949628c993750cb2cd2eda9613fee6a3cfc3fc8546ac29496264abc64ae351) (br 156 (k 7 15 0x18e6dd7452c7b638ee319663edd44f8a56d96663a742e89a31d0727cdb4eaba311b6166db4e9245f51a329c25092f8c829ab68cacc52962c736cf26d1c23a984b1aaa8cb1abaa7e5788ca26b3162db27d1a2c6225d53f5443691a792bc949435d3aa440fa211b5291a46da268cd74ea0d23ac4e220d2369e54aa9) (k 6 13 0x4fd11070ab294c4e661b6baab33331d298fa3225e8ba3eb0ccea21865da54c727ccb36cb324483a3eb0d461e9d2e288a7e21e754febaa9))))
(br 170
(k 8 14 0x274cca528ce749133a24aa48ce256115e2ee9fa44b5b693f2bc57ad51a2bd3f36c57a7e9122657a7eb5ae95b1614651ab323288cfc9f966e10825f4ca46a953b392725cd4f614ada7ec2ac39d4e85994a9dbe99d53d894e561aed4415f6d5773a2bc4927f6d57672b0c849c96a1b481889c2175394a51127294a226d0c488a5571222b8a52a94e8914e44662252aa4af0da59870ce54a9d16657aa24eaa66da36fa29f29664a95c493a731115bcbc5ca7ae321b689cb26ceaaf293842ed0470a7481a42af4febb45)
(br 174
(br 154
(br 152
(k 4 7 0xba9b4492eaa8a06a297590a7e5d)
(br 159 (k 5 13 0x69d0e566e2679879dc7d033fc36e33074a54b2767093341d394eeb2a5c5d27) (br 103 (br 168 (k 4 5 0x16b392a442c845a8a28d) (br 87 (k 3 4 0x90acc90bec9b) (br 177 (k 3 5 0x1272a45995281a2f39) (br 186 (k 5 13 0x22721059974e11d445134f21896b3910a9122690a4ea91527d) (k 6 15 0x1e4a9159b2afe40e2e02cf562d9e4da709621e4bb130f25ad6733391033ec9bc3a14aca06a5e2561))))) (br 131 (k 6 14 0x6dce4a92156124244d6727cdb4867242b12b0e1c4a4c9908708fa792d6724892154dd48c8db10b1352d1a2264a90ec327dc264a748192b87a3e56571584c990d444aa4259976af) (k 7 15 0x1371347c89cec8cac3033ec89a96cb0a921502a0a525893a58c9d624af5d539214da13abaa73194ac46d846a2754533abaac2b5289132435916abea33772c29cb877a2e27912b368fa516e267544af11a70a775e55d894e4535852bd0acc44d3a4a55222733a8917a5a8a4ece14a67244e4f5b)))))
(k 7 13 0x2528ca8f63505991b6b3cfc9d1692a4912768223e9b464352270794a439d12490892b186766541488b59f93a990b1a523a9b494a345891a3148959908674a4695492123469384b15788d1b699504e14ece561))
(br 78
(br 182 (k 6 9 0xb5286b22848d295116d93f56e9697ce44ac8fd9d172a4c343939444349924cca5b66152949d1f5a53f4465f45) (br 190 (k 7 14 0x384c91115877a234c91aa1e1875b5de4ec29756256152d442273b21d5f3854a44d194bd66276db44e0f391074a51926a94953756c4ba56d2910892087838f654ad26956541117a09690f43505421aca94e19c89aae6549294bd6cb325245d0e7091b07889855c53345) (br 186 (k 7 14 0x1391c288a524a9743110e31a52a95c412a6da1cb7288513495b4fd072d595648692cee22235f0b4ce8f26d9528733b395288ca725aacc5d9663d96ec72329f40dc29491932464a9487861a2a329cb8529de8e1654632335f2a4b54a75b35) (br 162 (br 214 (k 5 12 0x1275ae8294a0e1aa324d4939d3021226d256b2b8c4421e6a52d8499) (k 7 15 0x23e93b2a52c44c930a0cad26484ba1d4b414a44e54170992466520699cb634152959889b4311c23ba520ca321a52925ee129672384c9249394a551de894a34e13250a4bccae05bd8892fb0cd57126a2e845c35ceac3415c51152a52a909a9c22ec441de6a2eb273a95)) (br 214 (k 2 3 0x10f4fd03) (k 7 15 0x1071b663a85410e13c91b611369fb0a83927b0d4483f5443c83e44c9a8f2493a3e89e651932257ce145eb21ff0706a852825091b396244da5683c46a38d142b0a3244d11a8e04aca32385953226494261a8ef422ec4a22b0ae34152aa4ce99267622b088d4a4a8c4672b5))))))
(br 70 (k 8 14 0x45c4b1110f49d3f2e91388ad436d22851227927eb6aa25a8cf4fcb349d0a2d4a5b0c84578b336cf22a6795444a1e58127e57d94567329095959d0f949436d3699905f61567acac2c4a536d6856b39062a8ad22485ad44490b5446a2cc893354671a9c81dcb39faa257a14499082c5a13264270a539d242c0b625ae341896b1118d90ac7393685890eaf26a4ca52d8cfd511359f935b1935a895f8d48d144e56a12267123511624aabe8a4e56909f3395eb53682bc93a26b340cdb3696b39584f37d) (br 182 (br 168 (k 0 0 0x0) (br 162 (br 46 (k 5 7 0x3690f5d56a9099c368aa9c96b631176d9625aa5e4d6433f) (k 7 15 0x4890a65324b513683921d88a92d5211c39924258abe721d4a11a4b132454d04e10d2a09c339296ea294a12ea57d04c9889b4244b548511125393694a0d0124ea854e57d2949136ae21d4a554975908f44a4b13842c55f39124588d24e68252dd421d52189222ac44da4d)) (k 7 14 0x508ca4fc99c7c8bcacfb26695a530740caca770b49d0f3c9b45f541284da16a22252a0afa509b4ea912b297ac2296979b672b50af99e94dd442e74da248409b4a514a9fa84564dab59cac2102136812c529508815a9b4bb21))) (k 6 11 0x24e8799caf1e42bc796796652a0f39031888929c833c44691d52929455548bac442a9d449265222c4b52a55f45)))))))))))
(br 112
(br 134
(br 150 (br 78 (k 6 8 0x2cd3f0bb452341552e59a7f3512b40cfb9f92b26cc3599d49f92e44a1442a224c8525451121499a3842a6cfb4b93d4bf12a5) (br 86 (k 6 12 0xa522497226cf40c51b449287f0c22ba8c9799ebb5286a2944fcdea5936a32bcea3fcc887fda48206369c4820a8b6905439a0a950a948cf56d3f373412af299a9b430c8933cea9a8892350aa9) (k 7 15 0x75555251e4a0a6a4d4f2604b6b029eaa2b29e62232ab2c44516226d2a897da4b4d0511697126045f9e64a14659c9450581495454d4ba6d3082e98532514c0e55352da60752e4b320a599a8a6311196638daa8ada15c4157cb4ada6d554bb8954a945f8368aea32ec44d3695b2c5198e448c253996d109b3eccb89b3c3994642d0689afd4a85))) (br 162 (br 84 (k 5 10 0x12b3ec42aea56a3a9aa232725e85a86a0a6a9ba6295c0c9792aa59470f) (br 54 (k 5 7 0x10f0f4a11439fa06b195e8d1115994a42cfb9f832e9a52cae1e476069d) (k 7 15 0x144ba8428895a7528461a54990a23a9328d0622b475b49a42fc5fa549d50868c0e82204d152cbf46a144b8468fb40d2acf4c481a5d0a3d05997469228ea40cd1429249f92a51a1e818a6cbd3d28c954e95430cf65992e2654a4a881d050a61))) (k 7 13 0x475552ea85254235314293aca92a21e9fa16aa2153d5554a4fe9a13a4aaab2743eba0c34ada4ad40eeaa90a14fd2a4694a5a4890fea54fd3a4454d5d5253c8cf14639cfd0a4ad4326aa1a4e9d878b2cac9595a61cd5374c60751)))
(br 146 (k 7 13 0x5f6da1e956cb2fd3d2346193e5989b30c4dc2d8e11a4792eb326ca311a4dc2da2b516a0e70b216a34ccb5638b547d1959823c8321c8125cdaa5688b33451b2d16a14699cb5512d58e25acb040c2d3f96a8cb568a143ec67acca88f2c35aa549f95e27eea34468ad6a29c82d6168fb465aad) (br 142 (br 90 (br 159 (k 4 9 0x4dc0ca32cc51b24bb166cf31cbf) (k 7 15 0x59d3d44c68abc332bccc53d4a52f26294a7b6912a4da1763ba911ae9e483a748fa166392f67ad22071328d664acbf98cb45598e618ab1871740cc7988c9b0cbb11a4bb4567330959a34b4f52f28d6727)) (k 7 15 0x20ec3a7f45169549a3751535d03aa6a2912e6510a4aa3553512064d49559b0a44a0ea68954d497a7b459fa4e614a93449521488cd71a53483c0c85a5e83a073f49eea32ca2acd8541d4d0a1a6d2b2ce066598e5da2f3f16727ae93345c99cac6492b3fb4a744ad033a8cf4fe6a345034ad3f27f35186754e8a919e81ab50a2a442a751b2d)) (br 90 (br 158 (k 6 13 0x444ad5d48892f4c6eb034fc1752b584ad89c9c6885395b55d3f4d9572b85a5e42d2f949fe938b311161c0cd135a68cac7fd76272d) (br 162 (k 6 10 0x17f632bd3f254baa7e57db42cd076194a4f99268a74819f65dab49fa6e9797e938872fd434be3e2fe1630ca34be1f2d) (k 8 15 0x13147d2758483ce4959769f9662cd07618b3689929d19e4ba629fab49ca7e879038bdb45998e5d9864c5274fd3356d445d986093d8531ba95330cb3b2c4461a6659c7e963fd0349d0f978d142cff49c6894e9ac3cbb30d4614aa329c9b0813594eb312e25c9d4ac9b59b0c2954661a62c90994d89b1ad66c7097265863989959b3e262a49b28cc31a295c2d1331d7f2d256989334fca5c0e2e938ba9f4ad67468897619f659ccc2758663c0c5999f278986198f3141ccf878c94ccbf4acff14e618a759a626384cb0c732cd9e5fc4c89c9c899470f96d7494861ce55d4eada267393e90b47d0f21f2f1a299a1e5d986a318e9ac4c9a9a22fafe5b55))) (k 6 13 0x57a16959b4cf30c44c9747d4a1a8ca26ccb2c4a692e6494aa34295e4eb441468568a044fd2b658ab26caf679a29f17e34467cd6264fe3e4d61ea9)))))
(br 104
(br 134
(br 90
(k 7 12 0x27e25ca589a569b13f295370b03192ec923443a425fa95370308f52a7e678871ad2ecb272928871ae524d4ea0f297a0529a08cf8e90333d5b88839a068752a42ab075558754f835a2711227294751a4acfb40d2f44d021022ac4d4a47642b30da4492e8e9926557db49660da8ea1d172ad4aa3)
(br 86
(k 6 11 0x9b27d967da06559473f26a2a8699290a97042a6e268588581885234a92649765956cf0859b5419692da8a7232cab28e12a5)
(br 82
(br 84 (k 5 9 0x4ed358921434da4c4a9b4104182a6d1d489a0ce4a085246c4488a722a92f2d) (br 144 (k 3 6 0x1a50a25caa8d3252d) (br 132 (k 5 7 0x1514d52d1b62d32f81c941fd3a1884d974db4d29abe8da40ce446a5a85) (br 66 (k 5 7 0x1510068a8d1595c54da2da440ea229a5bd16d34124e44c5d67897438a0a4e85d45332d) (br 48 (k 3 6 0x1594d672a8a5a9d) (br 42 (k 4 8 0x96b13810c421696d05110eb354ece4b8ab351) (br 78 (k 6 15 0x4d41fa9b8951ca2d285253511aa85f43d2546ce4565112ab899ce042bea6b1285a8f5928685d06736902e8ea7f1482a5c51b5103faf90e4ccb497) (k 2 2 0x20497))))))))
(br 66 (k 5 11 0x752649092d20665a175525ec4e152594885cfd09a6867c3d3f4246dcb66a06254d16228d) (k 7 15 0x9915143d3a13a514814895339625119aa344b8591152232424566448b28d4ec9415f36e7335325891554a52264a644fd3a54c451a551225488a5353f2cc4c966554e83d9669d9a9742450f22244571a2a1e554682fb0942e5288a364a6d19e2a9324f911549254e4994884fc4c44cfb17e134d216246073f21e43c9146a8243c914f932b34e9027505d549223c859cd455264599d53a7d)))))
(br 90
(br 142
(br 131 (k 5 10 0x11b0314c732550b48490840cb5474861681a8c89b2c90946b3) (br 103 (k 5 10 0x4b296867daac730fb29d570344c4892e4391ecb08d27c912e86a92a22b3) (k 7 15 0x519371340d21266a2a064465a90a9413648aaca5235892e8b0a346a49e222569dc9d5d515039285d444938d53d13681c977a2269ea428d242ab27f5e5750351521d0acca1a6649ca94cc90a8a97a3eb39589b50ca2aa6065d551486173f)))
(br 146 (k 7 12 0xcb097659567303ca429f9cc6365d0c2768bc2d4a4d52955a22a320e5f90f4ed0742d2765ccc5590714c631cd1ec58d64fe864dcac4464e7f8ac9e52f4865641e764d5114a666b31112953642d464456703) (br 158 (k 5 8 0x50490a1689b251124e9f9274ad0b44ea2aea4335) (br 162 (k 6 12 0x89b254110a46ca489a4e7dc4418ccb2acb328cfa25ca72cc9b084ab35294c453946846ce4c912494a73114e93f41d5b35) (br 170 (k 4 8 0x87d75212bb512bc909f47da169d0fb93a772d) (br 174 (k 6 10 0x127234c9444409920f651c4d27ad888a42ab679138392741e7e484a30cfadc4cad99e5593490db56735) (k 7 15 0x6756d0ba88df48392ead17d46ada33aabadb5b12e529fd2f4e89faac9b28d5b393129c8268caa5505711d4c9584494e93958449be8fb56d44236db2124288a0e4d5517da062d299a730b2a4a08a354cc923653430972fd965193659cd452992296835189ada1662054a469924e66b1326a44d6164a8f2913589a5f0f33b219d895a1f112b695c2c9ac4e4f2d)))))))
(br 142 (br 82 (k 7 15 0x103134312e8ca234b20ffb93a9335113685984194c9519036392e585254ec2456ac24b84cd1c974ecb44b462097568bb2d308aa881d55755954dc4974ad2fb25849b4a3946176e626cb74b8849327f25cdb2125a84a424857d0d2a3cb5412837510b120dcdd49daa8ca46947a08d3512eb210d32d2e92d62622a9) (br 144 (k 0 0 0x0) (br 74 (k 5 10 0xcf1fc615c5412a423481969e50921240a441750e26d3f41c976484bbecdb4f89f41cea9d) (br 70 (k 5 10 0xa94b5091e4517329a945488f25492507f92a254da8842e4bb94d5451361236c88cd65a9d) (k 7 15 0x27e81264408eb090ca1289f3aaa449cc94266a228871bc9f0cac9312b8c264a4953527cc9ba8505595c46a3288b254d6a212ec9a29455d5511074393eccaebb9093113a875615454ca74516123a83fd15351d4a94253a7d1023492e4c88399e649e4812a66a55485a64db17464cd53b2d))))) (br 86 (k 8 14 0x2052926461234a91324089d589922a6caa691b451466d902a69564684ea6cab58932950de308f25b885a4ea332cb7588c94a4d21970733d0236d1a851023e8d243d6d42d273696550571282852a8a325c853094d84a944199655884a949733e861b48199697206cf3593320c52a8c52c0c52b6d1e0cb52a7e8392ea336d338fc941a44ba350a4254a33ca699e470da679ac55946819b68f92cf433ca59c927a8a1215665a5c65a1655a1289c1c2153625ca965956cf09b20ccb33c8742a965b35) (k 7 14 0x4b559041e768fa4e7f31c97969b44fd8d468c90f5699e8a8a368a4fd75504da19f47276552049796a1450c7b20c736d86d5187f4d43d25d565990b0fc2acf52d25d9606a59a5f653260709143cc97dc08c232428d03209134122e4391721e8359536a22e70f47d8942ed228c832cca69629ac2d038485cf3ab4aab174ed4728a7fa4f410ff3517d555bd0f53dac8a2319c92727747222559692e9d)))))
(br 134
(br 132 (br 86 (k 5 8 0x4b94a25ca589a6c4da4ea31273699efb0da6794a4bb2c3694ac3) (br 82 (br 76 (k 4 6 0x49c550fb40cfe5d92a9b) (k 6 15 0x44ebe552769ad8b129b0ee9e84ed35894dd0c8d4d52703c91a552769a2124e35055c6b7a96a8a11a5d2d2969e53b25)) (k 6 14 0x971761ecfe2067f1ccbb1e4be9f92e951841fc8d4d5274a9b41fcf63ca7e1e8be3691a7512a3ba7a659f4468db49c4bd1fa6933133ed033d8fb14636c0e7e206c332d2e9d))) (br 144 (k 6 8 0x674b4af8ea678bba69e496a7e1e53f92a9aa50974c87fa07253ca344b4af4fd3224f2f3fd4719e52d664ab5) (br 90 (k 7 13 0x4944492517e6267dd44f65628d1f49e161329b26aa325ea1b2e272d09eb0ccb28e4e7dd749aa4ab49255d5699894a2275b294a0cc65b4b15e5053524f1196d1410df63da1610e3c98d960eb0b3ed473f256519434ad9612e4494a9b236270f1759a912469750ac592624492e52932c72bc9f2553612a9b1fc98a7e4b94b3542d464ad3744d8703) (k 8 15 0x4696f3f1439293d4ac3cada7f271711b75f206cf4a85da564a2e89b23ca3224899b69aa54ea3e82a8fea329c99615351765186780532953695743d694690b23446c441fc8d568758896d2364a79264288ba605355c5413c8624c9554a295350ad2654a6d308954953506321d2a92a5d6924a3125d4aa2421e8253d279288788932a517695a9e81cfd3b2d09585a5ea0a222b5112066a3e8ad444995291a564316c58115da0af2ac8625e762c0cfd6909b8198665a5caaae218b0212e61c96d2a5125a196eafa6a9fd353a4d4a692e5287b294972aa74c345))))
(br 90
(br 150 (k 7 14 0x21689a6aa330cbb22641cbb9a99e954fc5395e1dd1f1ac8f25c9ba6d1342ccf4acac9594e838d654d3642d4689a7c1ad3515b618e69b95a6626d338589aa6ccf89b1c3f8c6858899655511c449ac90a27314d84ba349b4d58703) (k 8 15 0x19695c9cc74cc65cfd0312a40dd48889728cc332d5a44d0f41d3f49d3a41eda4947d99661ab452a36a3350b695e9fd8575109874fcaf2064f92a8d11aa8a7e5d92c841f695566564fe2e6387da6c8d50e062b2b2d447d5d4af90887a2e83d2c81a2ea3266659f69fd9c9899e9fd65219ad7457a6642aba9092115e8d15e7d27e99a069d92d542050e2065e27e9d4a8ad5195d9096d57442a346747d88a7498a7e7d9966199ead9ad1483a6a26abb28d1326ac34a8da26c7b28d134f89b42d1363cf431c9f45d5db49695292b45d5d989750ca068812e89929489b68a298e431ad44296a206b51ba8c4137752e92a59435b090a792be4222f6933e4e58c85a5f434cc8ba424fa66a310295b2e7e131295073ca7e4e95e9b0954d89d3fa16a330e071d))
(br 86
(k 8 14 0x13f5a5128392e951b58514d1b7694491740e0e40ccb4bc948392e9393f615078ecd41ad364a99e9894626ca332d2e52881a2665a5d3a33c7f12e9d30cda20665cfca533e6b4524a49498cd47d8190341867c95f6899256192544c3b9031765c248993e2275b23a9aa8f2b42c2391398a6e0613e40cd41d52985a66c721642c9b11e8626e89a24973595142e63035189d1b44493a848da52b1c4e8db034d5861b4a515cb112a216752c4da528aaa314a610da98a4aaf08f42cda1d49b2fe0e1d4871b54a850631750b3693e9d6d9250d4a52968994b3510e428d64eb6d972d)
(br 142
(k 8 15 0xd45d0fb554654dd343fa5a9912d03496d345d10e3edd6427907d2ea7990b0a9a92b0908daaa82c298549c8d96aeaa29094c8f226535236425152da6a226d12e98a0625a92a6c470ce819f67f63843a2f7329b8951db68528a1369391aa52066193e65a5d072c820f0349c632512f450a3819767d8896d98e850cb36e7e4ba0e45ae933424db07b5da06519b73f133a8863d44794b67e16f3349d2db4a244ad1740d86970a3a1a328592b42cff074a89fa9ab4d145d68685a4ec2a8a426329511185a869391aa53689da2ea515f8199693a2e85a773f2064ee5a84c1e6a9d)
(br 74 (k 5 8 0x2883928451a6974145033f8f48d0bb1d65a468fa79) (br 154 (k 5 7 0xbb1e4850f2a886242a3499a7e81a4e31c8584aea9d) (br 144 (k 5 11 0x10b4ec4292d30a7a3e92d2a91a45e16db10b968fb0310b30e7a42e5a3eb1c4b53d1f48d3c8c29f) (br 34 (k 4 8 0x30a9dae29d13aa8aea5513a611e509) (br 14 (k 4 7 0x5950d1f151b8b5a31f32274ab450c740cb309) (br 194 (k 4 7 0x42a8a42e1236cc745c8e2a96418ad2968f28d) (br 214 (k 3 3 0x595142ca1285) (k 6 15 0x8d49caca7b512dadaaaace885a4e5996b7a2ae644e8ab8d04da16158aa9d1f4b2615d42c885a74c36918e40cc72ca142890a1368591a9d2c85453a46dc4aa13a3e964c345206206638c6e309))))))))))))))))
  · exact (br 129
(br 112
(k 8 15 0x94a720d689a3a612c81cce459475022b335504aeca42c9155a6e29acf494c74f24bc40c5c9e8f31d4cacc2967a184712c49109738922399484dc753d23a9ea7eccd15815a51506d4553a9f8aa57ce4920aa57abb39564b24e55d25699917b4ab33d474f2d10435d45990279154ba5785a269292ea550b39a9e4fa4541ec755998f2918e409e53aa10c2c0aba509222846d234752448127eccd1492b493726d1342d0f9c9134f532ad)
(br 137
(br 87 (k 5 9 0x4d47b2cc930861ed831933b3593bad929265269b234b7) (br 177 (k 5 8 0x318992958e5ba6ca1936b312f2b54b4dad6ad8f693) (k 8 15 0x4d4519fc7b1c4b308adb521345393589f3f95d49a6c5295ab70633eca51cc712ce86132649d488ea41d64d7d05594a5e95a42a14d8678f7293266a2956f7505f92e967d8c64696e27cd131c265baad94a8393f752dd362dcf61269b4d48d598b6a6a9b1367da4cb7d590c9a82ccab35235264d48d5186b0f2934d93514a64a6a9b2b64d91a93218935be1c4bd1d4ac2b56683ca47d96650e5d362733b45d293266a2950714a4dace860733b91eb327ebe2956e9d)))
(br 142
(k 6 11 0x27e52a2a9b19f2b22ab499efb41c4895e41d154f53651ab4224994d8fe4ae169ab7485a6a5b84994a5ba249126536455f64d546bf10244849a43292c63ca4a9da24994da6ab3)
(br 157
(br 87 (k 5 10 0x23cb706b56c6d9a96ea3a169b11a4d536b3136ab) (br 72 (k 1 1 0x9b) (br 67 (k 4 9 0x4d62a1ae5697a528b93585a429b) (br 62 (k 4 10 0x1594f4a34be2a8ba5285a429b) (br 57 (k 5 9 0x8d174dd2946e864c552945d0b4da756325697a528ba173f) (k 6 15 0x564a51660c7994da745653a0a32050b3b92e3d8fe9d52eac45d2120921ac94b871665b92e3f9568590b4dd8c4bd3694a2e85cfc26e2e97a569489b85a1e909545992b4bd2949507485365f))))))
(br 87 (br 172 (k 3 5 0x6ea6ca1136bf222b3) (br 177 (k 3 4 0x28a9b2acb3) (k 7 15 0x649229b41cbf29426cb3164888a67245d0742d2b4949213559a84912c65242d3264d14287454d91a8596f951454da165be2c22e9b6895a5097e83967810a353d3642d7e50d677722a45d2b42d153268b6d))) (k 3 6 0x8b8aa9f9644da64c9))))))
(br 125
(br 134 (k 7 14 0x26cb788a4b311359796398c4ca4a5264898ab7639c86ece4f22cca31564e5493cd8ed2344439564996e8913643b6248a64c90874487224692648c42855b44875599494d5ba79ba84c9573156cdd0bb4d8e6b3a8c9c8592622499324859772753d362fca1c9c93a2295d3d2249d4a28eafc9d354bd2b495ff3f0bf28c911933593a6ea9851cfd377fa2715) (k 8 15 0x455274a51122294a268f9518a9154cc8ec9d75546924551d49ee2546ce1569b136a1386ba26339225290ba1e5c252c7c575c27fa63112629394b159facc4dd338aa5293a4a8e85693679276264fc8a9e58952489a4a88a2a50ce489ca567350539cd338a93f14333888e10e14c67a9ac452749449cab3ca8a5fa5f1d0f22797f1559cac93a3ea2a228e9fe4c4ff475150ab3cc9ce6c183dafcab156ad2866613731136ffa991da18a53fd6613593a2a9b89b1c14b3d93a6a9484fe72bacd43264ea4d7464d1470ca63e829291b4649122253a16735414f2b1cccaea6b27898b4a72e126ca526aff514575c27fcfe222a2a2acca529294a8add33e3a1122ca726499c899fe524c98e9223ff3279136524c99a8c9585695264e9d04de25793263aa29fe48d4493cfe2ad1))
(br 137
(br 89 (k 8 15 0x27290d2c49ade8fa6c8f8ce57ced2b26a1c31f9c93b4ad33ab9695d4a52bd39a59494a4a4acaaaa67110f7054d64e4d5278a92787d6c8fa569daaea5a42879690f3752931543eb79d22a15e4e924316c4615a5212c849485324d49b0b2e1126a1136999c8f4a0854d3bbda6c9eb85359c89b50ec61c3395d6ae0e1456b66b163ad9269b938579ad3b99a1f2f1363a9264283e8ea2ca6c3aa4c85508c24682ca748523c8d38830a4259664a4de56926a46a4f394085793a4994b271fe35a3419d2635a6d3345) (br 81 (k 7 12 0x44afc9b2841ed0b22a9bb1889295154e88a9f4e12fc8aa9693a6c733c8b74ed7b45d6757b443c85357c845267290a4e8a95b4c43dc9d5752d2143eea13668932508f33943d15b19214555f0d0796886e9ad3a578a6384535691e9f) (k 8 15 0xe11299aa4e469c2344ad2fcff4b0b727cbac34af3597f5b0ce52d5ead96c68a6a224dd638dd86c2c08d2257e568e2539b61a1ba52dd56927422491265ba528995d66339515212b6958e14ec558e24279125452eb390fa8fa1a57c5436abea4a3e8aa3a89242a56891756ce14a4993249095b8aa4e79086498da98a0e1386b10c931b51541eb6af4fa6c29da23ba42284a71fd3e2428ab4477132649271fcf22f6a5ab66b1e49357a7d367b)))
(br 133 (k 8 15 0x5fa8c49cff448899ca426489fa4ca327e9b295391465da565fc9c50d2751bfcef0d14e5f9272fc539ba5fc8456d7f17519214d4e149a045b91d384af2953f41c3867e4ea9d561cc7fa4cf62bd5b0778e8d71f2fca7518dd1446d29495aea4156e3aa76b491f43535a8cfc49cff4494b3914a6ec8536d12864493a47c3ca3e90a0a9b0993854a6e912bf4989b2fcc64752735893afe660273ca3e82a6ce609b5fa4d2b1cd333d82252626d1d384c621e66bf5d88e9ba9b2b556c7) (br 149 (br 85 (k 6 12 0x23a2866b0c68f939278ba1e4760ed10938c61e6866b6891e4d95a53a7c1ada24495a1cd36c7090c9d595151d22536528a54c88f9e56741d3d4bdc2b3) (k 8 15 0x2949d0e62184ca1cc6bf13331d0ead29c3fc813854e9f0bf1747922e2276a38921998fb270f3350f244a8a8d529432345653956c533c8ac9e499a593356c4e9ad7e2653947643271213891b075789cab2792729acbc2ee4e1e6a3217f846a966b11fac8a6790774c94a3992747942bf1424c9fe9fcbdc2b30ee6393e4fd294e42ed1f2664e70a734b1124ed64444ea28f274e5312635b4751223576bf1ff2f1393a9765d27698a3aa2a962fd4b8f9594e433a249993899839ac94a7235a3e5dc85669b)) (br 153 (br 89 (k 7 15 0xa3a748e9564e49e864e4799a81be4e895151aa523a8a8591e497ce52925e2e4e549264a5d84bf2b63e1e48aa652983b845cd37a58963d8990f294dc42d89c9b8f65f8b5d9cd6cdb1627a6ba1d162e18ca2ae3279d8a493294c5eb656d3b12e5e44525484794a60eaf0ad4c9124852f9d97114d459ba0ea1893b3f054beb6ff) (k 5 10 0x2b42764e24473294a38bafd070915fa0f2129c9f)) (k 6 10 0x6b5fa0e4d9ba649dc24e892654a2351f265c22245f14a994d8a77facc5393626567210e1265664d94e9f)))))))
  · exact (br 90
(br 97
(br 95 (k 6 10 0x1335a53941c2195e99c541bca124d022649124cae26c8fab72b19badc4d1e39acc2bd154c8913ca54408be59a0ea9) (br 98 (k 7 11 0x23d1341c9ca8699a4e771338a9174451fa59279792d52d338288aa6d2b2530789acc21e48a3c73204f2474aa578794ea549ba1e83a56889754e49caba255429d89858d64a7a6f2f44e2a44e3a12e4d967131372f2c65b03) (br 86 (k 6 9 0xaf33c25b1367ab703254196264daa44a91d5489b15e9e92a54cd6070710226b134b52524898a0f1d415324f42925a8ea7b1394952b3) (k 8 15 0x12b22b070fa9e9dc499154392ec709e9e49d898971139aa060e5d4ef03137aea0a83a8a9eaa48aa4a2a44695250932499e67a14c928df2b24e92a2f3da584ec752d2569bc5496c7d252969dc5ca1c9e5e41d1754d4b4ee0a23a96a049e8ce3b92ec71073d92e9d89acc958ca8398e8189a31c4d9e93a13b50d1749cf33d52d050ee83a571359a3c548f23e93a22a23d074e8c2498841c4f2595248a8f299156a959a544558e27a639e44b98e8aa76062ed5252d2f415454f52512f9589d89c544451d454f21e5294753b0313755e26959134ae3e92cb5669b))))
(br 95
(br 125 (k 5 13 0xa508997c489dc672bc498c27b28d02234e649c89a4d1eb30a52cc7b408ca2ccb147aa4a291e95) (br 133 (k 6 12 0x18d1310247a5225a9f9b44d9ec5265a92a958e4a907295a29310204b509366d638863da565489352aec9f9a24b652a3) (br 93 (k 5 8 0xc749d354a459cac8fa3aa909b5992921c732a32799c5c1331f598b3959530ab454de2f3b) (k 7 15 0x93ac61ec930ed0757a044764e8fb1d2905f40a525b1cc20a8ea2a9696d26318e625447a52b33dc4c8394b4a4730e6949ee26a308b90e7a2ce5a31cd18aa6c24f4540adea9a52266b3899373b0a931c731528f0e635a6c56a84950771ed024d91f41d1e63a649ea5a46a95672b))))
(br 99
(br 85 (k 5 9 0x1ad034dc27a792764e0d69e8e727959fe4751581acc8fa1e3f8b34550f81a169b) (br 93 (k 4 6 0x509dc6b13a4c8ff49acc9b12b295370b) (br 133 (k 5 12 0x6b4f49523cd104b51d3ccc499629a24952d2754a4ba6d030738fa567b) (k 7 15 0x1f44bad698a2a6b2547723c8e98a2662a9b0d64f5368aa8445536730a8a3c979e9a23b88bace9ba4cd64f4d1a58994752d4dacc4c4b349850a5d150ad92b1349accd649d173fcf733040a543ca7440a849b13aa511d4b7129959cac3448f4dcd64a8ee3d9151e43cb153626c9d4f515509351294d49b4be272d5149ec5c498952459e26d331d4556703))))
(br 100
(br 93 (k 4 6 0x14a8a952a745c4553ec5) (k 7 15 0x2bc5392a5493d47440a6e3993b2d49da28a91d8bc4c9691545e269b0b71de264392a52cb712a7b42d4e25e4a9cc3189a3e9156892a57a743e9953613a8ec4c9542c4e8ca9b56c0c4da0e4d51d4f5270a533e5a9ea3a93a2ad145e2613a5692b139984d47b4c65a8ac4d4e22b1341c2c2811e63a4693aa723a9aa543993a9b09b96a6e41d3aad81a8c1b51349d1f9aa7a19e4ec0d278ea4afb))
(br 98
(br 93 (k 5 12 0x26c0f2771047d4e8771ed22569364c87949acc4e47f96499829292650e9f) (br 89 (k 7 14 0x455251174c52d476069592b4dd294ee4e8391d3cd2c4895a23a794e9364b99e274ad4b51d4ccbcb4a924744d235329524a8e8ad12b3715a83a744ca22ff99c149aa969395b968959b90754d37479351e4994e92d7f84088129c97234ad388b23c9372d4765313) (br 125 (br 77 (k 2 3 0x92a3f3f) (k 5 15 0x15b33d1d2233f0889632912dad99e82c4d274753e3c911415274755e5bb44954ac89a3b03)) (k 6 10 0x33ca70ff0ab29298fe9f255171a28bc2c6891527c6d2551789a6c44eb633caf23aa7a5a1623a96ca439cdc4c8f26523c9d4d853d2c9544c27c25a5a5e898ba4aa6cf703))))
(br 93
(k 4 4 0x1f6a927c8f9f64a656b3)
(br 91
(k 6 14 0x1131272d2ac9b47d0f4ad03494409262f83e95a54cb5397d9362b51d81b0a9703ecb52f6907d61672b4a9254a953f20715)
(br 104
(br 138
(k 6 10 0x141584712151109eccd2f81897c0e76206562833389ce481a5689e24599264d94625e9d4dc813fe264b444d2f96a829e8ea489e60769)
(br 146 (k 5 10 0x4e44913959a0e9f9e5292529326ca3083d4cff9c8923ca530b) (br 130 (k 5 10 0x1e4592a4ff1491665a93a3afb1029b8a4a05894dc922c9522cd0f7fc4c4d91d49d56beadf0b) (br 142 (k 6 11 0x3113f5553dba8ad1c68a6128a91206998308ad586932d6794f4ad0b9f8a344e0e4922696a8a59055cb527678a344d664de7e83aa48893f546f279) (br 158 (k 5 8 0x13f25214a9d8989f99e3917d9c9247917d42d1394aa6232d) (br 162 (k 4 5 0x12b3ec8f92915293da6232d) (br 170 (k 3 5 0xfb2168190b88a1f2d) (br 150 (k 7 15 0xfb50d2b28218457ecaca8b39a92652292499c84e66a9da053714e4f8a329d9f291c9614e4b23c9531303eb0aa39ba5e152fb2cd37998a329c9b26eb333d6929f3926ea989a4e44e5711286b3a568f92b44cf6226a32ad9e1654b0b1568f91e4b855b0b3911e8fa56898caa95299f0f) (k 5 9 0x12747c2953a2752759c4c10e9d49e269326cab166899372b0a329497ace668fa4e9fa22fb)))))))))
(br 80 (k 6 10 0x4a51554cfb4ec27f2954d1549c0d2b42c89a7e81a8c24b5d1f451a0aad4083ca0491495454f652b3) (br 86 (br 85 (k 3 4 0x20e87c0c95) (br 81 (k 5 8 0xb694a76358e20d697a772d415031322e9fa070b) (k 6 15 0x12d27a8e8b39696c6b4ec47cac89a3a12996ac69ec4d0f4752703026e94cd5272d40d3d89a0a928938e93235bed0b))) (k 7 12 0x5152625c9127c815588151c0c55a272b14649aa48fa3a4a496a0483aae061334b22a9aa3b2f14a9493f3d95895a0e3ba0626b30ab18c8181a5654896a573d20e9dd2cfb1434ae064f6b71303bd6e2683a870512d81a8d668f0a2c749f9331581858d5640d1e40ace56859f695)))))))))))
(br 138
(br 129
(br 98
(k 8 15 0x3266f3545d474fd334c431d6195a7688a2e9aa62117bea74a6d85530b0d1d3f95c34f21e4435693cacc9f2849da9cd75922e22e7b4ec95a628b4a84aaccd7672d6bd94d4c53f2d3452d2679865995f6131e5615e8b5ec63cac5792e639ad3b13a63acece0f69da9caf26cc331e9e1929ca746d1f48d2629ac352d9bcbc19ea731cc3a796f998c99b90d1673731e5e29c5ba9830afe4e51accb169d14e6796e61d4d379da3b1326e27e6da29453287921445922429f42d4b48d4798eb1)
(br 97
(k 6 15 0x12f12223255424792223aa45424da5425f09225192128cd3484884534f24493b2ad2f848d425f094669a492128cec43c9124ce337519d704da44d2f40a7b390f2349131150a744e92ac9)
(br 70 (k 3 3 0x284b1136c9) (br 103 (k 4 8 0x4ac732052a86abca70c7508c712263aad4ab3) (br 100 (k 4 8 0x10d4754e26d3a429a2b70a11b53aaf) (br 104 (br 74 (k 4 6 0x2dca529caf23c3e91e2a93ab1) (br 134 (k 3 4 0xa0accaf212b7) (br 91 (k 2 3 0x449327d) (k 6 15 0x23c9b2c208b37936a344d021466f1756244d26b30a32749159a945296232a9c514914e8b358aac529364bd135992b2ad62c706f26d469e9265289d58abc2956285)))) (k 5 9 0x958be4d94aab084aa261154915281d536a14eacc95956b1)))))))
(br 137
(br 134 (k 7 15 0x192688bf2dd4b3d4c4c518662d3c2948517e61a5459b165ea992f53c959e94f54d7b5463e2c72f9b95757cb1cbd3798d041865baafab1666196f092b231593751676397d3408153966c53441fd8ab725665afd993c892314d2296120e295274a564cd413e50a6ca52cd8a5198e315924f5314d596ff) (br 149 (br 142 (k 2 3 0x13731d61) (k 7 15 0xa8b1c98aa28113d2cea69d2db9962ca6a7b61187370c33449cc65593253acc9193258e9bac242879464c94a939564c952cd44a98665966166a715ccb1fce62c4c932c5ed66c34e829ea667acf16274b330e6f3b)) (br 104 (br 98 (k 5 6 0x599ac275667b13b3b1274993a8b25e9b8a5639357f8b32953a9b) (k 7 15 0x2c49112d5ed67268cab6909265394d4fa4d67aa50a323e9b5b9625fa542767fa5f691164d9261bd5c574762a91333245661ac7726c56d3e054deb35198b47d192cc3b9363e966a365844902b3528359168ca049f2954e1f51f24c44932b3639929d)) (br 99 (k 7 13 0x26a48ac42651958a74584ee44a7a9aa95668b0499468b3252a52afc2fcb345ad6c509cad7355c4a6d7542428c36498a6b0bf2149d2dd4a0c99aae2369069d295424653725a4e8d22c932276b353629354c4c5aea6c177a98ffae9594666a9d58896ac58a2124c9b44cad244a13714d54a2957ecb) (br 79 (k 4 9 0x233354eac4a51399ab14b733cc9) (k 6 15 0x285332fcb1314cf13754c8b508b762962b0b0c4d53a245355281f91a49a6a9d23c816196e4e44e55926537534658a2448b5f8a5284c5678c52dccfb38c523462a744d53a46a86bab3))))))
(br 149 (br 74 (k 6 12 0xd12bc8528448ac49d2664eb1c588c6cf0992325524479509194e9362746926c9921eb72c58a64b0c11e409e469265196288b244b72fd4223c91589192253a274a14658eb3) (k 8 15 0x224993244f5862ccf22bc774381f43510566c358897b0c331e4872c536478bb2324d6724cac59653897aecaf21ca709f5db2d9215647916b126ca7162979164db1cc92bc3cb2297a7ab368a746392f6497e2fd4e13a3c8c936932839cc4c90c39a1b6365887a4e2fd318b9024f4a745aecb74184f98ecb9992f1768718ebf1e556234a14b4395e56911ab4a5a9ece450a5e9917e5d96e2ac81679e566a5057a0ca7438d621f065355154d3b2a71f106a9c5e5e26ac1c34634cc418c650c5cc75f89123c990f49d56d1914a8c90d31d32bf091a9a8a9b98eb12d23ca329da2f2f5991741c63a2e59cbc8faba83e0c6b08698e47c7d6683afcc1a1cb14d89d16e87a2e5995f2f15e50a1c10247a1a8b5088b4d96e3f95ebf22eb1618529324d93e5094e61a1c60c8f4593e63a2eb118e8c90d31cc3878b38bcbd96c5)) (br 101 (k 7 15 0x28c5293a559254b43bcbd2747ea6ae91f49e6ab309ea6a7323d4a628b1314c34ec5c52a7a64838b1224a9a3ca724ca75625f89d3250a82b449a89d25d569393f08a9a89e47cda9d27f458b86494e62a7e59a74ab4f86293a52a6b1f14f4e8ce4d65b0f14a9ac9d8e4b44bc23a8d3d5592747d0728d664e5694647947cb358a741e4a398e89294b14e9f45397e8514b0568ccd0d) (br 97 (k 6 13 0x5dc5c47d3343c9ba689acdd1f8bcec26ab13252a14257c5d8abf099d35399da4e49d33a9a5e16e9acec99dc63eae82e8c5275029acee2eb309d8f8ee2c517598ce96b1d0d) (br 153 (br 85 (k 5 11 0x27c225374e89d414c78f8a9a6a9d93a0e5b92a468912357eb3) (k 7 15 0x3148f906c714a6292d63afc9f29c41d1f23f3b1ed3a828ff49c64d7d4eace3fd5e2ddac4b95e1dd193453b5b26a93a2e1d9452c60e2c5a28cced8a1fec55b9614657656ca2cec2771749d4a2949962aed7e12c9f8bb4ea5aff47c2ed3a21c9d8eb3)) (k 5 7 0x5293a103532753762c5c5292745c8bcbcbf6299eb3)))))))
(br 98
(br 150
(br 66 (k 6 11 0xc7324792641ec6d5d95a256fb49d0b57a1ca9a7e9a8a72dcad81a66659772f131349928c8cf4c54e63897193315bc4c5a529869a263afc22c9f4d5268193540c8b7d996b1) (br 78 (k 7 12 0x7f31d2b3fd2743453c2c94a72649e414abb959364ccc7658349329f434d17d986871766187fccc6d21a791ad66638fb43da24351143e072f116659362f98617cc75b88b25d4e1a4794649592b3c883570d29ca523c8a4f155524da4265118c8821bc835693595ccc4cb1d6620495a64c952c4c30899accc7348c72ce7231cb34c9694e4f305) (br 48 (k 6 11 0x2fc13e263589722cd14e60a5fab422c7f2ed5a4ba045d92e7d040c723fd4d379cad22ed032fd92a52724354a4353279) (br 42 (k 5 9 0x5d9161953ead1625d9f48f2049c992a512647a729480eb1c3d90664b4459c3532435020f54a79) (br 36 (k 6 10 0x2089e82a5e3252ead20aaf2fc4b89711342eae8b568ea46ac4959865f91343566272b329d325356111e68a6b391379ce65292656279) (br 30 (k 5 8 0x7119234ab4752349c992a50c79c8ff4a4e240cb318e9bb4459c35321fcff4686d4d54a79) (br 24 (k 6 14 0x2fc34ab4639264b91a9295ab10b14bd0310563a6e590a672b4992a508f5997e3f97626e25d8f3911a214956211eb34081b5355bd8f39585373fc812350d3254a79) (k 7 15 0x2d292a7227d392ed5a690d2c90499864fca4c9569c45912e5d9167d25234992464691fcbb0fe5dce55a810568e6729487125263a6f392c8d2b10b14bd0304bac4d163a6e599c8815f5032c6d22fd92a51664d94e252329fe932bc8722c9b3684c58e9322c8f269294345995e8f3fd1a1fd394950231caeacc5396e41992d120459c35321b49aa6e06ec74ec63dbd3736ce48d434993254a79))))))))
(br 156
(br 60 (k 7 13 0x14a7d1998ba7e8d22e45cb1465665656763d74d10776395f43e5241ca120eb7aa7414653a13ac754f1a4a4c7226a5a76fa2845d95e589b489a7eaca76ba2cc8729cb7107beac463a94fb3512989a5e5f63e5be334d0bb31a99ace2e13ab35366a4dd4d9f9174585296e59c4c59cccbb42d8f05) (br 78 (k 6 12 0x20e36b7241efa599a41b4b389a5e44efa490c789a5f190c32eca58b9179f98e4bd191a41ec4f5048d34922389b4bb59c148ba5641c972950eac86570ab3295355365f45) (br 130 (k 5 8 0x44ea6a4acc2064e9ba0e85cfc5f47d576a630ec29bc5c546265da16c7) (br 146 (k 4 6 0x568fa46d2c568d146afcb1) (k 7 15 0x9fb1d2954c57575508c78caab4d2b4aaa329f9f42cd075f9621f685986bf19661a16b1162a6cbcbeabaa6d670e2b54d2a8378ab1f41d0b45c22d0745d7f672daa6d2ca6abb5922eb123e8bcbec61a2bf21d2f2c55e294599a2ad536eb45)))))
(br 162
(br 78 (k 7 12 0x11731d973314a83cac9b42cc3216a192629507999862949741cc387d9c99a4e2668ba5c86acd0743c59c9cd74b1294751fa6a4e4752949d1145e7e23f292926921aa0a65660a2c952cbc144a1b48b72cc5f54d88ac2429a63226d0b30d9295) (br 54 (k 6 11 0x4bc6898e4fa1c93afcb106a38959889641c911574b34924a88a926927e2c4bb21cbfa6aea2fcb140d5a88c6443a5e1928c9ac9521d5e15e874bc5d5d8a126c86bed7e1a422c698cb2d6285) (br 48 (k 6 11 0x25ebad259906997da456d651908ca053556a1abf23a469868721a950bb468ba4bccb2dcbb8e8995a4698695a85) (br 42 (k 5 10 0x40d514a95d189025d2331d2b44c8d30d0626894a252a4d2cbf4bc958e9592569a5261a91) (br 36 (k 6 12 0x10aaf10c6761c524d1566d2949295649b32cbb428832f1359797445d3f5b5495754d59a1a4ccfb4350a68afc3450ab1) (br 30 (k 5 8 0xad43464a32310d24aab24763264da45f92b5110d4767e234ad435163fc654355e91) (br 24 (k 6 9 0x146d23291a691645b97ec90cb5897f192d2868bf21d1a444b22c4952fd758c89ad34a6d745fc765291) (k 8 15 0x2b4a0c342ca1a254d1435f621aad2c59621a7b5de041448d34ab2254d18c8d164da449df62b6062b597510b342ca5938959f685afc3d9768703ea4a328ea544695ab19f9270994a5195f92a58cff320939fafc2ee7e87a1cb121a95b18b33444cc36ea10e27ebf0b732aca64256d2a49a6a2464652542694a32d356d5742c8ca40a34529670d14a1c8e2ad4590b2d2a4a331d10e5fab45f90e58a3434c355e91))))))))
(br 180 (k 5 10 0x868531d59486d35592ea795549fa4e49d1324f5143d2f86a74938435074e9a5591e6a305) (br 78 (br 186 (k 5 10 0x44d9229469a4903accd56d11147e6b4d24e207194a494a331343d279ad75552529389fc9ea30d) (br 192 (k 6 10 0x11d31c94aae63d749a95bae8b35353f1c63b330ba3c92a4a549465592966a4a51d5461a97c0c15b5d598da9f94b27) (br 198 (k 5 10 0x1131138cab264cd49ac150d1614148ea7f4d266f2c494d266b24fd6d57555436924d59351) (br 204 (k 6 14 0x15d0852b471586b244c9257591bca9244e528ccd55513fa5a0e5992a41e271d111475325751d264f25863305) (br 210 (k 4 6 0x4a5275452f10e4ce2697c7493a1f05) (k 7 15 0x11962561414899a486a64aa91d898ba49e0a4926ea0a268ba1e939072cd3f0b329e2687d35619a94b44e3a464a6d660a7911d4353223a82a5e4d50d59a7f4924ab20b341d0fce8933525e8fa834d5850527f1d23a993c8a9a3b334fd2743d935110da592a17f9ac649943626132a6cce0a8789fcd51d4444c9a58915399a1e52a7e8eb26a3b1)))))) (k 5 8 0x10d555354745923a4fd0f40e1a9912510d8ea654d29b75bc9e44fd03869254695b59))))))
(br 130
(br 78
(br 99 (k 6 12 0x12631a664188318cfaa914ab10a92dd2e9fa842c6b7b072f4dc8cc9d4b1ff2d89a7e2831747d7346666b3) (br 159 (k 0 0 0x0) (br 91 (k 3 4 0x2cc8b2a50d) (k 8 15 0x4652723e9395a4daa48b1164a95b1711799a228ca3a45e5e445194760e8f92f4751fa293554e4e4ed354cd454751149e5ab31662cc7b93a1e50c3452889a232d2232f2662936722e5a52449ccea71f4752754899c4d072baa2c6499c7d1d49c1472f49ca789a0e5163f535990722425c8954b0ca3294b1033e5d5f99a825064eb38b8b3166a5097294b3548f32d43e1acb1fe1feb327e9243d199a88909f3dace2e2950f5361a0be3daa49b22d86bb))))
(br 156
(br 86 (k 5 10 0x5f9665d9fe8796e117172c7453fd9661aa48b8cf5d96e2a58691) (br 82 (br 72 (k 2 2 0x5357d) (k 6 15 0xc72cc44d274d5176596e1971342d336391345c415faa41074f5fe40ace55b2cbb598b354a2e9f96e32cab13d89accbb27b3342d8e79)) (k 4 8 0x13f5251725e85a1e93a2e9faa48ba7ea1)))
(br 150
(br 60
(k 5 8 0xa913f5993e86a34478af32cc7548b12051ad11964cd664353fb496926d8ea50b1428c74fd4a99)
(br 66
(k 7 15 0x2ed362823ec355a5fa7e1963ea6d8e15ecf2954d4fda222685b3c3ea953fdc90d31ca298ed1b4aa432d525898e32cbf52e246399e689645b93e52962658b732cb168a2427ebf2ecaf2de1a4f96226cb16388925d3f535a299)
(br 86
(br 48 (br 104 (k 2 2 0x32cb7) (br 79 (k 3 7 0x5493252912cb4d4b7) (br 154 (k 4 8 0x19e9d96e5fa7e4baa469) (k 6 15 0xbf30c978698c07d5490631b2caf30cbf86d9c2fcc386d4c478c3869dc6595e5b97e1524c94acb2bcbf86a0414acb42e1a5d96e2270d61a2c5f96f3f)))) (br 84 (br 97 (k 4 9 0x15151732c1913a08ae32a970d) (br 104 (k 3 5 0x21aa6b2c49accb7) (k 6 15 0x44c598a0b3ca9a4e7dda54b56c87a4f312ce1a435fecb2bc20457194ff65aecb727e4cd3b59a6abf))) (k 5 9 0x57962cf2fcc317e5d986696247fa9230e1a9f93e8921a9f8b35d8af6898699)))
(br 48 (k 5 12 0x17e226bf2bd4a65975534af688ea156cb3e96e61aa411ea95298699) (k 7 15 0x3d9fe8690d5f94e434bf5995e5d98616637e24a75359e216bf9f94d264a724ccf132b368aa421f4d26552b11814cad221a22556cb2d251a8a9da665daccb12bcb70329d4b1659565d93d858b399b1c51a1647d0b99935436269dafc227754ecba664895a52743e220b232a4d3244569a6b4552a5)))))
(br 162
(br 66 (k 6 12 0x2631722d0d2ba8eb1d4b50ccf10d5764e8e893a1ea958c8bbc8ad266a9b4ab28cb2c0934091f175f93186886c9d1d4cd8e67c2c21b313455d938aca32bf9f99efb) (br 82 (k 5 6 0xbf3446898e995256913d4c93388aea4cd0b43e9aa9) (br 74 (k 5 7 0x30c54b1c61d0c2a5873b3445b99efb17e5898f0b) (br 58 (k 5 9 0x8890b47467c9c45a170f4fd5aa907fab4c754da519) (br 54 (k 5 7 0x5dab4b133cc715ad10af5689f4ec55938679a2ad9fa1ea9) (br 48 (k 4 9 0xdccf4fc6199e8ec1c9756aa4c715ad1) (br 42 (k 3 3 0x34488a9aa9) (k 7 15 0x26a5bcccfb59a1a61ab4b133cc70359f6b333d5ad11fe2291e2fd022fc1aa7e229a5424c9222b43fd5a88a9a694694d2caa430d5a5b976678cb2dcc315b274cd3f5498e5d17e5898e6893213e9da0e32cb74bab55265))))))))
(br 174 (k 5 10 0x86d64691e475235492647fa2e8e9892651118e6793288a5467a164e42cfb9fa1ea9) (k 8 15 0x53d4b2161ab898e8bcc54110d56cf4859a27f98f3f11d55842d8d3f639277fccc688d14582ed0b0d4446d2354d3cc3c5294224f3d4348ea7e87a6643f4ac6a355223ac6aa4d10aaa50f479328a9152a53a82a90f8691a8ea9a88b4aa9055aa57e619a23d4a8a91530f2173f4cc9a84c53593a1f0d23d538d568ac9646926499a1e9f95e23a86afd765b893b2caf679a263aa50b5114d4757d2b4ff99829f0d5c53f56cc541444a593854a1f0d47424f0d54a8459a629fa6687899aa4895650aad13599a1e56a96a375))))))
(br 142
(br 86 (br 132 (k 6 14 0x93a9a9fa7697a0e2cd6b8fac6cb2ec83a9a4fc892cc5747d27659774312f679664a94349e1a9abec9f97e5d992679a30b0cf41d9219e83b2475689665b9672529dc1d8703) (br 150 (k 6 11 0x13f25e4fd2f2a50e5197f45256819d459a7f3512e59a965193f9a8cb2dcc3328ea9d25633c69464979aa0685) (br 78 (k 6 13 0x5a667133ec9b10a9aa0ea312e95a9a52ca34be7e93b2c7dabca2a6ab32dcbb107224b381897acd3593b0c9f945a6a0ea8966d1) (br 84 (k 5 15 0x524ab452548546b4a23535bea821b4554d5930d10aba88d10ac9a2ca446a048f0952fe8a65) (k 6 11 0x991515992b42e7e23294acd6953497998b320ec32de0617e4bc65292ecb733c8ba6a959f6c91925bc0d0b45))))) (k 7 14 0x910d1a2849444991e4ea3290a21289afc2a2b361e0693b3c84b0d2aa909fa9cbf49d2a9a8ca3ecbb30ccb8486792ea912e951b68ac91119aa8a3a81e9754d444794a8951d5455b9767d94e1d53529b2f44d960aa32ad24aa6a4492e83a9ca695261b2d924d44ab24a31f695a169aabc51513a6a7e51b1c29294a12a34653d4bc75aa9099a884a326b4f4264aaa3a2acda29d))
(br 134
(br 78
(br 97 (k 6 11 0x4257557545a6875b4a8440d429722440e8a9aa5240d75448eaad2aa4b66a15a6b1749b4f68a2852ab3) (br 99 (k 6 10 0x96acc4ad294bd67032ec0a23ca95671342c44e122573d4bd1354942cb2568599651489a652b5993e2cd4a519454d556d1) (br 104 (k 6 12 0x1352944bc75aa8a94254a4266a1229eaa299124a32a68ab326a42ab495abc515964f92b42d5e25d5ac9) (br 93 (k 4 8 0xa112627f45368f65984d8cb09324a91e54acb) (k 6 15 0x8982154549cfc9789327d0e4d6269756b2ca6a8c4b903135255929728d5aa722444d96a514a3193e4bd52ab1f695a16af12d9a8a12a68aaa86d1c52f44ca31e41e4ee17c254ab3226959f6b7)))))
(br 74
(k 7 13 0x19e63a3e8ba564acaf2cccf7d83d917132ac42cac5595e638ad67c2c5fbee4e4c4c733cc344d35085b2b2aa2cac95d460632456b0cc787aa45093642d135f90f285869115a1dd421ec9b22d7e44cab5b84594313638a6c4d9281827f354bc7f93afdf709)
(br 82
(br 132
(br 129 (k 4 8 0x12d56952c92ccb731c2cb2f54e5ad1) (br 125 (k 6 15 0x2eca72a4ab6595e5996e688a34b57e64cbd372aeada9ea9a86a6a92b78b72fe5a9ba6b131765b935689927fa8f27) (br 93 (k 3 4 0xb322e8fa4f43) (br 161 (k 5 9 0xa3569411e55249d56cb16655b1cb72bc28acb5498e5395ec9) (k 6 15 0x24c432fc7fa8cb3065d4d4f17f4b56e5a9b847d9667966add05534dcacac2b4ab73d2b7499792f5051f4de2e0b3b1aaeb4cbe9a13ead2157f5366b13)))))
(br 162 (k 6 11 0x539a25fa44195229924e87a06055b94b4a14c903bc872b4a1411e4da8d9618f2f52d3d599a2438a6c2cb33ed2b5faa48197628c8323c873449fafd52c9) (br 72 (k 4 11 0x9aa4a49d1750d41496164fe5689d44a8c3d03) (br 168 (k 6 11 0xbf113891e43caab695241298756caa42957226c721689a6e7fa8c5f9fe5a32cbf2cd434ae7e32e1e34606a9) (k 8 15 0xa0cac3690b271664f55568c0c68c3c0aead23cc72bc56b44bf648a4aca614ca4a605955bd35282990a34bd136585d28d13599135fe24a992ba3a9ed68a5ad2ccb1391b28abafccb344c73267a2078928f69aa94740d2bb6c4417e290eab3c48a30eac743caa2fccb4092f615485f9a2a9089afcd1548c2991a2408bf4494720497aa87369428bf17e59aa4891765398e579475fa06c90bf28e89888fa3890ab085fc4471b2da4f32d)))))
(br 66
(br 99 (k 0 0 0x0) (br 104 (k 4 9 0x4b4a344d03236121134bd9e36b2c875496ead) (br 103 (k 4 7 0x10397ab25192d89ab499) (k 6 15 0xbf25c25e5faa5594a4a697e89c24da24ca726c98c4cbe424694b885a4d1281ab4af0a94248956aecb7))))
(br 62 (k 6 15 0x21ceaa94246549410e51cb433c8730e5abd8fe51dd4ea186a93266a28d75aea4a488c9224cf0b34fd4d6599e5b8fb6497681cd44b9666796e64c9612ad) (br 86 (br 72 (k 5 13 0x498ae35986689766d144848619965d96ea11466a1288a92acc21cab6595e5ba5c89) (br 84 (k 7 13 0x44cbf15e49d0fae8aaccb02a887f5a4870febf0ee44906a343e5a25281da55d24e81cc4651464c6ae625a315d4727cffb4cb551ba9d420c871b8872fc439465f8dcea1fe43a165fcb53745d1fb784b97436afcca4fd14598b74b8651d46792e59cb421c756796751d182ce5a87c4d03b78a321d3f35) (k 7 15 0x13ecb344b72cccf1133ecaf2ed9e324614b96735296a1a6e7fa1e8ba3f451664b99e61c9492a244bd274a571574216a32bd925987f28c4f5052b6192b42d7e12457264815a509658c92cc95afc95b0c4ca12cbc2cb4ea284654b64a0e3291a440d9e9fa56c919689a065796628caf678b3535865fc266a262c91a464da4e2a6b49143658d1325f681c268a6d))) (k 6 10 0x1665fa452d0bf2ecc3848f2c90b234a5228abf33d4344d0384a8443e5aa8a12a685f99668c4468a6430d122c924ea2c2a321cbf12e59c445d5368a2fca2974caa9)))))))
(br 146 (br 74 (k 4 8 0x1a3193268a44ab4790bf7d98709) (k 8 15 0x4b6726d51427b4325b3b658a999eb34d5f6102cb23c9b2fcd127e1709079286724d4d11b5815169a9113e47da22328facc22e7287a7f1719695a16d127e45907599a35d27244d452226acb2dcc90a325d965b9765f986b342c2961659b4612ad02e6bb36a6a799c9126483caccc931e12096b2d665b9768599309569f40bb8b91968ab68a324794665a1965b99285ab442d5ad184a14162919c92d3c99244824c5d512bb191a4d109f3468a854b55a17eb342cd130e128d)) (k 8 15 0x44cff49ca34cd1f1f699a168fcfc43d196199f0316952566958bf548a94ae16818d128cb14be1e20458946d1252b59ff498c93b5354914381ca4ff42c68c7d0f84d148fa168c8519ff131166795e3fd532b19e47c0c85cfcea0da98cad032073f32d9413e67b45624648cb44a94ad960b194a5d6e344a913b1340d2b649764ad7e850c981a5e7fa56938c3324bf08f678ff4b840b3cd12fd66a31fc4b966409ff33899454ac5995264ccc7f8f8a1ace8fb3c9787cd425cab28d965d97e64889b44b340e1240cc92250aa5))))))))
  · exact (br 90
(br 101
(br 84
(k 6 10 0xcf45c7589a5cbb21a9f8f68392e9b26226c7d1045d4ba0ec311311aa31e5218688992651b3c9945d1ea50be528f6ada0e28e7e4fe3aff)
(br 64
(k 5 10 0x8d1123ec2d2749442cd49587d28a4ba428789a3a4c47b56dfe25d870d1274390761a2717)
(br 134
(br 49 (k 5 7 0x8f26c99484899f692c541e8a326e8b3f14e47946cf) (br 44 (k 4 7 0x990c35189989925909253c8d677) (br 39 (k 4 8 0x14647c9c93986569464c9c47f14a7f8fb0b) (br 34 (k 4 7 0xda26c8f20c4c251e46b) (br 29 (k 5 9 0x21f450f4531fe7f1131e5361e4e22ee4e1e616298751acfe77) (br 24 (k 4 7 0x518a649a1c899469b30c36a221c7121e64aa5) (br 19 (k 4 8 0x26e5ab18cf13136a30946b) (k 7 15 0x1e489a5644c6b28d5b4ae1644ca53fe1e1947b938cf9092b3ee2a7724e8ac5c3c8d64388725c8d5190b2349b49cfc4d86d092309549d19d0e15350d2f3ba572d49d1589a423584c1ff2d3ed1543d0b22b273b87995a2e28c4da4e7e1d))))))))
(k 5 10 0x188b32730c278cb2108d4fd512b68a4ea533528a9fa531d14554cc39da6715))))
(br 86 (br 97 (k 6 11 0x27a1aa770f25a57c0c40cd64994481a764c44b95a24358b6bda764c4af959b443503449032f93536d6c9a9630f37b95a6623f179d92f21b1381c548195307) (br 81 (k 6 10 0x10da5ad645e771349c8a9129fbec1c50b2360642c8f3186b41d3e8babc7da7685aa6ff1f64a9529b) (k 7 15 0x52c5b45ca58d68ba1caf15e4ac2c3188649a0e2eb315448683ab1d2f2d49c1dc3b55c6386a3e47887184752658e4fc550789a6c4d48d2de269786b56d0e0c66b57a1622652eea31d2a97cc444d8e1847d4ea5d1513b074dc0c2049f5789598e81c548acfd36fb))) (br 97 (k 0 0 0x0) (br 83 (k 8 15 0x21a4e8e69520e528f69f2a421a9aa549f2a65a27c5d8aa43132665295e254e68984acfd2114a3da269f2a536fb097a1c8d2549d9a8fe5496e449072bc3e889318ee4a9cc3ea2a8e994474f297a42898632a50e4ac34318523e91218cb72c92a9d4dc0c2267d3da9640ca9439035794a4c4af47424c4d3627e579243523ca8addf61299891283a6caf29616930b781a4286813a892349731c0c4e8e686ae246a54a94d90d44ca97f8a94342d8f67d8892a5370343846a164dc0c859f70d57a8c8f9f683a2a0db2110e9f20e51aa50d7f843a0e46a54454a283a7ca94d87310c534354abb) (k 7 14 0xaf0992dc754845b95e5f868ab9fe519289340e3b3113163952431fe9d95e16eb195f0d1766227e4e96f0d9e8868fa5ba3f31524af9aa3a7b1214fd8e518874ed3ea524231ca5868a32be7e4348d2751d81a24274ff4a95e4f495a071d2353e44d03639474d61b15)))))
(br 134
(br 86
(br 132
(br 125 (k 6 10 0x9aca51d27edac9c0d4af21e6a9293f53d4793857cd52736c543a926349424c83f1d4993092736a944d8fe63952cf) (br 129 (k 5 7 0x1432fc9bd6c518d661d2c56e6a3f9525ba2c4553f2f8a744d5b4b8c71854a9b) (k 7 15 0x6d29498a7e5292e1b5354949729686cb09329c6b1419a92aa2935c29b66216f4514f352552e13665cd49aabf45678309328b28caf31c7926a939b54a4f52d25a93dc456d3da7aa6a2cd44f4b797a9e93a3f5925ea78c69e91aaba8a516beb493562d6b9ba3f4d2f65152d9a89b5bd062b13)))
(br 84
(k 6 10 0x12aa2aba5761e3124397e5b3119632c9340cbf3f15e28a9a92b2d8989fc2e5613f455a4579d49581913475969710b4ac1d65b133ed3625b1312d89c2cfb40cfa26d5ecf)
(br 138
(br 91 (k 5 10 0x97274a7899069b24d0305393a9b89bfc43d0345881224934e8b63f95ec3) (br 147 (k 5 8 0xa528e8bb0c26caf9a89b24ca5a3bed2f08d9eaa6a78addc44e926d8a1d5f33e6b13) (br 154 (br 97 (k 5 9 0x14747ee2dc9d4caa1c89ab2a2ac74d2061b4af89d7d17) (br 87 (k 3 4 0x1173ed2b25757) (k 7 15 0x2ea97c0ccb163a289736e1e6392d51849284634e851e54f231cc0a9ead8c7a4a825529ba913a5198f594c44593ab1a9b454d88b31c9d1e42761ea298e9b2f84e8db8132aa09e46134c4ccc86d28ec696889e1c30d8d3fa283fa7e796c662a5))) (k 6 14 0x1fe0c24ca832f3fe267d8a2cbd4781903256c30ac99e615954d5049997c4c97a7effbd8afc4caf3fc63cc47f95e9dc4a6c4b84b95e9b5debe8d))))
(br 162 (k 5 7 0x5e6cb0b25689a172714a4ad9eada7f35216b4d044ad033ee7e2d31321caf3fd2e9d) (br 78 (k 4 8 0x9393f96a55a51958527e96c9461a4f35) (br 48 (k 4 8 0xff1a493a9442c711fd85529b4939873524f25) (br 42 (k 5 11 0x18115c7fa623126a49051996cf224952962644cb728295c2e6228ccb938dca93314fdfe79) (br 82 (k 4 5 0x1c56926428c7636cae36d8e79) (k 6 15 0xff2bc1b639075414d95e43cc58502899e9b98a546192a3fa4e859b442c3a86a2eb2a790f6ea691f42bd9e9fcd47f95ea7a4f25)))))))))
(br 74
(k 8 13 0x67a2abb5144c5155d8f70916e9d16e44a8c2aa945194a67aa42aa2a4e9764254a0fe4bc2461a756e1867545c8733d52a104bc4ccf4d9311694dc0cf610398a6c33d37133fe161ec67c4df62631342d262654d1b4cf5190b21252d0c5328d763fc145099885f2ed2b40e2a2751228d0b3da6c2eca9988f6499f56ea71862ec3c8eaa557d3657d1a29a9fa4b094b41ac566a51d1d12584a8b3514252cacc344e4e13a2fc4c24d37034ac4eb0d6e0a715cbe5dcc47d9ec81cfc7d976a554898ac29fc84a52623d87545d4aa922e6d27616bf)
(br 82
(br 80 (k 6 10 0x496438d27e5783fafca72ee12550baa685f9769b235434d6134511a8fa6a9387f2354d90a226d0bb4d8fe44e4e9a88d4d4db15) (br 83 (k 4 6 0x6da064589d85abc4da6a85a86bb) (br 101 (k 7 15 0x1151f52d4844945f1464e8ba16879dc43a7c9a9368b099174da4c4aa4e898a2e87a4ea32de4faaa93c4e8a28d0919f13c68fb14745c091f28a4ec9c4ecfed259c97a64a3e0d5f22647946cf968cf2274d25e9990aa425c8b848618a88d908459744dc4c930ee4da8c4cc85521530f0dc6d28d3ac3216468832349d23d5211b4d264da42db6bf) (k 7 12 0x3ce344c525c6c84909541c51154d149d454c086230ad23c889b1e5a23a85a8e79909038484ea6c5169ab0a5b352350b6d83fa643f57c89a1d1728a968ba4e89a329d55242521109b38be8d2a42ed5293a169925a2350b2c974dabf))))
(br 62 (k 6 12 0x15240c519f8da0f246aa52e67a62a72245393a5498e61a3c5d8aa5b952448a6a4b45574a2a4b094e87b22642a10795490b26ca94e986cb) (br 58 (k 7 14 0x1432114e496045097e969841211ad34995f8af53911509b444d7e6594e5b9e45397e50aa42067da26af5391e5498650c249582ea85063b91e0a35b9b657952a112e8a96e28a9d360f2a965817543151a417ca157cfd7e29cbf1a90349d3f1429f8a30913234a1315328136af8a95721e7ebf32c829d) (br 54 (br 95 (k 6 12 0x14d05b4a932c255da68afd368a22ad28d057a132f45d1a93c5427440cfb5794f0913a790fea12a69b35) (br 101 (k 3 4 0x54b0ca71fe8ea62bb) (k 6 15 0x424ca9aa2b4d4451a22a2fa350b4cabc810caa92127111557976195354553a0ba8d54a842752d4554e89050a355e619528f))) (br 50 (k 6 13 0x224208490d4991867fc94ab1504aaea2a2aaeeada7e1a8be2ed9f0905f9f99ea9196c0aeaae8288f7450dcc728e7e0a93da84cbad851afc9f2eca711353942b72be2a1a5129d) (k 8 15 0x19f0917e15e61d7d2730c54288b244865904a18aa740cba6932418a8209123893315469e41c62a4e90904a9d50cd48aa12454f229cbf11536cbf92a22a112d92a253a4526a29e1222abf2253a27471658d44e92d1ed214242291746c557e2fd96425151148aa754222abf2866a4d2a4408c26394d17d75494352662a29c414b8f64754d455122bca32ec3d92e67a2aa7152cb1099f843a2e490d4994962abf21221d172662a2a59ea12424ea2a894695433c97849523c87b06e638a14b86a3d887184c328512554e85392e9d0974ea844b53a894864a24e9d31c2852761a8c9f2eca70bf29ca14eade2a5d))))))))
(br 138
(br 86
(br 127
(k 5 7 0x4cc25f7b4d896a1e9baf8fb8cb6c7dacea7a66619194ce26c7)
(br 99
(br 109 (k 5 11 0x52a1cc312b47d862f71f3ee2645e3a98a6c256c3475314d91c9998c899c519) (br 125 (k 6 12 0x81c2451a67270a2aa68fcd527439468ec4c23f3589a3a95aa68b22644c8623b1310d3f4259e9b146a5) (k 6 15 0x9b2dc8f9547f1842a8fe6d16e93a32478c626a67a849b85d69e9bcd5574bd426b26aa4c7d314dc4c508e231a323589ab42a4a3a8f4c536a325625497c4c958ff314dc0c20c3f9ac3b12d865194b33)))
(br 155 (k 7 14 0x1469527c4fabc0871f45d075195e9897b4ce3adb07f4e9f65084ed15694cc6d5794540897cd4b726a5ba6e63032064d5b695847c8f4595e4ed1495d5c8191ea34dc4c9a9165782fa6caf8189b2be270907f22ca19589aced338b93541d1323299c7d316d881146998da3fa759d0daa114f9a96f3181b0c6d87d9fc1e8c2a30fe939b4ca11b351fc951b51ea5) (br 169 (k 6 12 0x752127f2926124e6d21ea3214214a31fc614da4e3ee121b499a067f285868122e6d95c8192b05110d36db45d098face7da7489a660fe4eb0e567d8a325c4b90a4e94649a6db68f) (br 71 (k 6 12 0x11a23a322267dced0728b1f4d89b4eb6c529369f09d2bd862bdb72b09b1e46d275b78b08fa0ec328e7699a5717) (br 64 (k 6 12 0xb3943034cd133ecdb097c2497abc9b81a6626698c0c98aae9f5262626d139590349d13525354c51f255864ad1f27e2e23e2fa629b235b745) (br 43 (k 4 7 0x30d1332e57450c28c93adb25717) (br 197 (k 5 9 0xc344c47462a489d4aa5e36c0c99a5665c5c4590a578da1f65125d3adb) (k 8 15 0xb1428fe31199215169f95f811ad0f66aa4d448193e8bc2428d3e4d5b6a49842bcc34243fa12191866a4fd17939098c9b43fa325b93657a12424afb3844e6a84a4e3f9328716eaf26d6f7d92b1354cd87170a343d36db8f90310e2ea2d429d08fcd4712355fa28a2bee1298a4e1b6338da5193549d3a2773584d16262146119c67a8c7f1138f93510df650a75361b47f11f95a2e819b69d0daa14c58616ba2c752720695c4c8bc246d97c24b1f6768a50b0f3249)))))))))
(br 74
(k 8 14 0x6b24c4e9fe6391d90aec22d035b8ee378fea32943f93ab1063c9d194250e26239cac39ced3617649c9c39c4c4793ac31164ea6d621f68987f81a6c7da270926a8b89b4c606c35194515c84aec3fcdc968dac723c795284863e98b0d095bafc2fcb7276bb8489ea4e4196e9d13a552344269a8889dd753d9390923d1a6d618a344cc37f89316246b0d0e1fd511741cc653fd76155113fa353d52a844e88b1cc9d4d937848368e7452044d8e69d4394a256631cc6da8d335d91e22c73073459fe6d206975890304687a3ca8d024ea6c90bfd6ea7)
(br 70
(k 7 14 0x10a92665095464ac4a223083094265d3589444da6508b6590322e8b21c9f509cc2768545c876d93e8f1b6ff196538555088fa0e1744926626bf136528a55d95ea743c21d465389b29562cb6d8db0fd022fc8117c7720c892bc8f14687a6c6195e84a862e22c528befb1463da9c30d7e6b1dc831f689162518d687a6c1b477a690e3a8af42a22a18193e9d)
(br 66
(k 6 15 0xa52bc4b54d4758e226999b63d9f6c7b7a6e1c68a1fcae137032044d8923fb6c2c946448e68b31d3abf090a628ba957e8f1164da2681a9a16257c0c8b31d3aa113e1b6bf529fe22c9d3fd76cb)
(br 78
(br 101 (k 5 8 0x26d274cc5a47f43c92d15172b09b4d5465f94e294aaa6d62db1625394a9f) (br 80 (k 6 9 0x8343c6d1fc26e262fc83959f65db1c619258495e146bf2c4af4d83aa04775b8ff0313b4d95e84841cad33938ff17) (br 83 (k 5 10 0x26a28c7f4d94a1b55e26d6f032ec9f043225369a94a26c8957976db) (br 79 (k 0 0 0x0) (br 71 (k 4 7 0x18e0fedb31d4a51afcaf) (br 95 (br 91 (k 1 1 0x103) (k 6 15 0xa30a53f8652ec920592ea4a8122d1f2ed133ecc751a6c4ad1363a2f2704da8cb18198f191461f94d1aa2335)) (k 4 7 0x36c44d8e95adca52ecaf)))))))
(k 7 13 0x30cfe3885b3d09b1fd865f9751d4b432e6a31e3a534ba18ebf32d359695407dafccb2869a4d4b51d9aae30926e49dfe790bf15d1129acea234531e6a2fd1e4247111d110935897e819fd422234523d9644ccb2fe4e6d))))))
(br 142
(br 86 (br 132 (k 6 10 0x12a9acfca533ca19365fa0f0309b22e073b14b4ed432962e12f455d5529ab2c45d4a63a06c326afb) (br 84 (k 6 10 0x10b2d40ca18cb17cfa17e3f3f0934292a9acc444d36819f649996cf08b32cfa9aa3e9891e4aa5c4aa7e9aa0707) (k 8 15 0x26b7929b190cb9f95f815a47f9c4b49442f8a20c8ae8118e254a510285094320e2a533241d3140a14622dd27b4cb41449715e7e2073f58eee2546da699e3f821c6942a55451379fa0f35969246794a18636d0ac714a42bfd299695452a6a4fd2740d8525681cb44fe8b350be83a050a6109a912c723d2a27f352068b51206408c34a8cf9a8c73fd4a7923245c9531d0317f49caa21e6a13547c924c8c3453292a6d9f90b197331364386a3ec0c516068f9973f5a52e186349fe952d325448a35457b253035a45a5854a96f9acb60e9d))) (k 8 14 0x90a124e867b1c8f3fc9d54a945160619435115355a4da5a440c951209b51c0cdb2a60e54442db7094b52113a9691390a12c7131638fb1fe8b0318e478bb4eaa54abf1214fd4754a125f9861326792698aa4c3478e62ec5daa5fe27c25db62ea26a911354a944fa6aa30a58b9b61064da9552bf0db529469aa0ec34eb2c1cc909968a36c7727dfe478a1aa24da163fa6adb0da44a6a8394a2533f25d07224a55796f031769f0249f46d25c5941caa2267b1b50732a6aa94ea9c18e7faa54a425514b46d109484fe3ed2d48577452a48f054d34da28cb7448a983a757e20639885cfc89aa4a6adcf62a4da4cca31cd0344851aeca98388b4ba754e95))
(br 86 (br 150 (br 82 (k 5 10 0x8588e6d916618255353a8fe7921536c706d6d92a4f90963bfc9a8bec2c7f36a128f) (br 154 (k 6 14 0x9367a0e53d1f4d89594ea6a5ccf41cfa33c7d26d07b2c4c25d6533e2644d2b8394544e16af16750c3169e2685c2444d9f27040d3a94a6f07a7b0c33e269389d8498636cae41d02cb) (br 146 (k 4 9 0x41dfe9895edb32c9898f0326283b0c8198f09) (k 8 15 0x226266947c44d02a6cc50915253d274c50922a9a1f461a6284a4e4722684a3293d3c1f5316db2c893add40c74b9d4cf5490332cda408c74fcadb6d0318e9b9fea920685988428b1c4af331b68cf2066d952850bf42cc48a31cdb40c67a0e812166d184822072922693986c726283a7eff2ad944ae868c89b49d0947e7e2bc36a3f8522665a128fdc44e8ae639fe8f91ea94b895a3e65a07711b4b8aa281207090ea2e2a68dcbe42aa66231c49c0d9e25d3133cb89b49792747e7e9da4d1497a4e24ec72753636c10b3141e269b28dfe11e898da93a3f310d298a068946454c1d8613f0b30d0740e1295)))) (k 6 11 0x103564af21e83a7681b0cff1129ac9c20cdb4d8fa4655e7f97152857996974e87fa5ccf2948130d1493a867fa1e8592a33c437d98641ca528d4517b9aca44ee0e67a048392e9d8188199efb30d8f09)) (k 7 12 0x18f3517428459a2a6e2b8b17fa349a83d5167a14d90aecbf2e836e42bb2fd1a3e9843098f2d0fb9e8a732cc73e91a32c1fc9b9092aff31e5a7900fd3190aec40d16b150a1296887a2cdb3fc8f658db40cc75fa147da3e8b96d0747d0635123e3ecb509b888b91658986cb29cb22bca718f095d66a9d))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, false), (106, true), (132, false), (90, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 0 := hmem (91, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, false), (106, false), (110, false), (112, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, false), (106, false), (110, false), (112, false), (104, false), (98, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2.main
