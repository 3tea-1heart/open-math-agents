import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2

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
    ClosedState 116 238 (0x300040080004000000000000000000000000, 0x493c764820000000000000000000000000) ∧
    ClosedState 116 238 (0x100040080004000000000000000000000000, 0x20493c764820000000000000000000000000) ∧
    ClosedState 116 238 (0x40080000000000000000000000000000, 0x10493c764820000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 97
(br 149
(br 178 (k 5 15 0x88a5ea5052972a91dd032f4dbb18a2c5aee938b9a2d341dc8f6d9a697) (k 8 13 0x93d6d7716e1dd273dd3469cc5150b92c69a4bc87649815dd634c4a5888a4c45814860a34c9d19a7b2b699a5d15d3974415298a8c458d4ebf9724c52758c53ddf464fd314576299895636f24a5059288f262456c6a2a9cb1a4ea2d24b9497a622a5b90a3da9c52a2a3dc7c3d91c8aa62bf12e83d39cc5fa5e49e7e8a9291064ac45855dc4595290a4aa524e7fcfc54a424aa5c97c559a136a9106a2a4e8b40d92505a77b))
(br 143 (k 6 9 0xc933c64a1e5d22248a64ad15a87897e3c9d525a66caf458592192a9c88a934ce73f1bd594cf162cda38cd5dac62a4814fd9321) (br 173 (br 129 (k 5 15 0x6729cd90fc4f17cc9334af4fccf1b266a7e679dd5f23caa99e56992bf) (k 5 8 0x12710d4319e9b58424f5d679b2bd067d544ed1cbb5ed4c192a3aa57e53893b2462324bb3f)) (br 161 (k 6 12 0x4a53320a588a64d8ff3ba9251d0f679b2bd053ca53364a1e4acfc529650c6be7f8ad9f95f3651e1fea95fb6c29a91d1cc92eeb2b1a6321) (br 197 (k 5 11 0x1911479fad3490c9334cf2f4954c67ea4a0616357cfea3aa5b77f) (br 77 (k 5 8 0x40d3f4852f3fd0f2f4418cd22c674868e27ea494ea948592bf) (br 71 (k 3 5 0x36cbd53d9c6d97e83) (k 7 15 0xab3fc568db648ec5497a6d94c4a87f0af27592569767b05343d524aa065e9b6971b65ea944beed4e1ffa30976da7e3260610281b2642a72fd9c6c85694cbbb39dc2f52e52868e7e90aa48b2f415ca754b6d7e83))))))))
(br 83
(br 109
(k 6 11 0x9792f2317698962a528240c972ed3752ceca3aaa26e83b184fdbf464bf2e25f6f61d3f25efe58d3b25ee65bd5f4fe8658e56cd1222565b548a94ac913f89dc0d734ac9f5d92eff)
(br 129
(br 103 (k 3 5 0xa2d0d314ecbf) (br 100 (k 4 7 0x444612a4ad2dc91a9a7fc84bf) (k 7 15 0x14d594a2c44bd2fc9dc141dd2298a42528ba3485da645d2a2b09a4242614c922549d45e5333da68ab15e95d35621a49f93e5f9dc609433d2e65253492a43594ee0a0b1aca637925691e1e22cd25c5d95e53511a29299889f4de76d3)))
(br 105 (k 6 11 0x27f3b1dccd4c433676099acb3642c09414866210acda2931aea7c3353ec0a8b490959899a909732b) (br 93 (k 6 11 0xc10a118491529724c899204a9266b96a8b93fd93211b2bd16ea28528f6609cc8325dfe5049f6f6632b) (br 73 (k 5 8 0x336568b2543245b4ad0f549b227e90aa4954ad5e9b) (br 69 (k 5 7 0xbf9592a90b3420d21989219d9314845f296c62773f1a564e7666c86469b) (br 77 (k 6 11 0x7b25c64931958c95e8c9908cd4fdcc95a929f99a2f6b24ae62909219dd0ca4931454a59593129643630a9254bd2fd379f85caaaa927763294ff4c4af3364323) (k 5 15 0x19a5ca0c7d21c81398b6428fe6c93a9f13a4ba54bd))))))))
(br 153
(k 7 12 0x23e9bcfcadd4cb1a7698c845068a506632b0a6bd2763b97e4ed3190a565eaec5659a335764ad5e4dd23486629da2c90898cad7693262a2aee2f63eada6e4c656d308f247454fe6e9597e2fcb19773798a76db)
(br 146
(k 8 15 0x63a0690d0d3712b2fe5240e46a0864d1c9b95b95d054a50d2b0ba5eca5734505d9496236d4a26edb0bfa3a8241c84912b448a42bb16355acb349ea7e36d374fd2ba0aa624d5b54c5ed0c5eaec66aa6a1b6e8f27206579264f956639b69fa46142bd2c2a0942c7325214d8db4851e2064d976c7484bd3242ee2a608c119c85a1b6d7e304b9b46596a636d6726e8651606c72b6a8860aacdb2ee52cd32656ff0bb63a066da4245467c84b2a7ac69928ac0c566feafb1a93b6e6f3b)
(br 160
(br 69
(k 6 14 0x485531379f98eb189dcde4258e92a9a6c90ac77315398d6c5da8a2249f98a4f2b256931214fd0620e5647839926cd10639926af5faac60c86359765168e4997edb)
(br 48
(br 173 (k 5 10 0x994d8995d9a75d5ec4195d4a9a72b0ff419a73f5246388354d435599e51576a9) (br 149 (k 4 8 0x27f47195a6a6ea2aef6517f7fd44d3) (k 7 15 0x1b7234c57b525211761b6a4a425fe7e8334cbb66922988bb2ad4b37098cddb6485568f26e50a0a4de9220d49a9833e6e97cecff90867dfcc99fa6c919274c4ff6daa626d5331c832ecdb29aa9cf4ff4be9220d239fa42bf)))
(br 41 (k 6 11 0x90d353148c908ff4c5b614a9955afc50db669a3c48d3215320d32c752521a1a6c5758e6da9290dcc59523aea922fe7e5ed6c54547d1951bfacaa4965516b72b) (br 34 (k 7 11 0x50d5b2468aab76313f9bab695ddc2fe7e5e93750db62d6a1dfd7356ea64a55b95cc49f8e6918c72f4dba1ae636cbd5253f9b841d1d6595c9c98a4652686b99475957f526562babdb1d3f1772badbfc2f73723db65e98e17666cde422fa41dfd55a9a7f3b) (br 27 (k 6 11 0x5252112f6d8dba497a9fa433713226f3b908c99fa6c63a7ea4d6c2be8a1ddfe56e6251d6593cac2658ea4a7e9097a3fdb6bf) (br 20 (k 7 13 0x418d6c72f6db0db5ed065f4844dd245746b5ed8e5e89f325476d92333e423267f371376db0e559368f0d94da6e47a929f97b5b0635798e0fab2a0d494dc98a3db64c55b5d9a72b24e66a6219f273fd31a192129a98b6ec617683a98bb36ce636e46bf) (br 13 (k 6 11 0xff2bb3148c4bdb6a497a90a7f3726e55a3c9bd6c2655618c935b8836395e5d9a72b2a6a1a4627d265e84896f274c4a1bfdb6bf) (br 6 (br 95 (k 5 8 0x7fb6cbb0cf939fe98d0c2ed07531b7231365d9b673) (k 6 15 0x41b1cbdb6d2129a4dd24a4a43bf09f2bcab29290a6c91bf97649d92346dbb1945a38db4853fdfcdc90a92c3a3c9ba9226e7e5ed6c1767d41893a249fa99273fd774c68636caf2acbb399a72b)) (k 7 15 0x2d6a4e0da30bd98d8c94b47531b67348c2635d6d97a17e4a9a7a320ca3b6cbda9a424854d24e9db3e934337f7304c4814c9429b50eba516f6a493134e7e5ed6c51d657fa4e20d3fbf8bfca6623fd31da96354c54a4cb1a8ab2aecd3ad89fbfd27a4cac5da8e36d2b52521b185fb6cbd2c6a1b47494fd2b9395e1b75d4ad3fa28a19a6b1d245453d9198267c86764555b4fe6337)))))))))
(br 69
(k 7 14 0x15b24e98cdc528b72c536951b695aa52114549ea6c191f54c97a6f2bb18af256bb4193f56e4628b2b485262769397b1f4ac66afd5619a82afe0658c932fdb76b26e9e9494f5652929fd6d732931f20b2b4de4e4ad1fbb83299f374f52926eb9c9c66c7eb2305612c2b9ab72330258b6329a286da4667d348fd6495a4619e8fdfd2b4fca6635d)
(br 181
(k 7 14 0x56458d344da568fb25052a69f8ee5b99e5489b3349f324d1926bf8eea4b6cb734e5656c2ed064c6c63fd05819264fe477f5f9111b73b4149fc8d479b8ab1566794c4a97a4f8e627d9abb24e3e36ca92f45d9a72b17a58afc9b47d5a99)
(br 174
(br 48
(br 100 (k 4 8 0x33c5ca4ebb1592c4a590a564f9b6d3) (k 7 15 0x17ebb2b5632a22465cb3643471a66dcbca2a868fbfd3207a26d0669a64ba1fe2ee62990954dd32a96049134827a995ca4f472626dcbcff28e7fc7d035914348ca197e9bd1c4dd8cadacac436d5949c334db95ac65461eff48c3fea3472864ae63214c8db26cd358d349ba5e58ca3a932b50d3d4fdfe3fd21ac848963911b695a6f815864f05))
(br 41
(br 76 (k 6 14 0x6399a8948d650b1204c12858193a4248e63430955248359d3e91acabf056bfc87295273358e9f97a19a9b2ecd34f8909925ebfd2fc8acb1f0db182bb7f86daaea9ca54d98a8a938d339acb2b) (br 92 (k 3 4 0x15669acb2b) (br 100 (k 0 0 0x0) (br 96 (k 3 4 0x19eb1204a5) (k 5 15 0xda8aca54d41523418c72a52aadacac8ac48122491)))))
(br 34 (k 7 12 0x2ec9b176d3324265829194a544a93052123eb1ac959c09594f52956d2bbbb346456240ac26093d90863d44acb228111e8fb04aca7a94972b127b214cbfc6486daa455b1d62408cf31f0236cbb60929326c32724643cd336cff48e9a1b72b1a71f18266afe5217e9ba7c69a44a1b229bab6b331) (br 27 (k 6 13 0x4a46999a9098e6dac42c69a94b0493b242fd3e5652a3b8ab17c49afd1f26266a8a939213ca6c418674d97e4baed8e679924ac48afdb60bbacae4cd247313fda699) (br 20 (k 7 14 0x2ed371b6699772b1568f0b16d956bf176a19a71f09531ca936d6240b0290a624a582254a91065d8bf23e062ee46c7324cf256db17266a6250d1f7fb4d33bf162a894d98860b032748531a186695f5949d319b85d936ff4c527958c720cbb34e3e16260bfcaf18226d63275fe8c334cf25c98a42c74d890c7d434ada64c4c1325764ac93afdb787) (br 13 (k 6 13 0xb162469163590db95a3f2916305242c90c75f94324c6b23cb74dc54afdb6678ff49ca52e55618e5ec7d432cb2b2fd763fda699) (k 8 15 0x1234bd472b5635926251d0f4bd634d3468fa562a6b6a497329302b0a4223d6305302b08d34acdb2a56290b2494a3e82890bfccd2b3319e841bfed22544d92b5db1cc9091335367fb4d72246a3ab6bf18298d0c91abea6cdd2b2871f9392367819e9b21d639b8bb34e3e484915fd648fa57773025898290bfc589825d9374adb72714d9794d91963ac92b47d2394cc7469920a49d45b0b02295823fd43336424a66247c50d3e28512b2e04b125f912b32129aac8d34fb2291cc5321214c56163a6c64aec4fe3ea1a56d3256a1b6c1b87)))))))
(br 144 (k 2 3 0xcd41565) (br 84 (k 6 11 0x9733c5157731d4a2fd9a7fb047fa6e66937911ff810bbbfac687a569bcc426247b6d7e499315d99e91) (br 74 (br 102 (k 4 7 0x4c5c16451156450ca4c1) (br 105 (k 0 0 0x0) (k 5 15 0x2621766113d4549c5b348fa438672ed4ac71e4b10b74da1452976c1))) (k 3 3 0x4dc3058f5b))))))))))))
  · exact (br 145
(br 109
(br 146 (k 6 10 0x13f53c32559a2a94398b108ba2a76a16f9b25db0c5894aac8a5564b1b8b342865f8bc874dd424dd924ed831d) (br 83 (k 7 14 0x95cfd17062548da5ed3c50e7e4f897a793f6fa045167e6f97e5711d4891d4394a34c974d99b6f4bc2d9162ed6e3d8bba1a5e474cd6fcdc3f9164b91126452986c9699524444cb3487475be8f2fe888a90a9888f25084b489a47527647a645b91eb16688b25cd34d895a873f23d4f2fd872913345c9726440932bb5288522ca925d36d5) (br 155 (k 8 15 0x23da722c45add7f50c4ca66458bb2de066989caff5d485be5294d3ecc447a868714b3b16ed3afea18419bc8b37c459be9f8beb727c1ace6bf4886fd8cbb325395994343c9c575826991693927a7a7e23c8b2de664ad3f1cdbf1d08f17d2f53c7d0dd176983745a7e938ada2d47548a7a3b6f06d5b133471f48b45d8e9b10315a4a94254b7c4a95a5096254b1c5ba8697aed0667c81dbcdf05ec734d1e1a6992b697a2c6f18e58a7e93d0469c5d36cd) (br 173 (k 7 15 0x18637cd32dc0db1e9e8f069d1efebda2ea7a5e10c7f25ede1168f1ecb74bec6163bf8f67f53c8b4be4e1fc8f63a6c4d8c73564e8e847b7ca91be5761afc53d2f69a4e50d2f5d8488fa79544d36facc4bca7a5e8bb1ec651d2f69894a8ac3335bf2b) (k 8 14 0x50b7cd358d43069d3f06a3a6c7759cbb0e645a066f8ae5daa66aafc5b8d337d3e63a862451d27c7f4d88b364df474c727cbb50d7e1be47b1aaaa4452a7c609531d2ed664a45fd672fe7f472e6a9ac751454a3f1c6fa2ba395a544d97e4fe5637d7b2ee860c36f8df5daceb30c75b8f697a6c6189b294c3a7afc6f8ad27ccd4749b6393f37ef61aac15dd0f2218637d2993afc2a4cd39a8e10d4740d160fd4740d2f4b8fe9b59c6f977431479fcaefe23a9db1c8b1765fa777b1316199a8e916df15331d7e59879306872740f4683)))))
(br 93
(br 102 (k 7 14 0x538c45c9158507b398af2b9fe26d7295252889642553292a828ea22631b49ba8a948ca8b24a27caf2fe52264a55651d7f8ca5cc0c257571ed439489b328995cc5c29a8e98431104ae92b414c5322fd4a505178881892a99132855080c4434ca0c9b5cb1c8a8b931e9a52899a08eb21) (br 95 (k 6 13 0x1ccff4744589d939fe8e854bfc8b49d1d4c8ff484f6c9089959924c89981a2e26517184c990b5498a2e90b7c0b24a8626148498a8a8ed44a8a1490a748b4c9b24751129552c7) (br 144 (k 7 14 0x2647b1fe61a4e07d9ba6d2b29c835b82ccdc431fea73d88342b249bade7fb7c4a94a98a4e7f89b49c599164aa95324c52726c4aa95522b2af3fca549d92d508b274834c942c718e1ec9926c856483d90ac96b4c1408d331c9d3054a1664fa64df4cd17255aab9) (br 151 (k 7 12 0x1691dd2726e56cb94dd2559a3e2cd1f278bd4a8d525553532a65c9864de3a2aed52aeadd4e62544a0ded637fcac929252e6ce172ada6e9e9b88b53cdf8f8ee132552f49d0ff49d326f8f65ca1c8b41859c7459bfc9ec7) (br 158 (k 6 10 0x14553d4315e50d366189bd45339d97fa794193c5c21f4e9b9314ed7b49c4fa19be5bb1c598ee538d5b583fbf96f03) (br 172 (k 6 14 0x171325430df43af4889826f88537d9317045a6cb3051a88c298a8245a55328884ea1d52c70ee5994f0322e818ff6393ca18df3262e5ea066b) (k 8 15 0xd58f9fe9baaf2b18657a4f17635030b31dcdf2a93a45b1c116c734d325ba6c326565e89bced4f8b8a991d4ec9da1a64aba14418ee7b6385ea14a0a52c123e994749597a99a068bb54b70992aa4a3e93a45b1d2a2651d354c72aeb5a86568f660a1c4a117439ec1fdfcb7198598be53d5c350fd430be3b9ecc1182214c16c9514cdaa8e89d22d8e952088712aaf58c43c74c33fc9f6711595a2e81936c69312e4c33fd1d4ec69cad0345ece6b)))))))
(br 129
(br 149
(br 144 (k 5 8 0x2f6a8a9b3b4e53126e5ca766199a98d1c4de766698715) (k 7 15 0x5ca6252acc8b26c529614a5aa889574fd4f5454d4dca6aca94d14a79fea8cc562355111a660ac4d61d4535375892cad3cdd4639a66a9313fd4f58d9c53d774fd5767e8a9ba724a4df31e62bf15130ae2b493114f9b98f4d5889114e929be61952b11626f986304916554e75182ca8955ca665218f4d52898d1cd92cf518e9294c622cd))
(br 95 (k 7 13 0x13d5150692d3c61dfc334c12bc8f37d062bd8659d6c418dfada6f8b0dfaddec60ccf24efe2451d4aa6e2bc6195e6699e8f0ad61a3a9d356b62a74f59c8ea74d5b5a2c54d6329931ab8cd5b8a7d791ed18a7495179b8d51aa638fc6a94c8f13ab7ad857dfdbb69c8f2df160f257dfd6362d374e53d23ef69b) (br 155 (k 6 15 0x1171bea7a7aabd6c20cd326eb7bb6ac459378b5ed3b136abaf69d89b136c5a2efe9f14563563576b6bd8df9dd1c2fea3d74596694a889525eab445e7658b249ea62b3a4339) (br 89 (br 173 (k 5 8 0x33d225155a649279cac456aaa9ccf4295065553348a3a95) (br 167 (k 6 13 0x2c656cf545023c8358a44adb8992aaa3b3b1aaa2ac68b06b496d637cb6515b5158ddb0f3b2991e45e2cc59269b) (k 6 15 0x13d1456fa2e9399e7fa7f6b22c3fca6a7aacaaa8f18eb712a7b19ecba664b9d8d633ed63552945d9cb78d649a6c4d96b2decf8b))) (br 167 (k 7 12 0x4fd454f49f2b29ea675b0c64f53fb59ec14c7b419a73b2c24f68a8b26651c912b51dad867d6cc72586f883639a75b2d8c73d8d51163359e5798e832b6d330e768f28e9e87ed38b14953d47931496ae28eadb4c325727f93aa728ec313e47b1e762bc7756d8324dbb69cc331cada3f169b) (k 8 15 0x34c2b1aa8f2769ebfc92dbc3351e4b9b27fadc7fb1caf0b7419a63fcb74d8c93d8d64ed16bd8ffb58b189e47dbc64abc57b3c5dd9a5c95eb7b7c4f4953d8b6359364c6cebbbfeb656d6f23a9d4a4ffd184f5ff5b0d63d99e4f9ff3b19e4f9be8bcb894a8e9ea735b07f4fcb62c4cd418c623c5337cd63988f2ce0dd6da73b0a55dcafada2c2bcb0d9cff2987e5b8530fcb71b736bda6efe5ac359875b22c3feb6bda6ee6a7))))))
(br 105
(br 149 (k 7 13 0x7524529172d52ba6fd044e5159d91f9885c9aaa751d1fa7d9c4ed4a37d9f62d775c98630ec62b7679896547cdfa2ac4a98c937d722e58618f7d355378e86390e4b17d5c94e912b6632f1862a34f5c96551d159da632130a3e92628a94a9d254fa428b9294a972cd) (br 173 (k 5 7 0x1154e5b722a9c83d9172f172b1aeaf48eaa62c55ac7) (br 157 (k 6 12 0x157d2a66a897f55edec99be50d679c99b1716753966a19479b91551d439cc844f866a2a94a6dbb4ce9e5bf165bca759c6fe2d6659cb13363f3f) (br 181 (k 6 12 0x4dcbd9faa64de423349cac7378b94fb3a6c2ba66a73514f565307875bd37432728e9634dd1d4a864a728ecdcbe2de3dbfd1d9293329ec929f5558d3947572b30b922e2e1173f5993926e9b22e42a7) (br 77 (br 205 (k 5 10 0xb1364914742453261a2e66a728eae42c57a63a2e5151d59c9453d638ba5ea7) (k 7 15 0x17cb923cb79ff376bc8ee8c8bdfca1aba90a5ea719eb32b266aee7fd9c5e94e335631ee2f1f29e59a3e5744b51db72148fa8e42e1ccd17b6fa188727ec3d0ccdd38c7487262df4313fa7a3f93298cd2a6bd59c9b965a1c5ca1c86fe4851f8b)) (k 4 8 0x63a3c90aceb31ff1f06f8a64798f1f2cf168b))))))
(br 77 (k 7 12 0xa933c45b64cd16c2e55b5497a3b86ccfcb617f3f48726459fc22c5b2ddb266d8c3fa9e5fab72709faa4d9458ad23c364de3ed8c2fa4a5cdec379cc67a2d5e12b6f24f5b47d2e26e929732b10e4a9259797e178971d2b58eb3) (br 73 (br 89 (k 7 15 0x619ff3f45ca788e9b97e99af61d52945cf6af0ff484af3d93c27a2e6424aa6f6b57a3e5b14ea7a5cc704f673274c51d9b9175392a8b048992af21c2d9164bb0ca52e62e49c8b31ea75b1313fd1d6389ca2b2f2fd215792f2b) (k 4 7 0x254773591717484579162a51714c7722d2f2b)) (br 69 (k 8 15 0x1be831dd533f26717067c5d3a39afc2fdbe8fa3c47849652b0b3455c8398a9f754bdbe20c39afd5e19a4a90697b7ec6205454967f2b484485bea99826c8c91029798e872f448b3d5e4c4209024895a3d91e97abc9d15ac7528d937c5747ccf1be57d6c9fe8c4195a6497c9491e4ea544c963256185fa5f3f31c9790e47d7f2b8e867a679168c9c992b1a3b3711d58f22e3933d191d9bd3c5154f4f62e5ba5e638b7a9d6e4eb3) (br 89 (br 149 (k 6 15 0x13f1fea2ac62645c828a86b94886b6195298ac6ea474c3163a8ab6ff1727fcc65e5f9514ecc34c51590b7c9097e4852f538872fd6b37d2fadabc58d7b16eb656f0617852d6c4cae4df45e3ec7) (k 7 14 0x22a5690a6aabc9d30460c9c2bd92971739f97e2b69e9b9394de428bb7c24a5c94e8babdb214eaf2a5922bd17938a78c38fcfc9ca6f2124f176f9ec8fb1c6f95e266649ac5b25e2eb385b61d7b49ea622eb3d8d554e4aea3ed58952dc758f5b272b1a9e2c69cabd2725c9c93e9bb7cc79082b5be6098eb14844b95e63d9c58dcc2c5be63c7e7e1636316799abc37d395796c972c652a72d5b1e2f3b)) (k 6 12 0x29cbf23e5f94353d1f59c5b5eaa690dac5386fd0d1f53e2e59d7a29e433b25e17edf49c5f91eaf172aa992978bacea9d6c4fd528b8ee6c99a364cd4b9291414add45c9ff2f12a92b345cc85bf2b)))))))))
(br 143
(br 105
(br 149
(br 102 (k 5 8 0x11125e19c7d479be8b4845391ebf88f41a7c6557d4ca3a2ad4a95) (br 142 (k 4 6 0x60d75330c19498e56daa5ef4f2f) (br 162 (k 3 4 0x951e44ed1e255bf67) (k 7 15 0x24d112ba998830bc9307d49a8ec716cbb0de5e9174150264acca71928fa7ae44c902a3992498bea8f4f2fb5d37d1198a6cae94768ca70992f65e82ae69e99a2ea52525c9655346a905a1df5472cec9a784a9292e5637d2452151cc96f9752c497ce5058bcec888c3ab74f5dd3f4cd314b8952f48b4bd4a4be2ac3))))
(br 153 (br 102 (k 4 8 0x15697a766f9171723d21) (k 6 15 0x1927b2ecab149adaee9f9855dd152735b4fd4a27cd22a6ada7ea53e864ae5233b13f2a69fa967697d3c48aa688d144867669ea688cc44151e6fa8697a225dd3f8bb0c4162e254df9fa5f1d)) (br 169 (k 7 15 0x2ed5b2b66f09791e994d8978c95c906a4a6cde2cc6f1589dd0d2f2592fad897a872127c4aaf5774f17697957a315d4fe629d9054fd9a8b0b790a5ddfdbb64ca8cbcc9a8b439d864a6c59936bb2ad72254b917d9b1711ebf89daf72687a7e2ed434be2ec3) (br 173 (k 4 6 0xbd4fc6f86fcfd7a1bf3fa7cecc7) (br 177 (k 6 10 0xf6d59865ec8b9bf7730f7697a6c9f84a94acd2e62e53986ab2428b92159aec4fd2124339214bb3362e14a9fc5d865244d97659c5dbf3b) (br 157 (k 7 12 0x1aa414d5116c96fc846a93aa196647a7c9fa3abd0d562d912e4ff9097b4f09fae4ab90b0c9f972c72b29ea5e9094f8299a618b3484a1325bf49058976c3474b8ac2b3a949ca42a299a6fd08b8acea5d985365e82d44cd2a2a78ba66ce545be8bb24371556b24845cac59317) (k 6 15 0x28a8ed3ca7aee3bc5cff09f9f97a6388e99b7b8b8cd908ffe589656445d734f514ff3d9864875631d174852fcda6c19b778b9fe61aac59a42bb)))))))
(br 97
(br 149 (k 6 10 0x2a48b49c9743cbb17a9493f2233382a7249d3f5fa5ed9131586222b6955fece172972cd155888f275295f8c5ae5154a65e90b7c52a4229521a494e8b8a7a22a54a8a94849528a2acd) (br 153 (k 6 11 0x22264a5e82d2454a86b58561ccf6458a955cfc2a53a4bd056c87b12cbb6faf4b29569c866a3ca9cbd163f9be5dc5c5c8c92eccda9ac321) (br 169 (k 4 6 0x2ac730ad9fcecbb27666c3c66976b2a2f63) (br 173 (k 5 10 0xc53937c69d4f4e67e5e93f8bcec4fd176fa87631399f93fa197aaec9cbb) (br 177 (k 5 10 0x3367e7f43cdf2ec948df43ca91cd399f97a8ba433b) (br 181 (k 5 9 0x585533f22cb317d9fb0ec0aea5dd9c669766fc8429fab1ce7ec39be8797743) (k 6 15 0xdf64c94a8ab0aa67e5e93929f3f8ba422ccbd2c33f4864e87cecc98a78e6b0b273f454bd45d219da1f8b24eab22ebb17627239a9f3f9d86fcee2f73)))))))
(br 93
(br 153 (k 6 12 0x11707b19d0e4aa0b3b2233127a909534aca58290588c9c9790532676a2949255052b2a2c5d2bad8d537e62b92a225e82ab24a97f5b304ca94b858b967416571d2a6828b98ba42cd) (br 161 (k 6 9 0x4a6c6cd49c6fac696a4e82c7545153aca7a21e424852737e0a31d9a5acdf53c63aa641414cd4865f3b) (br 169 (k 5 10 0x14525e5bd3d2720a9794fcf8ff3f92d93b276b45d0f21e2f4c9d8d455ee2f3b) (br 149 (br 185 (k 3 4 0x28b5d5acdf) (k 7 15 0x17b45d6b43cb597e53a76558f64bd752cecfa5e952fc9dc84b5b35054183fe5e5f8c790a0a66a0c860e69559ccd48505298672dcdf5a47f9ec4096e88cc5153189922d1721cd532497a2222e6256b34bf6ed214152763163dda2e538a6172ad94f632bb7b9787fd8cadc9ed62fd216f96b25e6337f8616b45daa64e7db725d871169da2ec743c5eb7f26b3)) (k 6 11 0x10516fb5c8490a9f2f37c14eb322c9fb59bf630649bf2159e4cc9a426fb1c13652b54c931cdf59890d8c954199b170a8972df58e4373)))))
(br 77 (k 6 13 0x1634858e9929ccfc5c29ec2ae66fb1cd54ca2e4f888afd214147fcbe9222e6fa56b62424c54524562df10e4f922649aa9945d72b3) (br 157 (k 6 15 0x8b25c41c9d7350d1718eb18bad3e1e93ad68b8485672d87a0da1e11e53ac4bd48496b949d1d6f82d7552a5aa355056c8588f64ca45be87ae4c9192a493d90c9c549163652243d3aa525f1d999feb3) (br 161 (k 5 11 0x14a93aac97a3a939ec18e999bf4f43d724bd058e921939fe19a9931d0f29d3345d572b) (br 149 (br 89 (br 127 (k 3 4 0x2925cb1ca7) (br 147 (k 4 7 0x5c863a550f112c521172aea6705) (k 6 15 0xdf54e9e41517998265052c6234f4a67e22ec74388bb1c97962df326c62a4d958cc9bb8951e4b187ae46391687a948b97e52d146fab637d495f898cfd338286fd8e5f1d))) (k 5 10 0x24e9925cb1a7ebd97ec743c21e7e87841aa64ab354993a2ca71518eccd17)) (k 5 9 0x1272951d45c45d2f5ca3a9389fc752f399ec4fe3a988c94764e8b11d4397222c9d5299eab))))))))
(br 129
(br 155
(br 102
(br 136 (k 6 10 0x5645653dc2a6251c95d6a649eab6a394d5254795d3ca3a7e95ccc27b2957ec6a3a56df149516c717) (k 8 15 0xc14c55b4ca7655d1c609129fbfd1728e5d152b09a42ed32958acd45315868e53e765fd8d8bd348b8db2ad3b56e8e22a60aa298d1d17a695ab113b2aea28a8c2aee98d44b0c555bb19512a33145561524bbd755b22b4da3949564226b2b0b04acd6c8bd35154c5765694953657052f657498b7d2545d3e36d7b4ed2229d275653b2bb31293b75d93d262bb93f4f577adaf75d2ba9ea2aa4b7d17b193d2c6acd7533a395d37c53a4a6fbfc92cee5729))
(br 92
(br 100 (k 1 1 0x121) (br 93 (k 5 9 0x5fcc1059b1d328894a6aa5463a630518e829ab21) (k 6 15 0x9894a6ca7e5495e9b5ec932acada2e5384aa0dbea7d8c2c52136505b1a44a794e56d316fa674716544529ba93b516ce4ccd58293351d0590cacb2aa688a2f39)))
(br 127 (k 7 15 0x242c90a92edb64e84f976952f5216999230441a7aa9b4eba990bb23c5da54a948460d7532610db4c95e6f1b22edb6a704daec6f176bf338c1a76bddfcad32563aba7e53d3cbda7622a988f457364aed6e8e59505568db4859234c4554edb4eec627763598b148656df0bb34c9137efe5fd9295b1b25) (br 87 (k 6 15 0x53490d1c95c151716288a7aa3d155908f458a3adeada6cadb4c5f23cb36f94e928c954d3d8bcec56ca6e2c4f95b3b6f98f311169da4b27) (br 82 (k 7 12 0x594685516da7a58d1d591398bd34b1a72a7a8e99c442434fa3a0a53a66aecc499ab2588c74ccd982c9cb791e2ef7f4f88fd7b3e2d2c9aee8adfcc94ae4a13ed336cc72b4b3095bf9b6bb32482cae9f3b) (br 147 (k 5 9 0x5d922992ba8b444a6abeacaa74f4cd3b2d29f98325) (br 152 (k 7 15 0x6da434728f5914fa3d3451d4d6f9825d8df63c145d922cda8e15150efac4aeec2d8cb1ab7476f8a9d8cbbaea672916f58d3e2c69fa395a2ed47a7cec828ea15db1ca54d41522c69639d899b6ca7cecaba3911534ab9c9cc51d5da694d9d8bb2bb6351e52565755360a7d) (k 5 14 0x4862b95564911b44568ead886b72a4ad0d6b31a6639b65d9674f22a3da9cada2b25192bfa9b17))))))))
(br 95
(br 139 (k 6 13 0xa929e53abc9f84e9835760c4f2f54a5788f48c9c294af608af508359165d9369d15c8f48c744597610b57664a75598ecd13a479166d956c3) (br 153 (k 6 14 0x294af30eb6958c3459769d2566da3c5298657a56ab23ad554c364cf4eaa64ada32c5566ac1493a6218635d6cab36e3a4f8db649764465729) (br 147 (k 7 15 0x529837f5246399325143515317f91e47505638996ad6c2a647d746adaeb6a7a4b6f11d3369e618c992b64ad8cd45956cf0c3495ff3d16e2fe992dd571b9572b73d5277e2b6a6d753fd189fdfcb723f2a574b723f0e574a61acdb2ec9fe8cde2f495a1891575534598729) (k 8 15 0xa13051133ecf1d56494a7a90b3429ef2ae9beb5cc45455b55662a1a722b66192a53ca68a9294950d39afcac58d6b57e92a28c79893127b5d18e6d9932518257a9e86ff18b5ed5b29ef292aba6f854692a6c74c34e45598eb5cc54595d5c7faba5164b531361fe8368c4d2552529db65d8a7192515feb5abe88d6ca1a8b6523a5c62351456574f28a8ea5624473095cc5be6ca6c0e6b724a53a7d363584dd8eb645b34af0e6c3948b5b0c5654f61d6d2b0892ce3a9b294af4e895b349b295252bc33b0d56295ab3f))))
(br 149
(br 144
(k 7 13 0xb4d3c37dab49293055545a6773929253d3429ac9304cd7f993664df6396553453af4a6b26c214a5cd3c991fedf6ad1c415653568f7914f55e76354b2d3cc1a3a623fd634ecc368c7faaea7a6d4463882b1347536c22bd49295ab1520a66a6333)
(br 130
(k 7 12 0x2acb0abaa4ca4a1ab6bca8eff18244b1eb1ae4a4927222c3336c2525154fd33c5860c74c34ee5253cc37fb6456d654a49fab929635159f9314ee8e2e58ba7b4c27cff098a9295529fe6f1f69e26450d2539ae93b4e64ac707d2e69e4ca66d5)
(br 102
(br 136 (k 6 14 0x56c15663d368e5c94d54575a4a6694ab629a9f1754f989eca4aa298a9a6d1724ce52c11517f98ea5) (k 7 15 0xc730489a3951225fe132a7d1d5b0dab091e60a9d634d03ba9d336088b4ccc320c2a4da60a9d252e56217437d42589233f1634d16f15224d208a2eabaa69441deee16962c11ec4aa2444e54bd91369182b94cca4514a8bfcc7a6a94099a6a849114248cfc4ccc4f62dc98942994497726c8f2ad3131d4a5455b1656124b294cd831d))
(br 179 (br 60 (k 6 12 0x1aa7f98f5b10248ac65991ea79fe69a9c26cb343dbe51da663ae49dc9461a7627694ae48ec957f3994d294d5de961306f6354c144a9e95) (br 53 (k 5 8 0x2e4618df30efe95069982b1bfa9c4453bd3af64493b5dcff18f3158d6c515625153b94a3b25) (br 46 (k 6 13 0x7d2665299acab91474cd295ca5494a3a6aa222d294d14ff4ed3158d6c5ca22b18df3056b58676619fe20c4714c7723c2f15c619fd8329d2b7f2ca94a3b25) (br 39 (k 4 7 0x129474949473fd62b2ae47fa3b5b16325) (br 32 (k 6 15 0x30c1be99987a72386d30462de87737c8b4cd1223ce6a7a544aa9e4d0b358911699b264a9c998df2bcc758ae49d94594a3b25) (k 7 14 0x3fc9491e6a9fe63d6c4d9fe599a664a9c30cb36f95e63ae44ed4594c9460a2a2bc362be4ed11d3d6c53a67bd22a60dfd2523899ae4d3af77f494e634cc123adf22d33495124969e950895ed39ad8ff53864b7caf31d724ee4a51d334a42257ba3b7ec19777f29c61933bd93344d6c8ec952a2509520ca72eefe1726a9feb1ad9294764a33)))))) (k 7 13 0x15f15b98a22a8a2b4d16b6acec26db2639ab29157a292d515311be61593514542bdbe9298664ca67656ca74a69a544ab2869fca455a869fd7dfe4cd655355188853d114d8b37f986494a745b7cc116655b1f062235b6ada165d8d5e5154cc3fdbe5598263e0f3eb1)))))
(br 89
(br 173
(br 130
(k 6 12 0x16f3fc57525238ba58d129ccfcac9399dd3cb799e2256b4e67eafd0c5864a6199e7f9255754f639ab2724e9ec5c5c91e2c59e6f9ab33)
(br 88 (k 5 10 0x4cd3158dbe58da69113b7f8d35c94a34ca924d370f0ff6f98263ab454b24585453567663a9b39) (br 158 (k 5 9 0x129253711fea6d442969a30e533117252936619fe176b9224d92792b11172c1) (br 156 (k 0 0 0x0) (br 74 (br 186 (k 4 6 0x1724dc3d8d55445d8ebb) (br 135 (k 0 0 0x0) (br 170 (k 3 5 0x4cece8960d7b) (k 5 15 0xbd912a7ace22e5ed647a2a49618eb0a0c5492f5acfb231d19c7524453d274ee3a3ae0c579febb)))) (k 4 5 0x4c4993049108ea792371))))))
(br 185
(br 93 (k 3 4 0x1051aa64ccd0f) (k 7 15 0x4fd27307332c26aa8a23b3f2429fd3d5749d3324e8eab31735857ccfa19ad5749d3325dac9fa1e8be6c4fec2475aaa29fe7b0958e8c7528d92b5867faac7f8c34964ea798523b5f59d4f1ae6687dec5599bb789fa2f8b66f069b))
(br 167
(br 93 (k 4 8 0x88a7a6ca668aa544f171325399d9ff21) (br 77 (k 5 11 0x9ea2a4aced7b0b94f49f9da2e9393bbde0cc18be2ba924312a4e84acef0f6f24e8baf693) (br 69 (k 4 7 0x16b41cfd2743d33133546c2529ab3b) (br 61 (k 6 11 0x1054f5211728ec5cb2a7b27099c75554e60a6493990a7a3fd1d4acec908acd44d9456769e91d41515999334f64f7b) (br 53 (br 189 (k 4 8 0x1274f5151aa7faae63b26a19593fdbf3b) (br 197 (k 4 9 0x1933f45d2714920cadb8aaa879058e9933b) (k 7 15 0x6799c531feacb7cb794e67939474c99f8cf15e2e93dac5167e93b7687e4ca28cf31c6f27a9729e765acc38ba4e87e0cc3adec98cf72c8ecc54d5dc9eebd97b59652d73d5e777431bf33161355453fd1749ed65ad1743c7e2e49529ca60be53a4a7fced0f6f829dacdf43f263fcc0991bcdae860ff9db7d0fc1a67ab))) (k 6 10 0x2e5c531c294c358a0b7d1724edac2e522aa98f591be63bfcc908325457b791d3259e5f559326664b))))))
(br 197 (k 6 12 0x19e23adf35adf3b58c67adecbd5cbb2aa4ec6b4163a649773343c5be7694a66b1abf170becb925524ee21eb9294ff55af619f252dedf45e7624d6f4d827a7caf43d7743) (br 203 (k 6 11 0x2ec30d5e5ad9eb79ff3b43c5be76b1c5c7f95f24f17474ffb58b4daf5645f3649c73294ff55853abc5f49d0f5d89e9b2a8dac87c5e7743) (br 161 (k 7 13 0x9f55d6f63cff28a989598e89fa7a5f938a77fdac2f8ffb5895e3899dad6fb391e4b03bdbc5fb587b53a665b27abd9fe90e6c33cd35c8c7529feab27a6ca5233ea22bcdf43cff5396b172a494e1d896df1928ec96df3b12624b3bb7a6c3255eb7963afa1ebb) (br 159 (k 5 10 0x4f4951618292a193295bd3358cec565beab939326d66b1294ce768b1fe87aacc18d630e769b) (k 6 15 0x15a177212b2a2ac505b29b2494df8a949516522ecad5567b3b2628e83d5d4d957d59294b7326765ad161933b5651dbd9565dccd0f))))))))
(br 83
(br 167
(br 127 (k 5 10 0x4952d09f4d8e63d8d9419773b2a296d1c4b5256db564daf69dd0c4d9770f) (k 7 15 0x579a73b1ecdb2d29f87b988c367a2a608acced7b36d1e30c7b26d7b2768f39d8464a222ec9b476de27705256fa9d04fdac6324cd6399171b4636998645ef628e4094a64a0cc39d82f71ab090a83324c33d8971b4a52b77b4d976b9098dad394ce225eacaa6a8e29ab4b6ccf3363b45))
(br 161
(k 8 13 0x6b1ec2b59a52972ab36c559762acbb608cd3dd8c5dad64862e2acdbbb8db2ef665f17214a81584914463a23a92cfc7b2959a0d62adb69f0c53998a6c3d84f8ea41b34b92942e53f77558528f79b5ed36732ca9cad6bd8cf284c93d9a61ed365dabc57929c393e30e831ecab6793d4156513f8759ede4864a33cc94858768eae11ea525cc11a6cf584af8b8cd4f61e3252516c4ba6c4bb6dbf3b0c92b5474b8c93d887a5ca54fe4a27f258e8df968df364af98982ff)
(br 185
(k 5 14 0x4e430f294956b4754dc896b3993e586733f48487b0656eee398cf43d8657ccc9ca7ab1a7f17)
(br 191
(br 163 (k 5 14 0x16b2c33927cad854a5b3956d3f27d7b5bed627edf56f2a5ec6db7f465ada361b0f3b) (br 159 (k 6 9 0xc1b4e9cb6c61e6c92b4661b0e9ccec9edac3265282a6217c324be8aa6c9d916af2395543c3d1d4c92ea735b) (k 7 15 0x56c23aca60a4a989a5274c94842eacabda7387655a308f4bb0e5799ec328a909b2c1a2a9edac988918a8db4b99edfb38648faacc94c31655ec9f94e1da3ab8b78d6cf4f49699f5b8bcec2c4cd4f5654e6770f)))
(br 203
(k 6 12 0x1674f4cd1655ada74e6b63fd0fd196bca84ea42cf43d8619f671215659e9e93f575de4b3b21ec79be57986bb8af30c578bf3bb3ccc4eeb717)
(br 209
(k 7 14 0xdf55cb70ab9be9b22f36c9939b591d3248ee44b19928ee9c94ad67f8c539adcfc3267e9499ebba1e7f88aa7e9cdada72deceab9571fe9cd6f0e2741ecb94c9920fd624fa6c7fb6dbf3b2b7172eead8d39933f27d0f37e763995f33)
(br 215
(k 7 12 0xdb27eaba2e998bb5c8a4aab3b03b61e775743d3345e4bbb27e36cab5bd852ed179da8e6b336ddb5661d9530e7687a8e8ba6c2e5be4799eb79fe644c947464975399f96b4e53b878af1926dced779989b34eb2ced778b8a2ce68f5b)
(br 221
(br 153 (k 3 6 0x39b34c3605452b71d) (br 139 (k 3 5 0x13b10f596775b15f3f) (br 157 (k 5 7 0x929cd6b32ab5a7ba759492b0f390ba4a51dc88ffb2a735b) (k 6 15 0x4a52d4e44a52d4974e39ad623a2bb63325595151dd3ca4a2ad7254b42457961d1d94a5b9114594a5a31ada733f))))
(br 227 (k 6 11 0x2ec9fa2e998b79da0c37c7b9d82c5bf3b14d939fa2e9b13f4ed174cd068e9920c93d9bf3f5dd3345f4e9caf75b) (br 173 (br 156 (k 2 2 0x51561) (br 189 (k 1 1 0x147) (br 178 (k 3 5 0x1573fd0f45d47) (br 46 (k 5 11 0x1071d0bd4ed068bd8c41d1c4192a9ec3c49562c90f47513f8ea2e99993a7) (k 6 15 0x6fad79161d7719212264ca505193594ed1d1ff6b23cfc9da4a8ed5c61e768ec3c23c5c274c937e7657986bbccd47))))) (br 163 (k 3 3 0x13b2ec99ad749) (k 7 15 0xdf1312e5367b24bab22c6b2ad6b24a4fc90a9b9530d6e645492e4b2a529ea6cd594d9b6f94960d3db5cec26f366d99561c839dd8cb5ac619e9fc94c32fb875ae775743c5be771716f43cdf35845976af4ed0733))))))))))))
(br 77
(br 161
(br 111 (k 6 9 0x4a45c99aacd6c2c6b227c899495b25561828b98ecc44c4a148491549634d1691dcd94f526b7959adcfc5890264b662c4ad6d8c697) (br 146 (k 5 11 0x935bcaf1b24894258976579923fdb75b0b6bca4369156335b73f) (br 139 (k 5 8 0xdfd3449a537725cdfcfc5ca7fab29abb192638bf9fdb6112db1de7f5b) (br 167 (k 5 7 0x31c6f2ec6ddfc4c9766ca545da7eb90932ee7a36cff5fe8e0f74726aca7d) (k 5 15 0xf57a26a424a921ae840a94f21e4aeb6d21638b942b0e1ed9a4883d94a21b6c98b1d5227d7699)))))
(br 179
(br 139 (k 3 5 0x2ecaf9daa75b) (k 7 15 0xb73fcc92628e9454155dc8df430e5311187590cd9b6c191dbe8e98692dc5390b8862b2ab5553252d4e5be284c92c57192ced531b659464dbcb2a7b839d9774f1be61aba9c8515bf3911f4f9dd1c6fa7eabaa62ee9f0f))
(br 185
(k 5 10 0x1255951d2a6475292627fd4eb73f27294a7f470a92ecc72bc9d18763326b7272b69ea7317)
(br 191
(br 173 (br 139 (k 4 9 0x4f44bca48f54b6c9d37c5295a5eb1c66a0abb) (br 135 (k 4 7 0x1251fe8ed3d3f0b64e992113295954d325bf3b) (br 147 (k 5 7 0xc922c5d98e991b664c945d95f4f12ea7a7e4799a3fd4ac3) (k 6 15 0x125105aea4a8e8c31926aab288a0adf57722474c92e8df4755d495129ccfcac8db2be3a36d59326774f26292bfc9c98753e7747)))) (k 7 14 0x4454d9fa2e8ae0c4f5159faca87adf531155dd61c19b2b28b2e0e7a2eeb2e0f7e31caf2b94d455314fc639be579b64315edf3b14d4b5514e469da45a55190ade9cc54b0afb779daa74708aad33b45e425a5154a99abb1fe51e9ac9a2b7b))
(br 197
(k 6 13 0x1572bc4795e45c9c9dc3d171be8b832722df64d571be892f8dfe38ef3f0c99dac62bc9f9fa4e878bb21ec324ec7ab8bb24d6fdd8d331ca6c995b24d2745d1e11db7ab73b43dbf4f)
(br 209
(k 7 14 0x27661d1d575bc7fade57c9cae95e6fa4b3f45c6faae27248aaedf494ff43e766442656e57a25399f92593a2e5f27e878ff5bcdb5b93f5bdbe771a72b7174fc579873b3d95b2ed6336c7e298619766dced274ff2643d3f0cd5d9873bab82e68e2193951eb62e7073b4fdbf4f)
(br 215 (k 7 13 0x51ca99399daf65dd24b79264a977911479d976b91624793f4caae4595723d8654ca9cfe9e30d4fa388f54d574fc8b53e1e28e7f9926dd3e761729eae2dbb5aa4cec9c8c91de533f6f86da3d5737e2f5b) (br 221 (br 71 (k 5 8 0x4ed9345436e8ea994f29ec39d8c79391d8bd6c9da4e8b90f246b6b9) (br 167 (br 111 (k 4 9 0xc9476de5268eadced6343d7b) (k 6 15 0x56cb7a8ebb9714e4c951eb634c9f31f066d93f45ec613d8bd6cd951d693fd77456f67b2ec6d94c57a769fa1f931a643cc7adaf66197757)) (k 5 11 0x2ba3395e6fcfd274ed170c3d1cc76fa4a7f894a5a9cb7d5d4967e93a2e37e1e5f))) (br 227 (k 6 14 0x51c932768be0ca3a4adb2ec225399fade87a7643cafa78ff2bf4e36cee43d1e15f2753d8f5dd3f338a7cec8ba764954256b6c61d4f9de7dbe49d6f5b) (br 167 (k 7 12 0x4fd3164d5313d9292b83173471924ed4743da651d173fd0f6389d3255e4ed0f6fd6c4fd7241a4a34eb8adebb9ad9fadeac28f3b43f264ed27ab8a3cedbf7b1113fd1751cf656d174951e4fc9f285252c5bedb19a90b26bb) (k 7 15 0xab9fedf4946faba928df47499495129ccfc57a4b771beabc3cabc9d1727a16159539a3b4eabadedf496762bcc393a2e8f0df9faee494ff43d7755e7693a2e5bd8f49d174791cb7a8e4ee1e2de7e8b8b7c3d3f45dbe77)))))))))))
(br 161 (br 59 (k 5 11 0x276cf31c6d896932ac87aec4f9bc5d93e678d269923174ccdf0ad698a56d9568f) (br 53 (k 7 14 0x1ed3b18edb10a8ba6657aac242c75acd32ecab5c89dab65dd5c7b194d36684f964b11bd4a36c9d34d220611f47b4b8fe3791ed331c4e9b2ab7f860902489724e9927d13a649bd5e0bd4f9276b36dbe83) (br 47 (k 6 11 0x4ec7b53c9318e52b6c92a66b0aac276ad8aec73d8ab9fe5e90d6122ec7558c72d863a550515652b35761a6cd2f455bfc91295b683) (br 41 (k 6 11 0xb93fd5e67ab67b62c53cff698b64f95f3b0c74a99abb0a54f98e4894f5db6c4ecc73d8ff4edb68f) (br 29 (k 6 12 0x2d260ab725184adc5d33264df0ab37d5e4ecdb4b9776719e55976579bf7f0cf34cf615f1737e766d857ccd568f) (br 23 (k 6 11 0x1ecdb24a99aac559761ec5b0dedb2ec6399e5d9869e4a56933d3f92891162a51761babe2e2ac5b2ee6625dbe83) (k 7 15 0x33cbb24222d75875e46115e879ff2513f174ccdf1251847fa651755ab65d9be2d8ff1bc9fc951737db77f18e1f4ab579be36d2e2bd77671a32e5a74cd2545d5e45d8e31caf9d89731d4715db6334db5dd3c20c2198e39b3d5b3fcd32bcf61727b4951712cdf9d84fbfc4b6d91710b252649395e52ccd568f060c94fa3093227e2e999be37cc715d3333cb798eaf2ee9e36cbbbf8579ec2bb6cb0aad1e23))))))) (k 7 11 0x24cc737caf30cd315b8b861d6e8e4455b999ec668b93358e578cf27ca3ab67b698a3aab5961ceca492a928a6abd061625e952cf37caf34eb644467ac58d217168b1aaacadead8c3498ae56d7f5268e8ba66db))))))))
(br 127
(br 105
(br 161 (k 7 14 0x126b7a6d7b2ac37d72b4a222a2cdaf694e0cab12e6fd6e7e5550f2a33b33687d6ea6b3166618b32bcc31dc8f4dcd625850c94851293992242a6442b0d369d8c355af413659cbef6b493b5054fb7ac626c832ccdf1676f58ebaa28991f5250dcdf9b892a920ba44a0eb65f13e55d9cc8ade254d692d3ca4ab6b34de7edb1b64967647442aba99283251f5362b48347566c7) (br 157 (br 155 (k 4 6 0xa3ac7211665ee14a7d2553) (k 7 15 0x5c88731cbd36ede59e8e5d84fd4559682c3a9e928a16fb6cc7ada6c6f86fd9ede495492e4ae505761bec9aaeb5dbc37ecebbc58a0e45492e72e1beab8f76f242a4aa6bba78b1d9cb78649862a5792e6f8ee2bcfd8531c92a5f4954eb6b3)) (br 177 (k 4 5 0x2cc4dcab3b85dd6d66db) (br 155 (k 3 4 0x11d4fc64c4caf68f53) (br 71 (k 4 9 0x4d97a50956db2549f48410f97d6db6b3) (k 6 15 0x18f2f15eb7b269f99337d9f5bd1515d17cfe8a90a4b90e6fcfc5e4979f8ef476d95363d6c1325290a56956db13f53ea6bdadc3c4badecf86fa0d9b9f95b13292ace5ed5ba7cbd57a9897d4e1eb3))))))
(br 109 (br 161 (k 7 12 0x10d3649986a9334c102faa4a79f84fcfc89669827f18253cbda9e7e9725eae89e96e7e4b4599865b939515152729f2d4ff265455d49c93cfef629cc307d549125892748acec6df0bac9cb616e7e2aa95a9f755755130456a573fc983da7e834aec626ef6c7) (br 149 (k 7 14 0xadd04418e64fa64c3d3cc32d697acc0fa9c58d51a08b3a785dd453261a4b0f0cea898296a5c2ec9b29b26c1ae64bd2d1129899c7b419514b4e64a54956c448f683b1b1c4452ead9121cee64c58613e3b94f4d1064f91e89b18588fa972ec91444a94b566df28a9b8a09be9daa7494dca9c96ca10cbb64c9dd8eb64b4c1a3c9cb99665cd9358cc32cf5e64d63a78b356ece9b841966df09330e9eb4a5d4f3f) (br 157 (k 5 9 0x8353cdf2c693a1e2995b494a96facc8f0df15282aed6641a9c419660a95dacdbe20cb354e4f37) (br 177 (k 6 15 0x2ec5d8ef5b26eb3a7e8781e532449623d8ee24c7b20d22df3049bb261be5ebbadacc9392f2bb2730eb663afc37d2fad8fe8f0434dcb36f976a7) (k 7 15 0x2a661deca72b6c714e5447959b7cad9934bd5359c3c64cb3a9e4b9063fb0d53091555be60a1eb3adcfc5ed7f24b93067549be3ba7e23b0d5313f6f976b30ce61afeb7272a73702b5ec5ee7f2fad8df54cbb598a9c3d1e53a6f730b364e4e30d732cc2b9fa6e879274dd3f43ea76b))))) (br 97 (k 6 15 0x2b73f1be7729cbf54c2929b56dbeb320a6faf41ed2a5e93fb393f2f60a5f8992629f8865e92e56d672f60c9888659d9c12f5b2e49559ac4a0acb216f89097ea92cd921065f94ea94859b2b) (k 8 15 0xa3a7c4caa42548356d3228e9520d5ba088350e4ac729c53b64b28b92a55e939511524c9075b132a0d2494aa24cae44985327f2f2deb7256387326cbdac6b917a912a414a8a2526b122575c89107d48ae6b612f5b9285c8fba161c35add4eb117b163ab1ccd616c4d8f77b58eb653a542c4a9b2af3216f853abd92b32ceb190626437e42d51250d54f90b24bd59813383a7a4a8312d21d054c5514853254acd8e25537494879bea73063d8cd8782252a90e0dbe224735964e8312a4c94d1aa66b04a5538cd298a9254bd29eb29ed855a44c92144527a09be892caa541d8c4aa0a90843d7293a646f4950618f2f27d7e930f6bc95153d415e5aa4bd6bad92f87a4e94849453a8a52992a58e2a295485beb3958bda1f4f4dcabacc17b5d49565a8a8a968954bccd8784de8351596c6594b793caea6bb))))
(br 135
(br 109
(br 149
(br 146 (k 3 6 0xc754d4533466ca52f) (br 164 (k 5 11 0xb1d6c4e6b65db2ea8a2aa5252c322294a668ab3499a2b272caa9a5345) (br 173 (k 5 9 0x8f51539166a9889596c6a7a8a9b27648c9c6353fa7899255129cb344fe9e448589371726506a5) (br 191 (br 38 (k 4 11 0x5153b5054f98a7f29544c145565) (br 29 (k 3 5 0x94a2acd30c9b) (k 6 15 0xa29294559ab2a4e454995281fce69761a0c4391c334a549cc34194c66a4e7719a25d868f3569b0c310f0634c775d936171294559a20d4a938836188e31c872aca61fc574793629))) (k 5 8 0x98d458319a8b987294546694b3327661a4e1879749d0659533a788ac9ca53b87f24d37a3)))))
(br 89 (k 7 14 0x20cc12556e47d3c16f6f17c432ecdfa796f06c432ee933b58c61d2a222954a51da7877334941dda61bd7629452b4c4da5d1e4ccce1231d2944a5232727eaecc65e5b9174c4107295152327355bf5b163978c34c53961d2f99aa767) (br 179 (k 4 7 0x13312f23cdf25ed354eb69b) (br 77 (br 173 (k 7 15 0x478a92b90a489b2106a9458861325286c5717a436392f3f8ad6fd8c5310a4bd935498e2a4ad6fae61194549e2a1bea92c48148a4c9394f6685856f9cd0677531315688f51481284c9529621129949556d3) (k 4 8 0x51c96ad269ae698dbc9313da6a7f63)) (k 4 8 0x4cc69b34b99a649ac699c744bb0c4cee331)))))
(br 149 (br 151 (k 6 12 0x2828b9beb5894d248329cb916e955d8b75ad562d259d4d154a5873b12a5498ecd2528a8498fec1aacc3d186ad4529456fe34f295381fd8329d7b7d62cd5113295c86396b5c9aa894e6b731) (br 102 (k 5 8 0x2bc99a2a0a6932de524c54d49e22ab2228bb4c54a2ec3) (br 179 (k 5 9 0x49666ada2ab297d176c930e53452fa4cd5b8889fa0cc430d4e9997645e4b4f) (br 186 (br 67 (k 4 8 0xadb1cc9172a2a76d326cab30cbb) (br 60 (k 3 4 0x2e49b276a2b4cc3) (k 7 15 0x2229da8294d842948b599866f31c19f3e9b0c7244d35c95e4d9562cd86b11154cd4a4a572618b94d8c12bc932acc3588ab2ecc32e7762e4bb30f062528231e22949aa2cc9b2acc3588cc5393631d761be9522d862665da544aaf6b2d6ca75990456d4552a4e6195128b295c93c578935c9361cd1537d5d6988aa55865d282516521bc9b5dcab30d27888c134cab30d626b))) (k 3 5 0x94a66b92acc3))))) (k 8 14 0x5795b6719c8f1294d91f4f23a989312f5864bc935991d4c4af15259b0d5623a9b22e3591ec32cf16186c199b1d1674f49ef625f1712f4daf4c3b591d4c4c3334c75dd0c9f9658ea8a29eafa999b5b22e45da6b194e4789e92f4f4cd5dc5c18ebb9799b49a1845d4e47b4d5627eb1286cbab72f14b3d3249790e2952abb598cb9735399eb322e4be9266a7aa3d0d873b286ad88b97aa756d5614f1753d532f5762c59f4f431aa7674752f12a3c96249d1d9796e8b27a8e84330e5e5888f2f7434beceab27a4765e98aec57c379925b94ac6d6e5ec1917588c92de7aa7ced6733)))
(br 149
(br 147
(br 109 (br 153 (k 5 8 0xee92a6e9f53cdf12aad8df9ba4ab3125398bb36556bf) (br 138 (k 4 6 0x18637e774d324d518705) (br 163 (k 5 9 0x13f4531c5daacbf8ce933066ae8c559ab4317f530e65daa6c3) (k 7 15 0xab68c6fcdc8ec94a294554c60b0eb1dfd0658c8baba17ea5a0d24df1d8c1269612eeafb1d53928a7e0cc1a4d6354cdf9bd946392e07b37d8e5b97e31d569ba0c4197ebbc193f18f4f37ec62c6672ecdf59aa62ed6354d875b)))) (br 97 (k 6 10 0x172b3455621668f2757edf1475954d2e592a0c850513a22b6154e0ad90a94948b25556062a4a2d212551ecd) (br 89 (k 7 11 0xd51ab5b5e4c7454929065c8df4feb6cfa668aac4446924c579365154a9112cb419ba4a354c95e54d56d11456eabf13f2feb68a848af299c9499ae45fd6c9292560a76c986f31d6e47cddb213299ae49ba555b455ab05282bca6721) (k 7 15 0xab12115ecd5d94d63133358af4fd57432ca27d4f37caf10e66b19ec639b228321415763d9cc2ae6612a92aece6bf15e6c933a1a3c3392a444b745d8e45db218ebf4850533576831396695e4f8ee29860b35063986fa0c8a87ba39cc64ccd768b0a922c95669b20a65ba0d8e0563da86bf14c5f9dd7693037eb78309c975cd5315f3b418af2fd2648505126bf3984bd1d65a19251f451d9a9945d569b))))
(br 153 (k 6 14 0xbbab71d0add9cb15d505caaa688abc2bd5f15e9f1fcdf0df43aecd32c6ce82ae436e3acd28a52966bbb0caf97e30d66448cd6085c99a44b7eb763) (k 8 15 0x9792610cfec327cb323a5c99a6192f25f5756e765355b12f59f2666b4661a8757a7aec0c9a772f59ae51154eaeaf32ead864aa48514f39598b361894b04414bf36ccd60e4c5170a4bc82abcbfc9accb2b2ec6967a8d34a795e2bb4f594aaa235797d6d77631265f8a6358814450611197a0ab90c197a0b1d4ed4561d6620b1d3353b4455613688a4c5309b8ea0db6c723a6184fa9f67414db2ba2933b9ccbeca27666a3b2f2bc66a7c4bcaf9d93e8ea5c8953c14f3b4765e4bd755793eb314a4bd7266b06a225c8919ac115e8eace52d30b293f1d51436d76c1ced66369831666dc74cd4492e0f62eb2abdb024bb0c4d8f636d673b336b6df)))
(br 147
(br 109
(br 95 (br 57 (k 5 7 0x16f532a73729e4c6676b0bb24e9e0773799d8c9be2d7f) (k 7 15 0xa6a62648df1fc8b54d3354a451128450b64bb122c107f2848b224bb2c2c14387f2ed4a152674daac2849927c254755dacd0e4d8b0aed4ad50b12ed261524a9564fa4a509268713ea526cbba18528fa4dd0c331434396283b194369c3f4bea6c7)) (br 89 (k 7 15 0xbb494c9ccc1be9121cc3949560be4f99c5b354a7a5ebb37cab4a86fca56f54cd5d184ccdf6f2669f266df4fe9292d0c2a48557cbe25e248c5394882fa9e97b652e194572ac9e474916096b53d431bd2f5d9395140ca5f10a834897729355bf5b0ce5ba8617d4ca8299a762fabe67548732458224a6093bb5d7d6f53c4c93ea78f66f5d8526c658cbbbaa7e91139ada6dbf37) (br 155 (k 7 12 0x3796b4fa4a8337c2ef06d39be9fabb5b08356d9b5bd4c4184faeede9f848a7dbf430e65d9261d93e558df2ae87331be2ae66ada76177434ed06a99accfade6f95d5bcacad73fad893a992527ca0dbc6f37e869b) (br 153 (k 0 0 0x0) (br 167 (k 6 13 0x2deb4e8cb2adf915252512e45c9f30c4d8a94f9425e96260b1c9fb7c96982b4aed0692d0c087a70912f8ee58a4cc328f45355be0fd2f30c6f4b851dbea9a5e8324d8f5b) (br 191 (k 7 13 0xa3b7d25326ba917832ba2a62e4598e4a485554c73553b6fd8c22b915ed6525e52c32825e9226c98e27ea92c5be4b8a097a58ca46caacce5049164ca62ec6f9764bca49f0f2b19832f4b19f982c72c69f90a6c9766098e2f4fe4faad062958743) (k 7 15 0x15663cbc5d90e338fe619bc2dac663a7c27e6244b7d3f18e4f976978c76f97c17b419165f24b939fb5e0ab2f99c8b31ec6244d91b2d79fcc7498446525f204c7284b70ad51e52a29aa58a4dbe1172937d45618c354c63a4ceeb78d531cdf15658d933fa4aa093f489b2495414b98e4c4a150440a44b16f93e5f13e6f9de869b)))))))
(br 153 (br 97 (k 6 15 0x2bc0ee76459568f1219d95632555475635ed5d54eb7af1219db56258d6b58bc6f9dc97b3ec796b6fe5c178df358ee2ad1f4302f4abbba5f5ba4aa6294cf8ba42bf292909774f) (br 85 (k 4 5 0x152bf23a295616c99eb3) (br 89 (br 157 (k 6 15 0x145c0ab258982b0d6caaac6c1aee94acaa0ac260d24a4b1660ac258e149e9654e6b65897b715ec9cd4d21) (k 7 11 0x4de8288a5f494845052f908c8e15938baa76b05f9ac7b5153d8b9172c664ca4ba9832fa48c9a9d6caaa3a57939475aa52488a3b3720d2525d928b22aa997a506428b953525176c917485be17f5b48592bb)) (k 3 3 0x484bd17f17)))) (k 7 14 0x121218e645d074313d6fa4263aa68b91754eb6b3286a4aa7370a92bd9e3b95345c7722e8fad8af32521cbafe1dcdf33cbf14a4b8952a59f17129254abbf97b5ae9e3589b1ecee5fcfc4d97e828af678cf2edbebd0ccac749b293b948d933caaaf62eb7d39ada7ab3153a3c8686c3)))
(br 109 (br 97 (k 6 14 0x4f4a794e37d66811665fccc14518b24ad5651d1ed4f9f93f1dca753d2e37d6699ca4266b31edbe8f) (k 7 15 0x2c65da733325e4798e9f8a1a6e59b4cc72b73f4d9233b04d98f3f2ee774f2e6a7a7ea8826d0629926c725c19ec649aecb3ad8a717e5d966558d24d94a35282a8acaad9846f92ca79a66f9de862b63baccbf27f3729dab1a47d296671d2b631cdf2ee862eca64fcc72ed262ac654a5a6252a723e66cd)) (br 105 (br 153 (k 5 8 0x2e4af474156b929f0a37eef6723a13eab2ed4e1ecbb41d0c66a722ef63a285dd663b37) (br 169 (k 6 12 0xbba7ebcacb6b19d2f0a2b3d3f53536bb8cf65dab2ed93a7841d449c97e7627e9b3bd0c53c675cd439d8ac9acab29ebb5c8b7dad8b4ecbb57acc9d95e66a7337) (br 177 (k 5 9 0xc12e6cbacd6717f1672f37d4fa893729b2f4e6ca17655accc1949296367f43) (k 7 15 0x3054db2d5c9cb4e97dbc5c94d4fd061188bb984f6aeb7ddd4d2de4299b3f4dd3c2eb935dea267aca9e9514853db9b2e53f16324cfb0eb9d94d94f6ceb3176569928ecdc2433b604d3a9f2f4945ae5eb0c74cd565454dea22bb2551482ce537159bdcbeca2ed8b31ca8cecc3335595167a28a8e99a9b2acabaee5343)))) (br 153 (k 7 12 0x22cdf2728eabc45ab24ba1c57a948eab22bc2b56c673dae44797e6f8df2c27bad8b3358adacd16c30d53255937c472efcf1773055e152afade5cac992238afcbdcd673b14e30ca533d66ab26e15e5cd1445b271d4ed662cca74b9454eccd6091d5153729c57a5eaf9beb32fc5fd86b6bb) (k 7 15 0xa192e52a6c55d63a1a9c5387f2be6e4bcafa194d56e9e830adcbeae2bd3dcf95b4dede4dc9bb24de4f95ba7837d3d8e2e4956facca199a9c86789b9f8b77b29eb9aca9ececa1af6ab13fbd8b6b2a76a7d6c9d956abd4d2e1373f4595b2ad3b578af22d53b197b16ca2d6d6315b40ab264cedbe0bd538ee9726d76c3)))))))))))
  · exact (br 98
(br 149
(br 143
(br 100
(k 8 15 0x7fcf51d11746d865b4bf10ea11a7518e85faed1b7f8b15c93b3fd1dce88ea9e7fd2c7fac48da7ebfb093b1812858745276b9166ff9eca429f1742d720da2e54a4b966a7c5d1561967186aa9668acbe7693ce47f8ff49d620ffb8a1d612daa9a592729d1d3fd7e15259b0cff4765e29cb32e459bfe7b11165516c222d42a8a220939eaec2773d54916c317645acd0e27a8bb0cb342f06454a28e240aa33d60cf223a7faed0b116c32cd7e2a6bb296488f245acc9ca7a88b4d1b97d24274b961a4e698a51766fae6164f57f524d58aa36266bb14ac342c25f6353d274cd2d5dacdff21)
(br 144
(br 111 (k 5 7 0x584d52a62ee8614eb9294cd69c2c698ca8594b5a4cda79756653f61e4f11) (br 106 (k 6 10 0xb9624b14a53914a7fa4e25abb34d72991111f692166d349cb72ed734f0d398a965dac68da762edfea713149e0a2a419d72bb46dff33) (br 99 (br 167 (k 4 7 0x5aae60a8887b293637faccd3) (k 7 15 0xc120b6367d9325b3f46c5cb12b8a524f89955512b2a735d156a1a163fd31599a787216558b95d9a64515d7f85da659a2bad1a65395264e530ff4c4a5334a1ae5326113611295528894a4b166a2c3fca94cb2ab2ae26087fa65715c9023365288962b5)) (k 7 14 0xb3ae60a85d3c2e60aa6a373110530f422869eae5614a68e8acec609521734d589692c75a2c43d1974229a994e4b92572a264a9288ea408a11446552850d2599144b51536914ba49533fed25aa64b94e622262bf8e253a644c91349133574835591b3fd8653a16a916e559996094e54ae60a0995096b4d5a4b6ac6a7cfc69976890952a54e3e932a7b0652cd))))
(br 108
(br 156 (k 3 4 0x17461a4ebf222cd) (br 136 (k 6 14 0x5b4c68a5a9f31baa3aa8a9a19b3154752ce91d50d29c2ac3691fe29ca95f8b93fd2730d2b5505a6daa925453edb71172d3e64b89138522f61a6a522ceff4fe7b05) (br 148 (k 7 14 0x1c4c10d5488e2409820c4811c4c1b49e44aa5e9e99a150710c4c1b48f413f31675854f6d2a494427ad331cdf46cf21e4a3a523652cbf3353d5150f46f4a650c3255326545d4750226cea6aa845763a5c99a7f8d3a798705) (k 8 15 0x25ea5c75050b78eaa67f92a284d59e88bc74c33fe0a3fd7e97dc454d719da9e5fa4e6690f1ff059ea8a1ff052fccd8ee048a92f8eb04a697e296a49e45d59cbf33466d563a13266a84511a5693567b510bd19a9dc1693610914c8ea614671325d2fc752a542289851f4512a74a3fc7fc6eaa296952fe5a14b265a15157596a552f17297d5419d2d4aa5e5fdc57a1fe8d91bca942951768595659afc5d6a86a9ff2f18ebf18e5cb363b31))))
(br 136
(br 105 (k 5 11 0x58a446fa929b025ac6a7c3a66295be4a62ecd0b54cd6663ae44bc8f45b0d1d) (br 111 (k 7 14 0xa796e58ae49797f1d49ca522e2974962458da4a9a98b12a6c256d7f3353d5256d4c6521834f506598ee9521d2f2c572c30b54aa7a5f84acc4b9588549229d09554a2eb923d296194e9b14e554512d45ca85694a8a9a53312931d978734a4d55f9559eaec58ce6a9a462fd064f5770b) (br 106 (k 6 12 0x2ed953fd1d11d3fd6620ab393852ace1e5d98f4f1847d01bd670527ca75498250a3624f055dccd17) (br 102 (br 133 (k 4 4 0x27a99176a713998a7ab5) (k 7 15 0x5ad2910a4197e5f5054c8fa09f82afaded24b94e6661b47f22c955385c9456a4ce2eab48c9885593ea1264559fec1a494f45e526151d585310974cb1b494a494b06d231d292467212e91ad47d2648329d72bb16e4e43a1b90a4a4992452a17487e8c971443754a2ec3)) (k 6 14 0xb9236879fe1454a2653993a3a24eb35cdac5a89797e9b3fd1da49845d90655e8c1394fd6ab35c8967fe1c2636b4da3a49d4ac3a2c246bf4c8a625e82ae54927e99598b32949b308a545d3d17)))))
(br 156
(k 6 12 0x13b27b0b4bd151aa5899a9dabe29aa7d2d8318eb116aaacbc50acf3d3362e28b3d33616b919a3354b4bcb1cf57329)
(br 164 (br 96 (k 5 11 0x42c69204a517ea5a5ed5296d323acd296c38de475162893254e9e2175d508cd8b8d32dd6b29) (k 7 15 0x31c9137d3b30cff112cd19bc119a7f8d487a364b4f4a3d4c20b812a479408cd605222faa2d6f42b895b336a2508a7ac7615c5b15467e34ccdbb961a6947187292fab8abea99ff4b60c699fea2a372f0c34cda6166b563c148d9a636b3662b9)) (br 168 (k 7 15 0x624ae97ae486fa549f14ac72f46397b8959ccd8e8bb37daa3557d3346399b1dccae44bd673363a58da458cc3516368b9fe29e7fd2c6aa54b13357514d56d6946e5eba99b6d24648d4d4fc7b1b5425aea4699be474df6397a6acc5732925a509896655d8e9622e589a68a1574b545e52c1) (br 96 (k 7 13 0xcd1fe48b55054747f94a53d8e66aa45aa5a665aa4094a34cc7254a982866e663ab921e9fad62ce668da16558894cda61674f63e24829056999b691665d8ca2acb334d4e378a711250b52ce891d7495b0a7acd458b6a7a98c145c94465352792853234d6a0ff63accbb0b358572d3a7a2f29) (br 92 (br 152 (k 7 14 0x4143ea544bd4e21eb327ca72ad1b99aa443c83204914789dc149dc74ce2cd055165e8d8c34cd7ad313646c4caec69c8c9fae82a60a7fa3a1c47b4c8c2b329697aec9ba789325282a6442d26919a63d9a447a049f5ab1c6993d52e46b596321d3d9d8bb12b4b21c69cbe3a4f4b185b7c37ca74ce3a475322669a58a0acd) (k 7 15 0x47456cb2a687b811c4912c482a5f711bea686fc74cd604adad34f48cffa593b878b530cdf9f8cd30e3629f4b8bd84b89620f244a04a1414cd2c4408e219246c2296a1a8ab35dd4d1b571c0ea42a502b8961605425a4a1415633d)) (br 176 (k 6 13 0x2aaccb12a9415690815a8e2a7a2e475be0a281669aa25d3b12ecd3fc69c8c619feb358866ac48ba0c714488296ab14883ca5c890cd476ba5aaa54329) (k 7 15 0xdf1f44a95d5c46996a95cca6459a365598e6199a6f861d6da320ca74fc8b46f52a914a6995331dbe668d331cff82da42aca753c56b0c48c815aa9ec7166df35662255122c8e2334d54886a8d54dcc46fb0c2ead49348329e62cea7ad8b3463bfd6212398d75c16153d302b51864c59a7fac54329)))))))))))
(br 144
(br 138 (k 3 4 0xb15e485ce4c9) (k 8 15 0x4fd7b2ec638b92ed66619b7271b69f96669ccc1be57afeafcec31d625999224d055cc9c61cd3a9d3c4ed4982d84b3a7a54e82aaa9ea4bfed231ccd2c45970ece89dd84b93fee2c9bb9694b4a7c1482e85712c414ac72464e57976bd9a666d05830b1711497fd96d214f526d3652cb3d9d853cff2f6d3651fe4ea6ec99783fd99b2da4a5285338285cb24c3334a4aaa9bbfcb2ceeee2c453d4bb2a670560c0c5953d193415a4a09933f20aa0b05ff1b))
(br 108
(br 168 (k 6 12 0x2822e62e81d3c5062e81d149fab6608b4a8b2f25fad25e30ebea7e0d672fc9fab652b36062f4c72e64615e44a9f5b3062f1d) (br 156 (k 6 15 0x27ebb97a5299a815754953e0a6493b2f653611295550540a9381105488ca94ac0c154b2168bb350341) (br 160 (k 7 15 0x5a49518643ed296a7f4f0fadab0220b0b2927d1ec4154b52ed581b491725a9eaca33617694b9054f4a9c5c5f9b70b5985d956a529691609835ccc32acb39fc9c8593d16e66c2e4e9fcecada5236c52a9f672fccd8593f3063745155e0912225795e969cc94b4a6931d) (br 176 (k 5 8 0x5956951e9f0522a4a90f2850545cc9a78919930342e7729) (k 7 15 0x56cb34f49dd24704952f653695545b68a8e894c752751515a4820549576b64a8db29457023024cc74c9416f22364cc74c9081337423692accca6d232762a10b325ca58292947579294c950a5a9108117e3ca663a0451f5023692aa4a8ab924455abe52c1)))))
(br 96
(br 164 (k 6 12 0xc0bfd3b2bc912cacd1724895e504a166ca436cd3334990db34d6a5099bc119ab994c74595b65799abba2ea79a69da3a4b616a5) (br 168 (k 5 8 0x8e922579fe66e648bde4a78ea46d0f7f8812555d8ea8b29) (k 7 15 0x10b5953d0db9395e66971a2de4a794fadaca9e92756d834f565b88cd5e53d2252b691432bc7340e3a50d230e6b340dfe16e0cf5b4cacd1b42d7213eab1b41729f55976810ff4767e9da7aa1942a5c0d172559a46d1721e99a7eff4ec224a1256c258a96cd6d8b48ee87162a5ac24ab34254894c8d236ae5a729)))
(br 92
(br 156
(k 5 11 0x37c8bd9c94a4f3d52c8bb3420c932ec7b4fc409329d962b33354f638b15c581335a705)
(br 148
(br 145 (k 5 11 0x9db4c6c60630dfe5121e1757da2986a79fe93169408f2488b3324c3589f54345d0b) (br 89 (k 5 10 0x4bd3d52ca8aecb109fa0499b893b476c2a890b58b1cdf2a248992d3) (br 159 (k 4 6 0x1a70f151819131d0cda8b6258ac31b) (br 187 (k 4 6 0xb112eb4b344bb1c6d1225895689) (br 68 (k 2 3 0x18154569) (br 54 (k 3 7 0x1f6ae99a1e9746d17) (br 173 (k 6 15 0x11d3250250962a8ae24a8675eda481a2e546925eef42a3454753b2e863a10ce49a2e3529e1ee066386745d7a431a64a8d363a2e51) (k 3 5 0x8127c95574bd))))))))
(k 4 6 0x11d4cd5154c8bcbca8a76b8acb3d)))
(br 100 (br 156 (k 5 11 0x2fcb1166528af5eb32586ba40a9345115294b38ba8252e4681b0c2c53d85a2f27117589b73b) (br 160 (k 6 9 0x52cbd2fd4949c579862cd437fa4f0f23a4494bada7a476a293c5ca2a1e4f64f0b24e61a8a2fdff1b) (br 168 (k 5 9 0x23681bfd4535a97a971d0168eb712f549a2828c3dfe56d5f5a63b29) (k 7 15 0x3fd1d2f48a8ff52a3b49115a294a0bf57aee3e91743d149b4ec87bfcb4a8653712923fd292932f59ee2910bf7f8b4d2d3751e3a9d87d2965fc749dae3452946dddd3f28a8eec48ee644fd7e912769eda693610db2cdfe5c481a290b45676b1)))) (k 6 10 0xd337c69d3c6994145dbea7aeec32fa91a8682a173b0974fcbaa7ea8acd236390f42d3f6fbfc5093fa0a0a48d3f5a4d6c546d22502415694fc22c8d15b895b5a53f2ca22c8ebacd)))))))
(br 152
(br 143
(br 144
(br 141 (k 5 9 0x244752969a5ed8ca697abb0bacaa5e7f92f3fc75a697b55159626d6caaba3ea66d5) (br 153 (k 5 7 0x3549d976559862e5a7050b92a5764ecab2eda6ff) (k 8 15 0x3345594727e965dc1453e96ff29e53abb630b8a84cd69841aa669aec53cdf69d1d63828c128e49576d37fcec829fec30bd548919c9723fd6f31cb9172bd4c989684c397231d8255a6454944609747517255ac45897255af69a17258d342d56260e54639be699142254d6b562510ff58974d68c12c4ba8125aa5ac860ae3532ac58982ac9523cb1c50d8463976b9828912ed49564a794e6faa4b90abaace5ab0b)))
(br 99
(br 141 (k 6 10 0x4fcbb136419575358cc898287a7e9317269e535d10649aba8b03fca753889822ed72589a6b509f2b4bbaca5325) (br 145 (k 7 13 0x10e8b18360a22475115291d5c9877facc26e92c2db25ca229b15d6c92d3357288aec4752a9e96297b4c4ddb258a23850a52c432ae4a2a5aff59926365252e5114d8b9445762553d2c52f69dc430563858bb7f9a753) (k 8 15 0x8eae44133505284a92ba1729b5ac60d74a59be878f2aeae2b198373398a51b25a96b88a6c444b94d98c732c696aecbf96eaba99112e4c1494589835d1365fcfc4f97753498bb2b5391829cd75870b14394ac39368b1825c9629cc9461c733fe224ec733fd825cad5670b0b160d6715b4bae858d74b3d2e9e575995c64a2554b4bd05a493b9f94b5753fb988e9635d53ec652d2f2e44f414b1ad8aea94b513eff2e6164948b2d497d3ea6d3)))
(br 94
(br 88 (k 5 12 0x24699986cf2ac565473fccec98ff2988b2ae5eb38ad43e369fb4c30d1669a16df) (br 92 (k 5 11 0x8e9ff3348d1b42c2cd3f59d594aa964751b979334fe0ad318655a16a90d38ea16df) (br 80 (k 0 0 0x0) (br 108 (k 7 15 0x23a87a16b32aa8b2d228a7c7f92f8da1653d3337daa4be9a94d4ca990eba8772254f5d52a97e8c46d7ebae6454e4655a361ab4b474bf85e3c4889cccd230f2a8d2c9b90753439b9645691e52d4a91b5faeb851534389eba9754aa5e5fdc43cafaca8ff476aa2ab0bbf86ab490b34d3346c9b30cffa9d9c494df2fe16618c3495298d8b4a54619e5a699d242acdf859a699a373f) (k 2 3 0x10537cd5)))))
(br 89 (br 164 (k 6 9 0x3550f37d051aa5c9826cccc41676c323a9494a3053f49daa67c2c6aa5e4140be9e4da54795c87960a22d3) (br 174 (k 5 9 0xac9a73b1296c96260c2cacccc6a97134cbb63469d56165c8d349dff53) (br 179 (k 5 7 0xd533c88a5ebfb4c589b288972df15b4ee66a5a161ed9337da73f) (br 184 (k 5 12 0x8eccc43962accec5ad5222db2c996a69c2c1ff3342cd348c9f588ff37d72888d36091142db353) (br 194 (k 4 7 0xd3444a7ad65ac2cb5ccc244ad27d62609b353) (br 199 (k 4 8 0x10f364b516b85aa6cf37c3666697aecc31ff23) (k 7 15 0x2b4bb43c565a6444d999860ad25c9b288d55631b288a52bba991d1be3fd7753d694f4f437d76355115a4d925a9eae6aab1d4f46950df4fd72588a9b558254f5a8126615b33a99762d73f85a46a9111476664eda653d6b85905445293fc4ccdf82a227fb4d23176bfc2ea799))))))) (k 7 15 0x1295651119a608cd25d066cc2c934cc16d45bf9298d8f642d6354d33889b2d3105b18c199845c451d3fc51d5994ac25caa73b618569125fc44a521f4d4a4bb252d935456a1e574a9a6cc394cfe362ac6fa9eb58a733cbf2ae7f6364c559765aa9ec99cc7254e4f956935cc5f976679575385a46a9)))))
(br 108
(br 142 (k 7 12 0xc8ad2aac0c52b6c5ca6e63a373f17a6d89db1cb92ac5ccfd298192953e5e52c63b3459b6e1e2f4490bfd3a765eb1cb991d742865f8a2ab31cb95642b45dbe9425cca6061a74b4e61618d26d7f0336cc72f63749) (br 160 (k 6 14 0x52529639555e9556dc2d2f48c5e9b6aaa6f1b197a1a9f0f21e085966a553d8f0f4a6869da6e97863c3e4767236a3a5e87a773f) (k 7 15 0x14a66d39ae8bedfd475569227287265b70b4bc5daaa9cc0c575332312aa4aab1b272a39744c939456ba690a9955b397e6dc2c87c8c36d4985a1f47d0ba29788f4e53753cbf10f979b65f8f41ed54879e49ca1e9fcb4d243d1b4c8918f30315391c6eb2bd2169798640e4617e5397a9f8d9232d31b644a15d9031e75206ddccad26cf228acc91a7ea4d6c9fa934f87a8f29)))
(br 92 (br 167 (k 6 15 0x23a90b4cdf2ed0f49d2320ac6aaa8e866ab31d4e50f2eeb6162cf334bb99862599aa8f250c76a303066a3a4cdc4316b599255451b6060a55992ad337e9234d7a1a7052f6430b) (br 176 (k 6 13 0x2bb0320b212f494a0a87a3a42d2343d3f49d51bfacc4148ef0482eb55381b325eae246d1dae91b9f8bd53d6c4a6062f6168da3b37) (br 203 (k 7 12 0x2ac20d56579770327c91a3685976c74844752981aba4752346d0b2ad7a90a24ad95b1b5a66f8acacf1d4a505639034f848ef243b4c43a0ac75ea429b18d4e4bb81aba90cdc12261906772ec4dcee2f819034d8da4f97aa7) (br 68 (k 6 10 0x18cc706b63af4476b694a16b311dadadea3a53432069fa43372fab4a0a4151d9b8ab478bd252c74d8c7ad887b4cdf31d677323a31cbd4d91e1b55d59a43cd) (k 8 15 0x40c43da66f98eb311d5a93b9ca475b2724fa4663a0c9f93e9097aa721610f699bf032068dcfc4c94a82b1c63af6b61279ca465ad6c8edbc8eca490d1e86575034fd215166e26e699bf0327691a16b30454bd594c94a82b1c46da64158ebd486e62f44765285aa2b32a6aea7e90cdc2046d18e069f8a54158e246d331d7b5be6a6c8193e5e8fa10f699be6390b4ddcca8dfd6654c94c0d3f4866e2f252a3afe2ec6fc0d3f1beb312369af6b64a50b51d459b834d4e479366fab69bc0c43da64b9825d9beb309b50e1e5db1c6998ebd20a5297ab8c86e610b546e6b320a94a3b371711b6069f923638df5ed6f9a77))))) (br 96 (k 8 15 0x19e69a9f0323655b6cc71b62c4af36e9e4a90f13244a5303525674f91d2bca563a3c85a4620e061623aa0aff0ffa488a4aa0b1d151b4ab2a49324fa95b60fa56962558ab52c0d9e14b0366afc63b82a991d4a6ba9f9554ecaad64334c7bfca6073714915f292642652252b4c82962cd81a9c43dfe9188e9f58e13f7fa46db3990b21e91b6d0e505059395e4884750e48a6448ac5a6b31695e5323c8aaa8e5d85a991472ed323ca06b25282d6b347555621e4811d4a5416e321) (k 8 14 0x204792bb391334ee06939872acc785c1442da691885a468da1e2cc9bb8b4c34e1e34e16df5e859c2d2f49d0f1a7232feaaa1f1b6384dc2d2f25b2748c54efeaac6c5753659c3db61a663c1459a66a5a870f49c94c6e7e43c91264638af244b54f83c96aa72ce1f291024f8adaae99ca52f87c158d0ada2aad27ed2575532fc87d6d43948a798e6691463af533710229e74abe96a969696957d4b42ead53f59246ac90b9da0a4ecb5566bb398195116b590859e52dacd1c46eb3551872ae1681ce449d034c84598e31d5e69c2d039cdc642b1)))))
(br 155
(br 146 (br 144 (k 7 11 0x2b3173fc698b364a8f3b50c3249db054b8aa868bb6c36e0aa39928accc7fa4e9d8c954d174eeee25f655656f2fe5dced3db489d97699d6499d55828ac0c8bae62b240d93691a6cf9d8c12e4cf4fd9b1b) (br 156 (k 7 15 0x4152d23a4fe4ebd1592057a2f5228eaa2b9172991b68197aa11726d0a8ae6b2a7a3b291055cac46d94527f1d2e5275eb246993da293d416c242d056856227e91284b1c8aa35d28a36e3a938aca3a66a0b61605515ca5399) (br 160 (k 6 13 0x1470c734caf85aa697a4e9f893cfe36514cd2bd1d8bb6493a36a9a7e474816b62e45d1d42d1b49d7ac90ff46d276d8c749ea6334af6351d8b9554767ec1) (br 148 (k 6 14 0xc5af6a5c0d0b53c8acec85b6c5ebfc5790b415175c90336d1760aec2c55d2f6fe579fe60ab440cb334cdb4fdfe57a9e4555d36e76c90d34beba999fe266c16d94b36d438ba7f1d2466d9ff47) (k 6 15 0x59466c1452852906956085db06ba182adc1479408c14c8a88f57a2f5174895a5459258459cdb82b06aa54cdba388ba448bb063b59))))) (br 141 (k 6 13 0x66c8427ecdc1ae62de63b36c616941c84d92f4c759d739da4f6b055ae6564c969cecacb36435d0cd4fe22a6a8b33) (k 8 15 0x4752f30a32566b4a2a60c8426cad4f4c1a4ad2b0aa2d90b354eba6fca44464e365118e9fe20a66d2459d3d415724e4c18e99b17272bd1926f9055c860add4366c8576474ff22e9097abb55ccc88a8e484c7099a9abb2a34bacc5d721bf11149456c65ed43bfaaa485434ccb99ca53176686499a2b2c98bc84d94a67628450d84c127288a932f254cd8e8a9a67212cc4ce426ca227d1152cd3b4ce42b57fb4c63a52888d92e4cd4ee2e3fea65149c9a71d3367f230d38ba922fcbb34c699e4b1649822ba5495d34e931d4b5614e434e3a96ac29c99b176c85863a64a735d23a6999b17948a5a7e7f95393dae230b)))
(br 143
(br 144
(br 141 (br 127 (k 6 13 0x2a4c928eb1aaa6a97a2d55d63933888c3548a94bd934d2a62a586264772f4c32d525698aad7469ad52563da4928b4b0f3d4b525a3abe0bebb3255399ddc51da627d564cd2529d76c1) (k 8 15 0x26d4714acd98224a99a956d50b4c50aec286a72dd36205a60fe97a9576c91365d8cf64a1c4fccf4da4424ad3a38c75acd55d8d32d49f2ed922bab5a6c6a5554b6d260aef2530eb5a6692d84aadceb22b263aed55b6961136c3ad73b4cec6b927e9ea524f6ee9d8992847d29cb99073319eb5b18264b960c1499a929e96b114a494a234d13244a95761a6a1ced7714e5ad8e8e5349fd65815dc9ed8eaacd1593368e336aab184127e52a7aa91b4bf58c9fac6816483b88e5397e4da459ec3)) (br 133 (k 8 14 0xc737c41942588bb60992a50a55092553d821bc8b29cb5549cc29ca5649827d18e5d9be8730e37cbb4da4427d8e305760f75923da60f6c920cbb6f869c5d875aec611ed312a29da6df1bebba7ae44196628e9cdac60d75256385dd3d872935d6a8cf2d49d2ed921479fd4d835cdbf2714d445592a6a632ade9c8d3a865ba64a9558df58cbb34d7250c631cc9311258a2cbb638a1d8c912ec50cd3c3956ce94dc8ac33994b34324cd5d93d53cb5292c9a8f2516b294b5a63564e1835d166b54958eff) (br 105 (k 8 15 0x2ac64976b3aa2929045deb55f0832fa4ab3c1482aaa5aacea8c442ad29a587b23c52cab9fd0d2fb193f58ea65853d99b0c828bb52ca3a97055c8b92eea699a2b4f0b6cbd3f4f6a6c5aee52e9e4a5394fd2fb18b6a7b29173051172d53f11a18ab54d6199b34509926199a272a4a945ad644bc9fb27735c9aa4e82053641b2661966d3ae70ec98b829576489614968eb9125a3ac60b3b0c95c547ae85dda4aca931551e4a12ec951cbba795d61ca398f4f497264bd3d22a60ad4ae936c3a64aa9774f25ec3a58534f73d51d7f64d2d18553f1e63cbc4f98e5d9664bebb3bb18d5af6b1cbcc9ac6aebb6a7ced3d1874ba983b9ec3f2cc8314c9da9655a3ca6b0b2f5de66ff) (k 7 12 0x2d7632a24eacc6a942b4b045c8a1639aa6fc142c6ff649be4e87d37daa63c542cd53a5c5ca59154167654c5dc45059384f5724b45fa7592bb7f85dc9c2e576ff4984faa6b0972c1668c9335173305ca66cd286c75daac668f62534b5bccd2ad2e3264e6f9761929cd2c66a2cab0ee6f99abb9995920c6fa7ec92ec2853d526a655c552941676c3))))
(br 136
(br 139 (k 7 11 0x4f57658ae4a286d27ab92e96282b4c2ed72296b9699573327ea5936ad97622d4b2ac6faee6625cbba18a5956b12972f415a6c31390c1559725faee662ee460be52536810993069236aac9cca45dae5a6cd0c72ee474f) (br 99 (k 6 13 0x3fc934fd270b99fa4e9cc2d4319b230476930bb595649cb94f5873fd665db2a69a46b51725dd3c58d5348c8ea4cbb85966df) (k 8 15 0x14b4e92f458c958c8b5d957333049b0891d50f9996a5da4e0931dd5acf2c693b25864dc6c2fdbeb5c2ca2843d7261a4ed9354c999a865acb552e16267453fda61055c88b325862fe4e7fcccc1296b5a1f0b1224d9fe8eb4e9228aa79173348ca4b4c52666c3474ffb3acc29cbf16a49a7c66a3a8b858cd474b919e4592e9b9196b55a6622d4b26c2752e3f8e7432b6458bf55ccc56ad6a28d9acc6d86266cd26d1d698264b54b8e70b5142ad733334c4d956ad959a5873a1b0c4aa963557f1d16b2d6166fc9d673f)))
(br 156
(br 100 (k 7 14 0xd32a49da8661a9a870b385a66bf4f52f0a6b7c972e458d06a1aee76172b0a7a5faeccf998a1d2c8b26c5150e5faee464cd234a45ca5c438a8916b1cee5e5faed6610245d2c6a87a455865288926d4b5cac44d986afa66a5a9f3d1665da662789d4a5172f698b14f4bf85c5c4f4bf858a5b26a1c5d8652d3d11d4dd0cb327da73f0b093a94aed0e3c97e2e5712fe16bd) (br 108 (k 6 15 0x859564a5235858630cb960c618f52d2862e42cc34ce92ae88ec8c194a18ba9333b38d59ea1c524d35567629b175266691cbc1dca1655698e8599430b4ce4ebf15d4fc715458e2ed0b8ba92cd) (k 7 15 0x859868ecfd5d45c9181e646a6c5c585533f13fa7891c5cbd29f3fb0dc4b282f6e250b4e3a6ad26960bd246811c492b2230d44913cc5ca8ae230c6ac2ec2aacfc48d69c8d76b214b8bb4d6b58c5662f234cc9fae2a4c2e7a5244ee9a2e2a4a7ad367a67179788ec5cc72a59ab918eb390b52d23156c38b8276a5b4d234da1655c5c9f22ecd31d72b1)))
(br 108
(br 164 (br 105 (k 6 9 0x173292b31513f4a543a5c7459a2f2f4f44d922949726188aaf5fe952a238922204511c45ea457229f71605518e9fe2f58705) (k 8 15 0x2d633a1cdf4bc95414456d66f96f632d2415724199b9324aa7d4c8ed0c2e4cd8b9275e882cecb949d664eccd458b949cff3355733142a89fe97a2e584a7936b34fc4dac2bd27aa7c5e76454454ca9e9364f69f3ba58b32c25d0a93bac25f9ce86c317a25b6325e5591753b59432ee4a584a8972bd4fe66454a52c2a8af53f61c6c63a2e1bd6b3fc4965abeaab592527fdd50e0c159cfd4329f291bf2d28725a58bb2b2b350c5ad66a1d2c9e1831d494ba22f2d253254a96926c31d67273fd7e2feb4c74a7ae60b0b)) (br 148 (k 7 11 0x10b48cd310b5ca8a27f0b37e4e43d8642e3ab310b46e7ea9082508fa34e9e335163351d929bec71519faa62e6ba2e4c349cffb095d61561546e217293cfd5338af4859566984b91669a457f11669b24bb618aca965fc2cd38e99b17) (br 176 (k 5 10 0x192a6cf53f515251154f6a6514c94b67e1872d4f5254154f27b3b0bd96a7a92ae62f59) (k 8 15 0x5ec752d49553102479731715d1b4959f8ab22d8e2e4ad58d1d8bb0431cc94fca29865c99b179e9453fcc713d619731796905928ac97eb313f82a5e5faf469b1d672666998692c5e3b512168d91d455251933d8b859982a6cf4aac56a7810f2aa97e4aa0a96a7a4152d4f4c21e5052885ec74ff38955535454b56d4f4524fd2f5552d514a1a7691cf572173173fd051179990569a7691c76a3712a64552d4f6e222c952ec5163ab36091b28a92a373f54ea369))))
(br 96 (k 6 12 0x5bcfc8da8e54aad2334cbb246156b93fda6b308e93f5d61d253fcb985a4616a87ae48b69b1c23a5da5e9eae5a634cbb66a4717) (br 148 (br 88 (k 6 10 0x2ac91a1655aa4d321e859a67facc21eb930cff699bebd19a419262adfe91972599a6c709b69a466395608b52e46df2c64da9655b4d8613f632b59b17) (br 100 (k 6 9 0x13b61a4624e165daa42ee7685a4609e7954da634e7eb31232cd0e54e5e5faf45d8b3a7ac32fe46296979865c9e45c975a62fe1717) (br 80 (k 5 9 0x23a4f923170ab26da66faf44ca2e6fb1c19b5d85a46559868d96aa9) (k 8 15 0x853351d21e8e9e44392a828c73cdc44fe3bc91665ea3ab8da4699be42d1b34d8e8be043171d5c5472ed0f698bd618bb51d0f918c38dd448e8409a725584df6397a42cbb8b90419cbb2931d5993e21d2f1e62e1869d29cab27cc75e9c437d666a866867254cd69976813562e13659a2e4cb4cdf5ea4461a3a7f8cd2168db1d1721eb48a23c8ba3aa3a9e8ab30d9b61408c33fc46cc345f024f97681c882e51d409ff0b1be9db0c859367fc8ee228696b0c7f99ac8b0b2317e66c2c5ec6d22a9)))) (k 7 12 0x5645448b59cf4a9cbd4322e4f5259da4e17abb7fccc8ba7e27f1d4553d27a8ea5e3caa6764752da190f59b0c2c250cf5155492f5ec6c12250c74ff5f8a92f4b33cc2c5990213da8ac2b31b49122a8122cf223a8a9e49b5e93ed3)))))))
(br 108
(br 95
(br 142 (br 94 (k 4 5 0x11b48c8da52916048da4741) (k 6 15 0x4a53928494a6751142a88e24886194ea15a4711dd27245419f9693d9272066dd4541599291768d90e9960d2523)) (k 6 12 0x10b45d0546c2bcad51c91586b2648915e8bb2cd4f166a9b6d43a0c9c91923455499c992236a7c8e8ec314108a44a55322260acd))
(br 89
(br 96 (k 5 9 0x85abd292524888736da91dc8940c742463a578e09554aabb595cc141e4878e92299) (br 168 (k 6 12 0x36c5c9868e8c36dc5c8bcbd33064ab6aaad291d2c449752f8ec0c4fd4f45d2f4ce3a57c14207292acc78e986475554b5730f) (br 160 (k 6 15 0x54d3f59d1d02bd02bb324ab4e676a293961a3b1716726d499d88bb4d998e8954155f0b4bc918db2b4ab8e94f61c3c6da8727) (br 176 (k 6 15 0x5243cd64216afa1f5b59d4f4090b43e924e6b30521e81b244169e5c9059dca42068182aca416924165231105a4ab26493b2b6527117a4b5551e6b249d9261) (k 6 13 0x19d7257a3a93c14ac94420b034bc954e959a991515b59a289527545c084ee46f25657241461a3a4d8ef912b6524144a60b9129e5687aada1e7291)))))
(br 83 (k 7 14 0xbd23adb11d2ecaf6185caec8b24e4625cad3351d12e9dd2c5b22c55aedb62acb969c5c9f8c6a3b17b3a924fd415e91d6d88ec5d3fadc6c28647c5e9e45e3a46d7b0f19282a72948419e4c919a711925ca46a2244a55a515c0856e931d4ed4f4f54213648ced4f5145660a5eae4cdb083ba9e56c758303) (br 77 (br 161 (k 5 13 0x1038eaa682a8e9791d91a1f511844157a81b02910c98190b6d98ea121642cbda9977a49b741) (br 179 (k 5 7 0x20661a049cb02d8a84aca8b5121f4111d91a769787d5bd832ee0640e174f) (br 185 (k 5 11 0x13b34cbd2557b48d5d4fcdb28a93ab303302415814a542a0aa34f) (br 191 (k 6 11 0x10b4549fa448aa46b4ac294a8485d058120751097a48da57482d25594a464a44a1b088128491c090b4bd23a090f4bea35b) (k 8 15 0x54c49e369d9873f24e91a16db21f031869190f566065f17a55a76699866da068f186a597636d1d91a7697882d44a16056181a4e36c9348d0385d3cb7a7e8785f1262fb62db509224ed2fc093fa086d98669a07054a49fa44b0a52a121f8121691a7f41a7eeca9a7e49db64fe064755949cee34cc336d0347887b6d3b4bd2742cb0c0e9fa30c785a5e87a3649d5146d0f4be0691e5c8da165455981a4621e8ac8d3b4bd2742ca8ac2acc0e9f8b))))) (k 7 13 0x23a66a76db30cc74bc61926a9a171749cadac260a2b0321e8586d9a6891b6ad4f6b636d0bbb8d336d821b723304a98af568ee48d3fa7a7a1729493b4f22494abb3d2ce8ca8a82334ada492b8d13265d4f2b63a5eb1c48a150743)))))
(br 96
(br 144 (k 6 12 0x2ab0351cd336c35a83296b22bd27a08af5dd274ed4f82d0c20ab966ac25067a20a40ae56fa79fea7058bfeb23e9225799a31d1b20699bfd32334a550475a48f2bf07f956aa5d8bb3e92257972b3) (br 164 (k 7 15 0x20702ff1157fd64912bc6db34a096a50afa1e48b291227faca579432fe525122e819b6409a4949d48d94b8590b36d3f4ecff46ed29399ea383eb6cd316aa0a042d11450502510bf6d9a6692645f967c12e45a8a2a0b3e531d11e42cbb5f94ea5) (k 8 13 0x992c463863a65b69fe644c8ea58a242651d1fe4895e8ee65665396456459a2732589b4332db5a68621e93a3adb5994e810b32fdb6b3a7e8b88ab6cc746d171b71d23a5dea547ac89fbfd5949ef3ad0e22c94236cd22ccbf4f41dc91475669e94e590b2a14c8ff51527bcdc48b88eb6d473466396283a19170a12659b032bcc73fc4394340dfedb5f82447d0c4569625c9b4a12559a4ecb969c0ca295e8e92a3a96240c5d4e4745d9728eb4c45d0e399334fd0b50dfe9db6d6729)))
(br 100
(br 144 (br 141 (k 4 7 0x4fc5a4cfacd0cc33fcbf) (k 7 15 0x2a65ccf56f33c6f9764e8b350c5d9a74f5c8b923d4a2e4a789b2fd677133d5e17157accbf93c2c6794333cbfa98a1ae693a9f0b4cc53e5f510c6ae34f9da7299a4e0cfc5d3e5eb9d957229d432fccf4ec0c42cbb4cd2f2ccbfa993b819862a6b32fe4f15186176b3999b6266b329e161694555f9da5a2ce674f8188aced474fece40d332bd7eff)) (br 160 (k 7 14 0x8d89d23d1b27e9217e1a94a9d27c85a464fa3ee229ea1b0c67c2c686468a912bb40c5c3fd4f0b25096b99115492053614b174750b3fd1b5388da4f9952571a184e9bf491157edb0e6529272870f36d0b14b17b8885aec5db6d3f27a97a7eaf4085fa447f91ea51ff5947692b322e87a1657a3636d1bac847c5d1b42e7652c8db6d592fe3a2ce4ebd) (br 156 (br 88 (k 5 11 0x85a4669c5c4a462287535852922c0c1888adb05393644abcb5819869f8b56da045ca8ab3) (k 7 15 0x4a49eae41863ab28ad2945997e615e83a36d3d0c2bd22852972bdcc845b8abb610e2412fa5997a4393f9e9b645ca497b4b21c59b6c8bacf3db0a0422abe94b71706064562eae97a45d0e0f227af48732349a5818dc56152459af57e912066d8dbb890336d0214f4b36cbf5ea84a394b36cbf8e86dc5d1529f034ceb351)) (br 168 (k 7 13 0x14387a36ff29697a66a3d3c7f973651a636e0640d17586962fcdb8dc74a2a92a5a5e5cca5d6c2e50248a6d612b54e29d1e224ad5856628a6dc6cc33fcb9a971da19452366dbfcaec757e52d4348ca1a97174569f29) (br 172 (k 7 13 0x38c545f9b70b27aa2c5c81a2e85d245eb32a9843b3daf26777456922b6a197f0328b170bf4bc8abe94b492f6e291206b8a2e53d2951d3b216a3a77274ccff097224b33c9b65f99f0328ecca8b1d103adacf1ba4d8417f03b89b6598b35c6bab1) (k 8 15 0x3093a2ae84692e5b15a485a365cd94b4c7423a5caf55db4a921045f8b45565733291b6295455a67a5151753e5e5f887a2ea52e5424f4bf30c9b28a2092f2a8793ebfc85cec97a7ab90828ab925145a2a8bdb4972a194dc4a482768abd664a795359a862791b45cff5f90e474ff2f51797d272222ea789b53e932f292bfb8a44e09032cc85a2a5ab6d17b894f2f2d4d14b4a2b71aeac42966dc0d1b9da3a45e9e5f93d59d3f2cc5991e710a524cb559936512fc29d3f2cdb64fe964fd659e8ff5f984b2a3b99166a7ab69f90e2ccbd5fa4436cbf56d8d5f63a9eda69361))))))
(br 92 (br 144 (k 6 10 0x33cff4fc42d625290b5ea0ab320693a66556164cd4742cffbb903417262725dcecff49d2fb4a7f4f22e33cb52ccbd1e569296b229e4da8ecf34e0b43) (br 164 (k 6 10 0x23a5853342ecb4b1a69dc153d334205473c89fa8a9b53c5ed852229e59c1487ad702a895b53c56f2eb9d0ca1cfd4329) (k 8 15 0x4897a9b5cd3d29666a0a9ece4a710587a8e415654a672b121e2cd76a3903333179ce04c09474ec9dd3eba122a1a2a7a2ce96ac4595425acf499a4ea7c1448e2e63b36737120a9e99a4f48ea0a812064a97a4123a5194827c932f54ea7a8729508a7c3c91a173958881ce55dc0da48190b34d0327cbd45c8193e5ea2f394d9032f517b988bca503b385c652a7c0d171bebd5390552d3d2c482a767fa3b2959d842f5225882f5237151cf22c51db4831c4cacce3711b447505b0af441574475052f55e2a8ce96a0445d4326d7a4ca4429eb0c153d8196750e2f8122e85ac6735922e87a8e8e8a1a9ea1166a7a876923a8dad65351))) (br 88 (br 156 (k 6 12 0x45d4f15d57d1482a173b0b2dc62e63b3421661a069b29cb3408df334af478cd559273358e17e59c2edf21) (k 7 15 0x189177456825a977456aa4551b33e8eb895524d643fd1ba0acaaa943556b2b8da45a68282b1219a9fac8a15e6e23aa8e5e522991154fe8eb49e429cbf50e066990382a164a8df1ff0542d6634d0b8b86da366998eff171a1b345c686af4f8df46c1a71542d05b8bfc4550545dbec3171416864794eaeb355a2f4db31d2f0c78aaee9fbfd05a386fbfd1733469d3ca7a9c37cc77face1f29)) (k 5 9 0xa797f0529f6523741141a1aca5fa247fa373f0bfa73412f6162f6e281da41a74f2fe8315))))))))))
(br 141
(br 99
(br 81 (k 7 13 0x19a2945cb05154c5fe334b92864e15c3320c7b4d860a62ff26f0e26260bfd27b5a644559a3e8c94da2c90889ae9362b4b932576224a54c59a549494f5294c5719389b49ca99fc2484a6219298a94b92f4cd7f8bd3653725) (k 8 15 0x2c7314fc70b04a38a93653e64a6caaac6a395aab0b5575259895d8a89552aec70982294b9ac6e12e4cd1425ca6d3e49d6326d9219a295925ca645cad656132e11164c8fea1274b524ab124a66ae445a4a84b245aa12d55d95d1626aaec7555a4c7f9921190e4ac5aaba84a4b8707b3269a9293d4954a9f94d3624aff0ea5894cb18478724d5613c4da4e431b4939ec0dec64da4f4d26b5b14a3d94d77430989729b4c8ad8d555a253f1ed3130612192a3a869b928771fc6726d1618266aad2609ead8d5848ab458ab5a64a8910e939ec6a9c33124aaec557683))
(br 94
(br 97 (k 5 11 0xa927e2452b556628a839916709ed2a92b6492942cd1556ca424c89198a4a5cb3cad) (br 85 (k 5 9 0x1cd43538cd5453199a4a4fe12d9109495b2e114ed5) (br 81 (k 5 9 0x1d426d273d92152a2ac917250a2ad524a84a4e4ce628ab64929334a95acf) (br 153 (k 0 0 0x0) (k 6 15 0x66a0c8716a364a9334455b2489c25885a7f9524e9928b41925574b514c7fa184596b6b5744fe8f09494e69b)))))
(br 84
(br 100 (k 5 7 0x10629aec9b30c518a722d86a11095190e45586ad) (k 8 15 0xa52e5934248b07fccc99425762a6bb22d9e20e164d8248ea569b422c734a4752452a2549b125727b26250c54cf2c586e108b44899539494f4ea33ca726f3d14685a24a12e68e2e4a12253e30f3628d5a56499113815b531426aa95b3426ce6419467f87d17641a54ad4ad3227ea3538cd2e5313fc56d15709fe98aec3987355cac22b497fa2298a8d3f9982e495a4a44489d4a4d1c82a6b552ab3f07bb38ea5b8389ed15458b5a673139cad86d9))
(br 79 (br 149 (k 5 8 0x1cc6ca2c3fc37c387357ccf3304f49d769320c5393f3fe6622ca739906ab) (br 159 (k 6 13 0x45c9d4310922f46b9955306a9d1cc9938d1c9f8ea306c993274cd47b32a6b99094968641aac2aa64c9d4613264a66a3d98dc5199a709cc0e74320d56871161cc8322d9a2656a9b) (k 7 15 0xcd67ae4a12c4c91069ba4eaea2c4d8e19384dd4ca3989ff25073afa8e564ffa1926a70bb679aa60946b50e1444e61cf165bc672ed0e22ad9354e17fccc5d8b912a891444a5477f8a1254e643b0e1febb1bb0444942a514a70a6b316685c94a9ed342e53d5d956c128451a6b316a9631435d91649946731768726d9e58d093845d90651bfc8726d9321))) (br 144 (br 59 (k 5 10 0x284a55d9562c6950dd46295fecd30c5db84558a75d9c2d5) (br 54 (k 5 13 0x4a9292253f4c4a550a12cd2e4b11765cb84424e62e6f64248e70b54509861d692c9) (k 6 15 0x5089aa852560a7e67a62cd2c4306c69299e9f889494c17fa1261b24559365896ae1028d34a6e5589142691d450a957d4d5294459a28c6099e732129f99f9119f7b6a8b5305c295))) (k 7 13 0x4cc542259a4556ae12c4948992d5c2c1066bfc4b55844aace6264a7285362648a922a127586d9136508cd4998656b24335825c94258986146a713693a8e66c942aca37fa8a66ccc50ce641b0db24a4a74cdaa16ac32b456aadc213253aec2e62230652cd2ace1132a194e0e6ab99b6449cf658a2a52d271425396273455b24e99a52b0e561ab7155470d1c6ca223664e304d998cae7e95))))))
(br 133
(br 111
(br 94 (k 7 11 0xcd21c7099a4398c4fcc7709226690f2311e4ea0c56a9a272b947509246624a5394c51d42491918b906b5c8c23a84b2ba44f64c52115c8f1d49d52a8c4892a568b74494a54d3f0ba9a98ca68d631a8e4e14b434d50eab) (br 69 (k 6 9 0x89126a126292942d906d2248f2adc2ad0929b52315649a25c2b11123d863a4ae142646c91524aa2e908872b58e24f314fd7721d56cd) (br 84 (k 6 12 0x9c94244a6c914749693ab9156318f625a908f284d9c52862339247541829ec72b91b845190629556cd15ac9) (k 7 15 0x66a4c1ba8c9a9628b8cd22642484ad848a348c8945db24852b48dc2951762629b1ecab318174c9448a69b0e16bd834ad36a514abba18a1274385762ef5e3aa3aa52d4b133452a4ac914a5a9ed2617252c9c528dc5c92c3694a3da6d4615b256c643a4c7b28e46c7))))
(br 99
(br 146
(br 147 (k 5 7 0xa4a4393262632b6af93db5a96b32429adcc9092d988ad3258353) (br 127 (k 5 8 0x15b54d47147436aca3e7ca1a8e9ca6a90e4c5994787) (k 6 15 0x49977936cca5c8c5dd4c49d0c60972a19ecbd12170a3a8299227a9cb8ae1424b9364d5a12c9328e12e4d9324461725199423cc94b28d435e8a323a96aeb4b3d87b28d432cf0e9b)))
(br 139
(k 6 12 0x4ac8ea12b354d43089a4942568930dc872ed73630b32ed2bb5b06bdaa6b19479f04b0dc87499578b2e6358c65993d2cca61f8bd5191e2e4f69b)
(br 132
(k 7 14 0x56a7a4d2869ea54a1b1693cdc2b6c260d05254adaa8954de7a4a66228c935ccfc56aaa9e9737b2625cdc435546112e1304b9498b7a4f1d2b4bb599b362d633fd2da1d24b1963246ff26d463fd67670a350d3e4c4d5384b95d99321)
(br 90
(k 6 13 0x2625308f0cd3629c8c631726b12350c95709aa7b026c9f3d91eb9284957099a93246139621a912384f68b05ca3b270dcff21d26c10294e3315247fa4ea1255c23fd82b3)
(br 174
(k 6 12 0x3049f4aa6f314f460a63490c14399a52ab424cab43b16939370ed3652a8426c4b49ccd29542253231749f4a94c1b290e452a26b46a4a6e611055a44da48c1364cd4a8c11ee6e7d)
(br 62 (k 7 15 0x285212c4ad334c1324518e1364c9304cd2987559ccd1b9213044da4e28dfe75273a92c660a84a5a7f67336d61d4a159d214af7e28c7096264982752e4b1982a1337625e59359c7fa3a75284cdd18a1484cd1b26099a9556c3067a4d4dcb9caa6449ac6518669c55b166952e53387) (br 195 (k 5 9 0x893fe7a4f52a2cc3da4ca398ab65683da4c9fa8d7299) (br 76 (br 202 (k 6 11 0x44488a54284e23052a9bcf426e969fa4e1aa5ea6c872972224d23296b69bcc4ad0f63188f49946b9) (br 209 (k 5 7 0x4447fa4f4910e7f99b3d1fe43a84ad07e47946b9) (br 216 (k 6 12 0x1211fe8e94b4919b3d09f4a8b250912c2a7b312b4a8a7e96982b923a146499669556d37988b1334c14de7aa495a19a93415736b) (br 223 (k 4 6 0x21cc992b48ed76310f7b0b3a4a5727) (k 7 15 0x3646a8bb27d2a1764fa5549c28d924ccb311c266d5498cf4608a350c6e33516890ff21cc1298a323d16a12b4b92425c47f25a3ba8e9571cb1a4e9f8776d56c9fcde624c48922260a55379e89b21d592c651c74bda96ffa495a24c4da8d736b2221fe9549e92668953367a28a7fa4f492933d5085ed2537988c92955a1476b0dd73cd))))) (k 5 8 0xd932424d424a9664fb844a9124f95acd146599929b)))))))))
(br 93
(br 139 (k 5 10 0x54c9326d4f13630443095c3b3e862988350cf619a6499eb912ad554ed622d8b54f27631477b) (br 149 (k 5 7 0xff2be8753c274d5b58ce27c95a1d8c354b3b5b7727) (k 7 15 0x28caea9ed932435491a594fd1b26a1937bd97b9493a7f8a7b86159477b938c9287293549d146ffa9acc6c9725396a2e5922e4ff22d9a6acd4a187f97294b05c24a4b9648b929c5597294a547722d9a17b5753249d7b84a9e53a55ab21)))
(br 147
(br 69 (k 6 10 0x8e90ec115a4e8ff4258254b245259e4188eacd6320c935ad823fd6ae10b75593f5cc9354d359b9319487614689305fecd) (br 63 (k 4 7 0x384d94ac334e1526125aaa41eca551956bd) (k 7 15 0x9d305aa648bda1c92932913850904c5ba4ab98ac4aa6e92eadb2b30c19289db596e66a0c6c9525e8b36aa96669069b58c2948f2b56654935132a911eb36c84cb657a5a892cdd5324b454a45ea74ab67890972559fe9f27e559fe5caa535172bd669214748e99252accbd6aa8c318f6418d935495519265b)))
(br 81 (br 159 (k 7 12 0x1294747d4249d2ac4a97a84a2eb91394765262c2326e6e1b44ca257255b3451d1d66b046099a5253d2c73194aa64e66e2f53a55b3c29ca3c846cc5d2a13253ae4a15e842a6ca559b544dc9d355423349d2955a21253af52145d7226c5ec9) (br 183 (k 4 6 0x29e7f9ab494842a53227cd93e96b63) (br 189 (k 4 6 0x1693fc4f6125c823669ff63) (k 8 15 0x64d3c48d9a67993632ce45d2154d674db46cb8d527a98b3cc93fc648d557d9e37b1edc32692909367f8c92d450aa6bd1426aa7222db264cd464c86c6670c936425b36c61931722d367f2c626d173f8d924b212cccfab24a2a56725464a2e9229e5aa4abda98a2e94cd575399a896a6b638b94945c9b59e7c67e92a9a423f9217fa2e4c46a9926793c9aaa68be7c669fec79312a50a4a2c652b34c14c4cf12ad59096653c9f272a768cb917a45d6e6a60c364c95c8b9286c2aad8e2f87)))) (br 69 (br 177 (k 4 7 0x91a3c304ab3fd9a6cadd6b) (k 6 15 0x324c118794a8a4e93643acc6324c94aa7231b25a9826499a364e1324c13368a318c1cdd06498baa9f23b0945a985b936b318c9348d5314c59a467b9486cc249121c9b64cb74e9573f)) (k 5 7 0x1ec8724619867418c9b34d9298f69b0b52752a93)))))))
(br 145
(br 97
(br 81 (k 4 6 0x5caa6bd32464a5335163ad93717) (k 7 15 0x5ba5f2b45c0f6d92dcb532572948954e84eadc7b45cfc95a2e2e49d4a67f630954953f459cc548ad5edbc4d5174fd161c27b3fccc5b54d4f62e4d51754eb62c71714292ada4a9733f54e962e553b58d9274256969fc444a5735558fcf85cd73394a6c71712a56c5656df))
(br 93 (br 139 (k 6 12 0x14b4cd724e9ab9f2c615b1c7f136bba9ec98b09b2b9554adb18b933666a31b2279aa384d5639ec15b77bd8ff431635c9514b48b12c2cea296916730a12657256d8dc213254ae4a12b612df) (br 154 (k 4 10 0x15b4bd9328c92dec36d8c92a0d3327298c7515) (br 149 (k 5 12 0x357264f1fcc769c63ec6a7cbc97b4e672728edad430aace5454a5fe386237b14f88a2adf) (br 169 (k 5 8 0x1bf25acac254b841176d13d1563c449799251892b8561116a8cc58eff) (br 184 (k 4 8 0x84d7515324b516397b3ec9b76a5ad6e1) (k 6 15 0x66cff5cdb31bac72f67d9328cbca9fbb52d6b1296ac84a9b6b5d6de5bf2645898d3529252ffb1929a5d7492a8a2856184a2a889c37b)))))) (br 77 (k 6 12 0xe12d4c91124993a4c51d425b224c8ea6b254f592c70a12e55364d7b5bd7a091254a184a2abd2ce7e9a8c91fc83173638b8494f67f97ad91d5152128aa758ea3) (k 8 15 0xff4aca790e1429ea62928e6e12958f4b1922629e9ed2b2d6bd91e8b63d8c1ff7b52cf76f14b5ec733da564ad6b474b745cfc6c9aaa599e212d9324e13fd173305692b631cd15445c28e8bd1cc56a4ae1356121ed2b52b7c475b288863d8e1259e624269e22eb91b24994f09bd8c74cdfe45cc705394ec614e9e2956622f4fa189f54cc7c592c63aa6ffa5863a2e57517a592eb61fe4c4a184aa6bd14f1cd7b3f23a7fcd4b59533fe969f29f1735850a4a56c25311f445c8f2598e53d771bb34ae98e549669abfd16a3))))
(br 149
(br 97
(k 7 15 0x384c9274296954f47d296a16c96a4e8a12b49d6484796f1566a2c45ad66682e4b570a548b5ba873f0559ed435496a4e99a6497a384cd45c9c8a96629d52488b5e7cb5a864f1fc54a5a4ec9db24cd3f669cc4a6626494a4e9b2365314fca51acb12746cace222227b2cca58b95b1b29520c6ca4349274c92b62adf)
(br 89
(br 100 (k 5 7 0x1293fc5684d50b1c268a1a5e45a26921c4c713542bb) (k 7 15 0x2c4a129250aaa990dc4c914611431711e50a2cb5099284ad4a5124a57658b7c2249d37d424a5621b429512588a53eaec7926250926b570b54154737f833a969fa5263a249e95ab1038c9dfeb595650d8e93252bb7085db844cc9c5dbfdaac11bebd0c713e3712a2312c8bb66735ddc214b4fe63114d84a95b114164e284ad293454a63ad9))
(br 77 (k 6 10 0xc73fa6441a8620d434a952df29d17082a2f63b583622edf49d4ba986acbcdf3192f49849cc649ed6a9d357718e5492aa9a9686bb) (br 73 (k 6 9 0x45b34d52748b99a70b1c5c93a6384a83ed50b570b1cc93d8c3a4e38a7c95169aea8eb9b1e8618e3fb34d53265ebb) (br 69 (k 7 14 0x2c61ff63a9cbc64b7c4e982989934bcdfa9977b9dac6c9be6498e7b0f631aa610631aa6d93386c9927ba293b332d629e6a7f96e2d6be96f631cc63c9cff4188e8c120dff63d18d92c6cd31863c9c52d6398aee939cc6698ee631c66a932752ea63340677fd7d7b336d65bb6666ab) (br 65 (k 6 12 0x8b9cc3e8e7271c24c91d6ca7294a428891154a2edf1328bb1c438e6a78672747fb657b49c3eb34df4a8b94a4ab156968ced937c9d325522ac448f68aa6456b7d172758ebb) (br 61 (br 99 (k 3 4 0xbb1c26c95673) (k 6 15 0x36414e731d5521993e14e8b9cc254854fa8a4c9573328a93d0db2bb0b58464accc4cc234fe4c4ab276310c5a92a6309e4a8c74345c775db5418d562544513c631b5172ece6df152c9)) (k 7 14 0x3388e278de53dac7f37c63aa65390c19ed66f96e31c6fc9e861b26699cc729dfe2e446ab22e4f92c2a699aed3e5e98e6b24e12dbe7f85492adf29e4a9532f0894f9524ad0d766305498e871fc3387e9fb586accc93d0cc70d893dad9350d2f37c7fa98df3186c96f3316e97a9c26294af63a889113652adf23abbc5d5673))))))))
(br 93
(br 139 (k 7 12 0x149514138f61dd9e60aeeb9172ad15a6c98266aa61dc631b4a927d726a8bbb24df3553a4251d337163725e4bf263f8632ce861f8ab1fcf61ef3e384a96fa1c49a5e299461eccf28c8a87b50f16b1f3c9e5acb91eca3cf8cd354fe2e52d275be73) (br 144 (k 6 13 0x5cc152f4445c844bfc93444989f4b929582e1097accb5b2651a7ca97f8c11fe6e5cb2449d824a8ff4be123fcab1cc7f9563f4bd16cd03ebfe6216254d82ff4bd354452a4c49559b54df) (br 154 (k 6 11 0x324cd29288b047f946ddad74d24acf4544e9feb319a8b25a5c93a60992a91597fa4e668cd4762295) (br 164 (k 6 15 0xff37c8ab64c928a6a9b2888d52765e0fa3aa64ad24c929423eb249d0fad57facc2cdfe354cd829b47707fa22c17096a6c8ff2759266a2c6c9aa66a541936b28d6688a0a9f) (k 4 7 0x1aae1304d913b114bc2999251a5eff)))))
(br 153 (br 85 (k 7 14 0x6f916e1274d5039a24ad24dc2c123a44531474e684b64213276c888b6493458856aa1cff1092859a5897226a913fd111fe88e447fd551d1d48ba3a470ea98a3a5d24a5cce5b24852f4d49adc5394451d2b5c2c3) (br 81 (k 6 10 0xc12d63da4435af6731925ea94ff0aaa72d9324f635847b64c9274ff4586c9927b1ac8bb582a5b264ede96c3) (k 7 15 0x13a6fa2e5ed6c731fe8baa69097b4b0735e9ac1926cadd2fa28b54785eb64c97f8cf4ea2c358f632430d4f56d7ba2aa69b93ad90c17f96ae14584fac41163da54bd70a6284a3ad914b6c96ac304ab649d4596a364f6424b55eb3c358c1214b53db54e64bc35d6c7b0a9b852182a5e8894b7b52dbeb3))) (k 6 12 0x1c2a9274d919a142a933cbd07b48a8e956c992a313f1527b6c9927f0ad28552425214a94d5e8ac8ea9a8ba9ca3ad92d455af5662f4b13254adf))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, false), (140, true), (98, true), (141, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 0 := hmem (142, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, false), (140, true), (98, true), (141, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, false), (140, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2.main
