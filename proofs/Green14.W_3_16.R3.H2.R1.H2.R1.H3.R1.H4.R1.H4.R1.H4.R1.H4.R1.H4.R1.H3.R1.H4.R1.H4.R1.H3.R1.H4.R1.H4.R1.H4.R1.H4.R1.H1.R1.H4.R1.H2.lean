import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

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
    ClosedState 116 238 (0x8004020081000000000000000000000000000, 0x20155c774000000000000000000000000000) ∧
    ClosedState 116 238 (0x4000020081000000000000000000000000000, 0x101555c774000000000000000000000000000) ∧
    ClosedState 116 238 (0x40020081000000000000000000000000000, 0x501555c774000000000000000000000000000) ∧
    ClosedState 116 238 (0x20080400000000000000000000000000, 0x555c775000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 106
(br 150
(br 152 (k 6 13 0xbfac69cdf4b1a5759293715946453da18a3c195750ec617e5ca7b4358ca658d43398b92ad2616d2e6d69ca4a9b59d1c60d4639b2654686ff0378968736d6689c5c526c6bf9575fe8f23) (k 8 15 0x2b24b89766da4a1ddc66d6cb5c548ca924099a51172d48d2669844dcab55d2f496b2be91556ee24fe7250d2f949712ff42910ad29292a6eb2899fed48a326ca91c59a0bb316b287464ff334c22b48923cc51febf48d8424d8350ed224cc550eb629e955255b2e64610e94db5591b649696ac8db464e2b959d4428e7e0a336d2eadad8ad334b9918aca52ad23c9295abf8a85198e410b414d766397c731a51312b5dae566b1))
(br 159
(br 89 (k 7 13 0x17f4e42c72297a976d27252d91b6e5458a6e3892a25f5b42cbb43d649ca562fc9f4e56343cc4519254c57e2b49f58d3913d0e551024a94742cf258864a4c9f15c4a5b32f50397aed0b4397c3896224c5742d0e690674bd295d8ae49a16284b14c525254714dd367d14f4acbbaca962ee5eb9) (br 85 (k 5 11 0x2fdbb091b184ea364c4bc5343b1e6f8dfc9b6651a4c177564a57653563a39270315597a2f43) (br 99 (k 4 7 0x16f2ec4d942631363dc8c4dab64a9625095aa3) (k 7 15 0x1362793e6f87f3187fa1a0650c7b37c43c0d26bf15a25616a38954982e5025e93e2f1727f10c9312b0b5fa8c971226692f4f459162a8a624d1434bcbe40d233ba9e714dca3c95362624887938a4a9b4484a52258a629b4a858aa34d4c517139a8ca57254451e1d395685f92a913fcb921d8abb))))
(br 60
(br 168
(br 52 (k 5 7 0xa2ad10466a7a8c99ca69672b2044955a4dac23298a91) (br 39 (k 4 7 0x2074d1cc9325d23172b3) (br 182 (k 6 13 0xb5508e2489033692f4d147a6a536956c264812c5715668e9ba76948df2929f2ed724ed493990eb3) (k 6 15 0x3fc1acb11fd3e1787a51c5d48cb1204ea56976959feb9176bfae256e04ac9b6559325095a5897a6297e91246cd))))
(br 177 (br 52 (k 2 3 0x9158519) (br 182 (k 4 6 0x1474dd3b50c8aa86a6961b4d24a6a9319) (k 7 15 0xcd232b1292d1afe89d843525f962a7a6a9ed269ab5a862273d50d350753368e8ba869ad26c25854b2c250a6aa5d34b0d1d3d50d3b9499160ccd4f6338705cd253548949605622934d5aee213662d26c22c43aa76912e6523363235))) (br 213 (k 5 10 0x2e456a86b391204c8a4464976c6e04a6a7a94dc4c4b32deb62c0b1a1d59394d84a6a7b19) (br 222 (k 6 13 0x4f525456b2a68c9ae903910b9589438129a94dc44a56d6054240da4455855b53527725ccb02c687564e53610a1a6a7b19) (k 7 15 0x46491a6ac0a52912265cac49aa52b88b149519c0ac25c52b5094d48db48a9139e9819293d58632584b1326929493c94922690a128e5697664b1b59c88565154af234d4d5225fc4f9925dd6702456e24f549143a4dc492e06d2455b16058d1765a9565f8815998a18b4750ae349b08488e223d62c997c589d4494ec5c8fa4f92256a865213e5dd245874a36a2b4d4f63387)))))
(br 168
(br 51 (k 6 11 0x6ddfc8f37c36d3d989124b9cc5587727d76930ad6d9765fa8ca6ab64bc0c5f9be5dc8c5f9464a939554bf2ec9f438b5176ac93ea336d72b3) (br 33 (k 6 14 0x2da988a340c6d1027f2a5722fd4b398c57f8bf535315550e2fd9a750bd5598e31d4262892cc54d48d7e9124a9b8e21c5224d972ad27a4c47748cb35f95728cde6f9febb) (br 15 (k 6 9 0xe6ab37c39a0691afc81a46c7172b30b32987ea18b56faec6d9565d92627cbb3994d818932ee46176872e56655) (k 8 15 0xcd2da4389b4e4879899a752e436ca35c97a639426287fcc4b148d7e911b64d5236f93148d7e59ab44c5232cd7e2e56225cb3a5a7a194412d499ac8bf3fd9abb172144812849130609e96aca7b4d20639ddd121729e912a4944410e6499c4813d851ae4c5286b62fcdb28f4317e5c976731769313559529288ad3da8e6258d471466697ebb918bf15aa3176871465dae5665503d19466a8450dc522aaa723349126c36ae55a40e56173312af231734d5d843cc4412b4692e5660d27f99a1a46f1b48f1fd725116691a0444a4659946a116db4afa1e8ca50a44aa0d))))
(br 42 (k 8 15 0x113166628ab38d845998a5cae2811662fcff51956a114691a44a7a92929499cb4a53d3dc0a2b3110eb6a26669494d51926a59ab7394089f2cc9b3146298423c755b50e8999a71b08b8a9ab6d253529b2929b39489152cd6d2b626cb959ce5426ec9e9a5875b5435849a96194ae234e04c3ac2b6a524d529c0ec450ad3a52d6b0aae34c545c68ed3abeac947a6a2f3998d8c2e56681a4653e26122695b44f55b598afd1d17988db2fd3da6ce434c54ddadb8db1eac56549b08b350923489474ae624c4b92444c571a6931a1ad6524c5b0e1c5c53598a3294db44ae624a54d489a6c799) (br 51 (br 204 (k 6 11 0x18b61131b085cafc872fadba6ad7a12c228a52488b9989a4c8a276d19a9482f99a92d6549b08a21463fafcab31495ae4cd508ab2fc97ca52225f4d5c53d53c91a265199b474ae6387) (br 213 (k 6 12 0x4f49710e5caccbbab7032b71348c604a14569aabb125b6e222ad8b1b59b089eaaaa7d849ed36528c8b322f315367363) (br 73 (k 0 0 0x0) (br 222 (k 6 11 0x5997e8749513334c3a524f513336c28c9c45127aa7939a38abb6cbf2aea7a1cabc4d3d28e91a2ecdb1cc42557e092afd469b21cb9598b312d56a1172928b39c85cacd42316c24f63281) (k 8 15 0x113272165155dee28124a8999a19abb36cab23c43a26b3314e221cff314cd40d8407b3253643afcb927d666f8b33351555a8451a4691292a6ab660d13af939335a54568ea7a57310b9334d1ade5c8c66244ccd0954d8c98999b312e482273132e49cb34a20b35a8fe4bb6c7fcf49544c5db34e25ad1916642ce462d85022e497264a32aca92b4cd2f4c5325220e6bf28c9719a62a2aab086178aeb350d8cc18a3accbf2ae2627e4628e2bacd4d48e0618ca9235464ac8199a95d3d762769ca7b831b66f9ff4709f599fe5fdbc5192e55c2c1c6fa2f8ea66aeec7cf))))) (k 6 13 0x4db1c51ab4bd314b12e44d86f5192edb0fea791e2b52b6faacbf9724ae9e2b6be4adbeb303aa1dbebb0b35fcbe1cc7b2b4a32ce262ccbb13503a48ad28cb128572bf17eff)))))))
(br 111
(br 100
(k 7 14 0x2a4989312aac2908a39f89f57ad45da349d08d579525d90b51ca95e93abf14612298912bb27cb52a5364ea54255464f86724c4d90f3f1129d5f98311b0b56c9f2755e122955da845497a1fe48cfd2b5d9634fc9d4f84d87427a7f214ac9f57b1436a72285294e6e210e3e9264da870226c4dd8c27d465fe1c26db69fa564fabe6219c41926890d6c2ad)
(br 94
(k 8 15 0x23c95264ad1cc4fc3b41a5639abc21d3d418e690a969f2fc48d631ec7350d5e4198edb0ada0d472fd0bb188321935c9ae6398c1a7b474bd294fe86ab1a2a397e20caf568a8922ad2fcd14fca21c4514c52524466b44952fe2a0bc3a93f190772bd22bf3da8c2e4ad27c911464a6269e8bd2f15a9790eb6245294bcae28c9f10aa594b566a2464793a867bea4a91a3acc485524c93e1128aa1c911455a2548324566bb)
(br 154
(br 70 (k 5 9 0x51cfc0c250d8cf651d3450afa2f8ea55d4da8a532314dc09234e49cd36e26d0a15f4755d98f15) (k 7 15 0x1712d4ad51d8927b4d4e45c9066398a598955f95e2bc56afcc5334bb4993f53417e514546d569225dcc49fa96a6ca539438cd4bd562cc931674b254a34f9d43a939949154393f454b35586290a4ad653e81))
(br 146
(k 0 0 0x0)
(br 148
(k 7 15 0x5c9d4bf2ec262c72ecbf246b93a91aad17e5d88327d3a2355a8503921559244655b5662e6463d9021ed1b5529a9c9365685593e752048d689324e4ad5f9234c4b35dad451c912b57e44cbf6898f1514268a422fe9c8674351d639f93f58c733da2622657d64691b689a44b9918bf485138a81d5394895e9327c48a6566c5)
(br 64
(k 3 5 0x50aec5f966c5334b5)
(br 58
(k 5 9 0x1069ba6c691cc7d2bc911a21ed23226a22b75120ec24ad4390a728d)
(br 52
(k 6 11 0x2e4d112a8a96a6885f4e58a18a8a9145d668d14c521ca8cd345214e71254531486fa25465454b518e4f97e59b16e299)
(br 46
(k 6 13 0x514c525462c545693a6690a3292a484d18a873334b362a644a8ca8a98a66e544292a32a2b8912a32a2a62df490a9221c4f9a2af3352b5352f51d3365)
(br 40 (k 7 13 0x1152fea1a7347336318fad3a5fad0b32b49162aaa4e96b4d2420b962a8b4da88aad4471248bb2e465132c5455428d068d6549484912b2a2cc5339510a8a9512e69b8922a2d72a4bf5a4551a0b946b145508d5a93b852a34545555a6dc490891a8e97d653365) (br 34 (br 76 (k 7 15 0x122bb274af2b4b3142b51769595a48afcd10b361491456b2c522acd0be90945194b5254c5508d14c521c999b9512298aa290891545314869a64e4697df44898a31585255450d64fa4315556b3710cd91a8e97a9b65) (k 5 12 0x2442e42d21d4217d22a88795464268d65b914230915489a37128ab1abe1b55639)) (br 178 (k 5 9 0x61344b1b062bccd555b99189ba38ad979514c69a99) (br 28 (k 5 8 0x8aa8aaa96aa8d3462df421e461249936863a862a8d) (br 76 (br 184 (k 5 8 0x254b51f45a62a5a98b95121cab0aaaa2b7d22a8d2aa5a97e48891629a34d) (k 7 15 0x4541e4916293a3156aaad341cc5f2beb222b5916921344aa1b515b6b5a1cc5f2bf423e9228d0bb244be344921766b48459a7d42345212459b951594e5423899390959a89a266e24c292d2458a8aaaa9c8c52fe9a1465fa6c731f4cd2468e554c56965f7d)) (k 5 8 0xb910a1ed2a31e2a0b48762a84629842bcbea8a442f942d1)))))))))))))))
(br 146
(br 100 (k 7 13 0x15b614845f8c52d5035987f56843acd4628d762cc5697aa32ec862ec751f4cd242b5142ad2ae1c454b16d81c6c290accd75a9594c5215e98a2b697a9a449699cd842f5150eade4fcc55aaf0cd315425954db0935989629c8518873b9089acc55b3f139b0b22588b7d357742e429d) (br 154 (k 7 13 0x16118a27e59956a6944a15c923510a234861569a5d458d2ed6a4acc444c5dd64566d289aaa91a88bb35d4798af4b0b023c8972cca3a893a25cd5acc551e49d428cd52d2f9fa042f4b53c8af97f5118851d45391b53a545399f95eb1) (br 94 (k 7 14 0x2c54d4852f1bc814ec41a56db14ba8af2aa95566579b2ac2a4d1ca4a2eb4a76909555a69ba1243952438930228e8bcfcaf98a437d1174bc872ef0e45d2f2fe95aaa97d8531968872ed175792b2ecd716a96d1ea359) (br 166 (br 58 (k 5 7 0xa32d4950a1a8ab45092242e42b4a922b4852d66299) (k 7 15 0x28cad2862ed866b8224834a95abb31526314de2fcc530db6992aa5a8a8d65a9514734c45693a7d18a9135d32391212c531262ad274c54c914274ad15a62a46a2a4a42988b92a290a74b558944545151aeb12e55a428a8a42b14e98a5d048a6290a657e5c98a69)) (k 7 15 0x4fd2d57d574dc96d1d494844fe2f5132ab28952d55e2eccd242dbc388bcc4919684555a6696b2d2bd6259547a89652c4b2cb451ecb5125b7d1c896ab495214792bc334c536f0e5853196985595ad2cb47a88db57a648a163874b4d6aca315ad5968f51288ad0af35d5a99063a655a7d0ad35d32cd214c52e82c55a44ad2bf2d45fb34b9314d22146d2ccb4a42c88f2314b52565a56d47a8a650359)))))
(br 151
(br 86
(k 7 15 0x314bb0d757b24b11565d93f2d55e48db681833a625aabd677f3265099a9df6457966136c92c723c7171aaacaa1a7a2cd3f536528ced46697a4298a9ae8c559b636d4625aa5946875986b1a248d5459cd4c52d55e5dd6c2ab2914359ad9294d559b48a191855e1ca2a6aaf98c4c6891a4c57a556524d5554b562b903acfc551e4af98b02589222c676325192459a95)
(br 71
(k 7 12 0x9135cc90ab18681d34c912ea32fcce324bd0ce9559e1c225864b8c3ad9465f8bd4d54726a9159a7424539988764b94352ed235cc9ad85e92b4d25ef62453905724d6ac959abc0c32bcabbda2f5b4b8bd448b0d55474e5672d)
(br 66
(k 5 10 0x4a4af90c7936c9d0bb2f92a8985f134aa9ae952d4c55167e2b6bb1d4d73c93a99)
(br 61
(k 7 14 0x274b55092ac32acaf15ed713f1795e4aacc4692abf102b913f274af64b345c522649614c68ebd262508b3284cd0f295274b513ac5649611c521aa94d32545556725944a93a5a98ac90c3553a84ea8cab2bdae154753152299)
(br 56 (k 7 13 0x791426b97268c8c952524a91a588f297224489923255e5dacc909a26b8d12f4ca5093a6689d2ecc9334ea19a50aecd71d4c94a866942bb19a7535cc91766b93ba55a82bd43234c4972ce8a12e44aecab2cd8a99) (br 51 (k 7 15 0xa1345212caa2a6a5d12aa28b95a95b9ad342d5454d6922d6b65652989d8456cb39a8b364a53390b0af4d1aa93a6692d1929d334ea5649d2cca4adabd2db4da2840cbf3f5355b29a4ea7eadacc8944d8a1126b889629436113f2266250a269b5a85fa46a6a6244966d18df2105f9090461112812852a99) (br 46 (k 5 9 0x5ecd459973452542868a2a8ea35cc94b52a0bb51cd7a299b3f2758a99) (br 41 (k 6 10 0x2bc57ab65ca26b51f457992cd192952aaa29762fd4535c59aed6a28aa6acb3f4b58a5659a15e44966bb4a8b52bd9299) (br 36 (k 6 10 0x87234e44a976b325a6b8863ca5c40a24346aa9c85a94659cfc5aabc9d648931ccaf26dae61d6d56c254ca5e9fe2d7432ccc3b6ab73f0c39fa2e59abd7699) (br 76 (br 72 (k 4 6 0x14d1664e9544e99a75194535665493ac5) (k 6 15 0x155344cd315450c52cc95c38669fe5eab6b697d7f143b699abf9f93f45cb3578b6ab7612c65abb14d2ed6a6693a62b4aa2ce424e7e3465a28d3ad730e595559f84d96755514b55793ac9)) (k 5 8 0x56cb3224970b92567e25732224b34e95f4d135325125992f39)))))))))))
(br 156
(br 81
(k 7 14 0x2748d3346484eb25363fd855552927e5993ac9b0846d34b258ad426cb3649623fd29aa9942cd3f25e521ecb3555927528ebc89155caca267bad9592c4bfa687b9f86d8fe4fd6d4d4fd2e3249d2ecad59cd44699a2253a5aa14a69663245d3fe622cd4d4c55e3253b45)
(br 71 (k 5 8 0xc912e98ac43299a5654d13ac9334b15a94d2768a99) (br 66 (br 154 (k 3 6 0x11adb334bf2c513) (k 6 15 0xba4685da34b32d69ac48ace15a5556fa334aa17e5a99b852b6c5556a2484bf33433472499feb55567e4ea645aa0425d42b48a146b4a4e87556aaa142995aca49896650e7e4e96ab1)) (br 61 (k 6 14 0x227595f99ad282a8a19f93b9527eb4df48d62a645697e909d44c8993ad344d95a4fc9d2b58ac92b29d8b356e522669b55099236b2a693b4519a5fa2735) (br 56 (k 6 13 0x565326489fb2536c69622cad45895b4a6aa652aada9d4648aca7a90cfc892ccc953532c5056aceb2a693b450b36d96266a2735) (br 51 (k 6 13 0xac91244d3616b4a1669da2f59628ea167592768a19a9dd657daaa641069b1bd334d142092a6acc48a5d8a3155a536ab291926d99a5fa2735) (br 46 (k 4 7 0xac93a94a9a991065c8b389cd4a6a6b45) (k 7 15 0x18a3aaaaa2a64b1325350c5515554c9213a902275922d56256e6b5728a9a82e55b4d224a6a6b5b28b31ab9242fc9b5a8a6a5c8962a8a1764d92e4f9b657a0c57e4d0344d5a2bc7344d03ab8fcaca8e5667658862cfe53432b6534b12bcc95a8fa668accfcb3224c95358aa28b1534419729bcfc649228928b312cd5a53))))))))
(br 86
(br 171
(k 6 11 0x122509a2af58c9da069a97135e4640e56ad93545e7b51302ae875cc8af50935a88b2d4599b1cc4a2a2a5897e9ec644f6a251d1798945ac8b2ab2ca92b315899343)
(br 176
(k 7 12 0x145455294655116f3fd4fb1ae2a3d6c1ee9ab4a7e4b96f4feb7431aea191528ea1d6cb311cd738e8caca9636c9d942bed64a8d2cb138dfc589b621c9156cee0f64be468626c913348e50d1ea794329a8f28647d1842a8a8ad64b136efe831232269f13)
(br 181 (k 7 13 0x48c51535cc9312df3b15bc3a86b2bcd3450d31a6af36324622aa14ee9b3f29b694b49d246a5ab29da8e263654fd625145ccacacb2258a97434f440d83bfa6aafd6e9b5108aac4bf36d3da685fa7b4d5e8a2d359319) (br 191 (k 8 14 0xb12f5510a3c193125d236d97f2916955653c9252a3a47130bb734db42b2a2c52a615955958a5aaaa2f565545373268b590b5254c56555594d2cac93a688a14893f2756219258a84adadf3bc097d126f22b2a12457db48af0d4d161ee24acdeac6cc9d448a857d988314c933b6cbf2c5038c97d16a4aa8a9a97a25533592c4acafc0f6b94f95e5fb6c6297e4a897468ea35cbf4c9639126a3a92a5a98aa1d2ea34d) (br 196 (k 6 9 0x4a416b59a6a2ad127e4e929a1af2b11423ddc4ada7a12a3ad34bd306c0ca4aa92ab1a1d443457a64b025894319) (br 201 (k 7 11 0x17a64ab323193170ea4292aca8d15a98a2bd9256eab292b33b1fe9fabe544b1245b54a96f53cd73feb617a94962a31b658c8c94962935c95b6d5a36446b2544dac4a7b6d061664995f51d64b152e6f4d) (br 206 (k 7 15 0x352493444cad294a8458d99989a2b8ad2754645ca6e18e5d97e8d28ebd4a547512a28c83349162b2ab292aa2d653212b716557d334d2284d15c569464ea246a3d444928a754657a51d71635b5654c6b3365256522cb31515294659343) (br 211 (k 6 12 0xa6ac46454dac93aa113f94a46a6a6ad12fa2c51350e0494a9b715e4508a13a99b692527fa46ac8ccac675a688bd9585536fa346834dcb5345132fd4266cc43155594a2e9d8755f53b2869b19) (br 161 (k 7 15 0xb956c509325e9a258cf4c3a9a5f9779fd14124a11d69a2d5456492d214955897b31145aca9a5eda42bcb92fcb525545a694db28bf52cea44cb7ab6aa977234ed475e8852ca752555558d4462a8a4f57a648add955558c645a844d065f9b685254ada5a9fa9ab2b1468ad555a88aad44b290a5acc4922c45cd444a889d46cb313a8989d485314b550a7729) (k 6 11 0x2844c4922c5422c7313a95556d379d8639ae5d97e8d26f29176a3af4b1a8a8c25d464993756d662555bb195b20d912fe068f))))))))))
(k 7 15 0xadd5547324bb16542a8a53c9f2e4d12fe462468514299c2929b48b565545595635569aad9293fc94a42b7a7b239f9442bd131fd3653c4f4a93e1349544d7e28e2e9b6bd205727b16226ca95e91a4ca5c27d32254b93a9022fc9d0995fa54b52859289)))))))
  · exact (br 140
(br 147
(br 160 (k 7 12 0x304af15a635925d9ae616731714daa8b12cc97c6a730317a324bda69516d951295395895166cacb7aaa18f4735d61556ae2cf1ad28afd1d8d4f555c0d24304af6046395e59d5d3ba4c546b95a326b328cc340cbd5f8c745ca8c0cbd66915545476d859dbd475465f3f) (br 151 (k 6 11 0xa524452aecc90ee244ad2ecc959b1e60561bdaf413dc0962b0df57a192a3acdaaa6cfc5e962a69aa27551355931717b5753fa38d556992db) (k 8 15 0x60cbd27e95cecc18b098258e0d134f4db4fd7a0c15e94a58d258533eb7b233f9ddf46d9513057a639552a3959597324e7e3044e98349614c9ae656e073f4ae76d50b0aa260af53da48bd57eba294db9599917a9ed245fb072b9dd945f8da5eb5ab7a9235f0a65c6fe0e565be7e5752b30c61b6cc8926cd4f4585515e8b1336563557b6de0c545b69ed0e8f4d066a275b4f459a8639d45aa182b0b544f592a5182b0af6fa10e89b54a4a869ea949eaf6ca376db2cb914f69b17)))
(br 137
(br 150 (k 5 8 0x236d71025ea662729e9af1758aa3652a697a2ed5) (br 141 (k 5 12 0xabb7afeaf9155f8a2d4c4f67acf4728eabb1caba72a4abf4115535d39a0c0cafa8f35) (br 129 (k 6 9 0x16951456ce45e93959592294c96ad5ca2aa2a195751551c69ad9cd04afaca455926b8a8d94ae9755b2919255d3bbf93b6b94155d3b9cc5c326669caa735) (k 7 15 0x9dace5b6de33caba3b1cdf03570260d9d6f0db3055bc0abb5faa9ae69d3b9c8bd294576de5fddc5e98ecf2722f6bac1a3cccae8b0a955d6048baa6a4b54b2b24615ad8baa7419cd5c15d94d1cc95e9b663a72a0d442dac737daa55cdfa089dd7d4799d144cd5f5ecdf55d7a28f29596baa98a0a7299d9d49574a9abab3d1d8e2cf3b48d5351db715))))
(br 162
(br 106 (k 6 12 0x56a845697b410a164541584c128ece534ad4b5b6604c19ea941f54d2b4bd5f87d4b4bd2b539b393340d396dae44acad4e5610b24ad35420e34d32469146a20c2952f682cd) (br 148 (k 6 15 0x142a09837d5355d4f42ce8132523a8951c89916052246e82c19824ccc16da7abd091504c15eabaad167578bd314ad50722c18bd324a1304ad28dae2fd86305b715) (k 8 14 0x1c48117e66aea9119a5295a206c2a11822cf4745cd72ec54d4745ecec1a44619aec15edf452a2a3a8cd5b4ad09145d5a2e91b3ea952a13ab6d9cdb2c8cd27f151536459ac1a571b13f46eaa95c0d7a0d78aa062fe36bd17ac51b6a56345edb46294a9d40d04668ccb352a2575ac28c8b072332464a8f6136c5799a648a25f712e88c9a8a45413057a2068aa44a1306ba32246ec2a0d9ca0ac2cd22a81b6d4b4d)))
(br 157
(br 150 (k 6 10 0xd751c2f49d2b5625c8b7af6c20c79cd856f4cd4b6518e6856918ec2afaa9e456227ea560ac34d2a652972668b916f40a94cdb08b92f582d5) (br 156 (k 7 13 0xda1e946baa951531427eb1524c94d54a295aa9d06d5d54bad22a1626d97e5c982a0b54da9a8439425fa6ad54edb418e6dd85539a9aa31d1736e82cd1b6669626a89f93abaac4668bf4fd6745eeb616066aad) (br 153 (k 6 10 0x13a8a97a9ea949a97acd3022c561528b0962badf5723559b5534a59cdb2c54a66d1c4a6069a86714a569226093e8b2bc4faad7ad7) (br 138 (k 6 12 0x35accb0aa4dd4af2eadf1aa57c1d470df2bd8db39ae31e8f6f206c2aa654cd595d5c948c92b4d7a0ada5cd6d5ad6f29250a8260b5553a68bea9ac72aeab3f) (br 129 (br 180 (k 4 6 0x14d4d575081adade94a9b3f) (k 6 15 0x141161506cec8d95a56342e4a5606cb832c4cd14161cc1aa9935b4f4b39b666b02948d54a71a63489554b0afa94e049fadcfc585819a856ca5799fdd4334a55d4c1649ae5046bd367f6f)) (k 4 5 0x6448927c958bf36e8eb319b23))))))
(br 107 (br 192 (k 5 9 0x10345c40d4b3511546d7e24681505519e94166a5ebd17a62a2b29) (br 197 (k 5 11 0x48d62c1a7a66855cccc34ae5ebd4d496a7c8d9359593599a470320717) (br 202 (k 5 10 0x13f5252b4d42b682a6a6a94c0d172ea9cb32c29334e66a40a2a3259a2a3334b57b6d) (br 207 (k 5 12 0xa9a929aa46575a5546662a3339f93f8a94742e5abd26651ade9f27e99a564fe6a91c0d17) (br 212 (k 5 10 0xc94a49aa565ea2eb170481a2e5ee84812568b97a97b044b69a2f52f3165351) (k 7 15 0x5f962bd2b4c50972bd6251a7aa51465f8a5316eab92829a93581a2ecd26a2569eaa2aea6b3330d3f13db2cb57a4f541157baa7b3581a2f6d26a17e4196266ccd3f26b1b5e93f4ac51ca54d27f234d6065965a27f038b88ba94aeab4a0b349fa5e5f5654d66696af6dbbd27e8d8cd95a6a15a5e98b2948d358189fa6aa1c0caf8b935282a515199a7e8d96596af515336dbb3)))))) (k 6 13 0x5553d4e44e5896646d254bda3a2e97b548da2a81d349c94742ec240d33d08a1c0cd4818b12f63645e7341))))))
(br 147
(br 160 (k 6 12 0x3052d176648254ab5ec6cc14b68e3054daa9af4917e5e85ed854d57d65a58a330c6baf4936695530d476dcfc9f98d5691b62d3f52d765bd695659257d6f2973f4edaf17) (br 152 (k 4 8 0x595492b664afaacaaea2c5c166d55967f47) (br 176 (k 5 12 0x95a5a812f54d2fec2c5c654bd4fe8eaf982968668b9e957b47ac947b28c1a6747a68bd4b61749) (br 180 (k 4 6 0x95a36a4ac49594d46e92a123781) (k 8 15 0x1634d236be95d614bd1c489525835929a57585aca842f4c1b2a9a46c3897ac129aa1ace84534cdac8bd45c9ea9b4960e64334c1b28d531d1ba68ae90ea6a76c728a589aa8dcac5f562db19234902588b1d4c5eb39119246c651c46392d6a8d753637492b5638912b644db4f69a2f4a397657b1d5528eaab6ccca372b15abec2d17ace0446eb229a9695a45d7b59608959b68bd654dc885368ab7a37595970379)))))
(br 133
(br 107 (k 4 7 0xc94dd234c499a2691d2457e66aba472b29717) (br 137 (k 6 9 0x55caf25c9c9922b4c9b39672ad3ba3b1ca3aaab4ac298d754915759d2daa99223cbfa3af45fd33ababe17ec725e8edb) (k 7 15 0xa11835d205414e5490ad2258e5e8acab4c98babab4a7241e92958972a651abac72f4abcad494dcec45e82a498d5a5554ad614e549a294536d61bb92953561b69575255d45d2b29b45acabca58a09aa94d2c83a6f83566a62a7372965fd1d8e26f4b2aa9cccd476d9336352d51e9215f6f2ee2f3117faba6ea39595d6ce30258ce4a2d05318b8ad254c56d866542c096359199aca9b619597acd)))
(br 98
(br 160 (k 6 13 0x45cdb14a4c93f2bcadbf98654c814fd29355924fd57aaa733b19151f3227cbb325475eb1a3269a2f55b450834ca2e6d8c76f95acd147639475e8ad3253951db6a4c4c46cab8ba92d7) (k 7 15 0x6390359354c90ad644c920499acafa6aa8417a9ea0440a9456a8517ac84ca92a1a69ab81022a9240a96b26ab04ac8c8d654256703690a51748ba0496986bd356b36116a288a495b914894d2b46d509132b5822dad7b0ca46aa5264a9339))
(br 182
(k 7 14 0x103535171ae61a272928f315843350339095a0641645621b4814f54228ed50dbc2d94b2a54a3d650357662b08b12848130a599c8b1244509b599574850db2cb3236cdaad122c0962952065256561a6a6c6a90235d13335314a85899a6a9b45890398a5494a053671)
(br 175
(br 56
(k 6 14 0xa29024ab3456b5d3144c5953d9d93b514ad5f53dacad2b0a72989494c6a61b640992bd6345eab6524a69a9b)
(br 49
(k 6 11 0xdb9da62acaeacd09536d4ec3206d744c35eb289aca9893144cd794aa635e9a514a9cc51335e8216f81e1c5edd4a3cfe769b)
(br 42 (k 6 12 0x1925d8bb35e06325396da564acdba3a2ecd15960a72b0a833d2522aa9ca526aab3ad2538d4f4da2c469082993245d595694c42eca52aad0cdaca8b4d) (br 35 (k 6 12 0x2bccd4ed3118e81ab481b5d1313b819ae2a7414e5292c5614c6ea272a0cec9db34d74c67e1673b4ad135794728f1327e9ccc6369b) (br 28 (k 6 13 0x534ad4c4bf334c327ec3b5d1313ba4ac2bea624ed0744d2b1e57546eb25d6a62b440af652a68952066db353d536829b) (br 21 (k 7 12 0x36ab4a12bc9faeacd17ec3186d719aae95b3144c2b48d95e6baf53da0a8e2f65235d3128a4a67698a733f22698c6c5e5614c57a94dd494a9aaf0e8af28e89a631b0c95edd74a5e5695841af7b69c6235ce64fd05394a7129b) (br 14 (k 6 11 0xc32bccd2b4d712a4a6ba408b2a4ac34522e639b73144c325229c9494e562b0a62a98bd25448ac2ad94a9a0a35ea9b3f44c98a271b17a9edd6829b) (br 196 (k 6 15 0x145354a5334ad252aca8e95b5c9e95b3b44c56b02a9a9a58ad2b089527ea2a8ebf9aebd1f58d4f54d1752bc624fab6829c8bd5754d2b6529b) (br 210 (k 6 15 0xa2d34bab0ea6b34d52b41ab3b51458eb4ad4f6b29ca62a985edd489abc81c6e824c6fa5069a0fa5aaf6529b) (k 5 10 0x574a0cf4a0b344aa26ad0579aebd4f6824f4af46eb2be97560d1b44e8e17a409f464ab6529b))))))))))
(k 6 11 0x51c268fa5d9024fd1b5ed045e96f41eb2c305da06aa97b45a085895350d64a2d068e4ae72cd103a0b5c4b51b55d77a9a06a5ace91a5313)))))))
  · exact (br 147
(br 141
(br 149 (k 6 14 0x162c497a649aab2d25314f4b5afeabd14669ae0bf632847539b26418b6dcd2661cd447e92c9926c1d35190c1a4ada1d4cd1423a99b83465061d519398508ea66e0d2747) (br 139 (k 7 12 0x159315693446b9831acbb24d5b5f8cd5b4bdb98d4cb4bd534cd68d24516b2a5b06344a5b145669aa1a4d84af8d1a4a6a28c8330e7e28c61b368b311a3aca92b985791faf27d6f4feb6b58a0d26962eeaf3d) (br 159 (k 7 14 0xc935c43ecd370f66095e2834d3fd352b729518a4ab6a32185ea8c9b27cc7a31325ea52cd93d1d4cd61a0c9309f579565f955324d7618acb0ccd41e4ca08adabf319a94b94dcc5356b557225c5655af3e9e9a36bd85346dade57f584bfd26b323) (br 154 (k 7 13 0x324d751c26d76559ae26d864097a6898c4895a30d232f5765255b44e8e6b86bc4d9348f9630cbb26cdf186cda46bfd19dc9e98a5694d505891ac852b4c54a8c55e93d227494a5a37b0ad519069198630d761873129b49648a4c4e8ec70afae7495b531ac85ecc498db4c5127494de9651d5b23e8328c932b7235ce7a9f) (br 99 (br 164 (br 145 (k 4 8 0x3473ed3d6d730a32ed7ed7b1e57d5d37) (k 6 15 0xbf26ca11a226cd15194228446147474dd5f52c664a466d1c8655d3752ca78309b6697a6898c509a3b30a5509a2c364d7328f13)) (k 3 5 0x5694b414c529)) (k 7 13 0x13252d655f59466b252305d1ec9966d044665a62ca4d519a17e57b34b12b4b5b882bcb166d071215b4151d23186519577b27d4a1bf490c39e94666a96a50a533692a5a669a29a62d2652d11133a913c989bd05316689f35cbb0775f86a9827d5556289a96750ab2fceea693e91e4c1124f1dd7ec79ae68b3692bd))))))
(br 111
(br 171
(k 6 9 0x13526ab31665fb44559665fb6c9bcac568ea5d96395cb423ec25066e4acdb6a9fe4d4db5752bd59e44a97a689b652a267fb04324ad1d5b65254d4d53b59a56af)
(br 181 (k 7 13 0x53c31e7a89cd4d18cdb9991b1d1cff18226a60a473d4c5aa1ab3555896cd523b093d5568a4fdff590c1324c56d966154c55e98e344c72f6ba15aaf4b66a334db5667f411473fd3b6d8db9f94568a5719) (br 166 (k 7 13 0x284d12f4d52c44ce8e9da6e285aa2eca326dfe4b58f4916268ae24ed23c387fd255e292d53fd7db1a5b69256ae97a1433d2c4bf3342099ac9b6c6691a58e4692aad8466899d7d636d96363d7b577069ed045686898b49577065272329292268fa4495a244be99a20b14adb08ad288ad6089fa7d2b2ccc75096359) (br 196 (k 6 8 0x9d99b490cda4db44dc648cab2a0a7666ab49a96357682b4a322b55d2f652d10b3448bd26ccd8c929504acea495e4c2cb355a294b5644ae9265fd0444d5a5eca5a361) (br 201 (k 6 10 0x3593f56b464dd3f7113f6d9415995b42d3f6327f554ac52566565133366a56ca49ff636daf62538b15d379f856d1f519673f63a577f) (br 206 (k 6 11 0x755f75adb25abee44b1e0c68a5663b34a7a8a9ac4c26e756a57d6db226457e58d55899495067a2f59b61) (br 211 (k 6 11 0x4fb44c728b3528a9bac6db13753cbe5099b490c1a4cecb1b473f2172b0d6d1ac627f7f4dd13aa93527e9aa827518ea118ecd568a4a6ab331d7626a71525371424d4f899cd65761) (br 216 (k 6 8 0x44c9ba7695cb452a26c126e95abc91b46b9cfc9aa5627d554ad5e345494ad829692b27b235ce7f61) (k 8 15 0x67d8344c227a92853b949354ad1e505319b95d4d5fe4fd8ead0b331db65897e344c789b045e93e59ada5089ba27315055a2fd1362a32d517a58889314d10a55ea7a9691a4f537bf2f9555053117b193a8db31c31563accfcbda833d4d6fa1a2ad27c68cf48d27ec75082cab4c51629ab452b17ebd27e958fec766d84a0a6e2f48d3357d4b6e2639414b5474deba4a5599f8b1cc4d15e66a9585f97d2d6355d4eca1a48c518a68852922bd4f52ddf97c9fa62a092d8c9d446a7aa118a68a6a9598e5eb34c3af64f67eaedf6c3c51315e91abe94931d3f4ad321429dca48f2833731cff568af294ff44d822856d2b5314652b6a8c594747ec6b9cfcd494266d24a0942d4afb5d2c6a3cd4b1caec3bb)))))))))
(br 106
(br 171 (k 5 9 0x292b34ac5f99b1717e7fb6c7f9129e9595055a62a332d2da286928c9e43152b639b65997ac1) (br 181 (k 6 11 0x15b1226095a3e9436d2daadcf49aa471309bab54658d7328ce650851a6c9e9639aa16875993589cc44fe6e89d046d87156d665ea263365719) (br 191 (k 7 13 0x5998b4904392e58946b331ccda4a84ad2565e98f1925a5e8fa146bf448bf4785eadaaea5b31598bb23d2b8c89b21cff0a36d98ecd5685f8f251db65f52d8a1464b982b30735f8d643a965892e3fa7ca931d4361) (br 196 (k 5 9 0x2ed2b28244c17e9266afc9eacec28916359692b6ab62eec295c6450454b36c2ad) (br 201 (k 6 14 0x18b494ac2ccc7a4a84ad257190fac694262859a240e32d504669b8bed4b1446a84629438d4f8a13341c4bd9fa2e96e355a45e5761) (br 81 (k 5 8 0x2849b6109b2cec226ccd244c950d242b4a1b0cdc4895b13) (br 71 (k 4 8 0x9a735fa7ca945c1cceabea764baccc7) (k 7 15 0x50a821d4911acd49423aa7d2bb0d242cd2b4cca6a6abe9ff63b0db456c4c14229d8d234cca096260ace92ada6e2536324d83b68629125f9663a8671fc9731d42db92d58d370ef52c6a7c2a5423f98e0e99aad352be97e3a99abb15f4de6a8bcaec3a7))))))))
(br 171 (br 96 (k 7 15 0xd1ceebaa6a2f3d18a528aeb45554f4c75e93b6d93d8bd0418e9ba8a954f4b5599ae2f4b5688d15285997da962852b1c52c5cd12cd434917a64961aca6e2f4d1575fe2f4ad2853d57683310ad6397a68a5719) (k 3 5 0x15d4b51956563)) (br 181 (k 6 12 0xbe98f0b5e9fe8bacb3113f36d4a628554657b4118a569435916f3fe7ab68639b69a99a5eab6c2aa82b6e23a962d118abd31c1b73768ac2a7cfc9bd76822f4b33047fb455d514732ba8f4ae334d) (br 96 (br 191 (k 6 11 0xbd214a5234c525aad252acdb418b29d4d745994a8c97e45d8b7d13246a844ae322c4a2d654b4784956458d5da4e0d4b948d17f868942c1a8c2697ac32cd8e36d8352e6f4d) (br 196 (k 6 10 0x2fcb14f45897ec8a7b4927b712aab1d044ae929e9915755b59292b6a6eaaa97290bd5f67a146bd689138c8c9b454a465596a55b61) (k 8 15 0x2b5194a49ac72acff2daa4d85130d12b75223542be84ee92bd292c7344a3a768ccacb1c5e9a8f12a5eaba4dcab14ac73fe925545ed26821a3495557d9489eb23491435d8c8bd0cca517a6b97f7d286c2a30915e94a5058a282752855a5d8388bf176b93744eaa9586898a56b6c952fd3d1664ed5a509a26ba8c6da7e8b98e9594c5b555948ad2ccc36395615ac77f9ec6898e959638ba3e9ba72521ed7a352beb6d3d52e9a6a4a15f51e2b49529ba95f468ac25aa85479d0b2cb54a5a91a5c6fa226d14657a164d145ca1568bd6baaa95895114bd0db2fcb15592b63a6f491b658b069ba9741192aaca4554d7a4a7e95c669b93))) (k 6 12 0x2e268b036f0bd336b3612c28cd146d97a9a959b0922509a2ff0a1336b228d239f923dca5ac74dc2acce3fc8f2686ddc55d1b73f9bd0457535b0ada574a18caab29)))))))
(br 107
(br 131
(k 8 15 0x4cd414f5174ac98a3285a9a8ba82504a0b4499af4a6c0d17b7a3c8cab2a6a82177334c57b4509ea569cd1ee25dd3164aca2928bdecc522e62db6b212a68db4c527f19a69192b4c5a0c6c232b114699a36c950496a37675755221662cccc35e91b68bfca48b5989a25084aaba1c49154db4d156840edaad4d97a10661cfc9fa2e68976a3058983494aac26897a1836d3455b031638195b9fa2f6faf8499073316795abea7a2ebb0bd99ab76f858a9574d1149588c35faf63208da7d1a619925e936bf2369da668713e578de614b24da558b29)
(br 96 (k 6 12 0xa6a772b29a9dc0c4c54b8ba56142a5ac3294c5574e51b5f15a958a54a5a2237134f57b19232988954a5379596744cbf6894b2ee2f0b11b1ccffa690209368a9517a085f8f2898a14aa34aea0652c5) (br 141 (br 98 (k 7 14 0x4694a5ed84509a25dcff4fe834d256819a33929aa0992074d15048b5ea1421502288c94a5422f4a56892451e922f90642a265309f408825292a28a82688a55089ecd4bd142c92350a5d1fe45cff4299c4697a64857a3494a04c92f4f67112b346662bc9f2a49b3464681a26ad) (br 140 (k 6 11 0x324cf2ec5fa264f4b12fd13429132c4e233896d1d334ad1ebd17a95a064d4bf40caf345463454d40d2b2ae35cd4ff47b34a392b40f2240d33b6858c0ca353a26ad) (br 154 (k 8 15 0x334b505ae159da4a24b08cd508cda0cf4508bdba8bdcecc46519a26d7ad12521688f2488b20cc316a7b2e82ea85292c4d1a6a541a3751a3895854daba2e9fa6e67047b354216a7b2c52a0f70326f6320d13988bd33539689c4a4a7a9893e68840923492854133b313452a2553129ad152a8c286c2d093d23444d163aaf6621a2248eabda0a72850d1adab2bca8219b5944ec295a6e25513143419e85fa7a668ae57a8c5054bba8db0344e62ad) (k 7 15 0x5ea24851c49e90a95252d128ea6a2e09f9ba73032f4b0ab73f45e821239ecfd174aeb2344bf5350327c7f8ff4da3e922f549292c938842ac4c914ea52b4fe565032f5614ad175251b7b0e24a95ab2a622c4a5a5717ac9fe1425692a8da688d0cf549a24dab6536d)))) (br 86 (br 171 (k 4 6 0x7fc6559137959622c53568a0739) (k 7 15 0x51aacff514589a2aaca485d0428d4f19152688489636d554d1948d12b881cdd1e4a5562e3352064fa952926a19606c9a291728294b46de14666a46a91ed35345ff390a93454691a2681dac2342a51b712dacecd652a09a212ed1588d15285ea6a55a8a7f9c45e93e81a9c4d652a5cde9b61)) (k 5 8 0x52a532d09b464bb529f43ea145a9428d156408c9a4a2e51561225179a855ac49aa05a2cd)))))
(br 97
(br 96 (k 6 10 0x29a5594694b44595a253941162a0d34a6ca4c94a9134ac57acca75ec64b527a8993d535795b464cc5292db7b4652a8d) (br 131 (k 7 13 0xb3254d114e4a942286362ce0608546a9d7668d7c4a9535367a68dec52841244814a96668db424541448912c5414f52a256bb2527fdb66257d972a4b350a6c6d9465345d4a93b10295428db468ad92a7515e830953aa76912ed7a2f4c95353b66c648b92a5e9a295929818e64a52d47d2b4b82e8d63bd64672b2874f4cd5d895d854d4e4959755ec5) (br 81 (k 7 13 0x81992525134dc645fa24988c226d225da54648cd48a9c3b9028b95206a8fb24bb2452a5aa845e840932cd28522d10a1819b62848945c5490335135146369f95e4db1cdb132d16690a2251944c48b454b39) (br 71 (k 6 10 0x26cb52344a96a4f53122457ade2890aa1468854c4d18aaa10aa1d4fe42b444a9a3899a8bd2bca6a94a710a28a8632119af97eb7c0c2fb447f31d371b) (br 76 (br 166 (k 5 8 0x1a250a7a9b1a3395b431d035092a8d2925d8d12f636c5) (br 171 (k 5 7 0x26c852a48d2d4a0a6e64b14a4ab6314d1969635b6565056d9ba631b) (k 7 15 0xa56397681a6c850d12fca766aa48d2d44de7e81976c50755889b65cbfa09419e8bd2536d989122f63190a4a8feafd05292f5a22064aa354217b41244a117ad162c6cb8aca2a47f3155fa092baca62284d1314aad06736b0afd05654a4bd68a623291a57cb52f48d4494256445d2b40eb31b23646943292f58b61))) (k 7 14 0x2f4419223a94361324489434d0a91dcd131d9a2856a14ecd52ce45b4da204a52d4c59e8b1294fa314c72a4b5468832ed2b5e88d3aa1413ccd2fe563a906534a1315922347d2f50a4912a5f93650840a5450ad4bd2345eb150a53106488afcd4bd535479592b648a72345aa845eb1424ca95298a5eb450a5d0a13149b66864a849b9e90e2a4bd1dd7e40e26294b52f50a67))))))
(br 137
(br 141
(br 154 (k 7 14 0x2f495284c5344a32bc5898a579611c4d5b88bf29771bfa44a9a662fec6ac3534cd4baf85a91331585714f4b8d063e56d595c54bb394152d3d9bab462a925a8a9cc57931549af9315e54b4f4a5abe6ad266e316cec92a6344b0ca4abb38d18fce4948c3b168baf8fe224bd559462c43aabe94a54d1077c38735949ebd5f8a51ccab0e69c8fedba6d9e15b39224a4d958f47) (k 7 15 0x505195144d94e47e833151c64a8f292629cab2b2abe2a45eb249bd5682464c557d6d2be62af68e2be62849a3af56d4b65349064ca547a4d9c464c5a09929caca4e58356c3168298c7d875dd57a9a6e293195b4c54cd37a3947948a9a92a5ca5334dc64b1e9ba668fd1ecec71472f6e2464a9d7cc52737b28f49a09712b53915a5ed1e52d11419b8bf988506a6a4a975f0a167d1e5303))
(br 111
(br 156
(k 7 15 0x294c523e9bb6c62a32465a3670cf2fe1662d4c9da1668d246297e8f8a99fecd4b5a3351221069b9377b4ccb88b26891f53e6a8b56898ab65a23ead55d2d5f9462169aa2ca3588ad20d82c70ad4f549628d1526da8ca6ab3266a99355069eaba6f03)
(br 100 (k 7 13 0x54d450aba3e8b2155a5a88b2445699aa491a792d54e42c8d464a52e2b3b0a36a6aad5795747d7edb1194d55a2fd8abd13559d6f55e3298a822b653032ae14298ab4a52f6ea13645ab4a5338bf20d82c7) (br 86 (k 7 15 0x12d4ccb318abd2dab0a7b350b18ff619a899d861625b614db221aac699b856294f57d6155c66d8e7a57d0b26eab411533fcb54d93b3fd1f2d66a4ce17310ff31e6a4d676505555855799a471926e98a829a967103a2a5b3b5bcff2833748c4d51631cea50a774fbf82f69f7f5573a29e91dff2626b3b48d61c493b4dd5954d5548eeb29) (br 170 (k 5 10 0xb317a4c523aca8294a445994a5a9624b17aa0a525915e5a99c42cbd98a3275) (br 58 (k 4 4 0x5049aa173129e99a7719) (br 51 (k 4 5 0x122b32fcb19666dabcb5) (br 191 (k 4 7 0xaf36ca318a31acc4a58a61682b090b98a3291) (br 44 (k 5 9 0x354c10afb56824a541b0b4e525314a541c991958713632824c52357) (k 7 15 0xa714ec5284c12a645abc4a929628c650632b30c54657ab68da4651a6688c8a562af48d5b4cdb188c98abd2356d17a58b37a61f48caf48d26aa2b378a4d519182b199b414a76e232bd23498b3752294bd3344a53ba4abeacaa7752469bdaf3648d372ea68a33354c46aca71a91)))))))))
(br 106
(br 129 (k 6 12 0x14715a5f9934118a59d7530467d1d6554e32a0ce5370b1584b0d055a48861549b8a837564961625755fe8e5257f9b862a34ad9ccd426aadb09618ca9262a7329) (br 99 (br 150 (k 5 8 0x8ca629e8ab62ce44656226ca9104c548a8257662ad) (br 96 (k 4 10 0x1494688a2cabaa14f450c64b3122c5) (br 69 (k 6 11 0x19328c8f55c9baaf7f2168c946bfaaf470adbab24b883a36a929a95714d8f59d6f1355694a58bfc7faaf4f23f0e54d674d77b39) (br 204 (k 4 8 0xa3d84465294c55a3a97b41dd4506eac9) (k 7 15 0x1298cada9ea62ad26a8598b4715ac9131a4abaa98a7a8f355255d9993753ef64c6ae5ecae8b7934cc6b1522fcc9599cc4d55d56936629668315a5fb6c6295ac9aaf0e133b8b0a2cab4c5294bf2ac2538739af75319abda669ecd4a3d777a6713db88ad244c99aace2f6ad314a52fcab2635d1475af0e99cd4cfab))))) (k 6 13 0x23cb317a9aafc538ce6785755a5896abf29db62ba96d256615ab319da764d399a848ab429ccf2cf774755d7b331fc324b15393d5752d598a717e27a96b39a919244b0a628cab57aa3)))
(br 156
(br 96
(k 4 9 0x17156942408b568a930b31519)
(br 81 (k 6 9 0xb32fc64967351623352d2b68216aab2b5459aa52d1292b383e2b4cd2190b52535579355265ac718e5f96b03) (br 71 (k 5 10 0x10b234b540c8c95211945a5ac725caf6d8a3a9e96b1caf52e6a55d3722e06ad) (br 66 (k 4 7 0x6da06688a3cd5bd0a526e6aaba2d8ead) (br 61 (k 4 6 0x4a457a52db1fe57a973552503) (br 56 (k 6 11 0x314b50b6b1d92819292c503174da253712c8c940c81ac262aab295484c96233ca5a2252a2b036d2da6731458b456b0d6d1d866aad) (br 51 (k 6 12 0x17b61d2d6392e57ab4316e240b0a5c4b594b4422d8719239d5d8eb18ad57d4ca7a8e969479992eb193357cd54929e5f99f03) (br 171 (k 5 6 0x42c8d2d4a0992c50af6d8af4b58e294b168a06ad) (k 6 15 0xdb0db4d55ac740c689529a9b62cf2d26f7b09aa2d5a59d2c10b325fe8fa9e0fc7f5f82ead45e1c64d4f4dd4b56abd8e81dfc1fead5784d696ad2bc4363a076b)))))))))
(k 6 11 0x5692950a3468825a9157b442f68246a52acab44c48fa0ab250a96c30b28e5384c52d5eca55a52899d05235f52dabc642b499a0947a4a32c5)))))
(br 127
(br 154
(br 106 (br 94 (k 4 6 0xc511a5acf54910319147a994731) (br 166 (k 4 7 0x5f96a5d98f612445f96a2958ea1) (br 157 (k 4 6 0x5d4639b757524a4ce531) (k 7 15 0x5da8c934cc29cbf629762c59a045a1d5abb36cb1314cd548a4ccd7363862ccc9328c5a13627962bb314db2fcc71fdc44dec699836aa4ad284c53343154e4d96adb2fc99946c7b898c5699a5891e4d94262851ab4b5315b65f88dd4d734fd474cd8f5f)))) (br 111 (k 7 14 0x12dacd8458a47194c55a51c9127c9768af468ad45e92a2f6b2294bd9e88d2f5b6c51223a8b53168e2c4a52555956b344cd53ad971b6a92a3afec70914c52a2f49f5184aab49b58898ab49bac8b1285319eaec63a928c8cd2c4b5535a339) (k 8 15 0x4694a5798a9118a52a7c5ad1c5e96217b53515474f6321d6825154752e5220e6209368ac31917fb0a7ab6d669aad14268856d6d5feb3614a42fe33a13454117656cc6368509988b1ece649afcaf29e368f13db09225085d95e5893e2057e6397b19162b0a833d11a5893e2fca72557a52d24bfaaed9a3e9fabf318da8c6752d0db566c258db55a448ad2fcdb1b65f942cd2a691b1e32a48a52c485075284916698e58ab5a339)))
(br 104
(k 7 14 0x3349c93edf41c9915663ab4608db2c55a1fd1923c8cb7c5798b1b132bf6691b9ed046fa72839821419c93edf12aa099b0758df4304b53354a26ca958d945261637cc115a839339ba3e8dd058a304c736e334d0bf182db3eaba51469a6826db6b531c992374b2c55a36d4b2fc839326fa36816283ea9a56c6cc11066dc1d2b291165592e6d8831cd2324719578db2ad7e2bcbfaf8ab62855c6d36bd)
(br 109 (br 98 (k 5 8 0x4f49fd854927e9da97291635ce7ea9c6537276969831f1826a873c989f21c9325cc76faaf33) (br 95 (k 4 9 0x15324c39a72a4af6859533310b2a666c7216af) (br 83 (k 6 11 0x2b49f15e4651fc9ac647ee658cdf29506a9a66c90d5325075693f24d2d54c19339518b164d736fcecaf47e32cd04c4362eab546a9a6637d06bd) (k 7 15 0x1aa44b1c7d2c48d2acaf09f98a7264ad48c8a383af46a9929498232498a72949646a9361d1266d1aa9493364aa499af4e21c5290a961546a9ced1fbf91f4cc93ad8498bd1dd470b146a91529f2ac9b9b85ea8cdf25ccd14654e3e9fb1d06ad1525a9be639334dd1f21654cc498a3f194a55a95)))) (br 99 (k 8 15 0x28c51af4205462fa94356a66b119535466f84f4cd41936a914951b05aa48d3352a8454d234ce36a69829526651d675cd5f52d234ce3613ebfab62849ad5a9aba292c9a4699aa6d59c87b232a326254e3285a5582bf11f46d2a4ed3d4e4e24ecababf1b4191bc9838e8c83254419dd4f9f91fb993d2529da3ea7a7a9515d8ca0c59e32bda175b91846d579fa72a942e662468b2da53236b59ac2624d45dfc29a46951395053143a7a9192a9b08d5dd5d8cada83a9ab4ae89fc8caaa92a3cccaca9aa0d4e3620cbb2f4a56f93348c4cd0e35a0daa15abf25582c5) (br 94 (br 98 (k 5 10 0x2bc912a694889a482fa1d4b14a95488a241d02bb26cab) (k 7 15 0x1314f5295856754d4904ad9d3d56e7ea988f96b91a77670b14c6366fa0ea6cf458992cd53c6447c5154f238cdec27cbb8c912464896a88728d5aa914bb08df356628c8bbb3aa70b0a4aee36176b152c876aa0e46c4667ebda921bca7b3aed4641d5e55a6c4ce0e6a8205618c92a98a8cd5a491b4ccaf10a6a9cea6bf)) (k 8 13 0x1bead2bc2149946d2a51aec4d95a50a16b52320935890e9b5db542bcab5694ec111941d1b237294a8a4d848526c83a3695ac9199ea96c51766697e16b29388cd2acbf3d8952acb14291e236c528220cc258a55314c8a7294ab2c4b50c92d54ecd12abf518af2524caecb5192c53355a2ecaf4f4b5294b11624c95a50956cd14b499c88710eb508ca92c526c99ab50ebb1494393c5696acd0369c53d4d91eb10bb8c891568c950a8daaa9))))))
(br 102
(br 156
(br 104 (k 7 14 0x26f0b26ca90992295a465233a8a337d4a4ed23b296545d3bca95345d23595812a6d3cef1220ec0dc53153c26471b8ced5342d23beac418b71144da4489b0fac542d322b4993a88dd8d8153c31e3285ced634d16741ac2ada9e18b639b88cd8f02244992068a20e774105797e629225aa047114a750eab16f91b07435478b52948db0a41ac54615320d5657a36639d4a12455b35) (br 109 (k 7 15 0x26c63aa73b45d0b0b11b48d9f9be6395657823d62a929491514af2ad4e2e2a0994912688f5353538c645498e5aa2436836ac531246323886d2be16244710e2b12c86dc289959559505611416a8ca911c552505619aab45396a245415353256a0ec5) (br 139 (k 6 12 0x4d4606dad99525151b9aa84b2a8abeab23556518f59af8acd7f2e3557e5b53785cc4a7ab212654a8471b694553b025895f98cf44de16505529aab45053256a0ec5) (br 99 (br 98 (k 4 7 0x54a82a4a9a9913352906df26aad) (br 86 (k 4 7 0x13725791075852824caa46aa9a5296535) (br 95 (k 5 8 0x27685a46c91235094655b54a4d34277495854244cd541) (k 6 15 0x354a51562333f22caf51a362adbe4ca8428d3f06aaf46cdf2469950d25552473d276cbaa654e3285cc4a7a6228ca52655e10252a6d1b54a2457a56a6a829a9628f)))) (k 7 15 0x9d93b58dc565112d548c03f8d2a354c58a0e769ba46a76a8c555a373f145354dfbda32152d554d454dc2c4d5b0aaa81858df2046fd4caba3f459dcac29d625f9611343551aa91b54219236a84b1a48a9388a9448712a55a628a12a4713150335)))))
(br 131
(br 139 (k 4 6 0x13d3144a953af95285cc4548bb2fd1f4aebf49) (br 133 (k 5 8 0x12b2b4b4db12a9b97a0e651a6d376d9a3311a319) (br 166 (k 4 10 0xb692a4495a50ac29b57cc525b19) (br 169 (k 5 9 0x9d8e6a737c819be9b25cbf18a8cabc4d93b14e7e8192edb) (k 6 15 0x2dab7dc4d5595956057753c6aa6f3b27a46d6fa4a76af8adb6d64b69a361236c516db096352d3340e6ea29336a86d97ad59dcc44b5316aac28da8a27e68a8b3146ebf19)))))
(br 106
(br 86 (k 7 14 0xf335071624a7ac66b616458102cc0c44b1e6aa10c796a7a53e6b7126a96844cd595b0942a9133b892b48f22c09b48c8c72a46f8dedb8588cb6cc74ad539d8a38b836d3bb198ca3112238baa7a0c939acc44ec1ad89bb87ec79a8b096248a633542db60cb612169acc432a44a1548639533136d6423eafd8531548a78c95b5fd37112a79a830962ada9a53c64db41) (br 80 (k 7 15 0xb2528b15385fcd50b5596a8b1628145c49aa454956c718e9b94e3d0819592b294398c6459464d9323f90eab6396a6714e408258baab2c58e831268ba06262ab1315594b2b63a449f9368d839946c71dc81135a4adb0328285c5d7e5288123c8324c9b588398febfad68daa4b145d4ec9) (br 95 (k 5 9 0x12b5045c69248935b0a8285a24a097a8ba162ac9328e6b3120628ca76497b19) (k 8 15 0x2f4612c4ac902b0a469b504b88afa2e9adc5811045d95281a490329c2ed36bd2a68228248d64a753ec28926a9d8e6999260b59aa166323e8da167324d360e6a7a6c46cd50b418db26abd176638b8cd57a9b2a4639bf0b4492b2f49b5051718e44cd51e36c23db6b12ecbd31d4145c5ec2cfb310752946d4f46558a820f236ac6920daa92f4bb2354e29cbd2689320c439647531c22d4e63b24bb0b14d9763a8f6438f2bd17a53a34e2256b1256a717a81aecc7234fa0bb539be6d98e4baf463aa5124ac99a5664a9d1f19))))
(br 111
(br 140 (k 6 13 0x2c28da46ad2440e2ad246debeac24c5238d838ab49163ac40e2418caab488c74ac9520d425398a578a131d628d0afa28b12be36136ad116a311eb163b24345464b88d20c955596211a833254ebd) (k 8 15 0x17a40d54b126aa10ad508e24c902c509ad3499324ad508ad58cf42caa12ca950c91fd4258d34d1b6abe28f4d62a460c5b897a689634d2e268b3258dd448e241c542a6b266b4917354e568fa665658a2c451d6740962a14f4c514248d645096aad9a8509a256cd6462b6176111f4ed2d4d853e7ab0ab66a36cc74d4816295b2b69dd561741159324cf2575f2da3a94a345633b4d863a6d33a081d4b15598e2d636ad05a50b32bedd456922504912c4ea5297b619a83993f51d4699b1d45135baaae1731))
(br 141 (br 152 (k 6 10 0x4fd6354d4927e81aa7192ae4fc5d92264a8c8fba92b2ed63b084496b7716444a9419f0331c86c92c55b3516d5485f9a37516264ab66b17) (br 140 (k 6 13 0x644c913348eb6c1b234113da49a2818a351d1f57cbaa7a8f2b66a4d6822be47630a164ae2a0e049191f28c95abec777039af63a962711757558458ab66a1a258ac2b8cd53d47e9b6d) (br 160 (k 5 9 0x95284ad12a689574dd17bdd8cb0b13452c68fa675f1614f4adb1a8b3528eaa9225d95ac5) (br 176 (k 5 11 0x59458ca52c5424498b3526b81514afb126292b2ed3d314ad9ad644d4c52b6b323) (br 172 (k 6 15 0x13d1632d47d2b4db22c2ded791899eb0a2e2710e2910a5a6b8abaa852b3557ca68955c66b6d0b6ac66a54ab45b55fb892b4cf029e9625685fdecad91d544d70256b22c5) (k 6 13 0x29ab2db55f17a64aa4c51429696a588eac48bb2ea9aba9752ea1d0bfb8b42629a258e26c73548c9ab3b45)))))) (k 6 9 0x42c688dac50cf47d4aa08db58838a06b10914b52aa56392d47d1f190c75166a31d995bc8f3692b59))))))
(br 152
(br 87
(br 154 (k 5 8 0x4f9ec8324d5305d1c52a5a94adf0b34f992a325247a769b88314ea3051458ea4fa4e36ad) (k 7 15 0x254ad1931b16d8d96daba728393941e768d0ac9925eafb5f2be5ecfe36839bf295049497aa0a6c528b692717506369caa437d07999538d8df41e765d4db94c645e94aac9625f9331072b25255cfdbe52c294c9599638ba568f51423d2a5a97b291665187ca292b478ecae8fa9691a5a9ce0e32418ea2b6cbf28d92acab6730b))
(br 77
(br 141 (k 6 10 0x5ed7c6a8b52551abe86892a58d2c45d657a2db5952cb55691f9ecd4a9953b6a322b36d2f57dafade54e0f29) (br 156 (k 6 13 0x1b69ba56d532451ee236dab7d5944ee7e639a2a4a575f2066aa579705990655ced639fa0695d655313f4adaaa9c641b76d6a94abeaca1c483ac9930b) (br 131 (k 7 14 0x5252b0936acfd030a4b7c974fc8360dab3b0b324daab0d641aabf324cfb6d4c575aa206c92eccf5691a5e846db74a40f2f290a35ed042d4cf2cc83458e65192e4fc9f2f52b5d92b17edb6fc2c234bd1965239849cfd536a91f19) (k 8 15 0x16641a2c7325c2fd6641b1c13eb14f46b2985633aec4fc7f9ba924194ea306391eadac86a91ec92ccd131db607d6adb55d5f90b4665a214be89a9ea5ad52da4194e40d6d62e6ead18e9ba56eadf1769eab29a8a52ed625a847ab59210b5d9be6d947635bd87059d8cc751b0e670c76da969e8bb1fcdf588b331cbd51cfc5f6168cb26aca76a0cb5ab6b1b69e97e4d56a4b55d2568316395a976d29cb68a79aa831f306a5cddab611534d656a08b1504c9465359d9359b8588d66dcd4c1aa62f8735390629c8351ced4109fb6d4b9a95da0cddab57))))
(br 67 (k 7 11 0x46c4785d224a18dab4ac8b156b7d39058e6b3b22d5a31c3d2b542d50bdaea5a2f4b16f8b156a540b2ad254a146a82549071b654b551b8c824a7645ab4a10a720d5a4a9431b27e8193d8db7e6a17aacc1cd54e616a5) (br 62 (k 6 11 0xa35f9765396d5755a5ea345694e5d98e0b2ad46a94568a59caa4b888daf49594a8246cd527a4a9b7531ab3b52c64285aa20d5a41d2a2cca12b4c737d393554b0b) (br 57 (k 6 11 0x1072366d4b48c9528587137c954655960af4d501c57e51a85aa9b90626a344b46d2f53d689121749946cc14a91a2366d2333d12a58a35424654ea5) (br 52 (k 6 11 0x14ea51355294e891c42f60e37d4a4ca3646a549a88d4650b53f2641c4b99e3fb55399d90b4d4ea46cbb354c131d7753c639aa9c9833b48ab45ea520fe85a95be2d6362953d5b582d1) (br 47 (k 5 10 0x41cc146d2d0bf264b142dbe83af48d1335f962d5232858b14690b2f535689192347f53966a5) (br 42 (k 7 12 0x33cbf6a93229d62ad1194d49aced5a1aa64932715f935465a2bd10b5f5595e8bd1b56d9a96d9499295095031b892aad4695218e95b556554cceafa46d755c67b418c84aab463962d11bebd85824d6156dd57d2f4b0d653d04d20d5a53942d5206a9906518a3b1c6e6aa5) (br 37 (k 6 9 0x2c55a6897ebd0ad8d90b28b1946c6583a545097ed50c729d1a354df2ce6a2c46b1e48da544a94e59b6e3233cbb10c8324cb385952a5) (k 8 15 0x4b4ad2341d4aebd17ed511a5491b8c86db54df9aa16a517a6a8a942d4a410da9697a468bd234a156845ab42fca34695aa16a85094e8d11b3523ea38dba98db9ac64419124a9670b2a54a18ebd234ad354bea33a91d44aa849aa1620c89254b329f262cefa46cab31cea2347f50a973e4d4d50ba9695a4697a6ae9c639ab911aa890a74694754e3246e6a54a16a5c58dc284a52eab0d743455d52e349c9aa6d5f447a52559aabd858bf2951a5d49e92aa58c95952cb34f4bf2b29eb7e6b4f056af51a0c71655a4a94e8d528d54e55250483aeb29272838a96aa963214652aa6df2529bc1c6aafa52ce6164fc3554641a07751ab6b1ab579a852b7c4d50b48b5432a6e6a9193554b0714a56ce4833b))))))))))
(br 157
(br 87
(k 8 15 0x1230b58ea2c644f5812858ea2d65370c94f49fd3632afa1612b592058a9b88cc2c2547952b16824de9294b04a9ade479025594526ec3abe9fcad3348e92a0856a9a9ed14ab8c830632bd234a10db2b87647ab4c594b7c152a568a324cc95abe8bd143894e5728a8f5bc5390753135344db4aedaaaca55a2525fab54b3058b39153174994e502266d139a2e4e65696837ea73345d2b4b51e17ac9564aedf4a49a33318b3f9494b55e6f07)
(br 72
(k 7 14 0xc74dc8f18a4695adf2324491a508995358a56c1c3d90a838d62355a519633914e5597e3c946588bf2a54256b5460883de4b8ce46a95aa1684c16458a53539aa9a21aa6d18a6ad34bd14e83a3692137bcaaaa4b1496a6f0b2a6820a233a5aad25ac141e32a5)
(br 67 (k 7 15 0x31503083345412558e558a5d3e529bab48f0c79ca8c4f54920c5691aa12c66a2359255d416d8c940b542cd164b90651a070712a3198e254a781946df0c54f8b1648d50c75894268c6450a83595685194f334b5378389e95aa120448d8a85d0453d5f3466a8fa47496f93f0da2e8fa46b1a56b552d1196a96d63df453a93532aa2354db1959204d1c3d1672a5) (br 62 (k 7 15 0x3f88f1918e518a359c2c5694e5aa344ca7241d39a09a229d3960b149caa41199fa0651ac495a6e85a4694a32a120541102c56a85192ebd142b5314cf838ad31418ad531d4595d243154d95cdd2d163191aa62ca5be28c832c6729b) (br 57 (k 7 14 0x3247523433a5ab52820da5eac6326284d17e8d50b546aa8c9ba5296c1c6aa5aaa9a262ce44c92a2f264555a4b1582588b51aac5264628fe85b050750912688a12c4d1b49490fe54cf4c955682515634b495963571b63c962d528c96c1e321064796668912db142b128e72a5) (br 52 (k 6 12 0x4e46aa523167237cd54a53938dc45112a610c93160e6fa7341063a6ead528ca38aaa9e92ab11beaa8df8ca0e94b44aca72c1) (br 47 (k 6 10 0x2823889e9348d50962d50a781ae6264952d4c559b7c6fa0641c1c81863a673d36cb16a935314c95050b1d5be838a0982449a2db2c672a5) (br 42 (k 7 15 0x81b547f31c6a942671ec8c95a8f0a1204b16aa8c51dac60632a0d5c45906314bf81947071425892a649412c4b333d5a62b7c5698b3912a5eb44315072b5425554958855b150b609a22b4d1b4820e7aa4992aab14a942e8214258b54c125b078c860b6cb328c47afa6aac672a5) (br 37 (k 7 14 0x2b220b548c95a8f5156b2324f6b35714b1acbfb6ab2a2ce4459064ba0707068ab4b538a925166e53b7c8c88ca82a4b1d53514ab4de9a0f2a12c4892b455e7a6dc648cd05aa29cb3838db11250d6479166b16f8a09a260b6d5910653ac672a5) (k 8 15 0x2c4b5254c5204d12aa4497aa4a7a40a8217aad5256228c832c5435910250a8268822d8a50a34ad9cd1441c996292a1ac7920e955096d09546a84a718e55b1451c2d822b555194a11be6a94660d25626884da166295aa1204d1b4856aaa41992c52aaa4a5a9bc2ca9a08c92f45891e28aad51d34ad8adc888328cc7bf8a1306da148db28c9a5369253b5496c1e320c52ccc7409a260b6c56a8c3294268aaaa48a153ac672a50da5a97a3454156aaea68b1505aa5352d9c868962509828f272810c5a09422b56260b545189aa492ac70d530692b4cdd4a41))))))))))
(br 87 (br 172 (k 7 12 0xa118f6123c94a7e85a8220646df16156aaa07128652ad62a7b390bf92b29295235058ab68b3254ad85b0415aa4ca6da4d91785c1c46d0730539536b6286562f6c22beb3ab6aa254c51f55da48c526d9757e7b45) (br 177 (k 7 12 0x2165866a4b682df141556c29bd5c3057a6292b292525591f4d14a46a3262a7b390bf29a6fac36752e5247ab494a828c94b85c1c4e5235f4c94d491a57835f8a6afb2922e9bd04b0a9a9c9b354c9f56cd6ce4ad354de965856b55d4d1a3396da7b45) (br 182 (k 6 10 0x14d2c48bb24a2868d16733511b9aa9b19133b3b2246d4dc19073c91b5f54d4d52a4fd466d885936d11334aece5fab42b57ec52569f29) (br 187 (k 5 9 0x23285ad6abb0491a16df41c68ad2bc90baa955b088da5699d9cdb8c8df58507a4a7b45) (br 192 (k 6 10 0x8ca822fcb159e52df18a85a32c12ce58a7b392164da33070ad2f57d2479125291e0d7e4a53745cb0a7335b39614e54d6da7b45) (br 197 (k 6 11 0x4fd331234ce3285abec15ad5732ea09364ae16afb7d071914ada2bc95f42d69aaac26d495e44db8c89ac6d5737d5da4a7b45) (k 8 15 0x129525395d4bac655f3153d232465356fa0e4d8c14a5074a91a10263afc9541d4b6284591ebf52d672855a910ad41d8a2c54b858df4e66a548ad41e32a526e535919c862a6b39689354e6c2aa90720e95b448da0f55948c52347d576924ac999619aa836725699a72db8c8c94667b450c1cae16a2a722926db7d1b2b53d9a82738352e9f0b1926de5d894d65248d292ce6da7b458cea4466c24a5414d6722929bcd52b42d4148dbe2530b4660e55d6b58459d7abec6d0711b390330e24192a9b9d4a1328a5ce467c6d8e464a147ab53da2e7c505be285193054a5a8df628c715c8f568c58393318ab0ce43170b291915f9466dc65491928ccf68b95))))))) (k 7 14 0x1394dc2a6369bcd48fc5d0b166534bd68935135b3c653956a8c2669ad9e32a4a54585559189fb155f2a63e2a6663566a2574d18254902d55ad078c9174d6924645d18a60a346498e60ab672db11754e72a6a66859499aa834b25626a5ad349a902a1b084ca54bd216adaa9334d4bda4d64585392a6468c9a23554918aafd662f3d))))))))))
  · exact (br 140
(br 138
(br 102
(br 84
(br 86 (br 80 (k 4 5 0x224931ec498f689b3ccb) (br 152 (k 5 9 0x4ce7e63a8f714aca9a573b08fcfeeaa2d041fccf24c9a3086335) (br 48 (k 5 8 0x4d4cf31c33eb29ad8467ae3510cf31e7ea99b646e0633e6b41) (k 7 15 0x1234aca3a8b594b53515746e6693a56b08c7265799686933c932746d154314b66b7119e40e76afaa685a464fc6f47ccfdc9272a739d689cd1d23d09951887f18e4d0c52dacd4413551916a74396e328f24c8794e84ecfcea678a726cd733cc740c6394edb0a3353893f36d0331c6341)))) (br 101 (k 7 13 0x8faad3b2f4639b69a8b124c421975224cb1c693f4ccc746ee283047aad3ba392c28c8b31d1b419644b838912329579ed1e7e2fe83d1db62e2c8ac2a8d1d3b48d41a49d45b4499944594e329d4b8a768915735588651d682988ab50ce424c49aae7e2c49d13bceada71164a1a4899af53b2ae6ad7) (br 107 (k 7 15 0x13146c1b45d0e86a9eac4a0a6258af41d4bd4ee82d6afa4ecbd236b2c111ba0a622676131a64d25514c52d2924fea296a62145824dda810ae2649343a6551b5f498d0495d7d3b3fd0bce9334b53110e5599f3524e99cec9d99f233feda710a733cab24ea3588b14c59228d8259266939335055957cff48c19241a8d3358ceccf2acaf94e67b067e4b53b506064ee566519e9d83fa8c9326d925e956a1) (br 80 (k 5 13 0x1394ac95b1c1cc712354e4499e116a795af422d1b5383791e318f64593b4690e9aa9d4649936c9) (k 7 15 0x5925664ac4126c93067e17896324b76da560289d516b12f464a561ec4d4c93ac12ca9c2c4bd2acb73a8c12acc72c8ce4c43f916a731cb7649c425d625e8379ff1b27e8b09d609fc97097609954e182459391cd23524c132a9d46558655b98e83059638388f6830a33297a28ceab12dc9fa92acb04588c2609642e96e60ce52b53a2431cab339629599283883a573328d4e8f)))))
(br 96 (k 6 11 0x4b96250af48f146648a31dc592f5af031464694a5b97adb26626683164d72ec25d064595f3fd7753092a294799cac4e86f48d3250976a35ea9c99828e463ba774961606bf) (br 100 (k 7 14 0x1626d16d4528e9ca6b331361415da6d324793123d4a4e96e5886b1cc184891c4aa2eac444d62a320ca55084c91e419466d09a3896789937352e2cc9655ac7151116a126d7e23656a8551518bf2849b22d4a1123b90ebf1fd8e28cc75889d2b56e2c577030714d8588b292a8d5a4cc1b535448b2a3266162108c26d4d546ad538a8a24b126d8edb) (br 80 (k 7 13 0x8586e56cccb10cf6ba565f844c83518fe48c7f45cd4251139aa465956c0c4c845a247f275319c8cb1cd395596226691ac44ea9292aae5612c7332d391742e8c6b14195f1fe52dc48309d224b1156cfbb8cb1fcd55ac70a34cd4e4e9122748933ca8ad24e89d0c9123ca0c33cce3c9668e5ad1b18e24dfc29c92999ec53cc65606e98d5d4523698ccdaebd) (br 68 (k 7 15 0x515db1c98cacdb2944d91e5faf41febb1657aa718e7f82b90e8f9c461368b2ad2665d8368fedf31acf8a732cff3f0a732d5a6b9061319ccfcb2a4a6aa336623a63336d8a32ec148e289b5e060e6a723c9926cbb32d7a09766531368b29aab456a56a8a3d8eb1) (br 60 (k 5 11 0xad16e56a6626cdf2dccf8191e2749323dae65ac435c93b2c4e4fe9b58b6cbd) (br 56 (k 6 11 0x3fc6fb8b1d0318edb0cb558c732d7653d245d94ebd0da266db11e4b5af030dabd276d225ace8daad23d8e2f4c74b49d0086daae81d246d0b636af4c7a8836e74c2b1) (br 52 (k 6 13 0x1323e906958825e83113b694e5ae4fcc74d4bd6583140cc732aa21644ba066d4ac0c6073536d5ab106d89936ab56261) (k 7 15 0x17aa706d28ab43a9764c91e1c8bb18a725a4db2f5ae08324db60c58e31d326b52b1ca066d05d8c4fa52831504db355680ce64c74e482b11511c9946d97a28ca5274bd31c6d13240cc7a486d5e93a1d4a596da44e8db998da1b732638c448c36b7c26cd73fcfd336d913664cb63ce5625915a15a8b20db62742cab60614a36a6aad638a707f2946db8ab53261)))))))))
(br 111
(br 127
(br 154 (k 5 9 0xc5214b72f45b946539665ea845e9a2812ec26ca7568874f976b1) (br 109 (k 3 5 0x31c1855ac9344c1) (br 104 (k 5 10 0x13146e27711e441d6689a9249ac48727293dec27c9b24d623c90f3f0399673b51d1b4fe7367) (k 6 15 0xbb0a32ce765da16a3a36284b330692c70c52846720e92bd028d5f5995a43ac4815d91650992608ab946b1284c15e859ac4a321d8f3f))))
(br 137 (br 100 (k 5 11 0x15ac72149f2c4a329c5194e7314e5f16e539a463aae8da4e9b) (br 86 (br 77 (k 4 8 0x18e819624cd3d5746d27) (k 6 15 0x9d0fe518ba328ea4eac4689846893a71146689b67909d3ea62812245e88f57e6a1f606a11b681a645193a69)) (br 156 (k 5 12 0x9ad3d4d42d4158c9da16a0d6d1b1629da16a0ccc9ddbd230c72de76a0a4757) (br 58 (k 2 3 0x1035c4db) (k 6 15 0xa728cb721c9b246938a6966b123ca73148926463a86e21a24c9f4832248f286fe2c4a7438b12dcc72cd369f13e67))))) (k 7 14 0x344b1ae649cfcdb4ac2d6b35cd6328e8e163a397ca893525a6959a091f15a5596e1b47f275630313e63956c99cc5895b7309db689fa48a192871496ae63acc92a92a3146a79d827a71525a221ca3215433ba2a6c1a2c2a569922535284c92d23f946b12153731)))
(br 129
(br 137 (k 7 14 0x16264e645f9665bdd51b4b446ebe26747c7b0ebf9334b6eeb796f33ece26d5927ca354cab272b0a67475069eabaa453d6fa2af658666ab844932bf2c426ca55f962c92dcbd51a7494a9a928b75fc8d28f879cace27264a66a3a76ae26a99d3d57ba826d3e67d1d578da5ac709d4a4bd534aa51d29b68c958eb24e4c958d475294119f4758cfa4cd7b55daec1) (k 8 14 0x34535153412841fd514b57e6d9625b53d2343c9629b54826d7e58b1d3a2fc3fb44648fe56a4a41a6d4631d3328d8226c68962c7304fa0ce4ea5ac72a435a6d0f3b27a266b7324bd6d90e0e32d0c596a0d3d13641a74bd5883f89d64ac52512564ab44fabeb71924695a4494292afd464ac9e8d65897f571474a6daa492992ccc25a59bbb46c6925b087d22562a3608a091b592833d28c2dcfa44896a669fdb58b17b592674f3882799e7910c9d62d1b41a4ab10f25897e51b0576d7))
(br 96
(br 107 (k 7 13 0x16240a0c8b24d732768da7b330ca5f912a3252a4a7a8989a0c9a4cf4ba468b14eaa427c752ecf235a2658af4526664ba4e13b49518a39fb440fe31a469722cbf24e7e9996e1fe7d1948f09a2e91ac0a252527e8351b6ca292d2f44593ebf999626d94f2b) (br 127 (k 6 9 0x31d3f344db0db5f96e671b6292b32f4db519d436d8e5193b28d4a9f1425494abe93a31d3f29cb3a6b2414ea35995229d7abb) (k 7 15 0x51e664594793acca3acec728e9c96720d7f639f427e92bd0fe3a99e4f89f4e692bdb443264eb398edb1a25e83ea633927cc963d4c6d85958c2ca7cbb4ad8a1648d31502256c736cbb3e9064b49d5491e28cdb44c9fa629399c28ccf631466da0c96a9a67a7c6dcada231c3e87a2ea7ad15094ea5)))
(br 99
(br 137
(br 100 (k 5 8 0x56a9a308da42a2421c6956a7aa6952b1083439462fd363494a9d) (br 163 (k 6 10 0xb3a6bab2a6a4d5d27133509125356254b3e93e644e99e418aa1175336c9ccd55a2ae9960d3b4a4cf33e1cbf97e348bf4d94d7f99f1b) (br 156 (k 6 12 0x53d3315348d49abade4d69eb3e1c34541a7acf751624cd8729f5352451d9cb246a74589524d5a254d5b98cb44d54db399eb9a671b) (br 184 (br 65 (k 3 4 0x17b53c892369f) (br 51 (k 2 3 0x13b53d57) (k 7 15 0x190da40a6b690c449116611fe4da741fd36a923699a9e93a7cab899224a1ba952c395749e5a8d88499b2693aaec395749e5a8d8bccf99e4c902509a22c4a14f8f44f94255d1b5491b6892cccb0e55d2796a3659))) (k 5 11 0x25b674d44ed3151585b7af68d91b63d7bab935a7a4f7f)))))
(br 127 (k 7 14 0x32cb21faef1b5bd0b1b73f2fe9c99623665a169fa1d765f98c5d865cfd1fa9b267311f1331b588bd2c51f358314ad236a71b0e73b4fd0e2a71b4ed3fc99934fdb683065cec4195a99588ad42cc52ed0e55c7b5facc3144caed7e2b53b2f563232fe3da624e8c220ca8c9459d259210a890fa43a7542204a118552112cb2842f64a41ab562a3) (br 77 (k 6 13 0x8d93abf4f4db28c1cd2b2cc45c8d7e55e7a2a5b6274894948351cec2caa150444b24a99dd6428e35afc41a8e774f17e438d66d8bb51c9c4f4dba996633cdb4194731) (br 82 (k 7 15 0x11b19250afc5d1aca34f4db2fe478f665aaec9892b254713b39998db2fe4615a64ac433a5a4eafd3d598c92b4d133e40ac5473b2c254a822e2a1205910c2b12a5419dd6451a7a1629e97eb32733348c58a8e774f0e632d5b99896ac53d2dabf5985dcfcdb4d547310ad2ed462ed2b53566506664fe4727) (k 3 5 0x4ccb31b6ad2ed2b)))))
(br 107 (k 6 13 0x21d3d27ea30499464d8cb6d36a7a4eac426cad2ac9727562bd05e93ab116291a8d533510e2f5625fcac959331fd0e8b) (br 147 (k 6 15 0x32d572621e52532cb3544a31fd620a318d2559ac5022cd173f0a32c53d2767ec92b2a494a439461966d4f49d58aa44394652562c194954af52b) (k 7 15 0x2cca93246484b67e9b548a35e9692144d94627962a93266a2c4bf95cc427536a094e62898902c6aaf3d28c27d46c90da449029e87a4e8fa56ac458a2e7e10e9e9315193128c5b58cfd2331aa2c7c9fa468fd4d664f53128c54d0b96a9e8fa469fa62b15e8875d451505314f4a3166af93d6a47d4c57ab15366aff))))))))
(br 129
(br 102 (k 6 12 0x182568da528f69193b331331b52663841a46c75087b1e5ae22d7e23a92a852d35d821b4950da4a9d572cf136608f26b95a24a96d458d5caec9995a33d072966a5464a2b49b2e65ab1) (br 107 (k 5 8 0x96ac46299e4b4b6a833d5d867cb53558aa49ca8a96a8c9291a5e58f58e7a63da53263a45e5ac1) (br 137 (k 6 13 0x4eaeab32244eaeaa55dc61d7546d526fb3c5889ac7553692a62a49d31ca3a793d4a55b28e2f2d282a1a9eb4a7251d6f58d1b1398ecce7a94aaa92a5a5a5254b54a4cd474a572c1) (k 7 15 0x13a62aa4c92842c5764b90a5154659ca336d5228e8da564ae7f2d516b24b54f58d2560ae4b398314343b6639d7c6fb1e5f943afddc5a6bf6f998a8ad256e7333ab8b68fa2ecc1296b61529ca6acf2ecc13157333a7935838a35653da389b1723e9d454972cf919513041734f50e672d51e571d))))
(br 111
(br 159
(k 6 12 0x54cb46d1f4a2a729aa4a0a799aae51d64da99e58cc545968c14e4793eae44c5924c672a38c71525c97e63b268a96a5692b34668cd3a93d4b4cd288c65450e336e2ff)
(br 150
(k 5 9 0x13633cb15ca62d1266db1fe6686790ac54a4d15c963352a2a394f51e672b)
(br 141 (k 4 8 0x31d9b49172d10b9336b6b499e98cd52b) (br 162 (k 5 9 0x4397266ccc4e531474cd99a46db1392e4cd99d24898b93366735) (br 168 (k 4 8 0x26663a5692b349b033e57338e91aaaae4ff) (br 156 (br 170 (k 0 0 0x0) (br 154 (k 3 4 0x15b57cb3226cf) (br 149 (k 0 0 0x0) (k 5 15 0x44d4f6698a689367f9238ed24add9c9f2627facc48d5fa4acec70c19ea82db26365)))) (k 3 4 0x2625cb046d98ecd)))))))
(br 102 (br 150 (k 6 15 0x33e6ac709eaa2a71847f12e43a4c9d33d5a4d56e0ff3f4cd1b28d6233cb163aa48b91e45d2a6db048b9b69a962b9) (k 6 9 0xad3326651aaf4919ec70cf6389d4f4b15497213a4999ea9284b94acd42ac8f9573f33cb95498f45)) (k 6 9 0xa2a63351529c93b3f0daaba6696cac7f9726b99e2a53da493d9fa56c1067d154a33e2621d7157dfec7)))))
(br 142
(br 138
(br 104
(br 111
(br 81 (k 5 9 0x1f48726214a5bb26924d0fe4d9233716eafa169a90b4e9262dcff1316e4d8fe83) (k 8 15 0x1493244d949265113e9e43e93c264fa4d9ac2aeda1cc9340e92bf906baa1c3154a6096a49d3555849a06b512d4e5615054a48b15364d5511126292e9b2956625c9f16635a6ca55bb6c53d674ad31272989324b65264db49ee8ca7a0e9ee44be2daa51d9515b49929f29324e211b3f8ae35b26b7a3e7324c8d9270348c52ace92bf1452dece53e069a885a6a8dad49ae9446d995a89f28e449aa172d17e5bb26922c7b955d4527abea8b814b43c8a2c8a5b49b88b74d53d51460ac6cca5b49b08abb0a5e6ce55e92aeb155f1225693652adca499335a094f29aa4cdd1b2933b949495750b4d66313))
(br 99 (br 81 (k 6 12 0x308fa348e62a53743936488b753d3526cbf42e26659068904890f49264c94a64ea8a1610233afc8f20d369d) (br 137 (br 148 (k 3 4 0x1974713e4dadcc9) (k 7 15 0x6346fb6d9cada8b356153d2ce4e9822df87306d696aaea68bf33e374911b4b6929ae0446ca9b3a6a4e4a6cb4aee651ba4de44f54255efa2ea60a36a1c894d55e5a2372d644a1a4dc496a6a2a4b74d673610cb46c60e25525353946d8a4e579524a93256e5c4ab33e6b4116e8590baea6b31)) (k 7 13 0x40c3f8834d8e67f9413e9033587d27cf4559672979310c6722d2d5993734eabd9c1ecb3ad90b9bd2ccb9987f26e06870969834914a3ed6c3b17d6639810d3655adf490ec3597c7f56e062525f1366648c631cd96bf))) (br 129 (k 7 14 0x24c4e6ae48a66b0a2294b1455e922de52715445b9064d94a488b735c7f33e260de6791eb34396f23db6a92b6898478bea797eafa6c9e9b6a90feb7a49234b45bce6c22dca5a2e9da569b1b6a99489b2a622b506b5f906478bf544ab2b44db24833f95224c3b2967f1bd6ea3) (br 84 (k 7 10 0xd7a5a6693a1c32e6693ada56b6c1d91265a8c7f93e519574c666525454e5318db3a4e59d4c55b130ea3894a544a349c4dc6cba26c2556cf49e89e418b76d93346e261ae891fd4636dfe106db0e31328d4ac1) (k 8 15 0x9f294b72cca082dd42bea837116f679c85fd050b4c5324b6533304f94abf2ad8a2fcaba88a12aca55bc6c5b9669e9336da5ca093d52c7f17ea5a4545a49322fcdb94c9c858cb399264c5494d62626d6644c88c2c711679c99253652b71619ccd66627298aa33d645831514f9fe26d7f670e649d2c57e92aea6226e53138d933266870fe2f9fedb4b86d90e24c59926891257e5ccb358d239e88fb6d914f69a2fd4b8dd246db2427d6f4ddb645d715fa372993ad43e8d26b94a0aa2fc790b51f3ea24949a40fa8989906912956ea881bd42c8afa7d29489a4616122348f244d24a4a64a4ea4296939954448ca64e26c4dcfea886bd24c94a64e35d6e3b14d55d1ba49354e6c2217494d66226e53130fa42d0e52b2d6aa3)))))
(br 96
(br 98 (k 6 13 0x161166549e463a9254a2ea11522fe932d1134f58e31d66157490e479514a95644894b396d8db244a535e2f410bf44c7936d224cd456b85d1e4fb290515067a0b3392257e2adb711) (br 152 (k 7 14 0x2fcb32926da2e6489133543852922870a410c736e1636d6e2f55da88d489cf495db42af4945e824ad17509664d0b52855d6153d85ada22666a8552591572d491958b6d5cb52ce928b9c42cd6a217494acbd45d4231c4936e82388fe7d) (br 158 (k 7 15 0x2a50b103a485ba6e4ed0539256a154959324b5409335e850aa50b49cb2d70a72fe8245cdb6481a489a4aa51740cbd50b34a520631cb79c8fe2f631f12ac8f2b7a086d85bb1d6749939f433682528fa71) (br 182 (k 4 7 0x5196a44d8e818a31e55252e5749) (br 62 (k 5 9 0x94a7229c63acc790b3a58f6a1a4adc710a1948c7206730b01e54663d05665a88bd248bca54327) (k 7 15 0x2fe826496a60494d85434905190b8999aa1256a71feb3a48d403a2296a892a592a8a22410bf14e5fbfc50b34ab8fe2fd461fc54916a350b5ca5a49349c9374ecac966a917e59c9c1fc5b42dae5999a489e42916e59a16c90565528ba8dae4892766a869385050b0b49859414b4da8a33370aa15485049a59d258593964284a52d42ff3b411275ee822da8a4da48d72465271))))))
(br 148
(k 7 12 0x33ac28caa099d576a22d662892b45255d48a82c505d98e5ad85510db5acc55a35cb54c5121615aa0e89a49032ed8aa918e44c8728c2dabca637546e2651b1d522db6146d514c44c6261d2f4b0af298ab56aa1)
(br 100
(br 98 (k 6 10 0x81ab25253d56471c095746c9120739a893545e8210e5fcd50388aec89a76276a6a9ca0a94ad6d9115665644606df) (br 80 (k 5 11 0xa34aca714951aa415a669225bcc549448a92dd3a3fb1c146bf294b72ce9303) (br 86 (k 5 7 0x5445e6a36d2db111bf410c71bf3b9a9b695a2f31) (br 152 (k 5 9 0x5ac6d331528b8b39aaecdf0bb2d62e6d93e2d58e1b4b55989dcacc72cd6e89) (br 136 (k 3 5 0x31cb3a4d7c5469287) (br 160 (k 4 7 0xc737c40cb35d99a6f98f49) (k 7 15 0x17e5b9ae5396a5990331c8b46c4f94e658d45f96f85206639358d99429ccb32f05222d4819be5a8b51aa44e231c5faecdf4f49d16ecd2d4275766da061289d638f22756a511ae668f22116a5b966ae8c45da066f96a7119628ccb29cb5ce8a332ca732a46a349)))))))
(br 80 (k 6 10 0x13901da4aa429c755192e99acc22e968da672b26e21d064d531575495195122c9d59a46c726a4d96e2cc8321d8e21d5248d47031495a95a25d33206564cca348d8e5fd5b52606cd) (br 68 (k 6 8 0x63a063ead49d206ad10e6db149e969a4aba958ad315494f58e18e6dcf46d0514392236ab56a176d72ccad31606a9) (br 62 (k 0 0 0x0) (br 98 (k 4 8 0x5b97ea4a46c740cbb18e5067a6da06a9) (br 164 (k 1 1 0xa9) (k 6 15 0x1b6a94d4638b2aca722bab8b6ab69416e72a1b72bccab3612dba909ba3e63b6d034ad35b0e74506c2d4e155226a31db6a91a53998ab42629c879c4aa221c4a2eab2b52b2c2d055b3d))))))))))
(br 129
(br 103 (br 98 (k 5 10 0x9327d4a4b963275425c956c131ca5a7a29491978931cc9531cab2ce26a9) (br 84 (br 158 (k 3 5 0x59a1ca5334d7) (br 170 (k 3 5 0x2e49135d132a287) (k 6 15 0xa2a73a127551439ae66ab4891ae4893a952a229643a5f511234bea29ae86dac689a30f2d54512b916d5c95a4a913851439cac2b6b44b4a8a50d674e52fa8adf49))) (k 6 11 0x24b334f55b0b5508ad2fda258c8dac7435c9fc306876d1a29ea4ab69546099a638fe2ad442fcad2e59a6f86d5a9a2710a11f4955253d3c8b216aa8a85129c866d444d2257335))) (br 98 (k 6 12 0x25e64aecdf2fcc72a2b4a72a2a5a525394e8db54dc4638a5555825488913ad2b2250aaac141cc62a569304a35f2a22a8c22262eaa4b9a2a721b6a9428b1a8451555822565a750b3549764e982ab) (k 7 15 0x56d070eb23246558b34395f60c5297e872ad3a4d4d61729cadc68972a950cea56d6913b233f85cd8441a849516e38952d14f52527a92a75133332ac1abe4f55f2ad3b47246958a7c1c53c7f692babdad7233065e3059a586ea496b257d0748d4fad8a2ab7234bede182a1a56c2ae448d736128b25998569732f5d4cd19a56d7caba38a492a3892f56aa67abb)))
(br 141 (k 7 15 0x4bd775b274c50c5c29374725f5116aa2cf462a864c4c5998a4af24baecb530444af65ab3ea25467b2b28ea8a7a4dd51267474f6569f2669ea624bd77077d197e4593f5b28747287334f57613ebb5a867aa4ad1794aae53166cd4267690a92ae669ea95233058a157475453d3257627b2315da3c4d3367b1c2ac9d6095fa38294d7548ab2fc97a1b059e272a4a56c12a58a0a3a6e2699b3d8ed1) (br 111 (br 150 (k 6 10 0xb94c42dd0b5c8a919ec16290b98cac4ad735d043aa6aabcac298b1c545075c98b352665b98a85a8ed1) (br 162 (k 4 6 0x5846093ad14f5250c5c2972a4a7b39) (br 165 (k 5 8 0x494c5344449933d58492ac36919ab4abb312926da6ab49a25266339) (k 7 15 0x1314f46d9924c53dbab043054f62a4b6916da0a6a4c56da7af24ed745c98ecd0c14498a1366296acf2bbbd2933148da226d3e1a25ca6cc55982dd0bc2a46d14c4653158e4cd3d2e443b15b618acf5a66b390b90b99598f6d58460993254f66751)))) (k 4 8 0x12b36d071835c5525d99e5cd849598f31)))))
(br 138
(br 104
(br 129
(k 8 15 0x15717cdf57c6fd0491d245897f2b4f4a48b12bf5b256afd26764ee822fe22a516fa4a82af8a95ec9da22c552d3c2fd3f2c29e9fd3626d6e09b3f91e49ac4ad13645a9e2f91eb53244192624d62b733d5214ac5142b70baa9608bf20c26d6257d6a24d7e7f1624995a324b120cfea91121d84d3fadd46d727237cb75844e95a9eaa55f99a5a266df33c516a6a5a669dd7c99a8a9ddbcb79534ed496f949afcdc28d45afade3799f479485f8de6098e6fadc9b29ea94b68313)
(br 111
(br 137 (br 156 (k 6 11 0x15a5e69a96a7a4a52354f2eb725291db48f985a0a764b652c52a69da665ed715169e53f1e56ca296b4fc3862aeb4f4ed2346efe534ad4b63e4ed4d7fcd44da66ab8c14ce9f0b) (k 7 15 0xa56044fa64792444cb22ad0a556a7ac91539aa8a9194d99a825fcc99d93bb794d5064e2f3535366e12d9aaa64d52daedfe9f2925a998c1a6856a44a551683611414de520da5ea451249d0b4c8ad5f53d64cc45199e4d9874c451a6267d8d223052d0fe58666b799f6325ab283f9ec91e6565b1e353e2369d6354d4f59349)) (br 127 (k 6 10 0x1494e4598e64d926b117a589ac4f8c9272b327e7a7926f6710649936b3a1c4c53520d3e4b93749d36db) (br 147 (k 7 15 0xa4a8c9309ea62a4d1d1f5996d51531499469b0b324d365f0b328d366913e1626297e4f957631624fdccb328d367304fa6e927d3224ac9f0da5ab26925752d2b53d98a944d93e4cd232675b13a5e9c57e4cd233597f6cc47324f22fd0e14a9d1846b2254691) (k 7 14 0x4e54944488cf499a3e95a1ca30e2a7a7a4ad4fb6a5247e72a085bb249fa48b336c3f99f539b8c92b5462dd5f42c5f2ceb88be95db4274894f86d64d24afd054a50439a6e31a6ca348cec5b8498fedb4d8d631cbd438b70be14a6d624acc925a3ea6d7e4e47d20c8726b5b9e86d2f4ad27c44926a321c2f8fa5eafd2331))))
(br 99
(br 137 (br 156 (k 7 15 0x25254dec4889d28d363fdb4aba36b894d4dd1b4a523bcb0abda7a4b6a6a4b1423e3f646eac39418d923968a960a52b728e1fede2b53d4cd237f9474b57e67c2c4a51b5691ba6852e365b70f917153a52d1b47e5b35) (k 7 11 0x2a493afa990a9b8a8f3d152cce4424545b8de493a6ac916ea39922ba9adfd473269a5fc6926d2728ebf33e37290a94c89adfd7151e536125a1327d4b53ed48a92649bca55a2fb7522cc14d68e4f5933125a4ea9a3e96d08254cb5222db1b31285a4f99236c4ac2b5ecd654c68e21654a759349)) (br 127 (k 6 12 0x64a8e9c8ad262c94e50e2b4d73d0c92b56656e66918d61c49f398b34e5232b49f658a927506b10c639a4656e664e4c959afca499651cc94e4e62734956e674b) (k 7 15 0x27a870fe9aafca310e1cd7f23d5355c6348d7e1ccd651891d6d2b175535929c92295d2464a734152cec5f9465ad3557c5b937395a54124651d45299dd3c10f394acc92b6165496e3f94917c4de968720ca32fd3628c3ea5abf48cc432e7a13ea395a2b4a5245929d14a4c92264a2421c7364ac5460b13150e52ab4a4cac43936c9598648ad52dd59924494a74c19988dab6b0afcad2a33d2c64727)))
(br 84
(br 96 (k 6 12 0x146d71456ba4e146d750afaa0cf498cb4156269d0418e247b6c4133e5a2ac2ace247b6d3a1c4ba1327f23d46a513aff) (br 86 (k 4 7 0x26cb732c43a4c611366b9d4cf) (k 8 15 0x2c49b1a4412273951489d2458a373120f29069105ae93848daf494454a28cb135cdb9892289cb49ca8a948a4a22a549d132465b8d26222258cc65b7d26258ada227475ad234ed651079dcc53513648d4498a3683ca5112e89b2951336d7435cd20d7269a69235d47a285d2254a295459c8a5516221a4cf2c46da66751ae6dd6d1332e6209a50ab644a2665cc42095746d5b44ccb9885da4931dea2269068508d7ad99689cc41d536508b2308e3450e2a50e931525394465b3d)))
(br 81 (k 7 13 0x4e8fad703ea24a124daeb71391a4993fa9444d1241a455108924c9d292816b8d72653e2654a13b1348c9c122bf89891939392654b0b19210267252a4a729f2b4fa4d531524c9208d21314a5923393f2742d0e27d2717e4fadd4a2266713a3f91ec92b53627c3b09a891369d15144531ad951b3ac2445919e8c91a421d36a59519a936922953111e998ee6e7f2feb7abe1fc9d5fc4daeb5) (br 90 (br 147 (k 7 14 0x13d2456d1228927a8989b1a545182a595834cac7a26c692267d21d453a93f47d57126bf21d4b2c6a5c4d22216c99cd3348d136b8b1246a3afe4796e7912655c6d3f490d2a292213a9fabb4d46e92c925658d514b51bb488b99c8b4fd1b6495d42e933129e9b8c8a44c1a484fb6c871223ea62bf292e4c4c072b49f69a96ada34e444fac6c212698afcb12de5f9494fc4e3729) (br 75 (k 4 7 0x225ae7f9c4949127f0ff18db659a6c529feb7) (br 141 (k 6 12 0x2c6a2d252b4f4e691a66d717e9ecc4444f25897eff26658cd73266a324b6aa65b693475fd775bc4fadf67949492cf339c84f993354a66313) (br 153 (k 7 15 0x4e55789a626b9fe7f292889c4899fe6bc2c899ae5288b24dfeb70bf44e16388ab3f8a55b90c524a3d85314e5578985ba2cab6b9394c5fe4f0fe59996444e2858a55b96c9895f27335898bf2dcab6b9fe6713b32cff196c9a73139a8ab23c9332e1673) (k 5 10 0x26c8728a98afccf2accb1ff5324c7f9ae4f66226c6792665966a52c6ff35cb0a929cc4e968b))))) (k 7 11 0x2dccf28a42e62132a5938b76b9fedb1fe6b9e42665f9387d274e246c4cc9dfe2848da4e9f6b87f4e4291649952afc16f1b2743fa36a0a94976ba769892b27c52e92d72664f3d13942c33a17a71af9321757998a52ad6e05d4b56f33157573f87fa52c507f17d3e5594ab78d8a0a46a39af4913e994c4bd8b764e66a2ca64f13)))))))
(br 136
(br 127
(br 193 (k 6 10 0xbb3349992e519be1d68e8facc2931f2b67254d5d51e6296898a736d18b4999a16c714949666839634ccdf9ba3edb) (br 175 (k 7 14 0x9e9625ba249a8eab39925bab4a131462d24c127aada364f4b19a96ea4b3442d3fa9906494835192599b1c569922c4c92fca75d91f4cd8e325826facc4f6669c93f5d4df30662a48d7928b6ac262a4b335261683a962d4c137e6e31e3edb) (br 184 (br 58 (k 5 10 0x31d495494260db412ead6da4aa4933639670b0cd63966b714351) (br 40 (k 6 13 0xbb5ed52a898a6f98266cfc549426f99b35053aa4915693d1f49eaba96a6b314956a5f98a6f982db15a4eaba9699ac7) (k 7 15 0x66aa454cd46697ec71be3249f5197eb31739fac65255b496663066e8fb6c2b46d548a9b0a4a262a493a6295aa93257642c99a7d891ad8e146a498ea9669be870a99a98e2fd661a4936d85d99aa936c5492e50acc47ea659a66c74386c3158e5993d5b4568ca5acc54931552608b4669536385397e62ccc8323f7358db62fd661926299aa937c99946c715250acd0e3f))) (k 7 15 0xb50c52b57628d4966aa42a4c94956a6fb6cc70a93257663acc51982584c5524cd30567575522ecc137d6619b4925b675758e37cb68ad22552a89d5b6334c7292b32a2db29263ddd7d50436cc72cf6685afaaca1c7e17b5498aa8cfc5190699b1c4dd4641ac699b6ca22db31494a118aa8d045492285e257d18f77564c795))))
(br 102
(br 146
(k 6 11 0x1592d263ab2910914c67e5b93acc945a8d24b498eac95f54692a129281a2e6db046da2e284ad31256c5cdba284893a569437133259b6a62c9)
(br 86
(br 176 (k 6 15 0x4d4db5a5591b69991f23c7fc187521d2bca87928451099e25355667ebfa9e47ad595b889b35d4faf8a726d9ea926ab1) (br 152 (br 100 (k 4 7 0x17154cfc63cac9fb6d3514717) (k 5 15 0x1425bce42b35f9f98e57e6a95809eb54e4eb3f24c6f23c7fb887fc18a354e2e67aa4b1)) (br 188 (k 5 9 0x4e52d038b26db350746d0839c8f2815649aa72a8ab291) (br 194 (k 5 9 0x18916332e6b695948b9b7395455905928552588750a9184ea594d4a11e5933d) (br 200 (k 5 9 0x1595154f5494f64dc53560423c7f33d524e53d565624d5936d) (br 206 (k 4 6 0x5a54548d3307154cb45c5533d) (k 7 15 0xb8a9eacaa4ac96535204b11b10a55240922648a2a6b69565a53247d38db4146d2dcb02cc992a2ab29cf344f54154962505929cf04b8ab25a463a2f39566daa1142649044e6da64ad2151b49936d388a92c6b266569117b6ce55950ed4b4aa2ac8a19c814e6f23c5267aa65a0b538aa44112d5655259284b116aa0cd67ba9)))))))
(br 62 (k 5 7 0xc108b32d62794e45262e0c7498190252559206c2a10595a5358b9b731) (br 80 (br 176 (k 5 8 0x256795c4bccd4959645aa045192b14ed75aaa45b54534ae2bc861ac89d33d52c7) (k 7 15 0xd731d1726f2b29ea298e8bce49598ec905aaa6c63ccd4b7a0e0cf8198e8b9ad075be9e57d5130b35a291740d0720699dbec62de838fea92575facd244d49b2349342e9e40c81b194947eb379152ac8a964a7245c45eae489462c58e33e67a30c651a2e6599e31c775594e609ac99dbe936d0b264857d933f54832edaa9a4855aa66a2a50226e999067f2c4cf63939234c914e3099ea965cb1cd62f31)) (k 6 14 0x93492041ec932dd4e4193352d1e0e6b54d97160d176592b63aa422c7f36d17539be5d96e638c74191e6b97ec9)))))
(br 107 (br 93 (k 5 11 0xb12fd3d09cac55aa4a7a4498b0330448a2c46a5a53e7a06f4596f3d27f59569493898aa9) (br 96 (br 62 (k 3 4 0x62c0c4bb6d17) (k 6 15 0x42c146cba85522a6daa896e85a4a0837d524a15058a224c5168c545c7b3d1126294242a3498a4b2d)) (k 6 12 0x2dcb133c4f99e58b1427d5f5b97ea318a971465fab22b2a9152892c47d9e95922e54a6b3d5e54226b3f60d1b27e9baae8da8c9fcce6216285a6a469f44d4c44d49a42cfaa11c6922c4a13264ab5))) (br 77 (k 6 15 0x5aa84812a429cb7458e6ab926599178d8ad0b58b93e59ac49eb257636cb32852e36d4602ead67a2d65a711b6ad2855214244a3450d746dab441adb3d4b58e1b67d5b44d1b4509633d4b5bf31) (k 7 15 0x17e64a7ac51e4812b264ab47d048b14693258e4b8f25aa84c12a4289528b99e224a12b52231cc137caa1626d97e91258df304a32da4695a50a46c627b3527b5f42e9e36c28523630892b4a14892c659674f34859afc50a44be24446a5a85c9428d1a54a84e62442259d2b522b512259aec8b9b659b04fa28d6d42c56942a90fe9aa16548a320c92ab46d4b522c737d0f31)))))
(br 100
(br 98
(k 6 11 0x274ad2cc5694152a7a5893d9f8912c44dab42449d5295abf09b246267fa9db6284b149c45a965616e58a44a581b7c43a8294949494794882768a91505395284f692a92cdfebb)
(br 86
(br 148 (k 5 9 0xa950962a8db45496b31151a6aea236c7989528996b27071b696ad7) (br 160 (k 6 11 0x13545c9ea4edb13566ab25284d99b1b5d53f2a662c716e10e6d9a99a1655d4d67adf40c334a56d69ac6863a068bb35454c5021be8128b512df0a31c9d49cb325) (k 8 15 0x4ddb45ab03911366b8a422ecd3fcb8a06d7b6de4890644559aa7466aa6daa11842850331eda44ac44d9ae3499a54d45bc9122256220440b35432513545a2e1369ca2d6a3fe363f8d744cff26c8ba6acd518218ce2aaeaa313353cb71bc8f66a2c9a9ff1b24c66a2e7f548c3da4ab92581092c0ef56b4e4b8a5644e6aaedd41fc921fcb1c0a733f26a8bc6cbaa7e8d8fea963820e7eaeb1c63cd46694a28d36938a33366a26d6adb1165acadbf3129e5654d2857921c5ab5eda35c879284d4715aa6cdf2764ed5231d4595a2e9ab344d54649b5e6351)))
(br 146
(br 56 (k 7 15 0x18e6d8b1304b740b345d09b4d05fa277162522276a08939f9835f16a539638949c63adc95a4f516695122e599e4c19e8938c75bb344fd223cb32509828d1825d8f25a9369b490c1b88b21365296250b1ca9b071766afb310a2dc5652276d53459468bb29) (br 80 (k 7 13 0x2354d2ab1c2344563a4411e9b24435946bf2c58e9d0bf294b163a562c4a581b7c31d034e835ca53fd7e9ea263146b0422c775f9414c4938ff49114858feb120d8e2fcd795826d7e63aa3418194a6094ecd) (br 44 (k 4 7 0x2c569664c119a24ad260cc52913b41) (br 38 (k 5 9 0x29266b0449ccd60a24610cd35e93510db66ab252d052908135d9b31) (k 8 15 0xa8a7aa6891544c146858aa29b29d9b490c1a4ab2a8a5214aa8b354da0de40bb1892459b051a2948131cdb66cc4122b4e448154529ae8c124e89a44692164da953a304a54688d98881a8cb729440c488a2c736c622ecb70a4398c48d2745d145029b1b6a766a241366bd259a334ba304a4a451a4e826cd766d24489824c9128d2770a2748a0b544a343d27502350c146a7a4e9be5a8c13362e16b1740a562d4c16d89d51444adacd35e06234c112744d3a9891a4c59a9ea248323d8e41)))))
(br 152
(br 80 (k 6 13 0x5743d12485294b30b35f94689b053d2264994ea92264f8d627a752247f639344f96654974df14e22e564acdf408b120d8e14645a9c9b31c43a4d52cd) (br 50 (k 6 14 0xb32ecc72fcd7116499765b98e4191e4ad176b97ecd1525d176669828d182a8b5a182a7335522366b3d0da0e6c19e8c71fca34f4c1468379031709b49d6a60b6c14c7f4d94a58b1d9a89) (br 44 (k 6 11 0x2ecdf31c8b08b539766391e6b97ecd0cd31eda26a344d6ae335579f8bbb19826f93337cc1839278dcf4063851359aae8cd2167a3358289) (br 38 (k 6 13 0x5495746d355a98e6f863cd481449833d05aa6cffa8ad2449839d1824689a9833d1ad762a246a6d8e6fdb46f98e6d0b528ca52dc3f926a94d94ecd) (br 68 (k 6 10 0x154c11491b646cd46a0b54d97f850eb341b46a0e89b40e742a24887576428b329d82244d73691b5d14a1d4714685a6088a428bb3d) (br 158 (k 5 8 0x66983716b42d4c74699b3511e5298e5b93f36c4d94b174acc12e90aa9) (k 6 15 0x2ca9b2fcbe99d54a929a8d4294ff5d9222ed526f8b36388b0aab28df31cbb0d4e69b20c8f22ed72fd9a2cc9f17e58aecdf1685396e5d97ecd37cc12edb417f6d5d875639822ec7524c9929d9a8d)))))))
(br 80 (br 164 (k 7 15 0x2cca68d65890660b1c7f1828b0ff45cd760a8c639469109121c831465f9069b63a74ae8ba4e9fe2747f63aa42a5aea289d8994b0311a1268d29cb1b68a7a698226a7a106c7227034eb7c5f9460a3c1ab68fafe2e1cca30feb120d8e5298222c7b28c935493b1339d90ea945d4ecd) (k 5 7 0xc114d55e2ecd2945497e959132958e2a4d744ca5609bf39)) (br 164 (br 102 (k 6 15 0xa898248a8cb71222ca944ad3581a2e4acdf2c4b7408b209ea7f7118b32b49c55109d5ba043d8ea916387f2049d28ca531db69b1824997e17e2f8ff035bb5c9d89aa768b8b89aac5b6a7) (k 7 13 0x19d1fe651272dc696093431ad7608c145d02a8a344888135c6da461ac9cff10b48a973a0412ae74a526a7431cb37f94a16ea8a16c12d5ae46d579387b144693069a35cda46863a06913046d234cb5d0812c56a1765fa053a302acb5d833d)) (k 3 5 0x19a89a044519b41)))))))
(br 96
(br 148 (k 8 15 0xb69f431d7e51a34bd29c33a32a4542246da5c5474e4916289f51d399295d988b757c7f17a6d94e91314a7a0d393ec4c19d429893e1f58a25a8918e0d5854c57a8ba844b5b68bb1523270e208b0317f2b45ca92f54217ab71fd891b70b49d6d3e90b5448989f5f946a1a48a917a9690b4b49d534bdce92757d0b3e89b490a12d51baeb5a5eb1b85293794488d22e6d9539f13e6d953330bf1e6568b9b654d158a22e6d87a92d745a91a50af662d7) (br 152 (k 8 15 0x19b2b1412d5122c932bd45c55d3328caba6651994a3d059a349fea914652a7a5262627295872a0aa51766a8411291264ff2949f4e5b625aae91a912daae95396dfc46a7c96a7b39638cd224991225298f0b4ee562962ebf1494ee5a46a2e5e872349335f56d2f5455493f2f5175f4ac97b5d4f49da565ea2f2d0bb5493e45d468d16251ad5122a446851b6d9a96a255d0b544c5d2b3288b9964a2a53d4ac52c5cbd50b5c52553a390b9c93e4b434a34bd5745197ebb27dfeb3) (br 164 (k 8 15 0x1133341fc5fa3565176da2a5654e913a688ba16a6b5c85c4e7a2a49945d9aa10ff3ea9e48a7662496c2ca989850aa51736d9a892169d9ad2753dafaa2b2c9435d1a4e8b114313a686ba867a44d4f96b148b8bfb1d171172f512388a392b5c8b98ea1176b39384e89a5289d4f97a38a4ad718ea129cb35b8acabed74ec565ae59c9cff0afa7689538a7a7ac2b4a93abe8909aa79c5aecd29552152d729aff22e1fd3ea51ae176ba9ed648b9f4c71175892e5d94e53c890f65a1b68b964994ea458b41) (k 8 15 0xd722ecd0acb5cb35496e9390345ca72fd9b410cd3fd522956e9389d3345ba166694a89cf672a119a2a542710891e67a4c8cd0892650244cb33d9c9f44ad0350db44f532c2af23c86bcf52dac89127b59ae8b0d753d0b11e54b2d54859204a92568bb5cada3e5b4a7958fac2cec5c5ae9db0a9108dc296d616cea994781c4e72c5052adcc5bc85eb6d5340eb226466a248593a9699a4511a9e99a264fac8912810b38596445dae2349d4b6764895359d0389b167325159928c4af2acb5e7a2b2b6a9f3d315252453b3fe7351))))
(br 88
(br 152
(br 84 (k 7 15 0x15d1176ba5648b34388552567166cf42f46d5ae1425ad727d6a1688bb342d3adb40e2d74e49f2456a2d4a2a08d4a0852bea5a27ad72456a1ae4fad4e24106d1aecdb697a17ab59e8b54496466851926cd448554787f2452746c35c4b27ce2b528ccf4d994b325a1a97a9ea664181757a1d0d53d4484fd1744926d70da96a44a5165961b56625abe8ba894f4b332aec44d7ab6a5a9e99a9c8b24b4894f566c7) (br 102 (br 156 (k 4 7 0x496e2db21663cfd494aca8a1717) (k 7 15 0x42d3524432d7a8b98e2d5168da5aa88bd16535c0951607328926accaea9698e8b92451d53b1b0e9689aa568bd8c8ba6bab22f875d55118e959552d4486dd8d2d24da42d683d8d6d5d52db4b3246c894b46548935a889ab6c81284c724d241229f9f4ad6d8ad6397a1b67f42e76a08ad4ae2e99)) (br 99 (br 156 (k 4 8 0x2167d216ad4f456cb51b5444ad5a508fab7) (k 7 15 0x2642ca7c650bea5a5ea46e28908b48aa296a3c8317aa12cc1131b22c93adb2d16551b489694289166b2245322451394885a2c9a96f1b54752ad13252a4a2c8e2294c9906afa455a1cc634cd7e4b4ad1f44490aa559aec9a8b7a9a922946595a919faa22fca52b49196d1c284ad1854a489072b)) (k 8 14 0xbeaf49f16346d275e8891f4cb4f856d8d538b8c392e9b3fd2759da48b9fc54e2e24f414b485599274b5515ed5c858fe5bccc4d8e25091b1224ca2c29d36971362c8fa4c996bb5e87117a9ea244fd22959f5b61358da5a594e43e97b290e247942994f86336d3d60d538bad46d9429a9ae5e93e35ccb0521ea5a42acc56af49f5da8c39922293352673f4f87d4b4ad122bf2a296ad5b62dc6d25a9cad2bb214a8a5b9f25ca34cd66176ff44c56a457adf))))
(br 107 (br 93 (k 4 5 0x17a96d244de076d1598197b25) (k 5 15 0x2be5ba16a889f50ad40a34fd1b1b5033e97ac2d252d5aa24c516d174bd6296a4eaa4ad)) (k 7 15 0x5b98aa493f51e4a59946df2a44fe4a4e542b501b56e6797aad272246dac5266a6a829cc9448d25be2c369495493143d28462d042de8f1b18aa4cb58e548911b52d494a15ac4c59863ad4fa2e85dad5415ea5a27d42b6891b1cbd32c5e9b71321c9b136bb568bd2ccb8a8ec72b4972a58b27)))
(k 7 12 0x28d22a8942d749c50ae3131361fd760cf56ad4bb6b84eadcbd10336d5ab50fe9693ac789d84226ad2f52d488adaca2448ab231cb550d246b94248891899272728dc4d8e24576c510e6d8a3dd6268d8a336d5d1b48d11238af5075a95941c46c7556a8d7731))))))
(br 129
(br 102 (br 158 (k 5 7 0x2b439a469d19e33ca1ac951a4ac44a942c10ad67962a9) (br 146 (k 6 9 0x872ac83a7e52982adac42fd072b52b99a7460a7ea28b13253f30523a8917adaec56686b6965a8a6acf) (k 7 15 0x48c48d72b095abb27497a2e8da46cf05dab4bf2a59e27eb133cfa3252a13a58a869211e4a922399024190e5f976cf15167a7e930a167ac573350cf589520ab83a4660aec54b3c4d60e67ac5721793057667ae52a172b10ab24ca95cb3ec32d))) (br 137 (k 8 15 0x2ccc115d234a94b51224ca95995d0895c952b69a32d60ca42b72d4494a7f17e598d16094a9d15b2ccc194a8a4a4c14ed1c5994a60a8eb113a548b3589290fa5494a9d152b1608c1182b1c2cf42cc59cb53d2b5524895b5dd3a2cd8e4b4aba6663cf52560b144f8689fc56cd5262e4b1345565984ea4cad21c96ae48f2c4314e6509225a972ab28e56acd52418b52e4b12cdbe12239aac8f0e2872cd8e13c4331c96a7a92b149e95496aa582cf) (br 107 (k 7 14 0x1b65ab12b2c1a4433ece24cbb2deb20bb345732d2b4f2112bb9e93725a5152d9ea558a12e4992d48d3ec5324b76d868ac267cb549266abaa33d58aa4246b714abf49a7a2a57616f2d2a562a327a2e4a94f57609a48e6f3d1c52d4956225c8b1cc4f6869a9ed9eb50c55c6da6883799e9490a9536ca3aa95d4b45da364a1465ae3c4a6db8116f57d29b6cdc5b98b7953c5ad8e7ac1) (br 162 (k 7 15 0x33cbb27454b145494614a5992e569075452943a9f2f28d5920e9194abf5d838ac7432dab0cd55137c68843a4cbb56aa59e244db2a58ab918a388ad689925083aa4a4bcbf5d559a8a8ebb12254b15729b) (k 7 13 0x2e25d99ea1d7446d44b51476453f959774fe6e5b6b6689714acbbb092b52d4192cb451ccf52d3f9693f33d5b9cd545d922519525a89cd452b51ccf2f233e8f330a92ee66c53445d9be5a947619682b6af51595472f6abb16ab4f2b22a58a25aaed657658a6b63)))))
(br 111
(br 150 (br 104 (k 5 11 0x16285a6aa2ae451e165bcc4129b6a6a85da5234c6724dcce4a5952bacf5c56f4dd3f13) (k 7 15 0x1fe66a26aaaa4810cd33c6397667a6c4da267facd529ccc427aa9898b892bc1aa5fec50f325067a6d525b89e8b398aa5fe89a2412b7160dfe5299ac118a539629495633c26d9eb8956b341e6a4a4c52c2aacd45497f0b9f898aa48154d232cc52d25608955850a9899a10e83db53154ccc4399a989fe5b14f4fd254c6666d16654e349aa16b595841a569cc2d29141548e69490a60b144fac5b6b9)) (br 141 (k 6 11 0xc7254a93449aaba68a56314d1aa95b4fe7aff0a1224c554935136cf6888b63c4c3ea6a51535ae8b75b5359ecc4556ba4fcbf3468a3452bc6ae431c5b2d67a1533da28fa4f467cd6622c572cd) (br 156 (k 7 15 0x5f56d53c5f58a3ea525cc4cff15fae965b6cc45498209b3165e9baaed154c67ab62ce5e91d245a93643b6e264bd2b4fc5c553317f86096aa9246c7156db1f59b3d17226349315524c4b91724db15b631531638a51cc8726d313fcb968d140a9b6abb4f5c8a55a4b318c5769e3463e2ce5ecf4a62618d5f7f99b35) (k 8 15 0x2267fd75695445097e5cb343066213f5d89895992a12fd9b3d15d4f582b4a269899a44d3a27aff336a3252b215195cf5357f82a66b5d30456d5d6056a60cf6624c42472b51cc9508fa0a331d52c93052a5fcf59a54491654c1334669833192cfc599b61a28d1a27d5753d2a88994a8d1536d5753d338c90d15c922529fe8d1a27d2cb5d4f4cd60850d24d119aa914a91b25294e8cd26a66ae6a22932f182b4c95234a4252db4beba1529b4a67b311651d50b3152946abab90c926c29d9267956952e5522d4ab304b96d8cf63b367f45))))
(br 141 (br 102 (k 7 13 0x4ea44b12a44a952b90b92555144d9eadd2467b025263f310a12c498b26560875393a67a5421d4e5593a67a847fa3e4999eb7ab55233c75324bb142b16396d4c62f3d098cd44fcff33e7b8919eb9548cf56d312873d8b856b3cbb63d142a55a988cf2daa945d732d) (k 8 15 0x145274aa98a5155d2248d27692a9044a86a9315519fcf52d15a5ca924bcbf4f5ae5c45498d5f7f894da494d16633505aeaea3b3d2f4fdae5a53f7f93955d334f52d98cac25656aa5493153d6b85fd1572252b2d15394f49ecb6631714568a568bacabe89499ed11ae7fa632bb68ff4c5131a345ae9134e8ff4c46b8cf5ca62d128a98c5e5a2a4c91714a67e33ca3689571ee565162ed7286b696e3ecc427cd768c4e7ac109e9fe891fead25ab9548968fb312b4b962d7758e2e4c4ff2ba96ae53e16eafb451760ad4449769699e2b545234cf4cd2d4893d50c9eccd2328c8f99f3152899a53695dc625358faaf3130448943143474d90ecf898c12d260a7e98860e0f724cd1fd39d4b4a629fa1c9e8c12763e15aa932577711313063ea3aa299d7dfec7)) (br 92 (k 5 7 0x4daec970cfbcaa33512ac594717161b2adaa8aa42667f28e164fd3353962db) (br 146 (k 2 3 0x1592c4c1) (br 74 (k 6 13 0x179545590945c6664999ea902dcc1539266798e291466396445d5a9598e71549033d08ba9cc19570b33d5331) (k 7 15 0xc736c4d56222e45e6ab1bc9e431eda6dd6539053b127521c935c6661659fab771b08c741d9ea91b625653ccc9fc2cb133d522c4a99ccc44e44ae96998a79f8875198e3f8c72e28383aa8ca24090f3f8592b48d3f21d268b99ea956cf4c1))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, true), (134, true), (141, false), (147, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 0 := hmem (148, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, true), (134, false), (136, false), (144, false), (146, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, true), (134, false), (136, false), (144, false), (146, false), (138, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, false), (106, true), (134, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2.main
