import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3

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
    ClosedState 116 238 (0x400001020081000000000000000000000000000, 0x55c770000000000000000000000000000) ∧
    ClosedState 116 238 (0x3020084000000000000000000000000000, 0x55c771000000000000000000000000000) ∧
    ClosedState 116 238 (0x1020080400000000000000000000000000, 0x55c775080200000000000000000000000) ∧
    ClosedState 116 238 (0x1020080040000000000000000000000000, 0x55c775501000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 86
(br 89
(br 151 (k 5 9 0x2669721b4b40cdf49c9b956a293a2861b8934e44a4648f135d0bfa397664aba85) (br 106 (k 6 12 0x1130f2b1544419c455c441e56211e221764f24c6f2fccf27ce28708758aa298a82208c2550822bab289b4243513466ea9b08cc5562a0a22a5) (br 136 (k 5 9 0xf647a4d8519cbf44c339265fad4b6a665fa272d) (br 111 (k 5 10 0x9f33c208da218ae5d8bf2ad2257af427d23ba919d0936b10d120c592a936a5) (br 160 (k 0 0 0x0) (k 7 15 0x11949d8524cadada9bd64bf27e8aa5b4b09d518f76714b9f9599b99bb3a8f251555b6b2b38bf19d5992dfc9290358e6e496ce465774b69f750675662a96a324c55192dac17b9ba9f152f6da9eaaa49e1a98967556464f6329686724cbf5664b57))))))
(br 79
(br 95 (k 6 12 0x22e96939c4a128288942892c68d8a65d54ba192681cc412a69224b951a064989c3d92645c8c266919ed0f1508748d16499b4cf) (br 158 (k 5 10 0x8da8e53d8d53237332668199e670df57d6bb1aa65566692d6440e765096a88a4b4319e93) (k 8 15 0x10a92ccd1b1332bd0b4ba366fa0c6aa2c3da6c2f4c92d662a8a82688639be8318e539ec93b3a5493829b1cb50e2b94b897439ae578978a9313451152896a2292b1cab35cd544a8c92926969254b89325ece9186a936499b62a31d4a25a52a0c9b67ac4d094219267aa2712c4a186a8212e3d99e711a4411848960541aa94333c7b295a25564b59075235725e8a5648934b5432b6a3c6dae22d3340c93538b9344976f99f4b)))
(br 104
(k 7 14 0xc70932849b22cea5eabc3a8b5498ab35c934b5621e46fcb57b1511538a4e44d36468c5d6d132e4832be1a1c49349c8d26c2beb65c90689c374e266c72be4611651a347524caf5aa5c4cc89a5d1b1fd5649936234bd51827916339d5112f55e1d5112358e7b0970d2248b250b35132e55628d4344d234cd5f6390b49c471fd5ea50af4ccacd5d11419113d92d4d9152d526cf)
(br 94
(br 88 (k 6 11 0x2330d1374f0565ca4a26cd720b1613d0699c8c4f4bf3563235663151564b891459366d0bb41936cf) (br 48 (k 5 13 0x11b0d051a269797f754f4954687a6e4f20aa79b4cc40cc8b1d66341) (br 72 (k 6 11 0x1b95f48d4642fc678c855969132db67226a5cec8b3c8795f7924c6eaacdc41e61a98b72be91b5117d98916b39438caa341) (k 6 15 0x49ca1cf49e87b454a51b4d22bc6d22d921a4755a43aa8e45d04c9209432fd254549512c22cc653d4d859043397eff0da679542391aaf294f242d190f28d4497331))))
(br 129
(br 90 (k 5 9 0x2e5554f45d4e37106932529baa22324932fcda20cc4a1) (br 95 (k 5 9 0xbb226439ae6684f15119505aa46a2435529498a74cd29559b43245d2352618d76cf) (br 106 (k 6 11 0x7eaeac4412db41444b4abaa8a23ad11b48d2958aa2a0dd4639be24cc721b4767c4c4ccc992ada86cbd4b) (br 161 (k 4 7 0x12f2246fa5f7b53c4f58e5899a649770d) (br 51 (k 5 12 0x14f37ccf0df33d922e8d22854a888b2cd19e6fa2292c4c5d9ae67844a959b3d1766787e469932f) (k 6 15 0xcd19a88a9cd72be97aecaf9bec732414a44a1d134a54e4d92e454a5559ae1922ea2252b34916791b4bd761624698d72931925d93d52e7e31cbbaf8ab35ccf31c59aba9e938c933cbb2e52785))))))
(br 134
(br 88
(k 6 10 0x31c5f916639b466a96939ae518832ac8b638ff5da5cbaad6ac93f2fe362fe9b1527e8d9255d98ecf)
(br 72 (k 5 8 0x2fcbb2e53122a4b8f65f9728d11a5d1292358e69) (br 80 (k 4 8 0x46b1cb52fcbb26ccd2eaa6a8ab49154a702c9) (br 168 (k 4 7 0x684691726f9aa3489333c673a9c43a9aa41) (br 192 (k 4 6 0x129684690d60eb469db24a7a9a50e5371) (br 208 (k 4 8 0x66a27634546a8c246d2d3f51441) (br 48 (k 4 8 0xa6a2a6692a753548d2326a8ba46889b1cd331) (br 32 (k 3 5 0x3da2ac933cd5) (k 7 15 0x14d24c8d11b474544699a5a9a4adaf28ab55290af8ab24cf19a43842499926d11a0ce679261a91b5b5e51528e5caf2adb56e227ac735cbf348cf0a735cda67e8c1d2ae9ea964fe2a6b4ed925d53d5365331046eb68add4ea9491a6a867a76a6b249eca663b1)))))))))
(br 69
(k 6 11 0x22446a4abf0a522576d506d09d7eb117b559aa4397b889314454acd1ae4d94ac92d49da168da668993b2533344e9e232a7a6e89a7b15226a5bd85fab289d5492cee46294752ad12c7)
(br 59 (k 7 12 0x1ec1d4ab5287f4bd2ebb0a51b4c238af62947544b343db244991a64ad420d1229f13119225ab672e2a0d653d162a0aa298a9e44b3488cb6aa44491a2a7124b192871233ca126e89d3c5d24a89a24d6c7) (br 54 (k 6 12 0x19a4b912ab35c4dabcb11563dafcb514e41b242245311c6aa7a66a5a83aa894a868318c5b9d9722aca50e34f11c55974893594f173233d85cded4f48d36c7) (br 49 (k 6 15 0x1ec1c4913d977230ff5d99a97093234755d97e66a242acbf335137b19e24a67a2637956d5234b91d51233d151ec894f4ba2accf26e89c56f64fcdf3fcbf91b1c2accd1ecbf38992b5) (br 44 (k 5 11 0x111245675065abb35488aa2cd2ce9daa266a2abf14f3d94ac9082b5) (br 39 (k 7 10 0x3f9111851a3aa245d95e91a263545da34b9519069711a4191e439264b84b8ce5fd3cb5559ec6152eada6244e2a226d52a250a34929d5122ed15224ba10655a24cfbd8bf11c67a0c4b19e3f94c5b24a7b2ee46c7) (br 99 (br 145 (k 5 8 0x12533eb3925ac97e89d54258b63d9373b1625291ab9) (k 7 15 0x2ac7b454cf2329ba2693a524454196888ccd138ad3c44d855b53d518b68a99e5d9063d88a9736d4653da7974a0922508cd98a7a14acd4b6aa50d139d972177115664a8911a5588c972a354c55ccd13529136793344c89cf62b7b)) (k 6 12 0x7b25c13c8ca690e9d8ea892d496a2a11291aedaa295621c4614c4a54459a2467b2257e648932228d3256b3f041a1c752ad12244b9324b152dec4552d5d9ae10e4baeca76a8a52259a5a99353))))))))))))))
(br 106
(br 92
(br 93 (k 6 12 0x33c09ab12ae7e2ad2e2ad129194a950cf48d9abac0c2551aae8ba23691a537552e1a5065a9f16d29e1ab3) (br 79 (k 6 11 0xa359c91b6c94a465364f4f10d2f513851be296b3c6d2339a061fc9393a6cb3931506eb1913350d314ed2349ce6338931ccb548e0648c96a2546bf) (br 72 (k 6 12 0x3f9be9b21c930db93a7e8d90b56d3f1edbe3fa06ab1114965e9717d86a5a2f465b8aaaa317acf102a7) (br 170 (k 4 9 0xbf44c36cda162449b503204956691a83) (k 7 15 0x952248f2d4a524c9728c811b689acccf146bf232c2851af50314a4792653b6cb31088dac4a3a5292d4511d48b1545414471a146bd40c952cc6f94681b6ee28325e66a266d97e2f48140cb3255130ab6f8e681b6d064b26240a22a0888a8240a6ca0904656150659)))))
(br 95 (k 7 14 0x8151a54bd0814aacc8ca4a9d13ab517a1ec8b2cd0e4948d4c4bd43499b2e4994e95398c722d369f11386a4a25a7142c4fa169b1fc4d8fea7112a34a836a46955b5254e84dc34506629fa461aa556291040c356a589221750d122a0a228919a44cc5232cd2abb036db52a1b44f94e5991b311669a2685394695668952148150436ac6322e28aa048d2461a19a951950d20491928954953ac9) (br 89 (k 6 11 0x17a67cbd1336c4491918c874a93a52a0c41d5426d7a1c56a9f04d2561aae919969124c44096298c95192257a495114c56a4b55d52aec4aa3292aba082951e4812d61ac9) (br 74 (k 6 13 0x17a94a9a98a46204874baeca513148d76649be4f94a36ac420d8e1ad3e6692658aac11b06f2f4498c972947328d235d9622ed7aa7) (br 71 (k 3 4 0xb51224f912a7) (k 7 15 0x1924e9220268dab164922db31e62711220bb98ad4c70b2bd17a8116a5e81e9c435194bd17a815dac41356246902c9245370d05e8f2ba94a58aec67328a0a62bb334c92c85dac4c71624098e42b249d38c64468cf2ec851e48d244c7324a532826ccd408c248a6292af4c92c84d976b131cc92449d38a0c494a7435764893a21c850875da9cc725c6690eac99cab2749127d7a2ed6a89))))))
(br 136
(k 8 15 0x2175d2434d4f4949a252cdb98a4a35cc92ee7a29495224d10e8d11685ca7c254d19eb5c752ecba35c9f1d4c93684d554890bf36e625ca544a8dbaab442ed2a449a33d4685ca4a9f0d1aaa4a753253ab52965d94b68cb45a9b6638af29a30caf2d66296a6c208eea7262bf4a8bb2fcd71664a2fb8512abb12ad713f4aa63474957228c972c4a530c4a93157e7ab68b9294b12d4eb4712e46caf3db5da2cd16a488d6b34b1979575562c779575474c6be5e69b3d4b52a2bec919b31b693d2d5121475acf45a9632d162cd295a315)
(br 111
(br 102 (k 7 13 0x20469294bd286bf24c2e52540ae23494e232b910a4bb457a5295e83106529635517233d7a528b1172a8962a0e2458af34d17285aa852a6c5cac441aa6a1926d1a39d410242ac4bf2bd4214241936c7388bf4aa1ac9) (br 94 (br 93 (k 3 3 0x4344656695) (br 100 (k 3 4 0x122a32bc4664aa7) (k 7 15 0x2949525cc714dad8c6b31564bc2ccf232a7046d35a28694d4a94e5352167d4b5c8b91a2a0a429ea0cafc496d4f50d256ea2550a9f49459a32235191a28c91b5b1a30b33ec69112d4657225cd12f8ca4f5062a696a864b946d14a99b27a674b5665394314659a86915fd1c34519c2ada2e515868b2344b329d2a232a0a444891a5929690aea7520c6a27c9371))) (br 138 (k 5 9 0x17e5d992248e242a845d9665897e29abb2c59268a54968a12c67a68a62a5) (br 150 (k 0 0 0x0) (br 134 (k 6 15 0x5089127c68d0d725194e5789fa457e5da34690e21a93aa6ae298b245551928471494248e2a1a35725791359976649d45c97e5da14104a12045d235725f9762ed9295) (k 3 5 0xa39b45d2753d))))))
(br 141
(br 66
(br 94 (k 6 11 0xa71bcbf33c9f115cb83b50d595395919d9e244b134541ad84aa2e66d7129688b1c08b9a0aa34714e4492abb12ac9) (br 134 (k 6 11 0x176a1274b5344438c6af95667ac45a9a24e99a510b12ecb94692a66974690bb6786d55891afa04a8922334b91a662589a275) (k 6 15 0x2062e9024f9a2176a3a852522551344c99ead4689728d0bab68da44a549d0bb509365397e5c9121b4b21c458a8489458a1294b11d4ee2e5024a9a2cd09ee05a14669a5291b15)))
(br 81 (br 82 (k 3 4 0x8910295344b9) (k 7 15 0x6893eb549492af45897a468eacd0b51754d1d61a4ea4a4a9754957a4cd5b5959a14246b34951ac8c3a8b94e92740d6a206b5928639a28d174690baafa4a91a0475669633249b15c2357e4dd1d3306164a9d7a7b1023a93d17e5345150c349f4689b2fd31284d15a8d15e8509a3756745d252711a34d4ac54669152d468b5c5922a86942bb20c9f468b5494ea89)) (br 56 (k 6 12 0x3288a8d2c47525427d471d4c9a58bf3260693ad43256b252ec588ea688d1285315ac54689023488d1a5ae1ec69418b92d4ea588af2d4b164976cd) (br 51 (k 7 13 0x2aca12bca51064492a5095527d726b8a1347622d515ce924578d26489b5e94a2761a335275a9594f62b4d095284bfa38af1fdae5d1ae93a8f2519e8a895294cd2d6ea49d031a29894244b344e92b0d2d46b992b892315a685c99e6397f47244559424e95ed727cba35cc94dd2751e4a8f) (br 46 (k 6 12 0xa71fc3d8a731d3326ecf1fec69f11e58d3e75099af6c6910c7288cd30cb12ad26a197f4713a4689e3f8bf1fd16579060c266a2d56142b5434cd24e2a95ebd3db5cbb) (br 146 (br 41 (k 4 9 0x5a8d2649630d4f4cd294a38f6bd) (k 7 15 0x17a66b3c5a97a66cc4a513e890c95a99a529472fd1926d7a7b0bd33662528c7679812aa64d444a94b3124547284f65d85c1d4b1324bb5a8b95299a32435cc68c97e4d9ed7a210b9529592fd9e35cc951cf65d8ac528913257a5d8d4324b186a7a6694a35cc92ed475e8fc26d4a679129889b4f5195ccf649)) (k 8 15 0x4aaf4a524e218fe81ad4a38af6b992cd2ec295a3150755e94a2e4d15aa2a2e4a1668b1274a1294554543a93b0d14e5c89b49c8b4f992b547884284b9528aa4a8cf4f96a1b4cf869598a8c722ad15452124486942688bd29572213d8ac234c32bca13a92a5294b49d035aa2a3259a1d49529464ad441b3515478fc1228d205726896229caf3243da7f892ed7a144c9242bd2c53a528950d1baaf62a0ea58d54a693a2851a348ea58b5c50a1ac90a6a2a679ccf691a1b892ed9a3517a8a8d75549f3256a528c920d9a4a8c915e55af4cd294953d8559630d15658af46b9925db345ca946a53142a6897d348a92f4869a129ef3619a8696a7ba18af1066493e8f498a8a833d5ceb22e4b1274a6992bd29464ad4bb4573a22519284d10a227d331fd47094f79b19a528c95e96a5dd0c6497693566ea49)))))))
(br 146
(br 71
(k 6 12 0xadc9c2c69a284b12454a2c551598936794b55eb63354b31d5798d1c2754a6061a66d5419eb10cf9ea056a668774f49b4657ad70c74dd59908b3a88bd3366229663a4e66cc61ac9)
(br 61
(k 6 12 0x2f572be85ecc4815461a94d1c52d542fe1ad7324102b52861a4348564aba9e93a6694a51c31e6290b257aa3)
(br 56
(k 5 10 0x4d1746d1622e8d264b3466a744fcb32bc34a1536448a592a752ed55244c9606e70d)
(br 51 (k 6 12 0x14a08993211ae5f9443a992529845ea538112a5f8bf5ca04104812e57ad7d44ab8caa114a9107586aba9e93a66947324bb5e8812454aa3) (br 46 (k 5 10 0x27c7517a9119a5297abb1721dcbf1b52a5093a66a1a25d46d7) (br 41 (k 5 10 0xb53a9630d5753d2945daf46bb3427cbb4f56a648d72ecc95e8bb3259a2e54a85) (br 36 (k 5 9 0x2249ea32448b9224a39b086a07025895331d37908cd2948998d0c8c91251a4c519926baab59) (br 31 (k 6 11 0xb53a9630d5753d334a514e5c97ebd05fac4815aa7a648558e6d709b35e86acaec5fa87473257a1725fa04b13259a2e54a85) (br 26 (k 5 7 0xbf28e6497f5710d2f8fe5fd0c2f576488b9464a16b9932f0c95e94aa3) (br 21 (k 6 9 0x15713eab8ec8c944bf2aeaad64324a22ecc95fab32f13f55ea694a6e51e1b4317a66895334bd9189f4b85caf49d17e50ad5662e54aa3) (k 7 15 0xaac0cbb25ca88a72f576488bd2550d6b93764cbc204c92c4750ea58a161aaea7a214b32253a6685fab2b31444fa5d7a2e54aa32065d92ea38d71d4913257f51c7325eae5fc9140c2ba66bb26ec99786692a5ec8cac97eb325ca55185cbfaaaa38e64b9032ec971fe8621a5eaec9117250a1ad73265e21)))))))))))
(br 81 (br 166 (k 6 13 0x1032669ec852d514ff2d53719aadc8c9894296ca491c34559727f8cd918d15e8d1968c92ee32908ada06c9c9d2386cbd15) (br 171 (k 5 9 0xb3aeb191926baab234840ce3ac9d19a390d6b91964cbd15) (br 151 (k 6 13 0x1928d1d48521aa38afa8f0d255922ea7ab51213456b2d1ae3a92264a74a506ba5c7b295564fca5af8d73a886e2575b889fa6252aac3894a9faea98dc68e64b342b78921575a39195d992bd) (br 94 (k 5 8 0xa526252a47750d1b197e53931a39765d13ea39766489e85) (br 102 (k 4 9 0x57c63a1a7fa7f194cd2d48523) (k 5 15 0x48d3f56d1a3a90a48d6aa3c3486a436d21b3d57452cbb5acb44490a91a74a5)))))) (k 6 11 0x24d2d6190d5997f270b58197a99c4d192424998646666a59315364ed72961670d93b24465135e8ba388bd3250a2334d624714e94a91))))))))
  · exact (br 93
(br 144 (br 146 (k 5 9 0x2fe6bd7c1af9332ebe51ccca5a66b7d0c54edea5c7c64ab327) (k 8 15 0x14f14a9ea5aaacfc52a3a948bd4749fd0d0ace95d4f51d27e9ed0f124b6feba975554a5b0b2c5149d4a51d659734d14fa1a4e8f89f53d1fa6adc4490210263934611d4aea3a40a254a5048d5c51d2f52954830a7b4512a3eb1ca2a0529648528ea4ae359b12b7f508a294a815cd315cb7cb7a9667e6627b3350e9e5552d4f67e4f5294fe3f1113e54966409926684f95232aacb9ba88127a1ce863eca52a5e49d287292fa8ea526bcf68ac1)) (k 8 15 0x3992699a873d1e48728c659826fd9d4b27a5ad06afa8628c954f66628c254875c6a25c55f33c875ad4340a62d507d5192ac1a4aa4399364ceb22b52a43a7aa5850952cb35427d469eb06922554b4f44f21ea6b316e6f92537d4329aa196a99cfd49574325966f96e4f9e94d23b4313eb72b42fa7e8fb54409aa55b7d2a27cb51aa910816aaa50e2ea9eacf1f14a3990eb3b7c60a7c536822b94a50e7aa5cfd46bd09e54522b68ca48d431564f9ccb35d46a9236faa4b9439374fcbad4d434cc4fdaa659ccb360c6a8df39a6659d9d2a28edf08e9f26ea3c7c6fb0e4a9376723e256cf3f5191112a51a842f5427912a7116e92a8681286a91465bb267a28cb715a51996a132451ae59ac7))
(br 102
(br 104 (k 6 10 0x4b5314841d6aaa3ae256d34aea7e3a8ab28ca526cb72e50647d5d4c41766291c549fcb55b1114f99a965554d52e6e9da5a31cc124ccb2dece6d9615554f2e6431d) (br 109 (k 5 7 0x8ead4888c726e4ab92a423b613fd465cb041fd274c6dea7a3eb7) (br 144 (k 5 6 0xa6ab35518e5cb24305562a4b5638812a4b55cc742e622d7) (br 99 (br 174 (k 4 8 0x1114955a52b24a12aca9) (k 7 15 0x2e4b72869188b89a6651ab43f9462f23a4b15156a7a2d6c6536aa591234d9474709b32c7b4c8c6399465296a28d72751234d891ab4a12951656d46c909953543173112955aa391150d933f29a5c8872949707fa264394d324084494d4235a2ca694a1fe229b09b4caad5a1be9fa6e8e2a44dadd9353)) (k 2 3 0xdf32d43)))))
(br 111
(br 144 (k 7 12 0x5d495172a52eb2d17a88c944a68a92dc4122b963952688c75b8a929d97550ead0aa249d3152d3faa93b5454392971584a7ac351a2a5231d295567ac909b1cdb35dd6fa1aae50e9e29ea314c630c9a19cd739d9739394f49e471d) (br 104 (k 7 13 0x14326296a868e92d5264f7554d3f0918fa5a889438eaa294d6496a768aa8647c51cee3a2cb4394d9c5351554662a193b96c4c3191ea19264d89fae4b72f54667d2c8fa268a95953549938bd96a5259e3b3d) (br 99 (br 159 (k 3 4 0x891ac51a873d28767) (br 179 (k 6 13 0x2c230ab0c4d535ce4b3b048a6ccb92a7b4307328d3eadaae0814d91265c4ca33055a55d63a1cb426d3d1ae864a8e62554551c745b94622d931cea6adc7c51ae6a9a8747) (k 7 15 0x27d0e4b5434ed2b594f4458e64f937130e6a191f50c64953755196d50eb251d439e845936ad5549f89d7447d4750d469195350e27a32aea1abea3913a9e644f64eadaaea3a8691898a869548ea655d4389e3cb1943bfaaa50d9219655ab49f326a78523e9391f4767a54e8f7b12a5d55951896d5e27710951e4cf1aeb209db09369113a9f51a7b49))) (k 7 15 0xcb30432552559aa6793d52d825ccfc28d3d52d13459130d6a34f8a4a8f46292a34f54b44f1e5fd63246c913f49c293d27b1352ef61525854fa4a8d4b16f13b8864ca52d24a41a2aa0a7a96a3f49b389127aa5b3c41a8a2dadc4aa46a713e539cc2b49f89a7acb27aaba992950c51a873d24f4b48e7ebd))))
(br 99
(br 68
(br 86 (k 5 9 0x25d964fd463da1c898662e90e4546125d2a3d9a40c25757eba93a94b9) (k 8 15 0x17a61147152a45b9525ed7451ded3f09e5193f9389528e2a4b84d89b4cad48d254a3504a50e693ae6aa7514a28ca90fa5194a75a39642dcab304a3ae965255554964e4b8bd13d34946c18a82dd96888f54a2dd15305529f16a5c8a9274a330488aadaa4b57d4552530511534ba1aaab3049f284d2284b93a8a12e68219651a8eab2a54a254b529515355255ea44ac9475c5b616a2e92f1114ad5304cb09b918d699adca3b387fabe8f91ea336d3da488f304b728cafced2314660c9e431d))
(br 103
(k 5 10 0x1853d1374fd0e9e8d690a271127a89a43250ad5551dac8d659e26d5)
(br 58
(br 75 (k 5 8 0x2b45bd218e93e56a84b0ae651e7a56b04b08ee28d3691) (k 8 15 0x17127c889aa659a3552c232937252426dc745957b64a8eaa8634f94709568d546db2521308ad27d5507a90a46c90c8c9555472b49f158a328450aacb72cc9e17a52a4a9f12268dc4609aac9554e75d2ce599672cc9e26ce62aea3d4c4dd9caaa8f5d898b09969f26cb76d85cc44b0ae668b04b790dbc1a3752c6aaa8f1336c64cf6ba14775136db4f692534c128d259093d4867f27047a7eb3d84772b49b51957155526ce98aeb114a96113660996b5324bd2ddb61b68f0df6f27e2624b8527e674b67b15))
(br 78 (k 6 10 0x13d44c328ee4d8a568a4428c995b94a5c952c925c2e48fb0a7a294c968a7c1566921cb926e26204c94a8c926e7a49d46ad) (br 48 (k 6 8 0x14a509729114639a671d13652b2459d3f5189b9ea26ad090ccd238e8ab2e5226484d95665c4c65a555a7f) (br 43 (k 5 8 0x9b3243992eff13c51aa639c7c6f18256cfc99a462591549c975684d15b5145522648ce7f) (br 38 (k 7 14 0x12e6312e2f91e4884bab50ecb13e7317221d5a7b22244f86d584f94c8f2d8e69b24e2b4b78aa2c26c93a2b7f5c53e2c23b936bd20559444a54886ac5436a5d27568b9356aa48493a8c732df438e851d75151cd926b) (br 33 (k 6 12 0x28639a6691c742aea28aa449e9234389b18ccb89ab44596ec90c12e49749d5a4cca38e95d49c5085651aba5692e93d442f6266dc55224544f1cd926b) (br 28 (k 7 11 0x27c97998ad918c67b07b4f9cc5696e39b2c899c3918d52a4e69b15d8989e43a42ab0e631946a18c1344b9b88a316d7b19e8e0bd489a3152e45ca5caeae699c9d5a28c999367312f438e84f1826a9cd926b) (k 8 14 0x913256161454ab464b4449ca9568a9aaa8e50e3a33863648518e6a1474c1324d73d09b27cb76d8994cd5f1cd2a4dd7348d0e28ed5197418986dccc632aa8e992b99cc143612b4d14883f27cab39936a317a6a9931335c544d933535a245525b085c9ad921e45591629a1c349aca30fe9b2e55a2c6999676736ca1ac3218eca45253f93aba1ed1318ccb2ac9b54843c8c9eae6534cc5c5654c9aa94c4e2a136913249f39848d74998c6354c98989126d471513f51ae689c9c519aa659ccd6250461988727cc627ce644d2121d5648c479cd365752711d324e656e4f5125c6aaaa569932911e9f8d132626439b71511d5098264cf4d62f))))))))))
(br 84
(br 161
(k 6 12 0x48457cfe538dbabb2627f0ea324236cb751d2c57cff1826596e9719ca36d97a554a3305754b53d90a93331451933d9493d556433f)
(br 106
(br 181
(k 3 5 0xfe44a8c9727f27)
(br 186
(k 5 8 0x11d1b64aa3a89ccc6daba5997aa4a8c8fa3a9729327)
(br 191 (k 4 4 0x15727e48eaea32929f93b27) (br 196 (k 3 4 0xa32533f55d27) (br 201 (k 4 8 0x13314999d5d634fc9719253a8ca4a7f27) (br 206 (k 5 8 0x4b5294fd2724e9f9a2679668744c8ea5a93a2757) (br 211 (k 4 8 0x48d2712349d3f6d90e1fc8f51d8513) (br 216 (k 3 4 0x6b993151b71d) (br 221 (k 4 6 0x13325ca4abaa349d3f292a294936e3b57) (k 6 15 0x89adccb25caf94999a8caec9c4a5473f0aaccd478ea92b2abaa2a6e9f95b5565a28cbd33e468984ed264f57))))))))))
(br 101
(br 181 (k 3 4 0x12f3f28c4e93327) (br 186 (k 4 8 0x2e61fa624b8ff331325ea8c528ff27) (br 191 (k 3 4 0x1573fc9c538fea3) (br 196 (k 4 5 0xff3f2ae498fea30ff27) (k 7 15 0x1824c8654548aa3a73b095b3329290a7e476ae9719233906488fa52a8c2aa4ca2b613f84094aaad84ad44c9c55c40a62730e6672b48ea5e6616757518ad9f8aad84ad274afaae7f93eec21435254474aa1487e40a6273999574b8932247f51a4fb119e4787e36c79254fe55d3f4b89329c7f55d465852144e4fa70db25549486662be7fa5b57518b0c864e9fe7433d5f27e66b1a7e15aa7519134864f93)))))
(br 96 (br 181 (k 2 3 0x9957cbd) (br 186 (k 3 4 0x55c4c9fc55a4c89) (k 6 15 0x224d16da7a2f47d51c549e9462511336ca38ab263528a551565994e51b26650a72762a274cb8913d516663fa7e2264e850974fd2755db651d944ca540fea38a8a3b292b7f))) (k 4 8 0x11e1f9fe37a2c7f28c97)))))
(br 81
(br 96 (br 92 (k 5 10 0x478c241b024951d93b6c49cea4ea7eb34845ab44ad) (k 7 15 0x29e47b6cab29c5995d2053a558fe359269f0892cca74092e35c744fe7aa78a6c9081b09566a93a359266895a4494e910db8e93e53d9211e9d24ca71aa75225225527e53c652b46129d7a53c89155b6ff2c24869e2987524ca7275221fc91689124fc7facc6dd3c8917ad1a394f14c890d6d14863a7d)) (k 5 11 0x344bd06d99da24aa425997b1d04ca62d56da7e5ea42750b32dda29f166ad))
(br 78 (k 6 10 0x2b44cd274895acb2e4d713351e2256b44244d147db689966d50c9234952064225c9f2e49392eb76d8bfa7ca7d1d3d5995a22d272048d355a2c1) (br 75 (br 96 (br 109 (k 4 7 0x23d3f3fc7fa7eb527ca38ca9eaccb793eb7) (k 5 15 0x49d4b44c12641a048b8e9564893e4a99653893a7c936bc8455cfc29d8d908752b52ab3)) (k 5 10 0x2dc294bd48a3a56b2cd704cbfc93d3d3f6d966d50d73551d5e93ecf166b9)) (br 147 (k 6 12 0x1aa6596f4925292973211973f166a488e8aeab256426da7e32cab3089f23cd72b4cb2acd62cc6da4a59a7c89aac8939855c844a4ff4f996db4fcfec1) (k 8 15 0xd72224ca7c3251e41835b6d3e5395647566c11967913e8e91d60a1465a4a6a89f20cb315cab24ca722582910b923ca52dca76d8dbb88dba98dba48d7296c1908ad255210db2ada24ca7c1cccb4f95a53956c19f93f27e27b05574555d52d227f085689b66b93219e59a668ea8ed135e22568b36a8db4864a3444cd4744d666db54478fe7fadcadab86712142e7c7f09f2547d5b95a1fd4e29d674b1666b84f1fd4e558ff35d6f7b0932547d5b848a556655dbc2dc7f4f95653d8c52d666b9425694e559b7576085fc9368a7c6755c9951c9128ed51664f94ead14e55b067e8b))))))))))
  · exact (br 133
(br 84
(br 86 (k 7 14 0xdf2626fced2921c5b996519bed122651af428c57d4649aa6a1d2d59135454e298a22cd2554e276af932cd0f251d9d973f1434cc773fd1f4396e4792312e9544c9d4d897658911d546c7146499121028911e7fad4d124d0eb3) (br 92 (k 7 13 0x25c28d334fd064a49fa25220ca4da32db29644a333f524ea6bcb424e6fcb5b6a599d0ea4d51df4b08db9c899cc4a9ce6aa1234dcb4b26b88ca0cd79ab34106a725cca6b9229aa8abd2deaf8fe36d4b1fe4e304abacc2ccea5ea6a48a046dd1d4648dbe245115252f1d) (br 104 (k 6 11 0x6ba8eaaa744ea3e91df498b224e92714658b1cc1ded57aad7417592be9191e53b152ba9882aa624d14a659caaa2ad3ba385b96a8918493489af2d0c14a8b3a58b36d93331caaad50e1967f24d471d) (br 140 (br 107 (k 1 1 0x133) (br 89 (k 3 6 0x22c9731d2d2751d) (k 7 15 0x235656497a9aa3a2f4c12ca9c658cd6498e7112e272cd2c4a34ed133fc519cc8753a0c0ea96b353558a3a5e96e274bd47596890d23990e475968f11d65a549f9466f93f4d51d27592558c94758e4757a9b))) (k 7 14 0xc74fd3518e9f8b1a4cb49c8bda98bd3366a9f99d1957da4aba19c832459d35cceaf3a965e5a1944d8e9495f5392755d0a2c09831dc2896ce54735c91476c232a88d751d4b432c9163b6331aaa24968a7acca52e6cbd6d234feaa65d4f0eaa89226499a9b5cf2228a4a623554d51d3370a12371685512c4c1bc863aab5d51431d36cbcb66295)))))
(br 99
(br 89
(k 7 14 0x5126446a9aaece45197e4ac749709544cc243a4e234b58a92ead1124d95a15b6713637e0d463c895438c93044c9924f17cd11be267509ca9b1949555475832b57eb388cce5551d4ad8992a9d0fa1e8da6893a2256d9683ca3c9712eff22c4792e458f28710ea556992b1)
(br 86
(br 81 (k 6 12 0xa532c9544c3da7448a2298a6a0f64725eaa1f4812544921d1a3c8818ca24379fe494cb11f13ae836aeadf3fe6a57d334de7eb10da3da462a93652b244391e358f623d3ad1) (br 77 (k 5 9 0x753349515d2318c1a2489fcdf8a94b132269d06fc554d296266b) (br 61 (k 5 7 0x658e2bf2ba2fe6ab38ff9fd0c9aa7e25ecf33097668259fd7f23) (br 85 (k 4 7 0x47c25ec68898cb1d0d3323f13) (k 6 15 0x52a2c2953b21d16330cd2fd164390c4388f2fd171310e2652e17a5d204991d4cd25ca512e874594d4303797e8b23e2691a865b10e488bf14d160da912fd1e4b98c4396e4b847ccc479676fc4d166b)))))
(br 104 (br 88 (k 4 7 0x9d2ac4e91e8a94a9a946c9) (br 58 (k 3 3 0x30495226ab) (br 100 (k 0 0 0x0) (br 142 (k 4 6 0x2acc12d4b717e4aa74254651e522a3) (k 6 15 0xb52accaa9aaf84e8b43f2ad5f488a344c434728e2f28e4e8f44b1225909d13b2d48d8c4c52d4a52348d54245566096e0b248c4d4a48d33157134e8a527465a454739))))) (br 101 (k 7 14 0x17e912645cd3525d155fc398c24bd55228958444ac21f4bd11230a2abf5cd614889133cc42c25f92c2f5122c8bcb3a265fedc554bfc8a27a911232ac25fe6cb08b232e352233c95190aaac291132669d467448990fa1e99a26a5ab198a33390ab28c97448913e9324aa331d) (br 74 (k 6 10 0x28c7fa3a25d22b73247f2949912289932ab1234898228ca52ac1eca5185464da45123f891a668b2ad62bf) (k 7 15 0xab2d49903ea451d3264aa32741f522b1134590751fc9d3e8b7649329b16e163251657e8f09d48891204ea262b5294bf2c5927113a6489fa8cab60963190a6d24db5757e29414b4926aaa4ce4a89a8c3356a5196e5ea6cce146a1d24999bf250b7444b29b8e8918ab89946bf4887f91eb52f4ab28cea89))))))
(br 102
(br 94 (k 5 10 0x4c8b15c899a9d124a9964da0c4b54e29d126592a262a35c9d4afa4ea597ed715da8ac260a331d) (br 109 (k 7 15 0x35e628906d57481448a355d062329aa267265a4a495196bac45294e3ea32419466bb24950cb35d12254ea3c902b73044d92665848e7eaba0c969d51d23a9ab254623a64a8cb7998a790e44a8c4d4fe43a6cd72de4e2d83f91243a8c3f8be9b3988526c8910e9523496a64b10da18a6aa716349d464692a4daddbeb9) (k 4 6 0x554569c4b48e3314445c95a3190e812e2c9)))
(br 111
(br 109 (br 95 (k 5 11 0xa527422d4e4d93a4c94a5cb251d19c93a3e1328b1ee46a18b126c6b2992691) (br 77 (k 5 11 0x1fcea418834285391e6d48a3a46ae45ca3ac925c13a9119c832889745448cc4ea27652b7) (k 6 15 0xbd17ab11124190a4895508f8c912a7d1c96ce51d16444a454628c912344488e952c4a55bae428d7249b24c1095244c9274bd2c54647926d1))) (k 7 13 0xbf2e4918d6318e6569565cac4c90755195610e832929ac754e0d64e912911231d5f858a8a4ca2c43972a30f246a455abd0f6244c92b49d10ebd15a17912a4ac546112b9564b1478b7305260b956a92b10834592251add3616e5c8c69fa8d59304b15586d57c8fa522e49551a86898a591a44672468aa6ac924651c757ed1))
(br 81 (br 96 (k 7 15 0x1492e45ca769f9d48c972210755c8bd675741f692494d26720c5fa331d32445a7e598ae9f455294b99c8952e63a4fcb32dd060568ea2abf2dd22d11128c84493448a548368844ce5634749120d72db11d8c92a68922bd) (k 6 13 0x4949fa6731111474989651211e9f90e755cd2496a7e9a89fc544f1cd63554ce22ab385ecb2e63a2cd922cd4b56b446884453640a9eb929a3691a893a9a953cd18e8cb4743fb449933992db0eabd)) (br 90 (br 94 (k 6 11 0x2fca72c43386d97f276b9495d43512e7d4dd1348a3a8911644cb39392f250b12ae4e9f8a4a6e89a6cb12ad16d1) (k 8 15 0x670ea8e95a45a1c9a839a3cc193a3f1315a49afc0ea94a44c13259d3e935468589f69a2fe5a4d430531614faaad34a69b43f92ecea34a6a6a8fa751d44859c9c35d7f3325e4a14e1b5367f5cb6c2acfe1564f1fc3feac4769642e7d931577b2b69ba276f13655d8c44e67574594332c8b2ccbf2ae7e2dc998e636cbf59dc58f171a695a8ae1457d4fabaea48d7f2ff4712331a6d2444a629194a59cd459ac691cfe4ed1)) (k 6 13 0x4aa457eb117eb09124ba74a513239ae4398929f85593aa594e58a26739991944c8eafd3f458374e4b14bacc4b8974fd4e5589719d1d59af42dc935284764ebf4fd561cd66d1)))))))
(br 143
(br 99
(br 88 (k 7 14 0x12757d5153c96a556d07f2a47fc9d514492a38cc4aac948aa7296c6420d2a3e87d44a4a8c8899c992b30634653e15522bf1152944ed07513f8456ba1f6528314ab35b9132cd3f9396754e32ad13a556ba649555688ac64b75454748d29a6a5ad1) (br 78 (k 7 14 0x1b6519278999a478a326c91474af9649f5f92559d1320d66892be1c4913064a7d112534a344d234d8c11fd7e598bf324c12ce4a9510e518974559a49d7e49e260b230ac34124551c28aec55232cef61462c84a94d9ee216f13a99272fe7ead2ce51d1b5341648d46d0260d2451a37675f8615247166c64465275449b5192a232468c64da8d3348cb35f92949e26d1) (br 63 (k 7 14 0x9123c9927cb72a44fc6448d1324689cc56a3254a8c86690e89cc420cab6690f1954a6c0f643a3a9b5493e529829512a438cb5ec835b49b264a9899535ed331ac631924ca0cab668970da4b93f232949b266919eece25487156cd9fab491a2644d564756a48d1356afc3188732e66398734a97e156b726d275ee26d1) (br 68 (br 140 (k 5 9 0x13917a59a0c3e97a9f0b332e724193f154b4a097f408c260c745352d9f87120ecead) (br 147 (k 6 15 0x122a326ccb1cd134cc8e91a96b448aa4b7b09127c7551875218a3334a63984aa8f0689941b9d74c197e99b6c336c6c9ae73f24a204ff3a8955d4bf8eacc4aa4a89a7ead) (k 7 11 0x4752d55525254cd1468999a44ea66d8952b525b3861182df454cdbdadc2ac9b2cc96a5459d8451e3ad10954399aadbdaa46d94666a2a21cab27ca9ab4d1468e256cc1455524c54d2e6a9c55375f11d336aa8aac2a68b9aa655a6ccb2ce4a2f4cd536624754d235a2555314955b51))) (k 4 9 0x4947d32c4451318552389024cab4d1)))))
(br 102
(br 94 (k 5 11 0x4cc1f4bf2e49549460964675196b471465aa671d) (br 109 (br 153 (k 4 4 0x4e417a8c5cc7453a4ec9) (br 147 (k 4 7 0x2f69fa8cc9a6da332d13) (k 6 15 0x2b747474c91621467f2a4b15c89b5a8a354d0e498b94a8a3255566585899248d06a3a8d4f3f1936f0b1518519fd565ec9d90ea353858a8d36df))) (k 6 10 0x4ce8220eb35528f65272a3c5451a32b79be93c7441e766f99628f5555a5b3f23a9689da8e91d567f5d14b37d23aaa2aa393b37ca3aae7f53)))
(br 111
(br 94 (k 5 10 0x3042a4ad5393a68962a30a38ea4b7b1474947d2551d2b54e4ed145f87736ca32756e4695291) (br 89 (k 6 12 0x17e6d9a3191736d09544d3b270ea4a6724195a524d18ea2a3064a10a634a46e2748524dec2a2d1265194e8973052644d4f451492dd1268972418b7539621b6b93a95aa3) (br 104 (k 6 12 0x2dc5b93a5296260a4c8723c97162bf13fbda364fce65ed3fb18b7304b1a9aac488915c852a627f4549d648b956889ab562a3) (k 7 15 0xb3a96a7296b92c4ab3044ed4e5b9564993a6096349131489524a5512736515c339348e984419365596e48ca344d4e751ac3e91aa68ce1f52241d238ea257224424572a358828d4eb9262a9648ab23d822daa896f7360cbda7f231929dc4d7edb))))
(br 96
(k 8 14 0x12a48a8c3f85a88ebc9fd46b920c2e64e51927949329323c6d89392e930b94f922a3146db68adc23b336da7e36c6b44d3e2765ba8c8dade93a6696c4d2f68aac2dc7f0a2949569d1569368839ccc998e649c9db6bf04a9ccb927ea31a55228e4fa3b192dd7aa711d5492e2a54611d39ccc154a9a49a21f5395552d5367e5ca8e321493e9b668972a35b827d124e962a31124e926b509d99c9da8db64b939a4cce4eb3)
(br 81 (br 84 (k 7 15 0xb91275c853cce3259d5952c9546527a4c7422495466924656e52519b3cb48d14598852a24b725ab9a4d742ccb1326ba2e531255199691b3f05d44a2aa295b2dd1525c5c9665b96a898e91a2de5a2dd2658b444ecb532cb39fab44748da7ead53962bd) (k 6 14 0x1151cea24689f63d855ed3f9393644d495bb44a49510654fa3b4968844c9d511233fa6d722247d6591d3254edb04752d4fd0268c9d51234ad448d12653a53accbd)) (br 78 (k 6 11 0x26693b6c0ce899392eb31224092e8eaf4546664d915615495353f93a364bb4459ab45e92a8c8b327cb1325a221d5aa9) (br 75 (k 5 10 0x32d6d2dca727c3fd6d24d0eb30b926cab2cca74a93346e5e0ea5aaccbd27d0e2f562a9) (br 141 (k 5 10 0x2935f49d51a6955468cb56b444faf45153fae93f5697aa9) (br 147 (br 63 (k 4 8 0xc63b93ebdb4498d74474a999b6d3f) (k 6 15 0x59ded13184730c92dcda39a4cb122aa4ccc13151c4f16d12db1aee21512045b6d97f71498a3a3a8928e98a4e9215a895cc939f89f58ad4449626896a99aba851b64f97a9f8932c55291)) (k 6 12 0x25a4697a1968924ca78eaa45c95168a924f8a699656d4414f474cd236ddb67e295234c496b45851a36754cad263490c94d89b36c952c54e27d9612d5c91268a66db32cb155cfd527f))))))))))
(br 138
(br 84
(br 104
(br 88 (k 7 15 0xc91234a53110739b681d1c4a5648ea1a9b4227315768e8da6ea993149e7691a5232b474ed299c8352945d9ac3451d5344523193354a6dac286a9d2624ed29a386d5b49f276e25b50d9c85b957474a51148daf2d) (k 7 12 0x7f26cb335c24dae27eb327d0f4b2ba48d272fb6141e3a51c9320c9b0fe8f184b3968b33253adb09d252b8a2493a7ade274ad4f8a2a9f2948d35378b7304c72ac4356ad28ca96ca5352bf3b3fc4c9689a3689f23e3a8688736cab3040d28352912b70d25593ecb3f8cb2acc12dd26a3))
(br 86
(k 8 15 0x5a91e7fa4c892ce4e89b3fb1cd709f458fea72325ea1a4356a5998e658692a91108636b24cb6b85aa9c409067f4d922a3065b5cb73f87f309124e9e49da6a8688f4dc4e91e3fa0d8e4d8755189710d3a90ea31264ea6dae2e21f9314ca773f1270d4d596247612c2a8c649da6b3109346c8b9fd4c98c354ecd16e6b90e5193632d8e5655348d3bb789e127894ec53dbd1e0feb728cd726ebe10e4d923bd23d6f4ee9e26d3f13)
(br 134 (br 89 (k 5 7 0xb16396b470eb390ea4999c538499946d29562c9) (br 101 (k 5 7 0x272cd0fe47a8d1324c8ca0ea71a94a482a49738c89f31ce2b1) (k 7 15 0x1624893eb52f49ca264490ec728c24ebe3a92e4395611ea309a9b2ad6a4c451ac4751313f9224988358a6d9211e932368311344906a32ad6e55cb524461136b15eb5c1d4e21a8ba4ec4b32a726b891d5d7f46d6141d6a13f46e62c88b3856a426d468de5c9891b48d63191467741d9220ca32d451964d727d7a28d6ea7))) (br 140 (br 50 (k 6 14 0xa723cb332cc7196b09832d1345d0db539262c6a75191e098cfd4ea323d03649825598e6593f3fd2340daecd2a2609565998e8d) (br 56 (k 6 13 0x51c9329d914c4b8a633349d230498eab726cab6b98e5b44b9b4b69d54e46cd765b344c5ae4d6da5d1474eee260a62b0cb49da6a96875588f24b5515053531d9a9d) (k 7 15 0x20ccb44d12d726cb33245e82f9ae4e94ab716e4faf512639b54d59613ac7325364d02a93a8321c8f1647526c2c9fe91b5cc96689f26ca09339a9fed75ee140ff5ea9ccb2cd06275514c4ff4b5356b93f9d28e9a866946a72cd836d))) (br 68 (k 8 15 0x2f48d3352d26aa8a72b8d24e6a5a16a83ae6d717a9b2ce924d27ea893f4ed9a9a84f9b4bdaea5a24f412d52d1074d5116b906488d41e57a66a5a5c63a4da4e7431d5366a5a334afb049699acb19aaea6c8e91ab3a499410e4e99ad75c46d99aacc76822cc6697ab1545113c8ca5a9632d4505a55f4652d5ae9cb34505aeb1d7663852a238922c898254448cd52998de4a0acaa9a6e9ca229194b40d078e8b8acaaca468eb0ad730a32b2cb3939114e523d2aa2af99d2a35d4b4a9b366361) (k 6 11 0x36d1324c64ac43f8da5a899b2483539565b98e4fd41525356b996cd16d49e7e638b0e256da9a932d))))))
(br 96
(k 8 15 0xa305bd847741e4a2dd29988a32de32db16e60d5f536330313e989624ba4a3eaf444a3213e649c47d15d4764eafa4a8915d3ecc5196d84f9932709f9391a8925b3127e296721e8964f9931963925112b709991a771981afc2c28927d1d3264e5748113e64c9e622256e0591c53a4697a73149204bda3881526727d32632b31494c54d4756a1f44d3283e8ba4de3a5ead5910ea5109a1a926b6cb56e165a397a9d9494fe9a525618ea5298ad4a4840e4ec298cb4ae93b96e464e25aa520427cd75fa269d24c758cb4403ea5b3f51c656608335d9a5888351c657aa7)
(br 102
(br 100 (k 6 12 0x21d4d544275515fc652508126d465a932528569c47515aa52644dad54e11ead26ca728d6e2957f0d09b5691a5296e434ea28ca5588594e97ec70e286886a329b29d624358edb) (br 88 (br 86 (k 6 12 0x13f54d3166632a08ca6d2324652d4e6b298919a0aa30d2042e3192e32d5061ac2a62a69194b6db3508ca5a3cdb66a26a91a671936902c288dd052d86a4b03) (k 7 15 0x434bd048e3286a4a989fc5f1bdb61fd568306d4186d868620a36da0c9e318833b826e1a83106894588dc366a136835ea9c32ada98a4a232a736cb78690d9a98f390659c97acb17360d1324e8ea08c6918a09f4711338ca0f4906236a2531435b61fe478a3af90e55c346dcc66a2627521d3540851d2499a5a32db48da6e91c35258184da257ad7)) (br 64 (k 5 9 0x9d33a3abf16ad7131a08c75aa5a43676438ea26d2743532ad) (br 136 (k 0 0 0x0) (k 7 15 0x4d56586a4a8905a94adb2f553b88671d4832b53213fa3aa6892885eb5c832b66b311ae0e64ba9c990bd265129d0daad20829c992751d5e8bd436c298a24a34110356a3a0598ca6a8685296ab4bd449844351232856a24c2690a716e259063694e892fe8e1b43698e31ca74cc3486a625918f3513303568db6b8ad8e9c45690d448ad32e6a6d97a79)))))
(br 111
(k 8 15 0x14a4f89a937132264d8d7590871d50248a8d8e27c4951951b1d62ad15aab09f58992093449931309b51e0649ac55ab71122271958af4113459464eab5929f9b6122db15ac95895620d1d2b4892c57aa70b744ca3448a32949d638465252958e5eab44c56ea4ce49f58acc2dcb309bc1a74931065b9567f51852adc569464f91252b1c4e9264291252acc5195abd8984da75190fe48adcbd325b61f5851940ff5b0b731cfb371d936277492775f36e261947d38a7c544aa3f8c89f496a6ca54c66e16c7912665898baa0eafcd529544e2ad05f4ea9a26ca55693717cb7368e2c958b44294ce19da25e898ce532589232f452672a397b2517b311272dc895297b0d071b48f232b452214ad1194714953114f0d64849ac4992265e8da839129107f49d2687294b35684897a4cd250729281a0f615b4a72b63abf)
(br 99
(br 88
(br 86 (k 6 13 0x23c9d07a13b3b2dd2522c4e97a818c8ca7d146ff2b635a6644d831ad339387f992552763222297388ab3fa1c22c971fc8f9d85a1fd0eafa942de8296a4ab69411952d0fe9ca1e6291) (br 101 (k 6 10 0x4353122420d23ad8b7465273591320d233f91b99892a326b56c7fcd90d49519c6a7c4349d5b90d9aa3339) (k 6 15 0x44a2cab0fe913244e82f88b5a9f48710e9d204972944b4aa894f85acd551464b79c89d2ad393a8a364b4421a92c9c652de8e51cb741992b3)))
(br 58 (k 6 12 0xbd2cc4e95a6588f4d96ea317b1567f27d4f4d86492268abaa4d1d235064e344ad1bc8f27c7f5bc4c4e8888fa48a6d6a1368ead49f449465b91d5e91edb) (br 78 (br 109 (k 4 6 0x27292936475255fa24c9) (k 7 15 0xad26ccb294bd119569964fc6f5986f59c9b6891ea30c63f936224812449916692266d1b08e21a2308e248e44fa167475fc26665b4489585412cb2339326322455a174888e3913264abf282388ad488b3408ad4e48ca4e20d1da219656c65274c8ad4959313)) (br 53 (k 6 12 0x155110ce8ead452a44489068eaf41fd2226e8988ab432d122255a61028cc24896aad26d126917e0de8944cbf569c4294bd2b49b44a0440c9b27d7e899465b9135a84fc4d5ad115a4d9b65b97ec9) (br 48 (k 5 12 0x4cafc89992ad09ca94ab27c915f96e5e96632c51a944696e5594b1308d46546692455a145a289) (k 8 15 0x2fd1313e418a32fd5a15b199c8ad8ed6c0a4832b46d245464c4d149cb717aa6c662626db74717a469a2419662dd274d55a2fcdba388d2b54d9ca3b3307b568e665936558ab1cc4ca0c8f14a55a6c4cb2e26244489ec7326c3d932a5226318e646e06ab5f891474c91228f20c9727c44aacb732db67f1132fd5a28cb322651a22ad449060834495b31505119c8a336d022fccb09b89946ad4882fe92898e87f53c529665aafca3688db2dd924309ac4cdb988b58884dad4cb13e8920c106871a46d44ab4e20a55f9664197a568aa89408bf44ca32b5a22b48323cbf2dd924d0ad5f8b72fe266d8438db5a91a5e9325199c2d5a29117a830fe5f94624626ad0bfa4ac256c751236c832dd9257))))))
(br 90
(br 86
(k 6 9 0x1a4449c5110c63a8892cd0e2dcb33484d61a92d64fa8126452d162264e8d92e2acbf81902910b727c9b35cb3a586b9967f26d461fc48adc9b27e26d1)
(br 104
(br 91 (br 81 (k 4 8 0x1134a5376b9fd1d3243594a9f) (k 5 15 0x15344c9303ea2c931ec672445f4f94a55ccc3a8b6499623fc9c27cbf89c6c55c0c97)) (br 77 (k 6 13 0xaf9c45f28c51d3552e4e81a7e2cf4d60c939194d9dd242fcc446d233a96235cb336ce30d1665893f51957370ab488ea9c9922f53f13) (k 8 15 0x4dd1b0915f89ba26a3245ae226db4f8a344d1d558868bb31476a27f2c644e663fd2e8d86597e55c6caba9698a933b41c59c5fad996a4ccc65aa6499573723699c4cfe4cd1b14629926a9a6652d7b4ce267f238a523ccb2ccab0fe9715c4b9566b2244b9165599265ac4e3351355353ba48be65a6e262a491b9ad1e262929ba7665a8c734cc4f8eb133f8a32cc9ac4d3314699a267f0e9130cb518e6899fcb3158ab1a44fb5c9994d4ee92b0a1a9b8d727c75899fc723fc96a66a8a6a919ff574ec28cd64bd351b3182277f5adb69f2948f1b69732c89aac44acce327)))
(br 134 (br 100 (k 5 10 0x29c35899194415192741db623c9f89cc453966811964994e9108f29e6223ca732ce2b1) (br 76 (k 5 10 0x2453927cff0b226afc8da9e9faac8923c49acccb) (br 88 (k 7 15 0x27c9124e4da72653075126aa6a4613e7d23ca7a393b9c8ea6bd24288623a8d21ce445b8a4a4a62c8a723516e4892e4d91e24d7e2dc936590436d4e28cab26dae3aa2423d3e206319fe91a6cab6b99671) (k 7 13 0x9aa4e9ba52c2a46d71d48984126a51a3a52546733109f2f57e17ccb29db64a449d03a3a5a9cd8494cc62643a442464499653b6c872c298c4d227109b32d22224cb2cc9f389e419c7544848cff51a24a76b96681)))) (k 8 15 0x26c5909b274e21ae408ea71589922cb6c35cc93891e1c57f030e288accbd2a24743890258a22d703aa6a5a0d57a91ce9112691d1352d3283aa72db2f50316491928bd35d7d4e70a2669d235394951d23a92af503272b3b0a24535114952224e92a46c224a89408e2b68bd09f35db6536065ec94819036d589f427cc9264e22447517e4fd534d549589029f3e9664d4c926489468b749d492cc89968489136ba257b31))))
(k 6 13 0xa4a269295a272814454a27d3235da248afc8991b4cd231fc9b41ac427c811b4355692544d7e6d88c936b159b244649b345624eaf42c48d324831ddae9d93e378891dd7e59936b7)))))))
(br 148
(br 78
(br 104
(br 84
(k 4 8 0x2ccb1234c913e24d625699255b5c9b16287)
(br 96 (k 5 7 0x29a8eaaa25e5b43169a6aba9694baac9c122bf4bca3b68bf52eaa8d) (br 99 (k 4 7 0x59956a325444a7e91966bf24659c4c4d4fab1) (br 111 (k 4 7 0x1363eaccad3241fca31189eb109146a5abd) (br 90 (br 88 (k 3 4 0x555354b4bd) (br 75 (k 4 9 0x1f4551cce22493644b6c87) (br 68 (k 4 6 0x554bd28f4d4b51d2aa25) (k 6 15 0x235654b4b226c5232d936d16d3f91a4de641548d2c8524f166479ecbd1366596647855474fa56992390fa4913e5591a3d9c42acf691a0e91)))) (k 3 7 0xbf2acb12f47b224b3))))))
(k 7 14 0x99137714d43258e1276bd558241c9b54a540fe411c582306b132238a229126431c8238b064a7d0bf2cd8e54873608b51c45e96a9116b113064a890b22297a38d84264712c491a7e2ac6f448f691162550da489124cac26907b48a2258a1c9b6384b6daaaa82b126483936c920e916f8915a83c9a49b21d52ad))
(br 83
(br 96 (k 3 4 0xa916654cfcbd) (br 111 (br 94 (k 3 3 0x50531152b1) (k 6 15 0x4da4683c346157157496a3aa96da6a122db4fd3e324db48ca1a4642c1e1ab91365cab4ab0e210adb4d5725691654ac43da1a5492f4ed232a5b6b71075cacc245729291348e1abf)) (k 7 14 0xdb31aa52320c4bc5ec4c932ce962c5119c90a4c52f24c7b2cc2c61a4aa62a2cfd528b1312ccbd172a99f9cc4c5b64fcdb4c5522f4ad2a5162a4e7332628e95a2b55d4fd1d5497b1b0db1acb15aa5c9888d64a22588ad167612249509bd7d1b4fe6b312bf5517f4be623d92e59a460b25ce1489123612b67f0d5497ea3)))
(br 73
(br 111 (k 6 10 0xa32b4ab1620d26d25d5a44936b71322456248c48c355abf046a5aab27ca968a4ac10adbdad2a2936b3) (br 96 (k 7 15 0x11d5748b0308adb2cc9687a46aa424e46ae606549669fa54a68ba12a51d54b6b52ceaab454682ed54522ab5d1e83db484893e9cd356a0eb6d0d4a3a9ea5a86a2a6f558e8b749c54a06a5a7e93d1c51af6b4d746d9469796b44aea7ea6cc41c489254b9819b625d6725) (br 90 (br 136 (k 3 4 0x9aa4aad1a2b0aab2d) (k 7 15 0x32c9b17eb92252511654ab42a47f18d964f91a4fd362279911d655592721c9b44cdb5989b2cd1d0f4911229f5f85fb2d372471317c898ba5fa449b5bb44aaa6a32848b469a2e2d18e8d144843946d1568a327f4b86a4b5126a92893d1d9b24f7125ca34fe1aaa8d1568aacd4b7c369b3113e1f522b1)) (br 84 (br 89 (k 3 4 0x1335149710e8b) (br 91 (k 4 6 0x48c9797717e068dc1c9aa1b31) (k 6 15 0x1930be3a95428ece979687a268cb2ad7b2a23aa8e1a0b68925d078e89716c9f46ae48b0a344d96ad03d6444b9172d68ac42b596439464d9b6c9))) (k 5 10 0x2dcbf15f59d2f5fd342fd135b1133f16f231ae27d6e7b16e97)))))
(br 162
(k 0 0 0x0)
(br 63
(br 68 (br 96 (k 5 9 0x27e9a55569ae891968b58eb449dace054652d5b636ea69fae4556ba9fcc525) (br 111 (k 6 15 0xdb20d3e5491a4c91e4b89da4adb445562a29da4a9f47546b9041a7c8d28c975c952b71564693251afc5c9a236a5ab109f40d5641946ad) (k 7 12 0xa0a469fae4bf12aa6adc368ee26c1c49956c0d161464db5c6710e91475a2136d719c1c4b986a451d6dad4518be4d916226b922d56475b6568d15882f9ae5d134ad20f1d658d746d3161486adf235baa42c5a24a8ab4d97e0bf9da4e89a4455196459f42ea2237a1d5ac7))) (k 7 15 0x83936b92fcb4cc455ab44b936d10ee5f86910e4c92a349b448a4e43a5d5a08c4f68b1c6884bae4b734606a321a434ca2ea9a3e87d534350fa4797e65989310f43141c972145d1b4711a5a296ad432c9b8683266283c3535688bc8e30d21ad1c6aba20ed196aa412abfaaa4ac1))
(br 58
(br 88 (k 6 14 0xb70a3245726497a215a2df04f8be9b868fa26c8b40cbd448e22f51e658db2accb2dc9b19365555a2b50ad939a22a8df1f45f504915b8e2c70c948d5b272a8a82aad1e1a346ba5e8c8c365aa924ac1) (br 96 (k 5 10 0x6d235a24ad3428d1a32d744aaf52547415293c0d3f5cac32d) (k 7 15 0x6597a914cc4b87959898a1a92cbc5f4fdb640d1325ea7b6c795ba4688ad42dc8eaa5725995a659314456aa3136598d239856d3c6895a9f23e265190e2d5b6c70488b6db2dca31229f21a46a5a8eaa5722a465235a25998e2cc8d2a57a4c95adf)))
(br 53
(br 68 (br 96 (k 4 6 0x14d2f46badc27da25fd0c51a264a8db5ca6327) (br 111 (k 4 11 0x4d92e51ae4b731c8d2f4992c45b91aad) (k 6 15 0x2fc40c688ee8d4352d2f5ae258d1444b19c8d12c90d4b44d8c6bd488bd36cb78e95ab50911f46f57c3f21c8f27d5a2dcb52c5a218c71234a35f89127cbd16e5197a39a553125d36c7))) (k 5 12 0x1a21e47d6b87a25a7264922b510a4b946206b92fcbd2b522df12a122ad254bf368be4bb1cc1))
(br 48
(k 7 15 0x93a6ab92fc5fadc2b456adcbd488da4ff1a086b92b4b732d4649cb34fc5b996a317868cb5654d456a3b554c666a90524f8712352a10ed1244cb549325e85d4d4b71a44a97e9156b1c2ac792149925c41a8d722a56e638ab28d5a15b27234b72a5665fb7c50d2796b0a8e8a3aa8d74a8a08f72d1957298a4ac124e2a96e122ad2541223ed555a92adc551c4d1638d12b4bd4b5be1ae48c3468cb4bd54982b1)
(br 43
(br 88 (br 96 (k 0 0 0x0) (k 5 15 0xb9224d10834453932491a7afe1f8beafa7e5fb1c28c996b922b5059c9c631c4b756992df)) (k 7 15 0xb72fc8d26428c9b46c33a5da219cd73886daacbf26d22889759895ab50bd2d46592a4fa791d244ad5f94359c5f36cbf9f8ad2ccbf37b1c5b97e6392e5991a2dd272cc8d5e9322447156b7c2aa39075a5504688be6b9732d2d56e344aa106ab254e246855946b71c48dbd8a322d3f31cbd25499af8899464ab4448ae53135e4ec1))
(br 38
(br 88 (br 86 (k 4 6 0xf244a8c2a8550f4d23c97ac7) (br 100 (k 3 5 0xb94945d1f41e5470d) (k 6 15 0xb7304a3554cb26c6f895398a937d1160d0e4d9729f042a0e5aa68fa86aaa929733909b28c995a84dad52e017d2f3336ca326cb796b45311470d2f5524b582d7))) (k 7 13 0x10d4748335cad18254af6638972b56b6f1825485f0e47d2f58e2347b4b44b164bd2b56a10dc1b32a0a8c5e95ab517ac717d6c2b5be5e98228d52304a92f4ad6388d1947b264bd1524b1a2592b56b470a697a8eb44c1446f2b095a07b60a82952b6aa444c192a6333))
(br 33
(br 68 (br 96 (k 4 8 0x28cb307b235464b952d14c525) (k 7 15 0x1670352d3f13c730ca5ea2d1b16c8e91a5e95a98ccc5988f4bcb32fe069f88b1ec87999334c4e63392f8dad4488b627edb21c6ba4ab15aa5c6ba3a568b932c8b2dd52a305f96ad1488a3264ce345258e93f1bd0628d132fc37a1c9f954a8a765b9a4469f55ac70ad638adb4946df)) (k 5 9 0x136939f45a9794c55263c34868d73264a711926bb442448f25d8e37c9b51ab4b9))
(br 28
(br 153 (k 5 9 0x5546096a638d1495313ed3454ab4bd1825a9525e98e694b568c7468ac256aab2d) (br 163 (k 7 15 0x172469325697adf0914b48d5061a88a4a989a2c711a5595a598b35b97aa91a2928e2568ab2fc8f1ed2288ad457553aaac298a4ac10bf28dbe0f6558de46ae4c09aeb72f552345314958e26e89b45252b47108f5592e914456a14d6daa6b3d553149582070ad2f4bf4898215b034fd355185eb7cc1b491b25c4ca8d6a345254c58e2f) (k 6 10 0x6897a56a4493932c125ca92364bad46db1c2a4ab2648d518714d6d225d6a24469638a6a5a8ea8cdf1223eb1c375b)))
(br 23
(br 68 (br 153 (k 5 8 0x25a8ede56129a96d54a096a38a22ad17a60c9531) (br 183 (k 6 15 0x40d6348c835ba869170c19d6e46b040ad48b7c4f5be352725ca911e5ba068d92eb508358ace4d97e899b6c7) (br 193 (k 5 12 0xa91b72757c146df2a4b517ec786b2257d43bc91b52eaa98a4b47) (k 8 15 0x12748a6a54b322a4f646a82a312eb51bf690712066349d22a0b1c15a68b7cbf4898217259982a90f6b726c8d51828d6e1f46d505362b4bf38b7cc1b490346c9728d6a2fc5fa44bd5058f47135235465aad2245416395d0a35a95249dbe244bd5058f0d1a256e444894b46d4646d6ab498ea0d548695a9fb2aaaa9b314968fab0c15a45ba8cb55c9615553141893c355d5362637d4b9ba4a0a95190655a445196a65506b797)))) (k 6 14 0x2069297e5e8ca56a4468b1c9b9138198ea3136658e268ad4388c728da2a93044d92e4290626c9720edf830d12e4aa31c852d4c1318e22cc63b45535b))
(br 153 (k 7 13 0xd107125d5a92a6268b1c92ad492b040976baaa2aa8e4fb465a9897aa916e4687d29b85495552e5312b56a2b52d2d56123ad123a5ec95316385aa831d4b4bd235276096125ad1615654d49695b554c5528908d2b51211a56a256a22561495312b58e05ca4a2aadd438190a93a258223a4697ab2a6a98a255225) (br 183 (k 6 13 0x31c63c9c449aea9234244556396a608d14c55217a569625fa448b1362556e93b1c972aa31ec298a4ac10b12f522d8af663aa45ca6e535678989792ad51347) (br 193 (k 7 14 0x49c7121a5ea5aa90cb379271c4a96da4688a243e8d24d89b3792e2ccbe4185edbec3a361bcdf36d138197ba5d545554d5babea1de45763a61d4baad8426cb32fca36f86fa6d8e48cb341d525ac3431e1aaaaa7310bd6f96a8dc951347) (br 13 (br 68 (k 8 15 0x2ce9daa4712345496a63cd49a9b688d7c2acbe36f2648d359dc9c16a9186abaa68918e8a9d791a2d51d234ca5ea83511825a8b537cc72fcbe17ea346c4d946df2266d8fac725d6e2ab2721b431a298cd6762e75f2c68da5aa6d0d35b395f4d5439285e8b53292b791f4ad0bd688e2a0c3486a9aaed842a522a0d548dc971a15adf136c72a4b52345a994638ca5aebcbd506a34716a36c832ad2228cdf3d88d5ea822447b6654105aa46a238a830d06f488f65eb448eaab91346b3ae29fabb6121aaaa6a9fcc46fc968fab0a332c832ad2231c8dd79934ed67497322a57aa085a92527e65af0d23789b2ad3e911a260af431e1ac8aaa98d068f97) (k 4 11 0x2ccbf344c6c7304b537c5c9a25508768aa471)) (k 7 13 0x2fa4a38b7c38b1c68ad4c109b869229897aa913625c8b1a25e97e9111aa36f85ea457b16c1ed725891a5ba8d522aca32dcbd162d12fcb30faad63893abea19335558531495820ca3d97ad727e8d99c989643c9625fa44ad5aa24214716f8ad6390d5545d574bd5496a60859c9d3f40d1b17e5995ac7206a1a4641966df0b55b93646a8c5061aae8adaaa3aa929a96a3a92b051225))))))))))))))))))
(br 153
(br 83
(br 96 (k 5 10 0x4b5654ed4509f8c9528eaf44be328996e51acc324bd27e323f8aba0ea1a5f1946d11515533f) (br 102 (br 94 (k 4 10 0x4c6468ca4a8d916d71648c9d51d) (k 7 15 0x649c461505112ac51e3291913a4846d61a0a92988c99da5a4ee473faaaca20f2f2233f3fc8ca0e56a22874ed5f9aa3aa91623891a549492a6c24fd312963226b1944d1d16475448b7324ab2c516445254752edb)) (k 7 14 0x5697a8eaa49f9665e9351972d2f51d549cc2624aaa4e6851133d8bf225b6195351072d1925b8f641a3441ab46dc75527f1126495a4b4bd474ad54a2c2b51d548892a5b6911192e4b154966112bd2d5b63592a9704bb6cb3449925685e9968eaaa59a2471254ad54a74474b1325b65697a1949fabf194c49525a8ea243d92e918cb46d2d445234be7e5ea62ad5497ea3)))
(br 88
(br 150 (k 6 11 0x81a9a9dadc9dcd497c4c60da25ca631115a5fa0f2527e6da06334b9494a3306a7d0ca4d5e8ea986baa481b1ccd9a8d72b65f19) (br 166 (k 6 12 0x34444af268973a4a621cd8336e4636e4a8db1c5e92746d236891b44eaa24ea1d251b54e6217a6bafccb2264ab5125325b62b489526065eb3422692b6a62929494c57e13e64c9d66c1) (br 146 (k 6 12 0xd73245b4913257ec71aede92a2336d36b0427c932457e65912b507d5a97431d7e5999631d9d4aa0e9d09dd9d1363ab427e7fab4c9639b6cd0c6bd) (br 178 (k 6 10 0xaab1caaa4e98ad4c124ea0aa67fa4616b711755f9adb483a3248d1144da29d152bd1922923ea6ad72e6aacd) (br 154 (k 6 9 0x1af195244e95b44d5a57eda5eb1c43abe2cc954e9122257aa91ae9c85eb5d1236d554e57264889b1d5acd0c92f5a2b5) (k 6 15 0x41c2ad5f8db1251aaf3f11b6395231cb9669b7414e53119b3b3fc2a5324fe77232dab893a6695a68c9ca3a7713))))))
(br 68
(br 78 (br 146 (k 5 7 0x31cbd17a9127c5593e63ab463a3266b2c5a98e6092ab3) (br 140 (k 5 9 0x51c66ace89b5a51ee35514954eab652b665c7466822638c22ad3b38859aa50335) (br 86 (k 4 8 0x1434754d1238195259a6aa9a7f55) (br 104 (k 5 12 0x28e4bc9c89cd449d855e69b395f52346c5354b93a37552a2b096abe82ee06ab1d4b511) (br 176 (k 4 9 0x6bac6a392f2750d2d54511) (k 6 15 0xa92ccc124e89b5ab8889dc4ab4ed232f4cd6b66a5453941d2f44d1bbe98d5f622504a094471544c1446ca0d6a392f27123a52351b25e8dd0d35a6a5b49)))))) (k 7 13 0x558ab1d4b4ad2f243c648d344b711d2b64e9a856a3b274d4aa468d12b56eb512d1f51d17f4d81893a4b4d475b62d34d5f51d1572d6892746566c11563a8cb2ccab21e5a4d55a2cd034d59557c8711eab8eaa4438265462648756afe0605b1d5ae971aea332c87549b6cd))
(br 63 (k 7 13 0x7b12d475725699248d6ea923a56a44559966da5c1f5075593e5b996478b744d5a5fad44d55217c7b296066db349f8bf6d883255074f8bf2ac4a9d5a2c10cb8c8db5f848afd2a23acb29465aac4394a55afcc915664c0ca931da24d53f13248c8d0718e9f84a7b25d5a9d) (br 58 (k 7 13 0x6f54c0d1b1cc2a572688e28508735c6f27d528b11d54a445696e2b56a970d71cc8b4f96a4c92e25c8323d5612edb2548b59b040dec11ed724a91e6595aa32066db344a8b31f48f254cb8c8cb2ac898f2a8a32b3192a931da21a5113455a9d) (br 53 (k 7 14 0x2fcab0b718c8768a0618cb74fad48189731aa653579a48636d8bf55932c10ab819b6cd1565ea6a6399611a388c6534a5475359387123ccb1252eb5017d1b4d4ec635f956c117e3c92751a26c76886da6a639c4669166d98e419f4cb9292a17eb52dccd31d5a9d) (br 48 (k 6 9 0x1ec439322563a468b357c9956aa45c8db2fcb3319564cb042fe069a9b6cd0cb182b38c8fa2fd074652a18c2d264669aea92455a23c2563293b046b90ea917e89b1da29d) (br 78 (k 8 15 0x2ceaa93b04c92a488c1c18241334409669fa9248a6a639c460992955f8c183c9431ccd2fce240859b1c8f35ccd3e92a102bf2a4cb648ab2264a9f4a5334819525eb5d83191524c89935c87408e288922ad0a55f9066495a598398c6a592f350979aaa2712923fe6a36d4baa9355563b2707b3896647a356a0be47a236d25e4aa271917e4f92e47d0c5269a8ca3b2760859a94d721d5228c8f3fc56ccb9ca0693afc27ade4fc4d8ed1) (k 7 15 0x12d4755f1a2988e26099b4d1396099a54aac5c8a32dca52cc41aac996092e2347d5a855db45d5f4994b48754832b5c81a8ebf4e48366d9425cb36088b5496a36d9a254d12d4db16abf2ceca11eb712edb2cf4e40d3f206bf36cb3ca88eb0531af84a9a2236f2d0895c6b0451cc968a4a56a62b5a68a92d50e2b4b52a4b34c9344788d10ead4d43fd663da471d548b323c65525314945f93ead5a90336d9b51)))))))))
(br 88
(br 173
(br 168 (br 146 (k 5 8 0x1725eb7c6ba1a8197acd2b2a6a46c714ed4ae6838e24497eb5) (k 7 15 0x4d5233443366a9da7f494e55d5b4b6d3457cbd9aa6ea689d97b414d54d91c3491abab6a9a48e1b3124615aae993753345eb6c9dabe7fe454b9a8c8b730d5f56dac90d4c56da6c9c54cb39a93591cbc4ee725664e98a464ed314be9a48eab1926b11)) (k 8 13 0x6f8bf36d8e51a07431462d9664fdbe818d117c952e5033f9494b4ad1729f95b3134456a7f252a9252e4d11af4918e5ac353f40ce3271b6199554b436d46598a340c4741dc4a25ac93af859c9d31495139d8afa6ec72d4cd5588d9557b350ab0eaa32fc166975ca7cc96f92737c96a4a6d89b3917a81166b3c0d8e535554b4a5608ab1466d97aa71b68197ab966c645551257c932f4a72acc7868db24c64a8e324a93b2ac756883aa72691549d8aac929566a9))
(br 178
(br 163
(br 100 (k 6 10 0x5750d10d92a467526231e1b4d0eb5f125199274942feae53adca33b1669fa0e495355750d6543064e97a7e9ca634d6d92521b1949e763f) (br 107 (k 6 11 0x156af9276d95f9a902819035eb3446cbd9fa6291aa4465b654a065eb0449d134bd1ba4a6aaaa5a2f54d9897154d494d4812f64ab5) (br 65 (k 6 11 0x7f26c4fd236893117d7aa92744953646cb740e0ecb91e40c812f572a7b3459b042cc711fce63e99ac7) (br 156 (k 4 10 0x1be6098f192d5311a32d5753524725) (br 37 (k 5 11 0xfeb9344bd14a3fb04a91a2b531c6d9be5396e4792a638c75994d5750d6888f2557275) (br 30 (k 4 6 0x29a9acc46097e63c650d19a4292eb9) (br 23 (k 6 11 0x689fcbd30497274a914f465725b9236895260a8c48da2b524668b1c46525435361f5665355d435a2206a321455b357275) (k 8 15 0x246819fc975c91148da25eb7c52b04a912540d365f91368ad489a4648d7ec7059aa47f398aa2ccfa1127d6885e9a281ad459aa4df4d8388b70d668345033fb7c4097acd5c9d40ee47a0e2f966d129c63afce63fcbf2cca7528b5434bd2a5360fe5e92edf5c8838fe689cc3456a6f9529b21acd07f6f99ab93a84c5a9262951317da2598a953868a06b52a536166a325d721f45ba4a5aa6c86a9cd11be66ae4ea21))))))))
(k 6 11 0x27697c6531103255ae275923349d9cc9498972b9a0eb3a9ea49a335095464d14e892b6cc766d5431eaa31d3e282cd23293aa5af0d))
(br 183
(br 163 (br 146 (k 5 8 0x4daf493acc5b9ae41d7313ebf35d6a59c34569192dd66c7) (br 134 (k 6 10 0xbd344932dcb317e6896e6b889c9d4b6d89949ad4598d75ac0c48d314d95a539ae9fb344193e3e94a20d3749d135692a6d95124652add195997ec7) (k 7 15 0x1134451b4dd230bfad4c1334952e64e9ba361832737c91cfd3b1be609a32f8c91934549226b56567298d3449e92aad7468949a7ada5693f98943aa9721838d2a68199b6919a45a7f7b292a9d5c41b1e325553191a969ba232d))) (k 5 9 0x6698f194c4649ae9cc94929535d262a6a6e92a36a08b591c34a0a2260dad4464755))
(br 188
(br 163 (br 94 (k 5 8 0x2fb7cc740cd733460491a5ca340d6a28cab35d9a9b21a899514d63240daea9) (br 85 (k 6 10 0x44d314bd2d24b431ae3fcd48991c63946608ad669af192062ccbf6f8b1cfd1b37c36c0d9a9b26226c9f35e3241cc18da26a9) (k 8 15 0x2aaaea1a89b6c4e5314b56ea8903a18cd388df304d73363225a92a2783226a192c86a26db1fd342b2b4cb55117f9fce49f94eabd3555206b1cd6321192ce7ea5dcd8350e4a52d038989ce255150d192874d91cec929252e59a86aaaae8aac652596889c648da9681ad45997e48b1cdf232c120663b369a19b254355525a92b0298aa34dca892c1d3129681af652d69b6aa240d0d8ca874dc18b4aa25a66a55e9aaac648ca872544ca190dc4c8e762e73f41d8320f6350d034dc81c4c9aa4a9ca7f1baf94428c6f9722facd6e4951bafa862dc8e20c8b2cce21163b8da4f9a281ad492a0668a36df335361a2df30446ca386a06cd8c931524afd45555749fa064c5834ee1a91cb55275))) (br 136 (k 3 7 0x9ba87254e52346d35) (k 6 15 0x41ca9a0698cfebe27f1bb897b355645a64a68a1a98d35430b535e4b2f4ec2bf39565715355540e7697c645755943676168a2494ea136c94e4d7a697b23)))
(br 193
(br 163 (br 146 (k 5 8 0x49c304cd9389f6fa96db09b1d4ad6facc93a96669470d) (br 170 (k 4 8 0x1bf2341d134dd3152c57e6f1b) (br 134 (k 5 10 0x8c90331e82acc8cb30a3b1aaea5cc417e6b9472752d035a859c9d395758f4d20707) (br 174 (k 3 5 0x12750e5b492876d) (br 150 (k 5 9 0x5fd24d12b531146ab98e9c95a41c64569a298c8d11) (br 152 (k 0 0 0x0) (k 6 15 0x8db44b91995f4b993a0e9da869ba5e31e26664b98d8df4ad259d063d3cb6dec6bd264e8da0e2f72791951a197359daf2fd4f9da5f19))))))) (k 5 11 0x50d374c48d963262a4a06a0b5e470d21b5d444446468da63550bd6f92f2b4c96696b25))
(br 198
(br 163 (br 146 (k 5 9 0x4e450d3e6da4659b7cc10db649023251656b34918a544d4d48d5a49d192dd66c7) (br 134 (k 5 9 0x46c8192fb9ac6a9cfca518e51acc2a55796a5e8dc1c19b192a57b23) (br 166 (k 6 15 0xcd31e32650a535d124d2469aa4e8d8ccd257f182a78cb6a7d2923e9c4da8718cea4334d732497a3d5f8ce748ca5466ab48ca364651346d9ab9246968df31e32ceb4452495d8a6a68b0355) (k 6 12 0x9fabf274dd232aa27256b7c6896ea927ea4a066bb04c78ca4688cb491d740b6cd8ca4e68907a48972cd074fd562373f29507af88199b1949d135e8336d255e0f1944e7735)))) (k 7 11 0x92d35072cca6a7723276b4a0e255494ecbd91925a69ac4be0e28c8326a9dc0d4354e7e525252933b9186dc64b93469a7f10db88448bf3f41ebe55891d5532464b93469a9317a2e491c34bd6696a48d2f44552a7))
(br 203
(k 8 15 0x2d2a6c9c3fd3741d0d9aa77312372f131a6a1aaac8ca98a931e1a5c567aac6452e6a3fe6e9c94d93a8640e5e91c951124e4459d96891db55d33572a68abc1c2f4ab57ed29da0f350a333496b7cc76d91b5aece9ad36322ba9aa9b2741d534dd1b44523aa913089aac89d3466af64e9da3288cd52d54e6225e89a962265fad4a99391363cc4a50c798acc81a5e8dc1c5ec8c8d838db5139395d63d361a1bea594344e4edb2545a9826fa32bd296c3af68d8b5938cd48d46aec34919312952356b1e4b47)
(br 208
(br 163 (br 84 (k 6 10 0x19db8ab258eda4ac64d116359d755672aaf8ab29ca331d7b0d5743357d8ca6286907af9314657b35) (br 91 (k 7 13 0x4192c83b6caea6a244c920c2256a8c9069a9691e10da6c64772fcb65108f16ca39544441db657525b59275f25aae9a24c50748e1a344c72cc6b20c9ca6292a3296b6d6b10336e5e4793e6396361e9e6fc8e9a41ebe75) (br 77 (k 6 13 0x48c3a94a0973bc346d27cbd329910bd93a7e51cc4fa1d4d744949435354b5a2b50a325db61de0636cc92b516408d75eb3428abe559254b4ea46d32df) (br 63 (k 6 15 0x27cfa479124a9726898e1ccd75f9195472a511136daba92913a68ffcdad649d7c4594675083689225395a5faac5c95a4a8c72b6daba8b592a5a99) (k 6 12 0x2d263b6c6b95abd1695b69a5121a9927220b8e47aacb6a4a86d7c818df92a1a1578c91362e9298d355d2e72516a66c364e40e8637c6fc9e6a47))))) (k 6 13 0x535774c50748c97a822e6a9c95494c52f49e6a496222c69cd36467f15d4353141ebeca8cd2d69a35d562b532930c9434bd6689aa470d5a952a7))
(br 213
(br 163 (k 8 14 0x89c6d1149c88cb491d34b6a9a66ae489a2249ca396a47552725ed7350d67a6858e5a8da72a0d9efa49d39206c5ac72d506da48eaa16bb894431db6b5d34932069fa72b1aaf3b29e44d5a9c93e6baac6695263af66b192261672718e89ac7194466a41d4396893cb5554467f312464ec51aac5bd7c992f55220e51a7f2d4bd3114340eda40d4338c9c98c4ca6a5a5ec8d6a24f312e73f2370748d9a4c52310655946ad25447a7e7faccbf63c346d98e31d4b37d66127274bd07b99312fd2f898c1a193b2f64725) (k 7 15 0x81a862fcfc8ca5e92d34a1ae6b1cc4b1c1c58e9a9dc8c2e99a37d5a892369d864d3531a1a0eb9897d349741e064ecbd919ac668a355dbe28d6a4c58e21a83d0c93dccb498f0358c97a764cc8cfe598bc43686b98c781ac64ee46192c736d033590c49e9a2f92e98a0e9194320ca358d03163a6a772315a893f95c2b49f245be2e30d40d9a48d194355227d6a931192470d2f59a24646e1b195496aa7))
(br 163 (br 146 (k 6 12 0xbf29c8caccbd1539a8c92fdb628d661d4915eb7c20ed712c836d91b4fcee408832b51635d7acd09b3a9226b97e48cbf41d3e25ccd49d7ab52464fc9748ca5569274d5192dd66c7) (br 134 (k 7 14 0x1928cd353f13649875245565192344c896d8a326283a469ba6c51aadae41d4e2dc4c9fcd75fad49fa0e54e6203f648ea5baaeb39d883a6e98b44b355893cc51346ca541ebe4c848a0cab28c5a946a75eaa415b279894a15f2f632d72c6a70da81902b9224ad2ae97dce7e4b51b83851af646cd14a98a7e91891a0cab28d5a4a92744d23464b7598919fd7ec7) (br 154 (k 7 15 0x6392c89b6c5a93f5a53a26ca7224b966aba96881c9ca5c4d372d71ba69449fa0e46d37b5b3649d0350d0744db649d7c4be3293a263231b4c52f4b513444922d4df2f9032d516536a266aac61d032073f4e4b9afab3d8c64686bea9aaad5e325264f3b0df334c78ca264c54f5264e46552bd) (br 150 (k 6 12 0x14f292a7d8c68d0ca4c0c4bd4641cc74192659e764c54f59c3faaf074eec65a57b58cb3cee06263b55568627f2fa9c6498a86548a7972569a327625434c69a555319dc8d11) (br 174 (k 3 4 0x3458127691d5511) (k 7 15 0x2929fb66a1c9d0754d134451b4dd2305198edb44d570d7269366697f5ad242ce32449a256c0e4e147675446dab2a5c9c59e46b9a975524681c6d079f9130d13a9af2750c6495166983199783ac9caca46b3aaf1944e769b8898d18d97349187655735f762c4982334c7b8aa3199c85a98ea1c9d192c6246b1c9d5fabd26634d)))))) (k 6 12 0x4d50d41d3121a9dc8cb9ac64953139a874d04dab491246c96f8830ab9fa6291ae30d247036696d2470d5755227cc95aa4c5e86fc65112470d2f59a4352f13b5661a97c65115494d2f491c356aa7)))))))))))
(br 111 (br 89 (k 4 7 0x4c8b95492e4eb6c4fa549d8e6a3) (br 94 (k 6 11 0x4595a4f91e358f7230cdbdac67fad216c374fd9f62eaea2a5e830971ecb75c932a308325e7527e3273) (k 7 15 0x1cc930995f9562ad9a4c54d48d6e4fd5313c8395a595cc344989fb350651949b88a3af886b349528d493053250e76a927c11d4d57b54d2583a5e8327e3da8cb19464ca9a9dc8d72559235b92324d7edb))) (br 96 (k 5 7 0xbd292a352cb3051af4bf27e3225aa2c651146d533f) (k 8 15 0xdb2d444d124fd0d2b59254a2c8697a2551354c6c59849ad5b63592a971318681cd130d4d5025c9668897a4353125e7fa7eb8abe9dae44ee7e9aab41d572b326288ad459adc8c89b2e61a184b256e3a1ed5abd54a8c83a22a9ae61ed2f536462475127f412969fcc511519312acad17a55d047117a992e5114b82dd125116541184a89a51116e2dc93549c486af6a592f48d119fb25162f549434869c45295391a7f4144636cd)))))))))
  · exact (br 86
(br 134
(br 138
(br 154 (br 88 (k 6 9 0x15923649ab34132434926ac997190cb9d9264387f26d5667854625855065aa89d40fccf21eb296926a5) (k 6 15 0xc90ea66c67a4d92710cf1d53b41d92612e2a0867614bf24c2112671648ba528c331544b88e22c8bf24e62a088341d3946d12812a298aa42d459408d2658ba1b47f5a54aa1)) (br 160 (br 150 (k 4 6 0x29ea5a8e9dadc1d6c2a9) (k 7 15 0x143375cd612a457cc755d812ae6eb0add514f42f626f2f575ad6132c9bc6d3b5b91b32d52312c8b0a75a8c8c585ad675558d9421325d0658923137f1ab09d4a5674b0e56464e5a5675959da7b191132df37ab996b0a36616be5494f51d3b4f63331)) (k 7 12 0x9dcc438a4ea5a769ca4a2a6c29d662272a7a6347262969d492a5aff28e8da4a96c8d62233395872a25a4958d49d5f98ac54b7107158815284466c63892dc7ac4ba1428cac72a142b1255024957129cb11622d3025d6492d4ed5348d4b59)))
(br 103 (br 84 (k 5 11 0x23a44a7b1b4e682a888dd05394b503550814c4ea1acd49a992b5) (k 7 15 0x1032831d4c51331a4e962bc88edee7a9b13b48e3a2aad2c6d1da0d444c4ea2e902da9422049b287424e95729d47588614c481174a50814c636919d4b1c68b1bc8509125aa04499d4b1a881c4ea5094a64b22539631b4767b3511d2c6aa32489174b12866a1626d31d4b19)) (br 93 (br 168 (k 4 6 0x91c74b10974fd39aad0535) (br 158 (k 4 5 0xa14c4b114ac2aab411625594335) (k 7 15 0x81684a14c5414c90e8907144b6a751329d08b204773f83a9267751c3f2aca098d46224a563ac4294ff29e6a4c919ac919a0e345092f589612863a2b6a555585a0e0c3fca79aab28ede4588812851d112c2aab41274b14c91d2aac2d04eb6f))) (br 88 (k 7 15 0x15798b12c0aab352aabbb0b592634129e4b56352d0346e0e555259f9354f57d50662282752664747262c9aee4951b83a478325e93a3696898cb49320e9fd668f790b723c930fe9b25cc335c9c94a92b1e8f6f15fa092744c97c6e6a55485494a51431f4eaafa7625aa1a5d5735a3d6c92ab22464fe3755a093b2e35924e6b51) (k 6 11 0x2044508a4bd0475264c91921331d294c9b0b02654854d491a7f5526a1b48b52b0a4bad33da08a5174a92e4991352951346c219eb2662172750872ac798e9a4a0a66a2a7)))))
(br 129
(br 88 (k 7 15 0x23296dd4ae9033d08ea7a9a4f52d17299c65122ed519885593a5ca87194bd2d089a3a7aa8c6e0e918559767d14f2d67cd46792746e7a8ca945345598f35998439332364436adf07226a222351465354b59e41ccf2954d2267b25063b6a5053a7d18e4ee14934b66a157b512498b0a653693554498db5254f50315) (br 93 (k 6 10 0x6920467a948aa3a5288da968267a642555d5c51d4d58e4e99945535505028913540932a090733e22b9) (br 103 (k 7 11 0x171266535414f65e48d91226a248d2dbd9fc64db48d94a4088f6393a0fe81474a5508389d44ec445931c815c840a747b16b1b31d933514a3a9721726d1fcc72759218e311646d28533190b50dd4e2e46d46d5e6391137cab96b1b4984098f351a4994441fd3a5a8ca63c7586a9) (k 8 14 0x265855353f22497937194ab368f622ca32bcc9528559ed074e849c754d4d4a544ccc2ad1bd08b9448999ec8941d3a14a98cd5114971a51f0658511bc88d93a9924ab914a892a6de50ca94d4bf9be9fd1eb6141a3c7469264c9446a24749d2944a87136a2299132a99ea9c29d6eafaa24c52a369114c5512c9412563226c9ba6a92a222d6631b26a26cfec7275924f5312c298d04a52c31d262a0b2535409511b495164654951d56ea8a04a51615baa31d06357e36a6cd5124641ad0743a9a9d9573550891c6d354748dd842748f9a9328ec1c28f3348d1d5452db0ae25853d546da1d45d60c9998c455315))))
(br 99
(br 154
(br 92 (k 5 11 0xc2750eb112044eb241d47d4b481225064b92d4db3cbb146a18a33ea5a5d8a31fd96b1) (br 170 (k 6 13 0x29441174755453112e67845c64da504ea968cf1b4894c42a1f543564ff9284799e4e9f491a2785247431a9436152d5654152ac4296166793a5652558a04295624e8a567b2440a621ed9ea9) (br 157 (k 6 12 0x14d37d1d44d430a12550252b22b8992284c958c94454a6cb49299e7d1ff5950d628e952c08aca86b150c6458a4a89a463da1632e2b31) (k 7 15 0x9c956a6c55474cd0b1fe6fac4bb2269bb3c3a8759888cd0ccf614a0a33591f44b99e8ccb56211d9eadb415f4b51e52d4093614a44a1c6314b4d0698a94aab18689b3d4219cb11fc9d42ccf649ac37d625d8b1559134cd9e22a4b99eb1325251922ad4d33d4158c6440a225899331358744e87529616678208e28ca631533298a5c47b3c4cd0e67a95624089719ea52d5424f53133d5389))))
(br 174
(br 74 (k 3 6 0x10230a9a892a4c9) (br 170 (k 4 6 0x495954f5415f4295031d) (k 6 15 0x131464a0b6aaca233d4752d139588c22c51240aa208a52ac6e22ae32ac69a27b8d5fd472e571888a1204b94463a1eccf64c944467aa6a33952e2648691e4a12241d52dd4a6a3a5494a75)))
(br 159
(br 146 (k 5 8 0x450b56252dc49e8baa8942649854f5634d03deb5674f6a219d2d4da8711) (br 158 (k 5 8 0x2fa22d644ce16a52b2b112b4726e8a94a5452b1130a2c9112252b4d) (br 166 (k 6 15 0x24ea1a32b6a66e25c992c09c5512aa8a9614654b41332c296aa106d8ca9e9b941606aa52b0a22ac45c4c92e6c311) (k 6 15 0x5052d40932264ea52c54b53246b4ea52a5b312e42e96252a5b195f44e592a0db459dad6448db24a52c48d962b099652dc42c636c4a72b0d662b55))))
(br 184 (k 7 15 0x65589928894aa6c957d0b13264b7514d92db4a6d54528750c48158a232d14aa88c22173158519a084b532715444ca32b0d069a888989865918777565922323158865d04c944553152c24b632a8ada37d1b4b6aa1194e56d4c9c55114391a5b412e4c9236b122b11a68b11622d114c922a67c4496962889934d17667a964a16f4ceaa5ca33415445da168aa048ac463b67) (br 189 (k 7 11 0x494408a354c554d2548aa16285626d095408eabe840a5475a08951d69a58a2491a2651986a5123b5aae6fb3c232b0aef418aa5a654a569cab3264a07ebba866d16464a569a1613aa9b15226a548e2353) (br 194 (k 7 13 0x45422b616863abea044963a8aa854d115aaa7ab6d044553d4ce835124a22ac452923858998a9621ed9f1124aaaa2a1132547ebbc552da0afa5056149448d33312e4c924a64a8491a8696ac69a2c2a8c95552826496315ac8bb2c56d0a5c6992bfc952d17f4e4ea2ec562353) (br 199 (k 7 12 0xa13251d173114c46467299a824973242d33a19591f543a99b44745c96325369142caeea1852992889657750ece4457d5051dd6a04888bb4cabe4469a14cc343896d05512e481444c9566a69513a4499e32e2a32ea6a9) (br 204 (k 6 9 0x205114551323b1923a88c944e537b1c7c8ea2258c6c2d6628891b4c5378a941535112278755e5a535314464b53) (br 84 (k 5 7 0x50446e831513946e2ac90c24094267c740ea67db5318a96b11) (k 7 15 0x159142999622d572dad34a0a231d2a62951ddaa631516d8a94a2831550eaa96867d64a54464a17faca22a0c549daa29ca7a52a2325125acc752d24a5ad0ece5657d5051122a5296a92889c54cf3f90bad8d367d18585395096a64c949c96988db5315f5555048ac775a810649c682264b930889295022e62229acab5a891b46b682a556496a4a8144440ae4c9a99114c7aa95))))))))))
(k 8 14 0x8106d2062b4112a3fc9d05d566aabca629ec6e2aaeb242373d5a891a3eaca7a96d8440a37318aabb110bb4cd15408379d4a5184818d8752946125aa0a05fe1550a87aa0a5a814e88a92624cdc5ed232d54e49c6c8dccc8142c40a759218481325722668aa0440a365cc44858814e9112845fa066641d898aa1c64881102b93fe66a88b93fe1607e814c5198adc42253a2266641e2b5f1334e9fe5ccec998af8da269b844572af4cc97102df08155d332d6ab1b4988123cabc6d362224096b1b61b3d5335))))
(br 93
(br 99
(br 91 (k 6 11 0x123454fe378ff1bd4f45a64a78febf87524e998fa5c3ba949d07f20d324eac420d234a8a68c8a6a628a97c8fa863f22a3eb26be25519326de099a6a22a197e9e9b) (br 101 (k 7 13 0x2751122c97254b526222b115051da8a86246b9bfe4e4552317c39a1c4aa8c97859235051d5646f8ca644a93526a92c650b5084e9426344af4464711fd164087f418449fc8720d3211928a1c8123e1f9fe9f8ee895185123f154eac4389164a8750fc919468717c771bc8b44856ce286a1c9d22d6222d42a5) (k 8 15 0x11f53c8aa1a27e9bab3233fd1d92e4c0e90d28e8ec953624aa0a6d1226d2a495725fdac5c97e07e5fd1d0b40e4b7f326b5890af56d455364a9725f8a12e4bf9cd34528ea1fc4f2fd7f57cbd4fe4b4324a48d214c4858ee4dc953d4d54327ab6a3a928518aa65424956d1154cd253d133311657e14a8a8a2990a5455563f8a24b85f20d1514532a14a84b5365f8fd4307f4c9364b92a5319e675cc444f5424a97e5c88b19c6f2ac90a2a832344190eb910e951154f4bec793d17afe51e3e67a6c21e46a18a6998de27e93c8c5345956bf4cc6c9290224a894c99224ea79864946b1522a3294438902418fa9729a47481929154ca254225c3e8ee39afd2a20c952048717e2390e891023e9324aa5d7221c471dc46c334aa331f23e9b8bd4f0e6265023eafd36a3)))
(br 94
(br 80 (k 6 13 0x10b90c945525515136b54cc9996b431364f51f9096a99c1c264a75a91999c6ca68de9a86f91a4a4fd1f3fc1ac962a19c831dc9b8384658631c6cff4ba8c2d43712425d06a32a892c84b528cc6cb) (br 100 (k 5 10 0x832dc9922c92932814dc342348151867c950a6505f5b90a4c9f419cb74347e2f90728d4e95) (br 88 (k 4 5 0x991164eb2c25f0d1f5469b) (br 64 (k 5 9 0x2eb2c448fa2bca34a84a90a8a96c2dc949290b2128d3699) (k 7 15 0x9505d4945bdc559266428912144d04505213e92a24a1d6e32150512411334488521ab716ecb0414aa664249131484fa4c52a2671b13a7fa1a98adc9ea1a98c1c2756e1ca62cb44944869968c839ad53323686a666259141234514a84a94a990c699a144dadccb449843e8b09854112a2b2cb92a6a2f22ecd549584996bc8492ac2a4ad512692a2a0a620b699b48922656a79)))))
(br 129
(br 91
(k 5 9 0xb79fcaf57c5b541454be1f8a5454de57a6c97916434fea7)
(br 81
(k 6 11 0x4d54d29aada6688c8c9884d96b3f2fe3692c5451d4f57d2f09c9e26c272acfe204ab5fc1c2e47e21c77254a7286d72784aae4fe21a4ea9a8da648d5fa24186814d92aa5)
(br 141
(k 5 9 0x53b868527eb1ade5f99f0726419e8510a4eabc4dd2f42a22371254ca2201a8a7b21)
(br 136
(k 6 11 0x4d94e26543370a12d48d40993611211fd4253aac99a2a649624ca7448ccf92aba8e94129e6a4d48a19c9e1372514f352c8992152ab9)
(br 131
(br 51 (k 5 7 0x2acb92056d1424d9576909b296f6b496ca1a6e9a935b2a7b21) (br 76 (k 4 7 0x4de6421ea28c937830ea928a8c34ab4aa9d15) (br 46 (k 4 6 0x649430d16250cdcab23ab9) (br 41 (k 2 3 0x1355351d) (br 36 (k 3 6 0x4090aa110a892c4b9) (br 31 (k 4 5 0x1630d2ac205365392ab9) (br 26 (k 3 5 0x434648b69d2acb9) (k 6 15 0x48ca11625099f0d274ab2e45b66a8e8ca53a14869565cdd448e3b6125eada7e9ba468ec9416d3a55d34649722e49b5885c5594a508b22794e45884529924089b589722b))))))))
(k 5 10 0xcfa4c75374f53124e67c349b853a665e33d5b48d338e8a79ac94559254ed348ea4b43))))))
(br 134
(br 69 (k 5 11 0x2dccb24707193475323a94a9a96264ad45b99683da48c91da8a7b21) (br 59 (k 5 9 0x25e3fa7ea72fc9092f5190a4556e44996b120e8d946a109d254a183a4a678b7a6d074556ec9) (br 49 (k 6 14 0x1428aa62990ada7b2f46d154cd05351218396e92a36c92829a9611469290b434e49ac1c51a0f1b2de8e27f274d4b7a7e65d0eb6474b1324ff4d5419e99e26b0746e2a81) (k 8 15 0x50521ca82df2b413fd1540a644bd360c34cdbd1ba1a325be0c9087f409965bdc497a6acf08399743464b7b7a36a585b8e265d0521544a125e28686428bf839965ba06f6678ec92853a8299a1a725b9968dd4c32d02204c9439215448a9fe8125e8daa28ca43414c85a8fe815591b4d59f3f132476324756e25e8da66829a93546d252dd9241ccb1471b0718e962a08722ad0c4951bb895667cd4b74093c5081fca51c532a11151366b97f474bcff4ca06b226d27242264a55186a46ce292a54b76485ca2a81294a13266a59))))
(br 69
(k 7 15 0xc92247f23a2e8a7254cb5284e996891316ba5455afc504e69b4c89a94a92a25311947d4093d16a42c9433d234694a55c1c2269abe92588ada13ecaa09079ea3a990fe4953252b2d4217e4ac6c5fc951129cb764919494a52747d1321ff8d3264aa126d6321)
(br 59
(k 6 10 0x494cb1f4893248ea6a14632e34c992a842948d8daa64d525675024e90a2ac9d41d1b10234a8c8550843cdc5bd4d9295)
(br 144
(br 49
(k 7 14 0x5c97e468fa44ad45c88eae472a0a144f546428c93fe4a659944d5727508d1124f51d8392d91a644ba0430e0e9192ea1325fe223234c44c91aa0a2497a9881234870414c8ea40a24285325f25d7213f6157744a0e4b92f91e563641c5f25d5695)
(br 44
(k 6 14 0x136b72147f93746e0e98a464f5312894a9914a7125c4690a398993fa843a8ff46d37595321256542a244c8ea5591a4bae4928a152846c9622648028a1a7aa7119e8b9324392249e97244bfe6a81)
(br 39 (k 7 15 0xb53264aaea3aaad44929947524b4322265cd44d56165a2292c2c5ca34b710b4c8264934d5965bd35254493f60cb1a87372e51b18641dbd6526a25ccd1f83885a64c928519919359892e2653125d5695) (br 34 (k 6 13 0x2ac99325597fa829aa3aa11947d1354464a8eae4a69564f48ca94512228ec1d234c90725d7241d232959295) (br 29 (br 74 (br 169 (k 3 5 0x12546cb7132cb24711) (br 179 (k 4 7 0x83a5e92bfc4c9023a91ab90b7cac6d37) (k 6 15 0x132649730717255d34a548c535554d6a24e89ad4742c6adebcaca9ea3e85cfc28e0e919074451b32e7f8f))) (k 5 8 0x26a9391a85ae43e8ca28b2c4c9925cafc4c99ea1)) (br 159 (k 7 14 0x14d4948529aaaa9298a4a535119ea64468d249532a11328891a4bae44c90ac924ad7a7a4f52d27b3549c5ca350b7f85899f253255932a82810a12acb95193d4c8992ad0a265964953d2833549c67a350b4089c29b195b565555314f5254c9925088d5c892db485bfc655050231) (k 6 15 0x21499324a12e4970b74ca04cf24a8da225b9961922645121c691d535235134d2836925d3148d2b53)))))))
(k 6 11 0x16b1b54ca8a634d08740a6325236a9dd48510246ae426e6e4093a8d97e215415cb2441c975190a1fe4e9724098707296f648c972972a20e7121483a8d56a1))))))))
(br 156
(br 134
(br 158 (k 5 10 0x5097d5e63293893df57998ac34716b2f0a158527a3a5f5916a4c90a50aa25299e4eb0b1d) (br 138 (k 8 15 0xa59bf074fe636d27ec297ec0aeaaaa4b3b14a4e9022365195e9b57cc9236d732d6252d1b324cba9dc44ed4b4fd3764bfc2e6a9d2cdf4b60e5b55b586369dd64658b99973f1475758e76a9a9ea395f2fc5ed5f9b9b44926e2febea331e3644d474ee5b41196326b9aa73f37c5c48751b26a9d2e0e112589b44916250ad461ac6a331e36146a123c2c4a13254647a9cbf2dc5897ecb9d91b2dc67d9cdf53e2735) (br 103 (k 6 12 0x9ba2692abd634fc5287b9aa326149921575556f62147b1b935464922a3355ac6caaa4a529565455edf0a54d942c7) (br 163 (k 6 15 0x464539ae64ae68ca9e52ac4a8951508a350c4d57351c94c952d634652f16b1b58c1c26b075894a9d09aaa2a0c65274bd1b265622c53b5450a192b15aa4b3f1924294a3264b31) (k 3 5 0x89cd53b50531)))))
(br 109
(br 92 (k 7 15 0x17f57d2f3fd3f24adf089d1d239aaaa9291953e5ab111210f35534f612d2a55e9398e4d5bf575bd4791a6219688cd55f5367f0b088d255da69115948518eb58e8c94764b1f13591935555254488947d555269a5366333) (k 8 14 0x15f4d54d47481162b0927aca3aa6cf48a962648c9aa9653267aa6971479156b93d584ab5393b5453d535133109b2759235c833fcc75887f956b15399626ca7274b22b29b475352c4a744c9457a662676f54d1e22a57986a722aaea4a9aa8264ac48f13f58b5dfe1966b94699ac51d2949916556193154f53342c6b2c58f19043b267ab0a922c851aae99cf56142885ba89eb2459528ff29a539656a292aed94a52d63a41ca518eb13244eec27fc764a51d6d2671942e6aa1))
(br 154
(br 69 (k 6 15 0x40942a936a0732748f32c9a64aa562a0c6431d422c9411663385142284c78c9f42367faa6336d0a9606335516325) (br 64 (k 5 12 0xc72c5425c8f296d2463a862c97385172639f45cdb442ccf2c573552166796325) (k 7 15 0x9ab1046ee3b538b0246c8fa0c64a4a842c4598ce14136b160632a0a22509f41631b162ff604a1506336d10b606335504d145654b4b519f41685513a91a2356d42e22b917e50951192a185871504a167852c662a8882e5468d9128896e65a0c112a3275727558b1c5881f4c954ac45936a63b020ea82718c87d5088d9fe236999c4a2c0a825098f19b6919aaa4a77)))
(br 99 (br 95 (k 5 7 0x12529489c55330d6aec2c2062a9294a9d14d29b4914a9ed74ce56450d348acc4b289) (br 92 (k 4 7 0x16516d586cb2d5548599eb513a2328358a3b25) (br 101 (k 5 9 0xa916a992946b23a4b852964675a90629552891119893a3e9d492854a82894c4eab1) (br 71 (k 5 9 0x4493a358c344cff155751f33c6793a58952224cf274b1a48cf296baa1) (k 7 15 0x23a891454144453616358c95246b1f62a67867d35133122a6494a8ec64b399e5288db3d928ec948a94a5aa9a2d4ab29414c631cc832acff151570b16a52906892c532ae852ac4a96f892a249d24a41ac546a1))))) (k 7 15 0x2c41c4b5b2a2b115848a915237658894aaeaaa444b0a8d5796cc457ccf9ea828922aaeaaa46e820a3265624697e5299315576e31909d956a341ccb8aa22ae96aa12e435d62508b51d4a58885baca2dd122591e48d962cb4748daeb109d29ccf57d4298c462aae8811515ee2a5aa84b94663a33d1d96aab49)))))
(br 107
(br 133
(k 7 13 0x1632112e7fb6c54c4f36d5e998db1b74d3f84ea24a920531494ab45adc27a89585234c6422632192a8607fa694e41ae48b2044e9727fc95b654a64287212de6648516549b62045cb6c8b2a5354dd5f112be1bc5f1fd2e1fe4ecb)
(br 103
(k 7 13 0x12199a5d4b26a4589b5ea1a24c8b4760640cf7252425a90a136bd4350392a6419d1e2d4bf2ac46952994588b2350a0db535cc2a4c723214548863b916994d851cc76344c14e63aba425a95f033dc6c91815e9ba9cd51d58d238da962f66607f5895e8315e8b2fe07071353897223cb39728e9c5214fc995485aa3ca94d449952b946e0711)
(br 138
(br 136 (k 5 9 0x4ad24a127f311639e8813252a98cd5251312a4c92866e4c636286c3032624aa4a64a46db) (br 146 (k 4 6 0x58d1cbd21a5ebfd4d206a1) (br 101 (k 5 12 0xa911230a622249d50af43fdb633ac48ca3ea637160cab54854c6d275eac51d) (br 131 (k 6 11 0x40d4d29628e364f67e4191b29e9fc360646667350bd59481a7e99cd54d58ac32d0afc35832f68e55a668dac3311039ea5b1d) (k 7 15 0x2eac4a3298af4459570d10f031125a9ec3e949465311930d36c55cd4e22bd03bf8712a4b1c49352f51d324b1ba91bb5adc505358693a7f9562c4c921cab1033a956af2fcff2e255cfe36a3021a3eaa56e81a09424657b13aa94cc4ccb512512b75ed8423a589931b818a1144c92c4b75e9b74d)))))
(br 88
(br 153
(k 6 14 0x50a86a4aaa9ec1c97225234c44b9655552d5c93a4d5191fc9a8fecb2dea625e9fd4f862745bd4f4e214b55552db79fedb0b936a4644a0f0315e55a4a8da0e4c996bd232aa838a7f192266aa9)
(br 158
(k 6 12 0xa14c47d22432ca39f95e55e5e89a4edb08f2864a839324fc5b49d96bd29a8c8ca51e0e9891b4dd1303132a91271fcb742931ba9552d5330d)
(br 173 (k 5 7 0x25e8da257312546d4655c1d4f11b41e6a88a9a41e4b51) (br 178 (k 5 11 0xa5d4cff2e5b64d6065ec947fa830d26281d3498aaa9690746e1a247072f64b47) (br 183 (k 4 6 0x4c57521ab55552d17a86a0725) (br 188 (k 5 9 0x36cbd2a45397b353fc92a9b112269390746d774fe1a2bf355752d536065d55240d7b47) (br 193 (k 4 6 0x1472d481c955524a65a3697a0f0d) (br 198 (k 6 13 0x1712f712ba97562531a8a2335194263471766a88ad55d5549aa925a93faad3449db681a1a4368f25) (br 203 (k 5 12 0x98c9457e6aa0c3441d135a523aba964964e8d89746d7a4d54f57e07470afa9a3646e8f4d) (k 7 15 0x1235344664a868dba6a4c24aaac64ff2ac9b6d97a54a1aa721aae931a690d2d24c712badc488d7cab2634d2f66a20e8dc34a15a9274fd1b436aa2470746483af64b4713792a629a93586aaa1918ccd50d22296a9b3121aa6942b55548ca0f25a3eac5c9423296a194bd929259a94186853632a4a6286cd4652d483a3226d075ec968fa1))))))))))
(br 83 (k 7 15 0x17a45a0654a1b6125e48d6e2de368907e0fabe378fe9b26a92c6496a4a48d3125c429965baf48b2a6c223755584a6aa25366b4926a42932a14c5124fc9723b234c6333316e578633fc8f32cb75e9314684aa4abd32cb72ad328888d265113c865a36928f64ca3246af47f2bc4397ab5508479b6b5434992f45ea62b76491132cb7265533d) (br 153 (k 7 15 0xaf15e4294617d973f0b72a622a0cc45b95e4a8cb54c8c5ca5c658652fd19918bd3260e284b94ba749f903919234e95c91a6217b2341d3a61156478975189722ca36596e3253a6b2461cc5b2f8da4b92341c974e9d436c955c95265890cc5235b92e1972341c974e9fc5e90a1725ea15322bca12a4459feb732d2689) (k 5 11 0x10717aa11e43267e8125c0e4b7125615e90e46902890fa17a8544a64a9)))))))
(br 100
(br 92
(br 134 (k 5 8 0x131285412fd19136aaa4a5a84d9c5259a9358cb3c8ca6a9299eb1) (br 142 (k 5 11 0xbf24c7f14491c2c40e4a484ca5aa9c6d18f1f2668fd348fa430726a908a126d8ecf) (br 166 (k 6 13 0x47ccf2145896a99a3e638c46793a4cd1f6d96428cc721cb7235625399e6d1629999f350c741e668f99e47cdb2124a9aa622349d9991926d9e28e3ebd0758f92695) (k 8 15 0x1412c48599e851b636902639c499926679076d98e42d7a4add4b6a0e9899f1104527e592049540c53af5359181c9270b2431f206a72c6622dc2fe6a90c2c9317a9aa4281a9cf617a40ccc28db65ec7c6dac60e26c41861275354db1c2743946a168c84e8f6c74daf45397f0324d9f2524a24a511b56223c92a9c9aa6c93678bd485118fd7433d0a36ce2046b3d368f9464e962c7262cbac28cb6c9199e9dc0c4c52185a3e4ea564b55))))
(br 95
(br 134 (k 5 10 0x475714d5412cb3114241d134ed4f98a6a4d51ba0c54539328a915186eab0cf48da06cf) (k 7 15 0x1212f5031514445ea8450c864a2a4fa4aa6a22aa11f6fa9d14e2755229e4207b9aa42a799a3e263351acbd8a84c8e28b26d9e22a99abe90a7e4393295205264d531494cf81c6c2749333e421271b9aa3c0a953ccd1f42e42ff14a26c8b2671f3f84ac545f2953ac7))
(br 80
(br 97 (k 5 11 0x31d0d10d484a95195e81a9c53a4ca3a6a9ea1ab11258689b44499639531518f1f) (k 8 15 0x1cc654651b53c0c8136c28c5d23d4f0d10d6da6c6fa1a81b3c92a3a9a89b29d0b1fd163691b33c9d2049b818992751507f9aa32cf26e1a2a67fa1ab114f332750b6dabc4e8528de9919d9e1151964aa1a3d1b092c8d1345b7c8a8da21c9d20ca2a358b1c0f6a340c8322c22b5950d4645a354e146248ba4ca9caa0aa8fa8db628e161258a8a22fa758e42d3629c8f18c7b42c9b67af4388ba33c5d868498fe859c44527b119a89eacaa742c93444538d49d31d2a0bb0731c41d4ea30cf98c462aa9))
(br 74
(br 83 (k 7 15 0x4d48cc3423ea6289355366e8d837e8e9b194928a98ac1c8a9c51956c1c66b3d86cc49ba36478ca3fc9d0cb25264a211f3536ce35105e904924351d4ca9a0888aaa486a06b738d0498a320a34d0a299494319e86527411a89258fa17210afa9b3508218c84db9e903bc93540eda4d50336e6311) (k 5 11 0x1be2fa3eb7294c32a4639526f9467f11f5ba4c5b97a54a74929466f89d48d6f0b))
(br 71 (k 6 14 0x12183ad2a694a91aa2b126a41d2537e1b1523238c7c5494a4458e22c7d5eb3c4647d0e2b130db627a7d465521524ccc5815c541185212c4a0963151166fb3e1a195412827d4357aa7) (br 65 (k 7 14 0x2954ebd2c4c331c6d832a36b0a9e061d4cf639c436cc75567a4293d13a5899e85a6e6a13153af64a7d10a2a5032f636282bd22ca92c53a2f5fe63c6413254cc5411355494a714854e1354954ea32dd622dcdf13f53d5398aaa8dab27fa6b07263258a99f0d) (br 62 (k 6 10 0x132889be9fc2d3d41c499ec31d525e962cf2426d8a92f4db0f6249967a46c732766a4d63236cbd928712744ccf541185212c61aa7) (br 134 (br 103 (k 5 8 0x4d51911949a6429463c6d329b137251135494a195354649b53b7c7713707) (br 88 (k 4 7 0x9b10e3f9161c57551c92c5536a3136b7) (k 6 15 0x92e5c6537d074643896a5e94a4ccf662c085a932529c6c2584c2132611c68290a9c9a90737c92cec38aeb35988c22f49d2a5814087116e6fa6c651de8315))) (k 7 14 0x115494855844123e53c853122619ebd1e4a530cb52c64a061485312d4a51e64abd222a99628ca62db2a54e14725214ee651038d9fe073549028dc566226c8b4648146e6a0e75329db64c47f5351f33d8e26a53cc67a29cdb2044cd4e6da6e40cd42bcfe67b1e4a71)))))))))
(br 142
(br 92
(k 8 14 0x2746d97a8198f5b2aa4aa4a8c8a94d527231b4639269724236d274d0bd2848197a51266a22872240d49266c24d6828889aaf4db485695349799a9c18c8d0932e8633a91b3524b198190723cdf26b1154935464a926d7a37d1146d8ecf0ea888df32cb728c3acd58e4d51154875232a0cd57a504a1a6a8ca4aa3c8d5b286b3b12b9a8f4d6d850e46b499e4cd435069b55099aad86430b17a585492dd25444aea5c96961446baa4d3451d6ccf63840a828925ab7a672341db71f)
(br 80
(br 138 (k 5 8 0x2366590732c9bc455349093c6d4da4a0ebd0bdc6e7a99a77031495e6222e97d126eb35) (br 133 (k 5 7 0x196ae946c717adb0c733e4a88a33350cb9ea8721) (br 143 (k 4 8 0x2f5274cc93b6c2aca565932518a98899ec7) (br 103 (k 6 9 0x2428d26d19222929038da6f3516a40d864b89b57c349aa324daf49a93d434895aaa4494b54ca22c7) (br 153 (k 5 10 0xa1a6f2159c55cd50312e44ac29d17a639616dc944ec6436d6a40d215f90693) (br 73 (k 3 5 0x8192e41946a7) (br 83 (k 7 15 0x40c46af4a92acbf2d46194a4c892cd57a28cafaf88946a3254cf43fe32549078315e81a3654de42be8646a3254dbc5ea422f4ab4ed239a9536512e5788ca5caf248af57ed23f98f4bc7f57cbf2bd462956b5b0da5e97e2fd463f96a2ea954d5252d67b51) (k 5 9 0xa36195e5ec1c2be0f69196a7aca42d3442a246395e97))))))))
(br 84 (k 7 14 0x1652347508267a425d1023a9c41964da05a12ab41b0aeb3d03a94ab8cd5034859d22b7938829762ce9c4614869222a8396a71164b8d24a48b296e1622950e2469323fcea19632984991c54a2ea719a875294994ac6430a82265751071446d224972654ebb9c67a1324b8995797a9a96aa72fd9f0d) (br 64 (k 6 11 0x17a90a545e85faa3611c4998a8b0b2c4dec29b0b5638cb26e4281a667a10b9097a8191fa4a652a30c5aa3ebd18e81afc85a6c3fed22f53b4696ba11b681d84859377192a250d) (br 60 (k 5 11 0x37d4e17a86a9cc247851a08e2890752654e3890da0a54224a240ce2bf12b11) (br 56 (br 134 (k 4 7 0xa38c32acaf4ca9ccb16acf) (k 6 15 0x1750f4750a720c9b92892c6c9b5849d44888c6c9d4ac0c07b3d5389d09da694ab489583a073d4483fd2aa1a261667af2b08cfa4c847f93adb)) (k 8 13 0x6114e8aa362231542d8e5ea549eaa285926a4c84544955c5414854e4659f0d13213ab74d9462c28caf54e4357e40c31e4abacd5195049a9b67fa6f3d15153b0267ae30d103576a286d84a211a4c96ea714ea4a1abd1325ea1b4129286925536a37120653a1a2d325215152957b6132cc22fc9511b40e86af961436769ba9c9ba4c31d363f97e9ab3c4e85bd354332e7a4f6f25a4cfb0ccc29dfeb7a862558eb0c2e4289)))))))
(br 163
(br 58
(br 92 (k 7 10 0x445412a69fcc5492d51913f4d9314b60e12b754486d92b898ccd437d1b50e6abaac24cd54a48b24c5519a88963955444da185651947d5e9114ad3431244a9d759a9322ea2490aa75e851e24850da9965496a4e8ddd55531d630d) (br 74 (k 5 9 0xa54d4a70712dc8d53aa41c6624090d4fcc7a0a644c4ab31ce2a8d34132a92dd8e53c44bd) (br 71 (k 6 12 0x5ed35352c371504a09c44d88945828e628cc0cee09b24a6642a25195e84da8c4d9fc3b97ab52161a63ac41847922c7f44562811024594e6d98e99) (br 68 (k 6 10 0x992dca336cdf33c8f99ec710d3b8b22c53553441368df2dd163fdb637cb71748d585520da24b7c852dd7aa7) (br 140 (k 5 9 0x4348690d37db7893885ec6e9a4354d2f50ab10fa1f68252a9a99) (k 7 15 0x5729c445436394ea920426d527d1465b9320bd4daac4d2049a97b3731e62b118e408fa650a538941b08288e331586ea13f97a6c4b53725b314bd233889226cc8aa2712ec1d1b12f0fc5f57d4f4dadc38a15621361a88228cc73eac48aaca208faaad05330d))))))
(br 44
(br 65 (br 92 (k 4 5 0x942857a4ca749a90261) (k 6 15 0x6399e5194a5b97a85830af51153a6479204495155ea9a9a8b731e6210abd4d4c240a248f1123fa5428c3724a2e9b57a112bd594c3444a92558ea1)) (k 6 12 0xb530c2f5429d1e42847d2553a8113aa90bd11baca654d1432537e2a891422fcb72f512549b63fc7c1fd565a96e5fc2c638fe4b9523d9165a8c35e97ecf08d2654d2f59eb9))
(br 37
(br 65 (br 92 (k 4 11 0x449368392a5b91e42af48197a6d98eb120511) (br 83 (k 4 7 0x23d625b9bf0d0f65b94258af45e96238a22a9) (k 5 15 0x6fa36c71ecbd1363799e8da666190a8898eb12a4892dc618a963a3c95))) (k 6 12 0x222a92225e823e2a85a3ebd235129b0bf2498e3f892c54df4492616a811145d1a4a5236839526f8f6bd678bd24e3e85a84444c72f59eb9))
(br 30
(k 7 15 0x50b1ca9224a52f441e2a888ca52ac458a1649adc2a58e61a3c5ba5406e36a84891957a2956e2662f5324796f150da5e994a55886554a9c0da2dc4a22af5119289342c9d4a8cab9126858fa0dab704cb1c514d4b738ad4c34495211f44d434951b26556c72a433d8eb5135464a92359e498a94eb0d4222a8fa16c72a48599f3522a67c357e17b4d33d7267)
(br 23
(br 65 (br 92 (k 6 13 0x5d4b12eabd2db4d2044d98f110ff5887d4b4368c2508943e9157a33cc7409274fdb62861b2529a1358cc95635524aa6aaa6506d5891a4c861105412c57a85) (k 7 15 0x2364d8c66dac48114a8c90b030db205627d07d4c902bd31c22a9ac64715394aa906d97a54a8d11215626516e2dc2dca3589b4db539520e6a733c972dd7a618bd2a4cf63a242a5620b6bd36d328f2064d8c64099e24f25295b61b48aa4a4da8c9299f335e95219e4caaca324ab12a58e31d86a1)) (br 92 (k 2 3 0xbd2a4cf) (br 95 (k 5 15 0x2747d4446f205466f91e23d0b4c8fe55b1c5087b47d1285af45c5192ac7f8ac34cf) (k 6 9 0x2dc5d18c6d18e85a6418512bd2a42657a6f89d1fd565a99e498a349440d465498e9d24c63b3d86a1))))
(br 65
(br 92
(k 6 12 0x2548ca1a9694d4966250af54109b53a1667cd450907464899aaaa9693231c95a6a3481093b6c8cb1e4a31d0d1b66397b351a84d63325aa89fb6c36c0cbd5550a1033fa8c8532ac48195311)
(br 80
(k 6 14 0x157032648f24c8690292a8c9726c44606cf13f9294adb1152c50b2552526d46679155d5652945d13667947253692533e66bd2a45e99e3f912265112329e91325589524ab1c1b4498da4e23d8ec3)
(br 74
(k 4 9 0x40adcc324d0b1fc9d2aca9)
(br 71 (k 4 8 0x92865869154d525214a58cac45297a99) (br 68 (k 5 14 0x15f1b492cee1a319326da9ccf15f37e1a4d9b6b70a758aa41ed4e6796ebd24ec319ec7) (br 76 (k 5 10 0xc70b13fad2ab842a9c9d51892638830d21a5490222ab2a4aa75e98e7d) (br 64 (k 1 1 0xcf) (br 88 (br 91 (k 2 3 0x7f26cc7) (br 66 (k 3 3 0x40c23c34bd) (k 6 15 0x10d5d486d94452949fa67353881470dc49c4ba43493070ab4de0f4d14b2f49451c6c2a66263a4b11))) (k 3 4 0x2f4a51c511)))))))))
(k 7 14 0x12a869fc16ea5234bd8a8a337cb722cbd4fe168fa2445956cf17a1ecab2750b638cf86a648592631c6d16e9540c98971a0a9a47c7ea54485062a8fa16895e9151315a9465b8bd8fa249326f0b4ca6ca6a6e6f8b53f91118e54a34b08df8aa4abd4e92640cab2064458e5492ec31ec9367925294b519ebd254a98f8429bf354fd5385a845e90288a8211aa9434bd31d9eb9)))))))
(br 65
(br 184
(br 170 (k 7 13 0x32d1b41d2524b3514d5c88c8cab9588a953ccc4ed4186a7e21ab7204ab8198e41cb75491e4a85194a9930c86ac458ab29daa59715036c97275334d5c9625485c8d258d35259ac2c4c94a5396247a0ecf) (br 92 (k 5 9 0x5955d133a6a22a899f35434b2aba651112233585a1a95) (br 74 (k 3 4 0xcb54c550b) (k 6 15 0x9aed42065ea262aa6e74455126599591133855e56d2baa6d84a6a6a659f427ea9235032f62a4554a2a66a1bf1554537191be6599f0d))))
(br 191
(k 7 13 0x9098f4d23257531a6c2c50f0ab2d4483b3c1bf1927ea9cc61667cd42654d585123e8b730cbd40e324a8bd30c7f50c5432d0737e2a67c349aa4a31d21504a98f8accecff15760d1b585966f94f415362a1329522c9aa2aa90a75c8b95bb6e1640ca741d9f55)
(br 198
(br 170 (k 7 14 0x8d18949575868cb2ddb62758eb11628118e4e9465055658a648c8b144a1a32cdfb2a6aa910d9e8b23e8ca8ca3c5291a31cc34c9022648d4d552950c4a4abac34db588db40d3254a9c36c95a688cc94cf5366ab9) (br 92 (k 4 8 0x48616a8a2267cd4536164ea550d) (k 7 15 0x1154d54d30abaaba8aaca9aa2444aca2c62a651118a9156167a2c66a7d26b1916267c344656254a3c9a93a295654d515585124553520e7d989154d6321fc9d86b2c8197a8687f29d3342ccf9a94db2832d0736946bd2a436b0e2aa10a92062a3fa165093a95)))
(br 205
(br 170 (k 6 10 0x196a529cb9172539655f5a733e46434c79da16b1262538db5c9634d13653a4a8d8c490aa6b2c9529e7a32cb73fcdf49616534a741e6735) (br 92 (k 5 10 0xbcd944c53fb29b74d1b688a068529a8893a955744fcdf4461699cd50d) (br 80 (k 5 8 0x2954e4499ebd2364350a8a94ab130c4cc7f224df9a99ec7) (k 6 15 0x276aca173d455355356123e8599e4dd1b448cb311154091554a6a7d2b2a6a6b19063b2d624e9129a99f0d23c8a8fe99a164ea548197a4c9155953554a1a2a622a7))))
(br 212 (k 8 15 0x454cf115275527d115214fab1162650711f56254c644d67a8a99f0d29a45682bcac25069232cb746d499aa1a890fa32a3286a3c50579585494d51220eb1264fa454a5194992a63237e1aa70b19ea668599e42ccf228a92f62a1fd4a20686ac4c342a845093a99a169512db292140d0a4a8812542c632bc9130b544cf9aa1ab919591a16454409949e9f44cc649099f0d23c54962a7065c550b4c90a952e68218e98d245925431d625cc8503a683e8896da1a63936b1204c4a4aa6ae4c496252aa66b55) (br 219 (k 8 15 0x17a639027d2366389b3ea92b1071215626528254a6b1916267c34436ca2de822dcc32c4c7a6a6a8910d5893554a3c4085ecf54d4d512b093542e624d63286b2c3f93a4449954a54868639862133e6a1be83adebd2a4c38a886ac4c34292a11e889be67cd5152547a2f4c331cb2a111f30a839b74db297540d0a42d2a26c99abf199a91986ae420ea1ced621b663ac4812e4957fa161024490b4d9c45d2e4cf121589364a97285173259a92114e9914b61242b0ae46d98eb1a685898663c6cb7132df23c4c94a5795240a549aae68355) (br 170 (br 92 (k 5 7 0x12550433f12588cf40a4b35262a09624d4cf638992352b4d) (k 7 15 0x18e4e8c751b2d0d294c308d8c645b2ccf868a324b3f25db61958eb114a1252558a042c465d0662ac88a8fb418c9592c61a42e6aa911f42d6e578db588b15483fa8ca5274c32ea9aac2a965a249ea3232a3c32cc730d3252935349025653554a5423ca32dd25588a32dcdf6d88d96ebaa4ab12761a8185b9bedb40d320cab14d552a7)) (br 92 (k 5 9 0x32b0abcd944c6ca6dd346daea81a1429a7585899205414493a952324fcdf44616a899f3519f0d) (br 80 (k 5 11 0xdb40d0d08894ab19e87f224a7998bd8599f3510358846936a329a6d5e95261c544356261a1495) (k 7 15 0x995e98e409f44d5362373d16e51a6a9b3e87da4ac41c4855899441cb75885ec5485295331914e24661c1d1b5899f0d14157458d354a2f4c32c531428859ff3d6154d27b79526ca2f4a940e2a29c9d454cf86a6a890bd20e8dc35620b3154d5528f18e5e97554ac24553510a8aa6a891666229aa55d436e82a697b15153358c8a69d48517b154d4fa2c4589fc3fb066fadf1586b2c8a8fe8593a95))))))))))
(br 92 (k 6 12 0x9f99f0d0da4c4b231d411b6b147d1b33c6d908611452b4d04db7d4332d19216168da662159e4c4cf1be8d99f212569b35) (k 8 15 0x1410a7a0c347d0db3e89ac1d430859ac6e1a63ac40930d4c562812ca23626a6486b7cb7a0853cc5192a30d9aaa44ee1aba93b24753215613fd0bb2853c0d3f48437e2ac716ebfad66f93da190ab0c36823fc53c0cdb31e9a2dc1254e2ec1c7f98f4d9aa2436cc7a689931e829a8919ff214d446d170d1dcc758857a653521a6dac5028f2e240b1254829d338198e90a8686a6481a0885902719a885a677126485a6b3116e2658f41a6a5498871264814aa1a4348ca1b71115b8bfd0b5893d4c55d09954d253f2362c6470da09614c4988a2b0b6cb1a689ea662a6164090b449c45d162855366acb))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, false), (108, true), (154, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 155 = 0 := hmem (155, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, false), (108, false), (110, true), (133, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, false), (108, false), (110, false), (106, true), (103, false), (93, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, false), (108, false), (110, false), (106, false), (104, false), (96, false), (102, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3.main
