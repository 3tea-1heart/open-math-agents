import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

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
    ClosedState 116 238 (0x400080204000000000000000000000000, 0x4815c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x100000600080004000000000000000000000000, 0x4815c760200000000000000000000000000) ∧
    ClosedState 116 238 (0x600080004000000000000000000000000, 0x10004815c760200000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 156
(br 131
(br 108
(k 7 15 0x25699ae57f56caf8675bcfe2666730d6f47a7e09b33a5692ae55f5909d244c123c7519d7250d4b4d833ae54a24b0b26d4b57d3c92afa494859837d5c8aea8edb4790b94a36125c8a4453dc429c752ed22579525a87146903518697946e431d22e95a4aada1a3188ec944b9226193ab91c57a16b2517c7145b5c16f8ea834f51db62fb85574bd2a45be96859b6b98ba5629ea38feb7b6d2b94a3713)
(br 141
(k 6 13 0x51d72af14356d0d644ada5741242a09b7250bdc6a5a66d853d5c82ad0f1736ca519aa935d835902f6b692d046dd8572908db484a960c74232a92e4c19a8a92c4c1959474adb713)
(br 144
(br 134 (k 5 8 0x256b929ccb12553d722c74f4ad619fa3232d630b) (k 7 15 0x12542d2b50ca6ccc17265ccd7136cb8d1e9eb2955b1826d7325ac8b2aaacd1f492af54d98d4c9992b2c70b2b2b1d96a7a71ae6694b19a5ec2c85a0572102b98c8474cd85ae439466f250d0b465323358d588cd1f4bd1723e99a5ed6577476cb611556697a2e4a7aea3b29))
(br 153 (br 149 (k 4 9 0x49459d9f1358cc3335311fc988b388962af) (br 139 (br 169 (k 1 1 0x163) (br 92 (k 4 8 0x262b195e2f4ff6f63ca5b3d2f) (k 5 15 0x60952488304b1466de5e9fc5f63d2f55c4caf30d6317731))) (k 5 10 0x4c43049d8995e464534ad276de94c4d52accd492a52acaa6506babd))) (br 150 (k 7 15 0x4f50d42ca0b22c0a62c6af62484cd047120440933315a88158531668710be92d053a585134ad1742c53eb685c353149522b90915ca52b11172b72b8992b50dae4f6b25954798c448ea4a89848d2d0b8b8db9f9619a95935d3144e5621c9159a521725b4a552c1) (k 5 12 0x2168ca3a1b7294d49d52e268baa5311b654966c122ea5a6289c44b1))))))
(br 137
(br 108
(k 7 14 0x12e52a8e8f1ec4494b6f2bc598b4a568f52886a528fad886a9263d6ce32f122a0c94245814454bb793626d56282889363ea94ab2cd8e27ab325e5299112b7a5e2f95e52c6c448338a7978be4795ea0a051159b54294b36389729c59b1c63a3e9e29c529665594e8f18e6ddbf1e2d6fe1b62948d2449d2cd8e6aa534f1aa5996a8ddfcbe157174ac8ba577f3f91731c9edc495a5a8ccd65ec1)
(br 96
(br 99 (br 141 (k 3 5 0x14728e9f49ccf16b2f) (k 7 15 0x22d0b216adad66a96b42efa94d74a78a656cd44fb6cad99ea7cacac9228ea6253d171fccf2f89a9026da1c654c4534acad3485f1ac8f4951707aba8cfae94c995284e91a8f12e7f33d733308be9cade3559a795a56e565f5299e8cf98a4b2d12f15d325aa2f03)) (k 7 15 0x4a47f4bc9e9aa94a3623c892b449e3655a52531594ea9a46a5a2d64e870adb795694dc66a9f0cd2b66649d2f9594d4ac4a1b82b66696dbd2bc692b4bef6abaa425a879aacc1c4ad20c5f4f85f4b9660dfb8952958b46fafea7cd51edb10633d5a4b8b7a7ccf539b64cd525984f99f331fcb5558a936cb35c84cd4e59a1687245ab1722e354b9ab92946cd5488949ccd72e56b03))
(br 92 (br 106 (k 4 6 0x33d4d4c455a24449e4b3) (k 7 15 0xdb1221f5524e8331d47e2a47d30cb52499a1ed1740cdb31ca60e2a92d4cd2e8248eaa9334cf114954f0d7b389dbe8b53a99a1ec9b2ad3b4ae5e0de91505319294d12297122cf296368f16644863a06972cd22245114e99a9911ebf8a510eb353531979712c541a78fecb)) (br 136 (br 76 (k 5 9 0x4898e4aed29715263d353118e4f51731edea52249e90eb3) (br 88 (k 4 7 0x10d1f422cb3569be9121a8da52cd0892459eb5) (br 68 (k 5 10 0x8b9b73d2b52d25b1b0a5ada7aa8c34998e6d54a42fb492953a27cdb8d84fd6e1a4b533949aa91) (k 8 15 0x19a31d4a75274a4a2e4ccb58d9f4b7a526aa1a2751b31d0d356921aa868e555124824366215a52c6c9d31e32910ea4e8fa2cc2b61a6393aa535522590a53a95a3e90d18e86cc48dd243ec65220faa94e8915a9849693a5693621c7d67919a696631d4a2b70d98852966595545299e59d245998f190d5ada66a3cc522690595258e4e8db8da5256d29868328a656dbcd290e9ec6c194adadaa29ec349eca552711696fa828b94e51ca7ab89d46cd54a66663843b3c7b2cd6a10e6aa1ba91665931abed54bea1b4921b314652281)))) (k 7 14 0x31cc351266639aa8d91ba8aa46aa37410c754cc4cd1be97a4e8d98e274c746d32910a7264a93e8d2534add494a2b4994899a0911f58e55b4a9699aad264b5afaa3b54df98ac433512488b2434e2614910e248a3a86d0459ce995564a0c3722545415a6aa604a0b351d5c434ae28e9c6f29e93519a59ab4cb355624f444ac53329)))))
(br 134
(br 108 (k 6 11 0x54d03206166812452b8b9162049153b54546b6b49ab251ae4ad171b695b0e4f1112545daa186b0c9d174953b355120af26c9f5ab5c9aabe8ea77434949fc5cf71b) (br 88 (k 5 11 0xcd061a4b2724b0346d2263ab52109b2ce4e98a76d515731d2152966cb) (br 92 (k 6 12 0x12f13b5a9862464b2748435e426396a48c2c12638a4497d06b685a7a90c6c6194e2b69ed663608f1c56b5b4a64e8bc441bd4145ca7488f224b0b90b545aa4a37a2ecb) (br 144 (k 3 5 0xa7a5665c2d1b) (br 148 (k 4 11 0x37ca70914447120d3d53ccb93aa52b2570b) (br 136 (br 158 (k 0 0 0x0) (k 6 15 0x13f23d6f33c1c522b555c2d4cda9b7cc39398730ca750656978619af5949e375b5e48d9ae81ac616aabaf35b32e4f51)) (k 4 7 0xabad2814c4c723656a4541)))))))
(br 146
(br 108 (k 6 10 0x585511aa3543ea3d222cd3f38af445d27b0aa35d13b3531a448564d244a76ba268c7164774663a9eb0460a7f21) (k 8 15 0x16691504b4a7f212866b8b888a5e9c45ed04b499f210de9126693cc51e17a61104cd1173792659a45412ca59a7f2117b314c84fcf24cc85414b53102ca6d7a916a852985214c5172cd96b917a5cb0296a522f642579865a99a295ae56d4728f3f2cca59d8cd484bd98ac466a3a6ba4e2e4cd35cab9b659a66172595a8b963c9c4a69e10ee645ec28cc7445cb245cde23a5963d66ba4ac2e4a5a7a63032ae474b92958e2eac736d31998595ac9c55d695ecb581a2ed7b888d575591721853adeafb2711ad714a6bab2ad24e8da2ecd9a8d708d5c9ae98e344689a6bd7436e165ca2e8db3642c1))
(br 140 (br 141 (k 6 12 0x10327efe57d1c672cf434ac9ea873f5bc36d2e6094a5acbd30d416b86fd1e8665cec56ed2c691e6ba5630db26399727) (br 129 (br 111 (k 2 2 0x274d5) (k 7 15 0x13a63aa46385caa69148495a16c74795b534b32271e31d21278a1dfd2b3f8a74f89d2acb954e7e9913b52a4e584ab31e3a53c8f243536b93d274995cb042e55b93a626b95b49ea663c441634f45d36265722c55ed5)) (br 133 (k 6 12 0x14f2ccd719c7b23ca7b2cd502795e8f2a6559aa6755e9e474cd65a573356c66996df13aa68c28e91d35d82d9) (br 149 (k 5 9 0x133264cb14f4feb656efe574ae9866795f651aa4ca9f335c95b53d9727) (br 151 (k 5 9 0x65947a7c9c2fab5c5ecaa8a9f3b2a75b29e90865e162f33) (k 7 15 0x5c8a8d0e3a35d8288b64cb09d3553da1996df0771ec9b23c2f8ee47ae6862d36b54c8b2ae9e2e5ae45d3f486fe29f5365831cd9ae95aa699b53ad92131d534fc37cc3364c79fd6e760b941d0c63d6ca19beadacdb7272b6a7a86484cd37d9619e6facd4332e2f33)))))) (k 7 12 0x17d88a3b032065c957172f42e63ab297aa6aa72113e9fa22448992bcce9797749e3625f1b4795a46c8da9c909c481ae58253c598c72a51e304a94f8df0b2f2aa9765e555afab6bfc4431d334fa9f174bc2d64e6b8fe97c6d972b))))))
(br 147
(br 140
(br 108
(k 6 12 0x15331c2947968922b0a8290c94a0a4a68c6c23e9a4e87b4bcd186c44254892469a1fea52acb30c752b52599574d368d72e67a24497a063a45c6f4eb04a0a668ba4a1a52a2ed2b1d51d5ca26d5)
(br 144
(br 153 (k 4 6 0x1979d24a98e346388fda6a6bbd74cd) (br 143 (k 4 7 0x20c952ba66ae561282a1a76cb354df) (k 7 15 0x14fa0cad032573b27e2746d1ff5d3358231ccfa7cff658aed4e5e4954d275aa6fd1ca08cb1ab4336d63a3892d1e7681e34576866be0c13e7fb2d2f37d25a3de450e8e818c135656cf322d1a4abf8cd5750da78c1495ae4bc27d326fd0c5d9bea3ced9751)))
(br 102
(k 7 14 0x32d326fa2298aa57126294a4ad14345c96268a629d96c54834a4c869fe55aa71a3c865da4df58912445826d256478d136d2b53c89047b0e226fc350647ccf4a4a1d6cbe23cff9291b23c9d89972912e21a34353d4d1a3474ee06a993b868cf8b823d3f4733caf53e575717d2ae92d4cb9959b62e62f33)
(br 96 (k 7 13 0x17512a9d0b15d49a4a4b91e8bb23cb92cc95967694e8d16c55a9109f5f4935296624d624e89356892ab294d7452ab34d0d14894aad2073db49b435cb0a3d1381aa644e2e4ec4f99f4795d5c92af251d2f506ba20cba1229d5f73a11e98a7cb920c36a469a20e7a4ae3a0da68902a53fd5ac722e2578156447a3ea5aea7a56863d75178e92b2b6261775d674ad475222568ba753d125aec757333) (br 84 (br 174 (k 5 9 0xbb4ac2751b55d136f9974d0df4fe82a6aa26897437e66ab98e20d4d1f52299) (br 186 (k 6 11 0x2b2b2a5248b224fe62ad14f5e66294c342533f88b229d222bcd3447c98d6ccb44cc31b689a455a5358d20c61ab53a32e1b51) (br 192 (k 6 11 0x81a7e56a746d23e65b5486c44979aa88899a62d5444aa1be998fa889a248ab499b54da264d54453b69) (br 198 (br 92 (k 0 0 0x0) (k 6 15 0x5da6d1f1be68a3a2aa6661899b5511534bf5b4ac274c73fd5756a9a3391e0d2ad4ca5e36d336fa0c0c258d45aa4ca546ac4ccb)) (k 6 14 0x15b23d4f32d1322ea7a66689b42ea228ea9a244d11be589974d29bb1266d5444bd36da46f8c337d3388853d854f6b252cfd0d474a9d5c6d29ec74cea29d))))) (k 7 14 0x17ab0a3e4a91122246c232d3f37e822956192a642868317d4d44d5a23e4a8d9be112ad22e6fc362222e6394f86ab56223689a4ac6af51d29a45f1a1ea4a89aeaad4c8812b4df23c6fc3492ab6a68a535cb35362e81841af4c74967e4ccc7aea653b51))))))
(br 152
(br 92 (k 6 11 0x23e57cad551828314145daa97982911025eb5c4ce3e6b97c223592652f5a56a96896c4cd760df42f68e5d96a484bd6b8bd4884aa465a5b52d60c9497a2e81a1a20c91549b6cd) (br 84 (k 7 15 0x33432d2f6389f31d2b559aa40d514d6531305a5be618cd4b5815d5355356b5b1bea6d96225882a2b56faf2a79876394c3415b114d966958ad265114bcc1418ad30456d3cbe37e264ab445b4bd336ea6a8c148559a681a25f22d5b6915ac115694b36231f) (br 148 (k 6 9 0x6f95156932d11be58a5e4c996cd058eb6912c4cb868ad2c49966c44c9b02a891335dbd3fd5abe8915446d55d3366a7ac1) (br 172 (k 7 15 0x5a492956cd1bf2d1162d6a29699a1cab4991251755554565b697d545bd56a7a45e9a156beda59a494558ba6a9ff4d24aad13f56df565ba96955cc7204a9b4419254528e437d174f6e2492665ac11326f92b35d4d335826ac848690251e5a4c856ad49968975124991ff4d5f4ad2e2689332d608813459b11) (k 8 15 0xa3c465a91544226b6a4aad5ab44b086d4889a958baaa92b615a95c65abe93331c6d2d513244d756b042a2d148a22968ba87a8d5f53d4b5822b44b8f65d982ab0c127e428f6696a3052112f5592147b34b5dc89ea5ac1102479a258b34b5d4a64494df2c49932ed21bed12659a266424f4cd05d2b6da2b6fa2ac8f669659eda582790b51fe489aec1264cd4850d24a60932d11a24c8a0a8f2d48848cb4ad60c46d28915a688b54c89996a9988890d8553112ab3fcc760856b444b6d311264999a92b6d24cb04d22d4899aec1183211be4c98290b44f379)))))
(br 148
(br 134 (br 101 (k 2 2 0x25cb1) (k 6 15 0x474d70ada274368962ad048b035b44f2a5691323cad618c35d9ae4fd16bc93f2b4d768c44546c68e93f25a54acd1d68a424fd1388b7c2e4b1a7888aa521475bed5)) (k 7 15 0xc7111b8b44db14b88adaaaa37350b5574d1a3c0cae953a09a2484b1344ad907616f82d5416096968d855a504df6594137daa2f4d11615b56aa09be68d1d9b18e6cd56362ab354855352cc2cfe231f16d35ccd2e5823455a6a94b5053542d961a35d89aaf4f17237cc32d4d96d8d95e856ad4c337e7e2a66cd6c95688bd33642182db40e27430d18d9966a9bea192f50caed5e273d))
(br 144
(br 134 (k 5 9 0x11f354cb1256a9bf3f1966acec9296a32d526896232d72444d56cd0d2f) (br 149 (br 106 (k 5 10 0xb0ae57f0c15cab24fd8d6c99e859715ce6725614548dacb) (br 101 (k 5 9 0x1334951f29e8fb1c50e9e4cd4f2cd3eaf95f50d4f42e9a50e3f5328e5da165763f61) (k 7 15 0x1125290b20c9d24566b91535869ad918eb088f5584e99a891e44699ab914ad9928a5334b98f89d494b96bb040c15668e99d3c5a51f7f11f5f1669f4fe4a3049f4fdae8f85cc7d33a1a649989f99f996a48956569182b6b657915eaf99f33928b0db4a9ac2832dab0ae63e2e5af11))) (br 107 (k 5 6 0x13a5cb05110c14793a444b155860a55032f57325) (br 161 (k 6 10 0x584a7a829996ac113ed1966a9b2cdf0e26595d2f572d513e5d85dae6a7ccc3b9b7475c85dc7cb8d4547a9832d73715a5ab2514792ac2d1) (k 7 15 0x99a176951c85e4d3f133b6933aa95db085599c51ee69fa977f2165ce667b09120d726ca3e4a24a61d85555b447b4661d4d634ce221599daa6b9c953f2a7414cdaa2c4a9355bf1f28e5d8994f8ff62d7f33244e14ac9736113e45ac6a9a6e3ecb1aa6f96352ec21a12c5415c8b4ccd414fd326cab3551335c9224fab371266a9d1e4b4f1552acc751e9e3355d2545668f2528f1137e3ed1)))))
(br 136
(br 134 (br 166 (k 5 10 0xd18faf2b2da41b49d45cb5a1a6a5893f54d44244bb4ae866ba6a2ecd74ae7ed9) (k 7 15 0x59424b5f5fcdfadcb51f0b4cb4b9366b6b9a568f8d9b095b4aeb33f27f2f0b52b6d15965ab0ab34316137eb60d1adda56f2e579366a6ab95ba5cd4092da522892c5793666a0b3b4ab725112b545c2256a8baa4b116a8bb668614a89286add64d91626cb5e7f51)) (br 143 (k 7 14 0x6141b353599b48b2aa6fa668127ea9153a0a4a99b1c494895a9526cb44aab36a595b494df31e7e99b6ca1ab6186ad364ac9b34dc28dfb6ac2aa8db344b992dc432b2268891304d12a4d22a4d1304914ccb216954db4c17059149561cc8549a369544c14488d275b22d4c133573350b6da5526088dd059acc9726cab25066a5054db09a2346ab2b) (br 137 (k 6 15 0x125322d49224d99116552688beda51b44af26c9733526adb1252d4d1a1a5e9a94d5468f031224f95a6baab172b62375ba685c98f4d998afccd5b9a866cce821b2c72e466c6cd5a38b4b0565366ab2b) (k 7 13 0x40cdb344aaa8e5a5592e6e2b313f4bd47ada977f2f2aaada26aca15663db666585af65d7f4feb62a6d95f4d51b2488a3cfccf2ce645caf2b4a669fdc4b48639664ea3db256cd4a9ac23998ed192cac5c56663a2e0c76093366a5a9f0a947d7ca3ab77f95b2c479565c832e8eada7c5cd7caf4fe56d717f68a666586c9321aa7f9644148973990b34acdbb4ab25cdc46656f6cab27fb464b43))))
(br 108
(br 160 (k 7 13 0xa99823069a29b3f4d63654d3592c7c92a5f4f2a645e4b4329a9aa3692cf46093292b44978b924cbb6093547b5c6ba762cc8ea7a96b26c1165cc88a42d6568d353f928cca7e4e97b254c88f306364ec59982a6a7b254cdab2b1175a64aa185f495aa97a3713) (br 176 (k 5 10 0x27ea3a5aacc9492cd492cf54324b2b0bb4ae366aa5f0d) (br 184 (k 3 5 0x6ac7d2b4352f) (br 180 (k 6 10 0x4c9aa911031af5d4d51d92a3e89b04244d70bd36d564a495824cb444bd3f4d55392a26177258684dc94994cdab51) (br 188 (k 4 6 0x4ad0d26a28659d34b9d6ea325) (k 7 15 0x15d4f4408e31d4d49ea6b2d2a69aa36244288c4c1704a69825b72a41164719282c8e3256b92546e2646c8122ed586d4495869166aea9b59928ae94d4fea3254c925264e225aaec953d4ad1311d1b64a8fa269ee65824965ed11aa8d8db45d5322f934fe4a4962629a68c6d2f3561b9115156c31c9adbd7dacb053f928b7afb254c91f4352b44e36435136aa5f81))))))
(br 92 (k 5 9 0x99638b32ad6a99c7c5a5992c9695349d4752a9ac944b4ea4b64a66c4cd7) (br 88 (k 5 11 0x3fe3e6ba267553592a7a66da466de489a3ea91323355ad1) (br 84 (k 5 10 0x4ccc718e56c4c608ad1c49556e366f8ab89b4421ccd4cd832b15b0d) (br 76 (k 6 13 0x4ac7d3d35c95a2f1327a4ac9402dbfea3254ad135995a5654a2d2b347cd74ad1327c7faad82156c13c8a8c952b44d9ad1) (br 188 (k 4 8 0xdf4348989999b2b4f4d718e8dc4d8341) (br 96 (k 7 15 0x25b254d51314d584838f9966ba9ea18db4ad359291b496274123e6ba9e0d325a1a269e8b0c7d4335d3d44c4ad176892a9a935d0c96835924a9aa264923a9e943345134f52536a7135466abb6115656ea452e6682791692e299aaa66c7d3d1229999b2b35c6ac4c9e8ad48aae99e668289) (k 6 11 0x16725125235114a5792544b34b519a7921b2f02ceb2248f244a46a25451f44d9a54459c7d135ab7c4881a52351ac836922690e449668a6da45989236d456a2368d2044bb3446ad4f2ad)))))))))))))
(br 129
(br 140
(br 144
(k 5 12 0x1256b9826a96651e8651e9e14f476fcec2e58228f598d9ab2b0c1a39bf3519a6fa1b31)
(br 108
(k 5 10 0x5855124a53c6c7fc44958a58e847a36a52edae5ca267fb04899fed5)
(br 102 (br 63 (k 4 8 0x5892244ab4b90a592a64a3a7ea8c44df) (br 72 (k 6 11 0xadd0d0b10b8da4b3b14fa3853cfd1346d5dada173513f225366ba266647ba1ca44797d264c33451d55652869733113e33a9e6795a4a51f2b) (br 54 (k 6 11 0x51164539564589aa951ec11a4791f429d06528fa53c8db7d3646d516351ea918298a24949822ae9a92a3626e223fdbeb1) (br 36 (k 5 11 0xab294a91658288913525325c95368d5c2a535345821f4c12662369) (br 180 (k 5 9 0xab3fd0d2e44a525a1aa6a78c137d2558e768588f33e565b) (br 171 (k 7 15 0xa9154791126112c6fc44cf2e492a929aa5624b3b18258cd4b0a1b314aefe259815462223d2b67aa65c96c1658258861445536897229c9b23d81548044ed354ad522c89d1a489264b14f9536884c345324493a49531a8aba25) (k 3 5 0x135475294ed2b))))))) (k 8 15 0x58d294d5312631d14a6bcf444eaf6f27a95c6c8e8da56a7ab0cfc889254891b4a494a4a88a4492a767f31f4a4a511494d5368a68db314971a2b53f495290cfabb1abd98f1d2233d60818ec19da7f1d0c76354d4c983251869298f294ed4498a4a4d58d1b4c726a7fa634d0c752ab58375276948999891b53525444da10d98a5694d0c2eb31475fe1b575476524c5294750b86b7c98a5261a2695c4495a5258a22d52769aa571b548529733d13433c9348826a226d5d54aad09135ca5128aba9d252ac75836909f9b435cb9a3a7f2b25689ca46b9733514a5ccf582494df1fe8e91d4ad4a1dd5333d2263b0460ae53b5d))))
(br 137
(br 108 (k 6 8 0x27b513443454b1b11e2fa527fb0494b5430e529ea2e9295f95c444b9662651b4454a5453d4a5832f) (k 8 15 0x182a98ecf4536d2ccaf2449332d1132506ada52d488c3a88d55893229ca5a6adf26ab5257252da4ea5a66de4c096daea5b3d6085a94e97b04b13557250d5d55c35e87511ff4b182aed1d3d68ca44c9aa224654ad3d608b51fe53b049db7da22cf1b50c4d5832535573591624893216a66952ad27a9937da25c4b135573491be9786696aad4b45aa5b252527fb7da22b47fb7d620992d51f6f5f4a3a5f2919e97b1cada8e27cd7476a296bfd8222ec14b5255ccc43a93e6b94d159a3a5e5c8be6bcf49a935a6dd5822c49915aceb1a86a9aa90c3c3ad64a5be92a44496daceafa56a9ac1b492f25e8dd0d250b5a3a8735534549325cad349668c328f2945d4309ba1a6b251225499a4ecbd3da885a94e57e4a68d0d1724a8b9295692545d234b2b6a6a629aa7b2b2869ecbe5b11))
(br 134 (k 7 15 0x605513546a9bf2111d6fa433116934a5aa8aca4acd72cc5acc652486922d4a730cdf548b529d7937d024acc335d13112524a65e8d96315294c75be0cdb4aa296ca47911d1233149a9aa8aa55a35c6bad4a926294b352188b444c64a9085d9aeb530c6ba9e228d9aab91ae08b66ca47925291569aab116697a3635cff88892c74b93fdaad9) (br 146 (br 108 (k 6 11 0x1363054a2e6433b2aa90a92a8d3c4465653976c31675be868595957e568ba7e57d175bd3f9d8aca936f585531ccb9a7b5c24471a88c75652968969565831d) (br 136 (k 5 9 0x95a5e8bb34c32868bb5d3f27e97a86a5a5b311695449ecb6861773f4b52159a5eff) (br 144 (k 6 13 0x2c2d72cca4cac3352db493b1ae9dd2d82a68d798d945cab24bed298a87973320ff60967654c5435c9138d13e5d93b6be0c9892b85de44ad435c962cf0d7609a351) (k 7 15 0x2acc72b616699225595252f4f6a231c55b350b9888db5d2b9686ba63595ab4466862ae922089569327fb356237cb32c6a24eca43fed2449434f6b227685a5e8f25e9fbfcab31e6213ba1a56cd28659c744ad3554d1b50f1e27edeafa7ed7143598bb6bbfe52c109d4899a588cd4b6626a85854b31eba4a92b9aca582b9)))) (br 107 (k 6 14 0xb48b995aa209fabaceafcad3f5d543948b93fc16a8f5ccae428bb047faae58da51c67e19a29d3f609b290ca4af95eb995a2f110a553b1e2b4c19f98f478ad4fd5f1b) (k 6 15 0x2afa53347f634c7a896ac0a5b1d0ad3055663c5ca3966538a7608ff6fa87212b62d52da189656ccf111614a642334a56095a252b094acd30e2219ac1858cd476372b))))))
(br 141
(br 142
(br 144 (k 6 15 0x5b6973f0dba3ca4a6d841d4d9555655b579838756b9962ba5aad668ac347594a399f79c98994cd29345615e59b2b09fca4aba7f5151e0e659af432ca9499f4920e48a56a1aa2689b30d) (br 108 (k 6 9 0x1693045ed6c4a67e5055f50d2d8bc1c29692839831311e5060e565292ed832b09ecfd3ba8ad21ee930d) (br 92 (k 4 8 0x645613352d2826da7e5498e8bb0549) (br 96 (k 5 9 0x1134ad612ba9fa57592578925683aa41af4757e569fa4b6915d2ba952a4d1959b69f98f29) (k 6 15 0xcf4fd0754486907575524a427edf5352fa8a4483a57816348396c494cd9a24a899ec4fe53075a95d45d494ae5ad1)))))
(br 137
(br 108 (k 4 7 0x13657a24a39ae9591147a94c125707) (br 140 (k 6 13 0x9927a4e8d1252bfa563aa7a99536babaaa4535224ed444895a3029f2a492b1e6a2acad6894d2b5b60cfaed1d332b54153656c10c1224b12eaa99a9574be5626c99245a24cdb6cd) (br 136 (k 7 15 0x14b5648918e15b5b5466a545432e63e4b67a97dfd492b233666949299a8ada1aa92b4b51525caf2cda0a924a5594cece5265e9ecaca684d6daa6aa4a6a449db4b1ac094d5053d4d582525356359a526a3470d19aa9219a4ba7d2f958cd86b5c1bea8db4ad5353d548a737d8355) (k 8 13 0x15335574c7155a38a93aa4a66cac51d2b548d74af124ed3d132d751d2bbc89eabb7f35d2b51c2956d246fe6ba8f51b4b449aaaa6ba8e35eba9595127aae8dfa8dfc86aced751d2b68d646dae4db8ce38b524c93da3a574915d6897a6d8d15e49d9aa9219ea92d4aeafab6a829eb04b6acaa0a92cd95866e3c9d4ad5a1b429cdf60a8248d749d3344e99b512a375aa84b551b3a6ad12e54913e57a5f2b2f5af29))))
(br 127
(br 131 (br 86 (k 3 5 0x1192c46099a5ab44bd) (br 107 (k 4 7 0x94a7e2e4c12c52b212326caf423f212d556d1) (k 7 15 0xcd364908cb5495b495a22d4972a5b62f721267531564bb6cce48519304d912ed12f4db2584999c4f15c7f37ccb0a69726c9d2cd1ca3a8292a7a96dfc5c8e2ada4a2c6aa4952dbfa448c894d9c2752b3f13a579b2631b642242b94a519365b60f79b5497abb))) (br 146 (k 6 10 0xcd11f35d7258a7f214a4464b55466a18f4fcd65213f1f35e4247db663b045a89151cad8f8cd5a5062d5554853613e48b352127eb5305aed1) (br 107 (k 6 13 0xa58ef2154cc32baa9a7c5292e5895a559864db44689b2bd0bd23d065c99719135b49112b67ea695d30d4d56e3f492529692a5ea7f432ba5aa5b3d) (br 101 (k 3 4 0x909f4b5132485bf19) (k 7 15 0xa9364334c14f4d99a94794d0c5dd5b306823055b4c93b6953d688c15a899a97210a52e702b7a96d914a559729d1625cb341c4ab68b06aa25d5b07f4fe8c33899344b519d3e48a3cad91c27c974794cad97227c4edef0e12ec759ca69b162948cda0a0e8e2a4b50be5aa66b68e2c14b55a19c7b25c56c9d3d92e5697cc126d771f)))))
(br 157
(br 134 (k 5 9 0x1a2589728c97656a94345ae4d9aa56cfc365af4d) (k 8 15 0xcd2952136452b225cb0430f47bf8c16fade5beaf430a75299a26ac12a227d9a60b44504e65055154a96d918329aa87f29c9f25c4f9ec5cb54df17266b05760716696ad12c52923266a52c156921304b508f29cad4db441626ad26422932142da35d1b6529764db7e8f1f0c1336320635dc7c609728cd1e42cb0c361d85346422bb21a4a7a5a65252cbb6c8d12f460ecc6c98359a08669826cb4466a9b21242812ecbd8cb5c8c9b223c9b32d1247cd73d8b4c84cd4b52e19ad128eb91ae35ed25d932d94654a50c23234a7d4e50d1ea547ccb2e42d5a247e428bb5d8236cd12531f26c8c9a22b49a5aad64db5e7f25))
(br 107
(br 182
(k 7 13 0x4353f4f52fa88cd4b652a4b4442d4a2ea529a9352656321095a5e45ca79fa053529642b909ac953e5065614f1f2d507496420972541da2c111f3d91e8398223e7b265073049e0f64cd34c141ce61ec40a64c15db6427caf4be56aaa92a1a7a4850d30e3f11)
(br 151
(k 0 0 0x0)
(br 192
(br 172 (k 6 12 0x6d66ad2524cd2665ad104fd1d7942da2b2c8529119489a3110ab264a52f4869228190a5a45d9ab927e23d4a26caf4a60ed912b5753e4c84fd5c56d3eb5cad1f92856a7c8323c9768a2ec1) (k 6 15 0x17a68d1d0b5be6b194355b28eb7ab71f0d1255218fa1b3f1b247cc15c8e2484c14d52a44596adcac8b9b24acb136ac2b48f2a0abaa893b3d1325ccb495a6a9097aa098729))
(br 197 (k 7 15 0x4f6568ccfdaf27f7f2336f2168ca568f27c4fec2b9ade0673fa8abab2a565968eadc7c4192e4d94e1dcbeaa266cfc4bded2b8f81b52e4393f1e18668c7cbe2ba66a971f17d17bf91fb79292b4892429489244b0499464488e7110e6d94f8aba86a595b2f68f2541d2b47847b6529485194445eae55f59) (br 202 (k 7 12 0x4d51f4449ac650d1855863e596e6b3965a1a1b3f242a0cac9093f95a0e8cca4a8cf431acd5756920f212d5a223e85c85295c9755a55121ab4c86224d492a1a83d2cbb1cdb247c9296b351254f9064792ed108166abb2145d8359) (br 207 (k 7 15 0x4853f0952e4cba3a52adcad3d2de4ad2957c1c505875d99ab7c7c28e948fa9f4359ab7c6495a0e5467e27e9ab65415a551133214a4b92b68fa0ec1a584d582a6ab7254650747ede256a8a3286cfc4f17c92c7c8bdbcaf5d92545ca3aae8bcad0d41d6f2573f2bc26da286c7d9b59) (br 212 (k 6 13 0x2feb7c1d0d08f27f1e4f67f2b0a72d4d92653d4f97a8685f56da31f094aa29112321122cd1e44fad5a2122d1444b54c9214a5115c921132d145d820c18fd2d3d28e94a7f6f13260aedb359) (br 217 (k 7 13 0x47d294b48fa0e94d6c54e3e4795e8bad6abcac8fa320ff1f2be5747161595515763e94a1a4a6573f20f4b0d9529733d13daba928ba8e9fa9641c9f4feb6b99572bd0745c66892becfe5621a4f9a23696a888b6cd2f6b9ab6a3a975125696a7aa5b0eaedf460c963f59) (br 222 (k 6 12 0x1352c4c123f1125686c8430e6a95a7b191225cca42a294cb485a524cc84c692290b3447912b5689214b6222168fc85294457226b6f2edb23451724aa3a568ba7d6f0ad29da295c7d8359) (br 227 (k 7 11 0x1773520511121444d98fa56868835bccb8ca944aa1a8b8ee5eae44c972bc9214352b8ca52cd12d1e4cd1332127e47912b5688cd21b214b62215e8f94a9fc8529445724950720f4b2ec736c9354ac838b54963e9fc844653d4f9064792ed145d8359) (k 8 15 0xc14851123e95b644d52bd1afeb799719242888f24850d14f2b8c92194b3486a2e23e86c8460b65294a97ab924266925534488f24cc8454522224db2d0b63692226642cd11e4fad5a221a4fa2e9125a90b462228e57a7e85a3f214a5115c91f41c83d2c5be9a839cc3d932bb6c85acd44fa7e8fcac4ad4e9296b21066c7d254653e4191e4bb451760d64255124ad3e86ab665894a54772f57223e9fc8494ad59bdb15d2ee6abe90288921444bf997193656f2ed4a4a490a04772f572264b95e490aa286c6529668cd216ad8cd5768e9f1a25c9b2af28e9aa7b7f21a56e569ea529acfc92a336f187495765f6ba56ede14cbb66c7eb3d1)))))))))))
(br 97
(k 7 12 0x4846dca436e3e86c44bb121364cd8fa7a8c8cd838ce20e2a4ee419ec8f8fe99083c852954b7c152df2663eada33115d8688d95060e7123e224973fa6426725124cd2d52241a3e5629286c44545529a8a98697b190792459ab48cd4a499968af54b455b59)
(br 102 (br 187 (k 7 15 0x1294cd5b0df29eb2485524c9625c8a9264b9586225565211a3ca9caa97c7168c7c304a92c4b995a528bb2c4acbb51e4234653071415acd15e55b9586895f2b15e5c9974799955949559a860956452e45f90c648f89fc7d795965625a95b4511569770d) (br 192 (k 7 14 0xcf5e52995c655b32c26d8bbd817c8f26d22d1cf92b2325ccd71a4fccf536425552b99c7c47d4d6099e346b72509934642608db8ca530715b68a229097247d5b959770d1214a63ead921546aa4a692689213464a4ad492ee1a153214a60f6d) (br 197 (k 6 13 0x2ff496264294c7cd125290973252522ee430743447d1933c217358facf5b23f3f41efe47d074650d5d89fa5b1f32c90c1c609726dc968e46525aa888ca5212239d11f3990ec1292bf97292c665759) (br 202 (k 6 13 0x15a419771f32d0709f20d472ee3e65a86244bb83907959cc2649d28edf1ee7e495192a50dad99e83a6c8693f5be324ae0e8712b9f99e2ee0eaf) (br 207 (k 6 11 0x4a5a32b32d4905f549b71f4349093f94c1cad9215d49fa66adb46564ad176592b26ccf32d5b9292b20c6594e559065f2ec9fa6e3e4fe1a0af2a48a2fc85193460f59) (br 87 (k 4 5 0x10d11f2b2424acad68a3307) (k 7 15 0x18d25661e8e5dc843da0eb507b9f88693f7bad9254352b67a0fc7129345224ad7930f474a6426946dbd87b41d6ba925213e29b04a533cdf23e3e4acbb839962f697aaf5b0f73f21a95b3c8cc1d3609753996c126c95b3d0725ecc92a324f9766588ca0f7f1a283a33552ed365f2425a919435072428ca5299caf8e32d0d464485768cc1f6687))))))) (k 7 15 0x8bcaccb20e86a324911130459249061d1335751712e562532b2c819cad2221aa4a327f47caf5daab670d4843470f6424852938969a09822c90615e39cad225a4c1aa89b082869371f2bd772524a1526ca530736d494f4cb4652524a53c35765f))))))))
(br 144
(br 127
(br 153 (k 6 8 0xdf25cbb59c945d5828894f6a8d5494a5d5483479554ec830a6bb97c7cbdaa62526cd54eab196b52d224c5554957707) (br 157 (k 6 11 0x66d059719262a4b5c51e326bd3caea9e6895d1af411aed153e9a2ecd79794f505ab1f28e5d8598eeb9acf47658d16b846726bdd1e9e3274735cbb8fc942d596929ab0d) (br 109 (k 4 6 0x28f0720ea4a1b4b326839115252d4a6971f) (br 177 (k 5 9 0x4b5494354141d3f20eaaa7ea496153cc318f2f51d494a63f4b) (br 181 (k 5 7 0xcb83d1c98d54bb12d4be0ea4a1b4b0b6c1e973f) (k 7 15 0x1311074c68e41aaa6b9972f2ba5a9866faec61b1635c9f65897c1c4f966cbbd935494b51974168cc35dc7c5dcfc23cc10d160d3497a9acb35494a9b118f92f4c61a282d7282bb0aed06cebcae668ac34755434553a3cc5350bb51ef6a9cbe0e2da5db06a39730716d68cb983d3d494c67f4b))))))
(br 139
(br 131 (k 6 11 0xcf47d6b50d332165d88fd2dae8e8b1c7e864c47558e66b905eb5d1d5ca741d67e53cacb5c97aa31da585daaa6bc7c8e93b51a1d842164dae52226cab6cc93445af532628ea22d5) (k 7 15 0xd52ae622ac5dac73b5285569e9da62c135426d76a7b2d115c8b966855c44df61c7c4c49894eb960a22d709d35c6d2a55d172cd608cd2e4bb286d76589d6a9bf192966b9761368caed7135d721af3b1aeaad2ec2295595ac5cb2cdf446a627cbb1829fb5d811ae6cced3a639ab25))
(br 131
(br 142
(k 7 13 0x4a58d5545ca526aac34728f4128f4d093564db948abae49529e8e344b6aa4d9a8d0c43561a8868ab361a3d2c435525c8a6c34d52cb315567eab85369f0d66555a09575065a9495716558d4dc68863795eaacfe562e4d55868f0b)
(br 107
(k 7 13 0x5ec98af71f14fbdcbc1f49351d56bd93660cfca0a622a71f5967e54e5e9a9315de8f4b172282cba9d8c4793a55a1a948d95e529b6894a8e9519a812f57251d296595992cac96a6a36753584b09732d4d69617ab9584abd4e8e23e57d053151e570b0d1b69534a52a23ea3a5266a04a5af57343)
(br 167 (br 163 (br 58 (k 5 11 0x4cd9355ad6a99b685ae42e6a66da6cb0a9494972cd) (br 44 (k 3 4 0x252b0ac6cd) (k 6 15 0x67097b35313389e3355e6fac75336cbdc2c6a9729499b332a694ac66f8a999f26246662f0675c867668f419d724b))) (k 7 13 0x12eaea9666ae46aaa4c123e85a67631335c98254898c2d33b1ea44a92954d0db691f4a50b4cd7292e6cb1a865053585aa2999ab8d0af2ce16a8a5f7f1293a8ab33929564948cea93655e3656115291528ab5ad6319d33618813566355)) (br 152 (br 93 (k 5 9 0xa1b1a96a9a66ae45950b50d7260d844b57254a325eb550d) (br 149 (k 5 7 0x8f2042a59ab9434d53263459a4599c44ab229cc35c9a24b) (k 6 15 0xb8d2d534d5574fd2f5955150c6accc4cd255ca1b8d296a9aae9fa5eb2ac77f12524a9999d72634aca334d2f543b088d2f5aa4d58d2f6a747054a46a640896559ab55))) (k 8 14 0x102869b6b95fc99b2c4d94ebf89fd950b4cc9fca6562aca94a6aa2e50d5ddb452e56b1aaa2bd765868f770a712e5621aa7488ab4a50d5d8a1a1699d1c58523630b1d04994cece4cd795850d66933434922ba66d1d0b5045ee8f4d4ce4b2b1654a5433fa66494b3ccd638f9335067ebb5c85399a4956317ccd338b399b335052529d7622522b957d64287595ad33488b929d2526692b36561beafa3e95d657650d3336c6792a999675ccac4c8ce99aeec6c3)))))
(br 149 (br 143 (k 7 15 0x2a686ac2a524c61e3d470a6e3d47b0aa694a642952f988a6aba96db5554c4a7976aed852f5c95314eb94a468d852f668a1d4c66ca49d102a78ee5a94eb96bb04549622a66221ab12a59a33531608b130529435ae171b098e94d3ca7b0e99182a6d0460ad5335cb2c4358528299db59a2d4d16b94323d871129a67a7e5851960ab24fcb3264b99d92d4ce62d5) (k 6 10 0x9f2668f13ec7e4ccf2625499a2e4cd576324ed4f3364a12e8f4a4b96bb044e94f5753b22e1a4ee4ad52c263892d3ca7ac75f2797f1728eaba549aa94d3cde304b12a53ecb)) (br 151 (k 6 12 0x2ec68d8d434cca5af65599666906a3d3ca59065db0c5a54da996154e86d71b32cab1d1d35a998e6acc45d9228698e4a742685af3b) (br 153 (k 5 9 0x464b399651e9f2517662d2532d115c88f44466a628cb2cdfa993b4458e29eb9465ab1f) (br 143 (br 106 (k 5 8 0x13f15daa90ba3d3c85ddc4b4614fe9e3ed8cac9475c8fa4893eb1cec0db4d4894f37e5b31) (k 8 15 0x3165dd4c5e966b91729d15953e8eaab1c64c9dd2e8eaa8ea4193e27d5530db28f176a3ac6638b0d3cacd04a728eb52aab69762ee77255c94d5b52d49492976b9988a9a3c81274b914e68d844c9125cc9429cd1b0b1329668812e5296bb04b1a1a4d58fa9941a585c6a6bda76a5d3c9aa775d61ec24ed7b58ca6d4eea1ae4f14a6ba7c9da9b53172b3a18891766bae444b064acb0489065d9cea6a5a760ff536698651d551d4a9a8661a0d1e3365286b7c51d9a19b59a5ac65656320d8632c68d0daf11)) (k 6 12 0x17632cb32bd4fa3c9414c7753e4ad71be32d4f2bcd537e7653d4737e8237e63191ab0d29e19b6753e4a37cb38688f53cc16bd2c6f9aa2ce1b3f))))))))
(br 150
(br 136
(br 127 (k 5 8 0x14b2873f1666dc1c4d60f330c352d2f8692f297339a8a1a7d5713d99adf636dc4cd7) (k 8 15 0x14b32cd758c27e599a3631773135e86a3a2e176a3b34a3cc6970711751cb34d44a55ad183a4b3314bb299e9ea66434a9176c30cf2be969aa869fa66a3b34388a943572539973115b2c5355e4d94f61a559965cb5e0f2b20ea1a7a929af2f1173d9164d9b650c8ba6c8ba249ac1d7f48860d64b11aa6d986a926a89265295693d4a4346975b33ca724b6f1a258ecf330d1b8ac66d98e2acdb31e67572e2b1aaebfc5d3e0ab68af74345dae2cb4b5653118fa5abf3311e34f4bafad699a0f5b2caadd5d3515757e66add34868993669622d52c0cf65713))
(br 108
(k 7 15 0x35d13475174344adae9d84eb5cc723cb98fa2e89c9435cffb0a5e4be263fd1da1a7a22e9fb5c4aae513928b947c8b972d74751395b043fd1d8fa768ba1623b1f9589b92855a24958e2b330626d50e26b92260836d82a6a4accae4609329d2268eb54ffa09a235c205712f57261d654f3fec244d2545cd1436a221b4344d3342e5307)
(br 148 (br 134 (k 5 9 0x66ab47132cd515a6fa1683b44bb1aab9068a82ad356c6a9) (br 137 (k 6 11 0x3552f14f83aae97a926aa44689b66f9966a9715253daba7c68a6a6d8cfa4a7aad172ae932609a31d26ad7) (k 6 15 0x2c4a19435c99a6baeac132c66986df1726fb54334d71b69fc76870708eb44b331e3e9ecbc47d3da1bfd3b4cc2e63e6ba929ea770b))) (br 104 (k 8 13 0x63aa686863ab4c19888698eadccaa441d224c5522acc7bca6495a5e4960e18f4189856d061b6911f2764950737e630bb4af3610d78f9318993b44d174ad4711e5693331928892648ea3d25a6898c7d1d4ed3345d136f898aac2a5577d58424b0b98c360f590a3cc4c335cc78fa3a1531f4ee1a5e5334ee2e26ac1171609524cc74d7132ad13297a4ac7436275112e4c98e54a8644e5e264c792851d4f92ac261c7d1d55d434bd1e47d1744dbf49) (br 96 (br 168 (k 4 7 0x22692b6c4eede6ac5c8bcc48ba766bd4d35) (br 172 (k 6 10 0x495135e53d0c2b90c71ea64bca7aa923e89cd49ed743882d4cd5ca078225517124da1ccb5224b9b88998da63c7c33e5656c4d5331) (k 8 15 0x4cd7b31c4d50b227854f4b2adb3129a4eb62d2b3ab6c9682b928263af62629ea4b415c8254cda0902b9725338128689a5635e7a11a61244712249593e5da3a6695aa91fe549b663891fe4953d0c25396aa083a2d52a92cc57218e55d4bb79ff131ff1f20e95ee5537120e6b9fe316becacd789a4b791ae5ca1683a3a35626bca7a5c64a1af0b31cff2571354d1f0db31ee32598da48ea869e89523aa79ae66ae4891ae8e9ff698f96d5c5795a64a2248fa3a8baf28124ac4b52bcdc66361))) (k 7 15 0x9105a9254d65a8609e3099aad9288b925aa6fd242664692551336923096b7921632cad37cb5335136903d185aa38861569be5a9a441d2266a64234932ad96408e247883a55494ca4a1174d94ed524a9917a5c5025352a868924ccbe92c1d222050d66ae45a4c7197336a85cc4d2bab8d51aab1a689994ed547a864c8b923e8590d48cad4729b1d2ee0e6f95aa9))))))
(br 153
(br 108
(k 7 13 0x4a53d4751723a2cc9122626d514f1de3a1de8244e7a94b0427c832edfe23d862453d89a8f110ff608c189a22d113b44c612ed8247541305516a89ec4e23191136089ec4e232b2268e93e5da56a38d1306172528294a4a4acbb619174ae2658d47a79ff07)
(br 96
(br 127 (k 7 13 0x2524a4bb59a63250891dcd12b49792952a1c442b5552ee828e9aa97a4a24aad58cbb8892554e631f1b6c78db14c8f4faf615f6db7d6f2a5661a37163844973115655528eaaca4a8d066a2ae97ca49a98e68d06bb130ab2d4a5689525997707) (br 102 (k 7 14 0x25f1f41c4967ea790732e3e15a35c6511506de2570755d2f32c6ba98ac962549331922731446faab15922662a88a52c4a927c878c99468952163569224193e95d4c6ddbe3e2636f5f52b89a3c4ad170f6448ee43aa63244d6fa0a749aaba227414448e9073154911409b6b91774fe563d9be6588891ad12af2b36e269784895ad12ee0f29) (br 92 (k 6 10 0x4753b1225d91744eba2688fd54bb9e850e3e92d763b1931a5aa7aa6a3abacc48991ab6a1644d3f8eca48392b244bb4c62e2a62711) (k 8 15 0x2b48d534a79964ae2e8fc753b04fd8eb257c8f33d4f95aaa3451955467a228ccac824ae6228317344479668bb6e3a13e6791a888f4479aadf25d224ad313446dd04959a26dca44f93d95c441e9be4ba44aa2ae4ba7c8322e6dc74639aa912f86791b2950531257111111e8d56fa44d31320ea991f13a3695a9ec4c6659eb4aa29ec76320cf4be2695a3ec718f3b5bd53a088fa3aa92651923f6923bd5544558972a58f759896912e6f917b7c4e22a5))))
(br 102
(br 92 (k 4 8 0x40cc541525195744ae0e65aa4db) (br 104 (k 7 13 0x972948124c9f5683a92e52902ad8391d1dc9f4c899235071dcf6ab12e44a622b49183a5685ca492a564882fa4aa4ac6ad0b6b1a449f29f2b4763e8f04fa0cab30caf898ee6351e4bd118f8ad2460eff) (br 88 (k 4 9 0x10712b51c65d8e22a089f98aac83ca4ff) (br 136 (br 76 (k 4 6 0x2269d23c61aac83ca4ff) (k 6 15 0x16336cc3274ab011f75a4aa6de11947dbdb6958a94acdb9495713051e9256aa62692bfc4d5314ad5307123171567f9c42e6a395a95aa62652447cacbb8fa0e81)) (k 5 8 0x5a66267a5697c4d07141b7a62a98ca25ea941e524c55719)))))
(br 78 (k 6 13 0x32d071075794a23a52aa55d409122b4cb356e24755da0c64912d49284952265d7632b9122618c6a9b134f4a8a0eff5497311) (br 90 (br 174 (k 3 7 0x89a0ed132c992c4b9) (k 7 15 0xcb12b496d250d25aca92d12ea8ea4ab91724c869224992e51a1e8d1264b926861aa4da3fcb93e9495a43fd76959f4a6ab29a8dac8e06fa2b689a4aff30caf56a7b1107f986a93455a46a3b2908f41da24c96224aff4f62351)) (br 174 (k 5 9 0x1574bd0789996a922695a0e92b4430c8998699099899877554a4b1911d5c6268ca9ab9) (k 7 15 0xc72ae26aca6283a56d12e50b0fa36953354c730d5abac647fa262266189198db58d36863a44af2263abfcc3569133fe9b1117a1231330cff56ca44be531d0d192a5e83a2e898c79aa3a41d13475524768225e92b1cd58c91341c56b4a5eaa5194765229a9e95a1b6c73fd231330e2351)))))))
(br 133 (k 5 7 0x11926294c351715d8c98268c74345314a4496696b1f) (br 139 (k 4 8 0x2ec544cd8c98268d0d4b23f3b) (br 151 (k 4 7 0x86a3235d6c8359c4da9743) (k 7 15 0x18da89820bb26d5a39a456a4a49d22c8894e94b6d9a15329445871f25219b1f88a630d183250b1334af4c6871923eae894b46971d11da899a305192a492a3b29276d2655474755de1b1a26cc3274bb5acec41e22a189eaa343152a19833109559a933b8c8db1775328f3b92852ea2aed0e3aff)))))))))))
  · exact (br 96
(br 110
(br 144 (k 6 11 0x244d72ecaf2c579284aca9aa8a66bac648b94f9295749666122a7a3ae453666bcce4508ba40962a9) (br 156 (k 5 8 0x11a50933535475948a1a4b1244329e4db710c7578a717572a9) (br 168 (k 5 11 0x28e50aa4794f42ed2a22b32564da54c652f0c72453299a9f270cd40840932ff334af54c7525) (br 186 (k 6 13 0x1be4c8b4b82b8d9547ab8e13347099a992e6a7a56b9466661e459a64922e58e810f28c919d69421421ca5759626e26d17e95a3285a2e5daa4494df44579b4a8f35) (k 7 15 0x102b956450aa5191b45995257911585162a45f952cd09532464584ababc750b5392b49d195e543176b8c46662bd6154cc72328ea26ff6f961334792668585395f4f5ccf21dd737110b034cd408f3990da5cac23ca17352664b6908111492dc492cd49a92495b488891429caa66a05355c9790924a8f20687b6537db9584256cabca6a2162632034950953211966a4e5c9ff57117aba6693d355381)))))
(br 107
(br 90 (k 6 10 0x2d886204d62652d39a7c4fafc97040a651e5ad571328fa9844add579b89f9a31d49d0b495115d6528b) (br 144 (k 6 14 0x5885b61494aaa6a29cd1b0935a189992b344d1725859a26aea92e34a19746d1736d2c2ab9727fc75391129c935a99ff4d) (br 180 (k 6 13 0x1533fc9491d2b5024a4da15a5b5e50bcc8bf584ad334b99a92a20cbb30c9419a8161495b0aa639a528b08f2c4733fcda245024aa9c4492a9ea5a4b91a5687fd3d4ad104ac2cd12488d6152299) (k 7 15 0x12d22e89465250a7cdee24df0abece4b6951a6892d459acc9592e65a3348cd454d4e54b42c9c9732d4ac68c4c8bc445c5999c97325c6a448c97d9ca4a296a6e044c9732d04db8afaa695a23cda17ead40ce5239f1128c848a65892c27fa6f1914e52e4b292e7022b71349c56cbb92ca494ac31d2d719a89251329497234492cd174949fe6d14e252bf3464b6d24aad1139b9ff4dba93754c9e9b67357))))
(br 104
(br 82 (k 6 10 0x106ab54d37039205118c84898e69ac8a736cab31d3220d527313d39ad2548c48ea56bc8694f6d251d1d4aeb25dc2d1bcc78c8bf2a69baee37a0d534f) (br 127 (k 6 12 0x24e90d36564895b4acb54863a930b38ea645b51d4ad668d11aad0da5b53751d1a29e5629b572d5218e91956aac50952474ad5592edb) (k 7 15 0x1474ac4695a1b51d0f48d142690e6b22488d4754d8c88d4c9120db6d16aad47652912c237a6e948a7a5f2b1ed0b639472aa834ac5a8f44d10689cf441cb51d55845a5441d3d2517ca5c4ca76782ea0c5f23d6eaf12b44c2185ab0afcb0a968f5584ad1d3991e9322cab5388f26e5f90689a569929d6e10245913694cd212dd5ecd)))
(br 137
(br 90 (k 6 13 0xb4db53d2344f575664d23c9129cab49ecb4225395694d1757d2b52dc29142a6cadb559948691e489c29b418f698ea5a2e53e48a54b4a4f35) (br 72 (k 6 13 0x10d3e5faee638bf66ccccf17267966a719aa68c74a4cf8e95a9cb7c8c8f2449729cc5c5fc942a90299) (br 99 (k 6 12 0x2568317e5b9564bb6c464bf498e64b906532cc5b847cf4bf4996641b7c6dc5c2a67a4b63a2691a991292657e5697325) (br 153 (br 88 (k 3 5 0x19a67d1c7fcad39) (br 165 (k 3 7 0xaba7caf5bce137ccf) (k 7 15 0x6dbfd6f2fcdf33cc798f6d84fb6ca72cede3357e2b5fe5bdc22b529475396f8ab6785fb6ccd156cf37f9e2d27222b324092bb9039a7cb725db6d5b169d9169596f37ccfbbe8c23caf33d724ed2b7fa529b97166481dc84dc4717d3edb4af4643))) (k 6 12 0x99494df28e5b22e539296f9b4495174fafe27ede9796e7f97e22c6b1cc7b2b6836f82ddbe92a2ea3e34a3dddb757)))))
(br 149 (k 5 8 0xa52e46351a8ea9a90b84a3a66ad93353ca94d5724d652cd266c7) (br 146 (br 89 (k 4 8 0x2b52d1ff1d2bc4e529265222455a57b1cb9) (br 83 (k 4 10 0x2b4cf5e496a3b394a479334b92ec99) (k 7 15 0x9cb6c4772e831b65ddcc559fe546529cab423ed23fd12474f24c98d5557d4b4b4c7572216addc5219cd3c32e6fa7cc7244bb4e4ee20cbb4e6e615e5d922cd448bea9b594e69e2ec6931caf294a8ca53956cdc6691d2d4ad294cf2bcdf1021cb34c7b49550d252aeccd476b22bc8d4744088acd94881255324748d4b463afa6d48672bf))) (br 144 (k 5 7 0x585432c2b4aa29aaaacd17f2551e5f9662ad533fd4f4d) (br 102 (k 5 9 0x4a4539065f9339b973856645094a5a622948a74c962a915b6052951eae48ad335) (k 6 15 0x13545c70ccc8b264635511fe5794b752a3550ff2f94e709175a15e52dd5bd697326366a54ab488951d6b322448a9a9537d1c2528c75ccf431c99a8a734d199704ad94e55409522ae6fda5816f52b1d)))))))))
(br 111
(br 144
(k 7 12 0x264c7554639ff4d2aa9aaf46db16a5855d366dd1ccfa194b978a5d3c4dae65ae9f4785c34624a8a1b4d26e86dd5524cd799ca3229b474e562dd09b96259a253eaaa732510d1b47d5345999e8e4cd0b29ab093347419472aeaaa656149589488a72644cc344cd84c73fe3ad1)
(br 150
(k 6 12 0x2a663a6e7f8349323cda4ac94b8d31e1ae1226a91369e95a4dd3d9cac4b498e4355a4450ba384cb1d618eb44a4a7268a2325)
(br 90
(k 6 12 0x2444fd3e9c92257c451d04f92311384b10c6c6384912c4f257c4c4e5632501e64a89ab547446d20d23cab6ead1)
(br 156 (k 6 12 0x1472654d48c34245b737122c7155489b42053789a162f64a56e3237525b089363ac463afa8589b2446da66adcdcada9ab5c3632a929a9e86d6e94f29b5b4f5798698f1129a8e902e1) (br 102 (br 168 (k 6 11 0x113474bf14d89a2e55d3331e3a496aa4a4a956a8ed10c7548b4d0d3f8689968c64b1a8eb122686a2ee1) (k 8 15 0x18731c68a2258a336314353d2f28747b194f4bd47c3da467af2ada8e56ccf51ec6464ab574cc28f0d54c496b6a197f29b4a6e99cfc539534de66af1476394351ed251ca39e4a3a2eae125b4a1b5b29d434de7f9927619e30954368e63122c67916ad13e5699f63556ae2b494d8d55586d21329f2b497a0d8e464dd4955518ead998a7ab7113750ba3dd45096226e99c4d0b14788c34dd475524450b45ce1376b221a6897f1145d3219e8b51c5850dada17632b6a3a6f3f4ce338d)) (br 186 (k 5 10 0x2ae63dfd5551ca38ad27d5589a166e9622b57158d558c8a3c362369) (br 168 (br 60 (k 5 7 0xf4750b11ea448c93331da270c744774a6ea1a94d1c344b148a6655) (br 48 (k 5 8 0x31ad12842b45d53632a90bf174af586325528e56a2e92ac4e1) (k 7 15 0xad8caa5292c4294ad2f5a24744895ab4b44266d2b58adabc6533549623d0698cab2116abc65174c91257942434ad1221295ad8a9b195482b5a238aa47a2329145d6292e34474994344c97a91688a9265614ce3258954e1))) (k 6 11 0xb69475fda586ca4b142c44f4b1d21a568adc684a2b4ba13b56d5f7a27cbd3693f34b2931f8a4cd9355d6b1b7631916351e1a5b4fb11))))))))
(br 136
(br 102 (br 150 (k 5 9 0x147b4af30d664b2a678518e99b4499ab69587f31cb5869a2a924ac2a8e959ae86952b9) (br 198 (br 140 (k 4 8 0x26e45d875ae7e5cd6c539a34727e57aeb33) (br 84 (k 4 6 0x11730c9bcccb59870d08f2668e9595ad1) (k 6 15 0x15e2a8ba189025092238ad4b2c95174cc2c73f4dd4b51db96a4b95e61ae08baab3475373251d33c289f9fcb2a667322da299))) (k 8 14 0x94d5cb5177333224ce3243585525194c9844cd3e4a656a3aa44fd63488af29f634cd3f5c9a24a54d548baa7eb1dc579586324ce042576322d6a4aca7a57636394d48929938b2a8f752caa3d8eae4ad4799ec42c652998e128499232266525c99c8bd892b4cc95936a7d1d5230a86ae4d130aa6a6494b12a92eab0c6703a528ebcac2a69619f93f14dad9799496ba3d5c4a4cf51eae371579ba9aa5a8e5b17695a8e67ad49496ba3b1eeb99162689222c633a44b194ab230c5a94e61c35330a5b18b64591e56b45521635493348df5355d6320f66ed8c8b24ea1cfc2966ed1d5b8693363ac294dd49fac658d336edf42ee8e51f2ec1af2b7a67851ae5dc953369))) (br 90 (br 156 (k 5 7 0x811b4a95245cb5c5c98f2b1aea19b64ad9e49d9750eb70d) (k 7 15 0x224492a49915a54df4344999f93551d5bb18ad2455f0d0c49ed22bc9a258895204715c912345521aeb92a51e3449129a9ea1a68aa5792255a494db35ce14c90d25c895bcb4868faa6a5a33c53a922e91ed19592b1f57d1e97d4b455ade67ab66dc34b8c953e27ea4a9e67a8f0d5f44ccb47fd35ae10d2354d4c94e4d942d74945d2dd7775)) (k 6 10 0x344b131d3925cbb25a6e8cf4a55e2bd63139536ca99a8f2d63a44689290b368bfcc7568c3256a382556b4468b1e1a1a37d2b4fa226c715a4fac6db28e31e5656b465a15a96b6c96b1c63c3672a9)))
(br 91
(br 93 (k 4 8 0xcd08eb5cc79096aa14a44b61a266cd48632e1) (br 90 (k 6 13 0x21a9298e0524ca7244a6daeb10a4a4b754842c69ab0a4b2d12256a4b693c8368be791494d58445b5c5d47491ac8b0cac45b5d1d24525448869243122685a4b6994b449c93293a42e1) (br 99 (k 5 11 0xcd184914642669a23c6f5bcaf6692b4de425654996a5ed127333089ae4b166a5a25ab99ca4325) (br 75 (k 2 2 0x242d1) (br 102 (br 92 (k 5 8 0xc3a9c4bd336b13f4dec2b989fa5e47a4536245132524b33) (k 7 15 0x12109b569221cc9faaea6a5e5f145320be52a64922436f5f537a4890a4e85a4b371236125e92c35122ab575d455e1b6b26f4d8c84c95ab0aaa97a4b690c49124b99127abad299d4652d12524fa32106d15acc34cd25449194a49393661c34a224b375f49f4354ab112b4b61a939374ae4225f0d5f5378994d8ca66e1)) (k 5 9 0x29a21a9bd0d2f49642535255265ad114d90a72e1))))))
(br 86 (br 88 (k 5 13 0x7923d4e4f9ae67830e52490e479265562ad1663b34b49252ad8f2d10655ce497) (br 112 (k 4 7 0x44a32a18995465ecd4e4b4a727f932b5) (br 140 (k 6 12 0x1423c912489329ab34972ec5459a4c95b42d51266eb4d1336d99e66863d469aa918e5789130c19d2257b1d0d33d5339) (k 7 15 0x1432524c8aba6663922cca6489a4b692a2a9ad3492d2a8ca59a2bcc730c94d452f21b69548496eb496343cda4496d26913fb48cc922935791666ca467aa56a2a485a27490a986a9f43584a49332596b4539)))) (br 146 (k 7 15 0x1e53919a3ca5a9c9224b93924479474d75a8ab5850b26c8957ae42ab5161d336696a0ce8e9ae4bd3f5db34c725d3924496ad5729911e23c79baca4132a7294af25cb56b82aca74c91248b36aa0b2a6702cd25c4c8d38d2bcb58eb4457a5a2d53e4c8e214a67b349130c9925cb56b848b1c6d2d672b1) (br 151 (k 8 15 0xa595ecd48448d44224b990aa3612934d08344c89dad4ba3aaa2a4cd4a51395dd47099b93a3a90a5686ce4baa724dd212959a33543709754e4b916ae189886a3aa924441a5648b35a22c4b96ea64121c4aa4b58ea724e4972d4ea1fc7922d5119b214e4972d532132cd4e497419765d147ab899c6863966991c31db492244c6896291376a22e4e19c89922cc333c3c98e548cd25cc74cb44dd9099c2e59a638cd25cc7708b14a4baa72e1898ab52c6b265ba711755356126642334b55d62e948c6a649119e68ad42669eb0a9aa48c73468e67c8539868baae4e1265ba15e4cae4e1346267b) (k 6 10 0x12124279122a8a5a5acb123d4f3cb1c534a9b7436c7aa8b1abab1e3290aa4908b92a4b18689f2fe26b5))))))))
  · exact (br 156
(br 84
(br 137 (br 96 (k 6 12 0x6797efb2648b29c8d97e558936399ea50509a46e8d2556f595564a536899b55291b98eaf1ba9e93a31d577d9338b94eb9) (k 7 15 0x12258a6448a6edf2ce3ee8e9bc6c8e94258b544b66e409334eab64f52f8da1a2acb325ca3a66a56386927ca528ebbc6cc76785525a911a5b62255b245ab11097a6edf3551223d2f2bcc2a7a97b7d774b8b3a7697b7cd5598c4aab6727d472672767ca421a91285be3d8a58d881184914c848c353d88855a6cc72cdaad90918d89ea5acf31cdb88867bed172cdaab9)) (br 110 (k 5 8 0x11d09948ae249ca558c646f933475796aa37211216aa36b92b251d1b4651729d722e5191563ac1) (br 125 (k 6 12 0x4f533048b561a8d9823e93ab90cf889b6a78db4c95a4f52d36c99acb0c2b63296a5e94a2e90cec304ad639b26ac9c6a951949339097256d194f5831d) (br 149 (k 5 7 0x49ca72e4c34ec30d3b265b2444a723cad679ab0d) (k 8 15 0xa75cc4754d304cf19f59538a730cb959d9c619722e4c3c6a3a26cb930cdf1bea786d6c14b7f30460a9cb92cd5b9d8bf93d5468c63dfefa2cdaaa9953ad972538a3af285a0c889c461a5a8ed6c61a76a72e61b4f29e5c9215443567e8bc663a4648cafc545338cd3d5b9dd2452ac65c8a72e69e28491304b98e8992b4d523adf86d0c94962528c38897218e5c9874f1025c94260c74609065c963278ccf45a9725398625297a5aa7a42c36f90b2b659a9e90b0cb9153a7a6661c9e3337)))))
(br 90
(br 134
(br 88 (k 2 3 0x34b5ccf) (br 92 (k 5 10 0xa14841ec89ada7e59840cd4c767c45251ae234c767a3c639b699) (k 6 15 0x13215b55d8d51d3d1bc9b6b97699acb02089525ae6fd6c389425647544ad32948c442852144536264691d4bb2b234cad861164ea365867f592fdaed9)))
(br 125
(br 88 (k 3 4 0x304b7264df) (br 91 (k 4 8 0x6bc44a692ee11ae7095e499b663956c1) (br 86 (k 4 6 0x812bc9123a8ba26e14a4b8b32c2af311) (br 111 (k 4 9 0x4a582488fa6cc4caf09b2be3690b851d) (br 76 (k 5 11 0xe128427dc2b19723849189a2e2e62385122499b6889b349048b04894e949474b92ea0521) (br 96 (k 6 11 0xbf2f2c288a36e348e9c24898d5c96492a53b930ab890290a3a2af1353d1d9ea4b4b2b29392f24e97f055d287998e93b5764a4f55d8ba436113e67a265f95e59956c7) (k 6 15 0x912849fab6e14a4a6b652129a9698d31f0a284891c5992067a38491224b9a48a120491364b91593d1b481525211a98d26cc71f8bea7b495e4924a4b931ca60e2e10f6a12e4bb1124325)))))))
(br 137
(br 164 (k 5 10 0xa69a44eafa911f44bd2da68c746d2e4dd6646d9ee112e67912b119e44966b9142d9) (br 146 (k 4 6 0x2b69eb041b5829aca460b029ab64b1) (br 158 (k 6 13 0xc108f1c4da2e95a0eb846b9c29d0b2b90e16449398ec12c6369ba535d129aef045759e59ad246d532e6b6810a5d8d5b5758258a2399) (br 200 (k 5 11 0x12d0fa96ae5954742bcad35d5b60922589726ca5385) (br 206 (k 5 14 0xa6aa7350fb5d4742748d608c238932385225c9b28896238499244b9364b1ae95b5666b85) (br 212 (br 194 (k 5 15 0x385a13cd6470b62690d271224994a4d925ab9604a9a369aa525ca4496935a68db11252b1) (k 4 5 0x5749a97f4d29f2d3331d)) (k 7 13 0x1811f52d5351d14f24d43708e14a63b5d059264d95f5293898d3644ea9ac6b8595bc959449115f47d4b55d5ce14384c12febaa6a3a968b929f2d1c2c0869625591c479224da88d34709b2949575c9235dc2f04225755e57d1f4ad1732d05970d370a28ebcb859560529224d92c4da5091d5f503b5)))))))
(k 7 14 0x11146c5de36a7a5a22d3d3662e94cfc70d3449d1b45d16c148423acf35d1e204a14c9351b6b919eaf17e4b93d132bf4b51745b5d8235c48c74b8a6ab9948b95848e972a1305b258860a746d1f45950b5c9628d08d6099e99f36432518e9d859b3cc353d3b5ca5258a426c836a3c8da5c3dadc24f374a51b609494f52988a422931b29d6170a2ca69259f92e44a6c5c89e3797ebb6bcad2f))))
(br 96
(br 154
(k 7 13 0x3742a37356d479988b4ae5e2fb33a78a9d3d5b4a4b9d1d4e09163aa74f4a5be2b2aacccaad462f132fa94ab222f133024bb5c366fa8d98ea50d252ae53a4a4892e46646945d735d1535469e89e351a66553171489735b5445c57258de5ba0c7c6a448d98ea556c942669129563579476558145e2642d6146ca1d1dae29e6fd1ca9a3663d6c63956a9ccdc229e6b9c2b1d74dd2757319)
(br 144
(br 142 (k 0 0 0x0) (k 8 15 0x53c5c9914dca72cab9aec646bcac5c9c2489334a565aebec488891c57252c945f8529729d8ca564ec99d3d597d8912964a4d13a4894a57a76464fb70ab38d2b214748d3c9bd8d274ec9da36a51f692d66ba575c26d15d2e632584a7c666e232b0d765617270c671a4ed652bca517252e364a8d23249c57d64a399d496b2bba2224b5993ae4635995a632e14ee662e525bc8b8af2a3ae5b2dd14760d6529e326e9f74d))
(br 204
(br 99 (k 6 10 0x3744f91e67ae49389ec9e4aa50fb93ac6af0ad928fb95cec5f9ba7da7b1d23295b841d52647859275751424e9235d41899294455c4593c91d2b50313) (br 153 (k 7 13 0x656aeb3a8e444cf488db33cab528dd4f4cf5cc4c114a3d748189aeeaf0cf5295f23ccf5c95e33cdb1628d2b54d37523272869ea3264d27928b96ec74898c6b028d2b459476322e29f1bcaf6eb842fe268ca4b3b) (br 72 (k 7 14 0x8ca748d2b51d0b0c757d2b64a6edc42358d92a32898b12688da691944e3a595bb5d093a7644c9517444a3c4d194e92758d5944ce12e5ba494dd2fd134663a569641066f2c6ba12b4a16477645612a2aaac2aeb1b194e870a278d6955a2ca56a525cc951944e3a81) (br 171 (k 7 15 0xb94dc5c9c2caaee9da268ed748e9ba550b91e4ad224b2228f5290e1574a52e63235d378584f57252d653b92a2e217254f63a4f55b51e26476525b14a234db5c85d384b9234dd2271dae859204aa11655d74db11a451647a0114b5ca2627f1d17458a34ad275022169da0cab2ed3e1291bb5cb9295b613092d656344529465ae9da4e173198e89f2fe2635cdb5c54a1323c91459205c225) (k 4 5 0x11733c8bd7c89afc7094adf)))))
(br 194
(br 54 (br 107 (br 148 (k 1 1 0xd9) (k 6 15 0x10b4641f22289a3219c938b8a70883e45d4f168773707b2dca722e6e570fb9b9cc53ca745e6e8f33e374b18c91342e5a93d4c33c9f7daba27cb733d4e50d3d3762f1b16e57962d5)) (k 7 14 0x4ad1b4ec8bb841bb1b938adac71b4bd2b5654f49c9bc5dc29dbec48b02684b14453b5292b2cc8daa663d6cdd4ddc3190af27d123c92b6551a4e8591c4751e4b1c0859224afac8b12a95a0f26c8d24b5128c9141a5264f9b65b8b3469aa292b294d752223c99b7ccf364b112655b1d4a2dc59a2c979b2df45dc313)) (br 34 (k 7 13 0x384a7a229d94f19f5b8e8d4a44d97095efb2669d95e48a5285cac4de664acb6638a76c82991eb72b4a718eb348859a2e9f22e8f4bca733d7231cd97089131d5f131228e9575a4c73649170889a3a994fccf16ee1445731918d2bac6c4ca89b6cfc5d195ed2244d19476ae53db2d7) (k 8 15 0x5cc75112ae6c8936382948c4c89a172b17245dc28eb746c91dab922d70d72e51d296f62951d0ec8993c8bab97723b8d1bd61375b24757f24e97a5a8ea274759529489134ed1d4a6664754f22e6fdec4f9166dd5c9492b466eec6ac26eb642662695a326f9f6c71728ca3a52aa3330e94f37cdb2fab097244cc66dd5c130a52dda4466eec68deb09bad91722e722a8ccc468ea9104d74445722e56124f1b446b6aa95724eabd6cbeaa68dd1cd918e5595d6a9733389889c7489a74ad4b6861aaa9a371314b1d1b2e116eb99e92712253cdf2fe66a39b3139b8914ec999b31342e561a559226914741744d4c8e23a8f24893ab918ee16e84ea76a54748ea444894ae18c94f0b16a972464b7575a4276ba274dd13a5c93532caa4437a9e5fb65ae59)))
(br 184
(br 146 (k 7 13 0x54c224ad94a2e605915759d2b57d93a443557d4a56148c74a984eb1cab4dd5393a3aa531a42d654a49f4891d1b9294dd77998ac94a8e9e58eaf226bdb3e4a6d24ad4f2fcadab859368dd165615e43a2b3371ccd54a46e2aeac923371236154cd52a66a8a5294fb5c53ed2274ddab89d3752233d772b2b59b6dd9984749d49966450fb46a058eb9) (br 110 (k 5 9 0x594911915e53d89ccc45e7abcb23112272f4acbe9aa9eac31d) (k 7 15 0x89536e69697f13052d36274f25b43097aa6a3a6f8d1b2b49aa5ca6ea9964a3d2c99ac48b94d52d5b99b1e273d12745d4a49dc25c888cb489a9f2f4a463c9ca99aa6c98f179ea3afb12d4f6267da172b09eacb177da5761)))
(br 54
(br 174 (k 7 15 0x2bca74ac276a7a2694e85516464a4dd5356cc4ca6aa46c63d3d6331313163278ca442be264f4b16b9221232714e58b5c41625138ce5444caf1422cb5e4a49cd79ed6431d3746e269e91746df69591b236a9a6edcb22aca0499df64a18e291e4dc8e489e24b18ca94a9ab6ba89dc488b20c9d354751e49586f6363281116b1bc844d2633c678235f1956d2b44cddd4837a067ae1) (k 5 8 0x8ca445517ecda94e11aea786770ab33d11b6d71a63a52ad05230b2244af32d))
(br 44 (k 7 15 0x31a52cf4b0c74529ae6342d5951d48a7435d654f53a5863a551c2899232d3523dab22a863c4c8dced4a1918cdf4d546d618e91b12b2e93a9ec4d1d49449896dd5c85d4b51d26f3d156538ea3c94aa6a7a8ec642e6ae998816cbec2e4750f4454c8f2dd70961176476ae5b0b76926ea9ac25fb65ae24a5f934a51944664e465ae899729d2fa6253b4d16192b2289a331d18e2a9722653a32b75235d) (br 34 (k 7 13 0x1a156495a324655589a769112550ec244b2289b52586331d08d2764abc893565ba4648cb772256c8ca6f474a6c2b91762e51d566ae0bb17a329d5344d234b1488932edb2d708d2ac9f3eca16383d55522af11b7da56aa9ba8989b99ca9d0d178cab2e1) (br 24 (k 7 14 0x17559446dc289a742a94f44d3b3d2eaad34ac6aca28f8d5953db0c74899232d2264eed22e4a5958752754e328bb9ba8bae445cb6e129489a331dab9535353b0751bab0d0c678cd1d170412264a95963476330b24b2923a23ba192d95224dd7d54d292322764b7723a6f23292d84dd6c8b92957744d3b4746e9729baaa9eaa66ab86675d) (br 64 (br 234 (k 6 11 0x1c38d0ad92a268cc74c6cf4585198e9544dc5dc6dd49ea272d04d35d132c31929450da9b0a26758ea7a1a4650ca348c2c71126bddc8c9bd612c51a0e11a6f31335cbb5d) (br 174 (br 88 (k 3 4 0x294694f455) (k 7 15 0x4a4b499eadccc89a3a709ae5b2faa9a52d911a9693a9117d4dd534a5b2ab8b9465229999fcf11a968bbb90899285d4949dbc88de6d172fe3377172476ae1438ea6e95a5a929349d488912e5256cd84aaa6e9eac285a3a9589d16717216932fe3213a1a95e528ea91564b992b1c2951a8e86b934911553a6f)) (k 6 11 0x92e342b64adea3289c746bb1a52cf45951d708d95289ba5357365ae2c244e3a4d48a74aaab2b08e1b29198e961132309749d9e95463961c695b7523a899256385cc95232d))) (k 7 12 0x9f29c9d2c4a516252e34b0aee6e9621d9615dcb131850b2359474e12951757252c68b6466ee2e4e16e963331aaa9a5224f7949519bbac26eb640c31345cfb465255ca3a234fb284b15791322f19709253ed4ac7)))))))))))
(br 108
(br 159
(k 8 13 0x1f69d5350b12786a369494f49ce114e5fb5ce3112772512553d3624471444fa17b275284ea44a1445865251b45c20493a8c3452c45ae136812944d94a6ba846461a8da5291292bee04dd8e9494752b575c2991b6244a14453624e9daecdb0811f52eb35c9191f4b9184918e8b92adc2d50599ba8ca447d2963a2ccaccdd8670b7c1c3612e4ab46cd54de3246d374655d42e5635d3b49c9b142889374ed22c314eb937e1a13da89431d2d2b2afa596eeb58bb56e3a9ac9c50ac2c8cee4ab7)
(br 89
(br 78 (k 7 14 0x29513292c2a42e14745750d54522264df4093b30c1db09c21730d16623a50e14474a1f0b748a4240890b0ca5888c3445be6357d3edc26d07123e224645297a408e31322e89b851d6f92747493c340e973135bdc470ac2a68e1c28591c5616ecf41ed2b446264743da5681265c2d5) (br 69 (k 4 7 0x5ec4c89a444c8651cd22c30fa48a431d384a5) (k 7 15 0x2e4e1172c712e38571ae8bdc68c736a4470aec4ac5b0e47b2f74a584e1ae8da51ce64a421a9e6fd6c7dd1d225dd8c5c8da112c326c38ae4e14b9777505d9f7274ec5c61abea525dc75221be914453611e91618ab5291370d444c84661a94ac3512e46f9325c96f63488e655)))
(br 110
(k 6 11 0x89cbd5f116286ea4eaa229e362aca797a3c6395f8d8ab29d1e172ab38c44294bd488e22baa547542434a588a641873750cfb20c9b27d4a5f94edf)
(br 82
(k 7 15 0xfbbe94d9baa618517cf86ba3c7d97efe1b77f3f8b4c952b3eebe992be278a751d3727d1757d1f1b1f6a6cbc47c4457d7f8ca564dd5b5a64a4dd1b89a5eb724a7d86d9fca3a2e9f57d2f8d8fb639ec8ead220ca74cc88e14c2e856956e264edf6df)
(br 166
(k 6 10 0x10d1565bc9d191f449d2186a6e435494de568cb0c3ed565b94e9b8b729e56e10bf86c745d8c322ca75b8bb4c91b3d92ed7)
(br 75 (br 180 (k 4 6 0xb71725b99c5edd4a71565397a8b) (br 151 (k 0 0 0x0) (br 194 (k 4 7 0x274d52dc9f2fe8f1aa7dd3c2de26869f6df) (br 201 (k 4 8 0x14e8f1511b575276fe7f27ca19af5f) (k 7 15 0xd71f4b921b1d2a233a4456536565866b8fa709226d0a89735bae8915671a36843ba8ce5651d458d44f9434acd7af8a7478bd6ff64959ae13695a26b72e4bbadf2c538df53e266ba5660571444913848e98657d4f489ae70d46b7bd1f633aea5389b35ce1a88b94e8e145ebca194e53e5637e266b90d2e45c9c2d521a8cd845eaba8eca6b7a1))))) (br 173 (br 54 (k 5 10 0x9298e9ba7aae88b37cc386adc3daec1ec714e9764faf4a7) (k 7 15 0x37d6e9d2645e9069f2844798e3fae437cfe45a9cafaec2747f13a915b91d4f81152240a749927d7a5c89f2fd768908b4e9422fc9e4f8d5a793b27cbd6f87da7d5f13d4f37cf6191365b94223c7f5c94e5d84d8fe48adca113e4daf4b913e5faed1227142154a15c88b538d42456e2dd3e2749b27d7a5c9762e49927ca137c4d9beb7116a7a9cbb3d90c2f522459760feb727cc730cbd22ca72ecf65f)) (k 4 6 0x35561116b1a36b0a4511))))))))
(br 111
(br 112 (k 7 13 0x46d334752114353d0b11130d3b334869253d0bbf94d576b62752153c648d94e8e91b8ccf48da5a9095b46d4d4fe33370faa691a8e95d9e8cf2cc30efa9bccc3393e41b1d3a274b4cf4cf2369ad6c5f4ad355374ecccda33d5156d334898d0b12770ac75a59d2b6a8d265b13) (k 7 15 0x27667a9b0b30c408dd1ec8ee9557488af29b1330d4226643194a4244cf899134f53758d862269112299abc53e6ec38c8b3a6f139686e9673b294c390ac4488a49028698e9925e8c8dd53549436a267ab62929d354af99a529189899a8456d334a626b1a9e8c9294be1a91619132665a3ee4311))
(br 93 (k 8 14 0x264dd0ad6b98e1bd3f13f6b98e8ea446ba746b987214cc6529045d22dd9384caa656902869aa94a5a91485af1122e9093f2bc4ca365b89d56a4499aba6d0a75b9aa2053279486324fc6f2bca715dada1699c66562669d2441bd3a3ca429915b5289f4badc36ab5f62ad2131c97c6c1253a308b29096148b55bae123a6e9aa24a7da2e4d95e99b543e91a35cf659a65221871127e97a653a31c45d3655b54f2b9) (br 78 (k 7 13 0x374d50de228dd99986538c329e5645ca76b92124438a9f112b4b77db848907d9ae6d7093333cd58ca52908cf4fd02a113e5997a4796eb9093528d22cd2245cfb14a9988856cdd33cc3610fa7da528d933211666e932911327dc4572156cf172dd25d42117265112de32b31564f9073722e9b06f354b7999332b048a3c6b25d662cc9f28506265564dc4dc2c7) (br 99 (br 54 (k 5 9 0xad46cb70b7355225794ab14b445d3349d231112d3ea6644e2e2847d2adbae1) (br 48 (k 6 9 0x14a50ae4992c4e119e474e12be66a3a17210e1a8ac626cdb8d95e2b667a171b58d511285890b299ab1b2bc7a91) (br 144 (k 5 7 0x47485d8c7dc6c3ee66a3a1694abca6a1a42d0d92870ccd1b6e9f679) (k 8 15 0x2cca3a52b5a168bd8c204698c913889c35113244e222cd72708e145e36384b157e342a29946e3257942133632bd1b5c8dd5451b2bdc35d2b667a52858b1385295790b2bc6245d25356363d0a8ac2915757519ea119e5794ab18c82ccdd25e4a8b8913ea3c2be4a3e9f6b75c867ae71356d614f54f1663dcdcaea664ccac4cb74264b7356bab8a6a3d14d2357d376268cdd5c2790929f6b745c8f265726154970a232d)))) (k 7 15 0x47ac440a6a204633fb84a11c2224a12e4812f4ffb15ec6a96e355c256ccc3546ea3cb75c912205422ddc216e479ba4dae48944499a16a11f69bb84c32125207d8ca42d51c562286222365b88d205aa792b5c26d1c2292e1224db2d28e9489491e6ae14b2a53551ab491aaa3c362229a6eacaa3a671133e322dc8d20492ad6a7a668b90253a4cfb26cb35c845b7424d2ea699ed52dd624ac5ba37193edc291)))))))))
(br 148
(br 96
(br 137
(br 154 (k 5 9 0x9ea22b55d4a3a6ebaa9d3316b4319a489fedf286a88aaae35d3657529699ae381546bf25) (br 88 (k 6 15 0x48855a248329c4134d75815457d1228d125958ca44aa28cb34ad11235ce2ceaf32d0bce06d2ad9692d5af3d) (br 99 (k 6 11 0x16a4cae41d89f49636af244689be8309395a767328efb22252d3d92a5eb31068ea8e4895a16b3d495727fb6c344993ece64f96aab) (br 165 (k 6 11 0xadae75d5f4b9b2abeda52d15ab9a57550a72ad9a96b44a8895da4d12b551af8b729cdf2aeaf2525a55d4337ed22e6b73d0d1244b5366365d52d1feacd468624c91122b322dbf85) (br 22 (k 5 9 0xafd0d2f55d2b2a33b4dc5ccf44f96e538a728ecf2fd0624a9f2fcdf459434ad3b51d6777) (br 187 (k 6 15 0x5aa7cff13f5711d6146d5b6a2ba99ab4d0d2b4b4aba56a3ccc6fcdcbf96ea38f73b28659916959574ae662cca72de7643) (k 6 14 0x12f57ca71edf635a362fe6b8be9f2fcb76d967434ac2fdb67da57370ad599166dcec4fa3a9595b3d)))))))
(br 125
(k 7 12 0x2572546446d2f48a6e90c9c14f434ee424f56a2ae66638a1ded3b286a3a4e9f05a349aa4e95a8928692ad5222d4c716653a44e71d1594eebabe92f33d3a9692f4cd3b695434852d8eae44951bae95aa8a5a27a9695a5b24a53972448bc710e31db4896c6d435d42ba8112cf65bc951136d6a27a4cc944f9765fc6d116c88eb3a4ea5b434aca1c9cb0cdd1146e42d7)
(br 140
(k 7 14 0x15192cfd4737d22b0a871d13334523272b237cda4e95d4695a50e3aff27eb0a6a99935545992a4d1a184c9a299d0d1e13b46e6aaec94adccc99346565dcaf2a73b2c31d1264e91e5d922ff538b1d5c576c2a89a29124f339bb34689122ca22c934fc949da3aa7264d1ab9255e4abac35d5d73e2ba9ac9456a16a7264d15e42f58ed212725345b2d719a9ea3a27e9ed75324d5752b28ed754e3353b47666b9)
(br 146
(br 107 (br 90 (k 5 7 0x7725c992dcbf09127f1db7b624fd1b27f1d5f91d4f6b28b) (br 108 (k 4 7 0x285169f264254a13693a8ea4cbb) (br 180 (k 5 9 0xb08e22c495bc979149724ca7c9ea96a8aa69fa86732869ea7f65) (br 207 (k 5 9 0x2af374f5532ef4b46c4d53eb2cfc9ba7aa9a968da7f9927f75) (k 6 15 0x27e9ad758113d4acad3353e13a5e53d36abab8e06ca0bfd0a7ebbe04e65753d2b4d1de93f4f4bba7f81d88732c22c67a9fd2856a85793473217e9595a9f256732b365ba9432c3374d6a357))))) (br 127 (k 6 14 0x17e53a6e9fd6d2b46c5694e4caacd191d2b556d10a7ada36df276c70ad6898eb30812257e53aec99a8613f5b2b4bb9ba7edb) (k 7 15 0x12b2ec95b024dd334fd595a453e2d812f89f4ad5539933578834acbf0ec7322ca72acbfa3695a969baab59bb856922b4dfcababa99ad3550b4d66ae9fcae76cd0c733d1a5c4954e848914990f248a9c48a673b66ae45a92b9998e16697d2c56cdea5cfd3b4889dcac68a9d9a2569da7ba5334a715d6b6969da7ad95c86892a57d46871d)))
(br 158 (k 4 6 0x15db6ab65c9574452d3666ed7) (k 6 15 0x234ad14ecd2445699aaf4ec55eba6695db0c7490aea88a362aaafaf3573557546e969a91b24d119fa765d8aba43611425795ad129c5cde4b53545ac466e176a7345372d686d7))))))
(br 103
(br 111 (k 5 9 0x13eb1aaa1a2935690697c4c5696a3ea42968fb23d132cc8b54c744be26b1a3ac3) (br 106 (k 3 5 0x12d2e5212747d972a9) (br 86 (k 6 12 0x892d52d0a74bd1b30e2695897c4d1d7daa488c64ba9525aa844884bc4d274755212313474d75ab4449cc358d9a6b92eb1) (k 7 15 0x2268cdd4909c49fa6b89242a8896c4ccd30c5aaa29099ad749cf62a49d4b52131ccd33c44242fb4f51943448b44f7611ae8697f572a21f4a71aed112796a4244cd7a899b113dd0c898a8a5b133352788cbc4456a66c946ba328685a94e61c46264ccd1a190d978b51fc6722c6d25c9154488aa29d31e4a8f))))
(br 89
(k 8 15 0x35511326b4a7e344c3888d15696e1fe57b468634499474d92e5aa26ebfa5ea1bfd1d6fc341a26ca665e3d86cc44b147897b455a25ed92752d5b854ab4b5444b71a25ab668615a912d422d2661922a912f48b642fc894893eaac4454ac5be2e4992c55d152aeb45ab1323a2aa4fc4d2151d1d6f8df5d5612c55a23a4eb7d6e2e5aa0bf4f5b25aa5b1330e22fb0a93686d88ac2ba8d54e893c44d56cabb190ac9fe6195ed1444b1a88bab44992e56a2565daaac89a33b27ea8b0c27e91c08e250d2fa893f2d5a31d1193453d8e847d7d2f95c4db325)
(br 159
(br 149 (k 7 13 0x444b1056b5d3b4756a48b4456e049d24a4dd0b5684896b25345332c685da4f62b51b44b34344a1264cd92a5e16c918d8994ed74d512e42ec29782769d5b9ed8f928619730d186c0cf4cd888b55d49d8d9aa2dc5d1c5434bc9dc9466ab2d6a7b11354dad9) (k 8 15 0x5597637cc3475434d88eb7d114bd43538ad2ec42d436f95a6ac757e0cd30dbe6ad8cad2ee6e2ec5bb0e2dd8668c443462258ab4d56bc341b51d569aa2b595476a2ba9334e8c314e58cffa1b7c344c30dadfbaafa8ed5c688d18de7c8eccd9a2a2d14ccc346c14f4758dfe9d9868eb7cd56c861a3adf1be9919ad8ad31baec646b95a5da3a15a453333737c89668d14651116aa1368b51c4b13c8229be5866ecd0df66d7522176d7176ff476a23353b2e5114e8888b7b6b5c6bcecbb15137d024895d509a263cdb2892f1d6cc948d98609d3dc6c5a8da4891a9eaa22ef4319c992ed5996c44ad355ae4952f9d886b546ba8f1b4be4efb))
(br 75
(br 173
(br 111 (k 5 9 0x13f1313b2c75789a455909f89d7d4713b89a869ea1a92bfcc3) (br 127 (k 5 10 0x2c692a364eb02aead551286a8aa44ce224ce86d9) (br 199 (k 4 6 0x8f27cb957c57e3a9b16a4ea86a894351db2d7) (k 7 15 0x14344d2b4ec2a5519d93bcdd5ca8a5abcabb772a29aa772713a6caba96d1c55d514b67689aa654d774d6369593b938712768e3f15a20d6e30d1e5f179889aa929bcaba266b8fb44cd793a7c46d6a4e91d42d3349db2a8a5b5f))))
(br 194 (k 6 13 0x2fa96c44ad15f899f68cc6c7db5489a1aa19f6df12f44579899aeb08ff2e42c5be6cc4cbb35e86aa8b19e98f37caf15f274bdf6354d7366561aa2ea22a95d4b0aead95763369) (br 201 (k 6 10 0x24a53853d45758cd0cd72ae4cdfecfabe4f9336fc4cfb157bf9aec7ace579437fcaca1a5e99a8e5550d495a2345795550d4955a496c22f7471af434cd3595856a3aa923ad95763369) (br 208 (k 6 12 0x35c445a256c4ca5a76a1c9443642aecaca3a4efb1276cc646896d5e55589868d0e1a3464a16a86b455a2970d474b955525b08689aaa9574a3b3aa5a1a8eabad995854aba5ab44b99e9115463369) (br 215 (br 180 (k 5 8 0xb986d0d2527a21aad68c4cb1a3a93a8efb16a909b2d70b53668e9aa662c4a99ea872b) (k 5 15 0x236a1a4a569aacf96e7f63c4f1bc6ba7c6a9ae93abc4ae8e998d94b686ff27699aae619fedf)) (br 222 (k 7 11 0x6fa325dd0d250d992a32d7056a8ea9a889dae91196925445b31313b6fa8e93bec8896e4edaa56cac899a26b889b468650cd12b61a3664a2a55d1a2b5222d99585a9b2d12c67a49453a265caa55d2226ab663369) (k 8 15 0x2ae8e5d9134ac89a33473fa4f7f13e93e3c619775f1aa4668e93abc555198dac2aba865696e92bfc16e9b20d3330e26a193b23b477db7c4774a3687dd8caca3b5122c558d7458f2a89b5756c88b666ba4449ea567de944353d899866d12bb6971556b25cdd55235c56a7b1325ea1cac5fd9fa39be97a4efb5a9431be97a4efb9086b9ff4321b3d44e5b690df86a4a0d9b49ac9d8d64594c6f93a9b0ad3f93e579be978bc55986366d25f23e264bd7f53868c849d2d2d935656286aea5ab51e49d484d96b91d35c89b3e6fddc8d95e97c9df7cb)))))))
(br 68 (br 187 (k 6 11 0xa91e448af699cb44951b589aa4c972d09a35d1868e97650d3b4d6ae30cbb99d445493244cbf30dbe5d856ad4bb6b9aa23292adcad276a3b7d9b69) (br 194 (k 5 10 0x4b55d176999af51119434d14ad52ae8bb96a42265112b56b69) (br 201 (k 6 12 0x2d57b4cc48af699cb424a6aac4a148b32d09a35d26e496ae2ee67511f61f6a92d521a1a56968559774355d535465e4ad4344d1937e8e2ab1346458bed2b99a6b69) (br 180 (k 7 15 0x2c43eb441f67a8695a8ead48696d1f56a8e954889be5696d1f5526d1e48ea3295a1a688b15aa44689be5c9335d1be435528ed445e626b0a7a2e61b2d2aa2d4d795c84978b726626569be2c4b9928b154632cd) (k 6 10 0x509fcb52ec9d19a569aa88976a91e454a226a9be99cb44949937cd558b422d5a35d296a1a6e434d12e3254d6ae3351d2ee6751))))) (br 111 (k 5 10 0x42d374cca3c344cdff252333b3ec418a92f4b5284914f9b653c4cc3) (k 8 15 0x2a4875751d27276a3a4ec734e9d8b72eeee4b55d3ee8e3ee4e7f0d74d8b55398e5d8fc50d1b1f74749cfe5f1aa5e5873ee22929bc466362331bb0a864ec9b5b56335d13ab889d1e2223761445431b2aeaa357bb88cc6cd550d114ce4e4b66e9f2268da664ce4e49caacdc7fbb943265253567649d6155cd5cd8d731e176f0d95b936365ae5489b5dd1d49d3b3558e5d94b5447d9a31b61d7c365815a55188ac256911546861b31316ad150d3d1a3198d868dd5692c2b89a35d5464aff))))))))
(br 144
(br 149
(br 133
(br 91 (k 4 7 0x12747dfc1a25adfcb9a3abcbf) (br 96 (k 6 9 0x1ab4d1aa528b91c2d5ac88eb56ba5656b6d579b0d0d2d0dd31d61666b23794b3b1a2bc8ddb09612d52d5c98e3773347) (k 6 15 0x24e6bd3463da4cf09349d5e2bc962ecde342b89ee8eb597e2897f525252e5661521f572af4b9ba15645a4eaf31d9ed519a6ba4ea78599566ba3c6f2fdaa99)))
(br 153 (k 7 13 0x12d88d3c92ae74d5245ba4a30557494c349d1d5ce643048f49e4ab598f5ac8fa685654d6091f4f0bf23eb357a18c1d3d7729eb6d9d2788e2c2b3776d6863391e15257d3ccf23d722a45f91e4c952911bab9938a6b74d1708aab763ad50d1524dd888a7e9cb723ca7e4e4a1f7852beddabcdc29d824ca926a82be9a9ba976d526225cd5f0f63391f4f29ab9abf554dcbbd264aff) (br 163 (k 8 15 0x1595a55d23a6694f59507612ba56569264d9b0a5422d1bd18e259d54446c2445fe1e4912a5aa8d99f491feb0a9c60cdc5c92a13245a0c9529cb94b9115756b585432dcb0cbd661731146cd5679595754a1a2a7916daa0c5ab6a9519e70a9e9b0d0c13c9124c9b2305112dc993654e3546894eb7e38b5264a7365c7388d546cffa48b7354992ecb55c8c19bb5c172acd8582306ae18361436862ba68d6460b858114d6894d4c982ff8d8cf3fd571c23ea54688fa4cac37f525372e5ab190d54dd495854d0b09bdab7f5ad43a78b9ae86ad3e5e8d94f608c146d4edd) (br 103 (k 5 9 0x2e4c598f25355611af1b126b5a22aa9532f11254a334d2be5d65f49) (br 178 (br 96 (k 6 11 0x22cb31556be6e2d3599da9a3ecb317e0c5991641e5c585993fe763fe962bd779ba9c4965eac96d2e525a58c2d758d3436d4b4cd9ba4cb0aae7da5eaaa9abb) (br 89 (k 5 7 0x17264d1f251ff4d2d2a6a92a5c44464d170972d5126cb94eb7) (k 6 15 0x53d3b11d5b6929695f55d77a59779da5c5b8d92c549464a98d8d9889aa1feb59aad9344915a5192a4991526cc44f6125554a9c0a3ab6e0ca72ed2e0ff709a258adca4a4a8f264a49b296c45134d))) (k 6 9 0x92ac2a1a226aa3777276a1a5e356922deeec2accb093b4beba384dad6911ce94b5749ba3725556dac1))))))
(br 125
(br 153 (k 6 14 0x29f37495190386a72f50d4d5658229b275664a6f8c74dd6f551851de6e5c543a7a764954393a7c2e5534dd82889774caec978b6b069a5b9be1336f37e871d) (br 178 (k 6 13 0x60a4a6fced1b14d33cc18e9772f1259daaaa7c9c222ab9be97959b0a9e3be14d16bd820dfb78d73594e5db06ef37) (br 103 (k 4 10 0x14f5e51da1a4a6fa372d0c18ecbd35) (br 168 (k 7 15 0xbb29ea5a5e9aa4e9dda48d92792a1a8cd346fa4a30e22b31354be229d89f4ed1d6fb74b68b69a2d715244b34615551ddbaaeadaa7b866e8e93793870d0d1753c70cde5a53d1d979831c253a7cd747676c1) (k 5 9 0x564385833749c88cd429c53b5d82b1ced2f13edf1be37e7693a5f83)))))
(br 134
(br 155 (br 110 (k 4 6 0x2228d9aa6fd44539bf47) (br 89 (k 5 8 0x27c7fa9e3fef6a58d59dd1ca3a8697d8c6aa4abb) (k 6 15 0x11b4ca875944571030b6311496b2dcb32bc8921771b2f2a7c4543494df4c8f24455216f858cd4549))) (k 7 14 0x564bb08da22d72ce8ea795116370d1c2e68f4fa1cb45b9672fd8b50e9a132a6d0d4a29d5f2fc7130dba59a9e53cd726454966d16a90b63579594bb92cec1b325346a26786ad3c88a9aaba6c6896b431aad70b5a19aeb7a3859dfd8b16a92d0e7727122a39475988ed943549937cb329ef645949586d747a7859d94cf5f838563b4a3a5ca9347366872f))
(br 140
(br 153 (k 5 8 0x37cd5153a7a4e4957550eb2c2d542ddc25659a6194393a76bb0a7aef6f66436eb337a1aaf47) (br 155 (k 6 12 0x275615c45b9bf5d524c28a9d74ae86fd64b145f0acd60853b051b37cd56e967511be688609bb1b37c376c743aea6b4707f97270a746d608faae97b65) (k 8 15 0x9b36c5355d859b2a8d3ca9a366a972266f35915124565bf97f53ac659885aec91596ce1aab394d34587ababf0b29b510e12e582a697b6530dae5e435eb252c2d5129a305af65a7ceca69793444db7e862c34d598d16b8c1355915869e2f4d71825be9b4fb2d1c8b85cb04df2dcabc6db22c623d3b575af570bbb437f58d826fd3e161beaeac7430a760b5c585834fa3cd42dcd5a894db7859a64d122c3769e68b54a1966b7a38b2c94b322e92d0e7727)))
(br 146 (br 107 (k 7 14 0x584bf2365294d275821dcbf6edbcb7a6f830d12fd6f53e8629eb0b04dd9b893b65699aa93512a6abac2aa96f4ee9e5bd3ba6a965fd8b9394d3769217ec12e65a182d95a4a7ae66b0b0ac9b2c15a6763669aa48bf9bd949a972cf) (br 93 (k 6 10 0x49c9da67670b326e4e2bd2754533aca77430c144866a76c13b81eeb2774ecd56e9662cd6537537370cd3fcaf295826a9b2bf) (br 184 (k 6 13 0x1691823aae4609124cd2d50d3726f11ac8a79fe89c49434dc9b5ca4433e4e7f844b04cf19e6ea9aa160c99de56f24f0bacb121fe89b494f2164dd0d2d4dd729f) (br 72 (k 5 7 0xb3264a8b2ec1aca9b143ac9335c9994ca93551654cd724cb138d) (br 79 (k 7 15 0x2fc66a9b6f60c5f8b9a795e93c2c2fc8bd3d6d669fe93d442ce769bd94cf2b226499ae569a78db26d0b9395e317334dd1b7fd541830b60d2d54533a78a55f8c10993658259d44afcce6fc519749d3ba1ac23049b276dd9b8ff5fedc49d55a7899aa34f2bd3b49c9ba197fa92765bcbf304dd4ce6e5989333d0b4cd274ee879b162608c11849d5c8b91baa6b35b22e5338d) (k 5 9 0x304af182b91b257b0cff04eb057246d335252f4dd9a5a549579fe83)))))) (k 7 15 0x1365fc6d571b257c448b96acc9855dc66aba96adb51ac89227424d7ecd2f32d4c92d3c8a72d5725e4892d57353e8e1b56d6cb046f93e6088da3cc16b976222b09aa30a5f4f0d960a2247a9c2ee36c313b4faaadfa8847a9c1bdaa88a5f4f0895867613659cee9edfa38d555c2ed75636b256522a3a931137e66dd1164895e112cd5b52d36582d1))))))
(br 140
(br 108
(br 106
(br 168 (k 3 4 0x24b27474ff) (k 6 15 0x24e95a746d2358d2f45d9664492e609279fb624dcb9c6933b4cf4aaad31d2eb612c250972898c12863b2523a6946d275757092b476e2b091d50d24126ab31cbb2dcdf4ddc27f8fb4d))
(br 111
(k 7 13 0x3fd3b49421691384cd9aa7a3364a5be67551575466e56d0b1c3379fa7a2466771066a0c9f276306b685a466a2a2a4a466f631377f8ff9fa7aa78b74fd9a46c5d3067699d1c60a76274c79989d31e4b1d)
(br 96
(k 7 15 0x1544e9ba468a69ba929442dd3a814464e9114d234dd275222ab5c4deee18e9ba7c6f4fc8f938ab2a69bb5e9e2d2a8d353d9d863d3c8f89a942acbb539a2ff09d9a95d4d49d928814467ab90abb09615d53a3eca7a687da4e99a748daa91b5a5a526f5d6367ae128e9f95da1a764cea23467a09d31d222754a275ae5ca04a8e85b9928c73fe9b1d)
(br 91
(k 7 14 0xd113d5253570942525a25d5449aaaaa8dd4544ba344931b13f61aba4ba86539676113f275c24895b17d376184eb84914dd51458970baa52849ba7ec4a76916888da6f772a33b21a7fc754f4d0ff44d3d5470e535554d53d619a24f6671127e4e87d294b930ccdaa95f4fc9fa6727958cd30d7627b3f13ea56b89fe04d1285518e95f2fe2725)
(br 136
(br 51
(k 5 10 0x50c9aa9b3f1fea7cf55128f27227254cca88c35a51b9a91b5467a93a5692a668f)
(br 46 (k 5 8 0x7fa7cc68961e8b23ad1c51d79a6ac2b2a4b2b14ad7) (br 41 (k 4 11 0x45cd5434fd3d54527495332cc9ea668f) (br 36 (k 5 9 0x14326aa6cfd274955124b3d257330c336eb6635755469a8f) (br 31 (k 5 12 0x1354f52b495272cc92a7b3316f45d4f9aa869f88b9eaa253d139294793a667b) (br 26 (k 5 10 0x14314d9acfd27545254cd3d2cc9aa4e99a7a92aa28f) (br 21 (k 5 9 0xb4ab6a5156dd18eb32864d54d9fa7aa8913929479392b51e667b) (br 16 (k 5 11 0x4d54326b3f595554f55149c63c95330bfad94fa69668f) (k 7 15 0xb7cfd3d5452549d331479aaaa9ea5692ad218692cdd47a8a4e4953d99a3c2ce7ea88aa4e91f432aaa9a9aa1a7e9ea4ea8a6f1b29ea18a3cd67e536aaa8a4e9ea4a99834a19355367e9eaa244e4a938bb4ae664dd254d4929af3d2569eccd1e17)))))))))
(br 141 (k 7 15 0xff959c2b1a7a93a7629d1f4d13d619f6688d423e7689c94559062f9b65d9ae6393e3751e4913e93a8ea6ade7f94d9f853d350b4794c525654fe5629cc7a38a6a7ea72fdae494fb4f974af89eb793b9f8bb7f93e494c33451e67) (k 5 7 0xdb1e4b4b5699a2cb09a250dd4b09429d28699a6f51)))))))
(br 102
(br 153
(br 111 (k 5 9 0x2bc27d062fcaf49a761ba93c59869d31cad9b656a8f37) (br 136 (k 6 14 0x9fafa63caca189bcacab2767f8d2ec9ba7f4708f2b4c2aa6e25da8f512ae4fc4b95aa23a9777515663af3692e268c940ddaca26adad72b2eeeaa3ad349226a9a9f35) (k 7 15 0x3448ea569ba3c9b9ec2c64aa88bbbaad6b715331c9d4de4aad1354950b558604b29ad55255453a2b2a9555255caa62ecabcad479b98d475352b555c49352ec2ef57aca6b2b556ea55cb95bd53b5b044c96e13ec1274992defa2b4ca265253991e2e35d1777555569526de304a12c5715c8ad51e6f43)))
(br 168
(br 146 (k 6 11 0xd72ed5522258dc460e655d3326fb4458961ae94d54f3237c488da529bb1116eb1b895b305a3371bf49171115ad1ff5d524b8b45222c38d3f94d3694d37ed33f) (br 147 (k 6 10 0x574d13ed4f08f27522444fe53cd1ab8d13eed3430c75753268986a7cdc5b89a9ba3631dba55d833b16e888da3fed33f) (br 142 (k 3 5 0xdf2dc4cad2488a2c1) (br 180 (k 0 0 0x0) (k 7 15 0x113534d715711b56eb27fa262de774d3d89155d122dcab98f1b22ea7c454a37c23c6d58977116e8889b4a78bbae8da68a4468a9f5760cdc22e6fa44c69fc56982889bf7b1bf579ba9f4305c523593fd4f55c569fe6f3f)))))
(br 133
(k 7 13 0x4fd555846ed346f9168b9174ed73539ae5f85cb04dfa7cd51d04fd4eab344b96085cb053255d3f56cac091a6a36a1d753f2b2c5a76a79a357608346b357159aec6d6150d3213fab98f594ed6e46d815855b370a6ae2add65779b95731c53eaf37958acd5c91a1935664d137e764eed24ee3725)
(br 163
(k 8 14 0x3ed5d16160913566af2b37c6bab644955c689121ac75ec67d5e571b2ba55e6a2bb358dd0cad8aed655527456ac28dd34b4bfe573f15760a8656a7f1d29a6f9696453558559ab935b18dfc08c6af6d750d138dcec4cab27da9e27f4d435a21ff4db887fd36d28e87dd354f5a6c2344a95a6aa14a60b47322dc7b0add35598da64264fb3473a26aae3ecd14888f3fcdac1aec9c58eb2b0af6304a1d66baa487fab2a7d769b37)
(br 173
(br 180
(k 5 7 0x135abced43276a9a9f272c658dfea9a1b3f27e63a1adf)
(br 192 (k 5 8 0x2c66fcfd1753d531be63aaf3b13f4951bacabb37) (br 174 (k 5 11 0x1437fa2e37e9f354fd272e2b1cdc4de9aa7aaab5a7f2b4748ba8749) (br 204 (k 6 12 0x27e2af4331c304dfab98f3b54d3fbacd493a76a19379a93b4d656635a950cbb8d93b4aec74d0e19a98d9fd549aa569da7f49) (br 210 (k 4 8 0x1374ad595c51d494c6ae286d8549) (br 198 (br 170 (k 3 5 0xc4e8491344e1) (br 176 (k 4 5 0x13f4dd4d24aa1a9b712770d) (k 6 15 0x5354f49c18335ab9be93cec58e9b434fda926ba11a15f4b92c579444919ae251d49455e6aa7a3a4d656938ff53e7e112c5a9f3f5364b7126ea6a560d145e6f3f5ed6f536224464e4dc68cfe3759))) (k 6 15 0x4fc4d527bf91744d7750d27b8a56bca4a4ae925dd834eec2aad5c8daaa95a4e4ad255866f7b24a8da4ec7)))))))
(k 4 7 0xabd0d1746d1d1223fa3b3f28727))))))
(br 84
(br 96 (k 6 12 0x1694ae26aaa6b811ba9586d3752b29d5f5913a2575957c9ca1a569993a29d5f1d0bbac8bba8a3a9abfc36b3a4467a4e94d5ad438ea949a8a79e8a54ea3ab9) (br 186 (k 5 9 0x29a7d3750d2b49b86fd6595c6a6637cddb893b30d1356981296ab51) (br 192 (k 5 8 0x2a28da64a89a527f518dab43455593a3a9992746d6b2bd33a8b5414b374fd3d4cea311) (k 8 15 0x2bea258972d52a25d169ca9223eab4a8a7b111514353d889be44cff17a911a25e9f55a1848115e9da267f9a4416a9b42c48d95e8e9ff516aa9a4354d17a8ea2658b553221aa6a67698889131d336f9545ed33ac89da66d58e94a9d0acb4481446569ea668e82bd8f371ab1d1ab33a8e946a8309223eab4de972d52c5111e87f87dd463aa6972d5266df444aa2b5112953b990d12c450e4e9da6e59d372f55e7fd44b96a8a8c74c3245324d499d4595244b9888436a2aaa6a911433556ba8e555b8d))))
(br 78
(br 168 (k 6 13 0x15b6f97663cdd1b51d3f49cbeccc26e9da447f4cdbe5d98ea114d6ba66245336f8912958e99266a39254dd3f4ed222463a27cc72451d2edfe26e93a4440abb1d6b82055da7b62d731d4ac1) (br 186 (k 5 9 0x3849937c1735b17270c2d65ab98d369352b58e2e4bb4d45c94b2b2b666c1) (br 174 (br 96 (k 7 15 0x1354dd3d4951d1ae7f88f29c41255c21c3352046b8e659528955c9254fe3a384a5474b90094f294d73fd134742757070cd6b65851b3fc45c9d371bf35a392b33ce147616177aca9b3750eca910aa939fe1449aab28162522072c4902d75293d112916a5c26d0b34c9f66fa6e928b99a8b99eb1ca397650eaa56d438e8e12e726286e1c4ad6474cf3764a18f1d44dbf33) (k 6 10 0x2c31b50c31dc215ee11c2c75bd346397463a3c50863a848947c94237274f53326ea6a7ab0c958e9909bb853f4769a0499ab84c3476c25549f474ba92932df)) (k 7 15 0x35d1d23a952af994cd4f0ab94e81255857098d6b972528e135ca5bccf4939c19da7a9f8956266605540f04da27a9fd5d25cc8b79ff5727b1bc2d54638de1228126e9ea7e9996782368378c72c83a4a8db5737d1bc2d6426ee144cd72e67a1ae5cc2d3322e999be92cf6b2bccd41670a4feaa8e9994fe4a2e4e15e66b61))))
(br 96
(br 186
(k 7 12 0x409259aae4d13849a8bb4ad55aba664d58f5d0ff35c9998ea5386ba6d27e639552ee677d2ca27f81ae8da4fd332675d1b585ac9339a8af35cbba8b74aea6a1b4d15a4c74d54ad49c34d26692aaaa89694cd25545a2545694d59d409334dd65535c2ad)
(br 174
(br 153 (k 6 15 0x53aac6ea6ab94dc5c95663af285aa64ae6f5723a5de9c959769eaab9d26e53d13476af9323a5de244771e85aa76b172898b98e9535e6aa5dc9470a6edf) (br 99 (k 6 13 0x15142d5b29e9bd1d554742fa9bb334da3947b0a3644d3746da27dcad25089ee4a1ada8e85cd46fa4b3d) (br 72 (k 7 14 0x12b4fc47c953710654525589274dd2b2195b42e6a8d1995866e8d9fe249723d14d565579ba864dd4756e7e1ff4d958bb26f2b4fe4a2ec6fd1d0b9ab749398d65d6f56c6fb03475466e294af49ce18d94756d517f97d1e489478a523451166b1329914fd81322a9cdcdcb03353035524a9ad655124a9aaa279409b49597292a7f1d) (br 54 (k 6 13 0x51126810e6578896bd649ba6b952569aa86b5a36929023837961589604a397791ab8bba6ad4d6439137acee49ee24b1d894d1ae899ff57cf92b606d2a515b9aa7a95a6ee1) (br 45 (k 6 12 0x157216ad973354fcab9bea3ac69acf452a267f9722af47d8cac6b93d528accf57325176b1aaaa3a7e9ea4a42e579f1ae585355c9354fd3d70e3429aacd1d4395a7a564b92966b691613fe8e92a7f1d) (k 6 15 0xa514795a7eb7a175928f554953d4d51d02648d8daa647903596b8aa7f91b3fc5dcdc5596e49709795350b4fd254d53726f3d52892e3cadcdd724fe3b57))))))
(br 168 (br 54 (k 5 9 0x2449ba4ad69a34d5f499a4add2aa5d959604a52c5af3d166224a6a975a205a2ad) (br 198 (k 5 11 0xd148b2b3707a168ba56e049bcfc554f4375fe89a7b250af35e76a38919fa7b1d23a4ed2333) (k 6 15 0x25533244452fb8515ad11624cd6924ac75844092a44942dc8a22d0f63a37d632691d2e9254f5ad1ae4527a95267856ea9a5511d3fca5ab852d5c4a294ff4947fc74b6d88ad475224dd254f58fa5))) (br 198 (k 7 12 0x2565ae678526e99cf44aeb31d494accd49ea6a56a4b792662e4913851a3695b55133c29a24ce4a8e933aad9411b8516481ac95a4fe4a8ed844fd61469ba6649534559a6a3a2e44a8539735740c767a27bc11729ea3b993464a53d431a359384ad1574963a56cf44695b559987fa354d1169994ea6b855912546ae66b69) (k 8 15 0x4d5251574a8ca3c999354b9b498e99cf49a9a28d5f44f4d1566ae4ed3d6664aa1c74ad1028e86e8f42c8de58da428e3ca547ac79e895476ca566c2a6e94588956658e999a218f3d4fcab840f064b695844feaaa1a7ab0e64b4acba58e9255849a565610d16389537cf4ba2d33d30b596e9996b69a55029d5e2964e4d62651cbb708386af355a5af819e86070a9ad65791595e66ad6c94acd9435f033d6c5ba24cb12d33506ba4f819e98158eaaa527ab2b855a0d595a4e9eeb452922d14d69a3466e98eb4cf4ad494d688a6fa4a68d374a6d)))))
(k 6 13 0x46c9291e99c445ad2546c816899ead266b716e8da928ea4a46e7699b1c226a6dc459ac3632b66ea3a7e8e94315b374767699b7c495338887b294b34c8c74755abb))))))
(br 136
(br 150
(br 84 (k 7 15 0xb6a6ecd564a3d3d3d2da1fccf2caad56efe4cd5b0c7d4ad385b89895a4a8ad2ade16c65c8b69735b60d33ce89f4cca7a9aadc88ad95f67a7c3eab67b132b6b4899d3d5bb69477da7b2b15aa39a31453d95b4418ea52e4b116acd2fd3e488ad937272e45299ed2b34b1a394b4d54315e7f99a53cfbacd1d3d958cd569770d) (br 92 (k 7 13 0x6b9b62548908f9a9027535c9167ad4c08625987b264b348aec2ceee2459e52b1c2d467289c26d94a2658e9d28ea1a66a78b551d339f88f2449d67b34b8b223eca7b6a7ad693d5b52a14f225f6954f513c292b5b66ac1) (br 76 (k 6 13 0x869a413d6be361acc97640d64b4902e1176615ad3469a1fcb54ce7e2b30d52b346b8d75299a708d1acb0431cb586a74665f69ba2692b5a1c5a9594b4d861a5850235220c3471586b291) (br 68 (k 7 15 0x67aa26fdb41bf0d3ed9157b843455f592d2bb24a44d2724a57bfcd7ac86bd64d270b04a3a66678fb494ad60886b54ff495769121a9d2b2689beb52d24349d494d52ed223ed3d495825a4a39aec12d5a3a90d73ed61494bb489624e9be5a82d5ae91385592276d60e242d36d5455e348afd496aac8b5309763fc27e26688d16bdb47f9ae5ad65824e94b79) (k 8 14 0xcd10d6387b35576912563694ae094f92a7ac119a638cd35d82d110d2b7614885911a6b96ad1609854950d266a3b44295825915a4596a589c486852c356d494e29114fadb06a8d86d261561434928fbc2ac20a53f5861a912e2d68fbc2b04ad92b99886da55b4ae8ed14f752690954d5854356170443561356b259488b0b85022d5a258e642c236a44e1436b3891fe6899a3e8df1f4ad2d41954a56b04d2294cd4e8e20fba3b4525382ad85968d65023ed134956379)))))
(br 108
(br 146
(br 107 (k 5 10 0x14a939833745d1329ab4cad432a33d13d408a72d54f869733f) (br 93 (k 4 8 0x2cd375367e1eea260c9ccca1b59) (br 170 (k 5 13 0x13fe0a9a97a6a4d71ab4aa32730ca1a5713564d1) (k 6 15 0x14f5649ba7f271995853524ea799b4d6c53a4cd162e513609895e561d28c1b484fd2c75ba8356cab0c9e7e9ecac4fc9fa872b93a278d))))
(br 158 (k 6 13 0x13f3fd130fb6b97270a2737167b186bd355b3746e9245fd9eae13f5b376963fcc326ed7385630fb70e067f2b1516ba271708b59e56a89773327f2f) (br 168 (k 6 11 0x46d2727cbb4cc9ba8ea18c393a2e2465e2974799c4c29d1753e6ed729aa5a8ea1a7e44ce1334bb97a66fb26ea5a8ea1a7e29e9930e4f0d) (br 170 (k 6 9 0x2c72b50d3f5a44ad7d36b1a6e93b2714dbcb4237d4f1bb795bf021b58d535433eed33515f95a7f75) (br 172 (k 5 10 0x2d2a5ab6b1cad434fca18c14fda56666f2745d33) (k 8 15 0x19b6d1b1b696da391399e0449d3a5a8a51b489b6de449d3fb8adec2b02be92754d4bbce34b8a9e58d1b45eb653ede297139994f54d3315b62e574bbcdd4939be99a2e24f331ff799591715b69f022beff35d27bccada2185c08d7bccad17a792b646864dd6353d434fd2b4cdf62f32b13fc0c9e1b4d0689f76d53ccc92a86de6569f86ecae664354329713296a191b31cffa3ab699cae6b690afd2d6d53d6395a869f8dd4364e8b8669ba7dcad1799d94b1a4ea18a5cad433ee3653cfb50d6f9fa2e6366e46d1749c9ba2e97a577516aa19f769604b4aeb7929ea1dbe6b61))))))
(br 168
(br 84 (k 6 14 0x12f4cc49d3770471668c6ea5c16275a44a9a1ff3346ccccdc56ad2dccbeda14a5699ecd0b32b66f6d58e922b49daa9334bd552b67b130c39b89930e4f0d) (br 102 (k 7 11 0x1792e258c944fd4f584b192b5c92bed0d0cf8da869f9139785299ea3c4cbb3766653d132c64b49061c9e1a6e9f64de2e998c107753cbfb8cce4b5906bc957dbcac2b48609baa6a962d32755cff9fc97323ec1fe6ed726713c2933a4852a933724f3f26ea4a7ea1c6e1a99) (k 8 15 0x159624aca1ac4a9252559264dd5350d6f8dd224ad5789446cbb6e8dfb6afa8695a5644f8ca4aa1a56a255e3d092d25596e8a1a272517663c9e1a550b1a2691122591a4a5a4886d25c249732385572ec5b31c59126f24344dd225da669ec96b2122435c252b1cad2ed329d0e1296922c8af448bb1256395f490bb2cd642b57689489b497a6a998d73fcabb1a2d8bb2b666e113d2b64a6bdb6f24892553449164d724add1c26bbeed2375854f5472266bc5d1b2266ec9c4693a6ea7a7551325ac9135553d3ecd7495ad27a812fa2aa5532c1)))
(br 102 (br 164 (k 7 15 0x13f959773312b99a8ec286ecad35a688f37ca167ec46885b925624fd374bd3351d421d4bb1c97b65d326114aa3ab62ef4759495d6ccf899474adf686aa414f99bfd635ccd75865656d619fa6a8693f2be4a4cd6f4fe5f6925651e6e9fa2e9292b4d6d399) (k 8 14 0x3ecc2e057524eb7e645b656a1a2e9fa4e99b444acb24ada24ae26a1a2e9f98d34513938d199a640d199ac32b5c4d24ca7e1b57193da451e668d84cf02acad36d95a7e9baa4ac816582ba94268d6666b296525f695854d2d2a6cfc68b5b334c93750c95d2cb090dc4adf3f12ba5a87592e248976c6ccd732508b4fc6d5896f4cd2256d474ad82304a39134fe678128e3ecb5ade644dcee306564de35722a6a3c4d4353d374aca3c355335)) (br 180 (br 84 (k 6 12 0x12b5f422e668d899b7a2893f6d5955595d343276d22f1aa6cd41232746d3fa3aca9aab2a4c3495a6aaaab2fb) (br 72 (k 5 6 0x7dd25610d24c9132526aa4a4ab7c34aa8992548992a6ac1) (k 6 15 0x112589a68e4ca1aa4ab72b293334bd5913258c945358d2b5c244cd415ab8c4cdd3ee669f8acd1c898d899c4cd73764e1713691a6eb1a5d95b3356d65928bcc4cdd555434966ac1))) (br 96 (br 192 (k 7 15 0xd164468b23596a42496a4e8b52753379073898d15794aa902a8b234ea626acaf24c94a1a5c24acb55c86ecad7b264b92d5176bcf4b2a7a1225dcccbfaaa9b94b4b4f6b2d4af22caaab756d2e24aa74b8a969fcf5732508d5d49d3757335) (k 5 9 0x16514f99aae34697591c2113851aed1acb321aed14c8acb222ec4c9d54d3495a4a2d5255c95335)) (k 5 10 0xa925e86d24a4d94536569fa2e93a67595847090d23d72449533521a2e71a3a97633daf25)))))))
(br 112
(br 172
(br 134 (k 6 12 0x2bcc7968af4e8cf668adb0d3f3ec99525b31b11b9ba6a898b7574995a6574d25666a6b4306d22caf132c79692744c8b15da6cadb2d513da3863a7c8dd1e5adf) (br 154 (k 5 8 0x287132264f656545f660c6c7da563fd3731d1b50e26b723696a2edf) (k 7 15 0x14f44c51d378da172b1f68da9e95a176105ac9c8dcdd172aaaeccd2d89a164b55d17f33cff4de36aba9b1342e5646d3b1b32b4cd2d45df615e792d5a225689b1ac15a5516ecf444db20c7a3ab69ec6d0b45e5b49)))
(br 168 (k 7 12 0xc4a932d49c46e6a5256996a6646d3d27a9ba2f2d938aaa7b891124ab32b8da42653ab4de466d263afb25ea695a6091ba1a66365499a826a69b4b12c0b048eb667a099b4e153d5b54996c4c898c19ea6aa4b7414ed99fa8646e764ee2616da3d34d14f66e37e6a265751b34d1b3432b46cb564e2b49931c5d95ed52d2c6b7e5b0d) (br 180 (k 7 14 0x4d5f73d26b4d4b430a66d1d5b7da5a0f2fb9ec74d127a9ab746099a6c8aeb067b0b10b96a7a8ea9a0aa8dd35356cc3429f4756e1a99a7a85a568981b63699cf446e271d42c97a869ac35b225663a272d48825a9aac67b8d8995b91b6fbecd112f4ad358dac64be5abac4d0b5a896c4cfb3744be5a8ec359b49) (br 164 (br 108 (k 5 9 0x66c4c97a5689cf50b22697c744fd634f5998ea6e9a93f56e370d) (br 102 (k 5 8 0x44d1b374fb11d86a274722e8ea7e9d91b95d6d651754b62733) (k 7 15 0x47463a672d2268ba3a86a6651d0b2e4df16cbb21ac74ce5b8113396e645ba661766d4ce5a6113331e5b7509986a6615f0b56d3344cc796a448e8991f689a4467f265a4ac8bbec4f53396c4c92d289ba272dcc889cb4df42d17c08a39af1342eeab5))) (k 6 11 0x1810fb4ccb44b5324899a8ec3496cf53511d4d53d3caea4f4c7609355ade45a85ac75554d5f64d575475bab90b74bd3537d1b868df85aaa11bc6b4aa6c355d9ea2ed9)))))
(br 164
(br 92
(k 6 10 0x1815d5423eec24888938c6c46f023888f48ac32517589a1a25697a7f8192ac2b704ba8561aeaead5)
(br 88
(k 4 5 0xc737c92b34a916e6b9beb5)
(br 108
(br 106
(k 5 13 0x204a18e8fa47522aca9f254dd2b3ec4495659c4cff)
(br 111
(k 5 9 0x27b1b4bc9f4350b45c4f626a693d50e1b1d2b229ecd4f9814f497a7b513463b25)
(br 91
(br 137 (k 4 6 0x2bf1b50d252fc4d6d32f) (br 134 (k 5 12 0x5fcfe3a85ab29dc953d4d42863b2f4dc2263aadad31b) (br 155 (k 0 0 0x0) (k 6 15 0xc746da31d4d50b12213f4084230e04710aad296aaeb44a15463a2371d5dd8646cc75859a5353f5844e8e7776b94d56eb325))))
(br 141 (br 76 (k 5 11 0x2767fcfd6927f4b27ac2ad36131c68ac263d3468ac2a5a244d98ea52767fa3add) (k 7 15 0x151606b62fdba9fc946ead29fa4b6103ecf781644355d542474c7689a55a6c34d047d3589c08c2606ea1ec61b093f5d5a2a8924ba9173764a9f86e9f686e05913469a1ecddb094c56cdd4fc81c0859c88c33fec224a51206a252d6131da25d0fb44d564f98e6d9ae5d892a2ea124551345614799c1ae54e055b614f6a8ad2448ff35e7e71)) (br 146 (br 61 (k 5 7 0xab102289229d31c8eaa30d0c36b9164aeea4eaa28f) (br 56 (k 2 3 0xa8c74d7) (k 7 15 0x4fca89a343122959772f19945aea4e8d7a8a3c294b3ccaea2cea25455750e7e2b11ea1a5eba91d2ecd7a8a7e350ab4356f5a7024ad4f99a7e54cc75d53f689574fec24746bc4d4fa88fc2670228b2211f816c6ea9f8c2334d730c61b09a2a8924cc96154d0d458a1346ea2cea29f94c8e9766ba56b093f35da214b1d2eea25d0b35bf0eccaeab4aa2999813456129eabd4452a453267))) (k 3 4 0x1bb1d45c5d6d313))))))
(k 7 13 0x1ab2b4bd335755119a6b848d8cb8ab4d74ae272d11335e5b1742ca88ad96afb968b555e86546769f9ae2dc6396b2d2a444a7e2b6b6b2b36569ec748e98e468da0cf6f98f1d1b4d7ae94f2169eaa2d737e5a44cb2869adc74d75a93f1616651b3fe56a1a769fd6c56a9695ccc6fd459b25))))
(br 108
(br 176
(k 7 13 0x3ed813063693a2f3507fa7e8921b4d306368bcf46064ed8a6e9e849eb73d53f0e2ff27556de37577aba96296abaf32b4f4bbd2895aab4b1bb57bac942664e9ea6e21a9b9f71b9aa5e091334c35d92faac9d4f0b79fa969e8dd9bb5e4a0bd92b5e2f51)
(br 180
(k 8 12 0x23699c951d1be46e4a6a935237254894d23725c89738106bc4e7aa6a160da6ea44a9b5cc8a946ea6ab99286ea4a8124b5d8eb049ea9a869134363b7124e28eb7a7b4d46cdf86a6621a4f543536372b16f5eb3a66a9b5592b44aaa7a17ab6d5466986bb13f8daa6d79284be669dc4c60d3cd73544f52f1c5a5634cd4093f4f57b258e8a1d346a9bea1a262cea6c76373d05fe354d5b63a5d9aea1c9492cd61b51)
(br 184
(k 6 11 0x172c13ec9ac4cd522e9ecbd274ad0b06896b27a694d22daa6fa5f0d13d60831da26ecac93a96aba1695c369a4f55149d3f6a9134353f6f94d3565f1d)
(br 188 (br 168 (k 6 9 0x14d6b9bb3d1be97a7b130eab68cd30cc15d852c9c66d653e2fd9729b3d6bc9428f1ba69be6a91392c348da5e17aaed0d4d4be4a8683d5367b1d) (k 6 15 0x37caec95554746f8529bb352555592a7a8e8a5aab254753d40e0486a7b91026f2b1dd4a6b9ab5d1aeaaa757d1aedd9286bc94ffa683551bc0e154d9eb0450d134ccdf8e982535a55767ad1)) (br 192 (k 8 13 0x4ac3ed0d8d9ba8989fc6c8dd365699a2f3d29ea694dcd94d5daaa5fd5b14f9bd56962ea8dd6c60a9aba94d53ebb0b9595b5343066ea694dccb172b2ee6625699d6d4d9ec94555a26e89fcad4b8693d8993d92c74a7976b1aaa55d4d2fd4f55656316b9c955544ca6a7eaa9bf4fb7b1a1434d37c1c69b252067a3167fcacdf55667350c14cd273552f9e9554f6264cd354bc752cabf89fdfd9a9f0bd26ca593927ac986bb26a9f89b3ed3d53e6ed79281a25ec6cab3567e99a5f2524a9ea5f138e8b594e689f71b23abab7cd5028b12b71c4df53cd59fa269bc961b51) (br 196 (k 7 15 0x236aea2f354951d0d74ad5d44d3345cdf9e93d4ce3a5746baab7592b44236d192a6a916448b91b4cd2b44e7a4f4dd8eb044f63697a2e26e9fa9ed744c3569e89d54bb928b7a9e17b1b274d59f8c73566697c942f64a54cf45e93d54b763a4eccd1772544c56cb35367a4fd4d0d44b92c761b51) (br 200 (br 142 (k 6 15 0x27a1566acfc599af2757d4f2366ad34c72b2a6cf4b7cbd33a8c949e91b1332f4cc99c953da8c4c8d9aa1be8d9ab519e89fa9ab3abf51928d59da5f0d) (k 6 12 0x14d29ad52769b90d2a33f304dd9ec6d0b44d174cd2f1a929a9ba7b5d6b95d46efe536aa27b2753c5b67ea7a7a4f54f9bb5c26ca5938cdac9866baecb699aafad697d56a325)) (br 168 (k 8 14 0x237372ddae979bb3d2aa9ec4c8992e2de8d9aba966522374ea0b34899a52c9c4894a4dd9b59052dfe4f8d05e99a4f4f4f8d129b3d4fc5f9369ecdc9bd3dae0994899a52c9c66d64c335d772518223cc12da47a5e9eab36f2eeb28df2767e4fe96a6a7b1b27ac70bd4db564a25e6eb049928699c94adcf6271d276b18d4b564e35e7a8991b534d537c264d5c6afb3d8e8a6c6e6a26ad72b24d9866baec2dba96667e2cab6cfd4d93c764b0d) (k 7 14 0x1b13633d534204556eada9ea9a35c5cafadd2cab6afad4ddd4dae89ed774a2e5c1556eb252bac2c744344ae64c12cad4b06b7d764a1bac12b6b6d358d25692a17755742ed5592a2e8da2686dbe6a4ad3f0ae9baadd0d4d60c963ba1063a9a8ddb6561331b1c46bb048ed348ecfc6ff041373f294c18da2e89ec55d9e91d55c9ec6cdf11d37ebb4d869334f4cccad7f2bad75564a182ad9aeaac96ead1)))))))))
(k 8 13 0x15b1345d551579ba4ed712f1af1b7d848d8cb4952ad35e272d286b6ac23057733da1aa8c3ad9894bd2d267592e24cd1bacdb579899ae44c1558d89a7ea91e4d79ec7415266c6d6115266d0cdf96863b4b2717f5855f692a69a4ed3f2b5273349da463b0d0d2d09623353d4b6e20d2c1335aeaa88eb34970735ed658ea26b49696bb053212369449a318f334b4adcdd6f2f6ab86095eff31e664cd9a9ec74164a5265824b8915ed5ed7ac8cd2baa68da474912c59a8931c4ccc78ea6e9ed6421aa52259a4ba671325)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, true), (138, false), (135, false), (105, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, true), (138, false), (135, false), (105, false), (129, true), (152, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 153 = 0 := hmem (153, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, true), (138, false), (135, false), (105, false), (129, true), (152, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1.main
