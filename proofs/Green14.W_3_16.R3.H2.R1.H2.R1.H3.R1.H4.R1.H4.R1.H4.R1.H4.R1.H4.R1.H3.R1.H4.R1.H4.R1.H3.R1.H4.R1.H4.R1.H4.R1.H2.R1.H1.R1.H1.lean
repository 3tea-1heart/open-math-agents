import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1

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
    ClosedState 116 238 (0x300080001000000000000000000000000, 0x5c760000000000000000000000000000) := by
  exact (br 98
(br 107
(br 148
(k 8 14 0x1f5172d43e8d258d741b666586ba5aa3453abaaa91a9d2aaa38b12fcdb26e9dc854bb08d15a4b543e721b65dcee0e2d290a665aa5c6dd1e872d2ea9c961465574ceba909bd67d8b26687a43a91a48c97e3ec4c87e065b4d1214e56922f81a6aca4cd55346da22e89a3569284bb9275b4de4eec2a5d56ba2aa50d743e973179ab543a8a16d99e6a919589193e85f9b4d1b68a1e95390de9aa9658d749fa6687eb4565a91f5812e6bb9d17e589a36d46835ababf13287b6c954e84ceb35d4c56d17f81a6c9414e8ca7dbd59437aea4a68883a852d908a73ed25b49995a4a5a4aa6d752d4fe660b75f9a23ba4a83a7e8b34d6b1d)
(br 92
(k 7 13 0x5acd41f4b59aa3436d2129cb59adb44696a9d0b516a8d1a4d59a9335d12a3c9b6446da1a499ae89513e49976db1e51a4ec94d291336c9d16eba2ba8cd5f1a2750b9996a4fd134cd3b24f8f2c30bb49b213f4f2949929f7f3547716ab4d850790c746254ab88a2468d24c8b094b2141e3a36d47256232d)
(br 106
(k 8 15 0x9927c771b5624ec5b62c6b12e5bc2e422bcb75ccd18992a1ac9b96f0b1a24c95f3b5fa0c2644aa952e8984694a7922252c4c6b2555e4e8b99328ca0f1314b214f8911d46b25499274af5f93b5747518d6e8b0995293a2b2b88b4510fc752653e1746d23c7d588632844e53e731dc4a9324e93e8313e8b5f845a94952c499a4aa12756edb232909623748d359194de8e464aa25c7da7c85abcb73192144c952fc9f23a46a859e27d193a87d3749d244b14ca4c2bd1a428a54b92a254a549959485192553a2556e27532bb)
(br 78
(k 7 13 0x11752d135866a22735a49a434d65193640fd17349210b43f60d5fc49191a4d928896aa4d9496e246515aca945f9b69092160513968a76ea642eca22fd134ca2e04f5fa64a9466c21b254a333b16b1717e89a66fb1d)
(br 155
(br 50 (k 5 8 0x1218c8d2549b33518948532549218c8b59ccb4469626d976dd) (br 57 (k 5 11 0x48452f16359f63ec5f4f121a7e142095e5bdcc859b7193446887545a96bf) (k 7 15 0xb107e1a66d9051f4f29e1d29a47921456c3855cc23e269088f58c6420c9322d1ebf22ad116e33a9e5f87e19c2d8cedb22cd34787c23e9e4b5354570ab9847b6d212c63237448cb57e4b5a22d16223e3222d7e4552d688ec264b1444820eae6495154b57e4d5598c9a249)))
(br 176 (k 6 10 0x14d5644595f6dcd41bb4d2d45ac75323745aa331d3a86c9d66a27c972bcb54687d2344f27c951176e91a3eb6c3ea4d628f) (br 169 (br 50 (k 5 10 0x52a22a91e51921e5ace43691a3995f4edb669cd46d84c9cc971f44f92e833ed6246b74bb) (br 43 (k 4 9 0x932fc29511264dd459b6499a68f) (br 36 (k 5 7 0x6e9233992d5cd634d25a92c4492d645669e33ee683a3335) (k 7 15 0xb1444445134669aaf99f35135ae931a6c9488cb4346162651622db6499a60ea2896335564991b25ac44e6111a22651619c8b6d926698369b25a9d46316acf264e77d26a266ba92e642651622ce67d8479b50f6d9a65d87c46ada48453c648cc969a44448adabf34429d22d494b19969354b4a76e9762d1a2459b6499a65346dcd51142ce63b)))) (k 6 12 0x2fc549425388d57d3c2bcd76509e2da7c3a96e4849544d4a16b1d4b4dd4ca2c256162229f2dc99459cc419ec46942529a2459325b8511d44f22c994fb6cd3))))))))
(br 92
(br 142
(br 137
(k 6 12 0x1291119aa8ea1951575559da5e96897d657320d3c51d4f546ae4b62297cac4b52aae952564d54466b1913e4ad26698b5559b707)
(br 109
(k 5 9 0xea9f2ae9eb394fada3c5d9562753e8b9bf0714f4f92697956fb)
(br 151
(k 5 12 0x49463d3d7328623e9e770c7c68c74293a5a9855b58d2648d2849d2d6425a5b32b1b307)
(br 144
(k 7 14 0xa7b7c6f9f61a65d8d65329cfb0d32994e1da783b25b8d565a91bf734a4ee62d994a4d595d0c23cbb29cfba78afa764ce2d993552995d5cb89329492d858dfb9b1a16eb3d55cd1e4b3b52b5acd8451e5633cd55597707)
(br 74
(br 165 (k 5 7 0x7763a0e67a4c16daa63b424eacc47a0e4b966d3) (br 193 (k 3 5 0x24ccf2bcbb27f59) (br 200 (k 4 7 0x13a7b13c35507aead35934c91) (br 207 (k 4 5 0x18eacd7499a769ae352d) (br 150 (k 2 2 0x4ac91) (br 168 (k 3 6 0xb0b5a3d2b35d2149d) (k 6 15 0xacd1d8e2cac29ad7431c59586ba3d0945b93285274b4ef423499566bb996c44d6b2b0a629dad38d)))))))
(br 179 (k 5 9 0x15eb32ac558c421434a534b31ebab88752952d2c9e4a9) (br 165 (k 6 15 0x1dcb331d47aea461296a452a296cd4592a4a5057cac679dca74985b42d564ec5f598937d9ac6f8be234933c9525d) (k 4 6 0x2a263e942190a63d745915f53d3faeaa335))))))))
(br 106 (k 7 11 0x52a8ab2244fb3526b652721f66b7d07d37e6b6d2521b5170d25bb7c90a2e6fa3436d21468caaaafa7d9ad744aae29a8da36d212ee94a6a50d6527aeb1a5652f36c2d286da4d490935aca4f5d2bb6d1b697a42b6e351b25) (br 150 (k 6 11 0x1695ec25d332131d2719e4aee20db1336f0a2a2aa8eb1349cb2465ad2342469e98d95514a953112568c88d29410b3d8d4fcaba789c94b1352d219d92f93cd4265b6a5a429790789a4f29) (br 174 (k 6 15 0x558ab6d89327c952e8db3e9211194e71a1dae71313edb468db2531334cd40fa1adab33dbe9996a958cf37f1e9393937db28d9aa8f590d69093a99) (k 8 14 0x11104c9f475445294aae22e2c6a728d36df4ba8da5a86da27814e561544a592b366b22663ed66429cafa3659124a35c84dbb892b485174cd25a8e351b350da4686d236229483ecbd591e453d1e83b6c3ac844296a3e974366969783669e8f41cb39088f56d076da366b6d095aca52c6836dbe9296a8d2fadea2ed6a4f114a452e766a44529486da9d232b0971665391b689a32496725a9b227732a8cd6fa0b329eb9c4cacc651a4653a44e2335c6844566ad94e7ddcc6525e2e33548e427dd3edb55)))))
(br 87
(br 99
(br 89 (k 4 9 0x949531d4c5133a8a91f4d244daa93) (br 85 (k 4 8 0x978ce4197e93106a11ec9f) (br 125 (k 3 4 0x2223496283) (k 7 15 0x20c9f2865ba5e6f07d494b5498761fa3c23c7549afc0ea8f499cc57d2724f9329a94abf4307568a4a6723c2d59f2f4989f23a3751d88911a691167a4ed66b2264797e2528ea4cd75b14f15f29a8697cad373597e1ad1e33c774b03cb44b5958b545d7e0a60ba5e4796f2b4192c5fc2c5a91e1d86b484a6485067b))))
(br 106
(br 142 (k 6 15 0x15d142c89baaa8950b291b4842aaa6e94263534cf1ca422549359095256b0abb2141ed2248ac8f47d489e41a24ad3c47c8c9f48af6142aad658990d242547941cd1bd8493993f2926719) (br 147 (k 5 7 0x2732517e92db41b525b6cd49ab4ab6a4a8d12145e4a122bf2551346d7490a2245d499aa32dd) (br 137 (k 6 15 0x21e51d2f46529b4b2a45d9e30d34b9a8e0dac6ce511bea348ca22dd08594a236d12b1ecb32ac7e534dd35a8f3513952555a39399aa2e2dc5099f352c6535d0a51f6424888d5361f15) (br 172 (k 7 13 0x2daae9ba4945b5f22a88ad290dc42d2831848d95a6e294935f8634649347d342c5072fd16308fa68aac958a6cae4246a0ecf0b129aae8fa6e9ae562fa6e1a4a51b48d1ecab4792546515838a51be8d5f88d27d673b) (br 177 (k 5 11 0x45afd072cc4ac419088f58a5e4652a4aca626f214bcbe12252c851929ab69bb695fa0f4f) (br 182 (k 4 9 0x22a91a2287ce5892236926a97a228ad2529) (br 187 (k 5 12 0x2549160d2152e9f2b29ea5cdc5f0a5418e655926bf41cb3) (k 7 15 0x1254544ad07444cf4991e4b91a4a8b1256767d26a9484b525115a5ba0db6913b2ed7e47dfccfa6929444fa126bf468b49e58952529c5a442469aae91a243491a511465bb951372338b0eca794e565f91e4645a43d213e9212547946a944655d3ea9a0491fababf11e599e49546911465bb81))))))))
(k 8 15 0xb107b3ed1a45d155a5334854a44d7758d594c6221229091a8b3ed633708b5884aa363b612628885f9171d44d1a44d214f96e58ca422d621625091a4f953331b4b7a6a3aa3b212d55622c934747b0f68d1525aaaec24d4b194d596b293a631112323d160e556b19bb744a56f8e8a955825d4796a2a8eaac56a433752b442366a8a9695ed0f2d6fa8e88d4773220d07b788d2b51124f2d2772513e4a8d31d9492724e8eaaec2cf)))
(br 82
(br 142 (k 7 13 0x22c7b36c6d92624d7e5b9769d090c54909b3a56376a4cd213653a19f4349454a3307cc9335a492b66faab0cf5c4ab13b55286b22845155448da45b48692122999b1546423d1f41e8fb693c88b24299aacbf2ed3211eab20ebb27db255d514ccd2da4d98cb545b84cd3ccf4bc9f0d24e8fa8f22ebf0754797e35c4d2637ac1a9ad2a5a7545db633d1317cfb2fd56c7) (br 147 (k 6 10 0x6d5d64b6d174bea42929628d1255fa2690a74ad2261b2909b575b697d3651a1a521564c73653a56cd497a2658a6b2d) (br 137 (k 7 15 0x97919525173469b3913351d17a6c85112736d272272909b6da54c99a1f756c551484a48d254e34baa568cb62c6a427da6939524a9144d91b37d4653a13aa9ce5211e44ec64d9469370daab31d5b351aa9797d4666aceb1a51d2f31c639f48cb22be8a22d1569b98e5da69594bd354e8fb37cbf33c9f2551a344c756c5462d531233726687cbcc7a69332dcbf29cab33c6fa6655b1e6a4cc9131e232d) (br 167 (k 7 15 0x4d48d0799aab455d215d66ad2d3446b5a8895b1524663a6e55a232d0a5df66a139364dac6df4559288d6b62a25735465212e290c95154e9394855509d6cc96da19e5397e6da3c92aac5f9be6da74bd93510cb1478bb2ac91e257e7db55372424a9625fa6f0b24343a6855cd5255685f59e6f9b68f0d2d0b12bea6aab4dc6fa765b3b) (k 8 15 0x96a9a4f91e5598e5f25aaaa2a9a925a69cc39935558bf4ad8f771f65fa86838b120eb793e6b2fc7b20edb4785391edf1bedb0ca9f0d6bf2ee6e4e40286243e732d2569bc549ba869097e95cd5565253948519494d91076d97e90cd4909b292dc53a454aa97192b3a8d0aa2ecc4a16bf368bf8a895ce5491e4d931319468fb4d0699c9326ca428ca7441e2ab2aaa9aa4b6d6acec4e5216a8d52ad215bd53a6acaaa9534de5a52e6a364792a46fa232d3229cc56636314d6c8f2baa4a8a919525215b56524295a33350d94c4da2a8d94e5214ec942ad1a256fa17ed52ae9a4ec567759)))))
(br 72
(br 137 (k 7 14 0xa6a62992c51129ad8aba568569ba698889498e329b4ad3756216a8b8cb37142c596a9d16ab9ca51a6f47d2d49498f733acd44c8ac9a4992853a27cb71b2752658e264468d134d65a71b77394c746e94d589374688d33e6a8ec543d88b0c68d3754222236d2446ce4468da4eca53e4c87d0f228cd43d45441926dd58b5433e6a2b4b11d6521646d705ad256228e9110e5322c5114771b2d) (br 147 (br 88 (k 5 8 0x322be96b3525e53d4334d2b67cb4d506acd5654452d45966dd) (k 7 15 0x1ba99354a10c78e8cf1d66a13e4cb74c733e22948275169f2849916b55d3e49932bb6aafc3aa542ed3b5f91e2ee9e2ee867dcbcae9650c735533496843913246d65694a63a9aa4a0cf94aa68d496da355bb21)) (br 157 (k 6 11 0x469a4839995249f1a66e32ac49ba642cd491a539588dd4ca3d290b736c79364d2289211dccf4c84aadc4ad1c5095adb948a49b2692653a2ec9d2529f265ab1d) (k 8 15 0x22ec1d8c83875328925f14d33d7e5760ea19594d54d42e6e730ea5bc6dd4c4b588dd17d328f1113a92b12d63588dd4cb1c2b507aeb324a85691abf254b136d599a895b4ca41b28d1a53a12c4696e499329db18b510c9f17e4addc6e1a41a7169d2f84b1b61a497290dc594312d6525f2b8359b66926433cf22dccf90a5e5f92a6dca4e627c5699e4f9a4599d459a5e5fa658e0eacf0db3a8be9f0d288adc3b99e888be99478fb41c7da4a8b916a116e28a74bb2640b496399592f93a6e9329f6ac745d8a72ecca53495a0e4b94e75264cf39837ccf459b6b125a3e9ba994788bac4752658e1a4752644fb6c468d9349329d1265f93a4c8995a95ac718e5f86ed64d94f92e4e9325db563b4f))))
(br 137
(br 52
(br 62 (k 6 12 0x2a4a706c29ca92ae5629a0e6891c2374e5d0a68e9a256e449a92b14cada49533908f235564e98e499162754f4f) (k 6 15 0x18edf1943f16653a7c2f0a732a3c1be53caeb2cb8764114c29d3e97dcc5393e29dbf0718e558ab54cd953d3c36493458c22b9be7d94ebf0ab468df4c952d12d2638dacf))
(br 47
(k 7 14 0x13a5a91b35152dd10a54c552d16e54846cd4d5456e64126a94cc435529b998f1d11949d354bdaa3549d9491537532536221aa5598ec5ccd2f4c4a1a5f298ed6435451ac94d4b51a2ac8f10ad52a4c78ea638d252639aa3562a369ba5518e0b26c946223a8dd4b5322649acdc345565bd4d294684c93aab25451cd98cacdaa7d)
(br 42 (k 6 13 0xb1039ccd47525434c52f6397d31d3a33c9f2dc9994c74274991f69a264a18eb54978c74bd622647d4bdaa1b2a4b563b15) (br 37 (k 7 12 0x3749d444466b2364a95666a4d5ba1b28d174b18aa5a2d1ba8aa5a2fc6bb98d54a42cac511ac904127295bcc7142ab2e87da84956a83caac9d4a51a0ed733ac745aaba999bf3109731cb7978b12b49d2a5be13ab719c97879194acad2ac9736cb731d1e1d4d52c59e7d) (br 32 (k 7 13 0x135375151332d25b3116b1d1626a9327d11a4d5119c8363551d4555d2e96a12645ac4bf274358f613acca92dce63b15d9c8365a829a5c6b4c4add388429e5e354c76f94f4e4b54799e6256d364dd57499a8ea194394a6297c7463aa66ac544698e589b26acd4e7591aa638cf5588b13eab04345afc8ea2aa72dce773) (br 27 (k 6 13 0x534dd159465373569abe9ba3762a968b441b32be89f254996a9474bd8e5748531e531d0cf27cbf559079ba533119e878db4d51d948cfb78b12658e9b89933daa7d) (br 22 (k 7 14 0x2335916a289524e9aa4688d366b3354c44c66add097e2573366b211a2e93b59a3a6a98c54be8d95f4b55596f47875638951d485265aa5a6531d23ac6911476632d16e598b52158d365218e9ba133595348d25ed51531d8a888c657156490ca539164a99a8991326b4c65a7d) (br 62 (br 103 (k 4 6 0x4d4638a65d11a3a93293444d5) (k 6 15 0x5592e6d893638835b94f2f132588ea3389cd749751cd98c86cc645e299195658d32855b54d331e5629cd331e9e2c55a8f132469264b897699b61b693639330bca724d6edf1624c9356a9354b6530f)) (k 7 15 0x13288d345893288b746ca744e8a7a9b3351d4950cbfa8683ca483cbd35ac8c724c54afccf2dc7627471232852548d2a71a26690aad6f16ed54a6e71d12d3291529d574bd275f894c752d8392f37c8f4a65731)))))))))
(br 109 (k 4 7 0x8891b431ac7709d253215595307156fb) (br 144 (k 5 14 0x25696acd8e9492d4e9a6539769912a4c883a9f554eb549496a699768d2524c84cd3cbe47aaca9) (br 151 (k 5 9 0x2b294ad44296b6916a2c9a254e944c9538d16a63cb44d507acc544e91e639a2d9) (k 6 15 0x354c72ac14b63acd2929cbb2aca94c8ab4a51a1665da65aa792966385aa2a792ed566a97420cbb4c90a5a849acc9d2b4cf29cab2a6976716e5a8a92d58e31cd160e52265aa4e8b329c9d2a69695))))))))))
(br 110
(br 85
(br 97
(k 8 13 0x257191c5094bd1749c25cc6474e28c91a11e53e2c5e87238de53132cd42c45d272a49a51d9a9144e8ba22d548c91a5896f1aca711298ac483939899a5719a82fcd527464ba49c6ca63354644c66a8d26472750d98ea225653936447a24479b23b916989668d9a93941c999666c9168daf8bd4448d266a21621cab33526ab2ab3478cc54478ee9ba562267da6e88a3c2b0e4b3938245126cae3355649ac74b1424e2b5)
(br 87
(br 84 (k 4 6 0x2669098f3523a1964263c5485) (br 70 (k 6 11 0x284fb2246d8828397c28e8e21c8699962449115d926830db90824b6e6651884c853328d7a2253136a3caa884d743f4793542662bf) (br 56 (k 6 13 0x36c935f6128c9194c66a7511725afa2d46122c4128e8e6d844a72b51866a3ea32bd093aca12a8a32d52ca4e4899aa4e1f632b1) (br 140 (br 28 (k 3 4 0x26a915b509) (br 21 (k 4 8 0xea428c249a3c5f20cbf) (br 14 (k 2 3 0x89344bf) (k 6 15 0x8b25cdf264ea309268f17c36cfa6b1154c922d11224cd1758a0c42a2a9aa242650abf093478b12450620d7e0f)))) (k 6 11 0x24c444ca9ea0e8f3452b12258a0c83a56a108e20d134ae8e58c874de23270c6286b2564d218c489a431a86721c91335)))))
(br 132 (k 7 14 0x5551912742ca9ba91916727b28a94662a5aaf485a328a955a6a646d8e21764e8ca16468398963e90e48d85994292741c7142d6a8ac74166bad0d55909214be268aada8e8a6d0c90a771d454e245d2f4764e26f4d595158c88c8e49317616d5) (br 137 (br 62 (k 6 13 0xaae44892d4638ce43d3c9aa4e469532f044ab36f61e8e236ba938b1184750bd461d46133a624b9268f) (k 7 15 0x18e4bcbc459a230afc35a7ca191a9389f0e28f11e5724d1645532689270ea2e9c56a910772783e1f93315c935f93e3709a91a919786b244ad4f9554c57e410971dc9e1f93e478935f92c6392f2866dd3c9f2fd3199b062fd2627cd649c5a917350ea6a9c48d26519489525f1aa8a91ea194793846a2c451866a549a427eded5926459a25a8d687)) (br 142 (br 62 (k 5 9 0x12715931cd423e42439470b147190d28c9c4224998aa341a62a42932a9) (k 7 15 0x13549c6aa6a5ac2c9ac64569428d1c4222ac9599a92647858429aa478c89336ce24d58d45485468c4ae25ec548524d52871b2938e246a3249c6b24cbb439524b09144ad22248dac88a89a5a97a28a44b20ea87454b56c9355d4d58c9152d5325497c5a4ea1d46d6a8d5564993650a5662a10b0b2d2710d91862a42a350e549a41b50a4b66a8a96a18c996a8a7508449c4a7464539670b10a8d4395273)) (k 6 11 0x11b3516a90d0d511c49a90a5ac2c5a9a2458d516b1155497cb45acd52245d0b4652116a872f8d55552d4d445a1cd20ae998c7112665fc5d1942ce617d2f16243a3cfb27))))))
(br 99
(br 133
(k 5 10 0x5189121d66adc75374ac21c9336e3a51afc9b8c95997f0908f43d669597f27)
(br 84
(k 5 10 0x64a4d6507d8aaca24cc91ed2a42c7449cd4419f6bd0835ea2484a6a939669d)
(br 140
(k 5 8 0xc326a6b083a1a6e3b88ed6d667b0875993e5789f4c97b2b08f1acbf5786156946db)
(br 56 (k 6 13 0x245bd1861d9a461922d92240faa6c4d2345e6a9392796a128ab244f946438ad27ca35462628e4e2b4a128d86bd044cd62693a12d5) (br 147 (k 6 15 0x7530c872269baf4478be358ee56d6617b234466e7b23a9aa8f2b0abcf54950c998e9aa64acaac949af9434e62e4c68efb0f6c591d324d54e5f663) (br 154 (br 35 (k 5 9 0x8ba269897a911f45991e5197ac3266ac97a64912af05b36e264197e63) (br 28 (k 5 7 0x16a915645fc753115b47b0c5a931648bdac9b255) (br 21 (k 5 9 0x13107d3493b590835095a4f92a4eb253908745cbd89a3a4ad86d9) (br 14 (k 5 7 0x1be8712b50d3c59a444896b3117e59a2e5aabc3b8beaa96644cc6c3) (k 7 15 0x8f3252b2fc56cbf2ce2e999be5a8fb1d06c9d4452f51e3596695b0c6a8755351721cbd27d922aa59b24d23c887535172f6b252c6b4acbd6cc4c6497b310c58d6adb0c24cd2af4781ad1761d2c5b13d1dd425693adb898db4197e6317e2d8a312a93275b630cb316e560f))))) (k 5 7 0x6dc75311b6ada2f094dc2849d2b5b6a5c4c488fa1431d44e12fb)))))))
(br 106
(br 147
(br 93
(k 5 8 0x5790e46612b329e770872beaa59946bf13a58946d727afb)
(br 125
(k 4 5 0xb354459c744dd636b92f3d)
(br 89 (br 88 (k 3 3 0x21c7d216d7) (br 78 (k 4 6 0x90a329ab5c7d272b6a3309) (br 48 (k 4 7 0x4e434acacacf51927a97c7535) (br 43 (k 3 5 0x8b42c278ee37a5e6b) (br 38 (k 3 4 0x1431d594aca273d) (br 33 (k 4 6 0x4bc99a2ea123c9f21699) (k 7 15 0x9dd74970bd4ee66ae96a6893b4be124c9ac4eede47d1c90aca9ea6b0b06b51d2a4f92e11d0b4c86caca3a2a8d28986b43955596122510e3d8d785a56345174cd0b9d8bc265173463a346da8995d848d239))))))) (k 6 8 0x89a5635962af27c358f6116752673b265ae85a8c398424d78b4591d59535ce8909ac4b2ba218d68b42dae2662193b35a2eaabf))))
(br 132 (k 6 13 0x4852f14d2f64697a276d02b87b3b2774d5d5559093f4ee3a9cd0c47435cb390d3686b2a2a7109caeaa3277575a451d5760e7721a691db6aca48d3b5662b192b217eb327e5fa8e9abaadab2abb0b) (br 137 (br 140 (k 5 7 0x14d5656d0d7a3c5445a2eaccd44993551a2a7d266b4ac71d) (br 161 (k 5 15 0x4451d4e5974f517264d16d86b41abcdf15e49b5c57a8c389a2b3) (k 7 13 0x12f45437c616047d45e7264ab21423e9666ba2f393245a97b592acd42d5334f6b227aaa99321455112b244cd51b5f057526af29e97a8c9096a51afe6a4445f8d24499335af98c2e64e9275922ac92266a71))) (br 107 (k 7 13 0x99c745dc5c99a1e888a11f4c990a3a2ee2e5a88ba43390fa8bb248ba228ed24ab3524216b595e4c99a921a19c422c7d9a82f4a7331465e976fb1847d2645ecd646123358ba3437a1e2ccb55f8b1275760b590d3d5f43d114bc2c499464e93e3087d475161f6f25655f4ec9d8c33d1599d97b3547666475326047d4762f19) (k 7 15 0x25ebb03a8c2636d8e64990624cf645a3c39cac2c91e45eaabf2d61f576a5c1ca6ae2438a2649121b6af2eca31666d93e5d912649c68610e5ed6457a2ec95266a10eb337cbb122bf858a30952f666249464cabc5791e4b9326d9467d8cc744646342d0e17e5de25691a4994891d5b430a325512e4acbf9a857a198c456b22c632349927108fa39079991737c5e1c8861f559268bf2b8b320cbf5da355f3b)))))
(br 78
(br 132
(k 5 8 0x115090a34a9aa92b4d18590afab6895969434b6aa2a62ac9)
(br 107 (br 76 (k 2 3 0x85554b5) (br 100 (br 138 (k 4 5 0x51d0745c2a6768bdf537) (br 150 (k 1 1 0xa9) (br 140 (k 3 4 0x2773553485) (k 5 15 0x20ea1ab29191a8594387a26938a78bcd41566a3eab2952148b95990d5490a1e89a2e5491b4d)))) (br 88 (k 5 10 0x5644ecde43cfa618c3248c3becd48591a8c9d4858e254a54b5) (k 6 15 0x55c4859365193a875b8849464b8a348a3651916539288d9464321d4511686ca3275066da2328d488fa0c3392a549364a49d4d33515d30c459a90b59)))) (k 8 13 0x8c9524693288accdb11e2d4a9aa91159afc3e90ea314e9582a9a51e1b645a3d62225398992b2cec623c492cc838be9591753b26b208b47966b10be568fa53b249ac44998c8838be7da841b54658a3cd12cd1a0d335234e2c308f5f9463e88d2656636453b2464c64479668cac4990588d28f2ce6aaaa34469c5864d48ca8646a16b1265233b034b0c4be929c952b19a848987352151a4c9794b55528c519223eaecb308b1ad3747a5659b0e2230d9327)))
(br 155
(br 50
(br 97 (k 5 10 0x6b8c9365591a95737d11a98d934cd468d4429d1eaf91134539579bf1926a9ca2327) (k 7 15 0xaf35ca70bd4d471234c95795a54846afc471c4a937caf2b4894f864c2ca953a2c848c9063154d61d9f64f23293eec8ace4d157893a869a93c3508f45a969dd4ca6ce5ae116c911a54a650b5fa8c2b5223e90e0fb4fa86b11ecbd6b89ca76a6c652f2a54324248cd55e35c4aa2a9a9f6af51b6c35c955e8d28a9279a88758992bb))
(br 71
(br 136 (k 5 12 0x22719055457023ea345994f635648ca86d726aaca32c326b312630b1a2aaa6b27) (k 7 15 0x165465312d555152aa88ce55555948546d348ca2e30cafa3919113272a50b918489af1950ca949cde28635abc95264a128d0b2a5b6bd12d4a927b296a262a94662ab108c9b2750ea6ca4531c489893c7d686e2ac91936531564720e48a1223e9d4a214e45af2753647d525592a4d20631d5866b2cc9316c3e95761a2edb0b5318e254a2d0b49d620716d8f6c31b31737d1b35))
(br 36
(k 7 15 0x13264c65314851110b2a455a697b75111565094acf4a6898a56232d11aa1a4e54d544c55e93987651861de9e28d1150d596b8a389a4e1af4f98cd48995198a13151315666a4264e85ad44669a88b4a1e854d36ea5d6ba12a22c465a50d5149ca9aa87d564914c527b28a8b24b1595118a9271c56a15e571be6b18698a9e6a13e37a7e9da6284acc9fa9ca336e1673)
(br 29
(k 7 14 0x1133e8d2c09194d6b25a8db9da62af49c5aa9a3a92342d922cca35ec242bcbf51919a1b5c28e6a37e3293b0c5f8af2fc86232b32bca32fcd64d551465432a52622b1148e664d495917191aea953a1673)
(br 22
(k 7 14 0xb13251109e68aa74d1925ecb454c3513d2a36cb3284952add49da6261a4e22d94548bf2cca329c9e30cdfa98a929c251d4d33505d36d7ab29924c66a88c5493a16b50bd176b25888ce5592888752f53dba95d0e22a95375a6888a54351165a5753d4b45e8d445b289f28c7d29cc337c6b95e9393c619bf530aa229a66a325514646ba6335263118a818c553a8a25eaa73542d6a73)
(br 15
(br 57 (br 133 (k 2 2 0x35d27) (k 6 15 0x4d7031314e690fb1ad5e5994e7d13589d649a9465f9b6604b557919ac8d23e94f3b2a2a1cc46d946bda967da86d70a724caa46a32c30bd54a864ee3309276a18f64edf727)) (k 6 13 0x126538ce1f946a1b5c485194552357ceca797e3bcc4579ae5197f1308da691950d0b6490b5ec24579ae5dc9c28c990e63231a4ec3))
(br 8
(k 7 13 0x5528657cec2ac4c9a8ab2730c53dae61a26939f44ed1349d624ca4429c7d1c4fba78a942d7f310755569a5f51564c24ba891a567ab2aaa324d99ad6464a325491942c8d2a41d66a58a9a889570246451d3d3b44cc318651c9cfa2c4bd16a9948842f0b3d5d56524f5516335ac95922ac98487d8be3e94f4f0db9a95293afe6273)
(br 1
(br 43
(br 204 (k 5 8 0x4acf57559464d5464aca88c54b51862f66289a4f35) (k 7 15 0x88a72a1b5cc30b16d9437dc4c85a87312868c8b585c25272224651148585554accf52a2548ab28c92c5118a9132433149e6a42d6b7d13117a64c24914aa4e223554d4aa2bcbf29d0a4bd394462a5a84688b1542d2722258aea9a954ac8aa54e6248a54b5bef44465215553d4b52abaaca2f4c92366a11aaf2eca7429098a9272656b61))
(br 190 (k 5 11 0x15d15d1b4823e94342e6248a544527aae85baa90b9a9545e9324bd9258a231526a58932b5) (br 204 (k 5 7 0x4e50745d2f42c8aa6293c44858db42d422bd2745aa335) (br 218 (br 90 (k 0 0 0x0) (br 154 (k 3 4 0x85a855115e9388a8b) (br 138 (k 0 0 0x0) (k 6 15 0x1274250b856f46d30ab8d752d6942c4bd1f69a4f4bb7526293d9454a4f55192888d4546aa9694d4b70a49cafb2914baaba2f6aa55)))) (k 4 6 0x564b2aab4d2aab2b2442e773512351)))))
(br 57 (k 8 14 0xbd2732353415632a1a6293c4446a12a1cbc544f6359176d8aca446d484d945a57351436ba4e98c2c88aea2567ac28a950d27aaaca2a5198a8a33647d1a4a4a44a4af39529f319a8a497a1cb126ccd56a4c53b49d0985df4a1a4624e95164d18895f30d1725b4d37d0750e6a2b298a2735425439790949d4385835cfa2fe6248a54a6a729e9394f6ca49eaaba9d4c291149eaa49e6a5525e9ca23152d6fbd1232425134ed52a8a865955f5652b54e4e1ec931ac8b2ded592635b6d2b9a8d753d3b13f59c9e17612caac9922a54397a226047d2455916651c4caf49d310a76ba629393d539a888c9d094c61799) (br 204 (k 6 9 0x5952745d0b11b5922ab1232b2a2ac927a98a4f11186565436b8a322cdb89949365532a66255e4f35) (br 176 (k 6 12 0x13515122d5b6baaa7dd3caf9234655f3b126255b62bdae5197f1315e379beafaa2c326a89a17272e296ab25569a4b59309) (k 7 15 0x232a73ec4d6229ca86d70d79aa32c30f62d9167d9436d8af6b9865197f1314f2fe6a85a87312868c92d85c24a1c9c48eba12b4dba8959e891c295db28a950d27aa8bd325118a8c335c6cc4c6ca433149e6a1b33542d6b7d2329a8a72229cb5cfba7919619192a6264d50b50e62235151d4c92f6125aa4e22355614444aa4529a9ea556517a48a4f3520e9ca23152d6fbd1))))))))))))
(br 149
(k 0 0 0x0)
(br 169
(br 50
(k 6 13 0x4690ea32fc5b212a737cfb1465fb6c889328b1624b9325347121d465a94ec307db5d3b4252730e6635cc32fcd6464a953827916a727cdf13edb28d27859ccbb)
(br 43
(k 6 13 0x8f6ba8c23dae24cc984a9c0b11a4bd2a8c688a3e6a07d2556228c975ea224ca3c47a9e324ee4ec32fcbb)
(br 36
(br 93 (k 0 0 0x0) (br 57 (k 5 10 0xc327cbf08b6b8532fd676d9867dccc519865f9ac54a9c2d612939352d5af0b) (br 97 (k 5 15 0xc4872bc9b2ac97a888d2238e335235272224cc64a7) (k 4 5 0x35ca7116bf11a5ea8c28dae89a12db))))
(br 29
(k 6 13 0x867d92e45b0c8336cdf24c6b8db16d2635d0935a8c6b986a72fc2768f1ad073ed866f8fb22cbd35cc35394f4fc3f5197e73)
(br 22 (k 7 13 0x254b56b9429f37c64a7689962939465a952bf1196ba768a91984a9c539f6c329a36a5a53511564bdba8992c48d2f445b28390845395a6914e44af461a35119a85e9624c94e8cb0d098a8bd4448aac4995aa3cbb) (br 15 (k 6 12 0xa310723d167d89f2fdb6264b556d3b36c8b51b5c519be22d4f090359b655478484d68f4685891a8886b5e9328f2b4a78cb0c61c9cbb) (br 8 (k 7 15 0x11961a4e25ca3655ae550b52fdae8998656cc453a0e689f436d7aacc246b93e1547d13479588b13a9329117e284a92ceb12d485a96459f6a722e5496abf16aa36ba7628c6b898c95648c952519b6bd8493b9386b35cfb29d27619ccbb) (br 57 (br 97 (k 3 5 0x1ad730d6d729cfb) (br 147 (k 4 7 0x1ac9728d7b2af0b50d3b) (k 6 15 0x29c772fc29e167d9162c4a96d93f4983791ebfa0ea1c852d4652e45ca92d57e2966b36d46d74ec2a53e5a9466f9192a47da654f092de518d713))) (br 204 (k 6 11 0x25d064592651b5c57d1a2f55f9a86b8cb0c1d55f9aa2eb88c336d7a889331318645a172713d4557b09) (k 7 15 0x85ad66d9164988b51b5c1a531359f6c312645ade4d4d6a3c4d270695c57aac9330915a17e4aa0c9722c93116a32d5ae2fca38986ccd4219164b9325694f196188b42e4e84df4ad8d6539f62b31948d176b896cd4db9d98324d47898992f4c3938619b6bd2661361))))))))))
(br 190
(k 8 15 0x485114f51d16288ab250eba15298a65591a63b756144267a0d68d10936aea758ed945451a93949a19535516d4c551469528cc54242bd4464e38a16b516d0e5312451d44469235b283893e0551444b124f75a488b0fb134ec46962d7149c0aeb1d8c834aea6154cd45c4910e4569223e952699aacaac9394245793e569a45693e6bb64a72a57a1392a96ac0aeb35565652728ca92b8d744e63254c554d589195353215561535634aa8aa348a9d48a922992d63b61)
(br 197
(br 176 (br 154 (k 6 11 0x4cd5b2664b1665b17a2452744d624fa2c4697e4b94654ab6db1865a95d4cd5748d27459ac3667645a9c9325a87a4f0b) (br 147 (k 2 3 0x91c74b1) (k 6 15 0x464625b95a4792a5191cae242479464a31d1555d5158e9a55910b5995e539525aa644bd1737a16aca4628d0b6daf44aaca5aa2ab1))) (k 6 12 0x48c8b3ec43a8cdf2fc37acc36c2b22e6ac31a25a9be4594616b1348d07619ac2648d5f9f611ad72f546579be3ed4359845cd587331b628d7e599af0b06b11c8b9a9f622d52a7))
(br 204
(br 176 (k 6 12 0x16d45d1d4243e91a2d5194263a515949a9351caca28e248edc5593425466a4bd35c49654253928909b889ce4c8b59eb2bd23a5aa2a9ca64122db16d0f42c2d5228b9a94f49eca1599ac555d486e2b1) (br 136 (k 4 6 0x50ca49b33526a4766691c65271af0b) (k 7 15 0x4f53152712d0ae25554928c7428cb327ca92558d454858ea34255152d63a9927a93a476524e85d64b2ac46197a5b53147472b8ab2228db232939b2bd2888ca1edb1b79316d0b22d62484d9545155751b35)))
(br 211
(br 176 (k 7 15 0x42c6d927650515c469266d6455752d6462ea75234a9215156dc74b288b8ea2b592428ea324cd2fc292f4f6cb4d28643d5122daeac8a31cc6922cdb2cc7b27cbf9469eaf48d9d9931b70f266adced511b68b898bf226b393897d25195663b35) (br 136 (k 5 10 0x28d0b52c468e62c5468597e4fb6cfb24e85a2cc3) (br 109 (k 5 15 0x10ed729e2d34f56e268baf635a66afa8697abc4cafc85a869f11ac3) (k 6 12 0x2352746435a163d85e9ed0b59917351078e962b8ab2a6a2e9792f45f1e22e6a6f26a18775215353ee9a97a0f23))))
(br 218
(br 183 (k 7 15 0x41d134654328c5791359cd729d864f86f28f1359d667b22653b2eb3e6c5b143598a7cd55f61d2c2a6d62c66a2a4de88a2c8b927ac9134568e16327535512a64688bec133334846d0c691578af35c875188d2b23caf3356184ca447321d3edb29ebf9bea19275f94649d670b) (k 6 15 0x535651195ed648c95285a642652a155756e571212cab0adcb52691e499464ea25aa95462a49c995ac748ca4e85ac43da1ea887d2b251e4c5891b0f545b62c59b45a1735))
(br 225
(br 176 (k 7 15 0x13d10a254a926569466ea4ed49c28a9265095252d4ce2a5ac74a48a8a72dc8e48c945715e85ac753246d945a9655d63a8ad64b2a5aaeac4a7a2642d19c2861cb551b2d34b59b6858449ae7b66d6b23adb42cea5ed0b5acbe695bd645232d55d24f2d9d87b4ecdb42e1e246632a50b45839146a335) (br 50 (k 5 11 0xfb6d90645abc57b5cdf1b645afc2d46f5891a5ea8c4d533468e293b0c8c952a7) (k 8 15 0x264792224cb649aa2b190c2a91330908cd7455a6a5a5ea3a2c4992f4a9bab0a1aca72c45c63a4ca22589d4475112f4da06aba968d445b28b6abe8d162a94662a2ba6c942a8a3462692bc9b28c9d45794650c44bd9a92742c5ecd56a2d098d351d6d855888751a4992c511566ea2bc871325889a5697a911f4c315e61916ca2b46d916af116a31ae8b9be9f2ce6a26b5741cb3cbd118a883967351674342d6a49)))
(br 176 (br 88 (k 6 13 0xaa43c8b3e90e48d3d8129b6326a45d64694556052d5766a246ca5acec1f51737d0f1228b9aa2a5ac4c1b69d9166311c71276559a9f646b0c35d799a86bcd6b327) (br 76 (k 4 9 0x1655c559474acdd5551528cc548e9d4b5) (br 94 (k 7 15 0x10b29b4711a6f48d712ca072759ac656923359212acce4116af27c8d30cd6268ae6907d5192e5a95a4f9aed912a5a8fa428d2a716a5692e5390e61a24a90d4aa29d8bc57233335a428a44389ad5e549094e546db) (k 7 15 0x12685455352328eb0623a39dc80e5228e8fb35d090b52535349195e50926a69ca9152babc96a1572b35c48391447d30a9a8f28ca931db2949149448f26caf335b896555444f2a36702b6cd69a7510b590c4c76aa3282ac752a4254951d338a842a7b1d4e527b291dac9213644ef7b391b2c0e942ad446ca335d0f659c566a8d)))) (br 50 (k 6 13 0xaad7424872441b521245b64194d44516af37c4f9b6858b645afc0a96da167d3ecb51bd6235d132bd1a5ea8c3d9f645a12a71b22a88e3651a38a4ec3) (br 36 (k 7 14 0x36cb15642ac443431d3a8d24c96242e22acdd423742349325ea22acd5429e125a58d28d5e264b1134bd2b52229cfa618af30c8a52509566ab6516d5451a54a3315111938e285ad40c2a95255936477a78a9564d9449592a4d95267a287793655a4748ea35118c91757e0f35) (k 7 15 0x6c952bd0918ca12750ea5aa64548f28c895acac48c9b31108d1569a9697a8e911264bdba9111325897a88a570a29cb11718e9322b622589d445b286da926ca327510e61c4451226a1a1e50a42d29b2aeaa28d0ad6c95244af66a264b126299a4656e6a4d6335722e96a67072cf2f4462a2232742c3a889615075ecd56a2d)))))))))))))))))
(br 94
(br 104
(br 138
(k 6 13 0x274ad2d441cb33ee12578ab1ce266b9094b63a6aadc6caf296a727111296d4449579546769b9255593a2ee42ced4f42513a99aa2644ea949cc244c93a91a69094dd5327484b564719)
(br 106
(k 7 13 0x13d4e48599e994a42ac6494a336d2323099f632325bd644647120c955793a43d3f2bc8725d662bd6ed72b6488ab1ae869ba567d82ecf4956b8b335e4b272be9090b45e864a5215b9398c85be7db55cc97928b750d27aec248cab233e9aaec4c448b7ac93216f29113591645ba17095a9591a5095450b26722424a25b551426331d)
(br 142
(k 7 15 0x2cca712a3a94a5656a16ca524437b649ea9759aa93b4cdb96363296a3c9f87e4f54d2772514a5bd0d1e730b736e4a20ea392cb75a834adc7152aac23411e5bcf7424f4b7c4ae2b54b6123488916e9296469ac848d592dcaa2748722d54954b53213d51d095ad65576124a4f4699bc5668669d1c4a946b75a8a392734cdebba977529799576aa8c8b716b4736e5b29)
(br 146 (br 147 (k 4 6 0x137acced0b4bc97a1771) (k 7 15 0x11935a727142c42a5ab72762ad292ce165babc2ceda566a24ed298c86b2b5a6c310b27691c64d30ae99a17371a75b6751e19e8f2dc59464d38384ed0bb3b3b19538c35ecab11e55c650b34c9d8a585a9cd625e85aac9d0b747a7e97d4d294dc5ba9e865fc5f4fcaf4bd67090699b70b48d1747846d65714e92136e6e5653d254b736e52d7)) (br 166 (k 6 11 0x3ea1248d957509d84ad24486991b0944c7d94932955549d8ad58cd7858e25ba941f485b2969baaaa605092352a42c712337d2754b3d) (br 170 (k 5 12 0xa9ac29b93a996846914abee25711372ae4e87a33594a48c86958cc349d6d94ae32d) (br 174 (k 5 8 0x94a72a1d95855d4aca26b513960491b29294a96b2d) (br 178 (k 6 11 0x12745d854bd231ae7da72a1a5f5311f61272b0a5f37212acad214a33291092bd6a52d4aab2a62e3094e499b089135c83a5e3f49cad30e529b8af30c9155871272ab4dd4b2d) (br 150 (k 5 15 0x17113757d5342d751c8d238ae25bb2aa52149524e89883ed484dd56a2c2236d3092452b29) (k 6 10 0xbeb6a14a94486129cb2a6856948c91ed6b2b526e97a4f851096856b752c37109792497ed6124e70a0b75f612b5baa3329))))))))))
(br 107
(br 106
(br 69 (k 6 10 0x4ec4cdb2123e9748709d33e4227cb313e264a8af2245f264a16dd1c2253e14d071bd5e5d9666b1424a8b725512234b783d7434a4e51e163e91a97) (br 109 (k 6 9 0x46a24951c4398f6a110b1552e39ac44d5624688d4ea3c1f4994791a488e211b3343c914aabc4e95eb7) (br 93 (k 5 11 0x37872418af4892e4ec845d12e951191c506598891bc554bac4378ba87) (k 7 15 0x5541a8e2352f3b15f2352e6795e5b8af254b74790f0b0cf25d0b2dd065b0b62b99e8598c4f95e42d2e23293a7c4fd7c4aabd666b0563389ea799e5791e25caf2ccb78588942e96730434f96e578871f48d284af0de99255664b9ec464834f92e44d6efb))))
(br 148
(br 146
(k 6 12 0x1b64d4b72096d425332d4cb6102946afa0a6d21b542287094ed232dd594756a87cf49a88bcb9b6af9a636d6f071575a67a6d96319)
(br 142 (k 5 10 0xa5a7c4868e5b9b6756143ad9450837a24735dd4baab0ab2a544494bb09579e8d3a1a0eb5) (br 150 (k 6 12 0x2ca2dd6a9a95f49eab6126aaa94783e24b2aab932aa9a8bb83dfc9095583dd42450fc2a334d14b42d6a43e6b391332d52e36e8f43) (br 166 (k 5 11 0xbead214dd48cd955505726690996e62b2c4995852aa956c5121374fd4784d5d0f4867ab0a3335) (br 170 (k 4 8 0x1391772136d4b2436d2c3594c53d) (br 174 (k 5 10 0x585594c5892424867a8c9214f6c33523365614b08b0a62b52867b752b66d9769dc1d39) (br 178 (k 5 11 0x2137d0a4a5ad4c9235192422c4751f4893ed6a148b5b496146a333d) (br 182 (k 5 8 0xadb6a85a76b51612c56afb6145d5216195b42d6a49d432366627f3d41d3950e122b6acc1ef335) (k 6 15 0x10f0eb690a42de123ea62ac98642e2eda8b730df6b56145d5120b35ab4abec255930d179eb0a8c9531769dd655b8385add5594f521b08ac9224696b6156e7335)))))))))
(br 155
(br 138 (k 5 11 0x1172269ecd4a796e489b299d357515b2ecdb9aacaa6abe20cdb57e77570c99da2f2524739) (k 7 15 0x55565564aaab2b8acb61216a3b12b8dd485d5c6c96a2a77790921465632168c97eae4250b44d19a1cd42fa268caa66545eefacfad26c8bf1744d3348cfb9ed348c935b08db2c5134ce9a9ccb4324d985a2e42cb795eafced2724759424359b2618746c986538bec2276aca1361298d94e5095667a5649ac849dac4db8c94d4b4aca7a4d56230e966ddf69f25))
(br 78
(br 169
(k 7 13 0x48d1349c50d079ac84162656166b39121144c9565132c66a4d54b192322dd6b2268cc1d439ad5484a164853387a268b864cd6334d2125fd8f57d3fb088f5bc9fcb8710769e2d48d2867a4d53d277592c63225c8327cb783c944256d246c232539a78c94e51248e7a4d6332d)
(br 190
(br 138 (k 5 7 0x1624ad3c54a133d21264ab29d9338bc1cac99319) (br 150 (k 4 11 0x25c27d1a699525b8b28f1525ba9cb31c495) (br 146 (k 5 9 0x15d424848836150c42d0e6d9624ad3c5b8524e51a50cf45bc1c4396319) (k 7 15 0x2473d5c5791236127aa1d455927ab0ab30914a48d276766b3913548da19ec8491852cf64e90db43266aacc6432a995c469564deb0a9636493b24c4ce5199ad54424ca24519aa92b5d2129ca262aa4acf642566334d))))
(br 197
(br 183 (k 6 15 0x41d27379279fabe20e1e2dd19479974fcd492dc499a7a9fd649093b8ca274d16e2546b4f92727ae637a7e29cc3a78a92dd128ca0f1d0ce29d1e83c5c47a1f0b) (k 5 12 0x14b534aba978f11f7f0bb3ee668ba969da5a93a874f0d65da161fa9e4fd7c4666a9da473f))
(br 204 (k 6 12 0x4750f44c8ed0d09485190b743d979ac1c5660f3d45464932576b2b8c94ac884d664a8a8b7a9e9eb3b595b49e871b69566a42420912992a444b25198e92361) (br 211 (k 7 15 0x20c8b30ca71a65396e8f11759d1f7f29a3ee9ed79075371ebfa7c5b9929aa7685d7c53a4e55d352774f52d4349d0745cde85abe11ac334d0b2dd1e2d48d05639a0cd33ec44a2d3e4d54d455254b61f6f) (br 218 (br 183 (br 133 (k 2 3 0x12749535) (br 139 (k 4 8 0x2c6b0cd52557d274cd3f) (k 6 15 0x99625834646c961c4a3258cd4c923a93b0a9fa2a9ea4b7129693a6a9fa1f5f24e9ea7f5927e53d7f9ad343ed1e2396e41966538a70f85eaf92727a9e9f94b3ed3f47))) (k 6 12 0x12752d5724ebd96a9195741d3f8f127c7ebc93a4a9aa5b7f15951d4d41d15999599aa8649e5b4f27a92a4ea1a5a9aa9e49d254b5354fd7c96a6b3f)) (br 225 (k 6 11 0x1352b33d26a9ed0c484b1a7a7a476332528e5996e5dc1c2ed235cd5f4666a5667a235198a893cd65a12764ab284a55854953d4663b61) (k 8 15 0x2ec8b1c48332a3da9c3d92a4642b235866994e49d6e8f14e234972a4d31b64aadd0b29d1e2fdfc5992e5d9925b8259b6c334c399b64aadd1ea7d7c419161bda621617a32b320c8b3ece60d64794e8b216b30fa7c6d97629cbb2dcae3ed4b36ce73f14e23a8aa243590e58c64909951716f0737abe2a49691a2a9a6c32dd1e49c459a68f5d449cf6464577f64c96a4e99961464576b2dc9e91949e6a8ad5c2263a8c9479ea6b4310e4a9622cc7b35c953e2d496e3493b65339f9355554d455254b61f6f))))))))
(br 169
(br 50
(k 7 15 0x2d5852c24fe72a19434e57927b612c35147cd49190f44d279add42873541e428793189a4e159aba0f35296336d1074e6428c9234650f49d439ad9448ecaac96144d3950c34ab258a3e6b5d1395ac90c1d432ee6a8bd54a1a7691a1e89a328b9234651345ce74d097419f662c533ec951ad16699b614e6496f0b30c8b8868b52cfb36ce7250e6a6a322d6c2928b543e732d)
(br 43
(br 93 (k 0 0 0x0) (br 83 (k 2 3 0x8b1ccc3) (br 97 (k 3 7 0x4a9325896a69a3c87) (k 4 15 0x72388aaa52a4823392a27962359b68f34c87))))
(br 36 (k 5 12 0xd64aa2c4d445254b54b49aa2f25459ccfb26a4667696b0c5bb6cbb) (br 29 (k 6 14 0xb726624a4136e9e53e5a4850b43d2d44c9cc8d179e9252955527b4d097534c39d8e62c616459a66dcd487a672d8c8b745e0e8f) (br 22 (k 6 10 0x22cdb47d3c1d2b31941c3594b5396e699866d9773527ea79394d495449358ccb44588d359866d9a61b43758d21364e73d) (br 15 (k 5 11 0x1ac298ce5b8389ac29e6a96c4c9547a2c9ebec35a86d31330dd2e5bb6cbb) (br 8 (k 6 11 0x13553450c29a3e4a0ed3d732baac86d2155d9a95d5453f4e69b19116699b70708d4f9524a8fa509865b88742cdb14a6b2c425ca18c9622c9d51f3d29e0e854a3ca58c88f2567b2d) (br 150 (k 4 5 0x23cdac649cae33d224afa9e9fa4f61) (k 7 15 0x43d132fa50c84b294b1921641d3144c954588c94a8b35893c2c93a268b52ce61ada622c6b618a52ddb65dcd4b186dd8467c1d432ee6b5515d8c95527239df421642a8a73199eac34d08329cb7859864fd1745a967d9b61ac3392f0b2167352c8bbec20d8b3ec6b41e42a592a8b0d6d336d1f25)))))))))
(br 190 (k 6 14 0x12a30d626dd3c89a2abaad684ab292a9a424a99a92549e2f3d26aa6a5a4d68692c65070b55767691a2ea5a6659525555756348bad67a49519a6875615752d4959692d45e2a365192a66b61) (br 197 (k 6 11 0x4ed271873323287a4f3542c9ea3a9694f99d344f9163990b359a661c946d8e669d0ca1a2f070ae538b78586fad86f3593549d192a4b7458b17d9a629d862bcc3264a92ddb761) (br 204 (k 7 13 0x224aaab6a1cd5854650723aa3a6aaca86bfaea8b85a8ad9758e0f3d4544d69e45e7a83a33252b24850b49c3a96f239aaba49d214e491aa8db2c63213e8924f09264b4aa5198e9592657192919232a8cd5254e62b61) (br 211 (k 6 12 0x2b33d4d50b169a791dc2861a85699e9354b6334d0a54d69e9ea332513542d062bdb669d0d0709a96eacc84d91625ba45065646cc4c952166b458971ada625c9929d8612e46abc9930ca92ddb761) (br 218 (k 6 14 0x232a7a671d49cb2abf432631523b2d12d4c68687a674d494898d6a59162bdb73526aafa4a98a6693c5c93a5a2de4b0b216918b58ea32928b4cf5194964e49e8653523969195e5593666b61) (br 225 (k 6 13 0x4650b51c6dab2a3cf4a7a32adcd456e6a6527a4666b431095a69e9ea33251b7071275a67aa891d565a559642aea728c91d5c64a4662a36cb742d239689f30cb725cdb2bcb12a66b61) (k 8 15 0x2a5091b284cf46c9522f133aba4aa19b31941c8c915565479e93d53d1956e6a4653d4d6864d46ccf46cc664a4c5594cd254d517838b4699b622cdb9e92550f2e495435a59329f4d299354b543449154963230cdb83924b2ab256d439aaaa8b9178393353d0b43d2126aa8c669a2c67dd350796909464d9929943584ba9c4a90b39a7c5892a35922af1212090e588aea92dd06564fb52c29e8e466ba4b9b31316a5b8ae6c8b75393244d2e4f23285a6a379ac6c9329545843a269f254a925c6b69858a549929d860c63887ab49224b91aaf30c992a4578b64892a4caddb761))))))))))))
(br 83
(br 103
(br 148 (k 5 9 0x494fb1468c95285c749acc450e96959197dc4d0925a4ae6a4d552c3) (k 6 15 0x53d079d8f645a57350a35fd1358676618f64ed164b5f695c644194652d0c51916a942c8ca16216835cd0752e120e66b52e267d839c65352a58623c85a951753))
(br 88
(k 0 0 0x0)
(br 97 (k 5 9 0x4744b88f1ed2a5284ad551335095294891f69e4f6fe87a3b19) (br 100 (br 142 (k 4 8 0x23254a1ca512f4fcfa4fa264395f29) (br 78 (k 4 6 0x12a899cc9aa128c952870aaa5) (br 148 (k 3 5 0x1134244fa2657cd525) (br 50 (k 4 6 0x10944cca87b28c839acdd61) (br 176 (k 3 4 0x24b094d513) (k 6 15 0x2174f14689c6489097cd5254b54d5a612426c6ac851abe7653d072b4af9890b52897a0f355554d0b52d89cdc4652b3995e49)))))) (k 6 12 0x834644ee42b717d9a87317523484a35b8c4cf49e947358cc245b84a94b7d1442a94ab59a9358c8b0a1e9ca5f35aa8b7ae9354662b1308b28d1e50cb7464e61cc87295571d)))))
(br 89
(k 8 15 0x4d632484a35b9354fe17092b29a8731a4879ec9c8ca2e9aa5e879352d5198ac4c4c91942c272dd564ec7447855a6e47a1e4e1ac55a1c7d8e85a93215d168f1328ba7d0f8981cd3e2fca4ab15c51cb78990e0ded94aa3e12d32bc4951d9385a9c4559a90f8cb0c908d65192a474465298e92c27e4b8ed644792f23e3a6f2568c9750e48d3526a8ea1e7603f1ec4592cb739a3d0f2529ca324ca7c3e89f28cba25a1e261c4379f49a89acf51993e049191993e549ca336d2424392b630e2939275d8d7591328cc7446a4e8c8d64e5199ac4d5e0d2ad28d94a3a9ca2a92d842366aa196e69c1c1ac37a1c954691321d6a8908717e7e4fede4f93f65c8f17c9f3983e9d4bb57c6612d50ad186129a95e89aaaa69099288ea6b2910f0944c691324babcae46457a24496532b2b2a6a2684a4a224618ed84e6c9)
(br 125
(k 7 13 0x84dd4c361525294b525263b3cc90c328d8e4e88ca55252d65255c74465256399f1524e1131d4951548b5436cc9949b24648d33ca93652747852a2a92c6471095616528ba3a92c9c57986a9638c730d56ad)
(br 74
(br 86 (k 5 13 0x9f35acf131319488e6510689b1c0913791a3290a391d4b18c875248b1849b28f) (br 131 (k 5 7 0x23c9d13a4188b47b4cc911d4965226529a9b3cd5) (k 7 15 0x42487244a5041b1e3a9894a61cac3599e298ca95895b0c6ac75278c892b0d274c6f214a61c64459aa6d95c751c9191d6d222ac34749230c919493230cd384a3c9e9b61a68f43c9f33e9aaba5e19f4d4be2a3249d2aa8cca63a245ab13)))
(br 71
(br 80 (br 106 (k 4 6 0x6d94689a4e910a65a93249cde87) (br 103 (k 6 12 0x18e95acead93183b0d0906d0e49125cd6258f641c4c38a1645a94a5a56858619ad0b488965a89142da63d9528704b41c8b618ad41c2942c8b4884b42d0ea3) (br 109 (k 7 15 0x6f0c728e128b89ca334f56c5192f0725eabcdd86224524cc6b25c7337917351131599a8df07465862747344d0e1547548d54389565ba944a6aa464752ae6a52c7418f4f4dd862f8e6274732ad0e8e94b25) (k 6 11 0x12b5ad866b52c0912a8ca6f1d4691ccd6a342c1ce2648893a562d68e1cb0c61a267324409d8648c8cd61865aa133548d0ed3)))) (br 105 (k 4 7 0x37b0c9106d22c6b61922db1223e9b713) (br 103 (k 5 10 0x21d2f27695c4c6f08d0ac6f9d891295132d88ed3e16a31ac7b24e8c91ac3) (k 6 15 0x1ac318aa859d48911a0c39a8de429d41c916918c88aa467244e524a49a54848c648d44833916c350c9142d62db0a31ecdb639164f8a522d56d9))))
(br 80 (br 131 (br 106 (k 1 1 0xb7) (br 85 (k 3 5 0x3396e5f4bc9f) (br 78 (k 3 7 0x519765b92e41b6cc9) (k 6 15 0x7d21c6da453b12ec321f319a88a3a96a424914c64a1d4b58e93b4c4c3095250ab3d474b516ca433d8609727e6b29614b5848879294a65)))) (br 137 (k 6 11 0x2dc8b30c970872ad8e21d4631d534bd3c43dbc4b9865b8bf2f0994cc8b41c3c1cd376998e359569f0419ac41a5f2b638a332883a98a327daacf) (br 149 (k 5 12 0x3550e836393a558b594c7448c9ca519ec31318a9aa5d) (k 6 15 0x454129465b6649a735a18d34de4a22e8cab6c74dcaa156c734e2b0919e4de4a31e6b2735425edb63956224916ac74a5)))) (k 7 12 0xd6b1a629389790e7b16e866db1c42531474db63ca46daac20cc363a6e55cac2949f34cc312241a8d8e28698cd485616521ac8327d571326a928af27c4693e6d9a664ca44b93f53328a534cc327d5707)))))))))
(br 106
(br 107
(br 142
(br 138 (k 5 11 0x49a14a527592be9425a8a131cd49ea7e9aa76b7) (br 171 (k 7 14 0x1491765188b4f8a4a8f835d53d484aa4d53d242551cc9cb58f6cd913bd9767d93524a84acc9da7cd12a8b4a13851b452a12d14d4731912e6d9265d95f5986f53c8f0b099a429723c8cafd422fd3f33d4626a8b1ed7b26b3b4f93557cfb50d0b5a9766319e2557e4e849485425a885da4acc9d662cd7671044a2d3e4796a464bf5085aa7c9985ebf5194a3ec8b28d3a2fc8f49976b7) (k 8 14 0x2333b4d52944d232769ea6b4749d3f1516055d9995d126d21e4a52654610ac68ab6141e4228d6a0b7690cf938a54d6325ba8c9aa0eba8bb33e87211167d96e85ad49e5a44ca128bc84a316ea1ad428d125c92a1e54a4c8e4479922e4fd5146527b491950d294fd275a4da18c9faa31913b2705e57add464d4b742c5267b275a92927b350b79da529ea6b612534d155ccaba49f26bba9b43909ec49ef616c529b6d2464b0a13272333513e57add46324891e4b913aa1176a516b50ebeb896b9da52a6834ae864d85259da521569a3999885a0e5ba2c4facc3264e9a96ea35adb49da4a999474fd33064d850951954b090a4ecf521121a3a7e9da7a391929eb1e4ee42632925f93b909c64e2a2a35ec36b32a4da436b322c9a3338c891a4f3d326a791f334ee1783)))
(br 158
(br 154 (br 92 (k 5 11 0xbaa43335ac3ed75172bb252d4508a28c8b55115d3e96a8d) (k 6 15 0x16d16aa7a66b9a4687a162bb3389a4e92d6499a2e4eccf45f025654f29eafcce2a90c6422d334943d28555ac9a455e9e998895aa2ea8d249087d1176d5656a5b55992a2f29)) (br 165 (k 5 11 0x4cd23a796651e770b13b42ccf53646afa265764b6d2468aa4a90d4543) (br 88 (k 6 11 0x519f4a512a4c87db48f44a9444a994bea422c9e41549d454b21f49dae92b91332c6b82acad214699aaf7563452da515a48a39f4a590c64b5) (br 176 (br 133 (k 4 4 0x644ba93b7d15e4b92b69) (k 6 15 0x8bab243e46a3ada28f3b5ac731ecfb2ec932a87221f2357d594ed1731c9d510b926712d09279489305aa32d49d68929a4929456e22e5815652a8d31228ab2a68d1494fb2d6524868e4854757676b7)) (br 198 (k 6 13 0x48448542284a5256d258d59be96b0b0d1256164ed4494a4a90adc32a5cd75691bc5ce154918899a1ea88a5b48b5a20fa2d2952a42a34468faac932274af2dca3689591f4b2264511747d2e64319) (k 7 15 0x5b2d4a6ae33343c87a541c88e3196e2ee4f212aab48b65a93749c93d5cb52af33455a22aa50ad3334642543cb518933456e20774c8f250a95a90a54c9f4691654c9421c8d2b8ae6425a5211f52a8503911c632dd27909272163196e5ab45712168c8c42854ad48fa348990e4695c573214290c99a428aaba5a890adc8bc9c5096b0b3322947d908511f6d2acc650a59))))))
(br 166
(br 70 (k 7 13 0x9fa736d54452e133516d4d6132913755d6752e530b43c57449ac93248e526493f50c5656d2457f3584a1f250fb52d6d50e529ca7621f339ac4c898bb294f6294db274bb48c5c16e720aaaba7f095854687b62292a1a4a9a9a309c6ad2346a31913b4cd17a4aba42450a2ca59bd171b6a59f66b15) (br 78 (k 6 12 0x3eb2451644892845ee929aabe9088b22e9baecfb239155b457192db4309f1d4a5aa8a2a897f1dd533ee32509c464887ca53b0fcee3ec8b5f91249632b714254e330b) (br 38 (k 6 15 0x68e245525e764ee2e1a290ce68e62d475be7e4ed0f45e4a55d535a4d19ba531929e8ba9692a6655daf54e6e56676a3c2c9ca16878b4b4652346328aa4ab726e43edb43) (br 30 (k 6 11 0x5893259c2c7146451e16a51352a8c928519318e226a55232631c6f6466be03eaf284a52ce16584651dd193456e53c51e5292a46867d) (br 22 (k 6 10 0x3f1ac67d1c256e6a7a3375233150a185abea1a6b5d28622e92a94992c4b385852994c99a8a52247d2ec2599eaf2c4b314a3ea66326d) (br 14 (k 6 12 0xaf2845511268adca79a27124a94adb430a250c2c26b7551a1eb497b4a569d69754564268c6413e630e4471566a4d56da189ca42b48e2a18562aa944cc26322c4932ce166d) (k 7 15 0x448b1244a5388ab352aa92adb4314a499764c893589670b0358ae5d8e2a51e4b121489328a526489aaab22729aa4aa522509b6c64499425d45763c50cd4aa23c9524caf324a1464c658450c64e219eaf284a52ce1618c31a1638a456da18599464ad8490dccd14656e7d)))))))
(br 138
(k 7 14 0x26a550d6b998c8c9c42aa7614475a3adc284719a9232a2accee3228f3b5ba74424c99a9374ed5fa4a4a0eab74eaa35d14b2c3332974f2d457d165bc25172744cc6f2d509b6acbad9aaa245ca5ab2c2cd491a729da2252ca19adb491a7448d39446dbada493b45d5f226b0cd53754525ae85fa26b0a728ccd6fa8d)
(br 146
(br 174 (k 7 14 0xaa5acd44a9325996b0b137324b35f90e20c8f2cca1518b96056d425b6272d13c9295a4c94252a4ec41942911deb28d0b585891604a12e479172954249d8f6488ef59468f44ed092b264cd49b9928d49c10d5e5096b0ba796e2dd274d6c22de0e7d0509566aaca16243075b86d17c831dcd12851a9d) (br 75 (k 5 8 0x6db453519295c6a344d51b6d0e28ca4e8591a9d) (br 218 (k 5 8 0x20e6b2e252cdb9a86bc6a3434aa5cd49ae359d46954beb3a5c66a919276762e9d) (k 7 15 0x4d49552cdb2729ab4a42d972dd194d71b9f0dab4851a6aa5e7f1a293064d6960a99b66693c256924694ce49ad2d3fcf86d26db46787149d0b2d4d62551a2325aa0f7dce841cdab89aeda7d2129c90b90899a4f0953d4b31b374fc85a324696f3922f21252b08d19c917908a73e9d132cf9355c48ca524a672b49b42d13551b69351299a9a36d2c3715453a1b628cb72cf3ed11a23133ea5cd51a55))))
(br 174 (br 154 (k 7 15 0x5b994295f445a2ea12d428c9333cbb318c9284aa2474f586162bc6f23da70fd5f4ed6e7d0fa184679f542d287d5a9922d2522c8d2c0992aca123d5445654b949139393b33e46173332d4918ba3445d2149c3e9550b9d85a98c8d42d162e47d2c43497291256fa4e4c9566a26d26684a164a53b939294ee424ee46162911ee2e9d) (k 5 9 0x17ec89468992351e4248473271234252744e7294a228d10742652a89294ed5f9c8bb90a22b7)) (br 78 (br 182 (k 5 11 0x68a13294ec5bce48c9754e4b55e5099490e44d0fb88b59dcd551) (k 7 15 0x5448bc84a5a43292325be345a91952d2349d2111a5aa4666a782ae04918b88ca1646a2c94ade1216b3b5c5292a248c5f7b35242a894a45d09485519ab2a54521c29235452146452b5e2dd0b23522254f735c6eb49190e4662e9d83d9233b5c48ca1c3d923179adf4a3a524a4abd7d7d45d852566b75)) (k 8 15 0x4a5112326d25453eaa53d6bc0a124a513ac8abc26e23231744559a8cd4565715466b852528c9099ad94939474ee323896e33d171424b994908d288a32649ec90d5c919a868ce436b1a9dc65112662ee2e5a8b9c5c89b3d495c61249ea3354693749d2119e439464aa9633d3b45cfb35b2df493a769ca229488c91b2949c51975a22293b24e28a7739232a1a932924f1136909546e20b14e4da42ccc91d3c51966b507d369162cd6acc8742d6be678a194dd49391945919be96f0907d8c9925096a2de122d29e5d6665a97d2de125d26645b023e96a17c3ea2cb784a366b6d))))))))
(br 92
(br 142
(br 105 (k 6 13 0xa3a761f51925e86ada3c25c8f559325a943071255592a4c8771b56a26449ad5432b16a9296e4aa2e21cbe5592e4c9be2551eb31325996f13) (br 91 (k 6 11 0x12e4f92a5b0db3195733124a30f2576aa4d4a38ca241f676af956d92567d895576521f49155a4cd290a253a53caaa255211648550a3275) (br 133 (k 6 13 0x28c68a32af13d4d53b51f5ec58cfa18ab25c3933ece8f0a1a3d5e4b99f5b0832855e485565dcac1b4db358b21d4930a3319acd947942bf09328d5e51c3f28cd91b22b4792eb3) (br 49 (k 7 14 0x519762e87359312849b2aea4c5195edb27aaac442145d1f4f21f56a2426d1f6aa4cd5d3652150cd4ae95d9a8a1c686fd0cbf41db24d612b4db42ac9f242af2ed262acba88836dc488e446fa4b595866b5f1266d8429e4a1aca225566b5109f28ee6264a31f86fccd0927b6955ca33589528d353452e6cc643da762ee5628cbb5f9f727) (k 7 15 0x2bc8f99afe17ab6b3176bf3ec2669fa7b752c38d31a1c8b44ca15094a975635d5215091b2b4b1a84eb4a3e14da099a8b33776342d425a21be1cdd4c8c266a2ea42a54a89b4aca7a16b45094d43a1b42ccd6b9ccca327b6912acc9a3513645719)))))
(br 158
(br 147 (k 6 13 0x344890c4950747d174ae804908622ada2431a2645695d6c22d0aaae85d0f47d2656a591299085d1f4b225cd32fcb72ecee24cb74a895a4da2851215d56a3091323e2e9283a169594a4fb35) (br 137 (k 6 10 0x12f1a22154bae9a14a64255e868d2666892f6fadc599175596ed30d9665394288690c646fa2e214a55a97516f5d484fa2dcd3068d96052116b5d0e85a4851b35) (br 167 (k 6 15 0x465172d3214bc2acaf36c9f2551a12b252e32148e1669a322d47d9aa3c26b2158cdf479dc28cee465354793552f1634eab3709f55ab69d9b65dc1c91ada23d8b85a325566abf) (br 177 (k 5 10 0xa3b44d937c69a16b55744d61e249a26c9322fd6ab59294d6bb59) (br 182 (k 5 10 0x2d51942919c6ac2d12d2c69655d4d42d58dc08a1b46d2a8abb3b) (k 8 15 0x42c1647a5aaba8731a1a2c2c2cb723672a8a6aaeabc99a9621e99a96d12166996494a56d2614b8aca94da523909895657148535a89354849ac5d23aececb490b9c923ae88ba4a5ada49ba5691c845566a5b9a75d9de7c2ccbf50e72a8aba2472157677950854a8b4a15a248d25ae82ac2d2548d5d634b29aac210f4cd0a5ab1ab0a97692d66da6ac2a472110ab0a969ad448ba4291d76778b31a4a8b2b08b55766a4d49ab5a92a5e94e3469ad491d767781))))))
(br 146 (k 8 15 0x11234909564b531cd55108f55932d349c9c8d9369714d46d2a9115a8484c73526a91a2e88b4c84add27ae999485351599aa865bd748ba169aa4297c9d09de86c9b49aad4699594266a938a34856f5dd687ddcc8916e69c1d19ce9f469a2216e52cecfa5769f8d35ad2ae2c690949eba57443a8caf111559469126a8ca4e9f294db6d2429ca129a83c8eb21345355a9394854b2329db4a9ccd44cc24da48ccccd53b0b79dacad0a6b212464453748eee50e6b59223271b64397e4a922b4a4309ae9354e5092129c9b416ef6d89272fd6a45e435dd6890d6490d55352765666a566ef5d2aa5a521aec24aea6a84c9f3a16a2ab44c0a73351764f966426e617e9f244a5cf9b491a2293a135db69292872f12f9a8bb528bb2bdb6255274f29f6d050956db4d450a9469358db4bd212a9352deba4bcef1a8d) (br 174 (k 8 15 0x1231135b8dab68b791a2e698b751d3b93ca551246b893352e52a3c85110be4ec5549cb38b9be1457d848911959d5b56a28647967091b25305b2cca7331133599edf2d51a14323cb3848a6999552cdbe8d069214ac8b9be5aa8437d425ade45aa126facc429643a184df424284b36f8b384a3432ad45a08f318b23baac6dabcb5089468932aacc2aa8c44adcfa0920e98cd317659a3484ab29397c5562e94a4690a56938aa69cec5551a0e8ca5196a3c92a3e8d37d22e95d44db35) (k 8 14 0x109365210fa5ad65395441b6322b3199aa6ea9a521f5094a6422b24cac721978a8cd4a536e2e88d548c890a5f091f4b59aa23651a263575446321464792e52dc453eea5d5395564f11063ba8da699a893c8509444444daacac2c6c646ca122e3091f43e97eb5aaa72694b5b0aa335469194848496a3ecd6cb7d232698b7689234bd114a50952d1a427822c859ccae22d4c0a348ca524ae7667b7c4bcbe24919be96f0914f50eea5d4b5ccb1a83b02849f66b6d)))))
(br 89
(br 132
(br 87
(k 5 8 0x3686db6aba8523a36abac1a54b50e27d09ec18f68a88b42d1941cea2fd260e321255768d)
(br 67
(k 6 12 0x13f5bc8ea7cbf4bc5fa5f7d10712b1d4f8be9797ebc91f3512a17641254754687a8e8fac912e51af2479bcaba2a93)
(br 62 (k 6 12 0x26489234951565be264645341d2a22507589468f12a12b6128cb1224d147dfc5f093909628992adf2328386f519633f1155ba6a938a5db6872f) (br 47 (k 4 6 0x9ca34970ee9d2646f93e9f895978b72ad7e73) (br 42 (k 5 12 0x4cad2428f44d64a269a28d144c90751a4b725c7b4e9624489d4286d225324844fa8c6b2fd1a73) (br 37 (k 6 13 0x5758dab95d096da69a2a8d1b51d214b10d62c84748ce2235129d2bab99b22349528c972b92144ca32c48ca568e11a44af2bf35844a0f2f27d3f9988f4fe1673) (br 32 (k 6 11 0x369a7555f42fd3faaada26a2a8d11a4ba3ac90d32dc3b9d85644ca33d9352dd5627f1949df62fcdf27cd64fe1673) (br 27 (k 4 9 0x1468d4746d0d627cbf1bcd32dcb613af273) (br 22 (k 5 10 0x26a343d23b693248a935324448e24aa369a2347a23493c64b54e89d4549a2fca32563a73) (k 7 15 0x26a64c9444e15552daae8898ec9c9aa2a2feab1309fc653512ad3a6aba112a32fc308d6478ea954683aa5435a5c992c47a2546d26851962270e223ace151bc3d96251add3a0ea5197f1912a712dcd38e88f4fe167305f92ad49ce3a1a71a27499be89d13513b68c9ae86428d1a4490b4c9624bc8c93a9525ea311abf11226ac49fc2ce623))))))))))
(br 87 (k 8 15 0x9eadb191c44d2467d28e99a1612b5b2fc5e09530904551a56d1c8861849526915246752b89f1ec835da349e816cf7020463da573dac8d22eb3d55535576fa286da32aaccf55527aaadb49a0f695cf535554979476d0aa28d1b5d3e9551f56d36c9c8ca229a8553689a1cc553e845b25112561f4553d984458ea9346c4cada565d93b0d69d8972b2567b2ecaa2fcd14ac24e52a499343544e22768bb242d50f599a95b50c2d6bea3a7f2b2ba92a668b96abf34616264d12544ad2a4c8f6b69b435b1c4aa8e331d) (br 137 (br 67 (k 6 9 0x325114d4d323a290993465627c9915cf6550993461eb7a5e19c994f9ac4467a8aa6ab68da22f35464d38eb644f85db797f5d) (br 52 (k 5 9 0x23c9928e6c946b71b269c9c51a347113315d7e1789e284b16f932264a30bd1e73) (k 8 15 0x28e68cf5154d428cea2487134e76b38d15b904b6aba5b52f8aea4468b734d19236db951671d4b74e8ba16e9d176da1929a9a8576ac93ccc9aa4f6fae89f4bcd66c85a9f69f4be8e6255d0cd642763f1acd951d638c89f9a88f698d15bc743896e23c4f224a34be8e2dcd3265b2234d616e4cb7d7f16f5f5bd2711e4ca36ba7d11a479125889f23c7b518df45cfb2d5420e4c94c8b12dca124c9928c93a72a6a2a9acbc949599aa9b0f3e9542549d1344cb647599959634552b8992ac9f6acd61322651e9795497d668e25493264398babd96b5f276cf9b2a3c3c5bcbc39a3cfa5f))) (br 157 (k 5 8 0x28caf97c4cb7d3f4bcb5a4a9a99250d19232c929690cd50b34e3a87) (br 142 (k 8 15 0x44a52752dc932ac8c8df698d95bd8c1e4959f946371356fabe28c959fddc28d1e27abe28c959f94397c9c25cb54490a4ad425189f65c95afc8f12a4c8ae4e13f33264449423e92b2508bab9563dc5cd18c8a123c8924a5aa7c9711227a5444a4ce257c1bc3fb3b8f3f256bf858d955cb51763aa7c6f23da68725ea1899c887134d6a0d78b23cab4f92f1bcc88c44a97493a6a69ad4fa5f3223a85091e5542c714490a4c891adc91b4c2e9c4fa691232646f174c91ec3cc65352a8951ada63889d28d6e266ab0ec7b22c224e23a9a72b17e4f9a66b1679fc2d0e73) (k 6 10 0x11145d2f2b33525eacd549ca8697a7e9a919aadb45ac8f43d3f2ae2ed7e16564934d6521bd358ba5f3d))))))
(br 104
(br 87
(br 142 (k 6 11 0x41c465274be56ad9094669e83a3c546325a9075bd9c8c84f2532b4a88f4c879644314890744ca35ad0c1b47da1906b9acead8b74660e4657f55) (br 54 (k 5 8 0x2e64645fc9eab6d2764468693aab5d22e898bf1ec52cad6d8c9434dd2b2fd3b85aa34d) (br 38 (k 5 7 0x53d069b87d50e265fcf42874f95a6e50e2610a4c9ad675457f4d) (k 6 15 0x4645baba93d54216a1d3ca8aaa9dac6accdd2b14655c9d1e29495418a55f88c92b939f5438983ec64b49e59116cf45294f50c90a772b1ac24c755bc4cfb4d))))
(br 137 (k 6 12 0x7d8cf8caacc72fc8ca8c979bf4317e6fadc49cb7155473e851c9cb77d8ab154b716f47a1cf4a196e93d743896e5d6331d28e2956f15) (br 147 (k 6 15 0xda1eac23e91aaea7aab31cb756c4f5565bcad3733a2768f1663a156a59e8564935596a5ba446921c35ab69da96aabf0954bca314b755463a4692f28edab291daea7afb) (br 132 (k 7 14 0x45d25254970fb5592e9d2d41f6a391db44bd5d45cb992eaec944ceab1d5596a22f4f5fd2f4fd47430bf1f4251551a4382557e388fb4d1542169a92a34a4c754a14a4592643afcdf4e89d13a92a3557190df9d9264aa8e4ea6624aa55f96a4957355851d1eab31e869bc2c2ae4225d436d97e4a94a4dd46b7) (br 142 (k 6 12 0x5647904b91e23a44875588f51d0ca50a331cab478b5958b52957f0b079488975a9464a94ab71464a96e4ed6d4f54927f755284ca96a319) (br 76 (k 1 1 0x55) (k 6 15 0x3ec853d27599454b2546ee42c6492a3369115c488d2a28596f4d1c90bacce5495c49eadaaa93d2346d92a2a69)))))))
(br 125
(k 7 13 0xb70a4a5291a194a4bc8f27ca55ba331d0c61f4a55b95d2551546894a3b49256331313d5d5518eaba92c9c5196228d6e4a52f25f13232b6cec8ba13272131d544e60ab9da5689a5eb72baa491589a34292a8cbd334ee3a9489d9ca4b274881b51e429264ac64498958c9c44f8ee465093692a8d2dd4abf)
(br 80
(br 137
(br 142 (k 6 11 0x6b154d9574908ae98eb2c491764a9335266a196a71099559064591e33c914fb4c2fe6628d6ab728ea4a6b19) (br 138 (k 6 12 0xd91a75d27aa68291858b5751a22c914e96a1464595e6b2b244a73b567c550b73cb3244d74fb351322c96a9993e2351928cd345d1c2b27d2753d9a83bcd51b2f) (br 158 (k 7 15 0x37cb4a2c4c89a5a55d2645b590df0dc61265176dab64d676a59332665655296c68b249cb7909599a9a4ae96a2a8d2b68751551aaf12734cb7ae98d1dc69b1d4ba494b3652a465595766a53569909f44c89936c832a8fa1f4b5388d94696ea5) (br 166 (k 7 13 0xaa3492252a326531a42d556d2545b8ee299354e5219591215d556b2bca93350559a9a739a79752145551e327d12a26a9cd3c319a65b994575399a9a65bcac4d52935a8f193e8f4b9921a7939486565b4b75fa329d27228e6fa2f1950cd39088a2c8a54aae24d) (br 174 (br 154 (k 6 15 0x51ca4d94e48906a4a8cb591cc4a52239e0419154691be5adb4af107ac929225222a96d34a745596e564d22d5bd94912566727d) (k 3 4 0x129122a3c8511)) (k 6 13 0x2fe6b814842aca3358526c8ab8d0551a66b75272b8a421f469244a59adf40523ecd71a13ab8a9335bea34464bfa48df2d426651dd4b5358af28cb72a9294e68e68593c09f66ab88d88fb355c51b6d))))))
(br 147 (k 7 13 0xbd1950c42cab18f7da7aba3d0ab529348d274529235b11e9e94a57cdc143bec7487a6f35ac8a54e4bac750f9e85596b23efae1b4f1d4964210f438a24cb1c9f2dcab3bcac475579595d57c654ad1622d5633a4ac748e96f5549445a4b6d126558ab1c5169d0ee8d488ab22c611348d5788d2ad4abf) (br 142 (br 95 (k 5 11 0x1111de6a8b36cab257192570b26a5b54d67525256165ba445596ea52169aa32af) (br 131 (k 5 8 0x24c48abc8b36ca1aac4fcbe62d9e5591ed34649296ab7) (br 149 (k 7 15 0x8ca529327cc72bc7b2acbfb4c928954852fa78b7b3a0c379165b93e43897a0c8b5791c679a65b95e53059ac8f2576926493229a3233c9731cab2dd2fc5a525f15634c7b2ac8b2549d4894a57a3c23d9e4f82f91ea3b4d19639565ba5277) (k 6 12 0x2bd922c8f21f5b24cd3c94cf4488e6892ae698b2a4c641234f294de2296a948859a626d3ca6364a32be3227436c9f33caa872dc4d44a3c5292216a37a76979328ba1ca5478fa77)))) (br 87 (br 62 (k 4 7 0x8c98c8b2543198e14a6b458f655cad07) (k 7 15 0x8cd3ca7d0c5292b2b2fc0db47a0e419572a1570222c6b0aa5be04cf52855b188ca929ad3c4795ccfaccf453eb2348aa0b21892a3a8f423db6552167a466ea4f64a9a8b447a565fdb485a6a5bd746d93e4a93526651d74953089528d9e8d)) (k 3 5 0x5fb6c7b2ac46a168b)))))
(br 188 (k 6 10 0x2334d2750b2dc858d25b4abadb19368ba18c1866a71316b9add3a1470b2debb090be3488f575152bb4d5b9355b515534e25349d36633131094ee16a892b4563226ac49b6da29a92c2ebaaf) (br 179 (k 7 12 0x8d232552dd0b1258cada859ac276a3222ab2d4369b64aa9616318a32acb52956e24aa5366331d1155288e5a8b5b693f4cd3726f258593328c8b24d0b5b84e69a46a3a4aa949092a7336633090c98e84a91c8f4ed1a5b4959b53d4748e954a6a7a8e9ae32af) (br 170 (br 53 (k 6 9 0x324b515e438b538c9c438852655e630715290e2655f1913b22c90a528717e12349230659985f2714d84ced221b62686a32c254a8d) (k 8 15 0x16a7118cb704b9d9568d31a474da5a8d41108f468563196e23127388c65b9648490e33e2657a4e47055cb290cd455a3ce24648e1468b146bb2ae4e2ac8b0951b576558d455a3d1a2444b17c732956f9f0ea1c9123099e33d56bd93554696275b64750941d77b508b16b09294af4766a2ec8b2128dafaa22bcab1cc5da8d6b56c9e8ab2ec8e8b938132956e1c428c7e5dc9c45adcb3730af213213247321d164955624e7316a872bcc649ea20d31306a4aabc9091f090cf32a451a44d3b4749dc256f5d1562aca32649d9ce1213e712dc38a228d48846aac9391a9f2d50ed9)) (br 206 (k 6 12 0x4d4559471d2665aa942da1aa35222354b0927aaf2da0e735234b7898af9384c956af364898e8a5a76734de1236cab43892a2f1926e8ac249952925254389b45aa75228f) (br 71 (br 224 (k 7 14 0x14ac0ac6b6abc9126a2948b8c96f1324a5a492ab689a34b74669a2debb0908b9ec9c466126f9325ac744650b4d56d5746d2355e488a54d48d2de2629eab8ca48d35755b55d4561215645cf64e0f5a564415145192d63b8b) (k 8 15 0x28c8314aca88dc0adab1abc912ba6f8de4c96a5bc742965642d3b5189945d5624517270db9d92f4e44ce6a8ca173ba790b49d194588327645d6f2e5b91749d2fbfa0f0913360d5b33e76464ea939165bc4c8ca1624cab9394f27c5b4da31aac73065256122996aa336e7609ab6aba468da8aabc913a8991846f37ea21ccb55b8679cc4b26635a441b4d6af45e2c2bd164ca4a5a88ca2c9945cb51b62bd165baa22915b33e763a96e13c485ba4a9307557a1263126b7886679cc4f96e57a0ca32a85649a36a3aaf23a910839da94859355b50bc5c2422e7b2712584a34d642487245b3d3)) (k 6 12 0x9d6156d4f42d45adb58548c74379325aa94a597d5d5654554d5770a4549a22a45a346342d273294bb6c245290949d1526aba534daaf))))))))))))
(br 138
(br 78
(br 107
(br 176 (k 6 10 0x15d08d34cd41a5794e66a5126b7113d5366b592b23324accd5d12ac32d66a8bac444a120828d48552a497d9a93344e5b1d) (br 155 (k 5 8 0x1495c499aa51a464a34cc9152d34a693b57eaec911a27cbf518921f4954895d296adc26af35) (br 197 (k 5 9 0x13345d3b2668babe9fd349d853976adcee6a29a47dbd9f53e669fd5c9da2f25) (br 204 (k 4 9 0x11d51c4ed9258ab290a3b7d4e525) (br 211 (k 6 10 0x9da73355c453e774d11b590952a69e87c8c9a95269c5cacc742dd1957d4d99989574c35fd6b9d8d38b91783a4b6f) (br 218 (k 5 8 0x8c90f4cc3885a8d326fb4d1139aa7e59d0f91a1c99a7e92a7317) (br 225 (k 6 11 0x27b332bea3a7e9dcd499a769fc752323a9fabeacb0630675a3a2e465599dc1c466768bc9444e6b39) (k 7 15 0xc4a728ccd45e5399aa4269121548d28ca944d6728c854d3612b1212bca4b711195894b591579aa8e4d5219d94d2565a4ee4ac9192b897184ab31d09143d1e465465b88ecec9da8f3543eae3273a45d474b53fc997326b5b232a4a96525195ce6aa3a1f57c48abced2d43d174fefe4cd0f51d3f1a717ba93b4b53343d3f45ed64fd5957d832bf4745e0e4ee4b6f))))))))
(br 82 (k 5 11 0x548549f65b96d21245b62a58e234b76fafc11f4d445522a632d1) (br 132 (k 6 14 0x284b317eb15651d26425f352dca9539f64192a22c2da1cc75f8a956b2425f35ab8469328ea473e1f44ca3a91bd9351ecfb2dd8edf0b64898e43b6cd1) (br 137 (k 7 12 0x464a9292584b39c9a4a4a325997eb116234df428555a4b32bc913715644d5be6da3424cdb344bfa689336cbfaca64468a12b4d223599448d3345322359954c7422c7b10e8328d4e41ca7225864a9f634ca959cfb568fb2b57ec9) (br 157 (k 5 12 0x50a34d31f44ccb55995a2329796e54a9cfb649a66d9a2c31a291) (k 7 15 0xb71b669224a92643e942324a15492131da6284d346a1c5396620ea13ec64a9cd12cf2a445353e85b2d4539a668a3246d3f0241cfb34452c7da7a9eee464a7c448d14e7db24b1b68892644c91aa91f6c98e8c723c64a9c46aceb2c31667d95a53889264712363a6d9a291))))))
(br 86
(br 85 (br 140 (k 4 5 0x61cd42466ab10db9aa9565) (k 6 15 0x8499e6cb82316b59923acca221d293852235d0a18492261898b64c336cdf2cd1a4246cc74c323cd45c61236cd98e94a589c48ea2252d44d123a58a2243cb531d86d3)) (br 99 (k 6 11 0xa59b652e265f86c99459b2444eb6a5a56a12a93752d2b1ecb336ce3352222863a1d4cf64aa444586d313584a2719) (br 169 (k 6 15 0xc5af298cd551464d3344a9084a63351c89ab0f1230ca21a73534ae248aca12a8d1b6a49a3195286dc656288a3c30c551f4c4a3451478d2b8aca5899249) (br 176 (k 5 6 0x23d0913547c4ca4a12699531d08d4e489c651eb1) (k 7 15 0x6d9a66ccd46c9a2a52ca7da6292aba4cc473ee9ac9262699f6b1262a89a7110d94e4f2c894226adb14a43a7cb326a59e2d1a1b267cd4c64d49dd26da365094a86faf29ccd4cfa883912ba1145652c4a58c9a226a9bb0d091a51d445a6445528f)))))
(br 90 (k 7 12 0xab37cc3364c7284d7324263113266e8e88e94a58b5c88b451e2858e0a58ea22d155adc1f66aac857a2cc72ad626482966aab3263a710c9538c98988f0ba7d254c78e98647542475a223daed30a334dae34d115989ab5c6fafe6ea990937d568d) (br 70 (k 7 14 0x2848f26a5493e5bcd947b5c679a6424a91e4d96b97e30d6635cb126b132bc2d1a66d9b26b9f4495ae5fa94a4aa296abb3115741d2f9a9892dd5d6a5a146549a6c266e9511e424792a4d929a9acddae58c8f59d843ea122dcbb33d4a13b6d9be89a94915fd4c6d9526f8ec96e9791ed937d42ab) (k 8 15 0x1192dcd36a454a32b0c245791369aa3810914c65a9e8b098f193e919beac423269a84bf63899144699ae7d1351f592323cafa508fa31ca2624210e4519685a232508ca2896337584c72ecd46caa66393154cc75b896cc553111ae09bc64ba174cac0c2559a698e4dcc796b242a5554b4a14c8a217e50992a913250992b714259a2ed363c7447a6e6d98e6b8c72ea3a4d49a9ae68cb44d1f51d388309f64b5094751ed125447afc5592aa135c23da2c75b86d9af35194b14dcc75642545598ebf26e5bb44d7a693435cd1a68a7254a6b44a139850d3507558d163974689f46b89d947a698e391c5a32d8c93733cab31cfb18e8ea3c1494733c9325cc39688f444ca535238cb44459060cb1155c8f9bb5d52a5)))))
(br 142
(br 82
(br 99
(k 7 13 0x5698689a56a12fc35a866186897e93959f63d94d6d9571911e4b895ab6a195526519f63d957270b917e26255f64797ea925a8c8f66d9425683451e4fd7d4d284ab958afa4e8ba4ca32ad7f0b0959f6c350956b7)
(br 92
(br 91 (k 5 9 0x2fc4291e6892a7510639986518fc1fd7c6c9be364616daac99) (br 84 (br 204 (k 5 8 0x13110a4ed44aaa3309634185bf6909d6f9a333212619a2a3) (k 7 15 0x48423169b68e437cc3a8a623c8dfb4a33574ac5c6124cea28c8c6ae33d4b52fb48b4d5d2b5b71298df4aaa6ad0a228ca426e51962511a88cf98f445d485425199ea6a30ea25c58998f0c9ab4223712d488dc695505642236128ced44b5694cca3c4969b992e618cf98e9c3093a5d873679876f)) (k 8 15 0x28caaad292a5b0906ba1d632648f3688acc90cd2a5b352144a9265f97620cab678d74adb229c932acbf28da225c9f2ac41afdbe2fd8345db627c4bb5d2b0da68a9cbf0ec2c36ca8b449fd289f33cda4856a4853a54589968790d23e943210da4ed44a8cb66a2d45d9b44d2a292a6ab79441f5259a9a4a1c6892b3d171beab1ecdb16a929bf35bb89d2ec36eaeb59be92df436eaebf8d136e8688a4ba76d44f9b67de6486494b537c55976db1766d429354953d276b7a4b550da26df569286128d)))
(br 85
(k 7 13 0x344a10ad464da68a9cbf16a5091e569b52b28c8f37d0b4a9cf256b7cda4cc912fcad6d893ad4291452d5245f5515d6b228c6469689c4849be0f648c24d917e5b52b246966ca126968879424becb4855686946495b65428d11e6f85aa32969650914e4362da25f88f1dd42b70463da563ed7e0c249b451ea9)
(br 57
(k 6 13 0x1c4b70fb679b6579865b94e1ee8683b4433c759da967d9b66fafc425253ec54b44df3257e2dc7153a742ddb2a1)
(br 43
(k 6 12 0x6b37c7b36ca32bcc30a32bc7b30e9e1896ad71865ba8436cd66796a2d546bf16ea71866f94f57c165465d96e9f8df6f09f8b6b8479ae831acfb2ec9328cb55f87142c8b2dd4e9d)
(br 78 (br 83 (k 4 9 0x446327da0cc32ed0b1c4b7) (br 104 (k 5 10 0x4673246a2e832163891aa324c41aa49708f22ede3e952c3) (br 107 (br 197 (k 5 9 0xa322d1e2fd0b358e2418fb570db42c8b478bb4197e4f) (k 7 15 0x60c234a9478d6389063ed5cb6d0d25106464c32a4b7478831ec6b1c4774f97f6f30615246a3c6b1c4831f6ae55d6da1a4bc311e2f8d65f906154a92dcb23e8e3b5107466da4cf061f4713d93d466ae5fe9c1dcdb2a8fa4656e468e24cd5399)) (k 4 6 0x16f09494fb08d359f6c91f6df)))) (br 204 (k 4 8 0x464992a4468fad12546dafca7232a4a12ad) (br 218 (k 5 10 0x26b1919f271a25fc2c712dca91527d0a16c99e8d11aad) (k 6 15 0x5bc248d16ed91166d9226c94719264a908ba624ab3c2d8d23395e90b5cdf364a9418a94585ab5cad0d6d115ad9518d94249937d8621c7545db77d)))))))))
(br 90
(br 99
(br 100 (k 3 4 0x24e859a6b3) (k 7 15 0x1a6b952428512848f21ac5b1ecab3ecc61663193a6b1f655c84874be4e2432b157132cda6142932ac43956b385895c9c6342c9f3ed7e284415b9d434c975c8f66895a619562acd32de2634cdf42d667d90b5f97434d0b95869a4e85a3c5f5ca267d83da56552749742cd35990b3ed7e99))
(br 92
(br 105
(k 6 11 0x12b41c1d55a274d14692a18d114ca3c4451e48932ab05f5088f55932b302e15898cad2349d4731694d6c3bd0d1e286959dccf0768f56c5b2ae0e93035a165d2171143888a1c8523d5618d26a7)
(br 133 (k 5 8 0x22247cac2ea6a92a22a713d25d3e689b2b314e5995e5f8bf6ca4c68932a3) (br 147 (k 5 10 0x2acb32bcc311ad70f64997e30c8f95a7655b3c30dae67b36c59a2b58a31accf558d730df647) (br 154 (k 6 15 0x142958f6adafab0b3c888ba256d946aaca32cc364b346b0c8392b41d5648566df12e59946d712e18cc349946598e44988f44d562ac55b3cd935d1a47) (br 175 (k 6 9 0x3ecab344af37cd71471b25d44556222752744ab5c4bb45665645d618972fcb1a42cf30c274ee4fb65268d) (br 70 (br 189 (k 4 7 0x171574acaab211a2679be5792f37d5b599af43) (br 196 (k 4 12 0x248c46d15d50c1d4eca248912208ea36b4495) (k 7 15 0x1094b5995a4ac97f5d252ac94faac8424d1e9f8be484876793e579476f8df599af4325a99a625667e94a8e574d942521a1f046f95e599ae186599ae6b28e91926791a25d2fedbb32629fa76a395d48509a1e949ea62aa9215769648e76a386c8ba67aac6ca4e8797))) (k 5 9 0x852eaac1f6adb3cba289b2930af4994655c4499)))))))
(br 85
(k 7 15 0x44a353506b3ca5284932d310e84986d90d946a4e698a5ca561a3885d1efa11e89a126c9224bac90b1228d4988d41c7744d6e41c16f6d34e0e771beb32e88988b440f22c9f42e8e709244af68bec1ac5d3ca524487916689b64df4382ea1e1234d861e48942522ad1261223eb4cba1223e974e242479224df564d99a82ea6a69a1d258596e5a4d15648936622a7)
(br 148
(br 100 (k 5 9 0x13a53a244b43ba4b32711ae95286afa4e69a160ae954956d1f45a585071dacc4aa92ad) (br 76 (k 4 7 0x24e1be868596ed712541d4259b4cdf) (k 8 15 0x2247934c4254ba38893796ed71bebf2b424d1224cbf21cb714b443e8cf508d72447d2b45bb44df1a256b4c9213a53942d733cd3848df15b5d0fb211b4f25d1a6569be68a1227ea1ed45fd5449488951e5ae34c29912d72fc28ce23090e48b44ad468e4248764e8df344bf399ae35cbf126d1092ad469141847249868e55a5a390b37cd3344689267312a6895a3e8e62d0d3498ec84a74ba510892b51a38a165b86f51c90addae212a12b5a60b32fe1669a4c4997e8d24297a265fadda275)))
(br 176
(k 7 14 0x57446c85352e29092b090fa592e2455a47925b4909546935a4ad22e3493c8b2512b684b1a90d646b966992922de122251a21c3793ed72b5923a8bf4ca74b889508d90a6a8916712b48f2a488d4d479164a2ac9324248912ac92653a73)
(br 57 (k 7 15 0xc327c8397e449426896e0d141f136d168fa750d7344b35192a57a3483a465996e990d7468599047d344ea618410821a974450a47d14471235b26245d2daaac2571114b888b49564512c91212e3da9c7d224956488f225329d) (br 78 (br 197 (k 5 10 0xa49d410e24b89a309565110926ca34c9264458de35cd328d0e84922324b33e8c937cd32dd876f) (br 204 (k 6 12 0x1448d4442891a14525389863eb65592e228ab2590ea0e2d7469a309224459f6519ae56b245fa4a99) (br 211 (k 6 13 0xd343ab25b986488b284974688ad495356c87d2c8d734612750926c91292a341bdaec91ae5fa4a99) (br 218 (k 5 11 0xd91a288aba5c421575116c9892c971849d42c85230db25d1176b95ac917e99) (br 225 (k 5 14 0x135495b27511430db25d2342911b590eaac964c4ab22e8d1b7c2489107495ae7d95ac927a99) (k 7 15 0x17e56abb716c9a94f6427528696d244384284e255944424a416b922249b28d1ae56b245fa648888d30c889f5b20754396e46986d90a712ac875564b230c8d3461230d12224fb0b7539f4c32b59235cbf495336f)))))) (k 6 15 0x27cc3186459a6087c49bc510e44b1076193f4748eda1a6c317e569229f279a21e4bf34d6e750bf1b4d1518df30d664252a4f95e8d1a64891148c9ec38af2456e99))))))))
(br 74
(br 76
(k 0 0 0x0)
(br 78
(br 100 (k 6 11 0xda51c1d2b25f1318630efe2ec8b1ccee88946a73ec28e9e28cee83912d71574aca72850e6bafc43a12a19f6ad) (br 58 (br 140 (k 4 7 0x6d244248da48a22df344a3) (k 6 15 0x2e462702a8a42d49723d0c7c4a425cee4042b9c4cb42e521c4a842c95524d246397296b7250c2439aaa4f8d734c7196943290b9aa942a4c4484a52698e21c6aa51)) (br 46 (br 148 (k 4 8 0x25a8caaa44a1c5cadc932329f) (br 136 (k 3 5 0x6898e8757d4d) (br 40 (k 4 6 0xb098e61c2443987191264f986b9) (k 6 15 0x18f49224b90613455d1245909b092e6c231d61968b0cb521427221ae61aa52d164a8ae6fa18e90aa4b94254221cb730e3389232c8a6a2e45942484c66aa34d4359)))) (k 3 3 0x119524344c6b9))))
(br 100 (k 3 5 0x67a1c49ca94399ec7) (br 99 (k 5 7 0x119524b9186232859accf4397454a1669ad221ca275) (br 71 (k 4 8 0x2bc8736aae34666519d4688922d9468d) (br 92 (br 70 (k 3 5 0x1331766996c9892425) (br 136 (k 2 3 0xfb30cd1) (k 6 15 0xc4aa26d3eca19f698cb44b686359f6989d42d0544d4858c885a14a569252ae84a429147912b3586994675a19f651))) (k 0 0 0x0)))))))
(br 70
(br 78 (br 146 (k 6 11 0x112996a5290a32e5a236922172d737cc99ac248ca524d4a33449184e645356184a978d0b9224c99a8b9688db5106ba1eb21b4915f9466d8411540a36c36afc91228a336cea16d0b5d) (k 8 15 0x2425f9a2411a284ac2104991a4497064254ae4689c4a1077225774a5611bdae37c6f044895f848acc08a8da21226f152c34a461509546b8629097e1bcc3508b3244d36889912490ae490b64ea351721a9092094235cbf166d110e94a84aa450dbae9855485caa4b62e4b39088735cb96ca1438912479591525f904896b909464a9044290d48934d663652b30cd327ac28c34bc22d0d11b68853d92269dbc90a3234d194ae7ab6b0a42571444d3325191a8eb7d508aaa7b091a6aaa8659b7c1ae8f1cc7b2ccda084ea9eb0d7335)) (k 7 11 0x14621c356ccd4518b612b4b25214114312a50a50d311d4854b66a0f248d748592ae44b509574d99a86da2696cd5724d4b9929246c94696ac2244a34ccd91166a08b5d928872450aab165429a264a4b29))
(br 66
(k 8 15 0x2d922369b2690678ea4fa848f5786b33d0e48b1c18f2d14479494d264ca41e529348c73aaac4d4a91529a9a51196a323c91922ae45c8fa439926d85ba9dae232449722c952d7324d32d8b962d094646bdbd2936c1d519145ae4a4b96d96c448fa9495ac9286ae099564a92e6aa96b5ca117e448fa4b96e5da5250b26424248708f284ad29e1243864cd45b94e59115ae3edbc8cae5b21264c899c8a3250ae45fa1d8e9d)
(br 78
(br 146
(k 7 12 0x591243eb64b884accae4948626c8d9584b94a4a22e50936542172beac2bf4f4a34a6327512742cd32896e1e8b734efa57451b44d38ca64849815d6b2b0a521b22a947220d95866a3dbe894b6c48b4d42691595457d2eb619a8a720c7d224a12c8a336c452febac9)
(br 154
(br 100 (k 6 10 0x5553b2aaa1c5c9792fb792b63a849da2e9fabed70d7368d2bf0c73e909a1ab44497e5095a1b4fa2fd8e150889f54e5f8945bcc75093b5395a22cbb24d7e45) (k 8 15 0x119524b9286145ae599121b6638c28724cb75095a1bcc32dcbe972212126c87325c9124d72512925c9b3112c3591a8b32244450e4996ea11862e4421bc7128ab2888d450966ad0a8619666b97235128c7484b92da1e909aad645550f11229745c9b288838c24d92a47a575752e4439266194e30e24c49b2a4dc4aec454255561288308fab918e54d246fc265a0a2bf2bb130a269cf5118c9d428453cb6926f8b329cad2acc737e124b4a15c9b22e3091b66b9beb0d24c8ac2c2961aad64d92286c9125cac24514ea4ab25c9f4b0e14a49125ca126cab4539bf3d0a8592247d2e4296445f912c49732d1444a2dc890a4539beb09c4512b46381ad8e2792e39946db35ca734d0e49a84aa69))
(br 170
(br 34
(br 42 (br 148 (k 2 3 0xa12249f) (br 99 (k 2 2 0x344bf) (k 6 15 0x6c92290aba591a26f5dd4b24f09266938bb52e5e9fdbc84a33d114d99a4e97a7fb514b424514c8ba64e64344ded1a96bba124fedf8b127485ae6f9a361))) (k 4 6 0x5fc9c50a5ad3082b72a43657e4462719))
(br 26
(k 6 12 0x24284ca421564364b931d61c4909524b7b66e21249f949d4465493ac44939a65ba3249cd32dcbf1664797e68c64aa990e2344712a9445397ec9)
(br 18 (k 6 12 0x6f09cb7174bf44468854210526914428d4e5fb245bd7f1f68394f2f2fd3f918a731cbf28c5fb6cc314eaba792144ca336c909be548b2b72aef635c9121c112e4591453e75) (br 10 (br 100 (k 2 3 0xa7284bf) (k 6 15 0xa936519426fa6386d5c85c89b514b55db0e244277a37ef644ca4548926c8d95cdc559119365493ac443e9425c9b22fca7224712a9a42c27544632388c651)) (br 2 (k 6 10 0x4a5591a28c97e99284214442a53b4a54e5f942c917e439924a542691665c8a75f8994a5118c9214a54275) (br 58 (k 6 14 0x58484d3d070e2bf1495997e53862425a254854acca71cd4f3e8d32dca95c8694a4e23d2fab097228d32d08b98895d94c649e97e366322a8d1389448c9a66c9215c8bf6393d464bfb7a52a1) (br 40 (k 4 8 0x29cbf1294ee32af8c321e4ed1252a11a271) (br 100 (k 4 6 0xa327e526529da9c8cade63a52a110ebf) (k 6 15 0x1492a48931c599a329564104871ad1e7d9ae448a728da25f83d9047d184890823e91249134898a63299284345074c97e508845084311052448e22dd4269)))))))))
(k 6 11 0xd24ccf441e7b29575510d417cbf548324f5726ca84512c21f552485724ccb44a52d5357e899462a437a66d128e7a28ec319))))
(br 154 (br 42 (k 6 12 0x37d0e3e986750876ca1269044a1d091127d30d920de8b9be87424c30a27d2e884a24d23640ddb279424513ab1cba8d21f525648c9a8abb61) (k 7 15 0x5c496c442d1a4a4b32511148c9b28485fc6509326bad2843b244506a6c944449a6ea0491aa24cf0a828c9135df5512265a92884a926ca84514b4eac703eb25992a52d1d58e326bb610b68590e9286914427dbe849d525a1866686d28da75ce911425711d4693e91922a62b912d624892a453d25093652534869ae54926688883aaea3e26bb190d915e6d8c9446c8daa12666f98e69cb4ea8f)) (br 42 (k 6 8 0x61c647908725cf22a52734d42c706ca12c73a81158f5d0c59234c941a279212b0c64a13a884c94d28f) (br 146 (k 5 11 0x6d10b49cc334cd13c8ab4a5618c86cae2451b542750795a572949a4c9) (br 194 (k 4 8 0x54cb55d1295865adcad375144a1) (k 7 15 0xb49e55d2bab0c6434d193686254cb4969420d396874512129491ea1466ba18869cb469aba792845ca531936821d423cb1c4265a8cae55214429d72478de84c65a3752a2a4894b13758cb9a5d7726844258e5caa54996884b1d292ad43b507d37a121e49ec652d42572296d928d7742556425491526ca92795a4512d2c4aba6ca12a163e9423269d76ea5d56131c62a49a20f296a12b90d3baa5a50b1d5395)))))))))))
(br 90
(br 146
(br 100 (k 6 13 0x25cee9d194710fb294dc195293e8a54ea9c4b47741d291949d6ba548931cae95d94a5a63acc1892f9a92aad) (br 88 (k 5 10 0x109212d31354793557d0e5b8631b49aa865b9dca75189f29da6d731c6391a459aebf) (br 82 (br 136 (k 3 4 0x16f3d4b45cad28d) (k 7 15 0x13d0b44d3432d1f4551c4b70bf84a3442d232de5a1e8fa46ee49921638a7242c714e96e0e2cc96f6d3e91a35c6d2866bb467b5925a1e8b9468558d74e9099e8fb0b1af272dc3ca128dac8394bd17d09337d1591e4e23456e46a2e91dc46c8ab4f4518f23d90e551c4da0932aae484afd3a3e8b935d1b35)) (k 8 15 0x24f5d4b4a7a4e94ab3651726c9ae94cd49c8932b695a0ecf5c861275665f8bf2e309565396b8b917f596f8bf1464d55f42cd61c4b94e8c2d70ab274935c9ae56b4c5cb7c254918de8735e12488555cb465230c5c95a93b4c565275cb445cb5e228d0fa848792fef29c8d73655d5e539212aea728d1b96657950d7218f2f4e612ad0d70f4ad84ac33d1c8b92129d2da90a726d0d7b6a345c9b35d1729da4ead181848f2b0cf4a22db2128c93cbd3d33298dd55d5e509b88b72876d16e919a269cec4d4b79e8d334696979470918e6bcc65210b28d726cd3c9a91a5bcc44d4d15faea97c9e22751ae6c8da4a8955f4156ca0d7aea12d3be9b4599f65f86d6ba346996e46a76b2224bf2e48591a1e5a66d26284a565299))))
(br 158
(br 154
(br 88
(k 4 12 0x37cd3129565499dad6a58e6859a6d72fcc7)
(br 82 (k 5 11 0x9322c468c733c8d4995685946b91b2a7172d70df23526bf) (br 136 (k 6 11 0xb994b2265533c4912a49b3132c6d722e978f26ca934f094a85722e4c33c8b954db235c55b651a142b92245ce24eb31) (br 46 (k 6 14 0x2ada68582db3d0b34d263ee053148455d436b92149da663c247918f491a1c0b1a98a4284887ae6b23ca9235d316ca34235ae2fcd76798e4c5bf29) (br 40 (k 5 9 0x126b91725fa34235721f48d84b4c8487d94972424390a4412e51ad7252ac88d5cb7cd9) (br 28 (k 7 13 0x14644b4a606ea42ae521021f03895c44750d72ad1e45c8c32e55b2925e93a42948cf56c24848f435d125f8f2569b2ac8731ec579564f9b485124369d5720dab95b5591e521208d741d595ad434be128d) (br 148 (k 6 14 0xa19f46d184ad284bf1864f94230b5c5093a56b4cdf1e424c9f2a8cab9029425ae6f8315ca346b9866986d4693b33e0e2e5be21) (br 172 (k 4 7 0xabb5cbf1e49da1eb917238b6509) (k 7 15 0xad2344852744ceaa1a5f09644aba5e108da0849d5741d1b57219e6b9bf8146865276422e4b2485270ea8bb5c5c956cf31e122e5b2b087116489234d9a4e241b572194c094248d17cc927aea42b93a8ccabab9234922e4b23c9b224f9558c79604d96369371)))))))))
(k 6 10 0x27685b5cbf0d14696220f2161495346121d4a5df487a4f4720f235cca4344b9b2a949c93129539c4a5311))
(br 170
(br 154 (br 100 (k 4 7 0x12d5748494a9d0af33e26aca42d7252b098eb3) (br 82 (k 3 5 0xd711a32ae4a1126bf) (br 136 (k 5 11 0x24ea594ea39498392d5f70aa7c4d9127296cbc4ea5abf) (br 46 (k 5 11 0x318aa69a421b47228ae45c8932952490c244a8d75c97e8d) (k 7 15 0xbf44dad4e5214a4c498148509b8a529d1794e5312752989b5a45d29a5a421ed742fd724253b2d14f9092a97ab69b9af244d38992112adf5985c883132269525289a8d91565ae24cb322d7e8d0b9425496452fb89614842128c9552e52ac9f4364cfb68d9aea5a3682dc75848411c8925cb5cdf3651a51))))) (k 6 15 0x1434e51b0911369a4fbd6542fe136d2125d0643451a7d246b936a3291a34c8d5ca7211a3aae47d94c442fc36a42b92425c8de9194a645ca22a5109654895b6526392931d66c9))
(br 174
(br 154 (br 88 (k 4 7 0xaf12e5b93b2dd7d5189f69b5cbf) (k 7 15 0x5ca43891bf592da3eab3392da56a62d9226243a112341d7371bc8b0af223a86ad1956dc486987a6396d2e4da328d356e25125b531194ad6c9212fb890e489a469097e56e86727529622690954b742dbe585076b94b2b5a6262cf35c56ac2df46ca457d534ad47286bcd3e2635cd9518af8dfa7ae463abcc311b31225293669627463ab4655fc441f483a63212db4b565ae584af5395ac9)) (k 6 12 0x34d2742c54c3a1c98944a7234d7244e53112722dab9222912967d7549ce556594a3435ef22cc44da693ae652991134450b6b97eb11ae9d98698a4ec9))
(br 178
(k 8 14 0x6bb24a52126bac45f92b49cb0c845cafcea948d72fd6231d936d21214a7d5c9ae5997e2c70a3297495121b6b1ace897a42df3256628cb16b8b95f8d7c288ba2287e05094852a8d1729ca4ea5b2233cc75f8a1ae5316c93133a83ae6eaad0a1aa6d72a6a1c9c344d793a865e4c99ad3c5b91a69a8731888838b74d4d1a1ca61225f2712a58b4cb725f35919395e49932529879314aca3a97112974337e164ad3151c2e66a69d3e432d)
(br 182
(br 154
(br 88
(k 4 7 0x48d29584ab23c13b3b52d4669b5cbf)
(br 100
(k 5 7 0xa7224652b290acc42892ad14a225ae56a7424d66c7)
(br 82
(k 4 6 0x6fae4c71b29c972d707136916a111a3c926bf)
(br 148 (k 5 9 0x13b6ba72639bf132fd210df2b6d72fe26aca428d) (br 46 (k 6 13 0x4e4d91954ed72b08849d53b4e98e29cb955e2497a2683913848d331e47b915663972274ab31cb9584a3a10a35c8ae328a72cd56638e44697224284a72754e8846b97f59) (br 40 (k 5 8 0x16655b1cb734c5cb5c5c95ad91725997e6c9ae8d) (br 34 (k 5 9 0x2e42e4df5687a42539468e449d7296a12c897e4257990dc559) (br 28 (k 5 8 0x2fcd71722e57e4254e6b9b46ca12578a35cab43d1725f9ae599168d) (br 172 (k 2 2 0x2ccd7) (br 184 (k 5 12 0x24650d07909465f887b64cf4ae5e25e75d3ae45ce2c90aac84a425fb1c50e4361) (k 7 15 0x13b095e4b9172509122ad3a2765a274ab2bc5190e28d12b95687a2cc9d2acb9468449425683231e929c9b21b572750ad146b93a9424915a5993a639229ca125c8b907492551565c93a59168509b4ad1128d2129d12646ae44389)))))))))))
(k 5 13 0x1ae6f9a60b92272ad11b497dc52117290e151a27685b5cbf58ca4a507d29e522493a5698ec9))
(br 186
(br 86 (k 6 13 0xcec4d4f2aa4e578fa33aa18fa275a71329f2342d275c8d3364a4df6121be6cdf52998cd42632954e6a63893cd53ac9) (br 150 (br 100 (k 4 8 0x85aa6a75845394a9d20f2931cb0a52b3) (br 148 (k 4 5 0x329d4990c73a933090c73a9627d) (k 6 15 0x172c4a72a48e26251232b2a35cb384835a8e31986b93e8d72fd633526aa52646884e81d195893aae45ca25396566a17244a73353e94ab8a624c439296d311))) (k 6 10 0xc9444b92943a8baac94a589122c244b0a83b5d939d0653a94a5899235c84a72125727529453885a4d66c91aeb13e8c91927d2c52b7d)))
(br 154 (br 172 (k 5 5 0x2ccd711e94972bf1ae3654a294ceb5d922e51a9d) (br 176 (k 7 12 0x6045392a32a74910954846511a5d4e6fab9129525792e6fa9c9f40e92a32a46235221292c4c934e2690b5ca73e88d146515c454e265197f295ccb4c495e6043acb572489134bd2d28ae231696c4e520b36162691e0592ad) (br 184 (k 6 12 0xb92ac5f59d42696325274265e909f42fcb164521cea7413b8dc0a1290afb8514a648bf2958d2c5914853a36994ada565fcb4969094b52f2094633a93e052d3cb224257ead) (br 164 (br 151 (k 4 9 0x1922fb893255b814e50926284e352d) (k 7 15 0x17d14a59cb48d11b8525a650a260652888af4c592ad15a46a528897436509234a252a52888b32b52d648c94a511cfa1c237029c8a549e5a790a1c4d31649b22ea1288a5488911b5ab6aba8c84aae969aeb106ca743a4a8ca56a5abf)) (k 5 9 0x2c6afa579d4a458b3a0bb114a4a52c4fb7d2faafab694cb4c8a5ead))))) (k 7 13 0x2c2586426895352d47c28d1e2985584d19cae235d1349c93a5f85a495356d494e72b292946b92f42e6e2953a6390761652b89234a585b0b24688da4c4a5252caa5452a526d11a52b46d259d272fd2f52ee311)))))))))
(br 86
(br 154
(br 150 (k 8 14 0x1270a3bdb229cc4c58a26a59b60fa93a129d648bf63e2c34cdbc591c9784f1c49134e0e34d4e52e5631cab2bca52e494a4697c24c8a973b49cd60c72ae9ec32e494c245fa5f2723de436909295460c63bac4a5489091ec8cb0d8e119619225287b245734f1338ca1f3b153136d90b0b9319525291b13425be19e4f91b1329e9da26db255a68f14a878c9193332675d192a70c76d926539a6df898d3324c7848c937cdb9dd0c4258e255a631d92b3) (br 147 (k 4 9 0x1393246c992bf2e24a962349a664dd459cbd3d) (br 132 (k 6 10 0x9792a9e834cf5420e632751434c47234ae2a51be698c7d283121632b10b9ab922679a68d1466c94b9493a4bcbf42d8ec9) (br 157 (k 5 8 0xb96648927aa5ca49f94b190a150db6679a7393245292264a7ad9) (k 7 15 0x64a7298abc326629ca949d106539b618b3ab7288c642a9a67921e8d4788f1a48d2388d444a54e4fa17563565d0c65b91a48d14b115c539a18aeb1ba521f7d2948d98ae44693357632509929c8b9224c94a662c3)))))
(br 158 (k 6 13 0x127badc595575493a8b94aca4938ba58d944292b11171b2a22a50aec65294e5864456131d29578a598f114a5722c4beca4a584a4f25) (br 166 (k 7 12 0x914246145f8495e989229523242868c24af324951a68cb0e5258dd42469e9da636510b559094651e63a9414b0b2471934c94d0d2f849094655161929364c96948d34cc2ae36d5466248d6b36d532ac9d11947956a53267725) (br 174 (k 6 10 0x13b84c959532a49d193a91a4a8d357c9dc2d1992ca493963652626888a44d0a13a912e5314a91923469cc463a52af30c2bd7e58a872792c44baaca4a8452556531c84ca484a764ac9) (k 8 15 0x124424c39294b3124a52db5615242269dba92a528b8b1c9d2564ac921293834ae3952c414709548a936961b8a9275ba9430af23612d4d84b9245494a8b4adb711234e612d11b484a54b8b0a4acc64b2924e9897248861ae5314a94a232c8d3d71112cc9924acc52936434e6255a536912a96a4f5192c441311c8f2c8c2c9dc643cae2715286892bb968571444ea469395886dcee52648c324430e9e93a631109548ada98ae23eac434672235721a33b4450b8ca9463b265b65)))))
(br 70
(br 100 (k 4 7 0x39a1ea1254d726e6b9945f9069d) (br 60 (k 3 5 0xdf2e47d254d7) (br 92 (br 136 (k 2 2 0x35cdf) (k 7 15 0x181465214e53d090ee5774e71a9ed4436a720d649b44bd93f210d142e649d54539b6885255359ed64465316647234834b925df022ee411a672a59b6b37d16d4850abb93d27b516346d9bf214266b714b41dd0a9686b37c0b59e432ecda0ab35b6cc30aad124cdf1c8559862b9b4a365)) (k 6 13 0x9adf4b14dc6d95e938855f511689424d4656b93b190da42d64104da4293a276421a34d284d7446d24d4d74de72691564853a6fa6e41c244510a53a55afd3750da27d92a36c55b3d4309))))
(br 42
(br 78 (k 5 9 0x23d3b3ec63c9c36441b266aa6ae2d71ae5d986a70ca564a28ca22b90bf37c9728cdb30eb2d1) (k 7 15 0x2d24d6329ca3cc71865c51159531419463c8833dae46897e2fcd73466e35cbf284ca13288962acc64acae288a85692b258b1b7d0d737cd94198651dbd1e343210db695c5590d2acaa2b8cd48cc45721714454268a3d2b0d651afcfb63cf42d2d73441b485509a3595c5119e934539f65f8464dbb5194464db7d119368b51e1952b2fcd7268849be6d2e24d9b8a7a3d2b3ec98afd8f4d))
(br 91 (k 6 13 0x36572539ae06df483a578d214b49213450ac69355c511bacf49e9344ec4a97f0935c7a23cab31d0b4d0df9dada6ba4e888d16187d41c4d9892f2d1ae5397e9d) (br 56 (br 78 (k 4 6 0xd214d54654b46b9865389da1691d65a319) (br 150 (k 5 13 0x13902d196a69b98e3eee463ac5a114e6b90968df469247711aec9) (k 6 15 0xa735cf28ca722b2d0a8416944650e4292d25ce42a8c645598e79a69b41aeb998e68c64da855d40b18c8a2508f26b2137330cdac6884d9535bacf46392a479ae7d))) (br 133 (br 14 (k 4 6 0x13a639acd94c41ccab31e9a35e7a39) (br 75 (k 3 6 0xab31c7abacf52d) (k 7 15 0x43c4ea7c49afcaf28c49ca347972cf32457b6cc7030933652c5599e89a35e9a35d273265a3912d4786d9b8d736c9328d72268fa4e9560f0d18495e26ed7425279e8c94e8fbb52866ba562fb3b11ed7a693a3eb6459511968acafe9a268faa7cc4959a22e5311f49d5393d2757f73))) (k 6 13 0x13526b5949cd0962accec91a6a036ae6cb3bd09621b4484da3ccd5232c6fa063e7d7336e056954485accf49eafa64934323532acc790ad2a8d341957dcfa6e559695c92e619932d))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1.main
