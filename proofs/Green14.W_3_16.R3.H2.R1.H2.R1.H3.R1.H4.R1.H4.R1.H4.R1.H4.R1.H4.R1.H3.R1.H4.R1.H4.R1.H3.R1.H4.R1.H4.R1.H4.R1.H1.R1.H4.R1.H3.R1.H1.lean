import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1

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
    ClosedState 116 238 (0x100040080800000000000000000000000000, 0x493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x4000040080800000000000000000000000000, 0x10493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x100000040080800000000000000000000000000, 0x490493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x20000000040080800000000000000000000000000, 0x410490493c764000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 157
(br 139
(br 109
(k 5 9 0x145a895618282d44a96a9512ad9abb1822692f4fd4f331529f97626ebb23d82c5)
(br 100
(k 6 15 0x4fd2718b0f097dbd392153a9b97230502d323e9fa6d2b08b26693a3c772e54a49d82c327e6c98b0313f998a33048b214a98f93d4bd376cacc5c847a8c6b48596668a3514b933606cf)
(br 172
(k 7 15 0x1054cc92b3c20b51485771f11a2057aa288f0ca9e8e23ea0493dcd4a4f64a1875dade9fc7d3d82b042f5276090aad14a16432934895e91f4f6e656aa44c95a30d612b54a92a0a544d347d7ab927e5d95e54a9a2accb2bd9e20abb1764fb4d0360b14b995a82952cd)
(br 82
(br 102
(k 4 8 0xa92a267a3e9ecdc54aac95a3cd5)
(br 106
(k 5 12 0xb92844e4892a5766299628d7250982811425c98a57a5660dcc2cc8b0ca815d98a2a296aed726b)
(br 94 (br 130 (k 4 8 0x1125cb64c515358d495157642a7f1f) (br 144 (k 4 7 0x4cd94a8acb95504c549461ae74d) (k 5 15 0x478bb38df6a25098205d98a99beb8b5165525305028ea9a23b5134867a74ab4de832f))) (br 96 (k 6 14 0x54525515611332eccbe851f51a7a196a7a04c3586429788fa8ca7a3f3d4bed765081b3cbb365462ee4297df54d13347d6751a5f1d27a8f94f40a4305) (br 92 (k 4 7 0xbb2a4d315151a5e9ea9a27a8127e0ad9) (br 86 (k 3 4 0x1665d98ad9) (br 84 (k 3 5 0x32cf22e90ec5) (k 6 15 0x2ec40c9790a1e8c281b4d6608fc154f21ca341a4a53a04ab5d8a6aed8a27a8140cb361b64699565d8ee99))))))))
(br 181 (k 7 14 0x3048d1a4c49524aee635b54609730511f82acebd11f60b22569726c93f1513057695b565e356ce5a5779e8c547d3f8292b34c6c98a8fc15675ea0440d2b6c99667a665367a8f974828bb34ccb5c9494f54f536de4f68a1b262a3f05b0a6e6f) (br 55 (k 6 15 0xbd31432d0e90a0a4c97ac133c12141b46a7a86bb4ac5693ed332d823651fa69212e53347cd9598bd3359f7d0beaec8b14e4fb4ccb60897b6482c7d3d5999fb3) (br 64 (k 7 15 0x2c2a2899acea33152f8e82e9f5454c88fd854582b04a12e4495652154697ae23060ad911f3160a90af45e972284ad2a5852e5761524ea825eacc896c89d20a65a9ebb3658216f82b057759d8a304c53546ac846091a548d24895a6ca8d9f7d1aa1a1b7b0ebb34e3e30b514cd1f608d340e7e366d2172d54bda167a7bb3) (k 5 8 0x5e95646986d933c2e4d56099e9fccc998fe485a71f))))))))
(br 129
(br 153
(br 197 (k 7 15 0xcd484644c5634cd48692b3a7a5659d55d8db69534fd454a58d929645b56755d292ce8c479574fcc5615a1ac91d3248d2a464ab494b64b92da5cb554666a43610d509d1d5926ab065b85cb38ca609aa595194f908d52e59b7711e324b72ecb935546454c5aca429e99a85) (br 167 (br 71 (k 4 8 0x19e14ac1519866de4c5ccc515) (br 171 (k 4 7 0x5656f2e4d51ab213353d) (k 6 15 0x106d52e4324b25690a326c2a991d6c99a5c96d0a12cac3492e5aaa30b9355462b2a65b5aa3f14a6aa628ae9c54d61364a4906d52e54667))) (br 209 (k 5 10 0x3357b062b04b3b0a4aaad7c6d8afa7f61106d515eb9112b2ca546d3aaf67) (br 215 (k 5 11 0x4b946478a35793e2cea336ede879579f9ac2bd3f28cb9b3953495916d851b3d87bb2ce90a7ab3) (k 7 15 0x1155dc2a683219676f0a355d06bb966cf0b0ead4658766b5aaf3f05b52560aee6b2e6be10b5f13e4795ed0b04c690b154c50613f5f59b9e3265921577df84e8db649ac8327ab387e5c33d0f4fd0618351c3c5196ed3d9d67c70598569f1feaea39cf146679666ddbc5bd12b0cfecfbb)))))
(br 97
(k 7 15 0xa733d1522a6da42a9090a759ea3a2a47a7a24ecf59d3f8d8cf5dd3da990f57ccf94b0429c9d5291a8ea7a82a524a4d35eae44e976484db489424f4db48552c511d50492972a54a4b0dd5469e93f53e0ad913f57d4f43d466da42c9)
(br 146
(br 158 (k 3 5 0x1153644148d4a71ac1) (k 8 15 0x5289f2de0a208f2c15dcdb324608c1324b9316425bcc9304b9116c5ac881474c923460a94ad5199acf13fb78b0aef6f828c15dcb2a8acfcb8b7b5ac2c171a27e82dbf0641565ba9053c8b7414a5102c95199ad915918305336ae19aacb3e8a334c519a629b39119a6da569f9fca45668240a4214955d4b6512136cfa5299a64d04bd236b7d64acca5822f529564204ca62b25222eac92f4c533521508a3335b315))
(br 160
(k 7 13 0x3054d146192d5595123f86ab05315dca4306525ea9c0fe53b24bb152cd11b4c4b2c1518c19773753ca74c72a19241dbc6b1fcbb3bc54564a95e992274c954d1b3564215a59584d5519292a59acf0bb264cf6a93735aa4e35833d19ea993914e9be0d46136b0a8eea2a4bb2f59a2dcbb304bd8288133d2916d52cc67ad9)
(br 181
(k 8 15 0x20b61166ff2b229f6f28b435660a3fccf172bb34d9a19240a3a8296417215462a457946c9315b62e4cd3067aa722a9e89eb64c1334c9539f4315825499221ca33359e28d05363516c8ff355450a76fe7eab99e3fcaf33eca4fc6d2b17a82cc62a2b4af33cd5305ad1765398adb2cea7b3460acaa7c168e334d53067a8b146699b633545354b95957651d3a36c544b237c14cd628cd0b2a367898b14cd30460a9cb95267a99)
(br 76
(k 7 15 0x12933c25c2b0dd065d9a65190a4ddfc7f965b3e8cbfaeeb3ade87d0c43f461d71a42e5d2b1725699a55582988b92ca82cdcb4a9ad5a38bb4fd3a5dd4d5a52d43c9b99351136699776f1aab79729bd1d8a1469d28ebba92d524266aeeb92debbd4d9e5a414941b14a790d345ccc67b4f)
(br 69
(k 7 13 0x27c147679fafeb28c55dd9e8793f2905994a1e42a3c295052c8862df4642936ff13d7f89e4798d68c8526efe3fccfcbc6c565821069b94ec1284c962840aa6c9679b20c990a62ff18254942d52beb4aaf378a86797664982d517a5dbfcb4aa36115f37a38c5304d94167b4f)
(br 62
(k 5 11 0x67b250547448ae2508c960ca4629225093d2ca9ea94b4a7e46d654d47582669b251cd933d934f)
(br 83
(br 202
(k 6 13 0x6b0c1bf98dcba56ff13d33eb229b1533e7eaaa8ecba871b2ceacca4b95dcb7952ac8bd7f96f1ac7b28cdb3fd1e4153d5c864dbd2d5666f4f)
(br 209
(k 6 14 0xbb64c7b28e8eb1a564a4a3b3bfccf2573f2fe9fb4eaf43c1466dcb539a399e6c896d8537a8a2b4f)
(br 216 (k 5 9 0x1151298aa0b8d22a5917a66a6c66a157717726d4a42aaa8288f4de2b4f) (br 223 (k 6 15 0x5fca336c62b8e591bc852b254a6cb78c9ac967969acb32aa59539b3eec359365989b2cd5296ebc0bb47b7aae67a1f4321e28dfe5ca3642e5d2b2b2649b65c8bb28c3725d3f7f9592a52d4ae6f4f) (br 230 (k 6 15 0x3148f4ac52a0a591063d9a66db8eddb5e5990fa1a566f1056c94285286649229b5dc4f60a8a9314deb2584ff51d3da1a5b4f) (br 48 (k 6 13 0x19d525af33d3f4e55555c418833790a325377f16659cb242e5cb799e87d0d2b0b94dd9236e3a3060b4f) (br 237 (k 5 10 0x6152d10659aa454e5d2b21f4319e879fe6f19a62a15770a95c9fe96a6f4f) (br 80 (k 0 0 0x0) (br 167 (k 5 11 0x131484910bb40b12c123ac923a82a8ea6aca9ed0c4f5823b2429bd645ea3a9eaa436e8ea8a7b2d) (k 6 15 0x16f1fe57a7e67d9daf5fc87d0c2d91e3aa861714611475294c559d06364d632566a196433d06598cf43e866f10228d5228d92a1a6c4891d54a157721f2b))))))))))
(k 5 8 0x455474f4cd1059ba92c50b3b78bb33952d922a6ca8ec911ecf))))))))))
(br 135
(br 109 (br 138 (k 4 7 0xa314659d049f929514aba4b473317a6491ec3) (k 6 15 0x6ad3c9485ea92aa9d465514a56152b5ed824cca96a99abb27eb988310ccdb194fa99292ed8632e66c5)) (k 7 14 0x1332d699cbc5ca8c282c12254aaa97b8a97359334c893d4bca2d64ffa489794b4964972b88556932f6c8aca7a97ccdaab31825c8cb6a8a923659b242ad968db5454ae54622aa3ba8c3525735fd1b34e5e26ccb66cfc4d9159f933267539787fc5555514a0ad699cbe92455555144ccfd5366af4d1ad6a099b2b))
(br 127
(br 105 (k 5 10 0xc5364a0a4a7f51c5da4a32516a0c8417662c85534fe9e4c91592af44e95a4957a5c992b3) (k 8 15 0x28292c84bd242a9a4a5eacc356a233a5a60b6c2a4db51a560d5a8a64a1294a92b4b9132bd59dec36d462ed5327c8a94e30576db15a45992b34ae82176a1b6cb32f52bb5d8c4555a6a97a6095122d4729d965598a32d66959b33f14158d535dd5c6d97636ec62cf2122d3f36d4614db1a87491b77b54c2a553b9cfc5be7a9fc868227e8364d5350e4a2ecb8acedb1366dcfd9309b4fd52305b6a306dd250629d8ed71b))
(br 141
(br 109 (k 7 14 0x22c6f1f5060ff4151863485b7d9d2f2cf3f9987f9293f23d2f61c54324912655a559965b9864cd4328d5e4fcaf32cab1525299ab76a9374fd2f2bd7aa724eb7a7e9783fdbc8f252b9aa699cfd2f5488b19d3f4bd9ac516328d5330d33978d551cfe54d432255e4dc8ebb) (br 144 (k 7 14 0x4dd0c7b22c8323e47aceb7a7e67a8cd30bb528ea5dc6999759628c55c99ab88b6e5467d94c55e8cf19ea32ecb9b2daa4fcc113a67a8cd364cccbba6e67b26a68518eecf978cf9fd0417abbb78bb4f6fe4cca3679055067f250a32ec770c1b1b16c1aee8b32ebbd4e3e4791f59e7e2a4bd2e454b159ec3) (br 94 (k 7 14 0x1275bc87133659366988ae44cb61cfc6b11f8aa9a678cb2bd3334e7ecd26e34cc39fc14b78c39fcbc4da4a65ac6a1a666992f415877b0d31ae7e4fd9a97dc45a64ab5a6661a5e26c4cb4cc39fd9c5956fbfae68f867ccd2566ace4fd255060a19e9fcce5f53) (br 169 (k 4 6 0x33d4159cb78c999cfcc3a829fb0d25) (br 84 (k 8 15 0x47caf4bcbfa8e9b8b1b0d6b4ce3e57a5e8b27a9798a669726a9dc538b7c554d29ccfa0a669f17f5cd462b2b7a8d29a08a3a8cab64d73b58aaa8c66b2e66322a31e52f32d873f08b26477b59479993d51d2f6184554655b26b9dac51956b9ccc65b0e7f850cf4bd3fa0b2a27e5ca8ca3b2e6626c8364d634ced60c1b2a7b2f51d3f61decd6b22aca7a3c99a2965e2d6a0e0d734ccc39fdc499822547339f93f4ced64fd8767) (k 6 11 0x1926a93292a82a332c9b0cda094f730cd539299295962e82d310ab78a32ad45183adac8873259b33))))))
(br 149 (k 5 8 0x57d3f12159ae65acc33367e61ec619b4f4bcc3698c33364f1f) (br 147 (br 109 (k 5 9 0x4fd654ccb1aa69298699b141138568d824ccd5598c3b48c3a6aecb18c1519664be669298715) (k 7 15 0x9ea5ec32ec2534997a7a8291f12997d2582365720c1ac94a5bccd6b6a92f28d922e56b27ad9326e2b326616e67aa733415669f1964ccd1d4c9b2acbb978bb2ad9a82af45e91533e8233cd3aae6696ebb1aa66a8cab998c289f679666097b3311f99a2c304b3314bd67c9596324c52e43163f532ac8f22aa1cbc54d616097262b3d8721129a0a4a30eb59969cc7d474a497dfd873f)) (br 169 (k 6 9 0x2f4b334c9714665cfc4fd212ceb2484a919e5cacd922a467acc305665b952bb6a8b72cb21334c9aab2f5eccc5def6bab2629b9b34edeb48cd5be7f4f) (br 144 (k 6 15 0x34c528ea8a8bb34d8a66965315155e9615bcb92cd920a7524cb2847d59972a32ac7f2edab33059a8e664596f14ab322d762e5a74f0c9b08b35c956c3) (br 94 (k 5 13 0x66ccd43267632cc9b2ac4bb0cbb186d317705266619a72f1a65da5f71) (br 79 (k 5 9 0x11d3248b9988ba794f3f06c972d3a8e66b3066cfe6619266cfd29a7ae2d3) (k 6 15 0xa39991666cfc28c879fb0c9e91697aec304d95da9e13d4bed65bafaacb54d9172c9999336998615199b22d536529324648b0a62a8ccdab594167e051cce7e5db56e2b3))))))))))))
(br 129
(br 77
(br 108 (k 7 15 0x26f7b4754743d2b28e8ea0a52537ae9372a55dbc9f42ee6ea7a8e53e5687a368b26217ea957464a04bd9b88aaaa8294a45e2cbb24e8eded2ba488aaed8b5ed074112966a7a2f4bb82946a718a5d8bb1da8e454974c49a3892b53b0c20a816b5492f682506a61024fcfc979488f4a63b25) (br 100 (br 98 (k 3 6 0x54d4d455172fcdb) (br 138 (br 149 (k 1 1 0x147) (k 5 15 0x2ba6194f294e5375644df07415ec9bd8d57051d066f4f51c5254594acaa6a82b1a8e9bc6d0f)) (k 4 6 0x4fc6da5ca514e4e9124b96729))) (k 7 12 0x8d95a992a456942549132914252912bb4546d97e53d1720c535298bcdc8ec95421168ba8512147a7c451d4a49f94b1723aa7548bb4dcc3116669b63b93720d52a526e6690669a24429227b4cb1451d3a669761871531443aed5236c873354e14a44a5259aec0fa5246a9c448f6c54caf42a58a8a976454bb4468251d293e8c52ee2e0892054a1c566bb31532d5)))
(br 66
(br 108 (k 7 14 0x22c7faed1b09d3d8c32dcff27c8f2cd1630cb98d976a304ea4cb39588f3fc4324d168d976bf131294bb2c8a5228a5474c93689f5eb344fd1b10f318893749d312849ba369a4c481a0cf42dcd32ecb32fc95ac2b894238a74cd2c8cd2e445ae8cd2fcb33688dae4bb40893acc8da8e95cfd694557b05) (br 100 (k 5 11 0xa52744ea24972cc9b97b36d6b46e82aca9a95921a3c5454a2e5f9b6c5) (k 7 15 0x112bb2bc9bacd330891dca321d7659aa4a11528b85492edb1acbf889026aa3a92b14ad18522f695d92162ae4538bb2d2a74498a26646a9ca0c54c514a9890ebb5491730c99488c55caf41f532388f2262bb4489914a46aed425c8bb284691e493224b99e8a12e5312ee664c4569424c973114758acd)))
(br 55
(br 109
(k 7 14 0xa12dcad334d51436092e43d17a888bcdd454b531b7b1462a9c928b4d75255066e50e2e87a362828bd0e4e2feb1cdd435bd2743ea7292d2225696695a25daa16f5fcbf9ba86a9a9ebb24ca1aa6c560cf422e93a6ea7aed7724cc5608c1316633324aa0a6687a3715)
(br 149
(k 6 12 0x1334546a95a4dd45495b24dd25629454dd41999493fcabcde5255d678aafd471768a89d30453af48aa95b2253494dd25629ab05030a9ca7cde8e2f4d582a8321)
(br 141 (br 97 (k 3 5 0x1bb2b4c92f5a3) (br 105 (k 4 10 0x9f60a86a72aea3adcaf2b4bd324d9) (br 93 (k 6 15 0x87a0a52811130523429d458290ebd444a11fe88912a52a45eab45fb649b8adc8915194ff44b344de82b5952d5) (k 6 10 0xae3fca4d913735c546cd1cb9b3c15c6b1fd694c65251e2a495b218cff5ac5bd825e95e7f9ed4e83)))) (br 189 (k 7 15 0xfc2b28eb28cd6ca7a166cf4f6868786ca7b4f50e2e3151529c5395e304b264a4cb39b9ec2c74353cb7b5e3371ea79ed579b8912b4a12a4c53650206b2fcb3a08cfa396382a3ac12844398aa90d620c6b29d0ebd4e85994e3dcdd477f899182a8a429d2948d1846917a7110e82862810874e92e4999a52a25112a5aabb) (br 205 (k 5 10 0xbf21ca69fe6a89d15cff364d55f8948ae9b9fe6a91c949fe6aa259a4dc67d0d0ebb) (br 181 (k 6 14 0x3349ca5a9eac71755c5be9eb2afe9ec9c9ed1c9e85d94e5796e8314c4b5ccb316c6bb3ccc8299a9e8a29ab054f4569aabf3357743) (k 8 15 0x19da71ecb7c1cdd7343ca7ae72726f4729e8bb265bd4c05cc15fccf3560a668913557f431614dca13fca92b25ea9a7fb149b952d59088354d252baa6a6292cdd1716f5e95a609aa67d0e0a1529d15cff16652912d53657e1539ba1f572a65ed0d0e2f4c88c544ca5453fcd566eecd598a4cd47948a1a663b2a5aaa298319d572dd4312c7b9b94317ea7cdc9ba2f7f526a651dffdb1639b9feab937a98ffa789bc850526ecda38878796349c29d4e2e55da72de67cb)))))))
(br 176
(br 163
(k 8 15 0x183591ab2114eb2c145eb3466a0a51f2c3a899a9e53986bd5489faa4bb6289fccd411f5aa22b410b7adca350e6ea4cccc3608c564b6c4dc3b5253f998c5539864ccc35de6c6da624e49f36ccd9f83e91705334db30e4e5cd4359cdb99dac5fc1f4a744d757994986a2a86a08acaba61a4eb6acf299f8a9575419ba431b18a6a8c5454d52ef3e354bd17ad926ec109f53ae4d32ee0a1aacd2ef0614fc74dece618bd534c9356432b)
(br 153
(br 149 (k 5 12 0x157bb91ea1a624c63abf0d55fd043157f11044a2a98ca52630592b59762ee3a88b3521) (br 109 (k 4 10 0x2533f0bb24daa32aaa9298ac128b3128315) (br 93 (k 5 15 0x16b1ab5924d110aca04d52346ac754f60972279b23fa8c6a97a5ba22cd11d3552688afd21) (k 6 15 0x55d4f27ea78d54451d4954633aae5bddc16f0f94a235311e33c5c438d645c8ea226c9aa8b51949355252e5435f91d66dac47543b5aa64fe5290eac2ae47ca55343d1d45f169be6d7b))))
(br 138 (k 6 14 0x4a53949453d4d4170636e82b1941bdcdc366b9cfd5d30d4114f6758e525654192a6f1b29a94c3c4fd3154549949aa18a4e9aa60c169b2b) (br 148 (k 7 15 0xdb3245694932512cd282a9aa2a4937bb99ea68ab65614305b645cc35f8a766b1466cdb9faa21b24594f3f69d5354549aeaf213ad92bac1a08c8cfd870522e14ecacad7f62c95db4db3166dd4e7e282abcacdb54e6f2513f6d97695a2ed5) (br 108 (k 5 9 0x414c9535112fab8a9aa094582a237926e92a7216660a9b0595d94a0a2e5164a9ba636f) (br 103 (br 168 (k 3 6 0x4154d3251d46d11) (br 188 (k 2 2 0x29d25) (k 6 15 0x59493a429c85c69ea1a1f6fb5b567b66c9fb365b62c5ce4ea9a8650e2ebb22c9faa71b17b5ad6f93a2e8daa783))) (k 5 11 0x14d20ac10bd3554245d825c98692992314d52e4c94e8c12e5113254f51)))))))
(br 44
(br 187
(br 109 (k 5 7 0x1526196e5ea9c53933495824dd254cd9ac524a4de6715) (br 141 (k 5 10 0x27d7f62a9c7f2bca3b3c9499e5b9474dd15669aa6ca8c2bd4ed3316c3) (br 149 (k 5 12 0x69acaa3a2a5698a609ab05145415b262a2abf1aa7fc84514ff35516cd) (br 189 (k 3 6 0xa7454b39ba1e7b) (k 7 15 0xc192667ca51d5cd2d07151a4aa78ce33521ab9255bcccc19264a4672de67370a79aaa3b3c3cbf8cf1727e8ba8e5ccb399867cfc9fc5c5197e669ab3351cd64cd4768c5199a4cd826b1d8d928e99a2c976b22e9b99e26ea319d572de662df3f45cd555d4732333b5ac6a196c33e7e6752547557486668b933b5e6c564cd7f9aa7b)))))
(br 198
(br 106 (k 6 15 0x1f5171845993d4cccf60a64cd314bd0cf6096e5d98a4e97a812341f53345d8211d608a349664bda0a242ccfb11166a6a2a62b246693aa12564aee618adb5ecbb4ae8ea9) (k 7 14 0x13ac12a48d2b4bd364568fa669825ec542e8bf6497ab39b6909412f62a7509945ca7454cf5e8ea4695a1769495a9966853a748bb35b3052da82a3a5ac7b5ed1b36d2164851a0a9ea74ad6c8c14559b2525a9297690a5608be160ac11324594e8ba9f4d1b63da573f4566e304972573f33d3a0ff4cd654d324bd30acc986a4c4636c5))
(br 231
(br 209 (k 7 14 0x51c8b66d7b14741582509525697abb4ac959b62cd154fec661702aca4e98cdc2be5690a5a29b374b5254fd15ac92d4aec614930d8b473664e98c6c28576699056c952649154959a22250d351533d8b291765e99a4dd3f4958a2cd319486dcdc98c6d0f8a89bc148aafc94b35316cbfc53d1762a7e2cd3f9994d9496b45d336787d4ce2ad5) (k 8 15 0x284890ff4957667a64a914a4eb0a4ad2753585b2a4a27492c6d9e275259983a99f415f559535058ab0450902449222ed522753349ccf4caf4276669282cd4e4ed15259499e257472434d4a62ac926e99892d156f3fed6bd8f64a4813fd7614a509828ec149ba4acd958a730d251154154e929b636d91fe8d93a45d054451d609175257f1324597c8bcdc9ea9cc3a69298a99ec51824f53f33d154cd0627e94a2a3ed247622a83bf911286da455334a66e264b6a528ecccbe19f334a4e2d5))
(br 209 (br 106 (k 5 10 0x132c55bd7950496b3c9ca571514288ca494c5c61593454a95d9156da5733) (k 8 15 0x99a2c6294e8ab6ca39a72b2ecb4a7e98a2a8112d45d4750d27b5af6958be8ea40a0ac128443aa4ad2f5769d0c5454bf6db166c9760bf415825eaed3b6f0aea83599ba5a92a569f8a3cad214b6da14930d8b473664e98c6c285766991b2ed2b6c952564bf36d2b649154959a2dcb1c6cbb4acdb62ca48285f99b2b5bd3f628c543ccd5d8c53365236d3f252a0a631b43e2a4fd43177392f73713f8297f2b4c5b2ff)) (br 152 (k 5 8 0x266a88ca56a7a9917644aa299a2ac10cd4754a3aa2ad9) (br 138 (k 5 9 0x14728f652f55935490d3460c143652250aa32920a5f9214cd826a97b41) (br 159 (k 6 12 0x1866697ed916ba2a4ac9266a3b0467af294b54669823fd45b59ac7b0d594a4a9bc6c6697e4a60b2b0a92dcc32f54edb) (br 166 (k 6 10 0x415714844ad8a1aadb5120a4858a64937485276697b472829cb3c8da3a93947546564dd2766b6450aa2b2a826aca44858a484a16a951505b33d) (br 103 (k 6 15 0x64d8528288a0a5e9b266905444a96aa52bb3165b316d5a8e6b1ec4153a6a8f77b30a6a947d7dacaba8650e8f1b) (k 6 10 0x11d18a6497b475953d13988ae250a4ad91b2569925eaccb28a5c2a0a525794955d5658a5950549495b16a2594c53551d1aa8ee1525998bf615b2c1))))))))))
(br 187
(br 33
(k 7 15 0x376c1a4cc308c53890d0da719d572fd2613e578eecd3d8a3d5d8659cac6195759afe6b13764cff3d97e13abf486ae8b09f5398351cbf9fea74599e3152e5cd6e256ff33d3f61c6c4c5332a4cd62a8e4cd4e4dd3f4ce2adb)
(br 0
(br 22 (k 7 15 0x9330cb3093a8adeb2a2aa3a676b28e4ced7ab66c69e2c13257b3521498cd485a629cd959cac5953351e8aa99aa7f8c51495bad6aba433351c7fa0a43a9e5633c9999f6b21e9bdfc99a5687d5c33d375fa0a90afe6709f2bd2543e6682adf168b0c52bd4e15ea715ea9a8ecf459871b1374958a4ce2a13c972bd4edb) (br 109 (k 4 6 0x26e9299ac528261a4a99c54a7) (k 7 15 0x9d3146ca2e930892cd4654eae4fd0f5bccc99a1e8bb3c5456f4567e1ad538b86b5ce66a3dac55e668ba9e9b845cfd1751d33b5ac65b09f95e87ccc8bb3f179b50c669394c5b262a2aa39ec51d3743cf699dec29c9916caf0766aa2cd3668a760d1551e0a4ce42475112e4458e69095e9304f5be0d7f2b1b267a8e5395e2fea72bcb9aa6cf19e9bd1d16698cf62d871b)))
(br 11 (br 109 (k 4 7 0x16e549254b99ac52de49a8e99c544f9fea7) (br 141 (k 5 11 0x12953a4b3f27e57d9d534dd4709f5fd4e27d37a38be5797354d4767a2c2bd4ed328e67b16c3) (br 149 (k 6 11 0xa94555e2d8ce15e1dca4a3cdcd5459a6cd12953b068a88b17d4f3fe8f0522a99c848ea22619722cc6322c732bd2627e27adf06bf) (k 7 15 0x1ab9fd4c6a98a8aa6f8343d17087518ce4fd0f5b953abccc99a1e8bb3c5451525b6f9f92d54e2e2ce6b19b7399a8f6b0b755e668ba9e9b88aadf3f45d474ced6b196c998d193e90ccc87a2ecfc5e6d431aa4e5316c95750ccd629258aa8e7b0b7d0c6cd3d1551d3743cf77b)))) (br 109 (k 5 8 0x50cb2a9253d179ba4a66b143368eb2a66a726e5066715) (br 141 (k 5 11 0x408c6bf93e57a9c1fea765d4733d9a1b2a765c7f51ccf8290e90a2cc3) (k 7 15 0x10f4dc414cda889fa1f4f50edeb2a2aa3a676b28e45d6354d474ced7ab2d79b26696a2e879a78b17e274731fcaf0b72be6647541929321cc54abd4ecd4852622acd485a617ed959caca99fe9b8af2fd21bf8bf484ce5b5252226aaa6a7ccd0fab8bf43c9ba4a87ccd055b887484949b28a91d99a8e3fd4eb731ea79fe5f8f7930bf41547949aaa2d5e565650520aaca748128f53266d528e87bfed68b))))))
(br 33
(br 220 (k 8 15 0x3644399acf45417aaf3fe0a337433fd3745d0e2a4631dd7e66aecd5b2643d17bda666b16eabb26cdae68b17e90a0a4155549515669376297a4a5156acacae8c565579538d5364bda0a4a4ad871b1524b88931533608c598a7e4dd0f4fd3365e2adb18a6c99e8a849d5e7fc143328687a2e870a19b5263bafc5ee6ea0a4ea38eecd5d8c36ad930f6c19877b4ccd649d0f458949fe6ac14870bbabb26a1afcd3b26cd958c550467a6467887cdb662ef06a727f2528ec38d894a8ec2926628b799b04a8a8e9494f4d2673121e99c55b7a3) (br 209 (br 109 (k 6 13 0xa6cdd391aa39a375129c7fa3653d1c504a74968687a2e5a5315366ec18a1c9d678da8f290b73158298ccc9babe87a6715) (br 141 (br 97 (k 4 5 0x4ad2759c366ce95cfd47) (br 93 (k 3 3 0x29495bfccf) (k 6 15 0x95a6eb3e0d971fea751ccf72ca3eccc1a5619f83b9b963312c29f3619a0c18a4e92e6ca0d3e3f99e7b13e5b94ed3))) (k 7 15 0x1b267d0c6cc9c8acdc2a52745daa9b9727f88ba4eaf1aa8bb3cff828af29c7fa4c776682fabf4343d17438871b250cda9324e775faec61b56c9827e6e939ed8330ef6999acc9ae687a2c0cdbb499a664d5f459930fda726e5e9ab571294997743828d39ef064cd0e535413fe420fe5dd5d9350d7f2b))) (k 8 15 0xc1cdd1743c9ba8e5beac87e4c1529344490a0547ddd0c9089e3fd9b7321e8bf2c8b8a749686c18c3b9e6c314bd3560a1829f2bca91dc47a2c3b97abb34d9a1aa61c44356861dd1e93326a1bfd7e1ab475354190cac4dd2751eae45cce3556f4de8650d4f51d3714f4d25c49d2db79aacf454f617aafb04a3e1453d351595dec458f65d9062fcbb2f483a093f5072a415152b2a6992c5ae95d5c521bc830652a0bfd279297f257274fd4761c6c5ba36a7a6626ea7e0d332988bdfc99d249997662cdd2529e8650d3767d2772dbb29fab66d9346d7b418ad29caf4ccd6db)))
(br 106 (k 6 9 0x147998b3a0a2f49132b899a4e91465532669925c943210c11451250972bd0c52ed156d8cf6690ea9) (br 102 (k 6 14 0x7faa57129acab12beae20c1228ba90a64a9226b28eb145c450af54ea0a2e56c145c9ff552ba60a42c2ad267c942255e5ad2b5495b15) (br 108 (k 5 9 0x555251553a97a62a2a92afc94cf422ac54091a5eabb05) (br 100 (k 4 6 0x2fc5f9ad7b46d21182db) (br 94 (k 4 6 0x90994bf14e679730526267b145398715) (k 7 15 0x891c436d3d3aa42c2a4a2362a7d0408d2b8c14db2654e0ff4c9028eb04974f91d57b14929128285fa651d62a744858aa107d475313aa2a36d212fd1d62aa4504516da7a5f91a82a222fd0562ab482952414a94858ab9)))))))))))))
(br 141
(br 109
(br 98 (k 7 14 0x558b24296e5294e991e489116a1147a6a2a29533454b3a5e9ba2a9990f4628e8b22aa3b0c9bccc4ba9ec24c49991661b2ca3a7e458a69997f61a9c53a9aa3cdeee0bf3f4548942aa42853729e9a5352e594895854a8a98d58662bb083525374c8fa45a4a999372faa2a9a9fa2b4113229dad2512faca8b332c848a62b732cbb25c48a62a12b71a495334dccb2deee1d54d24b29416c2c1) (br 93 (br 102 (k 5 10 0xc1454c29aa52a628aa242acbe418e29b8af28d8298a2a7324e7fa1e47) (k 7 15 0x24aa2a64949d511109a6a0a88a346152919505448f699822eca39912a12a4af608a14ba622a62abd0c12a6cab090a44a941867f862d0ad36511c89608c328e2a98ab422444a5d3211299989028aa2228c4a4fa3292eaf6084c90b652048952941265334248aa9d52d5)) (k 7 12 0x2d3654145352b4c53fa096d4fd3199b541d4975494a2ac4cadd9a4a53358c2659aa3578971525094ab72ac51abdaa4ccaf11299a62a94a57aa70e62822366653986bd548ad224a75182f54e3aaa59a13338a8298aa5aa0a961d1d6f4cc3e8b2379fc416c23f8cb21b1a3795c153293fd2f414ea6102bca66ad1d414be66419ac5ad5d45883378d53e9474a52f99a258315)))
(br 94
(br 97 (k 7 13 0x14ea925c9134cc118a68d1f2154a8a96d55447d4b494fca4e2c9f2f22a628d918298c7d334565e5d0e6189652965e364bb6727e19e60a05591bd15978a9a7f59949291eece87176c0952428bb29d422eca94c4912858a050a5ca9a394a7fa746293ad35cc84544d95052f608f647cd94a67e2b59e32d4a3662b0518a8f8a967a623d8a120d258a84db3c7b455b2bf) (br 105 (k 6 12 0x3644a59a90a5f331338fa82b59331ec7347d3a12e832d699ae48f4dc9f628a6a6238d4d695da641fe56b0569285769998a6ca2b2503acbe3e98a66415b309) (br 101 (br 130 (k 3 4 0x494a7424b9) (k 6 15 0x16e5694a8b282679bca7494a6a5c912e50927450d636068e7fc84274bba0a52872664568292a123fd095d8a3a664b2354ecd)) (k 8 14 0xd9062a3ea9334d99994c4e9316cc246c93a4ba9ca9a864184fe3e9d2e69bb3e124850510550d9e7320d63538d91b353424a19287319ccd19e538c6af4ca6c8f94e1b2caa4e46e0d062ba53e0c95dac8494e63b194724b291fc38a4acf29241a12caabb1fa995315cc1a8f41121a3a5297923335752519aa113a929b30929d568b31e5bc6bac92b7fa825cc8758d33292989492161220eba33e67530d653a832b97844b22b2a1253a8299cbc4cecab1d1c98a1292bfe421823da628a99e730ea529aa8aa24196827fe459a48423f435a6ba95925a9b0420d8297294a094f1533e0abb))))
(br 144
(br 64
(k 7 13 0x2668e7fa9408952a64c1a3942187594ce5ec527e678bb4943aa4a9d0ca3ea945d9a6bbb15834117619623a9582849430518a51d2f52892b160a42ae2b90c527e752268ea993fa0a5e6099ec901f4a55db053f182cfa088b32cbb33e1233cbb32e66d5)
(br 84 (br 100 (k 4 6 0x18a3054ec318acb14e4294aa319697946cf) (k 7 15 0x9e8c332d3aa50b2aed4a755544d9760cf65583acaef47529fe2baacd259132ca7a685954d5dd4b936a48b2868229a99145413ab14628c552b34998d2b8ae43075958e8ecab0e51e1251d4ea683794abb98acf4fc5db054d4f6822751f315fed5)) (br 59 (k 4 9 0x2ec116ab304d330d32c52e450972d5) (br 54 (k 5 9 0x6097262d64d50a7519a6c9212aed3464cbc6693a5d99e629ab05) (br 49 (k 5 14 0xdab159a519766195e53a64a10ea3eb04b919ec919ed5) (br 44 (k 5 13 0x1a69903fc8733d4a82aec62b2ca345b0457509a68c52eccf82b34528ea42a4a6299ec9176d5) (br 69 (k 6 15 0x4144d5da252533d32cd1f49d19a4ea841f582a5098aecc326d324153150b1426ca34c942d514665986c9) (k 5 8 0x3553a67a8c5393ad326c12e4293a9962972285aaab))))))))
(br 149
(br 79 (k 6 10 0x2a6a18b65793125d155588b25d96292c54551f2868fa9da6cd15a5c96e6099614ec569c1447e8645666bf) (br 105 (k 0 0 0x0) (br 64 (k 4 7 0x111141b1956a98c961cbc5295a5b996609ab05) (br 59 (k 5 8 0x31499aec9b18ac332c304c52e65e314b93057e26c8966996a9) (k 8 15 0x18a733546688aa4b495c55d39aec29ec61994957525a9a6ccb09d295b24c95a64aba52582c319a30d7f331fe2ac8b26c62972c35f8ab26caed4c524a56c95a5c99262b0e5e29c6caac53a6d9aa908914e1accd2fc875d9cd334586ca2a62cbd05192bf61899a4acd65964136449fe8b32cbb6694154cc3978c5304d58298c4bd332fd762fc28499574e6bb4942eed6aea4b534cd16176cd2dcbf24ac5355434d9966d)))))
(br 84
(br 169
(k 6 11 0x96dad8723e97a8f330c54ca52c125e61a5249e82998d584a8acf28247ed684d35690c55b545356524265e2d6aec454d2f26aca63e22d09504b6a6ccbb98ff426873f)
(br 174
(k 6 13 0x14b1559428e2a529776f14652a7d5529297a7a4cacaa6868c9ba0b02b0d249f528b7d249f32e52c518ab90755353f29485519554fc856184591a5290aa365b245c8eaaa94a5551232d8acd)
(br 179
(k 5 10 0x4558722b33424b9a86266a3a52a7267153654625f33265564cd314a5873f)
(br 184
(k 6 10 0xb733caf21cbb0cf29d46978cf5fb249fab4b916d8a92f528a326cc39fb642e73f4ce2a538a32e59e55996cd)
(br 189 (k 6 9 0x28e9ea5f41282a3a5f3314699dac6aa8b090a597a5a4be66c313330eb260e82a6a8e7f8a35a54d5fcb4dce5f3f) (br 194 (k 6 12 0x4f68eaba5ec31475366e61a5e96dacc1afab28c0d668e94a5f3342417dc1b2ac52d73dac933a38b5ae71f5bd47a69fe555595365e565735bd69586533f) (br 199 (k 5 9 0x137b9ac6a19739fd0423e9b41976b1dad0923ea197e43a5a9793d3fd4151ca0992cb4be7ec3) (br 204 (k 6 13 0xcd454c5186b5a66849dc3352fd18a52b4a2aaa2c58d5750d4762d813fe82b591599a129f1755f54dabadeb68c3b4941aa947536c33f) (br 209 (k 7 13 0x5051125ac55d4518a360b544b57567a956528eb58c19794b93137a0986b5a134d2668f94793a6f155a499933b996b25242a2b592eb612b2a6a3e88a5f555a5463fe862fd7317e6c912a350d360bf62972609cd91618d528d7526684b35973f) (br 159 (br 97 (k 4 8 0x1113254118a56992609739118a5c98273146cb) (k 6 15 0x1094cc106b9afecde1d6b53961a08a74ca12585492e53747d7355666a31295e4ff539564a55599a13431926685fe0d06324ad51a869b146a091151d3d99a12cb)) (k 6 12 0x4bc14a592848d354ad324d92892faaa2c534b9b3c939fea3a6f15a08a34b6d611f67a8cab28f1599a129f)))))))))))
(br 105 (k 5 10 0x292a74cd25264aca7a82b14a38a5998a71865229d338f8ea8a912cd14666b249e9468290ad9) (k 7 15 0x398b94894257b349d3644553a428bf2254a3e864ccc64c947d4255a265091f5aa15acf2259a335724a5552156b29553444308fb4129325425b2a318a6c89d2147d294ad3345f8fad50ab6690ad951a2c2a7334f58250525424ab354b9518a766b2c20c39d4d436695e9b)))))))
(br 149
(br 135 (k 7 12 0x9d1fe94aec92972c54546097a6285dbfcb96c965655852e4c549455b565229d6d4962b2f1b28aa3e23c9723e8aaac65a3e97a4c9b54b346a865b548b94549652cd49aa23053328a5eca494952d5252cd5d9334a55122e94aca60aa2cb4958a293295362adb) (br 127 (k 7 12 0x33abeb99529324282b0c4bcbf48491284a524292ae6a22a32f485055eacc3352f1ac619fe521825eaccc34588b30e8e6ccfc1867f9492929ea4a8aa0b04459b67b1b26a9525e9b74d17a3788b364bd414db61865a2cdb49a94545325094a54a52569295c9295eacd7763) (br 139 (k 7 13 0xbf36cab3145154fa18a5c198641497a0a66c7c13e5e315b65f99b5119a5fb64629aaa2ca6c6bb057accc15a4536bb6318a6ca3f7b167399791f31444ca59a514a4953a2c7e0ad311f1ccd32bcab2ed9a15e61996c16d8c15f8af21c9f47ca4ada9bafd673317e20ab32acbb67d83335b23366727) (k 8 15 0xb351c96c742f7268ad3d450c122d66618cb668b35fa423fcfc66a0ab5a2218b4a4d5b68a95acc35c84f53cbc66c4457d2954ebaa2af261c1577631564a4ab4597a50d5328f7b2bb634545b986a1cfe0a314b92a6a7b36ea1974753553908a7d4d730e22f97253d8d7b97b4c599765dd6b57d9aa9a433320a579b66697e494ab0db60a9b372e45497666b2cc324ad194d9bde58a20ac32ac57aec5d986bf2cd3a2cc2ecab5cada65c1432e8f213363e2fc6db04444c15fabea98dba3e142f51fb69965ccc4173112f462d066236ccb60b3460b0a98c8666444ab30cbb14f50450ecb2547d66558bd61c14cd6c836cc35e99253daa82d1ca3d362b27))))
(br 153
(br 143
(br 142
(k 5 12 0xbf1455570a34eee14666b2d8267c5c376cb66cab5ed6b5beb22d6c1356ea29ea8aaacb6697f3f)
(br 151 (k 7 15 0x25c16f6dcfb2f535bf26c2ab2b30d7b26c1286cf8b853b56420a52feda5397133e9229e2ed5365662a652ab2b330452b3c18271b694ed55eaec2cc5e98a1b36d53d02a4b76bb326d794661b2f6ba98213936156660af51130ce6364c144732304cf28f168b16667aad15) (br 139 (br 93 (k 5 7 0x17e27183af183930bf6a9b2ac97ab31aa5eab2564bf336d69ba86cf) (br 181 (k 4 9 0x5ca8c2e4c15654666b2c9e97e669468b2ac7f) (br 85 (k 4 9 0x5e9ab3f33ca569c6c9a66722ca3) (br 189 (k 4 7 0x2a54639aa633d3f458ad2e4c533526cb) (br 205 (k 0 0 0x0) (k 5 15 0x6684294a9bb241f0ec57274b9172d53354662dab30c9e94666aaab8d4d5f4595f62ce6cb)))))) (k 5 10 0x1573f13c7933552cb34cbb2b2a285dcf575156bf566a6304c9ae85d956d532692b3))))
(br 135 (k 8 14 0x524c520cab14615653a133f5759a9eb2c22294a1d826caec4598227e60cf428c7960d64cd6583254acb33c65b0586106c5b46a194359d4666b045199acf5dc5c6a9292a68bb3653b565e3556e54d170c5cbea6d53657610997a7ad95593d2ec6b304c928d96b31562ad17b58a991e8aa52c322a2dd5959aacd39791750c609092959e8acbd762ed9a22ecd65af4bb9828a876598b3305290c1a0c5596545553896151529a4a4a08964582a485328cd559a62bb28315316ce5ed515752555494d245da2a62a5f67d19152ecb328a94a2acb272710cd2f4c594d26e61826aa4c3059692b14a4a4a4b94a98aee9edb) (br 139 (br 103 (k 6 14 0xa928cab0a94e4c5ace2b2d72745acc0a96a9726c93e5e5f8b9668832cd46d192169c59a8e6e5ad934dd674be86bb0e63067a4dd3f5bd439097611ac12a46dd1d60a94ad35546cb) (br 159 (k 7 11 0xd318b69aad7b12f28d7e578a34bda68b25e5187328d56c30cd2f87e2df5913e5eb3521698b633973484cd18a4e94e4f0d56689f3745893274a713d46cb1aa4dc59b54bd539264dd8a24c6497aa731686db) (br 96 (k 7 15 0x484a3c9a123795e50d6b5f88ee5d6762c594265e172bf4bf5e2fc6697e6f58742bb03f1fd76d330c346a1aec93316922ecc55de6edb0cec3a4ea183749d3e19d27478de274c529c5d94e69b46b99bc6694693a7edecb) (br 187 (k 6 12 0x13d35abc49afd6fb5956b330c2cca35398adb14624cc561ebe27c8fb7b2c2ad666995f19c8f5bd9689) (k 7 15 0x2bc8f5bc9f2fc5e9926ca142f50a2d19643197a31922ecd35c9b3610bf5d9264f916659bc6a9422ecab17aa14e94a539225495a2eccb2f4ab5c92615e549a645996a76482fd6fc2dac5faecab6cacc354b95d9566d96f65a3a176459966d9bc3f57c6c972af17a5495a649b2bf27d6689))))) (k 8 13 0x176a3156bf29ed1cbc1175397956668cd5d8cd65af4454bd5d9593353d6593d4f888afd3d5ec4e99e94cbc5f8cf51aec6caaccb59d244a53750d4926f8518b9360835537608ce93614bd185609525295a425856aaed6616d516535326e62996a1d05475c6625bcbf4bca0cde2adb0d52f5155d986559b6584b93543559e5eb2cab30cdba3865b045859655a6ecf4c6a6324c58d52957665b045d956619b665c545d9436598655b3e8321))))
(br 109
(br 138 (k 0 0 0x0) (br 161 (k 6 14 0x1375154d354ab64ea2c3aed294f53f1aa9294f45cc3145669aabb948bb32d259e9471fc25e52504cb9ea8ea90d54b97e33b044965e1bc7fb797e4969ebb62c9c538cd58e7a4a546ff) (k 7 15 0xa0a8a59ad329495394f44f5295d98b2f2533f182a7ad2988a4cbd0529292d1c65dbd8a324cd2f46f26d610a499696d3daabae8c7f0ce5b94f65a92c52ec5d54d51682ae9338b94c9c5754194cdc87a6e109a88cd4267b2f51ca8a8e9ecdd76ff)))
(br 105 (br 135 (k 5 8 0x2ec4e503431b36b58c8b12f58db260acc50d0e10c21ea6bb4a5159799abd) (br 127 (br 169 (k 6 15 0x27a96a631f4dca3813699284c1a8a8ebb978a498b2f6ca8619a82aec6b116a1decc9ade9b32cc38faf53f1369f0cb26c97a0a52972bb8fa7ab3) (k 3 4 0x9f996bd27ab3)) (br 151 (k 6 13 0x6c992336bb5bc84a9f7b2ad7b5326e109cdb56bb2ac2e69ed0deea72110930ea74917a20582a69372af26949669f9630d94a57a6197266da43257b4d1b25c956b5992b3084a0d432cd76c14fea717) (k 8 15 0xab09b2aebaa7d4c64acc668cd424c3536a6212cdb193f4c60abd2629f94da18c54fd4382c8447c5993e8fdbc3363ea8adf3f27f876581bc7fbfdbcce23e94b2cab3654629ebb26cab27a9495647c40a4ca765cfe8613f6293d4dd3f8f976cb36426cde2f9378f95e6723e609b2a313f4e63e53aca54cab2e4a79e87b4fdb247caf5dd0ef6136a30fd7f26e94b2c65ca7bd93f5592965d0ee629eb48be59ce52d4fd3729e4f67f43b588fce45995f3718b5ee3f3f4a42eefec989b2cd46b5d4ec717)))) (k 7 15 0x7f21e6725ca30274f7474f64e7f87b879477b21ea29fe3d9676b14747ccf93ac6ab8b32f61e51aac3345499a4fc45294267e18259a429e8bd82946c327b2520a9ea83099393d27ea9a8dfe1131f4a4a724c6ab3c4998a4152128d9f278b93d18b17524cd2f61ecb1215389ec15212a61247d4d33e2eab91793a1e21cc512949c41609529ea0a326c14398b1710ebd24e8fc8586bb))))))))
  · exact (br 108
(br 129
(br 152
(k 7 12 0xcf13746e1687a642fda14ee16bd14f52a922fd4f16432ab57a87d045e97d564b78d8992ce7516ebd858b3d2d574fd5b87ca413ea7d2ccd5d5595e8ad28d753a94f5294b4fd4f50e1f3513ea789dda46510ba5554a15c8b93990f1426294ab9be8cba86a8ab7571365694b678d8b9614bd2b6531d)
(br 160
(br 94 (k 6 12 0x1944a61e47a7e43d1da7a562dd7e4109b2557e95de414e413352a95a736120aa592b4a96445d4321e962946f4d4914a97ead) (br 74 (k 6 14 0x1464ba2a4c85b52966c31663bb3c245955b5591f5023a9594c89f26f4f4ad4ac108db054a4c88234ab4175021fe6e94a36bb14a1223ca36a52655acd1662659e60a2abf) (br 154 (k 5 8 0x24e8eb029ea842caf29f942a53342751b54e963257e66a7aad) (br 164 (k 6 13 0x2dcb34c92227eb72fd3a27a8160529475822fd927d0932c36b13260adcc93e89a75142cd0c34793a8da56a50eea7ac2958a52767a5923a8da526494aad) (br 214 (k 4 7 0x14f4ad3d19e5b99a649056122a5299aa1) (br 86 (k 1 1 0x13d) (br 34 (k 3 4 0x5844d10482a7a59) (k 7 15 0x167474b0c153d1425b8ea48856d6e7b25d3a30d4a2959e669922dd61324cf59852ac24c9434f4e5761f56160a0445482268b72ec91324c12c87482a7a4ad3d0c3529924c93a413822099b611665d99266a850231))))))))
(br 168 (k 8 15 0x322b4aaa4c992a9d94254c51c45120722b497a0e226c5cc564d643499a5c8b6e44c9d49852572a324b724f162dc1d6eea1c08c95a6b2a2ca4aaad2508ad2b6bf27e85aae87a6d2b5a6522d6adcfd5750ede4fd432af2b8d9295655fa2c74b596e6694a54d655ad29102b5d0eda5b56756d434e72a4fd37c5a7a5253dc0862cdd4b2a69bce53dac9972fe3a27e9d4f49fd85592b337a7c14a784a4a9465f99a28c52b24bf335b9d68ca99aa4d85a926d972fd4f82977415b9557029e8412ea649c4adde5b922e9bda4b9ac8bf335ad5663b35) (br 156 (k 7 12 0x5652941453e3a64a6ac3b624a5379f9354e93d69a846295a615429a9055f555194a14e86295a50ca4b9c39a78120aa48c55f485292bea750229262c16ca205adac9922b4389929d2057a13a50a52bcc14add666b61) (br 172 (k 7 12 0x53d3d082afd665dd4a19d1b67899e470a53eb64a54546e2a4144d97f91d0a44b28e6bd937c894349d331bc52cd4ee172a9ced272ee99aa74308662aab3723aaaa9335a78b91c5491f4c52557e4d5159eb041943d40860ab73b4dd3d8289d3344a8d2c15566a33c4e9334ab04975e89d13a409f4c564a2b61) (br 176 (k 6 11 0x26ac92569f93f9d99ac0a9e13a62ae5a933581187130512b9f881304b79e88dcfd534deee52ccd191d0b66bea6b0519f1b9dca555) (br 180 (k 5 8 0x11b22d4f2fa4ca6a648712e652c10b98ea6a1b4954d469a3781192c10ba8ee4652a1) (k 7 15 0x1050ccddecac2afab6a8b2905c91e9f1ceba9a9354ad3f27f772578b4ecaaabf4549e924748ea8a4bada9eca4a54572247535d8a8452932649a908238973652cb3b5b5354f4327634909faea76baa6ab6e86522caa519240a371dc8b0440ab64f60a5ad5f5566a6448adf4596b667c14526fa4ed3d82b0459d5dbbb0a1d49960a2a4f6b6a194e04475054d542c098379))))))))
(br 139
(br 105 (br 138 (k 4 7 0xaca726517a732b31b0a152aac566968da5729) (br 159 (k 5 11 0x26e64d43a797d32537b6d2cab26ea1dad4529f5328b1b2fe8fa9f3b) (br 96 (k 7 15 0x2a65fe776112a3c946ad33eb7a1f4f20b2b28a23b4546d0fac873274b9a48a5d6545a889512aa394e14a2aa2a494f51652a0f64a2a3abca52a0f2c858874f4a1255055d8a1e4d6f4b51b3985d9471b4a57530ef42553d4152f5d90585a564b5499d882a7cc32ed0f28e37af10faca5223eb7d2d6b46d533b84f93c3d184949735d2ed5a43d3b28345b093b95e842a76f64d4b2ee363989593c734e97369) (br 180 (k 5 9 0x9d2f49527c4d49550a82ac94b2eea2b313e2df4b4ed0b599ec6d) (k 7 15 0x2f470a549f296568ee4ec1bd2ec2958af23f8767c28f3e13a55c7c9fc3d2cb59499daa76f43f0a54549585415f485a578f0e1be9bc94b24a8cd7b21729bb84a2d8464a6b295079667c9ddbc4ae738743f7a0eea7a7a50aa2b0d4cc3ced2bd78a590fc2994a19dc3ca5e2752a51ab497caf42b3))))) (br 133 (k 7 14 0x14a6097ebb1ac6319e31aaca587d124c156ea6932a67314f60ad2ad97e22cbf67a0c5d8c63981ec854a932508a6a790e5faed078320a6792a1ecad578ac9ccbb2b2952fe4e458b3a4eaddfc7b273938796f43d2714c730fcdbade39a4f6ba5acca79852b52b53e1e5655e0a64faac3318c7320e3743) (k 8 15 0x51477a5a8cad956a9c9c55aa70f2f633a4ebb12f1fe4ea5a9e25f274fc635194f5ed3d458a32cca0a9696a736f2df8714160a6e8adec5c957275dcec304a51c3155daa6a189ca9e64c67bbc3c0cf6170a829cc9d6623c7f0a7599828ac3d7b0fe33a872714abb61cac33ca506314d9e4394abba9857b3ca54fcbf95e6797ebba19594a42960a54eb2b395ba5d84b3a965860a2f14c216b29a94a648bb45cf41754a509dcc7ab68acac2e53567a2abf618579654910ac34d467a2a609325ece152a54324b9208a52997b174ca810cd47a7e5f96f3da2a7727a4dd5359d435697e3ba7d471b)))
(br 89
(br 133 (br 149 (k 4 6 0x1414d4e121e5064f050ab93a5245976bf) (k 8 15 0x304ca4ab62a1d2d0515ebf2c2a79852b36153c9b4a89ba86651dd4f26e0a0e62eadc4c6c2c2dfd37a5899afe672bd4320a94aed7f5319e87b62b7a8643c8793e9b13ead21f6153ea654cbb50d7f671725e8b91e5671a6a19770521cee56471d48bd20a439dec210e82d8482d3c6d0fa75172bd299054d89b4a8ab2755a14b45a74ab5fd24648950eea7936a1c14bf138998a2a1d9c56d2c5098305176bf3a87314aab2e6f335)) (br 135 (k 6 14 0x4d5534f54f26c5253f4d53d5bb26a193f8ea5f332ecc594e4d97622cbba989496e97d4eb64be66d30b09833d256522a681274ab6652962e82979339a9292eeb9587023ae4aacf294d4c9a7a4f2b) (k 7 15 0x4151509e9375d49e0a296a1946acd24a5a873f4d4a9a5a9fa6aaec15a64bd2956d1d50cacab6a1d26128ac7c4154b47d094564e39916c317a64a6ab3a7e4d53f59e3a8aa53330b0aa7395a45da7b4182a2b2b)))
(br 94
(br 133 (k 7 15 0x12e5fd2c675bd1b43c4598c23c534b90f52aac29aec98976679827328a9c97e47d27a484d8a6ab91e9718c87d9cbfa9a0c399365f87354d358d8995787313e9b57696264af26d4f2b52b5dd0c43d5f2beee5fa622be2a0d74b19ebf4accd255162ace617e8b4194b33577332d695ace529099ab22c1825cd75315a62d753513e5da569629535438a53060ad3) (br 105 (k 6 14 0xaea7f1d4d42952a35aa643953a59292968ad1ece254879a8128a2a1d2c959fc6c608c12c33f8dc144c69e4da2b2f13e57a7e8acac14aab274b94fe864fe36a9a570f) (br 97 (k 7 15 0x17e51cee318a3cd57745af6172cf304a5a989b23cbfb384e9324dafd4b49d159fc6c8da2a27e67c6ec2a7cec33d3f2fe37334bc8da2a97cac4fe864a5474d53f8d9534fe671f136a99532ee9e999294be570f) (k 7 15 0x4d94113e9b9f84590f3133ca5306a71b13111e3f94e4f95ea533cc121e158c63395e2bd367b19e95982732a6529359f982838dd0c295158dccc4b6664a61e11f43ea68710e4aa3aa399a7159c13cd5378da56bb))))
(br 79 (br 133 (k 4 7 0x2ac8b24d3334c3052782a2a6697f2b) (br 149 (k 2 3 0x11534c93) (br 147 (k 4 8 0x2b2c1a92a326d9354d43) (br 153 (k 4 7 0x14628caf22d3d9f89ecfda71b) (br 141 (k 7 15 0x17e9e9a314e962b4c24299a4a53b8aa8d93192528ad20cbf8ed0c28ea5d245fc74af518a341cd44fd1f5246bedf6751d4c454814d5468b10255a861fcafa98e69b04aab5825799222ac12acaf15a43a7ac92de7ed3) (k 0 0 0x0)))))) (k 7 12 0x29e98a665a53169c3d270cf2e8408ba3ab3d31398d330cb90bf9894aa17083858693b06f71b1612fcbaa7af63987b49955998528eac169c2cabacec19a69997e14a60c149ab033d4be1e8d86092e52c3c4d582558cd5292f0b46d154a88ab0cbb1334ac2d2714a60a2b1b40cac21293b8636a7a76999a64bd4153cd328ea08a5b0d171b49e573f))))))
(br 112
(br 89
(br 133
(br 105 (br 58 (k 4 6 0x4ac3ba5682a439324315) (k 6 15 0x12e48a1d21414484ca3b95aa79539494b56d339ea2a959acab90c399565d934328ee1577f32e7a959424155a570774f49bd3d2b35984416568ba42a7)) (br 93 (br 95 (k 4 8 0x11736abb37425492de99bfca5a6729) (k 6 15 0xa12e45691a2b5221fead4c9595254a608775c97a2f6ba5be2e95a1c3b95d9e97a9593c2f5fe409732116f409534ae6e0e57305)) (br 87 (k 5 10 0x1cc1ccf6bf8cf2705fa427b5fc6793deca7287330b94a8f2aca4357) (k 6 15 0xc10ce27db71bcff19d8293adeab933a593673244a99565152154d82939532acffbdaae53e668b2d633927658c1484ff3a9575392697))))
(br 127 (br 149 (k 0 0 0x0) (br 73 (k 1 1 0x143) (k 5 15 0x12125e9baae5ad2f28cbd4d55d48557456666592d9daed430654f666ada7e65a86a7))) (k 7 13 0xb54cc2e53b829498eaec29576d3454518949731f33c9b9733b50d7627aa2a52b7d2d3b25ec98af5f6a6b5a869daecb5c55a661c5c5d94e29da72b12b32d21475094cd315d882a3a5faee3e17690a3f3b15a4a97264b2d336792b3262b27)))
(br 94
(br 93 (br 144 (k 2 2 0x4e509) (br 151 (k 4 9 0x5696e53b04972953145460a6709) (k 6 15 0x2355a870ad0adbeb225aa05353fd0f2906b45c4fa588112ce42349160c2494860a2b292491732843922c184dd443d413fd1f45d0e84a2b590a538974a1))) (k 6 12 0x14945e9690b4d331364b972c318290b2c528f65589512aa5d6c4a549b3a9731485a6294bf4855e29422d2a43ab4832bc4a95a90b2d830b07f69a66254c93a98634d43151865a95ea7))
(br 139
(k 8 14 0x49c39d2d434ec93cad1b23e8a94ec3045a86cf47d8685ad408156b2d9e3f860b2c7b53a2a186cf455372e6762d4c315a5296a348b59493264b3cb98da8c2fccf418e64db2695a8654d43498cf51abc24c45c2d822548b5389da9e7e2d4c32be2ad313206724caf40b3d5a508b92648d284da4a4a315a8d11a41ae4af29c9960849946b91471b07b29c9b21e8654450cf4754188d51a054a2962a15a53932c1454cf11b419a649a9516bb)
(br 144
(br 74 (k 6 12 0x650448599f7d166f25e459aca9284b04304af85a3e67ae45388da17796790b4aea29ead45a8d315) (br 69 (k 6 10 0x9fa2a9899eb516a993044cd0b32d2b7f8859975328d1e20ca38d8cf55a9429cbb33c754556a33d3271) (k 7 15 0x22a7d40ad4c12f2a4902a50d328d6a5f8c326d02609c4498e25a94627a53a565d94661ad50227d3f304fa4ad0ab914a1f582204c35a8bb30cc13892b4f49f5c9642fd6a27a815c9153e98c529726d0c1264c911b244a55d986b528d0277)))
(br 149 (k 6 13 0xaf8594e5db044f61697a0a4aa36a54fc3065264a7315216236a55da2a6d176770c36096a295768106995e93b047b456169f9fe4a6369f) (br 133 (k 0 0 0x0) (br 93 (k 0 0 0x0) (br 79 (br 141 (br 138 (k 1 1 0xc9) (k 5 15 0x26c5a80ec99e2cab50e7ead27f3d2fca1aa7271094f66b375191613f4dd4356956a365936cf)) (k 3 4 0x9fc7cff082cfe3ed3)) (k 5 11 0x43d274ec7fa3ecb0938f94ed30a332c9b6785a98257b3ca194821d375a95ecf5c8ea34a131b)))))))))
(br 100
(br 144
(br 98
(br 105 (k 4 5 0x42d1b1fea8c0c7fcfd15) (k 6 15 0x61c0d1b2168da06cf14a81da48dcfc85a0640dfe45a6f1514b50cbbccc93858415955342cff5045326d2b2d3598d8ff5a5518189d206ff8aa5c99a365f91b22ccf4fd154d92646ca533d1545e06af))
(br 92 (k 5 8 0xa7187771265393a9eda46998649a2f3f1fe3da5634caf85a3e49acc5784f8ee9d659262bd66cf) (br 62 (k 7 12 0xb7aef1b4acff49d09236938c1819673326693069a9d338dd1c8b9fe22c6327e3659c7c48899a06755a942538168db3aa2eb55297e5b85f95e5ab6c4793a8d9fe8b12e6596a5393a816086096a8116a53bfd670b) (br 44 (k 6 12 0x14e57a9432d6acf0a51d49d23d6a4090b1514e29499678fe1dc813a86da3c831a67740ca74e8a766b04564cd60adc3a9364c8ff5290ab3057c55094e8af528819b6a71859aa1) (br 38 (k 6 10 0x1829d2f4cd214811d43a89136d3a5e8cf2ce122d4bd2159b910756d99a304791d57a409046d9024e8c1454a75e8ea42966a1) (br 32 (k 7 11 0xd32bcbf40c42e0649a3e772f451d3a538778f8a718c779eb0499a3f3f136519262f4816591b81b3c34d2b42cff458ff4de061d4c629559334b56d903150778a92e609225e860ad29fa2a9d348459695ea76126688b40cbd1dd4aa1) (br 80 (k 5 9 0xb72fc5297a3099b0b1419bc54528ea5ea9c9308b1dd03608f626c774b834a04bd2462a9d) (k 7 15 0x81b3c5197e57c544e902c12cc5a97a04435a748548813365b6b7ad4a6a9d214aa5bd3754c8f0ce5fbfd4a1a69129485668a99670b216ff8490933637910a5ade93a069d13a66e35511d53d6089326ca31ed03bb93342c9326b036785ea9c52b3c93599093fe7f61))))))))
(br 132
(k 7 15 0x33c9d29c7fb2c5399e6994b4f616b309bb3d4653936859a69390b49d673510b33d365987fa1c796590b69af49381f48d2855e6593ec12f4bf182b50ce3c90a4b96ab38582f582a11427b127609953a46d4edb)
(br 160
(br 154 (k 5 9 0x46c27d46a195346e0659996cf0a1b3e374714b59d3dadab293927566d30b) (br 94 (k 6 12 0xb4afe25d3b292d2508c12cdb66697f0b216539b6819664bd423b89d5f8d356c544397e40d9a97b3ca190622f4b5652f6995ec5) (br 164 (k 7 13 0x3e9d48dca50b6090b6791b4a62a2747752c5c879298ba172b11b4b93d4a50ba593f9399a8ab6c4ec60c74914e94e2fd5330569858772fcad6785293aad8ac0c19e7d949423a95a1f4cf566a67f94ab3) (br 64 (k 7 14 0x2869ba769790b3164e7f93b8ea3657d7124d678ab6c36e1e8dcfcb091b42e2a0b8ab45920d46cb42d9e28d66127ccab4774f56175583171532cd43879437f9438d94385a2f2b19a25cb3858509ec973053a42d4e14556a8c5696acd678a10a1668eaa2ab62b03) (br 34 (k 5 8 0xa54546d8fa3cb053d10446e2e42e5633c792fd0b456062b56771) (br 44 (k 8 15 0x22a62b6c8715a2e8ea4293252a8d2f14f4f62a8599ec124e8b885a5d27455b636d5981904519b697a7a314d252a842b70b4a4a531449c55b60db45e76ada371551ccf518b354d2b9e9434ae5f71115305b658606598db2cca1dc503d488ab6c9f54f2e24edb4bd4b95a7bd518a52ae2236a55662a154a55b51d5088aa971710b4ba4ea5849a95598ab6c949598ac0c8218aa51f4c3c114346d4b8ba7e454c16d8db4bd3d52e57ad) (k 6 11 0x5e49eb0433d4a3a90a2921667a5271206a9a7e958c66d9044d13a6694aa10db24cb38aa16ad1b6c5)))))))
(br 156
(br 80 (k 5 9 0x10322e8fcfca545449acc2071525cb35199a8114e2fd3b351b65f99abd) (br 168 (k 7 13 0x13b6154d374a459a2aa4a042cca58592b8a8974545eacca55393715a12a3a2aca526679c453926678d48a91dbca9220695c553f25c53acce24d11f9f88ede5611c54a15e51a7aa724d668a99440d0bac94623e87a597e669593fe7ab92b2a98818ea8ec5) (br 176 (br 56 (k 4 10 0x12945d4747ccf3150b19e62abc5eb4ccd) (br 72 (k 4 6 0x1849d19a7d1045fb1424d665293a65) (k 7 15 0x17a659b69d043af6969eb4c40c8a9a89d0e8521a8caa327a45d1f9f8b90a47d4b99e14e67abca359a04308b9678d32bd8a010bdadad22fa7e5999e1486a6293f2ccca110cf2953a3152e565a65799a210c55a4cf4fe0633ca58b8c56d9042049d1a4795694a2b4521a882204fa4d4bd204ca51))) (k 7 13 0x1172f4b521c61a8cdb2fc8b9466db346149bac94628d7e6690b33d294549d2f47d17ec5c882949d334b93146371146cba969599a452e34918a5caf742910fa4e98a2e44ea1d3d15a328e2a4b6c5995aa48e25ca8c2b4712e61651b36e281))))
(br 168
(br 148 (k 7 15 0x45d0328699a062b3698da1c23e85d3d225c8ceaf5ad322d0b5aced255d8e90345eb2244b909d329831d564f34b14333e2e26c9f1d4b91dcb293ead818cf0915851aa759a8c8d93a2cd462751b60afc959462cda699cbc22b6d5645393b1d29345568bd5088aa758adb10b454b5409321543529d42142c1454ca5c93346d9ecd) (br 154 (k 3 6 0x99a2ea3a3f772df4f) (k 6 15 0x95c5d7b47e8b7157c8199b5362d2f51cb7a06aea2a66bfcaf9fea3a5f4f28e97d940f34b4bcdb2fd8a52e1632d0b8f8cb42d9f1d)))
(br 172
(br 96 (br 164 (br 56 (k 5 8 0x4b8e62fe06a5ca48daf693a96bad945697f790bd56a9e5f94b15) (br 44 (k 4 11 0x5eaca0a88a8e99a811a4539e4a51b6819667d) (br 38 (k 3 6 0xb308d1e5b659ab4bd) (br 32 (k 4 9 0x85a7a94a2adb18c771b65fa9e3bc0cbd) (k 6 15 0x19e40a2a5a99a612949d102529446da2a4e97a690fe792060c29d24db6114a7599f42284a1113a5e8d2528f2204db40cfa1d0ee4ea7a35))))) (k 6 11 0x7927499244489345e95a410b340c8a6e66a409f481a2eb8a6a33c912757a1943a2f46a209034d57145cfb611266796a6d8fa297355697a71)) (k 7 12 0x17acf2cd15137031a65196a710b315a62c54a53c93a22a71668323351b1156999a7130d24b291b8a93a2970314c9b2fd8a5c881b3d852065ec555b14e499723e97ab394843ee3032f5175744d8fa5f8bf6297349d0a44a3a16b295b45d8a184c5065992454a28ccb42d9e24d6633e7a26652cbf5b2068b97acf21e8ba168f99e49ace5361))
(br 176
(br 170 (k 0 0 0x0) (br 164 (k 7 15 0x46cff45c4fccf4e93b49d1d5a8b30c91d0411c4a18eca58242ed230cb35a4ba42d334a4f34b12933e06274cb47c8e973298b8cf29566a30c63b9861fe8eb053f818735997abf0b2b043d94a9d85a8e25d694fca5628ff4ed1d94b6c45d0f47d832cd3393aee7f9995c68b3d10f24e52a3a7a8f99ecd) (k 7 14 0x51c818e8cd329728d2d4ad3145693a3089ee95d523e85a36a5eb45cadb85408b491da5e1440eb4b223f3f14e49acc30b3c2d63ac1ae93b9aee48193f6d99352d759590343d1b4fd6fc294f4f53bb897d6349fa566de146deb5712c93f6c53b53e6b6519a2fcdb3354f9a8db28c7b334612ccb2a10598f31d24696b6859c74416d97e33d9abd)))
(br 180 (br 96 (k 5 7 0x25e6697f1f2562757f0b2369acf4204bd4d4e2bc8bd4d54329) (k 7 15 0x47d151723ea8b293346684ed14b91f4cdb889d1f70aae8d3334b35ea6a4753d4d45994b7133417e85d16e266c569242ca299b15d8a842bca325c9d33692334bf2b57a145334b9b8afa8ed24bd38e8417a7b4553a51b6242d9a25e30cb350e7a1c48551d1469146b9654678b585b36e281)) (br 184 (br 164 (k 7 13 0x5c99a8116a519726689d2e4691f4d3294cd50984172a330897ae56a51c819365eb3d9a710c5a292e5c99a28cb52e4a5334e27917e274b95191b34d9a97a446da5e9e86d97e97a7a6f21f7717b1fa289d4553d3484e8fb454891b3fc9d528a733d9ac1) (k 6 15 0x26a334db4d666b79a70b4bc8aa8a9ac0ca7c5cabaa6aeb4e5decb1b2bf1f15733e168f9458d94f8ae44ab8b2cce9e2a6aea6ccb1b74f47e8a9795d5be7a9ac3c19e9b47e8acea6b7d)) (br 96 (br 188 (k 6 13 0x9d528cfa2df53501960651ddd9a574314f4bdd4866ddd8b285492f45ed953548b2a13f4b43c5dc8212df68a2f6db29) (br 200 (k 5 11 0x4f555614913351b14a66d94aee854515aa299f7d23f1d) (k 8 15 0x7d4d53d2bae0a7ad88a5a3f454f482104fba915acc97a23a812f6ca9a9c43a866e857a9aa841f6debb967baabae08a10bf819666d9f45e9b6cd09de1d4b8d93aa5b297727423e8714ca1d8b336517ee0e355d5563a15a5fe359946c99a3694e148ba53755566a27456942d6c744ea9491be887e158d5542755ad48ff5fa569ed94a2a3a5dd875bebb2911d51447a955a4be56184551d4a52757e19e4ec7491268bd50df74349))) (k 8 15 0x27462666ba36cb3b28b3296fa166318ed2412e6dadb294e97e66af43e99a336928137a59b0a8ab922f53d4d4c213a5199a612cd1529599a490b33d1517e97b147d23735066d24812f6ca17a5098b49656fa45d99616ea11599204ccdd4469423e97b85a2866946812f6da4fcb2e157d5254f9aca5239118a47c629ec3099a48a5c57a9449acd438907da4aba9a98a329152f53517ab6a7ba1146578a298a614553a66802cc85196685afc66a6c8ae5d8548d254379)))))))))))
(br 96
(br 132
(br 109 (k 7 14 0xff0655253ab28fe5145dbfd4f5857a50d3f14d4f2fe3a09d5ee154f2fe6b332865d97ea7d1c21d5f9a88d8569d4fd2782cf49f97e8791b51d435d90f99a5e29e971ccbb7fca425c585464fb36665d8a5ca49acf61e5853d93a4ca29454a4825155b4c44d54521af64165b8532821852a3d3ca6195652851d5650526729b08a9c14cacd4a1ca67a2671b49d7f0b) (br 144 (k 6 9 0x1949513a9e90b3fd4f3acd432cd326e5fc6e3e5e475335655d9612fe1642d9f05176699865969eb096126542bd) (br 94 (k 7 15 0x12908269d3c772168da8606f4e8cf42d294c53240e147fa8f611a74fa9898d3c4e903859a8cb2cd4f9f9943b8d3a7ac2a112a8288fa16409fe8719f2f254ea1766594ea1a16ff23ef24d450b2c85d3c59a7e52ad) (k 7 14 0x4cc274cf5194f1b0af49d332fe167fa3646d3350cff24d466981c902102ad53cea9eaed290ea408a29d29e205434ce7a5255a5fc2c9e90282a9d2b3527a29f0b4f60a4dd334bc9998669c3e5215a9e9051d69e5fc2d3729ec2a7a5197f334bc99bfcb8a67279a885c7535a489acce7eb3))))
(br 144
(br 154 (k 6 10 0x10b2fc5fd4493a069dcf48fadebc99e99b4253c5aad3852fc95a8969b2d640e4695096a2a26516a329273d4088193e59a760ab9) (br 94 (k 6 10 0x14f5852b147b092b46e82b2d2445565a7ac359142539e43b959a4a54a789db090229cf26509da7a5699) (br 130 (k 7 15 0x5dec2c50c52769e95052df53a276a2b299427cdb4e89a489029899a47c2fd3a5299b59388b097f590650f6b2a53346d1d4b5bc9a4a121620441585771dd8ad0aca584774aef2254b0b16d27911b5fb0a9588dafd854aef229d312f2d0a54a797ec5ac85fa56c5b4a641952a598519329f40cd0ab22ca54b34e865276ca2ecd340c699dc41264699974f2ca85cad8ab9) (br 160 (k 7 13 0x67a94a14f4d3690fa2fc8597662d4c2c8929d3fd1b528beda555d499b492067f885a2ab2a8e592cb49216a3a2aa49a69e51d1b5fd64858ee42cff2b27fc6d7e217271de56237696845a63695dde7a99) (br 172 (br 64 (k 5 8 0x2e5311c5a913a8ae1426a2a532a226a2a6522a6293b61) (k 7 15 0x42d174b4b5594496847922e85a37512068ba5aa4ad20ee590e56a9d0f2b4b143cc548f99e09aa899428f7d328fab4a770a19e5da62652e47d0412e4ca3ea74c55f8c5135652769e9912d5a4b23c84953cbf19e654c9445f42d6553a3699a3e8cf45cca88b996fa28ad21dd6a9d13b51528bea762a69)) (k 6 13 0x9fbfd273225a942be96dbca641c83aa64c53fcb2bc94238da42d45ada57d0f479408421e43d5a58a50b421e4b55f4a14cd2427b3b3fd0b81841c0ccb28d3e194b55f502b9))))))
(br 152
(br 94 (k 7 15 0x1034fe3a9ad442c2b8c2d1547c8594f0521687a2a3bd04f3792068789bd3c87ab6a240e2a29cf3590f251d0b5062abcaa34910b34cdba78622dca7398a165865284cd4f8409fe8756485c152f142db348a11341d142579047725434e9e1a5964fab412414399945696e57a35412d4322c248c2c771964f9fc53cad30efeb4a9cf21dc532846550c2bd76a199f4f14ca428f293291d4a52abc8ee99) (br 89 (k 7 12 0x5a8eb4f11a4a4595a4533ad844f8d6bf0db948b2aca92ad172269424a881ca4595693293065ca4b94693212b29264593a840a0b291655abb050ab43aad452e06a4a365216b29acc544b494ad2acd852aa7) (br 109 (k 7 15 0x26e9f8e7034bc81c3c9baeeb3a9e4de36a3a1e23779939531cc93a5c2c356a9b2b0b9491a529298eccca88ff46eb2bc91da4882a823c92ead254408ea4b9965f8f24aad4b706d34a86521dc8da0abf4cb148594b54d4750d3b4bd034dd27266a1c2e9e42d33c8aec52682254290e4451a65315) (br 129 (k 7 15 0x10f0ca524b92671abcaa250d1b43e529db3c13f2956ac25aea2ada9ea70cf8eccc544b9a78cdb0949252935685b49caf0d653d3e8b5f84fd8456535a8d3c4fa9ebf4194f69c2c2663a1731d528815c49507740ae24ad657926485ab63bae60a083612fcad94b141727fa6b514de9e94aec2bab8d84ad1674695a5ae1422afe52236b25654b15) (k 5 8 0x11d5194aa0c6cd34144994624da620b79102a4a0b5123e584bf8da1f292522c9d52b35)))))
(br 164
(br 148
(br 160
(k 6 15 0x5eab4a10b2c5d15a5a5e85a56bba767fea4a79fe43d15bb9f434b5a4c94b4551b55c911a4ea46d57be9775ee049d93226579b297acd15f17ea7d9d8d19e50b1b61a58add854760636aba7f1d)
(br 190
(br 135 (k 5 12 0x4cd2b2366053536d59569595dec2c2a56b509d56a564ac695c98acb5945856f60696acacf4f) (br 133 (k 5 12 0xd20d93a3cab456d64956154f4ac8d8eabf2fedb) (br 141 (k 5 11 0xad8bfb3acab8957b0c749115dd0b26ade04b3a873b326c2d6545) (k 5 15 0x519856853f6997e6dd2c9faaf03056d2e069fb0a5fd0d474ec8b9b72b1a1a5a7eb7cbd33256ff))))
(br 135 (k 6 11 0x14f2569e8a5a7b0b4ae9e1accd28c9d65a3462d949e895dc553a78bd65acaa1153a7e946d899a0651cd58f2deee0d33513a8d594992f6b22b63ab5) (br 195 (k 6 9 0xa12646990349946599b69f1151166da4ca74f9e48b8d34ae3a34c6dd64ace2c9fcee368fad46da574f) (br 205 (k 6 11 0x10b45d3547cb2a3a3a97a63d5936c85a37355a8c5264b51d51d2f535d28a99478f2075924d35468db4ec8dcd5434b) (br 210 (k 5 11 0x10d6147d35172d0aa62ff5f60f024d583adab2aeac2bcaeb4b) (br 215 (k 3 4 0x1574fd352df1f) (k 7 15 0x47d3540c254992e53e2e44d132953990b4bd2b47e9e65d2c36e2e9aa3e1323a8d29317ab7276db4d696a112a2695a38885af2692f542792169aa3e29f0b4ad2f1b6acc5d1f2b31b2c25b9b6acacb1da5ad49f854486b098a22eb5654d51d23aa29d45aaf48ea6a3357a3aa8447ceeb0a3697b9))))))))
(br 76 (k 5 8 0xa38d9febf147a794c85aa72b1dc8ba36a9aef3d) (br 60 (k 5 7 0x8bd653b3fc3a8ad5392662a042576949e16a3c748594ebd) (br 52 (k 6 12 0x22bad45c62a16a3df4bca16409fe5d424d2b40cfa2acf53aa5206459d454e7a85a8f350ff5d99e36cad4acbf56616a3c749595abd) (br 20 (k 6 13 0x454595ad4f4b29a9f4568b4c56048a93b8d9157f98a4f4bf0773e964c54ea94cd19e62c742caca8a93abd) (k 8 15 0x1275dcff166190b4910ea0e88a9a93d255ad27a67a8e8aef4b226a9d59475454c54888724cdb13d51d152d77a59244aa314ad13a8d9f70218a770fa2698a5313ad098a5962aad26ab2cf6b2813342b52b2fe160eb695d93524d9ea3c7443e7a5f8ee4ad2742ec242d5b5e5472ed3d316a61179e97f5918b1d27f3b8d947454597f8179f4bf2561b63b9f67a594e8c332c9e86adb2367fa565fa54a120695a5e3590b4553d6d92a590ca943b8a649d0bb0a5646c8f54d5abd))))))
(br 148
(br 94
(k 8 15 0x2bb4f4ac14922135c0ab2a2a74af28ea732847cca9d3b9041fe8f9dc4351c91c29472988a99d8550d1795de424872d6b0a488f21d6daac99a13a5a9064f95e539a453b34ca15932a74af12a3ca9c836101cd1e3f9069d61976255665783ab4d032cd3e22f6151d2b539c4958b33b96fb0a9e20a97a2b4f10e6d92b2b1a6599dc34adaa29953a1772b153b6a8a66ac2651dcfe0914a8e5754bcdb1e4ea4ed7f27ca7dbd1750d4753a8447cff5d8fe698755999e5794e2fab4a8250aed1529ccfa789aa54a3a6b4b069468f2b4d649ac14a136d964cd4347454ccf16db48a94eb48f35920a3c90291b2885a2a3a92ad32cd3ead)
(br 154
(br 58 (k 6 10 0xbc8a720e05950b4604e2208fa5520aa5af2912c2a784fddc7fa7638e870227cdb53f2a1c41d0d5792852269041c08af2d52234864142415e56112a38ac3690824aa4455c08411977a39) (br 64 (br 56 (k 4 5 0x81a8c59c14acb2a148fa95) (k 6 15 0x46a442d154cd0d47d0fa693022a922de8e4042b895a954f44f3351a2546d234adb4afa2ed032ce0a5aae44ac912b53d1ac6d414512d5c111a5ad45721119e3f94f5d93a29)) (br 52 (k 6 13 0x32cb51f4cd18645c5c3b8cd3989d29d6b03099a755a369220e8521a88d5c8a3389429f0ad4e8ca3693b5099a3e82b6b29d1fd6adb) (br 40 (k 6 14 0x234ad1225c88b46a744e86446924274cd468e45b90c2353a379b65b95cac99a5c8fa6109d8da1e9fc7c699466d9fc668952cd72248ff27f4f82a4c9da6685996cf) (br 70 (k 7 15 0x8193a508da3b90427d4220954274b527ce22a9429133420905104aa254b33e850a1c414890327d9a4906055ab8d85474a8ee599612a8fa4899a191422855a3289d2085a33cfa2b47d5e42853a3f99ed7e05222859a290b5818af368ad2d52a24ccb4f838aec5707182a7a9d24d66b9) (k 5 12 0x9d27cc2b910449172248825512a2089f32a44711b420892388da48ab4cd))))))
(br 64
(br 92 (k 6 9 0x499864f94f2b19695a3685c5c4148d5d92653acc1f4b519477b084f8e69330cbb958932ed5a5948d0b55952e7b03) (br 56 (k 6 11 0x105b4aa646cac5394c599767711ade96a4fab41fcc52ee3a4ad3fa28ad3e8a46da0652d1740d3f2d23b91b2b8e856c144755a255645a4ad3fa28e4194ad6d89f958ad4ae064bc5ab6e2e69) (br 176 (br 62 (k 5 8 0x11d6548ead4dcd048d1415a5765a93a678a4ca91a2d48d8ba0669) (k 7 15 0x59a9ccf234752de3cb349e917acb02207815963a114b512522415416687f29c753c83296adb23b1716b0334ab42eccf5693f4ac8d6696a4e8a45a8ea350ad4ae3a1dcadca97d4751fb688be04c0c743245d53ac92214f1d2442a352ca954ad1d772668b55f45dc756d6e4cd148668ebb93ca5442d264fd17a984facb051e445ad6062d666c5)) (k 5 10 0x56a1662a7a5dc0cb315a9ea9f170ee9ea96db18b2b))))
(br 74
(br 143 (k 4 5 0x932dc5bcfc46932ac8df17) (br 55 (k 6 10 0x10327c206511cb6cb32e46d9669911740d263f99e8d16e3c89f32c73142798e917488fa22e6dd3ccb0c93275) (k 7 15 0x19532a9356481b149151ca8a8229e9351d3253cb5282bcab3052883ba4d5951d1a515951f4b7245473ad2c2b34b18b02564316048a24cb70a87332c8194472176498ff2b4fd0345d1a40d1714b95ae259a068bc7595082a7996195b49111a7d0a15c63a489e4eb61)))
(br 54
(k 7 15 0x21e8dcad3f1dcac9262fce7032369f1271751c388f2489421cd4f1729f13e39b6d173489d1f5321423cab450b14ea4315a2b4791d491628fa26e28a76db27cb345c5766e9da7b03508ad3147dd48568fa39943032347745c5d96e57b6c825c9bc5dea2bcab29e8509729fae9594750542ce623b8136d3b56551b29174150fa790329f0b43f820d2a11e4b911a710d2ad2d2349f70b4b13f598d330e2f1f)
(br 34 (k 7 14 0xd324cff15e5390b34d3e3bcac99a5e87a569facc4988dd76b31726658553545594f93f3989fc148d266ca3fc569bd59aec0ca395d50545bc92b45c7747c822346938e6456b6c51c4699455184915c9055f48d155322e46d90551144d21a48d264912689315cf227cb912679388912e4190572e4e22a90523cb93093b1d1056e6068b94440c91829a55a264db1a4fb85) (br 24 (br 194 (k 5 11 0x2aaba0889a8d05146ae446832652d47d071458ee8b9055a55d4f9a44e8fa99) (br 204 (k 6 9 0x14736d4532de457505bcb1432a2e6d90427d1740d1a4c9452444f8ee99024eaa1065284ea5649351d1a71) (br 214 (k 6 10 0x5a8fa0c9d4488fa5c9a4508ea5aa645bab2a3a351f0bc9d47d5a9724c88b96779584412e51a1d54211a6d99434b160b5d) (br 224 (k 5 8 0x8aab2b52c3a52769fa8a9eab3690ca2698a389423ac143e95951d1a828d20c5208fa99124eb5d) (br 234 (k 4 8 0x99315163bcacacc5c4549346932b3132db) (k 7 15 0x928d0e446852a1334c52e45c9b67d062c1522468823e972691723e88dd0a648d85a8a2469424ca2c77958b0cfd534cd3b50d594f6062344996e752656624ca1d662e146b50d4291044d144cd314144294e9f424a84996da3f71)))))) (k 5 6 0x264b55f51d2c23e879568992b482751723296705))))))))
(br 76 (k 7 13 0x2cde42ccdb3788ea1697d3c3ba4f2b2ef3d2ce64166f20b38d2b2c6aeab2ee733ad0c51dd3dbc8c9c2d3dc88ca1666f4a86da5f4f4acbbcf4b2164955089e96495286d37135a19e62a174f0ef2b11b55d0f54d2bbbb1b3d21695a7b91cc8298ee9596495316d281256678eebd) (k 8 15 0xc56b54a5911740c9f52a548594ebd2164097a2058a42d3d0cf42e0a12881a95719e9644167a859534fd8a3150b3893db0a048590350e7b352166795abd34da4b0b5a2c399d48654f606544719a94f54d3d0874edb64bc8db6e2e53d614f60645d6754d033491759d532cd0382a3b9913b6da3a8beb44f6eeb494bada3b352c83ba75792066dd944e924236bb29d5aa7d448dace81c55475e845d538da6e81a94690fe4994e36d8a812f4f359)))))))
(br 132 (br 92 (k 5 9 0x27c33d0540933212165399e4cc5fb0d0b2c2b34e95e1354b929545359896690c2da6bd) (k 7 15 0x1765395ea14ba62db27c2d4b76dcfc82932acc84cf17653a5242d291847512e3d96696aec9d48834e164b57667a445d8ea8156859d4d3f0b5544b2810aeaecc2a8cc498c84ca2b6d310b5a89acc55b698f69f9fc999610bc77236479966d88385a6c7f4b94330cf62dccb59a7490a8624f0b1024cc84419369d4b84e9dd4f584ad3d89536d66bb2fe30943a7b2e0ed6fb0a9d42bd)) (br 92 (br 98 (k 8 14 0x53e0aa5867c154bb0a7b030cd678da52c5c56d3f2960a8bcac3b9a657af44f6068b97a4f42ea549f2f52e27b0327d172895b45d3d2f897368b0a7b0327d5d2f6d25454b0d382ace66a976153ca5b62b0cf67e27b0353d172f59f291a634caf5e8ff0ff95e854721669a8ea54fca7b3e0a20b4f5a442ccfa7a644e9a6a5586b321069976778183bc14a59088187311d3932ceed35e852e3a5295b82c0c96a0a52c85290cb294af69af69f31) (k 8 14 0x67accab1969da66958c38da1648566242cf42e06584bf19e4bb0d0b1424886b38acc48b2e529d15a584ad53db5544184412844a1da2f2926282ce5218590559c5992f292c259a569fa8e99c853ad326a828bb42c4c977794ce0642ca733d7a17aa9c0c81cd6a22ec9329c21e9329cbb8197b3113e5ea5c40cd332d311ec97499032f54f3f17627d17558a895e5dc0cab49b3e522f5174f6722fc53d61aa96a50cd45399ebd27e67c1642cd)) (k 7 14 0x1694fd15133650bb4568249a044e54a98a7f0527282cd44fd31454a88ea8594e4ea2b69348595175da2cb2b4d3f29c47cd2b4a7e59a2a48a76724548a9229d3c895aeca74caf4295694c57685a2a2954e42cb893b1f4545393b390812751534d248a94e4e9e4995ead43c93211b2fe16a8da5174fd15a0933069a94bd85a37692367fcfeca26539132a49034de73314fe0ac5)))))))
  · exact (br 147
(br 108
(br 132 (k 4 7 0x1114fcbd146498835e93e5998735) (br 141 (br 97 (k 4 6 0x26c70cd49a9c33f4ac5fab29ec0c399c2bd) (br 55 (k 3 5 0x2f682b5a6cbb) (k 6 15 0x1114bc217354552d55692d09066293f4acbd4c9034fcbd27f3727f7f50d2b1b88342d0328c8b4126e4cdac295034ad3253))) (k 6 13 0x5dc45352822acc32ce22a2cac256bf176a32665cb362303060c0d2b27c42accbd4d57e1bd332652a27ca92bcbd4d59a2f535a5c2c1bd7a52ccd9a9869fa5715)))
(br 98
(br 96 (k 7 15 0x40c90aa6a1a568d9b65da648198436ccd85a2a90a5f5d236a1aa695d0440d151fd0f6da433310b6a93353d3f949694a60a4ad3fa08d5414c24a51b32d6b6109ba833356c398ce1cd2f0b4151543db62a70b4cd439087324ca2b6e56041dbe1682a1e8ab6d2b4857654c4c95ba6a0a90cdc5353d54e16ad97682a1f29159a796a94d86066f0cb4ae2a878db32e36133d1ab6db486174b) (br 144 (k 4 7 0xbd0bd85d3454972d51496ac552f16a61a2b05) (br 92 (k 5 9 0x11b22282a372b5749f22282cfc82911c6ac242c0cbd) (br 136 (k 7 15 0x105488b52ed7e66c0c1bcb55849b33419948729c845a36a12924a942415152ad02b534b6c2fccda48d59ccac5d96a16adb27d2289042936b58183787b4dad5b646e561152e21e8297f0311b40a92db2566da5576990af4d8de161a6afa516d7035c4a4d4ca9a372b26f3f5f84dc0ca4afd7154ca197f3fac855cad1b42c33ca5459064dc0d9a2d4b5a2c65a174f504c329f2945445ccdb646e5ea9) (k 6 10 0x14b2fc65b6d532f450cc3a58a9a86db4fec227d3f54d371b266b08c38dc0c5c5b6504b5a491b9fc54157632668b6d8cd8195f0f)))))
(br 112
(k 8 14 0x4bcbd4d4a49969fa6b110bf5da8e9ecac565265189528d9e5da7b0310343d9ea3a7b05282379034acbd5d93554c54cfc4fd2a38a2c4c91665a7caca7a5cc0d9f1b25699a7b210c1999320e6b340cde32cbf3f89942853236bf2f4255665e95a4f94ac1458c12b4ab2cccb2f52e0f6bf91e8da2d3317e5c99e5995699578bf2f521117055d8a12b49509a2b8c267acc90aec9eaad6b0b1861163796b3517ac3146659873f8da428592199855a369511b4ada4892d65aa667115260b2e5715)
(br 96
(br 138 (k 7 13 0x28b354fd21524b585194959d6d6a56d863554532e82db166a089f5749bd04a0ace6a575495e9632cdb63564232c6aacd6b0b067d066a28e7e20d7a2ff634ddb636cbdb585dcd4bd36cde36ca35a883524a161c6c4ddb64a50b2526aaab5950547a4a4333189525aaa2a372b) (br 148 (k 8 15 0x2d2a9a247f2edb66f32c5a9873508924ca7ab7536d93fa18a5d4e6709109225b6296db9a884b6ccf9fc1437ab69a99e5dc0c2d66a5e94b5fd436d935819861cc8932d771b17a5249532d5b6da6656e070f19a425b92bb6152c356bba314fd1b723550584e64a5a6f8f28aa5a6f856d9712f563a98db2a46aa8b4b1aa43a484f4df630df3356d531634de8299d8606116659266d95b59aa74f2969ea9aa9c24a999659ad66b0b) (br 158 (k 6 11 0x26a95c6d0341509484424b9b093558daa5355b52e36a2c2c5c91eb79aaa2a4c8591b2e6069fa42cf20690a1333) (br 188 (k 7 15 0x26aa294b1b14f81abaa4aa65750329ed7abf535bd6139857ea6b0a2c4fa4ccb478bd4d495a6b41524a5a668a2dca6a34a50c2a969544a663612aa294a99424b55cc2c11ec9ad665d4e16264c32d5095c953a2d1c376298f6b5a2ccb85986a18b98184a94ab0c0c57cd636cf121ca911c29375856a11f0b4454a16b112957217b0b5068b33) (br 68 (br 76 (k 0 0 0x0) (k 7 15 0x14f1b68dc243569a829532a66ad3d9561d163088bae85e95a6a9a49aabe8144612257052dedacd68240c6a97240acccb5ac2c1aa8b15f4091f412d616908a9c2ca350e13470b556e066588b20ccb85a8ecf0bd355595061681a424ad498783ab2a679bc594262333)) (k 6 11 0xb0c24c322347223330a0aa5334a8bfa48a62a5494cd425a85b90459994532d4a184c2c25509208a63297ecf))))))
(br 94 (br 92 (k 4 7 0x59c246f4cc6595e7f33cc3) (br 132 (k 7 15 0x14341456ea6a58cb56c838da8661ca429e57aedb74715394ccc4c8732cc9aa0ac1a97532a6db10a4ab0a6ad746d933a597f4911e55c851229a23ea658d532ce6a90a24ca0e659cd50513744a6659a52b51d54256c2c19647c2d3346d12cf) (k 6 13 0x42d33454998678838aa8b41264b530e368185a932db52c44932cd8583c95edb15ecd52d2f8785a9330b26a97c5642a9))) (br 92 (k 6 11 0x12903dc24b59aa42264b581c2c55926cf082a653381a42bb256a38b56d54f85884a26664fd2153d5d4ce7a5248dcd53f94b54c3) (k 8 15 0x112aca5237a54a10bc89b53e52954c8ca102a7a72bb32cab22aaf50b3445a8e67a165748d28541948b31b69eaeccf37851c46664c90b2858d29e99c54cf196455352fd1250ca59aa926a828a11154e54333265056ac842a5474cd2a2824699ea99486d93659aec65935ba8a0aeccb4a5b651ccf97aa51233c5da253232d330a19a9b70b33c1129e8e2992aca16da6abb66c249a9324e43ca848aaa494a66224fe12ad1124a94212b0b33cbb12a9928622909352ed0b21699976cf848c2aaa32b6c8127c998718da168785d51b4fdb6894bccd88aa5212642ed2927d52409322cd29133a4b1ec2a52db2533513594a8f3f44c244d4a927e528a9154149990a85aab5)))))))
(br 129
(br 108
(br 141 (k 8 14 0x10b13d7fd34b4c451d10aa585b8a56793f572777f1fe174891cd7f672b667cfd176b03590639afccf27d6fb585ddadfe6f2cebf9675fd4b306226d75b4ad437f99e314a1a1e7e534d2afab4c4535bca9c1fca3bf84d94b6727a6fb78218ff572af6f5f8264734a972a929ca5679455a4c52a6a5a565d296abb46471cdfe314adb469597495b867ec32b6a5a76a18cd52cc8ab73d09520eb6a4afd5926a53d0eae3feee2fd613fc2fef27f85f734ae7f4126a2fc56c445697ea35a68337) (br 142 (k 7 13 0x26669d2ca7d6d3b2670b0c530c629e45b93c5da58bd34cbb4388b26d334ad435f93350d46ff1524f9c22646318269976877f8e77d0875298a4ed4b4accd28d4e14a8728ccd308ac97e51a15352f4a531586b911a66853a7d913855a2b72a30f0a5c85eccd5d30d8b29) (br 138 (br 148 (k 6 12 0x9f3844a96e5e99a335426295b3365429d3eb4942628a1569c35d13b2ed2a27d912f55b410e1234a12a52a5e98ac3) (k 6 15 0x10f4ad350d329d4130e7688a8e9993385dbc99861d3c9b9ddf48897aa0a6b4526687a5673053d734aa9582548a523511569a61e4ad2557a4f4a32b56e629864cd7eff26a56e820ffa7d067737)) (br 135 (k 6 10 0xb3aae9fa86ff05edd5fe2829da6aff9e89abfe9666cac30e225eae44ad3f282566bb4b256a5e95334a8c34cf0a4cc0d8e6c35758a1c35d12a43b0e6b29) (k 7 15 0x17b4d505355fbfcb92ceb7a6627ce118b339b937a0ca46185bbfd29135a7a83371a3c8975316faa0ccc53a824cd0c2b4c39faa6a7a8e9b8c399ae6b627eff55c7fd3d532e699ae47351c265413dd0ed61734f5043051a28a833350d761539b941b3a9f330f260ac74319b478583152a575694e57eff334645694aa6a62ca46194eaaae65711)))))
(br 112
(br 86
(k 7 14 0x12942d1b216678a0a52bb29c8933d0e4451b279a51b48735d9c4a63a96a563044daa61e33e374b2969aa762e63a968bb88a36a3176959a59983feb62f972bf95ebb33e3653c8785cf42ee229e99ea892b54d378588f2e63b05)
(br 92 (k 7 14 0x24287a22a5554aaa8a852f45190a9511424ca51fc97214af859462ab2128d052423fcf48d5d89567a64828812cd4a518a32a50a5ea9c4cccf4292a5eb0c185215da66176618591146c5dde59e26a7761561d08a728cbb948bb46d2142e7ab5) (br 80 (k 6 11 0x3da9c992bd2a52adc8a89ea9da6b514628c9734d2653b0c53887549a64aaf47fadea791d8286746d46bb) (br 68 (k 7 14 0xa74aa364cca752932b711b57932cf090a9299bfd6f54d1b5290a4caec8a88ecceaa454c28293245453a8299b1aa5a6b2922a88a433721e95a3a45d855346d2ac110b4a93e5b88b20d4e2555e20c8726d521fea9a2d296988dc8576bd) (br 50 (br 74 (br 94 (k 2 2 0x42d59) (br 82 (k 2 3 0xd32ccb7) (k 6 15 0x12961a2d0b1863f90aa724c8326c498da5387b20c9960adc9f1616099e4cacc30d524d8da8e9064f966971664d92624c995babcd30b2204f2348b754932b5))) (k 4 8 0x3046d214bd4e46926529)) (k 7 12 0xc261652454c2ca51a4a502b5049165295a902751b43c8ea34a1467a644ac9bb686a1870aa52522ca72ac8a71fcf290af424ca75b92946d861539d0c4a99157f9034f2c294cf47fa372b19e77608592a49493654a9d0b12946e7aa787b3bb3d6a27a3ba56c134cb32564d94eb7528a7a564da9c7f42d7a95))))))
(br 96
(br 155
(br 144 (k 4 6 0xa3a9ebb20ac54544c97b33) (br 141 (k 4 8 0x57899bcabaa0c2c9aa77512825ea771529ac5) (k 7 15 0x2deb529ca685f93c67a5b26ada7616b7fa9d754101a91a95ca972c296a62aa73332ac2a6a82d4429ca3bc8316fa9dca4a50b594cd6ba4169e296a488dab8bb5268f292966625235284c1ae64cd5dad9769da8e83154b4113339485bccd4f62a2a2c7771658d4d6b6454a70c524d156dccf3617e4495b3329d4122b4f5d860d775beb2b3aa6a7ccd2d5a61711)))
(br 92
(br 97 (k 4 6 0x90a36cf4a4c8911a7aeca7) (br 90 (k 4 9 0x519a627d4f2951d3309f29d670b33cc5) (k 7 15 0x9533466c14a51294451d6285daf2c582a6aca95a52a9c1654b4cdac9aa5694a2290d746286d5299a14a62c75114cd3c2954e4a53546ca5bc929ae91d4ac8ec2e9e611021654b4c849c7529444bb6295a468bb28d4a476ab33)))
(br 141
(k 8 15 0x10b63cbcaba5adbc53932af095554c54cad639862a2c7328d6abf30c2feb6178d62fec796e5fe0d6f56d8a4544fdbc06d163790661dfd4e32241afd7613d2ff66318bfcbab68b2b2cbadead9ed4314abb67d5c5aa822d5410bf45d6cc38a8b51869dc554e2b69d8b7b3aee8b34e1622446933915d8992fcb72eca762bfc11269ad49930ede17e895bc9935889264c3adaa29e8accd443ab31556d514f54e0715e517736eda35047b56d43264c3678cf3fd534ed6b29d59295110db22a658b3f)
(br 169
(k 5 9 0x266a1b14bb13d544ff9da672126a2d6fe41535c8adaa4a224465b0b2664ce1729)
(br 127
(k 8 15 0x222958895663b3314f2111d99d44655a5614a0c151226a8987844a1e952b58511b054d526254ad2668912a56a9e23290addbc679497e5b55253cbfa493b53d3f51cd1966ada9eb9ccd1217e51a24d627f5b5cc51d2d474cc568f651ced4e27e99a8f5b36d7f49c542b4891354930e95a794fae852e5569a085f9265996e45a54a59982796e95295321c4892556a15a4a90e8b1ac499cc309ec5bacd4f0b16f5de6655521ab92ba392b42d219d89929d495fc5fd6e9e15a5e91b3342c2a62a85a433b2a32bc8aec4f932528993d91e5f89512d8894b332dd5d26456a9d2616f3329d762d5a6c5)
(br 148
(br 135 (k 6 8 0x12ba0d2d3334e99a825d20a24d59538a19986724d152a6828927695a6611e61d2d33b7b0a29c99a26b2b5) (br 133 (k 3 4 0x1776f176cf16abf) (br 136 (k 5 10 0x4fd33049afd8f5a6ae55d33a38aeac74956e7f2b36cbb) (br 130 (k 5 9 0x1599fad4a1a8e95a7f4130c61a8218a579b6b5504c39fa5715) (br 138 (k 6 13 0x15760d9b0b529d8730efeb38acaceb56fd83adcfcada6747266a0b6cbb112c295abea833b28e236af2b) (k 6 15 0xa3a0b72b48f25092b37846a269695113c516799a8e9592b9fed5a511f851594499eb516aae9bb53666c5))))))
(br 190 (k 6 13 0x34c74a94851518b5913e565794b4acc569e5a88aa5b3b50ca7af2aea665aa5b0b216ada6b11486de5845be3a8aa234fb3915544c542c5ad861e8f) (br 176 (br 57 (k 4 8 0x1592a48eccd4323b2b4b46dc8453d4ebfadb0b) (k 7 15 0x3491a5ea829ada5592a429cd35e99a6291a890ea5e91ab505da1662c7521b48f219eb53348d254448b2614f48eb16b22b48a9c4c554a045e91a5a817b5924e2a90a24691e5691c4a911254b15025725608facb13058a8bcc164265)) (k 6 13 0x67a7a20d4b36d8b3b27636e3b3316914c61a7abaa0a669696b0b0a0a9759524a99d94742d3b56e671515b36e2a62a170f21636c7b33d0ba1a8f11)))))))))
(br 94
(br 92 (k 5 9 0x43d2146c4cabc9125c5faa462b0c30caf6292b53e16d3) (k 7 15 0xa09431533cbb22a755153512e22cbb67994229335346ab68cac289b2ed6a9aa244493ead186418c3265534cdb65fb1434cd24cd0b2c27fa6f1533d5216a4b9a6a13c8a72ed3333d51328584ff54d37a7af254d3799986a96293329c3fd534de9ebc90b4556a54d3799aa512314bf8a92251b30a84cf4892a22533314a71474cd8aa933d3321))
(br 92
(br 89 (k 0 0 0x0) (br 102 (br 153 (k 4 7 0x519771d42c8ea1f2b15f212565197711) (k 6 15 0x32975a7224a927c2faa5b15294f5752154541533790998ea6a29e0a4f6236b2224cd744691d4153288d3c254992845fda67f29d764f946b5)) (k 6 10 0x51d0b4b44aa964ed7133c69a66431d29430cb53c8994a8c32667b29152b8ac2132879750a4ac443c92e086a5a64b529da65d95f05)))
(br 144 (k 6 11 0xbb2fc46d32a4a72273613fd1b8e8a730e0ac502965aaaa658a1fe8d8ff46d32c5a686797e5ba3d7d3fd1b8ea6aa913222d3746d52152449331d11b4cd348ac158ab5) (br 90 (br 136 (br 89 (k 0 0 0x0) (k 7 15 0x20429552409c41d4a733d52ad14e5da84568e24a99e991374f532272451a4a7b884cdc43a26c77244ad1d48da6e149849ba36690debb9c6920a247d5cbb10a37936994a81d8be414e24aa6e994e4694084c96e67d241169b2dcbb4c99e95205124a49bc14cd129ccb62b4a728113295508bb26ca713661afc9f91696a3644b6c45936cd13267a5552c5)) (k 5 9 0x2dc8123440932ad254a11023a93e15a9f265b64d97625d3d2fc9561b14b3)) (k 8 13 0x24535449412255a7528a9a91250a048d26427cd23a99e5e421a964dc6cbcc3c5a6f31d4c9024551d43e663fd0f1cd9161b1417e715494e4096e5d853a9ea95684091ea38ee9541453e8ac2a0aad4c92942ca929c8aabc8d902a7aed421a666d24579a666a4448987294e4999a689116428e61fe8dd249ea0a8110a22536955d9224b93d69a64b5a9e99ada554612854e1bd612144ca529b4a89933c4da944ad164db0d7e1169fa5b331168ddac99a36c36d895d3c8ddac194a145a7f3366aa58b11))))))))
(br 127
(br 108
(br 94 (k 7 14 0x27ed34ac95ccd5312d19da629e86a9a668730c8a90e969744cd5385a562a74b4b516419867910f95a52848a54cd758d9494d5678aa5454d494d6364d4c59493b29d1b4ccc38a8798ed648d8c3a9a7646d53958c334d09a1cbc172c38da66958a9ccc45a1299c6e16bf) (br 149 (k 6 10 0x5fccc0e6c34a9170f21e43d16bb095618f64d89529c97b0d335d8a52dcbf14252b0c5fccd171b1171d15649a7c2dd7e5dacf0b) (br 79 (k 4 8 0x444314c12e67f1b23684d4c8da773526b0b) (k 6 15 0x14a62a8b1b0c39494b1547496a665f9170b2ce4254f1bca72b6a7a96c34a846e8697ae6ada9ea5b0d0bc78d3236a5b0cee34cc345cd41c29dc6e6b530adaa6a5a66a7a72c3549a73f))))
(br 98
(br 96
(br 105 (k 3 3 0x1054448296b21) (br 101 (k 2 2 0x29cb5) (br 93 (k 4 7 0x49aa4265262849924c5399b6c95) (br 141 (k 3 5 0x50d532ef3323cbf) (br 61 (k 2 2 0x27edb) (k 6 15 0xab8a67324c8f1525296c5694a6799888cccfe0ad318d73354d2f266979cc999fc99a4ede0e649a5e96266a9a86975854b24e7e8797edb))))))
(br 105 (k 4 8 0xa4c754d22482a3a87ae52927d11) (br 93 (k 5 8 0x15146c2d4c34ce362671b90aa44dd2f46d2d6d899c6d2d95c4430d494a952b9) (br 84 (br 141 (k 6 11 0x13d21eb6b0cfd530ab99cac8aa6749095ad686a09324193f0fe5392f2b57549618c35de67292669ec846194eb9) (br 135 (k 4 7 0xdb1b64a51561a673f61c36e232d) (k 6 15 0x6dcfd2b2771505aa9ea0ae6db5ac7354d2b1864caaccb9fc4412b968a79fb6e22908db8a8a4c4521455573325a24c4b99e670b))) (k 5 9 0x4d92e996d9125084cb6ca126d3f112423da166593eb9)))))
(br 112 (k 7 13 0x9359ccccb54c5266697a6abb2663f9772b09395a8669a670f415210a9a672b4d499c84bd5dc6c6597e16a99c6d292fd7a16ad32ec5ddbca9a771b4ce42242d3a52a1ccd6617ea3dad4343e570b09aceb0a2d52aaa84f666b332d1b9f8d314ecb42c5da1733908d346e6b15) (br 106 (br 138 (k 5 9 0x26632aa44fd35448db3486523552a4b04a12169994321) (k 8 15 0x5fb6d6b888b98ea42958db8dccc2dd4e5ca0a8da433d21254909444888ea91266f22677941521424ca4474246d2b4b50547499b2a82c4436cbf52d2d43e670944889167795c91d42511a391b4150f0db525358dc2460c844a966b9a888892ab9265219eaec5bd1b908b55bd1b8897222229e42b52ccb94b91b13346c3916e959d53d54c844f55248c445497e4aae576111525374b51d6d91d546b25fa433313390d2c6da6b0f0a1a5db65fc6d830b)) (br 92 (k 6 13 0x934a8da568ca828b34ad6b291a659c2c2569930d094d52a5490559aeca709aaa690b4e1653af53d) (br 96 (br 138 (k 7 10 0x32cc32666193330e92bd17b670b5ccd372833ba4acc8da665e844a7c936991b6196159cfc4dda6618b3858d330e369dcd46446523555998ad296821464cd665fa24449d56a4147711e4597659ab586db1962d5a6619b6296662ed332961721) (br 133 (k 7 13 0x75234a532c9a9352d6524ce2290d3c2d5b63c9359094cbf0ae92e5da56672b11a528458d65d94e7350cb334d2a651093aab2268c2566a24d5494ae52712f2268a9424ea1a69f28b4f32cb594ab4a99b590a5612adb54d21ca8379328d4b495a42b5c294b24d0f50cb334e6a89) (k 7 15 0xb34a94aa2c443a94b1d0952b622a5c2521143167332fd2b4a84aa6b0f21f0520b1d4255a475114248d1b65e911aea56b51d42d5b6549679523684cd49d99695c1513290ad61916498c35196614690ace664ce8ea704d59952328e22da20567dda0adb276b32369dcd553236a9a232b2369591d99c852a41495a54592428d994a9a6689142549c57a46d1d109a7ca4555133351d5a2a57932d475454abb))) (k 7 12 0x46c831b73350cc311b859555d66653850c2d5221699a85552562b2114d4bd5b8da6e2d4d32ee52a388da52bb99933296ba9b65f8974ac6c6dc3d2d12a2554753d4b9aaeb21858b316f44a5abb11256aa54f09)))))))
(br 133
(br 109
(br 96 (br 141 (k 6 9 0xa29ab092d48496b43153b7895645735fcccb9886d1ac625e874b106a185b97e5ddbc372be673704799767999070f) (k 8 15 0x16a4cd0c6591e5f961426be1975fbb953282a2a86a9d9ede3554554e8e11ea9a54b716ea9d243791e2db2e9e67c5b13f6f0e6672be6f33167173b3dbd772fcaf2da4a88f65d7e67931915fc95a78999ba8e57d6f089b7b234353cb79995f54d7f51d2bc9aec4fa9e5f96e3392b53d475d91622d4f51d5f6316a459599994929e45dfd5b15399cde524ce2a9697f53d4790d2cc1926b196611ecb2534999ab6253332676b504992d65624c8f2dd6309e5bace970f)) (br 132 (k 6 11 0x12946c9b27ca72a4cb12ab712e57a1e9988f2fcaf8da5a4153546e42bd2229693525487af6522f4b1c3e36b509b548b5236888c294aa48d389020e329185516853252c99c3c2dede8797f1b51d12d5) (k 7 15 0x3c9fc6729e9ba2c45a5c33916bb133b18b74cd170f19a5eabc16f6f27cbf5a94eaea6687c6c5d9164b92b879538d8bea8248ab48d1c47915a5d95e8118aa111b62a659a54d1b4dc87a6e8db156a14f54a5454936b520445a364d97e5b94ec510fb185ba6f6f2fd0f29e36891162fccd4de3657a85ab112a635666b7a9619733a396f1973352e9f21)))
(br 149
(br 135 (k 7 15 0x172bd182a922c2ae664592d22ce6599a6252d9ba8c122cd35ac6cdd7225846f11767c1a542e5670c63d967834a9ac22b71152a11b469a1ece791526a9329495a5a8a72bebba9b335c89aa9cb54cd4160cf45c9826c8992d4516525c9e4af132c154b34329aa40a865e9662ccbd5c8b522dc305) (br 105 (k 6 14 0x90d8c58742484cd58efa88ad75f1961587e2993e1426c972b714ccba795eb5e1c6585b99787a7ddc61e9ecda5a30a96ccd6bafd9c53c9f6591e5bd1c5ad2db395f93) (k 8 15 0x50d6b2fcaf2425f866dacb757d3c57ddd6717e355290cd658cd4854e4848f2996d45d840fe57d84b35c8cd1fcb56590ca991e53859d0c5323d7233596850d3a877d685479083fb2d9ba3af82ea5fdf511a19213374eae9619eaa60ff3d335975fbb92d6148b2ac2995659b2cb589f659565ad7645888a8ecb5ac8b3fd7cb707f659564fa3c45976bfb38b315eb712a5f99c2dc934ab46539728f5242eece57e4266b2e9f33)))
(br 144
(br 167 (k 6 10 0x13e932ccbb16f58576a99176316ea3ab22bc8bc3b2251d59af85bae445b55a7b9ccc2b297598f64d9672cd615d8bf96ed523d174b0bd2cd721738758ea6d3) (br 163 (k 6 13 0x5aabca993f0917e57d8c29d26b197fa9d2c426c25fcafa9b4c11e4fd7caf2fd721965d99a609735f2bcbfb09a359c3b93ecbb78bf22daa5bea733) (k 8 15 0x33c61d3dbf97e30e4bad509a9c6cbf99e0459feff7961cbf97667c26a62acbba19674b11bc399e5dabb3b0cb69d43678a52dd7f332a69da66d31531ac2ba84dfea7bb16a4c94eb32a6b0e8c54efac7d9e962fa84ac34b2be8654c9c9721ab4354ef2a8a2b7d065b857266aa65cd3d2fdaba117d23ccb5c9aa306c35999d7c2a6d1c6d6ab19435cc9ade4b3a5a7603892ab54d99641c6f0e17d53535a1c6d63ae97365ca6d0ca99674b8493b2c35954e662bc5793f09172be939d0aaaaccccb9d4d3b12e3f9435dd2ebf6f)))
(br 154 (br 135 (k 6 12 0x414b1b37675ac43a0ba324cd32e622d274b27a8297310594dfcb7475b3a5accb9c6c334b9364c119a5c9b2bd8d86cb34aecf4b388d0c53d825c9b33b) (br 141 (k 6 12 0x45a55a327c4fd0c1cd2a6334c2d4cd356124095213f0923cbf5ead6424d3ae97f2a6bf4583990647b4669dfd4f67) (k 6 15 0x305632bd6f26ea29b2d305ddcd532cca4d3e96b78bb4b8b7d2daf2974f6995e2134b5156329d4f2be8616636f09a9a874b2bc27cb3b7b4e6f290b968c93a5a86578d969c74b19a711))) (br 94 (br 169 (k 5 10 0x4cd095ad8f5fc8f2fc66a0a29ac6adb674dd6f292665acb547) (k 7 15 0x4a4b759973b1894d3da6a1a674b236bf41457ccad3c949ab0f12b1d46e960d32951da7abf4b35857d3743d1ba5df487daca5438a296a6aca44261f1b668af46d7f5d51c63d0f57ccd415024548299b0f5ba8f711a699856a9f4b15a5926d094a945314b5454a93c852a249b2b54f43a0a46d7e46d1d14d8db04b5a3ad9424848849b3852136f2a4bfbe94fc794f2fd7f5bca6bb67)) (br 164 (br 79 (k 4 4 0x9734caf09b4388da2d7ea9) (k 7 15 0x2673731f4f26684a5ab19098789526d098dd9c4a51599a5a63d678d9554561f5909b21ce62992d99926a9d2c0993b8992059ea9ca58a5696a29d72791765591650e664a515a594b42636bf1825d65296a2a3052d426de4b9375ad4156d5353d3b4252d4555e57caf6985fdbcaf33c57c445b9974f4552d998b9172a295ac14161eb3)) (k 4 7 0x2ec8b2bd3334c59d4f99a871115f99a872d)))))))
(br 149
(br 163
(k 0 0 0x0)
(br 135
(br 108 (k 6 12 0x254b317a4bc590d34b4458f4a98f2de7a2ea954f66a2ad9b2914aa6a769aa525045ccd6ea2229aaad292e6ce31f29a599b6128294a6a34e5e358c32ec4cd7661936a99e8f230d7350e962ed9b1b) (br 112 (k 5 11 0x4a5150c326d1b2acb594a2b4b09ad9d0ebb0bb22652ad8d58acbc5a62b05) (br 92 (k 6 12 0x1cc930d34c96a950a55d8a51b48162aa2c329c57952609260a70fb54735daccbd12ab393d8899a46932528cb205aa4a5665e8b72ea59c469b33) (br 136 (k 7 15 0xb529c9914e8daa48a93d56e36136b52ec8b0de95136a994848ca45b5b66684bb2c3529e7aada2a4f54aa91524aa26c2c50bb27ac52baaba9f156256954af24f6529c838aa569408575299ea5e6daa51219a9cccd154a522d50db2ecd330cb30ce49a6a9526661aa6522cdaac1) (br 96 (br 106 (k 5 9 0x76a1a66bb46c29729544bb455330f9154cf4eb3) (k 6 15 0x4d5055149ea2a99a3c33844cbd5732c61b6d352dcb50f8b6eac65a346d9873dd3865a4cbb14e5db0c5d99a5eb4c36d97331d8bb5b469d6ca7328cb36c932a51f290a994a6b1b)) (k 6 10 0xb708b6594eb32bcb515ebb06f36ec6264a74984b5a53d2658699b14979696daf45a932539269995e8d956cd))))))
(br 151 (k 7 12 0x115364a709b9494e6c98f8a8d92e4a7b19cc354bd2a427ebe82173afae8b1de55d2fab9dac9ed04e6bb0a7b1b6c94916d1abaad9799e8992d58a4f55bb596b6cd4c0a9889735b6298218a5290c2f1cdb22e460e445e9825c9ccb52d2a0b85762ecd953b0c2576240876c2b3653a42d3) (k 8 15 0x55ad5153646ca2ac350436e662ae9b18a3fb6ce63641da5aa7698b55ad41c7a7ccfa66a19154f53358cd3b5b0659d294d6a622c9f17669a547960d7517669aaacd484dbbb8b55af1ea0abc086ab36e66454bb22c6bd566dcccc1ad78f504e6336c18b5d9f0ed90d9abe3cb545586bf266a88c35262a6c8aec453d56c5494ea4c5461b66e2157332225e982709b2c334ed617a6198270df4abaeec1ab71126661b6c2dadd8f94861ca4bbcccd934e833f))))
(br 141
(br 144
(k 7 14 0x2d458ca332d6acf22d870c12e59ec326aa9a9a4d59f0926a70935678cf8ede4978409166aa8cc367a9c30ea2bcb149faaeaa8cf9d95757555b88c150d555445fcfc5f6cf3bac99733d3fa98b92fd3b33e9b332e21aa5ca9d3f33e6a30d334269b3d)
(br 109
(br 132 (k 6 13 0x26abd4484aa24c15a8b493fa096a896a8aeafabaa253526aa166ca409f44b5652b08a6ca57aa705de157d57575514cd948b5a6a6a4bc5aca53329dab51135668b55d94f3d) (br 136 (k 7 13 0x2ad1294a7a32aa45d9965fa52950a75a96e5797ea121e9982556a6aa6a8994821d13832b4bb6557116a754a62ac1056ccd154f54e4f5154a576cd05ad5266d9ec260c752645e53354e53619f8c2a671a14d54f1b3321e4fca692c5) (br 96 (br 98 (k 5 10 0x8eccd295e56b12945d0454d49a098443c4ad8652b531abba644c8659fcbba9886b1a874b) (br 93 (k 5 8 0x12bbd1c455d7f4df7a472b44f53354933912822fd0f9993289) (k 6 15 0x87150de8796e5f95eb5266de2bb29a8a2410d133d1154f4a1ad48b4495ca09674fd0f94ccc4a9aa9a894a829bccc838a9ac5a8da5e94b6aa6a58d3330c51906999873f2babcad65551d99d9e2a7f))) (k 6 13 0xb52bccb099a24a7b9adc0be38a24a75a95f972969acf454e820dea5a6a89584bf194adae9ab54e66bd05bad48b4cd124f54ecd18f6153f54ec2575412656329cc327e53986a0d0e96c5))))
(br 94
(br 154 (k 7 15 0xc10af84a244a99aa1112e12a4ad9065d9a62994354d5b20cd32ee124589526ca5618288cabec24c3a8b645bc8350cc36c8d9a8a9c6196f30db254ccb30e125c8c350cb9adb3c1a687254cd2fe1218257a24cf5a96319ab9a0c9fd0d4e59d915654b23ccf43d3f2fd8729282ae8c1364e625f4129d061bda62b58715) (br 169 (k 5 11 0x849c2b3cbc2e65ecf173555775b1454265ed9314b3ccc3167f4117665945409635bab329) (br 159 (k 6 10 0x4cd4325ea0a52a1933dd9c42d4d9175862536799861c55294cd5b6989998684ca68687156979062b25fd6d2f61a878f282364c1506b337) (br 179 (k 6 11 0x4a5334245f4b763e5252d7461a676b292aad642aeacd7652629b34d2522a2a2ca494a9c5cb1515aecbc2675db7894d74d997aff3b) (br 184 (k 4 8 0x454d916f295654d4ec8a9b32f252999b30f) (br 79 (k 4 6 0x9bced4d1b26299e99d04ac96f29) (k 7 15 0x2babb424cb25ec331e2b3414ee6e574d6438aba77736ed8f2129b5858566869ab5850b7ae906698c536515c7dce5e63137ae9154a4e623cbf43c8a98a9491b2f4189b584ad2fd7743d8643e668b2869dab2a581b3a3a4a76a5df5595fd6b63d852de536b7630e641dce5e77)))))))
(br 154
(br 79 (k 6 11 0xd7090fe5bcab34d6a35916d5c545bd36698863f8de45b64658c1424d969a9c26ce62be86a9916658b542546cf) (br 69 (k 7 14 0x12f334870cf8aa529e9cc5d9366582b94e5cd761d8d66593c6939a5460aa22ee7a949b253a0c4a6b6218d63f9b22a4d9538cb0cb27b0e9567a8c6c92f5d86ca5465cfd772a35767d4c3f8e12d57618248a559e28473295b2c3) (br 64 (k 5 8 0x186cf0b544aa4254b967cf55116a2ed9a70987291871508e95e9560972a7) (br 59 (k 6 8 0x13d19eb9b472f156a99a667cfc70982384c134e2a2ac7b32d9eb51826a9b267c245465e7099e4fe2a2847312aa0a5ee1295b2c3) (br 54 (k 5 9 0xbf39936255c2d9454609aa234d526ccb30d522e4d99fa9c5caa26a9b309) (br 49 (k 6 11 0x3046f4f4cf25e5192f4aaa6bb14c335527097260ad4669516a99e21db3091826c85691a3a96ea32ec8326d52a712a389424f5825a9724f49b1cdb2c3) (k 7 15 0x3b2ec66d3b5ad52a70766a9b3090a56cb0c519563d9063661220cde55d15346b5a96adb652f618d53642dd46218d639906659a655a9c37a9512ae1295b2c3b393c29d4142546212a34a90929d56658a732d0616acf36686304cf29cd9618a769cfc4bcaf5d8a495ea9678c3425b353)))))))
(br 169
(k 6 11 0x59d4b0c3bc96ab5cbd090c52de52a885c92a815aca5679b230688ab32954454b649eaa29da52cfbf894b3c446c2c528aaab66b64a4d933e873f)
(br 84 (br 174 (k 7 15 0x45a24a72b37931468c9b97a96878a0a9b7330eaf29454abace9bccc67c2451a66a18c52e7290c597d6d3dd2833e537356d3d14655c54c51328318ac350f1e22a67972a364d3330cacd0d0e2537d5c5592952fbc8e15666f3f) (br 179 (k 6 10 0x1772236b169555b2e39154cd775ae23590abe0c61e6d0ebc96f291463658684cbc4ccc343b4b3b18aa591d4edb229cb6ad4c394a2a4ed6b99a1349) (br 184 (k 6 13 0x254a15f95a8b18c9f2526ccbc4dc3cad8adb5e9eb84d9618e636506367269991556d3d20cbcccca5a7a7f29cd9b9911295593646cc76873f) (br 194 (k 6 10 0x9dc55334a52f424454d94f5296193d4a54622b2f4ed29b985f6b2b0ca557476865ace10cb99d666f3f) (br 199 (k 6 11 0x50559534d0c452f31462aeaa2b64aba5f292af15424b091d4a53d16b15365461b294d049941860d4badd044f6b7591b31d4bd864a4d9444c3426873f) (br 159 (k 7 12 0x1152f25bca53d0a55f9412650955a0c41b2cd9b6ebfb76d78b5a22ad26d61d19294553d36494ac379b991556cd99ba8caa91d32e6e20d09476b7330b0936bbc44b96285cb3dc22c29e9744db85b2384d9d7929364add8746c30cdb229ead359444cddf6521aabad663b43) (k 6 15 0x564335124d95b5743c4d946419872f0cd28ee6adafe4db2e56839a54cd4cd5e5cd375f861ae651d6d299793387a2c1b252e52c35ce5e8a9dc2fd36659469f))))))) (k 7 14 0x1153649ea2b8f1464d8a769dac5248929e2a6c95d5455599c746c9824f5335ac67cdd7f2674388d645255d5a622304d94445ff2c3db96816fefa66d3319aa5d0d7fac82d8e2dda04609c26cd67065cc51936b550d09c797363d6f291c2889b25398a28d9e948bbab5615ccbf99d0451b26365a61973334ece2d66a9c6e73b)))))))
(br 109
(br 132 (k 5 10 0x16f2bb5b19a931fc1c45fa5a5a2e75b97ad6bb0b594d445acf4b3894d9d495d8cd5252733) (br 136 (k 6 14 0x2c35b9ea9aa28bba791518655b16ce4e5455370a29eadacf29514aba4abb3355c30596c8a92a784492662d84b0e34c1adcfc6a9772f) (br 80 (k 5 8 0x112c50fe44af516266c5334f2578a9525352669316ec529e44aed8329) (br 76 (k 4 7 0x18a2929fa24c560ca52d) (br 96 (k 7 15 0x4fc0c249d05674b12fd1a8c9fe0cc1a2d730cb1bcb3a5a5e9e859d2e9e62d8c4a6929f8c5a7cec8aaa2a298b6b02ba246b095519fe526a98ab522a5db0c506522db29b39299f828d6aa0ca48d5169333) (k 5 9 0x5aa6a892ec4fe9652ec61268b2d6b699b1499b322d5334d67ed5051ad6c6a7a7e99b34af))))))
(br 154 (k 6 15 0x306deb30c13644a946e194a3ac318224f462ce762528ad2d8631e9330c2eac4a9329c7ecc59927a74749f91659a9b3bb98bf986aeca53b55d3f53d11b1ad6cb27ea7966d313b34d6123db24be7b43) (br 159 (k 7 15 0x4f4948ab8acec558d69d8a19475b4ed673314f555770a79ea5b5f5656b19b1d167b095b4154857c4995661b1553290ab2e5531da58c13351d5e8ac8a766a96a92ce76564cd4f4c51531d2f686cb1b25157ad3) (k 7 12 0x2f53d0c394a3aa1830553294754353e92cb1862cf295ad5953494d0693331676c8cd59e66d32922f4d33b85657b293556145cec949292452f2bccb34d7250a1215959d2f52e522d572c10c3558e65cb6692b3))))))))))
  · exact (br 149
(br 98
(br 96
(k 6 12 0x2bc6720a9743c909b24ce53030a741521408bf5494f57d0f414bf81852d8435622a2a5a829654b4aaec8892f8ba3687b4c42d1794a5a828b3b35058891b49e42cb2d24cd634fd1b2ee22a9a4edb)
(br 159 (k 6 14 0x14d554bcd26cb1116588d845854988ccc6ca068da1f51133b0aa21615259a5fa0b7762d6353e225463b294e42c2bca3aaadde3721) (br 82 (k 6 12 0x474578a1264a96698359d7e82a5f1122339272b929e5fabe40d41858af97e57c2d0346e66a8a5f2110b8299a445454aa5ed9) (br 166 (k 7 14 0xb90e2264d94a8bb5c997931b2a08db88a437710342e5253d5f4be424858359d0536e22970db888a1264b9908db6489c2996a2e4548ea82c44c93652e3255114f4bca4d9c28ff57d0f4be92350e2658bd5c92925f2110e6da0b1117ad94b90c2a49922549888a95a4cb5264232d92444c92f5726c94494aa2a09272bd038891b5450b90903649ec46cff6c50342d5194832b34db8890b40d1b90a0a6d) (br 180 (br 61 (k 4 8 0x25caf40cbf49d1b3fd2f) (br 54 (k 4 7 0x445454e5054848dca489) (br 40 (k 4 7 0x113112a48899729292c9364b9) (k 6 15 0x71254cb242a8ae47fa828dddc9086d9774f40d9385a4e8da1e52dfe97a5cafa5e7fa368790f40e16270c95a854c44b6a8ac936494ae47fa1f615252e3524e8d9fe87a5e1b27132c90ae51243)))) (k 5 7 0x99d3d5f1214469e2eebf03222ff141a39767f95f1b))))))
(br 92
(br 133 (br 135 (k 2 3 0x9cc14cd) (br 129 (k 4 7 0x930a749b0429d26a51ec73105a7aaeb39feb3) (br 171 (k 4 5 0x2ec5996aaf4cc90aaa82ad34f) (k 6 15 0x45d5f53caf0934b976242669b294a72971cc9f23c9c9febe182bba8e27c84cd578bb2ad7e2cdff33)))) (k 7 15 0x4853923a9aa92334a899b67889173fd112fccd9c94f46d3f5355f90ccc4753519ab3c45494e667650a7abf0346e422be97aeca788d1ca4846ef2a3a67499a9499690551ca54d63a25aaeb06a3aaa9ac14bf26acd4be220bfb6a92aac752da882960b1743d4b5453333672d92662d499166a5ace5dcccaf97f218193f51cff1778f8d95f63d4f2367b0bf3357669986c12cca5cbe2f29))
(br 86
(k 7 15 0x324bd3844ab6442dc242d92292bf2552f6cacc64af26caa264ca75b6524a49541622253c12355344487a5f93a4933366aa2233342cc9af2a2adb2917e97b6796525112a4b0ca4d9de933445511965392fa491bb6ca45fb670ac11494450581894a229c9bfa4ccd93267871b75758e1642cafcce2e3fcaf55637771113fd1b6ca8e45cff46e5369222a8a5e82a7217e66a971b40d0512a82c46533f)
(br 164
(br 74
(k 6 11 0x85aa225e8d54d1194b044e94eb5222a895344652cd0c194af499a16e1129545338b9fe81a1e85a4ed9)
(br 62
(k 6 10 0xbb1fea0a2f292369f9fe87cccaba667fa1f0b0bb3360a8ea72d90b530d4145e525d93f3fd0f9995349d1b43db24cd5743e16a1)
(br 56 (k 6 9 0x1471fe879219fccc538fe49977292ae82a1f0b19ad928e3fd0f4fe662675743e161927754c8d444e1949b289) (br 44 (k 6 11 0x82a5e90acc90b0499cfca2da48296a24daa4d10f85a6654e526ce145d93a60e166c94f6d0b55da06499a64145dad4d92693f1b369235115390b4cd9689) (br 38 (k 5 8 0x5a4859766cacca29aa5ab0494a673f14145e525d93f3fd0f9998f40d5f3fd0f85905335b289) (br 32 (br 170 (k 4 6 0x8da23472ae87c2c9fcccd9) (br 26 (k 6 12 0x13327e546d246a225a48d4473aa70a630aba5d8de36586a096a2a3691aa66c44649a68d538c31bcb50290f3fd96a1) (br 68 (k 5 15 0x264b50e13547517aa50b54b26d32228c2378bb5a9294cd961b3694454e1d) (k 5 8 0x2ed293642d582b4a7e2ecd9c290b2ed964454e1d)))) (k 8 14 0x4a50b2ecd9242948cd3057641583859b36d176cb10588a9c4cc5e4ccb52668b96b6d2f9394454e8914a9aa0a6a96a64ca9ddd694feda42cbb65894a66c88bc999694feda5a97d121b3694fd4f9d12f29e8e4853f99921444c9858cd224a76cd54486d22962244461478971b4859b2c11fe97a9499cfc7643cff4fc99a3d964cc858ab44532378c25a97c366d288a9d121d2d2355829f8bb364a7b689099a6cda4c14fc85976366d245ea693a236d449474cd0b366aa2924222e9d949335da16335b24fca8da48299b1116652a354e4a4d94cc9f951b491a88a9d1235)))))))
(br 80 (br 182 (k 5 11 0x242c95a499a82819fe8da2e9fca470a433920aa2a72d920aa2a72b491b90a2355) (k 8 15 0x909024ba0b0b2ec9cb64859b3551b37907f42c5eaeec2505454a5516ca544b94a9f9824fcc132929664a93652a2234d4e5693053f366aa25cc15a53fce87d1ab29253651830b2735136488994549b29513999ad2859b288d572222270c2d474ccd90e164ad2354c1948e19c9b361c290b3651121e9787f7fe8ef2a711785aa26c95f43cc15a53f1c2609b27d538bb3644fcc246a22a70ffbba7e3b328b4a7ea72be7fa1e3667e651b222f292ec60c2d473654e7d2f89cccd4742cd9aa911545693648893f94b32b49356cd852bc727e45e52b2aa2a397611e4fa5c7f63d632ecff43e1627f332ec64c2eaacb)) (k 4 6 0x24285aa485b8485c44a89054be22d9))))))
(br 98
(br 144 (k 6 12 0x17ec1282a54fc65b3c57a7e9499f1715e8dade159559a688c6cdb9f91b67ccc67cbd272a69dabaa3a6644529225612968dafd82576d303) (br 136 (k 6 11 0x11b264a72d56b1338d9a693cfd530bf414cd086bb8d99627eb9a9a4db35a71712a56cbb8b8955396a99c0d2f027c839faa4cd306362a4b5306064bd76db) (br 141 (k 3 6 0x1929f9726cc752d) (k 5 15 0xa5c0cab2fe25b6ccb34e52a2a828286dcfccf9cc5cff49c2bd33504bd36d5394a5a52e2f0b))))
(br 92
(br 95
(k 5 12 0x48426a4f12d2b178da5e93aecff14b9aaa652e2e4f97b0b1274846d29576a588324e1642e3703)
(br 86
(k 5 12 0x65c5d2f22ea9c2cff49c65a169f12f49d7649a1628d96a907b45eb6a5a7685a4e8d97669c0cbd)
(br 176
(br 41 (k 5 8 0x2ec7b4ec679a65dc6d272be9fa67033fc81a2f0b) (k 8 15 0x1334255d27e46ccb67abf172672742c5793e99abe60a7f033fc659a69d8bb45d3f176cf8d933938b5575174ce065ad0945e167fa2433dbf27d3f57e2e45ed65a93f84935536ba2bf172f503ad93313f1b3fd0b40c2f892a8a77174482cae93f23665b3d5f8ba4e8596f4fcb54cd5d819fe2ed054ecc797667c6c99c9c5aa2eaea67032d684a2f0b3fd121d17a4fc8f196cf57e2e45d534d6164ce4e15e3fabe9fc5d5d4ccb5819fe41))
(br 185 (br 50 (k 7 13 0x9ca4282c5c90c256b5744863697a4e7fa161ff774fe077919633e365d93393a164fe067fa5fc119633e365da5e939fe8593f81ea457726528ffbb91d4459e545114867f9d0ff49d66609293667e5459e4a551a6e449f9214a62e484a949d1b6c56a48612b5aba475114255d51539544a8a8f214bef385) (br 32 (k 6 11 0x14b22eb5ddd352a30924e8da4214657ace2e42d1b2ee064152f49d1d4857a216979feb318c6d40cbd26de4aea2e5761242a6a5a8de95) (br 188 (k 6 12 0x14a6a8cd7d335512061999aa894c819034bd762a636416161d10b4bcff5991b42d522ee065e8e1485510584eacc9f2a4bd0e9342ce2e908bb819527d1333650b8b91154612215323796a95) (k 8 15 0x33d0b3652916599abab5a246c939b2aa294a5e9092746d1d4e497c452144db433e365da068588bca4a5ce51d484859174fcff99aba54612b5d2512334bb33c9342c2d5052fa96bea76a89464759a90a5e8905e144fa4254a065657552c8da22cd4152f486da27d2140ca92eaa591b4459a82a5e90db7524e551445215149a0a3332d52a45d3f54d5d4873a19f1b2ed0342c9ca4242d334bd5d4256ba4a270a1d)))) (br 221 (k 6 12 0x22e9aa5e93aec99c0d0b2129ca52909032068597d7d1fe85d9c90b353b44894c5ca92f5034843a4e4a3c84824e5214a44fa065ea24a785) (br 41 (k 6 11 0x147594aed44d9206858cf8dde4aca7290a536d2764cccf34cbb8da5e939fe51d29365338187f2ee1689) (br 32 (k 7 12 0x2f48da2e82aba6ca548da0aae9b24d1fe8da1755242b2aa29ca22849b22f442e2e96a4ed92435d2174727e8b93f81c6ef3852ba84a6a49d1b484a940cbdaa95d425350e8d52d49a57488c246f4d52a2d47fa674b1666f0d94162e819ff774d4a8c270b49) (k 8 15 0x545392a3210afc5cff4b5276c91dae90ba396f4fc5db3e377921682a366cb625a91b99a8e45d53b5abb6d11d8ba06ae9294164254539266a8c86aa2a4bd40d2157499aa2859b355c891b21694a6a6ca0b172735d5ac99aa309a490924ed92170521747242819531bbc8bb365054ec425b299996679212a56745d771b267271b2aea67033fc4a582a89c288c2d2fc2a24819a627ca98d9358588ec5c5ac0d5d25282c86da1298ba427d09d8ba64b51b3095aca8d74365298b9479992184ad648539aea245da4e45d5d3660651e16485174fc5d952cf8dde70a5a45132499c6c81a1747574d9416921d))))))))
(br 86
(br 170
(k 6 15 0x17b27d5d4fcbd36c1931b24cab2cccb67c5c9f9b6a4a73334b46791159c2c99c0cff282849b299c9d2f)
(br 164
(k 6 15 0x22f35415090b7aa31b67a8f1108bb3d3f8dc752d297291769cadea0a8e94a1296ccc1b6bb8ea528ba969986d996c133e370b13f94a7282a228da5b033fd2f266819b28da1327)
(br 188
(k 6 14 0x1115052746c70a528492a549b25e99317182db23a8dcfd535744e5358ba06829fe253173fe1288a5a3fe3a45d5d2a50336d3f8d91d5764f61)
(br 194
(k 6 11 0x2d711415095655d10b8ba06a39fe93ce4aca231d2234512a45d275aa0b290c925339365118ba4e445393049fca666183174b4ff49d1b5a95f4fd5384abb61)
(br 200
(k 7 12 0x23a9c93994c5d0b3fd27272a2a5a84a4e82a373f20a96a4e8dc0c94a22a0d4ca2d746da7e849b2236dfb3c94a6a9ccfca8a538f196699775f8b8a5c5d5d4d5538586c983174451b4b606475fe4fe4f61)
(br 206
(k 6 11 0x19247529ca8cf4cef655c5c4a62e9996b0354d5d4fc4cd3541652939414ce368e83fafc9cabc9f1333f95ecf12999a72b4d7c88a733f8b98f5a55f4fe1249ebb61)
(br 212
(k 6 13 0x66a7254a97171298ba8299c0d5d272a8cfc9aa0a84a222b7178ea5a94873d9f174fd5d998a5c5d5d4d61645d054451b4b606475fe4fe4f61)
(br 218 (k 7 14 0x217294bd2746d054b545474649b270ce5111395a62e49ea645dc93354b41606aea7e591454e7324094554aba5ea8464aa232489888a923ab516466a54bd415359491bb4929335279c91b49d116c9534fe1361) (br 230 (k 6 15 0x5492d4452b9529496dd50520b450e12d72a52a0aa29645f6529ca3a528364bd8b9fe85ca52746d2dba8d95468ad2929334bd8295933d4742cd94a66b61) (br 176 (br 221 (k 6 14 0x63caf5bd5f3fc859b6e5b048bef485a8e7b10360e4c85a377726a6da948dda494a5a99a4e8da133f23693a7ecf) (br 185 (k 5 9 0x2529ac5cff22f0b444a2a6b1b22eaea6abbc7527) (br 182 (k 4 9 0x10567abf173fc82c0d534fd5d) (br 233 (k 4 8 0x10931eafa7f1714bd1c2cff22e99c0d27) (k 6 15 0x1836f20685ddd6957cff33d3f177594b2b4b394d53b8ba0a7fa1288a5a365114cd095452d8d8bdc5d5d2b3358e9333664fa3))))) (k 6 11 0x67ad31740d535753f2ba46e062bf5b33e2e9feec4ab5a54aba5eafc305115472a528ad98267eed3fb2a0aa28b336d7e592d68499a16b514e73232502515525eabaa1)))))))))))
(br 164
(br 74
(br 95 (k 5 14 0x9fa2ea8a8cab67a6645d771b4bcff266a58a6a0c9f8dc2c85a525496a669b3032525a97adb) (br 77 (k 4 8 0x65976d5294b533485a5267af4d9) (br 185 (k 5 11 0x2230b51d51365292529086db056a2d5358894a549854d505708bd2edaa4259a4cd2f49db289) (k 7 15 0x1827518290a7488d44d926a82ca446d55213754d582575525296a1fecb40d0b46cab2bcd37090949d214a4e15e909669334bd2d49db289109a89b29484463640aba84b04a9294b52f494b84cd3651385))))
(br 62
(k 6 14 0xde7facc7fb6ca90cd5d9b23061653252a38c12d4d5386166cafc52a7e9b176679a627d7e222b0a53654b49999f5525335608cf5a8754d4a52746dad4d3648bb1fc8dc0daa4a4cf668a940db289)
(br 56
(br 68 (br 108 (k 4 8 0x45d6b425394bd2d22e82c7527) (k 6 15 0x1414cc6aa5e819fe93a3a82ca539183212641ab2933e2e7fa4ea3a3685b244cd2930642a919270c44a3aa309)) (k 6 12 0xbb24cd959a7e515823693494926859b36d2165d9b2bf176859b2424a096a84db57e1ad845d9b29b))
(br 44
(br 68 (br 194 (k 5 9 0x2f4a9334d92529cb550917b0522eb5a1335129416429ca12b5) (br 38 (k 5 8 0x40e8e40b5490a12b529b0529b351095a8e1828bb6aa6b73) (br 182 (k 4 7 0x18264b8ab528e4b61694b549fd9470a2305) (br 26 (k 6 15 0x29ac92a76a84982b51d4a3a1694b5494d948ba9a84cd45ac14b5a2e8496a028bb65a6c575096a86ab25093056a9aa0bcd0c15a8ea51d296aaca9aa0b73) (k 4 5 0xcf30482cfd6919e5952db4a7ebf))))) (k 7 15 0xff5994a9f9825a8d430a125a8146c8c2aea125ae1442cd9599933658242cd9b493349e9a3667e14e5dccd0b20b51184a6a7f29367521b2a50eabcaa26cb046ccfc3a2cd694ff3a4cd0b4a4d9c294c6ca6c24e165d9b2bf))
(br 38
(br 68 (k 7 15 0x11b44509715755948493e28a76d519f0529b351b2668cd3a86697b551ab4a22aea2f4a93356a273175056b425aa33e0a4a66ba912745d0b4bcffb4aee4a527a6a7e46cab2cd0b67a6c2cd092a4bd3356a4451d4e5096a8cd2f60a2d5093366b852367fa164ccd98185ab04bd325b6bf) (k 5 9 0x297935dd692674d1b33f0d9598f62d5829fafc5da166c905515352d4d55fe14365663da7e9b))
(br 32
(br 170 (k 5 9 0x266679096ca1642ccf3653689055414d9599525e9b61bd3542506bf) (br 26 (br 206 (k 6 10 0x22e998e1304de4cd5da590b3feee84a6a425174da245a8ff59ad23d8db52a7e4cd0b40d273fc5e952051829fad267a0d1361) (br 68 (k 7 15 0x11149c64a22708b5609bc8ba5a88a3a859ff7722e99abb4b4d4bac24535115a9aa82a6bcd10b8ba1242d6a9b1b62f4cf45cc0e3cdb4fe3685a06939fe2a40a4cd4157461425076122e5aad62bd3f3fe663361385) (k 5 9 0x10b4a4d920c5992145d5eafa7e7fd84a88c9b293a6ca53851b29b))) (k 6 14 0x304a52a44d5829f99eb4a245294c9f99e9b1b65eafc5a8c14147b294b3b08d94d9293657e45d275ed5313c6348488b6d031b4a92426d952889aa2aa122f4cd82a6a2f4a95a8151385)))
(br 26
(br 77 (k 4 9 0x4a4d910b8b90b45d4e5aad6ae93f849b289) (br 176 (k 6 14 0x4a4afaecd920b0b0a3acb6f364cf4fe369990585a064ce4e7fa249f89fc6d0b49cff40cd30de84815122f) (br 194 (k 5 9 0x1332d5090d942d298b855c5d6ab592133493dbcbba073f3fe665461289) (br 68 (k 7 15 0xcf4a50b2369f9ff3313f99ad42a8ea52acaba9aa8dc5d6b2735d414d92d73528e41617091115a8eabaaca6a93345cde45d33a591d35505506ee9a95151d0b84ad619266ad47522284b5575223054d79b73) (k 3 7 0xd951d291fcbb24d0b)))))
(br 20 (k 6 14 0x9f92742d9eb493560a24530a92f512bf28e94a166c8bb4d86495284982b529457d2f5db5488d9490a5270a23051295a94a6aaea4460b614489d23c6aa0a8496a895fdb433c93ccd0b3651355) (br 170 (k 6 12 0xbfc6d2f3fe8e49d9e49e6649db24151136e16222cf1b70b36536892066d8d9598db51d364ccc11eccf478d9298cf4cd06bf) (br 182 (br 95 (k 5 7 0x103176db1766cacc6da6c6c99e8f1b2532664ca1283) (br 68 (k 7 15 0x355755948dad44bccd6a8b35aa0a6f0d98ba0a88a5a8ea167fddc4ce434b10b5aa0b090c94b5aa485515a9213851182f34414d5a0af2b5a2e849215aa6c40ccd6aa0a46d035ad843546d4c86a982992a88ad8ad6aea128291b4256b85) (k 4 7 0x51d2942cd928e85a526cea4949b3851b29b))) (k 7 13 0xbb3646ca6c3562eaead65aa1299909659514eccd22ecb1186ac5d094cd062f4bb192db34cbe890a5b08a514a5e9aa5a94ee65f89ab042eca38da16cf19e6ccfd6910b366d29f90b6793f33d069b09f2f42e33d06bf20a45ca72654a36cbd40ca95ae15121d)))))))))))
(k 7 14 0x28e998a0ccd4790aa2c11338ba429f9665496a51d83090bf9999e85b842a5aa4c96a33d831123699a5a97b648d92746eb6112bfc6d2f3fe8e48666859b2113114e521dd8609525a9c2bb51d0b3657e19abb365362ba99c85411a6658ab574bf9995f2d4bd5d93b6cc5c212a7b7a7ec78e12bcbf5d9b31b11b52f1e426de476bf0b141426526ca67272128ebfec2a1))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 0 := hmem (153, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, false), (158, false), (161, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 162 = 0 := hmem (162, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1.main
