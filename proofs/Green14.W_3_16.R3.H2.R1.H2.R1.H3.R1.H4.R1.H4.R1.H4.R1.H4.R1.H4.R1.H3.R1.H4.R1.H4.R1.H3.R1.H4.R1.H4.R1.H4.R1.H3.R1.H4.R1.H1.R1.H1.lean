import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1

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
    ClosedState 116 238 (0x400081800000004000000000000000000, 0x15c774004000000000000000000000000) ∧
    ClosedState 116 238 (0x400081800000000000000000000000000, 0x15c774004000104000000000000000000) ∧
    ClosedState 116 238 (0x8400081100000000000000000000000000, 0x15c774804000000000000000000000000) ∧
    ClosedState 116 238 (0x80000000400081100000000000000000000000000, 0x2040815c774804000080000000000000000000) ∧
    ClosedState 116 238 (0x400081100000000000000000000000000, 0x8002040815c774804000080000000000000000000) ∧
    ClosedState 116 238 (0x420081000100000000000000000000000, 0x15c774904000000000000000000000000) ∧
    ClosedState 116 238 (0x400081000000000000000000000000000, 0x17c774904900000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 131
(br 138 (k 6 11 0x2529da7afb4b52b44c44cc395a2e5ea34a2a429794915e5aa3d299592b898a38db4ca4a5252529506364acc346ec29ea6c11eabd265696a764ed4153e524ee370b) (br 135 (k 6 10 0x2ce56a1aec2ee86564bb174a59db0c26d8650d771b44c5a9025296214a6b1371f6187360d6f0bc87599831cd5e2c4a52bd2610b2b50d76d3) (br 141 (k 7 14 0x1a67dabc9f2fc9b30ca0a1a3450dd29599290bdba424353da8a1417e5aa8d1330c85a89214fcbd44cc3a191f2a6af10aa34fd0d45da685dbc3992921a611cc856990da8e044ad3f69857b4d364586991ac12d4b951a274b121a88c328d362c2aac853f4ad17a1890a9b3f63d6f1325aa4b1f14b2c49b4cabcff6985568292c851743616bb) (br 159 (k 6 10 0x10d21b213fe96d356c52da75312646a8650d8626c7159899215a72b24a29694953a89fcb7aa3432a2a4a4a2ee529b90bed3b) (k 8 15 0x2575d25e165196629e94c2d2f50ede89abc4d9f6858bda194151d0b25efb0c394d0e4228f0b56d2f2425ed0edebb08f43656525414ae264a4d14ae865ec94a8f2b22ea3a9f0b1364a577439090ad32924fa1a5858b2750d95885adf432574790d5c42d25369594ea1a2bc8ba1ad355cbb96d445ea565252b4e87b304a35c9fe2b3612c551868c18fe95a862cca38f925a3b4c435a6a1936bb136a1bec0d6d350cb396953a0c2e434b143699f634d4316b0b51e5613b553421ad24d194929554d1a08c322659abca328653d2e29e9727b4ca1a167ddbc5ad714be923ecd1436b2a0d2c59a569e91186951244b1a4aee5b45)))))
(br 136
(br 137 (k 6 14 0xa3143948abaa3431c5355064a9ba57032bc25ec650d2b546af2d10a0da96dbd819a93781a5686c6c929930bed154525968da469553449ac9551ae9355155526a96c96fa545454de1b27) (br 125 (br 77 (k 5 7 0x9ea1a92ad4425123da646792eb124a6899e55962a5) (k 7 15 0x12d25e96df481aba331764b97c689d56713784a5a9fc9446c9722d0a3395e29497518b92fcf62e4d11eca31c88b2ec672bc52a8c8f3525a2c66b5127a929038485a2c899305621625720c6d2be6a14e51a14592c49bc26be4b477194bf2137916489a89fc4567a44b0ac88b245ef2256c1b68a32c5a20dec123d7286a3425b4323535688bf92a1a71)) (br 129 (k 7 13 0x3fcaac6d2929abe8a72fcb52c5ad5f5a2b0cdc95afab935226d3f8d9512db358ba5257c7fcd49b50e573d0479b541b692750d5153c36cd6ba4fcc0aba84a9f352127f26e7a2a2abcdc8fa6c942372757c5fcd56a33cb325d6249d35235730d) (k 8 15 0x12193c9447d2990cfc47d2eb34d48fcbc3448d5588d5c91f0f45d2d0bb87a2f3d3fc39977370cf26ac9aeec611731ae52911793857d349739aac4b8ce862eea622b35458b91823d8852c532bb49829532bb4d8ae93d96c3c94d5d214553f0c14fe4a87c9d862862e50d3dad7274d43da6c7159cac5364246a6a13242b129b4d49fa5b2729b1f0a3b790a938a32363f43688468fa96a0c412bd721462fd86a9a8735136187379aa86d12a29ac5e7a49c369773524e6094b5317619d0c8b0e69b1361b66aa1a4ec39589397655a8ca72bc9f8bebf1355d936a998b2658633d46b519eb12e61b1b))))
(br 96
(br 146
(br 54 (k 6 14 0x1810b56d246a226a59c26f246d7db4ac454569588e46a47158873291632156490a129929ea893e4866e4d52b5ec23a07212c43127e36a5) (br 78 (br 64 (k 4 6 0x2cca30aa7da125fa4c83) (br 172 (k 4 11 0x2f49f24c82450c44d284492443d8ae1c8de71) (br 94 (k 2 3 0x2cc2491) (br 88 (k 4 7 0x931bc5995c410b449c2491) (k 6 15 0x1a14998643ac2b91d64248b02b4aa23912b2a892269093aca434d72c0922126a38de9aae45ce04eb41))))) (k 7 13 0x8da949142559081a8af2b4a5220a12ac94a51c20d6509068955594266a5e495acd3793a0450499584aa27da6a51ecf42450932238d66a6be95913e3fa96c221693d666e13216d643a96291061bd93ea58d849ad6a384753c9f52d0509565732d1028da52aa95f129afd646895caf16881cab020e29a89f2eda6aad652942c8258440b45790de40ea459848af27cb34895d2369bcb54abd)))
(br 158
(br 125 (k 5 10 0x49d2d44c89aa242abea188593d644de4e8ad0417d5d344a193c24104d12849da1a5f29) (br 149 (k 6 11 0x2e4a50a587a5a5353793d7caf264ab90255da6a18a525cb527d1a49c7f236d32353222eb923cb09029d4debe14b1b54cda126bb2cd5f5911b50d45c3981a0abb29) (br 155 (k 5 12 0x2b335619164f97a5dace30d512ed739f8bb8bc6c505518da265062a9491b44e4f03) (k 7 15 0x2d6a5d0c8acec286c3106d328e6a22cd35e84ca8c8b30da31b1354a6b6bba2a0f6a5c9f4e116b54789ad6d772069aaef4b4ee8647d27c4893d6c6b52d3bbf83d8d72747ed649ccf4565e14a3b932a30839a932c322cbd54d038d9532528ac0eaf13))))
(br 104
(k 8 14 0x998da8c8d9cc8322c9311b0311540d2645c2c19e4e8a916878f681a362e4b529c5ea52412646d69921595154a446a84b961cac46d17a18aa24c84a8e4e22a37a134d4b46d3f896a131b1558da5f2945d1a256af49e16fb2520ba5cb0c5c94e9321c2e8c2a52665a29425d86a72bd7a4252d14329146439264595c52a0c994682d6db2936c4c30ca7698d339896b0cbf8d916112c3898a8943434ed1311acea5b1b51a171f)
(br 92
(br 170 (k 3 5 0x8d11b0de55229a69d) (br 182 (k 5 9 0x2064b4b38f91ac311a57ad4699666f12d23529618de57cac2be56fb) (br 194 (k 6 12 0x42d2b12ba0a1290d357d25694d744d14a5045a8e461a94412be572d234aeafa949414a4a59691b1325aa691afb) (br 200 (k 5 8 0xaccb49d534a0ab290afa50d214ae5a4ed8484a068d) (br 206 (k 5 7 0x40c8ba070b186c5c6ca1a9685a371f26a8192d8bc4c90a06fb) (br 212 (k 4 5 0x1095a50325a8dc8485a0648529959094a62761) (br 218 (k 5 10 0x14d4d48d09fb0a9e5f91b2d057d05354869a57d29468c595f414865b2b1174ae5abec4c9691afb) (k 7 15 0x12bd0aeec9aff21625590d390d5c9aa134d26a84a42426e252cb446cfe4ada69d21296ad28d226b58de7fa6a528a0a5284a43a50fe69d744fd2b4865b8d2eafa34c6196a90cad4f2574312ba0ab2908f537a68b340d0b34c8496b1316a37cac859153a1865aa6b2d4a44fa070946d8447ebabe93750ca553e5a47d1a4a626485f7c1))))))))
(k 7 14 0x1cd2918c81a2e4a62aa8a6a8d5f447d7e0583a208ee0eea991a733fc8f95d3424e268fa569d2428aa7620690994892fe3650d2f5355b5ed6b1a74b22b3b2425ec6e3e51469a4eaea9a4ec84a7abb291455e93b419585eabaa693b215048dca494c25157d9294ac4266a81a5621d129d134b98ee95912bd1b62755)))))
(br 141
(br 76
(k 7 12 0x5d9064f9a30330c344bfa38d1484ba535fe379b4379fe1f502a09426887fc84879f951504d14fed22fcc317e5dbfc6fa69ec3fda23887dbfd9590921184ba2f4bf379020c32f67a86aab596a4823fc812a93d5054d48612890d326d86539565792b26d610615257a96a2576a5)
(br 66
(k 7 14 0x9f22c208419f8415477ab4831936c327e9a7b0631c58618d164d946cf27a848bdacc545a93e5ca24559352c75926aac8bb4d26a45d43a8963acef59e2b2cf0d6d20b63fb0d7354d0309d3d8d240956a39f88b4fcbe06f4e8bac32d453af4ab449591c47f1a29b42e2a5709d55872348ab2757a4fa2a2f91558a0c689061a4911a30948562344ba6d)
(br 81 (br 65 (k 3 6 0x2e49b34cd12bcbf) (k 7 15 0xbb16a6193f5f936cf0b5678ea61a251529438ae240cbb2b284a26b61763aa267e18646dbd032ee9a2d4d122430a06bf2ec9b6792d2349b34e2a1748d2ecab2e54b490892851a8a9494f513435256788d53857057278e67b136469a715618cf454895d82bb0d4a294d35ce2c3448926d27494929433d26a16a92a5c4d0d679a65f9724dd138a845cdd252354aaf)) (br 56 (k 6 12 0xaba4b3c618ae5f2920e68ad257a50839a068ad256a0e68ad257e7b1350e6c3679a60e69b22ca129c5389ec32fcf78b16a6897e469b461ac4af) (br 51 (k 5 10 0xb912550869a04a15a94abb20689a2cbf14a9b0da6794a8f) (br 46 (k 6 12 0x344a10a14869a6d0fe579724fa9445956cf1865d9f6235160e65542c8d1fcae1022d5a250cd45397a5a9765f9fc50a350ba4894a84d1484da2fc9f275067b) (br 36 (k 5 10 0x9f1b455902cf294528b92fcbb096bd172a5208b928ebd295a2234a5508bb2fc5720d027b) (br 146 (k 5 12 0xcf204a5159425694ed4d4fe92176d344f162ed062d4bb284da26cab2e4bb27d4a7b) (k 7 15 0x5796a6d0e645956cf2944d8bb42c9b44cd322f162f48d2750da49062fcb90b933e422e5a31f23f3d1036887f49d42a0a432b4369a7b19e528539a34924e85936899a78b20c3ba7e4f8bb26d03959f686d34f63f26a859a636a1a6794a15c4ac9b40d1343692c5d8c15da24896d2142c8317e485358fa7a0daa1345414865686d34f635)))))))))
(br 146 (br 81 (k 6 11 0xfec329ad10ee9e8ca68ae49da26bf206bb156348ea4093e41a5c4854122681b44815c8d35593d26d7657a94818e2899a65293eb30631fd2750cb52fcbb81a5a2ccb52fcab2bd4b4b626cf) (k 8 15 0x40ca1b0cd3109698b9819131c4c318c93a12d3c589d2c49f206be27d0697095a172743d034e8fb40e7e40c674bd16cf0c342e9e4853f95a7a4d9416055d0ce69a5f274fc3387e9fa1e97d4433a7ea1a5f21af8bf244a141acc2c45d28556329099b8246a2b11761a6d20661884a4d470c315469425564266e86d34da0cea1a5f271c461a6c205765ec2c38a8258a52d359881aeca72bcb330cd106b1e4835d96668aac68a054a990bd28481558d3424bd4f47d5c890ae4b3284814e94724c4ea0491868a389a52902ab4a4909030d4c9ec284ab22c7f5f95e2656a1426894e40ad4ab1424f956b91163faf4bf3d8959a2329ecbe2ac8b3441d4fec317ad34b8245a63fb0c34d86ab2bcb11a63fae49f52895b0e4ad170320630d174b4b440c7361a1655c9d9e8f)) (br 81 (k 7 15 0x86b4cbb4f5370e24ca4e2ce128ac4c4f67ead92e52bec90a064864e7f85999f378ba7a2e4529fe9ab0cb326abb2433b8f88925cb31a2a99672d1a259aab271a2a8c0e274322e6988ba6b271332d899432ed3b8fa068aa1b6b0295358fb0d173fe865985a9674369a062ccb4cbc56e5f2752c4b9670940d1589a1b610972950d89a2b5726a97a5a546428a85656b45ca54d4ff61d0cb30a55c966d38fa1b4d) (k 6 14 0xa755c4c8b0e645b0c95a1ad315efb21a47d2b43d1343486da527598d34ae9a21b0f42527ad849986fb4acd39f889b4d2752a644b9a643d0d24f214253285)))))))
  · exact (br 158
(br 82
(br 104
(br 140
(k 6 10 0x1f72711549c4d9725198685bd8612d2c0a14bdb4f1549cba20c35a8c8b26cfb524af4fc6c49511a788b28cc10b3a691b3fed28aa14bb03)
(br 164 (k 5 9 0x13721e36937b08b74d4ba4cc6c28e2a8192f4d21e5be372f29b25) (br 136 (k 6 9 0x44d170c32ce570f145bba9a43ede08e851a65d27c61c0c6c30ca334e367dc5456d1b4dcff95a2e4fe4b03) (br 168 (k 5 9 0x9b9ff131134dd63b788527f022d48ea249fa593f45e4f1b226a7a4b03) (br 176 (k 6 13 0x47d2508fae92ea5cb42d3a527db742b1a5aa5aa5c6c43d3b496d245d71a6c9c89a367dc544b54546eb646e7ebb9634fe9b59) (br 180 (k 6 10 0x49449e86a68c14b64ab92ad452fa7d95e494b9a6903b1c6c92a2a8796355d4b40d2d5c89955963082418ae5796d4d8d91f1071b265ff41) (br 184 (k 5 8 0x8315d0b1b236d8d6424f598db042de4e49eb34d22aa6a5b2f) (br 188 (k 4 6 0xc2a2b1b16da0d34a6d0d2f) (k 7 15 0x8d96da695792ee4aea2aaaf2449e866352d8da9a92d648d89b2157792a9a16393a2b8d24e96a375955489a2b5da0e64a6ec45b982a69595764a97e4493adaaaa2aae91f5352526ea6a8b1bace2440d599295310a4d9164c9028e8fa02ab37b1a624b274d4d3476b25d13669a7e3646e5f81)))))))))
(br 92
(k 7 14 0x4ad1b2aca344c95a2669a044966a18a92222d316e3ea8c834088d34cb3030931199aa7283a1562188b728851ce5254084e50a51b4cb788acc28c6b1ee0649a5640d669f1568198608530a96ae9696164e81a5a4bd0482188a249502bd)
(br 68
(br 136 (k 5 8 0xb21892b9aa2c8b99e5ba045b8ee5a99e26587032cc5b9669f) (br 64 (k 6 11 0x2564fa0659adc5b95e8f13e59a8db11375f56f5b9f651a0f911138388327cb35b8bd27d174789f51d843ed7a8b8bb26d2759b2246d27a0a0699) (br 48 (k 5 9 0x1a65595e5ba6a8b0878d8b755a6ec8ae2bd40c4795e9f) (br 176 (k 4 5 0x26a8b24ebd27c83a6eb3) (br 184 (k 4 5 0x12f29aa341c83ce43e97a04a6a85) (k 7 15 0x10b992364796ebd1334929b3513e16e5d8d859ade862568ba3e5e5191b8385d6155de290327cb323697a0ebd0494663697cd50a2369baf5494c8b76b481d269b41055aa7415eaba1692ed04855366bb1107248a341ca234d322f672311512f5855742cd268228c994e46391))))))
(br 62 (k 7 14 0x1a67d9768118626d19a09025399e1ec855d95e0c2368a288b0c5334d6e8b11b458c2188b72d6222dc8510a6d588275379cadccf40c0c26e06959411ff11205a623d62579f667a7cb0a6ea98622dc8515d62264a7916b7409534de22b31372c91b3c932aa88d9fe852dc7b3086246d372891b09b5bce52512e3688e4da6502bd) (br 140 (br 38 (k 5 8 0xc30cf30672a78bb03065505025dd1f60af434d825b97a9f) (k 8 15 0x34d270cf30cc19c8a9a6ec130e9e0cac12ec0c40ca311c47b4d8240ca334d6e9f0b2a290258a22b308dce525409274568227481272651dc9c93e8f60af46154d8ba7e29b4f1369f18230976061662a2f4811f69f8d84424b3918261d3c5d818a7b0485175394957a304b72f53e204b1445661d0a0b04b18189ca9f03458c133cb14f82c8923c872c15c57a292bab8a92409039a93e175661957a35061983391834f065609760620e8ad055111e1cb057a22c9b1a64d9171b3ed3e2dc9cc1d6641)) (k 6 12 0xc12c469a069a84ea369b944815e967510819cd845dd1f4d5823097940ac3592065994f409274b51d5ed0481a5b11))))))
(br 90
(br 104
(br 66 (k 6 12 0x10d3fc8f2e4698a32ccb125e2626e067dd7c0b2a70f4b1699f65992e4d904225a63d93b34cb9519f649536571a621d367d9665892e6d) (k 7 15 0x8d33cb11ee9a1089b2488b2e8cf1b1a63ed133d89b248a62343d2e8cf1109b3d96640963250468431bb08ba11246c6e9a4ed51a188b88881a36812c64aa308f558d31cd1a4f9162376350d3645527518891ec2248da6ac288a4a9b11eb128e0645626b71022f49f134694590e4792e368872f51211247a8c6d25d1ac1))
(br 92 (k 5 8 0x8751a049d1464ec0c9c8d34d6230d14655a4e4b93ab32863f92e8d9665591a9f) (br 134 (k 7 15 0x29641cb21643a1a88247513392641a45b9f5022060e16e83e046b502c493345b490710862a6844c9908673951a55944844a04836111b4ed133fc818eb02aca8a20e892086941d4526d4441ccfa28d223ca341c85585293eac42deb2ca8aaa28d326cb73e9891369a9a426eb241654ca9544d91a34902ae9f51311) (br 146 (k 5 9 0xb72c859348c21447b4124e5ba04a39025bac511) (br 44 (k 6 11 0x9c9448e8a32dd07b0b3a8123a613045192e2dcff42ac22de9a248620e4c21468396f610ae8ea0ec0ce5022dd627d) (br 38 (k 5 9 0x14d212b68d2515c4ac8bd848aa468d2c118424b6b1116e5190aa0a227d) (br 32 (k 5 8 0x60a74409663d1826d21260834b0507d48c18eaf4588d24086d58481526722c48541d11d4a3a7d) (k 8 15 0x2c49c8ba81111536064f9665ede45e623a92065985ba4e812f4318a89ca05411e49c984bd0c6d2a6d84b08b70a35bce45d409171473958d24266062653907a3c83d348aac10fa8e98442a725116711899415c42cc7ab8d854d4e6922146127281167113054e22c69956bd132304514e92f032fa24888a22f562099888c228c0c8b2f5122910216681162bdb08bd1b4522c44dec29c9a64dd6e81a490309781a2e59c4c40ae2a88c34917a290da1150259a9d1235))))))))
(br 94
(br 96
(br 104 (k 4 7 0x45a9c4c89994acc973ec225a659a7caf) (br 146 (k 5 12 0x2c4538f25b9624795e34cb74c84a0f2a7264da2665a105091a53a65) (k 7 15 0xb123489afe9ba74af27c206654095f1b50a4ea9ca08a09628523612b6a8a1d13a5793e294743508f27c974281ca6a5bba29d328a7274da949623c9044e92e5793e588f246934a8853c6d534dc599a62d1665b94e0511a3f9a6b20fe69ca8d4aab5920a3215f53a0e5793e2d0fe469a6da2ecb31acd314e5992e4f8ae57d0430cfe469a46a58db0ad2991f6a1d66124de3a89)))
(br 131 (k 5 9 0x4d9f519494b95c41646a4488296a2b6116f2ee36a58b95665a8ad044b95e3fd364f91e43532b1) (br 91 (br 138 (k 4 6 0x5c5414bcabe244bcfaa09a36129f39) (k 6 15 0x5e56327444aa223a892e443494c2156896889926cbb288bf5b1126d0994e5138505e34d43ada277709dc0889b085b4dea21370368cfc4c85cb464a496c24ad3f97881a2669a0672b3)) (br 76 (k 6 9 0x8925c87a4eb34fcb08b1584fa5451339141544d14fd122753f21cf71b1669fab6b09413e8972094126821475a325) (br 71 (k 5 8 0x93d6d1533c448da26d9e204b18ac6c8dd0c58ce45e458a752e2747f26d9f25) (br 141 (br 51 (k 4 8 0x27461204d12e4af2c43da2aab) (k 6 15 0xd48e97208268a251dad8a89a2899f8da11aa744cb96789f2c4ab8aa1445ea258ce421cf61f4b9204d12c59f2509d3d8854499e2acb18a9244388933c688fb154294c5395e345414f93a5d)) (k 4 8 0x4fd561453a655a47d2c2a09564eae44b93ed1)))))))
(br 78
(br 96 (k 6 15 0x8e8aa810b4390fb84a3b411664d50a512c43ed1343d1d4660628c8b1fcfb30cd3234bf8ba5647455424c32646959a2416709516326510216872a09622ccb12646932c941b8de0b25d1a5662353eb9) (br 64 (k 7 12 0x1a7512c441d6e42ac2591052504db3cb3519a612b9cacc6d41d6e206a0adccf3d90734ca7a0eb74949228c7b2d2b7b09612dcfb2fd327d1464c9135b8458e64dade06256b716f035995916e4c9f5a641d9e89) (br 88 (k 6 12 0x21e7326c935b9494353251acc49a6b1703990a37adca3265664bc0c41d6e5f99e5ca7c272929f5095b8bc9f43ec35326d) (br 176 (k 3 4 0x2dc69d255d23735) (k 7 15 0x2dc9f26ab31b45b9665921a2ca6a36995190b24fc941045bc3d0949d669a883ace2e2e45464a67a9ab3818ee11222532b7206bf45861a245993eb9108b32acaf2fc634121a8c867a9b2722e9ac6c67a9b0308683810b74285996e89436a371)))))
(br 62
(k 6 12 0x1ff111b50d144133033693e1b56624e5b9a7390daa296683c661ab12064ca341b56e12f499464c8da67a15625995ed11023b9626893e25c598eeb11844bb450ab9)
(br 54 (k 6 12 0x46c8f20469688ca44a9c44a7c8d011304614490211a2ac44612061a1362aadcbf304a71825f91b5ba14af68a6484a728c88225c9946da24f8d146981868b2b1) (br 50 (k 6 12 0x8110281b22b88c3bd2242054e47b04204b722d46579728d09a5c9032e51ab10c14091ac288a990b72891a3088d88820b02851a5630d) (br 46 (k 7 12 0x2dc30d4e3b97ed12cc9325c51a341a28115d1a8911141cb740a066083caacc16893e1568128c4448951c0c8895d609024466a51acc888c30d10f40d1b538b351b450ab904fb0424a24b368860b451a928d14461a99) (br 76 (br 146 (k 3 4 0x9f608f71b) (br 134 (br 104 (k 4 7 0x2c4a68822a8d297a2285) (k 5 15 0x2dc22469428aaa2c440ae7fa15110ca3a348ab910c45d9046158420a042368ab1)) (k 6 11 0x61304b4a22065795a68aac8820b72fd8258c6c40c9c59c3c7ad147427ebaa48a32fc14512b7146c12c5a28d))) (k 8 15 0x2051d1344f97e1a69f269664b8d2d122427caca3223a8923c83a8b448b51840d06d127d6e22e815d92e1bc9f57a34538823085389b5f15d07409713063a0de811046186843a9c8f0f6a325c4248a208ae2d12e4d6891928ca72ac88c34a09831d34868c6cb71443445f55c449741cc116e60abc9f46ae44089a28c8f12e4d11e4115c5b9f688a0c4fc6da228c9792867a0f451a429e7246e32b9868b920e6788399e852dd730d12e67b451ab1))))))))))
(br 140
(br 82
(br 138
(k 6 12 0x174fab7893a3cff2ae9ab087d5be72b70d189a572f0b18193e16442a04915e8535412f549de9745e99a58dec5b99a5e95e9f68c6c6897a9ca3e9790b47d2f90c1c26b1b3fc7723e9a135555e91ac1)
(br 129
(br 133 (k 5 8 0x19ea69628f08fb79254fadc8d89724c3791630a7d1e68972c1) (br 188 (k 6 9 0x12518659c446199e669771b11ed32feaf939535114493523721184a6ad2ae8c2d12e87f27695a9c894fadc4791b3fc8f699a2c1) (br 168 (k 5 11 0x59a9c5f53a479fe9ba373928688a4b4f13645a369f16e5363688a24a796ed1) (br 193 (k 5 9 0x26eb71a236a931b26f1123ac112744d3f4de4a1625dd3569525558da236f) (br 203 (k 5 9 0x276c105534d3e2ec94b74451b1536096e54e224e63747) (br 208 (k 6 12 0xb94443458288bfc4e5f6b5a8268c6c88a9e9cd15370d14856e609725991bbdb2211e9bc95173ecb94f8c111d9dad6bdc9511a78615c481445136f) (k 7 15 0x889825b97f8da76908ff2377f6ce729ba0c5c9fea2a6f5f0b32de7349182a6c7453976519661a23b94662d9145adcb923660af4b32e869b04cd2347d2f4c5adcb3162b94f8c1276bd981b5c9511a78a6adc90c6d1144dbc5e96660a22306f630511c889aa6ec1243254469e2e53e4848144513b52865ad6e4de2229a88974c5a774f9285dd35558d860a228da72831065ca6f5f4768fab)))))))
(br 141 (k 7 14 0x2261828328cc390a2c5ec5dc0a8a2e48990aa29c9396156917669987815c55128892ce442dec894088f1f6894893960af4928de2dcbd3ea164d8b733cc12f49b4594e304b133ca37d9729f0eea9a561365c94661a146149ccdbd9750c342a4e66d345bd27a6a4b6908549e9a5e99b4119b492e8d31825191a3e97a58a1461137271065391e4db353ed1) (br 147 (k 6 10 0xb317a8b9666893ed327ea9a2e5d91f2cd873b0b327e4a2dcc1a3a3f2b1a2bd8b33d95f95c4c344b9608813449f518c113ea3c1a8efb) (k 8 15 0x3ed132cc59a8e858ab28cb344edeaf25e95a869d92b2e451a5ec6c0885c1c6d30883a16bd45c85a268ba2c9790742d5eb311e7fa7d2b9cb4c5c907bd91254d3b2acb94dcff47672bb12f44d0248982958274d12e5824296f0b3fd079090b3fc9b28d3f572764ee1617669c5c9f146b39cd445bc852ed822ec651dcb926e898eea393e59a8e7242d2b47d135b8a3a27394751f4ee0e88d14176c1cee2e8f9864e56fa1a5610719aa390dbdf73f)))))
(br 94
(br 131 (k 6 15 0x50c2bd5753d1785a866190b4da765dce444d4330c9b2ee729da3e94d147da773f1f62eccd579392ec854d91323e94b0d3a4fc6c9da16698c38da2715) (br 96 (br 68 (k 5 8 0x1354750224e97d8565a0c240954e4b93e33db42749f2be8291) (br 104 (k 4 6 0xb32dc2ce0661a9c699f659a7c8d) (k 7 15 0x914251d1022ccb725c9f48a3b250855396e4792e4fdb4476aa29eda929252bc9f489c45391e5b93e5893a474e21d0912c64ab69292c5954756d49491388a44f9665792e3509d25cb124479928b10e86a26a9fa4e42a3aa2a74792bc4fa44b1389044f94e2048d27491389342bf5312ccf4395e212a2882388f2a745829d0657a04794b91a4fd272728dd1453966d895461a1659c253a65))) (br 91 (k 6 12 0x7129e84ac291544a1a5629c5f1ecbb2443da6c9d8189d69cfc5d8389a31b4ad0b40d36122d15590334d3e2d246c0d4f15256275a645a7e2749b29e06b3) (br 141 (br 66 (k 5 9 0x511c49141941544823d8db3f13e5547d5395715) (k 6 15 0x922bcab27c6a27ca7219131509a9c45d8aa726d4944e9434d82ea6a9d26ca761b3ca8869a869d4842ea1e7e13f4ad4781a8689986a72bc9b2ec26afb81a7d9e216af1a238aac41a7c43a9e2a7b)) (k 5 9 0x49d1533c2870349d9e22684a5eee1f44b9164bda65dacc2e49781ddc3eedea3cfd0b25)))))
(br 102
(k 7 14 0x1277da168d92b42d1b224db0d0b723e568690a44a422dcab29d3a8b05b9269f94e913681734d46c6d21214913d91144d2e11a7dc6d1342e0e0b723d571b41c9728ca720eb18ab44214a088d688cf92a8e3620e428f71b4d92641c8525e169f05ba9cbf1265d936b127cda4794629c9f2744e93eb92ecf611ab729cbb2e44f94e5d9731b448b1236b92ed9e122b727ca72ec27d6e51ac62b03)
(br 78
(br 89 (k 7 15 0x2c471204116772e6064ad431ed3b939a6c10d360cbc8fade97a7e84a2644c899dc4fade9da16b98181af0613e61c0d26a3a3f2b2ad3b44e4eb72bc2dcbf33c9f81aa69788b8ba3e2c53b22e26a327f07) (br 69 (br 97 (k 4 7 0x2348189eae90aa32ac97) (k 6 15 0x236060ef0349a26b71127da26a314689a9cab34c85a2669c1ccf25c81a3690a12575514fc38c6d214264a14921aa91b55438a2f090b43a2d2b7209212444f8de5b9649a2dcca20512c1)) (k 7 15 0xd32ac5c96e539870d1828d9365f87b22546304891f46f5b83e94eb725ccf2fc60ac4db032364ba4e679625788db3cb18197e5b8c11f68f2dd0715f0b49892a131b091145728395e588ff60bed460fa44adc60a9cb12bda655a7c2fd4646e0e5890a69828cab92a133f41d6e425211092451d519272528a8ed5453a8a8487448503519a64d2258281)))
(br 96 (br 70 (k 5 11 0x40cfb26ac291f688ca44a8cb92ec9724e3793e45abc40d06958ee388dab1) (br 142 (k 4 5 0x29c8f25ca2a569b9fe9f) (k 6 15 0x9f25cbb2e41a6d15753eb70b6a2cb32054e48853a6f5d0e683104894f92e27c4253e90a82d1224912e4c325c9a2dcca5d2c434c814f869a9d26574819a6a75b97619566195626d))) (br 92 (k 6 12 0x970f68387d4bb4444c0c8185892283d74d1484fa4ad0b40e1ab320e146b325d078689a81103b8aba86c748d93e2bc9f224978885395e55cfc9f2256e25c9f3460e8d) (br 68 (k 0 0 0x0) (k 7 15 0x27ca329c9714ec320eb30e224c9746da214648c6cab23e9a1b4688a34fc55070a339accfa0a75baee6d1a6538d69da162ee2297946b325c90a5f0786ac45190a4f94e10ba69b4a329a7b5ba0e33c6d16e212b72ecda4b99f0320f1712e67a0ed158a351d))))))))
(br 104
(br 70
(br 136
(k 7 15 0x44c17ecd7da26a322686a2ea9b4c9ba3ecba8614a5cdbc60e04cd9a85bdbc52b365a94c6c698c18dd147da2e534cd8dcfc4fd454bd298da3e46e2647d4d69c244b98227e8fa1b1b34d2b44d6e256d31a7132f92b44d9b2727e4364e8b8c12ba86a4e7da873f4de5225c7b4a68b0328681a0f0f)
(br 132
(k 6 9 0x3051b42c8d91b5196e46d8285929516073715625ccf5190a5b845a8d83130559ee3622d4628d82fb)
(br 164 (k 7 15 0x20ed31f6971a67da8cb6a9a56d4d6688399e7318467a0f4b20e52b34b199b4d9684cd2c9b8e866c1ccf94c6c45eea45ec24c8cf41ca5266374514547537536373f16eb08baa1a5e29497479328f89925e0f0f2368ea9b03) (br 148 (k 6 9 0x11342ec287b043eccd5196f431f693a7e87cbc2ea1626c8f28d9e23ea36092b19b1f9fc6c7da161469fdbc4fd46cd8da1f07) (br 176 (k 7 12 0x11b45d1f093add225f96b594bc2c5a1379265b869684b15b54a8685c91e5b66ec1277072771b33a47d373ed36b32d16e38d54182d3ac94334d473264370266d463625ccf5464e33c9781d144dd2b60aae9fa1ea1a5e544c0ade85913436a257302a8dd4608f689a8686a0e3735) (br 180 (k 5 11 0x83cac8da4f454bc60a9a216b2cad5b53d1f44c8dc36b32d2aa5361a236a6c36a335) (br 184 (k 7 13 0x2ea8ea8b1b28b4326aa2a7e818f696d348da864dd354b69a8f29a9fa8646e8a8516e66a8c8791b5365a24e4d4b4655568ac10c1435755154d96a869fa1f0728a87a3a9691b44d0714560cb51db6aaa5352dc288dcd51d51481cdd2d41e1b51) (br 188 (k 6 12 0x5150d0b983a9b59302a8a8ea294595a5e29666d665a50d2d5463a294cf3046095c60a0e6b1b0a5174858d9322956e5153560a5f2726b0f) (br 192 (k 5 10 0x2969a60c9d0f2da1463d97258d361a5450d8e95159cfb44c41d550d5b66b1b21f2f) (k 8 15 0x2db4515d60962d08b74ccb53514d93a6a89a3e96a0e0d34d4d545475558dc34348993054d969a99ae1449e36a888dcae0624f4d29a4dc8fced2bbac6d0786a1e106bab62d2aa31b9a88da0f0da2889a0ec110b6c471146c1266db1b5365b592369ba3e8385b50b49e9b1b41e1a878246368ea0f0da88acc34839836da284cc1d4d21b5196e645350d20f599695949e8a49e3a49e7e564b7aa31d19e28d855b5825669abacb466a4f458d833e369ba2695c3489c76079108da27378e886c76a210d556a31b237035b68a065c2a1b5143d7515550e3686a2687a0e6b89))))))))))
(br 82
(br 133
(br 131 (k 3 5 0x34caf20447c551b) (br 141 (k 4 8 0x11e5cb4d034dd4913681d0ca19a71f) (k 6 15 0x4dd1317224e90b4c9b20c20d6e4dc0c9347c944955620649c94fb479727b1253ed1e9b97285057aac8f4de4a9909badcb52c4fb479565cd34173254ae1e81d0c16a4fafb25585433ed1e9b972c1)))
(br 77 (k 7 14 0x1124fc6f5a93f1b4bcab2ccff237030ada6f1b30cb34291b44537479321668b0d6675bcac8d986559fe236a32669246cab148d3538a32f4c32acb39bc7c9b90230c69aa651ad45896e9f8da072511bbc90646e9228e2afb) (br 105 (k 8 14 0x237971fc9329d490ab27e375b2374745449c97a190a4c8b9484854565e534a72e5212f63646c812e5825346d1f6231f21c49d432cd6e4b54549d15979824b46d40e224b51d1465b8dc4c95a2a1734b5045c90647d0c5ccae422864b8a32ccb723e9650cb695ae423d2e4c9234596830a968bcb52b48637071274bd2b16d2d4850743c83a1d1e56569585210852d64f4d0ba43a3e16cb42cc875850abd475722d2b088323ea2a4d3453907bb4863725) (br 91 (br 129 (k 5 9 0x28e3689a4f3726e5c96f57d0fbdb225aaa325145459672b) (k 7 15 0xb929e3f1b03e91e53c6cff45cdc10a93a9623c6d872514c26ea3526361871b43e4a830b633876478494ef1b16d46218a69d8f621ec341d0c112338eea31ec83bcac69b96345acf1310659e26ab08fc6d0f49d86a1cac44cce45946b3)) (br 63 (k 7 15 0xb922d37205150b52c65a2d4ba49cfa8ec6c1071b29c653fcb924a8f2e82f14e5cc94ff117374aef6305114972211e2e8b63d9463b9171b44512c322695a4c9589fa772144d2b45c41c6e8646e6a3051b93bec928a324e869397b226a303) (k 6 10 0x11b2ad2b3ec2163660af42427b20c918da5e4791588cb43ed1d51a0628d862449955885598af1f6a3236853048e264c15c5614846091c7327))))))
(br 102
(br 133 (k 5 7 0xab54c7b1253dc6c4d93e4ca245bc54264b52451707) (k 8 15 0x1134d1ec57cfd15132494f612194a4a9da7eb783889245078aa8c244852256e2dcaf1ed32535154da2c534da4953f1223b8da5a9334d3da2aab09395e4b8e6ab1fec62ad07a189746d07a99160db274547322c93a5d272b15b1451283a2a5893226493a5c5192f15558589465395657a5c89455271324eada7e0935c9325aa2489a5d468a8ab2c53f1475b15e5196293c56362ac9fa3657d4351ac4850f64bae49fabe998891b2374357e0efb2368896a0f2a72f4992e4f628cb52c69a2f921534a6c6d120b195a26b7162a797e539467dc462b03))
(br 94
(br 131 (k 5 10 0x5c9024551ed33ec8b16e34cfb2ce9642a64b10a5a2e1659a7c2c521455a63f9f697) (br 96 (k 6 15 0x42c8340c4ae52a9a8a9bacc8f30cfb08da532517d2b24a8f225a6419f61cd669f040b4d664f8fe9724aa189bace5689a3620c8b7dabc0e68921d3f25c99619164dd2b50e06a7) (br 91 (k 6 12 0x4ad0343441a2669889266069389b264a22f89b2928936d6c27c99699064d8992449b81cfc959a68192f34e3e2aca789c549ba261169120c8ea649b29c9f92a5eb3) (br 141 (k 6 15 0x14e3519c5d1c41fc8b2d43f8ce9b29c4593d033dd6c14e4d9eeb66d1864db3c1c66a69a164dcfb47c54699368aa073f22a33d154f9225c94e58a1429d124fcf699) (k 6 10 0x30d273ecd30d32052e4347320536488d34f89733d1f2512e87a4293869a4e51c814886f34a3ab3102974fe4a99)))))
(br 62
(k 7 13 0x36adc868e6b30da4397e4356634d2f41d26478d34f8b74ed46b10b3268be89a242cc5d1ec9321c69519624792eb934a84a2aa089f455092e8b34ca4469a6e1fc40b4d270f642889c55034088144add4616ea358818e168b11549e36a30f695a2ad32cd3e444a30f659a7c58c28d0e3621a5181946b70ce28d2f1f69bc462ab14d859d0d2726d2eb5)
(br 66
(br 134 (k 7 15 0x4d90785acca330ca718b1b557aca8a2aadcac902c0892946da5664224a8d8db594448116959485516048a3a89726c9f3489720ad48da7e49cb746d0b90a6a41c51e4a9da0e694d6a2545355c77a4452f46d0f487024848dc468a5448da1f8151482b1025e571193a1e28ccf2c636496d22dd0b90ae45453f92aae97844a8c4db0ca72e636494a31465f9731b81a1e91) (br 54 (k 6 12 0x9fab2a6d4c544c1819169fcdc2654e4d96a58c6c46eb3690b33485a20c842c64a26cb125d6a08192a9d83091211fd4e46d621a5325ac4448a4315) (br 170 (k 0 0 0x0) (br 46 (k 6 11 0x53ae4b52645397e5b9664f8b723c9f5a8b34cc94599464c9094885ba8c915c9345391e2e5464c99420e59ae5462e54e4f89f29d822ccb923ca75a8908ea48d35336d) (k 7 15 0x1695c589505511d4b1265591595b9fe4ca443aae46082d959f6839225c897588b1245336d05a20b525c922b8ad2aca139d09ba8641c6d1f848824268aac89f15c976093225c755cde49b91b30612ac87354d2325)))))
(br 64 (k 6 9 0x11543d030a7459125b51e4b9b484aa2426ea41f3a5b58233b491a8b322e4b1d0e630a2223c9793a1e25e070d) (br 68 (k 6 11 0x4b26cfb1a51151a1c28cff4391e4d9ec750af4d9375187f9356d0f455434a226ceab71fe4356e45cea1b4d2ab) (br 58 (k 6 10 0x6350c1eccf4551eab21cb105f23da622d0d7d95659a7c558fe5890e40cf69f91d8a9669b11e8398297) (k 6 15 0x7f0da8725a8f1a60f8a89a6a317c772ccfb2ac9f42d0e0a3538ee57adc691bc8716e51aac174e29f45845511494f659a7c872c4a30f68a962b74d94d4345b95e679b4559465d2c51e79))))))))))
(br 134
(br 76
(br 68 (k 7 14 0x104553342f4cdac9c55515938d254d0ff1bc934d97f5b9394b52b8592f93c8416acd9c92f46c95c1e428105bcfd698d828a6eb7a691d3fcb724c6357d8ed641923a49954cd16a2a90a669045e99a819c89dad661c6d3f45d0f47c66cb52183d44208c210451a88b3348aa3eada27c77469375451317eaf9a4556556b11) (br 50 (k 7 15 0x2f4bb11a389365b8a896288ada85474291f4a8a4258a747136cfc5ba1618471444b11dd1a4e95330d7b0732649efe1dcf64e6d6519395b871839139790344e22244da20491444fa3a921244551c49ca964595e83c2d3ab311a8597697) (br 56 (k 6 9 0x20eb72acb12bc1dca35bacc7f9518889f9b5075bad440cda2bca73d94f4ad0b4b89b20cb12dca383b343d9272dd2f598833ecb330e0ebd) (br 32 (k 5 9 0x17a7b083a9987070b59ca5e5ba22b30fe971766189d2f52f41d115984718d2126d113d92e7d) (br 26 (k 6 15 0x7d4a45b8b393c443b9665e8b3b4a52214caad4cd7062246c79288c24084415f39c8a52b10ff488bd4086d1d48d1dccd53d0714d45212425899a5a91a2f6a34913e5989f2cd2218a425890361) (br 20 (k 6 14 0x5723c47d4b21472274552f48d1d4855b9fe534770b74e90ab33ea44a692757d519fa0e59c443d967610b7839275867e644b55869a8880210c84838b72f566b1) (k 8 15 0x17a6f2dcff2729ba8a812a241cff668d241c8d3eac49caa2969f681a37111365196e97a2225f6d273251f683839274bc841c8de3356e7f93a0eecd274bd515021a4421b4bd5a4621148f9866697a469341b5694e49a854885bb35955b5451a45baf2b69f45b97636a3459ad6221223499a2bcfb9119aa2c452958844234bd3eadaa299a19a44d6eafa1691c88c240846e0ea69669b17b0b2de4220e4bb347512ebd2d458a36a226c36ac43e94461204408a35108d244f97a598ea2dc933fc9d228b323cba2a8cd092bd25d0225c4ec2cb71fc8d1889741cb388866e154d9084fc1c85936b358d842cd493eada1ff79166812c6a2176519863ec1c83acd3f536421f48d41cb53362220e8120eb11025ec854d10288906b325ec21d)))))))
(br 81
(br 102
(k 6 12 0x1f6899dcbf1949b11b40d3f4856e4993e890898997681da44fa5c2d4a72ac652fcb126e365d88189b3c24ab7545178d858d449b22df707)
(br 92 (k 5 8 0x166d349c2ad1230902c0cd43b97e4ba0e1dd1240d66850ee8391227d669d) (br 88 (k 5 11 0x8da2e31a765d9f66193f0706553e064fb3c45ca769a2667976b3) (br 72 (k 4 8 0x107224c329cab2bcbf0289f4a75b902b3) (br 70 (k 4 9 0x22c8108956c9733d0740888c1ccf4593eb5) (br 90 (br 64 (k 5 8 0x2fc38a2244f2a34935b6a3a8915b4fd075b9a67d) (br 136 (k 4 6 0x10a710e27513e3a96e7d127486063b96689) (k 6 15 0x16eaca3a791549d23a8916e2271da89c4a8a52750ffa89a4545493a8fb910699ca063ee043488b611fe46d0341d6f210ee61))) (k 5 13 0x40abaa783d88659a268114521928b353adc59b3cb8ac290afc44ac241e42c3)))))))
(br 136
(k 8 14 0x40c6d13924a9ccfe569092551d374852b2ee062cccf899f633e36850b3499124795653cfb4b94e1dd4d27c9741d1a24cfb23cab234ea0b7408ee8d27cfab9153515a65985bcad76136b123c97618a8a8ad30b9559376315f530890db374db0e36544b99cd7b57cc37d88933cb325e2634cb90f644a6cb32c45166a69a9c9781ad449aa63992b2a25cc852d7d89aa4e5d936cf8d89712e53926cf898b517c7b33e06cd)
(br 131
(br 141 (k 6 11 0xb7122459f666abcb5069c94c33ecb75e95322d636686f51cb75aa6c4d9f65b840ad5176987322c69af5869d24a8b9f69f) (k 7 15 0x9c96ebb21694a5e5d9876f12b9cb4c95a765d9a75715e599865d9a751166ce8bd334b5b088f58892c2cfb4ec5dc5d2f085d3d8745ee29dc74adcae724b4cd2ecfb4eea34b0cd2d6c258aa2172adcad47476734507d99b59b0a52588a5b4c69cae733f12553d1f52e165d94b42c4ec955d16e5da2c3fd2b4dad5a62ed864a55f5450b7dc849296a5d93b5449dadd864ada70f))
(br 91
(br 89 (k 7 13 0x244a732a9087d24c415891342d3f40efe244554749fa1e7d53c6f1a63889244a2cee21f2b44d0bb494f1213e89a388de8ec9449b0e4e9d10f30d133992b2d89da74ab24cce9f848a4297a4a9d29cab698958a72581ae44e5163e8911f49b27e4a40d4ebd) (br 68 (k 6 12 0x122bdad91a57c8328ce438aef4916b4d2b22a99a2f52361081a74bd334b99ca3a46d035de922767e8124e8fa5a30e364b6d22469b5109d2e69b21) (br 166 (k 6 15 0x9d1d430d035aa345f215491736145338d44310f6415844988d176b21c475b88861f4a726c41164a22fa444d9162fe3b9c4144da594e89d42c841269d2156d2448d36ac455986b9) (k 7 15 0xb924a1c451205169d13e3391641a7687a574f30c4fad441aaca726c9294e5a98653cc30ee32a5655936499869d253bb187213dcfc275224090a4696a0b1619566990349a7490a1469a06b52069096acd9f9715449f8ea91336d26d))))
(br 141 (br 71 (k 6 11 0x161544419365599a2aca761971605495c9635b1b46194e4f9565797e4897258d345393e85885a74a7458408da6722d562c4c32ad36cf) (br 56 (k 6 11 0x13e4db3c4857a5a99a5ca24234815a962489b42ac9b07d81a26a75e8a7618731370344c55902d330d6a0debd488af66844a563bdc4912e749485727b) (br 51 (k 4 5 0x274912bc3d91237a6cb1) (br 46 (k 5 8 0x1ec6d07b1b52230e043b9134907b33d7a668bd30d8521) (br 41 (k 4 6 0x245510f690cfc46972cf0851456a48d34b1) (br 36 (k 3 5 0x4fa0461484b1) (k 7 15 0x15b33d3f2724699a2093b6110220d44ada7e914846693a489732502e6b2a3c85615ad345c889276c22e522274a709a81246a2588679029b42e4285048985213d9594d5479f8b1678ac448bda8a4246922545212459a27d4948572588d4678da4489f13944a7e810a7336c26117a4e99a91484f63f))))))) (k 7 14 0x5862669a5c6d25a93866ce6c2894845cd34cf0879a56fd57adad2bd2e4d33352e49c95a9aa4c0d9e27e69ac46055dada4453547cb867c0d0ba793f5fd44c0935a8da48790334e7ea6a96a38d8ade498fa970e23eb3cb39cd84488a6a8f9753cbfa88b35dccf536c3592a219d7f4bd662e69a4bd4767a7f21428204a7ad90e9099e1f45942af421d7a5790a40a742051eb510a48ae4f725)))))))
(br 68
(br 170 (k 7 14 0x141282479462364ed060e978bd33522a88b68b7acaf46d276437533a8e9515d5155e9223a91a2f59a711215c491528a51c59a46d34a888129a512f4cd90ce44bd3f11dbc986aecad37286a8a16fb90a124bd574fc6256d50d9b1b23703426829909092ecd408ee42c46c8f3053a46bed2b47cab4f885272425829d5986194e7dc6c378fa53add7ab9) (br 176 (br 164 (br 182 (k 6 10 0x5296b592b22116f42e429a9078aa042f643510ba66a7eaea1281d0440c9f2651a40d9a5e9c42365d1c57a2ad4a91) (k 8 15 0x1092e65abd17475234a553444d7a656428193ecd14d4fd1558e361a74342d2f2431b8f84899ab72b27fc6d2f959150ffa1a6b1b2650b7d8acc846122a812460f9d12d95a262d42ea748d5354613b4852b66afa96c6d4d4791f44d2d29a96c6d3221e85cad15084c6d7a90a9a4f9671f44d6e44d3b28cb719b7126673850ea5e8b21179ca7e87cac89cbd1b47c97c2515408bd1a64da162aa042090202d65899088d0f65c56ebd1745a97b393098922a8da72bd275227d)) (k 7 14 0x28c9d19a4693b030a54989d1f47533503519569f14a0e8a3214ba26a2e8d29099e5299451e15094e939114913eacc5756d5a8ba27d036684f99b394450946a0434ccd104af20c48882858d91342d1f425215b92146cc33ee0ebd)) (br 164 (br 168 (k 6 11 0x3352d47456d775a6264e5f64bd1b8f8814849f2ce0e4d12d55d322652197a7227e0e1d1094caeaaba738525e4bd6b13f1b8fa262d491294cd8385ec86eb6d) (br 160 (k 7 15 0x1371867f9f689a069692b40cff207134dd6f432267da9b5703ea442118c6723d7a6692d1468aa7f7527f6d2485293a5eadc7f18d0b2e9693353f2cb5b4c91f3ee9b1b0b35b91e2cd462dd352e93f4c8b3a6cbca68d3172bb1cd158d84b93a4caf517216b3b790f2754da988b27dff07) (k 8 12 0x47d2b4bd0711b6557a5c91b44d9abe9038ece41d4452691a234da40c8b6685c99ab6c6c8596669a26b72db075e91d4b4289025ee7484a3bb511a5ee153a7113981a2e978cf8d8b2af31b95869a1695d0c5beb2a3aa6a6c6c2cd6fc9a3667cbe3e4bd1b2df4342df614a51c815ac6c6694d3354f9ca5f532367d99aff166619a6ce85120461a64fa9d0715d502acae60f2117a4e8d0b12675859caf54d274a2388bd2952d426b233429eb75e94a350a54e97a66ce4619f6668ea4e9c6e291))) (k 8 14 0x2cc8127c83c848ec0cbd10242d664fa065e84ea7d2140cbd7d92d484bd83e748393525a9a9f72120483af49bb50cd4d48d408a0a129d2156641d7a6517a2ba8dafb3947575565028489f20503888a7a569bce45d21511909f451d1f8daaea690388903b3941446b6a790327cb32f45997e4462e4f97b1fa188dc8451204915a4a6d052f304af8ae57c46562f481166319025e93f214460f6d2e260aaea6a2246d114dece50511ad94d28d11a791120659cde8640c812ce2627d037d97a5d589534c1446db85))))
(br 164
(br 92
(br 81 (k 5 9 0x14a8118cd32dd350cd295358d9569f0ee4ba9e5fc0c8997653e06b3) (br 91 (k 5 9 0x14b0313a424a723ca555af449a7c4843ea0f0f4fc44d093bc0c934e94ab3) (k 6 15 0x4e92e52c0d0f2bcd315685855a34912bc9d27c5793a4fa07693d89fa68d39f89f52c6c294cf4fd7b2f2cc48493408c607b4b91ed333cbf14ac35e8d318d0b598934fd1b2cd3f07)))
(br 44 (k 6 13 0x11d585214242756e8133466ac466af49499a910c3334912f4b147869adca353d0716290902a68b79699b610e248903589037d4e88f41ea620f3b2831d426364fd1b666527d) (br 38 (k 6 12 0xbd5442f63a8117b212c495a4281b3458aa2b51d440d628ba4211ebf53d0717b414844ea06de1a68f28d07a988ed0484ac484c8636576527d) (br 32 (k 7 12 0x19e4ba0e17e77a6a744e962d69b52d1331d0b72d6422c606cd21e34cc38391b43d9e30e7ebd0b12449921ebd3351e1f65fc84912c483dbc4fd853a1eca1cfc69a27070c24c90258a94cf8d8a51c481b3c6d1a707a989f40e527d) (br 26 (k 6 13 0xab4896a40af44c8f31d534a9a52b08b0a52711457a1364792ebd475022052223d1b4a5327d047af4faa6ac4750fb28d0347851add43545358d95694b343096247502a5) (br 20 (br 82 (k 0 0 0x0) (k 6 15 0x2c23e88a3aa52712b25118551504145292a8b4adca31c8e291036e069a968ea48a3a2dcaf2fcc33ea640fa84acc0fc671c4cf28d67034eac411522169628e883a7e67c6c8f3eaf467a0ecd)) (br 14 (k 6 10 0x47946a18a51b56e811e45a93aa9a52409444c97ab10b75a97a61067a064233ec2476a21b54d4b562276812872b44d3520f1740d9a21ebba530733d7a71) (k 8 15 0x849224850956491be8314d491a6a745f53a29b214c922a8b5a6d0995642d0e47548cb43a88a256b7409514cc74674abc253a16a5ab113b4ae4289a6a44e2e2d4b181b34274c0ac25d18455915225645a2ad9a2728dd44150b4458eaf41d4453895320f1b28a52a08c20ee51adcb533cbb4087727c1dca35b9144794428d6e67a05221035ba74a323d621dc59a0651adc59afcc34c88399f1b166b4ab68da0f5320e3992e67a3c9fca57a54c5e93e81a6c8dade94d0c94a3651a262fa0eb7668b091e61264512c40e5629d28685a054a7d))))))))
(br 92
(br 94 (k 7 15 0xcf12e6994a25c9d2956623a97295565f94e1fcd324240a9495a96859f6cf4789d2ac9123ce233c9d2944897e5994e4ea14f72513e538ab1fca723c9f52829586819a67b1467e2bc8d13a5394ac342d9f1b1a61ec8d424a723d5634c538ee4191eab5289d27d66b70b6d056b2174f07b4b9225b9844e966429629090e4b91e52c945893a4291a5290f17698428c24b92258b4c712358642df707) (br 89 (k 7 15 0xa32569ba0e4d5392da92c845b9a6d4b3a073612072226907b69614e4814864b5d2e86312622ac44b95d5c48a9108a713e9411052155453b0484a83258ea141a640c454a21d4620e51a053e42d2eb5272908e220c7324c9712e49c9c9f42cd360843e56909cc2be20c3e569d96c43e564ae429d99d3f0b1144713e8a748b4c8983da16849dc87cad1d92c0d6e45c5b93f034dc5295ec2c4d46162d342e0e9d) (br 79 (k 7 12 0x1829d3348d0811f4e631a064e94a1829d14d0741bec2748d608c13d83d91a60c0d6e40d1e8384693ac11ed0723df69314a8f8cd8396e9a94349c838a717295357d87705ba764ac12949714a66cde06a311e5191aab) (br 129 (k 6 10 0x7b23cb7304a32c4970fa8e8835b51d4699a8124e8da3a25e521f428c8a3e96a9d146cd185206831d928a523a972765677) (br 139 (k 7 15 0x11347c2949d2ae56898ab69d7469a16928cf89a3f35216a7a868fc84294b58e8fa5149bd75350c1445079ce142fa6b9d5b51d4693f41d9a8114e5193a11a8128cb5276c22acaf29c9d9291421d4a478a5519224e834d4b1d1f4cd18283a3a8d4093c839a641e162949d95a3e898a51f48ea34cd409645196a55842b3d3f28cc115e46c1d0263) (k 4 8 0x4acb734c34d0b2dd4a499f51d12e67a0ecd))))))
(br 50
(br 94 (br 56 (k 6 14 0x1164da9cb32ac3d9590f7514a59e59a0e336c20f65be2c3955c698ee3d96e416084b4827b15d1d36a744e9e4539661fd3655a04274d218296d448266ac4acada34a3a99) (br 176 (k 6 13 0x625b15d535107a9a26598b381a045b9325298442932b1162575024fd3220f5334c5bacd4b2108151d353480acaa5a4b6da34d352deb2168c312747a36d3528af29e12c1) (br 188 (k 6 12 0xb11514270a5fa0f6f204678dac2ab65994a545912c5214c89ca13852732b6093983d4c3048f2df0a4e6565fcdc9094a59962ab) (br 44 (k 6 11 0x14ab2b04b130a1dc9bcb937a7d44608f25956d4288db22b7e051d5953a2765b410cd4093a58ca44098309) (k 7 15 0x9cada90a12c12c4206a510ab2b3d074fe4284a5229452a42991e440c8e18a9e81a888f11ca3a6b0b11eb72bca70d3aca6ac094fa8a95825752d5944c98351133295889b11c632dd07a090460a7e23cab858bb3f8b1698615b884a9f51625214a4609035910b40cd390b1244ea294ab355242c4aa294afaac99aae81494a7684ab3c547482184a0a12c12c45391))))) (br 102 (k 5 11 0xa554ca324c8514a429228b14a4ec5c5894e2f93a3d946136b75299e5d97f03) (br 78 (k 7 15 0x2fc1ed6e5f89a9228494b8d48458d751d36c0c2947d26d22288e242c716094e558a35f8771b55d4d52128d6e8b07d1a4a5588a260a3a49ccf28d2d4fca8a8290dbcab5f4ae93b90d849fca77e302a8ac29496494ac2acafb35091476a2bc982acd7428da660c871607d5885148adc491c40a52258a42bc8e2991ecc13691342e12b3) (k 6 11 0x1031d1f484a226d484484b326e1751f035b86d40cb32728ea0576678512cd86a5191368a8a229c9b54a3aa5a3ea44244414286d242853e8412949a96ac44c88f24295cdd1b52869a2e5ac1))))
(br 44
(br 62 (k 7 13 0x5bd1b5b88347a0eb12369bafb8112b40d178d88de15994e821d7a8f28cb6a16a64ad4f9bd042956d96b3227e42af452b532d334408c258d7673611022d5ad5b682488b35899a4fc5bc6d7b291024e8e22f5230918620f1b11b52d85375b91b1cd76598b5408812cd6208236a0eb730d3a2759b2119a2054b11) (br 94 (k 5 8 0x2c51d3349107b4b536c2a9f5117d5b52d3492266d8447a0f29) (br 102 (k 4 8 0x204ab45c8b1e48527491) (k 6 15 0x5d4746196e9aa746d44428a228e8aa1688a7903ba568ea0e9a9a5a11453a3cb044e895a0e9d5b5828106d0cf4d4ee599026904a2a8db951022d4eac4910694253a5aa3a3692285))))
(br 38
(k 8 15 0x4449493f0f642ea6424888123aaaaf5214b682889048da52a787f42cb75f929958fb44d0b22f1f29e5fdbd292084513a6697a912c54148453912722da812f6825dcbf2cc85ada69c1e424de2379042acd2b1515bab288c0d17368183594e6fab50d2caa1227c6f0e4c32ac99ac8ba9d11681b364227440d62cd19a991594251d4e8eac140888aa2751748109758b34848c2a9b59336422fccda8a74919a959159b4af29cb049cac42ea7daa99ab6907aca6b2107b53cb79f96660d457a71)
(br 32
(k 8 15 0xae8da40cac25ca54085d9ecb1296ba2d485185112529cac4db032ba36866abb0b40c5c2ed9a5a84ea2c7727c5793a5aa054b211094089725f071a73f9096227e908758133589a08812c78a23c7334a814dd22505374a5098eaf435a66c0c58a22d6c5cda1864fd075ba74791f43b8da85334990691d53a96b06420b7458932dd3e36a74b0a2248974cd9a8588da856b43355e4f94e5ba6466ad44e96b7d16b1d409510a9c6caf43d03a8b3c5fb0aa7cfc34d0ba793795b042149d678f660a5aacd850708340cc31ed9e8388560c849a8c334e7e2fc9b81ca57a71)
(br 26
(k 7 13 0x2428f20495a9f3746d2909116245ae88f184b15e8b117a8f4dc739082deba06aeabd2d503610b15e8bd2284c8e7074fcb3908bd2d521184da29090db55936a5a25655a063a584304e62cd56912d44da04b15e8811b44b6c223e42bd0b3aca529117ab10e6993e84d9560c922bd63429c912c57a7d5345ec750a0db170b136c0c45a07214d44ad039fa0ebd668ea71)
(br 20
(br 56 (br 94 (k 6 10 0x13a911353490740d9a2ccfb21123691a130673610cf1a70790ac3590ab0a85a2287a4eac26096329) (br 154 (k 4 9 0x1a52295aae36a756d174cd) (k 6 15 0x2135968426e51d0954599a53a274ea4fcb313e36a74fa1865bb429d1b50a274da9b4751f53216616a129d09d599f56213a8b40d9a18b0e55734a129d1b583211032c4852459a45))) (k 6 9 0xb11842729d4a48a9109f22e0e37ec5a129d2d567212224296a528c2335226d06795ca58d8910c4b1948b147892bd))
(br 14 (k 8 15 0x60461564589024dd7b4109b4ad855297e6156656497db60f2112b9bc4429466a74b516ebd4085edb49da08a53c8a5889072cccf295622f4c361302ac98525d079093916a6697a52a0452a9b21b096188ea414f2fe123eac4da8e95156440897909f4484fa5d6758d2432d102a8c756a605513048492b62d0959a2e8189336959424ef210c1aca125964245d2155c8be14a7be82aa438117eabc271a810619a4bca539d5370253c778494daccd53a09328d0b25c51c1d032120f170da67c0d9a085348fa16a3a5bacc136a7d45614850acf1694b53fb09622ccc334e4287a53070a74285a2282d4eb057a71) (br 56 (br 94 (k 7 12 0x12b20669d844093234d6e2c4814289d204a22fcfc948de4093a21eab4dc812750a3d9614856eb305f85e9d26c9f2450a2749f26ca747b3c245866989f244a6274872c4eec11471bcb7166819c9474b53bac93b54d0f4fe5307) (br 102 (k 5 8 0x5a87da573f2a651c1d032111351917170b52c4da678f703) (br 66 (k 5 10 0x1feda9f29c88a12b1212b524483916425593b853d7d0740a7422d3a489f4236c14088b1d) (br 62 (k 5 12 0xae342ac944694ec84166819b53ab12444fa6427642312165ba3a5f45bc75214e9624ca0445) (k 8 15 0x994d448535848c11032122f51b6ab26d242d6cb44ad02a8c741c959474a22e96204f55d7e3b94e4dc0c304ee83951585595fc5c58702aca3b2b4084c842910e559474c11034ae3a811885f4ab8b0e4958cf304c3c5881ab97d4b4db9520eb08932de9a09255c6b3b81093207161caae2e88b1bc5b591033b9864d97f0990848872abafd2b14d95922771169b0b330d13067021de12536b2b59aa744a63a84ada29a5d1571a70284a7642d68aba561692284a756d9a88a75))))) (k 8 12 0x2429d19f1b4a490923a909d4848f14da74f28ea9a36476532b16e2de7eb490b67921a6afc4e8851164f92d3355dcca74aeac48a14e52c6d371cc94a6e8d85a47a44b15e8528a5248f23109d5994ab10775297a619084ca6c4e9545e96a6313246e0e47c2c4ea0e9f96652add03610b1446ba2c511bea5a8e91b5a5091025ed05611842056683a12b108159a0f21d282756683c849bac230962bdc4941444b15f4812425fcdc90c6edb79))))))))))))))))
  · exact (br 131
(k 8 14 0x16310c83304b993b0e6b910ec612ecd319292e626b716b505594468652897a9e9fc85114a425d8f4454e52db45296351469434ec2e8e24c90b1b1b688ca44392e53ae494c3552434418e64592e47a3494a1a5c636cd172298d647a956ec3286529132f4a55b889a144752d5ca9552b308f528b9254bd1161b76347a94b16184ab0ca518639adcc1538852f56617a52d655e4cd5b50cafa792b1b6a3a5e95a4ab925692c6c59ca62646d2f25f130868fd0e3ad3)
(br 134
(br 148 (k 6 10 0x4853f0b5598d3ada7f2f33c5b9625a93216667cd52f227474fd0a4fd9b251b65582f66a9ea5f13475666794754606df) (br 144 (k 4 7 0x92a5e6fb0ab315120d478d9a73f1becf) (br 151 (k 0 0 0x0) (br 111 (k 5 8 0x5eb6cab07d899228eacc59d0c67a3b1b24ab0a8f03) (br 141 (k 5 7 0x2df5944caf27a66a3b5b1514f51daccfc2b2852a53645956cf) (br 146 (k 6 15 0x12d25696a8f772b3852a296a9ea3d6ccf4fc9aa7f811b459962751724796eb53340c32e50b430c3a19b46db36b25466a96a7f6919b61) (k 4 8 0x5467a9ada53f56c566d295a6a96d0d61)))))))
(br 137
(br 96 (br 89 (k 4 7 0x22cdb2bc972849e9728512f949434bd56bd) (br 80 (k 4 4 0x16b3d27a8d11a2296b1d) (br 161 (k 5 9 0x46cff2823aa9e63e6a5bece6ad1ba9aacb7a4ed324e92a3b03) (br 143 (k 4 7 0xb094b8daac8db4c49d15559324a986db) (br 44 (k 3 4 0x4294b6716a3a90b79) (k 7 15 0x29586459a6a731caf097264ab10ea52d4df9e8b59692d12e97a366f9333d46a3a4b496a351db384a9c492a1caca129aacea9e3cdfd78b516a4ccf49ea528d4773a6b05acf44ccb45452d5592a4ca34d779)))))) (br 111 (k 6 10 0x1035b99e5496a63a6c8b13b52c65a986d1f53d2f4b59487d13645a958eb312946d6e5e84f50a5eca566db) (k 8 15 0x1f4a10ab5297ad0acd93283150ab29cbd2c63e3594249cbd1d5662d4c331c5fd2f1ed668f8f4599726198e5d25258986639b45caf4cd42c944257224b6956d3343095ae4b1ca4ff3e95b454ada2aab3fef25083ea2497294a12c264d0a2ac8b5eacc3fd2919b61a0c565e8f855a24a514b8f18eb09724f46d429295eacc42a3a5aa864a14ab08fa42acc1664ba948d55da42ad66c7961b8af681d6c4699a3eab64b8bd1d5662cd4ab914aa4a3a9abfe86b71322156e5784ad567b214b722c5ba6cc7ad8ab31caf36c56d0a29caf3d96d4a07342a6caf2ad9f1b)))
(br 143
(k 8 15 0x5658659cf46196685cb44fda652d5b4ed2b59a1642d362e58612154c9f93b4cc342c42acd83430dba98a0a6a96c2c85a4f4b212a7a4f5359959474cda19531669faa743618a9acc8b26a3196eab36e6616ebd4b53d6043993d4296e60c24a1b0c90947aeb1a96a7b2730a60a7f1d69c942bad39f98267ab627ab91c4956449e92a254fa46d6499a6b77618db1b77da794b36c50e7b33848c39866d9a684d764e4ccdb66c44398c633cb7a189dae6adacd536d88eace66df13f9e8fa5e93f4a467a7e52cf47d16f58e7b7d14e4daf58628e90a7e94af58d2346099e9fcf612555094a453936bd6b47d2537d1833d9d84caa59337e5a5dd3f26631d6d9b1b)
(br 149 (br 141 (k 6 10 0x1491533d2f47d4b417489428a5398a54fc9b27ea74b5524f696c317a529434ce7e2f582adbfc26eb6cd) (br 151 (k 5 10 0x7f2cccf2522cca53e91a5e8296d260f15b34567b3b286b1986cd28288a5250e7ec994a60ab6ff) (br 146 (k 6 12 0x94af52d15942d5b4a57ac68bd9e95d25e5ab90b94a57a96885294bd9eb0c4cd294b90b4854a40d0bada7ecd18ec5aa615ba9d66d21665acb4cd19b59556c217266ccd5b88a4327) (k 8 15 0xb4d652112e58d4f30e2b2909ed4c54d639eae6b29493f555352b29da4e5794b3d16693a2b2db0b0450549586d24d5fe9f8b4a7f3d4b5213fd83430d336d1a3e90a4a86d1345d2544a9f453a3586234428fa46b0d3627e2ceef3d56d21059ddd3f9ea2a90b0d4a2544a8fac35788d4b4b51f49b266ada944a94aafa793550d4118e6d2425c9f48d26a67a2aadcb64e06ddb66694a428d2daa1ababc9b44fe067d14357e7e36eb73d7f8ab2949ac5481d6ca1cfd9b11)))) (br 89 (br 66 (k 6 8 0x27ebd2966da165d16ea1936c30c736a7a287535bd7b27252be90b34cc336d7a1cc9a4ccd350e7b09) (br 90 (k 5 10 0x425272bcb926a9384f49c49c79299ce16137271cda649e068f21293c44df) (k 8 15 0x11d102c724e1a6ab31e3a96a4496a2ca1a16888f6af122438ba52a4e61839c248726c45a94aea5b2730d5610b55c24afbe92730ca592e6195b93a3c7112ec137ea634c9b2943c9364892eb711e96a427111e6794e7b5c857974651c4b126652bd10926cc355855c24afbe8c318693a3c489c4c137ea61024cc750930cb194845aaca5a16c724e889bf532bd4a6d0912be4e61972bea12116ab21699b1d7d2e63a75))) (k 7 13 0x54c93b4d0310354cd6ada8e858adb6cada42d324e99c0c22ebd528dabbab62f503609298ec2d1f4f11b1829090e8f618ada3da619aab34cb78182bd1eab85885aac9727cdf33d1b11ed33b85799f0b2b69fb4cc30c3b4a7e67c6d37430b58e99a13260aac8f2e5296196b26a3196eab56c8b9988ea6c4299e9f94a8e99ac38d92d14a9fb0caf11b52ab660c2452c75a6a7)))))))
  · exact (br 51
(br 131
(k 6 14 0x36cfb33cb32662fca38dae47da174f12143616af2c60a9d8c7351c6d433ed7e6f92e57b342bda67dbfc4de3697a4a23485d766713)
(br 137
(br 134 (k 4 8 0xab99b2925288a6a214cd92c9c92d454519f1b) (br 102 (k 4 6 0x40cdb2d28910aa525c7d9328f96f15) (k 8 15 0x7f8b3b790a6997244a94858af44915b2a54ab9428aad43d98224a9126cff42892d3c7f985c89754a5a91130525c6949496fa6d0a7a14692645c9fe894954a26481a4e8da94ba16e23a145f175d553d251e8ff24e8da94da494a14a91549d6b3d08b5190a2e56e644b527abea263624ebcd753d54e227d18eab92f99a2258557a2885d4cdb93a062263656ccfe68c11f68fc451bd68b0cd5595252946f3a4a51f2868ca9f354df1a31d032b69ba3681a2ccf17cada867a8d)))
(br 125
(br 92 (k 5 8 0x1b67d434bd13388a3640d5d4b5825f22293a361568d609d44bb3486a3f7d) (br 127 (k 4 6 0xc1b78c1aaaac8da4ebf266c7) (br 102 (k 4 6 0xaaaacdb146a9a8639afc8f9468d97ec7) (br 147 (k 5 8 0x36c29556c11b69fafc4bd616fa9a4bd32518bd2d582b3) (br 77 (k 4 6 0x2d45aa36638ab5f97b09) (br 72 (k 4 7 0x17a5f966518a31f4b3aa90b09) (k 6 15 0x8aa365aaa5611fc8d56519046b04b52548f555564992e5995551860a3644a35422d4c72cd4a2ccfb09)))))))
(br 143
(k 7 13 0x12f494c10631dc8b5b98e424cd2ab272e5462e5562a663a6c7714da71b089294775b97e5599e0eeab14c4b2a6138ee9b698d33dd0c84a8a93acc49d3f92a9a335beb995337ed6166529832711edfa194322c8f2ac5317cbf8d9fedb26e54d1b4364ea78892945f4fd9b0b)
(br 146 (br 141 (k 4 7 0x84a4ead99f432b6bf21337) (br 151 (k 2 3 0x1534ccbf) (k 6 15 0x15b21b430bf22ca331d66669275369eada5a55e870b2a6ad9b653d5b85b4d3f2862ad992e55336e4f3326737))) (br 155 (k 5 12 0x11b444c154d434bd0d2cc8db6d3323296c2c81a66ff) (br 158 (k 3 4 0x24edb25f032871b) (br 164 (k 3 5 0x53c9aa5ea7a074d) (br 161 (k 6 15 0x4cd2f4a493a3697a177f11b3fd065f934a690a889829524e94a6a99a5e7fa36b924e94a5e85a06b2d6c36e4e15edb53ccda8a228ca429aa5a978a8a3267c9d214d6367fa170d) (k 5 11 0x46d0b5cd3313628ab0ab31b3fcdb42e1b5b21a85acc4be0685a674f))))))))))
(br 58
(br 102 (k 6 10 0x53d4914a4ba1b4323686afc8aa1b3711e5a8ab2d57e5c84dc6d3b49d8e6dbeca9a166da871f15b978b7a184cc54a58d884a669729623131f707) (br 134 (k 6 12 0x1571ec8d2c45b95649d7e49d669124e8dc4cff11b40e42486f2b8ad24fd038c93f94ae4589727d2bc44e8a6a5214a4fa44cff4a6da4857140d694a572b5) (br 70 (k 7 14 0x4fd3340c5f98da1c6c60c2c52636858b93063216ac14fc9726cc7576522fcb931e22fb1824499f370679cdf6859b6a9a8623c5326da71f0a15758d644b5608c14b949448c14654967c4c2a4b15ca2707) (br 62 (k 7 13 0x2dd0737c83a64899f7114642e63e9b9f61ecb98cd344dcfb41cbdc6e9a6f9414ceb48fa2693e7489a4e25f4d446336d1138493750e42536337d16ece941674ba6f897674e241cb737eba16f090895cc869a3ed1388ad45f89b34d6214a8f244a92bd7295) (br 54 (k 8 14 0x5b9529b1414a6da92c4cff142609630911e3d93260a5492a921f7274248ac4f2249d093fef65052561449eda2692a5b64a4924a2da7a9449e4ac09294244dea294a832545549b6ad4b68d25b555495227fa122aac8a149930489c9492a328aa936d52842b636d30449ea294a82aec95855a8c12652bad16e899fe2cca948858c94c14a92524a83a37514854a24e4264a8adb56b8d125486764652147dfe5252589892db6137d09bc65514948dc867653c4d256122ad9947cfb23e7dc6cc7938c77f884c6d3731cff428526772524a7daf3093fc5464a88b03855b56b4d) (k 8 15 0xaf284a926441e7699a26859f62a490a32a48e49914511a79073eef6244b944a9431cc15284d489727fa12852267f8772854a23d72b521223385115215118cdb442eba42c954a424ff2c4b909703431614764dcff2e6862ccaf304b928a949a17edf44507304990c12fcaf75472889325d20684e942ec55454a82e4a14248b1cc9490945111365095e4b9fe2db43559724d5a8a187628912a50578e5112652a0c74ccafa7a964a496da5d08cdb52526aaa8524a8890a2149726ad47b4d))))))
(br 44
(br 72 (br 160 (k 5 8 0x7fa943494a929b4674ba5bd0a5bd4560a4abd4b442a5a7d) (br 148 (k 6 15 0x15d2cc2aa5991d7a499024650744f3a059db723690ca26d455d2e91b2dcbd39a9e86a144373a710d2a2abd20e8d3372241e9e86d848d99b25) (k 7 12 0x58513494b097a60a9a44e6a515075361a968a1c9c812674f17a86c4c40b42853364b510a5a68e2c087faf58214e59a145d19a4294a59d345ea9a66c94d218242a4abd194a54348d1f50249c7353d0d21b35575655444351a234694294a59d36e319))) (br 82 (k 6 13 0x12524a939be6991c10ca74789e29cde6f927679fe7310a66982458da0e46fadcd339974379be67decb0a4a5bc4f49cdf24ad3239035452d34efe37d033dd3c968ba4699e6697a89) (br 102 (k 5 13 0x2dcc72fc8b23c9704baf50aa72ac1567b1b6329ba262dcb983a345191eb122446e22a6aa4a1) (br 70 (k 3 4 0x2f4a12c4b9) (br 62 (k 3 7 0x214716754658936bd) (k 5 15 0x24ccf0bab705ca8cff25c9b4284da164a28cab2e897368e23c9624490922582bd))))))
(br 37
(br 72 (br 134 (k 5 9 0x1274bd2d4d449d3747eb34d10a59a272514d496a36125e9fa4a83a5b29362ce9711f69b19) (br 146 (br 102 (k 2 3 0x9b2ad13) (k 6 15 0x692665ee369f9599390b1eaf4a5ab289a0e34e4fa56348dcb496d345525a6513644cd3529b455a86aa94247a5434ebaa6a7e85)) (k 7 15 0x9da129aa66859ff431711a64f4d4bc6094d294cfa194d2145dadc6c479463d9162253650d736d966425274b61669c7c46e9a46cb342e3f370bf1564294abd6f8bf2e63611aab2e4b360bec81a4e2165e2349ad0d2f60991304669147d8fa7119e52cdc3ea26371308cc2d4b5366612a5095f9128a57dec898d857c64b742e2a2bc7db365b07))) (k 8 15 0x94c0d3f4dc60ad73b34d33133a19826fc2cff0c11ee864566e50eb64dc4750f231b23642d1b5ca7646cd32555e11e50a76a336d9a7fc1c19aaf49cdf859566d9a6326adabf432b6a123e362e4cd83c9499a4e2388d335422f45f2e4a5599334450714b1b2363d3ec4c5293342d196fa9aa193f40cff44c8b336220bd6091eab26e3683bec1630725c7b224a9668855c8a12a4fa2bc57b7d1b15e4bc1c89c957a3fcb944d1b0d))
(br 30
(br 90 (k 0 0 0x0) (br 65 (br 134 (k 6 13 0xb11125511433c8938b3a26cff44d3242d1392af47f9721ec8962d9a5d15e7f8b12a59a651b44ca22b09f43ca8a908598aa67c9d21a8a7e0beb917a9b1ed138da1419e30c9d3641d727fa268d) (k 8 15 0x2cd0b236fb585492167dd0c599f73d1668591542d1b7dcdc2654a8a98267967131278994d8dc946d9f7072162dca1b049d9ff4d8c87dccd2788a7a3ecff42e6e2664c96f432669ec46264ed2d36d21838bbab6a699b0b41c93c4e4b4f0db479f6214af5989299e83d0c49d154de16819fe83a3c0294a32b169e86f31cda1ed0ab318efba797450e36306769ba6693966858a6b7d5750d1146df60bea7ae53b33459abe0e41d27236999a688d0c85ace4b7b1438da4e888d336e0e4944f63681a4e99d0d8b27a46e6a93de6267d8fb41c6d2156689)) (br 134 (k 6 13 0x7b8dae3c56752f2b2cecb53523e9baa34d10a59a272513547ca7a2725a8d849fa0f292e2ccb62cea9b19) (br 68 (k 5 11 0xba851a42ea5aa52be2830b46e4a9b8b7214c1899f683af43497a4db347d) (br 189 (br 146 (k 4 8 0x4dc6d334bd2741d0b10ab3) (k 6 15 0x9b304a72cc2a57e4297a52946599729785997d5160bec304b38cd0c42cb38ccdc9d8a354d2d34e36b58d3a1a5f1f0bf6da66859a67d96707)) (k 6 12 0x25b1f5248fd0d371828dbeca185fdb59d5f5154d48d60c4c8da4ea69499699b2541c6fac6b7ad24bd0719b25536664947fccea2a29134655321725938fb42e2a4965a4be074f))))))
(br 23
(br 72 (br 134 (k 6 12 0x92c9c41e8a9a9275169b1b125accb5032eace90aa6dc45364e89a5a9aa5f6911f496a281d8493a7e81ca446d0a1a69b19) (k 8 15 0xb30cf5fab6a7a8671236850b35e91ac124e53e6a97d34518e6a1aa65555350d566d9664bd1b69c7c33e36979fe36e3f3712949d196faaea6a863fd272251f978c733c66912ab2f636fb10349c99a189b62d5b16e4caacfb9785657a468da97d3c3691b91225821f4ad99ebd2346462acd19a898dc4c899669d9134dd1f4b6164ed294dc9dacaa7cb5b6334ff7dc1c2dcda2669a1a70b26d1b2369faad7a226ab33d2a126a7a4f0b216ab44d4a26cab44d9b25)) (k 8 15 0x4ed3f49d330c155972a9c2cff0faaa8c12fd4e30686adc6c2a4b36f885294b96092d888ab31e36fb1438d9274ecff7dcf430636999b646d43859fe1832946df7370469cc5f53d729d89d91e7d942a336d9a7f95f0716e8385fc6d3349e8633df6445075991b41c83a37713ec4c534c149d5b2ccadb4e1650ca15548f8d8b93360e49c93ace2725112224990957a2ac3c932bd2a92744cff3349322499284ba335131ccff224a9264ca368519324d92ebd3e8fb44c4fd0766a4e5ca271b42883ae4ff44d1b0d))
(br 16
(br 65 (br 134 (k 6 9 0x254b4b08ff4c95441dfe89a3448912469425d19454a22589b433e4e90a7e5a436c9d138d91685112908fb9f8db3ee0ecd) (br 125 (k 5 13 0x13f84b049b2c4cd3f91eab24e5e9524b936df1724da26cf2228d913214b960b1cb3) (br 137 (k 5 8 0x2dcaf34c93a662bcbf8dd0c254da2967a304cf41d1a6692ea11075e8cf2bd4ab3) (br 146 (k 5 7 0x2bedb23d3314249d1e2bd6669c2c69c1c41c8eaa8cd5091e285131b) (k 6 15 0x37db669c9d294fd35286a6cec53e0645a7669ccc59686a69bf0b3fc3357ba191e4d97eadc6c36e8642cdb479424ed670705fdee373d11181a367f85c95f1b4cd0b2ce0f37))))) (br 134 (k 5 8 0x27e83966b70b3428ca992ac5ca0e8d15646a32bd) (br 178 (k 4 7 0x11311a4bd82a6c652713f4257a66c952d) (k 7 15 0xa512a6d113466da8d2865faf4819075349b8da4acd26e83a4b2d2929aa5ebaa9a4a5519294d2346fa4abd8491341d1fa291f4654d4964e2f4cd8a9259692f81d3c5f936598a3534b32e44a972c14bdf616654c668628659c666e4ed0b1a71b1a7434be3e15f0b3ecd32ce0e2ac9b34c42ace4b7b1565b8b75299a29457b4c6096e494a547aac7da5d7a89))))
(br 9
(br 72
(br 102
(k 6 12 0xab11f41e36a1a662ae168194389adc53956b90895185f4d95699844a8c8b1fe1689afc3ec8f3da2a4b94ac7)
(br 74
(k 5 9 0x15d559748398238a4a26cb415cb923d465794a55af4528d26d)
(br 82
(k 6 10 0x4549944d250b3368b35e883469cc36a5a42d7a4691c479665d06d599074969a41dbe85d3c3b94e59dec4cd7a89)
(br 70
(k 6 11 0x216bf21638a6ca728a28cbdaf97254bed37067c6ce650d3b42c8e2e95dbd945a7a5b1f19160860e459e4ba9eb2c4c4b84bc9cff44cdb0d)
(br 50 (k 2 2 0x1b50d) (br 54 (k 5 7 0x284a72a4cf14ec10ba4c886bf12742513559fe2cd5ebd) (br 94 (br 66 (k 3 5 0x67a8c97264b3) (br 46 (k 4 7 0x9fa2a60aac55acc59abe47a8c579fe99) (br 42 (k 4 6 0x6f156378d271264aca86c1) (br 26 (k 3 7 0x308be388d24c9346f) (k 6 15 0xd51515083ca51969545225154b4e260a4a45125389123c84753c89268541be4a3049a4c894069822d))))) (k 4 6 0x13244eda92975550554fe4e8188941e370d))))))))
(br 170 (k 5 10 0x1b55d4f54d234cd23694c35071f699a0659a5ca6a7a8391ad3) (br 184 (k 6 10 0x23685d0c8da3ca12cc88982fb1576093d888a13ee3713266506369fa520e2a6a22cd5165b070855c9754b5615e91b0d) (k 8 15 0xaf1cc8f06c6399efb12a46a84b317a3694a44d194692a4720e10d61424c7c89665d20e49507508cf7d9677b1f6509668912e5e952328da2e4cf46c344cd1b42e8649d1b4791b5096637d755ad6150d1118f1b7d8b342c26e125c99afb3fe6e17b1b446262146d2f52d1f6cd838d34cd1342c5794ab323e4a62c2c4a650a14651b426d324485342af489a361ba924a89a0e18267c6488c9496c1e863fd13c5853e871941ef2183130a58da1689c9507508ab33c8d982a7b1df646d27206a9a9efb1b70749492d951e224b126483a945ca156611283954450bf669367f8cf2c5728519a4c974651b44489744cff26d0ab08ab224ba4caf61b8d))))
(br 72
(br 134 (k 6 12 0x57c1d57accb52f4d42baa2c9d3747eb34d11b4296689c949294d496a281d8415edf59a7e92a0e96ca4ce91b429711a69b19) (br 146 (k 6 12 0x2124ee5a93c2c63b4c44c6d1326683860ab70953d278593349e266054b37d274b636bd11e5c94a4099e46d135ea542130b1ed1b368d32cd7aa6a149389fa3e52ded9141c898da26cd) (br 140 (k 7 13 0x8d2f47d2f65d081a2ae2a0e442ccfab687b41d9a4d51a5291b5a5152950a2f4cd17a5299a5d1ae745b435254655553522a9fca50bb101cd7a46a9f711a529d888da86bd10a8d3373a7106d2054a4dcb309ac2894a0a53435e8418ee811725b92e51a26a7ca51ac115d45722a8884b325ca3446a149509aa5b8885afcaf2ccd34d) (k 8 15 0x26b1b42d2d45417b5b8d983292ab2f10bc8ab644d8456509a68d354cadd8e3629c9da3685e45be304df4492768d3b42cb19a71b5aef66455597c7c9789da16df4be3f4f11b9aa169da5a94a5e19a96c6c84b7d2f8fd2433e3693a1646d2d283278fd0c31e368aa162871b4b63f3725249d094d6861742ed847121499978a5286bd2529aa34949b5820df6d2f4cd17a3e91a66e445e99a3ea26371306697257a8c9317e52946fb34e362772d53e165253b050c6f22a7ca52f89889a52b716657aa50b5062b07))))
(br 170 (k 6 15 0x2fd732cd5b5945e99afb53c536329aa23435248d93b7dcf44464e94c35070fa9e97a66a1a83a5d2529e6092a3057a8391a41e4ad3) (br 184 (k 7 10 0x46c59c444692a52972c1127a194355d824a5274d53d8886094a7317a9e9427da263713085a1885a15be1ce3646c93b1b3d4fd35a69275ed6553e2319113999418da7e5ecb32f6a7b6cfb9492944488d654596c1c535614464e9ea6e44507948494465b0d) (br 198 (br 134 (k 6 12 0xa92867e44a0e551142c4bf2859a4d9fe33cb15ca1441d9a4c9746519a6d047975025891244cff25c9b42932bd) (k 7 15 0x11b4452524b1341c9a8c133e3249d0b4464a4852d83d0c49e269e8c14463292f0493854e3681a4f4389896d0e0faf28689a0e214cd92e74939fe89e2c8da9e19b438c92d83de4608c189866c6d0b44e4a83a848da4e85aca36e0e3364a8f08f5589b6f91b3058e67bec6fa0e4c907528a52e50ab3)) (br 212 (k 7 14 0x42c60c549fc4463c6c2168650d6e608518de9fc9d35a68bea1452e74c113bc8d363688c648894d8da167f91b7dcdc11a735dc5f53d729d95e7f8db1b4fb66c1c4a535a1991334898d91b83a2313316162532850a328cd368fa2e5134688926437ca6855ec3456d5f8da26858db42d1e17ab92bc89a7e6fa95662e46d2bccd44e1b25) (br 134 (k 4 7 0x25cbd1944659a7d5346d1728d) (br 68 (k 3 4 0x41cfb284b3) (k 7 15 0x2c4a12ccb396650c4d19494889823051146df646cc12bc95898432c60e23ca13364a7307d15d4a4a956294952a4d21c51a334954c86c5999e304b7898c18ca0e928bd4f459edaa6a7ba534d2d49722470c189a3292a0e0ff5299a389723e9424690c21d8492c24c7c897460a223354549cc15bcb97d91b42e4a2c60f7b))))))))))))))))
  · exact (br 170
(br 65
(br 134 (br 102 (k 4 7 0x8ca4b3f13f8ca4a94c1c9aa3294a0ea2da497) (br 94 (k 4 7 0x13f4652115edf41c83c6ca8a52aca764eeeb25) (br 62 (k 4 8 0x46d0b27585111078da233728a9bc8529) (k 7 15 0x2651119f4527694dd55d048adcbf33e4e599620a944c6d073ed862dca12c5fe49d294952146cb123572851325088f489fe33d7224f3f2250733d1a5509fc6d86439fe57994888e230cff284948d291429b45c8c33fc6796259ae50a75)))) (br 146 (k 7 14 0xa126c9115b1b73793a0e81a36a512741d0346d094ed4b8d0df4860e8ddf45296250a54a793f9d9861378b2435708f529224492e589366d2362e51b26f16194da8526e9fa869dd764ebd13b49e36248499b881a366fa94912851e40d56638a12acc72c52b4d24e596b61b42bd4a3da693b4ccc353d039fa0e27e52c0cc342d07b492ecd) (br 131 (k 6 12 0x2831b56417b1b94d14cd53d0b4553f0c37d9b6335458da2a88a1694cdc30d0b8d91b94cec60850b0d3b334ff428861b48d2f4cd5356333) (k 8 15 0x49d031fe81add750adb36863692449d0ba1a7e9da6b4d24edf05ed0cdf93a9a2fd1ac11452364e9fa6b110a69ed151b4c15f8c35393629d7314a60d0ce6334bd29a399834323c6c9aa762949793a522bc5eaaca931c84acdbe4cd274fd290af52a2a36dec36e444cd4a8a9cc668da5ea245e8daa6da6362acb315e6194abd534529324cd3f4ed568d6093588bec21449a18506872760927a69be37dfe889272864717ea19ce3649d354552925293c6d117dcf448529455bea6828d1a5ec8515608933434118eb3dac9fab69ed6484a7aa0d35358d86d0da9ad34949f461a4294a362337))))
(br 158
(k 0 0 0x0)
(br 51
(br 72 (br 134 (k 5 9 0x12709793d148da9b354bcb5a6a4d6b32524b6125e9ac644bd6193a0f29) (k 7 15 0x11b42d154a4c14bc5fc9519ab98d8956f98297c7c94a5e8fd3c9aa5297d2494a16978669c45ea9a3a91a66ae4958fd0c519164d95659a162ad2946ca350cc14bdf7371155157a3a8bd3686d4699a4bd1b1c55b16e8dae495429334beea283272cb2f4d69a5b471534b90e25ca3583191fe5258666c1c619425292a2174f151256da6c57bd6abb275e884a9495a683d8ca52c0d0747caca4f1b42d9b25)) (br 102 (k 5 8 0x43486afd4f4dc579755491549d32294af97972fb1167d9b71f15e859b707) (br 134 (k 5 13 0x551a47321e4f6d60440d874f12f61d1450962ff0894d9622dd5255a52b91425c9f4af) (br 62 (k 5 12 0x24284a23375f56d4641da8a84d241a9328897cb91525ca345897295) (k 7 15 0xd3273fd092f69b834d82589365991e4e6183491ca12561249c7dc246223e7dc9d09c8816892be90263c94859433718295a7a94208d2848239041b2854a850ff5f9364ce9e859091a71b4cc7f8b784b6d0b8fa6e07330d825caac992a5f61a60e8d)))))
(br 44
(br 72 (br 146 (k 4 11 0xd2a0a9428343939729daf54d434cd09493) (k 7 15 0x14117a3e97c5e8a48f8fa17ebd1f4cd9ba0e86d84468da86a9ca0a1ab917a2351929cb942e245e8fa66a0e29e339d08fa0e8d0ade058550e32a8af71221b2945509b08bd4248d3373a7112f4d632b0a834d17ac1)) (k 7 13 0x1a5452e48928497049a14cf5ca343fd0942952589826d1f460a3e8382498341425214466e44519ad888cdc5f3e972a51094de9a20f37b08a92048d3890a5cb341be5b88f47d82aec9c88c253b528a55091258a1b25))
(br 37
(br 58 (k 7 12 0x4dc58c945f14f4d8be358ee0c2851ecc150a942bcbf28582950c35f9361c4b98fa921be38aacb12a5f69ba0e8d20e2966e0774d126922f9723892a7d1723883d9227fa841a52961aa4b1236b942871284fb0d08d8d4494787b3890a2171f4656e1c48197d374650d6f8af2fe0ecd) (br 134 (k 5 9 0x56e6a4ee9b1b2c25a69b274bc24f591a4814297b252eaa6c6529) (br 146 (k 5 7 0x9524e9d97e46d275d6b2bd14a42d3456493528ab34902cd) (br 131 (k 4 7 0x4cc284af238c1399131b19b15) (br 125 (k 5 8 0xf642c6c5ea9ac485fb090a166bd234a938b7c5e94a4a9722e5192951ac1) (k 6 15 0x67a9a60a5ebf29ab2d6c1f48d3345caf6362f5821c4a76fa5f1f1036fa5f4f08daf48d38a5ea6d2429b3337d414d63e9da1681a524fc3e97a66c7e3697a4f430bd23499d363646d096fa5f37))))))
(br 30
(br 58 (br 134 (k 6 10 0x34a14b10551c586a926a8ca4a94a445b98e5f962ff19e625254467eb91f4af11b41d21389294cac2cd) (k 8 15 0x288ae8f11c531ac5f0a418f254de9e1885f23904848f6478af31d322bcbf60a54890e683a3e44858bed079bab626420a964a852b64a97258952254b98f871254b9a1a923054d07f5593658952fb9b897254b12a63283a342a4b924a2247cfb15258a55323889916271b692142549243434453741d19a68a92e51a7d0e6858b76d986076991c47b26a99915224e29bab6df50d2f7d8a7add2f2b6df8c857b0d0b36e0ecd)) (br 134 (k 5 14 0xa8a648faa29ad84336b3253021a44505cc6e6e8fe65256c50a37d03dead23ed345c762a6c6529) (br 68 (k 4 9 0x15992a82a4a2abd53434b347d) (br 167 (k 5 10 0x4a52f4553741c5eabaa6a12368c14bd7253c7c52afa4a9432fd595ea9b252a2cd) (k 8 15 0x25449e3e85a2a8c95192af44a97b5d1195292b4d0b741ce226e6e17b1f46507294be5ca34599f44545f1eca541cb98daa2cd18214e734292a26f1b37d15182699cd7a1663594e02882a52569a47d5b50ca74dcfb41d1a234953e8348fa4c8e292c6d5126685cfd9a2e56d254a72364cd255b15336e37431b659cdcfb14a4a9595e99b250d8c14bc518b939c7c8fa9b4923f431b659cdc94a2b070cdd8a9a60c6466c9463a70c15f94e598a325299305f6a491b49ca899b19a191b49d0b4a66e31a8d6757d17eb88dabd1f4cd8f93346499ca515838a5254acaf45292b4d0a541e36a8b364b7b)))))
(br 23
(br 58 (k 8 15 0x26c691254de4e9130cff1630912fa485995e58d4c8123ec7928c72f890b6c5b9ba945f89b9b8c3838c3304bf2c63e950df5f8c125dad30b9d33c848d25cd363e42e6e2aca92c5f62c60e8d099534be17f22be85fb6a922966e5c8e2163074dc8ac7d5d4a9f461a166d92147c63c9c589571b50d2f7d8df4bcb78c8c342cdb83b3434c8d2c53649d194a5222431b41c94c95862c5fe534b322292cfd69485295c8fa5788925d072e59b0d) (k 8 15 0x1a48111492a12494fb939258ca2aa52545ba4a5245bc653741c93c957e1be83aff0a24f1f42d072931914193c96861bf1f41c93aeb25acaf484ab24c8c73fc5f29d375292b4d0be5c9321c45f2e57a2052a7d05f2e57e3b85b9c4b917e3ea7871a194e2f54d9b91b0e29ba8ca9294b97d8a583a348390737d03a889290eea41d259f8328da3120e471cc898db34938b4c9e9a535619aa5e083c6d0a81d64bd929b15d54d8ca530d))
(br 16
(br 94 (k 6 11 0x14f2bd27514ff6dc464e2a492b631338fa1683a1a2a2a29c4c18c93b49e4b4320e7d9663355129325a1e6c9390d0e319a1e14598a32cd6e46d076d98d9a9febf) (br 134 (k 6 12 0xde50b0c59a1cb720414a6440d2f4a4f683a34651595c569a6a4a6d0b12dc83a06c31278ca533b3feda465221870733e8a5788da6c912c4589566da35727520e3291241ceacd) (br 102 (k 6 12 0x2fd4f5b48da06a72366da074914f43113373ec6d9f64dd3f45587070da208d2408ca52c94b92b64be925c8bd8e71b2b6df7d90b156fb9b8a49727353d7b8c85795252b0d0b36e0e75) (br 70 (k 6 11 0x26c60a9abf1625c952fb05f152b95f8712e5f653a4448cdc5c922424b92a694a32a6a6a91c685c9238dce8cf26d091a4b9152a7a46bb1f1456190e2a8d230d2307) (k 7 15 0x850a1104911a44c98295b68c12c6127512a34854a1522304a72c6135d1f68f8ab31c2d124ea0528f26c5f1ac55a54a1152b6a44e6505694255924e1cd3b92a0e8f9d71a232a8ced5929aa1bfcbd922acc26fa2c71f17c9d9aca184a54a4493a12506777bae82f9d4622552529d3712529ea69b9ff6d23f8d5f492a3e8aa4288d769ea5)))))
(br 9
(br 58 (k 8 14 0x990b1a9893559078dc955b1265497c2fd1e888c3444f64c8af2fca160a547fa3683a3e46d2992889ad8411a4a0a2a94a4458c266e852424d5278da5e524b98f92f2ad1f9b8731734f5ee3214ac342cdb83b341ce36889824794d27e679131b4bcdf305118f90b9b88892eab2c4a97da3410a5510467d14691ce4e4a51951522232b0a5290a1586284b17f91b10a48cfd6910b214a5725793f25c6dc1c83ae294cdd5b2e59b0d) (br 134 (k 5 9 0x49cb0cd52f0855a6365a64ebad349a88da0685ac97b252eaa6c6459a0f29) (br 70 (k 5 9 0x11b4a50b28aa8a1294a924d591a6c7c3355d4263ea6a9294cdc428e226b711a69a2058319) (k 7 15 0x494c11024c841b6a149520e9291b524b74dc38c645ba6b2541cff5f84caff0a47d0b1831941c93c96861bf1f41cbac96b2bd0d24c859c94a717d4a4ad34928d2448824092553442e4a7da644c9c4da24b3f0e644c6d0a204cacd))))
(br 58
(br 134
(k 6 11 0x995854d4447111e38ae44894249d7e123275b84c96ea9122a1619622c5fe2433f33c892ccb15ca14389727d1199f92e1c60e465354a6b641d299b972cd)
(br 102
(k 6 12 0x1c444d6c97d24b90990ecb91c439a3c858d8852077f1128a9c55b6fbec61a66559b6858df4bcab7dcdc524b9398df50d2f2e69e37c85bdc642368b1cc972bd86859b707)
(br 62 (k 6 10 0x16d41d1922244a0e8cd6c2491b41cb7a693349222aeafa42511a6cdcb9222a68e22a5728d099b691a31c4cb0cb123f9d1236d8a911266ba95) (br 70 (k 6 13 0x15b0db93a5e8d986859febf12e9b149848d25c85f254a91364a952b9c68db37d0baec7c67b5aa6cdc3049b33cc730cb95596254bec51586438aa3492307) (br 66 (k 6 11 0x20e50511a6cdc3051b93a76304b18493bbec9444d6c1dcbf23c54a6c892866e8c851124299282457e49904292a4bf6d) (br 182 (k 6 11 0x15b0fb2fca160a22951325bd243052aa4d0c47983371425884d966adc9cc34ed4b2516253cff4ed4b07) (br 190 (k 4 7 0x692448396e6f93260a4aa5) (br 198 (k 4 7 0x30492ad20be54d3642a8a22a5) (br 214 (k 4 8 0x425214669a41c92609094ee4aa5) (k 6 15 0x2c42bd1e6942460a4a910c14449dc948e2228ca0e9552488cdd251f683a337ba69214449dc1c9dc977a0866996647188889f7274ed09c888ca0e9529b3752461a7725398da85a954dcaec969ea5))))))))))
(br 177
(k 7 12 0x9aa5293c6d0b236949831525284a92a697d5754d335499aa2b1f23694a2a4bca4c6e3f3711b2e55b2550a4a59d08d1ce2469388695069a234a5254bd60c64a2a96a1a829ba7e978a6c7e670723693935b0a5e8ca530d)
(br 191 (br 102 (k 4 6 0x12537d071be81a4b3f27f750df9fab68aa0f1b) (br 134 (k 4 5 0x135534acc94d8aeaa6c6529) (br 146 (k 4 6 0x2b293aeabd2135d2134d) (br 131 (k 3 3 0x4552f17b1b) (k 6 15 0x8d982142bfb694e8d254a55f55d53446902479f48d982bd1194a5355759d5351a4a88d2551b3e9274bd1b4557b1f1b685a373723e9388d6087d2f4bea1a5e8d88d8bebd236a2fb))))) (br 233 (k 8 15 0x1154a52f0df8dac2609414269a97c7c2171b5363e97d246750b1f54d3363f432368aa5297a1646d433052f8fcdc5c92a5394d304e65d54dde8a6b7ca311ac1bd94db2c645e91966959a6c1c287274ed755e8aca86a5a691b4cd5149d3f66c9446d27a6a6a9795992a3294c348fa06978fb5350b8da4e4a52f8a8c342cb30fa6691a55bee6e2dcdf46d2f0b95e99a350fb7514a34d345eb0632236cd5360e2951914b6d20693a7e535078db349513f9399abaaf64a28b1b29b274bcac97b25585194a61b9b) (br 205 (k 7 15 0x66a9b1b42c6691b4be8ab0945a4a5284935a6c7c94c545e99a4695619b45455354a63f372864a481625be27e679c63653e5e1cd7bba84d6e28d29469a688d2954d254bd60c6453d658c866c6e52525295862b0709dd754a4a8bad654f2b3275e9192569a40d274fc9fa0f1b66c94535698d94d93a5e49d4f564bd92925b094d8ca530d) (k 7 14 0x1bea6c6d0b45437d0b8d8bd1f4cdb09414269a97c7c1331b2134d8fa5f4909d8dabd534cd8fa5f4323694a2a8583890942c6c99166df17ac14be3f371464796e6f9821c48524f4d12a5eb04e61c54d3046229adf29aa311ac1bd94db2c64a4a9aa0a6e46666a589bc6e8a4667e3fe2b0714a35b274ed755eaba2969a50d274ec8dad299a4f5966c941734d586365364e97893d664a5d54d8ca530d)))))))))))))))
(br 177
(br 58
(br 65
(br 134 (k 4 6 0xcd1f48d206df2528ba770720f1b) (br 131 (k 6 10 0x94c551754429aa5234b2335622188d534cd6750b330af33df649966699376da17210b63f97e6f95f1b) (br 137 (k 5 9 0x266a51728516da0a9294929429b47d19e8d0b72bd4a448fa4ba2acd) (br 155 (k 4 8 0x10a88a95153055d2cca48fa4699a50ebafb) (br 164 (k 3 4 0x23c7119a46adc99) (k 6 15 0x1194ce9a46a364ca226fbed73182bf2cd611f6889fe818ab9befb99a2f4f1865799e6f85d0ff5f54a6d1f426a148d2366fb363343))))))
(br 134 (k 4 6 0x1355148120f515846fa0f29) (br 102 (k 6 12 0x1869b25ca929446d864da171f16e6d9364b98e5295642c4c5f90a6194afb112b912e7d94a5f97307) (k 7 15 0x1414554925424e8ad05615450920f494a4ba4cd7422481b685a55189a0e84a2a0a4a1136336d36b3a1aa1423c7137cc14a84a972c11c48f14adf265f64cd2f8387f9663998e5c9346d42d3433cc730d42389364b87117c7d8c133e26a116e8d9329b5587728465548a926d728d097264a92e51a7d))))
(br 51
(br 65 (br 134 (k 5 9 0x2c4b9236839be8511a579946d10a7d1be36e0e8db346f90b83a36bd) (br 131 (k 6 13 0x50d0b0b1a1a2ea7cb53f0db5ed3f37d4153e86509f659ca46197e6f95e59cdc172a52f4b2218b32850a42d6333) (k 8 15 0x698f67fa0699a1615ea51ee374326ca191e60afc5ea06b319a4b48d14a6d214cd2c86d214cd15e67d0c8e45d194551b49ca1ca4cf3e86d18267a347d335422147d59c4c40e4e9aa6656e361be67a948d16e459f45b8662499ea8d0c6399ea12ce273d1be3e942a196661a664555b8d8ab2bca13043e94315156b389cdc5793d5457d36d5911e6795f432877524e9bdac8594a4293d4a51b6113f93a7a96a674d608550c65d1944d1b426d4a459f48526645a348cb36220ba388a560aac972a4b326693af659abc9b18259b1dbe30cbd17239a3c8b37c9b28caf31e36fb))) (br 134 (k 4 5 0x81b7c4fe532f0af96c1ca6a0f1b) (br 131 (k 4 7 0x11b42c899668b15e5f0da4291b5111aa1186cd) (br 125 (k 6 12 0x17a668bf33cafb786e5c90b1b1462176150d7a3688f5292a5c90ac114da885295ebd5347d0c15f97a8d18ecdc4852c4cff3377a4a533b790adf) (k 7 15 0x14f5cc50d6c97a4e99aa6a7899a346d2547d3348550c4c37d03a797e8f2061b5614b47d89acc28626479674917e4d9662ba6d4b47d2345b9465fb36274325e8da864547d898bd59cdc3d85f23d5628d13237330dd16428bd2ad3649c85859132e47d2149b5994d1568b937432668ccbda71f)))))
(br 44
(br 65 (br 134 (k 4 8 0xe28d1425d1946d1f45492e519428520ebd) (br 131 (k 6 11 0xbb2d1515352d529b446d214451952922589f454962509466fa348dac296a52bd16e6f8976197ecd) (k 7 15 0x27ea6982bf5ccb328296a528dab64d6a2ab929a295155e67132169992d40d15464a0c9d294ce274f10b49cb2d6d1ea7a7e3057e6f93b4d4df46dfe3048db7c7f33cff89d0c4a64e186b77fa221bf432fe369994337c428e31b2af6116667c44c189cf4a19be1b4718da22186bd295822cd1533cc189cdc234a52162228cc78d8852cc519566792ebd6f8a3294851fd82fb))) (br 96 (k 4 8 0x1beb33ec8f5588f51af4368553b8ca17d1ea5) (br 166 (k 5 10 0x8d9f68397d0d0b38cac2a7a8683a1b6d107468da3e90a849c4b9) (k 8 15 0x2376d1cc645c8b35e96d66b2329544c69915e8fb412da41d09a2acaae883db5890d465a8a2a44e6a2955d1f4bda08468a13ecb3c4db459852650a32e88a7d14a4d8ca1a8517a4685a58d5b5455e98d46ca509085236321a8b8a27692370a84cd42f4cd41f0b51c49c48ca6a968a1af43ec66839d18b38972ad9853262da8b8b17a3299a468e246d2f2ee86269b8294af1b10adf7da1a23713435b616652cb4df4560f61))))
(br 37
(br 72 (br 134 (k 4 8 0x49d454b5035352f25b07089a68a32be0f1b) (br 125 (k 6 12 0x29473224b91ec5591a71214558fa4299e528a92257e5981aadaab214cf2947d5e885af4651b54d57b7c5792e5987f528af284b94a90a0feab30cbd2e4a525d1ac107b30d5e5c96707) (br 143 (k 7 14 0x29a66d15154b5292ea83af6a794d4544699b2dc8ed45457d2b6a7d376b1908dae9072946da6883a9b1b44d9b490be899355657a17d1a0bf19429494659b9d14337c4dc6d075e907968a536a9a2847126d1a1371b44d9b850ba368d328d1a1b50a30d0b669946689b5e89b25c5f4689b409f423c858d919978a32e4a160a0e95) (k 7 15 0x25f4f15b524955091ebf21611e9da8cfa4bd430720eb32368ba5e1063897e5c8ee4d934ceafaaea9a3699a52e1465136429f45f93683a5633432064563697850c6c50b6cb383cdc4b92a5493610a52adc5b94aacdf44a94a42d44cda182e8735d18d608ab52a0e8d1f4cd5087d1464d97255af42fa956713)))) (br 134 (k 5 8 0x1c47fa145d1946d152469f41ee226fa3630e0ecd1215189783a36bd) (br 125 (k 6 11 0x4655b4f56108f9b8af8ba262de4ba3e671115e60d0c5e9664d95edf07f22cff1bcdf2bede998c7adc6c5799e6d96707) (br 131 (k 5 12 0x11b4844b96224c8625d0b430b133cbf30c9325cfa24caf23de4619b68f19a46a846da76b3) (k 6 15 0x24eb7abea7a7e579be7fd0c9b28647982bf17ab317e7f9114651b4a5273e8df30542156bd295671324e99a7e9d9fe4fd1158447ad6b0c9e0626cbf8dcf46f8b7446264548956e3737)))))
(br 30
(br 65
(br 134 (k 6 12 0xb12e448622839be8da144c96657974651b4429f46fa3636e0ecd0ab3fcaf6f92d45d454652183a36bd) (br 125 (br 141 (k 4 12 0x85618e2839fc6f37c8f26caf28cc7) (br 131 (k 4 8 0x6f5eabd2136cb333cc3) (br 111 (k 5 8 0xa325ccf076af2a45592e57b04c70859aa668895293a32b3) (br 96 (k 3 5 0x23d3f1bccf12aaf) (k 5 15 0x2bc7b1dc97099254815289a388aa2e8ca368b33e8c3429354cd19668c728d1b11))))) (k 7 11 0x4dd0b29e294c11ec8f43088a94a32e93310d0b3993349e9e8f16e4de226f9f49d8f61ee06b30db30c8e46d21ce8d34ecc3bc8a330c5fb6c99b4cfa42cd336d1b47967072828ca2e8da6a9ba6634ccf2dc8babc970dc3f9fe6f96e5791e862bcc722a470c4858bf6d9cc4da0e3d9b685d3cfa12e69b6c7b2ad6713)))
(br 134 (k 4 7 0x1372872d4bd351be83ca49aa8acec64b0aa34d) (k 8 15 0x4caacaf34ece4d91c6f8afb0985a1b3aa48d425cc72bd32429f42e57a2e8ca3690a3eacc49c57ca5be5b444d6c99a53495863617a4294b6d67452e148d60beca18fa19ebd2147d5988ab7d1b0e246b05f7370859a6c59672d4ce2e978b342cdb8985ba8cc3146db24e362dd0b8ac1c50e5aa6a1246d0794a2a5158b0b92bd3ca7a65073164ca0f7b20e84a2a89b08a2d84a2d673a455452659d23683cb55d14a3e92b4d1f64db36931f12a6691a529661b44aaf44d2347d429411f45dce8b6af44a57a35134651b4951f48d11a85674e20e493a5f7150469a68a184a8baf54d2358319)))
(br 23
(br 72
(br 134 (k 5 9 0x85b34ff2cc225be97c9d450bd2e4b32be0e97cb50320e449354be9b1b) (br 131 (k 6 10 0x1b659c4d172171f1463896e3f95e85c54df11f0ada659ad69d9f65de17330935b95336d465095f1b) (br 125 (k 6 13 0xab25ccf5e9521ec895f8bd2956624ebd5347d57b7c5197a1ed152259a46c6c579662fc772f4b925c9928d1a28ca1328da20c6d1dc8f5290ac1) (br 143 (k 6 10 0x10b1664291e2dd3285d0c8996645556858b3a6b049694d84a528ccbc4fd2785b7c31d465347322536234bd335571b) (k 7 15 0x62c6d304a118214a8d49ca341d0d5b1425f1dc3d98212aa6b04715268614a5d06d65ada3c93a5e818bf4f2369b24e81acc678ee5f89b1dc6a6691719e6fd9c8597e4debd9d2878b238852645799ea30af94a4edf146819a64d9ff2f3e8df1946d1f44da15671326661a5e28567306361b64d99f431f62737)))))
(br 134 (k 6 11 0x224971ec452ae3d9fe69a145d1623c90a409124c994669b4d48ff34d0ab89f45194233d625ca346f92d45d454652183a36bd) (br 131 (k 6 11 0x25b110fa59c4c9fc5517464a4a8a50e5aa0c6c42e7ea19578dc846da27372168dcec28d1324cb32184a92e6d285575c50b33) (br 125 (k 6 12 0xa51359a2e8b1368a53e90a46c4423d466792e1eccf579275998edf27aa690b969091bd7a36881aaca1264a3468b342b044d9466395f1b) (br 155 (k 4 6 0x9b4ed3330d1b19e33cfb13) (k 7 15 0x3d8b728d4a515824bd0c9b1151ecc14791b2dca33eafc5297ab32ae998699572d40d174651b237354cd27a196650d4f5154140d1545d1949d3346cfb13157304df93a6650c9b8d8b7544b316e8d9f6273d))))))
(br 16
(br 65 (br 134 (k 5 8 0x2c44499e8d1745895e651b43fdbe8da0ebd13f225be88a3630e0ecd) (br 125 (br 102 (k 5 8 0x8aa668cc449918f1b15e61c1c2a4612255e4d98edf) (br 94 (k 4 9 0x49ec23893242b7c33e1242b0458c1d1b) (br 70 (k 5 13 0x9da4e12a264882eab28c5593651b1ca92c44dae43f99ec3) (k 6 15 0xaf304b10c12ccd240912a510230cf47116696954459225091228cab0fec74a9742965a651526096215e3f8de67b04972a49b30cb32c54a389b4588b1368b331c9528cba85)))) (k 7 15 0xc153c6d9a62bcc38dc1c699861a67f10c579bf0b4cd5b15b32b0a2c52a8f8cd0c0d23ba947ba18cf30cd383936470cd236864d861c6d0b36e0ea120eb31274cd1b16e8dbfcdfa193623d7e59cf40e71b36d1e508c14fe86598db284b383cdc8ba369aa6e998608e24caf53d1465d1b495234cd19e7f95e47a189512a6d1566796263a34cd25d422bc3d956bd1b43da156713))) (k 8 15 0x26c5f8ee33d37430da66a845b9be6090ab322e0a3adcd45195f334a5278d91b49c50d7a42ca5be454204db1be536d67582fb1828a8cd5089999ebd2156637d1722b1b282c17dcdc186c59a659cb5338ba5e50cdb2cca18994315efb10a6697a44a3ca18d84a9663ecb35ed2561216af953418ac1c9ba0ea4af62e8bd3346d2151241d4f25a5edecdea5aa6d276a3344c94a8d25ac48da4687166d24ca46cdf41c4569b494a896a8aa1a7e46d4d9ad24a4c273a20f2d1b54d0fb6f8ab8da0ebd27e99a9a41e5a8d0df8aab2cdc2c7c1742eb6caba685d528a518295369355145c9375d2939d0e2a49734d1367d873195436d4685f2cc9aa2ab2a92a2aa2710e39d12ac12da3f92a855e8712845f14650afc5290ace85d2970a32a3c8da6d9b190da36cb9839122a4b92cd0a1be83ca51b515515e8df28c6d41d1b0d))
(br 72
(br 134
(k 6 12 0x4b415f0b464b39fa8a81b7d4d1034fe532f054b365b0707bad8da8389da154549c6d4bc7da6a331b)
(br 131 (k 7 12 0x89a2f772b6b5a76859f6852a28cc7c6696750cdb2ce264dd8b2ce2e30d6b2cc8b52cfb42e3f2d266df10b6d9f6498ff47c8f6199e2dc7757c5faa71f23ccf518df2a54b5785e99b2d44c6c2956e252cd29485548a9a086dd759d6356d252a2b354d8c93b3361715) (br 125 (br 111 (br 68 (k 1 1 0x115) (br 63 (k 1 1 0xc1) (br 48 (k 4 8 0x26ca325ccf294a92f4af) (k 7 15 0x12723294a4e8aa86a6a373307b25cae15d9153f1242e5c99a376f25293c2c2e8ab408de2354a54c7c174a75b15ecf0ba238e6334a5254a929a7dc486d17e54a34bd1f46e4dc3eca6de25293e4499e9e7639)))) (k 7 13 0xbf2bc584f62948da68cf31c3f98d1740c4a9062f9728f2e847aacaf2f455936cd234e20ee3795e7b29489519152953226ca342c6c6790212eaf33cab2cd7a0ba7f29b195290a0e681aacbd2e497264a528d1ac1)) (br 143 (k 7 15 0x34d4b42c28d7e3b93669897599274cd0a4793285d0c93a5a8595d6752d49d15b088d29495a6b0496a6a5454d84991949158ccbc4fd278596699b7c1127718d5331ccf14c8f518398febf19a9697c5292a44a3d5623cb911e531135b1351ecef436187319e5cab77b225371b) (k 8 15 0xb39822cf153051e10b6d1332ea554223eb6bf5cc97ace81acc4bd1ba0aa6a584dcbd1b55d3352c33e8aa5a827db38af28cb714a8514b4690a4a8dac1508df28c2965ea5adc5eb05671324e97a668186fa5f67182a11be5196e2f582b389d3c6f8a1266df898bf08933cfa50c4e36a6d245791b7f9be25ca53051e3b897d353f3057e25d36214a559849d7aae8fa968cc96ab37d15b5e8974694a85adc5956bb68b6ca5415171abeaba33e5b5111aaea846f97ecd89d0c0fab3e25758aa861465d2154a50cbf07f5ea3d824bd662ac9b33c6d93667d0cae8c133d1a66a84549465099e7d0df4bccf5e8fa42ace2737)))))
(br 184
(br 134 (k 4 6 0x14d5150329b1b41c2357311) (br 131 (k 6 11 0x33652a6c551751551286adaa69ba8a44a82a6c6c3e8da669374fcb3378bd2194d58cb46688656d1b42d0a56d1b3ed6333) (br 140 (k 5 8 0x388ff42d0c4690aba892df115428e2adc6c6367ab499aaea6b1114356e4f4d) (k 7 15 0x895945d56146cc1a0a6a889335868aa9c4c99a528bd3c2be3693a2e166df53caf22e81a4ecf2fcff89d0c8ba5296ac24792d5856e1c636a6d243fe36888c146d11586273d156c28a18a8a16099e5991146cdf1c428d1a5eb05f737))))
(br 198 (br 134 (k 5 12 0x5511449d4548622839be8da145d19a651b4264856f92d83a36bd) (k 7 15 0x90a4e9d91b49d3badbed732ccbf584819273fd036f96f4f186b7abea7a7e7f9be1fd0b5799e1ec5ea5c5cb04b38cd0c56e3615eb7c6d0349d3b33df73d14240d829f96660d6f085608df8a9113067e7f22e8dd6ccf7dcdc9aa9e1fea53049756c51b3e8618edf18e5792e51b05f64f4a51b460a34cd508a52156713286a0943284b337e7e30d1346e6e9d943675793ec8f2ce5b07)) (br 212 (br 134 (k 5 9 0x11ab090adf1bea2a654d10a66c44486528ba7696c1d1b) (k 8 15 0x2769f888cfd3bad93345d534eecefb2cc60966bf2776120685823622fb49d0b536664b5358bd3c8dd243f90b579fe6f99e194428e260af47b34cff8cd0ca1a223063624eb5a2ec12651526a9699b1122adf46df73729e99867af45ba34cd1fe6791e8618edf286a2a66c119b1146df62da8d335423051121567131fe6f99e6687d234cdb093f237374ecde16ea9264a11464c92ebd1728d2191350d0b4ed371f669a172117b1b588d327e6d6947fa850b07)) (k 7 14 0x37c609748924e576662ce6b1323696abaa696f490df99a368196b57e5a94a4e3fcaf33cdf7dd0ca196629b1b11ac1445f73d22a679825991146c4a97ac17dcdc25e861ee36175be37e9a38897296223eca12fd8259c64679122bcb312ebd218cd11a43b08fb42d1b58c1c4ba36838b9468712657b0d))))))))))))
(br 96 (br 131 (k 4 7 0x11b5141cc8989972a2cb515) (k 8 15 0x44cb52950455eda37d575cce64b73a12a46cb52f51535b08abdb4a12cd9dbd94151559c8913131134bd7a36a9b4f1294b63685a2e4a5356359d25297a4e9aa8a46d45a8af55d08d256526d16e5eea244cb62743085b6b0ac888db38d3d0da92257b647162f55d1a8b259942216bd1d4a52a294a35f7370b0a2b4d1b4bd57453cb49a4b4bd1b52a09746b224492b2d1b4ca322bd2346454a6451b2dce8559664b92abd19496a94751b45868296d3496a370b1f)) (br 66 (br 134 (k 5 8 0x448a89a6b7a6a5e6fc9c5366a8c9696342de9a6d93a5f1b) (k 7 15 0xfa59c4c5352f59633675842cef644d6c6faeab5ac2a69132273340d4b97d3c8da124a5b1a89615a68a9a87b16e972cca58cd0cbba2a42d4355cdf4bc44d6e5caf6c891539c6e32b0cdc15e36baa666d94a213454a453e9a9ac659d4684dae8ca4a9b519495369612ce2fe74955e8b733cb0ad2aea8a8aa828caf4fb1f11f4666624c949cc898da2b07)) (br 56 (k 7 13 0x1431647d3ed0d12e53c1c1f50d5b91e6fa0e75119328ea6905baacf621a89adcda6792e5384badcbf3348b33d4625ca333ca72fdbe29c53afcb983a3486881acd3f1b48933e8622681adcff97823c546d56ccf0a8a8c8b679cc894363628c2b91e39accb6b0a8fa1aab6f886ca515464b383af447a0e224cf1ec9b28d075e907a68ea3e8da95) (br 166 (k 7 14 0x3fd172869fc9d2f14a2291b4bc06adc9a3a8950d4da3e8a72e51b1f05ba946d1d49a3e91a2dd2f46c8f12adf8ccdc0e6449ee3628e5e334a31f51e2fca52bcb36fbeca2a328aa5b070a5518a53691b4bc8f41c6d968df41cb94691b37ca341d9d5b59a2124f0d) (br 196 (k 5 11 0x94c4c5f2e49aa52a2a7e8aa16cd233ad5758d24e81a36d2b328aa6aa291584a9361) (k 8 15 0x2368ac4d4553d0916e41d1a4492f46d434dc85bed075e91346d152a30766d2416e46ccd294fd1526e39b2244c6d075e91541d9a41d0996e14849518d8a4a6b154fd4f6694b1925a8cc3484a4e4b57d2f50b8d91b979be1168da8c5e8fa66b7c454b3d19724694a69ade2668cb94bd1b226b71728f9b8518f71b0468d56d5e99a3eb7df614b4de26a299b2d0b6d254352e5aa0a8b1b16e85c560e4b52f53d355161b61))))))))
  · exact (br 96
(br 150
(br 161 (k 5 8 0x11195a4aaeaa69f13e959762ed2b4952b211094964e51a662555edb) (br 147 (k 6 10 0x1b51b6598b240994b0a9e9fa2eaee744e8db2054a4a51b85236b4a1297a546da576d0cac294a565094a9412553b25) (br 133 (k 6 15 0x9c97d3b468ea5a94a294ca810ca5923e95c849597e84a429522785242504236b2bb95db4382a52d521ac93a84a2725) (k 5 10 0x4452a31cad472442bcbf499069fa7cdb13e5292e61b1c4a902bb))))
(br 70 (br 64 (k 6 11 0x27c83052d7eaa4e70a516f229f39426162be3249c5ad7c5595e4fc6441d9eba2bca520c9f13e531bc27c4b90ad6da5f0ab25ca53292a575296b70aaaa3213f21466db3b) (br 74 (k 7 13 0x12131288d348cae288a065c4a106b5d8ea3944642286520bf90a06bb242859212ecad47242a3c44d896b4dacdb4acaba88a9a4a633851452d44aeaea1d74a1aba9da5f8d90a120799597f59a68a1d754d88de45d93e10610abd133a9214651355) (k 8 15 0xa11248ca3e84a4f5d0715797e5d8d639956450712255e5097e2245649a3aa85763fd1155812abccf41c84556ba55521c6a3213f2146d11466db030acce4a544519223214fc5c9ca128889ca574d8cb32c285597e4fc9d4b4cc4fc0c24c733a93eaf9081cab25093a19d3f2715590b0ab0abd0322b6c4f8c6418976184795e4bcac834e441a7c4193f2742c1ca73199089593e578ca5292f6d1064f94b2742ee20835094a4b9194fc849d2daaab0a0ea334d1889730c8ac7))) (br 78 (k 7 15 0x1465fb6c9f31c36c5d3fd86146db256339069529e37a564bacd26505214a5394951b18c7f4f89f52c9c49e422ca4a710bf49d3e27cbf6d89313e36d7e52c9e0613f211652538d0c6193e95a2e27caea4d660f645638398ba9f30c931862d12239206754a859a729327e4252c64c2a9a4254d486fa4873a329094864a4aa330b) (k 7 14 0x31a1494ad4a524f6d242b4ac284a2218e737909dac74349e424853f49eda14adb27cc7b09fc5094e498b358c81a4f294852a27d394854b1918e2c90a5a9114246443990c652a0951d4a52d656283195852b50ec65dc86da27288a32b3abaa9a7c5552a5290b2145c49d534cd3e5591e618952454657b6c4652a1ecbf42b1c5b55530d2a6a88538acc9b4d))))
(br 131
(br 141
(br 127 (k 5 7 0x4e49ca965da7c90a32952da669414865aa924294a32bd) (k 7 15 0x5e91743486aa495498a9204952f54a56d5f466d654e8f4516148549469aa4a8fa13f2124525506da9688d2561a5b52d409215042167290c34c8a829cb132d549674957b5913626ca72bc8328d522bd7acd))
(br 153
(br 140 (k 4 10 0x53c5155e5197f635c5392ec9ccec90976cd) (br 146 (k 1 1 0x13b) (br 143 (k 4 6 0x959cca3090a22a098d52bb) (k 6 15 0x959776d14b21579aca5ea7d0c5da72176a6b0a42adb59336570b19db68bd58cbb4ad3985ca414bacaba94a82a6ac666cad532ceda2576da1a7f11))))
(br 144
(k 7 13 0x1664ea8c7fa9f3f1635187f9f86697a5492a59d8d5e8307f136c6ce5464b87f4e55e670db4fcbf30d4f3fc478fe83518b32555e751665f94324d0b5792e1470b47ca79fa7c47d0b9f9635ccb350ca92db834a4399677b0bd6691f0b57cac599524b496d35254a854a17453fd6a28649a7ca91d4a12051a669432dabca1aa923466c2cba27ea92cc40e64bca3219d02cc966431024a91a7907d54dd50abb)
(br 159 (br 156 (br 146 (k 0 0 0x0) (br 140 (k 4 8 0x1524f9b6ff42ccd0b3a3ab73b2b74f) (k 5 15 0x9dab2aea85c16c581444b194a2e3fcb39795f42e570d21761))) (k 5 10 0x28e9b06aa44818fa1aa0a22a917631906499594ed670b22343)) (br 162 (k 5 10 0x149216b6a87614a4b3a8e4fa2e59ac26dc4495d0455c40abcbb8ca221770b9595f97a5339) (br 165 (k 4 7 0x12509f2447fcad5e4450b26d43518cd50d772d) (br 171 (k 5 9 0x159b896251e225b62f2d28e565659ca9aa4cac5655f9cc949da2f19) (k 6 15 0x4e467ade85a724ace627cbd3d96610a5c4b196c346d92a4f952ae966a3c446d93e59a771925b1747d462bcc34bd8cac99a7f851d64cd21a95bfe5abb))))))))
(br 106
(br 89
(br 84 (k 4 7 0x12f395093f88a4f0d0e28685ddb6232d) (k 7 15 0xa325a86aed0321aa69775f17aaa87d4b4bd43502424622da92d04a21f4bd4352d5894d4349b50c9c86a5a5e9294264e710204b1284aa58cbb1ca8c971e48528a9cd34fa584712c57155499cac9f5e89ca532786c641d483285464b8b0cb50d2c5770b))
(br 103 (k 7 12 0xce4f92641cb441926a18ce53e733f2b244441d665a45d9abb0e62a50d49a86256a9d66c60ce95a7ea945cbd6690d2f6271b17b0912d548cd13e419269719abb9587319d1b5eccc515138d9459f92bb18aaa78cd3f90d4a539468cd426322270d266cd2f55303) (br 75 (k 6 10 0x18526d529109150511549412c57b2b1533928e88a7c49e1a49c838b88c8fa46cfd2f8187f4648d4faec54a2e5ea12a7) (br 61 (k 6 13 0x13ebf29cab06f25a7f519264f91b4cc338ea4fa8d7e2df031fc710e51121d0b5594f3f09f0ce4720d464789f5f8a313e7f5587f28d4f5b0fa4b539495196d8ab95a2e06793b6e1a156a12452b4d) (br 166 (k 4 7 0x3e91a8909144b6d174343f91295) (br 173 (k 6 11 0x5fa4c832ac4f952bb29c2be85d251915671b88db11b032f6c24952d88896aa519a0a2421a96a8cbf29d1251) (br 159 (br 40 (k 4 6 0x4faec831365fb6ca721aa3) (k 7 15 0x671fc86a064b552bb12d5da7c16d634a57699a8e18cbd4ce16bf2062acfedb29c88a82106bb2fcab29ede43486a4b6fc695358e8e49e3e99a16891262d8de4f97e2a49f5d94e14653a0496d0492a33110fe7142d12270fe3382053e5f19c6f5d8cd2d4449fd7e27cbf2069b6d87f539463506716a448c67f558db45d0d2f57e538a95d95d4b4a94354643)) (k 4 7 0x10d4667296dc49697a389236124b41))))))))
(br 81
(br 89
(k 6 11 0x914e97a86d5493a7e99a1a96d1c84aec5387d52886cfc554281f13e6d94b712853b39112b99368c858a74b5296734d10e51c93aed4a5ecbc428c647d3640d138c92d4355311)
(br 82 (k 6 10 0x1f49d12546d8e505b7470c72c890d752d54903390fe0c4816da0c102478c8a68595248525584816da7c5487f102a942c4252f9096240df4fa216448d69f26c591128c93695a6863d848926e5abb) (br 75 (k 6 9 0x9b224bb27c445564d98e61a545d88684a7241a142ee428b85323d195494e4950963b344184da3e9fd1e4a4fa5ebd) (br 159 (br 40 (k 5 11 0xc727c9da2426696a4adb204f62ed2658b34b524abd) (br 33 (br 68 (k 3 4 0x1d4a94342ed9a81) (br 94 (k 1 1 0x125) (k 5 15 0x4252d4cd11495b6cd1f52145d0d19a4da328108e5fb1c19c9126db686a74b5))) (k 7 12 0x10a4ece431c9b2fe72a39d42388124cc72f57e4da4425481274bd8c94f10e3ece4ca4da0c2f6325fa7c1d5b68692a11552434cd25502223250d29d1d47d4fa2420c7527e3227d7e2f48130d3624cc327d12272aa5350ba3ac60756d956cd204b59c93e434851f4b53351235))) (k 7 13 0x24b41204712064fd8433519274619ca823349d38dc430ca7a3ec729e321d483329175f92d0916db342e8e234a744091b88c351253cbf1b6892191913a5e994bf1866696a8928d6c498f623e9b27319106485113aa25b606248a22892321a5129d122352d53e27c9b2fd8e23215e7544b6c86588448894e96adb45d0d1365fb1ca34d)))))
(br 136
(br 71
(br 173 (k 4 9 0x1172368ba6e94a4b032c2a7d2d3326697) (br 166 (k 5 9 0x266b68ea66a348da6c9991b8fcd4579b64fd0d19) (br 103 (br 187 (k 4 5 0x96a12c70e6618cf1b26697) (br 194 (k 3 5 0xa907d54b34a525a95) (k 7 15 0x107034ccc70c381a367f24abea5c2252b53d638192e90a6618703484974ccce3c8a927e3684e845cc9ba29862870352c63c6d338990355d4b4cc9761e9e84f2c4e55958e06a2a4284a5a40d2e21a66e863646667bd))) (k 4 6 0x234c309b6398653a944ceeeb3))))
(br 56
(br 89 (k 5 8 0x81a7e63c34b0a3253c96c4ef292935166129d1f49a952b5) (br 103 (k 5 11 0x54c344248329d3e63936465529d152409f46389b2ad0246552cd15654986b5) (br 166 (k 4 9 0x9aa7c454850d1644f98c9709f3d92ec7) (k 6 15 0x27ca1b12afa6aa3b42869398c85faaa4a43555494a33f090d0d3526b0d46451d3b554967e7b11a3a96a42a243f8ce81a662757d2352d4492f5b))))
(br 51
(br 61 (br 102 (k 3 6 0xbf2ad3f18f4d56c97) (br 146 (k 1 1 0x113) (br 58 (k 5 9 0x4d8ba8529432a748d25a3e93a46a4417c6b166654e96a5113a5288ca74851348a41) (br 25 (k 5 8 0xb0a74a52d47d26656d335491b3fe323f97c998cf294b3549338c8af31cff932069998f7d) (k 7 15 0x266a91cc970fb0310ed2ce431ec630e363995f13a42ada52aba4120cdb8195e5b5799991b236c74fc868faaec0d33ea97c53cff95852b1cb39c8b34f8c74a53f56d1f273332fe4c1125f9752a329023e9334296b7d))))) (k 6 13 0x294892cc2cca9245264394a29497469025f0932f9021999e4492f7d09d5999e52912409d489c94cd))
(br 46 (k 7 11 0x95294c736cb30898694ac8adaa912e4fc7959a044b85f0cccd488b23a87f2a5196353e2a44ba7d3f40cc72ce8e3349f1524fd0d536334f29a5292eff28654d66562a535204a3ab659a9b0d29a6694a5ae1446de6727b) (br 41 (k 6 11 0x25e5a8c94a4d2d44b9521d49f5ac347d1b64195e8d0db31cab95922cd07948444c6e1a36d9a3e91a2355285) (br 36 (k 7 13 0x931bc87042691d48d15259a942c8b35d8ea010ea529044a966b10bf4952a2fd526d966166c725caf418668d23e94a4292e839c899906a92cc5e1068d114b22a432a7495224a518e599444e89a66852413a83f9529d13a4494a4d1f53e7b) (br 31 (k 6 11 0x10d1f44fad44895e259063aa3481a7ea6b34598a2a9f3f1548c9e444c6e1a2954d25c75468db668fa85) (br 26 (k 6 12 0xa1a5e3c8aa226370d1527d14a4ba34cd21a96a722347d255224ac912bc96234a51f506254a51f53e16a4d18e5a95f0d1f46615e44ab68d2947d3aa4a2b6a936c57b1d9a7b) (k 8 15 0x11a9719e39a9a3f92e4494b432b69fa132f0cd4cd9eada9a529131b21aaa8639363f95e5f29a6db3425e9e31c977f86666965259584fd52bf36cb317ec7166af0b34e9564a94a66904ea274b325c5b54d6166684a5b4f434868fac2aab392252240c54966c715554966af25d062a4812552d294318553fe3231c8e3f9529d12e7d4f9ec8fa6614f0d2759eada9a31d2e5289b59853cff2c86666a4b2b0794e8fa528af46a0c4d9565995e2cca27512b46555a7a1a615559ca444a94a464a94e8973ea7cf62b)))))))))
(br 141
(br 71
(k 7 15 0x274bd2449f4947518e539565f8ab44d6c17e27a7cab2bc61b1cf74d18e4f96a4494e55a9407d6f2d9196389d3f8758992b1d4592546327c8ba078b0cf1321d2627c4fa4ce64ad5731c4e9fd36296318865e8ce81cac50a45396184cd53bb8a9236c689986671fd56cf)
(br 56
(k 6 14 0x7f29c73152932ad5b53483152890c72f4599589d2f5222a4633a8bd275094f841abcc71fd6f47d3351e7e27d4723e99a8f3f2669fa26ee27d0d40cc71feb62a492af4b5b4831a1a998fa4ea7e9a7b)
(br 51
(k 6 13 0x30c54902a50c6358e649956cf224c58e6898d633d5b4fd4d5590e1128cb3d3e4d93f5349f57850922a92f5864fc9f5f86320d0330d8e7b)
(br 46 (k 6 12 0x508bdb0a42cf20d4d1528929433caf226c6a693a2735b4fc30a954da08c7122bd17a61b089f24467ace66d8d0223254a872b107634e64227c732bd427b) (br 41 (k 6 11 0x56d2951d332eac5a66cf2948917a52a9a27cbf2acc7a487331f1631cbd14a9f246ea9990627cc72f55e7b) (br 36 (k 6 11 0xea9cb3d5b534a514a5ea24534cd184bda08bdb88a918c9f1f4bd2886213e9ccfd4d0b24fb3e4227d427b) (br 31 (k 5 10 0x294bf22453b16cf057a447527d9e27cab2fcc7ad94a20d039f852a7caf31e9a7b) (br 26 (k 6 15 0x2a42b2cf90a72b4a32adc347d334bd5342a51a5ea9aa522466886a9a7f16cc72be5610461144a13a8c74192d1d4951f50d2f53e33d5b535227b) (br 21 (k 5 10 0x30c1cd36cf5345ea9416656488ea4f9399f8c72acbfad89f5289f31e9a7b) (br 66 (k 7 15 0xbf17520cfe30cb630d534cd8e435763349d4347bde8812f4873f0bb31e7f7721b6918e21d3431d3654a9a176bf1525e98e9b194b194f2baf895aa439a6f162a4bdbaa66cf1025ea944a9525e8c248ac289) (k 6 11 0x2f4c727c484912853a3e95b4fe1a5065a4fd9b3917a3e99a309024889d295424253990c945f89d2953e11a929cd4b49d2b4d)))))))))))
(br 146 (br 61 (k 6 11 0x96a6649cea2ccac40e56832569125b4713a57a5b3924e4da0640d3363a7c4fd3327f27566564ad0d3a92249d3f14333a388699a3e99c66cfc90a767285) (br 56 (k 6 11 0x12e44a748117e7d1d4a393eb510359ab667af44343d5347d2f4ce277214a5399f8f22f5134ea1285) (br 51 (k 6 13 0x12e52a04598fe4da446794aa10a3c9d3b9fa7341212ac902425765e4cf4ce569cc84135a091f90accc32fe4e3f8b4d5467cad398189b2cd8e2cc97579212444ea86668f) (br 46 (k 6 11 0x5bd5b47d479392b51e773f256a39e490a74a3c242cd3a57a5a0bf93a752d2be564b533a38794247331d3e8f) (k 7 15 0x16b9f9134e8f2848ac528cf588cf90a83430cd4357695cbc25b594ec939d65624f2b2c91943499a0686cad062252218e86c9d334b68e1669d4b4af9c88c8c6ac93703073599572731d3e8f0cd8494349e5a3c95e4fc5da8e794250a3f12756656a387a2c9763a93f9c893a069cd04958b24193e9cc8433e564d97eb12851e49133968bd336124ac7520cf25784364e9dcfc4be563a976794250a53))))) (k 6 10 0x5854d0e63fa0648aea57d542cd4d99a963fa4e44d2781d1c579274b54b2bd6626aafb3d6981ce4578cf5a6072b))))))))
  · exact (br 131
(br 80
(br 89 (br 93 (k 4 6 0x14585a32a52bc399225794b1d) (k 7 15 0x9ca968aabc1ec8b57ccc4dcacb1a96244872bd2b999536fa1f1321695a1f1d2766d8db4ec24e563da766dd0ce2af895a52869ed3b09d2d495378912e9268b21edb548b5ccd1d44d3b36e32122df25c4ec3d36c30a587a7e4badc578972bd794f50f4963a8988aabcdf43d1d26d9e26d6ed505ab0c872be7a2bcda8e85ba3245b0d3ac1)) (k 7 12 0x13b4ac9da0c8d94a9d95e66d0c5154a668a97fccc41922609525b8cd5da66a324c46842aec8d10f4fd5b9d85356d3b8d9b61a4acacaec8d4652a2bc8795e51c6d5b4ec5192e8795e419ec2e91a4aaed52c31524e62f1309fce54610a4ece454c76363353b122a320c7fa7e90b0d766a88ea56d52a4bb5a843576c344d6edb))
(br 77
(br 89 (k 7 12 0xa9d1c1b1accf52d0b0d337d2a8c8954ad0d4650b57d145a97a879a65d93d4965627f0d4652585c744ad7a2f61621e96a54894650d4dc9cc95773b25e4ad474745ec3c679e8cf37d0f4a8bd296d337cd52566acb64a0db9cb4cdf8cc4c126678791f43d2e16a5292b432a71323e35cedbec3) (k 8 15 0x591f5618997661af45e96edb27c30cd52c4b52ed521074328643c593ec4c8da8c4b946c3186bb5e8bb4f8b76dcf49597a5d93e6d89921e90d0c61c7e9221e51b0c911a6bb27eaa9523a36e7695851e0d7636d8630caf6988daf49536e272509147586579762731b30d1d2ed7a4f8d3908d32dcdf6dc6427e86519532a73b1765bd6466abca1aa6b5d1451a871d24e36334934744ee86bb959532769727e7f96e87a76bb28c499325b9465dc6d8650ca324cbd2dcc36d8c32bcb52eda70d))
(br 74
(k 8 15 0x34caf3fc1ccafd4b0c61b6c8b4953b1464cd2b5c58660a44699434ccd35788da5673194574352511b3b618a330d337faec27eab91b2b54cb0a9290d0ca4a4a5eccd4f61846ad60f6a9234dec32948b9d847aaa2d8e63d91649cacbd89c3c5d9269f2929ea3227a4927a991754d69841204915e94b2a48b26e9284f9bd4b99c2c27ea5c85294b61648515959192566f2834b99d155e42d1950ca9152a59d92b17a48b12ce8ba544b14c9476ad2443da6a1a176114387aa2a2a966f9494ae67551335755152d2d6993385c942aab1d2517999bf198986da770f2449d9b61b69795d0c95a1e4fc7d536aa10a6fd553a20c2229da9ade94c3e7a4ecdf86aa42768324666b893390c6586b3)
(br 71
(k 8 15 0x19e6088bc4cff2bccf30506334af3063a48a8c4ad2121e3a4951933e266095ed310f4e932235195eb0c435254663a5bd5741a561231b1224cb4d8622b8723f1b5bd4b5bb6c9f0632dd7a61953699aa1133e90e57a3ad307d699aaa907d898d352adc5256ec30549a67d8990e57951619c67a42c4acdb6983d4bcc1244a55b9334ad2d85c4cc34ec6fa1f1d92861abcd337c22f132bcc3b585ea2f132be1627b4914b539dccc61c86322970b4ac859a6af4ec6fb0e1ab3)
(br 68 (br 89 (k 7 12 0x5e90b52da660a76af0a9465b62828acdd0d3561695c74354a94de568b9b6a9887d856f355539289790f615f5534dd713569237cd3355338cc4c0e343494b7106a925f492728ec653a4fcaf9b8db4ee1ac3) (k 8 15 0xa90b21535595a1a8fa0c6690e4894a46d5e4ad179dd0c9d88fd25557fccc33cc12be3699a8c9309d868288e248a230d1062ca747d122b8b3443cf641a42b88c288a3552234a1a3e715eb0c7f8458beff1f57a4894a2568e9c48ec8448aeca96683d9774319aa35a8a31f4a55b92646c3fd773f5bd5710a86a5c2edfea361b6c2bd2b45d86459461fe28f394dedf1b37db7130ac91aa93049d295860a595a2d1736e26d3)) (br 134 (br 89 (k 6 12 0x94a6e92adaaca5b0b2ed2b242879b65c42be7f21858af95c7457cec4ac5bcecdb879164ed5e1b7432a5bec3) (br 105 (k 5 10 0x2452106d9c50eb533cbb16a5dabc428c2888fa90946388db2a53a51562c3) (br 109 (k 4 7 0xff1195eb3491232a1aec41adc5d92ec3) (k 7 15 0x4ec4ee86cd28695c74ff087244af8da8c9308d2a49fa6eb71599faee6f5f4938d8d60595499a5ed0d7626f1bb584e6a2b0962489771bad892c6c8da9f0fa98bb46d0f958bb43cacb42b5a444893b81584b12f676c3)))) (br 140 (k 8 15 0x1228eb0d1334c6aaed5d13b6195f530af3fe364e5868e8c15daf489a3a295764e48da34a5619392728e9c57adb0db9cc5c619a630db63fd335dc8450d1d3fd76389269f1764e4bba485eccd21b6a6e5383789145ad7330f7432ec68c5e923773ea6eb6a4a274bd5b4c138c2d5e09ca054124666bd2ec5d96ea59d89cb4d63272df048af4a3b56924e5638bcce262664b95e6fa0c4ea458d5c499a869d9b7396185e93a5153f9dce63ab3) (k 8 14 0x9f1b689986b71768f9fc8ba3e909b6d312d89a3a13a52a6ec35b8a7abd13476162442453a6ac4c4eadaa509d3562652d651d69acc5d888b0cb533cbb5491d30cbb8b8c322cb0a82bb5e8815845aacaa7d05116d88d50d1d36c8354c934f89d2c4889c41171152441083412c5865daa443d8617b136aadc2c56144471a286ddf48b43e264e5418eb4d6636c930916695e8eaecc334c619aa4e4bd2dcd52ed334861652c910699cc4d1d69ace4a7d))))))))
(br 140
(br 137
(br 142
(k 7 13 0x22e95cccaaa9e8b9b634ca12be936f0c79ca4a2a471225aa4e583690a16a96ea1a5e60d8c4e6e2509255ad37c0a8260d74679aa2826ace57a45d5d60b7c94b1637d8e1be6527ac76d57d9cd442dcaeb0672ba8c15468627ac16fd144ced64cd5d92a8628b4f9c850b54a36787b17a6196f3b2768b26dbf03)
(br 158
(k 7 15 0x12f30543445251b78198e1ed4759692a98b4dac55e6e2e295b65783495e9d2946da146d0aaa294abd098d52f44216442d143794ea50d4412247d1789d5c55135488a944dac4db3047a40cc72b656e5eb2d255317a6095645c5c52b6c973916e50d82c4ae26aa8e4ce229292753d9f1466ab7a63ad260ab76f37ccf2be724e62a83)
(br 94
(k 7 12 0x28ec12dc58e66d50b5d56669bb7c2a26094b3349e8f250b2588a99ab953482ca04c10aa71217020b3551968a28ca725c8b2bcfa28cb752ce49ca4a2089db7c42982a3a4b0930e86494814e49d54d45104a22dca4cbc57ce494c94fa4bc448fb398ba444cd2757ccf2bdaa4cd399295f5ba5f2b)
(br 182
(k 7 14 0x8512f99aa26395e93a06c124f111824ab7c548df4452a7d222b094792a94548e23c9024291249d094a9416092b554a2a54852248a9063aa84fad51826a9334554549e5624e9da8b2b3571a18f112dcd53046ac968e5d)
(br 62 (br 190 (br 82 (k 3 7 0x16131cb7494b1104a1) (br 74 (k 4 9 0x58a23335a54549d635c515) (k 6 15 0x5b679434bc7b6996e810c4412129cd845b8baa8b496a8cf30d15424eaa1272a9c448914285088914814ea444e55558c85b2b32b1))) (k 6 10 0x29eb2ccc95d148b911496572711195a173910648c242949db0a8a11e97c94a325e9cadcdf638a3a8c52943251467b28a9cc44df6792b22e57ce5875d)) (br 54 (k 6 14 0x1275445c5114895f330712246548ce481a4e411126918292c24a506510b32a7441284891d522ca89d848d21be93a446f9a5154252a0824aa3c8518e50add4b5d) (br 78 (br 132 (k 4 7 0x18263d1c1cd826fa0ca1a5eb08e2915c563) (k 8 15 0xb1a8e3b5750b171ae971286724cce6b19336f8aaa4b39636a2113111825b962449dca31466fb3e060cf929144795ec337e4e910a3ae2b1aab3349d222d0d3354c130e7233cc331ea230cdf45d2b938519826fb5a912bc7399954a389bc9d333552f959713545922672494a337c92c0d39489a4488a90b5992ca92354cf30c692bc3a1495557482524e234c55986c133cca5558d51d2b4ad1422292964de1bd6e4e59e2c42cce49161859538b7244b1148d2ce511d68b1206fa4448222cb715e81b0d12a5)) (k 5 9 0x88922449119586f226c6a51466f99ea1112c125695))))))))
(k 7 11 0x488919bc46066fa5e8bb0ca78d58ba5e16f3950cd5818db6fc7450c6fa786fa22285116ace62eaf206a9a566d85b9ab2b40d4336e9e34cdb4ae2e12a6da57110e2b6a6e41add862ad5b0af5eb6dbf27))
(br 143
(br 137 (k 8 15 0x50cd54bd112ba5e9944253a5ed8413ac736e128aa1e9b22417a89475be2ad6e51d1d6a91d5565f4925e4bcd54e8fa8e8beb7d2f3569221e41922d6afa7d1829db0a845b8db6f9aa8892752e8e29652ec2df09db6ec2a9b54c2ad3438790f5263b3d2922b25ecd54193a96999514b55b4cc94d24a0b1c94d744d9a76708f19d3693a8753156305b7358795d59d5343c6395d6daa7272a74ba395d59d338ec94aaac6a3a969b8c351cb59a95152ca8d1e4a9e89a9695268725296a1a7adf2eaa1a3a92b561e51e8a1be58a4a6ac3c92a465b0d) (br 142 (k 5 8 0x93ad65eadc6da4f2510f50ae249ea2a4b552f2a2b89b6df) (k 6 15 0x146bb27d2b43c53c19d4238a429bad5aa4d4db2b6b6b4e225b89f43cbb929be44469a232517adf48892aec92c2d1143c9c27e4ba5a9120e8637c9b4d4b74ee1e2770f6d9114be56c3)))
(br 146
(br 137
(br 149
(k 8 14 0x15f59d4f2a6a7a924f6830f2bebb99ea793535660ade1ea3d2c54d6756e6a43d6e698adcd456d8eb734a6ab4d83a7a2e34e17390b5d6c5729ccf698a7b4cc715dadabf0f5ba172d15b5e547a5a6a5867a31ad287250a7b6114f4796ec72b23ea8ed554e822c286d1d5554c3035da3d3d2d31aa3d04a3ab735888cf43caf26aa0d3cb5d4e73270cf09cd2eeec3acf0f53d8e1829d574bd42c53d866097ab734e52444d0a84c12bdab33)
(br 142
(k 6 13 0x1a7395bc50b0260d7443d6f31e9e4da5e9ed4453c894f6a2a095b4f54243d834b18297b7ca8861a869d264a52d4d52f53624541305a657ca759d3b4bd6f0312260942a889cad2c12855144a7b33)
(br 170
(k 7 14 0x86d44a9b0511159939514a55987a1249c87356722832752d0342539dda6c818a59aaa654d035f442551b7a52a993942511becd53a445515bc2c94329ae89d25469d74fa604a9ce529505515e81c53a5ed44b1252a8a84894461b4f2ba54cc0a135d2ba9adf53a5649da726ae4ca9a8e9dddd698686ace57b61)
(br 135
(br 77 (k 6 12 0x5286c9512a2f10c2535ba8b22a0962bd12258b4cc31be3796e638f6699ac589424888f6389d5b96a9310a3d95ecf) (br 158 (k 6 14 0x18e5bd45410c7354b7a5956b11aa639b769163bd1534bea2a0963af2b284935b498e579b6a9b04a116f60e9eafa4ea5aa6a3ddc40d53429092be96cf24ea196f5b) (br 68 (k 5 11 0x2055650d47868bd33ea634cb7a7d4448d84b0d044d6dea9b1abe9aab08c32453a96b043196ea1) (br 59 (k 6 9 0x91292a98d3306c35b06aa1ab7a7ddccf0fa52da460a86b48a51c6c286ea4274b5204e6438651d5222f4b53e94b85) (br 176 (k 4 8 0x34d352dc33cdb3064e4bda6354a55ba6a65) (k 7 15 0x49cd31f549644b74342b34f545799a9b65dcd326a69e4d5b0b11c48135484b049785ca8c8d3d2fbf8c8943595e5395454193822cdb47afe62dbe6aa878556ea667935272a0c9ccaafe93adcd3dd8254a5c2d45812965597a86ac481b075265))))))
(br 156 (br 158 (k 3 5 0x45c576b28bc9d47) (br 77 (k 5 11 0x54c4ed6b50553ad94b94a174f29e60dbe67ddc57a9669d1c348a152ab2264a12152367) (br 68 (k 5 10 0x2bc6aa82691aa33d64b0a1a3690e508ea42a44509f4a5) (br 50 (k 7 15 0xa514a3e96e4297a609b45e94a8714a60a8460942d508ea586d21cd54795b2fb3e23efe23ede204a120c75378a1355be772b2348ea27523cd09497e9e49dbe57eec244552f4a53690e6aea42150e3054234dab61) (k 5 9 0x24448962a0af220c81246c27d122a0ac25913a369c43e93a6099ea1))))) (k 6 13 0x9eb4cae9b69a935888db42d5b64eb2a09352f4db50559c0c9c49e136f5d46390d54cdb93d44a9a129ed2c67abeb796f355124ed0b36e9f33))))))
(br 142 (k 6 10 0x9b4ac9d2926152bc8a448193f2bd75606724fd0f94a92a11b68ba1616f3f57d0b50d2714238a934f81b5351) (br 97 (k 6 15 0x4ec286a9a765787b832f6720a142963434ed0652d3b48c9d2f16e1bc8f2bccf15f7911e67a7f5b93cac9cc5c9389aa9b5953d3f95aa609baca9e5bd456fa19b70f) (k 8 15 0x81e553f4bca354c43cbb33cdf4d840ad44da84b116a589427316850902b51aa5da64852549d2a8b52c49913ebd33c27d7a1635b60da667a6cd21a7394442ed4760d7942e42b0ad288a729b3e93b42c429bebb20685adc1156e558851f51125562d33024aaa238912bd48c9c2f6869b9768b85e921a388fbcc9e5652d2f45d2b24511699474ad3718124559c38d33912723e56a1c852d8592753d3718e9fcad2f45e76af))))
(br 149
(br 134 (br 136 (k 5 9 0x5a932264d52d55e5b8d348c9c2de065e44eade4ec3272b195e69a9634e5a54d4b5553551e4f13) (k 7 15 0x9b2d448a429e962bd2164db1cbb27ea393534cafa6672474c333d0f90cbc12d22d0b3e8be39ce6268e845a74994d891484a795f2773f818a787a4f394bd436181bc7d9cc4d1d6984e52fa7a448b29d7ab72069eaa653d0f45d5e16a9bc853945e4e15eb0ae258ce4a5a0729899592b37114d136fe41a6e53c863ad5)) (k 7 12 0x16b3ed05294e48790f9cadc34caf9c844da6832f2729795ec108b25eb744c44a095d4a4c1454bb9833db082a6673d8895d26b0f5151597a5485893a17612c36b6a88794ed55b93d585454565e6744894b5d0d54ed545b9327d16f3d9ca8420699a548aa5aa5a668928450dd5396a94f57d395b85ece481d14a9c3e5f49))
(br 134
(br 137
(br 135 (k 6 10 0x36c932f4c728ea593b50d8650da653ca75eadca8a92a19532f5279c94b54d279a9515865a4e5438eb7c4e5362ba6fd6d699e91256d69b0cbc28571586729689ea856194962d5) (br 150 (k 5 12 0x37cd516a5e8fa264a920c7d356222f4d5b88836f6a2588eb392c2d48da1c6e25e8bdb192a91) (br 147 (br 72 (k 5 11 0x4cb7c274956fa2247a5e57b0c11e9d61adc104896fa5ebd22ed3) (k 6 15 0x1a7113545790a13b831ed512bd865b98e19c552bdaa2bcdb6987b36cd32597b390fa679aa156cf2dccf470995184795ec331cd38887b58cdb6f96e83)) (br 162 (k 4 7 0x5bd3d9ca8e48cbcc0ae250aa31d) (k 7 15 0xaeca53d4d51d2860c3354bd6f95e2dd8e69d3e5258d172ad039b88896250e04c9ab6690756996e7d1a65ea465e5c45ba85818ece40c733cd3a7a8e5e96b299c9392dcdf8ed4417a53cd32f54794a467217a5098e51d6e4cce4d537e3b4b)))))
(br 133 (k 7 13 0x11d2bd174b434cbd438991334f4891d4852d515274d85da655f3915b266734d09bce5472ee4e2e6938e35116b7116aa1c84678be63a84731124c93f509f63a4853749d174b434ae250c755ed513f8ea6e9a91d94a5a26c9993927474bd27d4f22d22b7) (br 129 (k 7 12 0x4a5354bc2f4a12756e549a62847153ca1d6d3650d3b264a329f2f439231d24238a9e2ba7d1376aa2251ad4639264dd763da650e53c5ea644aad536254bd53d232711d4852f1753225e87ca52127e979371d6f89fa4e6fd6d375b897a4622c3) (br 135 (k 6 10 0x8eb552f13924d325654b296934d56f6f93b127a1d2d6ec309ad2d274ed865d96e49cb76ab6c1bcdb474af6a96ed3) (br 151 (k 4 6 0x9c95d94c9c5a939445438bb4c1228ec9e86c3) (k 7 15 0x26eb6a1a64af20e4f3913e57a2ed516e15e23a41d644aa4c5d6f93f33caf8884eb7c8f5bc9e86c323a16a8bce448ab6df2860ab4fa3b43b6a6e0ce5192e9b21eb65eb54489361cdaab714b15f4327248d6dbe274952d6225bb0c57aee4edb2963e96e888cf286a6c74bb15b51ce419f5b4f977115a8af3552d4462ed3))))))
(br 80
(br 158 (k 6 11 0x2ac20ca56f9321f4a55b88e9067d26daa4e51d61d6c61b0449d299caaaa3953525354ce1e50e3b7707d4265e8ea7315) (br 176 (k 6 11 0x29449d296f8d0b3c859796e6a9590ea650744883aad9dd822450944a7487db4a0943948d58a95d526728b89cd6cb6c565e7d) (k 7 15 0x12f3555d0fa368d54e9dc4e8da9b22433c7d9cae37d0af6ac740aa2f8e6c133d774e9aa274d52951214f1cd826399eada74ee25e5192f2159e9d294d54d92f2066d909aed3c893e8c18ed545ba866aa3a1126d0b48e9124d23a9b254d5109a79f6ab6d)))
(br 74 (k 7 12 0x6fa5e9115b97a668ad1c585be1125eaa72f50d330f0914d915a791216556dbf2712287cbca7ccd3a282949274a6228ad3c48a1e9bb68df354979370f1124da457a3552f37d116148aa5e87a6cfb5509922cc32bd826a9be8892f5154b49d15a392d424af24e99b7cd50df356d26094954cc1ada2b2f15b616a69ad0e1f3d) (br 158 (br 56 (k 6 12 0x1beb8ac24297a6ac3d110d24297b390c32bd3a3497a6aa0c62ea260c743551151d0622cb79c9615c54936e1e43d365c63a7d) (br 50 (k 6 10 0x5295122cd2222b71245f22cfb391aa6fa222a4b744a0c30cd521caf608a214b9ca12a4ac5611ab413ec3c6a912a0aa31d) (br 44 (k 6 15 0xb8e2443b55395845e96e6aa041a48139863154b76190ec1444979aa09b49daa248ce5ba748ea72b5272a540862504a2116a5a2f3958a227d) (k 7 10 0x37d111be889aa8925e88893cbd113ed1c16e67b0a2234c8b2dd8249c9b52cb71524da2cfb3910958ae2a49495c6c22c233e06266932f2a743a095316e67a04b0b546a9442f4d5438b72ad8657b05130f0b72a5179ca8644899a6f6b50e82a89831d)))) (k 6 10 0x1a65e99f2f0715853967a8cb09569b9614dd7ab713a2ea3a368fa5a96e1c49badd7adf2aa8eae238ac2d5))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, true), (74, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 75 = 0 := hmem (75, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, true), (74, false), (80, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 81 = 1 := hmem (81, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, false), (104, true), (135, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, false), (104, true), (135, false), (142, false), (149, false), (79, false), (163, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 80 = 1 := hmem (80, 1) (by decide)
        simp [hcell]
      · have hcell : c 164 = 0 := hmem (164, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, false), (104, true), (135, false), (142, false), (149, false), (79, false), (163, false)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 80 = 1 := hmem (80, 1) (by decide)
        simp [hcell]
      · have hcell : c 164 = 1 := hmem (164, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, false), (104, false), (125, true), (92, true)] hsym ((((((closedAll).2).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, false), (108, true), (107, false), (104, false), (125, false), (95, false), (92, false)] hsym ((((((closedAll).2).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1.main
