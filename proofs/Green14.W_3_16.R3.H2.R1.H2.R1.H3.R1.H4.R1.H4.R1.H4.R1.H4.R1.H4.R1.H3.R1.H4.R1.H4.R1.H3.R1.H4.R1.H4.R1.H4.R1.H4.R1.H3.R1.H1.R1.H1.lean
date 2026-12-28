import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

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
    ClosedState 116 238 (0x800090000040000000000000000000000, 0x415fc760000000000000000000000000000) ∧
    ClosedState 116 238 (0x800090000008000000000000000000000, 0x5fc760000040000000000000000000000) ∧
    ClosedState 116 238 (0x800098000000000000000000000000000, 0x5fc760001048000000000000000000000) ∧
    ClosedState 116 238 (0x800090200000000000000000000000000, 0x5fc769001048000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 136
(br 129
(br 110 (k 6 10 0xab0af25c56cf586689aa9d18224a7a3ca725c9a2a711d58e923549d3c8ab2bc9d4c890a4cab5c8959577d9cb3ca6869126724e5324bd1d48572c5) (br 106 (k 6 11 0xb9284ad3442cd422566bcf49ec7572126d3154af5691d68b3c35e7b331423c879688696055a9d1911c4415e55ab08a2c7572d9) (br 142 (k 7 13 0xb92b44ab042aede2449f324cdb0a8a27ccd9ea9c549a2524c9265394e8cd5a6c252d7b399615553da28d327a7b2735b4ad72254d12b49eae556cf169485454c9729c992c515aa2859e96959373d5c8b7b3254ae662d9) (br 102 (k 6 12 0x252c2cd44f8e33d5145195614ed32bd9ead14e9515a1e4951c4ad9ea6c28d4ea115ad9132645794a4d22667a14248ca4499ab143a98ad1) (br 154 (k 7 13 0xa3e34a695b7928e9d0b95559ec6a62568cfaed9495d6c555472f298d762690ca4ad9569595a142a69af755a54f516925352fb0ccc4a85365256a2c9ca762697a42c524250921948d235d2b2b7521af212e6f24acf21af7554a933d) (k 6 15 0x4adf44de5ead13e272811149ca8b855c43065321264de5c71a365ad115710eb21a584c9ad21075c2a425d4d971b089935d2b3d242273855c4954867b4d))))))
(br 135 (k 6 9 0x12f335253544d51d335529089aa9d1d275a2d30a3315a295c8c3d9361ec9b2acd390892a6a669be959593334c9ca4297cad164bd21474d933552c3) (br 111 (br 153 (k 6 15 0x22647d73791a2a1254a5ab655ae2a3992a6a57492e255a8e95d841d68e489139599325192b1a733d2ba4e9634c4ab958a2accab4f922d51565f986cd14758d394ad668592b56c9532586c5) (k 7 13 0x22725474d55244aa2e4f9255997e2e56f62cf41d67a6299aa8a4b371ab2909b54e26a5cd422e90cf4813458aaa94b2969bc8d0b8e8adc4d1747cab52c89cae6b391a661862c86174513a3445fc74d531616598314d929d1f8ea62b1acd0b0815393ad39589d34d873f)) (br 108 (k 7 13 0xc9929aab32a49e8aea96b330cd344e4b2b18a6ac5c27e7a25664cf4606f2c8a8a4ad735d09f5ca8b4d9295d594b7a6e52d2b5ccf438882bcd563a66895b0d234cd0b2671362c8413759a273d5158a2172122c9f2a55d2b4c54c63b39) (br 96 (k 6 15 0x35e7a9a84e8be3b94f3d0d40c94bacc8b9e9f4cf8eaaa13225d359eaab1d4a89eabb0b47ccf172a79284b9af0b2bca323aab30dba474dd1799ea3a9916685956b916f9eca58b21) (k 7 15 0x4968a6ac2c4b95ea192b2466618a53a2c45cce26ab1ba6894ea312962b0c9e897a26d129b612eaa8a8b492eaaecf66a2a4a13459a19aa2a26c0b4453ace4a0754acc99e9ae28f4b2a55d8e92b35d1dbcae5550d79aa3ad11a233e26a2c964216f54e9247da290b02c2cd5454c5554f468c7672d3))))))
(br 146
(br 144
(br 133 (br 105 (k 5 9 0x11e8fa2cc928a1d52b6a956b31568da54515663e956d73441928f2648d5992a68a9ab9) (k 7 15 0x99bcd1ccdce4599ba5c94eb89926ba5c2e672b8992a30b14697aaf2daa797227cb35592b6accc19e8ba58652f55e51a662fcc54cd2b40825d6651af54da29454cd2b6a8519f54d5cb64b99265195635db31b1a26a8c1344d55397e2e4bf518a7354bf4d8b926d56df18a15e37a8ec529cd19c8a36c992cd)) (br 149 (k 7 12 0x14bb299ea8db4c0cf4bd374699b2668b9624d9a28b34ccc346ccdbb91b2e5411a77d89d1ca8a8a5eafa6ea7a52d333346999a6f9726cd1513a3d4ca8b029e97737c5cb12a4afb815168f4d18659945605a72f) (br 153 (k 6 11 0x2de8dce4d5272699aeb932437cd3335562ccd9334d3a58d3365168dd1c6c9a65acb94dcab619315b637530b946e8f4d1726a956669a72f) (br 137 (k 7 13 0x27b4b21ec58a5ce53db78d35c9aa296a8d04aece5678dd1d4f2deb9aae596962bab299f4b9e8afd2cb6aa30f173a5a373937e8298d4c2e6a29e8d346e8f4d1392e4c962aa29e8dd32539678a399f3958cd44b94b2e54652c9b6f9a717) (br 165 (k 6 12 0x364cf47c629166c99f775b5310d660d174da4d7319ec5a8a98a8c46db2589392554e5c8b168b4ca38c94e59e33e3e3254eb3) (br 141 (k 7 15 0x1aed91a6cf3141aed9314cf59551b697a55e7a6ea8b410b9624d75c6daa2d3413ec54f4d733d7264a73350c54d8c1a6d26514531dc812f5863649333d46699414df52282ab97ac360cd3cf85eb0ca334f1747) (k 4 5 0x14e9b1b258dec9c9aeab19b6b)))))))
(k 7 14 0x6caccc328c9334c28b57a493e55cc34ee2e182a8d24bd2de4597b1348e969f8a324c94c4cc348dbe42cc32ad9a2ccbd0a35eb65a739256699be1a71727c69cacd16789f34461a46cd3058a24d2334cbd858a48db170a330e2e81066d25469f1464faf5b31b18a8f8a348cd36897a5cc9328d3f0f))
(br 148
(br 144
(br 110 (k 7 12 0x69184652c47d1c5408d268a1434a9a5d0ea4fe242acd21c952149a33922628c9347636958d728e1617b2b10a4097b1d27d56c116733d1f8daf622c9b12351ece45a931b204bd6184dd4d5753d478984e936c344e570f) (br 104 (k 7 13 0xb317f14e629636d21662e4549a68a342d0acd10baaaca164292dc5b55d348525e56d2c9771212a69594d0992bbdb437aee85d24a1a1755a691350d373476d554b6a6f77ba9656e6731d0932f437a74b181a1ed51a6272d344d5637c9334e3735) (br 92 (k 7 13 0x14f1836d1434ae06879a62870b1a1a1c6d031832bb68a7db4c56c7222056d25777102a38de71596931d16663cc951e3b4d20636672d886fddc6f60a9a48c819be60d9c7562cf420655a373924681c3cd7326da21e64db722574176ba4d2da538f67d2757dbc8c19ecd48ea6aa68d727c859d46997e7ad5) (br 164 (k 5 11 0x3247520632438a16d72cc5d2fd2a0529560c74d506a6a8bacd) (br 98 (br 56 (k 5 10 0x205232dc61967352066caab4d0b3cac7527d17819b26fcf42dd8685947226b7559671d) (br 188 (k 6 12 0x1396c5752ea5d0ab3eb0446d83ad0ab46d829d05d0de4d96339818392c47960cf49e86a2eb12cd060b129a936da5b76a66a7ac89033350b53d142450a44ca79ca6f1d) (k 7 15 0x89d353957430e99e65a1505c1a68e08db9960672477136d29aa2abb85185b2ada23479e090337cba1aa9b3d0a1d3541624814e4c18eaba5357511ba6ce66a247754d49cb6261d356069a5926b5f5067a304a6b629c96575aa9032066f9833dc2ea413a4689a91133819be79a683ccf5554d54d246ea2442d1b48d122cd2068dc750b91))) (k 7 11 0x506369fb64df3048595695a4681a9c6f97e5fd65609926c8b2b30be89b5c40cbf149825bce227a60b5c60a9cbf9a8d32f4c943c4da169eb5cc10e260accbf8e8c35542cb22a714e8523644cd342d4fb16259a95))))))
(br 135
(k 6 11 0x54c6cbd14666b44d3056a9ab0aa69259c8b63c5591666d24d35eda3130a3e0d5651ef6c58cd60eb6ab89b2ae7e60444e8ed9afa64e6c57626c18a72dd46979f4a93567703)
(br 129
(br 73 (k 7 14 0x5b4812a4d15249b284b32e445eba58555b495b4feeaa2975604a2da7222ccab27f75c1a545852a791425c8f226d2a174952c895368ab1656140945a4cf416f1b2ae8eab8baaae60c6c55ce6868b96960557157a396f5d95c4c18657d1d434feb623c95284b98d956a3) (br 98 (k 6 13 0x14514e5cd74a2eb4d129a489475353fb4b62cc982c0a8a951792f35d3468e9da8615b409a27d50d179cc4c5e5c16a591584b222913409a2554d15852acd1452549be0b5b3d) (br 103 (k 7 15 0x4ec8512a3ca7a66a268ba36959ec3e95289adea1a36ab0b395a3687166458d12cca72e49f19a275582c90aab4ed1a2e48d0e587470a928ccd9d8b3aff3b5bd63898a72ccd3a1a5613a2e1873b46d5b22c1f67627a39bc46d1650d5b22d131171b22666cacf6514ad913959bc9611f9ba3e3c2b4d129d464ad66c9) (br 108 (k 6 9 0x53a927d0fad719a699aa27ca32368e28cd32cd923349b5bab45f692c895daaa62a10a327e8e4bd3d52502b9) (br 63 (k 5 8 0xd337cbd354c9344b91566997a1bd9a5b859648faa7) (k 8 15 0xc92dc5252a5093d2bb495688d2ada25cd1ca3ab6558bc5195697a26204ab2dda65e8b766856a2cab60854ced5b0f24e95e9b136d327695acd92a70df27e26978ad344a12e50e3c8df0eeb49432f4f4cd5390c35d2a5554268972142cd3049119ac95395c4f4a356869983494a8ab689722763da8c9b34c4096eab539843468ebe8d52e87d254a127361408d16488150d6f45c7d539ac28b49569a25c8d32dcbd344cd1ed4e75))))))
(br 141 (br 104 (k 3 6 0x14689b4d672fccd) (k 6 15 0xa32ac5c92a575516944dd140d28a508fa493554d586926eaa4ae956619b2669be69cac45849a1c95334c961854b64cd5193d5d4cd69c5c509babd)) (k 5 13 0x13d2f46890b8b832545519a649c2cab2ccc316669cac66cee7edf)))))
(br 152
(br 142 (br 143 (k 3 6 0x1a695a9691b7d0f) (br 133 (k 7 13 0x4fc8bae48b97a558731ecd534c932ae7edf0c5a5a7e172754f5464585ca8c936f84f8da25d6654ae5b22977d545a6668d91a6b91be699f4d16a9476d5795953d204933155721246345461a323458df498935591735da71b) (br 108 (k 7 14 0x5acd350c5497a40d39599a74b09b90a1e9f89b62e06126b327ea9a5a764ee2e4fe564fae45346d8191718a6bc8456d2513458a4a26ad136d7284678a34990391ae552172a34f838a26bf5ec6c1732344c4cb4e421729b34e3687b5415e69c849f4da969d9178d8d352e7f37) (k 8 15 0x8d9493aa73a11491d4cd2eab0ce743472969c9034e50fa38b93aa378d11640d0f14f2114f3931695a4e8f792729fa4295855c0d2113e2423561d6d4a9171b43d9f652429fa722acd512a4597e6b94268c6c27c8b29e4268c3c59ace8bce59f5105caa579152e0ae29ada6065a5822e4b36f99aa88d718269ae64252d1b45e722565599a69c8454921121b4b057303296cdce54f3d08b4e62659848cb74c8929cc6d9a11b89a4d230c94ab0c4ad37908d29facdbe2e4c92d2486f264913485729cac365155b4b4a2e6429ccf426b615f4abdbed29ca434781827c7755917214fd233449c973032428189e45b0e1ec5)))) (br 154 (k 5 8 0x10f32464d955127aa699acf2a23c8b254ac42e67aa694d51d3d6499ac52371f) (k 7 15 0x11b6c992951b2712168ba46d0b1240d39364b904d4c8b45da69393690bae8b9172aaacb535145c9b2649af235348dc5d0b9eb1433c9561a668f88144e1629b532ad375149c9b271539896e53d116d9099a2de5691455353339628a6965a2cd19aa68b36c8d2b488d4c85993ed926d995a54d4f4a6a1e693e88da268b24c9b8d933ce2b327d7e6b89f075a393e8b9af3d43d5d5357243da2d5)))
(br 154
(br 144 (br 92 (k 6 11 0x40c71304c953449a363d9573318287a066989f43d563d936a71864d86b97c754f60640d1b13eab60855d1e1ec520640c81accd3a583b154d75594d8db3c55936b58c326cd38da671f) (br 100 (k 4 8 0x54d3746d0a9cb1429cb36098b3d14669966d1) (k 7 15 0x16d8793a488718eb146197a26ce26a8c360b7428d23879a6d10cf1aa3aa9cbf35e7a19f03335ba35da24749d62da4b6ad23e92aaa865204dd9e8d4ac5510cb3da68dd4f5aa42aa4226a2a37796a5bac294e54d1b2376d99aca236dd678dd8f86eccd6547eaa4cd232ba51d336e933596ab5351444d7f4fecaa1a8e998dd8fc6d8b39))) (br 143 (k 2 3 0xc334d2b) (br 158 (k 6 14 0x2c23498b692c2b95e46793a66d24bc96d297a137c6fe1ed21bf694eb6217250a74b76c575d28c15d4bfc686f9a650a76a266881da579324cd62c6d3f) (k 7 15 0x5a446d9e87a8b49147a4ac33920687a7e5150f1695255d2fcfb1b59d9f7913930475a4ada19eb9346f38d292207479ca7e4e5555261e526362e4a13471a28a2ae1ecf46ef29d0dd9cad2a49495a419aada4ac2509ba68ce59f6519aa5a8a296c694b274b99ca8abac0c4ab4ccd59d9f5b067c4cc334e1e66a7e125798dd44273136f99a17313334953461e56d794bc97d8606c5))))
(br 156
(br 142
(br 110
(k 5 14 0x51d3d59636594aea28e65c9570343c81a2e22c9f90b1423c732e4ab81a1e66a9d1f)
(br 176 (k 6 11 0x55b1eaeb44a15242cd175c93a0df28a744e8d41d60687d95a2cf0d167d445c97e59a2e2f53a19e6f9825ec0d1753cf51f035f052f6655d81903335a2c5) (br 158 (br 129 (k 6 11 0xa1a5af749484daa934504b0b69348d47247a7a58a731536b90a730ccf316faab56c5c94256c571ac8b9fdae2c6adab471284b9678a1c858b1b) (br 144 (k 6 15 0x2749b35d0b2acbf296b197e61a47371436bc6c34d4e34cc34999e4e9b22164e926c133cd31ed1b30c9b3a9232faceb92369ba8ac5) (k 6 12 0x2871b1132b6a5c6c9bcfdb2668471f51f4fdbe48d1f33ecea91a61a691d2caba4a16b323650a8abd165334365729ba8ad3a5a863161652d455456750e3717))) (br 164 (k 7 14 0x13b31e6485f99a90c6d37a394b516decf066a971b5bd9f5b035e3650956a927c8b2ccd167d441021ed26b93284da36b91423507b37d7265ce94b4eeda29627e36b7a6eb93e88192669aa46d22c9dc5c9f28a9bacd5ad90b368d4f172a36c9a228d1b23668a1da65bc546874b6f856972d9344df5f8d322cdf5bd372ae260c14fefa2fad9d493ab91a27522e430b2966f956b39869799a69a1f1f) (br 104 (k 5 11 0x13f4842ad4556e06909038d91b2e4ab87b3c498355350355966c51be8da6e66c2d1f) (br 98 (k 5 11 0x932ac61a968595642cab4f8ee45c8437e42b314b8d979bea8aadc0c8da0717) (k 7 15 0x45cb323653957030d36c94e8588d936a5b649d42ccf90885a8c9b2ad134f92f4856642c8124cc34ed1b3262e1138da8ad981ae45ca6e33e3611b6c95667de50b908adae42e636a2b66065ee7427606a1)))))))
(br 110 (k 6 13 0xaaccd4513e8bcf4c51454de4653ea6afa9a2e2c4de54f08bb1a9f5d2e69ba9f455368e2ad2b99c0c6789b9ea665398acd145a3c3d1f) (br 102 (k 5 8 0x11f42c55a9c4da16558c3a28ab0e26d1de9ac51b253d2455aa68d98a48e8ad1) (k 6 15 0xd723e53a4685de47126e127414bcb748eda4dd6dae94528a58e6f475c491d4d6557c9ba37171be8dc2e7aa6b142adae5994f492bab68752a6b7ea5679ea9ab9166d1))))
(br 144
(br 110
(br 102 (k 5 7 0x4f4814dcaaa3a51d3347d3da6d248e84dac53d5469aa9) (k 7 15 0x2ba9e8c334da45384f5f94623d5625d5d27587491462568155986b905568297b3ef2554ea4e845d356213e45ed2b124c590b260d24679ae5eaa449986b91729d292549725ea9e7a35d2b2924e953552566acf46a93b4d9991d5154d2e58b031624ad9e62a3f0f))
(br 106
(br 104 (k 4 7 0x2ad132668facc0eb1d6793a58c0d0f) (br 170 (k 4 7 0x2accd40c9b166d92fcd7) (br 164 (k 6 11 0x459025927c3aacc9b10347cdf5996e4d9a45993ebf35c51ca3a168fcae7a6b825d665f9a64db643e92ea713e49b3e3a5969ab9) (br 92 (k 6 15 0x10b2cac2d746cabab4a8a4ad1ba8865678d3675455a6171d0ee549be8d93681851da6ae9b2b31dcdf2a5039588f9b237d1d3f3384bacca920423d9e4dc0e3a44c8faad034f9af3d) (k 4 6 0x6ca6eb31664fa9c53da4d7)))))
(br 102
(k 6 10 0x10b29a42a9d1d236558d95e56912b89389333d16923eb2d269a8eb44c8a7a4754d4f4e24753dbc84c92e4ab0d0b13d4ca9a28a6db2b48a6a6c48d37ccb728ea7a4bd1dbca64b2c5)
(br 94
(br 104 (k 0 0 0x0) (br 158 (br 56 (k 3 3 0x29c9b1bebf) (br 95 (k 1 1 0x14d) (br 83 (k 2 2 0x1bec9) (k 5 15 0xb14dc1823db5c6727c296ca9264a3e3fa1658a54255ae9b)))) (k 0 0 0x0)))
(br 142
(br 104 (k 5 12 0xbca839d5d475292711929d534879a7652eaa6d44558ea29ab92ad1b69c2cc5) (br 98 (k 6 13 0x256899138d9575142d654dc37d03305722076f4e9561416c932c4db569312c8ad3658da6e29d372e68b3d1868593e558df2bd6645a1e28b3d81de46ca8a55a6ed4899bcad22c99355) (br 74 (k 6 10 0x4dd9f65544608c30b1923ca74a893b6d1a6649824e8c13254e4d91b515772ac9d42dae264df5fcf434cc9498ae25ea4d459e308932361bd86cf9e93ab9) (br 170 (k 2 3 0x6495337) (br 164 (br 92 (br 166 (k 0 0 0x0) (k 6 15 0x8db64a742c598ea0f49f174451b48d03ada8fa75105b21f54e6788f0c4351f53ac107f1d49d29ecaa399e2d3679e9c42cc9f678c134e1699)) (k 4 8 0x4dd6652d7742dae5fb045997e1c8d2712374d)) (k 8 15 0x5d4990ab46e8297a6f9d042d05b267a16b8aca34ea2652f240eea37d03366fab482fe6c2f25d673896742c9d4c86d55f696fa236e2baea435c97b2aeb69608bab92b4aa49f17e9b3d216b28b91465b93645956a71ac7f1d45397e3654d5ca4c609926b9729d17d699be8dc2e7a7d0c1208b2bc82a48127e368188595b644adb2a709f8d956cf09fa0a56b2a7aa6c2d721b2b48b894fd0a9ba95e5695ccf467d04e36d))))))
(br 166 (k 4 7 0xe2c893ad90be87ae4d10bea891b6ca073d) (k 7 15 0x99624d907a5c8f248a745e589b69b442ef22165d274c16c9a2595735d09959b52b49724ad5603d2349d4cd1da95a4a39aeb945e061664ad1c9f6f92b35c6193659d1c6f9af2345db21be85974b364cf4282d99eadad4b32b499355)))))))
(br 135 (k 6 12 0x18b3b50427676a09b34909d59571192c5366072f2262baa2a760669a8219e4ea8c7b34e4662b44bd4fd1f) (br 129 (br 160 (k 6 12 0xa5b3c33d454eaf32b4eca486793ab95e6ea34acf356d33d15aaa89e946ad1969289966237135094ea291321ca348c60ad2bacf572d9) (br 164 (k 7 15 0xd7264950c3452c2b7945334dd2e4b4b067aa72ca4988994666d756355e8ea1a8a19b3b52d455e646b786ab351b16d13f4a2e6cab0da4bea47459ea5ecf16927daa4e9ae2ded7508a15389eb54665aa6513d6aa3c9f9a745296b4a5ea2a869fdbc6aa8accc6d5a102a3ad6a2cf5232272b31a4dcbd72d9) (k 7 14 0xeb4756d652569319e3e9924c897b3d729d050d1d8d596960fb475e55b9da86c88adacb3bc196f56e46265435bd9a2baa29a3475965ec51a6609722e46b93ea9165716782cb3d26156a2da5716293b3d))) (br 141 (br 176 (k 5 11 0xdf2f415264cac9f45d726b9ba68b3c61982669a2c5) (k 7 15 0x27a9da7c1b29b2ac8b95d04959ba95256366da6eaa55d1b20815c9b525d672752b519e98a6ec5cbd3441a72b1dc8b27d173459e37cd38582354356a964d8752c84dab4ca509693eaa434e96d1b1b171262b4cd1c5469f2f5b349)) (k 5 9 0x952fea2b3149a1946559270b2a2a3a5685b4c256b96c98ac32569da6f41)))))))))))
  · exact (br 133
(br 111
(br 138 (br 98 (k 6 11 0x12b5cc9f1ac58cb22593e731164851d275a28692a4fa4c95a1a8b92b19c913249f13e23a99171995b2195364d269b) (k 7 15 0x95a2d0d2f444a7a2257a4863258d1b1473f4ae1abf12620d3324ca35fa542aca72359a5893a106bf6a99267a6ca127c4493a679622a65127ed184647aa6ad9076f2fc35ab71751854d1799b34a32c521698c89b5572449fc849da8d16242a52549d2c526d1)) (br 144 (br 98 (k 7 11 0x4ac730d655e5723145409a20eb474752a4f9730ec6b27d165cd8b27c6b68d3392a4c46d4b1164f8d92e68a1e52b5330e4592a8ce8cc64ac9f0cc27cc9dd86753398a9a049527d2623a92a049f257069b) (br 92 (k 4 6 0x12528e4fa548512551956bd0d38e956d5) (k 7 15 0x494a30bd86a9c8697a6b14f191a65f9c452956498a92f48553a0c5e90a6694a8904194655912bd5f9926998252849afdaa8f0c6399a65192648841a2c8ea4ca35f93e950a7669b258849afd836a99e64a6c46d7a668a586a3a11d98a529fa2c58a4daad1))) (k 7 13 0xbd3554919a6ac5cd109ed0d3b8ba926886b0cd94a5743554568a36ccc449b167e334689d4a4abb451264db16731d13b56e2ea4aa668a6695c9427e7ea595268a8a9cc4422cd3918d92964fd166228f455064a33551514668a36c941a2cc4334ea3350a6a98b29156358f6399a645cae7f0d)))
(br 108
(br 138 (k 7 14 0x95a722ca3a8b1ec5bd16834cc47a8c6aa4c4ac9f4c9822048f5e94d324bd52919475aab314629566a10c134d2a2048f5e91b52b5c27ea62566624abf8e24a9849b97e4a9146f1224aa2d6621b255053b23a6b93e8b399251bc8b4d86a9bc468ba6a9824aa2d26c5) (br 153 (k 4 7 0x12524b192aa534bd2e4d59299b21) (br 156 (br 136 (k 0 0 0x0) (k 5 15 0x48409b28d0252c857a56c94cd535290a34a5664f9525eaeaaea7e4693a6299a316431d)) (k 7 12 0x283491374fc39cee2f0d19a1ae791ae62e449da8e9bdf4a13261b254a51909545895a2c22d2b5d2e517265aa116c58e89fa5233d174f2661a3554734d171931b1475ea1a4fb1a28cd3436ab4517f5557b412bb2b9289945d253159b21))))
(br 96
(br 141 (k 5 9 0x11622b1462b345699a45d8b1d0c533643250d5336431918a6b9531527aa591d56956bd) (br 102 (k 5 11 0xa7242243192fcca0d519642a7389124aa2cab09511a8c95694c851745b14ad) (br 138 (k 7 15 0x1192349518a4794a6aa4c3167a46d4c4327a35d1a45ca96accc2566ba2e7a4aa3a4f9ac3567a8e98a6b8fe731163591eb79ae53a0c07aaca32959ea3a0dc914687131519475aab309546529599aabd08cacc8f4a91a5f94aa313e5497aab) (k 6 10 0x14f5d2341cd2923d173d2ac5396d5753d62c944968e9592252e7a236bad527a989172528b2ad8b1d071254896b84a9128b29d6651956bd))))
(br 138 (br 72 (k 0 0 0x0) (br 105 (k 7 15 0xa3a3a47a5421c8928c8f52932548834aca94a9aa1aa615e9194eacc28c7f538b3324cd4ca84a693a8689519c4494253a647b14e41a8d9a4789d28c98a5495a3d7a17aa31e45ec859227566d121a63d2b24b175e921648671ed66d7) (k 6 11 0x8b2fc2f48d5fa8c274a968a0c418d151a241acbf4354641a545187b20c672728e906a368a844954641a6c4a97a4183190d41a3ad514a730e6999ed1651a9c4e4b23d8ab8e93e33936c5))) (br 141 (k 6 10 0xbd0c9869aab92845e952ad21a8eb4492a62264c94c61a8c84ac652924298c9490a4b0d24b1d68845912a34cc8315a64984519d57e0c6918e68b28699aad8acd) (br 144 (br 102 (k 7 15 0x6348d3320c86a52a324aab1065181650635c644694a651cc894a45894b0d4580a5ab0d514995483ab4c7323a86a6485076328e642a2ca34aa9c4e89555a525561a8e9394c50d92b442328517471459434cd56c5) (k 6 12 0x4aaba539a30d21a8d1a253a94a291e55a1b2506730b36474954962e435a245d7254af4548a58614b8f25493ab34a91e5897a20d1d4ad72d5)) (k 4 6 0x5153d534bd19a6a92a9597b25)))))))
(br 105
(br 138 (br 89 (br 149 (k 6 9 0xc39bcd137ca5aa7ab1be3564a68d1c4ca4acf1524e9252da42434d56ca9c9ba524697a285aa4e836494b733) (k 6 15 0x26f332f49d3544e9ab031022966e0fc4b39a1a468815e8aca8c994e9aa3546710ea31591f4b13a46912478ec9996c13a6a9ad3333e964de067b0ce2744333e9651cd7324cfc58d5b5ac61ae069b)) (br 107 (k 7 13 0x2550d0652128f204ab4aa1a254a94750d42adc9490a5494623ca15ba748d0d94a91a4b9364ae1a948549365d5853921471409330e23db45174e884a5525559093451ebd08f2a57a5090a23d4a106d11bd3345d3ac9) (k 8 15 0xec9d129668ea11e949464cb361e8e8755892b56c5b61a540d6a195a964d8a1618712749964a0410b0d2848916e56b5a964daa44794b4ae1a8d96e4356228c23e9651841a6e8ea8e36c91c450ac53a1cc8f2043f87fa294687a750d4288f264a308f194ea1b5062ae1e20e9a8eadc35a622aa6720e9a37d3ab14a89aa6619d1da58a399ca9c5e5613a512728edbeb66b2068e89923e56a58ec8191da5828a2e712dc679592cadac619ca99596c99b1623c89a59ec17d255094a4e962ab0752c68a51a671b668890be35a749713a46d4a46c7b51a0c4acab43ece2b729466aa2ae62950676156fa986b27489b49855bc3e51a3d7ad1))) (br 142 (k 8 13 0xad172d509b81956ad86ac84cd45cdf958a3484cd8d9034e45061a4a91eb92824cb5ca10a8d153981a4250ace7a9d20690a1e918c912d51a5ab656cb6334c94d84f68a1b8fe48c0c4a9aabcacaa8c865656c4f493818d590cae52a7066c0d5a2b52b418ad549214c49d0763590687ab52a20654ab54212b174ad36256a5c850943d035384ed2c84a6c546432b59b3c21eb92cdaa46892ae46b23c9b24a95acd7a17a6b2cca92729fa1e95cbc5ea8d5ad9) (br 134 (k 8 15 0x1451fd3b0333430cb92dd5a649af1b066cac9b32483539af214245c8529ab2b49435c918d937231ae5ccd48dc5ea2b1091aeaa22ba9d1265396297aa4cd878a8cac544d5958f64d957039f8431aca724dbe37c4e97a668c34a9ab2b0d63f9266a9ecab90868a86abd54d743c6b9669b21e499ecab84ca4486564ad4f81925879920cd95b0d251174959a4289526d4154c6c66b7c9e9679599a3f9063d8d697c0c9195b4d9523d8cd4f63681c255a334a92572137c2a53709257035392b26d0959b3c4acc953a4a61864cbd254dc59c8c4bd5a6bd6c7b45c97a869ea6e90a2f4b84a7e12a40d74732a61e1226b9931753456a7b0930e36d9) (br 102 (k 7 14 0x4d4a184a0631a5654b3c954942370367a668bc642848f5482266a9545e329d2560b29489eb549923cea4a61f2126a56a1ead839a6537194a92154a9c8da5622e2b66aaac6446cab8cca42848351c8fa294a9ac453a2964c9ad2b1194853b33257295393724aa6c6cab0abaaafa28ad3210a1943474a63655c6562d1) (k 8 15 0x14b398b63da5647acc4a48923d668ba56ad16229d5ad12124aa4a8c84a9224ec8509212a95396226a9ec844ad0f90a548540c499b229c7520d0f90aa5724cd030236aa9e9d46720d2a1d4a75cc84554a790c946ca7e9089d365371903a91e9556a5253c2566d526a4d4f24f4ad43e124895242a4a8c84a994492ac851c44a946d11310d44735e4242ae5621ab2124a8cae430a6c4948f90b5cad0492248f929364956612230ab5ab096c9474bcb14e43fc844792b5987b23daf3d3553abd)))))
(br 129
(br 85
(br 92 (k 5 13 0x9912186a7a8c846c84a92c5be48532d509967c74dd1aa4ab4444b044356254af4c5) (br 98 (k 7 12 0x9f4ac9cc450f27287c64338f611d43d029d2244850a8ea1e953591d1648d254892381ae8eaaa566712b1d2da4ac3d1ec32528e8448f29d336da485392425f336fe2528ca74b1294a126844c55214648cc3d1d4a83d5c459555399bb444996f24c908fe3b0fe3d8e82c9c4acad29cb7495959212561e5645f3553e1ba7f2551e8b) (br 77 (k 2 2 0x264d5) (br 80 (k 6 11 0x33c46d9f0919e8b132848d7333543588ec3224255869d2c40833f8d6cd8a915254d59496e1aa835244eb74a5116956791220d493549537562d1) (br 104 (br 71 (k 5 8 0x16d4dcdd3f92b1524c8697a6e85d4192a87a72b1) (k 7 15 0x8e275063756d30cd71508aa1a6aa0d3b2914a0ba86a748124433418f211541a7499295460d5a3ab252a44792049935b3c274a50a51e49d90a0d9e9311595a728782eb54425aa329ba8a8451761a9d0369650d6aa2c59d318aa8d06b112146488c759e948471326b8aa6223acf4988343d629513a8694a336b7c557a4ac4859e916e8dd2f63a89)) (k 6 12 0x2c4d5334bd22a4e9621163da451d618428f7155ea24254c25299a254cd58884985aa1b97a608cf1394ed2b12b1946eceb1435168309922c834e56218315449268f))))))
(br 77
(br 98 (k 8 12 0x48921244f6569ac339aa1b0f24ea4c6aab2b792a0ec6edbc3591e21ade3fd6490b56ba8b27a4a99a1e49bce4c98aa6233515948cd4e6322463a4dd4b1924a9ba9b9ac9b92a5cdbc11aea459fca5a4e43171024692612164a2a793349d2f448592813d93d3355aa7095334b1a28792753946419e569c93f15368952a64de568ad1c648d7830d76f10c9b92a9307564a9e4246429e3a88d2c9b94f2114e952c522df) (k 7 15 0x58921465170a921509869aa0968b4251f1521a5ca9dbabd2dcdf14f8a93a1124e92a7137c8522a7b23486a6e9953942204b729d5acd094a2b096a942569164c84ae43151ac952324aa74379198ba12b15e89559b5c19a65043e1a90aa59a6e9d5515383aca4812f53a3752642854a32bd21a9d1222453a5493e5eb74a1146d72ce2ac9))
(br 69
(br 83 (k 7 15 0x8a92186ab2109214ea56a3d0d6eaf4b31214753906f154cc284f67f2ca1e24cea1948f1c52256b144747520e1a43c752458a2154a2430d1cc916eb3c528bd4a98a5688f8e9ba328ad9484939b044195a51a420ea4195b45485333283fa42659488328cad479471e52b475690f53320ce6cd) (br 88 (k 7 12 0x4848f45423cd58aaf4cd1216a99a52c3413e7123c48a562a4683c8ea4f9c48f2548d90a32c509562a7284a846a84192a62b56425e4c52863610648a7287c851e0c148a7287a3c879cc41a1e4fb56322373548d2b4861add) (br 98 (br 110 (k 6 11 0x1ccd523c9591e4f6f2b49129cc84a7af2908922c9129cc744e6c6a69474e5332731b90c6447c4466a430d) (br 74 (k 5 9 0x1191261dc34499ae8ea1e3a9cc90a1a88ab2484c12c8d28cb543c8fe8f) (br 173 (k 5 6 0x1154648ea224561b4b1454ce2a60cf4a2ad23fa66cd) (br 182 (k 7 15 0x7a46da48bca53956411a715662a8e9e53d117bca529cab2b491daa87146c8456b342362e499aa0532e2459e514491ccd54a52199891b785c236428a86b4843322a86a3a79488d56099a29266908863596e4f445d1a449e5264794a568ec234913c8d25157d5867228a9ac84cd9483cc5545484cd86894c863a4d) (k 6 14 0x1154f479252868d6911224f8b294c84c133425c9ca84d62e89ea3a94b550d07c48994733c82ed641b1fc246b26b0fe244d6d524cbe08d38a4ca52b4764c5594e52925f1d464234e321268ac97d9b7f))))) (k 8 15 0x8ca55825bb541469aa7aad345862b58226aad2846b9be59af44a8ca42a6ac134456942cd44ca468886b75120ea41886dd088b74ea6b47823e8ed1075689ad334a85ea3c47a1a32902d1048b457a66b54fe49899a94710764084a9fc6b478eabd3542952a51b449311249b05ae19ad1354d75088d294d524d67151ba1ac735551b1530d14990885549228a89128d15528d545582d74a8a54251d23686952dd448a303590f15445aa86b754212a528b2509b4254a16ad350d0952a4a16aa1b1d2f21ac83b3aaa50a1add688a13443c92b4aa2a54942d51aa86a9566cf))))
(br 141
(br 97 (k 6 12 0x59c3362ad14c46ea5451d3958848c54adac5ba49a3c454cf2c5baa11394768a11f2b1d5314e529324da51d3762c47a6f2b9088f1ec9333d22c5252a392628ccd12a668f65f6798aad) (br 65 (br 138 (k 6 11 0xc13341ed3a4496e4ed2b1468f2570d4c562277671ad314a99ad1051ac4cd68a849493da09414e53168a2eb18d150676d7) (k 6 15 0x56a8a9a9aa66927290bd86939335311955d4d5a38fe355270d2468ca636f2569cd6d2968ad62f46ba529cb44c1334a184a2eb1)) (br 61 (k 5 9 0x4a53d0d6299a28bb149498ab92b48f1a26b9295686b50972a3) (k 8 15 0xde4aa124c9a2cf4a4225a31512a5c94c9a9a25c92a568ec12c8e118ad1d8b13189e299152c4d12e4ced70d71fe122c481295a28ba3c21b415ad176784717c11e8698a55a237512354dd19e9ec349945d7210e51a3284b3d2956868ac4ad2dcb94791d26f2125447a1ab128a0ed8b90922df2424863b1762a4c225a24a91e375426b886b3c9d5682c5ba6a93ad130422b2b679824fa548f1829e93aad22a94a3a193214351512b1d6f871254dd2991d8bb15266b12a5099a0d71533cb16e97208e44b444749f679829523c8bae52651d294741c537254d647b7d8a73))))
(br 149
(br 89 (k 7 12 0x4c9531527aaca929aa529d09d304938e89d868d130c991ee2a6d1378aa72608dc2862a52c872552f8688f8ea44252912a61a4908367a2a6296721c6b2185120c2e354b2083b3a86a3a6e6b28e6792cde29ccf14f15a5947bbc849094b64ca1127671ee2b33) (br 97 (k 8 13 0x5399e62abacd18b3d12a4ce6eb0b748786299e589b50f66853926992768a2c522334b12244994e95284d154c3416266c3c918693719a4d122a762886c3d3324447b152a2544a50d8786e99922a750888b3454cbda2514429329d1949ac35bb15169505494a453942a915223149cd952499268a2b515374da23d231d08d3261a335a24351e29d124c4d15050d4a8388472968d3711a64c358a4dd4522a64c35bb21) (br 61 (k 6 10 0x1334543262a99a7aa70354550d4e91246b3c8acdc53a3c8aa528e88aa529998a3b23c62cde422de7a93) (br 57 (k 6 10 0x58a2a3fb446e9bcdf1ba5cccc40a46a70c52c5a2538c24cc5bb446f11168b1487992a71d862a2a4870e94b446f0c9908dda2a1ea71584c68e88a3a8a9875152351e52d14cc9693) (br 53 (k 6 9 0x13ad12b4a529c5895a539828f4dc6795a64890b44a76298237494c54516ce9fa870dc58c547853b166e93) (br 49 (k 7 14 0x13a3f91d305153359e6e95a2b49d5391a3b162538fe8f0a6538908f243962d11674fe22c7a8e4565251e433314586a1e5754790d0476434c59b8a72651e93172479ae5687f33cb1a8661d1e6cd8b58c769ba4da23796751c83999be4b) (br 37 (k 5 12 0x50a1ad12b42749568972568ec689be8f03b8e86790e949630d37511129a3c551d689214de6693) (k 7 15 0xb935433dab1108f689426ec540ed4f1d04e9ab552e5674c453c34761b0d129c7647a1e19ed13762b3b48c344de538b1173294846e97262a2b3315a5ca6467d8f5fd319090e314ddac962d11926098aa71d90d1a253b166e1471db443049e2fa1ea72651e9313b1d91e23ed6919410a73152a36862c346aa23153751d688ec68982539733714e4ca3d2653))))))))
(br 61
(br 165 (k 7 12 0x5398a7923a6ba1e4f533a18c92dca72112145490a2b17475236299e6b09326e910bd8a5391d234ad3559e484d5426660d114d33b6e5c2b5fd3729e2ab317a98a4259868902a72dc6eaf4b38aa7a6b89d2059ea3) (br 157 (k 7 12 0x4a448c544ea2b332669ea9c4e91acf2120ce56d146d22b0f0d733669332d66b68c53978c523ca1374ad1b5339eb0c26f459e94553a6629d3397acc66889619ae10a6b4d4bd334428eaa1a9c359ae7f94864a750d334dd1cd9e1669d2cf451ccb94a6661666ea74df2453713a66ca4a7ace339230d1ce2aa3) (br 181 (k 7 12 0x3153333c99c54a7064aaa87a766624288a3a9d2e5124cc90a3284b54ad3352f6791756c409aa5bcce2a830a7314cfa28e656c50a7a569ba6b24287a9c91a66b34e92f48d5b47b0c9891d2a5154267a27b4343d231aa5ccce4293) (br 205 (k 7 11 0x5bc91a6eb7acaa71fc286832853a598fe45d0f4a54f330a759d66c50a321e86b7aceb183b17cb33165ecf2668a93d5399e4cd1d0a79991e9b98cb76190f1865bcf5674991533c2045e3f82f1fc761b8dea735d475b) (k 8 15 0x12358d434bc6190c6697259986a71fc334d591a5e4e62e878cd355178c8cd30cd52ce23331555fd399b86bb39834e646b18d15bcb79666f45e8615a50b34d599864a1ecd4f4ad2869795a87c3464c754e3fca459b0eb9897b4499a1a1e135374d541d0d6f8b92f45ec6243174e52fa7816555285ba5699a8329cb399b3c29e6b68d73979114666e4dd6758e464a51199847c848ea749ba4566c52b25399e8a88ca128accd4f4dda747453c8d9a2e4b733e7a2471d4e4ac9246e98a8a99e6d15a3a9923589733244998918ba3b972dd86315152125493e27cf48aa7a6b49899a749333c668cd68a9c6893e89192669a2a123227f298e97a33e1aad23291a1add16ed72e5475b)))))
(br 157
(br 37
(br 89 (k 5 7 0x1ab151aa9d09248886cbb140ed064552a44922cf18a515293562b33) (k 7 15 0x239fc5350c2985894ad135d173fa3c6f2520fe219aad13762a22ad14c50d1bd4f4256212958a2ad11bc455af68a9e5ccde8e4c5290dda9c56660de9d2949567a0ca39095889d998a106aac4cd4bda28335e2a6298c5899e4a4c29ab1510687a72b133da2146d150851c55314a51d0df0d6b8649aa9d5698a6b0de8ba6614a4aa2f15374d52528a99f0d475a2252a3a66d15090d5c98a73))
(br 21 (k 7 12 0x5393a5898cb733c4713c374b9588569fca34e8a35389567a0c2749f30ad245529a9a7a2043b678aca861dc344f9ae5ea746494a669823359e4fa048f519ac43c4912a35a8da2508a36e972629cc23d4e2199e0e647a9ccf11c4f518a62741da3c9111e409444552264a1f5919c51c5cd6c3) (br 13 (k 7 15 0xa70d74e9629891d94a1a8490d35486b762a53a0c20d6220d4e6298c334d7324bd3153a19e852b435eb21da8c67868a554d376a9ac6892a20dba5c88327c95284a73598a7314e29c475195a3388525439a24d6c313a4494e1bd2e419460ea9525c9ba0c8ba24d6b3) (br 5 (k 6 11 0xdd2e5624e99e23d4e8314e588b1274a74198c648dd29d067323a8691e39a6e678428e647e14879935945d866b0a74a9451b53325c83244d6b3) (br 89 (k 6 8 0x19e6d19f4510ca723297a629489d4a4d58accc47866a31aa628c52463a2461a434b3ca53713b8545c99b562a6b) (br 97 (k 7 11 0x14e6e98b1d17b18d4e4791d6e98b0f0811e489539a23898ac918a4799c4792a51ab4428e63c932264630ed1e488dd19f1d1831511e3c92264e14a2314ce43d314bd294e4325ba53c5509ac93d4c5154762e6b) (br 57 (k 5 12 0x28c851aca5254c1232615172a62a4a52386a3a6ab444659e28e2a9e91942666dd13ea12e4c5) (br 53 (k 6 9 0x14ecd354d708f3088aa96a6d11aa17a6ec12d2c91a28b94e1db3c2054e5881f4e856af4c935c589bac13190d2059e0cd4ea1aad3753ea3) (k 6 15 0x6d1fcb713c5c99c4cd3758d398ca1e97a62356524a5454661a29ccf8e86f45c1f8de67b444e8dedd29e2a2125cac56e83099a0d3a1e4835388343d174bd3116f29435095898a63)))))))))
(br 165
(br 89 (br 29 (k 5 8 0x24ca2dac62933a892c678d612a8a518cc88a1a4927a62a2a9fa7298a6767) (br 21 (k 5 8 0x2dabfa6e4ac546a972cf137254d6478e6c5126a7) (br 5 (k 5 8 0x434ccc509d2b50248b3c9318a6794e4b89d498a74dc71488e66b) (k 7 15 0x37cd149a8ec526e2185e49c54484916297a98a121d4a1255378accc4e838b44c5284ad4768a6a8931cefe564894aa925cb3c86862a74d51d449435c7284e219e8a9c6fe314c133d2a2754ea488aafac53066e6b)))) (br 57 (k 5 9 0x35b449523c6ea1ad7096a12e4a70d11da668ba12a18c916299b44a723a53b14d693) (br 53 (br 73 (k 5 15 0x13917d245675462a87a469885d3749d90890b7cd186a3ac521a4093ac90c56ab04344ad6a902cf) (k 5 9 0xa70cd689ae5897a9d1bb3717a6b9930d182669428f)) (k 7 12 0x50c545cac43f89217876cf13c5ca1c569bc345628f1092391e2f88a8c5479fc4a97c871d88711c5fad91747686931729990d12ad54dc8f1a286a3ab94994c4e96267868a2e6fb148ea1ab921a8eab52663))))
(br 189 (k 7 15 0x4f642a2aa34728a4866aa6ccc90c3d17266a8a7ab3c8d2f0dd67a6662c449ea6a6a97a679630927a4498b1d2864f68e97a2284a3ab3232a1a72464c59a8b7c8cd5536668ba1e1a2a2b353d354c5948dd224689aa9d316224d54f50d0f4dca8a1f29868a1a2f294e53d48e3a4e55353d3745f064f5114e43270aacc64c2adf1d53c8ca1a88a52b7cdcb89928ec5c17ccd875b) (br 197 (k 7 11 0x26755324ad08ecbc3c8ca2e98a1232642485aa53d3f8aa4c388d74aafe53acc4558a6890945d9e648cd3744f64687a869bc351927e54c9399a6f1551899a475511c2f23286b6eb8ab45398ac95fd875b) (br 173 (br 97 (k 6 11 0x15924e8f2926f19126249231d28aa9a3b172528a98b330515656f4de5212385566324fc515be3a5158d8b82f9998c24d374cd5a24d8a47) (k 7 15 0x2456931d0d0f2528888898f1e8bb4f3305e8ea40a3cc7472524a54f99a1ea1a2f531535350944666a7a8e87a2e4f63b6b25269eb2c28b16aa2e4f4b12e333b791f2312a509ab370dd6a93343d2345d2913a9ec450d4758a2c51d689354f5396795964a4c66a2a5297a9b9ba374a735c52926d12c4bd4e8a1cd4b7927234de1a48c6324d1ea3)) (br 89 (k 5 7 0x17a628934514a7311962a749998a6792f4ce2ad5) (k 8 15 0x669ae5ed1427d9a6b915648a75ea744bd3567a7a58a3a8a9424f523475ae56b54538fe4e90f58a3c3168a18a68c851d267236a8b14e853b14d147a4c27d06454a3b353f48d31475a2508cd5389d26315475ae2552323ad129d8a731264c9223a8f24651d12b2143c9113c6d2f53a2f49248d1d09d87a3a9523a6d3984a922c50e2a4a845ea9cad409151b49128ebec84a392256d4c8aa3290d3c97b2f0f48d1ec3)))))))))))))
(br 89
(br 132
(k 8 15 0xd117ac1324204491957a1930d5694a2b63a12a53af4c16ab649d0c96c93b5111a869374355a8e89b4e8569ac6ba96689e5aacf0d2a28cf2df8b4592519f7b4d9579dca4469029e92912667a055a4a8d94a49d5e8aa91756846d1d5592d2c17ead4994e67a2c53cecaa95a7b6a85eaced1254a14944e9ab3b1ec5ea2c4e97a4f4bd2752b6b8accc67ad6456664ccf62d71d2de53c368623a9caf49d13aad43676c3)
(br 138
(br 153 (k 7 13 0x2544dc814652b3d05b958769d84b444ea4989f2458a8d13254b541c4950a722f2e8940af43686d3a8ca529aa1ae95a54a53567aa684672e31a057ad9274909214f431b076735953137a9c94b64d5454a49d356762fd3b3d8751ecc8d9ca14eed6df) (k 8 15 0xc6df28a9491e3291ac112153b2ec192231490a9c2d9166aa4eae26c29ed2aaa2c43121539cc6792653d8c5faaf930a9539365352635e1db258529354294d5c899250aaad94dc739f93a45c6089d33ca74a84ea553f35d6455d3fa38d52759e3554e4fcd73d06a94f3f61f1a2193f55ccf378c535537210951b294af48d2940d85ec50b64da268e2f4d6bf6fcac4951712aae126a394e632d9221166ad75371c51729c5b68e8ba229c94d306b3256c93b4b))
(br 108
(br 153 (k 6 9 0x9d9173d2b4274adaa89f5567ad511622d8a4f5556ac852928eaaa7217a45a56a6d1e43250c93567a56abaa68d52b64b11) (br 156 (k 4 7 0x116b09372352d3b24b2b) (br 144 (br 97 (k 3 4 0x314bd274958b343) (br 161 (k 4 6 0x64dac8e9ae64d2c9b0cf295be4c94f2b) (br 165 (k 6 12 0x98d554113a2cc74d73245ea3a4949d294bd477224351d1263a93ec52f4a5d2889274c52886aa6ebd4351d276aa5151da09932b) (k 6 15 0x45dec45daca09164ca6c11653d8c86a6f3f30822d4f6339860d733786c6b0bccf29c431649b6f9532b1164d8bb993570e654d8e5753)))) (k 3 6 0x62d2986a3a29e6f2b))))
(br 111 (br 153 (k 5 8 0x915749d4e47b1aa2566a528a75e85cd1d392b32b1ee4b2127a4adaa52860cae4b11) (br 159 (k 5 12 0x2e49b909234710d8a475294e92110d6152d4f2b54d3b) (br 144 (k 7 15 0x4f4315554e4679e93d5568e292d52e59f4b66c314cf3a9238b18a67dac7b081a386064a9bd1cf223c9b5ca72218aaa62d54f452c951d3169baaea1aa70d67886a4a478435ca6ec54480824b458d63dd2c54d97a5b3ec3e344353cac458c5354bd95ca450d534ad8a316526097ac3) (k 3 6 0x23b23495294452b)))) (k 6 9 0xa91b441a562e63aa74a4a589c94f4b9988d1b5392451d4584594e4f2664594e734e656c509591a5699a52bd)))))
(br 97
(br 141
(br 104 (k 6 11 0x934d4bd2751d4351533c51d154cd7a4aac456d8a5889cd6e2ac18893143a906b118b234de8e18495d4ca399b342853a2548b629452b3255892b0469597c53678bd574c5496670f) (br 110 (k 6 10 0xcd244c14551d126678b12748f3152b2119a87cac45a12455831719a3348b67a2a33e130d0a3a6721435624250d8a98abd) (br 86 (k 5 10 0x84ca5194348ea3226b09514a33361a99a745ea1ec50cd8686324d5354a56254becf) (br 80 (k 5 11 0x28e4291258c346c9198aa66cd12a8c8369564492e45d1d5b33e1a4ce2ec5) (k 7 15 0x10928e23eb715064cc62b33044af51e489924c952495154a86688b5e8df47099a39921b0378386b648ca128a85ea2e45a3e4a19c913641b86ac464a4c5ea3a8ca1a9088f4a890a0467a2c091928e29ba3c97a3ab699af4465633a9228ea55be4ad210cb0d4659a25458af48b12a45a4c4a916cf4ce1ec5)))))
(br 149
(br 111 (k 6 11 0x92a1a359931517a649325491a51d834cd2ad92c440845c549bc851e4e915514434b24899f210753993b334ab143151622ac54a95286a84ad) (k 8 15 0x6523d2b15374ad06da2867ab66db1aae14eadd5c6e1acbf51ca70d12a4955399e45d8c628732748f5399f5790925535291924454d18b3545d973d96e60c5666cd145629ba13f9093566ca61a928dd152a2c3525678ac9625170229cad54c36a22524a916dd33466b1622284dd1a24a89522f56cb9accf04ecbd5353535c787a4792f4ed3554e1aa718a6ea4e2a4a4928a733ca966925b3c454199c3c44a2a929254349145cbd22d8a494bd334c54a8c54351d508953145e92b151334fe2b2524b11474454959fc357ed9))
(br 145
(br 135 (k 4 8 0x6c99e998bd2895249a2c2b4c524d1753) (k 7 15 0x62c651d0bd2548b8ca3adf43424ccf458b63d8cf365c306f1aef623a2e5b28ea0926344a15899e6ca2c13ef68b97e499166c94e7b5aede2b5be2dea993932653351a32514568916dd09d35acebd99c245397e688a7314d937cf62048f0d6999b2679a262b477b0d6478c148e2d1721))
(br 161 (k 7 13 0x43d091376297e6ec8484b446ca129f921515674fe3abd2666798a252519ac4eccc1d65299a9c938490d28486b15b22325ecccd9879ec515292c4d917794a224765f6f1292da8f5784854a6a5ec266617a40c6494c35bf5b21a43d9a425ba4250d474dd3357e4349512aa886b67a670f62aac84a1a4bc8ea5f7b54e1f3b) (br 169 (k 7 13 0x66b44bd17a629b21ac5f2fcca2b549408e617b0f2b4765eca1204bf2b5068b15511c4bda28b97a6b1028b849822a5b26fd6c4e99a305ba5f90f4858aab26a649152c43259bd7a5e9fccc47d5e12374ad60853ab2bd4250d6c84096e64ca535133a79595f6ab152aaa29ba9997a9ac24978814bc515654e678acb44bd99c661e425bf3b) (br 173 (k 6 12 0x22e4349d2acc19fc5445ace8b82da9cbf2b67e23c24df094a3255cd54d4942ada24ab749caf6122f51123294c5ca96f89c993350bf2dd2264cfcb89924ec5e2b33) (br 177 (k 5 10 0x24288ded6b17b4fe1e6fa2e45cb9b473f8a85ec763d916c199f0f4fe1b3b) (br 181 (k 5 15 0x10f262df27e9bc54274652f4ab22c8119ad18ca6234484ab4dd88a4a16eb9cfe2a18aab90a6f33) (br 157 (k 7 15 0xa733d17abc248e8b0a4b292c6133f0bd2a6128bccc4651d5e98a4a952d911662833495bda7e629025e917199a894aa26299ed119cbd8e9530f0d1458518c32928e998d6ab24b452de7e515378bc54454b12febda9e1223aa7315b22bb7b51428cd6a38519ad7b53cfc97ab254a2e1f0d) (k 6 9 0x18a6e95abd43c494bd84a1ed12a46c8cd3649aa2f15328ad4088339a2c4e8836685ec24cd6e9425f98aab))))))))))
(br 145
(br 149 (k 0 0 0x0) (br 81 (br 139 (k 5 8 0x19b2144509139324bd848539a2cd90cd44a54b848a2c6db26fc3525) (br 69 (k 5 9 0x1592fc9384a3687c345e94a8117a668b16097e8f) (k 8 15 0x23eaf094cd0f12a33d3d3661a2c50f335a25ec6c6fa668785fc34bd19e87b46366b17a689ec90a3646e1229c6787a6c376421bf4313b551624e9ac84a3d7a2b651d8350d5b544b1a5c24ad8f6df46e1a25267963094cd2146c2265220d622b666cd68dec90858a970907b84b651b43e1a172d92757a26686aae3dc2424a8335d631b26667c3da3671a25e835c3d7b5be1a345212f467a7a6cc363651d3d16cd94cd1b21a6897a6ba5884a1f0d1bb212f53753))) (k 5 10 0xcd21217267c34bd92932630dd849321b30d9297b530bf6c98a3f99e8b0cf2c61317)))
(br 81
(br 108 (k 5 9 0xcd12586af44368e48a548e9095e48b4961aad12aa123a2550d8ab5c4961ab9) (br 135 (k 5 9 0x669834756c54e1a9089554d5b68916344534fb3c475a2334dd9a8cd9097b2919a4f97b33) (br 96 (k 4 9 0x8ba6b15474cd25267ab4b9242dd15abd) (br 102 (k 6 10 0x58c349513e4e48cca48f4e850a7666137a3a728319c9f58b4446652274d145d259989f2553312b1767ab422e64c5512bf) (k 6 15 0x42b3e1aad374950a52462a1674dd0647c55334e89286a9a90aad2249d112a56792ad114ab7050c54a568ac411f154cda25888ec5529374754a93656af42944a97a8b9167f17a6b8a9154cd26bf)))))
(br 153 (k 7 14 0xb3a0ca11acc550cb3a86509ba60a446698a5ca7c5e8cf669be3462a84ce4588bd4e99ed717a66a130f19a6f9ba3145492a274b12a5a21c4b7628c520d7ecd1065f85fa2d8ac117edf8aa8224add4c46ea4a5f93e40b14b91a29892a6297ecd1826a99a67972df90cad2f) (br 157 (k 6 9 0x2a6a1c3c2987f41a8622e87d4c87ac67f4d89b1368358d3fa39474586b8d75317765d7fa9a6c8bd0d9f1b) (br 141 (br 73 (k 6 11 0xbf33c11a489c4dd2251654b042948d255292c57e67982df05362c3c3567a6c92a6e96e588d9265175c90d1b2953757e1378692a1acb14fb7c4f92b1743d8a9b) (br 69 (k 6 12 0x33c5e89f35835a1ec52c435b64c61be87b14d7678c52fcff530c5374bf1af6fa999e730fe830959ae07a382f82e29d4d9e3f8a3ac46e9825097ec99fd06ab) (k 8 15 0xdf13d4e5314a5156fb3c6293a2c515314a6678fe18a6317ca599cbf0c5318963305315adf42484c5cc618cb6cf125265b28ba127f4d8265363717a4f92a849326894d1735d4c62a5627cd61acd906b6fa2ec5318314ad3186335b7c2429598dbe6f264668cd86c5d9e1a284a1ab1274359a2cf315574318ab18469aadf43c9d286d73746fa6aa0b159e365171ba4ac24fe27c40a2f53358949ac7f33c92a32948d12659a8a8cd37612609bf530dd5893a43ccd37d9e62d0d567328621ea09b284d0c7f1cd367b10f12ad1284b92fcdd1a2cd3056222ad135d3a1ba5697f091628ac942b5b24ea2adf0953564a568bd2fe12879fd3683))) (k 6 11 0x20e2add090d4d16a0b14b92969c8531479799f4ba98adc548b33d06a1a7ecd1412528a906cf22a88d6ea622cc131526446870f12127539679355882da96cf4fcb14e5722b7154fd432c57edf)))))))))))
  · exact (br 89
(br 138
(br 137
(k 7 14 0x1395fd5d4ad370488c78766d5f5399ebdd4cd50d54fa7699aa6545594ce56585a55a4b0a85199ccd45366e6291eb097a4d5534e9ab410bd3491a6a848b14894e8958ce4893ec534531818d14d633291aa4e92b1d)
(br 129
(br 81 (k 3 5 0x9b9a33b0d19da2c9b) (br 144 (k 5 11 0x22c689ab2b55d8b26cc3053dad164dd3c699233745d33) (br 88 (k 5 9 0x9d34e6e2752a6726e539d44ea6e2752a53cac9f14e91) (br 74 (k 5 8 0x48b14a12669bb644dc9d2ae761baf46cab2bab0cd3) (k 7 15 0x2569dcf49edb4a7a0cc5a9e9da9d372329898a29c8313e58d07bb9ee4499a7625d0934c99a8a9d9e89d34c9720e7c27661cf5166992e488cc276999c67a1d94e41a6e4f0719e93dbfa6f830a75e9a25298a4edd4b694e418bd3149d9e9ac3896d9e90767)))))
(br 149 (br 78 (k 4 6 0xda99a8b3d08f688fa48ac41b5113c91295) (br 105 (k 4 6 0x1632543714a4aa6c6a9215146d5292a73) (br 72 (k 5 8 0x24a9b6287552afc6cab29523e529a25ec844d58a5292ab1) (k 6 15 0xa5276b9a6f634fc9de1c3694a4687d6c46745cd513cb11ae7a1b33d4a8951564aa8a2d9643c92c83ac93d196b11ac95b384c9564192b472da41c7d7e0862c54e35a3e7312a9b30e428b)))) (k 7 14 0x2628ea55254dc4ecab4b8ab5ad3b489462769127655d1c39a7e7e2ac9f4ec7b277394e85ad47b694e4aceec733095489464a458af69aacf4727d394e96725d5928d3d2728eb169d1224baac9eb068bcdc5891a62ca6762b2b3a7a519454a6773f3450db1937253632b27312e4eb0c19e8f8b13927d4a47c962ea6b3ba9b2c4d99e28e9b5accb3aa664c533b194745ccb58d334185593b5358c9b9ca3ad3))))
(br 142 (k 8 14 0xb3c0cc54a51318b4b14609562c0d235112a569aa4eabaa90bf5c65651833e96949aca0a623167a791722e5aa5697b1328e06d92ea54851d3b2b09b5846b4ec0c4c952d99e9035193d314d9a597f4509e9a27519e8fcd452d469ed153a3657a2269fb64911222d9e53d122398f2bf62ce4a8a06659a6679b230ccf32cd31e67a15acf29c68a74bd365462f4d534d2a0bd6cc8d7f091720e30d252d11f4811564f9324ba5253ae5aa33c1b479679265fb54435a6b94a8d94d46ca9d7a2a24a9e452c9b32ea297091224d9869aa4e68a94a2ca1cfd8b21) (br 134 (br 129 (k 6 15 0x1ad164b936d915aa94243549d1d4c56ca1254935489234af0627eea79147918c30e66f4d49b95a5415c6b51ca795a6e9aa634b14b2ac4ba38ab41825516c533ca7958974f8c55052948c84a3) (k 7 13 0x2ac548a3a6cc358d296ca8b2b32c53a52d301bf168b5ac9152e4652d96245a647cd910c6f18a6c99e53b9ea5e2c6c9526999e259229b12254b0e5632d3f2115626a8b5ae46a594b6591f4a4cf6993f09)) (br 98 (k 7 13 0x2568a910f25fa26d909bbaa7ea894728b3928a6acad29459390ca94cac9f6c8cb22c45ce44de7a92cacf2465294dc2346d2f516baa7e4a6a34522699c95232129a3683aa2db21b43d1f4a2a35231127a4a91345d5d12256d149ece6321e6529d) (br 106 (k 7 14 0x4f5555144a67a9f92b99a8ad90675590345a964d93d4c4d13a845cf53151656256b925428b2b5a533a3cc6e24a4d9344972a6aa4ad3f21089a2c9790c9434d2a5883d9365ea2e9d22d3f6c8f21169fd1c6cd5643191494652350d3b26a94c0e8e1513651619f234eac4952fd135696b1ecab4193f09) (k 7 15 0xa733da633e5633e261574799c8429ccf2c5a69d8cf91a27090cf22e4284b644e5b212a4fac51f13ed929e4227ed90b169a66539b295a268bc864a51c9f4e451d2358a3e5394b27db32584af42e6424f6121b5452449294e94a7b095ecd444d59312a69179ccf63294a569d0a3a46b147e124e5131294f491a765f98747588978f92628d1334d9f09928bd33db25493aad))))))
(br 95
(br 84
(br 88 (k 0 0 0x0) (br 154 (k 3 4 0x21a43936a7) (k 7 15 0x449a2a2a22cd27a68a62b6aba1aaaaa2a229542444a12a52b45c91232c89a8cc3569555159a29d2b1d08350c4d8f655cfc90a52a385858d2951cfd9632ca391851656d948d29618a9a8691c2c8930c145a3ade8fa0c7b21d864db663629e130d)))
(br 69
(br 86 (k 6 10 0x18b1b86d444ca534521a44a144fe1689b648599633513366371917a6ca5295ce48d9564ecb161a2709) (br 81 (br 85 (k 0 0 0x0) (br 134 (k 2 3 0x10b48cc3) (br 74 (k 0 0 0x0) (k 5 15 0x891d4d9009c7b4093d5311c7f4f4fa989a250af45e8ec1d491a0c915e9a2449428f)))) (br 85 (k 4 7 0x9dcac5305f539627320c6a92a9313b5899ac3) (k 7 15 0x2fa26912158a669124ac2c2359acb0c332d1348840c5421a3e35912c332d119592b9ca84319060872b254cd899960818a9aa39cad0d50a6c9ca64315868983ac4c4b20d4ebd0a724ce6478254db2125247c54916290a0e6c5468490c314d13489428f5e8631cd2309da6b2b8ac4d0924daab1))))
(br 104
(k 7 14 0x435092169fa12a5079858e6a72c41cc852454e29d0d4751a29c834a9264c848a9c8321a84a4d4a5c89529562cb1aa52a120a64989c449273f10b29c8741cad222775320d4327e41aa33342d1b66aac277138a8bd998a724e462c621a7e4ac54a5156cd43616a3)
(br 94
(k 7 14 0x48a8485254b9122ad2943f94a7b1093f8ad42a9c8328618d194fe664fe5615a9d8a73312d4320e36ab04951325ab69d8d68f48848ac5566686291255a45423155ac322a8691552c64ccc53ce4f2c38a9ace8b88715436c612228b1d456770b0f637d8c4ed536ca86c39f8d945612a3)
(br 74
(br 149 (br 85 (k 4 9 0x1648915479474e631a9cb1) (k 5 15 0x15161d4b4eea6b1a2699962cb1371b48c18c334dc2c4d8915295a831425895ac3)) (k 7 15 0x2b48332ca742c9328c8a98a0ee437b06742642632120f30b4251b30e436708db262a92aaa4c451972c9245559095b530cd3551d90d2499996518859269b28ccb18ac390cfc1968dc54cd314b9648a348884a94d92e4d541a3a56c5c5c842a4c7b20c91858cd5589fa2a9b518930934daee43c2c499474b658ab28d8646e470d))
(br 134 (br 49 (k 4 7 0xa72b466aac56a8c56972cb30d23) (br 44 (k 6 10 0x832e4ad22aab4ad2330c425263a8a58ab2c8aa8ca88ce42c7330d2b9f8c5366364a61225295c2e2a81) (br 39 (k 4 5 0xa714e56b2ca310651972c3) (br 34 (k 5 9 0x5394c834ac7314a53b2c39a86ab12185a46a31125698ac3) (k 7 15 0x19a629b31b454366368ac5c0f293136a385947474ad2ae362b4ab28d873f17254d4329d5685996918a12b4ab61cac4d95615a53c2cab32d2629cab4ae8691890c2d23518b92b4ab28d86270a72b526358e63d90642d564fd4610651c2d4b658b92acad28d8645e462ad0b32d2330e56310ad29d2624ca74accb4d956619463b))))) (k 5 10 0x33489a322962f1547452986c523a84ab420c914db548aa43351962e5865595b2b)))))))
(br 92
(br 144
(k 8 15 0x34cfe3261634cbaaa59e2a49730ca36ca543099e539b3251366994e61946751f4619b21364cb3c75364a746a141d6162a443b2cc3254758f86999651a530f1d52b27d6227ea36c8a34fcab53af44494e6c8ab28c9e8ca3e91a8b9923c97ad3928c92f66a32cc91366989f3c992cf1a6649971f29e1aa503ccac8344d3619e9b1363da667f2c5134f92e53851d0f46e0699a56cf42cb129d5611e4190ecf1d4b10a9679629b25c43d52a769b543253943d4a21d3e428a1c6d2b27ca70e61186631a9ecb0674a93f134d89f818970cf51c674294747d2e9b11a4ba6586c5)
(br 134 (br 108 (k 5 8 0x9b46c40d372b48d0b11b43d3f4ad2a2a4959eb0c26e06a3) (br 162 (br 81 (k 0 0 0x0) (k 6 15 0xcf29d0b3142854167a16628418f6c334d0b25ccb10faca6c9f4ea541feb28594ea92162accb40d9e6284393f2b236a18cf69cd53b6718b4b13a1862793e59c750f5192852a9d8d89d33e073d)) (br 168 (k 6 15 0x2748587f43d3a9509d87a069fd9d4b027e6a5298a9d154613f8b6ab89d9fcf453a06a31aa4d565294954e98a790ee6885398655a1d7554a962752a42d4685) (k 6 11 0x1594f4274758d8fe9528d5752c3552aa59470f19e53c0c43d9e53851c0ca493db4b1b1b43c28e0687ca53b5d)))) (br 136 (k 5 9 0x16762c47de46c9f51f2baa29b2d5152539b2a549427c954e90ac5) (br 146 (k 3 6 0x1195e94b39544d9) (k 7 15 0x272a289f6292a6ccf46290f2ce51d1e8a31673352b46cb5443d2a9a98a2548fcd481b55524d429c9d81a36a9ba852d6743d3a6ab3c89aca6aca44da0661b16ba1034ed9c194bd355522752a274c2194952f4db3d292b0d2ca3161466ce51961a5a168a13a751474513aa397a8fcd430cbd3a91f9a9e465b167218a4db0c3a95a12381af49d42a8db31d)))))
(br 98
(br 97 (k 7 13 0x8a9249e9b54502bc4e2a24a450d2264aa7a2553d8e93d86a75210bd4854145e2a2569ca8a3cc867a565392ab219a90f254a2a6e8d8f3219884c6269bc0ca2a072145c4baf65227ebd45d212564a40d17122bd25632b11394ce32335134f489a7b1d819195e88191e45b341646d2649d3368a2e8d75928a2dcf61aad) (br 101 (br 86 (k 4 7 0x9d54c8cc5d2b2f448d0e35891a1d2266a1f0d) (k 8 15 0x45d119aa4a8b09ec6d1622e8a9bc84649166692288a8a9ba5422c9b51642810914aeb21d50f4c891275930d226ac8732049d4a88ea04a992394a2e4229695d4c232ee3310ca2a1e56642b79cc90a969348e1aa7122459022baa9c4d3a58c438688b4989c99265445372049d1930d52a7c6692b45d3727e2a092914ac9f264c98683993a952470d20449a7d4ea1226124a529c2189ccd5534ae269d2263195e2a48e3a4546310d23868a725286a7e42bd04f97a4915e361329f4d4bd329474849a90a48a54e64851727cbd9491b12a734a64a2f52145e32b1)) (br 77 (k 7 14 0xfe39d4d4324c8dab5131b24492121ccd44cfe54c8740d134590344d5a9f12a89844c8b254db1522a90a4acd252929138ca453eb10564a545a6f1544656a5a72214cd2448b43d3e205374a64210a2359a4309f26473669233f11a529261232911b0d1cc3b3187324d2a26b0d2351d409e43eadeac8768b089b24ad408c92451a324f652a760612a91334970e6356268b08122d2990a727921a89a7616a7) (br 133 (br 103 (k 3 7 0x90a9c992749f284a5) (k 7 15 0xb1a775304090a3b8f3596147da9a9c4315952d211224ea96d553c4c3552990c8c899624e95a24289962910aa45a149704590f21869e54e9305525c44c92908be4ba2d4e27c9325d627302da96a2a1a90a7e8b5397a7b)) (br 83 (k 6 15 0x4849f3441238691eadb16793587923a91a58793d8ad43c08d73b5b16add3c56e8f9f0bf7729658d8d2b1315ce8e9fb16286567325631f2b94c4c9889ed163244d3d9487d8eced1703) (k 6 11 0x2735b8995a465215894a9f0f24a93e46c8b89913568912148b58a4c15b13498ee970215622d916934f9cc8999a47847c4c954999e7b))))))
(br 104
(br 100
(k 6 13 0x67a3f0912a84aba9c8db1d0a384c3494a668a8fe243292748912b4ea1a8dc544eccd1f6588aa4292a1aa32428f242a78584dc9d8aa1aa38185295a97089a2f154750d4ea9685a8da6bd12a28e1aa9)
(br 88
(br 106
(k 5 9 0x29c2989d2a543959152b616ab44c425155592f030ad5593e93)
(br 138
(br 82
(k 3 5 0xcd06d3e88f4ece509)
(br 73
(k 2 3 0x9d27c59)
(br 74 (k 2 3 0x12b43c9f) (br 78 (k 5 9 0x206aa87d2665687aac97113658e655a7c8f0de9a93ea3) (br 66 (k 2 2 0x46c8f) (br 62 (k 3 5 0x264cf1169f23ca3) (br 58 (k 4 7 0x10e45b2d0313553b4c23d4e509746d) (br 54 (k 3 5 0x8b2648725ca3) (br 50 (k 2 2 0x2accb) (k 6 15 0x713342f58da3afb251471bc23ce2bd2ad54a3ad6aa89451ede8bad6be87535156659463c8d422e8e2d0791a8712f6aa3d5b4668f230d3433a1e5d))))))))))
(k 7 15 0x1390a394c245591e94a6e8d88b28d032ae8a48d0baa91b27d394d555a691b51c2b44d1f56d9aca56524669a1e8ba3255d551f84b34b286521429da675a2823cfa38b34851d66a4a94b2110f6697a9c8f22b439b2c932ad1b0cba9ab6a58ab8db4c94c4e120ca448d2cd534792566d1d4850a3a3895d1d9a8ba349524c4ace68da6e47a964325)))
(br 94 (k 8 15 0x1394847991a568991d0ad45907478191d4accb5591340c81a56a2c36b6a724695909354a3c7484c36529d09ccd53a6aa42929133327613acb99855b363614a9d898830a76692a90aae0611d4ea5ca523c43a424492a4eaada62744193b0313b3321e8eb4c4ec4c27481999a6899ac90a26a751c5454c54d4e636591629c8991a3625ca52b48f095e2cfebba9e44aada71f0225568dc8529929218e9aa13e6994652c854b2751b868a728c90946486329cd1c1fd4653a056b0599ca962b0b) (br 101 (k 7 15 0x2544252a13e43a754690c5545051a124a9f5218acd52523452d3b0d2428aa129a93a4261aa513e10e4bb4c85a0ca322a94a33334e83990f2b4ec4653aa8ccd4b2671f22a90a3f0b3f821c3b95b4c4893b9593f532b2b7ccd4ecd1331571f8ca163342855559d9e53a3f099291b51489ce4a29b485a3ecd23e94c263a216cd28c9fa568786ab442d9a22651c755a52a1aa9) (k 5 12 0x2649f28c23a84a75563793e40ca47515692ccc8ea4a86c2c4ada6a1a7699a468da171f)))))
(br 101
(br 94 (br 138 (k 7 15 0x28ca714e51919248a322c79424ac95392891aaa324950ca44949546485cc53e1134f986459254225d4b1b1464b8972367a1467f508518ba359067f9287f8c92a4fd0934d122329cd1e165293318d4eab11d8f9594d5b526b85256aca1264a733d508a1388585123aa7264a8471aa864cf4b487258ac3554a8aaa3f3f4d6329d2c619886319a65390b519870d) (k 7 14 0x19a89a7335122ac8d6ab33f5253545d9b4514d6699d2b68a556733d28a95a969b89ea6f194c67287a371d145162aa94f398cc942151f8591f44a6e24a8c9124aaad451473712a65589372ad4e195352154594c8422d2556ac69c93a5388ba733d515254763e2b49aa8aa12256112353962879128ec9653091094fe3e46d3fa3a424ad21948a32429ec8d2b538a90961b8be43cfc43c86170d)) (br 88 (k 6 11 0xcd4a448c5ca2cad092328494a9f11298aa444922952742fa84a54fa26a9527e9a2567a1128ca551a28c329569f2528d93e8b668a1255194ec548493a8b9164aa56ad) (k 8 15 0x9d46d0f4252a12a9b4a6430d0a733c934a887c352b256814e89f4344cd3e7f06725d2a4650d4fa7495a1e8e829ccc634f8d386a9d9a28d1125c914d5091224ca1e84b3443cda6789143c935393aa493284c343093a66912815289092a51c3434d3acd22552ab13a5589522486a8d4209567a524ec344f5334eb3552c30899494e8f89314651692a927a8fcd48999e85a3e94c5c69a372b8e8cd053cd53f099284d59a9c93a84a929f08966a4b178c83363e98885596530b2c74b4acc304ad153aa88872550b4893521667a555266c6c246953363e28d9e94c3c4963e53a4648d9e47d172832394c261aad)))
(br 86
(br 134
(br 94 (k 4 6 0x94a7a8929d0b045a9e062132342d46d9) (br 97 (k 7 15 0x755750311b9aa3b0914332a4669a574528c4aaca212a8a553a274c23a9255d53f449434acd6c18a2caece4253f2259a2126d5167b1f0ab5468691a56878a321e0640d3d43c9b49ca45155140d9a336121b48c912954e8871369511b4aa4d521acab50d0f26d46cf) (br 103 (k 6 10 0x1a71b2070910f6992956c9aa8f2b818d31a6a34ae4685895a4a630c7530de8e91ed348d0311e42aae36cd) (k 7 15 0x11b2528ca469ea3e8dc2426a98a9c9e8fe44c752b09b22d4e51848a9d5644ca60628c9747e468d83191651cfe16cd09f6691b4da1648d0b51b642ae0691b54ae9298489d22452a9c26d2b18d9234887a748940957290ab9fc2d9ad3))))
(br 132 (k 7 15 0x13b46c20654a75873d29d1f34cd933c2371d48c536aa9eca6069f84a94b3d8b826ede27e6ea9a3640d56cf13aaaaf220469216da3aca4368ee4589b2ad1b4fac4a1a6e06a2a90b03949038ca1e89a46a79ab3419e9b25c8b29c8fa52d30cf4a606ab66b5424d3f28cab4fc949e92546d2324b291873d3556222ed34ed2321e9ea3ac38f94e28db2bd) (br 146 (k 4 6 0xcd2331719a9f4ac9caf4d9) (br 148 (k 7 14 0x14e9b33cd330c26b3b26d3aa326aa4afa2e8b236aae06292aa9aa4c555284919ac0d1640d338bb3442922bd28e4095640d172a51f14747236936188994649b0da66c9476a8a927d4724d9e51d7a19a8ca149dd55931d) (br 142 (k 7 15 0x4f45394605d53c0d1b55912cd19aa4a570b47c4c992d920653a1655b549c84c992a721f1f42d9ad30a32ae062ae369c869c6d0f40d92cf0a36caf481a2e1f5529a86d4e4772145153649946a967824e8b3f43e3ec3) (k 7 15 0x1869cac4a74f426cab4dc8f13b1b27c8b9a93513a9ba8a51a7aa72242d33150e6a5a4655167ab113a5589f8db3c91b645166aa3a6e91cce0613a2bd153509b4edbc4fcdc8f8bb3413d5599e99c0d17668cd6c97ad5))))))
(k 8 14 0x488a322c8ca430f1158ca460622c45c86561129b42c1ca5685aad3e54b34233216693f2505d4d4a58aa54122cd9093e4a952d50d63da1e9591611689c7445a0d4648c6b4ac7b2944187510a9f20e0689a2ca39068ea1e21c45a3c491429d91a6613a9bcd51d48e2685a8c3c93a4ec874f887295068e93f958a547616ab66845c2d2344daabd03ed541a755669961a0f64da568fa7a69a170d4a88792a8fa1243d4b91a570d9a88fa463d90685c35094e84ea6b0d4c44ea563a16d2b1233da969da669f8a110f0d81a8c8aa4254c2d7ac9))))))))
  · exact (br 153
(br 138
(br 104 (br 102 (k 5 8 0x1fc8f92942eaa7507f3ad1c9796e2f89729cb73fa0d2b25254e6a8883faae8f0f) (br 94 (k 5 7 0xa125451a043fcdc25d6225cfe44aac8fc6c518d72cc971d89735ca24de2e9d) (br 82 (k 4 8 0x3e8da54adc9d23eb30a94eac4c9) (k 6 15 0x1ae95a1eab1296057148561a68ba652041468c8f24ce7d6b4dd6235c991dc975494e558558f64c91653c3ca920c756592f47d662aab69aea928d929d)))) (br 107 (k 7 13 0xb1559178dcf55d0ab5152a8dd347d21459a2e8d097408a52b8a10e242a250b5593f1fd1f8daf454992518b322cc345d4267cb5d5752256a1ce890d5722bcada4bd13116cb13465284249f53928e7a486329d) (k 8 15 0xbd1526184eaa46aaf48b659f4619922f52b4d52145c8b65a241564eaf597190a35ec942ca3e4e90255864a329d1526513587a3e97aad969513d1932b4aa2e5493d0a63ea124eaf52b17a53c5c4e92653aa48b65a848b8c94f66a2432959c6a93b534d69e12b3d28ca91b4329d4559f48d152d527295a759e1199c8cba39934f67c3d841a8e8bb584bd4d2165d8c9ac4e5e5544a55925cad9f0dc95a1d4f3267e58e3eb3)))
(br 102 (br 144 (k 5 11 0x2a52a92a329123e834ac9b83aa5648ac5172a5aa55a52a72ca4e5119aa4ad1) (br 136 (k 5 11 0x4e90335354a14c55a4d4faa909d29ccf569871714516e56ca537538ea1524cab54d4ea16d1) (br 146 (k 4 8 0x13758a161fd2f2251f84b4458a3e85af52b) (br 140 (k 7 15 0x89184c33253a67ab4a5354ab28428ccf5699261c5ca2aba275399aa7a2462ebd15ab08426a895324c38ba9c59e8e91a2e169c6ab4a2d1d710ab268668dce66a4d52a5285ad5a3ea72b8cd6ea272879ac591f53129eda26aba94a9dae8b7aa6ad715294e4cfad745aaa16d1) (k 4 7 0xad588d55399f351495497a46d1f68d353d))))) (br 94 (br 132 (k 5 13 0x4942a72f43c7f515562cf2594a369b92f9e8b36aac4559028d92543dab1f) (k 6 15 0x6ba1e5d216bab4a7444c689665ca8cb14bd3a8fce435cba3899242e733d10ad51569b939172a952e3e2ae163f8a99fa5e464b96ac853109dae8688ff3590ca42c5814e55d42e422c68b25)) (k 7 14 0x9108f9e53790a8a84922b3242a2a126d22c28c9752c8b84aba29709a29099ca56ad094a6ead84a2295a1446d374a4ab2ce125c91b4de42952a24c68a2bb2b9e827567550b3aad753513f959973d2bb31256b9908aaa5648c8545928952aab31524a51f33d668bab45547959a432584858edeb345c8be042b5668bc248513ad2c8632d5))))
(br 138
(br 107
(br 94 (k 7 14 0x22e9532d2522e1fd454a9962754525e9ac36fe92d2c36a8a3fa576b12abf99695907630daa2925344c395d6c21e3fa7a9d23d2a2f91d4a6b645d0dbf847d1d1741c0ca397b5865ea5c4ca284aa6c8321ccb25cfe2b6a5a8e659fcc3bf87f52d2b379358f86d16c7f5154b4ad1f1b09e2f8ff0b) (br 82 (k 6 10 0x23228d21448ea1b4a94eadc4e4a9225a24aac481a1642e8a15345b09025587132cb74e90d44c8151acc27552c9) (br 70 (k 4 6 0xa32ac28d62b3284509629d09554966c9) (br 66 (k 5 9 0x284d11dd3aa92ac689522a4891fd094aac45494655b2c5b952c9) (k 7 15 0x2acb3184a92c423d52588e230c8b50a3209728ce2b12cc8f2a4c968a74588c216d2143d3a3f994688d1589425167a928a92c4a1192d14653a6d0da688c2195525882dd5264a54a1124d11c53a7516e1635b1871f24d0b548a94e9a22dc9726c3a93aa92cd930d0b750956659660a15b996689869d548389469d588a9144791529d3461a7d)))))
(br 104
(br 94 (k 7 15 0x5f23c4b8f24090e4591e10f518be43a048f4a91b4345ba048f508c925c8f52844d02a122c9723c84a95567f10f509662cd4a4a90f55a242052e479865992a1e5427521e5591217441a8d424b91b2147f4aac49ca56878755556310e47b250f47444d841373aaace6de5a414afaa0943291354e477191464bb270a106a347c5191d559fc9723ca20dea34acb330e2e9d) (br 102 (br 91 (k 5 11 0x1631c5214de8e23e7229f2f4a6aa752a69ba261fe568da0c4d65681a270f0794c9531d) (k 7 15 0x10f2b19ca3a5e95ab70f13a09687a1ca122c830e637a654e0e28b21c19e8e97a6556236672652e1fd4f13c6f46c3e93b392168da0c55aa70f51ac48123c4b92a10eb15093a3d9564791123d4e43d46c3)) (br 82 (k 6 12 0x19c6113a87a8c9729ca28da5487b23d3a51acc599464e94e8789317d524bb2c9594687aac57489265092a4fa2a6da152832270f4acda0da54a0e9a86adc4a8895994ec9) (k 7 15 0x23a930ca1750247adc878ceab12653b0c3690687ac48e8c387906548359428315637906439862855551c3d6220d2b59847cda2d91f90a1ea9236a364a743c9923696223ccb1c4b111e3d902b34e9d45b95654962196ab2a48f10255acc38a324c8ea54ac53a7d10f5b9425494e2566d43d623e84194687ac4a72a4cb3253a852aa2c65632e1e28d930d))))
(br 101
(br 135 (k 5 7 0x8ccd54f0d52768e94c84aeaee156a756e5e88a6b2b) (br 63 (k 6 13 0x538ef2b3544e9ab212aa9594f0d12ac90b5a12b1215364692a4b8508e257435462548b5b88fa0c754eaf44ad1d4257aab) (k 8 15 0x44d170be3251d0bcda28f2b2631d908a3cad1da29473f059caf3e29d8342d5bb185997ac9477161928ca74cf92e653569e4f2c621ac985a968da9e6f1354e8ca6a89ccd517434de146c951c51ce67f6f090a9c871936fd9a8e17d3660d47a789b93aa7b25474e51da59214343254e28ede53e8f53b193527f53ad826d5213a7321d6621c9b17d16a756d479593505b53a8f2b89cbc8ba42869410ce9fd1cb7a0c4d93ac9a994f61d09436c654eb60b3324abc3a9cb719cb3c5e5651e371f)))
(br 80 (k 7 13 0x878d612a3d5584e94642a129525adc86a2e81b3481952c90958786e2483719b0f15ab621513258854349d55946c30ce2c8ea4b8f25486a93a52a0c5e99c593249204a99ca9a2b3c95c7d3f1b815667a3a565b992a52f48d274da2f4812549d0bd46b3) (br 89 (br 78 (k 5 12 0x16b12a8c91f41d541ac95b5a16232b48d2549f465152953ad1c258ea4aa1b2b10b8cce51d) (br 106 (k 6 11 0x22c29e321b512b095d1d50b44e4a9885ed6fa7ac75340c53c9e47a6eb7a270b41d1c4352990a8a2250d3693d436d2294bd264f254cac989531d) (br 94 (k 4 6 0xfa28ce24a9d43c8924b8ab36a244b946b1) (k 7 15 0x2a44a4aba390649517958aa11a8ea7aa0d15374a48f2ac95a3a41cc441c3552950ea22f4b42d2b92925099909e49710247a8c2d8eaa92124c91e6d4ab24a9ac658e568983e9cc8f2ad3743440a1a9b9567912a98a1aa99083ad1c549314ccac8cb24da1750d2342a8f4959b41d68e95a727912aa9a28a59070d2048f29e43c2c47c4d46a5)))) (k 7 14 0x434e251a2d1740ca908ca1295224b12659a1195151721263031030d2563ca554a2568b435aa1126a92a869d48354adc22daa4a9524c89542946cf10d1e48f274a34aa064085911e51aeaa6932952755252b244a92b26d3a45d0d1dca3668428ea4ba556228c8527486d6d1313a2550a4ccad52c3))))))
(br 132
(br 103
(br 89 (k 5 13 0x1cea69bdac8f26ca2d2d132ac89946ad10656a070d4748ca1a5548b1ed068e95ad5) (br 106 (k 4 5 0x26ca92aca70a92b54eb1) (k 7 15 0x116a5956cd4951d324a512326e8fa2e648a34f43266a9ba2ecd8dac615d3f90a3ba6c891928f24e466d8693530c48d9a5190a8dc3502050cd5294bc85479324198653b34918188da8d4b4bd1308a2a8ea32b3552ad)))
(br 143
(br 141 (k 4 8 0xa2a9a44af4cd3550d1212a67aa29ab41) (br 161 (k 6 13 0x1aa66a6c6ad2cab09e9570d3b89e434aba994b68a428b966a71632aaad43e1a6690f6aa242ad4b869aa93) (br 145 (k 6 13 0x65d4d4756d591622f549bcd2c5157b868e6669aa18664c34d12cd4e29b0d355514951229aa2c35493fcbc52d6986aaa162a7a5ea5c3517a29455ea3b412aaa3a8b2922f39) (br 173 (k 4 10 0x5361a47692b4cbd4759d4125ea0d4d39) (br 177 (k 5 8 0x2974d5442b34b86d151d21a8ecf42f67aa3a8a6aca539) (k 7 15 0x18b24a66b2c2f4d52ae8ab4dbca0c3c21aa6dc4d73251d978a2c952159d71a39175351d51e7a27ab4c3521514d547682494cd9cd2c324ad53d51334d551c35e1a5e9ab454765e45d1151c8ba22a3d4e7a43e529cdeca2a5ea088ba9e399af2f0ad86a3b414e69773))))))
(br 148 (br 73 (k 5 11 0x1032dea78cb9ba2ea1a1e146ad429434dcab46c344a9164de1b2512346d96d5) (k 8 15 0x12ecb11f1b2ac4d90355a3646d964304aaf5ae8795340ca7cd5635b13d9aa8a2f4b12ce4a22c5b2ac9b66a3a2b5ab470b12ce4a1bd0f9a90f86a3a32cb72b456ac59a2cdaa570b39289b22ccb8699a6a8ad215254342055a4db3466996d5449844950d568b732cb3aaa1e6b89c9ae5f5bc246de6f1aa86cbc86c3d626b09e9a287dd4ad215255e95b868ad26d9a6a93d254a134468967251365b91665c3456b34d5589d432d1b3556e2b4d15585692a509a235e4abd13768996cd3550d21b0f24a50a1a5bcbd627f1a22a4b13249e94658941195854965ead43c28d2f0f54156a144595687a361a8e8ad2c4254b15690a9b22c56aac55b2d9a21aa1ac4aaa1a90add252cdaaa7)) (br 158 (k 7 11 0x12f58c6b946a3a72bd1378ba261fc5f8dab4a51375152f5e94a59a432511b4955556ac69ca8ecd25eb1a8e56d0645c50e2f0d56a720a9869569bb342a66e8ba06515032ae86ad8e92192a9c8b91a9096252a4a93) (br 73 (k 4 8 0xa51a29092525451a14a52361a32daab1) (br 88 (k 7 15 0x1376891659ab453d6d525439196f5254150e3646e6e9092353d4b2ab3792c34435962b52f59b544bd435b54d4955aaaa72cd11b4dda25990f08a90c6c9ad35370bc967534864b455e93746d4a21eab46d9a21e8da829ba46a2a4aaaab43794597acdab4719a125a3aaab332daa4861b65055a6ead689164dd4535d7a2ad9a32daa48d0f50d374961b5b) (k 4 6 0x2b51d26e40d212430f55b3490966d5)))))))
(br 144
(br 102
(k 8 15 0x51ca945d0d0fe44cf446e4aa7a2f1f1570b12a86ca44485598e06162778b91f43c47a1a8fa5255929464894e946b73243896e518559cd32c34a844d1d5147d290a3a263ac65aaa2a1a94ac45ba3aab4585bb55452549a9f4a6b128954a9c244a984f9ba46b730c43ce64953555a6e8dac4892768e29a9cd54752ab4505a9522335948a5a447543d3958caaa1b2b21a9ad0c25d3b1b8f8a7c7c928eab12f616d1)
(br 106 (br 92 (k 6 12 0x41c3535474204bd87e0495a3b4b40c94d7424e82506ba3ea4a8b9e44194e8ea5c26c7967a52254ab26c99588b32ae164b9b4a08a38c341679418fa1623b0b2563b11a5b52c9b53a2ea9) (br 83 (k 6 11 0x2cc9925c8d1fca5302a58fe4bac44a90252adc2dd2a4c96267a4416e289a53d4a8b743ccb8ca744a8955b99e4d99607e9892f0d53562a9) (k 7 15 0x3025ea96b1274a90de264ab25d623a879434b1234ab6788b548995a47912e8194f15d2f47ec7194eacc52c912a56247d3d4653a2c4b73f94f4fc92a1a94a32435193691d4ac75549193cb3c95c7c3692e4f45d1b50d54ac412c7520cde47c834b96e9e88358e329d59a541e4a967885c653a8f14b2a5623f93a55433d2aa906f4a9331d11f33d2a8ca75669b))) (br 94 (k 7 13 0x32db1125751a33909e22c919c92f2506ba7a8e434de51e7e05d1c5395cb0c8b2cd1e3fcf49e9965885751c7f5c8b99a935688571ac7f868d121a951d43468e3fcd513291a28b925c9a7e344c38dac62dd93a18cea9b0d1aeaa99325a594b58d434ae722aa9aa24752c5531f1568687d2a682aea2e11eb3459a221a54a2e8a514758e859a9f4b1571f28eb5ac64b0b) (br 142 (k 7 14 0x19e9512ab90c34a8cac9344549f45b84d67a85a927d085ea5892ea92955490b0f246a8226a1a1ad1428c793ad941d4b759952ba9953506a9e95d30cba8ba5572324b912b5c996559672915659c2da29d) (br 154 (k 3 5 0x163474f45cb3d1f) (br 146 (k 7 15 0x9546d0b21668a235133c5ca16539926796e5892b23d3754d3144c2ad538f8de7928d665745533e1a5348d1922cc352221a3cacc8fadc86ac51642c86a9b1f2c5a22823291a235723ca32b11566597295c2c58a4c51d0b4ad6658b3cdaa5) (k 8 14 0x32c85b442e4cb22c414e89d2a9a3450aaca465c7d0b515a2458c92c54e652ea2e622388b2a22b93441a5625c9c53a7527a2c49d329652c50b3a9f46188599e53aa416f4130e566ba1eb92522a4c353e3e67b269a1626594f4d32712184619ae65aa49d0a953966c4aea3e986c914511453a0ad6aeaea2c4cf618fab92e9191b48ca74e2951ae878a0a9f1f48c35d665cc2c64cf4acb3351a690b4f46b8fa4594e68d34925054f1730b33d3d544ba256b8ac6b3162cb054cad66cf21eab23eb71a253b271233d1f17264a9c85b4622a5)))))))
(br 129
(br 88
(k 6 13 0x51e629ba521568dab66acd19a5c966d519b3d4e45696e053e4572b3ab2a4d453da28d75d552167514892f14f293459b0d)
(br 103 (k 7 13 0x2651e53ae4ab17250922b33244bd3d5153a2ce721673d52d134bd524bd4b48ab45c9926194e152a2cf58359d2f1fc6b56853ae4ad42c3454854c75294351959b548ea5286a320df4f2329945c428ee4351947b0c1dd22429294ad4b54a9c8356992cd) (br 83 (k 7 13 0x9d13c429666b1e456d2c950b956cf44fd238e8ad285119ea6acd11d5459b3111315b2f1862eb1e6496ecd8e8cd9ea6b29226252bdb56ab22d6b1865bd6d9a334832acb32e466ab5399ec6488a7aa8a9421d3a5655215a5bcfd436688b2ad2b97951186cd13b451e430ccd569665baa67b0d) (br 73 (k 5 10 0x1722eb0d54a8a955653509d5c9565b8618d69d4e55b3d294d5) (br 78 (br 134 (k 5 10 0x2e65e3c90eacd74a91a2cd0c35048ba8892ab99a3fa8b3d) (br 136 (k 3 5 0x5153d56b34d5) (br 148 (k 5 15 0x1174ad3fae8f243952a2a72234b997a7b1d4d46191d2ada28bb34389428ca2ed5) (k 4 7 0xad2e4d7172a4ac22e6a266c748b9451fe3b39)))) (k 4 6 0x345530d2f51915a50936cd))))))
(br 156 (k 6 14 0xb1091c6d0b68b34814f48b45cb323e6699e5e91724d35344cf8dc74346372909ea164999f198dc943459b11) (br 141 (br 140 (k 5 8 0x43430d255ea1a4950d68d1412386b0d255693213b1f42da2cd) (br 146 (k 5 9 0x16242d4ba294b4fd495163eae99f0d24667a1664a3acd) (br 148 (k 5 7 0x12b5249599ec318650a16bd2eaa2a7a66c5c2ea9d2a52a66a8ad1) (br 152 (k 3 5 0xa93353d28a66b3d1f) (k 7 15 0x95d043366ad145cb8cdd23047cd57526a52a2e61a575114b5d4ea8a11ead66cf43266f0b1455453d33466b466a135594d5aca969ed4457d53aca9745a0c7c4e9622c545256a926a8589b8bb355a48ca8a8abacd4cd878cd64b3c12ac345cd52644fd3a47aa49f91f453367a2a3355142e66b5d27b2b45c9ec348b9924cb359f1d))))) (br 140 (k 6 11 0x282a1a3b0d4d4bd08fc36a74523e6595368962ad97a4d61a29d25156d12f65256d9ecd067962bca52cd9a8b16057b13) (k 8 15 0xd14c454916bdcd53f47c6897b291239a916cf28aa48a0aa6561532b9aa6253d45151548a9a2adf5960c4add44289b32d52c09354feeab10cb9a93595a7ea4a3acd8f8c3344cb4aca7a56505234aeba9d29e2aea6ad895345591e4b19595597895554d5aeaa4a7855936a7346a61873f95b365214eb925e51ab4c918656d295cd7575152558a31acb1568ab12ac2aeac329cb15cd445392330297abb2b619174526295a462a54e298c2379354c4facd67c346897a4fd2b5151f0b148d461b25056a62cd4755212b92b34a1c75a311)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, true), (90, true), (132, false), (138, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, true), (90, false), (87, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 0 := hmem (88, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, true), (90, false), (87, false), (96, false), (111, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, false), (127, false), (131, true), (112, true), (90, false), (87, false), (96, false), (111, false), (108, false), (105, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1.main
