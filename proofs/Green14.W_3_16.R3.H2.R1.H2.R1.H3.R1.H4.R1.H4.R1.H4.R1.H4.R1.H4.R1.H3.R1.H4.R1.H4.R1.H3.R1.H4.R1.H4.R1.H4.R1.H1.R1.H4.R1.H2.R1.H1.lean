import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1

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
    ClosedState 116 238 (0x20000040084000000000000000000000000000, 0x493c760000000000000000000000000000) := by
  exact (br 109
(br 88
(br 87 (br 83 (k 3 4 0x571871b3fcd5) (k 7 15 0x126529423253a48875355327d07d247314ecff9486f45cc38c8c130d32952761562bd0ccd93937325fe8928a61a62939fe8d8635583f9763ea66d1aaa952946b22433a74e65153153cff49afc8c8e6b1a4e7f9278b8b52dcff2761e9b)) (br 93 (k 6 13 0x2728dd54b350c9ccc53b232a8a729091b98a9424c913e8ba9555146d42569251f506cd0672dc970fe5e49cde2de1e1cc57204fe23837c6d4f49ca62bea389797c6d0f2f8d6c3) (br 102 (k 7 13 0xff286c9ac63986b8887392853d8d438594591cfc649257fa328bccca29921546716c972873f559fe9bc9c9c86745ca903d63ec663e7e73948ba9cea62b85b92e4d987293244c54f94c450219661a5f2932539465ff0f08ca52675587761890b0d2e25d6e2b4ff16d4f1b) (br 96 (k 6 12 0x1568ac64c94ec998b32ac7752d2e4464e92a322fc978da1eff21e358734196e5989da42b320d2ec3) (k 7 15 0x4a4994e4d5324192889fd7e5b96643d06c30c987a6ca50ab2fca78da4e92a1627e1e264810fe9528414c998da1e33a4d8649c98c3d3652ad49091264a329112120ca12549b619920eec35aa5c43d1b98a426488b8cf2724e97129206630f4d88bc9d0f9d88d9f4b54ed1752929037b2e9e4cad65a9aa9c99299c3c2fe5264c6c5149594927a3c65fea9)))))
(br 96
(br 97 (br 93 (k 4 6 0x252ad0c98d91739a84af10f419ae9d) (k 6 15 0x3fc3fd0f5095a5995f291fe284ad2bcb594d942b4af8d94b87d4463d6c94cf54715a5b95e24cd715126579fc44541a489524ca12b4b72cc6b20e522cc834c8ad1fd929d)) (br 127 (br 133 (k 5 12 0x9d2b4a963a1e9393ecb25c25c9399b5cbf1274fce650d2743d2eb3) (k 7 15 0x11109f21ecb35cbf2bd26505433f89fa8aa0d0cd643d67291254652629aa659d6cb5a9e5aa4a2d4af8d94b87d4446d0f44652495532ceb64a52543ea29d286b9aa7472924e91296a6a2931198952648a5a9e9bc465293a4a2ccaf87830ca5312a60b33)) (br 87 (k 6 14 0xd714c7354d230e6b30c639966919ac6b97e91a24598c73361e558a0cc4cd8da4c35e663797e59849c6ed6c386bc6e82a79335ae1e506462364a126d748c5325248ace2ebb) (br 102 (k 6 10 0xad1264892e24c8d50aec4a4734dd1b4c952b71265495acb1331cca61cca94ca7c999764fd2f8da2eab) (br 107 (k 7 15 0x27c9332c4f9fcb753c5b2fc672be3f87b5faecafb1e30eafccc4fa79769726ead87b1fc59a7d4f2fe1642e0a8c8bf5d9338a921415154ec9c5154f94a228ca4e99c5c25e6665a86438549cd335fa5f1b13314d6e658bb18d2e3d90ea98bb0f69d5984baa6b32eca9142d514f94a75270f) (k 7 14 0x5063687d25190bb46d93418bbb18c60cf0b2ecab59a861fc64ac2a0a33170a15d93e4b9bc3392e3f956990c5a4912b5488bb1193a8fe44976912f949264c910629aa6a1a1cd21ac7f2ec13d66c9996a9ac70b2c73d22a5d86f9986f2661691398b2b1459c2c9893254a428cc543149d598fe5096a55a44fb27))))))
(br 100
(br 93 (k 6 8 0x4f62e5048ba855f454ec9693a8d93d56d15438928aa4bacd5f27142275063b88d9754ec32363b90646d4ecd) (br 99 (k 5 11 0xaf2fc3588348f06446caa8ab6a3a74931fe5fa4f0b17e54acf15) (br 102 (k 5 8 0x9aa42af2369315315111285215791b3fd2e3fa9c9095b0b) (k 7 15 0x29c9343c45533136419670b10f4bdae93549cc22e29a469b20d526592635c5517c7d21c9b2954e1aea929d7e0f68aa9d867f09f52942538c556d4742ca7455529122e85a4230d4e5093e35c9b3fd11569414851946c85c9d3b232ff12685a66a5455529726a92853d4594c3d1b499171fe9d9ac8da42d726d3a22292bfd1701b35c932252e54c6d4e122a8b5d214ed275162aaf))))
(br 136
(br 72
(br 140 (k 2 2 0x334af) (br 76 (k 4 8 0xab14962a168aa72b50a4c9d7e61a74af) (br 156 (k 5 9 0x6199a5d96d4eccc49cff30ccd99d95511aac526315) (br 60 (k 4 10 0x49d315a95b1529c9d1315a92f0b33599) (k 6 15 0x1fe9d25caf33462a165391b545760bbad92a558fe4fc9d4f3fd3a19d9a5792416b3362861b5d55315318aa16691338daa25a8c5b1a9e4d935354516253a7f95e89)))))
(br 68 (k 5 9 0x1154ccbb12750abc628fa2bd42ff0a712fb1aa28daec972bd42d7) (br 64 (k 6 15 0x5a9516689b3fd3b4927e8da42a88ff26d3b2925285a62669e415362cc5ae1ae41aac9f26cc30feb742cad6690b24c836394e2da3eb0cc74ea6519) (br 60 (k 5 7 0x16aa115a4b96aa716d94a744c99a4b8b5335276393b0b19a5f93b15) (br 56 (k 5 9 0x6b9fe3e951b6a63292633917119a34a556a578c349c6d4ea6519) (br 76 (br 78 (k 5 11 0x1fe591a47321c7d53c63abd271b46195e2bcb730cfb49) (k 6 15 0xfec313162b5c4a6639521e93e042dc9f2853394a6e8d9fe4cc7f49d565694ecd0ff1cd5314f1b2ad9a9719a5a9665fa2a2847535cb32fd4eaf13149d8a8a84b66293ad4ad2fe16c7)) (k 6 10 0x31442d312499a31466cf50b34d242bdae654909ae69618569a45d66861d46da25c9d31caf7f9694fd1b2be6329252276da3fd372acbb24cc566a6339)))))))
(br 140 (k 7 12 0xb726625caf4cd27a091b988e2cd04faaca52fd8a14a40b15268ab1cb8a92b096346e822bb312729fd04bbad94e5054f2eca7a390f49caf3366621e8bb1cb32364ce625c502c522457a9c4155ebb94905354998aaa46688db1462ccc2c68dd04a54158b6510246934894555291) (k 7 15 0xaea9f0f48cab92e30e79167634fc9d8790f8a9338b93f14f2f2fe36d709b2761e5dcec27f3328ac7858994cc67878798b865a4ca78db3487a2a918998babc99893574a74ce362d50f4c8aea671b82859c3c9717ec74ce16ff1396666654c9d24e98b1c638d754b541774f6bca61627e9ba5ea3aeed70a131652cd4c6364a62b21))))))
(br 85
(br 139
(br 136 (br 147 (k 6 11 0x15d8ca9a5ca6a2fccda48cd9cccc2b563998fe37d4bcbb1ad90b35fafe6f95f5b1656255357e92aa9b315) (br 107 (k 5 11 0x13950ec657a7aafa5e5faeca18ce5f997330535797f1b) (k 7 15 0x53aec7f17c8b31c4bd7f50d7645c7d33136df2bcba93657e362fc9b5793309f47d7699a367729c9bb18c34cc62acecea3f63d48a1315154a51f22a52d538f93763cf8d94a4a1244b94672a22c52d57b9b46a199caf1294d63e22d4e4dd8f16172af5d51b11b3b94e4dd8f02cd))) (br 148 (k 7 13 0x58d8c2ccbb97a7a5fa66c125e9297e9ac6c4cd8233a364d5412045397f91466c60a934a8446cee359968111f49ac6dacd2c62fc7f8d93a9b06b2e5269aabc50d9308124ec72f5d95e9992f8db5c60b2a3a996334bf52c5fa92b0d8cd79aafac3) (br 140 (k 6 10 0x4bca28b1938a52c59a6bccc8288124ca5b2893c6b642fd2f6292f59d6c33b6ecf8cd3f9164baf6639bf1f) (k 7 15 0xaf4b496c7c96cf482824e0b49c0828b43499a8a4a6a4aa854a13dc0aeb35625654082060b496254dc88b1a8a9dcd49953419cc240c1482932529459ace6e208dcd505266e25c4995354349b48a4cd42bd3ba4c154db0b643366a23f355c8b949ac4968a299a7f4bcaf37d4a1bea5d99273143ba86cd35caf2ff1e33485c9d459a835b34af25ed749d0417ec7afb27514c32bd3b24e82c1))))
(br 133
(br 111 (k 7 14 0x5dac431cbf88a65492246592a5f9766aaa44d49953440c459a5d9aa54ae440a6a5b8cd8888b2dcc77f84fca94fb34bb2fd732909b1ad8e40c5354d431cc445725ba0c6395a5b9ac94c7d9a26cad2e45347ca917c8b254bb5896316e9b49cb95fb642c4b99d88b4fe4e2c66321) (br 146 (k 6 11 0x90b072740c40cb393dfc525c249ccd35ce1a09b22eee162c40cee5249cff5f16663a06bf1c25ca52ff) (br 153 (k 7 15 0x1471ae70a4f571ec3de9c6732c35cd9338b6b5c17dae70d8d7749eaea184b97d2965d7ca1931384106cdabd8d2732d3f8f14339a4e658cbaf9fc9394740d5f58cd7a1845b5ca52e56e65afc196e1334b9bb881ae4cd38716334e12e6c618265b84a1aae5bae427e525cb34e73f1435f929364bf2e56226b1151541304a9384a1ca59a50e7aff) (br 160 (k 7 15 0x24cb713baf9fe166ff2fc9fbdb1c5b8bf638cd54d29222c7af93d61d672fdff631fe4ed5f1fcff398cb3fc4f8bb22d7f634ec3d8a665ac6e1d7c4f97fafae69de0d062fc5f9fe65d7d6622ccb57cbf2dea7270339ccc73bb265397e31d9618e609cc8b29ccb2996e0ff6297e6099c532dccb4187720c5f14cb732c5be4d262dc6098e5f96e6732d673f0afa7e67d3b262235f51e8703) (k 8 14 0x4fd6313a9f9fe5fc0cb190681aec4c9122cd7254a521524c98233573311125cc44315525c9132123e7fa7e5dca70e18a4c9825ccc444973111525c91262c85295277e1ff871965ba873f58c3faec90a9327242a4c0f621ff933274354d632ec90c0f46b50b1a7ea916299989314d6a20ff35d479ea62e1456920c150b2255d27b9ad2992249aa7b8917e9ed26221c25ad8d751c2c11825aa241f6c63551660aa444983699087fa2c5498270b1c972fec99ae5baec9fd5e522ec596529ab346b2228aa6a94afc7f932b1415b35d)))))
(br 129
(br 138 (k 7 15 0x51c4c9129cb84708e1a3d7d65147516e22a53970cec51e76d517e4bcafb5aba51e6661c14365492a66244aa270a73350b1d24993659a57a720cdb8b06b5b65895a5395253551e62448a5aa36962539225c311) (br 144 (k 6 12 0x14f3b12c8124d111c22bc9f458a92256a49e826189f53a5e6fd1c70a63510bf938af7086fd1e6333) (br 146 (k 3 4 0x99c147f941a8a6719) (br 140 (k 6 10 0x66a8a4a9aab14c488aca416bac5282414a52c6cad90a2a7698ac6ce53511295bd5059a4c498d060b470a524f45a0aca6a96582857682a4c9ca1b1e93aaea3cc62333) (br 147 (k 5 6 0x13131451e8261b642e549998994ccc36c86cc14629b2cd2c68f11) (br 136 (k 7 15 0x62a86d9524aeae4334c3274c7a38c331ca4b367a17f5516762f0a3397e499ac53933436c83aa9c7d28e53b0cb56295d1beb9224b5a86a3a6e6fd24a198ad94e666ff1822d58a172a4cf462b65516686c8bf8329cbb61d8c5393751d7633666e109ae6572d4b129c9494e66627e9560d414bd712aa6d4d5b231c6cd868f31) (k 5 8 0x50e82a896b30e6ad92a2b9162a8b84a69c24f4d99aa8331)))))))
(br 127
(br 141
(br 99 (k 6 15 0x2a499545474f4c50c54f4d916cadb2e9fabf4d21db34985322d9d1b260d547db1d046c952989c36b182b549451e825aa4b4304ea0c9b6c88f936d950982c3) (br 84 (k 5 10 0x2c420eb6a3927415ac608a24c57242ccc20d8a5f9829919a609268b0cd264d74ce525c9c2b5) (br 64 (k 3 6 0x9d244cd2d4971068b) (br 59 (k 5 9 0x3394270b349d2d49714e334b530453998cd4648936498a3ebf4989d41866ccd1f2c6b11fd868b) (br 54 (k 5 9 0x21c9127461abc97131264e15f96e4cd826b8bf35d868b) (br 49 (k 4 6 0x30cc1132449226c9c295) (k 7 15 0x36526a74cc49a66bf266d719a5ba0c2751f1fd065f9aec31161cc8b5093a709124896213253afc5393ac514ec36c8c530d5e384915a92e9508b1ae5244ad28c8a730c2fcaf2c702a58bf4296e66a2db27089330d3314ca760972450c24c98618258a3e98acebf224a114c831864b99a5bb5d164f)))))))
(br 146 (k 4 6 0x2bd2731c459662258e6fa4f19) (br 143 (k 7 15 0x61c3db0c111306c659d74419278752d3216e20489aea0c932cd164c5392a4e15a8b1b64b1a84c152d86c730e6194330e96972722929aa62c15d6baca8b3c38cd3058718cb3458c72fc971fc8b6196b2714d515356c8c1a4949224a8abaa6a6ad92e6222fccd9c8bf304e12c505272a4c466333) (br 130 (k 5 11 0x94a8f3f0c16293ab2a8e6c986c749c9994e29c83364bf35cc3458972bd2a49d663152930d8f11) (br 147 (k 4 5 0x1624cd8a254c76cc453d) (k 7 15 0x2fc94862d6d47a0cfc51e821064fb149d4c9826c986c716233652df1066b9332bd7e0cf3319aaf1869737d2a2bd4b37c9722c9e2fc5792e6fa54c62bcdf32c419ae8b3689719a6b9335f9868b3b8c530cdf25c8b1fd0250c9f9becb95f632d65fb9e33b4ea189ed0c679f9bf334f93325cdf59859a749306bc1b2ea38991ac8b49b645ad32264895ab158f11))))))
(br 141
(br 99 (k 7 14 0x8749ed6aec7c9b4bcaf0a65da3f431c23056b3e8d9384af4588cb35313853292a0c3e931385772bd322fc53458e15aa4a93083254ad2863e8a8ea285195d88fa62836c84e9766c8f71f1fcaf4bc8e1328319c8725ca623e9fa5a978ce3fb65151c2bb3b936c3) (br 84 (k 7 15 0x989c2449af351af4714d48537b99294d6c6485194c6a6a19275d2aa2864e708d94a53f9887354dae57e8625f3d3655b54d4750c524c5552a6d72bf432293f4bca651ca3ca4fb4109b6295e6a96e5f8e141922314b7274bf6ba6427ed79dd8fbb85c99f3eb18fe465318f8e12e4cd4c444d8d7e59d5f51d3f224bf2655e2425333466a7b3f2fd1f6bccc4a63e4a5419f89b2636335ce1978feb5) (br 74 (k 7 14 0x2742bc9d8c91993a8a248c394ac493a245799a25e57b5ccd49e22446625885896e5799b915eccb94a844453164488ca59a588b15aa642655e4d8af528af4fd2f2664cafdae9388126653dec445163094e4ca5e94a82731164c94e47668d3c7d3f28ebf50d2d28697aecaf61b64588d532d3a274b11c893a76924c912e1) (br 69 (br 108 (k 6 12 0xc55f8c3a5363515778f9779fb342fe3e5148162942c318a50abc9f8ce47e0a2f90557a5a30c734457ed7129b8a9217f6b504c39a8b5a8261cd56331) (br 68 (k 4 7 0x11917e41a3e50b845da7e5b96a1cd055797ed7) (br 76 (k 4 8 0x4197f1f55441cc4a10936697e52b14d7) (k 7 15 0x4c4d7484bda846b942e102d63e9f97ed73353149e224093d484c351449e2290b358226250aec9d24dc349081668cd98a8a0c38fb35424847f20d3f08ebf1065fc7dc220d5e17ee12bc922bcbf6bca4484cd60902348cd515274c56319)))) (k 4 8 0x4156360692cd38451e3e97b5d31)))))
(br 143
(br 130 (br 153 (k 5 12 0x4c53d17270a7ab88e133531a48b9889b2a2d348cd943f92e6589732c9f29d4c70a2335) (br 83 (k 3 4 0x951fc8b2d641986bb) (k 6 15 0x33b32c3aec7f2a4974fcc716e2628324cc5d8d7b1194195d4d53b4f555b1c9cb331c4d64f53b5b0e8b1159f91993893c4463c646bca6ba9907352d2e5d8fe15a5de147d63893a7f6b69d16c3))) (br 136 (br 147 (k 6 15 0x2e438692c49128c9326c91936499cc89da99aa9509dbe9b2609aaa9acc266bb25d3f274fa275324e56a9f0cd6f8d961b1c4fd4741ae6999332aaa5d8efa3359b2fd8e34f6b37ea68b) (br 107 (k 4 7 0x3344cc674aaec338f65ba2c9712f3f) (br 112 (k 5 8 0x27d2f1864c96ac75ec61d6a61d2d3f163a48d59c97333) (k 7 15 0xc12644cdb46c944639163b2446f8fe7d18f43296bda661328cdf462a6b29296639bf53b195348529132c7cf8d9464b1ca72a18e19cb745d8d7b292a3b7ca4a526cd2c8cccc94cff164e52126a90ea4535356cad29c9c46c93260e4519c0b34c5aa650c7d1b28caa6cdb19aaa509f669be59ae45f9aa0fb632c69fa0c932c78354d33669532cd0e62d533554a4cc5890eb35c8513047d2fd8731)))) (k 6 10 0xb54cd52384d54ccc54926b391394cdc26ac84187319ab129c932d92529d8bbb1af630d7b6385ba8f4d59529355be143a3d34d593a6719)))
(br 138 (k 6 15 0xe1305215256536490a62a59332d55d1a48130692575335251212a66d25554c9556cc444498230489a49526c9c3351324c5526cc14526433b13330e0b19) (k 8 13 0x4d5393848297e1ab832a6496870518a5db368e163656c9054ecb3ad82bcc3588b166d04a3aa7651475fb1e57c16671929a54c4fcce0a0a0d0d318cd1d6210699972a49874762a7b2115540a9217e255124c8af62d24a0a86ababa596931926a37cda3b89d31567390d72fcdf4f966b9998aea64df30c5f9be57ccdb24642fc95a498944a325caec50cc3b4a324c97256ac44ccc3a498ec52666f986d9a38bf4dc5335c5fb3ebfabe6fa7e950fe7720462aceb711))))))))
(br 101
(br 140
(br 100 (k 5 9 0x176b328a52b5abad0c54b148fa468dc846296690a1c619febf) (br 88 (br 89 (k 5 8 0x2232713e4cd524893aa515b6fa3e93bfc255bec317687) (k 7 15 0x1752524fd15054549994e439fed514a1873b27e8a6684e98727a99338d8cd949aa7fc7c37e4e6199a7f8a937d055151514a7f94ed59888ba0c41a424fcc4356626d4cf8229ea0a4a8b9bf5f19a6d4cf5e591766f8ff19a7fe1571574df1b63e2ecdf408ff54a428be746f976296428b99a33552274d54fd0c9088da954549c6fbfd52152814dd533fd1b485223fd1727d9a3fd82c5)) (k 6 11 0x22e4d93e5d95acd2fc99a2a294d514793a774190a5211b6293a44a94ff8289896f05234a5668a55faa44c622a08d73fcc3829112b5052a48d668ff153315fa42c1)))
(br 100
(br 95 (k 6 10 0x1365685ba749b13aad618bb7091f29d6349dfe8b0bb4550b29dc224f1b47d4a7faa450e4e4dd27709fe9f) (br 144 (k 5 8 0x48d291be6b9415f4d59392970c2ca6936439c2274df1cd866bc4430ec71b) (k 7 15 0x26670d25414a494a2270aec47e923695261b7c70b044f8a5a9c9727cad609291fe939ae811c4c14e49c8b2e1548a96f93d1f4c554543ba8c137c4f6529caa6ce790bacd516126399868ba482229d569825d98a8b2c8a7304972ecda14e4b9771b48c9ea3f174085d98c5320d3e222bb59a1c939867f93f45e3649c0df50ac29d45966c33fe72a8847d164f967270ea59bfe223fc8b98245d454eb0e52b1)))
(br 84
(br 112 (k 8 12 0x10f45485a5227d0f4fe2a1271b48c1aab194c3c59c55175d08963976415472ed1545863a0d4937d3c96a6a22c4fd2d0f46e524f6924a67227294d2e3f1713d8da468b91b48523948a7d8d274fe1741296b1aae398fe4551f4e52957d4987a7ea725a4fe824dd1b908d55051b9890519f8f9ae9fc6ca5c3e924b5414849eb1a96a4349dc9832168bd9d052374120b49cc84fac48aa2e45a36cd23685afc8aaa74b4865245d0f274b09aaa9e1d6347e7333) (br 96 (k 5 8 0x18b2925349504498934d502107294856222d1746b347d0934d50219a9eca51ad7) (br 148 (k 7 15 0x16249c3d1b48c8798e6f82c49b5a94f0f4ccdfb191758d054586296a812dd4748d1f485159f9a32624696262945218db349f93b3b10fa7a964ea7e8d91b458432753f46d4e2bb5f1623d902c55a8499631b42e822c5beff21e8fa368b88dd748dc5d419e822f4b34a4c98a352a1268127c8d668d546c9f45642d7) (k 6 12 0x136d549d2347c85a9b4554c9ea169da468fbfca29aa7fc146ac54afa827fc6c6aa668f89d14ab891a82b1d6116a9994ed5858d54162a4c63721))))
(br 112
(br 156 (k 6 14 0xb129d3a9f4845290a569421a4a11c434ac5214a4294e8f28b1769fa4e0929d458f2b309d5897e90a443fd1690a2ecd0bb5093a47d4ac7) (br 148 (k 7 15 0x4ec6c2ce951dc9f2c53b0f13e5053a909fc53906598895693e1cc610d244a553d0e630892b148490c553a8b15a43a42850ad4991a2b56e4d9424cd629093343e2e4c4ee4093ecd0ad2dca726ca12751621ccd40a4243d334f92159aec19aa12dc9f21d21355762ed174e8bb275665f982c7) (br 164 (br 78 (k 5 8 0x509673d0c730cd30520a529ab210a0aecc352e0a9ea4249) (k 6 15 0x934f4a714a236a2a6ea527cb214b534dd1b448d2485226a88b2cd5a1163aa7a18b030550aec5fa7a4aa423fd3e59b04112a52857685982c7)) (br 68 (k 6 13 0x22ca745d251168ba9e929b45750442d3d47ea62ecc7335265cf921f46129e875f1422ca3e832d24092a488c12858e66b42504da2bee4574a745d25d08ae23f635cebe41ea492a42a0e6533) (k 7 15 0xa120485234ad27cb08e24689550a7440b3427ebe36906c113a5f982c721e3fa36458a76088fa4c7f2758e790a75053a638a75d864574a745cc3d09311e4da54d4330cb3af8a45862e538cd61a823915a5093a6698e31c8b304f249)))))
(br 96 (k 8 15 0x1354146354798a5aa6aa31148446d17a08a6c7d1731c98d6d0b8893d909a48287d1fe82e26821f56d35c9108262bfe22890699a88d8aec6e6263a6e7fd2cbf15a5093ecd1873d8889398666c453b9088144531334ff27b1b2629330e834928659887976568fe8127526495174cd1a4f85895a32a2c9514e8b9169f116568fa23562816695f1030f14eb348453c5221a8f1f48ca7a3f176195d2cc45a362c74f494cd8798e59d7c63966c5141a597e59d25ff29) (br 88 (k 7 13 0x2be8bcd54d4b43fd456f91b454955a99b312aa968df2d4cd9898a592624ed4451d8342e228bd044e90bb09aa9ba3721133594c547e4e669057f85ab54ff9891f90ce48d8b522c9137d393fe22890ee8b87f4a94b26659c5445ce53a45dbe1118f93f47e368b45c50d029998a41a7d9a11659d7cdf13ecd16348d16b50e66f8f259b144e53a837f9313349d13e4a9175ab153729) (br 72 (k 6 13 0x8ba3622eafd2cbf4864e6b8814dcb1a4293c6d9a334b337dfe4856710e4f97e90c9cff44c4422b1b354ff88cc4274d53fe2339) (k 7 15 0x585355548ac8490a26236908988d442262282d04a0a2a829276a88bd855346c23e8757e9657e432713746d76d73fc6296a8a95a3f94d4dd2127d7627d4ecd88a8b490c30a52358ecd3fe233910533692908b2444f21ff119ccc42d53937dfe296b6a729d25cdf619ae0feb511b54526bb29c56a7d9a236d711b5d91546d6acd30e4329))))))))
(br 97
(br 99
(br 108 (br 77 (k 6 11 0x9ec3d27495154648791b43e96790fe3fd154ed4535cbc525391b452cd542a08b3264a5888e3050d61ad4a5092f43c7f5db3495) (br 89 (k 6 11 0x93093514ba27cf4429164195e4e9266b26a8ca822665288a540ee7b06d830ad2624cd6ad9178fcbc97a2e9f8a7a4d3b1ae1e56e4e445492863f05) (br 59 (k 6 13 0x1234552642902a125c9520c2847f498a14a92ebb1264192eb91154154245926b71424191b22d6e99) (br 65 (k 5 15 0x3041d4816090a3d88a6f99a9525c992742644582898a64af66adc1d50550aec1e4815093ab9) (k 5 8 0x2ec712e44596ea112a578e2116a50cebb2dcaf50817a6293285726b))))) (br 93 (k 7 14 0xa4c444549d546233916325d7753d3188ca42757559d4b3593544481438ba4a525909214c60ab908d4d88d9372f484cd1166b5089b1ad4a21c9b062239ad3ac90f63788e389164bd3d485054180ce5d978d6b399a82a0c37a0a8b5087111c4190a338eea1469260ce5b87f2f25e66a0b0f1fd36e1) (br 138 (k 6 10 0x20c64a6c8bacc26519325665ed1b4191932536931028c8594a5c245c93649ac484ad948b5334ad9ca924c890ca549608514bd171c293335927509b20caf709927f) (k 8 15 0x20a439028b9331150441b84c10f235b25211052b936418a159c829c2b3ad8972e4b72bc9790f45e964951982a42b30b52e4b3879fe9b25eaf9fece966919dd262964bd7b49c3d25172929830546497a9666c5d213590f264c9495233fc608ef1b48460c14ea06bb3a869d3fca448d210fe5ac6e53470962ccc925cf61d8952b4c94590e2383d876438bf631275c9431b22d061ec8b0b75094a4b32413c572dd0f3d92d1588645acc4e93f5b966834988b294b72cc648867b20c07d0f14affa5916933585aca5515249d32521166e13a8772d4a507764982ad0732fae45696a4a94a6b08b4c93a444b94c4c156a0cff1f))))
(br 74
(br 148
(br 112 (k 6 12 0x3897e4d95a539627f0e22990a730852b5263596216e389a473454854ea2c3fa6652e1e45b045094ecd22a4be1e8ba36af) (br 108 (k 6 10 0xa1116991ec509c49d0bb2cce61ef22918dc5993a388f66b07d5156d608af4ce249aa8f3b1322cd0285) (br 76 (k 5 10 0x7f2fc8b2b4a10fec11ae4c5628ab02b68326099ab5073455622c622af) (br 96 (k 5 10 0x8b2ec1e8e2a09cc1490f45d21b09333bd3d4716750e365d96d3361e335458bdeca2a2b23162b5) (br 88 (br 86 (k 4 6 0x20d3abb1fc1f96e98a2d1b) (k 6 15 0x3a8d34b455169d1fc8d9024eaecaf25c3f9164b89d5d95e71176458bb4553a4b8d43fe9e15e8a97659c88e63f15e5d96e4923653)) (k 5 11 0xb199b1b51d23454274b32bce25b90a4d4728288b2bd052891b11))))))
(br 108 (br 141 (k 7 14 0x44571415412747120a47d8325f51454e629d5b0f67f26c8b2ef4e4154123e5dc472222ef7a30a7284ad8f6eba974e29c99284ba579415344ec472214a5d30419114712777a370af29c5794e5d178a6294f64c905174990c9494474a2953551e9a4ee2420ac114c71264e61ff4d41541133112221bc88afbdd54205055397685) (k 7 15 0x4d5414449a84d62296a3298c7c88c54ab9bf332c66ba7698d44e62648132d4ca09611a66a82882d856d49e229d1519a93245e9a45e8246541828b11a53a4d54126503451514b69a9a8419ae6097e5395e9915e4e9366388899c45498287518d058c90f466462969749e3eff)) (k 8 15 0x24282c6d45274815042853a454e645d03110af4e8b147cad5a99ae120a4e8af4f5510c29eaa31b194ff0b73488a9d8883190e8bc450222e28c454d504752358229c4ea8e8f94e6970d2414e9188931445056089d709e443d1541482a2f4160ad2a8a9235c5a853b347f2d74e2d5af1b14e1fcb562962ff8893315f1b0af8d95c6520457d15c29918a4e8ba15e8a94d6f9cc514e28a95a1f4751fd6e9d1712893aa3a0a8fbfd62244972745d93b11408f22c48d93b115045163e27667054558229c81ac5150e6cd22aaf37d3319)))
(br 129
(br 141
(br 95 (k 4 4 0x4848a9b28b0a76c96a77) (br 107 (k 3 7 0x5398a8a9770521d21) (br 83 (k 5 10 0x12f6ca8e8a9f4b19fea2e144bd824bd9abf9fe4b95e40a4d2d) (k 7 15 0x26b7f18c31cbc978fcff65c5a9828a8a5284b926db207f2f4957f1bd76770b525ebb5090e4b81b36397aeeada4ebb2d5362f0971dc3f9793f56c9e25e77cf8773792fc7abe19c977f8ec569764712f5d99a5a8c624c7f0debb21cee5312f5d851e5eafaed153b97caf))))
(br 127 (k 7 15 0x4594e58b64b9304c913d51d3a2d7335384e96a990d682ae45fb258a26c810813eb0a49a9cc12fc31a0ab96c899c148158c442c62327494364c12e4c9b88b9304c94c8d93069b23172589021dc63205b20ea40ac4cda8a8f19) (br 92 (br 163 (k 3 5 0x12149d3525e6fc4519) (br 153 (k 4 10 0xd7a797eddaae3d9bf1157d35) (k 6 15 0xa14c44c52597ace90aecb2abe9da462760ac52469aa2282b64b29c2aba0a9a9313865ea2abe9d8a52650548d5f4d53b5161e93a4a90cf459d7d88a4e9aabe9da8a57d3b8ca475b))) (k 7 15 0x23290e144cd66509366b98a6713331566359ae9324258afc1c2b32fe92122828d2d9385393266a908c136470acc8a1c4c11a7599ae5f99c3f1667b37c9e1ec6737cc6485411c290d2490b244556290c64338fa49b6503611154cd5151d41648a0a6aa6a77234152549db2325054e5695250f49dc24155d1235769aa3e15492063345))))
(br 89
(br 127 (k 6 14 0x222df13a5398a286df5c9933d0df94a626498288ac4bf49c5899260a5f2548c445254e9275c983051412c5be53982578df2c5052fe53191165a93367d874f4b54bd2f1f) (br 92 (k 7 15 0x4d5171264d89986f3914f4b10d3a4890e5a9830f0932c49b13642b4a9d2444a5264ead4c18799c0f64fa7a7e0f733879438fc9c82a5240962096b1234994e882a43331271f4a4613649d6089d5a90f10d875ed2721e5bccc364da5c9e8d61b26b47e5e2228ca34992953a274772448ba5c9b58a42df) (br 148 (k 7 11 0x13f2bd192329fb7c4bd5e4ba6658dbf174145b86ba634b22d2e16311465bf1f1161be98982b127698b64d61826f92eb1416662b45ba74978f8b525c2c4c54668ab6a74275b2409925a995260fad924d4f0f) (br 162 (k 6 12 0x13355d3f49c364e69743c41519539b262abc8cb7c265494d5b25898a491275792e6f95c384d7494c18ba2a8794d50505526329d22e8ca1e2c5be81) (k 8 15 0x939ad33099295b26f96b1f1224b982b11b25a95ec501bea6d9878ce0ac506beb8a2e4b26d2e5053152521464996f96a14e5ac3d2f2a699b7f163048ca924cb7efa811114c90214b19589429098222caf7092716f0f302caa5cb1a66af222dfa9911304e12828898270a425c4814863353da84cc44812c4a1484c1292e111f56e4e99a1e4b9bf53d3911464c1143939276fd4c93a2ae1cc88cc5d0fc5840b64b8ac539385213042951558a0a90c66c29d)))))
(br 69
(br 127
(br 108 (k 6 15 0x47c6b1d505418a0c1531204faa52365551f4c505418e299132829229b274c10ee19cb75fd1b418949330f4151948d1b4dac45351f48cc9529be60a844e92652d624dafc1bea5245065097eaf) (k 6 11 0x466d6339198d919c787720cbfb18af30592465116fac40fa6b28464a0c88a6d62444c99e8b126491464c182839a7293ac491325195fa743b8d615ac16b97e46c6758a3293))
(br 141
(br 95 (k 6 10 0x26458a2290a742c53a93b2491384a6992419361268f9cd624e95ed918a569224db347089949d62b5) (br 77 (k 4 5 0x9d0be274d93fcfc3f85d415770f) (br 107 (k 5 11 0xd916e568a1264a52b49f1f1054e9b25f1425293a3895acda5a909bc7f0bb438f23860b0f) (k 7 15 0x294972424e9624992e3e90ea112696ab44c95521e8fd8d274c4e1588d93c9412be8783b1f63eadd8cb18e222db4e149e0a25c5f0e632abc67668afa3f633853190a0c509325696e5891124cb7d38a12dc991d8b10923daeca52b49e2c4d91766cd7cbe0d98fa84972644863ea52dc7e10e5f0fefe0fa33ac456a3e93314b50e2d99f824aecb124cd937849194fe77))))
(br 148 (br 143 (k 6 10 0x176a5e147d45c4ea422d4ad276c65d8838792eb72965b9051f4b78792e7b1625d89d2655a4b9355948531542df) (br 135 (k 6 13 0xbb0ce6f9fc24d83bfb3e183454c67a37c9ed5f2e3046fcc4e1a58b7829ab60c8bd5cdfb39ac33aae55d3b4c5be3e86b2627f2ed365f0676ed572dd622de0a830ce1f49b4156ed7) (k 6 15 0x29e98b156513a62976b513f2bcdf9098bc894f4fe971518b4c72226d9ab3c643857eafa9e3db4e3384d926bbbf8aba962354d50592d0afa2590259e6b450bfad8fe2c4835dd8dbe6bc5d05))) (br 162 (k 7 14 0x8719cd6a12d66f96e7723e245768335cbf3145255150592829c26c985415498ca74828d9545414c66a2feba2fe9249106508fa20cbe37cee6b93d414b1365194e95c4ca92a8a8298982415b28c9948fa1e1419dac63281) (br 169 (k 7 15 0x9d52c93b0e26b1f63caf9990587dac43cd66b97e43cbf1fc2b4ed5c4c92e498fa3b9ae5f80fcfa3798a6b2fc9b4eadc3b8be5f89b364834eb7c8fa1e57aae47d4f2bd0f21e5fd5c7e43d6e2431f275be3b2d6ab96e6f97e29eab97e3f0ac5fdfc5fadcdf4e92435c9d5b90f5aefe17c9d26eae6f95c5296a4eafe43d195b9be6523ea7a1e1ae49c3c7fab86b1f48326d6e20dbe81) (br 78 (k 7 15 0x6b9374b0ce49ac4a4c152112758afc889929c9b28c9154451920d6243d2782a423657f6111f1da42918ce8b97e414832c46b2fc5fc8d21b0f0c88a8290a326286ccd46ca3281486c3b511164a4aa08e16167241692909214e4c9222d9b0e9c24d626b94982a422c4995f9490a53922ec918258c64d9b0e64a59628297e90a462671744515465052fd23486c38b) (k 4 7 0x10f37c50926529ac5f16e6f99a6ca6cd7)))))))
(br 139 (br 54 (k 7 12 0x1264b932539cc4f62264ad2a49b2609c2b90675d9be4b8f24cd8329145384d797929af97f1b071589295c8b16089799b354a5b226ca12e5c225aa4d8c3290a8ab8441c9c5caa74f35e22276a2cbcdf53e8281) (br 87 (k 0 0 0x0) (br 49 (k 6 12 0x1191b2609c2a0a528dcd44ccdf5c93337e524bc5f4ce37110bb26dbe29b2446c531ec678792950519af8bb19c731fd4b13619c9bad94e3fc6c979789717d0f56d27a78974ce3e26dbe81) (br 44 (k 6 12 0x12f37c7b172948e6671e4338f65cb0435d453865e4a6be5fc6c9a9921beb9364cd6044194e35ac6524a5c252d35525554f6222c64ba8a9dcbcb1a4f4f37e82252b14be3281) (k 8 15 0x11911f5d93d4edbe4f64e99ae45f8b1ae5bf6115c5da4e999456fafab09ccb1911505496f963bfd4c10f635ed769989ad8d456fca457cfe22270d75355265e5fc6c2746bc6d4b3388326c87c394e61d3b46d2e06b5da1c4e982a71066725e1e2ec609764e9c2a71dc5d90ecfafe979ac43b5cfe19c8a9ae7f2968da5c66cccbe21ca725d338f85da1c7b25c8aa529b20dbe8112725d7bbf8f62c660aee5e58c794b5be4bcbf8d835ac499252b930494b644b555526c66b8d7a7a4f1119ae113b58a5f194091421dbe04356d7625d8d871777b1774b25e5e1764ba4eb915cf64bc7f2fe360b1538d66bc3c7f141a299a70941466c69d8b54bcbc14c7ba5a86cf92f1ed43b18bb56c4b8e6a717eae2c4cd87a4f4f0f64ba671f10e41b7d024f))))) (k 6 11 0x37c5da666fc7d272944a5414bdae25264c7d574bec670a631b2a6a4ac294c544ea36be9be5c98252a8319)))))))
(br 129
(br 65
(br 99 (k 6 10 0x12537ca38a93e8e133532929bf1514137d525698259972d918226525828669369937e220faaf6ab14a3a2a53c2f4bc7f2fe82121a78fe87abae1378754164abb) (br 93 (k 7 13 0xcd0ad66a624f17c6f1c35f087649c26c903451a715c9ee2e4e9d9c2a2a746ca16a38a54ece115f0553897d3d3b5164a49c70d3caf99ae45ca8a7082c69ee12bcde2e4c253c9b2fcaf45911a094599b5451d5fa0851d2757abe5fdad8750433459454c47b53a4b1b) (br 95 (k 7 15 0x26618c9f1b491304a9859b258ae44397273145579192666cd3d724cd3d56cbfc2e4e9d28a5066293c6c5cb546c95219a54dad939393d4cd5e2784f2bd27a1892a475b42d333386c98b5b24ca78da5eff) (br 89 (k 6 11 0x9d37d7224f114c5194c9523fd62c503e94f055cb64579b2c926257870a647d18572292e12e5aac1) (br 111 (k 6 10 0x18aff4c4232ff62b34d51926a888b34d54c971274a2af90eb9192ad2426a99a27c8d2249d21d72af) (br 79 (k 6 10 0x4cc9d07d22cd6999cc99bfc7b08cbfc73668266629087acd5c87320482ae5b23853a2224c9c2b927582a7) (br 77 (k 4 5 0x97b24cd2e421d921758a2e47346d9aa7) (k 8 15 0xc52751504b298893dccc58a7b4118a609bc649832516225e56abca93659213a54a645d2158a0c63b952ff15c731628890e829320f6a1315313b952b90ff2bed62bd573dc6d9a132b92751b60a9c62982314648c9538b5ac4633258b1b236358ead51629ea666abfd5e8b02798ca95c85c9c2c12a50221c6f5fe36315fe03b31ae437b549d14753a4b1b18aff57a4c265b29095256962649820fa92916c50b949d1b90a5e43b245cb055e97))))))))
(br 89
(br 153 (k 7 13 0x9d17f3709d4de4eaf1279b9026aa944ea2246539324a9265aa55e6ed70c154a925da7264b853119270a3345162a5a424854b2c5c25950b2875f2bf6b829053866ab917e2985fa7b6b1f8bf4f527a18f63060a2e5492a5393261e928c5495beff) (br 138 (k 6 10 0xc9264356da19f023ecec2755eb0a454520a4de22d71692eca96a9322658e60992e110525ee163a8b31) (br 133 (k 7 13 0x414bf2ec2829abfd0531e62c114f82962b909ed2582489621fec12fc9d26293b1d322c573110a952582304a92d5725d98ee10939af6b50d7e70b24a297e4e9419b98e5cb64a085ab569ebf8de2d49d4f97f21) (br 158 (k 6 12 0x4c5411729fb645ca6e6a8c52c5fe2e6622edc31114ea0c149d9fe366ba3672a4c4a9305955a8c7354d96fc3d274946aa9a888a9a0a4721) (k 7 15 0xc158a0b194e42c5fe93c4443ece5fa0a1febf27287aba92c154b628629af0552d4e4c5111fea93049897287aece158d6c5f8e1609924450f46523246a6a6a88b2ac3aba8b2329cad288d05255d851686bb53888a46a6911a4a5a92992ff24296a733b5153162d440a6c9aaf279b93a35d3149d25a293149d8e4ecb2c15724c492ae6a2d9)))))
(br 93
(br 153
(k 6 11 0x384529c26ba748cd1418e22b58632c68e9a90b18ebe2c5c23049d2be0ab9121a795f53ca735f4e53d4dc995fabcdc1bcaf43e4ea28b95157e484bf255aed5)
(br 83
(k 6 13 0x35ce11114391a6494a4d676305c217ec12be0ab9097b24f6709aec58d76095a9d1b2649c3450ca4869e928579ed7f4bcfa1d8b554a5a28b2f5fcdc4c65ebf94514a3acc57f1b)
(br 90
(k 5 10 0x9c913112a44f62298a42b919ab113a549264f9426a8b94e5494d90f6b99ae1)
(br 146
(k 6 11 0x639728725ea098caf1d4ad99285a6b2709f4d95e9788e0d697ae537298be17d7f1bc9f4bcef3b26ad728345)
(br 160
(br 62 (k 5 8 0x35ca525e46d2f3b91b4d9af4729eb3a3291d6c9ba8b0b) (k 7 15 0x2fc2fc9f6a93a40dac3f64c5fabf1b05f3b93e7b15e5f8bf2c521a79214465e6f13eb587ec98f68d8bf27d4f2232f378dcaa9aeb386b59cd7379144453d49d5ec7a9eafa5e530d72fb1e35936524de3f86adad9350d1b5f91b415114865e61))
(br 167
(br 55 (k 5 9 0x6a93b9b98e8aa172128a6aa6e63afc4d97f2f26e5f95eb1) (br 48 (k 4 9 0x1212c4870bc3f26c4a90e4d97c45afd2f) (k 7 15 0x21ccd26c64d572795ed72fc1bb339dd3e1ec9e2631551e5e578953357f4bc672f8af6b8639735d67d313657e7d13e9789e578cd2f8af6b87727d7e17f570ee2f99c3f1ed162913e9789e578be6b9313657e17ed54dc81458dc629ae13d2f2bc5f35c6cafcfa4519a4db0609f4726d5142e421f5571dc3f13d4358a5e1bb57c843f43dae53)))
(br 174 (br 55 (k 4 6 0x136af5fcbf43c6c942589827d) (br 48 (k 4 11 0x529725696217d7c3f13cbf43d2f) (br 41 (k 5 9 0x57caf8d77f43caf4bc3e97c22c3fbf8be57a1e97a6cafa1ed7) (br 34 (k 4 6 0x19d1b2bcb1304325aa9ba8a2fe368b) (k 6 15 0x1244f92e2790e2fa5e579366b97e6715e8da148795e7b12e50b0422539325aaa287b2be6e26b7f24f5f2fe368b))))) (k 5 9 0xa2afa8128a70b551b21e9d13a4149587a3646d5ed72363f8de879dc446366a93abf))))))))
(br 69
(br 95 (br 111 (k 3 4 0x1cd313549d) (br 141 (k 4 6 0x88a433d16253a4ad90a788992c515759e6315) (k 7 15 0x2bebaa7a4aff354aea9e7318b314d74e90b4f53307e82a4a8ce1c538563749caf7f8af6adac589aa1ae4d662aabfd454dcd5858d92c4d64c4d7998fe4d4ffdd88ae2cc54c6fe6729eb189293a8a4e9ab57))) (br 111 (k 6 10 0x26c9d58a433b0a757d6243bfc5881f4e6b12b54e4db343fc7358a7a4dc655862aaf0c9a28a72caa6a229b9b89da9c6b5155e4eb145894a1363eac44656d35a22c517d5ed5) (br 87 (k 7 13 0xc9354c518a514e149daa7fdac3f1675fdab931626a992444c962c6c708ea4295a0a6cd484b12b5925a9115fd3d46d8262a9c455926a97c2429ecdc73354f6b58c58db5c589fe6b8b12d5aa14fbfb558a18ca7316369b) (br 83 (br 98 (k 4 6 0x14507f372748513e7b27f1b) (k 6 15 0x19a3355243a42c911b66ac41d5252550520a4392a58a5a4b6d65320a4a90e7b12a92dfdfe35cff4e97f33ee7b4ebfa7eff9b85268eff5fe36c12362634922582b5)) (k 5 9 0x236c127ca52b456982cd152c518ab515a2d50f3fca68d8ce9b)))))
(br 61
(k 7 15 0x811b4378b93ea7c2d8c12e50f398c1314c93690a2e4c532552183056c8b93156a294b9324d74ba9c368be5386d165aeaf0b912ceec716a8a82d525878fe7f8b96fc2c4ca4a2651b2550554972d916a6fc5488a425c9525ab158e11554b2464ae43ab14b55386a9931512164b1462a9d5e364a13349f2bcad2d5ae9b)
(br 57
(k 8 14 0xa72fc9c891d3cb58883fb7c6f90aa718e99496a2c52469d8c65052514cd729d2f37d1bc1b6435d274949f4870643e763189f19e473d0c199c6394cc1cbd5729e9e14e37ced356f8d792c545c96a2d4a9638c50a670932c9539af0b25e3387d2d5362d4d625e8d92535c553d5448a97d33578d954492c54222ffa1aaf335f94d15f0521c753848da6e4bd1b7f90521d7270b042a4596295e609925ca6462a154e4f4bf15ea7a1e4167f431526097f5719dae93)
(br 53 (br 73 (k 6 13 0x7fb047fb34c92d49f2e47f8be36a5c9793e8793c16299b04c57f8b9334c9708c5a284cdfe5cb04cd98abc9296ac712fa2a6246d374bdfebf2ae2bcced7) (k 6 15 0xfea6b14ad088b7c9d628d925c9d64818d73434dc7d15d1b66a9cb53542c5111bed5628b14852f64abc5ab5c9aa462bc372d52f37cc64fafc4bd3592a82464b9314bf6f96ac7)) (br 49 (k 7 12 0xc528eb915c81516862e4814dd45978cd27f311b2ff8da9c29e7fa7fbb21e86d38ced71355c9aa4e9fe365254851597afc51d729b9fe6a8c9172cd0c9444fa9296a6fb155e3142e56237ce19090ec92d45c8ae8db354e27e7fa4f4314ea1abd2f0fa85ab66719a98b7d7e1ab4369c6746dae9b) (br 45 (br 77 (k 6 10 0x62e0c37d522657242d153156a12ad92755ac71725a89f1d58a13aa91dd92a71226493e13e3f05c589526737e161523690c2f1aa339bf0b1fc9627d26bf17e5696ad7) (k 6 15 0x132ff60a9cad274e1182428fe4e96a6694a70a546498aa925c810b9538ce9f1925c93ec705c952ff5392e5f8ced7)) (br 41 (k 7 12 0x3ea4ac530485a2ab52a49b86e8d870a051b278cd3250e315fe4ba9c27a869886e4ba165f085548daaf182484c921d2e0aca6a5d4e57b5c4397f43cdf3fc54972d924a5496ac54558e31cb5324d519a5a9925492ab11aa64b155e3344f8eac53254e10ec92d5ae9b) (br 37 (k 6 9 0x16abf19c9727c5a97caf192308fad70b55493e1f4b5638ad2d5ae1bcb55783fa9a3a90ec72fc4fabdbe9b) (k 8 15 0x13cbf11542d4e8714a549c26f17e2fe368597c0ba56a9e5e1febf8d9dc7f19c85a5c158ce2fa7c4dd6b2e54e1b4a74945f2a6362a4564fabc609726c9924f88ad3d6321cff5fd0b1fe43c6ca0a4a8599ceec70fe0b82b06d5e4b87f2bc97c984321c7f0aeae33b5c529725a9412d5520677f9730b24d3e2b4b907762a2b4f15a4ea174118b251527d18ab5638a92fcad236b56b83553237a365aa4b1509350d7e6697264ac42866fa7a4a5ab155e174130ac1b48148cfe498ae2fcc92f8992b51b3b90c1fd5246cdaaf25d4e3655b4554709510ec72062292a2a90e0c43eccad85f1be8e0fa7717d4f3b1fe5c89f21d8e3354e5fc2dbe9b))))))))))))
(br 141
(br 73
(k 7 13 0xd909e554bea29195561e4a5193263e4197ecd0a29de2e63952b9062d151654abc4e8af2fe86508a4ad5338fb845f921ae8b92fd6a4a495484a99995b4bd77a0cc41335d17e5797741142708fa7fad49494aa09c27fc958e538af2d4b148457b0e6397653b6498a863eb852a22ab51c287aecaf21e39992a75486694e5f95f295854115e5f9931117e57b862e9b)
(br 69
(br 93 (br 153 (k 6 10 0xbfa991a9eabc326ce3ea3e50b840e61da0ca7579198f97ecd2928c8af33652a0a43310954694a5ba3e8797ed7) (br 65 (k 6 12 0xa0973b288e45ce645d83c8abc3590f3e9428fb8411a53a4b851f4635796b18ca78f97ecd0be2fd1fa98c6445195252550746506e61f4a131707272d653a8238a4331) (br 57 (br 177 (k 5 8 0x5051721ca716b1ee6a45d92bf09b5f912509bc3257f5f2ba5390549ed71f) (br 193 (k 4 5 0x16b4dc57aff6757c8894a70a630f) (k 7 15 0x8fb84bbb5cb5a83452833149c65eba4c490c1493c46d65164aa08d75ac377321e8f8de1bcbe4c527d7f4c2c4c921d8b5f8cc5397e7b11f57ca7b9b76631531eca7ab8abe7dbf52d8b5fd8f5fa2e4c527af8e14c61fb31ae53a4a3da1e5f865f3e33dae3e9ba4fa315d13e3e8ba6f93))) (k 6 13 0x26eb3a2eaf57cae94f1f0c91ad5e3f96b2d63e879ae24e8babd5f1930f2b893ace8babd5f43c1c61ed747cc647c4714c9b1991f1bd0f2197f53)))) (k 6 10 0x8ebfabcd717cff43c5f95e15d6e17ecd3fd3153a0c5386cabcffa9ac663089314d943d5e6b8a9abc5f3fd0f2fcd6218b718d4e73))
(br 65 (k 7 14 0x52d046f152994951709945d523657256b1c31cfa92a2e3fabc6392a31e8eb70b94c50f335528ba9c70a62385274c44f64f411637093d3855e5ca633328298a9d529280fa6f324a17094a4a4a55caa470a0440c9e2e0fe2626197d046f1c293c5c70c958e28f412633322294c5d2abb) (br 99 (k 5 12 0x5153111e5e2f95e879fe9b1dd1f10f6293a6c8bf14c5fa1e9b5da3f43) (br 61 (k 6 13 0x5e278a6548be3f94e8f95ebb14114ca714e9b548bb8b85aaed2a731762fca743c53aed528b88faed0343046afd315492b33) (br 57 (k 7 13 0x2655e5a8a55f8635ad4ea918a52962504a75f96a9514e2fe2b1714a998d74c41bd3653c5d0224294ad45adac5f93d97abe58d5f5de53411275557e298ee4a4d94f5aea1c5c2357e6b8bf57ccc5ad0e5b992a754857ccc6b90248a4e5299a4dc5c870892a50e4094aa72d52abb) (br 153 (k 5 7 0x6b9fc6ba9c6ba5c54abc3195e4b88cb19ae5497e33) (br 161 (k 6 11 0xfe87a3ebb19a45cb55d8665fa541febfa096a8b8a63193f25d0f18d4e18d5e262a714e4d90d76a9) (k 7 15 0x8b9524a91743c954daec8709b54abc2bd4e2188babc43a9941494569424e92e4d95e53c5c5b95f2bcd7a084da1cb72c56a16397aea9eb5e2e35caf4854ea922e45cba14ed749d122c56a95087aa4954392e5783fcbd5f2bd4e4de0c505525a94e2d52a92dcd7624f111175da5421c9d22e90a829b5da04d663)))))))))
(br 133
(br 89
(br 99 (k 7 13 0x11126232642364c988a948790f98a8a9397e9b09fa433149d6a82a4a8bae45d952bb8bbe0ebe59d5f0bef693aae2fc9e378992d54124c9d9f98745e3ee11523147515295b3845e1d3f49e7a1923f1167b1939312a49abe4f214a90f72750d7eff) (br 135 (k 6 10 0x264d907b55e522e49d889926cd9c94aa2a4931609924cd5d3fe233d182649b294ac4514d794982938c12ee6305) (br 93 (br 171 (k 5 9 0x2534f25288ac4a7c84954f458a7b8f27670921a7dfc21cb17083321e4e9d89f5f) (k 7 15 0xbf1bc98a7c254f6a98c92e6874f09f63c6f2ff06d9aee2fd1f242b9324d9b580cd3321ebea797e8f9ec171825091f549b267d386714fd9a3e53bfc9c5fe4ca7a3e4ccd7af84864e4bd3ca7d7c0305c91c7ed626ebf6bd8f2d71f24e99b875fd38a2c7f26bf8a13042fdc23556190aa52920a58a525fb64cf7b)) (br 147 (k 7 15 0x13288a42486925cb04c904ed24a116e99609928b214525825c97e64a445b9576293aa927a2e4a99097eb520ad923e44521504c9366d65ac2ed393b3fc9b5baae9706ab04a113ae1a48a496ec144531162d54c8e12dcbf27490b15522fdb267) (br 171 (k 5 9 0x60992e14ec2eea7b04b9325c22ee33d7daf33058ae69ea2abe53d8f27a9dd7dae97) (br 75 (k 6 12 0x1734f35c6bad75f1629ebfd17030662a72d44874a58d3d724d9922de7628294ac53d7fcfc9fa3e2de9e7fa766b8cf7b) (k 7 15 0xe75f2beffb58ff2fcf79f0b93fd823556a648c1274d93151f0ff609aa649b23f2fc3fd82629b2531fe52add173f07b1b2b750e664f29e7f81f94a7fdac532de7f8702fdc28b3fe7e1ff335bafe3fcf77b13b4d94a22ac12fdc291857c6f27d4f6097ee127a5fb5e6667)))))))
(br 93
(br 74 (k 6 11 0x224989424493151491225834906fa3ed54b4c72764260aa43b9ae44460c1502328814168a55e6e37d4549d3b4151763b6443e620e6c12244996ea9365ae22c98ac250b04893659b29) (br 99 (k 6 15 0x24643a2cdf0e621d26919dcb3a8698a4e43819f3ec1a4ecd59d2124a8b9170521d3e27cbe414cd87893a6321242876fa6c28a871ed23a184dd0c7b49a4ebf) (br 84 (k 7 14 0x106a1a47291bf3150494a92a094a47c9f708a564cf4649b3752821af5335529458d5504c92e3612e6ea136d54a4ce2e561968d74e85cb54c560c846c8b960c141aa4e992a54a4e124506388ee448d54dac4528a1b84d7948ae484df49c314cd2d5c8d74ea6ebf) (br 79 (k 7 14 0x24237d3d5d067669c21b25bac5053344348ece19a828cf75277763350e7706d2e5621b4892e59a64911325214158aa490e9b087336c621d0528acda18cd41666918a1a2ecd414a6a71634ce529b8b1a678767d724ea4ebf) (br 139 (k 5 11 0x1410b129ccd2fe82c92e4d919a35e7a5897f292665f8e12e60b490c9525c232682525b24f65277) (k 7 15 0x99a9c9396b50cd7afaaa91a834f14e3f13653dfca09bc7f2baa7a4f1f25a33a6293b7c88a422c435563310a16b99ac116b55ea6a285224b86d2274ad4c448526a126c66ac45899a5fb86524849b2948717ee14f4a11ae6a97f05a4849d631fd36529c32113cb10bebf87e3fa3ecd19a3dafd924c41f8fe8fb35052fdb28b))))))
(br 73
(k 8 15 0xa99fd0c1b9ec2f9fe3fe7e8b2864f1c22f864b84a52525cb3667570d55c9627096a3fd82648428f67313d9b0f129485175c8a922d9a529fe971629e94f17cff06b3fd173f19c4fe628faae7f23e9712a54c3d9a0fe39ad69294e9f0734854ea926572b71923d96a5b8fe9b1164fa9e2aea1898a7cfe5b9fe27cb7a7b347fcf41fc67afa9e5bc866633e9f2dec610e8b254cd1319eaa61ed710f1fc4fbb8e15147d10f19b34b913ec609e672dce614d0e27e879cc878df770de8735892b34872c69fa8292cf46b7f88bb5f631525c9295aa4a8b9c30f13f3f07dcf8b9439fcff4db1c16f331fe278fe7b458870962e49f7f9367b5fc8fabe7f95d9fd0d8ebf)
(br 65
(br 95 (k 5 12 0x9954b7c6fa2e938da7f27c2a4c927d9a99922709aa4ea4e0ce5bccdfe8b) (k 6 15 0x1527fb34ad1126290eb90398b6df43d3e4a8515299f93f99a4e4a4a96f9278f8fecd35466afaa29aaa50d94fece8fa626abfd16b70a945e1e4b8ff3847fb3466b0516a7))
(br 61
(br 77 (br 145 (k 3 7 0x878be3f9fec729cbf) (br 161 (k 4 5 0x6b9b30f2fc45e1eab9fec7) (k 6 15 0xdf43c8b9fe35cb78792e0b521aa233b346150f1f46766b1d171e495485be4164e0a23e952cd41521c98952a46fa2ebba6ec725f0673))) (k 6 11 0x49cdf14e879be2f9ccc718e19a43a3ead2d531384df5fc8c384cd3fd4e304be17d274dc912aaff3557f33))
(br 57 (br 77 (br 107 (k 2 3 0x5bc3d27) (br 83 (k 4 7 0x4a59a5bc3c7f25c4f8c9484cd4592adf) (br 91 (k 6 15 0x9d19a4b866a4ec9265be24e4eb24de37db27fa2c6d1dc3259a90a4e58e7e2f9fe82b1c63a0b0f127c18ee6718a358f21d58e429b237d574fd0f6696a9f) (k 6 9 0x949b23c992b119a469223cae47f972b522282a421449941490a0b2545d722654145d5227c7512a993556ac7)))) (k 6 13 0x27c2a53e5319c1aa6294e7e4cc9ebf92e8789f26691cfc5f25d0faba9c162cd53b7c668ee44a4e7f8c93046fb34a55393343daeb716a709925b8b5358bec7)) (br 69 (k 7 13 0x19a98b655a709215a982c714a53cff43d36b710593a1ed70d649d9354c9399adf5f92e19a7fb7c53539ae6314537c570df9f8be810b52dd365fb1d9a1be5fca5fe16e7fb7cc7988a770c8c4f89f59c95b589493a9fab8ce5cc669936b1aa5298a66d5d4e0337f93a6a8cf6b5f881262aabfca5053a78de3f93e7fa1ec9b5d6f33) (br 145 (k 4 7 0xb95167e5f9fec70992d5256394f0f) (k 7 15 0x16c87131bf91751dbe4f61e7fb1c5a92eb735cc190e28f315dd45384ff6389eaea90b1ec637d0f58d4e6b9292e549484d9324444e19eb06ba83f87aa2d9d4743d3f66a42c714745cff639bebf35c87430314b5948b52a49118a4496d727fa7c2da9dbe3392e63)))))))))
(br 77
(br 93 (br 139 (k 7 12 0x5fa2248c6429697b8692a08a9d24c92e6222c5054bccd59e335b0b8b268a939ae25f7b2a75752dc21aac92aea59aee1a494b49e82384d788cf42fec64f52f19d4326adf5794b15f2f2c457a86bf70859d433f97f632bc8b6692f43daf2927666a9249ccd35e22192cd35e5229e4fa1e8b13e6721e9d2bdc315) (br 135 (k 7 13 0x8ca6263c553d20a5892a9d09da62df53ca24bd535149d31c95a189549d443369e414b34be4a53abc4aa0a1450520b3b5ac829f4a9398b714cdf318b141925297575acb7918a91f45337d668b0b96ca8a56ece4aa7b2d) (br 130 (k 4 5 0x1114845f93e8b27b4124325) (br 136 (k 5 10 0xc92244a902cd19a5aae53138497a82c729f4b2837b2860c74736431d6ca4a6315c1947a690f27) (br 145 (k 6 15 0xa94e47096254ca45acb74594ec90af94b649896653ece3365e286469734f29d5d496ae081324d5588d64ad5c5cb35474bf0e22d25638aba8f454ed2fbdc652d) (k 4 6 0x56c33686b9aa7470d59da6b15)))))) (br 73 (k 6 9 0x2bc58d5f155ed4b1ab58d5ea5c5c445234658eff0af102d94c8de31c9135caf3664a8b8b92a56b0f) (k 7 15 0x1bcaf4bcff1723262a22e5aae4993258a172df2fcc9588d749416eb5d960a4a9625fa7b2748db2192c523290a47514a448ac49294b4f64e91b677e6b0c945c578d7238a88c993153fea245cdf3fe522d49f2e4912a4c962893aa47f97edf5888ac9db3831726b97e18ee1464a91c248b262a15e33ae48ba2a1ea1ea90ce9115ec96289743c3fd8a25d725fb7c9d589051be31d32a7a4b0f18e57c8db35b)))
(br 73
(br 93
(br 135 (k 6 12 0x4c5451c2a293398c1482d2c4f53c365ae57a54598e62fac46b9669e9512633da1a1c5c83bc5c956095ecd1458ba4a5aa632f) (br 145 (k 6 12 0x12112ab59f44518466a2d412d45288b5785fd3d7266a4b1928a70a9e5ac7c4f95e2535714a579727b50d7e2bd0619ce13bc5c2fdc21aa70acd5f15) (br 139 (br 107 (br 153 (k 3 5 0xa1cf54b334bf) (br 165 (k 3 6 0x94a731f53cbf17f2f) (k 6 15 0xa111433334532531f338de5f88b578af2fcff630d94a6c79f00fa0b1f2ff3e5ed5e2fcff9311f2fec787))) (br 102 (k 6 15 0x5c91260a7c9512ab5294ad08f9b2adae456ca5451ec87b1867d192fa9a66770f65f91c4a5452e6c61b8ae53) (k 6 10 0x364b12fcc9060cbcbf416fa163631cd4f5094f92ae4275665c85e1d8a60ed06af20a43a965885695e7b50d7ee1))) (k 6 12 0x4299a5b9824a435ca65b8e75331d1637d7422ec6c9b3e11711bda9654e2a2239f162458769761cdf4f033ae622262b9465453360b330d52745997eb909d54573291c23922622b5))))
(br 135 (br 127 (k 5 10 0xc194a4b2f0b92a4c535cc194c1482ccc5c8f2b4a929c8d5ae4d79494254cf4b1) (br 107 (br 169 (k 3 4 0x12f50cb713a8b) (k 6 15 0x64d431ed2f2668cb549d02dcf48b9ac87414ce29b264f6ae3d92597ae45cb2452d156090a5493a27516b7182354563d8c1274d54595e03)) (k 6 13 0x58c8794a728c862a67294d52345c16ec51edaf94a3f0520a872c69eb92728c8888ce3da8705a7abc25eb525d724895e4cc912bd82252b96c85ca1caf15e4a51582d3d8f31))) (k 8 12 0x1534a452d3354d724cdae97099184b55c916a28992222cad5c2c717e304b93845cd8c4e97333578bf29696222b1abd1f25e9e91fa5ae40bd4b9e9638fb858e11f1ae965798e99ae52f17063afc5f98e8fcfdc25c8c798890a5f5728b3f0e12762a8bd8cb1a7e2fd21ab8f68b5ed5f231292530516b1f23e92cf58e4591f2228fcbd3d4b89e8c563c44af22d230a9254af22e524bea258c667e304a911182a7a9749488abe66ff)))
(br 69
(br 145 (k 7 15 0x2828ca4288a62a50c1629b24c4d655c60ad63f1ecdf53abc6497e5789d63b8487a3eff058c65214446a98f31528df1ed6b2dd9361c9bd5d0f22a87a533b11594ac2a8a828cd1494a8e87a4288cc55e065224c54f95e8f9ac3f87357a0c94a6ea710e6498ebf66836afc88abc57d3c578af5aeb69ec5c369071f10e418d558c3dc2bb) (br 89 (k 8 15 0xc7324d753c6f019552bb2c5c2bf07b5aec61aeaf94c5f9ee66465291b353b853b53c53d7eaeaf1393151152b7c222bf52c5dc16b64e8adb15624c56948511264266229aa774932482993198a8609765f1bc3dafc5d8d662abe660af70993174c48ba7664a93154867b2713535d7e628971932712e93a96535fcb737ea6464a54148c9bf17a2864a945d93ae1638a592e5ba7ed737e531f0f6a98c7152c90b141676d95289d51531489b34ed531763a9b24e8deada3e7b23e2eeae5319c4e952b76b89eacf7f25229cc56a9763c8d64aaa75757c3c254a72fe522fd0f9989d8f887b04df21e8f952c92fd62ff) (k 8 15 0x135325315253b0d72fea631d0629264c54e62fc66ce4893266711153a3ac6ada2a2d75f1ed470f78318e6719266a987e4648920ca95796b0d599d5c7b5f93318c6b4fc1417ecd386522ef63a28a13858e5ad0653c49e9eb72d5a75fc6393a39b860fc1387e5494f3ec9dac5fcb7aed2cdfa983996b1fb4e4e96f53516671f07b5ac536b9625f4354c73d9bed9cd4c95ad7e3b8b1b84a51be94abc2fd0570a7657e4d060d7b1a4ea594d7f15e5fd5c9db7ea617e8fb16b1b841bc7ba2abca2a6e948ae40b341ed7e3bc9c5797ed799c5c41676416d61c2939ac4ed4a439c2770a65b92a43b5ea616e2f9bf5329f0654cc629a3893ab113158d9ca693b054f5061c298ac5052524e992b72d6648e2531ee670f)))
(br 65
(br 93 (br 139 (k 7 14 0xa13642c52fb1862c65254f4609623393b294e50e2ba9caaf2f2c45498ebfa7ae464a4a21d0f2fe9e10fa9a46399426f25e5f9634f549454aabc4bd1f8c9159ca833b0b13266615eb1254bf6c9335248296319ada2a9ec9c2c856a0b634ce3e508d5324bf59858a0a9d2ccad284da1a753daa2b8b15f9bc391626ac8ca53255218229cbb2f26693cf5054089d20a9ea858ee1) (br 135 (k 6 11 0x1aab9464b1284c13643560a588626c93353d822c4df4cd3d96aa4cd252274d54a4fa228af546ba309be951727099ac7) (br 145 (k 6 11 0x162b9294af1575f962a3d14a7ceccd0cd4869e0cda8ab74f3853197a8f1112a63af6539bf1f29e3354e92895579bf15) (k 7 15 0xbf21c4a952b1335250c7a3a77214f431e229aa771524a1f8de3f89d4949557c14a794e999be0e6a9b0ed3a4f4f184b58f6a9ccc39a9cdf598c114a48a2a93d3ca720b3337d2d548d54a53337d2a37d8f1f)))) (br 108 (k 5 8 0xc909f8292541562b924eaba7e20ab9879be64a94609926397eaf) (br 88 (k 4 5 0x25d0f2742764e49d2916dc2c1) (br 83 (k 5 9 0x294e64f5634ce2e7fabc6296e60c3c4c9927f8ea57a5c314a99796e2bcd63ca42df) (k 7 15 0x3249915ee11c24895e4f511385051e5215c93e384af6a94a5fa741ff1120a90ae53a408978f29093ab921d2e4447d1054c93ab96395e12e9921d2235490a94294918ca655207349d050f47d4c93e5493ab9132912bd822bd92c5)))))
(br 61
(br 145 (k 7 14 0x5ac5f9fedf2f6b189e2d8ce29ce75752c4e92a60a2a29d922e4c96cc3c12a57264754458a2e5b28a91512a9d3663ec713b53c874bd19484a790e9da331744572444c911f8ca228bdd42e49d8ca22c5528bf29d9a4ec53a2e92e843597e6d7088723290a2abf17c2fd1a508b9439224eacc9099a2fa7d5ebb) (br 89 (br 127 (k 5 6 0x13d1ac9e9bea71925fccc37cc7888c749e32c509d6394e2fe671f) (k 8 15 0x4141824ac458a928bf29ea2c1633330bf255199985fcce0abb2229da0b5b20a4aa8a5fa32d94f4af95f5ae223666a57cdf9dc546c92935cb92fc57b14d92b89d4a4d93145e2222e6335b12ad92226cc544aca470a7294a226ccf57615e5fae6c9c9c6731d4b15e9db7cd613e6f97e57c9ca514557e0ab91765fb866627a4a8b75752c57ccd4f1700fae77bcf87d2d49e2d5173385396ba75cd4bc388b99c45ccf9f13c4887ec617722b6353dc252b544660b4528b319989d276bb1724e9339913b7d5164e24ec68ab4f57452ad44b5c2a2a7717638916fc7c1ae48b04528d64f90e48abd2d152c75d86fae4792bc992a454b24c1538b9305194453a10a48ae49d264c915e4aca42749947d4a57b1db30f)) (k 7 13 0xa724e57afcd70ee5f894c644fc444f90c5331e3e1cc6b8a62ac7e0a284872bc4fa4e6f9dc4729cbf2522fd3b8f88e255ae7314e2f6314e2e99a3584399aa723e2bca66b22e31afd3e29e5aa531f908a72fd521f4a72d4534a8219ac8bafd8f4313182a424a917335212554e24e2995e9f15f17254d629449d2242a7c6d18c8d2557e3354f029a7c8119582b18ce4ec9d1f060ae54519c9d93c5cef33)))
(br 57
(br 93
(br 145 (k 6 10 0x6ca524a4b18ca222334515d4f8bae45f94ecd119446a245e7a4663e4451962a948ba4a504da2bb84439154a5192252a45ca75487d37c6f17d3eaf) (br 135 (k 6 14 0x1fb544aa14712dc1029f31cb35291a4490e4a93b750a12949d1ac87598b14a86b4f96eaf1624394f4c4d711a409624eb556627d8e2c5354a4d54ad4447cd9174b75891f4aa7b2d) (k 8 15 0x2fcb32049588a4a484952865bc16333317e4aa964960ad90d7384872d6229da0b154f4b5a7653a4e6fa661729f13e631aabeacc951c29d09529c9d319bf2929e999bf530866fb1e221c3531c2d5514c78a8671542dcc6a9ccca782c7c6ceaea596b55d4f52e4e0da76232948537099a9dd5cdf49ea619cb5b4ea9c9c9db7d7bc18d72226c86d2bd5f244cd35e72326931515331ca61fcc7b5919978b335cce6fc7c439625fa922c5492fdc2a78a755cbf19d9a17eb329d5e15f2f14daf29b19631fca7304af2829ca233d2726fa971f066a04c60daa729a186bd4d4b15e8fabe6bd8f57d1f29dada724e2bc7f0ec4729cd73183635eaf1fd27b5d0c5f88e299275994f5711f598ee6b99c3597e4ab7e6717)))
(br 53
(br 143 (k 5 13 0x4fca743c3fc85c18366caa7330b9609ae1fe4fb04b75397e6ca7f6b21eb531d17172df) (k 7 15 0x324c72fcaf3853b06799b5c579172d4df9d848b7cd931e622ddaf0f10fa5962cb9174850f9e911415174d48b9bf978a881444572dc46582466ea45c57cfb7e6f95e5fdac0a69f15f3ed7a1e5797f5321e579be4b99c9c6f95e4894a989c3232664cd5e639be93a1e918df274a718e87ca632ff))
(br 37 (k 7 14 0x3fca5c5c829c2af8d9579be364c935e1e13e64b662e7fccc2bf4f93a7e2526bb661e638d931f2a2fa7fc9cc7b585cb04d73666607716562972148d274a549c916fa2f1f09eab84092a48ad4c92a49d87881324b14b8a11d4c92949d21497578d96f96ea7) (br 13 (k 7 12 0x48d1545d270c9879c2938bf4153d4a49d7f8df48d171b29ec9cae49cb12745f830b188a3217e2b828b935e2e122b14161e18a58c450f7fccc13eb92a482a44a5628c12449743cdf588b92954531d296cc7c2993a158d9274b58790f2bd574b8b7355bea7) (br 21 (br 145 (k 3 4 0x117454af18e709ff1f) (br 169 (k 5 7 0x14b49cdf15ca796a16b27b5a2e6fc7c2d53e43d6e47daf3fed66faaf33) (br 181 (k 6 13 0x9e9174d62b2733e6b89535c4e9626cd7c2f9397e6fa7f33266a7064b14b129d3388a4e29e32ff1ae9392e9f9be7f98f1f) (br 205 (k 5 10 0x18eb92bc87a328fbfc57cc4e106b92ecfc7e669f9be57a1e63) (k 7 15 0x3050f37c4893e1790e2b92a8fb144f94a385023fcdf27d6e9d0b715e4e9895e8fb646fa9c17e6fccd3d4564e8798a7f927314ff2b90f45d4e172d92fc5cb14ff8f98c4cd3d4564e7f8ae43d4fcb21e8b8df45cff8f88aa7a82c9c94c5c62a7a58bfc43d276296249cff4e8bc87a2ea717221c632d4df939c27fc7f07b3))))) (k 7 13 0xc9244d70d787a4e638b9304c74c8c7b596a8b8916fc7c2649d25c5718d5e242c5355bea720a90a963fce15b87ed39beab88f95e6f97f2759d173fed637d575af3625d51304af2dc3f69cdf1beb3a3e9f9ff6bc190f2fc4badcaf16e3f37cc733))))))
(br 53
(br 145 (k 6 11 0x9ccf4b145756bdc3c709ff3f13b5c95e7f97edf52c45d72bb89ea42b99d8b313d4fd14955786095e9f13e8fa1e816685ca726cc3d19988b345d0f2bdc2bb) (br 89 (k 8 15 0x16b2d54b4fc6b92f3331c5cb7c6f90e123574ccdf5795737e762bcc77086752daf171764e88ce2c8cddc875c84f5be8b96ab914a7d182872467625ec94d4a54455e2ecd93049931c60ad4a6a525bccc5c98edf9888ba4b2f24aa9d5c670ceb76bc3c14c4e9829f5d8331762d63f6b2dc4b4cc6c9824c86096a81265722d51547cd92fd229f338bf1b29ea42b96f98e18a8f9766c962b9172914b890a7a9f384852949957860932c54f51547cb143c9c5795d87858a82c54a5be63a4e4a64a43d272bcc78285792e4facac509f25d8a9d0c56fa9c879bf298c8c931e3eff) (k 7 15 0x119bf9be8885a9be11cee1e8fa7c4f93b2195f1704f90f3b21b1c4a6769510f47e4e6388f9be87a7d2121e93b1c876b06f2d4c14f90223f274ecd710f4fa82af29d4c93aa249e766b8cc92a8249d0fa19022744fabd2d8b98c27d5e539ae13e40d0da72dcdf318afa1e8fc9c4fabcd7b58939ae5323eb755ea645d271b49709d0dec193a7c6733)))
(br 93
(br 145
(br 89 (k 5 11 0x4694a5090aaf19c57a7c33a1c529c25790e23172529c25790e2b09f21d725d4c5529c233) (k 7 15 0x37c6f2d427d11454be254ae2789527cce3188ca2aa905f21a7c6337afcb709518d7e7f115548feaf0e12bc3b5490218c6d4f8a94450f45c378be9f21a9c45d3b0678b98c43cc737d0e5f9623390d7222f753144393e4352892a2fa11b5c277))
(br 89
(br 135 (k 6 10 0x2d46ba5c4fabca70c9579ae630971d47d2e9023060a589bc4ee5e58a0a319dca9a764947e2be5e2e48131e864bcc687) (br 143 (br 99 (k 3 5 0x8b95a4aa1c97) (br 169 (k 5 10 0x5aa679f37c4f49c9f09e6fa4e4f9bc9716a4ba4e87) (br 181 (k 4 6 0x2329c95264b54339052187719c9f25cb6b9) (k 6 15 0x4b90a4891a45c8d2450e53ae46b94a70a4fa70873843333ac6286b9a8df431a748c8d78bd14a7ac6708e14c50e6bca449cd73186750d274380ca8ac69686c53a9e5a8b529ec6939bf3b)))) (k 7 11 0x122bf52c952b687494a6c853d0c9386229dc5456e4a9989f298d94f687050bf469424e9052c4bf2544092a4299d3e1622ea7c33cbc48b7cb58c6979bebf3b94e13e97ae49792aaf4b89f129ababc378ef2f50c670ce9795e2317e4f95e2b12f50ec69398d0f17)))
(br 153
(br 25 (k 4 7 0x5ca7c951fc4a92ed713ebf0958fa2ea7) (br 17 (k 4 8 0x630ae9ba3e2dcc6770c6d72866f95ebf17f83) (br 9 (k 4 5 0xd72fca722e9716e6fad677) (br 181 (k 4 8 0x2c29bd7e4e879dc66c7cd7) (k 6 15 0x5f53cb737caf35d571ae385272fcaf35e8617f431fb4e3396e6f98c37cee384cd53c3bc9caf16ed73180c5c8b73b9ae50cdf5f86c0c70f2dcdf5397f83)))))
(br 161
(k 6 12 0x8718c6f16a37a7c7f0634395e4b92ad713e9e8632d4df8f90513e569524e98e2e2a69f31cde578febf22e0da8717d3e5494b2a29693a56c7cdf1aa4ec3cc61be635ac26a716a378fe6f91f539ae53)
(br 49 (br 185 (k 3 6 0x9f29ec66fc7d0f) (br 193 (k 4 6 0x2549f0b73f897c5d0e4bb5c97afea7) (br 201 (br 135 (k 1 1 0xaf) (br 189 (k 0 0 0x0) (br 111 (k 2 2 0x45caf) (k 5 15 0xa78b89529cd714f1f29813d4edb84617b0e2f97e8717543b6e7722e7f1aeaf97d8cb7)))) (k 6 12 0x10f47cdf1bf271bebf87e4fafc5bb5c4153b8aa7aad9ae2d4a71524ad3c53adcdf8f866a4f7f0ce29a7c872fcd729c3f95e2beb62bc872f37e2f63)))) (k 5 11 0x43cb5a5b2737d3e771726f07760a5aa8a5cb18df938be7f2bc5792ed7))))))
(br 45
(br 83 (k 5 10 0x9d3642745892a29ccdfe6ba5cb511a2352eaf172529fe2a4a56a95edf) (k 7 15 0x1b25ac7d332a6219fe2de668fc3c11f15d4b58a42c52fd2246b7c408a51f4e12e5324291ac7082b146fac440962d95c88292ac523eb17f9ae9706c98a8a8a75b639be1b2b91fe7d35d2e6f1b24e98a4a84c9f52e4891aaf21e579be2bcbf1be5fc9c275722754a57c3c2be0a5fbfe661794b4fcd719c3657252c3e3e9f))
(br 13 (k 7 14 0x8504b5b8a7979dc5f18c37a7c495823156a871fe6b8b7d5b0e21eb9252a8a3effc98ff21c915153b35ef623ead8ac532de4e29e93ae4ff35e66aba5c2b88d0d5214dea72582b3193e10a4b015a9daac18912bb14629d453c550eaf0b15c95e244af2958a4f8de6c97edf07d2148d3b864ae52e3846a8ea3c94a889724cb150ec7) (br 5 (k 7 14 0x57962871dc52d3b5c9aea99fe53d6b2d64e21c97264b5878e12946718a87638b949c916fc7c339be1795e2e4ff2bd2e1fe3aa5c8fc3caf43e0c3fcd74b8bf6f90f1ae97338de57ccc21c963193b266ff35d2e0876a90a4b5784b92c9127dbea7) (br 37 (k 8 14 0x21a5c8a86a9029d386522ddb225d622458a77091629628711a20aff45d2e15e63b14b14391731c4313cee570873387d49d533fd0f4b92f2dc5317c6721d8e1ff2758cc7b58c78b84b91a4e962b91bd3149c5fa45bf1f05ca4e9f1bcce12987a2eb949c64962ff35d2e2e4a549cd53fdbe3149d3655f330c1978871beae294635b88b9924a96a811d44ea34b1244878b199bfd2e122278da8714a4b93a469bc5c95248a155e23f21040ae4911d52e46ac49f365bea7) (br 83 (k 5 8 0xa535c7766c6310f5c93d4cd0f7f8636ba5c5c94a7fb7c37c8731ad6af) (br 67 (k 5 11 0x304a91aaaf31d97628c54a4c24312731d8a570c749cff62c7c8792eb1) (br 79 (k 5 15 0x2bcdf1c25794a6706335c182b1484bfb58a63199e4e7fa1e6fccc2f16a4ba1f1f) (k 6 10 0x274b58f8cc6343c6a91a5f94a7fb7c4291ac718a64927324b13649d5c88f89182b153d0a6b17f9ae9711aaf)))))))))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, true), (149, true)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 150 = 0 := hmem (150, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1.main
