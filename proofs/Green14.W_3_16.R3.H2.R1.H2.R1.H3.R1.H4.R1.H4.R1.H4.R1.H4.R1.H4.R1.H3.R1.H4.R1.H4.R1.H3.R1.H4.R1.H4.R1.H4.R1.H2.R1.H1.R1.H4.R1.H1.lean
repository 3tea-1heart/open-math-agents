import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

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
    ClosedState 116 238 (0x8100080001000000000000000000000000, 0x404125c760000400000000000000000000000) ∧
    ClosedState 116 238 (0x1000100088001000000000000000000000000, 0x4004925c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x1000100084001000000000000000000000000, 0x4925c768000000000000000000000000000) ∧
    ClosedState 116 238 (0x8000100081001000000000000000000000000, 0x104925c768000000000000000000000000000) ∧
    ClosedState 116 238 (0x8000100080001000000000000000000000000, 0x104925c769000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 130
(br 86
(br 104
(br 148 (k 6 11 0x196b2a1448acaac9b452e6a97a665668e9fdd40b491b4a7aace64b6ab22a5724fcb9bae3461842a3d1f5c89749d232d27e6da562cd3f4ad5252d2bcb8a9abeacc1d574466a37da64d64f45) (br 84 (k 5 9 0xc331c8f25a23d1f66511a2945626d29eae42ce8aff) (br 92 (br 158 (k 4 7 0x222979ac8f50c97da52d) (br 150 (k 5 15 0x4d52f4ed3f42f73610d36d51425c8534de5690d285824214d22114511) (br 136 (k 2 2 0x14524f59) (k 6 15 0x12725d7db0b22d0b1225ef37524f6d19dbad648507521491baafba511f44eeb8d1591be86b6846d666a939a745)))) (k 7 14 0x1452ea96a8ad08a2c318eaf12f6868aff15e7fc442acc713f7f9b74528a9fd4463cf4d2d088ba7f4559623692f2a8a7b9962413fced8465ba8c76e96ad28c73ff1a2f2b5cac95ccc50e671347d5f34c34a2e9ac9e8a45d274d6a223cc79e893d162359))))
(br 84
(br 92 (k 6 12 0x20ed325ca32bcc732c23ca3379b64acdb6598f3308a3a9966393e6798434e5650ef6a993147db663b0c49d4f0696668ab4cc596958ee47c5c33da6a7) (br 87 (k 3 5 0x59b6cc533cc7) (k 6 15 0x24c7f1ecbb28c8b6591e37c8b5994e43bfc6f8b34594e37ca743c4c9ca22348aba9644a73356157b54cbdcacb3948cb50d5309365cacb329dfe1354ae5288d1450967951053a44cb328d8ec3)))
(br 74
(k 7 14 0xc7244a5194ff1864f91a31d5f791b6262a29854b2ed27618b0cd48d49d0b579611fc8d49d0b438cf2c52329053c8549cde93235a66399e1fc470bb95b4c5db6cc7618c75a842d074323e2eb909db4aa289)
(br 154
(br 92
(k 5 9 0x11a5791f9994a4e4bb235868bb6c45d966da7c11ec32448533da6c7)
(br 68
(k 5 10 0x693136d08755cc41145d636b208b59cca74ff4a467cb45996a252db15e9f2cd172d6b339)
(br 148
(k 6 9 0xcb2268f8d395a1665b1c34ccb24d6a6f8dd0de46b2d86b32269994f5794552c8996628ceb395eccb61b6c4cdfe899133495e9f)
(br 156 (k 7 14 0x104150b4751fe48944b12265388f31d432cd8631d5e50d3330b4f29dfe6906930a86a512b348b5b3907bc869628ff275662ce86190ff654a52568994262b6d1718ac713a62976b3348a450dfe1b659a1e261bd7316288d158631c19578a2b1d1736c5a4b495996c745c8baccd26e5a56d5996459d374d0d34cedf4639b659e05221b72b19ec750c5dacc63c5cb0a9f27ac8db45c85996c750d4a39) (br 196 (k 3 4 0xa6dd4a8e3581) (br 204 (k 4 7 0x30caf052dd545ca8c21856b59) (br 36 (k 5 7 0x3fcbd96ac32bc678c3244b52e91a1b48bdd46d93f45544d359) (br 172 (br 28 (k 4 6 0x256db2a3172c22b99667b1c47976b3) (br 12 (k 4 4 0x9f18ea51448b9665858e69) (k 7 15 0x6845798779534488912894b7533a4fb82e29c549f22ca99561465e7431f2adcb0add536ea6904ccce6920f9f33f3a5af549894a61561674d26ea9bc91456ea9ba54f49894a7f95f8d1669e96b1ff79958a58f8b353d3d93e04a7a628ba7a939bb51))) (k 4 7 0x18e6d91643bfc5edb68b9665ed8ec318eaf)))))))))
(k 8 15 0x18e95a7eb0cb4becc46d9662bcff349133fd2748b2a31d6f3fe63390ff9cb2a4e663790d349d0b9ca23592a65d539958d342db69fca42ce569f90b6da2e890ab2ec8d42db64f98eb918e6fa2e4acc71a6db1b6877f86da1d59515311a6262cd1712b939a6c70df2eda6db618c7216db5786909d34ab236cb394917449144e47234d2742e522cd17348a7a8ab2ca539288a5222163f8c73fc65c2ce4790f359528639669f8c52bd0b6d9a463836ed269565292248a9f96b310d23c912166692255922a446d8d23cab2a5e09b43a922149395451218a69a86ff27243c4c639b631da63fb0c639b6af13925289228a23c96d51569544891e452910628e672b4a94da08a9e811522528e5799c9b429124624457399)))))
(br 150
(br 78
(k 7 15 0x7facc2edfe93b14d70c7699461b665986660ba954848faa4b3152c7618614e56a53932b90c289a9092b694d5755c53d265739514e4c8c3184b529c995c8b929cd27f8b931cdf438996bd144f5524c8c72a57222c6f185b12658a5384cb6daea518e859b64d46d9c9764d64e91)
(br 70
(k 7 11 0xab3fd290d336e6636d8634cab5a932b91332adb62adbeb325250dfe939354ae264a4c3a2a62186a95c8478c2a92e54acb0b9265b69f8ff2e49959b5c4c8d730e5230cd715265a951e30ccf32c9f2cc975c86186b5c94a4899556d1)
(br 98
(br 54 (k 6 12 0x1133454a57b1c938d1899af5316a52aac0cadf29d526c8f25892a4896aff15e6b857aa4d7b68a9345a93492329) (k 7 15 0xaf164611d4ff194909a291133184a73a922b90ca48ac41c4591d461548619c97268a943653937cea588a230ad46ca525ca544e4a94a579458952cd4e2a4954c89ab2e661a463a95be295a23d0d24aa625c832aa4b50b53a8cab92545a1d0b94a52a2c8a7a5cbb37e424ccb5b89a24d))
(br 90
(br 54 (k 4 8 0x264891969aa62529af391be52b64a29a329) (br 46 (k 5 9 0x18e592541c4915993e63929365514acd4429bf21172529b2d1) (k 6 15 0x2e4a508a948a2529a2489122e50a6fdb43ca525c94a48912351125c9be6ca55390d937d66485966b9a24d02db6899a2a62265721d)))
(br 82 (k 6 15 0x1714452667b1230945b4aa49598f3915290a6416e85b1cdb999864cae4618c237a9e4ca545a572d48b49847f549320fe9737d2742db2d11a24aa9c42e422e49942db62e499365a2d7) (br 58 (k 5 9 0x36e66459beb329ccb35ca2a526ba6214e99ca489489b212954966c30c33330293a657295) (br 54 (k 4 8 0x37ca7344d7061289624ca6248a54cb) (br 50 (k 5 9 0x29c8f32cd70a9699b665b44549224484b97630944bca65723446ba0e8fae491949b295) (br 46 (k 6 10 0xcb35c63ae46591229d72a9053a65724f98ed11a24d4f42a4d114529444909a2995c84cae4d94a5fe2cd8e95) (br 38 (k 5 8 0x132a79bf210972dc1d5c9224fb4453c2250a3097693a657295) (k 7 15 0x57aa436e664c863cccdf598cf5382d689ae19ea7344d70e8a7ae4894e79a29cd73467a690d2488b329c313445a9e9449eac41a279124590f4912e4a212b3090a5d912b94ca54989222666faccd132cd716945344d70f463cc46ca452a45)))))))))))
(br 158
(br 92 (br 156 (k 6 13 0x13144c16b7721cc3ac95954e8a89cad2f257272665a90bd51aa5ab0bad32a10a21444521a5293094ea9) (br 192 (br 70 (k 5 10 0x32d4f30c9934411d5535da25492a670d1aba5ea6e1468b3c689664fa16b5) (k 7 15 0x5a9663c9aa4c8ea68b4d0b256b7079528ca3a92aa9052a15a2c28539a2851d459a16b59a93f252d349c5acd52a45ca734495295525d19e2b288a525d24e994a9276a8599750b5a834548eacc9a2264673452a6ab0a34c7f49d0b5a8b335d3153ccb2d47a1d14247b4a53ca7174d14291730cd14a9aa2d)) (k 7 13 0x161444a5976b7a4e4bc954edc445e4f592e329127cc9992e964b8a6294aa499a5e94b449f9b64c571614b8a54b892a5498450d4db8b0a234a5548a62e2a4b3266db31d8645cdb31e9e2cca953893a8f4330e8ba4f6110b2f68da449f7a4e96a1a3bd12a85276d24bd27257623332b4d74a4bf1ad9))) (br 107 (k 4 12 0xb0a748f3553993a5f17253354fcdb252d1) (br 82 (k 7 13 0xcb284db0bb8b9b76f1356592a25eab68df444da25392b6114ea7a2753045a3ca936d964a94e2a49968d144bd136892a508d12554e5705c68b17584ab36d356592a539942dd0b50a9e0e26d34447aa53565b1c1531736d2b50d351ac54a65969d) (br 87 (k 5 9 0x36ca2a3c68ca4a5946859b634626a7b1c3652a16ab328cdb68b546a9a2ab) (k 8 15 0x63accdd12bacb45350ca3446fa552b478d1256b3639562566896e5889524c6d59a3c47ca46891659aad1a1b4a924e4ca7294e548baa694a564cd64b0b52acad234a52b88b329d524a52b454e863acc9ab2d6ac310a6a893cd5534acc3ac8b323d555cca9a57592a6aca87a93029ce54a8ad247a876d20953a2899cad35989352569336c549b6639a2c32a86ccd49ad4d2b344be36c4ea526ccd46d95263996539a22c4d16eb0cd313)))))
(br 110
(br 97 (k 7 15 0x36529224255fe515394e9815153994cac9daa6a189d95c8447c5c11283a569722e6a468972656e16e9d5d9314a4b75192b57b6c95899b0f2b4e91eb325e9a88d2668a29dfe8888d26652d115e4992e4c93a25f2b5094624e9ccad6ec7) (k 7 14 0x2ccdf2ec4acc75994645cb35d863a57594e49998a44519666f8a32ccdf264d148c4c1173465689b544ccd195a2645b1c8f59889cd53f4854625298c4c6b4acb36d899a2e53b54574a576af18e5796e34489a62a1ccc50cb7999a32b5994644d2b2cdb61436f91653cd422ca7a7ad72b132db34596ff286499466585094657d3c9945db68984ec5d66d7))
(br 78
(br 166
(br 136 (k 4 7 0x8fae4c34d5393fc7f9724894ab1ab32b) (br 144 (k 6 9 0x35ca94c8972a51653d3c29d727fdacaca7653e8a4392250ca2a4ca352c5c2a539448a94e69e25c95134bb52e56c3) (k 7 15 0xb91feb7d64acb62c4b64bab6379584b0d449a861a9eb929e2e962a94a9712549926869544a508d1d4a5b88a234ac2b926450d619aace9fa2e34e560c892349335932d14555799a86b23ca730a54a84b31592943b9d1345ca264cb16562b2a294b2b555338b91335d3b5165f39)))
(br 206
(br 162 (k 6 10 0x8fc853f4d42e4774fe424864e4a8a1a27592c469227399ad842a5299a94b90c1c29d864394a244a5269292a52b2b) (br 144 (br 149 (k 2 2 0x2f359) (br 131 (k 0 0 0x0) (k 6 15 0x9d90e489af4347c2869fa653b1146f2d4a75c8a71bcb52548b36dae2af3b5553952cc592b43618c361d6b48859d0c5f611439d9b6264d758d3b659fe77))) (br 148 (br 186 (k 4 6 0x2675336d2b4fc89a16a5a665665735) (k 6 15 0x955c4a931d2b4fc2cebcac2b33166a4ecff6da7e32d8e959350acd566a894ad69e0935d6979cc95339)) (k 6 10 0x4acacb136117244dd41aea1c5cc793985133c2d6575958b3a87171aebfa27274ac89b12c59a9074ad53392b311))))
(br 214
(br 190 (k 6 15 0x166c289b395a5214a4185698fe549a6724e4a72d575948695c642485114e45a48429cd3393a932b90a924672b8a53a90b72a672b89434ae42a52a229cd73297353d07546aa2e52b45) (k 6 11 0x30cd7134c5252a1aaa615212a6728889c9b2468a35530b759aae46167288a52b0ea42e4592a6724e4b95d66a88a942966fe64a94e52932889a5e83ce5115855124329aa92b45))
(br 222
(br 190 (br 74 (k 3 6 0x5657144535354b1) (k 7 15 0x2f3394a5212764857944571b9aeed7ab62ce6bce5514870a45cb929cd7a78d8952b95649935512294d783d5430ca948517265724191230d1e6c8d95391736dae6501672735cd3852a672b886455134b1288ce66a5a57526652c5)) (k 6 11 0x5c57528aa8c8529322daaa2accd48fa2294852972acce5519a94390d54545599a92b908b96a653850a52ea5aae66a88b14ac8a26a96295))
(br 230
(k 7 14 0x2577d342e2b1245d2735eb2488c744cdbcae146d7041ff7d5cb52a91ae61ac67f85dd6539c284ab0a83d857156551be8d34fcdbaac8441e421599ce14955571b292a22a673112e290a7e4fe9e83ac22aa35a3eb923ca7242a135cca2a571da861b425460e9fc84619966b9426d097e357294dc49a166a90de61a2e42d6a3aae52b45)
(br 190 (br 162 (k 6 11 0x2e5671966b2228350c8f29cd70316e5111d5722e4ff2cd52951722e52a4d22e6da42bbae683a9f55) (br 144 (k 5 9 0xca4ab5c9da16cb2975559caa8ca2ab274ef42b4d0d0727294ab32b) (k 7 15 0xbcab241eaa1aeb3a9f170c75c94aaccac45cc395b6f0a1ae62aa285e14da17252cad2f22e598a595c9cff54ce428e6929e6b8692c626889275de2e97d54322cab4a69685115cde672b885c8b945d114beab395c71a6149109c9a571c2952a541ea24e4893646c96361bacd459e7254ae24e559172cca45a995aea34a51d57cace66b29))) (br 162 (k 6 13 0x31ca95c84cae4ee38854ae50647863b0c872e5425389aa16db6b994a9a2e9fa43552521fcd3175722c55295) (br 136 (k 2 3 0xaaae559) (br 148 (k 6 12 0x859a49c9be486aab0a24b0a9e4849ccd6aab91c4b88da4d0db2a57265061ae6d29aa5426aa9b3339486aab0aeb952eab092ba9) (br 154 (k 7 15 0x32cff35c51097d55859c831ccaaace6b211b5990ae21865399430b16eab91756e571628b4b8aea20f5525465644b5ac954b10afde672dcb12b88df19591ac883d66aa1858a6911347e9e564693bb2e2a4b983e5434234ce4ca6cb12b8aa2ac87fb2ca7314ee2a60e56656a5) (k 5 11 0x11754c1a685d646d315c5c29532b4bc3fcca62895af3592970a52d434beab21)))))))))))
(br 70
(br 166
(br 107 (k 3 6 0xa2a6b1744c6ac7d2f) (k 8 15 0xb92561864cb6d726b1c445c995c94a7f9dc265b69599e6a854b6cd530c995cc4c3b9aa36c9f2a572831aa2a572890d912457a24996d93e1219ca9642b6c9f5c8b954a3c549b234cbb1525092ec345c995ca540ff95a3e532666645a2e619454e517485aa44c916facc1968a5162612b4d68b3345c54966c32657230d13296c2152c2cad2f257211bea8cd5fecb08b932b9172439ff311a71a3555312f484df6cbfcdac5))
(br 206
(k 7 15 0x1554a45ce6a6da7e95ac2584aba232968d14ccb6428b2968a2298da42d5862ba624895e6668a276d130cb55c93b4fe524adff211a166581364ff9a9455862e061b44f24c9534595ad24d52b8893f2666a9be88d15819491751535606624c494a2e95cd44c5175c912a99c83485aab14368a2e619439dae45ccc483abc95bfe438d)
(br 214
(k 7 14 0x1395c450d2f90a668fd555144434572d4aab29253311721a2b9aa92152b02988ff4c6a3350a9d4aaa25c612ec7937caaaa73255652555619cd144c4a94e68b652a6a38a7a869fc8569606c2486aa4bcffa8a2227f695447fc866222297ac38106d348a294c866a2cc345522a4f39915226ee4c38b5b5a9edcae497a23292569fda68b6d)
(br 222 (k 7 15 0xdcab385485112de7fcc468aab290ffacb32c4a2294a6256642605592d6b9e5672565994a6e254ea3352729092998d94688cf971b599f791a36516e85a6b59544ca17471284ac8c5654a9432dd51aad1411397ad2b3b44db15234572b4cae8a1532b28a97a76d1949711864caa66211f284d76c8f2cc8d12d57294e0494d166a1875326aa7ae495bfc4c9525cb534520e97ca6436d) (br 198 (br 162 (k 7 15 0x1529c932db33cd529e36ca99c93e5a8b545d9e255aab907952a261868baa46b27cdb5c9fecb1be5aaa22e4af484452549a3fcdf5d962b31399ab5c2e4652c3b5556b235c4b90ab9266f227d65548dfcca5212e42ae4ff30ca521899a52972be94d2c8537c9a44cae2a465ca4c24a59ed1) (br 152 (k 5 9 0x32b0ca52bcd7152b89074be425a94fc0a72b926a90bfd29) (br 148 (k 5 9 0x4cca5a72c317243d3c9a935685865bcec173399a9a31324295a7eff2bcd7) (br 136 (k 3 7 0x15135d695955556539) (k 7 15 0x4bd8122e97dbc4bf02ab66497d4cff26a13bb6a6aaab45172657253d5e2c26faa73b50d654bd55332a9cd4b29079aaaaab6192f555357fc84579867f897aacff9ad44172529ff8595a269796f2b32b4bd179a8b329497a2eb9548c3166ff2964339))))) (br 162 (k 7 15 0x186d132cd71a232e42990777f91e68966a91b64cd3e30d525e58158571688a230d33344d24853236e22604699a8d14cc9f265114d468ad73226ab336c53d86a9dcae4659ae346ae344b3bf9336e65e88ca4549114a5a369) (k 7 13 0x15114a48986578af30c65b08c3a992b2b33b4fd694bd315557232d4f4adff214441a26b9b468a16d2159b0a3f3b4fe43291296250a4a4b9c08c4a1494e04aa16bbca53812256a2e4d72d43d1546b9b5b21e4d92d7622525ae046bb673335)))))))
(br 54
(br 190 (k 6 14 0x1455453137d2962559364892642d535659ae515a2a52cad2a62262a954ca5b4aa2c526226569a2b541847920c8b265966b8b331cd74a9132ccd76a8c0a22a936569089b1d4a2ad6254ce58b4d) (br 198 (k 7 15 0x22d96152cb479064c94e6ba946c9454c6f2514c2950b4a96269895e6b91148454cc5fec5354164d1348890e4694c55e6b82929cd73454a2cc9f31cd15a8605523c9ae5296b3559569545112d25acc58a515ab6d) (br 214 (k 7 13 0x912946922657986ab0a95292aff31cd518a5e52a4e4c56acc419673450329a2ff44caf549ae488693449914268a44af0ca68a1cd742888b6469264a928a88b454a1af29166629af315344cd15aa11294cd551264a55156b6d) (br 166 (k 7 12 0x6919487244af35ca998f551348993224c9922d961a4991524cb2d1e4189f539aea50d72cd1e23ea64acd9485fe544d95a58e951aea9889a94af559394c4af63898a22d2a42a91b669b65697fb147fa265998a42cdb44daed5) (br 106 (k 4 4 0x6bca495ae3310db68ae345) (k 7 15 0x27cc718e988d1a2d2c9898e948f46b9a327186df1fe57887244af598db6889126542659ae8526263a221aed99a84453399a2952a508735c79294911a42bca5c0aa66a88acab4aa214ea99886fa844395e68a42a92d652c5))))))
(br 30 (k 5 9 0x9517254888ad2b926a89b1d2a5d12aa894e65a869a89554a9490a72d5) (br 38 (k 7 11 0x12b0b9428ea3294b454bcac8a56a68b311a6628ee458d732e2e25c85a7862a94ff6f987211724e4b91552258921445391654a172529ff755e4ea08b39485ab85055216428889f53c5ba16a8de453d726bda495d668a95) (br 98 (k 6 10 0x14b1335d31172b098e899fe6b8ff9883424d722e6424aac2272b9c298e55036e66a129d724e54a4ca4375) (k 7 15 0x2e4d7052a50b942ac22e573c691290d540518e5a68a2247fc85615146d95c4d5664cae4c7428852cdb4d89322c8ff36ccb35cb931d0a650b92250aaa8622c8ca751fe1433345ca75c8b6ae5551947152aa45c98e128c72a8b254e144c952514850b38b9354c4d9998e44ce8a98a43591451110ba2a22c6a42995c828cd51148495d15fe2e4c33fc2e66b132cd8e95)))))))))))
(br 110
(br 97
(br 99
(k 7 15 0xcae24275b244dc42aae28ba62390db22c7b478be52cd61ac7ba1a564d5238f849a54ad59b24228aa328a49126ca429ccd52d5541566a318795bd34ea6929ab0a5e2728fb6d2b52d3149cea1668fa57355152734ca418cba2cc95155920ab352dc6534c44938db2672b5ba3299)
(br 127
(k 6 15 0x5b1ec6ba2c2fe339425796e8b358a66594f2b15a8c91665927116df25e56b304a5b9534919c9d45d444b19a8a33f935469398cb6c57d71445299a88d2668ad1)
(br 148
(br 90 (k 3 4 0x12b48517132b3) (br 74 (k 6 11 0x2252349cb2aaa14ea5a5636e066a49e5a595274be8b9f0c2594894ad2e5d9192253bb911141c8fc0969aca8b85) (br 50 (k 5 12 0x1314bac4af2b49d9a8accd6724d4b746499a2b6d170991a68ad1) (br 162 (k 4 9 0xc9135466568ba42689b64513557d196d9a255) (k 7 15 0x3445bacd171392ed6edb1074eb4a52caa6896636867efeb3a42939468891b6d022cd29d228fa469a3599c8518a6e15421d44956b6d172cf0236cb33465b3511a9684d54d6da57814e4b33446d4b4eb65)))))
(br 78
(br 104 (k 3 7 0x1892b5714448d51499) (k 7 15 0x2b3352d49dd149a89c9b28ccd54d3a91a2d53288accaca9a469932113365a566b96643c5c4f4890ea1fc4764913752b3514b4b6b7aacce66a2c5111d499aa8b10b34d32499a2b6ca4a429ead2968598c8654aa2085a3ecd5194f52d0bb23917a7d159224ec9464a2165193648932622165695552d36519244ea95))
(br 43
(k 6 13 0x2c511324648bb459aa54458d2648db212e225d3952d452725dc6562288ba10f3556545348254e23fa328f64a22db0ad9aa22d1)
(br 71
(br 104
(k 4 8 0x599b229caf2b57d54ceb3526b11)
(br 109 (br 162 (k 3 4 0x2c46926452c468d) (br 176 (k 3 7 0x4895b355549923495) (br 190 (k 4 9 0xa38b12dcb32b6df35255652eb55) (br 197 (k 3 4 0xff6f52c97) (br 204 (k 4 5 0x22f352556526a4c91b55) (br 211 (k 2 3 0x16525555) (k 6 15 0x2962c4b706b2248b16892a12cc2794645ab436a36de6f46d695214e52ddacd44d6de9c92ea5d944ba96950922276b55))))))) (k 5 9 0x107464c90ea468a9af73b1ec58a228b9aa5445c5c9d99622ccb8c88b568a6b3)))
(k 5 9 0x2924d592469329545c28c9525d62349924cb6cd1)))))))
(br 127
(br 109 (k 6 12 0x1314b55525e2cee647ab65d4d54bd398987b19e573314258952518a6d15755952d5549a25acb44d2bc28a9a8d3c22e26998cb51dac13ab323d4f32e6ab2aaad1) (br 101 (k 6 10 0x6f96ab328a2a98a42aa42cc8b27dbe1469fa796b3506fa9e49c4d3e44d162b6df2d5672b0ea8892f28d32c71355551a88932d1) (k 7 15 0x4b853458f668a9cb731c539165b9a28f35c53545999333d9162b66bcce764bc531624aab256f7edf2d4d127294ada5666a9692d58cce561a3670d64e94f5909eb185acc4f85b6395216ebf96ac72a49f2bd2f9584ccb59acec6fc9f61dbe99cad664ac6fa665aacd1615a8c93395accf614399a8f3568c4c2d4a72a66a9f93e63899aa65bd7f54e273b598a753e16a3)))
(br 107 (br 89 (k 5 8 0x19c4d2d4246668b94e5aa745a9214d5852989accd179e93345c998c8eed5) (k 8 15 0x62b2c8b28c58aec85996176659956d246662eccb5396a12b0b28cbb32d1735099aa4a75d8bb8591689d4c14ca75d92645929275973f024d9651a9d626492a3b820e9ebcc2ca332d134596b211335d91e5792691899041ac4794797649aa48b65c5c276e6b092d83a321768308f98a2c51a46292169daa6918dc9191442d534594c604699aa62b2a5aa29844ea8a5152d4e652991aab9975555452a92e44519292a5c853f48c91cb73e4b49a7da791f4b5312628b1aa99b592946408d1ea2932265aa1f4994edb4565454c51e2b94d4d5aa3927a98a724ea5253575275399a929264c9a2a5a6511e4ea466648c949aaa2abc4794245b2e2edb)) (br 87 (br 93 (k 5 8 0x1062544ac5d668394ed515c53e5659a2e3254f29) (br 109 (k 7 15 0xc7354854e5210a925d399993210aaa91253266a3ab71358c9ac8c3ea2e4ca4c9ca96a3a7a3c184b5a669da2c99346265f0999c93334499428d14b9ac6a98e4ccd72b089a5733345176a889ccd173451eb3) (k 7 14 0x4596b2118f2b0ce2696a1394be673b4c4a6cad136a84bc9599a26d5a28d5255131d8d109949c8ba5a7a9792b3348c45c4d8e4cc7b22d3b4848716a4ca431347acc9c92931d39918b39384f98f355c44596a5ae4f2113d6ab4626a3))) (br 137 (br 72 (k 5 8 0x37cb514621d8e75234990a150d8e4c9626d946d5) (k 8 15 0x2b4973449337ca32cc132b72d58e12eb72a4b124db631ca92c4b5659212a4cb31d46465332d499cacd1599f45986dadccb2c463a8cb0a3299a5668accb53e9046f84e91eb312edb166a31b668b2c5c4871d5aa64b1cfa4b1a26f8655f43d8cb614ad390a36a8db588b364d14598eaac9aa2a5936d1937516e54962659466fad62b3352a5295a53999d3446963553e954688d554d192672b345662cdb6438876393e5f1be5984b932b72c45b95258b6c25d5250b2c634ee4ce5668accfa69)) (k 7 15 0x28c99a78b156a3c88b122b4d2ac932c72d2348a39c932d50b1234994448f31cada228f91795a1d66085a3d0eb391842d2b43accfa5b92b47c4facc57355295d843acc91d6d4f47d0b2ed4611747ac44d5554b5623da748d2651131d9727))))))
(br 106
(br 158
(br 107 (k 7 13 0x68a2eb312e831174fd350d63c90f6d29d673327e4aa6ac393f99a2f2313359a4c8ba7e2554f4ce9622f239d916a326aa788b2562e22c98c5e42bb095a9a429a9264d6671307f4b913b789d9ca964649ca46a593585a79393470e44c68a6b6d1a29a8e419d85c0a726599899a76a7e244d5394654659dcc9acc62edb) (br 92 (k 7 14 0x4ac8b91750c6fadd272c8caad4df2471790830a9c6f05599a427d06125cbadf31b171565192e498f23ead45aaa28d9aacc2dcb290879284899a92144c1d4d51a9f155268ce2ea4db8aa21d4a5c291353d179086153d171f66adb2569a85d11d233e8c211ab342cbb19e5db4dbe257334c93f36e9e5154f8ba544ad4b49d3b59a9e9184c94eb38988329cb385844acc9ac4ca751846acd134adb6d1) (br 82 (k 6 10 0x4cd1727d2330aa8b6d0b1566da562324ce2d4389b44859a2952ec9193350d2320cd18592689895a2e8b34556a7) (br 87 (br 83 (k 3 6 0x12b16251c5d21254d1) (k 6 15 0x19590a6a4fd2b2346ccd666485321b685ab6a1a579717d678bacd0726a90a9e830a344db6469214d46cc5d668f27e9a8ca95a2ea7a540f566478b344d0b428795a92ad1)) (k 6 14 0x4aca342c5f4c98ba6a4d666b33446d93395b0a4ac9f36c6066693a966faccd99a8df53e4205d11cfadf0fa6dd3d2a166458bf3527c3ec852b5384c9b6559f45195643d0da24acdf53ca7344d313)))))
(br 166
(br 83 (k 8 14 0x9892f2b9a858dd4328ee8590a2c5d94669a540a258c6672918df45e424488bc8535226e20c5234aacc5c94a24517224b128d1624cd34a891aec83122ab226d34f8513246fa2f190c94492a58e144c92b51599b44c66a4c52a8b9661a658a7e9f117172329fa8e6ca2e98a54184b945cdf8c99fb4accda2d131165695c4fa465294c52a9f8a334c177191dcd33ea2e4222cd72562e2c4952ca4646d9c877919f5663d17651842c86261464aa42ff59a2e6b94a9d) (br 107 (k 6 14 0x4d5394ed3147d23a7897a27354a5319997b5c532db0db99897b6d3345cfc1267d14c996d8db519531773b58ca345c842a69fa256199acc518bb4e54b3d8db22c8f27898aec8b23c2ee6aa1a8d2317) (br 89 (k 6 15 0x4c57105c9feb1cad554bd1f50d139a92b5855b25745257139489ccae63331125dc5ba8e9aced632b294a5e9ac4d721735598895a5f3507d9ac65310bb95c85fedf097a292b2be6317) (br 92 (br 139 (k 3 4 0x97a972b1468f) (br 79 (k 5 10 0x1bc2ee3262a642325ba6b134cc836d976df0836da4636e265d9268d) (k 7 15 0x8ca66a2a52bb44cd309cd3d6b37f5ac789cd3d6b37ecebdb6c5929e8982c8db2b54e67850a7b6eeaa2dc42569561571165063ba673f0bb176db4ad393e91a12b5b91e55b6c6d6f8a325445164559466d99cd46989cd3db644c8fb6f2a29e2865657b6cde4e70e16e89b6dbf21))) (br 74 (k 5 9 0x44d5e52c649911931d4a57b652911b3114a4ac7747ca7a568cc4cfa294af468872453aa1) (k 7 15 0x9989348ceea514348d4b3b176ff2bc6997c1b64593ea59592b9d92b48ca32ed5e831326f9191c45f2ad166984fa94b70faab6d8093a7a666fb1c6fade99b6cfa1272b4653b352566d93e35a3168a95ce51642a9624dbf2150c4c295429d836d339a8df90a86262953f1f057cd5216d93e2bd133fc595c49a4e852b6c932acd3242b88791a5299ab0a29633133fcaf62a3c26646cd62689))))))
(br 154
(br 78
(k 8 14 0x4e4d94a427f3a888d7648d29c9995e653450d989933345fe5adaf5922e364514658a539a2a51fe489273feeacc9191a4c94a68aa89b2052449a246ce5454645392a59b64c9beef489aa27f9ae365225d4c5348bad64fa544d9528b5323191a4c94a68a3246ca443496264a9545beeb4acae66c8aa3484bb13596b8b9a0e7d0fac292a62b5e8a1a29dabe2d6e35923234a72b8d15fe1a4d93254b8d19244ca38c8db1b73b2ad5f147899ae6dca672464b5324649446324eab22693ca6ea2cdb36d)
(br 182
(br 70 (k 7 12 0x4e546d12cc459be68a146f916599b4225662cdaeb510a5aec49c9be3e9664596b990fa4596a599a22e4d736cd1116b39ce344ccdf1bc8b6d96a324c52e4b54f89f1b689b7d792d5664e52968d146f9423b8de4596ad9) (br 46 (k 6 12 0x19d9f999be1ec935aacc46529ba90a2a929a2b6c2326bd3abe948ae6791262b1c63556d10d728ca58c8a2488f235d6a6d) (k 8 15 0x13e51a9c51ae4d70df5c9aedb1be5a8b544acc59b1c554c967c44a8a9ca473304214e872ac7b28ad4df5995f2cc8315ccf2248f252c563889aaca318ab3688d744d311546e50e288c64c55694dd42aeea2aec4144632ad29bab7a37cab99322144632ad29bae3467d6ba7acb456d9f45c9466d9ae638895984e57b48e66084559456a6facc55966d115694abe6791222566c7055c6529ba8be9934f6468adb3e8744cd451a6b537d662ad2937cb9a8e8503435b6b8d18b456d86b15cb533cb32248f3158e515a21f4df2d4898b94f946a735cc51199993349da35aaf26facc62b1cda2d)))
(br 54 (k 6 12 0x2267f95eb3254466ee83a46d70b39cb1428db65992ab914a85a26679a65595e0ab52b7c291bc9591f175c91712a45a8dae35c34ab2611bc6bc5c8b1272ad72df5985cb1ab335d6a8d) (br 46 (br 70 (br 198 (br 127 (k 3 5 0x21c62a665118d5f) (k 6 15 0x16a7d1546916a29697a265aacd21254d145f1e2b9b2b928aac9724a8b968a9452acaac89545e8ad7)) (k 4 9 0x2e4794e472888d3451a23e954b5)) (k 5 8 0x175154b528a939fe98c444396a8b8849c9123cac4baa8a69)) (br 190 (br 30 (k 4 8 0x914c4b08b1085118caf2988b335d927d) (k 7 15 0x2e41a4795c94b8d1228c8d15c8d2648c29a4d118673451a259954b52725cac22d6aa5149ca637527298aaabcb1a2a916221739918d3945d7910852c65552d4891e5625545c8f3751919cd14d25ed4f2d5c95e46d9a289b8899af28baccd7649f42e539a289caccd12e56a5c539172bca72b5193452728cdd4fa1d)) (k 6 13 0x1591733ed14551a44b96a2437717669a1d6312b13c78ae255b2b90292d5722ad422e5a2a51722d566af25e6d94619626d7226a1a5655d439d94344ebeff))))))
(br 78 (k 7 12 0x27f2102e96b21acd1455c9fa2ca51112fa28b8a23457f8909a48ca17456b8d15151152e34464d72b313a294a44445d954474e4a519294c94fb225ad173b7524e2ccc745c46c84d19c8599ae629a3393268a5646b9a28bd163288df44a5b69fa56515a2c2ae36d) (br 182 (k 7 15 0x1311af1936b6c18f19444db532633f09cc65114a5b691b4436e6294dc44a511b89295f571445a227297b6cc734497ae32b256a9dcd3f1b6b8a7f470d764aaa5acc4db45098a32db36aa69fae25c45ab44888d135e323453fa3a626da293436cb54fcc7369a20d72cdb69598e9f9b424652d0a2385a29741b58559919515114c498dc5856d8629726d95939465291b689d15a28d) (k 8 15 0xd12547fa27214a5110da4aa42688db4aca7c8488a52d1359211b459b44aa25f21345714a511b98951b6d14bd14344d72968b6527288a6229f39465312562eb89a244d4341cd1908c912f6d89dae2c5958c54c62e6d22e95b1aa5a542d4df45d6689a0e45d0645d1e4ac8495a26a58ded1a292718e68ce571246afa2ea392397c851122e90cc44e45d2d566b892a16ab322d07908909759153db6257318b97116ab36392b36da3453e891a2e93ce519485311b663a2e46959234624a93141cd79092b68d16cb7d))))))
(br 98
(br 150
(br 88
(k 7 14 0x34cb31269182a453891324a9acad3e8359f4ad34a63130873592ea395a37d3329cb526482126df264a73483f24e6b51cad3e91159662ff1b63fd273784aa43318584bbfe7e911964cc93266976db5c55abc23d966d8ae32c83329fea5)
(br 136
(k 5 9 0x34cab2cc37d665da540fb4f29edf2657213eb2cad4f32dfe6bb6c6da472f)
(br 148
(k 7 15 0x58549625471734d12a68df46bd946595e15e8549d3937cd62bcd7c492735caf4b8afa387d2bd5a752dac08f248a8e1047d244ea450b54b90a9387d2e5be29b133fcd7244b94c9442566a20f132be4268a3434455ab5a735e26a38ad31227cd6a395a4728e2d6da5e69)
(br 76 (k 6 14 0x1968f2acc70d7a49492c8db5485f262b9176a535d2a1455bcee3fd45a991a5c8cf4f1b36b14adf9093b51519979792576b4cd4f35e274d) (br 82 (br 178 (k 5 12 0x48c32cbb549b22892a48d1637d3ca71963ca72df1b6d1) (br 184 (k 5 9 0x3067fa6a83a573329c27db65d9962ed534bf4e37b7cd1) (br 190 (k 5 8 0x292df6c4d115237d8e688e41bf1363a5e54899a466129a474c5b78913b2adb669) (k 7 15 0x11936425cdf6d8db2ed2a688a73023c952b4a738d1be9994f0b35cd11c8b93643934443b9226859764e53b2adb6691131a51612adb42ccb2edbe538db2ada3a115631e2631e5e184472ac308d745b0e42dbf4d4c5b62ea53a6a7d6c64389)))) (br 52 (k 5 8 0x18e459523c8b33451a2e4912c2abbfcd76d8df3465f35) (br 40 (k 6 15 0x13337c48887244af2ad1a1ad471b68d5c8b21f4912e46f9a28d8ca9224519485496ccd45256d364919ae8489a4211c616d98f8902d51ab96244685b493666b7112f165893666b65) (k 7 14 0x8549484469225c8754eccf10cd49fa4244cff2165dabcd72448c8b254d1449cd61f9b246ae66a390579ae48a8a399ad944ae666f81f48d35a8e4bae4a962454ada3c91b493666b711132bcd723254a93450666a23523a111a55a62b889c8b28c95248cd5715b74245))))))))
(br 166
(br 162
(br 180 (k 4 7 0x14f2565288eb4a7a325894a88aa571) (br 140 (k 6 12 0x2ccd31a6954ec8b9fe9d8a924532265ae45d4adb15eb1028b4258de66a9daa22349aac67294933130da6851a0e47d1454a42d474ecd73fd134c91337d6321) (br 156 (k 7 12 0x14b152dc94285b4b2b2671754c45cf254d1752a224cf04294d72e889a9742294d20d2a11957d94a2264563352a68b91f53c3edb43496379605a19a8db2649a9e517e0a3453d2b69429dc899508a7a65356872321) (br 188 (k 6 11 0x2e8d256a857d144569e4b108be3c576866a11735254f21e4d28d26442f0ab68b9a976754c89db66a14f44cd2792c49915a0e8da108db44cd72e84a4aa855329) (br 148 (k 6 10 0x4d5655d454b0a4a92b52e6a44cd7a9a7e53d538be0436d2144e9e4d4a94854b6fa2fa10db148fa2357d1e52a45e43a9) (k 6 15 0x5885321285110df45ca7b8868551584ba28852144293e93b350421c853210db27cb39a9951f4394c52a2631737cda45c7d90a37724c48f92ba988ae4958ee46afa28845d2b98aa75299))))))
(br 78
(k 5 9 0x2341951952e24511493654b71059c4d1a6914b34ca4545ff11)
(br 186
(br 86 (k 4 8 0x34ce519232ff2bd3115e67ca4b1) (br 62 (k 5 7 0x525294e5911714e54bb91914457294a92511115296319) (br 22 (k 5 11 0x29dfe6b8369d4a5899895e5494e46912b11a7a84655f436d392ed4b19) (br 140 (k 2 2 0xa51beb9) (br 190 (k 3 5 0x792c4611744896229) (k 6 15 0x3aa42c4b425d1a5115c8920bb2b94a841a4a5508a40f22ea22a8ee5895b4284c2a59be88de5722492b44cd7949442e9947f87fb0a3bae772c495335e7391))))))
(br 198 (k 6 13 0xb325dbe3e8d78b98f4e66642ae47fcc48fa42a89a1545716c8d94871262552a48ab2e4c79c93912a9445c8b469a4266ff2a539a5c442bd8ea9956b1) (br 222 (k 5 9 0x1291af396c4d95447d14f5ae269d97319eb5cad4fc08c08a5b24a6424cea26d) (k 7 15 0x2b85788913c794ab918f2957389222234a15f6265891335d31a5ca455626abd2436d4b0842c4a563973731be3b8995e54cb99d9af39272272b94c4ff6da5eb3b6494ec422caf469623e9532e43a91aff2c52936c8422d1a5ad7923489a4697a3f3345cda56a2351))))))
(br 170
(k 8 15 0x2926891a8bca4a5634a9a8669c444471a2c5114a4693696a464692e539365b11135cd446d96399172a4a526cad45c8b94c73269aae465ff8d46cd41757d236525289490b3914f5caf2a49299c9b49ca52b56c46d91b992238d17294a732114f36b1a5a87acb9a2d99adb432d4a1236d9568ca954b4bc2ad4a5dc48a2546e24e5ad2e49ca2ea5272a48fbbd11b6d6c43294a3ba0f8d364d236d4b485b16642e869be8d146d165236cd348e229d)
(br 178
(br 86 (k 5 9 0x1f66a4d51a3662229d62ff1355891a911b29ca321e5193468aa5176af) (k 7 15 0xff2bca5129ba96ac692f9c9395458d468599966dac499132a50b136d2f9a8391892a68a344c94a58ad25a8992c51a2d1624c94a3451a4d1fe529ae5da28514f254ac4579ae48989529628d36df45c5a10e4451443e9766a1f58336d2f948a16462244532293354e51126490b064ad5397ca51b6d))
(br 182
(br 136 (k 5 9 0x344c6a7214465a5942c8aeb351965da5691cbc515514c4995c92b7f9aedb) (br 82 (k 6 10 0xa94849c9b21e5528b1bc4e5b64bd13639134f87954ccc24c95a0ebb438ea44e7667b7c4e93e90a9c46b22d1) (br 76 (k 2 2 0x344a9) (br 70 (k 6 13 0x12f484d1296599a23c8459e52931294ce4d9898b33465e22648a626bd25996244bdbe99ae497a6289b64439ae5cce5b61e59d4e4b936445a864335) (br 184 (k 4 7 0x755f428a90b026d3acd49d) (k 7 15 0x44c65099b6d13368fb8109ca52412728589a76988857f8d2578549e467956a110e579ae5cad4da0b29c972b5129a48f4fa7505c9425d14a925a462548a90c465bc9a22aea11966a2a48b284510a12e652d0ad4d1068a1e5234b4257ab4328b46d9a25596e4d14228b42569745aad27d3ad14e792f4e58ebb9132522e87d5a9b216a871a4af33cf2364450b91c84294ad4da2d45d3647a752766b7d))))))
(br 186
(k 7 14 0x172755c4c71a4992923692ab12944a589465392e4ea0f26bdc54a4e4579af19588cbadea3d25c96e5894a4b934cd45f4d24cae2528b0df493c44bea32a59aa741e6fa6c9423fca55f6224c88ccd53958e343fe8a34a4e988fa578755f47f95e939398986928cd40d335899494d5fe5d948d9292796442868a1a62693b1339227195284a5894e6fa8ccd562ad)
(br 190
(br 154
(br 78 (k 6 12 0x54a941b28cced4b891b3711568b995184898c3395e5476248bae4d9469a455e8a44d1accca4a2a4f11) (br 62 (k 6 12 0x16ab94a4a1aae94d242c4f28889237abbd2446ee4d2549111a5795c90755e521beb18cd144ecd741d23a58b935d23b3a4e97894b1cd12ce27391b761) (br 54 (br 70 (br 168 (k 2 3 0x954bd13) (br 108 (k 0 0 0x0) (k 6 15 0x4a549266458a3a7c952c4a56fa2e2e5295256a30d15c91294668bbd069a49795cb128ce34d0aa66de64244af5c86b5cd47a2a9339))) (k 4 8 0x348ea58d14b536448de551)) (br 46 (k 5 8 0x4654b453fc3aad422eb935cffa28ff4a47a12ab935d6a8d) (k 7 15 0xb94c43fd132bcea524639e59952a3215669966871e49512a3096668c4cd0a3288b6cb12732f46d140d13484a9ca3244e524ad151a2d0794395e10425572488821c9e4711851a2349588962b5162388af2acc6bfd294696a3d)))))
(k 5 10 0x42d4722652cb15deae4ae5e2a4d19c8d183ca48c94b94856b6cc745e62938db97c44a5))
(br 198 (k 7 14 0x1495c4d14693b1115ea88a10f3456454a1a74514966479a2a953135caf09f2cdbe34cb350d198b95363ca59989f5aae488a924668aff4681a5115ca32cca728d625490b55c8d2c4a93713e834a326c8df4cd172d5728d2953b35) (br 86 (br 154 (br 230 (k 3 3 0x5153914b51) (k 6 15 0x2d4b10d2948f24a581dc96acc952286b58f3138c86da23192c46961722bcd146d96297945c887a4e96a274b5ccd84b0b6457a2693ce45792252a2351)) (k 4 7 0x25fad1523ac44445fe89974346528d2c4a5)) (k 5 13 0x1355256958468ad2253451a46cd2551243619aa35892648ca957128b11))))))))))
(br 90
(br 158
(br 154
(br 108 (k 4 6 0x172689ae8d2942093a9894ac9) (br 144 (k 5 9 0x2349d0b3b78a5b08b3a998ec91e43e8df326db29097296e20c4a172483dc652b9) (br 168 (k 6 14 0x31d114c43693a4494252850acca527c952884ed66639a252e247241ee288ae479302b88a22ea2252d2497953abd64c9) (br 198 (k 5 9 0x324a5564c72ac4ad574bd1ab92ae83ca4aac446b95ea7a26b6a625297375) (br 204 (k 6 12 0x50d234ed1705ca92752948d15e6194ac935f02611664594a4a4b16399e30ca52bd922cdae9729e99a2f4b0956190e9888d5c94adf) (br 216 (k 5 15 0x302b681256a248d0851117431d12b10e45929458a22790ad0e45d0ae57a37021ae752366329) (br 210 (k 6 11 0xb0b24b92c2d0ca441cb13e94b491872dd9244ab2638c4962892955955957555613428d295115c863992108a27d1926d2c511172889be65a365381) (k 7 15 0xb6a62c92c2791ae898dfca94a35c89326db490fab6a63291315c5619494ab9162294a3d85923c816f776494a58a0f61a4961ac8585122ee24b1564a5166c9638c34eccfa98c4963134c4c32bca514b5955859b0d1316eaf35ca79bf6d2aea5cc4abd66520e41a68730c935995a2bcad639a224d3e7513e2cc9fc4a34a51af34d574ad1a94d657381))))))))
(k 5 11 0xdf90a56248ae9f8df63b24b116663a564a9a311276859494853f31cd13e93b1fd0b49d7329))
(br 162
(br 150 (k 6 11 0xb12569093e2b52b125662cd8ec911348593a92229918e9092a236e2528d12552f88ae489aa6ada7685ca42ad6b32d2b9a921858adc4d3342e5349) (br 86 (k 7 15 0xd0de40934a90a3aae47228b33b911e2bc89a166e5fe3e95e513a8579d7425cce54910e6191e2b95e7f892254cb3449f5cd644e626ab946a5889ce55741d1b2910e49cdf185869f8b331d5ec912a4c696c8a5f11) (k 7 14 0x9531c88992b33445c9fe2fab322cd13e8d713eb93470a06b61926b92ccd14aa3424ab29c949564b25c99256722bcac2164b91aec92870a4a85111a2ed65112c4953273a9d046ac2391444e8fa46a43715c84fae497cc9a15c692344c733cd730a83ee4b99c89999685d9c6fa73134865231d493453952853a52b331d936d)))
(br 170
(k 8 15 0x604b95c529485112c4a51226f53144af2aca924bd135e59904288ce5210ee689138d5c82bae559524926c92194a3425f891449dd6529444b19c8754a4b12964214b4b4bc515c511a88b929529444b1c6a741a289124d9468d128c9f5c98e4858d4e8d16345cdc421485590ea90944fa0c797b32c6ae521525592e89dce55794865956d127cc752db444ca325431cd165cbd2113915d895ca925d18ea59a932588689228d2c4990b327cd14851a4cae65250e232d)
(br 178
(k 7 14 0x94a5214e4592522ea7311324a52c432d4a6389caf2a49d4fa31cba948b327cc764db4950c3244af1a6ff615661f491295a26b92a8d1fe9d95e0e5869492f366da604fa988c32bc449b2ff4a51a60531888c32bd92ad1229588532cdf9093e1fe98b24994456629579688d1484a5234992c5562cc952b4d1639532433b42e532d)
(br 182
(br 154
(br 100 (k 4 8 0xa9a532127c2568717cc32bd1eb3166c7) (br 82 (k 5 9 0xcb09d3fe7228d72a49b2d1196479a232cc35cb1c9f) (br 148 (k 5 8 0x9cd9c47cd7b095337eea53d619cc4c9caae9fc846e67359) (br 46 (k 6 10 0x2969794690ae47907d244b92896755f133916e30d8e4ea5a2ca726c8f3491b22cd72248ae7f93a8d) (br 40 (k 6 15 0x5c4fa4892433d5a369222cce42bd5a969227915e6bb6451ae434d5924ccb35dfea9956a48522493a6c8aca96b327d728d) (br 34 (k 6 11 0x8d48472b907290a245f556b08ae63ce54914b25663cbd21635724ea5aa4dc4244ad1c439225b99cb1b59) (br 28 (k 6 13 0x6590455224d92e428e72ccb42c48aa449b227ca35cab43d2726c97228d3f2d139224b924c6b598da344cf2e4d94f9168d) (k 6 15 0xb905593a7559a42235a22c83a90eab3fe722ac8d6c92f28d722e58e2e490a273b33c438908728d2f1467d23702c6891cbca396979626437104108399154f25cb1a6c89359))))))))
(k 6 12 0xff2749f31c5253f5992f63a43290c927e92a9a5690df4d12424e8b3172d1486528d166949ae5ca6497a42615924cdc4a5))
(br 150
(br 148 (k 5 8 0x27f614e46166ab8ef5a912737e92b8a739508d42c915998e4fe04939119aa1634672b9) (br 136 (k 4 6 0x95a9ea1cd45196297ce453cd7b3a5f51) (br 100 (k 5 11 0x2bcd71134ed66459f4ff27ea4cc4a515c4a93e9d2164bd669894ac7) (br 76 (k 0 0 0x0) (br 154 (br 88 (k 3 4 0x31c9f254d7) (k 6 15 0x1391cb4224912c4a92ad194979568d072a48925d1662b4b8a552f4851ab90c7a488d4497258521524752884229275b89f4448f22e47246a4444ca34be723c9b2a4b3a344faa5)) (k 0 0 0x0))))))
(br 86 (k 7 14 0xe68529c8911c912ab36434da230d2a2ad3eb9061ac8ae498925c9126cbfc31c63b0caf33a28851224d9b0bfc624d91c842d0df7022accb27d171a6c75c8c0a738918eb93e8be824b954662750494e4fa60572988acce57d5255741c4392a51a26e6b636146ca42528baa2c3aca7623d1f939299888b44d3b4c489a5e3cc9cfa57b244bea2a4a6311) (br 78 (k 6 13 0x1ae9c9a26ca94b92cc444ca58e349ca5288b1a64962909f435d9258a54242b9524d93a94a12521224fa49e2264875294c9c2863b2d6224ec92c52b9d) (br 62 (br 190 (k 6 15 0x1a252a2246dc445cab445313a96252e24c94a4599a22b8caa98689d58d234a52c5563458f495e4ba8c764ae258d84a1aa6a5c84a4ba22e97210af294a225296339) (k 3 5 0x13954cab2e4ff)) (k 5 10 0x4f966b916668a24711562ccd127d7294df46884392ec32cc935c8ae7f91141e5295))))))))))
(br 104
(k 6 14 0x20aeb3505ca52411e66a8d2540d25ca528d9a974115299aaea4adf5652ca4a90a30e8a57a4f111659c9726c827e85aac8f1cd84b9dcb2a2e6fa12ebe90b19d08a4aad3b364d242e22a5)
(br 84
(br 136 (k 4 6 0xcb2627fccc8b196a712ac3) (k 7 15 0x42b9274ea1275c9d4723288a1d7420dbc88f27534cd45c9a11a51a8511ad0a546187d6266b651864395e5c8fa1731f2cc7d3a91f23c720654bc828d2548a1f4b92e8a729f4511f41db689cd4d32904e974791168a1e46190420a5e459a90a30c59a1c61cc52ac9))
(br 164 (br 148 (k 5 12 0x6d93e638c70acd41356195e3ee0545308a74ba4e75091b0c9144caf6d8da651272ed865792295) (br 100 (k 6 11 0x9392730ec3351144f98ea524e98a5421caf49e6a4aed457e6a9799f45087be8956d69aff26aa692a9d) (k 6 15 0x2bcc3247420fa638c09856d4e48961a4e579d491c4861a66539d4d33509391d7f28a8ca566ab10f2194a23fc8f58855b6c9f31f1231cd2145b2a5))) (br 154 (br 89 (k 5 8 0x1134ecbb3fc324c231e7293b0cc08fab6a8a9da4e1f626df) (br 109 (br 143 (k 4 6 0x34e9eb929aaf8a9a734f94b0c9cac313) (k 6 15 0x4705c9fe48b4ccfaf28d18e9e8f11e41e5d9d0b7a8e8fa7e2cb7a8e99a462bcff30e563fcee30d07670facb05cd3e4695c1c5be9eb1aa6b6835ead6f65d33b394554f3a2a7892e529645613eb1713)) (k 6 14 0x12252ac4a2c4c859a6658cb42d33518a7dfcc92be2697b1c23258a2264a5345618c342cbb4395e488d952823587b94a5115ca543490e1954a5c95e9f))) (k 7 13 0xc744d2f0c3245a615e52b24d946a16db1866facc30cdf6386c9728d4a4d31724894b1942c5c9877b6d94f29e7e685131b25ca9452944b1186c094ac91731195a5424ee0b2511bc8c209531d8648972d319659a3e53c2c446567f49f0a6d))))))))))
  · exact (br 110
(br 97
(k 7 15 0x50d1f41d3323b2b0af2dcb54a9265091914d3d4ad6644d3b4acee2548b24c76254af2cc82992a124cdc1ed2a4595e44d1f5996a8f13d4ad664ed2b45ca449d1f4acb559aac29645cd5055096e5596ac7)
(br 87 (k 7 14 0x4cd4320c8f2526a86adce66a194795acc4a8a1ca4ab23d063992f49855a7c4fd842ad3f373449523e6624cabb989ba5247a349359bec2ed3b99957172670716e52c6b2524fa2cfb4988d1d44d48b6aa4d6713) (br 137 (br 67 (k 4 6 0xa12c4b52a4830a96397e93) (br 72 (k 4 8 0x1967d96649ac49b8ca8d47449906d5) (br 52 (k 4 6 0x59a5c65966a12c41d54258a7ca9) (k 7 15 0x2c4c90b10cd156d162649ab311965f9671d126478b323d2e354c92a58e659f41ccd94a9424496a588932cd3e548b4398bf4989f2c49359996371f6599964f97e3556a549044496a2cd42588b322d3e5492c1424aced2b1ece652d264ad0627ca92fe161ccc77d99655095284935996a24c97589525f)))) (br 67 (k 6 10 0xca5fc2ccb4aca1832cbb435ad35559061530b4bd271d2a63191f5d9064ae862849f18c8350d9727) (br 142 (k 7 15 0x2dc8d22cbb32cab24c3c9b254acc053d6b5914535215565d14e4fb54b2354f22b242aacc71d512911454a50a9a8ea6a8468ea6ada4688aa4686a9a9aa42d6549489a45988955824cba6a8d224d64790d3492252273) (k 6 10 0x2aaa2a0ab120a691d45354585b545596665cd4598689665d559372ad05588ea1f685c157d468794e66a17e5dc2dab27))))))
(br 130
(br 142
(br 97 (k 3 6 0x11ab33fd0729495) (br 82 (k 5 8 0x26efb36d0b4ec831563ed4f639fe9bccc32d1e3ed3b36e6e29d5743) (br 127 (k 5 8 0xcb34c24e5e94a62599934c4b39bbec598ee6891e3ed4e55e6e29e9f33) (br 67 (k 4 9 0x5f56b539965fc2d2f45c9fa86a2a5307) (br 101 (k 0 0 0x0) (br 57 (k 5 10 0x2ccd324e97ad69dae629e86fb1b669c5d0714f0b) (k 6 15 0xc723cd50d52098a268b51b495314d52c8d523cc71cd644918e6a956539e5691f64191e276fb5994e5fa1683ca45a92a8908f85a764596615c8f7d8d5345b634556af0b327c492bd1a2bd0a69)))))))
(br 70
(br 147 (k 8 13 0xc31fe69129579863eccb465ff59286559297d9a685986910d12ff42686ef451165d9a6379612875323345488b3578795288f61899aa6b35fc8f276cb7fdb4ac8ba9a8de3ed0b579867f94bbd0b348a8a1292658a9121c47b0ca513354d664498a4788949596ffb6eb4b6a8a2a8d2479962ce6e2ccb513334d66ab0ff2ad6662a6e9f28522156cb42cd3438599063d8973311efb2ad0b578a591655a76b332d879d) (br 97 (k 6 12 0x2ac286a12bdb68f25447e76b32a655a533323e99cdc949572f095a1ada69a6665c1c1673753e6669a9697996ff) (br 82 (k 5 10 0x3fc650bf34a9b3913b3fca29ff6d50a9a4a85162b64a2a767faa479) (br 127 (br 101 (k 4 7 0x18a358fe5dcec53676a9d1d07) (br 105 (k 3 6 0xbb9daaa83a66b3) (k 7 15 0x13359899acc9726623abe7e4ce6efb0fb59dac8b099acdf75352c10c572c566a9a673b0b3225f650a0e479334de76a5aac4cd5647a6e8392e5495e51cb7a8ec99f69bcec92a6f3359816acd8adb17f9d8c552df62ce661128caccc59b859cce0ebb))) (k 4 9 0x47bec832fcc52cd2f45d07)))))
(br 166 (br 97 (k 0 0 0x0) (br 87 (k 4 10 0x10623ca7a1b070b2cd334bd171b6a5a66ff) (br 127 (br 101 (k 2 3 0x8551ca5) (br 83 (k 3 6 0xfe62a323687afb) (k 5 15 0x13b51c2cc9357d578c94a5baa64ed8aa5bed2f4cc5bd3c8f))) (k 5 6 0x5847da3caca734511254a722ad452ecc498a5e8ba8a87)))) (k 7 15 0x599a25a92a6aa444a5454e5f634e4e65a76ff0b341cc73fd2a65b0c354ab4a483d155e3493b18a4a9ab27515222548921499232195196292a6aa44ac95469515fe61848c9c3291e55abca78b39da966da66ff1b24c8c349d1e328db2a5567f8a9a2a942bd662cd3eb50d97fa52c5b686dd3cff1a54530c42d2f41d5e465fe11f314ed453fd4a6198b6dc695930c6924ab51666890749cab3fd4552db6fa6d))))
(br 106
(br 142
(k 7 14 0x31cb70796445111e49ad5a28b98f0b0b9c2d062fd268b14e27d724cc7745d7ebb12a6494a5b9326397e106a72d4bf16a94b4527130af27d7216ea527d8a18a49a94b92dcab5fb6c192a493248a549f538b91e58ad30b5254993e8d2214a4a5449a2e83a26995783a96e952aca70f24aa7c9716a995c853344a48b7beb2228ad25acacdb34c9ac4dfeb3)
(br 158
(k 7 14 0x59a6e47ced4334d2951c5c9a22943d2e4d15393b2bd7e93c2c17f315794e5c9a29d85cacd4333d3334cbb42e4f2b17e132b94c54549d669bc5c54d334ad0b4d5295c95e2be9f0714e5f9a22bc9aa7cb107f5091a4f916b71425b9325894aaaa62bf345b60bb3b54d4d36cb74a46ca63355988718c9957d710b73eb2aa28ab2921652a634d23335498a708b4d4b5539f49aacc53ae5a713)
(br 166
(br 38 (k 6 12 0x42d3b12a4b93e5d9a634d66b917259cc498c5c5cc9350cbf85abc5f89f11aaf6d92650d6669c4c31e2669863b6e565d93344d3b2564ad319da675134d66ff) (br 62 (k 7 15 0xe6b2b14632de5699acc5ad6647a9edb166d311e2bd314188364433a188ca2cb953c2c11a5091edb2dc7725ca7232b3345722eca752c7c9d8ee4795e59a631715e28516479262949924c8323c953458e096498ee8b20d4e29da64ad193448cce56713) (br 30 (k 6 15 0x194955399e5d9724c96255c2cb34d459b4c5cc642cd7745d722e69e33e26095358862b926b32edfe8d) (br 22 (k 6 11 0x8bae42acd127d734f5145ccbf50e16af04f95e8d6d9262e5a6514692e567130a18989334d1e0695dcacdb34d534cd1359bfd31) (br 14 (k 6 11 0x44cff5644a9663aae4a51226c94218919244a53652928892344d3450d232a146d9166292a2acaf255720ca8cc2cbb34c952ad4e24cb936cab68869154b94c5666d) (br 6 (k 6 15 0x5993eb9294a2a62af166a2c5c5c96642a9234c4c5d9a659bfc12f39a7252c7e762ceeea7a8a4895e50cd32ce2e0994897252b142bdb66999495554cf89845927134acbb0ae45acdfe8d) (k 7 11 0xc5b64a93b5989585ae4af276a19a659c5c2bdb6699664994a194ab1308b24e265d8b72ee561762315c8b59bfc36d729da8a988599324aae450cab6d9a2a58f8b35162e234511e54929452a629514a98d54699962624cb936cbb34c998c595acdfe6d)))))))
(br 174
(br 46 (k 6 11 0x5cc4c8996b592273b49cff0a1ac9633118a4a9352275930a93ca542286fac8991288b35a993451139499355) (br 62 (k 7 14 0xb945c8bc4c8995f3b3129cbfc9bb43274c44e5375981cd294dd6649629a2565390ee991a52950889a4ea1644a242d6a64d14578a77f9222cd172ecab36d722e4c90c96141c663fd3b45e6e5ac94999b6a19615ce2755) (br 30 (k 5 9 0xa39b683a2eb91665a94eff4c4899fe98cd4caa6355) (br 22 (k 6 10 0xb95e53132442cff46d645651b6524e7f89f25429194b52857298cd4252b34951a2c9a24a9135099345) (br 14 (k 5 10 0x4a5721226d1a6b28d15942c24ab236b14acafb852551b450b9565393251b2528acaa6355) (k 7 15 0x2443c8cab92d432b22be8a25acd4c95254517298d54939fec88b9628939fe89ae4ca4a91330ab92fc95a16c2a84d1734284ea4a4d9288dac52568a154915146da5683a2eb92be1c8ea43a76288d2ff3264a3fd13226a1d16aa8d18a4aab2989920af2e58a15ec52fcd12e57d2846a4aa34c9a2859abd310ca2aca7349b250ae44a91aff929453fd134c6aa0d))))))
(br 190 (br 146 (k 6 13 0x49cff0b3344d2344aa248e3451ff8d2d44ad07a28ffc696a7d2168392b2eca77f8b32fe4e41e623d14a2cca53e9340e5a15c57252922348fa6d) (br 170 (k 4 6 0x10724e98ccd4336c9aa2f13) (k 6 15 0x2cd1310eff49c3b9069591e2e5665f92b44c8f2fcb3c28d93892b68b9a49d133fca5268b94ad14585719da4e9883ba0e95a8450a548f20e8c96ab32326496aa73468a7d27693a624ad3b42e8b65))) (k 7 14 0xd2b91fec492e6cd649dab3712767fd4434992233791a5513266ad090b54c5593ed921697ac90b45d3b50d614bee22bc9794d14216b9a2aeea791f4bd2b42ca59d95e42d2b7fd9457a2e2cdfe89d54294c99d85cdc68a4ed0b4adff25))))))
(br 98
(br 146
(br 82 (k 4 6 0x2843fcdaa289b4d01fa8e6d5c89751cf28d) (k 6 15 0x7d534a68a6926ff8c8a6e859529b6528ec794f9aa8b7119d5e5a1ae8fa5a90ac788ce74a12169b595c85cd764e9ca3459531ae89a3fd1aa695eb1))
(br 142
(br 82 (k 6 13 0x44c831725cd47366aa36cfb31cff23cb9d291ab48f40eec73fd612e4f21f5892e561b48b946e344c9b2548f2550fb32d13aa91b45) (br 46 (k 6 14 0x265455bd2931c1dd320929f4692a258952a952ff046acd325d8d92dc955a94e549f47f98e870b30072dc72418929f2543ba651a09f1c92a4ca3415c8927252ac94c77aa883acd0b34ccb5a8f2b9) (br 76 (k 7 12 0xa39feb3364bb27c7f9762eccb9987f8e63e9723d7d9072fe262cccb44cbb27ca35506f51c959a699a26ff599765f83eacd0b22cbb5ba3424495bfc399f5665f9760eeff23d295390e549e4126b323c6f27c77488b31dc9517dfe16459a15724396eb5) (br 40 (k 5 8 0x2d4791f449164d912a5d95e3449f94852249b28d) (k 7 15 0xa90b91eda4d96440e6522ab72688a91e89a790f26cad429a43d65fe4789727c4fabc2cc63579e44f926520fab30210c4395996a5da5459abcdb252104492d4ea9f5c85796a7913e49a489f2d4af6ca342e47a2a96a1726ca7c45abd1a45)))))
(br 166 (br 162 (br 140 (k 5 12 0x26ae4ff28659a2e7f95e89a348995e5122e9d9fe5d13234dfe57a2675227350b789a3eb1) (br 200 (k 5 8 0x8d174a56842891ad9172992a423532d08991b54339) (br 80 (k 5 12 0x9214ea5853651a54dc446d64510bfacb6298ae26ca72991855d7524cab329) (br 40 (k 3 5 0x44d32529b28d) (k 6 15 0x4e5a92c5291b41c831b896216120872b93feb22e4b1948dca7215d39328fa2e89ab9084ff4c85c9ff594a4923fca5265b28d05c9345d215395c4d94a51a152724ca526c96229))))) (k 6 12 0xa28c9b425cb354d72b0a525786595d8f365fe8d172b6ab22e6767fa625d1726c8b93fcda2849ce447dbaa9452a62b1)) (br 174 (k 7 15 0x1190ba1fe5c8ffa4a651a50d64755c42574b2c57733d5f5fd1a34ccb3ed6a508bbe1d5f9ca0f2923210e57904579fe32a44899a615d27215666dae51a988252911c8923c9b28d2888d4c47a0f28c9728d1142c945293e89ba4e7fd6413eb946e8589143292e9392d433e27192bd3158cd43ee52244b91f451174579feb14c66b55) (k 7 12 0x14a358991c4496cd641695e3e922528a12e239685595c959545894bdff350b92be6a4c8b91e54b6508d0a4b55883fd8f67f0e3febe8d949594a43fdb29c89f2cd7294a344a45d5999658ad42e6e217371468ba54b129ce445a939c89f66b6d0ff3666ab282e91b29294ac91a588c63ab2ab899e94cd6db55)))))
(br 146
(br 82 (br 158 (k 4 6 0x1434ccb2a6b2730c83d3d45) (br 166 (k 6 13 0x2845915968465858db2accf30c1a6e661aed1a3eae40da3e9fc7529d727908f9f68d1f5723cb23a903fb992e2dd8769095a84d185aa29a96ed90ff46a6ac9) (k 7 15 0x3cd6450a8a692b3712c41fcb71c5424a91e0fe8b539967d162b48348a27f2dc713ee34ac8fa4d0bf2c6fa30c851f46510ecf07e61aec2112e61905723c959514344cbac97e3cdf4d20a12fcb1bed143d11e852d5922b26917e6d8c3208d2b91e45f96ac9d68b2ce409aa1194bf1c8d2c91e42eccf1c8f234ae71a8d))) (k 5 11 0x7d03953d72b68b9b88b9aca353d1441fec73e91a3694e5fac4c9))
(br 142 (br 74 (k 6 10 0xb95247fa2424cd35997e5ba645114e68883b0d0b3ec9f2cd725d3245d87f564cf42c7da623eaec995c8bb53828a26992e5a2a5) (br 70 (k 6 12 0x3fc7d1b2ab2aa1a4313e9f6b91c467926899867da3c104ab21d9e5db2c49976bf0b91c47d09e3c97e891564ba266b0ff2ad1293598085295c91226b594f4f26caac20a5ca568857acc59ae53eb5) (br 66 (k 5 9 0xc728a5db2ca703aaa47ac88f2b9065ae58e3694e127272ad351c5665b93eb5) (br 62 (k 5 9 0x172ab21c971b25c9d4a714e3a944c91552d5a26594ea5) (br 58 (k 6 15 0x5c94e3d5a479144598ee439264b912c397e5396e688d9264449b3895a529b684cb12b4e74619a7650c67a22459186898fe69ae45fa5299366aab5) (k 7 15 0x17359525291e5a24f94e59a4429ccb186b3489c46397e1132734d664fa64c91a2269725f94e2fca72e4511736914ec934851324b52e82896a990a2b49a5222d4692a4e22e4712fcf2a50939a6b34c94e6493e688bf29caa96ad107a3c96a4cae54a6d)))))) (k 6 15 0x554652da6d0f47d03eae4ff558972bc93598da3b8712e53e2e52a6ca34638da5392a4697eb111aa50b994b126ccf4c9)))))))
  · exact (br 97
(br 90
(br 94 (br 108 (k 3 5 0x8923c4a8faa325cab) (br 148 (k 4 5 0x1f5a92ba3e8ab592b31d) (k 5 15 0x41116ab594f51d4d42089b899386349c329c8589c47a4ba24208c749))) (k 6 11 0x1e4d92ac4e442085123c8449666cc746d1c8a25a479b89d422d121cca41228909e489dd2b41d164a52ab1))
(br 130
(k 7 15 0x544b725ea7d0c2dd5e2bd57b1a973b0b0aaf3718eb7d3d317daa62cc59cde663ed379d88f5bd4f17ab5a3b8f13d5316e55aa6d115eb3a1c9c5d98e53e4f2b29e35eaf53e868c9434cd4baf87f53cba2748f1fd1931d264ed434ce6a23c89284b3275b7172dea5a4e2d65bc9d3322e6daee86638ab274b6a635331d454669a4ccc752e5f1f2ae5bd1f53ca7db666b19962de97a9f33a98bb6da5707)
(br 162
(k 6 10 0x4a51d32448a528d18e5d27425caf5994652caf6d88d6898e5511941d162ec95abdb66898e450fb4ac97c7c8fc4d9224ec95e493c65494a562079389166c9cc35a3d1a95)
(br 154
(br 85 (k 5 10 0x4c45d2c51d0a331caf89a6e9793331e3e2a69dce52f93a0e75) (br 99 (k 5 9 0x8face4e646a1a276b2869b8ee59d2c1dc6b2253d5093a57946db) (br 78 (k 6 9 0x2526ca32489d4450fa369162965da548bac875156dac90c93eb2aac89246522b10fe938ea2a96669) (k 8 15 0x4f43651268a0e4917a4892a2f5465b9662d13991a0e28e262ccd732d3b93d842733355d636d91345996a5ed44cd13b7a7232d2e22ccb93a979915e5be66aba978b2de5be2683a4f7d12729d1f44f3e52d2721cbb536d6566a35310757aae45d0747d76a593b52d1393cdc66571a7a3e52d5749c676ae6d1a28fef55dac841d571feba96a4e751468f87557a4e550aa3aa54ab87d3d8aa8dca889a9f2715f0747c89a4e8fe7ca6e16db29))))
(br 74
(br 186 (k 6 10 0x24697b255913164d34aea7a2ecc7a694463a5a9ea9a5d13164a9a489d4a4912bd0c7648972ed131d) (br 194 (k 4 7 0x9db24a68ba46aab5906d93c7491) (br 210 (k 5 8 0x24f952b2bea5a9ecdccab1c3a91a93893a97555f55dacb5329) (br 218 (k 5 9 0x1276497b590da96c74914c551147648ba3a96249e524a63b95) (k 7 15 0x5ae865ba4f5925adec749118d31e5ea6cc4b8962ac9929395d154ae8f53d4b51d49e6e2bc7da5c575929ea3b27478589932d3135d49e523ed1d4a58e11283a5ac92c53d4ee5429ac92f4b14b53dcaa624888f31e3a24f1d94a57d51314756e4693d4752f93a33c5)))))
(br 194
(k 4 6 0x564aca3ab7253275448eab375)
(br 34 (k 6 9 0x3254d18e5da4f292e2a694349c8d94db4539425ba4e4e8bd63d642355e18e555094e3695696c7531) (br 202 (k 7 12 0x3992e93b249eaa37124ebd1126cc741cd3ade8389b2732a9510e658a3ab71e8399543d17ac7d29432dc7f2349d15341db6659f6554b8e4ad3714a6ba2d7592c2abca51d93d548e89d4b5a50f4bd91665a5c659164ec9c2c9b35daa8d4bb) (br 170 (br 26 (k 4 6 0x2fabd324938c9b6ca4469231d0d93e93b59) (br 18 (k 5 10 0x23d29274d131c0fb294b87a50d51a5a4e9c9a24a6f275) (br 10 (k 5 11 0x25264a9a8e85eb46b34329a8eab37b1b238a348e8d248a62acc9c94a3a98add51) (br 58 (k 6 15 0x28693ca448d4355d2f41c3394db4b6b42b12dac9286b6dc44e9a34d29b3129a911562247d28652b4a92527631d) (k 5 10 0x8d94db45d129b6af5712534d0ba468d95e9a35911a912524798f1d))))) (k 4 7 0x15d4bc58d35711a93ea62b6a4ec91b31d))))))))))
(br 107
(br 90
(k 6 11 0x23c97256763da7c25daa438d95eacc59a2c354b3ab8b783a870b0d90ba94a2d7a58bec225295e962cb)
(br 125
(k 7 14 0x11d17a64a3a75614651923a8db1ad7a8528651927052544b9765557aaca0a5554b64d4c23a852c3052551210a82d84a622453c28934ccbb15d2f4e69e414752f4c94b4ca9ecdc588a1a4eaf95512548894e52f2c60a24ca11f4a96291d1f4448ca9ed0d2b2909555592a696d256526289182a742b8a32bd3f1b3276497d36c4eade0b45)
(br 83 (k 6 11 0x266a1976cb27626e94af43d9665e922d54757665c8c4a59659c7ca784f89ea7a3e47a2c7fa5837d3cbdc7d5f5d87f11e4f9165dae6b3a875f53e670b) (br 139 (k 6 12 0x27ccb36cb319641c8f45ade4bccf3358d3f06f5993e5f8cb45c9c6d9fc41495225624592642d271c4c54e8bd548bd50aec11e97ccd6350db649a4611e3da86db49e2624d66af) (br 153 (br 69 (k 6 12 0x2eca332c4a6aa6293d6aa6a476ea5bc6ad1e9a2f67313161478d52cd6ec992917c7f23cd557d4fab9534f69b0b26a3a97a6ac1d1f) (br 55 (k 5 8 0x9d354bf59c2ca794f91a5e8fb6c589aa5eaec9491ecb) (k 7 15 0x10b47d0748c174bd2a897328ea62927290a128db65e966d50af53ca7c8db6419468f1b65dcdc62889b6cb32a6ae324d5328b13552225c8f44d0b20c3ba32b332d7a7d17a4a66a4e84aba87d244ca4750a2446d2f49f6a86db54b12a58a290ea4a855614651d4c52565212abb23e9192edb42daa55c652453a9b8dc12c7754d2f47db685a4e2f57625c8f1dcbd27d9645))) (br 69 (k 6 12 0xcb36ca59465dc1c8fa8e29f612a658e9f579388fa0f5358c9368cb3a58bf2ccb749f0e55d27bcc2c3a94b28d276a857b6d7b13) (br 62 (k 6 15 0x13b44d1f152508f659c9c9da6e93a0e91aec598356dabc589aaa32965d95e0ce28d67ab9b2bb52d3f2be4636e3e32e4e276bb52d2785d3c9395e5192742e9f871b69d996858b11d4bd1469bb56bb79) (k 4 7 0x13b2769ba5e55e46bb2bd27))))))))
(br 87
(br 125
(br 148 (br 166 (k 5 6 0x474a71135be14a1abe346db5515d46962c514f4699345) (br 151 (k 4 7 0x2d51295c74a58b793d549dcb4599a345) (br 156 (k 5 6 0xc52d4b6d545aaab3d085576b3050b724ca346a0b45) (k 7 15 0x931522a58a7b2aa5aa0a8f183aaa0a96a76a4a7ab716ea312744d6f4dd5f1274bd3eaa23b552d56d9e8974ee5a2368a5b4b69a25f4dbb0c7493d554582d0ca5a922b31d5b5554b6869fa8b9d0b724d6a5758a4a9615b55d82e2462ada9fa5a4fe0a14f37aa9274fc5d9274f2246394f9718e9fb44a2cae877f)))) (br 99 (k 5 7 0x13e558d305093a25498e9d449e3a8ba0a54af4939272f63a8b952c9) (br 162 (k 5 11 0xd90651a4bd8e4b0926b22ce72255b22eca754c1434a0a415531d17d8ba3aa6a76c9) (br 85 (k 5 13 0x1a22357a8ed6410b1d1f48d448d29c8b24153968952b7073575393a91d2350a4e4a982b6c93) (k 8 15 0x1635948c4148546962db05344db64750544d1641adc9310aaab248baea5854f4c60a4a8b724cb15af0caca9a8295924ca98e8b72a593b51234bd3b415b636c938b8b71c47f2a51659e9c234c98ea7a82e64469523fa4f8b2aac2a0a5a92a328959e8b724cbd68df493a622a54b49c9398a730c93992493a966295e3a1d493952a8af64618a4324ea595c629aca79da2e23a8ba0a9da244125a653468612344a571d5654f4c65e263054bd3d48e7337)))))
(br 109 (k 7 13 0xa3d3ca7a73333458b26668afc6b1a3431a2b311e555125086ada429a353d9985f913555e4a150e9e10a4b952b48d45bd331566aa29aa8d3e8b30d53d5a5a3134bc3453353e272b08525cfa9e9122247f5089aa331326663d2f3f87549a474302f48d8358ede49d3d1e27b35176a94657e464bb24d6717) (br 137 (br 81 (k 5 9 0x49c3657a2ad8e599f4278dc2de72324b7938571ac9327a2c4593e4a97ab50916aa528e912d1) (k 7 15 0x8927d792c74f4ccb53441398e5864e22d174cd1a9ecd48b89ecce6aa396a4f5a23924e2f4d523482278d6b725a0e77f256b5a96d51528baac8f14b29aae478d6c72724bccc55e543e4753545c45e546a2d48b3467a2249527c8b07325d167d46a4c24d1624c46ad293c6493cacfa2a5a22f56ab3)) (br 81 (k 6 12 0x1372f62d4d529f4d50e760d6158973b1ece617e8b2869bcee4e49d3b9c95149d4328653d3e972341cab) (br 85 (k 3 6 0x1070d14197e83cad17) (br 73 (k 3 5 0x10745c8e97695acd45) (br 145 (k 6 15 0x3145fc4b4f54b4e66a366868c98b3b0e26289e42c74a90753da96459b215cd535c9c45a2e4de668d12a2290a628ca41cbd2921ca323c88a8ba54a727daa10695a874f49e52bb) (k 6 11 0x2965fa6e25c9f4dcd72724f3b03ea6f3359a9e232b314d4f2fe2ebb13317ea7c5d768324e2cd7f20d4f0b39da6ea7c5d762ee968b25297c1c28e62b553731c50d4553e3a9daee4f2b))))))))
(br 137
(br 67
(k 7 14 0x5ab2cb311f24d5629e8faad2e478d12d4c922d3e24cc95f88fa2d674b10a09e4ba961fe7335534ea27c8f2fc31d3c6c944692a63a23cbf2549d27cb32d5aa2a49f22cb55e88b64b1c8f8fe458d56896aa32b22e9aa2ba85d66522a6a7abf613542ae9ea9ce66a2fe4645d9327)
(br 62
(br 143 (k 6 12 0xa32dcdb28a36e86c9b126aaeab5933a6d3c536aa428bdba96a892665ba4e5194d24d293258e2aca36a9b77317a28daad1) (br 63 (br 175 (k 4 8 0xcb99a4eab24c499069736c2a49799a4eb7) (k 6 15 0x11d36d191265e82a4c542c5f23d164bd2c85a2e95c9d56257275b85596f1d1d4d52f58e31c8b6ddfc0d6bd1319aa3b992456d174db558bd5b546234b12f5976f)) (k 7 13 0x49cc736c5eb2c24ca30ce4baacdb2984bb6cab31ca3328632a48d2dc933b851cd45b91a548ab55214b544896ccca349cc78c84b946ab36e0e8f036429a5ec28cccd4b2332747d7c6d8ae8c9264cc9724c9392eab36cb719655b1e9e22c22d1e2daacdb31c932df1e0ab32ce6429524a49d4bccc999574b12e22c7325d565bc9ebe5f)))
(br 52
(k 6 13 0xc718e2d92e531aa3a875354ca8b17a58becd1162549564199616e65a3cb31b663956499429f126bf29b1f4583faac9f2fc99b6c54b1cb38b8488ab449533551485156d568864a3b750eb55515f673)
(br 47
(br 57 (br 147 (k 5 10 0x2b32914f57ec2ba94554e724e48b1247942d296acd4355a25aadcc9) (br 99 (k 3 4 0x1d49f2dcc9) (br 153 (br 143 (k 1 1 0x137) (k 6 15 0x1562db4d4ed4b55d4394a6e6ad7c5596e7f1668f1b6658fe47ebc5b9616d9aa9bd3c8e9196aa6e47652bf)) (k 4 9 0x359568f91e4f9665f8ff4b)))) (k 5 9 0x779aa9b391174b214588ea5e9ab27075558b514d1e9717a224792cceac7))
(br 42
(k 5 11 0x54ccdb6530a34f92a6397a59996b51b663bec2551a3a97a6ab44638b38b9f65a9a291)
(br 37 (br 72 (k 5 11 0x45cd12d4fb2c46aa9a9aa3a5917a29124469aa8e9e42ac9f5ea3a4ea245e96319) (k 7 15 0x32cd445344fb314b513b6a97a469332c32752cc79aafa326ea31cb531485b693328cc725e9a366ab591592db354697a2fd922d5aa4114622d176a99258d1447abe3563e5fcc453d8e51855d7c4bae66cd3e671d)) (br 32 (k 6 10 0x2dc3a8b3628b5359269f057469aa254ea7f13324d166896abf296938ea9497a45d296ac7c3c83912479224b53aa3a45cb56a97a91) (br 27 (br 72 (k 4 8 0x1561e90a4bccca31623a97a6ac9c8e97ac7) (k 6 15 0x4d4fb314b518a49c4eccc64b1e6ac6b0abeaea18f35b693331c97a68d9aad64519164a4d53264e63d143bafeafa3e2d57e95cc49998f1d)) (br 22 (k 7 13 0x891391587b331aa8e97ac70d13ee7244a8c6aa6aa2c9c5f855a7c67c674fa9eb711a9eafc46ad27dc7e662d4fb3f8b51165a9a3535a4459a33d3ed8e166b517ad1518b09aa565539cb2a48a633516264d146aa52a2cf64e73) (br 72 (k 6 15 0x9dac451175168b8525a91968cd43292a7d96b590d11c8923ca345a83aad51224a32bd0b28b9a25a955b4852248f2d50f21d5131d) (k 7 11 0x25c6a9625ecd45e8a258d746cd542d5176a88b2d4a35894f3ed93450588147db268b6d0a32dc93478a3bfabe1ac54b14689d53e4a4a9224d93f8d95fc745fa3ebc91d4ee662fc458b955515f63656b31)))))))))))
(br 142
(br 72
(k 7 14 0x5392643974519b691b548591a93b9a1544f94ed1216b26907d2d6b216ad51345123475cc9e4a381d45dc48aad525555514921f4d12d6b22d451a4ed52c853b54d3490b53aa0a5e872a48952d505ac9754b54d5a46890b59524d289)
(br 57 (k 7 13 0xbb93b2d0709f4fd664797353996838a732c8fa7c2ca7a4e83cac8bb6c2ecdb9b98f2316e4a929499562d5352557a228ab2f4a21bc5d1ec932dd92124591e4c96a82aa9294a2451164d93a9292543c992549b3450bb3668a62e351a7d) (br 52 (k 5 9 0x2468b1b665c5cd129c22447a148d55847a148d598a2914d51d54211c7f25d4e2ed527d) (br 47 (k 6 10 0x20c932cc4798ecb11663b6cbb1f625cb3a58d59f8559aa9752ca999857e66fb4ac68c2d8e11e54acccb0d6ab93899ca4ab355767d) (br 42 (k 6 10 0xfe57166519f43fa4ebe90e8f08f43893611469391f4510e938ff370751156e289265e992344b345cb543b1c25d666d946d5) (br 37 (k 6 10 0x4798f0b2ac4798ecb36cbb48c939a51d4c50f2b59484923e8a3eccb638db28d272edaa22e839fc3f23d567d) (br 32 (k 6 10 0x949164de4e3f95c51b1cbfa4e51b542347e29cfeab049aacd531e162acc7659176d92741e5631e4687) (br 27 (k 6 9 0x1d4999764de4e3f95c51a4e5db5432e9eafa7e97b1c49cfeab0d5126ab31e166da7649cc795a4687) (k 8 15 0x29ca331cbb2ac7d9464ad665d9961fc8f55c9c5a98a325aa3468a9acec1acbb93ac6838a90b36a98e5d18e3911e6f0d1b694e938590b9d84bb448b4dd3b15659c5db62ed2741e561a25ab1c8f91a1c18f4fa5864d2c7a4b8c52f5524a4d52ac7f5d89728cbb9d8a32cccb2ecab9385186f4598e5da4f0b176cb22e9da16db2165dcad234388c53c7fa5976548a32a4ab938a32ee7622cc720e65a5e91a8c518f4659572718aa92ed0e2d)))))))))
(br 147 (br 62 (k 5 8 0x5992ab11ec750b144a32bd354174c9658cb2ccbb9189aa8acb2cd1f85a5687) (br 57 (k 7 15 0x45c275a25a916cb19647a9e8fc2c129324b15f8ee8b45d766394685c8cac8d1829932b046a1759aeaaa3448fb424b5f4ca9a25d176859be0a2eca342daa2c47523589356461aa690de49162cc9e4890b347e66a7996a9a47399aa44b7) (br 52 (k 6 11 0x1665d12d47559630520a428eabd08b1bcd1ac8d1c48bb449239ccd45db543f94353d76167234589aaaca9688de87) (k 7 15 0x45935a59292d517a1992cb2aebe94f576d69e91fa2a630b26abaafab6a7aaa8c920a63231a25acac0f35951d3e3156d554a3c15621952cd56439a3052e9051e57d468ea16a4ad64490895596663c15195e8589e43aa2465a47399a8bf28c999168baecab6aa444ee469595720e1622e87325967d9545588b45d963448b1be165d882ac46f0e43460a5d234750ab2ccc7828928caf42ed129ccd45db55225f)))) (k 6 15 0xb16242ad5558d6491a2e286695a72a5d57d625b9564391a539a6aaaa2b54a1995ac8f20a4c59cc144ac7734af48291729cd233accac4f335)))))))
  · exact (br 94
(br 107 (k 6 15 0xc32ec12a7b52c82a328ea5c6b2dda6918b71fe2644e1620cb3619f69d1867d976578fe4fcdc35a6615392c1519698d389a165754945df68f) (br 110 (br 151 (k 4 6 0x50d4f48c638d155a2f132ecfb) (br 156 (k 4 7 0x23e6a96aab134f48ba3305) (k 7 15 0x1a4c95648bcf5494b5192264d52b9b8c363aa67fd5c2b3619aa3298e747da2620b35464fbb0e4c12b89a765da17619aa9245e7a8ca3b8912b9b9fe2571352d3b48d0b5252d464fbb0dfc42d354ae6ea99fe1a4c95648bcf52d466c36b23aaaab24667a89a0b43))) (br 86 (k 5 11 0x11d4d485a56899f669a3c9b9949aa27531a6c727a8990eab26aff) (k 8 15 0x1054f41ae0a4e92a438fa4ddfed308fa5f3525f2d4f5571348c24aab828ab89c2c20e16919354f626a32328ba763fe564ae6e54d2b8fa264f50544d060835291aab3bb0c8f8de4f93548d3b4ad0b15e4f9463b12a4f9266e26669cec449a30b0af82a969e84c8976189a6f2b09e699ed1e0de85a1c4ac4c8cabdaa48cb704ac948a68932910ce4bb0d3a10a4491e870d14ce0a3469697a268ba4447b0d56b325a9e88ba333d25b05495371229d226ab35566fb))))
(br 104
(br 130 (br 150 (k 5 9 0x1115588ed45462456e5ca344391e468e236912b52225c922953369da56859f644cfb21d2ea5) (br 142 (k 5 8 0x4acd32acb5294315a661a762bb453fe57432565755185d5d2f) (k 6 15 0x4d6c2aaaa35d50d2f15546c45190abd75a55466a8c8f48c935250ab30ca592a32469b45b892a88b38ba322964b3d151b0a5e1671347e8aaaa7a8ca22dd))) (br 142 (br 151 (k 3 5 0x2ac599aec34ed23) (br 95 (k 3 6 0x42ca32d51148d57) (k 7 15 0x31446ad4dd16b5991e1ac559324fb4c99acd230d6c3a18d342cc3928d730d232cc9b9ff0babd2ca5974495662cd4f0b353e174baba869da462ad3720c5aacda661a1c2968664cb788a4aa3256294b5a1a4b3d))) (k 7 14 0x349b91ba34d8626a586295a6ec4d2352e5e9ecd4585394bc692966b8912f9adc411aad5756d4f4693766a92d646e98a96ae29908baacb3899a617c492de5a2972d5aab2aeaaa2264a97e9797c4916a979d4b79a89d574959a6ad4b64a2da2a8d2cacd559555bb11)))
(br 99
(br 125 (k 5 10 0x2948c89d4b53d92899ab86e93a96e153f0af3fd5661d7673050a555966d524ac9) (br 97 (k 6 13 0x3aa226493a4cb747d0ea64932a12e52503db751e3c93229655a569d5097b1072b52c7b5cc144ac95d5d2f82a226493292a543d8ab5092aa5) (br 85 (k 6 12 0x1054f51d354c52b4a50ea829aa8e91d354e65794b172868b914429125694a611aa7f8834895e52a644ad7e4e98a4455a57856cad4b25) (br 105 (k 6 14 0x47d1452daa439471d1ab3d4d4439469ec949ea552d10f0507d0eb254e92ab9099598995093ec52226493ead) (br 81 (k 5 11 0xad5984ca44693fcb95fa3f0b50c2fcf685c8c3e9321d8d713) (br 133 (k 6 15 0x256509128f0a6bf1174cc7d438874c99215c534992e21cb92bcde5bacc5f882a3d575998c4396e1846f4991d294fa6b256899121bb614ac89599cc214b9254995f8ad21c9541448afd667b) (k 6 13 0x23a8ca2228b5b52e2ea49ec524f71f4dc8ea3288a6e8f8b95b9ac4c862a64b74893d3e90545d732b23e97a924f51795d0c13a3ea7a96a4e56418d7130a19ed6723)))))))
(br 89
(br 154 (br 97 (k 5 7 0x2549d4951d13a479564bad46eab65591e3799ca292aaf) (br 146 (k 5 12 0x3cb54955652f2db055f40d35f48a918296a6b9aa9d0d527702518d5326b297c745593aad1933d) (k 7 15 0x27aa5a7d3f2fcaf20a9ea26578526755ca34bc8f091285ba42a7a9698a8e95a5653d6a94c2e8da6292a969ba569846aa6e474d55c95e6b9bc1ac7b52d3b0f61c9464bccd5748c226e6b0a7ad343895912b0d7428cb53d25e9ec749d5c85fa5e754149f26ec93555e27daeb5))) (br 164 (k 5 9 0x13d2b55911748d199eaaad514b50ca1d64bfae92b50e2e618c348e5f1d) (br 169 (k 6 12 0x12525a4b58a21d131f55a2d4c5555bb1112a628559338b5c53a24b5d55539464da46545b68b5264c39693913ca32edbb050b596a8a9295ac90954bc928ee8ca1cda8989a52d7d4bd133e93ad5) (br 139 (k 7 12 0x374c5067499452bb392e939368595c46d214959e89cd645d1bdbb0517d62d45829bb111514c4ba3ea461bd7d0d25d48e7a2fd3ad504acf5255746d6a95a6eb249e9454653d6a92b4f53f1933b928af5fc9f4fe86186abdc65f1d) (k 8 15 0x9d2ed3d3ecdd20a5fa269ecac9b9565c919275aa2e45463ad5959b45aa22859f62329cc151d11d9b9731123a89a7a4eb56578513a6a84cc1511324d595a54c3a169d93d91af27d8d54153d13d9997e829871d95dc447d192971151d3b699374ee464e561859f628a8c896ae4a5cde4a465459c9475c6c305226d51475160abfa3ec4a86ab957057e0e7f43a58af5fc74c91054757252caf255052fd136ac46575d)))))
(br 79
(br 154 (k 6 12 0x2fc4ae662173345d7ea9aac834f42758b4c4ff5fa3ea311f9991d4f64a8baec5aa3a2554b4ad8a5095ad32168b97669a6f23) (k 7 15 0x3fc9197669c5c4c91d3749e9b62e45c8b9910b36e3c9e90b45cdb7b1fe6a8fb42cbb34e2e952162c305355f669a67851f64f4ad4762f711f6858ff69850e0a6abed332ed2334e2f5d24634e2f532c2aba734911145cff998bf1252ed7e82a7b33558d52e4314b9828f29eaac8fa192d3745caaea641895354bf498bf85839a66a1aec82a7aab126bf7d9a72b))
(br 139 (br 54 (k 5 8 0xc49a6ab186b91566b9a65ddbc6ed4cd52a6495114e93d5c9aa95) (br 49 (k 5 11 0x5a8ea4693b05494ad156dd1a71d3546489aa335d0e33d2760a9289d34daa569ba95) (br 44 (k 5 14 0x232c2a7305324d50a1255514660a889935d1aa2553b35494528a2928d2649ab3d1f455b751d) (br 39 (br 74 (k 5 15 0xc916150d5146511ae8879e93b0513a3ec94a5354c52b4dd) (k 5 9 0x1132266eb0c5598a56beca348c5cafcd72262ba7eb79aed3)) (k 7 14 0x4753112544696218deb09ba146bf0ed748ed246191355976698ab2ecd330e5735021e8a8cd760a2c262d74d59aa4a354fa1868ca4b05444c93553a10f054d4c9294b9274d59e925568bb6ea542c34546535ae98a929aa3e8bf4e95a6e85c9aa39aed132acd330cee45))))) (k 7 15 0x126b589850c4d4b48d3b619777b226419a65d9869298c44d8669976919dc2d525314fb1767dafe5a568bb2fdba26b139ecac44c9db0cbbbd9133191348cee2ec67c4c64becd308cc15255ca22c395d74619a655d4b24b054452f44e6b5312f9ad242ed0b34e573f)))))))
  · exact (br 99
(br 146
(br 125
(k 7 12 0x5597b1d27aa59334b68f05139516e6d1b2655ca8d7e665ec2c18b5fac9aa8e91d42d7a23a8ca73d11866aa7a5ed64b182d7427a5fcae3a7fa8e30cb98f8b982dc4294c39ea6255d5f9c8c3a295ba1c5c294b9a3abe64a321fe2e7fa873f)
(br 133
(br 95 (k 7 14 0x8f26b6d574368d71d4f52d12655997530cb1ed0e5c95e6311e3d88f24c7b959564c597330f64c91e389392250e14c6f1b896224992a8872f85326a7b7f8992255e64acc4a912569227f9052657245d4aa3) (br 101 (k 5 9 0x29499099a2a8e566729aac45697aa311f5291f39a3a47573050a5afb1f3d) (br 143 (k 4 7 0x93d19a64e5453fee75d28e96a8b5320b35) (k 7 15 0x449a2730abafb5f331ecb91722e55e379fe9334c34eba9a89f1cd5f34c93a985a456e15a6a9d7c54d1749ebc7b22caf06b22da63db3e564dd4b1054f656a5b4c8b28efe06b24e56d318c8b54ca3ada3c265224397264869a1c4ca4482ae51e5cf1e1786891f5f27ade11e51a1cb7ae58f3785cc1511272d526456b255e1325589e35d64aca1c4aa5a4e95ab128dfeb3))))
(br 105 (k 8 14 0x565331734b2aaa9b3ec8cd4969626294b2c53a519aa244b956c441aa5ecac47f0ad0d7535ac895d6575b4888d2c4aae29928c1eca34ca6b595c8ad2cd931d1694455330b5dacaeb190649732b25771345358ecf4a9afe13557eb74f0b921e9f53479538f84d53a56ae443ccd9647c5cacc43a6acba5899a8eb35e47306f16b8b2dc99132c54e82fafe9d33ef25995ab911e6795a68b3ac395c149591627d3f15d6f6596717) (br 97 (k 7 13 0x272a9dacb71ecab52c830d69889c9ac7b52e3ed7b2e29f054651d4beb68f1af238ee4788f2de3eb30acc14ad2f482d7cabae94b2aea688cdcaeaa6a5a2e444bd167173dd0c9c8551fc6b478faa188ca226b0bd4a90e4e49982944375084466e4e90e82a7baf50c82a2f795c90568882bfc51ca2bfa3c82abd672b) (br 149 (br 101 (k 6 12 0xa15b53a8e8fa1f6e6932e643a0c1f526a39052c4bf52d3b530abd78a9973054451daf8c5a7ccc27a66a391d7fa969fa7b431477f8b947a7eb3) (br 89 (k 6 15 0x56428a64b9132c92a628e9bc74ad4f49dacaf2565794c9339c839adc555cc1464962a98aba39474dd3f4e60b19036ae58a2bc932396f1115eadb7f17) (k 5 9 0x532dc5895382a96c518a4e97a8313a8915f99906ad3449990649aa6bf))) (k 7 15 0x172bc913354fc24e2f7317aa3126a3b2e8fa2f5327eb9a3eb315bae85cc151d9ab16416a65acb723c7b2234b8f9539b96913abe8b3568fb5323a27d3d4448782d742b51d47d055cab244a73352f59622c7b52c528ea3e95a1cb2cbd518a51cc7d18a870b78fade5fa5e7facd57330ab51eba46451a7e58a96aec44aec74e99694c65e9f93e4bcae4bc9fadc5d9743))))))
(br 94
(br 110 (br 133 (k 4 7 0x89a0a8b2accb15aa3123439f73d) (br 125 (k 4 6 0x11347d2b5251d27a8ea0b17) (br 101 (k 5 9 0x4d49193245a2e8722f1d12b89a2e8e9f448d1d5a8fa8b9329116aff) (k 6 15 0x1872b11723d87430af359169589aa8e159536b15eb74bd4307e5ba875d4ad1755c4c1ae26a322723)))) (br 101 (k 7 12 0xa34a50b48d1924694c4d2f09691a165657b5c45ad252b89a3245d0b4654b3d16b5aaba23d55a78b552e662d4fa2be4fa5f332969995c91abb5b8b8b54f616564a9d7e3f3516b50cac94bad67c94dd50e26a52a1e7a1d4a54d54645d3397c74359423f95642916564969753543a3a22ca310e3d90a459846b529ff05) (br 125 (k 5 6 0x46495cb43a90a4ac75050c32967a28cab4f5aa55e0aa1) (k 8 15 0x285058ea2e85cac415a6a1851cd50550a171f3168fa860d73d0d70516b29e67a8cb72a6721ae5f3550c4c8f88baacad22e2644d1f8597c55986156959d51d1550550a0c8ea6a22eab22d0b30d1d0ea8350a248f90510ea195a8669a464d444a568ca0ac320c41586ad89856a2c22d5a698de6b518414b145ab499a2e50a8e168f23e11961a865608eb0e5aada1a46286c32b44c5872d89894a322c9ac7b5188bab61695))))
(br 150
(br 130 (k 7 14 0x2a589264529327d9a2b92567da7e4a589265791295a52257d74fb8592b4d4adad353898aea574b515695463b612a6958bcac72b44ccb3ee16625514a5698ed5ca9a5653d5328cc39a87dcfd534d4ca9975d85ce428ea5aa6b3166c332e5653c67a63c1151bca63a7262a389861cad1369c4428b3529f5389a3b2f) (br 142 (br 151 (k 3 4 0x50ca1a9f23286c3) (br 95 (k 4 7 0x1a2b31a25ac2d5732ca7c8cb0aaefb) (k 7 15 0x5298667ae4a1d247d996a1ca434f2b2874b6183251e8f9674b4ada62ce4647e16089b8ad2a4b2a75265297da547d8a1b0cab5ac52becb5c2d23a59e469a468586294c99544d12166f2468b6fc57cd165a17a32be50ccb699574f23e59b0c1975d4d7136ba5a1cb0854a52b483b5d5155aa48599d4ad33cc92652a6e94a5266aa3))) (br 110 (k 6 11 0x1d56e2ec4cc2a565d55517998ad6ba4a92b619a31115550caea45955b44ccc62365129899398f91342d2b88cd489a16c9) (br 98 (k 7 15 0xbe4506922a2cb708a1233edad94915165bb42b10a795a5bca6265a43eec2abca6167521657430361a5a7255e930b949328cdf485a4697d94b2a940ee720ecd19789cd756b294d18596b8fcd4616724e444d2fb892b794c8b92656a4fc6fa78af295a311) (br 82 (k 5 9 0xcb216899f6bf222d114f465163788ca2d8622da27dab4b7) (k 8 15 0x9a97e9ea469783e98735899d4b8a529a93589a461175d3ee168cac44d5454598668c44438a334ebaa7986c92469ea5e17293143a488a36c8cb70f224912a497294cd6261e43c9d4599a31309f5ca723c974a7cbc8596665afe222246d2e45cae236c453206d4d6221f616cb58889a5eb364ad42ce229a9925886793e3ac448c9f6b11316190ec956a5416a5bc4d230b594c2cea2b5628c848d3f13e755c912b5889114c844d1f6194685ab5929d))))))
(br 110
(br 97 (k 7 12 0xfe4e8459f69594aca990aba735d556268f9d450e2e8f92b8ca5ec92ae5168691855d0d57958c98bc74caaca4e5292656a5acabaaa3b110aba9913a5af67d8af3fd4f1fd313ed1f95959297118bc1420b6b11651912aca52ab89a9645e564764735) (br 67 (k 7 13 0x11d53d5b2231f45ca4a2e45ebb430d1829aa948d18899222ca8b4494ad66a1ab3515711ae8ab32e2f13117a18d145d6606f62acc7f45a2644ca1c7d5b65cac2ba961791d15c7f6587560d472326a1d4994a48bc76c22849d28cab6a87facc9eb2d2b44eae13331293352929ac76230b) (br 87 (k 6 9 0x3a933132264a9465099222d134ad32b31294444451254cd4a3cac97a8688c5e26ab0d6a4a2e9192332626fb) (br 72 (k 7 14 0xc4a5f1da48f2348559671328d239ca627514645c8b2d55637c447d8691f63ace51955c1423d6a3e93e0ee519675d23c6d414d12931d3a911515191f685c153a2ccb55754962a6450905265462622ba894e66b130e32b3ed56d5) (br 137 (k 6 13 0x10a54912ab0a9559f651a7c51adc216b748eba5745a21753a29734f6628ba56993244ad568b855ca5353a92b35532649f42dd32449355095235535324fa69) (k 6 15 0x42d4b1acab32c9fa8d2f04ccd1829054a97f2b59a96a184aaccb5c7d4b1164fafc5faae169189552d057d8fb2fd462ccbf22ca327d96ff))))))
(br 130
(br 142
(k 7 15 0xa8a8b573556115734e8e244878595730e6e196ad97e7da6e85987570ef6b99d741a6619f74b1a7472ba7da1737ab8baad7595a5aa05a996b342e8f5d53d37b08b8ab2b5d84d51867dd5e8a2b2b4d5d61354c1aae99d167b2b0c332c95c2cd3a28c334e7a4ae6717175859a73f11753e6661a7f2f)
(br 158
(br 151 (k 4 7 0x2ae264cd5b65987172265ccd53f) (br 140 (k 4 6 0x3eeaf5d0b38bab3333553f) (br 133 (k 6 11 0x5644c9592b569545a2ae9f76110e5aca157b542e48b2b4a1958a12b4d18999657df7571665c87da2ea521cda45d523ee7e1666aabccea1ebb39) (br 137 (k 6 15 0x2662af858b92a2ccfb32eba689aab0d642ef573562eb0df45bcfbae87dd5d2b60cb334e2f6b2c3710b9276ba95d1c197571f761aeca535) (k 4 9 0xb30872953999b2c2ce56c334c659674b186fb)))))
(br 86
(br 182 (k 5 9 0x266586962d62685d4c8ccad3f2f2585574beea585574bf925e76230f325e68b35) (br 206 (k 5 11 0x52aaf354a456469a289fb4581274c35a653614644de8b110d29497245cadcce6a3ecc333d5339) (br 222 (k 6 13 0x2e565564be9195662ebaaca2fb314a70abd94556529b89110d2d6ce519959b4619f6a922297a54d1) (k 7 15 0x3ee8ab94c5292a5190a54c545594da5e55159732548b39ace44d626a5cbca5acac2a6aa8c44a2ab21f614a6f999ca324a8c33ed5229ea9ce43ee7351254a92a311c2854ce6f64e519515590348f359294b99c95385255619584aed31156561546e294961253455e5512e6a7b0ab0966bcce66b7d))))
(br 182
(k 6 12 0x4d48ca6b575ad1128ad531498a324650bab93165a6a2a499564d55555d54454d16d6256b334468a949aa52379a2c53562213189d4c98b2cc34d53f52e5e6d)
(br 54
(k 6 13 0x14f9cc5d0b46465c457114f566722cc95a2cad290c35489294cd42334515b89a17294d6ae51551b585098a31616916f4aa8cb45042a84b33ee569ba9e328a132d8b599c92b256b33445ab2e235d)
(br 190 (br 38 (k 6 11 0xa1244592c295172349fec50b91a499a29852b2c496288aeab0d7632446522e4ff1163ba95ad1725083a7fd76729d) (k 7 15 0x26a88ad6b0a54349195c9fec50919ca8a4ab5451d374be324ad5d326b4dc59d2ae88a552fa28a9b2c26717c2dad7b3ed0b2b23fd4fc2cac95eb495aa685aa40bb1342d6934a235d9c9816954511342d2b34ce5896641a5892c45cc46737912461aa66a30a4aae3133ed1942e529d)) (br 151 (k 0 0 0x0) (br 214 (k 5 10 0x4a5354e41f6bfaa89a3292a4acfb5c8872e59626b615ad8b5d) (br 38 (k 6 12 0x2563bd15114644fcfb45e7294e15712544c8b91bd42244b942986328509464fae4c3244ea10b94d5d6b4452a2e5951a4ff628d2b16ab906629424aa443ec995b89250ae459b0d3b5d) (br 30 (k 6 13 0xbba8f852de728896494aa5712549ccd4b099644eae564b99c8aace6221a4794e4915666a5854f4fccf4dd398cd7531) (br 174 (k 8 15 0x2cccb344b9284679948ce749a9132fcfbabad62cd2b88a544452ab52527fac2a8a32b58692e672c509194aa22ccc59cb549c97e658b75c94220c8f2fc4d50e5cb2cca1f6bf4673a114a9172ac953390a122ca70a17248ce4ff4a49cc658a23294a6b575acd54452a9d14232919ce89ad5d6b4452a3fdaa2e58a33a50a2291065489a4499f65b932b914259b0d3a0d2329a8952744e9045092c3c90a4e97eb24a551445352a8b33eca132c9da2821d42d52229d3496b445197f859cac5a8a142b2cfb5c89d2d58657874488f2688a10d56a329522e4654289497e7dd5d114a850a1cc32e51927294e145f9f688ad66aa553a2d) (k 6 8 0x4d4595c495196859f6bf26ab8a7e7d9dc272692a4959a8a94d495a2cac4fd2928f39c28994a55319))))))))))))
(br 106
(br 158 (br 104 (k 5 12 0x1597253928aa89125669242d2f48d179c8fb94ad4528f46056d564a585a5297a468bda48bc6555) (br 95 (k 6 13 0x95d8cb33242186b1ec9385a3242cb38989551956af2748595695a471d12651a9424e163d847c2d134651d5995687) (br 125 (k 3 5 0x4aca793e4ac4ca5) (br 74 (k 4 6 0x59c4c5f232858fe8711759abca5) (k 6 15 0x29e4ca6651ebabdae28b8be95a6b1310e3789e9784c916509470b1332b48d1757a320d6af17e26b325691a327722644d66890a54651d48d26519a615d3a9323d926af0bea8a1d668f))))) (br 142 (br 151 (k 0 0 0x0) (k 7 15 0x4dd1999acc45d3346567432ac255175996b34d0e1326987223a2eb3a587921d572b13759a3e2d75995c2c59c8c45d195195628d4b25566fb1f615759525193c90b439230f30b5192ad10d32ccf234d0b132b343868c2cd34ab1434517292b54ce1624c154c5439feb32ae5628c99a44a57d9494dd3f4d646bf)) (k 8 14 0x4648b9fe97a17452aab29433908cbed95a49a29fae22a7292530b47d194468a5253f5c494a168fa3288d149a0c5a2d2459912629b4d12edb489a5659a8a9c9396288b2cc6f26691a3e7d1665fad444d2b23d233ed3c89a46d1b6cd4a2a523ee3245d2342c7fc6459a5711be92948d0b1f7192aa68c452bb695922444d1f4ad424e6fa64cccb5252d10872ad29898a1255a691d3c59c5e6a9d22e8f9fe1571334d233ed4b948a39fe15e62adabf586162fe2f39a291334ca797e68d146d888b52fc95314a12468f9fe88d56622fc8b99f130678fa68a441327d138922691d6448d131ccaf1f543293266b5d)))
(br 98
(br 142
(br 151 (k 3 3 0x2d33319723) (br 95 (k 5 9 0x1325596b23e56b317d5a6c2b1a670b48c91bec99b06919f757) (br 74 (k 5 12 0x5aad32b2bb1908745c9f33eb29488b4c8a10f4ead3167232d295a2268c2c26686fb) (br 60 (k 6 12 0x19323c45e8acca9f59216ada56419662ddf642cfbc1d5cab8d347a1c4ada655a167ddfcacdac558b315643b4e56918a2d65f743) (br 67 (br 193 (k 4 8 0x296d322cab326bf91eb5a872b48d0b) (k 7 15 0x4cd1150cc9ac65ad114d6662855546686cb12ba188cd6666ab28acc852a887e55ca4ab343586bae5943264754452ed30cb2ce972315a68ac30b2965995685a46bf856d66d6516222ad23a1eec1bd0b566c2bf94f8886b464ada1eb432d6b56c83c992b56d6b445a65ad6185a479f2c288aaa5a8d14c94348cb342d72b4a3391)) (k 3 6 0x19685a4cab294cf))))))
(br 170 (k 5 7 0x5f62252a741a7114ecd488913445239adb49494b273139aa335d) (br 174 (k 6 8 0x22ea391751e73595c4ac865c4d0bab856ccbabc4cfbbfca4ab996b08abafd4b1239cc4cea2d41e429c8a2cb727289df56335) (br 78 (k 5 9 0x22269030a1cb92d6225d1112a6fab8ada94a64a508bae4910ca2dcab50939c89a6221454b35) (k 7 15 0x25eacc5d2312f9aab294c4c94a7319068ca4a5898d18894b0be9f6725ce5ea5c4d2314f57d339cac31f14799a9f119adb450a6a0a91befa253391a4a99aa1caf3fc5fa5f653a8142ac8a3451ca3254a1c692bc91888459b4998de245168bcd5620a6b1b2d4348c22d97130da4b8fe2194245acaab3ed4aad)))))
(br 86
(br 88 (k 0 0 0x0) (br 158 (br 142 (br 82 (k 3 4 0x42d2328cc3) (k 6 15 0x1f4b94a4605515155230c891c865aa6d2a48a8cd5495a9723c85ae2599e8a527526a4292ac90ea5d66a4299269)) (k 3 5 0xb9525293245d)) (br 162 (k 6 12 0x4e549272a48bf949727525ec90d25c87dcdcc92cd0b3c8c322ccb2ad0b43861d0c4fb4cfb42d2a50cab2cc8bbed0b32d46223332cc835fa5f1d) (br 142 (br 151 (k 4 6 0xa7cccc316621d972314945d8665a4743) (k 7 15 0x1492e4a49729a9446929455911324889b5710ba3ad24d15a8abd666a2a50a529e419655986599756a2acd26490a152b322d0b2ac54b0cea52a1c3c97210e8bb0ccf27cba21d9230c9f21cea52a54142a958529524953a8a5cdcb332d1f9a87552a8c1d5163784eacca132e2e112b327d6a45df6bf)) (k 5 8 0x181154b91222aa925c9748b9290fb392e6262db1348e5e21cb95f9d489a5ec9)))))
(br 82
(k 7 12 0x725cdb41f46144d263d9869d1733d3241ac87297632568bccc3590f43658552a519518d145c95a6f338582fee243b2d0b9188b2ac95ae46b28691a56d1619452d44aa7a5fcac61ac6a1c5c5f94265a8aa1d25f71d)
(br 74
(k 6 13 0x324b12165989f2dd292165fa1cba222b95245f9647d8f6a93a8bf64821c9f0fd175c99e3ecb3a48fb9497469a167d96e993256b1d)
(br 142
(br 66 (k 6 8 0x1170973a933710bfaa8991a96f4a6b2074c93ed7433d722e4793aa2228993350995c8cb42cab438fa9d) (br 62 (k 6 12 0x1a4c9172688a12a50e97946752b22a4ea64cd45255d44ad294972154d31fd0e126cb1ccc32ce5e1e4b94a4c0b44ba2e4594bc7928992b5) (br 58 (k 7 12 0x4c8d25486a0557355645691642e72211c55aa94499a2e7d986a10b332cc3525291265799e4fae4d64f4f2166858feb94a41dc9349126918f68598655a250e266cb4ad2342c9f3ed7e4cd4348cab30e5eb5) (br 90 (br 100 (k 2 2 0x2252f) (br 76 (k 5 8 0x6d4397e3cdc45910e9ea5e2bd7ea2d24aa97eac8f35d) (br 68 (k 0 0 0x0) (k 6 15 0x355542749f4d4595155d5cad2a4a52308c3368b94a45553d248b3491b44ad3d1dd733550815526b32fcf25d)))) (k 5 8 0x30eaa1aa1cbf4bc5f9a22dd22284a928d0b439865518150afa34d23576aa9e85c975491a99335)))))
(k 7 14 0x6252952d2f2fc252892e4fa368b0a93894a67a4ec4c52e27230599973dab89d9cc2c2d75d1b6264ec7c4e5292e9132feaa07baa9861ec9f30ccab9525292253b110be9f46d2523ea8aaea729d13b3d65ac49e92ec9))))))))))))
(br 106
(br 92 (k 6 13 0x7747d131254cd422ed332b54d3f16a16b2b28d1e278deb792b8f9fe1f48d14682a475da9899146b59facd17) (k 8 15 0x11347c4aa969ea268f8ef2b4fc47a5628e3e11f354ae26bd08f1dd0e235227fa7c33e27172465a8574ad0b2ae36a665a97ca1a561d63a176328291d2d6229f0775fd43b79bc2ad0528e22648de8f4384f8de47a1d1f3988f11e4f5bc5a93239a7d1f899332d49a94c28e4a88a7ea4a6a82a24a996a9189645a767715392916a4c65feb30872c4bb2ac8f44e564ad133fd3e4ac8b9f84687a2e8fa36a1c3ba32ff44d6611d59a1c9144e2ec5))
(br 130
(br 139
(br 103 (k 0 0 0x0) (br 159 (k 4 6 0x14b24cbb0d75d9574353d0b) (k 6 15 0x4cd8324c8581dcd128d72cb20cd749d3d6f0b31dc32cee419124aa1d3a245563989d1cdae1cc9135e6a1434ea1c9135cad889269f049cacd7a7ade6f)))
(br 149
(k 8 15 0x14f57c27ca947a8a3289333e9f16aa2dfc62d3d3f558c52553a87099a7d5f47c3a96a45932444b74ea3d66224936885992a9d62a440455857a4aa3c23d1f459529d56b0c468ba328ea5589323cab25c91568ab5a94f2eccf44c4c9244ed1450e9e47a3f330c32dd3a56a4421c8d2651e3988f0f246933250ed0b17d1f49ad52a2d5335ac5ac94bb3b85a92a6293a8f16a1ba8a4f1bd3f2231f598abb0c47abe8fccd52b9)
(br 159 (br 107 (k 4 5 0xfca324a9cced4323eb5a4b4b) (br 143 (k 4 6 0xd12e4acd0c16eb35cc9448c4463e871d) (k 6 15 0x2163fc2f1bed6494b0d2d0b3d96e5190b2385bced0bd794b42f460d65d96e8597f16327254450bbf8ff5bcab16a1d9575b52cbba1acd4f))) (br 154 (k 7 14 0x4cc28da25651661889a169dca599d882e68eaca7aa8c4d535aa8b6117254b0a47d45555a31116d6754b605514f55dac8b34f4ad345755cc942f56a56d5544d4f99a8b3904a5594e5854fc2daea9a2357) (br 104 (br 169 (k 5 10 0x15d5464a94911a2a345196a559b44950b5c92261ab40c3aca249992a32bd28eb5a232d) (k 7 15 0x42c871452dd118fade37891478aeab665d0c94cedfeb312239ac2558cb4edfe087ae9268d4f52d2b68a24cff32d254475a9f2c25cabe47e520d659d0d334edffb7252b08630ecb342d7252dffa323a9e85c987332b2b4a3a8ca52911566d2c255972a3ae84451a56acc9311a4a95a9fa2e64b5911495935de962accb6bc3595793a18ab2e62623a96ae6178f0b8c95727fa5225ab49255ad76c2aba2385)) (br 94 (k 7 15 0xaf91e9121c50e4a94a3a9ca668cbfca18bb8fd4c4f91e08b36d749928c8fad5fe89b2c48a54aca16378a3a67257fa3a4aa277130c0db692d5574e8b51b4762b8ca112b527c6d4796b2d55723ea654ee2d724a9986f48986ad) (k 6 11 0xa1a3e2349d2564a8915fad9ae8fe14ae95d5acdabe9435ad3b731855ce229ca864123e92d84494dab6c6422c8f254b523522ad)))))))
(br 98
(k 8 15 0x89a2335068cd6224ca74899174ac88aaeb084f967139ccd6fa8d162345222c5fead1919a84ccd12d67335899114ad35a5999acdb4b68889629156d948ca26a5a62b888bd5e5216aba963392b29ca2f5717958d866b5d117be913b6aba223135666b552969c8ae92b0b47d331a28b93a99ac8871732b464d12b6224ad3527c9545d632515d5c5494d455caca9589294d52a446272d0992ad662ccb524c5aaada2548b92ac92a86244b5a5d74290fc599425496ab49540dd33599069714b59a9e1de562cca9478d14188b45d979f0b5465a25666a8be4459a2e4191f834387facc5a9264795a55b44d6142b952468ca41b8922e4d73fd6a4acff34666990924a56ab48d760eae5d1d52b1d)
(br 94
(br 142
(k 7 11 0xb49a5492649fca43fd66479063fcab4a59646542870b5a593c252a116abab450e2b5866b96150c9f3d0ad2dccf1d51e2b2a1d25193253a1934b4f57526743949332d5fe9512a598ab4a596568d12b4d223cfa254a12b5197f8a1a771f45d86a3)
(br 158 (k 6 13 0x208aa9899eb505533d6a491b4aa85aaad662b264ad46f4792a4d5295b5596889a9555950a628705b99e8f89a328b85a97c8f559f44d56a9984966b372d3614a6168ca7e4ce2ed726a95a2e678dec3) (br 146 (k 6 13 0x1594cc1475dac9a29f832ebb5951d3f58a733b2b33528e64d2c2448751962a5c2c4aa965894655c5c51d3b35d6268a7e8b8add1d3b45eb319) (br 154 (br 171 (k 3 4 0x2554b2c517) (br 156 (k 4 6 0x48c6888f47e664cd6b1316b75) (br 165 (k 0 0 0x0) (br 172 (k 1 1 0x161) (k 6 15 0x4dd29526262faaa993139991367d0e2531345d6a16b752456d6052d0a459303295e4a9325465d5332d56361))))) (k 5 7 0x12951d3912a2d562a5c2c6bc8c599a3190b73265233e4713)))))
(br 90 (br 88 (k 3 4 0x22ecb27c95) (br 142 (k 7 12 0x9e95a2b5594f692b30f2a489eacd73351425583ba868fa4c3691a8f5c9964fc6f47c8f2ac75275661568733c93274ad4fcac27d2b5993342dae2174f4fd97170599565d1253592a9ea3572584b911e931acf25753f45e521268888a79126920b32acd62750eb91649e9e4a1a2294d24ead1) (br 146 (k 5 9 0x85a2f594f44d62e8fb24649d48ba7e8fa6427d17a5a6a2e5a222e959135d2757d266b311) (br 158 (k 4 9 0x25381326c2a885cd86ea858b94a4c945eaf35) (k 7 15 0x1671144c89cac1134b35e2289b44648b9515290b34a55627eb695d848f91ecb31244a736b1a28b8ad4f99f1113ec9899131752a22f5717359a2e2b53e5154968c469608fa468bd85575445ca273956a3529095e754f9cd7464db6b335))))) (k 8 15 0x1527d53c9aa2254b0c34a22d126a4d4d29f9a245d863e88bac51148973251a295a6a61848acca596655b44d62ec7d1ac832a48f0754f5a254ae4a1438d12cc55d619a89f928ea429e4175733d5688b96668a747d4d44c9923ec94548d78b9d4599426895a8d5188f26661bfc11e8fb0c54a4ca33a8490952d46ae49128a99949465295c559ab875229454cd9513f57289295c5593228c946c2928d72b5929d2652b1d)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, true), (94, false), (146, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, true), (150, false), (144, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 151 = 1 := hmem (151, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, true), (110, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, false), (108, true), (147, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 0 := hmem (148, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, false), (108, false), (147, true)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 0 := hmem (148, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1.main
