import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1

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
    ClosedState 116 238 (0x10008c000000000000000000000000000, 0x5c761601100000000000000000000000) ∧
    ClosedState 116 238 (0x100088100000000000000000000000000, 0x5c775601100000000000000000000000) ∧
    ClosedState 116 238 (0x100088004008000000000000000000000, 0x5c775701100000000000000000000000) ∧
    ClosedState 116 238 (0x8000100088004000000000000000000000000, 0x5c775701108000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 129
(br 97
(br 140
(k 7 13 0x1669d48503350914249aa7503411231d4444ea244ee128e8f24893a9909bc54b195f45489875d642968ad4459922a910b39aa2b394e92d26b2126a9dab31512d9aa2a9d3cac42746125b0948451afcb12bcd630a9d486ce3eb2423522204994451d59857a452d272969e562c5)
(br 98
(k 7 14 0x348622aa447907948a6426c993c82aa62794ba8a254973693929a9bc854548ac4445224c8791029bb32a2ac69158afc1646926522968813ca9411e40a6e7958922a106523d2241c8f508f264abc0da3bce4499e459588a22e8ea8ea2223a794b532b52225aa6a529025089597eb32d53217eaf295929d)
(br 154
(k 7 14 0x58aba91545150d29d2942ead454eeaa6ac2117486be36a0e8ea6c9b9fc71bc9e45693d163758a9615d68aa8a5b490755095a0b238d64454ea222449d528a9a8452c34d254d613c8ab15779226adaf28f13aa9956a128a55acd6339096c4d1145d0d4e8f2285314362a58642c9)
(br 168
(br 63 (k 4 6 0x13647a748691ea521e4c48f8eab4ab) (br 56 (k 4 6 0x244c94b4a0a229d26e9ca1a98c2521) (k 7 15 0x8ec24568ea4ca44792744a9163398e4b8508d64ab1c6523cf24892b4b53a9b1223c93a22cc711e7924c91275362b14a5055a26d92392724453a474a13249d4691c2454a4e95a1429b649544e9562355a63)))
(br 175 (br 63 (k 5 11 0x4ac9bace87a564ae272f26eaba5eb3a9699933486264ceb71751c5e55a528a63b91e4da271d) (br 56 (k 4 9 0x1394350f4b52b484c94743c93a8d) (k 7 15 0xa390249ac43c93a5aa94205165a9229913a3cb244c9931d0da1d4a129522204a53c8c9204a54ea344592e578f22cd3a0eea162d554344cacd361d0ce5790e478c72fc2f0dc3f126874d8ac4886d16297244b54d8e4265028e992a388b1e43aa449d4691c588a5409928e852d64ad32484d351d4695423d625795a15a5d12c81324a5d1d3663))) (br 182 (br 63 (k 4 7 0x44c8f56c4ecac8ba5e87a8e6ad4795ab69b) (br 56 (k 3 5 0x111424c94748d) (k 7 15 0x116b195e9122a52a8a9d22a529e5090ab51562509925296a166c5a1b2b4b5174ea6c284ad474c94362aa2aaa5284351c9da8e5a9ac934d8ac294f248a125a8e42c4ad3251d8a8c9426caaaa8a5a91c64a3a56aaa52a8a5353b2573945c88cb49dc851d4d95428e9b589925696a63))) (k 5 10 0x58d3b27ac5a921468d9ba9e87cbcada8e3fcaca6993212c684b0f1d)))))))
(br 99
(br 132 (k 6 13 0x1314b5192a28cc555512aaad34aaa9b711d44652d2555365564287374c62e86a5a5364285a941372f4b5524dd2f56b245459359e8685a2f1d) (br 137 (k 7 15 0x4b51955d3545c43c915493a5096a3b97e0a6a911c772fd461175492cc559d2c1548157526c1ade1272f45c24ccac19228acdd43cd93755c2ccea50aa287a4c24e2eabe5c319676fa58a9a6a8cc5eb69b13626d6a518c54649b599ac8e93226d4a4b5394c6ca9b992aca9aa9a221374f2ce6afb17e0e6a52656656c4393eb98d6ade0d372b) (k 8 15 0x1594b5414d51111724d52c9135666425aa72445214dc95a230f96935a890f42cbcb32a4a732145e8a25f0d25f0f26297c5d11b19392d495a168ba4345ac92150490cbd331572b43d11a7a94bb8b324cabb1a9e4b5632d2a2a428adf41ae5685899534aba1d444c9d536157a1a9e8ba6cbe1372d13696d142949f549a24499321454d23141ae56a1a168ba6ce626c6b2ac53d434d8e6419572b256b3a872f0a32ae8695c2d174388f2cd63166419565f0a996ac68a96a3c924753e9150c542a8a505334bd7753f1a8ad44a89544bd35a881a2fc62c09414c6d25ad8c296a2369e5231d)))
(br 100
(br 134
(k 6 12 0x136a3242a52262621f642954d4a29963a1c4cf2654a4851d84aa452a262a4798eb140a54397ea94b4969329d4568a1c449265113689acb51d4554625f4d12642af)
(br 78
(k 6 13 0xa743c97a8c28c6d8a919a2a2eaf15a32a8891a7da0c93579362bc4dab5463157f1314687a168ba22a514551d5d4b6328aa168ba5f09)
(br 64 (br 142 (k 4 6 0x5390ea9152bf28c2a50e2f936ad) (br 132 (k 4 6 0x17da2aaab2aa497a5aad) (br 62 (k 2 2 0x1529b) (br 67 (k 4 5 0x36ac4428f2ad10aa90da4295331) (br 77 (k 5 15 0x4ecad8a8c242a5a54a0e85a1e8bd4cacd84484859dd145197f13) (k 0 0 0x0)))))) (br 57 (k 7 14 0x14699a422150925f1514b21a2897d1521cc9212768ba5f45c592f45521be88b14635a5e43d16deaf1464492a5394abf175a29135162a3cac4234895798a58d844546d58915224612654e1e48552a1353) (k 7 15 0x49abcbf13557a8c28c694cd212a55e4c4851a5512a53652915848ad29ca32bc8992a5f96251aa428cbf549843e9b44a9621f552368a9255092c4922ec841b55a6292a588ba4cc5420d2128c6b2fd5e2fca34d90e2a4fa85a2909027e4268abcad2550a44c7d54917465955051d5961345b0854a8a1634528e269b21c242a9a2a9490c26a665)))))
(br 103 (k 7 13 0x10923a4362620612a928454877478a928c8b868852a556a51211e459a8d4a28d0e0813ca733514a0a39aad2813eaa6261e522b513224e3a5585aaad66ad11d488b38984aa5e89926a91027952b1411ea2a2d4a295615995611ea9a8aa389ac454932588e60d197a4c34527434fcb326aa39ed5b2b297a42598d6418c72b0daa3a4251a2e1a17c9a8c66b11a9a952fb20d56af) (br 104 (br 88 (k 5 7 0x1472048c952af564409174555f4516a8a9115797e5151559c4c858655488d4b50b2a53aa5) (k 7 15 0x518e62753649a9448a7224475a6899a0a228ea122648d0e45550c4993a9b52acc4363a0bb1d2761252966a708326d4a24c995051d59aa45154a2a45146d4851548952bf8e84092d2054abf84aac8494aad13215299598b3888bf1554352abc1c5391642ad454363aa95291d1e4ea0ab1d1c50b2950223a9b42e22b5)) (br 90 (k 6 12 0x991324fa6c4da26b129c58abc52e6a3589129616112b124486a644ca54a52a53626c992a56651afcab) (br 95 (k 8 15 0x24475214931e49950484a2646a0443aae40cd4266271110d1030b4190b4d47f2d8e626a468e2815590b2552611e814d84acab48cd49d9568d26c9959a942446942e12468ab1223893345122698e95e23cb3529132bca54c66aad0a74751a546223a89b24511275022447f1cc9326d4a122b3274a54cb144d55620c8eaad0212c5d20457a3b35468328fe4293a629bd7d4743298a814c92b10d4c4fe47aac5307f42e1a47a6c40a1a5593ab3113308fea352aa4205225491742d3a1e490a44874d50b2a6622ad3509c4b1bc8b116934455e09d1788623cfe9b09d3fa2c45a4e2613ab324d4ab1) (k 7 15 0x4088189a624650d8e8813c88685a4091e912749b52842a6ca50f289a4489a7532b32840fd17528914753244c26c82a51a452974994faa423c731223f88154a7d364b49b91eb38984d92659aa47952ac417485265024e94d4d511988792754a484792a452a3c909530d8ea9c44c954688d88a3a2428d474754980b475868d2478ca912754a14a3293a47a44f22768ba949f548650f27311649a3d62af))))))))
(br 149
(br 97
(br 144
(k 6 9 0x4dd3bacac4afae29db248fa774d28aa698e86a3f2f0b544a922485ba4ec73c879628af64c746498a2bd6b29)
(br 138
(br 134 (k 3 4 0x1171139c99335) (br 99 (k 5 9 0x265114743aa3a5d5924ca548ba3b8321f2f26259cf49aa3b13) (br 89 (k 6 9 0xa49139ccd41e563652a61566b6253b58d6427455ced2f51eb29924e266c2a992755a6f111374c8f31d) (br 139 (k 5 9 0x2729aa75611934513545936ab26b371594c6a69b8ad58499a2a04a988ba2a6e77) (br 64 (k 5 10 0x1625ab145923aa2c7c349f4a2cc4a12645584915491589614dcf2418a2c7d7e476268b) (br 59 (k 3 4 0x459cd61116398cb37) (br 54 (k 4 7 0xbb2d49aa224ca74ab1329cd14c598b37) (k 7 15 0x3249b957114742d4af398ca55858df4754ea542559909d3a4e57133e8ab0a6e55cd44eac29b939a28a1558c42c4c9444994eac23268a9b9563b0991fc954e8c5b08b12d51d324a1a2a6e55914235112653ab09614e68a255564f1114e4994e939a2a6e559641fc9115a954e89d316c22c499474c9a29279b95663))))))))
(br 150
(br 90 (k 4 7 0x22252a25494e48ea2299112b1) (br 60 (k 5 8 0x446a6810a52bd2aff116ae8e640cdc44a7440932b3099569114e91143d674f51352a6ac7) (k 7 15 0xb1132955145695ec94d4c505288a58da58134a92444412c435204ad64a7221a638ed8d4c911204a544a744e856a74972bd9252445ce5621b532449246484a8921f56244902c94e8444ad21a494eb24d247d0f47692226329c9544c94a44845a74a51dd9261)))
(br 156 (br 134 (k 5 9 0x11a3ab14a2911488a24d4ea9d122a513a528723690e50a64891314c94ab5) (br 99 (k 4 7 0x28a99444514b2a4a942dcb52b4ea8894b35) (br 69 (k 7 15 0xfa4691475294229fea4a2252a647128489099628ea52837a74732acff5666a9128aa48eab28b12466a490491a47d1d575295622c53d38852a74653fd224495414a919aa7a611624c8c594a2223e45e8a3e8d2b11fe3aa466a9e9b49b8651d4b7444878ca628ea5691a3fcd65219499295fe79) (k 5 10 0x4dd29052a347d2642366a9ea8aa14e8994655e4d45526a7513a55a95222656ab3)))) (br 90 (k 7 15 0x129252445358ba3e6b27a94a3a5141ca0b523a96286a3a9e9354f51d3c9512c9314f50d475320c751e22a0962b0a6f5d4f51da49314753d436d3270b247d1d41d274ca53450c7586929ea625668a868592a6639fec0aba799a8b3516530f) (br 162 (k 7 14 0x294b113252d05350594589d1986e2eea2509599da4434845ac6324c91915ac9265294ec3c3388ca52b331c8ca553a57ccc22ccb53d0d2cc954e89aa829d9384e9329517b32d3a338e64b95eb31de664927a94a324a59929a492335187999165494664e4345891a40c6599165494895421e1e99a7a4a88ed24a4a6522611322b5752653a6d) (k 7 15 0x48ad341435194f64e4654dd2b0a9506b1fcb347e1f3531462a6b4b22264a6a86ad2ab9698ea7a193354361e4d51d26a319023252a9d3cd4444a32a4935314a51623a9354f592576329512b1726a52b1c4a55141e6a3a84653588d752a52a053a546d333)))))))
(br 89
(br 95
(br 143 (k 4 6 0x1314ec9d95652c9d2915686a531d) (k 7 15 0x11d2bc528d69db5698ce54b26257ccc8b8c527455ac6b2274b54e50d4b6222a66a2ad1128b19a09174d44e98a42a5b11435213484895226aac434ccbb8e858922bb4cce645c399571d43521528a51cd5f272a663a52578992c4864e54b4b4ae9085b9cc8318c7b16e6713))
(br 93 (k 6 13 0x1112945394a81102a904da048d2952a278ba90a7c1ee4e8b88327c188ba3b93e9b4c4a540a5286b3c0e690aa68b8af3b528b152d3d4864e8eb2c24481524794e4a952840a9536c7) (br 101 (k 7 13 0x282a923519262732636310f54d1752cec29a3215639a45622c4aba5a7a90c9c90c745a9454e65e2b70f49c5ac767a5150f44562ff25ec990fb3863b1abe294a12644ea34972b96b4ed5f27c9711a4b95c9117915dfb560d21ea329d514a2ca4c7998574a59f13) (br 103 (k 7 12 0x1212148b408a94761a558a94851d12a9ea432763a6c13681549454e521948ae077409329b6396b130ab31c81548a9485393c87719c6f22cab242814287729cab5aa949da269f852927a0a6b451a337117534091d23a3a933274844cc4c45a958e243272975158c4de4e9dac64dcfc8b55a4493a2e8992f4861a0d657a2890c354524a52af) (br 99 (k 7 13 0x2053a62c4490ca51d344a904da97274850209d2d5228ca972788a52464b72a63a23a509523aa552f7faac489521e53912aa93093a1e490ce4eaa50364b68e99a3e1e486624512b9134e9134a489e24ea99) (br 91 (k 5 8 0x264b12945290aa92b2b392d45499a662697a421e4a53fd62c5) (br 90 (k 5 6 0x1d455c44812944a5020f2913fc218d6a3a6d32c5) (k 8 15 0x409229d1274649b29d0a3aa2a992a42a44ece66a4293d30e4cec713a2a34ab4849aab22347da29521e4a9939452a5feb10a9898ba90962a50ff474f289a421e53945d4a1e46b294511a4f63a9114a4a54089d252850d28ca2a9c899d653945626914853e2448513a8aa72969e4338de45443132732f09b42a5532295715053547529205215485283ac9d13445228110249067488aa3c92e7322690a8a54a632925a88bfd62c5))))))))
(br 137
(br 101 (k 7 15 0x912747b26c9f22c9688a3c93a448a1274378cec54d8993f852b252e18a572247f459292658ea919e98917629421ff2d24431a753e438c51275098a576ad31356319fd16b10fec18a92252926444932874b890c2c7f4dad44f91642d2933d339888bb3ab48690d858aec1a66bf) (br 77 (br 95 (k 5 8 0xb13fa047314a6495285b1d290e6e98814a6b6c1a16c507eae8a53f9274b6170d) (br 104 (k 5 9 0x5a96eb9e5cad8fe8599e40dfc27d6a5796f0d16a5895e5b91c5b98e5a8b556e1a6b) (k 7 15 0x7927452a52408614c894b14894faa40ce969fd5b42d322646b25ac54fad48d081264a542d4235ab496ac45891aaf1ab62881106c7ad92785adc2253e6392d4542fad8d5ab6b727cb113e31abcd64b55151463c8616c913529499475292a296b25521952d58840962a11ad5a4a55ecf))) (k 5 9 0x18ab12b42c4a590a4e3fadc5895ad116e5095ac721abf)))
(br 125
(k 8 14 0x96c75273fcb19215287fa9cc72bd8a49d1d23a57a4ec52c57621a63c856327488a3a9dc559216a90aaca527cc92c4af689cc2cf214b63a4bcab62d5e7f9413fca08f75f27b47938af4751525a93a2a955648acf6c68318e9099251521529514b5391371547e764e5ff532525054b9ca5a4c53b4a6425654b484bb5064e12351177451062ba524096b638e6544af5ad7655c84639567fa8aa4cb63a2775764d314b4ff25a7fa9f450c9989ff3f85d0c3fd4e5495a2555e5896a0f6ff17caf2956e2a4b525c5794ab72c5a22dc9710c831ac736392729aa52bd760a52a58e952bc7f94a57adc8ea9a94c84b12ed5733)
(br 101
(br 153 (k 5 7 0xb10e663a533116255a7a9097f2717e3e97d90a531d) (br 161 (k 7 10 0x874bc4a5032145c909923c962d10a1438fe4d95629576c710f45e6251d41939214b63a2b4a92d4ab7f98c5d95654a7a9792990a0c5884dc2d1798897d14b1d85299d941938c1ace19a4e27c852f8e887a4e8ecf54b4bc87ac5fe43) (br 169 (k 6 12 0xa109185a2f3115a5a9564c4c547c635890d244730c71f5f99757cbb45d4733d1fa589d90ec990c9c9d96353d3b96a721e4b152cbf4864e48490c9d06a524e85a0eff) (br 65 (k 7 14 0x2ae629b21c569564357e9ea43271571d14a8e8bf4f64f632c6ff0bb2ad0e59d1f5fa5e4c5679e8ab90f0c2ecab43a5e9e88fc9d2d5fa43b325e90a7a5fe8c5d9565492745d1f5fa43931218e8874f5ff83) (k 7 15 0x949573125a8ac7486c9c3154e55bfc45d0b9887f2fcbb55d3f93890e7d274fe3a217452ad619d9fe2c4bf47c7d10e9797f0d10e4d9565d97ec717e8fa2ec627b275149dc553927697c842fe1a6391763d988b98e94a1abb1fe68a1aa71fe7f47f4621c3fd168bac4bf29a9fa7721c99cc8e88b2adfe28aa553c8aa7a97ae71d14e4f5564d96245bfce783)))))
(br 85
(br 103 (k 4 6 0x15e5290c939365798d53121489365794a83) (k 8 15 0x754a494a048ec442c95221d12a5242152954f52121d0612121d0c43a42832163f9cd3624e4d9fe8153499a63114a44d8fe568911fd071d35b1c8894aaf13641d5e464a97fac43590612ab523f15106a968adc439114a51d4184ea4529474d6bb23a4d95e5284e95ebb5ec57a2c214af529624e9cc8ea625490ee621b2729c98c2c3994b1f2628f90ec610aa522c989cc3993a9113a39a6ea61179897c8fd3c8fac64ec9c93a3a989cc432be66274a71ac54abcc6bf))
(br 77
(br 133 (br 95 (k 5 9 0x10d4c426b0d9390d4a63a514914fd21122a2dcd2998a0c6b) (br 65 (k 4 7 0x274a921cad3444a642acb14a2a42b7) (br 57 (k 5 10 0x9094252b149d2d422c612d6429eadc4a8951e46127592bb27a90b1ca18b535a1ad1) (br 49 (k 5 11 0x2d916a71024eac4ad2d460c3364aecd133c93dccaca7b63) (br 177 (k 3 5 0x6393a9fa5b43) (k 6 15 0x1215149ecb44858b0f19268851e431d4c53b60cff27f592c7264752d43d3bd58cf242c72185f19c8ba765360d7743242a2a4f73)))))) (k 7 13 0x4e6c74554d4b50ca5962909214758354c62942a9cec434bfa9c5ce64346b4c4c619e5ba54632b28710d4395b8b8c698afd3d4850619eb5c7553143172ff3ba1c9c98a1a5ad8e53c6349c4ecee8618d4f49d0649c5092162ceea70f08762945c5942a190707))
(br 93 (br 87 (k 4 6 0x94a0c5f24e99afca728b07) (br 82 (br 153 (k 4 4 0x23b5f23b4d0ceb193b17) (k 7 15 0x24e872634d4bd5f42ca293a9bcec1dcbf41d0eaf89d9decc2fe4e9de8c4ee429fac79345c8b90f324c7b98be8397f831274ec275922758a7310cee3254e29d7f5308153a0f43272a290d22e815490a22e288e24891640d153a83)) (k 6 12 0x67c44b119e9097e4696206b4e96265cb14f9cc4357e678e7530813248d4e95a8350d0e21cfb271124cd3e5b843a049f5a896d8c86a6f7350d33548a92d52218e8718f434cd5b1d))) (k 4 9 0x53b1453ac4ad3447fadc58b3c568d6c7122bf)))))))))
(br 97
(br 157
(br 139 (br 100 (k 4 9 0x5095a5da6f1513b4528693a3309484af) (br 154 (k 5 11 0x2736f205212ac47d439caf2a4a3252456a73594890345102b1d8537) (k 6 15 0x1212d49b9e477424145acc5569c39499ca425a8acd4d373c9154e4792d6c6849749d09b8aa32849272caa2c2515a091a514acc5521588b58ea04274b5b69732fd5b9384793695a198aa5))) (br 144 (k 6 15 0x50d7325265d3c0bede2199ea984333e8a514ae324b594c4ca1aae2d6c2df99f372ad334bc4266e6595332cb3a1c9c253391574d4594da8a131f) (k 7 15 0x849418aa0487a668fa548ea7284a2a5fd434a61e49d43253198fd245b9454a5895853954e4e5ce1e57cb789e149ba5e99a277b2922d63e276277125298a6682a5a8aa1e2de275d1538fd9c49d3a8c927a291d1e56a32519675794c489e245d8a88ab25199694318a6796f99929aface9bc4d1d23b2708b4893a5ac7d6735)))
(br 137
(br 99 (br 77 (k 6 13 0x15d455394b50914244a12912d4598b35694a295124896a4115a529095096a2b4b5488ac4a612968f25750d2556a48a6445509509224492a4c92922f054d55a445355a9b49093248a2b1d15a83) (k 8 15 0x2b4b329494932b512a49946598b34895b5a88bab592106b70ad4349c470a6715084ea8c9126aaea2ead2cc44a84b5d592750c64a0b5bcd841adc631fd43467162b6a324cb72ccb515ab98ee44a84c9bd9ac9a83ed6c71938c64d4fe29435a756e8c8adc9c7f18cb74677653d3549c84a2b5bd592718d514653523238a6b5b5bd3726e6b24c7fbd87f467168b2421dc8716cada2e4e2649d2d4fe565891423fce5293266a17c472cc438ad274fe49a7a599ae874b)) (k 8 15 0x119544c91e4ac91564a329d29e2ecb4b52f6158972d93942484ca4adcb42bab72747d1649d11414a0ca6964f596464cf4a4274b54d8ee9ea8432d394eac433d4dac905284cf9ca32919aacc19327a2889a88a8a6b275156a28450a2c4c9dc415451d5354e98a6d2faa0a529a8ea52ad672192948e29c93244a7450532b4a7294a6ab59692f324a8af664d049ccd62a193454c5392729b96d50e5a98d0456e5e98d352984c34c4927b484ed05314f5350b5224954e95f33ae98d154af081bda1a65a7432d3a57ccc94ad68a1279e97e8c84ed2d36b32ea3c9dc9baa619c79a5a2e72036b2481a285d2252aad28a3a92ab32bca1a4ea584c5c11e7922e43ce5199a9176489aa2c952ce9a325458e8b132426e5d125613c8d2c49928ccd42945d314f22491264c75020eaa122436ac45899240b1440ad6524a61b21))
(br 153
(br 99 (k 7 14 0x1cca125c4e8829fe9d4b46755896274f68310fd7a422face16a9cab493a2464c663e6b0f618d055da96770a8ac7273b9192fa2e96cdc558d69e8831bd5a1acee1329d8cacc25aad274b5284d62ccf68f) (br 89 (k 7 14 0x1155448ea5321156a2a533554c285228a8865a95b25cf24644192647ab4bf0ce47c9d3a0ce4792e5aaaec62d5391cd5f174b42fd392856a3c8e6156bf488733b92e4dd458cc7ca38ab9a94988aa68ebfc7face5a84bc64ad65a970f) (k 7 15 0x464ac99351233452be55c5464cb4b52aa629274a856a969787f1cd7e9d13a9509d55977631224cabe8a129446ba9aa3aa2ad2815a81ad021d8962dd6c93aacbb32e2a9c8911fcbb10cb52728a9e5ab03b20d77633bc5cbdb1ea9aa257a3e2ac94a060e2eca1295ab254ab2be2f21)))
(br 161 (br 131 (k 5 9 0x12d09ba52815daa6122814d8408ec6355c8490a7317) (br 127 (k 6 10 0x23a8792d2ad1d56d299aacd53036a0b530d6634d90f419616585aa6d61415670d2a2a2a9626c6b93849a6e1e43d06c7) (br 135 (k 6 12 0x8f16d1f048a064218e1a12a48e5c9333e2e09d3399e47a45661176492d9a8e4231949163a6cb3aa62b293a6d4b4bd8f6b1174d886cd517408a5638a7cd63ebb09ea748f59840d862e26e1acb) (br 139 (k 6 13 0x1594142953a57d147915a4e894a7b455d565556b22b5552bd9217650a553d1747952c242cd02258ba52ad42046d16ab33397b2854b32cbb3c8c98495f2114b26c84aad660eb4b2ed8f39) (k 7 15 0x4842ed6b52e9eb9c34aca9690b1c90d4ca5a42b9acc5052d63a8a8c949849598ea5282929416a618b1d2c4c954d29416421124ca131d3255329690ca4a98c6244af59c161b270b5c850d2ce3aa98b382a820d647b1cb354e3f37197466925cd2d86a6a53d732cd1990811e1baf65c4252d14e1b5321acb21a90aa6b30471acb3d7a8ec72a665d3e4f2f))))) (k 6 11 0x8b1dd7356e1b273fc87cbc86c7c19c7723e4e49e5e8facc56672244b51e6428e8abd152193a1317)))))
(br 137
(br 144
(br 88
(k 7 13 0x153ceac29ccd51513d4d4da4e62a315222529bb15071b45fa444e67715d5a2cceb124ed7d9c90bb0a5260c94aa6c18ae409b49cac247c5462a45162a640a5257ec335575153ce1c62561948c495fb0db4b09966a1523c96e629c6e251529a6cb44dc32ca48f4d94d4a48f498d122d46af)
(br 100 (k 7 15 0x27c8906b4d9268d116951269728427c1b42c32902545753db3c32984934d86292a9b20d1f15c9322d0e1953512d4fb14faa90f642d974d842a1c9354a8c21a21276b08d4c4a9a5d21552a51464394a54afc47452d14ca4ed4d4d51718c6d344e64783592e8528b4d94a1aaf) (br 148 (k 5 11 0x4d50954b1caf2dccb2fc428bad10855b96650827cfa812bd52c5039a8b2d1f5024b4ea3c95eb5) (br 142 (br 84 (k 6 15 0x23d0d584494b8aa98ba23905d63ac29ba1b8926f712eeb49146399e6597e6923445d8e658b3314b7a191a81) (k 5 7 0x2d44917e5b99e7916a5799e65a242d48d434f24dd0d44b44204f2c5)) (br 166 (k 5 9 0x84a7239862a670b4d58e33cb32bc9715250ab2c547a9447a350d) (br 154 (br 156 (k 4 5 0x9dd4c2a54a34d148b99ec7) (k 6 15 0x2c2b885d1256140850903755854a469e4344f2409426907d22e6e6c2d889aa51ab1210e81244e22488a13643922810e44dd03892e8d21751aa918a2055319)) (k 3 5 0x1095153b5b50d)))))))
(br 139
(br 132 (k 6 12 0x814a4a528a4aa9a28aaab2d5252b2432c8326d5ad115acf1452553652996418a120d5249b1c26247a6c834ed4a4995abf09b6494a45abc408ea1d5323451a4a94ab3) (br 153 (k 7 12 0x2bc5998e649ac629922fcc92d8af31cc935d2d3b1452d4a95992e578b3628af2a57e7b063accaf358b3152bf3da0c2a58e5fc2c5a893a6a62d157124e62cbd190e64889ed154b994e89d4a4b513b39d584c8f29caccad2fca925ea2ad6eacb) (br 162 (k 7 13 0xad9ac6495e2193a33a6c2ae9bad8d74b17e7b17e639928b116b0aaf0b1538599ecb0c5a58d6508431ac7f13ac70febf15ecf4da76418b331d1634450a6c399ac63a2c6399e5fd2d260734991f5291f25a74498da24d3a8b5d59739) (br 156 (br 101 (k 5 10 0x2d987bda9639b56791228c9528b14a2949954dd449ab2888c79a94a9d0ce4e8f22765eb5) (br 73 (k 6 11 0x31c5f6c6cfaae13a75bd8cf2f8bdb1ccf50a6c6897e8faae7b22c6284bad4a9638555ccad5f99f4b) (k 6 15 0x26ea1a9aa984fb147f16fb18e6c70d13fafc548734895ecf18e67a86d69b18e5f8af67dec628b565c7f0fe1893a35b1cbf33d374b2a73b1665a9a25f9ec2fd3635af68307f5f95a578d65998e8b))) (k 5 10 0x5550d4a46598a16140d05434f56b4d5535d1351fd831ad36398f685996b5)))))
(br 134
(br 138
(k 5 8 0x13151427298a654f97d64bdabea885fa658a2bd93412b2ccb1264a7335)
(br 132
(br 148 (k 4 8 0x18e59996689d4bf1945f96e85) (k 6 15 0x14f0a964b2b454e42bec4aa463ade5e32d55a1a969c9459b8b78f96d2dd4b50e634102fccbafa874597a7293d645996f530930aa14dec5b1adab62d5b3ec54966cb978c92fe634d))
(br 135
(k 7 12 0x14d4d52926aa6a52b4b24b98d641916116a993e4b5516659ea94d84daa542a7b1432c912a6c209347d96a9c299e6289329454922c515242a5a3db3d364bd394b52968acc3591626c85629a264952b70a59aa52b5)
(br 150 (br 100 (k 5 9 0x4e926b713a43a8ca5116af18431712b2a6a94aa46d) (br 154 (k 4 5 0x4a599625391454094aa9) (br 148 (k 4 8 0x161a1965a0a736d16a7d6043ab2a69) (k 6 15 0x31298aa5b154431185535a4891e4ff0c4a9512549614bc2e94acaaba98e64a894ab6a637930aca8db894c8c2a967341099226837117e679962744ca95392d5a22658b11)))) (br 162 (k 5 9 0xa691aaca6a2de0b2f4c49795957c67cbd53828a9564a5b29612d53933ca99a99327) (br 156 (br 152 (k 4 7 0x18a3ba84a514d684998294aa919eb5) (k 7 15 0x2b7050d7a733c2deb38f05fc14a52d6b27de0d892b25a94b7d2b665ddc1fd7e6599f530cb2fe0a67cd45a96e2cd8a07e9b1ad8e5bc935ec4b6ac5b5ad7e2c6a9244b395250a74a69e5972f18333e224469a132d0ad4c5a08cf9ac7c628b71dd42449a2605520fa75315592656b29)) (k 5 9 0x15d2d2aecc416ea92d662a1d44102ccaa589566a29499335)))))))
(br 104
(br 154
(k 7 14 0x1194a6664cd52488592a56aa5d7454b12ac993511295c53a2a64e49cff30959465225ad14c488b2449d2b561a2b02ba959624492a4c9a8c3c4a53731d520e23c9036d1ec58994a54e9292a56aa0cb44e8b12b632c48af2c447d5a9d64c546397e2b2914b452a74a92c69a3fd452b299a7676678751623a91a14a7421d1a2eaa65339)
(br 184
(br 132 (k 6 12 0xa2cbd3747d155451923e968eb4d14564d650b022a9ebe91aada2abab28eb290c7595595454d97a6e4b63ea5) (br 138 (k 4 6 0x4db24ff28b0528a34d051d) (br 135 (k 4 5 0x13d4651f28a4eca45496658a532d) (k 6 15 0x4ed455d19288a9a1624ca23956054d4747d6952a476ea2c4894a440a54612a485b284ea64a952cb4b1aa2578aa308da4e8c94a4c0a6464a3a6d12e56aa65b45))))
(br 179
(br 133 (k 3 5 0x1621cd6a52cb509) (br 69 (k 5 10 0x126b78ff3756d3b2772d0aa42909b28ea82ca45baa236c7d1d) (k 8 15 0x4ea76b305b52c6f59d6c4696e4f92e579291928891a9d204c7245466b111416669caae8f857c648d2de767304ec644ea128d2a4b7599ec25a18f6b18e66b33587faccc92dd4f3da0c4bd1d4a52d13a63a533347cd62747313a9ca2a84dec7fd6cf62cc3fe86469ae969325e9485f68b414ed29444a8c75059985295ed2adc41d0c5bd465a13b2f0b72a68a3aacb294b6122dd5f8abec4c93a4f9464249d5296a5892f4cebe2749f28c96abeb13f929274ff548b2ce51acb)))
(br 189 (k 6 11 0x1294dc94ce50f4548ac9c8ac7c4e66ea1a12879055054d446661324096f415650b4464e5050b4463e2754543ca296b39426535d) (br 194 (k 6 11 0x10544441f166b08d428ea8a96a82a22b31624091a82a22fb2b2c08d2a2a1248c7c82a2a444b1b872f4dc9bc9d29598a2c2485aa32d4545bcbdf62eb51234b728294a232742e3f53) (br 199 (k 6 11 0x25285c25414e51549c8ac7c5191647f5287cb44168a51515a0a22a6a7a49e3e28b274cd09949455d458a22b59c9655365b5d) (br 204 (k 6 10 0x5f68a48d05593fc5aca42662a3c92254a5305273112829ea229ca6e4463e3250b28b414465a109b2b2b454165353) (br 209 (k 5 12 0x25288cb496a533d4151512d5453956491426ca5648132b115a911ba8a982a2b5d) (br 214 (k 5 9 0x2136522375222b51530528315222505391f64e8fa525051596d4d1d) (br 219 (k 5 12 0x14142cff5f4b11d48d5352921ea88f248a2b054444465a8fa4e1265bab34594a0a4162b53) (k 8 15 0x8fadcaf276cb2fc5495a275622c5964456a9f0fa2d4ad358b57da3e7710ab28ea514b12a60a232b4d062a5aacc1d6827fa9a948912a60a4e622c72725050b4bd114253993a2a9b9f6272a5204b132464a73414465a2be93a87451d4b5416525152d1230943d158fd4c6597e215395947515305454b5598a2ccd094e527213294b53e32b413fd4d4a5054458e505394450b0fba8a12b1cbc9ca8288cb4b2a0b2912da09228ac7ea7c1)))))))))))
(br 99
(br 154
(k 7 14 0x5ace4810490c53a0c56a30861a29432922a30c644e98a5296aa884dce55d5449d509e49996a19c5293e7912672294d28ca44b78a2a6c7d1363ecb4911970f4cd0228a1e673054a4ba26d0b32cb324cb7348628aecf5c49ca8b0515143d362b926870932cd5582ccd4a21ccf8eaa4549068ea66368f21cc8322c9b9685692a4e8928ea6c732fe2ac9)
(br 174
(br 136 (k 4 5 0xe6b72fc1ce669c922b5) (br 130 (k 4 6 0x409fea927259942c51323ca7254adcbf) (br 64 (br 148 (k 5 10 0x315332125496a9964db128a99a139d16aad62561) (k 5 15 0x1b35ddbf1acb1a8783166cf93ace8ca3e50ca1b3d7198a6e99d048cb06ff)) (k 6 12 0x42d1489039a6e4da4c9b9bcb7a0941a68a6a9f2d4cdfe214a797ec5187aca62a2ad65299091a09fe0fa991a45aa265275))))
(br 184
(k 7 13 0x2a4549970a294a9448a5569971e50b50ec28ccb4398ad1956196d1498a528cc3cb2aaaa6ab28594594c2459a3262c5497a522744393634ab45ba94bf099a8acc5fb14648a54a4c9b3aa25baa65a25aa2acf2f47d298789797ec94162b53)
(br 189
(k 6 15 0x21f29474a893242d114ea523cccc2ccad29596adcbc13a45a53454464e87a7a15284ca6729baa28a9374a51150e3e09767ab65b9263fa6c84a4e8ab2e5f53)
(br 194
(br 169 (br 151 (k 3 4 0x62a4ecb0a9629669b) (br 148 (k 3 4 0x54a1c9b2cb09) (k 6 15 0x8490919ea6aa4abb0ea8a668264acb2d4445365a87d2c5d557a0941605095a4c996d1488cf488a4e8ace4a5a5b37065ad727a0a6e82a231f))) (k 5 11 0xad2cc17cb3a59f6658cb3eea2a914a39adc2a4ca17966c5267190a322e96ab8519ce670b))
(br 199 (k 7 13 0x2972d424b729f6d1964bc95b08cba7d0cc508b96a130b1171925264a22829292728ac1511324da25264cb50f2cb0941493ac69694384d151540833e1662a872d43d1547c85c9d2f4a8419965f10b3ee5a9cd9ca12dca5c3d5353) (br 204 (br 169 (br 136 (k 2 3 0x64cb505) (k 6 15 0x67b5acaafa2ab274b4ba48d04ff4bc750b0cb5314dd554f682a525a8f95b979ff6525a556828aa7a8fa6e0fa9b12e5ec913620742ac96e2dcea59593291454a64e19727625519ca2b05)) (k 6 10 0x15b52c54a2450d2f4392252ab442d15446669ba5f730bbd0d4b968a932559446669c8a997d84a2a664aa5f4f21719)) (br 84 (br 209 (k 5 13 0x14b466ce8fa6693c2d2f2049ea3299c145ba1329136c925b1d) (k 7 15 0x282979454e60aa69fe20d935129a829925f4a44da1659996849059ca843265e82a52a5c3cb712e264cf51889464859dc1dd4a44922cb49933584ad46566266fb41d9c7d99685818ccf96a729ba3e93d04859934d065dae4e87c1529a9edc409924cd27218649fe9714a814c65a534c94a53a338a6a5ea54a613ad)) (k 7 12 0xb52fcc91434bd3356ae644a320f32d425512ca94d150520b15a985a93b2d25e82a3b152aa8ac275a15b2d23ab5424a9c5746811464998a5a9664550f1924c90b84cb4a0a2222e172719b56d372fa992d24e85a5f092d75a3ed0b2128ad4f4695)))))))))
(br 154 (br 100 (k 6 11 0x17b4cc204a12b666938c54cc67a5327548c22a4db4515a528693c84dc3c6d5053328d521ed414acb4c4aea515375695f15) (br 95 (k 5 7 0x489e5192665196a5793948acc2bd624ed4a5b90ea9) (br 101 (k 7 15 0x13a8a88c8d29da290f4cd4596ac4a1294c50588f69d31497398fa5284e9dcad465229e942b32d4488652b5394668a24b32b0aa62b856aeb4537e29ae29da676125b53408a54e92d4e5fe24f452d5330d33909b40cb652a9) (k 7 13 0x8b2ea2be72a8895266a9968af8a93a26d6a9f09b5496248acc4b4f25167211e59ac4c58c8b39494222a969e519166a2ca5021e50f5152d4652a26c58a8d2918a49936598b35895e52cb42ba530f11e2bce552cf0f250966b7)))) (k 6 11 0xa9235270b73b3ec4264e96a5e39a529b07396a2a93afcb715246a5298a4e4a55a4b5154a527b08a92367acb079122429b449adf57054a665a8adc536c5)))))))
(br 125
(br 87
(br 103 (k 6 14 0x4f0ec732cd730b368d93bdab6218a639ac73726e598af4b115c9b46b1ae73f26296a5229e98c852d97890cbe3b432873b) (k 7 15 0x1211124e96249a7c5cc9320e428b12699aa427d3f1cc8b939353888b4d9520f64f1477b20c49ef63b10651936359269f24e41a2d6e243394a5654744dc448ea22a55a93b267270c99aa83151530516eacc456220aa527c9359b4454916bb1424d905244b14f89320d164a9053fc9d4355214c9b2a566c5))
(br 147
(br 98 (k 6 11 0x52b1c9b27c90a5e8289d43a52bb2c452ab25b9054bc63c87068313e2798e9fd0c4f96f33082a949d2a4868fa992c6c227ca92c4993b8b719c4e9027f98f4708d27e0a94aed36b3) (br 100 (k 6 13 0x51a6ccb1327f2745263aaca82474b1cd52f438a89424ea5f7358d33af9454d652bb212519152149d4d93d4bca37fadc4da7e528a59aab44a642b1) (br 104 (k 6 14 0x105489524c93aab10e54a8c54a942154a20c8b28d5226ca54cadcae96ead03aa44992949d558912955acb109484ea4eacc225294091d3a9392a5592254ab5081b093a4849f50c9b94a6e529feb1) (br 93 (k 6 12 0x874149d435290a5a088757e6a15640aa455a94ad8e8116a24e95aa91647915b594e60a08c3966484d0652c7) (br 91 (k 4 7 0xd2ff42485a6c2ad46b1a66a1a949ea0a99) (br 90 (k 4 5 0xef0d2a44c93ab323a4848752932c7) (br 88 (k 2 3 0x11542d21) (k 7 15 0x1fe84922a929494a3a4c88fa163fa1c9f2641fd0e435494c90c4c9349d2255221b09515214b4854cc9d146a952b1c94852b1c9f5cd439f8b1b1d332966aad28e99a3e2929909eab6381554ac72b4ae4d5294f4ad26d3ab3))))))))
(br 132
(k 7 14 0x2a4a50a59093e8682965ea952d3b47d66cb2528aa3aad23a4f94a8582cd53295051d294ad67aecb715a949124e94a5491d2428fa95295b99e4752929566d10a994a2a12a52cbd2911e94902a91022bade4232c9f10e39a8ca514654adda250d295b4a0a629fa52a92528aade1ac9051957a1c752d485299b9214c4aaca4bdd1e162cf0b1fd512dcb3a5442d4a8edd5594863ec7)
(br 127 (br 142 (k 4 7 0x1434d54763cb454491455a26299333) (k 7 15 0x6298ea3a9218f350b168adc8d16663b14c9999353266e31cc92dd334de63150d19ccbc62a929a98e54cb431e7296ca4273299fa5ea8a8a14a4ca9cb3052aa6c22992f3bb2cb7224c7968c98ac342d427b3fa1d1652a88a929cad18eb52c4b710e3592a58b165b0b)) (br 142 (br 153 (k 6 13 0xa328a8a954671e46395a5a9766598a598e72d0a9326ea344cb3165b210a54ed52ac993355443c975546425666a91) (k 7 15 0x52d434dc665522a47926ef294b448fa6e4dd1fa5868dad4397d2421d3b52d2f54a933503b89e3195651e0cb5a97930d1c58a63b93639acc3cdce5e5dc43aef6755d4f14b5bcc61d8732794fbdcbe862acb3d0ca32a2b39d851a2c519665ef0626cd1586877518a68cb66f2104dacca318b8358e6e345214d67715)) (br 82 (br 157 (k 5 10 0x1455a4b703996651a2c79c388fcd5055167f210a2cfe430b0a99a912b4a9b2d) (br 136 (k 2 3 0x1394b4c9) (k 6 15 0x5190e4ad14131baaa561624c94e66a516b2a6a672113fa28bb2dccb1169fd1643050a9524c990a7a192a6c866299a5b0b28ab8992a6a16505354c65b0d))) (k 7 14 0x13f5896a5b9715358a2dca32a48564c852d0e32f25a9fca494c14545574fe4296c2c265525a962598b5166b15d88ad3c549dd9642d5a2ad2924296aa495264525a350e4285a2294ac4ad12f22a429529acee4285a1a94a22c924288a528ab1d3731)))))))
(br 133
(br 132
(k 8 14 0x21ca55d53d28ca90a3548634ed299081e49d54b2e2ec90ba94aad64b445191756b3c6893d8b852a8d5210268a9642ab053a532120c20529909074347d176484fa1d3d28ca91525094b2165aec4a642a1a3e549432869b47da25dadc263631cc90c9ca98e648473a197c6b15a8f8f89323aa0a328b8c990a6294d0d734d822d1555154ac90f49d463c8cfd355990a94569d596c710e4d8b0cfd17345211a37341898cfd4756d1f53d734989918e90a9490a7e63a6d46bf)
(br 127
(k 7 12 0xb543412a58a4d4ea91ec8313a878428f33f96aa21e487a4eb15492949d5986b2cb71362a59645aa62ce65cb51d4a52786b248ea762d53b52d439491d41e6693b442ceadcfd531472743d9611d6727a545372d17c6b25b0fa1a66c7)
(br 142
(br 150 (br 77 (k 5 8 0x28ca498e52cc7aba8e64cb79fd0c24efebf14390a6b07) (br 67 (k 5 7 0x50ca29432fd8f6b0bfa4a43a14443ca3231d5335) (br 57 (k 2 2 0xc720f21) (k 6 15 0xab31c6898e3475a4cf3ec8b063c907a597f63296b194633c755292c99921a1ced270f250e425f97c9097e69)))) (br 144 (k 7 15 0xea9da9e2f8d65bd0c8341cbf2b2b496a53d432dc5f96e555485f59cb764dd49498e27a83d9cb71d68619767126a4c1c8389b415a265d0f2650c55a9d071563aa0f062fcc74a6673f0b54484896a8968a922482961ab095663e2463a0571549935113f51d7350cbf49e1a478855854d9482d53626cbe35d0d8e790bf41ee651851d3f068b) (k 7 14 0x18e4d61b3f22e146d990649aa49108354e0e7f6918e107478684d89bc9a86c1c356f1462d4a965936c191fa1b1e7f5129eb9863a4499132a531426ca54c922b50cb33c9b5190ec1a0a3157e9eaa453d36398fa36b267f450c7b48c719d17286a7cfe8a1a33f0cbb38e6a1b1d714d6a333)))
(br 147
(br 153 (k 5 7 0x1054454aa7b2c4f95773193b9ad6888a54469ebf) (br 77 (k 8 15 0x263531168ba0c41ac6c51ac2fd2141726b985f11c7f27c635d8660ef7365ce62ec7317639dcda3418c5afc87b18a9b445f99e43c352163d3f31d46cb1692d57e3e9871fc955185fa8f26c18e6b9dfc54d4b58d4160ec2bf90d21a652049d4a8a92e721348b54857327d535589a9cd3f62d4b5ad57584a31492b499bad4e8b4f2c221911458c70cab69233f11e8b27e86e0c436eab0a2353518c74fc5ac36c6b98c52acb72fd075b) (br 95 (k 6 10 0x8b32cbb1454854a830ca08d76358ad658f64198c45996559354148d26433aac8b44506912223a9325ed3f10615c1465a645aa42754ed4aa3) (br 101 (k 6 12 0x1631075315a4198c13c7547a7e4f98e4ecee274792150d51468ad52143a8c65d4fa98c7b9855b44c7b19cc2752d51ac6b98c6418a358d2d529f42b4a9518d62d4f2588a528c8d2c64291) (k 6 15 0x58c68a8cab1560a643d4d8b68d7614d8b518d6b58bb2dcc941a231f0a32ad1e053325465dc7cee35dfc0e6874ed762ed9e5b87344556358c941dcc47c7d2446b519075b)))))
(br 82 (br 157 (k 5 11 0xe627f53a7ace53d675fae6999511e52d59e872116aa294590a871f28a98a664ce4317) (br 167 (k 5 15 0x1493242eed8a86b0cd54d32552a4c853d085625755364331121989a30f4cd11) (k 7 13 0x47d7350c31e5b114cd0f2d287c5c1e54982a6a434bad269b2127e9eaa6c184ed0d6741cbf4fe662870d968a95a54943cc98f8b0a87355f4c1ae74d524c990d148fa6a9e91f9893554cd187a665150f8ba23630852d6669e935435418f82ca44c92d6420ab65a1a5ac866359))) (k 7 13 0x4fc5fa8aa7c7d0d22f0f0ba3160a3a8cf2eccb2fd6321444516522a50f4a54b22f4598aa28c84088ab8a9aa90bf53552691d4458f2b110ac9153a788f28d7eb9a873b908bf13551d6c9ad0c63a1a87a4331282a6a774541e5a9b))))))
(br 101
(br 153
(k 7 15 0x4d53b28a9fa6a9c9353158e2b5671f4b42a63f070bf2c53a218b133a7e4fe77174851113f1f53b50cc58baa28fcc4469564ed623a93226a9d58c9ad46822c7154d6224d51f41553143a2a725a8f31716b1112fbaaa255c854a2c475234994449aa423169da2a94fb27121a8ac610aa52453518f3f8f8a93251915443316a2a7694cfe2f1d)
(br 157
(br 139 (k 5 10 0x15649cc639d4c26a93a753f52a628e8a584acc177274e939485613c85da3eadd15655561343) (br 131 (k 4 9 0x4a4ff465522a66a295a2a30ff68d8d53) (br 127 (k 6 12 0x167354bd294b456d0559c9c4e5514b567194249aa62aea5296a4e84aa48ca4e2829aace2b3f12949d0526a48c55095992949ce6a1b4429c5995d8356e2b53) (br 135 (k 5 9 0x8b68c9f29284accb0ded5d13e4b54a52d233508ba2ac22ce5a84c844857b27d3729) (k 7 15 0x2cce64edcd6354d430ae59b46b9ac6a1d1ca1891a39ac2ad29a3ac6a1efca4a7ea9a8617ee6cf22a82a335b0b1a9519425276cca6ad79360d536892154d35a18a295694a8c84a4f5350d5209952a3a84b4484e151959c7c484d1b9b4633e86ad854a330945484c863f2f)))))
(br 169 (k 7 15 0x32e5da52a399e4360a5ce424456b8f90d4a43461b050f2a899294a7f21a1c9c4864f09151a5a625cca368d4765ccf2cc82a52284655f4d186a134393cbc2ed5b9389b5dc8749c2ed42c9acf438493d5ce631714393a0a88a2aff1ff07) (br 173 (k 6 11 0x10955c9d2f60cc1c3d072529a90f97a5a8fa0e8ba4c245570ee2949f29a7a7b4a448aad0993acc43d3984909225198f8589931751c84ca48bc164e4bd2741493a5e9ac3493c3dfe43d3d4366343) (br 177 (k 7 15 0x11d253094c468a1a9aa7e15663638914256628f0d5253fa1c9c21296c354f12d3461aa7d0d3593cbcb991d4267e1a30d4653509ea4ca321e3a37e6397c758ca1ab7cfe868a97317386a929fd0d7f93bfca2a5e8f89ecb5050d18698f2f47e8648936434c72cd43938a1b1ca1c36624bd2984c3d07) (br 161 (br 127 (k 6 13 0x10952c1a263cbca321c43946a725a6b8e993546323457386cfca2a1a2c65a9ea6a9ca624d5398cc3c58482b443fa6e1a4bd295654ba4a7f27) (k 7 15 0x4f49d4fc21c7994a43092121d67f1d13d4dae73113d8e992476425886797717ac88ec85392a454abb511e49d828a4a753f4b50994884c5cacd26820b1199469b16291242a5a3c9c84a624268aa58a11d67e08ea8ebc8710f9721a9fa2e45d3f548735997d4f93cbc545a2568a0a1c91938a8a8b3f4b63a2b4a8b44aed3d1984c7cc593d2b66224331a795951c86a8a4ec1491938aca94c9536130f)) (k 7 15 0x84c7c4b50941d1d9fbfc8fa4284c3d1729e51d7f0c7a35ad4f93a5e49c31e2d6753e1e8392724e878f90f49d1f41f66a325a2c2bec1e3a53c878493625297e2d0f5fd077fe0c475319f898a132f2132187882aecab1ad4733e4e83a2f732129fa5e264b9b163da8e67956a53165db2ea399e914264e49e3eb3)))))))
(br 93
(br 157 (br 131 (k 4 6 0x4b68699cd53f13629ab6a1a6717) (k 8 15 0x585395155333c9089d2e7454a566a9afcb9e2c5cca39085f98b612b6922c321424aba9cdc8aa335b06342642a9d0c54d52a18a329b5350e4213a56a9509475671f14d26a90ce63f33292ada864e63e2131f2bd2d9095b9fcbc989099baa6b3ab614d8b56c6b8f9455bc5724f534dc5296a9d1024fb15662fd1f998e1aa6bf88e9b4dd1fa1c5ca1ab68f9435151f4a6428b881102a5425291052150294b15670f)) (k 7 12 0xa695682a731f4b5070e63393d4153a9f94287c5c6447382a2212c731f62e87a53312e663a52a1a9e445299b82230552b1e3e2ac90a228ba957e64c9c90882acec72cd358f86758d3f8bc742fc5356d378b8d65993e53a0eaf))
(br 95 (k 5 10 0x13b45d2f4b5214449da2f310b65883a99c9d5591726f214454b2723e2396a39a4f1d0f62d8d6af) (br 99 (k 5 10 0x27aa53d96e55c9c4e9ac1ec6b3ba7a398fb311438bace8fc743d92f558489322ac56b68ea86ff) (br 91 (k 3 5 0x299a2ff294ab) (br 98 (br 140 (k 0 0 0x0) (k 6 15 0x1232747493a3a39e5cadbfc122abd6d8b50e4e49e768e95e879fe17d847f8205223992f2c5fe6b3bdcc296b69d8949ff5bb0ae653)) (k 5 9 0x10f2429688e8bcec82a6a4ecab52c9c52a969d8ab52d3b8f93593c7493abc94a228aa3a9ba86ff)))))))))))))
  · exact (br 132
(br 134
(br 70 (k 7 13 0xad0f222d46b3085a6aeeb716693afc2528ea44a9295662cd5a678b764892cbd3d485394b5294dd7f032ca5495a5b92f648bf09143d06b39a85fcd48594c4c22e8fa8f4d528f644ad2474a527291598512ac915b992db) (br 86 (k 6 12 0x5999f2926aa5474194c94d6522cca5939278aa5afb1454552d648b7454a547d39a68a326ca525cb314564b2296c54a72466a4d4328ea8594c4c22aa2cbd2d64925216524f63b03) (k 7 15 0x16663d543ccd5812aa5797e969139aa042cc793a9031d1134d4fb49d5e63952c92869a9365498e538a699ea34852d5997e25a9a8e648accaf324bf2ddb624296cbc5f8bf2dcba9cc9d377d92d5c559514c4cd5390b7b4897aa59232a434d0a317898325365496f2f4b4325915f65ea3a7a9fc7606a50b72b28bd55351275f90344cfb5b9449acb54a2b29aa5aa5245022ccbf1765285)))
(br 138
(br 86 (k 6 11 0x1353251d29a57c9dd9c64a333d5d66a4d5674f63afb1192dd62408fb6493d8ec0c296e2324a5a685454d9baa6a2bed9d28a639f66b2ce6b13) (br 74 (k 6 9 0x2c52d9b91d4d64e54e3efb2c6558a718caba99473b08c96eb12969a4bd17b28bf31cb78ec0c2de9a528a2bec7d1ae6b13) (br 66 (k 5 10 0x5ba6b4d192a6a6b2d05169b1912527588a35145894a539fe6a1b6b1146af64a7491) (br 62 (k 5 13 0x4d428c649b0869ac49393c8beb13350b47538ac458a051d2aa204970c65a3287a36a9491) (k 7 15 0x24e9acb41345d348cb4d26e9da071d0652ea9a9118917d464e29c865c4cd56249c32a7b35529711fc4b45d9aa324dac69a3123c86a92a9ab127c2ca94a724aaf6485f95efb2cc545359db6c4d8e2b0c0e3a9d29a474899f75f529923ed5344e4e312c9206326d1222a8da8e94d1c5611626495e5998e8194d58627810b1a690264a6a8eee53a75)))))
(br 142 (br 86 (k 6 12 0x25ca541ccf2ac8f31cb714a3fcc727d2e2bcab31d9efb0d6968f24facc8fa5a598a525cb3a1883d14a54d6762cca57db2c3254a4a59f0b) (br 74 (k 5 11 0x20e9d8191e8fafcaf2dc5fb1c25ac73254b0b05d5354afb) (k 8 15 0x1250fb579075f952c90bf324c7928aa83a6a5d24e599fe49d17a19074bd1747cb76d8cb16ea1c7d374bc59c5d279d927154b72c231cb72ee149d85138acccf535f636c5b954559ff7327f472aad2a5a9fa06160b22051e7dafcb332440adcc781a94a294560566578b36385796edb484870c70e6aa5d2aba564463944a298e579954a751929a89d19e5b8a2649c4af8fe8596f4d2163f96e1e8d45d529f449447a9606102a54fe16295f6275254bc4ec7cff1223991252c0c52a9afb5999e2a59214eab4dc813fd6e8d))) (k 7 13 0x29465a8a4aafa4694b71145255626494b4d0b3ebd6d29d432ce26295277d889b3ca585cd422a9a46841e269f53ca1b2e8a16713166fb42e6b291668fa86534469665bca4a1b26062ce8fb3e1643d2f47d4b16f4305ba9ece5fa3e4d4c9a1c2ca98b76d95642d0751a873b0e6579438fa1e83acc26dfe8fa0e4f52d938ab4f54d4b4ad85b2c26e865f96650cb79d94385c0d4b25))))
(br 127
(br 156
(br 138 (k 6 11 0x6d276a99f64d62699a7488cf4309354453a7d26b0d1022a7354cd62c48b1a094aa68226911f545a6c64b14cd32ad12121ac6945899a9021f565588cba0a22b5) (br 146 (k 5 7 0x1434649142ca1a6659ad4908b36dc346daea90921246ca36e82a5) (br 158 (k 4 4 0x564b50a595c445656b29) (k 6 15 0x1664860e9f9445dd3fb6afa4ea944e95b8516a306a6addf626aa09d4995356655996a58af6d93551459a94b528abada53f9588d554a19662bc6d23626b59492f2964e296430d))))
(br 138
(br 125 (br 153 (k 6 11 0x13b4c8f20beb327d3b2be9264b1463421156ea6491220cab2ccb1b18cb8d623a7c2757adc51d49baac327161524f335) (k 6 15 0x505629e8aeada56c65795ec79224994fe0b2717d6493b4fd375f60a14b3b5153fa6c84a485996e5724c7f9ba8ea782b8ff3789c748293aa0911475493c839ced470b1a7c4e3335)) (br 153 (k 5 8 0xc52b69b83da658a4fd375ba6ab309d93a7e5baac56cb48c31362a6adb) (k 7 15 0x2f62988645906b1cdd0f2c614a9b3151959cbd3516992864b165e3fa6b5319657ac61cc93b2cb7a9935414a52d492a329ab6d673b15a5796e649621665395f4d13a57d153d16649adc64932a2b14a6a7b192a6b88c94e8b39ed465e29aa7cdd455246dd053d8e88e96264cdd3b9089d2d44a98a4e90258c649de24506a69ed266b13)))
(br 144 (br 98 (k 7 14 0x53569294295454951d95aa69dacc59a0c1ea269595e2be5f3314b26e26931512bd66b48992cc9f2be9a52821acc8354c25d535995e936ac6b29b339fbec8394b0b10a0f28ea354e1d5224c848acd3e4d51d548c92a49952962db) (br 130 (br 109 (k 4 8 0x4de767da66548a952accaf) (br 101 (k 4 8 0x7dacd4d45aa33b52d07) (k 6 15 0x5ad2f16aab4dc9fa4e0862bcfd5f49d669b92f4a54f4df064194f525379989faced6fb09fa66b32c4c77dd4d4b04315d66358fe5bd3f27c7fa9a673b))) (k 7 15 0x1892c49fca4795646343d155122caf24c8da1948d549922a257acc59c1c999673f5a8b7324af2d52b1d1929a96614744d35353254b2515559a4a64836a8b4d1895a553653254a2d254932a54289fc74a53256b0d))) (br 135 (k 6 11 0x12586a6a26b0d326a2132b32958a9d042cbd2782a6a264c986848aa2b32958a13264c35353153b4528a2d2a8cbd2949e0a4ad3549d2986aa45292e4cc97a7b2b44c9f29566b5) (br 147 (k 7 13 0x36a3a52a4c6314b432249fab72b20a2d53d2c656b34ec8885753755a56b38eccc2a55928a9920a97ca5664a4da192c0ad4a95451241571595355282a60a9ea5eb36163a1536d2b53d2751d8cbecc1aa64494b0b) (k 8 15 0x9ec4d2999c1485a6e5053d95c3436e3a9e93d4961a4753b82859c7458c953d07d2548d89a3b0599d7450c97ace56a9a76287294ae1617521e1a85ca52b7d92b23afb12695c4c82a7a8987927a89aa6eab39992955499c953d125999970544ed2b50b332cdb42e3a4760a4ad374161a9a8448f28ccacc954cdb9285994a4ad4f36e7ea6c74152b32944e9534d4fe3ac511a9e93f8ea5e4296b0541d0b0ab828ab8ea56859b664c9667510b52a65232c65d445336e3a29c6b41e56a985493a4d56b1320b2916a52c752b42cab36e674b23a94a325889aa7a2353d8ed0c88a87256d8218ae35a8f1d23a29e39b6d8b190b33599643c3656a982cdb665c65539d91120a9aa764ea7b194adf60af544912d6270513f82ca42925ac45358994f29f1394b15074ac1f6911546d4c89234a52648fb2cd525ac746dc966745))))))
(br 137
(br 78
(br 138 (k 8 13 0x525192329e852a7aa2df4ad9d95147d494f52dcab248cabe27649c65321454dcbd19648c525c7f52d34a4a7229ac915e9918b39a299d5e5691337d534452be5a9747548896abe9b1fc64b152752d0420632d49621e457ac692528a6904b8a5e4669a2b4b12bd0b4510d5b55aba954a564840855a08795894adca1d3b5345347958e967335038d25023a8b25283f98f5131532448998925ab145152f56cd5931d) (br 142 (k 7 10 0x4ee9abba0f512775d16a2d60e448b559897a523f98ec5a68992a4972054b2d04c9532d6856659d8f61571252958a29dc0e9a6356152d3583d142649f123856849a96b77599122e296ddc96e154a265b9224a8b25594a69b33) (br 134 (k 6 10 0xb5314a916a5495e538c91d48db4a5c8891a94945214c54c952b316a48a24a8a5a65475446725653250497549399a96964a944be8aa88c5514a08ca468a24ba94d2cd6734d) (br 98 (br 154 (k 5 15 0x1bd02b318c7322c9336c5d3248d244a508d4ba0e3248152a1c43d2e2048d5994b71) (k 7 15 0x2224c91b6d15264a946493246e045b65220f29be949b89292d459ac83eacc9741d3216a491649988b2a0598895a2d264a24e485265114689764888ce488a6488aa4c952d144ca5a28826652b8d151a2ed742654a1229909f29d2e2fcdac91668d0999ca2296a968b4d)) (k 6 11 0x26ccb64932970faa195f07132b30b129545a087d11b4594894d7d2788828c9b3dd6cad92646acc59c1c64a944b8f224e0e52a1c94cf66ab5)))))
(br 134
(br 138 (br 154 (k 5 11 0x2d4a56554d102791a41652d6a69ee054d515415694ac9) (k 6 15 0x691855a9b204992dcc52d593450b55f489c094b3d4e44e66e1225aa6c5296ab7192c597842a959596d04192ad244891f48509162abe3f96e57a965f4d)) (br 144 (k 5 9 0xa519e9ba571d14550e3b4d1693248d22c42abd2d6288d3256b29) (br 150 (k 7 13 0x16d60473192639325b9527d1a46498a5788731c20a8c408beaf5a8db5b16a469521115a952429f5451a52f69139569924c86928aad264a96291a1554517c49946469f4af5ab3c94a7224ca7234ad315321f4c5235524d5394a4a95aacc166556044091a649f56a34834c150a891929c869265393686b5714458534da425f32994d50a33a4c96988c1422ede4fa5d52a5) (k 8 14 0x4151f4a494c9d4d0a533c4154b3d93d445495193d748faeaa8867ad3294d4a526b5193ad44beb25a95264a7a82a6a8f95113210b05235525aacc4c9515496acf93d1495a6e9e9414dd594f529b491dae84c88d549225acbc5b9525ad053d0b35365f3716aa0a7b1da2867a7b1d4dea30305da08ca1661c929a08b340932c5488fa46865234514af27e82516d246aa54a504234191658b290655054a5691aa9368a0a9ac54d47d26a8d444f20fa2be8b112235913e5b828cb357ee5021d4369f623290cf2cf0b351451e48956529ba94462aa28d22257a956b39))))
(br 99
(br 90 (k 6 12 0x2547d2d94c7716e6b10e5b91d529121d5058aa6c26d4a67c2c359368ac0c8abec529128ab2c0ce9b498e624d4ab3) (br 98 (br 89 (k 5 10 0x2642653637b3cb1136930474d9a42153245962308da4b9cc3a867155329112254926a5) (br 65 (k 4 10 0x10e9b2650325c8b0e648adc9f2a4bf) (br 73 (k 4 6 0x4baa4b12dc589364f9acbf) (k 6 15 0x4854b536cd830cc6792e8a83cb3d024c93e1b4614844b8faa9528a55f96e9b08127c992dcbf4d98c5299f0b40c4d92e5b93e589ac1b4915290b5897e73)))) (k 7 12 0x13258a5c2152b4db3cb310aa50a5a8a8a1e65a908a54ac741d4aa4f51d2829a9554a2b475488a54b527464da2951d3e8c90ada0a9aa54d50a26c4d922b727ca513267a8c932fcb14ac5499a4e14b3349ea221e4baa6ba4d42aaa33349e8a166a925c992924ca5242952ad2545bc9f549710fe49aa4592650aa596849d515e6a6b3a642c4924cd2445aeaa8c662b05)))
(br 148
(br 130
(k 7 14 0x93a64892b4c515e4b53d2bd620fa4595e855698a49145588c45b46996a7a3e86dab25ba155a4491a62da46115e1fcb13e8b32dd5a2ba496551d6291a41ccf2bccaa921e2368a9104f9f5852b4c2578afb49222bd3343c5b439174fa2a93526d535268a8ecb4921672d43c67a0f452d2489fce6b5)
(br 90
(br 158 (k 3 4 0x4b5455651d) (br 142 (k 4 6 0x11b2d4842e91acf12665c1cb3) (br 150 (k 6 15 0x812345d15244ce41cd466596657936550922c2b6abb656d5355d50254e2224c9b5889ca051ae88ab8f681206731972a7d1655a4fa214ad95fccb0ab4c448399659ab41cad37540851b3d925891b45) (k 6 11 0x24c9b324b15b49cd74204c949936ad23412375485390b157aeb5d634fa515a1616da33d072cd5a1cd1b35))))
(br 142
(k 3 6 0x12d048c0e8a90a5ac5)
(br 158 (k 2 2 0x1b485) (br 154 (k 4 9 0x34992a914d7256d574922364254922c5) (br 98 (br 166 (k 5 10 0x5a4492448b4e4a94841a52254dd4325214295a46932548a9349214e7532d) (br 150 (br 84 (k 3 6 0x444c91a5456b42d) (br 144 (k 2 3 0x1651148d) (k 6 15 0x85064a14b8d957d2caad2368a14e851c57d2b48d3497db6da439a9e3d0fa588c45684d8e63eadb65429253909b1f5621835c733455b43143d0a55))) (k 6 13 0x81b489253c6948ab57d15ad8b3aabd742055a388ea3245b491b2a9ead0b4acd750a6d0ca4c8fa5a6fa3ace41a4c956abaa948420e8b0c5228d))) (k 4 6 0x1926d20465162328af105023491a85)))))))
(br 64
(br 142 (k 6 13 0x2d60e44966528db2d25a248db5d20f5115b03244b08ba6293234b124485a95eaba5b375be9264c544896a524690da30b262b45) (br 138 (k 7 14 0x16a4295aa515a529a482a6a9114a6d20a54e6a7d15a5a8fa48a6b5d25e9adb4ca94ab6df44dd1982992272c4992bc967539adbc2154a5a92a244a51a55a0d3353ed8418a7da3f4f15e9f26b392d55abe935ae869165190b558e6b39264fb45) (br 130 (k 5 11 0x15ead464491649942d1493a66a2ad45a838a22b544af2348b24c8b1254ad2a699429614dcf32d) (k 7 15 0x2725693943ea6a8939566bab54dc324578de41a9e32a455a2826dae91a3e846c454105296683ce4fa46cd42366aa0de56926b59324595ad1415a9cac58a4694a32519264ad2950a2b4f22824e66b6d6a5951122ca953726aada9288d156b2d))))
(br 57
(br 169 (k 6 13 0x46adaaecd54d4f42652e25ccf2cd6a2d48552cb44c92229a9eb0f3b4b527528fa4a96a25b393266b151358aa8a8b945938429a45912a792faafa22892665b05) (br 176 (k 5 9 0x12d0aed166aa0a7a8ead49a8a58e96b152a293ab21a579165592668b05) (br 183 (k 6 9 0x26aaecb448c753914a8ec547da0659ad41fe2a2249996c14429221b53d4762a2460a22ac9564594e56b45) (br 190 (k 6 10 0x12b15234505354762a96a72c51263fa06b522a5a89996c1462a7223a4cb1495488991f539132a58a9152460a32559165754e56b45) (br 197 (k 6 13 0x10518a52992a0c5499c748aa3a9148481966b529a2691a9e94125c554165a4154a30a4248a3a415653254d5051d8a96b45) (br 204 (k 5 8 0x454b54e488cb48a92290c7459cf42660a5c5415655d629418aa3b45) (br 211 (k 6 10 0xa6c5488cb51d14d4f62a93a5b0512681ad425ac536a721ad731550a23ac5255221f51d4f62a214614b49182849d9eb4a2ac9564594e56b45) (k 7 15 0x314912e8da3ec55391114d55d1558b2d4f51d1414d4558a91196a3aa5126818feb507d6351d4f62a9396a1e4592249996c144b49936a721ad8d1bd595cc555750a0cec5255221f53d4762a162248b254532851852d2460a0fb67ad28ab2559164baa7b395ad143165a9ea3a4691d5292d5a89ec54b549d2d8281bc552347d4293936a3a48b148ec542650a968c248c149cad68bb5))))))))
(br 50 (br 169 (k 5 7 0x28d05152a52d482a4441ccf629493262a829995265b45) (br 176 (k 5 7 0x4b4ad15a96ad4bc90a4a96aa2c5452aa2a5a4e48a8b05) (br 183 (k 6 12 0x22c528fa48a8d0315edb0ad5d511a49328a8c532c58caf82ac6f231515414cb2c6322144bd5a8ec55923256a4567345) (br 190 (k 5 7 0xa522a914e5212d4489929c9398aa42325391656b45) (br 197 (k 6 14 0x29aa88fa15f053147d2b4b1aec54a92d52114957e2aa5a431d0b14455e2b54b2d057a15212458a19f995e5195260a2a4914863a29a8eb25195262a3256b45) (k 8 15 0x911115292215f05314b5bcaa42b5522b4c52c4b52492d4caea88d248e91a4aa2a82905245155b996485631914a9096a1f68fab44cc754d8ab244896a5054d8ace45899e518a18fb052b449916c5578a35a88a985514e4223054e65a8eaa5212d54a0a3528be41512b733cbf2d5233729a5a91a31b152a60a2b505969332d5218e8911f6414c52d573bcaa4548b124932baa234915a46a9a8e897a76a0a92ad1331d5362ac90af2458a8e92a8296d61d518ac64368fa5691a5ace68ba725a4863a2b54a48888cb55d15242923052d6ae943a58b2c6a3f1d2828ea5e9cc568b99)))))) (k 6 11 0xa54b43e87f0a46d245731668f992969554a272fb62c7d2731f56c5453521459522948d4d51d488b324ccf3e867acc9357b142bc599f4a58aa8a548c5152429124ca94679f65a2bcb333e4f05))))))))
(br 142
(br 138
(br 100 (k 6 12 0xad31c57cdd1f25e8ba43030a521d463994581cec58caf5d54d2ddf69dad7330af7d9034dcac1c54a1369d4dca5568a55f95edb13a5a95acb) (br 164 (k 6 14 0x17b1895860a9ed8d839bae658e4e4dc5ad154d9dbec60e6eb993747d0751676db0c5274f24856a96cac83a2e96a7e9592db0955a298f03) (br 68 (k 6 14 0x255051d46d1f4938fe9d155c0aa2909111c45d3092726cc72ccaf4e94d0650f4ba9d488da31c913a85ba94913e8612460a0ab7da5681902b7206c74a8710e251414810ea4092493c456b89) (br 196 (k 4 6 0x65ccc546ce90bec4e98b0313dbe8a32b) (br 52 (k 4 5 0x2449516e59a0a23d8a79) (k 7 15 0xc74cca32cccb17e5998a7918a3d0a331e4e3f98a9d12b939366d24e4da4249c97b1457d453a1fca51f4c52b52214d55cad3b28c6289d4d882258be398994890efb16e62b6c506c3033cde440d6a5b98a2dcbf27448b14cb4c84d8e643a67524916a3ea0a629221f695c9c7f26d0516681b153259))))))
(br 144
(br 90 (k 7 14 0x16f292942251a288ea2acbb9d10b2cd2b4ed339f85da8844a92a54a47557e24224a93a94a19659b1d372ac9f853295641f6b2549e4c92edd426b3f112548bb512bf1210e3e87152aa559224c9ba88431c3e923295e6ea3525a45d2b40d9e1875292e67bed1740eee32e0f61) (br 98 (k 6 11 0x585895354912425683a2c6759a169fa644c9b94a6aa36e0a255922644cb42a53265aa9152ac8a22948d649845995e4ad0b49d3f868b32fca963a6e79) (br 74 (k 4 7 0x206859f6a91b49116e4797e63a6705) (br 130 (k 6 11 0x2cccf10748afccb10ea929ab090b32d32d4865a6561ccaf2a49122dc3931c593087120f4d264a6e2552a5) (k 8 15 0x122650aa369d4c3aa29fd1481a666c57532464aa6e63240feeaa923446897120c954dd545a38a6933470965a2dc7125a6491aa94b896a2439164c9188893245868ea918e2eac24ce2416556648ab54a6f7325c7a194750d45d0d296aaa28ab271192992a8a952454946458fe4ba6446992be94d86a6f8907f42c9b4cdd44c95271174da2aa3d43591041024194c8992c912d08b0a6b89524d2650e2ccaf2c487254a3522a5)))))
(br 150
(br 82
(k 7 15 0xad534534974e96ac929240a0a8906da395a8290b49c71314325b8bca924ba74b71287a3245f9469d6c5492a83fddd07534c5a8a642571f33c7f558b31d8ae9b87f4e98e5d4a7a646393a9ba8b4d28311a389933c9dd1cc9524aa1f6a34bc9536d2e26455a9263a6ea2d360aa9)
(br 87
(k 5 11 0x2a4794d4206a6b268a9a8ca9d2546d9670528a99b141f659a06922c9123ed0b94992b5)
(br 77
(k 6 11 0x2ce8aa6a746791b350ad6397e5ba546d92a31c7f3c93ac51638fa869fa5e9da4e658cf85c1442d2b40c5f2dd3b9f8fb4ad66b5)
(br 57
(k 4 8 0x439929d31433cb33c8b24488794992b5)
(br 52
(k 3 5 0x308da43ab4c5)
(br 47 (k 5 8 0x5a9ac5d1e5051569536c6d90b49906536662fcad33cc72d60687) (br 42 (k 5 9 0x2b495414c528ca493e64ad44c98e4e902b32dc15acb22cdb40e7e2d4c532e0e22ca332d9e87) (br 37 (k 6 13 0x28a4517e5b99440d2742cfb1eccb4390349d0b5193f9797eb50b3568cf4fd0742d6b0516a5490ec5) (br 32 (k 6 12 0x8fa1632c5d2d6c76726eb18cc408b5b183a2d492c5e4c6398a5a8a3c9d3c8b18a648c95acec679672726a4aa0a6287925ca93256a87) (br 27 (k 6 12 0x274c7324c509328d9e9f92b32e0eb520ab32dc20a369130b49d034ee7e2fcc93169a0ce95ad4c932cc58386498b2931d9e87) (br 22 (k 4 4 0x12a9d314648b3b0a22b5) (br 17 (k 6 14 0xb5274c912f25d6a6292a585495e60b630a34159e9f8c54160fb313b67e7c85a067d9664ee0f8b20a4bb5ec1aae42d039dddc5a98a5bd3c59c9c2fcca4aa0a2a47922449ca4c95a98a87) (k 6 15 0x3ed2e44a6e8fddd4d4fd0719e83df48b2dc9a92a628549c4573256a82cec3248d184a99a8bf3292a1e60a3ed0313e81a5665c1c65926cf25665a773f5a98a8727e418cf65a567d96727)))))))))))))
(br 90
(br 131 (k 4 9 0x46a8662aeb032530b32d511298199745) (k 8 15 0x2eafb45c439470315e819032049fbaacc59d4481929524a959d14bb842e7aa0a0777549922ee81aa5493268a2ef592a4c9a8a9499a767da165cd294dca2aa2debedaf50d3b14a48b2c5fcac4ccfbbaa8ba159c9c32e6647e9647e7632cbf4ed739791f58d474ee4e21a9ba8a5f94b2fca55163e97acd33958baaacaec345055fbaca4a1a82afd16062a4910eb110d464ab424652ac95264dd488a52c49671e4c9ba9448687b63adf812221aaea89294999124354b5185cfc59a7e3d852eeaa8ac69fc9d2f2a249e7f171299fced2b6593f859f64fcaf0872955285dd49fd1606cf))
(br 162
(br 84 (k 6 11 0x4ed2b12f28ef6a793f2cca5316ca4f61b0315e3e97752a7ea6895c7c2bd66fb238fb5569e4ed55245962a2fb2954d4ad3f4fccca1a56998712cdf727) (br 54 (k 6 9 0xdb4ac4d8fe275293251a14f5f99263a7633030fe275292fcc9468959f69d2cd058cccc1329d598a5c292b9f99f27) (br 48 (k 5 9 0x1051f5191244692a2b632828568eb19236f26915a248e34910556ca40c546d65292c8922b5929d) (br 42 (k 6 11 0x324265493254a3e864c0ec42ca52208e231132a4a32295935127e6597e83924389334ac5999efb15acb4c88d41495348922b48d275059488d5557d4169215a57a5c7b20ab333d076163291) (br 36 (k 4 7 0x10325c828c54ba447b1234d41c56a0acf) (br 30 (k 5 9 0x388c44cd44264db62a0a24a4cd65995254a4a91917e51a653a91) (k 7 15 0x294315a55f46523532d4899bca928c87d2345964e04206320caaca9532a49935125e839432b5b69592918a4d96e8ca2c97a4a9dd4452a1a56cfcaf18a5695e3d98e2fd2f28d6652a760618a95a073f2bc59a749293215f5934a9666276a1acc52b2d2b4fccf93a444688d8c89d1f44151a4a9a40fead314d21c88d40c9dacc65221a5595849d4469229a9d13a8d416522359231)))))))
(br 84 (br 168 (k 6 11 0x28c95c349d05f32cbf85a5e95b1c166ab31d4a4695a31caf4ea1b030fb4ad66678c79fc9c31d61528a52bd6614ab3415125869a31cad3149d2be7f33) (br 147 (k 3 4 0x146b3224cf) (k 5 15 0x20afb18b4d13a57acc47ca329cbf20e161571fa1a6e9da6659996316562be0f3f))) (br 168 (k 8 15 0x2446596e6da8c85a776f55c50e1659a56c709d85a570d17b31ebac68b31328c912911fcc74e859a8c62a1a911e81a8af244752669a9d224924bc9dddd0733d3f2a8c711a32aaa8c9129130c0c2955663ac223ea5415121128ca74c708d4cd845f53aaf5984ee2cc95869a1651f216c79fccc5589123282b1d614356627495a16c79f99f2709d859b63150d0c51d52521d223f94663a760624a8295eb3224c5992b0d353f9985850d1a912912bc859473f33e4e79) (k 6 11 0x23e9ac2d3b4dd2b1568cc1c4955e2af3f23257c1d7e6297763879314c728d67030a1c2d2b234c511aa198b039f8c5a6881a44af59ccc4953555a32519434ed0b28e7f27))))))))
(br 147
(br 133
(k 8 13 0x3032d48482a2c754ec24593485262450615695a0f0653c82ab6bf32ea65f09d12655cb53d5aac2628c2ce5692d2c91a64a4852d2d49eaa60a1533d2b254aca4cd452d2d664aca32557a3a569ec842ad83144a8d7d17266b29ace61aa50fa2a95e5289125a8fa964a15e64ad485274910b5aca2264a961a4b5612042a65b5316a46ca4578a54952d4f57f0d82a2411ec72c4af51953a78af2ad06b988f2ac6b125c1a829b2463e2a443ad49165896a1b5320e56cf)
(br 125 (k 8 14 0xa2a529fdb424e7f3520a9ad753d252b2992aca8e2e69320d632f840ad49d2349932512127054d52912f5160a17eb548539949394a5a19aa4425f052b72949932af599655c5392b6a3d6424c7f909525aa7a2665b0527296cd54b0d2c6519350fa56c1495cb5662b52d52896c149d44c7c4698a4a93a56a7a96c644354564aca4884ee54a5292c6b5aaea4545a0945145aed04a0a8b6523347828a0aae99d1455d6b1dc9f519563991f56d67379d84f66ea2a1ac962429481b0a6ea2d266b15) (br 101 (br 72 (k 5 9 0xa5594ad2355d0b333ca55acd428e349335952a6a2ce530d26b15) (br 77 (k 6 10 0x43495ad40d8a320c5e50d4b4ec8626b2b8f84293b6d55d4149a9492a7a156a582a2456a1acf2c658e7715) (br 62 (k 5 7 0x1331533c8921a408814ee5a4b4b54860a568992262aa5) (br 57 (k 5 9 0x1565ac548d4fccf085469254ea7a968b1635214f52d8aa0a4ae1aa5) (k 7 15 0x589565696a28c54568935ab3c5aa2a4ea241929c9129d928da9e9254ee5a1524c9b52d4f60a1324bcb1388b32aa758d4b53d8a95a1926555c97a0b4317f2b86a9449a66418459023a8ce558eeb30ef3315245a0c4b50d54886aa48b1c8e2935297c565415e4993254a296423c856a950d8a888c355269))))) (br 149 (k 7 15 0x58a3c999ac2962a868c6bf13202b47a66bf2ac7327c42a724e952b128f215283ca2a5acd541294bf48522b313a4aa2a568bf4f52159a0c0a958a42b3529355052243a2c454a5141b9cfce61accf3190d1f5064fe864d4a0a6b4b2944c9524ea2a2a54a5aafc8acf43c9154e952b114a58c85669b) (k 6 11 0x2b4ce2a8f2b1c148fcd42b60b2526b152a69b98e4e84327a9d558ab9d856d445699cb6a5129ad86bb9a6eaf)))))
(br 87
(br 162
(br 131 (k 5 11 0x10513a4c94aa309548445ac4a562aa2a1953032aca1952599572b) (k 7 15 0x115222c51672b26a415368c952db0b112996a72548a52553b1113a67c5c968fb216293d2dc5bcb5215a92d2d4a53155a2b4992555112164af2a4a72c504eac4c9a6acaa0c64b78a9654e464933595345bd0497a7e5664b1186c0c41559534c92d4c525b35908a6a6b0d95a663153541652275354f4b54144ccb43166697a0b29888c51929ccd5214ae2a1265fab24aa42c52671528667c1632fb))
(br 172 (k 6 11 0x2742967290c9492ab495a2e9086794b0b485172b64ab54f490a7e97a564ad375452f486070d055d350d9090d4452545d6b05) (br 177 (k 6 9 0x11522b3350c418e72b097c36565462a8cc0c52d3994a330b41c4f65299a3282a0e8b881a7481a56ab10328cb556cde2b3b) (br 182 (k 6 11 0x4851913994a222ac6990a330b12990a228ccbc42cdba18c699cac90a2262a9a8a94d5051186a7b0324a81c1c7da2e4b51919258c548aa7ab7cd53a45d21b089ea0b0b465219484094ab5415573b) (br 187 (k 6 12 0x23290cd54d24329052ccd83bd8cf3190d9fc2cdb24337115436224668285c0c82a52a5a4281c1c18b21455f645d7350c638590b4560e31457e6e55c56073b) (br 192 (k 6 14 0x5cd3f052c365e9fa32a3c0d4329a9aa8e97cccdb05ac460699a86a3a6a6dcac99a7e90a330b2170722e24b0336cfb9b95a2b6c24550742d194953a14ab5415573b) (br 197 (k 6 9 0x12b22b335cc92a428c8a946623032429fa670b207070ad41d19969078292d57521928c58b86296e8ccdc6494a9d16a52aae2b3b) (br 202 (k 6 11 0x1835cd3f15262a329fc0c81a7f4336c48606b8aae6dcac92aa243642496070b217071b613559947154a5197da0e27290a8d7385915316073b) (k 7 15 0x23d614362aad0da56a5486a52c5306b9a7e81903a59034fe8618a90a324d55f8abee664cc7340e566d8c54161642e0e20e8bad422e6a59b1483a328bc14274ad4163262abe9ac56767d115434ea15ab2c550d21b294092545c86c8515829329124a2deb08fa8f4de424d4c526ab78a8a1a7f0d4449fc544457162a8654c0cdb106459566dcac2cb0d4f6430b41e9ea5)))))))))
(br 157
(br 72
(k 7 12 0x4e91a4c88d23e9ac505f8d27323c812758b3526aa0ad450502a682aab5331508b908408db55c7e7e97a2e8790f85c148a8c5121aca9254c1434c951a28a4fd4523e4245c148f9f6628ff154969a2655a454c522462a653aa5)
(br 67
(k 6 10 0x8123cab1b66311267d0c1f7155691a8295242cfb5aa8c5a8ad324b58ac0c8a8852757e8288b26d0b628855683aa24c926d6a42c7b40cdb3149d5489693a54ad4bf2b556a5)
(br 62
(k 6 11 0x8526ab511e2d4e64093ac508b9094d5767e42e5b0503fab4952ac9d589022b53232e0b1522a05d5848590c142e95a42c55162ac819f864a6a82c3c4c9932116e62a6b15969153153aa5)
(br 57 (br 82 (k 7 15 0x1251757d4b53d0fe9eada4e4649565b1525a9ea4a9c8525625fa6c648fec58a9b42e91aac89ec552d44932455928508d9f8c95e53996ad41033fc551743d0b29cb56482ba8cdb2fc6d9ca924548ab6d124c98a9d) (k 6 10 0x2c4ab1455b53540925214a764a7443d1581859b6e3e454992c49f7da160f6b34eb144b67e44966325418aad447df687a2e65a1705)) (br 52 (k 6 12 0xad484325292650522aa2ac55a4690b62a3c628da56828c7fcaa8aad2562a8111a4a952ab26a64a0a4b447956409862a18a9fc54b49932d204da25a45a3caca050a2ccb131552a5) (br 47 (k 6 10 0x8f11ec51f6659b68598c2662a4696a9289d2d5f6214a96dacc23c9d6296a3262b0311264847a6c7b2ac8b818478ee4bb2cdb998c513b39524992a566a5) (br 42 (br 82 (k 6 11 0x2b52d1525a8da46887a42a92a6b0a6aa3ce65a56a3c96a6e4695a65139224c9929358a87b62a744956a224994e8da2c29ace65a81) (k 6 15 0x2d41324f9e4a91855a368ad3aa0a4291a2c49f5aa3c193152d562193152d4ea3d91a9d09d6292a46a0a81)) (br 82 (k 7 15 0x4b4a92d4414c5456a2a690551cba3695a3ed4525c4cc14ad968629b4852a5168f22a909522a4652d6a2b192596cdc3a8fe36896ce5492256a27e45c1482cb552ab12d3689aa4a8d4b56a42a049682c4db393264a1929b282714d62a2cc8b1ed8a9d) (k 7 15 0xc92c4b54144547b64a742762aa5a5a90cdc82aac568da4291a2c56a828adb08990c8ad2d6524b46d41482c5502235562d464b142c46f1ecaba6a6b154edb4879f623c42a728111a64a758a4fd394852d928812c4952ac3eccb64a762a32465ac56a4fd2d82d142049d62a7a13a5ace52192a0b59)))))))))
(br 125 (k 6 9 0x2a58a56a5b1f25a8fc144d67e4fd4736e562c2a916e62a869996c345b8c52dd3f99886b25399aa571521aa6afa9691f8294d4b66b21) (br 129 (k 6 13 0x10f2f2fd479594196c350712d6284ecbd3f86c4418ac92645b98b3997a6715139b2ab24e69b212a24e52162a7a5ac5ca8858a146145491564d243543314ad64a7325) (br 109 (br 131 (k 3 5 0x22ec5414a4c5525) (k 6 15 0x53d5b52c29b539a96196a4a9ca971f50c96a9aa1cfc9ca96a18e7370a1c163e8aa4b332ce54d3350e3f2f25e1ccb34cd438fcac49459c151a214a3275363f84eacc9b1fc9325d8a4155317)) (k 7 12 0x92a5a82d0d2f12f4d54fa1c3c92c1c45eb6b589d4b6962733550c82a34879058b93aa96593511782aa48297eb355ccc12aab4f66626a54b2ca632ce64ccf62b4c92dcc54191650c8345d3620ebf152b1485672b)))))))))))
  · exact (br 88
(br 97 (k 5 9 0x1133fd0712e4091a1acdb0308d40c5c2f97e8a92247a2c3fcb2968d28ca542997ea9) (k 8 15 0x861996e8123c26c6523d2d31d8cff102d395dcc876beade47845e725364296ca4514925ba228122246a3cff4dc4c4a83ca430b45836a6d3e734cc4688d3285a1da6e11a490acb74091e4b5391e4a94849103898d4e1b4b74d8a756d7e81137515291051914d4e570fa8f4587d2049486d2447d40a2c8f358b51e46d046924969c4530d653a14da139a29b62a3ca2ce703102be94539890c1ca72fe52479fe24e9f2a494a6e7fc849ba4f17898a94851724254a2e4fc2e66092b396e65116859cc4da2e16a0424a3c42cc6478377d20e42e7e4ba632928a8a92f6181a4c4592624c5ba6e6e4dede24a96cfd5b116cf5365212a932a5fefb))
(br 84
(br 130 (k 6 11 0x7faed3b26c86a228cac624c9f2964e2b63a9dbec45a76a5b0c4e92f52d3186a520db8d55e5a3464fc3517938b5cd53b3ed1799c4c24f7d4ea4226a8caeb5d52521948939a5872561b0b) (br 82 (k 7 13 0x7d2425f9968a479feaadb40825f9968a40d1e7fd348ba76439134be9a9d0878889ae454389a4e2cb61324b899235536432d2a28b9911e6722547981864e8c9f9387517e8733e5a326430d12d04321b084e9c712ce871069ab33c0da68872544acb6231d) (br 100 (k 7 12 0x7d916476665156933e4e40d494344f968499174549d3314da28daaba672d20c4c2da6636a5e791865d8cf475f68705b9f8da1b50d3da0ebf2ba3fe9a2694f1369f33e5a1e46521447d363a5d43525e9fa56619fe5dd361b21) (br 58 (k 6 14 0x3c97e3da2c832849725426f3540c6528232c34ff8994d43486c76423c92a9304b90b0d89a424352a3c902cf03d92e8311c98a0e67a6e269f1027f8ae87) (br 136 (k 5 12 0x14e25267a075a25b2929eea27440c5d0dc888a12c4c14df65d986871174990e67a5427586bf) (k 8 15 0x5f444d19a2aa244cbfae96d655515153a0cf8ca1cfb3509cd16bab68fb650a16e519a29fe9b8fb2108757c44d2f21e8a3eb3d279acb450afa5f90e3c8cf9684ae8a98cb53fa0a430d10e534ff4d6264b5459797e124b69223ece44d6265fa5f4528a3ec849c92290c344ce6abe80a893355f541a2cb5022730d21689a672d226a5a5f452fc96a1a3cc844219e33e6a22d267fc4c3da1cbf14596c845a1454b5338997e1f49190cd496a1a98d949797f7d1265f90e67d34722bb132fd2117590cb48b29086a54794997e4393e25c9327c874088727c56a048b1d))))))
(br 100
(br 79 (br 67 (k 4 7 0xe60e66d2750645976fb) (k 7 15 0x4d8e2b52841edf65da745368a7fa1a267354ecff11b2d3681f4d61f4a646a4c9b5a827a4e9bcd4815bc96ca5674acff45d0a07b41d155a4d69311c4ee2a52a1afb4ec4c7d926859763ed0b22c29a4e268393620836a4a40a84d721)) (br 69 (k 7 12 0xd66d12e6788690f4d36a3492a94263132fe065ee2e25c8d4c42d1f6425351717f035a49090f5d36a143e91e26c7d4694a7908d908f3511365da16514a5818a590836c0d0b2d2263ee568b85fab2534634ee27458194d675254dd1d23c5d5254de067da270d908b715) (br 129 (br 54 (k 6 10 0x8121442d7e455117da0e52ca2dac90bed150ea7b89a4c27497c562614e4694a4f1ae425f8f2830d6c3) (br 44 (k 4 6 0x4d92e850ae8d2745a88d25d0a4e94281) (k 7 15 0x13a4190a6b0cc26cc35aa6679266bf012e9b248ae3e9e51a25d0b210f28a8aa2b48d25d0a5089741d154e8932148d25d6a810436425aa6cc33ecf297833898275366330d7e270814dd0a3c8814362a4e89326d6a311365fa4222a9d1268525c90a6ca1408ec25a9d99a2a2056a49529586424501ac65428aa3ed075aa4c49a9c9d285024f))) (k 6 13 0x1e46d0da4692e47a1461a16979f6b52848584be9a7fa26859b64233e4e4ae2a286fb2430b9f8bb0bf96a430b31c3490a2a20f134ad0b5aa1b17))))
(br 80
(k 8 14 0xa52342b5062353f4d89b859055d92712995a971361c3427521455864188ab0e1a4850d89a164348d2ed37171029d8760da7da5e4f1e4f606d1e49d4458681358a544c791ad061e46b4dc0c0e67f94c39c343b0534664242a0df60f6408e66b10288a0a334d89b1ad769f2565343d20a9d43586859f65d91a951864394a4a50d1078990e8d414868ca47a9522434889022ad14132462a0bf21c5946d150a10da6841986911b6528d414468da2270d3ca96428b)
(br 60
(br 64 (br 156 (k 7 15 0x8bc348a92e8394a439152d55d2069d4b6c247ade22f132272786cd53726b652c2b7a6e8aa5a86d0434ab644e0619f1349d0386881c1d174354f92a5b2916626cb33ee1a11649c2cb33ec59c4f0e41d3344f3a44d3397841654554863305) (br 66 (k 5 7 0x454a8a5b332d2475359692421e3a4761a1cc5391f1d46c848690e4a91e4695ab5) (br 86 (k 5 7 0x40c9d1662952986cb4c8a9e86c546191a5390e859f6b5) (br 186 (k 4 8 0x22e81a74ae96a4ea0a9494a6d20b0d) (k 8 15 0x1155455d11b2d14a8ac34b516a9d266525058aa5a4153590883c75055a88396686a071d29505b4a324550d274b5ac8d4a88fb82a829a899b3281a44b58e9512d452a1b21456b22bab4a75214552d8c8b555d3394c949496a4e89d1b4b54b5214a64a244b51b49d5a432d246bb12428a93a48aca8691d565055a8b54549d4b50d4a45ac764b9d26a828691565a2076941e3a565354143ed2659986b56345aa0b5121b214b64a49))))) (k 7 14 0x5aa34692428b92a81859a3459a94751a435d061a5726a3aa9a82849206598e31d16636c164244d2716682c861a15a8eacd0d5aca41a4511368d295664a4a5476064aa740f6539364ba34690ae752428ab0ca55992aff19482a3a3a90e8f))
(br 56
(k 8 14 0xbf4148692b2b66a26b452fcda8290596a428105345ccf21cbf46835a5e4aa7455166b51694e8929090a5aafc4e8ab07408ea5910244d11ac881114d65fa428294520b210bf5988d61ad4311248691e911c90d17e35a744e96a43a05212cce444c59916b4afc87414b50878ea6a82a1b21469854851d434ea51441d6989a5e2cd175fa0a9d15424a3a2a82de07690c68a85189b6ab24746d4d44b9672d2b30d428ab2113121cad234cf25d862fd66b540ca44148d14abf0358c63759892474e8bf2342391b59103436d20cca4969250a2d89aa2a23e7286acc8b09d3590e9f2552269)
(br 52
(br 72 (br 156 (k 6 12 0x11e2b55d2748d40c5c4da869588ac4d437d91349d4361c3449c2bcad0d3ed7e49e5e11e6d695578989e274d6b30d643a7c3291a35935c883d0da29a36b303) (br 138 (k 4 8 0x4fc8992b034ad4f45c43a7d0d) (k 7 15 0x4cc92aeb2740cad26a94ad244c4e862bf16667a2e409166b256f61ac8713a95239034a69e13a6b254874f91114d5e47545d7e8990e8d5243d5046586d1449e565666a27d7b8b8c33ee1a2cd4324c8bccc88a1a9abee7e21a532229de2e0751))) (k 7 15 0x4d50522282a34a505fca43f45c871665d8e70526cde26cbf2b452198619ac6321c7326c8e17e82a6c5913ca746a7430c6e23666414872d887368aa5a5451b48d4ec544682368b518ca522fc8db48bf11c654b4ad236661bc5f99e27a349204f4686637c4c1cd1abf21cda85))
(br 48
(k 8 15 0x2b56aaaa052d26267c75055342fe8a8290d476a3110ff275132fc87ac87221e220d54144447522428fa4e91a5ad650225a92a048a2744562292a454a3a964276b2a0a2222846c3472478ea166a08dab516aad2740e57e8993590aca44c6388a352d0a517e898c68d88aca0e682294088182889a428297e1cb128d1d44b62626ab50a52d3597e90a0a8124ce42768a274ff46a0a4148d474ea515411112368a9d4e42b4850929d254872fe8b3509d564ad9ac550528a2cd075a53b1d088df565a28aa4be3b2d20a96c850319)
(br 44
(br 58 (k 3 4 0xaa0ea1a85) (br 82 (k 5 9 0x1663984a9d484536b2b4a422b34560569456224349d92853c34652045ba767291) (k 7 15 0x9d1944fc546191659824a3b29194ff0c68ec364213a32ce44e8ca350b3a6a1a8ea6a496248508311166178982b85f8691629b591a90a6d0249ec832f93ab35f88b27d0e8d12144c9528a8a92b1118d90a2a89a225fa344388f1d11532c35229689f2a2b4a721287de2c874899c59896a3abf838954b924b74e8949248ead23549455c399aafa27529aca83395a84f96e43c750d2d224a74318ce27a350a81)))
(br 40
(k 8 14 0x2d52d1031d24296c154d09da2aa28ea9b112d22230349c408da47afc8725522117a292451492915d482a9a1928b694e9171228ecfd3340c1245540a93451134bc874092a85a8824a343fd2305536422745525f1d9680d66a14a05058ac645988d21d3e2b51d23a250c446a3a49155024954d102ad124da2450510259840c4d3e8292482865815d427e57694e856acc9f2d220f4510f25416ba810b3515031d5a8828a2a451a36924598c636d36422cd1d40c97d15694865b29)
(br 36
(br 58 (k 6 10 0x2446d10a1f44727c975aa4212f0d115352049ad144b85559c852329082ca48f9a92925e1a4bd0d414ad40a5a5348d4364208e47ad53144505484db39) (br 64 (br 156 (br 130 (k 4 6 0xbf2ccfb44c98cbc4e8aa36a4319) (k 6 15 0x9a935ac9ac554b594a5a0ad678f69596683ad5554652d129ada766b1313a9689d5546d2d50d4b652bf11a868104dac6a366b21)) (k 7 13 0x15156ad5554b51d415110bf44c5fa266d46881a4f131254468abf4bd6a8290d40d1d2269797f4596813d8936a355541643290a2c0d3f2750d20686cb5219493125d078e9212560b6928aaa92523abe82aaa9115ad155d94a0a4a642a8d641a8bf222d0c4e8a516d24d505368889115f92b454291d26705a88446265fd151d969051b4854b64319)) (k 5 8 0x7d19441c7b4590533c3525d3e0827b2147d5997e8d)))
(br 140
(br 70 (k 5 11 0x4bd210bfa29b410502204bfa28bf9490e3289f21dfe911024f8ca9d25409) (k 7 15 0x16ab24ea2a0c87d655599aa0440a5b2928a9693b1d08e8ea2aa05224a93b11081a8859b2a2aa06728aa430506d0529d4b502410194e8b62b55936a420904468a8a84868a82ce52962561aea444550548ab4854b496c750239))
(br 164 (k 5 11 0x16a969b49140cd5115352112f2d503050812355aa684891b452762329) (br 148 (br 12 (k 5 11 0x10d57452819ca452d15417f032264397f5b4bd02b5032ad4b4a3a2acb5028509b215029d) (br 32 (k 6 13 0x1b51aa0856a2223575207112b503454345282a44052aed150511b0d9ca9a2ac844f8ae89e17cea2fc314851b452db352b481c350241ccf6144f6840de8db6da65a8508d40a0a9d) (br 28 (k 6 14 0x3fc8f0278a46516b1d4d432a830d12116a3a2acb50a2450d4d52d568aaa6a9115a6e61ab54b672810815aa5b110572fc75488bf3690e8d27296a4305) (br 64 (k 6 15 0xaa8b55d5f436a351d15a7d06d42a2256906750dabaa223115a650624288a9d10a5688a488cab521b2d081df431234751968a2461a82a5a0b4655ace4a2a1a5a92d234651d409e2d969b50b21) (k 5 11 0x10b13116bf484870ca7505446a422ce1a2d15a4528b1124305))))) (k 7 15 0x10d4dd4520b210bea2a4555b354348da284122643a5e90d156f586da12ba2ac28688b35ac850e1a9342c89a5e8697eb3a0a0ab515a468c45a9545284ae1b2f56d034084368252a6a0a91146a068a11786acaaaa2b11535059b85bc344d50252a234516f372b890a951121d1e91)))))))))))))))
  · exact (br 159
(br 133
(k 7 15 0x10501d63e776396ea78912957e6585fab34517e8ec845aa8b2dc9a4c9ca5a830cf2fcbb44482ce5078316121a82d3ccf4d8c7aef614444e5114dac6c1d3c5d9dca60954dd3f464149f33d0626c9320f16024e1e1b4f62d7e53c7747c9317e83ad8b14859753)
(br 125
(br 161 (k 4 5 0x2b3054bc86a0aa2a4329) (br 177 (k 5 10 0x43aec2ea8ad1d1f3d8366a47564ed69dacc82ab283) (br 185 (k 6 9 0x121414a2aba73274ff15f9a9324e4692a49982c3486b1c485fe3990550716455354e87b63a8a0a59cc1482cd61ab3) (br 201 (k 5 10 0x11947cad242464ad3fca5599052b4674d90e4153e4357e93) (br 225 (k 4 7 0x14b5ac415293ff52244ff3aeccd9ae325) (br 77 (k 3 4 0x4d5291ed3b) (k 6 15 0x49a963daeeb5937acc152f2c456d04828eb35126486963dca53b0ea45a4a9da945d88c95b7b62d26ff)))))))
(br 101 (k 6 12 0x18f514852d23ed18ef5315b8b99f7310d4752d31d276310c11186aab61162ad488772b54ab31626490d556b24b65221c67cbd218e9ff4316290a96cda872b04093a91294ff5982eee7212cce73b) (br 73 (k 0 0 0x0) (br 161 (k 1 1 0x11d) (k 7 15 0x516b6295214d545b9945c5acc4152156567a360d2912d4a56763097dcc9f59bfc5057e45539aca4229a76564bfb19454ed1511d505323a8e6529459dafc8aac439abb7521a57d698ec85672b117ada3f532a6949fe4944cc36574b))))))
(br 89
(br 88
(k 7 14 0x46446c1494cd41e549266a62b48d479199b90a7f98f152424a494892399b66a2458e4dc8cb1e4b390511cd2245444d1a3e89956a448545845a4521bad149087d1b575a287d82aa40d28ca2cda4c4a531cf232cfb4ad3b5487dbfd0b2d)
(br 84
(k 7 13 0x1054847da869892195a6d1323a7d23a9105fc151723a1dd18fb44eaa4146e2fc954bd059da42a52a69992a9083ca667d9dd6152a261dc6f10d274de4798e33c4ca0a53434d90544d2293106274f21ff0522699ca490a5e4acecde4cc8e0df0d274ff278832569d9bcae21b0521a8ec852f3b899a049d4357ec3276081124be4991e378f69b466260f6339168691e9544d3b48656cf)
(br 76
(br 150 (k 5 8 0x4648e85bc4e52a08bf829542d6267f9769d9f66f23a88a0b8d) (br 134 (k 6 13 0xd6911cc9d20a94a3a52bec4894a4bd292951141536c289347d7f130be926b288a3b2b115515364e94a618541cc4f1ac9f23c359dd225698695a26cb1297d986a995944656ff) (br 130 (k 5 9 0x1ff3344c455612ed8b4e94b63c5c50ccb5d929c592b53077464fa10c8b46a3b21) (br 142 (k 5 8 0x2755116a8a9e4951225aabac29338aafd2f2e2b6acaa4895bfea29491721) (br 170 (k 4 8 0x17e89a744e96a9caa294a35212535d) (br 174 (k 3 4 0x9d13b44eb315) (k 6 15 0x8c8acdf5498aa742568a8d2b461d3b44513a4a8b6d2b3392942c239a1f2b54d3ab892a8a9539cadb410b5a4ca521048886815c55b65)))))))
(br 60 (k 7 15 0x25a90a2ae7a3295a761d59751c937d88e97e8d5da6c1a51a3a926ff11a4a8514e823a3a8d32c9345b0c3b8e64d9064a8a2638514e85f45a949a886a944366a8d8baca11a5ba763494aa4cd4a24d469678ea5844ea42a8ac3251c4ad15b990ad999f68995323e77392431982882a755d14aada088cd449d22a5aab4a8ad32520a718e89ccd5212729096f0d474569565291) (br 56 (k 6 11 0x1dd3a96a425a90a13a45a35225906727505488915262a2a89142a5a690918293b3ee5e2fe2690ce4568ee5f83b95a9d1552329) (br 52 (k 6 11 0x6d19c8b1399488d8b88d2fe0a9d12933d367fa1482a82475292a905156c615d0d2b4a8c74ce14a470cc3d24a5d8daae892569448d4e86b0d64aced1691) (br 48 (k 5 10 0x2aa452111a42a221965aa04c78b91733d2d9c8ea590a899e8ad26229c8ea492828aa5a8ea4319) (k 8 15 0x121214b515a2aa4427444c95a2a44a2a23398b913256564b515a4a424552104c644889142a2a5a85f8e65a4cf4c516d58ad1f6eab18ad434aa9109f26cceb1ad67239039a2c9d4690a3a93516b174ec754645a85f8ba9d1548ca2e8a9a91352cbf3fe5a90ca4908a1a669144e728cc1502491028884ea0b5d474488814ea22bad15214b6520b5516eab1ca47209da2a048d4442757e42a5f1d4152d48632510210d4491865d495394ea42585254e56a25a9b1551d3fd0a415294451d1264f96e9d0b74e8fa511b49ca94205161dc6d4ea352259))))))))
(br 103
(br 133
(k 6 12 0x44c871134e4f20f35310c9fc3889aa48596a6c204a1226a9214914dd8c549ec730be4797339a2c4f90a83)
(br 97
(k 6 9 0x16b2b16a52a3b21102a98955468a1ac8f5aa53170812556a52c3411e90ac6564dca19da2c1e48b26e7f21a1da5245a1d3652c3722c7f26d96a9)
(br 73 (k 6 12 0x10d4849f2948b1211e53648aa417558d518689f96a6c4da968c89e872455213ea98be65d3d7314d6a4344d90ea90851ad3652a7d5b13) (br 69 (k 2 2 0x20c73) (br 65 (k 3 5 0x6392242a6ca5) (br 61 (k 3 6 0x1511e52d4daa473) (br 57 (k 2 3 0x58a769b) (br 53 (k 3 7 0x31d1727cb14d96b13) (br 45 (k 5 12 0x151a9896c1b264d505506d688aa4548da3250a488f29c8a6ad2c53713) (k 6 15 0x7f21d6300d9fc370363b152509624712a3f1023a8a9529624b27c218362593e8f05f548fe31d0a8708754b06588cc2aa5a3c9be269b1633360d90d52454a0b2688cacfe25a8ad8c434296365a7653))))))))))
(br 138
(k 8 15 0x61c849f1535cd87172b29daa6b193b47511c1917ba93b1aca654d374764260ca9a8ab0d64a3a6b75131a9ac2a2c5c9ac348ec85872b24c2eabb9089d2dd21958a2d6d3b2eca2cae2e2758e4fccc619623ca425149f4844eb1d63999174849f3fe76cb0bb9598e4ad0627479998a29172127d26b19472b241ac6bacd61afb057d5ba2a6ea88baa1ea6c930ec9945b8a5ebaabf595266a1624b532c7a084cab3534d60b13)
(br 152
(br 150 (k 6 12 0xa957c994e4a18a0a731352ea642d47a29ff2b282649ff5d28e54cffa0d24a597e446270d13989976858bf32cbb30d0b86ae305) (k 8 15 0x1215444ad21b6897aa4b522e24295dd53f6d33899141266eb6dc6836db516a8d143eb0e36a7258d1326eac99294dd5579ad7422c85a289f5a87913edeb334526a5f54a72ad2428b917648d29cc949aaa28b85fa87179c94390c144db46b197323dbb68ea62a4c929421ab529a192122ea1aee563275b2fd4f22c45a0c7325665917530931cd6a528a5446736385885d4c4324d2b1264c94ac72dc4d8e6418864d6a29f1525b94a8b09b5494a244a542d5a95b2e2628a45aa44c953512b33920b2107fa64c90d4a91926d33ad5870d))
(br 180
(k 7 13 0x11330cbb26689cad4920ac71523c89d2b56359672aaa4a2049d2a4cb2ed439685890b8997e9dcb485a23252b31d95897c74b8a3b2da4889a741a523452c61230521d3a88ce4b2a0a3ccb4438a1ce5115451d82aa61a03c9938d92a34a8ac30d47642a5)
(br 187
(k 7 15 0xc1a4c5d9267f9f73330c86c4c415969d936255868996109da9a6aaa8795464ac727c61a264fc367210560d139cada9d1f50d475522756d26b3955525ba8619174750d5499d5129620c7326d3b30cfb5fa768a2a6a90512fcef0d2767da7c1329b24e267db1e5a61d755450d47642a5)
(br 82
(br 201
(k 6 12 0xcb30cc90add270ea8aea614694e8ada1a9d4c99345065cd5854e8fa82a1a8eaa421b79549322a499a48cb64cb4a49522e88b1e5514caeb21)
(br 208
(k 6 13 0x1533910d4155b9c945435325155264a746161b6319254afab6dd44e91a929e44dd0d9c87526440a1d054ed52648a91a549264c94e8638dc514ecf32d2eb21)
(br 215 (br 144 (k 3 3 0x2350d30f1d) (br 150 (k 4 5 0x414a18dc4c992515553b) (br 162 (k 4 8 0x5d5512725c5494750d4c95244eb69d) (k 6 15 0x10d24a86d6c45f0a45e6a92855e1665a5689aa6691fc89cbca9a229aa5e89d6c978de1b3902fe72c0cd53a3e8bece61a8eaa42a66ab69534d57d5b672b2aaa4e64b75)))) (br 222 (k 6 13 0xc74d5252fa9ac3434939415253caea435494c9929d09dcd53a3e882ce549444c986aa51d132649114351d54d144d53b41672bc9326491d266932d21a1e4a98eaeb21) (br 229 (k 6 11 0x545752652d11da4a5a9d9e4a4aeb211132c5054fa7690aa4be9179aa4a56c44eb686af68bc153e2fd054be76436433925ac9) (br 173 (k 6 11 0x13aac99256cd5252270d18e95ada6052f27e1b3927286aa4436724c952ba8a9a88bf44d3b452562272ba989cd4c3ccd58e27c516061a4d6932d) (k 7 15 0x18f390db351059c8f24ca744e933551054eaa4545592b3b96557d13a54cd5110dc9f9cc351d22256b32ba9754e834a769d5d67209d63a2f414451d2550d4c91d4355345087415794ed522a64fc153b9c90d4c851266932d0a2a673244f0ea8aeb21)))))))
(k 6 11 0x42ccb3ec4f917122a96596e5f97619654a447d2fdf6932928ba567f9f73326626b11959298b835cae1ac31362758b1230d5488b5088b6192b5b97f13)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, false), (106, false), (110, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, false), (106, false), (110, false), (112, false), (104, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, false), (106, false), (110, false), (112, false), (104, false), (98, true), (87, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 88 = 0 := hmem (88, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, true), (92, false), (106, false), (110, false), (112, false), (104, false), (98, true), (87, false), (147, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 0 := hmem (148, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1.main
