import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1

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
    ClosedState 116 238 (0x100040080020000000000000000000000000, 0x493c764800000000000000000000000000) ∧
    ClosedState 116 238 (0x800040080020000000000000000000000000, 0x10493c764800000000000000000000000000) ∧
    ClosedState 116 238 (0x100000040080020000000000000000000000000, 0x90493c764800000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 100
(br 109
(br 96 (k 5 10 0x294ad15a22c8f234ad52a1248ac47f9226182f4ea588e28f52c54142c321d5b29) (br 111 (br 132 (k 0 0 0x0) (k 6 15 0x246a92c4bd2b43b948c52c417e7e3f8f69b408ae3990f270a92b58a9494f1d09192394aa48f62923588ad8ab0c146b1314a79fa9a3da2aff)) (br 75 (k 5 15 0x24c8929c27e4591e878dec51fca74d862a463a8d813502488eac5618c51c49352aa509) (k 8 15 0x8ba666714a7f9864d8b70f08114a269428f2356229529455264489b30d4ea31665f9094785294293225467309b2f4a74cc13f919fe87a6d8ac342552449fc1669328586093454fe87b0d3652933194a184852986b124c479671551a1423e2a4488924d4a49d1743c5687f1ec6f62942c31231ed8a53c74ff4243a926a554a2c30c6f45c91a6e8b91e8b2b695c3c47ccc999871b628e2116c5508999fc8b538b129d4691))))
(br 144
(br 127
(br 149 (k 4 6 0x37d1b49d3f186a9d1c53a9e8da4f1f) (k 7 15 0x5ea133728f3f2c65991f1acb3519a661d6f55e9e23c6b2ccc1a08a123d3d2ccc5928bb2c4b33061233eb35bc9f2dea31fc8b61d4e6f869b158b14f479fceca08aea2cdf29c9cb0e2ab793f2ba6fcdea2284a737cc52e4c39ec8c574c350573a6982918c529e7f1b))
(br 132 (k 7 14 0x247374ed5f46cc6955354a54953a3f925294d549ccc929aa99a9c24aa550ac4155a7ae7235051b99d944ea4a2a299a3cb32e54acf22e8dcf41828730e66162850c132af44e965535a5329425ca7aa5356771f) (br 97 (k 5 10 0x47d1722b23459529d04ea2ca92ccb2a5123408a918c814e9bec5166b928e91a76319031b) (br 92 (k 6 14 0xdf27e6fc9c93d345ea7eaeac6a6c6c2f4856fc8cb7955998a5354c54b5254f48fa7a4123e76c089d49555b69234fca323ed3a7a4f17) (br 82 (br 167 (k 5 10 0xd34fc9ec5ce2a8f334ac6ac7c22c45b14b328646a19716fd932ca8ad1e6692a2f27) (br 172 (k 5 6 0x24b1b1738dccc99ad71f12eb9c5cbf966a1a3f27) (k 7 15 0x48d434cca1a6f2545ca18bb33e8227b41287258da6650533919514f5338ba564cc9ec5e3f3b11e6a8e68de545752550c33e8e5fcce4e4ce2e8f933496378b17399a8295ad691a2e33d1548d3d5055d45e4f810b393a560a74ea6f3b8fdb4a088dc7d2399891cce4f63))) (k 7 13 0x3551b22e455378123ea191750d1f0c591a4e8ba8622d278fced3759125114a74e8da5edb48a9aa428bd17b25214d5939a41173b37d17939a64ed17999474ce568d9cc5e90a46d172c58a1828f17a2851f315168ba742cd3f62a048aa768fcde4e91))))))
(br 149
(br 67 (k 5 10 0x41a7c8b17669acc29cad285162ed3e5eafc609764f8c12ed172cd638313e22a6d5748158dd497) (br 186 (k 5 8 0x1335446aca5152e2296ba2e4da48c89305024a62e5983694ac513552b1) (k 7 15 0x1aa7f93a4791256a942254a269cc4795a59b0c8f91e9b24434d66b913319d0c4e9be609152955224eff294b9368ee8b8a737d7a4f8ff2951d1be54a3d9d50c529731fc88a510691bfcb92468b94ac3dd82c912509aa56a2c5da7cbdd6afc5289f5c9862aabb7f88ba76a513f43d1b458c19294e6fbfc8a94a60a2e40966c31664eae56383)))
(br 94
(br 95 (k 5 8 0x12245b3d15224a7092a45722c889a0955425251d51550a745ca12df) (br 53 (k 6 13 0x46d1f27f852377b5c4a0d748fd2438c5c7f8ff4cd1d45ce6164290e4211a4ad504411c54a48972a3) (br 200 (k 6 13 0x25c8a90a62cfd71182a0d754909a6294f1723a4a5157f8852b61222ebb43cff47d152754a48972a322e84a3a5c843bfc4ea94912e5464f182294913fd092e5465d) (k 8 15 0xff26ca52e44e8873fc6926cca424ff3aa4a5289fabaff2962a5c904515811a5fe1834549565848c18e8ad529722512250d237f9252b61248e3a5ceb48a91a49c6d448b323ca72e4ad40885454621a489134492e52229cdf204ad388c11775112329135152a23889a94a2a7f182a70398626523582409229d2e5460a9b293a654944ea9515224c52085691e812447124ec113a8a8b32459e2cd7653a8c9f59122389820ca81144c1182a51349124e4894a7114ea12e5465d))))
(br 139
(br 95
(k 6 10 0x172df2ed2755c2a467af6bb37f161cc879bccc2a4c399d6cab93999d4c6f9764894e548aeaed3f43)
(br 88
(br 157 (k 6 10 0x10a629aaaca04356ea537226d1729b93a6a89d314d5408b218a8fa7b5922e14235022853a64cc35c8df4793d274bb6adc42c8c3295373558aa9) (br 153 (k 5 7 0xc52b439ae42b4a143c2447a3e879bec308b479be4f93d8794327) (br 105 (k 4 7 0x284915990291ae48fa7b09) (br 169 (k 3 3 0x13f286bb25327) (k 6 15 0x529aa5ca133f5bcbb53d5730eab97687d0cb7aeeaba872723f7b1bea1dccab8df43e8693dacb7aae93884b7d572ed0f09d48a22abc9e875b)))))
(br 158 (br 53 (k 5 9 0x5441be22526a240d14a6a46add3c5c9033b42452966c3) (k 7 15 0xa295a44a952728b091264eae44e94ec3166296ba5150949c88ae4da4ee92212753550287075234d540a92228c636911304c359952251362757228d86848cc143452a54a9397261a124128a84a4e619a6554892ed1f33e7630e464f17230aaea950913ab930f2e0886471288d14d54a5532f9414448a43d511873354e925d)) (br 186 (k 5 12 0xdac54a49191d294c34246adcd379985991654912a514a4ec74ad26d096789b30e52a3) (br 53 (k 5 8 0x48d3e37aecdf34c529220dc355764eced7239986a3) (br 81 (br 200 (k 5 10 0xc2d457644a14752b45459e8faf23a8b95d912a5494d5) (br 207 (k 4 6 0x13a5dc7c30e66a723e99b3d29) (k 7 15 0x9fc7c5cb7d0f2776f544bb4a41ceee4391f9dccc52b0c529aa929042baa5c28a5ca856a74aede551a297d2e49dd85455beaa33d51928a8d152594d64438e64da9e56e3a4cca99d98614b852a54515355496b3c915b49e4614ec349e661131f29ccf9deec4e91a33d1f5e489274bb528c33a8cf929abad))) (k 5 7 0x2a2bb29c4cd169f9bf1f28a92ca422c8ed452d5d9be4a5a6c5)))))))
(br 89 (br 164 (k 6 10 0x304ff34c244a593a3a5c93b50dfe294b93563ea3094a8e76a1853abaa1a8e3e28e678308b25cd32a55130cc19daa73d) (br 174 (k 6 10 0x2e5472325c919fec12869b88653a1e8fb4d5b23a4763f331235ca12618adcfd1f27aaba3f437f8b11268750ca1d664f53) (k 8 15 0xbb10a4695aa313f7fa1261cf49192e69ab69991f4e6a7ad2a6ac8d6ac5594093f9e914a9893a1c7330d0227fad1cca530d62592a628c91304bb588938c57fd4eea1b48fa478324e189ff754387fa4661d4e7a186b12ce6411f9f976a55181cd0ac324e61a3e879fec516562a90d3164c11862caa562ac8bb34d0f8f10930e7eab89ec251d30e3e0a79fa8cc155cd316f84a4abb7f858ced75565434f61f8513d9d97294a3a4fd43564bab32874f64e62c9da3f5356d437f8b187dec2e439a1e62aa47f91e5ca447faed623fd094ed1529d3324e7fa3e9eaed0e244731aa87a46a50ada99ab090d69f97653bfc21d0a52ae54771))) (br 159 (br 69 (k 6 13 0x34c4eac47fa133d16256a8cbf040b0ca7104ff26c9133ca5519550ea6192252b1471588851d4712b57ea9) (k 8 15 0x2c53d2fc5890e5197f710b9519336f9a75d1469e97f4909ba526ac7c619fead10aa151884ab57e47c3f93e4292653b1562a904294aa9518d626c315364f94a4e9262951aa95886f9098da5239aa57e590d6305622e546123218a26099ea32c5525f98c37cc1589274267a354b91146f37d465f8529fea32c4bf549b4548df2fca9304a325e460fea3bfda65155f2a6764dd292e66650d3b9393b879dc274c1588d69e8b95184d9265399ea331448c351b4cf62ac55281)) (k 5 8 0x73236c354d33053a2ac3569aa19e8f10f67a6661d0d4aa32369994abf))))))))
(br 106
(br 92
(br 132 (k 6 11 0x149484909669305124ea298845d3f8fa8d0540a24668cd4fa1e45d2143da6b124e91895266ada0a818b9172555268447e7698a6f5159498a4733908812a521a4aec2c64222552cf) (br 139 (k 6 13 0x34c1b4955249ea0521a894d4ae5a47d0f69aec91ca49593e879239da4e29f5143c4fa473b49d7666ac482a1e276835150f4ad1d69927485055db1413e4dd449dcb5763c9214152ecf) (k 7 15 0x2871f56d372ae9fc8c51d29214b124d39699772b43c37833e1e91a3ea912354946b39f8a928d7a20aa910ebb2c4bf3365649d1f4ed239085dc9cacacb1fa485b9bc9e9466999b3f19e58af45897e66cac8fd2491c848b332568788eccc67c8c8f9a72b3fd0f37dac19a9eaa48f92658a8e666990f146a9a5293a47335992313949c9f9da0a91cce42266bb25c90aa4cd95899cfca3a4e7fc8499caed661)))
(br 132 (br 88 (k 8 15 0x16327e7fa2f0f2ec34d3e4ed2345d7645e1e2c64dd23bfa735301d9cc5ca6cfd138527e8ba42336665d891c8571a8854cfd17484bb6786da2e6d1a68119a53a8298aa51355133b1afeaaa7eb89238b9336ddb42a506485175da1e1025e95225ce4751535543cbb448d436c3688a2ace475448ff45e1e2a4c72f5764109f369769190f2ed9e23c8f91f172aa9ca2ec7266db23f3f449345b8ea554d3999338793e0e6c7a887fa1eb307aa52252314a91c5d7695) (k 7 12 0x10f48c4d0c2bcacb1f1d4254bd12a5498471175529055497a8127f318fa244cce2a09028292a4cc9f908bf4141a4c23890540c7d129d17aa49b62cd52a7052a544aa0a818b85299b536384d93e53b35595e828d4482a0541a49755651741498a472154aec14aa3414875997a2828d8b340a62a328298a370548552cf)) (br 84 (br 127 (k 6 15 0x51ca347d152ec416b2a2a628e93d5299a2c4c5121524b262966bb37d0413f4ad1b4194649a473123cb3588a0a1f3123ca3ced1b48e2a4c4b35da2c3991695a3648d2b5da1ea7) (k 8 15 0x5dc5d2b22f1f14f1b12b1398fa3687cce7627695c3d1fa78db0db9dc8c9dcac62c6d163788123e28d033b2776d2ae9fa1f4f21e95dcc6293a978ba9418b3b50e7e4cd43c298e4565622d3333e4626f331bc43e7e5da4295a2e3624295a47338f95731c95a429bc6d1f4dcc436ea6918e6518a3b58bb8b9474553d13b2aec6cc92bba9474ac864eccc67d3c5353b33d8a4790f59a2c8793e959771752c9c47d4a295462473fac8c526db682c7418487c5437ac6821218fa569390c87a3e919e41c5631b9985ba248a9fc9327e4c47123e4eb11631b458974849f92f234ac8b13f1b27f0f538b9a0ab129e2ecd)) (br 68 (k 7 14 0x6db1c9d34ccd23a528bf66d2425d1b31c539fc67129418cea6a2d9a6988ab34ff3c93abd14e4e8de811766685d9a45da6c639cc2c9024aa946da9e36b3466de5164c454d2743d3f4ac535eb3682176a525627c8f5eb36660da5e9b6cd28d4e26c1e5412c9024a90aa50de48d7a2c94acd8bac4408ff294954c56311) (br 64 (k 6 14 0x52a9ca3037c5cb762926c72746397631c9d09d56531c29411bccf45c6a31cbb5049db69644298ea118ec51175da554a1a65dc5c6f29d36294639766f0b28b29dfeb1) (br 60 (k 6 10 0x59454614b236ac4505176392e22ea52853b27045964c52854b3b22e37a6c4988f91f6d09b23cb2354f42c934295152c9155ea8562cd0b147cc53783889a9eac516ff) (k 8 15 0x2428b36cc730aa085d98f3922f69b69b4611368b89b45d466988b4cca745d9a19a478d48bd54c2750aca428b1854a4d88aa2dfe9d09fd047322c6929dfe22ebb1169d4d8bb03d5da2c45d76b7b4d4a950a74a86f45d8e0d24aa4ea526d163f8ea42b1422c8552a3a0bd589668b7f859a2a870589a5165f8ea8ba6d46474b72cca34b849a2c7f36c1168da1e975385d8aaf41751620c7f918bd06ab69762a5284f97c3fc8d151744ad16a53090ab166921123455fe87a366f0cd2147f9cd27294875881cc6fa0a9487628fe8b0de4195642842a94cd58c5d8e22ca70b34594eff26d3aa103fafcdb14ebd6692e6393a4844fa2ebb036a2d175da6c1846f45c555d92136d0aa52e22c8da49d3343db623d332aca75e90f8bb342422c8da4a98682115a7bfccd45847a94cd8bb1c0da615288b7fa756271)))))))
(br 102
(br 92
(br 94 (k 5 10 0x4a90a8490937d1282a52a2c7c5188babb6d1368a28cab45eaa133b8c8d292264a2aa0ab1) (k 7 15 0x428894a984a924aa113e36850b15522858e095308da256935118b712a492a847134c742ee2e6f8892ee3a27cc72547f2248b9bea994a3418a4aa3f3f4ae6618293515850d22eb162e1334fb15bf1113311250c850945d3e2248bb15295493163c14314da4ccbe2428bb1445123b8a532508a62d15054f8c51425697c31646514c45091a6d11762a4a94a258eb1))
(br 88
(br 139
(k 7 12 0x4cc9982c98ac1152a5a2aa69ba3c95a1e5d98248d2b43cc147ca42eea6b790f9e8c14fe66949cc24c49a7ca2cacada88adb174f57c9f43d762469da7cbb43cad9e9394ae3e27f253154594b1c50d5b36d334ee7e24582ab)
(br 99
(br 132 (k 3 6 0x17114256a944549505) (br 111 (k 6 13 0x2248f4fa7256c8c2b6474313f91cec9c95b3713e50d5b272431f2bb0f0ad27ca923c8723511918e72b) (br 146 (k 6 11 0x17e7f1b53c1ff719fd0c43a433b4dc51d3b52a0a949128acacba847c56365bd4150e7f272e29da522857b23236a1a570f) (k 8 15 0x9497ab89b690a7f232473b24337276a1c3c90aae9f99b0ec9395a766d96d28e9ed5cbd3fc2986621906399272b36eba2e6a99272b46d3bca84c53ba7a7e3f9fe47c8c478fe9f9ff2b0bd919239dc7c90c6f0e24c90c6cdbbca2c284da909525c4432a5213895d2955a2ba9895b231764f95b1b276aea36a1c3cde224a52b45246d3718a44c8c56c9d0f1b8294c2c52b48a46d4f4dcb1aaa56a732349d2b29891a7e959fe675641ad3e5da4d1741))))
(br 109 (br 145 (k 5 8 0x2528d95c46e8eb78fe515375bdbe9982fb7e9e8f) (br 147 (k 6 10 0x1715068e9e9553162a1864f9453b2f43eff0a16f9869da865c53b4cd532bca44fd157fc6c4ccc2929294cd156fa12ab) (k 7 15 0x13f25255ccc494df425564ed1f5b177bf8b8ca547afade3793b0e77f16e4fe2d439f9338793b5366e316231b28e9b93e9f93329aa2ca53b4461f2b0a724c892729d88e53a57475bcaccf67e2265214e44cfc5567e8b11247c3eb643d29315824ecadcfd5346d378a90f28c87946511d54aff))) (br 94 (k 8 15 0x1554147fa472b24a1d491608db530e73f1530948d14f2b5760a23ca74287f91f553aa244488aa44692a4752462c91a37a251e20caf91a5487647a25fe1129b2a694a8cae558d4469254885dc14851d5255753f449046088f3a8aa0e69192a0a23e8d91e4f94f05554479d5124d266aa94d3aa725d839174ff48e5648ee24e53320c98c14aa8df1ac54bb9092b505274dd1b48cff9f9c494a461514c5414a46b9d494bee162a362a6a8315aaa8a6541d53490b2aaed55292a9154c60aa1) (k 8 15 0x2ea448b262a675d1422cdc450d11438ea58d43949459d97528489164c51dbfc929714455a1b542ab24629cdf0ff44a466089124cad0ea2c1cc8f4598eba0f2c56147122857c5286a60b157133971535296c4a223c733ff0a8b2c82fc6c8fbfc8f86755a7cda3fc8f1fe1fd5647a7cef2b0df368a646d0faba4624688a831b4dc5151539ca42258aa1bfc62a126faae7e3fd2915647b143691a411c462936e227d6d07437d8a51554106c57f9573f09123d8a4694a8290448d8a3a8c5aa93452a0a89ae86d48d574cc8da669b95693a467fcfea6a90305318f9771b2b89199c3b247594792b4cc9fa631b3986153d52a468adc48ad64b49828ac15fe3144190a4488b50a3c20d0e2565929e763051582bfc42922ab4f898c6cab23695bfcee11b150ffc2869b6a7aa52244d12244b155321)))))
(br 96
(br 144
(k 6 11 0x45d514553d18aa8a2aa4d652b22b7d21341176a8912225418a94a92af418a8a967725e8bd2a26d508e2159dca8228b3a50b155215253af5130514d095765362a9e882ccd2545d128d)
(br 94
(k 7 13 0x535412a23a8ff43d2336ca0d252b8a9fc8aca447cfe6b12b45c97828ea4a88ea1f251d49594841a7e2a043150ca3aa2f2954a2495a2e46d174fc7f22d0fbf90f45f2a24645cfd0fb486b3b88b9d50f51a9c919fe49452a2c8fa6709a98ff12751e6684a4b53c289ba3a94c7cff43ef61d51554529a48a795937266734a62ebb)
(br 109
(k 6 12 0x4ac7f49d0f12522d17528ea27cad2ae2211f1b3fd1782b14890a6b1509528fe3a91a44cf462824d52a49d55a48942126754a88b9d43944ca44a8b24a4ea46a0b15)
(br 139
(k 6 11 0x4794f3311d4452b99ade2ada71f10f5291e559339bb1446a245bc8ecce6e0e71fa2aec10e6f6348f13e54c7cea28491224ba50d5347d1b29)
(br 149
(k 7 12 0x2225288d188ad2948d22d7494a8288d24aea92630a2314c38896499ab6a88a8a7d8a5d911144b229d1d117118f9b4294ab29eee2371ab08b277133948c5889332aca5a0929455864450530d4ea911d28647ca48d44446e342e474514446191b298f851444b295)
(br 169
(k 4 8 0xa5212253233fec62955a4a4aba3aab3f)
(br 174 (k 5 11 0x2527f88fa7d558dae6b58ffb1ab647e66446873f) (br 159 (br 74 (k 4 6 0x22246c6c46bfc5294e4499473) (br 69 (k 4 7 0x29d4a469942a4cb291ccff) (br 59 (k 4 6 0x99c451d0629d48954ca48d) (br 54 (k 3 4 0x13ea54748d) (br 44 (k 3 4 0xff4fc451d) (k 6 15 0x2248d26630956618518ea222251a52aa45287423552310c3475522a6225293c126751c4a5235524514a8ea238523a28b0a8891a63)))))) (k 4 6 0xa0aaa7547444a3462a2aa5)))))))))
(br 132
(k 7 15 0x4c4a6ac7215f4a88bb28a671d0954f4d2c491f4ce3a112a54f53328a844f55152d0406544a963e5d1d44484fa668ba947731d7656c1450531485124149a29e48dfebba88ea2a6aec144b88d8e6aea3a82a254a4aa8482c8482cc63ebd0a18f850c7d7a7905ea244d1d63e53a7aa9)
(br 84
(br 98 (br 144 (k 4 5 0x26e8b46c8aa3691d053f) (br 82 (k 6 12 0x11d21e8e9162248f22ca3a669f3088920c434113f46c349e6825108b1a4731268a9b91e1bdfe4ed4d8da443387323d1630e371118e9fa2331) (br 130 (k 4 7 0x8ad049ce458124e8bdc51118f31) (br 142 (k 5 8 0x113631cc185873a8932acd2431319fa46448c49da568ba3e672522266e3991e8b) (k 7 15 0x4f8f6df4de468a92316a9aa10c491a7a8aa9a5092a511232183793f152889f1bd4d2f8f6911be3d8da45d1b9186d2569a27e87862368874d46ca217c6d15a7b0f6c309f4ceea45e7a8d9448b111564f92b28b4743e225d1be37a9a8ba7a46d2b54c1ccab18cfe62108618de6710c8b46c53bfc7348821a4c6722d1b0ce48c9732a367fa7c8baae2275))))) (k 8 15 0x8289517469445052963e6120a4ae3498aaa2f505266aea9e6fa2ec6c463e7505e945051175292a485176460b598fa245294d175889d4a5223598f9133d0654991f4c4593ab2a0f61451d23662a2a4d2a8290511a9544ca4415864a50599905a0863a8456c1450a524aa34a5498254ad53e5252a0a2b683312c298a0b1f3a8acccc98943290aaaf51e989434144c543085e994ad94a7a4c459654ea2f432c753daa87b1b4894a875504a094290af62a0ff9593e56a431b45e0aa7))
(br 68 (br 94 (k 6 15 0x15b19516a094e8ba4a82aed33045c39be937856541d4151d5295d475053291d48505aac7c3caa6b491a82ca4554d22931b49d0fa09255f652a692b8294b15) (k 7 15 0x293291650521c5d056a2c6f0e895d35052ca948d1059b91e949be1766523d3f170a524d1718d760de99a947b2fc9f18ca2296826287f46c84469b44868212362a94bf14abb8ea524a51ac714a4694edb)) (br 80 (br 94 (k 6 12 0x54495515054a448cc76f916379ff1522e21d690da4b236564dcff4a63a4f92987a9c3fd0f46cde92a2e46d4e08663c547f93499a4a390e2a6e841c9ff8d5e5174a516bb) (k 8 15 0x2b4ab06d4a88ba926118ebe8395263b5152a4282c7c8fcf44aca434847a2c458de9f4849bc5c242c34b916db1364391e24d1639b1d4a29482c953318f1730d56c518a559be61a822345d9492b31e0b150c7558c7569fc2c93e8795622c55c5cdb889112e845a2e6db163a1a51122c9594a0a4689545c9f5f88ba951d2344bb6d86a71160fe8b494a746846cffa6a6e8b5292946cff4f92311a52d3c8288b52d0525638469944992346b1c22d4a2951a3d9cc46ca62e3fd1b1fe63a37051238ad0642bb)) (k 5 10 0x143539769505c54a53b14ca479569f0ea2b58a5dc5c4a8a730c512b58adb))))))))
(br 98
(br 88
(br 96 (k 7 15 0x5ed332676346c7f22c06da2a2d272a5025392643cae1ac791dc95a1c35a4d8e1d51ea51564ac8f46c7511e83529cc46d0f27a760299e429338fe1e5160da8b41a051b93a2a2771b11692c9ce69114a438c71fd0f23cde27e9bd1d0f4ad219294eff) (br 99 (k 7 14 0x8710e6f4955f27254c5c496724962a54cec4990624649a2c4590e499e4a952c9c5754a0795298419664a9a090f379bf3124e4961e7313991a4e8789f4e50f3792b43c9f8b8918c69f6fae458cd22f90e5094a123d2ac690a7cb321d2b378732a527bc8a5066a88be879beba28a5556487a8e5093eb9256a3a1e4fa964a48c732a4b324dbeff) (br 105 (k 7 12 0x4fd214ad0f46c8d91f48ea653d45959372ad1b90a2e9b2368ba1c5f5375bd5d5144f4094f29d0f39a36a510fa79be2462e0ee43a44a55995649ae448926a38fe27cab37d7a2de35ab73f59827e4ab32f6a61bd2537e42ff) (br 84 (k 8 15 0x1169d94f1b45c46d2bb1a8649c3c3388f45a2f27126df21e20d0f4ae362569b20cb329c8524d021fc2f99d0f2548555b0c8da4e254a724d86ac9cc539663783699c77135064ed4327733117272570f39845a053329cc34ec3d1463612136d2b4588696a1e8dcc48b9bf2747a4427661a468b89f33e4e9ba8a8b4083787a598ce41a2d1e0919da7295a0b330be8f99e47c9ce628a4fade811168f879454ec9dcccc38da9453890a4cb36f8e6166df0fe33b0e4e4ae1e48ca3a1e95b0c91a9e36ff) (br 69 (k 5 8 0x93d651724c24d0247b0c7311740a5639a1c618e69b) (br 63 (k 5 9 0xa727c87aba93927a1a6691b6c4f8c348db630f072b137939ff21) (k 7 15 0x4ad2130c872e4a19865389f48d214982d9dc3ba24755987fa4f2318c28a6267b0cb326661966671861dd664dd8d1e2568ba3c2899e9f26c3b90ab35c8b306b4cd1f5996c31b3c6f40a442cdfe9b97212633bfc4dae5226d14e4992136d2b0a23799d227302052653b6c732467f9028f11e40cac7fc841dcdb4ad1e43af493a76b7a6f174881ac631cd6643936912857279)))))))
(br 96
(br 92
(k 6 15 0x129494610a99985ddfd550952a6666397669c762e92d64639ac791175354a45e233d11b9982564e8dcae4a4958e27b272aa9597669cce2f0524a8b8408f237c951782a9b21)
(br 127
(k 6 11 0x52b6c1cd022ea3b5941427c7f21cb3639a65da1e6f0a0a1ea518e87c75296d88dcad5382ab229643252429fa1ea7)
(br 72
(k 6 14 0x8fc9ca6a944745da4e20a3aa58b8f210e358f28159d64086a54447524c9f285164dd2923e2e37b6c1854552d2292746f2a92ced176248dd344dcb28d8df4152a6321)
(br 142
(k 5 10 0x24f33439a71748c9993f1fe4e91a1edb13b575274cd378b9b647d69266a0c9e57051b673)
(br 57 (k 5 8 0x11b242bb4ac294c20ea95976a52cd162565da964b27) (br 152 (k 5 7 0x8891e94ccc8b2564adb65067e53941566ba53642a5) (br 162 (k 6 11 0x4ac10eb18d69f2b4bb51eb224e87a2cb0ab333495176d9490e453ac6a39775918e87e2463c467aa5) (br 82 (br 167 (k 5 7 0x2ed2b51d1f4cd0f08f498d1a3e8b4192331ca727) (br 172 (k 5 8 0x14eb1b3658e4e9f0a9a2cc793d1c31d1793ab490a2ebb) (br 177 (k 3 5 0x48d1699c9ca7) (k 7 15 0x95c84db12b2ee2e53d35895f45697695d045d95aa3a6695c14485052c97f43ec263a3e444832722e18f479395a5da1e5f22a9386f5da568724e18e99c9d1fa39175da1f8b12b82aca88e0449e8e95a1f77)))) (k 4 8 0x605115352926645aaabf95a5dd6441)))))))))
(br 92
(br 144 (k 7 13 0x1853a508da3c8ff18699acb235edc418692a96ca3917614b716191f49dbe17693a962e45ca51cd34c7a4e2457f58c8227c92a2ebb20c1b4895d9054b5929a534722f45ea7d55ac9744ecff33cde25abb4e62e9298649d1b3fd2345cb1923595ea0446e66928d38b98705) (br 130 (k 6 11 0x494c345c46cd3998d38b87992a042752e45cc3a694aa11332ed5931d4f34e2e8d91b61c44939766998f31) (br 158 (k 6 11 0x1a7171772320d474c46fa926385d93f5953e2f1122e4b9a62a8f25494288d94a8a62619bf4d12530d0298a2329) (br 172 (br 60 (k 4 5 0x37c612929f9315ed1c59a2e91) (br 53 (k 5 11 0x64c91439771754cd30d32ed558bccc4fe869dbfc8b9a65dc8d1b) (k 7 15 0x4295122e93ccd238e952810514a895409531117654845c955dac64f9849d43a940dedf49c73215229890243af410b1aaa9514c51148e3a5d89425622a6a3a2a4d2528914c4111457a33030c5ca931d5d48e3a45ca9488408de6fc5d764109bc5c63bfc94c9e862aa5dc5d2799a364f28eaa93e2a31748e3a5d))) (k 4 7 0xde5d8a8cac99d25be63c449298729)))))
(br 84
(br 72 (br 144 (k 6 11 0xc3acced173fc46cffacb72bd23652d342129a479ff710591bd4b4109e1993351db64b491d957a48ccf4fe8281) (br 109 (br 82 (k 4 8 0x10f53c408e6a9a365f3fc45a7c8f) (br 94 (k 4 6 0x814dc7346cff25aa9a368f) (k 7 15 0x23687b0c9f4cc30e66a3810c979393637a0c4d90a35117539488d91741b291718c5d72aa2ca5656b62281091d65ad40c742a73f46c54e7e37dd6520ce45d168dca6b24a9171752f8f691a8b2988888cfd3148c958e9a4349271bc9e2146aa984bc9d1b3fc9588929a6844c9c4b2563a75))) (k 5 11 0xe6c34741b41bcc23699e8dd6489399fea519e75))) (br 127 (k 7 15 0x2c639a8659aac9196647a94bb2469f039a4cb3638db879766f09eb6cce9189fa472b12b6355cfe22b475fcad4ae3687b0c30cfe3997687a9c5164e98a9ea3a6e8786da932727cbd1a4c343c94a3b3fa1a76918db95a42df) (br 97 (k 7 15 0x129445550408c2831645eab4f3592b2a688da8a794c54a888bb3d12743c91ccd474f58b4092745d0f2b8e650c9753d0f4cd2b2571710656a572394927a990f1164190b3f12a7f29e36db12993956ab9be2ae2e8dc1420d2b4e54a20d7a46e0b21) (k 8 15 0xa0b6d592053d12b110416831baca8a36c5dcf5051372cdb682a0445d4763a568fa372152822cc752a6e6fb6c2ed4746d4a50a5505348a546d2b43ce73b266ae93636d218d9534ad2191824d2b4db6e1f312b2a28a0a05113089f2f483458936f93b1d4bb43ca0812b884220c4348cb340a228b0f221859a048f4586da04ab29ccc4f5119ca565da1f17528df13e8b08608647cccb33090510247c85114590f8ba94be2ec6117a67a2c95b7c31d1782a7a6da94d221ea536ccf19e52a2c5297a94de48da875d53c308a288ccce7271654cc91a1e9b1cdb649c50c5e0b1d))))
(k 7 14 0xb32dcbb29425566a48c38bd64565668b9ac22e9599d664db6c4a63e0ba2e378a54452921d8e46cff45c93a3e8ba36c70c33ff028ea74df828439251bd4ac730c9d863a964e61c5e7a2630520b652634d50419c6d1851b5d8f231d1b4c4c34588daecc34b8b2a7ea6a833b3fda6a51160cf715056f50d175ea46420a1a9511476826145c8b1bc37bfc3aa0a11693b0cff5ea2253b7db6a1)))))
(br 92
(br 96
(br 82 (k 6 12 0x59463d448b98e90cf44f49da46999a71f2862e4f6424c656bb1655490f23e2e90b3c35861d6589447522a63a9d) (br 78 (k 6 11 0x15928cbf0288ba951262eaa62e6392545cc32a65690c14415218b9868d28ab292a8282e88a82a558711) (br 86 (k 5 7 0x13330d17287250814a97e92c749598e5562e61c4461a4a0a95d9a71f8b98f05) (br 54 (k 3 5 0x2eccf8ba4a8d) (br 50 (k 5 7 0x9513345cc346c7c94a2282b3c84a9a22f055351abb) (k 7 15 0x17594a668ea4cbb33d3d1762899e19e511cc1422e8fa7d122cd264257667a0419594a228fccd2ab2a8a25733828cf4a55d2285db2a955949ed149997667c162e256878ff2910250aeccf928cf61a340730551526a88935448fa8ea8902614a9059e86563f1d595054484ad2b331fc5fa7ab2c5e5210f54a55054859e5d))))))
(br 103 (k 6 13 0x94c1450d239392e8f89127e368788da3e8ea1ec39991fa781b9cc9743e2e84a743c93a9f8caaaa95594a4abb452bb25ac96549642df) (br 88 (k 7 15 0x2cd22df23cc722e87a8c565669d159485be61a2e2fd2122e90d666648d3b5c521a8d540da859193924e69cac1488b55599136524e4298321591267295664610a5fa685f98947544c1acaa8b22acc8d315344fd4d4c54646a14da2736d5655559d146f9292cc8927e8ba5723c1917aca432518e34c8531d124e89127c43b4c4fa7566950b351d464e98f05) (k 7 12 0x95495050df4a8ca82905486ca4856551555a8a524845fa4284a14ac97ed2a5454a950544c7c828acd5565117606b345495222b282ec4d8b7ce2595094964230bb137d09496a212287a66c337d05a39251c505286529d))))
(br 88
(br 91
(k 0 0 0x0)
(br 94
(br 132
(k 6 12 0x12345c10a892870aa2a4a4ed1746e0b5113948525a8d944a8ea306306b2ad21e95a2889b29454c60b1f13e5d91292b1a87ae2415255152a5c51b4fd5b331254155acf)
(br 127
(br 83
(k 4 6 0x50d2316691a42a32464489aa911651a1ec1)
(br 111 (k 5 9 0x1312cd6556ca3cacbb257290b32b6a7cfd219dc544ff16908db23) (br 97 (k 4 7 0x2cc56a569fa1ec118221a2a91a8c8a89aa9) (br 146 (k 7 13 0x51c5dca420c5736cb220913150b34495a50a2c48d655662a4ae52a886c13a699768357d2220923224d251d29a28a456d23546aabc88717c9f599423709ba288f28482349226f12b48eaa4aef22ed665154253) (br 174 (k 5 10 0x20c5736c60955625955b55959505448792255a8b) (br 188 (k 4 5 0xdba7d142ed2745a5495a8705) (br 69 (br 195 (k 3 6 0x91cacc722b2136d3f) (k 6 15 0xadcc4b347ed6224911a8892089a1a52a5691436e2aa3a3e454dba79522928ad094545712aca5282ec49da9e959b69fe8cb1a1eb5ae2ada7e6da3695851cc55395)) (k 3 7 0x56e7e9591e8315cdb))))))))
(br 97 (br 84 (k 5 9 0x4e9074526285136539464692259414410590968a4d) (br 96 (k 6 10 0x11f45c58ea69f9b6255255964282c9c4a8951d4b23cd7443d1b4894e2453a3a82c8aa87d643b1d4514a95b15) (br 81 (k 5 8 0x816d848a3c3b46ca323035a9a7e4e92148d4256c548ba0a3895acf) (br 72 (k 6 15 0x45c45d9e59a43272768fa36c18338832349d0f46c8fcce7e95a43154e413a952aca2df095678cf2adbe21934ad) (k 5 9 0x9509542aac17ccf2568be0d914168a48ccf22e8de0d91486da24e8da0d554851743eb29d))))) (k 7 15 0x4ed2943c4ae1e8f1beab06f22e829dc6c2b68a1468fc2c8c9194f95a1e8d90fa08a9255058b9179294e43c91d3d5d25691d04a798a6c9da369188b28c9d4da1c8b89623d219188b4091737c0e6afa54812b5169f95f4cdbe21ec6ccd298bd6445b6c274ab2052b214882e902919b68b2526dc5d3727))))
(br 82
(br 86
(k 5 9 0x27a1e93a04ff1032b22aaeb1c9d8eadb26e2063ebc98f17)
(br 56 (k 6 12 0x15143c1bd9b29d174f8db31e8e267274565645d760d4812561e5922a152956156ddc93f45d2b4173a4aecba908f4a95275) (br 32 (k 3 6 0x4592b2b36c47c5cc7) (br 26 (k 5 8 0x36d1722f2748490a568b98f5d2428baeca911e40979153b9a08c745e0a204592a62295) (br 20 (k 6 13 0x24488a9a1d20aa0c9440a622bb455d5154948da1f4d6257ddc8c78295122d0f8882468ab0d365a95) (br 14 (k 6 13 0xda228ba408e440864a94441ad1f23d1661a2e5389120511229114852ba082a22cc329d17cea4a59) (br 8 (k 5 11 0xb195da397695a2c3711495a42639bcc3256a70aca0b27a389e8a9175da1f25) (br 74 (k 7 15 0x48cff256878511d6f282b828f11f8b276678ea82cc51f11e516f298a869291743e9a5374245c67a668ba1f41ca91528e7fa5741c490fbe89f4ccbb47d0f45eb24acc745e0bb921e8fa9a8b9ff2d1059588323d5311) (k 6 11 0x7322e61a74ff31c33c771766b0ea8f4592131cde48447cad864854f6d09da868dc852336d3fa39794154195a1f25)))))))))
(br 97 (br 86 (k 3 5 0x24f1736c93cad15) (k 6 15 0x912cd2b45c812a439a364e8db45d1e4091536cb345d2246cff45f1a36d17bf831c84a9a3927454a91228b9592b45e1e9512a711522c8821533f1532b36d174a9d42362691e40a0c479d50f4a9228d)) (br 132 (k 5 11 0x7323ead905566664f9175d8aa879fe24e879773348a545050e48863a1e0aad) (br 127 (k 6 11 0x1215d92136e2a54895274e6454be8b048a550545d7416b32489454c48b11e37a452a1853b4105510494a452a4fc8ac853a2455b2512aa7) (br 57 (k 5 9 0x2428fa54456563391a1b5063a9214e88ba5525454752352327) (k 7 15 0x8a9769523422e45d54bb4ad25a294545525ac88b1d48d988951d49584aa2c29908758ba751b2ac4a8ea44a3d224ac4695691208a3a0b25256389849649423d2229c5c612a89322c45a748d1028a92545d3a468ea44a44bf27))))))))
(br 96
(br 82
(br 78 (br 56 (k 5 9 0x13d47c36902549419098f0917aa717a9092e54b0c049522c87261) (br 32 (k 5 9 0xb3170496ca96965172114682a42bd0bf2caa4c7) (br 26 (k 5 12 0x30cb29fa2e63a8d750bc98684d956d6d525504b3212fd3d) (br 20 (k 3 6 0x22e8ec15752fd3d) (k 7 15 0x1634fd1d31d170452c986458779f98e8ba8d752da1864251729cca590d68f816caba845cb248994565892c8170a13350e4e7fd1d2b92c8445d6351cc74ac538a321328c745d1d4ae4b052dabf1520c8ea28cf411ea3414a1c84bf2c92131d0f3589e865a68ea4897687c24518d6889025f9163e1d))))) (br 103 (k 6 9 0xa1cfc53a131b20a49e42a491f8baec8b9175dab4a492790a7e54d438f89ec853f91d1c45ce6479494fe7655a471d1525ea2f0f) (k 8 15 0x4ad1d48c23e3b171570f0ea4aef243f1631c752f542988752b50f31cae23d31284c22b46d97a7543cd7152ca5e8832564fa8e4ae22ac8755463a87a548e97e9e9178290590a848b90f5498e712b5271f236879fe415152364fafe564ad334f50f8b9151cd055e89f4f642a701caa2aea2aa4d648ac157a0a7cee3e91a67651fe98d444967693a6691c553d9088ac843fef28ac144a952bf9589dab2a7a66959054f5595068a939944ccd35be3e7321e34d9b4ad1d8f9512ca062ebb)))
(br 97 (br 86 (k 6 10 0x1baa51724e5992729d7a126a3255520593f94ebd8ad6422c3f9168d4a90e45d477525246a233d11b959668bc1443c6f948754162adb) (k 8 15 0x8fa8e9e99e9512b22e6da8cb34a8e232a044a9032904e9fe5d14e814a9466dc744ea2e29c9d9593b26694cad5d36e3b0504ad5d4fcffbac754d10fbaa2f294a9295954d9e83fd2b2b45e0a455b6750ca032a3a399ff1f3f92667aa4b34a893275428d08fa54a34144bc84a94e81ed2a43a5682a429d8a85652148a8e8ea74d62b282c750f538b5c7d0f3fd1736cea1068ea1e9504a8d638a46b28e91787a8d9121ea72a4274a74a8cf214159ebd)) (br 127 (k 7 12 0x13b48e42506a6a4a564eca99224aa432ba3895a1c95c1491952bfadaec3798e5d4c757546576b22372b5f92b4ed438292519445a4a751fcbd6dca46989da46bb34cc70be399a691d7459b06a994691dad165652117a9098eaec151d8492346d2128d4f1f091c84db5e8bda79452464a538ea14ebaced2336e52a09415754f29e0b15) (br 132 (k 7 13 0x951b45f063a1d3a276c609543c5d5d09d4399f211665f5dc1413f175760a6d9d44ccbf4ee2e5990ea488fa1d2336c439b7334ac744aa8a1d63a2ec5d92e93c5d1b31e0aad236204a1254368fe89275231d63e292bb17763476662b51d6791f1598f99ebb2b299a4e679b71d39af44089536cea569251d423e9daca552136d7a91) (br 142 (k 7 15 0x1174cd0f48c17693a1e2e15694c5d23ae9524a65647d8f7514f49e2e14e5dc5c45c7d0e4fcc791d644e91e559272ed0ebf11f8b98f051174ad0f94a8edb08bc14bf439b65f0cf8ba8e06f2fd0f172a53f999b636d27958c749c316878ba7f3334c222b5a1d2a5ea0b2b10ea3cee3e73) (br 147 (k 8 15 0x17a8b4948ba4a45d644157d50511aa91f5d91f95d142ed2b4589530cc445475254256b26d9023aaf5162aacf2ec87ca62e2b240af64a9111f444bd958b35d836d7a8b17695c5d254890448a522464a2ec194815da5229a462e2565dd14aaac65dd644acc4c24b2521b7294f4cf8b8aacccc292954455b65f8bd5048190849a2d1713a599843f99e4cc7f3a94d0e5f0b320b159597610295488aca0a54a2cdb45d7a73) (k 5 8 0x1232672910246d654d1b71122b4111e399028b242a7)))))))
(br 132 (br 103 (k 5 12 0xc2d653a275796d4725664a912b46522446cad52a4abf0a932a4b2123705) (br 93 (br 84 (k 1 1 0x121) (k 7 15 0x39a2e391342950e9d1515e49daca54bcab52104ea552240a8223b3b50d394cc2b73b49d338f96622f3b49ed22869993b17d0a054123e7fcc60a47d7950c4ed438facc82cc5234ce42892464e92217c7b3fc39acca54c60a2550549642a1)) (br 83 (k 3 4 0x484a337c828eaa9) (k 6 15 0x242a12a4439025f9332a53182869d8c9190a2469ab290922519ac16faca95251663da545292abf24a89488952250220552508892860a143652452590a744e9b675)))) (br 72 (k 6 12 0x134750ad8a88b45cdf4489a454a5678eabf0a0a24bb8a99e52c84164939fe8923e2a528eadb04d90e45c55866f87f5487323c7fa46459be8ba75465d88aaec4a8aa9d909b6a1) (br 68 (k 6 14 0x20b3110598a9411eaca94db459bf27474829318a91552bfc2b68a924312a49721cdf2760a3fd31017ca71ea72bb2da2545d16638f2a5909b6a1) (k 8 15 0x829875922a82b02691876118682a2a411b63aa0a8148440d148a99e5d921269551e4db3acc4414ad459b628d0536d2161c9caca0a6dc7430e2a48c6d5393a5d9054091590bfc0e232b0c4522d3a36cea8aa944ed3746c8a94f3f54dfe117152ec9d45d36454a76186193653a8ca931c47646368558aa747f5f846e2aff13a9b16b3fd3ac302a8e42545576a58287fa63154cc455fe9888b938394554abb29cc33022aada419769d908c3295b6a1)))))))))))
  · exact (br 100
(br 84
(br 86 (k 6 14 0x8216a8a34a05271f4ff2c25ac242b9c47fa13110889fca761b0470a361ed862f6127fafc5e8cf454974d8c12cdfe1353f94ec114f233fc7fc5586a3) (br 98 (k 6 12 0x9b276a513a40a36c33fc4fd4db094230cff88ad2aca5261cc30f4ff1fe7f9097430cff14539b0a52104693fd0230d271f4b8a94ff909e448d3652859ca51b619feb1) (br 158 (br 56 (k 3 7 0x46d4a93986849fe7d) (k 7 15 0x45475214d51622090230d273866a1e4bf27695a367fac48bc2c8baec29966cf528ff3849b223552947fafc3090214ac4ea484792c56a1feb12850a7d21213693b3335136b5214fa4d0c33851a429aa14ae1444a130450867409c25d182508c12e9664f1c2410a570882309827918252a7e59c84fa65)) (k 5 11 0x24e45a368491e913fc3790ac317642a6c8493f30515a48999867b306c2bf1aa8aadaaaa1321))))
(br 94
(br 95 (k 5 10 0x284a529c5095a29572a325245e12a4882909222c951485121b489455429d) (br 144 (k 7 12 0x30ea5454679369fb4228641a6c8ab85271a6a9ade93a36ff44c947f889a4d544556d938654956d53d4a29515494a77f8a584a8412f25194a537d1227f2545d094e8fe37d9eb914a1fd729392529dfec5) (br 81 (k 6 12 0xb0aa234b3c510f2b3294529fe84aa294b04455234a53648a4e525fe27f4549612a11224d9c44a63a938814944ba6e124549b7f91b3fd4aad15a3289b4e8ad26cfeb9) (br 165 (br 60 (k 4 7 0x49ccb251c4b93146092ead) (k 7 15 0x1123894256a945529e56c24912e45ca125f15a5cbfc628bb37cb53188953cad4ae6646c9737cb5298c1112bb59a1cb4a2a4b469c74ffa4843c94c594892a84ad2e612411662cc651c4892b4b99d891654b9a79fe166891c4a1314b916631a66ad4393c2e4c59492596a2a2e6125d)) (br 172 (k 7 15 0x52a247131432ae44b982ad0652951238961544911c58a5c95a870a53fc8744aaa629725685c272879295a5c929544516289421d12aa8e221d8a5c95a3308929c9d2ed29b08ad608b92b5c28490440927474ff44949aa8e2628df5c8df5693c2948545512aa8e237d72629748d9a63fd12aa8e25689d37d726b) (k 4 8 0x22d3a9746c7f2d447666df266a48e24e58abb))))))
(br 89
(k 8 15 0x5c55b61d3f3fc49ab29e8b656c9c31424f4b59eb68914d0e276b949d0990821d1285ae4d697129354d614d5b3cc3c2969292972a98be142b9384aea9452972849fe6b9e9273fc32a56b92972515b61caa33a5a8905e20a8b592221b55d2068a84cf50e2e4d53fd294256249d091fe70a4e84e744b5095c98a928ff50dc642bb29e31444ae4f20d6b1b853b12e4691e50ae5093fc7f9767a35481245292e4ff5888ba9e1eab2b1ae492c245cb8461e769babe2d6c6a9bfe42d30356933b28b251c432ab54a3545329488aa294902ad494a18e8ad2861242429e76a1a1749485fe112515213fc8f52c94712852227c52922428859eaec53d2517882b114a3690a10e52a22b5116b6895ca8ca296a328aaa2ae12451d3fd12244651d44d164c311d3fd12298ca7d92890ca5373fd42384c310e51a04653fd5ac1)
(br 79
(br 96 (br 86 (k 4 6 0x17ee1474928cb090a732a94ff) (k 6 15 0x8f11a3f8a521c7f509154a5223c906409944d17e4190e10665929649e9b4849c4892427fa12aca528ba6a385124267a9d)) (br 81 (k 6 10 0x1fe8911d424ff92afc5289a8490f3d2c4710cf0ca6d25e1224d4a7fab4448da2253a2bb17445095286ac5d25a4834a94d5909171bc911fe6ab9) (br 105 (k 5 11 0x3154a489fe708d584c84b72b47fac444a923fd5a79) (k 8 15 0x4cc9324a3e8d7cfe129594f1b12b588b21ff231ed155691262a2ca58ba959630f0e156972589fc2e57e48d0e5895361d4348c0deee43a773326649dbe2e286a9a6693a46bf22a19a468726694ac65650d631fc424feb8d34b8b66a509d44972cf2671590aec5f96243c7f5c98a53c284d52e567455239a98749e56bf21ca69338a8b967c845cac576911255c98a1756e1f52b5285d0a66b08919a42a1a1d7697))))
(br 139
(br 54
(k 6 11 0xc50bf2c54238870a755a62d142468aaca76909c284d4c8f10e9da3b3709ec2549474e1569122b5726a98a81)
(br 49
(k 5 8 0x51b3c5193a70a249199ebb112d3106918872b4bf708d38e869ab53d33e120be5fcfd868b)
(br 44
(k 6 11 0x304c5146ac97e888c3908ad84a748ea13370c329e96959a72914244af699a3c19f295c828e7f29618c18e867ae4c330642284ad70860ab456a861281)
(br 39 (br 64 (k 5 8 0x19ead2844b8a32b51267ae450972428c156b841834b49a66698ad305471d12e51a6648dbec3) (br 71 (k 3 6 0x619474b61d7b18733) (k 6 15 0x8929ec338460c75090d34fd5b4cd2ba4911ae88a1155d24a6b451765f95a51949385094853b531866f9a6572a6c9b06a7acead9761471d30e9637e5669ca443a7737))) (br 34 (k 5 11 0xbf4e9f4ad1c48931484987294dc51a668f0be28d9e1e4a34b8b9474e14498281) (br 29 (k 6 10 0x4d447cec275765097ee12671d24218ae238c249993b4ce7ec30b531462ae45194f3f4b8b953c6fb0ce1426462e499c74e14486529ca3678a72ec9d2c4a34958281) (br 24 (k 5 10 0x6f8b63397ccf1728ea24c11862748d304a5508e21829d4dd5a4852930d1d629128b) (br 19 (k 6 12 0x54d3330e926b14e5d85d95ae12e49b30e7a814d46798229ca53850930d17210205be99a2d86b1186bf) (k 7 15 0x4a48f1460bf4b4ad86698e130e6630ea654d339b94b4ae521874b34d332b8a34cd1f492465148f99cd434d3361cc14ea6e94c84628864794e0d65c96a4896295b7c9f94ed32f84e92250a1c62c84a31e52e07ab909d43a662e49b51c745c95ae1448df25cbb10919d5a44922a3678589f4a322451ab58281)))))))))
(br 144 (br 54 (k 5 12 0x18684903550ff5290a294454fd55214fa284a3329033d1fe439c289102859fec519eb9) (br 49 (k 5 12 0xb57f922939c29fa24699ec7f885449431533cc523649ce116aff4499e81) (k 8 15 0x9ea9ced630a30b38451bfd091ec708e185a133f1c25ca12cf112268cac11a73853f8da4e2d485296127f861cece10fb0945469a4e8dbfd359289b14641a2a29e9246e4aff3843fd6a5da92a54493545460a7e8a9948aa342ecc129dfe61a9485508a699e4398694a6f1146d8a8b14a182a54553523485204d5508429aaa1386aa3e82249b459873b384274ca50c244ea6f154d50b0d349c5dc6d168abfe4a294ff62895a5c7b33d7259))) (br 95 (k 4 6 0xf66f982a113a890894e9bead) (k 6 15 0x1296084fd23a590a93a2a9d292b525cdf569112051b4a58a8708770a8a9da4e7f91138529144709f52d2ecf488a52b1))))))))
(br 96
(br 144
(br 149
(k 7 13 0x4c4a1115536629e94e294b55347d455623fd8a791c2668a14f531bca24a590599ac28d98e4c4c57faa42cabca9712294a234902255315e953166a9bfc8d9fe55b3455b0e22112b4d955570d243490253e2270a0a5954b31452c16660d240c1491444a55a87f61ae462a0a3fd3b5a98729)
(br 93
(br 95 (k 5 8 0x4947d29c378f643a7c298de538fa6d45c998a71f4920e942a911ba990646e668b) (br 158 (k 5 9 0x2a494b34aa94a92b8492a2eb90a152aaa4452a92c252718b3129315) (br 167 (k 5 9 0xcf21c411121798a8119470a744d62e88a12b9326b7a76a5bfc62a6b29) (k 8 15 0x5c97a98c143febe8ba76a3947acc951510294b147088bd0cd352c8ba23339b89f22e3658c92b4c930c59dacdfe13a52c25331bcb345c5e1948234d331c31b1256994649966ff29a538518a1468d93a7fc9488b12a13123490270a234924a8b8fa84ae482b1512424278ff4fb4637c9437c5c5e24a62a24821154494b4928444c94c529e5c4aa4a8a8cd235758298a25b65415294d48ba674d11b85212cf454ca4a50531482a6a949943a25252967091bd3321317179635bcd32beb1906a4c6c98a2e92a934b1692a54a94b1533298952cc98a4aacae2bd12a59973054a48361))))
(br 79 (br 95 (k 4 7 0xb1a8d3349c298de6722ec713a8b) (br 68 (br 163 (k 4 6 0x378a72511b6693a62a2ca7) (k 7 15 0x1594c56d1a641666b5a974f0c2cce0a88a8727236ff1272e4cd9988dad6cd384ff45866a5454a74bd848bd53d8c69a968d91b7f86697a4ec246693a62a2c8da9ec7c509d2f61258cff25cde53a4a8bedc6294e8a91b53511267173feaba9155848d346d3b5ad1692a2f9b2124c54f82a6a889fe11653b34a952d15222c5b1e342549d2f61253a2f7f)) (k 7 13 0xaaa869dc253345c4b9a66f1495c5559287f5085290214d24a94a58a33d72650de8b91722c82a6b25284c529ccb610de848e12e527424cb3d0ff62a4a29459195492668ba54a4c9494952c5b08652527fb1525d490945cc549533cb8c54a4ff31e9e14aa149484a52953167a53))) (br 72 (k 7 13 0x94b14314654097b17a2e2948131465459661fcb15ed845854952a528897a410ffc3b4ac896d58e9622c9734f3661d4bc6a5a50c5352d33aaa8f4f166949c2384b14a97a24c7b2ac96a86bda3a24588f67094a5189d5ad6354c8328d3345a2ebf) (br 170 (k 5 10 0x14b50c12734e0b0945cc3a18a996645c15179990930e3683) (k 7 15 0x49c4556aa7a4ac75ec33527384ffa58a39da2d3f0de9f91b459862869fa4e2998f4f0a63ea7e59ccc46d4a70a2cc8a5ab28ca4c60b0922a4567a178a6a7b0ec65654f30c31ede42d524253130eba31493669878ad8f1a14a82c2517bf8e12e4c3172136629ea2a62d8ee283))))))
(br 132
(br 139 (k 8 15 0x26ea7a869dc142965a5ad655d14b2ecc734d0b96ad25ac749696b2915a275992acc71d5b55963a5c5895649dc144ec747da2a235513b4ce3a5fd3f94849ad71daaa84a2a5220434e5b054a6c2176a547511c8aaab91a663a669f89da5565226b212a5cdc555a59612e48953cba11db0a54b923aac93aad53c8951955669335fd2469a86a993364499a172d5a53f2d71a5bd3f14eb7aeefe2d2bbc1482d94b5d34a5a6654b8469ad6a5c46ab3d) (br 94 (k 7 13 0x29a651054f0ba7f9029d5e4a6a3a75087996ca5aa245763a6848959692a116153ea65253f142829c2898ea1e53c4e92a59d2d5da0a87996e32516a829294154249595415133128685ab22635331e468e8c2d4d3f51652112bca5a9528cb15245218670a54b12947a584d0af32d2e29dd2589276c6d652932929295420b14a50e495453498652d4e0aad) (br 99 (k 7 12 0x4f56348c2a6c6b7cecb1c6c4c6c63e95a2e4ad5b63a4451daad74afa6e9dab64de36a1deca794349d295353b4c6bb7110f554da43c82445234ecb1419554963b3f2b256ae27f90f554ff708a5a690b34d43889672fcd34ee3b49053a7ac29e8872e4499623fa547d5fd06b885c9c2950a632a953e2cf115650507a82a5ab12955b53) (k 8 15 0xb299555534669d43aa551d06560e7a1487a96a62a50655694a127494e8569d43a95aaa9c2652955228b1153559474e12c85597232a7cda15a652941d465568712253a194b952a7d024f5310eaad294a10cd5694252a7d1619b1123a811227512653a94b13844f4ad24dc25894aa94a96b3f07f9d45d96a518288315c3997305408b94c53d888ad2773d495c2252ad12956cc49dcf525588a2c453b5654d38441ca4acc767e2625c8c356c154d44492b84a5ab33f12d0f5554155ab1b8885a1c699769f30c56a7ab10a7439867096f58cfece1d494a04b10d3418db0547458ab28eab6ba27a5595269c455914b59d598ea7a812b24ea7a1d5ad5351d4ab8692b3))))
(br 112
(br 146 (k 7 13 0x2549f244591f50f1279aa7e8ba246450544cc44f5059a8d38b98e1f53d598b398ae4414b9aaa8e28f535550f638b12ed0f5566a34cc752e2f59176b8a8e8e91b5153fd291d2891da5a1e1f4590b3714750f1472212a66ab5a92feaa4f463afe5b49059aed472969bc750f468f329) (br 92 (k 6 12 0x4ad492cc1d89e9f88121c8f24ca5958930cc834f88924cbb599bc4cd525992a7d0aa89556a3a979994b2c288c14bf5da7e274528fa93638951e5a7171679a876a991d9f8a9276568b966c3) (br 86 (k 7 13 0x21d3d2fccd11a2fc7596899cd453a672b26f1782a24969619a9356a67a888bd2ccaaa5a89a4af22912b45e0a4451d14935968e49a8acc4535476aa2fcb196a0a41531bc91b2932d4496445d3e368b15e9a4329354ad17828a29951b18649a74ff4a88b3fc5746d7ea919545d1a1e97559535289654f4ca52595615454d65b29) (br 152 (k 7 15 0x529e481565494a4294a725c8f548da40966639f43e9345552d3e964999665393e1ff4f29cc312b5851d398af335489f206b20ff206569a98f0505fb905d54e45552ab592c95516551a48b127c5fa9e5295075335052551625cb12a4fa5592b5253f5388ecfd2b5266689) (br 158 (k 7 15 0x82a5a9d1d499902a4a344d454a6abcad3553a8aa1e54a2b23caa5358a9f42246d3aa8e5d90482a2a3a9521d5151b4fa4d1522a481468ea45c9729d9a23688a532b152bb51c2c25d335529aaf2b8ab3553e994226b2a4a5271256a393e5394f22c9d2c4a714f114488946ed22c4a713e7951eb2155bcb93615a441d65522a69245e5295) (k 6 10 0x54cff4149fa6b7911653c449aa0aa2a235923b6926a4cd1747535b088988aa4a8aaa4d5522a63a236524cc2fcca1ead33526aaac7529133aab0a9acb51349))))))
(br 136
(br 139 (k 6 11 0x2e2bfd25692a4c514956afe5daaa1773d2fe8a95ae42ed7252d35aaa574f082ab71a34d23bfa56cd15a99a56c3) (br 99 (k 5 9 0x24e871a41a50e448bf1d1cc56a94569557fa1e224a1967498e8a88be5099d0f2b5722e54ab5) (br 89 (k 6 13 0x732048f1024f91e29f4b50e53272744394eab24f372524ce4e9ed144989362865224fa22493cad3d24f0f5aae425cad4e96253b0ca29129bc745d9a6ff) (br 79 (k 6 12 0x19e55d245095aa92243aa0a106b923c7541529a79fe6f26695a4e8e92b439fe6114a438872949d5696b629128b07f4a475414ab6690e4c53f4ad4a8e9fea7) (br 84 (k 7 14 0x19e5f9273f29c1073d2b67e1db0c2e61e56a3b33145998c38da468b143a7a677b26630d338d8a7859556451d91d9ca3a7a94a16a1a66475559fd742b59a5c9fe61d4c4cd4b30ea62e45cb35278da3a53cc37f8b930e532b2524acbf988bf508ca4495a52572335319eaab35) (br 64 (k 5 10 0x5553d0953353d1a6923c912334c3948b530c7d295732b) (br 54 (k 4 6 0x1491e4890f2b49125c89d1e4892e65695) (k 7 15 0x4f5531869ec6c9ed0c64572a4a3b3311ba491e5251d4e9fe1c8a123c653fcad3c8cd30cff31652448ff0c393aa2a5a6649e364e9ff4918a3e9052356a61ae47f972891727f99a2c587294a8569e430ccd8dd2489236619948f1128ea7482976a9a3693a8661bfc275863eae4b32b))))))))
(br 164
(br 148
(br 155
(k 3 5 0xb37fa175d23b17)
(br 150 (k 4 9 0x2b696a1972b0a7ac353c8e98717) (br 135 (k 4 6 0x4745669eb9334a5a3695b0ca598725) (br 205 (k 5 10 0x334bf60cbdd9d3d1250b2a4e9edfa4aa18e85cd3d4330dff4b29717) (br 215 (k 4 6 0x49c30e36a1d64bf1532e4c34963783) (br 210 (k 5 8 0x14532eb0a9f592fc49636b7e0d3d2e26185fad52518a92a863a2d5258d94f30dff4b) (br 90 (k 4 9 0x127125181c78bfd0ed5715963a4762f4b) (br 80 (k 5 10 0x8db34bf59d3d49c928ca3ab42288c73497a18b1d45cba53dff4b) (k 6 15 0x22ea7d14755d4acae3254d44ed4f58543aca565f92551706516ce514755d56531525a587fd2c5224b4b1e925314a2515615452724a8b9a17fd2ccbb9)))))))))
(k 6 11 0x454629155e5475ed6453ece206ea5f94f225854acbf348bfb8915accd41a54f3a8bd4498b4d12b5c95d53c5fad5256d59963869d2dfe42e6f1d))
(br 168
(k 7 13 0x2bac33348e9867fc94668934acad619354adfed4a84baaba3366a45cb331c66a8a7fa051d1a64ab918e95a2ecc9174ad2ab8b149f97a63a56aedb43fe4a62e149491b34d3f54c949535ad239294e9f1558da1e69a468b9a9291632ed1587cd48ecfd664a4999228e9237fa25a908ac3d639aa7f4f23655ab57a31234de56926ab90c35c9ff1d29eaeca6564a45556a92bfc3c8d25aa945aae58f31)
(br 172
(k 7 13 0x145315524fa3b3f494a7a7a53cc32d49f5c91b43e4b350b55c92527dfe8eb1ca5ace9299a52d0b4fe3a61c5c5c50f4764abd1fe9491d18b292d4b39f817261ace1e9fcec9294eb4a0a5ac2c4951adcb22b4925aa96b1b23a13f6f5a61f239a85aa9f534d44fec29483a950bca9abb2514f2d6a63367eaea2446d153fea69fabaad5e94b22d2507d694155a55a4fa3a92d74878b956ad58f31)
(br 148
(br 139 (k 5 9 0x2a491a6a8d24a812de9fddca5a7e62a4acd30c52d4392850f1e61b66235034b4b6c31d) (br 146 (k 5 10 0x82d76e28eaf50f14b50e3a9ba1ea3a473f2f6b8a8e5a5318da7e87cd415a812357246dfec7) (br 97 (k 6 10 0x87a7ea993d4093d45cd457e36b1a7e8790f4085acc43893a43ab4a145cac4d52b87acc22d0f5696f2a454a0aad28662bd) (br 90 (k 6 9 0x123354fc286ad7f97287b1c5c98a21eb9a7a763151b7fcac2fd8eb095d34d6d4fe571d13148a3abd) (k 7 15 0x12a62ae44166a5eb34573fc95a1e9fc743a9623fd52a99756153d9a895aa50243d1d3fd662baff18b1d638952cc7927a511952dd896d18a9a92b3117266cf7464d48123a7fb1f2a29f354ac2e69e7facc7f972c7bc9f48eaba28595b084aec2a2c770a0f3855d53512aa141662474cd62a7a0ffaecc53dbca2c2a4954d4bd6692b53dfe0d3b4afe82cae3aa7)))))
(br 92
(k 6 13 0x528d32b31c9597e2d512087a5caccd62c7429a27cb320445a9979a2ccc408d2b530e562d58f0524a4947d2d51230c59ad67b35)
(br 84 (k 6 14 0x46ca6bfc8133495a7ea514abd10246d15618a753cc37f83eda4591c54b35038a8a40956a529cc33fe56598c39a98f0512b2cd35b0a6e7f98f1d) (br 68 (k 5 9 0xff3344d53f43872669ff1d116234b1534fa4fd4e99e2419ab19a89134b2ac4a0b79) (br 60 (br 166 (k 5 8 0x2c4a1134bf5b53d03995a8e87891b8a545992a7d) (br 130 (k 5 8 0x40956a29ff2b2cc3fca55aa4ac70b529e5685a7735) (br 94 (k 4 8 0x135a792b792e28a9049aab496b532b22b89) (br 82 (k 4 5 0x2049f0d264515dcb1335) (k 5 15 0x27c12a569d515b399abaa7a2e8d21a56240cd427d62dc8d240e541f4952866b89))))) (k 4 7 0x27c95c151d16a9ab1282a3ac71429595abd)))))))))))))
(br 112
(br 86
(br 139 (k 8 15 0x48cb32269654a729d13b875eccd0b320d3a66a5c2a5394e867a46499669d4b99a9bccc4e52667859a4ccf22502126b333c8326c87224974e88b15b45907232249733cb39489b9b89b25d72df1521ed2920ab31a4a92f4ca9b833ced4f276a79bca726c52966368d244a1c33b35021168929c9733ca92c44bacd3a14a49a1d052a572bb0aab345d94e44967052550225494b344096705328b32b89f2c53a24c9b2c49d2ed72d3) (br 149 (k 6 13 0x9d69d532a691bfc2474b45a7e878cd2fd766985897ebb34cdf4f17615e46a1926255a6a72a6af93129622414b34f66a8ea7f3308b2fd5282a364c4b14161e48d9ac30b15e92a48e3a87966df) (br 154 (k 7 13 0x44d25855553d4453109e4894e7fb34bf17292a7aa4a2217229145594f6d20f465be8ac99b0f4453d3feaa22c9749cdf1168da62a982a5446ca73fcab6692e5a4a74e8cd2fd529f089164a2a6ea9829fe8eacc37d6237d2a5497ebd) (br 159 (k 6 11 0x1fc24e1253a669d22c66a5c5592a4e962d31be9e96243acc474b142dbebd06d33cca8d972555452aa3506546f4a289159a4251d4dd3114f32a132946c1fd866fae52aa9) (br 94 (k 5 9 0xdfa9d2c2ed0f5934c37d2e4590a48a546f976b12a445a36bf) (k 7 15 0x1456793c8b54d7712e448eb2d4ed372f3311124b99e98a54237056791bb4cf43691267afc4492ecd12e415236f8811b57620a9e90e81248b294884ab2a9a5288d2c4a99eb4cf437d3a0be814dc9d3fd764bc14949fe87a4840d14a4a7a42e8a9d4dcff2524e9fe955490b12a43a0a58c24409fe5912a409fea94e6e234c2ad3a43a5ca993a4baec4baa4458de4bb7eceb3))))))
(br 146
(br 102
(br 74 (k 4 9 0x54d3f48535524a12135526b0f1131d) (br 62 (k 4 6 0x1565b962c71632127317) (br 80 (k 6 11 0xcaa4ea9af454ca52eca75ed24559395ecd442d7a4997661a048b24651d55a9a86c713757e72aaa3b17) (br 44 (k 5 13 0x90a12610e4835da2aa529c4a4ff204c74f91e489162ed4a31d215b94e4156289) (br 38 (k 3 4 0x29d7a4856289) (k 6 15 0x17a811e440a9491098a2a7fa7c8f5e9220d29f5f96e5550f5894e2b682d1d0f52a24555395e8bda4a6a555094e64227e2e16e5894a89638d4645055da1e8ea7241))))))
(br 111 (k 6 11 0x5d92e61c5c5da72aaa3ab30892849b5d95659b1c87a3a9516d4558e4f4895990943d2ab122e2ce3a87ae44a97251d0f10f1d4483cd2c84a5521328ab294a74757ebd) (br 105 (k 7 11 0x13916679104829363c9648921251d5543d12b11663693e58a44878891a5094a5628ea545c535589494d67a4259753d3d4aa842aa87a247f2c2a7c2d2a2aa87a2495588894e46590af4a9a929fa428b887a96892c57a22566b9) (br 75 (k 6 10 0x12146c9088d59ae4a10832252946d0e90942bd0fa1129e9f572468b92cd2a5592354d155285dc8c4320c7329690d0d7ac7) (br 72 (k 4 10 0x8ba6a9097e9ca1248512a52f4a1) (k 8 15 0xa9a062e5c642a512d4f8184ca8720c932e420a848f73ac3ab6895288727c9329d1ab313d2e2adc148d59a84485669aa2eb1030912875291a20d3621d3e9096250af442c8720a3caccfa156ada7f43176a3a2b5348c18493224a15dacd4a164791764fa1e55a243ea851a2952a1365293e8914a599424faec21ea5214c2931fd7248c8da76a19665553991bfcb8a424adb4449429cc556222b715545b94a5d9632314bada7e91d0d7ac709eacc9cc85763c8c75885da1e90a95124a83491290962bb5e85da3a41acd428b))))))
(br 92
(br 97 (k 6 11 0xf28d9fd2a0febf2cc834694249aa4a7a7a49a5c4b9be5ea2e8d93f46e56a3a724154b8e93f14b3da4636cac95af61e9d) (br 111 (k 6 10 0x5da8a8d1762b99ea5274958b2950b12fe7220c8726d760fc552065717059958bd48517418c7484a95dc2c204ab4384ed554527f7513b674a97f1d1354a962a5a564acb15e9530f) (br 139 (k 7 15 0x9d286a5a168e9125bd6627d4a52eb64ac8391b1c4faaa2fe3b3f04aa3aa5a742753e9ccf4894bccc99a46a5867296c716243a7c82aa5214e81acde4990e4bacc9f2042a90a1b14a4e8a461a889ee541bec49e8a442984b39f65abb0b395a3a0a15293a4bacd76d3) (br 55 (k 6 11 0x16654a42bb4fc7908d285662cd3e46cb727cb321e3f85f8da4ccf12b8297e19e428daed533329e242b35da5c2ecb15997ad3) (br 62 (br 181 (k 5 9 0x8920b3d13e878fe4a90a27d532b2fc2249363a1e428c72552e5c46956d762cc9f20d534f) (k 7 15 0x13e4a8f242952698ff2b1769c8c724c8534ca92ee574f0d32a47aad8d22043caa4d399a249fa56908b2369a640879175522e23d1a454d6e9e2cc6d1e47f2149734c810b318e0a3caa482b1ca7c870e650bb1e53e4a98ebf1524ad210ca9f2a434cf69e266a934cb331d124a97f79)) (k 3 7 0xa797e9ea570548d1d))))))
(br 152
(br 74
(k 7 14 0x1cccf8d956a912b4750f1e51b54ccc87a9c87d3ca98a99490f30d1e8d9fe8b14e619563548f2ad1b54a5c4a6564dac29e8b1a795952666d31623a844a52b13349b284b329516c72464cd06aa883225552a4ea2930b2d244c56564ae1e116a92f63adf)
(br 56 (k 7 14 0x4cd6229d769f14ebd0a7285763caccc3266598bd26cb329d762150550a2c29c8b2857a2054adf25c4e4539e4895e91b20516cd0694a562668414a28a912368ea46ac4cd16250af4b3458a51d485224cd22ab12f5bec7) (br 62 (k 7 13 0xab129959374a56690aec59a42df14a2ec8aa969e2a6919668aa95bec722a6988b25cc752a3450b545d9666f87324c9f20c3ca734f4a487a0a8ab7d8eb11629aa9246a422c4bf2dcab37d8e40b34246c754c44a1667a3cff4a69e20c8eacd236f923539292058623aab204b0cde664ce36a9) (br 44 (k 6 11 0xc70d53fe569fce46917e1d60a66aa4428ea9a9ab292523ad243c92e2daa54589322d232cc972ec90b4d4e1cc59952d52051b998c2a95be89) (br 38 (k 6 9 0xc2a6ab141454b34d51526993e4098e8d0df29d334762a9a9aabd0bd2cdbe2723caf59a26a89125395d85e966df6386ab3552a1) (br 32 (k 7 11 0x2a32b525214d4014691fd16415be53e142a5be53a663503d5d475455056f8bd5252153a676d0bb529aa2a6a513352cb46d3555266cf4a78a66f94e618b317aa9b6861aa46a5c53f4d4a99e84570a2f6da9eb7d8ea1) (br 26 (k 5 12 0xbd4fd2b4845290230abaaaa3aa3a8aa257adf0a944a924097a90ccc5d8c640a424f92169a9cc3) (br 20 (k 6 12 0x37cc329c95a9290a6a14a8b14adf29f0a89052aa4451b4819592b54d3e9aa4263cf454962225395e854aa230a25ab55) (k 8 15 0xbcbf0cd2c454a9263c16566570a2a4c75f9376d11a6a840a6a791254b3d0bf4f4cd54a72a4b2b551be37c8b1a69e2cd1d15d4e29c95a9290ccc1d57adf0ff298ff1e8d34faa8bd2342357a54963550c222956a5ce88b29c90a7f3337e7a3fc95a9290966295025e88a45ccc2054a6697adf17a3369290a9eda8926625aa5459be2c4cdaa89099a82cad3db68444581e57a52a2c8a998a51b4bd335be0f2bd266a53572a1aabd308caa2c528ea3699a42952df2933330d421d)))))))))
(br 158
(br 74
(k 7 15 0x85a6a88aa44d6c244da49fc24529434cd69598c73d8b4cd5218aa4667888a4245aa469426aa2c645a36a934c79b8a0c67a46524c73a854b7d4f33d1c1e58123751bc8d5b88df336222264219a7960461237514847234893a664eac69fa3761485522bf6146d21b48b3535774fc69a4a532b19a3f8a54b93a27f0945d8e9f)
(br 80
(k 8 15 0x5a495a7f394249ca5222f394a6464ad17b4a04b4a5245d2b4fe725a53927e8ba730936e145d96e5598658c8354cd36386397ea55a53f8b8b79ff87213452ad6749037cd3a291e206c26ac5ca7902c74fe7213e459e469bc89f88da96d2491a6937128e4ad4346ed2248c39e47f2ac55da512256791a622544315a4b49269294cd419c9f3289aaecbaa289d1762a111a29747d3a8c35f8a4a134d4560a22d1b30c5d10459a2b054689748c88c55356689cccd1729daaa9)
(br 56
(k 5 9 0x9c9e529424693eac42ecab248ab848f214cab44a94539564094acd)
(br 50
(k 7 14 0xfd4746cc35f8c30ea252fd1582841a561ea13054e4820d23faec558e6670a63f9d4ba30ca733cf27d03ac54a7548a70b7a68ea8aaa512cd0a71fcab54b542ae12484922fd211045d2ad5229cf21275da7c93accdf1524250241482e14cfa49492a5599ae743fcd546d765f85763e1cab44a9431cb344a72b88f255a8a1128ac152313e4494aa28d23a9e44197641175529d)
(br 38
(k 6 14 0xea7d11246b542fc4f174fa0f34d5545f8f28d07d959765d0fa278f2751b41e69a468ba9d8a8aa9f43e9b4759aa8a174791fcab6aaa422a6aaa512cd)
(br 32
(k 7 11 0x3ca946923459a12b13342e8f254d1751d2b4260a235911e5058a8834ae6aa922e2c4cd2950620c7a1aa4eaccb1338a7a382360aa927455334409522a49d8b98e909613fd1b31f0ea518ed55d8638f2a52c4ea89)
(br 26
(k 7 15 0x1090a5234cd2c53613647aa48d3545498ea53357e2914a1d45f4a5524ede431d0214872485524e9aa66d241020e96e1e893055551530e75548a96a9355246aaa59a2a4298f29f33a2a83d309528131c699be6698e3ce1cab528ab1fd3a89)
(br 20 (br 68 (k 6 11 0x22a2fc5d1e4533a99aa9152d50d546d09415524166a90ac454a745498e07b5d96e812a47a152bb2dcc72981eaa42999e9fd9956a5) (br 88 (k 3 7 0xac94aa91a5094a521) (br 102 (k 1 1 0xa9) (br 106 (k 0 0 0x0) (br 52 (k 0 0 0x0) (k 5 15 0x9b23c8b117914b57e27a422eaa45114e529e45d96e55952810bf4845d1e5528d1529d)))))) (br 14 (k 6 11 0x9aae2295536110554854c1591054515299b4914a6693a6aa0aaaa5a109b4a0aa51523aac46d3347a558d289) (k 8 15 0xf52d416924092414d025597f091e45fa5a1365fd2579828a73caa4a48f24085d1e459c8b8a94abf17e7554a34d507954b3420a3a8b5354a4d5bc8791a53514aa9b0ac4548794da7436a6a8284ac673e893052664188d36c55520a6a918754a34693a845ca73aaa5aa10954a6a34a927506d58954d5668a91fc8494e6faac694e9171a666a7cb337c95a2e4ad5241469da4cfa485511479c29919ae742a6c27fa36638ff46cc729869bfcafa92c746c7b872ad4a89))))))))))
(br 80
(br 164 (k 7 13 0x2ad8e6f844d554528aaa9d4d50fa84a1e9ca94d74b18556e3abaa52424ca27699a534b42e9e4a4a5958a765c32a747fb3a544b8daa694a4aca51ca5246c8ea52651355d954d515b84adaa544b3422284995351d4d5448bb3d8c70dabb52afca8a8a515434cd5584887a9e5fccccccae2244509e093b52d0f46d47515434d52bbf8b32254d2951b05) (br 182 (k 5 10 0x2d282cacb4e548292c41657115c48aa733f10994a2b532224cd3f8493f2c67355) (br 188 (k 7 13 0x445695c4a927f094e422e568b9174258e599294775a14e37b54752949ca3a65273555e90922a82a12a29e43dca52a44425a4f39b88b2ca5154753911b95a7e8b91bb4a4ea9afc8ab355224695a8ea9a376728e8ddd48dc166b61) (br 194 (k 6 14 0x2a569255512a69fc2441ce4117b3cd555514aac458d22ec69131db488d1a18ba6a574748349e724171226aa9a7f4f37c9fc5e5245dab5a51149c94aab534fe1361) (br 200 (k 5 10 0x28a4a8fa8eda45922aa2a6aa929e6fa2f29252a2a3b092d2e0b3231311548952a61355) (br 212 (k 6 11 0x1123dafcb3ac48a912cd60d4b41424fb19ca22c4a528499459d394166a26abf33552b89f42f5995c535446d227e6aa6acd415524fcb19ca1355) (br 218 (k 5 10 0x17f09163391be254bf2c62eb8aa65d5339f8a9a3699a73679aa0b61) (k 7 15 0x4e52951454c54b49aa51e733541452cbf235279c91294a0ac495341612650cd665394166ab88baa2abf26acd549f445e2a45c1edd4b12fccd9aa3a454d55d51d13b356255253d179495345d1d84a5423ab8c54894d511b48bf312cd665055489fb34bf52c95a2e9fa6ab19c9534fe1355272949959aa128291d4d5294a89cc252932969162c6c2441ce6abc1))))))))
(br 164
(br 62
(k 6 15 0x63984639666f8bb1ada667242599be63956730b3829be63a428b0ba2081fe6e8d9febb2dcab829331cd7ea92441855294a54829212ad4a4a90e9d14a469224a48d4ab540ea94a6aa924512cd)
(br 56
(k 5 11 0x2fc754d45d8e66f9a648a95050c71b4752449752a544aa0a9d18e2553ad50bb25d1253956cd)
(br 50
(br 68 (k 7 15 0x2fc5d9225498e43854c146f98e872ff3a2a4c72ff0e414c721cbfad956a518e19c8b4251b54a545585d255529d10e94a3a2957e4a8952c6a3dd5554fe429aaf46387f25c2546c84a369554b5429dfe8d88794e5daab3b1771784a0a4dd278e91737e52cd) (k 6 14 0x5393a2dcfe498931fca21d4930674ea531107c4b234f61870f244756790919c28a74daa92122c8a23d89d34af448952a514a498dacd))
(br 44 (k 6 13 0x1056aaa4912f48299a4148d1470a4143ab6a9446d8d1ccff23c1ea2f29548a5639a64d5095e8c76a8895559a95) (br 32 (k 6 13 0x4d41870aa51546d234cd2f44b43ad51d4335aa9aa0a3a8d46aa0b6d19a529522a5091e8a9294d5694a243d1d1d51a11d4492b51d1d20d3aa92960a95) (br 26 (k 6 12 0x2744895234a529b152a7a525309d54a532b0a53557d17b550f48d4a85d9bebd27456d76a5438c292aa59086127c9537c5b54a3692aa912d54b560a21294a3a9a8f59124284d548d4159a89) (br 20 (k 7 14 0x18ea52a4bd3342fccd528aa468a51546d234cd829ab8514d4452b4845f99b1d0d335b49aa47509c88a9294d5288bec84d55151d4a51a11b3a9122253aa9204d51a60a9509d244274753560a2752aa914e5db348ea42bd449053365755) (br 14 (k 6 9 0xa91d43d1aa90a6abd33421eb65587ab6afa82a94554aa984a226a52a24a94a47a0f6fa112a92960a95) (br 74 (k 6 13 0x1168daa420cd529cb72f536b08b395a744ad612fd523914a5e99a59c459aa3a2a6aa4cd1737d21474612885499b210ce2ac751a236a93560a890cd276d2224cd2feaa2256153cbf4ce0b090a329) (k 6 15 0x66aa4828324e85a46872228a255a9535154d5025829aa1e91a3a8aa6697b550bf335aa08b2d4454a1d4a53360b6d))))))))))
(k 6 12 0xccc75054d4cfa8e82c85110bd2ad122253a2256369099af3154d505445135922ea69274feb2a3ad245e3a43c9fa5d1d51e6a45e0a4fc8a93a44da5598888b90aa42c62ea9a42474b14867f09))))))))
(br 98
(br 136
(br 92 (br 139 (k 5 8 0x99a7a9caa35930c50858a6eaa32955b0d14a598e4e67f4f) (k 7 15 0x16b3f1225d83d9129192e55ad44bb0c7d0a533b363eb7e569512e2569c99c4aa429120b0f5a833ad47d10c9d5d9a620521294b16facc879762d44edf46a956a14a8952864210f33ccc4acceb530c9d46e0a4fd1b4cc4c56aab37d9aa929eb58a7c14fa9f1624ac98a46bb4e433c74399130f0f56ac7)) (br 84 (k 8 15 0x1226194a95156638e6204a52ad170fb341eaaa5aac495c8490895ccd4b37c949573f31cb1a5663dd517668bb37cc78290c8797626cff4742fa2a4b962cd5a85f3350f3e8b50c6299067d2cc639fe59daf0e4fc6331c832cd2154d2b6f8a9a569f8caa2a951d998cd8b99ca291e15b3337e6e2ccc394a2e30e425ad172c656ae333a993f14f66c5e462e282a2e8114a8f1868b99b2995a2c43d867f8a19087d4a887b0d2782a7449a86418ad59d2b4849595ba3618596c74954d212ec61cae671b) (k 7 14 0x4a56a4a52ab312a2c94b94ace9ccad1722e4a8a25ab34669feaa96b2109f31d2a5356d6686f99a9513f669a69f16a414876fb1c61a9f1748445d9a9092b5852a8288ba54750eb050e4c259a484aa42b522ca730cdf45e5245c9f097408959a4da5154acd14a6ac8672a10b54aa4222d05485428ba244a96a6391733cb394848cc45abfd12555172d6b214ac7186aac5cb50a12d59a61c8672b1)))
(br 144
(br 92 (k 7 14 0x2f4b5133294aba68e430cbd7fa2f710ca45d7b5917a2f7422f4bbac974559175e8a5aca0445d8e429226f94d66ac44a8fe45d7a45cdf2e8b333d632929e998bb8bb544ccb5959764f8a79127d494a3ad4c3b48a4a8f691952bd085b5552dd2b596844faac7f2c2b6dc4b1a683e8df4f257332d4c3988832d59f05) (br 88 (k 7 12 0x1648323637e0a334ffc497a1fe8d94b69b2922892aa5a95546c8b8289593f05c48a55b482b1331336d2a909bad5694b68eb1861d1d173feaa46cd3334c74183feaa89144154b53f5916a6fa7ea696667ca49daaa9b8c737cd38593b30e2f39) (br 72 (k 5 9 0x514e5712e21e92a9691b3fd7aa94a449d52d524e9d94a5ea523f99a81) (br 68 (k 6 11 0x952ad4a9384aa959a7faa482852c1552caa72c485dc16b24aa042ad4a50a4e439febd1be5ea2f29) (br 64 (k 5 9 0x594d5414b2da52913b5c4ab52a4e2cdfe1168dc152966986a9) (k 7 15 0x10530e5592ab8ab23fc419764fa6c4f98e7fd3c5da4e7f98e8dcae0a106a53fcc35e8ff49daaa9095528a230ccd15912b4982ad21e8a296a95526a964194a15288726d7b3919b291694b495c14bd355521c8a55c4d5564b29ca52712e294852a524997a6aa0d522a4b20fa22d4aa90a554af4d54a656295293567279))))))
(br 148
(br 88 (k 6 14 0x1235aad2bed754f37d5259cfc448b94fdbe22cdf69af4246bd88c4f668df5c8b57fb1c53d526f8df6393e19a7fad48b16a3e9174f37d123fd672b1226f92b6698717) (br 80 (k 5 9 0x2d4c30bb40c5cbd1025b97a6fb1c9f1761235d4594e57586415be4762e0f28292a8ba4d6aa9) (br 72 (k 4 6 0x12ab327cbd3546a828a049f1a59aa9) (br 84 (k 7 12 0x5cc15173341447f9d4ad564f229e811131d668b54a92782cc45754f988a237c7d6c482d74828b95d53d2b712fa2f5865a9593342ead33d408475264099eb5102c3288cd4f4bd6fa2f61079618c34594e5a91d6fa2e71) (k 6 15 0x1a47935420b5b09d455988b986b6cac416e33d1044756a894a96e30d362d5252f51730c835593e811af5a986112b52146f9a67959834902b5494df6397a4953f311564e98e5e93e71)))))
(br 88 (br 152 (br 159 (k 5 12 0x1022e94ab596e8aa373b35485a37590b585a2b532162a5398a90bac9ab47) (br 149 (k 6 15 0x14a44df4bd414f2e48df4ce5a4594f5acdf31d33c4aa431cb534e0a54d4531cffb8da448a66619be66ae485a768ace51b) (k 6 11 0x1225caf414e9b30cff5eaa43fcb95eb4ccd2d42d512178829e9234ee9e4155a3ff0a3fd272e6e215b591e4a92e6a6c7))) (k 3 5 0x69c5c9f0938bb1ccd)) (br 152 (br 158 (k 4 7 0x9598f055744ae0a63d353f0fad5) (k 7 15 0x1335753f031eeabd534d54752a1be5aa56ce152639a65ec75233fe962b2bd18ea9acf4d3c8b531e0a66d3c2d4df6393e2a4c35ea6c30d834a831d834aaf69a5452d10e3a6a82ab614a98e7fc74bd266d5a585ea554b204f2296d349cc71023796654d49115991f55269ccc29b0f49956b5152c3828b54cd055359b2b)) (k 5 12 0x28b65534d509fa04452f4698e9aa85a1c0e2a89e4bd8b9aa8ed64aca9b3d2c2cd))))))
(br 106
(br 132
(br 92
(br 95 (k 3 7 0xbd4749127d172ecb5) (br 77 (k 4 7 0x40a2467cfc40c845899f171395899ebd1769f) (br 68 (k 6 15 0x5549f2ac20ab354da9586b63f9564892a4fd2427d9a5892254aa6bd18f15ca54a8bb52d4fad957172b652ec33f) (k 7 15 0x59a4c61242bb2428ba7eb133c5e8812f6c24a9172f458cfeda12b51a49045d99e4feda22ebb2a4cf24c7f19f3f0574cd654a551a6c843f99ebdb08476c2397369217667c5cb0cfcbd484aee7496a3aaea73912cac6d5549dd91748549d482556652a46bb24291a4ccf1ff2e65))))
(br 152 (k 7 15 0x96aaa950aaa5a75615a14a5054a84a9d5a14a536a9204968ba4d94f2ecc74ab52b12fc9096a639667d25a5353b1555497b05446922f4c7164752da96f149f244b0edc176b5c2a5ab0dfd55a99534ed299f8cad5401535295f6ba89) (br 62 (k 4 8 0x484b10ea23ab55550516b112451349) (br 164 (br 68 (br 136 (k 4 6 0x4aa0aa92671710eb327ec7) (br 72 (k 4 6 0x2bac8aa2bd12b17146a9) (k 6 15 0x49d334b5769caaad0a165549f3fda1ac8c2d863a194b5b2a0a816442054656d1d4fc3e144962d4621e5052093f388b3a0a81e08bd6793358ea751))) (k 4 8 0x9d09488b2e246c2389667554481)) (k 5 7 0x2dcbf2c488c5c88aa240962c729b2107344962b3)))))
(br 92
(br 90 (k 6 10 0x33c5199a828f24f52b25b4f9493f4b4799c92b42c98a44cf2ee42a929e9da3b1719e5da1e585310e8268c3394848204e1eaed0f9e90f10eadaee560a35da3a95a1f5b2ad12b3) (br 139 (k 5 8 0x999762f5a73923aa7a7694d444499e94d246999b1127e9d99b21) (br 62 (k 5 9 0x12b1944499e224fe1546746d215da7c2a8ce225a62254551acc41559525219e9629497e95) (br 55 (br 174 (k 4 9 0x14b565534cc9593e54c45494e52124729) (br 181 (k 4 5 0x28d0f0d2adaec9aa929ca4333) (br 188 (k 5 13 0x8ea47314452108925c9359a569097a4f99a4850b5499e2cd212a5774f) (k 8 15 0xa4a6682cf4aca7290ac49c8d2894a448c90cce7a4ad39485624e5125245747653cd2429c91d949514a662484579e9314e521998a44ce56a99054ce42949842c67e95a422ed2ba491d48d355453948666485394a45da67314f4522629ecad29484c3bf14624da627ca95da1e4c5494e52199ec495a429884ad62a8cc52927ebacf494db451a16359766797d22d269fa313f59a425e8599364faee579526a2eca995a922cca7aa49f8884996267d3e4387)))) (k 3 5 0x4f4bf4ad3920b21)))))
(br 88 (k 7 12 0x89242a113f55642b68ff484a99e913390bd4f59a4a92293ca466a66228a353881244fa638bd5a8d329d6b4cd2d0895ead6b227e90ad5332aa5096a7d9c8a72d4b394853cb5330958ae895aaba30a66670895a8b5aea671b2555331) (br 84 (k 7 11 0x1273fd432119a3362252cf490d648893a334ff50d248927a66aaa33643390ce29d422c9054492a294cd9f8b54ce365e45aa0b154f453a848a9649590cc453936136a7ae866a85311c51d19a915aa2f29) (k 6 15 0x2551720446aaa4096b3128a4ed4f49cff1665a98e8bc46924752744813a69c76927fa4eb327c5a8c2c7554939fe45677219c8456433909a308ea5917a4a9a4309228998a52a1)))))
(br 92
(br 94
(br 132 (k 7 15 0x13910451a0aad2fc4f8a2ce42a6baa4c7491b084fd469b4175226d23cb883474915f84b8be3698430d444aa0491569fcb2a4a496528294d4b5254e4a25f54d0e52914662272569536140898ca48ea9a51206a2215221a7634a48124642890894f9238e9299c851a88824753943d42489714a49190a7487a722546d4d92d26d0f49482415121b4894155a2757eb124648552485becf) (br 152 (k 7 13 0x59b4c8933cc6aa25fac2959052951234c8a5899f3323a66858b4d362246b42ccfa7858a16d3162438fea35697e2b4569629b162bf224cf37c9444aaa9699e0d658afc4292a58cac91a245fa46548a24765aaaab6161632b53c95a24cf87b7c6f94635962c3) (br 144 (k 6 10 0x20a569d1fc8b9be890de619beb31694493aa513929f558ba56162df85cfc6193b49e167f95553e2f4d13e275338ba168d9becf) (br 164 (k 6 13 0x20a8930b7aa68e2489536128a9aa4b510a3619be5464b710355353a3fa8450d2b4cd7eb384ec5cffa599b39) (k 7 15 0x26b3909ac5e53912042c6f21953529672a10fe45d6d4e5a15890369012f794e94729618bcca5be99ad371094a6b39588b3a0a32a9e5fca6e32529a9a8b1145894d481c889d24a5fac5435522e85abe999353363a2968da7f2530cdf45e53611554dd458b9feb6955c8891c5d3fb0ae22f2c3574df2c3175b458c9653592da2854ac8af29a8ff296a14b64a645674d6aa4d4dcad22fd432564492db65351)))))
(br 88 (k 6 12 0x8910a6d088ab436a24fa37a666fcd45156541529445333e9bf2b1294258f170db2124a2569ec8662ad917918df1bd1281) (br 68 (k 6 9 0x1494d5210410c642152b5988e28d07f2356a928b545d254252a15443a1e56ad46f9aa04526a24889a96a8117662204699c8ff5859184c7461c4f1a4632674d9093154a2f05) (br 93 (k 6 10 0x5aa668d25c4ba7c9a8de28c9320cd34ba044b8a1946974f90c4f97c8ea224a66a23ab595a2f232224c51a6d) (br 73 (k 7 13 0x4d43e93f2b29e95b1c4a90254aa69a8b5958a343a2e4d517254a91ac8c41865134ad1c4835487d0dc6f4f87d0ca3ead50297043e7e188ce8d87f39ad46f2cabaaaa82a43095489595a9712e56b4c638b82aa129719d3e5f) (br 48 (k 3 5 0x7f4a54d1a505) (k 7 15 0x889b42b53e9713e63a425fcc52313d4a53337d091bc6f8de812dd52234b76384ba34872052a256569f437ccd094f9fc14622228ba3487f1055f9490945e3a829340ce379025ba12a9254319065bb1cfe57)))))))
(br 94
(br 132
(br 146 (k 7 14 0x26ea8942989222be892cd63530a182aca48ab34919e59a872115b48d43ae9654a67e42e93390bea264252673a914516f94cc6baa48c5af6ada3641ca67f0f0a2aa294d746393b3f52542d883fca2c4a52a1c88184515a4a349d425fd7549b08a4a85b126761408b548c742744d97f2d0f4b5489052455a254b13c8951310a5a956ac5022c8cb71) (br 152 (k 8 15 0x524ea94dd45ae54a55150509b4a56a52a0b85090aed6aa294a54d2182a736120a3adb4bf0a14b4aa18e51a852d25aa93a85dac4bf146792a42c6a72d4294a0675bd2d58953535260aad3225da5a5aa524a50553cbf5084d97e5158a54162b397e694fefa055e84811a6fb856754a3a84797655d4d3f2669ce556a4a94d48eea1e495285752d6522d6ab3fc1934a6c6c695fbfe15615d95a4fd4c2bf616a5764fc860a89) (br 86 (k 7 15 0xa297f61414294215052943d4e4c26921ec28904497594d865a910bf94ac210f1d4e4a1a8b293a94a5160aa125a829129c942b120a58ae2a88a12a6c248de41163ca9512255791e48954522224755d499946bc8d230c154349) (br 88 (k 0 0 0x0) (br 74 (k 6 13 0x4b8ea3d9044b4c23f8ea5326cbf20a2cf45484514c6af385aea2e61527a4c74a2a4293c143dca6c25fa843423d17754f0ab6a675148490a7d0f829a52d5215d69a20a4896b615463a89) (k 8 15 0x1052fd1d2c214559329845d50e66a3aac819435675773b0cb2d4cd1d2770f82a045a80a2286ab68ea9116558ca6dd4ca33c4fda60a0815673a3f8d2a68cabb5ac84ba94a66a42828a6a7e9b103a953cbf3290514b4fefe9cdf4cfa4ea98c247696c19465fa0ba1099c14a391c29391279ca9a8e8c2a513e94b1a8ec154528a5aa0a4d0a1b1b0528d4548576516c63a86128d2949d3348e3a24652df51d24f655167265b091d1394cecb495d4baace75514a4c16daa1))))))
(br 88
(br 144 (k 7 14 0x41575565352b26a56954a73550c329d529c8ff21c91448d42a96a30cdf54b72ccaf21c8f3b520a416c36d16a228aa1e4b7a260a4d20a4c76a4c505bc898a7eb5b691522b3916a82a2579aaa848a8912628abfd1250a52951365f8f22455519e9fd1ca5a8699ce5122252b25) (br 156 (k 5 10 0x41abf2510b1bd233fd59536ba3fd455365642e7f31) (k 8 15 0x5b4952cc29dfe61ab4599127f93f43d9b25056a8cd32d5360a22fad55d29d252b5fe618ff12a9b2fc4ab336118e34ab6b22fc29dfe61922ad0be5fa84f22d24f94ecd1163794e48d6aff0a76681e84a36a2d255d862ef2baa4751176c5da56a9b236558b57fa4512176ad0a7669fe4d922891fe6f9863fcce187851d90fac97c61ace520a348d6a53a6c41bfcc31361b64641a664cd272ace62ad227fa255331)))
(br 144 (br 80 (br 148 (k 3 4 0x29eb6d3569) (br 97 (k 2 3 0x419229d) (br 152 (br 68 (br 166 (k 0 0 0x0) (k 5 15 0x95a73b1665a95bcbf34df5d16b47fe545112582e2492aab35)) (k 4 8 0x456e29a97f6922aa6d253916a4d62aa9)) (k 6 10 0x5b5054951529a26b4f4ee2acd13f4e4ca1a4794aaf229b495a6da51d7192a949a859ad4df85a0b270b553512494a75296652d254ee2aff)))) (k 5 9 0x1aa6aacaab155b441485b68913347fa636d1a898a2a5ab36aa890898aaaa9a934939fe65)) (k 6 10 0x5aa6a82832b3545c8ae214e5dad4754d6c2a120a3c8355b58519b3551505508cd41513310cf285864d922ad))))
(br 132
(k 8 13 0xab10255a52b116aaaa3a52856a63114744c512a5a48ada9aa423aa54a5529512a52895498812ac40a3a82a4c41662bb11d27d265da954221f254f5492634d564409253fd424ed67a8a7e28551a4c7450a6292ca5124948294aad14b3d4fd62c711d4152950b22292a547529a88bb8885dcf55558c5c4c5524a9425594e2553d4c6c6294b54c525588348e29ea4ab492aa513d528894ad34b120a4acc57629a9f97d98ac6ab21)
(br 136 (br 88 (k 6 8 0x2a4c726a9084fcad3d2f8da7d18e28b394a67a5a529b0a84204ff4f8814a4ab8b8ac8f294a2d8ead) (br 72 (k 6 12 0x29c6d1fc795f4b504fc54a525e923691513439145294a8456c2936155222a4a94b49b6a841c4a15494966445de53912b299583a9e4592a44aca66b3122e0fe813fd52ad) (br 64 (k 5 11 0x11748c1fd6a3889b311f425c6d15498ad505255262b4ab3f9235d8bb15d4aa1) (k 8 15 0x12325cfe8d2461e96a75097296c2e08e211a3a9b4970eaafa2ea5a4a540de511b5268a8fe5389330ca73889a254b20ea2e8e27f42ca73ecc415e529b9058d9fe63ab413e5283b2b03a63a48b21764795656a7e6a30c559769f3689f18c6d165394a6422ee2e1269191abb294ad37c348ba52ad51763821164970e48e84910a7a6914a1c9e44bca52a1beab2d44148b45d86559614c45d0843d4756a56a4c6fa9e5ac2c4993e5aa9d52a1)))) (br 88 (k 7 13 0x22aa9d65051562251563cd431eb245a9b5d26b3f266639164d5b92257db4cac9ea6aaaa4a828a15f505125afb162b92541da5122953d4fd31bc844cc6b32110f46c8b4159d0549a89dcd5124d21e45a36ce935269c662a91154fe4a9e93f456633924628f235367a0a2c729e9f2a66231d31928c712598a7d1722f235695f24a496eac745c9f484b296a82aa41fd1692a0d1329) (br 144 (br 148 (k 2 3 0x14d4fd49) (k 7 15 0x2f88ad254a691458922a5294ea9115214a550a63390bf31d4a6249554a2422b494c54a910825f91254a73350a544a6a29bb962455a95436512a5254b591125d9569aab248a0445555534d2c481fd769f2d5124084cd136330e8b46d5305)) (k 6 10 0x50a9a9fd2414f352348150cf49e85125c89568b54d5422252b610fa2d51a228892b4ea2d4ad15b1bba8ad2868a11a894aa3a53e0b31))))))))))))
  · exact (br 149
(br 96
(br 92
(br 97 (k 1 1 0x129) (br 90 (k 5 9 0x10f48d1b4755d21e8dccc999fc43c8f24d4f4bb0293c2c499112e8b323c9343c9140921558d2c5) (k 6 15 0x13d3144151d94aa2a39631ccd349e162946f185774f0955c481295992ed4582956709059488d4a4e10bb4a91a66c144f60a5ce53450c2a50874f91ec58590b2ee2ca9690c145298b1193a3733)))
(br 148 (k 7 14 0x3f8e62c561afaef3328299d3ca7a5cafb26d331c2d45accd413f8db4f4cd4b9a663cfcae8d1a456a59d5f6197755d5f998c5516831b2963e8b129edb4994134ca70375494e3eccd9a2828a9fc2a4924091e4aa4cc486f3329d8652533505c30f12616a62c467e82943445732cd056397650543162c38da162cd732d41b682a4d75c9d042a52653b0e1eff0506eaff334e114ec387a2323) (br 164 (k 6 11 0x1535148db1551236a2a433351c2a6825a9fea291231d453fdb6126c73fcbb5fa430b2166397a8e9358d834cd68b15) (br 84 (k 7 14 0x11b11d8aa6aa2a0a31d1b4a95ae11164188b4791b23ca0b1d2a209152ecb212a2ea423cb151503f3853b47916b12ecfa13e0e86e9dd047d2365051dccccce2a510b4cea6a2842c9387a4e4bd044bccd5639888ccd155e636cd23640956c323aa3852d6d8a61d4f29c6dc3cbb49e16ff) (br 180 (k 7 14 0xfb0b28a8dcf551176a12b485a4643a3688a0a52d058eb1442d1b8e90b545fe4d5557099a891421f58a3fcaab84cd448a43fce1379514f516314ad3847fa24cd539863928e1a58a314669c2898590b43d4546e7a4d4b130ce1a89241f48933616476a25927a90a0a88a8e1bc7d29cb5858ff49d234851b4158a79) (br 188 (br 52 (k 5 7 0x1b4bd2168a94e7d17aad3146391e8d8c5485057f8c5489c289) (br 44 (k 5 8 0x45423e1691d4c47d148ac6c85aa28ab1c85976ff) (k 7 15 0xb585cf551184184b58595a751fe8da9c5e99a294b5484fa2688dcd55ab1237150ba3a962c4aba236a54aa42c518e8d911174bd488c5415fe415154cdc266a2470a22b8aba42d152ee6a1894548d155e8bd386421909f484bd13562628731f45ea2a91334e1448a41be1646cff53a2a19a5eab44d5886d255216293322c7fa9ccd448e426a2a3a94e5898a244cd2235d44a4249))) (k 5 10 0x1332ed5b4f51b4545d9418da471d22ae111e2f63655a4485aa2ff)))))))
(br 112
(br 93
(br 92 (k 5 11 0xd348458a434f15259ccc4855b5c50f52a8aaa8aa4295adf) (br 86 (k 4 10 0x2671b48cdf43d1d414b32a4bd) (br 56 (k 5 10 0x27ca72048d2845e94a891643361690a228ace490d242c57b29) (br 80 (k 4 7 0x4f92652afc85a2a8dac44594ecd2c705) (br 44 (k 5 8 0x90a253920a90aa46a91a3551b152894a4fab13345899abd) (br 38 (k 4 7 0x1f48d26d392a4bd11253892cd) (k 7 15 0x1f43ea726d0fa9b1d43eaa49493320d124147d54a141f5526aa343fd1b54a9210290c2d475454956c8dccc909668344a942c51294a72cd24243966bd0894e54a5889b29d7a4cca74b51b548d4205129c9052fd522cc459be3eaa562668cd4857a41)))))))
(br 99 (k 6 12 0x1f54153cdf2b6a8824d06afca4df87a42a3a0ab11be93a37150a547549415550ce2a8b39f8a5254f269d74fa3fd0f504de2a296a7e732ce9389b39d8c4328b4348dbf0b) (br 111 (k 6 12 0x1723c952669235f8cd2f455a94a790c2c55475516173d17e528ea53927a2ccca2a6a88a3b292b636a662947525454d1454d5616918955553390ac423e1649d569ca1ea2a5315) (br 105 (k 5 10 0x8aa72b11025eb350509f55902569721419f9cd664cd7b0b48c99a831b) (br 69 (k 5 10 0x112a4c6ca748c13344c6d2343e5253899c6d2313394c3d6208abc8b70f12699c6e2aa9) (k 7 15 0x1027f19c47929524894a9024a57b0f48c99c9c8a912a4c6c1573f13f57d476cd771ce667f85aae9185054f3ec2d15093c3a222ae2a53cbfb18e73330e4e524b142d151154d545668b93fe0aa587d589e4b3a964560a3129633652589338aa16674b61e1132918699ac499c5636a9))))))
(br 92
(br 94
(br 97 (k 0 0 0x0) (br 111 (k 6 15 0x17f552a90a1627f4a94753e6a52885295294484fa1cb162c2c4aa5258966a5bfc3361727216a3c8c5298b210ff85a8e99a531d) (k 5 10 0x15cb151c1fcbf0c2cd34e16228a923d8a588df33)))
(br 106 (k 6 10 0x4a42c4bf484955dd3ccd2a4afad6a68a9948952cc968865daa6164a63619e4f330bb8282248166a4d0542cbb54a42b5) (br 98 (br 130 (br 97 (k 2 3 0x10f1fc97) (br 90 (k 6 15 0x21e3999a5144812ca30f484f23e85a50a4c4aa42549740de5121d2a508879e55269094c3cff49a047b21e3f9feab) (k 5 11 0x42c87aaf2951c0de968f294a970f49d52669a733))) (br 142 (k 6 13 0x12d46c2965a31e369523654974918bbabaa4ad54f30eb646cdf94a8e99d2c2e95151d3340b42b8c845a9becd) (br 136 (k 6 12 0xa115631d292d4ab1885aa5a5118cab2488319d1b4b4a5548b748a542d6ce176fa50a1c5088a2045d5a8facd19ab1) (k 6 15 0x13337d4f17d4aace2e85d2067a5b88966c3c24cc32ce1eff09f2dcc33361f230cd31e1643dfe9390f30e46b10958793e5490b4a52748d634d0b3a7a58c2c61c8e9aa51025ac842d4c39494b1b)))) (k 7 14 0x1294f494d3c58c792a4d38290a51d11474814accc94a0aa3a664ce164504f95269cce0a8e9844754d8582b5263eaa48d256521749a4a5339e881414c22348ea05122050512a4092e87a345d5dad4448a2a7d2144562df))))
(br 136
(br 102
(k 7 12 0x9534c9f31d391644f8955ab4abe98a5693522cc71aa95165432916a5692a528ea499427903fa86522c8f2b4a72812a68d8c51fd39998c59e8c54f68e254ad3165216a999870f46e2a0c58797e93ad4a99f4a9a46df17594a73338591b37c9f0dd4ea922a31e72bc88b31cad48d15948df20a1d2940eb15522ac7d45482ce5291563e89a2caa53e2526a98a9ca7da6b1)
(br 90
(k 6 12 0x4544d6d2d886230a253952529094a247d285b658902910a55888929c9b3fdb68289a50aa4409164a8ff30c4fd2d6da6c26cc328a550554829b293fd1bbab6c410a240a552207d549028945562c5)
(br 88 (k 6 12 0x225394a43493652956a914a44af29c8fa94a44d310b7f94ac725223694a2a91a6c859126f966ff29a82a9552282aaa5aa6aa5395e5294886fbfc8b152a5639a6c5) (br 86 (k 3 6 0xc75492edb21c91) (br 84 (br 95 (k 0 0 0x0) (br 60 (k 0 0 0x0) (br 130 (k 4 6 0x24e53a6661b149ea52ff) (br 109 (k 5 10 0x3fc3fc53b552931cab9f97f23cce4cd3d96a36c5) (k 7 15 0x12914a4dcf499ac69faaa948ab5a54d0dfba85c6fa6c7f9bca7b1c6f91e3f8de63eec7f926534515a54a55e7c3793663e0d2ac507f94a61956c54ad9c6255562a5214a6195694b152b4b13352a52619564cd293fdaa087916b3d058ac8a947d0ba94b0e7a4f))))) (k 5 7 0x954e5295d9b6911be5d9a61be94ace9536d22c5))))))
(br 88
(br 102 (br 141 (k 5 9 0x999762a67b411025489a97d422c9355698a1aa9ad6d9d44a2b29) (k 7 15 0x15624d8e408c73551231c409aa63c9d3f9c855a7cbd31e521264fb1c53956df4cd530b17d36d56479025e98e355120456dafb5d1646dcd48131cbd9494d4ecd34fe7223d154cc52b14591f4890fa4498a58eb68ab262da678727694cfd530f0d585a8e1a70b51e0aa694d44c846384f98e5e9a7294e49ea166aa52a987a4323)) (br 106 (k 7 15 0x16a492368aa448da2b512baa7a82575415d85dc2d23415155a88726da76908926e167fa4690a0a2261f790bb34cc785a76918c590a0a8ace43494742cbe46d1548d0b4d8c52ec5dc2d2146d1516485a55221451b4cd534d54748d214550b2174d2173b52aa4858c28fab521e91d052329) (br 98 (br 141 (k 5 6 0x27f5b49c87cf4549a663ca4a0aa22d4c329e52ff) (k 7 15 0x488ab99a7b41089549166f9a61448955d222a4b7254b361ca45058e6f8814e5a62a53f13edf34d2216cdf17d87a7eb54dc2c54dbe282309bec71fc9113d9f8cec3a5aa908a4a95244ad61eff023d5242d049153d3337ca9ad61727136534549a74512261ca49db1e1e12d87aa4df52dff23272a6c848798e49dfe31e161870f42d6a69c141529194ad6244df294d331e164164f15)) (k 6 13 0x1351be538b32174387a4e4a64690a0a8dbfca097536d6a69a6c3fd1294a4690a2a226362ac5d967294aa448a92a6fb0c8aa361ccab489237f986a9))))
(br 144 (k 6 10 0x549231d5c454a04294c516a53a86162853b4762a8daf454d52639ff0513927ea985a468db3442d159ca92629334f4a114f153155218a8da2aa94e522d5) (br 106 (k 4 8 0x48c9b4550b4753d4145b53d6751229d2acd) (br 94 (k 5 10 0x48c7fa4687a2a3fe36db1fe5d1e487a3a7fc144159d5b512cd) (br 90 (k 6 13 0x27e8dbfc36c952eb05499569b0b325e1e8da46c31b6912660eb632353327a46cfe1e8290f8aa3a45887a7e5f9441d8da46cd) (br 98 (k 6 15 0xa29e942811e48b0a31b0ea5d1668dbfc9f8f28d8f66948c9f92a669fe255230b4544fd1b6da9666c7429cc33348b879ff05) (k 5 12 0x43c539be99a6b7551505187154748b26aa2a2a53c6d23)))))))))))
(br 112
(br 144 (k 6 13 0x4cd4b0d32a2b8af4a7a38a7a4eb9526aa2e4c75d8d3666730b4dc29727554bbacaf29cc549daa21a74754d4f28e9cc9e16ff216c6ae31b) (br 89 (k 5 11 0x5447925c44b4cc1a993349e9263c2c4e6769fa1693c551d) (br 99 (br 138 (k 4 6 0x4fcaed64a15e48dca539) (br 148 (k 4 9 0xa5a7ea79a659e4685c3d472171d) (br 133 (k 6 15 0x51469ce58d5542474746d5b50e1e3a9475db1aaaa3b672f2aca7371112c6a3aaaa735d2a23a9124a9425d57a2fd8349) (k 4 5 0x29650d770f47456d794dd771b)))) (k 7 14 0x1293fc94c2c2fe17492471d1625dc6c6fa161a660c2cff4ee928e91d8dd9c30693712e2aac54149b399b474e55585a375317157d3b4f8931275156ccf8e9292ce69ab7475061e7fa4f3f0cf2ef1ab89572a267d2cd35ac9497667c8d438792782a3b35))))
(br 96 (br 135 (k 7 12 0xc52c54b45449e9e25c62b354b456cedb25261a662538f1fea0de50b5e90b6390b55d434cd4b59d2452c2daa259d3e5267a8e33e360b9b797666a4f4f1734785947a1cd44a4a547666a194fa59355e4bd6694b4ce2b3f) (br 145 (k 5 10 0x46cb331c5399e53e17713fc8d97a59aecac9735551c4b6e24d57633eab091b6639731d) (k 8 15 0x54c176b34de2a90a133b50c6d85f99a6dca55b33e6a1265399f2918f5b2b315b888b2f53705cf3735a8c857619ea8cd5414eeaa1570ff676d98e5eca4bb33c564bf50d0e2dd463b1b0bb948b98eccca7a86484bda3a6e24294a925e9b7712a65ea926dd1e6636e3a23a9ba8ebd13f2115a99a6e8eacda650d372925cd1d1d6395f2ceb7b0a56ec25fdc58d2bf1d4de370b21629f0b31533456e24cd15aa8a52e4a9ae65cabea4ab22e69eadc2cacc568f27))) (br 98 (k 7 12 0x7fc151b27e93a669c8db2873f175544cf94d761e1129ca52c7122b336e165558d8d87fa5353828892169bce642b111b4a469c750523a82dc58e42d1ba989b23694a3a82a9ec7a4863c2d232930f4756617a69a870f46d279f89694a5ec2cff46e42b9) (br 92 (k 7 15 0x24f0b51d51087cd6522c48a46a3a82b1d4904f96f298da6a58a4f3f15151cbb9a88a4d5498e9299fa549a86734e0b2108d3350587a3a2b5092fd2d2a66869290975242d34b6fa8e985b511b43d0937d219ad448da3a87ca49caaa87a0a14e6a94a3a8985854646afa535d4fd350d355529546a69ac2c69c8412a772249b8792256a730918f0525287c6d6243d9ebd) (br 132 (k 7 12 0x6da6b0b20a91d453321699dc46350f5090f2888a2ecba82ca44a676a1a968d93591a4e4152323653d278599f350a15f6ba6d859ae74b55d4f9aa7f29878a89027fd4d672c4414bf36d4953e177d9c85aa529510556ac4cf166e2bd) (k 8 15 0x5e4f2a899a69ae30b454b8a0aff46c2f68f3508985a8e43d1b9490f455512aa87c6d8e458aac6cb498f0f9f89fa6b0f22d5142caca5244c6db61a70b46e422ed5543c459a6bea0a5fce43fe723933466967290a65f9e494a4e9989126c93cd5414a6163fe0a8d873245271a69b3361e891a65d8d32ecd21e50e4551b205221570f4151b6189fce52922cd324536ad2b208959678a2598cf2ce523fc9b1569144a557ab1)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, true), (140, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, true), (140, false), (143, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, true), (140, false), (143, false), (152, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 0 := hmem (153, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1.main
