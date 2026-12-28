import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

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
    ClosedState 116 238 (0x4020081000000000000000000000000000, 0x820155c774000000000000000000000000000) ∧
    ClosedState 116 238 (0x20081000000000000000000000000000, 0x505555c774000000000000000000000000000) ∧
    ClosedState 116 238 (0x4020080400000000000000000000000000, 0x155c775000000000000000000000000000) ∧
    ClosedState 116 238 (0x20080000000000000000000000000000, 0x555c775400000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 144
(br 146
(br 136 (k 5 8 0x143534c5306859934530ca1a8a9f992cd26e85b5d13) (k 8 15 0x35d2b5bebf5953495af45be7e254752d62a6795722a4488659a8c6794c2cebe9ba7e670af276bec4853a8d1510e7e7b4d84dd5cafa6f4b18d1ec913935cbdaca9a40d3f64b14a6d0c95a7683862eb44a98b95142628f25d083abcbb2c59a6296ac9ac89d95e6bb2485be8a1aab7d5e82bd926bced494c52bb29314ee9b0b058d942e55faaa57591ae95af5365f435eda98d949d9ae2ce8b8909bb7d64a2ded923258a2fac955686137591b6bd316f32f))
(br 136
(br 89 (k 6 11 0xb142ca92a29bad4c50b95482ae5a2eae58a8584fa542a2959698a216755356ab94dd3cb289d314b5a8a165957345063cdd3daa90b6499333e73130b53165641992c3) (br 166 (k 7 13 0x2a2ff0ff85ce452caf95ca55330cd718a85d3c315817f9af3d514af83feab5fb795fb295f53e7a4f58a2ceb0d8c9364d5353d458592ba8cfc0b3d3d72a2c2d519fa7b2316a62aaa2aab7b0685ae69e4fcc9a292329eb3b06a8cad8743) (br 103 (k 7 15 0x2e4ac93d6b8c74b69e89858d5458d9452154b944c7a44cf264a546486f31c9b0f5a1554c94ad1489a8a40dae6512d5ca264bd3f50c6498e5cd149bc4d2a75116328f244cc34ea14274ca3268a1a1caafab2cb4653252a42b345cab2585133f9132bcc32ee862ec8b54583227294f5522bcd744e16b5) (br 131 (k 7 15 0x9bb14d1051a6d766897e25f6d15e5562bfc0a37fa6d2a5f9a23fd8b590bb5793a5a96354caf629a345256418b516a95146bf29d766d8b52ed6225592cd27e959924188920c952bc5190aa75db0c4a55157e7ea7a4697b5c4a9512bf3f69565274439b6c51544f8675da5475075b8abf45468aca9697a9e9fd95855d443d143a9bec596842a8a8d2569d3c95127d2b35ca5ce43aadea8d156ab9) (br 145 (k 6 11 0x754a435e7ea2a7b7b27e9b8b2cdd61a2a7ac531a95aaa1bf374b53db88a795e6fcdd2d4f70637e535114f514b94a67f0b09f2a2afa28a8d158618e25593456689490eb95fe9e10babb06c73262743) (br 159 (k 7 15 0x25ea985fe9c9b2ab95b2b1a9eadf7b17bd39329eade2d4c9cab1425663daec649b26586a70b2de9ed0c51772aad44256b9ac8b9a796142d89545fe6bca45195324c5ca8dfe3259a2bd2f28dae50cda9ee8b5f) (k 3 7 0x94af6a1a7b2b40d13)))))))
(br 111
(br 148 (k 6 12 0x8d2e241a929ba5ec533a6750aa6a722d5652aa8511ac508d62974692f6b2b916a4188362a9210a5a8d3595ca6c4e67ea7a5ea5b0641a5653d6f4ad3f91bfc3a915648a7a6f1533e7313) (br 100 (k 7 13 0x13752d074ac2975f5cd46a9cfc197123a96a4a9428c97129ca1566862bd1362c8c959434c4c791d3489889a3454a548992ab54d94519a57977151d42ea55422bd1362c2c33e8a2d6624fc255523fd959a54d3f48dfe3ff072f) (br 166 (k 6 11 0x16a5158a8d04ca54b529d7663846cad7162bfc50e7e53e467f96f97a72b915e9ccc4315fe3fe8a9892b55572bd) (br 94 (k 6 11 0x466e2beab3230cd53d312e4ff91cac5c94e29dfe9f2e2be93e5153f50d8995c2c33ca760e572f1522a6ff4c52f53966bb) (k 6 15 0xbb27d2a5aabc20e569cb3513044a629194295215155d95e5a93f4ad8a6899aff2627f99ab7a732f)))))
(br 131
(br 148
(k 7 13 0xc335d4f42d431fe6b8a8cdd43b19634dd2f50f6e4dd434bf5642d734ad2fcf92b4bf0e58d4f3fef6af1633269e126af7f92b53d6332456592b1a8d865cd6354daf3f1234aae29789b2fc9fd644c8ea4289b4bd7a411424fd36859f5fe2b23ea6cb6ab2c527e97a9d8610a952ee4d90ac5102b55c92b4f54f159a8cfd6f6baec95a5ea4a724dd2f619af03)
(br 151
(br 188 (k 5 6 0x55496aaabd2e26b96d466ab652cb7d0852c576aa9af59) (k 8 15 0x14dbda32bb1926b98aafd2d0305edfd555c57612a8c952b12f5ae2e74d2c67227eff35c2d561baacb3164dbc2ec91b5d2b5e89cdbe9a16a4aa6d1950d6215e9b50d1931593b529650e625968aa7eacaaab26b846aaa8cd36ca40959256c49aeafa33655884ea54b531593a112d05ed3545b9aa69babd43b7b0e564c95969659607972ca6b84da325496662aecd75e9553a84da33655884da3365315938d2de26295abcfe52d2d53d764c60783))
(br 127 (br 100 (k 5 9 0x4dd234ac5353d595595195e85cfc28e7e5793f4dccebb) (br 166 (k 5 11 0x4c4216b5d8d76aa9af3f53c58d4b5d9739fcad230bb35e7e91a6252e56bd) (br 94 (k 4 6 0xa931495d4d0b1475f2deabafa525314deb323) (br 178 (k 2 3 0x1714655f) (br 172 (k 5 15 0x12b4a90a9b285514cae2bb146d727295afcd12e4a2a2aaab349ba7ec5) (k 2 3 0x15f48c95)))))) (br 145 (k 7 15 0x1492deab972a7a930b27aa4c64a929e9b972c550d7d2a2a79515259598a6e6297aa1d64544b19770b2f662a494f9ea874d0b2b34a957ade254652f4cd2d5761d585254b581955594922bd6f40ca659475614ba35c752d5460f245cc53750d0ab113750cc557aae334c35da06c9) (k 6 9 0x2965cd64c95346d95e5d8992f55932697311592f565a5cb458d9f61d7b579592f54d24cc95dcac2055f5ad7a28caf648cd2e55fac9595f69b3f)))))
(br 151
(br 71
(k 5 9 0x119324c30c9554d7b796faba074d2de6ba562caa296aaf6489b234a950e9681cc49593981992cf)
(br 66
(k 5 10 0xb2aed554e462b5d33592faaa8976b946bd1766b8539af6f4cd347f94729)
(br 61
(k 6 12 0xb5539420bd362692a598b394b2494af339192d70ea9c8b6a349b2a543314a79fe4fedb29649ae99)
(br 56
(k 6 12 0x4b966b1167292f41d5834a656315799c85b6b2a6aca9b2a466b15434a576246b2dec67db54d27ea5ca55f27e91b15ae99)
(br 51
(k 6 14 0x166c9204bd176678c5286b6a6e9b586de4df562de9b12a629bf4225537cba64255324e98a48d3133d7b8d2ae4c6062cd478313b3fe7e4b946818c55999f290a92b36d57c6312a68a347f3153379)
(br 46 (k 5 8 0x955e41a2995491a8cd946497aa691aa1d146b99ac5) (br 76 (br 107 (k 5 9 0x13f5bc4fd4db7acb7b4a4368be4b8c367a9b6d15e51d7c9fa46c5) (br 100 (k 4 8 0x12a5aa6cb6b068d12aa950cc50ff9f99f29) (br 149 (k 3 4 0xbd26f5953529) (br 156 (k 3 4 0x1d5290f579) (br 93 (k 5 15 0x1e48d4a88d328ea5ab6e53736aaa6c535552d5367f0952d6b25eaa46199ac550d29) (k 0 0 0x0)))))) (k 5 7 0x24659b2459ac45992e2cd76bd2c26ba737916729))))))))
(br 156
(br 71
(k 6 10 0x994690a66d648a8a35a8b51f6164eb24ac85a91b1564bfc3242bd46b58a92e4293a67ca442e76819152d6574d)
(br 66
(k 6 11 0x234cd2d67620d138592b4f441c2e9a11a89c554d50efa99204a694d4593ab118a168824e8aa348fa1733f534b322c552754729)
(br 61
(k 7 13 0x19e8aced5f16f9dace1476d20ca7afdc48a8fa5aa177d11a14e41c55552d47d4c8aaa8a99668c9234b362d648a90bbe93f2263ec54cdac89db8bfc958c5466762d4c52e6174d2769595fa58acdb45ad7d0b9fa862d4655553a30cd744d8b29)
(br 56 (k 5 11 0x5199eb52744551a13295c55455559a62866c55317fd6414f152d5325893a62d3428d6a4e98b29) (br 51 (k 6 15 0xb1a0629f155beaebe8a39fced5316a0d1c2f56cbb1ac1db56f27642eae62c4d374cd648a889c56b2b892e2bf595c662ff0b53462a28946368a34b8c55999f292165b4835248a96a4e98a85ced334d) (br 46 (k 5 9 0x589766798e6185544c54152539af598ab34a6a52c5) (br 41 (k 6 11 0x13b276ff05aa66767fdc5532daa1a164fdff5916a454b351a87290a39d8ff9fa522d4d72e6168cd3461a26c5085a7641a6e99ac992cd) (br 148 (k 4 12 0x89d8d3f2bc8d8aa9a59a8cc527543) (br 166 (k 4 7 0x10b2d685cec9d314455452d49d42e76a3) (br 172 (k 6 15 0x8aa3414e89906a12262a5aa86858fa99022a8a5ac2d32cd11a59b145aac4264c98a89fc550b9899aff) (k 6 10 0x16d20cb9afdc4274b5514c50a3b88a72256a62c55933b055d93152d6777d54c2d4a18a8da44a62276e2ff)))))))))))
(k 6 13 0x15e5daf6192a8dc6ae58afb234fc58d7c1733f4c6175924681d345bd232df4d42d924fcec918c32be7f29)))))))
(br 129
(br 151
(br 137 (k 6 13 0x4e55d16f24d4733853e4d163c96957535ccacc2547922ed29709ada673a128ab89539aa86aea733115a5b5359caba324f2cf1114e59eb7888a529c91acfaeaae9d) (k 8 15 0xa390eb2c45492f4a5a8a9f89a9e431155769c9351629a9e45548851cbb2f892929429b2538b33d649ca934f15a2cd6f52c56cfccf948aca6e56166a5ca4975bd3f535233b192958ea9ca964e56d4ec46d15992f4ce244c94ad394a54b19f3b4e89589664d655f4d4acdb4b694e67adf3b9fb0c26f474f68ab692b32511246bcc95354f6b255523a4b3464aca4fe529297561e225d5294fcfe27f295951a54cb8d2d571933f2a6a5aae9fd1d3d9a94561cb7d2c9e9654f56f4dcfe8731))
(br 78
(br 137 (k 5 9 0x297114d53913b67939444a35de8e9b947598a1d1d2f29) (k 7 15 0x10729a58a57394dc46551569bf3527aa199a2ce5cd3ccd95c44193195460e245450c59b99553d659eb349ba8ab988895c45492f488b35bf2314b9da6aa2aa2172a698745888c0aaea8cd5459cc9451cdb838db8886193f2a8c3438712c487348fa48c1c992b418adb48e0eb90dbaf98a9ac944b99f439d92523c24e7ebba7691a8e9ec1c51e0e91a8daf29))
(br 137
(k 7 15 0x175584ad06797e6737f0eb18d0a8561bace452da150b0257ec2b3852efedd947474f553888b1b3d4b25e8650dbe454cf151bf96d50d7f19d5167d1cbf9c8df116a8ce51150e6f292ae111678bd33edf63a389bc46da50d379c9be4a5594e4dfa88df63d4319e33e87479acc49d94351535546be546af25)
(br 97
(br 146 (k 5 7 0x14db6929536be3354b2fe6b3f111314bdba99cac9b688a6a4ae4751) (br 156 (k 6 12 0x53a6e215155560e325332908f5f9629ecac2c69a64c653527e8ca629aa8b11132c5051cfd3794a56988b1ca4aab5) (br 81 (k 5 9 0x48d294c4674dc1933b2fd739f93f98a6e2fe4707) (k 7 15 0x2a3591519d95119e8e9b87157cc5625519fca44a67e3384aca6a331064cfd4794c645bec6338b1a8c8c9596391a6e4f54b515294d537a8894b2a55dfc55dac948cfc99ec94c1c94a667e2fcdb17e5db34cf110aa9faa22d4f6339635449715357d8994aa288a769ba333f19e0e0cf0747862891516235157d334d))))
(br 107
(k 8 15 0x26a949510a63d87647ca494cc519a6ab48c83d92e56a6f399489f2fe46a32561375f0bfb0b02c59d8bba8aacd44a8b16462b694a733f159b4aab519ac94ac89b22c2c6b2a8d1c5f254b995aa61925ecec9da933d4fe3257cc5929632b2bb8b1b195158f061636d58d77add1c2fd594f67f530a3b3d1e22c834b8bd315365f8c92fd473b1314a8b95f94d51d5158a7b2b9489da7aa2c657b3145f99ea7d4647070952c4a394a8a9ea622c6acca535514b5ab7252521062bcd59e4ccc67ea78a8b3ec8b06b3a544967e9aa62bf2a298a4a9ab3439926b12633d958496aebfcfd5b23c8928d319b89f9625c93e6793d5fd457b15b1919a5fb164711)
(br 102
(br 136 (k 7 15 0x1925daa74556467a7a57cc5545774967f2b25614758d5667cfca5cae6a0b929d9f6361c28cabd399f3fa1cc42b6a9cc54f5754551d6f4f67ea1aa295c6454a4a1367914e5fda57da8a624c46a9633d8c89936d8b23) (k 7 13 0x26e5db553f584ad0c92b6769fc955126a0adcfd3764cd64b311632b65e95b6aa7b3f1574feb7439ac646a902648a8a9ecf5dd1929ea2ab3150c96fcc66b2b145545359595117b3550e6237cc92f4b115753d634fe6ad541e334718a2d5625e99208353af4812649ab25be26b3154507264b15689ed445ecd4aaaa3196a8aba7f353164b23))
(br 92
(br 148 (br 152 (k 6 12 0x2c4bf52cdb1754a97a568e22543ca7eb14296b07286a31354657a5ab7ca3a96aec445455a8397725) (br 177 (k 6 10 0x12b54686d55d46dce44fd365465668c443c895a8569235aa5e9514a98b0712351cdb6aa86166cf29d6714edb2fe0f3b) (br 182 (k 5 7 0x2e2958d1a3a77512a33914314258dd539346b33f) (k 7 15 0x52c5756f9d99cb49e450d36cf98a9a991346773f123959231e5222beb7cdd91273675cc9f9a34349536439372b7074e5439dd445466e57e7ea4a6a41d4b496778b14b50d23a8b0e4e57f1ecbd4ae7e27f07495432cf399de0492a86838a3a6b5152c959bea3cfeb377)))) (br 146 (k 5 11 0x2a335594bb2c4bd4e426b5195d652327298cec555a5314b588a7745) (k 7 15 0x52d47297435b423451ac833ea2bca87599aa72988df4e68a22331355554d545a38d54e6772b52451e625e9aa4455f2f67e51d45959311472fcdb6ace6761628889fcc54f5c53baddd4db51e6b1923283a6221d3f4aca7aaea9a8f3188888a149558949465aa2c74f5453f1aaadd5e6b23)))
(br 152
(br 67
(k 6 12 0x15752d3b53d3714b94ab29aa233f2868caa28a850eeec5ae641d1137ec73f52c52e7ecf94647cde522733f4dd4f9da469b)
(br 62
(k 6 13 0x17558536a6ca51528d3949426cd183a351122208f37cbf4dd8e5292817f2924942928ea5ea6e7f4328a8a8df27f6d6453719)
(br 57
(k 5 10 0x166588c92c49f2457e67a54852f41b6c92f4bf2a8d13c916b5)
(br 52 (k 5 9 0xbf0831c4955697ec7324d11be50d5a469074957a2548d2f58e1be49a55255f9a29b) (br 47 (k 5 10 0x20e3da4a6fb241b69b839bebd0a3aa2954da645ea148d28e2fcdfb6a6ab5) (br 42 (k 6 12 0x1115fa3456ab25997ebd1925ea5436d5a46892ab4a32a58e5993f5b5355a89528d762557e689072fd7a9b) (br 37 (k 5 10 0xb3284c92ecd12fc5b622a1a729284f8febb8391e325116f97e9b) (br 32 (k 5 11 0x2c4599462657655899549629b09b839be92af4851374945ea4b512a5354dab49aadab5) (br 27 (k 6 14 0x444a337c855392a92afcb32ecc934492af429cab3442f9f8d13f8671ec854f8255925ea8d7e27e5697e4ab25be9b) (br 77 (k 6 15 0x4c926a7a549f0db9aa321fc9f37d2a2ec7f36c56b7ceac92142ee7ea793e8d2ac2ee7ea788b2ad3e6fad48f09f4a90a46b1c1bc9f23e0e92af441b4420e99122a337d2aa48c94e64abf) (k 3 4 0x9526a92ceca8a874f)))))))))))
(k 7 15 0xa396241b54b692aa494e56a87354dc9f92e1b651d7cbf575514fe0e41c2facc972b6c21c48329e72a1ca49c895598956394e254a75fcac4f98ea789f4fcbf6a8bf53e0f2306767d7e1e48b1fcb3afa7e2b259b26df25)))))))))
(br 138
(br 111
(br 137 (k 6 15 0x272bf992b1cd50b29292a8a9ed7c98bfc2c2b5aeb639aa8aaa8c50d61b8b528cd42649b5f94663d5e5ac2cff9ca7a96d3d571395255594a624c5499acdc949a28594f29f59524c94de6b23) (br 127 (k 6 12 0x1295153d4c52d161345534e66a46662968a394cfc146a9ab33f9a88728cdb98931968a394c2c28e5298cdc12240943356257bac8c54689fa5b5985a324fca34de5323) (k 7 15 0x41d0b13d8ca5212da7a7f35161a7b1589acc8d3725aa7864ce6321614c9aa5ed6519958a1584bd13dd1ae6a9cacb0ab33f5266a9b89fcd5491925e9ab1931646cd04a6c7475ad36a7894d1e3216a5d97e5597b6324cb19277309b21caf5185697f633192656c37d8f273f0bf9fd4cb1ae74f8594f2ae15f57a9a8aa7cd459b4641aa7472a66dca65619b632f55b09fd8d9a28f636dab73526b534a66f31)))
(br 146
(k 8 14 0x1594a5130899ae959873fa2daba59495e5814a4a3a73315dd459f89da569b30d8e2272916730f7f9daaa95d65535351757d7c9490a6388bd6565669aa1936565472599a3b542af3b44daac4ce4122992c463b567683a5759534639764c4d79faf7294ddb4b78a1a5aae2af3b5a56152539157ac9875d67347898c92f68a276d51876652d2bf2251c69206c2c08cf2bc57a856359669236b89b27cdb35c589926697ac3abc97129a5a8c61d4b4b68e8ba6ec726e8baee630b0aca656953542143136a91327e50a45b194a92204d5c0830d335953529356c2c5)
(br 106
(br 137 (k 7 13 0x56d2355ca3a4631aaebf0a9b1accab0a3a9e3fce442d85575f83fa2d2d18f98a5a9aafd4628c871167d1cd674b26a9ba7a9482cd6db7d1d3755e6228e9bcd52307328e8eaba6e9acc4ce2eb352e252d3785a6b312eb29d592929731cc9494ed3d26a58ce537047c2ca326e8e9aa6f3155d2345959525394c65ac7) (br 127 (k 6 12 0x52697352972d18f3126a968a71c5494c6962feae106a4a8d7363ced071366287b24d4e25a51e62a75198f3f1399694b4fe63370a33353d2c5766399d5fa3323) (br 102 (br 95 (k 4 7 0x26248d245f142919263989151976a7) (br 83 (k 6 13 0x122219069703da0e8b9da2e27907276839fd062b4834ad2f3f24c063afd8c15a7f98d2d6f4b45ecfe762b62ea31359fa3323232bb) (br 80 (k 3 3 0xad152c718eab) (k 6 15 0x20e9da4683273b5272af9238ce443fd6c98cdc2a6a5a9f311539fa9667cb61695a929b898cde6a4fd4f33e765251991a6c26d76519b68909b51a2e8f)))) (k 7 15 0x5fa8c5890e5f9473f14e38a929ba534b0a350922c70e25394229c7f5f8711568329cdb31c6b2fc324bb2849a4194ea34d835a6cdb2fcb312e932f86d98e358649348329d469b3485d98e51a6ce60a39da569ba7e4dd6d41d6194a6c1acdb4d97f0b464fa2fc324db9d93f5866a20d3785a6d0f31))))
(br 131
(br 148
(br 189 (k 5 8 0x58ca3abeb7a16a353c66d0b51cfc9bab6a7a2e17ea39f86728d76c3) (br 183 (k 5 8 0x989874742d5b17ec89ae7f8adb12a361cfcb1a9f3715330e7ea7a6eaf) (br 93 (br 195 (k 0 0 0x0) (br 201 (k 3 5 0xaca173f18a85cdd2b) (br 149 (k 0 0 0x0) (br 155 (k 0 0 0x0) (k 5 15 0xc50c55b5ff3f2baaaa9b8b60c499475b26caf564c34c54f1fea792659c2d17))))) (k 7 11 0x29cb330c58b065f963b3ab20954198763cf95959c61a7e4cac7262b33b4ad4f1873fc3abc34562c3ab2b39b69727e2cf3f4da9e29ca3afdfe2c4b5345ae11b6d57c9fa9f1926d8653cc594285cff2627f0b26ca7c655ea3))))
(br 166 (k 4 6 0x5c4b13449d8936b986b0cad37) (br 100 (k 7 13 0xc35753d4ecb1aae28c79a5b0e17a59c2c9b578d8a72baa34b53345995f0b9f8a32b28597657cfd521542fc9fb1ade2c99cac9e49ca8e2de85d8d474e6b2b2cfd87afcc44e53d4dd314fd4b5793151cc35dcac9ca7610e9d92a5ea8d899f84e4ad9d97b3f5797719) (k 7 15 0xff30e8e8ba772d5852b11a2be17310a398a575f2ae2be771909fd7e62bd93b555498cd944eca9abf3127719b8df452e769ea724b6c22bc9b5085395acd35cc318642d9a56cb5621766b99e61a34ad0d72b4b69b69985b3428d625f966679875f98d642e262d1d2b25a62c5d3b57eb21674b1473f2e2b59b65c561bec2e620e22e95abbd1d4f2ae9fcc56525a9fcee32bd))))
(br 156
(br 81 (br 102 (k 7 13 0x2b48f2a4912fc4da321c4b52b4a1244759a8430eb35beac41565d9c4afd6d4920d139aa6e8113558d6416a56dc4224adb8a84914fcb16c66a44d3745d0b16ab6dc6622ae63cecc4a6b3f8cb2426eb215285cc59299) (br 90 (k 6 14 0x2fec6b7aae61ced132265daae67187170b3ced4f52cff42d139aabc56e6b3f1861f46994cdcab959b18ce45c85d655e9fcc43896268a632d) (br 66 (k 3 4 0x17e639168d) (k 7 15 0x9a9425c51998b24bf344bb142b109b204db27d5e548af22c43cfd2d23c244a157a6d8e244c75884dabca92c5ae1343b1fea744d315f8c92a4b1244d71646395ea1618554b5768d0c7509315f85551457a3230cc4bb2fd5a7517e142a92645dac43fcb16397e61d351a7d)))) (br 71 (k 5 7 0x53ab5174b186688fa3fd9a4c4913455aaf11a5989ac4d5ac7) (br 66 (k 4 8 0x11394d8446cc4d12c54d0a14c51a3a962ad) (br 61 (k 6 12 0x16a6798e44ceb351a4468ea63ca4988fe63b2451cff44c63c2e62958c52c250a34b594842d133fd5e9f98e3fd13becc52964a9a99) (k 8 15 0x42ca91f45fa34c51062bd66386c9a6ebdb1c5792e5f9674b89ab462857acc4698b1356974548bb186a120c8926d8946864c2ca96698a31c9dd6c2debf459364d4ff5797f53d4763c4c85cdd5a5315a25a98a66b2be9310fe5898e9fb12ad64937a686da0ca79ad5c58c5341926618b1234a92cc66962a6a657639853a26b12344698aa6a652e63dac44e6a2fc751a6525c457a8451185922e331624b095b65d135b6625b65759113b0ae268ca54d4c99c5d98e419125994e3e90b5f4aca6ca7669a262866dc5611a5452846d82d1a4919aa3411a5ac2e62a6a649aadea591363a7e31b0b18f7146662c917663a5a4dd7f45ac46d9133fcd7bf851d8ebd92eb1c4cdb33ca55a71)))))
(k 6 10 0x1592b3234f49aa7a2c6568cb5cb08959fa8ea5a7aff0d1284c92c6325c579345819a8af31d3f35e573b4dc4fd5551d377f9910a338d84b114658b45af29))))))
(br 150
(br 88
(br 106
(br 137 (k 3 5 0x19e54966c7166a3) (br 102 (k 6 15 0x28639aa649a464caecdb2aca327e7fab6bfa4a9ba0e67ab491a0e6782b59e378febb1173f2acdb28d368309b4b8be83a3c4592249932264914ba9626546a71465e9b6b9) (k 7 14 0x1fcbf29ca92722b2cf2cc912d52ea594617a22d9e9728ea1aa695a1650e46bb28e85a32a1cfc85a229da46a398a6c559260f240b3c9f2ac931064facd2ea58e626c716c4a5d441b536a8a32598860fcc442cab1c56d247514d4da98d65760eb3151ae40e68392691a6c4392691ae57648d4628cb96d9235f98eff)))
(br 81
(k 7 14 0xba9d56549498a221465e928979d4b54944f23071668d1122ad1966a122adaa90b26e4a2b4ea1d485c957a4683bb5c8f27c6b93ed129d6a9715a5d9ae2cacd234bb0e224af45eab4b28a2b93a8b2b348d30cbb2f46691a5ea5c270fa48ab245aa8d7344a75a93b5450b92c1c9892f8993a494bd4d572b3)
(br 71
(k 6 12 0xb3222978dba1a26345661a2b330cd7a58b316757bd84ec949519e619d4b5b78ad1d5554d467986952d6c697262598b39a92a92b1c25e2292a5e12a92a0c9b50cc324e0eaf)
(br 86
(br 99 (k 5 10 0x25343554262cd2e6868cd945ca2691cd4a1a468999e95226a1c94b3) (br 69 (k 4 6 0x42d510bb2ad9a7519b3512295) (br 93 (k 5 10 0x6b8da75554bd1153517a544bdacc9420836d6572488754655107e621b4977fa54b3) (k 6 15 0x50c53cffa1a265985319e4f9b68344c932cf265945c9669549475b79354947521849b5d4f44cff2e6f69704bd5eca3366a25d5d4ad8c5996c539b65f9674b))))
(br 131
(br 46
(k 3 5 0x711ae598754ca5525)
(br 41
(k 5 9 0x652fcb334466966334ea712f4988e25ca54a8c9424d2330d363b92a5f9a2b5)
(br 36 (k 5 12 0x61926af10654a16a192659cfc59d2c5995ea593c1c55ea59cc2659a469fc8b) (br 31 (k 5 12 0x2ecdb0952e4bfb19cc334cf2e4ea5e92a92a0cb198c31e0c26cb95db0cb3) (br 21 (k 5 9 0x106af36cc352c9292a3fcfc2bd2a4f972bb22cb3) (br 16 (k 5 13 0x12641986af0599c52a5e91a0b338a6288aea95496b24899a5caec5a8714a926599a28b) (br 11 (k 6 12 0x33eae5f97259aec59dbc2d577632ca0e2bb4a96a92cfc33576730cdaa8cd116ca1cc714a96a92abc688e2499668b) (br 6 (k 5 10 0xea711765791608e4b966bb38a558519b252f42be4661926b5) (br 146 (k 4 5 0x61db50b2467f262c4ab351) (k 7 15 0x274b29d4334e2594eac2ec4262a8dc5654a45d95e45ec53295362a89b194ad4388a8d94eac28ace85bd4a96b891954a9a39d13a2f5292e4b33a8bd4a9295add4594b32fceac28a7aa96b610619c4914a8bf2cccf2e4ea4e82e4ea71669515ac44564cdaa8c324d6b39))))))))))
(k 7 15 0xcd1594a536b51314a96a48d312cce22cc42254b5262ada7e4c4b991966711593f31c66a6357248953445d99a639a25c9c45c93249a18988e2954d47d19eb5342de9329899ecd1f8598e25ca55350d138ad4389a25cb34a60e2954d4bb1127e9196613659aec1d52e67a464db5c914ccbc6693a4fc9fdb58922351272a4d0c4e99ac497b0b4c89d2f4bb25))))))
(br 106
(br 137
(k 6 9 0x48d312169aacc33cb348e224889cb0eb1d0d6d98b1c2fca750e6228c8b59d2c5850698961217319c850dfe9bcc55adf)
(br 127
(br 145 (k 4 7 0x14950d6f4ecc1a76a4d84527063a97a9dd4531) (br 131 (k 5 11 0x85b7d570a7419b64fc8b4ec834f8a7631ccc1a4c6fd0cbf) (k 7 15 0xc788a332b17e37d7b31e56978df4466e4bca736cbf31d51368f769146c3ade09717d374d972db29ca35a8dbab97e217374ad7615a9dd0d2b63cc4a484194f5909153b356d526c228d534654398842ec649a86a9a1e233f)))
(br 102
(br 83 (k 5 10 0x24d5a2c88b41976710bb5b6a29ca62512b29898454851ab4bb4ac44499565c97e91) (br 95 (k 6 13 0x9517cb985936b6a33314d45cd4427e91912bb4d97a5a946810ab4a90251a725a95b1108941ece91) (br 92 (k 6 9 0x12e519119faac4d95610681445314b84ac44819fb3c83ab691946db08725e22488c20536792e438de9b2d502bb) (br 74 (br 94 (k 2 3 0xcf1bcab) (br 84 (k 3 5 0x4db1c9333cab) (k 6 15 0x244894d89b1c4b2a590e445711c46321d0249898a5e9b52d32bb37cdb15a4cb1c24d5aa309733d5aab))) (k 7 14 0x19ebd31c4d0cf4bd76992ac4dd8ea91323c8b2b526250d531372324ce231ca3bfa4a9bab422d5a6f9b615a99639022b4db489462b4915583d90ec724cab5497a830915d897aecc75e96a24cdf28ccf56a242b4bd639468f)))))
(br 92 (br 157 (k 3 5 0x91a62a352c466633f) (br 167 (k 6 14 0x48c9ba5697a47112a497ab25f9592fea2bb2724e6223996bb152d3f09252ea29726e48e22a327e4ba4531) (k 7 15 0x4bc2ce6e21e0e5fa564d64697aec9aa5e48ea22c6adcdd534ad0b48d2f4e622df16683ab74b2b691a8c51afa5f589316233f27e9b9374ad3f88951b290b4ad51acaa652cdb28e8e28e4628cdb25e2f31))) (br 152 (br 67 (k 4 7 0x2729b9fa6f0b1b62eced17) (br 77 (br 145 (k 3 4 0x4ad632a50b) (k 6 15 0x2969e97e51d1c42e8f7d05eb6d832ed4b4f4a32fe8f7127e4f4db2fe8f6516360cab33e17590d75314e559665f99e5a953111b63597ea5a7e2fd473b)) (k 3 4 0x36ca72f4bf))) (k 3 6 0x9799e9731ca31233f))))))
(br 136
(br 70
(k 8 14 0x29eb9344d728cc30c32e62630e2e859474ac61a2717bb8a33fd4342d474af0a972e28b93229eb918a85aa359ada2417d06a9946618628746f97c8b558b1a8aab3a8c358ca320c7fd0cc542d3228eff35d4f5665253d4558c6bd662f3f18a1725a98aaf36e9e58d43a294615a62aecb512641ae451a86bf7f96328dae28c732bcbb61c1ca3aa231cb8b068bab6b9a288ba52b956c21d729ba792b2ed8615aaf28cc75fcdf28b638993f6bc8c2b4ca228a92fcb2ae4bb119568945ca33753a8c72e45f972750b93ab534517c5d98e8b4a89fa970b65d6b31)
(br 90
(br 154 (k 5 9 0x7f9ae61b7a691295469e6b8752b4d7899feb92a256e8f451ae1d4814b90b51d179f99ecd) (k 8 15 0x5ed8a85aa3590614c8f240b34a18712061745217310b933455a6ef64dc5fcfc5fd1c60d295c9455d99b4b8584d91ecd224bb2fcaa955b8abab9a18a5976b90bb20d145870adaa96cda8889d145f95e55936cd2e58a751726195142e5605a679c8cd26c12a7162b0cb95d84a9529918a85914629a5ae4feb45189b5dd5a4f89b9c89fa59a90e2248c254b34aeaa2b917156e8654cc4ea1d45191ed71466faec5a1be69334b95647242c1c4ea4ab3559287312286293f5918acd2a53119b4330b514c95953ca794e61aec9f40df48392b4f6ea4f58d5dd4b0694a92b5ca269b1134da967fbd894cfc3aa8e5693ea30e24dabc66aee8635cb33455b19abe85a514ff35d313aae498a86a2afa2285a2ee969544e1795))
(br 98
(br 76 (k 6 12 0x7327e6fd8c91a0f8b14eb79be5fddd4f20f6d09350e0e9fbfc334732449b3a8adb2967451232cd8ea59bf130679f8955db0c5594e255769f93ed7) (br 111 (k 5 9 0x24c57a7c9fa9e83a5e91a268710f831b10a4711a5723a95329) (br 86 (k 5 9 0x15109766d95352ec4d95e5d8a230952152974fd2341d9a75054a1c7527d5e3358e69) (k 7 15 0x2deaf22c6193ebb12961a873f172336f2929a231cdb2ec9f2ac57accb9224ea2047215e812cca7228669564eabc5593a549173f31cd210e66a26a92244f98e9d289c458c4fdbd5e25c8941cb3a585cab329273179f93f60d232cd8e7b))))
(br 102
(br 154
(k 6 12 0x4bd4b37c1a8a244d17b4b7a21d17d791756f4242f26c28c3bba5c7f97956d47cab7256d655e74e56e2f3f06127457aa41052a54ae4ea228a92884195eb9274a930cbb2fd02cf)
(br 146 (k 4 8 0x33d36bb2a298ada85a8747296a1a7f2b27ed7) (br 74 (br 64 (k 2 3 0x26f2b69) (k 7 15 0x67aed2b13637b5c28ca92ad3683165654b2904aa594c3a90f60a86aad029266dae696351d5b53ca3a9eadaf33f52d45ca8a2b5d2bda8c4d0d6d544a9183a895230da42e552b6cc6ca5b57b312bc94798ad30b466ea751762f9cd0be3d92f6505f1ec97b2ed45cdd4ea0f64bd95a5beb5a390615697e5d9461c50b2ca31ed2a2d0d514c91444c9f9bf771bcc752f2a35f6a6574a466ea69)) (br 162 (br 34 (k 5 9 0x1130e3512e22b4c329c91b19774317151d5a5d9ae5fc2c5693b19) (k 6 15 0x5d35c6919e2e971ca8d2ad2448116544d3756c63dfd5a0dba1a16a8ab6e2a38adab4815d9222b491478a931cdb5c9135f8af2ec99244b91ddae75)) (br 58 (br 194 (k 4 9 0x10b1fc9b544b920441aa456852991524893375) (k 6 15 0xbb23cbf15263ae454a8e099639b7432630b2a551568ad205762b51e6b97e18e512f3315cd945f91e6b8a936d7244ca1a96bcaceada9e52e26ad23cd72fc31d0728ae6cb95)) (k 4 7 0x1c4491e47d15a618fa512a481))))))
(br 78 (k 7 14 0x136cf29cd10ada2afc59579655753a9191a4894a8d19a8c4a6accae39534525254c4b0667a2eb8aa235a2ae448d8e0ea8724d722cd235f84db1cdf67c4cb18834ac914e58e515639fa9652d3951b0c5393f0eb075c93f5a58e41d7eff) (br 62 (k 6 12 0x59c8b5f45d91e5c97e750af6797e65113a1937251861047135c5f1ae6d1ec85a26b30a95797e5db3cc34c85d1d48ca057295) (br 58 (k 7 15 0xab5bc7f1fe48956bb35cbf33c27c15aac7f6f88cb7c7f23d5e26d0b23caf2cd8e156df5d89b51844d121ae25295482ed5dde90531008872acbb488df23ca322502b90bb4d95210471a28c733cbf988bf7f85f99f55898bb6ba6444d4527eff27254cc58e33d666b9134957e2bcd74c5761b649d2c2bca320d07c4b32288e2a922698ce4a5aed72ad) (br 86 (k 7 15 0xb386a25d2b9519f255145c9a25f967352fa2e4bf15ecfb38c745aa259c8b5468a2a2b9514b31ae89b3c545721519e559a8c7344cf3291310e5599f0b50e4a5d0b92fe6a262956153517230d14899af252e8e44387fa628727d8e6b9a231d9e33d764506a21d2527cab63898b1d9e5988b545355d9445d85f8bb1852a8b2272559e1655498a557d54892b1cd12fcbb3fe862444b9774535ea299) (k 7 15 0x26d190b46bdf46fcd46199e30c9a30d2630aa4488bf30dae12e7b23cbb15643b7ca307a10922894c5725d016cf6a5a5d725f891a7c9b2fcab6395e5d84fae4c72fcbb6f8e239059a26cf2ac876f8973d91e5188cb7ca31ed128111428b9b5d818d36bb31c4fafc87988bb2fdfe898bb618a8aecab2fcc31bdae99)))))))))
(br 154
(k 7 12 0xa5ca47f94b2ee537115b5b653612b7490abced0bad95b3467e59951226344b99f99e8d2a230ac275568b333d1f39139465a256d57b094b33d1f2f0ff9c88ca56972cd233882f6b266a27892567119e91966ad11367ab739a89595b4cd26c97c4c9f91e4d95affb082b6b2b90815ca6d4515a2ce73131565d57a56b35a2df)
(br 148
(br 111 (k 5 8 0x6293752ea24dac34f1394dea2b093968c4c50d3783a46314ad186c22b30748ea2ff) (br 131 (br 159 (k 4 7 0x4ec62d642458ac296a35ecb6116ad1) (br 93 (k 5 7 0x1591feacdc4272ff566e28112a5197eacd4497a8761) (k 6 15 0x2aa911725fd44d1584a19ae4f53945d6f4dd4f50ec62558515ac52d7862ce5fa7b63db88ba9e9bd8f3e25459a8d2fc996350d174bf0eaf1865654f3fd5f7b))) (k 6 11 0x53cff58c54b1d4b4fcbb0813456a2cccfaa87527e9962ce49ca3c4fcb35aaaa14fb7af657977234fe86a316d4ed66b09762ed6168eb667a965d5652b44a95a62a449db467f2f)))
(br 178 (br 172 (k 7 11 0x919c4c512a66c1c6f8bad1083a56a254a173118a2f5be988bb611474dd4ba894b4c6c3250bd54ada35d8a5fd6d555a32f14b928c31b4cd8384daf44c906c527ec268a046f9a240899a8899988d12065e8d) (k 6 15 0x51ede66976c9856d1ec69fd0d250ad27cbb91a8e51d3f85b7c929bf6d132a913126561625be2e4d75691328f3192d452f2e2d08a2a89a251dbe97ac213b83ad2715871319)) (br 172 (br 70 (k 6 11 0x3fcbd952b6b120aaa89a3451a2aab2a6525461b15330712a1769937d8a54961b6955c4cbcb096a41d8b39) (br 64 (k 6 14 0x5d3445509a59a260b3839bfc54bd25229c5496fac51b47d145496a295125a8ac24fad44aa8ab0b129290737d2562841e8a6f96a62d8552496a2bd) (br 46 (k 5 7 0x24b612f4952169297b31344328da5e9252452b51) (br 52 (k 6 10 0xc50b5a2a4b5118a4e6a2c4eb41bfc55a58a4aaea92df449662489a39515a92b122bc7331cdf62891b7cad4bc914c5522d48bc96a2bd) (k 8 15 0x15430912c51947d2a292a62952d41a2dac1cdf4bd696292abaa4b7d2da68ac24c52aa296a5b56128f3192b120aa991e420a246f95b7116183a4a56a4441d5a6fb458a2de3296b45314914c55251d452461c5318bc96a2bd0a95ea1616abe9c438af56db89a241d394949296b0b98e5497a725d539b8925b09a2117e2a647922483ded2515a30f074e5255a5a14ca444bd326fdc44cb458a314254c583a737118a3e94566d845acc4d1858ad255450d16292b074e43175a5ec96a2450b54e525a88979bec549555194a8ad47dd6945624a933525262b5ca8c562462db4df49492a45312a492d457a51))))) (k 7 15 0x91dc53b0b7aae5dcc6eb47147b8975614a5aaec2ac2b6dc6628cc1c2e545a885ad4748d69a1dd54598ab41a481263718582b6e2b0d44b7ab685952a8cc64626375262ad131baae68edf16db8ac2d6a3268cbc28f0b50e632504be0e9e9c481b8a4a06992db46fa4a54a64ab90b51dbeb6dc66215b715163395083966714f43895a95695853141726badb4783a5f49b88df496a389))))))))
(br 156
(br 146
(br 106 (k 5 9 0xadb353f28e9ba869fa2f3118ea59532cd29625353167f3b28eabaa656d31459bf13) (k 7 15 0x4ed6d167450df4fe624c47d21cd7263135698b7d1bec08bb1324298ac737cce15635c9b56a64852d4c54582ecc42855532616ad56cb53155e08aa1214c5194b5a884598a992d467ab64c96a62abc2298a3296b5140d64898cd26d132bc508da32d44458caaaa14b5ac93fbeac4ac82c4bfaf98b3f52e7656ccf2cd4789ca428eadaaf3bb08aacfd4bd090b4a70228d536baa242d5156eb252cdf51e2735))
(br 148
(br 106 (k 6 11 0x13f20ccf29d4b14f606a237ca33385fa56b39634f9f93fb68bf2c4dbb18a3cfd4b36e76b9027b1cdf5999f13) (br 98 (k 7 11 0x13752d674bd3d2fcaca969788737e0e6d8acc1ec6b90bf4bd6d25e7e58c85265765bc7b52c83a6aa5d8d5ec325e5f96d9f8bfb1a96d71661865992f3f31d324bcbf36e0f3b097d6d5e11a539b69726cbf6f98e2fcad1bead994b53256713) (br 90 (br 111 (k 5 9 0xbf29617e8126c569a48dacae4326865d8e6324bbb1a5e41c9751bfc689664c97e648931ed9f13) (k 7 15 0x5f94e36c9f26d730714e85d34b329a8399e26d6633cb314dad8be5999f3526c30e0e67ac6c62cc59d8ef6af13542c9b57a5c5f89b9d83d92e9b94ea354dae25c7f1365fa6ea36184db0cd17f8af41d2f1acbf1fe53a8d733f226978c32648b27aa317e7e3fcc335c9fd8c5fa68bf44cb930d664aca74bd2c518a37f89b618838ae59a8d72bb)) (br 66 (k 6 15 0x13b44c2a8faa1194b6b025cda5a505a2a8d2284d119c55488bb2fd36a794b31e764fc338aabb31d72898bb31d4bd2a342754633916639775511a51cd431cd12fdfe33cb10f48d5a57233e26ad) (k 8 15 0x10733cbb19e2d1be5d9b485abe204c9ca9f57d216d8d3467a9a8d1462c74d1766fc1c979473f25dfe17e5ccfcb327f079d897d35072ce9e2ce2604b9c483cab52ff106b1a6e9b53c3ec4c639a4b4a26aaae55a750bf15ec32b4bb37e0e296c32b4bb4b9134ecc3598ad9f994aa8ca9f99244d1a11b2b3fc599ff136f8af22cc729e7fa8edf4794d2cc97518c71fe5ccfca79ae7fd345a57268976328ea971625fab22ab3c4d91789acd5b35)))))
(br 149
(br 158
(k 6 10 0x66ad485514669ae15f5f9895f59d3f7f95f3165e55cd752e2ea71519899a14ecd30ec61ab5f50dffa319a989674fdfe8ba0cb1a8b37)
(br 133 (k 7 15 0x15f630ffb5a76a6cfcc755c57e0c6fa8a628ab31daa2bf635cd4360c49dad538888bb3e6acd132515912e8993499e4994555502648bb31daa9a96331c6a96b3f2bd63590afac9436f98e64d5f4ed4d9f9ac58d5e0deb913a9f324c5136ad23c972bdbe63b6c9f93f31aa649966bf) (br 193 (k 5 9 0xb1ab266a5ebb2a2978c52a551578af544fe4c4b345d2c564b15ed06a1966c719a7fa5edf) (br 198 (k 5 7 0x1fe98c4422aea2e98b5911167ad3352b29d9fed5) (br 203 (k 6 10 0x153889aa44555a89519ab3421b0e54535aba962cd8e31d3a45d3b3fd162d4754d55eb1173ab8af22e965cdbf2f) (br 208 (k 6 12 0xafb2aaa98b1118a316bec4d3571163da969bf93bd1cd47fa62d514d6249942a2232b4a628ff53531565aaaa94d33e6b51) (br 213 (k 6 12 0x19555d3f27ec337c7fa769ad8cb35cc22f855d4c5356b241ee21866ad64d74c69a2c74d57dfe4fe76534cd33e6b51) (br 218 (k 6 15 0x5c436da258a634d2aa5a98b112a649a7eb9ac6d516667ac73514d204b129b115a9113a840a2258ad70a2774d62898962b56a94bd295d16a58d34ace25752b2d5c88d5214c58caaa33d552ce6b51) (k 7 13 0xaf544b9aa34b4fca89265988f3fd2f4b9112b49957859b55519f95320cb350dbea731c2cd161bec5334ad579114d6c65367e565711634d4d6a2bb26a4d59a35535ac935e993f9797ecf2c629ccfaf94d356da35632584d162a6bc92a22974d5a53f33ec626acd564db418af2ed4b4fd2f23d07618a8d5c98d2c5ad5fbcae73f4993b55687bf)))))))))
(br 140
(br 106 (k 7 13 0x9f8bf36e16b91732f027ec6b9325462a2a3a6ab928e5f973319f98f3b26aa985bec73f54e2e2c70b5451154d3553e864c68e4fe5e156a127eb133c63ae3319db344c55b54e76a185c95aa34f4b10b14ed4ecd31cbb5367e4fe5eff) (br 154 (k 6 11 0x88b34b137ca31574fcab9beffadcbd43028ece47d6ec60a7baa8cbf6367eabceca7a9aa2c5cadaa627f6736e763fd4f97d1c7f86fe7d9a3026fa233f45eea45db70b) (br 88 (k 6 13 0xb34442e555668cd2e4a12cd464e8ba478b9568cd4448f172adca9d4aae14ab975535859f9166153a85) (br 100 (k 5 9 0xa1c45611465493a5096615e4d9311459b75569d54520ea295a5d9bec5) (br 184 (k 2 3 0x9db1481) (k 6 15 0x98dd5951a298a2f451a2a8b155519a41d0b56d4d1ff5310b2fbab4aca95a54cbf1537fa9f2f42d43aa94345e8a2ea61b353d36cadd3d4562c444e98a81))))))
(br 139 (br 154 (k 6 10 0x33daf2fb4d0d1a5ac3694fc55d9e5667ea6d444fed24fea3a129a67ad3972a2b4e348991a66913568b944dab0b) (br 151 (k 6 10 0x15e61dbc5aafacaaf2a9226d52be5bd4535513b68bb57d4bcba342be9a5667ec52be589aa62e0c5797662a7f3d) (br 152 (k 6 10 0x21771535111922c962a6a22b511aa696a3a84690c8b694b558a228517e5c511668bf2c4db5ca26d515a88a9b45) (k 6 15 0xafd453d88ad430b115ab4a4ea045a9325995a83b15451d418b118396667dc42de85d653d9f99e8d18a314cfa2b24429075aac4c9986a9d3489a9ad5)))) (br 154 (k 4 6 0x4fc5c557a7adb5b19e5eeb713) (br 137 (br 151 (k 5 9 0x13156eda56552af0b588afab8ab26a91adf13a6f95b37d5ec5) (k 6 15 0x2af6b0b1b55455d5435bc8b638a2b0763ab9635d6974754cbaa8622d6fa5aae57cec5755b9dad6a1aa62b787051e1d7545d2ca2d8e8e9bc2cc2aeb51)) (k 8 15 0x1a35b4c29aa58d5b54d45afcdc638cd2c6c628d731cc388beada2c5c9a25696ad296d6ad8c2e55b5aabe9652c2d545a5abd5331e6f0b0b535545b189edc55313ea9ad55f431feca9aa5e55356e6e64c5ab0b6330b53859852b3952b69eb56873f2ae2b375355872b68dbd945215552b68d166d5b694b61c9d2e55735c9899e39aa659abebe16644da4565770714fba93ad5d6d8a2b69e9664f55b98d7cc55ecff9fcbd51))))))))
(br 127 (k 7 13 0x28d7354c639a25cd7c88a8e2f2a3ab76731a28763addd4adcf66b1911951b26a1aa72f4dc5594b51d63518ac9619e947634182ac63aca7aa594763146c9a1927290b7d65494a522525194a54217c94a9c9ea1749b09a2536a32329666855c467a255613352f4f5194a646106a715d0b2ae86b9a8f2b) (br 102 (k 6 14 0x26a584d19e94731543a4a22a8c8c2ee43a9ccf31caf2fd6351ebf3116324d9350ccf2f5ad9a8bd33e4683864a8f3197c643254744662a2c94a1ae627b595ae4697a8f2b) (k 8 15 0xa16a98a5aa4729253372a291aab3516794aab110d194a232f252a6a869194db1cac2c688c2c5fcc954e17592fd4b94a7a9b894a9b432ce562e42d55f37524a8a545ca8c5ca92bf2933d91d3c4dd3d17285c44ac943c8d84aca7aaaa8f51172a8d245cb2297a4646135bac8d674f632192a6a5eaf46656173113254992d144a9464ad7ec88d525511aca5e17e5da33114d44c956b505fa5e75264cf4ab243a8cf64932ad14e4adb9645193252a51b55360a32fd37294652513685a3311147325362fcbcfa2a7292228cc2c489932f4392b5955907556b2ab29476aa4a5aca494a4a97cd49aa33115c82f4ea4de6a5aca5254ac5ac455f31))))))))
  · exact (br 106
(br 150
(br 152 (br 139 (k 5 7 0x17660a9428d625f92b6dae436d4639aa6cd27313) (br 159 (k 6 15 0xa2b2aad96355539a9c2c1c5b5a73635fd57555534cee22a76b55d7a67b2b47272a396f5e4db5ad473fee25553354f2b3b) (k 6 12 0x8faaea1aed3346c29a9ca86dfa3a3e19b4793a66a9b6ca3a9a26d1319abfa9966c728e9d9fe5caea49d336d8b95f99b2b))) (br 96 (k 6 13 0x5268aff0a3a768ba7cb30848bca52a36c95234368623891b2908451a488be54a2aaab292a6140ae45c8c54a91e53a9489a4ebd) (br 168 (k 7 15 0x58ca38ba9295c9c6f9494ae4e1b729a7949254810df4cd63a4aca94a562ee2f4f266a9cef2a28cdb4acb114ae42e52b4ba9a524bf83bfc4bab63da0ea696956d4d41ee21c8a72e54d2b5622e2ad2246da6cb9172bd534a2cd) (k 8 15 0xbf2f436cd22cc931cedb2717a34adaff0b34d5be9992e36cbf2ec977fa4eb92662b4c72e52e288f61ec8e398a72ecc7448bb83b3444967131fe89a8a2fcbb152b8912ad08589668b32f5722b653a94ff44cbf26a959b614b7d27ebab5b710eb2954ae4549b6cd30d84898c52ccbb33d4a4bc3aafa2684d2e98572b69951ff6d04ab1e76a5153ca93915554d3699887959d89acecc2b914aca88b270b99caaa3ac4ee2810cf50dbe518519bc8124c9fa9ac9a529da6e4e41cc72fdfe20cad8991346c1667256b1cbb29d4a22e9aaecdf0e20ea5c52a8c6f94a20cad27d2e3f9473b0a33aa565697d5dc9c28e7e52a0eff44d721a1329d49d1e4710e252a9c115b663a2e45ca533e6aad2e59ab1))))
(br 154
(br 152 (k 6 12 0xbaa7b4f1749f27a57d4d5053d4beea8f864d6d5327ab4d567e3351329aa9b029ec7ec71b15b8d8bdb2a8f5705da8d4d2f4cd44e3745) (br 127 (k 6 12 0x10b24cbb27d5b4f54727e97a3ea1850b36e2136c727eb92fe7618e5ca8f3fafa9b3927aa38c79cd5c15ac729cbf2ee73452b69f95b2953fb885dd6d3f48cc618e5dd6cb1294ada8f3faf97a2869b1b) (br 137 (k 6 11 0xa38cfc09479794f50563302a0b26eb3313b5255551e67692c66498150666a3d14d589d45e066f98e605175c561184b1c3856adaa1506ea53d4745ec7392b631d4a0f64da8ead4e59f1b) (br 102 (br 156 (k 5 8 0x514bce04450da44d0415ac0a768950dc45c5413254361083569172a53b5390a2145950972b1) (k 7 15 0x29e9da46ad246c951cb0942a0ac612356897631be4a98e5fb252b2eeea5043267775d2961604a117562557b8b0ac0962b0d8caaa8f3bb4cccc0a8264a8e2db616054199d14a794f174899f9415868a2c2b8dd4db276b0eb6b667d3f28a9feb68e6b54325775162a0e9569516662db712c5419ec0c1cc3117562636e2a0871c094d29523b197b1cd2319e91d068b1b)) (k 7 11 0xa15056128ca0a9adb0a12c67251e06a2840d9c95272b136d45162c0903032af3d52cec2857e51856a9b755889cac75a4cc50d15b651539b3a362b4712042b4bd81a669cac4a12c2c68a24697ab6e06764e65eb9)))))
(br 166
(br 129
(k 6 11 0x3e8d3234ac1b4509546d97eda5b4873993d36c3a89250a6cfa26d3d34c9c504a14dd1430672958a0b6d3d93a8aa5282a295115b412c4a19385fc8e762a293325494eca548c5692a50d1e56cd)
(br 141
(k 6 14 0x13912b31cbdb68b6b07520834112a713072aff5dc9c94150d396693695d8c7fa9427ca37f97ab91493057a5258e1cc66b269395c9c9f8a0a54a0966563057b450bf4a4b13352f9592b5c57b31)
(br 156
(k 7 13 0x2cc891b63e99ab9314a991ac293b6b5271b6b95893b49cc219b8531cdb54e622c58227e6faaf3b5b527a09b46152758927c888be1c6daa7859898249e82590a35293b45d9a1b73b5c8b97f95b1b6b9a78b94f55b938db9062e5b6b1544a1b69532c6db5d6637108a2774245cc9d88a5335271b6b9588b92c58349)
(br 169 (k 0 0 0x0) (br 162 (k 4 7 0x59254bd30448db666a56a185999aa1caf0727) (br 147 (br 168 (k 5 10 0xd6ae4cd0956172297a7a66c5ca1a473f1615ca62b68d2617227f893668b368f5b2b) (br 198 (k 6 8 0x15b5fd91162286c252495a0e55d103ea6d63a917138a82588ad50b34598b32f4e24fd624fd63a0942b9) (br 210 (k 6 11 0x163274c12c6c285b73363a485519f0e1b582db2c2d8ae2a0982bd182304cd2ee92c71b666a5f17166b1b0658db68f99b2b) (br 216 (k 6 11 0x3069ea555b22e95b5ab889e91b4918e60a7e959643897246af7aa550c2e672248f5a4af064fd17979b45e9914bd3d9fa2e95a14918db31d1751926cd) (k 7 15 0xc1a3eb68e2ad9724ae64bd1174ff324c44a55b47f33916d859e4d23d699961c58b04a0ae349c193f45e5e6d1363990ea08b33e8d252a742e2ad325b651cbb5ea2e95b34585316b5b6505712c72bc1917252a3cfe5e33371504c19ef543339123f3f17252b05414c4da1b7992549faf4a0d25174ad9a322a0db45eb34a54ef245c6c63c9822e3ad6452947d3d9f8bb27cc98b99147e57bd))))) (k 5 9 0x323234a436d6651a5e9190f3b0a8cee4697b34ff)))))))
(br 158
(br 127 (k 6 10 0x43b1c5264683a62bd0bb97a46c4cfc336e25f8668c6512fdb66386dd4d0e1925697663cfebf3917a58db648e7f27) (k 8 15 0x2ecc950d574e62e948a1cfe5ea0897a53695dd2316250aa33f4dc9c8ba5ea08a3a533f54d3731236215492764e155152c92b6eaaba5f33293279d89da046122ec164531a2a9463a46979633051727349939396f9274ed398192f8d93b4e52f99c4ca88bb284ad58856ac461604d2293271b73941c9f9765ecbc939539fa071726693ceee2266db2f46167281c5d2324f3bdc8ad12f9993f48d496464e71104139b6ab483b8b724cd2764a8497a2e40d422066d8637156ac72a14e56ac51748d8111748e722677156a87122071b15a5d99333262a8c9e82cd))
(br 178
(br 162 (k 7 15 0x204c129235164952a68b91b49f32282a8c0d6745d2aa4df45c92a2c9672068beb6fa3057da4974a9149be9539d12745d034a895a727d5e541409610b551a49521613ea05492a4bb6d1274d8a0ce547326267f8813054a9d14244cb93fc9b548714aab4504511c572988db939fe4c626bd) (k 6 11 0x5a4b9292b4c4d31054df6a695a933912bb3d5c989ff510a595a2698c6c3054154692b8a5727172b194a939414e5532733b4a4712d2a0b03710fa5cd862703))
(br 182
(br 162 (br 148 (k 4 6 0x2e52744c83a27472ea83b6c99a4ec9) (k 7 15 0x11b4e436e72c12d24cf4260af2a107114d44a9a2f31372c889a274c9304a104250a5441d3a51d2a6099231c2972668b3a266de15025689d36ccd54899a36b94c46dc9c54b35135ed04525179392b54e66606366067233499a4e8ba5660af467cb7eacc9a3afedca7385a0af389)) (k 7 13 0x4c52f2265c99a98a0e2e4cd44e9ebd93f332d6ab8b4d253f53e5f272a6948a0ad6cd44cff54d29bd860acebd4ace64fc6c95aa64cd279d92794c0c58a5e409829888999a1026d5c93a56d049fcc552c49515a69339))
(br 186
(br 162 (k 6 15 0x15532419a71a8a62309422e47144ca118652a0ab48d274c512346c89ccca0a2f31be852d04a14c59a25351645413071a9505cb35bd67682c4e14c4a5349) (br 198 (k 4 6 0x9ca068dae5a92829ca3681b12cd) (br 102 (k 6 13 0x9350d2318ea48ad2e4756da57335a49892aa0b13631335e55b9fa9295d5c4fefab8a93512623fe571b1bd2c552c4afaa4ce499aa68da4703) (k 6 15 0x40d1b3fd296244fd5740cc152860aa3034e572bb8a9b193946e264e5fe4fd635451b4e6637d256a7a267fe742e4a530531be9494a73a8d226529fe9d))))
(br 190
(br 162 (br 152 (k 4 6 0x2827fa8ed6cfc6167317) (br 96 (k 4 7 0x539f4a51393eae4ff1fe52a74bd) (br 168 (k 5 9 0x752746695ad6a846458340d17348952f5551c992711724d93a81) (br 80 (k 5 11 0x433927c59b247f8952e4fa2eb0a5499b4119a4ff04ad1924f87d9c95b81) (br 56 (k 1 1 0x113) (k 7 15 0xc54e9921f54a4a8a52747a614ba5e964a92e436d4a2cca7296265c85f9766494a7d2e47a2749a2e4ba44d271734122763644bb5e8b92951a8112744e8244d1a5299a56884274bd2c99a54864c4d02311722728d9f454b368261)))))) (k 7 14 0x8997cc4b09726696189a633319950e6763293572264fe631b0ada8e91cbd9f9f91314a9d33693270cd93aa64ce762e4811c4c1586470316644d8e614c16da0649cdb2c3ad40856b34a749cb9549272c4c1a4ce428e91a62a0b347fa7291cbe7e336e20e2cda498381d4449d3958ac2609274e5035cb5249c60a72b9c089cb62b160561504819859b8d))
(br 194
(k 7 15 0x1272471304cd1b40a525451b5fd2ba0d14b15c8b9988db10e21d2b305b7559391b49dfe5148da0e26bd181a08899b741a29135851ab8e34a3a72648a954591289624fd274ccc1acf51173390c96352a36c952a5724acc950a7345a09272c5395a561517121fe58d46e2cd)
(br 198
(k 7 13 0x3fd5753d3940d132c3276a45893f40d1b5e8c15851ab924e5c85b8105497a51a892746d62206bd12b40ca2a925461526822c58158539c4b342ced6a9251326a2326c212a9b21cb944cb0b027d4093960820782a497b815e44087da497b6127e5cb071217ab93fc3a92a5eb3513a09133065345)
(br 202 (br 102 (br 170 (k 7 15 0xa7324c7548a72148d2e4da35ab95e91b49ce2a48389125caf5712a549ced444bea29ce0434844aa4a2410c999a4eb8d845e91b4a99da494a29ca5648652949529cc95483d90e558ea52aa45caf4a21125114e54b2463412369c9395391e4e52b56972b1) (k 5 8 0x1334e49cda49ce042567154a925ed8454a924ad4541)) (k 7 14 0x4cc9d8b9369c5a5236b127e58ce5615441c5524ad144c56344e3699a066f5139388990495c08b949cff4c6a246d3349f4a3fd2744d0a2c25077ab94c4ff2932744e8abd0b13685c9b489c0aa2549511133fc8244d2742e057a2461ee6698ae4ff49d132822e527a88e250ab68b9d)) (br 206 (k 7 13 0x97acf8115357f033360c4cd27c0c7c97b07511075a63693a0613f3149d4f13bb19f89d3370219b27a8dc46690ad2ad3892d24c6a24eca4408c22745851f4cd7293a2698982bd099ae5272ed2b5e8fa81a08b944c9d23438982bd5265345) (br 102 (k 7 13 0x292c092a2e6a1aa73f27e4eccd0346c99a3681e048da664be4e58d46e355099de52a18e819b40ea8994461568ad2c54e13425ca2309b4755caa4a2aa236d03c086de671218ae298a542244e8caa9208892e4c0af3bd28962bd302b8d26ab41) (br 94 (br 162 (k 3 4 0x304b0983892ab41) (k 6 15 0x2625cb6371305515e40826dc0ac21fe5cacf3f22c98c6c7fa775160495b896994ef45cb52c0e942e5515e682853029d)) (k 5 11 0x1d5679f903459134c636d28d2ae6a37162449ee2d4ac2a8a7450b1345)))))))))))))))
(br 102
(br 154
(br 111
(br 100 (k 5 7 0xa2a744a86d33d5a4db1ca6a628f19ea6a7e98a471b) (br 94 (k 5 12 0x246c2248ba32b61388389eccf25f12a6ae459254a68afc492e42946d11312c4853892aa7) (br 88 (k 5 9 0x29c9d23ca13448da0696a672b18e98a464cd2e9699ead17268952750935697291) (br 52 (k 5 7 0x2727b1234d1b46dc8c389a248a5cb09224b8da8d) (k 8 15 0x3699e918559c841b3d2395a842fcb90e46a4a9c441a56d1079166e262b1242a445685599ead2fc54ae4e22082a4955c98b7148895314ada083dcfc3dd346dc8c7fa5da229e8dcfe6275139d085c98a0e66268e84ea2b467ae4c513b44f0a4a98a8d4f6e21a2b92b495316824504e48a1a90b853153d508834ada2172a68d555164c5215224b44fda23892298d1489a631b1415697262bfcea51172a09224cd1b68818b474af42a11847131228a9a91b451a5d)))))
(br 141
(br 86 (k 6 12 0x33d23117411841c552a0d8444a47313444198a31cd1238c544a7256d3d91a94a0ac268903529747f91e9c8a2156d13a9a444d8e8184f6e2514c5524ab249ca46b1) (br 71 (k 6 13 0xd1284ba238e69ca94508a72e4a1ada2411c5d52a72369134d03a91a529627311c5897539b689540c6731e264e68acf11331) (br 66 (k 5 10 0x2c2989925294358b1c295224f662a0962bd172529623a97ad128eafc0c95) (br 56 (k 6 13 0x174ada7b232544aa24ada6697aaa4e4551ceda2692a1d44d2e8d134898a544d648c951d335ea7a7b) (br 51 (k 5 9 0xea4aa246ba952325e22cc727264a8b3f40eb6226891cd4d25e89ce68e5367a7b) (k 7 15 0x2e439a467b16347ce698b756045ecb512bda4761156678bdb0e2435d4a44a46262892f2732ce97a7f233dd342e552504a231ca550962958154f691a34919d4b168ce4a0862288a550864dd561988756897a4919e4e4c9ad92f4fe669e9232544a936a522546531125285c9a235114c51527518ea51a4a6af4f65d))))))
(br 151 (k 5 10 0x55c53eb6c0a46678ab2e56933e27330548c6a394691bfe7299a633f) (br 156 (k 7 15 0xc728463926692745545c56d13639a2a5152b09b6172af2ada275324639fe3449b5280d51aa1449172848d294754ba8c122a53255a224972b54228da2670754b91225ccf45c224cf22ec2589a2753255a710519a2b99f8755787fd6d47ab8a59984e956ad244a53498e344c7469927b050d62ad638c74cdb628c75689458ba14578a09a2a556d4d2ae99a5d468f) (k 6 12 0xada8f4316156aeca1d5ca295f51caf94548eaeb1a8f4d5e53d56c0ca3a862b972216add0e5b3f0bf2b48f58585b194789a9e53ccf23e8b33)))))
(br 150
(k 7 14 0xa50a55566234471d0aa23912a628914c430b454b716242a868ab4a3529442a8c709520c8ea78e6d15854a6914a5d22e751525c84d94e68ce49cab54d5283a9c4a52b4528eb4daaac42940e52a52b4451d2a52aab31059229a14ad44389a298ac69a2957d2c6c214d4aac2aa94a912c712107389272c4d14c41cd3b38a6255a68712c531156c3551a741d912269b85296e2bd)
(br 162
(br 160 (k 6 10 0x2940a145aea57ab54b3912b548ada26d130a952a54b1b05d1d4955497e5795adf0c491c52c6d0a12295ae4a7214c494b1b2e8cf29448b7ec246e9abd) (br 100 (k 5 9 0x98b7cad55d3946c29caf6f91e5689188250a55318da734d1be524955754240d5d237492f6c389) (br 94 (k 5 8 0x38953a10e25d8ba489a448d318da0e256d117268a45614c5bf4d1be83a36c0ac389) (br 58 (k 3 5 0x3442bda248ac2a5) (br 52 (k 3 7 0x52b45391c5a154561) (br 46 (k 4 6 0xc557431030e855d1095a45) (k 7 15 0x24449104b911a5c98471285510228721887a3ea84790629644261c28a118561528c5294ad688df2b52ba1093a95391c742c8ac389085314a54c4712c8c5294b9ae9420b9c29148529471d08bf2e485314a568891966a251)))))))
(br 170 (k 7 12 0x36cc7344a5162248832ec95b89712c712bd2a231c95b897a2b4854e72a0e371c4b244bd4a6488da157b41199d6a7a978b1326eab493f6a5635dd6d257311a3758d92b46c55cfd69818ad1494fe4656ad248dbfad15bb8a069fcf4c78895a67e6dcbe4e1b531172588835b55b2e68298b4468d26734d) (br 98 (k 5 9 0xf6c740c95344538a72557257b7c81c1c20d1b5849129d5aa523741) (br 174 (k 6 9 0x25f411034e5075297b710fa4ab0a4c52b81825447a0d5a97a942c5bf85938989ff75504c91fe98853ab72ac2a96734d) (br 186 (k 6 12 0x2b498a3646d2a25712c921452a07410ea4a9922c4a513f91a62c725ed18d8ab54523282b3aeeafa869fadb1b4ae06162d115adb45d41324518a756912a51541154244972236b168a16734d) (k 8 15 0x5f48dd049594623e91a7adf41e7e256df938c72e448af531345c9694288723ae3541326361a2a346d41326734d0c9616e2a091b5692719283e142b72a122989a385545a55ec6ca0ae228ea265592e4951deb6a655411c4c2b271ab4cfe9a127509a20b9918e6a12626f984d1c2d3468b0b8946a5446d5ab48b14c5925ea821a248ac258c6c505534c53f4ad678da0f8508356da2a4898c6ca3c2ce49fa0769a68b1d046648340ca756a5e838c72f52b8dd374aa5))))))))
(br 98
(br 154 (k 7 13 0xb3a7a5cd8c549416050aff29a9194a254a5b3d1468b031312931e760b35fabc9529a96dd4dba28a293350e7659d9c29ca14697aa0a5adb4bd7256d692cd2389961504baa444113dbaad26913d9fe04a09035d55c6da27454b5fedf2762968a489fe4eda336d3d4192d14a34923394bc52c6e262454ead) (br 150 (k 7 13 0x13e5595ac15c5611b660a36910d15868a12a979b6c1585715c8899b6c141cad5c5228d0ad5842355a91949a42e491608c1b0a048394d4ed1718edb4bd3d44d823455a2b6e2a50913460e345be2455abd) (br 166 (k 6 11 0x2b5a2309a54132468ae2a0af45515a60a0ea0a949ca362075b344c92f48197aa75f864b7cc141d2a0b99fb7c2b52b51e4ec141d034e5b61a264b7d034e6eb45) (k 8 15 0x4a5715245068a4f60e97975614e42fc952833d44e369ca5e8512364889ac2bda091336e52345515c5414e67adf32a3feb652b4a8994e17b41282489a222691605515057b2924652862598a25eb268aad0ab4ea7a56856a7b454688dcf54ac10c11a2ad28a509833d94ae23253da08c12b57152dd4609be83a3681a72295411613457aa092b64b7c9ea730727a56d235a62653ab49e95a528ada0b068b65192a0a0e0ada0993459ca5e0bda0aca4699294d15be2729393a9491b452269ea95835d17d2953a568c4a8683a15611a2ad5e94341d751a2ad30652505614e4a52b4b36494137c40a830728256da2ad4e4a091a94b067b55))))
(br 150
(br 82
(k 8 15 0x8db453110720cbb4ad0248d8483a3648e2429b910f5271c8564bd1353a1644d4d6bb044589f556762e4c72665798e2e67293b44c8b4a9c8a2d0962c10b29898361b28688e561276ba93bb2ac6fa2c45124431d2ac1c48ae9a2c135c6dae49fa3657b3cbb16751972304b14a853a9b1c5dace9a12f68a5d272ed61097b39b697a2691089906394b9769388ec15e8688a248a5c5ca36610b163972245a33916297aee6aad)
(br 94 (br 154 (k 6 10 0x14d2b491236568ea25d5d0a572b6a8b612ce59cff6f9b6978ff89dc489a8ba112f37d1b5686fa8b674be9ad1) (br 162 (k 6 11 0x2ca8bcc4512a68bb449da369111336da11c8bb1ff651d50228b056116560ac38907fd0d0748863d0cdf41d82c4ca43fd51304d1586ce12aad94e399bf6327f474adb74d) (br 170 (k 7 15 0x151244b48e3b10d4ad3295b4fa48b053125298d8460eb454e53a1262d0903951655b5824a469d0ac38913f46d071136f9468da0fb13886d9fe98d9489decc1ace9f092892764a91338aa268a633d569332c531b0dc4a7892da9a112a348a268dc7526872a244399be755ca6249c5125eb8ac5614c4ab4d) (br 194 (k 5 8 0x20f6153429cfa98b0441cdf27698a4ed12c69a49cff44c899fe914c58295) (br 74 (k 7 13 0xe22e55a60ac446d5a5d85c8925d1726f12e9a692058923683893d1cff56892292a99c449c4dc43e97249da2988b11633116244ae55a408b11c5a1c487d4c5836515a4be9a379b67f982d0902c48b934331b2ed45894d34902c48892b4a4aef89b88b9344ad0839c579b8b43891a23eb06cba5) (k 7 15 0x304b910260aa3951042e55a1f6c260cc5b5262b09a15871260db42c57968561544711b6a9aba95a2f3156883e87122c2d09f531609941125c93d28cc4589f4d156856ac561c48684fa656553160a9a2506538854cfb6db08b9a88d7609a219561534c1988d44c55a11b98ab561329149893156b12b0b6a4c589586da352becc55158483e24ca55)))))) (br 154 (k 6 9 0x2eb295e44ed1346dc5a101aa34894888a30d8459976b695736d4d5c836cc244ae6c2750ea2c2b99fab6a689dae51335c9167966b1) (k 7 15 0x60b12951542e5a2309226085492b912fbc16846dd44c1152609768b2909558451a6d54ae84ab0561949d44a99527cbd93f550b9388c27594b4b712e22e4c7ae9a25157d3fc609d6536507fa4f915ec4da7c5ca6293d3493a267fca52a2a6ae93f95234751951d53f7117298a4e6b9a34daa8d126244cd768849b44db5c9946d9a235cca19573995744d92b4c4aa452ba5c9d49893141ccf5ca56cab1))))
(br 158 (br 153 (k 5 11 0x2634337d0746c89cbc97d4c6fa5e83cec8dc8c6ba269dcd545) (br 147 (k 6 11 0x1aec16c54d0e371143519498d9be30cd76095a304a4b1b415c4937d0c181a2ea4cec4bd43609be5f1415c52a3fd3b30371506aa55e8b51) (br 129 (k 5 8 0x9dc1d1b0be60a76a5514c3182418be304ad53b5caba3713) (br 141 (br 168 (k 3 5 0x35d134c4a0d5545) (k 7 15 0x44a1468963891c498d34c10a9cc44292ab1204d17f8a9529630e66d6958d57883525ae54d494d6262a73134549a2a2cb68bf162ad345fe5284ab1b315798655e266b923a28cca489d204d17fa26304d1a2924689626096d525ae4a68b67)) (k 4 10 0x26a4a93ab4962a89a2ff5145468659ac731))))) (k 7 13 0x2e4ff27650ca37fd9c7fa8f2f1ae59d432eeafc4dbeab8c95554735cadc4e5f331612bd433fece2bd7e59d130d7b3a274399d144cd7f4ff264cf0215a8b04a75549be1a26fbfcd72c345b393133d6223eb2bfc55cdfada3f31978cf152a54c6271b15b4fd5f8da6667c48d3367d72df6d96327458e9e9da66df46e2703))))))
  · exact (br 111
(br 138
(k 8 15 0x13719b3524e89a7a9ba3692dc492a6e9fa04518874899aa1063cad9a9f9139aa9aa39ff3908dcdd2355e26a79ff4112b53d3f8589f9477354c2d4bfafd8e8e4fe8221c630a3538d649d7e6b3129e26eadc6c9acb68253d6f85a462fd3d44d414d6624c5237f98960451d51b6a6e89cc64ed11925190e24651a44bf17e4db2487938a9cdd315054d26f390b72a8d6989594c55ac989ca44ad1b192a48e3274d89e90e6d9472742d4f27a639465099268cfc9ec8dfe2fcadb2253ab4b714e3aaf45f97a5ba245694e4c4a35bb259b19)
(br 150
(br 104 (k 5 11 0x4fae49b44c0a341a257252a4e89c2c21e5293044aa279aca5e98885ab49f89b3c273134d94ac5) (br 136 (br 68 (k 5 8 0x11329431551438eaff0ac9b513c68cf1d492aa2bbab9292ec9f5185dc2c675456ab9) (br 64 (k 4 6 0x314cd28e5c5838590720d9e2a58ab9) (br 60 (k 4 8 0x33455cb56351367a5224b5953d76b9) (br 56 (k 4 7 0x29c932ccbb2165dae4c517329) (k 7 15 0x2564f96ea71fe52aecb33145493e2267514e2b8d63f94683859b52a5792d58d5457616757634b567957634a962ae42148d5cca45db1a518bb4a4cf44cb72e4c55499a591fe66984628c0de55133d293157269))))) (k 7 13 0x15242d1c9e9262ecc72de166058aff10e56e5f272a267a62cd0ff5e5359caca4e6a2334b4ce6e215bb8ce433e8e85a7351308a3d449fc2ce256d51a08992acbd0ad448c248d2bbc8ad28ecb0b1575eb735128eb7af251ecaadaa2bb07f6695243aea5aa26cf98ae441d512a2369045153d415c8a0ae62729)))
(br 102
(k 7 13 0x14b1151c4ae224bd534952b48e8f3f28f4b27f511114668f1b2328894a51d532c6a8d0d6f44c5cb734f98925ad91118e5a4c788cc53523264a22c9cac88c8e7e4c5354fd25a58a364d835cd1348c9f889d7c932ca9ea729998b264f0b102508b90da63cfd1b4e6322e51b98820d139ca3681ae45ab1e22cf)
(br 156 (br 72 (k 7 14 0x5fa269aa3a2243156d69102ad9e53f5cc2c930615455b5c94abb15b4fd72c528e4fc93d6d8a22c6756ca5089b18ce4c872d0af3314fe16c905cc9d2b47616a3b44a695d1a34dd785cd34be155473d82d4a7448f713112b9ad91d4b95949e7f29) (br 90 (k 7 15 0x26c6521667a84a3aa250822331204ea50d8cadd44ad9e53f8592f44d9eb92365d88da9c8f2b67a0cf312953f85b2489a6a95a3a2951367b444da9ecfb2ac08a126b4fb1ada2e64e2842b2cd4d33da10c26d266263463b29) (br 54 (k 6 11 0x1273fc85a1c2aa37132c69fa8c888a6ab69fb45118595929513678a9464d16285c9931149e527911385a8f31) (br 48 (k 6 11 0x24eb1a9eb90cf5c98a889924cc745999f133fc88a945d57224eb944d1dc69fe04b8d5285c90e52a8caaa9) (br 42 (k 6 12 0x18a689928744c679e4226b31ec9729489b3d3f4c5525b216359265d8b92ccc924c59ab698aec9fca552a31764b94a67a9a7f) (br 36 (k 5 7 0x2a4cf4a46798a26c872e5523d0d14a5524c59233cc55cd745da5267a7e474a52e5538d) (k 8 15 0x18ad129529444a10fe5d946b919e0def656d3fc685d18aa509e130ded244d270dd3fab96744d8e4a546a9089a2d635451b3f9136385299ea69fc5c95a529325b1695363a899fe52b1cf20d0cf3f92e5d8679fc5b1b8c9639461919e4ba6223a7f92f1119e7fbd87fc6888cc5613443a95a44a84889e6d2344a144485c4cff4c58e475133fc692e48b1a2509265d9e546345112843375146252a313c5b9f88728ea221d1328d164c52744d7b31e362267fd6c97294b3172529ff3f2d28894a5ca26cf1a29499252d34f2250c53caa29482e59e9498ad1173111fea10873a972348752e4a12e8cb31ba9311a2409428897264dec3ca361ba7f6919268972a30cf3ca7a324b962a7f57ae8c489a3a98843a269b2acb328d7229c937f84b99e7f19ec728cf23d))))))) (k 8 15 0x2852934511051b24b9b4aae63851ca52f4ad23312944f5318c94742e5691bfc246525c9232cda21930b24cbb988bb8cc9c51d3d8ea4e5c9a221d118c863b3d3d98c6c8ea269ea5303129345414d51948eb27f92912b94a4a91988ad2ec6d87f2ecc69f93e15aa7a86b92448754ca42247f24cc548b4491a8e94c664e07f678b629ef6b92225da4e98a46362229121c2458ab953c2cd72cf81d445f8bf28c5f21d7725691d8d72147314d92b48e9e52911324d17f81228928573294f4a88a88ce9fa2652d109fcc616a4b24346525c6622b592931514a57264aee4e44cbf26289c442b67aa3b2452a26d18d9112ba5c913476c69fca606b5)))))
(br 129
(br 102 (k 8 13 0x4d95aa90ab5697ecf0548fecf5697e93063aacbf22d9e49a8441a560713fa6ca333dae20ca35093f33d5b2a37f29e22eeeb1a0d5ab123aacaa69188ac8d2ba0893ab49b58aec31c492d5426b97e41d23294cf284ad5895110e3a9566791956ac577112329fab648c91a8f19232a7d6d760ad49956a9284548fe9517795a46969622c66b1967ae42dcc72324cae2bba385fa833546d2b276b6c9492a575927695c662ac9) (br 90 (k 8 15 0x21ce221d4221d2224a38a4e9b112ad99f130b716f5f2a5273c8692465a9fb5ca1588db2466d93f49a44cf126a15cca44d8711ae9194929112918a8a32ba8a97644e529b58b24a3835cc9ba95425d6e4d9528b17f3f4b493a5a9fa4c4fdae89ac65251d3d1ae49a4729678a3a569ba5a9fca5232733b53e2ad12be95a8e558ad35d9e2a5352dd764d4b75642455b5dd125896667c4e5235c3f8e2bb87954a6acf2b2a7ac6bb5c82a59f474f63b11) (br 99 (k 7 13 0x2a43f97ed10344ab758ab249c92d8c992a50a3ce55d4552d59e522536951d3d2c4b3165a7ade92a36a3b3e2216f152a4b164c4c9695b5d52d46e72123294649ba8a7a2c4a54658a464c95dc9c9c8564c943936a99497631b3962aba2ec54a6ea22a4629771142891c4454993292ed231d) (br 93 (k 8 14 0x2dca349c4fe0ebf94656547a1ae42aeb2b1a9e8ec44545729492f2fe22232d753c94c9d624a5923242fd2f4fe52a894fadae5233927264a524e5296b8912c64e14697ce572444b92c6ea2224756921e5251b5c378bd4e5298ea6c9108794c9c19e874a6b233d2a2cd46b9a8aa4978915eca319ed78889fc1c9b2fc5fa7ea39469bb5e5227e95b5ca38c856ef6c6946b4ae49ac669e0d7589732928f1993cb49f89e2f8de6797e106a78a9a4ac63315) (br 84 (br 138 (k 6 10 0x27a4384793e8325243a4d62324ad1a244add46d724413662926d76493b4f5655a523505a2a50b0db5592465227d9313) (k 8 15 0x14755ae4ad122519aeb72f435d3e9791e2ac3da8d7264966930b35c9925e9845c9665e851ae4b332526750b91044b17c6924445a5b135b883ae556649fc51d2b6897a344b72ce7216e9597ad721d39ba8d1244b72cea2b129e499160de832553614b27474378bf132e56644d3e60c2f8866d27c3ca5e58a267f55b14040a1d264b93e558674748759d6459cbc88a55722e4ab22c8eaccb152896adeb1e3455967691677b898792e4ad2548744cbd2c5aecf)) (k 7 13 0x113412e5113444fd5b3c9168d8b3136b7a8ac427eb9344a12b4c92fd124fc8b46c5ed45629124648d3f2478356c6b9484d96eb1a38b12b4ab16252adcbf3f8b72fd272d151184bd58cf42fd36192b11624291a5292268adc68afdae57d6f3328daeac93462715))))))
(br 102
(br 138
(br 100
(br 160 (k 5 10 0x119aba965da2c635474e6be48d528ca6b3f14e465355197e9ca9646577632be9f9192dd7f1b) (br 140 (k 5 10 0x519764589b2ecc79fa36b16049fa4e4eeae55d5953d4749d1b5198f3117e5494ea1) (br 152 (k 6 15 0x52d272ae162c745b264ed35a59761b6a326b1393dd45f8fe6397693e1c4ec9b44d170ff3542c6f53cbf518bf9397763276a3a2e4988324c9ea8d4e5f9175d98f3f26b1b) (br 172 (k 5 9 0x22444a44292568da8426ca728491c8b42b8b0349) (br 180 (k 5 9 0x24b71084b1aea912842968b245635d5122694339) (k 6 15 0xc4a46b2b429ab629b29e9256ac45d722d0a92a12369aa7ab2e044d51b59703791639aa4e92a361759aa4aa32ecc746e7371))))))
(br 140 (br 80 (k 5 9 0xab46c491235198e8da4f471466597e5498e8dce42a596ad18f2b) (br 84 (k 6 12 0x1350caab4bd9fa4e639c449d1b6b81c7233d585493a8caa6b3f4ed1b9ca56b11599d818d65a12c66b310d74ad39588d24c8216a6b251d5b511399da8e4fca39198e4e63741) (br 68 (k 5 7 0xad28ca72f4bf16e148e224ca36b9364fc9fa46a346d4eb1) (k 7 15 0xb49f4751041b4a21494a1c93217a190c4fa208cab113b5f67218ad21499f93f31e7695a373918e31589644b4b2256a74c89928d5a3e89322c995298413f51aae63851a9d168dce43118456d4562691765e98e1b422eae3f8da63d44639856271141a8ac21966b9b49da46938b26d9fd6279)))) (br 99 (k 2 2 0xad256a1) (br 171 (k 5 10 0xa3a8c9308926d6a6595a50a828b0a94e6768ba832d22f1b) (br 207 (k 6 15 0x42d4632cd728ce73f0919fa72c0a5cbb27eafa9e3791f4b5bc54e7f8713f2ecca28b2250dd5271494e4995a9435114f5190b5b67e93cb4af99f1b) (k 6 12 0x37a6f6f52d2722e93a3d4f15a2a6733f10656a2d1b12d51a7e5c4ea28d271473f6ba5632ccf5da36b527ea791e8d9272ed3f46d6a91))))))
(br 147 (k 8 14 0x5845ccc4b0a625cc6448e8e2e49f95991aaa96d1e3227f479c9391165fd6f53e5a9fd1e62b113158d9428c5fc8d5951d35989233fc5ed1d1d565718c8a1863a7e45a8c93a3a6a5bd4f91cc49d8ad1d56391923acae31958d449889b255922b66594b19193390e265a273158cf445abea796a96a7e272a8cfc9898c17ea398ab7835cc25f26b9a4d1348d722ec9b55c22d63989619fab6a35cc98a7e9314752e631348d930b) (br 141 (k 8 12 0x9324688dbd5f2be17b239797e54d239f9392a5512b2bbc651229cab49d1c539464989acc519979192f95914e63adf3124e7e5fcf4889728c9924c51116298973193267e1192f6a2a3cfc9e545472f864a7aa3cd458992b70a3ada8f199784c536b9324a8a225cc657ebb0812c4a93696a0f22c89c9b492aba6c2b56a63aa453941abaf624cb6968a95aae42493663a86222e456ac45c9625d9245c962b51724c8ad5896cc79895360c9350c4c5366bc8c4996c636b2a8a72c0aee6d31e32cf) (br 140 (k 6 14 0x2ab3d2b3795bd5b51ccf24d4326288da44c4aca6a88a5d522c57a1635326563117b1cfd1757222499125457228f3f58a8c4a97a518459fca358972bb07fa2ebb4c99e8888328c52b2d62c7) (br 136 (k 6 11 0x2169c9d461544bb19e5baa241d231366bb3ca53c93111663b3ca59cac4558c215b9521d172dd4e48c97295075892667aa424cb55d88332cb74b94610e55946bb24ccf4a90b24ccf549b6b9) (br 152 (k 7 15 0x812f67f0b33c51d4b859b514765a192b12a4f2166352ea2bb2165b827747b7a6e47a9ea352ca1cff8642d4b051a0e8b2f6173fcf947594518b9b2d45432deae123858994e6865bab58eb121667865c2d4308324c8baba5ca3a82abd2c2454e659aea35898ea9) (k 3 5 0x19e33ea258a04db)))))))
(br 99 (br 141 (k 6 10 0x11534519119346a24d93f9e99e06f43936a38acc48aa622c5925fa225fcbf4458a26c4e4b5a3a2aadb44b167c4c888633452328f13678bf5d9931d) (br 150 (k 7 15 0x29e9f94ab32ae9bc4c4e4bb58d2b5c616b2a8e8ba47271462956691856ced352af414c626256891acc510e52ac498c564ed10d18989d96e915442449f44b464e062d857f50d3993a4425a768758ca451d17589175da521625facca38ac6511) (br 138 (k 8 15 0x2eaa8a7ea318d8320c2fd3d36ce6418bf36e4623cbf494835189fa5691b249dc66b2246519073b4de9e9b045a97739d843cc67ec18589773f51a46a524a1a28cdcdb30cb26d47931224de0c2ed0eb319258a3323ba8c93451948f560ea5da8d931925da56b3233239f88709f2ed0e7328d23246a32717e2ff4612539ced271633fb991912759ac54b36f264ed514e7062c44fe92c94954606b9da8c61e6383418a0b24d191bfc53d9256d5753d2948da22844fad54113598a52a0b44344bf27e5227e63ab24e50756246ff23cbfc3b2516585314e4264912a68e266e22974756d3b536524c672d11129c89248891548c235b26eb13) (k 7 13 0x27250a2c44d16b52a49c8ca54942430950a43d555222456a167398989512a910f3130de25a6a8754ca44296a44d2217e9144c4397e91a26751392a6267f1ae161fe8994b394a55158889a6e42a6ca52444d966a962b44589a22ecb15a8b52ecb1488951e47f2ecb154b24545615d8872558a588c927aa8952b13167319)))) (br 138 (br 93 (k 8 14 0x2732da3a2e9a9174d722152c0e24b7a0d5c53d363e91218d7e6bad45f5cd32b7214b2228885a4e9acfc65d456a4d4b7a09596e5915f45496f418de7c16aa0cfc8b58827d964497e59936b1938b121cc4a8c21d0754dfc4fd624397c6f14b278df4f33cbf6bca4545414c6b29e9412373151824c5a518823eb5c54a4e9b14693a941d68e9fa465ebfccfaae9caa3315890b4ad1b27ea0a625453f4f646ff27e2968eb2a9a2964694c9d33190b12946598a91a489b948b320c8908952afc5fa9c28e7ea797e9b12529d7e65a466249491d05194e41d4879fcc5fec9) (br 104 (k 7 12 0xa39b997a9069b49536d604c4922958db2fd1352c65cf6d21635f162411b5075488b4fd07648bf8dcc41659116657db94b28d1baf8a344db73915153d2d9395f45d2ba5a7e27f2753d13a69139ca0f29) (k 8 15 0x8992298d850709da6e92a7e96a8dae8984d92ed727c1f4356596ebf92e9193824e7e4b9461f0934b836eae92b5d464313f1f5224fa568b05fb5c54a7d2b9a9331b9884fd464bb5d1316e8593b44d1742ec6a893e28e9ba9eafd2d57458a72848b4b851d7cacd4463196a91970b9fcc51b9cac4b1a624c5990ff1fe6293d5d4d459632fea793e58d1692cc5462b29e89332d63319f8cb29d13159af8cb8bcc636028cc591a59025895a8b16213763989312c67ecca8d1b9c93f262a349e52c9))) (k 8 14 0x5342d69b5125e58b3ca0ae6cb92756d6c35ca51f4bf26c27caba8ab6b95a95156d3d45d419689adcd970b99aa3b51488ad54497b3c17d129b8e24f5364192a65ac5533128633ea2544cf2465f99f6d13567adf6319f776b84d6e656d6d6508354cf6622d42ae8e62a7aa8aa44fa8ea8a463b1115b98a8e888d749d31969234b5274c6a233d6329b274c6731909ecc5275489cc9d314893147489146a3a9c98ae56ac9))))))
  · exact (br 102
(br 138
(br 84
(br 78
(k 8 15 0xa2ed4c51f499a468ddb59d0a23c9433d1326094b4927aa4949b6a8a4b11b2c55643932af95fbf896ac29e94499b8a0c0d479055691f57d195419c9d4589864ca7a18eab0a2afa94993388da66ab258c331d0632cb126cc714abf3ad1cb9a366194b57d3d54cb49434911f47b68cca42a4ad36dbb89a9441d484c351e9f2b032a4d17126871fd5e6598e6196d5a52d505612e8c331d3d1fd32ad05d4a59ed05a55f7129c8a10ea652b75231341286931d)
(br 88
(k 6 12 0x16d53d311e4651561f5328310e4b2723c96a329d441abe4c89625c9b3ad1c00f462ae0e5a4b590cac558399c5364988f298478929b2ac932e8ab8384dec6435bd5f1fd2d4fd1b5196ed7)
(br 98
(k 7 15 0x2d28b8a47b4b465049b5c49d1c9aa7a5acacb0c74e25109aa7b2b1651d35ca2450e45090e4985aaadae6d98e619a48e8b21ec8b24ce25d2725b6568e857aadaf0708b25d566d926c1236638d2ad11d41e5a4b5454f4a247539a095a99)
(br 73
(k 6 13 0x15e6d9967554c4c55e51d7d1718ca3a563a9ae73206b7a7e26cfe25d5e8faac0cead25d5e61afe3d8975ba3e65bfc5195e2655a8f16db789acdca09c4a228cb516f131b)
(br 48 (k 6 12 0x11d2632b35c59156832b4194ff4587f558ab6d88b36d063d9691ecb552936439d41fd5626275329fe3fd8f0b) (br 133 (k 4 7 0x2fc658e73352c3987f559feaf2627fb1ca3) (br 38 (k 6 11 0x16e9fa0cdb29417e379949bbfd6e47cbf55a2c9b21c148f29918612e51d8cc321c9b558c1399337f93f2629fcb58e7f) (br 33 (k 6 13 0x30c2ca5633906ab18c6b94656a1c6bc5c9c96e95a3a4195a990833fc4946cc75ba2e25cbf20d5620c32d068b5285585aaf1ccc72b50e46c732b5362b4486f7411e53275) (br 28 (k 5 10 0xbb394ad1d12c4c92aad35c3fd163d9566d92e3fcad31c7343936505215f53275) (br 23 (k 5 10 0x991868199c4b0cb1d4ac8335cad11b1ecad4d96e504794853220d2e75) (br 18 (k 6 15 0x1d5214d53903883b1d2b4d7b0aca1d43fa3f1d35c15a4a7341003a50ab16e39a5cdb3a986650ea568628dad41fd1615a7f57da4a1) (k 7 12 0x58c45095558b76d94a4188318c7336cab4b873438794cccc998e691c7c1f9866d8b2132af132c11af2d39832b725914b351471f26d5629441a651e5d495a6299abc98cb53f639331cc8330dfe7f14a36cab418794c8794393630c57982969cc3892e476424750eab23c99a3eff27e96b1cfe1b))))))))))))
(br 76
(br 133 (k 6 11 0x1312628ea42a119998a3aa6a43a528e8eac72d15aa3a3a90d0496a622b683a92da5c6624dd5315eff18ac75096d4756396a83391315b5219c9213a9532dac725537958c52c50769) (br 98 (k 7 13 0x25aa0943392f21c672178a16e5a5a4c744dc95524cf2b08b31c7f5598217c6f3fc7f5b9628300f52d9cad33723696db4b4d6d5625aab25d824b463a5b392f369528b6a9ab4a5b3958964998ff6385d41cfead) (k 8 15 0xb6a427f1ac36d5a57a42750ea56906b116d476de35a43a50fe908d620d639713756c9552472b69472b43f9e74a2fe41ce6fa29220e72399fcb15098d28ed220c47495579825f95a7f27456ac4aa31cc12fca3318526ded1a43412725b4952b6d2292d256944a0e943f9e45797e24d637d38d7c339062bd1db295a65857da95b672bcdbd2b4842bede908d769332b49829ca43412a65597e339e4ea149a08e2beb4ab4adb8d2d29695e3b28d2616fb48faa08f2750f296ab562b7)))
(br 164
(k 7 13 0x2be9a9364998a2e84b58ad49d162628ca2ea84608bf30cb52c5362c42c56a9bc4ada22ec72c4b59a8609bea10f4652d4b16282fd4b410ea629263e9944c636b1ad4b15b924254a1504a2da66a2d20c86335b68652d43aa943aac4c15b8b1182a111649a2ea50d75a942a0a558a691628f8b50864b8be6fac5360d720d36b1388c32fca10eab51068b8eab19a8672fc931f4b52c56e79)
(br 52
(k 6 12 0xb714256c2c7f2169194d6558357c59a38529625ad1cea515354b6e224c9a9fc2ad7cc5569234b5214d5ae53c6b84285ae74d1915eeda5aac7354865769)
(br 180
(k 7 14 0x18a58d8d751552d12b1d7226da7458a968f97e4ad2d48d8947d7b4d895afea3a736d4c499d14588ff639a84a91e3397e752d4932c56e254a117e9d14d959aeaf52e167931a485174d4becad2db68512852de68a522eb11f4289429d29f874b76a5b495a3f351430b2faa9a8a1688a58b17524d50b2c6c54b6f222eb11442a98aa11b475c290b9889aaacc32fcaf25c4195a9b0fea10eaafa744ec2cf259)
(br 44
(k 7 13 0x7126d0b304a115a528ea1c4a117d625f7122fcc12b475294b11c6be204c11029d14d5953a32afa7536c508eaa529ab1858811c47d0c32a88a9d2947512d45edac2ac66a0df408a55f45d36a8418737509945696252cb58b39)
(br 60
(br 196 (k 5 8 0xa5a6aa0a7aad27e9eb5ca0a7b1d1865f8409fd5a4c5626089b2c56b39) (br 204 (k 5 8 0x509b50b1429c9b6609fc5898250e344989b3a962b523745) (br 220 (k 6 9 0x26a40aac4a996b53043fa8416d352d4ea3fab499a742b4a12da9d858b54d8b1304b55b8ad2d58554e6b39) (k 7 15 0x24c9b04de45413a8fead07d2ac750eaadc8b3a6467a9d216c109dc88baa115e4d9965f98647d5626c6ba556a05119d6e4da16751fd5a2dd0b2acad6087f5089b1b67f4ede4304472d4953f9264e84b91e4dab455a5485a74479264dad4ea274a12287f26c93304a11913fa74bbd915f1d535b8aeab2a821392d495409fc50a4c5d1565695f6096a7526a9dbcf245b53553722a0b92b1))))
(br 20 (k 5 11 0x62a04c111440ad45d27ab295a7114d5956a7502a9446546d414b54a4098a49102a1) (br 12 (k 6 11 0xb526c552844e9f46d26a3149d1fe6e3049d26cbe38a044516a6097428c5d1b4716b95ab118e6196e628c31439136d3a5052d5896a49) (br 4 (k 5 9 0x24ac4c113a5b98a609623149d1f4932d1b626e6e2695b5fce22c596b51825889d316f341) (br 36 (k 6 10 0x1d5414b411e7538ad4a096a811267d25a40b145a9861ecdf62a844b5ae419413aac4589862c5411447d18a589c475c89b69d) (k 7 15 0x1b471498fead0c893745288ca25c9b08b21d564b936919c56a7507f9b8289d47f05722968934d449c2d6a810be26e2fa6c65288c89b6a09d46538a742b49b27502c50c54093ac10550f44d4090b314ca228651821ea74ba65a841feb69c5ae658cb1c55ab1))))))))))))
(br 133
(br 144 (k 6 12 0x20e9f94f29e83db69b390b9d353f48e733d4b429b3350cc141d564e8a529b4348d8e305075cd731d20e9f87fa64b94e5595cd5da6a3a4fd391a5792a67b2b0a51ec57c1d56116a541cc17f972d7) (br 150 (k 7 15 0x6bccd4b0ab52a46c713163dfc5fd1da586155b55932a513255b04a0a67232b69babb4dab855933712955d54ede12b5ee67372574352e0eaf2568e98b256add4d6fa392bb38a332cab83b7c17c4ba391d12ece6bafc4cd2395ae254e8e9c95b4ac83156ad162caae35d15b4d2b6a9d1ec65c495d8eee28295e9db92645adc6633f) (k 7 13 0x14795aa74d062dc52b54e9b39256257533fe733d14a83a633507fa8ea9ce69b6926aa982d4ea5893a795669a9e9652d4b29625296b4d1ff3d4d6735d2728ea8e95a824ad5b9e92b4766b571318ea728fd2c4e5418f9539888348e564e66b3f)))
(br 143
(k 7 14 0x29b1d58c46692aea56a6a6b3952ca797fb9931536263994652646306664e6c659d35a3d14a6a6a4d67295cfc58a6a4f4c51846b274ce28b1327e9ad4c56e8a4669a9aa7e4fe63393a89c98745bf8c51844e9d4b1b194d54d3f13a58d744996262cf452cd55a1264e98a8cd353595c6c83b0a9e89ed7e9a9a89ed7cc55ee5721)
(br 98
(br 150
(br 140 (k 5 8 0xb8a0c63e8c55d83c8ccc8e94fa3a55131718992b3d14f4d4b155a3646e735b) (br 156 (k 5 10 0xc2a9a9bc4ca6a971d56463db437e6ea9863266375b286a7d1c55eb660889b1cb591a7f3d) (br 84 (k 7 14 0x2b46b95a4aa4c6b9036163a46d5b5b23a2651b31d5a95e0c6b95a8edbc20eab4dc6546cc16b95b4dd858e883db65631d2b12e60a6ed7b495b331454dcc7b895b41cc14fd56295ad47707471175c6b2a39ae569995f7733d) (br 172 (k 7 15 0x25c65184c10711952e6fac4ad1f45895a52a2c851565892e8d26c56a3a474d7c08addb6d235d1b1ccab609b55959d5b642992b69ba7ace8a3b4f69486da291622c4ad4c8e49e8ad30adac08ab60ad269) (k 6 11 0x2949506f4fe8e2ac7346dae4f6562faa69856d57bb2da43156850f22c2d963a35d4728f830b63fdbd5b133b1ae253d6da3a566bda752990ad15ba71bcd715aa39aea1cfd3379)))))
(br 144 (br 158 (k 6 15 0x2948e852c74ea286566b98548f72476f2991376b8a1c68523aa3a1eb4a9591a6948ddc9658911dc4aa454d1ba6a469f95f1e96b39) (k 6 11 0x1594e513644a0a7379323612734d14baca922d67223a99165694e69b6510399db46b861cde3a41e734523a9caf335)) (br 129 (k 6 13 0x4ad79585652a44cdae2464acf656b6aeab2d6491da495aeab6acab4d251909d4fe4689a3251e36999595265f45236b29594669ab0a923050748f324bd4d4ce8b1d) (br 141 (br 154 (k 5 8 0x18ea3a6719515811174b94a9fb02a92bea6a2ea3a7f39) (k 7 15 0x13f45d2b2574d13d4dd2bac94d33299b08c7a08928c89bd8d2ba4e34106ada6f3dacac73927aa3a5e9ca5775149c6b029c899ce581a6db40afafa6f5b9ca5e4bc7fd8d3f57d4d2b4afa5ea6ce6664bd3f30753a3d14c08add64a9a28c148d4d57e72125392b745a494d306571d)) (k 6 10 0x1d547246ad8c754d37a6ce49ccd4a6a466084da9b3731e731d0db99d2cb1a8e51c8ca5e91dbcafe246b41e73452469794f9ca573f)))))
(br 88 (k 7 14 0x2b48726517139998b71d519bad340fcdf1d4a48712ca72c291b33a6a2ea52569ca5ab52d22927916499818b92a5595b44e69a5293347969bf652660843d164ad1564cd1e5b5b25a25c579214b4ad83aad3f2954d57e67352429c9474e4752b44cd950a4644fd318da0675ba88cd34959ae56a32871ae95c5c8cb227552939484519564db5ca4cad6a465494866b3d) (br 163 (k 6 10 0x639471b52c7f2374528ab2ce463c0c54a86bca728ccb44def2b28ad20e36818836f88eaacc12e4ad0b2bf4e87722c8f286c72fc9f98d5cd3f6fa4c5b9ae63c0cea23a9d13b2d16e63c0cff33) (br 153 (br 63 (k 6 11 0x474988f76152c8514daeae6c392e60a7f2123a6bcb4df12e9c93d4d4ff958c15363a4b4c125d5a9d) (br 58 (br 73 (k 6 12 0x1392ca5296b1d4d4535359ca5605a4c8878d585352a43b8ec6c5496e515ae9597752d8b585458ea9b03131549328c8b3aaeafe354d11b4b29a52cd672df) (k 5 15 0x52c8531d372068b3959440972295079ccd54d4ac8c8ca4ac74ad23a56c0d21)) (k 8 14 0x1754d440c1ccb5356ba72255358e8af419354e55b6513f9a91d2b4d7a28ad969345b8a55649a94b79265198e91d216724d4ab2952b4e48541895295356b819304a94e55b3d2ca182ab156c70a540e3254abc25caa3292a0e281902af5298371418a1abea6a6a8cabc5594a45b1cbf9588cd157517932d9440a54ad94b358e899132a94645590283cd55a9d0791744523481418798e95a2dc21d52bc8f28cc742a55e60942559968315643b5c2be3213a7f94552ad499842e5192663a26b1d9c8ab32d061328cc6d035689acb5036b93d534516324aa6b1d26a8ca3b2b1024cab53a6b))) (k 6 11 0x12d464286ca28cc7baa8b39139a2b4abae348c975595459cdc448d5b54a8656ebe8cc7450ca94e5495293fba9391e50a4acac8c9329ca36ad056d6d3f8da4335))))))))
(br 138
(br 111
(br 152 (k 6 11 0x2dca128c5babcc12c4bf1121e4c14c9933d112648c11857e0aabf43975519624e4591a489325359ea945f87d4aa5a56e7a852ba368db8ea5a32e7ab5) (br 127 (k 6 11 0x3f2a655204474c962842a54b15b8a7a7d394766b3326aafc1caba9283a9eb0c2c908c999a6b3f09d6b58d575629ed1c2dcc54d67a24d631b) (br 142 (k 7 15 0x2dc6920467ce48585fa9aa55b8da893248596e24a645b97e649e41e52a1e5327514ac125a0ce1eaab494b52a7d18e5b57b4d8c7324c12be16237391e4c99aa744ad3746d5f4d949325399a87d26ca55b96f31e16b5061274c12d5832bd2a278b735860a94b72bcb55f8c79087d6d94531d0ec5) (k 6 11 0x55490ce56913a3aa649a9646913a36b2426ea34e96a4a851a749aa54b58593f4d8a55b890ca4574dc9d17e816285f92a90b149b1214fa7264cd68aaf))))
(br 129
(br 152 (k 6 12 0x23d9f5fcaf2fc254b5aba8e4d94b28cb156afa56e7b8909519e6d9464d24cb154849962a928cc62a4af284a3294fe2a55a595392956f6d) (br 142 (k 7 14 0x4d89b2a4c52dd8e31451e92c8ad4adb08a95e4c953efb2b29aa497e55d479ea8a312a92de822da52ac661a934b28d474f67296c6c5bd472736d54af655d47629475bc8c4aab615b6d2555b5499369d57628a6aaf3d56d6f33) (k 8 15 0x12b18e51db420d3a4a92e31d5aa9162418671ee566495ac50a507fd7b2a55ac35f12b6d5789097e4aabd8a12a62abd6e2a45692a25d52c4abd0e2373751d3f1395f9b72310664a6f2127f294dd1428b394acc9548fe4a95a5b92b324ad0ada292aaf15e4c95a9d25d8a2729589d64aa4952b46495e56b169ec31161af4b52aaf5b8b726d4a4b894a5a9edb496ea54511e968caa511ead548a52b58208f4a6be9b14aa914ac0a8ab75a8b12fca6c8456aa454a5ca7b02a2ad494b058ad7)))
(br 99
(br 127 (k 7 11 0x2629aaf7532cc9ab0c9a98a6590631ae62c5871b135314e64198659cfc4c4cb4d6a6c19669fc2c5b6e2c694b55d358e9539c8ab96e9520c33aae5b8776da7ac2156a3a548398864a563e4f55d534b6a8a9d0b1a3b169333) (br 97 (k 6 11 0xc94ac749aadb4d12a9acb43fa6a5d1943f96e6d16e3fa8a514c94aa14106a3db51d29545548fe4848fc75459aa745096ead) (br 152 (k 6 13 0x13d2cca32c54a6d21c4aa7aaf26622535519671d147859365bcb42733d28d3752a148ea5a9ead465a7a192a526caf20d2a51962ad) (br 142 (br 81 (k 4 9 0x1363995e608da8921cad1369d) (k 7 15 0x4ad4746c9ea9e0f655a1c43c866e12b47cf68753c6b2ad2a21d9611ea92ad062fcc12d4c539890cdc9510e368ea5692a8357ccc6591b4d89b3995e2790e3146342cb726e4242ccb5fc8c4e9822bd754b50e9094b4cd7eb3)) (k 6 11 0x1393244b6564fa7256b1441aba2555aa925691946b70c948caf4a869136422bd7e5186d3982766667abc7f14ac513747d5a26cd50f451469191b274a312a5fa4251abe8a9b)))))
(br 87
(br 90 (br 133 (k 6 11 0x27a9893a8ed2452d6f4ce3a13db8ccd532cdfe6b851a671d4b663370fa3494a14737274ab8eac62cd5b7f9ae7112d2b6621e4fa5263a95) (br 98 (k 4 7 0xa4ad26911d514b11cce48e9fe8913ac9) (k 7 15 0x1f4ad4f722a4ccc224a6599475b11b4a54552666d1aa66b33c58c99a571d3fe962250a4c4ff588a4ccc5266647546a99c449aa65f2566a7f2a6c192b45d3f4dc95499665187f1ad532cc4aa4e6a9b0fe5893752531516662cf3327e9e4cc9f49945a988eccc8fa584accdfe58c51d2e0e1629313ea38d8939591d4a646b7))) (k 6 12 0x5f9464cc2cb72a41131d1f75e4a4ba9685d1f52d5494b3fa545492d4aa1494855cce9e3fa422ad218e9fea2b144a6164192a4f48f5498aad))
(br 90 (br 127 (k 7 15 0xbf54d8358c32d26d1ac6a9cfcb31392ae9bb6d21254b1559ae35c5f255212c56e5f9664749d2545591e6b9673739ccc90a960c5338f7336d9622a52abfa5c47d314a93d52cb135cbfadafe1532fd2658957352dd971b) (br 107 (k 6 11 0x12b3d2c6c71b322bfa929bb46c9cfc14cc54b8a4cf49529294a6f211424aafd162fd0b2ace627c976dccc8da67230714fca92797e478b757c9bcd496a149b3f89516e7f3585b8ec29524969c562a3) (br 142 (br 141 (k 4 8 0x4d4cb0e66b1e49528c39afc5f9569b) (br 153 (k 6 15 0x21c9eaa443e640b738a6b455bd67c893532e9e21d4f58da99bab698ce49cde4c9137448d24dd2d54992a5) (k 5 11 0x1470a98f93e51d0b26cff630db32ee64db062dec62049d5991f42d463fd2c91a5697))) (k 5 7 0x27d352dc693245faa4cba6a2dd0b9ea5a255371465bd253731)))) (br 97 (k 4 6 0xfe51a545094a8512e8da74ad) (k 7 15 0x1f55d5349d2b4254ad146a5b185fc6c964cca597f1b25cbe15251a94ad34828c950a5a54b552a516652b14999470b39c745b95a4cc9728e3b4f0a91470b2dd4a4295b310a5255522554b8596e13a9f1f51d6295aff09599a364b9026d91b4f96e4e4a9254bf528db56946d7)))))))
(br 129
(br 142
(br 98 (br 96 (k 5 9 0x157ada8f1b1219eacaa39212cd4d9996a5bd1b21aac2555ec7) (k 7 15 0xb264abcc709eabcb737e9215e9dbc8b2ac9924cc84156af4e89d63ce420ea3c65394ecb4b2a8699a7a4f52f4ce8a2fc5d36e7215695236bf36e5aa9143a4992548752348daa4c99094d48d0756e72565992a5392b65ab5)) (br 103 (br 140 (k 5 9 0x25aa93049e94f57d4351e265fa742bd3a1569d638de95152a2a72609652954589a7aad) (br 161 (k 6 13 0x2a45483fa1c552a4af2ad8e9d305551215498263956950b94b98e5795612e7b398ad1fca949ad423d52638a6158e62a8d638906a5) (k 7 15 0x2b66fd2cc71643aa7aaa8bf21d4a3e89d4b52a1ec8f5a89ed15394b55aa90528aa3a8fa5d21c7925447ad459ab5537b0651d4b51f5522a46f4a95a630a51f5392549ca7ab528aad549c41d53a2a6aa13aa94a86091e9eaa54a554952b4e36d))) (k 6 13 0x2bea1a334d56d2f29f230a92dd6a529235344e6327569446952a518291a9a951529e95b48e334519246ad53a15e5b94b5b0c7afd34974c52f3fccc62d6a2a49ccf53a8928a2747f2266747)))
(br 98
(br 162 (br 97 (k 5 12 0x12f2b5394294a90a4ca12546ba726495aa907b294996495aa3a7497) (br 107 (k 4 5 0x1b4854b464ad4b6a5a9e95aa9) (br 82 (k 4 5 0x19263c84649be63a7420cc94a97ea9) (br 77 (k 3 4 0xbf20c9529a9e96713) (br 87 (br 74 (k 1 1 0x83) (k 6 15 0x1294cd2d18ea58b3b257153e668d8a6d9d4f9ca6e2b65b135642cd239caab3d1654b4a9b6864a16272f1423a993210b364956bf)) (k 3 5 0x5faa464ad45a9a4c7)))))) (k 7 14 0x27eadce571554ad2569c95b2d16a5491b4a58215350db58153e42252af25c8daa4b59688dc852d2b49eb049ead69ad7031d826794b8556e7235e424dd1b2a6a5a9e9eab739102588aa4c91a3493652ab4b3a6ed79682947d6095e8cce41f4a59ca75812d446e725a9af212726b9812955b2da6c4c548ad1ae3da5656aa65a4b856a432d4ea9ac3))
(k 6 15 0x26d2b5899ed71165c4872ad4d2649d998579165b9365cd1413654a4c3322cb757a5e3fc4cd794852a8c9d5889d23c971ac832acc715e4b9454e8c23c9831918e5a98c24cb3b385dbeaa59ead)))
(br 111
(br 98
(br 127 (k 5 11 0x2a52129632626aaa8e97a3244d2f8da4345302a28c94ae433d12b9985996aaf266c146e431d) (br 142 (k 7 15 0x46cb3a6a1994eac68d96a6451960b0b67153714d6674514d48d074e87d294af6089bd3458e932341d6b3914a579664dd55465821549751d1b5496a21d4d6db0a4dd19959195e5399acb49e8a51168726d8e1f49b25e4aabd2d67e6e4f4a6cce3721) (br 137 (br 100 (k 5 9 0xb56794a91d149ec8467a7b1b16a4288dd16434d13a54a421f53d2369d6794b35) (k 7 15 0x8729454e5a9aa051b6245291a9e8ada4667cf47a33c964f4b227519514b5a69679689d2a4b547d2f9ace49aa364b4b9d35359cdfcc493d594a953452cb468c6b4ecd6737108d16a9ad3672242a9ce5359e88d53535b89d49c93917d58eb6c6a7299a6f1ba2a42469394851b4de9a2534b46d334dc4cd4bb3dbcb1a734f968a9ce51b63db75bd8d5dd7157e7a9f)) (k 6 13 0x4f9929521cb3126bf139969559e8bf2544f9936d17e4a8f455eab3d17e4ad344f992358e63d9669d2ab2da288711b41a554b2c4b3b1abc4e52b15e5a2968b591215155e9b))))
(br 142 (br 78 (br 150 (k 5 7 0x952ef458cccc9b9195e66683cd49ad1c95a9a9ca32aaa8f0b) (br 141 (k 4 6 0x54adb3d4d491d1c54a6b33) (br 162 (k 4 8 0x1474f46a55214659a27674f63219f195866b33) (br 156 (k 5 12 0x10717351d5d6569adea0e919d457497a6a0e91a94b52fa839ff35) (k 5 15 0x32489054a6ab931caf2acb567912529195994f2d54191a9b5d29a9e8a94ab025296ac1))))) (k 7 14 0x19296aa471235350952ad6e54a6ab54642a46190941609335a9354693141c98d2d239c8932d65a15e2ac84c126ab514b2d4ac2c9a92d4e6174726a2dd355a891ad4c14e6173d0329929ca5a5d21d5242d8231c4b9265290ea92caaaaf2a3a7b351570b5a891a6664aa4614b496a16c12164f66ab54ab3c60a6a306724d485ace5ba6b392734b5a8a92f69a982b5a292b1f)) (k 7 15 0x12b51cb798a270b2ae4e53f4852d25a94d155e266aba56a3a529d1454ae665994bb1b3d0b5c95b24d614a53d2570b2a649ac5fe53d773fd5f515534dd4b46c4e9627fa177f11b4a4f64a5853290b7fce485849a754d4f59e52b26264f49ecfd57605695166335)))
(br 99 (br 150 (k 6 9 0x2ba4bd8d552c6aab152b30c50d354e8a96286b67d5d85c749e91267a3a628cf19f3751e662b4c545e531b) (k 8 15 0x9e962ff4c4999fe67c4c5c89f4cd397f8c989929a2c8459d7f55c9b8982ae8ac12a54a27e54d14b5305fe4f49ebfd5914a4e4839ec4c4e89db69392d5559e95916589a3e57ce69b4590b147f9399ea8e3525a917475dd575e53357d9e304a92d457d5f39628a91fc9b07f2a6675f50d3527a268fe5251332cc2609132e4cb5a8a690ea546860a952a48d4d1ad3b0b0c21fdb3514ab264c14e860a752a2863995e7b2ccab3056acf11a4e96a58caf2743f25d1b5488d3fc509164aabca560825d4a7fb049d4c830a34992d56ec590a3f1d)) (br 150 (k 6 11 0x6b95e52b14acc74c31334e8bcca49d2facf568b75a827d292acb7b3a431316e51e9a67a528bb5c90a569cc758b1b) (k 8 15 0x554ab12a46d7e1033927cad57d144a67a07314c83428864dcb2606ef3d8db5c4f55ea595b47c9cb0290cf49ed3637131674fe5297857a7cd790bfc6b8c0b5c9bac7458dccc8592e578af678a94f5652544df0ac8a7a4eaca5091aa5a96664cd554f56a25c1ce6e559feaf113b79599b94d7f96a4eccd8a156a94e549177a2ccc2ca662d4972b4378b27fa184ea54a554b3cb6aaaa28bee35a32d54b9c8a1aaea6ccd554f6422de9ce354552d5b51e9295b16371d)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, true), (134, true), (141, false), (147, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, true), (134, false), (136, false), (144, false), (146, false), (138, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, false), (106, true), (134, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, false), (112, false), (110, false), (108, false), (106, false), (134, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1.main
