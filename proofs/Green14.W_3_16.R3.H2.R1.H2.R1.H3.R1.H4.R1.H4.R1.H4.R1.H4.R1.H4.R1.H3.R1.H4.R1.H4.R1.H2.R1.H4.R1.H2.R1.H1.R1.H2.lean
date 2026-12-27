import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2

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
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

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
    (hsym : ∀ z : ℕ, 115 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 115 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 115 238 f := by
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
  have hn : ¬ Goal 115 238 f := by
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
    ClosedState 115 238 (0xa0060000000000000000000000000000, 0x2018780010000000000000000000000000) ∧
    ClosedState 115 238 (0x20062000000000000000000000000000, 0x2098780010000000000000000000000000) ∧
    ClosedState 115 238 (0x420060000000000000000000000000000, 0x2098782010000000000000000000000000) ∧
    ClosedState 115 238 (0x20060000000000000000000000000000, 0x2498782010000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 96
(br 142
(br 156 (k 8 15 0x99b75694c4a8b4252a2a19a691443ab6c98a96caa124e519be93494685294566e91a5e2d4979fc94d164e312dd0512c5ba50d84689736d28731b2894a2b3748d2712923dba5c8b968a6365ceabc4d96e9186eac64e37ca18d550afa264df24dbacd36d2f3f8a5cdd474bd461bb656868a2c44c963271429b9089ba6cb748d6d4bed3490a30d649946af2ed6e5bc66d8cfe52cdb2bd369995f51d6319a5f9b73393c7c20eafa5ac65da4e4bcac9b697db436d2f5c943610ea4b9bedd4c4fe2c2dd1576d4c56a0e3432dc9b519895b6d32d) (br 144 (k 8 15 0x127129868892ad8a5ca622e5295a451ceabc18ab736ee6a1185346524c6d25c8d24a4795a4ee2b2a9aa2a7cbd454c5262256916f891448d50d945ddbd5a65649d7d53e528798363529455699b8bb43c60e96a8ade91ab727979372df2fb5897a4e95ca494ac44795e448b298a1a5caadbe25e9b936ab36c55962b78392758d6f5a69b4929eb3a56508c59b94e4a8cbd846d986751a572162c52dc55a5351a48c31d4b123458ade620695caac98b1371b6cb4468a19396e3eada13646a2662bd) (br 152 (k 7 11 0x17ebb36c519625f9b73312d58a5edf1b6a9a3e2eca1af418c89c69637116ea19d4acd365b4b0a4b4ab6cdd1fa594b564bf5d8db356666fc54a59626f94924a53ab717a88b9b6846ac6be25e5fd24a4d64b945e870f) (br 104 (k 7 17 0x23466a5e86e24b9050cfe48a8b2766abaa88bb5165e2bf45a594b8a8ab30e1f4919a5c852b352b29687cbe93611912acc357aca596da67d7b59437e4e95ac69ba5f4552d0fa4d645088a99a9957972254cd8f866c54c56355952d0fa4d042945aabe5e49a3e5045ba5edd2d52b29) (k 8 17 0x86ccc2e54327494ac90d495325cabc496b3811335ca4ab4c7c15145585c4b6ad4b7462d856d5a572315155a4f241d17accb493a6621f274ce9ab58792acb16f8dd1335c54514e51d356b4bc58b7dbab4a24b28c596ae70a2bd2d0ab2ee5a57cdc18652d3c9390b439693243d2657ae51f2f45055150d2b578b9ccd275e9260b7bdd2d5965c93a5e99d0c8bd3e5addb089bc3cc7ae7339290f28636e66a0a1eaf24e9386ca49692d56d3787a962f7152c5b56854b47d471b46fa4aa1a96a3c3e4e53458e96b3a9b434bcdf0b925abea252236d2f3fc9c929bf452965da9a5364e6fc5452c5cd66c2a6a4a29696a8ac3c9d5197c3e5349)))))
(br 134
(br 106 (k 7 18 0x25b6d1f5810b193a5e9184196d249d957604d94ee4e277334fe2a4ee5a95893a9c95277258ba5e2ea295b7274bd174ae9b391ae5b95f264afd45715949cced1593a1e8b94d9184ee4f494e65e959394ee4b0117e588d9625494e69a246afafca6b6c5b9532f319334bc97cfd4b9d86cac493b6cbf8bcc43cb44524996697e55d0f4cdb626523b390f22a30ad258cc52ba58a950e5f41) (br 148 (k 8 15 0x18a8526cdd12e51adc5f946629366f1465fa427b276578b76558131491969b28125e5f94649d6e932861a6ca2bd49a09439794b2bd27498a32ccf6db1272dca91444197869908af6d8914ab0c0cf2751c779797e518911a4dd2ecd734490b7d6e04f93a865bcbcadc84364aa3ea55868d18a6884898b2f28c314d2db1e4619b241257521b73b1a4505512175373364fa2bc93344578afa4926550aad91f72a9912f878da5189b6c892a6c8794657b14579ae8d2dd223145aa1e92e0449692a0aaa22ef4a1a4a913493f0a950cb7ad9bb615ac5964ea196f2f49662b112a25cbb4fd0f5ad39588a92de5e49db62769cd7cb76b85388256cbdbe1ada2a5) (br 88 (br 178 (k 5 11 0x9d91230c46b757954cc55508d57553512f2ccd0549113210e2255362b51ad9) (br 190 (k 6 12 0x12e4992a469233b654b6b2a4899a991b21a49129536144296733b665790a49da24b6b64e25b98b71) (k 8 19 0xa92345b93366552485339ca933b27299d7c4fcbb43ef2cca7317095236da4899a9924eb6aa25699a2b4194f2449326c95a4aa6f5aa184ed17d6ce489365493883cce5492646d2556e1158a19a79263492649899b39364ba524938f33952dc43356d229414054a46e8496a9290b324b45299a79226724c89dabf4919b3926682245b3951adb6b0249cc52a59a282452b485988a098acd6046ea8242cc4ba22f41484c520290a836d604a096a56cc72a4689cdc54b89))) (k 8 16 0x534314b7bc9e45197e5789b5596e61ce437d5661aa40d2b730e422de5e16e62cbcba28ac34a8b7519534bcc36d92159ca34bc999465096657b6c4ed2b9092ba5a5eb715ea4b0e82990ada02d9908d95f86951af224e97a4298b65796d8511b2aba48a4a0220c84a329290b6d3216a57956d92429915e4d9565dd2586485494c56e2ac9d95e50a642655f8aaf262d245faa6828d1159cad2b093949e9268a6245ca4840aa49b8d27696a2e91de4a59b696a2e98a4715a0a942dcf22acc35484c5b2ab20290a62695e44a8a255d2480a42ccaf2a4b6cb71565496d4c55fa4d051a41d6b4c56112dabad6b0c0498936afa9a68a836915eafa8268a62a914593a768aa464bd719895fa0d254b65))))
(br 128
(br 144 (br 168 (k 6 11 0x224d929aacae235cd2566d2bc8b6d5561535b2596925baf4a2a4a55559494b75e959364cae269a99) (br 147 (k 5 9 0xdf46db4cd2b42546b5b4b1176b29908d55db261aea17653b64b7296c397a4abd1be5697b29) (k 7 19 0x264b3aaca6b0d650976249a32932b104ca3eae378eebd0992acc346aca14b4cdb68f65c774dd1729ca9acad72969bb0d7a5b52d588df4e6525952d53d392c296a736d29ab294296d2458a7331c4a6c3657a3c8b88d244a92bd4d88ba6d62516527108db69fc17461a353251446d352d9492d5897ab7))) (k 8 16 0x5ecfcd55549fc954d0d592d1428d9a335555293f55e9aac93224c856053b355633917628d5949d265eca4b2ab224f655d5626a8d917a892e69a264b112723526d51b66694654af64a2956d536921ab25a298936455a4e4dac48d0d95265ea9af45e936a8d365a2932d1526fdeca69bf5f28a6fc9e530f0a1365769f9394a64f231b2448989794e69a3916530e72a49446925a16f2d2369b891234ce725c9537d528288d2bea94ea55d75525616654db89254c8146b736e668b8796b56d93a4a99ac892df59d2622fe4e4ee4a918524f26ca349b6d0d9c8afb5d24692d3493a669293328d519cb35aa0d21c8b22851254b34b711a5b952a308e3ba6eb3a2e6bb6d7b15))
(br 138
(br 94 (k 7 17 0x12514f31ac85995648a25751647128692795456713749d5e2448f949aedb129235ba6aa8ccd14e6b9421f4ad2853136ca6aaec393b1252529a896f2126e5393729d5a38829eb210ae24ca269228dbad9) (br 106 (k 7 19 0x4b579614c8ab3250accb64ac8b0a26ac2be92db68baa6925334fb3925aa6a24c2847cfe54b354d2db2d9ca8453496a9b39508e209966d052d5757253513490a326ca7508b69347d5cb641175197e6d995b54965a1c4a1468fa2772d1f73a13b5c8e32d6445fa848db6cc4d1) (br 82 (k 7 16 0xc4ae24ca54b92aab096d153c0ac32d5ca9222e5b97f554b69a50afab8ce466955144a14ab44272adb09391a4d92644d1647d0fab9aa847d9a33499a6aba5365a9519aaed55b51644b52ada9c4b9a487d2b54b127aa95acd68d041f4ad2e5b636d7ea5cc4538b728cdb2fd7238857ab6f22b5554a895a495d37e6207a28a55a329) (br 148 (k 7 13 0x12d18aa311a62c84bf17548682c496560549bb86628cf624add35cdf4694b244a3484d2b708d518f25054d15e8d5ba6425b3f49caf43eb2564d621f59c18d943e96234ad90b0ca1a4a9c85cab3555e525a683fa6687b752d143b2ab4d22894353539286692e896a9b6530cea505396345d53532db) (k 8 17 0x2b2db30c22549495569d987212dd5111f549b25c97e5693b1454d5793937d4d272a69dc62abcd95589728ca92b425cdfbd91651aad260e64f0dd6c851b74a11f5523caac8bc7d534694d07d3c8ab54a356e45cab5343662e55a9a8d152469458619a5698aa9165594e4d91b65b9568d2e92d374318a28ba344959a4965a24533365ba494c5a689b12e48a666cb751aab29a5254d46b0ca6afa6eadcd21fc5c94e929bb272a454adc6c8f28d19a90b0ceb410db10479ca8ea2549c9b2db28d210f6fa0eb412575ace8a58f26dd05210b71a3441a682dd2e9214e6da0d129d251f4b90eec5286823daac1dd5631952c36693b4946692a3e98a314aca54cda4ac250d042bd61286837d1ba50a92d9468c5284a092a44942254a16ca34688d14a9769a99)))))
(br 82 (k 0 0 0x0) (br 148 (k 6 15 0x5ecfc544df448af62b7a27e99ae6af524bd37ef65ac3d234e53b13756ec29fa4e9c8a6d458928a5269a5ec9cc587c84a5939516f62974d93a4b1f) (br 144 (k 8 18 0xad314939362c8fa56883a5c9362aac5c95ac32dc524d955855a242f8e28b92ad92b74947e9a15b4d47d17618795ba34082d1556fa5f64a369451b6da2a3555b4c518a44c959a5545d336e256d255546198a5bc7cadb1ac1aa261c3e9a9913125422ea8cdc95acb0aa4b165a112a4932c56695abeaea2b531b6862aac9cc5c99aa88d334995253910f9688d66d64d691aad0c52265a6695b7111a5bdf64ab10d95694226e5794e890a76cad2449f49b8af3894ead285256cc5694292a77a50e642e5c5095b894d9251bf0f29250c7ea2564accc425f555951349284ac96b2529323149a69595264a56d4b97c3d170ad194b52869b1f9396ebd) (k 8 17 0xa1a1e4495d9396e54ac4b9169448b24b48d5495d4bd72d527699aa293851d4358dec5edc4d587a4643cbb49e2f5910fac9734d13b2bd2d49ce6d38b949d690bc9dcbddbd519387769e7f570abde5b65ed972f2b1adf27546b2b49732d4ee2e27f179182a579a2d5cbd9729dc9e3e0b166afa56a9b7b172b49172aeb2567232d12dacad24c8c4bda5ba70db6f6f2c8aa2af87d046e9aa46ab2a6893c7d3fa08acaf4ace548d53466a9a46d061f490d1ade9db02ac96bad35b41588a0ab256ac72a2c4eabe8755f5320b136d365496e93a832d1f57d5753b6a8db574ad37458d23968faae99ad50d5bda469dd063e2da2a59a568cd1b4adca8ea5b559beac4abad2a2d060f39))))))))
(br 148
(br 111
(br 94 (k 6 15 0x3cad2308a32cea2989231d1669fc85232b22ad4690c5426761674996e966988c2ab249c3e4a56e429fa4682ac5450a324dba44a0a96a4ea9) (br 98 (k 6 14 0x874849da447917f2048756d37579269da92d10691d61a84aa4244a4a7e3a84a1eb909e95b094867649a6425a579264cb7495a869729296926b38ea4a9fa76919231736524cad14690cee12b1) (k 8 19 0x4565a45676b92d4212a9244995b90d4254a121a49094867696acd624b53b5a859a8cad2a49723a92a1287ac49da648ea1e84a9572d3212589324f96e1532d6baec5b96644972529054cd21588b1264a521c571624093252ace939dc9725e95adc2e53e479125489f5a8a95591d5894b6509be1d5b4bd3e4090e2a55621d4a14a98c752158ee493ad69fa6695a462665aa7cab23ab1296cbab2564ba469fa4e5a5234351548555416cb9d578b711d589665ad9526a393320b2149c3764ea2c744748558a42559730f24315a485956e5c8ad5748d58c242c4b54693549d5a9ec842de0a90c5676d1)))
(br 146
(br 128 (k 5 9 0x15ed32ecc335c57d0d69a7e6ba473b12f27ed330c9fa5ed7878d335e6691a76bd) (br 132 (k 5 12 0x34c498b15595a5b93f6197e6e9b64cda6af14757da69fcec5a6c69195e4ed47699ba619b71f) (br 88 (k 7 13 0x18751ca735cd32ec28cb929d7b1708f28c5195b5d18a46a14979849f92298912a95e963574b591f3f56d2b1a72fa4842cbc8f28d5f0f0bd54aba4295e64d5d214af86a465d8bd4dd438eccd1f0d351d238fa7e9da6739) (k 8 19 0x1baa917a288ea568c31ba8d174511d553310312d2c896a8aa1a569ba28aa662690755496e2bd3b47d5b4117a6e9b66116e5e9866da5e27d511d47b24c6eadcc309eb761e8fa468aaf552469c44cd4543d3f9888a952bd1448d3893b47e827927e5f9461530f4757a57a768fa0498887a2ebd4ed1f568bf34d31204db518d3204ab36d1e891725e96e558bd6b93f61a446990f48d0d47692578a94551d5ea765163e99))))
(br 151 (k 8 19 0x12d1a25c97e52d872718a6994b93a03210c39fa5a9ca662d4589a254932c337461b64db1316caecbf938b136448ab29931241ab58a49c9998aaf28cbb52d6e16e5f9a3275a4a317f3314653cfe86166b710e9f038a7c4f2fcb34c56e56ac52112657a76d10bb4796256a4ed969c344cd3f344d969869cfe860ced32de430517269a8649c57ac531484bb2456e50d27479492bc57a92b94c85babc2dd5e3f91699a1e771a645a4c7b14ba49769ca65a31d2769ca6e374a5535214c6971f) (br 156 (k 8 17 0x405051a315028a25052a586529a2af0b1699af3b20258cb51f23e52b640875c95ea56984faa2b9405ba1a6b93756210eb12bc5296a9f599566d8a51618aa4284a3ab96b8d3404a9364932ad7e21ad947d76a316217e69c051f2a4d1364b156a3c2bd2d47e4ea590d11f56a9a9691f8eae457a5b01698a94b51f5d896a3ed35f893ac47f2668ea0a8ba2a8fa1280972d36e9332edae4ec772969311db2abca590e5885a962dd2cd4d8ea431f68adc84a428a8dd8e9b65c9760af52d865a8b15dc3490c1515605b24742830969b746e966a6b44db364a6c863e21ad1374db3648aa7e93a428fb4e7699) (br 91 (k 8 16 0x147154ad454251704ac566e96a3aa2a1a17b158bb4c91a1a59d8f18d174890d18d8f45d6a254bf2c43b876afbd858d2ac33453d3fa8b270993462a848699a30d153152f7095164e15f0995d2c2a491264d18aa0a808d12fe1a84ccc52e2a52e6634cbd374c32fe4e958c7a66a2abd7352449d33a4c55a29191549cd12ee2e3463e4b4d32f4bf35cc314953d338eae68b9278fb464286869843a7ad12e5ba5d986af24c93ac65fc7e124cd454b6034d) (br 86 (br 176 (k 6 13 0x4f42f46a1445d234d94249e68c550117284c1453a030d0a93462b170c357901c090ab2901968a56c86dabcd94ca3e11a61c550147d7b4d) (k 8 19 0x315271b7350a56c92696a3e7b121505316c9ba375a234e028f24286a1280a8c3670256662a0932549a24fc5c94a58b6461932af4ee12808d11b509828619c495404a7869279185ec9d458bd0c36cce518519febe344bd374db30e6a2f64e1669f2f5a656d376286b9a662986549a315404b11725a98a618a557c246294f0d27ea2c5e87930af4ee1282981425555a62a919275162e4849121a8fb44dd0a56ca3f0922ab910f4857a4cd4348e5b01a6e244d8d19a8d13750d938d16290952c809a32722a68a0a5ecce877f0a56c8c3295a25c85ab651f4c97a5a541808b9264a93446c95e9dc2498aaa688da84c150112ea394f0d22aa2c5c93c8e87750db30c5eb4ef6cb98aaf884d8d2d51486b023462b3f21286d2e876b)) (k 6 14 0x2acc5294d734c4f956478ee53af4bf18a5f97aa918a315bb090dd34d312f5725fa13054044ad7284c74163676297ea394f0d10d9fa8b17)))))))
(br 144
(br 91
(br 104 (k 8 19 0x86ada6056d9e949139526da41115b6a02a49a44b95ab90ba915169a534a6a030d1f72a21a5d1224292a2ed3712434ad4f49e9895dd8d8aa034dbe8b6b1a7d0b98a98aad2aeb0a9abccf66a1749ca569dc34adaca643c932264b92d4ba202992e5091325a942b297284db5bd6b42cc97405154c8f284e74fa2822eae5091e4510c38aa655a2769986c142660abea8212634a5cdf2ec6fa155a2e842d6499424a0ce61a45d395067ab12969790529b412d55e9c92f1154f532afc0879b28832554d4bd39508bb10e3fabc93ac29592797a9b7713993a4695a9a3f13d3a8bb1e4ba62e46931d10a4993148e761a5421a47728472214713c8b348c77312852844aa6f1f4c8912841fe0a8e901a6a64c6a3a79a484bade93a665dc8d312a280d348fc1e128d) (br 97 (k 6 10 0xad0995ac04c5062a024a8b35720286ce52e273233153157ac4429268f84153ab6905a6a5b574b9174dd27b1893a56974be96b9) (br 98 (k 7 15 0x11d144bd12d9a80fcda81a68ba4e8318fa3ca045d8e8af2757ab9524102a4c749d5c840ae57a912348392e274bd4757299097aba9645d2b93a66578996fac44ee46266d24ed66284b94dca0c7e0eb0856ac4a0b42bba36ae4d64b09) (k 8 17 0xb92b4475724c879509574cd0758a8c1b5072f4ad50883a84854ca1245d0710b2358aec1e55a06a36c74990f21e53246ab542a48604bba493241d572ccf2a15e89ea0aad849074c45f2cc7b2668ba6e9da4b1515a8ece428e0e368bf4b15e48c9c50559535774c9278e8af82a5d722cd070590fe625251f8396657ce45560e59a628bc9c9795383ab74b11750a5aa5a4e8f95e0948d55d975556b11a56d84dba4f2513a56ce6f2142499e5551436bc98793aa5c838694b8be4393ebb58b4c969ae428404ad98a46d7588569e56b5090125d6a28c9f264912849da5a57942d35c8a1424b15d869922a14157adf))))
(br 111
(br 94 (k 6 13 0x1a4dad3314b3509e450d6422ad335c7950a4a62d2409382a0e50b4c8d49cc558a244758a314792250550a4427d8a3151249c56a7ab6b4cd70f2c550a641c59a318a1938b3628a32848b2cda6b9) (br 85 (k 6 13 0xa12c4af0a158a3a2c4994688d2ccb1a88c62b4fe344b0a7a1c91aa14966acd12657ad457a7625a50cd4631432766ae457aec509626896a5d936d7) (k 8 17 0x3145c95a2e58b350af68c74285a2142d15a8d15dc145d923629a695a4e0eacd174838eb1d26b2dca91d20e91cb495a4e83a46872464752d3a94706075968ba9ea3a56b4c3ab3457942c513d474ad69aa2938a162946e224acd4f44f4ad6993568848b4d9b019d896cd49ab5cb52ec2459a4aa3a2565a56b4c56a3a96a6e0ab1142568896296a2844494292b34b521243a76c52ec2b5664591e439365db45628d10725d6a6294e6b8cd35cc523c91a1c928d135ccd80cec544e2469365a8974fd312d5074bda70558a4c2ccb95085d972d1316923b90a344bb2d4b95788d174aab344de6a9dab424e8291a76809019acf45691a0e2d32b59b050a8b4cd22d88f4990a344d357c756299)))
(br 131
(br 109 (k 6 12 0x50b14ad26a46a4e1574994296a5d8ab113eb50c54bd1726d625ab5cd920a18a4dcfd46b189ba591693ae426cc5a5adeb189b3167e0cea72acb3939aebd) (br 79 (k 7 16 0x27a99415410e29e92f6d2e4ad1365cad4b10a5a2aaf214bb4daf44c9656049947e1228c4caec975c85169a8d14d5d95a9910a5daf5b2c523a14b579268fcd4e22ccc626735474fe16d23c716ca3e429429aaecb52b4ab468990fab2a8257b658ad1097628975c97ad7) (br 85 (k 6 11 0x24f1d4145e5255c93d50cd4434b92b4a193ac450a34509354757227e972bd6224ca14cb145c98abd0479fc8b116973b8bb5089924e8f1372e532479fcc55788b49b443b8c65d916266c551936d7) (br 88 (br 83 (k 3 7 0x45ce29391acd2d4bd) (br 107 (k 5 7 0x4bd26d323c498f6a310e4fd174d9a6bb093ab88291e7b24e7e97) (k 8 19 0x334b92f4c51224c926d326a9397249da21dcb30718ba0a284d94cdac8ba0a2e93353056a0cb31f9323986c53d3f8ba0a4c9bc8ba0a4ca4cb5a6ea9a9649a4e870538b90e829ec8ba5a3d8ba4c9d5a69703db4d2e9b2c68fa5e6de66bda96ab87b24cd931453234734ba8c1f8418a635dac1b17da69aa4e1c4a34d91a4d52726c3890a3488ed1132d343aec10e44a65765c97a434b92de968a2716684cb4d271424989a4ecd5a2628969367524cbd17a669b2992e98325f9b24d4624e509d4b92ecbd5448d3150aaf09b49d7622e7123527668711548d2cda28f))) (k 7 14 0x12711ebb2cca31324482695a691e4992251e3bb4c0fc931664c94b51a1da6b9096abd725db148a93611ed34d4c55db5c29caf56a920c2c0af68aabcd714946aeca32daa4e2536099578f24593a499474b26e9ec5456aeda62bc56a3c9b10e21d3f4d91ebb11a97a9e4e28cbb35d8ad9)))))
(br 146
(k 8 16 0x3155118a4da4e290f48fdc4b51957d34c36cc31753927d3249cd356d04aba7625ec38f9572be1e214eb351ae2bc8b34ea6978a72fd864f8d34555a34d46bd2e22bd2da089b546b255d535a52f4c53f9a89ca6b572a73b4b4adaaebd13b98ad2add644f6ae49e7696d062e10eb30c54eee23366a97276aaaa2a4cc63e272a8d657d4fc6293669aa34186ac411e8913e9928d7a5c8bd27c2ed6b54eb6c2a7e9928d622c54d24e9326aa6abd2d2b2bcad2455325caf5864b44caf5ae2b4b68899aaf4bf26ab91155ed45b608d34d125caf4b166c0430c6697e61a14ada669baa6af2a224f5734eb6a9a4cabaa73b9a9374ad45524adced692db35ac89395a8fb0cd734c61956cd13e3aae69b09)
(br 156
(k 7 14 0xbb35cdb2d63daae47a964bb0ca310147eae538619b666d5caf19b3b142d92c69da671f4c83653258a0b5b1b29dd3c8b9b35547d5a162d736c8f8b9aab34bf51cd427ab12928fb0c9da3ecd1554d5416196a58b64ad8f29fb6d32265411a2399865d8e24dac55b270b54c93d474598aaa6acd4c51d4353d2c8b321a9ecfcaf1fa8d624145d8a13651f24c734b93b4cd7e1cd3eb15691ed3)
(br 151
(br 81 (k 6 10 0xdb202cd1ae66976c189f8ac93a5cd4264894d59a5f8a74ddb68d19a6d9fc2c54d448f6434d92e67e59b141bcaf5893ed3) (br 86 (k 6 13 0xf6d926617655b649bb6cc38094b87a3f351a2669b27f2b6808b186c9c449a24c9b258ab2c51373454b4f8d727d62d3) (br 66 (k 6 12 0x20268a24d923b49202509a3351b26891c5998c6894217db28d1a27f1426c98668c9c689865cab28e8d1468b93648fb446cc066a2c4bd4d5014764e48c7b2cd8a99) (br 61 (k 4 5 0x1fd2734c3998a2ccc5939a699) (br 56 (k 6 12 0x4d602939a686a245ea9a49d6269d24911624fb44a1028b0d1a349026d8b88d331262a2a256147d495ea0a58b6434501434da29b49415454d46897262d85014351230c9f35e465bd272ed6699) (br 51 (k 6 12 0x53a343506caf51a669a24718c5d9b67f34655a7e45c9cd30fe93857a345c986669b67f13f619b727314d344846aed4b49d3534cda1a28d4d45593f61c9e4699) (br 46 (k 5 9 0xd9234631fc6ccd4d310d19b1d938d9344b53351a624d99a98a365a699) (k 7 19 0x2bd9a398a75da349a916631fc5894268aeaa6898a9abd2c5b32717ad31b2524934044764e629a69ad6c52d57606b7bd20286ebc86a9ba120286e4c36e4e629a78526a2bc632ec8f939a662ddd120fe4698a93a24be26a6289f69a26d24150149d0d24e5f9f90d2ac55b3457b441dc3b4fe4e9bb0cc535e4634c57b0cdb3156699))))))))
(k 7 16 0xc30c52e53e6d8af2ad86990d128509939a66c89962d0415693afcaf6c9320874acd2d95d825c896c9329f6289fa5d17698d16185798a5ab649930db68d0db30e6a30d3669c1427a69155612c331069554db6d515b222a44b5ac4b66b2b490224636b6532488995093535cd349c93d949f30d72bd)))))))
(br 108
(br 132 (k 8 18 0x1152c42d4c5559323454a58ab42e45c8fe5352a43a9cd32b42449d5389756afc5f95a5ca025354b988ba3cad4b129a9f91e98aee4ea294d225612e4a6d24b0aead0a8aa08dba6cc63e29aae8fab92650d2b2ad1b6868ba3cab282b0c5055a5191a48afe2a1574ba664fafc49cceb5aee46d506a963275d9a21b7274dd332c5722c4a6a8258a7a6dc9e62162bb3461a27cd7918a527c6aae4af3462a2469f5958b07) (br 128 (k 8 19 0x26a9593d91a4e86aec86a4eaf35c8690ed134c82a6ab528610eabaf4d3344bb2fe2a95a4e5756f1a7632ed454fc69d5d278b91550e46868a5a7a6d95e68a950d2d4bf9cab45f850ca59ac3cbb13d5057e2fd865da775726b3927a6dcfe2e9995b50d3117a4c5395facf17938bb4cc5dcacc32d61a4dd338289a95799a2e5fe4ebb36c56b4c539b682af429e1ea597693b0ca5a729da664c51a93afe2a13652a4e4f5054b8de5f93ebb2ae93b0e46d51aa9b8bd2e6862ecbf9c852ab47d09f234aba19aabd2724d952bb22ebf8a939354a1cce0a1a65fa6f3917b4396a5686a8c24ebd30cd12d44b57aa094aad0dd5e96a68986a69c47b1355e97268a146d94d6196a68a642f4955396a29d276193549d7ed587a462666ac8e0b2f) (br 130 (k 7 14 0x139273352733322f2d4ac4e65696c345dc8d1f25a2e52d4ae2e25a5ea66b91f53d2862a5152d4563e434bd2d4b91ccbf10d526a230962bb4ce46d52da54a665d8a5265a6579a25e89ca7abb1725ecb62e4b496a8b414ecbd9a7331a3518f82c5772d868a8ccd3935e470715269a6ab093b5aea2a5869aa3075365a0dd548fe9ca64d52353550e464e61b2f) (br 138 (br 131 (k 6 13 0x282a5093d054abb131263595d8a0a9c9327d4b22db6d507f25487528d55cb4caf13d50d3b45d27ac97145d6515a5cd6662bd3444c91a49d7ac5) (k 8 19 0x26a52ae446afc98ab240af4a09566d9764c828d4b36d915869a28ae53d3454a5e8b96545cd65412fc7198ab40ad084515caab414c4a152935408ad578a32bd3d27da6479a22b57e618c326a43b44d34cce420a9212743ab4a59889ecc4e24089b24c9752c9f0ad3f89acc73a34a8ca70a35393edb5c89ea635b524a71c45f1f48121a2a8fa85142891428d244938d349eb6ceb0eb95f827d7286b6c794f4bf61855ca21e9594694396cc4989729ed257ad5)) (k 8 16 0x25e91b0c38959264a32b75a2a4712e9175552d5249113759ca8549a64dd6468aa269c488395b274b523beac48394656532752721a30728d628105dac4db83a5e8d0939a7314b65ea4946a888baee0f6515a838d12d5326d8525394ccbd874d10e8b932204714a80b64e3e9364fb6c95a8c795a8bb2555a1c4d326c6911e4b9074c50ebb5889ea768ba6697a72a4d342354e49d3b4be93315a5235f8a70914b54e4fa54a92fc26db65fad586d5)))))
(br 128
(br 146
(br 150 (k 5 10 0x3345e4b9b8ac57d48c8d08fb8a2a91af433512bc9734d097aa5395a6830d) (br 94 (k 6 14 0x6dcfc2cc81ac8db11acd19b99137691225359a7111ab4ab466a15121b6b35353f4c85f946d326c9f5c9355f5530f48c11a3352269ac8cd36cbf1c4ad2151228d725548d4c95315) (br 87 (k 5 10 0x5696a4250f58b0cbb2e4df0b12a58655946bf36c448a92e68248d62cd) (br 157 (k 6 13 0x93aae51a66d5505310d52a4ab66cfd4d26aa6869aceb25a9729e8b1534d55f9b6286d536cab167592354d66c25232ae698cd2d67e93c5c36e822e49eadcbf6a8b936d3315) (k 8 18 0x2c4a90a36a96e6fad45bb5c1b45757daabf162cd36c5496e25c7f5361291a2ac32823a8698e75f19a9c9b4db6a89cc5c875890f2bf2737d3f1865c9526688745d63573485f98689334b524484ad2aca72b12a49a28a9fd7d7526451b6c4f682506e22c6b26353d9aa9b57ea96957d7536c2e5aa5b88f6191721d635718699e38b4c3c5f99a69c9d3f16edf1ae5f86d20daa4c9b634d6e5559723d8757dc94348d2f22e47b2ea1a4697d5c3559a5c9af3fd58848de4db549ea7e9cac493a729f9394fe2e91cd44893a4c9734dce97b4fcdf16ed325ea314387a12a98b92d67e1874334e4e97a4757c7a4c84b2abe922549324688d266b22fcdb2dcc39aa9a2d293a729fac54d1866d9ae9926aa684cc3e8e5367e97a46d549e04668d716246b4ccd36c99aba9a85)))))
(br 139
(k 8 18 0x994edaeb92f42f67eabb6ccd51434d274994243cd32ed3f49d7a9d8bb43d45b58bdb093f4ed2349eaead0b92f4bf6997636cb91733117b3748e7e50cb4af25ccc53f5053d17ab2cdd2b878991e42866a9fa8698a82b99389922569a2b541aa61a5d23ab89ea7698c5557699155d91534c69a8642942dd2f4bf126c33564eb707a288da568f26ead219a69cdd354ad4624ed51aa9924e699762c48736cab518dd5bd946a94a5d96e6d9325b1764dd7d564995053569a4fc724e9f9762c535265a7b916e699aa518da4c9b7ab0a1a94b1669a66d96e36d464ce754249c6a932d34fcee1464cb4d27498b15343f8eea2b54db374c333a6ea7ea6a8b351ba98c9caaacea1c8eae3553517f574fc9f959534d598b4c6ea469fc9e7739)
(br 135 (br 111 (k 6 10 0x24c50a5a4dae4dd0a55654d59972157274ad2d589276ab3426566498a0ac5355365a8ab4c45497ab8ab33692d1) (br 106 (br 149 (k 3 5 0x1d48757d4d27abd) (k 6 19 0xabd3d311725e99b430f266cfd414f53717b52d5b34cc3ab8c1b36a39a6af987572969ee9ca2e4c67b9aca5e95bbf89aa8aa0a4d65216c2a1c9c5eccc4c49aaa293aceb249d415cad32f)) (k 7 19 0x3352b156af97a257695e495d64b94269aad0ad95a4e9926a5e8b316c938c687b087fba8cda68bf36ccd3455a4d5511a4552347f1e55919a5897aa9152ad2e4ba29aba95abd504ce26a93aa28916453692691e56905f3749f5eaa4448f254ab4e230cd12b4f6152db2b258b5ccd2e4d14282a5b6bd2fc226865c8bd54b35460ce2d94eab926c335cb50a96e9b66baf493ae5332f))) (br 138 (br 147 (k 7 14 0x2f44f4bf61895689a6b7141a4ae6b297a2249917f092e55bab8a1695915f73a594bd55f2611aa0d5f124d5334ed41bf93d27a1eb22bed6449d06c229e86d526a9e8872ed3d6a9ba698a5235593559adf) (k 8 16 0x27ad537c4153d36dab3113d53d5fab8d72f47f4fcaf34c5cb7e633b27e29f3f9ace44ee6b4b1b626a6eb7e7616f3b6995e688d335d3b5e99a61d0c4fcdf829b6a58a6ac2abab45eaf22f69284b54579466986b956a3bdadc35cbb51a0adf9acdc9c8bd30e8647869ced435b8cd6f86b9a666d0c6b97669ce4df9fcb4669a6414bf55ca4a7682b44dd5b8bd35ccd3442f5ae68ade861a2b735cc2aa75752672172b74dca4ae64f505aba76d111ad7335be16e46a869a89150d5c66834a64cd345765fd244f56e5fd4e6b8b72cccd2feaf3b1a65b9594155fa1a6abd6accc334dd2fcbd30d5aa18619a2bb5bd4325c27d3368986af5b8cd086bf4cc8b1cd3f10a5eaedab23)) (br 130 (k 6 14 0x4cc9fa56a19865b9bf2d272186a92dd4396cbc5b8aea7a5697e66a14a15dade15a47b0ccd5795716ed5374cd9986bcbcad16655c8d2f576d59f85b95ac335e5b23) (k 8 19 0x604d528b6527f3b0a2cbcad1456696e5db7eca272b72b6b230cbb29532564a3abe2dcc32eeb6d0a7f492933112f56eaea492b59d5956d3f9dce5ab271be6a859a62528a5689bab75845bd0c9ca8630dba990b1b2ab29a8b114aaf162acaad9a5d855d6644a62b1245a6df2b29aaca4d53916698ab7570fe5ad94ee504ada7f5f21c7516a994993107fb6abb354295d56d3f9db564ea6c246253154b323cad2bc92f27eab4ec5494275a0889526e2153854c53f46855e25790cd2ed465b95b415f57158cb4a1a9a2832f534d599aa2564ad26457c992ee92aca62d5939412b543968c32f63fa4e999766e9ae5fadc4e54d619ba991571b4b516d8764d2e334fe39af61934b8ff57b7893afc9b27d169f93b999691624cd2576d584c8cbd))))))
(br 132
(br 143
(br 106 (k 7 15 0x1512dcbf2ae5a96726cb530ccd36cfe2fce62fcdb33c9c2a7575152e39d2c20ab327c82adcfe39ccc9891e59a0e9196e5f94b2c505334bf9985fccf1a16e83d9ca0a6705334fe2fcb14956a4156752cbfa2aec2c52a38adab08fa25c6f1fcbf5c941244b1568912c64a2fcb198b4c5c8b0ae555495020feb92b6822fcb729a56ae662488a92dc5b94d62a3) (br 146 (k 4 9 0x61ab49d1726297e6e99a6d94761c742667b4d) (br 131 (k 6 17 0x2949cc74b104ab223cccd3128d4aa0a3a176a52d4932a67a2dcbb2d51d2e5324755325caf58b4c578998f29e946b72e5a6dd1414c962c50b18e9272355fa6b34db) (k 8 19 0xb92ed6f2fc69a7cc3127a69652649ed050514f2d52a2ea624c60a4dd6d5267a14467284932d5474d69891c14995042bc852d497689464cd34b96e8d15d84bd5cab9575796d6349cabac6939fcbb61859a9ad35f8d5d5c4f53119d41abe4d7b58d4b2fcbb28ed61734d2ecbf176c3b082553258d056562adc344b98e8a5aced1a6a8234cbf30d6214a8eb4ccd36cb15193d27ac313ea0986dd282619525cb34a0986db2c53230c8a93b412c55b39))))
(br 157
(k 8 19 0x13916e66d3507354628d34fd4b4cda2ab8a1544d19ecd4b1a96abcdc5956e599564693f588b195ab32c6ab2c533668b715a9fac58a6d8ad133b2a725aadc59ac5a6314cd36d7e14d9ca835517e5b8915cd244696ad16ac9c68856ac45fd349927e544755969a8a8bfa4b564f0d1a2344b96a9b65fcc5450dd4fe4f2b0b69fa663987f5bc431cd3f4cc9f6a85b96c431ccb96f9ba2b2994d4b10b78359d8a27256ac53323493264d5266ab6697f231552d56919a5c96e6d98a5f852289234c53faaad25adc49fdf56215a62a7e5a96e5c8c52e5b65f95b69ac4814c66a3369a33428d7e5499a5ba04992e44094433502610b734eaeb4a664fd464356ab117e9109393abe1871a268b93a981bcd845f9336dcc5ab25)
(br 87
(br 149 (k 5 12 0x28cb4a62918d16e9725d94662adc82ab42a59a599722ad6e5d98adf1818e9622ce6b25) (br 146 (br 142 (k 5 9 0xb726e5c5a96e5f9a68f2476b2ed4924e9ba4781) (k 6 19 0x988bf91832ad25ad5d49a98cd4f50dacac46697e811628d1323a8554a246b14b72d41448d6696a89194b92ecd336c5bb0cbf588c337cdb988bf40cd4334b5a88b51d6c2988cd2d502489734d)) (k 8 19 0x53437ca39acfd391571fca39acdc5997225505689ba50cab6697e629b7331869a962a0a8699a9214a58b34dd344c583868e3da30ed672e57b374bb0974a906689bac33156e2948d27a4a99a9921d5a2aeb1264b72ac589665c96e5d98b7b245bf2714153499998619b65fd3499564b193c342746d43562167b293e58adcad828292b1434e246952df09958957072b59a16527d6f051be8395acd6e83f8e2dd0dd828d143562b713266a0aad61858adc85162df2b58a5fc8c0c5a1a736f5b859cb1a1a46bdade4ea59451a693a2a9eade6e19a62b03370b32dcb92ecc5bd923276f821d6e4f95658b44bb0a59b877294b393b4c5896f61d273f88b55ad2cd8386998b37518ac99b2ae86b9ac25d98ab74e6671d15b0f)))
(br 80
(k 8 17 0x5896a162df4cd6ed1162415a2bb2e45b96add10721d56999ae4b976cd26aa4a8ac52fc19a6dc1c39b7d399a941334bf36e9a2eca736cab19c699725d97e6e98ab717e8f16e5c9766998adfb2c9c6299a5f9769f94d93a669ca630d055a36822349e91aab9a8a6a34d226ab9374d13a846ab4df17eb724e0a18ab74c89959491a62b4e053e2cc4aadcbb2e42556e59b44bf52c546fc3c29b43505374d4a1a6eb0ccd235b93d14da194b9aa832726b470b1699ba629a2c7cdc689af23838586f65aa8b0728c48cfe51e0434ef636a8a51d26731d10d5195a9c84b9465f9ae5dadeca26487a46b1295bf2b)
(br 73
(br 171 (k 7 15 0xa314151d66db9a6b382556655b7c989fc67bd84badcd537c951a707a58a4d0547a19555cd4b1a65f987355f42cd0e318ead559459eaabed36b72708f37c9758aa661afa28daaa6cfc315be6a8d550d535654d9289faa6a1c966a0fed537c5466aa6c96630f05b1bf7b52c8b939314967f1512e6f89735c674fc5bb7cb619a338b7270dd5b98a66956df2fef62fd1723) (br 178 (k 6 11 0x62b7cb7bd8d537cb73f8b75ac9d0f0b55ecdf93a1f1d20e2c4b333458b15be16262b7e7f2307521d056a96e0b56ac9e732b) (br 192 (k 6 10 0x4d54d4f67f25474bd89d5e4b35a943878fea0c9c6fa7f2314193aa29f8df22cd3bd8df22d2b52cd3b49275ec7322cdf34cfe4ad4623b255854d37e1f49) (k 8 17 0x13f28ead8b12e4c33549ed367e83c94a0a7b1d3264d74e6f96e4fe4a4fe862447f2d60f2720e5ed931cdbe37d259fc8c1be5bdecaa8c6529a255a44bd916399fe4e27283c9d259f9274e525958a18f6479469fc94df8788b1434e54d59d5f93dec92cfe47490a6a7b3f92a3a27f2541d431fcab938c98e6df24b3f918a1a0ea6a732713993cfc938e64592e9fc8d2b43c49d3f5886aa3d554fea298c9693b910750e4e8789ea87278e8619aaa6cfe4a53d3f918bd94da1a972714392946a5c3d4f14d93a1e92cfc92a732b2be83a56a1a9e9fc8e93ab05161f4726a9ea9b3f92a3a4d55993866b7d279183f922584914c6f6a5c9c92cfc4fcacd0e4b0f24a9ccac245319392ea7a7f23a4e749f9a612ec3a0f3f34e4a8e9415ec4f52d672cd3f93a4649cd34fc93a9669b548f24aa31662c58adf17b93946b727e51c1e938f))))
(br 66
(br 178
(k 6 11 0xd511d4d502c8aa298ae42ad05a88bf41662891572bf3393a1e4e63a57e464d53d4e5313a8df559314f60ab12729e8490ff279a92399a1a988b75a47f4ce568789ad2c958a9234cd3d4ae0ad1)
(br 185 (k 6 14 0x30e99a7f230b1acafa9ac9d0f14358ac25f5319aa9b2514793a46495439aa7b1d27a99a468a8ad95659af6b3c9c99c8d0f4566a4d50d43c91cc45fc55aa4c498c969a4fd4b4cca334e0b57) (br 192 (k 7 18 0x37cd31234952b23d7639ac62c64e2c5be69a7e5b08f1cc6737d3f22cb6370d5416a25497238b6268a627f263690b15463a98a1a8aa8c8e97f9a93554686a6c3c5653551d4d56e4e5366264d7b22c6196c7f918b1102a8a7b3513d5bd5b58df54d9289fc8d4b51e0b57) (br 199 (k 7 12 0x54d0d1aaa190f68a63351334ad62b09a359091e0c8397f3d56d6241d25d0943a8959b0c748e96eb09bf051a298d3468aa2b0858cd54d938bf2c66286a1e286b1584a890298cd57d5364a186b1255672fd4d9193348e0b57) (br 206 (k 7 15 0x1053544f66e86a1e9fa6643e5691ac441562a69c4628e3612aaa3a1a8a8bb23e3a9ad449aa9b3129aaca0a58b4498a2a246d14c69a34446cc50f48e6a4d6b24c64a50d3f48d334c4d55896b5346fc8e0b57) (br 213 (k 7 16 0x175354afaee50eb2be92b48d336a95b4cd3d9aa0ab1105589842b73541562711438e9234760a3566b515348eab26aa0aa88e36127e2464e99a568aa1ed126aa6cc499a468a8ada1e93ac481454d14c66a48d3129298cd5aa354d14c69a2f69fc8e0b57) (br 220 (k 7 16 0x474b6a1a91891c954341d398eafa5a4a34cdaa82ac45c905589842c4b98ea6a82a9a712ea47551a1ad683a9a9127e99a4e95a2a87b4486a9b311a2344819192348962247355366286a1e355592c4ab938b1205355f54d4c64b57) (br 227 (k 7 16 0x414d5159c891ab4afa5b495435aa4cc6d43e6a82ac441562611355f505589c46453d5b5698e96b4e575be93d23e6a48d354ce0b515349993393a565362a87b44a6cc44cd3f48d6958aa2409a28a899a1e93ac4814545fa7b313466a4d50f4550d21b316a8d14c69a30cbf48e0b57) (k 8 18 0xa35a63a92a4693a6657ca55ad4387ac4589841aa8757d05589c43095238d849aa9b310da95a4e3fa6687b44354b9315223891d4d505a8859972d5294c36894d989255d4d54e44cd0d055896c314a25c8a1a7283c749fa0f59355055889aa3a82ac4e2172612a471b09334ad27564b143da2536623f0d531522389354151da886ad6c91b5c51a7283aacaca3aaaa550558a6249d1543da2771074fd69589374fd1a99a468a828a64ada468795993ac481454619be69cc48ab466a246a3d55354c50d43c5cc55aa3549ea1a8ab4531a68c32fc2dd2e999166fc8e0b57)))))))))
(br 164 (br 45 (k 7 12 0x1a254adc6299a990e2989a24896e5fb544ea7a86a1e355398e91d1746d2753d3364ab117e62b6c2ccbb35cbf6a87f52cbb5bb0c21ab1669a22c4dd1be99a3a3fb445494658b4c995b8d528cb75f858adcdb62829e86d51c52514c671ec3fadd8677) (br 38 (k 7 17 0xd129c69923689bab7162549a2cd19a34ca36aafc54b145bb0c92a726e89ca4ab136c8d13a4a91a549a2d5438d1244c635498c95393a8145ab51474a5185311e4ab946b134491c18df41c989a2d516254a6248c9498ce6be354df828d1a69a4b9) (br 31 (k 6 13 0x4a8b26e98b4118a711aa388c3510bf3898a30a2437553310495ed3393a562d6529b4a38e92537e1eb116ed10a9388c237d4d41e8298866afb2514699a62a0c3487c756214a58c1cd5689a4b9) (br 24 (k 6 10 0x549c46116e5f98a9116e83a9b4112a668519961a4351237cb762ac53129a2c60e6ab44599a2558d534ca35b8d528cb75f89713c730ce479fc93a7f252dd8626b25162df146b7629dcb9) (br 17 (k 7 12 0xc52a45198a5b94a549c4611bea6a0f411bb310da0f327ab8792eca5416664354687ac46faaebaa9a5360e6ab445f96e6198a2dccd30d3230c894345b97e619e446d545f9945bb149529562294d5157072dda277) (k 8 15 0xc51aa5b8b762905529c48698a6eaa4791845d56e315bea6a0f411523c9bb311aa549ba2651d62a441453d174cd13a669964a1866586941555054a882b34beacaaac351237cb762ac420a716fad6abaeaa68b18385d475aad11526e892ac59a1aab1294cd6890719ca32655635458b4cdd23a91b456e1a6d528cb75f89aa3b25162df1a258add8a12e0cea927cb329cfed50b12a64e91a7f252dd86772625b9222545da7e71225622254a2830d275526e8b16689ac958a37d43534bac1c8ea9a2e91ad5688b335cab1526e9a2d30a9699ba68adc4356268b346a96ebf11d519be2c56ec512755daa928f65bb0cee15)))))) (k 7 16 0x344dd314bf34d6e838a56f8956ac9c5ba0e519b69fccc1623fb550737e4f3114d51e4e9f9412c6670d095345aa55c3c2fdaa8387f5b8b73148b23cb36fc8c34cbf20e9fd7d6b2d35948d622c6fa6191a2dcdb0cd2fce2448cab11325bb0e6a2b7354c539514ac9b743262ada0f474fd236a85996ed530cdd3369b25))))))))
(br 104
(br 130 (br 138 (k 7 16 0x6647915d83aae6aa7aa911d27d665d9564cc99d5c99d34d75b8b32669aa3ab72edbe284a96ad2448d1d34d35a4e0448ef641d4d50cb7356664ceae20ea69ab335ec99a2f57a0de44f5522ccbb30c3c952b7356937106a96f4999a2e41e3e91da49aa3e4dd418ed84152b4d5c8eae48ed25615b91d4f5aa1b45c89a2a483439669bab51d8396929549225bf310b355a86618a9245aa0aa8ea646aaa56f51) (k 8 16 0x34d591073563e97a3a91ab3332665153b91b7d6323e8ed7448e621235491331a294586ac2ac844cc5598bd5c97a7aad85bccc99a6b2f3563e9584c8e26ab0edf12f548bb5b9369acce464cc99c7d2fabd242ddbe535762edaa535579994528258a63075856b5342de66d58f84ce47459792f4ce3a48caba3b3351d3b868acd5cd38bd449ea664c561266979ab495463e95a1b4b01160e6a8b7314de2ea48bb15238b7d35152a197646a6b2f2b6473f)) (br 134 (k 7 14 0xb115ec0942b2c7437c8d354ad54895a5e1dabca125f5725f3b4c86ec55174aed3410b593a7a87a8a5152f45d1d43e83590d554912b4ab2938a0aa559225692d229ad883da8c4a82a956452da49a29a6a9bf5b2b2a6a153b2f850a825ad65691e6da534df6ecc4a0ab28e8ba589aa51676162a68b126cbb6ac9d4119a98c56af39) (br 142 (br 143 (k 6 15 0x52cb9585315242bc9f2ccc32eca62c491a2f3d59d4b5b8b5b58a5aceb7338f622eb747ce4334b152e7291a6a59cb1a0a63072672f2728a8b7a58a12d4a2d053993a66d5) (k 8 18 0x979a6b32acc50fe69adc2dc5b34ef6b1058dee4eb1893adccd34cc548aa249c91a58529666ea64713568a6914a5585d1c4d21dd5b4545b50d330f0b397879265494bc4b976a4ce56e2c56f58c58d454b28b41455310bb5b956669665896b39838b5266b76aa844bd072ac3f91750d3d52d2e5aade4e24e9ca2ab72947b12f5b99a62962990b55b94a8f699455ed6f57493d454b28b414553116b396fa4c5164e3fa662929cc9d7759d374c65e12a4acd643963796256b2e45cd8425ea3592b25883fd653da6d25314bc5aa8a51455ad6ca5ed45a4ce56e50559245511325f692a0d153126e5964ea2ce5152829ca629bccc4c6725cad5be2a27f14352e92979b491504b50b71fc5bbd8b12556b392ca5c595a4aa2a0d1448c560eaf)) (k 8 13 0x1525cadcc310e3c99a9e87952c1e55a5cb353da093d59662810c3a48b9336721f455d9c7927261a4f4b29a6fa863ecf49c9becda09495445056e872a33d0f661b366a990c3a58a0a1cba1ad399e8ad135a9186992a45596661ce59a5945c952336f29ed04a14a86f95283b34b930ca6aba4d67a43837e833d2eade924f56598a949da720694b95248a66b710abb30e9621cba13b494e4f2272791743c922b705d5b93e6baa49cab487b0ca4aee7ad5))))
(br 92
(br 160 (k 8 18 0xa594b2d274cd12657ab440932954cc377172ae5b6115ab0e44409ab8510266d54dd2d224683ad36d0d5bda4699de5618fc7452e5a87975584ad2966dc1c8e8da5694b96b54df8aa5f3122a4f96d3751dacaea9191527e9395edb25b59303759ca5f251a65da7e4b543555379c9334ed2d0d2b6ab29aed596aaa3eb1a4e9bb318aa56978d32ed4b4cd398e8bdacb5754d3352c4cdaa6e9b6619fc1fda699ecc694be3f05) (br 130 (br 164 (k 6 13 0x2a65dce4af4cd3f0b73552d5b45ba74dd988dd48ac3154ac4de2aa597b25ea35a6731d1aa25ad336e0ea6a5f1f) (br 172 (k 5 9 0xdd5549997b4d53f1babc95b438aa564fe2e2be4731) (br 176 (k 6 13 0x1bb3127335284bd069af58d5b4dd98c554d1359c883a9ad35b5352de2f2d4bd2b176a58a9a872d2be731d25aa5a5f1f) (k 7 19 0x4cd2f25aa1a6e2be47794ac5093a6ec5496c748ad545d8d52bc5ad65a7a9aa9a872d4ed2f47da615b171747d5554d374162d32dcbd8b97e619ae6dcb52f2bc5bc7eae0b75363f2da582d922971fc35cddaba8ca7a969da865953b9cb4caf2ed558a8b72a71541d2b0bb6aa731d48e66313151a66d9866ece42f4af699b70717ad515738a6e50d398acb52f4ae7f31)))) (br 138 (k 8 18 0x668db5669a26b4d5b559969955676aceb0a26aaccb569b0b4223ed5928a6e0559aa91d2b29ae0722810a512f1d20499b09c42dd023a93e2965fab32d0aa6150232b34a4a671d1f5aa254bf528668fad54ca849aa9ab289dcb4595424cab24ee5b6d19a42df4204519699a6d1f54d6a917176a38ed446da0e2dcad28eb228dbe618855d5610bf564dba1aeab0ab50737e6a146a5d0d3930cdb1b70737d4a374d326657adc28da66dc1cdf8e85dccd0f49c9d97b54c8b27d0e43c661a4d727d2c32852c88bd50dd44751f3287ac893b52d599688bcb4bd4754217a96a778328922a30d328c6e4ccd3214c649d3343ca352976bf09f458fe4889151b6dab31) (br 164 (k 6 14 0x14754d2350d274cd3f1624c9ab391be52e86a68df58cbb2bcd315e699b67f0b734d622c6c225d47508a5b4e6369156166d352d1f50d2fb58b15289b5da8e72334db1fe4f1d1354764a34c69c75bf0f) (k 8 16 0x49a76428a3a472d4ee0eb10db58df455d262d9815450a57cd4544d236cbfb8c7c8fb549ca4e2c52f36e0e8786997693a1f8336e2e17ab5aab0f48c6d97b07ac88b28cbb41d0f49c87afc83a3ed0b2adb4bc9695587a469dd65aa4bd5917e6da5e276aabda691f41cab9be51d2fb98a3af68657c3c50e1e8bcfe6b311432a6a3a86b1564bf698b1534bf28d766f92517652b54a3286a6e44bf146db9989b28cdf34cb750d33a58d537c34daa97a84a19366fcb4af87879375690b7bd869cdc58e9ea3c5d2f518d34d5315c561b48dd1b65fcc461d856b2d1766984bb4c9b36cab51851a66d335d6e51d434bd4b48d276a8b1156a3165699aeb7ce932a1146a5a4c54c992cda65f9b6af1a69996757d17a8933a68d349e8e2dd67a5c7e731d)))))
(br 130 (k 6 18 0x1aa618a99caec54d434ee5a8fb4c2ecbd2fd6d30d5b3762e83a6e9792d22caf376468fd5c5d97a69b7c61a5e958c38fd2c4d9525b91f50d39475a66f9bb330d32f4bb8b98697a573f) (k 8 18 0x312556b2a0b4c4dd1236aec619aa6dcfcab90a5e93f96c9c49d374fd53969574990ac4b029d8a3aa72d4edab391a65e9466f851af4c36e943568569bf7b25f739a86b912619ba8f1aedfb882255238af46d274ad28eaccb5aa34cada0c3d2301b4b59695b714d541699be4cd275e8abab3474dd234ec56a5f3f545274cdaa2f5b70714728e91a77391b733b89716264e9a9275a68297c7ca5a66939174bd272b493abe4952f9dacda6558895645e6724b493685524eeb2d55a80f70e29ae2d5214a12bcab5d8a72dc3554192a92d35f838b54bf2dc16e2eb895642aedae24aa1a2e97a4eb76e9b625e8f15eb72b53961c34225aa6fac25268610b2528c699ae44b7cb4ab269b561e17a8fc94d508f9b75392da446a266647c4cda65fa1c0b6b32fcb569a86511866f9d45952d47da7172ae731d))))))))))
  · exact (br 148
(br 151
(k 8 18 0xc56b97e6195f5793b314d799c34ac987252867e9731d060ad298b5ca72cd46578a5cecd71af1d99c645f8fe122cc966c15796e539322fc6097e98abdb231e5cb4a60e142de96c9acd3116e304fd2dd5e22d6e32182af2dcbf29cd990835d831915e58bf63b2704ed5ea730d47276d74c456e5a9eabb278ca8b3f0bf08bada9cb793947171315f84fd1d174dd8630d1e4dc7757822c648ccc4c56b94d2cd21a28fd4847f3151918ab98e86eabc57d6cadafd8b2b75f51c0d20db04852b55e5fd7f4b93c3d1f0c2adcaf60a6217e8795e539b30d93a8a5ca4a8ba3e2f4c50a549d6e5f8b723d5ec114a98ae63b03)
(br 161
(br 139 (k 6 11 0x29f274fc16a9b6391651af47717223cbd2fcc7618bf93b642b45eb064e51936930b1cc545262a695b27126d75f8bf25d279f86be3daf4fc6bafd1e0bd2b48f22cbfb1946d7516bf03) (br 155 (k 6 13 0xbd183636b83392ee1982b761e7715485230dd4ee2ac70306ca153655b986af8a9fb2706094b15494fd579631d) (br 147 (br 159 (k 3 7 0x5462b233f52142503) (br 167 (k 4 9 0x2dc853f4bf579266cc24596fe162af4b5bb0d) (k 8 19 0xdd25582429ae3057a5c95a61cb8aaab2ac77f21460a64ad6ed39d38ad1fabc0862ddfda761d5b5ed5e21a84abf0659d839dadc60a7649a0610d466fe4ab05092e539264bd909c1a76b72b55e6f51c4ed035b8b93743761a819a5bb23a6e8408ef0d58e1c35cab4a8dd4d92eb72ca5891d2c56e8506ed04b125d6ec3a6460b0e5ebf45ba1a7ea06ad57e3c5be7c819237e90356923304d52b4535237e88b6a8ff4e206d54e4c12b4de464ad43509a38a917bc185b9d9fc96a769740d6ebf))) (k 6 14 0x12e53857d5381c6498c55094845eccd236b891a63154253363cfd3b028c671ad3ea7ced2b63af69989f63d5f8189db1d7f47))))
(br 146
(k 8 18 0x2126bccd2b48c0b981a925ea669da8b19182a697b1514d81c25aea38146bd9da8b192c5012770963cfca2a3a21515141456bec7d2ca5a2b5328a84cfca2a132b6391518298a2b4b31f5b182ad8f753047af54940ebe2b851d8d09c7963426a73f20657a93336b94b54d5b4fc1478fa5ab69fe5cc74b847b0c9b06098ec34797ebd055a6e625c95b23e1223eb2d90b99895d8ed268f0f18607f0f21f3128db2818bd6b9353f6b29d8fd2dcc54ecb98ea473704c68e95c3d45262a29473f5e823ec6c3515316c858dae98cfd1d81c5c137474de623063a23cbf11e5fcfcaf0f6ccb1cb7848a6abeb74dd3f81a2f1f)
(br 126
(br 135 (br 71 (k 6 11 0x1ba9b475092fcc316661a1ca39dca3aba27a963090ac717b5ce9e95ab6a9a7e475092fcc3a3a5c4d9522957e558c15795a2bc9b2acad5e90963986d7) (k 8 19 0xaf58cd717a9b1ae3b10c0dea390c4713d2e3fb0c1dcd751d3734937dd89f26cbd1a9cc632ac6aa3a6196956cdd24f8f348d731c871a8d731c9e2ad064dd2b5cd4f13f36296d713645b1c8ecdea635cc7af8a5a56d71dcb3b1c31e96ada579723b37212a7d1ed660ca4dfc8e86bb0501bf9948095a62a62bd4af4e25c5a9865eb5d9715e4b936c712bb392bd3b2e63daf263f28e365093058e9b9036b92721cbd10e55b5c5795a5a906c727f2621d37182b4a9a9fb5c428574597e43906c7bf94c4c52249f064c527474ca4757a9596756d9761cc5d1d2b4ded635d095151d49f765150949d1dbf99c475096397a6a897619263f90e59861c054910a9549d5b5f89bab6c1405096b8bf4f9ec629ae5996a6a8934b4a940c40dae8e944498ee7f31caf6097aa3)) (k 8 17 0xa7ced635ed2329e51d5f99897474809534f9d93b47606d7063dad8f51e1242676999099190590a0605f94f634c54581a562eaa2d24c14067719415096bcfcbf922d38b15b8ce3d857b053219c7b6c8c70bf608afad9479fdfda715e671ae58d7e999ec2f58298ade32364bf276b2ab719918b1908619ae5f8ce5babc93262b098ad92b69ecee122fcd92823dc66060b75f95ea7b05098ec9c4064298a4e4c49f8ea0737))
(br 106
(br 181 (k 5 9 0x13713e8497e8fcfc9fa5d4b05cc65099f96e8ba3f03131556a29a90d47632425530f) (br 156 (k 5 8 0x5552d4748ed84ad4f44b4d993a2f0d16e9ba2f01) (br 166 (k 6 9 0x4cd0347d5115548e0284a3f351356ba3e9b0499ec38dfd7e4397f19d2e4fc84dfc6753c9c40d178695a80a2a84972b7) (k 8 18 0x126bf1378797e6ba7ca71aeaf94ea7897879038ba3e8f21e5388cb05ae8fa8c2c55f63e4e8ba6ea79038fadc8ba3e878bf26c8734297122afa3eb79388fa2f1926e8fd7d3511f81a66b717e4b8529fd0326c975bc9ec3a71369aa4e17e4f9530f22c9749c93ccd033d84fd335f9ec5f9869f2989727ea7b5ca72071747d1e29c87a3ec12b4b12ccbd5188fc0d33232849528fa9f275be74464a94d61e9f94e40e2e29c6725d0f14d4f9394f27d6e2dd178fe4c4057a526ba304994067a45e1a4f5194263a4fc162b75fb1e9fa9f272071711dc8ab62fd7280c3c2dd72a4c7ec38912a42602a4a3218258c9d0f45e1a4348fc663a525012b51922e8faf449c9b545722eac1614a55a6331d08aafcb793a1e8bc36c37f))))
(br 156 (k 7 17 0x40462cf484a029ba2a8ba3e62b748bc348aa0686a2e93a3ead15a6c9525997e8f18a6b903425629088fb1c7f4cd031aeaf5c8d78092737552b7121474b76ba3e544b12128fcd447d724c962b76390d42475474b14858aa316349e3a2b73d818bf8af3396ecfa9e3dabe5fc9d2b51d17869524fd1d4de2a48602c1) (br 91 (k 7 17 0x2ba86a428ea2a81c9d2b51c186af8aa02a7cdc81c5c4753181a2e9ba431f1038b8af8fe57aca4cc9d4f45e1a5651d3150d8a91790857c9c51c5d724860215e81c9d47849178fd34a3a769baf68f95e47d3ba5a076b) (br 96 (br 181 (k 6 11 0x8698f6ed634de3b0f4fc6baceafa6e8bc5445ea24ed8b2123a5c95e8fa770315e9ea2e43d3f456be8193156ea235d452e58b4d) (k 8 15 0xd74ed2715cc347447e4e62d3481a7e47c6ea6c7f16a3cb0c57ec68f8b683638ad24c3fa94a95f90f4652e7b2a256d018c95221e5798e6ba3e9b5469a8f11e57cc54658e53cb94761e8f87f4655e2635157c24c996b972c5a6a8c5ed97878a7c3d03af95f9f858a3aaf25c679394f8ba3e57d1f23e4755e4fd2e4fd1f33c9d5118e4bb169b930dd9398e8b9ae43cd71fcc72bd1f2fcce2628eb1cbf17e973d90f0fa56b5caf47d4621a529534f4c51d4795f26351172c515e8b9ae4fd1f3d8bf4fd1f33c9c98c069b891332676530cb15064e24f0d4869e456b2435219d9034cca0ced2b53d4745d378ea3e2931d40c2e4c52b4bd93ab28ec5451e4e51ea262c3501a6dfc5f62a8093b5746d8ca1a49c5aad25ed4493a3e8bc663a28b5f1558aa3e81a1a8ec9d513169b75)) (k 4 6 0x365630d4548b9558aae46197f01)))))))))
(br 142
(br 132
(k 8 15 0x4ec9994f4ce568aa46d70fe4ecab5f95ea78a12c4bf2bd4f9c943b082fd426e972a56b581a688928459b14b17e8af928a71fa53606c0afd4f17e53a4c1225887f7f50d7e5bcedab270bf284b113349d8e5fd356e23cb7928a316f276ac7c99a6a15eb1204b9929ab0f10f5c8a79162de3f4b5bc3fa9eb7a3f0313b3fa9e8fc9cb9a3f0f6294a224b12cc8f91f93ae50f6a8a111e53ac4ab05f4951f58b1428d0e53ae59a284879dd1f0ce93ced8f07)
(br 96
(br 140 (k 8 17 0x12731c81a4ebf8ff071670f1493d95eccada3529cb13b512b651aec51c945d086b92e93abca228c9512b6d245020b393afcc328d4723c5f98651c7d0724e87b5f067518e1aa2bdfa92adcb307f5b95e5994c57966672c681d0e4e63d8550d236b93316f4b49c93afc99a4ed7978b1946599fd2f40e0e18ebfa3cec518a32ce0e24b0f1bd1f6391f23d2f5b887a6dae11e449672f16652c9c59b4b1f57af4478b7a3cbf47e064e4bd47d2d63d8e2b624efe7f2fd2f9392f87c5c4b9464c54187828cbfa3a670f2bc4b95e87c9ec625d66ab) (br 156 (k 6 13 0x14da4a8e57a772718b2f16e62899abd2f93a9ea38af1463e6bc0d37103318c72cd639d88f334ea55c1c4b69e4791f4dd3b50d8e5bd2f53d2d938b567d7b5a60717063d2d338f9ae9ba2f15) (br 160 (br 92 (k 4 5 0x206b7142c722abf22aaf) (br 172 (k 5 8 0x12743d035ed2321e9baac9e93d54542928af6eaf498ac283a4b17) (br 60 (k 4 9 0x3151530d2b3191f49cc34ae765597b49) (k 6 19 0x62c1cfd20ea3a3e9ba1e10fc2a8525434dd16e9512a593086372290a852543495da88d2444a149435b5275890f5b4b0a4b279e82dc92953762a629433f52534d2533)))) (k 8 15 0x17a41a84469030d276a6b7441cc4629baa6a1a9e81f5fa3fa25654f66369098a1a6edec58db5250b198bf4c5b49a4618af408ba3488aade62b90ea4682dcaf5ee75734b5bac2ada2db2d629652bd2d1a57245491a2f7b0d23f93650a4a6e9736d2668ad0c20d3744bf6635907d164a198a1a9298a374c54344190f4beb692cc51216d4951a5a8b29695b5b5426ecc6b2103610fa3496a2e8dd268c7315cd44a594f47d4d58e065b5518783a8d2a1494a5ad2aea2434d45fa26e9dc1d433762a3870726e57d0d2f53483a5f6b12f87a3c0d44d615121d48d1454262bf64349))))
(br 140 (br 72 (k 5 7 0xa323d1714647cbc6397a0ea4090ab962c1c49d2f5f98afd) (br 68 (k 6 14 0x525aa298ce38a2c53b34c72bc99a1e3d95f2f0bf31cc63cc946b92f4cd0f988a540aa2a30e2a8a14518bd2688f28d4e2f506a1) (k 8 17 0x42885a88b752984254da2cc8252d04354fa52cc412e3795f2751c52a4659c7d6e47a1e1aeb728c8f2f60e6958f2ce5e49c5ec1c5aaf2a54c487acca304ac3d7e5396a5999a9748daa4bd0f2acb32bc5389abf1795954aa889ac71165196a3aaf44d97ac57ea844b8da25e8fa1ed55a9465995e2dc91b544b9164aad57e2468b0e6a35e8b32bd9a09f4595e5a90a9296f970a39896e42a0e59dac5a98c428c2a55c9c4145232685594e638b6b1c1cb3294713085eb168241d394bcb79887eafccd2f4d517a1fabd25eca4d1726698e16e4bb54c7c69846a9665c96a5e9d483a464b97ac5509e42dd6a5584badd7e2948329c8b28c3e94e52ad5aa28cc75e98a43d2f27297a1e6acc43a89fcb8c53c8c6b5c1d230e2428c26aa957281))) (br 92 (k 8 19 0x28d074945ef86d6ad652a0a35b0729505b89aaacd84510a3356f21c48adb6c29298a810655b53340caf29d6e3d989204a542883b15466aa84939ba3760649c8fb1e0eb128663a1e27ca72bd2f45c9b1fd4614e4fa6cc715e8b8af4d8fea3496f66a887d74c758c83a5eada874b20f153566a11f63ce46123f1552c8accc6b97f032bd6f3122a87a4a839aa40e726b4c50fa558b61b47d334bd355421487a4b4d528cc4dd26863af6a5a065aa67395acc61bab73572f510718396e97a9a929aa375074151522b6b9c86bc0c9ca4ac749cc640c98ac258a8cc749d0f52d2445e8631d0f8390f6aa4a22f1f1a4a124c5ed8ea5a4f2d29699dcd032be734124e31e2e978a793ec725ac7a92b9c3c40acaa4c9e0e0f3310fc26cf28109b3cc148ba5e87dad4721) (k 8 15 0x43cfd1fa4bcf2928822c935329bb692a25452fb49aa99a862fcc77ea24878bd31d465b9aa99a5a355fb5917e2a3255ee1e9690f5b69a6ad2413587a2e99a3e5e21e93ac4ab12d58b1c31d62d72d431d2750af43c912c58384d9aea12bc41d634905ec1d42979e4509a56e3149ba4e4493741d2fb4851af4c4b1692a17ec843f5253c925354fdaca9205ee24c583a857553458bf643411aa31cc32bd6e30d3630dfa31cc313549d42cd24f0d24e6390a5b96a61b743f4751868558b14439867919a2867a868a124d3b62a04314c78391e7ea264339)))))
(br 130
(br 131 (k 7 14 0x23eab8fe63a7e9c91f96cc48a94f9ca8247eae29cc79fc5c55d6f9cc8c8f88f91eb79fabd35d463f92e2e4bd9f8b1ced3135ccd244a2a72b963c645694e5e90e6b85695659a859a28d1f27d571fd3f09690a595235ea6eda9aa32c75cc844648c8de53d2d6f55d3f1368cb1d72d9) (k 8 17 0xb9485094648ca949f9b2afa9e37c5cb509b9faae9daf45793224695b1e7ea7a8e484a99b89aa32a3206a7099465726c94ac72d46b98ec38b8c32a4b347ce4bf47c48d191415ca023d91a8cc5d8e6197e2ae7f51d4f27c91abd4b213036b85c8f29c93254c55172ae9cc866e12330a2ac72fc4cd4b4545fc0d7250cc45197e57986a9040eaeb998d8455d724c943214663eb722e91838a725bb5c9aadaa196eb99093922435d2b26c5fc5d23a189cb1caf5bae662549174dcbd30c15f394d89ace4e2c714d48d3325e6e8badd4380ab44ba064ad0d2125cc8dae5b9012a4d94643653991a5b3f40e2e4e4992a42dc974fc8d2a54681c5d233666e1fd0330c84a3281add17206bf8fb541236397a17b3f6b8bd9ba8642549b229d470f65297a48db2c72dc4ed3d9fa0684b5e32fd))
(br 139
(br 140 (br 154 (k 6 13 0x1ae378fe2f60e3991e5fcfc3167e5fa5c8b09ca9c979f91eaf97e4c63f032724fe0e5b93b3653992b1c9fa7aaaabe4fc975664aa3a5f0f) (k 8 16 0x97c9d0f4fd0325e27a2eabb394b45767296a3f032724c93d26687274bd0fb295d2770349d0f51483a5f59be89ece52d49d2f43c4b65f59b8a944bd074956d3e9259ea1a3150121f3d5b46d2068fb350d4c898d7497e352523e991b493a633d3350d2e87d4f4cd434d22847156d0d243434bd2541d1a21b3927f0724f434bd0f52d04142528a551b1d6b43d8250d6b5b95b16ec14fcada7f890a39f9834148e4a47d2d31d211ae63a833f8385bc9ca31465fc3e5ebd14e6191e5597e276c314236b352e25a5ead496e345097a96dec4c90f450a553956438e617ec321d2ed99392d2764d96a4b5ae4baf22dcfd46294b916f2716e5197ed73360628c8f11ec316abf17e549565a99a61a5e1ed5)) (br 128 (k 8 18 0x284854d96e61a3c494c12a5861aaa521cc35b9fc618b74d4a952afc958bfb5ccd1aec13f8b12dcd7a78bd47a5ea317a2e5ae47892b5c932ac9b1aa92afccd17ec13f84cb0426c8d2a59ab12fd2f3f029a915fadcc1988e63e8bf57d0ea785ec91589aa52b04b74d93149498a6eb7adc5b92653af4bf6ba8a2dc7f21d4f1465bb5c6a9825bafd724953725e5295aa766c0c6b94a182a6cc4d74d89b28ca9669721b28f6189b35cee152c32e4fe30cb943852cd46b9865cd44a93057e15198b04549aab6b34c34bc3c1e55553eca6b99a11ea797e9fa1ea55dc5295c5ba874115a5bac54218292a6c44932712dd7a27292987351827f1c5b2c7) (br 134 (k 6 10 0x55cc743d69264336ae3564e63ce45054d0bf87ac6ae112b1b2893a9e41eb2b12b2a7ce65a9d843d36b150cc42c4d548887ac44bad586d9) (br 138 (k 8 18 0x4fcafa7f631cc8b40c3a94ac714a6a8b935c732af2d4e5234dd1f206c4aa262a873b24ab3ac25ed3b9ea8727a0b042b6b235cb71e57a5654a6a9072f650d61b28e74156475182aca944fe0f3517a9da3ed55c84b573655c4d59c86aae5121bb59224d50a36aae5220ff3f47d0f2fcb291a2e8d22823c9c4b9528389732d47daa5eb055331056de6b25e912a6a724c91f1468396ebd17a6916e7523e34a1f350bd24e7e87a3e995cc842f54a628a72ad0f2fcc75c8c150d253564e153252e4a51129297e5e9525cb545cb0586d9) (br 144 (k 8 18 0x234ac82dd7b59609a45e91a9a9e461850956c15ea6a891591e4895ea9a3054d46a45390a0cf5591d4fa4498a10ad749c9b91e53b3542991269da3e5346d5093f24ca113682504ba13341348ea2dc2ac654292650a3e87a666a20ea1a4ac712792c3d2f20ed715a8394645a5ea715abf18e51add7ab915a4ca720a792a64c53044cad5862f4754d572d90c3244bf5391e1228f6685f106468f6c72449b1dc1ed724dadc4d9228f05f13c8326e7e9791ed75183158e3096ed7334c32d84db5c770d72e4c32fc839ab1ce612db18a14ed2d9f8c5236deab88d47b343b94266a6c928dd50d825b98ec34b80d26f23d1f639263b9564b94ecd26c2fd1f63ae5160f6a1aaead1bac117f252dd2f9387b5ac8f11e3b97f5728c25d366b90a6698a3664ec14be1eb1) (k 8 16 0x5f98e8fac49f8b1d6d0559354668ea4b55d4f5aabeab2206a2a7296a76d7062238fa39a732709787b0c4b53b4b9aecd126349aab9a0b0431d5740d0f49cbd4d4f22b4ddac853ac4c7136bd41c6396aa32dc43ca35ea768fb557209b49cb723d5f60d1fb8ac5599c85392ecd2f4c72fcc308b1fc9d5f98eb9448bd5048fb545396a6b92e5b97e61ac5522b45ba6cd71aecd16ebd2e449e5ab8b54ac82a5366b99b7b1cef2b49435a71a5ca47411734d60cc46298e1412c67e5f86347a5c25c8f9f99c730fe2833f4b8d55fc9c3052e3f90e47c3c4c9625eb1d86206a2a2c51916a71fc8741ca0b1d72d9))))))
(br 145
(br 131 (k 8 15 0x6bb3e439fd6f1ae8f1594c92d5287322d625e82e49126e428ca128b26ea7eac1bd77a79394f545afa6e73b79652f46cb1e57ee642a3e484fd5edbf262bec7ade6cc25453f4bd4b51fbd858a128f1fd1fabb1ca0a6aada7621cd7ab863956598979b9bda728686a137707f13d429697ab7b7863937434df1e165515353c88b1ccc6116bdc0aab214b46ca62fd0b713d425250a6cc269e326bdadcb326c7307f41936c71190fc7f639568bafa5f27) (br 143 (k 6 13 0x18f3b5dcd91365498a282c719cb102dce5334558e5fd3419d2bab93661abd6e2dc5bb074d929ab092829a9336aa5f19) (br 155 (k 5 9 0x4d53f50d2f4e41215babcc71ce7618eaf4fca19aad95452193c54fd) (br 151 (k 6 13 0xd5b0e2da66a799aaf1ccd722d3f02a6714855ed73366629429532af14a5e95eb70abb3abea3b5e4e0711725b57b5d4715e6bc9e7f191575796e2bdae262c146457b664f0d) (br 147 (k 8 17 0x1595245fb545895a4c94d60c84609327e9aad918e1bb554fca5578a129eaf85c9027f19d7f571556b94a61abd3b18a6ea9298ce4b797e30d5e2bcbfc98b664e9f435b8954353129e5889ea187e50ca62e8f6c727661adc5b662534a54c61abf315fa1727f0fe278e645afc5353b5fa5cab8b657d8f3bb5dab091597e8a56084f17efd28e4ee86a4ade820af21efead9066396efd3057a574fd2ca9d9b3419c93f57cab0e259afcaf9662daddab190bf97f49a0a6a5042e55e5fb6509a694d2f5210afa08ea528d71af3f5eb068628652abc972de5e8a557abeb70a557abf574c8a0b04992a4d95684eafc972ddab15) (k 8 16 0x8aa12a68c69da5c84986a2a9e9d84bc253bc78971eeeeafd5c494fd4e53b8c94d4e4cd4953b8a9571fa6750c7b1faa4a3c6ca922be9a9dc9612c7066cc50136455dfa3f51e92c24d3a72a1c658e5ed1957c9f53d6f470b12f5825b93f51c4b88f6389917e8f578c7a3c94428b63ba66d505588636abc7baba8eb78485fd6e4da7e7f5dc505336097290a7284abc60a428495e9727280a12c712e6395e5dc9f2b67e84d9c05babc04b9578e6bd98e99a135f8a823cbf4cc7f2bd5faba8ec115eb70b1ababe99c941fe66d58685c5414d64a57cab4ecbd6a93b9ccfe32d7))))))
(br 151
(br 143 (k 4 5 0x40d57485332969685bcee6719) (br 140 (br 147 (k 7 15 0x29c2d8a72e566af0fd437423067a448bf0feb729c7bb2a942b2c12a4ad94a991ae9896c4cacc4ca62b957a0e334a9132af2d48b5397e5baf49e9b24ec83abf4bb2859ccc9943cd741ce652d33c8a734114a2b6999fc8b53a1e3360e4cdae1fd6ed5) (k 8 16 0xa72fc2e5315b91e5399a354a54d43f26471263216ba8c59a5a9c92d4c577a585ecec2f54f59305310c15ea829aa62d713960ade42296bd2970eaf0c51c5216b82e4b5ac8598b6bd295419d8a128cfd98a9c5c55916d7a52921a0a6a9eb5d5e15ea715d073fcfc0a59d9fd6e0bf3b94e5bced5e05b4855e51cfc579325b94690b0428ce2a56b8b6aeea70a7ace9d8759c60921bba76d766ccc2ccab6683bb355e13f476184fca53055e619467115ed5ae7bb15f8f0c157852d2d865196c2bcc3294a33892b2de049aa832118f559865195e1827eabcc328cb64fc6390d65ae1c4cd2dad717c832e44fc1c4f97e5cd1c6099a52d69a3d6e630f)) (br 134 (k 7 14 0x9e98b69052d34d593a573908d21f49588b13c9029cad21fab14492250cc4112990992469a62a35820c17e96eaf19a8b083315ae66a8d0f1ae4899b3358c845794a8787ea453b57cb75f9aa304b1266b76b94b43d8666c042c57e62927618c12d4c3095104a16096a992c55ed9) (k 8 19 0x6cc953924a354c15355b5cc5c91e3b93f4718635cc32bd82fd988bf27caf09f1fcaf5cc952d28eb3a6ec30afa592599a0f276c9570eeab9525dd5751d352a54abf27c3ba6ea2abc57952b38a5a3e8e2be6ec30feb9112284a55f847af5562f4a5214892655223c7b265622c4996a9463f454a8cbf608a52a5865cb5c5b55235ebecd80c3c157334853b9326456d2654e9ba34b10c36454e9bd0ca19fc52e62a297226587355785e96271147356b89cb02af4cd6e4c45b485579862659a8d1fc1dd3735e02a8cd42246d305ae4fb14b28c115ead266b6b7c9e1e10a39a72af2fc7d042b02af5eb5cc37e84f96eb90995197ad714628d4ecd042942996bcfc7f1ae4fc3c172bd36491539665bc9e0f21))))
(br 160
(br 154 (k 7 16 0x11f24b0f263070d598a3262c249ca1e41cb750d398c9fa96a844ca1295a322070f929430123284c84838e690a5a8ca02a191941e4a43d1540c9cc6466c2487c053214398a73154b5014254a4648fa8c7f2a52d335aab924e4c93e2130f4dca749d1f6aa7224e96c3d03056cc53f5ec95faa1b6406baf55f5c4ab27e632587a720c798c960e968d749c83c3cfd908839fb272ab2184a02b1) (k 8 18 0x434afce52d0af9fac15650186c9521232273196389cad71990a12304ad5fcfc6c949356ca2c36550e3296a42484b192860d94a52cd434fdfa18e62bf4b0933572c743172d5849193f52d4960655c8e27f5550cd5464fd4b525486724e4fd424e72715f55d0d988d92c4c14c48713e9cae64a2aea4ac7654e439a735f1391cebe5f63cdea72b2cfe4e2b68a9fa93cfe5b0713128559405214ae1b4f090a4ea6a4aaf2be471cc81a7e2a4c49f83a9f370deacb4d60a721275b97ed55ad398ca6290a4a13352cbfa6adca30a35b97ed5849314950916e4e49b63c9c27c529363f1478f63cfe0f1f))
(br 163
(k 8 16 0x96a5731182af98ed91434e58e938e635cc79f850d4a92b1d3e1ab274fd332f4c75fc64495ae9bc044fe3293a6f031254658e1575355b6a859a5d6ebf0675f98f3f93c2457d7f1aa5ecfe322349f0cd6aa9a5ecfd5792c1c1ab4b8c9072fe7e16e6731e4f1f18e5b9ae19a5c97b3f83a6e262a1a7292b5cb727e98b1c3392e31546bd91e0a1cfc0d7baf8b9314bd9fc1e32404b69422f572a4c1c36453702b8d5d4941e1217ea91b273126a49b255a5c55cd93495729d2e622925e973712ad1966c961e1aa5ba0ea1a031996a560d92c4c798c95490fd3557e87a7e2646bb54fd286fe1aa7eafd0f3387ea72116b12e5aabf21f5fab89731d5f5bc25039390f2065161e63c663f35)
(br 166
(br 154 (k 7 16 0x43d1f2b254572508995656924ea1a62b983c854915e5c9594c4b1929aad94e52d3f44966296a7303243151072e226cfe4a494e29e97212792973794f70224f254f6a22b73d2bf495b5420a1366be5795ba7c9d3b989494cd3d15392a7b514c4a18784ee4f252aafd24eb71270790a2b091159fa5a95a9e4fe42264d92e461972ad28c98a66a7a56d5256fd878c335cd5455314966f01) (br 128 (k 4 8 0x12525a92a1ab3a9ea1b5d37) (k 7 19 0x1aa30cc7292aca724c95aaf0876a95abf6cc9d4f41d2d4951f060ae3555a6929caa3151519ca5ab94c415e5558e5fadc6e96263a7efd14356e1a2c692aaa7ed5938172d52c4b75fa7f279292783a9e9888398f275463f090994f6fab49254685bc9d5753d3f849fa04d578fe5fa962bd332753e1b21)))
(br 169 (k 7 14 0x40c4650955d8e495576bcfd4f0d58acdc21260a62d531cbfd64bd92a6e4961a28aa5a62d52f633071aa83c7c4c5ae9d96e4de424c49dc2469cab2f67ea7c860e96a561ab37243078a82853d56e7f0718f3359d2b8c915334d74b44b9696bc650913761a7e668c7849035a5496b9bb25242ad1092e6abaa2b990a922e5b1485618ca2b0720284bf61e22b314b483c84515314ee0e5bc663f35) (br 172 (k 8 18 0x3669731928b4c94a1849374cdfb0f4fc2726a9fab1286132724a142a8c9e13074b44dca7c9c84cfe0e16f37809092ee5893eb919d35e9693c961f210569ab3148572355214e5b284a03150a5a670f6a98e9296e4c54359d5b4fe0f191654e5218a9fa81a1a3f47e99cad3545317f432dc848fd286d58ca945ba428cacc2dd2550cd58cb04dd0b792921ab95130521a1c564e2726ac55013f509146608c16397f1917f14dfa9cc9e7e40e9e2346f2c4d51394ca6a49d036a860c9d35b29fc2c64a9aa5a98a7c4c5514e5358aa1211a891ccd527e333f53e0e4866f3b) (br 154 (br 140 (k 7 12 0x15f2feb3abe63cec2069db5e4a4ec2f5af036a8d79c892ced8e2aaada2b3b1ab5f83cfd2b17fa5abe9995f9fa7aaaac20cdbbd2d5f4cd3f31c5ae7ea4b5e4a212a28b99095f98d2e0f0f14540d3f4ee0e5ba731f) (br 128 (k 6 14 0x1154c53b0abced5f4557e5ecfcc74b52b53c4ee7f211ae4556e6a9fa96a5692cdc53cab516ee57d57989ba5ca2a96a425dc99a7e63c2457e7ed727eaf8afd2eae9bcc64b0f) (k 8 19 0x13f839695e426d7a3a9aab92aea5a4f490af30cbf27d62a987cc44fcbf2aeb72d232c1c32b56631505895a30dab3187a764dcd54e62ad94b415e6193624f254dd2b6ccc54987a72fd05cd3d37a5aaebfa4e5ae3e2e67e1e43aae499177939729fa62d91322c49f5cc1e1e7e84e4d21c932b98ac849d98e4fd5f4cdae40d5716298cee0e5b4c527f2515b57d074fe4a26725aaa7a2dd075c9072dd8ab113f929778396e302aaafa66973496ad445f98e6c96214a58972bf35daa1c4b95ba0f3120e4ca72525317ea864e4c507354b19514f67e2c53d5469699c961e0d7a5c3c57c9d3b2dd430b9428c52e579509270716250bf6420af53d5555dfb31355391ab0f15187abe9395159c965624e83cc62b09))) (k 8 17 0x50ae2a4c24c14b480a7e9b92d83a4f152030d2727e8bfa1893a635f27e0f1920e84c7c9f97e2bca1a426cc9d4f86a061fa294b35bc9d4f84863aaf2527f27839094863eb1050ecb374fe6215ea7a4a99adcbf809fa4fcd981860d0d250c156ca557add5f2fcb58a6518d760cfe325b5494963e1276394628e3e9fc64a7a3f3183af4494fe80a0628b194ac35e332d16a6197afd404465af250d792a5b034267ea78ad967190fec10c18cafcd90a52cd7e5babf091194f525233095fddc92a32609b3150ce539af3f9385bc24c10e240982a5c6416e5999b19304b9544a4abaaaa4b093f89735e7f27060942ada2b3f8ca9f2d1252af15545659f93f53e973183a6e4fc60a6292a2ab7a4eb716eb5afc2dc9326d3f3fc1e3ed5)))))))))))))
  · exact (br 97
(br 99 (br 126 (k 8 16 0x197636a62de77631a23ea5b4b46cd3898c7ed6565459188f8ce53dac359ee773f2569aa36969191724c962a52dd358fdfc90b2691a377703f23ca548c4c4cac197a2991f8f27c5167691a96b78fdbc5ae42c9a32366364ee46174a5adc58a95354fd238fd9c8ca36174a527b4d48c5c9a3314d63f5f3264fd4527f090a526d7268cc63f570d94a6468d85baae8dae45ca6498a92d12a2d98fd3c8ca128e93f60e36d7) (br 91 (k 7 15 0x5154b4b44ee1298aa28aa42b1a5aa5c7c4555e2be91cc498a468cd14c2923b7aba8a85b4bc263f5723e455232bc5ca471fabd3c37aca42a5a4a51915f9ba5295a7b0953c96d163f1b15e429625cce426a9bc851b4e51942a5a26490ae5198fa0317) (k 7 19 0x15e995654108fcd642b94c42a36f8fc2501027e333b1dcaf4c90a40541485514d5b222e9947963392726690a5684fd1560e92d1364a0c0509159295b284a36da8f93f23c29cbb3f93e478e23db6485594bd1ba91a2a9fd5d4f2731728aa0a531faf813ed137692a0a1258a4337273170dd6c97b3f28b1f9a8afb1e36557bbcfc9ac7e331b))) (br 87 (k 8 18 0x48d212c4ad16b24cb790967919393f4d18e88c95242a9c4ac9aa6643772b4949329ca3254ade9626539224d90fd2a539988d9a29675cdab4ae9f23466ae4ed454c491d5c8ca9e7f2f14b64e124650923290a12a5cac91d9eae276cbade0573fb5b0ebb9764789316d77aba5c57c275deaed3897479dc4c53524d23ab92324d1e870a93b9639593eb77e8b72a55a1328c952b7256515194c4ee5bd5c98a425bdbe5f1f1234765eac8714c4dd20d011214cab2254ad8494b4bd2b94b448fa2aa924690a02989ba68ac56f37) (br 93 (k 7 14 0x48f1ea9a568f5bd5f09729d1ed7b3eb78d7af91b3553f172121b2ab97b7745e361732345daa25ad72f4a956cfc8d9aa3544d4ff1b1bdae56cdc52831cd49aa462894a8d464fd6b93f2f08555c4d978ab9332f2d85496236a144d25e5b25f579b858a162e2a65ab708f4bc4b94b1b4f95a2823ca5484ac49194a9922a52aa56f1f) (br 141 (k 8 17 0x25ca7162570b1538ee6f27c4be3c4e4d92f565538aeabd7c26b6761d57a296755e9e8ecbc48d7ebf8fd28723a7ade48e6e1b2b297a5727c486478f9f93f5bc33d9d370b517e7e3796c9727ebfadea78b757bb93506fb793f37c18fd4d452c665ed70671229c96290a169256442d7d4fab96b969574b4428b616c3b49d3c5ca5a68c765e29e8510b374bc978fe5f96c339ddaeb709acb5432f5726e92116e9a9532d6892350491a42c7b02932f6024052d9c89cd0ca2a735f1729e9bb352a5b31712a5892643aae63d2e4dc8713c974f84f53784acf5753c27c90d3d0a309095b54f8a9527f14dbb94db3ade2cf83ab89fa5a6e52f9652f7ed990958f36c7a9e16b0929ebbca4d146563b5a5d6f1f) (k 8 15 0xd99198f5ae76d727c7e8b93f57e3f4d74ed3e47932970fe2fe76a71aa56cdc9d943569ab1713524e2e4793f2f0bf91e9f5ac8c972bf6a84793e977ec7c152ad3f57e97a6e8f92154d232475f6b86ec5d3f23d6f22e90d3d37256172d72a6469ba3e27280c8e2ed504f4989556d0a16c854b4fe07fbd89e93b792d24c6d5f91e119b1c5d835dd6b18c45ec72b8f91f9badc48d6b64d8316d538fa765392b6bbf52f570d59daae9b86f294852663e27c2cf3b7e899a6aae29eb3b5c7d6f4b)))))
(br 91
(br 99
(br 132 (k 8 15 0x53c11e4fa56368c811d3d771064b2bebf87e5ad5f3fa1c5ed0f8f26cb7ac73b28258d5e6ea115a58827e429ca633b087419772346542df1a2489622df4963d735953b3791e3f93755c43c8d1b6f9dca089b12d639b941959290973f91d2352b4aa869e4c54d18baba9b152ecabad28aa9b5d5bebe2575737d4d4ce461ba59a62919f48da9aab99cabaf65d9be91a579ba38a3197544fd37f565347769dbc2d52e309bf634ce771f246504b1ab89d9a6b9dbd3322aaea47578f93b4aec27ea72af) (br 92 (k 8 18 0x284852f45097b1726e99a470711d4dd0a5e92383a2e45c9da8c8350d7cab898a4248c744a922b15065a1668715c6718c6b26c29966359831ad3b519066f5091513d7a4e4d10b12052e2ba0e919669561c51d6d0a0b72d2f42d94d452725edc483a2e4f178948952448358b36c4aca2ba832d1214a5622ba3a106b12471d15eb64aa144756548dfabd2fd3c4dd234ec9da472d277178e82584645d0e9da868245d5f16cf67f22e1ac9b20d42107073f57a9f22a9196b4ed3348e0e2c6aeaf28a2be824cc8aa667e9fc4ba97459895752d334551b8c82c69f6b514a6cee4246d2d48e531f) (k 8 18 0xa2a3ab8a6c91132af046a2aa15290e48850a94918e8a556e6257c652911951d2343529aca5a8fa2e1e4594a51929294a444897e6237d5723294cc4fa2528c9233143891a6296a37495152928a8dc64995291724699a3683a8e479dc9dd94aca928ca845853298879a4a3294c7ca4a532d8e92148c9956483abeabc652957b449ca420f27ea9414d5b52ce52998922485392652957ac4968794a452ce4df9895f01)))
(br 107
(br 132 (k 6 13 0x11b57d4f10355e3737505394d52126f310bb40caf9baaea5a9e53c234bf23ebe3f95f57959372934f8dc545891a15b7b10a5696ca109c4f2bc3da7c98aeeb5a86776f94f27c778d89bb7d4746d7723) (br 128 (k 6 15 0x2368cd1d4357c8da72a69472f4dd1712d2f7375de3613f1b9795e9aa529da328ba944ec5ecbe420b59ca8ad32ee2e94cc4ab8b99b977566368bc549797753c9f2fe360ee27d5d5f23) (br 104 (br 148 (k 4 6 0x236a54c49b94f4ddbe8dc5523) (br 140 (k 5 8 0x45d2f277071225291a41973312372313daba0f15) (k 8 19 0x5047e9062fcc451d3796a8a51d4b8188e9234d41e369585125442a94914ee2a41d31595414ed4d4564210a48b7c67136bb2be4622a91dc43c9445291b410c848c5491a3b3d5448da6290a3ab12caa0962791492140ca3cb52b14a83c6c4a94ab29431517657c8c734909b17c83988a0af25b5631e5631b14b15486936920e91d64b48da98a460de4191e7b48d0717ca5ac9644552169aae4769641d2b1444fc55235792f27e3681ae4a4a0e1225095f41528bb46e4699))) (k 8 16 0x4e4ad13abd10d48d1796ac6a8a96b483693b31435552b43a8f29693a2ca1a1252b499082d5695ee3a959032ee2e4bd4353d074dd1790a47319cac458a448695a2932350a6491a63292063d86aa732b4de2a979158392d5145152651676969433928a9cd044c673038b8a14b5038d8d352c7f20eaf16d5165ebba0f1b908a54c4af9489793e9ca531b91ae44f8a72727122e8398a468a91b838af2370713a94a941fd4b46cafabc55235c82747598a528aa46b92d4a5488578e32f2365dc1c6fc8d3319))))
(br 106
(k 8 18 0x1bea95645921b292c5012628b9315151741e328093158a6c4e63698a5a958bd40e529193b4641fb45bba772948c8c8fe0ff7baba662cda695cc63e4a5235f848a5c7f57c5eabea325a5ec6d038b8d35b53b4649ca973148e5e25c8cc6c2449398b4e0eb91374bc4b922519fa9ca9699cc57226628b774c63e97ae50d94895091284b12ec9ba492428493790a55916452542ac92a5a81bca38aa7b49488fa79097a58fe4a6369991f4be06b96890326c8720e4da84c6a52b98cc744c4b9a4a764554d81895d155753d51524a7aaf414dd3b0fa4693a56cc46895a989675cd342c5315c8ad68952b32569994d9dc545dc8e3e14642ae45ca04b15f84da9248ce24192ad12624392291ab49d2369ca5298a46b124659aa5bf09)
(br 95
(k 7 12 0x2e5294851929a8da045cac41eeaea94ec474b1505722e64248a325485eae60317272146a51ed72262b954cbc8085f40480a1c7d98846a447d14240a9498a8694a369194aa926221c9d12d5a2f922b184852a725a902951f50d4663adf)
(br 94 (k 6 12 0x25e8fca425ea32bd732140445483a868b96597cc441e2b21099294af97ca5724ec97a32b911b97a872954a02d315290942df) (br 110 (k 8 18 0x10a58c5c28b1f454a2c5d7254cc457a3e4748dc7d155cca44e5315789ccbd1f2bd73210a28feb92364faa63f094048a8fa1fa95284851334bc978e9515268a80a65590934c63e95a1a8aaa4918ad2a65e9ba3f295788546c7eaae8dc7d470b1519324fcbc8e87521692ac88590c1d7228a98a531f41ca5c752323e8e94242c6d4a2bd572eeb8aca2bc97a6a46b597b4ad6748eae8dc7c55d1b8fd1c8ea3691a525491b4a52352891a94be4755e4ed4748d0edf8486fced5f4cd5748d1b1e4852ae8da5d474d957565014851b8bb4480894ab2af05d23692aca531d0af5266e5351b8fc25a2bb) (br 111 (k 8 18 0x4a8af2455a9892954c252111b4852a56ac454c650123ea689f8a88307753eb68fa6e41a92910834dd494a522549625f15b17d3720d227d05f20d4948a1e62525014a5314349690ea7c8d1522a96a473b52919294418934faf72328aacd344c93e50633152525b633315780ed2d50d4a588872449b295334903b50d4a545214ce2421c9b292b0a9533795648aa469890e3e9e448532ac96426f435647d4b54a26e9126cb129566988a58aca49196d5256698c663a119584e2a49154652b3b0af8e9032be533728e11d4f9d97b9b93794a631f1499ba3e90a6a94c6c2aeb9abe9b96d9346f46bd8af4ed3e4dd3b59c8e12d113113f2357a2a48e1222a98b44b18e94abb) (br 93 (k 6 13 0x246994a5192a454a528ccc5a2acabc2644ca1c41d2f293374cab28ca52af23e9b68c74a5162549032471f57c8fd1da309) (br 104 (br 139 (k 6 10 0x12d2a5155154328a1b65a8ad5ca694f62d3b296af6f23a485152432d215722151552b4c47e62a1a5ea6c0c24c8540d722e5038ea031b) (br 131 (k 7 15 0x8fa9f3b6fda760d6b13e2e49e1b8b34bb26244a5c3a8c52d477b08fd8d476f2767f10e47c93215724548552b4c0dc4f9d97223e8ca2b3b3fccc90a468cad2ac9454c95220c9da3a771266993ece25e99a6e9d93c4663a9d9df1e172ac9331d48ef614d4b12c9da0c9da4d235ec28e77634fabc4b51f215725263b1b) (k 8 17 0x2bd5f56d2d4ac57ac631eaf596eeaf9639da07430a32654b4ce3b4d15f231424295f81a5b1b13b2e56657ed2524bc962b9988aaccd454f5312673713384a4298ae4a297290a64b1a7699d269a2be4657cafa53098dc7c456be91941578a6acb3d485334dc5054dbbd152312b40d729bcc63f5730ab492a98a462936f58e9a504b5cad6748eae57e364ccaf4ad231234b6674d2475723aab97296c6e6ea1d3c4b6368194b58d232c6a5d3448e122065757d4998d5c2e68aa68b952537536131b8fd1c514598f9328090d94ada8da324853b5c859a42b9a7852d1b34c9e1e94954606b3534a595d52e52b08b24c8615ca32a58e829b454ee3e8ea32a557899adeaf47646242af52c90b4c86c0e632f))) (k 8 18 0x206a3a76b90fd5cd254d1723e95a1fa952d4ad9e8fd9894f57f1e12a56d7d31c18a52e4b34c54da384a9734d4c5619dc2424d2d5ca37290af4ba768ac845caae8d96b1929e26252c24b1466ae9daa4244a94c4ad2be524c8a594ba2cc481ce43da8a9cc6d722be422cc2cd725acc6332f03da3e9708541abf314557212d4554198ae499485192d63a29c40d62aca82b928b1952c5c14f4bd4752d0ec5a4c25e6290c7ca492298a14af5c898c7d2d244af5296a4655245d632bc498ee57c848f90a498ee57cc56307))))))))))
(br 106
(br 139 (k 8 15 0x5e9395c923312a28cb5d1d13998a02cd13b2ad2e2e44da86b12a6624fd1b8093b4b5b24fe338f2c2aa8a1952a32ec4b94e5f97ad3988d72e53d5153940e3217254a73315886b91f31465a26c846d7ecd232b926c29d9a4da3c205465e9768db5e036b1025594254850ce4915c9a26c8bb25d5b4551b80df42d2cc952b198829da6af952a1aae9fcc5724fe022844b9a6a1ae4a99c8b5ac3314ed6956c9899a5c9af3f4e5038c9196cd1c5ec735f9164d93e5d8bb6b9393463723) (br 131 (k 7 19 0x19a8d90abd34c98a3ab52ec5a97666aa4a2850927a1224bd59466c552f4b469c7d1d48e624548aa3a91cc69247519a0ae45d9a6173339185dcb4d38689dcb63ab11425596a588bb0a98fa7649a7cab5c8b52b4ab2ecb16b922d1049c6d2346572d9) (br 143 (k 7 14 0x10917a699765988eaa6bb34c4f470bb34d1ba392cc78912e68e51ebe979bc2a5195c96a698afc25314bd768113f4c68e598b92d4b334d2e93177230872052a25c872549f28eaba8d72112a0b6ac68ea8aae45cca522246cd2542f51d8c9fab95085cb4c98a12fd5893b48c9da5e91ae5b2bf262a6826e7ea6d1d2651ca3a4c4b15c634dc879da5e424cd24484aee46df) (br 111 (k 7 15 0x9f92e59c652d2c42c4bf918bb8ccc44c51b4bd235a9562724d25e715f97646d152ee0213eb52acad455a225298a732358b5c9ba3686a5e4cd2f2ad230a750a02b30ab4bd2350afe3258b341c6629e92a27ca312d40d6aab136b32eda22d44ba46998cc7423a98a528dac5a216655c8d1d46d196688eced1b15b2324681098d0cad244fd91a068ea36b15f85b246439dd7709) (br 107 (br 145 (k 7 16 0x63d4d4e5425693abf26c5f8f69f943218b625b433989f1bf263f8b53351a0f6b12ac6f4d84fad4cd2e4ab2ae39d1e325dc7b24cab27f0e2fcab2329ccfef69705de028497258cfd5f2fd2f3192d2b8debb17626e025c93784a7294929424d1a18bf12e5d97f574be331b) (k 7 19 0x4651525286a2a96cfc0bf49c651d4368e4fd4f51d5355cac2aebf17e2e49c8aeb52754649cfc9f52c24e7ea599c27d6a5fc0c5a9fe324ac6897e66c661a29f038ecec8aa3b370bb4fe322f4b1232bb8ecbc3f49b4653e4665f1b)) (k 6 11 0x1194a4b13648ca46b94c4115b69fa5ec645dc8c48eb2a7c6d724652946c8cc8e121a7014c424d2325d4225c8958d731924655c259b3f))))))
(br 94
(br 128 (k 6 14 0x3753548d294c55e4859a0af48edacd8c9236b866a8c9faaebb8bcbc5fab4c718e9ba2e5393e0a953d7ecd978464bb9fa9e5fc8c5b48d466469f242a0c5c5de32a7cbdaf1b) (br 108 (k 7 14 0x485234655e2bd174651e464b96bcbc34c9b2a4855c865135915b42e54590d84e23eaaa45d231a64dc85ba514d71c67a48d4522a99cee330728231d0718e5fd648558c63d3d721729f233232869e91b176bc6c5c9269789dd25555463e9189dabca5102b8ae425e94a7cab9f94a83b5e32fd) (br 140 (k 8 16 0x1236b8d797a3f1b1770728c48e0e51b1c25e919c5ae246712259a35d594ec48ce2cd1a85b5ae7124b7c4fd07295ae26283b5dbefd12f57852e77072bd1d46d8e6f84fa873f45c2bcbb9fcbd1b2944d53f485be8dc8c37d3d41b22a4ada38c1dae0a71bcd328caf9d92691b7c8ac1d1b2da8ecbd9a9911b83855c1d5e46d7e16557bf457c1c4fa471b6b84cb5c4be0e43abda648c8b89f91c1d1b63ae422e97a767112f98a7685265a622a712659aa9) (k 8 16 0x5f8dd919228db7c8ab4c23e91b7c5858596a67074bc29c592457e63bf6629e898c7d1746d076e84dcc55ab12848f91b3f5ae6e852a7e91bf58e14681a3b1748c51a669f95e27d35639ae10f1751da7072969fcbc2deaba5b23638d340caf6b956fd98863c1d2f28e97a8729a0ae457936668cd2451d0d36fcc41c6a29aa14fd23a37e622a2d733535429fb790df3f44d98d85554481a512af2449b4ed316e863976489a6d726d5a06b9c686092b0b351a4d8c77ed243f49b6b84937d9a6ea247e98e9a9e542474ad1ae4d48d3f5be6395aa14c84bce28fabc9f2fc2b55e8db5c83b1c6398c5793e8f90763a6c45e0e8d843abd1f45cd72fe5e4bcc79db4c1cd5e8d89f41c9fc8d8e69bf57321))))
(br 85
(br 95 (k 6 12 0xa90a997a8c22e97c648d51b5c809aead052ae6328ea12fd2468e8539faa125642948d724421e4681c2529475624d529456020fe8094e46a8632246872ce6754b7c45c7b4554635dfad9) (br 108 (k 5 8 0xbb28cb553cb911997a725c9197eb5c5aa9c5d97317) (br 107 (k 7 13 0x2bc7928c7e8c63f52a46844a847eabd32235624e8a1424fd5694abb0ad4b91628d5e26afd2468ea1b2d2324dabdbe1dc7ea032d5dad451a1a133191329b2028d57897a8c8cc1d76134a726d5acd20e97883cfc8b2ecc613ea324243c1c9090f2f476324fc83c849fcbd2d25e9fcad0915e979772912f57c75fab9) (k 8 18 0x28a9dcbcfe33cccbb0b9464b12a60e28426e0e8cae5324644ca6a22a8eaf2998c953072428c8bb2a60efd10d4665ea368abc8c8ee43827e832325f1355e56b34b32d466a3a438af17d479faee0e8f07f23eae518d14ed5351e7e5da5c2bc48d5ebb4760e9f19a4c90a7e9725d8d15052f4342bcb966962173455dc842e6df1d83b74214a15c962a704b916b129d03668344993f8be4ec854b67eb78ad4b6c69740d2f29c9f5c9074bc5ca3aa340d6a14ecd5d88b40cbb6ec5c14249a46622463a20737848912a54a0a93494281c249b58884bf49b2a55e234792324d91aa11a28ca0291212a909aa724da86428ca124c8a12049b295a24652d54abc1fda248602848d14266a485154dab426c4ca364284a3ab1668911269b1497e9364be32af246a55a8549217ea324663aaf42576df))))
(br 79
(br 82 (k 8 18 0x262b1465091f4d91463891f45cdf699361178db5c8f47d2f1b307292aca024ec934b652df5a94341cdf54869962a32155e4255ad108fc253956a323652d25a6cd1d1747e36344d92c60e12d94b450109b50a77096f8d915a5b52ab17eb1c5390e46c284af4b66e4d4af34cae4d489424eedf1126ca330768acc8bac2a691948e36978a383891a5c8b569194a51b7e8519fb2d14d3f4d33b1418384b9ed6d7ea371f2858e6e92d5854d1525d50d2f25a41d2f8f91735d26a323ea1936ad688a92468bc6d434bc46cc73fa324d952464a92ec1c408b1284f62ebf5b2b9236979462c5be69aec7e87eae4915188bc6c8d3f58e54847d5a8dac519425a6bf) (br 95 (k 5 7 0x26a47509699531b11b63884b5da6ad109639b2fd) (k 8 19 0x10143465490ca50d48c90e0434cfd90a1b6d58d3120e7ec755e8b9361234a517968994a55a86a3a710ad9ac6c8ba36d3069a5f212d5be34e366326dae46cad15a9ea3a94a36df1beaf14647a371f84b444d9a66ca0eb30fd1554657a2e28d0726cfd255b2092578932053551abe6c9c4636bae441c99579721a6df849b2bb05ca12ad5846b95f07242df389234263627698a13353188d9478faca6ca770925a2a9b24e942b927613e46af7e91b3f46bab5a6c7)))
(br 76
(br 88 (k 8 16 0x35c6f23ca737d0718e83c7c8fa57852a50123e242df17d1f20e80952af2590d4842a15f2141d2b47e6a4750d4ad2147c95a3f6f4054337cec1b2699bd5e4786f335be5386991a6f4fdae318f635e8e53e6b2f08d23afd2125ccd501638df5d86fa7e9720c3ba3cbb6b93610ed12d4b92ecd931cd757c8c142cd374b311b48d9a2563ad16f9b21becd3654e3453b3660e284ceada71246ad43426cda56a4694a1a81a3ad123a91ae5ae931212436d245ae31cad375722da5caaabcc850d2874117990c6d0317339669394863b17) (k 7 14 0x639bd4f23ca741c63c7cdf15e8fa0e6f8df8e89c9fac726686a3b070fd63c7c6996adf334f73b1a26c9765c96a2bca92b59a29ccd3dcbc35ca75c9524bd192a5394255e5996a931194a58e5d99a6c922172a19524dd25194a5a235d3b80c8c204a118edd35d72568d75d8d35a99a5482833946d42c780880b1d192a5a2142bb2a4b5345b317))
(br 73
(br 88 (k 8 17 0x568c6d72125c87340c398f2af91a42b7c6fcd428f2340dbe8398dae4d884a3adf28d070838392efd27e6e935839fa295463920e41d1f425fa5291ca926d5ed10974745f1ddbe4da5e37d0e37cad6b84be42d74760e23edf2150728d5e10f0713b12290c762e9723a4749d519214a50956b5caf15f1f5cb4c8e8ad8f7574fc9dc75be8d89a91adf9191d069a24694e6428d952df48e5e0da8e8dea31ecad0a95195aa723c17d4647a06d78b82a68e9d85f1dda6df26e3e12f90a1221d574be3e344dd91b7c4bc2f35c875ae4284a1a8fa8d5ecd09d8be1529723e9ecd26dbe839726cacc4d8a769a126cad41edfa0aeb9262a54255a24694a3f312524851f55e7607745af75710f4791c2429d6d98a7a4ac75be24284b4c9127436a5c9daa68484b98c8d91a068eb7c8f6b9b2bf) (k 7 14 0xdf45c97364a72ae8d93628a3fc1cfd28cd94b85f1fc5190a465fa56b4c8ea46976b869a370722cd753ae468abc37caf51c876894eb30df2b5a28c857b7ca7848f248942548a759b348e8234b356a9244b7d228086f95a7ec24d7465420b256b4c699fa80a8d1b25572bf))
(br 70
(k 8 17 0xc729ccd35cbf06f6f9fa838849b26ea031b3f480b7d07a3a1c37caf2ecbf35c8dc04d151d35a48af94952245b32f0d74bcbf8d8449094ad24dd10a35cb338b45296f889344a93660e345294c4dd7e8d72449b56c8c4851bbc8916c953170a78d9fa6f8b383894a668ea5a8aa02df1b30750cfd9d86bca4a140454c64d91be479aed1978fd089a4a626e99b094a5192a48d95e6e95b0136446d075b519639362b5aed191854c04d94662ea5)
(br 67
(br 88 (br 139 (k 5 10 0x14f1bc8f0e2b6abe4dab52f066c84b9364d75197625a429474f4bda7070a7ce521405a69a9531b) (k 8 18 0x23adf17f1f4dd0720653ca737c6bafe361befd26e3a3f51b8387ea6ac71b28dafd078fa1b4714629dfa46d034cdbe4b51f46e0e26e6b9bf1b1be8dc7d071530dd98df55d1b41cc60c790a3edf55cfd435079de3c4851d6fa3e9b9fa8388db7d1f2fe8f77121475be8fa6e8388f29c8da76bf0c78db7c262c72fdfa549371f237074368f6b0c77e93b8f88ecedbe838c729cdf47d078dd7c7e89dc751f485be83d4c2a4fd5791e5c9766c9a6598b93654e23a8db7cd95f92113b969534b4ce0e34c8da0e95cd5af2f17e6b9664e48f638ad19b6395e5d8a15fa5adf2769ca626bc1d1b9a8abb1c7b4cd1b23cb32ed2f41c4251d63976df374d904b6b6b68bf31475be4a63e979b2bf7e8af46c6fafcbb5485d92ed747d3723)) (k 7 16 0x8f63a3ea32b4fd41c63976df17e479be571be83ceca3a3e47d7e31dbe7b0fd46d075c92250a3268c7423e6b91e5fbf68e2b4bf2bcbb6fa0f53272bb8c72fdfa83a366f93747d0737cf68ec8c365018d8d335cbb344cd83901284d156c5c5c9be2ecad37dae2e4df35d7e2a51966881acda32f))
(br 139 (k 8 17 0xb9334d12a4d729c2e4d1336a68ea1420e976994e668b9244d946c6ca0339639ed2f2fc8f0fe2f87f6b99a5d98e1192bae4914057e4785cb4ca92eccd31c8f2fc7e11d6397eb92ecdea30a1d4d774be6247ec2ac8d335cc7a093b809222fd3b5086bae5a2ad2724494e08f40a8cbf6ba3a29cd72fcbba18c72fc81cc48394e5fcec4e58e3b86f46d394b9764e54ecd146448de4191ed70cd6391e5397e23cbf6b9ec2ecbf35d5a2ecd783a36639a81bcd92728515d2e3b976539af070574b9765f922122979d94e23e9722cbb669216bab441d1f46d2e5f9ae7b236488d915c7b47d2e47497838ee5383f57d4f14a5f6ba8da60cd1ed2ea315a3db4c4fd5f5195a4051e37b5c2e67ea74d952b1) (br 145 (br 61 (k 6 11 0xdf3642331b41d2e2c5bed7109404d99aada2fe322e5fa3346fcd49da3a5cbf562c71625a91f63a6c162fd41d1b638b12d4c76f97eb3) (br 64 (k 5 10 0x11ec725cbb37cbf1fa35d07a99bc68c752f20e8d9be56880b1cbf2bce2172c72bdfa54936b1) (br 88 (k 8 19 0x1be97364b9047a951d2e5fa66cb94b5019ab1c56aec425be9da3a5c9b2bf06f8be47a7e5cd0c8dddd354b8971cd7e5d906d726c5797e6b9094b4bf4066a0632e4bb4bb5c8b2fcafa18425a2af23ca52cc9118eb92ecdd364bf7e9366f045b1cbb83a3626cb97e8bf3345f976d72bdbe2e4bf35c9b5689c18cfd6388f59976419363f49b578cc46cfd63852acc91335be5d8bb6b89112a48b1cd935d7e31d332869ac1cdf579524d92c37c6bab48f9a8d72be862cd3b474912bc37ae4bb15ed1374d97e93657) (k 6 14 0xd703f6391e6b97e345be6908f639be6b97f5f1be83d1c2b58e83a3e5f8d16fddc7ea0e6f8df41ea66f2367e9bf1d1bf2f11f4bcaf35d5a31cd72ee0e4785cb1cd97e9be57)))) (k 8 18 0x11934cb9344d91fa599b25d8d99ba8e344d911245b360e478af3654e1be7729d7e2bcad29c8f6bac46683babcbb35c8f2fca758a04698a55a869aae3ba957e47a0e5385c99a56890a1b3f1dd62a31628f16aa76b86bce54323afd063a046f4d6424f5378eb7c6bcbd0720e5c98f1f26a54a8697afc1fd467e8fd63837bf47f4ba6e06cb1e328ebf54e0d7344cd8c9533f4b50d14f5f4760e9784d94656b1d2f8f8ad47d434bd7e1a31f41d2f4b51d4048497e6998f156fa96767b)))))))))))))
  · exact (br 106
(br 139
(br 140
(br 102 (k 7 17 0xab2f49292a17aa09334710f1d50a5e9743a92743d7a6f5381b50a4ca9cbf5584d8e51f1756b2ac6f51a462833d132a0de54ac12766197a273b96853d5158960c0449d0f539365187f29c97043c72851c68e4f66a919ec6f14752ab69892e37a1c48e8a96a357e4350748d56225235ea845195629ca32ad8227e8f9329743d86a917e4d8451c58f2e8c690c8526d1fa38bd2a32d47cde634899aa46b9) (br 151 (k 6 11 0x41d772aab78d92f5559f93f2deae4fd3da893d43673310a52e4a39f90d4b53f69cec54d434b61e5da731d27e60a62c784a90ea7286bf35d4a29cd734cbb2fcde4ed431b55b304b56356f27) (br 95 (k 8 13 0x13d40a76a5514d730c5154a9d84f6dadaab6a598843a5c894c444a963a43c8b40ca3405aea111f4b63a5d51d9d894a966207b40cbbb1a9473938a16bb0413a4fa5c732630f49d86d907b0fcae634d9af91f36485369034fd391691f4ed274fd234e49a21495085364da35d3b2babe7d24a3dbe8c1214a357cba13e5594652c0ca147e3a55c4087234a526d10e449165593e4a9438b26aa3a629cc765a2849f28d7ab9) (k 8 15 0x4744750f52a46c31a250a02b72fa868bb63e3ac113653a1e6993e5597647d5f27d0f6189f1fd7255cb713e5d9a25ba957713e87d6c9aa829dc1d0f670e6bb90e29d3623eaba1caba3f635c95b3049f47e766b860976a523e6097b3b0a560c7423f6d474bd4b50fb193b57d1f43c9f43ae45da0687b5f064b426c5f1cca560c745dd5b43ae4aba72a1cc4d7c886b94ab514a6bb0447ec6a8b0e69aae81adeeaa3322539034e4d343e3a9d85ba6e4e1466995f93adca72ac4aaf23c95651b0493aed4a4fc57d1e9fc9c4192a548bd5393f0f618c1107b696b4e602929e46b1829da8dae40c9749cd31ae93aecbd30d0f3d))))
(br 128
(br 157 (k 6 10 0x35c6b96e41d9d3d086699ae81d3c93a072f0b74f52f81a7cc59ae97cfc49f069c927cfa5e4fc939cc5b9570319ad3c58d3544aebf) (br 108 (k 7 12 0x1473052319f59d2f3fa8629da62fcc6b9176b1a9e5698218ca75ca944d53726a52cc61e17e4ac3ec6a2a72515155da36c310e12a43a9c979e8a756e5e0a19a84e258de40a8e8716ac308756aba5eae57f27) (br 129 (k 7 14 0xb10bd9aafd674bc4d57e285355b84d4d32dd5aaeafd674bd724dd1451ace5897e4de7a2c45cab6bf4f66a2c4bf4f64a162b397f635153d94b5c10eab4b9a62e57e27e9b2fdae3055b5bc9c4bed2bc972cd) (k 8 18 0x33430d7e97a7e2b8bb22d3f34ebe41ce57918769264535724e50d4f59a4e59593814ce4992e5792732914d9cb224ca52512725c8f49ca625c9395450f66da493972669e48db2866afcab264d1156c124eb72d23cae45f94e5c982258c65bd5ee685165536629a8d7335150d398a9a8aa2444d5ed2514f2bc8ad16b811825696a6997e571a69aa4fa10aeb296a2de2c4da4e335279f9a75f14a6ba0c6993f34ebfab19a529365b907579c92f18b4be9a4d1a693abe4db35724e569335ad5e48d922bd8b95a8872dc9baba1f5fb98b92b532a10d327ca72dd724d84da871b54458a5e4697f3f1570f6b90f305152ed86136469a6895e4b9669254d5151626094123555605232916eb92664ebd))))
(br 142 (k 8 18 0x4950d24ab90cd184a1a8b22546daa096da6ad2283794df0a26ea197eb3c5585b0a4a2865fd8d37494a6a6f3d2770d6085bc89a7a4b69534c158ce48784da265a236a1434899c86989f34f0652a8c5b82de9e8fcb5a6b11a6bf4bc96b065f99a9797b1b17a52a5b0f0cd2fcd396a5ebb5c93916f2d46c5cc3d833104ac0d8216f0392a628690f49c1fe8697a4b035c9395163e2b6b15057133adad865b29041d73514a4a7ce6ce136a330f069793d4bc97a7b290b52c69e97ce60612a46e6f39265795089f0fe97c0d279d9154e4545464e52a58d8c2e56e83c0e3ed1) (br 134 (k 7 14 0x2853b25a49d4fab9279dce42c4bf9696a50869b48625715888344cb4854ec41a86721899692d2da4da09796a6cab11a53b214a154cc453d574eca1a085f2ae839c89ea5ea925e894e458a5f6d98b44529366185bb5d2796ca45f85fcc4938c654ac53b4896a27a5fd1c97a045fc8d86d9) (br 148 (k 6 13 0x12701466a5b94b6161572bf5d4085b0d3d72a317b3112796b4417a81a5eb9a285c8ee61982bf644b14bd1f9890f2ecc8a8a9ec0daf25) (br 146 (k 7 13 0x1a4b4ac4cd28a9da4e549722869da4ecd1f55d5f53d9c939a8b04449912d434e5b791715065a9dda5621ae66ac6723352f17a2eadaaea5e21cab6693ab12b5522f45eafc35d7acd0bd4e59a3129aa0a3f2f14625cab5fa5e695ccc460a46156beafcbd282874c64e9c8b527d9167c93a773d24ea2a632f6193b09acc54549f6e49ebed089acc73ebf18398a4eb14bd72d9) (k 8 19 0x54a733d1c489053d3bb397f2d0ca9ab35852b41374099a9ab5b4f55d4d50f02308bfa8db453cd7c8826ed65a5689ab2ab2afc99b6d8672b9081504a566a729e97e2dd0f27cd732236a5a5693f5eafcc496540b42a08aba0ea147e6acd5ccc458428cbf64585a7d05726193d5fcb9938c32fe62d91392a56e569764b47d5c8d75d7220b9a7ce45cd0481ced27b38b930c9693abad04f25053b49cadcc498ce67ad1)))))))
(br 145
(br 95
(br 147 (k 7 15 0x4a44f5421c4b327489528a4a76aba859a618711423da7e5b96adf5c9b31913d364e2598bd4e852acc7e9c4529fa9d8cc04266398fa52a84b98c9494655946cb980a522cdb3150d92091652445d5c933643faf8489b29d2cc4287e49b7d562c491505512b45ccc69a2cd653665207eaf9cd339dc2455abe9d9439491916309294c35996d1b349284c10d9a4ca531a6919285bf0d0a12e632123494ee131d) (k 8 19 0x16f1b0fe1f94d4ed2e46cab998ab5dd5c39d7c4253b3397607b12a5698ebe618a12b4ae7f13f1b2edae13b2babe0f75f4ec4b24cc36b9fcbbabaee1aed2b1e59ca461aae27daf4d15139ced2f3f0bb4b839af6972be7ec6cbb9fd1c8b26a9696d565318c9193653186a3b2f14f64f0661a9a276979f87355e6651d5725d771f22a868a10959357f1c542d74c51d8c894c544596a4a52f1946d72274ab29456a44812e6120da9a96e489fb0946d62df))
(br 111
(br 102 (k 7 15 0x598c667095245566f1cc2b484ace4e339194260e9b9fc84a0c5e86d1fc9155a2c143195fd5b20d256095a5996284a3c2a5092c64ea385093319424ce9329a9d92d4ed569712d214c63790d425562ad26d7) (br 151 (k 5 8 0x8dc75250fd98c3449d572ecb727d722dc9f24daf19) (br 88 (k 6 13 0x5bd252d2f6371d47c2e6629ea3e9ca8248bf52906f57d3b1d4a69fa514952a9895a2ccfd0f24badc9f2ada21ae5ba151f5c9492dd5916cfd47d7709) (br 158 (k 5 10 0x21a7eb44a94e53109186a3f290a09e40ed4235d245f17483495af19) (br 172 (k 8 19 0x11a869fa8ec65394a468922a09770911d6892250a324649f5c95a4b5765998295095a6ab935e329ca5228248adcbb84e0c8ca523f5194352a122b72ee12171a29ca52474b98c82055248adcbb84a622509ba36a3b5d2753d6e4991e27cbd5d8a5425663311d8c922a094a9ca524650d4a856adcbb849044e529254c16b92206954922b72ee124f172529224650d4aa125d1394a4c1255ae1164fa6b194ad155c9221a240a82b7246126b) (k 4 8 0x292b9a08e248c2450c648ca1ac1))))))
(br 91 (k 8 17 0xfe97e8cb308c9525c9fecedbe4c978a147c914b55912280cf493a9f2f3fccc9eab29784f4fe97e8e4e4309ec9d0747cff7b0285014a91e35c9c2564f3724f3d3f82e583534ff279793b4be3e5b04652b2753d373f94fb3a3e2332747e5f572c43f85ecdd074f89f59e9e4dd27af94d2f4244b93a8c62e69ac19fe5e589591fc5f0beb104f17cc33b8fe498512f6ce1727518d4d2f5672f2dc6c3fa3e4f8d1156c111e4a9864f94aa9ac9094c501ba854956c14648fb45019e852956c11870123a4fb465e23c8313a5293e854b55747d62bb236ab83f98c5fc2f3facc276953fd9d3d2c4319668f29a4e97659d3e4e2554d4ed3d4a63e97) (br 143 (k 4 11 0x2ec930bba9f674f4b14bd764b93d9fa7cc3) (br 79 (k 6 10 0x1452f52d14a84ccc9704baed621b2bb4aa7b1b14242850ad52e2f4b5278b93f854a3aaea2abd284851fe66d7) (k 8 19 0x2cd0924c45a6c3fd5c2bb1ea386f15c932feab93a36970fe278cd47aec11e379cd3630d265ed5627e3d8dec12d4212792567ec33f98f0b5c7a3c488fe5aacf4f2a6b396a33e55922cd30d3d2d449ac71e32a55acf4924ca14eeee4668f3f2ce5357f56d1e27b199fded2e1625a9566182aef6a3b3495276b19f821b266193e9e970cd2552e2e4954998663f4e336be7fab88f162549dd2d214bd0bbd64a2b353d1fabea78774b4fe63c7f27a5e6313f53c8f559363f92c558ee9695c228b69b92a55ece2f52d9e91d97b0c23d5fbdb266f5d86713c6f27e9b25a4d9fc31a3c55cbd4b576ab998c307e3d8ae2f8fe09eb3a8f49214a14b89ed25572f5873f1bc26cde3f81ff1e634b9874f1529acbe36d7))))))
(br 142
(br 104
(br 143 (k 7 14 0x2c49351ced534bc97a1cbb14b4be929c843d24951e539182b98189527694b04a52cd318c84bddd4b2cd4d84891294a110e1fa76a32929ccf62ab72322dc5bd8d462dcb53f94d4c44f505155da669f12f81a4e6f85bcbd7652d8758c7f4fc1c28d372553e6f9870f) (k 8 18 0x30d3b24d03051c6d3318252967032ed6e2ccff2f2762dcbb40e5e87087819761bc99cbdaf472965be5a2da5e2de97d24ee2ad2f50a773715619c5b095609fc52ad4bb5b90f272662065dade5e0fe5dade4e8f236939274ad0323d3ba385b9876f16e559874f49c5b1dc5bd6ea14ee6e97142999339d88db5cee49a5e9f12f2c4b552c5a9631b5b8b754d3b4b8b74bdae16a97244671fc8b4f887254b125d562ad2f2dc9f16d2d25f035dc1c4f4b15590e97859add2f1495ba5ea3c6d07498b724cb616f37292de8d7274bcee20e60a2a28df47ed0460c649896652982a6a0eb59d84a8ca5ad34a3c6d1926e52cc49dc1ca99831596860a9a59a2ab72768d9dc8708760d3bbba9b470ce6b8ab43d3c9d9670718259cbe06df1825a8a9aac55a53474bcc39685c962ab2cd2f35e070f))
(br 132
(br 140 (k 7 12 0x6349d175c692628255ae3a1634cd3098d38ae412eb9bb9258392543d33b4ab7510ada0f5123f8d1d5728115661a3e51d1f49d5b41e76334ab2ecc33082eca56692a996e4691692d67699a6b713893b47d0289) (br 134 (k 5 7 0x1075051b1be83c0d810a6d1e4e49cdf9ca834905a9fca6afe4f3b) (k 8 19 0x33b0333a9309dd45a1328f2850a25aa82112b12448a922a89c73a03adc4515c932711374acbfb49465aac45c96a61a454132895a6b690790f4515a6e271604b493b512d2a5d049b491511c5155a43da48b4ac5515049b91026d272dc395cac449d06938510743d2649c93acf07818b361c7f5351541e3f6d0df2fd1f1418fad24d5244f9562fd6f030ea2d5021d522930c248a157219d2fccd5c8d41cd94ae2289e5415c93a4d5b4e3610511e4b5b08b72d87926b72ce90a54d476763e5a55b41e7628e93c0c48a1428eee8ac7f2212642d870a7d0b354539535078f90ab4907819471e4651224c93a5ed63411419b8d72de5769a484de9369162948f391bca54a1a0e8d85368e6196f2728f07a494d41e3e41d27818b128e8fafcb4b34b0d2e7725)))
(br 140
(br 96 (k 7 18 0x14e6b97e51d1c5f8fe29d7735c2d54e6b8be4b97f4715d276f8a38f8a78392735d0731cec878e63f8a793a6629dbe24cbd264732e5662957652d0f2cd472f1032854947e7a4f4c24ac9318f1a4f45a284b935cea544754f67624fa7434b59497ab70b3938bf2e5be27b2743ec6264a1668df2dd074d93d52aac57e4e16b27978bb8f95f2872d1aebd47e1ec3) (br 76 (k 6 15 0x9f21c23f4743a7628e5e3592a063032853eb92ac4bb344d966ad89f83af440d1f41d5ba3aa647d3e55aec4995628546b521ec3) (br 68 (k 7 13 0x24d032b72d47c49549b88a3da4619492d5f5495d76ae89474d54951742674b0a6bb5c89c49c93bb4ab28109394e97bb9274ed2f3360e114b54949d97a810493e99a5e946d249d07add449d97a969715863f3115b5f93e21ebf2acbd2d54e12fad94abf0bfca8c2cd26906a1) (br 64 (k 6 10 0xbf1ec9ea950714ab52f44e63e81897a1ebdcc55b28e5ba5e9dc1ea2185075a4ea2b6c2ad2971d71ab9) (br 60 (k 6 9 0x12e4d94b29042a5c9f296c2611d42958556e523a8c34105bae60e12a5cd1c5559843afccd1bcb70c29dae52e2dcb52ac5b96b3d2be395e54aa1) (k 8 19 0x17f0347cbd0de9528d4406fb4ab651a8ca4752d48529414462146a2528eb31043a5cb34c4d72957e214656695625e4d9ae52ce49f5b8599cc9f5e8392749c936751143a954655a9074c45aa9492124bd93e9c96b512145284414672755ca8456e620ea8726d662148b2d54a590d75b9566696a41c34c8b2ec513e8ea368a7545392850a2850347d2952a1c34d0e3690a529745a956979424bd4a6b1568fa764989f1564faf70756ea227d4295142368ea4ab3572610b74a8a225cb52ac9326c6129475146624ed2f20e52a4d7b2ac9795659ce50d272b72d542690872fd2e29c5ba5c9b4296a4bcb4ca54a51c934bc5f96e5e9729f28e4f97b7b43497ad54271))))))
(br 96 (k 8 16 0x249424ad644aa641ced2acc949392d0776a3e839e346168483d46da40d3b4570a5ec7392ae44cc341352dda83a4ec2df731f0c4853e830a760ecb569ce85b92e6ba3f0343e4a49492a270a4a8b55a438882959e893a1e2dd2797c0ca0cee1b2906a2dc9a38a7a92a1a4a8b95a8a26d444e7453a565a17b5ba870314757d6e61c6c268e29ec54284b94893b3fc9c3a8e2d0a52fd2770da0d245ea76a482f56e61c6d3343d6a136b9434711fb691e9291f439165592e6821467ed2d3320f1b43d422a2308ea2e62b9d2c4286925cab3b55b65b310a4ad4a193a6649e761865bd2497dcc98cb6368f88fa5e6badc50d3b6fa9e8fa6c99c9e064ec9d956a34ce2b39) (br 148 (k 8 18 0x3f50f20687c9487a4a2f649546927ea543296aa0a1f0d12d645621868212a64435ceac6d22d2529c4752d4ad94aa6a2abc97911439b4a1421c5d2fca3a091f289f6c229f695c461504294c3610c451c2858da4512d45ed064a46d2f038962851f6d2a0af4b496a6ba2b3b2e23296aa0c7e624b4b506541a4ae44b98552a2a9783e89a2d6ea5fd85794952f0b751d2e4d94abce44e2255251a6512c2a4a4a71296ba8c3a5a0849a3e3512b4b93487c942c97225ce265173494f487c356279161496d2c883ca5a5ad84c24b4b552525a884dda5912d4511866226d2708f9e4514b6c29896a4abf5628910f92a7a14f2743e1a16e92c0d0f434fd4a8df25a4297afd12747d264297a96c3c51d2743d2eadc0c81a6e49a4e87c55729112a868511945e92b412d57299) (k 8 17 0x16929ab4db58523f795244bf0a496d2adc0c2c453562a0ae2c1de65a92834ed22d946b1a4c6c8d93b525be30d3b8fa6f1521a2c45106958a2a1886930a941ca2ad080e6da6542926cb4698f465588a9a76c1a9666cb4c2851418f90a9d97a7d5c8bd4ec56d834be36a8d244d85b0a2fd4cc5a65f0f5892d1452f529413e96ab93881c6d2694e50d21e31a36979912d5418f86542883add4722b5396858bf5079d8a326d7ab940833a3ec7d692f5725113b47d724ed1f6697a6515661ad42c4e23f93651d2b54d3b7ecb5122250d10f47cb492b96a16d63182ecb47d194b57eae52247c97c6d0d41c4b6b30f17e3f5ae978b1838d72fd2f8d9474bcab87ae54331))))))
(br 151
(br 134
(br 102 (k 6 10 0xa950c27a44acd425b53b2da9ea774160c64608eb390bf50912465833114198a72b10bbab69fd2531494566af3993a8701) (br 107 (k 6 12 0x9ca32b72ac808bb4c83badcc360927588698cd24988c18ca7230519a4a1451a4e28c9f5f9566895a589865ba4c49e529c8da44a0e58a3249d195b5832d18f16d4d21d473b) (br 97 (k 6 15 0x166a1c9c6c92696848926c12b4a933e2690295094926c14891a569524f1668793a9d4f25a9f0a554a02086159fc912d582346364e501b7a964b576b721e6ca32bf) (k 8 19 0x41ada808d3adaeea6adc5b90e9f29d071fa5491b4a5392ed6e8c8df2ec5fc3c58cfc53c6eee16f773484996e42b3f5727f652369cd24d92f8a5a72b751d07a7a7613b52a9d8751d07398d1284bf25291364fa2c5013445b9a65496268a450f3105f9a25bd645f905663460e2fcd1448a934450ac662149565195b91e2b301305195fa1f570935fa0e10a7f5b8e4509824c962a70b54a56254b4d4a29c80982bf176689015b898c04ad3657e872a8a92248d2549908f43cbfab8722654e465a6a52f83fadc3934c5b97e87348d314e69a4c465012954d4c57e4b50737d7687398d32dcbf132608b768a52a53e84aafcb71491573f5f96f010931a56b310b552912a114e8391e5f8ab4c56ec12642de52a914e24cab21d7ed93452327))))
(br 128
(br 140 (k 7 15 0x5f96eb3060902bf16a5dade4ea516555dfa509b23f6765949fc9d3b136da4ec9f368872cd3b49cb75eae4a59765dc5fd6c87a24264935396ec193a76c30bdac84e94a89564611a4ac9e45eaae6fae6aa21c552fcc39d957ba8b330539286da305399eb349d88b2ed274ed77528ab24e7e2dca514e5f96e932849928d82d7) (k 8 17 0x691e599264d937c9c9411e4b94e6da30f4ab716755d7e29ea52e4c35bd7c4991624d4e29d665d8a76193114a459662ce62bf43849a9cb32edbe142a517c4697ac12cd6e14a60adc8b4fdaf271669face10ea52e4c35f8c34f8609672730cb95b8a4a7f31515414a5aefd18614a61a62598fd5354560d64b21433151535348a1d65414d4f215559662a2d6512186fd5454d51541b4931042af57355e62fd142619267f13598c9c534cd50893abd15415c857d434d52b98b0c61982a50fd1fe6aa0ae4989319ac9db21734adfa3fa4c7eaf42cf7356d2656d7b2794c3c29ab7a289aae61e16f4550e52a799a9d8c12ed774fcb317e60a870f93c0c24f595a5292e57a2e569ab8b949db249e0725))
(br 146 (k 7 14 0x191162126b1548acb72a0af5733104990e55a9cbf5c89fcc5864d64ed90c15491ab99a64c4d36cca40875397e5bc9d595c853c9c9f2fcbb2dd861828928260c3c60b7cbf668a92e4c16bc644ecc125a3e97ab9156cd8c9622c4b951d495453b9882047f2c48722d4e5d93eb90b95391e4fa45b30747c10f272fd3b47db29499b03) (br 140 (br 102 (k 7 14 0x15743c30cab2f582b8942a8d64a8ae33b1413064ec085fb0e76186894ac615c541ac8b93055198d542e51f9893130d83750616071a9893aa89a12855196896e849ddea736d0a14e6da28541ac8a12e663351824c8a924cc326449986c1399313077a284c14c6733d) (br 107 (k 7 12 0x49aa4b9264b48aa2f49fbf52d5c93250a246d16a2e54645976a513d5b4ca3f4e2528bd2d5423f4a1448c32eda2252fd2f573310b921d564993e5bc1c499165296a5086f30c5d22c45a4c415393224d46c1) (k 8 17 0x5097ab32acd12ecdf2dc50afc5fa244cd4b34d6e5fa0e16aa7304bb1a2609425aadc4296a60afe4e2dd071424c9a260c9eb2a5166458b7d1b1e106ad97e3054f3d2342dcbb439462849d5fdb42d489509826cbf54b3126a1836555d497e85ba0eabe2c376ccb8a527311259a0e87968a15e8a313e43b7c5293eb747d079d82cc71499562cd0743a9c5552d53c3c5590edf10ebf1668394a3f7229cade4e13e5490a9aa0ed954475095eb4259cd9440ab29aacabd2e2ac8de8f8d95c559aa84fb66dafd98ae42626727c7f2fc449023f8e6548d924cbd2fe624ca9c98a1e1e8f9762949caa3312634b5b8b34c49d176a52d44483f926b3225524a4bd55cab6082e4615994a608bd7f2eebe27489294c1ba932a718559d4353c3c2cd316cafe4e0a5204fe3396e5fc9e76c3))) (br 131 (k 5 8 0x1732f66210f316cae4d71722e4bb6c94360d3d98c9d1f) (br 143 (k 4 10 0x21d374fcc4c12dcd12632940d3b) (k 7 19 0x894f52d262b109f44962b91315c9324c4b960962162954c67b29044893598c39facea79393ed9051b5cc32e4b15b93ed1055ea217a3490b552856213eb1b4ae45ca24b4aa45ed666296931a08609621c5869bcc4a502ea9c872fe6296ae49aa5aa0c9db21b3312d25aae6530f172a792943e4e9dc0d39)))))))
(br 157
(br 148 (k 8 15 0x575413046fb12a1cc52733aaed2453d5d52ed296b4418259ab74721d311477ea5ab96f86bd7c9e90edf1b2bf9394b296609865eb5ca749c2e4c196afc959fc649fa6f250b92dcada634753d5a2fe7e09f6fab66e2aaada7e8aab64e31649539afaeadf2be13551dd55952dbea7cdcc69b327ae816c655cb7d317ec245f82949351962a5b04c32a28c9a6bf9f8a5a66d751e9e5b84f6b68a9fc53aee8aafc5fb4f3f93c34aa9a2928d349eee576629f9fa49d314fe331f) (k 8 18 0x6055129b49344a49494e5a2ac8d1849b3150aba846f9a6a5a6f695c9a26ccc4133af95fabb7caba7aa5cdd3f2ae9fc9e2a37e630129a9f89ea962f69e9ba7f012a5093662b030989a2df2fcd749e2b2b3f46ccb49995f4fe4e5ba6e5c55f6dd496fc9437d3f162b8c95158489e962df52cb54fcfd98c1c5fb1eaf8bfbba62595014f466a12b314256502808b968c542ce59d5d7266d6c84a97316f8a493d2fd662fd3d336b6df4c68e156b5334bd30c4e4ab669ae4cd8d45572848b92f6026c986bf146baa962e57e1cc5d4e59adf9f9571725e96f590b92f53e49afeaf96e9fd2c99a633d1665e956cd83c64689b24545f99b3f8c9193653f9893f49e0e7ea4b1f))
(br 160
(br 148 (k 8 16 0x50d2b47c84a4e6b90d988b32fd4a2e54f21b31424d7498a4afcd717eb490d98ab659a1c9617ea525cb317284936a7a4e6ba4cae2fcd717e5ead25990d98a1cde06b975629ca1b832728692dc8afc7edd46bd9d3d3dd1c4dd1f9890f47e8a40d1f848b92fcbd6ba7ca2a124257e4cdae465034251593aac51d4f93a569fa6e1c4c14049eb64bd4b61e29698c253d4663e4044891a5eb657ec31454c5096fa9e4045ea7b1945481c264e147154f66e0adaab0aa6a63094663eb7) (br 97 (k 5 9 0x9f4fcbf10f35d0e2030f35d329323280af4164652e61e274652e57ed94b51f) (br 91 (k 6 11 0x3453926222abd5cc652d2c48cc94fd1aea3a8aa7a6e98a4e95a4b010d71fe4e8ca5683907555014551981a92558ef09) (k 8 19 0x96c3d074ad1f0c6afb194b501495724c5452327ed7d4a4951b6b91943cb32fe129f1665c97e35d7a4951f464bd21292a8a8c9ae95a6e8fcc44c61e9ba3e53acd5b5a468a62a7a3e7ea5a92c1d0e1aeb12fc6baf45d97e5997a4651f988d183ad287378b92ccbf1aebd2027ea6295a5a92a4e8fa1cf60d95c9ae9ea63194052d3f42e4bb8197e499b287a63094fd1c999ae9ba62424b18384c9155cc64d92c4d1263013f50987881c3e5617266c554796a4a425252eb1541e4eab))))
(br 163
(br 148 (k 8 16 0x22583492c53d0bd4b4936b96e29cb72c2bf938c152493cb5bf190d98dc9449e3649ccaab31930d31a486b9bea2c6f0292ae7014dc4645c9525e95a58a7c936b88cb5d6e9b9194fe4f0317a6c931514c3bc92a40ec24c67a67498dac68c6d618c97730d4f49c98abaa798693af43f53534d7293c0e024c545131565b2c392c3c6b9339685fa7a2a8b152ab25d66327a485fc9d2b27ca7a4f0f6c856c58dfd6f274fd7758c9f37d0f81c3428d6b23e1e28c8f49d434fd8b57d7e5b9ae2e4bb0ad5cb7c2cda1535beaf91e6badd27818699fa46c3d372aa98a1f276cc24a4a7a988b0a9ba52d456a6e5d6baa6d54a2a9b31646122965fb0c9fa9b0929a5ecc64a49d454c6331f) (k 8 19 0xb55ca93311315853d87b6487a3e1be5fc6d2b4cd3f068d2eda9ec1dae2e45e9525997255a859a294b92f2d8a7244b341f56d66d8591306a5b468a334b923e83cfc55cc387a574b2962a59b4598c6423e9bcc61ea4a0e8da72fd0d9644b5334ad2b7271f6da1b299ae45c9b2b1aaaa22cf4d0f45d3349d24ec89c5335469249da21bf57534fd2d4d9988d1055d5d65366627ea9aa7c9e1e265070afa4cb95f9556459a4e4a6cc55ba5d5ca8a6266b23490bf52e4e9b8ab87b664a2eac49fac1cc51b49656334bf3642896d4387d4ca04ab1b21135766cc4b3a96d18cc246457517e4b9af5b5dc98ab661d2d3f93a6e55cbd30c6197a559be424d998c9e1e819279585f612a2c3cb737cd756e3301))
(br 166 (k 8 15 0x32ae5554f48db64d14e49ea9651951186d19c9b315236878a9c3d1f40db32526e9f8abadcc38da6698898aa2c32ad53878d12daaaab6a4b0c81ade4e8ac24998c387a6295c0453e1e819099b88ac9d4f43cdf4dcd714e9b9ae9f26695a6e4dcd74fa1c6f9ae43a4e8fa4ebe43d151af0910987a8695a4ccba6f1fa98989af1b4350940d334dc2c4b984a071f0d1868912e6128ac9d6e12b0f4fd3712a6bc9c9badcb396ea5c7d3d24e6b1094557212a931bd594d5b280afd8729) (br 169 (k 8 17 0x61c0455d4f4ddbe81a9699a7e839313657e202b9544d13361f152b26b99a37cb743e1298833606aba62a4c260f2527281cb430d4542450b34b4b5e1e5b8d79f8874f4cd83c64514cd8c8c3515b2a8915516627ea4b1f1be1196b97e55c0cc39f94525d670df25d737758c37c975cd3cb390ec394553b0c4d5b30917ab994b49a06d787884b7d6e043c0d514b4d3ac9ae61c3d3116e6f9b27ec266e17765d2e9b96ec353d312aa2dcfda5962b3c263f29) (br 97 (br 172 (k 6 11 0xa2ace9ea56969094a44ca529323280af44aeaebbaced94b66b0f19a6b97e35d772fe533f0bd80a2a929755255f848d18d8d7292bf4fd4f2eb0f2c79b2925e9b35f94c9c424854b61e5ba3737) (k 8 17 0x10f17f3f21e8f8d729eee358b9245015fa944f94e6b8d65f927296a7c3d2b29f1f4fd2649d2b47d0f4df37a104b572bf53e4e9594f52e3e4066eb7046636bf9f96e52d4f4fe3e10152afc6b2548787a6f6b10f27d4fbb937b4ab64a4d921f0114387a3e9fc648fdae7a09727cd7bbb1e2f6d70f0bd87cdc5ae1f4f4fc47b1e539ae8dc9cb7a584c573151294c53d87bf48da3e9fc642534b50e1e8d8949c531938ab9f9030905ea534b53d6b878872ad292f5250b56c97abac3e4f015f90966cd44f9aeb587249d4f35d1f1fd6b5f8a735c80afd4a2ce9e97ea19fc8faecd74dd6e13e5b9ae9fd2c8fa333d1094951f9391f8dafc5fb366b5f)) (br 91 (br 181 (k 6 16 0x426be27b1546daf2b56d4b5fd7759c95a964dca44a53d52e2a7ea1286d3d431674a494adf4b4f62a4a61337237071199893140e5252e131f) (k 8 18 0x1154951b4651f23246d1f58a7a35d4f47d7e630c8c264e999276f91e6463e24ebf47f4e426f623915a7a1c2fe2a92a0e8caac80af422a5eafc1530d45692df939ae2bb0949cbd53d499b9094ac84cdd4f8fca423ca2a671f59d078c9627e94f41cab84a021623057e47c9d2b35d1f4de5365093ae50747e62173318d815ab96ba3f159c9629293755c98c9d0745483c96124cc99ae6a5a5698b5d1f41e3217e9bc553d495198089ca324c53986a128ac9c4564ea2a1281d2c426065eccd432632b11550d1b4aecaa497b4f1094564ea5a9e95a66d74dc46dfa8ca131f94d7c569fa4566215a5eae4d7809a22b525456124ad3359d078c91b2922ed1e4653943515426bf2710993a5b334ac2128ac9d2b4cebed722a86a134f4de5359)) (k 8 19 0x424d140459d016f94e17adf9ba06838b9334d187c548a9626ccb43661e81a0f2513f21e0e455435555721e1e43e57191be514b3cfd5b145b39af4f8790f4266e81ca43792a3ba6e539275f858af5ae0eed74f8d717e6baacba35d37b585f8f251a6e8543c9f40cd952a3e1bf2753d2b14b0f35d3729e9997e8fa6e6ba7d0e4f4d90d984c9d434cc424d93462b2b4a4fd2ea8aa5694c052524f0314e6b99b0f1be4d8bf6bc641e4b1849a28cc1c83a6e2e53741d628fa7a4dd465f88190aa32f49fafcb16ba7c87a66a794b53e0e9b9315163e6b97e212a2c3cbbd3cbf1be23cdf8aa4a3661e81c9ca793387b5c6896284a4a8cc1c4960e4f9466bcdd56879a847c9c4a64e81a7ea1b7c5ec4f4fdbe45a9c51b5c43d1681c1c8fa1e43d4e839076ba7d275f))))))))))))
(br 139
(br 97
(br 141
(br 108 (k 7 12 0xaca7294cf4a0a9a94a5438a4e54ac4589393891ebf1751a2996de861cd392ec9f214999a8bf62c8429cb54c94a3897a11ea52f4bf939414851a54c045652a0f647d650e29ca927e7a23d7f15087595325648d2a5630d) (br 94 (k 6 11 0x1628e8b1b4cc4a92651517e97ae45c98227eb12e4c192a2b291126e98a31cbf5c983210c787866c9c9b2428d478a99792f2a4ad4f9272a57f01) (k 8 18 0xb9202b5274cd12ec12028aa6aa910f4bac418ab1236426085299a4ec748d11ab1988b9486523062a869528507163c875351580a1a8ea42304b12a50d17260c850a4d0c594844a14c1909214ca1a8a929548972fe025b0855c9822a47f80a2a4061a690dd6098a988b190a2a8695225e027712fa0a9a5068a504b93462a234a1a8a9eab25d4ada0a9b0198a6a56c19a3111d23a0b04b91324f5415893da6c064a14e588ef816dd6f334bb908a1a6b213451542d5c4de4aa7a3a68912346729484756ec491a9a98a316b2449894d652b1908ada6f352dcc52422de5298a72535474e5214c50b1d1414d57f15495722e5254a5524745fd4f1cd1e31e1e4f5213f92946dec9288294aa44e529478fe97c9d832d)))
(br 91
(k 8 17 0x121466c6467562e721c9c7c8aa024d17eb1cec182b1234999093592a32850439fcbfbda4c304b52a44c94a9a86eae4c12a6ca8508cd5d0a693f82a50e9e9fc54afd2f9684adfd8f67dc32fd2f9d87f13d484950a6873f97e3b87635ded272712e12f2d1934ba14560db2d48c42d5ca7a5f3b1dc8629a92a725acb4628b142d5c8e87b17c3b1ad7eb793f3b1dec64f0ac933214069e484b18f8a945449c057e2028c952bf0976888ca5b3148d154955213241a4d3b809fe4e5b2428093d27721121406ae96d3c1fd0f7f12d13a62cec86158b72f9393e67232aba2a04fa7d5c8f9093e05b4a90f7f1ababd3c9f9d89cc74b14f52127e5a64dab24258d5c1049990d8e3ec70b1478608952b5a2549fc8f27d0a4bc1a4fe47a5ec14644351d47a5eb12a65a4c58b53d2b2ce90892c85636316390dbe3ebb)
(br 96 (br 99 (k 6 11 0x9fa9cb52b496a7a9c8bd92a3a809e4968b96ca3e07f53a64ad42a542f53b93881388ad25c994688f4d84daf63217b0f53c8fa18bd2e6472124e205232951e49d4e234631c506b1) (br 107 (k 6 11 0x8f093479cc39cbc4d90c56952539364f1273c9274aa42486c67f286978831fc9b2e88323c4e258418b6bd1062db6502535434bc8f5286710a8a9525b49c3c4b4fe278d947839ade27a9c7723e5ebb) (k 8 16 0x4990252a3d5f0418bce64ec562190d23c9524c9f2f25e25936498fc36493ced328e92f194951e502528a5ab9fc55c8127e3bd0c673f87f2a5192b2a2cfd4349c2f9791d26c9e2051ebb05f24d5231936418549ec830f8aba6c93278860b28c862428ab349b28119340ecc349b37d51c9347893159b985d2d82eaf6ae2f529969b264c5b258793745b4986696e8e1525d4849b9e502a7338b52942965aab8b6295316ca9c3ca4cff0f1272152a21493669572ae4f58e9e58cbf8a648441deeae7fb7890d3cbe286299fd7650d4d55c90962aba8ea6a4b2d12518e4e3891a296868cb6416b21334b1bd8b6938784d9a4428ab3498b20c996c8ee8125b2312aa54788cd5e3e2737f1ec67494ac963572cb43129a896393a32a193e7e97))) (br 86 (k 7 16 0x1224ea1e969cc07392cc46d242dd8793d394a447e621228d5645d1452390b1cbb1269dc342f6629485ec3cd3aae9ca86c72ee4221c4cc84950febf8aae466a524b51f24e424b49386b444bd25949a2a912f4957e87b1eab88aa4eaba4ac72a4bb5ea7701) (br 151 (k 8 16 0x2967649a6419a3981ea74c8a68d952ced2d3f899439194857f2706ca02a72182c4a7295b248a5b5b233733985396a52b6501344fe8f13f870a74c97360d1e1324694ad92a5013f93f6f1274c8d93441b258a9eb72747d5c46529538fe439314b5ae4f8398b619c7342926a720cab21c4fdb27f1b25e8e69f4c83f8a7431225a84e258d9214fe338ac5e85894abdb9aa643326bfb0e14ad9b9a567347c3c24eab2743657a66a9d1e23d3e24ea727c3f93f3f4c94abb) (br 76 (br 161 (k 7 12 0x13f49cbb24231d2a58b643f92e5b0bb4f92e69121545b25ca3294a147708f1fcd78793f4b88f4fe4e930dd87a7e5d86ec3c8f4fd2e2f45b2158f572ff3b0954846b2c5b227eafa9e85ab93f49cee27e9735c8f11f274989f53e7739) (k 8 19 0x48466cfc9fc9c1b5154793ebb27e87e3c31cddac96294a6ad924e3761e2c67e4b96c6b92e4f9a45064e91a8e58d7f3367f7327e5e9dc6c9625ca3256642850d7878b63f93f4ba4c93a7f3b2531f14e6697f19c7b4b83d8cf3b14ad9638b2afed3cfd5f53c8f938d927c8f0a5b1a471f5dce4588792b29cc84872c58e47d395d9394fd5f53c3650146477929268f9386bb661f6127a47ca74f64225cbb31e024fd3d8c88f09331c9747dbc5dd7c3fabe5f0b93648f638fe4bcfc9a97aa0c7c479416c90a5ec3e4b5716227edd1c5014a67a26b6324c9ea7eadc9cabced4556642668485014bd5c3f9369ab1c86cfc4fd4f4ee428ec9e734d)) (k 7 14 0x13e4992271314951214c66aa6a740fea72ad7e4a863af642b90b93891a566429c935534556ca525dac4409312ed7a4696294aa48e94d4851d4493550d3124d23b492d28721ac9590e279a092124e72102b55045364e49a6a2a86bcd49338ac42fcb126b3138af5b22f487ac6522f5354a63224e5daf49316a4657a4ab66028f)))))))
(br 88
(br 91 (br 144 (k 7 16 0x6298e5d90a3764f4f4ed3123c69afd1f29e1a26d4b51d518932846f27d2f8da4e4e8a127d1f6397e0de9d9428fa5c9d91d50a3f3949da608724e9e97b4c97c6d27275bab924e49da66098e91047a3e972ecc3a8da246d2747c9f62a6c10a94a725b8d883ce5a693883a46a12b294cb576d7) (br 128 (k 6 9 0x98a9a6eb4ca30a193aaebb0b92464ec7142499224d85093ec72fcd15c8a35a4a1245af1b14d13f312fc51a945348d4797ec16b94d25da303) (k 8 17 0x5648fa5ea35eda66291f5953b639bb1d12a35c91929bac10a3496365bca31469f81a4e40d514b443ce55925a8192f9cae4538914e55a4bd7243c95a6206d74957635c9724469ae48daa2b184e96ad39ca064bc757e2955b20c96a3e9dae448973256391d6088eb4d276ecc425cd30be4ba621b5361654152a8c529314dad4c79c8d214ab50a59c92681a8cc7ac89b4c89c94a8da06a331d72d10d72e6068f88d2365192ea8a4e931ae52a625c97e4b9a26092f62c0c60862d34a52d75bbc8a5316c21a6a556da253dba53d2f9bcb45d939245a681c7e3b29048a77591366be2455eb26954429f1b6848741eb32d14a48aa6622ed57574a926551a09270c752887accc51d0bb68a6c5aa9a9db5e72276dd26493b5d41474a5245824b6530d))) (k 8 19 0x91334c718e31d9a6b8dd5c82ed9a891a4329e44d18e69a0e60946592b44dae4ddac8c7152cd0f2b4ab4dd2d2b9a08a8d64b9a6cc40d256ac271285591e4c5225ae14e994bc9e9bac1938b4ab2d726c911e66214299565554c4b4a5aaa9a650a259a0cd9ab1cd70a14ca0f43374429aec526c66b4c4cc9d732113d6b869b5ca914d6b9c64a6e86d1c456946d313b275c8d3374a948b643990a5d8b0acb4d3052f9383170223ca1b04ad98b5c4d91262a446baa281d646998a639aeb992ca45693e1362153e539525dc6c949525352144a3c2a5364994e225a65da642d9768dcbc1bd0f4d91e49976c16b86090f27236a79ae93b4c6b9c58e29c9f6e82a5369797655b5ca3112a097254a9cc766c042258abca7a6e88da4a4dda5591ae63a2469936b998925a8892a9b31a084fb4cc7146c53765224ad731d3d375831d))
(br 85
(k 8 18 0x101284a90c587927458c53760635d1d335772511e3361e9f92321c9f33925819ec45976484a12a91a4d89f1f49b62ab45c880afca96690e4f98aa32322ee43071250a5286323ca9c53c1d9a6cb041269728d035c8a340c9b509150873f8f280a2a54c0c40d225a99c96aae4797b49a0697139968eea194222aa5aba06a368850c74a55d87f1724d93c26d8a47a5c4864f6325f0314a10662cb4a11dec681a8c52aed825e95723c9388737a5e671827f2edba5f8b99274f17d2f24293b0ebdaec52d8cbf050afd4fb1a8daeb7)
(br 82
(br 91 (k 8 19 0xb913b49d694c9731513b4f5a2206b96b897b4cdd31c254874b8da47d6529f3b5658e5196ad18ece48a8bc8c339051aaf395a6ce34c553d688c722ad1509232d22a27cbd5048ad6446d038eafd2f5c85fa5eb9509233113168aa4aa97228471254b98e8c79888ea8d2f0b98ea55a2c12c2568c19893149da21a66098eb94c4dd2444be064be3ed18eca4638b3a1c9ca372f23642a2a9ca8da24b6530d1574a54621c8fa8e0650d2f939072ae83dbd8f1469dc7c9f4bd27698a95d92f2849f5e93125e9cae4912a57e254a34bd8227297b4c3fdbd452eca393da1c0c5f8d69ea5f276b95d55d2916f9daaea34f5594b49ec9d8f1910a55c3fc9e764bc8728e061424bd7b1b05b9e92a4397f0325ebb2069da8dae236bd6e83c8f76554ca327c438d64a93ea110e51af58f01) (k 7 13 0x28d590e254b0428e622a67ad90d335d726c98329093cf559152bf28ccd8d88728cbf3655a252a94d46b97727978cd31ca360c04dbabe4ca5e33466d15034b60e25e3987366a9c8f2eca331d831925e22ad3519364be32146b92465246446527539e4c728d831d))
(br 79
(k 8 16 0x5f86e9423cce5a22b2d131522122d14c91f948d18cc748f89aa4d6528636819ba2b290cb51f2858e5fae423eb92c73b639315da069b054cb4a18d8ac92a5fae45197f19818ad264a969b5c6c889699426e81e52d9aaa27117e83aa51908aadea8c84e222b215ba32c7065485465bb146396edd5c844a3254cc42df2163ace5bae53626ca9122508bf21c794bd194296e56932d315a4c89adce368b15d8d8d9224794650a46d3236489264b95691983b1c2de028c89e509193c9074391924a8f2b4b75fc0dae1124c973214a483c663abd)
(br 76
(br 91 (k 8 18 0x2df1f1bd030796898a468c1979a6049b44dd31cbd2fd3c455396898e6e9fc5da068f4bd0e1825e9274f23c6f4dc9c439a63e9071268191e8fa5c43ac2a0939506ce90c5469a3663ab2dd24e8d98e5f11541d0e97ab24ee426911f4ba0e8aa448a9ba9b68915594dd47e521e57559c1bca74da549da9e3f8be94a8d2f2765ec8426d4697a42691a292a1a9160863c1c81d6d27122c18cc740fe87499360933fabe87ac87f47c953588ad3c8fa9f3b26e5ea9b5924a45475461426f2f4c1126d134c4990a4746d509fc9dc7e4241cdd97ae486a529297246c465425eaeca311f036089ca4a90b4c5eaec5ec6cc3adf038394f23d5f17abb46e46d7) (k 7 12 0x2ecd91210bba9ada4ec659a2edb2a703da6c7921e4e4663a41ca9a832546c8f95a8710e5d13b8a8e6a35c84494283c64b966b1c21d8e21d4e1078c982a726cc766a3c4bd0718e46d4eb990a4a5491d164a12258219b3f24ac127f0714e5dcbe3215238c94893145498b3d113354a5b209160a37210f6499172f25e6b21e02d7))
(br 94 (br 142 (k 7 12 0x13d5e4628e27911e890c75194e4bd6e4d8639a693adc5ae9e97c1e4250d25a8ae483a9a48573410d331546485372926297912928bb31d2d83c644bd215386ba42a75d8a12356e499224f5294d887c65462ec93036c652144942a728d9ac1) (br 128 (k 8 14 0x29cb749429c54a4250addbb2f12734d7e2b4b5274a36396e9118e53898b1d6ea78b731d824a54669a6c5fcec518a346d7e28d212fd6e53a5e2a44190ea3232a76cae4548a98d84d9532542869c6e9a23721a18939528f5bd3f2ed1b978a92fc6b21c5dc852f5b82da6ea690a8ca6c5654e5a9225bc8493284a91424591a4796e4892654cbd82d703d91a891a4b91c4a98d8a92ee5e232a742919564a968454dd54603da6d12508e28ca9ca914ebb28d82cd) (br 140 (k 7 13 0x87a4ed7334bb11e4d9522e6b691c945c99a97849edc6cd7c669a72f98a8c4199aad94e136c729cd75c8b9488d7245b2314bb34cd754c1c40e0e2cb3156d4291952b7090a5ea72ecb724453a4ca96b85dc853631d462a6a1a5e2a4a1a0ab2a741cbb35d9ac1) (k 8 17 0x639595b94ea32fccd0a337706cf851c3cbfac85ba7551224dd97c9435c48c94f29794629ca12eca366b04315ae23c934897254898ae5460bf1e5ae47a4cb509887287938e2a72629d0ad5f91e49d31639529114e24ca92757e63ae45ec735ca8e4ad91365482fd596398ab951834d7eaca5eb920653952d7928539a6152bf21d4663ae4454355696a54b5d276c9832909b5366220e56a9b314f5796ba4e6685d89266c1cad23d121c4f24bc50cc534d462b47b21d364e942c724c5167e93ab687a5e6ea9c5091b53b5c31d4e699265093a1b54334d46bf09d2858e69946b75c8c71e42dd37274ec28512ac93d948f246d295bb5c28512cd608932742746d5f88aa8cad49d8e4d54349d4eb9127538714796a4eb5db321)))) (br 142 (br 92 (k 7 16 0x1a32d4ed27129629ae68c6c5190f0312e51851cb6de21c9526cd228d264e475272695084990a3498e970939690aa325a69a4e49cc79ca8565a7abe81d6441d69306066ec7c9d9651fcb2e3d3b1a54236e2ea5c8de4e5a2364b6f74f49d2629e9da72c72829ca6eb2c6d27b7c846998a34c815094e2df1b51a4e346072f2069394d072a893a94cc49ca431569982bf) (k 8 13 0x2728cb5cc72728a91a8cb1434d2f438fadd23e969420f29712e9311aa30de90a9e8fa6d8a25a8fca45913650ce5ba07d51a850d1159095f9ea5edd14650b14d2142539371b28c4665abb14628d7f036b8408d3294648fb1d22c11424aa6224f73594a692f25582b0cb443a5e4ac0cb09034c5216089b2e9e6b225f03182b3a6eb08979091e97cb4a6a7a97c7e524c5074be32136811023c863a05362aa545f17350a069db5c3a8814652a62a1c0de952d5364397672d1)) (k 8 15 0x8ca4260c9c51ac6819153764e98a6c4852f465a65f98262836a858e143214bdbab914241e7628cbf81b5c689521a262a8c9babea7d6440a3ea0a9f2122abf20e6ecbd724641b507409a48da06498cc8aa4683d0490a32809a27b24a8da0f2f6b92149519404639ba68ae537351016ba4e59d21405255ca6224292a053134457d895cc052f9ad3425ca929ca31d5729893616d1b0cf7b29e5fa5ca317248b4d262b293d7c60a3c62afd2f8189097e97ae51925ed12a4a797e97a324351993936819696340d318fca44ba3250952464a925a8fca480d352229a98b44dd1428cb1431e9e8fced362a54d404d120696ca491c65ae8d)))))))))
(br 97
(br 148
(br 142 (k 8 16 0x4fa9f3b14b5b8c709767c655b98f4b7e816ec7a5bf6331f1192be96bf0b95b98247e1337176d721a57d3b2fecfa9e49abea3c348f95e4aa7b1960886a2b4d4e5432873b5b89351cbd4ed5f2fd1f14a4a8a24c92260a4349038966c12e52a47e963590e5fc64c57ec9c465375785794e6bb04d1182c996acfb1b191725898afd93cbc23e49d857593aa68c94daf88f1ed61a39516255f466d62c4b4a9a990d78cabe15f4b93b065e182bd24c51ee6afd4ca3b2e6bcbcaf4dc63a6f1f92852932b924a4a98ab14249794f4a962c17ec3c9793e5f8c11832731d0f51c5256290a1381428a3adc9727cbf43d2631c63922b94846ba5e87b057a43d2f37493a1f610bf93a5f4f48497a1ec12f6d150e5b1b) (br 143 (k 4 8 0x18e5dbf4ad2dcc153525) (br 155 (k 3 4 0x1b29dc249da4315) (br 147 (k 7 19 0x254711ad210d6ad179b3dfd9f22b4f2fd3f2622bc7b589b20f6b16397e2dcbf8c85fd3550d41b3af659abcc72fd4f808a7c04b9909435053184bf44f52127a90d0e1a166958ca2ac116256aca689b21b2a8d64bf8a93f53e427e8d984d34b38b1af8b19f8b31dd3f1fdbb6844f1524799d7e2cabf4b93f2fdae17f5f53ca7cb56f1b14150e129ea4339) (k 6 14 0x13e63c6d0d15f23d4f63d1c426bf7b2bc90a1a84a322f6364250d3f5192368cd9c42a77751ba86a93214f48ca4a90a12792c58e565674853d2c55f3f09735d779f93fa3945bd9672b55ebf)))))
(br 151
(br 142 (k 7 16 0x4b56e6bc6ca8a367e846a240b28da496a44ab29cac61a2bcb7628c127d0f2dd1b6ec842be427e8b18d8632cc9f87cc4609213045ace52d1ae6292293af63612d5b93e5fc6cfe47d7613f3109f98932bd4b61eb905bbf53757a3ea5857bf64e6b8938d84cabe1ed1052adc2cd4e6ba646bb44489fa5a95e6bb064e0394f54e479aec134452ccdb4a661f19) (k 8 19 0x15713950d37b799aa7b0eaf27cbf35c2bd5b50ece4d539527462e6a7a86afc78af1fc579cd672704c55f4151dfa5f9ae9c85e95bbe85e94aa0abf861ddae5fd9c5f8ec2dcc1a08d74c97ba3141304855791e5b93c2836755ca55784790a60abc9f8f1325b8a094aaf39ace4e2bd572b2a0c9c9f51cd79fc645ba8a96a8e5f85256252a9b6768c2bceea689f8f2ce4e2bc8cc9d47282d79fc34214994199763c774393f478a52646719356d8ba49355365aabd9c2ae5b13c673b90ba32ae9698b498de294fe264ceb35b89935d3e11e59c9d6f4fc4f95a54a6a670ce47b1e9f90c2890e7f5fc6d1f))
(br 154
(k 7 16 0x2869ecfd370b72a2adce4abab71b9394346e6e4de7f094b4546ae9ca7f2524a9e8aac24d1375314f64ea7bf45ba86346369cc548aa426b8fd4848f242992b515242a4ce64f0117e5bc651f272a5a4e878b4a47094664a34484a6290a1487a4c68cb46b97e90a8e93af63617ea59474ed1f98ae499505092b698a46d1485fb1d)
(br 157
(k 8 19 0x6b98e5fcfd1f0c7b791f5782b6ae9c9775cd6f31d395babd7f57e4e24ac747cd79f90c57a3e013adf0eaeb86a6aaf6716fa313cb363d7f2735f9388495f575fe7e5b11f4dd8e2d63db1e7e027d9d371dcc7a18874e5435d4b1bfabe4e202ad5f9cc2f473b78456df1fd58b719c42a4a6384fa4cb531c7ea2a7d22a84dbd6f1f53cbf29e3396ed74de962be4f8fd4663ec70c71096396e3eb716e7f2fd37b1860a4a7e858d2d635bc7d5e0fd2d9824990ad6b3e95182539af833345e8671fc862dcfd31cbdb18a739dbc929faa58e75f272928c12c5fa2929ca32b1b04a4a32fd49686344c1424b12333d4854b5b8fd33abc464f63f5192d460963395b88cadd5f1f095ae4b15bafe4f1d)
(br 142
(br 135 (k 7 17 0xc55a6a248903090b5a6ad2b12e541173312a28c919a9b9654f7ed395146736564638c7b327a9bd4e865445e95f43193a1d4f1e4f53150ebe17a498b743a393147ca1c84a1cded62925ccc457d3da4a1a9897341a684ad250d2e449cd731d515e95f1931aa89595a56266cc64ac104ac9d256092d5c962849a214b5c9a27921cbf07b2ad7268ac662fd2963166e18abd4b706293093468e596bf1b) (br 143 (k 7 16 0x524a5ac693c25310dd334c519a3f96ab4a47194c891a6319688b75c96231d698ace42c4d14b468cc45ba58c7398d14c473b79394c6c63f8d12e4b15d8b14c4bf5793951d4d93bf433491b07395ae324f69a49c95545312c5fac10c72ec5dd2d2784a829898325) (k 8 16 0xeec71396393e849a31b05ed1d5f8dd3c46e8e0878da334796926b714f8d84297a96d1d8f231098dafcaf25a6b9262f4484dea735ede344b19a36f479254e5214255e4e468bf69e4251923d7e2fac729cacadcbf21260a328505990eb72fcfe35ce69315b9ca9a928c17e909455195babcbdaf890b1cd74351914e424c557bf5252131b0fd306822bd2b68a32425194967b5fc782f686a2c85414642bd9f5257f2fe86afc248c98339212a08bf9697b1b172322af68a5aa2a82a79418cbf64604658f492dcef8f214931855369249a5b6f1625caf463c856389e2d9264651b5ed7c68d3c4ae125cafe8f270de2dcfe4f8afa9e8ab053111ba793f2129eb142860ede5ae9f1b27e5a18263a4a6f27d7a4e44cadd5e1bc9f16e93a144c85aa54c5374d15babe1337)))
(br 143 (k 6 11 0x16cc9b1dabb8d5c2739159ee2a4cfd622deabdd455e7367a693929b571672c6ae5fade83090b7336ae9f9827e97b19) (br 95 (k 7 16 0x46c4bd1d5f14a46d7a25cf63f87b21c7fab8bd204ce172fda69675ee869c8b12f50a294812f43989eb1478a5534b92c4675b8b31fc6756c9c529252b490a726c9fa92c6c429fa629b30d588b1464d9af8ea5591b5ecfc27e38a62b14350153dfa4264aaf) (br 107 (k 7 14 0x264a508a178512da6e6ee9a5049f592369baf445509aba4e6b14184a5a86a336711b4ca825e939b3a1c86a36929394c5254069a24f014c49fa4f195e91b49e833d0a6cfc80d3c9f4c8ad27d7b2108da5a8d5444ba6c90ae6abc9f1e14d8d95b094952d4367e378b3a7f1b2365bc369e426beb1) (br 91 (k 7 11 0x566935f53d6f4b446ebf5703b9fc2bf593b88763abd324c543534a3acf6f2337f53e82524854b429a38a54eeaf0ee6b1e54a09957abe50cdf0928ea1965a6c34a78df1b58c9c524858da4a2b35f5fca6a4aaf0bddbd2167d5ebf8b1afd5e124f5654862b37) (br 79 (k 4 6 0x8cd65092128acdd4f212405414263747) (k 8 19 0x286b6a929eb04b98aa5a7ea1a2bcbd3f6335925a7ea33450b13f4ad4955e2ca8ac6d25a49b30925a5e9365d9435254dab943bbae64554356d6713c6fb789e88547a954d2c4bdaf91b3657323c9cd252d2f67e2f412b438ca5a334b327e63d0e2a86b0456d31848cd485314b5834d28628659efe9fd044aa94bd8c8a55361a534a546462a028cd04345633184bf42c4a5202992b6128cce55f272829c9625290a13d1e21d325344cdbc58879334b167d674ca9b3f21d8e9724e534609217ea372786863b051b8a8ab8bda1b1e034f2325d4cd848853f44f69242a3cbd13ebe18fa497a96ae68f379194952d434acace66c267e55cbdb7823e031ba7d1c2ce2a9ca124052524e43a4266c54578d98da4a504a556c258f37)))))))))))
(br 140
(br 96 (k 6 16 0x14e2ed035b9e53d0fa2f83e91279559765b9321265b9e54e3985ba9c4f6b95edf15e2dc47aadbe6b0dfa38891ce5e25e93a4e7621ed737cf649d33918a155b34a313d28cdf5ba46c7) (k 8 14 0x1610a2248fb2506a52879334a2990af2fda66b99a3368241d6120f4120e91b5c91b3532711321c64648ed2add443484ebf4853c8fa25ed325ed7334e241caeaa32f0934e94afd28cc422c932ac9b988c73160e1e54a91887a4e3cc1c31f02b48f2a55446b98e3cc8d32811ae6399a24652a0ed715e4d926cd388714bc1b4876b98efd9890210e97a04712a2cd4ca2452a0e3e98a3148348dbe6399a4c523146358f2c50b7988872bd6628e0e39af6d311298a4683b1c1bc9934ca36f97e63b35729116134c53a646997662ade5e5184fae46399b5b20c63a9c5391262972992f66b99a718390f41c91a0ec517e51b1c4c4799790e5fb5dfaa1))
(br 96
(k 8 16 0x10facad2a11699ec842b2a13c89094650ab220aa33d4cdb471059586b24c94690b74b4ab3251765388da1f216b852add8e2c4a31224d96e48cb734c84991e5ba2c8cd38a4b491234bd3b2ae9248c6a3e8a4d0d51277276ea249eabe3a962a89fa1bab726c8d142468e4fdac86ba4a6eadc71234fd3c8790a4cd36a87890add8e66a846399a134cd3896525376921be930af2ed1b6b9bf2f2be96a66a89fb232ad13312d2a08d798a9235e4a6392f293474ec3e9367b2ad2531d122dd2737c4856e978e71b43dbb29)
(br 148
(br 144 (k 4 7 0x17912f49ec243cb3bcae493a1e8db753d) (br 76 (k 5 8 0x5a5611ba35d44610c2650c710551a595151d0414a4438a7a629125989346dbab1) (br 72 (k 5 9 0x44b145b85b962c527cc73c8c73168227cbf31e5ab9) (k 7 19 0x166d326cd731c59b142be1edd04bed220cb429376c20ca7b2cc18b75620bda8c9b295a66b98e14afd1eda4b4b766246cb7a08dd26c052fdb487eda6c2629bab8a044110ab1e4931504b10c840906a322c43966519066e8fa40882374e2a0a946ba4cab27cf235c9b2bc8534c58b1cc224a8125a639ba851f6a2b90859790e5f8dd31cc53c92546c6398a4dbf463a156289))))
(br 92 (br 160 (k 5 9 0x28e9db4c9b17e2fc6ab71be5ba36839c54d21f251329d891c1ee63596d5263721) (br 164 (k 7 12 0x2d70743db51ac97a871b0653750a37471ceb124850fa6a4b312d68aa9a46d61909342dd273150a246b138869a6a5c56e71496627916e4bd274eee624f6a35a3611b3c95e28a5a50b5cb4a5a50b4c14e7930a5a28942c798bf40a36d074a11c4dd3cad2a5) (br 168 (k 6 14 0x97ac2fd43c51a4a0bf225ae5135abab1290ab228902651ae63a8432ada8fcb5fa4bcab878a1a3edf43e2b31) (k 8 17 0x1236854d4ad334eca5a9a9594f4de669dda5652d2794d491966a110752f323f6b2b4cb44bc9f838da59a2a2dd2fdc92f4cd8f5cd3bb4897c1e5b6133a5a69ab2a5a54d2f6e499b0e44a1ab248c91dccb0aebb536a2924697a060e2061e3586fadd238db7437d65564fd41d275b8acd0d2d91887a0573a98a9c1c6ba2a77792863d90aa6a5e92a36af8a1b7d2541ca324aa1b34a195edd3889131c29ca127e368195ed70df8db756e2074726e4b60e8fa8e81adca59469090387cbc8aceda614e4f98f0746ca32dd3629696d1ca72dcaf91b9198f5b8af93e95d2e8e48f562de3e9d88910ab196b1c5596e97a8e63490a769d5e6d2156790f455947225e65a31d42d728e1e4652852d5b881a3e9d0e461142b19792d9db4dfb31)))) (k 8 18 0x4b4fd12640a8e1a66aa89367eda4389643f4f2a10873cb7419a7938e6497a3650dbe10e6f8f6c72449b7ea2426cfd37d12535420f30f6ed6451a3625e55a8f0f928792250a5769a96d241ae66c1c511b51548d4246c6d284856e85b91e7ea8522122c537441d1b439fa39a8441cb746cfd50b5cac9f4f234c5b949565796b898a46d75f90763a7a5259aa10c733542910b4dd60e38a9a8da1e978df1c51b58b74389f4d2214376869aa4e62c1c97c6cfd0c58391b20e9b47840926d7315faa144c84ac8929c5593f4f2a4854d3b48d43495647d3145d4fd508fa7990d045258a526dab0a7a41d2724e8f16d6b8fa6299b2f43d4299))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, true), (100, false), (133, false), (127, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, true), (100, false), (133, false), (127, false), (109, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, true), (100, false), (133, false), (127, false), (109, false), (130, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, true), (100, false), (133, false), (127, false), (109, false), (130, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2.main
