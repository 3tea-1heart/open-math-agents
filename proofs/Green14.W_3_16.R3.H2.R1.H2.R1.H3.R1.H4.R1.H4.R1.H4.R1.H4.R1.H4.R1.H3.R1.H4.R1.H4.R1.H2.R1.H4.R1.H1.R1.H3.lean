import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3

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
    ClosedState 115 238 (0x800010060000000000000000000000000000, 0x4a0088780800000000000000000000000000) ∧
    ClosedState 115 238 (0x200010060000000000000000000000000000, 0x8a0008780000000000000000000000000000) ∧
    ClosedState 115 238 (0x8000810060000000000000000000000000000, 0xaa0008780000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 132
(br 74
(br 95
(br 145
(k 6 13 0x1492e525141444b1246aaa4a0a92ab45a91529f250fee25056543969afa0b6d2ca8aa5262965a49555264b8d2a2aba7e36491a48b59ca5282b749caea82a52555692364afd)
(br 157 (k 6 12 0x1ecdf4387f18d974b9619ba8f512aa8aa4a6ea9a8d0b5619b6a90bb37e8e1ed2e57cdf9bd0c50537a6a2ab29ba37d434967b2727ac5) (br 109 (k 6 11 0x438ce93c6c46b543390ecb2962a4791f4438ee9d374678d89cc6c37636959f7273f894a9a4b21c7dc9e06b70dd5367292a5711) (br 97 (br 163 (k 6 16 0x3f52e54a731b4ac16d2f4b0b8db4dd4f4fd1654d4a52f3f12918d2e4f23695c9c3190e7308f4b8ee43a2c3194ba690edf296af) (br 187 (k 4 5 0x4fcaf49cb1a7e93cacfb) (br 175 (k 5 12 0x292a09faa6a4a94a731b52c9b90e37a2c95c9caf) (br 199 (k 4 7 0x2ce9bd349fa7a95ace9bc1487) (k 7 19 0x939f632e7e958c6599273d9263b83bc6cfb4acfe6fadc8d9967da5687252888de4ad1b52cdf5bdac32c3b3ed2e9f0b74dd4349cc9a68874ae23bf2362db1650d96959f7b315727d678d8abc6f16b988ba59f6959372ded7a71a1a08c5b269a2dd2b88a522ded79b))))) (k 7 14 0x82b7cc51bea53247eb547d9964dc7dd1f3627e59d1ca3258c61cc8312cfb32f062c6bb3eeee9f15e4f9bc39845976b9a562a5f747439ecc5aeea789bd8d8b53ebf6b15e938af43a4c4896a1ec936f8a798d2e12d461971b52c8da564f8c69704ba1d970306e25a8ebe28c5194d8192e6f89fd5c6f63236a58b318d2e4adbf4fb593d57d414a4938c5819472b10395dac818874bb2eeeb7)))))
(br 111 (k 7 17 0x24afb2930548c2dcad0919e9fa56912a92960a2927ec1646c30828ea9122481528814c9212448156b74b48732252182a46b124661aec39a467dae4a11271c562275521624e98d9523441a9e9cd3451d61534c39ea43050da2452341a1d6e528831f49d235074d88362d075d84da0ab74ec9351b24266162ed924993759c5495e9715a64a1d86cb) (br 131 (k 7 16 0x364c50c4a875568cb94969a3e8a6a73254e8b949555b6851a86aad1d5f54d3b1532f8f249d067ac928257d3b648afadc93659b22ddb6b514627692cf48d5b58a5c8b76d9b251cc52dd76495aafb15f5b8bb2d5b66c9550eb393f53d4858a25cbb2a4a3152a564b7467591505baa48b1192ddaab1a2cb39506da7ea4b23) (br 87 (k 8 17 0x169555f682840922b7264fd5a8992ddba2dd113f54a2d45a894935689295afb4149754b0c619429ba4688a4a5696ad928c568338b6ad829522887e9223a94aa94b89eaaaa52a54214a6dd44633f45095ab70972b56e9d9b64caa5ba12540942b736c995ab2c2845b36d231755ba0c4156e972d596b91fa51a2228e8e32d47444fd23d8643926468b285a46a856e0eafd2353d58b1490a46a08644b9488e349173214a60a48cb72cd1ad5) (br 75 (k 8 17 0x324a52c4b53f4dd0e63d9463eb14b92b4246fd5c95ad514d5b455246fd5c8b93758a4455acb11b7e90a6a8b950d96c310552d231b8a6c1537b19052d536294ad439395049cd7d8b0f4b09b4af89126e0a43cf47d2ae3f96a908da9d2359210ec95d869252afa94872422a50e3eb25ba2731b67d9358cbb49c82a4624f3d555b16484e974fd5c96a511626494a6ee143250a889961f89eb254907eb10ba9287eb928dbca68ba4ea7a274a52d5bb431962687f21c691c4ba7e95f4eaa5862347d3f428e829cdb49d122ad28234a223892349495aa08564c85414446122a9e9c49e91a7eac4b291a792858ab7) (br 71 (k 6 11 0x619dc7d99c81a1c4155f42d926d996244919f6c3294af9f72710591cfcfe2222690a5150cd52be3ee9a94932692de875d893b54a132cb531606b7) (br 67 (k 6 13 0x6e8fa7e95a4e53a489531b26e9c8a13248d998c94de4e7f09d2e8a29c90646925649b62b49165c0c469ba0dcc31fd92bb0fb3fa06374fb5da7c8b) (br 63 (k 7 18 0x1231aa659862cd3313cdcbb18648ca35d9dc3ed7248a9e4d99c415926d91a629aa57c554411850a6f20d37414fb48c909920a25b32c9340952b56185ab0ca32a809abb0f4a95ab0cbe20cc9285235c892952b532c82a46d51279eb252230cb93554ab7) (k 8 16 0xc932cdb1866a9cc5c93b42c730e685e1d3f9baae26f3b5dcce3ba8c6a997030d5a39861fb6727f4791866bb10b649ba6d9aa214a92d4619aa64c9c59d8624c6f4aeee20db6a3cfc419663582f2d4ee498b553cbe2d46b2cc7f5720a4191a235926e9b62758a6599c7e95a0fc6f26c9f4e8c94882b0f56f18664c9d6a370ee379663d936374db32cc53390e3615a912149d23482b244e91adb0835496acb252c51362fa4e678192767c6acfc37586919dc93a7e3b9ac49d066710631a5217ebe82894b0e467b16f4fd869f099416da314b5326823162a9b129415ba5691a7ea957616a50b14dd4142e69a55ebe8285d2752257d36c929a46a524a49d82b5546b7)))))))))
(br 63
(br 95
(br 109 (k 6 12 0x4ec870a18da4a7b23631e4a8f20a94a9a1434d21d054a63612ca69cc878184ad0eb8a8631d04a19f74d4a64eb70fa2be4a5cb5421d421ec3e9225a942b754926cb) (br 145 (k 5 14 0xa7d5caf31c4a5674167e57ede5798e415be4390c6395f7b0fb4ee7ebd95e639cc61a2cbb) (k 8 19 0x1424bc0c94a8288cac8d9167da56b184a67f1b50cfb1dcb318d2b5b90e32ca0a4f2bbb89bacf1b3ed2b58c87c7b0c82a523ed4a5a5373ec20cc5aaad27da6f2926e949967ddc4b4a6e7da52629441465250e9b411298da868194150e567d997055b86fa06b7318a08b3a68c694adcde16e2dd8f4bb0cf616e28ca420caf28d3511196398ad6195e37c146331d276b1aa9ca2240c77a6891234a525ca31ed27948730dc4b5dd4f8290353c7dc9cc62832b1dc6322d27256af6185eece31a06b743d7c8882850eb94ddbe32c7b1be65a1d9219d270c659a1c936a89d2b53d32d873b)))
(br 109 (k 8 17 0x236819dc16677bb986a78cf570a32ed034ed923c91a509ba919f68719b6e8ddb4837b76aa2ec5d98665b76be176dd41862b751a3146e8fa4ea85255356a32c5d96c659bc5da0683828c37d9252733329e43d5c50aee46b70cb20d4257c836e8c355cbb919f68f08f2cd3a52952828a1415765a9726a8a0a46a1152dd2d596af08327ca18d88348d960faa11424791ac514241ae49127291a7439a7d6e64820d6e8dae49b364c9618235276ea845b996b9578628fab713d2532c93c6d6a172a15d893a2aa1a72b708f1f6bec3c6d4ac718d154a31762db26be324f24ec5b1e70e378bb2dd064689f29ab75a8a0a7f1b0deafd0d7b5ad53445ba2af6b5ed534edf6272c722d6f55e4707) (br 130 (br 99 (k 7 15 0x1631cd3348c5b1ed612463ddec5756fabc2cbb2d64a53d8593f9187b19e765dbf45c8ca454e24a4fa574bb6ec6c5c9262e53227ab76c96acb192df0b76f9768a8df858c321c9f2dd0b25c98c8ede2770b4fcfa27ccead) (k 8 19 0x1966c9925a9666191b9da47371927724661a9f5727a988b9173494c5aa5d9ba1422faecd56c9034cc5da66731545f2e49f24d964accb24238a526ec6c1530b4cd069b8b63d8dd8da5691cfcbb61adc65a1661a4657d2b374d92ec9995a5d926cb176c342d235ba1c42d0341903af9f691a3c32cb5294b3324d92ed3f9d8d93261614b1b61865d5e4642d4d46c870a19cc5f1e4878193eb7a36cb2ec90a9a9fa82a4a62d5142a49766eb642753f5c9ba5db0d6e4da5c91a76b385b1bcb520c8f5b90e4cd234ed3e2a4896184496acb2edb215a388fa989bcb5235aaaf10b5688915743a869bab444aa4b7619665197650849ab4a12eca3658b750d3748d3b294c32ed92df)) (br 144 (k 7 16 0xa0e6c974ad37169a6aca8892b4ce8253511649299b9f6c31927d8dd55450d6da6b064c92f4114f30e8292a6295bed6e9b8dd3ed3794a236b15e7d832e9a94b7569129aaa7b410c6c919261bec93cdd6e1bab725c5bbed37438b1e6cfb49d4c2b4c32e53da0820c51a6a5243adc25d8e9f6e9416493f7dc2c7da6e1f664cf6833b) (br 158 (k 8 15 0x2769f31c812dca510ea98ad2e4991bcdf85885a5687141659be639aca35b92610e5ca6e35b1d4aa10df5c9b25298a3cb0c1969921ca78a3a0d7c5dd35295b9414a53e544bb4c5411ac2455a5c93a98d344f4a45da1c796184dd8eb72e4b3282c385b74568a15b83cab4a12bd320ec7d529534ed8a5d8a554db216f24d5a6cd35392c32561bec2950e3a8b7afa1612ecb28c9bb7d434967610a3aae49d244a12ab31a68cb2dcdf1be5b9474d2764ed53a6f1682c9) (k 8 19 0x31c8da16b713b9b9966f8b74ec9f295b227d8aa1234388df30d722e69231d4246d8afb1373ed6eaf8515bc9361861cdd2b8593edd2be49986a6933a994d9db24b78c72ed07bd885a565b5eeae555653f6672306299664e0c5a9f664ced3e1938326e7dced0e49aa6354af8585d96a9b9f6c537c43b24d55b83ed419d9315c54140d3fc1a7c37caf9da1c9354c57c2c17699d05373ed8a649aab7e484fd339d8d53995e9f12c6f0af37e768724d531926a95f0b06f4dcfb629926aadf7614d50f075f29a2bebe88dac931930b1427dcef5a1f6b715f3b42f3e111c1d7cbea4a7eca415ebba521fade8288dac9316f531ab0bc8a8c5091a2b432ae4a17d92b4e5ba28288926a9a76c532c7db554775))))))
(br 129
(br 95 (k 7 17 0x9765ca54d3ec4ba6e12cbb9ccb792f631f7275b86c89765add0f5f2bf8f0314d932d4b398c6971dca3197775b832ebeb743e0c37ca32becba967371d9f29a7dddca6d8d6f6b1f6bba4c5496e52ea2afa4e19243aa48d3164aeeeb711727a092b4c53d8288d9ab914945ab2e52cf14124f5f50d394a4439074d5ba4a2dc8b2ee672bc87659aadb) (br 103 (k 7 14 0x42cdb1e42de6250a8cb12da6593d4549d5696b410ce5484491aad264a149c6da66a95790b5990b49d6a51d0b62b74548f2629665a85992c5f21d460faa96d962c90658f646ab4b32c4c9a882fb7d1b354cb54859cf5298585ecb5b6a92bf996ad2629e9f42bef6c89965aa856f05) (br 111 (k 4 6 0x82ab4a32e42854d4156ec9192cb) (k 8 19 0x14b57c569ab470c91bd4ba3a16671775199685cdc36ca3a08db28cb15a85496a5db2c252912d44d274bb56b545d9aad98284f68e2d652c510556b55f6136a32c50564adc28d8a649aa5d882b24d928eafa52c53556e771966da1615ad532cd909165a842b5492e5aafb17292b256e87050b2cad354c52d4495496abed6e8f1665d99651d8a314c98580c28752e6e06e2f90f571b4d98296acb1053e97292b243e89a36957364912d55a92b541cc9b285463ee7a58b156e9706d94a54a845494a8325cb537596173052d5256a98aaf2d64f4b1af898b1458b24d5a3828592629aab72bc5aa7acba994d1aa65976871f6b723db707))))
(br 52
(br 80 (br 195 (k 7 15 0x1ec4fdf51117e5d98a6f17e2d4bf67a041525fb3e22018a92fd0237a1d2319e8d0c549d9e9318e579965a9465d98a9917ea51bab6af2aa88da4a42204995cd474e67a82b6c4553d9c955485158889f31cb32ee9ac9) (k 8 17 0x15ac724ca928cb32d4a52424ce7a51adc28d8e91aecaaa669e93d3c946376425a8715d60acf1665194d9ea4282b2463a4e5495e2b4fd518a33c8bb2bc9f9eb14444994e5496e9394e8fa26539aa8cb265399ea0adb0dba4876535c166579525b568d11484e237d11c88a6c6d4348ca6cee6e2466daa4fd2dd96bf1469d9328289eadcb32ec4f2449ea0a22532ad2d482a94a36384f5155b93ead27a6da0aa51b6a916eb565863a6690adcb311a828fa49ab43895aaaa9a88aa45ba4e54ad59e234df11154a4e46b3cdb276a55f82a5b643b7488a729d132468a32fd5b553f5152867ea733d628dd11a6e93b4d29a36a6651ce498aaabca9a8ac4593c9)) (br 98 (k 7 15 0x8a8c9b28fd5d65219251ce64a2b4fda48bf9e9c44697e54992611555d71a4e8a5a93255d5ba49492d4eda2d494afca37eaca324bf2b67b311075485ab75554553d4c93dba9491c55a186734108d98e458ba996e91a09d2da66a959d921fa6ca4a9d1f48d2dc932b4af324569faa95f88d24cb710a4e952c92654711) (br 86 (k 8 17 0x4f94a6a93f27d6ecb37ca58f251a7a90b3cb3286c719e5d9b21324f99c932a50e4c5493c893b3c94adcc313e4696f4324e42265211e449a0491684999225daa44988124c9f2ed53319eb743993e549760f25199c7d63947294bb6c8c31e4a36abec3666227d0233cc32bd2213529104d92644998689908f2137408f254b3cbb19ecb36546b530694ae20ce3eb1cc34394b455493cc8cab9fa13e811ec8748c9329499659661fa85952cf5a8812a4cb2ccb56a9764dc2bd269193e8761848d326799c4c9f58f0513b9ea62a494d8289f8e29f35431a4cc3a186ea7c9329444abea8b3d1a2429f12e8db3c57b0dfa5dd5f51d3b23493354a59394b1ad2b3ec18a223892b2cd227da5c94af24e9b31b37d6e0f2489024e91eb74ec28c8123d9e7b48c872347e96a6ea7c2bd224fb0d52bf) (br 110 (k 8 17 0x1494945953d5b9fb3129521036afd6e5d85b9fb31175414e3414454a8114a8d2bc9098e6199e5794a8915e2fc7d5b96652b64579661fa88b0cb332cbf52a44184bf1f53a599224c53d4154ac90d942c8d5999e6587d1b6710e2d95b8a09c459a451152a6424489205fa5b932b516d144b6c68cb998517e96a5953d11b8d4ccfd2d4824f40dd7e659935727b3308748ca55f976fd3885b17e919266594a5dbf5333085b4b6999fa5acc498e85022ae71157389329ce44a6cc4679b682cccb5a08fd494596634d16567abe5f90e98cf438d0522a9) (k 8 16 0xa69fa9eaa49d264d5364b50c9274a95c521a68a332672105549229d17441552fd234a6b6417f4d4690ac9296624848297e5293a215926ccc67aa49c44ca5238a72494a32d454a34a524a9d4145491a4e9aa6c94afd988408f2a532442a72326624c722a0aa490a667a7d1868280a3a5a73317ea4ecf0a36797e7e98e8d051afe6212f252750248a0ed530c519866d88248d256a494b544532262b5265b22347d5554a89)))))
(br 184
(br 41
(br 98 (k 7 14 0x14b2fc52d2f4f49c6797e99a4f3b14b36dba7da465f897234bf2d4fb589cc5fa9e9d8994964e1c45fa467dc9498b74cb399043998e1e4612a4b15f9f6919924b0972d467ced462c4dd25c6da77233ece65f18e1464eadd077d9922dca96e89731d3b5fa1c2dccf276bf4b976c31125197e5495d3f562af) (br 110 (k 7 17 0x2949890538a42252a193a71529e4851b267a342bce25291a85a24294fd3657e8598e65a44294f2209432948d4490b24c8d48ab45194a4e8a52ed1a8596ec91226c912b50fd4155d94b1ab289a0893a16e5d9964497498976a5324e221c892882dcc58d3f533309576c58d4cca32d6822da7122579a88af494b51b6cb48aa46c9962d48d2a5b630e9699) (k 8 18 0x15d3f54d11a489aa649536d0a582a4664e1420ab12348735491324a9b68a5c2afccb20a5b58d5f54da491a8916a535053f662652da46a63552da9391aaa8bf244a3364c7ae9414df1a5b58d575557e9f4588b54799630c875f87321db63f4b5baa4218efb48c4995e4391a4e922bf35448b24e21524e9aa5aafc6496adb484fa11a6abec58a433748d132511a7da4632ad22dc8d24288b54c30e288a94f2498829c52144512196619ab31085511866a9c51154818cfb5b97e51b545f8856f8b557b0cd916acb16e52b1d22234fb1974b485321f65f8972fc7ec72ec829f65fb0c5db645fb3d62ad)))
(br 30
(br 92
(k 7 16 0x131265fb6d5d5651fb5d5543ece258a634d2cb511576eac258a622aedd5a6ba4c55dbaafa2a357aa89f24d31555511ba611c89b96b61644dd555312c706544b132ca41f4c2d093a4486e97e649c5316daeb250c94b9164296a448ea588b75688931cb51d485498b72b53a126fb2d533212ba153574ceaa2a4a5275b6594dd556422760b41)
(br 82 (k 4 6 0x7ecc549224ad149569fab1) (br 62 (k 7 12 0x1c49917f391fb291b7514844a4e230a0a888aeb6d05a0a42dd0bf2bd8a5496a6ad547e90516c6d8ea46e7c6f895333f5525acc49088d2c2d53c952448fb48532ad11230ac288845b14af2a4c9354b56d9552664325) (br 87 (k 6 11 0x1318297ead3545fb14b50bf629843ecdda58dd829b65f8dd999faa90b36e91256a643f662aa8fd41d8ab1) (br 97 (k 6 13 0x7914d2b5332d552354ad2d5fb315844cd545a89996aa998a243f52e0e241a6ebf49d1699976c509ca62794e8c24495a5a8db4c992dd16a13a88d5c6d3f4b55f8993264325) (br 47 (k 5 6 0x6b2d50536c31ccf568fb62ac45b96648d05568db548ad224c53256287) (br 37 (k 6 11 0x13e45ab4930f29d1066ea64c90835698ab116658a24314dd495fa99aa41e55a448fb36d214c8639b267ab4c52256273) (br 32 (k 5 7 0x1b66aa64892d46290ab11326a84d314855899216d333f55287) (k 8 19 0x8d0f2ad2243edb690a644cad416ec72ecdf33d5a524ad448fd41d8ab11626a95213ab74450732c5fbf58a328991964a2c49d2a5121f65fa0a711332117f110853889a41926b15685b93a4f95a99324a96ea1c44932224995686c99ead224c558899374ad1956a0503891e41ab46531562448b14c89d2c420d6244ab47ea66a909d2148b37c9f2b4a96ea650e0f04e9e449264a95689b90538cc55558864449322656a1fac5292ad588839fac5224649525fc94cb29265a4aad13264952dd4388c494992a4e23f58a264c92a4b56e8d512490a646c97662ac4a9568b4569325a87da6ead1fa83b1562265121e49d1ba99224628fd6e912a91fa4eac4264e2988dd2fe2258ab50e37)))))))))
(br 8 (br 98 (k 7 17 0x16a5d6959522258df44e5b65fa42dd2b42e4611e5892a499445416e82c4992e85bad5f55b55162909955f6ab6d0cb376ab7519227271505494c5116e9314e5114ed9424c992dd46909620f25aac64622c5b1f4af2ed7efd1f6a5aea17663b74c93edb62b4fd5f8ad134fd58d74a08f2519b67d93b5f99315) (br 110 (k 8 19 0x911734d5f575575057046da4282db5790ad32d3e4994a4c84fcdcc7619b629402242c74dd0707882a7d2336c3a1d49336c4893ac92645636cc90e2a4a94722fd214154b14adb23d0c5c8c23c922568915a8ea498792e491528b52b59e28d32fd16a658a336d72648ad3259e28c90992b96fc2c1f4a52757214ab9308388822ed2c529065ab6c599066ca8d32174ad2d438a945296a395b4f264adc324991949d1fa99a94e2274b5288821f4a530939a8922a9) (k 8 17 0x2a6da65d95555745fbf4354c62c4b52cc9d859527e8c92a4993ec94b6aca6a8fa548ca2a4f22a4791fab18290552a82535920bea9a9d3f45f9b73a2fd3726ac4d53264a7116a0ca82a74b55484eaa4990ea36ac4b592854c96aa890afa469d2d4fd928928cab696a6ca744ed34494654e975134916d504292d4da3a94d5549a52969504aaaa24ca4292db4fa294755344dae8244c9ceada3eadd2515edf16a994e863ac4bf13a52c14b57eae421ece5a69658a420f26cd2cb1919311527ed55692aad1d04b95f890b1c52b7cd536492afdf62f21489a5c997551524d94d6594d9bcc422662a6aa28aa836d252d0afe4eada8a91361828b724c9f2656aad))) (br 95 (k 8 19 0x1e488a7258a436d2ba82aca13a469c465224a09f4578a4578eeda614a0db465daa6e2b48965cc4134cb56913550aa9fa82a447e94a792c55a2c4b53294349c8d44d2451d2333d625b93a6a99254927253915d521489111938336d213e87ea5c8b37d276195f25143364a5324e2222a5468a52d4d97e98d3f4b554843a5c6737d6edd08b18cc737cbba18df939055f5695555f48dfa18c8736ca55489719d2737d6eb918e3f48f4396e6195ec5) (br 88 (k 6 14 0x5d51e41b1cc333c6399e829929b8329b67db0c639bf3733cc992a927112363a0a5a9761b45d57586890fb639be919b6648b7829fab92da26569ae8b57eb1448d216398a6196f24df62dec78299ead) (br 130 (k 6 11 0x54ada6491331292655547d11248865adcb32ed5264b748a9124a49d45461a24e2104b53f55215ecf2929bb7cdd1314a55ed531d22ad176638fd4fcbb31d2e36d5e12e7d2a4ad2744ea956eb9) (k 8 17 0x2d5233ed490b5679be5996e6c9865db746eb2446caf2edba55d337d8c52e59255e461446523498a72dd4dc62bec6e98ac9a5923112dd324455b237d1babad2998dd5a48d7ed9f5a454fd262a49ba7ed2f2246c7349cdf2bc294a96e91a919f6315934bc1a1c4e5ba5245295262b769618b4b7d96b75133aaa2a7e856b754115a7db0cb5364bb15ad532425cbb5ba0ec5a59e499a525b696b4862a7c631ec7521c932345ab3c27572b76e965a09615a46ed556d9b857add0b4ecc3314d97d87d13ac53743a93ab964c846395e6c972535255a892a645295259c1c5c952b7355f649422d526191a5298e71314b96485bc6c67a2c5c96a52b1c4796ebb1725b91a54abdbadb)))))))
(br 41
(br 195
(br 67 (k 7 14 0x2bc3f55ec335428d5a48cdb578af61b2c51b242a5462c6a3278e63390b46c67ab91b32d0b18d6755d2e93a6657b3c6a885a94c365992df061d053948c4ccde1648cdb6291b32c65c8dfac712e46d635ec5b12e7b292fba385b1ecfb32d8646c672bcc73edb61531b25d9e1531b16c972bcd512e2d9ec92952df32e76bf) (br 103 (k 7 14 0x42d4f36c51a36999bf3b17e6dc9c28cdb2c56a222a3484db6e8db32e0a2369728d6349d7e7319685a9e4f6769386d996b52426db7447c1451a4ebf399042fce64b12e4ed466da7a2d60a162b5374bf414e6551baa0a6e31e0a6497c314893752e39a4e6f98ec31b64dd4145676af) (k 8 16 0x236912348da0c9319cbb28c658be1871b4dce6ab8890ee7d17e429969118a6597c2bace314bf3be2c73518a399d769f0e62f94755e9e4998693a468f14a398aeaf8c61924e966dd31586314a53543d94f4edf6bf0bf316bac8b2cbb18a44b0d3e972226591b16cbb5ac9eb0cdb48e86146ad2d4932ccc38585f53d2330dfa2164f9b67362b1c31d276d926354cb13ebb9da470718e12749afccb2ee7611256cec6e99347618c3858b191b7c2d48ab1676a393b5ac4ba6ecb2ec82cacfb618589f6bf30cc74988d2a46ac9db632c41d8a6c98eb136e46af)))
(br 228
(br 206 (k 8 16 0x644c94dd23414829fab332c30d6290a46235f65955d535154860a890fd98d545f9b690a0a7d04fe6288e0d7e2fd233ed622d54648cb53eeea217553ee42262c0d254d555154852982ab4888649c48f19e89588b11c5116b47d5f871445b62a4b5baa43252469491b4e53f12398a2248aff0624e9fcc5c16c52968581d6891a76bfba939535294c48124491aaa99c45b61be7ea7f314a60a535795556d90b74a895a98a0b3d2469493b4a562c092388a42c5) (br 155 (k 6 15 0x1634fc6796a5b922579be6c8ad61992b116349cc38da8691a76bf067a84b154692554c3354ada0a5298c149c939535854a55abc8b12fca1a496b5353b98d9c51eaaa0adb212667da4e9da173d) (k 8 17 0x14d4ad6542d291076d8919e91b4a53d27b3b50d7f5f09dafebeb516d53515273254f6bec908349562494836d90b4a547908afe0d995b49120edb4f494a8f216ea2a494c51f4c3295922534358cb3ced7f5505db74de15edb4f4a3af8f254d334ed0b418db484ad314d5469214f52e28d214f5925b46395edb1e4a35a94724f3b24f435fd049e931554992b4a131498aaa628eca6936da18b6d645791069dd56fe21646a253d284c5a486fcf5832772120edb6e8c8b062350e57ac461322712453d4864afb1766f9852b5795b5491bf314b899a7f4d37d1b3f50b6394917e6797664b746f9aa6c98e649c68f052722be8ea9ade4b9434967e276bf415be31e6723)))
(br 217 (br 155 (k 7 16 0x21caf4ec9399e578ad5b9be6c8ad61992b11962c6cf49cc38da8691a76bf0a8a82a6db5791beb1e155a0f24697e5aab6c217e58ab6aa575155e5553e9492aab6d0467ce45fd35425756b5353b98d9cb095a57456db5ba2c46599ea114248aa2dd19e89a48c0aa2c8d5450d85492262a376522a6cb55d615356b3ed3b98c143eea694a82a3a772115365ad699a4e49e767da173d) (br 145 (k 6 11 0x4e457d1d532869ddbc43a1665896a794151d5f571433f58e92cfc42eae9fa5c32d3b5f91582b7c578b14158f33) (br 125 (k 7 14 0x4f483b141c662aa8d931d5a37d1b5093946d8a30caf148a1236c51ddb48395aa69aa6fa0c364bb30c4d675855e55a5b6aa1626dce51b62dfc5292742c8d44a7a5098b4916e2ee0e20edb4f6726fa36dd2a6a6a169da4e5d46fe0c9fcf68f25) (br 130 (k 7 15 0x13f2ecaf37c2fd2e9f8ce99946579bf572666f84555f958c64fa5d3328cdfabadc4cc5b57cbf5be9c5d9be4ad8f5ad534ed2e37cbbcd97eafd9cafaa694a8299a364c51b4a5fa4a616c727a44a624f495cc6dabf8d533cc7a48bf36485b1cc92edbb47) (k 8 15 0x73294af1fa4969ab129a85a52a3c84a6b6c5d9314a53f8d96769d4749e7657e861769ea635f4a511c8afc85a525fdf49e91aa6ada5364a27a8332d6d496be33caeb1ab6a7b5fc894dbeb2483a4ea393d484db18e93e95061cd3b2fb3d13d1cd434a6ab214b94750d3b5f894b6c4cd434a6aa9dc84becf73654d2951cb5a8ecaa539b0aa99f5351e7a949474a642972ff222668d94649cc35d95edb252a8a92a1a76bf1534eea25092798cf6bedd28e1865db74de3c86397643946dd1e6be27a519b661d4d334ed0b418db484c53551a18a992049327ca51272ee7a90b752e4cca336d2129b3d6485b98e57b6c5698a535bb215a84850e49e9a94c6c5248393ced7f41))))) (k 8 19 0x17e91a444b17cba9b69e9fac321c575694a72288a423ec5fe44c94dc5291a64c8d0598ac21226a9b331a487dcc67a4452124682cc498cf5662a596711558892290892a6e41a7665afc91b6d05486622fcfb1be9db24d99e9f4186b136d215a86fcc60a31cc32edf6354c39193b3ec58a433748e4a8919e9489d9f691cc428e638114a4cc47061226c952bfba94d15329524812767da47312446b5914ec45b60cb2ed524694a64cc4918295116a44d34d9554c94a642dd2169d8128fa6ad7d295353b12290c2c5b662a950e0a2ecd94694715293c6c93ced435f9214156a51c42d47639b26f9ab372db7f7d8c72fd7529aba929aaadb21252a4c15ba30c6f98e9fafc61ac48ac1646ad15fa1ac69d89dac494a7671545217d87eac5614856a28e9da1cc36485fc45216e8db2fc6393b57a66b144646c5))))
(br 195
(br 8
(br 30 (k 8 19 0xbb364d52646aa0e6fae4c924636edaa885d9beb91cc5c95ac3388b91044b17c36a940231cb52ecdf078c351d3b48cdb0e87d0fa6312c5f1cc638aec3158812d4b12b4892947224c4b17ca51cc8e31cbb18e90a5cb52ad0c9087d997571b5214b9b22c4bf5a8b5998ad1045692c5517c7d196b9638c35d8872fcb157b144791b25c4ba3d9e3548f578db57cbb25e0e6fc9c24cc31dcb363816cce8d996c72754b4384153256b1cc930c4fb2d2e12ead32d9e9391120acb579aa2c49d2bdbf0b0c32fccf4b93748cbf638b15a85cc14a120a5a942b12fd5e414b12fd76fd17e3eccb58d2e1974b27a7e338391942c55e5fa0e2c5be8dd5cb626305284bf18a52ac5fa20aaf33d079996aa9) (k 8 18 0x9320a9d8c6af90e9719cbb1662593665841876cb087444e26a8ba4cb0c8d9f685acd2e998b93987721c975da7c36e9685a76374c920aa90b6b58d8870ee5b24e43a0c6326d2e2b4a92c465ad50539b3c5d94b1cd2e264ee444b1264b92ecd936cd52fcce2e4d531485bf6ae1f6c336d1e1b66711cbf2425fa5c9998a85a1d96af08f26c736791b4f97657c1c8899636e8636d214d8db484bf2c58a32c1592ead8584bade30977052c44b8c3212fdfac724e5d936548bf32cc7498cb2a6d6172bf0cb569130508f7e90e93b74c96185695265a37051275696654b7454a84c9678a132d252e4dd3ecc9859052c646df))
(br 19 (br 103 (k 7 14 0x43ab4792ccdb2a430d2123656ac52f3710b23ccb46d0e284c52a4f22b4a1314af908af31db6dd057bf4a0c2d279085b2850b58899174af32db6b51aa10f4763d0b6f90bb58a93f4d54cd364ccc747937524dd8d9b6284b565c14635574cd52639665ab2416e3646d2ebf) (br 131 (k 4 9 0xc93eca19d9273d2c5210b12d58e5da4edb) (br 111 (k 6 14 0xc917e6585fa952532ca9499aa648c937cec1ec935f9725d8bb6a99664877bba1ca189bab4892e57e196ad2ae90a260a1725dbf56d1274349dba26ca964b0c649aa6595f0b3066493182a9723) (k 8 15 0xfb1729f9867332c3f68eb38d93f50ebb2aab29fa948fbc18a13eeea16b1b4951132db6272b7b75370ceab91e92becc99e85d91efd15b1b16acb828c3222659cc7d9b76f90b1d271fa9ca4a2ea2211d325699630c5e4786c9ec5714a548ae908f6cb196931cc4c856498e6c30c98d9f68595ab1aaeb30c37e91abb4fa5c2862255dfa0ad5a415235fdaa24685962c72ecdb1725db54c5338931f6c3136549866ab6d1e1870542c859873d484549ba5ab6d96af0fb58cf652cc63ed4b0f6a5d1c0dd0ebb4faeeb588731caf4989f24c1ed4388a9452ab428f4993a86d5152cb9d8af1768f10e7b354cb6d87e9531b0d523ccb4bcfc3f4a93152e4f18d2d4d93f63647c9c65abd86bf)))) (br 84 (k 7 13 0xbf1f665b863d92bb1a5c42c65a5e964f2f627b033f17e670d532d5e67a0e42d436f8cf41e36314cb33c67afd07bd96c4c5ba4694233d7e919235889fcc4b182bf45d8cb30d5e46c9f30caf67a0f330c32957e82962b5) (br 70 (k 7 17 0xb32c42d906ad17e59a84448b5928b52c58a26467ac481568c72ecbf509cc39a6e929663b8b2388714957f5688c568b25095541d25628b4629925884d16c85569425a904599aa648c737d7e283495b5255d92c6c8b1568b210a735095431ccf5696a5f19e499aa2260a5f9b6af1b26d9aa4c8d53656a649427d105a495a3e942a5) (br 133 (k 6 14 0x6491b6199667a5c5b19e659cc19667962971cd3f3f087318b621ce62c4b53d8ee618632b47332c7b4b8b9294b1498871cc9759b1d2713a6494231d722e562df0a5445427da465896a284fb6da0aaf) (k 8 19 0xcf365635a44aef66cabc4ad2e9ca2b57242df20b331b299aecc912e30d8e839be48cdb30eda13eb91f6a227c6f24d2336c7d1726e95ac3388ad12e6fae450a940230c90b1cbf37c1e31c4fa5cbf41c61b7c3a1b74f62d3b58c4b17c63996730ae63b0c562249337c48d722f9863ea5ca51c89f0dbafa46c72470737c8e24c8f13d63a5c1f4c6bf41c63b7cab430bf41d2e2b4b5236a5a1d3f2e4ce4844b96a6cc6c4bcfce641e6624d2336c6d90456ae69292c33d5a5a9ba5517c7d196b9638872fcc35d86591e872fcb157b148db26a18a13391e19c8f46c9767a0e24ccf23d075788724ccf485bf2715e17657a7e8e2c6c5a7cf6b58c73552627aa58f290b746a94a58c14b59d9214154b2d46c96a57afd862fcd52c4b52bd9e54498a72b152c949e50549646fd))))))
(br 158 (k 6 10 0x1434ed251527e98b550a8c2d212c693ced2f371be65a4a9bb244e54d37e6e98b22a4a4afb10b50d5a2e4a550cdf3f44c902adb08b137f223f66305) (k 8 19 0x374a6d44a693b4adba4693391c44b9ac69d9497d91b61324a48fd30aea24b4d555514553940892a07624a515524e2d095f33d29c893b5351529a9dd26c224a8d26e67c9c5aaa494bf6623f48d364d5314c911a5b9faa52a622bf2da8aa9a4a555545154e502544c2354e2d096545529c89155348d554b5326c216a99aa48d20f279882ccaf4eb748d2fcc92a622db2aa988af2957da4972b496d2755d53462a366e0fd17672ae91a94a92c5272bc9552969294ab48397e7eae446cc646524c52b529153317d9315a992b12c25855a58aaa162ada49baa68d537c4fedaaabf48d989618ac142e4dd4c60a1fb61546fa2fb474449bca6aa9293f4ed33234b499282ac3431bb514c527a685469b3f49d2b4c5114deda4143167e94a67554c6cb21)))))))))
(br 147
(br 103
(br 72 (k 8 17 0x85a0e45aba61cb5411c45f992a0c451512e20c954dcc31f57e12abcc2d073f5215aab42fc95a4830917499686092b4988a42a110b96a6e3046916a95a591b4ed7eba8b6aaf414de4325143a0a76284c9859fa81a0f3d12d266c3d04a5a82d9b3b53838c92853730e6dd062223741496073118785a0e2c4bf484db0c35695e4b93264942698884191e34c4507d99114953122296afd21ce850c44fd4853d4a8a8cb5414c485a7b2581b745b89bade869d94355c98a56a1d1d294edbe36271624c167c4c9834b5d4951824cb6e364ec9dcf52d838a5d4d5f243474edfa274dd0dda5aa2a4a8e99a875d3f62319) (br 97 (k 6 12 0x37459a7ebf15357d291bb47a58df959439d8bf8dc64286ad25caf2f4b16e8af2a4958c823d175746d434852b4ed7f1117f150bd6e8589bc814d56b0b) (br 77 (k 6 11 0x5055d18f2d0fa989411b533484d2c393d52d214cd8296a841e58e6d9624a9159994324e42c906d2966da7ac74868225ac1324a96f81ad8f4b4f4db3f6ba4dd3b5266719) (br 62 (k 7 12 0x20e8aa234b1433d222db0aecdd2d8597b55d3395a7628498b252d2327eb0edd26737496960dc6d3f5334a82756e579925b1b4c74cdb607b9bc2d1520f19284c99e89722c929ba419165b11649182459b492bf57e87) (br 57 (k 6 10 0x37c4e9626d26e2cd164ca326fbf446507a5a169dc844ba5a8c926c74cc8c90b4ec8b232db5a93b36d036e92eaf) (br 52 (k 6 11 0xc716a999fa9512b6716a50a628c9bb211433d222ab916db25a23a726086d3f4de304fd45919284889fadd1bb4f4c888b748d1fb2d325196f8cbb0247d5d9f4849dbf64a3266687) (br 152 (k 6 10 0x52d2b36c52d4188a0e504df26f338c9573f53381a1c6f9fa99a424658e5792c578a925caf2d6322bd332d606551665692636d5e5f) (k 8 17 0x1169516ea3a22b136c47a42369fa60a064846d4a8478ca1c4649a5e91940d42371be3f4c7a78c79c88e285195792c8c85ba0e6f11c9716a8c99f3636e5a6a9521fa908a141d164cd3c368bf35642ab98f4118123d53ab9fa9098f2515e4598edf12d37499a792155cc7a086b51d1b2b5be374c992ef44952ea09be458c722cdf5091e3553255cfd54ea46ea326494146525969256a97f9543a66412321fa99aa482116338d6419055e5f099a569646642494c5589b65053726f612c2ad5e42a57e969932530e3f6063f52add14254c650e9e9191066eabcbe4b4b0a4ac0e1c43a7b03305192329e97f52494991428b37cc131c37d4fab85b24aa46e907455034649a284d52b4c642d034667e7eabeda55))))))))
(br 95
(br 129 (k 7 15 0x48e4d57a695719e720c1d5caba9aa999d5a872be4aa182eac8d7cabe0d0e1fd05290ad2850f4d8d84e94a60a1cb52e4910ce732ec5de827da329311957f26af6ab6c8f0872e4c616d26628afd05291222aefb1f4abc950e4953f39e0d436d9191412d5256d941534e659d7c6d9573e96a7de0c938d941534b5958bdd05252d6a6b7) (br 136 (k 8 19 0x37e964996e54db637e5651c9336e364947b37e776d12b6daee9de54928df1be76225192b5265b88b6da44a9abe504a5c95b64954ba3cc4276b12f4d54381bd0e45ab4a12c5b6464ad498df4956e55092a429db250e4986f37d255b8459534ee4a876d9a4a0a4a4668ebbae621e96498a5d054f494a0cadb6a191b50cdf9d9cc499b618a3d9175357d4715a3d8ce3fa3695b6c8d9bf3b439f43e96e51d776f95d4d4df9d9494654749a944982f64b471be96af86754d2b6d8df6ee76af0d9a0a3210e4ad6f832a63598395e9cc1e6caea4b47a58b715f534ac45d0db60b7a69574397b8351e3659d53237415cd4b46676c3) (br 138 (k 7 16 0x26afb1414b56e49696959165dd4c5c522b094b5cd433ee82bba6a52ea6c31aa56859acf1b54c39d2c61cacfb5bd7cabac2928abac2aea96878da865bd672aeb3a7ea59255be0cfb4ad43a692bbb85d94b1b18d8dd34fb4aebe504c31832528292b54c0aca9f94ab7a994130d2b3ee6adb29a60a4a29aaed04a0c94c38d85ca3692d0537465be4dcdb466873b) (k 8 18 0x1a70272cc6625b06494df32526628a4aea3698a873d94b58c7b3796360d874726aaba723ba5618a339dd2b2ce8eb716695af6a5b062cd2b59d862d57b5bd7c504a0d7c3234937579aeadb474ee362be1bb5da3c6d1e576862ba6256160edb475dd3b6f85794a9d5f4bd6a95725255d75afd758255cb737d634ec6ed0e7a0bd30e365b98230cb56aa87472929badeb3a86db1826ad7d5396c64256a1d1dbe28f4b618b715f5bca461a7f3526a9326a495ad96a966e95d8cd1e36fd))))
(br 91
(br 140 (k 8 19 0x6343b5cd212ce9ea43772ba9e9ba5853750e52db2ba7d88db1d3329757a0d7c2835f546966dc4411163922abd055d5453d2daae9ba79a58914a9436da434707ee55862f666aed4ca98af30cafaa6a397a872be594fda3906961a4a59f49b244f25955d234dd4b5b6908c4be91a6e9779e9675deba66cc6a7f836d8d3d2c4f4fda5dc52136caeac6b0e0e8e51d7a36c6eaba9ed06be574fb37d771aaa1b6e5217a8accd414b4325729b9336dd76a65d0c3267414446b51e961faa1a8299d2c7b2ed479e99f52d034ad336da42730992f52da986ed4d8f94abe3768e4b52a3748d4b5b651e42b5) (br 90 (k 7 17 0x9ca5a94a549298a18655186411cc6926c92a469a13634d347d1f858ce5212bc914c861a54348fac5376525e94b0b0dd5892a90bf44a9822ed3228495265223e8b1254995794a484bb1fd7b070ad2ed31315b63252b03) (br 110 (k 7 13 0x36d214f5071b6a989ea966dd04a148616285416ccdb8d8afa96871e472586db29b2129622692a68399b859f63ed0b444a96d888b6cf210f113f50b20c973ed3790852c2cfd4c67a7f14d36e22a8a6213b0b90e74b284845a3bb0eda534fd29aaf91abddb4aa314c334896d3cfd5972a3e9115794a95) (br 125 (br 138 (k 5 7 0xbdddd651aa92a9ab2b6cabac292a364f54b36e9b5f2bebba42535b735) (br 141 (k 4 6 0x494ab8c9488c15d58eb12bebbd9ca3abf4b) (br 129 (k 5 10 0x50a8e4898b3d12a3cb04b10a51f55a5c936489336098adb2cec9) (k 7 19 0x4d4bdd7cbdb6c9712d545415c421caf246f6c9b6cb152ca5c870236d4b487862e52d0916daeaa5a4381a69325e810491b88d23fa1c4d922992f4f21dcd521cbd324b7a96c74785095a7f674b9254992f54a534d537c9bce6530b)))) (k 8 18 0x4955d30ca0987672ce951415ee16b1a2b3d4841c59b5fd492e5b64aa4253e7a2cf0b5dc6dc6d034cd53419214f4954b8a6a86b19cc314e4a1ac6a9d753337e6e27b41b9881aa6959768dd044e53d81a22db254b1afa8442d86aea4a42c1e5532e5211ae2a98a2341255434b1be2f4c13ea4a4a898b2a4c6ba92b547d0fac713952458ae52585a2ac34b93d4e47d6557922b4f14d2f6168ab7d432d2be314b9a5a7a4de4228450a4a60d2c92a729518a2ee4b21182b1888955dd472c63618e5dd2d7358ca58ff535de0e4cc92ac6062f616c9)))))
(br 111 (k 7 14 0x12d1665d9192b47db1c2a59263a6caf4388cb1d273b0265495d95e872544392b831ed218c87dac422292b1c9143d2e374714b59d214f42be969ed1d772ca9e9933b27b298c858b74bba771988a2ac31f6b9a424b4dd324939e88724d6217243b045317371a58588a21d8fadd0b15acb4b88ea9db25862d53d284fb2f4b93555f0b) (br 131 (k 7 13 0x13c8f0fd8e57d2c3ed194387da1d5e3d8875d8a5a4cb163cec2ed0e63d7c4894a2e431926914b90e17a4c9273d088d2d4a6b1332127a5697252ac58e3ecb54b55f0b0b91bcc13f9163ec54cde96a327d9fc4edf6675992522c995d8a52445a99296a324b56f1f5f69b2be4d9f67b15f3ed162b9fc2b4b94b536830d38fc57a590693296bda869daed8edb) (br 99 (k 8 19 0x1295348ca234728e8c98c3f63224e235357c498f33b22249511325824b511326e30b2e64dd5d5cca6d052d3ee16c790bafaa69994d4e4fd46e7622b1b42cfd49450992c14442db1b4b68eafaa67ea229dc66961ba7de14c2d2c4ee32932336fbaa1c13a5797a48a96dd3258649892a72b517afb324dd859fa8a9473f63321050992bfaeaa6b047d9933915a9695e5c9265e9926ec96167e89328eafbf53b50e333d171968a399249dc6167e8711f6ad3158288ac45c453062a2c7f24c87abaeac15846ea5aaf8af9ba96a9c942b5f69296a969925ee6f390be2b90e358ee3d8fe49c6e161825794afb3262a132629423f95edd326221765a9431b1834344632db) (k 7 15 0x374a104ad866dab4d55a9430b15a4c98252becfd0fb619b650c5460a225f6bea3c6422a8ca22db24d825d98a4643f5936ea3311618c30fb61a4cdbab94c818d5316162c4d59d92611946b0456a4a3e9128cad4dd2edb6670dd44586296b527b2d3ee163ed268f)))))))
(br 152
(br 136
(k 8 19 0x55d5f157a7a8f232bb194dc8ca6f630bf48aaa6484bd19376baa69b66116e4b95d4d58330a9682152cf26e9f31ca54595512f48d04b29b74f3e8b74d5196f8abcdd19045e0eae9ba9e9dafc8cb6c9bac5862c5371b2d66fa9e16f8d29f5731c8c98e5bb0c9bae8c326d71a68528fb5d17e658b352b7cba922aad3c9d97a294b16e84bdaca3b3d7e635790e49d31632c3232a4a6e9b7ed2c284dd57891abc7dae87d5cd4b3269e14afd1fcb76f8abacac529691992a91b67f6c4c70dda594b91bf586147672c4db4dd4b48d37394948c86ed94af9ba8cd76ce37561524374cb3e8cb549ab5d2bf4d4969626ea1374c9465b61fb876756333)
(br 129
(br 103 (k 8 16 0x37a4a65add071166f9554154117e6dc646f7716a41a4a4586ec94976324a4b92f51dfa506f6a8d3c22ea25ba3251af632c8b1ad6a106458976b66d7b32dfa54cb7999b6af11254864c1ca0d1c770df568e292add225f0eea392e5b9b64b438a4a46db483a3646dec6ea0a96bf456d4519489a41ad6a459fa54a660835aa8299a4a6fab4891c4dd28319489cc5193d4bc8b7ea666d8cea7a829c4851055a93afd0e250596ad2da7ec95227d26620a8cb7d411b73316d3f6963d9972522d2287) (k 8 18 0x324cb37caf1926288759d7e930649b2659665da1e8e7b196499662941f68da95be659b25e9928710e6498a935f91e17665a1e0e26ebf2ecc532d5f2f1639ba0e2fccb364fd438a9544fd4895e2ed4153cfba38671cd0729e39d1ca3a9451d96afb5a7c4d57b0fb57a094b9989b2bc914bd6a9289b464a11f4298fa8709d7da8299a4ab96492558c8709121e829296acb5f8a125eb928e9b0912e4965ac5b398fb4388758ea654d63bbafcaf6f85f993250bd92a9b414cc1f5925aa8e9b142a56c899a8e9b2e58ab709f2e47f2d59626d8a5d91e14d4a522439365cb2cc52ed6e1237716e19e7ebba6e73052cc69d5b99648a1c32cada09f65aa9443d3d7e1836de8e43acea794d495394be6ecd844ab4b53797ecb2ed5edb))
(br 130
(br 153 (k 8 15 0x52936df1193dabe43b1c2929bb54a521ccb2c4c791abc55ebe326ee41ecaa0a9a172a4c1cfd3754d9da7c6589fd5d6721d376f8cb4f98ec329aab9675ad574ddaadb06f30f1e1ab3741c4d996df1ba65d2ed637ccb649b6cf0cb3987930952375be5d8dd32c6d996730c3398ac659b67daa41aed665a567da1461aecdf3f97753d6529f5f2bf4dce8cb0c27d9be71164651f4528fa61b74398fb54ae457cfbb78cb19cfb549766fecc2e6de549be5de744e5455f55565506321f4712d691a84b11b6911b66fa94a6b7) (br 126 (k 8 16 0x65a7e6e99e5faae971965e99eaf1969d936c72ae57d2fa583db1ed65f89f6e8bd67a2c2bd8e355725d97a31d7e2fcb72e4af6584babd9eb516b16f2babac64ee7e25d3f16c732de965d85296f4b1ed6b26d3b16b3890a2ed3b48cf65bae45cac58ec32a662d36126c7aeea533cc3659760d2b8d4cb7bd97b2eee62ee5e136cf30d2f13626d9e0de9fa5cc761a5f53b58bd354c358d3f9d96b5cd871769ad5cabdec55d2fa8a8eb8aaaa7dd44bd37a8aaaa9a9f6f28ea7cb646166c732c4e8832cccb54962c32da65a6c5896a5b97a2ddaa4f53794a4696df) (k 8 16 0x4dd3b1875551c63a6b4f61c356c65ddeca9b7c2eef6b694f83953c4861abcbb6a84dd63a9a8f6d2ddbe2dc95d7e9b2d04ed353751d6e8c8b0a75a19a9411aa83a9a625bea9196a0a9a6aa345d9466f95f505233f93dce92358ee2b796d5c5696a5e9ba588a68e36d4dca695add488cb354b7618df4d96b54c26c7fb5b7c6fadc6f9364392257b54b1aa6afb0f8928eafc1c37d0665a6f4d96d442b6aa6e8df15ab09732f4eeda234b926cb7a69576254d0c733d898390a6a85bdadbe6257b57c6ab3e8daba9b7130e63a0e6f8b7aba9a530a9569aaa8a9a3d15a6a9beaba9a6996d2c30cb5b597695a8ea085bcb521465512a2b6dd4a9e242eed6c3a9ea09f7571729ed85aa2a4af26c2bc9b49ac2a4cec526764dea64dec2abb0c4daa651d8954d61a5b3c29addbe2ec49b1c2d58e9f2dc5b976db37e0f3f)))
(br 131
(br 92 (k 6 12 0xdf314c92663555f4b5fa8da1c648649a43d25b1943d2c7dabea3aa65ba8c4668f212ae5c43d25b19638ee3791b5453f484fe46cbb4386f495233ed6edb0c5b892324d3bc3ac4355fb2f) (br 87 (k 6 13 0xa13ec1fa83919f6bd2d4a690e4d9234657a5996a5db54df2762c646498634bd235bb1c50a32c513d21d2f918d52a63248e5a5ab2c99ad6a5a32a09475065acf) (br 82 (k 6 12 0x1331bcdf61436d765b8df5ea0c648c91bd4137ce22f4c98c8df4489db1cbd56db4649b66a8bd3f52d449353f54256d244b98e22d3e18cbd5b8973582de46a09937167519439466da5ecb) (br 67 (k 6 13 0x2364b8dec937cdb23264b3cd51aa4f92e6496ecb123b6996a48a31527da2cbb25cdf34899a36fb57d2d50523d98549f68b2ecdf138c957d2d48f3a57cfb4b52336cfe2f4c532e329b) (br 62 (k 7 13 0x35451952830d55e8ea679c49e8f26da4251a5ecb25f250dfa58f26da4216e678fe7936d2128d9615ac733ca92f4c9192cb388679e4a336d21418505966917a7116a5197a54a0d9d61c6d9ff6a1534e55f48d4134d2e4a9b) (br 57 (k 5 9 0x3152128ccb18edb29a8c8c6b72c4cf16e2c58e2dcdf6a8b54659e91) (k 8 18 0x11b0a5d355f2f5475b93e25b7167a5f6328e7eaf6afaa297d3c8caa2999197ecec33cf258a4216a92916c716e9daecdf14148cc925ce22a4ad194894188931596a4846e25b4cb2429e9b6271644b523b892365a92adce8a3484db3f8fb22cdf2d4c51b6519becb17a5a9136d8ca6c27d1a3f9fa5b8b72848332e32324cb196ad31431df65d9166f89c32d4956e747f10662997194d92c0dba7ecd634eca636cfe2f4b52a6323f65e484909b67f1962f6db194d95418f251dcca658a91fd122f49d25c892a4e225d5a4843248d25ce2268bb2f5122dab525cc94958a56dc457d2d48ee22c95b9d0df65b6a2f4e2486db191fd365f13f3f47ea334b358cf27c93142b75194790a5e3c9b6089b6a9233e4a8c8a10a45f9e9ac9e9e454d355b93ea399f2119e33d6ea336d3669)))))))
(br 126 (k 8 15 0x4bc9792f1863796f4d4d4a5afafc17e5bae6aa4d94b730a698ec3b596e53571af94231ccf9d8a52d65f4b18630e9abba6a0feb8adebe31e5e9d8bbaae97a459edd19e52cb549676294dd14ab597cdc375862debe67cb415ea563922509526299e48d534bccf1365792e6e94a67dad162e4af14a9795e5cb1c5c95e48afc57a4251b2c2fc9f529225796edd172c523657b3d6a1ec810bda3902871515754b5ec8c196915e93693091d2d2b5c95e4dadca5b3dbe48d3b999472dc9db1c54d3b419964a722c1aea6ea1c296962534baea5aaa8529534bba9e452922548a9a465d4ed2e294c53ccf4b6aea31ea6a3c84a58dd2e68eaf897152afa9a3612f4b91afd8719) (k 8 18 0x1355dcba986a597f5f030f2f4db5b12bdaee94abe2fcafd2d21348bbad6afd3541d9834d3529ce89490eafafca6c84feb726a252d53256e325356f8b95fcbc5753d9f8bb4ac4f586a0b2c9ac86ae4850aba8fbc49575d6962ba5e98690b2ec22babaca5550a5dad559ed1d354eca3aaa9ac85be554bd4f42e4df9e91a5ec85aa2db55978d88b2adccf576a691d5c595969dd84b0a7691b7c17265dd5579e91a4ea6ed5998ba92f4cd37ae8db5d6be26f5db08bad74aed7eda6ad0436c6d99e61afeba18667cd56dabcfc5c5a76dad6af8c3a6f6397d2d3b06eac2aedd4d5a0a77652ba5e96121575242bd5c8b2b55752f6db558d86787533ed6afe7451d96afa14998c34cd978924254d6a7da66d51864399edf46e5b19))))))
(br 157
(br 92
(br 131 (k 6 12 0x4fd5d52c2ed926e94b1926eb6cb19fc9492cccfd544a08ccd06ca999fa5b52f36ea3191334fecec193f4ce0a584c1545b658cd4a89ba8ca0a3244fb7541162a0c16673d) (br 95 (k 6 12 0x2753d2ab3f1862a69a2ab7532535465be29ec72ecdfa194f58ca1b7e5e50ca992c54a19529a94130cdf2f49d3763258c6c1b7414a5432a45a93b194d4b18d9193554390a7f05) (br 111 (k 6 14 0x27a9ac853f1464a9354650e9798691c542429fa9697375865099648daa5ebf4374bd8cc6cb10fb374b12f4d5326422842c5869726ccb8d9fb0b) (br 87 (k 5 13 0x535354853f1aa97997191966e9338cbf427c8765a4a979824998a48daa5e9b71513f65a5f0b) (k 8 17 0xa346d3f146432ec4551b66d4b48cfbb399c455462189e5d91c572ba9097619c778dd1c1fb6f518ae1931b33cdc4bcdb50533286c38c8a136cc348cc98a8c1465f6588fd4d44ccb58d9fb191338ccbe0a1f661cfbb7c857b1fa97d2c9296a42c6ca59f73f85b1c9198748cfb338ae1194cc7dc3a844870eb510536d6b5f1052d519499868348c8db24fb6385099241a4677bb897a42c7192a39b9fc2a4fe20d253ecdd325465d8909fa3ea6661c152317a2693a32d2f3e9fa91a8430e1682a32dd07d8d946c93ed8e870bb3149293ac930e2a32e32858cb30cbb7e9414845de828cb2c8aa32c50a58292ac33263614782a7c5718c82a8e1f7429ac2d231193ee6a1f68e91a1c3ea4a5a9051ba8ca8c65a1d329307d8d9fa46e865a9f6a511b10642438466c2fd5360ac3236a1946c92c58e97)))))
(br 82
(br 158 (k 6 9 0x41d050bb828c76ed45190bb306d66397562464d45356f8c72ed6337e5e25cb6b1e8715105439053f5be505193f535838ad1f4cb3758f33) (k 8 18 0x1be7da34991f62aa0a7244db418e61c15698a9fa9aa72a08a8a6a41afd430be4553552d299b997a90bf4aa6e591f682a26aa4a70a0bfaa9f682a8315162a8a673544529bc8a0a96a8c15113f5334e4fbb0ab41f48d576c256a969990b41e724e533889fa2b58d3f4c6de482db52b9a86f8763e9822febe49936a1d54113562aa126a7ea2ab89153f5224dd235548d3f62258848ac258c146f986bf568c9414fd17e2da61a6b51504b182ab4e22b4a79be4ca67114fd3917eafa871511a99cd4fd5090520a50c498adb45d0a8a7ea5b7d05504fbb6a668d634fd4ad242a60e2fcc742d434e533888bb31c6399661acb397e8fb94831e36a8a67418291112e43a0e9b94c699ab74a8935595550fa268eab293b412aab0a82b293b4b54515b69336c5514fc60c557a165a0a531b4fd356e8a8a0ab2ac294ad46395ec34cdfb19))
(br 97
(br 99 (k 6 13 0x2c44d60a7dab4a5aea6d9632522a7ea0b3d11b37cad85abea1a6a2b4b57e90b4d4fd1e8859fb2136d05ce90b3ecfdb8b745aaea2f6c2608c12f5fa88a8719) (br 155 (k 6 10 0x2329f0b5196bf8da5c4b90c25d5f8d96c909fc27cb38db3cb7ac6aea96a88b32b62adf16b17f6f8a9beaf) (br 163 (k 5 9 0x8dc644ba7c2ab198dafc8c93e5fcfc12e49b26164853d8c8ad26dfadf23252e16af15ebb) (k 8 18 0xbb09b374b32d8b32ecde91b7ccf2bc9fafc5f8fe192632ef8f4ad536f91b37482a326eb7d7632cdf578649071b32c4af0ea9b7cbf2bf4e4ccbb1052fd96afcba1c5d99632c2b5781f5366e8c94395f4b0c91ed0f875cdbe2331b2bd4b4e53f5f86fc653f20caf2d4bf6786eb7c7b17e6e9071b32c8e0875fc6caf67065bf696d5976b7abab190b32e7e2d48cafc8cb7e36293119c8cb16a354cb5f99f1b17f3f20a375494f56263c9b59952df222918fbb592365abc50d3ebbc38b52c46e96a5493d2252558b7c8daa29ca2a9fafc18d0b6f8fbb596765abcbbeb91b4fcb52fccf112929ba5a95258b7cbbe3865d2cb1162a0c146ea33212363d8dd464cf6fd9f6e16f90aba9cac68ab7c2a4b16f9154e5255fafe65cfcbb20a5899f1bbb865a164dd2d430cb5fc6cb5a86bb0bb3f6d652d3f65abf2e97))))
(br 72
(k 7 11 0x36ccb10218d92919262b4b56d8a12d53ec7192589aadf19258a5c54962163254853d648a31e4db4f521508c1274a9152bd8cb3c31d21828df4be3283a222b451505050fb37d5a494fa8d285198a91924b07233119986e96a2d4a98cb3cd9354bd305faaf)
(br 67 (k 8 17 0x15a6ec1497c646e9429ba6b110cb99cb698a8cb2ca34be965d892dfd2f32ca3b78fbb19bf1541c5f92e509ba7d8df58cfb83a173929e6fa4afd1952227ea8646654bd8ca0a7d867a0c9518acb494fb330ad3f8c9608fd4aa3219250912a792a929844658e1fe0e67a6425e0e5d9bcfb1924a9325695260b7cd22468ca646f1928cb7d253ec464fd4c899a78de6fa4a7d9a7021054658e8399e9949451ade5d9bc8296264b7c6fbeeda28cdb17a499b664b1c972329999263a36cf041ab4c93158e9f37cfa9b) (br 62 (k 7 17 0x65c6d4b4fcdb1cc92919326423c8b324cbd3267a2b5614f519828b56d946c711b4ce3264b3c28446e6ead67a5c0db373259edf0c65ea5e12150b2c9d37491a8e88b64b52cc90a7a4a946c510565966d524688af53e41523254dd112c52ccb511260af44dd0741523659be599ba3757a993782995c9717b0731d2622b672328ad2c40a2249cbc50cf59e2fc4cec29ea5e6ec6511415b6af) (br 52 (k 8 16 0x4cc314ce3baec6da4682a324169e6492336c45998db4156a2b5397db1c2d5766d8fb4cd392ed8f0715a4091a499aadf1be8c8df64b3c599769198e67a5caab0a9298a4eb3a5469a495fa3f59d8c9216e8c148d7a26a60a4b3f1fb39111a0ccc60c546ea3321d484cc448cd04c14844549988939456824558246643a9de90568571305354946ea7a8cc846f96a92bf4978df88a1739182a79be929f663c56da4a52520a6ea332124a90d2c9ad4497955315412861688ce47dabea889937c893ee6a8c98b15119908df266a295bf702af) (br 42 (br 57 (k 8 13 0x2ecdb0fe60a32c7162df25c8cb3c8c9fa33cee858dd494cb638fd9b8d5314bf32d2e60c715060e12e635ac83a4b3f147889f683ce425d32929f66fc549c8ae38a4a6cbf6da17a7724a65b1ca0a2a974dd0708cd2cdf90a72285118a9fb6ddeabc30519639be4b99e554ad31519494dd119494a99f9fa445079c9218adb55fa9119638c12c5be4b99e4a525233215748c91990d2c9ad44889bb3914244abea8a6a8c98b152ba4ca4a6fbf55f81) (k 8 15 0x1211fa5e95a7f0ad6399e6fb044469a33d5a7ea545e9fb191195d88cd2d152ed8e4b8d52c4c96f895324609525ec659f6d0b14f5761fc7dc6449b058e24c6f18c589edbe2c52e4dcc92551967ef490a0a5f9b6315254673242f0653505574dda089759e568a8dd5e93549444567a58c26f8cb4bc84a09be4ca0e7da17391be4c96a929b2fd10525d32929f66fc56da4dcdb2bb9960cbd233414ad1524a2334b37e429c9214462a364c17edb77aaf13da0a4241cdf25cfe126c715adf192cf608a0a4288db632554bd2b45fb15254648cb7492919909fa25f079c9114862b6d57ea490a0a6d8cf4a90536cfe33cc736d8216a8d174fd8c9294941ba6da860a8cc855d232466434b26b512226ece456912afaa29aa3262c5437c9e2d4df1ca566cbf55f81)) (br 57 (k 7 14 0x6db1c9737ccf31a5469aae9ba7eabc5d9b61ec6348c828fe8ca7c234992055adb24d8e1bcb124dbe4b9196792522285a33210df889f62a60f390992055a62c543f906fd1be65a5e19c609dc65b1c97b79aa3f552152db2c4bd5f9049aa4a36ccf4650b908fb41cbd9c8cf8a8897e81493578b89828c926c71bc58926df25ccf0754a871315021bd064949aa33211aa67c551a49abc336d) (br 47 (k 6 10 0x27ccf4648a8b136ede549aaaf12336d8e16a8cb1d3e3259e4b86aa544d1063fab4dd3148a897b78db549aa4157856a32c72ec9f33c9711a3b8c5409065bc5120c67354a920abc336d) (k 8 17 0x18a4aaec285f65a8b59298a8cb1c83a5cdf1426492a8cb3c1632351d354f84cb2cc5304bd2fcde152812331151d35679114e456c55b6af1253ed8e6f99e273411ba99494fb37d5e4b1071dd7620c7b0a3b6dbc4fa4665a0e3de6c8c96b436392e1627b18c6f6f864a33432a4d56798d18aa8d355d3746a93295bf4a5af63048d2f5beb18a32466dd9c7ecdc51a5ec70469029f659be97b79154e4fd6a9153f55236d7f6d28295a728a9fa49485ce46cc55213f6dbbd578bb1063d91957ede27c7bcd93da1b1c9737c50a8264a32cf09e57732a0a568a9392e2609b667c5467c846abf6daafd4846e359d26f4d57492bf419d6f50d8e3f8c74b9be50cd56789f33ec76d2329aa4623282a7d0b2c4bd36ede48d1136d256a97eafcaa6641)))))))))))
(br 97
(br 182
(br 177 (br 136 (k 5 10 0x52521315252427d1475ae7290a869b8b19ab7431e428ab2519) (k 8 19 0x139494364c79c8b796d1c58a43350ad9ca92a3a5692a6aaf9212c44f4b9b890eaf99e9712e5bace83968c712d5babdf60b156cb45b997216e87557d930b1433065aa69212c4a3a869fa5690b7616fd54c31cbf2dcd516ecb226a6b2abe236cead6abcb5374f68e4866b1930e9baae29aa1dc56958696a88a5a862c69250e7b716a4526e3892cb795a456922b2e8591163810fda9acb519692b4dd1b585518c92d4dd439086e95b212c66b052424dd5713257add6553ea6af8bf41456c84c19a9394953f4d4afd5e9a57f0f15)) (br 163 (k 3 6 0x1757d9fa92a231b) (br 99 (k 4 5 0x14b1be7ec14829b71b1ba92a4711) (br 91 (k 7 15 0x20b3f4acfb3f470daf48e7f0b4442bc56218b65ccfb50d2b16d934bd5c10eb3a5e168aabe1aa3f32caf5c60a0c64fa5c86415159f93f2d905444c139d2c4169652e5629691a9b3f4ae16df28695a96919218a9fabb1396e97e7d850561b5cfd4b50d2b5251582a5a25ab8c16bf1b) (br 67 (k 5 8 0x10b216c9a475712eab9174b21682a5a8ab7cbb27292a5b1b) (k 7 19 0x48d0b3ed4352d1b0955c4c1a594b57b3e47a86c997659e36b798f59cb3b3dbe57f6e60c33dbe65a370b223232375fc393f18322d6785b7cbb20ab3c6eee27c4aed65733c6e992baa7a829f65fddd23aba5ca5a366f84fd5cbb46cbbaa76f31e67b7d2e47))))))
(br 187
(k 8 17 0xdd57256243434e5378d9fc1335360a58c6d6e7326eb99f73f20a4162a88a8ebb1768b09f374fe399163ec82add76871058d9969f9767d9392724fb1e4e656b3c6c88a2a82aec94ae2a6a2a2af0b4acbb82ae69bcfd6e9728e4148cb74b53eeae35eafcad9b16c82a330b2ec90bed6e374b559d0565abc21ece1fa8aa66a8c64dd9e8b55893312e5dae73f8289edac8b32d1b9bb7c2571142dba42d375a89edf44ba6f6b4d60acf16b2f5059fa5690a7232e2a7dafc46d062c4db9197e7d8fb1159197eb9cfc3ed5e218b75712b82a2b3337cbb192baa0aaf90557db67dc6d6e37cbb46ece1f6af46c5da36b759c8e2167da57571fa88a728ab7c2455730f8385915959f6c9cfcbb1413ee423c929445254e5625060ab3c6d2e08aa2e567dd5ca99f6bb37c37d5fa0c6ca8a6aaf9fa82ccd0e192a09f66dc6e8f4f)
(br 192
(br 177 (k 7 15 0x929369ba5b472a49cd7c58a433514b59d53969754fcc19a9354b55590c6495a6a969064b52150d478cbf44a54714963a8eb3cb5394969612f5752c6ec6c8b2b48c9b26495a6eb1ccf232af908245be4b96edd112b53ecc9305630b162525faaa93f4dcfd90a9a1555e5726ea33212c66aa8858aa34996c1415b3553642466ea4fd2d4d5215460b1502c643354dcb5ce5ba5357164a3311) (k 8 15 0x14b216df4fd1b2366791e579766f87f37cbb46eae871726fc8748eae470bb43d9c6fb2664e7e5d8c1a5a3620b831730b57d23c38df5bcbb46f6e3f52d4e5112171bb3867dad4311b52d0585e6ca59f78348eae970d5abc97b78e62db26ab8fd4b496c16966bcc948d4b2aaa6ac30555c95c567e455495d9051faa0dac525416e9929cc2c36cfeb3b6f5f8dadc4d47eb747ea6ab9829129289ab7523889054962ac713914996bf4fb8d91b2be1747))
(br 197
(br 177 (k 8 16 0xc557d3513fb5b3659d3f52d212aea1cf565a399755d7557561a98a5cb6be3052157e6b192be9aa5a2c561485355f8b3a869fa423067b4757c6396f538cbf460e7aa4a4a544b1485ba2c56aaf9674fd1b48632056af15e63addf627f7157d930b25299aba2874996a9a535439e8abb0f3d0caca5226c9129eaf32dc885b95b2d375354f45b98eb9588a1a7f292a73d53535b092912a44a7b2d4d6a226add5851990c1417f5f33eae54d3f5b867d5f6ec3c541bdbac3ae6a5a3311) (k 7 15 0x1768f266cb2be8599f1b2cedf26642e37a72468594961561b3e5c8d9be7d2669ea4a911beb9216b588f570dd584b94f60a46caf85a2a54f6e2370b48f0e33c870dd3ec862da370baba5c65db755e2a7e891992a0cfd1b8584aac2a52b4a095ab09f416d1b4ccdf4a95a9112ab88e699ae60a4cd4152cbf48e22b707d584dd2e60a92882ae4892b585585494962a122dd294c988b1c8da1747))
(br 202
(br 167 (k 8 16 0x2d7054551b1be678b54955f0b10b8d8a6479be22b2333d8342eae871be42d6b2fcdfab91c42d1b2ed0f671237e97e7d8b95260a4162a33e3660c94a229cc2d5f48f0e1834b2ed6f46ca9cfc5c9414b5bac2a46a4e1f8e30f0b57d2354f6e3f52d4451bb38fb0b54f9be67c2c4553e67dac88a2a82c8eae9716316c9ca4a4c90f4b0b121d2e73121255ba91992df15a91a4aaf1ba64c6e16282dd5852d25a6eabb49122ad12eb7aba3995d8d8911ce9699ae60a216dd60c972fd2388aa6236bf415218aadcb5a966fa36a1896c15fa44a4a266dd48e224145ec862ac7) (k 7 14 0x4d55f26a99a96a1bf4a9aa23f5511125cac66a1559aa86b92a6dd908afaa69ad265b0525290894a4337b5abe3f6a69ac64a8ac2908b7a9881233213066aa6c54aea9a07f32cfd2b5b90e2bf2d4e5351f73f639052c52106ecd54d909fa25e7f932e6df14a90ce6ae21d575352b18a56ac339c3852d4d94d24a59f73f4ac37cc1aba5735b3c2c4d5374cdba29b8342d924ce3311))
(br 207
(br 167 (k 7 13 0x15b211848119291c44c11253056185a2a828b751c97325238897127a44e4462b2c88c9490ae2ddd49f43f9826591145482a2b3d4a9122174932d5a12bc15e48912a44e4488b2eaa4551b3f50b928fd5448da7f0b6e8cb2b5492248aa2263c94ddd4a448595e5fa8e1c5615247dab4dd5b894a5561554dd4b8dd63a94a6a6a52d3322cc782a8e5ac8751e3627e59a5c52dba91992df46e16b9) (k 8 15 0x4a5532332118481192baa431115ac111994a0ac7acaa9a6a486224f48ad84579194ba7254d434d62b211fa8ca2ac14477a7d0c93ecdd85947555534a63254e0a8aa2224a9e9ba649f70b15aaa9ba90c151513fa3a0aa9a531923311de87ed3485a332944553d4a449aa1616e6397f191675b8df0b9488acf46b1f6954c88aafd7a584912c5516ccb71bd9b18f0b4d47e9975382a943994316a64c2c909771b2c45ba37056384fe167da0a8aadd2e4f4b146d331624a96afd455be28e22ea69ac64fb414a9c557eb9))
(br 212 (k 8 16 0x5bd8324260d2c63e165bf064a646afe1c919052bcbbafaa7b718348d3e678a59b70b4551b2b89f2368595c8f570df1bf0b46d114bd9c659be42e363f55f42f4e4cd1b37c9b33f2e42ca94897237cbb46d2e14b6ea727da370baba1caf9b637c64cfc4b9bf4b27264c6e169984c94a58b74c948e224d62a29265ab4dd2660cd333fae60ab715f8291b48dfa9aa86928dd2b5258893550e2ac72be9a8aac84b157c9ea432d13590b742de963faae57a7efb2bec98588db755f24a6ed2c5acb4bf7eaa657d6b6848dc2d5320459652a9aeab3b04556a7214d632236a6b1d69365332aa9e8fd94a5ad0a445493d5554d4a52d685224127a94a5a511356eaa68cc845c8b990d845cac60a5ac62a3353415654d62a137a592252962dd29ac94662363) (br 92 (br 217 (k 6 10 0x5fa7a998fb9098f153f45ae3646e7e9991b63c14ab8df9fa370b04bcf49fa36bf4863218e90c6d3f7d8971fadf162c71631b8584fc6c5b93f3f4ccbb1334de364b56ec7828bf37e2b63) (br 222 (k 7 12 0xa3bf44d9935bd5752cc7b596b0537c26a8654933af98a9ac54ab8df21c6fade96b79298d897157b5936b79fc2c96a429a8a9dc5a1584c117b218c89aafcb5267197e93d21c955845a9f67eb046e9927dac43ef26a5c86162873d1699ea528ca44b796f48ec5a114d4ba965dc845b936b18299126b613062b63) (k 8 16 0x12d2969095f5fc54a3bf43549f4b90e12ab8a5d331cc5ae369fa667f5b852d6fb5bf55f2dd1b63c1412e43bf4ad2de964a6363f4cb296b70b75ad2e5755e7e2968da7e25cad90b74c912eb56fc2c31e529ba5a90a6a4f52d46d9b27ab2a5b4757c4fd335b97663d4c90abf358c89aafcb528eafaa7197e84fd4b5ba5c21d3f1b22c68499908dd464c99e8dd464fb43962c71628c93d30eb16e96a64b7e163f49ba6b1b14b4dd3fc1873dfb36c7957b5abeb7242b08a566e529aabe9f135486369fafe0a55c5ba66459766fd4c60cd5058ad8c5d5212fe2a7e84fa5c870b639ae225e9699adc3f636c78294b46c4bcfe164844fe8ea9a6b1917e6396a51e32fd12155cb163a8e4392e8d996192c74ad6e464b5325bf0b1fa4d63655d4b232c74cd6e585212455f4f93f5fc14a6ad6306bea9c56c7c7))) (br 82 (br 217 (k 6 13 0x13346c9e8e2b0a922fcfb569116eadc4451b4e52d6eac2aa91b584fa55cbb9ea5d4731c12f194567ab391b4557e5893d1fa8ad847ea2b510ad576926ea7aaaaa291112b182a2363) (k 8 17 0x3f5350c73584a4e240ac29f3c8b725c9f4a8750fcbd5fa6b192329a93d224ad3746ea54b194abe52d325ec2caea7a54cfdb093352d2da8895224b55892d15b2954d230526b154445f90b6f92d3f53d17e7dab482a1688b756e42c6eadc8e1b71ba3882a2b2d0fd50e0a8aaaea3cf56112d4ad5482a6aa0a3696a7288b752e09182a22dd63d3ca39116e8a0c15114552a1bab711cc751d5a2ae5b98f052ae63c567ab086eca55f264bd0831649b1f67a25c9f4a97f1918e99a7e2dccb37c7d224ad96c149ca524a5394d6c260c6c9ac5511b1f1c41692aea729e905555294544c9fa8dc652222b494e53d30895b089e9f4952b5821130558a2250d0b2aaa490b9e9116eadd871966fa3685d9c858dd5b91c8dd1c9eac2a49116ea5c6eb1e9fbd)) (br 72 (k 8 15 0x13d59e5a644592264294c2c6ea7afd28e5eabea98b794c64a68b754e530529b151ba8c993111963f49d445152cea3cf52a448afa367ea2285d24a4de4cb568968b2951f5792244b4fd4a9139110e2c8b556912cbaa8a1c55119285aa5d6751cc76ed3c1bb2d46d251f6649bb21859254f4dd7e89ea54892e2ad554dd4860a5c62a2cb475f4b7324c148632466221216ea4664c2cfb171505214a94956912226aa6ec14909fa99c44496bea1c569fbd06d3f52d2ae99ade8ad252a4b4fa254aea2b4932d5a454fb3f49fa430b9e88da5a88a5c8751cc76e8b721d4731e4a27a5a9ba649f70b0dd8dbf4a491256aa2aa9ba90c1499996969fa8d982a8a43192a64969b1526e8cc46c7b3) (k 6 11 0x3ee42a0982b0c2caea4a9aa8264a471126b152aa90c149e98a4d53d456c216a44932970cb649124cd2d3926b159087ecf4af97a94c64ad608c94662363)))))))))))
(br 82
(k 8 18 0x26b15575334e4fd151504a9a8e6d941c1abf2d264bd0639226dcb53fa8912b0a2a9ac16daad1b24c93522a82a350b3f5422346d3f46f8de4cab4e21d5154450b59529414fd4a82a32d3891a7ea16cb2f4d931cdb44d24ae89a4450546906968bd4148920c5f11a319055ba16cb5690742d4145511265054a52b55246829f65f8b2244990deb49f6c10fd5fa0a95388a0a0a830c1659b26aa5cfb2067eafcfa2dcdf2fd1541d032833520afd42d433d1354e5966397a4ce0a13e6db2c52e5e6dafcbd8193388b741bc17efd264c2a1204b127e9ed060a3063a941af97b0725ea097b1b28305969332c52f57c55d0e3f9be55d5f5f92f033f50b162a0ac3059a837ac240a8258c145b9bf0b9486ac8d6b57c63cbc9f08791b7c57daa6598e31cbf82ade2ab9)
(br 77
(k 7 12 0x10b3052540c949039696a7da541bf0b52d6a9690b7dc84859f64b84c99e6b13d433d18a6097a489be67ac46584ab54d95b899c1c4715d4712a58add9e5e867ab58f0528e4452563b6c6595348d0e21c6f54d76a3947304cb578af2c52e54d2323687638992c5be24c8721431d0e6912e7d98a649be951427db056e50ca594b1bcb79fc1d0b40db6b9)
(br 72
(k 8 19 0xbd2d4b11155ba167ea5427f51829faa6897d45a9276424b62a889122a2449b32d0fd5960b292bf154469225a7e9c494a2a88d270a2fcfb2d6f2ad0fd4150796a2a88a42a112e09439454d94183fa0cdb0ba522fcdbbc8b736c9a2c8b52fd96252b53ed052fd2a255124451550d5491895829f65f8b22fc6798e6d8bf16d2b0538896c8cfb2fc5c569626daa08d53f7224ac14fa2a4b742cfd50cf4468cb1ad2e8590b40d6a5fc941165fb7e0a5457b83a2232dfadd0c920cb56596613ecb4b85492385b54b12f4c1374db5792f48c9f2a4db237475f9be20a96c6d2b20a49a4b0b22a99bec91942cb236959f665afcc10fe999f657b6c214fe4bb24859fadf5b8afa865bc54544b796a4b0707d9b67f09d2f5bc158eb9)
(br 67
(br 92 (k 7 15 0x15d4b45baf7212c66faaea5a362ecb754e67072966e8afcb5335252949636fd12912e63cb44ae8ea5a5eb6c85335b91b2424f9265eb2c57b54dd7e92f3f5339a8d554c1499895adcc54d5519793e1f695add2f2eea62669ad5ca0cbd259192b2dc3f0319fcc75b93f1bafc542672f9a93518d77a8952498cb46d072bdb6a9a8e375fb0315754702b79bea58d5374a18da070b) (br 182 (k 6 14 0x88ae6a9b754b2fcfb1f6a8c2d2325ea5c1454e2285a0a91bf4979fa5ecfb83cb4132cb304df31e4652d2b8297e7dc5442cda3f8dd2fdfb03) (br 62 (k 6 16 0x18d3f42fcd525ba34a8c16597b552244152d22a9aabe859faa120cbf658e24eab44e4fdc88fd4a836d4282902ad3549512e99304bf65cf47d97ec5217251fa7d9b682a06dd) (k 8 16 0x234fd2548912da4ab4609125e95a30597552924a996c5494a5a5a81b74569825e8892f4c1a48fb2fd8a42e4a40dba2927dab579224504993ed5b551f65fb149697f2520a81b7752525251f65fb1481b74658cb38b224498aa4a4a4b5036eea7a2206dd17f251bac514956af244889aa9033f5ba2fe4a2fd8ba9de9a4a491256895224ad32eaa9298a415036e84ad2489089264c1a49f6ad0fd4a912254fb56d545fc94c51b67da0aa5a4296a06dd2084a95a44d243f52a4489a65d54c517e2c98b2509988a0a96a06dd0284ad54cb5246592a264c1a4ab45fc945893254b745fb14325255525aa4a54509524e9624cb75252167eb149298b15169492924c9f6ad22525222dd314d381))))
(br 62 (k 8 17 0x22d470db498d6398c53f50645966c71b66592336d8e7f091b1ccb4f99ca39bc638cea3afc4e9524f8a9339154952d17f430dd16f5e9197f3f3f90541d1b9984c9264e8d7051324eb6c5d63adc51d153f56e85b7c9ea8206e9f242d52cc5ba7ebf374c725a9eb260a3246f48d0baf8a3c155348d0b1bc659826398a9324685b56521ab051ad329724685a064b4fb2be91a174b4a52a2067ead463a9699c8c286aa5ca4b2d19695b74fb9792f4d55351c2f56a7dc2cfd44515908459fa85c8ca08cf96a846c98efb9e8549666798f55224bd10b26aa0b2cbd31cd5b688aa52cb15283aa96d22746ad0cf549322a461509aa132cb2cdb26397b3d12b4b93358d0b4853e48532485aa5e893264bd63ae4a0b760a3546f5f82deaeb09aaa3c151140db6af) (br 92 (k 8 17 0x579965f90546d8e20ac73ed072bd03a3a4d5f196639358385d91665c1c324cf5720a8db1e5e41c8d98f053ec9ec0e8e9f0c15f92a829717ea8e4f52d4d52f25a9aac49ac153383c8c15e65c0e8e8d98e24c3898a54a7c20cfb48d3e7f2cc6f83b6c4f89f65865a5c65c1d475788b2c4c96fc2c1fc62abcdf305425689f548df4e8673046ea0a7f4c85093a4cc8460d2c3793a4cc14bf2c52e0bf8d95e7f15efb4cd2511525cfe6f26485932df4a85fa0a972bcb12b4a90da6e98a328d2a10fb579823eccb4ba54358e69f4081bc9937cfb3fa84318674ca0c41542af2c4a92b43ecc95d636599be20d5e95274908c6264d6324df3ed2a31d621aa6e9966f2660a57a5d0a274951ba5fc9431c95829ba9912f5dd478da9657bed26b7) (br 182 (br 22 (k 7 14 0x5f88ab04d91a499a4ac24b5232fe4a22a8d1b52d5e6aa951fa6d8bd7d881304fd40d6a31cbd3560a5fab44154131cbf90a96504d551e72969fa88a06a1162829fa297393f62281b745a8514a89e5887dadc9f48c752f6de3ecdd2c4ce5497ec5) (br 52 (k 6 16 0xfb3756f4b422c8f97a7a409266a93c5087da5aad38a4a4b523449ac2d4a12a59e6e976629b26aa54969be7d9ba549264c9665a9b2639aa5ec14bf21696a8e82a06db) (br 12 (k 7 15 0x234fd0a94ad5460933491533d17f252f42fe4aa49c4284fb2d4bf408811bd1a36ab43a91add0a2339525fb142350b444fd0f44191653305035097a2fd8a2f4b5234a96e88b23c991328d56849a470755cdb51c1ea8238adc82a5d2a55) (k 8 15 0xbb52c379325897b2317644696819f61c4b391abea3a7cb591525f0365a561be9688b3c2df0590a727e9053ee2a48e22b728e81b6c9ca966f89f2dc992f4ce314bdb79ab0b0ae6da965054b2f56e7da462552ea394152cdd25e9ca6afb2967dcb523838b0a853d554893760a1fadd2fd23889051d49915ad533e2a2e6afd1c679264fa5c7dc1cdb81954234a92fcd5b88b7af8fb504dd354bfa68ad224a9374d936cb12fcd5828b5504dd2347ecb4a93559e2d4fd3748d4c8c12a4995e941374509025498c5bd7c40cfd5aa5a6eb3c3f56a7da641b4d52352d3f542aaa7a449bb052f4aa05)))) (br 192 (k 8 16 0x4d53909a1a8fd4ad24890c1a4ab4415156594d3f52d4a91217ecb1345f20d5b5529691a5a5fa2b251035a9f65fb14828fe2a606dd0a49964d25579509052fcfb1b2449834956852cdbdaa544aa84891624b4fd4a91391aa9234b4bf4564a3ecbf6290529690c45036e90426af2524a94a91213260d255a2c5051fa95226aa928fb2fd8a5044f55d994a5ba4d53912b4922430692ad0fd2a52a44d548ac945a9f65fb1481a0a94b74aa0519632eaabc85faaacb56896a828aa86925550740d154a895928b53ecbf629051b703445ba1919626aaba82a1a484e596a1aa8a6a5b555252a2564a2167ea06b53ecbf628b1364a9265ba2d12a26a8aa85513069244905254993ec8aa8260d255a48d2d2fc894564a445ba3754b2fd8a69) (k 8 16 0x2346da4af2a129a969fa950952fe92ad0c12fd2a305962c5125e89517ecb56d549097a5897ec54944a94d4d5333f62282a06dd1424b4fd274d94a888a54cb112a0a225098349568972fe4a2dcfd6e8952fd8a17ecb0ba6d97e82d249ee45790bf4f5962f915c8d546c97ac8a92892464b8db5a97f250db9aabe5b9fadd0639264f9797ec5d48a12547eab47eb745fc94c527a5255abc865a8591aa91257cfd6e8b52fe4a2fd8ba9de9a547))))))))))))))
  · exact (br 131
(br 132
(br 103 (k 7 12 0x1391434b1745c696b49ac98942a32c52109962a9256a42315434124252d212c543370b326e96439461c531315032856290b4c628c52c4e258541204913e87d554b1315421434d2747d98b24c1b3ec89a328d0322e9651c53ced27103256da42dd) (br 157 (k 8 18 0x58523524a6cc5551b6b3a9617d8add23aa68db564b191aaa3269648d5552d6a52e6e27ea352dbb7917556682489629895d2b51d376f3b51614c498de5b64a962292bca7c771bc8737e9657d49554ddb3eac6ea9ea4a621626dc8d3723ac9376f3a1037b6d0359ebec7829db6dd5054b9fe5c4c4a4aaa98d95b64a962554ddb3864de6b38d2829ba464dd4b26b7f4f9232837fd793750523c794b504a08ee53b767e32cbb31dbf830afc95554d5926c9aa2c58b470c791992a09bb33) (br 109 (k 7 14 0x1631cd3ea78de5bd2c6295f13e9fe0d4d50d04438e632cbe28a9cd7cfe3789f1bf5e2869f1bf1e19637a1c2349efe51e9e284cb2e6de31d1f23139486c29aaf2256aa27432ebea5aab4d98890cd54f4e54792b2450d6d526828e96f9ca42928c732e4653c8f4fe8edd) (br 145 (k 7 15 0x2546ac8424cc7324d932cc62c4c92dc36364cb3245a565211f8b92c4c928dc40c69b5dc17649aae6598f3e4b1cd3eb789f6fe0c27c8f37e96142c7314d95887ed54b9474abdb6429918a52485365621aa62a7d67a59395152b5f058b4cc53256617359acf4f2ce3bd7d6e4f9be04fa78fe4fb65495d8ad3742853eb924cc9294afadd9687) (k 8 19 0x11e354c94f9bf472ca1926c88f698a162a1e8f9b0bb6f8a3176519075f2926c9ccafa6d3f8318a3146496a56972628a3639975f4f92c21c992586992e8e192136a118efbafa7f065711e6f8ad3158d5e54b18e62ac452aca951b26fd1d3e630b927e8e6f11e6f8bb284d931c509b2c94f9ec6284a98b5f5d9be63dac37e6a9fa4a9ca4c598f65dd276986e3992e31d47a78b359d0327b5ecf8aca436f67cfe29a8ea834f1a66498b474794f6bd472653e5044de8f4d336498fda765413d77a7a1c99c794b9f96350c9bac6a599f25e8e9f4ff06165908ad5892b4d07fb7a7e5369e6313fa68c79527ec7ade3fe0c6998e99b585095a62d64c1a8e43d2c92ace4e98a4e6ca950d9635652890e4ca8c699766498e6cac6beb7)))))
(br 92
(br 79 (k 8 17 0x50aeca71750b1c44badc379f649a8c1f44ed4f3ea4c8e8993ea84fb828a124d6224d46c70b163946202c72748b28c87aea06bd2a49a9362852a58a4263b7c5092e649064ecb72ccbb8288cb7c9b3f4b72ec914a96353d312de42d51424656a488a154840ebe7f4d51942d921325ba858e0fe8c952b514ec928576db0519521fcdf0510182a424a90e97324fa0834b9525d91705116db2544b92287508973248328d212dc50a3264b6e62cb0995054228646286327d9254ccfb1f5920f64cb6ca34856ac5) (br 111 (k 5 10 0x1034d996459215392d524cb5d8bb9da1c264c94a89722cbb588975ed0f230b1539366598f0b) (br 159 (k 7 14 0xb1254c53544b946414b14854f0b27613b1ec1ad64eca31466f53a4c4ec7da9ccb49a174709b8fc42d7d475389313c671ec8332c7328cde206a72eccb28cfedb0f61a6a593c7f1424287f4997b4f33e6decc5e8ff8b26ed656527c18a7a83211419095345525194d5278589b0cb9aa4a9892ebe495334768eb7) (br 63 (k 8 18 0xb331d671314cece415335991663c8c13d67254a95bdac82cecc0a4f0b0c0e6c4d2953b2d8b749d6b3792741a0285852add0142e46db16681ace459679da1616f2d50d195051d48d3510b63cee0a25aa7a4665add3b42d2a2dd0b518a340cdd2ec828dd20d76146a164a9ccb11641976c71274d51950a46829bab76dd7c2629dde5b65e6424a8db4ef1a4dd3b49e1653d1d4d5234ec8194f1933b538969974f50d8edb16ea3256be99ebc167234ecdb4398e0e654c8d0b2636b5b8fb59c4ed35c0b2654977050995ba7685a54a30b54d4c7968c94169a4e9badbafe7c1d966bd996818bdace872550591859af64aa06b7b590532c82ded23af94349e1649d4324ea1d7d870cd236ddbc18c4f2cd674393b53d2731e164985999645af6b3a1e46524938bf354edb77f) (br 55 (br 183 (k 6 10 0x1a6a5a3b4757d23146db073245a6608dd36d46b7166609ba3f4916992357d316594697096b58f6499b6a7) (br 191 (k 5 5 0x539b74f10142ebec72769389da1ebe34cc132e4697) (k 8 19 0x10b4ecbba7685b2c1fa609922dacc634b90bc3a4e42c635ac9eb709e43a9c41533918b724ed627a76c716e48e4e29e16b5b6c28ca2ac4954056e2ce31a5d3b49d01439196344190e5994e6370c438dc4d18f975ac8cc05b625d0116e4d90e8312e464dc5296264a973b53c92c9e162ce318ee2d4b128cc134d6645a5e8f5f14e45a4e18c8b4b85192c8349d8e34c4bb2cb396693adca7276c70c750c6e42e4edba7efc5e58e93a4685a8e136b7a78bd51d4f5395f5ad4732c934ba77af13b63a4e13b4996645b1e9e16f0514f639ba64ac52128d2e25c59c8b4ba76919b75f1b72719d0f8f))) (k 8 17 0x5da1d3b27693d7d6b36c82a430b0634ed0b438a732d3b49a5c1fa92d1d26398b332ca71cc9b12ebeb58c64b5314cece6dadc9dad65399c5b9b6c7127438ce40d2e5b86dadd8e32ca728c8b1623d9469da16c70a35ba77030c95196e4dc5b2d5313254e43b6ebe40cc736c4a9625191628d8e146c729c876d88725e075fdf92351c7d94f5f19c7724a539f613e9e99adc48cdb1f6b742ebec7cf92336c0e64fa7adc671dc28db65ba16c727691a1649a5f1e5f09318c8b29cbb4ed0e639b68587d57c43e2c772bec7126970d34398ec53ecbf7f16e859b61f67b2649b53c9318a98a1c671dc31b1e279163b9269729cbf6f))))))
(br 142
(br 82
(k 7 14 0x16d2447118eb119265a5424c7dabaa7d0cbaa7359da88b3ec994a87f1bcfa29c7d1b691a2cb0dac58ad460bef3a6d57d5146dabe93a7761c28829b658ab2b087a352c3851f6f2a114f9c9324293b2dcdbb094632cc92ece22d52240962dd0f248d62519234392628d4b9d8c732c715b9b731)
(br 72
(k 7 14 0x2745e9273f5625a8c9274b5bcada8916a7d304648b5609969514e4596a34cc17d85adbd65988b72ccb5486f2a12642d23cac4bd6991a4b9f652ca3254b1305922556b2514928d7a36d6a40c7724cd92d4bd34d62dd)
(br 62
(k 7 11 0xd3324b517a5ac85812047d96ac115da59b6366b252cdb566c2c0ae3250b36494652d215a8349b2b2a6e65ad58a3069f29ca35ecc44e485b2ade2cc6391651af467ad43a921c68c2c1b08bd184751f6c1274d9c28d92d6f2a11424a992284a3a47215e98a284814856add)
(br 57
(k 6 13 0x47a4d2307ba694e318a74ca0ab70a16498a9f16260b3c1a667c95624c93a4492a6e8c936c51d4e37adccb5095d4948b3ed8a2858287)
(br 52 (k 6 11 0x98d2c5d1c4a34149516e51a0a811925a9ba4c9424ac84c10b322c993069e4c5713064a374c57d9be87) (br 47 (k 5 9 0x1266cac458a047118b2119eb88fe81cc462b042dd924c88f3ed31588fb6298287) (br 42 (k 6 14 0xcb106659a632d8b611c4895b4950d350913491f65a99e459bedd296c1946acc9481cc4304599768ba78c54c862ac4814c4c1928c934cc57d8b1264bd305be87) (br 37 (k 6 13 0x95afa7c5bebe57f1e4fe8e1f65393c6fb5adc3153e49cec22d625196e53982cf13e3b8fe3791eb7c8c4c9164c54e18ab1144629c4815c53192845b16ba314d37d9316f98287) (br 32 (k 7 11 0x314952c6b231547a1a5a9f28696cec92b3c25cc63da46b58fb494a7acadca79f61464a6fb06bc8df27c6fceccf36cce324c5304ae9f6a1256b22f27da84953765a16d315b6a3a474f57467a8e91c9491b7ede87) (br 27 (k 7 13 0x28e930a35894e60b3c3791e3d926b5aee67adc3791e3fadebfc8c1ba509826f2ee9e36d1624eb7875276f2a111edd4c54e316a15e56d4c4c5ae858982c925c98b4cdd928d33157f7d8cf32cbd305be87) (br 22 (k 6 12 0x1bcc924a6292a9f0c5b689e28d7a3d94eb70df198a1318f69db3c2cd793ee4a19eb1254992f5ba38296a9c8b26464bed79375422866226b253ed8a87) (k 8 18 0x95416be32d3f37e8e9f306bc89f37e8e9313e6392f2305ebeca727899478a337827a7ebb31d3eb718a90a625898250b3c5d88f16e4a9ba509826f2ee9e19e4f9965d9b74f458b7a4ebca84dd4c54e2cec5a85795b531316ba48c58a6260b24b894b98b4c58ae2dd928acd7ca7d1d2331462a7df633ccb2f4c16fa1c2dccf58867ac7061a667ac6eab3850ac6b21f65ac8ccf9094616a67a856d3760a2c428c89588e2b89032511238cc428d7a4cb74539327da84c10c2229327db150e0f2f2b789898afd2ee9e51d5f1672336d1e13a609174f5e525678a74f9be191269184cc84b128d055b8a34159e274a1304509ba990bb36e9e8b13b3757950a62a718b50af2b6a6262d741fcc164947699716ec94a78fefb37d0e23))))))))))))
(br 147
(br 67
(k 7 14 0xb79494dd415169e6fc8c5d9a66f8316f63ee060bd6359d6453a9e7dac47dd9d4b5bd7c23c7f5994e53d9f5b9bf0b1673f8dec79bf3b1420f237c648c89ca2e6e47a84afab6b9a6ec917ac789e62966d3ac869cdcc9374bd28562276b324c50966cd9268ba5b3c3798a3394f494fe4951923292b04c55b8a140cb324c8b678b72b4b320d4e22c9929c4c88e4b9fd76db)
(br 77
(k 7 14 0x33c96ae2a2c2d3b48c48c7b42ebe3a9234c85b92c6324c49ddd0b6796552e7624caf932b70a763b1ebdb3f06296cf57d034eeea7910ba5d9c918632656e4b48524cd367a543d8c64ca16499be9da462859eb1)
(br 98
(k 0 0 0x0)
(br 62 (k 6 14 0x123294244bd2656e564de49a1629e764c59e79047adc934ed0b33cf3830933ca169dd9c59d22952329aa6219260c64a0a473137522db) (br 57 (k 5 10 0x296b39e4449fa569ba808cf98ac491a5424d9e4c916db14e5d8995b9b6a5) (br 52 (k 5 8 0x2947ea5a928ad3754a7913ba5d9c6a8c952a5498a321fcb3132b752a4adb) (br 47 (k 5 9 0x3591ea19f648c7533e62b119e95232358ad98b6c639b6498635ba164ca76a5) (br 42 (k 6 10 0x1425692e4c9e567112569bab119e950b12ccad989ba8cb6c25c932dcf242c994a8919265b98c6e9d5622ee762648b13db6a5) (br 37 (k 6 9 0x2468f2c4d313258adc9516e49a9c4654e2d5195bb6cafa16498b11acd3256469d82be9fa858e7f13db6a5) (br 32 (k 6 10 0x125acace79174919aa5ba5485a8a9da465ba62b112a33e626e8c18cb6c588952c56e12a58c8cde3d95f264bd858ac962a71bebb9d813435509124a9ba7f13db6a5) (k 8 18 0x1ba569232653b37c0a7917634c995ba5491926858ea9dac442c932dc3f5883c2765ba9c4f9f863264fedb19e9190b4ec8ca6280a4b59125ace7c5b9923a95967933910cfa5e0c8cdd4f24c6ce354b720642b3d2a19e4996e9dc947ea54ad37496ab3010856792691cc56253cad33c951923a95f52d3767cc4dd19f196da44354c952cf2495012b4dd24731589314648c9bacf4fdb6232463255959cf216ab74a8c90ca8095ab748d31588a15b4952b4dd18264c65b616f4b16e952169dac463826a84dd254fe27b6d4a2d0b72b4679aa64d64f22dece19eb74a889254fd2b4dd40531588a15b498ab495375196d84a963231635f0ea4c97b0b14f3b0a146495374fe638c79fb6d4a37)))))))))))
(br 152
(br 82 (k 7 16 0xa32c5015941fd5f37d0e2d4dfa58b5519633b306bcaca52ca7a1cdf9d962630ac9e4a32c53e6f2b258946324c737cd59d9ec64a32930649e676588c9355276b08713abca035fac8c1af35fa5946588699e5672c6d621e6ab72de5bd012df6560d673c8cb37cc934d832ba8cd9d0e0eac1a76c7324d358c8c5d966152cb31cb3324fa2325b4dc831962ba5d4e32d1614f3b53c7f27c659d56adb) (br 67 (k 6 13 0xc9464649f68cddc8cd94aca97410a767e0cac962a5acf5f16240a7c648ad65c8c599922a54e45b6c649973b09f37e764994f1fc8f27c932c4c99194f23d6e4dd4b4648d34d9e9b) (br 62 (k 6 12 0x9da6b795bd232dc33d3691abe2ca80d66765e9e426d3567a465b867a6cbd3ce0c3cd9c5b869a96cf2dd36a30ba389fa6a95adb13629ebd60e466da6b21) (br 57 (k 5 8 0xb729c6b0e244b245bb2cafb4c5a87721562569aacf19e2dccf3cace34ccf58869b3d23909469b) (br 52 (k 6 13 0x5acc9565834ed3548cb715a33cc94d9e5671364ccb567a764993ea329ac1a6a14b5bd8f5ea6c31cb34f9d4df60e462f4c928cb72b4b567c845a916db) (k 8 19 0x30b3c7f21450d9e3fc0cdf2ee274b7b5aca31a5a992a1aab4d405656d8dba0943918bcb6c79596bf4f1b63f926206a11e4c9162b5679be4f8db5acfb5055fa7d8c5e501a58b52a4ad2cdb64fc9f518fd58cec5ba468ca8a8185a9929f24cb715acf3cace34ccf31545277035894d31ec1b3d3529eb7b1ec1c8e420de45b3cb751a6c28c9327d65bbb060f2b7b587928e822c4a3af8ad464c92c4b56d8c736cb12b64629ca39d9234654540c679e4629a667a8a81ac434d9e9a89f23d831d58f5be472116ea34d92c3fb062335963d835959e33d3e27ebe2d5b61e4a336e821625692cafd3e4636ca32c6762c52118e5d91ea314719242519fc91abeb3d15034d954b8a9a2c47b27ebe15b7157e469d8b52a4d52c4ad678ea40c5b99e7919ea2ac52119e5ba8d365f))))))
(br 157 (br 72 (k 5 11 0x15a25cc735d2d7559c4fa5431d9ea317a67ac4639926ac14829fa404dd9685f1bc7f27e32a5) (br 67 (k 6 11 0x53d3c6f10559897b3a067f0c957d7653a7ccf8fecf0c928545a588e2d8de4bb7c3f8de53aba99933cfb1e4cca74f8a0a032d4154926739a78cb29c2caedbea5) (br 62 (k 6 12 0x3244f8de679a92da716f92f4b0cfa5e0c3cd9c5396ab3a5431d7a6a9930519ea30be31cde4fc9527edb1bd4e29cdb254a33f85ec64ad255014f880cb539a79014d456a0305255bea5) (br 57 (k 6 11 0x18a54a7c3153ebb32ca31bacf20c971051a8cf2ca9c6586f1fd4f24d4e5d8cb2ecb36f8c92b53ea5) (br 52 (k 6 11 0x6f19e4bd2c37e9783171a5dd4204c1a5d9c3890280a544ca8280c1463a8c264b54ccbe278c7378c7a78fe4ccb54f905255bea5) (k 8 19 0x6398258b7ca705e98e67982819acc525696306ce58946405612c60b6d09733c5899f33308de2ecc7304c92c5be182bc9625924a568d54f590cb314c72d53e3794e4b8b16f8dd67d142ec9707d79538ee518936385ab2c4994625abe99b1c3d9059fa9cde20a324b36da9c829b6c728d3f3f84f1bc539fc9cb1e9e0b1256666118e64962599bc3f8f69b8c737906a72d53e40428596598a12b58e64c149aa0b4b1926eac459a55bea5196548cb305be13299a4a649be5aa7d76414fe4b85a9bb056394628cb16786f4cc4f53c639fc48c839995a32cc73796a9f0894060a5892adf52954162dd2b54a52c5b1bc9748c4b93e3fa94d606f53c7f529ac8e1ac8c94f35a9447ce85b1bc9748c2b50260962350f6a0964470dd9ca02304db96a6a8ca96aa18f5f63d4f37ccfa198a5f)))))) (k 7 14 0x14310b5e8db394cd351424ce725c4bd96d558507eb1b6182a5b795b42865a9fa669c8a19a985389054e52b49085a46c72c66e1274748cdb9ca662c66a2bf4b59cbd96b741e4bda08a5d04e218f5f414bd508cb4fd334b52223d3f5e583190df52d8e6089d504a3b756d9ca7e1c4c15065a51e6701)))))))
(br 111
(br 147
(br 151 (k 6 11 0x7f2d4b924707490b12e4dda4ac32916a4394937561c69235b15f5f9f6a09ba2bf4f56cb933e5a56e2b0114dada03310b3e0d292924cd1c5f147488fe731f459d5ba4a96a398e87ae93b5062b19) (br 95 (k 8 19 0x21da70a74894a84849a448ed1492a32c70ec5e94288877a3232a7a4b7b11da296556d232b43837acd7950c7323c8724d874728617aa6cac4f126b34fe8eb702d9ecc0a528b48a8abd98e21c6f04690e4b66ece66c7624479294b595af611a779f92d23436731354dd39536ce244b59583b29c2f21c27bda7e7b2324a8fa98a0c244f6b35b8774b48ca62bd61d7c21d5f98a520774397a94d24ad15fa4ab29ca822de9ea1cc5f69b95b50d378a857ecb3188888af4a92dc5b96a54b0cb91425b952878cc8c1baa55052d2e409cc719d6653cdd25464f60df4351d1140519498a91bc951524a9fc9d24d3f618576be6ea9696a33675ecc74950f3b) (br 88 (k 6 16 0x14909b50cc448a5add0912d59e9d9264b46d4394a5c9766098e222dd61c046484aa45a709142548c73052d0c729cd343a868e5eaee2dcb3304bd49848972c7324c191bec968c0de4649ba8f92a470b) (br 74 (k 8 18 0x4748ea44596fac6a5aa6a3b45192a6a3a9195f48df77b2329ca5a35a3ab51424650b4051d4468a2474924ca15cd3bc6843b0ccfbd8a15add44757514249a777b3f877285114891942caca5b014468a404c11ad6bc9292889429d888a5b5f6545ab3cc6a5b3baceec5d67642a2296eb44b5373ee924b5453eebe48cc341a3a525434ed4dbae7c122b098359a492650a2296e44919092848f29b433ee925cd2d446be0eeb722c8f26c9342cd330d068e8b72d4ad2e43f96abb13a56adaa6b545ab3cc3bae0ca6a124954d4b51dc694957c598ee0db1e95d945da228953d23a284e91a6ec654d4952d4756b4b11dbb8a69ecc3af8aca2a96c65431866994f379da1767) (br 67 (k 7 13 0x464bcc948c9f4b92b50108f8c8cf34e56a14c44b5494768e2f4a78eeb7af92631e46fb0c73588e63cc753d013e91e516560bd2e58e6996f1953d2b509094a501988a153c5f2ca31d1c937dd2c526324c4fb28b19bb8ad2ec9b26abda7295a9a7b2039b20295a338330ebe2cab0a9694a5a526b3199da1767) (k 8 16 0x4d97284adc5993626cfa5aa3a84b3d3b0918ca132342c92a02284ad294c3424ae17b234ed0ba48fb56d8d2ba52c047dc550baf95f48d0b41a3a1294c51d4952230cc9214b78d1f69da46858bd28632c72be9d9314ed864c5224eccf8094757df685ad69629371292cf47488d7c284c9638c35aa3a848b52b4a148d2f222dd2333cc5a3c9aa85431475bbec41a3a4051e4052b509094e5254551da18afadd237dd6706285011aa46c648e9868491948885d24a12f5734ed6b4bba8a5ddc6190130eb2378f75f2b33b42ece79))))))
(br 151
(k 8 18 0x1612849ad2460d429a9baa4cdd2b20a40d114b49f5b9522fcc717e5998e6596e54d549faf8c72dcc1356170104fd7c3719647b394ebb87d2cd52858c732cbf2cca934e6f3b33e5bd5dc6a6a63a8a29aa12f54921df65554d2a535818c6d76321a703466525554d2a6033113751da14cc9ba574528e4068b9f1229090ba2e04e6555494ad0129295d14a2ecd0e29295d14a942d19c590b12dafae25269a5ed66da4a51540519bb92b17b19b193717a4f89f96a42fb40c5bc050ba7843a8485152a2af5292531926aaeb625aa5303197019885fc05494c45654b96c64a934c29e32a7a930b9dae440dbab68dd9b881b758132d11958a5244b14a45893a951c434d357dae489a48dd1fca7adefb57d35446631d)
(br 155
(br 97 (k 7 15 0x4251125b1915a17a419f459256324660288d6488a3217a4ac64a92dd434d6b25d2da59d794c6324266aa193550cbb4b09dcb4dd1253c96a4caf63284a2321045d7cfe9a82ce9241a763268484a035f20d524452d5bafc2b4dd4667665890a83195548cb757a11548dc58122a59d84a1aaabcd069253d3b80854a870196c1482a6a2b4a1c06764065a4289da0a7721612324bf2a5358897ab1) (br 103 (k 5 8 0x63d2d21162a5a43314746054932e0aa58ad324b7908ad2856309) (br 145 (k 6 12 0x2ccc732c830762190665a7c2fd152c572375258e8bf988bf52612731a62f51134ccbbb92c4c692266224c511bb97c426b22c60a9082bacd7b31c975fcec265055b952414bfaf9a74f) (br 157 (k 8 14 0x59c80c15594844654e2f5666991d31c4f2cd7f4712151e6a54a33bf14e3b92e6396231e0a25cb389c7731c4f2cd7f5f119648b9aca222c495414399e4e242454ae47a2b5092e5214168225463ac54b52a7c40d925c8b1639aa599a629c271dc4f31cb35f858952c9166d317235962c732d3e3f0b92f4afb245295258b4d3e20a9091aad294b9659211ac7b2c58e2be4fc142f4c72b53f21538a75f92c12a58a0aa5425665392e162d332d3e572b22f60a5664246482a967d163552434316290cc4b34f98c4d5195992e4d89b2e45896ac92ccbd0d63db1d3e6f) (br 163 (k 6 11 0x292a2a9eb90953762281c244ca0aa49725e8e692c744857231e128e91d65a7c304d54d93e6f17284a3a1cd6326c81c2492c756e7b) (k 8 14 0x32c5ea0a2cc9bafadc17d6e5712188a0a8197a4044dac453eb239a5505af98c58ace4760a53d6326c2e57a81a237716282911908734ad7fb35b8bd2c490c450320258a0b5f3192c5880d97abf17e60ac48497a8ec145fa9e2d98e4b1031acbe324e62445b294649cc97775b9314750953c7320b5f31e6c84ab24247310939846b7af839c24b7b184a9622c4c75f4d8ac8b12febeb75ca3b8321258b06b392a5dd6326c5cd3cbbac6529373120a8ac749092a12c7326e92b9c256f6b0664dac63987358c60a6d6e106c935420eeec722c9b32cbf2583c9622c57739ac6445032fadf36177398829cec64b536b7b59bc8e9054d9052f6c6254b123a849724b9cc5fa0a2fcbd23b05b18b1afcb123b0525adc5c98e5b8b7374c1588d582a6ebe7b))))))
(br 163
(br 142 (k 6 11 0x123916056144450d2b58891c0982b0a229522281a865845eac4917db7481842a065eac5a12965fd84c17dae4c09612bab0ab3497d99725) (br 132 (k 6 12 0x26aa2a84699926ec0c9ac444154d509559da074318658676a0a729a99f30d654d6574912b4d542429394ad35a48b9374c981bec34d624a95a6eac257c1fd554b586762777b31f023489142a4325) (br 97 (k 7 12 0x4b4bd4ecacd0c92a734f5244b8449e6b215c992b279a5852d82b8cb49d3752a196912d45b4eca0d157e2b2a2a672d132bd376431929690895486325252d32dba1632d524a592e9332d6a2dc65aa57f0126613aa49bb3b4b45fcd5338c9594d65711) (k 8 18 0x585552b6b08bf9690394a7e99c0480cac6095a6798e5d8b3a9ed308eb3d7d872ce92d2f1e494bd98f6d242910a78ca4b4538925446ea4a5050a95fc054b3b2327d8fb95a4aa48fb49499a43594d865afd2117ab2a0696a6759d99194952d1339699624248c650b5e92b81d173e2568c919accb48508b2cc9f8ca16bd32c96d27164b521121183678caf2b0aaa8081cdf685af4cb928b795d170208727cb329e32549a6a1a16bd12acb40eee28b192b295abe80a932d50d3f232a1c8d252ce5f96335b688ca66b0a0292d16c6162ac97f2d13f0142c59e5b03a78a5aab2509734ece31d6317e96374999092a0e6bd1bd7f19287031aa5297e4fc0676b9))))
(br 159
(k 8 16 0x217054ad294d4c593617ea592ab726ebebba161f692dde4642e9eb91553754991921929f64a45f53ccf95c2414e5b97f039294fa486ed7ccf95c749497a16b488d34b4847d47509678a12f465d656752cbfafcc4818a52e490a0b770a942d4a5cd9e02638bbd2d212fca731e4a0c9274dd5a942549825da6c4a97eb98ccec50d0b465550ee34a3d31a49212fd969db4e1559dc6531bb8771559d97b1953d314aece425212c45ac158e50d3105f1dcbfa1a9eb3aaa98d256ec3)
(br 179 (k 8 17 0x1314a53330c14a80cb5395ba6225ab795dac54af669a622538f30d59a1cec9da22a1a930b13e25c7717998a6ab74ace61728eadc9b12998a574f27284a9e95e2ed64744d91e63ac44d6128ec1450d2b398489cc8da7906bf25977287094752bc1862d6e7326c25ddcde296accc51d4e5354cd2b27294a6a25e579b266959294d52bcd8cd83438b926c4650e4d8f25fcc50928a8ea62aaccd2b3d869996771fc4725cc72222ed312f4918c8a52e6028718e404bd4650e6f17298822a8d4b4dd2a57e6aa948aae6027b9d92932d3b56426a5ea1e762f6b22757e5952b4ac64568969fca92de028cc149d931a4a570961861ab33b2e5110b99dab719253432765f686accb6175f) (br 183 (k 7 17 0xc342d2316ab4b1a4797ecba564ac7f2576943e1c1315556991a6abed0d5b3ecee4751ecb99743ddc9992b2065ec963a166bf52e6231a5dd8d4348d4b849052152d61adc2dcbd305623d91d4aa0a5f88ecad7b27d0e4259e62d7750e76a70659869f2768733d0bc388289dd0c8d34d3ed191659a5cfbbb92b2ca88ddc92b472342d6e13e59af73b5dd4f4f) (br 187 (k 7 12 0x10930d1d262919193ee66872629d9253eccbcc50f4b24a197434e51191a669da5484a0688a62294b94ecc38093348df6b113b29cb71de864ee022765bb0e3305252999654a53331c662e51d3598f40cc7a58a1c2d294cd1592882cec9da22c32e60240c91d64afa874b486624c42e46b24299a1d6ebd16e43a66a140c94a4c57d895b54363c8df74f) (br 191 (k 7 13 0x42b0d2319627c632ce76b187b4d93b1f74b4ad0e256c311695a1cae4ec95b0c9b186bf23292a56873be1c91843a7ca195cc333c4f99e6192333cc32bd7d0bc3d3c4fa8612a82b0658a7ebe426164259ecba9c53d3b47509232809f6871f6b11f684a3b052febec7) (br 195 (k 8 17 0x49552405a614a5cc06da27d8f404cf4a6873b286c32dc4c5414956eb69a620b7965d29a1c8c9ca522de862e54392c2c618c394972142aa94f4f6ee764242f284d67173b4764a18e5ad2caddd453d4b5ba76bf15b80d66624a5234c4a597f3b263978c85a962aca96a2a5d9709782a964723c5ab86b4983a296330d6e77105254b14f8b959a9c9d962c72065992e53a7663afe8629e419314dadc31a9c98a4a9cab687272399ec21d6f237d8bf2c498a3a4a9862225ed3cc3ba8a1c2706b716acfd2e575f) (br 199 (k 8 14 0x136b5987595d50552c99933a1943a2edcd3a97af2629aab6a6a8a1ccc325e86a5afc399764f9664db3625929415a7b598667a174f12b4c485618f685a461063d92d090f69b18b5f9cc42b0d6e2fd2140cb34ac859314cd66bd94b95ade9e12b40d6f5f186cf48d0f970bddad6e61adaa1a76187439194153d3b1f63ee9e47a1c43e9c8e9013ed0e9d9313ef4f4b2228096e46a16b120305296a1a9e9dafebec7) (br 203 (k 7 14 0x98a72a4a5a95adc4c566439162dd8ea1c8c61b3c5bc2c52cc35b84da3ab71eccf818c35a5160c35bd2cb1958cb1664d8bf39986b717e7b33c61b16458972342cee514914cd030c358b3ec18c367e972b22d0e2dccf30d0b16e67a1661ac461a128ea5b05119438f6a7afd8e1ec87414bf42d4f5f) (k 8 17 0x105bd886a7b16254b14153e56d3b3d97f5f109afb3d8324a8cc2c50d5bdb9014ac95db47da0295e24a4b3a5edeed667a1623a8490958a0a7312b18ef681a1c84a6c52d3e4396b95d3c53e9296b0c5ca628e91d3ca0a849331313bd6d034ad0e56cfb50daf4d85aa672b50ec6336b5cac4f2cc4a9629fa78a7d2482cb587b7087ac97e58a96849258e8b152e625252d61884a8a5150f59286a2a9eb1233052b695ac661a9ebfdbf1ebeb704705c2d656dbaf659986bf3365d50552cc66192941515b599e36eb327e4685d3d6e970fb4c57b5b892db47f50e4667a7612d7da4a9cdb49b33d3bd395b6350b40498a3a9dd2c42d01acdd48ee0c50a967d8fb4054b5d69e2854fdb91975d4b60d7547a1c5a9f621cc347b5e33cc314259adc8da794e1dca7d3ac48e8c380a33051194ed0e3dafebec7)))))))))))))
(br 103
(br 132
(br 155 (br 80 (k 8 18 0xcb1c4990b75fa42828f34f4ed271ba1fd454cd2131c9a1164dcb8515642d8fe3b2a4c6374f216e37932ad1928d242ddaaa1c939352972734c5fb150e3729e1ba769385f952ad1d464c745b99231a34b7952dd43904458a95196e132ad1d431672a79129d1625397f1d16e53952dd4392ca597e4ed4690a0a0d218c8a4cab42fd8b1d15add2350e5509cd85313774224e9dafd5926aa2c16be2aa9ac14da3763a999327d115569926294b549455b9629b2222751556c8d5690a91) (k 8 14 0x105374629bac312e8ad8c568b537581186f26293552e623156349125aca42828c52b585564d5a486956ee68517151696215625f955524c5ac9454d53190cec5255a2c6f2264a9aa8bf3e85689d54afc5fac4a4d2e622b43f4a35faa41fb875152eb10fe996285fb14a9355a664856a8ca6d2d216ec442a4d5242b5bc89aa428ade44d56a9215256de437561205054855a4c96a89456aa3245353b448c2bf52d21988dd30cad2dcc92d58acb)) (br 152 (k 7 12 0x1411879dd554b17ec89b65d68290a974f2aac8b0e58a42a58add2d21a7ddc52e829d86daf74152e9f6f0db6594150a929d98e2d45bab6cbb0ebf2c4add2e9f5f2829d921618c8aeb5534cbad04b1484b7ab6277134ba7d5c4fe82a69114fca1af86f2aebf4ad3f53c50d7db61425ad7d625c4a6abf5b4a69727) (k 8 16 0xd318a469a6970d2d99394ccfea2adca708daa8aaa3a42d9503445ba10ea144503629034455b4707f0ddb734c5b5b94e2851140e8f5f252aca2299a2a52d55a28c59ad5ca595729cafddc96314abb4e53afd4ba79873f27207fb6a0653d9682505bb2727eb7ab29a9974fc7729cc7193775be7637453d3e0648490b7448a42c92fd962147713fb0b22b8922cbaf92b4cc5f8816d96290cfeae2fd574ecd33754b9389752cdd34caaa973b13bb890255642692beaaa962c5a6850add849164696aaa4cad902909a658e068f2514134c972fd0e282b755ca0a966dabe8728e53aae4ba79472f8b7488dd2cb4152e4e49d4f9f9862c49155451d55589aad317e31562b0ad448b764b49)))
(br 97
(br 130 (k 6 14 0x12b31c51563b2a828e9192a6b22a519b5a6b370a731ca4a5a65cdefa2f477214cb4b4724dc960aadf66e95d3f424dc855252dac937b5a6b5f07d4d55550e6f57232a4aaa525552a6b2a7a3b3f) (br 95 (k 7 14 0x80a878728625a6721d1659a5652c97b5a7757256a7286a4858ac238c95497e9255752d18b455b4afa9262cee322a6034713a4b8a9aba8e276b5354bd2a49d29e322b4a78acfc1528b4fd47a590114f8372ca3e9c812a6822d4a9293478c9491b51d9688b53da313d2bcd85b55c4e95253af535af8b324ba34fe77271525e94e6a9962d68caab4915d1d0f65895ac512e3f98aa9888c58a854acd315560337) (k 8 15 0x4aa43370f29692abaaa423ac54c49d88a0223d3196ac40fa3f696a90fac126e6aa7c54a9c4e94b5497a4dd8ab33c84b8caa927cb34a879256ea2f6422f4b337c643f68e9f91956c3b4064e9b9274df0640519ba88ca034729653d2f5718a4495b3f4de42196974b465cdc65d1c4ba6e379dd2724d2a3145ea3d62b512e1267910e24536479264aab4c5136bd15a4a92eb5a58ad254c52d49d29c9712f57203374fe420ee7316c0ad324d8774aa2c61d9d256224dd3f3ba5a972d44c622a2a7562dd)))
(br 142
(k 8 16 0x26650e0a296b75f5114d62b37266aea2a82a6c444fd5766e444c13e8d328532143379996ac504dd0d4e4dc7d4be664854b4bc96a429cd0e9e1974f50d794ce0a51e06dd12d415955396aaeabe9f841542a719d509362848926f82bca7e7ed3c5e60a7ed74c52d66f490a2a42a1224dd314991f69e10ea13754e3056a584dd9981165aa8489376934f1624c96b794cd232b266a58bf52e9e53e5e3143ead52d7e94f4b53f81cc42c57e26e915a8b1698bbadca707d21cc9af8b136dbb272de4bd3e0725)
(br 147
(br 77
(k 7 15 0x404516027d1a7251bc7ea2ca724a4dc6d3e8de284d34ca9e112c72cd0e2a4b31ad161cc8b225252174f2092561c611bcc8aca39d048b2788b2654f2ed2c304c93795f3146d3e9164dd3218c9342d47a794e790935998a6096e5694e9512529c8b968dd8897a69942b1)
(br 62
(k 8 18 0x4052526e95ab61788e5397ba78c9479fb5f1929b9a64b95c64b141b89222cb64c53753d8e12eb72b4da2b5fb4b2be31cae628c74ac8ba5e0c6298e1433717d6e2855a1192dadcad53966db262ada9e376032f17a4a9264b93a5082d9173762d4f6db4627649b6c4e2773756d4f4c6f657d3b4955b53c6da9f318188b34d6615a608f626e05c31e48f95afc498933582ca62a59bb5f22aaea5298e2c6ea526d5f903284854a95f10480a54bf1ada1ac8c930495182a11034de6295ab44cb74856d95928b3156d4f4065e91)
(br 57
(k 7 14 0x1190b15392a2a5664458a478262a4991e48b304923148f2dd143591e629b48c88b6e90336c8b2cd7e11258cc4c54bbf42988924c95308de599327f0d63746d21d1e59ab615981a3c459ac858c69da8eb39289f90e566068f0f66dacc6b8c9114ec8511ca597e6dac6b39b8baac4bf1674b10b59a18872154b1ac88a52b12069f93fafafc24d19538dd405035a901465172f10324d6a224de45b6e6291)
(br 52 (k 7 12 0x9d5f98e6097a0c54f5b9bc5092a4e9668b1fa948b728632b515f1b57e2d52b25264a786223a726085692a509acd324cb3378b3304972f49d0f2bca8516116ada569ba9f4b1428c966db4bd3217e5e9ad3131431a3c47ace4a87) (br 47 (k 6 12 0x95274549665895b250932fe4a451666f0b64993a8b08534e6247966a70b61890a49a6411eb529c47a2c5996c538de3196864a2c6f0c499888bf262db14f98cbe062d4a5afcc934c6f498a72650a91) (br 42 (k 7 14 0x36c951264b96e589bc568722fcb38186ac04dd464b69d97a50926b508f549424a901255628b2064aa76429272524a56a644b9529c8319675f62c9ba335d36c6d378972c442a85161670311e57cdb59cb53b24e4a34ca14653287) (br 37 (k 7 14 0x14f0bf5091e23cbf4a9bc324535495b2513950a2c5154247a645091e69a9c238623083256e630de8f1ae9e4986331cd324d4e17e64aa4b129c23e9ea14588524c6e9928911c6ed3e4a206318d61426333a3cd31428b31c18e7b47adca71125f94e935a93291) (br 32 (k 7 12 0x951424a8a14b9bc4a96650a2c2d89e5987b1c5163690a609a6a723280a64216f217afd406624ed8b2508e304bd2dc6eac4de53d16286479426334cb322d4e37532534ad304d528b034ecbd232baa856a0dd5691eb10854796e45d2c81a76bf0b242a564a91) (br 27 (k 7 14 0xc52ccbd2ae63a028ca845b9623054e59d144ad3736cde298ad2ce4a285162848f2ccd33f54e29d4140525a2d6457cdb378a62cd1692845a74d32154f310dd5e8b323c8e2625096c8f2cc935384991ec12fc47af45ea7418cd3a797e478f6b716e5f91eb1378c12f4b32c516404fd2073120298ca42e91e5b983195a85a9ba649a6b13069dafc8190a95928ad2c4db4bd3291) (br 22 (k 7 12 0x17ab31ac3c8c647a8492b157911e62d4231d66286f262db4478b22f5662f58abc90b95166bc98a5095d504c55e525a2e04508d647a4a2848f3f6f262d64274b3458db3786d96c4f1fa8b214d353a4b310ad25c69add2537925174c2284c712ab725a5e9428f15a47acd6a23d322b258a5e6336c43acd4e44437c0c478d65996cbd29e5aa851691) (k 8 17 0x18a3191e5b15a47b1c62bf431d1ebc849a2cd331c7f59880d048b13a45982a72648f5094114d4f4ad2522d8b4513a0c669d7c935dcdb378a12cd1625a6ea82fd4064a1525b13c5ecf6389fa8b214d353cc43769e3f4d523c8e23c5e8da56a4c950c13755a9717a9d12a4797e698f6b70d6b137811c8f2d91981942634ec8516263b4cb315a935386eaa4952746e92ab108fa7912a1163790b68194249a9c1446bb28dda7d05160ad35683013f44997a50a073108d8095a9892b290ba1751eba93150571255fa28583195a83791653a1c566063250a23d7a9dac445a7e59a0649a76bf286564bf81a7629d0a9592845926b329c97a0658a3d3291)))))))))))
(br 152 (br 67 (k 7 13 0x13b366499039dd3da766c54a664594edb28253e0ca0ae64858331490cccdb9bddc34d4bbb89b9d9494cca4a325c4a7465b699a466f6f0972a5b658b065beb24d8a925d4b2969ba7d7cc191944766b1a764cca722e9f571961a76f0af0353840cfda4a9d1957ebaa7893325172f) (k 8 16 0xb75254336c99a97112b236eee5dd6b446c61fe766abf5191595045fc454b5bb12a193b6987f3544ea9cb716e94a5dfa5dd871b6a781d3c5647f51571b18b1bba765dc852c54b31e9f5f0fd4655f36e765658952cd350c536f258a5252d3afd0977ea8711162ac8fda5a8669c0e9f5726e8c977aeaeab2933aa87729cc70ad3f5b63cddc196b71dca7c594bb88726a9ce821a6bdd069e1fd0316a69bf4aac64c79d84eebebf2bb4b34c5ec66533f14ea786dd74faa29162c44495ab534c5a95a54962c1b75fa29ca9296a0adcd31a729818dd6256d5360255457d3736eef5d8ccbc4946fa5a825099229e3218e9fa92a71f5251fa80d64506b2929acb18a7497060df59c7959bb8ba35e4450a8ab8ac41fb6b45a4b4b4866e223375d5012c54baf85494e7916eb14869e9b)) (k 6 11 0x24aaea678f125a59c57514924ac5ac96229e42121c3ade63a644d6aa5998b25a5cdc5cd6f0df8f9b92557696bad7c4fa96c79435992163d3c809426487725cc729e333f))))))
(br 99
(br 151
(k 8 16 0x10b21ca09418a9555648ad04992d5338ccec46677490b4d54d35062a7eab74f037afb02a5a170110a575292465a94f2d6b62d4dd94bf54a0c257646c8d056b29e225554d80cc457535adb06858a0d3e2a5dd632f487115a0a662ed6b3b8c95d2d5291163794e2de9e466525abf6622d78164d1514fc0a2ab742d1980ae4538a788859cb356cc5a4ab256e622b6a59f94956cc5a3d7632644fd147aeada8ac66824469e143412fcdd0b3db545a7ae2526832d161a0c560327172525fa888b98a9234a51198a671d)
(br 147
(br 95 (k 7 18 0x5ed1c2f54a3f01ddf6a0a12a52c4f6494662c496a783d95afb17b4f918fb52c5063280d1dcf6ff06872323eeb692a9e1f6872e43ecf6a5324bd91d7c528912e4599a6a59184b172529a7235e8f6649bc2f4dedf87e4c5194392552c43a52c8c668e0fc8728280a1347c1a4c2928ca94bd2c4f6295252c5824943dd0d5b3b0a5314b52c5fa212a5494a72c4f6284b90b58ca95252c58221d154455adb) (br 109 (k 7 13 0x129a1a77192825e4a19b98b314be4dd8b17e92365652ca6f4a6621f4c54c64a1f4a131531213671f93114e92cdc9e504b2a5331494ff5f1432169250d09509b29d89dc65273f24a4251d26ea4d952951dfa284c530c56cc484d0e234f) (br 88 (k 7 17 0x1f650a6371514c1085c9501599f69898a5f296bb9263ecc961a164c545919254c59b4b4a290e6194b01af82b5017d9065a992c324c92c2efe8f262929262de8680cfc31976599062951e1011450e7ecc52d4a54547509294a2ae6464992956d5f6187da1c23df66496ac348c935d68f4f) (br 67 (k 8 15 0x20298d9cb3dcccda46b3e2c42eb337092d1c98c8e96b9841d644ca4a84d6dd333691e2d732e775af93157509b3a3c509f63eeb2c8aeab390130cada4a61d2d751869342d6747dfc91925585494053148d5b3ec52992ad9f7592b775af92542d593253bbf97c61a02ada7244a1691a7630d093eeceba8be3ecb324b3b24c6ea4b0bbf9fc8aab618d9363d9ba597357d9352e461935eeb240736c7adc99c892625a5ed7c2f1ba8f1fd8628261a235948eea2b6fb4068e30c4b5d326e928eab298c8ecf4f) (k 8 18 0x13b0de8591eb753c34723a58c348d0b9fa764ecfe634a524a8493f13d7761d6cadd1d3b42c465314ed01c5837b0df74baf827b0d3b42c42e7e278be42d1f4bbf94b2972317ab8d1e9e654afc9430ebebfa7efb53c91b1ea390951c8c95ac6b0d01afa169dd673e42d474a485cfc85dfc859875f53caf8de858f631902469263a99359c88c324ca13150b05b9935942cbf5f143aeb46a095d29d41ac98684cfc32471618f69192685a3f063ecaca3c80ab33f131acb3680d7d4fba86f27ec30bc4f20285a3da33ec61a7e1fc4f23d011bebe1bd3f91a169dd644055991d3ece79)))))
(br 155
(br 95
(k 8 17 0xc7825d4a64abb79456be2ba629ecad32c832ba92a8d3f3b2be25d3912eaea973b4fd8c699969dd3c6049f12d655754b9ddac13e8cc554b9dad66f19f2fb66658cba783da5d4b9dd1c658663d8a7ae44e692889b3092731da39154e44e61347c19091bd4149432612a0a4b1522a829835d2334b9da1c659824ecafd3eba53c40531afb8eb3a9f5dc9856278a55b54f4762a444a132cafa0b4f4ec888ee7b4b99f9cc8c4392227c7b29e8752972db)
(br 159
(k 7 16 0xcb0c09b26592cc24bd146d97a629ba92c745196e6dcc451996b99b30922a6da468593136509bb97c6bca2a637772d8f13284e0d9f0f282a7c4cc771f946b5d7c5f5b905515219183660a5192f095154b85a6c8aa92475774c50a2c5b2414b15eb0c5560a58ab2416d6a5a466d9874f)
(br 167
(br 63 (br 144 (k 4 7 0x27661e04c093e61a7662a1539) (k 6 19 0x202b69fb5d60499ad7391ac8eaca2c2409231d2670927c66d335b8cebe57f1e10e19d7d8612cc3b5945918a52b51a48d6b4da762beb94758f26c4b6bec35ad3bbd915576da5ad3b48dfb05)) (br 55 (k 6 13 0x51d3b52d1536ca5acaa3a2a31eb58d70567cdb52f2e10536f2f5d4e515d9adc23a32e8eb763e0a61ad69d9b77b03ea029692da2ade0a0d260adeb22ddb75f0b7b5945576469d9b6414b14868efd) (br 39 (k 6 15 0x48c5e962b719b48d8fac9593f53e1a6b69fb59a3a1c7ecec4f9237e821536659664f92f5f13635e3d235ad6f0528e9da73212774b16e262a57e98adb) (br 23 (k 5 11 0x11591b1eb5a8e456776d097574854fa96fd0c6b5a777b36c556dac3) (k 7 19 0x91052ada7ed75936053943939cf8b73f4ba359314253b3cd64d9b3631aee918215365bd7c65d1c8ec8c91bf53e1a6770507ea7f02c989f42a73212764fd2c4c501529225cb6c456da36ef625c8327c9bafb0c828c61990e58865a7e8eb5a9625d055754b456760b14fd6505486462e5b657d861f)))))
(br 63
(br 144 (k 4 7 0xb730c61a3a8564c974e45e7037f) (br 130 (br 191 (k 5 9 0x9b0992b6beb6a6a8cb0c5753984c2c187025850a555414b62b3b) (k 7 19 0x1f519405150f44f64c854e42e47d16ea14642b0f44f2b7024756325f263f54dae9354ed1d429493653b4762a555492b5599ca5a51563216035f2122f9091ed362135fb18853652d61a3baf0991c4ad6193642a7648c9b21cbccecc33ed3f8f)) (k 7 15 0x17aae9844f25c5e98696ce59f18642d335e55b6ac65a464fa1661ddc4e736c9d9c4289ec9a728ae7c5753925eb3911419c8fb2787d264c34b90a8ae0ebe09facb3e27d875f48d3b60d15c7a1c21eb256586b5a1610e9760d159ddfc438aeb3f599d96e6b)))
(br 55 (k 8 18 0x32d7317d6310a8a96aa5cecc3193a3a668088932d77184972150e9c9452b260a8b7758cacb0d3b67d621426590a4ba735951a2a3ec4e73691a17772d6429094c6ba4662b3b10b2f56243b0ece28b7767c4e68a4fd8c4bb4a42a2aaecec4295ac30d93eb0aacc251d828c32028590a8aae5b75f04b20a5f0bcd6496c156f6336c5eb0ebfaf28a98a466d8a32c55936e766059342515cf9150f65ba5ca56191917c518f641cec8294a3cb0d3f8f32284ada28cb1215155667622b3b858872c505618c36d85a92292a3a84cec0d63da5c8552e776330d3f7f) (br 191 (k 7 15 0x1198294358b0d0b16aaccec619229d97262b6c574db4557285b3e2e6ee5150b4d9835ac9bb1842abe9b67d6324b77356c7dacdb8e8aed5d4326c43ac75f197775ac6cd1e124957942c5c95a5a94a5976e9720b1552c859d87d50cfb61a7c1f884ac64da7ebeb584952e42a2aa5a7e762973b859b64f) (br 175 (k 8 18 0x7a6320c971ec216b2264863ed5d3d99b56d9359d6330ca6215154e73e30cb9c896730f06870a60c28aa84fb5caaa276a1a489d569158ca03051064b90e298f6db1064b8f69d90e58ca6a311d4ed4a365398497248ac458a0a1586a2990536d32608b70eeb128c96c14db4b8416b2c35dc7da6692c7461ab33120b3b14e36e4a974288eded736652d44549426724ec61ac69da5abbd649690a80a3305109abe46ba18adb8a97c294965ca76619364b90e10b1c5728730ca610a9b2128ec14c34ecb13189725b5d4e49c9745ba169da8c5aa7231706cfb22b112d5c871204fa809798cc149da624398a45572db2f8fc418a61728332c5c9f69891184a3ab194d0e424419b6a79d8631ec872025697253c15362149716e6493f5d4e45ba8c7dac6cfa76c1ac484a3a29e7705133529155cb6cbe4f) (br 215 (k 6 11 0x1ac8b17c83105ae90ba590a9b1164b8ce29906c30964259688936b18be58f8e6192321515d5aaf9f) (k 8 19 0x32c6b22c5f20c5192e184b535864a8cb1484f641cec18b4517265c2531d99b65ee7669a1c2d685a774b308a4a7665986ba20b5d52c9e42a6c8290e3cad652b0c7d94a61850a9c3d96e4c88288c25253ecc31867dd2c6d96d56d5590a2261aae3ecc3a5e94c2414b11f68752cc3c98a73ed4b278c5495314ecc3428b73150b32d739c92530c51c262b9f0be52cd64188598a8c96a6b1ec839d882d74a3a1680d2c854d909474849333b36d0e26cb742d860f6a72b709494fb30c88ab6406ef4b2b6b98c342e97931f6a593c989f63ed868523b154e73fbf)))))))))
(br 167 (k 7 14 0xaaa832152cb141482b0c84a0282b6c4a515a1a924564a4954180c8c99a2a82cec94a828eaba594aaced5d84a7223a5fb74c58885caaa6ecb5095048297e6cca53325b397d92d50491a731d424c3a48b926d1d4264a30225e5a4b521b2ae49696ab2a222b4b95b8e24db0e0347) (br 171 (k 8 14 0xbeb929c2c2929f74550cbf5f0cfaeeb94fdfc67d0e4d716516c6bf266928a74f85aa4b195f8bfa1cec3ed62404fba58a74fb0c4b632809013ecafa4215c64a1b467d85ec96ff5928aa1a6b6d61a3c9aacab6891e064aa49f6495493eebb09286a482f984972ee8a3175f16eb5ddc9336e623ec4ba2a5f29a8ae7e124653113e9720a6dd7498a1482aed1561915244c324abc94149702428b98a976489052ed1555587192325dcc6773f) (br 175 (k 8 18 0xc34ed1d4c4a5b064c49dc65b6829f45e531293676bd5b8c8a1525237dd641969f23a5caecbe27d8628d374305f4f89f3d86c97db649676bf28a36e63010adcb4bd618c33f6764da3a84850c24b3ab24257e6dcec51a6c25a2797ab15c95a6eb0e861fa84d64bf36cb1ab259e764d8b161d0e92139244c1a4a465ea5299a8692c74b29b34512528739576925255db2891aedb30929658b0df6564a2e2c4968b6d125a2e7c96972b6a6d6314359cbb26db7538bb5aa4a99cecac8bd4b53ba585397c9f23db6c38c8cf8b94dac745149b1b0e0347) (br 179 (k 7 12 0x5154950d1d4244ce32a4aaa2b71d514c37da029f1338c9f680dfc42496439195ad559dafc61a1228f4513ebc94b2ed6a99cec5567651692c34c6324cc91a6c91a32c3a189b5dc526b2c3515f64cc52a53454c6033f) (br 187 (k 7 14 0xc7d0da356cfb0bd5ca3a84987af29c2b38f61a128ea3c30d598ca4a34e0227cc37d94316cfb2f9452e5094753b37dfc84a2a2e655647095151da18c3061d2d7536d05aaac33b566322aaace0d2917a61a7694c64a0c26624253130df62e45bcc6033f) (k 8 16 0x4956d584c5555494044671e91d0c62d6c6c90afb05f5ca3a49612444bd24d87af232698857da9c8caaa7d84b533ace3d862b26da0a6ed24c54963a2878f496128f1338ca02494fb25d722c55961861bed258e8fb4961249492d2e7621cacb0c9d9869f37dfc6985ea53195855540525a28fb50e3a4d52948d2550e122aa91c25050db4b9762ed6a92c6676bf1f657492a44bba2a128ea6262cb9a97232466c90ad9b4e9f1a76d8f6d9b0e4fe0c429b2d990947646b72128ed1c84c2cbe3eca3097828972ee4251d14a1a4b09475314d8324dda1d25053ecacc64909626dcc5863f4aa9595554a2d533348ac89a972145cd2d153e9554896d5556162d734d97955587191837e9558ccc6773f)))))))))
(br 95
(br 151
(br 92 (k 7 12 0x22aada8f4f2c6a7dacb520b410fd5253b5094f4eeaab3cdc5e90ec5955505159d94193c649389d2c56e9486dd7465cd632a78dd22c94b55fb310db32d6e54a3293c043d9765192727d194d4b76a982548a7adc7b28da6fb) (br 142 (k 6 11 0x4dc8737422b37a7aba2996ac514e4388753e6f4914eaea9e2edfa81cc4b08fa1c4b1585851f49564a626098afb) (k 8 16 0x2d46f1f4b10ea94a9caaa9a90a8aaecdc2d47d5baae459f65bd9340ca953e2caf8ea2df1655e525f13a549ba3f5032a4b1458de6056f5745bf6649c0ca9539456cdf62dea2aaea595281d04fbc5a1c1bafd4055f4668240d575aaba4ded76315f80d3c28539a4a524a98a569494893f1bb4d116b3a1c539165a9f78316ed09026dca4a7d6e6222b41262a73ecb58c8d9262d54560208331494a46baa2a6b31262a0a7f193ec9c80a9a8ca4f3b0b73f57a9b8ea4de8aa39010a73a97b31c59471473ecea82e2cbe4c43fac8a152454c04aaa8a7e93740d4e504de3ecc432cdd46465a8481a9c4e9f46f98d749893169ab264bed0e155afc044d682ae937b5cc6c628b011fa69d1d5b4569e1aa5092a60d24c92b43ed35b7a52adcc4ab8db7ea5a8ac6457c75a29828ac064e1cd3728c7f34c5aaa49b94e8aa831949e76a5)))
(br 147
(br 109
(br 157 (k 5 7 0xfd4722a29e22609ab370ad439aa52e2a84c9452c596a925609bb19) (br 148 (k 5 6 0xc5584dd40c6c92681cc48195d316926e9455765b19) (br 58 (k 7 15 0x18692bf51147488a97a722a88a1c929726f2caa6a2237e1c7e8f6dd07e43a4b2d0871beb31922a4c539495152e69a5752530cb94566a574bc8fb4f88d7c509865aa9f230b8a872d58462d245aa863347) (br 166 (k 6 13 0x3b9b2c317c912e4408fc1fb37b7a9e8716fa094359e6ea59bc269fa9f8c196fbdcdd254ad6353d0e4dcdfb326e4c6965be5ba7166629865c8a72d4c32e65616f3fbf54598a4b5f21347) (k 8 18 0x12b49450919c4a624aedea525a6cb0c8ca2a81ae44dd192133557515af95948d1d16a2bb314961228572365875f23ba7c1884a4b5f4668e512de2aea5d06ca8a957dca3a9a9412e589282989411ba6a5cb136526f1508b29cc35e736cfb56b19591fdab4e55758e564c4a0c6539c5dbebe47509495394c4dd4653529e61af28a8c34e6df5fd393133f2b62ca08fa5387ed055952d3995d7ca59b292dfc4b59951539afcdcbcdec65d5f4ae825066e9ca968eab24e6ff631415653995a321434129e6f6f1863ea72aea13670f6b3840d2e50d04a79b9414c64b57c18abab2b3abeaecdd4926f4f4664655d2d12d3e98a59c9429d429295d5959762e5a2ccc5a4c668e87)))))
(br 157 (k 7 13 0x4656a5d5ad60e821f54353a4a5046acdd25849ec324d33790359c7ea3a4c504a79b8a7a48b6a2b418c8d592a1c80a320fc1f19c27067b38ec4f0c51ddec238ee0f89e3990e33accf6405194947d50daa14ba498aafacd67292a1a4a4f56a7ec3) (br 145 (k 8 17 0x59d7b22c22aa2afb4947586609a6648b52630953c4b1bc6cb0ebe3648d24d1d424c91b288d7f2a5119227e7bafe0c589aa379266fc6f51ca4a5a6cd7d867505b9264eb54d9324dd488fb5c8c9528569528b1520f9dc271fa6a8dc431b25493c23c834e95a5487e670deaf9527f61af43750146452963a538823d8671dd837abec3295095995f5247dcb4619a660a4ef3291f6378ad2a45b952976197653f462de3ee9f671394130d0928261cdc5698afb4051924d661ba4eaf4931fac330460b25163ec3d9fa60a2cd32ecee87) (br 175 (br 97 (k 7 14 0x2cca6cac3ee62a094548a0216259a5cb51fc8b3b8516f4b923a5b9fa772dd24a5b06404459de9381131404459fa77a4d94438fe458b32d873094d23f69a3f5194047e53e532d06a9629d2b4a72a6b22a4a7a387b2b49d23d4abd16e5992a5a9625487f314bd2c4a92cc771ec8323c952793135443adc4a9ecb6d9) (k 8 17 0x8b2ec4586cb3040c772e4a21dd0343a52730d8972561da7e818ee1b41966b703623c294b69587669a06831dc4b98a47a9e735b8fc5988733677191958b5b3ab61f4a49726ec252502c4792e2b1b9595d43b13d67a79cc7dacc835b8cc529a6109494b7d6c3f6be56234871d887818ee424dd34ca79f9cc1ccd3958c51d8c53ba7e81a0d6e4b08723c77087398cc0320cb35b835f2b4fce610c7741adc966f09155e562af2bdb862cad5b62ef62ed660be37cac271f637d9cb317b3f1b26296c6c9822b076dba7e3b90c4e4fe4f152528bd5091e0ecb34394e731669fb4c424b54958bc3a5d6e7b)) (br 91 (k 7 15 0xeeb391e7ea7e2a47f4d12d365afb3b46bda7f2906296c831ec3b04eceb7b6ed1b3e958ee8717a9490e1f6a1d34bd4a56616d570bd92a92808431cede7753f465bcfd55c376eaa5af583536560d649bed4317ac1caef62f54d4a67f47) (k 8 16 0x5347b22252926bd3421dcad52ca452858a5ca9294a73d88b4ad677e8a76a91e3f0ce4b84e9524b8ff675bdb7138731eca925c7f958c5458ee8708f364ea3f511a6869204408d32d3665223c6729d7a15a8b102a727e97018b89d54d2ae6cca46a95a4796253af5261028b0694585629a3c972522b57a6991e931389723c4d4eaa6a52931987e0ce1791e23a2c73152529dd3f29c2f54d958a4b54c13667e459a693258b329c4594e5b1dc568b5538c3304c94584791ce669a4cde3252d4649fb4c19d669f8bd4a682649ba1b51d534acaf5299694931632c33d8315171953c274975d5aa4591efb404bd89ccd8ad3f4c5498f66187ea2c912a4d35e95917fa2d856fc1a9b2b1f63564a8488b6182ea728b10cd32eefe2ec48a2ede770d91dcf625d8649acd0f47))))))
(br 163
(k 8 15 0x1b324a57cafa9359d98872fae45c90e92e7c7e8509675fa2d8c828a9404d35cd3c4963238aaa549a65bcd32a54b29d5d53d4b3b314afa863046597b612e4c5495fa2de9cd3d6b88c746e98a29b4f314c950825c8bc1abe8710e649cd4f5c469d36221eca32b4a537451b24a4b54a2abb230973d95a6aa1c6f9d85a5453037b53d3b3394f4ef0e730b322d3e438b89cc8712cd35bdbd4b6cc2425d8a5483ea865998a9718a1f6dc45e7c9dada2dd43ac99e322e2a6c44629533b366122a55580b0c908505795acb58c9f680e2e8a4842e57ac7996b2d14e646539232315f7456182d68a9aaf2aa922928cb61c6452c06761b249a923995f9dc942f8e661a532b8493b4163b3f)
(br 167
(k 8 17 0x2953130ca1af7570b9abaa5b2cd994a9a82adc53882edcc793149e9d575b9254c4bd3ed876b050997974b89f19cdb30da715eae5bc8c5498a69cec5ad2ecf8b329c9f20d9f1667f07fc793e4b20a8090557e136b5b84256f6b2b84f906359662564f2cebeb73784b27d0e22b1d20aafc2482a944fae6462bea916665b4cc548c6f9d8535faafcc53b31432b6f52dfa62c745bae5b62f6416d691adc2d6b7aadb422cff5f0b788b158737)
(br 171
(br 159 (k 7 14 0x262b70a75bae50924c5393e2bb1edb2125c8f6e3b66153099197c125c1abe33d752219d6a1224ed74fe2635dd29612c5091833b8d25e9b65b548af93e7724ccb0eb79256a4a3257d195ae63294b93513b095b62ac3186424c315f27c7161b164a59e62554b9296033b) (k 8 19 0x122db67e622e46cc7b6da9d6e0faa0b3f31516468715f98a8ab5d8c8c89f36d733b131af9056d8b529ca096a539ecb348c1ac834b966db9d86dad587cf93b2462e53b6da0b4129d0ea519f58cbe1dccb1a6a18d65098a9f2ce7629aae8c5b7a2b3b3d8b79673b56ed61a66c8c532cd34f94a64a1c2a55a4eaba6ecee466fd5f5ad6f0916a488b14d4b52450954a964ee2a06c9f1dc0d82e670ee2317c330ecb30a91c43b5ecf65332d2e27cb329c7b22265a5c5613b3557d193146e29c9d0916da1c8c9525b98a972189daa4b50d51c6be970c54b91521b6c13276bd8831debe3b0953daccb613a56cd51513e4ec6417b5f36cf66595aa915ac54585b90eb30cb43a2cb7901afcacfec3))
(br 175
(br 155 (br 97 (k 6 14 0xcb16e7729d3f053af4693d8538ee4b08c5714d967f09fb2cb34ecfedb8b7b78ac658fe03a7e4316e2ccee0f67729c52adc9d9f90e5b0ee0ba2c568dc38a5a4b56e2128c965311f59697) (k 8 19 0x6c98afd28cad1035cc6e3b92f6302fb9e3fa0b63258660d85ea7c27ede3fd8c3989e9723ab320ed6b716bb1896109d99cc4b4f8be571932c651dbcb34fd6e2f9bc25c4f398ee0a288a5a8289f5e9cc4fac64b5b8be7b1058494a5c8c1dbec616fb1dac1b12c5f5bf1c476f22e51d9284f9163797c7b84e7c2cc6f29cfe5bf8ecf92e19709294b9474430dd0311db7b4c9283784e7c2e68245a3a196a14c4c564e1292ac6974fa1c4b8ee5b9254273e0fee392e1bc257928b5d43c8c404a2a690ecf8aed14a721d9f52838953b72636f4fc92e7c875cb6c03b538eecf89f672ceb7b3f7b2ccf62cec7966819fd6f21292a5d0e3544c4c5b7a035959c84e7d3e14ea52e5b73b)) (k 7 12 0x9f1ed3b1523f8b6c31b24f8a52e53b2edb62325493ecb4ecbd17a9d07b32cfe7e952d961a9c4c4e62ee7659d3e918ae24b3b48cdb3d88f1dc5b2cec3b2e8cb2c8ca4b3b61a5c928cb5253184892d14564b148a5252cc482c7498a4aa6a5309398c3d14a0a6a94cc42d65698c744a65698c24c39966c8d932f4e5fc5846652cb1dd0536586b7))
(br 179 (k 8 17 0xa7306c316aaeb7e67c4d51915a87bf618fc84aba538dfde50113546543dfe0d8630f3e571bc34ca931612538ad2a4c546586870a1873bd9a70914ab5574c39da7c4d4b7a2a37d0e122946f5a856e0450f067913b4152ea561e3cb2ade9aa0aa6adcb1a762e56a4ed4e2ded0b1ab2af3112771940586db0acaab099d93bcf93b5a8670ce2b10c371963b9fc88a5d872314e848a5c65350913395d3f8b74be3d862a54b12e4e55d4ac773fb0eff6b1f62df16e398b47646414bd4a5192926c91956d7b6b61898a32c348cdbd393147509292aaa6e98a324c56e4fb0d23c19095cc5297261c6452c06773f) (br 183 (k 8 15 0x24d3b62c61a7c46492a63a727e76c1a9c4251d1b2c382a9a11dc5dad7ab702e69b415e4b1d76625295d8e8b71c4a93142a4c54f8fe1fd0e4c5433156f8361943314282874454d98b3e6187321cc38eb6f1e58c52a3a58e12b71b254a5a8897a62af6c3b599f2ba87294c31b4c506d43a0b09476460772ccf691e3d7b40c4b36c5655d52f42424b930e9230db68e8ad30ca362a7c84949576f68197b4b83b40cfe32da65254b5772e4646e2bb0930d1d3c86d1fd4a870e23f92136e868c9be7737) (br 191 (k 7 13 0x32c69cc9aaacb3b16bd38d3c65259da9c465259de1cb189f1ec8722b4114a378f6b54951d11d6353e378a93d9558ac26760acde565c0952a58de6dceed630254a2b3b919830ff351c4bc966a1aa4a1c6425cf656b158737) (br 155 (br 159 (k 5 11 0x9294f9f2e6bdc8c3156f6b084d3475212d9595052f706b5a46c3) (k 8 18 0xc7c8cb894dc7af6db05b8fed6ad89fa189f16e5a552ae92f6b14d57509b5dec9ad2c28a5a5caf62953f43c7888dac8c98b8f50d7b6d8ade3e46c314a223835ec3ad2d869197c5ca628eaf665ccbe3c33b0e5b8ff5b5ed8656e468719b50cc1ae2a0e5c4f1868ea838723a9ae9db60fed7631975cec633b0eb5a96454b5c64c512e37d0db61ff464d4d32971950c8c915a1e1d3e65c62e0e06287812a50332f4b14d58702aeab2a5ae62b28ce054bb5de48c9a701179a5c571f3b04be3d86b18a0d8d4352d8730d6b1864389f8f6d84566b635cd6b0c0a5d876cda7b1ae6b5b6da310f0316bbca2b8f9d8b5ab78f91f3c52a3a2e51d5a91d92963135aa8463e9636284fade9622c9fa1e0c52d431e4a5c1e3d861550a940ef34db48a940cb5b28a940ec37b2068ad8c315528adcc2cda74b9d92527709276acb0e479f)) (k 7 13 0x24cc7b6cbda962bb0c18f27f074932d86b5b1662d9763d6b213739de1c465863993e30ed662d975ce76a70e6c5905db898dcd7bd98c5d2f4e2e4a0b3e9aa533120b1d424a28c1d05354a6628ea138b26284b3fa7b5894c251d91923247292d74d2926cc1586b7)))))))))))
(br 147
(br 75 (k 8 14 0x58a449ba8efd2d44649ccad01b3861d9c60986db9b93113291acc959b67d314598df37162c1dccbf5f246859194aebe42c9aa8b5f3ef1e254db63f5e256d1a86db2f830cb3afb1e871ac30ebec7a566e7f0b296a91d2c84d9d2a256b9d7d4d18eb2222c3324c5588d657cc198d4d122509fa5aac567266de8f166b38d366cc5af65998cc3af99b52d4368c17ace462d459af7752f6c696a7ed668e2629ba4afd0fd51557b2937d5b42b7c4492a530b6dd3c988d66d87f162913f50ab9909504996bc8f53d42254b136e061ad273f07d4c5012249d2a58664823e5a9b9f6c3304d35886f06f5dcfe2cebe47a9e9fb0c9ba7f0b4a86ea6e8cb0c495aa3db243f8de2faedb6a7) (br 71 (k 8 18 0x60c698b16498c3054a0d94bebe5b439ec609a693087ac9674a962c324b0b0a7284a9212549442daf97a2a420d423eb24c1364c323250906c524661a568c919cdade66c7b30f1e5154dbba176712bafb3eb78afa9c7d5e4c363ecf832568c869a8519404ad30cc5acdd50e4249130c649863710cbb122d306cd7f22e9863cf92bb2a462ed0ba7a1c628c25d8c52d8a1295a64110e928c2849867d9456993c214b56289921d0b61976465a65d31e85a46a79ae961229d14e92a131522a245522856a52b4c475092d5a6528fedd2ecc131420cfb48cfe2189ec34a85ab0cc9304c53ec4893c4d9226296d03588599faa72d459d296998b03115699926098b1953c175394a4b309d8f13d03698b364982fb4065eb7) (br 67 (br 83 (k 8 16 0x2cea0ab33b30cdb51cac82db0c4b0e73b42ece30c85ba92b2cda6277674ad762ec4f6d8d322c5bd65754ed0b36cbf5f0fb1925d89e699bebf7f0de4053b2629dc646497a609872b1b78b2175baf8b3d7c40ece59cecc342e6e16618737466cec1aeb3b42c8cb6efe284bb1b296b0df67f2ea2599bb38bb325b6499868597536e8f4f15db996f34d29a0860ecf491315872244a5ab3d5d477d83fa6a6caaea3a72fbada9e306022ba7ed25311667ea2b414ee332f) (k 8 19 0x4242d9a67d2646997681bec136d5364c32d94b69976086c99b6599875f27377096d254bafc8d0bb38a6b27672c43f6f3592b2b3dbd4b9b8bb16c2cebed32f8db2be859b73752cbba1767df820296d9c7dd64dbafa174951492d354b51f3e0b6699775f69c5d5ec599cf1e6f0db0bb30c9942692a6a8b67af83ed45b3d7f1e5256730c95ace18df661d7c4e47359cb3af98685efc2cebebba16c1e7c30ebebbe3e6e7f256279666989b9f6b312d5766367918b3c7a1634c95ac47ed668e20cdd13db65d834da352ecf2363d4757cdb2ec5e36cd30db1d9364f1f859d7d2342cdb2f87dd6456567231a391d9d0b36cff4f1393e832522524dd314ff9174d234e4777d87da4639cc501466820911fd66fb59d1142d154069f2f)) (br 63 (k 8 15 0xc3324324dd5d6be9da545d4bd4ed866f5dc30d2b0b2becd861d7d9b5bece59f1e59eee85923145b3a4b5f67d8f123b3cff060a230cd54a85b5f27ebb8b33eca11aa95afa9e630fb619aa629734d0a14894a62af6b235adc418465154ad4a84906bb30ebe2e53b42cde374b532519bb94f5bca7adedd2925ca9e52485445ba92d7ca7a532d2524fd29456872325a98a8aa19039fc656e49b6c9d8f685818daa62992fb4049f923195b9b6459261727b3eca0a9e252b9244a57dadd664747dadd772f) (br 59 (k 7 16 0xdb42cd33042d9a65d9bc5d836cc32e4bd3796c4d986bb095488fa1f4f2d314e6d9cc354c52f4c32d895699762f176698e63f252284a21f97a4fafadc2c586858512f41f8be37d2cacd9c699866098ab107d2e4c313d8a50a542ecd3d18de279ad6f3f0a7529226a9726098a41926459b63ec7d8dea7598a5475772f) (br 55 (k 7 16 0x284992347d942285b60fad319d2a3590197a0c589725687936d2250a5e2be85944db1a6a0cfd2fa68db4be525e9ec184bb5d4c6b3a524c903264c1588d62d5033052a9b18657caf97a792322eebec31ec30ebf7728e934ed0bac8954ed772bea7c2ece30d7f0dd619a75f0f661d1c3ee8e932ea9fcec599430b588c3324b92d5032edb629298bed1919260a4498a9e809f4515f698a9e80ae51d97a9c8b) (k 8 17 0x1626d9865b2ec6d986732966b21681a4c4f06d986832d8d63990b6989f372be6da468590334c4d93e6faf07d424c31f669a4c5892a9b27d3c18cb6359b62f186b38324d52d97669d65bb2be9da164f17620c9342d3b27d9e7e24cc328630c7b24e627dcfd620c9419265b0c94193c8b2edb6a71365390b3ed7751c9b82c66e9b2e4c31b67324c7e36d0b51c4f53a9eb79f99c4dd4f6d95b122bd9fa8524c6db65731b7030994a64648d59a39b74f15949b66a3a1642e9e6de3c4fcc6a69326ddbd6e36c3ecc513695ac8b33ecc558895a7e8326e9620c46a6e7b29db6b7af97c4c96a17d292d662ada928090324d8f122b37d8911f64ca46b9b3831a4e9e0fb4153c5c922fb27849a22d30db27c650104f498f6fb182162934ed0b1ecdb5ca3a2f0db98a02b39f636cbe36cfa8e8fd4f2f)))))))
(br 151
(br 142 (k 6 11 0x36c9ba9f6116ac529eb5a665ab745169e9bd2440d6125549346c7a56dd6985cd2458b7592608a31763fa1c7d62bec56cc93754eb5a9e5aa0621cb7af443b25f63765331) (br 92 (k 8 16 0x56499aba7da9ab890132d23a2a1c69901a29f79528a5047348d4532d0f81266515f79f23253a567d92ba2e2c5e95a9a9faaea9ab886eb0b374ad01a2ddc32e6ea4a5680896d055d3eeb36d0bd8ca5680901a2d8c4b56631b464f9b656c82ca494c56564a442c84699aa60cb5f635465c14fb80d3c6d91927cc9538833260640ed6378bad7535129699b664c0e82354c5a78bbb4d4f48c9f1034e962c90bd52652d57d8d532e0331) (k 8 18 0x364b19bb0aa12ab6d1c4fb143492567db744b5812ed03659824a5ab0113a40c854888f4a469a32648c95a9f691258b51bc64becaa0915addd6b26afbcf86496a91b192944501a787d8b594a94be0c3412d464becd2214bd4a434cde648d5404c95a9193254e913981a6a5374db309aa63274a2b646ce5455ccb319b35f40480a9eaeaf5293e8cb27228595464c948a9c29523a0a526f1f4524c9c693a58a524a4de3ed74246034f0914e5aa6e992fb43cc4c5)))
(br 159 (k 8 16 0x13eb9475311bb0919340e8a57e3a9884cd064fd7c62c2e139f246475313392136e562315f42d92699b6515314750942f3e4b20a504452b4908cbd890332f2e22d157228a32d154fae5222aab2d6535988b949531455058e881b24d524a62ae66e9cccb848c9304db32c7f12a6587f5c81e18c3e424a50feb9538d33b92c8490932ce612d724154a3f118494995ca1298c0c98b64bf770aeade42a2b3329d25265721332357d6b0d54f98a4cece12425154163a2b2b5e0cbd5051d57e629b06dc1525455724154d8494b414db8ea634f0376128ea9f494c50a18a98a326ed24ee22a536b2a7a62852ba8a9deae5654b36d21658378863fb74c54c5b2c3) (br 167 (br 63 (k 6 13 0xbd31e61a468710e6b42c18d0b48d966a896b5485a46cb37572488cb364dd8e94a32d2d61c147ea164e6be4b51d374c3186cb2960a9518a17b6b5ca628496b618ace044fc788525d9368e4721) (k 8 19 0x42cb89cc3f521429594854b8894757e5a972ee2226ca1c99535054b5669599c48ca759af6c7a5757106214690ecbe294d6318cb364c9314c30d6b59637b42cce2e4c318697218c536cc325ce629aafc24a569a7c25db63186320c35a5d3e2f1a64394e2142c6c36da97114b52ecf826aaa7eacd2b33aae56d711365c986a5a16672da21a1661a466dabf9f55caca42a59b69714ad34f8fc599b62cc7d197711b669306de57d0b0d6d5304dd296c32564fb2cdb4b8db1876f09835936971586a8e66e98665a5d9f218db5ed0b0632e4b361a564acdb65a5d9f2d8b320cfd0a298db366ef630e5659b1e91a1c64a5482b1f9f2c4a3ad67ed64cbb1e7ed2d0b339bc57dad575715892351d0b4388ed652a1b26aace0a20b6b51e424150ba599b56d930ce4152f6b22ac0b364bad75f42f1e2b34d57e564c51d2e5b64f)) (br 79 (k 8 18 0x314414faaf90635996219a651c248e946910fea50fe41946b923a354d9525311c4ad3161218d05528c936cc525d725f0c58e8d3414db528bba628eb24db5c892972c9162c7abec52ee90b4e12732ae2792120d6b57cfe2e54623ab9b24db15f40e12c53984ca0b09474a50785192a589b75f414629b6992fd8c1b5212d5061dade378c60cb31d6436496658561987d3184b0ce867d967052ee918b3b7b1f213f8829fc86306a598c9936d4d15b050f259e3cce12edb4846cc14e6c320a5389092a58a444aa14b53385ea448ea149e324b9314e69b) (br 63 (br 199 (k 5 12 0x19687acace4251d4c5f63790539882d6597294872ce7961d7c364778292a90dacacc2ca1a4377) (k 8 16 0x4c563564132d0a6705849469893929a5eb1533aca3b7711d82a62ac8964c509bb882e8cb3b1983565876b1095651d4395d39ace61c8c354c9d9ace2f986bb8598eec3acc2c3ee061aa65ae45047721d66a2b0c659426c8ee08731ac63defcfb81c2459a571d828618e69ce6c647365af4ec98e69cd8c699b23652d6194a55d2d32d728ecac3ecc5848fb5cc0eb233642579c1a477719b60d23bb9cc254793ba56c3b3d7c84af2aea561be0628ccb40ede0cb848d932e3b0556567484e6207772f91d109294b34760a474b3acd7ec61224b5114ad64375b296c1462a3a4cc8587af0d9594bd0ed7b2cd03bbace4953950d3118b594764623aa2ac7050cb439333998767105254a359f36414c3b1acc21ca3415671be125cc0ebe30e179f)) (br 39 (k 6 12 0xc93ecd325cb1123aca54a31f69894f8321252a3a6e9b30536c8e94a8496b98967414db10359cdbcda1c134aebe0cb28ebe6da1687258bd47531326a1ad625d7d3640c3da0695d7cdb0ee6ddaec66f) (k 8 19 0x8ea6265a1cb330c7b1668aa6cbdacec79b65991d2e47a36cd260a327306330d6739ad63d9363b8ac30ccb3990cb38c695966475b64ca5c6d8db8e91936e62a31b63261303061d650ec189d2357109d1956e0a30db620b1d51909819b3698a32cd2336c9690ac312b2cd03ac94632d0382859b0ece30db66f4b859ace6da15934e4a3186849f6a92ce6dc546188ab6c3b2cca32f90c5a9463f18336e628edbc6d81c849730323a618b90db37cc51d0bec30f91d2e40fb0c7e039cc51b4f3e1744748d452c6cfc253130eaf5f)))))))))))))
  · exact (br 67
(br 103
(k 8 16 0x2776553d3911c1674f6c70b4ecdf2d10b40d5b4ee5b732626048f50d7cb3a622548092b4150d2c37c9d2bd42832624f45894e59b2e8b1662d89e4585b31b86af508af41cdc548de5e9b65b9826291e354c5304df3c85f70229cdfcb91f651be471be5798a89508c126ca71ccb72bd07191422149b29d7a628549cd6e16c1da066b22c2d8d64598c35916fd57b7459926166b3d5c59acea9916912e69e89eb3916a9d1521858b32a6245666b0c62783990a57a6491255664b05d1cd4f54d668ba58af2dc272c4c513c2dc8f2dd9d0352c7b14e8bad845af43cac4a72cd36d314e1ed8b12cd30974b36d6652d6e05b4dd525e9667f34d3614eb396c7b26d1ec9)
(br 109
(br 127 (k 6 13 0x594ce29aacad1cc4952e55942c135419d562d8ab4b8e6c90fe90956b91f6558246c66acdcab3252d3ed2e4b53742cfb39acc5995656a9c29d099d853b24aba0a96ad932bb) (br 63 (br 183 (k 6 12 0x15740c58d6e53966bd92685a066f09b2ec7325a6eeac93b1af685a5c464dda992d57d19adaac4c6225065a6caaf23) (k 8 19 0x25cdd15369d2e2db24ab2b681cb4c5b262eeceabc8c5996e62bec6097229e39a84c5364c15b916314b74b8ad9fa5b98a60e6c4b558ab1aab75396314a324b93149a09937ab03bb1d5d66315674c4b35dd7c7d90ba095b9685dc0c259773b2f27ed4c239f75b42ebfbf0c1d04fbb1a0685aa6444d955e46125648f2469428c9bb632ca6edec2de0c5993723177031fb531665596efb42ebfaf131516463eeb681a1608e425563f1162daaf2325b3b40ccd896fb42ebf9f2820b6459925dd3d7b5dc378a76755d3b9182ed935f234649825296e5da5cdd27719b191948eb6858ab25cb316655b14a4addf77f)) (br 55 (k 7 19 0x12e4592620d4233b049d18233aacd506755b24b90b9afa1691906c786c93248e04c1182e18dc85a46c785ebfbf44d8e67918d2e1ac3b10cab18c2e6c6bda4673b78a1304d981adc6081fa4d8e7ab08ebec78a5d7d23bf8c7d8d0b48eded91938d5ec4cd15214b83289ed9124fd4292333acca7) (k 7 17 0x9707d22d254db044db14b9324930b8982d3a8a85d2d2354c90923634b972b329c16e5492655b14c13252e5394b56d235d983818c13247d4c45d916c53eebe304c922d032ec62a627dd7f3e324b929c81adc91a76bbc782dcad24cab6298264a5c3653b628d6bb19efe18c8b29cab2ec9340c4597681d7ede5f))))
(br 100
(br 111 (k 6 11 0xbdced5334c1d8c618e76bb24c2a53123d77230bb1e676bb87f246be4c4a523c99b02478955284c79a9848a435b12290d2d335dca5c8d3b26690d4c76ab) (k 8 18 0xc1a6623d7b919267fbec57cfe5ce5e7fcec9d839cbdf74b2a6245531d9661123b086bda67530fbbdb260ee660987b98accfe1fc8f2d8ee17c2950a338f67f81aac1663792a8514c7f99cc1558b63da5caf91e153338aa2faa44e1f46f1d8ee4ec919b29d9267f59890acd2e14f3fa66ab81a6c2d9563d8a9a66ab1575b18150a923c926fb3f82ad5bafaa67f1f72f81837d2d5b3986f1ec8348d1eb70509f56e849530a61babe2f8de772a6978deb340d562cc930ee59aa6aba586f246d9485364c499cbd7757c9992290adc9b24df6d31f613c6f9d8fb26d3b2ad2f54c4f1f655accfe54c4b2ac9b6992f53e06a71fea791e1ff67314485337fa9e97acc4cceebd9668f3095f0d9b3b1e4ce0659cbc26cc659bfc7f23c3b8c681985f63ecb323d4ebb))
(br 105
(br 89 (k 7 17 0x18b2dd0b26cfb1560da963d9367d9768f21653e46a984ad2c6b3ec9b6c96f99a426f03794f7385a660d8d62e70b458f655848b2e99b07737d9735db1e81cbc48d16558aed154112445a4521858b9d5d454cd7628a97a42abdcd632c7337dbfc97aa60c647a64bd29616213234bca75d852c2df6af) (br 98 (k 6 12 0x8f1feafa9e4795e97d9c5797685e8c91976b99f6b1e3cc092f2bf2e2651e26d4c4845f1b442aacbb978de8b15e4991e4f) (br 93 (k 6 10 0x376fd334247f95eaf96efb0692f5febba66df1f64a94e8b05ca6257bfd7748f466316e77053e0d635165e55aaf03) (k 8 16 0x112a92029d22c1b8b69092280a8437abe134a57fa6ca98af96d8b279b73ba06b389bab6b38c6ff1235f2732f53df64bc7f8be37a5ea79ac1b2cea7bee960fa4a8de7d93c0bf4fc094a3791eb7d4da311e7785adc47abe978ce6f86f8debd13b6e0bd09d4d23c798f3b92f2de0645aac23d5363c4e16cfb42c9e2848331e8f3ba0652c6b40cc61672da975b2063bbed0b5eabc2ad424d8929bafb4c47da84a75bac4278debfa066f87da2c27d9c849dd0307345ace4bd0b27a0797269454bc7da44a69ba5ec8427b46265163ba063711613b1e2782c1b523a28b617485488d5909370240d3329c979fe45d6d4b0b740e5e6fabe7f92efb1427d92f0b2b64b9be7b31898cb458a3250d146fd5c50ccd4ab9))))
(br 106
(k 8 18 0xb729c7b26d3b0ca2cefa2bcc12ccb75085c9665e97647101a9a974f5953ba09534ec609665d96f4bafaac2dc89559767914f5ed5f225568d0aba09769715a44889928b313b6fd9d564954153d674b8a737d4f50a632d0b355890a96b311c24ac1599ad2e4d5114b4aea66a7cf49560d4b4854252e633713b4be662ccb92dcfa2ad7b52d5f4bcde459324c4815385b9f45dacc55a3e4a1765ccedbf191165e8a52f4775592e25c4590abd5992d5945ed63afa5f0325d6e4c5654d541266b9a96adcbd7728a2f5ff5f1523cadc5baad76fb)
(br 111 (k 6 12 0x8b18d534ec3faa62a476284651f516ab16290a9c8c942125a5a47530ec8b558bd8eca0d4d364654ec108b295565783718ca560ae448d82bb) (br 110 (k 7 14 0x6723c25d423b88f88adc0ee8f558e645962af04d359161ac7d3184599ca52147b558f20fa7dabd1e2a46f4d88b538af1e56ebd16ebd87645925162fb29c8b5eaec1ac4798d5e4d8b14ed762bc47aed6e50885ab63dadca92f49b2ed8ad9) (br 96 (k 6 11 0x5b9624ca5c8d2969da164d96653a842ed2e15e8b26c8f559424685ca76a5a3291aad26234a12ed3248d62c5) (br 98 (br 93 (k 5 7 0xee114771d916ab12e4bdf6990761e48d364eeb7) (br 87 (k 5 9 0x4645f5562ae828c9438117a14d57972faa0a3222d42fd1568c9428f) (br 91 (k 5 11 0x5ecfb3644649924c5bb29b25098188a5c8f12e73) (k 6 19 0x1f63fd373ed32974648d1fc468febd08537abe1be9e15a3e8d2339724990288a2c772a4432f94f2d9fe444672b43f44da9966853f83ca147f17cff4b91eab)))) (k 6 18 0x3ec8d15a98896318b1046bfd4fb39f6848ec631de4626292bee5e9d897bed4f4965abb0bb2bc934edf658a9c579764bacc2ee464badca1))))))))))
(br 88
(br 150 (k 8 17 0x37489404b3790c75c95ea12cc5595e8f1b67fabf3115a9e8734e542c596647a63a3101bcb162ad1e5096698e544d9b648c931accf4bd7b172db25e6da8691aacdf4f1fe6d8db24d2f15723a786e942cf2e4bb304dbc3a2c4e4fd6e857d252a508c1175398094d98ad4b8857d651153456692a28cf4fcafa69644b95e6791ef22dc9b24cab10348b3d2f207af2bcff4782792e47a44a4ac6abbfcb95995955cc7244ad08f2be16499b69712e5daac57e1697b4dae36cb7ae75f3fe632515e6b97235ca12b46b4c49cace27d5c4de7cda35c88a4aa6b4c3995ecf3068a2bd1d26ca55a89ea6256b3dfa294a724d3b474b933d8edf1ae539be5996e5d96a244b73fcb555da65ecb5608b96d856a929295ec134cbb6c93569d4d2f4b8c8d8315cb727edb4ed8efb) (br 175 (k 8 18 0x3f56553551514b8adaa2acaa8cc42acbb4794e679ae40cd32ecfb29c37a5ec721691a5ccf25e67b5c4b6f0df6b9725291d1313ee929d97a50ae5091a6d7639314451d1e481b248d375224243ed5a6ec951d6c923375fa37d25a2d647d98a3649898b093987db17253f5094c52204a639faa14ecbd40d7225e85b4cfb1be84c8dae511252d48d3f5094452a0ba4e91a5ec94ca44871226623f58a26c73294916eaa44f57d2076d234bd6996a4c66e2d6462f5bb01) (br 125 (k 7 13 0x1392da2e6c29cd354915a62c24ac97a4be9b312ae42c755292f48c712b66290a129dcf44f5397fa1618edf18eaf4fe764fd4952d5b266ada9a9da96c09b290d665f252de498af2956a1b66dbd8bd36cc1489514dd395953d9093b36d8f1d13d8493b8e898b5cff2e736277332aecaa9b21276c7ac94d2ad3b55cb5499332d55335) (br 145 (k 7 16 0x14b42cdb144ab2f42451ebf8dd5793d7f8c09fa639bc5f23c63abcdda79793f521405114e70e9915e15f712acbda7a2ca4a02989014c6f2264ab2f69eb531e5c4bdb29324c511a28c5364b77ea6a18eaf9dccc2f95eb89713f4ea2b4fd558ad315329dc248e92a325725095a34cc99e8af34cbb325ba2f662df) (br 155 (k 8 18 0xcf4d95f612949aa12b92b49ca6b9114a7ecf43c9b284d246397b01276859566df4c374892b442a2256a86b242d3b36cce36d0bb7925808a15b46e942b6e044d7029eeb40b19e50a76633f446112abdcc8195e81364ad15e5c94aa11a860abd3b37cc736ccf239537918e6797a33cb725cc131ef26b29e2dc8b34cbd7f8a1679beb30429428496aff5bd4f4b91140d6e638b54245aa1245e045a916fd06f3fd565ba173f57b14a4a9aa89faa2a029091d405215ab0e6f92199a134319215aab678f654d4b7f89b28b4b5b8b52c74f19e7fc95b731) (br 165 (k 8 16 0x8b172ab1663b9764585cdf4ff36d565118a3fcbdbe933364c08c69fdf4a5699bc698ab5e48fbea0c6797a629825d8a789b812126365c6fcfcbb699945e98a459764bcff33cc72dda67909fabd8a6d99e33cbd35dbe4597665c632ed3f364a569a346d98269916928db2de9e9719e459765e98a6d8a7a65330ee49b7c9ec25a6a11317f8d32f53633c9f89ac524aa4a54a113a5ea6301579014894ab5131848b96f93d9996a26c47a62912e64ac91114753233cb7999354756a2bc912e64a2f4bb19eaf1ddbedd) (k 8 19 0x604794fea6979fe2bcb981a66ab0a71dd5645d6cbb171a2ab2a7aa25b69297a725ec2c8597626cb92bd5615eab379791ad6723d0636cff4b94a2ac3155618e765d916af1fe5d9cc5d97ab90af679b25957a5ca44a5b985db4c5caac972945e4df8ea429c8b992dcf721564aa069b2ecb916e5dabca50ab22cbb2dd5e5c9254894b73d7881a6c731165dabc81ae4a51594e63a7e8bb9a855de5034bcc562e4b73d28d912e5592a81a6c4b8d645976af18a5eae4a5139405354855e2f52250cbd314bb5c94b73cd85793648b3cb736cb915e5cb14bb367221765e9b281a6c5d9cc4b9b2af17ab92942e4ff559168597773c3b748584bae4a5245bac9)))))))
(br 109
(br 103
(k 8 17 0x9b374569666f1174b2b6a591681aad3709d2a4b33e8de4594e5a8b32d6122a4b32b52529c3751948522b54272e1667d167971bd411367fa9c48522b513ba0ab6a5c27864d16a4953152682968b58c931524a7649420d656aac7b26ca72ddba262a4d053715b2d13719284558f65698e5396edd14e59936298ba42982c91b88494f7b13c3f96d6352c2dca748a126bc0cc718e60a2c162823d9fd2131ca722c2b6626ea928ca445aa4a53916ff24b1d35d0926e045495a23b16509ae31c8ba58c71fc8ba18b3858b78198c60abe3fa069ba5a418c58c8449215692a9125aff283095a8a72b49b31cb76ebf425a9b9ba7d29c8bae890a62913fd6a1169b29d571ba9135e9e2caad464c5a094932429e72a5b761279)
(br 91 (k 8 17 0x3ed0912e4f172b7ab6651363f9524e89b3152e52db4baafedd89fe4d255857fa59f681aa74129c6a98e465250fefb6b9354953d848a72549d5c9441f65b3f8be39895194a7418834b87720d361062a4e75f0736a98e911f6d714281ae4a3831413ee9e3ee5e9f8dd0fa84c8c539ae92d6cfb40ebe206add7c7f1f69294e4ecbd3fdc881ab67dd7d6f2b6a1d3d3fd38b7ab6b0a85193ecafa5cddca85b1cca714ea797ca79f68194fad896d3e867f1ba8c903a0cff06630b5314c74d9314f4c7489ae21253a84274fed6bed734d05e3e82193a7331c5b25c3ce3d7f3797625c5b31cbba78831bc9b9f87340cbb2ce5e2caa4a22819b341244fe53a642e47740cc53f8c52d8914fca91fcc109988b152e6b82fa5e3f93aa535d76ab) (br 107 (k 7 16 0x2ec3789b41b0e14156d764d9667f4bc6faf84db1cb32ee96a10fec789e378b32ee5a1be969708b264a1a5e63ae8819cd914ecb7d968218a5da5ea92ccb992c64264573f8de84a822646fa78bb97c8c26d824e8975295a142c12b58e5cbec2e4de3387e4b8a0cfd6f53d2f5d966ab) (br 99 (br 151 (k 5 8 0x9e8eb2d4444e94a9316a56a0c4ed72258b54895f52a9c3f8a14ed5b50d4ebb) (br 55 (k 5 10 0xb54887d5c45f14e12a731450932c10f62648cb1f3b49916b91224194ead) (br 39 (k 5 9 0x7d28531538a12b5f629d7c5714a14b64ebe2b98d36539274f) (k 8 19 0xfbb19cc4316c5318c6b1ecb1a9c4d8d63992cbb24c2e4adb18963d9065d8fb538a71167d15b31136fb316be5f0fa629f627649e3c1f9fdfc1f84b94e3f7da6e1387316a5694e4b9765fafdbc49976539062f12d446bed3863534ae2e4a513d3c132c1c8ede4eefe2d4a10fa2847d4c54ea514a92b04c513252a7e3191641ae45c8e64c54abbaf888876244a2214fa4965b5feb8bb18c5d89c6c9ec9307d5a94a4b52322c935c9763fd384b4ea31a9b4f276a0dfcae09b29f0a288faacd7c26e4649dbeee7f)))) (br 83 (k 7 14 0x7d0fe9b2f6a7a442447d339314b525285196aad4124910d43f93a4899c536493242aacad1fe25922b309126c93274ce388a91225490a7f16a8c94255a2daab92be98a862593b052d8d4259a635f2771d5dcfe2b6a140d3b2cd4315bafa862f97898d7e1214a590d44bcc4be58d4156dfebb) (k 8 16 0x2d4a5264c5276af932b93045070eaf95d67d894c5f6b320c8b25a93276afa8221292a5a856497b50d5b60aac42676ad93257c5b66c832ae82bb28248a422b5420b53ee7e7f88b2d41baf8c6a51bc1fd4a816085253d56a322f29ea429b92b0495558389823d9b248aa4a54844c4fa4aa9a44ad41bd0a254ce60aad922146519cc3a8244485a59f6a1bfc4c90b09088aa4f66090a21556569429b6287f0ab4ecdeaf8ab3fa6c378ae3fc24912be7dade65d811e491b18bdcec48d8efeff5985aa94284dd1ac95529fc2554a5f163a08c5a5bfd7697))))))
(br 74
(br 103 (k 7 15 0x3f450ad49ea96888b32dc8b348ab2dca74294b20cab18ad34989e9f4b550bfc2ac8b29e5a2aca79da22116698190a1546b2d542910fe698a745a6cb3b3a5998a1ba19c9a5b9ac4b4438916abdaae369237324a812b70209ab51f45ae8c8b16a45e1c992ce508fa59b7c62c94a7cb99d266a12ccad1acc662cc52cdfaaf031abc2be968b57d564965ad7) (br 91 (k 8 18 0xfb06625a46bb16a9b03f2ef1225ad31ecfd2eee62bc691f4d7424d65651148ca5d4d2e5695b2ca3cb5afb52c6baeebe4952d56491cf45da96a9d7f4e2032d3f4ad17697a975fca9255dd611f65ad2c854247da965dd7f06510fe8195e5d9213f5826e92324521699ae3ec9b52c972ecc1374a5976d337638966d7af9411af2514bafbed33d39411f7594bd4b122bda42929fb83ca8af2b6d32ecc1166d727a96b26e26313d6495234d72568d31fcbb2bc9b6e896d947da5b4f6a840926af26cb962885becd34b5af4d25e50c8f2cd2e17252d3c1b10b234e457922b5698ff2bca55d8a12d4a9325ba2e44fc8f135333f5025cabc57a06889923ca5cbb6295a266849f7654bc4b95e5dd3cdb977236a8fb4b47ed049115252b4c7daedaeab282328612a4b9484b56986d2d5ba6098a99) (br 100 (k 7 16 0x149b2b3075b99021faac18e169d86f17cff0c68f11e7facd56242ab1ed2342da6970ff48cb31cd1ebb0e64894a11eab4b976770557f9b22669296aff5d8bb4b936499fc25a9dcfd8f25a90dec3b16a772cdfea986f176ff23d561661fcb5111dc96a86164ed261cca52465ea70930ca6f15c7d97c3aa7a8f558489022faad3642cab24d211573d538631ec7715631a873b48d76df) (k 8 15 0xfb5db64dd12e5db5cb32165db4c69ae4598ee5a8b36998a3f91e34cd716ac15787b4ec6c982579be69bfd7636537464dd34d4e99091a953b3fd765a8bb2658262a342655e4d9665c8992e4a12cdae11d5a94a5395299698d326c7f62a4c276df528a5df46528492cb42b69f41213235c86f25d66294af282c392e84a6619c5f25cdfa791d4b49791912b915e3b8ff2bd092451e53ad5a623c52aedba243095350b29624d57285a65d85f45b5c2f966ff1fe428ff3d8a947a5c458ee17681284a9338a622c5a90a812a51eaf62aac7f8963d9560de3b90a488935795aab3ec2855e3bb4c1bcaf15f2329556975c83f9b2b323c6ba5c4b5428c9713792eaf1f68c86f4ba9d8224afb08498f064cc8c25dff5f1a68ccbd3b10991a767b2125784e25a2252aad76d5))))
(br 144
(br 60 (k 7 16 0x222b70a125ca7274c12456e2dca74991a63089374c6c90dd649d438ac255e7a568abcf4c5509234de0228b2354d2f8ca648094e324c1314d7498c529d421825095a62bfc5f244d7ab8a188aac282ad4f51d3754235eae3750a88b3c6e889284ad4c49ec94dd4893131462d8453a673d26e7dc95fe3ecab0feb715b9ea632324b0b33daebd) (br 39 (k 7 12 0x9d26ca130447acc2e616a6a5ea729652cfb56e5e3d8478c6af35c3f4de9b9185aabc9b29e1637c7f11a5aabdfebd0ffa5a462bc7f34cd729e5e3252385b545691a9e9fa16a7d94e8f0dc358f64da1653cfcfd5e8b3b0288acb4b56cfba695350c2cb3f3fd2fa9d2c7b24a53d6cfb31adc6ea8269a32648a1d053756c606a74b42c9a31cb3302b2aaf531b95342cb31828b31919375facf) (br 46 (k 7 16 0x699ba609b2631ba6cd349e9724698a24cd92bd6a2e5254f68224cb74bdf654e6e23a7eae4ad4f5019189ec8d534be32990d9444c63a92fa6b24464d313ac9318ead52b64596a1fc5d8ff410a6cfe97535b8f6888c924ab53761633ac6941be91f192b531375012ceadcf4fd9194f52d315045a9baa0d35453f65e34cc92d5febd16a469922bdba52c92d4d654be32cf) (br 25 (k 8 15 0xafd388d204c9bb98c4b1324697a649bc2f617531ec378f64091a6a9932f088a9cb36491a2bca75ebfc508c12e4c61731d234fd4c9413ee9a34c3daeca75eadc3f89fd2cdd12ec5ae7413ee165dca5a325967e319fa450893755e8897c9fdf6a614288b242f9f6c534dfe2626eabd7316ebd1bb1197aac23d424673e98b3ca68c625e859feaf2ecb72cc3ea857a16ad3304df35c6bb14bb4c8bd2ccb5264bb15e4d8fa1ed124c942c5304d75586fc048cc9455cddaa16a509bb4b143411424ccdca5af6a1c659e6b) (br 18 (k 8 16 0xff1babc93d2b54db28ad376e63feae67a841bc6998d325349918d6e354c518a6edcc9718a815584d3f46367abc488a72dc5093255cf87fa64a1246e6234a13755a284c998af4569ba50c444f51d4c9926a8568f69b16a995eb642f4c62b8dea98f6979fe4089731d1a1064c64abd498b363d674fcbb34c973745095ec535d5635cad285aa284a5af685cfc258f691aec509bafd1264b98d6e16a45932af232934446e8ddc0a859e6b) (br 11 (k 8 18 0xbd378af2317b0b1a6ff15a5e9ec7e95a8117a8d0af1fc972eca72cdfe378f648ea697a16d514ea9a1697b244891d234fd4c8a1d04fba68a12447729c6f1ed7a264bd31adc35c763b9662b51d07e3d95a6a90a4d102649420bc08b31663b9178170c6e116bd2847731857b14df35cdd7e850932af2e4d75daac67c814c4adc093150cb31174b505192696555d11318af2f5facf21625cb334dfe3d902468c535cd331d262647dd34bd18cd75b8711bf01494bda965bcddaa18a6b9aa0589b8118a6b9be6abf44b9a6632ed564dc6ea3269aac2d485b2942578ffaba234b1baa5a337b0b5269fb631bb0b50d9e6b) (br 53 (k 8 16 0x59c8d7a631bc4daf6a5a17531ec378f72f17d2857a3dbfc5da045d98e8d0469427116a5f18e831f698c949ec057a930df2857a569664b97611e42abc992858a4945f4dc50a025aa829ba3291b7d82112c5244b32f5aeab13d4c5193893337e0252d414664a2f7233fe6ed509d31a9a2c85eb74639565ea0d01508a697aa1388bd2ad820bb629ae69aac699bb4d4093748c3e936c535c6c96ad34cadc6e96a2aeb2a234b698b5374a1a08ff1fb532f76350e6e26cacd2d7b50e32cf) (k 8 19 0x8b0fd142889b2634c8af37d4f69d2f1366f5e993230d532647530de6fa5ea99ec34e6a34d0291a2248d7a6a9930b05d982d9314d34c8f6354d931502354c13151a2ccbb2bca75e89729cb364bfc88a7e5e86f95f23dfb662bcb3b77236ccde3251129688c8f4e1bc7759f3648d674ff1e0ee9f8fc9f95c9ba86a78be6faf69fe3f0637c5f1bd6f1dc7f18f5ec6322e46af29eee16a42b7c971fd6f2bc9290191a828ca3cb78dcb7a9e63080a3dbe4bd2c304d53755e3f8ddb79befd0c53055e56ae6b290a296be94e6f3257b3fa991d15e5091ec514288b24508ee5792ed37f82858a5c932699ba6a982af15e6b94ebd24a50ac26ec465eab05c9baab1726ed34632655e4c579594c52cb3d50864b14d5284ad3762215a5aa3a992834d6c8b518aaf1ae578f6bb34d7ab713d508b5325021434b4673e284dd5693752e62cf))))))))
(br 60
(br 151
(br 127 (k 5 9 0x3f98a399a6b30e62f8cebb1dc4c97aa595618d762646339adc649baa7) (k 8 19 0x3ec7dd6c63e0d3d12633cc1365662ac5597c6f698ee2626eb254e48c5d53cb527a191f64f133a5a163d9cd035b85ea848d2b4b315a99324b729d8e9101ed8f3b2b4b542cfb324c1539064584ce962d6169db1cfb324d5598a717da618e41a9c775d95656d333ec99133711b24eaf4ab5ba946396d1c48327b5b404fa507462acde2f4d524ccf2ad161a64695691a968cd7480a33a34c923234a5aacd34b69e2b4c5465014f4fd998bb2cca94b4ad2ae4a2ecc12ddf6d7))
(br 158
(br 103 (k 5 11 0xc51494d8932f5228ec65372332d17ad326262902c9202dd2f626d0ba7a7235c8b40d1ea1) (k 8 19 0x1ccdf6f1fd7f135a5af681ab629c4f1667f7d881a8a258fd365252d59d4b2f6fb1a70355817d6e6fd2c3ed6e6bd6d0331864afa9ad2d0358cde16f5b3ed633dd7c932b645a669b84b4c65e93255adc3f1165597e9e17a55d3cdec795d0ff3359c96d655b0b35bd3caca9e97b78559f4a78be9922ca49b2fbaf83a9569b1cc4d9f51d29ed7478285565d927652bf8f14a6bd243258e7ecb5bf231925e8609925e9fc559bc56b7d4a2dcd32cc9631cbd2a8be1f6c7374c934852b1cd3354c92dce62848524c634b4bd2b2913e98a17ac72ccc52ddae0ab5089ac1314c918e8524c4cabe55e3c5bcb5370b0d55d94e6f9566e8b72aca9699661c4dd648569a6d9628a528491585315ebfc5397691956278c72ecab216499f6d7156a73f8b3182ab374a7126c72ec3e9bac96f8ab29dff3b))
(br 179
(k 7 17 0xad614dd584c50adb694237e32b0884935195b4ada49196ed9488a466b94a7f977011355fd3fae9be7da135b2a65ba76bfa9e91ccc4ed538c896a8264934655b53109a52c64ada482f4bba4a2444cc4ad1f4c51d8b0a8435614651f56d1bf192b5312773342d064656d2b4c523291ccd09ad8a52dcbd2edba5054f4ce0359)
(br 186 (k 7 12 0x13b29eab23462a6280c8c4cd76ada16d315a50a3afb0cf629aa8e9222854b1911262b245092288a02dd1352632342dbe2f4b72ac5998ebde0e9e9f847a7e6faac6f2dd0baf8558deb2a16df57e7631531405fe22c98a445f1a45696a73474a9bfcb2ab70935d9f4b) (br 193 (k 8 15 0xb742cab1269d85e85cfc5b98e599ae4f18f4f15f5baee2dea6918b367d4f559268f063ced234982f9af5348d5f558c785b7c5b662809355a93226b31475498497b7d9beff0fd55d6655cfd37ea623c7337ef621635a44a79be9b63b3c53cdf1ba8cd6d7b52ea62134b5cd0356cc698a48bec7da06ab1567baf95f61d095056f2b65d9f6599574f2828f0fa5095a6eb7e462dc6496e59a94c535e160bb31caedf0ab325be2763d3f9d8969a66ec945bbec62993091ba64b7c4b4d9649765ea9dfe1a6a08c73f5be53a6ca78a7a091d6fa442cdbe53bfcd71926ec259f59) (br 200 (k 7 13 0x225011446b976599a66090355d8a64aac314c9559d42b6ab7f8ab9195ba9e9c3eede8187edbec6c6911636164d5c1add7c5395681916bd8c550cd7ad8d785b3c37d4f4fcff4c8b7318935dd533fcea5dcff2173f0c96fd4d5656d0b4c6be465314d51d4b59f4b) (br 207 (k 7 14 0x23acf26a8ebfc6f9317fc8cb0935ada035f20299cec524fb96a6a92c2c2dfa76fd772dc6391e37d6f23eee5baf646c78c918aab0dd494fa48af5fe0a73ed6e7f89ba2c631dd3f55d6c53eb78d2e6ad95b7fa476faf95f1a66498aab8598f19262976ff4fcc6a035f9d93329c6fa9e9991653a6d1d116475be99b629135c9ac259f59) (br 214 (k 6 11 0x31a3ac6465224a0ae260b1492ab488b7492b0a33ecaafcc43755a529830124a9a9613feb6464dd2b6ca4ed233fccf31e021af252b4dd316174b) (br 221 (k 7 13 0x1667da874942492c449aa8a8ca666064b010b33ee9262a8692d05310df506a67f8c93161669d01919434cd2d5eca1aac506ca84a674b21299d6d0b679531765994eff2b6cf16556dbe7fc8d7a6057f19f631564bdce762da6ec050921633ec76f212929ae62d6ebf59) (br 228 (k 7 14 0x4d467a76bda136519e7fa7f5b4049d99f0b1365d9f69d95348ccf3033bb29895fd6dc695f48ccf2ad535eede5cd8936481ad94985a0233156376f65d9f62836565d339d862aad3b33e166b16e539162deadb3d2357d367da162f4c99d93cd3a22a7923cbafea193b928cf5fc67d7ca1c8cffad8809bb2d4d5116246fc961626acf3fd3b54e66524dd4658544543626cb4b) (k 8 16 0x4ecff63ccf4fd4f1fe9fa9e67d6c2cdfec797b4ed454d59ea7ccc6095a6ec04324c5af99f0b1564d9767da763fd5348c7fa7f3b1569db3eca5153527765c6891dec4b2acbb2be7f92691beede2075f5bd3f33c4fd6e5399f37182c958c3bb7eb6246c1294dd80901284dd31616330ab7f8a1decfb918bda7eaba9862aae1637cff4fe7642d3b5ec8b216df2f74f4259e6b2be6794e45899a86adb3d232475f4d8dd2866bd6d014ccc99d93b57df62dd5f4ec6fb3e164f18a5686349ac2a84afc64ada49194195d3ed4f9b9196e8cf1563199f5f1bf2328a9abfeb61be7d8adb6b0a6ecb4c54d4a79bf25858ab9b2c11be7f9ba679b2b50ab33d6ad319ec71febb808b2d4d232123753188a769ab3c84a629abfd7f53e674b)))))))))))
(br 151
(br 46
(k 8 17 0x34cdd3ec2d54b0b15c62bfc699664794e6f18e9d9ec810d3304c69d8b5304c52ed328d18e698fb1fa7620c5a98ad34ca4c639825d94e4b519304c57d8b31226ca66af2669e9bc2ee4aada3cadb1da65a831abcbb6eaf426afb57d2d4646f2354e2451e6b85cad55e2d5761768f2e4a769b54244b925a6ed34489723ecdda6e0ca2146be1a74b1ac6ec2cbb3ed034c87b62cbb1a65d9826bbecdd31898b4d191bc4e98afb14eb5202dd5eadc1ed5b42d4e2cd1e698a72758e3fcc72e57627441af56ec9040ad4ada16d3324dd4892d34cdd579aecf)
(br 32 (k 7 16 0x2dcff33c699664199f4b0ec57b0e3796a2be9e928c723d8b2cd4f0b0e63b8fe4188353cec5796efb1a66798e7b1a65399e8b031b74d5304c5578c547857af4c11cdae2f457906b56991615e6ba9aab1ecff5d8af2ac7f598a110bb38c659aa7230abb38c6a99674f1ba7dce4b51325da9a735b89da16a51ecb763845abc459324096a9135d9e6b) (br 25 (k 7 13 0x34ca72bcd733c2899e2bc772ccb74b0ecc38dea78b35a8af928bd4fc47b1cb353c2c244a518d6e6b99e639667b0935789c96aa162d435395f5cd4b59cec5396e6b89faf55efb0fa1f4a6374488dd3218e5ba947d2bc1b5a8ab10ba594e4a42c7b4ecde2ad0b52e9e1ed3b1fe6b9221df1ea6aae6618aaf2acbb2ddf66b) (br 18 (k 7 15 0x17aaf1fc5e906c729c14d8e629a69312242d3b578fe6bb5453b243f463578409343718d226bb3c8c8d7316e6afa461d8962f46f534cf8586f1de967dadc1aabd30450916c5578418e25098aaf22da634cab5982faac7b5d8c5355fe2ccfe3646d2d44c92641abcbb1fc4ca9a735b8bd1ecbb14a5dadd8e2bc88ab29135d9e6b) (br 11 (k 7 12 0x5eabc7f31ca718e6998a931f64894b3fd0b4ed5e3f9aed518e6990653b246ba963d94d2f61618df6b7083579aecf0a53545d98a4b18a931a65a932609aaab57849906af1767316a7da956e2958e22c269faaf6791948c62b4c59aac458c69fbedae6b) (br 53 (k 8 15 0x4b51916edd1024485342d1e508dd285013054a404dd3e8d533d22b51762ed0b5aa2c645ba57646a595d8c919d6a7a990914c90b40d432a34b4ec8e4ecbb14c8b3995d5cd8f5bd5117767919619c855a7685abc7d166508faa55ad0481a9acd92366d762af1645945404fd53535a58dd2d54b46677331764652d34cdd238af1ba913fd123745db4ce61332ce969da1645abc40a456b2510b2acbb40d43a088b2ee4696815d9e5bacc5e99ec7a5d3c6e8af629aa2ac736b8af315a62ac635d899d9d8f18d6efb) (br 125 (k 5 9 0x23c31891475264697aa70deaf35c28abe5e8c6b7) (br 157 (k 5 8 0x126c733c5a906509baaf232d719e498c6a196618ccfaf906a7) (k 7 19 0xd3324ae94e92b1ccf0ad5aa676750cd718e338ee378933155e699ae7f94d18cbd5b99e3fccf1bc830587724c362cc418d75796c5654cb31dd2caf82bcb69318c6f1dc59a7e73a5e2c2bdaa479ae20d9e6994e35eb68b05b99eb549469ae64199f3322eb67b0cf298b71bb0e57d4d379162de9e404a12e4c53756a2d483126d3324dd9289f98f9d6bcada3d8b2cd4f0b)))))))))
(br 53
(br 172 (k 7 12 0xfb5ecb391659943bdc8c5dbfc354b7c1a46b1ae2a6c2c2fe63274a12ed7a498a16a837afeaf52cecbda8681a76cf15e314c72dca5858df0dfa4dfd4f918df4fe76374b723d3fa986f982bd2ec60adc9faadfe18c50acc5e95e59a2c84a4aa0d4c5796656b1d9f4b) (br 179 (k 7 12 0xfb0de4788fa4a86a8a9f231be9fc2ca18fb91bfc48c39a4693579fe6fcec8c91e465facf1264793f5fcdf5de1623c4249a7e91f770d785e6d9e156df0d731cc537abc88a6acb9facf9d8bd314b72ec532127ddc462aac559f6c17f82f4754ec9e59abc84bfe46212cf3fea74b) (br 186 (k 6 11 0x1064b8b340d4f55d04a0b4c85a76fb464a794f546869dc8c5fd0b2aca9add5e42e7e2ac45c8dbe374c5305fe5ec59c8e9e3fcaf35cb6a92c5a877716ac09fba718e4596d59e5c31d7bc1d3d9f4b) (br 193 (k 7 14 0x2bac6bba6ea7a7f0b24d1d33c7da5aff2828c9f73b2baa88fbb7a6ea7c8c53c9a98b3f2ce1649863b7d3f9d857acd7b23e4618e5cd655ba173f1739fa3ea609731dec84cfd537f84989e5796eb30df4d92257b1c63b7e7fd4d9f4b) (br 200 (k 6 14 0x14326eb19f6a1bfcb1a06cf2f70b193b2a92a8c8c578bd966ab5c47335c55a9491859630b75998ebdddcbbe9cbde6d9e2dc9ab5ecf16e85cfea62ecc533c5d9be67aac80b05fe6dc57acd7b54e474b) (br 207 (k 6 12 0x286a7c8cff42ccf1fe67ced4d063af77772da72ef9b67818c8f22ef659b7d4f91859af6cf5fc979d831dec8b7fa7f4b) (br 214 (k 7 12 0xdd5f485a77412772d2765ba3aaec649ba76a0a86a892da7c8c37eaf37d4f4fe162326e957770d785e6d9e1577b24cb337cc724a52a6a85cfc5998ecf9d88b17d559f6969bb7b2e73f7f8596f659db4ff4057f53e474b) (k 8 16 0x1be678cf319234593b63a7f5d1352dd9e9f9ff5318e99d454f19e7fa9f632929ba7ea7d9418d56a98a4dfe465b976177232ad0b31dbe2f6d3acab742d3b9f8609566a98aaf34c5ee7ebb15a98adc60b7dfe5ed2331e9e0b54954f808c585aa38165cfd678942bd4f37d3f85831916bdddc92a9fa766d9e4fc63b3e760d79a96ecf23c5ba173fa986eb7d7f53e4612e25cc77b22d533173f7f9046f8bd354a585aee5b94f91849a173f23d23a98c52ecc17f8b546492b4cdd679744b9666999e8198e15eb7aa2a7c8ca7c2c5796663cecff5298a5dca7c2d23116c7aaeff4787f99f373752d464a7c8dfa29ec7c8c7b1563f9bf3b3fd7642e7f3d))))))))
(br 103 (k 5 8 0x2745e93262b4cdd1365993b2f54e4eb24a5a5a4b5928ca3cfd) (k 8 19 0x3ec7dabc7f12d2bc99297493674e2bd49366ee2ecfb2f4b2a926ca656e5dc972311f8f1315ea92969b217aa4a5b4b5ec9b40d2324a53d6c314d38197aa4bed6f5f15b40cfb0a75e9324baf8bbd9a46573362d8c63ee965ec47bed4b22e466f09bb19f63eeb663d7f1bc45d7c59952df919ec56c8b25c62bee46930d1a7ec92ccc6314ea4b4245934955cd9316be292c924e9a52532245314057aff18a264b7354c54b8bd3295f2654d378bd295a625cd3418bd315ba0b9b8cb54916757282bd64c2c2f4ff318f6409266a9922be579fe9712f1920cc93754a304c5354dd7e89298ac9375773b))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, false), (143, true), (107, false), (142, false), (127, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, false), (143, false), (141, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 0 := hmem (142, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, false), (143, false), (141, false), (131, true), (147, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 0 := hmem (148, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3.main
