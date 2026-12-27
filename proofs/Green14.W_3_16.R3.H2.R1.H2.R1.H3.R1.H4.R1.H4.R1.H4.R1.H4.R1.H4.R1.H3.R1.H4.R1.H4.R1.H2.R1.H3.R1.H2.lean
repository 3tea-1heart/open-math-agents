import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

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
    ClosedState 115 238 (0x800440000000000000000000000000000, 0x2008380000000000000000000000000000) ∧
    ClosedState 115 238 (0x101000440000000000000000000000000000, 0x2808380000000000000000000000000000) ∧
    ClosedState 115 238 (0x1000440000000000000000000000000000, 0x102808380000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 93
(br 85
(br 82 (k 5 12 0x2fd051e45fd0c8324ca346c80a3240509464992dd42284c12655a4ab3cbd38cc7) (br 87 (k 6 14 0x44c4c88ca5b133d96e47b44bf2f4c11625e9829ea265fc0c2648f2dda26097ae30bf41a864c92e498a3aaf3f3f50949e261faa12e4bf44cb781b24398f64997a71906df) (br 92 (k 7 14 0x11346c8f22ea3cb44a94e4b9333b28296a32930a3a0a6f03017cee9525cf649905174954c89fa1293c4d1b24d1ec90a1a26951fca727c4fb44f65195abf2824fb040ee4b9ec992068f4aa9623cc13c94351d0d45d4b38d0351896a973189b144a942588a15f946df) (k 8 19 0x4e91ad1192811a29909cabf034ec7768b1a42aa4265a2a1081a549d64943311426293242c44b9a7a71c645096a989450f62e92b314749a89f25e962c9f45b5113ea622b6322d099b2a9e52d1b49ce6372ee8c8a727e962c962410b6264b1bca9a4b22e9d87dc7881906992c6f2229544c6ee2c8678fe7b1148dc749f3997da21cd820e62dcc54946498a32a4d5c6891e50a7a8cbf4b564854a9b113253162c4c2765ba8479399374c8a12f44a97f7324c5ac4d0364847ad23fb24ad718a11e459264a93247367850926c92f5be1265f97ac963963091426897a276a131cbd2f8c931cd1a58aa8d89917e6297c4b1551b4991b52cc75189da96c9345c6193312c44c54249b462610a84a3a8ddcca30c795a4c20b4124e8dd96e6c1cec989262849368c4ce6ff))))
(br 91
(br 130 (k 5 10 0x264c12c44c9626798254a95451a25e98264abc262d13262e86bfc808d140632cd) (br 90 (k 7 14 0x509631b4ad2f14319444629424ad119789f24e7a519cc2c63697a56888e65f26286a3246d194453b6c8469e49565886b25094450163a6c8c8cb31d3639c743144994639c6ce322f2b84a023650196a5e8e91d86bfc09ecb5094654962285116c98ea5) (br 100 (k 7 16 0x282a3a666c98f254acfd28f0d45c9d92b190c726d2a13695ba8cf45e5e9e9624f4e71d2368ba562a67a4665e09d9da9f3326cc74a91b45d1d5c4f246d3d474a1435630909d98f254251db1ab6a589dd8d731ce365cc9dc95174366613199c95094351d71bfc22f3358c3dcecd68ea868190d50d0347562af23aa4847cccc79294e1c4411452a4cca746e32cd) (k 8 17 0x26d072b0cb596c6bdb067ecec65c6c58b8c57c0c506129da624d94a344c58e89bc251d3fd5597ace4fc1ee6e2d93c974bd67359013fca54252a0e671c24999c6ff26d461374d8ff5295ed938d62117629b267c24519c665a6c6c98267a949aa4a8b962afa5a8428caf2949b29ce333d8212ecd2bda2345b25488d314bd254994044697ad9328c1444d92a4d13c8d9254d12a506099a8d2f6ca02ff08bd2d2f6c99e4aa94364f280a227199651a6c7f9c64aabd432d025ea199a95961e4952bd5a475521e52f23ca31471b6c93147501638af46da22a268ccc31d324eced1b4059b19))))
(br 103
(br 102 (k 7 15 0x11e9ba847d1c42753750a768dc648da6e649e42f48ea6c9ba36a127d93310a238ce44f93a50a0a810ff5088d946a18c9199ca644e9fe4ce6e284716484e91e8da86329e93d4cc25450a12949f28e629cb0496a2e4ed035857e82a3301) (br 127 (k 8 18 0x475254e427a82a0cbfb1883b98b52fd8349c9d7b20a9a8989a3414dd058a898afd3727b2784927869652f4d98b93195a5a324c192ccc499094352b506675b306b98f65190918264a6a68a0aa14c52d4ac68c5e674b27227b2799a6a7ea6296a562d5375061a2fcc95053d92cec50850a932d08196c551d6c8a5b26622fd053258215305325a313146a586ca853929a59cc5254065a9e8a0a137357d4b6491352d6b1b) (br 82 (k 6 9 0x4c5011322750d405071915305098c358280afc40532549b2b527659a8645e6615c59d2d138d9313048dc6505868b9a0c8c9b26340d02a1) (br 77 (k 7 15 0x28cc184ed8cc6c982559282a0ca657cbf499472b2cca0a6a232a894292b2482b04d998a9ea28a32fe1333034a3a951ad923c89546942126a1274a910db1a66c15fcec4693e4e91ea2c4c52d135086396689d2d924ee32166c9465332866f1b) (br 132 (br 57 (k 5 11 0x6924c8f4456a46a644cb64468fa59aa46cafc47996c9) (br 47 (k 5 7 0x8c8c9aaa844dd4247ab5011468997e4353d649338c8b27d) (k 7 19 0x1034cc2671957d3797a969e8ba2a503358a1274935fcec9ea969790d5f8d72715a46d6a5fc4c98a0228c6b4dd426497e2848991e2eb249b93abf3e88c9891950a02142c94dc88a62bf26689c64593e8b428c6b44d429b99228d6a2b49d28cc95f8dc4454213abf56a022aa9891aa1142c9143193e9045095a4ca6e285922cd6a324ad5f92c5f96a4359255))) (k 6 10 0x23686a849d26450aa44353d9da56818954f636c914311464414b7a2a3d9cd1e284d14c511223614e8a1305313668a284b5277198d898a229d1b268b72a5d145aa32a6c6cd313))))))
(br 127
(br 141 (k 6 13 0xa5b64c129aa593ec514b808aca853913e5e94b312e53d6c98e66cb49d04fc4cafacd339891d8489e9ccb9a0c58accac96333a08bd365339cb2458909297314e51d6c85ca9646cc501628d92f592b5) (br 137 (k 7 17 0x4fa96b92a2b09622b2b8a9aafa844d93eb9968aaad33355cfd928998e97b5a5572d457e7e9da96b489bab96a4fcb45093a5791e52d3f334951d98b24ad1150b6bca9b3182931456962973147592d1011a4cd84c1aca853d16149ae4508f6979734996852eeeb2cb6622632d8e92d52c5fd7c992f62ad9) (br 113 (k 6 15 0x8bc25254e52d41425e58ced6b4ce4a829398b8a184a1a5252d8eb24494a145d0d64b04649324ecaf84982c511747542a59924560ad1) (br 157 (k 7 13 0xd1a0c15394d44dda25096a62c04a0a732d1624e53164abe4be5a4c4c99b864a0260a736327ea7dce83251fa96a7217f632c4b9b1eb5afed1a0c9360e4f2b2aab9992364b5284c5326829bc24325393164e98c3425a8d66cb1b199b11a5ed94b115c671fe663152717) (k 8 17 0x49c4ca9a829ec3247f6b23a4164e6318e689b22945891a52b1e1fa0c531989d29cc925e99294bd31d8c365061a52f594539367331e0c2c69cd7d274bd7e4c5013165aa0a0a9328282917494c7498f6a302866e64d652f4d5730c55f9629ea9b41131689575cd9266c164e26ed1314b50bfabb249bb662e29b37344c729a6391b410aad253168ab29c98266c162a17e97b64cd1925853d6c99b174065a1424295e5e858d26e6c917aa6cdc4c59280cb64b33063b192622ebf2d4c94150d504a0a0b1599d6c5060a5a9314d5015f98e1a2a6afd41414c78a9414565e4561a314bd3245f99250b662e1316c99b154065a2caa098c82a9a7b046d94c63dc5e574b)))))
(br 139
(br 73 (k 7 15 0x15f5ca1252d8c9b26284a8a4b55556cfd25745b1a9e14d53e5ab923c9d0d196a0aaad16af1337c8ea6a95d0ccb07eae49d435452264716eae17286a8a96afec641cec898e68494a28a86d54649a3050eac9c645ca8b2d5f90926cb6276af2949b41ccc57c976484bae4a526e5b1b) (br 61 (k 7 12 0x16c5cd2c276d397ae34cd433720c314cd898c6519c69ba5c0e78b4ecaf20e66212999bf3b1cdc6518b9344bd364df89c64405394659a285722349744c835794a5e84fccce3659bf0515e8999a4cccb3354a18b1332d3e37d62bf) (br 79 (k 7 11 0x1370e69b96b4328c46509b29092bdb23653117b45968a517e9b2beaf330af60c4b28e6631b2cb1aee61cdf55ebe29f2d2f4cb4466e58d1b4bb8c6f833ab8a292d634b8b62e545276965f84b52cbf16c364c50944736424bf4cf0713) (br 37 (k 6 11 0x995c85b479052f68b1332d1b2274315fb1a36276a1ad67f19cdf9bb8c5966ea5ccc1c65b57d3711d1a55ccb5f92e1fca725d3221257a3471c759263) (br 31 (k 6 13 0x15f15f71a56a1a3299dac898e7af16d4b2fd3b13658ccb53d435793358d43a5b0e2bca71fcb623abe16252d8d4332c4d99a52ccd7e63) (k 8 15 0xcb29ee326d3329684a23130cd344fe6f94ea58a5d162614ad944c9b32d061328e96297212968ee8d9bf3720dc6106bf1fc6737e66416873b14a4d95746d15718b9294df52e8626d8b17f3b99dacb289797a3a232cd4249b1b26299a4e996af468d9304b93a866a672f47480a22509a23ca326ca128d4091932cdf12e8cb654a344e337cc14146c9a2bf588af19a848cd57a342ea66ced2bb19c6a1c74ab899ced5e6cac592632124d8478fecd2324dd9265a6cb971b2658cc93989b9fc731ac8322c6737c8f9994b2fc5ce6c5ccee262e49b2bc66cbd1d19a4d87332d5e8d19a60972751379da968d88d26e66419c61d8cd38e4a46d46810af4691b32d2b38e3ac919a4d95e419c651ac4c633))))))
(br 73
(k 8 17 0x2af1332c5645d28d139696a8c9924bc6c465132bd055c93a869056387d2944663624a1ad9344af136c7418b944ca51dc5f37caf03f238b9829628991b31cdfb3a9e59d1353cb7a71be3b84763e3c2bece89ddee6106c932cc52b2b3a7a58a0ac737ebe2bc58a6c848ad6c96268d14589a24cd929d09d6496268b1c99a7231d19388a62e9575cd3f49d3307f196595ab911165962215b263d776498b0d5f858ae5092bc2957e588d1828d946cc58995c1f62646c79474b15c94b5f4bcec435454b67681a5631cb5324b098e65c66121f47325a68a0b452e6af97f618993313d2731d6b56ccb4ed2b08f27d926c98e5b20623cc72dd7c344c93fa0632e4e32cd12664eb267e324cb2b89d28d8ebf2322c983938d931626658d950606285733154195a5d724cc994ac5f92ec73654b2f)
(br 79
(br 175 (k 7 16 0x5f1cd2f14f17c5ca5c6797aaf0356c81d1c25e84b8e3292a2b4b11d4b60688d0c5889cd2c5d28cb15c8d94654a4dd398499a0b55ca8cb1146a2b35771cc9b9a866a849719ac92d63b1b19a689be2966fb3eb1a06abae47323c68a134538d1b258a5ac6819054b9beb923c9d38d1bcd8979c77b58c4e9c69755cdf46f0713) (br 141 (k 0 0 0x0) (br 181 (k 5 8 0x26284a8a8accd4340c9387ebba9e2e5274c8a549d7a16a9ba64972f) (br 187 (k 5 10 0x26f0344c1725b0962fcdcbf81a96ad9371734b71a272f) (br 193 (k 6 15 0x13718b53caf999be55d1db9d1c65b6e8195e97a3b6356c97b8d4315eb199a8493332e5e93d2c136c594ab1a1266d1e66ada8681afc2757f1329697) (br 199 (k 6 11 0xbf4be324de2a93ccc25f9b9993349cc665d8c97d6c9792ee326e9797ed98bf3dd0c1732f2d92f3d97f13) (k 8 16 0x28a848be9397f3338d0312e5cd7f1317399ab671a0615e2f8e733a58b0a8b4b8997f47096a4a4b99ab68193389899abc9b44e965f8b997f334dce340d4b266ada96475c68990949d13a687e4cd2744e0a4b97f2c1b4fda5a865ccbf2324c64a8ad2e660718cea13255e2f9374b65a0620a5fccc51a06cb0e62fa9e9bb8e5e632964cc38d43c5dcd133d8b9d2ca5b26e356d4340cc62b6a1e2c319c6add3e6e5fefc49c658a2a127353c3e3397b93cce962074d44d055f9134b90350d132c65192d55e6689d2c99ab6b1a864ce26bfa3ecc40d133da6e5f92e1fc7b37cbfa3b660d6af37cbf1c72f31e9c505052fd038a8a320a5eccd5b19a98a12e38ca2238e4a4c5251fe261338cb3453e2a8cae5092072712d40d724793a71c4e5f9b)))))))
(br 163 (k 7 11 0xb99455fccd2b2577b4dd4b40c324a781a9671ddc5fa0713232aaa2282a5a2bc770ef3310d3f8be4737c2bc66b3deee621b194951144e964254552d039b850a04a94353721453952a29254761a9ba34b12957f3b) (br 181 (k 6 13 0x5dc2f666adb06a1a07271924c8771fcc725c34afc5f92e4b12e55849432cc92b24bf4143ba3a9799719668bf2c4df31ca93654a50519414c729d3716d4b25cbf5c9a75dd8b63d452e4a1cdd5f3b) (br 187 (k 6 13 0x4ad1338c65c9d4b052cdc5b3f94f030cd4be6e2cd13a58af2e4a52f65a44c6395e830fe278be3b95e6fcdc8ddcc4196689d2d925cd432cce344e0a0e6a5dcc2964eabd0c8344d7f3b) (br 193 (k 7 11 0xa52bca731c5ecfe3bcdc89966bf17e4dc972fe3adf8bf25e822fd638f52cc78cb43486abd0655d7ea58fc42471cfd4b40c8ca4b339d93352d3714e5291abf3989dd2c84ccc97c597326641d2d4356ce340e4e644b0a5c689c68317252afe272f) (br 199 (k 7 14 0x938ee5398e5f92f734dd7f14393a276717e9b92f5b15e15e39a3486a84bd13943736c917b412d9130b1639133bdcc8e5ec538bf7331d6721aaf418270dc5f4bc50b7ea1ab6d18cfb36e697906772be6e2277b227574cd7e5ed7f56d5746c64c0c634bc8195e831c65fa5e8ddcd2f3b) (k 8 17 0x2caa09633f31d1b0a719a368995f7f65c59a6689d2c506e69396c8324eb3afc08e279062fd9cc737d1b49ee649d7e49c5ed03b3a7e5b2f6d5a4ea1b86b9ace83226bf2e68da062fef73713e9c669724146fccc6fc4e96264b120a2ec4c6340d2e65ca514b7f59d06105718e641a077b62dbf56d4352e6e44cb350cb15f889a36938c681a5c9f98e93a86b3a0c2c55b89a86bf109bda3681966a1b1737d395c53505999c631c67c4fb9acc86d0ce31674b0a5334b98ca4b3312dbdaff039d84197f3359c4266695e1c5fa774b40cbe28a868bf5cccc82a8241667430b6c38a541b8d039388ca0a18f3b32d434ac84a4e63ccc9dd05937352d372e65995253afc4ee122659a82a346ca94e620b87193730d28310511e53b26e62e49d5152e41d945c93a1fdc631174314c9b99cc12ec929572a2afe272f)))))))))))))
(br 89
(br 141
(br 127
(k 7 12 0x50469214254d52c6825c982a12f4cd13b2f67a1429dd04bd92a7217b3d59d25989412f5fa505094e63ac9282a2a729a8a34f6627ea3a66c8c31c4ee7aac8b525e26c919e51a84c198833d716498154cf6821424692eaab35414f6032d)
(br 145
(k 8 17 0x1259eb24b15d4b9474a518221ca32c51db48358cba450e63d2c5ecf4b147496a3acd6485597b3d18a872c4a33354b5ccc48e972474c725a8eb246f29651962a12d662d918a4f4a152e1a9a94b4766219254d064ae114b70a762f53b66865d4d45575418e91d5065b392662f4d94f4a30b9649aa63d9e6254d4f1966ccf5670a56598e6c97b4b7093d555632aa43d9d5f32e7199f4b9d84baf49da1470b2c98a6aa166c644db3252af29c89eb2ccf1cc9b31dc214658a97315c8e132c71d2c1ab7fa5b3e762faaaa5a46ce450a6f192e59b01)
(br 157
(br 153
(k 6 11 0x19a9ed5f371919babaf6a7acf2d282898b7334c71fc87cdb2443ad463d7f58f36832ceac853d39469ab194b59a58dcc5161253d9763e3260a025fd3f62e830f)
(br 158
(br 103 (k 5 8 0xbeb2437d04709b24c5934b19280cdd2d296278e69b99b192ae638fe474ba6de26ab) (br 113 (k 3 6 0x157a0a62c9464b5) (k 8 19 0x871bc7b18eab10e37ad415c6f4b9be50d8e2a4c71cc4f2cea7a5c8b5b889919cba5d0367c8b1926743d0e19cdf3d9ac03708c332ba5d5617b4be5d0f43efc32cae379be6384cb24ab25d0f53d6e07192878cba5d9f22c4f43d0e3d86c5594b4b541465574ba1e2f10e378851cc9b21d6e4308e972708fc4d917772ea265884ba3255e5d0e22658aacae2e4529acb144c649968737848aae52aacc6152c93d9fc5557d6486fa0a5a324df8c8aab252d465061967f1bcb710ac71625eb7d56384639655d4b87e8c6cba26c92f4df282b0b14d5364a0c650187a4cbda82b58930cd3790655a1efe4b50fcb83d90e49b24b51beabbb86f5deaea7)))
(br 128 (k 6 11 0x23255d6a55b3c631ec659191bc671fcb567a1c354e343a32acd9c33eab2d59e95182b3ac4a28ab997554e63255e5a4b54d5161ecd) (br 188 (br 102 (k 5 12 0x11a6a99263923194c53938448a1ea2a1c358864650f53adc28632968a928592cf) (br 137 (k 5 12 0x8cb24b50972d593312c42d47f67b844c592d92e4df0c998962d5314c1) (br 88 (k 4 7 0x489365cb246a92642aaca123b0f) (k 7 19 0x12e29c4755cc719d9e33cde319415b4a75b8f62457d18a6a9b3ad3050e2da48aae3d8871ef7e6b10c5ca9ce31283390ecf1989b294e11230910933b9e9fa1e87208a5384870d67b25a64b3c9e4c4d919ee12e4bb4b0a138541a5dd44dd5731d9e719194250f59)))) (br 203 (k 5 10 0x1094b496a6e89a9731131a594b43aea8999b19233390c6973615b5312e65da58b6a634b4396341) (br 208 (k 6 17 0x183411ec87a329ba7ea2d946ad5767d9b13fb2e4d0354d63358b95390921dc74b165a5dd48ca97671826c99250a1eb1093649be1c284a44b52a47f6798a60c4c5de3287a5acd) (k 8 16 0x9510f6721eb118b1312252a960dd0f13c8b438872956231b31465098986ac653966852a54b118f4b3348ca6313e4a9c43aaecf887b396289913539fc6292a42539ba8849ac87a59624653966b8c4c4a538509a592d296c9278ba1c2466ca95176b256464a1233d2d0e1bd8f5fdaf19f1b8feab0cf5f898bb9ab194b59acf23a9686ccb5375a66244c878c97f5d54ba094d25a8c92f5959d4b0fe3794e67c4c4995670ac48c88cd651352cd212e9341a1c70b371bbf113335592c4b9989354c61221e34e6d773563215b592c4529734ba09c223296d64b11b284a734b59c5c632674d56c66270c4c96b36cbb512d57d3716270d2ccd9890f4dd4b848594d6569c34b1c6a9d9c67c4c6ab363246672634384a52e71b4b18da59045dd7fa593c1ace3a597463696872c683ab)))))))
(br 103 (k 7 13 0x7ea7284b2452d37849fab52ad2d15696c04284934b53389ada0cd50c66625dc50d4d574cd3784a7215350997194ddc335163a98a5a852d296c914264dd4b5438a9384b52ae7a1c2a14b4b55189eb24ab2d4b18e6a7b8423dc28726ca54ad04a096ab993d44d564e541af855cf4cd9b9313165b1d) (k 8 17 0xaba074117a42cdd2544c5ca7a4d8d53248343a27352829fa6f1d116718d610ea715d371ace359d433d8a7a5445a1e871ad674dd435592610353e63414fc6cae7374cca5b169ba664dcd4a7ac69bc76d621c16e8263d3c71a9eb3ac69ba877729e9fa871d13f43a6735cd838ed74f59d6350d33c7adc5899a8990e10e4c543a596223c9789aaede15689dbc36143a5962ab44c8611db7aaf56106635ac4396289aad4e2e49b4d5452951d71855a1eb1255134991321c9ca3280b8c89a4d3f5f2de878c943d19b18a75bd33a7835a3251b64cb284e65bd3343d3626d130e689eac89a9ca7ccd3e43c7326d133d84dd5d135cc6498a6faf4898fe589c26f97a60a843592aa7b2d5609e9b1b2952c4324ab26d6223085244b52a5926f9aa6cc4d2753)))))
(br 101
(br 145 (k 8 15 0x31c3550d4f8f6af2622b9568711936662a51fa82822d0f4b10f3d2ce5d4bca341662b920a25f316ca92a0a7213eaf608af88d145798e6f8c710db7b0aa4a2345a584b67c371729ba1d4f2be664dcab09937887a592fbb95f0d4d50181b8431e029ca5a6089735572172a7cccd58cb3413a5cd8c6a9734f57c26b02528cf47819836fd475792f334a3639116fc7431c9721caf33ec619ac719c6b21c9760d4733e9628b6550467b56673b) (br 153 (k 7 15 0x15970a63411830523427c93a98c1a6ea5ad687131439ecb7a389312c9fb06385093d9cc8753e5e1ccfd2959f53d0967850b353937ca99bc19caf37e8e63a9eabd2cb9aa62965e9fa0e771907ba3a5e354b99dcb54504fa84e113eaf8c8b733d3b4be5a12f39a44c1215032bd9325) (k 8 17 0x84e0c2550555926df2bc21c071aeceac83d8c67f24e5e2183d9fd4710d9a564cdc9cfcb3ab2c191d33f2666d5cb5a2a97843cec9f18f2f0d61798eb757f0616f3757f560d6872dc4399ca355d3f37c469924952d4550e234c916c6b3dabe8e0bbaae63b473b8ca2a25e5f971be39d1cae11528d0f4728f5f28eabb79094bd2d4951528d9f4b05e2b96eb5808e9b98c6b578de2d8af51d1d3e9799e21cb7105639be31cdfc1a4c43a223f9264651d96e5c4fd0e6fd1ccf9dd8c1fe7e31cb7c995e6faae498639be932dec66782badea399e519cc678dd7725e929be67cec4fabe975326e5a9563542965f3728e9baae2a4465a648af9289aa623554596d1ca34f42730d4b4d56494b2f3363b03)))
(br 137
(br 85 (k 6 11 0x64cc498a23251315f5931d22298cb44652d6a98a819fc3048f2166270a128c849a642ca14c123d92970e14258a8c821e6288d2daa8b10a5a92227d2e285aa589828498b0f) (k 8 17 0x3fd231052fcaf99aae6fa468184b4bf314fe3154681cbc87a5f2313355d9270bfc99a5ea9b3ef67b10f21e8e43e46324e17f933678933fccfd58bf61d2325d5f37ed69b2d62bcfd43e460de3dad73325d0397862cbd267fa2c1acfe3252e45a06133cdc64c9414831926ac3c52531444c92c5aaa9afcf60d92c53abf54ce121e99a06b90d9464b15f97287b545c84bae6a6c93152612ec930481abe2c250c661ed5514c54390f9185fc0d23354aaa5a84a474554d9e064a5d5f9f91699cc4e1515ff3b09639a06538764d8d5275454fd3d13a6aa8b351aa4ec968e4653d496a62066495e87a7ea714e579ac87aaf33263470672bd3f40d0f6a98aa2a1e76514a29ac70a336f51e4625a6a9930354c4d5331ec9b4ea8d9f4b))
(br 113
(br 85 (k 5 14 0x9344449593030c94f60635a0a5b19252a130f20a7f22cbd192a29727fb0443b146097a82b7ccf) (br 157 (br 145 (k 5 8 0x1eccf139bdb7c1bd2e6f95e4399f4b162282a49fcafb39392c46a96b01bfa9f33) (br 146 (k 5 7 0x12d19a6798e5ec648ca829c8cd52e7e318c74ced6c9) (br 136 (k 3 5 0x57a849746505) (br 86 (k 0 0 0x0) (k 6 19 0x13715f5ae065267ec912e52e66579be099215926f25cb724c8d274b52958e5e899aae63933cda6e7b26687668c767c6437c87334cf8c99b52caf31e6698c24c1043926c9354cf8c9830d))))) (k 8 14 0x21f2340cb70a2a7a4acce465b99e730919cc7f99a0651a1c48d254b666ab946ff26637a1e97919679337f91125caf37d0f91896cccdf55d0f3d86390e7fcbd2633cff1fe7bbda2c6f95e31caf37e6e51d5324e1e2dd4f81a4624b533fd471fe3196c66d0f0f16798857d4cb17fa8aa7c8e662bd0f40cc3a1f3326723dd8679ff3740c7fccf5643c37a1f3325c2f4af9992e63a1f2340f169b1be8198e57926438932dc8740d2e1bf339186fc8d19414b525d1616f3751c4c4ff51667234d85091b3355d3f31c31e669fb25033ddac27cb722c6397a6793e9b21c80962a5988971429697b23142649531943d15668968b65097b234550f5c89f1aa62a1d5e19f19456134b)))
(br 129
(br 85 (k 6 15 0x5ca8a9ea629c8cf4e4c5386024e4b9515fb234253528b0f167564b164826d0a5bb257e2fd9e6f8b94f5ab1d0c940545355365c94a888c918a952fe3b2d19f1519e1933b4d89fa76c94e462cc63b25) (br 157 (k 7 17 0x1724895e529c2a0c344f4cf2fca586a6f314d5391729bc049b867d2d672fcb121e47110c1b3cc5304d55aa6e5fcbc356232d19e43592434b935539516462e545a08cd3554596c742931d4cd376c98280a22405113265b0f0e617f55604af474cd6a8c948d594742feaac0a6caf8689b244af3353a19abaa969eeac19b5543a463d96f833f66f25) (br 77 (k 6 13 0x14f998ae3f866cdd0d19ab923d0e1fc574ccde52d373dc8c326469326e99adcafa5a8e8cd91a1e2d884b34df3551a5a891af71d4b581555924b4b5246c916d0fdd8c957d0fd592d4569747) (k 8 18 0x384a586c8c67b55472743786635433978cd19a9f21a87918af15d2f21d47b599e21a5c9ab2306a99a872b8d52e70619e672f1428796b4728eafa466a9bc92a1e15d2eb7125a2a2acf259234bcc18cd6b15ccf08651a66a3a464f8ae48d0f51cbf3393327d066792c560972f0bf97e0d6b57c2e50f232dc48c8d4968a4eb3c76092ccc4397aeea399e4b173231063394e4b96f6b2dd2c9199e17247b350f20c66af48687f5cb24d533d0e37c6721487a8c961aaa133c8eb250f398c90b96698a64c8d5e48caf0a986b26d67b123af9265b897ad53325eb397e66c8d9e4b52557c45511494972f33c438d567c8c879ee96246a120c970879792691a3ab513abf2bed68b))))
(br 157
(br 145 (k 8 15 0x24d470d944541968cda296757d9f2ce9332e7f33e72c70c751e727e8888b69351e8a51d393f583bdb7c6f95ea78314cd378c6438d5afa5c9ca5a7e939afb1f2ec184f28adf0f643abe8e25a2e97e66b55452ac66b1d9f4b14940552668ff505452e6725a56b2be96354b96f852c34b95145899ed5a38b29ab194c549a783f95e67b543f90e57ae46b4cf8c92692a5a3ab1ecf3311d5a4fd4b5b21930d3f52da08c731549888cd526030f) (k 8 17 0x2629c952149baaceabce4cd37ca95f8cd37d43552aa2d6c72bd92468af3254236559405314e75a7ed2c6c99ec7a9e08d5799e5bb342bd9abd2fcd94e857b24a538454a72cf8687f2fc9b07f33c875087f21c9b2dd920f6c199eaba855221cb745b340823aa1c63a5b262859a1ed4154926af6a9ab1b2669cd72214d6b277319a832ce9790a57d2c64926bf638bf354c72e5bf19202041a96c238aa22f641a96a132662d52e632a0cb4a0a02066d4d0d5bae78f1aacdaca31d1c4dd3c54c9b669bc335aa5ca1c938c9630f))
(br 161 (k 6 13 0x969052fc9345ad629f2f2bd6ba5c550f21e0404f62f1013d9fef6af43ede6f858b1d0f558a2b1cdfb587b31cab57c27cab1bf566b15c38756a7b3e9723) (br 165 (k 8 16 0x12d49422d6e4f973398d92f50e4c54586866c2545878e1929314954596826945aa94a4b08e4398c2f4d9314c9439ed5f470878ca2a5b99f6b21e638e60d55793639c650f2b284c553e18e9b67d4c66a8a494852f52dc585ba79730fd0f2f13a63863a6c872bca515e43a9f492f4325993658ea4911304af295ab2d0916c97a96bf4579625e93a5590f3998857942364a12bcc58351c21e63335c83f5256c95e3657a2e65b31266495b23599f494e4a394ab295f11a28bd2cb3343c324bd5c9ab2d172b2a5b45668a9c44a99b267d24af2f46ca0a5790518ecfa497a1534733e234510ea79b253cdf5088751d5e5eccdc323) (br 169 (k 8 17 0x105425194555e63ccc3f4c7bd97bb7a1e365570e1516468aabc43db2579cc45509b2915a4a4aabbfe667b17e19abf9ba0a24cb713ebf0bf4f96f370fd3f8e66f8c866c661e16b6ad67aaafc6ccdc7095f1943e4a15f630633391e1b97a6c939336cb3343c19d6f292b29fe664cc9f3fd5e4b9331fd6333d8e87decb1a1eb7f2c5fcc731e639b2336cb8b99a1fbb07f2bec64b851ce58e19a67992bd3649cd2565998cd87e6c141c79b2af5947f19b499992f6b91a6c5ed4f6fade5ee1eab) (br 177 (k 8 18 0x8297e19aa54399f470d94b4972f24aff24c42a22968afa669792caf498cd2bc9728d0e3f53367939385fe87832ccc439fc571beb6a1e2bd1c913fc3f88d63a66cfbd8af19e3919458a4467aeb413fc3350e1f8962bb5eb6922679ff7bd58e1334ff1724995e4397b7fce43ff172d3f50fcdc8c5be8a4298e515be13e33cd9458592155e6f98f234bc2bd52b7c944166f1513e2dc934595e5b99dac4396e87887258873184968e87b5926678a48af5959a15f3798a9f333f46acb50f25a5e9262d92d3f86f2fc871fd464b98e18c971fc9f578cd87e2c3f9164998e4b95e878c72bc974b4a7a6f3343f37db31e2d98e4b95e87f2c638c725daa8688798e5b24cafc5eec3549743cde31cae1fcaf43d3e31d9f7b0b29fcd9999164cc935dc9f5792e7edae469b) (br 153 (br 181 (k 7 17 0x534c951d350cd15e6cacb6f37e6270949505312838d2c457a6c6696c8b31dfe3f4d954541a2c8c28a63a82ff91cbc31d6f214df91a5f0d4244297a335163584f9fc6748d36334966f8e14255957c642dae6419314666e3060b15) (br 77 (k 8 16 0x16f3164c54553ede19a54adf4fc38a8a934fc18b2a934fbfc8cb70fe3998e4958f4b4cdc8edeff14f9196f67109a0a6a455ff5719b4de32465374162a25b37928a518c3195f194b5255f95759cb68785bd97c5cc4e126296a934f25b4591d1c17f1945525a39fe55cabd1d672da1e0c6529fb4f29f6791eec5fd4f12c5fe0e8e11f15495ffab0df2bc2fcfe1b8ce519becda1e579ec4ba385f95f47c1896c55257f8a389ed3547b7cc46cb8496a93453fe477b) (k 7 15 0x28ab9acf232dc27f73c5ace43cbc6f8aca8a849fca34398b0d998a150939d1c10a63cc4e1516464fabcaaa6e5ce468a9312e51596bfc5559729462c4743a1e4ba3843cc4e116f43d16460c724ccf2dc8fb9a8e43e2e5e17359d0f232dd2fcf862ee69ba1e5f99f470a299e4798e4b2fd47c5cbd2367ce60b94387f2313743d234392c48d0f9b24d5e17f7b18b5fa4641dbc5ad5dfe8b))) (k 6 16 0xa293631d1d4f0e62d825b6fc5d7d674bd163db764dd36cd9455bed609b67b075f4bef6c70bd2bc575be725be8a0f62f557454b68e5eebeb5a9edf1118ea8a2ae9f0f))))))))))))
(br 101
(br 134
(br 130
(k 6 13 0x50677190e152e332f45c64a333114b4bd3d56632a68e1a898254d3d55d5152d59989515955d5654d32eadd2d2f4c6232712f1e69240ad2ac899a5f69608a5cc5595ca8345262b0932a8982a0a2339)
(br 151
(k 7 14 0x5ad6dab51c8348ce31235cf2eada5c27c87a5a46bda8c21d464655515b39af6a5ac6b2a5e7671cfc52923325c2848a3295238e9234f51560c9fd1d73030456c6c5afc7d45d4570a724e5032829cc56122964997e3fa73194967733131a4949888ad294b912298a7ab58c8a138491324a52da48ad4c1aa8bf27ccb886ada5e9727127499462d666719274ce46c7)
(br 81 (k 6 12 0x141a3a1c9fa5cc51713e67a2f1b17f1d099559b25fc944f88cd059e33d255168e4654b8bccc989192e682505312e6660f2a49b3312d2a4db4b9818915244f194a5d068a46e3b23) (br 95 (k 8 14 0x33e4e51d6f49e97731195cd5fc9b06931274945724a93a4d8351ccf9dd8c9386b60c2ad5f475be975309fa399ea9ac664cabd2d399da1267d8755c3993c5b37c52abe2e4c5634262a4ecaf928a5cee4f330ad5b5c25293118f6337d72579419d8295c3490f6a0ae5110ca4ccf6d9a293331c7f12c45a967b0fe258c62959e4f17246a32889936d13d6c8f252589889926593c8c5651d49d929c8b92469fc75b284927366222accf49d8303) (br 158 (k 7 14 0xcf1569bcec55cb54ce82aad4c2b2abcee3658d539ba669ca7f1951c46ea6499c64ed454c66717236325c681c742d4ab52d379da3b270b55c8b91e4b56c8ad2aca52e531708e1a48b95249db06821b25ac9c98a77338c8ab25cdf52d332bd9323) (br 172 (k 7 16 0x6a98aab45c5598ea51c6b716e5697242539264b955911a093749d1d4c63224cab2dd92950e12e4974a9b225516638cc4dd73508ab20ccabead2afa82468d52e6322559241232418956493c6a91a6296e2e4d91565bb252a5d0fe678b912ead2bec6c18cf418cf51e064983fb25c6872064191a4c4b94e509559114e4e1366aa272989c31b44525a085e6771b49d318c931245413148badd9279) (br 165 (br 53 (k 6 14 0x48c18aaf989474ed2370a8a93919304995283dced4184e1431d565296a5b944649b25298e18e43aacaf295824456e7d09f579825a99c3664ed52669194aa2923295c317) (br 60 (k 6 12 0xc55b96a55cc563182a523646d1598ae46c94a5cd144ed3345525a0a2250632e126e99a764ce2f09084a93974ce7727) (k 8 19 0xa2b8d470aa9295c91ccd3f0c12ae62529724cdc2a2a1248e4fad1159893145e669c86745e8a84a4f9128e999c62b927469274f9ab750ab7095e4654a4e572b196f1926cb84c7456624ec9cc5e124ed2393a54ad8734fd03a38531cd032b93b42527515c6134a6d556b998af2949cae563267312768bc2455c9d2a171925ca72b18c74566227e1227d3193893a7f5b4ec91a074724e318e641a065728e93a468b898b55419dccc64b8d0e25073708c99d8e14c51584a4e48d5b24681d1c918e64195c2ded62d4d5aa94b3318264b8d0e3313932676b19393666245d31456129389fd6c91a0747127918e641a065727693b8c2689f2ded652ccd0e41093acb332cb23438de0834398e3792ead2bcb93daa626687324972d56e4cd234ed254e5458b93c6c972648c5304b72e471aad0e5d))) (k 6 10 0x273371b29cb249daba8ba729ba3699c648ca23232364fd554ed92276c9af93f49492ced33a09471e498a93334ec21e772746e4767))))))))
(br 98
(k 8 17 0x1cd1d46c5738c4392a46c734754697c248112a8eae45796e1cd334392a66a5e13288982e340d2f37126939fa928b72e4c1264ad9b9e422e2d8deb99893225eb99c8af88a022e4c13ccb41fa9f2bd722c9125ad320cd80a3a7eae499225422849f18ea32b4de304cf2f4992b4f32319a51939244e14055e385015696e8d12349c52ea63194d50546285269b94b5454591c946392a43947117084a947391829c9c289578998e893cc451cb54138424d0e51c044fd0e4a9471d5c93d15e8b9474b142284f249d734184aac2461212f49c254222e97a228ec25394c909244af8082ad3343c9caf608a325496a5e5064e8ba4693202995cad40bb1b194e34f8991cc93244795c91b40c9f073488da7ea5d6e10e97264b75a83f6a691926972368ea4e7340c4390a7f0795c90eb55581ce4a96a1291a3a6b234918e655a1d5ec9)
(br 102
(br 91 (k 6 9 0x12d41ae6a9a5c18ec635506a9a362366a93b5511b3199c643989f25d7270afc2e6662e62a96a564ccaf25e2f05) (br 92 (k 7 13 0x1364152d2fd464bcc54913a4dce50926225e4624e99cc60a1bcbf25cfa183315250950a7c96a0a849429912d0f4511021e88a3ea8662d512e5194212e5d585390914d4951b439baac2a14f84cd0e4fa85aa254711b53319) (k 8 18 0x4142846310ea99ee3282d1c1ee328ea5a464e14692e8290531cec464a5265a2234a5356025143da74a298dc3230871ab330e75318ca348d424e4811c3314051a4bc5c0894393f255252d1aa21a46518a53993b1950891b553727427d3aa28e3011e66204fc96d29e9a4a51e579408af9c8a325c4e902a52ae93a669f68843ac631a46a996940a84514e640a9491a8c2ba7dc24dd6f27612bf06f5188d57b1c5194a27c9726ca51f5124b5795654941471a6e8dc653150898a852214aa14c85198e8dc6463afc9ca3292c8dc21424cc6612bd096d151b91a0a48d175f84487234a3434a0ad1265424c5493850152832c8d1545d5e48c4c543372471b27270a6244a053ec1)))
(br 142
(br 80 (k 7 14 0x9da4719345250b76495e21d565a903af8b1aa7474ee8246e4621c43abca5262b52dcd76722e25c7310e3993b035b9031cc7f5596b27e81d1d5313d17578adaa68babcb735d6491a2e5051920642c8d56578cf5aa8c12743ceccf10ec64eea6499462dccf54c9f49e062829aa63030514ca3db0b91a4a332791afc8c8b917248c9e4649d924fd0349d6a25b035ba6f2f) (k 8 18 0x232a4afc2e5495fdb52508710f2328c81afd7241891ae4c92dcb5524e22d6488e23a934a54fe7a48ca3b45610a591cf52a2fe4a2fc26ab3795b5612da16b03b0cbc712248492270a5470a22a0ab23865e38d25252cd9c14a91b456140d7e51852afce217eacc656144a9292a7a50493a372304aabca5245a32db392330671a47191569794725c59acb2b3aac89ca6a88c8d3727228d7341b68d15048d0ab27d724293a4694abf1325d0bf68d646b2824e4d94465a46a8ef213eb92148d274a525a31e476725aa09839193fb3a8c68ae288d645ccbe923864a2469ba82b9354a5091505565c96e57b245fa46244e164e767a7d09fc0d1b96b0eafa8246e46324af2951136464956b9466b22ace136491a32b917288ad54650455f073b2732340d7e2465ac6d3f17270c0e7a1c695cfd034565f31))
(br 132
(br 136 (k 6 12 0x509565a97f555b42aeaab0a923e9122a7490a3aad04a5a836550cac95c5452e569da8a9cc5c275534dd423e92a568bf256db2f14b254895a8a15592b4ed7e224b52857a2d5b331) (k 8 14 0x135b9aa651a5f4b2ae45946e325e5557e9894254c9f4bd929bccc819372ace363d9e324aad05379d84f99f4b172a5a6295a994b97c9c505569da9652ea65e456d54a14c62f2b0b9bc9429885198b4cec228e62a1a082655aabaa94b28c4a8cfa5d4d5f146212964a9019e95c509a415680a773162e96364b99ed056a2545593b310694aad4bd2625ea844aa7ab96488ba7c256c25ca7a98d066f1b16e67a5e22e9ad2c5e95a63cbe6e505315a5554dd562c256a632f33caac5d7f152823da6e938acb3ca5ab35f8d84de8298b3e665557926b4b2629526a98a669fa8c9aa7e9baf33da98a0aa63dd54555315070a5560260ccf5df374b1553f495a9955a0acb592c699afc194952b447aa88598cf6764e53b4f471cdc54ce35beab332765fcc62e31d371724eafa9ba855326e63e753b4c65f19))
(br 152
(br 87
(k 8 17 0xfc6b1fce309c60c7f2969eb8e4693891c154d385a763d83999234f6d69f0a14f4c94fd1c41852afc4e97263c153d91a067b0592154b49666519c62d4c98181128d1eede9d4dcb938e468705a5578aa2292d4e8e52d054f487718a3c557b3f52d4470610e2193ea99c74b49ed621d37095a99c7272964e6229ed1e0614621e976f29ea5eac1ab4b1ab4f4df566b18b5bcd5a598eb3a6e7ee0c21e9682a7ae3206514e1a5d1e46ab183419c6a98e351e329187f51d1948cf648c4b496673b1b21c73b4cd538c94720ce313a5a9ac954162238c6b2564ab72de3586aa0d23153829ab3710ebf9985bcce7717)
(br 72
(br 81 (k 5 8 0x1112050109f96881224d991b04c70978ca5a50ae45c8452e68263d3e1f4832851aab) (br 151 (k 5 8 0xb5888b72f64a8ac0c5a94b4ba073f17a5a9732716ac7) (br 158 (k 5 12 0x9d93e67a46a3a2e93cb434b04d91414b4b55c91234ab30133a31e93a825d1c4fd255726c94b19) (br 165 (br 74 (k 4 6 0x1926aaacc72de99a8e8aae4b5) (k 7 19 0xb1a2ae36acb78ce4fe0c9f9bf4733d330d97ea5a80a5610dab33ce38d933938428a9234ad2d4052717315608e2294d92d62224eab2dcbd929e4318a23aa765e99e2dcdf27c9743894559111c525304f2410f6919064592e16ab748c974393c25c9b275725a8268ea43d0527559743054a4e8a0c0c7325cdf1c727294a3c55562ad6a2ad8e6b)) (k 7 17 0x304d1324d91c426adab92242f49d2e54246868a025cd055627c8d96a3217a609f4d12e5922c71b4fd2719f034cd0e2f468a94c7304b91283caad6957d2d17a5bb2519209194b49732425d6e5c9828727880a32649aaab156bd27c9d1568c93a890fa808b24ea6cb92ed6419359355565298e2ac9f6096a6b15340d235598e4544fd845d3f4d55c96a95)))))
(br 92 (br 138 (k 6 12 0xa4c15414b519146ab0594a93a369136107d22475255466393a3520a4b51959551c49052fec27122e82a5b391421354a2a9414b4fac1156d5) (k 8 19 0xba60a730331c52ccc288a3558ab1ecbd3c8a3509533556afd08b5169699a730506fd1d515bd8d2df3da5aaeae87eb1a28e7a4fd2d6f13edf576664cd4b4153b9c93b9fc648189ecfe332f2661893054ddd93352c95c393e68d0429bbba09a29ca0a5712e639ecd591cb428d4b416dec1a8e1369db1d272b0ab21c9526e99afca7c154b91959255671564f89f99c154ba992338d4b97c9c54c8c99296cf4f21e49e48d3f4d53b2be5593f594395f48d2a4b6ce40dab54c4fb8e9629699c8cab2cf5351c6c6f837ea64f9e5c35acd19984fcb63717)) (br 112 (k 8 16 0x1cd0325c8b2549d41410e3fa0a8508cd04de43a8d42297114644392a8294646a853a9e836a8a972a2a352aac49556c9044a55560ae4ecd6ab529b2c71465b84085a24d4d422b875a284ba849f9b8d128d56638736c91927697956c727ea2862a8a8c9da5d4a1024ba849f2ad92bf13e9e8812ad2e2ad1b2052f428812ad46246ab2dd2f28d8e284714053abd2468188941546269164297a206ab4d83c90244aad2e4f94a2948b2c8a32951b2f4e2c1) (k 8 16 0xb54bc4baf4c117e9f14b91aac13a88a0a4b946bd5085fab288a85aa4a828e02bd31cab40851af4d58c8cf21c3e91a39a8428d42bd2d421d1221cb2114b521481234f21427952439a0aac37c7f559029f60825d7e82a849f07350b042d8a13faac8192eb712a8c8c182ad59208b25d0350afc7927d3d31cc110e9ead49528db29b16a458791a55920a96a92416b28980889408999567346c9725e8b8c834a8c972328522c49946127195248955b1c8d899b1e32a4adda21f44f9a4492b217e9e86d1a6b25733c613e8968c27d2087d4bcb2222828b36d4b545566021f4e27925a7e94588a2b496090325c9192e1171b1cd2f50b04c722444942b5255b2a5)))))
(br 92
(br 62 (k 7 17 0x27a50c8c91aaca293d51499d0499a7b3993c144e50191bf44999355aee4fa0652d415245a579809926ca92a0d3ca4d8ca0cec9ed16472d179a2a76126b1cec559275393cac68a7a9a92d9c9c214657a6739284d182899c1499c8e03170a3a0a469e89ed065a7ec6c26f534156b2b317bc9394d559416da49e9315) (br 80 (br 74 (k 7 12 0x455513f50512b8aa2ee12ca8a92f9391546d27ac8cb963b9afea7dd49dd84d5a09172ef3b49e5a22abbd655d296c4ab66ad052d3824c9aa7ecdfa63846ad64aca4f2d0bbcee5a70d84919d323cdf5f19) (k 8 16 0x5e5614553560a0b4124e5455922b4922e8dd84a3969fad904ce82a8d862a91a8a9aa92e125a4ee8229e70a7699cd569147515346aa9b419194152d2d48e56147418d9238bc04a8a5a3f49a4ed2738896d6482cec21a97271a90528c6ad64ca49c4724e9d8d4c2a6c7e9aa4127665a49354cc5fa0b3b46ec21fb054be6e4d4b2a6a96873acabbb5276b1873576b296e14354993f561a589749e5e828ab5199716274acaba96a6a5652f28d05a48fda792d3846ad670a355364555d4d52d3f491d24aca5b852f8d5cd2ba26515586964fd2725e5e3f546829978217a109326a96a2294a3a874b0aa2ba9aa7e93470a4e4be6e4b535268d47eafea78f2829469b08bcb5354569648f3ec193b45d53279270cc7997a0a51994acaa296951cb9594b551c58a3414ca4b70a46ec24cd232474fa497f3b19)) (k 7 15 0x16a48d175fb3b0122f15093afc5d244a09e58326ab32d09321cab48e4e8aa2f052a69784fccd4b828a4ce431e4e81a66b1a76595055454d4d4b3019189cad26c8b29aa9ea8c8dfa4ed030c7254a492a5993895a7c8e5a52cc948c9995f052732d8b9014b6362ac99a06bf4162b67)))
(br 112
(br 80 (k 8 18 0x49d5741514173606b26ca9345a5867a8f459d94991895d4c7358c55a4e4e2054548d3799c94a2c5c95a4e8ba5e4ac9328d7e535252d2cc89b956bf28d2fa4d1647112462af350f3455064e5254199c149795358e4eab927a5a462dc931265e96e5791a9d2c292a04aca8292cde67190975b8ca40d5e5e93a1474b40d571514192ac280a3252c33105562ad0eb3891c652a5194a4954d4d592495194057a1234fd3351c655b1b) (br 62 (k 7 19 0x2ac5555a68aeaa4c8c0a6f2a4d441e4812b6f22c859aca924491a1e489489324a828ea64e51a2f27916682ab609b210649a46ab266b764c944eaaaa094a638ab25d7a5bc0412b91ab672a0a22274c9294bf31e4f0509aa82ab414a52fda2448ab2f4993664b15) (br 53 (br 188 (k 6 13 0x14a60c16a6b1c9c2c73b93a6f114542f4c94489a80c94a5c5c9ba8b23115529b24659260c6c2832380a7e93a7a9aa6e64a2b03) (k 8 19 0xa5324990935e9b265055a376d36a3519632c2985a7ac2d1232b09c44d4658ca245ba5455c945e91a4c93a4654552c048a9391275fea651d2c20cc9578b65fccd238ca7a2acc72fcb72f6022448d2f64a25c919264e992ab13ab74ad544cd2346e32324ab48e4a4cc91c666e60c5b92745e775317e60ccca2c8d03aaebc566324652745511535124a919296024648d3264a0ca26c653d11a5297e5bb444e97a26c046c99295aae742957ea089d46e468299367)) (k 8 18 0x9caa2a4a7a9aa4b2312a5faac55d05151391e64e97a228ba2b053242f4ca5f901268c92fcbd304e249c81a8e9da7e9ba5e95c4499c5d351565fc94a9a67195682ae764596e2dabf192deada8ea8c444c9b264c944e9b3154a82bd2ad132480a744ce3280a94c113a52af4366229a841a74ab8cab46a17e65134609c49b24e28b052fcab8889ca22acd162e45e6a52d7726c979469d2ae322ae4aad11d5480a2a92a36648406b22bcab8c919a4a94d9324c12f43990255a829aa4a8cab6aa22aab31c529b2649825e96e255569b9054d51956d551bce9254045ed4ba9ac6495269994591a0755c58c126cc929436545a58c9b3a1c5064e9ca6a80a8a8aafc529926089348d5a5bc16f259))))
(br 147 (br 87 (k 7 12 0x415a763c246bfd383fa9835c8c7340eeec79ec819c6297235cd035aca4a829ca33531f95306b91a06bf4f505256ee25505c7aac2b63fd8c8317b4d6b251696b3a7ae3092d2daa71cce76274815143faacb3a32a5a7ae391a1c2674b1fc954f50591905133a5aee9a9ac7f56ea69f) (br 77 (k 7 13 0x5ab64c93046096a2ad0e304c92260a4a97e524ad20a5692b55d78d9324c12473a12b4b193052ff1659292389252cd9c2b6024897e48d3d2fd826c84aa0aab20abd649f46798227d565a899ced6b24c9f2d4ab157234391128359364c9b3813cfe39a4c434cc9f0fecf5f8a2c054132455c660aa1) (br 72 (k 6 13 0x3249927c809924f92ebd31c5092e25d2f4399e48d194f526ad0fe818e66f98e4b93e25e964ed231c641ad639d2d0e19ec94a9199eaac4c9128894b4bd3d8c992b5) (br 62 (k 6 10 0x88a841fe226ca02ad3248090abd1925e92e4cb041ae06ad8a641a961827f514fd9189338c839daac80a822832d455016082f459a491345889b2a5) (k 8 17 0x59d79284828b52acd634495aa8c12acb36d081926a15f9925e9824f8d538e5e20d0355d6414b50a4b49226229c93922459808932249f274bf2ada2284c12d5b3450998092a28a9eab3014495152485455420f3015668215563a648910a2d51655a863212ebf31cab6889ea027918f492658231db2a5119569926097a4bcd55a9562f4ab214d62c8811323591319344c13654a55060d555a358471ad6a4cc6b304bd4f9593551b37d4214323558bcc64992248d956a12034118f1118ed11013ca924cb04d95297c12e4291c59568d65ecdf509920c6418eaa12b5822757a5dc97a327ea0a60a854b4d56a17e9333ca5a7d4a69276498b2608595f945304e397893558e333c631ec9363cab0952fd5667d4c6ccbd4a25c9331c24d4abf27430501a9a0643aacd62e63fb7e999c73b12c7b10e6313b4cd7e932ac55d4d4273))))) (br 87 (br 162 (k 6 11 0xd92969fa06a98e39dc95354cc558d94066635676a9c5ca0a72889b2445414e5354b69652d46ba93982a7b23) (k 8 19 0x16517272aba7f3b1a93064a80a0a1b264c8e5a88a2e8a9f451e7624671d2cb38d74f4389daea87cfb524667a4652a51a441326a9b263cb4fd91a664cc2fe772d8c891cb5338ba2aa511751923a591555e0a12b25133a5aea82c65119de544cece48d4682933a5a2e2968297f1944499c8d259de2c4b6465ba7e8b8e318f2354e77810525415598f2d3f6465bd5b5ed5754e2e5b8c1d2cdf48d5338cfd55e777720222f4b5d4ad25505aa835c8d1145517b39234451545cfa52c952c89ca67253f5052664a97e82a7b1926723446776d2a6495374cd2d24b119d94b4e48791896c8d3f6322a8ca664e62e2325bccc1ee32a0cb42ad411ee5a9cc4499c5e7759)) (k 8 15 0x27f493665e081a96a1aad64d94065b111b27ea22a0c8d1b1b264982aca8a2b2c115a60956872b375193052fc952c94136511b38c113a89264c9365113e94b1fcdf22e91ccc6ca32baacf1b5091b5e5595054934448e5ad91326c89ec6d3fbc8aba64d13644c9b268cceaa236aba5c46d6a8b50c64a298e6f8c737e7f115284b9bea12227d59c6c9833d2548b93f31cdf889fa1fa969e425d1a3da1c9526650cbe32364c19ea95233b)))))))))))
(br 113
(br 99
(k 8 16 0x93d6c9b15a27a8296c3ea0d4e17256962574b86496aaf9069513225c6b64cf4b125b0549a96465052e6cd911dba5c82a0c5292a5a8c99e96282a4cdf3b172588a526cf60c94d9ecfe2c4b5418b10fc7b458a51d4634b8b11627b2b91b1cc5b1116de76a99ec5ecf639a3c8322296a2cde14a952629dc142e4a58d939c992745ac5260fc45e3c58ddd5f2309315c1b66ec6998931eeb635ad616c736ad9f0b92da4c57d26b98b63fa6e418d7634ce762d4318b6a720ca3a5cbc2b4a5918bd344a58ca0a04e91b315459a4d92233612a7305924749d8d7095ab3c5794a4a9a2525111365ca3b2d4b88e95ed1274bd0fa98ae632404b13056a1722e51198c652d4550d8289292a82899cee321398dced3386a6c4da5aa4c748ea0a4c632b921a98a668cc2592b7)
(br 100
(br 91 (k 7 14 0x9dc750d4951717231ab4ced1d45d22bd8935a89ea969f9e4849365ca546b2965057b2447b45d2e872d83da44b3a7acbac69f95952ebe67a2e5b2783ca449dcf44896b4b39c6c8b897c65174951b39ccc8ea6e9aa622d3318693b979311474396a4ac752f96a6626297aa2914764b03) (br 103 (k 7 16 0xbd314a92d45a9cc3d8b529e36670a99d98a6096a304b58d9fcb98cd2563633d5c398734d87326d3f4b07f508ce1533fa823da969b1cc675493e2a58a285825accc52d1d46c7b538b54fc0c44d4b25606ab) (k 8 17 0x2849b1533d936b9172c5212a91225cad44891b89972bd06345c930fe6f92e7613c9541493ac68191a8751c93a072f12758e76ff45d7b25ea99ff4b2d89f21e9313b4b4bd93bfd174d89390354d2f3faae9f854ced5b54c936fb0e5b20c819bc9d92d7fa5c49c3cf62f55724c13d2737c7f4388325cf73b0cd2c66268a725ec5e36a72264b696848912e5b75fe7e4748ea4696c4d098783c96243ced5b44d5316b230ee49dfc4ba470f9389559d1325a5ca134b29c93a1c4aa968983a9bcb9182879dabe496d69715921e3a4764a21e4e4381896a1a8ba4e8e9035aa1e9b13b8ea4e8721e81a4425cb149a06254b150c24819225aae5be4753945d2d42491ad69dcf49e922849fe6b093a73674f676b7ad6878b3ced0f4de068724687c14feab)))
(br 102 (k 8 15 0x28428f2d48d42b927246b148c9729caf40f641b7c9dc6e32828c3cc427d431925d055c982469622f56b3055387a9c5094a4684e52dbdab7170a15cc560a0ca50af63251d5387a8c2863292a1e828355428e92e46c65059d93b0ac6b52c2d8fc8b21f4711a5e850ac51d359168728e2350e4b9186b294a2a1e15c8c35a476b56c4191a9b1be8b15b1329b22d422a51b474f891a4b0112e82ce5097fabc8ca621471950a0a5480f32d98a928aa6aa1263234e58262a12cf) (br 103 (k 8 17 0x2853b4742b67a8994709213390a184cc452c959391b45ca38484ac9d1728dff01146548a311b4d94e898ff44d4697cb493a36226a396d2d422853d9b85095a54d2d1b918ff44ca35a85b0f28b14aa355b041433144c89c64b53fd460b52dac73b23c9b29e4e22651c65314e5012d636127aac451528331404b581af444cff4351d425422969bc256a304ff55b144ee6624aa3a590110e51a851912ab58d88ea1a8494aa114aab2d606b7) (br 106 (k 8 16 0xa1578a1538b15591352c4f4bd6ab914e87a462a69ea62b948d0f45d562d50f57a4b0109b53822c87508fa4ba9d7214298ae556097438a124d2ab957c65111567f8d224e9f8873fa1e81aad7210eab0fa96a54445428789955ac55ed11415096a878a514a5c9e492a2e9894b93a1c96a633d136b1087a5a7e81a1f1355852d566b13cb1223130549732d9d92d44d0d4948da3a1c86a4a9191a346265896aff57b048ca4a86a2a2225ca3a8c9ff2d3f515578952c44a962af1ce7e505370a99d973192d666173312d4a096b01173198d9254b50d4454929492a6a99a1a8aabcb925a589725ac7606b7) (br 111 (k 6 14 0xa94e416b314fae50913e27d424696aaf12346a6e1ad4221d534b96a05c92f4ba08662e4ae469e414b4b2b91a874f42255e43d2745d3656ac55613b49d3d3c893d05654390f58aad4ec1) (br 94 (k 4 5 0xa350cc45894650c450f) (br 96 (k 7 15 0x1523c9722bc872e662ab11755a8c990b94d6368badc44c8726556518692656f110ab2dcb557973391464952723565098a8c874e62a7ea4a93d05562dcab51d171565ba352f96843a5c4f174af4be6e25a92a4eab8789722c1155355abd134be46d1) (br 98 (k 7 14 0xb543c27298c9d0e4c62645e12345fe4c422e4e9fa067b28c995caac5a8ff21d569f13e495275055510b37558ff9688890aa5aacb99190987842aac10e6b1cd5b3395a9f508b9244a1157095a88924e89c251aaf13b849a28ea1a57a6688a5e23a98a841a2978dced03444af9b8509a4794e445e62b9968992e55622f094e56ab7) (k 8 17 0x87a8cff0971ec5323ca343aac2068da44b19891b296762ad374663a25dfeb7276a3a6649519a5887278ba2ad2a51a0a10645c8c4c91e51aac49e2299a6a8ea8422e4655c3c91a1ea094588c1562af25a9dac68ea4e2befe2bcc7aaeb6465b58990f2ee87aae9e4ecaf56d1353f3a2769695ec28ab2bc939df162bcab14eff194df5e43c9d92649e06ab27c55a0ab70a32dd5622c674babece2b43c94689a0a7dbc84c96e56aacaf5e45595e7d2c9371265ba7697a5a5862a8bc15230f65b95d51aae624b51d296a0a5b2745d1b48c378f691c3e86b9))))))))))
(br 129
(br 103
(br 85 (k 7 13 0x2fcc51149d324306624b460d2da216b3164c4ca5a825a90d285930912a1575bcf244cc5276093a4f4a32556e2551342592911114569616a5692b4752ab730682314c19191352d92e114628d7e6096aa5) (k 8 17 0xb5a0c6c2d583a0cac2948da1d6b4b1025acb411ee12956b2324648c3b2049da5a568d13a86afc968c191879174a32544aa1d6a0a547ad56e2746a93b1d13b09212cd5fa2c1c34122d42146c12b4bd9189d4348ea1266a2d7e6325aa58c19194b1bc7094aa35a891a857a434d521aa35f9ac46c6b52c9e8de9da968b5a847ad4d1314ad9186b21266a2d7e7316e4bd4123635916959bc37da48dad6458df872df5f5a86ac448d3465a1c252922b52b4bd91893ade44a1cd11cd011a31321a4ec24a55fa4c9593b22d2b212809a2bfaa85fa8b2bb9ad222666a12bfa591d43452afe822dc23cd5a0cac5e9ac9d99a8b52d424ad4b2b53b23abf334bd9194523cd596a0c28d6e2f65a7b0815bc9d5394b4f96e8684ea1a5b5ac4b21a6b4ac89a471b4988996c6f20cf6c9))
(br 111
(k 8 17 0x46cad886c1926113649136099a9b236879369328ea69f093a995e5fdac43d3662946499ec8715e335164f52622c935f8b9334bf51c8c23a9f4d89b4755e91895b1547470a749893182a74d812d833f8b6538ae35ddc92b06ada67674fd5f1cc286226490f80a1293127235fcec4255280895285014249b5895a3f50f09da4731449234b52b1d26e87a470d1419da724fd3b123239895f256496a434751fa96d2d672542563a7eac422c862477721cfe538aebf5c9252845ca12bf5e85397e4d8bf52cc4b397eacae443d36509114954e1630150458c4553c1a8f3b22a58b85822e53b15e5063ac951428f3b6096b1126a88a4a57c05aaab)
(br 95
(br 85 (k 7 15 0xa4c75422864e10f1d06eaf26e622629315e2684a1498a4e89b042a63a84972b726257a265c8a52848b235820df232265c94a37d7d46474a55bb453d2b42741851347d50c752da4a15922931d23a4755e60d04a0bf525455a24751326ca5214b12bcc188927294af2469eae602d52224c442b26262dca384858a3a46a14c128d5ec5) (br 81 (k 5 8 0x22c25a5645936b71362594a5ec8c44caf458d69598a9318a9f) (br 77 (k 7 18 0x152389fa42a1c4b5dc5757d531bc932be9f11d43d3a4badc47511436463787157d0e57d3e1267154c9f29891a3a7121c9f7e8b3a4e9bab6b7a1c6f57c37d4c1ccb9a9abe9f33892a1a99a5687ced092e51d5bb644350eaf972a993e434a52e56ec113b57c6f2dc9f48d516493b2571d44c91a3b0d3f5156c8358ae3f92631ced2327cb7889271132580b5427d232dd1d6495327cb780a12cd) (k 8 19 0x4ea7ebbac66b29c4b6cf3343cec14e99a1e774b18ca28672b53a6a853cee1a5050f29f4eb7daccbd7c9d8d75306b4cd6f438de334afa5a57230b695adc358969f0b1304cd25aada66a095b95b550e4751319b23af85accda57ab3f87fcba6653a1c4b978669fd3337995534a6c8d5f4f829da2219ab1d315093356e8b0b129ca53890a5b92710d5850e8995f849235c8ad1c4973b2268aa4a9995561e5e91a2c6b2beaaa1e91cadb2524295426911329542792048921e52a2657ac4b912f2b7274550e4750d4557243e26d917257c05aa1095b8e24295f3b12e3f95e4b2126b10b2b64842a8a56abd094358a93))))
(br 171 (k 0 0 0x0) (br 85 (k 8 19 0x1534143aa651a26146892848f2a499174519329d25562d1049c8d274545cd0e22c751368ae4bd2d491a8e8ea5a12b234b50fc789ec8ca12d51324b4b55489cb6f21a270a25012a539a68a3ac53d2566ec50a3a92590a43960952305323444392a9ba47015c9115ab54488c135460d65424497223a9da629ba1286a1e93a467b354474fd425424250644a14c158887c95094b69613f532eac7cec98d1e26c9236b7a8e24a868912bd7247542c91229c9727091d4950e1c31b494bad110d5c94a4555e142b0a4a86d05494463a2e4a52bc66208c1404bad5316b224a5c90f4950ec9125438bad1354c5a5898a44a0a72bac74b923b0925c5295e3263ad11928eb848e97257b14345118eb552a474873567a21f4724c49b14bd30546b7) (br 83 (k 6 10 0x8322c973149da1c4ba4c689825e9114ad25878b92f4c13365a3156a2eea996d871bd0f0669f4a1346362c52f86a0cc3a1e41a4d92b7) (br 81 (k 5 9 0x8d19a5c98a5e9ec9f1a28724c6284bd151b2e45cc3da2384b56c99ab7) (br 91 (k 8 14 0x953548e98a2e51d384c53c8df0f0af629b26aad429876478e64ed6bad8869712523a92a5a950b699a1c98942b16497a2573310c92a66874f4285925cac5b243492a1a8dced451928896a96c75aa32470c3d9a9b15e22c2e92a972769792e370e73f11f0f5bcae2bf4b63c46e96d1a867b2968ea37531425aa1f6b2190f3253b2d52d4ad2f99a0c26c57ad5aa709a25e98a4748d93699a568715eb124a9512b1ee3b2f6495f1aa62cec5d255834bd3d968b9384bd25a86a4ac9254c54f61e93) (k 7 13 0x28ad1254a08e61dccc3586b43adea5c8c182d5344cd4398a8b12321d428792e354bd3246b52c689aa355376697a56ced067b2461ec7e3247b0fc324cd9189f1e3548d20eee9b18a5e8b912343d629b6492325da2930cd4d90649a7c1f8d6a5899b2eb7a0cf61924a8b9669aa9b17a6a9064b9ecc54f8c5504d1162c949d4c9b8336b635ae6a1918c58796a334b5324d5113649725e9aa469ed3747)))))))))
(br 137
(br 111 (k 7 11 0x998d63dc5d5f2666f1820eda75bd7e47a1ca58a756ea60faa725a9ed6ebe9f12d88a367089dc6e12237532369f2744793aaf6489f2bd7a2f4b52c5091112d93b444e75313645a7484d157e04fd42bf9da471913f5fc45aa9322ea9a46445096281fcf7175dd5357c6f24d7ea3) (br 103 (k 8 16 0x2dd6c6b4ac28b272d8d69d9cc4cd8256a6c95a762fc54a5a829c333304ad4d92748c82a669b1aec67f0a9648ad8c8fe16ac92632d465271b08f3fc66d15154265628b234b536213531b24087b59622849231ec6c96a82a135339d14958ad4d8f69d05096ad92347b989c2ffa58a3b4e636cc8d24c7b27c4e91f9b1363de3d2f0b56c982ff999198da8c4665a498d563d83888b2a773116a9dc24b7aa693c663616c2d93b932a67346cfe11127f3e4470e21511b7d2d46ab) (br 85 (br 87 (k 7 19 0x3f5311167b28c52c5b3d8358ea49b448942532428a58e6939ec1ccd685509931265b47b241645e9894ba3926287495e49ab0aa59f4969643d9473129698c65a2b911eb50361792614a508fe7b22ea368afc3d93ebd192ad8fe25a98aae93b453e88962c123452cc998896a2491a3a96aa6222973143d2784b1496949296b932662254a11272a5a250a62c905e3f926b92d63248d2d2a5192d622d5) (k 7 14 0xf6628399361cd0e1cd3e1bb24d5428d5424b13453a60c3c91a56a1aa648f2e1cd93bfa4ec3947b797751d27ab8c9d1c5b28e730d5a3e0ca38df539f9fc0e13fc6ea7cf8e144517c386db7a8e142d124cd5315098782153d4ed25a394eadd2eae2e6ab90a8893f6b93a2c4c43fab6a116c9fa4da2444a94258aa3)) (br 81 (k 7 14 0x6898a9f29687adf232468724c8299a5c97a6c98a7b24643dec4fa464991e8b3fc66a6c2e4a9294c1385096692612d46bfd2f48c469bc7095a5c9ec7faf448c7f55d6f4fd33959233d916936c895a9753127451264f9944993e52ae422d265293e9d688cd1cd6f3fd8abf) (k 8 17 0x25b1757cff0f6466a691c9c7fccd3f2a70f0975761e1fcaeb4a9705757f46379ce7e99cec0fd8fada2e2335b43d6f9198f4cd6b2d6998fc62c5cf67f88d21cff45d161aa8e96235a1c3f3fc62c3c8b21f572bb339dabc8786b1ed5e2fd0f384c545a7d1b067a388718ede12d365fe7307333b3f3b0e717998ff2669fab87b21c933f8aba2e576ad830e17f90f6f58c7f4b89d5547d515531b2931423ea7d2387810c7e49c8e4e2e45a933192a511296919338b93b45d26354b94f92d474fd7fb243fd1727d9288b04a58d3b1f5b1ad6f1fd47919234453b498a5cb51d25b157fb6499a1ea5a464262e325194253ecd57a6c45d532563dcfcff4b87322e4e22e1e10e1fb1e45aaf3b2c6b7c5cff578871578ba5c7f1264fc3d2722e499feaf4da36a7)))))
(br 85
(br 141
(br 111 (k 6 13 0x2ca254a79da5a1229526c91a1d42c92b450ac424e3286a0296ad448e5a50ae410e8f284b964af425ac92d6625c8c7809238cb545ea7640706b392d2f67a3592343962c1) (br 103 (k 7 11 0x932852d06b91ae6458431ae861372d127b9b4635aa73b39d2c9d8e1a1aa61751d355261926291f2355d5324cd73d10a3b89d4992324c85459429514a8e854b14b70de7fb1d264250a424ff314ad30542a3) (br 99 (k 7 17 0x6aa4f073b0d549d5cbd4b44894a29c9368c5ec8d534d98a3055a0894da4c660b73b2f52d4e48520cf453ab74b0c0aba9c90a44d4cc59eace4ef26a190614c8350e966b0a691856a1477418e1424ff1549b295269512644906689222fac4428ee4984aa4c6ba78ad7f8bea3) (br 81 (k 4 9 0xe147509508a15c93260b145098345e5ad1) (k 7 19 0x25a10c8329ee63b90aa9a767324c49a2c9714242a765edd4314c924cd539e0d6714324c7325d924b5aa384c1628bd20cf418268a0d5324d3d3992e6b04b6b61996e863448b4992e41a54384bd315834990687)))))
(br 157
(k 8 16 0x18e679432721e96a0a27ec7a4ebb9cc43c1a4cdf127399262daf65b99e0fe41afd164b856a9262c9d7b20d25638bf21c95554a16fdcc1fc96b1c63b3e4e25ac7ab8bf63d5f55e1e2aeafa9d8351c9d4e5bf430a0d65832829bafcb14164e17e82a7a7310caea239370e1e70d9365ccfabd4c324c5354fead92664c6adec549ce1e49d1632645afd754153d292355264f4bf01eb6116b1414bf21cfe3445fb54d727292bf89ea93ab60e4f7b5785158b1ceee08eb1356fea7b0643c5e594b1234d5a3abe9650549444b586f20ece64f06d5b2e4e549464ffad864afd052c4fe414b14f543107675acaf27106399052c4bf1ccfed58861ff077b1c258d2d8e26ec931c2f5c2439455794abf13150592589aa5e982a12326394a6aab496a72b96f84597f2716c5f9fc4e52aa5b1d9f23)
(br 161 (k 8 18 0x45cdf12d6f837c5fa3afd465b91d1fd9e4998f8b0df33d16638cfa5ecc27ea715c935bc639beb7c76be5ee8e8b88ed7f3e7314d45e965354163ddc4598e18242a227316ce18b6c7a99be18ee1244a51fd9f2705b296c70b54598ecf93a2eff06b24cfd938fe5194504e4fc9e1e1676890564ce54f0f6a091a6aa9e8eab72d1a26ad148292a5f8c5354d61ad052fcd53f8c7eafa6126c9345061ad052553f2726a8896ba79495d52d8e86b1fc9356e4ea2c3c4fa2e7f85ac9ca7c3f061794545cffad9452f7bfb7d2d5e169257393257e2fd462f52b5ae7abaace4b51115e976f10f498aea5eac2256932549218a349e0c8e8bd7ea8a968912f64e49e1f5b0a55f9fd8e17e444933993f2727a7f28c4aa7a51a56c76794147545292649625ccc48ece48e9625a9726098e5eb85bf23) (br 165 (br 145 (k 8 19 0xff08635c9d0f22242a8cbd1a24a97e5a97a2a58a649aa24e9aa5a8cb44bd1129cb147fb24a2b56b62828b9fed12f4c53248bb54a7a2e7f90c36232d1324d51794f3fcbd96b2728270a230fc18c91ab313fd390c1688875e58a6ad16de4e4615a26ad14e1a3abc98931222e1306cbab7275f95a5a92d5c8bf5e927648af6ab7c96a2228a9c9c3773fd5fad891222a4c9d45222e12bb1c888c5459052558e3fce154c8d27d46cf) (k 6 12 0x49d3f45c9731c60d8e879be45a0c8aa4e62a129893118e6f88631caf274262214d7a1cc8337ccf50d4ca38e14244354ebe678e14c4b9426ee314c7398cf45f3e439fea3)) (br 169 (k 8 16 0x2bef6c9ce42be8a5ed46b3dbc8e97215f7b17f6f61e8adf18e2deaf2f66231e8a6fbf444549a0ace8296f9aa7b0f27232eadeec6b5885ccfe435ec5f2b6d7b2e646de3f5dc6f33c9f5f90f6eccf1771bcfe49ab68793e67afc6b8285b64ecf271054de4eaba1e31d2e4dca15558b48dbe326c743cdf17f272ae87a47772d92763d7355cbaa0b112845f16f86212a2c3c972ee4bdbc88a9242a0a69d6f61c1b0dc4994e6f03f16ca750926b9ddd7f271275fb06286b29eb7ce62ef0f33d6f20a87d5cdf51cad3f) (br 173 (k 7 18 0x31c93a1e9307310d8e24e73b9af78311743d83bba8c8e91d638b7a3ac77f9114f4c7a291d182a8d15fa139b7a9eaf5165a5148e9fa15e5ece5fea2b1d2dbd893223453f41227e90d8359c9cdec8b588d53167a4a8fd5fabc5f8e62db3c459263b97e2bd2d524bd2585e90c3ba4ccfdbb1e4e17249a2ca328a5164e9eabc70a02a0b1e1e223272234523288b85bf23) (br 181 (k 7 10 0xdf22c4154593a7e4389390f0524e88c3f26935ec6fa1e63926bde0c6f89ea0adf17e6fb1e8a57511554a0d3470e82a6a7a2aaa6e2e6b6718e54475287564dd45c98cf2dd3e4e2834f5254557ca2cae1f23) (br 145 (k 8 16 0x2628e91da3ce44f58a2fca3415a26ad152d59c96d3c8897ac3b06b994517ec1e2ebeb3882a7b2da7b1c57e7257e8a9693938545a3a9edf14526b8b31e9e2caaad3f96b7aceafc3cc5b262de67d45415245fa0a67d76e65054d13e2b91946c1431c86b14f69e19db297b8b20ac5dcd83bb8af53ccf16c9ca6aa0a9a8b272a7e4ecf272beb395f51d4f6f98b57d6787831ccfc1876c5d3d5d17e53f062fd9f7359e4fbb1053fd1d9c93d4168a96867d1467b851d639464c4e1b38cf60ebe5245ca3b393f4c1d7dbe879452935565d8313d534fe2b85792e63d254dc199f6726f732aa9b911a6a8b6f93dec4e45fa7a6fa3b2daf92da3a1f2b) (k 6 12 0x19f61d7b6fa1f5f24e11d564e6bdd7dbf732e67fcfcb6a7e8296f4755c8b8c7afa1e9f863a1f5fc1a4cc596e0733fd734999f5f6391731dbe57e1e147689054b59e6f98e5f28e67a2ebb92eaea3)))))))))
(br 141 (br 111 (k 3 4 0x12696a7cc7) (br 103 (k 8 18 0x1230b729cc699a46c919246850b253722f2d23519319874dd3d21e660cd64aa450af4c72b6465b12330592509fc1b249202655b8a9569152a50d6097a2951d334454a5b65424299b314e4d14065a4b4ad36456a3aa12f64617b4148e32424e12956aa3034a5a429b2a96489dd4c3ea4b635b8b72551a568335825b96b2d46485519cc092868cab72b4bd1b28e9a26698e5ecb47099b19519ec53866cb5468c891a6651851cc59ac1508d92843d5aa2c4a90e918c91be7a2950122a5697aa148d3d0a55e95a63a47190e12955239ade474e19c873424a91ac6fc1ad54693) (k 8 17 0x4dc878a741a4d5f52c5aa5a49a66ff0ad4a8b92d4ad3ca9723172358ae5294ecd053cde3dccc4bd6c2349725a4e4648dfea312a50886df8c735897b7866b246cc3d4ec192d12d2153b649aa7913b60d922b3534dd0f6c80b0cc976a9ac29dab60e764665a3bb34e619a354cd4b98f8319a4a962571b21e4872da9d0631c4b4b663e1c6f2770f4de66344a9365011364e83987a42d058a5e860e82d94058268a84689833fc6b96a5c344c1509015ea5b0f1b254ad46899b19518735bca756c9dccc969b28c96aa3458c398e5b20c1ed925e98f0f06a9e4b6879cc0239ce82b7b14bd345424b4c74b8c78c896b156a11d84a02c587a8d26b7))) (br 111 (k 5 8 0x384435c254afcb917ebd0bd709525ca32cd126c7) (br 103 (k 7 11 0x4e48556cc711156e8a7ea5a63a6c26e725fd8f57e5a57d8f2b2b66386097a5f98f8f4ddbc384cd4c4ff45931385190876095a5b4dccca997a4c54a31d3640519669117092d284bd1392dc0480aa4e12aa9eb65ff4b) (k 8 16 0x8b56c18c7f24c314fe6f95b361bc9fbd8b9add8c06fc7897636c87b66a6c3d93e49c3c13c673793e36e339bc399fe3fef27b27f574b1428784fa6658ae48f43499bfd0f4584fd6cd6234bf1425fd6d0f3d88b3fc6b0675f8ee418b1999eef6172508d6c12f43d94abf1424aa325cb342868a2853a5c97ed12725c912c5a58234b92fcbd31b647b132cd4dabc21a6610f26c2b22f1eaf88b97d6c259fe11b8f3fd361de97330d94697a2db7658916433192b4bcbba1e2bc39e9c3697d6c51531c7a5e20d737fcccf60833d917333784bae4af0b92d8bf5dc561d48d25cbf25a1f2b4ccc58debb9fe578ee7b085239fe57a2d26c7)))))))))))
  · exact (br 141
(br 151 (br 105 (k 7 12 0x14f4cd354dd3916a6399243e0d9512643843acd3164cec7e95a15aa147d3b2b8a9a3c7b158a1208da99b3c488ad3f542244a1418fd209613f4da24666bd0d758535409655855d509351d4492953b489654d64299) (br 101 (k 8 14 0x1530c651a84c92baad93326651896822cc5c86a388ba25989652cb3190e14a0ad2ba9759aa7a2cb311335b99e5ed04a0c870a10664adc64b3f8e2cca32dc8733cc9cd94433cbb56d664193d56ee622abb56ec64553d56ea654e675926663e8252d3b506ca4fe7253d65908d76767b0106fa84792d4279166f8cc83438aeab8b99cc8b20d6e294832ccb5638aeaa69893954e1a8fd7c5a946752628fcad2e106756b57323e4e93) (k 8 19 0x27a98b3cb90b59fa89a7ec99d842a769158532ca85087d48b257a284992d4b74ecbd7095a4edbe12ebd2b4a92d4b917acd6b88d11b1f11a932f41ed221ec934e9523f91656932a10ada5a72b56789dc7cca99e3f4a59da4d8e2e4850bd42a96c92d5b2b31722f56614ea10ad4394e4eaaebd33421d2127542b70a75096aab97ab367867a663992e5495a5a8cf66972a126299a729eaa71f215ae47c9315a418f2bd638a10fb4b2148d2d5b2a3059b24cd33d2626499b244ba4e9bb3c90a66cd508b316a99b5ce137cc714e89b24cd5e89ea629fb24e137ccf3367653d3f54d5b2c664d7c59cdca9966595693ed2db2bb))) (br 157 (br 160 (k 6 13 0x5857555438c93659a65555638cf7772c2baaaa2ea7e95b3d21ccd4854bbbacc3f4ad9e93da58fd9099acf2cb312b2a599a566ab3f) (k 8 16 0x29689d54bcb0abaaab3d4fc69a27571555c56689d3cb5a629c9955c5014c6aa2cebbd5537b08bcb5b3d4c4bdd5535ab8cd2a4a529c4d26aa127abdac9ecb7ad2b3a96ab8abaceb1a973d2af35263554e6ee692624e696af913ab9134f6aaac87e9b25eb1cdf2ae5eb2c2ac8759a6689b3ca5ab2abb4cae296b3ab26b1564b9a65a9b264c851310890ddc6357c6f21ccf18e93ace33eae57198851c4eca64fd4e4d24f51312e54a4f572aeb7ae68fa4eb3d2cc299eb4d64f7650c932ccf1a6679e69633cb324501175319e893a4c5d9ec5dadcac9a4709b2574a850a0298d553d668c9384cd33e2753166484932556e4d85995b4b1e456c851367889b3d76709be2edb2255592b2a7aaf216388094298d559a8d)) (br 169 (k 8 18 0x28cab10a6b44ccd0a1324b54f6ea44d5a9cb849e95a9113d659b2abec45688ad9d02308e1388cf2dc53aad43812d2c9ab667862208a2308e2c0e446848333f13311769394e699ae20d3335dc25d533b889a9b435d6e834cd7a176cd28d4baf8af9c47097ba516e70b25632589b2ec5ea7ed392aacaea935c55f2b8c749c3366253e7e5554f8aadcc6176b71443688235d0699af57114e5d98f5f378b3126455365dadcf61a65d9d43688241a66bd2677122a99b845dd7d5b4f8b327eb7a028ad2c3c92b592c6a34f5560daafd2c36a66b7a9f3d0a735f764cd664cf4aa314a5097a9cb359f41) (br 103 (k 8 14 0x19b5757533555391c6c1ad6c78aba84bd3e96f234a232ccf4b2af3715757457bbcfc9099a2aca3b592152ccd27a9099aa5ddda624d1f19aa132dc63354b62c9ba9f75b989338c38e96871c6b0a726b16ecd4871e24293a569bdd4baac27e904ba8715d762b09fa6dc196f4fc9099b575956156c9eb3ec3aaf8f99d042851a4faca26612e87c199aa352d21a0d7c4dd3d24eaeb9aca65856a857a2a4b5146286ae348ee2d4a5658a1325015eaca4926f6110e51ab432e6e93a4264bf68359) (k 8 17 0x284772f4adaaad924c324bd599be51975699af411c6cf9575aa6e23e835cc932ae9fa9ea5acc8f97a6c98ea319263b8e821af5758c66d75550599c7774c53f648d95d97a6f8a92e59a4fc7b2cdaf41b58bbd2d39554296eec1a2a98d06cab714120d7a5a97624d925dcb34553f0a338eee59a7e8ad056f591965191a55955b289320ca358d311336597a6c99a28ce3bb8bb28d3338e7e8a8a333662b7a08aa931a0b2cdf364c926664d653f5f)))))
(br 126
(br 152 (k 6 13 0x2e4a9d85795c5511224a97250aa228499ae4b8b668e34d13978cb604d94be836d23454d3b5c8b9509b2a0d544cd274bd726ccf469a6e9795f5d) (br 89 (k 6 14 0x486929f92aa594baaa729ecec9ed4d1d1be4b89dcdc8f31da60a14866ed362cb927696618509b2b999cbc52d339dc3c9daa61225cd455d5653d54e5f13) (br 103 (k 6 13 0x4bc93a6ea08d7556669f9174763ecb11f5559653cecab27697a66c323a90ab645c8f4766e23f2121e76a0a6623f5397b4c586669fa7a9da4254e5f131224e93211248ad4c38f95249e26e3) (br 159 (k 6 11 0x14b15697a766fc4c9786ca0a8ecad56a9a8d332262e592a99ae2e58e52b0c2a45aa948fae58630d8ee30b748656a5aa69da668fa7acb) (br 180 (k 5 10 0x4ec30e92aaa7b1f4748eaa654d7671a1f3704096b5323cc769946899872f) (br 173 (k 7 15 0x1130934b9a671a265dced471772f25687a26ab17e519be4ed4b28d3d658a594699a7acb2fd4b172a6a3a5e2962e6d28e5e5569792b8ba2444ce39d8bb4f4af44ea61472b49c69c4d562de9997671a2669a1e8fced2627acb44cd98b86faeca32fcc718ed3979ec4e95a5e92f8089647f06244b92a54a4cd134bcbec3) (k 8 16 0x54d4b28c95a768fa5ed324f1318e549a6e30bf699466192b47d964ac69c7dc68992b23e699b26591f61cec4f5596597a5f9b31747431da689cbf0a17e61b4c95b1cd9256cb13b4bea2b2ae2b0a3a30cd94752fa4ab385e58c2ac2bab3ab2ae34947490af33d564b2a7ab3d077a61454549485422fd122ecad2f532d3176d926695a4e80b3abc91e5763ecb19671b1f5e52ca325e95a96d318ee344cc30d9a890290a02415494bcd94754385d085fb4ca3256cb38d1325ec30a127b1f9d895d94d31a5533662e8e98697e1726a5)))))))
(br 111
(k 8 18 0xadac72745c4e97247d5f63a6e558b387a4ec30c34fe768e8a14c44c4b32ed721d8ae2e71656e6e86d2e5e30a80cbc4b88e93a6ea5cee3e0ab49ced318bb2c1872f49d179b9314de7647ede43d568691ed322e30ca33d865cbc5194947d87474ecacc75559f8ab18c8334d2e3342974155d8c28d7a66b0c4799ad39886598669cbcb72ac5599a619a7478acac24ca35f95e599864f8f24c91724e8ba1eab17eb730c9f5c89128d0f25d3f2cd522772743c95a3e9727690a2e9ba3e5054b93cc4a5a42296b730ccb8fa4f3f64b8c2deb3d94b2d553d4852b9d8c39a93e4d4b0cc62e4c53b53c2cb61a4949a8a9e9da629aa746197659ae65f13)
(br 101
(br 151
(br 149 (k 7 13 0x16145cb74dcad17245d46a99a69b89328d5334cc34789315c7f33c8e1868f2cebc4fd3a2ecd34797733e6e63e7455e2a67a7ed728245696a9c7c2bf6d45565576c22da69d5d4ba983884361675894e58f31) (br 157 (br 97 (k 3 4 0x55c7f4fd27) (k 7 19 0x2679f52d5749d3f29693825e96939cc3fc293d47ed2bb94b98a7fad15734d0db0a92a8932acb4aca90a9cafa47cb3436ea5463a9e9d42dcb347d0d4c92245d2721c3516699214b75091d435654e53a412c6b9a675f)) (k 8 17 0x15749d1f434d74c4b4c5c45d57b6aeab28459764ba02b35cc8fb0d720e65d92e6853f57d89b6ab28a859987852fd594e6caaed853a5cd6330c5186b47d868bae42c29ce2577b6ab28a851ae661a7361b2a6a9dc591749c67a7ed72cd3116e8bc7ea635c61ae65989eaba2c30cb3dbb0e7335adba2eac97e972b28b97ed39b85747d5b28298e148aab6afd645dafd1786d2c5da724e51e8ea2a5454f525154e42cca5a5a728ea2b614e8d761d1722aadc9c4fcd757d1f39adea656ca52b6b30bfa0a9ea9a73154fd722ed57454a0a934b49d3945e1a2d46f27e8334cbf57d8f33)))
(br 147 (k 8 16 0xc327d1754c4154ba993353d3d52e2e27b774fc739da1447676a9a0a52c67cce2e99266a98a5ddd574fe768bab40b3575dd3f9d93327d774c62e8ee74335054856521aaaa3f3d52676ac93ba99331658691e6bcf4a9cc62e4f4cd525598ee4c5ae82b29314fea68e94b8be24b597755d3f9d9318bdfc9da2e5acc3bb977c985de776b45d53ad8a52fcc32b4bb67867d062b752ea8293b54eb64051267a629fa7b39) (br 139 (br 156 (k 5 8 0x9ed5d4b34c28d324e9c25e992cf0b99e955669534ed9331) (br 176 (k 5 8 0x2aabbcad1d0cf56ecb2123b3719eadab2596425bd69aaccc4cd7e829655b64331) (br 186 (k 4 7 0x4eca5aa76925777296cf16599d6c99a6b57) (br 191 (k 4 5 0xa8aa733256999339da9f57) (br 196 (k 4 5 0x4ac67ccca9a569aa9f31) (k 7 19 0x2ae5797669a5ca52ae5da673113b4adaf5292ed0aee67ab64cd3bab92b4dd5d4d78a12255a5c9e8d2a51465db3f76990a556cab9a7774c9c44eeae5daf6999354dc52ab667ccd33a72664d53b4ceae4f53542ec4a993e4deeead06995f579d89bb4c7328e96595bf476679d0e3b2b7ea994bbba3a2d7334ac90cdd354c9532af1d5df62256a5d95774773a5dd5b93)))))) (k 8 16 0xa0aa74b485492833d475391ae5196f47c98a3b5735c5d9eea655c8eaaebe5ad0e23a45d5d4b2ed6e52caba8c6b96ebb6795752d872b14ba0ab65551d95a6b3f2ee2ef5753eaa67a7e55d42242c1d94c1d5535989214fd390dbd856f4b5ae3f3b2969d95333d3b30c61d5d3995cdc23eb7a7f41c1835d372dccf8fd06d62734127ebeac8334a34f54b33e3f414e6a623f372a654ccf8fd5d3982a6a52d3931e7733))))
(br 151 (br 137 (k 7 13 0x2f505334c9a8a64ad57456d644c95aae8bbcfd471334cb4270acb494793f55d155d565ac88f58d3f55d474ee622af6d5951528eb2a773140d8456f02b9a7661da74c51735ef628e6b93e8baed2bb1aae1b2bb2b4d730e4f530a35d825d46936b97a5f862526a32f59a619922cc9eac29ab253235cbf30d5ab9) (br 105 (k 7 14 0x35ec2810cf45cbda5ab695a77370abced3367a2f0d17ac723e939ae324b0af464df502296bd55d492971f4ad3b9b85a9a4d747c932f58e9915a2b66e86a145a97a5f94b8698ea32d625cb34c57630c9899b27ad8a0a8f6128e63e649ca837d2c66bd4d379595b2cd1f35c2947bb59165dab7614348ab1e668f) (br 149 (k 6 11 0x2e4b72d4a54795ac752c2b71619a67a64b75086cc555b25ccf478cf54dae1868f98aec275875cec24798e5caa62dcc7b19634846ba3e988cd872c6c391c5cd2c6f2fd86a3) (br 97 (k 5 11 0x35c4997a8fab4851055eccf57d16ad8d65da3c9f976b718e5d90d47d0531d5b3b) (k 7 19 0x5ec5eb1c9eb34cf21a82ab49fadc638c74c90a5ad6e5ad5b21d1e0d95957357c834797ecf18e6b97eb3454a51875ccb6324d9379065f9ec47a149dae66c972708d92f58e6bab41dc832859e3d94a8aadd77332ca1cc6b96ebb99d2c22d4b679725f99a6b98e316d959c5eb1c7745cb709367a7e59b5d76a3))))) (k 7 15 0x25d26a98b92554628d0f61cacafaa68ea57332cc33e5663a6633cbf5195e8bb8c2bf41998e330cd32b6762a68119e9fa2ae12caaacc48a91570b2280cd467ab69fd044153227f055d56f3b958d34cc416a6151adc14cd22676a3870b353d678e34ae7e994c64e34c9d95620aad28da671b3c2d4b92f547318bce513))))))
  · exact (br 135
(br 89
(k 8 17 0x156c390d0d534ec9d8c0aaf3b27e42d329b134d5330cb2923e9a8c390a5226e3398f2905b9ba8e639271d47e7611c672ac9f6993b89b7c2767193f2969831e7ab9ced674fc9dc7d869aa668e9334d4ab89bf49da422563a94860642aaa528fcec9f54da628ebbc84a5ab72971c4433aee4b90ea30b12a4c92e67623b3ba99114d529a589dd352951d1d50e6655adc4dede66d5758e3e55d6349866a5cc729c26d4f31c932b65299a6ab714f26d1394a6a99a7c365012f6529aa22aba993731c669922647b0bc9b638a7b1d6f338cd366ae9309337a9c2b52e6f98e1ecdf53aac3d84cb14bd1323db24cd34eee10ac52e4bd3352e19b1f17a5c9b2649fc6b9b8933358e874cc649be6c98e5c99a52d213369e1212c45ec937c39b34c7364bd156419067a1624a972c937cc72f4cd4d8c7364bd56ade771b)
(br 75
(k 7 16 0x18eb727a24ca54fe565e9c24d84dadd8ea335c28dfa4fe226f8c7324a9b5e3616e7328e96ab18e2dd1b37d573b2bcbf1579d93e518df236ab21dae4d95e37d7f132364acc737ccd3249fa997e18a64cf4df535454dd118b91132556e3)
(br 159
(k 7 15 0x2bf214dd3547c31622b08a494262c46d630ebe446ae57e8614ac35ad5f5bcac3147ed2495a6b55435873b2769599b331fa4ce87130cd294c75b8d9294c7558b754dae89c6c2ad2b25653bf5866399a64a36e3)
(br 82
(k 8 16 0x498b52ae3651b1d33252a5a56222936393ee344c4f456cec3c8a25a91b932ac90da6864465649ca39985c9371f11655d0caacad13046ced138face86e84a1e4c47e8689a534d5ddbe09b6f91f1f24c852bc5cbf44ae92aac45c6c312b6f9c64a895b7e02509328d8c35bb346396a5ea6657a26d906f90a7eafcab2f5423e8cd44858b0c554f6bf2f55a6456124258a242d5124d17e44964449c45f89a579b2951f67a48455b7c8523c284792a622aa9647198e479c49928c50bf47d4f4618639ed7eada485598eabab51b37e1ad3)
(br 68
(br 173 (k 6 16 0x35cc755cdf14337e769baa649d454de227ea3e4465255c8737e56d311795a86a34cc27cab6296a5c890a8ec52d5a66698ee32866f91f4cdfb131434cc9fa9845936d738e2f1b) (br 187 (k 6 14 0x2764ee9ab1aa6a591ec31bea9855b7e76d326e9ab8ca30d3a9a76a5a26fd2a6a5a771126a9b8c79dc6d2b) (br 194 (k 6 15 0x889fa9bd248dc749bca4a19fa8dcf53324e8fa6e94a3616150a3e86b4e7646ca39993b898c771890a6694df45169543195050ab56a3cb528c94c45874d) (br 201 (k 7 14 0x1be4c95a7eced4b13b9094b28e3f43292a5a42a1a6ae31fb134cc629534ed8f1b09aa4f5358d472f7431fa50a3e86ceda651a66334c77193b8989ac4d6354cd30ad8f8d686ced332274323ca328694c45874d) (br 208 (k 6 12 0x619568b9fb3b52ce344c5e9b263c6c90a53114cc4a5274dd331b29fa99454d56352d3338e2e21ad32ad139d8b54a49ba76df23ca3445874d) (br 215 (k 6 14 0x28d354cd17276a5a8671a26df3f471a531117a63c6ca1af6a58d32acd954cdf265113f676146ad3f66634cc7335c61c26bab4cd276df3f62619b174ee374d) (br 222 (k 7 15 0x242ad26e4ecbd94a2e8eb7cfd2428ba3a94c44629b26397b1b2a6bd9378da9627abca3e86b4cab9d8d3998cd35e26334c7719212d2b58a9a591655a0a3c96aad0e28515a99a3c99a8cb0a4294c45874d) (k 8 19 0x13b4dd354cd17090b0ca755cab44e76484e3565539b9132273b2f6524a62e8eb7c4a5a689bf48ba3a58653111534ed8a6c93d4057a4ed8f1b086ced1b66c43e0c8bdac9dd955f51c4a52749a2f5327da646d4b518b12f4a9b1cb92fd56334d7898cd31dc626b1334c8f8d686ced3310517d811e4b556d0c2ad5a8f23ea324293a531161d34b7a968b9fa38cc78da224745eca4a1a268dcf5be23adf66843676b2b06b5abea3893a4d17a993ed328c8daac6bc4c6698ee32266990d9da661e4b537e864794688b0e9bcb))))))))
(br 166 (br 47 (k 6 11 0xa5a764ecab4d52961a26df276fd1726396b1b4442233b45da634d432ac9ba6a99ced8645cc32adc645e367b) (br 40 (k 6 11 0xb0a92868de43b4c508a12e636ab0bf8b956e344c6f929325fa5ba22c3095435a634cbf5593b51e264350124e94ae586226df3f51146dc67b) (br 33 (k 7 14 0xb994a6e9ac6c445a73b4cc6698e21592e32a643a8e9dc4c2e5be33a1a3890a479465ba22c30cd5b98e6b8c9254c72fcbd2b5a64591b518519069ba871b5593b8988fa2289a6a90cecd311e519fb33618c334cc7334c946dc67b) (br 26 (k 7 18 0xc71265e98ea322e318498c6a14f49543676a38de43b4c4dd3d8da6a94a4eab1262fd118b956e3157130b92f5be325fa2e5354cd295ba22c30c93f4df9da4e47c8f37e6e526229aa429488bd4d475ed5b15a4ca227eceda630d3b51d2945c992de665185c9a72745d56094a66e1619425e9726bab4fd276df8995314e63cec5cc5c4dd3655ade36193472d66fa22c32ad1746dc67b) (br 19 (k 7 16 0x55a969da2661b7c71986671c461a148f264a3444b716231e1a809731b09351e2620ca344cbf55850af4cd324bf698649733b13a479be88c9c8f91f374d47094b58993214a53361888b0d1756cab46dc67b) (k 8 18 0x37cfd44447e7a2e65234d439ba6b1b02fd2655a850d69cec2fcb53352769ccc5c99a2e59263b8c7e8bf6fc4c434bd2e5be2f4c97e8b94d5334a56e88b0c4f5454d6a655d379da2e998ad23e86cec8727c4cd7e5ec5c99d1da65194328cd35589ea967e9bf3b0ad9da86479fb271559da3ea5a864789b23d6f372d69da9693ccd350a9aaac2a4c4452d627099a64c852961855ed6bbb0c9f24f532af3b51e2619a639934724c2c4a92e4bf326d66fa22c31a6ab45d1b719ec638c7519262853d5246397b01435a6404809731b558cd324c7718fd37e261725eb7cfd252b7445861fa6fced274dd114d5214a4b5a8655af6ad850c7d0d9db4c4a5865b947330bd2e4d75693b6f9fb1313e6ba2e1929b4dd435b86b26f5b29d571b0a9619a6638df669928db8cf619)))))) (k 6 11 0x37d134cd2b1294ad176f98ee322e99a8c559a671ab4a3856b4e768bd0c14eab27ea63662f1b17b11)))))))
(br 100
(br 152
(br 111
(br 61 (k 6 9 0x11f34c8fa1b53172e349c2c5a6559362433b27dc71b2c2a68b152e3e9792f8686556c5338c9b8dc0ca993e5452155d6952e76414d397c4c9d92f2fe829ca972b) (br 47 (k 6 10 0x13b21c348af58a0a9bc5d471425c962699772f12626c9d71976b712a4793a44c834d95ec32068da2eab) (br 40 (k 6 12 0x1472ac2ac9357cb751eee571263796e55d4c17b4d5095e6910ea78a13150a2e94f254b9a68959cac4126a1255765c8c758889ad28da729334cbb5392b2ed6f2f12a4898a4353a5595ec3) (br 33 (k 6 10 0x2acc52e4b7172a70b25e8ca5ca7462972b110a5e8e22dcc51c4e65c99a34a84af16f2fc93ab8b12768a314833f8b19098e97) (br 26 (k 6 9 0x15649d5c4ed1458c84c70b92f40ea869a206c216ea12c4e21423ecd43914271428a72bc9d2f6726d) (br 19 (k 6 11 0x26d1334cab25e570cb48aaea2a4263d7c719a665b1481926af2268d89323cc729c9f718b12f4af6992b46d035588baac9f2bd962748f27cab2bd866d) (k 8 19 0x8b97eb7927571624ed1447906539363a92a868952850ab089b32d1334ca738a448ba76559fc2eac242c8455b1c2bccd5098a15682a844a98ab10c481073074cd2bd42108ea40d84920ab4ed426292a5c927624d561ce853a54812e45cac41db1a334de9aa84bd0af508f221a68409ac7723c1892295434291041884259314ba2dcbf204b930c5ba7c5f9724f96ea117261ac4e211b4a6d2c0cf5415849ee7595142579565ed95855350a55ca74acbd9c9b424eaec6961a2a426384a855a0aa12c48124e2450847a84412049220441164ba0afc4a84434d0669254240843611423e98a851174eeaaa2acab0ce4da19)))))))
(br 101 (br 156 (k 5 9 0x958bd7cbf4bd3b17e9dd5495d2c5c862208e24a96705) (br 166 (k 6 12 0xe6971e4b32369495647902952bc22e6f1552b0d0e22bcda3a8514aae44a9729d25e49d1b4852fd3885108853795525475c6a842fd42bd) (br 176 (k 6 14 0xb327cb9276ba9ecbd332524a8c52567a34caf8294552c9734c934f65f1f2524a6aec3cac9dad2a5a6eb383b14493595454f65f1b282afa668dc34515659785da560b2123650d334faa655e5f17) (k 8 17 0xa2952444d2caae9648ba7682aca979f50d05d1b5722e495409174bd210a42e934953152210e4acace322ebf5089d122909f50d31482a844212a3112a38cbf50822189246b890b63f916122d8a5d6e409865f9764a89792a82cac5db8cbf508a12e53636243a5e9722e61a6d6a5988be278a28459a442452e59ad445caeafa548b9b73a7113d94a4e8ba424f499c1521d392912a5ec172647d2745f3a2ac9d08b2954efe49c34aa717a185993a82ca65e59495cd4b489a5a52aa08e33d8d95d2a76d595412a694dfc508e2498f36b26ea0acb1bec92747d175052f2d2ceb2ac2af2b8abeb2c6f12484136a1256db055976285)))) (br 91 (k 8 15 0x33a42943b0c0d330d3c0d2a5cd341373331caf618b312a599434d2a6a3a9a9b4e6060aac6d5d3f4e53331dc71f03ba2c586967b2fd3b819772f20aaaa825165e4e4e331c9998ec38fcac4153b52e56a192b4ecb39792f57e9b2126e99a9a908b0a9b0397a730d15f4b92f25ccf5d9571715559a969b9561422429131ccd5997655d85392095521d5f4dc3797a2f6de1d9393ed2c38972cd1268bac4a6c8536585891619d9398f9b355139215665d9374b12a86972215892c44162a67699e9352ac9799a58d049e99a81d546ca3e81aaf4b958a711f4eebec3ad2aab22a0ac4a2aaf4b23e42cf49bc85c71b) (k 8 17 0x4fd5761ec23b86caed6b22ebf13176618a169a832b0cd50972628b92846a084a619ab78d293d5d1f36427755b089ed8682a5a6e7b2493d4bc2ad2a5cd5497cdc97d2c34cdec6b825ea829ba3c1ed2a5c94e9a2767b4dd4b9c8b938c71a3cba5345d2ae6389f9bd841226293a53926c22eea459cf49b1694e6764fb8c5d91649a26599614e4825a67a4d9c68f3391757c49942d31818faca34943414dc5d9c6679663fccf4bf0e2c4bb69a964ec9f4be6e7b3886c8fe99aecc527a959c655ac47190eb3862942c5da52120d2ea59359bacc598b24e936bd42c6caf))))
(br 103
(br 134 (k 7 16 0x26e47cbc2d69a1a8a131cc529c81274b524a722e89ea9f415555f3392f4f4b5389375553d26f214e5331b1765585496b3d8d92171829cbcbf81adc5b93e5596617e8b2ec971f4755098a27cbb2ad3a504711a56acb) (k 8 18 0x334cb2de831b51440d13979458d945594509571d6591b4752147d137e8cb44ca2cbc89bf6da9c91b3f539aa87ed2c8759cbf44ef2c52564ac4bc7d1d59d0e515174a51f4ad379794b34d5f1973728b1f4ae425f890a3ecb26481adc8e9455751d5365e4755d5554d6692b4de431b44d43610fdc882948b02246c220a8221499909c20ba3a852910115172248b02709448102eccdb4a65c240b02a08917ea7241032cba44dfb9148b0270de4fa268abc84e11c27d2c85994e9110a5e8a7488b334e5e2649f2acbd65b14ca29c5dd445b93e59a4481214a0922a8aa4438d65f88569a2646cb7718b327d96c5534e33d))
(br 89
(br 137 (k 5 13 0xa1314b92adfa4287b4ccec9f1358dd4cc351c10495164b91c30d2848697250d854fb497f2f) (br 141 (k 8 19 0x2b341144b12444c9fa9c8994e52a4e4ca484912c47ea724112a65c88e11446112a5ac84b214d6246f4ad042092a912c4e33d048b84716067a6451d4ddb158ae37914d1c682289225054b5a424cf6a0a5e8edcd5925e7fcfe7b611734fc7facaab97a9f9ae7a55537b3941256b212ab72acff27855cee96116b727cb093d52d59a0cec8fbfd0e5153923aa2a72a0d3c5855b3f68258459b4cf4505619ea9e32cde5e13b2c8833d25e7fd86422f29cced952ad62c51614c8fa4a92f5c49548897a447d334338fa49a56820ca48c7c9340d62b91434dc4bccd8fa9e7ea874127655a871d2424846b45b09412ad4d4d499aaa84116548aa3ad356e26eb78e9610a12a4f74d4e4a59415867a710d222a3acb26e8ea66764f55952cb1a9832c7cb9d6cb4a833d145235415cd4b7094b9dd8426ad64cd3e5f0d) (k 8 15 0xbd062ccc2d906c713e975b8a17e832a545313f4acf44f4979da1d0565c7c8f84a99a46d547d09b5cc7c58b14a15b91f53d9703282a6a8ac294d23ea79faa2b165225cd3277299e9432f054ab24897f032ae6392e81c7c6ca3f2f5b84de532f4e5325cc99933614f425ec22d49934e9fa467b1f65c34658b732c9dcbe6e10397a642665e8523c99a06cbb4865c7cffa092f2e5fb1d18e30d3b195967e820b230d164214936290d4ad84a1978b738dff21)))
(br 75
(br 134
(k 7 14 0x27e7b9d8994393eaf9568bc6c5d9a63b97f2f23c4988ba55562d58a4f94226d7645d5340c935c95e38d035fb2c4f8cb34e5e2bcb92fe2e2bd0355b7c54d96499560bc9b8d91f4851d4a5530712663647d1d4a6724869b3b3fd17718536369ca3e94b8c9b2fe06b7)
(br 98 (br 180 (k 6 13 0x5ead8a62649f57d5b71aaa38e6f1b23669a7b2f40c65a063b8a134c9f2d4b171c7c9aa5f130b958942fd) (br 159 (k 5 10 0x499568994e5dcac5da273d25e7f9dc4f53740c9dc7d6e5d9567fb8cbf) (br 194 (k 6 12 0x113206cb1c71b22edf1765fa272f0b92ac7317a06206cb2aca734cbb958df4bd033b97e37c5ba768bc6dc64be2777) (br 201 (k 6 13 0xff4bc93aceb6ab697a5689a3eb0d2c48a8a4bd6a909fa4e51b4beb73727247d134be7a4853d2fec35f2268f9fe1b65355) (br 208 (k 6 10 0x1071b44c58922a0ae5c16a437e4270964474c2a09427086b21c9548d848fa5ea2a428ea836d122b08b244c917094379) (br 215 (k 6 12 0x659772b08fadc9f45cbb8d89f6f91b4ad1f65b8c95a3e772fca5a822ace346e7aaa8e340e6e4acfd46d2f89a3f5b) (k 8 15 0xe12bd4504c58942fd15e509632113254ad46fa727e91765a5e1972b0bc819dc485295b99669956e32feee6d26e9092fa2a96164711fa89a5e6fab75f2c25cb2271cdc90aa2b0d2e7a26a90b2c89bf4b7b687fcf48daa7294d6aa511c65f890b4c5dcff8da5e93d0445eef4b9e91740d2726f1baa8ab242733fc58ae4658b128a46562aeb734c95a5ecb40d5b8f93b46cfd4be27d91fa5a88bb7d393f4cb4bcda17e90a5f6117f911c33d16b791a8bf32d1b37d2f288fd2d49585e40cee2dd1732cd32adc65f9b45f9c65c945486c25873ac8a264a52b44ef221c733867a3527abe8e340e6ea58cbb68cb3f6aa51bbf2cb091f44d792433daf979dc893c8539d294f4f56dcd91b40d1f28b13c889ea5f5fc3939be95b121bbcf51347e96236aba72e30a1486c32b2fe6fbd))))))) (k 8 18 0x855b4fd1021c33d5457111b2067ab127a914ade49c91b44ce3014a4581385513ee75551c689c7c4ada4255753f52258de67b91282264a91c2959e96440872909552895232cd921523611525f8df44c898b7b98cb37a7f3d4a941364639b33d6153f56ec27107f23656c7f23e568fd4d6310c8fa36936589318d762dcdf1be0f73b57ca78d96c37d3f8f9575bcbb8b8b745c9f8da4ecb11b3e99a5aa4c4ac6b65a3e6f9ddc623edf156cb2568fad2b72660646cdf4be26b916d9aa9a5b68ac2a8228b1d236a6a8b2129e3bcbd3f25f4113f2a5c71f242a8a96a0a8a9fcad13b091f4ad2723626657350659bf2bc4ac27e9614ed16aaa1)))
(br 159
(br 54 (k 7 12 0x151604898cb51541509054a52b6128a59545b0b14a7a369994541547959414e63e89d545892214579104e1244bcac52a2d4b138863aaca72bcfa30ce35ccf42dcbf81a66898df16e49abe4798f1b71857adcdf6185cc6d1f49d970d) (br 40 (k 7 12 0x5b67b210c09630d5569a42ea42697e30d2f4a91b4bd8b6108f2fd52589c44e91d4c95657962b917e578b14755655596a123e89886a8642489fa6c8c5226a2d845c8d4c84b24bd47b0cf42444db08b22651d509730db48b754c94a3ac33fe6e0fd5ca43612860a564b096270cf5715442c5513f4e193a368fce5454d6aa7b) (br 33 (k 6 12 0x28e9da5edf46c61a7a2acb9718ee5fadcfd0ee93b2c6191315f570e2b0a9b452272131dbe26f294851f4f490a3ee32fd6e24e9baecc72dce38d8c37e93b4bd967b) (br 26 (k 7 13 0x7732cbf1c24f539208b7bc8e1b0a54651265f996711324297e5e9522a5565895ec51f45595e47ae41dd765f95e55996a11799e89a148b2b08e2328a2aa4bca7438ac61a2bd8a206bb334af2757215e54b149aa9b9d5e42ece390a8361555427b) (br 19 (k 7 14 0x990bb30e7a9512a659c42dcdf4a91e2ecab2bd965fc344c9765e9865497e5796223ccb55b144bcc747532618bf5593a5895eb920649d1f65a26a12da47d1311390a6e8fa82a11c41972144d4295b09272832b1ff372971f44d8a47d2b44ca6c9eaa164a1265391c48fa4289d844c9be7716289b8cbf8687e996c354c71bfd2f51e7a7b) (k 8 17 0x2151f3652a5f99638cf44e5762dca93fc878d996264cb55b145585dcbd1d4c93a47d6257ae44bd768997e578fd44c9923d5654d2f65a8447d6e89a5e1c6b78d8e215ea12e4e34c8e34792f40d1f49d970d25647edac292b47d1326e25f694153790a82a11c44854295b085df0b41186a99ff37242b0a971f11fb4d0d136294153569aa895074b08a44a88a1e8ea6697a4113459194712427d10238922a889358ae67a2c4c32bc8731d8525e99a3e90a27610bb2ad6e4c9be49d96899dc619973d29a46e8246ed2e32fe1a7b1610a58a314b22667a16440d852a3e9615c551504b15c847aac5fa4c43b2d42434c527aaa94d8696438ca732cbf86a7a2a58b610af3350249c31a8a8227562b918a4c9faa688fa9682a6f21506c2aa94d17e719249986a84f619))))))
(br 166 (br 47 (k 7 12 0x24f414e43892a4c962254b12a45852a9d3dc342c4b99ec37d62072c3594a9962c4110a4ca1626d2fce25ecf4a09612fc5b91e389b61a2272149d374d73a46d174870a49edabc9354dce158541aaa8427dc6236e323ecb3d836a971f3fd86b9) (br 40 (k 7 11 0x24258c342544d86d84585735652b3d07b4364270aa2aa9646061a9cae270aa2095264db0db086d2c5513867a711563a8953346d40961b886d3889d1e4711b5622ce93cf56da8ae425f214cd3754ec217f4b12b694dc389b61a9a89ae04e1586aaa1) (br 33 (k 7 12 0x11f23e89a522d481274b136d54196b994a8a90d856d1020db413c9622362ed6e6f99773156658b1369bd594acf426e6525541b0b3a24361c2ada506aaa111765a36389621c4b9274b1484e12856e284b96f82ee764faa697c6cbf1c638e369789d94a42b725238eaea298e90b7c5cb2cf70d) (br 26 (k 7 13 0x25f21504a0a7250543552ab9d0e19495550e14286ab795b44e5414a6aa4e529ceb0ab0adab903bdcd6138cbf1bd594a8b1329213a8951d4a7204af274992e4b136c3447ccb3427099640aa3795852a08240a54b2328998de950b14a9b4e33d) (br 19 (k 7 12 0x5448fa269484ad04db55089a6638ae652a2a43615b4368f2a0aa25889ca5e659bc2c4db735652a0da65ae4e33d11f44d17b0af2aaa8465ae6ac8a1264b1328991e895268a92e4aa254792e89ba84713a9615e4a12e53a2d4811c240a744a8e29915ea12e45b9425797255ac4db0d) (k 8 19 0xa2a6ab11c5715448fa26386522e52923694d04db552aa0da20a823892ab994a8a90d84b0a5e90a276d102668ea2e84fa0499368f21b4b50da81a0aa2588e12c4588b13d9bc90822a89c24088dde4b958dcd594a889a2f731bc36ae4e33d09799497c8497d06c2b68a7e04e123f41aaa843c8e22a4491a4811e6e6ac82fc4234a847112a30a04790c23ca64b13282b95ea11c4792647a2bcb131c791763ca549a1a4992a4b92a8248b154a54792e8bc9a4792c2650d2408c2a12e53a142978f34b142908ab414dcea3845b9561894e38a548115e2bd6e38a84408e2b50c2408c738942992e44856eb136c349c8655049530247e835567542282aaa870a556da12a26d8411081384b14a89a41164255c2be8af384daa18689506d4a9667a32d132ac65b0c1633d4364e49e5e2f6362be3e21b2f899ed7219)))))) (k 8 18 0xacce54124e999fe4a656899398fa368ea825051dc2a5eb917290a276d26aa093547d1b506aa90a84576528daa289a3aa2a8237d034bd4346c8ec7d13508a12a4e220a8eaa2a0a852b611a6a19fe71a068d85fcde4e46d73aa8df21ca72fe5637d0346ccb4ae3e4be26c5122588fd081384fa5ea65392084097a58904ca268bdd4857a64852a4b2246c2244b13894111e24d8aaaa377315e3b2f57211e4ed8aaa997734acf42665e4d9c62a6a5c9d1f4bd9640d136fa370d)))))))
(br 95
(br 137
(br 111 (k 7 14 0x5bcf6379269aa437709398a5295d5c294a92e4e12c48daa955b484db07574aebe0a5a2ac33149e0a15c9daee971710286a5224d7b5ad5b4ac55d2669ab73b2eebe2c4a90a151531b0a045da752982cbc978a91c6869dc5190e1709c3724257bb94b4fc98cec71c852b4beae52cd360d2f4164ec3) (k 8 17 0x2cc5095f4861a59b3c2a61a4cd2750966d328e2ae2e539055353f454a52cd5a22d4b2ed3b33849b0d3b3888ba8a366529fa4e9ad553b41456ccd34ca55362eb5d2cf6116b59565da775f2d69a8ab8bd2d0542d0c4ee1a948a394769a28971873f18757176b5a56ab916a310e671425698a7125286a16be4c545275292924fae48582cbc9b0162509c4a398a7690d149d95256a4293b8d29698ad0571ee569fa7690a4e2765ea113a55a5e93a52a9679297095f52d55046ca53f49eaaad6c8a5cc41632b71a7628c7198d54b4aaa58a5e9f9529da43450a94c6ab2962c44988ab45ca29772f157556c859a24a9678226629ea4293ab2ab45d2f19eacad2afb8d8a284d92c45793e67b8da6fd))
(br 149
(br 152 (k 8 15 0x14728eaec4455ebaa8ac2364b746ca42533d18697d75493c9113f51a28d633fce34cd42445355ad7ca3951949112e52f4d5173fd29afe4488a5e4ce8e31c49a8e7faec9b2ac97a6acb30ebf8725e679154f48b99e9db8cc70a55848d314bd449b329afb4c186cb2c4e222e52a52cb2c71232cd9b08c32c5be3149d2d471ac42ad3a58b66229c9fb550d29f9fa88945528cb3f4d34ed7a668a2956cb335420bacb4bd392151140961187394bc66adcfd5c87eb4cc72dd63051615c9b27e8df93a2341) (br 138 (k 7 11 0x25e8ed4559089366c29a962a89612c542ad103549b2588df44465ddc7b1be88d94b150d54a1947aaaa2bc9555e4e230d2f17adf409621c5552a2206ab6150ae44451d5b8589b2ab34e8e22465544b12e586196a1585393659f49) (br 103 (k 7 16 0x89404e10ce4ba2ea314262cbc38cab274655b5423e87baa8a4a824dc87386daaea84506da7d1495053730c87c294130c6a52d555a38ce12ad2962c4451a064d90171adc4754150843ac2a1386da13738d0e2f9564d94aa13869258449d434944a029e855a8b494f4fa0a588a84e14f6aacb) (br 159 (k 6 12 0x94cbd2725e88d1c4f4b98ea722fb3d2351d576521966298f49586235f0b940561508fa2acbb38c9762d05052d62b6ab38cbbaf97931587371be7ea8657d414e47d524a13162355) (br 173 (k 7 13 0x1c2a8a433d5b41ec972955a3e92a5ca0237d1135de428a8ec5cab659176fa5e40cdf384d388a847f850a23751fa88d25333d93928ccb369574454b551526194e4997631d56518ab40cd315737448da284a92c52ec5) (k 8 19 0x5065e9321c7b25e3d8aaa829365cecff1966299ab7133334d3508d6548979567fa84709527d0faada48a15c8a096a82d0c3ca0a5ade46b9e8a0a860214130d895857270ca445dbf2714311aa8a32ac5c912809032ed42cb30ca18d63eaaa5491750b4c9796ecdbb9111726b206999be669a6a10899e972a4d0c15ab92a65237e4e88d57b209a5c95b49243614044154ba1cf45bd542267a5ca92504df384cd34d42444d61a749282cecf4fa55d11aae17962842dd424d30ace8d47d111a4ab434d4b50a8295142b9094a43412d505a18b5416f33d4077a1133d2e549296829c2669a6a1297791425c9f4889ac88d545051d52501659862dd9a2a4a169ddf5e1726b1727d2c256af25ca02a1d0850903c5cdc6599b0525ed355726a5))))))
(br 129 (br 147 (k 5 8 0x33c6712e9f8c3a6a22a1ab456cbc22586364894159e4365ecb) (k 8 17 0x5347faf3434fc2ddb26199e65cccbb99e7f9439acc432d37b0972585373fe86274519beb93fe632f0cb5293a4a97a5693d29a9e87a46aab01315522053d191b3967010a56f98a31547314484f8a36196e55b2c4396e4fd8697b7c5b9966fb357211aaacc45bae4bd13f2ce8650eaa9eab5b3290bb32e5e25eb0e0d772accf5c56598842a942b53b5559e6f9a6a93141855a890a565986b915ad994c344dec2a18b119e619969d1cc54d846f97665cde9250d375958a4dca32f48d274951464ed3f4dd2f2acaf52a8450996298ba5196eb50e2aaacac512f6f92f6998ab112f4ea6e55b666233c98cbe2a26e52d557929a9b9052554a2257b3131653110b73fe86a78b7998cb5acbb9789eadcdf9d89ca233b2d72f29f33be9114cd431772fb985dcbd3b446d232da71d)) (br 127 (k 7 15 0x71c9d29484a6ab71729a49986599773322ea6cec9d8c7998d32acc393852b4cab8bd0c8ea864a6664ce4230d4319ee3938a1a66d32ae2efd05eab5a649a862ec939d8ad50d6661cbc4e521a59c65d91d484e32ed871dc1528aa97434e49b3f5a65dc5cc7998a5b4cbb2cd4397a8c2a4c5284b138cd999986b7) (br 139 (br 113 (k 7 16 0x7b6998b432ee1424b17c73a1a8e938a1aaf314753949ec6272ba98b55262b092a9e953059d82ea36ddc8d474975296255cee6edf13349d424a5274988d14adf314cf9dab451abe459434ddbe5d8a169a4e49d579d89f99b2c1ecab2e4a96f99e51a6665adc57da662a76adaae2633b6fa4f11) (k 8 15 0x13e97a8c67dcc5195e6fa4e2b8aab7d27498a5454d90f69f3857743146316c3d2cdf55c3d87b47556af25327a1d6c3155a126a51edbe126df49d572e74b65cec3f5b26689b4ec8709e1ba767349c3d8e65b11d5293b49cf649d3ebb28caf6598b332aa9b8e63347349d16284a9365154c5764a53721aaaa6ea128a94a6ed9659450f6a19be65a5f370c5449526cca456996519630da588b32c4be529ba1b4bb9894a6eaf09f1ed777753d2712fa28892a4d99494d33c67ddd2f9ba1b4bb59454dd6b2ec3666e86d2ec61ecbb22c4faca8eb2d2f0a532c9357ac64da8cfd998a1555314746fa868ea5e88997372237d15552961406d267a9a9ca5e5559655623450b12352f56c3676d3)) (br 153 (k 6 15 0x1c661d3461d0cfd2625293e4359e56ccf9db2c62867c9c871fd5f24e7313ac76588b19d6e7e93d524cb518671dccb20b270f6c75d92931d054551d5994531ca33f5a72f) (br 151 (k 8 16 0x22c7b4fc53d2d2707711c5759c936f98e9f96e93893aae8b37cb1a5c4ba8e96cb13e5189fa1aec6fa7eb3196b59263db56c99ab29d86938a2cc54353cb0a6290a9b374550d1966cca527a58c749d1db193753d1549d435f5294f54931eb6d319e6f94b49d57658b7b18df49cb7a194127ea0a86b1aae93b2c93c15264dcc725d660ceb1b7d3f21b27618c55854b26edf21aa5a626cca5274745166e2974549cc7a4a631114a49d0d50b2da73b) (k 8 15 0x2b7434e4cf19e62a22c326c679864150aab2774b2ee37a8e8687b29a4dd1252a7ec39d8c3a5b7cfd18e2773731e224286d224a51bcc327d47a1a724dd0d6fb4c14a4f9ac2f10d865d89f1054757270b0e866983d912935bc6190e449fc1ed7752aec594c3aaa6e82d6c2cb5547541415262950e972973f9d96330c6c9c2449433b67b2c4a537adb26bdafab9b06b185cd0ccba084594e418e7771bc870a7bbb7e43e6e96214cb2d557444446aa9ba974d1b4a6a2432e9a9ca22971119b9572d4cb446ab5b1969ccfe76277114e45094acb3f59e06d55cc76fa227e94da1d544858ba6aeaab99e5a9fa88d2ca1d068ee3))))))))
(br 130
(br 92
(br 99 (k 6 12 0x4cc54cb3505318fa66cb26ebb19698c9d1513b49a924c42dc7d27455962d4939bd3761cac16a4bbf4a32dccb8fa2ae3) (k 8 19 0x12b44cbb2ce86a31764ccbc819464badc55ad64396e9985b92e439275f5ac518af5bcb340d2e49d4c99cee3e584892673d4c4a5a6299ca65e47d3130e934ec24d2e99adcab9584b95e99adc97a649325e99a7c4cd2f4f93249d4c57a8651aae2a12e9f26250aac27ea643ddc98cbcc0a833b938c0a0430aaa52d455be9a9ca2a38d84a2a844b94657a4e1bd5f4de67318bb2c0b649cb37ea5c4bcab81a869da4e999fc8a8998ba8c9d65af4911fa8f9265b8791bc49e6232a7481a9693ad48fa8d96c30a31fd3f8fa4e52c27ca325e9657c7d1525f27115a5c5d96156a31463fa7e93b0cb9a9265aee56262d4a7a94a6a56d0c49d694c4f69f9124b966fd15722d2e6196630e7e4fd9358d7693cbe26d7))
(br 152
(br 88 (k 7 16 0x5bb3461b7cb50b53f45744536a2986599fed30a74dd33718e34cd1e59b1c9596689b5c28cb330da647855b0dbe5e8c32d442af5ae37c71a6f9d1855b5bf4d4bd3966a245b53d6f823ee320537669ae61b7e9a335461c6c335cbd88a721c6c335caaa9a9ca5ecd11e6fb1ce2651566b8619572b4cd8e44cdf69a541174853747dc645d4659a06df4bd9a5a96e5e9faa1) (br 72 (k 5 9 0x166712dc979bec733c1d4856199e891fa256223f512b52845b6225b5fa9d8fa5098ebd) (br 64 (k 7 15 0x12e2c92a932ad6a4f8a557976cb1393f51119651a22a116428c71a846a9e9c56a5db3c0d2a524c8d2ac9528d6a2d55ed325e3f539348f613acb19a7632d113f542bd0a11f53913e9d8facb578cb5db34c7) (br 60 (k 6 13 0x54ca6a225190ac329c4bcfdd0a72dc8a6b2d39b894588ad46594e6b98625c9d2d4a52fb52444fd4e6ce32e76bd17a9cb342dd1338d6a539565d9be6b865bf57a66a84c7) (br 56 (k 5 10 0x519fad337ccf32c67939719ae61888b0d96b5196dcb344b8fe2dc9f2556a6b9be66a84c7) (k 8 19 0xff21da6b329c214a365aac27d66cf196889be51b0c10efd699866583faaca52bcbe2bc971fc3a08242c4451d487e994854dc3f92e36a3cffb38cb9daf48d1113f5855e8ca3ea7465986952869cb72b885351e4d0d447e14958881454a5e956b888449257391a6596565ec45964bc8d7ead45354a46894d848523d395eb342bc8733c45517718b5216562d53644a94ab658368facb0dafd5e8bd6f8b727c89976bd6b85997acb2a647a6f2f17adf66a8423586578cb37cb6bf47ed9d3b5e99a15657912cb0bb2ac9d6599ebd17acd509845990a7e865a76fd4e57a15e5991ecb2f5423f539043d34fd65a844ec447193a4aa8c5d5a98e69))))))
(br 80
(br 107 (k 6 13 0x1465e96f4b37d5797a4e28c9749e56cb09baa71117324d6390a2e8acbc1467b2d6b6fd9591549d2ba1aec8fa2290a6ab30abc465629b615153527e6faaf4997a3e2b64f13) (k 8 19 0x111266b30ad8193759cbc8ba7e5596699a5e4cd354ad2f25f1181adc33c892cd15bd8b738c864d72a5592f28d3b2bc25d5a4bcad5290325d6640c975b95e51c7cb293e97c844c94b15a4897ab64fa2a6796638cb34bd2c7f25ea322e8aa42af0b72d65e95c0ec209f4ba9a28d9e8aab4ab15eb723e9aacc38d5e2bd274ba96aacb051caba4a829bcad13889494dc52d865e38d3340d2756d2b22e9da6a939159594b5512b8ba2a9087317c95a965e81d8490a2b4965aec485358ba062b4a52ee5e93b7c88af2ab897166a32ac51a3e2ae2b496592b44d37206a2a8640e6e9d90328e3e2ed5728d158bb2ec247d154d51749dbebd1762f63e90a2619721456561215d9672f242df2568ab2e9237c45d5e59b2eaacd))
(br 74 (br 170 (k 6 13 0x4ad2788b1cfd37cd734c3d96634d4a9918652b8470a7415a99b1ce137d864cd2b45d6e5d92b44dae55d393f4df69ac434cfd1c4df28d8638d295b976a9) (k 7 19 0x1669fa9b2116288c54978e390a66a7a2751065c7d1149d4fe0b52c8d04699be5b9c2639ae658c73fe4e9c8bcc7cd79b8d331c65c9e6631d534de5e23ea54fd5b95a2e34cab38e269486f946c32d4b72ed533d0c735d32408c72d52270888a945d234388a5308b588a6444a04619a637cff4bd8e9111f4e52f61b855b61)) (br 86 (br 176 (k 8 19 0x38cab699973b4dd17455594acc6ca49fd3463557515866785d295966119e4bd961748d948cb34cffb8c8425d036797a294896f8b31865e96b132bdae0ba90a24a525c97a42cf2d467956b369857b8d8e911411c8c752a2a4e4659a66bc442cd866b99e47cd765ca5127118e5a85594acb33cbd44a044b94b1fcd340caf658b334d3f5a96e2cc97294cb5d8d32457a25e4fb2cbb2dc409224faf5be2428bb4d1308b4ba7f2b6b91f10669cace363a649584494a4bb2c48912c333e3e25ec333d2b898528caad92e9cb2ccf44e2ee1) (br 164 (k 8 16 0xa9b1e566b9a681a2631ca5db65f116042352f639be6b92f27d97210ab6996e6f97a34d136b852cac95c842de57151bebdc7d8eb116d534d211a6920ab24c8b6cac95a7e90a277d4bc97a074519e9d888cb37cd734ccf2f4c20b3bea8aa69a46bc44e24cd394d6e21c6c335cbd58a2428cb59585299f2b4ccff9086f27e44966c32dcb535c5a92ecf8f8a9b0ccf2ae26e1097b3e22c08cf4452b4be82a888fb0d2b44dc25d97a6f8e33fda6a9) (br 158 (k 6 15 0xab1af373fcc718eccb42c48a6ea4aba9a4096471a0996c08cb33cd770c7c5063e9bcbca18a533d3f8fcac719be545ae7099f130d74c92226ecb44dc258c5c5a52748a8329) (br 188 (k 5 10 0x45d1540d2747d2b24e58a8a40e22296568fa528a95355) (k 8 16 0x9aaa2a69eccf135489c254acca8a9a3c9531517a6598e9f94d4453548513599515662a12b889faaba446063e5e9faabaa59e410912a59e2a499598449711a444ab9bfa1242acef51548891348e14550224f41565154d5213c9214554d4d53234cff549644fd33a2899d16d28a9454ae425c5699a865c84e145511aca24295223c9274551158952061588d2548f248b0c2a566d3256c7222abb3c822dca694ac3166c732ce20c74cc44711e4810b36998e911a6445154890265d04659be61b84b355256938912262a1972f889454ae42ac915486a249e821524c9c311099386567fa269ae0467c0c549c2af1c2cbaae449b8a5c7d274ae826a6428a86796641a6ab250722244b1384a0a769ba66958df33e5241196958cb8aa9a4dcc78889dc44cb949c4a0a6791aa8a1899acad3214551385))))) (k 8 16 0x89d4471282913843f539679c26faa45e9be25e9cac586308e267902659c21bf1f4d5130d734e5e8aa7211f1f6fac46125e6b99e65a56e115752e569ca7e38cd733d2b9b865cad378a8cb8186bcad4550d3b89835d1fa29cc8f2753797c4427d96679a63f65699865d1537978fd33dff21a48c32acaf33ccb22289a5e90ad4295966f96603b1f2cd9e6b8ca9d0d75aa64e12769ca6e95a2a30a4257b3495a767fa6e9c8b6c465ebd1669599e6184bd176f8ba912057a4c9c210281c7d2b4bd1330c915acf6c28915355))))))
(br 105
(br 170
(br 108 (k 7 15 0x129a6a2a8fac2ab8a6aaf2713f1f5894695a26ad16213eb333d5a162ad3896a31cb3478c8cf5294d53251c6c254a34f90e49d2b46d5f55893aac879db2c8fa6a998b1988cf89a56fd1592c45ac4ca3568fb11) (br 88 (k 8 18 0x98a2a95a26a30aeced4b5363e89a4e9aa2e9592bb5917ab94d454b39cab4939173fee629aa1266ca45eae294bb95aa194f4d5a5312667627cff8fc6c2ecad3162e55c91938bdad2a2a8449dcc7718a59a629ccee36898b351d1730e3edf29a16b3b55e625989ca7b3b57d4d51e3e4d626958b58bbf49ba2695a4e639865988bcdd2b2cd272d542284ca30cb331ce24ae92236408ca55a6cb36152b38e6212e6d61569077c29c695cc455acd8b11) (k 8 16 0x1965199eb511132d335d99e37ccb5995e2348f28c8d9966faccbb6698515646cc44c6228fda49733d8a2ec812accf3142ad765998b1328d5a27c872cc5190ecf196a55aa840695d8ab445671314952d138890279568a52052a49d3353d2b0b389ab54219e52966a14f4955a89a9be51a36a14f47d1c4a76687e861c2942970a3889fa9cb3ca891388acc46e23696298522eb553602990875992a4f98637d4628cfd578b332c61a54236c30d528cf2cd4230c5f1fa51b3c5192ab312a89946a55693140d27206b32956a9124e89a668fa364f53b4a54111328d5a3e8a362c4466ce42b6829491328e238567856b0ccd07944ca3568a350a0266b3e9a14648b14cd4b848932cf21c8d226ab598df28c991f511528ad46d1128e2aa9)))
(br 165
(br 138
(k 6 11 0x161525314344ad39b08bd98a1aa4a8c8fa929892b4a50d4c5492579f51dec95935988cba4a1a6d0a1b08cb86a9298ccc4a541b091b4bd1132e6286a92d9)
(br 166
(k 8 18 0x97962ad1e456aa43c96a1692d46b4091ba1967811847fa52a1c867a891fe94943c0aa2a0912711811c5519ede44853744d5a30cad5a8522d4a22b4ca0b544ab4d9b4a825052b61097a8299c7ec2586869b92f4df3a23f2f4ed3349d37c2af2a10a530cb52cd5a30cb52ee5e9c89d956b32d6362ccc36f82553e4395651a85970d236519faa3a86a2a829ca6a998cd32c1faba39e5cfd6063e28cad25456aa628a644a8f2cd2822ecf2a9948892c49516299284cd90c045894a5e8a3444cb5a8956ca8212744d3ea3a5e559fe678ec7f9447fa5e46c97d850d26ce3cd99c35cbd57e3627cff37e3e88dbc7fd0d422f60331)
(br 152
(br 136 (k 6 10 0xfab7a87691c65adc561191448915e9023c8b0a56bd5099b2ad6f50d626cdb4488a1529b258a875d) (k 8 19 0x3fc21cab4ecff428a338822a1471625613dc6c21a9aa146cd849ae2546147616ecf72f13514a50a4455a8ccab0a869b50a3893d4bd95615455b71210d94b1240da541286c2df2be2ac7b1c561a996153d2b97a76cb17a6c996a491b4dd2f4ad1f2530150d13ae91319d0150f4a4bd29ce92950cb7a8745ca91317a6cca497a5689a5345c296a4dd2111f56d1295cbc95d1d41b6889a568547c5ab2cd99e8b14047d9abf497a768da7a95a1b39))
(br 103
(k 7 14 0x23ead1f48fa4289b149ad248fc04a2828d8581205019e91f1a4d9908c516b1f2cc813668249d3728321509372833d9ac6c4a53b5063e81a563162e516373914554d37629352055316d56d154217a81b14a2aa2a0a86c248527a4cbc9b8b6cdd2b56af2121b6cdd2b44d7962897987372ac59b8e9311)
(br 89 (k 6 11 0x10ea3a6e1ee06999478fcec99a7c4d53e9ba66a3d4ca0a424dd4554eda264a92b495b091f46c8750921111c1a3f3754e924ed2986cbc14f3b54e36a3a2290a862233b51e26ab) (br 82 (k 7 13 0x2ad434928aae8a3a49343fe9294e745254226e142c542711f4898c39089f3fcbd30cf2bc94658ab4952f21fb1f1624f9867fd0d12268b2388b4a83671fe8bd0c58c7d5a2a63ca82cb2f4fb3d08ba8596588a36196b0d) (br 75 (br 173 (k 5 10 0x292bd2c50f2f14997e0c9798c86a927b226ab0cd2ee367ea72ff) (br 194 (k 5 8 0x5ea431b55c9ba9289a56fd236df256a4a1b2f26ea08ad36652585494365f69) (k 8 17 0xab27f2e53f063fdc6b794ec51974f52b2bb064ad9735af429ce3ab8af90b347e9114be426caec4dd0347c8dbfc3eab32f629b22648121c8baad965854f2373d27b015257a4bd9b69101526d20d79760c7fb8d6f29c7fa5f69628fd1fb213657625f6966f2c8d9fa9ca229799655ccb2bd2166894a0397202a4dbd835e88da5f2132cfd5d8c526481284bb25eb125280a829aa92bd25ecdb4ef432ead38e6eb3ae689913a4a5615e6ce44a497a6c9e67a27a86c6d1347c4f57a5d99b173fca4a1b2fb4ebcb6a2695855cad37808c8a4279694a294690df48085429d12808b2515067aa4a5e4861a2068f89dc6dfe1f55997b14d9156cb22e9aa52bd336d3a127aa9a569792fcbb067194e162fd514d95d93522ea9cdc8ba533b44d1f3fc86cbed393))) (br 68 (br 187 (k 5 7 0x2436d16290cf490c0549434445864ae8e435499789f2bdff5b) (k 8 19 0x2373d18a66ca47ea93354cd2f161a2ab2a4a42aeaca9a899eed1f9ee3c5868a9ea6aa4a23751864c9563da2cd91b25ac344a4c3af91f444fd4e68e46cfd7f9355265f5b139a39fe4d4fd4a65e2c3452db212db352269ad248dcf50db4ebc9095f3fe7a4f54594a6a9792f99880d15594f535ba8c329cab459b22d61a25261d7cff2c294cbeb7a123e9a9fe485294d62e29e36979294d51b4beea45cff4bd162d61a4d5496c895d1c8da3f5f1faff2932fade4cb08acdb50d596424ed7144e924ee7a948a4cbeb785)) (k 4 5 0x1772727ebfc8fa2693d1c2f6c2b995b2f)))))))))
(br 160
(br 108 (k 7 11 0x2b5151434f55a8ae442d2ad3f67a591212344ecf2612c55a7ed249792251d849eb0a8a93d457222cd6d454b52c85698491204b5b0a545e8912d4b14acc45891a2b52b32d2f3f69233c8d52722c292f47d2bb094d3f662a1) (br 88 (k 7 16 0x4b96652ab412246b0a88acd5a411272955b910b3569c45992ea1454559fe31ce33fcab568ff268e331cff38a7b4929a59ce34ad2f889fa3f52b310354f52e4f4a222297a4897527424d44bcf4da25f0a4bd1bb491b2f4ab598fd49d1198b14a19be57c87262ab2633b262ff8da5693c049791f2771b18f152ad5a47cab1665dc6d0a3fc28636a1cbd470d) (br 84 (k 7 17 0x4451d46c8da228fa4f4d29a9b90eb3a4fa10cd9b8eec390e446ce93e14a292251ddc1336296a358d8669771b38a9a133629771b428c38ce2394f1b51851b167225eac9e48da5653a8ea356851d85492b622cf2225699ea2855c6cff4ad2f51a9a57821c9f62a9aa32bd9a971fe14ea33359e46ca34450e55acc978b23e8a34aa22a521a51a9315) (k 8 15 0x51af49529cb512aad1754a975584b0c46b22f4ff32cab2bcb32d5465256d4364210e28d7a5397662c6c62966df0bd4f8f643a76cb668bd2d433d5b19e418da868aa4f4f2625dca751d3767cae5e33ca5435114ad15126679fe19f6d3fd0d19ec53c8790f2cf20cbc33eda37c978698b2117a55a8d5aa10f251a2228e021664ba9c9516661a7cbd11b38d2b4b9bea32bd8a2bc3d8753f50e3c946bd5086140d210bd3da427f926558ab5192a970a7a076d4f5013c946cf2cd5a30c9528451a423cab4b087928ca15690b0d5285d2549799656a230319e52c9d6a91))))
(br 185
(br 164 (k 7 13 0x1374351d32663a1b3b56d5716255d3988a1b5312f4e6764bccda98b133515a1c9c93a2b331214765e267217ebfc4dcff4365e32d2f93a2b03039a4c87162ab4b858a24ad28466d6d4a444cd4bd9e2c4cd8acac49e226f90d5165f13) (br 134 (k 7 17 0x5991f4cd210ca3caa729a693354c8db0899a274dabab4ac96251ce467abea994d12667ab53916a350fc4914c679743d99e7112e859da2f1b37c6296a2854acb05aa25026c8c20e2a9c8840d85594a545488b32ecb5314d99094d51493c85422eca6abe8bab49ca1422ca1ada8d632f) (br 128 (k 7 12 0x12147d454a455ccb93a567fa3e8dd6c47d279d93b2aea65b5354f62e7f9294f70a5153db4a5c9ca6a999333fe4250cd7334a954e528f91f40d2161d34518a128ccd4f63647dfacf13b4de3681a6a99a4233e3eb3) (br 98 (br 103 (k 5 8 0x16aa9b09c443a5651a27115441ec8f28b11438a9518519fb913ca44a2a6aa8a22a1) (k 8 18 0x40ccd23e9aa5288a438f6a455a2c97aa6a39fe558af21d864ccbe852488f2b4cf51f28e97a7657c4cf621cc32ac5887654ade2c429545211e5699e8af8fa267b1a8c32ac871522ee6e28e3e899ec8651c633fcab30c8da5e32d2f9ea3e899eca22a4a147d1327661aa621e5e7fa24bf5b081d1490ad33d4a535449b4a2aa29c879234a111a50d3d13bc95151539b08892424495248e44589237d302909e67a15697a2f2b4ec95a067fde51f44c40f223cafb3de59392737927361091c88f33dde8adcad6d47c244cadc8f33dd79911219ea248d23a46d84588b248a2254de4a1d09455453922e7fde458b02a8a433d11b61c99211bea8a2290ac438af27b0e2bcc74a2aa2a1c287fcdc97cf49ec7d13b4a5c2ed1b7f858b1c473d92f53d473fd0e40d56b3)) (k 8 16 0x49545392d45462a679c15990448a42a8e4438d1ac8afa458b11e96a234b13ca248892a51642a8964a19661e4b54a8ca53447562a8a42b333c8212a9118481484b21e4b51665aab4e21529123b5115a6688a48c84fa15b2f0ca7b30c49dae4e63ea185119566b11679117d6b70294b2271184baab2569fa16245da722910cd3d8b350d6261c85133d0449e495588e2488895a4b390aa22c569c8afa2c47a2c51d5ade4be851b48ca2256a2d4e22a53937cfd618a52d4a98e8914851162553364308e2409226509132e457d1323890244efa3d2d48a96d51642564a39ca342768d5f43d2d5122d552c356d844bc4128d13166b1227819aa224468aa88b52ce4247ce2cdc205595169a90cbc5365e5199aa8885530cd9ba868fc746699e8db0895d155d45551c291f485134aef2a1)))))
(br 155
(br 97 (k 6 10 0xa527cbb24e9792f9ca9a5299e8aab44ee4e26c3f9373b8f9158191595b7c2c4a9a48e2b08cf628b14be6311) (br 151 (k 8 17 0x62a6481334b1434952baa28a1a36992f54db6911486924a59186ab4285324899a2457a5494b610ad98f3b236d712d6665a245e962a8cf4c99970bc431966ca235b1fd838d9314353db18b323ccb818a92951595a1c3071b32d2b4b96a1fcb1896a7a5c399ecd75dc5c56ea68189721e7640d5b4ed76ff29a9ea9eab8bb21a23a363faaeb312ec79d95b2ec8fa98a14f447ab456b1656cf1fecf90647c6360e365d8bb54d9646ed64591f32cdf27a9cc6eb6b18bb22ca790eacb2e0628f7b22d5b2c6cb2ee869f) (k 8 17 0xcd23e8dacca52727eb3c66cc51514d45e36a189ac6cfd6c8a7a871749d6b63d96535174a5478f893a372188947444ff81822b1765ccc4aa4266d0ca3a23030d98ba231bd6865ccc8ba4e7fd0d0329a888cb365118bc6fa29f236818cf3fd172729ac6c9ca232bac94d54454ce5315652a1fe95aec8da5d2737e4222e86a4294a3f3b56c90a7280c6c65cac9f9e890c6cdf32d9b772767f846ca54d4e6ea27267c9d2b45d11ac92947e7a37c4a53e8bb2d9b53095a9497909215a4b333d8a668cda4a1a32d570b5204a5335976137d399ec748b8819ed6b9caae18e5dab68627a62c5d314851d4adfa5351d166638c65d9573b57ca6abe8ea7ca6a2a989319d9b3178d90349c5daac9f2768fc5dbe4ac55a2e9dab42aeb659b1454d6760eda389fa1c62aa6cc622b1)))
(br 190
(br 180 (br 153 (k 4 9 0x1291968b8ee6ba8ebb29aab9976f12997b3515) (k 7 19 0xb0d265ea6c7c13b40cb1a298f495b4add456197c44a69230d45d1521a8ac6cb08b0cbe9286c745351d25e7fd247facb019dc84225792aeaca9b81585018da1a8b891236b18f91f37ccb46e422a23c962c51f63b3d29a484519e88fd85515e511628ad334c580a1b29)) (k 7 17 0x13d4cd6f5151b1bb21cab9db664ef16d193d37ea6b191b4beb64ed3d4bd39c992f4f497d6f0a9728a9ca362368997a66368a4cbd4750d3428d5a4852ba48a7cbd294ce1a2b47d9ea944ac24d5b3b2ee5e535458d828d8571545019c949315017e897d2622cf28f15))
(br 195
(br 180 (k 7 18 0xcb46c44d03a18585beb8ac74347e2ea9a9e146b0c44df3f68e27b1b7fcc51d08bcf636a1c844f51286886a44a2a7a89569314057a44c8dc7c691e501629b24f53237c9966ca49ea86a394789a2f3528ea99535fd4344ed650dbb5ac61a9c89a5c94a1aa9c5d7645c8740d96535355653d0932ef265398eb3929bdd3c9ea9f575ac98d4e372f1712c5318a94d50ccbb788bcbd9b33) (br 138 (k 4 9 0x1119895aa4a1b7b1495d97ad926333132c7) (br 103 (k 4 10 0x99a729ac6d1140d472371f44d2f) (br 166 (k 6 10 0x2b53127a2f662a4a1a790979c67325f77156a74488d9cd03368894354ab50cd51e6246e427fa3e81a6610ecb2ee5ea1) (br 152 (k 7 19 0xd93345d9b24a8b132c916297a4cd9a79055b14d729d0126c6298e89435624a8c532d226c8d90f4aeea4bcd9d515e9b1624fd4443d52871ac52966e442ad8a6192a5d9b25295d4d59a8d22ea98cb2ee5e9aa8e48513559fea111b444e62957659d3d4be72b5) (k 6 12 0x14e9f21d47226ab1bec33fc1432f45c87958af6591b44d56515761215590f2b44d1fad93d524a14bf0a9721abc92b43692434792d67aa5))))))
(br 200
(br 180 (k 8 16 0x27a898a186a2e1774531e232f4544f51597a871b2c2a4a1a2c67b1d1474767b210528f26c9a50a25e85589656159db88b6a8a912871214550d85628f25ac4c63a372f33ab68ca62ac4a3962d98892f5c453e5f532e290bfdfb3115a2b52234891444f22454a2449ec05515e99a6c848cf5332905692290d0eda22e8eac5215467a19a508e358a14fd98a93352cea38cbb78cb45c7735d475d9315862a32d9b33) (k 8 16 0x8da532f0ee6b94e9f30cab242ff51ca99174be568d92b44d1f4beb647d1b4bf2614fa2ca46fab73dc2a5c50871164ad47c7d9eaf2475452b53da4850b2e1aa52ba86aca32c89b7d2f46d0a2ca94e74e228acc9c4854a7621beb140451eca32a8abcadaa1c488dcbc58cd5297e8654a46f90e574df32d6350cbb97d14a1a3e95a5eb3d4c95a5f4951e222c55d3f50d0fd58d152f4f4cd9ccc45d9454d636a39514c6724cd137e9474e622cf14f4e55198ac24acff44d1f4d539a4a1b15))
(br 205
(br 180 (k 8 16 0x6592258cf412ec72ad579d871cf62e7fc851524212290a02b28c558ced1f9ea2b1b27b1d22e44dbe4f4b0cee3654d3b47d036593b625715ad4754dfa2c51388cc428d5a4a99a2891a4c5214448090288ab422d0d98a22c50799eab2bd196cd449134c53d5d50d47488a94bd489b2314488f33d4cca424343b68b124457c85519e8cb37c9e8fafd98a933514f988c7a4a1a5250d2986594a5e96aa14c50d1465e96a50932c50872658a53b085896a629fab6a6b3124289d245ac35121358d9ff6d2baa6a43611ff491230d5688192e66a24d912e912529ab12409b3310890a5318d98ea1ac5519ecbca39318a91746d76536de2a694cbd9b33) (k 8 17 0x27a9ca6a975349ea0286b3c445624a99a6ccc51529ea6ab64053d4859e52a2a2c4c5336628895b534cf4c515328c52da9aa9b314f4888bd366632912a9ea62808b456a042b48f639be65c34a6a8638cff43692831495652eada9a2c4cd254d92f512368c32ecd92f4cd67a2a65dc898d35714ec98a033922b3521b492f33d1014c6729a9799ee979a792925dab2a793940d6f4ceb656cda4354a1b24094a54c3501679492930d8a85dc6d394bd113f662266b7d6c8eb3ca526b1518a66cc74a8d133a6866936b12bcab32c4d99651af4bb98886cec579965d97b312df5b23ea4a5f4d4b85e9faaecc50d528bb4cd0d8a8bd2acad2ed9ea113d44d354849ca674d44897a4251d5d4721c55b1c8d90e48a9d9e58d1146d6f2eca32da9ea5f39989312de5da06a14354ab5))
(br 210
(br 180 (k 7 15 0x2865f615442c32fa6c351126721030e0321a6cec86c744058a52a1a6cca41664246c8dc8533448c362433455194b544a06c26c9294cd21489214752fa88599048da4289a248da3b7958867c5d1b40d2980cf432c94cbc62c6d0a2c497a44a1c498918b29366c244d29252c4cf56d7e95d54d3b88cc47eb123e8b124521545311f67b35) (br 90 (k 5 9 0x4f51353535445212de32d764f673310ee2454ea3921b3843ce56f63b3c1764d616629ea1aa5) (k 8 19 0x13d43480b0a9753486a7a80b3ca51626299b314551126a474b1cf47ece5354b8bd2b69a4f5014359e222b1254cd366628a9949898a56a024045a32e1a4d4b0a0286b0a9711162a3e86b3d4d4c515328542c5122f4ada68cd9889167a2a1626299b312629ce052115258c05113c8a4328fd365214b85e95a89364a92f90da693d4050d2a59e8a8cd9894a3d1225899a6c97a27a3e99a58cc4c5435013c944111b1adf654cd953f56d2235d546628aab2595315b5599087e9b3314854351ca3cce9a8ea6aa1272acaba88a528e89dc85394b94a16339474a18aa6a6c5895852f445393f6628d)))
(br 215
(br 180 (k 8 13 0x9e93d8fced1527b1d13d5951d9da92a3861a929eb0b3ba1c84a18cb59676a99fe3f68e59c87112479368d9c71388cc4222ad31443af465b351246ccb4444aab486a94bd489b213e8e8f33d4cca4a1af2245215467a46c9ee24fd98a9335145989431133128aa8a86a1c28c7a4a1a44d5b46f2e28e45e86a1147b6a8a21eba6ccc4a6c3444a1a6cd26c21fe51d17b098b43117a1e15132434912290c355a224d90a21496a911026ccc4295318d9fe63ac44768a639ff519ecbca699643898c5c7735d475d9612c5318a894cbd9b33) (k 8 18 0x895e99a409b228a8931563312daad2428ea5f490df4e66290cf4639970d13e5499a535316b56261c046195a6c95266821d628093248b14bb3352e4ed2f23689c996140495434da4354a4e462cbcfd6790d5262a2227eac49511e88b14cd98a34a6887978df3f5114beca1575b6153111e55936bd10ecd15a55b3d122373150d47524a3a92a1c4d0347d332372f4f92f2ecaf262c5334e612a934bd3b25e9092a9f21cab658ad2ac98b14cf86a845bd8129b3922256aa50344888a36a94e48d9cd032ed9e3f4cb46d6f22265aec97a7b39989492de5dcc53d4354ab5))
(br 220 (br 180 (k 7 14 0xc3afaeeb5929a3c4c4a54589ced1d28e525295e5019d93b98865a86a6cee7b1f276ff0899ea0237d3b145a1b2d1198a1b1713dada9a2cf3dab890c5c59a9affa190161490a033d4c51d9dc6ca2a9a4a56d25345c28ff31e928696b56d1bcb8a2a6aa8db4a29ff494355a2c5c10c758e8549236409fe638529133ac49fb315467b2f23646d2f51d768a99b33) (br 90 (k 6 11 0x23688b1ebc911a6a2488a36b79764f6733121a98906484a34bd6721cc7bb8c7398732454ecf2629ea1aa5) (k 8 17 0x514a4a5c6d2538517b4d24288b3ca50c526d626c94a6697b3121b15121a48e29e8a52f6624a9314a58a32e1a27cb130e020b14d4b94d30d12334bd9890d5292b4cd9e4362a8323647ca1c6d3b98a3a5951d9a8fd50e6633cab46e564352b97a84a4889244819890d2b5622070290931888a92c60223e516369dcc48dcac7eccd354752f508a4588fa6c8b16299a454c54c9312057a528a54cd5215abca9286c4c98a3a95a6686ac495c84cd21a95cbd423d1454d54d98ada4867a2c4992a42da48cb86a022426695c44a1a6911286ac51d4bd42512928086fa22b1334bd25662a68da18e88ac49f254cd364bd44899224d92f4cd67a2a4ac9f2629da6686ac45155198a578928a86cbd1d5099499897d252e368a4a5d01c992f3f59e52939444fd9889cd262a8d))) (br 180 (br 153 (k 5 9 0x16742c6d4332c4c4cf8b8ee6ba8ebb2c2a4ae258a6315316ad9964a65ecd) (br 151 (k 8 15 0x2278528a242b1d0d57253455470b311fea28449b39325d5d63d250d17f436d6ada268de5caea8a236a9a52853f54562662b6a92364b586d3c449b232ca528a8aa9abd206b5509a11fe638ca9936692284b58686faba8196a91222d0b12a111da7a92a1aeaaea658b612ba24343242adc7d13b68a7a8745454aeaeb291434d486c218f1144d21a48a4a84914861aad0cd449b21945e8a4b5488528ca5e98a3cca589204d99887151214a631b13b8da3aff31d623fea33d) (br 154 (k 5 10 0x121a1db44499a409b248856e36892b562a8cf48d8e34f71246d3d4a5131f5fb3122a7fa3b49) (k 8 19 0x11b2c2236b15dcc3245614067aa493d5262618b1f888809633d4462ea8ced15292585512c67b1d0ab31e7638d4758e2e4edfe196b0a3eabab73d8d8b0a9261d34b094d8f98e86a373da1c8445d534ee3617a66c5c9eac33b6f86f90e90c5d036589eae33b51d537e85b7063298ab1236a32aea4a8e9dc4e233115a534fd5e4875e93d4341e48d8090288ab48da2646e4288b1430e7a3caf4baa2aa6996cd448df46ccb4445162690a7aad25498a1aa52f522435b2314288f248cf53329)))) (k 8 17 0xbda069996d1b26cab139629766c95266a5ca49b49aa72979facf28aa4a94b0962bca22b6a3ab2a929ac5451a5e9c91e889fb312664bd332ee9a1ae23671a8d9ab12bcab32c8996255d3366946bd1fe5593e5eaee62236adcbd2b2daa4a033517a2f4af438bb2f53e7fcc489a3e4c5615250d97d352e4752f4ad335e43357b314354a5ecd92ec98ccd0d8a85e956569771b17a59d772f17a5dc459ea1097ce53d5153348450ac288a4299d3512524594f44bd1b9090348b150123651c3454a065da859e2c6fd32d1146c46cc3899636f19667aeca325e8091f9ece6624ad3d08939b025dcc4c9ade5da06a14354ab5))))))))))))))
(br 90
(br 155
(k 8 19 0xada7e6793131439b3e7633d3b5cc5ba2e52a0e364c4a5a18d92f54999aec19f111dd5719e5bb64bd8d9fe364772f656ab0c7678c7276c527cab111a581fe76319cc8b31d0e2ae993f4d6cf8d9fe46e66b31315b966558fd1422e8f31b2b4b7679725d98ee316652845a62b72ec892bcb3629725ec0c5355525481cc62210e3ca2497b3c4f52f8fa42b3569312956ec304f4d31b47d2b5b9354c51f4ad9e50ce38b9561034b8f252a9a989b2b7204bd15a98887509b2cf2acb9a085b9858b89b2acf34b1398ba573d15695a989caac4b94a9cadc4f51286942cf273178e90d2ed032c65da724b93912f4b5994ba985bc7d3d819444f6c6b9aa681d642de9681d0c22e96c392e8dc5e5e1314f513270f42228993a674b4e44451252cac44c0d2f14d204894c4a593a0695a3a97ae586cb)
(br 160
(br 136 (k 6 12 0x23ecf254d708f2ad524acbb5091b50f2258b145868aa6ab43073f56ccf296569c8b159e3e5656793d544fcbb40d422ecc340d6226d3b47ece2bf1b31d453f65ea5cc454d4349) (br 101 (k 8 14 0x51956cf4c457a5c618b2a5097a86bac7d2b19e558954bc6e9614a4bc7c67926558872552f1bb795f12f1f4ad1d818cf4c4a593a4425d5749d2624e932950e0d74b21c954bc8d92b2b4744b94b215b90d242a592f95a9e719c495902209c7751063c90e48ab456ae6a79c74d0a38d9038fa3b6167a844c4a5146972cd262f63bac280cbc9392e934382cd0e6bc7d1d49d86297274351b55ae44088253561508ca5692ad9) (k 8 18 0x1c71f4ad314841b3038fa4293cbc27cab6b9c65e8d72f5b228c871469ea1a4911eaaa7a62dd41767192ea352d75485434d21b396798e24211d439c22f8d271a8546cf2e41423ba8d0ec531d3b38c6c2953f8da9aa18c59ca669a850962639b31b988b1a663654649a071b978d72c4912861a0ba35cc7388cf296eb1b50d39958cf2953f8e838a7e67b14509230d90adc6198e146296819b2a343c6c43c9c2d8a30ace38dc7c8dc859e06ba86365c9b2a32ace30a367973034b91b28c38ce53523663cbc3892250c34489b250c8566ad0e36797a639ae61898966c52f43c90e51b3cc78d91b9791b29656314b128549908c55263afd)))
(br 175
(k 8 19 0x262a38db3ca70a751c4cab2bc33e3e89a36e326cb919ebb08b2ecab29d9e57b84bd1562b4955d9725797ad91172ad3bb289dc6d2b45eee0f24aadcab27295c5ea608751e1c8090ec3ab29730aaca86b730e4bc5cbba775797b2c4fe5e95a6a8b9564cd175d8fd55d4389b5c2065e578ad3f4cb2de3e47d359591f868fd89b0c4f4b156d7559e9aa39679d867bf543898a8cad3f32d394ed4340d1f888a6c7e1a2ece314643a26cf0ad255765cb6460d6751ab2cb1621e976c78d8bb2725d92e52b2ce135e2f55)
(br 180 (k 7 15 0x9d9719ac6cceac289cc44fe9a25e76a3c7c8f91398c448da664ed434cd53659c25bcbb6bc5c536c27f861a772f3f44c54597a76cb50e3e47ca68cb30e432f4c61a485434f5314d480ab253d53b7a877725ea9a869aa6357173515315365e55a6b97276a9d9e3630c67bf49dc6d438991f50d214bc7ecc622143a2aa32f287214d454d96709b33b0abcbd6554d973319f138bd2d1d) (br 185 (k 8 19 0x9ca9ab8a6b1b44c5d4ad5649595a73112b69da66959612c5996067a9cc7c9faa6a39fe6188dcf5136794b270cb6154d3852e54c8d44d9e52c5c6597a6197217ab735ccb30c8fa8caf21c809b45c9765e96f1b5866c996431765e986659b2519f8c34bc97cfeb6222c332c8b9fe61a5f5b1974d44857b154d2e4bd156cb35d2e25e5190ecb364e1528d732c6bcbcc32ad665bd012368ba3e93d4ca8a9aa291250a22a49a4a4a3465b0c54e026294fa2a229aa9aa4cbd9f4b) (br 190 (k 8 17 0x11f2b232cb0c6e7a58a273b2769ca66266ad899615c5398dd3449e9a7ed1cab8cb46e7a33c879c9714e69b1724e9c913a493f9593f4ed4550c444acc340e5e1125395550b3cbd3650d272a2b16364350328a869725d8af6b9b34d13d6798b1b13f8fa568bce55a5253d2f4d730d0d19e9fb156e30c6197a97d254d4e5fa30d2155d332a7275dc15b4fec36d90aea20349314b9b2886c86b2486a29ca8b2f312bb8b09455997d349ca66a6a5e5152fc1939536a6bbc5d9628a569c34916755145679c25ea8455a36a2b16234b) (br 195 (k 8 18 0x53498a722b66aabc6c40d578dbfd4743498c4432d86889fea3c7c60e22a3a6a4d5539eaeb2b0c333e222b66b1315e5d91b44d9e33dae29b532b26965c5c2863699a2607329e36cf59956578cf2ad335b94d719365c9115d8b32257a4e495c44fd38cb76184d966a12f48bc7d492bdae29a28a6ab7ab28bc6d431672f4448da664da0655addb21024e9c6cf2f4ab2dc95a669399e8bd4c67ad69a92b4cd27a98c54362e6924e33d5945d2e598735450e4cd6f2f2568f8b797b0d974b) (br 200 (k 7 15 0x513f5114e4aba8e51d11cd8508d495945854c48e445064053155b3c50939989b48892b2573155d6c88956b319688a948f9458892b44e6a226cf384a9b2e2e971fea3a5e16ecb38ce12f488b64d74b9174bd53c285b9fb354e47ecbd47446621972f21d4730cab598485314365e88b2cd93854a49d21071dbe3689a4e80a733519655a271751ca28c4d15594e5354c6364c53b2f28a98c459f4b) (br 205 (k 8 18 0x45d2b4cc32d399394d4ed476b63e55d3347caf8b9891b331406373d183988da38d2e52ac467ab6a6a7aa4a23751fe5353b51e0651e1a8893b21c9f3fe3633cd78bd9c65a3686a2295d6425ccf7ea8649d3b1872b47e224ee371311b519161578db3d66222cf559362724ee36cf2adc657867c0c67b8cab26d6e236a322cb319e51aacb726caf7097233d49445762257a25d112b48893197b3cb72e4bd6c84bd3f49db2ab97a8fc6d2b1fa8da87136b8fd50d3928c52add116196b33c4d4abc86ca93cec51c5d891178d93b4d5c6869a44ad6e49d2b67a2f530cf18cbba626f24e872deda9a9852dca586cbc93a5681b0d974b) (br 165 (k 8 19 0x2267f87528636a32067ea2c4f8abc6d9eb30ad28d9eab26c23e93b3dfa9ca862769ab3e36e32bc8193171916558a322cab67936b72e4598524d252a84b367aec46d464589d59936222cf28d56579032ac9b5b9112ccc55db8450a7a3b96644af433c81a5eb3568a533dfa27ec533d464fd312956ec322626aa6a631b4cd1326cb350897966a9c6d134ac9b15a5ba4ec38f88fa4e86cbe92284b75e95ed70972cca55d94d4d5115554915b3d4c59e5e8ad5cb642ae3693a568b8a6b3cb726a90a6693cec33ca350d3322857cbc5eca5ad17c491b4ad3b5acb2ab288b3d172d68be24d249d0d40d3329b1f4ad112669aa2295adc52a9b17a99612c25cd25315d54d16156d6d68642c0a630d51486aa3593069d97a46d5349d9f01151c195b99aa71716e93d0e5e23e95aee88a4e8924e57a069115393ae586cb) (k 8 14 0x585112b2b391b9e90e46e26cf09b38ece5891b9ea27312366c8da65cfc65a22a52cc54cc3256ff9f96728d3d44e6222e95cf48728d136791b4c56627a51b2cd930d4a8322228f5921ca99873d59c8dc4d9e988d932e7e598a99873f0b136886cfa27310cb9e946ac96b89b3c6193eb32628d4196c4fe3e1631b9d94d4fc58cee629a93b3fe1a237312371f8890338ccb938ff21d3b27acf959115353b898bb3844a946cb58e2e26a8ba56a313e9535a9aa2ec4917a993f3d257752c44453b679c26c9af13e1a5c1633d5454993a2246d119c91b9a89733ca58b8b15451128f3f33ca59593d44e62ab)))))))))))
(br 85
(br 160
(br 129 (k 6 10 0x14d28cb7444b327a98af4a592a50d27b585750d3749ea6295694fd4dafb2caba6edf12b6f92b49d96c31012a696568a99e946cf) (br 127 (k 6 14 0x2cd8a5c9762edb23658e142a327b732cd2167c6c0b63b98e6ca8c8324c3659e4bd8e369ca872b0ad2dd8a5c976e315ec3) (k 8 17 0xa5aa6535154c5874314ba4a02aaa7a61a873b11154d4337d399daec6589eb2d722e5766299ee31fab0a7250d614446398665ddda1528df31ca352ca5ac697296b60b1a4ac3114752952c2b692b6c867e49ca5c4662292aaa6262c45614e59f2b0a15698a86a02284a93646c9766398ab6a037513959ab68aa639118a5556d315014aeeb834a9592b29320c9dacd0e54d5714254972c537c399be2cd2ecb262d933e962e4d92a45c8b94c5b2629533b0c52a67783106b992631d676b2eab18d9b78d7364c7abd4c6295a6cb3e7a1af6b54c63b3c6599e63d7c4d71eb1a9b572b2b990e2d65ba1a87c1a9b3f51870b1c599425cb14be9152cd422fb5d621ae59a8686ab4a52c46c9633d0cf5096658b16431b)))
(br 170
(k 7 18 0xc318e6c9bcd7252a6e3433d6b4ee4e7f8954a6568da2f592568d929ace0c1cec6599c68198687206a9a568da2f3d0d98da563fd8671ac45097654a0259854c0c59a7eb490e3696298c449899ea12bd8a0cf88cad13455277087ea22a1aec5cadcb31669ea62cf6c9be2624c626a11fa5999e5bb65492bdae4a49d88671ab667c9c4faa69dc6ca9caca9946a1c5d964ec9898b1115b032bc81b2d874b)
(br 175
(k 7 14 0xd755cad26afd0c598a7e9099f112ae899be30cd954c8d948adbf4dfa38c537ccb33e232b4ecff11350e522c4c395c0c2355326d6e32e5756d9612b62a629729cb755d9e589bf1b1ae5d96e8d9be56d6f6598b1725250aa2a6a7245c95ddc94a379b27d1d30eb240ce330d0e31cdf35cc35887fca51d45e7a4fccf5dd1b56ccb4ed4330d173fe4337)
(br 180
(k 7 15 0x50d354547e93188a871325255cd926335678b755c89cd6d6b2ab233d57a6a22a99312c298b0665aa689d5e771b11b38d034ee524f5915b55b9aa9298a1a46ce330e428abfc50cbb54e528995344e7650d139ac5c6593b2e68e93e731b25e99688a768ba0c444c531ed6c79639d99eb3277438d9c66186190eaca7b29444a1963311971b818c340dff37)
(br 185 (k 8 17 0x71a36cf21aa52375b5349cb22bb9868e8ca475424e51a951032351d30eb2871154fe5681a2e45e3671ac47195e4fca55b9666f9ae639964acff61c8458aa661a3a4ad5346d03c888ea1cc354c8dac6fa30d1732d5346ce340cf33d10132ccf314ca2e4c53c93549d4244cad966c5384a1a2ed91426296e59b3cdf32eee2bcb33849bb3cdf32f7e33a7e94451a0686a86792a2a2a843c94389d68c5434889e486a264a946a1256939477d13d28d136794ac29679117d518ba3c94214262b3ca52cf2245a993551d1154c8994690df437cbd27ec533ccb3d93b1094d4851322a86ca314b32f4bb37c5997ad9589211be8894450e5650e4e651526b98aa19e5861aec32ccb71215ee7e59b14d92925254689b3d1b4b) (br 190 (k 7 14 0x11b2dc3d2029c9c2888e1205019e9e4b196661a0671a1c95a2a8dac44accbb189d99688c6d66619c72110e4ed5d565111119bd15154e6360d99b89f9ec0cada9f1b45d1394865aaf2944d652271754c6fd1d1522ea9c465618689d5cb5a9a88dec88b643fe92a6bf64e1bebb38cb3080c6d66cf32c58b0e434b) (br 195 (k 8 16 0x11d1e48d2849596681a3671ac46191733e367f91b81d6455e367fa4e6191771a57210a54fe56a9a36818e346d033ccf449d2bb29c62273d65d614ace3a98ff6186ce4d5138d6237caf28cbb0c3178365d99e5f22281924a19964874b51132409764a9724e9226c9d44f962e3262c8b1240cbb38d3e244b96195138d63b9328d933cbb19e658cf8998632cbd4474b931961ccc328cdf2ef2649090cf58526cf62293e32d8675196e30ad26cf6b73c8e337cbb2dc57b5ccf112d9468832cd131359f93544662c537c2631b44d765995e818b75cb648bab671b2c899c681b3d434b) (br 200 (k 7 16 0x1635315794a3a88a8f2b45cff090b2cbb38e4e7fd0c88a6aa1888d8e2f1b162aca7b031275850344e5240cd914280cd59e2ee46b07295b91b30d4338d1340ed649d1556cc333eca1fb35ac9294dd0d1319ac9d0344ea64a5652dc93dac98d4e2228b31256b7206df4e68e17a81976959c661ca46798735595477f8bd2ecaf2dcdf31462b3c33d3ea984fd6e86cb1ae67c4e2f4b) (br 80 (k 7 12 0x12b45d1127d53474f3590c5aca1cb111b418e646cdf49ccba19c659c8455cbd8d8bd898fd44547222aea6b3f26a88cc58a1318da861de9abb2cc5196eb96c88da8c4ad4671a06b70f69893f11679be54c95a2edf12149cae3d9cc8babc88a570328d974b) (br 70 (k 6 13 0x292b8949baac45d9c26f986679b2d2c84628c5295765b98e6b9b267d6427f1146c9962842b14e3599765b9be18a98c6c98adcfd678af6b825ca556aeccf225b34b) (br 210 (k 8 15 0x564a8ac33d23a6c963211393150d708d958a0288a62564d9446427912745c972431b28d9616ea3246062e5312c5b21c33d3157a4c622277274acff45c6597a88a8c6599e58a22911965ea22fd18a58c849ea1a98911566a6c4962d93285c93a5e9b2588912be2c2cd5a5897a832bc70b142e596819596c93d5e92162a227914d2c406b2405615467a36511908b1196b2bf465aca88c841e55a86a625c95ed9a58f43667a4a9621c2c5244952c64232d03364bd444f2244709b27b1724e97a709226cd4cc31b2b116d98a2290a722426c9734d5d702222e353ee2ac9e69651) (k 7 16 0x101315637529280d64a4a1a9c93970a033d20298a932112b50d0344c9d996819124055a51e567b38c44e7a3b9125691751e56718cc44e7a3ba5671916ee32ccf2ece34f8c5588899ff4312a80cc4d7196c561d2c272b1ba8c543549406b2272e14067a4c5499090344ce3157525ae659ec959c62246526cf6456247199e5da7c5ea9288a76899fe81b0c6b9b2b1a59279b))))))))))))
(br 137
(k 0 0 0x0)
(br 80
(br 165
(br 160 (k 8 19 0x486be70a9a9daecaf2cd0324281a6603619ad62b93e3da5c518d6999778755d2797aa65dd5749e7616159d498fceca7cc5214d5034cc2636158d738d972a7cbcbbcad6ecb059c6d452e65eb5abea9a8e4cd3e2ecb97fb5c9da5e486360b18d9732f38d53519fecd13125d6e3849727cbd5d8bd54c95a66b727d9616e7f93e9716e4693e6d56c5bcfdc6c50b34463e9097627761146b0cac5d967011964fa9f31065519162bb16362b4a7adc6294645b2dc628c9b2ec5e9b2cb2c24fab50211547d3151aa681c6dfecf) (k 7 14 0xa6a2293953446566f9631b2838da8650e66bb0bb2de5e9d84fe0c2750dc1cbd0625e83b98419e4951accda992f5cc18e5f6316e97d4ce61164f9bf2f5ccb7a19534ae66cb05b9eccf27c4b9be528c627c975dcbd962772f5ac631ec9f1ae4dadc979166690ecf8da66b319a6c8c1b2e58e3f2f54d97032a698ab69f912669535ac874ed9625cb322d9ee3))
(br 170
(k 8 15 0x1274ad53889c2cb31427d9632cb3679725658a8708aa76a6dd5966c98a98ab29518ab1117659358db3422a93b8d2b385966c98a11b32d9f2b3845b8f64091a708c54382b5971b4359ea3e0d461966798b1f49c81c44a3b385d98a18a874eca356c6c2365db3d3f95a7681c442228dab59f2726715ac8bb2e4e31112b5c6c5588aba660f64395259a9a5db3d471b024cb64dced5f21c9f8da56df0c5294b34990e3855f4fb2d9b41)
(br 175
(k 8 16 0x855749762a8c2a486892b72c262af495a3e86aaead51916cf37c7f9614c5012f4e137ccd262c529c38546909fa978daec2770d405574c5438d91b9985be0c66ccd3b50e3e10ebdade5867f770b0a4cbb97e1cd725e90ade56cb10ea993e4bc6590645a1c65976a4a1a5ba8d9e6f96237ccb668bb2c5492e5b3030b7658b399b3113b336373f628a329ca90a951b14cd67b8c1b27e8c6a9cac4f99f1b13e5e99a9dd0c6299a67ccd7625e8fd8c97ac67356c67ced5325f430cfa0a2e8eaa733658cd36447cbb97b2e0618a8aa5427c894c596872c4659becd2b266b3dc737)
(br 180
(k 8 18 0x50d3b13b658cd33dc71f11599a772f2922f5439889796ecb364baaae23cb32065e66b3e3e32ca72dcbb2e53f60c67ccd315661a8e92f50d3b37d1d88c0c2ae58e9f6156cadc04295965b94e5d9be5c98b0d10633d3ba78ef3197931365625b4b2d3ca7a66a1c06ea276bac050dac96d50d0d90c6c6699eb79be7fa6612f6cae69d9bebb2e417680cbd66bd3144bd2159a66cf19e9b8d85cd632b531a19436f92eabcbc13edfa1adf174fc2ee5e90ab241977566c62c298ced66a1c6c8ba3733658955652105c8e6974fd335b95e5d93ea9a8e7fb14406b290b3ccd71898ab24aaec8fb14bd0b1a9f852627d29b43978c18f72fb3ab216ea78f72f566a6cb098c565e439fe9db360737)
(br 185
(k 8 18 0x779796ebb334bd37c26d178daa695b5c56d3f5db144b9129f99a8bb8cbba2ea98bb1fd975351556e5ecb17723553ac8b39799acf1765e9536594f28c70c7d9e25e59a073754c67bfce3a48ba92fa6db57208795a9224e3ea1cbc8da3a8ad645b9725e9be6c996a312b65a544ad2a47d5d4752b32899c6edacdb084ecbdadaec4b96ecb0ff56d2ee3196719b44ecbd5d92f659c73f02baadab28763d63586571b53d49518cd71b3d8a49d334d453d3f56e372f27ead8628db1b67cac33d46819671f808a32dc51aec28e368ea42cb2e4df0b12dc85c28a23692e0b751c6ce367b161b41)
(br 190 (k 8 16 0x16e5e976cf22293a434d2368fa42b329e95cfd1515338e925c98a27f1fb091f808cb37cc586a9e33ca595a2a6f11f99a4e32c99aed6b58ca7a028fc6e5e90983296578721a5854953d0d9f94d368cb3654a5852f1c711679494050d53d664362a831764854659851c7d2765aa619aa9b2c2b59e6596e6fa8c6b99a62aee564ad2149cff15a5194e5498acf335c632caf2ccbb2e480af4e125edf2c48eb66069719629abb2bc6796e6f9372b4192f4aea614d67a2ea9b2e66276bb0c6cb20c8bcce3637cbb2c633521b08acb2e1a80c6d533fd33598cd2bc29aacd85494365ecb27ec581862966872c521079aca42cf335c737) (br 195 (k 8 18 0xbd2a4ad6794f25d6e21b612434f1b2ad599611dcad434f62cd062ccad1dd2633cb73fd371b066cc55b4050d8daec24f2f4cd838dab62631b5ad6e2631ba9b2c8dd0c5357624f2f136b76588fa63611974f25e51ab477679be46c8db7ccb26d9b030a54fc492e56e35ccb438cb5d4b135ccd5e9c32b16ea38cb4399aa695949d213359ee31532dccf1772f53d9627e834ce5629b175ac60d1fb1cbccf8d867c6d36121334bb67c6d66444659665dcbc872dd473fe062dcaf2ec4a91727d0e90b2ccd2b212ead2ce4266b3dc737) (br 200 (k 8 14 0x18a5db3c678ad59a2ae122abd0c53a92b46d0e295155e84cec315709574459e6f25635cc5978b3a99fe4bd1167a0c0ad678cf385ae5ba8c7fa6e3625693d8c73236a324f53659664bd5311b23d0d97aceacb3cdf3660618acf71a5c5daae6f93619e3da2abb37d06a98a9a2ecb9988ba5e5bb2e860c6cb26c8aa0c8bccc5bd0e364bcb74cc5e9966692f484cd67c6d66225312a64aa42cb33455d61446b226aad2ce4266b3dc6314bd21c2949ac553197aa6cb3360737) (br 205 (br 155 (k 7 15 0x2765b8e76309f23eb725e9099acf8dacd5b24f531172dc97a24ad65d0c9d89799f1b56cff5982c55aa7ced0649ea60cacb37d1749d1b12f59ab686bb237331969b4ac26d2b669b20fe58e3e2b5772f0fe8fa1c95936b765c0c2b290add6b54c9f45d96117bba5c6d224aecc58a2b4cb2dd9ee3) (br 75 (k 6 11 0x15aa32cc8fa4ecb2c30326c2a71b67cdf51a072b13b56d8ab5aa64f976669fe28ca72a4c53359ee3) (k 8 17 0x535112065d9476116251ab49da4f4f26c65b8c9fcaca7a566789fc7d4f4aec26284115cc54ce6246d1f80a1ba50cb56936959c67916dc4a9a8892f4cca1c6d114745993f50d971fb096146d5a12159921519271b2ed3ba793632e56334bb19ec532dc65b29a889334eca1c6d1d47ec232e9e46d035693632e5633d4d32dc62db894448e8d750e368fd848da7665e5c35e3665a4f4f20650d0354ca365ab49b196e34acde1f1be62a2246d1d2ae9fc7d33b08bb2a6cb5686bc6d27a7936958cb7191b37cc544481a3a8fa369da67612365dd3c8dab52b26c67996e32d8ccc4a224cd1d46c54d9649a671fb090147d4356a9e32dc64fd31958cb4ad4f38cf22db89535112669da3a8da3f61236ad056acc938dd3d2b19e65b8cb64716617657adc97d9d27658cb5e9be33db229d2738d2b26d9a33d8a26dae83))) (br 155 (k 8 15 0x334d918a66ced0639ab633a9dd8e364aea64ee863f51b99aec535598d8635ac8727cb716e31ceec64bc4ec639796f633996355d2724eabcac63a986fcbc97a7e8a9948924297ab6862b35324243b3e66cb0334cf2428ed8cdf9daed5797843cec9798d6b1ec3f9769f1ae4dadc1fc9f21e5e2ec859099acf8d8cf54d47999feb315e2bd9a25e4aaedb2096a989722cb327f06318a1a57773dcbc288faaca1c56a564dadd97030af2ed2e44a622be7e13e8707b62a55216591746cff6685996f5916e59917213359ee3) (k 8 14 0x54d57565674448aa3a8f95735e376119621b618de5c819618da86ad1fe939278da6c819dc67b8c9fa632b2222cd334ae5e24257adc2cd4657a1d27659be46ccb37d9a5b5312cccf6c898aeccb262e333d8a26d4f1dd436ba0c54d761764d95acf35cb751816ca926d9b1b365662b266a431b29eb18e1c6d5b2f49d9632c659fe5baa6b19bea3146b1aee56276c50cb9daaf1f2ef2b54d273fc4f9fecd2425194e548ad5853121d8a66b3dc612be1cbc9f54c1e44f21e5e59d7551ab2cf12b97b7cb0b66062b698c6c98d847fa4e9b1dc568ee4dc0c7f9578fa4ee32062dd2f4ed964bcdf18927b29533fd3b39caf5e97)))))))))))
(br 129 (k 6 11 0x2224a93ebb2e45c96eb325e2456e7fb1406d590cc4b15c43a52aca7e5e52d2b1ccf625eaca7ea64f52f25471a1d6ecb) (br 113 (k 7 19 0x21c46d2b5c932b727c2e5218dc5c244b12e4af4ad6e04cc448532e3698adcb32bd274393e8b8abadcb32edfec501ce3e95adc9f45d8adf1fecd196a48cb1627b16295ade762ded617258add1faf88fa02b7a9b1c0ba47d0e9156a024d8a991a3cab5324f93a4094a0f2c55499acf) (k 8 15 0xb74e452cfd31d279dd4c4c9623f5b231d2f33495316768313b5d89d85eb1cfd5ba2ebb418e71b0fe5b852c6d3f52d9e2ee5ba5f8322e97cac63a4f3b16e2b93f1b41846d077715d1d27f26296cf2dc9d8964ad6e15b1b52d9e732369fb185b93e67a5f4b49c5cc57a7653a5c5c3fab667cac244fda5a4e959cea6cb08710f3b2dd962ec8708532cbd31ccd43cec2f4cd439965718a5c97a709ae66dac5e9ae3798c2c639c7d5762972669965da7c349965e8c756936b78d9feb3))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, false), (131, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, false), (131, false), (132, true), (140, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, false), (131, false), (132, true), (140, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2.main
