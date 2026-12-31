import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1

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
    ClosedState 115 238 (0x20060010000000000000000000000000, 0x18780000000000000000000000000000) ∧
    ClosedState 115 238 (0x2020060000000000000000000000000000, 0x18780010000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 91
(br 97
(br 93 (k 7 12 0x4151945482a2aa3a32848ff1ff153550522b19aba14415094950b730c18a92f82a324bcc722b3751cee5bd4f1bcff1f87f22ac72d49a4bc979dcb63fd474bd1934d24345174753146d053691d4d517485191a28ca4298c162a23c9b2c4a960882a7d35275ba4156755d09456471f) (br 99 (k 8 14 0x57d4f2529aa4685a7657c489bc9f4ee6e23685cdeae454abc151d4ee9e23c9f55d1942e8e0b147adebf88723e9e106993fd5e2e851278aa8e98a1a8ca129d89b27e162c5190b6b18873b8b9a44566e13b4ca54d120c851328d244b33f8de5255712750e1682e3d1e7729a92aaea2885d5f26243154e48642cb62329aa2e85ce53111790a16c61826ec2d15938358da3b9ba4fc2d154154d20a8a94482dbe96296a7ad72951d414d6371f) (k 8 17 0x9d26c9929c2d48d29ca92e85a95242bfcf2278853157e7708713c6f9787e5fcec1663ccbd67a587e2daf69312f49d0aaba2e08342cbcbf55d172d82a49159aae4171f2f04f17c9f9799c90a0b1723d2655d4f49e3f1b139465315650a34917ab898a14b396d571a6920c62548d5993e8545e6e26b05504afa9f2926254cbe3e47c4284e368858a83ea15821a2856ea640c63ea44714850a0ca3e8e292a44908f2b92349530526b3084a54ba46a1a277175f915688714c9063eaa41ec81429239d9268fa74244eea7938d67f)))
(br 127
(br 105
(k 8 17 0x495294851d4145191e4353a4f9421a48112cb921c438fc551ad053689f2e49ca743da8cbf4d0e24ee1a3e89f2c5a228d7222f0d47c93c251d50cc4515394c63e979254e52f85a52514a4ce63a828772861a0ea952648f23a879392790acc4754b123270d321a4a2e27b094c4cfa4f2124e97c75058f939117a6a7b2124293c2493a428bc3542147215ec1c3b90a52d425e840a8c854c4d123c9f2a49d13ba5a128fa84bd348951425ea1c96485313445d90a36a8446aa4992f4aa11f4a90aa3344a9274bd2f88e97aa329a5ea849910e90a757315)
(br 111
(k 8 17 0x484d14c5051a31522a98a9a90a7aa5c2454d232790531891c352542c4d93a51c5497a1b050fb213bd5c28e2aa5a669083da63214ce565484ca16a30fe631ec51a4451a1c99a169b3b8770ee8726cb91f92342c98a4a85a1b2752c82ccd3926843a64a32a49b07b488be4d9dcb62ce2aab251c55314948ec8493a5e99c350b34d246dcb2c9e2a98a5e959152c52f94851a7a94c564a4264611b15909295155749d2524f150b6b1d6cc18582d93f2359d294bc3ec860b3b1274ac2cc8c4d9ecdd3061a9d85897727484909632384899a1ca34862a0fa43c8d2f246c7c25674352182a844753798a9695a5ea2a4e4565227b1592a461725394315909213061648d154860abd)
(br 93
(k 8 17 0x1571d14d4aa6268c844dc544a89b689094a46d628aca631512a9298b1d4169249d0920e93c5517c783069295344c5c0927426e68514d09d31ace8ba162a45e0a86d5cb98aa4098a94a0a0e2a0a9aaba54abb145b643258a8a09339ea4a2ca92951c497b144793ed18389f18b7b20b6f24a97a0b579189b3466205b1386b071446d20b233e9311fca360c7c8398215749663154a4e241cc147529494fa1363ec852962af4534214e4da1a8a28aa126093955c350fe3590707304fa1070751451b0536a1)
(br 147
(br 45 (k 6 12 0x7721c8a843a6a6245d4b5ec872f9ba9b07909ca92d6ce31a2e830753b8c67b25614e5c8d24390c349aa51374c618d2b3d8a725ea9599fcb1) (br 39 (k 6 11 0x4ed8352c26c86a5d9c0a277284f643e8c5f98c21b2631c5c549224e831aa44b1ec9d2ad0a9d87b18c8f508ee7f) (br 88 (k 0 0 0x0) (br 33 (k 6 12 0x1367704c530ee83137a32ac3ba963b1234e50dd198c0f243852634d94e8595629dec41956436765ec5c255214bc87428634863e2ccee7f) (k 8 19 0x7705d254274184c230cc3b2626e92c532ac55f466345c1dd56538772851f29860a545f374874ddec7b17ea5a5e12c9da6c7bd1865bdccc59821d2131e3c474c63de8c298ee098ae55acd2b998ab10e4b14c7b20cb5b18214c68fa54aca1c26f1d47d4131c8567050a551f3190e3b1425310e3caaef67f1021f8aa9897b2e69dc5c8f9fcf22649d22e9b2e83d9361de8d9345c2e89d264f27f9e883a58b39797e2b05756695a2f633f8318aeb309d2b99847cc6299567f29c8fbda9637)))))
(br 165 (k 6 15 0x4a44fc7d4331f2f21b2b0d55562a97a1a90a533b17b8fa2a47e52332521ab7b63ca69826e86f67283571ba9f8f8374a71def6b399c9f3155713e6ea1a5f6b1214a62a4551d839830b) (br 177 (k 7 13 0x90a0f651598a87782a5694a4b4920a90a533b2c2a6a4282c7c9ba3a8ba5694a0a45c284ff3753c9ca4a9ea6f1f8a8a4c551f4ad0547529999294168a2c495ced7320e55545cf8ff1f23e95a86124a59310b07494c124b1517250ce642a3090b4659aa71599a1624282a16a38f83054d3b966a392a2f57) (br 183 (k 7 12 0x4c50518298c5c5997f8bc950b1172ced63da171f08590a4a82cbd4321aa08489dcb327c7b3c86e0f69b24521d685ec55054351faa84cc7d3b0fca118259a142ccee3089e20d0a144c150a4423b9750ae44967a9091d97946693f8489dc35ded5327cbdd3ca70793b89eaaa8ccf33) (br 189 (k 5 10 0x1212d6a0ace90a0b1f42d4328290a8a4c52160a9b1715fb298f4de928f8958cd5565d292ad4733) (br 153 (br 51 (k 4 7 0x23f5327caba3e9b9dc0f2aad5d375dceea3) (k 8 19 0x4f8dd870cbc552f47d21554ef570d64dcaba929da43531a51f24282edc42952aea3f8f318691385391e4a98c5714d662843e946850c6694f94947e562a441cc62996663cd67d244ee7f0909553da77573b86e10a1f8d26310a34d4c773f90c56d8f5cd5357d5742a762a46ec55423b9572f44dc9f5fd4f2f62a97a5690e5c90a563b97b550ef295193c1dc9e1223491a7b26d669591f2ae64e0ecbd4ca9edc3da0e3593c468f24a94e508822a9723493b09acc35966774acfe5b)) (k 6 11 0x1dc6eaccb948490cdd0b1212d5392ce77254bd43087244b3b58b33db6eb38b385c7c9ca3ea2a4317))))))))))
(br 132
(br 131 (k 7 13 0x564b10d24c8fa439434853549eca50d2751ee649c93aa67f28d264e52549e062d6a9cf547296a3ce63e40d564f52740d4b9dc7453e4e1fede13ea15ce3653c9f998952c58e46d6f27d93499279da3f23) (br 143 (k 8 14 0x4ee7292b7457d3b9cc5468ac2a59465897e176b5d9d4754e7b4d2c29e92171cbf24d72928952e5391734d0ce3f98e9cc95661625fd754d4f6622547937d214945195287146909264fae5bb2923a474a959a628ab549e9425c8a6cf56d1a355464a12e62a5b53d2da5cd36620fe63a9f4d2baa69729bc6d661727b15d1d27dbb052ae3f98e9396b28d256ec2c5da522629ba76df4ccbb828535beb11ff060b19ca9ac709b5be72a6aeebbb389db7d7f23) (br 155 (k 6 16 0x2724fc7443c8d0b0dd4c54d2e869131b1946df5bc671bf4b34cc74f94da796a10d2791cec10e9d9fd4f29edf918d52c60a4ec93a474f85d5c45531536524e9314ac7d4a60b03) (k 8 17 0x16698a4685a847755c988b2a069d9674d64c9db75158e8214c7afd954740d3b9497b1213fd9c55cfe2ed1e770bb3f91e90962a112121cfe2794f33a4c57cff3b13a15659dec5ccccfe2ac8627a36bf9187f53cdd4e52385c9c85a4e262699f49b0b93f93157ed251a4285246a0a6a6aa1669b29233b8b912aaa9729ed3d2549c51e528aa4a93a4228c932163a82b744963a82d343754f94a4282cc4a7a4e31cb621c8e760c6a9a562759f107273b8438fe93dec5b0becbd4d26a78ab18e5b10e772324e929275653d8aa470b13b53e4705ab92146c4ad4743b162af2b54c9fa78bb9385b10e772312b49e2a91c2d422528ea0b1555d474c606df))))
(br 92
(br 138 (k 8 15 0xd1292a1245270d5a4d65515052929e9ba4e17ea7d055327e2e1ec3ca7e0a37d27858c791af45d522408924288749d3224f0b24e3ca664898f2345eda42d6dbe8e598f1748c5ea93291332729f1ba69b46f89b27c996391f10a49ca546dd22e22e6b85919829234850b9385ec16629d1355de369d8a18cea32369d9fd33242d39b93b2868da9a9ccdd8e5f8276628517e90acf3b26290af45ecddbe1e54134440b6b219399d53469a4f3b8b84d49ba18bf5be631713eb7c1e062a2a6a97395a46eabb41103b5a97491ab312fc81c163f1d) (br 130 (k 7 13 0x23e8bd5d2922eabce54525e5fa0e214618fccc2ce4285a328fa0f4b272524a4ce5298eb02bb91747ec628d4b4e68a26a9cc1cbf45eb31b10790883aaf21a594da28a11fc5ea7d1f8d96f53c9f9cb1c2cd3197a3e48449ce60e4c62ed304bd7a4ec7d17476622631f4dd6703) (br 140 (k 6 11 0x12f18f2713a3aaa221497af652272df47d174be3a6acc424e7f31ca38e921859ab0725e9291f2d72f8e8a36aa16b30429fe4e1fe362752b27dbe27d1f4858f23) (br 144 (k 6 13 0x17a4ca47374d55714d5263b2f0855265f2947c13e8fa8c9d1fcc749dba28cc7598df274c791c2c93ab231ca346e3a2667f31e47072462f63641d8e2726d23f07519a717) (k 8 19 0x12313a6ece4859ab4915b81a36699be1ed3a638b12074b564bf31903b590742c2c60e59c0f5a6555f45c369666ed84412c28bb62712048fe44f247cb118481903b69bb5106d58de48192761565a228abd20e93a4d1f4ec1fc9f8396703a0858a962c56752cbf4bed71b1670342c628c54887f3095f4ed6249d23a09e42687230962d1a4c7428cb12fd2f8b9aa35ab5a8cc737c2b2dfa3a2e05edad5343a2e9d9a3514e65e4be3e5fc0c50d2f18d2b4ee06add2ca496240d49c6903bc9592fd2fb2c6c47cbf2ce07338ecc41315057ab98d2a169234d2749c6e3a8b88b8fa1472f27c7f2fd1f45e3b311318ea3ea3a4e9bace0729)))))
(br 142
(br 77
(br 143 (k 6 13 0xdf49d332622ce068592724e0e4c62b4b246247398aa3228e0e8bcf427294ac2b5c64a1609665ac8bce62a28cc783a47672c2b5a0f05) (br 111 (k 6 13 0x4c519484485538aa8a8d94793a17492669396c4552152d45a491593a66859dc6e8f64853d8aa0a306333b11b4650b4ed824ee2a6e8f6930b16088798a2b03) (k 7 19 0xbdaca868bb1c5eaec2790ea5a0b0328c242a8a82b2b74c531f315e93159542498bb20eb781ec728e85c9e9249ee652d339d8a3a17272773727717178674ccbb28c7f4f2de5d8bb939272062da4e5f3762e5bc1ed0bb7a8e0e4dd27c793349efe49d071ba838bf174ee9e6f08545d3b232bd2858e99890c1d175d90781a7c49d762ee2e9986ed945f12751eb2a1d2450e93250be92c5d8e8f)))
(br 72
(br 129 (k 7 12 0x18b1514d99ac62fea652ed6afc7c4c4c16fd1c51c3fca566688a1344da53569a896f0e49d21ab10fa5093e9dd451b988a1ca4b1545832f05f988a160a2b172968fa8ea1ace52e765453b97c1c438fe8f86f588a8d25292d65e23260c357f27) (k 8 19 0x538cf1b24e7f37ca334c97a2e939772f691a1a8758d27c089394e21703211568bd0519d5898a2a87414abce862a32314349f24f4fc7a844dd2f5be365bda62df1b3083d9831b58dbe4dd0716c9337d2fae8df46e96a891b50d670771a5be63d4363a968dcdd078a8c74de8a4f45d2c423d66699266889521a9eac52131d34534622ea9e86ae64555b8d8df91a5e5dc8da5f23a3a1c46d154650b2910a2ea64bda56215beab93d248b8df48e8a50cbf5344f86ed3c1c31523afa9edf19c7f1bec752e2a37c8ccbe6652d2110753547a4af268a3294c3483ad43f9be5fc8e4f3b1664191e4c8992ad313ea3224f1b31cd32f6a35086720f4b4cd2737d8abd1be30a6641d4d2fe4e29a83d25692cea5a7b414c62b1f))
(br 52
(k 7 14 0x42a54bf12a5087b4ecec1fd423f11b4860e6e9831724e819766faac3c91e5f956bd090a0e37a152a4787d49458a32a890290a54bf08230b153a598bd1e4932747f5586d22a62a34bd204852754631c8aa069c87aa320e1fc8f3da754287)
(br 47
(k 7 13 0x1a238a4259a54478df34d26a71a68d9764298e9f1036098e5d92142a645e926ab0632ed029d17b5a4491e436a8a9098c8f4e8bd24e58c7d035d85b095589324691e6d1be989bb2142830a149d2ccab29cfe1c49d8fe49a648dac485275465243e9be7724b1f2f58e87)
(br 42
(k 7 15 0x1310a19892a6e8b568a4b5116a928e492984126a72aca1236624a9312cc7b68a1b651324aa4a6889398ca4429765ab14142499fda6236999071ee072f0a13149e49d3c20eb310cdd509267f0ce3fc7cdf5183f83307263150a11c4613fa421c546b3126559be51b747b4289910a952aca712ab15d8a78fe8fa858e07f485663da157e87)
(br 37
(k 7 15 0x2748da062649d254a712a82a43951dcab36c1c4291b40e0e35106478951c49320c4d185425a88f5588337c8f24cbd53b044c84d18542538df55926dd20a5e9ec306066998eb3071869a22843fb14d11b62a1b66212b2f47cbf23cdf29cf62ecc76e91f20693a367f2961fe3681da493c860e2428531d6687)
(br 32 (k 7 11 0xc12cc7b0611fd424793a3714b4cd21639316f87b2ce062cda73b1324797a8f8c118542505234ec9c5949d5096d8f8992cc8f2ad7b4f17e31c9d2fc7f9d89d254b32c4a38f88122a992ac9517e8aa76062ac37d1a40a8cd331c9d5e81f4f69187d3560e9d0ca46a8c9cb1d4287) (br 27 (k 7 15 0x505214aacc47aac37cbf34d263f91ea71ba59a7c278428fe24cf44d0e52a2ed1b34cc73597ea112a98a4a53a7421481518fa5591e53858a14d314ebb31d2a0b6308f2a75e80f67f4cc5b23e4ea5a364e57b81a143887b3287142a8c8f91ec7508508fa6297e4d20e2c4f68a8b136a552529d3a87) (br 22 (k 7 12 0x55b04dd2cc305072cd8e6f8b341e0669cec1a88f9fd1b608951e4bf369662853b2f6466ec9c34d42428c54c57a4cd278f8d39dd3c588e2a8a1a68868943194351b9184e9b66248531132d18a8284611750a7f0fe33a3ea331d661465da064f1a68197640e367f2f690c9e0e2728d942a349cc72edba87) (br 17 (k 7 16 0x37d3320f0334c2ad828388f9567f31d663dd8c2545d13e5eaf9be8f97f271422763e9d97a34d2655d3c1c421a841aa3e6f97f313462a37d4749d3731c2f47cbf3d8509566fa14bb1be8da8c51b1dba021a84591848d2ad1f24d0a7f0942145d1dc71278ce3fa3ea329e3b8a13fa3ec75981ed4690d8cbb5ec3fa3f0329e0fa062cd6745c9340cff1b0b35ecfe90c9e0e87) (br 67 (br 99 (k 5 9 0x23e3b90a992c4a30b1454814aa74bd06a918652347d1646159ac21fd4f23e36a1) (br 81 (k 6 13 0xba9d98f4cd0345f3f2f04f1bcdd97edc598da38d3c97a2e670539ecdd97a2f870b33747b41d1734542819267f0ce9d8f64993b24c7b3fc7c6ea2adf) (k 7 19 0xab11a3e91e5e9320faa124cfed30bdc6d4b07b3fc0cbdc9c490b733485426f8d337d621fd334851a478b3498a12cd321fc4aa4b0337d56851210ff5b3d8a1988df2332746e46315494c5211b62a4552752d0346e0e1ec83a4ed347a748697a214bd47e469884de3e3bb462a13c7f839babb))) (k 6 12 0x1292ac69a4c5faf40772ce9739485336391942dbe4bd4745c978ff07818b369cec1c54120431f025da846eb452a2853b2f642504a0ca441c7e6e90a5ec84f2265032148f47cba23681b04df2757f27))))))))))))
(br 147
(br 77 (k 6 10 0x26240d3b868932f53b8a90d53d1f90ca4a7a3e3b8c16f95937d6f47d8f0b1314569e142c72ed1e10ebd4ec5f37a071715945d8e5d9621076396d3346cbb0fe9e43519293215fd1f23) (br 62 (k 6 10 0x123174a51f18a689430b12345d039889340e529cc344388d5046391aa0a1e4621421522b34a65e6a8d53062f190918ba1725) (br 52 (k 7 13 0x639772c5230d4e51b16663acf1912a3c94d46d0f15122928a14ee2a4c61a4e5258cc5c48e2a6fa3e8da0e9ca4a81cd42ce328d89186890a4b31374c18bcbc45e6291a6a8aa32d50b59293d5145551c813461b0b) (br 47 (k 7 10 0x46c8d1ecb12423d91a58ca5350ee81a4b2f0ee818dd9791a58c5cab89d29cfe36a8ad512a688c5346424550394a6218e59c8d2f45e321032f6628ac5c2ec2e4a48d2942d171a626cec2fe9658a4c4bcbf94c0e1a91) (br 42 (k 6 11 0x45d1f0df2fe463562f1542c5362b290952a44d2ad224c83f89e5fa4526344bb5084a90f2981c34454dd8ba1725) (br 37 (k 6 17 0x46d1902cd4d4c55fa4a453b86898ab70d81a368f8914ee2a43643294d48a91a3765e6a8c11b51548c5c1830d4a6e68aabb0b) (k 8 18 0x91a4b2f2c4d5246588f6a0859a432340e5e6a9158bd6497a661270d49446c85158b849c3441c664694cc494a4248d0386d1431abb96263c8c50a76a3c2c62646afa9a9dc56928b82198f233550ba082c6462862e81c36620bf2c4a3a62699de924be762632f1fcbf81c34bd94a3e0524aa0e8b94f732053190977504bf8775fdbe478b35fc8c8696a9897a10d772cc5ea16472f247178c830515a4aa2a0c2c6093b4362b1792a449a86d374a0a766ac562e0fe5d98f1920e8bc8440a37159192343515486522faa69dcd528503454919aa859034112345d0386cc434e1a6886ac367685a2e8d898cbc7f2fe065ea3f290ba97a1a18cb331e462362f19115506168ba628cc9491a528b91f2f50298c852241)))))))
(br 152 (br 67 (k 6 11 0x68a9e8a91586ca5210bd8d8ce3f892c5485639a681c5c869aa2a30352d21979630518e8dc8c45d07a78a345cbb40cde19c792149d31e3e45cc7479be9b) (br 62 (k 6 12 0x40e5e5fa1a63c5d2325e86a7b294646391f999172750d81c142760a8bc8483a2e45d1f4a6360f7056fa069b) (br 52 (k 6 12 0x28a8d8ce3f98e69a071708caec8f99c5d50720e42868f2c729e8fa8d038ba6c8d98e232bb19d334dd1f09f90b1d3723) (br 47 (k 6 10 0x58c148aa6f2920a215468da0717237230ba27aa68bb0538885234bd2764a4ec9340e1a47d192330320b152696d5750d235a291) (k 8 19 0x17e47d5d4151cc741c8193f2f1be63c8c8f8bf2849f20f892c60a979aa09f2fe4a82a326894303434c74862e91cec27e2a8ca421ec3f93a9f2c60a6a91745505464d194d8c454d182a4222e41a849386d3c41d0d51d1917a4ec7e0a4dd1f9491f24282b1c8fd5c6710b1b11b58d0737a8d038b890a371753c9f47e469b10382a5255c6746d038b88fa0e86a422069f355598ac145151b9798ea78d18fa6f2917a2fe066998f174892c494e21dc8bcecb353cbf8698d5457924282c5542435a20bb37d3c81a7d1f37d3655))))) (k 6 12 0x8f93f6309f8bac66aa476f10b4154d4563e9ba0f4b29f57253332521828fc2d4d9092147e0a253158cb7c8aa32a3a0e8ba1b03))))))))
(br 99
(br 96
(br 97 (k 7 14 0x5bd178f8c69b1dc911a43ba643ba3c4752913e424a53b264f22328fca4854ecaba768fc2c8fa771d4aacc2451e3b8471c506b106b25632136954c62a1dd4f43d3b86a948b8794844a8f24664258c5c8bcedb24651d55ceea7) (k 8 15 0x50a35195196a58c5c8aa525896adb48c284772f54e214a70c6a12f522214bd16a6d9f4be284b12d4d2214a12f45396a5097a7d39c74538b321a45ac4a129e16264bd2c4a19185fa84bd2c4b58b8a120cb5265b6434a145450a2ab32d4d3271154863a8691f284bd4552123e28cb329cf631cec6c8c6258af450f65a97a53942256df2785a9e4fd4f174792564629c9528c7918e2e4753b11d5a9a4d92169da3a194691c49126546bd2141dd1a2b8fe4753934932a16da6c509629c92a2fc4ca569248ca2a7287c5c918de8bc9c919399eb4236c5d29cc31d8c891a2e53c66622544aa37199489d8de85a2ea7a3a951c5310d6a18a90b13653cec13749505294c493c753b919dc5f91636d3653a861aa5))
(br 111
(br 133 (k 8 16 0x8f943094ed273340fc5749e3e13a2dcec8547d461cd3b22d423f8a10ff6f1428ed65434d91548d21285254a53eb923e22493c1ca54d8ae2e4a5475234fad45659b1464e4867e95a8657d4b1eca30f61eebec7a8e0d84e1996c5c936a5ac6518fc264a52d4b1234b6b18e64b9d8a50ae912e6924f8939052b9cc3f27ca350a9c28c7952d635c81ed7250a8e76528a0a9c91274a1294b7942a1a8d9a2427d23e4ebd) (k 8 15 0x9391a4dc75094650d2841ec8d50d4684a428f8874f6323745c97a538971516251c1d198e84863aa72c4bf13a5297e58a1cc6232871fca137cec8da6621c476326e92a5293aa708738a8c5a94a4294643a6c4d8fe5f90e5898c6f9dc1486a3646d0d5289d962a18493914658cec8526a46a32bd8e8465728e94abd4e6529f1723b94a588b51fd1e5f9060e23f91aa51412f4e6528b65c8b941a84468fe9d0e282ac50e21c1c50eb128e3dafcbb2d4ae2444257e21d32b913a46aec5f9a25ca94b514a9297244922b13188723a5291921c715caf45ca845894a9fa148388e41d333dcec2ecb150c253f23))
(br 131
(br 133 (k 7 16 0x20aa5539665197206b8caa33f55e6a9b89cc65378b89cc663e92cec8f2b2a08a15251f2be8f95fa5cee7223d6f50d2345e431d048a55665093a5897a11e5ec75155297227e3f9dca123cbd5388ea1a7d14e47d6537271359f850a6cb3294b116250a9e72146598df3f14e7f47e42cd) (k 8 14 0x2a6bbcc426467508b14294357d195e9395ae3f1d27e4f89f37a1a2a29f8f87f0fe6f47c9c90a1762aa5a7e3b3b1361dcbd24eaf8732456257d66634783f11e3dd7cfe3068f13c7fa793b53d0957c9dce63e0f67f47cae0b990cc54f2d2bdabaa8a728fc748fc242c5339cced3f2311598a9e284a72c59a52a4e849354dc33a9f3143458c944fa971f143468d242aee58c9e764252724a93cee8247c632869a89b28e1e8aa4ebd2c693cee3a454524a198aca90cfc90c7c8ecde0a53d1f284a52f48f16290a7e46db14e2851f26a8c9a6bd5c85ca84989314fa828caf4484db28e62b1c7d3622b3113998c650d52829d73532c4695cd1f232bd668b10d390aba8aa828caf458e72a0c7e3a61d1f53c9acfd5155c5ea86c3c567717))
(br 141 (br 139 (k 6 14 0x1c7024c9413462a4567223c67214998ea0a34e42aba84b54a410b159895b51d3d928bf28e528289b34e42bd24e2353549c85274b16194ad9) (br 145 (k 6 19 0x2fb1661d7cc7a7c38a86bf28a1b3596188f15cbf17cc366a133f53c11e17a8fadb8eb9b5e27d647f0ec7d11d67af885a78b19f898a14589ed7f271b23f89e1fc7b9f898a145e90a7b4fa9f37) (k 7 11 0x595355dcb128aa7a129f0bd536622f5728494553d271b309a3ca44291e518990bf27e928512b2050b65282bda3949504bd0bf4297a9f3dc741229521d212c5b22ce58d7d8351e924663e10aa7d7d1f4d49fc660a143b0b022892a58d25314863ac3))) (br 146 (br 81 (k 6 9 0x47c8fa7e37cec9f17a53962db13e479b2a4aae878b38fc2c9d9455353f4563e0a3312b3155e9b317) (k 8 18 0x2ec9f9ba8aaf4d92cc3b83f5e9b36b1238f8b92d4bb3f866c5cdb9fd5c36c795e8ee29cbb6cd0c93866a42b32749f2d4bf12ab18f89b21e99c75271234e94ecd5e893a3229cff1717b0b6ca3c93a1e2749f2ecbf2c63e1625cc2d2345eae2ccbb274b16c88ea64cd5e94c2d4b38f8ee49d7a11543d4e59a4685b0d096c842cfe6db651f3348fa526cc248f97a29cb12f62e43c9d1d479745a91d29c4e94ecd5e91742db23b85c96a59c7c36d215c99a8eaf4619dc2cd86849765eb6532671662d4b936ccd8f8b33b8cd49d7a36db236c8ba16a59b65f93e5a9631f24f491b69aa16d92f51e710d94a8bd6da422f4776689d2d4bf2426d97f1f19a93af485b651e7b0811c485c85312449524298a75725f917247154a51d5d9191fc3ca429912238a4295598bf4f88f27c989723892a91913172928fc3d6285)) (br 156 (k 8 18 0xb58bcfd471bd5f53c29cb52cc9b9fa9e6750c10eb91f96a504513454a21d66216949b77f13e53216919b757118b9294b318c7c6686d5c839a9c8726d4a1bc9f5d86f59a843f8de49d3b51d2948c6f9f8b336cb58f9dc4550d2cd0b61a4e52b646da0a9f8a521e2e4dc6694a5ccfd1f11f5c9b29f8589da8e8727da617250b6c17652a83178fa1d36a310b36d179fabea78de27d422332342d174d5291b7158f866cfc6f47cee6c85742c6f23e871b29f519c49f9194553d1e48ab6d218f866cfd1f1bcee6c88ea1a94ced0b1219d93b95a526dcfc4ed479f97e6dd5cd91725897f1f23f37519ec0ba3a8c32154466a04d15c8b94e8894f9425284a8fd4721c6f5988ec64d317259c2c8b9769b51a14455094a67a9099a6d871185471ccb32744aad4ee53849d4e4e93e5db0c9b295b25087126cd342d468f) (k 6 12 0x11d0d98499a8e82fcad21ab9299ba8f0b28eaba9f3b0e29ea32858369bc9b50ae6ab9b29d93b3653f172128aa9a98a524562e9d89dc550b4749f9ba8edb)))))))
(br 95
(br 96
(br 127 (k 7 15 0x9dd25515053924e5493b46a853122e2c63e5261f2526292ca449c46a5692c2ada50ca4a9d179892747c7d92c74879565285291e48d244794a409236122c394c52911e4e5045298d3b45d294684a91b492853b54c3459962238ee8b8ab2341d4d9a4a622aa84b12765092245a9e4f21) (k 8 17 0x8ba84ab2c43fa9c40cdf216323f91a0fea72ec92aac3baccfa20687a9d172f8d21771737ce71d156469764a838cf489508a109e6fa3687a4d035389307f154a23aa2e47a84136da11e92ad91d92aac448ca4aac437a063b9161c45549a9d23272a457e7a49cb14f69245caba2f2f4ec40e4e8fa1e8bc763245c476da53c6662255312b64f6925391b4ac665245ca4c74714e5294c5198a8bb40c2532758d3b26876244be5052958d3b5152a7708f93b0eb38dbab8dc5709393a9eab8b23e91c50a7698c5c3d8c23c8fa509223fa9e1aa5232a7a1a0a56fa3e51ceca685a9dcbc8693d29d428aaae3a2ac43e3286a84850a3bb8b242d5c93cec8e9318cc0c9f9769294a54c7e2e224a39772ae4e8ba853b22e8522e9390a9347e46cd))
(br 111
(br 145 (k 8 19 0x4251d4ec2ed7fafa42a7a5e8704986e31c26ee9d93119a98c650d4545153145b1e3ba56d5b26a0af7090c6c788b2eef6a99093bddc45a6695d3d3b438b9284b11274f2bd5c2446d55c4663e50ce450ccc588a64584f1b43831a568747852942a9a568717c2719cf621c8f2b88717d564267623239a368749d1c5e87e428438feab2c526508a124c52a425898f4608e8b27898c252147454c650d3b941091428b3194a5211193152650c242ca130d10e13a871bbd849956915ed454867f27) (k 8 14 0x2335f24f292324650994a1b472535323298a5693a3e81a1292862cf48d4548ac952147d1940e533b12986a3e8d9314fc28d73298ca432f0a3a5e9dc9d5150c44a1a8d3169a1f4b91230d5289aa328719c4d60687a9c8ca8699a72a9a57479884c54a539473b2ae2b1d0fe38952126892442250e1c47f3da8449a7449a8e37a8ca923286a2aab66854c7d0d46d4a1fd434663a1674fcf6318de56d4729d273b2ae1305))
(br 106
(br 147 (k 8 19 0x4f429a891ed236c4792948f48a8b49117474a5ad8f62ab2f475664be7e475412ce8bd448191c64ada47351573662e91cc4237494f5198eca41564ea447fa3aa114ab9a48cd2743526b6d9886ca62a19e9234a6331514a2c4e2294a75c9233fd294748d1c52a27f23476330914a2247d052448faa7254a5488d908fa492a915083662e94926a72eedca974998848a6245a9cbb4089158c344ed4e5c9565894936e7e364935251f988f68a8b12ed6725) (br 140 (k 7 11 0x3653346c519862e4a530ece2465719c4eb0eae24cd928cbb53cfc1cd630a54a5473b30e7f4727e8da065d9471f1314550e318cd558b93365e9491f8ec3c66a764383f91e4fcfd868e9412854a2ec399465ccfcab9b30f98a4717) (br 154 (k 6 10 0xcd19ab922e988509568fcc61f1d4a4ce8ca268d8ad3315c4d9b69574e51ba48a52746530e7b152aa2e64b09) (br 70 (k 5 9 0x2db310d249a7681a932514b29091989fe29cb3295870d24a2c8a7294e28692b09) (br 161 (k 6 12 0x23a84c3c50a2c4fc0cbb0b93351d1ccc34ee2e1b298a5317a793f40d3397892c5d2f4261e7f24640e2e8790f4cdfe63) (br 49 (k 4 5 0x11721e4597629c47c5cff51) (k 7 19 0x15753c8d976aba1c8da9c5291f40d9a8e91f61c5c1b47d40d22409726690a5d93d4a89359885364bb589155091f48c8bc7529494428a38f8df1521f093f88ba7d572e4b129ca112fab837a8e2e7f159032528b2ec3b8c38b94e7f1c853ae4539f44f97629d62599c48e13138a24b116292d248aae48e94d8aa84ab51)))))))
(br 81
(k 8 16 0x4bcab262848bbcbc1ce5f0f8e9dc18b4d1ec244b992ca4ab87a76534b9295399f852d3346d4d4a4e71d05eb06a69570f8ea3f7753e5f47040d1b498f71d97894a4d6387a9d571194865e27e99a8a8ea36a7cbe8e2ee9da9f2f276cfa9e93ab85f0e6849ec4658b4d65e935391b51d634ee3f050da434a110d1a50e3254846a32570df8306c5dd1236daca090da7b3e486ee9325eab669a1112cd316760be21eb1a36219c51948cc4669568926262a9a9cc563a1b4224e69d8be4585747526454de711569d91f1cd3b3793b499fc4753ba1a7292ab7195c8454754bedb31089388feb925423a9ccc53d388fe5492b0527655d1f4ee5e9cc650d52c5ca093e3d86729d1a9d86921e55e2e4ec7b8a9c6862246d12239c54b3629151eca52cd5220b5121ea5d0ca923a59b1419d8b21978b34548ad0cabb0ea3a2e53aa672ff)
(br 141 (br 71 (k 5 8 0x26a8ca8654d1c21e4697886acd2b8ea4b2708b91d5c4c525388a5238fe21d5317) (br 56 (k 6 11 0x61a3a475314665e8725f23212b1a3b4755c91a5e14258ac38d8ec9c949b22be9ac74a949663171868293e97849a5e61c9d0f8e8938fe8715e467b) (k 7 19 0x12f2125cd1d2725f050912732f30e4e87c7449c7f438af2304d4fe46a425498a8cab298aaf2f43d0e27cbb2468711e8e0a14c64648d61a3a5f192471549414349c6c764e1524fc949cc750511a62c862e8524682a3a13e5c94a9120492a925ccc4b14297425eb5a0a9fa84a929cf651d3e0a13da1c4b15c9f9189f29d8667))) (br 146 (br 83 (k 0 0 0x0) (br 61 (k 5 8 0x11e8b21e2b93c8799c879fe2b947339cc878ef3f1fc5250a8fa768e9b727) (br 56 (k 6 11 0x8491e48986a923415c93598b32050a952ec7fa065d98647cff1170f4386c95227c3c8b2ee8e43d032ee2e9f2e42e89a46885365264f48721552b1) (k 8 18 0x22e9d9fe91d5c2e6622c49f448732249f21e90a324759a472f0432e6622449327cb1448ff4a62a91d0c458b32c4c3505354bc5ea3f1d9384fa25152cc958c84899a6521d191f495548732ed1a244932ec952a49d3fa3c879fe48eae1670f5bd574ccbb48e8e27e2e11eab17c95454a9938fc2e6624fe462e5318a8ab9dc3721d27599234543fa4eb3479242c4be868825c85dd1c6dc9c7fd5d6645d414ed298a9579194c1625f10cb998a46245318a89f448952456623b2746421eff36d668aa46a90e68d091559524e9fd1e5d0ca5997a46a323652a3e89f2ecb31fd122546522424eb38e9fe91a442253e5d9722555231184810a25c9127f903611523e9733108d7fc850a67)))) (k 6 13 0x24eab9fc27e328691ca90732761a33a7e458c34763224e439cc674690d46552253273fd24415525345d46a544c54a669860ff5ea530f1fd332ec87142589169ac9c93977178e83fcce0a71)))))))
(br 111
(br 83
(br 129 (k 7 17 0x1474253b2ce9da1cb128c67e76a5a3612a669465897a9315c4d4d34649b5c9195ea1c5a97a9f10e9aa32aba3884a8aa0a6695d1ede54543466ce06354e8e8728e7b10e932ad83163a3aa6a5dae1f1d0c11fd432345447f2ae629ccd498a9ad38ecbc13f3b8ca3628669c750d4d499a7f1923b1ba393f46ede21cab54ece13b4ccf62bc650d2c6ae4551b9b91d2a53546e5f05) (br 94 (k 7 13 0x2e4a523238915464c15167646d074ed5349987485454653e18c55465571d127235198ea372f08b28d7227e87a0e8ac645091a44c859a52c2c15697c650b4751b143216691d42d4b050c18ea7a50a6247652545318aa0a4748d29651c2e42ff) (br 80 (k 6 12 0x24f0d4c43891b1511b2128a9ca1a8a93f5ac8f9093b1ccb98cc2c87a5693a2a4561252cd42a61a27e26c853585a332f46c55a1626acd2e6323fca38a962d5216389522f644b35091ccbb8ca3705) (br 73 (k 7 15 0x45490a6a48a1e18255b3632868cd8a8894949cc3515938dd4561221258c9d4b0b1274e61a85a36156cd2463290cbc98a7a6ea4a9792a0c60d85a1fd7c18e8ea9a5e9953490a4e486973b6088d242989e49092a7d2440e8fa86a956a49c93a5e85a2c9b4ed571d12f9c8b590a128689ca431d4252f516368ca2a559530510f46d478ea6221a8a9e52121cb193a12232b521ca91826e9ccd328e7729) (k 8 19 0x8ca1c9892f8ea7c529734c88d58898c350741552ff1fe54c2cada5e4a82c5367b294ff5a83f9230941d1923305548ff6093f41c9fa960183651d7c4689c95d1c4a94a4252951d054c91a58946ff2172f0cd454ff29582548953f946304a941532469ec4ae62a396241d52872d893925afa8f0b4a50521682cbc22a829dcf6ff11948616948a582921415fe631528727cab1882a46d304892d4a53b9ec5a9052d90751d2b4fe16634bc3046326ca33b921b3a56ff0a33ba1c3da7cab1f87b4bc952324894ab521251aa4485fec1162468a52c48d31a5e2547f28c8d3d895cc5472c4a94396cab26cec5dc3f67d5d2569392a4894a8492b435195496a7715d4985aa6131244b58cced1582a8e42c294f73b9792f415474395757)))))
(br 93
(br 143 (k 4 8 0xc6cdaa71d4a5054bc5ca1323) (br 80 (k 6 9 0x2c5052ad7384882a7d4a93c8c2564e26e91c85278390759d3748c9892a9ec9e2a48d15296121f52f2a50d4849b51e0aff) (br 94 (k 5 10 0x714493a4c94655890a7cb5264fb1d0ab4492162bfc44a2aa5) (br 59 (k 4 7 0x10914952a1249d0f2314b2f0439f5359393757) (br 171 (k 5 13 0xa52664564e9189b2c48590a1aff54c8c9aaab51d41233354bc7f94b05) (br 45 (k 5 12 0x52421442a1c6f1fcc6c188525bfc21c6f318975f10f530b12950e4191f23106379472f) (k 8 17 0x8ca6b5f35505087bdb1e4593e9fa572320b4754c82cbc28e12829318abfc1c4c5349474bd230d69f5c91d515313fd0e2250543495528874d890a0a26d4f8dcdcb3aee87246559fe1389eb3a7f0724697a425ac9f561fe9fc1d6751c90c9f1e11286bfc95315454c52713a3c92a458fe274a32ad0ab912aa50697fa8e9b119314746e93ab926ca524e5aa361fd338a93146e4221dab92a322960a6918817c7f91a5e17a9f2724e870be17ddc7fa4f6709b1fdfe5588763c4f918a52469aae53f071f91d23a86d1d530878e94aab23a8ca1b2f17252c8c564a38a8c6c9e3a534ab90a1aff1362155f7fc149b492ce27cff4fe0e27f233fd2f93909a39675dc2e4a5919ff072669fd1c9a88b4fe4697c9cb38ff93a8e1729f838fc3fece48cff839334fe8e18c1dd9d3f939369373)))))))
(br 105
(br 79 (k 6 10 0x82a2a50bfc98a2b1d12a50921284da44ac43892a449425ea948eb143da3a7f8da52ad44de629f94aa9) (k 8 19 0x2a4bd0cdfe6692233491afa16770ff424cd1ecee42c7b2fa5ea395c3fe0e6f1275897a51831a7727217072f8fe335314747d424ee2d4ce930891c483b3b46bd93b51e563b84752f484a54aa4a3ba6244ac4a128cc52a5268710e7fa160ae3ba6244ac49928ca1294a949a2c7f94a5490e2a50b4996a8f22a4f65240e3a19e0a0a58ea5282a1c8fa38de4ed2751c93a529d90e3bac4a5284c52a526292aba7650ae450ac486a0a94aa4abad5fe9b))
(br 85
(br 80
(k 7 18 0x1094ac4788f4fcb193c849090e58a6ca9127524871ad3d4c493c850d41cfe13f7f1fc2f23d078c909435532322a8495241e33354bc0d230b34b98aa6252a1e95a4e464b141e469792726e1ad51519b8ae43a0e97a6a1fe125ad3b3448f50d3590a1a2724fcdd075489d24466923214353620ecd20c9b424958cc1419a9aa128ac9c9b4ecce3fd234653b49e0e1fd4741c90c9caf0b)
(br 129
(k 6 12 0x4fc1c6713a42a1d36277073063227c4715c4192a6731887a1ca1a77073fc744ed4743a6e519632907f51e3b2f04746529a38ae43a5eaba6f05)
(br 94
(k 6 13 0x24e4394add1216ea627d10f191253e9ba3764e1f4a585952244878ca3c4646b4bd0b488f22450a5194a1e53e4650eb90ae4756793a5e48505858b98c90e89)
(br 73
(k 6 18 0x41c1da7f2701dd9cde19a634fcbe066a169ad5cbe47ddd4f49cae49d67414fe49d673381dc9d0f7b24eb381dd7d23438cfab12150454b44b14a9128b4eca3)
(br 157 (k 8 16 0x1469993e37c1d2713e18e862e4b2470595aec63caee27f5699946870952e7569999cab8fe2e489256661136718d3f27f561fc9f21ec651a1426c8928d0e1ac893444fa6cfe58c8728cbe3385413c274ad534fc86099271fe8710e85b18955188c21ca54aa626889d205ba4657223a3d274dd449820ceb90ce952250a3106309c2fcfd2b2182618d3f27e6611d3717ec621c95518fc9b86f9389f1bc5f839274853328d0e254b933854ccc486ce31a7e4fead6328d0a4d) (br 171 (k 6 10 0x23ace959172724e90a1f3707f31ace9fc1c93895668955c95c63dfe9aa0a91aa69591687058c9c8e4bc9aa4697c9cfe18d674fe0e25ea9a46829fcae2e52b22d0e85) (br 185 (k 7 12 0xb956c8f224953744fe8e4fc8b22a8ca164e4cc44cbd0e53d474cd39027b3c9d3f838238bf2709c93a5e870de4f90e2f9a235c1c4608f270c6a9a7e4fc1c6709e4faa68720e5ed3f93a8e43a146251cb3a9e22cbf2741c7e29e2fa7f072a6c3ace97a1c9fd1c2784e18c27bd885b392f9fc9c9b49) (br 164 (br 38 (k 6 14 0x82a44375231d0878ea4e9b0ca36946609623c92a4e952ff12a82a942a5194792acd1124a8f25a99ab910e374391e4a94d854b75062ca322a49b3352a245125287f1aa8719d7285) (br 31 (k 5 10 0x146952c49b304b51fe4d87f43a24a926286a0aa50612c57221c9f4d89f448512c52a85) (br 17 (k 6 14 0x2ca1483a8aa7a621a64e1a5fe5290e89063295125f10e5c9ac2c4dd44b442793e4290e9b10a2793e139272b90e95) (k 8 19 0x42cdebb8a96e93658905466ea5c49d337625d089255225c8dd68963891babb93e4d8c62124e3f9369ad3443a6a4d962d50b12249547a7f25112c107f23ccd2964ebb8962e495225fe1fc9f4d90e8511d4850f9b86f27c9b59c92a333f8389b4388b18c9fe24b3e7c9fcc64e1524dcdc4715cb39169faba98c9c4fc1c4da1d0bab09b2e4ba4fd2b5346a4fd2b6a8896084491e4ac9d773fc5c92c4fa6c874286721c33d9d3513c82a633f23a9f20a9398c4a9279f96761c9e3189b4f90e85d58c44c443a164e21c27bb84590f2709ece42d0543e8e4150b0beff64c4304c3193e2b28e0e2150f10a2c48f270ae37acea993f0709c829aa42a1c638f)))) (k 5 8 0x6240962b923cad9728ca244648f9090258a5498982dd)))))))))
(br 96
(k 0 0 0x0)
(br 77
(k 7 12 0x1071dc7f25227699b54c55663a1baa982a1c3b90e629bc2a46f3b90f59d7b1dc8b43bfc1ecee3786f83c2c41cdd06194a9552107819263ba448b5887f04ca447f8ea53032857241c7720e9340c86a956a9f)
(br 73
(k 7 11 0x17aa5424cd0be47ddc7313f3990b2f8a51530924452e6e765dd9f4eeae77142479124558a87046ac4bd2d63a85c1c59d0f8e854d9d0f848488e64354b470a558c24ae17b1d28cb12a42c4bd8ea468aa94244a3589530983877224a12a4b533a7d27)
(br 71
(k 6 12 0xa191a858feff2d46f0ee870ff514a5a494251c48c1c489528711a9091d4860ec390ea3bfc8ea2aa55e8438ef49285621fe52af56a9f)
(br 69 (k 6 10 0x15b43a6e21c89bbabeb19ecff0bd314aeb385f1bcff3bc2c5e8bd9b852af47e818ff40c4b2bace47450bfc2f6428194235ae4a93383751562af48514aa117250c0d0e9f) (br 67 (k 7 16 0x14fcdc744687f2363b855640ec8c944628ff595de3b2f276a909d9fd72d517a419130511d31420f1d4ad194952fcd9c572315126a94282d1c5c97a284b12f58a46885284a53f88328552ff1467f84c63a94c647f819420ee448f2508673891a9128c851f57a5284e8d65c943351091b50a50b15623fc9d90650a0709295529f) (br 79 (br 131 (k 6 10 0xb52c4314835e94658c7486a2aa523a90a465e851c760650ae44756247572549424ee47092924950545676509214c57aff) (br 163 (k 6 12 0x230ec531bc629cca3494314a1488731ec9518d723c90a5496a670bd2e4b5318d6294e67f95c5ee9e81a7e7f8a5424b94ecff3d8b9424ff3588ca0a8ecec37424a553d4647) (br 179 (k 6 10 0x8aa523ebfc2f4b58ea448ea1a8da2aa513b2851b54c24b91154867658c3f9ac83212a33b91c0f2bd1fca15c96a8495267) (br 51 (k 5 8 0x474398f2c393aff0fe4eae47f9725ead4415251edfe1ee12a9) (k 8 19 0x5196254a7e87a44415525896aff21a8aa949da070915216290c1525455fe26abd2c63a2669cc152943d0346d1552848e76a918a50ac503849035c882a4a8abfc5e9231d20654c244aa9450ae42e152ff22aa542450ae44f3723a848a97f8a320c631fcc52a41533b28612979dc5258a54a76ff07b3b8d6279be9c989238e890af4a17fa1220abd20a5497aa140e6f970b52c487a6f1d4890343d0b4351552862a16b12a613871633fd7a2e4bdbfe92212a358e768191c2f5228494a5a9462e4850c57f94a5caf4a140e6e57))))) (k 7 15 0x4ac2758c246767717c1cc82cee6ecb9bc29491224b519a52cbc733b92f2fddc22b3b1fe0b570778ec1c570226768291cf68397753caf47256334a515258c24ee2f4772d4ae20e572a4773f90715c7737c2c284bd2d42c4be34922c517a551c482a1aa93b8773f877378a52c4b51725096a5ecdd9761c42cd550cee9fd5cae15e8e2765ec9531217214760eff))))))))))))
(br 127
(br 83
(br 94 (k 6 10 0x11d2a50b414586929890b26e432511d42e4aa68a942e5ea314628e4a978ba4959a136b5a5e89494a142e42c12626c846a5f2742e4216b278ea0a4854707) (br 108 (k 7 14 0xa6c9d2b45d450db2c64e99a2e2666d9632797ce441c7b354b1162c123e4f490a950cab0e2c1998505766dc1ca5a82c193c54355433062a97858b54c14564e4552f838a32ed278b8d5454c187cc4434b16094649e5e8ba1f2922a9792f94828e7f378bc1405da6b0486a6247cbc31c1e4e264a329ac14d858c1d1b2104f54193aecb12631583893c3515515ab09) (br 157 (k 7 17 0x92a56858dca14847f25e1c47f24a90a2e9b1bc9151892a8d072172f2d9ab5cd6722a5b0b6a35450b338770eea339915485433f0b68493605ccfd213d96c8751e1c4ad214952f9fdbc4c64a97ada508c1584d3c957fafaa33312f94d2c1fe0e9784358e864bc87398d550d2f24a8a89186c1cb618233c35094854327) (br 178 (k 6 13 0x75a1a4e319523f9164db0451c1c95b548ea9a4757243a4249d0b48505978731fc3364e46b464f8e247aeca38391d4e541455311563ac858249c98c5539415aaa1) (br 185 (k 5 10 0x9ea6294a2a90c9c93a667f23a90a8c609470f24e8ba7a98a5e8292742d3d90a12a1) (k 8 18 0xfe5dce52743c0fc81156730d1628ecc498c5454c1483c245191b2124e2a8db17687946558e85195642355395362a47515486624ad2182a8e49d0f22cbb28f1e1668588754a8c6a98299ac6519fc8aa5e42d156aa0e3d855c1d2f3fc9c51a2c6856d60892a53474cc3cee0e7270e6bdac6999fc8b2169f8ce3fa8c225830f05551d3193a1e4c62a8288d90a84461542ac8490cc5152430551c4350b4a5154864e305333fa1e217254a5054854677188c1285330fe33542285532711e8b1624499a438a942d42a311a52972bb1f84887e2aa8e98c9d0b43d2b0998ff3e98c548591b214141ccce518f61fc9b0c691609276a9dc9a20f2724f0f4ad3124e8591b2108e8ff3e98c550513f518ce45883cfcfe22c671ec1ed5307938a3879dcb749))))))
(br 79
(br 131 (k 8 15 0x19370d174948ba4b7b26292a5e90a8c5193cbda4a5ab265199ca49427323a47cfec3a4245e7e2768f97aa32793b4851d45ce76319323d0a5a915425054352f47d2151850a767f55ccc475334bd1f485474b12a68917495234e51f59d4729ea3ccc5ad934f58b90a668ba4b3f033cdc9561cb58ea3f4b4d8468b54d8c63fc7c8fa92850e246a842864282b66a2434d1285520411f642848718ab649b92a5c8e242a84a0a5f1f08728c8590af58abb) (k 8 17 0x5eca5315053b8aa1687cdc2e62a86d9d470b95ec75170f699a3ea5916698a114d764551d45c4a96ad31574342ca9216b9518a34fd1747ce44e63a9890d949238292321d971dd774de4228c773d898a7261c753f1494c4955191a85987214290d42d1f14677484485a623b2e8747cbc98a42146458ff635bcb7b4d338f91f1dc5191777c793313f45d464c65e9ea42bdb9933147874fc28e7f17243379d93b47c2e7a55bd5d08e1e9da7299a3f4721e43da69fa66770854548d2a543519165ddde93252468f889344a12e62a3450f454b9849174bd238685193a3b9a71f292852863a2663bc7c3ba669fcee4ad5))
(br 67
(br 85 (k 5 10 0x43cbb1422ca4a2f912628c517ca154a8c549368f0a11ed333f8c54847f4cd4645d7707) (br 93 (k 8 19 0x162d51c4a3a3c90a8c18e0e519aa23a8aa4e90acc8aa43674ac8b0a98398c90a4a8ad4e9241f1e2ca58a2f0728cd54bf024952f59d531472a60e63b9a1442a2e23ca31aa46a162a48d1782a1b5708f49e3a19c8aa3d6b0b98ad5daa275614f4b111e4cc864a485234e49ca8f7b58ca0ccc3184e27acf4b14b31b37278395752e5e0691fca99ca4a62a5f6b51c7c214a9264a52c60e4e54643505455aa2965ed908f9296638952529254c925519151369793a51c860ebd) (br 89 (k 8 16 0x629524f083a8c9f3320e41ca95198a3704dce5464c8a36aa5f87083952a33146e28f0f7b14f54d8b838355259bd8d464df26b39254bc356c6a3c39071b699a8ef67f1326a8509ed468b08583a5e6a898c7d3b41cacc5492c352f12facc854628d17571464853383898cdd0741509435aa9297a4850dab8bd4dd1d4a68e1678aa8ad59d90d4765ed31226a88f4bd45548992f485574adcc547698549ed2f35497d74fe355254bd2345c9c90a8298a522661a26451d5d0fd1e51d2718cef492ba8aca451af64a10b57285ab0f) (k 7 18 0x93a2e3fc1c58c9422c995488b58b54528d344869c1c89508892a9ba4691722d36284852ae908b5c5d3b8a96bbda66879fc978e4bda2e45b4c1bc9e45a6d7206c8b0a5868524eb0d9299a46a0cdd07f8a916a154883a2aa96282351d8a89b23643075ea8c5494a22e9b34c26886c7af643e2e95aa5468f04294287a6c710e4a92354628e4a1574d95246a8e0e41d8a147075e91edb))))
(br 59
(br 97 (k 6 12 0x2aca96c893dec5b24f634de928f85595252a6492a3c82b552f0958aa3e90b06ae7f058c9d1e419cd4b) (br 85 (k 7 16 0x182a926c4d8a90ea6ea6cd91864e671ba5492a8b06929552a310b0938ae1a1129b8ae428791682a672f475321b666a434110245912929ba690dd86cbca4ac645a671d609573648925f4925edd10babc9517478c5abf3f2425adbc93d5c42eae50e4c33b6ecd9378ea165950b9fdec48ecacda76a0a5f33838a123c375125f0818a95266a1269295467f) (k 8 17 0x5a9425ea3cb114a254d237536859a622e9b27eabd0d0b34cae0951e95c4f1cc9ba3e8b8a5336ae1a4a51d46645e76c11826e94aa9314fe50d1727e9b42cd3378f6a30a54cd6a4ea1e50883254294cd14eae87a66c15198a0a54d94342d7aa30e243d3646ac51edb051a6c852247e2e828c7ed5528908fd1a1d49b244a5234ae294c62a50d164652246a8a326512688d5344590bd2498899a49214c427d26e60a291252a9268651a90a2c9123e8d328e3e5ec946a85d1343c96251a0ab2c34cd549c45e9168f90f42515ab93f1cca34beee334b193b751eb3)))
(br 55
(k 8 15 0x4e4d5494c550d0f05742921509b33f06e97aeca19aa8fa933311c22d25558509b33f51a664bcbdcdd335d9a66199c0fac14bd25559861aa7b4bd665dc9c47cd943cc5519a664c27284d95d8d91471d55c5c27e9da3e99a8cd35c8509b23493699a8ca560893a548923450ccca526c4a882a431f4fd36d30d22887142a8d662f749326bda84a34ec31af73355c1c2ccab43c59a2c5b1665db4e4e43c61c9d1f2b92722c49e7e45aecdb34ca330cce28c9fb4d2719cab838bb10f4da8cab0a151a4e55dccd947e2e8f)
(br 51
(br 97 (k 5 8 0x1524d95626d76b2a14559324e96a8f1364893a20cc555952d9) (br 85 (k 7 16 0x1b33f13d7b22c34aca97aa41a5414764e4598c4fef6459470b24e9b136419a2629721214c5279f8c68bc1c45e0e8f2ce45cbc3759a35936c119a8b8d2a3508a128d339d841eca43e5e85cfc455299f976879836719a8298cb2a4a97a3adb45d0a0859bb3f93a2e8f2849b315b27f) (br 109 (k 5 11 0x27a3e9baa92750f4cc34ae40d3578f9b2a313351a2c13699c7cd911abd5193228d528f) (k 7 19 0x4bd271f90a2b90908d668fa348a244c1c711123ea1483cbc668ea34b05425a85f5487d474690d2429742f9d46095d36bb04124a38a6cb51524d91f416a28384dd5c9e458a12f4d947e2e2e691cfd179392d7631a3c7b09b42e7e23e9b8b91612f45d421a5b28f85ca85173651f1ddac99cec333f8509b33f26e3b22cf6a3))))
(br 47 (k 7 15 0x47d3b3641ba1499156a309b28d0a26cc36c8aba56a326cc38f95c14d2f16c1a4a51ba15664352f5d8d955c9c47d574ed4610b5747c5361957172768f8db1ed4628da618c4b5d8bb55c1c2f4d930e1e5d91f1465dd5cae0d351c8b348b64297ab336412d232f67e45a56bb1165d92f6c97aab938bb28c4fd46db18c31aae0e0715ea3e3651f486aea349cab30e2e8f) (br 43 (k 8 18 0x691f44724a9b12220f3f45c8b4d89fa1f1741cc1d5e8622e5aa6c368a6692951a2d616a3116244a50e3431829b42d46db0bd5da4e45828a8d278faccc316a508bd518c3921ab89e93c7cbd5989b28576d30409320a64c9b51d508d24ce3ea35c826d426c89b34a8d822726c8d239a8d6a142a34584962ea32d52747828546b909e308e6b523da614a8515741d323891e29507979075192145451cc582a1142518d24d94ad95d8b9264b516a52b6495c7d8657d3734caba0ea349c6a98262505519a449c9b8f96c3053d1c4d536c8aa0ea39888ed352757c63c48a382a85667f) (br 39 (k 8 14 0x2c69f8ab9ee66a325e92aacd32ec608a61821b8fc272ad471711c285934bd6645c7b4d9574952f55c9c11aa10a131a448924e9526c9d8a126cf60789b1389531ccd6626da6418a12d4a926d7658c4ce0a9d8ea7b51c1c5cc5ba49b25ea3e0ba42a3e5eaccc325e92a1eab9382cd8f559362cd8f61c9cbbab946186bb36cab1769b176619cc23a2d0f1364684e1986e55a8d278b86984db4d5749e3e5eaccdb0b13499a234274d83725aec1fc6e3349b13a8e0e8f) (br 35 (k 7 19 0xbda169dc9d174cc21692cfd6736d2b45d0a4c89b1f5826caad0f22c52b4c364a989d324591a5494a55aec306ae29a564ae4e24b5750e2e87b0c4d8d53486d99a3f24eab42acc1a661c3e926c97a8f8ab2ecd317669a145b25ebd25ed947e4e1772547c16cbd598c727ab81fe9238a4a5eaccdb2ac5ae7e55aee0e17a6caec45aac5d8e687b0e2e8f) (br 131 (k 8 17 0x21409cbd21566d336cbb2aca327e0a25b0ec531a69fc14275991e10c6b54cb34d9210e605ca6a323c04f3b47c8635a6c2e8a2348ea3d8434d907276d97616fddb3f3319a9ea424ad5c92a433f1325488530542bb142254a159b4c93b6c8312a8f31809d425a936bb20cdb23c9610b2728d3f17b2cc0ed5ccc02f6542d0b574ec27063479334bd324ccf65193325a85567f07b18cfe14c1d4f67f5185098c8f28d76176938f6a91ba5eca32ed3321757428a39d83d98c4b509fd56370a52a448d1f4bece271425498cd9abe9789b25ad692cfca0a729fc5d761762ece6938bb3f8b613a163dcfc3718d1e177574fc7323e9796353d2f5d905534634ed2f999314bd259f9fd6613f66c8312d36479fdb60bb2a48eb047b50885a4b3f2ec0ecb3b2a5f3342a767f2f5563f) (k 8 17 0x21ac11567b49436d361ed9359976d550c5dcbc5997622450912ab36cc313759d1f55cf61587e1eca6b5acd8224e29ad6b32edaa2ae8521297a568ea851f3658342d3b09c1f886418a63310a9d9b247542ab518dc9583d945292f56610a7f2c458b75254bcbb558d947cbb619a624a4184320e7e19a56bb18c5eacc4fc636ca3ec318292aac4e23e5eaccd32ec272ac5e97655cac559a6630ba3c494c15d860aec2e2cf5750d8618217558510d26296a6d304a509cab518a3146558c15da84589766d9561c546d914655af44d82e51916bdc7d1e1b638a8cab30c8f9255d95669860e25414742723aab519fc6f17))))))))))))
(br 83
(br 131
(br 132 (k 5 10 0x2c49313eb989355aa6818a39dc749390328c8ca4f3f63c51d7cb1a969f9da8e1fca323e3adb) (br 142 (k 8 19 0x43aeca334c55c3c9392f1570f27c4621f815aca52ec9f3b8d32ec7e2acdb4bd0f27f5613e55aecd313e55c3d1b25e6dc9f3aa124e4bd5327e1f8f14669a1e11ed32ec4fc3d1b49d43732d65d94a58cc152d1b34c4853e47aec5da8d43652fe97a1e5b04fa44b58792745ce61c4912d4672648f69a3651a4c2373d908a346ec228eb225e55c3cbb46e6228cbb8ca82bd2321fd0f9896f43e8292a72938a5cd48b932d350c55a922d9bb512e6438b7274e65f030a8a326ec9e5e37b1e4fabeb1903a59473b) (k 8 17 0x69a36456071736c49c1421d8b5dd4245d15818a35eae4828a3262bfc0db617a4fcc49309f98a33038ba6c454db41662a542c17a81cc62f6325e3d94b8591524381c586e43d0ebb886c5ec645c7b2acdb27f0bab90bb292f36e9211b174bd0b2ed3346d0f5e897c5d1943606cd0274cd5b673190a38caa3351798cabb312623365f0d10528e629ac5497c967e1259f9fc51d7eae1bc8742d2fa58545318cc1535496664c42e67e4f8fa4399b25434505532c67e4fc5d2f81cec3649fc65314d44fdb3259793f63d5f292acaa2a6a7a9ca6290a4a81cbc4e67741243356d8db4953d505354e42449ba4c34524bd9f8fe47c861727)))
(br 135 (br 106 (k 7 13 0x97a167312c8749c33b0c4654549ca58b91997a16848c342d27572328a866a129386d9498a160e6cd49cb98c858cc498b3ec5cbd27868c11264fa5e55cc439a4f418ea843d93150529455224c498ac7194544aca5356184ac654a4d612d9) (k 8 16 0x8f2f5031723662a449ba262d92f51f1707b4da4e1fd564f519115a0c9d4547440d628ecc62e11e2792718498c55b31761b04509b28694730d172f63b1b07350925438f62a59f21d26a308f92a328aa3a28258a3b1751cd44899a528d96190d465322631938a3649ca530d8211287232b967d4618245c8798aa29094da495693043923815ac8f5193260a4ea10e28c91a237161c51943a4ebd10e4c983038ecbc93909928a9498b621ca95e85ca8a8ecbc48d35321a65ccbd464bd411263ec75454c49b294339276cb0d824bd4730d6528f49212d98dca484b3eb193649cbd23357285820cec78f647946931463b91f4919abd929352925ec95294665f0b)) (br 151 (br 147 (k 8 19 0x94c741763cc955542cb390a52525394843f5955710ed924ca12ee1a81a3614b1736e322cc59d6cdd8ea646ca725cd434ec932f4b53663218655a4430ca586cec932f51740d1b94886a44cd928a697a66c5d1990890a8439a2f3b1168d8ce932f5038e81cc8b86a4a9328616c100e75f2646d6195652b6439af42a4e633956938b90d4851b2f42acbb16c93295b25097a8dc5d0b9f91b4750b24d6645a3c2a46da4473182c321c608323049a5aa9692584b11be7215baa91e5daccada82bb96aa510d6199ac127a509265a9b33f8c97117156565ada870d989391574ee7aa0aab198b89fa2ed92728ca62938d861d26169a81de92998876c95f56d779dc36522b298c34a1a771742e4a182a6a374914a59982a6cec8ca863ad5) (k 7 15 0xb912155d42485b25eaec6187310c235863794a5b9d91e334b95082db0c61a76ab295b21ccb91596cb0d761cc66cecb951cfc509b249946d310548542416ae20b5f34d354a521295b25ec6c989724c9398ea528d98303)) (br 155 (k 5 11 0x4c5298aa3a849b2d521681b051b11b66a3a82a424fd1b27d7ac781823f8db0db228cc181a7717) (br 159 (k 8 17 0x28e57d4761ca43553994cec338f681a86db0fe6a93b4a5219cc2c0b71943676509266c97681a4e50c18655d5cee30d41295b2859427f2a66c8d913d86bb40d8217321282938e6699268197acd4f4db1869da621fd9a9e962c1929412c4c311a4f8d961a66360e649b34a50609fc4f2ec93c6cdb6cb0d1e10d6692a829fcd323286a0aa127a30d15245b658a0ad920a69856b585b338e693cedaa141498ae6dac68597c1fd9a2fcec1bd626aa1640cbd2b9cc398be8187367d3b49ae45e93b81a6d4717) (br 163 (k 7 15 0x55cd909ca8d43b18ce699bd1b40c6190d464dd4c62e9d8c108ed25654d49949a2e37c6c459ec42d165dd5ebf271575be360d34997b1d1b2b997a45ca45097b1742c2ec738b917af0932f63a859b294e7c42ce6459a78f17a8c8bd8edbe4e8f2069f) (k 8 18 0x276a33546740cbb54d1b1430fec6439a68dade5bd1b34d3128db23b8a39da067f2078f2de278a31316cc6cff5f1aa266369f0a919c7f5be3621d1d63c5b285768f22e8588aa848ca2a9aa2ed96a86aced039290b3658209ca86c1494de6aced8f5dc9db6c5054d35ec9a9b39bf9ab17b7849942d513b3f9167b0f65dc943f9763db26c1af89c887234b1485b24997b1708aa3258a4317272a1ca5b2c31425ec2d1e4a51d0a0dbdb24351d5097a81c5e372723657e1657d8f42db646cd3264554b949a16a308ac9ebe698d35fd3b92818c618fd0b2864f5f60a3651a067f18251a061b2d5304bb34ca3afe3e2e0c354c36e4ed504364d2b56e4e991b33b284d346d033f94717b790b0bf92a90c9db212a9094a50c9ccd3f959515312627d28576458b65e8674988751c5d1f57)))))))
(br 79
(br 131 (br 132 (k 6 13 0x9323292a4250931146398ce9f93f3fc944fd471f9da1edb08548539b2926159a3956a19b6a9ce5258193d4e63e0a3c1b3eba963031474b9dc74364a128ea7c7d76558a1364938d9b723) (br 157 (k 6 11 0x8ba3e8aa94b933e915448f8736ad665588aa952524a8cae5473f1255c91552a3b4b10d1625cc95b628c671b651abe7f8e91d9788e94a54a8e2f0311f82a4733) (k 8 17 0x415230bb82a8228e8f8fea9ccd1b91a2e9b1a287891a2ebb40c7f43d36871428192640d465e846d0f4387ebb9371f0fa9324a8cc0ca12f662b9176519b685d8c42c565218ba17155c82f572a346e0a86d3c36d1748c6dc5423f3f4cd463f977059888ba36a340cbb4350fa7a94a4a9e50a3e45e4209ba874928f1f51ce6c62be8b9638faed878a8b4ce52f2d5210932f5723994a43a8e9633edb8a3244cf470bb2d4a34651f54e731707f9c8cf430fe48d0453e2e6db1ea9a8e8fa9731296adc943fab2baad2628c9cc6a22a67f315519ccbe0654c674bd031e4b50c63da5e5a9cc979fc4c90e3d8a19eebe2f526a309a4794a2cca3274c543b6cb297a4960651aae1e4850f19cb5165af9fc369033f96a45e42bb0be414993990e8ba8e371d))) (br 139 (k 7 15 0x224dd1ba5591b5e94214692a5ebb40cb18fa1c7305ea3c9522546629625a8a140d56910d38ecec2ed121255da3cd5989ba9da6c6a88da0cd14348925546206d528d76a504553f9ca5f1f2f49317b0f2b2c1a2a82a5e92c0d4640c21e06a3494a15d88197aa38d882c0d3b285aab904c9aa92aec6adec7358c97c3c449524996a52c6db20e72f19e762ee3ec3) (br 151 (k 7 16 0x870a323e8a8ca9451eeeb3a6e52d0f1d0b5aa7034a51ba3a434f26669cecc31221b836cab8e97d8b0be235168e2623ba8a1ba44573984b1cece0e71d9b868ca419c7328c891fd666296255c750e10e5ea531d17a51e631952823a0640e6e43a8c993557210e8526ed924d870f) (k 8 15 0x7730c871a74723a23269c768e9ba6a173094865285a8ca3a3c9b8b95189e28d7b43882a46bb33882a8e6636d3328c22546549865da1cfe213474dd7f4e5a65dca6a6a9fa0b474de06d51313755330d3b36d2384a2a8590922d03bb8bb34d3fa3c940ff5f5dc5ca9e61d1c67948a3c24b953cc382c6ca59466d972a2894933474dd8610aaea9636d4b8f927298488aa1aa51b249a3f0928eb3a6e49a3ec312650ae5aa2845ca9ab5c7c99a6b034dca5b2e2f4a5c7d492925edbd5da3898adf1f5066f258e8424c394a1c364bd94a1b4714794d042cd0e2b8b334d35339871d13530e3b378d85e94655b062b747afaa661c768626e8ac96170f))))
(br 131
(br 63
(k 8 19 0x48d2f24f0b1362fa9e8488ea46858f259d7d3f4be4e8792f99aac2a4a59fa128e93f55d63598a7cfc5f55b6c45d9a8eac63993684a8c858c6d311755aec1f486259174ed4f81a1e5293355d034742a31d81a7290a1e99cbd1b2768dc142771f53d2f999330bd7b3995f8dc8c23b7b58c8fac73b93b6d66236b34991f41455d4f6da3e8e91d81a673b1414851d46d7254c5c4750d8195282a672f518db2cc36ebe5fe477b53c6daa649e9e8ba6f030a8c752581cbc45e066daf637a8c1ed4191aa62865e81cccb5a66979b70f55840d6652a66629472f08ea5e9328d73176986947c48490dad2358e3e11d9ca3e9b99a4748d2a6634f819b31724e8b85194b1d436072f2ad7687)
(br 59
(k 7 15 0x40cbb2acd31635ed032c684d5d462da6633f4722e82d5d235da4f1f23e6f11d4360690a661aabb24cab93cbc528711f49359851acdb62cdaa558734cc4328cab97c3c10f174bc9347415d363990ecd4254610e7393821d663dc741271d4cd672f8789b47d5b4d52f0e243892c5d1d1cd3685a12a36d8a35589b4744251f91a0a6aa5e55e2e872ad764750542da68f)
(br 55 (k 7 16 0xb11c467264bd2948ba0623681c5c9e339038789dc5c675ee0aa322e5293a206afa3f175648b99d0f51a6c11bb78ce9f9271742d468f1b719d0f51853c872451d51af4b147b6c49e5e498306851ce1e1446751c7492890947838ead72f23b5312746d0a934ec4ed470521e93b6d0e85acc19d2f3561e5191eab) (br 51 (k 8 16 0x2a6b3246bb09b8ba76a30b393a064ed05998b36992640d33519572f17b5195648d766d97c51c82a5f4b23a8ba0b7b1738ba8e82a135751a6613951ef71748d095da362ce9db6d1d2ee4f1f05092a49d1d665c93a4d946b59564749d2a43163aab28db62cca92adaa1664ec74ab28e5f0f156698db48cab0875da37174d849acca12d4a32acd3156bb46e3a4bc5d8bb43952319568dc5c55c8c9794639b6d9a1571d36d238489792f85acd7b4fe4e8f) (br 47 (k 6 14 0x47a4d1742c49a162788da968193c4ee2f5743d0ea348c21ed9af6535180e2bd66a3a84a8c4990e4496c7347b6c47aac24684d7d4f3551d49c47d4f918ec4f40cab04f81cbd0ebb) (br 43 (k 6 18 0x9886da8c9326cbba7a4e4f0fd570a5d5d63518b699a3693c7c51aa66d93655c3c16d4953717415094752f11736cb3aba1c9342d4693a1e55824a6ea6cb52657a50a3a6cc5cab5d92f42da68f) (br 39 (br 93 (k 5 11 0x1033651f2e62e8491f8ea0a4ce5e53d094764687) (br 81 (k 6 14 0x66a1209d3649b6c1831dab21b0dcc1b4466cc1d643643cf668d7c8f18a1b9a26991e934ee3a58d032ae6995524e3681d3ca7d7c4da3a8f4be2e11da5c7d9323d6340cb9a3a47c3db687) (k 6 19 0x42a4c9796a8f42c0285192561e81a147914281ad673206918ea0a87a385c8918ea1d0524e5e23a82cbd1f9d88d893d251e73918d34fc9b85acc4744d93a54a1d2f87a06db))) (k 7 15 0x67c5448d8ea2f031035d8549ccbb10d6655c9c45d2f48c53d638ba0a91d5d76246abaecb68d8db45c8bd5d4693c7c0a140e3a7354d66498b608540ce6b324da652c6db36c1aee40ebf1d023b6e3a933454651cdb6a9560e6b328cab97c3c878a4c8d0b364e623a9310e49cbd0b69a2e1cd2f6d91d45c0dcb6298a1364e62a50e4db6d0b22e9fa12935193f42d562469784e6aecd07d1d8ba1d768f))))))))
(br 139
(k 7 11 0x12512a459252550a4bc955097b498a95e9252554f294876caac6690e1128726c955084d90f1d23a43a8660c652522a8ca857a24452a1c6da169baba8c485b2ab94a13a4c94a3892ad924a8cd5d6a1b32525556c3)
(br 147 (k 7 14 0x49c74ab305290a39569192925486ae8494a6ac2c2ae4b60c7b1bc2da4cab1569494b0b598ab45cbc6082c64a90ace16a1a6c0cf4b0ce15dcc370ce8f90c979fcb99cd6359824e4a6ac2d1d4a6f622abbc2e56c3216a18b397936d3) (br 171 (k 6 10 0x5b4714242adb62d61261c954346c8cb166d86721d2161cbc2649d2ad1553cce2b94a1bb25356130b) (br 67 (k 6 14 0x30cab11d4d44f1cd666998655c941665897a6dd1cab92a8c19c732456669986558a3963252ad474d1778e80cd67776995661cbc2ce3a51a5e61c6c6da3a559868d8c34765f87) (br 195 (k 4 5 0x619566dd1c599a6559872f) (br 59 (k 5 7 0x2592949536db2ac1bacbc264aa1c2cbb926858961b9572f) (br 43 (k 4 8 0x21637a5e49a8cab34cc3) (br 27 (k 4 10 0x2c64aa69aadb42d2f34c33b0cab) (k 6 19 0x6706d92a670cc3f1bc7b24e4aa69aa8d86724e5eb308e97a1636c4f53d26a334cab0676c90a16a6749a3ec316628db6c5ac642e9e6995619c9347d8627)))))))))))))))))
  · exact (br 94
(br 128
(br 147 (k 7 17 0x4f5211719e9626693d908c794b044fca548cad5796616652abd1714b0f2b5862cc57b0d822954e48cc16b8878b68f2ad1729dba304af2cd6e66cbc5294e59d4b4fca5639822b660cbd21505ae15ea79af2f6cbf4979624389fd256112f5aac3299e99ad51662cd8531db2548af29cc7335123658325) (k 8 19 0xa72ae5b9aebd8cd5bd4f2dcabb5d7b90abc534c12de42adaa6a1aae6ba9ea3a2f631fe6b8cd909aad306091252b5c57cee5eb3abe4bd55304dda7a8e9b8a32bcd315a6994660c84d57fd2c0a9a7cbd5e69a96b18af34daefd19a4f897a86a7374d9334c1355fe69a2f3f12b50d5e28eb694aa7668c129535055cbcfd4489b4dcaf6094b77242a19438bd8dae4f94713da6ab42a29fcd53d4a65e990a5b756f9799a69a8c4b55197a436b0cd30cd797a5b571464c95a95d0c4a4893369aad8a3b4ccd36d672508f96a565364a49652c11434d64a95a7ad57f87e9826aca5574ac60c869f0f28eaba2e43c51d6743d3760cb4fd6ba7e28ca16696ec7))
(br 140
(br 142 (k 6 13 0x37c57a3e6fd1460d745195eada466996751096a86a0dbd7f27e0eb3863d1d6b2bebe4b56b3563e305bf4b05199ac19294a8f88929535a19bf0f) (k 8 17 0xa726c2bcc79f96683a46b91e4911be63a464da845055ec10df4485595edf3567e156df21caf8a94a4f525838a394aa72bd836323e97a56a18df34d1f2bc6fb1e7e87a2b7713e5b869c854b6f89e94682b7ca0a469fc1d1f43d5e505512466cc848396695a46a1438df2dc8fa0e87abd2241cd52dc83a3e87abd360a19f91291b7c9aafb0749453a1ed50a76f94157b059a1430715266b04b752d1487a2e58c8f31d8243d5e8f9aa97b0c5f53543e5eb19aa96a8a4953d4b5294ad6719a95d7d1751c5b61e96cbd820c15061f2f2dd4a2bd254f4b7a868bc84b2ae29aa8ea1a2f2d4be0e2db570cdab93eafa8f451cc51e8ac791887d0cabd2d238ab5c5393e41d6f57d2f47d5e20eaf27e7e2bce627caf20e66cfd1f63896a7f2f494d5455a629cc51155153fb3a964fe4297ae460b5c1ed15304e6238a72bcc744b35bf3b))
(br 108 (br 130 (k 5 11 0x57a7707264fd2944851513e6b95f4183a864286bca5237eae4d525ea1986dd) (k 8 19 0x51c93a5a466da5f41296979b727141939ab51141939af0f0dd08db6ac26ed355a0e2ad20d494c94615ead28e8621c2e4c227abc91b5c51696b7bfc0ba43ab561524b95798f272868583835edabcab4dd6088b28aa1a828f28ca0aa69d8b9a6a4c49e3c2e68295a869da042bcc793b6c41d17a2dae4b210dd2aa5c9bb4d15f4356932518af14d2cd5e8b97263c9c4854ba6a46d74ee4a6acd44bdae1b697d064e9d92735d45a48ff30cd74ec1af4b297b764e8a7fa764f2963d22e9d9fe730568ba33abcd3839864252cb43755aa493251a86609454ee4a529ab291aa83835653615c48114a3cb04a7a7741a594d0b334cc79fa8707277253064245c94a42ff51857c9c4798657bfdb71525a2e535a495a62a4a35d49194c524725949792766bab54915e6bb1682fd)) (br 144 (br 92 (br 97 (k 4 5 0x2149913cfd13e4c9fac7) (br 86 (k 6 11 0xa72bcb721e1950757b5c4596e4895edf21e3c87b41ccac70a34fd3b639566f93b49d4e28d3e5bb74499466396ed3) (br 130 (k 4 8 0xa0a4696a7f0750c6b9bb2f1aefd) (k 8 19 0x42936b11a48aa644cd95ad0fd588d37d0fa96a864b545979fb29363410d258a522853229c7b264fd43cd71ccdf14e8ba7c5094e4db1cb734ca4a8a9290737cfd2de5aaf1f9754b5715954526aa2db45b9327e89a37d71266db6116e42b752514e7c7f9b64bd4337d123d8df50e2a49dba91a7e37c9b24b151bedd22f3f16f23da8df4552313edd4ff3e6b0af29ca33765e48c7b374a331d6e284b716f431424c8e22e9f463dbc7fa3b2d6f8375263ea2f3526a4fe9b4315e6ecbc7fa3ad8a9b2d14d59421b68ba4caf341838c525ab4db41edaf557e8a72dcc71ba731bb7b20e6e9747e9be8992a04638654bcd3285322bc57b4cc783893b5cc734dfa2bcd35b89f2dc53e6aa5a8a9d9f52d13e359565bd0c5bdbdbf73)))) (k 8 17 0x8516626af2b11464d9f5553742b4ddbc8dd18a551ba691bb1d589e434a3a1613ea8b3d5e4dd60ca43047934a8a6e98b492d266a9a6242d48d30d5e5995669a495a28a8ea9c932b4ab37dba4b525554ad37437cc1a49bb1d335628907d586d22b73d9491224a8928e9237dba5543ca9241b148298a4d5b53d0ff44c944fb7463a52ad58a443889b30c7ec758a3351231c8b244895681e465505299e9f54933a928ca3ea2582990df3893f60a9a6e9fa584c13f4122713f58a60ac29e906539bb793c8336b66295a3e852597476164435d45336b73d27e9196660db44f47d2b60e918df3362a60a0c5198ea74c86390627cc76649a3344d21c609f54f6124e8eb751229a9126c23d0f29d2f6dafa5b8c791b5c5f5af454ec35e9e4fa1f1d2da34973a68c18e8c1bebfe92a1)) (k 8 18 0xdd48c7b0f691bf5051ab15294245fa1fe6bc3e4a24d173552d49c599b6fd8eac46ea4612735d3b514cd3cde43364e9da8a39a46a92c6a2a776992828c79336f32509d99b2554cf4a13758927b6996854c9499285fa285253763a2966f945504372161e8ac94619362e9b64544798e87c754658a5edd21e35c91d164a96a7f3d948929fa99127929baa90ff4754592851c551d6eca6a21bb154b4fd1946ba7643cfd8ea47250792d49a4770ace8b731e4a32a7a1be63c74c36e94b29a4b043754d295bea19aa0a51e8f247e5b612c2bab22c094649d624b52379122244f349195fa4bc6dd145068b4b246fd928b73546ad2c7919d56ec2376a2a095648a8c6a96edb8a8d747d7b58d3f31e0ab9)))))
(br 106
(br 91
(br 105 (k 6 14 0x11d515251755663a92a0a8a91747d2f94ae412a3fa1459c7c935c8b2388b494a8aae4fa4564a294b34555b091729c94aa29528aa13192528ca2e939661672753dff01) (br 111 (k 8 16 0x12e93246ada8e5b14c50a4682aac8322a454a79491f4be324a51f84a0221258ca4c11726ba2a84c6494907011d880b04ab876972951509d9c9e962828ada5c80a12a524ec124f15b3edc939fe4051951ece97e8c8a94a4be3c8a9575bd4753e7247d1548e128091f9484761280a54b109d4cb391d4a5252532d51539253536094f49da354e2a9193c9db06558ab1a33b5293b20cab6096749d3d8aa462c4c14750d4949da9301a6a532b2b624f014a54a424da8c92991a2a77) (k 8 16 0x9d9fd4f14d95a123bc7c52602ff1098f945979017f8495398f9ff0921ac14048fb1f194b93b4554553d3747cff4249aa3e84a0247d098ca5cff5714d3063e979fe53cc2982a6c7d073fd2f4b037cbcff47f263fd1fbd929426964bcdb22a86a72305238083065e8fd9e52ade4c2cc934a90943880a534f47e7a6ddec5589e9ac532ac763ba2e6dd8cfe23c214feaba5a49a3f7b22e6dd8d4b1b850d3cdb1dd2f47cff1663ba2e2cc7745e7a252b345e5e6d9fc861567f17f9da8ea783f8db851ed07b9a464320240515426ae9590125f29426ce1fcff9be4c60a2a83d8d4b27880a56ff1bd1f123949156891548e12809fcb6115958fd1fd666dc24514b58ea1ac115b48e9e4ec8f7f8a1b7c04535614e493a7a760ecb38fca52f27)))
(br 97 (k 8 16 0x2e64a96a46ff29d1747c80d3c53c8f4bdae43a3e26c9712ac1a5e9ea3dfe0c180cbd5723d4f271017f8a721c97077ab8cebf94eff0974a90e9ea3d4f93dec6b91e49d2e8fa2f6f2fe29d174789747c4b906ff12e2fa9eaf630a7b5d2e25a8ea5dfe8fd2c5ca121727f4a48c9b294972978ba3e3353d4d5274ad2f4b50d7fcfc4f6327ea124d5293f515424166a735d199791ea1dcd262e5434fd354bd2b30515257191358c9fa84a16ae0970fc4a54e5b24c8f35d8229cd751553192b4d1968b32aca5232465294a92529519405b6970549575719d6b4ba1cff6c84a52a9e99a9721e3f0f) (br 89 (k 7 15 0x4251d0934b57266a3a948938486696a5cc04a9172a4b05290ef0993a9c08724eae51ae4c116584b361e4da5c5188747c7c929278e88ad5ca34fd8226a2bb39a2a9234ccd2d61a4e5499ec9c93a1ea4cac1deae49c939dc944b97b9fc8e02404b115a48e0254b344050a49ae4b58483f8b597c9d0f68bfc43905455725288726ca54ec8f4763224eaba328723da307) (br 96 (k 8 19 0xce3fc9c52d6a58942df24a9193753c3f51d631bd2752e722653b8c90f94a5c4a53f455be4fcff4b8cd14b0d2e5151731d12a3794a40c644aa5e588b91fca65a475292e51540443d9a9792b1942894a7697974b10449524c906df43e32cd06fce5194fd2943cb695499150df43d9b195252f3f48699a8cc044999a4f50a9c20c93a8e3392eb39e44d9726b1422853b8c92580b3466ac5be9b821b26df4fc8f97896aca4994319345013661e284589b29723e2e27f1983aad1f0ff4b91e49c80a1e8ca52976bb6c284d94eca2a76a7d5c404bf0f4ba5e4544fd2e4951f3924a87c05fe2853b13f9cbfc7fc3d4ea3) (br 102 (k 7 16 0x1ff3b47c6fa2e28dfe53c052d12d584938aaaa25a8fd464a828539ae35e2f154154212b2d47c2154e4d9c424d4e5598483af63097b8a92ddeb4e9ca46a18c8878c2930a728dff3b47e124892b4150921e97c652309749a472580ae492a0a49c49c8d1d0ada9b0f3feaf2516f57d474de4a8ea4f3b47e128692f4ad4d48c56eaea695b5352f9da472580ac48d) (br 92 (k 8 18 0x8747c9b43c409b2b3942808a5454d94052b43a8cab09dce54555e9e9f8d9405fe939053fe3e2331f4b61e91919839174d82c5b24a51996c3d0755a5c689624bc68a54b196a764050a465421fe4ac4f09cbe0be2795c6f471fd6707b4551627a5687518854ed2d2328aa5251d9747e564071e47ef62567b1bc87b392d2844ea34b845a1c9725a42942ab41d3628e1fa1c95acea4a5a4e63e4a5194050a50a5da6df20238893a2f3928ea5a6e9fa4e82c252925e2ea3b1923a8aa528c9367637c7f4fd374bd0721442c0442c66ae23a82a4a94ac491a483dc9d0f41d2637d2f1bea1a5ea4aab291b697c665a1b697a3b19455053f50150a9c21c5d2c5be3f91593a1e29693ce443a9682c65094a52e12d87a5d2613c4b5014596a4890a50b7c6fa5c9692650c3d56d7) (k 7 12 0x275be45aac14b1d6fa2ea33fc8ea4e23a11a8e1e47452a5aab6f82c64b0925692c05fe838ff41db607d4994a48a3d1741c8e94a8cb7da63fc9b13b45d62a51494b53b58ca4a946487c254e23c7f3fc52a0edf2321dca1808879fe7784a5c80a12a70d14665a9d92f57d0f3baadaeb5)))))))
(br 88
(br 132
(br 91 (k 8 16 0x1b71f35d271a24e98e9c93edf28c31cdb30e3e9a8d79082524e4e94a4a6d1466d93e1c4b9494da5f26e939a6b39be619b66391f49c24a518fb1c8f91e57b0cdba6a5c8ea52928ff51c5098b1f13edf30cdb23ec74b84fa5d912d4f769083579462822a67a9cc7d354ac1c55f2949da60f727475290a23dc7c1bd5e4fb4ca3639b63fc93aaa688e280abd86a50c51be3e7fa4e1ec9729c7721c6f699b630a54c7cff51843af71f23c4763acc2fecfb5cc3aba9e30cdb8f9577f91f36d2ea386da9eaf9382cef71f285271bcaf27d8e1c4b92b4c51ec2da4c4f9263d8f254a52d131dbf23) (br 111 (k 8 19 0x2bca11275053b4f6429c89394aad554b99a935878a3a5d592d2895364a504a54d6564f63a2844957250abe4628e3ecd0e25095a2f8f64e52b4494a14e80a14a112f1f2bd72d323c8ea1e8fa5691843abc8f11f3ba8cabbb84ad0ea326c9fb393510f234aeae48e8e2aeaa9561eb4a32942af26cd39387b4ac24d5e4fc8daed11aea392923a94b5caf28c8ea4a94a3f6923eb6a83af23a92e848fa5793615394b9254e48943d2949eb64853d4e5354a52b51d2727e7e2a75753d472be9490eaf27e46c5065145054a9a23898a1b5124fd294ac9fadf232af433b92124687a8677b983b9ec6325c8728c9f13e4b9a67626b2b27d2126aa093ea4a56a1c8d425252510e28c97c787f850a551d23439163b1421f8c6358634783f4be6c9ddbe3ec7) (br 126 (k 7 10 0x4394e40442b44b9316ae344d947abc6c8a357a762be4e0d94786b57c9eae284d94ec50a776f27e8e49cd955d3b9fb1c5366aa0971928ab506562d65191eaf366523463b0f0d34f8b8d5ca3578d13649f47955534a518ab6a4b854f44fe4652a8e3b2d625eae47e6c9ddbd8f1f) (k 8 18 0x13f4dc3461ea7c85293fc5b55d6ca7649d234a5734ecb79264bc7e9a3fc8798e9fa468fd36aead13e499fe8f93b47caf2d6fe23e57ae6c7b5a8648d2b47eae23ec755d5a27e4fa768f95ac72d4f623f574284e91f29c4756b1cdb18ed7112b53451e2771d4a46158e438c74792e5792654c7cff51ce4428a62eafa4696a20cc52e48793e9ca144c94d4e5590ca6297299ab90f31d4da19747f93e63a3e534b88ea52992ae42ddc47c29b4afa5ad34e231c5d18e5c98b1d0da46b34619a65594e4fa151249d0f1a687a7ca731d661566dbfc2146f3652e4d9a6d727ca71b2c73d90f08987abcc292654c7c4b96669bfd4655c9f4eca6966d947d5a43c8fabc87a3e57b1c63b6c63a4e57a3ed91b257d0f29ad96395ed74787fadea695e8f9175723e579b256b1e4725))))
(br 108
(br 130 (k 5 12 0x28c9923cfd68abcc72449b20e9ca5e3d90a7eae4c312383a5ed7) (br 126 (k 6 11 0x4ae7294896b1d2f41cafacae4c1094ae4a563a5e18f254bd1f83cec579722b2af2cd0f6885992e91a1c94a9483b066daaeaf63c9c4b88f43895434d110eb96390d3455ec3) (k 8 19 0xab265710d1305ae4d949344a1579591a4d1375862826eab48522e57a8d734d14227e91a9aad5c9bb351724d9174bdae6190734c4b9594d51e43b1c60abe4e29a4c8daac88f6eb0cc127cd326caf0ad2746d6398660b5c569bab987856e6b6d172ad57423d5a57d6673250ff83943518b6b5d3b3fd5a6084393727071554d393abc9d96d15b59639a65ab5c4f8639757d5355a3895955546b92da29265268da2e9ba5c8e2c392cb41af4d568dd4b65e586723758230c5761ed74ee4b290374e321a6af2b8a5a0b34d17da6a5a715e4c8dc6725f6a20c783b0a5986d0b583395855d5543048d96a2e93a7351524579216b9362bd874db692d5e551272a1a2e37653815b48215e51b44b309727dae9f95ec724a97b0eb24a42b64e49daec734cb325a97b0d230d)))
(br 144
(br 143
(k 8 14 0x304db292d116e629beb788b8b84bc1cb737d17699b6b908bd5cb34acaf5b897224c16392587b0c6092e5bc6890e9345d7245cc14d8b74fd873b16e1a56d5790e4a52234cc336cd11fa9eb05262c2b3d34fd37416e5120493a69a4a6a82b8e04536936dc28b763d7d5dd714eedf27091b8a769aa525c5354a58a5c9b6619a260bfc9c9325ac6ea5b352737d24aab9bf41414d231d0737c4e10f0731c34b7c7a1124c93f4952d5c8b99cd373a10ebba2e6dd370e37e5e37d82cd)
(br 157
(k 8 19 0x157699a2134374bcab956b798cd166982314c14da3adf27c6094d27d5b3065eaf13e29b675dd571bab7305bf4f14eab827cc14b937675dc5dcc14bd5ca76fcfc19a5a982a726cab6f8df5bade4b89763cab9bf2b4fd5f2711260827eb6a4ae4912bcc39f8af4fc5bb7e4ec709cd6d4d304896f8872bcc7bf9592dede25d4b2ae5696ed3a794d5bc9756e4e37c5b52d2734e5ed709734cdd4fb1e97a9e9fc5c49cafad9272a7574b85b95ad325ca3598a0b34b54d4d1314df4b67e29cb735d82ff)
(br 150
(k 8 16 0x1172dc4bd0f2dcdf69892c1c91d258e25e9fd3535629b645d0f2dd2f6184be0e9192eb957d6460a2e52d1783891b7c5c595c793f3790e91c1d0f15e6fcbd17acb348b9072d260a0f2f54d234ad17acb5cb8b0655a2e52d2334c4b9a6b7d5c6fcbd176b88392e60b5d5eb19174bd86143591be37d5a92ae59b6d087ca86fcfd2327eb9cbd56c18b0aceaad2d3f4f6e25866a4fd2394bfc224b5b7b0e2c2b6d6549a58c187852687076faa637d495ee4620e94d2dfe95a2f1d)
(br 164
(k 8 19 0x374469ba1adb42e8eab6cf450edac0c3497a1e48c976b90f494b74bd865bc6da464796e9716e91b0e4f4d27ab68d1063c9e46379b64d0c7349225d58c509a2d70b7a0b4ac3a69ba35c6b9ff4186e242de4d9955870a5cd364e09793d34c32e6da305957fdf430c93b726514493986b51aeb9a84b98f461a369a1865cd36fa25ea1d364a1425a8c346d36da2e55530dba1872f4fd4386d6449cb925e5bb0c93ac6d7a69ba25ec150e1a122df3067b291a66e9be4d84aeda489b49d435ae61c145060e9c9075bd4d4e64e2c2a6a73276f8a6c9d614e69e2df394f529a99274e64653656584a35056b5361e2836f63d9f48d7743e871d)
(br 171
(br 87 (k 7 13 0x154c49a4cd24448ee434941a7866b44c540646344995a8b36910d4f682bea0b790c1a6892304c7202c334880d34ff504aa0fd2f3fc872759a82ce466a1a7e925a6a0a24b4d414aa48a242664ab6aeabe94f7e9774ad2f48d3f8690d25725a6d6437c9928d07668a15054d368a0a4aacd346d2e9054e9fab9) (br 59 (k 6 12 0x6f98e1189693ac6cd1596f91eb1a1e8726c256cd4f5beb7a1e97b5caa8c5565019aa829ea4aff27e7fa5ec3) (br 80 (k 5 10 0x49c28d0f4392f4f1be5398ecd26c1e5be9798e87b5c8f15b41d019aa7aff) (br 52 (k 5 8 0xaa9a29ea033519a6ba1e609874d1ae61c1487a0e21dfe6f8df21dae37ca35b91e93) (k 8 19 0x4b86e43956ff4fd0f23c1e5ae4d843a0a53a249966a4edf13c25dbe53a2c669fea321a2aab92253956451187692369a14479c484e69ab9226fa35cc99863a8f2b911acd9a8c382a146b94e5b98e230872adfe9fa1e4783cb5d27132cd6f89e3fd465a49cab228ad246d358914d5c9137d0c35c99b351466fc150a3113f4b89721c8f878d721c9b49ccd6f89e29d163fd464e48d5a4d291ab4d65895f49390e64d2b1d5726191b4d18705428fc436b2c4855ae4c32369a30e0a10e61bfca737c87a5e64dbed723d264d1125c88d5a6b256543be8d79a8c3828a72dcdf2cec78c6959b6d710eff23d265b)))))
(br 87 (br 185 (k 6 14 0x153a1b5c871bf2303aaf2aa91f39a5a4a24b4b9a823da28698b6d156b929e87070893050727e96c39a6334c3b7cbc97aa69ea46ff094b14cd282d145907bd8a5c1c9748cee5bd8f2725f0f) (br 206 (k 6 13 0x135b8d65832ac92a569ea6a8ea64b925e95a6b0521e97ca4a6a0a8e90547672bc8509a6b225e9fa3aa79874d11e872ad12345554f501495323165216dad1faa15e5294157381) (br 213 (k 6 12 0x2869eb043ba865398f3f27e97a8707286a7c8c8e8b94a46911e8930c86e2505a68a731e7e37cdb334c735e462e4891254f6e2415ae4c94355eb48ea0b7923e0f81) (br 220 (k 5 9 0x21a82cfc9fcbc92d2c8ed0c8ea533d09793a8687a5e31c979f9279188141482de468a3e0f81) (k 8 18 0x62ca15c6b2750fd47466cd4ea8924ab932a48972b4971c4892b34b99a846db50d3f6b23f63a9909fded6f838bda5f3f58e4e6baac9794f9fc147ea8697ca42e5291a50261a0a29d2731e7e37cff43d272dc61a3d2e15b93b44db334d731e461a292ce443a0ab9264ad95643a0b7908141572bc852ac8ab2c8d2271a22dd8e8f838509866d0a1a6aaa2866acd061a734daa8da5d19b7d18a66a3443a524899b0d172fd2571d44e044be1a80972929014966a448c29839521a92dc583ac9595453594a7a24b4d4356d475354f440652558894cad44e5292e69bcd24ab6a529e8a4ada7a4e6db7d252ac94412ec49334db6a1a8eaf210b0d5e6b29a8a7ce5799ea84438a2928d129d254c94d49572ac8b994d045e525ac93294a344be9e95c1703c7))))) (br 80 (k 8 19 0x2b49d5b55914d43485ac8699c86ea034d435124d53d4cb34559ae5ba6c31d0e6557d565af2721f1d13d4066a8694b54d234ae3aff2da2693a6e88396e49a5c6f96e839ba81a6a0a7eae42b49d4f5596b9365357d274dd3f5055c8d343e3a24edf43c55cbd9a4bdff732725654d9792f83ace43e863fe1a9e90d4742e6da689ba35e0286d3486a3abcd64629a26ea0283cd4d6a3a9caf33dc0f1c9389bac9614f5056b89f43e3a246b9a571d7f8268c69fa034d3f51d5cee46394f66936565fe15b4d565ae43e3a29a6ea059f3f5724760a19adf24e97b4d0f246c7b9eac9c8ad4c912ac8b594f9fd3483c34becf59a4da3a23b817f93520b2f4e4633f4a6a0aadcfd739d13d5651d6b9074bdfe27ab9c1cad20a44b7d2f6684ccd51d3f5738f) (k 5 10 0x93a5c8ba2c3fd821aeb726c9f629a266b7c7f8d797a2e2cf0725e4ed314d97a870f))))))))
(br 128
(br 150 (k 7 13 0x10f2bcb70a1c3caf15edfb1b346fa5e51d0fb1b5c599ba91a7e3f556247796058922491ae4ab882b0d26e2654ada5f835c4ab9a8df27f2f4e4fd94c9c2be5e4f8d10af69ae49395ecd305be182af5b8b7305af3b1ae2e4b735e76335566186f8f26095acd5b491ae6e20d248b04db2e4d734e5235e6aff) (k 8 16 0x294893745d55953d3794a7ac114148b3e9a8d13056b2f15e9da832512f49d23509374bd230da60c9cc72c79d5792b4bd1749e76a4ce49a8a6a7a9ab7e56182af22cdf9788f8b8ff9189795f3d5d50d37286d2423582bbc94a4a729793b6bcd45666a8690d304dfa4dc4baac29c95a59a466ed064f5725297a9235c6eb7c9ea5eabab2c113baca832593d2c27b276f92745da25c9b61be7fcad2349d9a2529ab7d371bf272ae4fc5da6335175252949d8f3f15a2e54d3365e8b8df2b64e4bd4f45d27a08a32bcad948a4aae49c6d3355e42cf582334b51866997234e4e6ba4caba144b93d3354d60abe4b0f14f30c225a25c93f639832757823cb757a1e6f98e6ec9cee49d0a2bd0f2ccc736cc134c49d5ea3a1e63b0cb9ab94230c92b4e76fd))
(br 104 (br 126 (k 7 14 0x23a996244b49d8eae447d23578411cc9b9396d6193b4ad2312d51e9b275c8aa49d634ee6a26b0749d3724e9b9378fe4483912a6ab74b8ece4a7da42573517d4d4b752d4783ab71d9cd8425ab926cc3918b6cb479554b593a1e17d1e4b5b9a5b398ed644b4a6a7eaf938af9d9361379cab2af21e9b8e8c743d8741) (k 8 18 0x41cddaccb416b59938839669fd665a95959bece40935a9429dc9e734d0ad96a4697d042d672a6a5e51ca457863ae4a3a974956541838a4a830751e86375232968fa469da82acc1caca83476f88391eaf20edf20e3ba6eb7a2e5b91e2770747d5e41d472dd4d6fa8c41d5b294b351b4ca3a3e47caf30d3216691c7d475b91e4ee2e6f8812926b83b1c0e25babcd331e0e20d5b519be91ad672123578f25aadcbd9395a8895dd2363b7c1e692a89722658e31ef629f395256b0793896b7cb387c74a0a1a9ea92948b95a5512a416abdd35618e987494a65b05)) (br 148 (k 8 15 0x22ec53748face6ba2f4d12d47e9abac9c2953d2e4dd5357593b7c9bd0c5191f5355b2ccc1628df28d51166c5b0862c7e7b390a36292a9e9ba182305baa6d253d4b5bf0f25e6ba2e638c745e7e15e9131c23c9916f9f635222656b2f2934d9385a94663b3aaf18e51cb45198f3b9cc3427aa6a832d5ccb9a4c57e9a9fa971f93857a86b912f43e5ac324e97a8773ac89eb56ceb1495434b95cc30d355cc7e9e2e51f4dcad95eb8b1cc3304174932dd59b092dceb144fd3747da660986dd2c631e4ea5cf45b98f0d9d8c307b9ba869592dbcb1487a4e6f9860532aed2ada5d4d18eb33058a25ac5304db44d863afd08923cc125d735786ed8d5152d5b297534be9233649c763e1fe91c7d739ca765cd2f30d6347c6fac69ccedfb2515e5ca3a61937474df639af05) (br 96 (k 8 17 0x153250c72d6af62849a3ead5753d05b1b4f24ec5395f5728e82cd18545e3eb98b59dc764b39054abd1f92c3c0cb71ca8cdd695930cea5b581566fa03a9647916d643c9523fed2ac9a4d6b2a3295a46b3424eb2578d2b4a4682654a922559181cab5b41236a2a69395463b2d4fc5787f95f2d4beda05abe8ba6911241c08a32bd9a49c51cbd17a69254fd2b48c66857b1e7254cb682156a1a76b9ce63b0d24e57a9e436768ebf4a682be1ec557487a563a55dba1325291228d8a50c935a8caabb616d4715b53d314f213252a54a31d9c8939ae7f8dd2ad83acd04a6a72535394a9562d54b449bb1d96a7e4b54f4ed1d17d1742d1e702b68b58ea7ea6ce61b49) (br 130 (k 5 7 0x35d37277171ae61cbd2d1ae6195f2bd8e7ec7523) (br 126 (k 6 11 0xa31462eabc57a7caba5e9395eb729aa3a6a47d478ea7647d3f55e962beb2c725a508f22965b4746947ca163b7c535354fd3b8fa5e5353b95b4c53a5ec3) (k 8 19 0x16d0af4ed04b6dc5ad13a31ad2aae745d56436395b488fd54799aae22bd1fa0b3483a46ad14b48d2757d635454f536de31f3649883b1cd38ba6a2d652cf2971acb58f26dd1cc3191a38d661a969220f9757850eeac1a96c717560d4b639ae619b463aa65b22e668f252d4aa39d8c31a6369be57da45bb9c743688f93eb7214af6388fa4ec712752d8e6d6f8addac629e469a826da954634cc336c518aa5690acd52c5c51783ab69197db4d664a9fa5f2d))))))))))
(br 109
(br 91
(k 8 16 0x47ca94bc8aa464bd875ed572af1f4dc6b19d8213258e52c14d81748d60a124e9bc871dc8f61abc978294b7575bdae23e35d2bb7ac6a7c2484ca45c96a50c8449682908af47e52c1939fc25ac14264e53d094deae4793e1ac9b23cc3578a155d2d27d8a9717253d1d58c338fe97abd8284a8c57883b1e7f1429f23a90c7caf5c87f23c26e4eaf1178ec7c8fc85822bd2745c93c7e5245caf47e3245e021436f172af13e93d1cabade9394d9cc7e12c7)
(br 96 (br 142 (k 6 11 0x87a8e9ba4e28e0e43d278ba5c8fa2e87a3c939865c8c35ab5c4b5465296a28cc3294b58f90a28243e32a550b1c525391a4b92889ba04c31a47e14a47ce4ea14b3735cc726f1f0cf2794a32af) (br 148 (k 7 15 0x1877f8a49b2ff53e6e93a5d1747c3fcb953e6e2928699d2f93abc87a468ba3c9688f25d864dd5e8f91fa286c92e8f9ec5393b1c1944716c972324c94457174b1a4e2e9bc5c93269119409d4a55792731caf9689712eaf29eadc9d26d7) (br 82 (k 7 14 0x205191b29ca6446707592028aa327514556632869fa4dd2380d7c8ca5a86a2b171196855945c5196a2a7ea1b95139404ffc1901af9394c9194b539404fdace2440a32456be465394b5153f6b28bdf4879193f50daf90d454b94c92d4362f4127256ac29e972272a7c8d2d8092d7e9015261b4d) (k 8 17 0x8990d25791213f5154345157921435157f986d92da4559a7e9ba4e67a4e44ba2e639ae47c8490a926cc942bcb347ad70d1b2fd4569a08fa6c85391bb15434fd12f90a4a91c0519ca921405394547e91f0d46712484a1365494553d4e42bca1909b28fd36e219aa6a7b2119b39242a2bf51543519b2a646ca2e5787eb669a1373791a4babc5796c4f6429c87d515fa86a8492a7a9ca331f22a7eb65321ae63d5d735248aa327eabc8cc7cd90dd285528c9b28d289170fd57a3e6ca64ba5c55f21b1718a6e9425ca64d23fc4d916d71866ba5cc747cd90b94e4fda6893a9a46c94fdaf87d254b94ca1a8cabd0341)))) (br 102 (k 7 19 0x2b45694e6313402dd36aa2cb55ac9061e8c550c853218e6bce5432429ba468aa5a8fc1e0a15520c3d909ba99928a34963a15590a2a99476a2b908329d324852d4550547573412a451a3e878d79792d47e0e92c642969a3a815eadab5459cb1cd78291a97a4b0111515f273fd1f13f51cc78fa8e7212757a64546aeb9cd51d47e4b09) (br 98 (k 6 12 0x49492a3a569257fa6e2b47b93a2e9716a599528e8d95ca33070fd4be1e28cad43d3f8f8b94760e9f1295497256b5c4949aa3b075c8d94a55ac7) (br 97 (k 7 16 0xa9097225233766a48519b88dda0a524950114aacdb53d4367224a2d91aaf1299292a86ad4dd29ca510a49ae69a4fcafa1a640d94650d4492aaf0d929519579dc9f45ca735d332f1ba52857a96024a525405524952f14b2731db2fd12a4b84aa530f47d664f8364a72bcd77ea5c8d4bd4a6ea3c63a1e54897abc9f3fc52a9d1731e02ad) (k 8 18 0x295571fe0e93a1d0f08fa8cada5ade3f88cc1d479fa1e9f2bc50939039a95392167e4e52d48485aba6e8ebf45287e42c9c93c955e42527275591459fa3a8ba8e474792848f91c2b1c672a3102a091f4ca3b251053d9325292d53499376b2bb9214b525b1a4e1fc9f47e3b075c90d0af95a5a92c046ca2e8fca52125aab9b28f90f5155e29505b6aee364afb1ae421c9b2bca56ca42949214b50d50c9d5ac715a84829aaf1a4a1368fa2bca524d3a991052655ead0969434b4f927075cb5c4595a4f94a3d94e24a4155ab94a51927a4e89e9baa17e91f92c258e6cad44fa4e57a1eb3))))))
(br 97
(br 135
(br 126 (k 7 17 0x172c727c51d6393a9e9fa864d46c90b294751fa593524a8ea5b59cf91d4ad293652d47f2247f06364a4a7f294ad1d47eea2151d4b52b47ece7925aaca4a12e6b94f6b12e93afe532028f948c13463a950a63393524d662aeb93169a2b4b929dba8706ec9d254b60248a822953f548a0c9d2d4951f6093f23dbb69c67949a33d15e5650e24caf2156d53894dcd8363d67939af2f) (k 8 17 0x294295b248a74d14642366a94a3a0b59aa52d947c9468972126b3534dd80a523348935e3219a2e35769d6b23d29bba5c3656a6285cc84874b99b4d1262e8853c92ab31b294c542cdb2dd92a654f2524ca8252894cb44494a26566af8095268935125abae68fd354384ab496a92bc9b229a66a7b21454a49b32512f66a7b194c9270ad46c8450d498acb48fc645f50211cea254cdbd92d24caf47d1b25a0868d24a6a5b0125e8fc654a15a7913d214b490cf449d4b4f6428ad349ea2e9ba3f2515242a9693cbe524b4a4a5a9b95e8fe4c4995e96a3e8f1414dd2db099b7f2c266a5a90dac96a7a4995f4315e8fc963ac1))
(br 99
(br 96 (br 144 (k 5 12 0x2bcd946d044a8f235d17ac895a6a644e496d657749d3b5167e8b9ae2dc818fca51d) (br 158 (k 6 10 0x2152d23a3a87923d4b1f0b65a8deaf14a4ca3a411a4578d24f10a3795e8fa7e5d0b723e3e9f89123d5e6b) (k 8 19 0x1bc478deb72bc47e5236469a09015292d4ed1f8e8a50b71dcf8d91a7222529ca3b2745d3747f06495014648fc76ea57d3f47ece791575ad4e2151e4d83f5ace64a49e474d626e9dc749f9ae93a3f2915e9da94578a747a66962dd6b3f54355c6c90a57d67ae26e6ba77395acfd495431b249d375790b59e48d921452e6eababc93a771fdd9254a5194054325a42a3a4fd5f59d6893a3f290fdaca948f95f1dcf85b36493a6eaf2331fc88aba029ca1a95c9c2be973745d1fc189188f93aae4066eaf24a8cc7c529324d97259b6485ba893a6e7f57d3f47ece95))) (br 126 (k 7 12 0x8fab4a510535d2716a9196699476424fc9f47e520b71f84ae44d93e1b55a47d2327d6e4fd1f578af23b1f59b444a8689af055c92757941584b952b6458d7f2436f28252a535f1bc52abe4e0ee9689a6ca3d5f27e8f01) (k 8 14 0x3367247cd721b3f51ed647cd9298af339355c457d64b68a5484d1669059ece6ae25521414873349ea4266c969a1fd6f25ca49b33f27cafa1a642bd6a5382bd1f84a02b51669aa5240b64a792a3c8aa5a4151f94a1a4e4b950e429293f27c50e4695a5290a4a10f573763590e8f93abc2bf4db7a4b1f8492d2732751d1780ab45294747d5a24a4bc7dba47d178c893a8e8f47c2dabc3f91e4f84c96d575792d415214263f4d28f6b29a4894b612468a966568af1bd4b3928f436885bd7faba5a57a4b2707747a5a4f8b74745e0222b5959d0545c25ec69290a9c92193a971f0fe2790a1d896298d64ddbc4964eb7a8e6f28e8fa7d72b7)))
(br 87 (br 127 (k 7 11 0xcd294c50b52353248ab462adc4c89f2cd5a4f52f52d4a66c0456a0249652a909fa5e5b195322655a0eebd96c655bb444842ecbc9ca5532d911ea1aae9f8b5cfd57908a54759a2cd2b4fe5e24ec3aee4ba6f3f40696c1) (k 8 18 0x4acbddbc689834b1414d4a5ab94f5bd375b8c133444a1efe29abe94a9ad5c6708760d2a66dfc9e8d625d159090eb7958b75fd5f2deafcaf461ad213371e1828ea6a91e3c9e1fa25d1592a3cabade344b536a2a2545d52d4ac7adc673b83652a5de4243a3c478ac438de194cd2d6feb799d672712160a7264dfa4e54b336ff3f1935981dc8721927ab5ae5614e9b90e2976ebfacda3166a7e3c6093c9fa58809b2689dd8724260adc96cdede14a26ba391a9ac79dc948874c9213051a52ace4e48448a648f13b218b6c9ab757094a949960860c6552a712253a824353d94a43279fcbc4fe6e3f4ad494c1ab827a565724a7721c97479574de5e27d4d48c97304242c1b1cad6f1f)) (br 147 (br 75 (k 7 12 0x4fd82a6a3f93059bfd82a7a3f570951e5828f04c90b575252d7f8de2152d3651e8fc94a794e43a3efd10a404a94a50913e7aa58a9404c12152a24c4ca0249d3c95c7cff1825aa3e422e49940495c7d0eb7) (br 57 (k 5 11 0xdc3c8d64713c6f15c671dc378fe47b5c872fe126c12a43b966a5c065e2651ea7) (k 8 19 0x4bcff4fc3fc9d2b4b345d1e5b8a953a7a6690f7b13f18c775390e1bd6e6bd2c598a6167835ba2e6b94e55d930f235a3c1265294d66122b52a4abe3ceeb72b6a7c5c3c8ad9082318d2ad710a3ba9ef623eb735c2a56e771ff5b2b7170b3c7c570fc775b89d3fb19fc338ae3787f2adae12d47c2795a2e599fd6e1216097285538acbd8b7a594b5ee5223e3a18d172cd3f48c47aaebfa2e538b3dfd9f5bd6f7b047adc4eada2e3ba7f633f8dc1b28f167574bcfe3b812b2d12a8547d3b3facc3f9dc3b5b87f8b89b2adae431824789b24c7704358d355493a499fd6e454c16b8a90a9428ee7f5393c978ce2a46f0b93765ecf87767e46c7a2a7f53d6e8f852a46449fdae14e9907f2d448c04a93b86b29c7627addfe5b))) (k 8 15 0x10929cb751c219fa24d6e9bd3c242b990e2f1f0b363c86ff060c5c778f9fe5b048952b31192a56e9f8f842a8e9f23dae538c7b05ff4b0b3ab8c19bace6dc9f3fc535ff578fa2f932aea196e29cb77ee1ca593ea78cd4844f96f4b7f86091f4f4962f7b0c14962e485015ba8e9b8b78f899295fe13ed709f8fa8e27adc5bbfe976f16e7f94f16e6091792c7cffabd8c2e5374b8b95389ed5d491cdfe3fca756825e2a90833c85374b6aeff15751dfe8f22e9ba9d827e855e76a723c53bfe5e16761d4769d7f7e95a47a7e3f3f)))))
(br 91
(br 99
(br 132 (k 7 15 0x48c95a46a123a9ca5692cec7709acad2548dbe47d5c9d9421baa6a2a9b1edbe4843fa86de1dca147c9c9d8939fd3b416de4fcdc689460a1529726b0ce9b28e9a16f68d34792e4f617256d352e5ed574949ece54d5992725d25087509726b1ec9dacc28856ae8cea36e8abade971214f6ca23af6dfb4882a6e471f1395bc4e63e8cd5ca3528d35be2a5bd21918a54549b48e4eaf) (br 147 (k 7 15 0x7ed64285021beb98e92246859ae533211be8f95f2915e4a515529720956e94a8ab7c6ee3d6f16aaf47d362048524435a3c579227715e9cb3e876983fdfd1f5bd66d10af5652d45cbe2b8af294a123452a529714a8f11a5291f23caf94a6cd6298531fc6f23c9b5992914a69214f6c114aa38a14b6fe28e60a6c6b6f921b795f01) (k 8 17 0x529be28d4b566728f9fad14a5211664da42a123e6f87ec7d36c10a16fa3e871298aa429125a50a7641d373f84dcb4a3ceca14f88cced6351c24b3b1d6af3513699295296f9212433952e3eb920e4d41aeff255dd8f4dd6f9dac6aba3eaf18213ea124447e327eb04df4a501528c0929c9a722827da5c7c2860a4cdbc94b7d7248c1ec7d875dd572033757d14baab29e89da3e81545410a4cde9a8b88fa8f4b9db041e4b560a644ee964a90e47d465260a9ea86722a2316932d16f5757b2bb499ba2e6fc5423ca4c7cdf4dd47a58afac91f45e7b396888a93d6094aaf15ea0a7c37696ba9731f2728fb457759c60b7d179482fea4ae34b4f63f39494df1bf6750c9c92e8288fce6770713d9cc5c8bcb6325c54d15f4b56d5348d1737e431d)))
(br 105
(br 82 (k 7 18 0x4752f3f442c144f5554154d4749dd14a6a77418f91f9c89dc766e9a939504b3ab29eb7caba733795a2a10e2e92b57244b593c24374b32555225a8fa5f6125f415cca4ab9398b8b345e0e4e65f192328e89e9465ac75199c905ab9194e6963fd1741cdf8a8958a38fb7c4f63f3923e8ca6b5751c4a69aabcdc94a2a9aa3aa58d643bfe12245572d64ed1) (br 92 (k 8 14 0x80a436b13a2e89a6e9e4d10ea375159d8fd54da35ed0e958dd8b856c84d1465013f6b22ab21345093f501a6a04389ba568f2548fd374ad1b5023f4dd2b4721b4fd374792a4ad244a20da3dd34bdaa75b1265694e54b74b32e8b3126dd3aca4358ba9792a4849521ea625cdd45656454dd8b88759a646892210491518f2439395254124e59b4519ac86f89f535ec3589e3b2ce9649d2b45e431d09ca152d8ba0e2cc859787ea5edd5347b41cb38f9074bd5f05) (k 8 14 0xa68f659a2aad3748393210638c847956849d1f4c9faa6a3b096ea84ada9a599273fdba5ac051908f59829f6743a7b276ea0a22aff244af35e5241c7b2cd158c893a52dd495392ae92acd1584aa47faa6a3a6e8e856b5c8528c9121c52c8549d32949274a6126d13e5fa6896b5c90a724cc744e64286bfc31f213bace96a1b278393b4dc8741d2f3fc97a4327599214743ec2416b275360286a5eff6e882abca329a8e8d2a126e579fe93a644ca0aad2a62ad1)))
(br 107
(br 111 (k 7 13 0x20b214952954d4749c3697248932508ad286128086d274c52fd34c3a4e9593ea9884a1a4d64282d5d7751d27bdc8c4a5056884ec75295cc544751525505689720f32780a940de42918954844d8f65389d47b3b1e24692d5d4f51ea62529b0814d95e549ac9e23a949ee56c1) (k 8 19 0x29e6f48c5f16791cbc4263a9488394d266f63b63c1726b464da52a0e9f20e770c141cd64fa58b555d0912b60a468a8d183a56b22f695d5c8aaae95cdc4e5094a4ee278c15ef1e95c9d079e8b942483cd4919822593649a64a5af64ae4f1d4a6422af15202a548d3706b4f8eeb7af707828ab23280952264a941c6d53523359567710729696c9a469f119abb562dcae5eaf0b520eaeb7a6e838961dcb64987714d9589e3ba2e6b2567b33e19a4c4a4fd41d2acfb1ea7d9c4c93a16d261dd0633f1763d2b3dc841ad1713e9e1dd8f24d2b57cf64e7f21d47))
(br 104
(br 111
(k 8 19 0x7fa122348fa5e96dcc97a04ad51d053689b2e4af1023dd4c862e4a22577b54cbf4d16a2f94f424a989e3b91a5f499564ac130ed5327d7b41855dfe93a9f214bd05368f66dd5321c8c0874c95a5a92a55c0521474b926e4e26cb97e88fca51d84a5add23a94a02244a9b1eb3a569913b54d363e922cfa3449a7657c76420957f9737b13d2b9c88d96b042e491bfd274c8358aaaed3cff8e8a4a772128e5225484a3aa34093b53d2382c5449d5d5a557143394552d9e9154e48255d394b441aca962468ea0d2d10715404ab26d2a25b01978435099ca2b2b1dc9f5188fa469aa53094560aa5)
(br 81 (k 6 13 0x14f5dd5714a27290cbd474deae4dd1f2968fa96df3b2de4fa8e8fa9f6322e8fa6c9494f97a0e8fabc4ee2e95a8ea793753d7b4ad5e8f83b93e13abc83d3d4747e971d135536ae55e3ea3ac709) (br 63 (br 147 (br 89 (k 4 5 0x29a8d27297ca490a7a43c7443a5ea5) (br 73 (k 3 5 0x2f6c12f71541c5b) (br 65 (k 5 9 0x9c770de849ba42a549e84e4f5071da2e6b276578ef211e43ba2f2f) (br 45 (k 4 7 0x1014251d25edd14b4d45507) (k 7 19 0x45c4f2ce958dd29427b051541ec6e194d4e5171dd07bd9ac3c90ebd91509ca6a2a839dd1735b563309e3b95729a8a9ba27d8db72c7a31dc5f09d0770c8fadf9335a5e3b076328be5691e5794d45507304838eec7abcd64314d4e4fd41ec6c992c6096a53))))) (k 4 8 0x2dcada326f8f2ae83d4c9f5ec8f95763)) (k 8 14 0x2cc27127174ac1593ca08b5a697b60a7295bfc4992b7fdbc2857316d2242a5a6f1826ec7c548b34885f374c17fcbc1dd532192fc98ff4bd3747c9b0918394a9f63c839078f89b9bd4e9620e4750953d0649d2ef648c95cdc64e572f1ff1fab850e2a52982ff53c90a5a8fc1ec668d211742952a26a026b72c9b2ac41c9f8f15910ceea5a4229523438d79dcb60da5aa950720e91a02773586f16ca79ad210982fb05277b09960887529358acae4eaf))))
(br 110 (k 6 11 0x23a99147412e42157293a8240ca41d447d2e815ca1246c84a791e4a4996f94649c7f12754d36a3a3edf28e3a25293a2b4b4bc96936a3405fe505490814b926979472926572c1) (k 8 17 0x2529b2e43d936a512990a5e2e4a1358994a8954bd4a3b152495014aa4224cf3530f25492a469422bd1d133274194e2951d4a4f61e5214bd572b10d2368226ca72ae3a2ced1aa69b29e524f0f2474917e9211d42852d1e41b6aa5d1f64212e3e95f211e64a1bf218e8284da2ec851d1e491a0a04aba822d8fd939be995c8792428aae4484a35c8ba34941acc742f3413c892a6a343fd2e939be990695acafa08fd4863a3f5334922e408ea2e533396094b1a49b08d1a537272f6a9a56af04f4d92edf0f24a90a1c4d2254a237ceab915e559364b92f6f94b49c4fb7d728112634af6b18b6579be518939be815ca441be93c74fd5ca665225a4eae494abc8fa2e52d3d579bf1d8c895a64948ba5c93749d33151429a9722561d93e974cda414242d65216fa4e57c8c2652e5c95751ace12c5))))))
(br 85 (br 98 (k 7 14 0xa6a4a6728c48509ab894b04ad9f9094a5494b4773661e2b4fd55c484cd6095aff938c1494ad17243a4c43d82851dcd98ba5c93a32474c14e4a94652f070ad4be1e3652145cd15191683a7c0df5f53d2f0fc4f25e4e16a7e95a972251587b5c2432924250c75fa20eb9284a9428909212359a35d043f6429ec74a1a5f2960883a3546af) (br 96 (k 8 18 0x2b26c435ecbd8875722c33479c9b4eab9ab24b9322e5f2712d668d697cdc33a8c2e5fe528ad5188eae47d2b49b669ba970ad26d9a6cc5c505fe51a7f07093aee4b9232127f2f252a37fa2e838fa4da3a52a3ca094d26d328e8a15289099a4fe5f2714697cdc8ec1da23fc94c9c93cbca36cabc909fe265579788543c9724c4ba1e45a9483abe87c759aa725a1a4a526d265090a49d3b14a4ca6c26d269d90b1d2be7a23457cf49e474990fa4d8af8ecf4d61123266b175334d372c691a6e8434dd042e6922447d26d269da5a2772757ca4565233fe9249d2354d434995e96a771d9084b91a3a94f410a14f64286a32991364194f1d12d80a3aa566890a7aa0a1a8ca647f95e8d27eb394f2914780a72aca8294a965edf) (br 102 (k 8 17 0x692644a94292c244a8a550c64125074e94a2e8a1294955190756c2f902829dc839aca126c8ea32954dd32d125e92852c660ea91be51c04535be28e722ea5e2bc939292d35ca13d89ca04409421d50b214642147d40c24a8a469cc966a55450a6aa086b92eaf0f493aac844855e49b448aae23449b5566b1904bb7d5e4292651c2429eae57a7631c953225a4890adf2bc9943c68a8d258e82160eaf4bc4ba5e27f0757a8e0ab908b93a6e404ce87a2e22ca345d0f43a0e6b8b92b25c9aed14050982849dbe43a2e8792e53c0450c254a172689169320a90a126ba8532ad15ab3) (k 8 15 0xad25c7ea5f0f49c12ea556bfcaf10722dfe8ba1e5193e3fc839fe45a1e9f5c882c1c44bf4a313241d0f51ae55ed114d3f47ed5d725683491d40a525652f52ae65a19d0712f9390e28c8783ae55e5eca349942df09da5edf0936f916b528da2dd03fbfc8713c6727d0f6892eb329c5792d27d3955d3b23c91a0e4494aaf6fa1e3fc5690a4b87f270877ea4a97c3c7e93c4a94a4bd210fe5a5d5ab58e7620490a128ca644b53b90a331d2950a50b7c1162ba553224895428661bc9f24c8315cba278df3582b22e5e3f4aba656382abd72d7)))) (br 127 (k 8 16 0x5353f37428d5a50a122866f9af2936552c51233751d27f075ab44284a9364235b307629a2af29c28c9990a1237da209794a8d076c94e26450b7daeb9099569429798a6e97241da2b31294048e94284b4c51a0294a12d95c9a25781ad5f4b035abe9631e0c9b29c52d4e7914f67129539af2f28d8225ed1598b30af1ec9337e731d0389324492adf1bea1ab55e53946548a0ab56709085579ae5195215ead59c04475a22bca728d0d80b059aa5) (k 8 18 0xa1838902d33749b839610c5014fae4a707e902d31fa9727d72d737c16a9f23e0e6b9bed10d16bab468abc69869a7f074bda2b311f84a0207f216beb7a7e57d5c531721172dcec851dd327b057a66128f364205b280a8e7214147573192044f57945632a124427281214a15c95ed913b8aa324ee7ed1838b5474a74e529405be252848d2b913d84a82a111f4b45148ca15c95ed97eb1c4ad1748e0220e97946af27251a02c78c8df47e12cd)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, true), (100, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, true), (100, false), (133, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1.main
