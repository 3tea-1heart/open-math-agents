import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2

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
    ClosedState 115 238 (0x81010060000000000000000000000000000, 0x20008780000100000000000000000000000) ∧
    ClosedState 115 238 (0x80090060000000000000000000000000000, 0x21008780000100000000000000000000000) ∧
    ClosedState 115 238 (0x80010060800000000000000000000000000, 0x21088780000100000000000000000000000) ∧
    ClosedState 115 238 (0x80010060000000000000000000000000000, 0x21088780800100000000000000000000000) ∧
    ClosedState 115 238 (0x800010060800000000000000000000000000, 0xa0008780000000000000000000000000000) ∧
    ClosedState 115 238 (0xc00010060000000000000000000000000000, 0xa0008780800000000000000000000000000) ∧
    ClosedState 115 238 (0x800090060000000000000000000000000000, 0x4a0008780800000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 152
(br 130
(k 8 17 0x324bb35c26d9e6b9766398630e86ad29a56b6a4f7229b9bb392cac0a0653d3340e9a24d03a18c762cc319269aac69946a3cac58eda6e94aa7daeaeb71866484eb24cf2c4ad30cbb548ad40ca9b685719252a0cc8adb75a889baacad17eb135c9dacac32ee861427b16d0350c81a6cab2ed6e2caa155ebe5353b375a6df2caa28ada6e89a68b52a6da1065b4e22693a9bc7d5ad516e093a2b324090add1d4a128cab99d99a8a51ada7d549aa449790944d1d5550afd16c2c8aaac2cf440953512eab08da26b4aa88b38d2254a1f4a91756a2aeb7a673d14a5da437906fe356d53503510e254a255acb)
(br 158
(k 8 15 0x364e34329c52b2d5b1078f9b2b694ead8a91615d4e2a5659b96b58a56c4550b2458952325735286d29542294c92c8df41cca284d914264a94fa62b4c4ad3355d965094d5d5b24cd3fb29338f855b2d390a932b7c55adee623eb9adc81976cbcd8b2adaaeaeacb2aeb9adc50865b9b7d39c88639a6cb0cadf156c1adc4cd3f60d5765942535b2b2a3f5fc3b74285525b98a18a5d6b54d648c8a843caca5492250992cb315a6142489929b6245f95aa9266b70baa94a16596ed3315bb5528665a0e12f93276adb7c69c0eae5d4ad1a74d37d07b7ada41cbdb4aada86b6d84839997168681dd6ba15aa7d0d4d37e4f41)
(br 144
(k 5 7 0x14d2da56d549d1a66faaaa2b7465aaab696d556cb232ab37)
(br 88 (br 86 (k 5 9 0x286a8ab6b6c8ca70bf2aedac8ab653d5488a76366bb371555faeb4d) (br 78 (k 3 4 0xbf1929b97ea1) (br 166 (k 4 4 0x37c9ba9f67192a7aab75) (k 6 19 0x55433ac28cad3314a12acbf286a8a7323554a7c8923da8dfad93959e6f5d59451622c495f48d3738db4445034dc1c53937d7eb3b225ad9462aea46d56da6d)))) (br 95 (br 166 (k 6 11 0x1551298dac6546b75f2be571525a893e349d5e55156854d545d44a0ca0abeaa8dd14e65d7d55cf93b67ccbdde2c11add5495f50555569124dccb50eb432ebe648d92d5656ea82225474a6ab75) (br 178 (k 6 15 0x1caa4c5272b0ad4d5372c892228a82509b26a98b5d13e2dccb5ad0308511529020936f91e65a22a51f522369b2115a558d395a98add306629065b55daf941224a1538b737c46d2b5be0dba3773e9d) (k 8 18 0x40f235131462922dd2865eec2889116caae9c95b6d4449425455acb0fe639226cb77065055157d552f2629b294b746ca52a8b2c8d9b337d69432ad032f262b42cba3eaaa52dd29ca1cdf3e142d96d5a147c50ebe8da2379544819429cb17235d0b746d5a6291a8891b1a6cb37c46f06c8e7511aee34504bcaa2ad35591364c9284c5ae8324a165a6f5dce8c9364c50c5aaab71a4ee14504c9284c5ae955315b5d6853d755b468da2b55b3171a2bf79364c518b556edd491a6e9caf2ab9711b265e0e86505574fd37adaa211162b6ac68c2a89bb95234d5aadb45766ead91b444dfc694365888a34d5b698340ccb365ba555370d9c19aaa8db494aa2cbd6941315294dd795b49d634ddb386adb46cb76eb45))) (k 8 18 0x2845b93e5294ec9364d535c50b2cc30972149d5bb146ea8291aec35cc3919426ea9aad3061125da526598b552db651964dd356a26ea6aaab72d493508a1554b693aaeb159257d4d3fcdf6998316ea134caeaaa2349d5758ac9d6832eaab2a9ab5284b6ae6a6aaac92baa6b4f3ea331aae8508fa62d745096aad51851d758dc28568c563551aaa8eda2baa3b2e44ab18a37489528c550861c8d4d3755a5345aa828d29a4496a5d062d549b5aab54775))))))
(br 158
(br 80
(br 144 (k 6 11 0x1552ecb6eb55a62d045a5555898ad321422d966ca4e698ad24ca71d58e5d98add2fab08c75f69a5f4c542b24629a66fa0f37) (br 160 (k 6 15 0x18740c6fdec1af435dd6754d3b6f8bf81d756f20621d4f85d5c565575b95f27d1f1537f33d9683ccc6fade99a0e5569b3716e4edbf2724e15b695bdbf2b) (br 208 (k 7 15 0x63cdd2b4753365d848f28c999a69f927aba14828ab3166e9920a5fa6ead0c9af97e6949d3249521d736e867aaf332af2b42e0a5cd9d1a65f98b0347e6f392a634ca92af5f9589b2a4b7272d35b66e93b7cb49a61a6cb4ee6e2a6b5cdebf07) (br 88 (k 6 10 0xc4af2ac89520f0eb4b4c839be47e7253cdcaba730510a4c95a49dbe3251f839055551f9c927abe44698df9ba0a0f44dc895bc1) (br 216 (k 7 14 0xdf127ab97d3cb0e4392add16e5d95656da4272a527cab194f2294ab2782d4a9475f272bf14fab9be4ad859cc148394753d6b5bd596156d9ccdc5499e5d98e62ad21ccff0c799a4ea514a62a54876e8d934ccf14ec710e6b9fec59b852d7d694dd7e257392869ccfd6f55e0b61) (br 224 (k 7 14 0x13710737d0e47d366bdecbba7629d0e0fd36cb0df95a3a999927313b9ba3e8ea7cceb52d2959ccaeb39273270795f4aca3a3cafb9d428b4b2ca337d5741dbdc491d5f6ea6253220b3349d5a133b9b3a81d654753cacb5a82d5c6ea0adae24b9a068fadeabe14b7aef555d67391) (br 232 (k 6 13 0x157574beaaed2abaaae24abf146eafaaadd49ba4ead2648eda4939052fd3756d64649ba40d534ed0b9b8ad2fcc54dcc98f93310e9dd5e56535438ea4f61) (k 8 19 0xa350cdf0a34cee6dc95951d4fce96b81a3e2fa5fb5b5f37505ab94f5bd1f55f0a2d77d6e5535dd6f20759aa97b53d57b69ad28ebb39043a72451e45a4e76a49c1967d64a3a629bb39bee246997d6e91db4aab750ab6499e4f94a538511466e90e452956e5d98a2ec552a4c58a8bb374c5194f2851ba2dd4a558a362976991591157d416665f90337c81c1e6e3764ead286a9a7627769454b2ce423d0ec5a7652d5e5627cff5cccf16e2ed4a3992add2e69db26660fe4ab24ae8a5abc163e4cd5b42cada17733658f14d99a166fc7c6997e62c0c85cee6e18a67b74c934e4f61))))))))
(br 110
(br 144 (k 5 10 0x144850ba214bb49d02499b2ad06f92e63c2c40d0d2756a445ba0e9d16e4d9564e97ec5) (br 72 (k 6 12 0x55431ccf5693e5491f5f91e710ada1a0e590bf2154a4d956538bf548c729ca94c95a83e446f8adc8a0fa1) (br 200 (k 5 9 0x40ccb41c3fa066b206471926ca3cc50655498a4a95a2551f649b3410a93668251) (br 208 (k 4 8 0x10440ccb2068f5e4c530d8411ecb41ec281) (k 8 19 0xa51e42dcab4c9925292a83b644d2a4819451fd03358991ac6abc9035a481dcd05a19033651e2649d2fca9629c44c8569c5b2548a52a49a2a4a5b28444c952634a56d5ad388841e4d95290a5498a568c46292a549925690432d52649445293a188568cb34d4a714c829529aba667118d38aca2646361549616c8568caaaa6475254bb31462aa44ab24822c2a9364a3410bb2de9a658a6acaae9c56d61459a1a0e2aea69266cadc2ad4a4a8bb5699254b2c8ec1ec28104ea9499adaa912a4e91e19f335147f549654c9b22dc9d2fca962d84e219649e86839c4590933656e156a5254ad2a59683d8503b1)))))
(br 86 (k 7 15 0x16f1b33f37d03020d04954c941294f235d0232cd935cc348962ab1968f9b2a892747d22588cb2ed274ed5b286adca49dc8493cae822dc9125741645212c6aa56d6b4ad3b3166ebf13f55d6f15750d0233d53511be5d9ae67986416844eed2b7977abd04536a2aba86912aea1b42b18fa72152a0b22cb99a5705) (br 98 (k 6 12 0xcb2be2a49d3088228ca93895558a422a4b727682c92c24ecd98399240cab2c673372720f24caaca32a4c765b4c40d6ebf) (br 56 (k 7 16 0xbf0a52757f410a5619966cc14366be2a4bb2dc59c3933b986d0f6d29b85d4095f1078eda537c885d488d924d621a43da0b245f9762ecd62cb4c638b769a82282795f81e6c2a8afd05505522dcbf6c8bf214b723e9daa4810d95b94e5490a91505927d) (br 50 (k 5 10 0x282a931c104814854164a549d264d909cafcbb6fa0eb1) (br 44 (k 4 9 0x2dca31cd0220a542052a64862a5244d9) (br 38 (k 6 12 0x176a0a423247d548c941d3a6c89c91e4aa0e81102a93254b6102ea42c94a92252e442dcbb4a840922a6b25526c90441c854e72232482b1) (k 8 19 0x51264529527d4e43e8699f5024289d2fc956c8d9204850fa3a85f2ea55923647d4c8a517464946812149550552102a88bf205526493a4ce7485108950e863a94bf2a462254852caa9264a2075175375552ac9266436109903d3ea04d927440aa4254bac9504174995295231146c248a4258ea40bf2ad02a5326c254864aa4ba428126b732da16494a814ab2207fa682d1245f42b42174d9684853eb252290864a15751925d20a64aab4d58de41a52a2a4d930a821a964a5464a75b1504c4992a9408c91e6425d48553507588a4192528c2950c42149564a44d8ac5a1486f2a081e8fa40aa49d12aa0b2483b64210c451486c235040922a09f552372d0c8591504a9245923256241)))))))))
(br 110
(br 131 (k 7 14 0x4445120491474a68a1a2a3a5153948d1dac96d2aab6a3b59dd91dd69394473e9523b912b2aea3b831414a9459991157647670bdaaf39516468ea3e9da6e8723e999a6a1a8215a1cde443b16aa55e8a4dd455363b21) (br 149 (k 6 11 0x87b2a0aa11c412b755649cafeca267434e60b412765644cc1542594e2488c55953b3668345474a0b228faca8ea8b292b2565672fe822ca36aaf395a6ab11) (br 143 (k 6 12 0x1031559ca8294a3a4a722c1a54105526c8c8ce5295351d38941475025052237d375353b88afc2dcada0c14284b52b6aa4ed33a694d3165321) (k 8 16 0x4e49c98b7129aaea53812ce62d05111be8da232128a16db2d04bace529322b89231d2f2acd152a2eb71644a2b22912daa6d04b2af2a6c457e145534e28edc4a12049997e9da6eb6d060a2eb595b51d4a494adb4d516434307d5060a4ed7e908bcc1521238a6deda52675f42ece2545595b0548542564bf57511628a0a228e9375a68ab6a9a475455a6ea9528ab2a7e9ca4e8ea52bf23ab6a8b2109d36706a3af2b2c1687612065f9216f95a5763659e9a8894d4754528b595d4aea22794844868a2b68305a1d6c9c945416662d4c90f250b164264521948c5225790a1b0a83452c2a0a673918a99c85299bd544e5294759160d594a939474659b256ca57e17755475459092382955314a0a3a9cc1488d64508e24295a88c866f4f))))
(br 98 (br 131 (k 6 12 0x5e490acf6d5f44b9768189bc85414e55a4dd474fd4151539b6888d657559efb55121b69232acb557d3b651469bab2a2d749fa422ad832d4b19ba771d) (k 8 17 0x486da56abb2322a8ea6694d7c48edaaed045b4ada1a365155d40cacb2e7251541485598882daae996a19cc75154472337236a88a2cdc94c8d5fa1a2379129af85fd7515a09672fcc6a7265adb451969dc7446d395fd766f612825751b2b4cb4466f5b0a9214a2aa2975bcbeb4cc78885fc46069d8ad132b5db55d65881db45f8fa4450356df45d5767240c88a073756ccb22aa2a82ca8992ed81909519cacb6d17e58d76875512349d39b68b69975556aba8e8b722b1132e6f4f2b25f8a12d4b12ceac9f6da222a1a3755505295151a146b3ab34148ca0a4745247154e828cbf55e2258d555a8ecac13a56a844eb24b551aea2752a324ad2dc63977115f8ae95b39139aac456226e5fadac6d564216f3732e3b1f)) (br 86 (br 176 (k 7 14 0x5044857f55081284d94453b5f955234a15f56dc1ab263e433725290aeab6ad4207159b82fcb581ae7379c93790c14255219b98b2ed735ad634ed7e4856d5a8aba6f214ec8ad060b1f252889428a911284d963d3b9ba82b6a0b2b) (br 188 (k 6 10 0x4845897126f114a5215f9435353b207375591550d540a15fab3558aa4247e532326eaca569da9b05) (br 194 (k 6 12 0xaea474149d2b1aaa6afa5aa8339081a44b1c888124288932c8d443924329223152c890a222ad0c88d7d0b4494355) (k 8 19 0x2a33926e50d045066f4d272959392866f1527e90942a3951665a1484a19bab24fd372868295c14575a5636a2c484ae0a90d05696244ee3ea1a6695a22102d69336d166722464351059a0ae288a571524329e0962286e0ca599534caace82ce4b15646d68646a17210a95f6731144835b3758c85412831550d54a0939505154a4659029d962508892c62290cdeaa42c4094258a2290cdc88ed45f2e288b2c91aba444b59ca836d8f9555055d83ea48aa9a90a0a17d448a1afd3753e535153437254afd1255b131505dd0c8d42d13212a2b895690ab25446aa34a944c4432e4222623a90baca515486a245622592728aa86ab9d20a908d5094abb4348942cb14353d224dd430316f9ca8ea0a4311aa8cb24d051c5392c4a1504a0c44d99584e6a258d560f91)))) (k 8 17 0xc8a44c92249912e69ac4b517e6496a7d1625496a4c951505aa354d32fc5da045da94b5325212c71a8d2762c4c92d63e5e52959cb3933159b9373260f4d13349e9a57e3aae846d15211ed7d2fb151925ac748297f5d10e2692a35d855facf4d9b85060ac1a22accdd2149e9e5754d475374860e455055751d535218f88aa0a46df51d9588d4857911f9ca2290d945f91a2354a5d593151b48aac21b622a0a42454892c52146d344de2abc9635daa88aa9a5351582ab3374749bacb2149c82aea90c7c4eab288a728aa3b2b26e223152424dac490a82b536aba272b733d89181b2ad4c9264fa4449946d56daa1))))))
  · exact (br 95
(br 105 (k 7 11 0x2d6a1cec8b1625494250d4a7b2ec2553e4887da769f5e89f5a9315289bd85a35dd42d50a53dac6a18a18de7b0eef62d9534f53755d43459394b496d5d217d89c965611be76a307b25ea655e46a1a062629ba867bbd8b6165612c4b0962a116293286bd4b5f6b7) (br 129 (k 6 12 0xdd4b44893a2755a608bdcdd46ab1615b9824dd465b0b135d5a33d1e6a98227a98aa48d129afaab43b588f28d568b057d514593f9e4f529aba4f5b152a8a86304dd62a4f3b262a88c12b5529398abb) (br 147 (br 93 (k 4 8 0x2b4a76ca764b622d522260b24c5) (k 8 19 0x48d431633d986419272b0a52de563b16395a466b13150d9bbd85695a8e30ec6fb1826acec25ab0d1ca88c16256f5f95ae6506869183dd7d7348d21ad8d624a7b125ada56496be8f06bbaa3b437d943684839d9cc95a7630ec64187dabeb3896548d68f0dd95adce63715296a226a9825b8fb28b2b4b90cafac618c937da760f61d9272b20c6b14351d1efb4ece64f1f658c7350d2595ab69d84bcad4362d5b4ee2264da750cb725daa5b2ac7da82968606bea14b5aa2f4a124d5a6092b50e228b)) (k 8 17 0x48c9ca8ea2d8c5b56e6c98254aa2a18b72b58afb0b6b1ceca2a425ad2bdb8a2cad9b4ecfb3152e1922ddaa62a86fb2ad3bab9574b42dd5f96a5d811521926bbecab5bce49dc573e58c7ddacab25b2bc98b72a52116f39c3a8c2731f4053150cf62ead530cc57d9439d8af98a548dc968f69da567da5c9c953870937daa6405433d9569dd5d464053150cfb1ad3b12b5ba865498aa32ddeca1aa25496e7356c8fa9ea1b16b59f62734357d1515a80aaea9235468b13b2bf2dbdaae8aa42405393051158ea2494ad304d7549213258abb))))
(br 158
(br 98 (k 6 14 0x4c5594dc9fa4e54c5d946aca8a93becdd4a6ae81adc48e4e99a063ed6d5195b431a727ec255f224094558879325454de4249e8325146aeaa2ab95b50e7e9da6707) (br 97 (k 7 15 0xb6b9a86fb2ac1cebe45a8e1b25ebecab324ab9b341a18abbecabb986cbed7357cab326b64e64727064ea6a19fdf65586aa4a7fad8fb2ad2e2f52d39cfc4aa0256afeb0a9a47e4a56d239384792efb504c90b77daaaa0d6eaebb04daddba9691f2878f5cd574b59255ccc2ad65429334ae5a48d554dc4c93e55962dd5e926df) (br 100 (k 7 16 0x53cecbd47c5e8d349c4acbb99a7e93e441d552589575154b6d56e622632d0b798af51f4d8d914abd539c49d90a35485675254e65a2ecb12adb223abb4ce3e951be47d6e26d7a17adf23cd552835af57327295a672d4ed5641cd5539f449d574cd6e4ce0e2832d4ec5baf5bedd11f9ca5a9097325cb78a96116f3947915428aa976478d2529acb1229f65f5213ee0e16e4d8e643ce5461f6b728ca7295aaa1) (br 93 (k 7 14 0x93aa251a0efb27283cb45093383c8c9184093252cfc631fcb77d93355aa2d709b2a54255b7c5689749e464b53f312a8ab652d5cabc9df6d509b5884caf4d9808529164e93731494e24b503214d94a8d71cd4d26c9da46df1ae5ba6691c1d42d3) (k 8 15 0x123ada56a125a51aacfb0ab4ad6e93aa249d4326639addbaaa87353e829bb3c55b6449d574fd5540ca31372d4dd424dcc5ad6a1a469b4ad2e50d2728df6d50a16fa4a83946254771f435c736ca5aab9acb9aae96a060b07b99a864fe061b1ba2b1b26e92ca1aa649cd7b99534dd7349e5afb085165424045f6c8876eaad6ed319e6b94e37ccf9b8b724c9b27ed7918d7558ad29c9f2ac48a4eb0c95070872c5564996d4fb7c2ac9b2864e4acab6faddba49c4d96ea335df62849d28c41926679468b16ca284e6bbec6f8856a9473b1ae2dca350aac4a5394c9552953f26485839aa51a6da6bd)))))
(br 144
(br 147 (k 5 11 0x24a9f925304a79da72fb15954cdf9daaf410c37dc0429a569b2a8d6d3f5cdf699cc43566323) (br 105 (k 7 14 0x23a8aa8e55a8a9dcdc9dd3c5084e57a5a96e55a866f552aafb162b69424e66e2acbb3d8bb3883ee73371c497518c8a6ea11f56e28471324b72edab310df28d7a55899274955d8b15b8b7455922ddaa555313ed6b251075e946559be2859e2856e1cd392ecdf5a851af5630112e5da2a51897267152ee22c5) (br 98 (k 7 14 0x1555051548c4fdf6b5a7691a5c276fb3252eaaa476f0974dd079fd8c24ab1ad73f47c92ced297da622af2541d1fa084bb2763282a8c566ea30c95351d428c28accc6192547e825a88fd05291873f7da46bb) (k 8 18 0xa0aec28546c937c39b3c30d762d4bb35cc36f96b41c254a164858bedae61aec6b9767da8c41eaa8f93756e6280ccc30e6e64a82dfbd8a99be99cb46498261bed23c4a6c4b8c3324d95d96b3ed464c525405be48cb5936559f69726e3ed2f631cc64a82b5ab635cc37d95641e46bb28255a6e7da8c4deaa98a3e80ccc2f5119ba4a80b7ef65ac9b2ac9bd6d231765594d5066637d332eeb691dec619464bbef6637c91cfd571beab97650537adad69194156ca34ddf626f5547ca6cc50199def4a26691b7c6b58d3f0df3d9fcb59375bd3f4da8c6fa7e91aec6b98261946fbcb898a4b2d203230c13257651bef12b732aa2a5ab68d50bd2c5be891f671989234dc60bee0351))))
(br 88
(br 172
(k 8 15 0x6ea9f5d5844e6464cd83b99399ba9e4e456b7ebb310b4a6f655d672b6c046f8dd5b4b72b6735554441dba4eabb45107509be4a8df41dba41d8a60c745a67630d432deae18abd1dc9355e8a5cd378197361d5f5164f252d29b939495ba516ab1124e2845bce446a24adaa8a721488aae8396d6fa2493ab662222d31a6b71be9caa5276e90720d6d2635f2066fa6c4589b35d47374aec7b4ca285298af2b728ea9a76a2c9e4b2d)
(br 179 (k 7 14 0x1559caba98a528eb7c4e55d9b94598a52d315d2b67294a3abb145554c39cd5c53e6262d446994237c9156af234cabaecdf53e62222d36ecb4a896598a528ea8a96c9c5466e94a3a96a9e16e6fcb4c1cdd4f98a3f03) (br 186 (k 7 19 0x37cb74e5ba2bac6e445bb75a649df653e464e6db3127299c042ddbe2de73551659892b511baaa86fb755598a03450bd2ab3b98931c092216948dad389ba62af493a29b1ae96d2b661cc4b8ad291171aab36c3abf45ab961324dd57d315164e4ed819ca3e5153181c9469ad26eaab111253ed6155491404c55eb1a56ca420da64a9422f28fa635f6e89cae72547ca1b49f71d) (br 207 (k 7 15 0x16edf2ec4ed2b6f891ded6b2473b2dda64c52b5dd14a2d5d512d69d9773f17361df6afa8a91c9c4ec8b9ba3f0320e7d979554fb92a568f8678f54540e632d131406724e6aa8893f40d2792aa294855f3a83cc501446ca4e5271565dcfd518e898a3e95d1d374e53f27e9cd545ba4f575465b91) (br 214 (k 7 15 0x10115fa195f6fad69ccc462d445087dce5ba4e6631d4442dec4a8f5d5c5295867e2d5579ca4f2511f446729fd542b59d98a23651222baaadad7159662445ba48d7192cb49d8d3aa8d3a784b93b6fdee8634cc92c6285bf3757d6948e8a49555262c3abf45abaa210a91ac76b2ed5b1233764a98cee7e24a8ea76fb2af5f48e4e2b69dcde065e4555715164a891c4a10c3388c34494555d43311be5bb765b83) (br 221 (k 7 15 0x8e97a56ce440e4a9cdb47dd446358198a225863aa8d9492aa24c666888dd5b4ad9cd544e6a6b696dabb02bcaca266d32deaa2ae9ccc6a32d0a14ed936f97627725475299fade516c6286afd16ae4c6a20555e94a6ea3ad3544c396a6fade5d8934ee7e9b1baa99c925515239389ccde064ac5bc1c4feaa7dcdd1f1558895a5baae83cc42deaa4c581b895557edaa2c965b83) (br 228 (k 7 13 0xaea4f31405111039fa4f254a55519d98a0251d1f406da92911aace4495a654b4a4c71249539b6a4f2d10750d4f9898b512a698a76a790125a498df9dc949ba5a98c446fabf43a2aa20df9d92d5dab72525aa8c1d439f8a2c951150e4e25a98a772553cc1326bfcdd1f0d723e4adf818df1bb032023654537662d328a4c5074dd4f699c44fca3aaaa6a78dd5568ab71be9fd0ca2c9c98d467383) (br 193 (k 8 15 0x139302c993188888dee865b84faf4cf2d4b79cb4c5a53b8895d2f4ad47672bb1372ab239c85e92688d164a516528e84ee8b2550ebadf131aeb0a6059592aaa50d8757e8b571399898b5117ab9a464dd5f48d63b5ab6555235d86b98b255446ecc6773f12b374d3af94355d395453b7da47272e698a9e8f845d6d3b9bc0c6ca8aaba0e30cdf34c98931a29c64a2a6a7979a2c96da2d4bb2f42c9f6d3222c337d121716996f25aa94516e3ec8569d552a11a4dd55795b4bd37cd933d422dccf37cc130d5a2a46fadc5bb4dbb2d) (k 7 15 0x53c99d0c40d1f98ac26ea033911f60673552ab110c0a4c8508248a62bd40e7e2f4ad9ca4f2515d98d449caab291ba15a6fad75d60662aaaa288d94315a64e5424e5ba2528fa5725b49397d9399bc7440cdf4cd3655d4f5b89ccc4fb1399892b3753ca39ae4a907256996553c2bb1e654e325262a7b02bcaca55d4fb6a249516edd54891cc4fb4ae4e20e6fcc6a32d)))))))))
(br 81
(br 186 (k 7 12 0xc518a60aac2025f1cd9e6c936405aa495312858ab52864ad1eaa8af9c55598931555424c511455334ad8ac92aa9498a8e8b54e64a2d655a0333988b54c5339db4c596f695a3e15339476c64eda6aeaa2ab9394a51d8a864d0d2524a60a2b3b4e498ca67efb) (br 179 (k 7 15 0x4ad1f4ec2f66ea0992df15b695bc9cadeb4a52d30a1adb3731529a2a3b632029898b5d55c8098b510c52776337e6e8e95794c5428aa12d462aad3b9ba3a0f655a7737506628fc0c34cb1d458d4552920ea1224adaaaf257cd327695a0c4ad0683e453729e632d) (br 200 (k 7 15 0x49480d0d8d2029293140511495399b92596dac5b992b8a6caaa628e91551e4a96dec53a4a80a0ebb22a96bec55666a8a5b2b0d39ca5a1519ba8e98a5b034fd732f7434d85952daaa8f374fd0327f4326ed64b57615ac0a3b3926f2d7d841a3b2d50e5783) (br 207 (k 7 14 0xad314554cf35d4f3127296a06bc8d38ac947da57012c6a1a764edf637e57370df3258725683aaae641d434aebe0a3dee06a8a869fa6d3b4ae6e5ad3b455a64e4bb55c9bc55f64948fde56d1c489284aba5681cc460ab65b83) (br 214 (k 7 14 0x5ea84ad31422ed64d97695b2480a528e992b504fcd625d0ed62d59b6ad362aa50ad29baf4a52d676d32c6a8ade5daae4de2afb111929422f4b72ee632d22245489aa85ece53f4555a628998e0a8733b5a067da77375b4a7988c525b794564a2f492ad4ad3060359) (br 221 (k 7 11 0x12b12bb695b555f5732a258d938a89b4ee069fcdc5ead616b7b4db3650d379db4c9c9475d939ab9438abecd4af2595a1455424495a9885ad55454e64a26257e4a839f69bb6cb449555649736993f7d96340d335453f9b892a737d4c49d2b56da08c69128ad541bedb314965b59) (k 8 15 0x4a53958cdf2daae97a47d314aebe27e9cd570ebeae6496d2c905bce6c6a889daa36364e2a28ea2aa2d5a6d3b8189b58d039fcdc5fd6b16f2b47c9dc1eaa40d57988bb2b4b72d4bd33c5ab064b2d17a6296ab99375fc9b9ae9fd0ed6262a1942bd25ab531676142bd136b545b4c16ed39ca8616e60ce6a251d764e6ae50d378a8abaecc13665afb23a88a2a59515226aa2ab394b515569414558a31481a667da56832864cd394fd6d50ed67da7737192679aea79887d2545ec9f96a8b792748931434d419dabea9a8715929413ec5eb4e03592764c48928688b15924c4aac551d50931545035a892a635f24ab723f6d5465a17a5aa5a9b5cd632876b0a15e96a62ceda6272a3a8b632868fe4d875bcbb7d8b29128ad54c515a4ad0650c99a7eb6a876b3ed3b9b8c953cc43ed3b9ba6295c048aa062dccf4d90142c96b3c9)))))))
(br 74
(br 179 (k 7 13 0x80a47394a51d4541437b5bcb5516aabccb49caa28aa3a5550796b7c4ed295152d5da87571399ba2a949074de5a62b4c55ae669a464752d95ab6315f650d51515294451580c9c948c59b8a72ad3b56eaaa78bb33e3f03) (br 193 (k 5 11 0x495112236d274ad4748eb749389d5b4dd9c89d30525a2aa2554dd4965a4b62a88a3b59) (br 200 (k 5 9 0x49480b2a48d3488a736d2b4dd474889338a8dd8e8dd96903455394b64b59) (br 207 (k 6 10 0x495112236d274b0ab54d4749ca0288b74554dd546724de2241d2b96a2a22a62a8ebcb05614464a13aa6ce5154960359) (br 214 (k 6 14 0x125295154443157992aa28aa236d24480d34b6ab49d1559cb751d15a4e9ba4dd45556228ea2a2235596896ada56d05710adaba8a5ab04268fa8e95a914464a1b2b53060359) (br 221 (k 6 12 0x2aab6ce47da3f152aa83a3f112c28095b2931ace93a48ada56c946ea4b1d13950515446aa8e939445ba41d114558a4551d2232bb087f10ab0d5c60d1460a44d0ad64a1437d2754d2b469b760359) (k 8 19 0x1270b74acc33254f47dba56a9ab6aab392829da9a9ca668fc546ec44b0a0256ca4b0945c6b3a4e9221528d2d49db695b251bb1d1274ec9b55c9dcccfe398c5af6ab4ad3b6f937818b7315a61cc8ee35611f69b5d856d849ca828aa23552829ca22dd16e83a22a0a2ac516164939685826295a5ac945d9255a9823ed5b011981491280ad480d153329a56a3b611bc586ae6ca148ee345b9866c9a66498add279554944f942c530c92a02bb18a5499280834ca96e9927d31542b70fb6199e5d9b2ad3585093ec92a4a735cd92ec92b14ad19249b050f59141c693aa695a4e6da445ba8e941444a0a2a88d54a0aaa8ab14b8aa36d22b0128a5a92242c96b3c9)))))))
(br 67 (br 186 (k 6 11 0xdf544d355c7da032745503182364d31a66fa22bd305424c5154cd8a454fb568c1809274e4d940cd3315bb59) (br 193 (k 6 12 0x27c9b2728aa5abb2b67da569dc9c8fc0c5d9a680b7c26cc525c9d2b5015d94e2f6b4aae6cce55b53c9598b454dd6e2ecc52b53f59) (br 200 (k 6 11 0xab324c52ed571a71522adf12398a0295c9cad857476628fc0c4cd036b9ba2f67d936bd698d9204a95d907224a1585554951564901609334558b59) (br 207 (k 6 12 0x20e6baac9b304b740483a026498a8ab4c9ca2abb2f6b99f69da57272e6136b74ee6e8fc0c6b9b2698d35d84da5655976df24a6eadc8564915629014dd8359) (br 214 (k 6 10 0x103206d73646f8dd3ec835bb4c548d937d5abb142449ba55d4592b249391d99a2ac51ae5698a50a02c122a9693b4c523698bbab86ecad2d455be1bb2b48cd33ec5e983019393b4dd4f47e0767) (k 8 15 0x4e5152632d2226a9235ba0ed31314b577570dd95aa296a2adf12398ab67d92d14e62b7657271925d84db56adade6ea7a3f03142888ab48a0237c8b40dae6c88537cbd9061796ea2aa12a5f6b76990112d56952d917a54b4d761bab72148f0834cd5b98a56df20e4790a516c3256487d35cad28501608929a72726e8eccd1562d642ed035b8c556982405aa404d340e2240d1e34efe28a9ccc5016fa0e24e914046f91681b5cd90a120d6ed320e92b248095abb202c124e8aa4ac5acf247da0247936538c54c5015d8adcc501375be2acc9202bb315a62dcbb4dd1f8189140cd7364aa9555eb4c569b2bb0dd839072164ac912593a668ab1435cc592a6e80b06b3bb)))))) (k 8 18 0x329115398d5752d9bab7311be5ba22328b5365436d17a5a889455435513798a82889375b65a1c85b6ca5ecb539d0911449b2364c34453a8aab45ea3a16527686abccd3f5b8c356aaa8390796a8a17b653249d16e568479a47d224755ea867230cd934cbd88b743a9ba56856a4461585114490355d4756ca0c9d454e94349d2d4ed418ac945b99e559765d561515394956a33cc34955a1f48d2b583010974cd0355d6e83982aaa82a29575164a4962ac5))))))))
  · exact (br 98
(br 140 (k 5 8 0x2432f305110cf5ad8288a5f3713349d21978bd4be228327a8ea061332140d7a49e2325) (br 105 (k 7 16 0x2c4559214f89f9f8fe4e5274fd2131d3397a641c4771a4a94f93b284935889f17c9355a8c28ca9214be65cbb388bf2a4a312c5b1ac8b26d6b25eab9b92740d212c64a4e5274ce6295c444d9264a942549461362f9e533214c728d6217d5707) (br 145 (k 6 11 0x22a90b1e7f23d1f2fc5bad64793260a4b3f2233315b254b1a189ece53260a23270bf4f9264c8219ec5b3ed62c7) (br 125 (k 6 13 0x9f8be2dc93978b73fc9c8b0b12ea8e2725490a58a4c58975479f96ea30812349950899234c36c92f4fd7abb1462b53e2852758925265075eb1c1fc9f2fd8d142a3142a8d156e195325e96303) (k 8 19 0x7110e97934950e24a9bc832222b4c12c4a3638b7d6d2b998a38195b9fcdc9f946638c74cc51c0d3f9bdcc4dd6e5191a438875e93e58d7c2692a2b55d31ca2ccd034fe6f550994e888a3c8893c6f5d95249d162dd1124d4609e4cd3ea319d3f9baacbfab640cf24fd032ed1a4ad315093b15b62d1635a765bc0c51a073f31cbbaa84c5169dc0cc72ed27cd8c748463cfcafab6bd8d7032ecd1c9f2249d1124f3111b252065dc7d2b0a363a7e4ee065dd570e2064997a88c951d4bd2718e5da4f3d18e81a7e5dc7d2bbe86389a4ad553f40d27b99394544f117274fcbb13e60946c7a089f1d48d2acb708aab4a34f962c70d65598f3f40e6ebf)))))
(br 86
(br 130 (k 7 14 0x2de73454852744b4f255898a4d1f4b56e588ab5e83196c6b2ac454711fd2dad9cc9d5fb7c859566187118c8d5fa2c162df5352f9689d9375142e424be2a26ea14b53b9cb1c1fc8d5f93626d8ea325a14244db490a73312692b4f48547d2d4a93b4b54ebb27a9da72968634915b97a5d9b42eef6c6922416866303) (br 125 (k 8 18 0x5345eebebf97ea7a77390d65fc55210a19ca439317e539364b4d94ecfe24aada3c58d7d4f2fd8e23d2f33c9c3396e97873278fe1e4b10e72163dbc2dcfe2fd272b240c858f6309b5e98228e9f21c81234a52658e8b25e589825f88d27c9b14e8f2fd8e484bf24cc314ac13fcfc27e96a347f2a57e26d8ea3242988b6a64a56c89fcc521455255e88aa424d17a6c9c5425b53129c71243253554d29ea3a7f074be5abb09f21cbd24ca55f9622c4a321d7624f5f2628f27cbf5b82fd22b12958303) (br 80 (k 8 14 0x9ecb54f24ebf48c96a6693cad432564b5219e86acb5239893d4452119121e7288a6290c8c6aa5e36cb449d3f364aeafd06da4d1775667abcac22433d2823565aaaa3f6d26dfc5f93e518a32c4cf4d92d4c51a26cc133d5237d035b863d7c55946589366795c9fa66da28cc140cc72075f22a90ccc99a192f2c51540e1737191594d54865aa0a46d19215752d5366e4e52745531485235044876ed0b16afcb6da26f39445314848ad06c271) (k 8 15 0x495b74c5074cc83a561766fac51592d64952e6afa8cb6a63672da8fa4b2f13a6dc691e4d99692d6f846b6499a431114abd11e468a5234952156f2d5d846a166c912bd30d1651aac27f5959ebe9985bb7ccf28d573716e2f55b53d319384cadd275d896b7cc74fd3349d1b23286af91a54838af53947c4568654cec9dabe4eca39cd4458cb45bc85be0fe51d6c1cc4530cfe7b2a2549bf3b0c6ab9f8439167123412b1f4fd2d529fca95d9251b48fe2ca0dd427d165dd7e065b53113e5297b433168aa7e8d1763590e489164793a469fd8e27681dd44112b2ecab6cacab992b88a075f24a98a7ac5cb462d7557e7a98c8e4ebf))))
(br 80
(br 99 (k 7 16 0x474f29790e51b04bb09ec053710a88a9c5d9a649cbc713ca0a438c123d7ea5083d946f91e83cf575444f21e6b227a4e9e65e26c8f278df23c99217394be0a1167d9c43f1f68f5f88cb048f4bd11106df43af422299276df5e9b25fa7c50d279dad64b4d34de167d8419bca318d76b1) (br 96 (k 8 18 0x13328288a436517e9699f5754f4ee6e57d4395c54475274850b3c89e439465dc53d1d5b9165da152a27685a4f2d13643c8cbfbf88ea6d77ad885555775054e2066fa9a9b33cbf28ca2a9eb72a50b9bcf42f62a96a42254a74de7b79095ce51d4850b9b85bc852f28cbf7d8aea7a5ec554da0d849793d28d2150d0b9b89521ebe51d5daa88d5f93f27288c9d3391c0497a425f8bf685794f501bd8a74dca2c04e628d2124251ccc5fc9eca267014de4719) (br 95 (k 8 14 0xbb2b68094d4fcfe68cb134680bec3da5b6b4ada62724fbee06b70469ec2da4cfe2ac8d5d9222da8c93427475646621b5a38c9c43f95645cdd7a11e46aec9d58952df16e46a324ed2b69962548df4595f104b19393b819771116e2351f2dd52a313a2ad2245a0651891d15394b448c9c3d9f64f8c655cfd030f655a8ebe1fd0322c3ea8c96a07190fe625a348c9f4237c404deb0aee8b12d47ebf03c589140c46a8cae24482d5) (br 94 (k 8 15 0x939bca2a7e8aa4e99d851f099355114189a9b94e2dd1116e88a6c6fa4e6f47c9f2122a354839326ad9515908b70835552d4de72df273071069b94e9916e4593e55b567a4c5375851111f77ac9e439906558a91269181a5e4cd1620e5b9fd2f22297a7da656c4893a4f9a6831215b9164793e716fa1c5ba0e488d5246064c91622d3b42c9126e41891ada16b7122ab6f86fa5e3520699137395dc14979be1267b42cfb4f936558551c455b4c9b5d93ab1) (k 8 19 0x28c950de1b48d47532d927238879429191055d475054ca22a512d3d896a544ca733d25b054bd7627a9790f61165a61be1ecfe871393f90e27c141687a3e86e794292d10b3d4895b62d6b10b3fa8a48a42df2633312a97a432727a27d2a2460b031334e94e3ed3320c7312cfea36a89d28c37d0e4f5014a82693a3e96c373c88d51a144e8fa46d845da169bc7d524dd235052d0834153156d234850a09eab4ae6e37a3f3d27b7923ed1a876d27a46a7298a42a090382d849e95b2ad0b4e91a3ec05b2b7206939be4cd2748d3a24c4ddbe27a6c969076b137405be539ed2b519f628a95a7281a42b71069b23437e7aae87126d3a46c8c56d6d9893926e7b2d16e839322dd46fb5d87b20c9b1dc20293a6e7b2ed0b6f896a3b396454f4ce5e20c7b9f90b0ecfb4fadda6b107f20ca951a669395b2a50b8184da8c9d49d62cf)))))
(br 140
(br 96 (k 8 18 0x42c404e65387129cba3314e5b90b548e248536518e7370a7294ba388df438a5978a72ee4240d011c47751a0c43a43231522f47d4953628d214bd4e20c3b3b8794bd212693d1475d2f6023891c4bd2121d4e5d871519525109fa9cbb2a4a514b011c4f22eca929d0e978bb9089da0d465b14e5b902488a72ed321459ea5e795495d4b54665095c9d0331d4e5d83ea02389e52f529bc32a024949f96d7942e7a2a49eb38b79094697bec296023a8a943a5e1c47d24d468d0a340d4a2948b23d765b952bf) (br 106 (k 6 14 0x13d11238a748f90a9920a978a727d6b51d234c888a7c993caf49e946a917a5293d28d524caaccf0812a67a90a0ac303ca748d28c71416068fa229697a19552b710347d3a1129d27d7abf) (k 8 18 0x1f47b0ea85444838889f48f6f90a911052172121dbe37c8f978bf88a2422242a4adf489161f5a6348df49c8f21512ab2ec699763ed3eb72229b22210f1144a9c4ed0b3ed3e4d93328c97cacfb42d6e13d5eb7c8b28d561f49ea5ebd6999e445750ea4317a3a8baae91b612077747d7e4f52f2dcab5d86f90a872dd7550d251bea1a4a96a7e5bafc92cf586a912f4f56e5d8a8cf499cbc3ed6e538f32128a81c157a990715b99e6197e24a911be928b0c964297a0a7112548551389524d071504f24c994243254bd0748953010e24896d4060e4ca5e895ea745d85fc0d1f5b85d9865b91f591a6818ae9ed2d63976bf28e222dc518bb6397e8917e5d27e5e4cc8b34ca32ac8fa5ebb31e0ea5)))
(br 128
(k 8 19 0x222bb354c333cbd16e459865ecdc9f8d94453b9988d3564e638bb55c8c49d03539035291a518235b23490a99595762757328d3b29daa4f8a53555640d2149c28e0690aed6225f271773f24a439ab035e85156d4c67ab3ab24389f589470324cbd5b8529526a96e7f2ed8629ca3146c1294b121626ca560af58efb063ac52625e91aecc730db24bcc39d84493258aec8b20e97b1d7b051034456e1f703595110df48c999da0688aed622643e8a74e91a48952b76c8485339ca6410a9d4d9525d9570707d1fd3f4c93e55952b706f24caaa7d63115e892af56541d11364a3162a763b4c594c723d626093f545155053d4e53153c60c9d37818c32ac7b2dcc16c848add2f3557a1be97a6e81a4e8aa354d156bd8886f946a92066fd4451b4c91c9e76bf)
(br 152
(br 146 (k 8 19 0x26e4dcd94ec516448d7daaa1a646d642accb914865a4e646b113a3aa52588a21845146896a7290ac4e234937645234b5416c922bd2829687da46b116e8fafd2f28c5197f2d32aa4d50a94e91a13a54afd2f26d215e881a8a90cdcfb2435511f41a0eafa9f2d1bf23589aa290afac4915f8b12155f245a61b29d8a2b1245f6919aa5497aa085eac529aaa5a3513628d391442451a9c8ba36a9a8e97a6558832a5ab16c9aa2f58d5352d0c294a355241111322fb555372ad2328e8fab32d588fb49e5e909344b432b06fb48d6225ab1564915e9aa59) (br 50 (k 7 14 0x1a65389a368bf2ea3a41d114685db4d372fd23276819b296bec4e9463b90a9da3e33e070538ac46193a0bb5d5352d38aa42148f8884ea6e41b4c7f2a5be15246a0c5f8383d9f6892346fa0e4791ab12ecb720aa0a749b29ca938af49992290946d5) (br 44 (k 6 11 0xd31a62c4a5354e3054b4529aa5ecdc9697a489414e905588d429cab5e889529aa37d0725a469c5624d13746a0a9694148d2d0df5894737388d55391d2f4d929ec1ac4d5c8e153d) (br 38 (k 6 11 0x1e5055e96263b7c698f297c442357a5899e63c1c82a5ed50d34dc576469ba34fb13941cdfc8cb5624fcfb4e5454dd4197a422dc9b2c4a733cc730c6f96263986a53560a71) (br 32 (k 6 10 0x82ac479364d52f4a917aa6852e765a3ca823514a469aa26d7a20d3729d522f6a24445ecdca769d553d) (k 8 19 0x69c146397a6aa345e8ba9691a30d549691a2f5be838ce479466c9aa49cab20d624b5524edb448c58a432d416da2a4b1aa8a42f4b12a4d5aa855a565fb6e442a5be4cdaa3ed054b488a5f552fd6c58a06428a92c5be37e5e2fc871b4c7518a34cdab3714613b0533cc36aa9c4694a234d52974a272b1294d582952444d596897d75755143d1b51d2432d17a4894aa2a5a6aa9b052ba5ea0a96d046a2345face8e97b65075234a52ec9b29d7a89204414792349b5ea5a14a4daf54d3fa441415ea3ebf5b9be8394690a748396e4eb6434cf24688d9b9072dc8d7da464e50759d219690716ea331e0a1f6919e48d20705c1ac497a0ad525aa69412c53aa9b688d4144e57e8291b2d2671d0a091ea55fa0e97a0a5d92b2ed6e4d94ebd26ea0a462fd7a82a7457eda53b229ba469692182ac44f91e539464893ad93570a71))))))
(br 158
(br 62 (k 7 19 0x545412453ebd26c5e9a640922a728c95274a0902a5051bed6e91b54b0a8248902a9042a44695e93a529524c902ab33c5e94a2049154afc3ed2d2fcab93ade45861245216fa66c314e4d97e5193a52b1c21690c9c8b40c52b1ca37d83fa94912a57ec1) (k 8 16 0xbb31cdf1822b22aa3ab130541486f22f296ac57731c22146c120541484aca3ab1208aca72c168541484b2fb1b25eaac589aa5e982548bdc8afc6a49ca5a93e456225a9dac7422c458cb6e290b4c20ac2a0a8a308c34888faeca2a66a92d282a744e5274ce3a90a14aaa0a96a456230cbf2043da0e47ac4915285bbec5bc14ab33c55aecbf6a899246b1294bf24ac36c93337d270d9939165192d534d95da765353781bec5b9460fea51554554afd8295))
(br 68 (k 5 14 0x28ab68d240922d524c9f264d310248a944c854b7d7eb133c968dac3) (br 176 (k 7 13 0xa327c0f5b2c7a069dbec274c15fd049d85ba74a327ea95fa1737132264bb2749b5e9522d3451045547562d32ac2a8d34de3a234fa5596423f5f4757e1b2bf9b8d969a54909026a9824c929454529837d5352b55) (br 170 (k 8 14 0x97cb55d4fd3920ac5290b730d8315102909825882fd8258d3446df46d11a588915492fa8a1669cb48295042a345d548a3ade85cb53958a5218258d345d24a9496288a34a8a52222b1484c114a4b2d4ae445e9322da9d8c72eeb32d25b4558a424ecb14446a96254db54d19158946444c1296b290cb52b79156148c2bca5253936348bf549aa609322a49913240a945291699b0c235f6352c8af2a3a94c396b052a7d) (br 56 (k 7 12 0xa1952274a327ebe2c49f28d21968a9354c12ee82bf09cc84c12c5b2c78b196a76304bd2c606fb1212fd7a2fd5211116db441171af94db49116c45d53d1a96d142edb29dc7562d30d331cbb5f83c91b454b56323) (br 62 (k 5 13 0x22248af224556539364caf49527451a42d51865faa416f214bdf65fa46c1) (br 44 (k 5 13 0x48ac4d51e4589264ca766193a6a9b25ebec5eaac5885dac67e63c8c2751d5898e26d7ad3) (br 188 (k 8 17 0x162349b2549821ecb4969b42ed62549828d2751d15d5a686a6a76a0858922519835d535419f8b4ab2b1a2a2a34a4aafafb5064e1825485f99e46a44bd2065d8421c8c22d58d64a3a82a6e465a1b460cb642650a92f6b2b8a222fd822ba65535590cb27034e8ea6a6e65accb5624b6421d0939954528b69065066b2c8cb56288902609694b642291592ad275152308faccb56234d462a4d9304d52f57e0d9ac94dc8cb51d4aa4241) (k 8 16 0xb4409635918269162909545a48d2ad373ed6260c745a57e69a46a0a5a4d09b9f71d2d27dd3456702d0a9a187594bee2b4cb56226479485412357a25e90946fb48cbf608c12f5aa3042b297cb5755a7825eac5293655217a909b2fb2fcd315258a432d48d41ec85d115366b297a432d1b488a8e40a351d4a90457d372fcab48d623a8b1474bdd0a528a8d9354691b43d17458a351d4a8b11625edb5811a46c97a34d6449cfb589831d1482465a4b53781a4e9cac44ab640a56253952c1354bd268b1454549464fafc6c97a88a42d321694aad232228f8d39694d4e57d354da2051a8ea548391)))))))))))))))
  · exact (br 97
(br 95
(br 111 (k 8 13 0xc248af52d2763b85917b610a55eb751f3fd0c2f4a518480a7a6923e91324ff5115a6492a4b94328aa8ced4a2744591d4ed0d5f589c45e93a88a7614abd444934ee8228b31156ad9069dcf64627a92af6be2d65b271221ec3ea031b1ad262762225e5a8fadc9685ecad3b22d3f4e8812452e64891a22bd35495275565bc649fa5a07f3b0fa56b2cbd446c20aba2ac69da4e9f8b6ee15665ddcbb88c4717a65d0c2e554889f432ea29b96b3110e4e9ac862ea4ec9427662714f501255624accb4fc6ad639fcee3ea9) (br 141 (k 8 15 0x29471274a714ad50b2b0ab45855a294b52b4a096a56d86629289d29cad17a569c5ba4ecbd3649d444ad58d0c1f6a1a62b12f4a7294f61255e9ba9d25cc929425cd938ac51e2f52d4453b568fb2b56750d31165ab2712a5295a2b4b225562445574e805693c052539a74b16c8969b21f25b5d4fd2755c32d2d398dc435a848a4c4ec452d07d23d274e53ad93f8b11f49110248ad4c91226a9265ab2c6e93158cb4bac452eb711e0b28888723db29d5b88f1ec1dc8f40a5d6a0934452e7b1e4b723c47a76b55893e17a8b2d4792c55ac51f63ea4a628ae8892957a3e9ecb7202cb0cb4ed69274b6398fe5aab6c217a969ec9d13a39add62a9) (br 159 (k 6 12 0x6b50cab158ad0ad3b0b93b1aca615a92a44933d9fc3b86c8eeab3fa3c1b296d6d1f3f8d6b732c4b56e6a8a529c2d89e2fad4a90735b952498f74327a92a332365a76354a9315f697) (br 177 (k 6 11 0x34296a32baabf2715951ca55e92696ab44995710c3dcac3ecb51f23e3b16c4963efb4b92d1ace6b7) (k 8 19 0x1277fb3abebbcad232ad3b07b1deb67da564302aeb724e56c58af5616e2b1d85b9aa88eacd5e2cf61528c96eb9b164365a769712e65e7c4c55f4b6b623b5ba18d94b5437d8fb4b6762dd4354c584b547dab3b32d2e5b24653d5f4b6b625b5b60d437d88cc8d835cc3dd0c92bed2f931ab256b99f69da5c562be96d6cfb286bbcec9d996972de1c4ad5350cf64b6b61ee764652d48d534ecd61228f558478a6d91a4ad2ddf64985b88638862adcf6d90f6930a53dc4496b545b8f66a8ec3d9ab3b11995ae69da86cb017d62935b9aafb4b896d6d433ec96cec6a9436589396ad59d92d365f6972ddec444d525a889ed43ad95f918d60dd6cafa8ca5a88adc5b9ec60e9fa750e563545ea5aad7d9439d9cc25aa927d966a8aca8e9192696ab45895217a8f5595b1133a2c8d658662a1b564e8b)))))
(br 88
(br 111 (k 7 17 0x25d370baa926e6349c4991f1b55d5345d2f51d448ef2525a9189b829c53d26e49a2301126558ab85abe938914b477444c393a934db7424f2d48e4a9e923414e24449342d4347dba24e028f0974dd238f9013762225c6ea3e35d8d2311d8fa865f65cee50d1f12e2b13d9da5a4b6b28e97cb6475054f50a25a829ba5b23e92c8d26951265292d47cbd246936e956ad) (br 103 (k 5 10 0x9da231b4fc42ca992a7a4acb493a164d91123c994b893c4559205164eb744c982b513788aad05) (k 8 18 0xaba668512ad92632d2f426e36398d95d85b90aaaac6365f695222c526d2e10a4c982264c1216369718a55862936978d99c731828da2c2dc99214c14b862c6cce45a1cbe12f1b1cd27538b749d4329c8963d3c429325558212eb98e693a4c853652d5b87da6f1b1f67325d4e2b48363cfc0716c8ee42c6c7bafa46239069f9019987327485444d95d85d4f49cb74afa3a60822992a6945858e290c9438b049b2d2b252a629088948a1448a43110fb3892731aa22ed2b5b85165b2585b652e1ba999cd1b0956ca368890a3889185a5d4e0d67dadc4715496c9c96a8b0b246649f6829c44b4934451d2f64a89404215065ea2282ab58e8f163544d95b96a50e4220c7716d296729ea6296a5eae39916117574782c70b5b982979f8bb9989295ab742d8f1f)))
(br 130
(br 91 (k 7 15 0x2eca9374908e248b164f69e324a946662c0a3a851574e5be63dcc5a8e248992569522b691cfee6931239f92b99a2b1f11b4b8ce39a66cb18e46cc72ed3358e021f48f56499202a5325bad91399e8b6b226594f57536632d) (br 141 (k 6 11 0x286486aabca56486c2ad048a949d2b4fe2a8a1a94ad388fb4da16dd1965ea9e4ed554549dce54a15b3b15acb2f4d9ac93b4ad264e64701) (br 101 (k 7 17 0x26c8524c8b1064d9264292314b33459b29f0aca4649aa4c91593253649ad5beaba9e6705accdab0b54d96c4b5528b6f9dc870b522dbe8f0ab5491649b3ca708b2b5be7314a5a9520a8cb4e2a52249927cab2d496a3ea9466ae33c529325a952dfbd8a529cb50fa8faa6de97) (k 8 18 0x1014f44db744b98e9348c29442a5aa721c9323ccf3f95924e9a45854d64a55d84ed3685aa33963ab417537569524cd3752919555314f537649192a64610b529bb3b14a4daeca93b84dd5a548dd918772a523d0ceeca0631c5a3376ae54523b2cc42ad924c95319475154850a26d0b262b5246ad2a52656d37242a092222ca54ece34316d98a6e389329ed44551454e4651f66256aa50b09d2a6b250d7f918a949c657a2ed0b27733485158f854abea6a73314dc9528298a733d96b7ca2a9e29a3eada96cc4549773d27b196488faec8f2433f4cca2b22c0a4213a56922389535750d3998b7e46d5))))
(br 144
(br 85 (k 7 13 0x375275eb7cc10856296a4c92d22cbb56982314993059632d2d21499305be811764a93e678acc646326d2754c6597b436f92c4f8974b51e539aa1133b3572d6f8a7c2d3b50ca1aa285a32df4cd9660b244b9165da66939434645ea77276fc8ca2a5a2ed5b49d33a189b3156350e6f11) (br 90 (k 8 18 0x244894b9364e84a974912268acab741025d1be75655bb7528acaaeabd2b49b84ab64b09929ba250192df44a880df43d9324e9d4bd92db4b1ab2081c0a4ccb2c698c7c69224916e8c52fa62c9575266da32d5a5ed544dd1f24f312455a26e8fce48cd86da4dc9d47efa4657b650dfb9840932c559529aaad25559218297324c723eb77d8dd554104c95158a6cb2325a0d342b4b7b692547e16a8a332d09b27dba2252a3ed8b1d) (k 8 17 0x8da229f3548fa229d2644cb1c255924f932df13e12688a3edd4e9372469d6c9aa27c3e8dd5b5255451d479369d6484752e418f24747938b142167ac6885476a24f51d8a93ac928a93b552a232c948847df691a328eb1532b72328084752e955e5611c52527b194056e10a4a8daa6a3ab74cb047d84f4fafb4b44f5f69540467c65824e9aa13d4ba6e7da54912741f56115d754a9224ec95311224f93b1919689648b7275baa7020dbe399769f2749b8c84f937199689fadea727cc17d8639761fc8342dbe889969f1365d8fe6ca9dbabd27a8089697a8fb1ca707963a369f16e1f8a79fa3e5b7d865a222d174bd131c4901b6a04988f22a879b69c4b6b5293a246f89ed2ade126df4d90a246bd4ed1193a45baad)))
(br 158
(br 74
(k 8 19 0x196406ae971152b2bbaa6b6ce5454fc4ad5353d3babdbd2e430ab42c91dbd2f9325a6c8a79ba4dcb41fc91366b2bba153b4752f7b24657d1f1432dca765a1617d567dcfc4b4cb9fded2e5b1f62154f4fc5293a55a3c55e4d2e1fc7724d6e678429b28f048adca74750a9d9b2499fccfbd88524d2d3653b25cb727024d1f275393e23d2e659cc3fa6e918b747cb655ccc47daa4791f23d822ae8ea152d2af1f5b8d911f2d2153b2ad4e0d9a2b54994faec55d274b95a8b1524f97696891adca96094a14ac8a3ab09c44103a9f51f5482952b0460d0491648a925b4522a96ced1d2749f2dd2e324916e95a14a9140556df)
(br 53
(k 6 11 0x1fd5706cc8c8325afb5baec2b6668b1f7270a9274912f63226ead2ec9baf5ba2449d2a44c953235583eaa49164b7c5b9b24897a529372eafb20d5ac70ad315ba37d56cf)
(br 46 (br 125 (k 6 12 0x14a6098a4e8a55d9525695f53d5c8ea764ecb7a29254e65ac728aaca633f16e6388cd5c56d328edbd1e1325e94a6a95a8f15742ae6b7af86ea5ab731e9e286a725e7f27) (k 7 19 0x13932c93b7ca2c94a1a4aab9162b6b79398e304a96fc6498a0262a4a4c49f9bf1d4ed278ca8237cc523f3f9b88f91f571522a5be7d263394965a9714a4095225a2088327c8f354cb38a8298a94812dc609aa6fa444b53365aa4fa55c8f24ed532cdf8c89b29ca92764a13a4dadccb2a58ac909932cd95290a4086fa949b488cb37d7a4cc80a772724a659bf2d4e55a294b76498add)) (br 39 (k 7 15 0xb727cab15abb15ac71badf1be6a95a31a521cd1f272465b91564ccc9ca8aedb26458218e645a3d5f1ba4d90b4f33e4e4ec3fa9e67c9d9319c8b1cede2dc9f33c4316c658f64d9f685886971ce7e2dc5b365762dc8f9573932cd5998b717a52b04495ba2f5f6ad639193750116ea1a333127e96a2b6d1574b6b695a17271573b475be79) (br 32 (k 7 13 0x3ecc918e6fce46fcb45b91e6fc9c4e64664ccc94a3aacac2464fb988a1b3ab095b314eca1c7666262cb2628547d4f476723ecc98a831cbb929bf595b5392bf4f4c65a15a8f25a9d9fcb3a62a191edf33e4e79) (br 25 (k 7 14 0x8f93ebb28a8aa5adf18256b1c6fc9c918c7455923248155ccc4e56f3f933ab85b9aa7f17a8f1cccf938c12a4ab19f272f6a1ae621a473f1cd2e17a8f47c9727d76324bd17ac128685a7699ab58e37501123326669fa5b3125b9f0c999a7285a2b7725a8adb455c9d3b475be79) (br 18 (k 7 17 0x2b45694e6318f551456f98e96a4f2923e6f93ebb2322c8e25691923a9387d6c6b28c95ac1232311447131722464c54088fa76969b271144610e256b06e219e6fc9d3323f2da0899ceccb3660225adf4e4cb1baaaa5a3ea827dab66279) (br 11 (k 7 12 0x13313f5716e47c9c6e99255b7c2ddf664b1c4092229c9d294b2b0a6247460ae2a0c64c91bf313889d1360214a47b7d2532c9924448af5ba4e4cb355251016fa7265a4add13685aac4958e5b93efb5698a79) (k 8 19 0x7f1b4c747452902466b2a0a6e91931315925654132523c5a3a9dcccaca668ec5414a3298a772d13e4e58e99977450b76bd1e2dc8fb7afe1dc8f5fdbe67c9caca320fa290fa591293e9c453997192b582464dd40893b7c8fc947da3f39b886495649df67d2b4a1aaaddb086ed0cab465375543f93e63bee021c48133d8b9f2c22ca626292720295ce5456e8bb5bcdf4fd15aaa8211ece9c591194ad3755547d319693f2634549e325551f3166e47cbb25ac71475bd5f4e51ea7c9df7832bea7a3e4f99e5bd2d3989cd5d2d4b8238e691a728f5bd5f53ccf93919504ab4dcc94753b19255c9c6e9569bce498a832d6fd9c3f93e5588f25d1f27d76458559926ed152d455be274913049f2f49caa28aab58e3149b156a71f6959766395633a3c48cfa9891edf938df5649cc8c91aac5f63262b266687)))))))))
(br 74
(br 179 (k 7 14 0x1271cc324b650d1b57df69b8851ba8ccb491a4d115b8b7324dd439fc7da86808b724f112233946c3eeaa9ba332d3f9554dd01b7927afa5c55a469595a4ceaa48e0225d5f8ca3c406363987f999195da7c58d234ee72506ae99c7c39a66cf26e47a868f8dd5b51d182c4a232d8c93946d334b51f11196afb19aa92d2ad5a4ed1124e02df) (br 193 (k 6 12 0x1195858d2459d5b438a0288a32dd1458c9bb1d1f66eab44dd192c2b5beb1a466da8e95a1118ca9e95a4a7d1ac8f969574fd195152d475ba2b4b712e8f26f6f57d4f27df759) (br 200 (k 6 13 0x16d2b48cb746ec749ca223ed5ab6a32365795947dc55512224dac36d6758d3e9196e88db2c938e87dd54364b592a327d23d8d05d5495a853765b59) (br 207 (k 6 12 0x634915b47dab4dd1934d11f8c8816ec74236fb4dc49a5a88adcfe46c7322cbe3ec65c667e25ac14443fadd4f4fccb4b8b72b4cb4f85aa5cab46d9e1bb79232809f495a028cd548ca3a6ed0dbf59) (br 214 (k 6 13 0x4e5155b480d345a956ad2728cb7447e326ec742b49d4b4dd324d9a092d47519274dd2b522314d9308ad232a9314d988842cb54d474ad60860c44691dc933660359) (br 221 (k 7 15 0x24488a32dd28b4d2b49ca2b6d27299a373b2229d99f271ba8cc74458c1214b706edd58b7db1e9ba664b6bea73f84896a6ca5d1e2ed3e4cd1b67925554dd23b432873723a23e5b191ba6093a56c05bf59) (br 228 (k 6 10 0x19d5b4aaa034d232dd2caad24b1d14d4452daaada445ba5e48916496a164a5d4c15558950c6ec45258c93b3660359) (k 8 19 0x1011119298a8cac37d2459d24aaaa336d11544529aaa034d1015a9f655ab438a02889458cb744ed1f8c9f6205bb1d12d376aa375875cd232ad1e28add5b51da198a27d3f7d9196356d534dd4b47da6e21cfc2dca73f855a5d1e67c9c6095256c6c9d9373311e659cc5ba661fe4e398cb4b96c3f91e4faec5b54d374adaa979233552c86e8ef7557d334768618c551fd1edf19860c6480a867d98a9b13a56a3a5909d3664a628c93151d276328516da0925475924756d8cd84888ea96a3a4054d5553f4752d40922649b2dd278a71926e8bb4b9fc5f1969f2aa3eb7c8f438a1a469bad24473a3f8ad80b7c3ed7620d376f95264adc6f8fe45b3cd759))))))))
(br 53
(k 6 13 0x2ec8f49c5cdba648c955b7c0b641aed6e11e41adc4297aad4458e225615544d16b191645eb746590a96afa5eab456a2b016f89b2a493aad9e27c48c835687f5e8832b55264b7d0f59)
(br 172
(br 46
(k 7 16 0x7d9291262b25190a73f8be4793e244b7364c963bec489124f8c554a5c244894e55a62b742751d09a1c8c2d09f632466c2aa8ca4c48c92f11245121526ca2a651f48992832d36b5204892949d8092d31d611645ebed5a196a5324ad15a912045694a6cc449ca66a292256c05ba2dcad33d8a79)
(br 39 (k 7 15 0x1f45e9531909b3ed6e4793e5d97a54b15010917d956ad15a9d8ad364c996a72a2b74888c726e4a4e51126d8db6ac2aa89d182929f4658c89d4e4df32c8532465a72275bea52f4911334e5254e97b116e8dd1a449ecb2d2f46e8dd3ecab98ac239494b0c5442931586228aa4a9d5689d272889224eb746e9f6ad8089733d8a79) (br 32 (k 7 19 0x12d505016f94eab1825498b1913e244d96396efb25c54b24489b26498a9cb74364912d4c946501153253e87d2685948d374b434ad496bed5a08b314447d0948cc044d1d496a24d924525196b5325ba3652d8e892aa57a25d8a79) (br 25 (k 7 14 0x31c5b92e639fc65a7c55a3c5e9ba56a02df262214fab08b2aa85a97a7d196324445eb2d1222240a4aa2a749110248996b52f5ba2745ab06021642f93e0fea191f31245022dd0b2a4a2152a1cc429404d36525b7d2f55a25c6133d8a79) (br 18 (k 6 10 0x11919688a244e9b28ac955516aae93b0125a65a225eab42b662b8b02808a5244ad2f622dd12ec515f3f8c132e9e1563eaf4a91baad6f8ad32d3e87) (br 11 (k 7 15 0x55a9c8f31c5f15a65a7c5493a6095a808912f5ba64b7c52892cc4ca09d6f8f647a4a65cc44564a910915e8ca6c94a4ec451229452a4a6493a8124a9117b116e9314b42ae62392249d4552525a9d97afb5686ca743d996a5304ad8098a79) (br 67 (k 6 12 0x22cc712d364bdaf9fc1fd4e63dbc538fe63d3c31d33569969f0a75d8ce0c6ad27d0b26d8e8f1226087d2a57a0793eaa4bb2449d25abd449ba2acdd56a02df) (br 179 (k 6 10 0x25c64a168f26662a3b6f57c9ca5b4f0fe4b9769f05b938e64bb3c9ba22a0a72b6aaa8d8ad2628996a3adf) (k 8 19 0x9712e48d6e7f16a6e97a629194ea1664a3c98a669ba3a2b4cbaf88fbfa7c31d5a658978db3c57e62ad8b2a0ac295a6ea191e2f459496aa56955445254b5396e88eaab334b6322d49d294dd2b602df1ba98a024fe322f4d932c98cb6be11e3bb5ecbcc50150f0eb985f1fc8cb7ccf2d8a5304a94b88da7e7d15c594749fcc5439b8569fd4f23c9f7d8b725d8b830b725d7f3f97f25b8f4793742c65d7d7f4f89746d9e47480a33552338b25a80a369ca4e2ccc495a328f24e99a2b436f9730dd466aa2cb1647925989f68313f515ba5697b750bd92ada40573aaa2b5f131504c1afcb460c744bb1707d72028886e95a5722b5f28a8accd1da192546501c591151515495191bb01aa85b9ba569fd4f4fc9f7d98b9f)))))))))
(k 7 11 0x23d1f1fd6e4faec479967329e919062ddf6256b74793f1b0fb2ad4e2de9e1fcbdafade2ac6747c9c609565d88926cfe26efeaf93e0cb9cd5e3e972821575b23c7128a98a82838c891264bd6ea024b50147d5adf)))))))))
(br 142
(br 82
(br 110 (k 8 16 0x79324a2ac4612d25a529588b72fccbb887f4ce621435157ecb32522711695886fa0699cf59db8a3249f22c0883a56b160571126b212f659bf3f1973329f1b98dd42866f94354e5f3349eb2b482f4f265a0f59b28874be5a948bacc4a15c4979bf335a50349e7a85038aec8f1b2b711e65a0eab1055d99263ed44cd1f97ad434d3d49f42c0d1542414712fcc9192388c2496666234c8f2fcc958ce4988a14f4494a4d0a529e984c9224712c67218e89594792deb198e69a84b1a28cb163654ee662853b93d84b6a3218eb72f4ab2d542584b560502488cb244e299) (br 140 (k 7 14 0x2a29eb049f89581c1c29c4d285825b95b29d379793b27b4554497cb60ec714331d615b9435192d4be0ed318e2fda612eaeddcafaba7325e5f26d5b28b3b9f857d3e4394e63aec26ad35d64e660911b4b52567e99a8b8b5dc4cd455473a2dc964cd0d07818950e260a76bf4be5acb) (k 8 19 0x50d27649f62de6e326a2c12a260a04be982322d0b4cfb322c2a87053243eda6645c1afcde7234cfb4144da66215a737b88d34bed21155b9333729c4bc9f5b91b838f64cb4cbf0bf9b9f6c122a415395d9155963699b2c9e90758b26c232d071964dd3d83d8499bca841973926418f390d56e4c91e4e59664d85436d1322fcf260899a4ec16484f47d2f4f22dcd643962d31a6bf25e8290e5f922cb0cb5f8f2c1509c45b9765fa0a609920a7962a15bb4c408ab2dd4248b2cc11823e8cbbcb267a951968917a5f9b26486397e34d6b39408419961d192969963920a96db4429555109f29d925e98e9b2351220a8196e1e49b5e97646a5ad30bf2ec9240c8f4cd1bda9394cec2c9099d7c916492e5b97e9b89cafe5a28d2d4ce0acb388fb2043656e26d96364c921d1f390914cf6a711963ca14699818dadeb1aba99d854331)))
(br 72
(br 110 (br 88 (k 5 12 0x92b4d6d57d7e4493693b7c34e9a1a8ba92c1c4864e4da3c99) (br 90 (k 4 6 0x262c897490d34acc9499) (br 95 (k 4 10 0x2352d819166998ecb1ec225656f8f665aaca7) (br 83 (k 1 1 0x99) (k 6 19 0x131685be92a0e37d0723d92ab24c55b3d1b34c1a69f5eb2c9b25cd92549914d5e90aa124a50932c7))))) (br 140 (k 7 17 0x175a8af29e8fab70cb40cca2a93d428fa92aac234e23ea4abf1334b4aea6696cc4b71be97a875126ce209b38cf4949f4894293d5654549e4abd175a8b229ea4a95054762715ea4ab8a74a89965449d38a643893d42ae2a10652553bb88658d49527f6dba847eea9512a651f4ba2f4cb4ed035c64a24f2f4cad49ea4a1e4bf28cfa29cbd2ac9b26865a8c9b196a7388c921cb74a9653623ecf542c1) (k 8 15 0x6fd455982a42644f2bd274b48e2bc90a90b24648a2c1090af4c9388bd48571a690524e90b250a3ed3760a84b111f1969d942d0de592588c2950bd32d362f4b53f8613ecd330ab6a7a09a9eb24cb4d13d64a15420d94f56e206b725d4ec9274b78c24b5058190a57d2d5d44d0d6ba3224f96e3fc149d4ddbebd388a72ac850c94a50abd2849d0ba50ad4d93ecc42dc8d5a57e5596a13f98a3f5f5353d5649fda59250c7d2763ecc41f5925ede45a97a591c495699f64f438a62bcafab4b4c4bebe4eed2c927660a7afb818d3325373ee8a2e35f18263bee4f25)))
(br 67
(br 98 (k 7 14 0x10731ebe8cb27ca32845093e83af4b164883b25575f1314ad1fafafc63a768d8b14ae8a93a4249ee6dd0d328c97a2aba8a855a52a366cc732e721fcb12b34f0c95bcbc5ea7cbf8d85b9fd1f27e673713e9797e495074bd7a4985faf71e4a5374f50713e4997f39b28a3b9a761465d97f398fbec4968a2772f3066719) (br 96 (k 5 7 0x64a84ab27b374b463996838bb23cab6fc6464a329b919c5a3f25) (k 8 19 0x56c8f25b311a66591add50adc9f1ba658f245946ab2fcbb1122349c9e4899889f684931464dadce213319a886e9e4892653d9083fa5e4f97ed332ca6a7297a363c932c728c8f50af41a682a852523d6e5f9194844198ea15ea745ba540fb5392ab725ea16984f9bed33657a2629ea4a4a9bab7242df23d7e15b20d6e46a4ea12258eb11b23691a4090a1357a26e9d36458b6a5e8b728c8f2148d4ed846c88d276c37949c28ec2479976d5085b90a9d5e4388825093a46cc4fa0fe31c9d1f4bd4d8711751b3149d1216e3391e93a75794a8659be9b11f5d91b4b98e6fadc95c9dba0c69391ea12545b9be65a0e7d9e893a5a9d871a2a7adf26696cbc4ee5a9ec1e3240d4528b6914538bb3390bd215f63e8bbbc91e8fd8458a4e81e44274890ca42ac67281cc64ac9)))
(br 57
(k 8 16 0xa128c1023885a1a90ad927a9097ec923542b71ba67a643f91b4f89f5b9214c846b64995188b28d42bd0206a124ec242a4ab764a741e48132464e26624e6da27481326c2235124a86154489624818c8612064a13ab727d42b519216e9db249928c51bed379e8bd264b7284a38c88ca5e5fa9c95264a392b0425abb2dd922dcc728ccb34d424c89528d212856a285314644ccf45b9ad25142a35e8df4c4a129c24c9f6f94ec923ca32dcbb47ccf2f5621927dcf52d1464ac643ca85829b)
(br 52
(k 7 16 0x6e92ab53145e8b75085baa2b5284519425baf49d988c924ebd9e864cc48162ce464942324a15e9c40f29f2dca35e93a850e250a429918ab884e57f6d5c5594be63250a39e9275098ac104ad45311764aa7b2131ca3648a3508d2942c9559321e4a12ac9528d8a20a51cc4a11424cc856a2624e56950a8c4e46198aa30508532d12389429e933215e87d98b3d495829b)
(br 47
(k 8 17 0x17e23ccb55b2446b64204795b8b75184797e51c0d654eccb55b141e48932662322acadcc91746b2ac1caa2952724ac15021567925505309310d56d1976190ad432d3e5a96e479262fc7955838a427951af4a890290a645f9463ed379e863a9c97264ab28e3212eb7264ab62b049e92a1e4994f64227499b88c9a889eb26623245bb1502274e2314649ba62a4c67c7d2d146bd589192542c5f65596a8cb15829b)
(br 42
(k 8 13 0xc916aa12f4409926c842b24479e57a508cb2d47923d7e9f13e990f25f8856497a5093260aac629894e5616e8932346ca84ab9892f928388c29f2ac42a84993049646c314c18da5cb0b4c469264792e4cb1e9e3ed2b4f5253752d93adc4c942464fb4984e1c8ba408629c450a0c62a546cc96c610350a32bd254b50e2c5304960a1b5a8e408dc509827924b3f9da8c414a36486ea4ac95b92a4c8519034292a4cadd8a12ec531650b255641464cc4314844ca856a0b7908822dcd623546a10a35090a711155098a8ca657a2dc8f27c8b28cdf16e519bebb1bed32f44592e51b3d620c73cbecab23462a84b5324325464ac65829b)
(br 37
(k 8 18 0x1c91ab72ac2856e116a15594ec912527d6e53a74990414dd4291aa14956e519254e9254cb643c9126c94e308bf29ce290aa20f29f5b88b34c699e5564c82fce21d906c0a42792654628c8b22a7918542bd16e5e88b34d56112bf34d1951b1430992409422841a4c4dd248cb1a63f96f312249526ec5142dd9c8d9205712e844993312064ab50afb267a31df662a5a28c649beb528450d076798e6fd9632c104693a4aaec22a714a93ab72ad9219251adcab509321426392a90946b72ad8a41425b593c8c54494731484a15a850841248e246ccb44933211036584cb1d3f34e0e2daa18dc14508e264a8d7a14633c814ac645b8fe6394efb4b5829b)
(br 32
(br 77 (k 7 15 0xb72ac4687d2ad42c924255a5499081a8ab39e46b2549b9927dc856e2dd4621556c50ab44aa24c942b5090a0a35085423890a485324846b49512bd19e3d96e5586f96e51942c9146cf2f4c5b19454ccb51b469aef2e27c8f7dac464a4a0a39ba84b52c4ab62a5a12e5da8c64a56322acfb3267ac1) (k 8 16 0xc930460aac99192bd1b2142992248b5e85d37d6a2dc71648c5495822dcc927c4498250af45b982991425b84e40992ab1b8c93045593e4c96f6b157971564d183290bf306d62d8c132556adcfc4f9925e932204c9558dc1f6316a11eb5629822857a4c8b5b2e3cb4d6f06998f5365ab73f0d641ad71b18d6e1965ea5ad31fc8b40d56182a116a9f2f4991a6ab1bd3c2fcbd16a9f17a5091a608c530532304a155dac4f94267e84de33f1e17a5f92a6296a9f33c72264ba40871305933b1325e881558c137d6a264853054327))
(br 27 (k 8 14 0x7b23d3e67ad45a90aa128c99121649121297e3c81c4de7951927508934caf45097a25acf5191928532c1262908c2509823753217ec518c4e10b21184a13059234d02ab15d4e5158d9a646d5b575159f91b31ede156ada568dcbc699f6a324a376b66cd644a9ba6cc14ad9f65593ebf1ba2766262c86c6143592332f1433d1426eafc6ec864eb70956491548464a849d5b9320f23592a90add8a2dd463249092ac532d5609582985212856a11e389965b9332116e2ee0e284fb8dc142d54264a8d7a2dc9f2748b28cdf25abb13e262b52edbed312e519925b8c99da3e96b3c28d9ebd588952d4a11425ab143c92a5197b194b5829b) (br 22 (k 8 18 0x16f3928cdf12a5d18a712144094361097ab3316cc9497ace90a6462b045f85093a4f9accb1a66594c50a0c6398d6e27ca15e9253158234cfb375321423c93240b4d574f1464f91632481558bd30447afc69aac2ed169f7713d3797a4f93227c99b589f33c722e84d264633050220556214c164cec6e8c57da56142fb9e8994bc4c93adf8c8c1214bd3664b27119274c0aa290a55921ba3c8ca3dadca32ad424c85dc845d254a36289916e4ca856a0f6478d651842a11c490a657a28481095376068fa5a50b2496a3ecf13e679a645946c52f5625653d28450b152d12a5ec65829b) (br 17 (br 77 (k 7 17 0xa14fb242064b977051e4a350adcab29c90956952641e46b254649f65dc856e2dd4655b145193130a4250ad430aa2988478f665a245ba8471266424c5191c4a1828c951af44f9426496e37cd35d88f27d8a5e8971b4a367ac45084ba8c2da5632284954953d46492a7b459b91f7da5ac1) (k 8 18 0x2723162a96b4d6f2d655ab73f182628dd508b72f4c95ac6c5a93e55af30312f2fd216e98a9ea4b451ba908c228d02389b20f331544611c4895e92a2dc851c5924c83d932dd31c85509194949ba32c560d8c8aade1c4993060616c81aae7e63849a9c8b8d892925429052fdba17f0363ec28fdac29c9a55e5c2fca335a362d92695916559e44a97e60a43290c155cfec79f18a608accc4c1585924b53f45503c7af250e42132539572f60c951315ba33670955b9565ac14bf48492b06c78b15920b655c686afabaad9655c4d940e8a4e50737ea6a8855dac5b5ee7e40d3f46cb7a0745a7ddc5e8bd315320f2bd314b52fd3e4fc5e93e79518992845fb05a1182c9205573b1b2629325e921204c1559195b52531cdd4856a18eb73046ec6d4327)) (br 12 (k 7 13 0x1035bd6322c62c6c16e36b709e5fb1c558de3189a25cab9fb4c4ad254f5a6318e26087914240992d31827118e86a88a3494c18c8a362cec508c160d2a16a95264ba3589dc654f494fb978811e471304a15fa42264bd2867b27) (br 77 (k 8 16 0x8d274955d8955b89555b246491a3587b2428ab246b5b8b71ecd33c94655a8499242545314856e4844656e795087948495558b751b145184ac14c2908cb264d327d42b50b750aa2989613753125a892721fc6aa11c499909314647118e4593a5aa860a13f6791ea126546bd2625084f9126eb7cab29c8f28d92284dd5b91f4ed2d34d7612e93a851f13998cb59e11651b3d7a1469733c9f23d8ab10c94dcab9e879508fb2aca12d58a19e50a7a792065da8c958ca5ac1) (k 8 14 0x15b182afaa262c0c198b7b58c71b0c52d4bfb58bf318b72d4bf2ae7ed30ba2797ec72ba5097a34e72b7a5a81d141ac8b2aed6cba529fd8c5a97e629462852b60850ad4c1678c1315322363fa9c9918f3ca8c50a7c5198250e842fcdf1ed461e4a32fd3f6b0a182ace90a7a5fd1cc95e931484612849930460e84811251eab66097ec955cec485ba3156d254dd7da5634c60a7297bee7a2849e92ac12652f13adf8c88113a715c455b064b27)))))))))))))))
(br 147
(br 82
(br 95 (k 8 19 0x10114281cf463c6488b744b50337b1ab09314f5435cd234b5be1f76d6459224d8e2ac8dcb503272a1c45ba37c6f9926ecac2b4b2a1942bb2871b0a14b5aa63bef7a3720225664a826ed5d5b48d7340e7a2073d94881b54c14be328893d4ae2a0afd5d4795a5eb9a0655eb73d3ec88a8f1996e8c7d8add75154b460c6497ac33dc59014e52d464da3745467b1544519ba91b2b5073b13b5691e889315fd3d969118c92d082ba90696c444badc95a5a9e906baab450e3655a3dba464ad4c5012628ca7b75097318f65b8ac6d6a9ac376624ec8da8f3150d2b88a7a4b511157585394392efb0912d5425e9ec2c6da50b464a9bb1b5b9194c53d6a92b50dbed3) (br 99 (k 7 15 0x6e94f3156d01464505195b6eaa2d0d331575b85b95a799c84e54e7d404ad136a123d821e5be37d5b42d3b27cf4568ae9989fbecdd1f685a66b725a69ce67a6b2022b5397da32998a126739304df9ea1c50d31a08dd456e6af91a5a943648bb4ee32316ada773d53e5a50da72f096a84a7226623ec4466297cb55a2845f29cc1142ad9ea02b1) (k 8 16 0x132509b23ed2d609625a95d4b4b52b5aa0a19e9434be32c164a9c3567a4a8632acd6588b137860992792de42a772f2554e14e4746c355fcfb1ac2b2a78d9bd2f43aec0fb50e5e0f931464dd37aecb12d54ed304a90ec12b4b12d4bd2154e4da3c4e46f9e90e5892d9792d2d42ec7f43901978a9264792867add5e92a29c41a7e97a7a7d262959f6a18d6388fadd4644665aa1a542787e9fa85a61f6509a68c95f96a1c478a12a4d94b67a6b15a509e44e5567d96a285a696a332f119819428891996a55aa10e85cf46d2355d4b4d92c582b71628aa52304c937495142bb246969bab70fad39e84f57add22cd323cab958dd5cd411a75916e6a88326da73d4bcb198a02df)))
(br 77
(br 144 (k 6 13 0x2dcdf454d518e699428adcc50672504ad6fa9b6527e9491e2467da3d4f4fd762e67da468f2474f638fe232a0cfd4f1fd4e67af429cfe464c79f99e17660c65bf3b055c968269a4711) (k 8 17 0x1765b95a60b7c9729d5b11f4f29efb11e6f82fd3c919f68f37d8e183253ed01a28fe4066616a49a5a24d2540d8a60adcd32028c9ba69a5acf2628aa5ac93c8a72dc932f4cf2e82858a99adcbd33cd7591ba918a195aacd059f57d2d9289d234dd5b52d8ca022ddf640d114b7221f6c92644456e3fb14d33544b90669b3f065b52d19e6fd0d4f29e8cbeece950c93545ea0696d158d18a609b45da07332456e3547925a6aa76c9539a62853b28691af493324b9a16b7a66adafe3ecdd56d23a78a1af86b9f8bd2f90b5fd5b96add8e13342e82649a68ca84a1a4c69af52d4ed9e374ab504d332469a4c5dcecadcb5bf3d096942b70bb25d332d4915b9568f649821f660add8a698d32dc64d7d2d305be2f4a1324a2942418da9ecb59eb1))
(br 62
(br 72 (k 8 18 0x88cc4a115afb50c4c8c92f4a92e95a6a8ad15679928796f8a733c9f3d182569ba50cad354df9ed9c2f4b2bb8a734cdf37886639ba304b52f4a92b4ba2dc64aac4a29c9d284a92f49337cd30d37d8f68d8b242adc5b9beab1986aa9cdf23c378b26390ab72ac8223cdf1f63790ab7276c727cbc639ac63992505aa37da66ec84324a12a4851656e3256a29cb525ab760a544acab5392a9290606d485f6bcc944bf1636cc46acf488a4b19c6911354538e2419bf7246437c97460ab1ddbe479beee1ecab218aca6253ab5192c98e445babf) (k 8 14 0x324d52b43fb04aca5e4bc4f1bcce0fb649826324cfe324d981adc17ca93050323d6eab07da372f1334e91a4c9bd6e5597a62b4c48c896496e568ab48c45b257a0f242af49922c8f6e9aa2acb2a722ea46b769b7c1b2b7304ad2a58a6a83faad920deb72acc569a5c1ba6cadcc520d3a3054e22cd35e8833147b23c1fd8247b246f982628feab2624aa3220adc3656e3d91edd548df3546f14e59568a71bc951c542bf085add1b37cc165d4227a90add2e5f86c92650add3a284bd0f697a655ac7))
(br 57
(br 72 (k 8 18 0x60b24dd2d4ad0448956ca228f64ac4990de51c810fe46836919bdaa6e8a9648ad588b12d4c1284d53dafc93182418935f9329707b3557e4bb4c276ad2d4c92c45e962931ed7edf16a1bea1a5ead24cb55e8b54c823e4a889be895b53d2b50120d62c70df9ea624449edcdba287012b3254f45663731a0847c95670ae56907319689925ca72a632cf202a1a4a4c52518f19324a6cb4a1c8eb60f29eee48ce8c6ae34852c65613f56cc54308598a84a0a8a8ac043248323cad5897ea1c963628616b7) (br 99 (k 5 10 0x1be8890a60a8458a64972ec478fe4c4fb4692e4cab4979be5d8f635a16b7) (k 8 19 0x99464429523f9f68ca9ca12748b16ed52c44ad1b479aa2672b14292c6d6ec91324654ec124c998fb97a363d86e906919328f1326f1fd6ebb1765884ad4e4f14e6f1dd6ed3041a669d264ad5d859f02a12b56edf14e4a942325f69592f8c8b723ca92874224a326b681a467dd142edaa6091b2ed1e3d898a4b1b1ed6ed9131c086e4acc6949f65d9febe1233ed03afd14818827f486ea274b71aa5bab4608f65ba9cda141c1a4692c6d2b2ec6b4ed06bf08d89328656bf1bd6e97)))
(br 52
(br 67 (k 8 14 0x91aacd52642329ea848f55b2480b049314223ca1648670794e9fc478de3faed8a324c525a64c95016c82c8de3690afb4b5196a90160adc2546fa5ea15b8ab649165d92662b4c20d6e5595a2b4832557660a5c0f2ad3243d8a645b14c15597a24493254c134d6e4b91112ad51266aab48f11ec54e86295b8d0ad988d64798add11e5698255ddd521773070247d7c69b1542bf17a5d98223685a856e4992e2dca1304bb4c8a127aada9e48e0256d3d485f6b723448e7a97a655ac7) (k 7 16 0x6eaac891dc8f22c9325c56942cf31c4b98e67cf4305113554233cc7569ba790c724d5a2a4c922d1e449746a9166c9a62b5264b98e6b0d53256e5696a950935699215a514853b5596e5a88d5349dab4dd16e24d5a4ed562bba85edd742304a1126ad3685e9a67b22cc91573058d5dcdd3f9be5ec5b40d1e3d916abaf88f08f5592e6b16506bf))
(br 47
(br 72 (k 8 16 0x2373f18d291aa6996a162df162569a67b152713557e4b8b133d8e6b1565a86ca55911c48964a462d4bd31d6d2374f6e8dd2d55b48e020e244b26563049729cb731e3221c6b25491a026eac521bca3c5b97e2fcdf24cd329c6fb1d162b47b37cd50b237a9eb7558aca7a5fcb45f98f230862c90a63c66b6232b717f11354df958a6b229fafc9fe0c4990b7519e69a8264a9a9fd64a2cbe37312024aa7a27a90aad2f25490df59112f876e90115a80ddc5e97edd31e8215b3d2b731404dd266465dc4cb748531e334317e215aa16244a9cbf2f5b212ab716e42a9c976986990644a02b1264b52f4b7639bafb) (k 7 17 0x256a7a329eafcc71264b9564e8df2a49d5f9aa34c932dc3f916a75e8a722483648b1324b725d8f3128a324c798931c086098e631a863238bf2acc72f4d629cc7cb8d331cc194de41a6a93249d5b869add624597a499562dc4eb557e4b93263bec1b2589347927a8ca63295b89722d7e6989d2b58ec50ad6395249a06339be5594e8f))
(br 42
(br 67 (k 8 17 0xdd55af49915691b0450b24931566a9be609926e8ee4a98a083988dd2c65680e04634f5422a4852aca115650b645db1491354c113c7d98296c0d1eb71315d8dd254a15bb4c2348b20d5a6284691ead5e992106ab498c95d92a11e21a44c134d6e22c5d9a6489175f304568e23d96e609b4c558856cc45b9b256bec5da3c6b12ba115664a0cc55483191647d7c69b1542bf0b7629ba60992558b12a4a12b4c1374c9354bb5f817adcd3278952846b37a5c2dcbf30542285325d87f4bc918fe97982bd2655a25ea7db57f2475b25a6999325404adbed62c7) (k 7 14 0x11937467992a1224950ad2acb1679826a9b28f0ad4b4c92159e58a4c679aa64a5c338de3b92ed32b213cb5978ad908ba3252a58adc304b55096e4bc97adccf568ad4c836a24ad58b1c2e97a6e9824c4dd464305624b8935696e558af1619e49ab4a12acb73687f16c531bc5b91a5e9aa55895289ec558962acd53da2cd3af8ad324b52a49717a8f12e6b16506bf))
(br 37
(br 72 (k 8 19 0x32240b24d5304b5156358c13d82da3cdf418bd45b3c2159e9334c11e5696a50af4de3a867ab4a1254f64083fab49d2850e2d51a1748d08b5696a2b16a50a4a411b5aa648a91fcad14c50b7c4ab54c15585696526bf2224496a252d55f95a4289322d824ca9c4689a3695a3252d3ec37b4c7d99e9e12a56e3459214ba34c4049537b1b414b4679bf19b29a324a5692b8d0ee5097a6f5aadc2857a6096a2856e1fcc11f6b733d5a53932c7) (br 152 (k 7 12 0xbd374d30a96a91ec911e649566aafc538c5594612b6d94e8bd3ecbf354c51c55a23cbf2b4834cd526045f97a7923d42b708f558a92857e3555a274ad5d8a15bb7c2857a5d8ada856e11a38942b72055ac7) (k 8 15 0x116bf37d2f16e7f2cf8d1b4a6c8480b64c70d514d922b420b547b5f8bb17690afd1e27a95a8ea0a5b4f2ae6ca433913a4a8db655b86b302cba848f6f850cf52f2fd8e31a6e97640c6737c492751f571115d9172127a4eb649ea5e5fb1c336d08f648c5364834cd6e2dda62ecd317669b64491fd2114fabb1a90dd4835f847cad674847f4cdbe10b50adc930a15bab58e2fcd3142df3242d8fec6a4256e666cadc5090264b1c835908f5e93a6a8c123d4e498a769860a9c9d2f5764c85fa3c675592559d3d4652b12ba0abe7da5b4f2daad9ba80d9492a7a7da57395b86b17a649828f24cab264b716ea16f880a858f45)))
(br 32
(br 72 (k 8 17 0x15a389424a8f63f897418929429ea632d32519478b137516cf21c13196ac59e6c9111c492b05926aa9c6496a5eb4c284853042b46bdbaf55669b7c5088f30562649aa1ac8322d9e2c4d52f46eaa4a13d8539ba471771655a268ea6e9fc40a34a955afc17e69c953d13196a2501588ad4657a649323ed0b22d4e2f4ad5a942c717a1ec28a42ab5f96a4f4ab25592194771c5430f6bf255a6262a1a2ab6ab4954f6461aa60993032b4c721456af5f64c53d5088517aab1ecfb4ae32b7) (br 152 (k 6 12 0xa11a61f91627856a36bb378908e2c93fa9c6a8bb19d9262a3c5b9aa40d1e50afc5490a45962569425bb7c6c9a65d9aa649569716e285626494f2fd2ec7) (k 8 18 0xfe63a24c530453a54971ba990d95b8c564aa49e9baa12c49ec8c509a6142b723d8a4b5822858e2a46ea84a75e9615e51118a6ec9501588b746cdf24ac164d6425632a7a7a629196e8992a4b1928c12c6022728acf45392a6ec6431d1e484b17d8a92c4ad62c9458c06b3bd156589033656e5f4b72e96150521465928891944646364a134cc5304c71425398ebd2366f96160b2480a46b99f6b1acea45897b4e56e2e325485194e59288a4629a9d8b144b22a7a732516260c0429d7a6496f19ace545d8c9264970c98197ab731df622c9925c4c96e6365cc73582fd77252234f4ad3d12e7965d8a53ccbcad194f54219262aec4f40cdf19c6f9926c98aa931d1f6d1ba34c9da72fb1325e953414b46294e7d932dd92925283114552d9594556d2b54ca2abb514b45fa434717e6fcec9dcbe321aa589828d1b4bd3760381)))
(br 72 (br 99 (k 7 12 0x96ab4479123048f508892856a21c8f22c6b56af45f97a4b93a5ab2490982439115696a9925aaf84d7d8974f437becbf2b641c8d5a4c57356d4f48d433ec5fab51248cfb80ac44bc561d9421632d284bd7d9a6299261b28f3da16b7) (br 95 (k 8 17 0xb2bc8e33d2247da47010fb48e0229ce33117a5b92a6092e5ac643d87b55b7415a549ec6790e6b2acd35e8bd49519224711ecc12b5264953d4667646525256adcc6221657709e219166f50dd42f6023891240471989ba5b44d254a12f52525691aca9dcf49db76eba10b129ca1246ab1ac7b2387b3891a2ad6e2dcd5699b43ed0e9592e142d1b54971a350952df374b134cf63eca123cd31ed160debb9fcdd24a8cc0c5e942df55d7c80a7a25e321be569e5812373f1bf299887b37cd620637adc711fd1e83) (k 8 17 0x4bc870874854244b2479254b12d4d514256a4a80b046c88f2547112aa1648ad266a11429520247a4a4aaadaab7050aacc96f9b293056942d55b9625a895284ab649ba971f63892a50a02095224716c94288a3c3788658adc53cb19ea4ac1648ad304b56aa9c2332f484772c4952856e0de50adcbd4392e142bd264ab254b11424aad4b76fb4c5664a9e9424a9254f490a237d6e8b6a02794844bd215a9ac95a085ba4b3d28692c8422eb655a772f1ac958c8a734cab2628c93192a7a97a0c224dd589424aa7a97e84b39b65acf))) (br 152 (k 8 19 0x56a36388f6bd24cb1354d3088a5a8daeca96ab24568d6388ee62a66418274b15d9a6509bebe17627a0669a9ca120cc59786c952bd152d53246b1c4a14ccc53fadc628559527db64b12742229d539564096254b24969f6d515ac55d89e3760633a3c478628d66ca3c569029d5b9922b56270d810d68f5088b4991bcbb1cb3a3631483a78bb2acfe9717648cc5106bd24cab568a12acf623695b4c2c8b12f4e2569b45491a8312e94b156e31ca92ed03478449b29d2be7da5aad2f4a16aafc11ec92c4ad354d3558509fd4513a3b9b4835f88b1aab297a42a74ad5d8a15b98edf) (br 162 (k 8 16 0x2026486e9928f92d7c638c55e64a95d0431d1e2dcc7a78a13157e97bec6ecb4608bf2ec9729cc7bd911304dfb2c64305118ca9e4e67b231bab086e992a0a5a3773a8f1611c682c517e90a5efb5e64a504fb4b656254c55e4dd2bf619e8a1354558dabf2c4c7306021aabf13c35ace50b7e320510137488a84d3314c9496be14223606b7325591032f56ea6a3697a4b7d12e9de1df64952b406824965a1424c92e5594e63dec609aa88d963217a60a231953c284d99ccf6462d) (br 192 (k 6 11 0x4650149492b141bb612837918b912264a4952d4bd3b8c8c5374df2be8cd5c7f9593b20e02272c53750128296c969f59) (br 172 (k 8 17 0x591accb98ea115b4aefe2ad2131dbec7a3d2f0c7aba5efb29a97a3692a2231d5a60d3cd4a9ed690316c85a06d9216c7478d9b38b71b242a3cc77d92b46463a3d435f13d51eb695a1630521364c710b9ea568cd7d42358d94846bce9015b52b115a0d7d535454f24ab0cf6f3b716e97a3631d8255cc7485be496da0b66c98e8f59c5ebec478c6a1afe841069d9137992a568cdd45d8c9539a64b98e572722ed9723c478664a2ec8f9e9411fe564955d4f632c514ead823958c780ccc56d794794f4bdf627757364c79ea5637e3232416d1e324d37d943570bb40d1e509f6d912e50b1ebe42d9d4ad01256a12bea7a7b79db8ca97ac9374284bd649ba5b3652131f422028cd5d21232c7ba8c725c50b7c8f2b85bafc4f1bc31e4a95a3d8a2033d56d2b4666605) (k 6 10 0x5b92e638bd1b57efb1f7791326b0b76c9aa36467648831b57e6f9114652d63a3ccba7a1b2a947a8431cbf5db2e4ad1ec5)))))))))))))))
(br 82
(br 157
(br 140 (k 7 14 0xcb34cc72fc69952b1adf370dd659aa60cac5d9a66393d2fb5e37b1e5ecc7355631826a9bb572a57e153aa942b3d8c40d5e5e28cc1356df2d0bd236aa354bf4be5a41e0b3f17a6a992558379a69f31d76264d525ebac44c118291b1ede1925aa7d53331a66a86ec44d55f98303) (br 133 (k 6 14 0x1bf45554894fd03254ad5446ea6eaaa572d17f1be9793f571aad35ee5a81cf4568c7324a13067a606db1516d2f52d508b1364bd354c156ce44e53d6597a5898301) (br 105 (br 158 (k 5 8 0x2a33340c40ae26a92f37d4335543150cb1badf1fe67311be0e2cbab8df429462165e285ab2d) (k 8 19 0x6fa9e5da5e871769f31c9b6592f4e51128cd525acb1657e27e99d752d414576e696a0b6d13f4e60a7ded512574b28db6d4b5422fc97db4a121c7f25d061575d5056d1632d3ed055391b58d514b66f310245be64af55d4b59640e6e4e511356da21d2f2569b8dabf2c5435527296a545fa6eb789fa5a99cc5434dd9628f394bc59eae5a92299cc52b4ddbe4e51b131c1a672f4152d4292f307554ad3725f4388932dd)) (br 161 (k 7 13 0x46c568bf47dba82965aace49cd4482c047d8a7d9636a893781a5e3753982cc48198b1b4998dc442ed575e597b0ab655672a8a2232cb130603452462fcd53060663cf419688982ad1be639f489256aa5050355e7a2f60315) (br 168 (k 7 19 0x5e52b12f8aa7288c7cbc912c6a5a05d5be65a2241afe2a9ca0b1f4ad3726d5b5558431cc996899a0655cdf96a2a7d2c235a56f220f792c9792f2ad16561aa863c563f3d17e64ae64e4d5968df3564637cb22357348c63c14cb26d5a17ec717e8d3543565ac95cc9ca6723388c74bcd55866f311aa5a97a608cb37d7f01) (br 84 (k 7 16 0x254a324c5d982870bb28c936f956771fc6a9965da7c20a4ab2cab28d925896a6a9829708f9f6629ea0210e9bc6d0307b18d2e43956df6eafc4a89f6e9b2225aa65851a7ac9354b14b83ecc53d4045d5be4de36dd5f90160f04649ba6a9962d4c908998a6e9ed746aeac8d6f86595651b24b12d4d54b982444c1584b147cdd5fecc17f313e8d9809014a86f90a65cc49cc05054f52d6ee9432d3e3757f97) (k 8 18 0x13faecc555405031378dc4488d149894232cbf569ab2d0cb31e2256a031516a32cdd0dedf5d8b56a8a1585016097a28b051beb0a0ea2a5b3d28d8e1054f58ead18e32dbe6eaec51ad4ab2c451af4b0a728899651b245ab56da27e8fa5c5a97a609fc5a9626a82da1c6f5d982df1be65a7cb0a629c92d515614ce7a51b1f9e13d63ab44f58ebb3544f576c92ac51af4b125a918a32c505989052c66e809159ea3f7be08989429eb24dd14643af683a369994e4fb2c51af44b9be53b044c44b24e0a43946c7d9851993314146e92a611056e92a7527515404b11828aa073dd283fa9c5d96a9f26e439f651b1f2e9b)))))))
(br 138
(k 0 0 0x0)
(br 167
(br 152 (br 175 (k 6 10 0x1455755128697ac26a97b4f59751e72a8b4c47eba82a8b631a683ac72d1655752d5f8cd92d235acb1b3ab22bb2956e5f1b) (br 161 (k 5 9 0x57481cf4fb2ca4e67a2bb759b51481a7ea2c14ae91ba2c8d41) (k 8 19 0x15920e6acf5052c42c4bf8da7e638971cc9e95b8290e58b1c43962bb46ef6b7082a6ecb082428e2c916e8db74d5bdaa40c996c0c81d5caea1440eae91dd53f46d616584b482ba9069bb2e729789b94e7d2844b766718388d2a481282b9aca969c49ea5aa11474f6729fa3696b756e1f691cf52f6a89e90481354a29459ea5ab29c46590a9693a6aa278225a8dadd2f3572ed30cb41cd591aaa9b8b5b2cad354b1c1e5a2d6aed8e7213d82a5acb25e3eb24d981a7f51))) (k 7 12 0x1112532d5e495a5abc962a110550962890afcb53960922b89624e57948c60cb5433d0bd2af394bc97d748d44543611036591b31e5e95a4611f8320e9bd1e724e57948e7a2c6525058196b746ca0a88888c6d5717f0331e5e9ea7e40d119b9579588da7ecb55e5301))
(br 172
(br 152 (br 150 (k 7 13 0x854dc27ecb42d5ca3062589ba137afdad5142b7c19664e750ad8c1d1b1be5b459134dd1f46993ebfa3aaa51d539b8dda0c442e97a2d4bd31cbf324d93e9052c49a0df69a24b234cb716a9b1962c5a79950855d916f96f3d594d9664b16ece458c55af8cbd28b71966ce96f6162b7b68cba888db1c3793e9fb2c63afd1a1e469444dd2dcbb284b12f536ad) (br 141 (k 6 10 0x1372e76d09b568ba4ee944e6dab509dd2d049b9a78d05d5a992a088d508a15055b5d2bebd97b6971a2df395d48db688d57d5b55) (br 129 (k 6 13 0x14369551465013747d9926e8cb3ee6e545858c8ddb2a0aaaa14215ba50ec46e951ae8ddb2901376ab7516e5191e32cc9142bd2c4b76f8b12dd7e97ce46ea329baab11) (k 8 18 0x5553d2eb5d2b4aeaeaaab2ca1eacb5aeaa1d9441eba97a7ad920250ca354d2b147ab658a30695ba5ec72f6d358ee62fca30a15b4bd5bb1c5e90a63a0e51b4ca1b2eca5ec6eb1ca3888b6dbd3d595b3391055d716bdad67d85aebe7dcf4d2b0a6eb2b055967232d7b3ec9e93d3759582acb392f895d7ca934d0eb1d5cafa6ead864c14ad9cd44569a55c6725cec2694ad54519e298f5876a2be91a6f710fa8895a6eaad19ae8aed5d113f941808b5cdd2318f19374285a68ccf73a62d6f59ccea33735ef2a4df1a26edf4047f23cb5a22b0d7d8fc28cb2b4ddba94126ea0d0d230fec3ae665ded51085446ba638febaaa247b1f19b2865a72dd2b469a32675b1197392b4a1d2b6b3d09d6ee54cee14ceaaf8d82857d968ce749edcd8f2f68cd96ab33)))) (k 7 14 0x256abacb394444e48950d795ea5b5512d60847af26cb0505a8962488ceaca5ed0bd0962b8ce52d10b96b05433d0aea8699b2d5741c96aaec76092d1f48d2755d88aea2f48db0c649c9b2a8a32608cb364c15867a4451a4ec0448c80c652fba84bcf3012c6c21be5b91ea11965fc045ba0e47ac672dd))
(br 177
(br 152 (k 8 15 0x192639c5011f45d9565aa2460d8e5e9be6aab420f4125b5351edec78c913996aeca31e5be5763f67044a8d925396e2228da3543142b763846a248329c46a844fd6e6fb75670a79f93f8369ac4a192d56aaa4f84ec6c975b92d26f1f285aa5454328d1963850b551b649734dd2d1015b901a890154d55be14efb4ac4ded695976df25a41a6ea3355a6bf1ad2a4d3aa9ab56d6b9fa865756da88b7545438195f4e5578d8a0db455cdc889abb7b0694d7d432bf51a2cbcaa850db4ad5558d4cd5117b4520eabcb539638bb31c5ea149caaaad6e824506bd6349ccb426ce28c8fab0db4dd698508e2df21444a8d9305) (k 7 15 0xbcc14d963d5744496a222c5114b543550b1245711b25fd866e9fa5e4e5613658f596664e6564dd2b3ee8294858e765add0d94458e142b56a903594932857e60c048896f27ece354c150d615f929baa0b19))
(br 182
(br 162 (br 77 (k 6 14 0x11b4e537098a32808fa796597a818b59c4df96cf498aaa8c91280a8c5596e9513765a068da4696c145d96eb1) (br 67 (k 8 16 0x50acf373ed0755417ac950465a068d38889269614e567354fa1bcbd234b1509395857540d376ecc4b095f48e633d2468d92f46d2b4dcd9606c225f61ce898a0671224a1ba8c72ed330513d41d3723683cc7624c498b733d635ab2d0b11d5650c72c51a5e93a891345e91aa1177b3946c1a5e379f662b092a4be0f110d5ab937b089bafd5b5d567888b72ee0f192367da06a9a0e444d598a7a9c88cb2ca124e5701) (br 57 (k 8 17 0x11b4ac2ba7198a024492b8d25e203812338f4445a9ed843c89e206d5125615f9464a9bc3c95d38941248d9606c29c932dd17e82a5ec717623d92639b251ac47da168da7228f1b42cfb9b91b42cfb5be5e0cb446be7d95fb2cc463d11b2afa82cdc88cbe86284bd4b511918df5f5235bd2f95e7c37f0ecbb5e4f52d9f94756f1e5d57d48d83b78df63d6fb38b0dad8f59d6f9794746ca3e0d6b26f672cabed0cbea472b12db5cbc97a576fcff6c4a93d58993675614457e257612660a283314f5194aeea1f6bea5b6b63d5f9797bb39435f5714bd654dc91cfcb0b1ec1d1c2863685a46405115957da1b2e7da0ed1d7c95d9f3fc726288a8682aeab39624a9759e8afd0e723559d46c8cc465a25adf5be565bd2b50d6711180d565f8b1434065e46e22ada822ab314167e4c67a50e7228c994f66e8c911918bf28d1b23e5777) (br 47 (k 8 18 0x4fd3d5d5054bc5fa0a97ad4ba98d979756ea730325a829929588d6586f584c72c51226841afd2f414fa5d52f2c4994e52d6e9054b4baac24cb744d2c2a89aa4c9f67a35507585118c8b5256bf2c4c7808dd34cd9324b14ae7cc1a5e4649a4bd014656a4bd398185f962baa5e8289a414fa5d5bb3158482a5a5d561265ba26961264fb3d25497a57012567dc673fc727a978b12549a2c52f5a8d5445398187dc8c9faaf1b42c9fdec7dd4d2b2bea9d0f3fb3202256cb262bd3650382931134dd465019e9513753d4065e575034e52f206d5444adb7d7e36562222bf2c52b77) (k 8 19 0x1553ee62356329e93f918dd554fb4f65a1ec8f354df95afc8398e594754053d1ba9d3257e176bf41d6f27ece791114b51a5bd4ea1cbc31d9d3892bb0933052068d9165da5455d0746d2f20b6117a4e9bb75146d59892f9e94341d3d5be7228495888dd1f5792753d4e51b80937859074dd238c85dafe5615f2256538905b09ab3125e8dc451917598cf4b09326aa228ca7b372de9ea17390df4fd7e4c5519e97182c8c5fadf2b2586a8974fc771bcab65946bf23c3f92e4c54647b7d070c6c7176419f68d91651a7c4c8e218ecb354df23d7e23cd6464894ad462ed2a4b078711ac7911e44a8c95103658b6559767dafd2b202268e22847136aba2d4bf31cfa4c4a14657a12e4f916cb0c62d8eedf23c996e8dc4777))))) (k 8 17 0x5942cb875ed6f9ed1c959f75509caeb3dafa82a3943b2aaa41d434bd6135581a98df50cd51966ce2c9badcfca192f20e97d4cc1af343316aa9b35b9fd7469575604afd7555c5857e7ab2d0d239c9434e6ee2cb2b5cd2343d5c82a329bab6aa8c95552b9cd44ab84922555ae901a8850f635d5ed6f27a8c9f66c60b570cb1ec9b82a3351105a8abaa0dd4e22aaa8a0aabb2c4db74d95694151d3788937544b5d5673033329b8a3a0bb12b7164d8fb6760e17e4d9476b21daa2b656e2c5455a873162b60b9d04d2b67ab3b56ae48d032beb7acac1cae7209b5b9923cd9c308ea448de63afc31d574e722c1aceb188cb45cd2f57d375567eab8ad25e57d7ebad7682555619c98356d67a18b52c457d5555f3e43afd67b294155e5b1b))
(br 187
(br 162 (br 110 (k 7 15 0x1924bd0e8590541d2f59c8cdd4e221d0729c924a5792bea1a5f31604a1ce95b4ad33b0850b4c9b50e72cb46c4392a5897e8f1565faae81818c87bdafcbb65d52468c74d85ea7cab9225ed5507a1889244b1285a685b7c5e87921d2f6396a99) (k 8 19 0x2fca0b0305575852357d5e4828e2222488bf548aa4db2c8f2844173a7128d7a1351a26eaab4c5e91aa91f4aaa6e3ed471a2fcb159c9bcbebb311573ed9282882926b89c52915f3ed925e60aaacc44c9aa6cd4464b04fa50c5ea6c29e62d32730b50cf42c2cb23d11354c15faea4cece17a46b2d0782865a0e6acc4abd467b19065ad60a284931335be32cb3667a364d5305115f51a3653b01095922cb24c8caa357182d99eb1a465115851a95)) (k 8 16 0x1571719e8df65ca767d6f4debb531a72b2e2b2b0aba93d65d754060b430aeae25c6733d6350527355a985e565d2cf575416873f27eae88ccf6a6c6ab7511515757e58ace5465e546ea17ed327256d4519aa8c695b514e60b030df1a6a8a32871ac649568ca0256a8e7a2a2af863b2e333dae86f8ff3d1bf65b3901588406ea9c95a3e91a4ed4571674dd0abd4541bae3456a72a0ae33d82cccc68ad635622c6ba556ce31aaba52d32a65f1b))
(br 192
(br 152 (br 77 (k 4 7 0x6d0fa80a8c9faa29ca064e65b051468096eb1) (br 67 (k 6 13 0x25eaddd59d4dc585752857a46961ae8894071a5d5616ed155117baba5697acead8b3d555b5955d9b975a0c6caaaca34258d55655d5bb390c728f9f6448dd9e22429aa31e728394658a0b2d) (k 8 19 0x13f40d2d17a4e8b19689a890835f8c99792d829f5010df2dd7e58b745ea5a15264afcaacbc40c14fa2349d1aa3d91ebf1aca32c512272bd4b5426360211bbaac2889439cafd056e8324816457eb3a5e829f45fa5e58a242febab296282a5aa14045fa0adde39cc444d54b4ce9bac6903aea5b9f173cfd549caab915f846ebab2aaabfba88dafece4e4dd6349ccb60a2068dd74a8e365e4b236d59399fa061bb11585393546aa0ca74073e0dd29d01cfc44d5e486ea73654b4c1d54c1a0d01dd90328ea2b1aaea5b9fd6939c894540caace52d82882b74bd2375dba89cb75576355d20b2d27239c0d1bb385d992dd22501589556365f8b))) (k 6 11 0x12f6765a8890b255b52c673550fa3549bc45615f92a2ed57505294aece276ea4ae0b192ea55672414954c95f2d6a3acb39466c2dd2ce94a3282911469394ad3a4dc5f9624cca5bb01))
(br 197
(br 152 (br 151 (k 4 10 0x1ad656728dae2a2b0b5f46543) (br 130 (k 5 9 0x16b2a6aba8733584b8aab3f0bdbab3ab0d14b999db8b22cab0a5aeaabace49ca0ea2af32d) (br 88 (k 5 9 0x56d8eb7112a917e5394244b4c17f736e94eada474326d01) (br 95 (k 8 16 0x2ecc72367309f9febe2def64696154a33552868c96e12cb75ed9641a026b06f8de932dc0f27c976584b46d2b41881a8a792a4baa22911220f6e8cb46cb73540f2754ed318e5b8e657d97466aa24c7f698d31493e4b5390a72234d4e27e022325a9c88f28647c6cb72b5baad8732caa0a474327e96aaf195ed96808dc32cad3552e515a663a22968aea8b4357d9f8d889274c99c8cb27e8db758d548bdd554334dbe55c7dd4d4356e065f30a306adc4575a28df2ecc734d859ca360cb445a65ba335746d1f56e0687) (k 8 16 0xa7364549b2cb2b4bb0a9659a653976c92ba4655f258dd56cfe80a362dca91be3f93ed31656655d5c67254d4748d61a2ab75f196839ab199e899d5d032bb110b8cf6baaace72255d0346f062b6abacf7b09fb3b4d19baa1c4793e1cd2326c839ab19232a0a47431969fb4e7a6b0a76995f47d7b659922ae6fa7e1bf9f20503bdadcc916e5d9929b192a915f6e956a0a47431065396f37d3f57d961768329d420b6cb37dbad315727d962157a638dda185d4e2cb83c667a79))))) (k 7 14 0x171aaa82c2c1c83de55b4ac4e6e260d0c2874268672949395e496aab296c58212dbda8671105afa8eb3f053f2f6bce36e33d2729ea7e46d2b50e5e99d85111552e33d584b0c2d43978356aa8d50d3d12f2fd96dd9490520b4399a5701246b0a564b529b38ddba9294cc60e8440e5263c067a48e0b19))
(br 207
(br 202
(k 8 17 0x224b15e543551aabaa22b0c64196819f4d9beb5a4ec042ae9fa57054cec2ba892dd13348d2b4be8a2a67260d6b5ee7e25ebd5d4ad37499d7505a1923a88a9aae5768646cd3afafc9ce442b57f7512daf961b8943a9c1444a0256ac42dd0737c9f659b26a97b2f2f895a5f454e482cfc82933aed0c91d444ac69d7c6d5faea57cb0dc499d4e0a2b56241c9f37e5e5f11895a5f454e48dcfc91d4457533415bb431015f939c8aea5c55f8296246c771fd0737e5e5f1b850ee64e6e2bc9375cd4339afc374ad5fdd4a8d9c2bf9b72d96459f695943544e7050dd5b96a6c9aa5697663cbc961333eebe94b06b7a4695a5f4512f2a6ab39096adca99cac35328ad2a73572ceb7af694b06a994560d7595a5f514386595ac8a02baa8ca2a069ca5b052c53731)
(br 152
(br 77 (k 6 13 0x5ec7f46c15ac737cbb34cc93c8839933347d472728fd4d0e404dd35cf42f4b7388fa4495a80a8c4cf3ac7ae69fa3e8193996c14b1) (br 67 (k 7 14 0xd5b374525e6ad9b96d4d832a77b171aba237325e96cac83a5afb35665b0654ef6b99f660e5739055b4d192359656839a3ecb5b976272cb82962196df41ca71fd93331754bcc19f757699078cc0c4be7217a46a026ea5b5fa2aaf1b) (br 37 (k 6 14 0x818a799946639be54d33ddb2c819be91a6635e6c13d6e4997e5398e6f9ec8b3ed2b28657e5f1b0a1c6d035fa0e1fc8db4cb2d0dbe266cb2ec9fa5e51a871b5b92f59d05236bf5398e73) (br 27 (k 6 12 0x1127b16c1b68699b2c8b266bb3ec99cac9fa871b1aa16f5348cba8db434cd96458972fcababe83558bf7da5650e365f) (br 17 (k 6 11 0xa1a0699a36a70d31ae8695a668db2c65a367dcdc9e91a5eb1b0123246d2d4febed090346d3f2b8c932e66dd15a5397e2be99d0d1f659f666d564ce562fca34be365f) (br 47 (k 7 19 0x14354c3d953829265194340d7e58dec3d8819ed4649863a46cb3186328c9309887bb12f65eac5f88310c7325cdf28d979b133658cb5f9621b08f8bd96a393e1be51b2f36998ec1eea61ed07a187b99a46379265b0c727d96cd8cb5f962979aca1aa69c8cb96a0699a2c1aca39ea0a9797e2fd06ab0c75b9aafb25a99caca29465555796a5f1b) (k 6 15 0x4046f9a6a1a06999ec31cf609eac2fcf79b16c8b2f64fccd927454e46ba1a66cb2865967e29e66bb0ada1a0e6a94397bec37e8a96a672b17e69a5e5567e376871b)))))))
(br 47 (k 6 9 0x16154496b042c8e2bcac2952242fe7a4693b0115f5c565b08b52fe0248962dd09725b3f4cf6e4b511b7aba4460719) (br 77 (k 6 10 0xc12f4dd206a71a6971055392e639fc50ac2a8a02889629f266c1a369196294a0a96cfc9ca7a4f66e94a223765adf) (br 37 (k 6 12 0x9ea02b39f75f22295b4c95c2c88c6488a03432c28891250a32809016e98e7d1435467a4de028c961245015c5ba63f1c7da8eab9075556755e364f5012cf19999195bd579193d3ed19a9a5687) (k 8 16 0x9ca849edc4893741f7659cd85112cb01223190fb16e85a8669a867a4497127235d85ba4dd053ee024fd0727e33c713d60ae2449424ad39596c28c8a16e90380901889f4143374acfbaa86b3eca890b609f42acfb5ba1669a867a2a73948d2b4b5296e91b54d334ac60c2d5180895adeaf93f5741d1158632871792c495aa8a109f539c4508d6488e2cb162959e91131d618c86cacb615a4b1245795c52d4a5196e8bf594d940d11809374ad0712a658953887dadd0b34d433d17bb8ac2dd2a699a56a8c0488a0eb09bb194388c1859641942286aa44a324f58d4b52a2ab71585196e8d917edd2751180850cf4dd58499a5f073ec99c0483ac3192ae96cad0e37))))))
(br 77
(k 8 16 0x14f3363596649e46b0dfbda32a1b1c638de3d96ea318e59d3d99aa2819394465a8da1c83a862f67e28733a89438193f57e7230b3996c14538df1ed1128da6b10355547d224952eb01518585118c92d98a1c8caf2b09ba95b3847bb66f99d9f89f37d3fdcb2c4c56150d96499438f262919f669a168cd945b97b0333a285aa60aff2d9e89eb24c15891b4e4edafec7b7223c9fd5b2cba9554c6728dc0d2d8293741d430cb5952db89624b582a8cf488d8447b1e6993e4167f1913d65a0688c078f4525a949194054637501588b0ce5034b60a4a6ea4b43891280b2256aeaa32aaa88bda2a0615b9d9c96b6753996c1429d925d95a5bac66395)
(br 202 (k 8 13 0x51e0c81afc8da732f59c6edd4aab0aa8a069cc145053f5f907b3a0b2d097a0a7d1624d98af2162a1aa92a50d6159c95415758c8d94449d808969c4249b3616ed149591a2852b3eeaa415758c8304fb7d0fa9d808ceaea8c9c48cd85ba4cd7516365183506ae9ba232d12fa0c6cb9971596a7391114e57a46abac6a5a5853740dbb451578daa299a725e5615bc83d9d2fa2aea4e59d234a8ab58d3760a2be91e0d0520f6796ece6287) (br 217 (br 47 (k 7 11 0x2028c9f480a3247112809556e8bf8c9645fa5e6b18e81a3c46501a8a069bde481bec8ca026e9434e5619e96f979cc5f8ae37865cbcbf318bf918df34d07498a9a6681d5ca8a8f754bd1b10337d7e40e7a41d614e60a97d145692b56f063fa025bd2f8d9550f31) (br 37 (k 8 16 0x6acfb2ce325239e97541e0b3317354d6f5c6ae4de0f2d2debab0ac19735bcaa63ce497c6c0c9afab6b7a46b8ad73d23f0599a7e17ecb22cfb818d350e360d36fa0e6adac51ce4b3c451b969cc6087daecab31cc14688da567dce46391e5fb2d6e304b75493140d8348c5da47074dd1b3ed2b698baa0e97cc5614f5014aea223c9f2fe325bd2f859552e2b0cf4a0ae2b0b7488c04aec645e9b225aa19e91256d412569cd85ba444c74fe024fe33c714263939b0971505616ea3240e02889f4bca0ad18bd2355d4f6c24b4bd378d356d51c69754bd8e4fd0346cdf6ecc4e745) (br 27 (k 7 12 0x41cdf256a1ce497a8703035dad6e2b93e918c7330d73f16e69a8696c6c54d83ab8bdd4d033ed2b9c89ee74b7edc7f406660df26aa35741cafce65a4be3687142a89824bd6f17fab658bd57480e345fb74b18192f6c8b5b7cc13551b4be5a4c50750c95465018895f4b50346c8f142449fc6a9969f10b9e8cb46e6280a56df12b6fa068dafc999f68da5685cbd0f45) (br 162 (br 17 (k 7 14 0x4c5513045fa5ecb2c4538b7ab6932dd978f13dc68bf6e96303216af90b5865ed920e609aa8da5f2d14eada324aa03111394b52b3ed42305612c48596296a867a1be4fa5e95ace63b2c97cdc9bd6e6231d618c88ccf48d8088d2bec2a6e4ca0eb72366fa0e4cb4c94c2c83c65ba87) (k 8 17 0x1f695b7460ae33d33ac7d8511223012bb191394b5299e912675034e5294b5ba446024fe33c7182a899d4f52940596c79014f5b24060696a227d0de20665cf56726f2f2ce1b09d052326f19681aded6555a334d6f1aa9fc19052fc81adf2f3188cdd42c98e589b5074990591cc4ae91a2f258a852b3eeaa3646b23cfb2c2609f45b8b169a16a19e89ccdcfb4acb8ac285cf5291b138cb5ba2dc94a352b2a50b2575180860c1d6123c63a06bf2229f8c86f97eb74bc6752f60d1b6596f539ba9bb4ca9b0691a367dab65c567dc92f9bd7c6491a82a5b5122283c666287)) (k 6 12 0x2f2b8d5d5d5d482aea80b3b3307f60eae88b3b2d30b3927297aeb1b256a189ea0b6b48c6399831b2c5b22cfb8187ddad5b23ec7aee7e2b779325374e4d51a6df2bf074465a2fd2f4b63673))))) (k 8 16 0xaf9855450531e5f53167aeae6c2acab8c8d2b2ceba9574e5072a2df63e7a4e60b33137aea6657672a895156d47ba92f54e0b0311f27c95d7eae6f91f37d5f9c95f83cb44be829cc6c5e4fb1f561139afa5a585a685a867a4bd2b4f50b4b5296e8df26ed34bcb0b2e29f0aada6f5f20a96d46622675f2a482d450b808445475f8de3fb1fa31115fb4c88a7d078cd145ed0b9ea564f52bb0907585118ca03bd2ea88a0a5d505998a9d5d074de5a50636595759c860c1c9ba06a920e35a3491a627da5680a06838d6b7133b3b3abcafe7da0e9ba56b0b4cb0907adaa7972829cac2bcc2caba0e88c668ba9))))))))))))))
(br 152
(br 67
(br 77 (k 8 18 0xa32ec9f2ac20e8893e3722c6f5d94e23ebb2149740d335b85392e6f14e4b9fc5b9f645c7d464cca347b245d87daeca76495628d6ed50b729e3681b74819165192e224d52f41bc375b97aad5db2c4ba663794e41cbb29cfe176558922e90b07354a714ecba78cb4fb4c4e9762b6c89bbaf20eba93a41abf6d13b41648a927493374a128cb12ada62b4a365b7c5088fa858a4f850a3c3f17d1f37c349be9f2355a07f9cb02ae91130a8430a257ac7) (k 8 16 0x444851fcd311a6eaa411aa1175aa3691f4e8a120db213aa16487340d1eb712e6fab4374896495ab11926a9be28da61556a8819fcdf69a84ad23d6e1aa21a3ea1374a323d3ebd16e64cfe5492e458549427b152b70debb92ed56982c57a49a2250d142856e389a654a771b6f8b7494ad156830e22dd5a6d15c8f81afc284d54048d5596e0dd215a68c91a9f24cb714f40606999beab28d7a20699adcdf56b2c4e8a127c9d18150a0a4e912612328d8fe5bb7c855e9ba2849d5f88d0df8da424eadd5a2b4bf2dcd322562c7))
(br 62
(br 77 (k 8 17 0x1924b9f6a9314ad15a698d35a95223493629922a4a12b4c59e86798a4ba06b72349f32456cf7063755d5b5034e464cb469a073db39e43156e4295a354569ab6d4067a6b09f8de47c6d6e4f8d52f54e458fe24b8124b6f4e49c894469e46b63862adca73552e196975594f25da6324b52dcd52b5bf211565396e5b4a76a95a3556a5e856b7c97658b52f5a632cb72b60641ca72d48f12eb0ab4cb16a56b7d8f050721429eb3ca75e98e6296a2d5aa31cb53156ea3) (k 8 17 0x50a8c5eb0a8dcbca8b32b8a5b051be2846114224c7551b7d7a6e92d375522d4dd27a96a3e6eb2446d074f96e5a92637ca951af4ba4e8bf37cab2d4dd0c94b71a136ee8f9baa927492196bd374a106b4867a829ba96b250b8913a2dca72ac6ea3ea92757e16a6e9926c93a5ecfd5717a6e9b25493a64d165e2f49d9083aa52bd3649d51c945fa0e479be51996274a714ecb5b8b7499055453715d0724b2d16ea1a0f1b20b336781e59e90adcbd2fd56ad1052fca3174c9206ee2bb6353c6c9967325c508eedf378bf2baaaa8b2f415214f4b228d3d4cd218f851af50ad511b9794655599286a7d746ec6d7e2caadafc5f8b383059c1a032fa28379babf15aa39685e95a5ba8e6711))
(br 57
(br 77 (k 8 17 0x2ecb717a25d522a4b737cbb649742b53d08d56b1d6e374592253d648ad2a59e7914e1ba369424eadcd3234d5224c95a8d531c9f24c9bb3d5a18ea10c7b790a912257b210bb32daa4693e6e926698ad638a72a4892d5922b4d532cc92a59e14e5b976d532d7b0518e5e86f17d1f37cc75b8f61526aaf59ea30ad0e4894f65a888772dd116ea0a19e5b94edd28c591c489285925a92d4453b5da5233d7a142a2a06df12e67c1ca2c45a6b1) (k 8 17 0x14254afc225926aa8c27c933757ea70a32357e4e9aacf15250b2c5f8cf47996649aa46ad4325466796ac70a1215265a906659522ee8f8659c4b2bf19c6f1dd46152bf3f91e11ea924c4f4e2809aaa3678499c48d404a12d58e23e639c5193741c54d6fa226aa841e4a138a3d3ebd0d5364b2428bf4bc508e3b968c38e34858d91b634855451f4b5339586aa845f23cf62a45f8f2a165adc37c7b5f91e4054e23ca72690118cb21bed32a48d6e8428ca36b4ca944ac4498de548bf3f91e6f9051ba8f90aa910380af294a35516783f9bc65c7ca1965aa25c1ed9f3312ed537c1067f29cde2fd2f484b242c6d2b126cb20a97a42c75b8378f6c733c6c98eb718d62ad))
(br 52
(br 77 (k 7 12 0x192710a45f315013746497480862ab49db2939b6a4a3265a314c925a7dab67a7916e4893a6a89d558893756a33c7f19e46b1cbb569191126e96e5098445a14448715095abb16a6e8e2648bb395ec844698e5e8649bc452d4df31cc55b89d3142852d9c90abd17a96aa46fa5aad67a8c2744eaa5925189740d5a3248d27d7613e46ab58e34cc931c9f5a89f1339c9a69fb02cf31d7b05) (br 167 (k 5 9 0x4f479bd98eb72de5492e8190ad3242c095281a7ea2d0c6a95a9ea5b510bf1e6375f) (br 157 (k 5 9 0x2662a471a89056997544633770de3096a8d1a68c964a88baaa2df6dd81216425963743) (br 177 (k 6 11 0xab25ca92d44b4e2a6a226a96aa1142dd1464b98e5aa242a59e1e56e6c97a5198ead1f63d8ad3751b548dd3087b253455451b6f836ab606bf) (br 187 (k 7 15 0xa32ac9d2b22ad9291af4c72d45e956ad1966a9525193a2757e464a909c5d24a3fb068db25235e98e32c5d3556a1fca9568dc5a98e16aab27ebf31c9f3f8ad2f4c780923447068d83c5f98e27cab5e96a33cbd2ad5a2a4b5156ad2f88c35a0a5197e57d2354c5fd6c65957330715ea7aa69aa56d4469a33212a6b5cfd1b6f96520a5fd3525444ad818a1308ab24cc727ca92b50a4b) (k 8 17 0x8c93a5a97e5595a4656edf16ea19a6415112d633031426119e6998e5b93e850d682856b751f5faa4388571b57e418b5448cb46d2b2ad5a17a67992ab31cb70b755ad42de063096a9f25c8517ea916eb6923a1abeadc585192e63ab4772248312e81952bf13e4292e558bf5496d50d5b8bed8a9214972568db7cacc0c2b5be4b95956e064286b414bf54e2f8e2acb52b4c72dc2b4df6e8972c9033798ebf06d5f8dd418b5448cb46d2b56e7f665f))))))
(br 47
(br 77 (k 7 14 0x4e94e5b95663a44659bea91a66f98ec918e698c734d1b4b59e4f88d375234b59218ab727cc99e9e4196c722d1bb79a62b4bd9c8c94647f428ab31cd34b86ead4c72dc852b5bf2119211a894056a5696e6398140d7b0506f648913546d5e8d52d4c55ba8c8da664594628dbe25c9f6989ecb47726e6ea5ad2c451f6797ab1) (k 8 19 0x152bd17e215968d1b46c8ee6593434d6e6f93a6c9aa648b76396a3b86fac4c75f8a9364d53251e6516a40d7a5916a1464eb7d0325c85698fe2f44d54a245496a2d4ca10abd2cc6416ebf23c63a9d926a88f2fc47b7cb72757a2f4bf549c42f45fa5ea96585f99e7732dbe2c4bd17aa94651e32c8f25ca9274e242b745a8c7a88e2afa8631d6e3750a18e8d9fc7123eb76f8ab4b8bf54846952bf17eb716ed916ecb11e94af606ad))
(br 42
(br 77 (k 7 13 0x5d37455ab48d11e6796e15aa12eeb2a32ca968569becf18ab751d9c5b98a4886f354b7519022f4b72b4c5204ba2b4f33d18e629464b4dd5a8711e55a244650fc8d18471324850ab50ce57b21192639761c4d5234852457a2ecbd548894056b051a649a3e5e96524d111babda28bb2dcbd23cc58186fb24bd116cfad8d319256b7d56b1) (br 157 (k 6 12 0x19e3ba8cd30de3b8f6cb20ca7aac569fc5a9629706aa857a5896a9f1424196a56962c70569527156d0132f162b4a9419252b47f54742bf) (br 167 (k 6 12 0x13f05fd75425a9565898469dbc5696255a1469aa469a7e8d8a91e5054f4b1a28ad3f8c934d56970ad5fb2e69905a1aa303) (k 8 16 0x2b9c501479112695d185035351135542bd2dcb511226885445ba92aac5b9be42a86afab4978d63760a2243895add47d7ea9081a84855e96a1ad052fd521422caf5462fc8f5895a17e7f558ab2d4ad1425a97e35556111388b2bd3554657d5adf214610d651a0a40d7ea925828c615091ebd32464aa4b52b456b1c30a0690afc8c89f388b232c716e881268712e8ab3695a3711ddc6a90a6e8b72a55a2dcad388ee2d4ad44901494dd5f85e96aa1374772c44096ebf16ead0c75e90258926678835b93e55ecc5e8ba6e95b590bf5e9ba56ddc6e2dcb516ead1dc5aa24afb16bf0b15f92e6399e3d87b5b93e1fd5637078429aaa11aaad18e1b1565489a56d9455ad46e9741c485509ba9f2249763))))
(br 37
(br 77 (k 8 16 0xc52dc229f6c913732cdd406ba575034e6da3741c98aadaa903928cf3265a314a918a678baad9e8d316ec533ece79192629a6678d337d039e9ac0fe854e63646dc3b787fb193999815dbcc494e3faa28ca1464ce58e31d1619f396988c8fe6f3ec4f98f2334d762d46ea5aad6fc845398e6f87f37c8f6a834d525552d9c90abd2b59e2145d1e4c9234b55ba8c56899b3d6353c9dcfcd39c8c231d3f34f02354b716a9f47d7623ca332d52152c928c2a59664ad465ab4c71aabb25a8faddbe32cdd15a5196edf34e0705) (br 167 (k 5 8 0x5444598e565218d9848d9a76f1a68da146a9a645a36a90c933d4141686a89a703) (br 157 (k 6 11 0x20cd332c15d9e37a8c34cdd5e996519565aa7c82946a70d31fc4f50e36518ad8189d28cad354ab6f8dd5dd1f54afca8a32b790a6f95ac7) (br 187 (k 6 16 0x2f4bf09f28cc72d4adb585196eb618cd3558b5658ad2ae662ae7e4bcad8db7c6f94632cfb9f8a399a36a9192518a35e94e5698e8da42850b52b65e82854b3c9f518df0eecb44454ab57f03) (br 207 (k 6 12 0x64d3f133cb9198fb46a18d665cbf29d576b2871b242fb1bf2b16e31d1b34ede34d33ae8d34cc8b46cdd47d5246d0a1ad2f287054844196f3346dbe0cb46e7ea1afca19968395aa6cf52f416078b) (br 217 (k 7 14 0x103116639a6549456f92d5658381afc8517f67079232649a66b99a5a2ad5b3ee7e27c56b2e073d1576051f6f98e458bda2a5a116df2dd4381c148198e9f94d57d3f516372f23269c846fa062dd525383b95ab731ca70d867ab4b729cba29d3e2fc54ab453b25122dc5d2b496b556b63) (k 8 16 0x19e6a95aab19e44a0ea31652d542328e23b881c152f3655ab727cb293e5a95ac7146a727e638b7308d33751b5493f544499531b47dbe2b606bf051add51466de42c84568ad3598e22d1b59d810ab2b4b799ace8db7c2f4ab2b67b033c88d9fc8b232c734c699168da3ea92aa3258d31cdd2d4a9a28a98db7c65871505be8d95aa695788959a1c0d7e133adb7cc722c6fa0e6ad152d0e24790aa6a8656c0e0a364a2b7cc722c468fb5bb2ea1c0c2d4fb2a6da6eb12324ddafc6e5e50d191bed390e2c6388d8dd294fd7e2fcd627edf2a58115b038293f46c5f94e569746f952b695b652249f518df15a55c0cf2908ad1a64fd1b47d525153f6f8df46cad4454d81afc3f98e69a866b13d56606c09336f9e44cdbe639162a68a969432b607050df32cc79f8b765d4381a372f48717c7)))))))
(br 32
(br 77 (k 8 17 0x569c45696edd40433cc96e91a33cc52355a314ad9e9e41f6c91ed525b97a6295a5d05d6491a6397a234752f59e354df3d8c52d56ea30dd1645192e549c4892859256851adc8f6297a02748956a2a5c24a8c8f97aa967ac4196ad4f58d6fb6e50d755374a18f654ed1f2f58d9fb022f4d550c9da3e5eccec631cbd32ea232cbda28d52b4cb0cadf3039d0cb4d9686d1fcc71428095ab551672192cb2f4d381c141423cb2c46aa29196ec72ed5a2dca333cab2b4611e489628895a9aa12e8d174dd4b53d648c716e559848511238aed7b21) (k 8 16 0x1ba56aa42e9bad31523195a3a9c4baa231915a7f0b72a55a8c8e23b94e375421f6ada8c4f9ac4fa2cafaaf66194a12b4ddac87f29c8b27cabbb8bd31ccf27cab0fe4f8bab71ba2dca956d645e8ba369ba56ddc6e2b471374770d980a6e6eafc6ea8455916a715aa18e25ba3227f063fa363707d8c32e7e819168d89fded1b31d6e13ecb0ca50adc54b5481a5a851c438f0597698dd1bafb48d4141686206ad5d4d5a88978f31baf93f0c7bdadc91a0b4314356aea6ad455f15281b4c6f4f12e8193f4b51b2c61ec8a56dec9f9be81a67a520797548c62a4e2324c73f8270df5e94d2f40c7f142ab698d5534818fe31952ad1945ac0471a88852a3032f2c1acb1ba1975446333b))
(br 27
(br 77 (k 8 18 0x15a714045bb745b9764098a3ed925d18a549563155a314a909f6398aad9e8d3b39e456925ba8ae458e213ab72ec649bab51aaad0da428c23899248af49e1c42ed7a36a24ad049451fcab1922b4b5314831f922204c922471c8a864f0b848adcb50c23a99248af4ad12861124591c45aa24810fe318eec924a33dba80a6e388ae6b198611c481224ba25ab50baad3cc84324b532dbe33ccb4b9162d4ad2f58e2d4c72f5a61924f96edf47d762dcad2ecbd34e07050b764956515035d97a13adf28a559be9722d9e4449741ca2a0655b7da6b10d337d624086f2b5aa3d97a638cb3149d31c548ea9c90abd25a4bab59e2745d2f56ea3) (br 157 (k 6 11 0xc90ab6f92e81b4c5f93e2ada67f0adbbb56b7aa2374ad9fa5a99aa437ccb41d11bb8bd2d4b3191bee4b02db8ae3690781a3743) (br 167 (k 6 11 0x4b8ce63adc7f21410aa15be044bb4c46d6f6f0dd2b52e33883205a645aa483996cbaa250505a19a703) (k 8 17 0xad1c5192dc2fd6f0117e8896e4f9fc4ad6e4fe0d1b0bd2a4b5508a9389ba3b87dadcc75688c9bc81106b71bac95f8b46498e6e9065f95a2fd6e50e37591ba929f62d85b27cc7ad90348d3365916958b52fcc732832cc74312640a2291aa481956d38089731c6140d214ff060d63c9035faad5b22d2b3f8d31fe37771268c8fe2fcad20d562dab640cc7459077da568d8d331c61196df0da25d0683c0c32a023fcccabae68fc8450d73b58b6bd89734cc77dcfc698ff1bbbecc8c8b131cb76ac5be6cf62d9162fcdd4dc835594341df695a3648d1924681a66cb16c63bec659065f8c656a32ab0792fd567f20e5f98e8b4ad1bbbe7c5ba3220cdd28b0182ace20d43374ad2dd6290844a0d5b404dd5f8832b4b72feb2465431a632d6f6fa07451562d9aa40d43659f73f1164facf331a72146eef8b))))
(br 77
(br 81 (k 7 13 0x28471244dec920425d925694e8d071224a1275920de9762ac4152c93554ebd31c7b11105b4e91aa1589526386f444b889c549bf5b1fd5a17465605390eaa92157acf04b9bd92326be1fa3e6f89d1751f444852f59e638792c58ab7) (br 88 (k 6 14 0x1be9f29c174ad275be5d45720d2e45b3c2753324592b720644ad45ba228395f6faed292f44b93e5499e45b143d82d4bb6e91280a4b751122313a36a067122dbed3) (br 130 (k 6 10 0x4fe72c733c2ed92698c767c1c818bb406666998ecb16e69a662a576d51225b5926998e6597613ac92ed524056adf133678df658812dc8d27d8e5e8bd5da06ad) (br 144 (k 8 18 0x6f95a429aaa11bac9244809be8915a7110a1b5221c82297a46a84c2248b22de42af4a72ec5091aad388bb1769d244a718a5dab4d5408ab2ecb537d1223485244810e44927a596493c234851d5422c892284c2284ad388b52459210a309425daf46d12e8d4482422c65b1ede16f6f3083693c5a96e61c088f53ccf4fe7210339698b72f4cb34c71354c913e895d8bb31cb72d4408e248ab5be1716e5a84fb782714e7f516722dca72b52e324895d9be2510a36872248b210aa1308bd2ece2355022ecb5448cb214df648c725c7f33cab34cdf358cc4e8bd488bd648bb2349d315125d192508b72ec8b6288d13e3ab752d5a8ab2355a79) (br 53 (k 5 8 0xad37462a8f25404818d52deda33d5a48e0262896addbb3d) (br 39 (k 5 8 0x2a49108a7db24639a6558a96789340cab2358a3159217663ab4a9156c53267a79) (k 8 19 0x2f4c508a7db24b2a3681ada928c99686e87fae8ddaacccb2abb3f1932d04739198c920ec513e55ab67a2b4a9314c915a5498a64cf75a374445ba4ce6e65d758d6149cdb43155b5549464cb45d96e2ad5b3ddd8ad1926288c6f8fe5599f8f22c6498a2ad5b3dcf846ad4cf2a42e91aad314c915a5498a64cf72223c7f27ccf16e5395256cf7062b4569036ea035d5b456d5481c946494156cf6ea5556d40d394b46498a56cf6ce79)))))))
(br 157 (k 7 17 0x12d5748db3296abb551625feb496aba9fdac509bb811624d1926598c2b67e99a06c08c7a517f9712e2d6061bb3f46d2d1355231cc640ca93886aa34ff6d14e54a6e26996808c60c6ad1944d4683260b3f38d44519966a9be2c46f94c7f4be36a89712ac7f968b14f5052fe062ee2cb7e421fcdf99b4c1e4636fb4ac098b819835963743137375be97a0e4b53365a2319) (k 8 15 0x284dd16ead0b131e029b9babf1a645956a718e3f94e2fcc7459260ae6b22c5b56d2b678ad5b88b4f9751b55f55ecc4296a638b728c8b2ad5a6e8ee18f01465253757e56c8b2ad4e2d14e508cf37ca9568ad6ed6448e866996e34caa9f73f0635b952a1c6c44581aaa8345ba8b7142d31f75150e0e40d1b31cae1c45fb4cda0c645c6ebe17f034fd1b237971ab511f683a46a0a0b430c7418a625d56b719632d126e942d312f8dd7c1f4f17a2e8da4694e5f8712a55a6e90365d5d4fd1b2369fd0c81d446a996d357e9f77))))))))))))
(br 103 (k 8 19 0x465154b44657a2858e4652540582305196293724b2d56892a3ec934caeaa33724b2d46533dd88caf4c5304add691924b2dcfa8c11a8ca7ebd2b546559ac34d1951dd44dd2d4654635d9c3255228ca96092d3755a55a548da3e28ad32ac9fa36dd92945495519b95b53c35c965ab1080d15154966e649ba5e52537682304bd8c9194965b210736f8b65186099258c852dbd84def692a5adf1cca3b792537cd56992d4846fc66673d) (br 111 (k 7 15 0xa921c82a426e9012345d3753213321255054fad4558e62ad2651ab492a6eb10b121c9969aec4153e465434dc90c953d5590521d215094626ed32aca35885b13c83a66870cc9f27a92b364653dbaa666f08215a66d35d8c5a0ebac9496c656ac91214dd2555946174c95a95a101444b68727cd35db541e44f5d5674f465a1cb15591928576c10c6438f61fcb5324bb4f926c7) (k 8 18 0x5d9fd1f0e26a98a6e8de31451c6f48e4a284c58d902992145e9765ab5443a4258c45a65686296b03354c91326ab4d560f2d331434e0a3ca7ea92b40dc871e646198a9185a618d324153d1e4debb65a7c2d5a6256368194311d7627a909467d0fb8b233673ec5fb791b5bd0333eb7aee9e2f4c12ecd33f88095a92a325924a351463260a7d1aa6e9a6fb9fa9c609a65d9235a83faeca928c7d182509465a8b5c593d2860e629bc47cb51bd766364869cfd4f47d6219c7b1ab3f32c659aa428fed355a5c3ec7b42c8c9425698a539765aa7c5e94e60a4c5e8ba3ea9a568f299326422b4c132c7b46d0e1769f4cd8f5bc64a42a8a671f53e7a554c926edd4f519828bd32546c7))))))))
  · exact (br 130
(br 92 (k 8 15 0x3fb6c6da964ba7d3b26a4fc4fc0cbb28c9d9fe8609181d0e16ad20c3085b91a6e4190950441942995187d2646f578abd045f907091429981adc16c6b2ed3b3f84ed2f43214af38850abc84c0ca35b9034b61630e32d50672dc9dd74a7a7685dacfa42ca3aba9f458911c49ea928cb22c0a84bcada9da33214c84ca4c31d3257c2ca593d4853785a7c52d46aba1657ade1211663d8451644bb60455c7b4e95a4f94b3112ec7a6a5f8df21116912dd86fd1619eaf28ca6a96a424b6824d45d92f3f485322172d4851652ca58f66dc84df0714b4eeba379762853290a8222aaea96af15f5713b7ea2a31b1e9f2f) (br 86 (br 74 (k 5 11 0x2dc2bd6f41136498d68597edf2648b13284916bb09b42dbe2149345976c3186cf) (br 155 (k 5 11 0x2bf032bd6e5f98f0922c4b9aa8196e990b5a6d4b1fd6e9da4663b7c4edbe9f98ec3) (k 8 19 0x50484d8458a137916248cf45894130e62d49122c6f2144696348d594972ca792c43f5be84a42b8921a0a8484ea46f98684a249a20431144b12423285a248a2348f2589124d14db44ed2f0fa459872d42426dbe458df52cc722d87315346aa5e40cbd8e6a78b661a4499a892140f424fd7b1c92d486cabcd0444cd4639be45a1315b6816edf30e6284a9a8a96b9aa836db09c4654858b7b1115be37d1650cd53f54d4f6121e458afd862349d1a4a1a08b733cc319e619bc97212379be61962bf1164ca12a138852916849e499212a116d3c9334154463946b1148b72346191d5f11b23144459865b0e2589226f25cbf49))) (br 88 (k 6 14 0x956f932619435344aaaea6cfca34ae1237c994bca344d24426924ad5417e85b7cc32652a29ab78486f93295a194683a5e96cf42dc7126c896f8b78498731) (br 108 (k 6 13 0x14b42e6e268e2b72cc41aecbf17e28247532b731cbf508a138d24c309d5b8a5599865f97a2963da56b72ccbb2fd433d1865797e95) (k 8 18 0x2049d235491c5194c498a323e92a8913a518a78c25b97e951c55e6191298a445d95e9905fcf5023f56d555221e4993885794648a82b72ccbf2ec245fac38c86fa822dd867198898b7c990bb4edbe3eafc98922c344a94a08a5adc9b6f92e2dd4612ba09beb7578b7598b32fc9728c489f59e4c84db7c2ddbe4ca82bb0835babc5dacc5db1c4ecbb6f96ebf52a844747ea076d296a21fa5b93242d4555488c3908d8a46821355505991a4eb7c7ecbc8535512165335122a45513710993884144d8541a482750620c8e40d7e468f271194a7a5e6a85fa949d2bdbe61a266216d488d27d20699195319e82592f48d0b52d6e4ec9d5fb7c99099575fa839be8b1fa4ed0b6fb1c9796e91aed42bd)))))
(br 95
(br 140
(k 7 14 0x13a46b54c1444aba8697a2249c7e9ac7ea878b5ec4996c7b25edb446ba7d2064bd113f55e5d9bc4bc7b4f90e2e526bc8bd2a59e33d8227d4688a2c1164bdac561f8939c549a18a66a8f65ba22c313a3d8a94ed0e91857a924eaf4a308b5ea92a1304834986b16c7b1834e96654a5251cac635b89daa4b72744fd3a59af4d509d20d7a5ba4d86df)
(br 132
(br 145 (k 4 6 0x4f986ad1432a562df354959b6a5abeb7) (br 155 (k 5 9 0x27e259be18e6fd1c9eabb29b1dac6b40c66dfe50d4db58cf8ea8f4b) (k 8 19 0x95a34db4f46793e6da845ecbba18b09776b5eec6307476556b57ccf4a65755063a075fb59766daf62e47195ebca1a7ea38c72bd275ed0324f2b2ecdbafe9495a06a19471be81cad294f6ab9b28e948bb15e51cad431ab03afe44639be938c3a1b163fe565d9b7872bebd84f6d6bd9775fb1a7e2e47195df4afa629f95fa1ac77308ed7e7a90a8e94861d7ccf95a7f691b6459766f9495ecdb2ee8613b654f6574113e0ba1fa7d2e3791a439269381587ea9679762524b8d61fa7c9309fab926871161fa7ec333d5a339032ecaf6a835916afa7c4591a40b3c4959e9351895a44bdaa4d91fec799fa386bb5abea312633c9d6e30c6f24ca3adc5bdadbf4b)))
(br 127 (br 97 (k 3 5 0x2b2b422e9697444b7) (br 93 (k 3 4 0x3d9bc6ac948b) (br 81 (k 5 9 0xa09ad7b16cb59ed3b4acb5a062da772503e95ad91a53e498ee8b) (br 129 (k 6 14 0x56d0c60d5c2553756d342a55b3911611643926ad6daf7250a12b46f27c8d21c9333d1622eba92bf4a0a4ad5256b5a4ab7) (k 6 19 0x5ac5b22c1acfa2a48d12f14c695e55d4f8ce2a47d254ba2749f378ea27d1a4392667bf4c14596f4b))))) (k 8 17 0xa1a2c6f1f4c3262df1866d99e4954733ebe4968657e764eee64ee6f27125568fa5ea569da6f2124e4bd3b44435af69dd3cfa18251b3d2f36d1652d3b1399d9f45315e6f1468ba0893a7e91ceca0abe91a774b2968b15e93891db6969db6c6daee4a354a5add8609ca96765e9ec26ab7ced4ab19aa871559d916932869acbc3fa4e9ab0c48d2d95aeeb76fc54294b93655106c9c4594e9126294a5ccc4c1116a1a58c337e565d831c9a4a9065dd553788bf44586f0fa298c2c58de6b5ec5b152609468b14645cad9e33d0e0ad15b25afa2c0dc4713c9345a8cd51166b4f96b0fc67015ab6ae298ce8b50c2b59f1fd16a0ce43698455d6b50d827d1523692657843d5c439b44d50e5b568ff250de3ea4ad56d8379433eb6d6b15a6ca632b2a68e9b64881fd3f4eb6cb7255b8b721d7722c5b1adbf03))))
(br 140
(br 70
(k 7 17 0x15d4554122cdf17a60952528d52947d13459224c53c9154b4969955531482214d53f4df278a52bca9314ba2946fadd23439335048b264df51d2c548a935882278ba6289922cdf5194b43dd4578f6858bd2945d27d162ab6b4c8aaaf4a94b5156fa822ec2a2bd294e241c75774ed4999cbc1271859e43b04a53146fae89128cc7a0893a3b7f4dd4999862d756d27e99cd532db)
(br 75
(k 7 18 0x4ed86859263d99ec11446120571505311fa6f9aa24d0ba593e679aca5922294a9608a1679666398a5d9e46a9be2ecc31874b4ecdf7e8df5862a37e5a870b9314c1619075b6824ec9326cc72bcb330dbf21063a65264393e132c16784fa76679f45da09bea3)
(br 80
(k 7 12 0x36d2f4f51110e21dfa888894565e51a2d210db4f4a3aede428c877e8db9fa4e9088728cdb1c6f2991764f52f484a336efe12d6a932db16ea35c94b9b86d9555da4cccbba62b6915574b6cf4fa4f56d355112693d4bcb6c857a3553b4109b1263490259b1cbb1375eadcf24ecb726d0e2f48121c9e24d46df)
(br 55 (k 6 11 0x2648913a4592240d3e4caf4c10b34dc7d9ea5ea5314488c2b8a82988cf30cb727d753589b2dca543861d4d7742d3b9085daf487116a5264b724c9f979b683) (br 50 (k 7 13 0x1825e93a599126297c5e93a2a49d4d9123058b370ba4c8894857a489826a9c436d6e4d92223a5ea657630cbb2dc9edd44113d2f36d521fc8b31d3e1166fae4bb33c6f96e67b5445b04a9518c32ecc52a53a83) (br 45 (k 6 13 0x141444fa28ce2a52049122451912d51869d0b73e912a931440d271b667d746798f793e8cf9991635490bf511619be83) (br 40 (k 6 12 0x27430d7a9f28c99304a931481976276939f45318531a089f304db33d1652ca5a433b2ec8b99848adc8724d2342dbe27cb71265493f3d21d2136d8683) (br 35 (k 7 18 0xaa98922b686a711346397a1b6715b8b728cdb487462a4c1268a39b9f42a4fa9b048d2d215ea24a4b1445845c1cabbf4d537c968a9294fa4eeaa4113c458964c9746fa1c67a76a3a58b6b0460a04915c5411aa7ee444edfa609aa6fa0e2790e51ae44e94a4d127475824e97a6aa6e591fac59e8af28cdf31c8b1ed3b42e5e0fe9398e7d22cc32da996d8bba77414ccc337e4283) (br 30 (k 7 16 0x52d215e9aa609c46094a7d1524e94a8913a91a6e44a92c527622c9f274a52644119e4f17452a1c6796ea3a588b37d3b2ee9dccc9dc552d97851932c11721a882268b28125e93aeeb6d05319e8a52a541264c36d8bd2dc9318a9f2764283) (br 25 (k 6 11 0x9b0c352982133855b5215e9c46089f5e9f44d224c517a36cbb42eba266d62f49d24e7d186825ad2f1ad3b2ee662ec7331d862dcbb2bc9b28dbe83) (k 8 19 0x1465b87c226961a8bd3049b6d13a8ab3a268a5d957b1cedabf912710274a5a59c49b0f89a4498b4908b5ea06428b730cc735488af442b04fa305362681fa94bd2c888af5122dc8b2a4c32f48962cdc52537999579fc8c6198e5793e5b99e182bd354a50fd37cd6b9061244d63513e5493a529345e9325d9aa4e94a593167a33c9f1525288b27d7227c9a2ccf48227ccf1fa6fcf49e182188c2b89227d31416ebd4f952529774b1524f87f5b94b8314a5491262dd4f216f0330c4caecc737d0e0f6c1aeeb754d3b33d460fd31d3e31a168b264df504bba77332666fcb65e2069398e7d22cc3265b626a9dccc97aaf4116ec337e4283)))))))))))
(br 145
(br 75 (k 6 14 0x13f1864993e264c327d0e21c6fb0cc527d2a2ecd74b2ae6f861e16cf8b65db1c42c6b158b695d5e1255f063fc5d9b309a589f9f92996ac42bea8ae36d4c6728e9fe1ab4b31cdf8aa7f3d) (br 70 (k 7 14 0x15a929ab31504b5abe589369dcd492c74db444aa95e3f98e296979426f255764bdbf1515a50a4a4a9b658b0231cdb98a3a37e1625ebb1fdff2d1be3fa664cc999b34b5d9336d894aedaa2ed8a28649ac58f0915d55551475629489db6cbd52e2b3f) (k 8 18 0x4447127eb10da2698a9e93d4a8fb5512a3e97a1bf1541d0b9ed044aa5e6d962c08db37e628e9fe85cb44cc4c93abb4a85bccc99b7d622671141d0b6d897b1c7f37d0ea10a5275764ed0b2ed5e4cc6d6f8fe6389ea3a96a545da7e96a66b127e99b6c36d3b639be87508f46f96e858ff42cc59e96955444cb5622ecdf4390b1ee5e2ecc76d899a126fac49fa66db21d42470af37c7f3589d5d8f69da166d8991b7334fc88b7d0950944184a530d095d8fe578c324caf6f9711d5294ee7e638bb31d3f18e7d10edf1b7095096c2644cd4ba9b1eff455095d8fe638d54267e6f84b5626d90e7118e3f9bf3721295509944bcdb285762848736cfe27a979b7335786290b41abc419febba5885a85be6f0d91b50661c4f05dadd065499e6618a83ab8a14cd834f4fe4244ca2284c2d8e30cb731c54a16a16f8db52c50c267e79)))
(br 150 (br 70 (k 7 14 0x2163792b254cc92b7ca79be53d4118495224df4ce9222cdf4cd4faa8afccd4122e625044c541a3c1ca0c2cfd4564b4b0a1294d5a48fa4cc7d6ed5a30460ab4a92dab19290335437c1e62db1713554203ead271286ba44a9ea09bf6d5694153cdf1ff33a48c127cad282b6af4a92c64b2f) (k 8 15 0x354c14e44a96290a5e6d94957d372988b330cf1065e9e93733e422eccf304ad6d92a51a2c51af2c49fa4285297ac14dd393f67a20ec14e4fdaa871569f44990b41e962db0e9bb7c40dbe24c9f33cc31866793e53d4a95103929beb1a594b37d4630c2c58622d3f5f1762c5866312a2ca623e94275262a79fe87162cf1fa7fa9f299e8a6a4aff2bc7fc1e42971762ccbb21d864f99e41cdf589079094b4ccdf15e4f96e67a54999be5dcbd2124e99a0657976db1fe85ac5426f24a19ead55456cc525a58c133cb14c67a908853f4a32b497d3c569ab414ccdf19e3a934304a33f516476666fcdc1851536692519626da42c89033f6627116e5da5542791525292a518499ff255890b908c14e4a79bc97a727ea827d1fa639362d9773313e679468b21697b7d4283)) (br 80 (br 165 (k 7 12 0x14f4ed271575ba0e4ca9a6f95b0927a1ff6d56c8483a9ab09aa56ada819fe2e67b31085a06849b36d56b228a915b0ce44542b4673057a67dad161feb1ce44e5fb1d4853229a43adccf848db24f53999bf37) (br 170 (k 7 15 0x25e90a9a5ea7a832126c91a304fa9ea546a982aeada268c5a697ab915d36d1a5697a97d246f9624cc678f62da8c952c53dbd843dec9528d169793d254b11ff2fb59116d95d5dd030fd5de7b0985a7737) (br 175 (k 6 11 0x109266b121c45a669528d3b2f6858b1b5e0c99b6c8acbc4253331ca4a12b6a62792567a40d154e45b99f8351899c450742c99c0c83a23094e5b641e5f41) (br 180 (k 6 9 0x4bedaad2e5791466da5f610c1535725eefeb6cf49ea5f49147909629e93d4bed640db63f50985a7737) (k 8 17 0x14d53c8ad856d10e40d334e5b651d5390933979bc4f6d62edcb27f6b5ed4fa9a663fe763661640d0b54fae2da814c4d9cda0c9e93d1f49d2daad908ad51a5c90a7a2c484a672119f3d16ef633c9528d169787e9ff3d2547fac52fb593326303474ff6d8638db392727faee93cf488ac52f8592737e77371035768e24f3d446169d9b6909be1fe84a633d28c2b5619ca7adb13fb6a7a8aacaa3aaf21a0e1caba9eb68aeb6d3d4bd213789cb6d754553d4870e11a8125f5d3650619e6acf49d2b52e4f490a7b7b1468b4bc5192a58a5f6b1feaea06db27293aba849fb0b9bdf497909585792db3d4c5062dadb2da98cbc3fd53b6af3213885dcf44d5349d2f5721f53d2352a5bd6b5ec93cec49e7a97c2c81a768e9fe85b6e6f73))))) (k 7 14 0x6fdecabaf6a895e93a070b19e619367f95785a7f6b4ec818abc9d092a29cbfd6b5de161bf153f4ff9dcf433cf62d9369da8c22c9929572579625996b3fd82638ad2c4af67899355866fd2c4ee227ea9630d417f8a3d2e1321)))))))
  · exact (br 130
(br 176 (k 6 17 0x14b4ed4317a5894b5c92b292dac0cc444963514ac19e6d992615ef1a3cb324c702baade4f6d2326a2aec0c26c9badd51658db30e8631cc333dfa6fc24409125092b57d434bd7315) (br 152 (k 7 14 0x14b4cc1bb515b4b72db19d8b3a26c9fa976d466ea12244a94bd32712df0b7977335ba96a8ada819bf4d17652d3354596172b55447d37d8e16e65ae471292792c58651cb72d4b167bf45e9be678b537cfb968b536cdf9fc1c634a32c6a21be3eaa2c733dfb2f) (br 140 (k 7 17 0x132bd324136df41e7e50ca5265754bd07a8899818c333dfa9116a6e9926113f6fa0e979fa998c319667986bd37437e66a593381b26a2710c9a89fa8117a64e8450ebab293f52d69a493f9e8fd214895d6a3710df9fa5e19e91144817ee04b2a7aa1) (k 8 17 0x619b667a44790852d522a6882c90653f56d266a23f5a53087ed4742b8a2442461a14994aac4a8ae25882cca530ea2c92649d19e61ac52a7109d648bd274c948902d081c4415ea46e218691028b7c2dd0b434bd07536a2c92649d5c46497e4cd5f50d86b14acf441d33456f2d0ae22969912b5bd34b8d0c5a933072de63a972f18e5f96a5e996fda4a845b7229ea06978fd53612525794f4c2099a1a5f9141cfd488aea9e7ea1299b2c9116e65b0cc70c2a4a7a48a86e21fac71fac358ae450d326186b16cbb4edbe2a2cb2e34305ad435d52240d44b752b7e120fba8a96afcbd2b4fd438194316ec398eb3d4666dd))))
(br 150
(br 110 (k 6 10 0x25d434d47f0df33ea36749c22c7da79395a9f66fc1c4cca5d0d6e978c983bfc6f897d453552471ce8c92f5c54296b4d53f2dcdf4bd435271319) (br 140 (k 6 12 0x54c41cdfc4943608c32dc5be556b4ccdf7ed2cc3af2999836f8c9b58c733e0f6716a618cf30dfa7d931204c16fafc2dccfa18fb2d60edb060b134b5a4bb31eba0c2c13f4bb5a967999f628dbf2f) (k 8 19 0x5fb7cc37eac5150c1a594bafaba50ea69fa6f711fa1b97ed2ee25ed4448ae229b67646a20df5f97a50bf50341c7eb1cc958907535b77919d5b44d4894a3ec973250a5356d588fd41c32cdf60d2f36cc2b90c322cfb48a94793244d96e309f66f9865a8c37eb047d9be33e0e7fac52a12230ae48d19e63986b12f479364ca17945551b6a94bd19475214b11866d8c27d8f236cdf30d826496295388bd1f661a44529926f9f6619c49798430e845e9b25adc5811feb1448d9224b14546c48b2c60e9ca5ea69fa684b130d3ca7de4919168ad74a69fab53ed43491bea68cf16ab711b6d5455f838b71f7077f97140c5e91a50a1c5d16a286e27919ea307d2d48924572508c36cafc28ec3389425cac5fb31)))
(br 155
(br 159 (k 6 11 0x163535432bb2354c30caf27d7e9e946cb246b78faa1a6ca1dec8496b5c58f27d438c9fa22ab7a98b763d4367d2ca1a9a9ca4adb) (br 138 (k 7 14 0x14b54c79534469965e9b26059252c792dea58f2a32fd43490a1326929512fa5abe52d2f4ed43ae8fb30dc14ce9a9ab3a5754d4d72225f4b25eb4d770a28ccb3051130e92c514b4cd9631cbdd2d5f9c9be9795f49dada6cf42152f287223eca1b0982b9) (k 8 18 0x3049937d3d1b6ff11949ea66f95da1a9b333ec2fca6d9e7645af66d94359e6711262a1867aa75d4f6327d9fe50cdf29311222ff3ee4f4b2662dd43a5a4e2874b31c63a4ec337d33888c37dce4b397e5be5e2dc9da5f5d68d8731c3feba8b119aea645b9fe9ddac988b72f6c25fc94dfa58bf4ed674bc5a93254d6b4eeba58569929bf4bb18b14bcbf10e7fd2d4348e722c54d50cbf092adea6c19ff4b4ee4e2334b59e66fd1be1466fd252529292a8f392e35d2734d6b49de7d62336b7d2493a6753536ce2536359d3b32d7e50cdf28c4ee929ca5214361614dda6a542564aa49ba5324a94a9a69272aea9b71a585c8716494a324c361272a6a845b672a6ac67b09)))
(br 140
(br 153 (k 7 16 0x52cbcd4d3f2ea5dd755acdfb39b65756797a8751173a5a7e52cbae2d735e44bcfb67a8dc444567a5af2a98cb4bea369286a986d9f4a59fb9b50ea36516ba5a8633c6de6db129651a5e6d92a3f5727d362cb50ea3611675855f5ae961974b9daa69f9b7311b6b3a769fcd43265dd465e9fa9625e6e9f664d456558dbe5d5a56c481284c1546873d) (br 129 (k 6 10 0x36c52e0ea19fa4c53550d2745d74376d6bca64a190750e964a89f5f9076dad449d3583bec304bf5dd6e1472f90e57d2d9edf) (br 126 (k 8 15 0x14ba8d1d232c2b28b0ad74ba8cec41e97432a2b5867acf516fcbca98b5d2e76a3a86958df97d246399e1774b2bcc7619674ad6158dbe30e7630ea60bd4eccfb6996ced4579a3cc452ca3246b7d9c60afea22fd4ba494b28cdf625792c7750dfa5dc6633f2c217ec36c4a597edfa4c9c4a68e9fa6291a8652d4951ca5aa72950d272ed7e4c6eab383166294a4ea3a86a4d2cf257ccf27f534c5435185caa34b2fd670c3a5ace6fadebbac652ea73149d494382be5bb1ccf37d0e3994737ec74b5ae5f5d) (k 7 16 0xdf20e888bb604bf17f516fcec446a26dd1c19f7531ea26da97432c212263ac34b58d49889b62fd4ba1acf5d17aa194750cbf6fca452d5151dbea1cf45a932151e2902b8b02992da5452a5467ac12fc305835fa7bb117ec1a7b9d27aa48bf28ebb890bf6199eb1abb756f8b8aeeb5d45494d4b8a529ead7530c75f9b651d7563a186097ab52a69da649db7e0f3f))))
(br 125
(k 8 16 0x494619925da4f390c79dabe52d6e7f9739a8c52dd272bc1c52729592bb15e5db74df1fec136c5ba46c79cc1c24ac5304dd5bb0e4394b93ccc4a5330c7b68f67fce56e133629765f98f395189de8461c8967464a55639114d52d3b255638116a4cd533f8c9c3d85719295d5355319293d2d4924e5792763cec5dd1e0e18eb116eb93744ad83a3ad6a9a469db25bf0914626c409f4b95b8fe54d2e28cb75785a9770710e4da8c57d6ba5ace97add9218ab723d7e14d5b932c5609252e45356e4db2458d6ebf6f8df2a283a4ebd15ec56e8af2dc5bb14870a34398231b2447afdb7030192c5244c12856f3d49d334ee9a13251b14a10afa856ec918ac19c860ae5bf15)
(br 110
(br 129 (k 7 15 0x122a8b3d951625996a629b265972991274b97f8320eb3dc4a9907a891a5466a25e8693dcc33ca3dcea254497dcd3362a8693e1c2c4816292b29e51dbf2f4cea2525519ada44e5434cd3ea98a3b2c7b5ed2b679fe21e5f5f058dbe84d1d07a8899a36be41d2562a874b) (k 8 15 0x2647d30cdf29aa1ccc37d1238b82da95fa48c75dc3ed9e675113261a865b9be49543546674b292a993baf9254d6e62775152525a5c9c6f972324b9309394954d0cb37cf6264b9328c92e6da95d44e214a67992df286cb495222dc912a248b2c52ea294b7da116e46c950236459d4b5b6a29289528e72c91715facea592752e9260e72a5889434f4278f7390f6489734d50c249da9a92891322a19e85d98f4f0a531d925a94309494df9c862a6b3b196638fedb17ab79f8b736e4f072c616b51d8d2336e724a4a1ce52fa58db4ad7352e4e12f28dc72be96b761ca5c9e66ff))
(br 145
(br 159 (k 5 9 0xc7293434e49eb7c5ba726f82dd62a5d753992c243052a2e9625fa6a2fd8a2fd4b2564afd) (br 153 (k 5 13 0x929b6b394262d7458aea6dcc5354ed3924a5c9713fd5d98d2c9898b5129ea99ff3d) (br 132 (k 6 10 0x2edfa5ad2d47574a3a57511b2bd9432fc4cad2a1638bf2c5bf4928637e7652e92b905f9b6a5d7686a395d5c67325) (br 138 (k 5 10 0x12f36c4e543a4b0a5a57250e7b4b1736f2bb7b25e5453550d539e8b94f692df) (br 126 (br 168 (k 5 8 0x50d2f4ec3292e5a8cb46cc45f963792769516ab4b3a2ff22c5) (k 7 19 0x52d434ecdf4442d43296ac0aeac32d6df18f498fa5f9a75d716c2ace21c733fe5f5da582e55db88b5bad2cdf5be9ea3cc4a5ae3255e42bf6d6157fa5ad69da8f69595350b5a5abaa394b9296b51d675766339)) (k 4 6 0x131574df2929292fae9bf07296ff))))))
(br 100
(br 180 (k 7 14 0x9d42433b07584df2a34d849fe2862b3d27288a2abc8a6459865a93f57543490a3a5e81b7c84a06cb41ea23188196b074cc9d986df4d9034cd2f4fd6e5866ab910316e25536b1c88b1d093d5e49d2c6c21b3033fd8240e6a26b3388c9441d2f5367aa48999467117a5c906c240d1540b0222d624cc8b42542424c2cce22c5) (br 185 (k 6 12 0x13d68d7f2e525222a1a0e6f89c5cb0a9e91192a545ca7a92a6269286839be92c0cc116ea1cbc99a4e5f8c19eacec1a5f5f) (br 190 (k 6 11 0xff4bc4e53d4d98aa1a4e50ca3831394ad0f950b562aba2d6929ea4acf13d5267219f03659354f60e2c3034cd15979395256192925526235f) (br 195 (k 6 11 0xc34f4cb2569ead69da8c93a06bf256a1e0c99d9c81a668acbcc69b299867c24ff1bf0345536524b0ded51468d90bf84916a314665ad53362897c1c67a5e86445434950737e4f4b) (k 8 16 0x11531d27139b0933a8a633d2065fb0b6712581a2263a2a58539545994553d99cbc88a4a29ac52e585189636a2b0cf46f986489465ad2488c952a585512e4a6cc4afd24a9ad6afc96062d6b751d3931d334565e12b494f488c95834b24e585514c67a4953397899a0634a5ec56a4b0e1440d5d4bec2b90c4b1b515852a60cf440ec29cc9451e0628f0331e5f31a5ebc9caf6b798e93a86b3a7a978a4a622a73192c0c92cbca8b0697a518e585319e93397ace212b59be9298148b1a5aa66952569994d92c0c256929e91192b0499cbe979b17b9ca2a4558d5743ea13515ed6f8198e14354ede3eadcc759e662c45daf73d2fd2b939395351149483a1288a2a49d6799a5498ac25ad4957e72a69495855f5ad4d92c0c4fe92a6ada92a7ac1206889032ee0e63a668acbe9791)))))
(br 95 (br 180 (k 6 13 0x2128ad8d6f19695ad65bc0c19ca9b2e9771d3f28cdf5b8df28f4e314b95253f1bf3db393da3892bf4db4558f4b) (br 185 (k 6 10 0x13b5ac5754d27693db45ad858a37e7a53cdf1be5bb0c37ece4396e83988c3425034464a37cc136d734b) (br 190 (k 6 12 0x11149c61dac52aec61cac63b2c2556a6c9495754221245986fd2d4c728d8a3136d5d4a8a5f615c8df9e8a4e05614464b4b) (k 8 17 0x84b146fcc462d24950c12f697251be4aa4a1fcd96293f98a342357a4a96262994b909398f4ba78cb52e1251d7749caeaf3b945a8463a4e32cb749e06494b5966b1a9e93986fd40cd1b525ca62ffa5ad44bd3db1aa29ca2a2de064ee4e0e36d14a5898a5a98242543492e4536ba889866fcc53d08769caf81c9697a50b78192b58cbb4953b9398e364fd0c52552522cc17e9226c9e46ca34a109722cbb49dfa818b97fad47e9b68ab1e979b0a3b18a55d96363967196b78192b2ee4e33cdb8ce54d974ba7ee39466fadc4ba1c7f9866fa9fa706fdc46fc0e6295a7f67182929be88c9d470934456b57c92a7dfa8ab1e97910fdb1a2a27cff295155d87ea5f634ed1563a0693846a86911625e9825d9722c4b94e94a3291a50bf4a38ee4ba8c1e465a853e5897a32d86d91277e9fe81ad45ad477ea7e8ab1e9787)))) (k 7 14 0xb9525254c44da865bce4684db9da8727092b0dbe30cb163a5e284c51f56e136c72ccb72ec912f4c34f94312a910956091248a627d67bf433cdb838cf27c9b4b96128549197315b931a3c0c2c58a2bd721faa12c491a4895205612464b0916d20d8a30d7216e97b0e4ba0e832e662ff))))))))))
  · exact (br 93
(br 97 (k 7 16 0x8f2bc958aba423f95e953149d24e9b2568f27df62aab098a95494b15a89ea54c54943f18c9e8fea5acf5f64adc57d1c0caa7d2d2a254c52aeb949475535292647ea4a4f1aa799e8c12d4b93545cb252d90896c94892e56297) (br 109 (k 6 12 0xabafcb50bec9193770c9478be4f95e23ca12bc6f4712d2fcf6a58a9afd2d2a6674cd4bab95ebfc9c928611bc8b6496749c37a4a8f0c130861a9a960fd17571ed7e870c92848f21e9707) (br 108 (br 74 (k 6 15 0x4b441cc128cad355f61d51622afb4c96b6d04f962fb22cb5266da412da9ca2294a2a7ee043f6aa628999e9a45269a8a850c1e7a7ec243ec994395e284374f88b3ed2ea5) (k 8 19 0x2853d16a50cc4591948916e7ea2281b1446831aa6fb4b4bf2d55a14afb2fcb519252a849a105315e4a1328bd20d8a4b5136d142bc8a158450cf6da9887edb58bb5057a0d42584c5448ec4198a9e87ea0d4391088a42c5419129e88329542284777f2465f8b71629b17eaf30a7ea5aa55092f2fd124258b49292908fb48cb5628b55697c0fead524a17d97e648c51336d2a896d2432516998a67de444e5f76d988b6ab4c52eac8adb313486abecc948e1271)) (br 106 (k 7 15 0x12518492a5c212a52049b28c9f5c9124ab249917b67d330c6a9d5e962b443ae496a569ca56ce5b4a54c67a2a3339796b51becb3af62be962392f52c47ab92e494bd5bc8c4e9274959f3689391b2506359d0e5991efbaba4251909305fabf15a24ebf9284fc854b4bc93afd72b5) (k 8 17 0x9714b5aa7c8d21c4d60e48535243254ca5e5188725d5afb11a1fa92cf52f232124d5274cc2bedb21425f628ca12be948a2795a96d425312847991adc5096d7daf4438909849e853a689f4e91b0910e908ce5194d2f53e47bec4f91eb58385c96184cf44cd3662a4f219286292b4b1fc848d3218884fc1c88d5d471bc8f0de45a1e5e1446292a2d4a2690fc3492c1f963952cf5f10650896af89fa598c41942bd29a4bc51348c65e954a68b5484c65ea6c26ca32a5f630a1d6ec91254bd1e5188725cc962afc7d90e9197e2947da544ac9592c1)))))
(br 153
(br 97 (k 6 12 0x1ba6da962d95f570af23dba15edda5c9c52cb16e95e3fadc3753e5b95e3f907372966d95e9b8ee5bcb4ab87b26d6e9bc8c1fe4e2427f3ba6e4f96ec9) (br 103 (k 7 10 0x272bddfd49254bda8693917372929ea4a1ec8b4ad072d0a32c50622e6e36d3b929552b469244c54952ab51b636d5e2bd16277271dc1cdb645cdd66117074dd464ad6edd1372dc8710e5ba6d4623c43a8cc1458b72ce06c9) (k 8 18 0x1270ce872be3eeae83a6e17a5ca846a97afb0c5aa9523c94ac943a8c36c771f68741d4693a3c45a961edf641e762ae9bb14d53253b172876da7c7d9b655c9194a5e9fcee1f67b55d4323e4e13d28d213fb2490b560e4f66e2beb9b246daaf2d2f628db7370a349d9228d8a5e8e645bed234383fc1c8755c3fcdd231aa7340d3eb30b55e89ba85232f48329697ad5aa25a5a8b592b04b96d893af5ba26f5f4ec8727641ca37d9369f1f6bd62abc52d9b185371f5420ff3d4bd4b28df65aa461f73d52ebe28ca5ad53713d4bcfe57946fb0ff23628d548d2d18afb5c8c548cfb2d57a48cfb2d434972c560852e6ea148c9bad5b21f657d7b18cf695b14a5a5ebd6e8c5ad6a5af64faa695a8c41a6e12a4893efb4ae7a51a5e7f09b28e9697c0d92b7)))
(br 129
(br 100 (k 6 11 0x4255d504b59c8db2c4bf92a8c29b252d48751cbc4e54d8496a2c52f2fe4ab70bf929254552d5ca921f542d525a5a88d4b4bd928fa4b51558542c1) (br 110 (k 7 17 0x2134b2d443a2cb5a5ebda9656ac52b29442d5756a86162a6aa3395252728ea6cc4575164ccf5357e8abdac7b1625ac2e4acf15e494ab9225aab57edb286978b1295fa51ae42d54f98a6a5c53192a12c50b14ad7e52b6408bb694a35dc5512c67298858c2e4abd) (k 8 16 0x5ca133d85936a5b14c1364272579aa56b3cdb2e4c136682a11673b96e5768e4b8d515e93b6e6e314cf36cb1b496736cb1af8cf3644d8fe4fb6c6acbe820c12c58a5cca4568bd306ab3909f6299e6d97331a5ad429498972b54245cd054f0b7dba9ec38a0b3eae9b92cabb0eb3a6e2b2123796a3b067b5896a9aae9b9ae962d26cd044a972b54265626e479469f26ebd1fa60946cf4588b24c87286abace2392657e4e55d0ead0674be6a24e4ea1b54b38ee116cfaba3db6bf08756893afca326ca1136b5608ad16aa0adca4b04a4d0c4c56afd13d859b7256784b8ad4f6826f13d4b97f2515a4bd415c8bf92ad5ab2d)))
(br 147
(br 63
(k 7 15 0x272dd18a5e95f0d6fb5b906479264d95e26d87671f65097a6e992252fbb19164db163f656a1a773d27630cc14ecd97d89ed053b648b1bed3b9bc8485a76a9a865ed3b2bf534ad4359906458b34b5262bf533ed2b50d861f66ee4c7dd5d5edb)
(br 87 (k 8 18 0x60d2d0b58c6094afb15a6790a62a226094b4f5634adaa929fa14adb52d6313252beeae5316635926418889ab4b29a77a70b1268c6949fa52cfb6ceae2b1b658c438b641bec2e15a92b04dd1b67db0cc529dfc7da5a6e890b05394948535ad5268b516adb374d92f4d3aae5eafcc64e652375fa67282968a1374b5a59534ae164d8c530d29295f6b71214d53d294b5a09ba504b14d65a364a57dc1c4b8b64194122d424956a2125acad7b16c6b22d7e16e88a0f4b6e8c3375f68f) (br 51 (k 7 19 0x85aa6358c67da563ed2b3d87b39adc6f0c1a5a76959f60d77b1ecfb18d8f217534ad6e8710b12a60d2c50696bbadf2b50d6e7722c1ae96958d5325f68f175525aa6495318c62bed2b5ba5c5a8fb62a4c16b4bdf9f69b0259f46f22cb8c2499116b5a5a863d97b61d775ccb759d5385860d04b53752d95a76cf1252452d5a89d04d568c694a2c92a76835f936db) (br 69 (k 7 12 0xbf8890a60b249326c2cd2d12ab52f5fa575418890b58d4362e4a2c4b38392528582cf14b4ad0642d574842d5fa4c9834b4b88f3786ea3c7b3b99e23d1150c2b5fab08adaba2255e874b5fb0c1834d495434e4fb2874b2a7115f93652d86db) (br 45 (k 7 16 0x9594b1ed2b62adc5ab549b2ccdb2969db3c5b926a19667d8f66db0ca5a767d8ee1ed439585f99235927531ecfb63c266967d98c52e12a09327dcad6e4d8429212fdfa3d91f5313c6309f8f2832b678531ecb750c12ab7a58f75361894d8c3a9332b1ac9b4ed6697) (br 39 (k 6 10 0x2ccbf1dc8326c7d8375f9664da3c870f6a1a96ab8c61ecfb618c395858cf6a1cad7e6ac3b1ac9b3ed634ed6697) (br 33 (k 6 11 0x5996edd0dd5ba76959b6832566dafc9b11e2e6a5a428f61936fb27a5f991a5aca448b3ab848afd4bbd92d2fdfa2dcbf6c8c9277373ee4297) (br 27 (k 6 12 0x54c2fd43958ee3ed67632421accf1ed625fdec4ad6e24d9e3ec7742d5361d2c2ef2b52d674792b52e868382fcb5af8a6968a6a8669a09832b42c09ece3194395d2d6e73) (k 8 19 0x1535cd4362d2b2fcfb0d92d521958fb42cbf3b85abed67631622af413ee42147a9a76b19ed2b2c6fb5fdeca186b26c419363b18d2b5b89b54d2b618fb16e6b5fd2c619061827e9f6872cc9758d7e6784acfb438debf30c9326c4ad7e61a5cf60bf3da1c831669724c3db0c2e1eccf20cc324c9b1f88733cc320c9326f4e17e5aa5b2b26c59af6c9925b9bec5a92e5f99e4dd2d1e33cc3a185a9bacf838af8a6968439a521a09832b1ac5ee6f0b0c5308a64c9865a8972d43b5ec63b89834b26d6e73166499361069dad4dd678ee524c13743b36c775f90b0ec632cd7b1ec9b149374d2ce9832b5b8306969e962b726c4ae7a30562c312158acc3b8619f6691bb64cf7873065659afd2e2b)))))))))
(br 165
(br 87
(k 8 19 0xdd5a4be97b6152413a44db55a2d6634d0c32f616a89375530e7dcf485aa25e82a97261b1531625512fe9a556fa1b72f4c52b4e4678fb62ad66197f4db685cdb68214d5a4ae45ad4bcd04bfb28fb2fe7b21574bd96a6ca0e3550713861b74db364bf31456b54d22a2bf30cc52dca635511595391734db88aadb4ad4f42a5865c9ab4d2652b0924657d51a08afd9c979da5e33cc51469b169b6aa4b75466f151aa5ba5e8389ca5e8b2f6afa625c9bab51b66e96efb12b5b952c3c18306d667a2c305175d282ae9bc6e96efb30c972d)
(br 69
(k 8 18 0x28d7a5a9624a982cf24cc308361a7ca19fabf1863391c1827ed5d2f5f8c1325464d99e870fd5f986519dc64926032a55fac3a2260d5d864d83f6ae298cea195abf4f82c57e4e96afd264c167a5c27cb110e34b74955f97260851ce52f30592304bf6d84c56a5ebf5113059e264ad304375fa859368f61d1c5e8a3649824b96d15b4354454b04a313e5e982fd5f8bf0d24a90ea3292aeb059e2b4c161cdc5c8a7cb52323c9325d82262b53059f07)
(br 57 (k 6 11 0x4dc9be4cb797e7723c629aa60a1c304d53386eb7adc5b97c6296f0709e28e9bad5b6cf0c333ce2608be30d2a33c35afcc130e6e18c6a9869fc389f18d2b3056e3060e97) (br 51 (k 7 15 0x6a9ba6498cb119258982439ac4c8272fca93244d8ec4d98c9fb88b553db71952a4ad82b70c61f4c11a495ab86930495a3b0ecf1f6a085f26c6b0b7b89824ab463b27c77286a9cad2e2dd7b42c5056ea1a17394b442d6afd1e85ac2c4aa6c83d0c9e25ab53f4990fa34b0e2fd2b095490912e67dac3ceb47da775523e2aa3) (br 45 (k 8 17 0xef5723d430dd256ae9b9575355f2649341ea654c4edbb1e21c692fdb718aa796a64a12953189595adc31a6c95a6ea3877ab982c3b3c55cb8962b71fa95306a63044cb1e5351ceec30451b9f6b38b121cfb63c9e21cb73b9b64844396eab92f0926462973411b6fb348fb2d54116aa09f6b389e3b9b7711e8b7354bf2982fe12ca8b7bc8a63e96b8316e5a9944b2652a25a9cad496bed415758213d579788717c972fc20d2e43907b393c43b6c4bcaf0ea3) (br 39 (k 7 11 0x187186bfa7d432162146b0ed3f5721260a773730eaba8695b3d0717e17e3ecb5154e453a089cc2d2b36c47a6d6a2350b26c5895a6097f390d55e9825fcb5157d8bf19e2957e648a77117e6496a2fa926917e62a5612a3) (br 33 (k 7 15 0x1dcb72fc5b86b23c776dc47a552f548fb42a2a3709f4bcc1858d6258b75ec9f33c76a9877304876dd5c2d56e8390f6f0c33ee6e2fcc3a3a0e27c4e54627d8f5ba8737064c247d264d6618bf28cc31ddf75717e61d1c18c9f5bc1ee20d61d906bf314c32986b18667994aba0e95d3d2a0ec9b09d8f1dcc34ad8297) (br 27 (k 8 15 0x7da164c86309d7b0ec9f42ee283adc2dc631dcd69585f9ac7649b3c858eea9a56c312b5b99e3ed864ad29374cf364d695111214fb68d7f23d2b6199f870795480e15a2a4e9154883b27c774b825d7e509930916e62bec9915a5c98ab53485498afb265410b77d9325adc47a17fb725c4dd3eb386b3baa66ddc4a633c5b99e651726d9b26297e678fa5ae0c4b2652a17c859f625a7d6718adb17f2bc39371dcbf55c8736eb741e5ea3) (br 21 (k 7 15 0xbeb3add070be17cee67a0f5709f33e0ea3a6f872726aa22424b530c9b3ee6e30e8e8389f18c6498a679865fcdd5f75c3e88a299326789f5ed5336eafa0e167dd5c678fb5f9874715f5bc1ee2324bf18cc333c9bc38c52b4b930d8297) (k 8 18 0x15c3ed0e6f1b70efa35edf66d887258fb2f85f0589f21e0e0ecdb678fb264b5608b742d5336e5f570876d88723e5621c8f1bd3e264fb1bc53b3a6e36d7b27c5fab86f23e0f870db9dc5f5bb0eb38de1dd7b54e0e43dbc4d9f61ac9f18d2b26cfb5b8c93560e1f685aa63babe4da8ccf30c0762ba6d462997ba1cdc1ad3e7d9363ecbda6cc654d7b27c851dadca98ee1466784e3baa70919e3b9f4993585f9ac762d4d92fcc31dcc57dd5c6489f5bc1ee21ac3256e5a97e6790b4ad4726d87831aa5896a6c99e61994af8fbaba0f4f4a8fb0d6299264da0e3b30c1d8a66189d8f1dd2b6089f28ccf3ec2717b51a16678ed2b26f0e97))))))))))
(br 87
(br 177 (k 7 14 0xa3a7b252cf4d41d2f16a2d54230dba9b9f65fce4235167d861cb4fb85d5c4bcbf6eac2a4a7a304cf29ac33565b51058a2cb72e52b364c36e9425bc25489589429797a6ace56a0bd30d176b4ad7efd16b2dd074b8e64292b4eede494fb2fd3751e732108db589097ec3315f63ee7715) (k 8 15 0x48d5f35648d2b3994623d9c51a1c5a9ba7dadc5acbfcb96e971f6458a3a9acf0725aa0906af97e2fcb56d89796dab28c45d4d397d85fa2ca336c20f5651beed666d7309790a7341212284979ccdc57d6d66d53459472d1b659aa645bee1622a7d897ab25e5b17e609868b25f0b91d5ca9aceaf85f9f76725d7795852b0284bec17ec32cca37ddac2ca5ab36afcb509a9b6c4d65a84dcc619264bd162dc8c27d623165e4e5b69e862cf52f0babe4c9188b42d2343aee57d2e8395f22c51966458db30d3f0b48eaf870b75dea6afa76b3a0e2425fa2c5b212db16a5256d968db9bc2d230996096e6e97a62beeaf7b))
(br 81 (br 77 (k 0 0 0x0) (br 183 (k 6 15 0x12b4ecfb2be7dddc96e1d671f6b741c9694264a1cb58649ba96abe978581676b1f8f649af67f0531ec6b19ed6c5b6eb3ae6bdadd07166bda5df757) (br 189 (k 7 14 0x17f375dd6751d0707b16c8b439f6b98de6797f9f1679b89ba2d0b41d75af90b5adf67f13e678fe90ace4b496e0d674850e83e1c33e723ed7ebaaa24e642494995dcfb8aa5cb68bf60d67ae8fb0af263ed0a4b8fb42c7b26e2d9f68b27c45afc7da86db59e7233cbf24aa95749b9377da16122167da5d399084c9ec5b22cdb2829abee2b57) (br 195 (k 6 12 0x36c9cb2645966438c94f89f4b89fc5c2d731514e68eaf9514e55f0b96e96afd48676c5815cf73725c5f8c51ed2efb63ed61929f59e1651c7da1d3741d1625a975dcbf59e5763) (br 201 (k 7 14 0x9757e8e1fd5351c979b96ebbdac18a7754c9f4bc2c25f2e5faeeb3cac1febe5de9afb09f22c9691625cb79bd4ed60a7d70d24a8a69c86d96cdc5b166a9d7e1629aa089e5fdad6342cb9edc5055fb596b19ee649e8c42f063d8bf23c97b5ae6b322df619c21df70b5cd4354db757) (br 207 (k 6 12 0xdb5ac2de6e4bc2c36ed6b9a2afb15722ed6859f695892cb4dd5545f96efb4de72256975c47da6e7f12e7dae69b93ca92aa9bce44dcff5d8492d2fd734ddfa1ed3b3ee2b63) (k 8 16 0x5ccfb51d972fc439167dcdc5f99e1de0e3ed6e1397d85c992373d8d69f22cbf9bedc6ea5ab3a0e4ad0725777af8de4ad6741df616b3b2bedbb2eb39ec50d926e8ee8b2d6fb9b9fc315439bb1eaf93d5d52160e8e4deee3069ec25514e49bc867657f16325394844868f2d858456aaa8e5d370dd9caa296d1df62127daa39748490cb4849f690dde569726eaf8960f69725a5aadc8f1abb6b2f372fea613d64507a9d7cbf0ee5faa76b45a862875f08719ea73710e478ce4496aa1dcd6b6d894a829ea5ca90ff5d17f50e6ea0ce436d53af95d4e5832a66e167834f52f2d16baaa8296c86164853918abb92e2dc571ecbf23c9751d661fc972784f2ccbfb39b76b0870d8663d9474d44fdb9474d7464590b5c6cf632428adcdf757))))))) (k 8 13 0x50c9f17f53064afc58b3d1648d15ba88b506437b25aba8569e82bc9826283216ecbf5d6f62dcbdb3cc32cec62a6bf5ed750754a57e589ae462fc9eaa48d17e2fd69cfaea9ed4c2fd872345dac2456667848acd862cf3e2b46acb496bf5399e93526b23504b5ba85cadab5186679b32d19ec990c2c26aa0c845ba9b3d26ab1629ba6c854cb35b91a9ab54c55f890dc49ed345054d90a7a990efa314d5b93d2c5326a9835316b218b6a998d86fb))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, true), (92, false), (132, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, true), (92, false), (132, false), (127, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, true), (92, false), (132, false), (127, false), (107, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, true), (92, false), (132, false), (127, false), (107, false)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, false), (143, true), (107, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, false), (143, true), (107, false), (142, true)] hsym ((((((closedAll).2).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 143 = 0 := hmem (143, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, false), (143, true), (107, false), (142, false), (127, true)] hsym ((((((closedAll).2).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2.main
