import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2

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
    ClosedState 116 238 (0x1020090000000000000000000000000000, 0x55c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x1020081000000000000000000000000000, 0x40000055c770000000000000000000000000000) ∧
    ClosedState 116 238 (0x1020080001000000000000000000000000, 0x55c775500000000000000000000000000) ∧
    ClosedState 116 238 (0x1020080000000000000000000000000000, 0x55c775541000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 154
(br 93
(br 86 (k 7 15 0xa51465399a4397e850898e8ae6b27e93d543550d589415b4a76696d29e7a5793d978619ada319a91d549e2cc0c2953d224cf86a04494a74492e528cd35e068b0c28e95e12251c94a720cd532d2e20ca71626cc653d49475215123654abd13f86aaa4288555533918874bcbf67aa43fd96339be518ff5f86795f373fd472fd0317f271b8a35653d266b11febfaaa5eb3) (br 134 (k 7 13 0x28442aa4c90b74b87753d1926cd94a64632cd937d2559912bd050e15495cd196597e9e99ea517ebaa4a8d96e4f596cd2d22cdb23c879214595184f9fca30932f4bf328ba42b656229ccb2fd9a13665af52214e4da53234fccf2cd52504bf29cb32a441a9e4494f5b33d4ad5) (br 140 (k 6 12 0x3644cd968513332cb746cab3fd7b254743ea5a25c692c47922412946599123c962d95e8a69f54a13328d672f4eb54354b728ccb26ca15ea06cd) (k 7 15 0x9f9664d9aebd3346584be46bd2469d0a34d6aa5a14ebd668ad99ebc865a8b563a88829f7553596bd4467a26693b553d336aa890a32dd6a528535972f2c4c34f4a337d7a428bd66a84528539feaea7aa54f851ad5668e89b35d49123429be6516aa111d659b25ba257a1f47920489244b10b35adb55d1751d0f23e9732455d44af5aa19250af59b25))))
(br 108
(br 86 (br 94 (k 6 12 0x252d4a8ea89045925a890b244cf496a5e8ddb4be9929eadb7903dbe8a564c9448d1b4cece167474ce5e4ce265767b19) (k 7 15 0x29c14144a46aaa4cab1463f8ce7b4a842a246d5b51623c49c35452ad6628cb519c8b1b4b34fafc818af29b0d3d86a21aaf2fcda4652f4456611e869ecaeace4a52b246f95e20d3324cbf4f8d524c67818b52bd66cf097559365797e1beab038a1487558ea971567b0b264a9457851a36931ed7e894a8339ec972946122493a370d3b86d294c91848922697a3691c35160f652aad2322446d26cf29e06cd)) (br 106 (k 6 9 0x5999e66956bf2d4464a726d7a28c8b2c57e5aa7c112a75e99e23292af5668302e8da955f8bf5899e91) (br 136 (k 3 5 0x92ad52d33489) (k 7 15 0x52c5089244a8c6b975a397416497a54895ea5a5299a5ad346199e48d2f6696a7119a528a35e96aaaa145e9122f4a1554c933d0a254bf284a35a94a668b5334e2142d7325293d91314aa325c649aeaf19a5a94a9bc9d1f250b12bd9a6494a5a9475e8850bd2bd92cd2d57e2f4a117a9d14b49e4a254a39ead5af1b1925f925232929924fa9c64afd7adf))))
(br 103
(br 102 (k 7 12 0x8ecf489554d52a69b91e26d796aa36ad0a8a5aad6f92d4955e48e7eb18c909e9b682507323dab44f55a49247578dc348e992102832a68686d21636931264e906af22638b0c4bd064ce26ab568549169d2ad0d53c0d21) (br 111 (k 6 12 0x44d55465471515690b1d285252261c4812bcb356857ab54750857ab47964843ab55244d0b0d2caa390d92a5aa50f25689d89919494ad24562d5) (k 8 15 0x1e6222e91b25d5a42c74214c9226ad8d8ad9fc34a521a56966d509c90a9792948d2183ccd3f11324e96444d5548931cd6344e722c47d42c6c1ece289a5da2524949f49d26f1d04bb44a91c4858ddb497a0f3d508538a3a373344d7e9f1169face4a0bf4fc6cd12264993e971ac9eaacc32cd5ab521a529aa4cc8e975535116bcf5551474cd8553e269789361494aa67aad5ac0c46cf638a722cca75a90a92a1a41c855293f12e54ccd7540d1b20654a4aaecf44a51d41d2546d0f4b0f64193659cbca5a0640c834f9ad5aaf)))
(br 148
(br 90 (k 7 15 0x2b4a14f456a724789caad558887b5196683b44bd15ac927aaab0c489a2d51665195e25c4babca32acb368896a27392457e2555512b256182a5a2bcce555495aa931a2aaa4a618d16a8bcaaac2b45259c8ea48ac44943da0ead6494235d7a5f9aaa7) (k 7 15 0xdf1be3f962d12864296e324d7819526588518664c0e0e2dc48ca741d5ac92fdbf0d1520ca50b0d5e950a13245996e64b7d5b250d14f56351d252fc9127a92a9dbe29d5e2b4a1548d14951229adf1ae64abca91a2854eaf45990a2fc91588b15e8d14e81e8caad1664e962d12f5521bf0d1466fd5606d5))
(br 153
(br 88
(k 5 12 0x494bd1ae55afc1aebf29c915ab54cb2b441ccb50d4d494d52a6aaa387f956d19c95acd)
(br 83
(k 5 8 0x1562b5397fb3456a3abf2a6a2b24cb05192ead4a8ad5a88952552d5)
(br 68
(k 5 8 0x2aad52b4bf2f4af40c569a25091d2855e5e97ecd)
(br 63 (k 6 13 0x2a4c9294bf2bc4a9425f992b51aacd19a0a920c9566abc9f569aa6b856906af6496e2a47328d969d) (br 58 (k 5 10 0x56acd6a6b96ed1324cb2f42b55e4a9462f596cd) (br 53 (k 5 11 0x2f446d532dda26b97a6a9452b5215fad4254a1579165b9965fa425eb34649af03) (br 48 (k 4 6 0x92b24d52fcbd09328cab5697ecd) (br 43 (k 5 9 0x17c95525a264893b44bd324d54ead45b9965f8c99097acd19b03) (br 38 (k 5 9 0x52aa4bf0b368992b51aeaf0e67f9aacd0cd35c50b24bd578d72856e152d12dcbd599969d) (br 33 (k 5 8 0x33454a3250d94aaa935123b3d146324bd5796e15652b44b72f566354cd28d969d) (k 7 15 0x474cd19a89b223364aaaa935111b649ae8ecf4476228395a5184b95ead669072157a6a9921928992ead17d6e344b7324bd6b8839aa5694654b44b72f566335271532f63d5f4fc1f17c9f28d969d15e2b4951aabf3256a2065490242ab4c9668649aeb5354bd0355697a64b342d4d52b4a32bda28c97a4aacc5e99a51b2d3a39)))))))))))
(br 88
(br 158
(k 6 14 0xa15359a9296a5e9a26f97f4717a5fa4a9f5541256a2a4cb5e8b528e4ad70bf2dcbd6f93a2d2a094a6121a9291d4b58d553459aad)
(br 173
(k 6 10 0x96adaaaa4ab50d186aa446c756897edf0539870d3455a9c8d13ab346a99a5688daa4af33457c8d138690d59d4b44eaa37ccd2d64b51)
(br 178 (k 5 9 0x92b5d6324b554e46897e6b9124352f4660e59919b48d15567f47) (br 188 (br 163 (br 84 (k 0 0 0x0) (br 90 (k 3 4 0x1275544599b2527e95) (k 5 15 0x1aa68b7c2daad284a78ca2697a4ea4a1a6897a9c85150ceacd))) (k 5 7 0x21a569945696a9119aff21aa4af491a5e89a42a7)) (br 198 (k 6 13 0x2270d21b4f16b2511268d5486a4a6697a53d244b527555255a8b3c64912fd2f4b527494756f9195252720e9fc3441a26d14e4bd14e756695347) (br 203 (k 5 13 0x19d2cea7c34c89132524692a43551465a925334d1465554369a4494a59919556d24952f4660f47) (k 7 15 0x15517f49d7344e1a486aa92a927f15586a4a5699a5aa4c3364aa4a1a89a5e90a9c244938ead12fdbe10650a2653c654920e9fc349ba2641b44bd4e48697a689d59a14b1b4fd2d49d5512a66c956a49cb34fd5347)))))))
(br 83 (br 168 (k 4 8 0x28f2515758d03a3a5f1d19a92c8523) (br 173 (k 5 10 0x25d6317a5a9533f23289c0c649665fb7c4fcaf40c4ed6386a8e325aa2258d038ea4b3d) (br 178 (k 5 6 0x2871d4bd1123b2512e5296640d2f4660e4950d4b67f47) (br 188 (k 5 7 0x89a87191af2527e6ba072f47440e32a5a262a73f9290358e3b47) (k 7 15 0x37c25d3f3ab34a92d429697c1cb38ea5a335038ca269d14b40d3f669072cd3f54a24206b1a770d2acff29b538c96a888cd908beab2c935e4a20e97ad30d2077d1beb1cde3b3d2a6be93f62d5358d3b44e1a58dfe25f5761d7b58d1322686aa6a2c0c40d638ca4a96cfe8f8d))))) (k 7 15 0xc916e20ead2dca564b7d0315aa928eaa8b7163d18fe9d8d6aa9ec971431f63254a5e88c1d5a2b54d29592cd12f49da261992b5196689574bc61c1d7750d5a5994346e231d1ae2e6c958c5a9bed8a87471928ca875ba6a3abd))))))))
(br 89
(br 146
(br 134 (k 7 13 0x26ea2a7e17e48d46d5146c9146dda3aca354dda88c6cbd234fe52bb33c5d99eaf1276498622ca325ebb146c933d5a25ebb2048912ead255aa2eaa287a96d1c968caad15a51aec09b4b51a4e5db257ad9) (br 144 (k 6 13 0x5dcb4d9324b55745a9933d1b25a9f46d2345aa54b88268facb304a35d9911951964af485aa228ee64da7add) (br 169 (br 111 (k 5 10 0x12d194a156ac46aa34791b265a545d9aa6796ea5048ac4790e6d9a391f514a7b8976bd) (k 7 15 0x2f4d533c7306a99e8ba5a7252d399fad4354a3ab48f27d7a24ca744c955a996970aaa8f131ce3e279622fa5e4bd391ff572c52e14e6ccbc4bac67e25d4b0953999b04b88cf364dd30c85af50e2f4f21b2ad2f4c34aabc4c8bdc48afb791f64cff5fd8759d4b4fc3655a64932659ab2f4382da66bd35471102993c8b8abaad2f562bb)) (br 159 (k 8 15 0x2bc97364bb0ff56c7fa53234cd76448bd4648953a8c5d8a722546790b530cc96c919539269528e9c9765c46d0ffc8d755a4692a18261d1ca3364bb5e94a3fcbb19537cfac45e8ad4e467222bb6a8bb33e8a11a64b22ad254b52f652558519774748d45cfafc17a61a9c5a97e61b645e94ab133e8e24e61b657133cce1feb133d5a574cf36527648a8d1d655355d1323fc9e2bd7e58dbc26ede9995e949ffd70251e58b5bd02949ff895dcbc7f96b4a5113fd764f92f59537534adca45dbfd92156a29ff6b56c2d46d5e932a4dccc3a38ff9ccf4a394797a7612d6c9465ad1cbb277554e5aa25e9dd1d39949295ad395566f4b) (br 164 (br 110 (k 3 3 0xbb17687176a3) (k 7 15 0x2bcd908ca46e21beb14ccc344cbf28e8e5daf4304c35ea341ff475ea545dc745f90e5190b24c49afcc333d1e33cc3364bba2956b513349cdf6092e5193349c9728d6a06793aba4592e519bf4720c9392e519bea5a7db224e918a319666bf13d4b24e874bc5eac576d5)) (k 6 12 0x12e5195ea713d2ff1360c2c245be3052e51ac425a8c9f44d2265fa2444a3295a395a0b14bdbf4728c9fcd8a35bc9bc9caf64b64939459ba4656d935be5ebb))))))
(br 134
(k 8 15 0x9f2b562d5324a7126374c33554e15acb374d14e828c5ba3aaad5264915886a95b0367aa4569aa5e97e6591d51d292f4b74e8cb538732b27944d2167b7c4a8bd3753a324bd28cdd37d4e09f4e94b0737c43ab59eaf1ba5297e25e9d28abd25ea5a6e93a46a565843922909465fa948d4c8cf28a67cbcbf568a31e521242cf2fdbe2b48715abf0ff17c790765e24d625f96c372328ea4ebcacaa8a520a27564d2997a8daabb1460c9ba9d65ea2a9a44cbf2aaa8a32752325fd155a2f497b0d3a19307175515932f37c0d4c9a694556af42be0e3d932c34a9294654919e21c8b28c935d9064fac441a044fa2441a6e89ab49da6e938ad97aa2a6a6494a325389f5fa55aad9)
(br 110
(k 8 15 0x89b54bd23a9eaa689a42c12225689f519136a986292952669ea52a344c99a169ec85822b55226690b0ab292ac11a2d530e0657a744b9862dc975489544c9760860cce0657a4c3aa8a6a96a182751825495e95294b59e84bb04b518303182af3287921c3267e97a8d033ba9cb988748c5ac4c9127521818b54849d458aec444a50ead57b3ca296a6a83397aad1494fd033387e97b54cb438a9a7e278ca5eb5416c91a9a7ecb3c92312349e9f490814de4f0310393a477f24699cfc4ce468ea4e94b132f518cb30642bb)
(br 106
(br 104
(k 6 14 0xab2a49996b270bf498872fca5679128b07944d9e94913032c4979629703cad65e899629d05fcb51d3681b55a3993eb144cbf1e497b4aaea2b7c27d334ea1655481aaa8327d62a3)
(br 140 (k 7 14 0x4f95a5dd65912c2acb5aa6cbcbe91a44d3a25ca33644eaee9a25ca32ecd92765aa2a3b49176535b2b2aaa8edc44e939b691a5696d2b3492b65ab28cf6169a4cd39a28bb8ed9c5da168f86c994ad96856cb6dab2a8a8eaf4518c14a90e2eccf17739a6a8a1474796a3b032669f8b10d996cbd7753) (br 164 (k 7 13 0x12d164752ec2891a2269f968dacb6fab293443c7428e3b8511a8e93b5510726d3aae883a0c9fa692fa291f8ea542c48796aca4a8972ee9a8e96a6511a36a3a4e94d1b485c74d94a96a71176aa9274451f4f8ea1d4834a92742d3b4dd134e5114beba10e898e96a7d) (br 176 (k 5 7 0xa32b638afd2f0df366262ed47030d24487a40af443a2753) (br 68 (k 3 5 0x6c9be9554c96a233f) (br 62 (k 4 7 0x27494a229caba9fd551d) (br 56 (k 5 7 0x2751d1be20576257222c4958185892b55107aae467e4a511476f2ad) (br 50 (k 4 8 0x44d034feaa2a465a2659675a996a3aad) (k 7 15 0x9d2351d0bb274a92065a5a91aaa85a9d454ca4d908728c95c6a52295b3552c84a91a408b355474bdd48256ab03ce92948d3f5742fc95164a991a2693851aa4955a65355477220a91a7220ab522cd54a0da48faaaa9a26a6ad70a2ab294cd2f47d11476f2ad)))))))))
(br 142 (k 7 14 0x4cc68d14689e468a8c44c8468947551825f97664899a3e859269bc449bc1c4fa8da22fc83b44a350ad4a494e1eca92dc4867a4f52944a32c127adf18250b2d3a950952d46a2d44227aa71419ea75612ec4aa24a2c6582bd0934ccb72f4bb33cc9818679528728da2ad) (br 94 (br 162 (k 3 4 0x34460ac22ed5b3d) (br 166 (k 5 7 0x1a2a52d4649472b4c94a8a742cbb2754a29cc92ed6b3d) (br 174 (k 5 10 0x2c33d614ad0909d67a4493da49a250dd4bab3a60d943258242d5a95) (br 178 (k 5 8 0xc1584d108fb04b741e8e242d92ed9254c94b06c73d) (k 6 15 0x12744ec33d614439465fab41476098675324559e8a55e56132ada1539e9fe755694268dd45d49f615826497540d5a9512f2ee7ab5))))) (k 7 14 0x1473649f2eccf22251b447f96aa28cf32cc3438df25e26555851b4a5588a6a5f452e2369525529697962752ab850815fad46797ea59f87526f3f296ba1bf1319e872c4a32ecb71753a96ac181894a668fa7a4592e54a1d0b28c9d2c5a2ad)))))))
(br 159
(br 146
(br 134 (k 7 15 0x569624f9932916290b3c2975330cfe4bc2b52330e5e5f9ff1a132a4d1d5b4a52217eb3d1c875455ba2a42bb0528ee5e93f4756c6e913295da8c48d215d8c9636524859edf0f250891a8d9250c49d4b3da0ec954cb133cbb5697d644c95152d5e94719c9f15abb33cbd6ab6451c7728e91a8cd9485765e4b7af2aad755156856d46a1aa6a3a46d924c5795acf2ed92cd) (br 144 (k 5 11 0x3e9365fad48d13d6094a64b74953345d9ae64a8b2f0c935e7a2f4d799bfcb89933b) (k 8 15 0x254b12fcff0d51aabf6c9625da8c2959f5f93b4a451a0f47b395f9eccc25526196ad409ba375922ce9ecce227fd0c569294ec5d94c5d982539ce9629c5da9b6d3fe7b5309198651a9c91b7ccda38156df28cc353d1cd79e87b25e58a7ac128c53abccd9986495a4f9aea7948cd8f8518654b68ead15a75244a3a7c2668b5395e4f93651b2461a6630e8e91b5db230c9f18248dbf4718257dc4cd449b3156a99ab6b146c9073519865e45b324df15ea64bccd28e6747133be98b6851b28d5f4ccdfa3851b74c164ca448a8a5a86a8a644cbcb12b4a14f66651bfc65962365a9518cb668b3ccca39ab4997c8d76bd)))
(br 134
(br 106 (k 7 13 0xbd29ccb09f5895acf2fc48d4e2449f23253ab57e67b645f9a2498bf6c99edf12d50551568cecd2862a6a1a072f3fe5a54e3617e569bb47534ff93a6e1554b54d4c92dd088dac2a694555a4d1c6cdbe462932349ea22f66c9045895e52bb) (br 170 (k 4 11 0x1231472eccf5464690a4edf246cb50d07) (br 82 (k 5 12 0x3fc4b57658d1c176a39cd0397a7649a6e908ad32e46cf25a2ecc997a8f3d) (k 8 15 0x284c9154dd2529686a2ae246586f94665b24d72ee521b29ecbe3696d844f4d73265e93a42486829da64abd3451921594a0a477f123bfe9576375225052d5686eca4cf5e42c54b94a5b5b596c624693d4497a6e7fa4ea8d6cd96ba8e8512397a329097e48483dbc56e35b225f1bb28acc8ea2ad897b3eacc8cacc653b4b68e4846b9932f51e7b4512fa6b1aaea9248d1b2c527a3ab628e6bcbd374867a15ac3324cb949274ec9ec8529b2853a3290cf5512c529d285f98664b648ccf68a95))))
(br 110
(br 144 (k 6 10 0x50d074dd1f5246784115d078fa934d23e23f45a6aa23adb4a1aae97a232d1ae5a94aa2cf4a0a9a608c12bcc9544c3838c155e2355) (br 79 (k 6 15 0x2bcbb16a27489519762eccf2995e398a3c98a319ccb41d3d4988942ca72ee864f49552ea72929a4b6224aa7b330a34f50350d7685c9c609495d8e6c989549a671f) (br 129 (k 5 8 0x4be66a3a7b2d11155d2f998d55bd535168f2319a4e5379e95b67c6c4f57727) (br 94 (k 6 12 0x2a5470af94a669ba5a30c912d4978dea3938a322c872be46bb47c0ad3269a5668b434dd3d15a6496b0794a3ea711f9ea970b) (k 7 15 0x9ea5eab26ca304ece57f126c994a664491b67abc99a3e85b34a3896a8c95335454be66594b52b2a5a5eb292ac6d7497d144a96b3d949453352985894a8f3d5763641d1b8f8aaa7abb17655c2d1f2764ea9)))))
(br 106 (k 8 15 0x4a5455f42f65228f294dd1f48d2fa2a736d2c35d051a5e66d8466ed552819615e8949322bd87232d222336464452a81d544b56526b0a4b4bf40eaa1af4d19a5fd552a2072d5954d254ca40c95388449274fd35033ed241474d32d763a95a6b8ff5353e2fc7130a5697b59a28bfaa8bd2c4cb304cd5552a28cb12f45e86d66ab49526e071909cdb4714dc97d24b6ac2a4cb491a4f5525e5197f455a86793e3aac451962bf6f867ad496ac552d1) (br 102 (br 150 (k 5 6 0x2d48917a81c6455ca32d552ad11f339962d55ad1) (br 170 (k 4 7 0x51c48d3347d2168a074d) (k 7 15 0x485119eaed393242c5a2ad1424f55a68ad45a9a2568a5162d19ce1464a723468e7524268a1446541568eac2847d4e6197f3d64a542569a46d0b48d215adb426c8923e90a9ccb1c67a2c73d4a93958cc92f54219c75485a3651a24a8b0cbd1b09597c467a46ecb5d))) (k 8 14 0x136af5267251cd788a5e48b4428d3d6090e5899628cd95f85c56a8c94aaab043b8dac329658a5ecf81855a751f24d372b69bb3cdf13d57a3ec332c52ac5a25849e9048905a9767a4a57e6525e9d3fd52ad2168f9628c9a2464ad3454a465493468ab296a32cdf25e85b24d71bf4715e528c94a9075ad349694a41d6aa2d8411652946a73e9963254735d2a32c9544b049b894a668fa9c5db2d37a283096244a2c609d5514aab67abd))))))
(br 134
(br 108
(br 86 (br 93 (k 5 8 0xbd22c2d2bc458ee890ee2257a3525ea5ac681a4e970eecf) (br 103 (k 3 5 0xdf27d1b40caf) (k 7 15 0x9912aaf12eab2a25d52a42b0a10351c8d194b4971ee8a4b64abd11655b5c51922558a72ad9ad529a919ae36ac42bcf61ecafa686fa8c9f24aa73349d2be0e36b249d93b93a521b48941e4a253071b491c9722112951ec9f2ac8bbf92353a26bf))) (k 8 15 0x33d071764d19248d764fa9c27d7a234cd64922591aa4293a29d9a29d92711866483548d58c8ccf5d9dc25c5f5d99e6493a7d28a3d8bb4293251a4a2f4ab33cbb6a83fe46bb30c5db3d368304fa9d7a29ca32accf6a840cbb5395ebd669224ea2413ea75e99e29c836195e64a3c6a99a14ebd64a5412233d1c836199a4f95e24a3a93a4fabd92214679128d5da8446d255e94e558bd58923578bd648af67976d7155a4a7a969fe429250f72f46c97cec4aa4a27daa6da682c4ee45a4446d2a92a8ac935c66aee46097a5497c95468d95ec927697a449e9325897ad72369f8399ebf))
(br 93
(br 155
(k 7 15 0x57ab50353c9b1be4da9e771ae4a4ff4da9e510de578fe142772f59a6f8cd0bda0aaa4695b96ab49b6a85497a40b5485555ae891125084ea25ae4da9e9e97c48ede5793e0d5d4a4aa2cbd7f27c9793f97a3885355259492f27c892beb625ed5a7b7427d96539424495aa78bc962d51fe3fb34c9a3a7aa52a65ed1b25e8d9976f0d6df3b9255149e484a12c88d9dcdf318df5151b4855254d3ecf)
(br 147
(k 7 15 0x4954b53ef6a68c64e9172f286a5cb42144593f25554d56e8d5494df30d5a4bca36b9494957f4717b18c8b979fe1babd194ff35cbfa3d94569425f9062f99651d439185e99685194d5555bb291baa6a4648c66b768e48cffa4d4432ceaaa94b3d)
(br 141
(br 146 (k 3 4 0xbfa2d1d6f) (k 6 15 0x147b49412973e5251d504a5c69495054d3f8a52cf5b51859eb681a8ecb2f06b95a5fcbe8f4505a692aed4d4d97a8acf5454314619f2fa2cf521))
(br 145
(br 148 (k 3 5 0x5897f4715f412b743) (br 168 (k 3 3 0x141524a7a8b43) (br 103 (k 4 8 0x2fedf2f293675e4354ad97a9a4be8a929bf47) (br 188 (k 4 10 0x6bded9f40e8eb78ad35cdf2fe8b2f48563) (br 183 (k 4 9 0x50d4d53d451195857397969a1a9e5f9bf47) (br 177 (k 0 0 0x0) (br 129 (k 3 4 0x14597861cbe5b47) (k 6 15 0x51c3555397a4aa6a866fa8abb8618649fc674d9af2f14597a4b9f1752965ea6a878f192bf37e8e535457fdec33e61cbcdfa3947a2e1d93))))))))
(br 127 (k 3 5 0xa6d1d2956c97) (k 7 15 0x6ecb5214a45669a6484c95ad5514356d2a5a8b4da394d9e88b15a4c9466b9ab7b10a929966adbcdfad9692f6c9adea18a6a59475b1933d40d2152885355251aa0feb728cd5bdd1d5b146298e66194731929a9d2c96c0dba5ec6a9ba659bf6d1211fc8b4194731e0d731454955a54932c340d9f2f))))))
(br 103
(k 7 12 0x12356b34cb25e9ea4a9ba421928ecbd4528a52cf427a8aabcdc9ec85531b05590e53926ad6692f19b1b25d4d6199303045d053b8390727e6e35c81ab456d5e5e515372df3b2468b27e4a4bd234f4499873749636af0ea50936528a909329e6e9792d49536cd56848e2697ab59632d215588188356a3b2f46c5394256c8d5edf)
(br 148 (k 8 13 0xd54bd5b37429e0e56e866a9623764ea312f50d9f5eeb650cc92f5bb4b12f6197a14ea364828e8f076b854adcbd6ac0c648c9534852fc5e92e95568851ae5ea556e564d12fcdd35cc99797354c8b53d234dc4bd1d619625e9926bc0c6196e6e97a5f9937b838c6aaac335cc992abc29c61549a24946d25d5a5e8ad2148d2a4bd6a8cb15a1ec975e96ea7354ea12ead354fe2b4bd28cd12bc9b14e89a4abf44841d92ad594ab2bcb72f53adf) (br 88 (k 6 11 0x13d29448d21a0a7a52aa46897a5f986af0d1aa9559e8aacf55acd1aa5295b1aaaac8ca541d521a32324c9b41c81a9c41d2353a8c3fb0c83aad9b47) (br 158 (br 73 (k 4 6 0x196971ae61c1d4d2944752d9ba26a7) (br 68 (k 5 9 0x2bca6a5e2553ac304a94aa766adc5d49566af4d712a3294a4fafcd1) (br 63 (k 5 9 0x6199257d6c6d13b8514e5fa945796e4bd1b659ae5fc1c5794b4d) (br 58 (k 6 11 0x4bd4e288972fd6c516b785099615455553a288bf691b42dccb53a9414ecd32cd78e91d54e3690a5f07) (k 7 15 0xc33442beae36a426512e83d142323692eadad8e22be9a3368e951565796e4da949786f9168195ea2c75214be0e0495163b07484ca37cafa6841b0cbd2b4d732d2e37d0325caf52a9c5691a4751b484971445f1be7b1b52a32897a294a6b))))) (k 6 13 0x91a9a116dbc8d5b534dd41eae41d4da5a8c1175752cab669ba6b98697276a6a869b8a494aaca82cd97a268c92f96c0c5188b10624946bd2a4ab669235b9234652f2959248d2f4b57edf)))))))
(br 129
(br 150 (br 110 (k 6 12 0x13709796751b54ab54d37515774717689a8a9092653cf4669ae5e897c8c97c453d485764bd4f3325e9c87323cab8892f2edaacf) (br 104 (k 5 9 0x2f4b707b25d3a91913292b6b4cf448ca5569aeb10ad5a9be57986cf) (k 7 15 0xb5274a533c5db349b09d4a494d5482555292c86094a811b4aadc4e22744ed545eca722589292c49da5ecfc2860ccc99a5ecf12f305522caba409235eca6c2194cf19eb4b0a54ad4b4d554524e38a967aad0cf6a90a52d13336aa33cab1d70a528aaab4b4b0abd2967a8906ab5d121ab234f537490335395b5aaa2d1d535355a2f5ae287474d93333e3b19))) (br 110 (k 8 15 0xb7abe97a42c32bcd71aa4bc93608c93055e13e2fb04af2d5ae27c3f1bd2f334af345125eccc569835654d1e4876a9454e4c104fccd2751b563a29aa8d253d156545496ac765e0fea3334306932f25e578e260cf6362a28ea669ecbe221415169ea328a8e91d544c1a489b2bede53e672f9193d2235190aec204a29cc4bd8b9ea729dafaa2a3cab8e823ede97d1cbb9188eccca19419ba773d90a9c51e7a9c866a5e8f25eab3563a4bc97a1c88b3646514b2d5ca39479ece52317651cbb9ecbe362d4a946e2641d3d4442ee7a89c6e42cf) (br 106 (k 7 13 0x2ecb11628eb5ca6a3a679371951460952589366f9566697a8ca542d652b0b0a9c929445235868a51529446f216eb0d16ba504652d63a17667d35395163219acf2dc66aeeaaad0ab5a9295b856a8cb55892f44cb137d9ed1) (br 102 (k 7 15 0x5ad2467a8f19584d10c6a5468902a52d55a236b4cbd3b49d19a38a52d5773d1a24a9632ec93d1c959ed74539a3652422ed379189ec9d53465235693668d540a95755aa4a3268d55650fe90a6695119346aab29437d4e84ecc317e8ebea9ccf478a74cc932eccf3055633e371d) (br 142 (k 8 15 0x2aa8919232c64328ead12844a5332eccf325424ccc968d1408754a748f204bf94eabaa89ed54ca152c32464bd9ec92dcbba2ab44bc5da1c64976a3568a3aaa328504ecf529619a22753316d2b52f4eca51b6093346c569832964a549ea4624d5b13a126afadcf5236884f5424d95a91a75866498207b24d5e5596ed1324c19985692ac112ac953824e9254a8555107b6ab638b444f6b653ab59e5dad4344a6b0aadcf533304854e8950b5609af3d4654e30576bd) (k 6 10 0x2b6a6b0cc114e6cb0a52a8aad1455693650a7c1be8ca9d8268987630ad60aec5d460ad483d9545948608f24b8c14e95e9559682d7))))))
(br 104
(br 102 (k 7 11 0x56a55550eab1a8e5ea943fd5a26e958e91d32cea14665d54578eb654e9133323a3a89d46cbd3fece25a4eab49e9d6a690c7c28cdf2f5561be56dec8b485535783faad3328cbd6597f0b1fe51d0a2148a2acca4b452cf55a2b44d95ea5224eab1) (br 111 (k 6 11 0x4ea954528e9ea3e588cf51c91d5545162a556cb448c97b3d5a5595e5b97e47d0b5ec744f89526d1f2957e5495a47d6e6791957452a4667cb48ca5a9f1d562d5) (br 87 (k 7 15 0xad16e2747f4f4a5246cf42d5a2dd7b2d0f64b9120ad28d23b3a757b4847f226662542b4a341ece9d5ed5d22652246b52f4ad8592f46c4cce291926b525e9e96aad67c74294ab192932dc892f6660c28ea5465214c92a434ad4bd96555495b3887a993e5aa748ea26524eca9cbc35ab497c6d9edd) (k 8 15 0x1549541d926189556c74a52263c96e4cc4cd072d58b541271b1273349c9f26d924845d5592124e8dc7c998858d92e935bb740e6a992689b3c9b25ebf12658ade9608b4fa0e56b3c58adc568ff226839fd6e4f97e9327254aac498ea41cd52b53a588d52c59e6ba5c6797e498cf25cab3d90a839ce662ad3d26c8f8eab72f4678ea4e92f8f85d2fe526eb544e897d257167c744a5374fa7a3aac636058b551b5597e5bd252193ad4356520a555b2cad2fe164b56227cbf15a6ba746b9265eca4908f65297f0b13e27ca596a7a5eac56aa3))))
(br 144
(br 110
(br 84
(k 6 10 0x1514f5790ca3252a5a8a2dcc5525d1bba9749eadabc85927ab515495294bb89157658b7a18cf4cd1f9793347e0e4a54526f1d8da148e9755068a4f529aa93d2352ac1)
(br 94
(k 6 11 0xc8a92b9a9e9eaec9ba37330a6a369eaee8b290cb4f5295dc7cb89825d99651c2c428ea92925608bb4a55e89)
(br 79 (k 6 13 0x4cc2759688a4abb26693976b733c99a4e21576c929493a668597652849a665db056ea31272eca3609ae4a99eab0d72aca76099e4d976b519eaf) (br 74 (k 6 11 0x8329d1d324c307526640b253a116baccc9753849e529d24c94a5ea74cd0b51b0442dae48ad49994e609863049d30e52af) (br 59 (k 5 11 0x11f9792f42e4ab1aec35cc992ada9ea3aaaccca294a92c6d27088a75299991f8d9464964e8b) (br 54 (k 3 5 0x4e95ec1334b5) (br 49 (k 5 12 0x41d035551652859435054d5d465515259eb044e946c92aa92b344f51e53936b5) (br 44 (k 5 10 0x176aa8fa42d0aa2b04911024295ec908b1c53d28d765b99257a944993d41d4e388fab5) (br 39 (k 5 11 0x2ae525397629e168fb04af334538e24a4fab5322c9) (k 6 15 0xa3334b5294c90a36092266992528a75ad9c60992668bb2454a5ad4c13ab710a47aac47a9c4991a4891e53abca360996678d724447b3cbb26d6a554b54959a32d4a105928b))))))))))
(k 8 15 0xc1266cb37cca3ec656d19211b41dae64dd49b3a9192254aa2840a167fb5c9f0d92058228ac141d3a3cb252b3d09eb04af5396e5f9966c83fd163b93ecb19e7fa6c4f8eebf5d88b1f49b2fc9564853dc465936bb09ea9d8252b2457976d7060904a5465925f9af7741d7b2509e91aa71925d9f44f9076ba3ca2a36bf26e4a20ed7324bb13dd4b227d5257a0e693b242c69a4b8ba3691a3257a35e7b254aad49ea0e534aac64254b1295963feaa2f54f3d1ff25419250b792a7a8892565a2c92aaa770ca4ea6e9b156bf09b92a7a815d96504ea9d2a2557f3d0a5328824692a5e9365fc944a90aaaa4b1964b3420ea74dc715a91a5e841d4d5e44793ecb26e7a9d1331bf379ea9c0e29d6097b291459ec2d2a2549da9c5ec2d512eccfa485558257a557911b194759eb342752b4912a3aaf242af5131d))
(br 169
(br 94 (br 146 (br 93 (k 7 13 0x52d2d28e468af4d93e2c54b48ded1b2929e848a3f7b9ba968de7c438b7de5474a4a68be4bd44df978306537f42c6eaef47a58c19ed1432cd737458ab519b8992374a12b736a3ccc6a9825dcaf51d5a2b5366bb646b92f50d4e338975b942b5) (br 111 (k 5 12 0x6493e419b22568aa72e2af2dc22d924f9cc56aaca1192cb) (k 6 15 0x42c107a3a2cad539966190b2c5ae305934b14e5889525d3d2c54b60ccc305631b2fe32483b5cc3a5a3651e66d921648d6215a4fb64a72c50bbf89b5fd0b64ae2af0a72dd1b28592cd))) (k 8 15 0x5dc6436aae999612668da3e94b054db2860c7d0b44c99c654a37caf26f57233334a9072dc9515661b056b3d25247d1b569292b54251e334506bc8d13516928cb546a94aa5a26304ad2955b2ca52a267a252a29aa36a2691ab6da0cb51d4d3649b529136aa26923346c922a2ac6bb25eabccc9ea1699abe332d0e69495e16cd5514b525ea5ccc2de5e43c7c514b59e95f1b09b2be5e43c8d7625ebb0a296b2f48d76b1a9699ca45a9332d5771f539332ee16dd)) (k 5 9 0x11b254875550b48c4e67acd2662568ad5089b54a54496a47dbb2d))
(br 94
(br 179
(br 164 (br 146 (k 5 11 0x10b37c35c8742e66aba966fb549da3b452468fc6cbd946a2aaeff) (k 6 15 0x35e5e85a333d23eb28bb4ce36dd2ea5acb4374c15a92b1d232968c18ed14a692ac68fabeaeab6aca476ba4bd635053b595578ca6609f1b49b2fcca895b65aa28bb4cd0b47dbad5)) (k 7 15 0x4b5aa2aa9abc92d5350aa294aad25450d9f5157644d164b883b7d4637e964755e8daaf2525a8ea4a8da8b1925e7f9655165285a5a8c88de6c61a874792cf426ea7a8ea5ac72946c97a9e9495f235daae4bd2355d4e2ee16dd))
(br 184
(k 7 15 0x56cb4951e5622870b44aa2146df28e9bd5d4e26cad28ca3e7d76a2c9455e4aa29255068e6cd842965a8ea4b19097a37254b5235da16dd2168fa268c899a3e6d5d51b217575464a17725669256e86a9947d5b4b51123a87d58c94dd9696b48d1f5445fa470b8e885b768b49)
(br 189
(k 8 15 0x8994947858ad35d6251cad324d76c8ad15ac1296a19b2895dc9497a6eabaa2a294d4954528ac12955a5452950d8450e4aa0a1651d0b96a3a49541a2c6449565514a3a8285a52951558212960d9545b492f4dd1346d4a46d434be0f3d061ae72f50c94c9c57c8d7617654aae57cbd4341c5d95eabc8d4e182a352cbb85b743651f2c451a9ca12369b3768ea288da6eb0cf523266d55152d376c627a4bd4f27d465bb7451c644bd435396e6fa2442e4e8fa4acb1466fa84375aa51a6d760c360ac4a71828c94296a74a909f30d8283b64449ba5babc50d0b49c876e9124bcaf21e46bb6b8a32c252d4f3d05bcbd4351dba44a6e4bccd2be46bb47c40a8e91c2e3b49)
(br 194
(br 164 (k 6 13 0x28c8fa3696e8c5353d4b71aa2916b1aecb1a4422d76c78bb3655148dfc5d91b16abb2bf1e46cee42d16d728a255454967a8f96b48e171d0b723b63318d550ce6564b1418dd51a269f) (k 7 15 0x8db5cc958d1d2ec374bbbf92952cbb46d922a4bb46dae254d5c692d4653db190b4a63a17664a3ac6a8c51da5571629127ad9db98d4528a5b9455854d374a1c6945b192248d194bd1b648a72bcd96b89d4663a49545365768b0c6a44d9515765198d475be33ea33658d5158fb189ea8abb8d9dc22cbb46cc64f4e646d06364b1274bb51a269f))
(br 199
(k 8 15 0xb0a7abc9ba50a8c859629ed5cd91759ea32a69ba9527abcaa294a9a96a328ed944f519969baa514d476c2bc88da46bb29d0b6eb5429cb15190b4f46bac6ae28cd725caf5bca3b7d276cc9448d76858bb35d1905acbd595d94edda699a27c6c9465aaec9ba268cb5e7a26d233746eb546ea94b59686c962538d93ad1c305625794e23cab41d1b48db2d79294d3043332f5da3e85a9647d0b2fd123e90b8cb546aa5493a868d93db0d949ea3e8dc963b49)
(br 79
(k 8 15 0x44d190b5a68b5b089560cf5454b4dd0a32ecdfa39ae50eff254745d91d4651b494c6304dd64ce649d1b41892a32d92c49d2ed4628d8d89d745d8bb58cc6375933993d5d5062b5192fcdd51a264f496ac4bf28d13a4edc929639da16a0a3a237831cc8dd8d4344ebbad2268c8c19e9ba294d52d65a2a26fd1d7f35e4a8e8732d249db2831196c9624e976a344ebba30a392ac2509ba8c98d89828e8e6b977255152d146dd4769399)
(br 69 (br 204 (k 6 13 0x51616949b25d8fa44c943655a364fb6110b92a8b192845db74488ea969ba224cb26ca13757614325514dd4b5ae282999bb4d516c647cbb42e3b49) (br 209 (k 6 9 0x2b4dd1625d9b2abc9496a8319146c68e6b9a26b19773d0a73768e3a92d284dd488834cd235d92d6b88328cb748e3b49) (k 8 15 0x2ee36a5a1693e0c7324a8c94773142a292a4ed5746e4a8c9bb2314b46e8e365af1313a4192d375223a891cbcb737c99b2c9b284dd52d76282a3ccd7344dae12728ee74712cb748e3b4910b4ecd91823d94a6ea8f063993b49ec64eee627697c94a2c64dd9185fd1d7f58cd7898dd0a7519b2c6a0c659d45f996509ba915fcaf136509babb25ed728e5ba4651c7693b71454b53b928a72edba8c93b5cca344d6341e7a4bcff42c354cb99a46bb27a96a8a6ad8c5ba466ac7693ad))) (br 209 (br 87 (k 0 0 0x0) (br 39 (k 5 7 0x157364a69ba9527b651bad51762edb2abc941d68e489193fcbf6b91b8e97749) (br 29 (k 5 8 0x6eaec5fb5c8fa165dc7429cb12ed46354a5b496f49d4b2edb2476af5d) (k 7 15 0x519bf471d496a457f1bebb176d71465dc743a9226ba3a6d27ab2a3aa917635cbb6a8d72ee4a6e919224dd968a324e6fd1c752ee7a46cbb8e84c37e8e3a892bfcdf5d9252edae37ca346cbb8e89c2fd4649d2e24ac927a96a3363475be8d8a351d762fcb71fe9797ea3146a5ac6972ca6a8b192b7d1b1237f8bebb31d748c942364a5c2cbb928a72edba176d53746ecb45dc948fc769399)))) (k 7 12 0x25ea31cc9725eb1aec24545b1b1a8eb7c2b72f57cdf5ddbca2c6ca2a5a6e933a38ea4896f4cf1a28f2f57c5f47cdf58d7637c6f97f1b8e9272bebb6bd249392e58d76b79256f8bb2c6363345dade99a5b4712f57d76d728a6ed8c85c769399)))))))))
(k 7 15 0x28e754e42752b1d2943a88da6e2e8eaa12663a4aad5550874e91a4a9834519a5aa8b2d095514a55b96a8590b29d962364cad4cb678a35d897d148ea544ad5582dd11f49d9a27d5523d4753e5a4692daeaca3352f21e3a2ab2d5951d6b92d4749d335362ed5746d3349c9da5e999339684492246aed33939a38da8c46d1f5d99e876e91f4cd0b2c52ad5))))))))))
  · exact (br 133
(br 106
(br 109 (k 6 12 0x518b233922bd324c72942247144e6292992b5115245625aafc25ca7a8e8e41992b31462aaa3418a321c7f4882fb7ca3a389b479265f823d467551d66b9) (br 99 (br 86 (k 7 15 0x4554d14da88c25356288a629512ab68b296a2b8f16230a62c7af4239139928a55622a896298e14a3a662cd13a9decc891144933bddc42f6c2ac9194c6aa46529176da5668a515598a96da6cfca193751547bd894d549bd852591858c95454a58144448aeb61544ba4b479235135d) (k 6 13 0x1254644951966ab23c85f25d2a43aec9d222a5122ab1492551908948c954655962262992c4955d8b164afcaea7e0fa953043bac49d3a96d57458ad651cb5762da7d57592b3)) (k 7 13 0xa2a53615445d99e5597e59cc42fc9ba3c942ec8719c6b22c8f568bb55c8f4d89b5584ed1ea790e67ccc67296aba5ca587e43afe3392abb59d4c2ad36116915f85fa4e23c5f5feaf4720c8a919b6aba2fccf9688733d7abb59d24a59673354b4d89b6789b5c9562b57e4b5551924b96b5dd9c526c24b6d6a6afc96a9aaa972a4d2caaac2a4d65673f)))
(br 146
(br 109
(k 5 9 0x17e2f4b1264b3d34eb4717a60966830b92bcb32d4c152a7c4d9665099ac9)
(br 144
(br 107 (k 4 6 0x50c23d43afccc46666a1d5d27) (k 6 15 0x28cb347d2750cbfa8699a4ebb0bd5d90258a23a90bb1954a66e34b5ab2be94db294588d545155d595571bb599daaa8faa25557fa5a4e55666376862f4b559662c9))
(br 164 (k 5 8 0x2b2bea94586b25fb063ad34b10b117e58d1efa26c995d8bea3c996ba9abd) (br 99 (br 169 (k 6 10 0x22cc8a6cb35ec58afe4d966c9137bfa7cbfaecb396232626324bb66e349da869ba67551325dd135597b47) (br 189 (k 4 5 0x49c91ae7472ce59cdd33) (br 194 (k 5 12 0x29a4dd3bbfab459e76afaae91aa2a1a625be6e99b2493a66bb) (br 199 (k 3 6 0x1434b52924f374c533) (br 204 (k 5 9 0x5f5655654d445291434dd9255d9344efe5daaaa3a6767) (k 6 15 0xa5334c3ade99aae9524651c9d99ec95feb2b295188959a693794d7458b3e66a2651c89dfecebd13b49f26b994749e264de4699eb428d555cd932ce76a6a46a18b0d768e9b94344ede93a67a3)))))) (k 7 15 0xcf4cc6725c52e3e67aecababc6f8bb35d47459274f94766d6615f4b37c6fdfcbb2965da66d7296999766fa3f47a98a1d2caf37ca6c9ca59be99d4f46645614c4a590e8999b53cc8a9a677d654a9d9499ca71e2a2a1dfc9bb36abb2491b5c37d6f55efe52cbb4cdaf53c28aba9a6bcdd4551c5155e5d9be99a8f53bd8bb2fcb7af699d1c52edec3af65f9466faaf7f66ecebd)))))
(br 138 (br 136 (k 7 14 0x59d5709999b4f4ddbaaa94b2fccd9885d956dd3352b3f2622ad5352d67534ff9f96f4fe6e4fe524de4635d474c4b8a7f4d99b44a392354e7ea0a8a9496728c68ac4cd9b899cfd5357662c7262b09314cc836899adb) (k 8 15 0x9bab76118e504b19f92968d54a9a5268db51914f5cc479625aafcd1a495a2b529346da8c82b57a2f5a23454952a8c2b56668c4cdb2fec214aa31a313564db1a2b6a4e8cd36d6c118e6897a2f451d67494fc6ea325095956992c7149465895957aa6b44db60d5c4a6b251ace29298a3296a52a360c94d4c569ba50a32a4c8c93c4d8e12db0a8cab16289a7eb3ab4a4afd7a11398a92bd53456ac49f9bb296885ea52d12fdb6df)) (br 102 (k 7 13 0xc92461635551dbf4d17a5888cb7e8e0a5625bf4d564b1aa9766bcb46f9426ea645c85d95e952fcb93258e08396d1cd7688c96dc445288fd352d88899295592b32d2624b531529634d0a596aa298afab6895a6c458ead) (br 94 (k 7 14 0x2474305aaca46ad689465823048f154a5b0cb460a6424694d0e5a52889cb52754519abab444e62a4a429485da8e8c931569d44c95ac489f2eeca95176a39a25055aa596b7ca39762d58214690b05ba4c8d151cbb296b3a42dd2fdbe59d75131ba8d15e5314654b2d56d344fd4f6e97e48d2944d2d55d5a2b455e9eb9913b095add6089fab49194b948c78985593ebb32642dd2fdbf45) (br 90 (k 5 10 0x344db13f6ea6225add9089f51c6ba972d688bf6da8b1113e3a89f6e9ae64b04969a2ad) (br 110 (br 89 (k 5 9 0x992caba913aaa42328bb28c9b528bb2bac94ac44194ad4a8c990a26c1) (k 7 15 0x1beb93054b2bea192d446ea4dd43ac8c18984b9bead304bbb386112e9b226ab2e488aecc1a98bb2ae88a87593067ec71be14a46b7d7631d83490b086fd069a429414b622bb529ae37c8f6793a2957521555445922aaa2ca48d2945291b4d06d3a94a3290a252969419fa975540c45725d52d25494d14d7146c960c8425aa55ca522ac4f972c788894ae59e25288b1d5a2ad82d1)) (k 6 11 0x33cbf09528c4aa275d4fd2e14aa31acab26dbe26f4d445435da4ec7222ab89560acc58a2221ccf2ad594454ad1))))))))
(br 140
(br 160
(br 106 (br 162 (k 5 12 0x20b3a26e64bee158d2e4955b4baacec2d3451cb210b1a3a93e5daf4ad) (k 7 15 0x412c489082428b3304b14edf44e962899b78d18e325b6cd0cd254c258ab448d2754d3147f062fec2aaf6f5451fb3a5f4d19aceb1a46d1f5469a40d5b752c64cd31aadb4b69674e85d6063fd7ba4acf2349d314be9b6504b9564da0c7527c29d46bb5e85f68e5d8ea7d5894a6357124693aee9a648b1224a5324bf668c740c592f55b15)) (k 7 14 0x51c5d95a64a94d70d7609b9a6d95850da3e8a6b24ba348ea4f5025854d1f4a341cb1ae24f97664a9c489924f9498dafc5253f8da0ed71612154d8da6d7a4cd1b28c50b054a193032cc4a87d588a6a369544d4ac70bf44d674896744d8257562bd56c54142c9a690a5693d528d7c293d4ccc736eea25485184a52c4df27a58ab6aa4fd0337c4aab62acd))
(br 106
(br 151
(k 7 15 0x5265abb1712c4c153576bd0bb55c5daaeb2d25667517a60ac251e9a2eedb3f19eb3aa65257616260aed7b25102b084a97b3124e9fac52d12a38b034915b54d4353ee2c0a0466d8576254bd2c8bb234cd37ca32f4ab2e4c6902b0ae2b33ac34a6ac2a8a629294d2c5614b61a435315eab42ed1b86a7ea8a4ac929a98a4a96aa2b792354d2d9fa6627f4d43592db)
(br 127
(k 6 10 0x9dc7d1b48d274c463d4c968bf29e762fcad2c4cd93c34b4a92a892d2ab23b38c766cfc27ca347c4993f275c8833251f5397edb)
(br 145
(br 152 (k 4 10 0x5eb72d399e9d96328cbf51cdba6b2b0d51555) (br 166 (k 6 12 0x86927a4ced3f10dc1acebad44610a7a4eb19fa92baa8650cc2a2e849fa925e912d094e5257252b0438aa25258361) (br 162 (k 4 5 0x6357d2f44a93a38d44ad) (br 138 (k 4 7 0x585692b43049f5e99a5296349) (br 134 (k 4 6 0x585b110349644b12769f94333cb1ceecb51) (br 178 (k 4 7 0x2923a99ea9a748d176bd) (br 196 (k 3 5 0xaaa058525575) (k 5 15 0x54d575256915b51027485636c2d4962c0aa28110258e64a8e1549bed5575))))))))
(br 166
(k 7 14 0xa504f454a74f8a7aab6c81aa69fa1a66acebab244ee92b3a069fa1a23e9fcb51b0711470727b88c1c9cc2125c199b2747d2dd096740cbf60ca7294b960927494c1b092747d2559ea23069db0ea8b5aabc366347)
(br 169
(k 5 8 0x24b8359c96a4acd26663a06db44c4f8a72e8b358c9d3354a2955a2b4cd435933b)
(br 175 (br 134 (k 4 8 0x24e9fa8655d3f9dcc5495551b) (k 6 15 0x4fd034713a2750236d6251ec35527e4cccd6ddc56954428f7d92a3f495d56d24ea1a67654c4b093ba495a4fd4f98c549da6345)) (br 178 (k 6 11 0x36d674ecaa9925e85ed257b36e8f250bd5b693151515564f0d5145c67618f3b49d4353da15861b2d21ac7b0b31) (br 181 (k 6 11 0x2aa8ac9c83a7e4fd55938c22fc5133d67409832d515250b1cb67eaaa8a4b4c195667df53f6561b312aaa7aa286ace4b551455255167e81a933b) (br 184 (k 6 10 0x9d192cd2b52d27e28e066d93f40d9a5fd4355e5a55d1b586db472c6bdaae9daa2818aba874793a370d262ab9319fa9eb0855d6252d1e9315) (br 196 (k 6 14 0x206ce9fd1c27e81ced02c292a58b6227681c0d5496a868daeab0b030d45451ec3250b0ced919fa0745) (br 157 (k 7 15 0x525315455521a96a04a51554b50db091543702a890d5255158df42f5063a9a4be97d4f9254b545a3f449face52ab458881b0a62baaa28aa8a86b24254819fb0a5461a155bea1a89a0693c50bea5a81434d8a1ab1aaa62a8ee436eaa528b0a8a96aab2555e8e2955bad) (k 6 10 0x10d40c60b6cb0a1aabacc4aa9281a1aab092adb814b5024957945569545626090d4554598af486a06b38f25fa26cf))))))))))))
(br 100
(br 134 (k 7 12 0x41d3f15b2727b1b48428e869f8cd388a712abf6f93f4c545569310cacc52abcab74d5554783c8c98893b4250ac298a7b4d5155a2635758d3f83cec4693a2e2508e258d3437e9aa9a869ea77754a91b157a6b1abaabb65095b2c84eb2f) (br 138 (k 6 11 0x27abaa4ac75150746c8fa4a8dd4c6397a6dbfc33565aaabaa2c8cb3a066dac6baa4e684b15c55336cff9f8bda2a7b4d) (k 7 15 0x14e6ba5ec1674594a5c0b2290e24a8d34a2aaaa38954869ace92fae9219e93a28caf29cd701777b3b51d231bd9da8e3ed96c28112a9127ea193359677212465992aa6d457b252ba4a828c9592b057ab8ab49da8e9784aa944e98e6d92a90d54428ea5394a4ae1575a685936c3111495484bd17a90e564acd)))
(br 94
(br 184 (k 6 10 0x12db299a3354a25a9facedf46e2b4d25a90a9a52922535334b5318ad843465aa887faa7315756146c2c67696a7f4d8a94aad) (br 178 (k 8 15 0x1be81ced2746cb098292c8c496ce495b69e867c951b516262c30d32260ac3254b4ea545814c4b13047a182db1b6792553d15392c4cbf258c1544d14c451624b226296a4a4975adb64486a5b2f1a298cf4ce24a86ac4bf4f53f4733ec8a7a1be856246fa7b4d27691b050634481624c12c94d4b58914690b04ea5acdf50d4d624c14fd8c28f2f86a8aa992541c90b7c7fa8d4e28c854daec92a1a9691b584a8c94c1a3a9a494c1515159189ec6dfed7) (br 196 (k 6 10 0x1614f64a3468b47286a2a5a51cb19ea4a90d342b4911b6c158521a6a4a51d219ecec4f54a868d72eca3a76912c54d4864b2f) (br 202 (k 6 12 0x2250d4946fa7697891929a44f50d4b68eafaa6495619d9254b55d4365e8124a86a2ab111aa892298982908cd2a29298298b6d21d0866a7a979aed12448ad8531484d225a92a1a9561486c55634d) (br 208 (k 6 13 0xa9d145197e6d9624aa424865b4d0d7a6a92b0ada96b3466a94a2896e0cdb59d7d5e4c15869b1516b5856da397696a8a36d8258a4251d5158521a69472b67725) (br 214 (k 6 10 0x15a44a42c0b732530428e6be052192851eba96c950db0a04a4af2b6a7a8aac4454a25449294b614c521349634d) (k 7 15 0x1314ec4b62a4c5512068a2269eada1f4672fda5b0a04c192d1c4860eb09be56bfc147b08bbc0a052192cbc51e4a4f52d494c15762ab127a5290da28d12462a9286c6c66ba8e97aa2d12445197e4965f614c5213485f68e6b95ebfa43251995a456ca7ccdf7631558d34a29250d19ec55315168e91aa2545314869a3035d4f5215365fb9)))))))
(br 178 (k 6 13 0x51e4aae8baa55b5451458ad353d1535362b2d2349d0df21572309a225fa113fb9625422629da7a90a5b072629ec6c5dcbd6217697ac52a675030d) (br 64 (k 0 0 0x0) (br 82 (k 6 10 0x35162baa5e20c754bcbb18e24634b452a53ab59a2ead128431ece4eeeaad41d1b1a260cf62a2c4a394750e8436d8507491c48d3614864b4d) (br 166 (br 70 (br 138 (k 5 8 0x86ab46f8c756ac456e84911275d742bca84819b6bcabaa4b0493a5b61) (k 6 15 0x1451d41468da8723524bf9af2f4eeea48d2f4ed0a35a6dc8d474ed674fd21a289fc8d27486ab0d4f49d0d7ba90a31d49484d126295216aacd)) (k 6 9 0x1d497abb254f4baa8e31d21aa8d792b349da7a9793b4f52f4aaaacab0b0d11ba3b6a2374756a462b5078691b4350a23cc736d9b15)) (k 6 12 0x83a3627697a367123caaab551bac35851550ea46cb55a951fe6f92a20f474ed5348d5a525334c63715)))))))))
(br 147
(br 106
(br 86
(br 129 (k 4 6 0x504a0a26a6d54a6c34a6aa325) (k 7 15 0xab12551a8691889e2c6d57ebac7092a8d2344d8e95246239360e3614c52f29b259facc96b0a576628a94792af45997663892a27610e371544b11566698489a45321ec3fd4649a4697132890693888e2a936b3c58ca9fe91b0a94abaa6cc463ac438d449136848962a324d13afc3533))
(br 92
(br 93 (k 5 10 0x48c25e58d269a92aba5265ab311251d2948d3e4fd020e5670d24b03) (br 79 (k 6 14 0x550f4b51b69a4694dae94f2fe5adb25a52e9b3f146a5ae29fb3ebd40cc1b3ea58db52d362be9ddc4814492324d7f0d2aa26e8e28699d1e9b25) (k 7 15 0x136499565fb6d3f25e26db689acd03098a469b22495235b6439264789b21c8f25493598db5043391e3fd1d56750204ea37a6c952948724db62074755892a5b475997e591564fd7e8183faac6f21c7b1569310d47e76989fe9b28db691)))
(br 95
(k 8 13 0x16d574cd5341834d4f87f488b35dd249dae2aeca44f9225dcb42757d57692668a08bd2547148d269a2eccd8a848d265a5752db0a24a889f192b12d5b6524c75997a2934d4570a2257d544cd2f6ba51d434a52f9fcc427c488fa268b36d0fa2089aa8e44be08d5d93e814c4b124692134610e4b1234931fc4a4be4494d526a266aed2a1235894691326270d15b47d334f9336482f53e4d99a2f5225dd24a69ad526630d1664dd742f5466d9673fa38c924459aee5f25)
(br 74 (k 6 15 0x1731315461aa4d3c4f94a8927e131a3d351f23f5d54565a4b2208da6d255db6b0a2ccdb2944f966ab2c6aa2acbd176519925ea448112e5596636ac61a2ec98a7f474ee4a9b) (br 71 (k 5 10 0x2929293e64accbd0899465898f471329890251962c9146b79269f59c3503) (br 68 (k 5 9 0x28ca537d031825eacc28eb5305665e9d4639255e88759aec60a7c91) (br 146 (k 5 9 0xb316f59aec91071b08b2d255d162a8ac34d09f86cc53f4dd1c6493ec28b1245373b) (br 62 (k 6 10 0x31c9f2cc9faba66d545998eaed34309025884c926c92d4e2129b6cc56120458966a79c53744d370d) (br 134 (br 77 (k 7 15 0x19cc9244324c727cbb2f48d2166221c79589024d05f5a97a429024896440d235a99a559be5998e2da9919b8b5d98b11adb1b491da89f37cc72ecb3d18bb37cb32acc7334811764fac48d24692712b266a97370b331e8e6492313) (k 4 6 0x28c93324bb27c9d93e87)) (k 2 3 0xdb2cd3f))))))))))
(br 146
(br 151 (k 7 15 0xa4aba9fd350d0b352aec2cd76b12cacab1230531be8893a8b3254b92fc7a4c53f37536312b3254b926cb226cab5daf4598db2ba86af68f590c4d1d7a51eb29117f5ac86d1d7a52ab2ad21a40ab2073559766326d7ad717a5a8db254bd4e8dd132b31c45997a5797e7b37cad868265670d16699c851ec9) (k 8 14 0xad0c14c561a48abd861a9f981586ba4c5374712a5e8c4d855586af657eba5850d16240942b09835d4853d9db244fd5d4853364949aa98b0720e9623757b491515e8a4cc55b58c3450982a8d7461858e453d52ee73fa3d945f921575925690d526aa18e6d962304b12449b5ed245dd5b326c24572215b152cd5b58aa30d2de86d768f590bd2c4adafc9fab6fe4850d5753f64aaa1b6638ea5889b4f5615ed246d961a5ab21569f2257bc1a875d131324992c546398c9499312f5512c566192bf13c6f2968f6198356555a1c344351b24cc3a599a6dcfe8f4d))
(br 138
(br 141 (k 6 14 0x48c11a60a26925252a989ba56af45954da3aaa5a57617f472ed5b136c36cd935cd239f8954c4adb8b1c293474dd3fa694d5564694b44a6a6e2aa56d653d142d0ac268d349eaf49eb268f0d) (br 111 (k 7 13 0x51c4c5492f68f71173a3d949eb249f8b9dfd892e761a3d642e252d8557a4a6f232925667e6dd04aea7ea493dabcec44d59ae85fd1d378682b6c2a7adb599f9b72909b9ff492930dc18d1435b651ca39ff494b4aaca53bac90d3fd3b5067b4d) (br 171 (k 4 7 0x68c355d504295496397d5257a6d9a2c1) (br 181 (k 4 7 0x36c4f67e5653d52e1a6dabb4d) (k 7 15 0x27b3f2b2a597e9ec34c1ab35d29a534db3a8dbbe8d15093d9d94d2f4d136f624a523504a59b69ed374e193a9284b8df73a12b3f2f4c736cf63451e161a59633f36ca6d272614b9f97e9ed849494a9ea9ad112ab09a2dbc487fa6f49284ad3442ce96c8ab28997e6dd86fec1)))))
(br 134
(br 151 (br 90 (k 6 13 0x1037d334a1081be88148f2a2f99ad712c4097a59068d1d9ba699a5e9d4949625e8812f4b34c8bd8d90abb252ad1214ed666b95ac90a3215ae28d495d95bb5) (br 66 (k 4 5 0x534a6b5c48d4b5a69b47) (k 7 15 0x66b5c5099abb244ad17aa68bf23c9b0da5e96295374b309d2c52a2fa76352b29ea42450a35f97a59955922c8bd1551b0a14a91a66a65763742f99a956bd94a695a5e99a2c4994a458a9a8d932bb29aae96f1466290b26ca75))) (k 8 14 0xc92ec6e92e44a543254db294dda9d45da1448cdd56e523469a2ecbf648d158d5442929564b1336ab8517f63c8f53cbfa393e5d992b5122669593254daa94dd290a1434d29b55c2875234c95a8aad348561464ad6d6106add36c229b9521585556aead1762f68e31256af446d345e95ac94a87f931a6a8f653a8bb27c5e902acd1d0a1765c95b2912a4cd3456b26aa13a56ca43a8d34d055d6c572b49f2ed0abdc2b7c324bd9f912a89ba16aaa8b2aaa9958d2646554588b95fc8e9b1b))
(br 150 (br 86 (k 5 10 0x33466a55b5614b32629eb0a9d99a52cfca6a535511a5eb0a4ed4a29aa566b4446932b5) (k 7 15 0x17b2351d414a53b12a3a85897a9f164103295c9d4d75256a529292f5496eb0468a928f0c15e8dd639666da645296ab28999f89168899245b72f17668941a488327cbb1ba7528e4f9761ca957a15e831d59adf)) (br 110 (br 174 (k 6 9 0x5048d18eb7b254d4a4565416fa5e56a94aca9a5865252e149493dc49834bd4ba69312533d60d9437cada0afa60a5355) (br 170 (k 6 12 0x16fa1a363367f41544a0ac34d27f3127ad114daca97494a437e820d199afea1ac32923e9ea9a94d058321) (k 7 15 0x4c44f4b7d669b4948498ab62654114559a495929a94cfca6a7f7b344a0d25219ee54166955ecd14872a85090d357a4080e69b494ca52b519a9ea42a083aa434d94e14525215293d4c4a6d25215adf44c5419faf66892f90a920ea5e9334dc29291473fd7b4d17a995adb406d9fa773d5e93d598a4cf58e4f5a24bc609064f9766bcf60765))) (k 7 15 0x15b20d3b44d4934437cbe32676a8a545d9af851a2a51419e9a264497b685c912689d450b12a091b5b53264a542ecc997a366fcf6ca23658d34dfc28a114d98a5441ae23ab454a149b2b2ac2d3464b7ebacd30a528a514a953459aad1a24f92f6b9766484c99c5365ed72ecc913d819a31b6695ab50ff2e464b7e9a35d3240d5d3455a4f5492629eb463755)))))))
(br 77
(br 168
(br 106 (br 134 (br 141 (k 3 3 0x4fca6cdd31) (k 6 15 0x2af4758ca1a7e51d5f54d2353d374ed3f839a958e9ab0ca49ba874916b50ca331d5791cc466d762d5a5a3aab25)) (k 7 15 0x5eae498a549d2b456866a54ada08bec8d375c6924fd2388a362b65298d54254bd56a924a6aa98db44e9314a6ab65123a0a6288a535d2dab08db31d2346e634d15d2046d59864ab4cd2755d2046d55606335596388327cc96da922d57b25)) (br 134 (k 7 14 0x176a3aaa0954693258d355b230ff4fc5beeaaaab687294844dd4335d63a690258857cdd4f535474ed3f94881a7f2998959534a1a9a9f9af2990c1c374ff4dd474fe5298b7c7145d98e755965251d295e891a6f47a68b2d1cd7acc944de9a4097ab29629f8b1d94ad5c559159a3ae2b1d349895a51ac6471b) (br 110 (br 146 (k 5 8 0xb2a42484bd97b25590895e9334d0bb326065987b5758e274c990c445e98f29) (k 7 15 0x2831b5253d14fa2abaa493d524d18dcbc2f5ad3455da6cc417a68d153d97a4698c4c97a36838952f4d1a6907aeaab2912ac2828942c956529504b0a0451a36bda285edd4a6e16ba9e96a2c329506ab2112350d3f4849fa0d29aaaea48529b6aca4fd29ae85ac867a5965f11)) (k 7 10 0xa0ac71b50d1348436d21a693a9e85d992b309d649730331d5a2ec51644b516a56994bcac290a622052a56b257b25242a0a2222385223752d67a28288d36ba23731584d1446caaa867a5ea3d9422ad25aacb1128f5912a2286d2553258d342549964af64acd))))
(br 182
(br 160
(k 7 13 0x4fe522f4c78d92f88991205492e4a14f642dd17a31d134455b2d11fa6aba96aaacd2c69485d92b1f4451396a8a2e69bc7d1144d29aa895214639b4bd3366217298cb4ca28aaea9b31524fa1318fa528da26c727c4baf494c0d5ad5)
(br 136
(br 144 (k 4 12 0x10752d2daaaeacaa7abea9add51525) (br 109 (k 2 3 0xb933515) (k 6 15 0x15a8faec176c1d4e6ea795928d13a3a867f96f58d7b8f93d59e364c51fb8b1c3563e8993150d8f5d2f6c893e24b4d66892cdd2946e2a4dd1b495156a9314bdbb0313d4a52f6ea5a262ad4b62ad1)))
(br 127
(k 6 11 0x2f48392ec2ac5612cb3113f518bb618c7a1886cfee72913f98a7aa6a523254d4a4c33466f1529a948d597c6c4c4815e8c76dc7c4c4df9693f5e49fca4df4de1b21)
(br 148
(br 106 (k 6 11 0x10d555152aa86a2b71172929442b4c958e05a109295b0725a64ac73f33d15c890db8a445c95a25a97a7f0d38d849ba9aa9ae2ae94750d639fa3731) (br 138 (br 141 (k 3 5 0x63d1d4d4fd31) (k 5 15 0x1752b503a3ababdab2aaa9aa2aa70753c83aeab097d92961a6cdd13)) (br 110 (k 4 5 0x4fd4d1766fcbc9097b0718f1b) (br 150 (k 4 8 0xcf4fc4fe1a5a95b07049c1cad5d98e9fd0cdf) (k 7 15 0x4727c6dac2509624aad490962989a2568db51c64a4464a04b192af457d5d564b1a6f4d54d4f4c48192e5daf6b7aaaaed1cb2b6ac296a42a8f3f83a262ecd75a56f5955d4fe5e28f3f2635d9286919e9fa35bf0d)))))
(br 166 (br 151 (k 6 15 0x9fdccc360d7b50e8e325af0d262bd0bd64977031574fd675ed43a3a7adb1832f703a3c6ccdafe2d4c96b97fb2b0721121a5a371f) (k 5 9 0xa3332a5c0c6ad0e37372e73f13f58b02b0c9531)) (br 163 (k 7 15 0x41d6aaac348dc5420ea19464c92b2d869078aa36334b592d948a91f455079697d92d6489a3e5163625a266cab158491153bea6f315664abd13f3070792a928a819f0d58c1d373231f4541956259572511626546d28b82559c45e99e8114b55cdf83a7e4362b71968a1b0654d8392c1d2f1b65f99a9bc544a8c728cdbb8a931f18ea5c4e62d513d8fa1a21a47c1d1f44d373562a16307454b28bdbecc64ac9) (k 7 12 0x1629296a6e8b8a628dc35036a92521a9ea4a6ea0486a7a929ba6f5eaec819a25eab4125b2aea5ac34954f562689595ac811cd435eb5ca2ad2ac9614c4d55645e96250a62a1d964a12a50a62a7d955d2cb45376421bf258fa7ac9)))))))
(br 189
(br 146
(br 163 (k 7 13 0x694a56249ea9a4b54dd097d536924349f36cbdac91b4fe5241c5f1b4b3295234fd29e0ac42557a3a93a649076aa5215b072cca548d3f5895927e9eac4bed24e250e444f9ae2f4db588e231cdb50e0459d66ae98f11) (br 136 (k 6 14 0xb92d448495574ca2654d65545ab8b3c18dd8ab248324448a7c2267f14b1f23d8e5793e31d66ad09ecfd2f5988fc558e81aba48891c0d43c198390aec50e0645a42d7) (br 148 (k 6 11 0xac9b640dfc4bd0350d265164650d61ac8b1d48bd37481bfaec07abd13f5ea0471246c25099158b244df22b0a8755) (br 166 (k 5 8 0x97ab2e3b2ab112f58e0466cd797b02acd845d99321) (k 6 15 0xd3b2a5ecfcc8ac3452caacd0d370812c57a6a9792f57d47d3d3549ed64b0d959227ab2b271a17ac91492aede8fd64a1d96fe5f457d935947d220e258b2595355595685ec1cdd48daf2f)))))
(br 150
(br 106 (k 6 11 0x33425682389634916f5d9224fd840caa0acd76b918e5eab48a8a1aed5752ca358812abb58e92b1d09a1408c750ee2166639c489a06c30d) (br 131 (k 6 15 0x66b4a39b268a8d7a5a8c2fccd47d46c9a96b78ff3f0fe30e3fc35322c22c9fe2baf4995344c90451444ce16241c349f2cce2434b35751156aec5994327e46af) (br 136 (k 5 10 0x1152eccd6388f28da233643371b72f28ea28992b545a1c8c3099a51a9713) (br 151 (br 71 (k 1 1 0xaf) (k 6 15 0x485912c5415853d5d9ba9924448532d712426576a39a24899c434b337576489ae7128a5290d2e5761e99aad)) (k 4 8 0x1230a3516469ba2647d0d1f)))))
(br 143 (k 6 12 0x11b5052f1fe0a34acf4ad346224dcad505be524ff83c541a289c44bd9ea8297907ae94141eaa91b34888b9a28bd56955949374bd29aea2ad5) (br 144 (k 7 13 0x5044466ea486f91f55a0a5e4beba5068a5355d332a1a8a53a8355948c92954d2f48dd067a27e9eab2ae8cb112f6f2dd192b28a3524a6d0537aaaf237c5dc467acd27ea18a1aa6a7a469fc1c9fd34df9495337d234ddfe2f4d0acb716a59b54cb2b5cb2b265f0d) (br 151 (k 7 14 0x81c6d1327a44d1b4454d4f606a4a7e5057114481226915e856dc475245a2dd1132ee7a27aa4c6e9acd292d529aa28d72b4c99e89fad48529a67dd4d52e365949614dcbcae6b3ac34d0e24c9ab4991837d93455253d2b6270d) (br 145 (k 7 15 0xaa932a6a55612e4ad1294de22a1a368387f51a26dd0a344dbabd16fa185d9aed0ac6a3acb4d9f93fa29432873f94c3483a82554712c5616a955376de5362286b34aaa1ab08c8ae2639a35529b3726f4727f49514b08dda4d05298d894c35aa14d4a95b555e428eaadd5862315) (k 7 15 0x14522b112fa6eb43494f451f02a2d345bd3d8193e28d474f58e9fd04688a69bea1cdd1318f1b41dba1bab0a9a6fcdcb0c1c51d41aac6d138a8a6cdd611555754d9baa69eac2a78bb58d479fc1c40cdf2be0eb7a966e8c92b5639fd0ca1c4e1a554a1a7e41d3f53522b0c35ab29)))))))
(br 196
(br 161 (k 8 14 0xff44488cbd2524a90a369bd34a68bd3257f5c491979fe4a54d565214b464a1b2f3fcf6342579b72f3fd2f3f12f51d112f64a8d9254f4d190a9431cb590929869a22651b2b52509d7a44490b4494a4288a9f412452a31cd14846fa5e7f9cc97d3c5dc3502253374ed034fb741770d2b4bd354dd948db40d4b9792d8892943636252bcb753d43643072b2334d54953f6393f5c5575bcabd1c6467eaaca61a4fd6f6d90d5e642335a323) (k 7 15 0x1472a6b1a9ea5ca4ff05eb257f555479292541d63515574f61a07158b03258acec52d4792c4c40d6f9da9aa38a6c0d6f4fd6394a273714588a9a7fa82a7a968982f53d92aaec95c5639dc84a6a427fa823565292c6c4dd1324aa2a436524b794f592bfae246cbd24b215d95752dae48cbc2ee96639218dac71f))
(br 203
(br 89 (k 0 0 0x0) (k 8 15 0x129494ab94781ade1ab2955d11486c6496d73752c88a4292a8f132a668a0640d4d9ba4251e4a86c6cb7a26b1a9659d218dc7c4c62a94a0622661a42a9d5ca3d2c64dbc325812b5558a9126ec0e4a1b6b3a8c61a6f0383cec22c770eeb3af452a0edb20ea29bb03648bd40d5a59c8b4f48dc0d76111a9aceaf28cbb6bcbc9292d4952e30a5ec951b4854a46d29514d54b481a7694a8f2525ea39fe58d4b94c352198890b7c5eaed4b24286c6ca9cdd3ba6847d4d0d1b4bd2a66fb446f9fe6329ea38af8d90d9ba767fb1ca5a769f27a9ba76a2aaa86a428d92f2f53b92c0dba4ec4353d516066f95f290df94a83211b71124286c6e0e0bd31d4f27cbf5ddbca355c7fc6e4743))
(br 210
(k 8 15 0x4456b4942438381adeb59295ad11b1cdd4b20e41cdd949be1874b37c2badf0392a433b1be56ad68894b51e4a90c4c37c6ec0c92af2a7d2d9232565bf90356892c85762bc45d2daf2f30e33ade54d7358d765bd6363c7c535419ba6290864a634d2b65e9292f86c6c4bdaa1ba6fcbd2d898989b6a5c4d034dd2f8893b0c997dbd114f5419093d4850d8d90d514d54b428e40d8d2186a8a9690d6ac1c18da39b76352e1b311a24f98e4eca1a9b76520ad638631dc9f2f4c75ddbca31aa5bd4786a8b1b9196f121b7a96c1c45594f52951e4b43)
(br 217
(br 161 (br 146 (k 5 12 0xd797a776516727d21b7a962aab2c0d4bbca7ac1c4497ad291a7b591926b976919baaaca547) (k 7 15 0x2772944d1b222aca469ba42a495924329a29674ee7a141b7a7b214a53baab74a38a3dbd8752d63b394b2ec6393ead2f7520db578e6b19bf6f60c932ef265bca358cdf9dcb4908bb2b5835e5479692daa92146d599eb345e5499691352523ae91b4a6aad508d9ab6f4fe467f96597ab210748d316a962b2cb68e46e7a1766f95f071424dec6a5cc4a998edd48cac98db2b522cf59b1cfe530d)) (br 146 (k 6 12 0x13d649aebfdf4c69aebfd94cdafe81a1a63926555b7295641cc8328d7344d036493faa903bfcec5cd6b9fa6e89a3ea5c44b3a929f9736393f47) (br 151 (br 107 (k 1 1 0x13d) (k 5 15 0x129575212559b564b586a8a6aa7ac92449eaed7f)) (k 7 12 0xa5c1c52cdf9da06d51079490d525556aad73f30694cdc41d039fa6f11129505be9bafeb5a23131fe9d8a7d55955d5655754588c8428a67b551563c7ca3a7ea2aca4c5216685267f3147c89a8f378aa1b1b))))
(br 224
(br 161
(br 158 (k 5 10 0x242dd4b72a4697a92ca411addb3b526552f2d5592359a92c4446eea98ad2c2aab41) (br 188 (k 4 5 0x1211ab454b4a49aa8ddc4356aa5664b11) (br 163 (k 4 9 0x55d1b5a5594a55557486a8294a232d26325) (k 7 15 0x25e7fa468ddc4c916196aaa4b68a92c44969aa6554faad041ba81d8d4b6f569676aa6a86397a90b768a555415a5619695592ca448d1bb894549555888d551490d55259495da0e34969aaaa89ddc61a928d51beb4a972d4965383))))
(br 146 (k 6 12 0xb0a7aaab245e56f47e76d513b52d3d6493e5d9aeaad649bb064998646e274715951d55869b6454d581953638812c57b2914b8189f909556d98f11) (br 138 (k 5 9 0x41d7558483a275713f44e62d5444baac2aba22227316acdc98a9286a6f1b2371f) (br 134 (k 3 5 0x4bd2151d292431b) (br 106 (k 4 6 0x11f4bd2918344e6294a5f5d) (k 5 15 0x1555666ea0a7ea5abb114ee42516529792914794d1636dd1219eaaacd))))))
(br 161
(br 70
(br 106 (k 5 10 0x48c91a5e89a3694cc451d299894436d72388ca3ea6256a448db02810cd98aab11) (br 102 (k 3 3 0x1134844b6cb11) (k 7 15 0xbf2946d1317623c995e94a6f888b1cbd3455b2d0bd3254d4eee2aaac646d2d4beca51595554aad9706ac92d27ec95c440d8c91d56525648dd367a4b51346cabc8cb1a5b31a3c344fe468d93d90890ae345277559482fe4c7559e22dd)))
(br 56
(k 7 13 0x484399772d162648c920e4caec5d992755ac345aa14494ea3490288a74123949d4b13261a92ab430cbb348d1485113a9022bcc335cb54c84452a50aecad2bd92dd16240ae23a8db1b69916275a6886cc595565552cacac954d64898d9490c9622cd0bb274ab2b58e31db6818aaae3292e38d60c4f9235d99263d945c4b196a528da4a91a9ab08bb98d1e1ad5)
(br 42
(br 158 (k 5 11 0x4ec5f5eca52f4b51b12a98a5e8dc346bc851328f25) (br 163 (k 5 8 0x4a5592b3492634d21b65253551766fcb4ab9b725) (k 8 15 0x494d55150d2f52d2aa9693e6ba4c8697abb0d188acaaa8a5a5f4d29b75242a5a2666d55baa29aa242a2b24ad2ed5558e1a55463aaa90c464b6f29a27d2d31c92c84d18891b7fa76556824952d27cbd434d1b2eac4869a1ab0d1ab45b88dd354cd888d55568219a4ec94d55152d2f450c34d1b2e348da961ba83b7cc72eedf830b58690d5685ac357aa2848cc94888228c35aa354ad6750d928c2a14b54b4a6d14afa0f55495bb29)))
(br 0 (br 28 (br 158 (k 3 6 0xad2d4bd2954d28f25) (br 163 (k 5 8 0x5752d21a65294b521a98b5496d54889ba5366325) (k 7 15 0x53456a4abd21a6ea4ac9354495ba2d59a6ac4541226978bb31d6f9190d8d85d9af3120498c464b65149ba96a96abaa2a9a929aa356224b6821472346d251bb11346cb8d236a59211768dc8cff1aa92c45414eedf831a2194b5555ba554b5868819290d2f5ab29))) (k 7 13 0x2f4b5324a544441c915e8bd6e8bd5a8b56692552a6436cfe5d86bd954e597062d52d336f24be8ea314a2449f3580e28c36218ae244fe4353d37555334b529525a3a3c4a5255d4996ea5a8699adf09527cd16ea0e4b9255e92552ab4649115d91b48d55496de55d4b5bf0644d1146d25a38cd274adbc9312e652d5)) (br 28 (br 158 (k 5 7 0x16a6ed94a395aacaf4668be419bb4d29490a8f25) (br 163 (k 5 9 0x4a54d57486a5288cb496a94b521a5355398b5496d54889ba5366325) (k 8 15 0x23686a4a349634d13e429714955a5d9aeb1af45d4b5868ada2aaa92b24b1aaab0b54495ba61525669ab112aa969af410639a32d88a7689a5e21a68cfcc755e464363612f98b2464b033b55481262acc464b6516a96abaa291b4969a6a8cd3562235555a091118eabc8c98c6c98c94d1b2e346fa36a585dd4c7718c5da37233fc6aa4b1150437f273bb7e0c4a9555696a214b55ea8a13a688cb65214b526345555ba445316a93f192c7a466dcc58129ace9bb112064b29))) (k 8 13 0x129204b132466dc42d59b1150496a4aa2864c0cd16e8cd2748586d94254d16ea1a324b166d34177114a4c96e9293254d5961a37682752ea44d1bb29214eeaa5a88127e8a44d3b4852f9e8b1445595364aa515e4885799e0e122998d891c1c86c6d0a4bd4747853b256325b472ed462272d4355a51cc9204911634d5652192af45d892aec9d294ab122ad639134a4a3a97256d894cb428903454957a29b25819655554d5646489758a9b71584259b67f992912061ad5))))))
(br 70
(k 7 12 0x12f2362f32f4ee4227a90d1483a229555652dd2d427f07949be2eb2997867cbd4789a370d29a4867aaab3444e62b092f4a4a214664ca51f44d2240a22d5111aaac24ed3744c5dc1d11989315250d4de364c5114f53b36e3f15)
(br 56
(k 7 15 0x97a630d524954846edc4ceaaa4ca1a8a89592869274a3295944554549652750996e93a66a045d91b1d4d72ed2f6692a4e95ab10cf45441ec28ab0298ad4cd3761a4c4b14a9024348aab4dd336e2c927a569214c52f6e921668c719b2192c444554d818cd2754d6d8bb2ac9d2b58e4fcdf253034bd1b31e1ad5)
(br 42 (k 7 14 0xb9aa73b4dc506c649b06a9c1c40cbb838ad5153d29add6f90d6aca49f8d55153d9bc446fa2281c4ca6a82293155954d43662374d594c6c3249fb2a7a434c7204db94ab2a69835cd13a3889e16232525232622a6a1a66a7a2cac9565115353d92c84928c92b4d78690dc69213450dc188690d92b24bbb28bb35e7b2f17a689b658d463356f61d636394927d771f) (br 0 (br 28 (k 7 11 0x23627cc7949414ed294f642dd29aaaa7acd25e56856cbe268dc34a6a82446629e8b59493d8fa7715147b2aa6979315a56151d9236d47a692fac931204b59490331cdb1bb2188c9458a222f6624c47b2952a568bd5c8a3b37312061ad5) (k 7 15 0x43419ec307175839259d11f4d4bc15e63986c927cd751d1f250b53351f11115436364569a978c95654d928dd88a8c5e96a509254bd296e8fa868952d4a566a644e875514a519495095596ea2a868c966b7c259fe529152d4a53e91333ab431cfa4492a534cd9897227d5a204ff5e891324ff2061ad5)) (br 28 (br 143 (k 4 7 0x1fd8719d6f1a31b0ad5eaec8dac6c7) (br 151 (k 6 15 0x2f52192ac26e97d86b6ec91bb7f2ba66dc4d724b8d16a86a9f8317a585451630d37592345af651af3d) (k 7 14 0xa995353e530727ea9a970322a6aa1b3b1aa41cdf356533727e9bc4437e5288c4c556ca326de9e9611458127f3136c8194ab2a69835cd13a38b9ad73f52d4744e2325111434ff4a66ea7a9689864ab32558e772113f9891550559534aaa9b479b85aa8add909475252192a1b1b))) (br 106 (k 6 11 0x9da82a694d97a8e94c0c4ee4a88a2694a5e8fb6c33576335562455ac71636d90215b1546dfebd28eac992b09227f9030d) (k 7 15 0x4bd1310794a5e898506aabaabb114ed2f53642614aadbe36dd1599e921b2a364c58528f65a69214eeaacd10737e5297a268dc3452682be947a696388885584ad1a2639b7119891120689ab4df94a7a2b67641d1b8fc54b29b644c98ac290ced9227ebd3268e2449da7ab14852fac8db51e9a0bd64a8f310c218d8491206522ba44f0b0331cdb1766bc862325))))))))))))))))
(br 70
(br 168
(br 106
(k 6 12 0x1236d97ab9224a9cc44a97aad29288a535d15d36e634d14b28c952fc5194828ca66ea490298a370d)
(br 102
(k 4 7 0xaea434d445491594aa225acf555)
(br 134
(br 141 (k 5 8 0x13735d632eaa4acaa2dc55505a92b4d515559ba7f47) (br 144 (k 4 7 0x595bebb41ca2a9a9ddc56325355) (br 137 (k 2 2 0x37d31) (br 152 (k 4 6 0xa6afb071656d57583ca4ad) (br 155 (k 4 8 0x51cd7bab4b4d20e569bf2951437e5355) (br 158 (k 0 0 0x0) (br 157 (k 2 2 0x20f29) (k 5 15 0x51d5f56d5353e0e91943568bf6f965a6ca54b525451ae56a8ea2aab3f))))))))
(k 6 13 0x51453531526ea429594467a252e0a545652240af4a6902ac8ad94b4494ab22eca730caf64c84a6a52c4932badc549a28b8d153157549446ca48490a3e4853f91c44909a329aab74b5))))
(br 161
(br 106 (k 5 9 0xdf25cbb10328d3e5d992bf08159c5f4ee1a25ca36d97aa725a529a94ee6240c953892240e22ad) (br 102 (k 5 10 0x2aa3465b231931325a9eaab211315651b4cd235352db29214b56b11) (k 8 15 0xa592e9f35c752ec4a511638074eda2ad145204b55964690a5215a68ca51b4867abd17b61d4717132555a2dbca3aaaaca93574fe464c44b8be368df838ffa68a3dd54d5b5b559663630bbb296b3f948df5552f4ec5352a4296ad290753523aaca53d9092f0ea5aaab4759437e0e91a7f299696f29a91d1d3d8dc34aea7a5b5652435d434b88946d4a8aa29294d94ea1025caf503434d14291b53559524a6c853dba949222caa9b212433d52864ac7214355327d030ad346467fa52a12525f2527fd9c90a4694cee8a4cc6395b291726397c4459532642998c72b4d194a92754eeaadd)))
(br 189
(br 182 (br 136 (k 4 7 0xae937aab74a6b344a606a9aba6dc54d5) (br 151 (k 5 11 0x13f1224fe1a68a07291226aa8a94a7a56c6cdb44c6ea7a6dc7c9f8b8d14755d5ba66a5b21) (k 6 15 0x4dc17a6ac360e8fcb5332ca485533453f4f50343515839154fd454f5be2aadd2d5158d961144c16aca48aa8a9fa7a868d158581486534d27e20e6ac5666515298da3e26f0d306422e4ad3565aff))) (k 6 14 0xad4448aa23334f5131b668ab2a3abaa4a7b1f2662aaacabaa6a9699a7edd2d54588c8427b451a2539fe63d55ba5a9615562a1bf375853f27f07869ab2910d5e4dd4f5925353d568bd1bb215d9af2f))
(br 196
(k 7 15 0x4549ec7c5366e99c6c9e9134fe1aa6cbc515a5555ba5a93f869614362a6aca48699a222c919b8d9ec844ce2a86a2629b3d8f88aa1b479690d9085368ab2aaadd2d4b0cb456ac26ec545cd5b9faaaa9a9e96a6e89c34488a260b565251494cf5334b4db34521888949930d27e86d155d565110c9a2b2a3261ab8c841657a5d9925696b3d0d19ea42cd11386a7a56cb65f6d)
(br 203
(br 182 (br 136 (k 5 9 0x374bf2b55d15a6a99b0327c66b6c66b449e99a96a8b21) (br 151 (k 6 15 0x11b4b4969bf1317f51d7151636aca5a94c345662694d74335ae3a9224b55ad12529ec0cdb1b71f1926e93a5e96a66a5b21) (k 6 12 0x21b2d4f53740d3344cbeae2b39b71f46cb0a8ebaa3e999616a881961b1d1d3347e0e375154f63729121436534d0bda99a26d929ae92d336424861aff))) (k 7 13 0xb0ca5314cd1f4848d8a330da24f91f46d8e4a52f4ee424bd2146e06dd25eb511f4867a59c98c869aaab342f6a64a6ba8191f6dc54aa89bd756754d8e81b541aaa6cdd5353e52a59075ad575867637e264a65e90a370d))
(br 210
(br 175 (br 134 (k 5 12 0x17356d5353e0f2952c83ad6b0cec6fad7132532f12f44d92aac851b) (k 6 15 0x1210b7a672f4ee42445074be3e8992f8d8d131c4f68b2194b7463a065eab4b52424ccdf4bd21a6aaa4be36cd1334be8a98a524bd29a6b542676763a924cd494f53b4a6064cdb715)) (k 7 13 0x2fab5b54b132496a637125a89a43652268da4359266a2a7a9888fd1cdb8aa1a90d3437d2d4ce26a68c14c4dd514d52625dc363615abd8f8dd2f4b51d4cd4b6432f0aaa6f215c55d6ea5a4856a8a85868e98a9aa9a9f0744d2f868b96aca415ac7b88ad3b971459674f828d9a5c9ab034a96740aba334b96d8559865c95add335a2335454b64311))
(br 217 (br 175 (k 7 14 0x11f484acae2b29215662213d6095aced155d9493f4cd1b44c88c86aadd2d44867aaab344c5794f55d5e89daf6924451b37d8e4a5334ed3d526064cdb71513f94a422eb296f94566cd75fe5e8dc34575132f662978c78f9038d9032f652a4883ca52f5251b868bd31cad2769fa6e8dc349bd262ad5) (k 7 15 0x2ea6ac365b074f5374ccacc7d1328a9ec6c4f5032ab0d4560e28a9ea430744d1fba8ad675615d5be5d5616a8dd355158dca4486ca1a30737d1b94bfc4a4ad3253d5a90a28e64c34b5334dd1933db2929ba890a0729a28ad36dab2f07b3055a5c9ba98aba2b49d334d5818cd6d8cd68a4311)) (br 224 (k 8 14 0x51d53a2b2abaaf4c921a4a91b5c95a2b6d62b6a6d50a3cb49b9431b869ba8aa7a90d6415a992f6b264931564c1205aaff15a374b5454bd60847d5a4cc1f26ce88198f1528acacf6365165e21b15b089560531305ab2915a5c9baae8ad55545274cd356063353d455b668a431126690933486b2a990737e769788fa5f3d455922630737d1b4bee21a33d4c55927ea3a635518eaea066dc54aea42cd88899a422431b4be8add2d4b091b5858e586065ec550d949595849fcc49da5f492ab2922297a535d43431cbd9891b8693b4455921b2956c55ab5f) (br 175 (br 106 (k 6 9 0x2f4c722489a6e8da5f0d1315faf2a6a9286a5447db65ea9a86ae48694a31ca3af66240d0d254e22f50d489035555d25622ad) (k 8 15 0x4aa8b2947d2114d90ac2988639a3112f54d9e913485595342e4c36898e4f64329a292f48490c4d1bca9334bd0344c44a0f1bb289bc451b5253f40c4ce532144eaadd2d497a764f8bfcbc41eea7521483a5e952d5559484c68aabcbd4789864a9a56cbe370d165a6aea4451f07fc1d77219e92144d1f4cd314eeaacd2367fa7a9fa662cb07584ad54d1b9896129ab0b1c50ac30310354ec298af49fa62a9a9e9ba26a5c36522045fb1d5d1ba9ec0cdb8884fd4b98a3f0737e7715)) (br 136 (k 6 10 0x59c8f2e2ad2e4bf574589724e8b8abb155691b4dd2f669ab031aa9ea2adb1556e8851d59ad1252aea7a9799a96a8b21) (br 151 (k 6 12 0x2cabaac4d510d9f9be68a66575453553381ca4a294557662a48d73267a96c4c5e9a22f5032ee7a5696a2e2d1669aa2fd61345315161b1b15a6dc7c3250da2b2ab28a73256a66a5b21) (k 7 15 0x98b54df4f52d4dcac9ab1f061cb53f5160e9bc346aa664c53dabc4c86a8a9ec6c59555515032ab0d206b0a1b152c33d8392d55545454a9c36ea22aad6749be4d615d5be25448ab4b96a94518f154f637292ce27e7e2071b9b881a7e6dc54dd99a622cadd354aaac3152a69ba630d94d3436cd599a629b94d8f868a7f334c6368693d5152d27f0d908a6ac33f3455d4845367e9bc3652ff))))))))))))
(br 63
(br 168
(br 106 (k 6 11 0x2ec4ea44c90da66a8a36e9a20e5fca53716b314951b86ae4325b62ec9f20e1aa71253232948e0640ec69d93e4a51b48c98cee1aad) (br 134 (k 6 11 0x19f233fd3b14792d6446cad58dc44dd3f50cdf9197158ca2aca9fd1e3651e4b4d0ff4fcaaab6864fd234de4a17f031631d4b1a3a86bb2bca3cfe0e2b44cb75bf29) (br 110 (br 104 (k 2 2 0x1d45d) (k 7 15 0x12329aa2a7a94a622455d92a7e8db1c2e495285413a885334952e8a2abb295ad5327ea2c8d2f107aaa8b71564a2d050210250aecc72bd93210286bb35e4aaaae4cd2541893e2eab62218ead648ad4cc0d49)) (k 6 11 0x4bb6d215245c8993254d62d13819132bd8ead25e89a2219321263234469aaa86d16481a0488f0488e1495524648c997aab2136e4acd))))
(br 182
(br 161 (k 7 14 0x2ced12d5410bcc84c740cd13a883c850331c63a073d2b4d1b38c926542dd2066da42a390356c944be224f4b5556424bd4792b34aca9a64881a8c6a4db59ec657c1d2537e521be63ca5ff0d0b994a228da4a899135f90331cff44d5ad5) (br 106 (k 5 9 0x4ab6d0d12251d1f64976bf11f6d9023692a8693eb912f44d8b58e067f98ead) (br 160 (k 4 8 0x1071953d9098e81b74ad) (k 7 15 0x5656554c98a3e97d349ba3e8183a92b0d24ad2a75454f4b52b4dd47e5ec905d9833f90a3e8dbfc1b5a25094d4a8d131d5a0c9a2a6e9fc84c76e92f9e85ac0cdb31c9d18ead9290720f3f44cdf1beb8cbe1b2909f31d036e9b63449ba4a9e9bb0336e2a51d314bd9b11))))
(br 189
(br 161 (k 7 14 0x2ec818b952c9468ab43a907525023693d20e9ec85494f8ab2ed8e495474be061d4a168b744b53d6898e81a6e4452f90a269192351e4acd05da856148532408ea4a6e2b28b8a6475a686dabd4730c94a376315aff6490717e56c8d630d0ad8993744d1bb19fed5) (br 151 (k 5 8 0x21a6da06c922657a7e68ab4c5986948dd2d4cd536429f916bb) (br 143 (k 3 5 0x375250e6c7344db) (br 146 (k 5 13 0x27e1030359d3f4846baae6faa65595f8388cdd4b44d1b2e747) (k 6 15 0x14d504aaac229689b44c76e9aa41d534fd4b44e1b291076ecf48992905dcde22a5a273d5255957545535416ea1b21)))))
(br 196
(br 161 (k 7 14 0x3552346d2525a6ea7a899aa9485dd9d374fe4a8db1c106afc454d4ee4a8da53031236a99a9e94251e4adb14d515295e5ba3753b276cd9e93b92c84163a6a8571485322e4a1484ea28eaaca50228b234953d27b216489746c5c97e56c8c5cc1d6224aaca9ab1205616ac346e99ad1) (br 151 (k 5 11 0x10d0df46e1a6d8ad37606cdb257f5c4911ba62c8730e06bb) (br 143 (k 4 5 0x236b1b1c4a5ba66c84a5adedb) (br 141 (k 3 6 0x252dd485253550d) (br 144 (k 4 8 0xa2c454d4a54152d130c9929833b) (br 155 (k 4 7 0x5850d4f4dd3549fc9513) (br 137 (k 3 4 0x52d3d4ed41) (k 6 15 0x255855757351c21b0369d719f883cfee661b06b1ca55754d4b3fc2feaac0cc354d739281c562c0c962b3b))))))))
(br 203
(br 161 (k 7 14 0xbb46c5dd9cb3dc488d749eaaaa29aa8d91335d3b92a530324a91a5e9da9a556825054d4ee7ac1892c453b566f20ea50b76532119a9297e2fdaadb08da4297d9ca16e897c452166b44aeaca486b237d1b52d63a6921495920a7b1a8caf2c690c0caad2e5224cc7112ab2edab0d) (k 7 15 0x2a6b9c954747d1b59c585599d8649772544d414f65ea39554bd258d925585154f6530313b92a2289a3e97b6c52d3794a3e536629da7a9792f66b444dd4b47d1329b2f6e9655654d20d3b27d5535e4b210a6cdd5394a4a90a960a36a8c35ceb32520eb0ca5219d89bb552937e268d88399e6eb24b8afe64ab65f0d))
(br 210
(k 8 14 0x111485375552325e90890dbd1b5164654e52dd1a24859a3455b2d28e4bd4788992aca53251636fa968187fab58ed515b4bd47648c9b29234952117469246b1a686f97c4a9ba5aa853b496522b4b12045a9626397e5696c5690463a3dab0d24a8aa52c38c38fac68d94d46ca2a9ab2a7b2f1aa9ea2b2981889b553d454a3a27250a3a5adf1f4bdb64551f4f5293352f68850d379494d97b74668dd97a772590837e52a9a970715ab5ac2a1cec4f6533744c575555a5aa55652a6c952146c41ccf3759256cbe1b5f)
(br 217
(br 161 (k 7 14 0xbb1d53b0bb639a2ad09f5d642639a281921ae91127aa2c8463ca523b395d50b7418f11504db96a929192d90aaa4867acd28e1aeaac0cdb52e2236d216494baca5325090a6248a672a2e9025d5613a83aca6e24a6ca2aa9296b292528da8a90dc44ed959255491d643ab2b7124a4292b6558c344fa5a86a0e21a81aecc95f891a628da4b0d176b1a975d54d3f40d5a19a92a770d296b1b6d4ed5) (k 7 15 0x9f525670d531e2a41d6186cec86a7aa5c0c455aa41e1ab5cfc58653371315cd539fa069bc44a59b681c4c4fcaac0ca35ce764fe6e89a962e73f44d4b8889f9bf0d2ecc7a3c94302dd5766ea58dd9fa8a9da1a3251192c846d9255d8c358d8f1f103568c7485ba6a85fcfcdd4c54b51d494864a86c6c86861c34db26e6ec0d9b64afe21cc316a66c85772f))
(br 224
(k 8 14 0x4c52946c63a520bb29286368fab4899458da3e2df411933d5164224355516525165edd222948ad8a890a6311565299ea5eb50889be9da833d556424463e97b349dab2a38c747c9fa5ea5c0ca31b78344e220ca3db068ac0cdb31e532504ed5b25456065749d335b649481ab58ed51aa5664a8da42a98acae2c94f65e7f89fa6f2537c9f9bf074be530d24a91a369085be4aaad749ed1459ed6a9a8ec1cb49ea4a96b362227b2548492c459221a52cc511246556224454b2d516e2344ad27aa2aaadd155ca8bb0d2d2c0ab2aac96522eaaab752da085fb6c98a92c740c51d3b96a3691b72d0ab25a53f94c344a676e3c95ab43)
(br 161 (br 56 (k 7 11 0x52c752ec2ed8e68ab4a4a4256c9463aa6b8a064a53d909a2dd29a4f5651b72588992cd0c72d4c32ed322c268ca565334ea173294088327cbb2b2a6976ad5892f46d2564c34868976d91e8192a638818ee4faac2ae1a4aa9cbb5697ed5) (br 42 (k 7 12 0x2ec9093d52c945360668ab44958e445494dd255560644559555a24953d90b349e9562ecdf4fa922ed8e24b114f52f51e06445a2dd132408ea4a6e2b28991a69a2fcb52b5930d107225b647a06638bb5f848c355ad5) (br 0 (k 7 14 0x2ed8e4aa064f9a2dd1a2ad27a56ad4568bb5acb412b314dd2f88a46909215654d92b34928ea3296b0d14e5598e5f8a356976d50256426dcb53d3456a4955a2e4ad3459a48529565252ca92cc5456e8b526481324b18692921a81a533b15b133fdaa39) (k 8 15 0x4aa9292a7a68ad46893b46d132ed034fe4aad24a5c98e6d93d909a2cd24259e52486b29296549662a2b74a6ae2ac9a2288bab289dca4ea408ad2d59232571595630d25296a3631d29435039d8c7899fed51720ea811b45db1c83a7c64c0cd16e90324a5db1cd15684864b3d5a8d12d42acbb639a2ad968b2b0aa6a6e96c452316aaac84909b725669595344953a56ca43a95ac9192acad61a2ac9f40c9531c27d5653946ad192bf129b1aedaa1d)))) (br 56 (k 7 13 0x24a27cb1324fa36ad48a9a33d16194a768fa7a98a4aad25256a7497ae2a692588992cd20628aa6a7ab2aab2947d2f688a5a9a94a7b1190b744898e3fd655353218f293a897ca5022e72546d2f588df4bc4896298c951b64c344f8bb24d135691e4a93f5390331d7ed5) (br 42 (k 7 13 0x4851f554324fa2fd2a42a7a524a54e85fb24d755547668d6c0cc756c944c67a534fa40cc73455a47d9b1509f90873639474553d4fc89a97254be064a515514a568b7424adb5397218f2556b5441cdf4be52b2a9a1464eafcc72d498942ad64833662b8ab4bf2e491205ab0d) (br 0 (k 7 15 0x29b151353d2744967a4ead42ba2c92b258198e68ab44562264ae2b289f949214bd131824c946de4849f24303c28df28f03254d131c9f339294beb2dd2222ee0e4ca5e6f95acd2caaca9a2d4ad94c34489766490331d0d5690d5390d5cb5440c9531cd12069f6e90327cd1569291ba56c953d5a894b44c736e2a324bb16aad668b5264813249795ab1868a74349519a86ae4869fe63ab5aa39) (k 8 15 0x29cbf2e44f972a5111245618198ead12a6894a31ca696252b455b150af294b52049f909218198e12b112aaa6aca979d481295a2dd24241e3e47d1351d3b928ad97b344fd0737d2f94aca4be9a2d4ad6492f3fd630d14e2fe1a17651afd2a2ecbf584655c851cecff44d5ad517246d2529c30cda3ea7a958a93a12192cf490a756a14d3264b0331ca6b455a4454b51d3b44c6dc5483c7c9fa968fa26a3a77254bd9a4f53f52d41534a2ca52f18639b1c9f14b44e4a97a8f0313d88a9aaca4297a52d16e92544d1b4842b4b564cbcff24a6fa0e97ca61a0735f9730d25458d725fb6c2d4c95692a5cc0c21cff56b1daa1d)))))))))))))
(br 82
(k 0 0 0x0)
(br 56
(br 175
(k 7 14 0x4aab44fd7163a062aa9e92a4ec464268b746b5215264a58cc99eaaacd24a989724955aa2a9ad51be8986dca5595364a4a5aa8dc3481aa6639b690a922528db1c5155594a3697b4503494554ea253554f52588a77216e92f5d51348555242a4c959a1253a8bb295954d15ab124a8db261a4a4a9a629fa932517256d154d18e8dc35ab43)
(br 182
(k 8 14 0x1114fc4865288d34819a290d142554588cf431ca6c0c64cfd5a4e8648eab336d6a3350290c9436e529f84e99a9592a622569a29a3c992ad1768a536e24954540a92d526e9fa26988b1ab6a9a630753ca3cfd13949294c4d57fc349292fac9fea68aa8bb5a92b0d4f54521b2505a24cff51cea514ba34932dd2b652434ad2d4cd21b256484b5514c54db2a4acd2ca40eaadd8889f36c92ac25ca62a4afc86a9c25cbb6392581ab5ab43)
(br 189
(br 161 (br 106 (k 3 4 0x103434db15ac7) (k 7 15 0x1cca4aecad24256c9448c753fe9a5953d4962264b345552518e92ca4d22e831cff94d5468ad5655d52d494ea22666d553d49545594aa99ab2a8b7125359409034c8c740d92dd0ad2442252a63aed321a256a26b1a9f293a85dca50220cbb2b5624a5134dd2f46c56d153d495930d)) (k 6 12 0x2434d14d5991236ab43268a88a9a306819291153642dd24a555614955aa6b5435b034fcdb4864a68a9249521aab349b9aa0d58395a68cdd4f52d1328f3f94c3432563556233d))
(br 196 (k 7 13 0x252ac99288a42dd4f44fdba9e8ad2753d05acd4a86e93b1126559536432514d919fe9d97559513585252c74d2433f4ee530d0cd4aae227f294951b86b5431d534aa066d89ec95454b463a06dd408592046ea54b53350336ee2375254f64228aa6b75a2264a2974aaac2752eaaadc494d94555633a9334d13e418a6a857656ac491a369ea4ac9868951b681ae4e0b332520e5392a19a972d4bb56c35ab43) (br 203 (k 8 14 0x48498d35450dd88962ac9933d0cd4a895564c959529819b61aeaac4565566432520640ae2d513bac91b4969a495615349ba8f074ee52297294c52546dab0d0dd408da4a93a568ad6a967334d5b88a72b5592374d0af6e96a56b246f98f29176d5868639aa5cc345a92a5fdc4abd4db61536ea7a2d61b291ba3a9655653d66c45a2222aca772546c41e1a6aca60625e6ed345569a9ea8a9292566c4424cc3195ba86ca64343) (br 210 (k 7 14 0x24a90acab8a9268a7aaab3481ae268ab4a9ae21928116571819a25654d90b74be97156a9ad5125a693bb290237e524dd314951b6ac3424a4c8eb4d27a92c44c9668815c492c0cd10d23a9255157156503216e85daa69540ca2a5b71162d15685d92558d3458d948124ac926e40e0e979be92ca61a0ad5d9570d36c5599a4e9314352356b1dab43) (br 217 (k 8 14 0x4845659a9495356521594c94a5ba2c4c95655b2519a27f555c55ad51315c4d156afa264c96ed1492892aeb07584df949294dd314951b6ac3458d5588a7664cf45699a43525b28cd2b4ddac84a96b0d21a4296a40eaaad4f545494aa8ea1d5a22ee1a4958e15ac735cb54cb76522d492a8b0d3346e90a6696b6515a5a99b71648344bf4fa8e3a9772d25aad4f448503aaa7a92b74b2b1a4864acd888ad51454d49639b72d15610ec724cab2ed5a53c35ab43) (br 161 (br 106 (k 6 11 0x16109d4f0d23c4f8f655976ad16264982952fc559765357f032069992edb12d4f9566693a2067b0ff86a0cbb5691ec7) (k 8 15 0x36d2e9f1d46728c3fd3e6bd2cb3a8ea9a92732cea9a92bb0df2ed8e2c5a2ad0c9819b6a4a4218f3f29b0356c94344c729a9eace92c44d2444ba0954c69abaa4b2140caaacabab44ea27e81d552551468a0765242a2dc49ea4b59408c72d532176c740d92dd2caaa9ba968eab89234846dc969a6558d4f496ab2a8a629ed9525888815c592cd05de553265581409452e9554c5251a3752eb51584ea204346ea4a9d545b88555726197729b28cc9d45da669a27ca708566a4a8304f19542bb32a98ae2a6ab5620b153a54b50f636ab457b75930d)) (br 49 (k 6 12 0x1668198ead1024aa42b8a92688c99eaaacd04c9930331c88c84d1c19227fb749e89fc1cdf94892a669a46d2558c34568ada2a9a4ecff5861ad5) (k 8 15 0x5353d27e81ab449622297255f5594f545408955c5325152564b7440cdb4854992aaacd29a5549fc94df94c3427f555c55abeaeaa2a9a4a5494c52546e1ad5242a493f40d5a14425622929d492a8a9eab2811024aae299206b8b25ba12a6da42a4c9464cf5556693b1334d13f8393f929bf298684feaab8ab45c55b455349ba6292a370d6a8ac4869a9e859a54c729b035685db1d3f12a2c8c940c0caaa9b7114d4f62321345ba3255951c90ae34d3453d5559a12a56b3ab0aea5aca44fe52b2c951b1254cd34554b583a4ab1868cd167aaae2ad15b452e34d0b9244a794a9298a4a8dc35aa47))))))))))
(br 106 (k 6 10 0x86a06bb2acdb1762ee1a17791aec9f5e8c96da9cc70c93fd2311e7b6388dc34bd538cd444935592f4452358d76ad21a31d034f90356886ddc7358d76bf) (br 102 (k 6 10 0x1af6524690d646d8b5588eb4d106344ea6b976bd05398edf2fe4637e767fb2491a3690d042547d9ea4a2cb3d53525818c32fda2639b711) (br 110 (k 7 15 0x31c6898e619d451174556426388530cb527495304d131e52812829d8a8ca53b50513496b24a51b44e8e176df4bd6f4fc7b28d1b31e461a263ca51b48dfebd17a5595a6396a31d86991ae419764f8ab2d4bb81875195674958e68c44485032f54e6398629ca114292a7d7631d5ac9) (k 8 15 0xc75145f992193851653f5758f252542fcba3a93258b1297a9a9d9930334436e7e51a965d8acb322c90264c0d49484db92ad42ecd72b4d1948d744e5e99868ca5514c63627e98b24db908c72ec9e8df4eda329485139685fd1c912b2ad2b2a395abb2b2a3a46d727e9e8ee5f9ae56b264abd17e6198e2b456aecc315ac74caca2b49d31cc32e85dca571594ea2fcb9274b54088528c5f976ad2d56218e831d45f94e9f1a2910df694854968e2adfeacab43990e61a0e5195abb5e8bb09551afc4949553af4b516250ab5930d))))))))))))
  · exact (br 102
(br 109
(k 7 15 0x49e2a8fa16831318aa17714944494d4ce3292ce51d1475891944e2a1023aa3a25d7b1542ec257d43465472f4a92dc2255e5496f0ba98aaa247117b254e832ebea1a1725465fed723a54c9d15285bfdae9519223a88c94852553a20d1d3263e3fc9d85a84889198e94d4451d099a6a3a898f851ccccb24d3a13246d344c9034149492c7616b9)
(br 129
(br 138 (k 7 11 0x2548ea22ad19e619065594699dec64a9a255252b6236d2c2a08a12b6668da4b5f11b584ab9faea17aa4a772349531ab96f59ca34b53d496f61ae5dd64c9156a9ac2bad06671902d86ea7ab8af29e665191d19cc92ad7eb7) (br 103 (k 5 11 0x284b9099c7541564c9196aa1c4a12fcad5291d92c6424299c76aa475212b5559694aa9) (br 88 (k 5 9 0x51c52cf52532422232d95759ea3292b5c4964e38a32ad) (k 8 15 0x5eb5cad1115054d6b8818e99218cab2bd5a14645afcd717ead20cab4e82b53ab7972bf2acaf358b72ac47526b93accc6b95a132b98e88d264bd4ea24508ab99d1c8897a6488ecf4d73256eb689ec74c95b4e24746b9338ea7f3d8c91d5555223b3d35d6d1c4c911d9eaa6ca464710bd9eaa6b64751346c41c774a9125cadc8e992b69c48ea5aa911d326aa46d4b19a3a9c285565c8a7cf579156539736525e37d1d4629cbf2e4b62c25ca6f430ab274b99787e298b915c6f4dd4727173191ae97ade665054d474a0a233d0b799d9642bb))))
(br 94
(br 101 (k 5 8 0x93c550b16249e2a85b5c8adfc8aa1692dc448cff8c8ff9389d205373fe16bb23247d15a4a431d) (br 107 (k 6 13 0xa92c44ba1645a9c42d1633adc4659e85abc4792e2a516731194b5255c567232a1cfd1d9994358d234ccb64c4a14652590aec2be167b13f5ecbb1b84a2491957cb715) (br 74 (k 5 11 0x3fc9d518ee4baecdf07f93abb504a9872c9476322ecc92a88b2eca35ba16a7) (k 7 15 0x19424d752d4744d5284d0caacb251d9285d106751ee2b190bb8a90a4664a2328b152973a925649f46494d4f53109d55e4e2ee3254a674923254a1767177538a8679768d56450d2742d7653b251d9285552a848a9651068596f15215252328596ebb4754e8919e51956125a391564a3b190838aa3aa908b13cfa44add4e8f))))
(br 144
(br 84
(k 5 11 0x5044a8eac9b2cf4a51191c5a9a0d542ab335c8aa85a7a229425250b4a94b1d)
(br 64 (k 5 10 0x50e8288b5c6bc94495a94c4fa4ab2422471a0a47552e45c8eaaacb44f5494a9555ca171d) (br 59 (k 5 9 0x35d1d1d4892322cac92931d4aa9c558ea2752abb2c459525c692db1941aac7c4751acf) (br 54 (k 5 10 0x216c94a91b2ac75b2cf42173d4a962d712a919ff5508dcf52a50a9267a165cc7525) (br 49 (k 6 14 0x32cd73246bc951d55458a4a351ae8e91464956469945390a75046e7ab2b249eb5d1d3fd4e4484754e5facac94e896a64c92364e8a264c753d5d91a234c94761695) (br 44 (k 6 12 0x142a52546912a5c9d491d54d75c4928bb33eaa6bd648c84d92aaa9eb244a8fa08b3fcf5422aa92a184acf5255b9731112a5099e859731d) (br 39 (k 5 7 0x6bc951d55465112479d44dd764ea762ecd73251d85888aecc95563e95) (br 34 (k 4 7 0x752c433d926b963254b51d) (k 7 15 0x2373d42c5953d4957614ab2a6475236aa264756b993530fe46a328fa164dd1b9ecfc4c5194292a529a96367a444b1928ea49475b8841a4a3496e58a9cbfaa8a72543fa859233c50a65116b895284cf42e3a8b0b1929ae64a3a216aa11b251a8ca3a8a12dccb23d4a1d4a72229d2329eaec7f93a5ca3b0b096a64755d93d4c52564941aac7d2a3b)))))))))
(br 169 (k 6 12 0xab93148f1abd9472b4c9998a14e6931513f46d1f9ed948c92aa50cb12b3f2b62a36d555d14a4455729452a2297cce7f2d) (br 174 (k 4 7 0x1499ed9495295551558f99f1d) (br 159 (br 150 (k 4 6 0x12a99234aa9ae53ac51112aa5) (k 6 15 0x4449524620e28dc48dd7c994ec50aad462bf373fc50aaf1a22349584ad2173dbd9234dd3d4c51bab9312da8cd253d99c546592aa508daae99d05592c267933234ee2b55)) (k 6 15 0xa3a72445ae50d9407557d1298b5e82468d74e6321066bc4543151324451a95196a508129682b2ab3550d72e6832d2aa4a94a1d44ca552d2342ea862b1d))))))))
(br 142
(br 144 (k 6 12 0x7f53966b514e5daf48d29416e6f952a79e85ba4e54cf53a4f57620ea72eeca51616155d4a74b594a54a297a0ee458b223693d356917a94d952a30a95a2a767a4f54aa1) (k 7 15 0xaca532514656d8497ab2c6c640a551afd3a8a89d23cb3308a1254bf3f99ec7020cf7522cb2250d0bc28bdb6ac2254a52f585928e224a9d2f5422949545555aea32db0ad4ea366a6522aa8a96b29389422b565b0894a745ba9cbb33e4a092ccccf5f92a9d31e3303))
(br 138 (br 109 (k 6 12 0x2748124a234ee2a48d4957ec2a0e9516444575534a54951f49d2b3d09da353d2f52b3127a5f91a598755e9af1908146a7a71) (br 129 (k 6 12 0x254e2ad6d427f294aabba9644d4b2238c944a5594e64aa114156942a915a52afab6aba5ecc441d2a388955fadc2fefa274cf6393f505478d8b12b6a719) (k 8 15 0x2cc64a10b228cbf549fe408a92fd5e618752bd16ad0b222ae254a9428d5a53ad452cd72fd1a4e8a55690b9e88d5b5192768ca74ad4f552950ea3f93d4e94a44cb12545495ea3154a5152579592c6ba4f67ec314a8b5687f2c42846b488c6898be9d5fb1c234a74f4e6619225683aa3439cf45892aad638a75aacc2842c9ae7a2cc576625748f9ea854689907141b3a2646c8114aa7acc6442ce66bcf45beba63a7f314a8a344c95216469ac54984cf11354a9d5abd))) (br 90 (k 6 13 0x2dd27214a52342dd4e950bd27d3f4e503538e242c4f6429fa06a74a842cb753c847131d1e10a6d9fc9ea7f2742cbd65849c2ca7598c72cd5b25) (br 94 (br 162 (k 7 14 0x2b4bb1429d0a72b65299d0c36cc2ca8eada93a194ad94c2cb717690a9a67b6a4eab3192429ba6689a4a8fa8e2428cc2d254cd1b47ea6b29134deb254cdb5745954e8f93a67c8676226a950c54f2298aceb79793f50d7546d31486533d) (k 8 15 0x19ea12b445a4e5748d2cc538ea20d1aa123293964e629cb3578c75d46d08b539965994246d74fb651665d8fa56a149ba522367317d768f873538410e4592853a6ba54569214649d4cd3747e1614ed2aba4295b192547293952a52f2d08859e851acca1b28a34ce52147615ccadb8851ab4c209151acca1a4e8ca165ba857622651a6690c2c34932269022c8c250946b734aaec654e226b8a430b2bb196793d09532c2cd749cb71614f6169396ea107350a342954e6b942dc961d08734ac653b2508d2dc555092a8c892aea328aa52a842967a952cd7656851a432513f37cbb9ec644aadc55538ad12192c659f4d)) (k 6 11 0x31d0336c6d89f908b128c9d63a06bf1763a90b2c4bb5fa5485b2c3e93a45a06a72868ca76939fe5295e6e4a10f667a94af0acd1d6294a3ec3638b124e93599291628d49d1933e06ad))))))
  · exact (br 134
(br 103
(br 90 (k 5 8 0x8f11e6b94e459975f11db092f4a51398a4258aa45652fb8b2244e6235d6335) (br 93 (k 6 12 0xa54d8fe8c9532f2d24c53d90a6f071329ac951b07f5a60e711422429b468a14e97a5cb7ca2945548a5909458c8fecb) (br 99 (k 5 13 0x26a8cab52509ecd47f1a51956972df11b89a72929066fa6c732067b17a58a2c2a51956a4ab3) (br 111 (k 6 14 0x2e4932b51a3888b8c8cb548fe1dc8b2a5372f0a95e887528a5584f35917a388a95093f4a6c298cf41428d5789d4d850a629aa8291d146d54c4c4a53d4694b21) (k 7 15 0x24c9b5685b4857a32c9b52c6c262b32a65e48d1328a9fa6b2f568abab5359282ce769bd5d7b83897a4a89ab4b91529b1cc7b8d95f5b535464a95e8a12f4b32a54aaf09ad151a90ada486322643d926ad2f4a5548ff031964793226d4a9c95e2652546a2c1963d9365f242589d4a18d82e86acb4e48f2651624c9b25e9ea26ad2655e264ad14e5097e56aa6069d)))))
(br 138
(br 90
(br 88 (k 5 8 0x1a929c36952cb23626c8d8385ba6ca76b91e659c4c4b3a1c4288dba9a694d2364a95) (br 72 (k 5 10 0x7921d672544a9c5a936c9da529a92a6dcc45b9968d89a9fea3ce5254a4db8392b91) (br 64 (k 5 9 0x8396ea723c9526a9495926a5bd9ee2ad2cc4c64a9ca37a120f81) (k 7 15 0x13f49cb485c64a9b35ca7bed1cb8a7b3b1074f4cb44d5b354a45b5455a68e55ccb18d5f9a8caa6a9fde676948db092d656f4d91e4a99640ca31a55a7f15a83a9ca5b36b3ab2bbb8857a1c8b23c9da52b8a9c6b17151a067f2e2bbc89c4939074e66381))))
(br 94
(k 7 12 0x5bb7c56b1caf15aa909ba092a289023034d495429d1be4e8bf2b58e5795c2bd362766a93952610b76f9252dcbf2b58e2fcad579ac8c96e1446126d46398a33c93a4c483a04a1549192a55ea728228d1b535254d966538812c8a0d349949542bb)
(br 86
(br 88 (k 4 10 0x46a33591b58551916c71e42fd8e9d) (br 84 (k 6 9 0x135274349859d2eaaca844989a8c253d6682710a14668281276a3aa64ed5f9aa8aae88cd7589a0a5331) (k 7 15 0x6a872947f10e3496e6d1363a9967926a5f8fe538bf8c936614539263fa1c9b295bea30696f81066a8c93634b7e82108c237d429d282508fe06b2fe6acb9fc1d502989421c96f19c9338c652727a89adcda1b443a4a5f9fc36a9c7a2046150422ce22e8c2989027f0daa73c84c8ea81184a14eabc5bdb1616625bce2509415c4c2254bf3f8675bcbf27ab7a265fa853ac7)))
(br 78
(br 76 (k 3 7 0x1191dc6520c8f29c59) (br 146 (k 4 8 0xb493414b91268d37120432ccab12d29ca4ea1) (br 156 (k 5 11 0x1474dd1b28e8de44c8c65a10f6813228cd05812c44d7029ea9a4a6daa1) (br 196 (k 4 6 0x153232469ec653526a1d682b8a04b1) (k 5 15 0x5a60f2904da8a8da4e9eda56527b816c5195083524fa9466e232d622dd5f466834d)))))
(br 82
(k 6 13 0x196312cea9a9ccd498a3719839274caec92b1c2467f29d7e49d4129b355db7c2fe6a9391b17e59c1e32af13b659414651b194b14c6722cb3124532a9)
(br 58
(k 6 10 0x31c71184539ae33a444c51923339d0b6228b394f471c8a84b1098a7aa2adaa19c9624caa40fea7924915d89b4951b6384d942b712250aedbe46cb1244a1504839c420f3118a655295)
(br 54 (k 6 13 0x6badcb111b41c2d388b12e932284b12651aa912a9122c29b354660e4c95f8d96eaf17e57b7c2551b2fd62c7) (br 50 (k 6 11 0x51932bb31c145765fb7c83a364caa4598b1638598860ca8c552657641c912655e284916f898ce4352c51b265528d) (br 46 (k 6 11 0xa12fc508e248a9c7f2c417ea71adbe25331285412457663865a0e7f236511c4912848daed52252a931d6295) (br 42 (k 6 9 0x7b144b3137838910a6365364a284811fc9146aec244a14a927535352357614e3f97e955bb7c5d96e59b1c0b5652ece24c9392651aa9) (br 38 (k 6 11 0x37c7118f25c897927391d088a91176810b331d46549222fa9eadb3918e48c97224e591d888aa1049ce4995498e51c874d577311025088128451519224c4916f98e245412855295) (br 34 (k 4 7 0x1764c9c45911b32d766f8bb5192295) (br 74 (k 6 15 0xe2c1a524c8a22c85aa68a6a6c733c91abb31c9a86938a9a1c4815045a1c4c08e28146942a30e2494712cc5a911225890732d1b38aca4682d23532a9) (k 5 10 0x5f94e49962c09842ecdf24a04579226f98e2bcb35d9c46f95e63922350bf5d98e309313c95259))))))))))))))
(br 148
(br 93 (br 89 (k 5 9 0xe32f14c6709fdb4bf46a8c5a92aa94d428e5f2709593a6acb) (br 131 (k 6 15 0x2fc37d8ba3a6ea7a7e4dec653ca391a6c0f4b5469c42829ea6e97a7e954d9fcaa8cb5aaa4a6a7aa0a8e9197b9ba9eb713a634b2e949d5d52a254bfaa89f2f53729c9fa54b95ad0ca6aea2d67335) (k 6 8 0x5bad46fa741ad6e9509529d6e17cbf255965189d6fc8c2dcdf91865c8d2a0bfbad0cb6d35352c24cad66251))) (br 88 (k 6 11 0xc72be9a91966b749413661ad48d3891e4fd5f0716629ca11d4daaea4a20690ac7071726d4e8439ae57a9c8f26d6aa316a4e883ad546cb1354958ead) (br 83 (br 111 (k 5 8 0x17b6c59f484585915c64a9aa7451ad290af42066aaaa4aad) (br 87 (k 5 11 0x8f97a0e9ca34bd2b48395b5520f3513a5697b2507126d46479614c55ab5) (k 6 15 0xb32be56a0e4ccfc5a9167313f9c93950cb2a6b3f5487b1b5212a4b3a5a8cbd8fe9085692a928a23d9672f4fcbf518a34592217ea34e83dcbd21136b72fe9fa8c9fab56b03))) (k 8 14 0x12290946af37c6baa41b55e1b54655552ad15a7d13654832d5a59973816e5021965ccc4622e6421032bc9a5ca64b732d22b50de5686d5f92f32d2141d5240d3f06a4cc8492a056a9511a9a8c09b5612d4284953da6a9125f2116eaa92b41a695232cb52544daf6a1c953526a6d9f8b0adcad32cdf0b7aec964609f4fd2151c0ca91365ba6a54abc9a952df83a7410eaf569226f9523e8771f4b926cad5a8ad2e47b15a90ad4a94a92115a4d9ec3dda44ca4a569962fcfc569966f93f92c8c81890c0d635195216a8127ca9578a96fc1d3a7f))))
(br 158
(br 93 (k 6 12 0x12128a2f4a0a654d29a658f4a94a8a75a91b311069b8716595d4a94e5f942a5095294b58ea6e5366a98a5e12a5e94aa314d4a94a7f8c84a97ec894f4332d373fd3f90c1c9ba5e465964660eb3) (br 88 (k 5 10 0x1d4711074add5391312964e9fa0e4d63690ad41866d2cd5a518b35bb1c8386d295462856eaf) (br 73 (k 5 9 0x4aaa445ab4a32949fa0e5296e285be9d2cc3a90e4c94a4eabc46d1d53a42b5) (br 78 (k 5 11 0x23240d0539144a116b61242b0a834d142c8ac290cfc9a935579616f96b070cb90a82a5) (k 7 15 0xa28da90c6c2a4491e57a5692adf152730df5687330d2a459fc3990e0da4c8f683ab69fa555227e83aa55a262adaa5075e966a32629091b484ea56919486aa4768a4c4ad9a9455eabc464db2ccbd57916a5236294812ce3a4ec8dd3642b5)))))
(br 93
(br 178 (k 7 14 0xfeb49465ccbd7759c93a4aff2b2a5a5f4f30aa7cfc9aad3070a397a4ab30a2cbe624e8a5274a59d72a09928e5e8da4a4960e952cc92932a524a9db896924e92dc463d84b14c69a284b0a0571504518f33120e92acd7b47) (br 183 (k 6 12 0x41cc598693cbc8cd9d5952c4aa96b32c426cfeb496a2d4ba942a59d45e9849d4c897a9675185792c4e22d5078d85ec1d31295be16a4e94e5141d6f47) (br 188 (k 6 14 0x43986a316a49ca94e8712a54acb0bea7a54b911965a4ab309d2544c561c4a6a755c4b0a634d518952e8a3234a5254e21469b254a75e8a6cc4bd6fd1c41d366190626d2ab7) (br 193 (k 7 15 0x41d1d24697a62a925f1925f431672720e2f4a551906509723c945555252c7315052aa58a2cbd2541d66254b1cc4b32f4a195293a942d4bd97ace390c6bfc6849f1ad0a9483aaa52a34c22854d5c5412953a16aa32dd6347) (k 8 14 0x83a34aea94294b52f65e466ce3fd41a588d2d4d0a548cd9c79135516e25c5315869a41d7b2f24a8dd2e8e751326582d68f2f1be65a54a32fe464d525684b5838bf0bda396b07cb8ad97e612454a90a742949d2d546244a31fcb56596eb11534752a69d712f65e60571b3859942a5254b5ac883a32cb174a358841e5eb3ab258892ace752c52a20f355293b7104c532952684c9354a294ea4ee5448d5397aceac90759af68f8d)))))
(br 78 (k 5 7 0x9f94543122a08b750b7c4093550aa4b513f2958e5a952b1) (br 73 (k 4 5 0x51b7c46aa4b516a57d52b1) (br 88 (k 6 15 0x46d8e8f0a163adc548b32e54aa31366182a536459fc812344d5196e26cfa4788f4a8a323d4eb50459b4b32958ead) (k 6 13 0xbd2b53f2ca3a8ad3f9412d8ad2f4c22fcad368e62467f3c9233fc9b1cd46df14a9126a284ea1748c9c4994a875133454d57a685614c55aa926223da1b092214438d8481244ea24472b5)))))))))
(br 138
(br 86
(br 99 (k 8 15 0xa51a44e5469b1ec50a222dd0b26c552d70a61495d8871494aea6b3d26b1308124a54ce142988a1b3a07130e2408da95b785c6da98a269ece44392a989339ec449ec6d527506b998f65289e266818d67b13791a069b30d0e0ba7b30c9b15338a94814a81b50f231ac63295035f9fc174870eca99e911544814a9356158359d4622c410b2810ceb7952a18997e9d133222bfa6e92acc3695e4ea0c599069b43841a1c692cc9e3586d1849d2bc9b2ce92ace26cf0b34394a6188d96e6fc649ea7391116518aa61db440d5525ac8a5495311287f30c87c28c3154a52cc8bb797eb1) (br 129 (br 78 (k 6 12 0x5197f115c551382a8942812c44d913548bf5baa2888152545940d54c0b22a5ae2a8a22aade44ed354094258c642c9024ac94b5) (br 36 (k 5 12 0x18344c6710ebf021cfe38a326d0d4a54983530cb3338a55fa8c40a62b5) (k 7 15 0x44c9ca4aa3262df222a92d49c941163358ca6292c6c6f96b6f15e6f96b53282a69355066292836a6aa337cce95fb6aa4b52c4cb370ca0ca4a9fc4a97a8d4d49b519112a288a631b5489fa1c9b6f96b29139496265f857a9e4f8c2932263c99c61aae92a36bf518a8af226f712851db6a3298ce56b1465fc1caaa3b1b548518f2871a49b6f96d49494a6b316056a81))) (br 94 (k 5 8 0xa28851b5024c525208c2af14a57a8c98aa246d07409423099ea9) (br 89 (k 5 11 0x4389ea967944cea1e51367abc2a489a4d5e8b12624d1357a4e24d9eb507654a8cb1) (k 8 15 0x10712344d593d8ce48e7e4d926a999e9f06d20c9b11624cfe4da544f9a445a966adf0d2294ff4a53e439360fe9f5aa8c518a39ea9633c8da6e949027f24c9ea329d9aabc13e5ac6ccb9891b9ea321471b28e5456d9acf4949fea0d649ea82acaaab6d2e7e26b412db11bd8d6aaab6d2d59236a2a26658949c531446da8ccd6e231b555e450db53d191446da9ecd6ce197314f48dc6428caf83a2255d298dcfccfae8af4cc3c95122e7a4a97ba5cfea6a9)))))
(br 80
(k 8 14 0x4f51329a2de724454d102c2ce67ac71419c8bece6769193ba694d9ac0c17e9eb1eba2a25bca53b5749eb1f0a44d3d40d0325175acacaa293f49d35a6ada4e975ae9352369faa49d166a326adf0ea9d90e4cb1e7a5747516d40d525d20e54abab6a349fa6b3d9889e9224e8a2c70b7a6a3217c7b468b74653b030a346ace4a9524e0ff5bb7c2dd3ac72ee9a08d6f9774d9e8bbba82aaed32206a997499988bf10642d4620d6e4cb1c2fc7b28d1a5bb7c22cc6469364e922bb9281aabb7505dbacf51954af49aa065e88f2658e31c63cd5030ba81cc4bd6f8639673d133194955ea5)
(br 56
(k 8 15 0x41c32aaad6cc49aa82c08a9aa53598cf42ecc7b88af31cbba0d345f6e25c4912c69a9e8bb25093549be638afa77352ccdb31c9a9b44fd521e9767a18e564510c43d4f4babba681e606a316235b1c0ff21e0eb32494abb46a544a4df4ed3381a6b1d1912671111a4790263a37359ea3a41ccbb69392e24aa6ab6a3414e599973f31c65b6d111b5524aa6b3d989710dbb88b16352a40a341443b5652a5d12a40cf64ab5)
(br 74
(br 152
(k 7 13 0x2226daa4bb223030aec4485265522fcb76f98e5ab1a6d0b52eca38395340dad92a3631ca38888f588bb175020baa331ca9aea3454db6638afc450b51e7e9acf446d250a2cb2cd760aaa319d92ad54e31ceabd)
(br 140 (k 6 13 0x8d9feb127cb72f446cff5ea7a46aec5366a24adf81a7428902a89038d9fea313b4e8da2f44d8fe5dafd22188bb20a82494994091b2ed6259b1c42932a9) (br 146 (k 7 12 0xc72d463a165b8442d5b62d722274b5818b537d7a274bd6389d2f6e25113d2fd8e4dd338195d6b53d5348d9f904bc951644ba3230331d3a252a6a746b2ed0b49d515ea4454d5948ef2b28c72d4ae8b29db897148bb28120640cc74ea7a20663a74accf72222cbb2d51ab1) (br 182 (k 6 11 0x40cc728e858b39ba3a8f9334dd1d2bf351467b1126e8ea3e9e9048eab2a8a52a6ae24751f88a449f8a6a22419e9835c529c8ac4c49322cad6704996faf281) (br 188 (k 5 10 0x9a9b6598b32fd8f3d4a44753546cc1c4454a22319ed45712ba88ae24ea9ac6a4481) (br 44 (k 6 12 0x2746d4f54d25227f914d55d6067aa6c45715449e93d6c511c8ae251382d8ae2a8a0ec2932215be81) (br 200 (k 6 14 0xba8890abf1dd4f41c9d85d4885da086397562ba89142ae288d74446ba429b48d2065998e40cc7a0a231d6349aa7e189895d4824d68226b5f60e233d) (br 194 (k 4 10 0x5051124411b5d6bb416053d2e93d8893241) (k 7 15 0x11b41f3ad2aead8b025d2349ba82ba8db48c7458d345d85a8eae246a649ba5311236baa9a4c85dc099b5be2240cf44eea2aeb1aaab32949550c7024f529208b1b882ea3a4c8999ea9a4118e548c6821832670260f133d8885d029cea754d63523a9)))))))))
(k 6 11 0x2c4116066d97163a744e96446cc4852d481048a345d3289a2a4811365394124a812cc0c2c962c74e9315153d10228a638908228ec42893a40a154d13d08431a8c957b19)))))
(br 142
(br 144 (k 7 15 0x25285a229d594bad44a52a2aaaca2172333d074e8a75e94ab92a25ee745a89d296ab91059ca6aa859f42e53b8525267aa233d072153a5157a52d84208b52cac21766fa545193abd8382c95253a554a24d6667cf431e7a54842a6aa299f3d4e9452a4b2a8a9db0865cf4c72e54aa1) (br 129 (k 7 13 0x172ad2d4b39b6444b74be464655536a9a52a745797eab8a550e5e0a38cd15554d495294b5a3a9c4955556cadb0a7f167ada9d693d8a149428d3a952f4b512a9296a938389359ca483a5ea69195e925465662e56a2854abb0ad35cbfafaa23892f564bf9a843a5e5fab55256632cf) (br 109 (k 6 10 0x5345c8fab094292c8c6fc1c4387e2753529e76a50b94f4952853a548a32a240b7ca12a54ebd11141d2a41d115c9514464a31e6ab5) (br 154 (k 6 11 0x4cc8398e59cf448cb39993d5de9c6f8a1539254e976bd13aa394e2756551d3d5291b5e5655453d83d7c50b02516a33b097a7488b03795955126e5998f3d438bd31cd62e4f22ed7ecf) (br 99 (k 6 15 0x1675194a5fa7461146529ad7b29a52cf42953b3309d3dca44cc6b2754a2f6470b0875196e4c97a5a891444a152aecb30569bf6746d0e35a7acf) (k 5 9 0x2dd0b4a4ad2a2a70ad46616af23250b3c5147db0aa2295425452a25eff51632bb15aa9))))))
(br 146
(br 86
(k 7 14 0x12737c1fd454ccb5678af274a3574f62bca352a7c28caf2d42d96a9d83851c1d62116af998af26424e5257a9c57a744093ab53d94a0d641abc9aad59f0311926d5e938af49e16204b581a3e1354650e89abcbf6796251acc42d514c55e10298abd9ebd2a6aeace3da7a4a8a54c4df358619ed0b4c4a53f8a330c22d0e61acc3f916255fea5588c31476744cbf1ed3a16b591673d137132c59ec7)
(br 94 (k 8 15 0x1be5195e428cb5acc45f0a21892250a9451a666396b23131204912155eb313331e4652966611362324dae43088290994a13d828843511728ca448116e6fa6681a86462448128521839212454a9d252124a510e30972a31cc25546792a2408b750a75be2fc908c298a3455e164727a99c6494a169b5782dd16579474b1367340d6aa709d5388d5085c8fa4594e59a349ec2c20461244246df214caba838b9165a91f50a9b578a10e6ae8f69b63863c2c8d5ab3c659661e90a41ca314a839469b1dc4da0c20532102874293120546b313542e4240b2cca10a5ba6c40a62a71969893248902b33e93124441e424897c41e6248acca54a85198c519328d0a8a53450f53251a6c83adc1253331d324e9226f96e51d1d42bb) (br 78 (k 6 13 0x29c672647d23c45a6c6db2c9093683ae426c77244f640e4628c819fc9b2de0e95067c84a2209640b3074aa0453a0648503458b1485b626d8e144cb444b21336396b2116503242db5ca94a1) (br 74 (br 90 (k 7 15 0xb10b490a624c6520e681a9c88a42932eccbf04498a498a42590be839049a1f5634d162538fa40d214fe6240e4648471544b783881a9d0b3d97452d6f40c5f838f626d668d14e1af2136e0e24ca742cf644481485673d) (k 6 14 0x8ccf50b909669aaec9e8ea790df265768b40c4457622cdf1c562c70a29e8e23c91aa311a288a14449a3225ca344d1c4cb58954134755da3e8596291)) (br 90 (br 158 (k 5 11 0x1f55119bb0b22584291043d234b1d4c843ea0429cd790b22a89649a90271) (br 70 (k 6 9 0x204e25b946a723c5450b1066a176539c4412ca429b35c26ab336e0eb08b210b1c8823ad955190902b9) (k 7 15 0x59cd4539664dc0c4a66adb31c5d96267883211ae5391e592165b894cc4815c51119663ac45972288eb485e7438b5249e62c89532ee238d9a8db2263c9c441204b229cbb14b0b67498a7e52ac6424c499931566533514e5d96321a69f44fe6247cbb33d0b19f512c64223d025d))) (k 8 15 0x1114c5612845946428f8d9a8b2de90a712422bc50b1c57b6d03ae974b08db508b238890d8490a6aa1142594648198e6dac22c9c4c24d45928cdf1dc8b0a35da1667b1cdbbc8a74ec8fa1c5798ecfb2815642650c463cc4910c71171aa290a2c9c4b91c8a12e429e6a31cdb3090a7158a3422a7e3b8b290a06459755155d1964c8f44c9e4855d8db29c8f2ccbf578bb33cb11e58e7d05da2e429a9462fd5e4e49aaeca3598b1272af28db648458a2250d75450c4484ff50ac2888f4389e58f3d))))))
(br 94 (br 162 (br 158 (br 144 (k 4 6 0x16ea18855d6fb0b4ed29) (br 176 (k 3 6 0x4bcdb5ed6756513) (br 168 (k 3 5 0x11b4657b36d67) (k 6 15 0x4651347c8d846ca55496b8911b2cccb5d8ea67a14ada998e4bd53c29b6aecc4265855d48531cfa2152a569b6ae8bb27475254a5508c391)))) (k 5 7 0x5b490a9b1914753e52678bb1d4cf42cc494881104a167898ca551538c2ad)) (k 8 15 0xcf29c9d1299890a7d0bb2e50a5393a95172639295da84490c7c68a1b28bb37d034eaf21025ca750b1906d295be65aae31d9e308a88ea4aa0428d5798a82411854ead0492971206d276ca654c89d4289a9be528735aa9cc72165a9be63881549d42fa0e529074d966bb2629f8a211e85ad5352646d40b3cfa31c67aba988dabaaa433eea27575b09d433cc7124bbbacd4a55084ce0e59aec26576790a55da8cc70b35d94eb5018c1cb35da143d8df8390a9d4a931294b318ecf08b28cdf9a92a52a9d5b3d242142cf242bb9895a8c9192bca30b3594a5249794c6ea294c22550abb1763c90acf0c750863a866a4292a52a749099e485314aad67b4d)) (k 8 15 0x8d444a3b1a94d3488a742a6424086d4a890d34c0c4482167112c481bc8a592931d525dc44850b33e883215472205393a95a6c8591544b2296d29771149c5d65297a4f812055138cf49eaaa1668d0e8b13691316e47a9c29d3d88a0eb329aa7a7a83b2cfa0fb3723c65a2283ca44fa4254c6cc72687d5b54d18f3d2094d0f46d0db949f53d2c82a48b539b4539f43ea6cd732911204b111b40e9ab691b9ea9c4a5653ea7a46aed0b4acc422290aecbcccc63b3c26ca41b6a726d469a19c98a4d432555520f6d4694d5b46541cfa41ca6a0f5107b32cca4da0f114853ab9069aa8cf42ce25e4821ada8ab35567581408a587154c444149c93a52819e929253716c591b685491b4f883a7f2981a9c81b3c8899693c2e62ad))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, false), (108, true), (154, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 155 = 1 := hmem (155, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, false), (108, false), (110, false), (106, false), (104, false), (96, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, false), (108, false), (110, false), (106, false), (104, false), (96, false), (102, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2.main
