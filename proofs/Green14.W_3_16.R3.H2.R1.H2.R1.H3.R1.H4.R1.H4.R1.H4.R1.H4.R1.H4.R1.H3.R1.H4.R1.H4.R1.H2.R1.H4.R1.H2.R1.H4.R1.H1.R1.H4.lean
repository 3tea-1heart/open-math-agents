import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4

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
def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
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
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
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
    ClosedState 115 238 (0x100400060000000000000000000000000000, 0x109fff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x400060100000000000000000000000000, 0x11119fff81000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 141
(br 107
(br 104
(br 103 (k 5 9 0x244a10ee4f6069ba3e50ad49e942a729247e0650accc3) (br 97 (k 5 10 0x364fab684ba14b723e7a86a948d0971948d42a642667ac6abab9) (k 7 15 0xb348c38946b52bab9106539469189eaba5d4352352848a956948d6a5c86d5d542b70a15b98e5c976810a52cd235b8b7334b3429768d05d5c842acc3e9b4a548d6e9916a669665c846b653b5249b9731f12246a1446a84995ba7c2836d1747d2473d27a53c356a28ca74c85194e4ccf58d17572d5)))
(br 108 (k 6 11 0x9fa46a1212a0a469d2d42756aa0a950d16a215231754a8d17227b095e452a46b527a9cd056e9f12f4854e4856a58539a0af4504914e89d27d725a94ac3) (br 92 (br 102 (k 4 6 0xd52649f0792867e8aa46db) (k 7 15 0x1295944254248a82244a5504ba133411ecf4419321dc85285b6618a1185b164571116911324b9aa8ad067a7d10a2cc6d96e42d74bb8d0aca13214f50a4fd69455235b842b0d322dd3e584515053d48d4a9d04f9864f54a8322a44dd422ab29eec23396e389aa42b6c9e923b2912993e8db10b3d26db427d2f5397128481ae89127c9935521618b32945d14b614e49935682bd)) (br 132 (k 4 8 0x53b3c9906d28499b68c32653a6467ab5112d5) (br 72 (k 5 9 0x10321438af4cd1f4650a52ccb53d8b529d6e2f5be5190aa1) (br 68 (k 6 12 0x411f57b21334a5184813542726f9aa4ca9c9b2ba9f5e851ad48b37d7e5d8df27e6fa5e52a9d66a1) (k 7 13 0xaa5299a711f45e85e9c47d528a72d52e2d5674109d5a99a5ec845baba9e9324e84ea2a71302a2ce5612657a1235067ab50e2b32465b8415256a41a745fa342756667a468aaf5aa22abd25ca3246bf13ab32ed9a272c755d455ec5ba7c4cc8c368995ead54aa114a6a96a22a3699e91932bd13ab517a46a954281)))))))
(br 111
(br 97 (k 6 10 0x44a42505212456a6e9aa66a643893b48a42245234856a5f976c92cae092a44b62226849c6e24d4932de82a9) (k 7 14 0x4b96ad1284bb3749d1765bb54cb27a2edbac904ca45411c44f98e565774dd9ea111550a8290992a75e891504cb5484993764a8464922a72a57e2444993e67a856668b3427a91255a24397e5489fa2a919216eadc48aa490aecb2afd924496d335aa142b7224cb142b30fea967c249f92e27ea1584d13567657eeeb589f9b8bb2d4a92aaada7e5aa84d13565e14e9baf4c725e2f8d239ad59f13))
(br 143
(br 132 (br 103 (k 5 10 0x57c5268eaf971b2e75c529690a6f752838927ea0d84d5) (br 99 (k 5 10 0x2c6346aab0a82a2ced7159414b41575496e96ab4d7cb48ba9f9bb47) (br 95 (k 5 10 0x61d049f2666ead35f2aaa4a8a90922a0ac33b2be4ad5f69d0eb3b6c3559f4ee7eb49bb47) (br 75 (k 5 9 0x2aab4ced715950b51d5f16b1ab4795936485419b9419f88d37676504a13467ab7) (br 71 (k 3 6 0x1479ea4295a7eb7) (k 7 15 0x4dc9fd1c34e2a6e9661966a9ccd32eede136b35bf3e34cddab85d9ab414eca09ab479fadc6d91513ab33756e6726ea389ec54b33759f0d5399a65ddbc6e99ca0a76a3cfd6e6f1665d9a6618afb44bb36cd33545db0d6e770ee9baae5955f1966193739b8f4122a9fced6e7f196c297661ad25996929439acd6e87)))))) (br 157 (k 7 15 0x14a619dc5062b371a34727e22ad1505612854a1b26da952250533345721ba8a8dcbb1415ae965db5f3f61adc3ba6e1a2a5142911418aa7eb95b9fcb49418a9ba871865a9a2318689cd0d2d67e30cb9598d1504b51229096ac34fa5c57d6d595611868250521998529263e922b72ecb9335a22cadd5a5154fd861773f5ab1c605229093f5868250666a396abf) (k 7 14 0x548cb31d32585b3414cca3abea0b12ba932d12be97a52aa8912a6e22dc9713ec768ac2908db37569282c7cfccfa293d4dc5b8d14baba54d14cfbb8a2aa6dac313db49216ea2a31ea3cfc68da457565a09a290b768a4f451e7e485bab4d16da50d37252a39032a566284d1529126e8893750f4513a6eada97bbae44fcb34553e6399e28f3f37499986cfa29a22ccc33445499261b3eee27d0b31ec6cd)))
(br 151
(br 103 (k 4 8 0x8aa84aeb2ab58c931d919996a68c4cc3) (br 91 (k 6 11 0xaab649355ccb0a9b6843533413646596a86b446ca846c94361528b32ea9fad2a5455233b2ae6584ea7a9f2928aad26ed946ece4cb9da8eb9) (k 7 13 0x344b51325e9764e96ac3042a76a914ac961afc6384e4dd529925eb1e76b9186b68a52a4d5324c34ed7ecd266ae96a61a6e37533344b530d8f13186638c930c61b1e268f099986cd5f9574dc344b552ad28a986c79d9371a2618dac789a7c344498d13d90a65a94bd2bea5b469bb0e761aa4894b3b16727e76c35f9552b6a1192618d152b1e26a7)))
(br 103
(br 163 (k 6 13 0x4e561093525032873ae29414dec240d499c9ab092c24dacaa09ab591092d4e2e28a19c8b52455d426c26a8a168c4cbba8266d7723509506c2324a92ea7214e8997ea12a5aacd) (k 7 13 0x2dc2dca7849cc9b14ecb98ecd17ac344ca094932e121aaa1668cb6189aa85af5e627371135e8c3b2943658cd44c5562661af48499a89c0e7f770b739aee293099b828d42d7af33789dbc1aa9ca854e40d2e424c3638a4c256e0cb21e123559a4d961355af89a8461acd7950e6f5f0b55de124d97726d9a618a12f2cd50ca1b0e6f57))
(br 99
(br 155 (k 7 12 0x30c6190a48d159d8a39f585564de30c854ecc2ab26f1f93b58c9b27840e75af19b792fd7c6c8bd366ce214d932ef227666c8d5b2271525d422dca31ed1535a7c5e9b227cb74d8be1f4b361a273f165ce8d6bc963b3966bf) (br 171 (k 6 11 0xf69192e9f0d34f97b7f1ba91d7c52992bf2ce184972ee8a5dc5f669155dc5f25d5d336125156d555415867662c9193f672468f61a273f) (br 175 (k 6 10 0x5a936cfd1485a8359425631ba91ad33b1492c25db661219a4ba4cbfa2895a53492f6b22ceb0eac6ededb316a84a67bb1418a93e5fa8f8b5ce773f) (br 179 (k 6 14 0x24647e3d7f2fc5157a6195936d2942d0951d45a49096cae6284c3244184d9c0a9666a2ad1266c69b321586764ed478997f3f) (k 7 14 0x12356cbe4794e9f35ab0a16a096d2b289dc569586f6564b6b02aaad2b0ced13a58acc2cb728a84a2747ad827eaab0ced23b9cfc284b93644fb268e2f74758db691afc5a5619d8ac91f4b30e6f34e162945fd6c5fb7485a833fa3dfc2268fc78a556cddbf842d619dada89d554712f455a54b5745ed667f77)))))
(br 95 (br 163 (k 5 7 0xcd1b3094ed132c29c89eae4cd103096a8c5c2559336833f) (br 171 (k 6 12 0xb730c5ba7715143618cb5bb74439869dc8cb1d6c4fa4648541586762b2b6a129dae29158541485864ee273f) (k 7 14 0x2aab0cec9de5d2309eb5e95d655d586d6adadc17ab35e5436193e515136d95b50e46294dd48d159dcdc9da6e4fd3b5ba476f1492f4d9619159d93bb186cb0c6cc8c48a42b0cee7f6733ec5903524d917dc729d9f8499a504d92f5865556159e762aaa78983ed8571505792c6a2a7743212b1a7689a8461ace6f5f))) (k 7 12 0x186a296a6f2764f21261e7d5712e295332e459c245db0f3e9f1861aab913f092ae65b0d3baf9fc56eb29d82f6eea52764d986b356c9dc553f8f06ad65722479f13fb3143771ce1250c59a8749365873f196688d15aca0a9487246769c8aea7ac92ecdd32caea7ad1354bbcfe136f))))))))
(br 111
(br 137
(br 97
(k 6 13 0x48c934d5a1126514a55998855e732324d59a895963d2311a9348aa43e99a4e9514e5335a89d5f854cc576c9057af4c92ec4a8faa92d441a88b0a6ab52bca9388af2d52299)
(br 103
(br 94 (k 5 12 0xb528c9d1463d89b9ec6b52d0b668d243a84c48bab0a6e912bccea5e2bd359c9aaa9) (k 6 15 0xfa2e9ba4edd59d4bd3909fa669caba7d12234a746d50a928199640c6b42ccb39ad453ace9996b48e6e97abcc7))
(br 106 (k 6 14 0x176c9334b52bcbd06526c89989024aaa440a648a92f22a9fc8d7e48d9a4f90b27c933354e4d87b649522253148d6a57a845495e5093148d6ad1) (br 100 (br 151 (k 6 11 0x13d98a466e99b5731cb50a92d616358a32fcf628cc72ff16ad8c71cd773f09f3da7e6eccc10469334915e89529c9d5f97715) (br 133 (k 4 6 0x13914665af4c727eafa9c9fa72b5) (br 139 (k 5 10 0xa326a9eb3a9c8bb2f4b5c4b3669196544a12457a5192e275525aa7ca89baa2a7f1d) (br 145 (k 5 8 0x296a28cd9c939b8a935713e6397e5dcfc2f4b54f98e6597737) (k 7 15 0x137136bb29ca92d497161bba3a2fcbbab9575166e22b3726ea592f574f8bb8e69f2fc3da9c97af8bb2fc7e2eca32fc9ba7c9627ea9196bd2fcc73b0bdaf9765f9bc13f57476768704fceeaec191d9fa4d6b))))) (k 7 12 0x1294545667e516462262a145ba20d449fa668a915248f29ca042747b9f9121269acbc9cced0b8a89f6252f1264fa5f399885554b56cda41945a4ce44997665a6646a11ae5858950a449185128493205359c93f42897a73313773a24532a9)))))
(br 129
(br 100 (br 132 (k 6 13 0x4dc9aa969ba773f454cf4c498a6a51d3b9baac9894b9f93b9ba9d5b26a9f99e6eb1ab69311d59a4eaa45494e5596ebf) (k 7 14 0x56c8914248a74dd0fa6ea1a674aa93ea1aca851ba4ee24b298b4f8f76148cc55d13e4a531585222dec64fd319d9171dcb725848d1c48cfc98c7cbe244d22dcbf398ab28ca70f64badd364ed3333d1f43c744dc834f8a15188308398a2a67a85562644caad4e1c499355522a4a72ad7ecd)) (br 104 (k 7 15 0x2d4abe245a9437513685859974b52a48d2873a15d2e8929123a439ae84a34952871235cb2cc50a4354115eb4ab6988bab52a6eab702fc74d74ec512cd5b25d155b99a65a648e90e848b56b95eada2a4750959b5412a7d234c4a44878ea624c612cf) (br 132 (k 4 9 0x32ca151cb334c4cb3459b3cb7132d5) (k 7 15 0xdd4dca75799a6baf4cb136b517a69926b3102ab2dc27a4690e5fcedaa354bf6b9314dcb3264a72accb2fd9a4d51f28e55a2f3727ed721c27d41b0b3ac4a73315ea844cc9b907315e9564c4872bd9e428dd335329133a2ccbf4286aa8250d146797e912824f96f315784fcc50b0c298943751c49916657b559a2d4b321d36a9))))
(br 133
(br 84 (k 7 11 0x25c5f50559334bd93e4496b3b25291a7648cbe9bb294f53ba8975a09434515e545419da8b390835ee7e449ba6793f33e6a244ab9233f51d4521d359187d2823ab3440a7450cf48b9fc64996a35167309) (br 104 (k 6 12 0x8a842a86124ed5e6b84ed49489494ed473f8eadccd156cb21253a3ac90a15d6122de3a6b99ac711f4ee3a909aeb5) (br 132 (k 6 15 0x9d94213a9b12c4e97c9ea76911cd6e53b24cb0952849da7ea764b1c22a91274ab64912c32bc2859255986cd112d5) (br 100 (k 6 14 0x1bab7242ab2d49fa7a94a76149d8a873f35575a889dcfd75545a1a5902b0a731d0935089f28c90a9d7a214bd28556cd10a25d154893a19d1732d562a2914856ac3) (br 72 (k 3 5 0xbd334b519a42a8495) (br 68 (k 5 8 0x2bca317a5a9aa7116a6e99a612044697a66c8412691af59aa1) (k 6 15 0xc32dc48c971ecdd52ea29ca2a7116a6117a6696b411866396e5a9155ec849d96a639965e88a99e91af4469324f956af14748d7ac766863c8c976ba8435ccd509e4142acadb23455ae3763a81)))))))
(br 83
(k 0 0 0x0)
(br 139
(br 156
(k 6 11 0x12314655b3466b744eccb8e93b32d8666b24265926a99a44c24b18619ba66e84aa97ac9988cbb893ba0902a90d7335099b9066592aa1)
(br 132
(br 91 (k 4 8 0x9adad8b50cab2ec559772327e91a6e989bb3b) (br 103 (k 2 2 0x30cc7) (br 97 (k 4 10 0x1374f53fa8a8298922a90899daca65aacbb) (br 106 (k 2 3 0xab334bf) (br 95 (k 4 5 0x2a4a13346257534a3ac9) (k 5 15 0x9f142312ceaea6927d1d649a66b8a1688d12859a46aac64aecc7))))))
(br 144 (k 5 9 0x50af4dd2da2eb1a469ba9b17a6598e5fb3416edd33592c30cd9da86d7) (br 153 (k 7 14 0x224dd1422856a44855b2cbb549922ee4fa83b11ba4ed93750bd2749f648ab68e25225d49b32d0f31050b2d5626247a464f99ea132c895e98e2ac9da5ec9142d55fb34648cf32da31d159326a2192c9a86a998a82325222475150532c3) (br 168 (k 6 13 0x277575fd4315b9ba3aa0a63751435acd791a3a9958425537a188e97c5ae3e694d548d6bb9ac250a627125676187314deb73f) (br 171 (k 6 11 0x549924f57750cbaac3454ed222a49eaea44aca913e92343cc45f98e5e57acd13125541548f24492248d32c3) (k 7 14 0xacced6b5855f50c50a775b2b2b0e949f8cd244c34c646ad866b44a14c68611f9fceca14c55bb0d14ad95b48e768f84c676b9d6c9daaab5c7e7f750bd66a3a6bdbc4098126aaad84814c89b35ccd68da49ba3e56e762aa6bcec6ba8a66a845b9871f0a14e8a144af67f6311f285415868a48dae4fe3b5d)))))))
(br 151
(k 6 10 0xa0c84aed8c9dd0d4b47466a3b3318e90a2a9f8b5b56ab2429cd2cbb6b9860a1d453268cfd398e8a132435d4268c866323)
(br 153 (k 7 15 0xa5c74af514264a9b5b0ca5996b5b3c438b3a977f5b98f3b28e51c50aab579d84faa4a10c9bab12919882f4af4fa7f572734709f47c4c75635b2cbf17eee3995f3731d9a2ea9cd44aba3e47cc426f7554a45212ae9c9594ed2290a658627351685315c4b5b463b23) (br 145 (br 156 (k 6 10 0x989861c5318499ac91571847f84a8a335554f44dd9a9ee166240aa48e8c71fcb555ea22f4cd90a6432d3126ea3d159aae94755d4517a7120c5dcddae312cd57612a1) (br 159 (k 7 13 0x1774748d2aec335c848be2fcbd13a69addae2fc4f485867b057adcd7b5e2cab9ae4b16c25eee2f8d116ea3a6f45578af62c4b17e12524a3abcbd8e8cd344b52f5ae2445b2bd212f586ab19a284d16b951685713463a486134b050d155e8e8d1285ae19254d4586bb0b3b694262ed6284d16bb12d7862ea29adae3e54547b9aaa56555bf8a8951a3db4aaafa95376af3b) (br 144 (k 6 10 0x5d4a2aeab2d64a1d6cbab4ec9d446b8cd35d09a196d5a5652f3519d8bad45a159579989159ad5c4c55e3761255cb366dbc9893135d09a193b4deff47) (br 138 (k 5 11 0x2aaa8951aca933b2a3434d53d5bc9daaf1f16d669866b8a1d455d4d61337) (br 165 (k 5 9 0x55d314d41c435264d56896f3550d989318fd14344d54c68b47) (k 7 15 0x13531ca1a76aca6eae8a93466aa4d5d69156ad8ceb26b5a65895d7023137b4efa226509e093bd884e912cd2449d9565db5d095084a8e28fe244dd47559929923ad568947084b56aea1aeac4dec68cd663450b6d5d715766ea48bd99757c9a8e51d6919a6ed5e86b5985356622f60b44347d095e5aaecd5cabe4db1165abaeeafa3e55e92c7dd4526aebbadf6b4368b51)))))) (k 7 14 0xb692ab32d4bf14254af45e9525a936c913b5a9525d97e1373b6486bced1d5e9ec4ed7aaba966aa1c06b2d67eabaa28ad8ed65d8234a16897a6e9cc8a8bf9fe9c90ac7651515ad61524959fa4298ad67611d9d9ae84cfcb337531a5adc2bcbb2d4484915a95e934d4b74c93b16b4ee7ea5a4298ad4bf2ed922d65dd8d452873b52c9dc2552c313532e8a26c87262a1a5290e7cb0ad6af30e96cf)))))))))
(br 106
(br 139
(br 103
(k 5 9 0x2f4b530cb717766a262a48b2dcab4d9aea118666953092124da266b986d1)
(br 145
(k 6 14 0x1b53661a26bb22c7328639cfc8992ad31569fade26d7669a5c2ed2e89a3c64a42409b22ad724fd1350afc618a14d97269adcb5a76264d12e576d7)
(br 152
(br 80 (k 6 15 0x1122e76226cb73f152b55152114e4fdec2d67e90dbc672c67325f5722c5b97e2dec6448cd44cb9cbcccab89b334b99fa4297) (k 6 14 0x65a74cd06d25c511a51f32d3a429515149d90a65ce512c9196428891952e4f96ea906932d1f5a90a43552d127247d3b5949fcf52fb693b32c8566a3ab910a448b71a552bd))
(br 68
(k 6 12 0x2071d47d2b4dc2775750d2f4dea2b0975555619ccfc4ed33a88e250d14508e2c885fabe4fccd3f287374bea22a3335c52baad6c4cd2fa88e369)
(br 75 (br 180 (k 1 1 0x121) (br 173 (k 4 8 0x13f27f374f5571722e8dac691a66c852b) (k 7 15 0x2873f6749f994cd1728eb1ab6a7a868b9668d48e93d5c9861b6c3474cd27ab99f944274993e8e643936669b46d89d4f67fbd13b63d6b206ae8188ea6c819ccc30b9b0adaaacee7faf0cd4251d9f91d8195795e842f8e64391d4f57266886a3f3f61e4c6197233a4ca756d8499a4fe3b85))) (br 54 (k 5 8 0x19a5596a44ccd648d76884753e4e92a899f5b33f) (br 159 (br 40 (k 4 9 0x2dcec5fb6d0b0b9539a64f91e5f96e36d867b) (br 33 (k 5 9 0xc321aa723c9f35cbf0e65d8de4f91e30d6e36d476b866a857e7b) (k 7 15 0x26e2e56e5f9ae7f0b95b97e6bc0cd31a2a31725553dbe91da38a16d93db58811518ea1261adc50a9c50afc81a26d7d098d1424aa753dde921346d27b0509f49b1a6b930d6e2854e19aa15f8d12edae19136618bd36543434a15391e2857e0bea32edae27142226669ed3e478a15f8b92f4cd2edae35))) (k 3 4 0x23c9f57cbf))))))))
(br 143
(br 103 (k 5 8 0xb50971cd336196aa928a90aae33666b58af5aa844256a469865492ad1) (br 107 (k 6 10 0x98ad4cd12e578b530d3e10341485312d546b90db24cc39f9121c521598aba975191a646da46ca8b325d31456822d6f21232dd6b3f456d62f532a11666196a428714dd49468a29333d4757223542d1) (br 95 (k 6 11 0x11d12a7d12e4a89599ae4811235cad4891724cd418eb645793a4a99a2836d3351d5cc2410e952e612c90972bc73455336c88ea5d335c992c3) (br 91 (k 7 15 0x51d1d4ec4f50d1a957de91d11b09d08b930c4ec27269727e5ca762349d849448e9366193b2d69ddcc61a0daf4dcd39f9ec4e91a5e9a2649b46196d84a3b850c93463a345722a49d8494b4cd86b30275864db2484aa6a25c95768943232da84c542e4812d4c9236da3692f9e97a4ce3b31) (br 75 (k 5 10 0x68ae4a92ccb530c9f947205234f92337840a645a98e161750e48c6f6185aae4d120d26af) (br 71 (k 5 8 0x10ebb2ccbd2d4c309342cc3ab8c336c4d254ee1669336e8e2cd0eaf) (br 67 (k 5 8 0x19c7328d7740cb316b5f49336e2a368a3364d12a4a123566af) (k 7 13 0x21661abd0312655d7f50d2f4fd1ca38f76719a30d3f58d762ba0642c468d648cc69f28c61a0d5f370c64bc6d454b3499476d89dcdd7f48d4715e8aaee33647574bd3e671319193e85a5e19c4bd668aa624c54591abd039b89f50d2f48e8e6f13148d3f5bd575d8ce399a6819311b4988d114d43a2c8c6d9871510a46acd5e771234bd5e30c97a7cee42d2f1635d95e61a7691a5e9f9b8931763da7eae7f))))))))
(br 129 (k 6 13 0x27a5eae41f5155b9665a4a3334bb2cd321574e67e8ad056b5ca121273f68b5c2cd156babc3b92e5b8cd44c55c266e16f3fab88a96741425aebf1a29ca26284898e99a4fd1d4e6126baaecf) (br 160 (k 0 0 0x0) (br 133 (k 6 11 0x1873f52c9f942af0d1227151b5232cd5f2f2a2b0902908aba9c57a26b55095768a5ecf115578ce9783462a3699eafabac6398fe23c284b52cd3240972af33d2ed7) (br 145 (k 7 13 0x4ac3fcfcbb1736f0d14c55e5dccc578b55d8a19992110264d4499a867ebf51c335214c55e2bd3e5451d9996f2f131548f240a4216b574bda215751d4ba2a62af26ccd44d42cf0b92842d54b3e91a86b46ae978992e425d6aa1142468975ab467e15f3f4bce609cad5433f2bcfe1328116a84c8531132d126244ae576d7) (k 6 13 0x2aea9c545a986998a3a5e9d9b7872629cc2498cccc39fafc4c4a15dd3f5fcdc52cc33450998899424c33453d9f8b9284d18ab5ca5a7e6189fa5ea1142814c666849374fd2f689a6cf)))))))
(br 101
(br 139
(br 97
(k 6 12 0x1ba3d1f33c67a2d2f19c10c8b64c5b2d4a0a462a4cd9889968d149dd44a0a6267ce427d3ab691a66c852e33ccf57)
(br 129
(br 103 (k 5 10 0x27b31344a12eb6d131bad642599f2f8e7092871d584b5a8ea9ac313) (br 156 (k 5 7 0x23aafddcdd23aa2da48e9ba17c2b4dd7e3791f31) (br 176 (k 3 5 0x5ccc51f4d51d) (br 181 (k 5 13 0x5bccd1f4d42aeb2d155154d5b50d7e54d43cfade54d478f8f331) (br 186 (k 4 7 0x98a3f43263412833554d37) (br 191 (k 3 4 0x11f10289cd537) (br 196 (k 4 7 0xc9abcc51d5748fcd533) (k 6 15 0x1370c92f8f33126208d27cb7324e3310e3354ceae0c95fcc51f4d498d0c5fa3cb724931374bbb11b15f91e8f977a1e4cb4aba177d0b1641cc4236626ecd533abe74a8aae99))))))))
(br 153
(br 103 (k 4 9 0xd142428cd189a3a849cc9b19c39a3a4da5e8b) (br 151 (k 4 7 0x5043454a55b34b92b66ec74529bb13) (br 181 (k 5 8 0x15f26c548a92854a649b655afc5c94a2ed1f8e91a339a6b7) (br 161 (k 4 7 0x2be9f47c8f2dcbf09673) (k 7 15 0x574cd13d4d53bbb91a4f55da996eb2a145dd3b54d4a5596f9d13e47a3e990bb2acd328d3e6396e479472775767d7e4c57747545afce455e6255e46ade242af775a54a4e5ba91ab77f2d26ea624255d336af75)))))
(br 105 (k 6 9 0x50d0d28ab0a439f2baa8a124c50d4fdbd8f19a112a584a424e509484b75c9b2bf13b4c68a2de8627cc72fcb7aba431f0dd436732f) (br 99 (k 6 12 0x185325c94298d155d1b35115f27d1f2fd515297b5748413b52ddc4f9b65bcc523508a14c49dc750223a4ea95234c4cd376121bc50a629f2fd726cce44eccd47531376732f) (br 93 (k 5 10 0xa2a94cd2e44bc8fafb455297a5bd5d214245f94355d3e262b4a7d5f13ebf9ca4247d7b7b) (br 69 (k 3 6 0x2e4a72d4bf2f4cf) (br 51 (k 2 2 0x25ccf) (br 45 (k 5 9 0x14a2fa5c875652114e4389b17c874bc245fa5f1317acd) (br 39 (k 4 6 0x4ed93227ab1564f97a345455299ea3) (k 7 15 0x11f23d1333c16aa55fade4ca3e4fa425599f7b137ab2621b49d334ab848bd2955ba2a4226d9ea30b514abf484ab33ef627c1c54abf097bb936cf518dc4d94526d2eaca768993b26c89a764da8e129084ea7290a5d7243)))))))))))
(br 143
(br 151 (k 4 6 0xb9334a5b0d1d15733d0e4ed1d6396f33) (br 176 (k 6 14 0x10363c9f5b986b4a5ca098633613310d3bba6212b49554a8cdc66d0d455053b1036933aa0b2abaa8b3184a945b8af61c5450992cf) (br 181 (k 6 13 0x9194b61abc10ec342d5f5719c29631b0d3b42d7b36d5f3715f4715e64a5c4ce566d8a52bcb94553181adc3990e4d854c255eb68a934586cf) (br 186 (k 6 11 0x9723cbf30cdb19ccf2428495d8eac69da16b705d4f85d91a164c56e4cd4b16c4397e8b24297618a14259e48c9342cb716ec31492342ccf24685b0c8633ef757) (br 191 (k 6 11 0x48c9723c48e12bb9868eac69dadccf51cc3aba5a972a090b54d2316ec933ac4b3d7b848a3abcbb2f59a16e43abc95a5d8757) (br 196 (k 6 10 0x1034cd6e3399ed128541484336124293228290c25451a244cc4ba2e489264522632333d0b16ec3219532f50b33ef757) (br 206 (k 6 8 0x4cd035b99ea3b4484c84688d1988976199a2635f5c4a2a6323848c333491af709429215b5092053357) (k 7 12 0x9733cb1add471419893d50612425214cd8666d5c8e857b0ccd2beb88e2cf56d576a6b2c26ae852c6a390958ca0cc4cd30eae55c972aeb731d0b931ba52a464b91e4753b42481285414856ea38cd151505212e8b2d44a14854121af70916e4f8f6449ba344a191d16ae10e31b0cdb1b6b70b784b1f2699))))))))
(br 151 (k 6 12 0x1474dcc74c499c742d4c35793e2bd4e264c2ad28a9bb5d09352ad4d16399e544a7554d1284cf31e67132828a9869098e2bd4e5b99f0b) (br 99 (k 6 15 0x5ace425e72bfb6c2ba5aa82a55a55b2e4d99cc2d2128aa5cac2771522b0b508a135a6215f0b95cdcaba2b3311e988b7a66a14c66e2bc8f27cbf4dc5caf6aebab1323) (k 6 13 0x11d29699a7313584b0cad231b6454b0aeaaba73315b899a7c5d93199afe462dd2395891a840d512b0ada6ea122d76d508355ccc62622aaf40e164ccc32bd435bc4e69699c4c89caca1c2d9f37)))))
(br 91
(br 151
(k 7 15 0xb49bb3b474618b4a82aad6c9cdbc6bd46764ed830bf98aab5bb193158e873f1866bc844ee7e34463ced4a6e99e5c93b2ed87330ae98715b1aee52e62195b1c554b9da3a14a545ba8acec9da96ae99f1d99c7cb5aae2d5a65d95d51c5db1695cfd4b2e221cd72bd43398e8d198c8c374d9296c79fa7213f154fd395c9214383654b3f485222d55e55d6352c20e2a91abd8655d4b4e5631cdaf0b)
(br 156
(br 139 (k 7 14 0x10b5051d30c9f23cbf0639b70b506126193d5463a5ad6355d559dcfc4ed6547502b8a4369132649b2364a9a091db8a42dd212529866b8d730e8b2313f294bf5c902549922ed3e2bec92beb98e98731152cf) (k 7 15 0x4ed4748c5ca62848a72d541282b9424996b850a42d791cfc84aba9fb1c64a46cf1314259363909aba7e515094c607371095166e5fa0667ccc504c39fa6f2b2fe5793b27aaec267e4ed45ab8c92ae64c24c32dea5a0657a83459b89ec251d67881d5cd34ddaf0b))
(br 176
(k 7 13 0x4a53b52c9f9092bd154feaf3733cd7129a5ac62cccf4553fa1c7c4250d29d5d30eae52d3f0aea974730d5f84af3578fcac5467e2e4c34c51f17321424a2b66b1a7661caeaf170beabb3747d925d8c95f9a66c9374fc84c55316b99e13164c24bf17284b4c8aa62d72126bb3eaf03)
(br 181
(br 171 (k 7 13 0x4ed7734d2b27e85cdccf0bb91b5d4713f42d4b6ba8e35d9f0327e13785a6691cfd674acc5ac623aca5ac0e1259c634ac99cfd039883da165dc0d3f28e9fcadaf1f13626d3bd68872e56326d3bb28d12f4d933d1a4ae1717) (k 7 15 0x40c206af26d8bd394b61881d456530d55bb8b523a61b86cd97f77b1a771f17691a564fc38e4491ae63ed733c8fd1ca5a8a5dd634ee3e2b33f91cdc40f1258f3623ea8cfd5b375318e93358eca40e1717))
(br 186
(br 171 (k 7 14 0x2ba91c2d313569f8a3514af4fe17374cc42e6e98cacbf33c42d2b578fe9f97651b5c4fc50cad316b93b5fcbf4fd5f9b99f0316557e56c596da5945425635b6164c5771f10b5054a3449d2a4c9374a59896d3755d84848a5da5212a94ccbb5758717) (k 6 11 0x6357d57607374cc81cac40e6e6bac70b15d8494b595291bb518e8a5b4555285514868a4a4815c4a1486c658e771f0a147cd999b0e475594c5739f9a658e764ed3129d3756e0717))
(br 191
(br 171 (br 196 (k 5 10 0x10e4cd235c9362ed87171098ba96c733ca09234fe8abbadab1c7c2ee4685a06d7) (k 7 14 0xbbd5499b029123e8bb44c0ab37112e8ac8426e91c2d8b4ad4b84861cad8b52c30e56a0ec68a45d239d93b1a70b48dae12385b1695a9709252a0d148ba473b21691b5f8a7126ea398e425512473f4862e2e60632291acb098f979424a730dae345710d3859769f0dd848bb6ba77232c66be450dd8a1461a1612e99b0cbb2f4c9374d38ba0645d8e4ad9b2ed4b42ca5c263e4fdae99)) (br 196 (k 6 15 0x252475635dd3b68942b8a42a0c7cbf192ac9aecf59c99a9650ae2a0d7cac9034cda250ae2a0a4317) (br 76 (k 5 12 0x23a9dc7d0b48c8fa1681dbd670dd8f942a0a475f216819098fcfd4727e919bb17246d7) (br 66 (k 5 10 0x1594a4aca766bb444fd3368a04a123e8bd449995f8edc484c84919a2509095651d4cee245e439d) (br 56 (br 216 (k 5 11 0x36dab66d3b0c3285215063e9f97f2b2771727eb1c2caeabf23) (k 5 15 0x61cadab66d0b52e3e9d9aea3a2ed12848edc521)) (k 4 6 0x4a4a3b45172048eab37122f21))))))
(br 196
(k 7 14 0x12313fab85dd5e460f661d5e56d731c95a461934348e7ecf0d348cd71aecfabc2c99a1258c5763ab923add22a99d253b688d7426e250a8290830e4694acaafcacafa5267aca35e474b212a0c2cbbabc7cb29b240d3368942b89332e73f51662a0a420916893a5e9ba64cc42fa564fe7642d0e40d37092b657e624fdba91ae4ae89920d5f4ba665db0eaf17)
(br 206
(br 201 (k 7 13 0x4dc8b9ba33e9253b4458d6757d4745da2710b9374a768a04a12ba4fd5d84ad2a5a677123e8bc848ba47312963db165d9565dd9b1ae57c8e5628f2b26cbb62e0623e6794e9bc249babcb930cd7858a542cb930e2f57) (br 171 (br 76 (k 5 9 0x214612ec909226897c2e4d18fa2e9ba5c6b986a545447da2dd) (br 56 (k 6 11 0x1a681a673b6ac99a6e61d2d8b27e9ba4661cac99b364853130e56596971f1378497261ac634dae9dc2c4fe7695a1717) (br 36 (k 5 9 0x619a3232472b1870b212999a3031726ec5d0d1315c971685314866ea49ba5d) (k 7 12 0x2fd374cc30e472b26f0313d84af2ae92161a671f2ca8597261c5c9b89bcecab52e4635d494dd2330e564ad4b8f8b928b1f33cd74de1655464cc57113643a05218b974374bd91a5647cd78588d42d6527e0642cc38ba1a27655c8d2b0c35c94e9bc2ca4a6f031a290c5cba210a5b6aba6ea7a5ea1a52cab47d2b26f0b1a3031656ec5cba35)))) (k 7 12 0xcf2073751d332926ecaca3c2c989a250a4317109645374889dae4dd515a290c7c5163a5eaba4866e485ba34521286923523e4862e4c5219b8d1a49ba4911f35d4745da240909476e25093f52d5f48e62909c4918a493b6ec7d4745da25088ba758d185794564299)))
(br 76
(br 201 (k 6 14 0x4357da491d149212f92a485726ec7d472473728261acb172165c90b578d3849434dd3348d17619af57084aee469866bd5e7e35d03578b29735f6af455b4a089ba830b4ad4babc2452966d74763fd9) (br 211 (k 5 9 0x4ad334dd030a0d5e7e4fadf171211a695a9757848d3b6a771f246d7) (br 216 (k 6 13 0x9da3a6da8261c7d0b48c60e3f3f51c52a1691b5c9fad2919bb172765da56998a548cdd8b8a32ed634cd2b40e6e4545068a5de130b4acbb8f90b48daf57) (br 221 (k 6 10 0x99c7d675bd5f51d3f21691b5c9fc5c9da5661a66424a530e2e4aca140e6e2466ea7f4514785936a5c263e4fdaf57) (br 226 (k 6 11 0x1334ad2148c9dc5c575a250aa290a831f13f57e6ea3a6695a0627d5f8b852a829f9bb45296a0c263e295af57) (k 6 15 0x13751c9fc5c5dea224551c8a42a0c7c9b9ae30d094ed294cd234ad034dcd79f93735d5e2baa0d1459616a0936a5c24d78fd5c45e7e4f95e282bec254535e3fcf))))))
(br 201 (k 6 12 0x12948c8d45d1d5049f8d7b18c5a93092bcb915ec335eaf0b28699a4681a6c8fb6c9ba6695a1642cc35962e1494a7631d8f97747c8d45c849ae91a1b0b21652e46c3596ae85) (br 66 (k 7 13 0x51d334ad0b20699a43170c3b1a129da3b1f2e29886bc2d33213171af034f86edf4bd4558d4d55d9191722e9eb0f2286d5c9b93b8fa564dcd74361623b3f375318b884cfd6f91915375310d7bb91a2ed2b61a17230af30cd7858f64d91f40d769f12b45eb228a5391436afb126695a8e859ae4fe2e4753b8f8c35dc9b9af0b1af0309f2fd871712b5961298c7eafa7) (k 7 12 0x13181b6dab62d3b15d285414863e57e7f2b0976da569dc5caeac658e7f0b11d9f9a72320691b56515812538b5dd6d58caeb0cd78588aa626ecdd331af232de9fc5e76051dddae7b4ed2345c90c2c8d30e5757))))))))))))
(br 151
(br 81
(k 7 14 0x193312765eaae6caa29ea94cf163b59761af516bd975cd6f9d96318f3badcfc66972679af2123a9d99f332c2388a929cb598931b4ab66e99e0bb5399f870d9ad95156d559dc5cada575d1b2d19f8cf26ad9ab75d1ae5399e64dae2a316ceaaa50afca72d6af31ccf99c4c5793b8a9ae67a3a149bb98e8bceca1a96aec74cf99c7c5ea3e8a8c747caf29e7631c8fb18a72bccf456270b)
(br 66
(k 6 10 0x35d1342d1f2268598e2ee2ec90bb64a844cd4a4f992d122e68a3e5395ea90d111ac3578c33351d23a68c8c50c4d8e31e2e1873b14a55987174743e94313538b35a489a2f3f485ae99)
(br 61
(k 6 10 0x22e85b1c8ec7c63a3a85a26a72469fb5c438c35adae5399e2667f1868b2ecc78b8c735e468f863b5e168f)
(br 56
(br 76 (k 6 15 0x42e26999419d96ac734489a3ed3276b324690a7ed718f1717a6b8bd35e262f62ea72769f0c789a468b93b4863e6bb0c30cb53455d4cd232a31763a3ec9) (k 5 12 0x45c89a2ecda2c5b1a160d3f89a2a90a3e8bcac4593f4ae2e91d6c98a3e6bd2c2bd15899af0b))
(br 51 (k 6 11 0x11d4c4d719a6bc5d1f42c6499e61c4c099c55926eb1e262731d44e461773f34cc73762e8f93f30dae99) (br 46 (k 6 13 0x52a2b1335d1d27e989313f9a6c923e85a2ed10af89a62a90c721ca76cc9f326762d49f9baaf27c4ad0b1b58ea78993947521918d322c529bac78b89dc55214763e4fdae99) (br 76 (br 107 (k 4 7 0x2d5175a4b348d2117689a2f3f) (br 143 (k 3 4 0xc713f3b4746396721) (br 139 (k 4 6 0x374ab97669a9c669514cd4a6eb1d21) (br 145 (k 5 7 0x3e972c7266286731d1865597669868976c79f93f13) (k 6 15 0x2bc14b39a7286b1d4a5a9a2559864f859e1cd164cec3752163d8c439869b89992268a9468c5447b758e2bd3e2164993e61873645334e4bb52b1d4f13))))) (k 6 11 0x131474d72671742d1305dc5d2342e7ea5833d431323b1f48e6690dd445d0b9fa968ad846c952204611264f95667a846eaa49f97669b262630caf2a4d7918649431335e1739))))))))
(br 81
(br 156 (br 133 (k 5 9 0xcd2d4bd23c2857259b1c9fad22f48f639b6a72bc54889cfd5745d42a090940a42cf) (br 129 (k 5 8 0x2ac4c5926dc5caf14e44cafa3abeab8a18bb3c22a9eae4d95299ed7) (k 7 14 0x2133b27c4993ec72ad3705c9b28128556d718e4255d9fb3c669422ae6ca773f0a75086d3350dab91d43677316493b6d8d94f45089d5c953310b998da57a2a46c8b99d97a811734109d5c9069bcc42e676b59366d9c54a34cbd594c755d9f170c7a3ad66786391e5f93e559b731294b9acaabb3e2f330a0a9569266b7abeb2cc4cf8ba7f2b))) (k 7 15 0x22cab24c6db5c9fa8ecf1265ed5f14b3b2ed4b4f8bd976a5921456769f6493b4248f51c509665a976d76d91d67c7c67a6e33d578fccc6b8af2f4db33e3f2b0c927d72324d134d6a5d9b627d3f5597a478a52068f91d9db24d934d7e2ecc9262bd538cd2ec9f2fcab6b866ddc7326cd767c5c4ec5e99a68c5d3e4794e579454759f0b))
(br 139 (br 110 (k 3 5 0x63a07412f45e95271) (br 180 (k 4 6 0x31cb540cbd18e6da045f5855559b21) (br 145 (k 4 6 0x2f489a129dd4466a846b99b21) (br 159 (k 6 12 0xb9ac69d93e4b8c325cd7cf9fc1c59a6d13e4792eb5141619765e99a69d5c4eea21a4932f5375cd3a42e7ac727721) (br 79 (k 0 0 0x0) (k 6 15 0x17ac9ae6a5061a9cbf8f6c735dcb6f4538531ed8e6be8593186639af9f529fc14e7f52a2426681a94fe5f10352a3c2858e99a075f)))))) (k 7 12 0x57a94972cca2a43230aea930b8499d8ecfc2f4f633aae55e473b10bc9aaebfcdd330a0a75159fcac4795e4f8ce2929dd449dd84a19f95357450d1eae2cb579bc4ca8937bb93b30e7eb489b99a5aaaf512aea14864648e5614a55e4659aeeaf5fc51d4ab49676f24648eaf5f2af37858a3b3eb34fc9f36e06d7)))))))))
  · exact (br 148
(br 141
(br 137 (k 6 9 0x19e61ded470b26fa5e51549678cf8fd7c8799e2935f6f93b28f3d5263f350a525d1556d3ed311556e6ad7) (br 143 (k 7 15 0x9f28ecf4bc5b8a94d4b75ad2e8799e63b0c9e87b4bc9f176c3a2ddc524e25255a4c89712eb70ddafb1d874f0265ba96add47a78b5adc6eb0d2e8786ed3d3f638ad4b4dda2ae43b8ae67cbb2cd3f5b8b73f89f1bab92444fb0c9b4b8394f46d065d754a6eedcbb638dd32c916fcec9693550efe655452944115c994a93b514cf4fe924b572d7172bba7e6e986cd) (k 7 14 0x2dc8eb3d0f21e4759e63b2d0335c6ba768e8cf4fcdf43ef62e53b5488799f4f37cd71ae639ba295bf3b47616294c718f455650f21f1d25e87ae481b5da630cd74ee6b3d0a4a5b47292b9cfe3a61865a926ea8e3ea9f3b244a3aeeb3a9e9fc7485b35be5c93b40c4553f5714b48eaecf37ca4a073f53daf43)))
(br 161
(br 145 (k 6 14 0x9eb5cb93344a9726ed3c47dbecb86fabf1f5b8cd19a9db7eae2de9e354df9f837cbbceb5aad2358d4f4cd6b93f27e459bf5735d9f451beafa7e254b932e9e9dcb430ccb374b935e9e66af635e7715) (br 133 (k 6 13 0x23aafb7d4b1bed74bd371574ddae57cd72bf574de76aca3b030b7354b29baa4b7d1f4de3a6199a30ccd59d57b18df47e9f3f0df6b99a4dd3f8e86fd9d574de772d) (br 143 (k 7 14 0x169614a79aecf166ce9aa67c745499a5d9be1bea59c4292964d6bcb95993d67555644cbb483252f5737d4b6786fadc5719c6fddd8719ea9abf576ed144aeeec78a79aeb7b592b4dd4b5ad9e4dea73f19ea98b329665b3ca8a5f772d6a9cfe3a1733dddd9b24d5f54d2fa299b03) (k 6 13 0xad2e46a99ed74b4cd028b3e8e51dae2dcdf2acafaa6adb3e7e1963e97257add4723c5ba8ecf147a4996df29e5f1d1478ea5e66a770d))))
(br 111
(br 137
(br 106 (k 4 5 0x26d2323464a46a922b0b) (br 103 (k 6 15 0x47d0352458a141c8c63f91a54abe9aa1643726ad1529aa179d14999a468fa9f89131afa3e9bdd48ad8432ebeada172f) (k 7 13 0x2d4a7334cb3da946f0b1afa9e4b63e9316a18ea52651a3f8a5549a72f16a5495e43d62bfc8c5a54aada468ac2c42d5e539526248edd5615a885ab4a76386b4c42265ad758a7c3747d4352d5d5524750d4f49ad856a26d76474969bb6121562c9)))
(br 133 (k 6 12 0x52c7d2325aa59226ea3f3b5649fac287a764ed3f32cdd8fc74cd0af47d674eccd9fa5f4f14e23ebacfe3a18f3f669ae96c3515) (br 145 (br 191 (k 4 7 0x9a97b9ed1447d975ba6e9ab5ccd) (br 196 (k 4 7 0x5153b13566b1a6ecc50d28b3d) (br 201 (k 4 9 0x28b574353d565374c498a3e9bb3438a6ed7) (br 206 (k 4 7 0xd34f57b57c712349ea6335) (k 5 15 0x514d73343528a4973ca2eedc526e86a7bb119a5d28a6b9c48515b311ae66a63a71aed5))))) (k 7 15 0x4ecb0cc456e622b6b754dae668cd97a670d4dc58ee26ba8e3daeea999e06f65a4ca9a6acf2dd2f28e5ba5e69d2e8a2d75154cd34d65a5ecd32dc9b19f7f32d37819494bccb374b08a2d46926ecfe771f1ae336631523e26ca94d45698e8727cab4bc9198a9e5fd6b6252f57cd38e92f1a69aa5aab669af0f))))
(br 151
(br 133 (k 6 10 0x9faa2a593f40e1a8f99b632ae66a969b8af5267e55d3f5a60614b40e6f556162b3b0ababcd395d3c67a2b13) (k 7 13 0x35c3fc3ca2a971f40c898a563c899757d3254787a3ea923aa785799e234a956d9c6ea3b3135e2652d038fd444c58e868996b89ecb44f9928515664b2e1e35cc74b4c98f8af2c68f47e06d31665d8579a663abf4b2ee8a1465a94a999514f4fb1d22a98a6eaf23ab923b6313186aa24c62b3b23e98d1606b7))
(br 106
(k 7 13 0x23acf40c55d454c59f2344c86a2aa4a6e89a562bcbb91aa253e16d712e5daae9184eef6c4adc8d262a95448ea770b9f8b34fc5999f1d166b944e06256a5adcafaa34748cc933ac69798edd68b1f0cf2acfe2d4c32cd1a193374b52b23a91cf6164ad6b28e919937b263a5187975450b62464dfd530f)
(br 101
(br 176 (k 6 11 0x169c299f1f4dd3b42d5b26e6495151d4b5591d678b4cd55f54586474cd85c3c30c9f42ccf87c5455a3e5b99f03) (br 186 (k 5 9 0x42c53a6e294af5159e4dd8685885cad1343485cdeaf0f16e19e1e33e8b1f) (br 191 (br 99 (k 1 1 0x10f) (br 135 (k 5 7 0x57e56bdb0c5a6d6ad99eab23f0b15e3799e3b92f23) (k 5 15 0x19eaacdc0b92b52ea589693256a5d523399a5a8fe5197745aba071f))) (br 196 (k 6 14 0x14f4bace5384794eab1ed5f27cb1b0d0b17998ac6cfabc3cb731cab8ce638b70ca46b3e8a42e071f) (br 201 (k 6 10 0xa2d5d03246b589f18d7b618a714e992b55685c3c2574540e3e85adca793753d478991f5ad2b44e8a8eb3c8fa1ec7) (k 7 13 0x619728ec3d332af4528aa940d152068f8c327c95234b93261e294952349f63854abcb72165491a4ab0d9e85055a16a71569787a8e226cf9b96e33c9327cb730e3e43c9f63ab45253d4349ea1bc528e9b94fbb2b453a269ba7a86ec461a16a3a47a78789724649d15038f90f27d8e9916b14b48eaf5f14e98aaf3534d0b87889ad70f47523a396e29e968919c499a2d5e3e47d0b43d8f9d))))))
(k 6 13 0x2625ec91aee8a246af975a3d16971f14557e3e679ae9ba972b4cd0d454565ae2d4d72e5318fa6e8ac0c4dd4ba788aa07379d9af0b)))))))
(br 152
(br 129
(br 91 (br 134 (k 2 3 0x64cbd2d) (k 6 15 0x31aad5353d056ac48d4d92259541ac94a1ecab294b15497264c5ca6a872d4ac4bed22b53d4b57254a9264c544fe8620dbe978cb4be9237c489625a936c95269b1d)) (br 101 (k 6 13 0x43e8e9b92e53aa64551d6faac1465f15c67558a52a52e538b56255129c3daa4bb47c5c8712e8fa3425e2e9790e2954ec90afa191a12ea52bd52cf) (br 111 (k 7 15 0x22e96a1a8e854d35756254ab52bc9d926b308eb4c69ab4853c91247692c48a3da4a6a5a895251db6aa22b7175252d4768621552b11465a8935386ec5d2d434449631d2eb1555b2443517163132bd522d4ad2ccfecf) (k 5 10 0xa79478795e6b94956d9e43ccf3d90a47d0c54aa2a195e698b133d1f2f))))
(br 135
(br 106 (k 6 9 0x22559324658c9566867f2b230d93510af868b1544df50e5a29642c353db695aa911230c87245528d) (br 111 (k 7 13 0x13659a94a7166a931c4d94a54ab4529125aa04870a5598a5659525a98e9f0d34d4f22b575216924b51d44952b104db2d494b51f5a9624292d23e2ee243a9628554b2456a3a2b44ba94cd2a5962a542564ad5865aab) (br 101 (k 7 14 0x2055a539123a9529b47466840a9d5a5c85d25d52ab1568e99a8d152538b925e9baa5569f08522d5a5791245caf29d2325c4bdad2f54972c3069aca925c85d21552449595248915e4b90aa92e4b654456d24b92a66ea512e4f942539860fe5391e5d5483fa5e899464552f4f8571fd1ea942972c9) (k 6 13 0x1665a95ecf51cab45c284af248afb08ba3d8b932464a3d0b2f0a52c49f2acb2aa32351c5ba49492e4a9968a3a4749374a9508a92e55e2caa8d24b92a65ead))))
(br 145
(br 153 (k 6 14 0xa9324b95269a2ec5dd6d0ab716e7b23e8f0b98ba3f8926f6b0d32de3ea3a2e6399e4dcd3b5b2c8bad6d52aeb581f8b34d2b4d52ef8926f6b54855a451d2bd6edf) (br 165 (k 5 8 0x11f32cb7149aba8697ab46fabea3a5e8fd349eb542deae55daa2dd512a4d56f8d737e9a53e872d) (k 7 14 0x5eccb354df50c31e5ea18d32ecc7658a93242bccb47c9210a93896f8b928749569ab451be526866a832dbea7d0e5b6916d5256e33d6d6588b2bdaa5b4d52ddbe37ccfa1886b7ccd0c96596e2a4c96fd34d50b15e57254973134b1a4ab68b570ad6f95722caf37daa56d1332e9a35d4fa193d4bc6fa5e5b9934d152ad15ea4b568b51)))
(br 137
(br 106 (k 5 11 0x8124d590bb6fa3e5799e9b0df45d3664db425f3f868ba56a96a2a2a5365aa919e225ae8d) (k 7 13 0x2e4a92cb49514266a530d3e29b374cc99d1d9e47cd32ec4fad73333e2e27caf63b2c9a9a60d46992464d346719e7b17254ab68a293a558d8f3267f2f0b52a4b18b90e4565e498a912fa48522d4af32eb2448255dd52a54f8a914f5322b7713e54a6a318de43cec54a4c639764b5529ac5ca2a6a8acbd922b4892bcc92c49ba8a9fa5a97aa53516a639fd9edf))
(br 149
(k 6 13 0x3fd5cbb31cd30c733d96ab8bb31d434515f699762dd5f34eae34e9a6acb4638fe67ccc5269a235aa5265e11a54a5d9b61cd352d5f4cc5b91a5355269cb596514cb52d4d16f334fdbb1f)
(br 151
(k 6 14 0x56c2d4df31eb69311a69b2ea1ceca132c454a52e56e4685cd6e6aaf9a6ccd5c549439fd44658b79dc7d4b165b18336c6cb2a6bb5cd4b8fa1b45)
(br 143
(br 101 (br 153 (k 4 7 0xa952d3715e8b98f5f5ecb716ed3) (k 6 15 0x2cab8ac2a9cb4d554496b7cabb0e69e254d5d454537a9dac5496e69aa28ad2c6fcec4f9266a96e679862af5f53547a58d5536a745)) (k 6 10 0x17b62d332ed6b52c2e56e6ea934d29b6114a9699a8ea9a2dcc96e8b752d3b9bb7c549922d72d4754da4857a6c3fa966ba8ab72a572d5))
(br 150 (k 7 12 0x2b62dcc930ccf6c596850b92a467b2eaead0b9b1a669f854a6cc32e6aed510a1e4a956854a6e9b35daadf27636abe31cbb34d3b65848b245bae5aa57d51192b7196d36fd845e4b1194ad6a5525e5b95c985675922b55130eb34d) (br 162 (k 6 10 0x24c5acdf99a9e34cb2b7e8637d43596a6cb14d2b4d554bb22dcd532d723759234d5362467e1ef3570a92e69ab09ab81) (br 159 (br 106 (k 3 5 0x619735721a8ececa1) (k 6 15 0x18652aa5592e4c92d2acaea4295a267af1dc8f5cd976e93b2acbe59452d5d060b12aca5224a3b4992aca6c48ab26494ab72a6b69bb7c6e9725a4a9374a74dcb9b295f5cd422b4dd29cb956eaf43)) (br 168 (k 6 12 0x2b4915b48919aa90d59ea3ac926ea194e29d5bab85db7ceeb2869ddc9f54c55a6d1d30ccd31d9637e7733) (k 7 13 0x56e76a0abea9b7d613542ddbe37d5f6993bb1d0c619aaa6972152b72b4bab12a1ad6b2b7cd5508b723c50b7cee23cc70a3a6a869f23a61b3cc49a6afa862a8ab324ad2945f33552df658b799b4d63c5b9a6c4b7d6b9dccc2a5aa5ec3f28d6e57cb654cce3f89f5d98e324896f8cf0abb6b7c631fc8d0ab564c94d94a61972b719f430b74f8dd32dbed3196b5d7e6757))))))))))))
(br 160
(br 143
(br 142 (br 92 (k 4 7 0x29a48adc48b54cb1aa9f9e4a5) (k 6 15 0x99de5914f5d5a88f24888aa8a87de70259d5d58547dc95160479d48a2adcc3357329906fac532659a4c494b4b6864b6c26588acb53f2d5aa2d69b49)) (br 162 (k 7 13 0x21b4d2ccdd0ad35752aaaa42a2dd549962c5a1245511372232d8d1a6aab0e249a94d55ea255cab8eb1b3554d5494d0eaa92494d14add2c91b1bd474d4d37916667a7e792c2537326e88db76f2aaae4b2aa246ca8d36f236a752c6c369) (br 157 (k 7 14 0x63dbcbb34cdf1ab7b2beb0ad25ab1a636de2c33d2358d334ddbda1b1b2d2588dd9eb1a46cdf4bca530d75534d58ad7412ab735e374b17b57555529866a95351292b495d435558dad646ec2375496f9ab3f0cb37d1b52ad6152a4a94912e56f33) (k 7 15 0x65b466eda465a1ea929a6ed244b9522933d4b53f15f8dc554b5c52f5b92d09455064491e562454b35353f6aae4c88a55c8979ab3d234afd3692265692baa6ae549bbb5c8791b2bc8d9ab3f2975716e9aaa2c726b0fa7a66c3097d24cb2e69e4bd86cd))))
(br 135
(br 106 (k 4 8 0x8ea9ea3ab3435448d186a9) (k 7 15 0xcf45d1547433dae61a9e8ecb44b533b4aee50eb64762a6792b4cd15476ea14b2b56d2d4555f51d0b2568ab3ed6cb14396a6f5710b33cc3a4aae1521c8a726a94cf6593d5e4b133e5b1b11530ec613ccd455ae595554dd51a2cbc66a8a8e9595254a548b34c91d4f94f5151d5899edf))
(br 139 (br 149 (k 5 11 0xb199a549a65dd352f354334c365c6c4f4b18d99e6aa9b2d25b33) (br 134 (k 4 7 0xa9566373b28b2f2f2c4ad3332b2549ab2d) (br 155 (k 6 13 0x4ed33514c3474d713b8dadeb1aa214b3b5968a99a0779061a9532a3a6a69276a912f819454cd96b9155baa864fec359) (k 7 15 0xb4a9a6ea2b1b28eaca3a5c987332672f4d42dab0aaaacc6d514ccb09ab2d1336f8df37a5a4fa6e76207695bdc9625594b52f4d69e56496a5e9ad3d86454b09ab2d5444ccbd356b8d2b32c0c6cacccc4cd463b3d)))) (br 133 (k 6 14 0x29eb7b5cc757d3551d3f0a7cecc319a5ab5cc733e3737434a493b2e4d79e86bcf54f4de2a9fcbc6f98e67a8e9f89dc6d75574cb2bd3f9bc74ac959a4a3a2a56986a9b2d12f9fa5b2b) (br 138 (k 5 14 0x1be67a7e1aeb727c65b0c40d6e6fd7c57d6e6fd0ccf2a66f1b2769fcb5354cca7a872f) (k 7 15 0x4ad3319b2f19a27632d8614248cecc3b78cb5244d2869eb79ba7e4ed4f51461ac49e962b93365e16eabdbc8f256a4a773f0e74f1374fe769f0ee96b0c4fa7f4727b2f6b857e6ea1cec50cd59da445ba7e4f92da3a5ed7335be2a44bd9696b0c97a5a50e929ab5d9f1b29228f1b5467a37e769f899134692e55d2f2a1d24a4ab26399ea1286cb9b8acb7cc74fd5b4f5379994929ed731c526373f4de571d))))))
(br 172
(br 168 (k 7 14 0x5350f9ec8d0b40c55d3b30cd79ea9f171aa48e9b1d0dd4f68a87a0699a1622f3343d0b48e3b4313f91a1681a2e9d856b7db13555796c3421b1735d474fe9a4b533ab9332d4a72a453589174ad5aa7c89152af09f5694ec7264bb12d5494a6394e5ab25bf13) (br 137 (k 5 7 0x51cdf3551b09a8e91a56a8467aae9f91b878d56f9ac6a9bed7) (k 7 15 0x96a8a32d454cc6b9be6aa66ccd367a515339b945a1c8c6a90b4dd5d6fa8696a96a2c7495a769ba5a99c0c6b8b35365aa29239a86ba173f5bcdf1aeb7b3c5198e67d1d571aa55d3f85953372af359e8d716e54a6acf959351459ba8eabde6871b25656aeab086194f4cd5b91a8f1b9e923ab86bcf5be5851d4d6870f)))
(br 176
(br 164
(br 143 (br 102 (k 4 8 0x26446d4d4fd264f90eb115ac3) (br 142 (k 5 9 0x13d15196a1ecf15f9da5681a1f7725a97a778525a19f4334e569ec5434e2b4d) (k 7 15 0x1350a12d4892654ad715db19546b8aba96059526a4d52d6bae4295a9d0b6a589a6a889fa36a5155812e67a8a830e2aa52e5959ac4c2c51554452b53a1969155366b4f27ac2a7f3b362c38b4a7eadce91a4d5935c53f96abb45))) (br 137 (k 6 12 0x10b4d4ad3348d11a4561651c8d42cd34d4d78b26a46a162a32d5151b51d3f2368acd53b358b2a2b9d0a5325be6a9348f6728e54557265454fe5e21f3534e364bc9f24d3542dbe42daad7) (br 135 (k 5 7 0x11b4552d4d45165e65cacb39424bcdf6bcdcb195ba28a8a2b2d4be3b43) (br 133 (k 5 9 0x46d635454b4fd4f1aea7c545b5af2d0c728caf52e6ea7a8f1d) (br 138 (k 4 5 0x16ed73351d13e35d864759f1b) (k 6 15 0xa1cbccf35d4753cb3b0623a6191e508fe16ab76bdb5a55ec9db4c9dcd67a23b5f51d3ba1c6ca38c333ca3af69a9a6d750e372b))))))
(k 7 12 0x11525f13434a2a871f4ec8acdc47e8a9e93d8a91356d4f47ca5cf481a973b8e9174553d9ae248ba1e89a2a9e88fd1676133151126f9aea2c3e6a43c81cee3a204c3354b196de447e5e5156d9e88fa07459d856df54d375554f66a204d52c65b6928a61a7e4fe5e81a1630d4f8792f14d96c7c8fcec87cf63a2d267ab6a69472d4d51d1a685cbe26c9))
(br 180
(br 164 (br 137 (k 7 11 0x12f4fc6fd5c97abe5366a5343596aa28ad9c858b168515b3e74afa8e87de453596baaae42c85d35575d5be30e6798f2d4cd039789ecd4d35ee371f11a264ad97896a8a9aac485abcb52edbe28e67cd57b13ed38d90b51daad7) (br 143 (br 162 (k 6 11 0x17b545352be56aa29acbc4cb3a0cd22ce246ac5512462556d0c4bcdd5753dd8b8ace8b14f55b1b135294b76eafa4d59b75) (k 6 15 0x4b9a74757c58a2b4d54e5a9aa7e5367a2bf1b535432ca9fab456b2d87630c3b1b3457cd358912bdaa22bf4d2a3579e8afd34df5d55746e2b4f21646d4357e2a11a6ec6e6aa5aa25453599a7f3b)) (k 7 15 0x4f58113f2caa8cbd0fa28d74d52f29e9da676b2774d9ec8c5ae46b1887aa2bcd1563a1cb5030a196ece9aab1b5e5a9dc2c26aa6b076d6b95fa2a7628eb8887a7f6d918d397b5cb6b0d3558c16e859a74f4d5ae638c730cd797cec4eedabdd167b1b11b4edae42d034cd2da78b1a674387c5496a76a589ecbd4fa28d758d458da068588db5e2a2c74328b2f46e1f2b))) (br 134 (k 4 7 0x145133a69bf1328b2322ea294d91cf4d89ab2d) (br 158 (k 6 10 0x12f21eaf52d3c2075550e2e9189ac554b8fcec8784cb7cad8f8ab9578fb82cb3e923536da29557536f31315a4c92db6b5c47d2d40d3b97917a192d40d13b59ab45) (k 7 13 0xb9c8d6540d174ed331436e95abcafb1f2c6a7a7697a6681a1630c32f62cd35d792b5458fcb440e5e9991f9688fa8e96acf45bca1651646b6d3453e5eb6af22feb5992df0d7b6af28532c34996ad2f34d96c4c9197d3754d8f8c2cbcbe9baa6c7e762da693251f9693b52e271511f4b465dce261aea2c7d7559c6ed36f2adaab35))))
(br 184
(br 164 (br 137 (k 7 12 0x534df3551b1be51ca6d9d9e294b11e4c963a1ea12366a93542d438b142a69ab792aea3a1e4769e3b957534df3551bb3885cbc8dcfd47c5947bc9ac4fd33a6aeaab8cf9792f33e3623ab132cc72ec63a94c96f90b6ac7c28e5e4d4d38d89aa16b12bcbb6f9aad7) (br 143 (k 6 15 0x916a5811532498616a965a4b51aa69ba9e8a6af32d3753d5cd8c6052f5467a43e6b4f15a6aa7e146ad4fefa46e7a2b5bb4519d6f99da1a5e50ca2cbf12455aa40d814569b1d) (k 7 14 0x35dbf4528a85cbd354cd2d1233552d9fa671523a96a8e99c0c6c63aa29234ce9e97a8f1b25e6588ee05458dc3c5153d8da6655d6f5455352e5e968d758d778a8d5302b7a5a97d363a2cc96a46bbb5d1d85a062157587cdca292f43d378e8a8c75354be161476bcb4a8b12a6c75770a8af2b289bb13889ba5e6bd45655e55b45918326c2db65abab5ccd392d8c7491abe99d163743))) (k 6 13 0x189215961ae8e99b4d17485625be475ab7927aa78bcc7d3d27b2f4b50327e52c5d0fa296d6a5852aea694779898df50d9aa929a5b46ad158621e6794ecb25a2e8fadf5d626c9))
(br 188
(br 164
(br 161 (k 7 11 0x2ef2354c5fd6f57e3691cdc30aadb5e364b647471aea2a3a8191b4ad354cd23a3b3c335458da66ab935859514554757ca2a2b5791b7c574dd336c648d534d68a28cb517b96c0cb1aa7455463a2f66b94715165bba47459dc7c5b5ae6686bc8d5ba288aa65234b63b0f) (br 111 (k 7 14 0x28a8aa168191f5155f8dcec8da1e4d52d5163ed726a99a5a81a168aabc51d235150f46d4d9ea5b1d334514cd57ccf8da669686a99f1b8a91b8e9455751555d514ce4647e0687cdc9191b47d239ba6a162679ab6b46c85aaf4d96a6713) (br 135 (k 5 10 0x324cf11d67abec29baada471b2377515f96a8e9ea6f57) (br 107 (k 6 11 0x12312396a3a47d13a2a2ac493b47523bfb557523a33d5ba3a46455239d95b9ac6c3137555e2aae91d9691d4552dcc8696844d636aea67034d) (k 7 15 0x28f57534a6a2b1b11f516d65bca2c7e3626d6d2e4c34ce9a23ec3af85c90e4d9868ea8b1fa7945ab933a3adc12d30ed6bab2c81a674d23aa2b563eaf23681a9c4b69a85a262bebf8ec674b4afa171f2768e99a89d1e3623aa29454b54b1f25b4765b1c1a62a46d1f61a8a28f6b5351b8993747e3acf)))))
(br 100
(k 6 12 0x29b1f216a1a3f3b22a539338ba1663a1ec305ae9a6ec7e661ba99c7e765365a4b69ead94343cd52674d9ec7437c8528c5dd8932c4aea4cd2dab896b02b6a8a8eb7e9b13)
(br 68 (k 6 9 0x1334dd154b44ed37a288fcee3a8a8c2d348596b7ca2a769ba2a5366a96b2c47d4596a2a868d730d1f1f45d4363ad5) (br 52 (k 6 11 0x5791567a1ecb21a85a1e8ba4696b7cad14557986d51aea18af294ab658b321687a4659aac919669f2ec66ac5be2bcc335daa99) (br 76 (br 154 (k 3 5 0x55b7cb75d489a7b4d) (br 155 (k 5 7 0x14b1743d132f6abc8c8ba47152ae9196d35e9b3d) (br 153 (k 4 8 0x19aa2c7d4729ac9b0aadc5d2343d13) (br 145 (k 3 6 0x29e86a7b4552d0f) (k 5 15 0x50d0b2b71744d4b1438bab6a798e16e66a9edf30cd55355752d438fa1689c550f))))) (k 5 9 0xcd44c40d134554aca99b890dd2148d3352d6f90d42d1740d2d5b9aab1))))))
(br 164
(br 161
(br 168 (k 6 10 0x2fa669bb234cd03123595babec7caeac62ba6ec7d0b40e77151156ba8ab1cb4648d221e65c8c81cbd3b4c92359d0b40d0f14581a1f2f4ef126555d1944d5b5ab1d) (br 200 (k 6 14 0x9ba5a66c5429bb16657d18562625b926cdd8a95d43d15666cb1d4d43362a247158eddc4c8d20da66a5aaea3a4966446aa5622c55d2449a0e2b15d4ad308ea13491b74d52b6cb45) (br 138 (k 6 12 0x43cce99a6254d5dd6b1125ccd583596dad71be91ace5ecbba8e3e46d239b8df87c74afaee85d8cb795e53891a07376f97b28daeb3848b0fb167ebf3b) (br 178 (k 5 10 0x27f234ec91cdc4de472f4cd031b191a7f2b1930f19dcc887e26ba049d2cfcceb1345d8a9b1d) (k 7 15 0x1326ad152d1331d0d756e3691a1e1ba6795357d555f6ee9fc7d1b2ba577625ed778fb2f2356e8a29b850cd60e476d5165a10351a1f8510b46d4627f4d5adb57d8eac48da4616a87a8bb16263a11b43eeaa2ec66a75)))))
(br 143
(br 106 (k 6 12 0x16ead1746d5455d2be858abe854d454cde2551c085c975233d18653d72605ae5357d89cb45967a2a2adbe8da4693f96abb452161fca315e5c986912d6d6a6a5f1d) (br 141 (k 6 9 0x16f574c2a9b3b44d63186899ae9dcd46055d67889c28b12269b2d0c94f96e6793561c549792d376be9da7f45) (br 111 (k 7 13 0x1529ac8c528df0b1ae4d96f6152d2a54a7b13526ca958a1c8d27a4767e96a6a48e8a8aa4c5991229a97c753315d91d153558a2a990a5c491d588a528848cf48eac5154c89ea2a99144322649147452474bdaaebad152d1c896c74f22949154adc44e7a96a6a4d68a6254d8eb3c96a9a25b9d265894bd4d8e9154ce76545356268ac9) (k 7 14 0x16353c91a6b4527e8aa669aa5a34ac0ad73f22b7522b5d55c58a2b2d1473313f4b63b035bd344f5158999aa2a9e12ec322a99a06b7324cfb58c743d3328a89d5f122673b28a66a1691a8f57bf915516ea26e9ac55334b69acb2762a699b7499ddcaba672333e8a1a62b6bf45a596b55d5d2ae67d9d6f5365a42ccf2de072f))))
(br 137
(br 107 (k 6 13 0x12d4d45465a9e9464ca8a34e7f2f10f9a9a71b0a6ac4c72d4bb20caf919264561629a8dac53edf216d5) (k 7 12 0xa6a2adf25eaba9a454cacb1bed546c48e5e51d9e55d1b8793f4bd576f9575349919edf3551bb39ac9799e46e1e6f8a695a6aa36b11d487c5565189575623aa2abaaca35b3e7487aaea392e4d48d42d8e3551d3345894a8d2388d538ee312baaaea6b2c9994d96b7cd525ea3a1f1bb3897a1f3527e8ac2f16a1))
(br 155 (k 7 15 0xa3a2b1b40d0b23a9da672329a37c474fea2adc61b3e3646d5152e5e9591b4be162be064bd1b87acc2ce4dc6e7643d1b669673563aa10b737e7eabaa297957a289da8e8aa6c4d9fc3c8429e562284422852d1c9724cadcbaa9b358d8b7aeaaec6c8dd5caf52d5123b2d858a8cbcdf87885aeeb29ab1543e06d7362b7a6695aea81a1e236d74ed638aa6b55) (br 149 (k 6 13 0x65d3d97996abd14abcb46ba9eb1a8b1b27e96861b3cd78dc74ab9aa658d78dc542dd8b35e3a8ac0caba8e6b8d76a99697c2c30ccd479424f4b7a7b4597a370f) (br 135 (k 4 6 0x8ea8b2f25ecb55c91a5ea3a6b1b) (br 129 (k 4 7 0x28e67c752f4b496c5533) (br 133 (k 5 8 0x1ae67a8f1b55c236c72cedf8ecfc9da7f2f0aba2b6d605af2d) (br 151 (k 5 9 0x316ced151b14f8dae4c30d38da6ad729b3b2371d) (br 153 (k 2 2 0x37d57) (k 6 15 0x3173fa2b3a8e94b1455bcfdaedf32c6ba9ec0d342baadacebd9a6d7919236f9232a56f67c6d5709196e389a71d8daaf471be51e372d4d48da6a8eaa237ebe4d68f3b)))))))))))
(br 100
(br 137 (k 5 8 0x22e97a1e6794ecb23e50a8c4b585b38fa25aa931cbb2d63e4b542df) (k 7 15 0x45d5547d3d22ea18a2cf5a9614dd8fcec9db134f26a96a2a979631cc96aed338ba16539375358e5ad434be1ec31032c4c397a1e85a46454d5276995d49da474db693b6e899c5d4f4bd3f42c65c3e7a2542d74d26497b552b9129abf933cd27bc116a52986cb3626aa9a97a7a2dca52cf12e09c4a6b74c4b626aed46eea63f1d))
(br 84
(k 7 15 0x12322f2f47d32a69ab451326f95b132268aa3e86a5a56b348793b3362a8f94d516264ed238694d2965a9aea44694a429aa455324556b535354b51343753a125a4294d44d43437526aac4b5aea4b5134f65e3534543434cf52d2c686515abc913d47d0d9d90d4f6264359bb90dda2a26a6a2a22e879bb45a1b0a22a87a94c344c61a26529bb459e85167b1f43d1728aa6c8e1b89)
(br 76
(br 212
(k 6 12 0x43d1f29a6ecdd132276d12f40d0f48d3b47d13ccc5450f328990f606db1d14d99a769fc348faab35)
(br 220
(k 5 12 0x2269dac6b6cf491a7697897ab689a1b91c4b6a32cd55352f9eadb1d23a44edaaac5535)
(br 228 (k 6 12 0x12f43d233753744c89db4a190b43d1744d81c4cf49d94a66a264ed8533513c4c54c48978dd6f9ab899eadb1d11fa19aabac3535) (br 196 (br 134 (k 4 6 0x27699d154d07b18c74cd) (br 194 (k 1 1 0x13d) (br 170 (k 4 7 0x40d0f45c81a1687a2f3d4d4a199b15) (br 218 (k 5 10 0x1351564f97658986604855b91f59d964d533ab9ab3d) (br 158 (k 5 15 0x48cc345457e2aa7aae97a16819af3b44d991865bc74c5b338135456e8644ed6ab903979bb45) (k 5 9 0x4753348d7359d5b23a97a674f267130dd8fab735)))))) (k 6 13 0x13b48d2f11791a5e99a0687d0c669bb1f55489a3e91cf49da3f0d2468f90348d1f66a27151655fe5e8993b8690f436da4be7a4f7031d)))))
(k 5 10 0x354249ab1d246b3ab74d555154d48aa6b136150d)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, false), (144, false), (108, false), (132, false), (104, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4.main
