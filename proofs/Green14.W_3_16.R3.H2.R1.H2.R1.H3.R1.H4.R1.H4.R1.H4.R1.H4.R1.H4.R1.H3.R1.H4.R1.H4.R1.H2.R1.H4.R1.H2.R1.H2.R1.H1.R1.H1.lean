import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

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
    ClosedState 115 238 (0x10040060000000000000000000000000000, 0x80043ff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x9000080060000000000000000000000000000, 0x7ff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x4000080060100000000000000000000000000, 0x100017ff80010000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 145
(br 135
(br 149 (k 6 11 0x15e5597a638af55db63e8db43cc41beb12ac7d356626e932a517aa6a522ad4d0dda6b132998929bb8a9266dac314f30d4398855d54c515731a08dd4c5535465309) (br 128 (br 147 (k 5 10 0x5b5531635d17b59ccbacd554f2daae8a5284b13c912549b33129f2d1a554d47aeafa96acb29) (k 7 15 0x4ba64af62d4d14d99a862c4db54e5a29767a0d3ca0a5a97abb5556c354b166571a7839b0e4b98e439368bae86f5768232cb136cd5998fa157a6a86a788f33cafd394f52f2e6761d7711e2a57e578af4716255a5ca7a5e9998717c934ce9aa5a8e872526cb1d8731)) (br 167 (k 6 11 0xa9dfcdd132a6b0ca5354bd2e24eb0e30f6725299e8ca6d746ddc50636d4b5c4be2ee63b6d9636d5d294b16eab731) (br 170 (k 6 11 0x29a68a82aec9d69545450469a263a549957d4d589ab092ceae9672b35ba5a9a5b55b6268a5054b537061345f614cb3768f31) (br 173 (k 6 15 0x212c515e84b44dd25a25ecf6b4bd36edaba8dfa69415374653541cc86fd371ea28b3b1eb7d05295ad4d4bd275dd87ae91d534bd36ee331) (k 7 12 0x54545424133793663aa2a12c525aa08c1a17914a91d4b6f2516da52d96d115955d8693a5add152b48c1246b28494b5154d504848d530769665536d389455054d0bd354db548794b5224bcd568db4be16bb3abb572daaea3b4b16765e973318a50adb4d212b4a9aa5aba94a67454182b5865e9e4b395ebb9679398ebf296a2a82db6594d4a45652f48b3caeac484b6dbb31))))))
(br 111
(br 140 (k 7 13 0x5f98e48adc9f2ac4aa5e5fabd1d1555064ea58991ceb224ebf52e8a9d897a6e918e88d2fd5ebd0c749d2f4dc5517c732bd7b130a157a3ad5097abcb72cd8a27cb32ad7a274c5635654a4a5a7299cbc4a98b47548c52f462cbc97d1d32c3) (br 134 (k 5 9 0x33cbf25a998cfa6a532716e4499f4516e67cc5130832354d2accf54a52254c529532c3) (br 152 (br 151 (k 6 11 0x62d412a74b4dca9aeaaed6c5a5122c673b526e4ad37adeac54a73a1282a5a6eade5c5c55da5aa69be342f8e26ea6f47) (k 7 13 0x30c2851d1cd7a619e4548a12a57a67986872b6378f255942688c52f8974b5411bc479e4a1388af47450a949154d599b8794e58f5752b4a5bab11526e98a07b549c4655e9aa2f5121554b512b5d6c44cdc5910e3a97a949c494b75620a54247619ad75b15663aa73732d42bf2ee32eb14b8b11625098ebd356ae52c5c4cfadce545939575e55954e6f13)) (br 137 (k 7 15 0x17eb135449d866785147ac8aaa96ac454aee4e93e57b0d2e2c4bb2f5a60aa4bae6b112725d5248b0d7ec518e699765fa8a57945349392a5792457a6aa84a5093b1497a6ebf29a9db0d624dcc767b740d296a8aa112d4b942c5589aad1) (br 149 (k 6 15 0xb7264d52f42be3aa52b1629ba688a937532559ab09294629bac30c5b697530eaa6896d346433b2a2a0b0a9694b4bda31d) (k 5 10 0x91264a90911bd622dd7e5eb14578c52aca984a84a516e4eca558b745153b49d1d58a5ed1))))))
(br 103
(br 155
(br 144 (k 6 10 0x2cd431398e8a2b2b222737964682c504ad054f93a2684d54164c550d554b8f255966d111346d62a0a5edd) (br 189 (k 6 13 0x1275950b47456a023452e14d06559bab109718e832acdd58e0c40563752ea504d14ce4e346765d63a952728da4e49ef2c3a3a99b6c4592e93afc8498ea8a4f13) (br 199 (k 5 9 0x32cb3a54abad6bfa868dac4a7a6654533b3b6ca7afd13) (br 204 (k 6 13 0x162c51f49537519404375624aa2697b445047322d9350e4e49d9331d09b7ad24253bab9a64754799aa367) (br 209 (k 5 10 0x151acad294d3d7911d62a626ec24aba4e8db4498a8aa8acb3313bab8733875764e4ea8a6767) (br 214 (k 6 10 0x1523ed3c58ccc55d295458a989bb0912ac1a5e89b445e55b93aae69aa242d3b32e12b595955d475466767) (br 219 (k 5 9 0x89dac93a365f9bb4f0b162a626ec24abade93a36d11655ad31acb233313bab87393a6767) (k 7 15 0x13349c0afc8d5d435897e978d389a7c89a5e34c834ed62c71275bd1ba7a66db2deba9094eeae2aebab866596cab9968b04eedebae6db35cd6e733379393aa2326c6d655f55d4754667670dbb79a68d8db998b39395149cacabea3aa333b3f2c938af34d1b4cd3e49d66294bd2c58e4cdb661d1d27757039dbd935d682c395556e1256ef327544abaa2a3ccecfc1))))))))
(br 167
(br 95 (k 4 7 0xc32951d1966ecc493c048dad66dc3513) (br 110 (k 5 10 0x711e481224d125ea0a770116252a765bc7357879cca53431a23ca533142513) (br 89 (k 0 0 0x0) (br 60 (k 5 9 0x1b684936c713e731fc63a2d3308356ccb989414b60289a1a97) (br 55 (k 5 12 0x52d2716265982618c38d8c36393a5b96d2454a57a5d33) (k 7 14 0x98d5cbd2629d93b4c52f5512eac83491297b4a522af6752d0d54cb480a622b24ca5c612a61b4127631e629993386a26252951c4cb276a0c0436d27579870d2aa59e833144d2e3d0a1a5b6d0c7b3a434113e914ba66470c1ac8924c8bd44a5254a12510895e5294cd2f41996ad94b1746b4bcdb8089736cc764cc349d1b4ce1a52e265b08b5793e5e96e1a26aabcc31368da96c131cb72b52e65))))))
(br 151
(k 6 13 0x1395064f192bca52cec2c050d15da0a8ea18c33455da5cc498a874515d3463298c74639a7130a5c763333)
(br 171 (k 6 14 0x86a3299cec99cc5454242ad294cd3b52eceb9836f46b9a0ca3db458b766228eb13552d0bf61aca6ac66b651ca0c66aa51d3b504bf8085592e99314af36cbfa190b242d1265794ce1b27) (br 175 (k 5 8 0x1315942fe3298c750944c44d31ae8872bd136891d594d54c50d99a1327) (br 179 (k 7 14 0x4c5095052f4b13142501a5a2c26c4b2accbb7abc84b4c32e6286ccc99a72a098e52c6e9626acc5014356e565394ed4d56d5514d0143776282a5a9b3129713435965554d44d0dc9852d2a36eb680996971665288b58b74474af33aac6dafe8727) (br 183 (k 5 9 0x14331cadcec6da1b331454ee1a2bab8d654b8c94b4ee26297a714cb732e624868747) (br 191 (k 4 7 0x1194050d44caf1714ee3289d2d33) (br 195 (k 6 10 0x98d2d39535412b686ccd734ec5592e578a51fcaf59b1e505b74310d4c543acaea5c531a5a4231e2747) (br 199 (k 5 10 0x17198af2c99974b2131b24248513a3a7617b55a5ae7274cd6b) (k 7 15 0x17e6d9014a565cfdeca0ebc68a839362c96868b5f7b36e86a2d6c566877331669d5b40543c1b2618faf2825bbda434b0d3d2d45536b6b9a1b334ec639a6c988cdb5134c521a5847a868b25caf34d1b1deb6554e7c053121a98e2c9097f43bd8c75eee74709d91b1fe86b313cdb9398e6997ba5ad797)))))))))))
(br 99
(br 151 (k 7 11 0xbb53c53e26870bda7a9485abc5295e859b68b2622f62622d5e2be176b0a5939b657d044f95e859a75158389b442b4a5304d9b88b1dc8dd2347e46483ca89ca5689a9edd20c8c9ba8d4c84cc04a52b57ac3) (br 155 (k 7 15 0xc14045793eaf8f367132b39673caa7590e69da3a4d93e57c84af97ea7845d3d5f27c43a9a94afc4a91a5f12b4eede2fd5fbda4e73848d14c63a4ac6755e2642caba868b578a095b312550152ac45bd5f2fed6c38a52bcbfa095749d1ba7af489845abc9ba089b55ccb46e9edb) (br 167 (k 6 11 0x5ddbc2b14c8f17695a6280adc4acc329e4ccb2031b1865e894af283374cb988b12dac38692d5060289c9d6b) (k 7 15 0x14318652a1630d7a4656750ede8f16750d3bb79fc5b99626ccba1a76af0eeb38a512a90adc80a263c91ab1132a0986bd478a592a90adcbb294b12f4be17ac3226b1202b74f84ad3b509a6b130cbd57d1c6d8af45ad629a94d1e12bf11993a7698a3a2655ec394750e1210f27425a2b5d7c61943c78bd30ede4adaf17d5eaf97e14a5e89b42ede8f1ba41abc579a284d7ca094a84afe4f57))))
(br 147
(br 95
(br 97 (k 7 15 0x2acbd17b1923298ca4464ad53d0d4c50ea69194c566a92320cf31549c4156a92f4d58c95a296626e9e46e98598a27091194c52d5ea5212e871c4b354c042546da750e37495a688d35652559134c5015eb641ac7b4390d9487b10c4f2bd564057ab1) (br 132 (k 4 9 0x94b1456ccb989ba89b6ca526e6eadcd5) (br 160 (br 144 (k 1 1 0x139) (br 174 (k 4 6 0x465550872cdb3314054d) (k 6 15 0x202439669baacbaaf54d52c6d95665a9767266baaaea5f0452ecfb726280a9ea1a6e8eeb480e8ca698bb3e64aa8dd98a022694d54e6f7b))) (br 153 (br 82 (k 2 2 0x32cbd) (k 6 15 0xab2c4bd1146f12f6d9ba65a2cd508b6d96e6a9a43796e4f1565e9aa7f2ec1ed2f6d97a5b9ba6a9cc6a9f4439565897aaf0db2f4d58ca9f1d)) (k 6 10 0x10e8d8fedb52cbb1296d9265e9aa534dd32cd5ae8d52af2a2c51d574932f4abbca2c53d0e3d94f4756e4994a559aa7d)))))
(br 75
(br 87 (k 7 14 0x4ad0555285a26098ab1294cb29e4c84ad9cb15ed21138c9d9c9e344c6b717560d675f52a90b542648b42576255136090965b6c8ca028988340762227013150d22719be8a2c34d150d314051d22926c3) (k 6 15 0x1014c4bd890d05b7371194354d4c59fb3a6e2f8c659aa67f23298a3c6d93221da284d7c56ccb98898b6cb3252afaeac9d4e6e59e034f))
(br 71 (k 6 12 0x20ecebd8c6599cc4a966909fcbb1864994a5b97a1864cac4854249b5598d2ae3230ccb469092654230c9926c6318a61936ab2948caddbaaf) (br 67 (k 7 15 0x54cbb13c4191bd1ace730c5254cb67dafb3b6e31966a99fc2a737405315d89e399093fd7c6e9422a6dd20e622cd539b95359e034f16717cce3f8e65dcbc5896e434b361861add8a5e996234db264c3294bd5686b22cbb42e5e2f4b729433a6e8ea3436c8b4c94add22926af) (br 63 (k 6 11 0x12fb3b1e45929264aba9966c319661b6c50b54bd2fea795360c56d9cb34a8952ccd6504c39792d514a11433134a22967196d8b343642b7) (br 59 (k 6 12 0x2eca09a261cbc3f1bc4c6125890a4d89526644c351a2544daae322cc891b617e865ba5e89aacde202b1485134bd0626431562ab294cb16e849324e996db25ec36e858b44d531542af) (br 87 (br 110 (k 5 9 0x344c131458adc5b966990d1304c558aaca5053589325996e65b6c4bcad34499c28662cccec3) (k 7 15 0x4f17cdb09c6319cdf85b37a669b24c9ba023e92a8b06a9869517ccb86865c36269b9135691332d2f2c6622c6028d0bd6da5e8992f55c64589766294a6586f09e674bd86364675e8271b2635ba0c5b996529a2345624e4a96a98aa1)) (k 6 13 0x98a32671336d89f3717cbb083406cea99b65992620c59cdd013986f36d774f26e1ce32869762cd0d4069f7f0b1212db399775f0c548976529872f))))))))
(br 95 (br 155 (k 6 15 0x13314d99a9eb494f8da733106accc6f1f54f98a942be662be82a794b450fa5bd6926739989458cc746995ea7c4c0b74391bafa52c536562468b14f94a559966e9ab09) (k 6 11 0x34d23314ccb7a66a7abcb7aae3f95e998af1f96f1fcc9abd335e956c30d32eca5a2d6b30e32a7a5698c7422eae5d9a713)) (br 151 (br 79 (k 5 9 0x5db0c858c52f556459b644d5753d762ed0b69a66af) (br 87 (br 153 (k 2 2 0x23b19) (k 7 15 0x2ac42d565087741a2c6a97a61a725b0dda7ab2a2a2661aec6d986559435fd375d8c35ace76f26ea993157551504c35dd45564509baaed3eafab28e5ba6e344c329fab137558c346a2eaf9f25685ad66d95d5046da16c32629bd154fab8a7d5d779312b42cdbc99434dd764c5452174fabe1ca08b142da2d3)) (k 5 8 0x5da9f31345330d38ca9e9ba6268c74375198d8fe153715d8809bb1b2ed32c3))) (k 7 13 0x50490a36d146495856a54b1578b3abcfe4a53e236b12cf59afc242bd0e27caf589336dcc44c612485a33b062abcb327d62ac96f4cdb74512ac190e588aae6d5b27d1b4ed1d908ababc9b475b659931a98849526ce0cbd4eca547484d5e574f))))))))
(br 135
(br 149
(br 97 (br 166 (k 5 7 0x2a4c52945fd2494a9232983310b16ca524ca92dd2cea4966a1af25266301) (k 7 15 0x604a952c9712b273fc53eda8490953cff4b919528ff60da45884250e4c97b414a535213495981ed0e4cd05294d5494b9355254b77286978b3294c1a4e144250e525354c933524ff42652dd29ea4a969aa5e52d4f2aa506baa5a9e87c18c1a6680a1ca22a54940454ab4c54657a297835ac80cbccb559575ac97aead29bac8d265331)) (br 127 (k 7 13 0x26484898ccd4112e9bd3d82db1626eb64df14a26582d70ea60b5421c751bb2958902498b34c9414cc9955b1436cd5164df196624c48115491295422c4a336d5a2ad8abd26aaa95e59859d0531525562c5494c9aad1) (br 151 (k 5 12 0x6155bb6af4db354529aa68ddc0c5a0a86a4b5caf5e8a0af54a69c8955943589b731) (k 7 14 0x2bd274249915e4264eb129e84927295095897b531335f98e12e19e4e6f1827d1825ea655e55c3ea5c99afcc712737aae55cfaaf9886454fa09846397a57956599bc245825e98a99182629f5ae2c4ab10e94956bf1562a4932ac7b5f95e59b5cd532cc784b6c5897a6a9b63e860ac4a31323eb6d5e528db356122f45eac262b6daf0b))))
(br 140
(br 97 (br 152 (k 6 14 0x60eae63aeecbacf4b2aeacae6aac9d2f0ddaeca421ca7a5ccc0aeb3db4c54769621cbf52e67472ceae9a260d14aca8e5fa5f43) (br 150 (k 4 6 0x14736d2f46ca9aa33325f43) (k 7 15 0x304dda5d1d631564c8a2aa37766d5329d662a454afd9e2a58249dbb331ae28f5954d832fd4b93d0c28f27608abacca525eee59d7f35ca5c9c939af4367a3633e3b4111d6156652d6336d1b5aeeeb48b33d8acb5ad1a3aaed2d1b678a949d4b608aea934b1ecdb46dbb2f2a626693d256397a36abaa24bd63a59275e68e2ff6714a62d250114a993068b29))) (br 109 (k 7 14 0x46d4b15169d974de3a2bcdd33e4e33dae515375666333067ccdae8e8bd2a4a193e1ca8a62a5aab792968d93333d1b6b8c132c7b33cb39389f2ab7b40e6297d04939ae4d95e659454c5415e8c76c9bb5d067cdd2f18262ccdae25d5d31e4e99) (br 106 (k 6 14 0x19f1d1426ca62bf16b34450d05695452d8ea8a98b04cb2d6bd8b633eb655996af0c11ecd39992f4c6823057153a9467a5e55a36d7) (k 7 15 0x10e5197e21cbf28cf74706f9eeb6b5a9635e372f065cc522404a15293657a7c59a82a1a6e9681bd7a5498a91304d198851cc53628d754bd5e1aca52bca5a1c348f695133bb866348f6bf2b6576972f938bf1be4caf457b1431682c115e59b463a21ca314a99afc8da8641cbdaecf1225295e4d8bf6b94b1ae4f9bc4493e8b1366ba9c6bb7d7aab))))
(br 128
(br 147
(k 7 15 0x156608af639a2b11ae6597e58af497a16448d23c991949b2d5097cc42dddcdd304529664c9ac4be626ea2e96564b159cbf3d95366ca5b37774d9854c5562964a90e97d255553e161babf65b0ca0a86c18d530444a54a1ab64f14a5d26ea19acbdac94742d0356cacd0d622929bc2c9b1bf5b4390b56e5e59c5296254b7cd12b2a1d7498a6b79292b0a865ed069628253acf4b56d7ecf)
(br 107
(k 6 11 0x5797e6397b4f29f3150c305b661ccc6d859b6e6e94a671b1866797e5186199ea9284bd6dcb4b78a1364e616461ddc98cd5522fcc74ccd1429bf2f)
(br 97
(br 151 (k 5 9 0x1452b2a2d0c308e6c29be344c12968b492c6b9854a93a337d414d69652e8731) (br 150 (k 4 8 0x17e9994d2f6a6a3b074f4c543) (br 154 (k 5 10 0xa6d3d610d95244394ea097aa9a5854d2e8ea1cc533) (br 148 (k 5 12 0x304a937232afb45167a2a8ea4989144b2358fac5af34f2365dd4fa5a66a3cc4a3a9361) (br 169 (k 0 0 0x0) (k 6 15 0x29c12f8f31d9710f772d66daee5e6e2a6d9ccbb46c7aceaaa9aa2d1e961525ad82a2d2eae28b4ba79875dd6b65ca5d9d632ef4f8d858d1ca3a9e8729c53d0edb99945535472c68731))))))
(br 152 (br 77 (k 4 7 0xcf19ea30a76797a60ac4ab11632cc7a7a66db) (br 87 (k 4 6 0x22d5d53ca79f421d376dccca7) (br 67 (k 4 6 0x2acad2cc45af4c117a6a8df67956a5) (k 6 15 0xcf57d2f2acc71a4db0c649956d3b66c1abe37e5e6d97c49b06b58b1af853ac5565ad4137e5e349b7632666fddc6dd3ca3941574df678a737e5e4dc976d9cc979b67d)))) (k 5 8 0x4a50b2529786fa82cf18e67982b13554a46d3745)))))
(br 152
(br 88
(br 110 (k 6 13 0x12d5554f13353d43bda9a2b6b1d36ce236aaaed64b48a7da59914760ed389bab1a96abaaa9756b4a5b5aa1ded8d59d5d556b2791fe9794d21d86d92f69aabb29) (br 173 (k 6 12 0x9b674aea5aad284c5174aaab2a694d556ba8910eb5926a39b703366c18dfa3abe4995f558a3abf554cd414755d7f9376ddeca39b629adf346f7bd1fe6dabb4f) (br 83 (k 6 13 0x5e4d92ad590e5090f3292d256841934adc8b4aaa9859691a8909b46c8b27b0e235125910eaf84fab59e2d3b5675a55048d3a956d1116258b667503a592f8d9367115ea1) (k 7 14 0x237872d2aeb0b4519e629a66c9b7034bc57d8f57567a5a9e97863d2d2fb58c327d4f4bd5f8d94f8192799860d2ca5d3d274bd03daa0c4ccbaab31b52d9e15a50e7587515034f97b52c57dad8315ecf55851ab34b5acacd0d337f94f50457ccdb64a65f37))))
(br 109
(br 153 (k 6 12 0xcb23db346caea376b2be2f4c1bb97756541db8c1cb9dda753c26a9e5054f534e22f977a4b4e87167a58bfb7a0657cdc598bd4759e4758a618a929f0360b5c3db4e338af2fd9727) (br 97 (k 5 9 0xa49ba5e69f1b13e43894ab2a93052e63d2d2f29727) (k 7 15 0x2b583196c19f43ee5d2956c629b2da8536b74fd58d9cab42c6891694dd94a2ca5a06ad879224d91aac117a29182568dc452965315a599869e18262d3cfb790a92448d2b4dd285163ed74d08cb22cafb2e7d6c949628d91f583c6834ab49d354bd3145e9aaa115a3eb66f26f4cb2f73753d2fadd04ada9e2fccf2aac5a58d533ccb28cb331e3709)))
(br 97 (br 95 (k 6 10 0x591a4c54a43895a1c7421c88d9496d20ca5d258aa915a6a94a6e98b092522b5a10e529549ba7907db689f539961c49120d8a275bad9) (br 151 (k 5 11 0x35a8f4b16c7b22c29c8751e96b5ac6c8aac36746c7b2e52563b3c6c2a4e6374832ee0c526bb29) (br 67 (k 6 11 0xddbbd2c5decf3349cb7ac699d3c59ca7376974717754983910ab62e968de0ca596753e668ddd452edaa49bb59) (k 7 15 0xb327cdf31c679435597a94828d1c60b3d7914e93a8e65aac5495abd4a6962f26bb3cbd2ad29dd97910665aacbd4a75a0faa52f4dd2b4813072250d635554753c6798f2cd4e63d2f063044e91ad12f6ea33cbd4a460a522b5565ed2ece79)))) (br 127 (k 7 14 0x1432878b1ec9b17e2baa7afe877b5cc59d2f566876b28e5a56fac8d755d3749d4753d7e5748997d6c304b3234d527cbdac96b0cf549825091a529aa7b1165b1aa6b06542b7284ac2ce966ab5fccc5694a5098255850afca96a9be35453b04dd2b59e26e978baab29cd56882b54e4f9364cd56d928ccf37d7a2fca32b49b28256a5eab2049323acf2f58b4b) (br 103 (k 7 14 0x2949d2b47b166aa8cad509795e9d6e869114812955a175a09baaac24aad2529629aa554c52b52d5057a911665e896a444fa82534d309212d72957e292bf57ca093ec54b95e2bc97b1556a90c3a25292b59553af24b66609a3ae357931682c113a3ea3a2a4c52138313b595d54649d334389b355094769627e5ed1) (k 7 13 0xaf32c49af6b58a52469665936318de13663a1ca33daf459887564bf28d7a9f12960851d2956d176b2b75d142ac9526c8d95698b412b62da96df5ecbc225426095e699a22fd965989f17e37e5e8917e1228997946a13157aab))))))
(br 164 (br 155 (k 6 12 0x14b4bd29169535564c94aff0bf52e125d5ae2175921d4b2fe4e564bf52e3a314d794a5ecf2965f96b37d419794646d2f5689162af49ab4ab7957197335054f938acb765297a3adb) (k 6 15 0x1fea0aa6b2ab75915baca5467e44add9ca0d2caea9661d6bc28a5d16d26eab72f1417fa8e16da5b755b97ccc5fa9697a831d28a8e9baa6cd51b)) (br 167 (k 6 14 0x18362d164d9972d52d3346ca9a8f2742c424a53568e18a6c9aa6894eb127ca532cbd858d74a54546cab8a665aa727475b62b32d17a9aca5ff37) (br 170 (k 6 11 0x183322516b2a5c9c539be68a8a424a737cb1aa6a1d052d5164f3714b2fcdb93cd46c96d58ed2ac85aed26cbfc6faa2a0ab26cb5e6f2f10956484d166f1b) (br 173 (k 6 10 0x29a96c9c628d996c751b24e35dff3318a6ecbc848cb33c96db55a4cc7d28a99504df1630962893cb54132251f0a81d15a24a4a6a5b27425bb37) (br 176 (k 6 10 0xa68cf53682a2c9d6946c2c552448ddbc9b32d4d453a6615327a0a1237d4136467c258a224a9425422ac616b254a12cf5a5a218a68bfcdb425bb37) (br 110 (k 5 8 0x18667963275452d4d44d59ea99b61bf2d4bd297fa1337) (k 7 15 0x4cca5997274bc999be8492746d1d4b46ca3a8dd0509546f337282b4b0a5666e25ec2d0e668d8bcd0e5aa892746d2d4bc32ad21a5692a68296aa2a2a13376292d1b65eb15436d25eb68af53897d6496de59e564d95e5825170a1af2d46c9799735b48abaa6549b2d4d05655a464ecea9ad3594b4559fe81d1496a8b6d28ab4aca96e166ed1)))))))))))
(br 127
(br 110
(br 149
(k 7 15 0x1294ccab1295053358abc949494a556c12cc52d274cd82db14e25562d9095848d24c9025894b2bd274cd821f4c51e52f2c5b256adca509107da0a6653b05563056e2454a21c451846f4cd2958afc9782652e6c90a3ca666fd2d2f2556e5989ca62af37c9ca6a98a9c57adcb358b4493a966f8a725cdf558abca8972a2a4e350b4c8db44cbfa6845ac74b37e52c3)
(br 137
(k 6 11 0x2fc345633930d350cf689861e5be5e4d9ae85895ad12867331055b04d3459860d2b133cc36fcb41e489264d94e4ee29696d5cce40f0e5857361caf57e8e344a6ded8f6166f33)
(br 134
(k 7 11 0x143099a094b30d5da4cbd3b0c32fe5ea1ce44ee926ca723665b330a4d2d5d4e65e36589525399d858b6460d253999cc434d33588c54c93b4bca5abb3360ca4588a730cb1608c36c8a6a92c12856e2c4c3264df62850d163c93a4bac59e4e555535a21566da97331624ea2ca730d7f27)
(br 152
(br 153 (k 7 14 0x68942609d49deb4a512737d03ac9b2848cf4ee921874bb8dd45e4f25d5b284a53950f22c8a12956da4a1294e346d8c5304d95fd34ba9b65dd572a727a5b222aeb15dd53afa835d15a2b4f21e5826c9432d) (br 147 (k 6 13 0x1554d55d4dcbd9355ef46dd8311775e22cdfc5a6e636cf4b18f5ed67a5dccaea9a96d0c6c99e6898b0329b53) (k 7 15 0x5dd575bd4716220657aba9cac5a260d666d856cf2349559cac59e4258a2c4db2dcaf1635760a533b08d27caca52b154e9629b7960d29ab8a737e5a162509b36d535559ccdca9a963154760e062b6d9565494a6ba556732f)))
(br 65 (k 0 0 0x0) (br 164 (k 6 13 0x6297e2654d618792255d3459e52c9d3b4e462895608b3314a76d97e5453997cdc52da717ea59a2cf534a6cde4f334d45955dac94b29) (br 167 (k 4 6 0x297374ecab9bf2926ebaccc37e6f2f) (br 170 (k 5 11 0x2a63237b54d2fa0abb274e4b2a829ca5f371279bcd43066e8194e619bf2d) (br 173 (k 5 8 0x14d29b375cd352beb49a69d9675954d4d66eaeca452e6f2f) (br 176 (k 5 9 0x18b2d0d996a25895a496d64969e509143575623151329) (k 7 13 0xa6aa6aeb6b414e42732751f0aa6ca5352aea394154e4f2d1a293a8f2f2124258a388c1599a2508b2ca52d5d535ce894a5ab367535d48acd35354e4999bf2d30aa6ab29aca6f33726e0d9426877b40e82ae9379ca5e55c3658554e66539bf3796db4a0a725acc3969392d62c4c56fcb66e127bccdd919a884c9d3b2d653a12315bf37949271bececde5f67)))))))))))
(br 105
(br 134
(k 6 10 0x44cb7976a5a73330b12466685de44a55558d74629695097958d04599766798adf15a57966498b325d624cd6ed1)
(br 137
(k 6 14 0xbdae33357458b7c651bea11f46faba3ed549913337d424cd24ae99e4c95b33e66ad09f25d624bd322c44ca7e66c5156469325695e22462a5c27cf21e94246cc562d1)
(br 152 (br 151 (k 5 9 0xa5abac3a2c6288928f454e54256d2294b7c2cd564f96ed127741) (br 157 (k 5 9 0x15952d754cc99ab34760c94a5aa0cdc509a3490a0d5d5d4e6cebaab35b) (br 129 (k 2 2 0x34537) (br 161 (k 4 5 0x52d093454117eaca9733) (br 163 (k 4 8 0x14914d555674d69652d39adaa737) (br 165 (k 5 15 0x2e7575dcbbaaf5b023a8b34706c6af36b56d29536f63466ab3aa737) (k 5 9 0x5fab35b4a4ae96f2ed39575ad5f95f4dd414b6b24deeb33))))))) (k 7 15 0x4dd09121425339ba5a4cd0957541b0ab49785e9323ea12a0da44cacc94a5acf5366e243374a52fadb1425d4d52c142b1615774b8da44967219b82c51259cde5ed10df17c6d504b31323150e56d4b5597a2fcd567c854d9ba5b5519e26ea556e5e284d18e8c55765349))))
(br 95
(br 155
(br 98 (k 5 11 0x1b243976144654b4b1308a9508872ec4e9848b33206999f44ba4e3e96237d044b9465797709) (br 80 (k 5 7 0x2ec2ad5a5897adb0756d96e52b0498ac2a497ad5) (br 164 (k 5 8 0x1123292ad52f499a9ea094e84941425aea928253a624cc8b29d5ac1) (k 7 15 0xdb35cd9212213694b5411a9795a4a742541b69692370a28235215852c889364bd354c13288d2dcab33cd5304a53e9854cc5e94b6d4d52d56cc43ca5aa0b0ab68a9294b1424cf1124bb655a2b4d9294d53ed8453d412ccc1424d733d5a13ed93ed54528c1366aa95))))
(br 137 (k 6 11 0x1394bcaba5aa5a2caba8f4f14657a06a712e57b0c22e8e6baeeab8b5d1cc318757a59315154f55d511825298667d2f0e52efa2af5fb98c133d315365b33) (br 149 (k 7 14 0x1b2d52c4ab162a0a5a51c3f69ebe294c157858aed2e51dbc53916629314e56751d4384986305772bec6a8f315368230e5b2714a5b941525aa505b25398b0332aa6898dd4d194eade7c435ae6ce46be2dd4796ccc2a63190ed514edb162c530d2ea69311636956c4bb0d4d2f8d52a4b12f4ab5345eb64c5448c1b544bb6d820c643b554b4b) (br 134 (k 6 11 0x2622cccf4c65a28f3164d772954da58a94e683330a094ec114f3129696506672f2aa50d4e61898a9a52d2e6727) (br 164 (k 5 8 0x212a09872753d4729e618aba0cbc5b55d5656b54e6226290d368333) (br 167 (k 4 6 0x2be96ccd4725a9aa6299a5f43) (br 170 (k 4 6 0x49c93a0ca714f471415764e9aa5f43) (br 152 (k 7 15 0x4b4a5a82af97340d0640d4e2855fadc9d47143a588996a82186b9a874b4b541388891662a491329c4524b449e874bda9731d94b57cc7dcd062bb4b28f2d5054e54cae9434b506b7330c3b9b16ada832f) (k 3 4 0x2daad266a0a12c5)))))))))
(br 150
(br 80
(k 5 9 0x2f45eb5cdf2dc2cd7ad510d3c8d52ad1243552c11be1624996e5eb7d41b4952c5)
(br 70
(k 6 13 0x2ecbd30c2f4d72ccb7304c3568c1354a7448a52acc130cfb310a730d5a304893ed54a6a546d9aa4a58618713255830d)
(br 65
(k 5 9 0x16e618c535cdf30d57311636912aaad344b922cf)
(br 60 (k 5 12 0x182244a9364d72ccb74bab433d626a97a891c4950ab609626a96f0d) (br 55 (k 6 10 0x1394a4495a4892ccd92442fa6e53b04348c39ca5253c7d29c629aadf449411a4c34a52226ebb26252a9b4b49db297) (br 50 (k 4 6 0x22461b14952b46c97a30d8a5692aab) (br 45 (k 5 7 0x1bea098650556c53228994e4a8b35a4cf4bc3422589bca8e1f461b155731) (br 40 (k 4 5 0x9895aa912e52a9ad90b2c1) (br 35 (k 5 7 0x6fa247d0d2ad0a661b143e8e244aaa37d4130d8a2955a97) (br 30 (k 5 9 0x98aa489186c114d99986d919e4c68233d163158615294b14a5067966b127d8a6ba25be97) (k 7 15 0x1f4949b2ad1ae6fa24951413e986c515a62854609522a4d924485294fa38912aa8609670d4a8b11a55a504b10a95893e5ba52df30d8a97162389124a8df504c33658a568a4536663e8956194e6f898d04435825695e59976a721a9898ac337d2e33)))))))))))
(br 85
(br 155
(br 98 (k 6 9 0x2c51d296818b193b44689f41847daba976b2ca4f965474a2474ca50ccc565994cad2a49b24ad534112e28d9e9896709) (br 94 (k 3 5 0xd94cca135cdf) (br 96 (k 5 7 0x149554b3113311f442e9652e5e89a42d112144da2a1) (br 103 (k 3 5 0x59b446892ab1294ad) (k 6 15 0x9c9122e93eb1988974c55ed153498a9adf0fa9790eb329417662344955db6436497534a9294bdcc576d70a926495689b2b7)))))
(br 170
(k 6 11 0x973054d29a5653997a765664f3116f98d24b4a9b0d2571324e97adeabd0c97a6aad859d6ca4b054d95a1a4ee6341)
(br 175
(k 6 11 0x36d675649892b7529a5e982628519bf2b283274ee622d32b40d3b42e9212ed12f4cf31626304df2dcc586a874b)
(br 180
(k 6 10 0x2732b18d6e65f0d25f430a5978aedb4a7524ab90e5ba8f2f989314e5354762616d56ef6b2d1d6795a874b)
(br 185 (k 6 10 0x504a5ab655e66a3a4e5b55b9dcc449cab92eb3a4f4b98d2455e62a6993534a3a5d0c4f8974d6065d94713) (br 190 (k 5 9 0x95284c55854925f0d15b60a26a19434bb264ad13a699f4b) (br 195 (k 6 13 0x86ac34d2dab3b058533c508b3cad5751d0b4753ba0d6ca699ec2d24a3a5693ace979335bdbb6bd2f51d272df2b56d67a5cc425e62c9959ad99f13) (br 200 (k 6 14 0x12b5355b285613154924e95a5f3113197c342429acacc544d0d5258250d2b44d2e37d4a206a19be4ba27572dc62c9d6798895a63272dd5759e9a2af435250b44d9f4b) (br 160 (k 6 14 0x4edb495ab44d0471753950da2651f468a5460a842ce56c52576114d9593f490fa2ce8714262a6ab12aeadcbc2c47d6898a5dd38c54f94728f4959da32cd3556ef73114795a66304a52ce5e5e6630d) (br 80 (k 3 5 0xc5534bcad653b04a5) (br 70 (k 4 7 0x14d294226625dac4b72f498887a496ec1) (k 5 15 0xd09e460825d62d137cdb30cb72f4f228cc4a516d29e62a4a26cf5355b))))))))))))
(br 174
(k 0 0 0x0)
(br 155
(br 70
(k 6 9 0x27e62d935c505b652932c1182d52dc4a9555e53150d626a93ed114a6f96237d7a6a8458c349224992a58212ab72649f2c5a2a1)
(br 65
(k 6 11 0x1ae689aa891626d9aa288f7311b74d294294d55d8db629032564fa06d109568aecdf18ad923a98b556e24eb12bcdf2dd9e97)
(br 60 (k 6 12 0x13ed136cd9354a4a6268b04b30d956adc264a91f56e5284b8d6b3224a52a5aa6d8a4b5499295822866ab44db5886d2957aa1) (br 55 (k 6 11 0x544688b1629774b2bc689aa5299f2718a68c0c554954c4b3589aa6b86322d4b28d9e52b7c2edae6f8992c44caf58a166b1689aa264bd29582a1) (br 50 (k 6 12 0xb3354db1526d932c1089bc9524caf45195e53899274d1314ad4759e599aa4f86299e9918a5499edf0f64ab456e97) (br 45 (k 6 13 0xa72cc891c45ba544259153d555046158859add321dd9e505b6c510e4c8994ec8758a2644d9ed11b61be3ea6653addaa554996084aadcbb2cc990994b8da3da6259ac5a2132b72a4bd36d8aa1) (br 40 (k 6 12 0x2b45695e992cca5354cf132529526a9b2b718a56b0490a964aa26d11be688b727cd5294d234512182c5345325a5b9245522f4a926732344d52f67229612a1) (br 35 (k 6 10 0xc52b4d115a26454b7d0962829688c5052d10ada43164e68a26264cf90a62314d10ad5456ab26d93b90d0457cbd6a89960898966b1688991bf694245897a672a58aa1) (br 30 (k 6 10 0x4c4ad1294cb1458a42d10df90a4e36cd598d54475274258a22d5a4a92144da37d2568ea434117a29582424df2f44492e993058a2549f2049928633ac5a214ab72c4c12f5aaa1) (k 7 13 0x7d1be84b14ad16290b446d89933c87908d19394798d546884ac8527aadf4314ad5890e519036dab24ee434114a6f962152d737d7a524a92f5aa354752dcbd294996084ee42a59029792ab727c990994b8da3548544a6259ac5a22dc81112b136cbd12e993058aa1))))))))))
(k 6 15 0x18a972ed69534b335c59b6c59b54c12941aeb727cdb2ecc131552bc8b1294db14ac13c8c535e13312be9d9b66a94aa68aaced5f53663490a995a729da66122b32965e5a6630d099295825898b43))))))))
(br 129
(br 107
(k 7 14 0x18adb27ca52ce49ca795e4fcdd5f6d86f95eafadcdb51a26a133c3159e4994a4f91a898976d88728c3069e93b6d1350cb4439264f8b321d9e4ec9ba1c832856e27ccf898b724c9f12ecf518c133c5b9765395e4b941af93f376dc644f93156d4d17c4995a54b044dd27458fa976d93329f1b44d276792b46c304cf6da56a9ccd6e6fafc344a72ecb3438d65f8af89a16d3)
(br 111
(br 142 (k 4 6 0x4ad6153d4925f311ab19) (k 7 15 0x4349ba1a99a528ca56af12b4d5594cd294bd492574f17b372ce9baeb1957cec5b9626998aa79969b0cf1172fbb92f4aec6314a59da9e2fcc52dd01344be2fcc5344cb3492f2fce62fcfa2f4cb3442f52997a66bf43899d1d2b4dc4a5a69b9bb2f2fd5e276a7a6ed12dc37562c532d373125e629a65e94a5f9966a93309796d3d311ba53cbd9f13))
(br 103 (br 167 (k 6 13 0x29ca52a4ad32c9da86af3144be369992f60e4e4ce268eafc21aa1ac4bf314b3938fa2c4ad32cb32654a9d93b4d5334c4af9b72f5789934626dd) (br 151 (k 6 12 0xa74cc529574117e8eaaaa1d2ca1cb44889d91d9b0cd6b20cab578913466234626dd056a2686ac54e3ea8244cc547532d3) (k 7 15 0x23a528c13162657c648c95f410b157a26ab28689b4c98a3689b74988bbe1c599bd611135796e62a5cb0aac838c843aea6da2719aa8a3a5c832ac89b45419689121d13286af15acb10e58accc56e899a45132837769ca0e0d7f272668ea262644396289b444ed478c9566ea27331738c8bf376aaa4d064ea1d7c98a8a374bf2c459682911335fa1e4f57))) (br 147 (br 95 (k 6 12 0x998fa53aad771168d97b2f28244897cc4be2269a1634f26e8cccc43a9b41608c1d3d4129d2e2b4a7274c515e48ac5badb131534c12cd1d294532627da0977304a52ce663054eb7) (br 91 (k 6 11 0x2ad414b4466ce2675f17caf9b8a796a1cae98a6887f65a549994e3054d4c68296b6c96a6eb125b2f) (br 75 (k 5 15 0x50c676d926558a64794a859666a8db42ca52ad966898aaf) (k 6 11 0xc16e9b25eac4db1aa508355b685a866e419414c4a54b55636e323142ba9960996db295baaf06eabd6252a325e9aa8f)))) (k 7 14 0x68cecbb94a589334f8fe3455f310d907d699833152a3a284bd36cc514aab16653b4c9595669976629b652b755f2f0db50583294ab17799d4c6dabca5a8aae95e52cbe6229c99aa73789a3a0be43cc421e633713397c4eae22657b6c5993e8ea62354a75297a6dcbe9ebf)))))
(br 133
(br 110
(br 111 (k 5 9 0x2c4d134ccb31c58a6a94a5ac30d1849565296261cac6598a61c344ad27589966398713) (k 7 15 0x12f186588ab609960e66f16c2ad0e8494a7f29252cbd6e458398feb74783aa5210ec130cde2fadc7f23d5f4bc9d4344c699410f2aca5337282ae9a3492930d9392d50d0d4bd864bca334e262968da5289cde12cf09b92eaea96b72964e0a74364ecf4d92746d2b50e12899415751329d096d8c7a3c6f4ed6f157b988ec3943a5cbc52e5eabb3c47a5e4fd1d86c7))
(br 105
(k 6 12 0x9f2bc7f15eb710e89a4244ebed72264a5674b54162aaaa4a02cf256898d72dcaf9bd1c55d3589aa68694925d4d29656a3b7c5990d5254a2f5ae35cb3296562f4c5346272f)
(br 85
(k 6 12 0x15ed733ca0a6f2f28f631ae2a55968947bc9014ad4e0cf84abc8b15ed129e6e534c1162cf0b14bd9f01a0c9c97a6ea3067a3c8719e979396f4b24e9495b97a9649d4b86a925e8b7354c32f656df)
(br 150
(br 80 (k 5 7 0x1392a4639af6b1f493d045b93e5a562d10d58994a80a1adf) (br 65 (k 4 6 0x1274bcd737c5b94b44d9e9b9be97) (br 60 (k 4 6 0x26e93b5cc737c2c54ea0947619be97) (k 7 15 0x37c939be4718e6f9a35f52d37186a0852e1a95a0262b0d4193a8e19e6aa254743458c05be29e6e9710152a9a608c7504c3226a3a1a80b7d2e5b166449be49d5f51d3737d2e65252449be12961916a0c9d3720286b7d2e6f))))
(br 155 (br 70 (k 4 7 0x1494046b98e44ca33f95e2953e2965ea1) (br 65 (k 5 10 0xb727d2f35caf13e16252c9d134759e22d5e539ae97) (br 60 (k 5 7 0xb32dc7d2c459996609aead18e5bc04b7a9e3f9139793ea1) (br 55 (k 6 12 0x1626ad5444d24a0c04a5a56162204b34ca12b71ee4ec51826598e538a5d3c7f5fcaf4bd6e4f94a14ac72bcb736c97b156249daaa1) (k 7 13 0x1626ac2501058c258a80da46b90929d4f93a2631e57550a4b3cc15364e9aa3a95d0452d6e6b8b136d5744c6da272757843adcd51ad1328cfe31cdb2bcd744d3e55d6f28d1b52e5ea10a11869e45893a3adb564a34be8218a52b3cd584897adc9927da25114f15b0929c8ed059e2f8fe18b2757844e4eaf1fd2f5096c4c93e4757a6a86295acf0ad4759e57a649f3544cadd2e65))))) (k 4 9 0x1be63854d34c193a8e97cac97d0d0d))))))
(br 147
(br 137
(br 155 (k 5 9 0xbd2cec798ecf5dc32d5e5fd4c29ef22caaf29cbf5dccf998dd2a74d31ca733e9edb) (br 110 (k 6 14 0x1e5626c8bece5314d58751d5357b0c5fcbc6099661899986b1305095f9394d4994bb6c4c94ac70875345895e9961b7c2655a6283b18cdb5597e26496a454a2963c9129c98c99b6d62cf) (br 140 (k 6 11 0x133345ab4726252cbc25f336aaac31481244d1988af2fd4a4b92f60b0ca4a6616e8adb0aba495f9886bd25319998f60d5fa29459c8972bd8f31e8ecf) (br 150 (k 5 8 0x5154b19f4f07d2ad9f7912e6093952e6267a9ac31866a956afa5e67b44df) (br 95 (br 165 (k 3 5 0xbd2ac29d2e52b0ccf) (br 185 (k 4 6 0xb1294bd2a6ab30cbd956cf) (k 7 14 0x4cd4551c6d94a559625ea3437e9254a12a12126f97b618c3a68a3c255d37e622a6db51ca6b0d2e6097b67d54a9a9e5266aa686fcc54d304cfaae944254f4cdb6a3a5e2ed56678bca9c6a99ea3c244b99ec353cdfaae6c4beeea996261956a699e2eeb2aa658b6d2f2aca5212d533ebf910cf426926fa66a7aa62b7335754f37e8a51461cc49716255b04cfaae1ca68c34b9825ed9f7d))) (k 3 4 0x31ecf5fd53))))))
(br 95 (br 151 (k 5 11 0x36c98a335d1165998e6dd3c55d674c5478ca1a296a980962375b2c30dd29531a4a6b41) (k 7 13 0x10ec1212b12f429cf62132b1dcb34992b2cf6624d091bf4e23a84d7cbdcd8deb2286af75fc1adc848348f6a9212b14589ba2f46424d727966cf25a8ca82a5852a5b4d3768e15258a2cb367b0c35e9ab889135d096797a949af1879f5fd7b5bc44a8686d5d6714d5fe8337c1884b3cb721f665552d46537d385ed9b665359b931958cf3ed04678faa72534f426bedb)) (br 103 (br 110 (k 4 5 0x9ad2c63cbcdb1354ca52b1) (k 7 15 0x10d404c790ea58a76d96236ef69a8db527a6305af3704c9b75d63d49a5abe9b8a52dc6b21d4b36d2e2f663966c8aea7921d2f36c8e1e4872552f36ca21866a9a25e9e44ba1c4598f2f36cb617a489e4ca29cb32f4872934b36cdf19)) (br 107 (k 5 8 0x25f2d25c5b9864b966988b36dc6425ca753db737) (k 7 14 0x12f0c36da5f2d0a72865a285068725a97a9f4b0a16dcdc32d412655d3456e5e89929db614e379072f61c6453d2f26d6e245625284c90f2f53d8614b2f0993056edb3fb7410e84b75195b8b15297a375868f07f619371ba5d9a261b5e6f1b67f5b863212db21c9330d47a784252a35adc99294b147a5c2be3fd055d4bc97a52a3d3cd15b97a2835f53db6374a52c5378494f4bc479b697c658653d36c7)))))
(br 137
(br 111
(br 97 (k 6 11 0x4cc95a675758a12489334d532dd1bb2f0d23c879808aba5d2f235532d0ddabafe2a4bfbb8a94c4cf354dd2f6cf19) (br 103 (k 6 14 0x16b60d7b16c7b32c6398a98aab3b57d5b52c26ebd3ca5f191015884b66eb1628a323d7a29e5ed313a4884ee429aa6698cdc47d3c4492b2f5893b2c49b5299625eb16298edd) (k 7 14 0x8724c50a7c1429f9b9bc9b94b2f1e48d12657d3e146c524c9f97b749da6e22c9f29e5ed325e439374bda6bb26e97b1caf8f6374a54c65ebf0489ae7b97926a99574cd4b26eadcec9354c2feaaafa6e8ccbe624ee9a12d4fa5ea152af45d869cc57a1314394a319272f1ed7ed5)))
(br 107 (k 7 14 0x51cabd7d2f30c55986678a4aaa98a771b58c5d8ab67983339792faf84b93e5fb0cab1864caee60af6af1927661cd1a98cf30cd12a333978999a357afcb4304ab2bcc7b58c530666538d11b6c16a83055f6b5e4991566daee52983335e85fc6d3358d9f3713e2465e1229f4be6637932d3) (br 103 (br 167 (k 6 9 0x1b72d47436e5ac7052dad3b56e5b4b0bcded499b93790a771b15e13ea325c6dc6d622454a1b6aa9648f56b7432d3e319b6bf) (br 151 (k 5 8 0x20c6198e8d94799b74b19469b94eab0e63f946bf14e3e85591e8da7c3b4c98ed3) (br 175 (k 5 8 0x296b1cc45f9a66eccc2fcdd8d8d1426f6b18a76994d5155159e6737) (k 7 13 0x97296bf17f69266c3ae6dd2635507d23cc599a629cc646e95d8cb1c609626e932848c1689455ed353e8d65154d2122acd3999a3492d6a5a76a6decb1a9ab0cd6622d7194752113243ccc0fb1b52caf4b956d117d4ed5151d3ebb96309628ab15a62952315626ac2490a6a419566ea66ab371311ce9663ac669a3a297394c6323766632c63dac29c73a598ed1424a5a92a88cbac9b68ea8ebbcce6f67)))) (br 99 (k 6 14 0x534bd29627da64c4c15ed1c0974c4a59ba7caf53d2d58cec9317e4652d5e8d34655d34662609bb2f23627d16465325394f29e5e84b6c23c9f2ecc12bdba0b65da36dd97a5ac3) (br 151 (k 7 14 0xaf0c35fd1cab9a62ad7e670b19b68b57a9e374c168cdc609aa6897a6188b5bd3330d7e771ba69861d5d7e9b9fc999a65d94649932529565e8ab4653323699afd86871ba969a64cc8b53cc35fa3c6e8c39894a53d3330d7e9f1426985ec6d5b4ccd330c7b1aa4f8c63a9565e986a50bb6ab057ea7) (k 6 9 0x14298ac4a518a6e8a56aa7c2253e52af426b316a8a72957ac1933afaaca7d4c2a63657a721bb1b2ed57a78abcc54e18b4d3749caeeacaaea4cc666db))))))
(br 107 (br 105 (k 4 7 0x51c9925f331bc265333465ea3adc97) (br 140 (k 6 12 0x36cbf1464b97ecf1864784b9e59e5ad7f572aaab8c6acb5d4ae825066e0a560966ba99eb49236d1575999f59a4cbc2de7925eb2518509bd3797816552cf3057f47) (br 95 (k 7 14 0x13560c33cbd6d9354aed60ba86cc70741307672baa79595a4d926aa931cbba0cbc30ccf2f6834710d4ad3350d6f59da76d96e67901435215668e4365f2d176564d9308db33d79458cf3e86f17a6da2c7da785993edb2dd479984896e5495acf3561337) (k 7 14 0x26f3b51ca317a9bcbcdb0a7cddb63d9324f94aa38c528c9f29ca514a62ab59e4a5869713ba79374ecde47a8e97860966b74c93e528a92644be82549e48759d215e8a9344b32f5aa4ec4ccbc9f276b8b542a499a0af6aa2d254a6edb4be5aa1)))) (br 151 (k 7 14 0x16734d375242950e17a6dd0716a784f90d48d0448d754f5b9a214153d22bf374d33459e63cc43754a1ba4fa94d36798f3b05bd2c9f29c5b90e5396c989bc4f94a838c8b31ec731bc2656e771fc0aab72ce96870de2aa9e8f102529624c98ea76e9314ecdd678cf2950d15262a533153d4514943696b79530125686ac44a6626eb657ec31314dd7e688d169a5b1d) (br 155 (br 95 (k 6 12 0x11d14faf95f10e25dac756aa7cbd096424f642736c1adc9889f504d518ab13663712c5f8490921e3a2826a963092951da7b3c9994ea7b3e32ed396ec1a1e3adb) (k 7 12 0x4c42968ea0cecdb26213f875057b9d9b76f090ced3e7f133989a225cdd849678ea775f29acd932ca97aaf8bddbd019d931375b74f14690977a58bba769b14f1d15a539625bc2458a952e25e5a425ba4ed318cb3c4c8cf2dd4a1a6cf2dd3657d6b51d8312e6eb3e12c7)) (k 6 12 0x5652152c52d8684b74282a592f871666dd5c80adf1e2b7314cd09476be1baadcc50129ed6bf23a5e93684890a96dd4649f61861a97191754654b9da9edd34d1d4259e252a7a428ea6a84b3d7f47)))))))))))
  · exact (br 145
(br 131
(br 94
(br 90 (k 3 4 0x264d5364c9) (k 6 15 0x5353d35442d1d699066091a183555353d9989ede746caa64555354f6667d166559bc99e1c34cc135450912cf99a2c558ab2ccbb5084d194711f4aaa6aa14c5825c992df))
(br 108
(k 6 11 0x4baf625cd63d8d18586320c974dadc6893234562af192a09aac796213250936b7354b119c872becebb)
(br 87 (k 6 12 0x1711d45ae0c4b8de49a64628c1314ee66868decd363cc634516ab1a235a16559724d9766098ab70b1aab86c086b4c4ad688d131b3c67b06a68d134868a84d325d32849095a972d5) (br 73 (k 5 10 0x6f98262aac9b3545a98acf15ba4acab75cc85936b3) (br 80 (br 185 (k 3 4 0x15b37c6faacbb) (br 171 (k 4 6 0x33c45941b3aacb325cbb) (br 164 (k 5 8 0xc7a16bbd4d2f52c516f6d189e3baa75b175a0a1367) (br 199 (k 2 2 0x4dd53) (k 6 15 0xb92ecdf344d521a9eb242ecabb38c6458cf5c54da990b2ed664dd012e40e13c8b54c7e2dc972ccef652b69ea6fc71aa689924743bac4d5326cbb92a6a8eac8e9aa6484cb44d5327039d))))) (k 7 14 0x182ab2e4b1354b337c569726099a4759e55541588976a8df648b937cb72ccee2acb7324b91566a96e771f8d1425411dc9a1924daccbb262b92dd24848c2378fa4593219f65689bec7b0252553b9899aad952ecdf346ae85))))))
(br 155 (k 6 11 0x55484a3a54d555b509475bf7564cb2a6a689793454117aad30adf3562a5549d3356d84a8b5732a94aae654cd346ca9e93d5263b39) (br 158 (k 6 14 0x264c3204bd2762caa49a35b4eece85a969fadc32549b3afa64ede266a0a7ea8aaab96a58932549bab542bd735256519389ada769fa962cb5b4cd3b4fe9adf045e8c5baccdfad91d5e517b3a7f39) (br 128 (k 7 11 0x4d49aaa73352c94d253b2522f49d5b66a43676992b4aaa622aa56a63579aa7e9d9354eefed5153297a361b0e1b2abd4d5114b61db54943666355a32f1654a57a4e99a2cf55be965b6979302b2965beaf2d695759581b6d566b39) (k 7 14 0x37cd51bf4d0b2d35936256e534bd2e5826f9aaba8d59cc5c5355a589be6ac2461899b2529276a2ab6aaa6698d356e4a4c913bad8c34a8e34d609316a812aa164a3b454a53f4c5be5fd7359d312975b4ce5f0d29a848add3450992df25e6f95b30f674fe9ac31628ec257986a7349)))))
(br 135
(br 149
(k 6 10 0x524c9a0b2b4d14db298730d09505b25eb54a99535fe966157733e8219341224a4b0d59a6c44a2a922ee67d8e822e69aa9c94a08ee5e94d2ce22a4a6e29359444679666ad36b62b62da9cb330ea6df)
(br 133
(br 158 (k 5 7 0x51d411434d5948ab7ca3a9a5a8af2f572b2992d5) (br 146 (k 6 15 0x88b12be9aa6497a60ab2a88bda6d1c5bd61a3ac6abab2a9aa260911a699f352b2a6d24b9aaea999e1ccb5566b6a6d14526c659aaea3aa741) (k 4 7 0xaad1d675256d25e6ad1535)))
(br 169
(k 6 10 0x889ab930c38897adf55c4def61ed2f507162f697c46b62f4af555b7250cfada2aa6a6f492c26faae92a5f01157a3a92a692f5368b0d)
(br 165
(br 160 (k 1 1 0xdf) (k 6 15 0x2ca9ab46619a35769c4d51dd1e4d895fccaafed50a762582bb99e98886b06fedf14e5fef2849bf112b6bfa7b4d0c336cbfd1915565315272b2f))
(br 185 (k 5 11 0x23c7b37d2f59b464f4df8bd6c6b2226fb368ba6d8b) (br 189 (k 6 13 0x18305fa4a6ac5585abaff37293014354714d6255992860b0e929bf4d2cb555666280a52495011beabcc51da4a6f5b) (br 193 (k 6 12 0x4dd8b09333d668b8a6a5e8bd5d65445165fd2f1d8a733caf2586fa4a97a22b32f2849dc98b0ebcd9d575b2aebf93d51ec6db) (br 197 (k 5 8 0x1475250d4f49ea5edb2928894992a5e2e34798aa217adf4967b5b) (br 173 (br 109 (k 4 8 0x6ac5d092fe298f6ab94da4c951115f2f) (br 139 (k 5 8 0x14d1ccb50d95e8df6496233dab3128b010ab6fa4b3d) (k 7 15 0x435554c4a124caf1bebd4441272926449ac4bd6f9aa55caf52457d664a524734de22494d197acc4948f14c7b474d559a5e630a3d5caf5255992a22979be77222aba9a535115e6ee97d9c31b368e888a9b576ed2f37d17a3))) (k 5 9 0x1014f59b2ce59cdc2ff254f492b0b37ab84f6af25437264dd7f3da5edb))))))))))
(br 160
(br 146 (k 7 12 0x64a939123e57a2eb54e4498aba48a6aecdb0baa6afeab88d8c8aade8fdec8ba7e5aaf6839764553f41ea77327ea69669e85fdec5d1ce2a8fcec4594d6bd7fbd847c8915535072ea722776d5f53d5356a344b9166b133da65c53b4548fb3cc164c2c648a9e4d855dccf536232b) (br 158 (k 6 12 0x364a1559b661a65291152e96a4ecb3d2c8fcac95c2e9ab751c45e9a59a2a67aaed512b5454b55e9abbae659a2adf1b60e767544a4d8ca6d955769e962ad4b998b93261707) (br 149 (k 6 9 0xbfb128eb7cca985aaaee5b57d149b2ab4cd6796d644a9d25858ec44345b2d4972c49334fd53a49934d0b6c44cdaaa9aa28b3d54b95363f39) (k 7 13 0x14d2b4b2db57961441d39b6b224e5355caf2535a31f29c99aeeb9acea3aa629c6db7242e9a67d8cb1dcccdccc4a9b6538b5b6d4e0f5522a54e9aab86dd8c5db5655ccd4b0bb5383d24ab8b3a7e59aec83e6cabb6ec658f262af63516f615763b9975445574e6a655e7737))))
(br 155
(br 157
(k 6 10 0x24b11404bd28a9ea5237d57b2e145864a32444cd54588a7a4955780acb5b24a6f98556eaecf1536f94929cd534622aba4b15)
(br 149
(k 6 11 0x4e5752f5251a2ca9be56da15dccf656ca2b6b1d564b1108895e6cd6d33aaaff092cb532c2c09be6c8c2d26231d)
(br 165
(k 7 13 0x64cb70b53458242a1254d594cd5cad1678e959abb5484a3adf1828adfc398dbaaada5cd812b3579a845aae6fa6759b2862af365171c3af6bbd55356ed9355ea616a84a846b1bec58ec1cb68a730caaaa694ab2b0c25335696170c6fa1355509532c50930d3337d8a5dccf454bcc1e924a5532cabce6c94956619927d31a66adaa2a3b59355a311)
(br 169
(br 109 (k 3 3 0x33c88d5c5999f07) (br 93 (k 5 7 0x19516a2d64a596229cadc5e9426496adf1955c4bd8a9662f66357) (br 173 (k 6 12 0x25c8734cbf2229ca4a33c5ecdadc6199e5994cbc901345555098b0716633d36df0af2cd426497e4b17a6fa0e8b222d5ae6b299e7b) (k 6 15 0xb5326970b71fc6f29cce5a9be162b55786721ccf4b85a92f7121c50a3f9533cf633d7e5b51d33479234bd17a3dad4bf2ddecbd9ac83888e4c67967571aa4b96b0737ef68b))))
(br 153
(k 5 10 0x36eae9cd645255188d94a4ae2adafa92c55552aa8486fd562b294f42cd63ac98b1d)
(br 185
(k 4 6 0x1672ed3f5ec98aae55cdf59af660d874a67f5b)
(br 189
(k 6 11 0xabd556d22365495354fd1d25284d24aaa725e48897ec33549f963719a93551539bb91161eca2aab2d5d3f4e6525163b5b)
(br 193 (k 5 8 0x2ae83eac8b16e83e6c456ae83b6c55cd99a883d66ca515514e6224553d9483167e6dc1e3b5b) (br 201 (k 5 8 0x1154765255e6a2f5a72cf11366b2cdd6c9f91659b369b) (br 205 (k 5 8 0x12555cb741c446aa988aba2f46b2888b7d7555ece19f0755db75b) (br 173 (br 171 (k 2 2 0x4d57d) (br 178 (k 4 7 0x30ed9ac73f22c83b6c88b6767) (br 108 (k 3 5 0x4e4d9aee889b707) (k 6 15 0x4a51d0d1e1d976159f6344e97a2edd6b29aae2566a22fab3d64c9a296d5e5719cc448e8226ab11585394951daca5381)))) (k 4 4 0x5fd572ce59aecaba0edb))))))))))))
(br 165
(br 95
(k 7 14 0x10912e1b2c4a5248ad4bdc269a536fe2674db0adc23e67c991e475494cd6e456fe277094ceaed523e29b7f2de662dd4ebc886a3e80ccd79abb0499a2a6091d5365633d1fa484a666c15e49730e1b1121ab9ac22d4c3a6ab6a4a632f)
(br 100
(br 106 (k 5 12 0x134a10c137cdb22cb150a229da9c619a298d244252e2c60e43582950da8aa62b9) (br 172 (k 4 8 0x2daaaa925554d998bb97c1c8acc52b) (k 7 15 0x4bcb0ada20f1112e60932a2a853b86861a670da48df41e7a8fa62304974551f41d314f73667060c44a14ee1a12e61c369255c97455079ea3e989074bcc1cd9445952960ac24ba7e4451d3472f838df5dd3f95a3e0dfb2a67079ea627d)))
(br 105 (k 7 13 0x47b2a45898adda299ab24cd34acaca174ad15e33eae999a8ab4d4cfa69954263a2a7331b2a6ad57b071724ee122ef5363c8b99b54b3945adaaa41e925361b11133a991686ab6a4a632f1554fcacd15332cb3d838a2a7e9ea3b07a4855c1c6acfccf80a1a2f5494be62df) (br 80 (k 7 14 0x13d41cb94046fa7ea693f22d6736e0e9ea036529a88e44888a72e44783a6280dec6f9352f4b1476f62925cc1d2b404a6c26cac88c420ca724c7d838df95a028916e56a226f9830d162406b2405594c838906b72c4db29cbb6c935bc8ad84972b5) (br 75 (k 7 12 0x222cd364cf29a4ad49889114d60eabb44889594d51183de44fcdb8396e95a2309222a6aaec323e42d1f435828e95a23cad29cb95fcd123f87655aa23c99212ad2b6539726db569a2644cadca72ecdb2ae0eb5) (br 70 (k 7 13 0x8b59e229f926d131483a2a17c4d60c34aaaf2b38c15dd3f4550786d24292c1536232b0aaca5152f6c2979352f60f014c437d829f99e224475b2bcb061a2af092649aaae4cde4d92f60e536623554d958bd3563eb5) (br 65 (k 5 9 0x4bcb716ebb2129990c4f22c5babc569725eb7c5b8d933cd183907979beb5) (br 60 (k 6 13 0x14e67a4cd947d3b2f42f58283a5e88886a3ac12d4b72e4cf2f4c36f86cadcc55d8679543918d16ab) (br 90 (k 6 13 0x4057a86a3ac110d4c5834d132ad0b9566629f8d92e4996099ed5062abd731ab5747e121b7094caf224c7329cdb2edb25cc1c60ab62aebbae6b8aab295661a364b983a632f1292e55e4a5265ea76df) (k 7 12 0x1294248920491404c1364a6a224c65e4454dc8886c2c889bf1d4bc98a7aacac77265172b3a56b0967a49074be021b3915967a23ac12c4db364c3868df36459f0ec321a94ccd95424a37d2aebf860ab2ada7e58c35319795955d654d4bd839292f69a3054d41ca6cae2355))))))))))
(br 100
(br 170 (br 149 (k 5 10 0x29aa4b4f11222c12225ec94d51825350988a4a8f1aa92a9a88adc5ea22df) (br 133 (k 5 11 0x12525c2f53992acccf4553f11592d24a3a7267c7c9fc1ca39ab3d) (br 169 (k 6 10 0x1b2c7acab9a230d19533e1b492232509766d73bd8a725d73ad9b70720eb0a9a6ed9b5d9255351141db71f) (k 7 13 0x62cc5aacdb61d7f2934722e6ca12594a3a8b1186899c36925f4bd565494464a4e67a4bd331a297cfe0f5b28ec79312232545c9ca22444bd92a0eab24baf129a497a41eca88e1c444bd92a72bfada3f7b2628aa0e514a3a8a99ded3f45d314f507addcc2af0d9caca999654967ea8925a48bb36e0e5ed338f86ad367b63)))) (k 5 9 0x23cab26c7720e9fa62b713655a7a99a169db7c88a0e4c93b68a5d17))
(br 105
(br 190 (k 7 15 0xcdd5cc5d8c5e92e5ca2a444bdc599b5dd4c4353d569254b9336c892c052fa3d6cbc9722c5012e64a4f61251dbf0b10b25e479be5bd6c88a5f7764d662cd125252f58cc5ab7338390720f254b93d5462a9fa2f73) (br 195 (k 6 10 0x13f51e165c5362eab8a6f3753156ddccc3554da494db294788a535b088acc838f7534fd29adb162cf454a52f51e16454a9d6d3f4be7773) (br 200 (k 6 12 0x59d3f1324c4b34fdbed1a12bcd6c94aca97d8cad9176a99f532533313f4c5764f4df85929445564252545dab73) (br 205 (k 6 9 0x26b6351d3313329288e8d16b28df68d09b3d6cb1aceb6aeab8d4c3552f8a96354e0e988a396ecfd4eb773) (br 210 (k 6 12 0x1291b2a4aca59c664d51a1f9a342579bba535b27263c7f53175c5a533318f55b765d855a52b32f294cfeb64fc3db56bbd6c9b62ea64d52f51d3d8591556d3f4a67773) (br 170 (k 7 13 0x55c8b97a25b176318bb1aad932677337e5da6cceb665352ab888beed77531cb4593633c77222b3213674fcf619e4c9ec5b22d3f318c9e7d9727377166a65344ca52679ec5ea529318d1a58d675fc5992e3b2ec9b19880acd3f2ef6755d6c4e511bc9494053d435be272b1273012e64a16e9922294ac5a25351f525294f6130b) (k 7 11 0x13d4749dab67320e97d95a71ab0d514435be58d0bd18b351c59ceda363e668ba342ea1a6a89ea8a58d6739ef48ee9d0ddc99441d314f50d6f8df5e5a368a122765dacda363e668ba844967e449668f95b4ce6254e0eb5)))))))
(br 85 (k 6 12 0xb362daf0b92264a9ca029ed6d675cc458b65796f631475353959e225ecac4c962949092e52919e5ca64db57857b3ac0d6d7b5cd0b4ad260c1949630d4ad31405b23657ab5) (br 80 (k 5 9 0x5899e5eccd115e517424364b96a8b92553245d625657ab5) (br 75 (k 7 15 0x2128aa2e88d6c6d962bb2b68fded8b1174a6b6c58d65ddcc8b96f5319ea6cac599325ed861175b72d9b36c86ded262aeceaca83d6c9b36d5e56d296ca3e2ae83d6d174a6e60fad519ea6c94ad2dd07858d929b1fa991f59656b5) (br 70 (k 5 11 0x84d35172f4404ad2555e8f97a9917ad917b794a4406b6446564ad29578b13051645cb14a576bf) (k 7 14 0x41ccf2ce95a524a6cace899c09296c8b0c04b15ea3f871334ad5edcb3a3b9352c5298f8994a5b254d634ad7a30ccf2ef366f0b96a8d54c962216d95657a2f62e94dcc494c14bc3931562162b9c951f4ae224bcd94052b44480a3d7a22f5b5cc57977534acbd917adae6a9a566322e396a8731ac5ecad6ebf2225896e19e99252b12023e9126faf56a83))))))))))))
  · exact (br 135
(br 129
(k 7 15 0x894747519b110af29cd74784baccd329cab6f9691e50a2e52956ac437cc12b5115595e6ba0440a228e8b325c895a454cc4dd58a1c10ea92b4975993621c8b26d4e69887254b144ccd55a3423c975993649d0b26d4e6984db74d325d5e2248f226970b689a9caf55a64434b528a8ee45ad67ca1a1693d65835895960d2a374ab2d67a5651d4fd5389b3ca085a657419e8b597a26d5)
(br 136
(br 102 (k 5 8 0x1ba874a51725694a2ec314e579ae69a643da7c4795b30515a79154f9852bc99454baab) (br 151 (k 5 9 0x2bc858f6b5a5694b0cd516698a2a21ca744aac6e98a599869f) (br 172 (k 6 15 0x5a55b1ec399a6894c51a268d32155a235414ea3a56d816eac457c3f45d621bab12753247499275566a86ea62b156855a74b1619e45899e9515ab69bac1) (k 6 12 0xae9ba94afab0ad22ae8a19ead2751d37722424992a541d68b4a3a692554528ea2e0f3e515814c55d274dd476eab1))))
(br 87 (k 7 15 0xdd60ca25a4ea42e52b120487115b18cd2da1643aac33497ac95928858a3d0d2cd5221ab14f4953357d4753519a97d0686990c34c9029a90b22d628510e4c99ec11294f89734d32ad16a4f557a0a62152b125612d5) (br 66 (k 7 13 0x1693ab42d68cd1b4adcab120a9a49a686d66fa0d28b42d2b5ce6ab120456d2f58a3419b35a489e9124e8d750ebabad26b29916655d866989ed5d9e2ccabc2c9b22d3e34ca71669fc789f216c333ee729) (br 185 (k 5 11 0x264d533c37cad4f94e29d322b4c16798634cc31f8c1268b130cb749) (br 59 (br 192 (k 5 10 0xa0ac48d4d4acaaccf304a0a64d50d7588cd2e4b329d324f99e33dbe2ad8349) (k 7 15 0x19aab07b375629b34c25d2719a43d5d62b32d49f062348475548f162d725eb319a97b169219b4123a6697262d277299252468c64389f25cd72ceae67b7c33556c119e4fb54599a6538cd2d4c1558a4aacd32cca74c913679abab0abacc9f588955596a4d559167294c8b11d529474cf6f9826ae7412eb149d665393e19a972055d0b16b92f5998b494c866aad1d608b327dab8f)) (k 5 9 0x2b29a89758ab46d0b34c98667b749ab34aca828d08f58899599515c889aad831d)))))))
(br 105
(br 88
(br 90
(k 4 7 0x1dc8ea4d032bc4695e4992ab741c8b)
(br 153
(k 5 11 0xad1af1316e4295f0715f0d137ad846acc6db4912235375a662838b76ec4488a731d2764d9171f)
(br 54 (br 147 (k 2 2 0x50545) (br 132 (k 3 6 0x8d5f529474aab353d) (k 6 15 0x1410c1ab634dec97b3a89b49070e644c46928ea62a088ba9f6912653451414c5114a60757129475328390b51292a890d4be52be94911b514c63a4be833f))) (br 45 (k 6 10 0x6711c4f15c6f93242a1c939bc7707b499565993688b5c4fd3288abc598711acb94995e374b34c92ab7) (br 36 (k 6 11 0x10925284dcd312b426f226eaab4528bb1206848dda2e7c88a5281a12554dda2e349ca0684879505553768b7b09d5b4ddcaa82889099a8eb69) (br 180 (k 5 10 0x88ab2a0a34a0e54751ba9ea62568ad33606a8a129f84e95b9513b7d1d68a37) (br 189 (k 6 12 0x3758556d312b7034253f12991a7e3c959a083ca74adbeaaa5f51d6e81e5326f95aab282bb23e8895a8b26c4a47d3b2630320e98c44af0086691a6ea6433c1cdf1164a9262291aad2dc2745) (k 7 13 0x449ba990e3072765db7c3c862ad176b71be5b9072db2356d319c8dd11331819915f55584a7e48c6eaaaa090327d175b2fa3acecaaaee8a2b6c2ce52740d3f1569d97745d88aac255117727177454ff3e2faaac25034fc89a465067645ab65dd171a37))))))))
(br 91 (k 6 14 0x141444ea514b4a3b3f949414a51da89334462b2f0b921c251044f1746b4bc953a885a46954be522e4912d495a8d64949152d6829a8368ba79504dd2d63b3d) (k 7 14 0x1225aa264a89544cad558ab3d8853aca41224ed250355c7427e5e40e2627c9d2159b112528e8a92149d88a1c569524896a16a7711f0322627d9b114ecad55a345595a2553d5a9729308a92e69215765692213685c7d435788759869107224fe4f9ae4bb144aabc4795e6baec4baaa6bae43c8d697acd5699)))
(br 110
(br 88 (k 7 15 0x5b1b4b516e47d1494a9241d1347e7220f392b51145d5c89a928e90744e8aa8a22df23e8888f27ca7458ce23d1141cb7579136fccc9d8d2a495e8e93b8f9335658988c9c4751341d5e50529226afab8b3435299d91da4cfc5594e579362349b42d1e504922bca655cb52e8af33885a3cf633d51474e250d312cd376f95a4cc85da5596262303) (br 137 (k 4 5 0x4a5394448ea229acc51f) (br 102 (k 6 14 0x671ed56a9304b9214890ab29d224495e60c74559831111e48d824fa34564b95593a22281aad5a8106342c5c974ad2748d55a644451f938939169bc455747e669f8994d5111294cc755ec3) (br 151 (k 5 12 0x6096a8f2449d2a4b70876093a4895a5ba344ad3b9fa8a476069316e9915e9f26693a6ec3) (br 60 (k 2 2 0x4d511) (k 7 15 0x16e5c96a40c748ad05354a426503a091f42e529aa3a6b12e23a569b8df214bf9ae86207434786b0af56e868fe09034ed0b8f85c949034a6829a89937cb72e4b58e89442539516522e4b78e8cc4ca529aa3a2de3e411094e54594a6a2063a4f145609669e99e2bd321bf3d5b93e87))))))
(br 145
(br 153 (k 5 10 0xaf47d1d2ae5596a37e7657a3b5911a4c95e61956cd4f447cc537e932f) (br 159 (k 5 13 0x307095449d95f29525414351d0bb84a1a8ee7c9d97657b34a8a72b4a2e94cf4a4a73132932f) (k 7 14 0x5653120e8fa77391075892a66c251518f68d7b27d565a8cd19b1f43494a731330616eb266c25154b8c88b12af06aca2a89a5d17571132d4cd4bd3d8fa761aa971bc835791f156afb78aad5c791246d428b5336128aaec33513aba76a49732535713d8ed2483cee8a23a8d2ac5a4b62c495a2923591564191a4fb36124a62adf)))
(br 90
(k 7 15 0xd526227d6e6fa0eb123e9e9e4819ae8fa552f1622c6723c972544a91a5312627917460a56b242d0747e5e49d519ed045065e41c9ed0563691aaa089ed04d53c93123ab737d07252b4ab29ed056247caca7b414ad7c4492997834ca52a1bf3b2ae4da4c86912af47c6958d5513)
(br 85
(br 137 (k 0 0 0x0) (br 170 (k 5 12 0x55c2ee12a2a4f3b2b30316297ab3110949a5352358111b755259a515395890d5154397ab341) (br 175 (k 6 13 0x58a3a85c453b2bc44a734313388a7ed74c4a29154e493a7e48aae9ca8b9128ab4eed9a4a56953d3927295ba90349c86d16b255d514556953e7b41) (br 180 (k 6 12 0x1110af33903ac952c510b4e59a4456297d0c4ce229cb5caea5f310a6c55515153f4d65e58a724e6b212f1e532be8ea4fc567b41) (br 160 (br 158 (k 4 7 0x17248952c4a93152c2a8915abb221752327) (br 151 (k 3 5 0x42d514d4a6c9d45) (k 6 15 0x1454e41bca4ac3758aaa21754d5464e5267e9c95149d75525225dd35aba8acd13f4549126b575153966e44ad9454e6ea253574e545c8ac493a725468b59))) (k 6 12 0x42c49d434d545669622873349d45aca5f110da999325654d4be8662a63030cdbdac68aa8a93cec58a5e988b2be98aaf))))))
(k 6 14 0x10328e794748e8d740c9155eb2950f24acf48e8bb4746e28a9fa737d6b4236236d1355d4f51d2d8ad27e9ca137d274447076d4753d36ac459a3e515394fd622453ecd)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, true), (130, false), (136, true), (143, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, true), (147, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 0 := hmem (148, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, false), (146, true), (100, false), (128, false), (104, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1.main
