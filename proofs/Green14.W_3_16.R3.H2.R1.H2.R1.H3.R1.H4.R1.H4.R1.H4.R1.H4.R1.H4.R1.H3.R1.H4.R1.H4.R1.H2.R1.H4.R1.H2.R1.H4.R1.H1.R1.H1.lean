import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1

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
    ClosedState 115 238 (0x60000000000000000000000000000, 0x125fff80000000000000000000000000000) := by
  exact (br 109
(br 142
(br 108
(br 135 (k 6 10 0xa54ba2e2969acb12e4393e47c944f57f496323fa6a93b5445d275f93f2f172588c14391e4b99707) (br 165 (k 6 11 0x13b534bd5a89f1bd3f8c94d2f56f4bc7727c8764c1c2f49f4391e2de9fc65252d56f1f047a5e7eb3a9e43a3ebf) (br 140 (br 143 (k 4 7 0xb98a337906b71368f3069490e9f286bf) (br 95 (k 4 8 0x60a63434cc3e97248cfd6f59c659826aa4b27) (k 7 15 0x25c3f1bc4fd6ecfb1e7f24a65a9c870bd529565194e8f5bc17c2f0a54b9263f09b5b9bc670a55b9fc246f298942a1a9c4da3e7e30ed7ced9f5dd4351c874f841b0f3b51c9fbf94750edf0720ead859e8692add0724aa79fadf27))) (k 6 12 0x43c1ca74bd352fc46c5c60893a87072fd3547c5d97e60cf54217ec11754d9885a9822dd2e5f9f64a1425893abf29c9f13e5ac1d7341))))
(br 132
(br 110 (k 6 13 0x11749d1f1765c8b5314cf9da3e2937d5064f0716a5c99e648c5325973917e62a0e8f09f1bc771fc8723e0e5395e67a8c2fe8662a4f1b2a24099325) (k 7 13 0x47c8fc950d23e678b71439fa9eb7c1c5bc7c9ea4acf5a82848f9fa8643c1d475585bc7c15f2547ed25acfd7f4b11f5c86796b46d0752a84cd23683ac4b99e8bda874d17561354b9a49072fccf35e1b4119e284c52e56e56c5fb1e57c9ccf47ca9ad69ccfd96142a0ad45db34c516a6ba0462a44255566296ac91ae438d78f88720cab4fae60e2a2b9325aa2dccf35c5cc1e4b19))
(br 100
(br 83 (k 7 15 0xfe4b87f25c3ead4913887149c6326c6a25c4b9c47e2ec3f9ec920e28361c6f52ca62d47b2e87f5a49b244cf074cc2ad2250d5149d293e90e45c9f4db2c45cbb5ae9ea38a1c5e7e9788717c912d59ea3) (br 95 (k 5 8 0x5589d5293e4bb2d1b1254364e8ca2ad504d509764a92e5894ac1) (br 103 (k 6 12 0xbd1625589d5e8cb1ed1b3056a91116464dd8ba662256aa50b52152e25d424e93e4945d08ec1215566297a7d14a5893e5597acd12e9292522d464e93e87) (k 7 15 0x28689cfc8da8689d3ca694610aab28c87929ab0f12587c9c1ed6a5d8da2447d2785751d1763d7f2f8ab1f4de28ca52ed7f3f849d413e94a4a8c6628a0d4d474daad4d878531bc25d73a79fc519771f1364b9470f43c1d2f19620c971bd4b37426ca3a087f28e4a5aaaca58b5558fc5a9445ad345d8a6878388aced299785ca1e3e9f))))
(br 140
(br 96
(br 177 (k 5 10 0x25c50d7e9fadf172bd47094afc52a52af5aaf72719692c3c26c932ee7e47a1f07) (br 67 (k 6 14 0x11703dc3d272a6a5c7e6645a2e23c7b2dd29a0d848bb2c4cd418793b8b9976b22f392baa0a2f0724f25) (br 56 (k 7 14 0x51c66d456522e92e8451ecaa192db0a92aee245ea2ec1a04a89250e7424e4ea9e9449d95dc6983336a251e7b41125b4b07291271f6ba9d93b49d3d4fd532535d5a9614e68233d294ee6650d3d4fc40a535150499a4ea3d762e45d2792f444a56a4a6ba50c87d4494d762e4f5294e68226ca392e9420f6b6c5a35a95159547585438b97b2d50fa0894b06b55a6ba50d6b99a4b8f) (br 45 (k 6 15 0x13f27e9ca875d277172534122e87c9424ad71bc8f2dd3345e7e4cd3f679335f88f2fc7335e3e4961fbb14a6b97222d175060e6a93bb085f35d3ba190f45e4bd113b83996a18b5b0a4b8f) (k 6 9 0x1aaa1a73171465ad235d2b294ad494d04669726b92e4d96f2508f5293649d5e2d52e24ca5a1e6ba6c5a9ba92a5c8a12e57ad57b15f0f4cc338f)))))
(br 72 (k 5 9 0x25d9d215615091747ed6cb0a19c59d21542b0adc248b5ce8bd334e24297307) (br 68 (k 6 10 0xa7839966aa4a71146811ba5fd442ae0ea197e65cc41260e32ec2a188bb2e7232d1e429462d5aaa1) (br 64 (k 6 11 0x6aa945596a53c1d411765597f510ab83d84839965bcc4dd021ce47b584975b84595e5aa947b25d9625c5aaf2a56a88ba833d27b7914687d460e2d58aa1) (br 60 (k 5 10 0x374b72ca7116f3150428c8f0d485354ea2dc529c48523ca335461bc8692f58aa1) (k 7 12 0x2acdd1ba5fd444a8fb414c45d5965d56e1a4752ba468c52d712ce9260e19a62a34b49d435b0850d9643e0ea5428651d44291e45a0ea51632556e51ad43492ac508758e7abd9c8af3348b2d45ac1c83cfca39ec5796a976aa84428b6329ba35465a956a117b5aeacb5842f686b0adc1d56a5e90a478bd51ce40fa752556a1353d024cd5ec1c5aa0e3d8b54bb554271))))))
(br 96 (br 148 (k 5 9 0x5b93662a4eb524e972a231a864cd8a93afc1aeb5629514d93d5251f93c3c506932d) (br 156 (k 5 8 0xe2b1a9ab515edd133a5ad2bf2d223f17bd8629c4b2d8d4d5acb458933a8a2b41) (br 164 (k 5 9 0x534a6dacc1d3d5d0f7250b543cc229b31494953756249d359ea2b41) (br 68 (k 5 11 0x33d33087b4b4ac88f21a5424cd17c49730f1ae57972b4ad4c494bb4972bf) (br 92 (k 4 4 0x2bc5ab5c9aa4ebf17eb7) (k 6 15 0x5098a1ca7a58d2cdd4b49ed045097e96a835111b50ccb254dd9eadab0a4a286128728a963414b4b1934a8a865b9652526a46936dd1bac598d641cd6528525314dd16e33cab628eab2da66279)))))) (br 148 (k 5 8 0x2d49397255d049725ea898aa0afc5893693c3ca4a2613f5f96b4347d732d) (k 7 14 0x879e4374c53cda4878bf43cdd9290fa6d2421e65314dd928ba389a4969565f9bb3915e8ba4e5f94b4c4bf5a8c5237312fdba32e1e46d4326cb716a6ece682b917e43cbf98a242269a2dd7291051a365bce49cd854d969565f9ba20e79565495368241e1e09f9695687a8243cf7074bc5fc6c8bb2cb99065597ea5adc25f172d65a5fa826ece572a1)))))))
(br 134
(br 151 (k 6 10 0x52d0f5890f44ad3314e45b85fc9cb7608c14cca44688d44ebe29d0f41cbf4e5319398ac90bf29e26d9) (br 160 (k 5 12 0x2d4c98fa66a392e55c2487cc42ed3e378fe4259e4c525a795e5fa66948c126529465af3b) (br 148 (k 6 11 0x2324659f471b2848c12fcd9aa99230f433563235460d0e5b27089a62b55ad336087b27d9649d19545aa4c53392c3c3f8a6b46c3ad4a6d764e2fd4b326131f) (k 6 15 0x1314b41aa5ac26aa6c9926e8d58ca5b2715f93d5c4b51967d1d4b24a58aa29c982494916ca2a3764e272c9564d58c8c94665a52d4d98c1c98a32d7))))
(br 132
(br 148
(k 6 13 0x14a3497d1b54d29b695894d6aafc15b535526c962bf9e865afe624f5734102556e4c9974b16198d542556e49d97419e84096295282aacc4aac969ab506594731aea4a36a86a6b24cd)
(br 139 (br 110 (k 6 12 0x1a47b0975485aaa51f40943411d46794e6698a5ca6421c9729d9642b248d093a954d18ac9988479329dd067b1b2728fab307) (br 140 (k 5 11 0x595894d5419e99b435844fd4398a763263f0727b39135468b52a48db699ad5) (k 7 15 0xb93153d11a9a8a52357e6ad5413aa1aa8d6a6a5285d99aa5be926a125cab13565afc6c927b0a6a4c9f67a284ab2fd72152b516e83996a11046b9b26799a659344091a509648da0e6511a5099a6c88d284d9b09f452ae6634110747cbca86aa41d722fd8a29b0746d554e42b8d2b4b2e62c9))) (br 143 (k 0 0 0x0) (br 160 (k 6 11 0xa69bb271494f4cf93c1c83a9f434c53305fc6e7a99a8641ccb24e9fc6e633520e335399f8c6a733f3666b1913119335839af15) (br 163 (k 5 10 0x6054298cd5598cc1c4e5318cb5c6794e2c66a5b9af1b26b27) (br 166 (k 5 9 0x92a268aa63072fca8cfcaac9c326be50a7a494a14569698aab35) (k 7 15 0x4644c59258c94272c9354b18d85c592811c581354b1928a5a32c92c663072bc8caaeb7089b567ebf192235253353d8c9256ec9c8dabe99a2a17ea724a5f9966aa87971314f57e8ca2ab72be8ad5c92a268a9318cb5e7e52c98ad5552e264aab1b13164c4d152b69da92a19a1235424fe6319838839aeaac969e16250a7a98afc9285460ea12e5255c6aa98b264f35)))))))
(br 140
(br 139
(br 106 (k 6 9 0x11f0749d3b1525a94a284c151847b0536d717260a8a9387f4de76b716d4f52d52afc529362fe7697) (br 160 (k 6 13 0x4789aafccf57d1fa1943bab04ae9724c53b49e86b713643a4ea19435c99acb19a33daf2516350d3d989256ba8a9dc1cb6afaae9bb39) (br 178 (k 6 9 0x9d88f47e86c127635c8fa6cb9a1adc5c8b9a1aea50ed6cb1374ed825c9b3071515288f97eb9409b2295824ca6b39) (br 70 (k 6 11 0x44c61e26939594d583612dc939ae8fa6e9da62a291f9ad0ca2945448c926460cd71a4d4c9629b2a8c1c4498ac6aa325) (k 7 15 0x21f472c260a6287cd57124b29050922c89833d314d920e92d657ab8866a84b936466a666a50d25948a1364c9245914c5715642f542b8a6450b2298cd52934e242f58265a0e41c6ece525348b5304812946baf4f777)))))
(br 148
(k 7 14 0x12da3c3d1f0cd2f6a62d4ae23e822d4b92ecf644cbd4b4cd658d74ed460adaf6a6c11ec2f5834127d6f6112d9b99a4fdae67937a39332dc852644f56aa0a66c1939275ae3f432c619a9f5067eb3abe33c692dd4119e9fc9e8e286b3a7f274c63f1b182a8a82a290f4dd2747caf668c1183795ad419e8a1cccb596b544b860b5ccd5167e16ea1ab2d7334ad9128acee6f25)
(br 160 (br 157 (k 6 8 0x1434956f3722aa8a8a4e67ed7272cf1aa495395b8dda1c9c439ae25c674f89f378bd4f4fe2349cdb4bd3767e244d74c59f07) (br 108 (k 0 0 0x0) (k 7 15 0x1430b2b04b54697a1f54a3488d294bd2a4e25f55d2f4395e53d5086a9f469174bd5c8394f532d71258799e2c36d8fb343349eaf582508bd3486eb04a146965455933103eb55393096141ccd37454e349a106cb45))) (br 163 (k 7 14 0x354ac9922dc9f2bdaab51843556a7d273871aa64dac6795e4fa9d3316a99a1e6c91335c6b99e53ced333882f53235caf53de42dd1f4ca72366c258ee36b1b2b889950f035d4cd425b5494dc2658d2d59e87a67132e44fdae87d8caea66cd19e99ced822d4a716b072dc648fac150e6335) (br 154 (br 152 (k 5 10 0x161baa36a1d742f489364c13256b7913f839ae87a3f6b26e87a3e8b0b5cfe0e5f9ae41e6ea7) (br 96 (k 6 12 0x27689cdccd132aea4a17a9ead49ec949b88a994ce7ed7125265336b96ecf1394fe4a2e513ae86db58d744cb95ac1c5a9534f64a41e7e41d259b88799c3c62451265af1f) (k 7 12 0xd51ba9916e4c9aab9286bca3e62b24d90a9224b0a65ae21ed7b195b4cd378995f2673f286b0a4b379d9b2710d52f435d372dd7a99bc88da723360f795397720ed8ab6b0cfd5f2a70f47ed644cb188d5dd75aca277109f2353238e06ba1af3f43e66a1))) (k 7 12 0xa71aa92932999794cd25578b753c9caca4ecf182678aaa8a92a2a99aa2d5237599fb5c9ea8a93a720bdaf99e4fd943065a5eb243fa7e4fb556a2cacf4fc6494a9f539592e2ac9aa81604649c46ab064b0713e5791b28b4313f075a8b5c38b741d4e5c5593264b37))))))
(br 148
(br 146 (k 7 15 0x13d11e4f94e5ba3e1625eababf0ad4fc3cb55ccc443e62af10f5c95f450de254bd30499262b92a56a11547aa4b116ac15f8629830f27ea0c6d2ed727eaf8d78acec2a4c54d55f5f92e55843d5cd725e1f1303cb14a91374f95eb911e579aec187b348f94d2f6265c8cf29d9ac9) (k 6 13 0x2ae6289b9935597a9267a7f3b0a95fa1ed717e4b9935922e6782a56e2a75b41574d93057e17ba0abb575852f878a94b9933121e5794e3165e679af13))
(br 163
(k 0 0 0x0)
(br 150
(k 7 12 0x4ecc113dacd04ac9aaa989397b49d439db068297c94a09135655324e5c99a35a3ea1a5f4192b25492caac992a991750e8228aadaab712f464cec2c5898bd65530b18b992a4d34a7864ac2b4ab73f53d278bd064b31)
(br 152
(br 146 (br 151 (k 5 8 0x2e5132bc46aaa6eb122e5a162592a6d442e59315) (br 157 (k 5 10 0xd927e6093e6797ec93749fa9e83d0416b9a8d7a0cfd7733e0e28307a7d2c6b97ea795f37) (br 160 (k 6 12 0xa4ab2b4b4ac6ac44e962c9304d917b7956c8a869bcab2b485f95ad73356220e87a3e9b3359263465c549d2c4c95c8c9535b317) (br 166 (k 4 9 0x10f52d3754912b1524898b18bb24d9) (br 169 (k 4 6 0x5ecfccf1ba374c99b95d49ccfaac7c83a4f13) (k 7 15 0xd21365cb748fcdd0f58dc4bd14b5a95dd2ad26e87b5e91f49cb1a9293a9f0f21ea1a374b15e5c983b4cdd6213e588bd1a87e248a64fcf70714e4e93e3b9125c936a309f4d89f5ca26cb649770bfbbb246355b546eedca9264a3464eb44488d54a9264ac5820b758ae49b44db33510728eee3d8c14690f58841e969ba4e5dd89a7e0c879bb5156e6b59)))))) (k 7 12 0x6ea1e46d955954c60a6f3b1491bab9a185fae56f410c5376b2a486e9d4692957244cd44d4ad5fa1e6e9170bd376ae5185eb2d6526e8fa96b5dee1f4110f3762f3360aa48b90f9a8bd26ca517eb9a0b642fd4e172aea9e5e41e764dd0f0a5679a460a352f8b8874d4a526cb9a0860c5e66c9))
(br 108 (k 5 9 0x4d45c9373b44c22a60afd0f2d5721554dcc583ced3657d5543e2725) (k 7 13 0x1592b24692ed725e99cec9da26282bf6bce46ea769cd24565ae53d275b5595799a334dd2b57221e5ab5ccd16eb98b94f1ae5c99b1b19ea7c1d159da5e5645cae2bd355530dd2d57257d042e57a3a8b92ac974c952374b958cd673251074be4a16d83946a19555454347e4e5c99a97c968250427ca76697221e87162b933683259a83160e21e4e27d7289c9672c9))))))))))
(br 106
(br 142
(br 104
(br 135 (k 6 9 0x8b9c4a89fc4c97264c9ca1a5ea3a4f5927a8faa247e4f29050accaf32d9e15e439542b2546355a2f19) (br 100 (k 6 12 0x1250ff070b144e2e49c7d2f0f2588b583a2e23221c9b49ebeb9d9d9f16b4b8f9152ce5eb723226c83a5a7f27f195584a9633f12b4d4556edf) (br 140 (k 7 14 0x2ec294755c9322dcb3508af2e4b72ed2a2e4f34510e2e8f212eb72bcbb4a85bc9cdf4feb27f05b996ab4a8ba359063c86f67d4520c79a59b4508d63c883284ab9eab2a5ccc60d99504811ae7a2753d564f2b528e4fccf25267adc9321dae2dccf8f894e957921c9d8b8b9204af2649d2d4cf2cdbea328e8ba0e4d9bf13) (br 150 (k 6 15 0x4ac1d2b44c52572b8949bcac2a0949449795855b296c1d265228c7f9cab2970cf16eaba4ab29c9e4830f212b49348b24495144c9baca72a12262c489a4ab2a0a52b5) (k 6 11 0xf250adc9b10d9c932a4893adc5bb3d1741d5625428dbe9399e83aacf241d06524991453c932ab4bd04604ad9e67a4a4b726d4652479588588f251adc5b92e6316e6ba6e96b5)))))
(br 140
(br 96 (br 91 (k 6 12 0x3649fa8cbbaa6324ab2fe4ea3a7f3323e83dac5192a1cd399e8ab5fc5c4ac944b8da99b7c284f25f8a132546b5) (k 7 13 0xb524ebf26ca31164db5c6b8b36f95e4ccdf438df294b510e4dabca32ecdf471266f9ec5f85aa4dbe37d273dcec2e4cd21dbe37ca157a4e226929561e5faac09bd299243a76975193b2edae2adbe21cab5fc5c9283ea8c9719aa10633eaaca52d8a52bf1e2d499a94e228d074950e2adbecf)) (br 80 (k 7 15 0x41cbf43d2b23e87844af4a52acc92cef241d0f49f2a112bd294c92e70e992dc5796e43cd952855a94f647d2743d665d5434e59ead90f5d4d90fa379b3399f90f5144199635b660f410b93ca7a32cb95f8cb2e5461270758626b50ab25566b4ab69f9123d94767ccc5f99e21c9b6599a649562ce97295075c90733d7a2e4ab2548719ea32fd6f17) (br 108 (k 6 11 0x4f5295248fa4e2b71722d339ea4a52d535a5a156e6a8127a5185b93a972cd7e10826d7281224c92746209b40ae49d2948213eb926c9d324e3510b1a4ea8c1d8556e7a2dd1fa588fadd462cd7f41) (br 100 (k 6 12 0x2ce87335131674399a27cdf2fca3510c2848bb2fcb7a89c44a4a8a524c96a71c08711649aa4871134b52746221ccd30d045193a5b96aad8bf44e7e2d60e81) (br 92 (br 160 (k 6 12 0x81094b1a97bb91f59d399fab66360e4d2e61488728c952652e358614a4751ac424d4a51ac8228ee459a0ebd21349) (k 7 12 0xb724ca597e971ac448ea22f69948bbb42c9acca3c1d5b3085bacca3c1d5b208615f53528d8422f699e91256d59c68b4ab689636c22258de09172b761d08a3a258d4f72281102da8d622f674f55952c37c9340a8d2e45e1e4ed17698439264fa5c89266a5104439446b5f9432cdb510e4a946971ac359055751)) (k 6 12 0x2fc7114a812d4b5afa4b895a394a10e28994419f428a541452a31a09262cc5d966951568912a655c41569557d44c227c9326cbb2944392ab31a63292eaf226b53884faec930f2b52f50299))))))
(br 132
(k 7 11 0x5054b27f1f41c5b9569dcac45ec283e14b09a65588fd7d7e5a907b4de44a99aac97e2e5565ad241af4b5a8b13657e2fcdf41d276491f33d3b49d0769c341e56129265435695f96a8916e0cba56457d16e679aea7da57e2dc1c48958b4248ac34b5a883e45a12bf51584afa0f730b19fa9e83da59247d2724e66c1da725)
(br 108
(br 135 (k 5 12 0x6592d44a8a245aa850d2e499a6b79032cf6a286dc469a6b6914222e7f34d734124f29) (br 160 (k 6 12 0x16a5fb2d5b20e41f0ab917e45d075c8b932db45f9074ac93a2e5fcf5855c9074ad0641eb647d17b6a842e63e5fd2417f9128cfa2c8bf5c91fa5ab325) (k 7 13 0xbf16e2c57e6528a27ebfac88b266927921a60a92436a2acdf457d7e868bfaca92a122e459a6ab16e4f87d524b95fad416abf5b90eb387d4ba9ea393d59d5b1a74f2d52944e2e1772f83da42529c982a8d7d7d167699294216e5fa0f5f5a61ac916a5250d21e5ea7a8e2d6b74bd478f8d316eb55660f4b)))
(br 100 (br 164 (k 6 13 0x2d53b4b5250cd6ed1352d3ea3c7c8fcfc2d60f2f49c29697d0d67435560fea296b434353e51b7ca1a6a93afc4aa1a12a2a8ca912e4452764a1734347c8fc950d6f96ab7) (k 7 13 0x86ac4c11623347d269431f53abc85fac4615e61b4128489b426344a99a41d4379a0a4ab92d259982ad85893426985792748396660907b5a84b3cb6836124a4ad0d2f325a0d649288fdb438af25cc968241d9d50ac3512868fa2637cbf43d2786850ebedf16f1f4bca19a6b4a83170fe69c3e4b29)) (br 78 (k 0 0 0x0) (br 148 (br 96 (k 5 10 0x5a48924aa497244ad45043d5a4b55baa293afd0f2272d) (br 76 (k 3 4 0x10f1729291ed3) (br 68 (k 3 7 0x48ad23fa4ebf43d2d) (k 7 15 0x710e2791565943c8784b9164d9c56b0d0daa2a6687951b4a5a9516a5a4d343d2d2d4e250d1f525254f5b14e569a086f95ed32fcab43d62494a5526a2b90cf1b4ca2dc9b4a95112e9ed059112e792d4511415b9b47b4b495a276921f5b22e87c557291)))) (k 7 15 0xb54b457d7e69a5a8117b2d5a635e9696a8499d44a8a2a17f7952d6d8fab692d042dd6a2d4a35fad29688aae44d1f42f6b726d729cdb4335727131aa8a545b95b9a95b5b495ac8954c8a15ccf446d279ea2a2692b4921e55c94a8c3682c112a4c855d261a2830d2545157e69ae672b1))))))))
(br 151
(k 7 13 0x9bce444e72948acaba89ae5b361252ad1139c95a2c29cae5136ccf49d97264a2687b449d972668968fab923e89d25923250f2e4a496aaf44da22e469a862c5435468aacb353b1a71394847d7e8396eb944db32551c9396e20e9da4e5bd259232464b36824ed591523f96269a8f131523e93243e672794843cc993a2729505a223c8724a4caacd341cb543c5fa3f1327db30d)
(br 139
(br 132
(br 140 (k 6 10 0x5557d2269d504a0a7f6d4dc9faeab6ce4275a238aa22736d2758da0d1444d7540b42c8a83352a2cd) (br 104 (k 4 9 0x47d4335e6f454a455c556526ebaacf55) (br 92 (k 6 12 0x1414d51526eb3a0e89df44e5079bad2b0a8247d8344eaa585555055b5d1ae8f9435545be451f5f8d747d07c1915b391f41eba2fd8359d1f41c9a2b644a2a8fafd6741cfb6d0d35566a8aa82cd) (k 7 13 0x5445a9a7612c43896750ec34126e9ca4e545154a53949ec289a0f910e244afab586f5acb7b0e14bead2b0de4649024888116ab0a9aa086291568c926941604b2244ca244c93e8a8ab49aa0434ca549d7e912d51355))))
(br 138 (k 6 14 0x26e5fa6b4f9c8d164ae5613642cf4f4f5722773d52d0423eb95fd8d290bf9c90f68a52d712594adacd) (br 148 (k 5 10 0x44c504c121e4e4fd5b33e8b3d24f2d182bd12d4f582b8a82cd1353259a43dae4d62725) (br 150 (k 6 12 0x1922e58267ce4cd1672fe765546b27aa147d72b18509833d28cbf6ba4e2e4a55c49f94a83b24584aa2f5023591aa119ed114ac189852a855133cc16242e542516a260c1d2566c6466b2341) (br 140 (br 102 (k 6 11 0xd6d0a8eb49279e9471726497f89a28aaa110733cd6b99375c68f5114a67d044ed1f49eaaa0aa29ea4ac1) (br 137 (k 7 13 0x9e93f58e6a2e6e24e45c97f3dd09254d722811b24a9524c8555b502324bf364a9388bd18573610bf4e8b9be91a4dd39113355e8cf2953519f719ea8467b441463a9b37d654fa168ba268da4d4a54697ac1) (k 7 14 0x16e60a8c9f2f53d59c51535556eab397e4e85fccd37143459e8a34f4bfb6a94b397e5ed8cb388fe0d9159eda5e9512a268b1a8facb459e99159cbdb1ae456cc19e97256c97438c15dd5bb3a1e678a52e57f271694fccf3067a2773f5dccf30546286a53049d2857ed7))) (k 5 11 0xc12c57e9b9a6689933924e9da26d93344ed2735f06182b935d3b5f99a3667b41))))))
(br 157
(br 148 (br 147 (k 4 5 0xd34b4a088768c651b26e67a1b09) (br 155 (k 5 10 0x524d1151305be4f56aa092d68c64346d2a5a2b2544c16f554d525568d149561ae9412c59b09) (k 7 14 0x13e4959f19162bf11b44d094570e13d5b9f4b3d3955439156b95b2b667c651328315ab864c951519b435245ec66ee52425d57609a2b0a8319426cedf068e259f25cd98c866c664a1aebfc954959e363254b506124b4506126695ebf0b71fd7e8cb5e1b3f056ccf9697a5fc5f5799adf4fe3286886a7b194b5af47))) (br 132 (k 5 10 0x1194947d50c1126cafcc99284d912d6a757d8ca04495025f4cd8c9842e52b49d66a1ac551) (br 108 (k 2 2 0x45499) (k 7 15 0xc94ce9256a7b154b48999a4497e2244d5953d5c9922bcbd93e9c89d13a615ac99c0969bc94956c3ccdd13d8b7cbc9125e867ab6df5e67a4ead533508bb2d46f96a92a66b917244aa4c9179734456f89d5a932a14085fcccb5494509524c8a13256a4fed692a744959aa2ab37919e83d96c219e9f97eb507233d5b9eaca8ab7c44c94ababe35a8f331be2dd474e66692f04b2d858319))))
(br 160
(br 148 (k 6 13 0x1dc8751d3713e545434659e4652d5ba8ed71726685cb35bd2f6334527b2709a2eb5d3354daa82fd4b5b93fa9c7cd737cab33d478685d6ab5d3357309) (k 7 15 0xac97266b045cb2493ab24db644de7a304a11424ca345d1424ca744e97ebd5f4acac73d6b89f2db4717eab2daacb3d9a11a5ea856532427542649f4c68ba6697ab907d30f34735423c8ab2f4cd5c934d9a2c644f55d27b4f5c8acc64c96685bc645fb04cf6bc552d0cd8d86bdb57d3363219a6cc6527aa8b9a492b45451d555b09))
(br 163
(k 7 15 0x2db1b55457cb534d558dd252b545270c1585be1469eb7c995e4b56b86fb36c63366635cb4a72990a52a49967956b513e578cb679af3389899c4cb5af2c0b35913034ba28b6d2c898c9669c6131913366a8b2d182aca4e19b135eae2a89a25ac38b7c55eb2d19e927969139a82d67a36a5ad16068a1a25aa6727232d710f55936939931386961091534cfb0ae2287775a4cfa8d545a95d64b4464c361329)
(br 166
(k 7 13 0x324d92a24dcc9388b244838ad465162a8da4c922513456f2226aa2c693091ae9395754c6fa1c9721f87212accdcd74f8a2c3d275582c4ad929a28689bb46ab0921b275156e5151311360c35151ae5b96a86ac48fa1aaac24d14b59f29)
(br 169
(k 7 14 0x151494d94e52d2ae156c16847127a4f6f2a15844dcd61f92fb14c855c1c22d9e5bb5d452e56a21f59514812b361999994e5b16464b191275892535d15a8c246b90fa28d3ac95789889b4559604c12672d28a60af460b22c0ae2a8b363221e99ab2d72ba999a32724f13869138a84d66e2c5a65aab49b99e6ba4e8fa275d1a70d3361329)
(br 103
(br 148 (k 6 12 0xa92c44d53d87a5a5f9252a4d18cb5c60aa2489621a3195552d2aa35c3daf591a2346334514b5153d87a3f131a24cc89b463327048962bf2d4d392aaa869a309) (k 6 15 0x14214251a7ab52a499494a5ccdae304a112560942d7ac85de96afa3707057abf0721cd7a594b95a7b0f4fe261be99a8499a2c64b115609d58c952b5f9a62c471a48d31a751aa84ca063309))
(br 91 (br 181 (k 5 10 0x13f1099fac7292bc92d149fd5c9f88ccfe522fd4babb5c9e96264c1c426531f) (br 148 (br 193 (k 5 10 0x86afd679fa3e27eaba9658ab66f0911f92a3345037ebf2b56d7e8da6e5cd1b8cb5d27) (br 199 (k 5 8 0x8aae4af0bf9fc2424e9695a36d747c26a58ab4a5d76133727b27) (br 211 (k 5 10 0xdf46d7e96a6e8fb5d6326727135568d1586ba34e1b09) (br 217 (k 5 8 0x2565da36d72368fa6657e7e2fd675666f092334521327) (k 7 13 0x4dd1f35d45213272c6a2a3e939ae7b1ae8fa4e9326ea2a4eab24a8a87b2ad1a26aaac24d749d5a5e8df564d786ddc568d78697a515270cb8691b09af89bc254549d57d714b1254357f3f8495ea2849896bf5552d4651b6ba3e12b5fa96ac963099b8d16555d4cd0993f2c93a3e17ead2f4c621ca32c4f6515271a258c24a2a4e2fe1233af8df4dd2730557bf))))) (k 5 8 0x273272bcd70bbccdaea2c652d1796fa0e6babb1515d5c95a389255252b456a22b56309))) (k 7 14 0x515138c962a8a130710755e3284b7c3354544e32a8c3c4cd4544e1e515096fca49ca5a28a9f6c8bb28a7136425dbe5aa666ca84899ae810acadac15cd9a89a8ab88df4ccd950aae3252d7544c4dd7e26dae812c483a9699a93510bf92a9295a2a58a32ab8485792e93c3d37109465139b90e93afc8ca2a6688784a8adf10e4252e5790944e6e4ce1e2ce3e22c9b6ba7e535f)))))))))))
(br 103
(br 151
(br 138
(br 104 (k 5 7 0x1ba94abd0f19294cc44c5929ca531d1ba6498b13) (br 100 (k 6 15 0x434c54742daa196e549c46fb14a13752229cdd53d172a2a1a0e60c94df6692537e261be715550d52cc4509baa186ecc498c959a4c54b41226ab94b39) (k 6 13 0x8787a32a4a62d64a12fd552625799b4121e992af392aaa5a8244d1d87a5a6982957ea95050f4b52234d3329)))
(br 142 (br 104 (k 7 12 0x28d454cc1f56e2dca344cb129459a1ebec9098a72b741ca751e96b511ba4ab250d1f94a732d24e46838a8c7f6c533a8a7298b74545494c71619252aaf363d848aaca528ca72bd9624a8d57cc550e970f) (br 100 (k 7 13 0x12b44c64522d09975355fb0982a8c943e90e66943609630d10e228a63090d3754e13253a944d1e513a78b7315be112912956a244874a53f44e4b490d32c4dd8698aa48a58f8d389ce44ed47196546768d96ca4a8ea7904aea9e8deb4a7caed237d2545ca76e86ee1c6eaa3255754f24aaea9f6916e9a96ca793f92a8c52ad696096cb24c7b18aab16aaed2e1f31) (k 6 11 0x14b0c55594247d475a9495661e0b648b4cab2fcdd1570f58cc4990b729d475a8c557d7e49e1e46cdf69a5a34d3329))) (br 148 (k 7 12 0x155504d352d0f14e8ba3ecd21e8710f3b9a65396eaf4ec439a634d4e34e2f130bf2c4c92a54334d4a2dcc550cd3326620a752b2c7b4ecab1a6af9390f4b4bb8ff5f14e358f727314d38992d20d4143c8934c69ac49924e69b259b0d) (br 150 (k 4 6 0x292c90a519b4164c3492b4539) (br 134 (k 7 12 0x66d04a0892c3cdd2b34158cc489a761fcd352850aa4711fcd36683e90e4ad9b0f374b298b69989331f5311124e962a551d1f9c846d25548fe69b3469cec69a87312de82c91921930f5a6620b752d153b4c682d1) (k 7 14 0x33426ab144844d6335a4887a26b1ac959504bd0af9ab66ac96eb154cc452e3e29c55c5c5ad9748c1d511231f21e622d73156466d15554fe9220eb7cc487525339d89890f972a299d553f938a8d551f314658cd55a773189b2453592546b2a0864aad3b9390f2c62616eb121e5ba655ed1))))))
(br 139
(br 132
(br 140 (k 6 11 0xa34f4bf314c92a69f95b4fd594d6d62fca0a6b3d28eae476c2cb1922751d2833d44d6a2aca962c1c14f574e6765b4a755839a4f3d2fd96b716edf) (br 160 (br 143 (k 2 2 0x16ecb) (br 131 (k 4 9 0x1a73d1977559c6b325592c4dd) (br 110 (k 3 3 0x65afc659bf3d) (k 6 15 0x2aeaec6cdf17ecb53414e9dd5d478d9bea696f54c7365cf45bb22659be9cd9c8da736d17e5689928494ab67b6113d8d9bea6ac35b29a668a6a9d9156c4c8ca50b2e7b5516d8d93d65a734f)))) (k 7 14 0x27b4d0b749cc59ea27294d55916e6294a9a91347d1abf1a217e5ba84c5346aac916e6fa36aaa9e83a3e41cdf898ab5ac8b46f2246d3bc390747efa4f50747c8dcc6d2d311a49d4a44cbf64ab224e62cf4cd2fd1f8ead2dd)))
(br 138
(k 6 12 0x1353145b91a62d646954452aa499071284a1a36bf1e4cd988dd3163a1c49552b246bce443cd398932648cd35e4b2923a529aed1)
(br 140 (br 107 (k 5 9 0xb52f45392651b04b70b7305063797f3b0b0b04b741d259d96c9297e6b2da53a4a8b) (br 102 (k 5 10 0xa14c60ebd4942848f5eb7c51aacc512551942bf0f6c5ad629cbf9d91629d1349556c1) (br 82 (k 7 13 0x13b2eeaca2662c3057ec192b772635917eaca7b27abb2c276594d51faba3ab7050dd59632d3b388a3479324d51f5b8cb56cab49d314ed83431134f495658ba388952fd1e1646f4d51f519134f5824d56f390a13067a13365ab7771cc9a9133b5192a28b3b51c9da8b5356e2707) (br 137 (k 7 15 0x16b0717a5598a5fa8c8f1563db0454993252761d8d6df27651d274fd96474c9839334fdbe4ee4a911824991e5f8c1558cb37d07495224b16a6487b5ad824d4c99c8993264a4fdbe13260d84df17a8e9930725325489549d95b51d5383a4a3253549d3351e726f9476597c9ca4a37c9dc9522691825f8bf1d93941cdf2d8d112ec13d85ececd64cd271464bd1d9673) (k 7 13 0x1411835914767196a1982bf0c15ea533d2ce5f83c8d3595d567196bfbb8b7a66a3aac8b27a5fb2c9997f8b56cbe61c975d434491518d3672a299cf44954360afe764f49dab665992a31ac9511665afce71d13960a4a2ac9eab2cb30435a641ecab6093212c9965d845fc952327))))) (br 148 (k 6 12 0x2f47358e44cfa8d591434d592698ab54d5b87a82cd28287b5d130d147c954953d54527a093d37d25878c569a5b1d) (br 104 (k 5 9 0x91969bb132b254a72aa93287b5c609621e5414e65a5056a28ca52c513649ba4961f1d) (k 7 14 0x5fa1ed733419a6e98ab1ac8b112d2d56958a451228231527aca6a5b935899aeb154cc42847d1c67a9283cd052d10f3c8dd49469b4ac496a26631d0c18ece416251a4435a3e3eb364a062ac6b26e8c55f8ab4ed6989a4462a267d1a151a0ecd065c95075851bb491b968cd1f68232e1e6ec76620952d2bf44e3a7d29672c9))))))
(br 154
(br 148 (br 132 (k 3 5 0x9fa4f3127f251633d) (br 147 (k 0 0 0x0) (br 138 (k 3 5 0x10f37d3f264c9) (br 140 (k 6 10 0x89a8a71046aa5ae5294789a046fcc46b97e9e8afa7ed7aca621568d15e54b159a2b2989f54a2a70f51e26c119a51e26c9) (k 6 15 0x2628d2146b99ab1043dae4399abf5492e2c4af5a9568117e3e9c42a4d366a7689a246996a9905ac3dae9d858aa70f47e262fc732ad9ac108fa775729d9ac9))))) (br 132 (k 5 11 0x83d242bf072dd42a888da8562659bf3d17e83aea6fc645f9a664a3325) (br 140 (k 7 15 0x5a8bd21ec2669c43ca7a66d049ea4a2822888724aca4c9d499cf4613e81cab7a16353d594e263c9937d8ac10e219a5b63c871c58298a2421cb73089da09619885f9f56529582c9149a196e6588b2869da9c5794a9ead465d060e52d5f4cc89a974747e72a1) (k 7 12 0x27aa15a56d1c5494946298243cbf388c518ac13c8acb05495090751d0f44cc4494a15269696a8339147988ce8cab6a846fa37311bedd226cbc950e21e496965fcc4448c2c11132fe635110e5f8f3413e8a8a92dd14b4ee0e8dcc54a134dd49492d059ac9))))
(br 157
(br 142 (br 147 (k 6 11 0x20e609672133d2fd6a2391bbda734116752672324dd83a375f24a25c87287674f5475b8509833d3360f191195ba372d) (br 131 (k 7 12 0x648c95b8c94258a5a6a34b2a22cea5a27494255164d7caf93d5ba86a8d043147f9c91398a832d2a246a1262b7466a7a515751925bd2d2dc4852caaa5296a4b24b7cf8ade24689839f1f99f20dc361c5459252d2cd63049eaf66f544ab2ce89a7b5f52e8e52d694b46fd466319) (br 167 (k 5 12 0xa0a735f1826f9568db2ea3ace6bb149c9476fd44929be98b4c45672a8a6343) (k 7 15 0x62dfd8b50c8994a2bddc4705b4ac7b2ad2e23d9c466cea5a7ab72ce872ea89931b49094c5a6425392c531345ba1a35b9bf314f6964ae5a4cc26767518a3339673d98256d6f3925211a5659c6b5e4c5bf9679cb7c66a7b438cd1c969438cb5c8c91944efe17e9729d9735cba85da5ade4a46457ca5b15466f96fc315b8cabe5bec48cabf9f2336934c5fa267f9c93954509a696d1a3134c6373f)))) (k 7 15 0xa0c35152665393111ac14189f92c6418a5691259dfc62912599df0e438b721eee3344955b69992a0c2515ab8abc6425e3313426cedf0cd35caf92ab6958afc953124ab0acf4b5061249549324b3aa34134e1a6f49f17e3059b2551460c363296cfc969432379b21b61182529a38919aa5a2686ddc8d9be691be9f8c8d337d1b4e61347155aba862b660d5d438c9498da1327))
(br 160
(br 142
(br 100 (k 7 15 0x792b291122694244a8f25f9f453b3446e8e37d394954b8fa0e87a1c8f895a373f43d0747eee4b20e8f97c83a1e9f9cc25cafaee65add678f93350e1e46c7307d63d095b92e7e50d1f83e2c41e86a994341e8e41d478d9319fa576310757d15469532ac631fe864e525a88df265a74f13a39a525293950d07b385998287ac8c15884baa6cb46cc15f8f23059b27) (br 132 (k 5 8 0x2d49e93a41d3952a84658a35a97edd3342d60e6fac22969a9114d86a92b1) (br 104 (br 88 (k 4 6 0x2b34328f2723457adc2de72a5) (br 60 (k 5 10 0x1d4a311949ca14caccab12e55a2a3aadcb5132609a48d) (br 67 (k 4 8 0x28c496323fa4eaf29c5091a4ba5ab7272b3) (br 81 (k 5 7 0x374972d43053252c647f1564b96a52adc3989d6ba9e8d) (k 6 15 0x9cc65294555150c2323fb2c6749438b04df26493579565ec4bb2c4bce56e5aa546ba8ea98af29cab2d52a5b88251c952dc9f3d))))) (k 7 12 0x92d65491e44f4b15baa22855f24a8dadd4327a92c9e9227a59525314949ea4aa48f295ac84b956b70fa8d4cb0486a4b3907d2556e51d1fa1aa29390d4c52558ca45b9075287d2556a5e887157833351a14a60a8d3d14a60a1c60a54cd4c8a5272bd37ccd27ac13c8a1b04b732cdf263072fb254898d2b74327ccb26293c1cbe8579af4ba3ce54319))))
(k 7 15 0x4fd2b49552a18ff0d4551b16e43e4a8a8bf2bb4b59e32d72868d8bd574cd434d321b199f93fb39251971934e1e197198fa8f312366f996232d71a73107d64b364b4517dbaaba5e95f9eace2877b6459b2715d234653347d98aaa13493ab47d9e8b12fccd4f61b09))
(br 163
(br 142 (br 132 (k 6 10 0x1a77b22d5b52ca5add2b058abd4f21d7595a7edf2be699ba3767a1a73da5c6c8c96e69aa2588afa32a12c2912c67a52c9ea2e3f07) (br 140 (k 7 13 0x508da912bc872a28faba1974b2ae6621cc914e57957332d65693b0460adc3455e39aee4accb1934bb0b7c3055b9e833b2c60d6e262d4d137c55b3733a5ce45de5655ab6544c6a4f5dac836ded5b6696f9ed0c2d4df60b122b71359d4b9c8cd5668652e62196b4a7298de67b07) (k 7 13 0xb49ba9fcad271ba62942b3cb45096339273511be8396e1f4cb434dd29689b15922354321d12488b72c5433116230aa250e624492218ad352d0f4cca4286be4c4c54f6960cb62cc5299684698b311bf2987b049caa2544a4a0ea1a529cd7d92167a4d354b29359287314a4aca52c116a51ce65a0af5e5334e4c92cea271235276e92737d4341e1ed1))) (k 6 10 0x66b2424f6155d82294af659bf0f4b423582b08a1d65ae34551a28cd4f5459896111b60b353d938aeaab1b304306ba65d8627190b727b1b4e56a44d0d4c59229c5698a9cc4da709))
(br 166
(br 148 (k 7 14 0x59d8715f50d924c6aaa58b759d6a59da71f1094c4cd8fa67570335935f16392a7b4b162a8b4e3a57925a294b57e133f2862c5095f943aab5c5fa3a4757d649a7272b24c6a24c51d62899c364e4ccdf28a98b8a57cd3b5afa34eb3252266bc5552295590de4091334efaacc951d58886d7d31544d33152764c3c1a34347e3b2d) (k 6 11 0x12d0cd29513256bbcfe92c95445bca72dd672a7071a74f6494f4e54958cc43249ed2539af8c92274915fa4d65314e65a2be9fac2c956539a5b44162bf27ec9af94569933b493f4ce9709))
(br 148
(br 147 (k 6 12 0x29d5760957658c92fd2d34e72a1c34a9ab2a4a5a98a7e4f49e90ecbab8ab56c9eb2e8627acb1ecab5b95f8dc6446d7e649a709) (br 135 (k 7 15 0xa914e45afec9abe298f6434c92c4a5a7e98c96d6c10a5aa6d399c531ee4a28a2c5ae66c96d69913f8c931a89526285498258b5c8f96b47f0e87232a792a8c588b5902d9afaa926266b0469ac64aad2ee4f6c6ac99a4f54b27aa8d646bd153192d5c96a7a9994b98931a289724c9f61ca78994a2ce53d2d1f4ce3adf08fc4eee15f7763cced391db38a94654e096b1cc6aecb) (br 143 (k 7 13 0x13d2551313144ccb92a3a4f5394fe1258afc8999a4951332e12609134c49e91a56c25435a85ba86b58ed2c52c5f294878e9253150d8491d9895f50d9a52d5f89b246fa72a1a3692b4c37ccb8ecb42a34337e3a37cd15468a32e6319) (br 159 (br 132 (k 6 11 0x9129e7a98ad465aee546d61af2556d675841966929561c89633d1970dafafc52ea2ad952091a5c958a95a1a29666c96bec9) (k 7 15 0x4553da597754e333111934e6258abc5f891b194b46ce65791b12f8b2bf0eb38acaceaf9a665587a5d0c5f96257c9539286af9a71bbb8c5add9f61c8d897770df5baef632bc57a9f1e2bd63a9c742a4d32367308d632bd4e57ece2377758eaecd2562a71d4569624a53cacb5aa74b2ef1b8ca5ad7)) (k 6 13 0x11550d1b10924e2aa9d2ca5aa629660c94d1a192b4c6671903296cd3a5a3695a8619b4354d134ceee44d434cece0af8c99269d2d534ad3343895a868dc75095b9092871954c98a874b4ceaedf)))))
(br 132 (k 7 12 0x9cc1d4f1961a6afd2e731f15f54c6b1ed7b32e3f3d065ddca735c546963d996b79285ac64631466bb14b71fe7216f254f6373f2925a55f59e9e6b8bbc94afc6e7e37e3f2b2361a258c950746e7a162b55ee72236b732c58ce67f2729e49cd747d3f9294f54e7333) (br 140 (br 100 (k 6 10 0x50c5dd53a18bbabf5192a733f0c1929966fa870f10f1f11f9ca8696a4b0704bdd52ac1907b38c15f99b27) (br 80 (k 5 9 0x1c686c114b2ae86b721e29686cb2263495e6ba4e52e3f3919a9ca3e56e86a5a5a9e91f50e6307) (br 104 (k 6 11 0x4cd0f2ef1f2ea5193f43d27306b22bd8b49cd79e959a5d0c166af9fa266b90e287598793d93c9459d439391f50e6296c1c49d3f52d1f5293fbe9712656f39) (k 7 11 0x334c50b36297a5296f5118f2957a5b96a710b5c786fa4f4228cbf29cabbe8df27e5b21eb252d2b1ecab5b94316b394cd4ac11264ad334feb21338f6846f90f596094a892660e45156686566c28389ea0f599293327a87a3e9399b4358493c9437e7a92c1d3291)))) (br 104 (k 7 14 0x5a925a1d244955e5996241ef2a4b74a494b0f25693a660b75192a89a448792b245f553a49932d17d2c5ba87af296943648b70be39a26c9a4d846e933b9907a593d4fd338796196d64aca9260d536491f6e8a4a7e8d0f2bc993433161e3065b3116e314b754d5f6494327e7f49dba56d4b5658354e5b39) (br 100 (k 7 12 0x83a3f2d4ad3f50ca2a863367f2524a95e6c23e9121d139291fa1925294876fa0f77127cbafea1a5b530a1544c14a8c15f8f224b2752d1f4cd0e184c121ce6314d3898b1284c14354b3912e5390e5ba0e236b1a5769374b49465a8c534c87a7ace5bd1b4560f4b2928fa7e69c3eee524a7a575120ec534f062dc55c1d6f59d394cd4f16f3f50ea731) (k 6 9 0x16eb515f5aa66bf16f6918b2d18f29f595a95631ec52de5a5661e20e879a759286469a6a51a696add62294b729e83a3e87b054331)))))))))))))
(br 139
(br 94
(br 140
(br 95 (k 7 15 0x56ccb2762a4a16f8864796b2ad6e1c59d6256b2daaa8536110459285961726cd96733119a2749f29d721c48510a38b2525488491c48f262cb196b756d422ddb26d0922e8e24291e9c88192a24479722e4932d5be65b7405f44d3e5390ebfa86cb4ece2478548815cafe29e86cb4282ad5264942cb4ee72172cb244a135d6ea5) (br 102 (k 6 9 0xc153d0cd727c2ad4e378854f90ecb0a15067e285121c48598982df2a2a0887a9cd737d83251929888934244a644e9c5315091d2358307) (br 137 (k 6 15 0x1bc2733f374d78be9bcc59651864cc60e276915464a9f13e7f132659b28f30483a4a659821573f6493ea713f2ecd324e0e92982d70f621d96459ae4993f32d462769fa7da6df) (br 81 (k 6 9 0xa113e47a443da1c5594241d922adb25dc671cc36a1d96b905f0d5929b136bbab29db044191e65992a5) (br 158 (br 53 (k 4 6 0x1966ca7c8f1728ea76df1bed7) (br 46 (k 5 9 0x5c9ae9da4e9113954902625226ccc44c9ba6fa0e92d04a0d4493a76c1) (k 7 15 0xc5c74a52e4659cc6fced2710ad70dd30596374c1474d76f87167499214c14760e35e4a54498983655f672871729da4e529ae23e4fc1cdf1be65dac8f9bf394950e17172529ae1be65b0465c9539438944750ea2a7629e4e277074c4dd5c9ae3316b4390a4c73a9295347582410b920662a0aa24886f9c539508df35d274ed824f))) (k 7 15 0x15f67c7f20eabdbd1f43c374832e5566bab65bb7c509325064a14499428a56085b9976112299122851be87b05254392514ac12c23753237d0f55d8292a1c4a5153b49c5b996b935c6635ca52e4839beab96349d57516c24dd3b92a1c82214c12844898250a1c9f5920e9c9be24499304246624c462408df60a1eb25d23e16f83996c7a1c8f08722d72df35eb26b))))))
(br 138
(br 108 (k 5 9 0x2dc56a0e518d35bae45ccec5c98b1d16e449a687992a50ad5fa1ed7) (br 148 (k 5 13 0x1430d35c844a459260cc49b034cf39d50438ae491324c198a946498249572cd182d710f989831d) (br 100 (k 7 15 0x13666973554d41c5756249ac2aaa624995ca4a6ed054d0c49bacea3a9a9c4852832598da4172629ba851744893666c94c198d6433a96e25954d4da98b1d98d441bb416048ea77512aacaab3315c88fa1ca727d364c54b39) (k 7 13 0xa15e5611c5252b4dd0dd13550ac256683692b29e97f7b1ba6d55c9bccca35cce4226b29c9ba314cd35c13ecb5ba6abf14a569264e936d31bedd5c8792253909ecd559b0b3a1bb599cae5422943750a5564a9cd64669a76515a42cd4539ae5bb055331))))
(br 148 (k 7 11 0x9f99da8a8237ccb505a6544d387cc45c96260cf487b146ba2635d13549322aaa0cc55b5c8c52a49936469ae4f635cb144ccd264adae4da26c5f9a713474991be53ae51216e31597310cd44d3e5f94e4ca2592334d744d8325) (br 150 (k 7 12 0x11330466a732530260aa292925a0b2466a766255314687ac462aa2bcb24c1ac8c93069a2fccd684acac6820e425374c51be83a3628e72b918a46a2483a36a6a4465a9aa123628e72a6ac4a891a5bb063b31) (br 152 (br 142 (k 7 11 0x16e609bf510c1268cd44e343347244de4d90b76485fa445093a4d9fd722fcb741db2d3172509924951b6c98223cc137f0edd182648c1535b232e3cd85255cd046f94632d92508df26ccb5c9256c8a721cd737d830f) (br 100 (k 6 15 0x374a8ddc692346ea6eaad4d2f151aa951b4951879bb893168398bc5272a8ad24beb3b92aa6ea1eaceb4878dd43f13a10bf5d513c4e549baaab4aa3352ab4d1455d4ea6c93b41) (k 6 10 0x62d646f98a894e41bb59505226ba26d91226ba2643d37534acd0562a91695666e544c56b545aa9596e86ea0f834bcaad6682b921e5a9bac1))) (k 7 11 0x2c5415446e858da458a834569c740cd32d4238cf6826e89d96e6f9ae66d055192b04afad22e682284c1505ba6288147cc1544978cd37d82839bb4192b2443d72449ba628a88d3a0c7444a8293aa291107acaa2b91a68797ed72bea8c4e4ad9))))))
(br 88
(br 132 (k 7 15 0x50b44c507ba6ab2d713e9b89bb7c9f98a0e1ee3ed31ae698a9cde6262ad46997615b312e5af4126e6294357d378dafc838cd2755d5154d9886763aa2abab96145cabf6dbc907328a6cc46f96f6d5092a2751d6891d62b2489) (br 148 (k 6 9 0x28689b7d1b0898e89b44e9a4688929d9b2523a4ab043d98a46d5b4dcbf6b9365c8d1182c9236c5943b5976d32d6bf4b63ab7) (br 150 (k 7 13 0x6fa9a8dcc4c156cb4972979365dc7c2b331345396b9394d9225cc943167216b398f84f98b0718adf46cb7306624c51fa08a78adcfd45b89a19db2a2fcdf43eb2a6cc498af266a5e8fd0451ad25ace64ac9) (br 100 (k 7 13 0x87c7493a3e1acdd3054323a66c7e4b413646e84ce868fa4b5f37460e3f411426996f698ece450d139c941b08c16e893d064a506a24758a6ccd448937a6ada29e8fa1e9b44c914693a304b9c1d9a29cbb2fc4f956df6e8b724a28d514d91a4ed479a885136df6989b244b95bda4a6a4a60d046fb74495be60c3e3b31) (k 6 14 0x365392e4d103bbd8b6c592550ed65d89cc96764950724a5ccc70e46d8b23b6bb9b4c6b94a11d988a260b5ca524682b51a25ad1b698d95ad7c0d792d055f8d892d0676bf07b304bf6b9394d97337)))))
(br 85
(br 100
(br 132 (k 7 12 0x20e4b90a4c96e6fa544296e6fa628711d296eaa323aa6887244792a4a36589f28d1d42929232a09a51d6f96ebf0dd4c5196f94e37ca74c9314760ecd12926aa6a7ca72fd9632d4d4293209d4fcd60f13) (br 138 (k 6 10 0x632a415d0e4aa6c6892aa50acc965aae9bab92a65f9519c90f97842932b92949ba1885534993069e2d296cc54183c744bdba5ca4a2e66225652cd) (br 146 (br 148 (k 4 6 0x8ea449b25eb944c6f93242982cd) (br 183 (k 6 13 0x8e98b313644766243d453eaaa871acbb86998b319d9514ee3a93cbc18b1d97a4f912545cb22a31377526226682cd14e14e96cc53f13) (k 7 14 0x1b359254a35d44892d63e6260c4c60a62cd0bf5c9362af6b2ed9b8994166d4444ee2b4a7233513988a32fccd4b68233583bf2b2ba94657e266692d336a3b5145acaea5053166a2636466dc4506aa8720ebba8eaca0a62645133652260896a1f31136c5556a3a1262335136e913838cd6085dcc5714fc66b04bdc1ea397182b4ac26ca824bc4b94683983135d4a0b36a38d))) (br 148 (k 4 7 0x87a833144c335be608bf135134b5965056f19) (k 7 13 0x14118b510a33061e6e92f4e6d2a0cc428f0f3756998a836119651a5e60d3c6ead20cda8af244da662a0c1c26e626c9a66eabf1313b6f9825b9272952a10edf13c7f43c21dbe4c9aece244b9295460c125b6e3fa446eae44cd9660a957e2c2b5b2d57214992be4fc1cc1898dd264a52aa8ea6b0726a8eb059b1928266879224c528cbf33662898b0a0e9cc749c9be9f54e332d)))))
(br 132 (br 95 (k 3 5 0x1a51d2345cb64c5) (br 81 (k 2 3 0x9bb44c5) (k 6 15 0x1355352947469d043711fc76cc9fa9b2717262a6d3b37c699be23d9662a54364de3f91e6fa1c5096a5d9be4dc871e5a26c98b59))) (k 7 14 0x4c5355346ca648d1365c84797f6517e3fd054a254a34c85fae49b9ac649393d37e622e49b92ca459541235294d6624d8689b2a5282b918a9b9dc546c98a92898a0e92b4451b04c512a43b2cdf09129d826294abf8c883abed12e4c14fcbf32c5c92a5fb7e821beb913ca15d48725498cbda61465fcc65b1d)))
(br 82
(br 91
(br 140 (br 95 (k 4 8 0x5095248b2c509225b35cc124f5b) (br 81 (k 3 4 0x2d64db5c8f8fed1) (br 74 (k 3 6 0x13b56c9b2ec93b2cc1) (k 6 15 0xd734e0e6089fabe4fe7dbba199b5954127eae9c85ae7eb4ab6ddd0c69c1d5730539208489827927cf423e7b671a647c8f6598234ccbaba7287)))) (br 142 (k 5 13 0x951e4172d94a67a2a2a0ae495b69a283a3e2e4d198b4c50662b518234d3b47e12bf2632d) (k 7 15 0x5055550cc52d5644fb5c8d1596c9a294b4c6598294afc5047b27ca113c8717295565a64f4b91419ea9aa1565b221c8d285a214268cf56a26ed1518534ad08597410a1659a417d9639ac69f5ad3b0d2df2357f09)))
(br 140 (k 6 15 0x976742fc49d7f5721c9544ce22fe861a331554a112b43bab2c55d7e4392e336868514689ace4cca0a8d7e5390b3909f5d9725a94f070a943d0e53a6443a1e4b51d5f88eafd6f43d4ec1) (br 138 (k 6 11 0x1429cced1f424890669c4c12a49a2fca9b6aaa2fcc150cc4428a2208c250a824752d5b4e24cae45494ed1) (br 148 (k 4 7 0x38cc4b93445454334e624a9a31d) (k 6 15 0x137a6a82712849514e32d1b5fb7450a629aa82b934420f39266820df5f97260c3c4bcdfa8942bc9b24492f46d395cda45cd066210abb244bf6e8b568c74a0951226632d)))))
(br 79
(br 100 (br 140 (k 6 14 0xdf1363990e48a1241d729504c5595cb2c8bbba763990ebaa8caba7292a0e549a65190749576538995ac4c2125f44c4aae4cb8be87658912b698ae4735196ebf146838a928dbecd) (br 132 (k 6 11 0x1b466a3e3e8d619b1550d544d51b2dd7e8399a89ae42759632d6e5a555518df34d698999b31146ac9074c6262dd7ec50c56590a4c9bedd) (br 138 (k 6 13 0x1968d90abf29c65ade62910829493b51b3e3c90ec892a26525ac8b75fae4256b29b0b92a53251a624c652cd) (br 148 (k 5 10 0x15b44cb4a1ea0cc444c9b2e4cd0fa668d46f90e62146bb29cb9448b944d2f25) (br 108 (k 4 8 0x16ebf1ad411e48728c2de3a91) (br 160 (k 4 9 0xa1a3e509bb1d26ccd13a1caf33126266a5f2d) (k 7 15 0x40ae51f54441d3f536be41d4d96ad229cbf6ec745a96e6689b335595366e314892e545aa89b879515e6d218adf6e85c97e5b8b929ccd2fcd32def22096b690cb5f9365396b0f3763a24b1318abf3365b31))))))) (k 6 12 0x8eb6424d7e51c24b9252509224c8d94663a5c92c366375b1a62849528dae7b099234da838b94745fc24becb212bb1729b))
(br 91
(br 142 (br 150 (k 5 8 0xad8dfacc646fa7e51cc4bd946b597665c7c65a368fafd2f) (br 140 (k 7 13 0xd12f28fa6d0919620ecb5ad3b56cbb3d09b5ad3b56e7a7913937e7a8707b30497b596f9dab6a3266a990e21ed6304c9ad8b55d88765d644c7364bb5641f161ec9741ed69dab7672629f8c5ad95b25ad64c4b5a5d96bf) (k 7 14 0x34491265091a2d923e16ad19ea628497247d3d6c91f4fd96a12824fd5b57e36b58a12d509659099dafc2e686b0ab63064a8f85fcc5072625197f2547e8210a2c96a3292f3e9373125eb92551f25eacc96d2c923e929254c6b243899274a12d44c90ed99e94347cb9cc65e27495284b54257ed3))) (br 132 (k 7 12 0x2ab4d0cba094d4c9411a48aa34a091a956488fa5652255654a4f36708d54d928c91f37cd9a09293272229a83a335f232df47eeaa313583b0ab4a2aa6d6440aca2be478b96b9b28137e8259423d966f9b26bd05324dc98b4e533d13512d8327b1b196a6dec9fcee82196693256b9494d4a6ca15f314839bc6d1abf) (br 138 (k 6 13 0x4e53f062a346d5b45fcb49d11aaca6d9226e529acc44d6b264a524cae4a09a696a524a57e3651ad7) (k 7 14 0x990fa4e8d21465fcfcc156e83191ae9394149d826ca346cd3492a72183194e64e5046d41d2f5cb249d85fa76b927e5fb5e333511a698aca5e912e4aca6d9219683cf45c93634cd4b397e8d04ea6cb95197ec98ccc4283592fd2f6484da4e5cb26332d12f2e5199885c993314d9414dcbf465ae4f4872fe4f29))))
(br 111 (k 7 12 0xbea31fc4ed46871969710687a6c44d36630ae21c9351aa44b8ae15d4649ad4c111d504c63350932d5b27645a4c8a9bd461a54123446c252d2626297315508cb244cd0c64391b0954afc4753626c975488aa1c9350889a6d6ad3) (br 95 (k 7 15 0xa92e42354e4a9225c92e22a44a1d42258b92b81cd2e574644b424915488b2eca737b2c5490b1b14392a2a22ccb8c845997194554221c695d91345445b3552c103653c8d9cd13b58cd246a633513237b774c1343d2646ccb2ed3b198cd424c52e47e2248d0d66d3045f11d1b4c59d91650eb68da4c961b498a7e5f24a62c549aa328eb04dea3) (br 83 (k 7 12 0x2648ea1c332128e8fc931468989e13e6e57146c791d26aa1a4f4f6091328d6abf9bc8999a28c66b0466aecde4251328ccd2e47e28d1b5ac5da373734cae20cd349cfc28d8f43887334c67f18243946b591665c3c89a8627731504930c198aab8317665d464a96a6694894b351d2e62b2f) (k 7 14 0x37a8c47d1b26d46b924cd32a49795f4bccd8faec21cc1278de21c638f84f57c2e526af97c0ea9b5a98a18250a6d766f0be37a1c60d134d9771f5189b1d457d4635a265f1723e93689c7c2128cc4c955a87d45542609bc1bc9947d764e94217d72876589d284a969a5c254a926c5b5d92617635a8c1bc875190a9b4b84ca5cb5699fc2e49b1bd970f))))))))))
(br 100
(br 151
(br 142
(br 91
(br 150 (k 2 3 0x5590f49) (br 175 (k 6 13 0x4944fc7d86891345612e6868fca42cc23c58bf46e76938df46d0e2d4d12f8d2314a13995d5cd2462942a8a92d923f39) (br 180 (k 7 14 0x4a48692a50aac992f46292a50d8d3b21a2550dc39326fa6692a1c989662c92a10f298698a5f16a692ce5258a5084fca61a730a12ac874ee629c997546527d05193e58b7c5ea9d254ee62a49324c52547e52b9) (br 190 (k 4 7 0x43d2c2d73fa59828aca492a8b3b) (br 165 (k 7 15 0x1772ac992f42cd222cd466ca66872c2bfa9283a4b3b13b262a4e7d223458736843a446dc6899315b25a97c32c613450e6910d53ad69296a999cc364b59885acc6c2304b3928ab2f6868f939839f4598da24a6f96f1a20a66b91b2e190f2b1295356745) (k 3 5 0x9caacbd4a54d))))))
(br 111 (k 7 12 0x14b0ed3b16c7b22ccb2fc11d463f91aaf93147e6a17258a9687cc50d69a1c4985f957512350e33d9c439a63392610e4753d4b46d3e34d5747048a1e3fcc567236a2156a6ae687cc455c35a614936b16aba1843d0e4e93e49957314e66aa7) (br 95 (k 6 12 0x12715614e5c9424e9fd8743a4ecb46c5294eafa869aa4e21ea74d48d49d264952755b045dcee43c6f235351fd4ea3) (br 83 (k 6 15 0x52ccb10eab34c92ad63f90655a1e96a966e8b31f5514693ba1855cc5399a94b2ac9369c1c5cdba87a5b27) (k 6 13 0x32c8710f1f1a687a968dd1c364fa4cad64c64a32cbb11aa36882d51b492d2428c54d55192ad6a796ac9cc5394f8cb62d634ec730fa4ca4a2ecafa62a8a8d0f68a1cff07)))))
(k 7 13 0xa898a698c587cc48fb353b262a698253c4c69a863162634d9a9d860996a7938b58f695e5ccbb4db329743122aca623e9965dc9c34e96a1a4f3b5bc351b2a2389524ce866285c90ea3294d32bea1aadbe50cc518a5cb7d3e234a9172d3538a517a96ae4cd878bd4b45a61a62aa2316ba5e8bd5ccc56f15))
(br 154
(br 148 (k 6 15 0xa6c251913e9d9564396e06a27ced532acb79b94d46515ab9199fa8edf0ab27cb79b8b9334a59fafcafaa6a3c3c27d4766a8a89c7d27) (br 91 (k 5 10 0xa4a96a1a770716347146ac9633f1254267ebf17f27098a1cbfc89331f) (br 157 (br 147 (k 0 0 0x0) (k 6 15 0xa5d1d5f2964652d50d5d52d5bcfb1e2969fbf91352ebe4b54b42531a78cd3fc1c98a8e544a9ad65ae968ccc60f3f2be29c979fb2ebf)) (k 7 15 0x4fa3e25cdf5fd7c2fd3e87a1c136659435dd7c37ebf7714b32d13afdad3f0710e5fa1ea749c92982a18672d4bb28c5194f89ad697286bb9dc669fe0e14660c3d0e53c609973f5dd4e1f4a741d0921c3ed7dbe27eaf9dc875f8b129ccd2fd2b93aaca199614f8996266aac899625199a9f2263193218b1326d569709f508d63e96698a1e0e46452d0e498b9375573150c7d315be1beb1335138fa4f47))))
(br 157
(br 142
(br 147 (k 5 9 0xb11fc871629704f21c9fd9dbb67d2a58adc4b56ebf) (br 95 (k 5 9 0x872acb71676fa3637d4e5593e4649ca36a6d9c92d2c92dd56f3f1bf4f) (br 91 (k 6 12 0xb4d9c8ad7c98abf4b02189e9521ca32c4a1dd4de28d4b4f97b254a367c9f3fc1c28e0e28cdfb39673c86fd9d622c73e0b1498760684e3ea5b07106973f) (br 159 (k 6 14 0x1bc9b2cc6313662aac1194babe7b13c5f12c5297a6f5183ee0d6734d56df1fc1f53153eeea38a311920abf4b2c498c4ccd83a7c37c4ab047b28d363f85199b078c91352c9928cc14e54da89a6a7) (k 7 13 0xa89368719c6317c57d0e18a97559bc51856ebf67254cd0cdafe7d83439fc57c934b89e3f8ee314bd379194c4bd43898a4aa1a6c5460ea3c64669fd5651da6df1131ed2ea39192a26e8a55196266dd42c52f830ce4c5be314b5559474b29298c4e0e9f26229731a38faa192b53d43b38ab50c364ce2197627b3e9f2da3ea3246a86df1fe0ea7)))))
(br 147 (k 3 6 0x27ec1425434e51b) (br 95 (k 5 9 0xb716e2dd575759c62abe258c63793e2e56f3f0cd92925162a0adcdf84a2737) (br 134 (k 0 0 0x0) (br 159 (k 2 2 0x28319) (k 7 15 0x52e2a8ca7c8aa4a5ee86234bd1154f915d390ecd2f6d2d76ae5d54322aaed5f0e2f44c54ecd5771e27cb722b37bf9154944959b3150d5d232a88a9b34b1a1cdeeedf0336af1944d1b287096fd9c12ea324c8722a5290e4ba7c84aaca5ab2b76fd7c4c4ada8a96c65bf47))))))
(br 160
(br 142 (br 91 (k 7 13 0x5dd530c1a1a1b5f13f98a1aa4a3695a874715fa3ab6a9a86c793e3f89528cb19fc1c29aafe2d8f17d6327292ddd539fafcaca7e49543589254e4cb46d535fa8f27126a3aa6b58975cc6624f9b1f56f20929534ba41cf257c5da56875885d937675196b5f8a6d4cb0b13475aca397c306c283a9aafe2e971f) (k 7 12 0xa749c93afcaf9434b5318394b3363e32d3353d4346d0f5fa7c998dfafa7e098d4d362fa9f3f8397e10e3fc1c65a9cbf9394f4fc3b90ebf41ed6ab1964ad0d12b69a333110922d564fd0dbe2d569364699568ca87312cea5cb60e20e871a6df19a9f8fa4f47)) (k 6 11 0x5cb7cbf46c9fa8647d375b9374653f29aaac7ea6a3cc46fa36e299aba8b93364b4505b9970d2e5318f94e47d375f85fc34b96fc24988bf3363327))
(br 163
(br 142 (br 147 (k 4 6 0xa72151b32d1f159afa7e8faeab7) (br 135 (k 6 12 0x14332c09b53aae628fc1c14b98e946d55a5a99b7c266a7a7f1350c9528d96233296f8a5cc52d83a7c4c52d4a5494354f47dbe344b59a2a7cc60e87) (br 131 (k 7 15 0x1512965b839a2719314b71be9b51889c64b7368df29cd32ded22dc9f1f4515a94f575b3392be8cd0c172b59c85199b8359d59a48d137cb5336332d09b304bd10e4daac69d35be136ab5356a4fda25a69f31) (k 6 12 0xa332d4317357ece4e56ba5adc25d4b5394622c9b32d4b46d3e5ac4dd2d1b4ad6e2d7315251950d3329e6d4252b5584dcc51953c5b9a6eda9f2b1725e98252d6f1f46d0edf)))) (k 6 10 0x335274c493cb51321e6fa37451be464c550e628fa2643d434e64e5bc3429ab74e5438fa7e5393118b0d5154d6fa4f09))
(br 91 (br 142 (br 147 (k 6 10 0x25641eb241f3e41d1f4389318279b386f47d624257f5f11f2cf5f4a90750d3fac8c125d5b32d9b54d7f1910e5897f2d) (br 131 (k 5 13 0x14bafc7d53079a5946b3ab257d62c7a3eb5cfc57d539cd0c9fcc414643962d12d6bec7ab32d) (br 143 (k 6 10 0x29b695f55f0cba9ad632c4b26db7afd9c45596bf02fa4d2eb7898a7e60b4f250df9898361536a632d6357ed74b) (k 7 15 0x58c4e52555ddc6324abd534b5a36a6e3c849513064a99d7c99a4b5316ba1897a585f946ab63c55d7c7b0ab26c4bbb95f54716b189b58f4e5df1e4c6a74b2c612d6355a976b9f93f5bd4959d0d4c56b8d82c49928ce65eec643d7e56df)))) (k 7 13 0x27f194542364aa6a86234b18694d14d5ae973f8f886cfd3950c9cc5492d35be235152ee469635d2bb530b168aab4d9bc248c859a7ea6c25198fd14236121ec9f2c484ace8aaab536f85fd4c4da356b1b45fa967d14643936bd1a74d8f88aa32bd14b5c55992b26ba94b6faaf5d5366f3117e25a99c3549af8b160cbf8fa365dd53234872fe3327)) (br 85 (br 181 (k 6 10 0x1831dbb9dd5729c21cbf29e4a14f1d53596464a960c3c2fca321cc8b36321f4873361a8497757cbbd3d6712ca5aa699a1e3adf11398a4aa9931a1898a9284d3e7f07) (k 7 14 0x32ca330457e124c61a8cb7c66a26a2a630f15f2c5095fc9c8794e50d3343c8759c52cb128c874bacf5f6f81fe73434fd251314651353e7ea1a1f538390710e7f3348390e65a9cbf9385fd7d2724a98c1f362628ca9f0720f5f59c4967e96a630f2fc27307a9a9e5fc4c8394e5fc9d2bc195f087afb7ca5a9e99a7e98c3d2741eef1d)) (k 7 14 0x41c8e936df14394a7e50d0f83a4ea72b6bdad643d3fa58d6bf13346ebe4c4a55dd4d50c66a275f8f95f9f94e52ccd44c536123362a8cb7ca79b898a129fb2ca346c6591351cdd7e37ca32e54532d31878df08baf95387a5c87afc29acb1eca3265874bc7c671398fa365fa1e871be87a9c98a9253e72a18a18faacce45acb45467f25afc1e3a9f))))))))
(br 108 (k 7 14 0xb31076e9258c9a69f04fc648d839a68720e5acbd2713b27e3293a5ea713e46d076991a5ab5c41d43539a641d43a39074f8a1a9d8b27c5b2cc4fd2e5f0f14e4fa768d946bf17e60946ab0bf234fa0914e55192afc8d2d4e225e51ad4ab1226ba3ebf5066225eafa2abf34d722fc99629252ac8720e9fa3f4b092d2d6783a8c282b34e67e6ba628fafe32b7) (br 140 (br 96 (k 6 10 0xd719a6b86b6f93932c6e91653b7d0e37ca33dd1c24c8707921d352d4b6a76fcec43a1e578a759c4f4f4af11a20f4723a1ccd6faac4389c96a796b946b7) (br 80 (k 5 8 0x4399a6998b070993c9465f98ab70a743cbf4f96e55b2c9e8d68997e519276598b39) (k 7 14 0xf2bca52994e437d3e5ba76a3849f033d2765bdc53271172ad9ba0cd4ea52995a55b1325fa4edd38d84287474ecb7389474ecab28d44658cb2dce213edf18cc4519966f862a4cdd2946f1ed3b2dd328120e51cab205be65887205328920e5b99627cab564392045faddbe17eb79282cd0f474ec16b3d4953b8390e9f2dd3291))) (br 96 (k 6 11 0x13d0b35914299494166b24cb746e8a1494dd0e6b24d4b29c4d7234b73c897c3cab4b5133114228e5a14183a4a8fcd54349c43a6dbb3921e44a5b29) (br 148 (k 5 10 0x6b94f2522492b142a36949d7e24ebfa09256992f32e1e47e5ab90c50f5a6a08f24696a99) (k 7 15 0x494389ba629e462d645351b96a2416f6952da634f22196b734d7e31453cbd47878cb156c493e5ba770746d619685593edf1be53cbc87c951b6eae426dba698bf4b453a4a8da4e2c60e42b742949bb49693fa8ad35cce45185f9ae8b29d331ae4e8b769ce5515ca8407b4bd62a8d1d5924ca56e942990e2b0871564f2a69691565ba77750c2b49472dce38923e83d8487c94838bf929478fce57341))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, false), (133, false), (136, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1.main
