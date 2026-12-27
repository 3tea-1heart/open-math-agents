import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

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
    ClosedState 115 238 (0x420040000400000000000000000000000, 0x209ffb2412082000000000000000000000) ∧
    ClosedState 115 238 (0x80020040002000000000000000000000000, 0x249ffb2410000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 139
(br 108 (k 6 11 0x63c6471032b0452bf5078cb5c51a0e7ea3632afc182d78c9a65fa2426ec16b890b5e365198e6991b4ed7f010acb4e0e2fe361a70746dae2330763848d152d4d4b17eae4242d31c4a983a3631d82dd) (br 128 (k 7 11 0xd329ccd35c173612b75750e4ea585cced354c642cb0d7b0996564a99b84ca9c71464b163b044fcbb2325cc9dae28cad5f8bb2c254ade5cc9d972f12756d374be824fd374be421af59624895a46b997431c4d32a67b1b) (br 140 (k 7 14 0xa125e5290e3f48b50d3f4f5ae6695e5f93d63a9c19a43a4c43a0d231cc27e9653a8c53c0d9657897a0eb92747708927572bf27da627c5c902489427ea746b63c7c274a240a4220ed73354213ea144851493a8a7ad73349f60952bb) (k 7 13 0x224a9049d77311534de62b14f5156b931668d7294cd6598ec108ab4cc735e0e2259697ae4197313751f1a6569bab1449223c88950951ac9320cd8397ed3374c71a6cb3f426aa0c1da66b98eab8d365c557321))))
(br 145
(br 111 (k 7 14 0x49abc9129582908dd28cbf32d521133184ca448848946a95b4fd84a3260c7c50929204a146cc78ca13151ae4c8553f5195093128519548af35c6329582bb112b493254921a48551af31246522b612b11194c9425891910b31286129d) (br 99 (k 7 12 0x5c4b94a64e24f01424a14e88549db249c8d5888f27d771b0b9425192853a2849f5db2c98a42509024c84c612aaa26ad25290ae490a856226290a84b15d8b96cbf4908d726db28f8b4ccd3d524d95897707) (br 107 (k 7 12 0x6cd14adcdc2c64e49d82ab8ad5797f57d3f18d774310151e7e26e6327f195d86cae4bb5164f2f12f5da06cb0d6c19675b543a384e9ed2e5f84243a2494266d1c4fe0d3640515275964bc6f10e8f5dc6c6c96249ab6a397707) (k 7 12 0xbb7eb2cd90b930521659ba6cc1c0d6259065691f434bd076e99aaf2364ed27838a8c64b11718c962a8a6b55194897e899a2a1162798d3a49a072726681c7c5ca43076587b24c4592e81b2ca322a93c6d4341d9abf))))
(br 151
(br 111
(br 140 (k 5 11 0x13d4cc54d1c224712a6a24092250df456d764ea3f610c19e97699a3f1b13248856a458329) (br 96 (k 4 7 0x569ba46ca4992876914aa9) (br 144 (k 5 8 0xdd52529137989ba56ac422562912da58a643f63e5da66a1) (k 6 15 0x81244569bab12524a64e8ecc5412844687e902891947d2a662245814c4a95067a6e849b4ca93f63e11a89204a92854e262b49fa8908144a647ea85762a28926f31524a158842cc53d2853b09))))
(br 107
(br 73
(k 7 14 0x4c4dd4f4252bb22d573193122ce22c4d9699fb2141c4fcb9b69292e662a78d941d4f4c64227ebb4f4d984c64a894ea38972ecd394a7b1d232ab95e16c809cc4e91abb9fc4c274b95146ca42a2a3c852b4fd9f82b4a1b0a6aa8adaaac849dad8fd274714866223c90ca5456088cb653d4c60f27)
(br 79
(k 6 13 0x106b9a2651d3539c9c9394b935eca394b6f0e6a1a4e971824bab6a394a9ac6c4b88dc4d53a394b3f0d69a94aaf089375b24e962d3)
(br 67
(k 5 11 0x44c7352c8b29ccb1fa234fd89aed931964ba0c8d86344c8d5ddcc4e962d3)
(br 49
(k 6 11 0xbf25ca745b6f271214bcfc485370fd4f1b34c5f82648d53a4f431dc97099408ca835d8d92c5a66f)
(br 43
(br 95 (k 0 0 0x0) (br 93 (k 3 3 0x374a5106c1) (br 101 (k 2 3 0x42652d3) (br 105 (k 3 4 0x11e7eb64b1) (br 65 (k 0 0 0x0) (br 57 (k 2 2 0x1167b) (k 5 15 0x4fd1b899ec03f53d21dbd5d49d4b14efab5a6aaf22cf743)))))))
(br 31 (k 5 8 0x2bd1b1cc8f08a2da42bb32cd30d94b8a7364bf3395e399a67b) (br 25 (k 5 9 0x3642e53a80abccb13f0ed534acf665916a711b49ce63f506899a6bb) (br 19 (k 6 9 0x226bb22c8315e5f90647916d3176898af698a741dac218d653cec3652e6593557841cfd1b539271cc57a4f1334d1610d1320cee27aa39ce567b) (k 7 15 0x8334c6ca026e98298901529699a8d32fccba394e83d4c1fb5360d435da2625c8f699076b1066997e6594f3b10136469ac52e24f016585d295351b258a026b578811bd53296938a59fd0c4d516b38a59fc4c478de83539ec3989d6993d4066a34e8e2b4a9a56a7404ba1a639a8641da490a6e38b747e95a65cc4c141cde1b)))))))))
(br 105 (k 7 13 0x2364ea5c89d1c2063e948a54cca35c8875488fae53a12f134ec42abe99c9c51ae5b20975cab562bf11e518466d3294fd3347d315c8a28e2892c4b923ca36e85760cb94cd1f274bb5984bca51f1322baed5aaf0998c84993b1f5c9621726ec9c43a4e59d3db307) (br 95 (k 6 15 0x2cd3f5a42bd663d9164ba3c4b966a30e22c57244bf493c1cada0e28699d6d3141e4e21839c9cb6ab92e519698d8b981b2c46e3e2e4a92db099989324ecb28c89a9e93c6e02cd) (br 87 (k 3 5 0x40460a0e47b74cd) (k 6 15 0x13b9b90e0934c64e9ac2484a8489a63012a54ecb196c10878f90130576cd12744d4ed90a124f012e596608a142479304b12e59a226a76cacc2e5966e9b307))))))
(br 79
(br 157
(br 131 (k 4 7 0x63c64b130449d726395e599aed9) (br 111 (br 78 (k 3 4 0x232992a4b1) (k 5 15 0x5791a893746560a12548c14262a5393524d632916337162699ccc7)) (k 6 13 0x80ae4a112e5194e2c58e6c8d96984857329365aefd0ca2b98e31c6965966c116f58cb92525c93ac7c9d5f53dae518d71ad5e5f881b5caf28e6f43)))
(br 163
(br 131 (k 2 3 0xb94c4d9) (br 111 (k 4 6 0xa49bb0923b191ae8e94ac124e54a328494331) (br 161 (k 6 13 0xa8a5a24c7393af632c73b78b92752e3f6269b89d2c6c66984e9b253a2c609164909e4babab7d9c58a8636d71b265946bf) (k 7 14 0x18ea2a7a9fc4c63c9d3747ca32ccbb050ac4a73658e5d893c651d4dd136b8d769bf423e99bf5726093150551284c1142439325cd863280b2c58982848d731ece49d372ecc132c56acec715a80aced7248b92c49b29c53a02d73046b9468fb64bf24c80982cb2ed16162d724d1f2fcb32ec5db1d431b))))
(br 187
(br 169 (k 6 10 0xd737d0722646cdf84df48d9be47e0e35d3737d07be92c6face37e6e83d6431cd77ea868d9332ec9d6fa0f350d331cbb365fa47cd78da866f8a9304d947e0ea5) (br 82 (k 7 13 0x244a1305011be83a36818fd2a4d340ca23650146cd3c52366fa0f5914e37cd940e6634e3e27577b3176b7ab6538df998d341e3f9b1ae838dd8fe0c41cbe404c1be8a9244c1458a7224bb5098c46cc7538df998d946e3e7b) (k 7 11 0xbb1be83e8499a3e5d949465011097450d4ead8df99a3e7b14e5d9ae286a74cd1f2ecba4fd334f499a7ba126690e244e976210a98cb08c17ea868da0e4b119585be365337e8bfa1a3683cd4236a794a668aa023f51b6c8df2bcc741d7759)))
(br 193
(k 6 13 0x6f9faa1cdd3346c31dfa60a371f1314758e5997e8d9be6bc1c63a3e35dfa519961429ec9d4b465032928cc4c8cccdbe37d278d8d72fe8618f272e53135e0f5f)
(br 199
(br 169 (k 5 9 0x11b6b94e63cfc8da4299b7c539828dc7d372628e95e6f9af07) (br 73 (k 4 9 0x2e596699b3272fca729e93996d72c25ca3707) (br 49 (k 5 8 0x2ec31d4e2b9775920e6b9bc56d07459072f8bb5086ba0f89bea94a19be8391b41d6335) (br 205 (k 6 9 0x83c7d4329d5b4cc6fa0e8d8bb5bd5b29d33ac92c6fa0e8d9012ec6fa0ea7ac97431e3eb7ab69989d31d7631d4ea5) (k 7 12 0x13d1774113b1d0bba0dc43f682872668f94e5d9bc5da3b591762e6fa29cbba0974a19be31e368391b50d074749eac28d8bba08892ec9d8eecd4a32cdf50cd741c9e93d41d43c4a96fa46cfd41c80d048da0ea19494f7677d2e8b946c8aa366ca034117e41d768a8b931d4f1dac92c4cd1f46e8335)))))
(br 205
(br 175 (k 7 15 0x41cd71b280880a2b31575455253db894337cfda0863aecd24c5331be7eca498a66212629e944808c75da3e999a78aa50d38d8d97e8b3839be3d8d741d261b249bf56126e93c6c59c1c961a71b41cdf3f46ba0e932ee84465616f9697e9374ce8644d278da0f3524e14f29545154cdbe4f60f59) (k 6 9 0x44c6fc25012868d9be83cd4898df84a0247d1b1af079a92c6face9ba0f590bb7e9961a71f35e36a19be83a948f9ae35e0e93))
(br 211
(k 7 14 0x1332025d0c17ea36a1a0e3f54341d625153d50d07d692c90a3a46cdf41f4240499a7aa1a0f89be860a9c9d2ec6917741d9a948e9334c46ca03412668a94f1d25d6441d433f683351ae83ade31d4e13a58b7cc799853b2d078f9ec197276f82e64ecb3763e5f94e27a81b7d4f32cfd50dae37cd783a4c6b91b3f4bf50cd74dc6bc1cdf52899bf54346c8da66df1af079a8d74dc6cc1eb353)
(br 217
(br 169 (k 4 7 0x6b98f3f2371f4dc639662e5966bc1c90a12df) (br 73 (k 4 6 0x1b32765d671bf0720ed7) (br 154 (k 5 11 0x1012868d9fb41063a9e2a9e9b2809074057641e3e3f6664f4d940483c7ca1cccf7bf) (k 7 15 0x18f3316689a9c6ec7c63aec99a3e44d095397627b09364c12e519404422eee227501226a73d97463a0e6b89144c9b35cb91fb092e98c8fa662c2a1c652142501b293d525624b2026c8bf1ccc737d4e27576a52026ca6631d075d9332ee3b59))))
(br 169 (k 6 12 0x10935d131ae9b9be8392c609faa19ae9b9be274d983909406faa51ae3660e41cd7bea4c44dfaa18d78d9096f93135e0f3511b50cfd9f9beb385db7e6e3660f59) (br 73 (k 5 8 0x4e8cb93b7c49d966ec7c93afc5fa9c6fa9e13adf939fa65b5c6f9af07) (br 61 (k 6 10 0xa1a9d972275b1bf3320f1f13a2e54e4cd1f3792c46cb94493a6c8bf31d4e18e6fa9efaa520e46cc7539078f8df9993347e833514e56cb9a9e525cd1540e66809b359) (br 154 (k 5 7 0x101364a1544a19be83efc6394e83a066b91b41c96b1) (br 172 (k 5 8 0xd737d0711353a664c5765d1b28088d951a2c9d314cf121075de263a4b) (br 208 (k 5 8 0x6bbf4df46d070c17e915306368392c8d9be8386cbf4c146d0737cc6a5) (br 25 (k 6 11 0xdf50cd741c8da86839745f98e6ba0e17263a9c9d2ecba29cbb1765d1222127aa1a67890a98c90921e291b37d4341f126263a2eca4a629ef148fa665d9751d1be6ba0f890be50cdfbea3b2931a82a5) (k 7 11 0x31d0735c4254e2e53a5d9745397635cb92e9332ed321bf334871229cbbd68548da867ea0e35d2746d1f41cde4b242406fab39420f28b59ca12891b37d4341f1248501527a28ea8241c6b9be8b1245da84a4a7a4f4d24cf124049130652404a1d6df4c6a5))))))))))))))))
(br 73
(br 157 (k 7 11 0x127183070d97e93f53ca79bd8283996d720eb30fd32dae8fb4c57a4e3268ac9d33659469fa0ebf0c18f962204992a509306a6424c151d3d4ce8a1ae48ac5211bb09232988a5569bac12a6524248c95284a853adf) (br 175 (k 6 13 0x14656a3a66996a1afcbb0a77ea8665b5c464b14a50993a06376664a51d98b7c19d96819ba699771f18217e626cc1c40d3359d576f91d4852b6ba3e1b2d329cb332cd737e0f53) (br 181 (k 6 12 0xdf0dd305be5f9572ed971f226d70d9699668f9be659af070cb28d7e5d8819a65ddbd4f4fcbf6ba3e1bb092a4b13048fa4f314a5be4c4d95f60f47) (br 193 (k 5 10 0x578ce53c7c6fd3c163316994e599966fc1cd70fd304cb6ba3e8386bc6493c25bf47) (br 199 (k 6 11 0x4cd0e4ba36df59c6facf4f26a4a67eb3a9e90a56d70df53c7c32d728ea626bc1c5fa4e5d889bf449d1e23e86abb04cb6b866ac4a123a8da4f093044a68235d1a8ec65be2e4d94c60f47) (br 205 (k 7 12 0x2fca729eabacedf08ab4d5e539666f9970725a94a42aba9e83a56d705729e3e26caf839ae1ae6f95c394a7ae152dface9c5791f59d576f9ae4ccd983a1c1b30733483b2d7e5d94e2569fa0e8f53cbf6b866ac4a130449d9a439226bc6494a6a8ea3693c25bf47) (k 7 14 0x56a3ebf27e57a9c4ea52c38875391f29c87b3921306aedf1314b5299fa9e90a56d7015e3e8aae45c95aa92c5a6609ba0878fa66b96594f6c9af0723eb78a32b543236cd24ecb5f9763f426cbb16d1e55e7ea7b04cb6b9192fad32c458b5cc13748cb660e19ab128454a52c10cd35e82b2a3b192529aa7e4d63693c25bf47)))))))
(br 157
(br 55
(k 5 12 0x12e4db04fd41c83a6639b1cb314663b4c2ce0ebf0d7284b34493adf14e80b2c839be87)
(br 49
(k 5 8 0x839ae5f0ad6396665c7c65afc304a95393a58b7c6594e8f97e2c5be3660e87)
(br 43
(k 6 11 0x7eabc5f41c569621ccad7ea0ec72cc25d5751cd77eb4c538ee639ae27b2c65afc4853248942608a14e962df18e5395e699662fd962249d17eb16f8b13660e87)
(br 37
(k 6 11 0xaf4fc5398e3593adf14ebf12734dbe49ede37e7e8f86b41d7f7717ecba0e56c861296fc4c8326f4353a3e31cfd37d1f99d7c29dbe41d7f470a7658a74cccb34dbe37e0e87)
(br 25 (br 67 (k 3 4 0x6bb2c4e8dd58b7d07) (br 187 (k 6 10 0xbf47d0737d0117ea1a0e29c9d6fa047e8a745483b649d40503c50df5388635ab68fdac175be56996a1a0f3520e9fa3e5f9bea5) (k 7 14 0x13f2fc30447538d6df1124ea02404839bea7a986fa9d5b10d3347d0247cad9be8f976d6102a70bd5b4cc8aa0341ac8d30bcd72bcbf37d4a4cd1f404d920eb19ad7c5f8a76f9371ae6597ea71be27a0e431be6b97e83d6c83c7d33afefc5f9be8385fa9c6b27ed9406b2224a726653d4c6597e6fa8683a044eb362fcdf4089c6fb12afd66fa41cdf12753a668f90758d7e6a0f))) (br 67 (k 5 8 0x31ca72bcd32cc5f94e6bb2c449522853a2124ea533514669a0562df1ae589b307) (br 163 (k 4 7 0x20f1f2fc44a625095260962df) (br 187 (k 6 11 0x2fd1f37d071ae8f996285576f8d77ea8683a048397e37e7e8fdac2c5bea1a0f3523e5f89d305bea5) (br 7 (k 6 13 0x37c6fbf5071965f9bea1a0e365011fa839bf532e921305011bf292039b0bf538c2359b24ea020b2a7184d927501afa044f7d2be8389e9f97e6fd642fd4e99a3e41d6241c54b7c4f35) (k 7 13 0xdf2fd0720248509405037d17e6f91f40dac5f9156fd649f97e284c16fa94839bf3522a6c93a808d9406a635c9b32ca194641a9c6f90d3320f1f4091f08653a3e5db59334545fa0ed94048aa0341ac91f1be6b97e63972a7275013654a47d1518483a250136483ac66b5f))))))))))
(br 131 (k 4 8 0x5c94254a748c966a72ec6ba3eb11aed9) (k 7 15 0x3db1cb32026eace66b4c1b2bf5fc4f3d8a147b5c6b966a72ec29db26397631da6fd0fd6392e699765994e990a13758ea31765397e599baad089264d78088fc64bf4dcc735d424c4a118e8fc04d722572cb1315894246d2734e1220699946a72ee32df))))))))
  · exact (br 88
(br 144
(br 91
(br 87 (k 5 15 0x774b51f4ab74584c0ab252ca4c29064baa69b866696e88d669328f31c94a7481102c5) (br 143 (k 4 6 0x4dc9923c5692a41b1c3f98e51ae44e6c729) (br 157 (k 4 7 0x265534dca098a6ea5a3150ab927a56a1ec7) (br 150 (k 4 7 0x99544c530ab0961bcaaa9bca494a633d) (br 73 (k 7 15 0x1531a6b917687a3d1b0f2b7a36476524793a31573651724793d8da53c719a6ba3a23c9d474b998ee4566364797294eac2de97aed0f478dd5c93a94e745bd725963647e3c4086ea2abb49d0f4793a5ca538103b94adea993a314dd5c91f73) (k 6 14 0x11b23c4a55a928994a98a2fd7234436ab4772ff8e26ebcac3654c53d4777231d292e75625cbf0f4949447915a8dce8794e4992e4c5c78d1494714a4c52e70225ca331ee685))))))
(br 145
(k 6 11 0x18a669fc8d97cb7a362e5265dcfc6897a8f304a7a7e478969fd3f23d5a25d72c71824ee728db5c4e5597e8fd6e98aaf2364ed5abf)
(br 154
(br 141 (k 4 6 0x17f5b17eb2b64b4932bc9b33d2c729) (br 155 (k 4 8 0x3649eb022d63e9d9b3254b4ada3f2f) (br 148 (k 3 4 0x47c56d0d391bafd) (k 7 15 0x1ba6ca3c4e4fd4787c7e8d72ed1e3b0d74792492a727e95c17743479cc4c599aa955148d7b4a5a6ea821baa0a5cd72ff8637419cb541daae46e85f8a5390f479234d92d4ddb0a7464d1549ca72eec2ab2025454356a722b5fa234b592939497864e5255052ddab1c638ad9c95727a80a3e8f9289dc051f4f5fa3150147e5f8b))))
(br 82
(k 6 11 0x4a52d3651f1a625d724da8c8f8c728e7696aae9793ba1ab4968d36cc6c6b99a6cb042528fa5c8f252af6e98efd)
(br 172
(br 46 (k 5 10 0x5e87f29caf62d6c4bd2e8791e11ebd2d4dd6b98f0111ea1ac223ea663c5463a6f511bad9) (br 28 (k 5 8 0x272b4a2a9918a5ca8c629724aa14172c59f9bafd1ae53936c1) (k 7 14 0x3f46ca02c5ac28f2e66c897c9943b3aa287ca44a95a6eae42e5b25dc6c35d73498d3234fd5e8ad304a39d9299690a5791b2bcfd2b58a6ca0459d5143e525c89b8d91e26c552bcfd34cc54080c5851e64d675450f948fd2b4dd5c8c5366362b47eb74cd2fcd715a7e946d31fa56b146eb65021509b62c6cd851e59d5143e522fcbb43cd98d8c5375721a67eb16571b447a0c6ec7456b14af3650227)))
(br 199 (br 46 (k 6 11 0x1ae6694ec5a3c971ae5394f2252eb946c34cfdb4898aca5ea3a89bc88eb74ad314f2315019c85311e9b224ad215722e5b281) (br 28 (k 5 7 0x1fa92ae43b97f1b06c9ee36254dd36582519fa81) (br 19 (k 6 11 0x9d1cc4b91e53a1e5fae51b26219b8944a3a226f2314f25348de25834bc3cdc51d50672146bd134694b48547d722e5b281) (br 10 (k 6 15 0x2e54146c8d1724e4895a5312e4cd366cadc8609fa6cd97428122a3f4c1b2e544c6cb892f47e9831d) (k 7 12 0xaf28cbb2965de2c2451db0a747309e374626889d154ad2c8793748a4aae43b97e47c6c585ba26e97c053113669a26d223a89bc88aab501314f24c4693343cdc51d506721fa8db4c5eb5cc5375722e5b281))))) (br 46 (k 5 9 0xa9d0ca32744bae51b12726cfd4793a25d728d9015e462ce4475ba891bab936503a1) (br 28 (k 5 8 0xb94bd1b2f45ca371d1fa609468d8dd5c91b4e525214c13f503a1) (k 7 12 0x17249e528ecbc978fc579762e64e87d0c44e524e972a30bf969b31b1fa49cfd26ccd478993653a15a7e8f47e9e4dd5c93d5bd5b2ec9cc04d98d844a3b691e48da4b7915a629fa8e99b390c53cae28e8ad476826eae437572d9408b946c9c9fa81272baa36609fb652f4609fb1d0a87ea3a9d15a7e9bab91fb1b1bab4a3a3c925bc8cd9c8fd314dd5c8dd6ca044fa1)))))))))
(br 128
(br 143
(k 6 12 0x1255052f28e9daba4de9a53e529a96f48d034ee83390b931d619ca829ad5c57d8931d419caba94a4b4b29ab093b26f4d4d5419ca4a60c544e98eb0a6aa9a4a52d774be52fd)
(br 87
(k 7 13 0x1fad3132518cd4356e535357eb4452926072919273924532274ab4d56110f52927297e8a1aaf2324d824e5150cfd654d9cc35612c69897393a1f292728acdc9d5bb7421e81ca56e389564554654b14bf)
(br 129
(br 95 (k 5 8 0xd12085648ca5af98ab708ac95ae8f0b76994aad) (k 7 15 0x6e99aa735c4e9721794eb70b72353549dae18275125ba66a3cc5933af2539f0dd5391e26227c6d25305af6f18226f2356d15294c15bd7c23c952e4c54b97f53cbc4e51e608c123d674bd3c28d4e6088ab74d1479ae334d13156f0f))
(br 94 (k 6 10 0x4bcbf146569830f0d32a67aa68389728f2fe4a264a955e82596531b21e2f88d4797f1518e69982fd) (br 99 (k 0 0 0x0) (br 157 (k 6 11 0x15749c93dbcb79aea5d3c25cd7a585b1ce4f2f1474b9262b8be3f8b7439ae54c86aa65b2ad4f0f09369a5e43d273156ebf) (br 73 (br 185 (k 5 6 0x55d1528c5fd2ca7a630f0fd9493a2fcd78697327) (br 192 (k 4 8 0xa9d35714d443e525b8bf8d8cd478a98697365) (k 7 15 0x1274c447972bc90f592628adc4a9d3456ec2c5a633505a5289729ccd374c58d9314550fa984e50ebcd65952953194927575758689728d73651318db32c591e4eac25c87f16a51a3c93a972f12e5aafc93a630fb2ee42fc2d8d8e657d8b4091e868c55c892a7a376631babeac6949aa1d79536b234d152530f989ae89e74244b9196c24e91e34f1625eb723cbf43e365d61b8f))) (k 4 6 0x7f4bc972fc1fe364bdbc8d9324b97e8f))))))))
(br 148
(br 126
(br 142 (k 5 7 0x29aada4ab924aada54a38972df2692851c2b14c1) (br 147 (k 5 7 0x2e4bd2bca38975b8912e646c5364879612e56e5399516f5929ca503493d1e53cd55edd) (br 177 (k 5 7 0x1a7252b45c95b614345ba3e23ca757b745ba46c5) (br 187 (k 3 4 0x8148d350af6e98b59) (br 192 (k 5 9 0x9b2e487b746eb14435721fcd947d0f2bc87a3dba3758b4f) (k 7 15 0x374bf2b4c897ea5a5ee2b069597ab9244694b64b4af364bd40d0e2f52d40e9a4b48d0c157b76f35915aa78955a91a23ca73649fabd1f6ea83a91235c895374832bd4a4886ede453e7eb48d96ea1eb39f2ea628869ba6d1b28fa0caf2cac5a7e542cb3d6149b6e95ab9ace374adb09725361a5e64a4fcaf43c8f95ec1965a0a56dd17ed90bf2b56e8db4e9f8b))))))
(br 134 (k 7 15 0x8f3044550f585bab748cc716e6892a6297e22b4b34c60c9c92a8f3f15a60a4b0f4985d5475672a4fd23a694a93349272bcee282c534cc742dcc9f91ad295e3289cabd4b4fd8d43dbb9d1826e9274556e50d55376b291d9451932608a3264c1a3a46d90acc54c13753f9c8a52dd5997a472d) (br 142 (br 91 (k 7 12 0xc514f87a4e314d12e4bcd66ca18b65c0a4c1fca35cd2677024ce50f455ba68abc4c5ae5c9a262c0ca78c8d351b4e5a24e70a5357f4e6f256cdd2e4c534d51b08d1584b93166f2d0c1374b55a67263897ac2d35465b1f) (br 82 (k 2 3 0x5ca8cc1) (br 163 (k 4 5 0x5446eb0496a071b49543) (k 6 15 0x851a2a330421d324294647af24e451ee69a1a26e93b2f069d35a516c9d97a8d2550d1b23c4558a47a17663758293)))) (k 7 13 0xdd2b46095a2b49d374af5bd0c314d1b09ba40cd92f662aac6c2aab96565a4693a6e8ddc092dacce425a81acaad19456d66c252f3a10fc8a972d67565aad348f9693754d9a97347c6ecd50231e4618b0331d1f5b88aabc8aaf44558b031bad9ac8ada073520759bb88797eaca4c6467ea1cd487a3e9fd1c8195e63a2a8dadd23988499cc472d5230b991a6a2feb2bb95998c0c375399aa46d96b92340e2725))))
(br 152
(br 134 (k 6 12 0x22b0f4e5274fca090f31d1a6ed94a8a2a31e733b1baaf3129e97192982b085698e5196b599ccb45182ea3ca3216b228ee2b29821c8c14968e4b646d9) (br 138 (k 7 13 0x2e45cb4ea993b9bab43c9575857254adc5caae638d12b2b9518c1d94cad655b39157585396e8c74e55a4aa6ec11266c92d2f8bf0ccad3048f26ea717ac7c986c90a51cd454a044ea94ea55c9326ea7cb5035b99b1b0c75d672d4952b488d574ad28e9da86dd336b23351b5e83cd64a936439ae68325) (br 146 (k 7 12 0x12d2bc23d0f5ea762e5592fe5a224a92e67e1a65fb2b5725ac72771d9cd1c34cb931d53ac90331d0f8ea6b511ba638c72d67e9cc7c6468e29c8323c96a54b9376b291832a9cb9375739a991a694d23c951c447c6d7ed9) (k 6 13 0x2dca3534c10d12068f275372e4c75b88f274ab4dcc726ed12a2b9518dd60ce4a1aa212681adcc1a3c3c544c897eb2a3eb79cac22de9a60cb45c959224a94e4852b6a7c0cbd9ea5b1b))))
(br 108
(br 134 (k 6 13 0x468bf5ad345c91b4bcb93465a3284ad35154696a11e53a4afd6ed64374b5a68fd264a346e5a3f6a28adc41faddacd84104b93769a2e68e374692e6b339) (br 138 (k 5 9 0xacaba5d1b44b53992ada9518211e4cc9cd3928a7d0636dd23642946b90998d946d1) (br 150 (k 6 13 0xb694a8fb0aa68da72dd1c4bf095ac895b6b444092aa896d20eb2b932a6eb22b0ada5c8a7305231fa69b74bf254b9ac85cc9c7134e9b25) (k 7 14 0x8f31cbf29c0a547d849d46dbb3518e478ab46d4e5fcf49ca6a71153275ba564a59ea541456114edd9caa2b926a255232c2bf123b1a4e9db742754d2f473429ba3751e51a46b9a096d3f48fb749a9fa919bb413067206d48cc11167aae97a65246368a232a82b92a69b8156c2aea732750c9ebf51e5cb76b325))))
(br 96 (k 7 13 0x2b68fc94475ba3292a991aea927a96a9aa090d2af3d8eaca28d5731d3b4762a8fce447e4a7eda43763ab28ad376836127a5862a4f46ec56722b495375396265a1379cb763a7ed6425a9cc95614750d6b90d2b59b51) (br 160 (k 7 12 0x3751f1baa6c548a9ba96c7449c348d9574e51f17254c9d1b8aa6a615614f49caa30d969615d45b97252d344de2aa69bb3926a4ae5a56e071b8e89cad254e04548f2b493d4377ad49a428f692a56596a736d2725453986b32b09396ed651d7eb44bd) (br 104 (br 172 (k 5 10 0x1619e98aa8ce51b4344fe7aa397286a9a21a9c972a6bf6a32d4d49eaca6eaa31d) (k 7 13 0x8db29ba31551a6a1b3921a66aa2b2cf432b397ea364e69b2d4d47e93d2a29eadcc8a5a8fa074727aa528edd9cc74aba6a8ea9a969912776d54455f22bad34a6e55892aa969bb654d67213d96b4ac89bb39b8c548aa1a7e83752d8eb2a296e2b2c54fd43673612722734d5c51b8a91b9a94d29e9d94da8adafd96935296c369)) (k 6 13 0xb726aa6a46629bb1f2ec6ea5b472ab5125a81961112c78f9ba3758aa8c746e9714763ea8c94b0aa2376ca10a819b4ad58cdd116b264569375a558c9d50d378e9593169b1525b0d)))))))))
(br 96
(br 142
(br 138 (k 6 14 0x1374849c8b3314a498a2490a7b6105d8f4294c8b09fd2728b22968f24495294b44486c248662b908d1e4599c9394493294972dd) (br 143 (k 6 13 0xa8dbc8cace66aa36316331d139cd5c272bb2e4a75b93654863ce6322d4c7536a34b2a231e332d07723c892bda2669bb0314e65a269797654571585a2fd) (br 93 (k 6 13 0x29caf20697abe3f91e2867ee344a952449324792f4b5855e2832d2bd3ed10bd40d2d4f9562432750c9b5395e1e4495bb74278bd978fed7) (br 148 (k 7 13 0x6ea045792d472f4b7294578a54b90343d276b8a344c95658b750c9b6ea4c5e94a344af37526570a74a88231cf2899842ad964298e6e92732c4ab44853752675126579fc2552116aa31e48d2f4721214c91a9544c792588c9d7424b48d51efa28c95264bd498953063da565393663a8d0289) (k 6 14 0x27daf1caaed2ad31913eafce487a5a9ccc4b48f23895257e725a5399092146e621c6333d0719ea724f6622de436f0dd9ea86b09724f52d989fa4f6322de436523298a435b262558c716c832ae7b51)))))
(br 148
(br 137 (k 6 11 0xd1136afdbc4f91e539ae53d2d3392d47d7650d192a55f4b232a1b1c978a5868cb8093950ef2a68cb3655f5ce432724a8c93703) (br 81 (k 7 14 0x25d1f22a8ccb503126af04695e3919523245128a88f4988124c8cd653153b2c8c89f23c91abd9621a5757d72564bd4c54ed90da2bb024c91a50cfd235196c85491b6f43d1b6588ca64571b65a23292d2d3726e91ddc8cac29ee053181936d70af44a023a8815396ec7) (br 74 (br 82 (k 4 6 0x93206d710f53926cb23e57b1c98a32d9) (br 76 (k 5 11 0x92a7a6e912688af40e028cd6480a33810fd2d92db1a9a40643450cab9) (br 70 (k 6 13 0x578dac59aeba9835d6c6bb883951ae51f0697aea20e04364a9be8af5ba8e91d1457a5a81893659b35913fa1a36c1a5f31) (k 7 14 0x163695794dc714845693186a428a9fb4d0b7c5b4240ebe418ad2455f7d2428cd945395e1e5195b9525c9d462caf3f69a2d4ddbe8933a8845b92616b5f2bc83408b45787ed6581514b9246fa2bc8316921b288c8645b4dd212a5454c4912e4ea3907148526539195147d244a92e4ea51)))) (br 60 (k 6 11 0x8792eb2a4c7ea2b2d0e2bd47c879764565a1270f46cbb5e88c9fb5959d3d81b5c1dcd723e028f856a9481539262f49348c8d44b2c2d5ba92a624dd215ca3238b642f52d47d4e3a9b244a02c7) (k 7 14 0x35c4045399641a32688e6b249e940723497b59d29a5e28ace9743d12dc3f52635d6f4d16e71172568fd49d261f54f26c772b53d4086cb74cb406462bd6e2f56532cd94b446a945797a659b2968d952df44e64e366867eaa32323eb72084d95a139035915e93a4d232dcb29966ca5a13a465b9046721)))))
(br 94
(br 108 (k 5 9 0x29490a6280989506322cb192a87d22481389faa713e2a8723891add) (k 7 14 0xf266d051f15750e1e4f932af9311576395727283254be7a35d764f4cb3352f8fc64505258c87d4c8d7375768fc848c97690a3efd1121e5416e8391649b2266254c544f5514c91928ad2349213345199a9b1544ca3463c64fdac93b4df4256433513aca2463abb192a72a0e22dcf51548531c482ecf5514c51527663a6e9ea632128ccdb2889234713f69b01))
(br 82
(br 160
(k 6 14 0xfd484272d12b4b93f89a1fd272b8c2344b93a8992e54f1512e5793ebb1a2b09279e91a98a5a1475d4f6327eb648ca628aa5b1f)
(br 166 (k 6 13 0x264d913b80a7a8f88d6cc854503353701af91a5ba4f3915980aaa5acc52d0f24d91a5b9014868693c548094e5dac298c34fd) (br 184 (k 5 10 0x484b9344d915a66abb314e52d2629ea026895b153f50d) (br 190 (k 6 10 0x9e92a66c6521069909464a8a9669213f490d1446aab394f6b30119abb0b9aca4315202255154b64e468958c9fad9) (br 202 (k 5 10 0x2bb196352d3f50d455211394560290b342b4fd809b25862b59) (br 208 (k 5 12 0x899599e99b191fb211195667ac695a31dfa86c048c9fb1f19abb243152bad9) (br 214 (k 5 12 0x163484953345b931a3ee48f9766ca02c69fa8aa1a66a647ea1a690ad3f6025e67a5d9b22e62b59) (br 220 (k 5 7 0x1391e5311fa8ac849ca5a90a6286b342e5618aa028c9fb59) (k 7 15 0x119585392732133490a728ca5acea2ac69fa8699a9920296a427ea1a690a78ca1a8aa42365153f4f266a04634fd809014b4fd9e976485b20b6bccf55d2726ccb62b591a28a9b2266029ca623648ca2a86a5479335023f521456b3c5)))))))))
(br 160
(br 70 (k 5 10 0x3747f25a81aae6695e6eaec6b99a6e8a91e62a4546da3a4c90a3263c7c3452a989bad9) (br 58 (k 5 12 0x27ad11f5610cd4cb74b927a6ec953113d93b12389524953d1c6a32d1ba68a7b214645d9b2fd) (br 52 (k 5 9 0x1ba65972991466695c611ba90a5a98a4a7eaec92c7c519fad9) (br 46 (br 108 (k 4 7 0x1f67afd2e5191a293c5531) (k 6 15 0x4b49eaa2fd484334dd29c254c85e0f2a721872268994e4792b8c31511b4362a9325a4c62b1f1ba96a62868d7375fabb)) (br 40 (k 5 10 0x4652114e5c89a2b8c3151218aa4c8aa7a6b9ba66aec8ca8a9dc7c8c8f290946d9) (br 28 (k 5 9 0x4a9ba32972a72ed1f3645daa28f8cd4862a465b243521242cdb28d94553d484568daa3336fa81) (k 7 15 0x5451f19a90c54d92b22dccd5d8cd4f526a8a8e254151e4375329cb35218aa3e3f4dd6cd948fa2a6ceb43362a265699ea3e12a689ba36a05233f5b34d2a2a38c24952d465219e9754853d28c32b34158a896a5521545193f4a36cdf48a9b22433d19b15366fa454d9d68d947c5699b15434fda68846c897374b9498bb47cd99191f16c8aa546cc84329564ba8c56a5a369fa79335022d)))))))
(br 76 (br 178 (k 5 9 0x4e5213343753d80a5a1fb01544d990880df480bf52d2ed3d8c8b94b4dd3362b59) (br 184 (k 5 9 0x3125cc0569584d92026cc853909ba9b3d456024b5a29c8a69fb012e64359) (br 190 (k 6 14 0x6067a86a4a5caf2a2c045cd856915180a2a96ce5213340dd31e734d243453f5254660211ba6a6f014b5199e8fd35ccd5d8cb234dd33466c862a4552d4843ea9a968da1c8aa3f9bb253f5b359) (br 196 (k 5 9 0x202bccf52d514bc97996bf49ea031948486a5a7e875255392e51543602406434d) (br 208 (k 6 9 0x1394849e9bb0119a90c54d91766c87ea42d996a2a405156e99a4513d90a72374fd6c89b18c6eb4ab73f6034d) (k 7 14 0xd9405152426ca028a9d480a7266a5a908d954501335218aa325d2028a9b28d22a4950d455b24553d366424852d9c87e91ac89bb59514acea45babea8ce4b91bad980d34365fa8a8fd495ba668d94688ac04546028aa5b391b321a6ee47e8aa4d9215b939a387e9bb012324069abccf48ca426b99abb2431512dd28722aaa2469257eb66b3ad)))))) (k 5 8 0x45712890abc06428ad6455e0296a1a8ace457847997211e55657caf5196ad9)))))))
(br 108
(br 76
(br 134
(br 148 (k 5 12 0x3235106eaca8758d4dacd84518fa2ab44611a4710ca468a253a5a91) (br 178 (k 4 14 0x1bafd96aea65ac2a19619ea3630a02a8a2b59) (k 7 15 0x24d8f12a9ed1d2316a3156d9691a6e862cb4dd64522534628823291251246a22d4a2a9a8ab76022a45494428ee46528a8d27eb48ba91cb457b75a35908acb591374bcd45011bad1ace2412f96a4a9ca9a4e515534c36125a9ca7ad1ac8a6ce53d8096d4b4fd0893454dacce6a37d2da488b0a3644cb551615454e42551a5ad356948c53596af98a9cc549cb76b371)))
(br 128
(br 166 (k 6 13 0x344da4e9fa790a7294f2290f45298a4e9fba50e217475295a24a87714a892554e65892d0d514d4fd1498b7d24612ec5a292a3f54b412b2a38c59aa468d1395053d539235783cbf56d50d355297add) (br 94 (k 3 4 0x454d7314dd) (br 154 (k 6 15 0x694ea5c5d2344b9aefd1b489112a525eba95e6998e87a96b18a531eaea18ab7e87362d6123cab31e72dd121be98e9bc8c65a6f15) (br 160 (k 6 15 0x18a3693a3a91a258ba27526adb0a9704ac9ca9bb9fac2a9423d4e5789552b745d5fa92a7b231594f4fa3691a6e94b15) (k 6 12 0x469fa9c8d19e98e97225230fa46b1a1e67b1524eab9a6595755b67229dfa0975393e5796b39a2a2add28608a2d93b3d939524f5fa06b255ba51ce68a90a2aa50a8d667aa2a2b71)))))
(br 146
(br 160 (k 6 11 0x6b67b592b3854ac9fdb4539064787b3f46d48d2a6b92b62848cf457a1dbb7912a629796ee445649353902478911ec55c558a6b88a922a935cca11e5e95f59515bb61) (br 144 (k 4 9 0x256fa49a8a34adb4d1135911335) (br 168 (k 5 8 0x18a9748c8912a1752d62d3462af43296b2912335) (br 72 (k 6 13 0xee5eb76f205d0d4939a6652154e5e95eddb086ed85a13e98b5907d214752adba5e885a6961628e391) (br 40 (k 3 4 0x5154d32244d6539) (br 156 (k 4 5 0x2b296a047e9ba34ab335) (br 64 (k 6 15 0x1631f5a144d45023dbaa28fa44c9c551fca9316c210449cc51fdbb615b78230a5eadaa698a3fa6b613f743592b25656da6afa34a3e8aab698a54d66c391) (k 0 0 0x0))))))))
(br 144 (k 6 11 0x1e48d478ee1fd2734c8d3e8a52ed06d107d5b5a2712369c9965aa5a1452d235a28911a9694d46d399eaf2295155654d1b4b54b48db6a5444a2a274ab4ba1e225236b84ba2a774f54ec5) (k 7 12 0xa76a4951c49ca821c4a24e4f691b144d48227a43e44295e6824f5414d52238b743756d44c218956390a6ecf4314953767aa5d16b22466ed667220d673756d4ac6ecf539a08653753d9ab444a4b0d058a4492a6e91b26aa6a7b394a5a315)))))
(br 94
(br 126 (k 7 15 0x8ca9cc535cbf2525f8ee4191e185015388126b015ca5c948e262a825048d809b45464a8ca03850e28ca03690911c6529aa4a24ac553e82545418ccfc62929c2a6ab6a034d18a3893544e02202bf44e32418c75cc8ca5) (br 81 (k 6 13 0x3d9c4972a57f25455011254057e97c645fa367d11a38a3c2632548515af8d30e3432bae492a4280a2a4947b61515b089d2e6ae2352da6832a5c7b9791519c8727e36c5) (k 7 14 0x1011c480a35314b52915f190b924c9d48c8927c916288124c91274e21129f1c493244972ecb969840a9c7721cbf27d521124ea9cb92fca3a6a34a522ecb5214dd409c42feb6b488938c651f250a240a62908a727cbf8aa0213e5ac85013885fa5f27202712351f1b)))
(br 82
(br 126 (k 6 12 0x611063e91e282411f54f01061094412067a97863d652d4a4f24e626dd1225c49158e524ad3d80a544a4b23e92b1914b1751328ec24d602b9) (br 141 (k 5 12 0x23c9528ca6a7ab28d14f66a0eea732c851e4a3469a7214b49eca44b48d518f2174a31e67b15) (k 7 15 0x46b46eaaf95e7d1016b95e8923d5712d68b3aaba5444a034d34248519afae43444ab7446a869393149e1f0147a5a9488f8c92128d0b2f0fa4a9a25c8a2a3e5166a8ad84354e57508346abea1d360296a5211f614e4398dd1452d57946550791adba3e92a28caf809a28d0e65198e4251553103612dba16544b6dac2a7a4adf49c92b712daaea7b414a632cb)))
(br 148
(br 70
(k 5 11 0x11565d84712148f21a8ad348ace423d3186a325190daccbc6ea2a98c6c6e92afd)
(br 58
(k 6 11 0x242ac8b5214912549d92a3c4291e4892a548a6a1b5f15d724358aa315949d134c523869254344d4b6328ab2c90c6c4e89d11f62abcab488c53752a4650d58552fd)
(br 40
(k 7 14 0x2a4b52745b1c4428e2454845a90a489a34d59448d64214a92d491485277d0934e8fa6898a429525a92225d1c535469c91565a362442c8e2c5374b97ea43230a75c9a25195e5348548919434dd1f5452453a2149d549255aa4281)
(br 34 (k 6 11 0x10efd46d4e4f946b9122375029d03dbf4cb1c502c509a4e9235c5611843da45fa464d196a2aa90814853165a36b5) (br 28 (k 6 9 0xa34e52f46cbec9448aa22095230a82fd2b21ed158d892a5c7b2372337596254b92a5fa2bc974554681) (br 22 (k 6 11 0x91184d14845ad3468a622d69b475943753d4652549df49ca4a8d8dd2e5fb2323335092a5c6ba267b48cdd658af3451e274a91e5fa454972bd4681) (br 16 (k 6 12 0x4950d0c2489a290df46e8da4ea42152fd18a5c96add2744e9a26dbea04b0891275a224a852549d5c8815446127b215aa634d0c0ab25ca04915453192a2a8c9fb35) (br 10 (k 6 11 0x2d4a916a54a4d650d1184916b527a109149df49ca4a8d9fb231fa2d69b471a290cd48d90d375962e495a32b5478b9244952bc9d2a5fa15e9e9ec974554681) (br 4 (k 5 11 0x1025190a4aae4913449d2d48aa327ecd45496a3f6462d78a3f66b65) (br 64 (k 7 13 0x4ab145ca145c9b491344c0a82a29229d0c546f5ecca5669ad489a3617c54a5cdd658b9244b5478912a49d7e85395e7b4549751df44892d2d4d1aca8a6f5855a47ed344e90a519fa971fa6d37515bef1428d724884ab75191958a214fd5496a4ea421724e8f4929e46893add4b4b5a6e544b5725a93a62a7a6e9a28ccd4256b9274a97ea428ca2b65) (k 6 11 0x12c184d12468e90df440d968d861245fa46cfd25c8c48a82309a2908b5a6891504613452116b4dd68d14872a931a246cfd918fdacd942464a8aa4268a3335)))))))))))
(br 70
(br 160 (k 5 11 0x808ca68a626e8dd7e8d190a749512a96a0298a2aa919696a4228d2142a32c5) (k 7 15 0x21a988dd346427ea747ea548da2a96a42c521a98a5ab518a56d4d48e026e92198a5a2ac7315663d0d2f4e6324c50a2d48c96a80cc4dd3451e8a9218d8dd2a5fb351765189aa8c9ca6a90a14869029ab2d8a146c54b5355a95359))
(br 154
(br 52 (k 6 12 0x172478f64ba746d3752d152fd1212434509f2e8dab94dd968aa362a4af2d43da75462e4a9275fa12e42946b92bd1e81) (br 46 (k 7 15 0x928dd80a32b522485244d11fa96aa451a36909fa92a74a69bac50dd8094b4f632968b99089ec652142a723753d4052d46485224913451e1ec8916a54a5a9ea5d464f4d13752d8d825c5f48cca3c9a26ea02b92bc5caa49d7ea2a81) (br 34 (k 5 13 0x80a2a96a32172a2c05694e45cc852d13a9ec6502cb25aa32149293a0f265154855c9bafd) (br 28 (k 5 11 0x4e9a213a7124c795a97254b2c2053a9ea8c274a92e5028a8da851522466537572fd) (br 22 (k 6 10 0x2a4912e45b5253753a62953411221b526212028ca2a7edc425c9327c7ea5aa35c8713753a164653756a45552232cb2158a81) (br 16 (k 6 12 0x236b528c85244d12e4a927454bf462972930a76e832ae4dd1d4a97e88dad4a7244fd368809fa412453a81) (k 7 15 0x28c8ac6cfd13a5c479565136590a8d9fa4b13a5ca4c244b5344a92e45a8aa5cc852d0b0904914ea7b196589d1b50a24a5ca026ea5a8cad485244d1478b69229d518584ca3c9a2809bab94f45c8eaa9275fa81122314d12a4fdac89d2a4c5a08969bab91bab5314a9101209229d13a54bf50215)))))))
(br 71 (k 4 9 0xaf2fcbb27ca3455192144064e3fa32b9) (k 6 15 0x54848a9c9724c9f2549d2a64a3753d2764218eb68ea9d2e632850794e53f628c654a5a15ec52e4639093f48d3d8cb2c4e92f2555e27a9d2448ca554e246955d8974fd2354bf44e952af95ea3))))))))
(br 128
(br 94
(br 76
(br 110 (k 3 6 0x25263c9d0f4551b) (br 138 (k 4 6 0xcb46c518f46994469d048d) (br 82 (k 3 5 0xa731ca31ac63976d7) (br 145 (k 4 7 0x11ec725c5f1769f47caf) (br 166 (k 5 11 0x2b2b69723d99483234a09725117c242832347b1dd8a639a69705d3497289) (k 6 15 0x24ca32bc25e92a367d1fa89a0c7b1dd8a6389790e90947554a5136591e32cc753823d9727234fd34cc5c2a5c89))))))
(br 68 (k 6 9 0x2349792750c669c48d47c6c669a72521e4f91963a5e235baad19a25ccd2b51a0e633a74b5334e227c9720d52cb) (br 84 (k 5 9 0x9f9389f818bf8d8bf87b2cba91562a8c44e46b494a6bbf4ad) (br 92 (k 5 12 0x9728c4a5fa25e329d093204911f47b28d2e53b144eb5c46cad90a2651b1c7e95ad3) (k 7 13 0x46d2528ccb26aa6bf4611a67e8639ac613145d8c262a06b23f43150359c492532cfdbc9a4b48fa2a94a9888f26c7d314ad4894d37491248490da4b94a912c87eb2cc218b4d2b4fd494b491a9134ca432ca32da48bf4694b8972f8ad5292591c644086e9a4a54c491a62234da46cfd28cad31d4a919484899aa548e3271)))))
(br 148
(br 143
(br 152 (k 1 1 0x12f) (br 137 (k 4 6 0x1ed7f0a59ca8c8f32d2f) (br 167 (k 5 6 0xa59cd8c5368a90dbd2f1fa9c9ba3f5195554b4b) (br 187 (k 3 5 0x81ac69a9a745) (k 7 15 0x91246b927251dfa6ea949a8a5375fa3756e5bd9657c62abeaad2cb1adea5cae725349792a5f4514da295b60d2b58efa5356e9a8cb529214bdba91ea43f535529ba91e7ca2a4ab09962ea5fd15477ea7297a43952c612f4529547a5976516062dda78b29ab4a46529bb81)))))
(br 129
(k 6 12 0x225312728da947eae452a6244aa45dd4a51527566b6294ad226d2635355de469895f2dcfda6b2c52aeead851ce646a6b4498b4c4d55b4b8fd2746d1fa7ba68a32fe46c5)
(br 101
(br 135 (k 6 12 0x53d6f57caca4e98a9f7368d9b0a7a5e4ca3e2c58696a3a9e98e0c3764e5869e98deca69126ea631b) (k 7 14 0xfd2de8996fa78a6a042a51935a425fa955f4b0a94f91e4d4b72265fa9468b75234c55e3745f94e478f2a54c4e62bd2f2fc3c8af5f90e75126a3add2f27169534a0a969691a62a3093a5ca55369698893a5cd7bbb1a6e851a94b9314ddc094518b5927b274c46ee0772264dd224b92b4a92d6ca28c98aa73b1b))
(br 178 (br 59 (k 5 12 0x49d1b29ad328ab4a969089191e5bb754b4d6724e6c252d39a1a9a314a92fdfaaf) (br 52 (k 4 7 0xdd25cd134c6e97e5498a68a9aaf) (br 45 (k 5 8 0xc5344a91a2752949916e5192357cbf9ca9a2b2d1979faaf) (br 38 (k 3 5 0x15948d35234a5) (k 7 15 0x15a87152448bc714845691438a42512b66ea46991528d21e8da954d18a16edd9caea4e6c22b4b728d39a1923a68a92fdfaaf09728d023c8e2449a2548a95351a5287f17d324bc51a6f43534fd5788c4694a344a93f55e310d3534dd4c8d14c4b92894a4684cb74bf34c4cb44c52a55e3f))))) (br 185 (br 59 (k 5 9 0x28cd357c50d4f44e72ae8b494b39a594f16f2f50e4e2a5faaf) (k 7 15 0x4e49ca872712322522316b252a62af0d343c7ea1eafac8a1abe4e89a639d24ea594b5dd2744d315794bb90dd2bd3252e0497a4a375fa3114a3f4ea52d0f302af11357e75323f25e9296e3f4ea5293493927698b750d2f21ea3494fd0a56e94e3e922c0a65315796c98899a5a1e4e64e3144498add3455e69)) (k 3 7 0x3f532dd244a92fcc5))))))
(br 154
(br 99
(k 5 8 0x2648f1d4a52d444d32dd29c1bb635153190a271f)
(br 155
(k 4 6 0x2e525206549728fcbc2a55f43)
(br 92
(k 7 13 0x5a98a9340c44a4698a9acb1234554d3f4ad49a0648c6d534ad65a6498a465569ada9231974dbe899536c25d15aa68797e824995414653225c6d225154c76a53531a29a41e44d1b62a44a4698a9a75036932a31cc97659a2a5)
(br 85 (k 5 10 0x1fa2647b23ca36897e62abc2d4a98792e56d5e51b2c4bdbb03) (br 162 (k 6 12 0x32d2f3f4344a9aba867ed6c6d1a256a5e9ca245e55b6595b6ba94a58ada1d63486b23f6f205d449aeacb7a9914ad19cb7489a9615a52a04d19c8c514a62b7465acd3531) (br 71 (k 5 7 0x993448909d6886bd6c4cb756a568b71270f4654b61) (br 197 (k 6 13 0x992fca90896ea2a91ce57946456489265396eab68aa9a4549232cfd2b90f4553932d84bfa5e43d9673) (br 204 (k 5 9 0x2daca9224694bb90a9b694b9d1ba8a94b8112e44893ac6994e5ba8a8dd528dd294e761) (br 57 (k 5 10 0x3e92252af2991a4891faa94641ba7d245322e91a454dd4094b61) (br 50 (k 5 11 0x22515534dd0377027d5b48ca4456912690fa3491948f0c43eda48ed532264893451a9d) (k 7 13 0x1d43a9f49117ea514d37502374912753252d8454af23ca7248e322d1395e532314bf2b491349120f5528c85364251a7a99174750dd22712bc9272ed03456b28ca7281b087c2a519264fa22522374d21029cb75155348aa9a99b091a4912b2fcad34672bc9128c82aa64488aa52de45da068ad646ece5191396ea9a8a926c23b1794c869244a544a322f28ca72811d444a728ca96c257)))))))))))
(br 82
(br 166
(br 92 (k 3 4 0x1fa8796ecb) (k 7 15 0x3f51520416c9720cbf19add1fa4a95a7921a8a8a50369034a06d2590d2188dd48af23083246c4de1e8dc354545531149614dd4531cf3591362b4fd2dd966b98f3916e485034f6b2bc89b2de72d113b90a2aa2a1a2423594663adc6e9aefd18e47a6e7216e2bc9531cd77eabf39d487ea765babf3943515bca644ca364d865d7ca34693b2668689))
(br 172
(k 7 15 0x81a3cab2e4c70b931cd63c8ad5f99a5a57756d1515b31464c7c79148ca2a15e36a98813768a32c9da061a638763991546cc7d296c5164e86a2a9da5698de43f55e3f6763f607630aac8cdd45672a992f2bd27a588d9facb2bd57a18cb55d65a2a6254cb9515159dc845793681abf37)
(br 184
(k 5 10 0x4855515537732b4cf51945531079b48bab2cb728cfd5489e9faa927a97947994c9638c97341)
(br 190
(br 178 (k 7 15 0xc7504939fa31e46de8a9e1726d08d744d3bb4a2a812724e6827e8c2c8a42bc9a26918e68c6447d85375159cbb216a6ea2b39dc891b42c2a2b39d4913486f24e4618ca6424f236f44de85854567290ad231e32890bf3350286aa46598eb9) (k 5 10 0x713f4612a499464b91753f6d24caf2516322468aa04a99c972691753f55231))
(br 202 (k 6 11 0x58575262b0a32ad091b43555a59b3927286a42fd155204f22cb32689615d4fd5487e9a47925e91a2aa99c9458c97341) (br 208 (k 6 11 0x1752b4cb2632f152aa972bca2b6119a568d749c9b2ddbb3927ab6c645a4dd9ca1a264a99ea42fd06ec9d1fab8baaa4992e5274665e19b0355c93b2e3637672375fb41) (br 214 (k 6 10 0xb92728d9fa3173b43ccda396fb91a24bd12691199eaaa4670abb93955579435ba8aa64166728c8fd4652228a87b2cfd2dca35492f2338527add455322b57341) (br 220 (k 6 12 0x1153753124245672224b998f149e9699ca328aa634709bc4d759caf28ca1a9091b6bd6d4ae7a98c8c4e54346eda48c9531dfa869ba277995a5199e93946d9a2e66341) (br 226 (k 6 12 0x334dd435854545851b28d525c9341728cab4713f4486da9ea62b499a8ace5025a47921a55aa4b9a09191528ccf44ee464df0b394545ac853365) (br 160 (k 6 14 0x3f45699a639e44bd43b48ba7eac3a9664d112268c641c8b23f523455023cce45845d157754e5960fa6ba756e518bf26c957eaa47e9ba24e9cadab1a3f8f48d47b288ace579464d29921ab9) (k 7 12 0x232892e49c9525ca322b43691a5699b393f71e23f393f6464e4fd0bfafade8e81172549554e519c7840973399191511a6ece519a39a49e8b72e57990a1aa28aae15939ca2a465394568e11f89946bace5154850d23295cf64699)))))))))))
(br 76
(br 160
(k 7 12 0x4e94e9748d4d45425d9681ae4a93741732356d15374ba5dd6316f452e69a1bb5951d1bb9246545394ba9a8a831e7224b45ba535233758a48d155155240ccb5cd9452d755650d4f62aa685798f5923f674f6462968fb448f31cb94b897ab24aa7ab72adba69)
(br 84
(k 0 0 0x0)
(br 178 (k 6 11 0x1a253cf48ca7a86c8c4ed3790a8a8694f63e7b5b0454dedec08c7ab93731e724e68a86b7515179b68822ab02a29734d) (br 184 (k 5 11 0x16d604552e57918e314b52e54b31d2e314d14f69a10c9b31e468a9bb59) (br 190 (k 7 14 0x2450d314ad3745158a515ba10545688d1154c5c0ce411a6eb14c72b4d19cac3a9146c8a2779139455218f96744d2149996b903ab4446ad4d329c86a72c531d2e2375b448a2a1a90922d12e44952ec5a68579658d5dc9b31e4655d99515811455ace50d6e84b922c52ec8f31cdd2be2b59) (br 196 (k 5 7 0x5ca5c56a2486a7a63c8d1527add10d6293a5695747ccb645722b339435bb4d) (br 172 (br 110 (k 5 10 0x1550699caae3acf575272b0d342354d9cd14a6c3515) (br 138 (k 2 3 0x181554b9) (k 6 15 0xca3ab0a4698a419964794e5a90d5ca5c56a24659ae4b93e5790d4690d3a98f2327290a8a86846a5c7b3f50d6295a32d734d))) (k 5 9 0x4951508ddb58112e3dd158a5155a2376d515a3392768f9964bccab9))))))))
(br 160
(br 58
(k 4 7 0x9d314a9196b9374136b7274ab689528d)
(br 52 (br 64 (br 110 (k 3 4 0xbb4e92369) (br 75 (k 2 2 0xe2d1) (br 152 (k 1 1 0xa9) (k 5 15 0x47cc70cd09b5699a6db486a62b129c9721b4862fd342c93663a3f2324aa6a7b15)))) (k 3 4 0x4653922a9895aa9)) (br 46 (k 5 8 0xf28cb4498abea90c53c84157cc5548c52c862a4d03146cb5c863c8e3281) (br 40 (k 5 9 0x46965336d2790cb29d9a4e95a6ece491c6449996b9) (k 7 15 0x314f291464918a32b662a90bf918be2e52e2762a9883d8daad314952e6ca18b231525195a2cc55311b51a56d691b42b4fdb2c8c8da4b150bb54ab28c8c6fa16f454542dd234555b690ab39272c4ad2592e69a6ea0433456d34f2235525c8844c5528c92317c3c8b25cd34548b25ccc451c546d409ba2d1a26e98a139464f636a04dd5683151a795a5194893145456d957d2628d5497239)))))
(k 6 11 0x314dd2b4d10adac9a27915e658b732d8a5695919a4e965a33918923e3e32d1b2ec9b28d9a6b9ba4e9a289)))))))
(br 104
(br 148
(br 140 (k 5 9 0x21f6513f97abc4fd69498fe5dcb51f40c93a1e81a3ecb) (br 134 (k 5 8 0x4fd2716e97a9b651135696e43e5e37672af24e69aa23152f5b959244a5b0cb487a2acb) (k 7 15 0x13d25ea6d945ba5ea1abc6998a9a95a58d755856e97c7ca88c55b9358d8a5b08c511a6ba8ab72965f2d0f6488a349a3e1c45118c8d4eb2cb0a8228b22968aa468b2a6449b42a394aa350c328ea4694a62976b746c5796ecba68911eca524ecb121a59764864f2f46d43ad84a91a52adc449269946ccb6ea631d17e9091d4c5961465fd94cba192d40ca597e909974f35cb2a0665a6f1d9c9034b63715)))
(br 138
(br 142 (br 141 (k 4 5 0xcb4b53920696d8465a5b31) (br 101 (k 4 7 0x18c2768296aa4932dd27) (br 91 (br 84 (k 0 0 0x0) (k 5 15 0x13966946a5a7ab0aa290a64613144ca5aa524448532489e4a5a42b9)) (k 5 9 0x932bc24e86bf8954dcb9518af4b503338bf3dce44dd3d9cd348f)))) (br 82 (k 6 13 0x916059927adab5286da4b92a428cad265a64d96e52ccd35d3ba09556756db28b931d1b9ace4c8aeaa5a9a9ed84348a2264b94e682586ca5a5395066b2125a2a4b9a0a6b31) (k 7 15 0x4e51b0b95b8ad335359c83c9729cd05318d8b4d0539224a0a72b9a6a045a4654b69a0cbb6cf4b91565ca37359cac22dcb907a3ccd6422a4376f23eef4535694e69ecd242b911b5359a4d697a911ba78a6d3d554f44a398b287e2c29b797669e635794b76ad49bac2a7b811977710d5b9554367265aae48e873b196a1a36b0c9e8299)))
(br 98 (k 6 14 0x9dae69986d04a0a1b3909fa46991e469a0a9a9ccb48d1325bab321041a26994b89950d399189ca667e4bd3946c643a9458ccd47e90d5b83dcb5038d899484a3ce559a693946d131d) (br 143 (k 7 15 0x32c2bc9f2e5325b99627ad332cb7a68a537452adf0b3954465aa33106595b3524cb74c8cb2b4932dd1a34d352b52f32cb752c8465a5e27298d45358ecb42e66aa0a3a23c9cb1cb9246bb5b8a556857d5d3f12e57c0d9697c649aa7a4d4759c9394d51ab093590a324b53b4d5615363afd) (k 7 14 0x10d083376829ca8a24c5d90a1a8ca6448532a8912548ba40a625f4c78ccd490a62435719c9524e52f4d632a528298919ada9b1d091ce5324684cabe1a0974e5326ebf48d5365a988b2a642665b4129b3d908832e4abc8c64d575fd434e647412353f4c6321325ca5c353743a889b2a7b211394bc666a206991e4b913d145324e8925cd3456e5e8da728916f313763abb)))))
(br 84
(br 140 (br 98 (k 6 12 0x48abd0328cbf2c297aeaa1a4a9c844c87ada04a0984917e89151a5c2b4a3ada249794747e82205412457a24da112f40aa35951e521969ca5e56a04911866b3f2865064a2f44093b417ea7323) (k 7 13 0x1594cabf3f4c486891d0498c7492af5354ecf428cb752a624964644892de5bb15e81a1e9d1bbac959be953a3a6a5ba9c4b94687a4d962b4b7495a72916e9793f2965cd5c4f96e53c0ca3658ad4e52f66c7c4e4b79894a91ab6bb)) (br 102 (k 0 0 0x0) (br 152 (k 6 9 0xbb32c8ec7c4a9471521a8a9474d51d2f64a40e362269d24d0d4745f92a51c559624a9eb2c92ab5af29) (br 148 (br 105 (k 3 5 0x125474a55dc51a1f15) (br 107 (k 4 5 0x2fc86a9465a1b232248d96e928a343d9715) (k 7 15 0x294972dc4a97286a4a25ca58ea745e45955471434954b9259fa9c9e889a049192a24546b293a3b151511593a932868d4408ea5107b40ef47ea3ba110e40ab29ae4d2e28d254351251c4f52f4085ea5d22a0bf4b1c95359f8a0de4a0c950d918bd17e8143e2ac5))) (k 3 3 0x45486a951d)))))
(br 92
(br 148
(br 101
(br 98 (k 5 8 0x408e2288a34ca5c4fd2f47d2e8704aa04bd4ba7c23e87254791452eb7) (br 68 (k 4 7 0x91274328f64897a7115a5513e63) (br 138 (k 2 3 0x9d484a3) (br 143 (k 3 7 0x3f55146696b7a5d3f) (br 58 (k 3 4 0x2fc8727cb7) (k 7 15 0x4cd6d47038c7443a4289a652e1b88744cce21c9735ce62955f265469312e4991e24d7e2956e4316e8e94a2951d62d264d126b7a4e399465353187a065724652890a263c97e9710e8994a671cd26611ae5f90e4f96e6b))))))
(br 129
(k 5 7 0x2fc98adc48d3f92a727eb5c92ac25ba728da5ec5)
(br 143 (k 5 7 0x2c25bc85192969fc942dda663a426ebf42dcbf6994f62d81516972f) (br 94 (k 6 13 0x31469a32ad161556421d62b1b09d44d8e519a662ae62055150531dc8bf2f70f4ff5617e814c73b2506ea1c5362d26316b252cbc6b98e53840a429735c9f48d8afd) (br 150 (br 52 (k 3 5 0x1212f286bf51923715) (k 7 15 0x484464dd31d4ed591b2dd8a5da04978e48d9d463a94488e22dcd30ca388f2c54089518a569ba816ec17d0e898d62f1c4a246cea52a4c7e881186725f4b75665e8d91b1c94a288c44853212238a652624e3a2894a3f09bc756e28f1d8da5e315fa3f4a24bd4a4d)) (br 192 (k 5 9 0xdd3158b126374c51ba9318a499350228d948c94d274dd49a646294d4e6ca69) (br 52 (k 3 4 0x9962cc52327ea4365) (br 38 (k 4 7 0x294b2b162b98a52a4c216ca75) (k 7 15 0x18a810ea450dd4096f1d28298a42a528290a6462a3a3a94a34cc51ba992950a54440d854123b314846123a511ae6996a6ea64699baa5b285731462dcd1ddc961545314847123ac598b7313a51051a88e2b0a42992973a9318a4c9615c5214c43149d5bc76ca274a224298a4d4a3113212238b3a9905ad949567532389444c495cea95263f)))))))))
(br 140 (k 7 13 0x2ac98a7ed3226c7146a5a7e4fce681939264ad17a9fbf498a82b76992152cb73f58f1f23e4b51f639aebb0a0a4ca74d51f12221d6340a429aa8224f2f47c9f5ed6d2e13e5ed6cd744850448af52e4fd6cacae2a0d451f9f9352f646c5) (br 152 (k 6 9 0x12543431ccb4b63a10b351d4bd90c7c8e94abb23a5ea6a488d332d7e4a935474bd29442ac29ca4a45272928beb22f51d4d64315) (br 160 (k 6 13 0xdd0b09bb4fa59aec0a765f92d376b31525a9d9970d11542aa23155196c744da9eb28a6d3eb62ae9cd5456a7379375258a9572b52d5d8ad2fc9ca5f4f1babccee3f21) (br 144 (k 7 14 0x15527e3a97ac2a3a2de9a12e991d4bd91d942f45aa66c21323a93f40cb4b53769e27c7f44d6caba9a6597a50d5b4dd85586d20f7225664a2f4cb494f22b291b42beaca9baf6aa6ec54628f249885abb0255cd22a335474a596aec5b89796ed332cdd528b74bccb12f2698a4299681196391ba32d021c9747ea5e929966916e979d40fd6a2d5a662996999a8c5374c734d7b1f) (k 6 12 0x11fa694a81435354946ec74476e36523a92d84aca9a8682fe5a8f92681b0c54bcaaa86a2a92a6a10228c563b51))))))
(br 98 (k 6 12 0x519561fb4f27cc793a90cbcb1c7eb625f5bc2a5c20461486b6879ae891032f8b528c9d242a8a82ab43497ca52e87947225ae0fa3b90697144894fcfc4a6a23368249d03488ab62e4323) (br 75 (k 5 8 0x931131f2263c92128e8ed44bb47d9a504814857aa7) (br 145 (k 3 4 0x6baec659fb291fb1f) (k 7 15 0x2f4539268fb346b9964e91f568935a93524d9a7b04858f2532d7aad9452c290d655a28e8f96cd366a2416e54e5e7ea733d1215067b6518e559075b5387f4bcaf5d82ed8e0f6c723d4553ce4a32b5613f52f32e3e50d7f5d5412456114e4a9af2f20651b2e52a5)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, false), (85, false), (100, false), (94, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
        simp [hcell]
      · have hcell : c 86 = 1 := hmem (86, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 0 := hmem (95, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, false), (139, true), (97, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1.main
