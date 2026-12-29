import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3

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
    ClosedState 115 238 (0x800010040020000000000000000000000000, 0x2092ffa4000000000000000000000000000) ∧
    ClosedState 115 238 (0x30040004000000000000000000000000, 0x10ffa4020000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 111
(br 92
(br 93 (k 6 13 0x45c418f643afc85a36b528450d33475318b943a387f978a52bca1918f685b2445e464756a50a6450d338b9328aa3685a3242d42e1) (br 63 (br 109 (k 5 11 0x16647946c353c2397e1bd1c4591e59946509937759c26d7e8719cc7) (k 7 14 0x12340ca34b9065a88b26cde318f699085cb51948c3ea8d2e5a97e8712e0ce6b9be463d8972fd0e25a9748d0f20e16bd27a90851a5d2187881a5e6e48459a5e3212a4394659a5e46137b3b069510eb3b06a327698c856a2553725d8313c6b59c4bc850612bab95a55d464795c47d1ca391c95a069708148d2a4b936875fb0c204752f53b48d0b2163798c87518a35a8c32668742d36c9)) (br 68 (br 100 (k 5 10 0x14d15e5190e4bcec33d3c4d951664e230b4240a4ab0c744b92a52a365a85d4753731) (k 7 15 0x7edf4519944c97a21d866dc64619b631d1791d546d8c745e474b1b645a2e4d9ae278ce6395f3718628cc791cb48586da2c8f2cc9b37c3c26d0e5185721d862a57a22e61a8d4abf04aa042452a909bd864386f2cca95e8618de712166195443b85329711725d863d91926d0e7e890bf5755289b47532b5)) (k 7 13 0x4ad192463dc3c5195ebf17aa129a42a4ac91424ed6a87815496991ec6f4b99248d1943cb5324ea35c972190f3249726864a5c6d9930f48c3365a848d731e1e752b864cf56127a9699b191949198e879d4c30b))))
(br 99
(br 109 (br 86 (k 1 1 0x131) (k 5 15 0x9308da96e154d2350d422954b54d431fc914d94ebf4ccc120c4953150d36529194963a85ad4a3)) (br 112 (br 96 (k 3 4 0x2f51721ca5) (br 94 (k 5 13 0xa9a4d334bd0b08da76bf59d4b1ad2643a1697a8453aec224a75f83ca4d0b4bc875092ea5) (br 102 (k 4 9 0x9dab6b5a66a9a1697a9cb3) (br 80 (k 6 15 0x14b48d6b29a9eced530969dc5d7e539661e4bb294bf29e0a2fd6b45ca735a4d2f27a97c2c45d26198e687) (k 4 8 0x29cbb0a72457e5d89b3d2345f91a89))))) (k 7 13 0x246630a11d481848ad2059b0b1425d96a518891fd328717a7b29e8e99a8d16a8499a13d0f2911f5312623ec15ae84a843e97ea70998e942b55ea4c24c413c8919e52d16c3d1235c48788a34b54484d8b23aa4cbb24427b234edfaa8a266226a4edfa4d8bf46a4c46a1c91a129dc2d4221c571770b25c82a9d5aa5)))
(br 141
(br 152 (k 5 7 0x4652d187872ee97aa6972eea721f671b667a5f37) (br 102 (k 5 9 0x4d94e9ad24222bd36d4e4dca759c6443c832fc9749a6e21d3725d1236d4ead) (br 132 (k 4 7 0xda5ea8494af28aaaaad21e9bd2525) (k 7 15 0xc933c2c74733c8e17eb1d1cae26c99324bd2a52e232b52324dafcc92f50e2325e9669717e6497ac4a1687a7b0c0da5ea84950494997644a16ad9da9499a1e5b54d20a90d959d273850c6a67051b70f9aa4379225295682cac2c16829cab52a4d5391852d22529a482fd294fe8ebb92e9bab42253f56966a12ecbd8ca4ae1))))
(br 148
(br 146
(k 5 8 0x6dc8d412344251d709b6bf26ea0a46bd3048ba16b5)
(br 140 (k 7 13 0x57586679b73128ea1c748593d51d0b61d8ce119a53d3142cdbae8cd36e3a5c4e14c67b3f2baba9319e91d19b3158e074b059ced4b4ad861c33b30d268599e6dc3c6b8b58e8c166887ab4bd70cb45699e30d6a2457afd) (br 152 (k 7 14 0x52aa4476f6a88fe276a5145fa89384910e152b34555055058954853c3d17505c2414bf48dfabd07d135fa9aad40b544a94cf7ea6a7099a0b57ea24e15e9641b6418f30f48c9745d09aa8791fc9b2a4818296a38682ad23a33dfa7092208187a968ba1355081ab94f055055a5ed3f544e13f57a71) (br 86 (br 164 (k 5 9 0x27ab39b70f52d3f3f45f9c2669af0315138a8305) (br 158 (k 4 5 0x84a5c8ba06bf12290a830f21305) (br 188 (k 5 9 0x908fdb491b0f10260c15412d436dc2b0a828185fb84915c61296a4355) (br 194 (k 5 9 0x2765d4af26612712a228922d09c29096470922b8a42891035f8db8785ec25818296b61) (k 7 15 0x244e148470a9e2bb0f9d97520caf266127114a2aa12668a217f0970b424892db8a42891175f8266769342ccf36e1e294cd2eabec260a5ad841c30940d394852d38890b84a515e4cc24cde083893260c1433ca6dfa130f2d6c3b51095fa1ea09358296a122e153d634ec2fdc309aaea482a1e21ee12457153ca1a730921e85a0a9cceeab9d))))) (k 6 13 0xaa8c23cb02b09c248a949933448ad487a4628a5a829234b505448a5265413045243cbf4146a5a5234b54141482385413049a2a54117e91922e13345494e5fb04ca4752150491384991c2bd304e33d)))))
(br 155
(br 83
(k 5 7 0xb38a559aa73b4cc2cd539da86cf136465c28e99a54e76db)
(br 63
(k 6 10 0x48566a9ace4d49ad8d8327b47819532ce860de88acd6740e66c312e478a32d58630d162f48f27a47b0d672317a408a322d32648f72f)
(br 103 (k 6 11 0x1cca5a869aa76c31214567699abc2a55e7ea6a8c9356188123d373116a2bd925e9831d097569524794259b8440a768899309) (br 68 (br 109 (k 4 6 0xaf4ec8ea621ccc3708a39d95c27) (br 97 (k 5 11 0x276a1a2e139ae4b9c45a97a56c646b87520d2e578a340aa4479024b9ae9b10f549325e95ae1) (br 61 (br 107 (k 1 1 0x9b) (br 51 (k 2 2 0x4ed23) (k 5 15 0x20aa513ca11ac992d4c9579064597e4795c234c9578e64d91e37))) (k 6 15 0x1665ad0d030d72054a23d7a64c8c5693d4c4a9116ad2d54a2d53225c8f5e99211e4da94c92f43623c9b138734ec9b35c7e27a508a356a9499324bd258ad2d499324c717)))) (k 5 9 0x15e5eb85351c46515e5f936519925ec64b0a8525)))))
(br 71
(br 183 (br 83 (k 0 0 0x0) (k 6 15 0x48cbf0af9185dc8d835dd0e2bdb6384fd1fd8685d5c2ee46bb9b78759c4730eb399c3f8f685a5c30d8b5ddc22249398a1317)) (br 190 (k 5 8 0x4cc8ea133d25484c944f48970a12a111943dc2294e1619198e93d668a14961361) (br 197 (k 6 10 0x96a9691cf499a7a89212a1246a5cc44269691c9425cbb33cb5a5898a84bf2d6824ce324251d4c52182a1f61) (br 204 (k 6 8 0x84cf484a2484c944255570a844b97eaa8e136e46a0a97311258e91d61925708bd496122f66236d9b61) (br 211 (k 6 12 0x59b074b306a5a8287cac61a2f0342d3333626caf30e965f88e17ee130c92c7488cc54fa39232feee2128ea1d772bcc351c47ab8a14752519f318b94f53) (br 218 (k 6 15 0x9f9216ad3f5ed7e4ff36a5d1c524a14968f976dccd97e33c93a5d9c52d9e9727a50a6292c5ca720a38482c767a256624c4cd386329290920a87b854361) (k 7 13 0x10b45c959139b1554b5123f9265dafc454fd4253f4ceee545034fe8e2128928531496ae495094c62f2314970a4a8e91784957336634b14340d7e6493d4c525a088bc0d438c8a9cf5214c60a36c98d1d1713661b3c59a86bba5a66415198597742ca787d84c78cfc1aeeb59775ac97619094c62e53e1648cbf19e976dc679862392f6710e48cbfbb9865788e33d2f5727a92b028ea631729ea7c3)))))))
(br 64
(br 183 (k 6 10 0x4bc81a1c35d679da669321e64c2d1714edb17e87b0cb28c24b51248cbf568bf25c8bc8d4b98884a66c93864b53) (br 190 (k 5 8 0x242a0aa2ad2852520a9089547519b290f4650544919a88c361) (br 197 (k 6 11 0x5044192e5a97e64a46a5a833124696931a0c94a0a7252d8743d41988b55a50f505395686d99331474e18c8c95064b61) (br 204 (k 6 12 0x26a84a835529691a5aa0c945492a489555054b5699a5acc41c31943d5a4c90f465521194e5c23eab525608c34c51d5a8c31514d6331d425925355d236822b59b61) (br 211 (k 7 11 0x17968496d946122496acaceaa244b0abcab42fe0a2feaaa0a46a5cc426cbf212adc68a129c75d08c244941bcc94294b598935504a0a6b052d55a1fb314853511b41508d715a5a8da64cc461c74aaa3a98b86325554b5064b61) (br 218 (k 6 9 0x5496b312aaa121290a5ab2aa2ad09a3a8c3250ca3e96d468a9384a57e9254648dae9414248494a4d272a0d949ca335156854c65258e8ad4c59b61) (br 225 (k 7 11 0x5e47d685651848922e53af2b2912ad111b6af64151770a6a52dfb310adc68c244923506f32529aceaba8e99a25519494ea464c249555625212128ea4a9ce851261ca5a678323b2b21ea75b48cd071a2670f3254b19b414147ec66cb61) (k 7 14 0x50934679f5a125b6518496a2482a42a8a12546824270a20a85c8509bcab416d4f25e0a6497e414fd968e14d4fd91a8235ccda5cc42fc84ab71a3092d4494b48d41bcc942d4c961d4b415419898d574c69f48d3f4b55084855729e629ac15411ae539130f2d55a234578c260932265525ac7436e62ad1474bf1ab2b3a44a6ab6a3a98b863230ca5b24b52f3695064b61))))))))
(k 7 13 0x1314ec1c29720d9b36d4341036ec2a152525a0da426d4336d358aa06a89fa38563476fa22a88a6a9f9fa81d56d2bf1c2a799a989ae7e92b4ce2e8e8e1336172d1318b9ae11253b870326a96c2c8bced2e15aaaa631735ca70a5bb94e6ba5f5e14a9ac0d3b36c83cd93b36d7f05))))))))
(br 129
(br 92
(br 93
(k 6 10 0xa13247e87ea4a97a1e2e2bcf69728e8ba4620b8b46d2e4152f509929f10e21d4a10f1710e8b4253ebf07b4190b4b8a35099ad7)
(br 98
(k 6 13 0x2249b2d21788295897449372316e28d2e651328b89922ca34bc64858949169528d2f0f12a2ddb67e97a51a84194414f9465b92a6db24b5)
(br 68 (br 107 (k 5 7 0x22e848db45d1657a0c85a1221c954152d6191697) (k 7 14 0x384c59319b94748d359688b8c8e13f60a9726e1c251a650922d2e43a0c4b91651b2441922264a3a7caba0ac34b9316496a1367e9c2973350f1710620ac3187231c30b4bc3c4f90e4c8fd4759227c7b19c87325065aabc28cbd264c34b95e2d9b64393e8f0636490e5e9172d487528bba2f314745483722ce30953d6326c874f827caf5708b4f9029721c21eae92c5d8619db6bf)) (br 63 (br 95 (k 6 12 0x9b8814bb0c26c9761a1c43cbc1b52e4090e66916489052528290243a5d2a254712449756942b70a146c9b2450eab96edb) (br 90 (k 2 3 0x9babc97) (br 100 (k 4 5 0x979469f0faaf25632a32b7) (br 65 (k 6 10 0xaf18d2f05d9b97753d2e6ba7c57c994a90b0c691a179f8299f668a113305336ce334410bc652b45060a91cae5eb71324dace479195b8cedb) (k 7 13 0x40a6aa3b5e4ce6e87a469f12ab728e48c1f19d6757a6e19d378789f2cc4f22c87119afa4687b6ca36b867479091040b0bc652be96a4687cad195ba848484b0de9e27a5d21d0512ca361937465751052f0fa4c9870506d4752d61a4a848fa955b87b26ec5a7c4f1ac619fa92aea870f640aea951864fa8dae17a82b0dbb59c991860b93eb39f44f93c6b0a94b586a78fa9528e1e97))))) (k 7 15 0x11914257c150f16c508ce4399452a6a6dafcc914f15ce18b8f653d6330d3e27d0e16aad4655e30d0947892a124aa5dae2850543c5b194c92d4ea10e4291e57a0ca1324b510543ca19e850cf50533632329acc25bc2d31)))))
(br 141
(br 112 (k 6 13 0x4d4bb1d52d45682a7a12a12922dd5a8cc144ca6e8d12d97a960ff4122d0930cc55ba5c5098a8c9494660acf) (br 102 (k 5 9 0x16f1919b11dc361d378ca9c53a924796f050c354d2f4496e30c9f4bd4e35976bf) (br 132 (k 6 11 0xa336c52d3e5bcdc25e4aab52b26d6e554974dd4eb51315e9254c69ac929297949958ad94c1430cdb364cf29d6e30d2f36d52a1936bf) (k 7 15 0x4dd4b5d4a4a729b8c96b5619aafd050bf366a6a598b26b496793e5055d97889465b65054b23337364c52f52d16e67ad44b5526297a9725ac961cc4bb93e1929a8b7c7aef3161a6c6085bd4c539b2db1529acbe62a513642d535dd6755d4712e5fa9d874f))))
(br 106
(br 132 (k 5 10 0xa699a952d4bd0fe449415b479456461fd4319eb75f941292e12060a5aab448cc96c5a12450325) (br 112 (k 7 12 0x16d52e5a91a1e66a0aad25a8aa6a4565e3ca0aa12925693748e7248e5295246a08c23e986415394b4245336bc8e9e504611f4c32474fc594f20a9695ac3b1cf412a56a7caf2dd9a33e9682851e9ea09fd432db574ce7b19) (br 102 (k 5 9 0x525191052fea21fcbba09022b54948d3c61a2e546324d519a0db42bea2489235747d6b96f63) (br 107 (br 177 (k 5 9 0x4f4a524443e7a82a974f15b5d129829f44ba3282b0d25) (br 187 (k 4 7 0x186baa8c578d66191256b6c94a5b05) (br 192 (k 4 6 0x2eaa353c56b6c44d2d05) (k 7 15 0x1051525797628cfa8b88161a4a146549027f2ee836d1b652d914f4dbb6a44a508736ca36c542b88bb296825b6c217b6d6660ba91394654229491b889cdb4bb2968221e8cdb6c39f0a350922414db2ee9f950915797a61952529762947d20ac3123172e2b0c96db8b)))) (k 6 11 0x2730b26648b3ca390e7f2ec2072a1c752a08d25c55153d22254ad49519c085a95e56afd7541443a2f4fbb84fa5d4713e8745c2a6a22d4a9408872dd2363b6b0c5d986a5)))))
(br 148
(br 132
(br 130 (k 5 10 0x194e22eb616357d67502bcab4568c6a82ad2f6c33d2f6a5b4a4daa331) (k 6 15 0x56df5a115ab7204a50a1995a884257ae248d555a2b4d92f64a2b4bd17b916867a5553798afc2aabf56838b22d4afe7a52c9b98d04a5a6262a7292c8c1ada356aaa48a829898ab5))
(br 112
(k 6 13 0x36cb3a9e1e3354b36e322bc8f19e476b139aaa9a9ea5a4b519c0d042af3d52e3296c5c9697a0a726c8fb3a5456a3a62dd4bd11e51d3742d4ecd36c629825e95279878a92f4b1a3b3d21d2ec3)
(br 142
(k 6 13 0xb530489132449764fd4b54891668915e8912056a60c648ca9682a1f3d14728f3d8c96a2d6962d60b31132539868b96ac52fa2fed325)
(br 152
(br 64
(k 6 14 0x21e828c35f906ad0fa752144da3433c979fd5a9124a8b9869514e5da5e7ea94415125db341e48d87a32c529a7e94ab5)
(br 43
(br 108 (k 1 1 0xa5) (br 60 (k 4 6 0xbd2d487152cd14e979fa358eaa5) (br 56 (k 3 5 0x7eaa48d294c5) (k 6 15 0x46454c15410429fac345d41494c55496a5108430d17494b5448c45e9647ea4a2099e8c8a52f4b5449842951269))))
(br 36 (k 6 14 0x892ec539761e4e21088234ab43ca5433c7ec648c937412355a913642b57e829063e91a495faa9135288623090520c8d549894bd22cd21e8c91ac515a295fab5) (br 29 (k 5 10 0x26c629b2c32bc6191a8ba5e6786296ac321c8d9a96e6d94a73) (br 22 (k 5 14 0x14a7d14a712545b8f64396a5e94a244952a4b5678c2358ea234874bcdb3f8a52d5b2730e2c5) (br 15 (k 5 10 0x15a52904189646912a5a99a5119a5e984710b745c6b33ca7314e6a91aed9) (k 7 15 0xc596a912948718a5a94a6cb0c4392e5ba8e8ba6caf1ae4d44b96b4761a2e9790e4688bdacc551d7a08d3fab4711e45497a5aa9c5ab64c55b90f20cbf414b56d8a74bcd9529cc314ad294822d4b2348952d4cd288c22f4c538861a5e8b96e6d96a529cd52295b20314a4a8e2335226c89b54a4a15ecf21c9aa2e2d68ec30a9539b262adca0b6c7ea94e611)))))))
(k 7 14 0x48d0f21e8c94b7515a8ca93050e260871204c1d4862d4571184c1ca82fe4a62b0f022d6aecf52525492a92cfa96b38c1684819eb0d2249448b0d3629c8292e5a97ec35293d4145aa0a4b8a55fb0d5e97d8c8c8fa4a90f5698a8b862add47048c3d6e8290e5796b5fb0c96a6e3061e46a9c48a1f5d081b098248de6c6cd)))))
(br 155
(br 132
(br 100 (k 4 7 0x28430ae240c94a8cc4c518a65) (br 145 (k 4 6 0x2fd392ba9ca828acbc5fa5f25) (k 7 15 0x6cab49796ac54945e8762b91e4c57d8289f3c9062f49f5096a5f9bc1e58123c979ccdfa11125395e4b97e5a8bf2d58670a04414bf5485f9fd7a66881284832fc971255a131c69356a494204fa0bc9b42a84b512ead6c8a12d58ab708156af215b4125ea12fd399ea62a5)))
(br 152
(br 64
(k 6 12 0x8c9345b9c28ca6b65544649c2384c9288e12bcfd28e53dec9b4fa245499a6115a5fa323848718cd7449ac325124d97e8c9d4334bf4656e4f88ce0d6733586709fc9799a448cd56a32c5)
(br 71
(k 5 7 0xfd6142d5876115e3358a6c8fe9b0c3448febf15db09fb19)
(br 36 (k 4 7 0xcd22492a6c5baa2bf464fd0e1b0a72929fa73) (br 29 (k 6 10 0x57b0ac50dbb0816d4a9c26d233f8ea5394c1fa95538d63f4b2388febf1fa51cdbb094748cdbcca2457565b09fb19) (br 22 (k 6 13 0x10e6b93666d85cd6a44d8160e98b850bc3f5b2531365299abf1fb1914a2dce130ca5538d63a870cbd473f98a73) (br 15 (k 6 10 0x24a529faad2fc9b4643156e5e905619b636d474bd172bd845e551364c55b97a18479384d9618d9315b7990db5385e5f9366c98a594c53f633b5) (br 8 (k 6 12 0xc34d42454e6c98ab718adb2947e8c516a649fa8916a5b8bec22c2a9364bd324b5294a630254d85a94e4a53f536544b71e535294fd5f9613f63257) (br 218 (k 5 12 0xa92d49515e70a840b0742f27292a6c286c29c9fa92afcd917a66a727ea5ec2b149aaca315fb19) (br 43 (k 6 15 0x5a992508160e9b235ce1334fd6285e4d5534bd4745d13610c321cd7384cd3f6c21fa892dcd9178b7544e13f4a785070ac761aaa729294b414c611563527027ea6c8b8bd6195e66afca5165b09fb19) (k 5 10 0x30d3519abcaa2b28c22fcb526db262adc879254bd1262b6ca5))))))))))
(br 112 (br 177 (k 3 3 0x91de4aba72c3) (br 182 (k 5 8 0x4bcdb20a5562a96a33172337929a9cb0c9ea3341) (k 6 15 0x12f5e49cb0c8cc5c8cd047e9613f5394d49b2252d5092d5e55a5069262a33771495092a5e4a7124812255a629354b63395141a4af28ca7b8b))) (br 107 (br 177 (k 4 9 0xaed1d8357d5348c3368ea9a9c9cb0d25) (br 192 (k 5 9 0xdb30c6da0aa599a6516e6194a1f125b08fd55e323b10f6da968299a572968299a81) (br 197 (k 5 8 0x5251949457517272b8c95419e9c32a3ad3f4a5c2a336d) (k 7 15 0x10527a6190e30e0aa591a52c874156e315b62473d52d7b6d29aabb34206daa1a72aba94495196da0a6689c9fb3d2255528241502ad52519496dba920a5859a1b262adeaaadc82b0c62af4a5b6e7c314c1295b66692d3f55782a9795)))) (k 5 7 0x13559d3d2e2a3d849ac953922ea08ad82a5a505178c8a72a6a3d852f50ec6cd)))))
(br 71
(br 183 (k 6 14 0x1170be0fe62adc673990e4d98748e2f311872fe62af0b721ca745e62c316e5794e8794b48d0f98b8442eae43b0e8b94f4f14b26d2b5b95e9196a21c7f364bb5f94f09) (br 190 (k 5 10 0x18ac32948ca7a62b34466c258702e123262a4a4f51952ca12fd052d6c31d0a12fe7a9298b09) (br 197 (k 6 11 0x176af33c972d6316471717f571194b52398898ef4858e8a170a12b727aa7912a7036d3570a868216ebfa596a4d45ecf5318288bcc5495054316f354ce3257cdb42e1f61) (br 204 (k 6 12 0x6d99a4398657937310e24a9364d5438ca7a62a4b1d232e12babdaeab4a2a99d3ca0a7b0903f56a5ecc5864c54f669194e5c252cb8c650f4163a28466c148ead61361) (br 211 (k 6 11 0x30d7e67c5c5799e871bd2163a989c284adc6195ea7a4747187571194395e61a9c619056689ac6497c150f8e92f26a8bc654141461c3e62415191870f708bf19b052d61361) (br 218 (k 6 11 0x26cc31069ea324dabc84986cf27a8cadca7a32a712e43a2e33ccd5bafc989316193166919708a3a86a4a569ac649ec3d058e866c14bf2d61361) (br 225 (k 6 11 0x25e8713f5fed71717eb729c5f8b729d875714145dc22fd054650f8e89a9b7195054b4150f9886199a812af355ae9e2f466c14bf16e40ad61361) (k 7 13 0x14e2f6b4abed661b3e4672ae1296919573f5438ca9248d8a92c7448e7a12489c28c32bd7e187573f63251d37311059ec2448e2e53a8f4f1172fd864159a0fd5a97ac3334af98852e62a1a669ac6498c145bc3e3a1430523a5ec6461a170f708bd17a6cafc5e99b0516e40ad61361))))))))
(br 89
(k 0 0 0x0)
(br 50
(br 183 (k 5 7 0x414b529cbf095c15ae4652d708a72fcd78499a81) (br 64 (br 190 (k 5 8 0x3659160551314c08d7b687da7a3a2d6127099b61) (br 197 (k 5 8 0x25aa0a133d23a70c64c528284c94465aea78c52d63a2d6127099b61) (br 204 (k 5 8 0x14f474e133541424caada26ac3a78c52d63a4f6127099b61) (k 7 15 0x119b6b02bbb5c208aa3ed3c9e98a5ac745696b0913d4760a8cb84cd16d6ba9e8e9c28499a3b11948d056b8e14756e30c61a5d4e5f99b531416b8c52d63a2b4b5849054e5197099a28292a7ad725a53b84288d71d3349ec26a7c332ab69354f53970a1227d898e99a3350927a62d545f94e6b19a84a16a7b50a1415ae5b94e5f91d0fac0a3ad71925ac2482a32e1336c3a7)))) (k 5 8 0x7f21cb52124655247509519095ab3c8ca5a5aadc5a86f4ba9ca8a822f63a4d99abf)))
(br 183
(k 7 15 0x2d5194148b96f5f16f4b25e26ca53356eb3afc465a7438ae33a96cb88eb393d4656e21d572dd7e25f3158d0930ce1539056b8c3b370520ac929e61ad4379c3191574d5518296a64a335f1ae5bd2c1427f42cd95b87f59d365193e53c3c619b6978d95bafec281)
(br 190
(br 43 (k 5 9 0x13d2d45fa8467c64a0c94c50a19ea329298a5b47d35d1d38509336c281) (br 36 (k 6 11 0x1fccf364a72d4c5062c74c3426a2aaa4a426827096d29e7d20ad716b1d3845fa0acd15a5ac26c281) (br 64 (k 6 15 0xbca12a0cf5551419e963a88c31931484a83251394970226b4f26cfa1ad8926eda415ae232c58e845c7d2fe7a9ca82ad364b53244167aa1849054e5192a5c24d4bf4159b61) (k 5 9 0x4192e2d56e25d7e7f16a4b8c3294bd5fa9c8ca0a5f9095e96acf17ed90fd8ca96c5))))
(br 64
(br 197
(br 176 (k 7 13 0x98b24988fb0514ea1c3d192128e99abf24a8ca824e6ca466a252d0543e7a4658a5124aa0aca466a243e7a29d8a192a91fa9f9f4b5c5c4d99abf4f80c325523f4fa21d7e5adb78b9412628cd9487cf464a32c528f5c82a324657e55cd7a58d7879ac8491d87a0a6491d38632852be42d5f87a3389) (k 6 11 0x98ad2a0ab4c514b98a12a0cf47ea87194942a5179197eaf93196ad250e33892629298a5699e53a142fd0e67aae6b94e6b))
(br 204
(k 7 15 0xa8cc4c514262c64a8a12a0cf5251c28cb0252d335766284a8355262505094c6abd716d4d53d53662b4a12a8e24578ceab8a119d57438fe5f9ae2fd4e6b26262a7a8c8829bd5f52d5a85125c088cd3c9bb68a1254b53146296ac3186629f450a1c9b9893126260c1423663410c5988aab6c65ae32495414993049eb14b58e82a682a1254992b456c14b5326124153547509465397093d474bf4159b61)
(br 211
(k 7 14 0x282ad314b4a82a898b19282a8cf498a132527a52e6292a138926242713d717e30e2e3859e6b861afd4e6b1414b51950a0a469928512a466ca2d4a93a8c249512262ad466a23258a41466a3b0f9e85ba6c8babc338fa2ed7e8735c6497ec34f8a966c82c5cbf50d2f1253a8c2495126291d9e947ae21c7d10f312971d384cd232d73595f2629aa7b0f467124f5254c54b5051942484b250b61)
(br 218
(k 7 14 0x20c6bc3c61afc4259f4b07da7986c0ac63f53d989c28499b5513d8796d3f5928ce2470a1266a14b690f53a82314a10e44f29c84d04ae9f27a4c65a9293526365685791849a99ac53653d506aa2bc2715c6721c7f2fcd725e5fa9cd6244a530ccd38462cc496953634250b53)
(br 225
(k 7 15 0x2329a84bb3c8745cb736e62af26a45e62c31191ad89b68a945cc598b5c569318295d6496b090a5cc60a9ca32e125e29db65b8c9428d629d6b3f4bb4fc745fa8282b3453cbf989315a5415855a2b4899298a414bf48d2d9e94f1b71d3863214bc1cc496e05092628cdb49117e99a9d41aa89fb02bdaa2aba973133450e3292b5d09c489b4f4c54643f99e62ab4a7428b397e8755cd729cd753)
(br 169 (br 53 (k 5 9 0x19c472ce8352ca5a1270986cf0ce7f08e578fe438cebf232d723230d7ea7) (br 66 (k 5 10 0x254a115c611d4d9192c527a62b3c678fe62ab48292ea7) (br 40 (k 6 13 0xc311c3d986971866f19cdb0af449766ca1c7f14f579c261a12cf20a91986d72322ed0b3155a6cadc36e3a849ae618894652ea71868e99abf) (k 7 15 0x16957c98b245ad4d98ad292cb498c64338d766d094babe3669633cd95f86299e5fc5cd759c9e1aeb3cc563424f642531466da4f47d42c613652230d2f25faf0d737e6cbf53933a0d54969438c909649313357e35c98a336d2126b9ec4b6becd8661aea9a58b65fe0c6197ea7506aa03)))) (br 57 (k 6 10 0x14ead2d4a13146b8b531662708d92a4b5848bf66d54af9354f51d87a338921e5f94e6b13d4761e82a3285) (br 29 (k 6 11 0x50525465655453d232c51ae2d4a9989c28499b551316491d4f61e8ce248ea6270a1266a1419d571fcd729e1e238b6a597e6b) (br 1 (k 7 14 0x54a2e5fcc45f9925ac24a197f4f21697ad763216678fe29c9a308c9448ad336a22a4cd9e90f629448c89b3357f8914262a32648c98b8cda19528521e5f9ac62912224b55487ea0a9e99b5521e64a0a9f1acfa414b525d5f8b9092d68630caf3357e57) (k 7 14 0x12e3f94e4d18492a2498a335115a4c9526099b3d232c51c2669415352f186a6c5e625347d4f55d3361219b355352fb1d5464a96af91d4f61e4d633890a921cc930c9b989c229e3a3261266a1487906a597e6b1524291a4a88e912c950932708d7385b26090f4658a315551ad6a4159a57))))))))))
(br 95 (k 5 13 0x13506c94e915ba6a6dcc4619b68bd3c9b294af06b30d4a679b65bc749796ecd) (br 140 (br 161 (k 1 1 0xb7) (br 126 (k 2 3 0xbd2dca5) (br 186 (k 4 9 0x13545d515554b525414cd3d) (k 6 15 0x829b69e9bdc320c9722e5bd2ca8a7ea4a829aa6761296cdeec4153d37b864192fb10de418b7a5e9d5f1054f4de4192eafe744192ea5935b0abf89)))) (k 6 11 0x2b48926cb71c25e8e15696e9a94a9716e6d8a72265aa5a844fe6284a5ab4abea09094c696b50af44a166c8fe25d4745d9e0fead28ccd364c130cbd6b8b5ebca570c5b66d4f05))))))))))))))
(br 139
(br 95 (k 0 0 0x0) (br 107 (br 130 (k 6 11 0x17261850ae5263a99e276ad304b9519b248d5f4b14b57ea66a8a35ca46c38a3b7aec1195ca4cbb3669685a46c7) (br 80 (k 7 12 0x1215753945451dbcc3977afccd3f10e9f95e4a93b2669db3d4697cdc496a651ca5638bb5c9aa31d434cca39bd2c51931998a39f90b4ed6d4c64319097db51da994699a5685cb424c9f4dc9ca22876392a5794723) (k 7 15 0x14fa5ab5254cd3112931e964cebe4ce6e16e244bb529274b2429fcec8eb1631e76bbccd0b4194330d334ad0b2d93d1d489315291766391151a0cca13ba5d4d4361d6f23a9dcccaf378aaccd5152d2f21697cb44753ba5bf51b190955798e51863902a99ab4b4cd1a2ed3319ac7328bb3c85da0cde4f55152e3323))) (br 99 (k 6 12 0xa8d4eae97c650520a50a6e31a8641526e12bc3852e50ae4b50a35092624e0a5ac242868282a32cda6f3b) (k 7 15 0x30c4667a2ab3d5061232541a7a761869dabb19ba850d553563284a72a0a4296a5d9b3f12127aa3cb5815049eb02a0a8719232aab02a0cfdc227aa0a7297b2490a5f052d53f84939386d5d0c931062db0e9f572ae829052d4c926e909925acfe122333f4de76a312e5b91e3349305aa64c51ed724ec9b29a5c9faae832df5fa989fcec9fc2546335094ee86bb))))
(br 133
(br 167
(br 135 (k 7 15 0xa90abaf68dd553b94a229a929356320fb355cb34a0a46112b99a961555412553b2834994c14a189aaaaceab44fec251eab4d2c28ddb7024a4d5464a1966b9668b330d6326b290c7434ad3bb7c84c195e498575078368cb35ba4648ece48daea3b6ca1923db93f17b58eaf2914346642bab559a4a6bb3d) (br 141 (k 6 12 0x143a092f41592c2a5ca1966b1b0b5759c8719ca1b46a9abe2dac641586137554159aa71c261b3c5a99282a32414c95c99ab7) (k 7 12 0xc3ecda360c2de427e8c6aed4d230c9464cd5be429cd8c9194148d434acb34b9296048cb34c1a876f908a1ac705325237e8c9506735716a294b96489ad8d575be3291aeca997220c66a5ca9aec66ade5da54b1b4620ea6af8c8d52e59230c9312e53d4e822c6e18b633976b721c1fb3d5ba5c5c90247a7e473f)))
(br 132
(br 100
(k 6 10 0x1394944dc674f99e539949daa66aa6e531b68292a9b1395098a6a9732b25e408caa98c34fd0f9b857a7e9712fa52ed733d)
(br 130 (br 158 (k 6 11 0x12e5b94624d8f6343c528bd509535d1411c5915c97b691463395e10ebb9ae579879376d2e2e52950552506bb57) (br 148 (k 4 6 0xa1a6e584a9a0af2ad2829b93baaafab9) (br 144 (k 4 5 0x54ca8aaf2f15b412c33b) (k 6 15 0xb92b42e4b53557d3eb3a2e9377e8a15057a2255b49554b08bda0d744ec95276ada4d44aeaa29da5f4d)))) (br 135 (k 7 14 0x141534a1a9a88dd4a8a9a2e561a0d9c314628c2e497594d5462d96825069a88b3457682a8a9adb15555e82a8a9a536869dc8495863cfd37b39b7490dbc855d3174194a6e326c320c935ecb34ec62eaeaee0c9dd8ec216f61285517e8c74dd6158d3ba685bae48f31e873d) (br 145 (k 6 12 0x66d55695046da84669423f656510a156963c29369596c4b92f36ccd639ae650cd4bca34b9bc51976b1a7e791ab4bd2e33b0e579465dac68325eb5) (br 90 (k 5 9 0x57b225099b61d5fb392a29b3f4ad2929b41909b7550cf2bd464aa5f37) (k 7 15 0x12f1946da6d2b2b4bda4231eaf3d0873353daa92f2af3da08c746c4fe7b5350ca3508c354d2f33461cf47a27b5350cc3238a32552f3345305996f574bcf4a22855350c9fb0cb612e25c7f9f84b63dac6195a8125e66c44ca334a1cbc9f96661cf4de0b310cc350d2e51d5d7b5bc4baa666986a1cfc97c6cf214354cb621a5c7328ca9a5e51abd7b46d0737))))))
(br 112
(br 146 (k 4 8 0x5b642979b631e7b2d4dcb1adeab9fb23) (br 160 (k 5 11 0x1214e52921e50d349ba56baad2ab8ad36642a8c145b55a5ccb53d21ea8a369fa733b) (br 97 (k 5 8 0x20a9ba7c9bd9c66a0a90a330f1064babc43d2d25a5ec652e3ccfc4b99f1b) (k 7 15 0x20b2146d4d5245963282a1e27aaacb49fc650f58537c3a9c27caf4b90f9b8bb43dae485396390f21f6354c87a4cabacd4e21ec74dc43ec657a5c87b5c5090f24ec6a712e4dd4f771493d4853927e87ac6a71b88798f2d4fc62ce5212a659a9c8a35c87e2c6390f53d8ca64b53f12f2131d3913f43e3262a9cc22c2972c287b5d3710f586c649966a737882a9c96a473f43cfb6b))))
(br 107
(br 135 (k 6 11 0x1375bc9bd756b15f5c98e9bd0459926a71726aa6ec319327b5d30c8615983bdcec27af66393d416ba256d62f6c7a5627b55290aeafb1d4e4ad8f61d8c91ac64a537ae96348d37b5895cf49bb6d8777) (k 7 14 0x92cb41515c5aa974a65b5701cd3253a4aaf96d8c06d4cae438a4ad596aec0cdb1aaf5d49646a08b1d745c5512467b6b604b1a9cb7d052596b1d3b083416f29298618eb6de4c38c8bdaed87232c7a085bd7663de4c349457976bdd0677210c382a6efd))
(br 157
(br 156 (k 3 4 0x50d0497b24cd) (k 7 15 0x9296a53a8ebb105c3b1c64a4a25eb4cdcb4b0e97a09695d57b3354e57c7d2bf41494b54dd8e67c6c26b214f632648c72bcc382d8c66a0b5d10563d44648c382a6efd15e68cb32de9f618a3415215a84f27eba46d8b60d7ba09955776e5ec6697b8db17875388ca431b354b9a388cb3429682aeaa2bda5305282586bb3d9b93d3345c8fb795745993d49a23412d58f0f1293352187921a099214166d56333f))
(br 102
(br 187 (k 6 8 0x2d6aea645e53243cbbb5adc224c54b859a5cfec31868708d4c89741586af08da5e5a468af9ba0aa7) (br 192 (k 6 13 0x12e359069930c793046194e29ca890241a6479b6ab4aaa8265072a8ac2949f43c9218ca248c90f506dac525abca82b9) (br 197 (k 6 13 0x11948d374150f26e87a0a46de4bce8c8c98b9520a91a1e57e1cb08ad2263262d744152343d5ac2ac28ca7b410c54b8973f90e43d1b5b89757b0c25eda4a50f1e5414de7a43d8aa7) (br 202 (k 5 9 0x44551b6ab48915b6113f48551a098661ec71921e91a32c511941682b190520ed6b9) (br 207 (k 6 10 0x18713282de45ba36c323225c792365aa708ca5c832353258d5d54f06464b95e90f4e69a2b4894660b6d) (br 212 (k 5 11 0x82db44d0e5292822f2c3abb0fb1a473d2c290a243064288a831911b4a61e8cb142be82b9) (br 217 (k 6 11 0x16f445575855114e61c84a0a5ad18a7bc8c5ae91961c6c2f52e91ce48790fae89595e99235054650fb591b61863a530f4e54f63) (k 7 14 0x11ac72dc9718e5b8c7aea1c24d36a7061a0899ae8de3e89b5397c6394e50e1e7308d8292e41abc9b937abade54491445aa28f19112ad31636c321e8284f652a99ab572a74711ac7b59992452bd190f46f0e2a319316ba12e5bc3c8dc65234158643d512baaacfd1b4e479234244c14b8f246cb54f63))))))))
(k 7 14 0x43d1913edba725793f4b52e25eeeb390e43da34fd675b84f6ae5bc3d1953ca427a8ca5e1e15b0f46451b254e43d6e1239fa573d464ad4955ed50a95bcae25268e7b0f092a7e7a4da3295cb49094d4aaca64cfd2e28d0e464c94147324282c3d6eb908ca73215d5054fb1e51ecf1b)))))))
(br 107
(br 99
(k 6 13 0x2467b4cc23a4625dd71f828f66d0e4c275e51148cae52c3328c3f1322f48f1e1425cc14a3b5a4c2e4a549a46db)
(br 92
(br 75 (k 5 7 0x14628d8a2cc909472b3fb0c0ec7e19b3b37895a8ccdbba4c1db1723) (br 80 (k 4 7 0x1edb67f3143043ea2db651a4c36cfe49add23) (br 65 (k 5 9 0x22cb3132488db5494ac348c7b0db3fadc36d3f294ce93) (br 45 (k 4 9 0x1fc895995a579164894a6f) (br 55 (k 6 15 0x1665494ac305acd68b3347f9d93b336ee932663986e21932598936189e112b33f8f6081569333345b6d231b691abc2ccfeb7) (k 3 4 0x126ad28c99))))))
(br 106
(br 140 (k 3 4 0x121186a33348a8fedb) (br 152 (k 5 8 0x4cca71264ad4e2cca529d126f27691a5c2a4e133c934a897294a344a0c0fe49b6ca39994ea1) (br 158 (k 5 10 0x1613f42083a951344a97a6506f488d254902828f2ad2ee9d9b691a843f9fa89) (br 86 (k 6 15 0x4a589684e14452125a8928441521679265b9866dd8470a4288942b0a2bb5166279b7a922290921386c39d0e194a2290a2b850db3794638491469424bde49aa5b6d) (k 4 5 0x4d5211466d86514f2b4a91355)))))
(br 155 (k 6 11 0x12119f3b1431bcb367d2c2b4a928d1659a7e60cb34fe96c30cdb5aeeb72d661ccc70cd9b074b2dd865351147666db) (br 57 (k 6 10 0x16b18c51b0c7b24c99b3c51898a9f554fc794766661b6ca599e4994d16e67d2d6b6195f4fd4f62d835d441dac41d6db729) (br 183 (k 5 8 0x14e5192ec324c61a9699adc4994661b6c4ed6b52d8631e59ced2652d6e0ae792dc599bdb729) (k 7 14 0x41a66cf384a524c33e8699adc58e7a4aa42db98fa5a661da7e31a56c308d4fc79296661bc8361b6c25d8616eb5b0e9652cf62d7a766d8f5dd261874b5ad9ead99553c2cd3fd0a6a27e931bccf58cb3c7d8482a9666dae7657d8b63c314b7a5e0c24e976b0de419673b10659d6db663d3f18a989794fd021d8cb574f64729)))))))
(br 109
(br 135 (br 99 (br 145 (k 1 1 0x111) (br 153 (k 5 9 0x13b294b916aaf334e11423296b1d27a66c244f8c5a696e316bf4f) (br 81 (k 2 3 0x8931493) (br 73 (k 6 15 0xa54854d5aa124ccec9de7c26ed6730b5232a5266778313bcb9875a48b52f4e478715353ea3d3c1333bd3b7e4fb1fb30c546676467065ad4da796bd9d6c5ad4d44676cf89fa7e8c4ef271b) (k 2 3 0xb72d4ad))))) (br 91 (k 7 15 0x79136509cc6708d99a468b2d46184cb0e363272b60d66bdad6ad82d5863995f3127b090ca44522958b9c1d3d1d9986195f575fd11919fc1ec6553e6653cbf4f511918b38d9ac4cd3770a3b151c284931426668e96661a46d911d4251b99966cf) (k 7 12 0xc32f670a6a335098de0ca8a2a62ade6a9a55e653231834ced6b7a224cd83b089f2fd096aa36166af2568d92eae6713e4795e23d462d4518c6399368b338671b88da8c4a5612be768db0c8e55e47470519333b5dd3e5793b598449b227d8a317074b04d95c47459835797f3b618af3845754b98b3c3869a9e95e67c766737))) (k 7 15 0xb724cc7a795a44ae45bb0c5ca92b0b84cd14e63a6e4b4ad5c93716e53d3d7d5b52d61867ab52d235c233ca731c61db48d9d89885ba7a9c8331cb766c6423341305719d919494c570c543656eb398e9b8bf464b56199b1129a5aa960c7a6d0c935fa0a6494d5a4c94173a5371abe9432dce12e8bf674c9634fa324892fd05ae99b09))
(br 142 (k 4 5 0x10552c5fa7b3b20a9ea7f3332a84a7729) (br 132 (k 6 11 0x536973713d4866f3b4aca089b52cbf48662a498b1b276282ad364bd2d662b08add2d674858a9eca4448e22a4e12dd5ad5) (br 112 (k 5 9 0x2c682a76a5a67372424aa628cb5450e82b198699c6c4ed2b6193b53a8329) (br 157 (k 6 13 0x51d370a9256a327db71aa8dddd2e4a451a9690edcaec39875385fa429ea2c3b2ce6ec313d538a751e5250e6e9b0ce2b92e9497b2ce6eaf) (br 87 (k 4 6 0x4c52909be0cb398d2c4de6333) (k 6 15 0x17f1b4ad332ae9ba22c7abe4de964b55f51d372ce9bd2ec64c6d64de8629c94ac7672d75795937998972829fa8e9ba0b1b4ceee52c8dd8d6b26f432372bb6b0c4c51b4a5869b))))))))))))
  · exact (br 91
(br 109
(br 129 (k 7 15 0x48c0fd452e4ab4a63a50d258ca472724e5363a8ca47471239ca6a8c94d425394d53d93a4b0724694ade3362b37139465297087f214a361972173354659a1075bdc2a6a75532e492ca63a13650a74b984c7c9488ea8b2923b15a6ad626a40c7cab52d3d4dd15aba0f0f23e385452e4cd424be4751f42525bb85863b4348cbf2b5072533d4964f2f) (br 143 (k 6 12 0x87a0c635ccb348ca7a13332667f133848a12c49f4a63ac726e5ca5219a60a32671fd664dcb999c9c4ad5b4650f3fb0c8eaee618c74a612a3) (br 80 (k 5 7 0x25ca323a93b1d371463f98e48e4f0742c51a7a31a664197f0f) (br 164 (br 52 (k 4 5 0x31c9ec550b25f1923a9e92751e5f0f) (br 45 (k 3 4 0xc74dcabc3cbf) (k 7 15 0x4bc27c4787a166553d3d26c70c6487a6e28e7928729938c12c58e619dc8c919a187131cce2889b1ac5530cee1512f87a4e9998e43d3349cc730cee2325291a4a8ea728aa328487f31cee5f8c4939ae9b97e53557878fc329368c8c11c4b131cee4d))) (br 171 (k 6 15 0x3bc852f4ad3d07955aa6a28625c98f0913d87c746b92731cfe474778797f1529ec18c33b90f0b0fe8eade85a9e4754749e1e5f8fc1fcbf8aa164261e8e9341febe4ad3d1dd478797e5b21e84a1669) (k 4 6 0x93c1d1d20f194244769b0f))))))
(br 107
(br 129
(k 7 14 0x3346683f95eb12fccdb0870c750f45c8bc5519b7a0448c9cc5d4743d03535249190f408635545a20c762492343d274d4cb3706f1fcf25889f2bd465f89baaaa4a7b4d5ae1f2908499a3e9e4e2c0aa24a91926479408a34643fa1e79195c2176a3254bf50a7418265144a120d462749922caf6692ab9)
(br 87
(k 6 11 0x7095b2955c55e465156f54d293852616266a6d1941a04499365191a255429d08b28cb65091925506b912322c339169320d0228c24d2395a0e41a557228d42ab)
(br 94
(k 6 9 0x498c64d9070f51c4e90a568e22aca73c871275321f4831ac875ca2c1045190899308d2264e22b5c21264c93a379e44f23542bb)
(br 80
(k 6 14 0x8aa4c33936438ee318b641a14c11fc7b0ff52d0f4ce3aa685a1e485534da0dc228d2794e8ff4dd1aa30933390620cfe60c9c134a69b4ad274f21fc8d27853906ff2752a22aff1fd46bb)
(br 164 (k 6 15 0x2565f9c46113ae11fec12e4608c27092b3888cb10e2309c260972588c4939763f1825c9624d1c2608955c9625b10f4551d958b13067a4d8b9306328517643dfe4e95677) (br 171 (br 59 (k 4 6 0x4ca743093240aac99a9697a164be1eff) (br 52 (k 4 8 0xe1204a09723089d17c95408e2464ad70a14c1) (br 45 (k 4 6 0x274a3063878be5fa4cff) (k 7 15 0x21ea34cc7f49c3fa2c3faec25493235021e53a24c6328c835c841c3ca32ed561fcbb4cdfe8512621e655c84f5584f54dfe5f81c31a461fc7b618ab14546418bf1fcc3154b917d261511608645a4e1e20e6622c4f518ff5d88c2349352cce6093a998fe46546454ff5d8c49ba566089e3fd4699a4e5d8fc33a6624d163f8ff455764d)))) (br 178 (br 59 (k 3 5 0xa322cbb15641a1519) (k 7 15 0x22c319bca324e5da4651aac83079878fe2f87f4193e28d7e930852c4c141e1eb1a6651841bfc7f13d7623146338fe1fe4e5d8c430533338fe518ff1bd763f11942982baad6a6a724d11766a4e9c9760f29d2429aa12ff2e50a5b15a4250a426febaad660a9a2167269)) (k 5 11 0x1337f97e97917466dea31465b19c609354f50a4cca366c3c2ad164bcab0fc5f33c9c7fa32bb))))))))
(br 97
(br 143
(br 141
(k 6 12 0x3346e4d537ab84293b574a4b59396c9ba6b0f03d89abf26d2b4a8bf81a329712a4d5399089d5f9627f0fe4a9099099abb2729b8bf3884fbfd09a0962a3)
(br 156 (k 5 9 0x1a952471384a31c249c58c0d0361176579476f146a590928e0657a4f37103b496a51a4329) (br 146 (k 5 10 0x9b2b47d13d81a2a90a828110290a829d15e5dade8489f2d64eff0e184ca4b9) (br 176 (k 5 12 0x2ce58946385265fcd54b4ad411fea4cf454ca35bcfeada073710f94a7aa084fcf62a9aa434d) (br 181 (k 5 13 0x54d6f709329d256b924eff15b3705b67a94a56ff2e6429aa3a4dd8f54d2b879498a8a8ca6074d) (br 186 (k 4 6 0x4552126a90962ff4a4b9) (br 191 (k 3 4 0x1352aab4ca519) (br 196 (k 4 6 0x7fcf43fe7b2148c90cd529) (k 7 15 0x3841fd3a7f9729ba645556994a7aa0a6a505518a866bfc9d5bd292e6434d1fe948712be6edda32ad12138b82da93dd49535bc55e7a9abfd37c8a522b44a6434d6a70a4dd29a49728cec43852142941555324655a24f292e6ada9687a4e95aa69497321a6e9c9aa4eb79094866e425277f97249d5194e749a9fe5c93d2b66e24f2913a93a525cc8440d265fcd69b93)))))))))
(br 87
(k 6 14 0x275454a44e95b3722a85d342766f5719258a2a8ea334f03ba5641a3295214ad27c97409192d4c94ec5c515372549f4096b4ea530f0952149f2749740992ff)
(br 129
(k 6 13 0x26cafb1ebf9fc6f11948ca6a528da4b6f63cfe2649bafc9c51a7c2748cdfcfe27a7fb793f170e245d0264962bf22e93a569b8b1b0293a8b294f5154769b0f)
(br 164
(k 6 12 0x14b282389631b2a24c9c2588b13c8ff5d94d94c9c4b9622d4e12c64ebf0f25d97294d1c455463f92e53c9f8dcdc8da6e95a5249d2946d4d34a7b0f)
(br 73
(br 185 (k 5 8 0x9cc5d470977f93e5fc9ca327a4f69a4d53da1c3c535febb) (br 192 (k 5 10 0x8bdfc4e535aba8f4f29e5f1729f2364b946bf17258935abbfc7f9728da530f) (br 199 (k 5 8 0x49cabd3d6f17c9f236bf13aa99728dc3c4d6aeff) (br 206 (k 4 9 0x46eaf4f5fc5f27c4e92e51afc4d6aeff27b0f) (br 213 (k 6 10 0x5c8fea3d3c5f12e8d9469f0408cb274a4fe274b14b946bf2364769a1e5972eeaeff12b269453fcf2aaad68da530f) (k 7 14 0x46d471dc2f2ae59dfc8d84e9fcb946c3faba8f4f17c4ba3651a7c49d15334fe2752e51afc8d9214f51da68995349ec5eaeff1274d53d4aeae1732147535a68b954d43e3947475358d94d94c3c09b27b78b519a7f1629728d7e2ff2751d3e1e469204b12869ea6b577f89d2e51b4a61fb9))))))
(br 66
(br 185 (k 3 4 0x2eca30a753eaf0f) (br 192 (k 5 9 0x1215e490c6427d5abfb1355232add848ea434d4e485a9ea387f53e2e28c9553e1e53c772b5ff57) (br 199 (k 5 9 0x26a8cc6d4d4e42d67f2ee4ea3a2e53c652b4777f8a74de1f57) (br 206 (k 5 6 0x4653d48490d3493ce493a8e53e2e51d3d879434d5ff57) (br 213 (k 5 8 0x2ed293f8b94a4de4fc9c8d8b946eaf0f0add5e7ab0a4aff) (br 220 (k 5 7 0x2331b237610cd2e6428ed353926e938de2b519878772b5ff57) (br 227 (k 5 15 0x48579645554654327b936c5895fd755ad4d4e457e6ea394f8b93d53d378793d194772b5ff57) (k 6 9 0x2332726f0f2429aa331b13d90d35390fe9ba9e37a8e2d65d9fc6f9392b4f53753e1e29e41194772b5ff57))))))))
(k 4 6 0x991fc8729c7f8ca43a8cbb)))))))
(br 95
(br 129
(k 5 9 0x2acaf9568121e5ecb543e4eac84ba04a1a2a6c4d8d2a894258c2440982cd)
(br 147
(br 145
(k 5 7 0x12955d492f49507949a5250a927f1565ea924ea528b)
(br 89
(k 4 6 0x4b93a9313a94d248d9fe4ec7cbd)
(br 177
(k 0 0 0x0)
(br 41 (k 5 9 0x2842d8815bc9d3fd294b8ab275294592950cfe93) (br 73 (br 201 (k 5 9 0x1e49d2ad1b4bcff0ffc31c2bb9fe97e043f92f6b) (br 185 (k 5 9 0x8d96c43334c13023cad694a5c4397a55a5234a127099a8b) (br 209 (k 4 6 0x12e45a7445a3e814a4ff) (br 217 (k 3 6 0x28f65675492f51f) (br 225 (k 4 5 0x2f68ba5d0f09e3ba2e7f) (k 6 15 0x3050947cbd08b5ee8a958ff2db3a50a925ea3e14e92cac5be99e460d023289b4e956274abbba5e25dff81102248ca4ea8655daca197b29)))))) (k 2 2 0x1dca1))))))
(br 135 (k 6 12 0x952046117a22a4ba4d492f5fe7d1154995659a1ca488aa4d1f4a94e9b17a43a3655a5309116a188b1fd5d25d2655946e12b611d4f9e9211a51d4d6caa486358cb328e3ecd) (k 7 14 0x709423da0424e2e97a3e47d2f59bfc3e8d2849c266936a316d5fd2549a925e838a9292a4d638f936598cd3852912aa4a2aff518b3339292748145d2c439362728aa4d9a22a6696a932cc2f652669358aa8c4997a97146a999dfe55d233368e21d4f3fc5eca65e15d4e49749d947fd6c21d26addcc4baf4cd8389353c9b3fc49b3466a8e3f1b))))
(br 99
(br 87
(k 5 10 0xc114d5650ccc2c53e669564393310e58935424da0caaad694c8c5888d2c58208542a3)
(br 94 (k 6 15 0x3ec743e93a46c2441bfc9b1244e89b4c98490a9b515047f9446912e468974d90f3fd2743a84284bb7f9c41ad064589b439454251d51ab220d42b9) (br 80 (k 6 10 0x1562ac53359214196251bfc23a811a4993c8533591d58d595150951a6c12eff41891c75463fd3620ca32ae1293a1c4389a378e2369023f906b9) (br 143 (br 147 (k 5 9 0x4f9447d0ec17287334fa1d8970fa99274a22c4cdb7acce197733) (br 132 (k 4 8 0xa0b347928ca0aa33d24a9ec842cca366ac4b9) (br 142 (k 3 6 0x13d334b9204c1172b1) (br 127 (k 5 9 0xc2a672148d4928258a93250671f4fe27eb634cd466ada34cf529) (k 5 15 0x117cf915d9b1607f58a42a8ac3394cd494f535466c64d93348cb312e8326e9ecd))))) (k 7 14 0x16621d06991024c8e29d29e8b28c283212b339668cd4d8794663a56dfe4657253d2713a51ae45d92e5595a4693a51bfeae1724da0c38982588a2b319a8ea8f1e21ecd29e8726cb93fc2c566a1c9f0256c710ffb2ae525b9a144d8b15c8b11c59a26c2f7f84c98471146c12c4ee3fd27136771f8b126858aa2a08e2609953d4649b1324e936772d85cd05391c49eb04d349)))))
(br 127
(br 153 (k 7 14 0x15723ea4acaab96555d49125af8831fd191f8398c144932fb9691a0fb7056c952f5954d41cc77b20eac84a3393d1945315eacaca9ba989d8f23a849498da0e5264b2b2caab95b5fc715271e2f4c6526564f14624c671ad02468fe9f) (br 145 (k 5 9 0x24e93214af2f54926a8da9260d951f29e9295b57) (br 81 (k 5 9 0x52493a2a1247e372b14920e569ea6b4b2e6a5ade90a372f23e8da2f57) (br 65 (k 5 11 0x15b4bd5725631a2f8328a97892c7d8351579595158d9215151b4beaf53157c2ab2cda2f63) (k 7 15 0xe12849797c6b2f4692bc40a6c83a3e8da5e4bc9e5fd255256f4bd4f958bd3853e8b89f45d2bd191f45d4546d2f4aea610e71134a108e9526f269322e46d174acabcbea646d072aea8a9684c7ee66312b41c4567aa5a6b1f45cc763)))))
(br 131 (k 5 7 0xbd47c4fa3e9b0d2439570920646e3ecd0874094260a8a24d56af) (br 143 (k 7 15 0x7119a81284e10a21c284947363393364d268b86320c66c0ca31d866a04a324d846692125499a42cd28d3b6f10260a5e709158e92fa7a13531c22749bb7aa66529e90a4e84ca4708834cca343887b18cda7851b35361252f84a4f1b) (br 139 (k 6 11 0xbd10340aa6948834963621d3ae116f53cde4fa6c9792681b34c1956b1aa629a4681840d1940a54bd2868a0a69358d2340d3a1039149652af) (br 163 (k 4 6 0x206e133452dc252d362751b6690f27) (br 167 (k 5 9 0x85edd8f11b418a649d9d7b1c29f4ac586aea5a424a612336164a6372f) (k 7 15 0xe11c31d030a971d48d254851b465c25f206cd11d386925ea1c94a1285a32af20627d2f4e8cac58534b581a169d196de10f5f10e7f2072f1153684a24af63fa42af5592346491c2e8a2bce121d099492f8dc9c3fa5ebf92f66881cbdc22472742d1d4555f57))))))))))))
(br 96
(br 109
(br 99 (br 92 (k 3 5 0x9f284a32647d) (k 7 15 0xab1ed1f28c2b5812a8fa3491543d0bb6ac64550baca9e42e8a2863a9b0a6dfca699cb1dac9fc949dd0d364cd4f4fc9ba4a15dac9b99ce71322a83a2687a4e49e3ea78ac882a2a343d174208aaad1f642949334a63aff15a518eea48d220c8d264ad4288b20c8ea1e8ca347526542d7)) (br 107 (k 6 12 0x2a49d8feb1133398bda67032d9333fa7c40c85524a14fa2c5088b40d3e9355c3b8571e48d4990f509294de06a30819951d9ba5224c77214a17f8754a4a92649b27d029715340921948a9a29febf) (br 95 (k 6 10 0xb32ac94956a2a6c206a4a4aab4a537272525590339c4c97a3e167452ae0e89856a04ab4a61ee116350c6793a26ab893ab689c85294561eff) (k 7 14 0x8eca45fd6b4be6f131158e8dab904a66649ac673938b623a8fc9d3f55cfe4dd4628c7f13e33c9ceeff136518a6ae4ff6257524e3be4c89ac641a076b28c8ca7b2f4fc3ca287393a3a4757249d4b24a85a4f3f7fc1c3355651894aadc21566728ca14d8ab194811c27349c55a6ccd8384760ee14f84960e56a4c9da92ab9dc4f9368524289a2ad9285fe97))))
(br 99
(br 88 (k 5 9 0x24aa8a9290a525251f8ebfc4f91a53946af17e3b95e51906d7) (br 85 (k 7 13 0x27a205234f4ad9097e3644b2052389a6c20536abc748990a139027d08244c9e1f4815f89f284d651abc579bc15b25476265349da836d0f4168822aab47d4764215ead8f63b8d68d2b4a727ca15f89f25d46ff) (br 70 (k 6 15 0x1130657f8dea3242a1226b51ae0cea1a37130a13645d47ce6429028ec841b5426ca3ebf4d91357906276d7474ff47cd92bd469f) (k 7 12 0x71194690833aad44f4ad1b516a1050a6c838991d90a148987f93e91a8c8cc4d218e91306f51a2644d4e5c9f6da146d726c3d9467d9e81a4b95151d89a425d113484ba2d23b3da6a641731f2766910689abc853653e81))))
(br 107
(br 88 (k 6 10 0x4da344693f4cd0339d4c6528c48d25818972bc8342cdc0ea3c92473195c21070211abed84236c271105498eca48aa92b28bfab9299d90aff) (br 112 (br 76 (k 3 6 0x1267fa9c9f28cb9) (br 70 (k 4 6 0x4dab4bb12a5fabc24d2394a6ea321eff) (br 79 (k 4 6 0x3fc36a04b911394a6e7fab485) (k 6 15 0x25cff0af25c7d29cad4086d1f4792565212e53a068a7f97293172519a425d024a9726f15e4297e5d972519d440d4e4d97e204752155e5c9467b)))) (k 7 14 0x4593651c5c51c8c66c2c3e99aff0b923a991c4a12a5062b4994590a9f1765391648c32bfd462323b8ca832148b4f9d45c9422645d13632cdd291244aae451bfd3e7b0ee1b53d27ab68b4a6a32ae93420ca28cc7434ab53e811b2428ee5088b20c948ba91a8cff4fa3425c73a28d2153452331d14669948977f96d534a12557212eb912e39a9ca91723ca8c8ea853293)))
(br 155 (k 0 0 0x0) (br 95 (br 79 (k 7 15 0x2ac1cc671bd1a589524a8d94ed024a51b458f69b04ee428adb45a29a37ca525a285b0dc4b63d81524a147e3a2548d2087b25436aba2ea3a812a8bb43d360674751a3d95a54903295048da4f2534bfc49d217f93f0d3272530f9d8ff1fe9315a409dc69b2843cb17fa4c1bd1a69a489ec5d0f6c83da5f2928e97c6c93bfe3ee1) (br 88 (k 6 9 0xab10f1fd262da6c2052691a2e2a475558bec752394abc246934bd1747e3621e36a4caf55b8490a964b8b657a1eff) (br 85 (k 7 13 0x1b4531f42e2ca4c7fa9c83a4a89a2e53a6c24c6b2076129289a4a9b938ae44c5f1949b8b95b8380b9ff613ba3438455334691f513499461a47d44d1aad0ee51aa42355e3792649d0f15d1741d3626dfea1) (k 7 12 0x1174650f20e730e7450571cd6b0ed2349a5e3662f1b19443e9a3eaba5684d9468d1f4a6ad446ab64246c5053b8fc854592bfc24d4e0be4a8fa36a4c6b22c49a9d6a20e879571ed074a62e7fa4d631ff235784e6b6c8ada46c7f47e4a89a4c0dd0749893318de8b29d5a81)))) (k 7 14 0x4d92133526af0975690a4089099a8d26c9357bfc4bd131ac8999b1757a0e45d0725caf7faac859fe1fe9ea8556a70a492f1d5b43d2343592acd7fa0e1fe55c743d5b53d206cd53a6442d234bd5e28d033662e23b2923a36ae51b8f8af28c5163a36ae60e4951504da34659491f9096126e4b4d24a8adf423e8d90a2b6d0329368d949725490a1e89a92d74a793683c75fe9f))))))
(br 131
(br 109
(br 129
(k 6 13 0x5bc9dcfd2f26b194944ec7c4657255a6ea291f4e5254251dc08ab25e8fa3292ae6d64952f4650f47e7eaaa7c4750f48d194953648d0f465c2496129713e569465892349572d710235d093895abf)
(br 143
(k 6 13 0x1474b16623a8caab3b172aacd53d4f8e14257f0f13e5385c9373b3356f51cfc3fd1d51aa6c715a59b463fcb943f0663c9d23)
(br 108
(k 6 11 0x12529a2cc7d60d5b92a7a2b53f9cc9c4de4297a169592791a1e4dd5355d3f2064ae11214953aa298f091370e29bab6ad2fca790952ff)
(br 157
(k 7 14 0x139b6c751924eb1aae51851c952f49e7e87d6caba7e51a1e466a39726a4fd0f49eb78d14614bb0aa71d466a38323aa0a324fd3743d3549d1948eb779272192671c4a38e95591a33651193fe964952b9f8a2c761f4725e8788cc3cc655d4b31d4fb5aab3d)
(br 80
(br 158
(k 4 8 0x7f9ae7098d6b4fc53a6eb5a7f652d78f)
(br 178 (k 5 11 0x475212724c95b850851c4a38eb5a47541c6afa3689fc8541a6d8519) (br 133 (k 4 9 0x13f24a518a34eaba4c95b8163d73) (br 183 (k 3 5 0x11d50539157a6c8519) (br 171 (k 4 8 0x1471d5ad355052314552e4a9ca5691a1f47) (br 199 (k 3 3 0x43d3f21f47) (br 188 (k 3 5 0x29a8ee052321f47) (br 193 (k 2 2 0x23381) (k 7 15 0x10f34ca31a69fa1f471464c9fc9fa1e93a4c8ca3a7f9c293a9c8eb52c8a33c923a56efc8e95bb523aae91a56e849391d5ce4a8c91dc2e5c4c95a43d2327e87d1ee6ea92548da964519e3919dce34428a6499324746d5195a27e87d1d23b9eac51a8e1a9475f43d1b55d1f8a649cf64c95b9d)))))))))
(br 171 (k 7 14 0x2aca312a538e28724a5392a389f49292a3895453ae45bd4f3796f53d273fa7e4851d18f277f89787a145995653871494a71ae53ae5263112e5994e25cd322d263f12e6394e21cd71f4b9499345388729cd72e5265b15621d466b97e639a42b55b268b3388ff31e6e4a8ff9296f1fd4e77) (br 178 (br 59 (k 4 6 0x10f49d1d48d190e24a94e93) (br 52 (k 2 3 0x11d46523) (br 45 (k 4 7 0x1c49f2cc812b434e42878d350e4e8ea3293) (k 7 15 0x5cac44118519504e1146599a691a7e33eac8ca47732328e8faa1e3c25ca322cd3909358785a9923ce4d8334d43938a2c9d0f8ea3293126a7a6e3069393937878a3192858ea568ca46231a6338a7466dea18fa14669c850f173271731d465263121e9f90f49c3cc751948d0a3f0ce3895a50579325554650a4d)))) (k 4 6 0x2334724a8c9a73f43d0b))))))))
(br 105
(br 100 (k 6 13 0xd91652f5465d9366c94225f0949d26871fe8b9267742c4e89d49859cbd0e85a2e162a0c952145d1d7fabc49a2e858b942d46a7) (br 94 (k 6 13 0x1734d565791337f9af55058a43337f9336ba4f25169b088950a43451591bd476464b4126e6464b3d2366389ec951b485457fc24bd937b2ab60f6a11c487ac68f1d14319) (k 7 14 0x10a5494e42d475710e475fe8babc3fc90c5e3a3691d1b47fa5f099ea844962f0310b1665dbfd0fab8852d8d2979096ca0645cff0f5429911713562349421cc972055e819b28d10e21ce64d95e93a3645dfe8483892a429471d5c8b91a41768e58519a8acb1d5b48483b3d03b1dca78e8f41c5729d1724d93a519f53293)))
(br 107
(br 92
(k 6 13 0x12724687cd5171562849a1622d92a931ccabb5895c0d454ecc74bcc65dc742f6821e84ea4d412f4ca1b51d2f49d50c844847a51ca22f49d50a83250bb438ba2ad469099b19)
(br 146 (br 129 (k 2 2 0x2f4b1) (k 6 15 0x48d0b09dceaf4a99feadb46a3b063194799ac651d4651e475718ea5a7e9387fb84b15c6673b12658ce651d478113aa998e5e9c2d9)) (br 74 (k 6 10 0x4850911aa3c748e93a46a84559323d9462c4e36d23b9108127542b4afaa08ab3ff221ecb128c99b6cf44f455b364243e1355) (br 56 (k 7 14 0x2ec8ea7c57b848eac4bd11d4f9c25897bb524e97a8299a1687a568ba43a323a909322b451abdc231d625edb417b6d90a728ee443364e87a56594cd194a15164254d453fe3a2c6137916d534cd2f6423fcc75850f4bd2b9a863c8d2b43e1355) (br 173 (br 38 (k 5 8 0x141242242ad19eda486ab9126a8ea42a0de442535568b1428ab24ccea1) (br 20 (k 6 9 0x1ac51afc6ca064d6f2384b11633d2c99455b52b68af2c9f48ea9aa08a32ac794fcbb9e86722ea3b691743eaa5f) (k 7 13 0x93a2e90d844591a3c8b64128246de4bf0ff20af2ad1624c9646ca0645d21b08bd2c46ccf5612c935bc9945195e1265eaacaf2a6c22f4af2c9f45187b5592f49f0228cf249d0f9f899a072342d2f45d0faa8ab15723157275d97c2ac9f2345b11a2dde4d65f8d940c4fd843667ab09649ade4ca28d61164fa2ac991245d176851268199c90a1e8ba8cbe17))) (k 6 13 0x2428ee445319c56a3aa6de48e8a2c8517476c2485354772228b2143d17476e64773a476f21769d15d53204c70f64caae3243d17486aa26449a066724258a8eda5f))))))
(br 99
(br 94 (k 5 10 0x4850915651abc50a6c3d94645962b90991462a9e4892e6422254238962ff) (br 85 (k 6 12 0x29c3b0992fea2a090258cec2050a58934215fe8499a26d5c429a47f8d24da8499a462994233946af) (br 88 (k 5 9 0x2e4cd0c466972851dca1142af19a848ee57a8c3b89a42972b3) (br 70 (k 4 6 0xbf28c26d1d9091d5199a99) (br 64 (k 4 6 0x173211e4568eecd0d92be423597e9f) (br 61 (k 4 8 0x224b91fe4d9728e8f25199a99) (k 6 15 0x9b23e42acdfe37a168bc84599164d9e44d977831376752c1c427285fe37a8c5db345c83ec8536458d65f899474b92bd469f)))))))
(br 155 (k 0 0 0x0) (br 89 (k 7 12 0x2150eff29c4e8ca254891c49d5c85cc7d034c9b29f1218e89f29d572bdfe8db244393657af42c4f656893bfc6ca8f1b5149d389792b451dfe8d93a71bf849c6c2bce251bfc9d2ad2a24e5d94684a8aa3bfc49d098fc6c9d2ae4abf) (br 87 (k 7 13 0x1ed1740c671268187b48c70a3a931bcc939d4c398ce5197b4514ba9a4652c38c9d264d8bd51bfc9d16f1fea6c1a06919264949551aac7f846bfe66818a69ce16919038b86743885325263fd7a40c431cc9312399a0649a14399264292449a2e535595abb) (br 85 (k 6 9 0x9729c7f9267310a569468723a36ae4428d281b34709767f99a10f509cd03338bd2985097c81a552551851952a12f4f6bf) (br 95 (br 88 (k 5 13 0x22c9751d1f2f5c24da1293c6c1cdc29da4ead204399368d952ff) (k 7 15 0x13a8dc2449a36338935d92151bfc3986345976c1a46871fe3da6c3d84d21c671168d50897568733fd4e14539a368b18d3e22c3fd2ab525c490714b9169f24e7fa9c5d08749e36409fead498674d893126a5a42ff27d1b51b844eaa628d573653b7fb24475093289228cae4e884a42a326dfebd)) (br 94 (k 4 8 0x11b0a326e42484e25092e26d4eff) (k 7 14 0x266919471f3f9b2ff1465c99a9713a0e6268d31f0e699a46a116d90b65fe4d8a3147030da4aa85729f01fd326328d33273238f8a3ab8ee132ff6ca1c1b29f28dfe539364b8918e68dc7c772429cb650e40d9a8d0b91a497c750eb6a7a10f1d1e93a5691d4242847ab693ab94b87313d0926c8517239a8d3e9309d43a121c45d28c48e3eab926875c94e4cc7326c4fa8c671238faae6ca1c50a9dfec9)))))))))))
(br 86
(br 99
(br 141
(k 6 12 0x598a0db45524b591a5fe871fe7d0bd7fa6c2c4a14393634c241428726c7da38b1285ff131624ca3ecd)
(br 156
(br 88 (k 5 9 0x55cb7a2f1fb68874eeb31314248d478fa770922685a2ec088284b5c428ee45e3ecd) (k 7 13 0x27ad4b22b0a046ba9e93a2671224438e641865168d2a1424336c2c8887336a2a091f3647790866c7c77408195366b9046927b0950a64408e2349b2419464b91244ca1485328d1ae1a47d26e2e668a13362a214d90871ccd7b6a7a0336d34a8626246a184aac669ae14350a3e6cdb46cd645b542a88e26933626564cd35e2adb))
(br 166 (br 102 (k 4 5 0x771a4850d24391758c7caf) (k 7 15 0xb1545414a4bcad22c42d8aa8226c6b94389b6c4b2266f5ac50a3e4f8e24c9b21b2991e4aaff13eaf908559326cc85799adb4264d97f890a6aa1898d94d95e45541544164895845b9da82a1c85292429490eb12ae045a45ac85423c91218590a2ea116aa210f3b5cd572bc8ab6d0244c85b5d6359151205558aa7aa0a5269)) (br 171 (k 6 10 0x44d6353c89ced270fb093fc9aa12690d242b345647d899591f44c955fe2f4a12c612146471b65d5ed236b95f25) (br 176 (k 5 11 0x8ca2f271274fd33208aa2f4faff266d71465eabcac899508e3090a71c5ae4d5fe8499b43) (br 181 (k 6 12 0x13727b2913b8aa533524e364bd4d99b2109ea83151f49ec853f7f8712c4a1848a1364795048fa05364ecd96b8a32f55f25) (br 186 (k 5 10 0x16d564ff1b2508a17f86f09282691429b3349089aaab21605412c6da2c6b2285711c46bac61325) (br 191 (k 6 10 0xbd284692433b49c50a429b2770926aff3341f559156262861247ca12f5fe16aa123e814d8d90a34f8bb3b6b8a32f55f25) (k 7 15 0x123455332bd1335d3f52d2745c93d0456642c088d114992f5425647d35caf40a825999c5555990959c08af408ff49e8223f093fcd7589ec5e9564f8d758966a30859ceb29da4e27f5953d3b49cb2db48224a48702b6b5caa43d4f4ed27348429b32150471204fa2466da85511322e97b2110f9da053624b4160571171208aab17f9211564c93d16a84509c40b4555e942b18489a9128cced9b43)))))))))
(br 107
(br 146
(k 7 11 0x1214651542c48ca34fabc2c4da2da42bd4cc9c9474a67e4dd29a5a4e274ff99cec4fcbf55a6e1564c9a4909f5094e851977154853314699c250b7fd5c9b828d0aa11a4991e55614581506524eb64604b14093b03)
(br 151
(k 6 14 0x4cd432aa9aada9ec3c87bfcaaa6ec2aea54c5db06a9946ff4deda9ac852327290c5c2be6ac2857ce67a4f6531305793aa744d379ea4251d3d9ac24899c250a4319)
(br 156 (k 6 11 0x1374a428caf5396d3888b2be6f1716d919298ac0c91a53090c39b94e49d3325d3e57c2c509266c9239f9212c57e4f95e1b257cdd3f55eaa1b227dbc58afc9f2bf0a15f375bc61aaedb13) (br 171 (k 5 7 0x17d2b76154cab2429acdcff1375bcff8a8ab2dac2a7aff54e434d) (br 176 (k 6 13 0x1175648aa2e908ff43c9aa43372aab2ed44eb0ea9e8e861b315425174872245d21bf909455174aeda8c8ecb6ab2669c21b341484e1242b120686a70cd8aa5229a2d3347d90a1271) (br 181 (k 5 6 0x13533abea7b2910f89c643fe2aa090f54569366534d) (br 186 (k 5 9 0xc0882acc847fc5444dc2cab0329042e6b0f40ea64655b1c6fa27ee16558113da3c26524a5ff43) (br 191 (k 5 9 0x13522a9aca49ac8450d55645859089d8a9211c28ad557994d34a9a5319) (br 196 (k 5 9 0x29e9fa67214ad35303291294853548eb64a4ff8992164490965794654e484e343) (k 7 13 0x4eaa721303292d245cff909ec1ee261eeda5320640e5289a2e4a642a30a0b03373fe2a4ad239a95526b3754e424549da075521684a43799490f3fcbea53131fe5f4ff89db4484e1204fa40cca545212c8815b6f2a79e96f13481d4d298cd0c28569555916169a1fe9bd362a21e8bd35374568214d90c4d379e9554f440d1370b2ac0d36525b453a273d5761244e3393))))))))))
(br 109
(br 135 (k 6 13 0x3fd1326c4fb0c6f15428d3ea0a42e1136439dccd18670afc81a5c7fa76939198999b2f1465fa064ba5f57) (k 7 15 0x57c9f22c1ece62d8ce99916216e11045526cc3a683eb849b30ccd539471f10328d4f2f0339169f28e3e8725e971213e8aa3492725d194398670afc93a4a266a1ced573662a12e92c2d5712e53cbe4210e53a8cb58ceabc9e3e24294a5e26ff))
(br 93
(br 95 (k 6 13 0x3fd0910340b3422f1b15c651cd263188d25c897f8a73fcde2a69318c6f3fca7408ff2361fa4c9729d0e46cff4251329d56e1) (br 87 (k 5 7 0x26ca121c7f90e8d10e66a9a9324e8b94d7fb0c48652485febd) (br 127 (k 7 15 0x8da4b172372711f214ab2f636519414f535ab8bd92a1c24f7f52d0f2f1b250aca264795e9865711a33556618ab2f4850d226aca559b25ea0c6b26d0e6724a494fe29687979bc288e223f2544c43a0dc224cab2659a4da5c2651b132c38f84142471384a95e89b385b2a7) (k 6 10 0x24a44b851b274ab26ccd19a5ad4355cabd7d1b938d93f8733365ea703993693a048d2ae1f946c32f48499a97c6d4f1f))))
(br 153
(k 0 0 0x0)
(br 89
(k 5 11 0x49952af43cff0a9a08bd388bd186793664246461a4697c6d6154cab12e5a946ff7087fa5d62bf)
(br 87 (br 97 (br 156 (k 4 6 0x2fc3989d708f440d056909f409c2b5) (br 84 (k 2 3 0x16920541) (k 5 15 0x1291cc9d0b592aae8909d214872274eceb12c9ac2bf870a76d64d4adc9519ab8875393e81))) (k 3 4 0x2524089328dfee1)) (br 95 (br 88 (k 5 9 0x11b1133990e16883292ae87bfc386360dae1948ab8491b49d2911aab4388740a2cc3) (br 112 (k 7 12 0x8d29c9312743e52a992324c9f45e3649d0f55a2c0e63fa4c5b1dd022363fa1e93234d24251949432a2d42b525e87a363988d494a77f956a30899cc8b1fd2646cab5194ecd16b67c67388ff1954222d1297) (k 7 12 0xab24d231029090e8d9425e82d154691f557131215ea524e8a15454129d570912e518a32f52621e9d28d56ff08b40d134094ecd10f10f1f40d3a44887102b52253e0e290a249f518710e6ac99a3fa0526c3))) (k 7 11 0x12155c819fc54a7c49e428994640c7346ca3538730a98d8fe9f28d0f1f1463fabe1f8a38f8b51fd6352ca340c81c6d3f172424296a5191f24cbd8d89d28c4997b1b5389d97a8c956a71fe870f2ca5ea3eab95724c8dc7cfeff)))))))))
(br 81
(br 141
(br 99 (k 5 9 0x3fc9b334792e44f97a8fc84349b23b90a5e9c448d7a55a84439720daff2e5425ea3e3fceeb1) (br 95 (k 6 11 0x9b424cd0c317aff424cdb09c48f9566c91a4f97a64c848b87fa4cababa925a9574688ba347d6c87325d7ae10bd7fa123fcab70936a1) (br 93 (k 6 12 0x12f28ecbaae8b88926c7122f215050e524a12f52eff14745d677fa7c7f986a74641c5fe27e824bc87539431f) (k 7 15 0x5f20c9b438ee1dcbd4bbfc7fa7c4fc3c24d0e8ba9c53a7ec784b9fede5f4c9af9650fd495bc5b4a4692f61e1c3174f8714854127e3e33461d451fec27117aab9b28fc848f8be4d94e3b8feb17fb0cab0a38862ba1c7f25dfe539b2b3))))
(br 151
(br 109 (k 6 11 0xab2ae8ea424dc772cc834bbfc849494ecd97fa7d2347c47c90cfdfe8ca9c84a5291a429d890d6d294f57329a4ecce1e48632d7) (br 107 (k 7 15 0x1214cc9ba8e9eaa29993d2fe4a1c3519593f4ce46908af94c245f8e2266ab5093f5893d21585224bf70c4c284b12752655d3b285fe7097f2bd3555c3c948e1544a14ea43190b94a545498a1be8ab336b317) (k 7 14 0xb944ccd1430f27c6ca7a9588724cbd5c8bd4e8b124e52af069284d924d0e27cce378cd3f89ecdd5e4dd975fd2eff226579fe4e9425484eabcff648733fd134f9293fdc21c290d5c4724a4a9dc66c5d56bf2266692e1263f99d570c92f912bfa9659906872964aafecb94b4263e971b24391a21d7a70a9dfe3fccd3857e29c4fa1e2ebb)))
(br 156
(br 143 (k 6 13 0x9d61a9c13ac344ce2909629f2bcb303ca829d24c8d38a4250992bf23a53b6c5845395eb1505216196650cdc334e29094221caf42535589b6c7) (k 7 15 0x15f12984a42668ab89cfc6ca7c2532351d3b4850344e7eb79234851d40c34d86439b67faf9412ace12c5214dd3ed71624f92327c936b986af13a48d2140d139f98e31e8ebf13e13271284e14e9216042bd478eb03615454111aaea3a9e93ae11ae61ac65252cd714f0328461abc3255e50b4e6e3246bc85512846bac556246ab27c6b95e66ac58f17))
(br 166
(br 146 (k 6 15 0x474b92068ad85910ff2bcbfbd8c735cdb399125aa841273f4f535515334adfe276aba96a1c555b4f62e3fe163fcc7154b98fc844a4b96ba3e44d1d63ac458d3b2e62a85a8b4123ae1) (k 6 11 0xb12669bc749ba7f1722a7fcac9bb0b450a18ea5670cf541071b08c7589c2a0ca489a5231d6270cd430c9b3362e45dae26a64ceca12f61f21))
(br 171
(br 146 (k 7 15 0x23295ae4ab0fe4b8976d95658573598975d92161818cf5aeff1aeaf13aa71fe5395e485a7170c3425337f94e579666dc7c5e941485fe708e155afc6d923225421b42d2f53d2351d58a822c4db2759122642c7) (k 6 14 0x5c93a9bb0cab13a9b956b789e9fa1ed72fab093a55977170c32f53a1256155afc9b9ae8b96344cd79f97ec7050c55415153591a6e36e1699a1e5c5516063a2fd3d89a2eff))
(br 176
(k 7 14 0x276d71af4727e8aa06bf0e15cc5c956adcee7e3842fe969f92e54ced81a2a2a2fcbb81c5c9993b2f446a8612909454862e1326b8ff3f42d334de2a4ce3aff22e8aa66485fe5548d324a14861226663c263a81c7c425154fdae40d0b9b881d7d8f2533f8b8a4926c31269ab5cc7879372f499c753b23b2945cb689e559066dcadfe40c8aa8aa0a7e9da6a90db4a3a1f5b27f4918e7fa9d7f43)
(br 181
(k 7 15 0xc717e63c5c8ca064fe2ed75048b8d781d1c53a8e4f97e699ae63c3c4a50f84a2a8e93f5be46ff18e48d712854148490a670a36f2f3722aa5a7e45489a2ea4a17452e709b883668aa59199f8d78aa87422f7022b2c722e8f98f1523e8bcfd4b5889eab31551519a08b1a26ff4dd1722f6f52c8bcfdc245d1f2aaff4de422c60725)
(br 186
(k 6 10 0x2663367ec7256919039fb5c85a8f0f05fb86531722687a2e44e669596f2fd0991bfc5589b4fd8e44d476b8b12429d2acacb1e2e322a16049ea669fac45fb85412669ec85fe266ff4a49d2e63f25)
(br 191
(k 7 14 0x13f25263a7ed72fd5f0a0df49351e528ea7691a57171a65f98e85c3c23ac7136d729e669da5691bfc7f870a8290a1449207b112148dae53a2e63a670a35cc74dcdc5598eaf94757c9b6b86cd1494c552140e2e283155754525733485fe1fe63a6d2b9b8c726c5894290a263f25)
(br 196 (k 7 14 0x12922f1d0bb8ea124fe53516048ba1e7fb844ae2a9aa52b127a4748d2f5324d4e2a122e87c847f88b8c95f8ee4767a449c6e21733f10a3cc274217e3ba7a4494371288bdc08ff4d5599084ce1290a16ff45dc21375d4f434cab7fa3e63af56325) (br 146 (br 144 (k 4 5 0x1371271727aa2aaaff26f59) (br 160 (k 4 8 0x3e97a4eb1a9ec548ad2c8b9feb9a3345) (br 112 (k 4 9 0x5597289cfcaf4dd0b13f4ce1289bfc5fa9717) (br 88 (k 5 14 0xab4dc4ecbdb1b0ebdaba57ade44e7e99bfc94a7ea5a0717186579671f0ff35cee469128ea7ac7) (k 7 14 0x1927715e63a2454992bf0f264cf48fa6e5bd3f9187726cbfc88d727e4ff22ff4dd1f3989d475125a959474b517a792a6e2a117e9e8ee325124f4894c84eb24bd26542311b2ac88aa97594d55dc886d2f6d28c88928abf28a63cf44747a5e8da46a86e2410ee475126b8c95f8af2ccd336e7a26f594fd492068ab3254dc5425111d559321cd7b81))))) (br 76 (k 6 11 0x4cd092126692389cfcd70de3f93e9fb2f371239f93f1723a48d174758e45d1d6988ed4441645812c541619b6ff0ff6392655849a9cb6a5c9ba7d863fdaf0f) (k 7 12 0x31c4997a81ac45fb8487c844a51d4f6a25090f70ae24de42594a118ebd1179eb646dc0c5ea076d25749d8935485492e290e75912429bdb4a3a1e8ba523358f3de29c44fdae9b95f4fe2e25cab35cc78792947535252a0aa33d555fe2533d524b7a7e87d44648cd2e563b12524ad2958e044f6a2d3b227111dc0a847fb8487c873a85)))))))))))))
(br 76
(br 141
(br 99 (k 6 12 0x10291942204a1a5a1c17b5b4a51f4cdfe849572f63b2111d2f54238899bfcab90c4c5c94ea48b6292ab21d473ba3ecd10e5c99a558cda1a2eb1) (br 93 (k 6 11 0x2f4979034f99b170c38f93e55a5e26ccd8ba9c30d47338ae93a2e10a5ea2f21152d90d26cad50e364bd2854e25f1f2ad452d52e11a3485a50d356d474feff) (br 89 (k 3 6 0x10f27d273fc53b4ce1) (k 7 15 0xca44a1c3f93f215032f45897b0f49d1f2ae8796a3fa8aff61a5c3fa6c7fa7eafa5e9ba4e8b88148d2144c9561a7c9793e8b92f55e4e12143d9aa085f612438528290cac3ca6c6523e93c6586a729234a066caac8b))))
(br 151
(br 107 (br 135 (k 6 12 0xee1dd2e39aac34942832f48b21c11c544cd5c942549634b2526cdfd2e931422a41cc8ebfa5d262f46541a9c425b29d9424f52b4648949916d3) (br 108 (k 4 7 0x2132548d213fc2867a44c4c499565d91717) (k 6 15 0x14122e812f446a84770e2588b1185735e94264c89d1475a48bb34ca7aba773323a2168ba3a8cae4ab2c48ca9d264667646492aaaff48d7a3b94321053c84812c5264f8e12c6929d8612c57a348ee49))) (br 109 (k 5 9 0x156669a69710a3b9b250a069f10344d1993a9d2314f1f) (br 89 (k 5 8 0x206a725c4292eff0d95382f6425aa5c5ea3ea77faec77) (br 85 (k 3 5 0xaba066ca9d17) (br 83 (k 5 9 0xb933489a76819426cc3c4399a5c8828cc9c8fa0623eff9ea2e36517178870b57f45cca95a32bb) (k 6 15 0x398fa364854b8d92d50e3f8898be3599d271b25aa1c8311fa390e939fc5e9b2975d91d25c2550ebb1fd263bbfc908fe6c8cd5d93f170fe242bd284b52c53f0f))))))
(br 161
(k 7 14 0x2522ae6ccf53f8994f27e1681b5c4f942588cd126c35395625ccd5d945365216bc5c6c9574ed491a4d9558d91a53e50949284d95d86bc74cd5896ac71b69f83fd5d2724689a073f6ba6e49cbb13ed31b295b5e2e284712c436d43711425ec8541638424b95e91a8eac458e0481504e17fc950f)
(br 166
(k 7 14 0xa15dbfcdb4dcb335c8eb1c63c7c23abb34dfe9ba3e44c8ea6cb9639ae81dbc29cb38f9b669a6e27b134758e2df0b4fd136be6c2e53e2e45f4b94e5594727cff6192144cb14f58e515216bc5c2751d2f5fe2f5ae174bd53a4c81a3a4dcdb8f8cd2aca393ec38b89b1754547445d62cd639174a5214744eede9f93e349431340daf39)
(br 171
(br 135 (k 0 0 0x0) (br 146 (k 7 15 0xab34e2e7f1a75f172559a73f4dc1047753c7c1f61289a3a2f56d2751d5cb1c858bb0bebe57f1e31c7e2795f3f90344e7e466fed704990a5ea5c776185ab0d669fa666989ea5d762ed0e2cc8ba1c552e47d6393d1ddaeff) (k 6 9 0xa74fd3714e599b69bc7c2cca130a8ba7ab143841ac4ab29d9a504812acfac712142ede48d1d1fd03af903a7a7ed7)))
(br 176
(br 146 (br 61 (k 5 9 0xd73fca72ad1f2cc6c8bd3c90e58b1c5390e6b9fec30fa4e91f1f51adb) (br 181 (k 5 12 0xdca8a795a451504a11866b14e499565997661c8427dae63d2c6b98eb120629cab2ccfa54926db) (k 6 15 0x49c5c63c7c5ea3aff0d743825dfe40a8e9acf5830ba4693b753c93f3fc9f3591731cd7a589daa68fbfd359089d5b53d235b66729646ada4856d4e8ff1fec7c84b15ea3a2356d26658a42bd4747f7f))) (k 5 8 0x42429d86599b71f09f6195621d77170a184a2ec722e94a428e92984a06d7))
(br 181 (k 7 13 0x9b9b71f13a8e936668fac71565dc5c2868a9f8fe284776391342db2d728ead8a72ccdb8f93f13e4bb4c90ade54aedfe25ca72ae2e2e270a83456357b5a449365ae23b3d1567d0fa8e9dc9ea3a3ea243e9545067ad72e42851a5e9028e8ab204fa9b63c950f) (br 191 (k 6 12 0x3357d474a123e6c926235436d6444758e6bd248b949b691f66d548b98e2525598e8d174709027d1c31d4d863a34a4af49d47512242d74755f23aa0c9c90c5e323fe5725) (br 61 (k 7 12 0xdb14e55b5c6b9a7172926cb1c4758e29d871f1b625d337f93e559663fda61fe24d147f484d96b86c97b2136c9eac58e27e9bb5cc718f1718e61c7c282c725d2730e3e50bff27251459e8e12764ab696d5f4639a66bc951a2674748c935e99b75) (br 186 (k 6 10 0x212a29c33d11b6d2829091770a7470962cd13b5251f33a062424299d7a4f4ba1566d9ae63ada5e99d1a2329ed045cc853b25) (br 201 (k 7 13 0x49d4f4dc9f31c5d92f1f05dbe927170cd4747d638c78b9136b94c9389f8b8c78f8a12831f4ecbd7f89f13f272fa49c5c4758e4bc7c9aa82b4aceaaaa695bfcce4fd5f4dc6bc5cc727c9d97aff0db30e7b1f0b92745c8b99c6d9871f081adaa6aabfc5625d270fac727e93b5d1713b47dfe4991f49e6a2833dbe96d6d99c7f25) (k 6 10 0x4fc63c5d370b363c7d2729ed713336cd37fa4e27ca72ce3e4fc9e936ff45d8e3fdaf2523e6b8d4ab6ff1ff171ff1f35e4b89))))))))))))
(br 141
(br 56
(br 61 (br 99 (k 2 2 0x2c4bd) (k 5 15 0x3ba9cff14e508909263bac4a72852e2f4a116cf23f9b22f55266afc5393eb312e2f4cd30d7ed3)) (k 6 10 0x335625d9429709545d7658a7c4ad86a70a749c3bbfd86b3141285fe878935392ed30a7588d23e93ec7))
(br 51
(k 7 12 0x25c8705ec84b550ce606d509c290a7e2661afc5f94eb312e1420da7c8d30d7ed331c438ff49d174f94e28453a2f214b90f27ca749c90a2666bfd86598a7204a169843aad1329ccd2ccb9172a0af58e85)
(br 46
(br 66 (k 6 13 0x12eb92a423ec34b95225d2645ac4909629f0a9282811b3210ee4aac586a714e1ff212c586b31214f92e4849f234bd53aec5e89f58b1ce1) (k 6 15 0x47c2c4fe398ee4bbfc144cd5492a468f23096a3250224c772f56221c972f49b70afc2c57e5393eb30b15f893365fed317a46962c7))
(br 41 (br 66 (k 6 11 0x58952c32425092a58a7cab24287acc8fad2368fe3b93ebb08ba1c691f4cd559665c9415e91d23a5ea1cb933562c7) (br 99 (k 1 1 0xbd) (k 6 15 0x3fc47c93589925e93625d3e25c9b234931163992e1eaba3ea3a9f5a95266afcab12747cff5facc2a4ab24c54a5d7e25dfec3))) (br 36 (k 6 8 0x31c5393e63a145f98e618b93250a611a64298e810c322d4e4f8731fca922d7e63ac427c9b5f90ae1) (br 66 (k 7 13 0x2a4a12c4771625e9764d9429743c449524a8872552745d7658a7c21d3e1e4b92a43693a810ca4a87f95ac586a707f13eb5c5d2f24d4e4b8909627f25c4b93e45d4e41aedfe29c8387aac19b41618c3908ff58acc126599363ea1c777fa4e27c778791d44d171b2abc9d4e4bb4c5392114313102cd5588744d3e0b3ac8768b8ee8711653912b933562c7) (br 99 (k 3 3 0x2348fac4bd) (k 7 15 0x2271f14e3b92eff07d30d6a06d2350e4747d53ad4e62788e91ab53f889cbce113e55abe91c9c7090eaac5d1611ab11dc9f24c4fb84790da4f926a12422daf52e1f55266afc49c5721c775f94e4facc2f57e1cc974bd174f850d84599934d292abc95fed3))))))))
(br 99 (k 6 13 0x414747d29c3ca269e8da4ea3a3eaac3ca3a8d2e45654d4f64238a82bd0fa8e94e5cb6c698e6474a61551d3b86d47479285122867ab1) (br 107 (br 140 (k 4 7 0x13a9ea04a108199a4ee150521) (k 7 15 0xd9b1a667345cd330c408e65cc0c7fa428ba1281a3a53172a093a9087439986818792c487484a62f109475175593a25cd34cdfe771762c521b78fe1f89e48533579039fa5e7fcac1e5624087f9571d1566d2754290a833d2821491a508f29b)) (br 109 (k 6 13 0x3eb16ab274b993a9c81a3b374bc9ba5c0cf1f285491e64eb1aae1fe7e1dc8758d3f399574b8a1505a6ff) (k 7 14 0x283295d9629f0fe4b82e92a9f21d76ff0ff21dc240d3e176939fe7f1769556d1940d86a722e4fa062e5175d8958a644aedfeab0ab408d22e8ab4391a49887649415e887485c21ff576347fded6916270924409b4a68fa4ea7b2161abc5395e1ed572bdfe505215dacc266b1185812854149d5e4a4b98b83b9294fc799e912b118458e0446962a1505fed3)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, true), (137, false), (125, false), (131, false), (143, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3.main
