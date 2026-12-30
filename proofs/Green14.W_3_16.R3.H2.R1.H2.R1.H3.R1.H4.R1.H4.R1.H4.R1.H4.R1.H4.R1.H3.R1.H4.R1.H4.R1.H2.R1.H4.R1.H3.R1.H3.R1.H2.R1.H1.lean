import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1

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
    ClosedState 115 238 (0x10040020000000000000000000000000, 0x82092ffa4000000000000000000000000000) := by
  exact (br 146
(br 129
(br 107
(br 105 (k 4 7 0x13d52c9521c8d176538a96cadc4dd292b8ca9f) (br 140 (k 6 10 0x33d152528aa8c2b7423076233d2226ec131722286e248d17a0cf428c871ad9e8ad2c42d3e579334567e4debe33c53cce9edb) (br 150 (k 4 7 0x67a6253976a12168aa3497) (br 145 (k 6 14 0x2b24f5592f69ebb93d27a6dcdebeb39be566ae27caf37cd70b14288a62a29114c54540a52285315cb149eab25e9aa51aec9489f5b986d9) (k 6 15 0x1459eab30b15950e169f0ad85a528ab6c9fa5606d6c97a62d648b8792be173d16e9528c2bcb985b6e6e12a439b65189528db337af86c99e875d417aea9528cdbaaa3aa113750a3b4b)))))
(br 111
(k 7 14 0x4fe3c98c8c56b6c9ea9c232549fb4554d294c55e45d1925d86183295e4c94f63a84b3c53eeec394e8b8aca9f5710f7759c2f742bca7a94912971dca2a869ec5d725dc8dd9d5745d8617b2350c5eb26130b15a13d4b4da3ed64bd324db5c8c93051126d862b61315)
(br 103
(br 132 (k 6 7 0x5bd2e7eb510e51b244fd528d96946cfe29ca123d6ebf10e4b94252d7e538a9314a29570b455932f) (br 97 (k 5 10 0x27e35946b54b44fd114a946ab0fd4c67e8dafc0c540a54a312d115590b4b97f17) (k 6 15 0x1dd3d2252b29e172f59d4b27a85ab717266a98813153da29196a89536d574f58c27ad52ae9e5162f5925e53e36315438bcc494a7a5e52925697a1d7e2ad336493d4a55745e331d)))
(br 139 (br 152 (k 4 6 0x4dd232528e972bb2b6c515a61a3ad9) (k 7 15 0x3250b2dc9eb14bb1761414f543aba370b4b97e2730b2166998b1557d3c224750772265ebaabcb78594e5c4814458a284915867a50653453646ca2a5654d4e52d4f6169493d5c58a454c54a702455193150b4a6ee5846cd0511b690b2169ed85711b3414468ac327a5d8a2a871952cd3948a1305b31d)) (br 151 (br 95 (k 4 6 0x64957091773d13184ca434d438495f15) (br 83 (k 4 9 0x1427321e6e578952bda7094c51d) (br 152 (k 1 1 0x129) (br 142 (k 2 3 0x9eb6529) (k 7 15 0x42d334a51513d4a66e5a9924553391abe1f4774ad3d2b5b20d2a15c51162977091455752d2138729a5a69e43ddc31a752253da299d556ba96cdcb78584dd56468ee6496f0b628c59982352299d3c69993098a90958e52af))))) (k 7 14 0x564c529cac8c54a84aa84812467aa5c249e987451b2948fe62cc4b91614c53729e5216e2dcab48e6f090fa91a629b24684a2298b0c5363647a8a55a7a94c75b2252a69866dc25598a9235ad535dafc2558a6d91529cbb5fabc4251d4f5b22e49f424c38a9774f))))))
(br 139
(br 111
(br 103 (k 5 9 0x5d28ca98a39dabc2256a5e95260b0c4dd22a3a7ab89831d4c454942e1) (br 138 (k 5 12 0x5eae469abc85b0c35976d71570935fa5ec70935ea8c63ac28daecaf5092a14275224bb5c982e1) (br 133 (k 6 11 0x146c927c408891d5922050e50d3e5eae496a32325194b5125154735926c31265d946325722ad8617c7757cec1ad5661b5c28497968a9254a32bcb9698bd2b55d28a63cb632e1) (br 93 (br 148 (k 3 5 0xb9304ad2f4b5) (k 7 15 0x136a1464b90fd1ed426095a6493e5ee84b0a365c8a1304c92b49f2f7438317298a3a3251a498b92b5c23857a891724c51d6493f8d0b94642fedaae9fa51a84ad305c24759221ca34757b79123addbc304ad4993e2e4af4759234ca94757b3d)) (k 5 7 0xe15151d17ab88a913ebd2b5c22d537257198ea2531)))))
(br 107 (br 105 (br 92 (k 4 7 0x3f5153142a68a7ea2a90c2c4853249952bb) (br 98 (k 4 8 0xc48d63f51d6caba98aac51d7a4f9326cb1d29) (k 6 15 0x2bd2324cb72ec11649adca731cab28cca2850a2dca32bcfa28522132ab4a4bb4ab643650b558d9455292ad6e5daa424c6b85a2a285295da62bd))) (k 7 14 0x2bcc708acdd5e9da16a9dbd3f147c0a7654d439bd2c42c33e9695a16a1a98932348351cb4c30a330d53a38cf95a8617667a9e9bd2ca5d0e7a19e49b72c7d2cc754d6f4ae5231d6f2be171912f4988328c93638a5a8d3b9f8a5d4d2b42d5eab22a499b257d460ab629b34b57843d3caf5d89332e9ba8caf286a7aee7f23)) (br 97 (k 6 11 0x1454ed4f27d925aa325dc8596a5c3f55d64a5a2b213d0537325565a890aad9f1b1928ca6e28d215a90656556af) (br 112 (k 6 11 0x1154e51b05b518deb992641893127734bcb4bda5e59e36578a331c63b7cdc549764f98e5386b2b2a157b4c516de6993d10b21ab959ae89ea848f5565b19) (br 77 (k 4 9 0x26f4f27ccf9dc6c9da8cc7073b7a7a51906af) (k 7 14 0x12b2deaba8ca9b2e51ab69bb46831a331d4248a42d30b727f3e4f5573f5154855e54d3750d8359c96a2a34e8ac7cf52fc59672872f13e3156f59c091b31d6114397ace34cbb9ed16da1475715ebb46cc7bbae4a2ade34eae12eb9d4c9c93990aded312169d5d5e27c34ea6af5d9678dd3caaa5e4f98e25ea9dbcbb55cb7aaaaba8c54eaeb9a0c62aaa50b4d5f3b))))))
(br 133
(br 111
(br 151
(k 7 14 0x14260d1494ccd154844f9774f1438c9a65068a12eb9182c7246ab968ab4a62a34e42e1063d64817090f3b102a2a5232572910752253da29552857255a52af24cc1a46698ab34d23998c6c8d555068a31cb996a42d70bd2b4c72e6461359309)
(br 163 (k 7 13 0x4b8754ed92a690e2aaa1325b64857ab906f5cd5f555420ada08ad2bcb52e2b5912f5214f6322e48d2f4c12a4ad918a3254a72a4b969b84a2aa65c85092e54a3c508deb912e817094f4ed924fabc49a32919a65c9751a7215eb5c2e52e134891b6755a95f4ed92c3) (br 167 (k 6 10 0x1410ad3f6ea950ad5754d8ab425f76b5911944935c69113262b212762e521515298c9a6635354a4fda09451af3391cf44252eb3919438b93b94edb) (br 179 (k 5 7 0x30cb9afb249dabe99a36d30c956511afcb42c33baba5741) (br 183 (k 6 11 0x1234acb9b17571746b13b2c359abaeec39aec8b06952eec398ec8b06a318e6b8a0aa779224b0c56af21) (br 187 (k 5 6 0x15b253434cd1b4ecad9ae4f529a1973999af56e7757) (br 195 (k 6 12 0x62c7735dc76edaf68c9d9ae8490935ebf435cc9a953586bf2b28a95a72a1895de4d750eaf232a6a1a771b) (br 199 (k 6 14 0x11b1616186ec595e4ccc32bd1e23291cac4f2f85f23c751846b2387eae48f4a5613bd5c6715e84a9c7096a5ca4684b1c95a8650d2b8ca46d7) (k 7 14 0x4f4db2664b45ca527d1868f28a9d8975c846a15565648d3bad84a4a74faf6a9cecdbc593b27ac32a6854d509a1d5c2f4c1708db2d57284b1cafa5691b4ed7861cad23cfb464eeb64b52357e86d7252af8a2d5cabb0cd7426861af5750ea630cbb176d70be619af579195730cc727a90b5cace2d4599a3797)))))))))
(br 103
(k 7 12 0x464ab1b62ee7657d048d899abc90c256a16f1b2bd334f5562533325cbb2436f1b71b8c835abd934f28c32666968c95052da292d504ab709574cdae2ae132f1aea9a86618874ecc3519532ccc364c42a2aa318660cc3645465ce5f6f5780e6af13d2a3fd6443cf44a5c2284c92d61261a8ca29c26bb6e66166a31c261b229536e3737)
(br 107
(br 105 (k 7 12 0x2de48d41a7b1eaf84a9fc9fa38b0a3c534ae6f670f25498a2dd735913e27c7f9b9475789927cab28ebdaf8a138541a7cf44f95e17b47af8bd2e69f21070d76aeb194db786cd84489c25ecacabd3d3da28c7282a6dbd638a8a2ac73d4665a5f52d2f557908a2a7c4f59c26d3e672f) (br 93 (k 6 7 0x25453e7a578c74253397c8c56567af95e4cd2350d9797cb45e93d25263cbcf253c8f5bd2f43896cbc9f19) (br 99 (k 6 12 0x378b650cb354d33afa8436e8e27e5a9da5c57aacb7899d1ebf191b69eb1e57c8c5bd0e2cd234ce7a4cdb737346466c64f4ad5b68628a84d8e4648e672f) (br 75 (k 7 14 0x246a19434645326e8ca0c9330d2d0fa5697a96c8c8659ca192696a469f09eaa7373fd7c8f2bf261b7374646da56b3c8d93107431725594ec32d89bb2eb3a5649e4c8c9878354ef75711554d454e6468c92f9687320d5f63) (k 7 12 0x2b23f67a47cdc2a485456464f5119bd3c9bdbcaba324cd6f0819e85e954843a94edb5089524699cbd215588aa5ebaa5499ac6db46abc36c5769eb7abea3a5f190af9baacafade558ab5165f2d999194b457d1ec673)))))
(br 99
(br 163 (br 157 (k 4 7 0x185c35f26c5aa6f8f2ce9bdbc51a6ebaa7aaf) (k 7 15 0x609cc8c9849ece450ade5a8a6a7a61664fd4b9762d55facae42fa36a7ac5354bd8c8bd919722733d15d55d454cd63979b79931e5193397ecc439b697a7aaf3f5422f4b927c9793f9914e4f8c5244c127cb98c984fd4b8af364358ea49ae451af5a6e1)) (br 171 (k 6 11 0x17758cb1d14adcec9dab6af2e6ada2ac5c2467d2f70887a292f25e9eab2878482d612aca5aa2cbca29573d36d5e4f5674be7737) (br 151 (br 132 (k 5 10 0x58c8fb3dcd5f6bda32bf5b27aa2b664f4ad59946a1cdd23) (k 7 15 0xb348d43969a61a72dbdaea5b577aeb852114370ccc4f5c2aea676306e27ab92594134c6996ab93985aae50e25cd32d4fa4f52345096a8269a6ee1ac97b58d5d48533c787749a233b232568ee5391e456b62df454566eaf)) (k 6 13 0x13f0913ee10de99923566be564e1d7b3e26d1e4f869dbd5f4cd5e8711e4f8d32acd527d5ea305398262b8539ac95f9113e10e4f96ea14cc6f2ad5e4e57b4cebf3d0af70972db))))
(br 151 (br 87 (br 153 (k 6 10 0x55a5277252a72128f109599b7c71735396ea3eeda313b4253ed1af66de5c2b2c5556ba8a87727d774f) (br 132 (k 4 7 0xa32ccb55bcae95ab7c8cbb13d225425998ad3) (k 7 15 0x1726ac8cb328d594ec6aa53630d5b1967872ecb1946d3141535c2326776f16395ac23b8774ac94a24949746dbe963169958ee44dbcbbb6941a6891a6e891deba9ed14649a6635614d6da34d41a6afa56c84518b639af65d9a6b18a74de7658c894f68b2d))) (k 5 9 0x5092a5cb4c515a62e6d34de12731232ceae34e8a90a5a2c6d384a5cbb)) (k 5 9 0x1876f27c2bd0e3cd64172a1245619992e2e5a73d15edb))))))
(br 105 (k 4 7 0x12929d374242fdc28492a5c99315) (br 111 (br 132 (k 3 4 0x48dc31524729) (k 6 15 0x4cd290ab3059e5e9331dcc75da52e10b52ad9e94b0cb917e6d8b94d84392b5909321d425c956bf4fd3759c5cb6dc251d3f4dd87154c51d)) (k 5 7 0x24ca751d152124262ac71865f97217ee14ee2b37262b48ab4648c97f157093345612cf))))))
(br 140
(br 133
(br 167
(br 102
(br 107 (k 7 13 0x2d12f2184f7f2428795528694d15154f666612ae5d9a6908469fcbb2bcd3999354a53b4de1e27e066f26e43c57948e66a956a726e67d3799aa22e6060f25598444abe8a28b5126e429909f5c93548d1124d56df20717) (br 111 (k 5 11 0xb92ac25eee5151b4a54e2e6aea388510f3a12f7755d47c59ac4fa8e1186b431234455659) (br 139 (k 4 10 0x4853f1869da57576257f5d49fa1f434bd03) (k 7 15 0x2668da226b29cb3314619324d68e1a6c52ce6e1bc8d34d5509e0d81be0b5e6673a6b0ce81a6eb3132548734991ac515639b0e6a9458dd0d4e26653a56ab2862c87962a7a99123292f56e22442912699066b29c53d5455a666196e53b145cacd5e1269bb3eb350c22586591ac370d6451663594c57d562b926a726e3595e994bc3c244e199a428d8af5992146cb214eaf62a872f))))
(br 94
(k 6 11 0xbb4548de346194b6122e9b13faaac2c6a2a8509bdad57c6943bb86fae4b5a950a5ac874dcf46b99e8b8d76fc1511133485ae46ca75b99e8b96b2f)
(br 158
(br 151 (k 4 9 0x999be4556e8bae45cdf44ce2ad54dd29) (k 7 15 0x9db5d3f43d1713326e6ac0d21515296ba7e455035761e25cbb40d9e8bd5c43d036b9354cd45abaee53a8e5ba7e40d9e8ba534326abdaae67a7ea392140e2e22b575166f6b192137214d5a75c8abbe933a293f51652df))
(br 174 (k 6 13 0x26a94d851146d4326e8b9af052a3911b69fa529190f832477523654e6a9bd64529c28dcbc9aa6e4a5376da5ead) (br 86 (br 130 (k 4 9 0x34ab2af30c97b84a52e46f95181b5d17) (k 7 15 0x2a2c0acadb1e4954bcb09614ceca26765cec8446d3f6d8d73c9554a96190a5f8d1234a499d95b697df421f33aca92a0a7e8d86fa2e959d8d72de46544a0d94c56f4a898b8d9091b97dd49d96590a6e97db44cdb62e56d6858d224c590a5f3505ca56b23546bae553908af2e65f15)) (br 182 (br 38 (k 5 10 0x6fa5eaf22eb93843886a60a22a10d55794a70de46aa23551826ab5c3055e305c2305ae8d) (br 30 (k 4 6 0xb93845cb5d555e4709ae8d) (k 7 14 0x4bdaa64982af22ea514260b842066fa2f05a2a1ed712a36d722e50e48936254b9529157085c9c2990d47130511508af244a51b635942b9aa86aabce1296f21ab0536c9dc852f6b9b4674d557a76708db4bca15c86ac14db4852f6b8d7aa8508b259aaaaf244a5182d7468749aa2a25f5159515aa9651d542246b1abce14eef24850f40d156b852a3c6b1c2a12cc70a2b5514a50b5d1a2d))) (k 6 14 0x8537ca726542388b52c9665158aaf244629aa36d4541542e125e82b5caa92a5555e6da5e9a862b6e8b7d)))))))
(br 157
(br 158 (k 7 14 0x57d8b6ba6e8799e43d4735d864dd1518e67c868257e6656e2f570c5dfd75638e65fd755ca8a4d55f94b7ca3887abec733d1737cabac65cd1e4237e6a94d0c9b90f5ed578b8cda09be18e9bd0449a64df8a8a4aa2bbaaf8b2e6afab2c7356672f) (br 102 (br 139 (k 4 8 0xdf2f2aaab695d5d2f31543) (k 7 13 0x3144dd2e5781b4dcaba6e4f5b46ae1d4e29d3713753aac832bc5998a97618a2a9d874dd6d26f15a08aaabec3ae662a9e670f151a19666288912e55a66f243d574fd37a084553587a8f7f2aeafa8f9725ea8a8f7399b1c6aa6e43c9f5bd5f4dd47bc8aba6f15a092f57d5751e66d728e2ac9aa22a72c8c729c75238a7126aca6aadd5d47358935653551e8631cab156b94a5aedf)) (br 94 (k 5 12 0x296ca64b3acab1a55cc9b6943294c996a2b210a5444c9aa955b6a2b2f1ae8b9bf05) (br 150 (k 6 13 0x9f31cdf4fd172668b9be33d3737e36add6426f57ac9aa1bf5988a36872b26fa2e95063de6ae6a8df5ce3657d47a1c849ba8612952b1ca72deaf33d6a4c9ae384d750dbe544d78b98b5ce672f) (br 182 (k 7 13 0x16a4bd21649646fa2ea11ac5aaccd72aea8965505514d6425467e37d2f8aab453a2e5a9be8a9510e461c555a2d15e6b9654555a3d111529926a9825a9591af214bc8daa30518715569348b8e1296f2485054bd4222b2f56505aa9214bcdf45dae6d) (k 7 15 0x314a11154d6b290a5e82abc57a1c6a942e1244d718f24d112965e63581ac9332c321157c6e0eca37d5f45cac94b55ba91b8290f157accfd2f1ae97a4c97a953751e2a31b5927f75286adaaeb0947c6c85059a8baa8d9f2ca9ac8451dae9ba2f052228acbf9a2b24ab0690d9497aeaacd54c6c177aad14697a429a921829752b2bacd515161b2a2b212668da2b2f1354be428ac155b9d))))))
(br 112
(br 151
(br 158 (k 5 9 0xc5adaacb1c8f2ae5da668aae499a2ed54a4aba8337) (br 182 (k 5 13 0x62d5596b32acac36b4dd492369fd746ba92df45d41) (k 7 15 0x2678d6741358e55a52cd2f4a1a66b1ab24a5439fa375d0cd2f61e90e145699a4fd1baedd4aa899d6466d05295571ae6955d68dace96365577566ba5ec544ce925dd29aa9556cda12972a45d33c593f4deb250d47b1cb490a9305)))
(br 139 (br 176 (k 3 4 0x5b57556505) (br 186 (k 4 7 0xa2aba56aef3313356e8ab6cf48788da2b0329) (k 6 15 0x133066cad8b57d334a521a2a7a4ad33a393325cd343e6e315796bda356d7f9fdac9e8a151d592b7459694594a665150f4ce5757094a433d1be63b3490af68a55d034fdb1666ee4a565c09054f6bb43))) (br 111 (k 7 14 0x48d15287214b463d59abccd2b46c8de1c96a66a4a7b7f28a8aa5a99a377724695a376f1215665a9185cdcd2334e66484cd959454867b47266adaaea3a36a0a4295a530f0a398f8b6bd5b35855ab561aa8bd478ae9a44fa189536c56cf5433f) (br 135 (br 144 (k 4 6 0x2d73f46d434ac8da872d) (br 186 (k 3 4 0x18ebb9af33) (k 6 15 0xa730d475925494a2a4a52d46cd61274551d1562947aa9374b52ba1b345ad595066e94a56a39b19992b4cf4e4dd47ce8b9ccd2bc992bc492bbfa36db))) (k 7 11 0x12d27a94d048dae6a1abe5cd7758eaf3326696a52a72ba9fa66506364cca7ab959a1cdc9991e20b57579334a53e4cc82a66de50d6113390a0b57af856a5abfad6db161acafe8722b054f66ed7053a34a12ac979f84a9426a95ab0d649995edb22b054f66ecf)))))
(br 107
(br 162
(br 158 (k 4 6 0x50ca1c5ca1c3d4724294d5d37) (br 109 (k 5 7 0xc32ef3357ca0986576c22bed6a1cdcc7abeb5a0b47) (k 7 15 0x4c8bd55ca560b423892b4cd174dd43a88c1266822666fd65412aea39bf2b4d6c2585434dc6531622cd25a27d1737d9a2b34788a1c55d5f45d9a43adb7528653abe5ae8eae93754d294ad75a09866fa2f052569aaa6afa8291961a3a2f21)))
(br 182
(k 6 11 0x13745c4acdf66a2e30d1737e7a574df45e5e6dcb4a0a7ab1abe4beae8b8db336570f28e979be61c54aba7aa9ac321)
(br 187
(k 6 14 0x57d174dcb7a56a1abeababa55cc7979866fa2f2d25e6f9871527ab1abeaba568bc3c574f22bf515655d5d5154d59a50e5e2a33743d476d98b5f4c735455d6bbfb2f534de7b33)
(br 192 (k 5 7 0x4b54728290cbca0aaea88a8cbe86a4c3cae9358792b48d478a8df30d179095345cc337e5b59) (br 197 (k 7 15 0x4d5214ce8eaf63cdf5fd6f48c90aa691d7c5ee662ab3337e5a90cbc908df97a670f21e9192381a420af5590eb899f2f61cb5a873755d479993343d2f4852d8b9334852d27a90a4696aac936f86acf52d2b58759) (br 202 (k 6 11 0x2be96df56112fa0aa36f26696cdd530a0b6ccd4844d59a90d0e1e91899a0aae94e6fd0cb5ac33524288aa34197aa763) (br 207 (k 6 13 0x121a1aa691a57575fd6f43ca0aae5fe7a95cbcb0a87471866f9575fd5f43d17558aba8f3361d6b30daa5f58e37d1754547b7aa655d695bcd52af334b50f4452f9b86695b15596c359) (br 212 (k 6 9 0x30650e7b575bc486870f171a092d55e7b2f0ad5252d4f6fa5fd214ad2d45ede28688ccd034b66e4cd6f45ea759) (br 217 (k 6 10 0x99cbccbb1ec3afedf5bc979214be870f25ea1d1c61a666fade2de90aad7133e1e37d618b905a3899c5e5f59) (br 222 (k 6 11 0x15399a8695d5d6f121a1c3c88ac34727aa0afe95cbc61a2eae89bd75654d53d99935575654f61e4bd478a92f54d414d64255d112965b59) (k 7 13 0x25b2f60ca9cf521143abade287334b5219793d18f4387a8ecd1438793eafade4f56b5065ea3a944bd5f5bca4c3d4799b0e5f497cf4bda098650d6f43d472572f6fae49ea6a959696349bd7535156aed94a9cf6664cd7559505a88a99ab3d26f5d819615fd6f19f2f51e2a5855333456df58d908c326ea995c8ba965b59)))))))))))
(br 102
(br 182 (k 6 14 0x11b485354dc6194146cb8d1e1e639be4dd418ba4222eb0cdd3f46d4121e639bf354875e9195345d3f46d2148f3a6b2a24bf42b8a429a8ad5d6835515e43cc7538a3c3d86b3) (br 177 (k 7 14 0x9ad0c2ad5f48e6653a833f2669aa8e4f57356d5746d47358c3a9c5eadcc7a19214a535133a0d753d62881aaf411c5812829128321aac3c4f58a119411a9552ca56506b618f5518b41c585da82aeadc9729c61d4ea0b1e872f031f16adcfd6f6750f46d23316b9b3a53d1cd65dd5731d4729e86173411c4a0a44afd46aadf) (br 187 (k 6 13 0x5448bae2a889ad0cb367722911bec14441bc979b95e53abeaba8e619113061e8b8b0e2d5b2c343555bf45) (br 192 (k 6 11 0x88b1d0f2bccf9364395ea713787b0c63952449432ad72df20a95a5b1718a2537915f6b11262b0d5d257418797957541638d562495d0ca0dd62e2b6c2ac2ceae66b2ae8bd0cbab12b0d55bf45) (br 197 (k 6 11 0x51d372670f18244abc2258f795ac63a1f5d16ec328260a4317056c5d575598e50cdb5cb7c282972c2b78793357462d058e28e6b0d6471565918f436f831eaea1c85a15062f45) (br 202 (k 6 10 0x15f375bd5f2aaa1cbca1aab0f26e5bb0cdf25aaac5c9badeaf84c9b46194c88a52d5879be5062f45) (br 207 (k 6 12 0x12912234913592ba8aa7a5f5595e49bd44c158511a2d0c9ba2e18e912a4c1ac863ac345a19ac45e8a9ea2ac50b8d661e9798eb3) (k 7 15 0x16e5911c5bb14b316e8ba6ea291737cb237cc71a86fa2e41517acd0c8e244b0d16aa31d0f45d8a9b1592c863a2e9bd14d645cb729d8a4bd66af0ab0b7a195795a6f45879375162e287456f89bc3cdf45f8ec309ea2b433153637d17618b92255fbd137b795e5ad7f27d438b9111432cd5555955b89438bd661e11ca39ad436fa5fb3175b8857d2254972ada0a426a8b3315828888ba6e6fb05414468ba9))))))))
(br 162 (br 97 (k 5 9 0x12336d051be8b8df45e4255d11ac8df6dcb46da436d26e5acdf5758290cf448a7a90a22bd) (br 92 (k 6 11 0x3b355171024894260ab24a9516d89945e432d286baad6545be50975d0917286df90cf437e42685219ea0abd) (k 7 15 0x1ac9f2de4fab6564a34f4aed6e7e36d054f66ec712156d294b5379f8c750d37cf975b7abe5855b4dc9b21d3f17121564db96b3a36eda36eba5ea7b0f095ae694a47754a8df51a421bebaa238d6d8a12ce0a24282cac82cd52320b37b689f99e9bb6cacc45571bf21968b0c14dbae8c12455148460992df5d67aaf))) (k 7 15 0x20a9ea5b5712f3f51c53aee1652e4f68f0f2dc6a8a1a5f335ad410db60b7c45d82c8e2487b567a4cd2f2076b504df2e93318e87d5c9b93e4b96f6b2ae50aab17312ce93d50aaadf9688921e8b96a22eab36dbe6b1be5ad0d5a2a260cdc25489478ca62d3746c9aceaf2aa90f33d672d096c5d7219f579b9ab3d21e4fca957515679618b811f16a1ae56146dbead61d648d)))))))
(br 129
(br 103
(br 107 (br 148 (k 4 7 0x11715a79081a5a8c8723b3d36d05) (br 106 (k 4 6 0x143594153d4d4aca7b2d) (k 6 15 0x5e47121c29cb7509324497a548a36281e66270ab4c5408ae4cd1d3288139d849894b9aa5a99898b16a7ccd03530712848d548438d74b4153d5e85091a3c9462f16d8b45))) (br 112 (k 6 12 0xaf2ccab0ca28d564d52d4c63612e98d2c87254db4f652ad0ab4a6aa2ae8629d4743cd629cab47b045688b2bca323a95e945e28d3d228ad4753d2d966c50c3569322b5294f52ad5) (br 87 (k 6 11 0x314296ad17e62284992d4953168a8127eafa9e2ba2f5322e5baac4fcdf51d1798a8b292965191782a7a4ad3d4b517b6986286b2d5) (k 7 14 0x1434554d2910e5ba2e54cab4a666444825148f2ac8b97b29418b743d476d94355ca8943451b7291b65faae3a912669e8d24884897a62bf52d4f68a4aeda62d7d53d5b574a9cb51b2673d4ad35ac8952f4558abbaa36ad1464ab166226459aa488af44a9329eb1455b063ac3))))
(br 93
(k 7 14 0x15a4cb34a3afe57abf050a0a9f2b2e637cce8e87132a7a6653cdf2308726dc2a8a821bd7f53c9f27a82abca79af6f408af264e129e57937451c298a4657a9f6f478accc53fb08a527cc95c88329f234b5aa28ccd35c872be53170cd11d94972a523496a52d53262ebf)
(br 98
(br 107 (k 6 10 0x20cd313e469866b10a2de96284a9ac9e498a52236669193353e1e2346d2b53d14efd4466edb1322e56ecd0974f986a3) (k 7 12 0x30cb92bc951313c972cd4f45a916378c32e466987373253e2dca3479294dc4d93761a9f4710c5c9ad2e0f251a6c5f13e9b91ea7b3464b0d4e29cd319a2f4dcc957c5c27d86578fd2aea1a7e98c752a52cf228a70a22c315eab5d54626e55d43a3a2ee123a9a943a3cc4c14459a18666d5cfd9e899ab69fadd371364f9fb471fc8f1c297455b70f))
(br 138 (k 7 15 0x668b943d3c9b1663d93ee15acab99a9baacdb1925e9725689144b0c1b5331bf234f9331476aa6f23379233d8a79bf4743897619334ddb6d728e6d8651cd294ccc35acdb6baa6a72464a4ab29dbe2c253b7e6eaf13f61953a78b0b0d4f23ca150e6ebf1574dca74a5861aec327eee5855750e8e4cd474ddb70f266b794e9f94750ca787853d8d8b5dc55d4f6d9b97eb7) (br 153 (k 7 13 0x13f19c8736d472964a99a43c5ca2a3caf4dc8b956619b6a3a6f0f1466190e2459a6db5c23d6fb996f5fc4dd0d563f5570dc709cc9b2aec39b95ea793713c4f4f2b713d9be1c9bd4c5acc34f4f26d9bc5baa68d6b84ac5d471ac26cc35b96b27b0ecd186a34f61e0aba7ade26250adeab16eee829779bb6c1ee6e87d1dbea7) (br 148 (br 63 (k 6 14 0x246a4a7aa1a366db7c4adbf4713d6fcdd3f2bca39566dc3c6190e469aa559b6bf26e5a95e5f9be51e1ea7) (br 58 (k 6 12 0x30caf15b61a6e37afca28af2e5c217f575d543586631712d4f5524891a7099a2a4ab5eb7c992d45984d6153d257422e6cbab69ba871722ec336c9e2df1736caf26ebfa9a0aa7) (br 53 (k 6 11 0xbfa874735c36dbf372bc3366ebf1b6a3c3c5756528eada873d9894351d3d8e8baa87315468a2e5c31715756e2e6b9bea391756d4787882d84fd55e6ea1a36a7) (br 48 (k 5 11 0x25cdf2bc66c5c2d48d98afc57986d7087a6eb754d9a26e6ba94992a4c19e8c35f9376da0aa7) (k 7 13 0xdf4dc91b5c989ae9bc5c2ac876f9318b9325adbcab8b5cc55550c3ca3e2e87d6c21cdb6f9326196a4c66e579454c62e45d5b4de1f4727e9b95e4c5434dd7e6f8c34dc6692a51d1e1e28a8f5548e9575ad5bba95f3135d372a65b933438b8a1afcd70fd98cddb6a71375f9be6b93756d1751e1e21f753f45e8c45a92a2112a4c9726a9442f48d98a3a5468a711725aa043c8bd24b851257))))) (k 7 15 0x1af3f53ca9a8a2bb532d6a9d16621576b56d5396c5c55aaedf43c54eae6fcdc95a7e8ba1e3355936d0521f3d475354ae8a27a9ad16fa20a6dcc51d1872bb08db0cda2ad2a8ac6aed84524db6b9365790598bf4ac96e66c45439b8d317f56d4f98a5b1750cb0a8737a9a3747)))))))
(br 141
(br 111 (br 93 (k 5 11 0x21c2645f90ead1425690ebda3b84771c256b1c4dcc456ae4a7) (br 83 (k 6 12 0x6d135415564997753d059d97765e5e256b350e8e2ad054bc9351eb64be2a28e9aa44c14c652cd12951c932c99ea192933e629b) (br 103 (k 6 12 0x9bab4c92a4ab12e2ac974d90f3126e33a8e4bb062b50e21c97ba8a3ab64216a328f28a956ad4aa0ac3026aca44a452925297568a1ab582e1) (k 7 13 0x53c4db1c9d9870f4bc69d1c4bd05bb97743893638cd286aaa2505a38cd4c42cd7a56982e12b8cd1832d308ad3045698e38512cd4c4b935882ddc872ba96a6a82d1cea51cc75dcff291825f97a4b55d25e5faf43fab5722ac99224936693625d3b51d374fd8715)))) (br 93 (k 0 0 0x0) (k 7 15 0x2ca94ad54129c51ccc9da669b296ae92e5395d9b943a3a525d666c32ba61a66e118a5389f8ff29594c505ba3a9c6292d94cbc2e67e62e5f15638c531c7e8c3539123accd159b87ea5a97ca461c557e28e6396f2915a468ad6189914c614cd9a5cb161e5bd5d2a4a13245e53326912ad15b650ad3f56f2918262899a9e6f12e9956b859edb16e29e9dd1c9b5398ad3)))
(br 145
(k 6 9 0x99aec24e664ce9624cbb9fdac27b3f5daca4fe52a3d0c62c44284b5a28d75598e2ac812d5a627b45384baa6731948c721c5495a94972d72526babd76df)
(br 135
(br 103
(br 106
(k 6 14 0x54a968a92f591faa5e0495db49e9325a97a44d1451851d0517a5af6b992f28ed656545a188bcbd21958979475951666d726627aa961cc46196645546ad8a395a66af0992ad1a96844a8c7f25d5ae1)
(br 148
(br 149 (k 3 7 0x55535989c2ad5f4bd) (k 7 15 0x4d696c34dc5fd1751d869312f2f5ae9bacc474e1a59beb0b3ec893fbae4c2c34b5d4952fd8659dec22efd55e969e93b97dcc2b4bd28afda597e97dac51a6e2d6e659b6c36d464eee659d6c2eb315151da59754a856b5d4756d376da5f33))
(br 85
(k 7 14 0x45f169bb0cc9a4cb313729d8630ca76be0c4dd212fd86499677b12661dac4dd6c45c9b9895b2fc9b8e8bf276ad3f52d4f5156189729cb770845d5a62c84a36bd0c5192659ab6db25e2fafe3b857cc4c33851d9b96e538c5146ad6bccc484bf9691a26cdf52d1525d5b2b)
(br 155 (br 50 (k 5 8 0x50e769b2d66da969593d4454147666d72b29eb0ce1) (br 43 (k 5 8 0x23a6bd0c609af8314bb2965a1a568aa7ac31b6518e13ca7b33) (br 36 (k 6 10 0x26cd738454abc56a5ac32966f9fa9791535d6fb5ab64c51d30cd7386865cca32cdb636ca34f66673) (br 29 (k 5 9 0x2e6519667324297d0cdb073b9b06a19674b0a315edb39a7b332672b) (k 7 14 0x14b4ac64d473b60c9d9af431360ff6f6b95f332ba96a7ac32966f9fa978c535d155bed6ad84198b312b69d93662c7456b0cd7386862777352c6be0db625459a8cdb4f666730b74d9ae578ad4b53d6189a8de4dd0ca1dad5b22e61d2cdb0c928ade1bccce61f0d7a193d9998629697a7b732ccc323a22aad475113f716ec87236d0cb9966db1b69eccce62d))))) (br 57 (k 5 9 0x2b535262fd574619af6d17a4d533c58da35d5b29a7b4528aad9b77d14550d366b9c36f) (br 183 (k 5 9 0x98a869b0e290890b04b72f4c5a2b5c56b846b9c257) (k 7 15 0x384385be26caf54ab5355b499d7498bf47ea5a9e89b30ce13293d3f428e669aa4270997163166baff3336c968cb434af4e16e57d2c52d2b4d4caa927b5d136df0f93314c6350cc31366b986709945a36d4b4cd2b1364cd516b93d619c2651d93d2fc9ed2c4f5539327b5d13670b7c9235ce12bcafad6a5a56c32ba649bf332bd144cd4756cdb4ae8b7d)))))))
(br 109
(br 138
(k 6 14 0x14112bb1b1651eeeb68d526655a82d71fcaf27e7662eb36b066abb294d547b19c2c5b0248535acadb612c6b9abac396652e824ee672f26e99a56df)
(br 98 (k 7 14 0x99d3c54adf8b4dc2936199af77f2be9fb16a7a6b7511d99aa3114bca3aea4ce2297dcc2f2d75dd26b7a8e35c9f2dd4728b3799dac4a526b7acaa3a7a334c71fc22e6e9f0b3b7adc6ba8ea999d8c4a4b92ac5c9569099dae9ba8e172d751cfe5852f3f58e30cb31661b20d2f3b0ce9b91d5952f3f58e1494466659ae76f4fc5119d6f5b19ab293725d5a4ccb530dfb2b) (br 158 (k 4 5 0x35c9f37cc7262a0ab618e44bf69729) (br 148 (br 91 (k 0 0 0x0) (br 63 (k 3 3 0x4cd2b256d7) (br 58 (k 4 7 0x1bd8f4bd26d73423486b4716a9a99a7e9ab37) (br 53 (k 4 6 0x11d334fd28e4758f3318ea3a4ca3a6f5b) (k 7 15 0x13351c98aaa47b1c9735c22ccd1cca32ac9720daea398e9318ba39312ce6e2b59d5558e15a66a3b613f52f6b90c638834baaa479ae0dec7a5ed74993460c7b25d474ae62aa9ae47841b5c9711f474995cb28c735e3a476fa196ba4dd4766a5a61))))) (k 5 12 0xa9264a15c837a9e7319d7955966d737c9f1826691e5cb1c5cd87b08dfb5a5f47)))))
(br 111
(br 83 (k 6 12 0x61ca2a6e648b318ea2a4c7ba38c74de2a24cab27c4f93e533b31e4f8962b9aeafa8e978d756c6bd7d6b4bd563dccc99a5f2b) (br 138 (k 6 12 0x1592b3471c26b9272f2de399353266e9498e50d57a3860b1d2949cec6bb4c564c92ac939dd6ca3a6e63ccc9da5f2b) (k 7 15 0x4789b55c5c558b09831730d1e2868a138ee59b5d47142609665aa8e97b1c7e8c3b5b1e30d632ce8e30c6f63ca7d1e76276a3ad6b1d3c4f4bf1af8334f6f9d9868bdfd2651c59ceeb651c93698a32b693174795d458512cd4be669588163d472fe9325f332775b4acff29)))
(br 105 (br 149 (k 4 6 0xcd3f4c516f150ab24d736696f33) (br 161 (k 5 9 0xab45cb725e5bd1c29d8b8b96ea38e135c8997ccca3959978a750677151216b88f6693ec5) (br 173 (k 5 9 0x5bdac53cbc5398e29c93315154fa5e29d564ccf73b) (k 7 15 0x13751d4f2ae0bf94d5cfda78c51565395e63b6733bf8a3a9cc59ba2b3b1568b96e8ae2ca3a5ea7863b14bf4a4b6b0ea7456777b22e3da5e31caf27a94a8ea725ec54567624c7b5bdcc4dca7948fd628d729e2a28e9da92aab3575564b9aff2f99dac24c9f2557528ed6a383ddce5e18a8adfd471874bd4ea3dcc29cc54553e3dcde7763)))) (br 138 (k 6 9 0x22c6f16b53aad33117835dc51a7a90b0c52ed64aeeeb70d652e8250d4e50ca7ae963297774ee672f) (br 148 (k 7 14 0xc34ec4ed265ba2ecd0b1adf555751d99cbca0986a7cf446917668b198aa8d051797cac6185e91a9e9e52f182cd25e8ba8d262acc314666a4cae08966a4cc21c24ca2e931ecc78de8baac5989e9fa2ec32ba8ecbcb73589da4cb0c5cc34bcea13353e768ba5e934d451a6ac32dd8b4b) (br 98 (k 5 8 0x6b28d21099518d690d94474c3a1a2e978a2a4d359dcf43ca6a2acc35199a9e849d8d3b4765f33) (k 7 15 0x3f451d5d2f22e9aa5e6196ec3d0c30d799da5f632f22ac51a8456956518f250a4e7a24d915d44d52d3db2aa24bd3b2acc319a9330963107792cc9f98e59eec5591baf1465ba9697e8c568de329237353c5593d4bd6ea7358ab61c38966933a9174ecab30d871469799a3c92f336c6388794bccd59a4d1219a51a4cff33))))))))
(br 111 (br 103 (k 6 12 0x133485451569ba862b4c91749598a6c55ae62f9454de9695a763053639c744a8fd4a56a4c9822a5295e937105acafaab4a55ac31734de66554a1a5a56af12956942e1) (k 7 13 0x14551c66a5f33102a3d6c4f63aa2d2ca29fb2b1c28e94b5a56118266d1456bf6864c6b656d8b0ae3991e639bc478b563a5256a0c474e119473b08bd2d58f7319a2b4cd6b86b4c4d7164956a63aab1295e96ad399a4c34cab92969906a5cccd7daf16bf821dc257d2eb662d330e65cb4d5b9d8c12b499266c92f65617a56b851d07326d924c93eb94ec469265eb5e86bb)) (br 153 (br 103 (k 5 9 0x28a9da3b4b16b5f51151dd49b8e63397650d3751d642aefe674a2dad7f9ba873d4bcaca6321) (k 7 13 0xa952ccd4bc3c90e668c32ad464458e27d3f6994b3355e1a651a1e5e3f4cd4f642c51a65589f1bcd330c66a5e6998eab2784f1bd1d4ec6695262b4f764692b4dc43b4c9791eab30ea613c279bc8f4bc4c95250b4c6713e8b5ba9c0f2438e2909bc5fb78a31c5214f8b99e48d13e90b4c334beab20e7e474876ec714865e93033521d79bc37e4ede334a3486be34d5f9f93d5fd43979214ad5ebb)) (k 7 14 0xa2a427ecf457d1cc525f291265d8ab6793f19f2d08367cded62edaa1fb2912667cb521c48b2a8ea8cdcbb4a541b0aea25b2997d2c9f9215bd656292f9e95360c5cb4ca35d827a8c672bd3f2ed9f3b2f669866ca5374be962eca733d479085ba9c9327abb33c7ea8b299fd0ca5a0a1768f53caf15ecfa2a5b2b))))))))
(br 149
(br 129
(br 103
(br 98 (k 4 8 0x12f212b5284d712a1c3292ad464ce7a97c3cc9) (k 7 15 0x152ac89a2ea9a96b0d4525ad72528ab84a291543d2d7088ab5481515ae5f4bd8488f2ae3aa10af4256a609922dd0f475092bcd750d24a08af2ad45879453865235e2a264d9286128ecf44f4b3cbcdf848a723709a7882a5b1b1870f7090f4a55e22a88a12d532a70b0284ca5aead0579866bd843ea5a9e97b4503fa6a812ad5a9e96a5eca61e88a3a37e3731))
(br 111
(br 83 (k 5 8 0x14f27a94a9e57cbc64a8294a1c5ccd343d1c335564794921f3da2a530b) (br 133 (k 7 15 0x28a55cf455c546bca4a2972b08b0a1d5648e5289172558a1408d79486c35c895c84719d5635d4542652251ae2f19225d56212b94a443aad123908f2ad2a3c99a9790c5c8adb78c9b093d949344bccd4f6ae5168ec39ae570cd5c9424a842a12b958529449843352d5c9454a67a75) (k 6 15 0x2a2c094798c8c91a5f0946d1d147438b94dd299198625e438ceb592e7f55894c8c25ea6e7d1b9baae4bad6ab26a70b0cae4bc87151699c3231934730cc31513d5862a989d533)))
(br 107 (br 97 (k 6 11 0x5d53d5654b27a56a624f58a7912d43c87a7e4f9e9152bf0f505234b52aa587f29d4643a5c2e4fe539126ca6305) (k 7 15 0x99c544153d475475dd4eaf93d2b4a109bc3d095151d5091a52c15b2415575d89ec3d8ab729e2554931457cf5a6314ad468a0d64872bea0cf5424dd092135715ea715a5c94a5e9ab4f8293329e5a2b295142a495a5cc141e55a5c98acd2b258559a0a673d87c2c4fed6889373569e53c889b3374fe124e68323)) (br 135 (br 83 (k 6 12 0x15cb58c518a27d39294df7ec366c5f5454dd878f186529c2acb66a7ac6579bcb189523c9961936b72b2a795e4a5c263c57668acb0d6f0b149296627099a61cbe4a55f2f) (k 7 15 0x11e5792e9bb0d2f15938475619322ac6f30e9f154ccab89eb0c9b5642bf055cd3ca54b850a7a53d1297cdc6765d8725d5e33447b0d6e13d9babc9ea5ceb0b0af3b8af4be6e1bd5f4beae28a70a54cd4f52f5b888b0c9b2bc30f073112b4f4bb143f52a62a7a2dc9723d619892f0995098ab72b5c2d9)) (br 95 (k 6 9 0x84cdcb7ab69bb644dd5761c544451dbbaaeb5a9c919b253d3c4251b948c194f0953e2a4251d6ccbc378a53550ebb) (br 83 (k 6 11 0x1834a4990a19ba521bda6e13244fd7fbbac64d98611bc386e4dcfe2b4c503c7fbb9cc284adbb97ca09a664a6f632625e9925095a5aa1e5eb7) (k 7 14 0x4cc4252aa5a7a66b146688719aaf15a64972c33fc2c6190930e0ad909ed8d4984aee5a94d4753d216ad6c8849167f8a89b99291c24b5628e1294cd17d7642559335152ecb543856a2a9ea5298844aace13258a5dc2488a3a55a4684a6428444d561662a8e8ad3c94ad41559b9667f1d61694d055f2f)))))))
(br 141
(br 111 (k 6 11 0x11751c9992230d372ad2f36cff15064ae62a7508ed7d5399a8ea718670a12424975694245d3f98b3c1bc631a6878b99ebb) (k 7 15 0x628dc4b262a4896912125397d9f13153a6ebba6c265434cd6e9baaee12debb97faf84858aa4e5d294b890b166e2b35f4dd4ec328e8a94e51d375fa5e0ae15c7f2d56e2dec32decd4bb1455e525fa4c6187f15cc35b8c35fb649b87f5bcce1e43d5720a8ac7487a2ae10709f58ab0a92988ba8ec259edb1434da12708c561c5c18a7312c571bc558de9b24d4e29e5e4bca73656e5fb4cbb))
(br 133
(br 98
(br 103
(k 6 8 0x51cdc57a6e971114a52157a12b532435cc3384ca60521304e1949214d490c44c92dd562bcc3385030f)
(br 107
(br 105 (k 6 11 0x1f4cd1414867aa69117e99aab1565094e5da1c47a1e509763795e8d0fa25f212851155a4c47a1ebd) (br 93 (k 2 2 0x4bd23) (k 6 15 0x48c13555903615bcb94dd0a36d2f5484c87349a46ab2359a6085ca4cc319a2acc12e48d2852a6ddb461a47bb06c299866d93d2f0f156a78db5d4d93053d3361f33090ccd23558e14696eaf)))
(br 139 (k 5 8 0x3f5476f4543855e5bccc25f5564d5c22ab94b99a3255ed319a53e529ea2b0f) (br 135 (br 91 (k 5 11 0x56c24bba9e9726c4aa7ac30289cc4f23439a5d32504713cb34d92d4b9a6691986af) (br 87 (k 4 6 0x334a326e4baac8d384c9) (br 71 (k 4 5 0x17753c9b29e6068ac3182e1) (br 59 (k 4 8 0x8113b5dd4f5c8e6102ab12cdb6693697) (k 7 15 0x1027310261a4c1cc6d2babe51a6c5b25e0e290a2240b0c40b34b3a9e9bae451a6cae17ab91473741855ae4b6264bd1569b8991c54da2a7666936255736d39a5c53d868499a384c32055f5399c708a7ae49b0db4f6da58c4328cab27b0d2e6f))))) (k 5 8 0x55c43a9a9e99aaf0848974de82ab38491add5f2f)))))
(br 92
(br 91
(br 63 (k 7 15 0x29f332bc4bb4c504a1828a0c14abaca7a1864f908b350d9a1f48f2cd430b8619647d2848f2cd43040c1559487034fc19b70f1325597a5e5494f6525666f3f51c515434fd492be122be82ac894a2ad3524afa7cbc292288da992cda69995ed7) (k 5 9 0xa2549226494241c3c23d324292a5092245d52d325e9f827d3e1e97))
(br 111
(br 93 (k 4 10 0x4c92a5791e54b4cb5284294a969942e122ec9) (br 58 (k 6 12 0x552049eb0c96a2aa1d1c276a323eceac8af4aa5e66c5c50a5a9196a872863e8b5479dc284e157986d7) (br 48 (k 4 7 0xab0cb2310e4a99b2d324b512e438ee285ae7f) (br 43 (k 5 10 0x4ad3d5f0a12fa9e53d1f571dc8712e479a74735c1a90e4b8ab3e857a8cdb21d1e2adae89) (br 38 (k 4 6 0xd31952d324b50a123d2e3b9ae7f) (br 33 (k 5 9 0x47a86254b250a5c4be5c30cff470ba668c33fb5c385464a99b17) (k 7 15 0x59b392f2fa865091e9727b8722a9ed1c4d91e77186d70c9b090a8491725d1ea1846136871a8ab48d2d6ba24252592852e3b9ae4249b448944788f51cb22adae508bc50943324bd2852e3b9ae0c9b090a849f4350ca96b5d1239)))))))
(br 107 (br 93 (k 5 12 0x11e6f0cc5b049b346d4c9665494ad32828b95f2d1a72324296a9ea0a12971c2a1) (k 7 13 0x4789323cab5499a7316c30e1e91861144712060a96861c3ec6015a65498299b0f49a5c499665ed861b69330c8f126348ea508f65eace1e0cd25d270fb19fc4d5294852d4c887a66d60ff0f4852da08ab2cc9721c7f132a49fa93126918babd848770ae9321e2ed306da4ccd8789321c8f6990f55ccc25521335562245b23e0a4154219aab30242ade66a65a64b8990cd4cb4cfeaf)) (br 135 (br 87 (k 5 9 0x73478b2599dc1b8d32bcdc5e4a13ac5c97055a3cee59a6e7f) (k 7 15 0x1321cca3478b5265095997753c7d0309f507672cea7d0cc9acc5e946a149a5c265a120d265092f1469353d1e37c5c5992f36d1f37126598732acb24d84334c9328c7326d1e770ae3b86e698e6750a34be6e1cc9b3b9232d655e3d5704d9438fb3b6e47a9e57093264a12cece179bcb1b6e9dcbc2fad647a9e30c9b25ea6a8650d8cd592b4fb3e9cb09823051e3056650ddc61966c9cdd2e7f)) (k 6 10 0x14d25c8aa9a66a7ab30d358e9e9fa825ad54479264bd4323d7627a9699aa6de5af11e50aec47a255f17)))))
(br 86
(br 176
(k 7 14 0x9ca049faac578a32ae669fcdc4cc6328cc32b876454924253d4bc9528ce1335562dcd929c6c9424196eab398a8cd5414850919b3d40870e8466b0259a9e84adc3eaaa59a0e522a490dbd15335ab0f2ae518af28ec625cb72bc4ba24709868ab3caba2aa7878cf45d7705)
(br 182
(k 6 14 0x6684bb64b7b7c3ccf21e679fd3f0973f99e53b7c1fd6725d176f99ea30a1dbca1879462d5bf9925a91a0a30d09334e187b546f915a7a8e8bd4c246974e4cdab9465bca7c54cd87a7f37)
(br 158 (k 6 10 0x334e142470ddc8baaea3d4c70ab29db542ce485af634ed7787a4682ca44cd572ab3fac8e1bba7737) (br 188 (k 6 12 0x9b9aaa9d65295d470b6c70c148299a5d51155d17b7890c3d4f51d3f33d176a8df51d17a9941486523f56b55e6f55) (br 194 (k 6 12 0x97aac5093355daf371c329354a7aee3276f55d339b8685133944541484b1d46fa45d37a99394453343d216a85138484c865355) (br 200 (k 7 14 0x415532b2509c255d336bcdc6bb54a7a82b19c3291867099a30ca8c3d3f29f574ce6e224a8cdd02222389227090290a258d26f51be890d9487a25511c2d96a963594d9a98d729453e82cd38470c25955de5355) (br 206 (k 6 13 0x1114848120ae136433509a8902426227090954d2990a24426a2909c2226222919a6ab32486fa94f0421f4f4ed63a89c290a0a71117a9afa4466e6aa844a4d56d90944565acaea979814a60b49) (br 218 (k 6 11 0x445534a4d527e99cdc4b6a248b4242622709534a6428911744afacc9aa94f0443d0594adea994f4ed779b9c497a0a4bd3f94aa6415594bd3f9b9ab49) (br 224 (k 6 12 0x4bce1414a3334caaeac6b56aa40dbc48509545aa38e644492d1947240b42c6949566a37d20a293412a25138484c86ab29) (k 7 15 0x17d2432954cd519eb39b253cdc604a533509a898133502d092f35c9babe227094f54d2990a242a270a42a6c3e5282a5aa994f4ed779b9c451d17a9afa4e489454d99b9216aa842cac6aa37d54d565d52f4165215e5bebc84a7755133e9b5e6e445ab4917794929beaa6364a79b9aa3549ba0b4f2a73b5dce222b534ed7d3554225e82ca57d54caa9af3735693cd))))))))))
(br 80
(br 158
(br 112 (k 5 11 0x16357cafa2b332ec4255ea0cbc1d557224bb5797a47c5d3f2c69fa2a5db3cb0956df) (k 7 15 0x17633d174ce726fabc872449b6c457b0521141b0a6ea99aa4dd6154cd5ac91743c33e6e69a1f33bb897d8553356c63136b5e5174ccdf25e6fd54c6b4c39b0521a2b5c43ef28ba821929aaadbf3b0a09d4895796e599760cf9cb4a5d9bf6174436d05b0a6fc12a64566f9126e99d0521648a2a0a26ce4fd06fc3cd3b2b8abed842de6f912c74154905264416c3890d49bce57b09))
(br 164
(k 6 9 0x2da96a9a4d4a346d6435ce19b8af29cb7478ca6ab6c424e167a8e5d8a3a46ababcbb6b9372ac6526ab2a2aa6d84c0d161f0520a46afa5ea9b2f)
(br 182
(br 176 (k 6 15 0x2229cb6d592aeaca9b054842ee8a87965504bb1b612ac92f9ca9a426429ab6490a9aaca7288a6a890bd84ab28893b4fe438d2c6ab8bd84ab288a6ba10af685ae70a1315) (k 5 12 0x364fd2f5aeaca1270dbc519a691cdc50532c49fa9cd14c9a2f53222d5))
(br 188
(k 6 10 0x20b454d44168a888a34166a90bf4bd28282d346aa6aaba22625110f46dbe8d7425114d5217e911a68acd153b9697b55)
(br 194
(br 150 (k 1 1 0x121) (k 5 15 0x485415143428ad3e72ac9c284a22a0a42a2df4b0a8a70d349cacea2a42fd1465060abd))
(br 200 (k 6 13 0xaa3f4bd5f4fa34887415364897d3f4bd52d3c7e9534b4d56bd8c456faa68d996d64e1115be97b09) (br 206 (k 5 10 0x6868a9dce56922ae142484c4484c84a2a221f6fa41482ce535445217e9054857a515593869b61) (br 212 (k 6 14 0x4168a88a82c6a6a90bf482df4414fabd534416fa7e8e1a6a548a9b2651aa888b29374462a7dbe8a325470b6ca0c15217e8915653b3869a445219690528d7b55) (br 224 (k 6 11 0xfd22abd5f54d19425ba1448bd2694f5dd3b25b4538509c694f58d3b28d0548559b2882aae2a20a3c946fd4b5b355) (br 230 (k 5 11 0x18d4556526a8a9fb7d2f54d07d1a581244a5a785ec55414b5c254e76a2a1355) (br 170 (k 6 12 0x9ab5511111d0b1a2b3394d521b287d4462a36df4385b6b38b1d05394d60a90bf434922aca762fb15505c34d272c0a2290cb4829459093670946bd) (k 6 15 0x11522a70d357d424fd0a2b4b05445394858d4d5fa8a94141535be9055e9f47ea6a8a9055ea9a4d1b265))))))))))))
(br 158
(br 68
(br 144 (k 3 5 0x43c91a5acd33cc9) (k 6 15 0x5e99b2d195553246995687a0a64d84a899a4c9aa5e992510cf5991e710d3b08bcabca735cbb5292a2ed326a99a64a046b99aa8a1238e44b1a7666a8a948a584a4445cdf69a5a91854b3e0ae1))
(br 56
(k 6 13 0x11d9a709aa54993550cd354c13248f9d19233cdf23de4679bf4316e67acc4395e619c28f212a09091fc30ccd538feaf23e1e1bc8723c4273acb8be47aaaaf24e2e334d31fc935b9093859e4a5be7d)
(br 50
(k 6 13 0x42522a93846b9becd0c333487264e1539465d966c132549141549c23f541489aa668a29ae66c3cab48d82424b730d927d)
(br 38
(k 6 12 0x64af4850c2709024190a3851ea90e153926a526e94a8abca44415c264a82908a9244c14b541414c9bc905504c920884cdd632ad291c2d5c88a50a270aa4c121261b26c295)
(br 32
(br 62 (br 103 (k 3 5 0xab4b541414c9) (k 6 15 0xd354c9750cb330c1e88152a820737c1452d3258240922708cda09d49b9029489435481538e48795e6b9be431c248551204e15395c1e4c94154e61091549c2609927f)) (k 5 8 0xbb304679bf4328a70a128f0971fe1e5b99eb30bb528b736cab25d9a4ccbb6a982d7))
(br 26 (k 6 12 0x384c9305212b254ec635c8f2ceda84e4434dc2a0a4228f53212b6cdcd54a7227d03eabcbb23cb78ba7e4ed45424cd878a92ed9e1934554d296fde435d82426a270a8349) (br 20 (br 62 (br 96 (k 3 5 0x64d14e14ec979af63) (k 6 15 0x2723ad85524a9aa29d4a668cdc8a04bd2c2348a9214bd648953350261133b092d4cd327ed04515332119ee1)) (k 5 7 0x1c2385aa6498247132529c23855260b5ca29c2aca128f)) (br 14 (k 5 11 0x24541484c1334e10a9334d52fa6aa0a9530a82326421927d609c3612b29d9c2848d5305af49) (br 164 (k 4 6 0x13b424e128270de497a8eb31c26a982d7) (br 188 (k 6 10 0x244e112270b34829c2a0922a912ec132440b22909c248d8242491204c12559248682243454de5a1328ad85913860a7d) (k 7 13 0x1094dd9d23c1a52dc6936acaee84b5c84acc355293a8ae1c33728f534a4fe35553499f42059a20a3c9845da054a70861504e15490f50447c1582648309823350228c3c409c2548c23c8a2d310f3f6c699d042f4c2a0982288a925502c9102a09c3053e8c90da2e99b652ca41acc2cda687a0a64e74648a22a4fe1c886205212b8c24159e4e4cd499f42361)))))))))))
(br 74 (br 176 (k 6 13 0x1210814854a619c2369ab7d141979ae6f929485454561e55b344a54166d34549b2fd324a6882a836d28ababf57d529aa6099349) (br 182 (k 6 14 0x20a96dbc84af26bcdc67a6f5351488b5430d09384fd2d4c9336decc905625753f539484e1a294d3f5119b993a9951515094148797711385ab55) (br 188 (k 5 9 0x28a70a12db22270a13595d5051216aaeabe9454ee5a364b57e8a1b5575669414469b55) (br 194 (k 6 12 0x564fd62551445411214a5c2d0a825f5a145623a932a5299a455c2bb9aeaca139114a4ca5aa69fa669214a5116a9b2649c4889faa699a96a24416fa305faa6a5b49) (k 7 14 0xa699a7eb84c924264a049ca9a7e9934144446a5a48529245116a921544bb669095a9b26496425d6f2edaa545524b54a544614559a649c49492d3f6a2d08fd53509888fd70a24416fa5d5057e8c13569a35d515050596d24456b2b18609ab4d3f69e708df12252d3c4894a294d9cab5ca0b2acd20a8ab8470ddc5357d88a8270a2b59aa8e13f61391))))) (k 5 12 0x14d146a8cb4708e2888ba7ea5aa53549115e9d92d61b2488922b520abd)))))))
(br 135
(br 103
(br 106
(k 7 15 0x30ce10a5a44a32d49e1e9795492e8aab4384a925d5a89084aa4974555b61135455216ba8a4b515708e1b0a844a5b74b899a8c4ad6494c152f54897146bd2ab2d2ab6db796d2834d2f6973107da093299a2ea2a765793528699932a583cd3792a9455873d)
(br 148
(k 7 15 0x954c45856b36d754bd8aa4df4a4a9655caf30c9a966cecc5772965fa43094eeaa276b1a63572ce9094eca4258129699a83315260a8aab4386ee152d73154913648a4cbfb198611aa0ab4a890295364a091ac52d662a2d346b94137e7612228e4541484d9282c58487d26a4da24a0a44d9254c598a8b3d2666b85fdad8630d0932892bd)
(br 85
(br 162
(k 5 12 0x15b546c21aaea4cdb498a433d2352d2621b48d62d34c1)
(br 190
(k 5 9 0xc51215695262b8470abc2428510ac0a969125d5a54b5c628c54155a2b4a93167b09)
(br 155
(k 5 9 0x5498ac316699b5c146ad5366a8aa4296b849aa0a4be7b09)
(br 204
(k 6 10 0x4d521565412b2242ad70a135515a5d6ab3127698a352d2666f98684a633d0c34c69a35cdf25d155693135caf4267b61)
(br 211 (k 6 14 0x12d5d51158682b594e8b8a399b5c24dae9b2664d505456c26fb84a6ab21392d408ad4b54d88b0c368b08924c98b3d3e9354155b09) (br 218 (k 5 10 0xc552531234445156b8d729cdf45d86848b7cd509484df70ab46ba1298cf4a1a232d) (br 176 (br 70 (k 2 3 0x82b5ce1) (br 86 (k 5 15 0xa31369d8aa3e98670a1285267b721270e4d8116e4dd2cdf25d15) (k 4 7 0x31531134324c13ea7e26cf4709af4d))) (br 158 (k 4 7 0x131143a0a668bb5d092b2c3) (br 150 (k 4 6 0x143282a1a6731554cdabf49) (k 7 15 0xac9c284aef5518264c60d8ca345cdf25d15568c31e8ad55456cc49b6d0829955a1ea6221290a0a8aab49226e74416624bd314cd4baa86292a3a8b692102ad18a4926e341af35425054552156551b68a1db58da4909aa9b46b9c28d))))))))))
(br 155
(br 64 (k 5 10 0xb525aa10d75195e9d88537d616190699ab4b6aa29aaaebfa9a97cf461a66c5) (k 7 14 0x514e10d756a0a4ba8c56946709368309926c8356a924858a9eb0ca8ccc5cd4612c9126d3b848a32cd336b8a92b3514d4518f2c56193330c83709946b9c235d9b4da7629d8622c9b28c832966fa9aabad6c34ccae1f2124d8ad414975189b4184d932ad5253d31586546660f2a316699b5c5698ac31619e97b0918641b84ca2d12e22fc31178361ae65ed51998ec6b9662ce924d50951521628d72be7a49))
(br 64 (br 183 (k 5 8 0x4f44d505568c0b5a269f48db6831a42d74ec99c24acb0e7b61) (br 190 (k 3 5 0x3855b61212a2cf4c5) (br 204 (k 5 10 0x143313153d098b0cd738505a68dfc689ad958d546da64da552e7b61) (br 211 (k 5 8 0xa0ad699b5c90a7ac31ae97c24e111a41521a6a5a4be7b45) (br 218 (k 4 6 0x8d1746d26aad0854c6c297cf52d) (k 6 15 0x96cc4468fa9ab153d0549bea5cc541425114d5056f55a2ef314ec5492ed7106c320ae1a686fa976536551b68555529fe959325ca2d2e7b61)))))) (k 3 4 0xb0a8490b14aca5f3d))))))
(br 111
(br 83 (k 5 10 0x2cca196694a66ab66c15e7a99e0c2ccd34cd578f09892e56afb3d4a5575f15694a2b2f) (k 7 15 0x9ba9ac2a52b0ae49dcf43847126d725095a5be92b085246a5174234dbe522e4236aab0ca70622eab0ceafb6eb6276a2a6290ca67a8905f4ed4fabace3b8ce9b9ae29e9d9c35711d871dc6718637a5f3759cd78a9fc6ba2f33))
(br 109
(br 138 (k 5 6 0xb73853b1724ee526a87095cabdbe6ec31aeac9c333) (br 108 (k 6 11 0xa13143156eb38ce2beae4ba3c315095b8a526d2e5f95eab2662bd33988b7618af9da12d51313853b568e1a69314ee7b291734cdc227a575bd33619832de972fe7737) (br 98 (k 7 15 0x7718737187571232b8b6338ee479861fa9e95aa949833aac8d669824247d30c8d26546d70a1235ae7f08d21467998ae1788d284fe5aadc4089ed144196f294df2e0dac31570935f0608130c99b2a7b6d6ec6193cb7b78206da0db5c40b0d2697) (k 7 15 0x66d8cb355932708cd6ee9a6cc7fc1b5d8f06f1e4a9335ae5797e4b8cd1fa548569be6a971532f23cbf498bf1862b52697267370f25799ad72b8cd2e53d308a696b3119a3eae484cf4ea2fc97172d73fca4b7))))
(br 107
(br 98
(br 97 (k 5 8 0x22aa59e45496e5c83e9cca9558ab4ba54919565b44f4ba8c429165c94628d2e48d5721) (br 94 (k 3 4 0x9e9e52f24721) (br 91 (k 5 8 0x8524c6725e909cc7f0f237a2caf1324c4f23291acd) (br 112 (k 3 4 0x12352c91cbd21) (br 73 (k 5 9 0x539747d334ad1466c952428994b9314459a08a46a9b312048aa84f24be42ab) (k 7 15 0x13d0699bca3c7afa8893329e6a1b47d08f9994ecd1e44c8fa17a8ed60cd99acf6b28eee32eadd044ba9c9aa230997aac10d8358caf25ca355cec888d34cca319b11558ab40c5c4b98328b5b55c8c455114d556918de8d))))))
(br 108 (k 7 15 0x2541e56e54a840f2a11f56e295868f04ca54919ea62268b2255523294b2af3d4bd054849eb1a1b69a4153d4d5fa46d85422544493246ade7924497569613f48d134652a43f48db0a84b792e54cc43c92eadccaac82a22416d69d9095ae5e34e2e2553d61cdc0f3554553556955a69faa493b425179e93d1c66329) (br 138 (k 7 12 0x175524af56c618da30e929306fb596e8bccc284ad4f62e22e9e998e16195c48cb7a78938b9865253d999844b4bd335855857230d23a49174ce7a750ad2862e61a7a142ab355299d8b6ab53d6565ea716e318de3a9c25e91a3d9264dd299da467f) (br 153 (k 6 11 0x9528cc3334c18cd28ed6258de4f4d33355657c792aca361a9c45d4e619d430c6f539fc3c99a335bb52d6e12a5199b7919a715362e1e58693) (k 7 13 0x25e8b9876f0ab8493245a2e3dd6c3992e668bd2b49acf53225ccda4a4c51a466187934c3c932a9335265725e8b9865d49ea5f49264cd49984328f246a0a265267518630d26335759196e7f097d8c9328cc3568fd534bd26acd2be624be924a46692eab1564b952c30d3559412a5863570f3b0fdb79433368a96c5c63d49a0a2f2f9e9490d32a4974acf52112e46a8ea2a7)))))
(br 91 (k 5 7 0x2e4952eea7a2f33126c4c5457ec64569ea71212bd42424a52be7ad9) (br 95 (k 3 4 0x13b53a4d17) (br 71 (k 5 9 0x5dceeaba6e53a5eab2eea7aae5384697a4c62aaf23) (k 7 15 0xc58be5dab0c5454d955d6c28ccd55abe454df330a17093d486be66909385153345f0af9e98a8a9be5e2428284487d42a949126e7a94a2a4bd8a66aae7627a98942ab2a4c507d8494a66cbd26253311566687d4c55e23cf410aab2be7a99a2aa13162ea7))))))))
(br 111 (k 7 14 0x1a664ae43867aa14a49bd845597ab08915c8ab5095a2d53d28b552b45568a99cc652891924a84c92a5494ad314abf2d44b5092ca8647b2572312a39ccb923c811ed422e52956818929cea947b0956996a870b918b24bd98aec3252a5a8e1509092ad295692d4a470d0662cf) (br 105 (k 6 11 0x2725da96bdb0e1566ca5531156c50da489fab9b79bc284b94c86f28d4a3648a94666ccd565babc55862a555952c79414de3154b27d3ca8a728a8bb314d927a6cc2551456de4a4d9316972f) (k 7 13 0xa71939b956a30455433751e0d532462e4c5126a119e7e89362aac57c8d474b14b508d929e0a8b02a705b79bcafc3abe0a354d422a6a19e8e14495a5cc169654ca39688f53caf91aec1766f1162790e51a3c9bb3c8a98a3999e5196eaf509372eeb7a6ecf57caf9cc7e9363994666abd5733)))))))
(br 155
(br 133
(br 151 (k 7 14 0x1bc4325ef70f02850584a8b73638c74b96fc188493d4c94eb593d8bdcd83879cc2daf63990f5988bc3cb357a0c4f55edba2a4f65aa4a22524aed857313baea833d8795b22f7b28b4fcf85098b615554905363a8a87e1429a828bdcede43eaed30c72d96b5575669c8c96961315492e5a95cc316bab5a2e890c659ab61f43) (br 145 (k 7 14 0x9ec0c57aaa556bf3334c266af57d1229866c255927294d7d33266af5689f4cc99abee613e3196709454d3b06c3b1eadc0cd34ce9f57061a9f5781a6669dfc53eae4f54f69a676b0cd81a6669c4415ab9d5d3eafaff43) (br 139 (k 7 13 0x63a0669ce52d09f8195619ea11755e25a57ccd8e5ac3594dcfabc57d7cbbd3da65dca8dcd5b53ca7dfd4d87cf422a95266b9986a6cf61e30ede438a12b30f818a6aac832de9f57da76715350d563156b4e5a646b34aea72a2ade6c99a0b9c9a9a9cc0c81dbd5e54d8f05) (k 7 14 0x21ccd206832345cc14ab20a9ea84d31564f6eea7ccc819a661a661034ad650515a7eaaedb334abae33d87cb46d887b0d3396c44999a633d0e84b029d896a6ab90ad84953a7a7755182c566840ec2ad5242a697306ae81a1e7e98e96ae60a1534ba0b094ec55e12aea7296b4cc729eaea5b0f2aebfa9ab4a73039e899d3d2d415b729))))
(br 129
(br 138 (k 6 12 0xd52946fa9f2d4a44f9ed3315a4d9b262a7ab7282aa95a5b5099e97227cd362c5d571054f6726a87f1ad5b4ceae88c8c4ba462e60ac30976194ea0a66db) (k 7 15 0x62a5d5312ec31b24f53951d3128c5ba625195256b648921298946c55085195f3d3660b17131263294162e6dc3c28497a3aa22cb31999b3110a6a9e2e3fa232d2724a45e95a4cc859ece4b2c458a34d4110357445b323))
(br 145
(k 5 10 0x1470c5366be88aff3313367d115784fb66bed353c6c8d699cfc2b53d8aa62df)
(br 111
(k 5 10 0xa1a8e98b4c8d1fa69c3cad8c350d5b8b8d71504f6ef158bccc45586999fca7)
(br 109
(k 6 11 0xb7a246195d5b18345512619ad3311655ab62249b4195b39ae651986475414552999b14b593b13229916a32ceba60d3b2ce820c5399476b60e66cf)
(br 151 (k 6 12 0xc1aa74b50ca1a96d32961b34b69dbc51ae6bd862906c728ec659867dcca358cb3a588356c7b698ab2dc892b4cf0ab45d1232b0656ae6d916e679b3512aa5554d5462e60551356baa0c56870f) (br 139 (br 161 (k 6 11 0xcf4fc67a7f5911599c84cd1474b2964a9468b29651956c728a33d461e551366b2a59153664213251b159b0f1063da1eafa7ed30cf3661f05) (br 157 (k 5 10 0xd918a61dbc6b6fd5b51c8784f43caf69aa661a9c30270b4ed65562261c5420d4661aa6cf) (br 165 (k 6 11 0x1615345854ab5a9a37a8e27afd3855194a244a9125493d6097a28cc3568a350b3c8aa421c2a8ce4c13f42a4a5596da84d854d9e8a356b645acab99aa65198627d3f2bda6c5) (br 173 (k 6 12 0x254a354d6b0cd4555e618a0a22c54554663aac31ebe9f99e6513e679e4316be67a0c66a34ac9619e99b0f) (br 153 (k 7 15 0x5b9365499ac386e278a967895484cd4555e315462358eab0acd96c22de7a9885bcf5214c5b2262a73a9214488b254af28d8a254a34862a255212dce167a84546ceac97b5445b9aa52bf67a66c3c3594ed79365b9065bd7f09b62ebc434f8c72bebe27c88a1cb79f8669464daac8aade1ed3) (k 4 8 0x14f5398aaf61d7f57c1ac732bd4f3f)))))) (k 7 15 0x326b35cf1ec18b1ca6d6cf1662cd9eb7b0c418a75994672d833064b8ff7b29d8f252b36187f29cf6146c30ed7b24294956b367cec33e765bd6c338f6d314e4555637915544d96196e484a360d9b18a56b0c8ab078726490d055d5acacced9f430a352d591152b52a51a9666af69faaed6187a715d77c19775ad6e4448aa3b832b245a96bddad9f33))))))))
(br 129
(k 6 12 0x102a28c5365a633cbb82c5c8ba665dcb433c6199eb7c5d021b31730cdb47a5b0f20a8790540c7455d766cc8c4ccdb27ec345e1e4ba3a848df91a0b2912e6994282a8296976b9)
(br 145
(k 6 11 0x50d1e56aecd3365292524a4d5b9ab6bfccc999336392f9e9aa4f4ae97a66dacc5296b3a12a098757949214a4c36cc3c94b6c27b0f42505948b92a4bd2b576df)
(br 111
(k 5 11 0xd31a6bb4a453d6749ab66982b62e9d96661a4e66a18fe2773d0cdafccd4f0f)
(br 109
(br 103 (k 4 11 0xab25d525196ec523491254a1266ad) (br 98 (k 5 8 0x504a330d4f5cc5058394aa34b0831d4b72351684d6c88a3b33) (br 148 (k 5 15 0xc7aceab89d9be9e9fa5e93126b390ca7a5e570de3ca833356ca0984ada665b9ac3c9d47f) (k 2 3 0x1414451d))))
(br 151 (k 6 13 0x2e73f4e5459eaa2b7aaaa0a76d32b667c14948a745eb645e7a4f4cf354b94a56bb98ad14e8ba0a316833d5449eb3c29d0945d5663b66861b3091bd6b506970f) (br 153 (k 7 14 0x31459254b927aa692aa108ddc895d297259c24d8f732e54254d29c88d92ef0e4a4a3b149368cbb2d767aa93d3354d50e82d315bbc8e25669a88cb46392d45d1d0cf96a2e8e90ab7d9c398c242a3b754a86aa4ca2a52cf212ab156c35193b2f2584b66a8bfae6b728759a6c5d1d9e85296eb5ca6962b53b2ac5c95a931d47f16ec50a52ccd549a259b0f) (br 135 (br 165 (k 5 9 0x1955e53b53c24d5b5babe60e76425416784999e8b13c5bacd3f61ca51d) (br 105 (k 4 6 0x29e76ab276930ab628ab1cdb294c5cb7) (br 173 (k 5 10 0x27a498d56795f28ccf9da9c4996e8b13f5156f6299e2ad6f6ca531753d09) (k 6 15 0x67d04b19bc8b655875ac9eab296a0ac332717066d75795ae526a917639737319e949b3bb253af105336524859e6ce8c628ab6ca534f13b27ea2c5d1d4b67aa89211436151441b559e2ac9eb1db343)))) (k 5 9 0x414558c5639724f45caecd915f50556c54a6a6d356c51d29afa7ebdb0e82a8343))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, true), (137, false), (125, false), (131, false), (143, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1.main
