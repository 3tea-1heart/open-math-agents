import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1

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
    ClosedState 115 238 (0x140040000000000000000000000000000, 0x3ffb2000000000000000000000000000) ∧
    ClosedState 115 238 (0x4040040000000000000000000000000000, 0x93ffb4920000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 133
(br 103
(br 105
(br 97 (k 6 12 0x364418ab98e90ab4a325d1e2fa91ca54d3552a163575dc5895e47a5ca345d8b1f29e8b98b1309aa22ad8fa26062c0ac69e879112c5ba5044cca5116288f91a99445aaa7) (br 132 (k 7 13 0x2395e35a3eb12722ae96b524a3b94e898d937d1e504fa2ea9096b2916ebd8fab42c4bd2765e95f299b86f8d8ab95f3791a2690a3eb315a5ab7410aa4d656b48d414c82e8df3b2bc91a371f588914ed7ac5) (k 7 13 0x8fa7a839254851fa7a76b111248ad49ea42ad0b153a0e48b148fa4291acc4dcd543562558951f58e47d2d4456a15e40cd4aead696c4486ac4bd56886946b12acc72ecd92b5ba41c47d335d5ac3e8e23c922b529d66444bd62c4c8b)))
(br 85
(br 137
(br 147 (k 6 13 0xaf15e429b25c47554982568ad408aab64852bd3335296968bedface5152dbe8cb2be6aa515e6c996d525ab116a5254b6194b68abb11) (k 7 15 0x9b82993633e0d6d63cfca594e12ea79fcb49f848b44b529cc396d9c57a6f5f18e53c84d70d1424a76389f31d76426c63450929e7f2f15e2d55d6394e4b5235769707051d2d3f9dae64d4dd355b25799717))
(br 107
(br 144
(k 2 3 0x14b3752d)
(br 60
(br 165
(k 3 4 0x77166854b4d9)
(br 141 (k 5 10 0x16365e832743d374a52d16aaaa0e93a5a9bcf442a1239b06b19872f) (br 75 (k 2 3 0x12d4bd37) (br 69 (k 3 6 0x4445b2152d1dcd9) (br 51 (k 3 7 0x5052db9986c1aa727) (br 45 (k 0 0 0x0) (br 57 (br 150 (k 0 0 0x0) (k 4 15 0x2c283d652f93d0545535534f53950d3745d29)) (k 3 4 0x4d8ef9325f63))))))))
(br 74 (k 5 8 0x2dcc51dc854b43464e11327b3937baa5f112225298659b6435485418e624b0f5be86af) (br 53 (k 5 13 0x43e5eb1a2e9baa67316cbd8b639aa6670e74b0ce39b06b18c6a9a971b25c0c72fb1a769b906af) (br 165 (k 3 6 0x366b24b66a4094b2f) (k 5 15 0x32d494b42e6ada7a449cc9e2d8c387ac610b274592e13d7613c7360d6330e3649d5f2f))))))
(br 132
(k 6 9 0xd9c5af2ad26ec523ca727625e58cdd0ab282c66f1b1632731ee6264a5296ad6cacca092757d553ca4690946cb)
(br 97 (k 6 10 0xcb0c75996750d1b53cbc4ed6629d6758d5f48d970f11765b7c478b3c0d11365664d85391f3d0b3d050f48cf397485961b2b332eb727) (br 87 (k 3 5 0x8341c9b514cb) (br 147 (k 7 13 0x65d4d2320cb324258db54508b60d06b18908c2cb918cb8188899c7f2ce5391e65c0c8b59a4441966197230ce3f916b319703489765f0ad9975348c834d9a446cb79b94e2ce0e6590729c9b0d690b2c5896f551326894e45acd22730d59ea5e23499354f24a8659673d255367d1364ec858388340d0753842912a70992450b412d503095a0a9697b65664348b9bf3d48596a5) (br 72 (k 4 6 0x832cc658a096ab39dac6a5) (br 82 (br 172 (k 4 5 0x4451b4a4a58b35a9be46e833b) (br 177 (k 1 1 0xcb) (k 6 15 0x8ba5e83e7c61d4e25e94946b3cdd07a0a2e6fcec358b33c94e4ab2a90a6c2d4df97a2e90a478b09b2794f8130653ddc41e5e90a476d))) (k 4 12 0x41e369ca7e9a9be94a4b591bf3d52d21)))))))))
(br 135
(br 162 (br 101 (k 5 11 0xc1554a1a76a306fca5274b54a608c1acae26aaab3d) (br 89 (k 6 15 0x2a4314a5234dd488fe51852a34dd1bd52579cc93a5a92a8288cdc3c8fe4595e3b0a51bcee88c6c6eb1cd5) (k 6 12 0x26ac35951156c7c2b4538f8d6c51dcbca86aa98a2b63e9b15a6ecdc92861ac59f60c3ba074b28e3e27ac322c5894b031dece50ca39ba9c27ac35489b6289b5b95ed7))) (br 107 (k 7 13 0x14ab3304c530c6e92954d375a9a2608976a88da04d552cf494aaaa6a82534d526e409aaa59e93745c5aca6b2792528da6e47e964f5414dd35496b2b3a1c4593661966529116aa545cd3b9bb4694a36b1a862243b34468c6cd5599872f) (br 132 (br 101 (k 4 7 0x9da8c1f59d2ce5292a373d) (k 6 15 0xad37459d2594ac213d4d4b797a4a939ce6e14b3756c3b364bd8d9aa2bca363acc569ba6285b9ccc759a6c4295e5e85e98e57acc9b28e6e52477b3a9c52ca5cfd3b94a4b1f)) (k 7 14 0xa1a9c9b292a1a971f32c599364951b586864a597595dc9eac26adb440d4e4a4d51415dce6a5599374d5174b54b4d896a5f4361896a533d23694d65968fcec61a063d844a7b2925e3d95e5bb1cd559822652b3418b74d953252639aab32524da0eb609594d25354ee3e0a69ea6ca7136830a7c98954f56e29941356aeb39b8294691759d2ce533d3559727))))
(br 110
(br 88
(k 7 14 0x1031068194659883d4d6350c8328cb34d859a6d0e565233b1228197613431598b35292d167114dc9cb48b2c4a1a43545ac94546d0d4c88fa864d9675725b99504a794b0c968819aab254d454dd0d9d8cccb5355662313)
(br 82
(br 72 (k 4 7 0x28a4788f2b636c32a49bad48d8ad3991eb3) (br 84 (k 5 7 0x11244d364aaeccb146b72369487726ce68691eb3) (br 68 (k 5 13 0x22684a8c8322c48487254a317c8b40a1a2548b13d1739aec2d51742576c729cad) (k 7 14 0x5a52119642a42308cb28c851c853290ee42a3f0908f4b9164193622d66518b32b606226849cc8131d0a99095b48c290921aca122b53269169348311fca3214c72b4b517e522768fb0ca32cd031a5327118663afa5aa222b4c72d652aca1252535645994242ccee1cb3253ca43ba93594450318e8518e569a53279045a2ec72048f9a85995a99136c396a122468d95a8716656a552f28e82d9))))
(br 136 (k 5 9 0x1325698a488a0d654b4dc9c4c9222eca35698a2456ac32a2b0aaaaeab29aa9b130995a98ad7) (br 148 (k 5 10 0xb30ad4c91254a6c47d022cd8b57d524c87d5a86962c245996a4c86962b5c2eca35696ac3) (br 154 (k 6 11 0xc75a95b590b7a2922a936449ca31dd035996a619591f58e990895693254a343ca9231d12468b54c8b32ddb275) (br 160 (br 70 (k 3 5 0x1274bd0d45c93a1323) (k 6 15 0x2caa91964295b093654d096a36874f52f28eca2569a9912d48d0e359462d2fa147954ca9a39296979099e91435d326ca9231612511525d9a44c9a2265b275)) (k 4 8 0xa92465b897a1aa2a7b2748eb299)))))))
(br 90
(br 132 (k 6 14 0x11316644d865d9dc1de369aa4293d2414aa0cdd29354d12456661946af292909399496252c7c54d13a5986a08a35389159af44fe6a9c93d28e82146a4a42d546d3d506aacb) (br 97 (k 7 15 0x4c9dc5313425e963f964651ac3b9c425cbb94a1a8314654b2c20d324a52e4f9968f0ba951112c636868a5a834f14e5232b0a19729b9b142b2993ba7a48acc48825523294e56d40ab29a9594d53218e8dd2d414b622ad) (br 107 (k 7 13 0x12952d1f4b44452d818bda193d2074b14b4194881d061a25cb729caf6a8a5a0d439b896a970347cbda9a2c564ce565112f5163fa4e4dcd51c4d12455e49d1f81acc5493d96a82cb1113e889528894b8b691252af51140d321f52abb) (k 7 13 0x4dca741d0322ccb082166af32eb215e5eaccbb32caa1665d996555b465d64e60df468ba3a8a9409aa873ec9c1a253a2c7b17a57acc90a7acb93a44444cb2f566819553553757cec628ad5999632eb2b68d55b5591a2bb2ccbd1aacb2a863a1a6a8e268acccb57886c448d354fa48c4c5e95e81a26183134b5416594b5045ec9d6d0c744922af56435a0e9ec4d66a5))))
(br 145
(br 75 (k 5 9 0x26d874f26e57a3f0949d1309b2bcbb47e12424998989b93ab430cafa79214f64e8fa26cb) (br 60 (k 5 9 0x15a26d666199654c9c59a9459b1eb99b28f9970908d5198f13) (br 55 (k 5 8 0x1cd0316683c9c8f9970909523d6662c4cc32262eca340cc356857c9d135994f44d968d) (br 50 (k 5 10 0x186578a356a0c8922654a3c950af28d1a9b11156912609aa5e952cb212c5) (br 45 (k 5 9 0x83a3d772715a6391f1330c5191a14657a355a9b24e5198684a26cb11e86a6ec5) (br 40 (k 5 9 0x11665c9cc344d091764895e22d4a2e6b323cc53461216257b44c58990d3558683) (k 7 14 0x30c5892a5e99662d5423d3d4dd299388f8490d61d0449d0944d768194646d0d618aba3e57c250715f270fa61c4d661226ca0727425136892128d1365a344f56741ccb93a272d0a530d76608b330c9b398fe45a7e8195e5190330ca3212bd5045295e61ab289acc89b4489b2d1a3d12a5189526ccb314bdaa8c3b4865c9d0930e8220f2744e5a42484a4e61ab44249e48a82d132d1a47)))))))
(br 150 (br 65 (k 5 8 0xa52bcc310e4a96297c9c4a90e97b5c2066ab8a9a5897b130a35398649e82929be97) (br 60 (k 5 9 0x6fa94215664d997270e64091ec325ed71a2539866fc4c28d4e2c4c5618d7a09be97) (br 55 (k 6 10 0x2bcc31325d9871349c4c97652b5c5295e47d3b619292ceb9d04951865794a48ac64e0e74b255ae9088f204a55f57153448ac6268d) (k 7 14 0xb144c94953485299a8a7529034b08b52902294675f132539a292cdc529035785391e9ecbd8632e4e37c992ecc38988f43473495ae9712923e6a29d4a4a4894e4d94096e314bb24ead32cd74b91c599124792a304bd6b996688cb254c535d2e510a50e4812dd5a30da228d216592f44dae30c6f9325d987134ec47b5d2e5b153a5ae69b8bd408a74a4ba4856e444619bea0cd432c9b6198a5e9b2812dd2e65)))) (k 5 11 0x16e9b0af6b92a629572dd36830ad4d9af531af4324f1313b44d5a44d092f54ea30ee479aebb))))))))
(br 111
(br 106
(k 7 15 0x27650a06b92ecc730c2ad122887b2ac519f8a735d3f4b9034449329ca1528a5cf60e1ae97144448a33f27650a9507c38525a19ca6aa541efa1ec58a5c5094eada9507b989dc851145d294aed224c83aecc3afad428cb729c81aad7214e55ae56235d8e689355a9870f084a1a94aeeb4ab66d14b8f8992ad4e9723e99a245846565c894fe3e7b41d722e4b54ec8944d42d3)
(br 97
(br 110 (br 88 (k 5 8 0x159a2af26911e4e9e44793a990ad8fa869592b4dca4ab) (br 72 (k 5 9 0x2554a2955a629a45911e9ea1a55a644f53a7908f529565698b09) (k 7 15 0x5656a5694b2914a4ec24252868fe30a94ad3b89d296222b4ab8189d2d4c7435262531f16a9b44d0d31cab2da644e92a275320d68992a995698a692528483093aa53149f2b4b54c9c452ab2b6a121aec723ca5abe96ca53279))) (k 7 12 0xd3408ba34d32b90f21dc9569956b1234265855a49d5a9564a45d4445ba6447ac58a4b4b56594d0a3879a65aa5b290d22d8ee992268791396956b15ca5cad13b3ba3e81a22879562665a5954d4a4572c48193a265294d65ab52ac81c3d724f47524c9e89d24d470f1469ed059643d5aa5))
(br 91 (k 7 14 0xb92ecc73146bb4c5596a6391f29da73f15929d4f514bb31d3627a4aa74b51e490a849792a9eaa5ae485274ac95a4f4113254ca612dd095ad26b14c834b5552ad0f5c83ca125cac5114d98e970ee51855a1e96a0c419773340daea5) (br 82 (k 6 11 0x12b24f07424444c651c9749843a04295db5caf2d45096ab1142214a16bae4910dd4b44f9e8dd172c1cb50e1272d518a14b642cb) (br 88 (k 7 14 0x57a12ab3750f1531248150a5244d276ea1ec51a255ad487845ab74d4a50f62ae426dbabb14e68817d2e8b94f3bc7c18cab4b912a728a9ac1d72ac8b91732b56c29d731f9d8629234529aa2a729e83cb326d2b66aacae48fa229d8991f44d2b84b4c1cc7924cbb2d6268490f13549e5aa12ed72c7) (br 92 (k 4 5 0x14b4b50f1965d9af290a16b9a299) (k 6 15 0x222d10b1a0d339383750d9395e84b44b52b6b25192990a7acb0dd24a9aa4243c1dae8495ebb1268389d2d4a16ba8a34612c7)))))))
(br 107
(br 106
(br 135 (br 154 (k 4 7 0x5851f13d94a2297a3f7715797a3f4d) (br 136 (k 2 3 0x12955551) (k 6 15 0x1374ed2f0a9d3d5d949299ba2e296b5735b92864e97a673d097d65664bd549792f4f6528fd355112fac94f47e534512f94aa309))) (br 155 (k 6 15 0x1294451b47d2f1112bcd14f566818f62957623f4b15f3d4dad414a9da3e9b2cd6a7910e8da3e978c12cd692375b5aa0c5e88953cd12b257a6d6a8d133af8974794344e5e57aac9e8caa7936a1) (k 7 15 0x50e1299a2f2f57c8f13d4b8991369ea5c832ad664f60e24f8f41c52ab683d3c40d1f6f2066f1295ea7650cbc2955b9ca531fa590729e8fd2f0e172b341c90a1253e6a29ea52ce734bbe82f65e3f95e8facd0713b2f4a1978a53055b41e9e4a63f4bb989dc85174451b4a6d2284bd4ed0347c4456683d56beb5)))
(br 94
(br 144
(k 6 14 0x2242aab6c5d3342512528a52157248859c256d2da9aa956b4b0994256aafa8430d254b8a749542525295acb42531730d0953e9a2254fad85aa1289b4917264b5525254b53383966d3)
(br 137 (k 6 12 0x4e56d23f4b57c10ea163ac225d7255aa72d0b99ca5a9aa0e2cd079991f57d334ee2ed30bcb2265315553022aa5a8882e9037d84e1561a684b56a4be159d5854a60884d856737) (br 151 (br 53 (k 4 7 0x59986b525c2a4ee3292d44a0eab08b4196737) (br 46 (k 5 12 0x94a72a4a66aaa4a96907a0aaca1966a7cdc3b91225ee70f12252a12b5) (br 32 (k 5 10 0x28e52cb42ca3993cee3291283aac44ae70f29244952b4a12b5) (k 7 15 0x14f41c83a9e4a509c2ae28b93cc285359d1f4dee65b4b9424ca30aa5245094492583937a7e444a5254d6965350753e825dd4f9b9976157387dd4328b324d12a7a0e092763047b328a3927092946944937a7a0e170b543d4121cee25c7b304ca156a52e50944a0e2d537a78944b56957d5552caa94d3718265c285b9dc89196e683a9e33)))) (br 186 (k 5 8 0xa7a3eb55045a966d32ac9b89f55865879295aad2aaa8287) (br 67 (k 7 15 0x10726e83a3c9f30f5f53ca7c3c87a8e4b66a4092d5054a4d547294834b21e2dc9f2cda627d0f559095a9749ba0e5069e8788fa1f3b6048fa1f6d5dc99d3e97c920e479374fabe879294ce9e43c87a9f2546d2d47e97bb25a87a6e4b440a83251224092729a5eb496a1e9b859c250726b8125b6d21f7718283a6aadd3e979f2369b90f212c097496a4c81282a54d69791135295074fabea794f87a3f83) (k 5 7 0x4dd0916b7f34c94a2e4f8bf6f16a24d2e69c7c6192e499a74f))))))
(br 97
(br 96 (k 6 11 0x94c0c4d47c4d4ca12a89a36c2689369e89b4f56b2d0ea5a8934c84aca52f253454b54a4b54d9a8a1d652f8892f23c6546c3c565329494f26e223491add) (br 110 (k 7 15 0x137291e41ae522dcf2a5234478ba954244f43ba7a691e54a9112940a12204f2b505aca502c516e44c4a8f3491372d11687cec9ac7d1108d0311e935290324d3a2b294a6a7714b1140d6a9912f5581e6e6c29369944495599765052d6144ad854f26d4ad9) (br 105 (k 4 8 0xb908fa65355ca5d691565bd6cb5) (br 90 (k 6 12 0x4d4994449da068f93596a22afa1ea550444555409414b54a5cda4445025c8504ba899dd1140d324f5412068fd2d4a4a51127aa528d6c244eec29369e820abe3893e774c972b3) (k 7 15 0x3654909ecbc8f5292f27d66295114a432d723998f7326a655849b14a92cf52e2c2a91b4a53451b2d1354465b5512f11e93a95562369ecbd2724f2d4bd0425e4aaa499132c519649932a72e52e25288aa4991324aa22d92e56652c4cd493cb4aa0929b4a5b3d28aa0a5a4b67a2dd36954bd4b0f)))))
(br 82 (br 91 (k 7 13 0x10d9341c33a6ccb21e57916ab2ec458fe24ea0a9aa9cf4874be1e5d94cad88b1fc50aedba284ab2bed226e6e4f4534cd5326e5a25f276056f06b1d4772567a2990ea987a0c97a3e3f91612a97ccc4295293d061eb310e4a899cf4872551f87a5b03) (k 6 14 0x979e95b35c3c4bd3717d5f43e2e50c6325287a4e93a0af2c72bc8788d8d66ca53415e58eb315e43d96b512f23d1625a9aa14a922cb58792eb920e504b545e5e29d6d50487378a0cbd172795ebb)) (br 79 (k 6 12 0x9bad283ad42429b24ce624f3d48516dd1216e966d304c92ec5344a932c4cae69a4a51122c971424eb1cd32d454b2dba0876298e65d0443cd48d838cb34d66ab) (br 76 (br 91 (k 7 15 0x9e90e4ac3d212363461e9b906469432f47cb384e9a494c256d5167a1b32744449ca6b28f81dd0945d1b279cc39a36b320d0f24e5edd07324c7f6e97c40c7f2bc8b5a821cd28fa2c936e9591533d4be1ec11a66e8b7cbe82172d3376b307) (k 7 14 0x1ba8d9677f50c50c1c41da2509521bd1125d0762966555375c91b45d332cdba205115acbca3902526b2b8aca1bb2745d25a0a528882edb2a4d64639725da42898f2934465f5f12e41d765c96a8f0d34496a4b86b83abc4449322249e4d6644935bb92e3169b0f)) (br 73 (k 5 9 0xdd2046ea82969a72944443e5e8d1ba1732f2bd0f9a8c5376522ed0f2cccb2bd1a4bd5944e22ab) (br 70 (k 6 12 0x4788f0f92f1f91725c9ebb34d0f17caf2cccb11ea78c12d6b240cb35652a20c531ba4596a96a1e60ccc0e67754942609a283ace5eb7) (k 7 13 0x1374e5331428396a2dcc76e92f2f43c55a0e4bc9425eab6e92f270dd2d527ac8b397a4208f8990e90dbd8f16e2e4d12dcc72d5032f2264b642af43d57350a9314d2ac8a92e66a30459aa4b95b847d3a5a952dd21e43d964855eab40ca4376b22ce5e1452452b6756493c4c5ccb3a0a6668cbd5711)))))))))
(br 105
(br 97
(k 7 13 0x25681a9c9f0d55395e5b847add7297099174a35391e4b84bac52128d6edd13e5bc8c226b6a131f91884c7d136e88fae52e25cdd53b1c9591f2dd722c499274d5206b91624e9aa5c97d4e688b1274b9346d25689340c6ccac9ac7d136ec5c14f4f23d1f6e92b47e470f)
(br 137
(br 106 (k 5 8 0xa71354867e9b8b38fb1c5793f17d4f1726a99a56918bb6064307) (br 85 (k 6 15 0xd2a28fb3f27e91a5b371594c83fa1c5f67c9729d8f23c65cfcaf9a8af285622bd7b071594c93f27caf9a8af26aa1589094d57b17) (k 7 15 0x142b93142e63e378be39a9d071358ba6e4d63eaf14d4d63e9f8de57b1c4d62e8f96b2d509638b557af426e5c93b075e8a12f55e4794e2bcbd63a1d110af5ea348f91f2be6e4e86f1731f2bd8e1024e97257c1c57c5c839165191e4395ec75ea6457a2e08494c7b19ce648c7ca718aaf0535ac673990e2395e53b1d629f)))
(br 132 (k 7 13 0x6ecac2b258dbd7f53d6e24694add3e1baa6add4e2f49f35491a9ab757cdc27656cb3a294b9ca9b295c5622c494c854b5e8b331c89166a732dab1f0d1aca7a51891d653d28d6e48d2b16e63acc59a9d6217253997292df456a8b128d7b0f0ab53a3e659214f541b48cb3d9551acd112ea717acb28a94a731fa6853d6e4fd0529235bb17) (br 157 (k 6 11 0x11b589264c96f1f08724c992f4ab4ba7e4fd6f171665596f0f0a732d3f8ba422c4952d2afc863eaf) (br 162 (k 7 14 0xa34f429d8a5b97650ac44fc812ce52495330da4ea8c555038ba6653974459034aadcbea5aad58894cb465285554c92955865a571741d0f26b1f46d296aae4588b14b8b1b79178191fa5894cf4a32c55e91) (br 167 (br 72 (k 4 9 0x26a9ea42d516f2926481ac4bd1625ea06af) (k 7 15 0x18a4a91253942b1264949174dc8f9430743caf12e83a46b7588aaadd32b922e94a468f9969f11723d0f246b70b19aa7b075c84fe3e3691287a0eb92d4b753996d508bc856722e57ac54b5caf48ba1e28487a0eb93756e13583a1eb95e93e20e53abcbd40d6287172468991174ae6a86a7a9cae5aaa093e7d)) (k 5 6 0x49a0e810ca2deaa5aa649bab683966b123690a0ed5)))))))
(br 129
(br 97 (br 139 (k 5 8 0x282dd13d6e96b4f13d6ea6c1aca387a826eb2c6ed6d1f) (br 143 (k 4 8 0x14751962a5c3cb548c58a6add) (k 7 15 0x4b55550425d47478974d9272969da5d6613637cf46b28d96146cb2cc4ae4ea3a3cfe1ba8f26cb3438cb344dd53851b2d3f0f56c53a9ea3abc5a89e9472b27acb87adc29c978796e13f0f0a291b0f4b54125d66b72bee627aa0a9ab1c3cb548ca0d14dd95a9f2f))) (k 5 10 0x28d7257c3c57ac60d73d14f6721e4eab0a0c9eb214b0f4b57257848ecebaab257c9d1f43adcbd))
(br 97 (k 7 13 0x28c27b234b64ea0abc1a260c9dba55a82a709ca7b235046c9a2dd4b64eb716a609271354a52e4f23e5b1cd3346dbb170a952902122b96a8a95752712350d4f4b88f1fc7316697b797f53e4eaed6430b26ae8e65392e14f2725ca95767b673c88f49d5d1cc5ca8a949aa59cf41e47d4f91a379063f8a547d9cd614f315474bd9c4bb0f2b18c24cc54bc5ca38c54ba7ca72bd470f) (br 101 (br 106 (k 6 9 0x9722e63a248995e5ca3eb341c9e95e15eb53449fc258e8f9134f60f2316a5297217257ab3354a51151829e93c5d2eb92be7b0f) (br 94 (k 6 15 0x91c9cb942409fb398e5094f0f2acb518f2384a8c282a384e4451dd491a7696c844ce5a12784b1d4f41e4713) (br 82 (k 6 12 0x2833f84b1c9fa4ea72825aa6657c1caf9419f91e57c5c5988f25ca7358c749d6f2a4973c88f2bd470f08f53e82c391fb4a5a9197248cb5374919670fac969266ce9662ec3d234b67a213234b642b7) (br 79 (k 5 11 0xb92824b4dd94cf52110e5189fc1ca731d172cf0f9a84da43272bca322f1346851acf0f94a22ab) (k 7 13 0x93a1257d6449e133d28c84890abe4e478a0cfd4e31d8f4fcaf2e60e504dd8b893a125c8d33d59ca387cd48995e45caf5064e87a34374af2e62e1673d59c57a76a387ca413343a26a793a765794687c44408b234b32c4a92949298497226c91b14b516ad108f2d52343e4e91102a6a53092bcb9ac90921e2e6466ecd54d0a95a88156973299e821281919bb3509ec9e47294b642b7))))) (k 7 15 0x354bd25a599566a9621566ca725e96341163791b26edae4e37545b1a946ed64162a34f4b31672758d4248cb35aabc524a117c569a49b2be6a565022be9a45caf528a1294af2d5624b5232ac4dad4af5e93714268c8c9ead5ab1309acb55958a465e96ab9))))))))
(br 103
(br 131
(br 151
(k 7 13 0x23d3731caf18e98a6e438dd57aec31d378495ea31099389557a5a98aac4652d1625ead452a6a58b74bf5d8d554c933451753eb631cb356ed61179ba9a59dbca32ec398599dc69b790a54a9b0f2cea99672755c4c2d5376a9561530f4e6273b0dd2d6a5c3c89afe8a5352729513a993124eaca7616e26bee94aca7614942c9d2352a26b353462abd562fcaf44cb545d4f345ab03)
(br 139
(br 107 (k 5 7 0x58c9da6b1314644cd55d95ecb24a8fa6a6e97f030bd92a431b) (br 137 (br 144 (k 4 7 0x5598aaf2cac0a4c234d35698a5faf4cb) (br 140 (k 4 9 0x6ccdcd52f4c191e4d9965f94e23cc75eb1339) (br 145 (k 5 7 0x35463d2d5118e9b91ea9ce4a3a6e9dc245f9973d) (k 5 15 0x2b60663976ab26e966e9a65fa6f3526b3b296a893b3666f3d17a6c863b74d32fe6b39)))) (k 7 9 0x47d3746c8d91f6594e48d1b236ab4d91b40d233b34c8197655ab6658c791862aad3715abb32e76af05faec9daae462acd554c5794655c8d9626f4b5cd6b58c8f98b53698aaa6f412b2a6ced3d4863709)))
(br 145
(br 157
(k 7 11 0x1a26296c9ae3ca0903c5d34458fe5f61e81acc59ed440d67991412954da592a58843c64b1494aed054dac8b12cccb3767b1b16349d35ac935535419ea27370af5988496ab35a4f252e26588b14d92a505a2d5)
(br 132 (br 155 (k 4 8 0x5897a5fe3c5ee0573226d91218d95e485a757) (br 156 (k 4 6 0xbd55d532bc4999657aac2f62651962c7) (k 6 15 0x2e257ac4bd0ca65d3458d4f57636639aa558a353f1eb38b152ea7410b11aabf2ae822fe3290c9d25049d95572bcbd5991e59536123652bd576897e15eab65cd428caba0a4b47))) (br 137 (k 6 12 0x1826acd49ba5a5b5354f519ae85e9b296956b3316f2991375698a65d3c196a5b29321993746aa65897a6aad42bccb2a66a9ba8e2c6728c855ac65ad1) (br 152 (k 7 15 0xbb32c2a646a2d7a9a845af247af52d47d624d64a4b4d9a0a6c9a9f42c481564d9a08ab4de6a2c54f314d9a68aca9b1b2057a9105895a48de59962434d64d9a0a9e156cb225395aa9463abc2c541294b55f966d5) (br 147 (br 67 (k 4 8 0x65a968ca429cd4c556822c67b1b23737) (k 7 15 0x5da6465a2cacd04204d92c68212b415e4dd4ca9e32d6aa525a5d95681996689a46c9265697e2832d24cd94d9cc8ca724652da5852accad9e92a7d14b50d415655659cb12555b53d4b4652150ea62a6c7895aed053d4b6369b899365aa912424a962af)) (k 2 2 0x354c7))))))
(k 5 13 0x575450a5abeb51970f4dcbf899135d90f4de7635cbf81c9c2ad4765c851f))))
(br 129
(br 145
(br 157 (k 4 8 0x5bc9d7f55c19cb73564e49c3f5fd5698d9d1b) (br 147 (k 7 14 0x9898a9113f4a522b32ec7d1565db0caf08724516bd979559762ad669fd9c5b897a4556868ab2ed0d21d7e830bf20e7aa9aae9ca8f5b2f6cd97654d3951eb68f0b145a1a6a94a14a8b47829c6d86374bf5d8be9165da3d0657d3c43aea10b294d4d59e855a44c321d7ecb) (k 7 15 0x28265ca52f47d470ad94a1a6a8aba3f31659172c697aae4a48f8fcc57e43d57598b347cd5b6b0c1565e90e5193ecb56d8630d3f59d64a9a36344ad464237314bd35356ae8bacebf236a3a5a9ea6a27d1e6ab2d1f61d3c8c97e59917b18cb2ccab17eb9cbd4747e6223647b2c952b4bf2a68da1b31a7a944c56321d96a7966af)))
(br 139
(br 87 (k 5 11 0x43d555051934c9cad244a1e37e3269a0469dbc2563269ca4d509ab762662996ab) (br 107 (k 7 12 0x4f59b24a9a9299ed2c4f6977327b6926a28c4a5463f23d1ba5afc4a4999e92a4a499518a92957f4111f6aa52079a5f44bf2729fa7713389614a4d5d293d44cbfc789ca4aa344cbfbcc645498aa2aa658d5b54d27949276ac3c4464e9aa3e4ee36dd) (br 137 (k 6 12 0x4d6fa9e8a6a7a62aad53b9b74bf17e8fda42aaab514d59aa7e9ea774b1452fe6a6ab4c5e68a2a6a52f4d59ca7e9ea7719) (br 157 (k 3 4 0x18652d9cac94b43) (br 97 (k 6 12 0x25c9388f4bc2b16e9628cd545956495295fe36bf0abb3a96c5afe8da9ea71395165292a6a4d6eeb691b4969e2fd3d3164ecb1394a57e9a9a66ea331f) (br 147 (br 62 (k 3 6 0x50ca553d5b23ccb) (k 7 15 0x1524fa2c932ad22bf10652d0c5592645a36528a546ee65fa9ea7045906915f9435567acb0a55fa862fd964b116498f65d9965517ea7ab62fd965f055a457ea1852aaa6acf596692ceada9e376864783894abf4f59673)) (k 4 7 0x23c9aa7add17eab5043ea869fa7a8fc650f)))))))
(br 136
(br 87 (k 6 11 0x948d732d2e4a5072d16b411064ba726aa5319252ad9aa599ae65c3c96a5e98b745994ed302f53626659beab) (br 82 (k 6 11 0x96a82b514e56a82ab25aaf89121aa9a0afc2fd5b5bce6a190250cbf559ab0f12f49d31868a4cc54d1332d8d8bf55b745058559559081d1b72bbd164e5165a516523567319) (br 107 (k 6 10 0x25cdd43c49e32a0931879bb590acdf56a6e90f46f06baa5494a868d89cc652d3768e4ee1ea324e9da369aa62968b32edbb130d65d9294b636a7a7ebf) (br 137 (k 7 13 0x5392ebbcb535286a4a8a9fc6d312769fa636717759e5a4b67e9ad7c2d4dd8da629ad1c5556a2ad2e28e96c6d4535459b1ab0aae3229cc35f92d555314d53951dbb2713f96a769aa62df25a55898c3459aad1b6e8ab2ed7f2f) (k 7 14 0x25f1b5145fa868da5ea3aac5aca46a8b34a8ad53d6228a8b24c832acb35f853afd4353e5e2fc8323c22c935f90653d3cb58f6b1ab76732d0e14e65a1cfb270ab56e4e49e86a7ced510b3ab6b3156a7a36a732cba98aa4b36bbafe4ea5a8e6f8b523c970abb98abb3afc46d7e25d4f4f9792f58d57156b316727296cb19747878d529d4f56e76c3)))))
(br 148 (br 107 (k 7 15 0xbbd5d472631f2b2939731dd61226965853156e760a35a8f2b4ced5b4fc5aad35d4967b0f28e9393d153618793b51e1b410b6599256053b516964ed915d4a3a7f6747d0e4ec9da8b3f51d1f5193b50c6aee58d28b4b9ec642c71f5069643d419ecb449d3f46cbb5497a6a8c32d54a1274594661aa4bd354a5348a5236d6ace91388a93c85aa2d2560912bf) (br 157 (k 4 6 0x1be30d6641c648ca374315959d675b) (br 152 (k 6 13 0x47d252ac52c3d98655d9d4e47d8aad85aa44c31565aab6a55f95747d4749c9eb0caf658b12952f2f5670f12f8d8cb2fd5b87d0446d224395ed3) (k 7 15 0xbf43cdf2334116357cb1dde96ad91fab9bea985cc8cae745a5c7e8e2ef1f8d8bf47e5ec312f61d6443cd3504ab4668aacabc32cbf46e5a59cafafd758f862966c8a545999643d645991ea1ab665cf4a4a7a9fafe322cd1f56ccb8789ea866597f1943e8327)))) (br 151 (k 7 15 0x262dd143a0cb422cab077559aab3b39454ed271568695e6aaceb3a1855b0c55cc455c9d7f0f15640aa686c94554c52d45a9525698a5d9623bb74b5ab29893152afe9e5985294f27282b58fb3153ee71b0a4c6cd5515865793598c7c5f53929452d34bd17659cd65a091acae2bea949ca5a98ae2beac4a79bea3d3455977356e897344a72acbb5f9353542d8d1b187314f8b59a9aab1ed7b12ebbcee1f13) (k 4 6 0x47c6595643d7e69c4d4b))))))
(br 111
(br 137 (k 7 14 0x2cc9b3450f1a259a1a6a84dcc79a9626adacd62c4f63557729a529ab379d859cb5550812a54a9a962dd465772f04790254922a51369918f352c5ba2ecdd9b8b12d4d5315a6354cb8cc5c2c34b57c5dcdd6a32c54932b51e45aa0e5a24479224a90b32466e63ad444b56321a25296a2d4a55d967375849ca6e9faaaa8a9a98c345db1dba132348e24dd3148b149ba8ab1355a711) (br 135 (k 6 12 0x13b22f0913b59b0caca52263114d461967b196629d462e8549ba6296ac318b0935ca69614b294d67a49d0d2953b5154d4d686cb) (br 105 (k 6 12 0x57cdc30cd5a1a6c146ad2132115edd27629e8ec796eb12d6524a53ba69aa2433b54e6a4ecc32be231f) (br 101 (k 6 15 0x12d46452afeb9adeb3a8eab89ad2d51adaa63753da293546612505199dc5c0d26ba5a424d4529ba5aaa7295542acf29ed04a5a8a1874b94a7a90c662f2714b8f8a5c5e4f11) (k 5 7 0x26cb52ac629434d89347b0c195ba5a898ab4dd13b949ab1925e9acb5871f)))))
(br 135
(br 145
(br 137 (k 6 15 0x65966448ef3553531b3b0e4f64ea3aac2ccc555935294bd4da96c714a4269a34d630d1964a97e4f509435a2d5) (br 147 (k 5 8 0xb35ad3b56c55d6767166bc9362cd7926d57430a0ca4d54367a27b295f4d5a58ab4357ecb) (k 7 14 0xcb2d7731968326cab98eb3196a69674328ea5c7c65a868fdb4244c32bd664f4a30adb38ae4baaec32bd9632d1b2acaba8ec321c61a957e2baa6a6b293563e2dc50e36cc9035751c566ae43b0e5ba8f6f1965fc34ab282c74dcc4abae641863acece282b3ad852d59a0a4a506635b4d94b2fca36585368f29545552532514b51e5263cc63f0906aa533d5654b658a3cf559a184d94a84996b755d4b59a3f3b)))
(br 137
(br 77 (k 0 0 0x0) (br 151 (br 97 (k 4 5 0x17b6f26a55aa49d9569715727) (br 89 (br 104 (k 2 2 0x2c535) (k 5 15 0xd918485606b293952297662a7424ed5153545be8d52949649d27094d424d4a6a97a9a952b5)) (k 6 12 0x17b1b56c53cec6aa6a344b6564b132651cd4d59b8afb1a9aab27631556308fa18a58aad4e2bcbd5a9cc4b562212ab5ee6aa697a7b0f631eb64dd6353556830a7b58fa31cc58488758d6a93))) (k 5 7 0xb31123ca126cb2c589822f53b625126ccc44c8f2bc9b31f)))
(br 105
(k 6 11 0x236a298657859a6262cdd5b67d1f9dca41f4872be626189bd66771118657a4a4249dabe6eb397f17)
(br 101
(br 95 (k 5 9 0x48aeea3b0e5259e2f4b21293d6c28e93d2e5363) (br 158 (k 6 12 0x276aca9a6a8ab355439aa4b1716a6e88158d5b2254a204a3548a52e8a52448937451ab4d2609aa3176324cc32ce3729) (br 81 (k 6 10 0x25d7794d2c52e53412529fa628dd1c989aaaaa4b3514794a6b1714b566228bd0c566225dd47565632ce525654b4662f3b) (br 179 (k 4 6 0x131056b0e524c62250e2f4b) (br 186 (k 4 11 0x94a6292a7ea6a8ea0a2e9ad2d43) (br 148 (k 6 15 0x2e61cc9722d176198f4fec6598d2a9ac358cb30b8a6b0d8f27f632cc4a5ccafaee8bb0cb319845d8c83116c32cc8213f7745c61ac6599aa792789320c3cd8cb32ed2c598c363c9fd8cb3176973b) (k 5 8 0x93a7e989354c462d565ad41a29ab27a5c4428b4b0d5a1d064e2874b9aa4b17)))))))
(br 141 (br 139 (k 5 7 0x2529bc24a1cec4453b55a864a52516b3b51b5c4ecbd445ae2b2c198a6bcee86c3) (br 151 (k 7 12 0x14b2d5165367ea9b5c9f98ea702fd6e88d05ae5054a2fcb51aa39aa663a944890e6b91a6e97eb784acc2cd8354ca30a544567976b97b58d8328e6e166c1946a9b5cbf4c6b6ab2e62cd6bada4c43468d25314f42951659e5daec3) (k 7 12 0x156126b1dad774dcc498d64c197e28cb32fe3e96b5c98ac64c6868fa8ec307729c49afc9eaccab84ab22fcab18ebbb4ecdacc59d7e6222296a8c54aa6b3222ab6b8cfb22bba1298c7cd761ca45bd47aca9629298a7ad747e533b))) (k 7 13 0x10d3548e3745f2f197978f60be4c6aa9c0b56a957193453d97a6a5ee2222d0d94b5c54e971f09a947672628ca3e9ad2c586926aa8a989798cd6622928b394e7117b59d4f6335c558589bb2735e76a5acd4d9781ae96559594652f9de4ca2ab24ec8bc7ebd6953493a6a92b5c1c75ea6ad292a6e2f43))))))
(br 107 (br 141 (br 139 (k 6 12 0x18a2f56b4b0a728d964ed254a4a68b73d27b2f5597b412865b98a5a97b3716a8d129889b25eafc6ca765048d65a4294a22dd) (k 6 15 0x12d4dd77051cde936b2b6aacbc2cb495166ea1a62ada7e465454de5ea5d6461a5e6ad3452545bed4c4dca397d1c6ea3e968bb9b8c33456b979ab3b)) (br 137 (br 136 (k 7 11 0x3744e52d9ba9aab32c5192637676306af23248a8d5645d973f1664992d25cdd659bb1337963c39acd56354b35ee6f270a2c5cb39bab6af8dd8f9172ce5e93aecb0893966ab166bb9b8ab96848ad499315bb63) (k 7 12 0x17d4ed3d1774b4dcbf26a8fa5a2ed7a4b5196894ed19373761224ebb28d861572715f6328ed72f054d866a9e9354fd1f16b27a594b2f57e13d871fd6f2bd3f16357a969f8e636576ab9b89a8ab27d4a41926af1fc5296abb6e893ab255aa6a2a6e47a9465b543fa7e57af63317)) (k 7 15 0x28d211bc52d526a84aa04d952aac4c92a55841c64892a49951aa6a1ad45296add176b78b593828e76aba588b50c731fca1aec23696a38c8bb6eb0c204d58ca860bb5294e23d354a4d551ad69614b4ed46b5a096f2bcde0d5a59468b3c8794697948490a8c15c6d315465b1526c9aa732bd5652d431e5216eb2cbf))) (br 136 (k 7 14 0xd511946d5f51d1f4c8fb790b34c8555653117caf13e388f27dca91951d1fd1848b54b1c3ad44b94e63aeeb7923466ceaf91946e8f5d09cacea4a6a8ca46991f496a36b59baa36b18e4e5354c68ec30ac8d23e923374648fd153556886ab4d52f53626d3520c6d2d4d92b5ba186991c4b12458a4fd7f17) (br 139 (k 6 15 0x7d1ac8f9333515e489068f8ab5391f4a91f4d890a6b1f5697eb11628f97eb512158b149a97ed9026536af244ab2244c95644b1cbf2c4b553b5411a32a326b9b98e8f98a6a97ebd) (k 6 10 0x23e9896aa72fc86a3e63a6e162af26f3b366b247c546768f9b3379a89bac69a2125896b37136c75e82be6e9facdab23))))))))
(br 136
(br 111
(br 91
(k 7 13 0x61a7613b59c3d37330274d527d670f99c9c8c85fb0c9b87cac9daac9ba32bb1ae4398657a56d314a2fc97619561ba5fb0cab49e569f92b69c5c2fcd39888326d5e2fcaf529862625994aa33168725445afdaf03)
(br 106 (br 129 (k 5 8 0x8994a26daeb534c5b5138ba5e55afc9da5e55accc3) (br 135 (k 2 3 0xb330cd3) (k 6 15 0x34c4c5334dc9f4bd6a2d4c72ee324bd7e2ccbf699871325ea39872b09f2332f89987272ac4fd5b2948b899766998717))) (br 85 (k 5 9 0x2ecc7106478a9658a96b97e1666baa499262b52c61ec30bf2cd8703) (br 82 (k 5 12 0xc728cbb4ec4bcb9c7d272531740c94da5baa08b335c30b2e1e4bd2743e5a252911e44eaa57ec3) (br 79 (k 5 9 0x2658aa32ecb31ae4d9325992eb52a416ad12ecc78991769a1e226c52ce06b1) (br 97 (k 7 12 0x1a4812768ba528c91a25c9535d02b5122ac8aa226b328d3a5da642ca522ce32348dd122b525d4d12ab32ed3212e98ad49b232af40b14a0a1e4c56a44c7713a4ca529b1318990f99a3dba54d615140f2872b34d45dba1e52e9d207295f8dd234bf49d1f43d66b117e32c8326c952fcd74b92da68535715f8f69d43529988988fa9d43566a9) (k 6 11 0x18f1334d0343c8988724da65986921c95a3eaf49da25dcec519665d98f2f0d181a4f4704eafca32ec9aa8ab3b44c531e2622681b44a12ecc59da4f17)))))))
(br 129
(br 107
(br 94 (k 6 13 0x11932c59a254f58499a72948831b53398d64ac8cab6eb4618d325eb39f195586b39112eb78deafa9e87e0c4c5a687943751a696896a6ec12cd3f296331311ba991b5b8a58b986bf) (br 106 (k 6 15 0xb5344b32bcbb2de6ea08b52963287d64177179b8609671999a6a53c9f8d8b524652a32542849faaac18c8b39bc4caf85da955b4fc9ab062e4988b5b986bf) (k 7 15 0x132549676716a6898a6097659d64a7a2e2f91e45d534ee1ea311f13166bf132549422d43a91a264912bca75ab04c5ac8b52cd0f2852a2765f1ec7f2bd0f2cd4646c8b1829b5fadc37541ac90e4ba3251a26969a65f8609b262d64a32fd6e9f0b5ac9464a97e21ea325a87a5496c4cbf61a9489)))
(br 105 (k 5 9 0x2468995ebf30c14eb132cbf578a2a6ab1464d5899871713661a770f) (br 66 (k 0 0 0x0) (br 97 (br 135 (k 7 11 0x4a4d52f6b5956d18abcbb16bf0ab5ed4b5f92e4796b66c55a52aba2f8b52d4f6722e5393148e96bd945354a7b5a774f1175393e62d7f53c8b91ea392f4b59cf223c9f45ca725d4648c8bd3d275fb2ca5a92584d5a78a492eab21d4d4a66293a772b) (br 139 (k 6 11 0x4795f4f0a7d2c8728d3e5b89757b2c8c8b9b769ea71ba53a964e53b4ce33130ae5798a4d52f2ad1b6e857d3d3349d294e6462dca92c54abf) (k 7 13 0x25eb3a76dd29f190ab1aecec18a7ac9628984792edd48cab97abc4396297adc4b555ada46b58529bb5b65c4b94b13a9893d24a5cc5134ae5e24652c9ede5855d55425eab93d048db4eb8a53495445292e8daa6ada674552ece1aa8718c4895258af529ab899cbd835c45894abda7a9abf))) (k 6 10 0x12744e2e55a46bf15f0f093c8cab5f8acafd670bf93a6b138b93187af49884cca7b3a57274390f246399361235b4b89d5294f272aa4e64687cc57eb7)))))
(br 137 (br 107 (br 106 (k 6 11 0x2acbb292acaf2224a19c8f24e5792d51730d7eb0d5430d172d6ab6916614a5ea24691e491559433707d16a89529425e9a224f6d18f455558319) (k 7 13 0x12d19597a2e8caecbf0974c53e8bb4c8d8e6b317e930cab9ac216a775cd616e9a25f863b05691ecbf374b38c825cbb8d91f5731c5ec9e5a29da6c31398ca6e9692d18f7325e47c64bf61a944596a2b76b45d3397917a99612151a24444d653e4cc3763699cbd172b659c9d86ab)) (br 97 (k 5 8 0x58ab4d129cd18974f98e53c7c91afc1e5555669ab489f47caf31cbf6e897434d515ac72fe4717) (k 7 15 0x1634747cc726e6396910d9b93a2bd8f3926e9fd549ccd49babeb4a669aa7f4558c5c588b0a6ea2ac62e26f1753cec2a9229885a9cc910aa48a8b1729c5098a4dabc46cd2a2afc8db1d629f053cfe8e9189f48e3e48ca763848a8b3f272aec8e2ed52469f826caf4ceb2168a134aaa4893fa2a6ab1246d58b91eab))) (br 107 (br 141 (br 139 (k 5 10 0x7b304dd152c32649f1465f90f2fd86a50a13d94a6e986ab17eaaa8297af4d5) (k 7 15 0x564bf60c53666a0a868fa5a14ec1b0652c316661cbc97cec184c529cd961a6428ccbb79524292e32d0263a94cba764ed4361aaca9ad69d8b52dd4354d3b5599629d86d52b6a7ace30d7e4ccb330e5ebd)) (k 7 15 0xb7a764ba7298b0cd51a65d9866590f59e768726e9a9176956f2a4bb99dd465a6e5d96e11718c8b99aa669897566770f61a8c1373361a7630e2e9505b9bb176990f55d865dafc58d6f2be76376669f8a91a75ecb59d94399b0e1f2f1863055b99817e4aadc93a9a5e9d8dd3053153d8733878d5658619967917695a1c9c2670f6196e599a6ba849986b32ed7e4ce5f1f)) (k 5 9 0xfa2fce62f4ab2dcc22fd5e2ad373126247cbf4ac9e21cbf564e6564c2c30b130d36579473b)))))
(br 106
(br 111
(br 139 (k 7 15 0x49d3b0ab43d725f96e5289b59ca314abf344af1465f95eb90beb76b89b344d72de77030a3274a55f9a25796263852a8c4494a9b5a8a32bcc72fe33130b3aa2a55f852a0f1f5a852a0f3b55aec13da2c1c4dddd6d58d3f23e9fcec1bd3644a0e9fc4d7241d6a4fd6e142b9107378ba9aa7f13257095fb4c20d72558265a6b9504aba690f5292e578a525d092e57ec3) (br 148 (k 6 13 0x4ecd34dc4ecab30e562cda699c3c59d5b51572599862ce7627aadced376b8b593e61a8e5bae48d2745ca66328f828e9796f3759d5b50eb2b935e1b03) (br 157 (k 6 10 0x464a14dc899870f49d212329bc7c5061f0313143d3789a5635d37938bb4dd314ae0e167b9a26d343d378fa0735) (br 160 (k 0 0 0x0) (br 163 (k 2 3 0x10f40d2f) (k 6 15 0x4acc317615f5fa1e93a99871340c2fd865b85cb0da687a6f1f2565de329b8bb186bf0aa9bd5924cc359a7f192565dcde262fca14664e55849c4cab4ccc387861c3c9bb36bda571347e072f))))))
(br 107
(br 148
(k 7 13 0x2968cb2d332fc5fc6d372b24996eb5a6a29f3b16661af51f8d93b46cbd2be662767959c8bcf461a2ea365c3c4fd1747e96b48b751d3b45e6e45e8232cc324c65adcada7b3b878a59467d0744d6d5855a4565274f94161a2e5bdd44c9868ba833d0975ca824cd163303)
(br 151
(br 131 (k 5 8 0x117296a4a3e9d8932fd762ed4755cccaa89eccca4aa6a3c253f8c899a4e1f13) (br 139 (k 5 8 0x13b2f4ad86b55c4c2bd1f52ab6a6982bb087a946d9d97ac3) (br 143 (k 0 0 0x0) (br 141 (k 6 11 0xabaa6a3a7ebaaca4feaa9ec64424d1428c25dcdc2f4a165d333796e284a6a82bd5585eaac8b898a1519870f) (br 137 (k 6 15 0x4c5354f4999862d4c3aa976bf059692a1a7aaaed455e7cc3599595dd69529829fc64458c355ab6216770f14643d569d97737) (k 5 10 0x15950632a6a1aa2a629ecec30d5b9d93d43509466e733))))))
(br 139 (br 141 (k 4 6 0xb4a6f3d27665c34bcad284d045fa6f21) (k 7 15 0x17f1f14b8f95e55cec52d6a6397e3053f8c85fa858134450b1cb5172af2129ca32bd4ed562d4ab2fd77130de224794244fe97395a56a4cd3b13b49d79b2d2cb88b9c4cfd772729da7f6923e9dc1e3228491a093349e1ecb17ea6848b2d1f52982c305cafe6a66444933895a56a1954d54ab52fe7249d39a09515153d226a597f3f0af52ddc9e98944a7f6917744e665167a9dc1c9eb063303)) (k 7 14 0x8fa5abe9f84fa7f4b9395f5084f987274fca4ccc54cc351d16d48b54cd3950d2d7e2a6a3a77319bc4c52e269bc0c2bca1989324c6764cd86a98899968196e9dc1d3193c3c27661c3e26baa6e4dd0f5fc7c344b54ec83284a9986bf2773789a3f21))))
(br 129
(br 105 (k 6 12 0x1074d427b2351d72438af26c6f8b93f4f04ba9b394a62ea09174ad1f9ad1426e2f3b23e2fc2fe6a8cc1e2e9dc4c43d7ec3) (br 88 (k 0 0 0x0) (br 101 (k 7 12 0x83c9c879871321f1f1765789fce487aaa51cd53d5c91f4d5864d53947cb54662627ea0cf48cdd56744e4f171594f50d4e57227a8cd3d6347d862b3354fd475050d15b5fce5672b2b1a7eb3a8e4d5418b8ea63535afcf64f2307d296a0a468a55cbf14191a44879385c94a57c3c87a3327ac843c9d635151329) (k 7 13 0x2ad1f0f44c89a7cb70971fc8727e1e304b95b90f1bc9757acc8ba6c87a3e44e2ed1246a0a2e9a91a4d57a1354f6b249e53231455b17a9710f949568ba95222c7235a55b2d44f646ada444b96aa55c9235354145da2bf))))
(br 105 (br 131 (k 7 12 0xcb84ab25795950e632147c2e59942549a3898a56abafc4c26e9e8c94f9a88b53ca697a55cccb59895d2ba9926255ad54f8981e5725fcd4cb29a55cc4a1a6f1984c8c17e65c253191d04a79194d49ed156d58d7248c28eaad966e95a473d14fa59772117d285723c91335898992ac6ca3ea7224951729b2ceaaa3ebf32e1317) (br 135 (k 7 11 0x559871327f3354c5b9872b196598ab5c93357987290c394d048fa5647ccb2ce533b098afc5bb2d229d834afccb848b31cd5e618399dd4755c51adc9eb262cf0239abc5e96e61afd73230f69d9122e53b30e464ee7f17) (k 7 13 0x9f15e4631ad64395661b1c48d7f3705fce53127f3591c7c6194f3b05720e729ea7695921515351724f90d5fa245117e9a048ae4a15789aa850d5fd34f629cb90bf3d8db471bc28572a2cd67e2c4c32ec32cb12d49150abc950959c8bb9aa428ca7abf1465084ace44a9cc36a14bb57ae64717))) (br 101 (br 139 (k 5 10 0x256bf21e6a506322ab334fe430927b3b2668ca7b450a15557e5aa462ab3d5153b48e3313) (k 7 15 0x5654f51c2ad4fafaa6a3c4d1f4ac49d564fa8f4b13355a8e5bc3c0b5aac2490a9657d3c57c4e6a15552d565ecd64e95a8e15599a125aafca6a8f132b2509732198a3253cafd74b51d5332ac99d367b231599393d1e6474121e95a3e1acacad28c9e54b44e473b)) (br 141 (k 2 2 0x48d13) (k 6 15 0x5f95e6884652a5fa4258956b334612a7c8c1a250aae472f45c91a2e4daec4dd3f43d4b559261323aa9a5ea4cab11e8795eb32fcd19185e90aab0ab9389e3990a95a4cbb978a71425797aab2ee2f13)))))))
(br 139
(br 97
(br 111
(br 110 (br 88 (k 5 8 0x17e4a9369d15e81a3e8f0f281206ab14b5de3f29) (k 7 15 0x19643a432925290c648f92b44d1f4ecee2d5262ae0623d5e990b52953259232294ab4c9845289d4c88f4a5212953511e8fa655a629a494a6a2bcb54c9c459652aaa9a8c9599a83bd65795c54d4d51923f294c9e42c91a2754a26b596245594b815e50d4c89ad65793c92b47d2123f4d848ad27cc52d4992363291)) (k 7 14 0xa0a65552c494afc8d0b96596257aac948ea46933190995c90f1265bafd622fd0f62d344ad0944d625483ba6484ca4aa95687ac57211a94aa42748142652b965884ca4996145fd358a97276818589446ba3e791528d153695f84eeb294aa286a7a9a8b14a5a14d6734b5a56a16254baebfa0893a6a4d6e6cb58d5340c6bced434ae1ea5))
(br 107
(br 96 (k 5 8 0x6391ea52f494a6a5ec3c3f8a58ca3452a6a5e8993a8feb51329491add) (br 110 (k 7 13 0x8ca52a52349510352881a963284a44710cb1a51f40c8b31d4a489e440a3e9aa52b5049acb2940d02c511f40d4a6293e5388dc0d2947d6a55a64558795388ca3e6b1772f11f131599e9e54a294714a8951f48f1dc8da9c9f11eab236b74c855a658ad9) (br 82 (k 7 13 0x13d57c8f2e6a7a7a4d9294f70a27aa92e6d2afad4a5aa6b182d8d33b364bd8d8a096b3d26e669384996b3d2f65e9ac3c8198e879564683c91d0f1445b2ca94a0c47aac8dc293d4a4a940cb2ce6d3192368991b26e0649a3ebf) (k 6 15 0x23eb4abeb50ab4ed7397abe3fd04bf25e4f8a7df45f698abaf9062f4a23c8bdb4869af6aa12ad92a51a11eaba08bd314a9878b92a57f4d))))
(br 129
(br 143 (k 4 7 0x2e5611bb351a69ad14a2c951919729) (br 137 (k 5 8 0x9f9cb74bf2d4265396e9b335296d32669ea765ea7319) (br 101 (br 147 (k 4 5 0x10f592466e94abf2ab3d) (br 167 (k 5 13 0xdd2d6deb09733554d1b5151926b3d15ba09559a9832529b39) (br 182 (k 3 4 0x5645667aa5272bd) (k 7 15 0x495350a55fef22f35b478bdaa961376ce62d649e925b386b316e7b32b6b991b48ece62ea46290f2becebfe7c4955bac90e5facf9526a2329f2aea58a735c3c5c9b268afcaface2c566525297a9ae044f94e5852559d555f8978795f77)))) (br 95 (k 5 13 0x4d49a8d1364c5acb02bbada9388d91f414d69f232ceaa91e62a5c48d6262d9d5e5559ab74a5) (k 6 15 0x8b52c87a9e4650f53f46374a5cba9c3754f7f2365d88db750f2ad4f8b10f374d35394c8d91b1578b14d4e5f0a5539ac34cab539dc3d9577307d6e89f6998a9b1bab7862a5e9f5b)))))
(k 6 11 0x1b2398c2c9adedd5dd691ec4ad7ea1ade4dc8c689233743b95f4d4c8af4eca3a471f5885fc8c6cb74554dd8f95f4d9a84652eb92fc4e52b91e1447d725fd357b13))))
(br 88
(k 6 15 0x57d1f2bda65f98b091a65395f4f2ec2851f21c912bda65d936b74ec172a12bab6ab3091434d142569732169976609395358b132466e8a6c253b5ec3c4ed6e89c0c5f93b425a65d98edf)
(br 94
(br 107
(br 151 (k 5 10 0x1193654114250d56b7aa650e6f3b0c14fe329bc4c558b4ae6ab4fd534cd4f94a831b) (br 137 (k 7 14 0x13f13254ad48d28441d771eca59aa4e9fafd3726a197359fb4cbeaaa5097e172d3284ac952bf4de6b4d24e9f97e69a6f0926e2fad3554424b92a55650cdc55952bfa68bf34e0e2fd4b392b29d96d5567e609515654a615434ed5949d2115350d3b9cc1ecb19) (br 95 (k 6 10 0x15b2d6278e74b0a5478a654e0e5ba6c2e53583a2c284a52a4894dc6c99aac2bcb9284da2e51b3d8509ed1b4489fa6aa0a74c746e0ed3) (br 144 (k 6 10 0x18e50d335a9428cb2c5dced370a1aaca1a5a6f1b2a64f889c984fa24be536ee29abbc7d5f2bcf6287394d51b15f338384d9264f9574b2869dce67ed3) (br 172 (k 5 9 0x2d4ab34c5a91a2d48d505968d9568783d89f2f8db3f26b4d26a99c1da687) (br 186 (k 4 6 0xa7a7484ad4ab15b94a3e928d340e6a87) (br 193 (k 5 8 0x40d334dd1b2eca7a7ed3133a5a1e8d86f2357627f0769a1c8c90727d3f69a1e5d) (k 7 13 0x65976b527eab23e9fa9ed30b5234a18193f69926297032ad1b133a5a82cb20e9fb4c4a40cbb2ac8cb2c9fb4c821075ae97032aca0b2c83b4d1bd6841e9699b4c99b2c8796b32d07a5c0d1bcfa1c55a36699032ac55b2c9fb4d1b43e441cd332ed5669884ad51943c83a7ed318ac2acaa0a72a6a4bad0d343e965d95665a668de7c65a668de450e5d))))))))
(br 129 (k 6 12 0x16ebf41d43acae53b0bf9f8a1554bf838a1a6a33130bf09f32a3287ac946266226b2bf5d567938bf57cb534c99a0e9fc6626cb226c1083a9ad3899469797ec5226d9) (br 135 (k 4 7 0x15a50a12bf28c43abd3b) (br 105 (br 137 (k 7 15 0x266fb395649d84c9a45517eb917f599cc8c26f65626733f05f9425ad9577235899c82fe73656448dac834adb3956589aac1c09f5098a5797e692ee6b4f6b2ae45c956734d09b97339566464de0ea6c2412f7d58d722849d2e5965695e14256ae49d5f9775958e224912653f352faac8639029bd94ab1ec9f566462b2a1ddca1d958983a7f19) (k 4 7 0x242c516543acae4baab2a58c746d7e4de4309)) (k 7 15 0x233134852f84a84a714256946a52bc95a36b92322d5414661221d754d889aca42275532ac8cb1e2647cab46572cb0c78995e5b976c109389a568d93949519505965596e578ab21caf5db14899568d899a7e5195663a370915f46542aac4d9662afc8d976d9)))))
(br 111 (k 5 9 0xc728295a6a9493235d4abb172998d747e764ee56d30b93da76c2ad2a692e35d4b03) (br 99 (k 4 7 0xb991a36294b95353595c1d27) (br 105 (k 6 11 0xa34f60f450aaacf415353583c253b40c6c94241d6a2548d6e93b40e6a2768db753294b5c25e5254d32b9) (k 7 14 0xaf24650666a51773517e90a348ca82504a521d6714ebf9395e18b294d5730314a5c95f0f2328f8a6d050730455a829ba1a4ea94994d67694853507a093e5052927cf33354c87485962762f93b26dba4f597411ba99282a29539e8cb26cbb99941514d951a42a54a6360995a94a46d0452943371595293f4f4a3948a34f6831909523cb9528b960c3c608c146e5252afe06d7)))))))
(br 137 (k 4 5 0x589358fb1c86afc63aba2fc9f0f) (br 129 (br 143 (k 6 12 0x97cd494ce497d1d4b2d2aeaaa5eae2a8a4a8c96f54e6b4f17aa6db45894a5e89d2048f9a9725ad4d54d3551e5331) (k 7 14 0xb332c598c5d3d3629f475dd5749c51a5caf6588f25e570f04f9e4876592b23c4a5479eb2e1eb727a26695d9c972dc21edecb926479735798ada11665936b759c87b19394b53526a94cf46466a9ed5494acf41938875349a97357262b2a5a9ea8257e6b27a7afc3168b5ec2b64ec590eab52d1b5f85edbb62d564593d65e36bfb38bf4785bd8e5625652cd699afe9f2f)) (k 5 6 0x26c6cafc9dc7c4797e8f93c2f57e47a3e6117e9da3e73))))))))
  · exact (br 92
(br 111
(br 106 (k 6 12 0x1ec9b2a240a6289246899312bc857f87fd462ebb22687a3ea3a52a70b8a9b4f0da91c4d27908a193721ac91253d59a893d6d44d5e481544899c85aae2a8d3c48d235949e530b) (br 100 (k 7 13 0x970db692d47d48ca51feb889b09797936439478194891e05398ca128127ea68c348ca7a4f1f2bc5c5ff039492513f48e0657ca6b20994a57191c7d474bd178c891c7caf84a44c099518b4d5f485a96722268fd9452df54da4a32a114e25b5924f7d14f4bdc61642e5e216af5252d949372570b2fe4618a4f9875f21d5954d4d17723898d349c94a4f0b4be3f21) (k 6 12 0x23e9692317314bb94b0c908d3142bb30c9d29d4aff1216196e559211c4c72854b0b10b7f96e12d94a730b2ed8630c792dd8a811fe859562472d4650f2427f9298593a972ad8699)))
(br 129
(k 7 15 0x4a45bb544956e8fc2c648d587858b251923f0f34d6e25243d62c953b0c61aec5a5556c9aa5a93f1624ece4b993648d259249559272c909cac4c95a55192ad65a9872923e94b6461a5252cc5a6ff16e6093122498c8d62528a8b0cff6a830e52b128592bf)
(br 133
(br 99 (k 6 10 0x9fa46b1294a11259089d295622652550b244a54a64ad4187395c453d65212767fca5624a549285215283ec849ca42b128592d3) (br 105 (k 7 15 0x44b24ab14eb114e516564e54932453ca66e4de7eb71265892b53c589923696677224ad538a4aa22a36f3549322ca794d3d79495455bc7c9f9668fa6e2268fc85aa4854aa4861a4a971dd672dd3714f90d64abace5ba6f496494d6c84bace3b96f1f2664ce9e9296b3712d5894ab394bfc29452879a6ac4589445898471102be9924f57d52a843552f719c8d5296a21229faa2b8d3c2bca79bd665317) (k 5 7 0x12d2c54916ad5252b4ab22cd3f9c859c8491a4b2458956d9)))
(br 127 (br 105 (br 100 (k 6 11 0x92a84910b530e7a4ed4d30e3e92a672156426d3d8fa67391622857662c242773d0bc58a6c898f93350cb62c48912e2787ac52d49d3b89d2455f29) (br 106 (k 6 11 0x15d98a664ce4284a2eb113b90a4689a2ebb2a29ea5aa493b90c7c5c4914c5464992a25b315892d579175093b21d36d9) (br 82 (br 178 (k 5 10 0x5c5b12675196981646fab4991204f329524998bb508f321) (k 6 15 0x1210933db7e484d22ed864865f296b5a11268fa5b95103892521e6437d0908e32949855e5299cc5514853a4b57771176a11714cc94d456d48531969795b4f24b479be942b1)) (k 7 14 0x485312acb71429698a4c53948559ca9a5272ac90b2d554ba2129caa3915548a566fa24d1f27a9cabadcb22792a29fae256d3faea72598f37d29ecaaf261a2e99cb6524ccc324260521beb2248d3f2ce5b2925aaad6494d442fe5250aaa96aa2d919194aaaa895590c26cab106d2b498cb5552856212f296191f5ba0426cb3559874d)))) (br 99 (k 7 15 0x16ac3246878bf94894cb6caa52468790f12d61ad652aca6417659ca53128850e469dca5393653196aaa0d98fc8d133c94212959c8cc344e1e25f2344d7eb11762ccc31771348e4244cbb13ac3588b350c4ea431348d42c9) (k 7 13 0x99a46bb0bb98c4c5d8a52745dc84912c6264a646c93045651326228aedaa44d23142bb25d62d912d1a6524b4ab43d6229cbb6a889c85255a45da4f290c0afb434ce52b4ab32d28e5d8948fb21204b18fce45d8fa4eb0248a87496489fcb5312fab4a5b2912d94a04255034d246878515fb55b2c3))) (k 6 10 0x30d7ed514a9c852ce450da533565926a9b3171628ca129994f29f2b4ce524253314e57ca6764a4812945f909143315bb56464fd2916244c24a54648ca52d58b8b8a5a6469b295a491d6519525930f)))))
(br 95
(br 127
(br 96
(br 148 (k 7 14 0x364c524ca7494b3266a5aec26a92b592a3e94e0fa58ea5bd65581295922a298ac58a50d0f49d1f67c0c6496252869144c92c4a52f869174c92c4a5148694c4a51d9a15349a314ad296924a8693264adb0d933cc59b903256fe3264b23) (br 108 (k 6 14 0x26653d34b112d5f6a24b6d25b4a7b2aaaae89bc4e8a81895a6c45610ab33d5f889622c6e21428da6cc4648a2d0b126245146aca47e9b49) (k 7 13 0x9acf31433d47bcaca4453119ead5894e8f98a791891a5aa589555754d2bb3123f692caa8abaa2aab8988a42890c529ccf31e22a08bb33ca76a95152d242ed1348d9ea928e594b1a2aaaae8cfa68bb29ccf2c6424b6c214d99a3ebb296a1a06a72066d8a752b3e920a599aec52b3c46ac682c9)))
(br 100
(br 145 (k 6 11 0xc8b43290c394e04628fa4e8914965252dc56918a58c242ed6d4965a4dd25579254cccf81d04a09b289a8444e5a4cd3744d5e4cd4321) (br 103 (k 5 8 0x4dd415d88b6dccc6d9474307b5d8ce5192e87c4c4a6222dd622de8303) (br 89 (k 5 8 0x4ac92ca4485125291154942bb0ea6a8da44942b107b27c874890358912c5) (br 180 (k 6 12 0x362a71f5952574f23f174950912b4b5b2a68f66283da5f1330e3e1f6524a54b1104b95e5dc4ca353a12929872118a5da0741) (br 166 (k 7 12 0x266bb14e41b6d0322f1314ac313d4ceaa879119ba834f0a76da3e518a717c7b2a48d61976506064f6264b1032bcab488f21851a2ec4d184c55088d3d891565451a5126526e44e92ac8a556509526c2c8ae2273816457158509508999468929c8b30e2383) (k 6 13 0x45c28f4b47e26c3063b8abe8bb6cbb0c394abe6a96f03222485123e942156891f4a1124d5062ce9ec8fbb890cb54b2850f10353a2777d78309061ecd553a2e890a1c19f7424e53d4252150726a5))))))
(br 108
(br 106 (k 6 9 0x1059113e53a2e43a449899f1109f98a466798429d2e4aca344e6291a8444d0367a4614f2d28662b1) (br 88 (k 7 14 0x42494d65732f25b6c242434ab4521a8820d32d5548d4a8692cb3cbe84acf55110461a9f2dac841a6e4aa4469095c8d665284c8c5fd91565114688d96875039aca528d4a83a26e8d1486a209b9253911452d2c94331) (k 7 14 0x224950425b8726454928a8409a5495a8d4b45d488820ad2a51b315c4a24c48f1445d2b4c24b569059135228da884695256b6a4192b3134ca436cc3206b74b8d336c4faba9794eab20669adc96b0e6230c4b9129d2d2c5a68a925481ab59f11)))
(br 84 (k 6 12 0x4c46196711174919a4871315a4892ce22ab262a0a22b10b358c249982ae8687a3f032ec98c8c9894b339485057661ccc93c0c81c4e2255d4947e12cf) (br 80 (k 6 10 0x8fa94b714e88b6c8fb1c9892e5a512c508929cdb52a344994ed50a5225112cc88cc672b112314f65588db31d4a2969b09) (br 88 (br 132 (k 6 11 0x5e4894c413722b68824492653d94a588b52e4649936559b757123699864a56667c7c919419894aaf) (br 148 (k 7 15 0xab2cc5ab2250c88cce624c5662d737267911345f1164d9765792681a3f259191f2668b96b3768c4ae44349345fbbb4c4b96698895495a6c31a6c716a2d48195e49a9f4198966db059a628b26e46559766d931999274cd1f50d7f2872529e06cf) (k 7 12 0x14a296f3112429ed6488ab269067de642aca467915990d04ac912266a3ddc89a06cf112b388ce45a86a51c821e8a2a095a19f5119f3d227472c92d40c9356511164f251c28f2d9294e2891a5ad64678ea438a2d54493d28f1162428b5496dc67331))) (k 6 12 0xdb12d948b244931224d2c5294d518a15ea50639447952d95590b531ccf52d3512112a52e890a62a5564ad2451a12298a25ab09)))))))
(br 111
(k 7 13 0x355314844a586629b66a8b5274a512961a82c588a421b655c463291069594b7234a52ac89a62d588a4229612a12464f4bb4a4a2a6f338b892b0c88987238f91f4a60636c8f97699c442ecc5509224bd3f88a671723e5dab29ea432389b24819111234a46b276231f618bb25489528bb5589d29d6ea9)
(br 129 (br 148 (k 7 12 0x4bca7059a451197a4614eab2c34b26e7f5918226653cdd0fa685aab3371339bd353d9186529ca5678b15cc6da234947ca761c9c069449265d94ac1137399374d95e58c732be5e93ac458a5ed96d923297114fd276185396244952a530d9f31) (k 7 12 0x5295ec15653919e52cc415eb133ca529ac398c8c6a8c367d045393124ec148e6614d9994f2744db24ce5e2a4b127ea793997b6586365a6162c3a896722d654cc93a66a514a589b33154497a869ca6299abe57d33938ab545339fc4c4cd6f5494158b0d9f11)) (br 109 (br 137 (k 7 13 0x12d28662b1127589aa6299f0930461a12989aad9212c92661ecd5193095086aa45b228e99a7a92c2539588a3ac4c533c9eb66625353160cbca399e998c99e8a132672a89233248907358b3d69355b260c5c988a730d17169a2aaad9b2861a9e9bb66de1a76f5959e0bbdb4b9dae9aabacb374bca2a42a6d7ca7af32d9998729d4f2569ba73174cc9bb1c69b3ea311) (br 141 (k 6 12 0x98a669129493864b64c54cd3d97c2496a664f53397b0c849874712333e1298987410629ab6514a46992a1848a6a7b0933d696c98317053b64cf9392f4cd8711) (br 139 (k 7 12 0x286399a6b9929b1963495914dd6d91a66acabc2c4c9ac96533d33888a1dfca79493350e73270a51a573489266484aac5b22c4c916248a54a7578a692a53936b11a44aa94c950c2412a53c255e9ca5a8ca2248d4d5a5b229592c3) (k 6 13 0x2ded94f4cf233331339396961853666d955d492bd2b9894f2ae49d2d3384ca499a52c5a6ea7aa74710994d04508af2152d28430daa2c652d93052a2152d24ec1212d941850c24c392adb23)))) (br 99 (k 3 7 0x23eb188a42849b313) (k 7 15 0x1b32f48c2673956562355b284c5c2c62290a12444d56cb0c2ee2248db2cf06ca3f092bd136a843b2e5ba2eb1619094c4c11095895221293a264dac4d56c98264c8c84987410d924d8693c5c93a46a98a92c58669ca59f0f))))))
(br 98
(br 111
(br 100 (br 132 (k 4 7 0x5794e5ba449197689aa48fa644952191a7ea1) (k 7 13 0xba51a430b2528fc8d1724694c0c25f4f85a4681d6499a961ec8933d469184d8e32925f11818cf10e48a9db64449ba8685abda62b22aa25235dbfc4fccf85a4629db727286247114b5039592f4f45d1324e91e48a8d218f840a5c93a3e7b4db0c4fd22a69374fca793644d14a2adb2d2da5a42da2d2622ac902204a10d2a2adb119c9595c4cf36d4d1125ab0248c449ec8e4313)) (k 7 15 0x1515654550448cd330e521a6f226eb55069247e320f65072a5e5491dc9bac83d966db30cb748ad481c6428d86438a74ae26974c91326c5a93eff244af44c445256a4ca6e222c391a8287a7298888a632d4dd231e50f6788fa0687b0e32a903fe624897653b6ca4ade22223132da88bfd328ca848c857a3f231a53734e522ae6da4433eca50aaea4a668309))
(br 109
(br 100 (br 103 (k 5 10 0x2222d8be818d2ff49c8707321c695a93b130ee3492709) (br 139 (k 6 13 0xff05d9ea163fc870d924e9693b0d13ad856d4e47a26c3c98b14bd0bc28b14bd13a6a5c7fa2430d2f23) (k 7 15 0x4d8d961d5721d664fc2459b0c91c4c222b528455ddc95e8489e4c84a53854b89b2649d21cc323ca12ec1dd133652eabad92b2acc3206b5a6821eae7716c5dc4566ff13712eb321dfe4fa472704da5dfe30c55424f6176ff5989ea56ff44c8726e6e09d61bfd0346d1342453d1993a465ea7))) (br 136 (k 7 14 0x63d3c67c9d331376394e42cb344c9f29d179399e98a1c6786f1fccf23e2e29f2733e162dd4f81a6c4acb329d1b93a2649c8f44e2e911394a423d2f23464b534e2ec30abbe8a730ed2132aba085450b4ca5297968a5a44c1067cdeb248a64691332d0d3415a84ba6531225895254223c8bc4d372cda6ff) (br 88 (k 7 14 0xbcb12ff04f94e911046993859a5b591829108f679122d582697f8b543cb348c6961ca513026ceacaad479506b2285121414dd5c489873b48c4d98653c0e53310ff49eb224ca14d9862dd222375998c8461ce443e823c9655649cdf4b50e2d4a63419d8851a42d4ee9bab8bca5c5aa2463a4e8da27312cd26121b2afb234c54309) (k 7 15 0x9cb6521048c5d038ca7224691545b3591233fc9199f1784884a1e48986998ca6206915545654914cbfd3160d041238ba0687b0c9b4ec3dbfc3acc5b244a4249c27cb393a2e9106ca64aa488b534bfc24f0f34a4650e062ecc5820d2892442461e9921eafc9c4cc8c67c5e1329))))
(br 105 (br 100 (k 7 13 0x551a5595148bb0c912222be16539234459e4b467ce5594262f1322667c0c1cd03578cf8498689c3c1852e388af26c9f09733ac41dcd94ba8d220ee8f8d281ac4ab3c890ac4ab2ed0226f334951744821cf6248a633a6c9f2ba3ca8d6a105451a48f244a34e92545c91c2542ff) (k 7 14 0x8b98e8fc4c24481948a136493888890b545eb3110974185aa6eb62d66e8f8a0c946f59ca425eb60d7234c66e4c50648d778f843a144dc7d670958bfc4e5621377fac4ab949b30b23e14eaca63291a53958a3245e121a48bc454d6cb0c4bc4496b1150498ce43fd4f4bcd226eff45d03ac91140e632913742d2f48d1b44d39aca632126687a5e918ff8fa2e8da270958a32cf)) (br 99 (k 6 12 0x1831326caf09b5a826511a0a5b2b55895cb4b55997616b115345096ab1899211a55924260ca44cd0459656a78be8592d21493599098fa26b191bfc4253158a2e06ccad5653966ff45e530f) (br 93 (k 4 6 0x54a126c881a5d2364bfc246ff649530b) (br 127 (br 97 (k 7 14 0x5c42d66234981655594c5622c50212d58a5c59c3c5892ab54888fac53329133210d2c095e8f90f2aca0abcb547d6243d4947d33090ab4ca1e21e51a6b64549621529796828d3254aae82204992a5691594c953415ac444194347d132076929689a075b3d84855e969b288cac589474340c90a23134b85194e911c47520451ac4da4a492c2496d052191881a1e9761c4ca9c90c9c488ca4cadd66c9) (k 6 12 0x9b23d1f1659ba86ab19243cc928d62324b588acc2c3591546994a922d541326222ad825a52d48e430b099b24c1908b53249788a6287c4c2c4c9949821591165ab198889a9f2d5a62303)) (k 7 15 0x26e3249748e4e9b16a55a4212e38ac44da04388ce51a249d6491f29cb32ad522d4ab60abc5052191952c319229c64acd5e0b1175664db25192d56e324b548d198f896a9d1948d1f2cc2ce2255a32c367c0c18653aacb548ca2a5ac988a922c6424454960825cb5889114ed5952592cf81c4c0a357b2529a0987170c9918a0c254930458cc51911f91a0729679434de2f0f)))))))
(br 83
(br 86 (br 111 (k 0 0 0x0) (k 7 15 0x878ab2d50f89a362ad19445452648d2228c912a52c6062acb585b3cbb058aaca330cbb7f8ab25cb1304b585b1c5798e5b98615e6796f114a5b230cab58922db1590a526cc30e6233922248a2431cdb47d0f5290310629234595649161ca489a1f3158a3244e1211b112bcbb2ddb2d3)) (br 111 (k 3 4 0x284b5244a9) (br 109 (k 7 12 0x30c97a232733c4e529484b193867b268a325870b22248a6242a1267888b2488cb53719296a6e9c96290c2e4f13121504610973eb02a2c459212e51b25220b63f9225192ec94c4b550850d056984962ff) (br 105 (k 6 8 0xb140cd92129895f2912f849425793189b5425ecf8992257a3f110cf648a15289da26a55890e325292dd2211248b2415c636494a43a855f0b) (br 129 (k 5 10 0x29e8fcbd5944cb1141648a530d62cf30488b64bb) (k 6 15 0x4855e52b24b12a44cd13648c92a56a5588f91195a8657e76c90a164aac4f51f95cb4b51114859228d2f96c4d8e5b8a55d890a2658b24174b164a5c96aad86ff12b58a526196e282989632f4a59f0f))))))
(br 80
(br 89 (br 111 (k 3 4 0x1b663aed1f) (k 7 15 0x8592f1f2dc24ec9192d9354b534e164e96edb0d9504b1275b70f40c15e4b9470b6493a425111923c9122cb3b60cab21e12b108b4cd92a09628896b0b275a624f0b60bfc2652726f136d8329133714d9bb4c9b932af0b16da5d277faec2429ca4b094c4495a65aa5a91c7c425633d27444d9288909324a558aedfe8d892c4caf12f4f68225ec92c64a5abfe163fe1ec7)) (k 6 15 0x7fa164256215e9892e5bc44a5464b16daecb511f275fe879116d8b185b1c69b7cd91112eca56d9b2c1))
(br 77
(br 86
(br 111 (k 0 0 0x0) (br 105 (br 108 (k 3 4 0x19e6dac511) (br 88 (br 79 (k 2 2 0x1b6cf) (k 6 15 0x30cd2378ce0c2848decf30cee49bfcdb46d0347c678f294a131719e61a2e47e130f1234451b67a128fa2e97)) (k 0 0 0x0))) (br 99 (k 5 10 0x2ad19679771110b948348eecf47d4a888fec142494a22d9) (k 7 15 0x2cca39198628cb30b19192ebb30dfe888c32ee2e45e3648d0f898d92646ca3458a226c952971826c932ab85b3d0321e51894a22cf10646a4c1e53194ac582444812355e598b12bc9348899a4ac123467ac4b36c9325a96e2c586db))))
(br 111 (k 1 1 0x91) (br 129 (k 3 6 0xff0c97f9b28fb4cbb) (br 109 (k 6 11 0xcf4ec6493a52962324c12c4c394861ca69a24ccf276822c49d33e470f03d8ceaf9399f0b1a64c99e61893c2c52b3c96a7688912b16490b24d82ff) (k 7 15 0x89962c90889470b2471f25aa0a22bb648c95052960b1c1dd1b44d6224a90c2c90ccd270af7fc8c9ea431f46c9b9377fc4d921fc6cb1c58a7a90c6d1355a32cf084ad2a8a62a0c8c91a6e99ca59f0f05287144512c9274888978f8b61e4eeb1245fe8d8d92c458bfe1ed3)))))
(br 89
(br 111
(k 5 12 0xa544a7a5da3e4a93a2655b0914b112123e95e47d2961976a90932dc9761a3e91)
(br 109
(br 127 (k 6 11 0x699aa5d94a61ac4910b58592d5db045d8b169c2437860abc5b253115d857a5c34d33ab8d3bb9dc48a833749e1624e9923cab28d9e4dd5712238cb51122562c9) (k 7 15 0x649a6d94cc9e96a99c9c265296491234c85488916c98214fafb2448a572d48e4f0b1a95f52549e173715749e122233748d2f49e2624e52b24d92c616cf19e294d385adc64842522c0ac260912c96c8d96a9514c5622c4c930422592d9a68b127458b3e82324c1192d9918cf2dcd3244d91272bc21eb6bfc2522a0b242dd4ab115e58b0491a56a796ec390e93b0e530f))
(br 105
(br 108 (k 3 6 0x649aa87c4c64abd09) (br 132 (k 6 14 0xa5354ad04ba1442a94877f92f6784d5964612e5590eff1ccee11abea6eaa94aff8fac45291f58b2415a4aac45aa25fe9146c6492313) (br 88 (br 137 (k 4 9 0x27264bfd2f47d0f53c325fe97a1e67ccd25) (br 72 (k 5 11 0x5053322c799491290992ff079225fe8dcc4325ff0f) (br 152 (k 5 12 0xee42ab25651ac8a068889eca5115668296bfd1b0f2449ab0f) (k 6 15 0x94a2216ab487226b228299ca482224c944444a154aff14b1f46c12e5ba2c6f295fe43a4aa7c0c4a54b0f22345)))) (k 6 13 0xff2dc28d1a235215790e4448fa372144885a66ff46c9790ea5c0d1f2dd0f488af18e43bfd1b25ea5c0d0f5282bca58597667a47211c499c449189b2519))))
(br 129 (br 93 (k 4 7 0x2c2a0962c91628d1124cad519) (k 7 15 0xc105b926958d70b2572916f1f9790e89b247fa2238ac49d088a632f4f4b143d195bb64a7a3e89897a27114c455a1e64ac64e3250f19257d6a37a1e87466ee16289a622c6226ca33773b8a54c4b1192ffab858bfc8896256a956ecf)) (br 135 (k 6 13 0x2120b19d92657cad239493ac710958a620ad84986b1264a9162d9326464253b48caf50c64cde82325097f855eb68fc8d372ea97cce52cf) (br 103 (br 140 (k 0 0 0x0) (br 137 (k 5 7 0x2c4d90d94f64e63a6ec91568895231c874dd92ff) (br 141 (k 3 6 0x14a6196311364c9) (k 7 15 0xab88a724852d4de76a7a4e2ad0aa536450559484a3649526cabc549b2c316a48cab8492d2ad115489eca551505214c5571dc94a7290cb5111273998e61aad621773b4fd2754d432433325a57c8d92ff05794a3ec2d92968a8bfe471f)))) (k 7 15 0x4fd33859dcb749e5eac85bc2e42898d613562c90a0c2d1f6084452185aca9ea3e94cb412696d64a5948a59089da832998c8d6209358932578b18fc8c58d06122469ea244695e52946222894cc2c2e89a1342f1dd1a5295644ac592c7098a132325d6216d1113592bb)))))))
(br 111 (k 4 5 0x19ec325244d3248c249899e5d932a9) (br 105 (br 108 (k 5 11 0x2bcb72445115e2acc722eb5a66cf89c44177174959e639168788ba6698c4d1f1a5fe84922b1) (k 7 15 0xb702dcd252cdc4a54a34a7288c7dfea289bbfd2b9891722d2b47d2208d4b65288c7d2b619111e423ea8c5d3330e22b8ce53189ac51909da5e91a368bcdc4a5fe67a2f1f4ad621568bca4b144867ac62709)) (br 109 (k 7 15 0x3fcc32445295e2ad0f2edfe2350f465868f1065d85197652b3c9f2dd62488b72c5b2236cf2ecd9122b120d822bd8e17667bfcaf47cdc4a5824ca164e9b25889491a85b056a5b858bfcb7294af5d8b161cac2a24ead4b121658b1cc388a6248825d232ae22c743cb109748cab8889748d62bb6c82ad236cb32b4a93112958313) (k 7 14 0x20625a5abfd23a1891d0e2e8d87f98657d0e168792948d6544454a12b546494c3e3e0b1305b2ab1b28895e9daec52a4e182ff4ed2755c2d1b43e6e2fb115948123491ac4a50c155a465abfd0343e26cf18644d5644c83246bb30d410acac5099195b49488a0e56364c1264a548e26ab1114c982b57f8ff44cb730e1ec7)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, true), (109, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, false), (101, false), (107, false), (131, false), (110, false), (134, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1.main
