import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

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
    ClosedState 115 238 (0x140042000000000000000000000000000, 0x3ffb0000000000000000000000000000) ∧
    ClosedState 115 238 (0x40044000000000000000000000000000, 0x93ffb0920000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 107
(br 131
(br 133 (k 3 5 0x28292cb489242dd) (br 139 (k 6 10 0x17350c912f49da7292a6a2ad1b410c75298a548cb31cc5a0855a26c740d7a4ed036ac64a5976356068dafc2ecc79a9024ee5e8da42dd) (k 7 14 0x43c8c9baa6d3cb2ae2a6ac2a2cb5394c55d2260aba598e8ca2613b495353187af48cb5612297194b545a7cbc97a6284ab325149a5afa87a4a2ac67976a7c6c28d96b2a9f0f4c52f4b455a325091a2aca15ec96774105ead6a5c3cdd5065ea79414e65aab9099085e91aa94e53b564993064b35)))
(br 133
(br 110 (k 7 13 0x109435414442ecc79aa6e97c5c28682a494a9b899296664be231b1494cb12288a53a8d2b8a829aa232d0c333cb32dc9d4c8bb6292d24ccf12e52b2c40aecb354912224a9515832911248a5a5098a60a6b21) (br 135 (k 7 13 0x528f6b714ab3166cb0832354a2949d26d2e59b0cc72844c899104695494225d5e4bd1b31d4a59b0488a6a94b549ba6aaa81dd2f4fa0a5a53c8928877224b6155095b4ca999354b52550896a4b816542d1549124b0946af425292a5a97a5d52509296096ec5) (k 7 14 0x27aa7a8f1b4942ce369aa5e2f64a898a7c5d1b4949ec4d423042f64a88a5297a2697328732cd1324a89a84de24aa13c89b062d3e3692a5297565134191323692a26a146cdc3b88d9dc9b4f542505350d2b6af5694e529328a1379293c8974dd0617a9c994a517a60d847726d1b2d)))
(br 129
(br 148 (k 6 12 0x4ed824fd37418de4bc648ca3686cb4549826292e354c1314f21126792ed1ae69baa4b72bcdf0f0c345d4a388f2244a9295316093345d12bf) (br 154 (k 6 14 0x43d471455861e2866e27561515376e835b12ae9868f14d6b2dd7f1725c89a1f31352bc8d2c4a929ca272d262aca7325) (br 139 (k 6 14 0x9fb556116e5195e5d959575555353d6098a2b69eb04c51ae1e14abb315ba2ba8f2dd7f37232aaa8aa68dd9ca7a17ea517edda0ccca0a7a5fc6d25) (br 160 (br 163 (k 0 0 0x0) (k 6 15 0xdd0bb4fc9f33cb730e373b4e5330bd9f9ba9dcb50d25a9b93a999aa52c3c3da766e99f191524e94325)) (br 163 (k 4 10 0x52e36a2c65371aaa2ccc8da6f2d4c49bc4d0d) (k 7 15 0x2050d2375905494a50d3d574de364ea629caf44de36d50609bb3313f53965a7a66a2cde3258499cdd0d15345969454349dcde624c5371655e69f2d8dc452502a73322ca75e66eaaa1f3188854932bca73119693b276a797f374fe374d))))))
(br 137
(br 139 (k 6 15 0x2eccf3149ea845cd1199ad233cbb9bafc63855942bd24499294c52a67ebb8b8a953f565112a6d2294a96099f1921a56463ac69fd954a4ccc34c8cf2fcc314252b1cbb9aa22dd) (br 136 (k 5 10 0x63dac27cd513f779bccc99a32a757426f1b53a62ae9374b4dd99cfc638dd9994e4bcbc6e97ec3) (br 154 (k 5 9 0x13325cbb31d3f0c397b74849862fcbd30cc1998c34ed3f98c3cb997eb0a7f2d2bb37) (br 163 (k 4 6 0x61a6719186dd4dcb293f4ccc38ca6f3b) (br 166 (k 5 10 0x25b0f59d3f4dc8d9764e66653861692bd2fcd55a4dd84a6f2f) (br 106 (k 4 8 0x98c3d371862733330d098c93d87a6f2f) (k 6 15 0x97a1ec329d791372672f5298262d649b85fb0c96a733309987942468beae34957d6354d658ca86a8a7298c265ebd)))))))
(br 135
(br 157
(br 97 (k 6 11 0x4e9476f0c24d9326293a5e9674b14a4d97a4e9669757446d3517ab2ca5824e83ca748d5287f60c934b966a9) (k 7 15 0x14a4d89d244a15592ebd28cdd12e26289294975eaa4ae97a32c5324d524babc5eb3c24485285811844192aa9528a92849d6e8a967adc374975493a508a95197a375315bb1446d52c9a96b78a324c9bd4e9e236a964d6fc3a2e99b045eaa66a89d29511284bd35682304d52f45ed04974cabab3))
(br 154 (k 6 13 0xa7a7f2d4bd5d49465ae6519266197d37652989735553797a4b4b1ba518a4d150953d295493f3086eaa4e6294892cd3f42a96374b3aea4b33) (br 136 (k 6 10 0x131504a7cb433ec651967374fc61cbc9ba929fa824fe5a9788b98d6ca2a92a095d5067e9ba5f530815bd7a509326e98a608a4adac12629ba5255acc97a255333) (br 139 (k 6 13 0x8caaaa8a8b2f53c56d1953e52a2cfc65d0497a973d1425791914d415ecdc5e95260c94b9a4a9497a27b295053f65c6c2a485675964a6e733) (br 160 (k 6 13 0x2f467966a92dec9a96a5165adac29ec24ada4b4510dab95e65a933111b54d2e28a634f04e8d76f33d5b59946b5986b18b1986bf19519a585dd4aacd26672f) (br 166 (k 5 9 0x14f4fc5ed2ca5a135b2926accc515094997b530a131cd513356d53a48a198af6124b5872f) (br 148 (k 6 12 0x27aa49a4571ecd54dd2f1961223da4ecaab92f1ee9214a3d195195ed2c5253f659315257a9699b5cca3a7c6c53d492f52d61a5e6accc29f730f74955d2629e691365a464654b57b53) (k 5 15 0xd52646f1f416649aa6ad9192648dacae349545315e9ab0914b498d6c31514b57a6accd25))))))))
(br 139 (br 110 (k 6 12 0x27e8ddcd4b4ec46d4288a7656d395799d6051146d4b39d8c9f8c72ee969da4c0a153a94af6399e244a12a58a285115d98343176c3050adcc53042968246b2cc3b9b3a2862225ea2a1aaf4fe7733) (br 95 (k 5 9 0x64c49abc8b0e641b1cbb0e65dd2c15252af4a1b1c6c9f94a2a46aa24a5306e688cccc3) (k 7 14 0x9ea942246f23ca5459461bd8e56ca55d98a3159e27b2f142af23c296c33f26c579766598acfa0aac9d8a15191bc18a1b98a626d73586862e6a139a66304cf3793b3c8bd4eccf0bb44ae69e86f4da85062dcc133d1b371394f54a54982c38a5306ee6795d9f851976a55dc65942c117acf17b3fa58294a967982bb0af529836325eb799f4b28b3f9d850af4c517aa52249b9aa94b066719))) (br 136 (k 7 15 0x514b7d255330d330bb98ec130a26a5d3133e5a304cf8c8cfa08a12fdbb4f06090a4ba632d133bbc645094e5fb769f672822a44bdbc54aee5a112a16ed5cb0a9e4ee32b4931aa9ba1bb335fcfc314d52f5955396b4caf2586825f8b7a8d796cd63a78a929e5faee6737) (br 148 (k 7 14 0x2765ecfd2f0d253eca53d473b94f4fd471946f2ad7a19f4f4fd97191199fa8ea7d0557141574a08f76555cd25054755cee3145993f5594aa9224c165b74a08ee224915eafc19e26a5c5e94abf13260b769e0b29726661afcab374c752e8e28699d3d4558eaf2d) (br 160 (k 7 14 0x1492d6aca4aa2c642dd52628cb16cb75297b6123216e4f4fdba67d3ca7ab3570b34359e4fa9f3704cee771665425ed7a5557b53e76aba5a232bb51f1e17a5f99e5dacc52d972eee6832e6d1a8cc329aabab2bfcce9225a34a648186863d255510699aaabf4667f2f) (br 163 (k 4 6 0xa7a12a3296c34cc53e86b1a6629f19375873b) (k 7 15 0x53d574dcc32d2c4a5a4cd89a4a632f15597aaea1a7e9baba908a7cbe5a2874f55d3f14626566ca9872f52d9453d5729e61a6684a632f5ed4c97a7a4254f485434cd3d4fd458c97e9bb5418229ccf6ad6f4cd7b2f1459dcfe3253ca7cbe6e2f4c15fd642d34f96aaaa595653e6e9f8529554cb74a4cb484d2caccde5f4d)))))))))))
(br 97
(br 111
(k 7 13 0x11345c95a270f464898a2c5c81a6252ca562227312953a295aa2c49d6288bca4a512f8195e52a7552bf083235414094d54c50d2e3eca5312955226252aa4a32fc914e85052e3daa51962b2c2c53587a269694a4ca32ad0934ed7761d5722296ade1eb3)
(br 135
(br 95 (br 108 (k 5 9 0x4392e256975b95e59a744b9664d95ebd09726d7a3a92a3cb1425d3aa9) (br 84 (k 6 11 0x8dcc494a37232744c45edbdd3136c5a27bf22691e5cae5b509554c54c513a392f0ad1b32cb71ecfe972628d93a2747335a948895eb3) (br 60 (k 5 7 0xb3294d52b4c50e69491e2c329819298891b4a65ab1) (k 7 15 0x98da5810c41893a36ca4949243915f0901cd7a43d64b240c9332c4916691df5414b465948bd32caf849298ca4484a32612aa0ecbca3c9db48625a431d889d24a12213232526d1ec9717a4a8eaa510edd489a494a128c84eaeebc8926914194cc5134256271)))) (br 101 (br 91 (k 5 8 0x3c8faa5116aeb744eab44895a25e22c52362346525d034e98ad90889f52e52966a9) (k 7 15 0x14aa94fd5c7f0a916c571953e6e8ff4711a2b8deababc40c69365195291a51966488b30ca52ca42ce52b29024a69a5291a751313a94a3f5484c509948ba88aa494a8d8a252a91445d4448d2958214a8326c8f244c12cd7a9710d0d94ba326e91a8f52881354bd3149d5195528e859f4c55495a304a9374ad1ad5f17)) (br 89 (k 6 13 0x2268f2bc9ea26182bd3647f60d0b24e568c936970489828f2bece89a1c9589720c6f6c839cccb623e5ab7) (k 7 14 0x20cad252b49033cadaac86140d823d9491e4bd9894a29449ab44cd329d05e48aaeb16ea3c2c4b74b899374a32f4b12b44c55b6747b145b93e528975894f21cb731d5a374518ce972dc9f6286ca06b721c7f2065bdab1fd8a9717a6cb1efe5bd5d40ca3a5c7f31c9fb9a6c40d4a6088f5888f21cc75698b13))))
(br 139 (br 95 (br 108 (k 5 8 0x8dc8c974eaf45e8f6a70974e8f653adca2a36a9) (k 7 15 0x23c2ca750d46c290e5090da374eb290b75298a5e8738495d40c925f4aea0741196528ca448c98421aa52b4c5444bd4d6b2196528c8c528aa0a3c35a75551bb1b435626921260595504a542652489c42752946d624a95a206b1629aa529e42747318b2946d2e4a51b44e46236591ad4aa9)) (br 105 (k 4 8 0x5897c589766396edd12e2fb14ad1ba5e95aaf) (br 110 (br 87 (k 5 8 0x9789a8695881a74ad53a6450c9747a5653ac491a062d92e91) (br 99 (k 2 2 0x444c1) (k 6 15 0x55c8f15d031fc9322647ac499314c126c9d13a47aec4bd5723d2e99a0623d3a3f976a72564d94e9d996b7))) (k 6 12 0x46cb71474652f4f21c4654a6a97a6c93a5ba3c54a0635a668cabc246836395ead0bb4b8426522ee1a8da5d1991b1431d034b906a7)))) (k 7 14 0x11348d0304ba3d0d1229d89a52dd46496888a5c4bacd2b8da4681adc8982d297306331318230626dd9786ea8f1326c979184c95a60b74d385b1c88a4a2b23ca5284a5cb7b262f52e53e9681a448b26252966a9166d98d92d51d3d53d335fc22d33b3aee3b94d4cd6e4bc0e46ad846d2e81ac46112e912a68daa626bf))))
(br 137
(br 154
(br 99
(br 110 (k 5 8 0x116a52b256b042b5425949f4bd5e2b6e696a2299) (br 83 (k 4 6 0xcf26c7d1423ca5a5597ea5) (br 101 (k 4 6 0x22f2325691a7ea3c3d2d) (br 95 (k 4 7 0x12343d374b48bab284d5448d5584cc49baaadf) (br 77 (k 4 9 0x304852b5326a8ea43d2d52869295314257aa1) (k 7 15 0x1434c436516ae8696f456e5456d1487295324dc83c8d558b93721dbe0ca9ea655534cdf84a8417649a643a9ab49425427d083ad645e5e6fa84e6438ad3ea0c3c827e0e97c8c5897a88d5484c3c6ca6288a933750a24265493654230298a124394aa12bc42543651e646aa89922c7d37e5a0d6ad8786793e88ab5a68f))))))
(br 85 (k 7 15 0x53a8e9bafc26cb34c94e84b3c246c13649b354d32f55e2bd3f4cd236589b32d9e538dd48c426baa3d557f1705fc5d314b6062126eafd374b67e2eccf69c1cac95512eb3284cb8497765d4759e66266bf459330f) (br 106 (k 6 13 0x2aa554650eb5237d39509074c516be8a1143554c6e64853f9bafc41d3f4c57e5d93759b4c4fa5e83c8c599824ccdf5f9970f) (br 78 (k 6 14 0xa72a4b3469264f9ba568792a52b245095888f524b352afc5495a23542589234caec4b88f2149bcbc84ddcb154d7e5994ebd2a62ccad2f61e1f48b6ea46cb) (br 71 (br 155 (k 5 8 0x1074ac8799e5fd3c2be46988fb5d1ba4d8bb51d7e67c5c6999ea7176679a6df) (br 169 (k 3 4 0x2fd092ec96a1edf) (k 7 15 0x51d511d4dd34c53a56579be5fa6697cb42f4cf32e2e5fa5e2f52d83c8c424df5f99660c3c4ccdf969ba32e1e69d84878bbc3ccf4bc5ec1c5fd1ca745edf990bf2bccb84a2eb094f8b14a34d0f48d5a2928bb23815e509328c12c6aa6e8a5b0df4a4a9e9895f6e8d9304cb2fe5a365a634e1f45))) (br 57 (k 6 14 0xafae6dd34c679970f14f83869b39b32d15e43a0e4f9766997a29ead679175f96b4bd662fcb16fcdc8189b32cbf2ce8b6121e5f97616256afccf32dbf53) (k 7 15 0xcb374a11970f34c98af2bf0bb2fe2e40cd32ed4e34cfa2ecd3458cf6f8af41c9f33ca734c56afc3490ebb0d2aca62bd3285fc5c69976a722c67b7c569766097a650f834a22a9525593646794e699315557e5d97a6516898abc9f10b57976699625ea849b176dd1be98afcb31d8bb2c45d93e67b04bd2cc9337)))))))
(br 136
(br 111 (k 6 12 0x142a7232b3166bf1196295e599192759623c9d21d7e67aa412e63a2ebf2348bb4ce62fcd33489b91e4eafcd329ccf5788d48ac426259d7c97d557e4c4b32eda62ce32d5) (br 139 (br 162 (k 5 12 0x1693153f536ca5a555285623051a6acdd3b23269ccc67a7f2f) (br 166 (k 4 7 0x44e049ca8699db4a92f244a4458aef59) (k 7 15 0x2345698a50d966e9f9899d93795a660a12fed33797d4499aae95a775d2a45467e9da6f551621b26a98a4112c5f1cc87b68aacdd0d27ed52a85fc8d3f33ca7a86556a36d29ea8ea45895381349371622ed326c98b655452f4ceb339))) (k 7 15 0x25aa714ebbaaf331762d65709cd6aeea899cbba1c8db76b5aae3729aa8914af8c1376d6ac94e6635a6accd16142891ec9753cdc5e9665fa66262af1f54f2f10b61cbb4c88f55d6b46e9e132695654528b5d4c67e53839d3ca797b1c58a162bcc79789ba328da66f21a629e363ecded617921d4d4bcb5394bc4bcdc8ca0d23374bfa791b4c6bacf)))
(br 133
(k 6 10 0x4bc5158e9fc5ca69aaaccf53327e9e8b12f65645e6e99b4cb297a4dcaf33ef2b5863a94469a6b16fa672d27286a5a2bccf5347d436baa785098a97b1ccf84c8c91a569096296a66dd)
(br 139
(br 94 (br 140 (k 6 15 0x9791a84b0351099426a36514756d214fd8f6d2cb61302b2d7463ac3551515565e20469b2e545956b59d619caaa9fe84aae249ba7699a5e528a22c881348c548897cdc97b1d3260d644fe72d5) (k 6 13 0xa6a64556b250a258908d2fc46c8d55ac8d32ee46962142d2aaac7b2c8c2857dca97dd48c5accdc57b54d2284bf34cd52a8bf1563da6ea6a854b3905be72a11948d07b236737d3554d91abf09)) (br 106 (k 6 13 0x8f9194aaf232c134cb113927248d3545272a2c649ca9a48c85422729ec8c52c651e5cd5d51eaa86afc6c87d2958e5796229576a70af8c8bf22e46cb) (br 88 (br 184 (k 3 5 0xc75850943545) (k 7 15 0x23cb0b754328431e465955d9bce40a16948db2c8e73094344e55724509436cb5513914a629ba9fa853b4366eafaab45069b1d37586cb2116590a1a2065098b379ce544253d55aaa5558eb0a1a59643890a55d9a66084dd1eaaa1aaf2aa8524d035f9454dcd32469b94ac7508bf15ec75398b4d)) (k 7 15 0x2a4c1056aeca7bb8dd978c14688d4be9a18ead3743cb654db2a648ca422fd199791a29c4dd42918a16e8a12ad0d53aec1566915d4226c45918932850d515196eb1c8c98b43646cb0afd1542ac8a12a51e86afeca28eb0aae1323cb74bfacce509050b1ccb2feca84d4418f372fecb45434b2c86fa4cd0d2ca6ec8545b897918e5fb745f99e6098f3711aab8bfb2c8e9aa5))))
(br 145
(br 132 (br 152 (k 4 7 0x65976a51423495e9dac450b22bd196d5) (br 144 (k 3 5 0x6399f3f4ad3b) (br 140 (k 4 8 0x27e2bccf4bd3f9caf4b1a729fa94d5) (k 6 15 0x2af2f50c25ea132ccf6397e458c727cbf33d2e2f5a657856e5ec754eae59d53a385edbd5962d539f9ab39)))) (br 167 (k 6 15 0x41e4296ac4bd3545be869fa6e96aae9788f4bd9e485574b60e4f61e990a1a5ac72a73f55cabcdd2f41d0f4c952531594c9aa5e9844b58e4b5a6ab92d87a2c67996ac8cb2edaa7d) (k 6 13 0x9ca9a86a7a9bb1d0743c50a5a6ea6e679394652d83a1e1624fcaf18a6eb1eb2b69ab395350d466ba991324594a7d)))
(br 163 (k 6 15 0x60d34d52c4c52f4d34dca72bc8da7290a62cf0c72fc4e51bb2aa2aaaf4a7a675935632050aa2a6a62bd2c4d584afcad17a62cce1e33c81d3c6adae6e2b29917ea52c5bb2f) (br 166 (k 6 13 0x14f1094baaf0f11653cdc84c1c6997662996df1ba5f8a10a9529626aafccf31cc56f8a7cdc9bb2b69554ab4b491538afa5b5729e6617a86a7ab33549511a3c942be88d5f4a1b9ad2bf18e5fb76132f) (br 169 (k 5 9 0x10f4dc59d07a7aba9bb3c879aadf18e31cb34c8fa31d07a78b891a28afd59355be314a1376132f) (br 172 (k 6 14 0xb18dcdc17a6ac6e3298a726ec1c98c3d331a687a32df2726fa9e0d51967a98d7ccf2f5555f82949153cdd562fcc53045d9824a9665fa94d58c84ed515ec25338788ca9e991f45d98b094cdbb2f) (k 7 15 0x4cc991523c93d4ccbc97c25211665d9394856219e6faecb331c57dbebf0df29ed2c4a7284ac4639b26798a811626c9768d9785692d4654ec72cc4b956bb0914265e90ac5336520e9b94e5791b41d0f14eaecdd9e06297e37b1d3796d3c52a9d3309ba954ea7a67391518ca7217d2356650ae34987c253197af446e3298859b04bd32e1e4c4bb6f9094c5392aab2a729ec64cacdc9ec3e5ed5))))))))))
(br 132
(br 131
(br 154 (br 146 (k 3 6 0x5eb32ab23c65d4cc7) (br 135 (k 5 8 0x55c65d55795cd4f18e31d362ad835f9972b2ae95ad6a5a77311672f) (k 6 15 0x1835ccab28cd350d3b2765ea86162c728cb352cbb162d35097355cbd5f8c765c8c508b35ea7665cc491cbc5f9a618e69a855152c9b2fd574eccb91cac176a132e46beabeaa858d553d5f859af5a721))) (br 139 (k 7 14 0x5eb134b50c3653b32e8231d45588bf5e9ab2b0c5a87656447332e829ea771b05db1cd50abb79bc639064a9366e9fc55a36bf33c176269baaad9542aba3e822ecab08f33d7669dbca1996c79cc8c464dd9fa7b210bd50a96628c76e97f2f) (br 151 (k 6 13 0x1532a6ac97ac71665ba7e6397e5eb542f5662cd7e6e98b0f18a5f97a6acac6297e6ec845054228248a4298a9aa1294bf2cd7a4c54d6cc8d25) (br 160 (br 140 (k 5 10 0x2a65d636a58a1af48d264ddaec8d3f2769fce53d) (k 7 15 0x31462a862f5422c4bd284953161e316cb315bb1b14d4f637314e432e364091e6393b5957356d6d50ebad695b53d43d19552e698a875dcc9915fd735b55b50d4fc78204a51cefaa6ada9d09d5e99e528fa39b1cd5b38ab2745e9565fb1c286ca8f4ee5633cb332c355666398a5eb657355ea723)) (k 7 15 0x197493161e9e8d5142bd8c9bb1b4ac8dcc525276284854eca9956a518e61579a9b4a469534ed4b51d6d466fabd17a5296240d64a9aceb6aab4d9ca420acd4cc79ca76bd5c64a0a14ed634d2f465b566323)))))
(br 133
(k 7 15 0x4ad3d4e53f5352f4ccb346c18eb712ec5356560a2b4a8246942bd17ac533d66a78a4a6b2b4f46a98a4d57b291433346d2565c3c2cd1b4a42f6528db2cd529eadaaa92b161e17a5798acb2cd9e05e8a72f43d3f50cac50a869b32d8f2315b43d23958cf5392b46d3359b4c12b54942b7659a632ca7639760934cca4754858add)
(br 135
(br 101 (k 7 15 0x1175654d4c52315e489520fb2352d045492b45dcd1f53d52cd45b95e0b3b293ea544922595891a49f5f452d046516e5d262b3a047554ca454b14a08cf32a3211e4e95741465224c5024c4b35951215c9a9a47b50af45794a2ac7b166a5449022bca54897ad5) (br 95 (br 148 (k 6 12 0xb1316d2a09ba2a4d5244b1aba144898aab8a555e9ec08be8f2b12cee69304ec8c9334d624895299abc11e1a9a4c5166d2549220a8c56d682224cabd) (br 154 (k 5 9 0xce8d5aa8d531e9f23494a2a93330575eb2a559872ad45c18fe49a672b) (k 7 15 0x5048c952a0a8b334fd3d29622eb3dcc5bacd3334ea398e5bd8ce62cf634cc6e3649669d8751cbe16fb1d6c93097ada96b32b6356e733bb87328a9edcc5317aa4a0cb3c5854ccd5f2f052d94a9284a7af45469e356b75717ad9a08af3642be9ab12f4ab95e6cd0444b56620f26cd664b23))) (br 89 (k 7 15 0x5354148d354ac5e99f6715e4f99f572cebfa568728258819edead9463f9cd292744bd29ad89b3fa3cab5e9aa9726a97a460d6d7b476f10c7f33d333b9332391e4a52326c99caf2e17a4d8bc2959e2191c8fc5835553299cc9b2dec1b2e21cfe99caefeb7) (k 7 11 0x95ac4bd3645e962d32bc0eebd34e56b9adc8b858a5c36682a8a4b232525ecc656c508ba3cab31d7a5895e12e52af47b5b891a3299d0424d6254ca431d174652567a6458dcc2c52f2b62a6c628a934e56dd))))
(br 145 (br 139 (k 7 15 0x5798e53d8a8f0ab5e98e505292c58b2b18e156bd4a494ac58a9b176b3a8631e56dd11b4fc5295357604abdcd0a29455a36a916731682b491ab15e8bd254a511e86ac44ba4455aa55e31d1b14b0d509196cafc11b3ea1b414e54a90ab21ee9a3a8c79a8558eaa9244b2a82a5316522d28c91b31e8233f3669236638cc4898e44914199465fddc7b5e848af5aacb) (k 6 12 0x17a55b2cb32822dc8759d579fafd4319e5db1c9f99ea1d1c1226ed35195053120e9e31ee61ba63d3519b39672f)) (br 111 (k 4 8 0x2529320eb695afcc517e8c98acb) (br 139 (br 95 (k 6 11 0x4e52b46c25f5bc999655e5664e36930e69f8974fc73a5893252959ce37730dd95aae9f88b1cd3fa58a2d3d674a5554ad218dd8c8d8dd95b4cbb8a5ad82c6db0d1626a997554f55ba69ba64e7f33) (k 7 15 0xc533c256c7364af2dc41a9a17aa55391e3daed422953f0d29a92b5ea85964fd8a67d055516e6399e244a9659364a8b72fa6cb1cbd508cf62c6457857a95295d8b1a66bb5b84e682a55c559534750af54ca59632d9e256998b794a658add14e95936628a091aa16e99ed3)) (k 6 14 0x2e6d992659a66bf0dd2f4bfa7b3d47095d054d5094e599562edba1672dce77368cb34ccaba8f632c6218a639b66d1b2699d3d7e0a755ee6b3678a72fd8f2f2329ea9e1ba69acd9e65a873b)))))))
(br 87
(br 133
(br 172 (k 4 7 0x59c3d5550465c8cb126e53966d3) (br 177 (k 3 6 0x14f15281a9e65c3cd3) (br 182 (k 3 4 0x29f0f48c53966d3) (k 7 15 0xa132c50a1e699f4469965094e9121ea50cb31e5a435114b55f555255054223c6098ea1554b3878a72cda74516665925505424a61e2cda648c5ec3c4794ed3a7e5429f0350ca32ce6e31e5a28cb3878cb9188f29cb369e2c59996508b3878b3698a123c9b32ca7a7e04878a76991126f2b45d5529e99a2297a2f0f22ed34968b77))))
(br 139
(br 157
(k 6 14 0x67a864e8d68690d555ba7703fb04ee698918e6698a72b5da84234932647f354b16095a679a65ea6c25d76699626a97aa710f2aefa256ab37519b788d166c2a2a1a36539465aacb)
(br 172
(k 6 9 0x364c132cc09be5d92f5b09b6998e609974317e65c0c6989b2fc94b2e46b5a5e43d3fad891ae76f14697cde074f)
(br 177
(k 7 14 0x868a6e2d6d43579b286ed973a5054d34db2abcac9b97e5b99f031ba3755640cd955d7f5b14e4799e6a98263d0c2848d34e561dd2f2fa862853618e5b976a14785ba6c1fc936096e5da3dba2ecb12f4cf5385487324e5248c6e45a3d2f142aadad7f4f)
(br 182
(k 5 13 0x6a962a0cad030dd99a7e9ea4b5b50c2d26cd4682a2a869f96750e7a9c886d05712c64a97a434f)
(br 187
(br 162 (k 5 8 0x9faaf4326a97a4b7b1874fe876b17660ccc2ee66a1a4a51d6c53925659a632cad5f99f03) (br 129 (k 1 1 0x137) (k 5 15 0x1acbb4793631d9316d9651c8c93146d35cd7b5ad2f0d3abaf69fd0c91ae6bd9475b)))
(br 192
(br 162 (k 4 5 0x4bc5bcdc69cac6ea9b4324b5b) (k 5 15 0x55d0f9a90f5be7a9bc8ca324d735ed6b21ea8a42b7aaf5b2329ca4a28e6f032f681d0d2f))
(br 197 (br 162 (k 5 12 0x2ecbf33d5f26d3f53d6b32c539974326e4a525819275b1a6c1a872b) (k 7 15 0x10350c6590d7b0d955c9e9c96e504bd34d5750d2b348dd34c81ae6a19a64994c479963729c32142c133cdd169234ad4316ed320e545be46a1926819a67d05b43c8b91926699374be06911439fa4287aaea5)) (br 202 (br 167 (k 6 15 0x15743e829aa6e55d8f64e7f2319343cd391a8c9328e5fa6f735ed6b10f9190d4990f51d6c374d3aba7ebda734316f54ad28ca7303) (k 5 12 0x4cd5716e99ad73732c948d5504d999b26abb06499475b0d99992669aaf2b232699bb43)) (br 207 (k 6 12 0x1235cd7b5ad2b59d0d50c32e46b5a56819f422e46b9af651926b5a8681a4432e4649ad651a06a1a944d860a7f339b85d96263a9ccba185fe3ccb55e5745) (br 212 (k 7 12 0xa52827d1af60e065185d8d7af2464695a3c81946699372bac791a56a112991d9c87ae6bdc3491d0cb399659d835bd4f55e56162a0ccd8328eb656d2f53c9797e6a9a65bcde062af2b86853cdd5f32c94c668745) (k 7 15 0x6990a54d5d6f40c6ccfd210a964c5b22cd39194649ad6ad8dd464d3a1a06910dd12e54b2cbf4de46b5a5649946355375be0640e86a52564d94e2ad0f518dd6985366e95ab660e3c39ead9d21ab0acf111aacb9992f4fd332535b25e25d5d2b52f5f9aa6996f37819691766a98263cdd5f55463b4cb2c668745)))))))))))
(br 144 (k 0 0 0x0) (br 145 (k 6 14 0x9bafca7cbccf12e818e65491e18f254cd7e59a5640c609626997a5fca50d354ad947ae90ac7a794f32ca7a5e92a8229a66bf2ceb30f05492ecb30eabcacb387ced43) (k 7 14 0x13b1315fa869d9372f4a72fe5e4bd9f114a52519f191635653794a5e5144dcc1a2aa485999292fd352533751c24d335fcbe0617f292ba54a8e5766b3340e9e206b595299b04d3136cf2f4b1a6651b2caea66b39dc3ca7a524a6caafa9a4d56da089788a5e2a4974ce6217a999dcac162bf2dccb3562292a32df)))))
(br 152
(br 77
(br 131 (k 6 11 0x5666eb5959a998e2ad379dc952d35463aa69b8ab4dcd5378d53e8c73551626e6a9bc7d22eba19ec7a9f534dcc792c8d21) (br 144 (k 0 0 0x0) (br 145 (k 6 13 0x811f45ba8f335741beeed3a8eabb78a55061a2825f99e4fd5c8713e58adda729f479494122d2563c3c162a9aef3353c58a53250dd296ae5bd057f37) (k 7 15 0x5066e2ff37999334ed6e6fc4426f335f9be559a6a0a8f2949437c3069a3a97b339b90326eccd6d8b479695268a25d56638dd4cc7b0f2329ba9f0d32f50345a66372790f5beb12b6a7a6e65a6681a7741949334ee5a4dcc73123c87a32903a0ca64b0f13b4a4fa2dcc7a08c76fa672b))))
(br 67
(k 7 15 0x14148afcc52ccdd94a5b0f0a722d335f99e22c45afcb3879be4a657110bf2cd2b87837916bf9b98f2349521141488a55349f054d049f3557f1114b3b9b853d3d37678611bc8b295234ee1e63c6c354a58da5aa3a421034122ca0916a591a4b07)
(br 62 (k 7 14 0x1b26a9822047562c3d2f29c3aa22cf37c5054f87a662670f959be969594a61aa5484978cb374ad2ccd3304cf3161e23d7963c8c659a66098a32cc12ed4b030c4aa4d9564c146902305aa4b42b4a1a0c8d4b07) (br 57 (k 7 15 0x137a0afc9da529a8df0f0de8da42cf10d1be832f0b71bc5387cac878deaec8c2dccf32e8303246aea3690c1c4bc6751d7e3156e33cb78d99646d2183a2c2f52d4351b505299ba8e0b2bb916588deb759d470b72f6233787ccc6a8589ab0f94a5686a4283b7c65af243d2d4ad2316e9baef1b1734ed2d9193b8dc1e8243c9f2464dd7753d3f81afe662564ee530f4b507485bea5) (br 52 (k 7 15 0x13708da1a91d057eb5cbc9786f91a42cf0bda5a6a53d3737c3c26f413564696a5610258d04d58da430714f5f96e53033afe6e5b8bf2865ea385b8cebf32e1e48d2d46d2183a2c95a6e4f894c3d035fccc2b59697a5650a1a90a0edf25295923838a187a1a23489284953751632d2b4dc91a06bf998659430f41d2d485bea5) (br 47 (k 7 13 0x4452953c4cd3b9bc6d2b2064bc8d472824594f2f33c1dc574dd4753cc21dd163792f0f25286a5690b7c4b52b46e82539bf070cb8d98e95a0e58c932ce1e868c741d1641ef246d2d4ad2141d4e43d3b99863c3d2b4b507485bea5) (br 42 (k 6 14 0x5dd7f110898db3c459ba366832f4a50d4852b19ea3a5f2304f37903458893092f0f0de4594f070bf5895a509aa90a0edf1966eaf23668246d294ad2141d4e43ca72fe662b294c3d2d485bea5) (br 37 (k 7 13 0x4a9670f41c6ea2d790b32861e96a0e90b7d3329c6797e9486f22e1e43e5e0df0f4bca79589dc3ca799837c3d5d14c8b4ce4617e5e99e5bd055d16e5317e5ba2d33819110cb87ca52b2230d485be5e55d22ca737e0e91) (br 157 (k 5 10 0x13f4cc2ce372f4ad2326e378cb45a670f0cb87a4a90b7c13f4153d5d8da5e9595d91a4b07) (k 7 13 0x12341d1b23690a5683a9c5b94e8dcccdf14e999bea522296a4a1bc2b96edf17f3312d6f916b5a66a58795731e560c722e1e37d05334964655cc714b371172f8d822ca5a0a4b2383d8c9f99e9492f528b725c4bd05474d494a961e295be0a98799e8b4cc2a49787a5e67a46462fc3ba7c974bca733cdf2960615a4594b234be0f4f))))))))))
(br 82
(br 167
(k 7 14 0x19e5fc6d2b37d071655f54d1b34195a7e9e8bf3765e17f039bc5c97a669597e8c9be1976787ca4196c0de5393662e9693728d0f37e5694cd433e6e95a5232dba87c2c9b9378ba560fe67c5e468189ca7f194b46aa6f23838a1354a92c4c12f50d879bf3b)
(br 172
(k 6 13 0x97a6e6cc5c8bc0c4de2f0722f0b4351b0b38797e43dbb2946443d2f4668221e55acc973753219e4bc6c97c1d4e26e8394e3faec4daf4c137467a7ecb8b90f99929485bf3b)
(br 177
(br 157 (k 6 12 0x1174cd426e996b39075aca326566b71664d9fc26f4187a429192383a068bb3c4bd2b8383faecb12f53f8b91b4fd0367a9c2cca13561edf) (br 133 (k 4 6 0x8ba855f52c5d996dd256b39970f) (k 6 15 0x435074e4a0a3241a36a192697a7e4dd439c91981aae177196cc5c2ce1e40e2f2913755cd98ba0735)))
(br 182 (k 6 11 0xa350e569f943978d52dcb12ecd999c5c969ba87962a69ab0b10721b0fa08679965dd04fa43c599364b9bb074c91b51d0d4852b41d4e23686b3d3f1fc86c3e2e1970f999bf3b) (br 187 (k 7 14 0x46d072324ad2f498e681a6632d47172568ba966ea1e58afa6ac2c264892a4a1ac3393662e9694987cd41fd2f83903678cb284bd4361e10f599366eb3c974c8cf4ad075388ca469fb2d2b2ec871fd0729e2e45e6645d2d485bf3b) (br 192 (k 6 10 0x25f0f028a5adf87ca50d25297c6cad90e4df064dd5b81a8651c5c5957d4ad298bc6443e0e81881b3d2b25e95c1d4e21acf43d2f8b9bf3b) (br 197 (k 7 12 0x504a737e172b43d1b4d481a1729464ab9b24ad5717c95e0d260bf94d6d1915b29d7f372ee064dd19a1c5c87a5e95a4681854a73418382cd9e65977413e881a36cf25d3241d4e2dc8da065db3c7f4fc9ba570f8b9bf3b) (br 157 (br 111 (k 2 3 0x6ac3d21) (br 153 (k 2 2 0x1670f) (k 7 15 0x9ba1aa191665c6d230a1d06369ca6a96a5e95a470719e5ea1a45c3c46d2f4b5294ad234350314286c3e827d087acc9b3759e4ba6440d9e958a0a7b1b4e5354b52f4ae0ea71659ea6a4ad37508cf1fece26ecf4be864e61b17))) (k 7 12 0x21f294bd35143659264cdb281c5c639674368221b413e9164a6f24de6643d0b41dbe26eadc0cd926f658b9cc9ca664ce364dd338b859e06bf5e4b394881c5d2d4a494c3e6a8721e869334de2e43d034365a43e5245e329b)))))))))
(br 129 (k 5 12 0x13750c13a55922a15e9aa62c1c83a7ca710f9ba0e53adc11758a5d8a6a912df) (br 131 (k 5 9 0xbd4dc8baacdd2826ecad2d0c533d37a08ab5e9ab192829e9be58cb396a330f21f23) (br 145 (k 5 15 0x43c8bcfcb30b6aaab9b14cb4acdd2ccc187a7eb71569f166a1a9e56d7394b3d37) (k 7 15 0x21b4137c60d3c5b9826997a53efeb9ca450652cb252b31be2ba4cb147d37cb350653374d4a79bea0c644fc7f43cdfb993f43d46498df29ec62f5a633d4f55c679836337e871716e8b9be53ccc53d1787859982358af0f5b94e2dccb355bf2b)))))))))))
  · exact (br 111
(br 88
(br 136
(br 143 (k 6 10 0x127beafca12cc4493264d4c4c6a62ed0bb7a3c23ea6be912810b32fd861a4a56a6765766293ca419ea32ce2698a4f37) (br 152 (k 6 9 0xb0a9e44d2743d36cf272c510f4d94e9597f4711353cbf3494f2fc5f9652226c4db4cc34acbf3ca733312b619fe93a4729) (br 137 (k 7 15 0x10b2ed2759d1725a93a669fa6a4d5228f13547d842fb395653599a1656499a895953535cc8bfc5aa632569566c29d0d30c5244e647a6cb367823d465d936c95a497ce559266a245cb9b3e6737097a66a342d925a93345d8611e59cb5354cd9e4cc2a8d2226b32d62bfc23ca1314d233cbb126c5448f281) (k 6 13 0x21e91a533b09b56d334a46b2cd2f699923255b2d44ee5ac581bfd27094cef0218b3b348c3b69222cca15293b4a55e20659b0cafa7a4e14e4dc0cab1554db0cb320659b15ff2b))))
(br 152 (k 7 13 0xa2aa6c3abaeea3a6f2304d572acb0e464accf94c3d2126e1538faa2acd5d2724ecf91c4c89a1e908c32dccf4dcf2133aba7e9bc4d274867228cab2ccb72ed52246a5a771f94c144ecee33a6e43a5630ccf1a4a91a661d65354a61e1a73d54533171654eac32768195ecf4d62620657b0cb734e0aff) (br 144 (k 7 15 0x50cbf4dc24d3ba78b9295275384dcee865052949e570b029e76b94a4a585a4f1f2a69ea6e1864f9265ddbd6154c99a3e811cd378b9372051f23d9e3142946d6491239d845197667d4c5193b4b51f619a662ae617131294de3f05) (br 74 (k 0 0 0x0) (br 160 (k 6 12 0x17e284ab95a6e8192d49e531724a9aa5218a47c95234bd29a7929295275393b29e864d5031fe9398652cb52995c2d05) (br 100 (k 7 13 0x15749d379189ba8c9b30dff1305dc4d674dd434ae7a4de66a3c5c26f134ee4609d23d8681ae5378bc7c81847a9469606270512b4dc9b2ac934b62e9da1e24d3b1274f50d2b85891a76c34acbb0539b4c55ca4e52c2e3f29) (br 148 (k 7 15 0x4acc333c4d8ee30cff95a6e50d2696c5c2aea3c8d86352cab22126bf2648fc0aeec31868729452d4356d2b61aee5dae62e93c7c296a1b0d4f2bd3b49e3e87a6f0513b4d94e30cc595a864985194ed32ec3b89945c77568936291ec349ca58f8a718652a4f1f50e5b0b) (k 5 10 0x47c95a8ea1847c8c5d51ca540e3f1723e62a6e5f936b713360d3b21e2695a8e939374ae2eff))))))))
(br 100
(br 137
(br 136 (br 95 (k 4 7 0x13791a5e8baec4893a51b1533) (k 7 15 0x4dd3a1a4998d220a247d2a28ca74aaa458a0f64fa6ca324d9e8fabcc728442d86a50cf4cc579b852d450b47d8e2969bcb5554e54d868691f509478c8db57d2b634ae34d585552e35112b3e94b354653abb)) (br 144 (k 6 10 0x26ebb30c934f426f335da7a4dd8a8fc5c3162ecf2a28f99f35034a849327ca35d886b0c73528a12957d4d5730b) (k 7 13 0x257912045965e9ddc56123e9da6e95a5f3d2d6b2a7697a6e31d574de464f657512c24be7b4d18a67a5f0d2169d9512855556647250cf18646829fe0cfb8a6b2345cff414e245d513fec2276bb27c8724c8fc5c4f5515d93b99953053fd433904aea29eb12b8aec9ba4ec533e461029d33c186a2bb82824d459999e91172818b867c5ec319)))
(br 129
(k 6 10 0xbf4dd2b11143d257fa0aa713b88897c45597fb1430e4a30e8250479958ab30e230b14acf18667a0a53e7245e331f)
(br 133
(br 143 (k 6 11 0x17654a9417705486129d9f4910a7d0c90dbd2d51a4625a28a8d0645d76b90a3409224a53da8891a48a3888a7a76a528e42c32422758727) (br 149 (br 144 (k 4 9 0x18b09244a52e4c32229ddb45cd3d27) (br 151 (k 5 8 0x28c912e4a71dc849fe5251151a0c9d972bb0eec3) (br 60 (k 2 2 0x52511) (k 6 15 0x149222969494a5114d8a7418eea3097b792d30661a86538eeffb3a1ed6b3ea3b22ba8c8c2551505354a67a6b)))) (k 7 11 0x157331428328d11146499414a444b23214da22242484a392a6c8324e8fa4d6c48454a8d364a448692ab94249a3e7a284934454f4f146978f2505219e8b92a4d624b5761d6719d174189da925b2849353d0c484a34d9211075b28c9353929486870d)))
(br 93 (k 7 14 0x11f28a939865c95949e2f331375cc05ae69be2d5b50c11ab6a191c531ac99a86a78fcec4bd4b2fea2909094ee2223e50d1488a3e40943094ee2e45e4f2b17e4ee6e958a329452952710a584a7711152812863f23) (br 85 (k 4 6 0xbf25299a4e21d3d53cac8ba664999f23) (k 7 15 0x445430afa2a5252a229c8bf16ec51ac751fccf8488d9dc7c4a53d95bfc0ee8b1ec8f5296e5192e15f1f50ca50918f8d2b9172831230c52f4d505244a7a4e99c463ebf1163da3d3a1324893a579472b13d1e5324893a578889dd471f15e8f13a57946bf62b0c4ce3e9d8578a3244bf294af61c7e4614abf47c8b4ee2e9322213f1728d11628c57f9269b))))))
(br 92
(k 7 15 0x1591a498a93354e89d9484262ea50a58bca5764654d52509090c5d0234ca58ac30a6b0cab29d592254a204205364b9462893ac312b4090da8a649f12128c7927586a5186ab9484c93f292ac2758655a52a584c2c08540d8663a94994e8619a7298594e13240ca58aff)
(br 84 (k 5 9 0x50489a17091234ed4184cc53517685ca485b14bf) (br 80 (k 6 12 0x84a22c70439a7118fa1e29e92a9a8fc251121252936ada42c785adc19984aee265591385c1425693a4692b1c44d8f1185bfc216b788932c5) (br 76 (br 140 (k 6 13 0x1232472950457c5c2d49f61a2693895a4681b0c9b18f135994e33d5f112ac23ec326cd32be2291a824dc9b8badc514ab4a5865b89d29d8f05) (br 148 (k 6 9 0x618ff95a869ba1b511179ea6e86d048fdc44d94e59a2e9190b4ed272174f2263e48e6e0b34e8fec334c84b165711) (k 7 14 0x12789a565bc2c27a95a94a32b5865996f1f29cacb0240ae22069aa0b3c8f94e5b87fa82cf41566d312345e82c523e4353716a52a165198e59937136785a967136981c8c2358ff13226a7c2d490775288232c7c04a30a94ff2b0652ad06359664791f4cd1320cb395a758626d2723e4bacca74ac2ce26959494ad364e93e26d46c31694e49cc254995a3e9badd8b11))) (br 72 (br 140 (k 5 14 0x24e9d4dc5d5995e4dd6a0af2cca3bea750d204b51758655c44445868d1096789d514ab6197f05) (k 7 15 0x23ed324d9eb52ac4dca55259e2ca3eb30b307759a94a72acad67a1709034a769252931434a5ac83ba56a527ca32ac9eacc9b0fe4ea54ad8488fa1b0990b0c1334e94a49c458655afc0eacf1a4811318484dd250927cd240b0e22c5)) (k 5 10 0x15a89b1c4444db06cca94ad67aec434815d95a559fe4ab4c55afcc5))))))))
(br 109
(br 88
(br 152
(br 141 (k 5 10 0x4ed9e5b9825d98aa91e5330c324c5face59a86ffab9439d95d49d8d5362329) (br 137 (k 6 12 0xa91e44f5fe5e525a3a469aa762d59f590ff43c79618ff45dc44d6f2ae9874d04de0639d649baa5397fa9b3319e4fd274e66711) (br 144 (k 0 0 0x0) (k 7 15 0x29eba9bca5394bd2b139998caaf2a7cd5592ce53d765311133314aace5298895e969432726693c941d54d2ac4e53b99bfc3995ecf88a5e445475052f4d64e92c0ca9062956a8cdd7e156bf9399f2326e5985fd1cc529a88a77333c82fd4f7f91e86d65114d49acdcd295925b48a513652cecc314a6192ea3a4c34cc3aea9b110e64ba4eaf94857afc46a4ac1315530f))))
(br 144
(k 6 13 0x2232717e9ecdd4748d3b27e93a8e99a4acf22614a448f29cc4ec2928619826293b2bd9f1329ede44ca198b3b9b857a4f3d94c5c9399e19f1789c2c14f9ec5d2f61a271b)
(br 136
(br 137 (br 139 (k 5 15 0x554aeaab659ca9a9a9374ef42cbb1a4d7064e535bcb3cbb10d96a6b5b29aaea6a4de7333) (k 6 14 0x13349c1599ba7f4d4d53999ab62665acdd2fa89271848b55afc325792f299a8ad2b28c91e6c24dd33acabaaaa6a2653b9cbfc3b91ba79394ed374d52f46ed6ae93749e661a4af2456acf)) (br 155 (k 7 15 0x11748d03266a98b387a86918bf29e068dc9c9c9172d45f98a60a6cb08b29c8b4478dc6997e4bac9390bf34d2e93a73592f88bca4c2aaab0d65a9192ace556d16628d9e4a5335f9cc824d585554aad649cdb4aa4e499a164e6529aea485a6a22ed394e04a0a736d3483cac2105924ccb44cd053548bfc9485f9826999eff2533b35b3e40d2eaf) (k 7 12 0x12d4ed23274bc23d3329e2e5fb0c5391e5fabc97a4e29f591a652ff127c085fb0cd2b690fb1a762fc6498a5f9876d16da8a1699a525512e697f899bfd4f49d2343d5e1fe91d450b2249948cac5b5597fa4e5653b348a76192748d0357951489811a49b245632bd3b49e5743)))
(br 156 (k 6 11 0x12b1fe9d99f131fe9ac9497a4e92c0d231254de8e628932857340d3b9984e8da3492696d654d9ec5c9db02499bd56eae96896d3d5910da1a6695bfd458ba4e4cc4ad45619435155f1792a4729) (br 137 (k 0 0 0x0) (br 148 (br 87 (k 6 10 0x25c7312b12f437fab24dd0d4ad43a796350d2b4ce8b1749c4fd43a7a8a93c8c4357ea78bf25ca99592553d2b24e4bc3536514b73049930d1f0f) (br 157 (k 5 12 0x2cd2b1669ba7aa1a5653bfd27494c348ca7a871b) (k 7 15 0x12716692a6eff056c2c7958e2ea3a5e99a4e91a3658e56c30b3236bf9e959296c248c93c34ff14b1ba7858d2786a465fb0eb609729dff0ba187fc2d179bcb49591792a1a8584b96686a56c3878e64d8a72ccd321ebf22c34c3485a1b4315250f032514e6090f5fcadfe93))) (k 6 14 0x4793e5b95e9956457aa499a769fa5e9aa6e267174fe5645e4a50e4e24ebf91925818c30ab2853b9ea4a81bfe3649c40e2ec33fe16c9)))))))
(br 96
(br 93 (k 6 12 0x870ee818ab25c952b4a989a62bf27cb725e478998fb274952f8982ca1abf103a7a3c88c4e2eaf095c5d2740d5e4f96ec3) (br 98 (br 137 (k 3 5 0x2669395163a2f11) (br 127 (k 6 15 0x2a49da5aa293b28682b8aa2a4a9aaca644a4d25d22e7516a81252accc459885ad54f5053345e6e26589225494a6564a66311) (k 6 13 0xa6c3d03166265364a5413484dd4f4da5659c2d033984bc45293ec9c4a64f45087a7c9993902911294be1e2fe0731))) (br 133 (k 6 9 0x31d1725626e6e59c9ca1a9e5988727c7528cb39b8a1a669b30ca3126b395bfc16a56b1d3349e2313) (k 7 15 0x12b4c5413b8cec3a8eff43c5797e7fc5c28d5e06986ccca321b43302a2cad2543c95c15fe9187f95b1125699a1aa1abe2e3fd3b8d8409330d495051524b8be3e90e6195f0f1257f98717059cad317fc6d2729))))
(br 100
(br 155
(k 7 13 0x692848ba4681a373b1662cc5059e63d4e1691a863150b43e0633d3d42e372713a8ba4e9189397ebb81abca092d33d2f25f29889274bd4781a0a0ae4fa5f2987a4a445298b849d2e51acca52a616ff1512a2b0ce52145d9e29aa8c452115e54a4e8da1ecf998b32a58a55d1b4bd33222bba5f175da1713)
(br 149 (k 7 13 0xc717f2f28f2727a62a8e2bcc351461a9e66222c35054594c5d23088cbcbf45d764fe6645d8b1313952488ca53a2263b97e9d9994156d334e5494a451a53115454e21b4125a99c4452d3388a275117d5954d88a77295258aff0c31264eabca32a4b394a6628ca162c3c3fd663fc9d61946549768b9634cc5dc9d2f45d4e24ea72ed8f0b) (br 137 (k 7 15 0x10f1274ed514952f9e855a86724ce422aca188a7424eaf3fd0f13abf99a244f95649e5ea3a468b8bf48e1e4cdfec52224465e4bd7e4ec88cbd27638af1bc871355153d57a3cc725ebf3145f987474ce2ebb1815467a86a4a2364c8f647a4491a0b5124a7108f5498e5da0632212c09c438d467213ea9ced2d9089d3fc978d2ab27cc7314bf2cc99a2ebb88b3c8b911639ff0b) (br 140 (k 6 11 0x1092fc84b3c4a53357a5a8894f50e77171439da5a29e372748c276a0a23275395e4d888b3d7e1ccbf2ae2f031291de9e629294457e444cf24d670f) (br 134 (br 135 (k 3 4 0x33d591663890329) (k 7 15 0x12918b2f11194a4a96ccc4b52f4a5335fd4e55d6352e9e4a6865fc5c53a9ea197e32f5b25aa5907432cc88922bf7fc9c5fc8c2b29cc9d4e4cd4748d3627333504bb33d7f0319e29c6b59cbfa38cf99c6c252a7294b37f99e8b894a42a7a9cbb2ce4f0b)) (br 161 (k 6 10 0x12940d0b46d454244961224c48e82af282a128261ced2f8b8c32949dc254514aa2ca5218d8ff1431733e173d) (br 164 (k 5 9 0x14f1512865f0f4a50529e33d6649d415fc6d21282a8b52aca4325) (k 7 15 0x13341449d55969430b40d1b4448ba0a93a4245d274864a918a728ca985a06284a3314a54461e3fd05445231fe67c2d03418cf4cd2f3fd2343d1f5b10b49d05445fe919678d9250a9b0a4aa8ca51187acca8927a0a422671741523122a8c3c94ae649a5b1b4867abf22e8da164ee52a88a12bd3b84a7246e424a53b15eb5a369dc5c8dcbd274cc8da0b2354484a72828c38baa2ff14249c2ca8c3e7b4f))))))))
(br 84
(k 7 13 0x15f170b352a822ce0a119a0a0a98accbb03ea8b415862e53abe5229c42e82949414c89382accbb2d612cf28240942988a7143170414294ecf8495eb713d1854a292cf829125382892238a145d94eaf84857a82a55252d0ffa09095d9a4611fe8295f3194afc45d2b466829c8e2a68a2a764d8aecf61341584a4cc6525050f11b7fa4e98ca502c5)
(br 80
(k 7 13 0x18e5996ea74445bccc52a4e04da6612c75a95a5981464db1e5659a9e92c256f0b1175455e31c52a9caf18f1327aa689dcacc72bc57a9c8fa0a231784aec27298c245916e6927239212510b73492b4e61299888214250b4954cc248494531a089940b144962e212c78593727c88b1e2644d0b6998b21)
(br 76 (br 140 (k 7 14 0x46c57ccc4462611348ea32f114694a44995e81d054a223135ab3c4456a253514458e8908524caf205512454a81a9c45d22c0aa243d1b30c5449f63967138891b302248f3279489130c6196a55c5e82c5) (br 148 (k 6 11 0xe2288afc893b2bc833d302b2a9b4329e95a470d07d23d0d3b92642a04276ff95a862be4a91a17512b653a9ea1dc47fa76615392cb51576123e8348fb272bd1719eff9b8acbfd232b3171f61b11) (br 136 (br 103 (k 6 11 0x2bcff12f629092e6a7a5a692456a5989d26d5e6858356c0e8662fd9497a67514b53556c4c629465996e578832cd6b0d) (k 7 15 0x7fb0cb716a5195ac70c711742e124dadc84a767faae5616f2b5991ea192745cadbfe6e4bc971feab27d2730c55c5cb389b1431e569ba0618a5b98f0d4de1642ca340d372acb32bcb734eb640ea256a9c539568ba1e5995a5796a435375b9a733)) (k 6 13 0x30c892ac9389d31e2e5595ea714e4f9470b13a53a16b30c785ad453adc53a2692b4c4f493599565b95e5a90d546922d62692b3c46d1748c7fc3682c5)))) (br 132 (br 98 (k 5 11 0x691560ea228ab2ecbb395462644c6948a631150479) (k 7 15 0x8b882c4d2967aec40a9aac857a9652c70a22965246882ca6a21295291b6138a42bf18e5f95695c4452a5445d7e12688afca32acaf4e82162e9d926a52acaf46d4e0ee9d29d66698c344e162cc810bf4463691a1f31465132acaf67a4428882388d224d0259d9d5e54f5554950c7d88819c7b5994ecf19e868a54e94ebf34d22b5)) (k 6 12 0x15a47d24894eafcb3069144811518c8d2a4974715a8612d4989315a95e692055acf1494e94ec319f0b0a72d4ea11b93a62899d6322c8b5274a34484c51b5393719408225fe248a638ad4d2c5))))))))
(br 127
(br 105
(br 132
(br 146 (k 3 4 0x17298ca4a1) (br 143 (br 130 (k 4 6 0x29e5fa94ad2246c912b9) (br 136 (k 5 7 0x1675d4b9cbc5b95a5a91262d2c236a527d12629b2bf) (k 6 15 0x1514e4a234902c0b222fe62ca93d53cbf2b712beae2a50d922542488b3cf545576a2b8a645c8b510499132b9a8951308955c55140a6329))) (k 6 10 0x4bd334e499c5c8b8ea6c94368502c8a83290d94e6228b8b6d0539919612044ca9b115065337091a95116ca7a2e4812d652244812d59e62cc49491a1032933d4b0d)))
(br 108
(br 143 (br 148 (k 5 12 0x5f972c3a2c5895e62a64615bf263955754fa5a8652d43ad9498587718cc78db0c322b1a5a2317) (k 7 15 0x151234a8922a54e4999424a95a53cad52cc44eea25150d4b425e96ada7739b8ad24e7422649ace7124d72a2969dce50dbe828b0d334ee62b115e5f9172656e22ebf5894a6297d6155d4d5554c55b1128a5e66a4ee225ca9305)) (br 137 (br 152 (k 4 10 0x952758688aba99ac48d0af31cad88a9535) (br 136 (k 4 8 0x8bac446d2f5893ac325ec709d5894656afcc5) (br 172 (k 5 9 0x995848d2049aa4697a66644b95867259e5a1872d48d2f86ac505) (k 5 15 0x13d1234ed4f4dd474cd2f58b133912345e737d23499155585622894230d33a8cd44bd62a8ac305)))) (k 7 13 0x20696a0a4c5678da22a4a6c8ba5eaaa0a87a362e54523cc594858c6d031334e95a62c4662a4afca0a6611699c466281a0a2ae63cc61e46d059196b4ed1b23694afcab8bd0c274b994845a963dafd5b2669b58881a5ebf56cc588c3421a8f5b850add6223d726290d48cc52e53612345a668bac42831743d3a5188b56972b727d7f37)))
(br 92
(br 156 (k 7 12 0x133331312854a4c5871f5653515d53cc34ce2615b13929434d5652cb374ce2e14a8b56c96d2c3b91257ceca5a777d14b8ba77658f95986ac447d3b4cd6214a2ec36a223eb15464a2c551918a591f2be86b14ce2eb0ca48ba5305) (k 7 14 0x528c34ce0b1f05acf53352a7422e9e13b8fa2d51ae951928512ad869990343d0dac8c34ce0ab11599298699b1426d0282838dc449a3f5158422d268fa773152861d453242c4c5518f97e932629d5b9372cd56294991326d2743f90e5fdbc5f8f45289a2a98b5d17e43d2c8da1642cee47cd247e764ed0b46d179686b1dcbf49a5caf58ca4b0a0a34852ca5594d4c54166349))
(br 148
(br 88 (br 89 (k 5 9 0x21a4ba6e4e6aeb29dc86cb44c64a4c94b1f13311) (k 7 13 0x934ce1b4f22f3d27657c9433a8e8b92e2394745ca625cbe25cd74321a62a622d533264c54952345d0f4d94b314b735cdc6796e13eb725ca58b71741841097a2b0caf12a578afa29549da366054544696829a5313b83495e9945c8b8ee57906c335c7cb58b650d164d90544422e3e87c8eb64dd112ba112889a62e4c56a5cd8652c7e9609d2bd4b0d514a2cc5259991f4941cc973b89eb3cc636bf)) (k 3 6 0x410b4692952f14b1f))
(br 152 (k 7 13 0x7956434b148fa8e6289dc7d0f4948fa064990f7918699c44a7a67053c903434499e499c452d1474ccba9a9a6b24352d13d4ce260fd3b8fa1b712baaaa5b1129f059cac426647ed26918a569e56281034957694e562a1) (br 134 (k 4 9 0xc50a51124edb5819c8f24beb2b129291) (br 143 (k 5 8 0x14930a52979666e644844ce55a99146a12f2b49320eb6d15581112a59c8894e6a2b1) (br 164 (k 0 0 0x0) (br 161 (k 5 9 0x315330b140d7f174bc565554b5515884ccb39cab2b12459e225592fd8b13) (k 7 15 0x23ca1266c525a52d3f545474cee7790c2b16f2b5a669a8c58ba5f3722e22ecf3162646d06478c546d376725e8da66b3099cdd62b3afcbcab244d84979338dd6c26f6b226b99665fde4c3969372fcc58ba3755))))))))))
(br 103
(br 132
(k 7 12 0x4dc5fa6ea30a554855415924c8af24d1f596461268fc8ea6146acc8e76b305f9b251a093b4890253cbf25288ace620a6a38fa4b1b27a92932a993da59314963628d674091b48c996cb0c94a46283294dd3349e7a4f69226ea32a33d8f9593264b0b)
(br 108
(br 155 (k 5 9 0x28d1f26c48d6e56956519233ba3f0b1314cd369da164cd5713) (br 137 (k 6 12 0x8244902b0cd50d0c345d632d28f3314f96a675112345d3358933a892db0ce4bca9e3e9864b62e45e668da3f110b12353514788a6aa561a6731) (br 143 (k 6 13 0x45947332874b14e163294454951c6c31d472316e5898e5688da4eb128d870b0a294ac8dc5629aa9a1633d4353929d4d4d4bf326a2a49355366303) (k 7 15 0x40cc335aaabf18648d0f49e0618699d6d738dcc48da0640e628f10343e62a709b28e476706198e9faa71b98a761065495a5fcc60640e468bd3c56e2e96a3649d2924f1b9888f2fd1b4c55651849d3f8ba1f3d46c9b28e464cd514e52743c2c6228dcc4c981d0c0a5a0ae29aa53318da0682d250b286a797eadaa62fe468192350d3353e170d))))
(br 100 (k 7 12 0x13950488a0a8f941919119dacc6250d41646ab125488c20fa81166715443b94396a3eb194896ac496a8e824dd2747e230b14f96a869d848cf543a48a1cf4bf34a22167295263f1b17e99a4617f414e64a4b50d41422562a8ce63f0322e8fa6613655c5c99496724cd23496a22c6b313) (br 84 (k 7 12 0x11f4344ed672307125496d05664ee6b1b44c5faac46d131ee769695e9b23e4da8c86a0a4351743d1f20a8f926a391871204b11046951449a929dcc5251671f8d8a329c4cd025895a9b1593b90ab314659c7e1729) (br 152 (k 7 13 0x1eca34e98a56d24590ea7922681b725753b53f5a2949dc4a828292351d5f2276928eafb331123e51e069d90344e23892268f94347ef335246aba3f053c8bf24689e5c5f2b440cc388a4e86a46899e421ac33a85b4dcba69ac8aea5aaac448fa4a89a1b71223059c8771a4c34451f2be52b1) (br 156 (k 5 7 0x14b4cd3b0b18991355899c4d0d6192d49e060a358c4d1311) (k 7 13 0x44c14b7989a3ec49e428d0b8fd2496a8e9da2e93a069994b28e3e16651c2e6e25ac32670b2b626990b529cc52b616313135251f48a24296f2d4b3247ed29b9324cca5a7699c4d430a72d6169da8e99cde5a2872d4dd3547ea24ed474cc42e5a9dcf446e5a4ce23431434ce1691cdc4ba77251869d92e93a361cd66186a1d2c9751c7c9ba3e61abe5212e9da5a57ca682b1)))))))
(br 99
(br 137
(k 6 11 0x4c481142648c9888b9306631f1424149ca7ac9a8939b08ab15e41b0e222056120ac1446b229662d926a8685acb53b4d45acbd1f88a4b0b1516ca62c5)
(br 133
(br 143 (k 5 8 0x92a0551304a48b360942a8b244d586d91734f6a2b89430925e51a9711) (br 149 (br 158 (k 3 5 0x59493d054d4a535) (br 151 (br 83 (k 3 3 0x64c60d7485) (k 6 15 0x619276f574970a16147db18b72e5263d886445a351a46619dc30ceeb38ec1ac93b1a86919864715dbf88e30db751cee530c95097260a22b3)) (k 5 8 0x2ac4ca125994e5bc88d7485b390915711baa8c4c942187676c98228aa4c26ea95))) (k 6 11 0x91a5e92d6cb990992acc29cb5506529d96691a5e4be4b430e231502a88b3a09422535b50c49ace133d)))
(br 97 (br 108 (br 141 (k 4 7 0x8e2c8fb2b1474314f3114e4594a5b9471f) (k 7 15 0x12f4f51720c4bc83889111f60a9392f8792f86a2f2b025c6b518e76f49e571f094c1488a1a87cbca395a7a1072b8fd8c8ba1b5b0a3959064dd4c97a1e9ea2e53d3d8f9294b5494e53115628933114144c9730d1364192f53c3c5bc5e574b21a26e5620a9b2f8ee27cb70a31fcaf4a9dcb920e3f23)) (k 7 12 0x9d29c51879174a34163e3590920b3127b514e905105511749914d94a128153ae452d4328e3f11071205118f8612a252e3e8dc448153b2425c5ca4ceea18d62b29359895415364950d04acae5288a631f1118fa4a98c6d4ec1)) (br 141 (k 7 13 0x28659acf29034aad0649946d91615054994a5a51e22c52825384c99252947416c8d92ce525c88128541141a196727576133d0a0a1253aadb29e8b914ed952cc462c944c96e284b93056642453acd931f) (br 89 (k 5 8 0xb912ec950c94a4c414995c9429d0794159255a9c529325095664cf488972c5) (br 85 (br 149 (k 6 15 0x48d0545d82848a764ca4126bf4bca34c62293a0a50a4629d09869052fe2ed91432632949612919394a62f3d2228b8a126612c5) (k 3 6 0x14311d6717c7727abf)) (k 4 9 0x84b653d1394c5096c8eb1f18250a245fa4cc5)))))))
(br 91
(br 97 (br 149 (br 96 (k 5 10 0x5892b5f61c4725298c8c5994f0f1364a9622554e8fd2c4ac9c5993697) (br 92 (k 5 8 0x970c4a364d441e52f9499284a049490d41672b11022066a58a0b31) (br 100 (k 6 12 0xa726d3a4689b4cc445393a611442fd498889d28d448fa5a8110b46d845194e4db52b6a8a3493ab1) (k 7 15 0x3b95e164b32a89252a8b290e4579391624edb4191f4a588a6494ad2a0a72a49a44453958ac2792522164eca562810af94a73311492be82828c54a62240c244592e419361cd4e322d4c443ed443ed0488a82295253226d6342d621ad05262a8869888f258afc58829349029b10214a9d3a204a4a658ad9)))) (br 133 (k 5 8 0x99a5f4f29cb325284c9458a133d09ea2e964f54b4b8b1939471f) (br 141 (k 6 12 0x6cac481193414244d94e5997e0a74e94a62b6481292b9306b73125b2513588a621447526a9ea97294456225d831f) (k 7 15 0x21e45dacb5a6cb59335acb34fca325d37731336ae1e4b91622d25bdad74f2df6709cdae66b7a4f1f23e5f9662ae93c7d4fb5af76315e116c7c7d174f52513958a5f0d99d6cad92556d4f9993349d5b8fd4cb3ab62ae8b8f931555494f45955f4be1a82a1e91a7b4f27b5b0c1358f656c5520d8d458b65264e2df7351c7e674b)))) (k 6 12 0xc1504998b9499092e6624cd53a48b14b64a4c67a424c92e4a951c6c62888c6c8b28d925c86ca34a73158236552ab092917295a5594e49758a12146c56482963e96ac552b3))
(br 89
(br 97 (br 83 (k 5 9 0x4362294a644892eac9113ca0ac9047b252298ae4979724aa0ac111e498c123d2e444b94c522b1) (br 147 (k 5 10 0x8fa1662a442445d1e4996292f85b244ca0ab93044a5314e65a81a3e26622b1) (br 75 (br 195 (k 5 9 0x4bd2b46c64a133d236adae657a5681c7c4bcbf8dca4abade81a370b) (br 171 (k 5 9 0x27b1b43d1113d8dc7d5321e88c0c47e5e4a9099ec2c9ca6313) (br 211 (k 4 6 0xc52c4446372922694a4a81a370b) (k 6 15 0x14323d6b2562631f52511cbc6c65e379367c85dec65e376f29296a230f2bc9ca829898288c0c62a528591b40e3fc7093a8a5285884a231b40e3fb7)))) (k 6 12 0x2ceb19fc5b1114896a60c0c304fe5fc6c47881c6cfe8b18a60932af0b127516245092e43bb24c13f93e22d7e8795e46c5893a62a169ec0d0f2bc8f57)))) (k 6 11 0x1391e421d172911b94a5c3ca9291095a66acca56255b0433a8fa5b314e52958881ac54aa915262c24388bec244392e7d5650a3c87b27c87425224a5412da52c4562c9))
(br 87
(br 97 (br 96 (k 5 8 0x1b289962771268fa3cad12743c9795ab664d2799a06a7) (br 108 (br 137 (k 4 6 0x12a4c8f42b2de22eae4f0f6959574595697) (br 145 (k 3 6 0x959dd872571755d27) (br 153 (k 3 5 0x9eafca747c93adf2b) (k 6 15 0x11739917bd9439395f87a7e51cac5b10620e56ab22c88a3eaba1f6b12745e562a32b22e3e47e7b6316b4bc8b95a7b5b09d5f92755d174191f53)))) (k 7 14 0x772b49c956ac93247c9ea3f434ccb192e4ecae52b11114e83ba2cab1aca32743893a46a3d6258441504712c58a44447ac54ec920a86886b150329d3da08a6ae28baf2acb1622282c91649958a4441488ce41dcd3590ea28964a1a6695ca563310278569d25d220ea91629262454e29d3309))) (k 7 13 0x26ec924c1b38348d4793937ab91751ec655d09446b65bcb1cae862133755d2745c88a4a5ae2f2b99aac1ed169590545d360de8bb6531445565195720d174948b28d9252c4c45a3e23e1f8de8b0c93aa2e9b5891a439261168bac49331458cf5562ad4b03))
(br 97
(br 83
(br 96 (k 6 13 0xa7cb50f4cd1749c58ca429ba964622b08d9a0972a49731dd11526532b26a54622a48971fc95c6d2794c7c409623aa0b3126294a3f25) (br 88 (k 6 10 0x234811d499252888b998a5c82a528891163c5b989e43b90b16d2e7f2225c8ab416629107e2991e4c943099b188a64cacfe4a5594c4f247d2b4b946d9) (br 92 (k 5 10 0x17f51092a1ea324a79949924a4a5326128112d40d9240a0a9a9b2912523591f828ba4890331) (br 100 (k 6 11 0x4e947415444faa23b90d49551416066c892ace3b93f498f91f27c7784a448d89d0f282a6447d22a3958bf28e1b110a3435b23b9518fa0681) (k 7 12 0x9d2b5593142149347d115285b4e98b09122209028f91b2b43c92a518ba4a549a7a72277232b12b0d88a641e51a208a34883592a8f94641146594084ac443112a611244a6622093147e227913147c87cacba4291e910f21ed2a8152886a12aca4423e3eea494e46562561b115041f51f2093dd4a05321554b622a4ab2a0a652927a2ac974a8ba3ca058ad9)))))
(br 95
(br 108 (br 92 (k 4 8 0x14d989a55108b2449323d3a2a8bab1) (k 7 15 0x10d09748a8c8baac33897a589745827c8b488923499d4714d17559469d25423c674884199c8d9364aa3d3a2363d91f1721a370e23d91e7715761e66a399d1626d4b5bd0f49c45937030ce3dcad2eb10d64d83ad1c6725d46324a327556c5)) (br 92 (k 6 9 0x145612444b95140d3a1469d8fa94829741268fca46b989a4c90a255a0a274979c8abacaa264849a7652b1) (br 132 (k 4 5 0x28e9d4f4c90e23c922c5) (k 7 15 0xea1cdc589144ab41422d2646d27256978f89796ca43aabe55a535909794d4424d2d94a06acd0425ee28293394ce462a3e4ae528295711222444f228e9d316929110a51a529e92d44503588495294452e4e922b127ca38f84449f488f2a3274ab2c58ac9))))
(br 79
(k 6 11 0x24e4b8a322cab42d1f4327aa795b671dc3c92a828c5b3a6c518a33593d49ca340e162b4a345c7c09b6293a56a64c1889923267313)
(br 75
(br 137 (k 6 11 0x12d4148fcd50d26b590ab2e5352965a95d8442cc596a362575197a6a8fc452510324d2d589912d63e62a226083a956b1445356ccc44b5624ca226492d4bd2b4c5b252e3f39) (br 143 (k 7 15 0x11111ed924c1de5298895933294453141a724e52a22f0346d1eb130458a748d8762645d595399eae654656328411948e0c68ba0a98c0d0b46cee1dd1eb91114a65e4c5395892ab50958d92b42d9f64ceeb790b2167750c53a591b52d1ea3) (k 7 12 0x24a4969f0b0c94267a92c6c214d99ea9e328c52c493b650b4d849ac45898a9d21686a94b541d0c2c5051b69e3147dbf8d9222c507338992b125eb7a7a93c2cee0c54996249e16771d8588ba5a9829b23884a16c3d452543ca621623a6286a6c7d2f90b25264a16b12748d916b92d5072b)))
(br 59 (br 71 (k 6 13 0x10322d494950d246859334bca3868c94e64b4f085a2c614ad93a2e7328e9646c39d2c8eb98a3918a337c7c14739589922fa978bc71325b24461713) (br 137 (k 3 4 0x146d92229cac4c1) (k 6 15 0x12342d330fd935ac98c6c81a3725434a304dc8d5f2ad46458a6d455b24cc54f50b81a668d92f5ce8e415bb14d1b9391b8bcac14a5696a58c6d33418af9061ea4e81c6d1609e81a2d0b46d475cd471f))) (br 55 (k 6 10 0x1fc1d5054da3e4188b4e50310d1e5708b4e464c0c311b53640d7f5cd43287674788b13d674199c12a83958a650d36478c9a0c5323e3f27) (br 51 (k 7 12 0x93ebc5182cc6c5b1b46ca2d07670429145922d065f2af4f1329c883315b24e57260c4c6c982428a502958a74852b494a12b53048a5186ca66614e491c0d2745a6c919562469b195732b45c91b28db2969273d10b251470da190f48d0b49481a4685b07671399ea1b17216ada3747a783665a9aa5f111826ccc458932889926cce6268f) (br 147 (br 143 (k 3 5 0x58a0c52e7a568ca8f) (k 6 15 0x3295a7316711c6356d0649636414b111e6b11e8b8d647559fc8b02374340d0bb3916bea1a9289cfe20649543b39fc8e20a7f2ba6c11ed6dd847a1a362996711c9ea674314c58c6d072b)) (k 7 13 0x3295a8b2268fc0c87b0e91a8626d23ad8a62b3314950644626106239171b40c538f9fc4591b1ec9b42cfe5f11f8183ac0cd945889c6d6f4e5032270f3f91f10344e1ec388e44ca347e968f2b91356c23c7d2b1bd1c1b29ccf69e27a878e643cfed9446864a64a1b31b9587f40e3e1b28b25a9c9826c9fe2717)))))))))
(br 129 (br 100 (k 6 12 0x49d0543d1749428e22a0a74444914ea249ca82a8ac45552f54622a294345e72a487d8994986b6428e226cb14214a33069222eb128e731f) (br 82 (k 4 8 0x4c549544b1244a95042466711) (br 88 (br 136 (k 5 9 0x29d97635835bc98a829a9319cccc53a2e99d6c95d44c5) (k 7 15 0x22e53a6649956ad1749d1594398320c19cf2b4a7297dc5953a9561d4ab5466a5453329e0b3115293ab282a674120a55a82a8b044ce6a4ce7a53a1a23e86a468b14ca74cc348826f256919567245d2f44d234e50dac88b2ad3329c5594f3598895c6c125679ec5e82d9)) (k 6 12 0xab29c7d224b518b459562adb2505315ecab54983051565692a156d922582156d956d528fa342ad3a5a9822542757998a6e4aa7c55ab5b2adaa226d172ad8b11)))) (br 137 (k 6 12 0x96a3eb13145594a46d332ad63111512c56199a5ac911199a3e4992e51ce41268b1bd1758819c270dc772cb3799a2ca346ca191e39c5d56d9) (br 141 (k 7 13 0xb9949b292a6288ac42c64687234a0909489295891759c234b153d0c45a0ccfa8ec3cce561cd4348d339892d92aac4e94e58a3ea504f588e61b49513c9d10a8b13d4962e735592e930ce1b94e4b94a49956a3) (k 7 12 0x1dc46a3e52cdc1f8f63652d919271ed23458b6111536872748cceab91755d3726245c9c58a5a6711164c472fec9cdce649ccfa4f1751e860a72c62e9b9ccf618258c44cf2b99891cdd6751c6299d46ab)))))))))))
(br 129
(br 103
(br 100 (k 6 11 0x2cc715f90f1925f0d47c939278c90d8fa944654b3b10d53a9e3b9668fabc4e65e4e62e10238c5e322374f28f3312f55c5e2313) (br 108 (br 97 (k 7 14 0x23d625595711f2759a74a714e7d20440a14588fa8d17e5594e5986b1dca32628f29d1f58a444f491c3488a473147d62950a79e8774f519598952ce26465394c5358fa945992a358fa45d0f4454ea48a7869114d51789a3e99) (k 6 12 0x8dc452f162539522cd5a5f892afcb322e929334355977270b3939767d0b348cec2acbf34ca35890e44505599762ecfb1323e69a2651885d156f23c98a3e4163289c6c89aad6623e89a2f1b2ad76a5)) (br 140 (br 136 (k 6 15 0x411f4a5156b787517e898eb7d2950524e89a47654e9318da444e932692c28da1a71034b0d6f1f4a54e53a8da1a2fa82aca9d489e46198a5da045794e46d2289) (k 5 10 0x1668f88994e4ed662e991275997e8bd0455ae251966569762949198a262ad5f05)) (k 7 15 0x8693a55ac35912f2fe1a55ce4598699dcb99948dd3cad8994e9903494ab1899e489856c4d3253a04294ad8994e2956244cb157a2549117266263e84caad5f430bcaad1b275125e5325452daca44b09498d91f2fca3a1f114d50523655da40f30d2ae229a8ab91d6491a1a82a23395884453548eb2b140925096acd1f2fd4a28d2257c8ca7a8253c155331))))
(br 97 (br 139 (k 6 12 0x29ea0ac2ad8add64c55fb6458ac3390d9a78af53d7312d4bae6a5d6d4e3157f195546497e53d5b2fdb28ca732518a163332ecc5888b9266c928f119c88f17c3e98abf6cc4c2caa6afb4b2ee731f) (br 133 (k 4 7 0x444495056ca229ec3c609b31f) (br 136 (k 6 11 0x4cc31626959660b75b12f4f5ccb3afa9da8f2b10e55a5e82acf3153c9c9f0a72c52f9998a4bd5953ca6b15b24bd921e495a1ab1162c515b4ae6662b664ebf2769685fdbc8151e623644ecce570f) (k 7 15 0x1610c98cafc93abd1b4bc5968ab8982326a2302b6ac6a8b269213eb9464c198c7c4ae920b9b5a9b1f544c198c3c989319c9392e4c92cea7a56b298a99d5c872ce4f50eabcfc21db24e4d9988c98cc7d7e364c9282a799286ac4c593939265193055e276b91635930449d7ed93261f23)))) (k 4 5 0x464b922698c448baad0b)))
(br 133
(br 103
(br 132 (br 146 (k 4 6 0x2761a63e245b2c917355ea2b8ac329) (br 137 (k 5 12 0x1514ed612773d53447d679ba969fa76b0a664dd1f4ed33a693f4ed27aac44245839fa768fa7b21) (k 7 14 0x2929dd3c3ba923150aa724e94a42b32c24a6a23492956555535452449794741546760e2b0ca5416c893a5f41546922528da1c94a674b252a31755f692ccad2296c6adf49aca8294cbe233713264aaaa69494f54d414a6b64c9a8882d4464cf5a115b45192a6dc502414c9534a295b71488a3645750fb4b2a2ae889246932f88894ad4ad31491326431f))) (br 137 (k 7 14 0x26e585799aa8a8687b0e4d392ac45115a598fa2b4a92ce4a82a44b78a2a1a663e852a64910c75cd274cde4a1dac9fa4ec34ce5a2d4589e44cd628924ea7a3e9ba644ce6569a6c4414a48ad4b32b53225ec326a8294ab32669291aad14f52a4abb6c88915686a644c92f61a6692b6563510b34891758925a88b353c9ba4f3388b2445ca7a6693c44a9a1b2d47d624cd9321) (br 97 (k 6 15 0x29cb3435434b42b6ae6994f1f1365994327ca326c7d2cc852449d9294a104529dc655263ed914f29f274c943348e2408a78ca3b95a998f92f26b1f6c923110654a58fa1b2921a96d656321) (br 147 (k 6 11 0x1852f5044dd02389321673d326832912d948d2b12b253e822c42cd05614a5499b8acac5615261ad92772129e26ca7b3ae62829b244366b24a962b34cc94c8c59a1e6f110a558a2248a92246431f) (br 157 (k 7 15 0x64d055919238dc4a0d842529b3b94f495372d937348a78fac494d44a0aa3491254b53f43d368fb6496a5e5066e2d54f8fc443263e598a1d3d0d4fd3647e232114a295b25492f649f492a92a0a4253c834951f6c89b47d5287282a8a9290a2291) (k 5 11 0x53a0d5f8fa5ab154543193495048b8c8ac5495463ed9))))))
(br 137 (k 5 9 0x25e9faac849871127d212c411f5895652ae4c790863d65b317) (br 97 (k 7 15 0x5c8fa22290cfd2f638b729e1e4a62f2b109408e2a8a824896290cf50d56c5ca1e43d3f4bdb34f29e8f12f4250228a95a4a9ec26a2a49222e484ae29aa04611c4916c85294f4a60ab99094b24521888790b9295815dc5dd156e2bab79dca50f04aade529707725e5287d445ba1e4ab644bc45631f) (br 132 (k 7 15 0x50a8aa092941497a0ac8d05219585097337b092b486aa505374869e20b2b486925154d5251148428e22a18f8594fe29ac2c8aa2b94844bc40d358952a82a19ea4ab70b395a7a4792f23e6e14f2f0a13665eb363897a0a94cae2eab) (k 7 15 0x1112c44cd63291358fb6456502829324950f4cd1721e59d656245d566cae46c93250845d3743d6222e9be059123e27b1f40a1b715856f2911f4ad0d4952f4f56e87d45495c82dc7d8f88fade2eb9909234f166ada9e928a5a9d0f102a8adc24d5f58932a8a963e45c8b93eb15c52521d51585596ca92256d9a092345)))))
(br 160
(k 0 0 0x0)
(br 135
(br 103 (br 137 (k 5 9 0x12f43497c956124e929912cb5197c246ccc4a899298c64a8992b0cd41033d84a6305) (br 97 (k 6 9 0x2751b47c94a2e50d1b47e229922247d5346d2240c244154e5995e27a8cacc9b47d4a14f3d26d32d9136416624c6c2416a21b2bf47e522469dca51b47e22b1) (k 7 14 0x3252923f1150cbf1512c6524c49f2c6229aa5e2c48b1624fa6e46a9898a13114d52f24f23a59114bd3548e86424b51095b94e93a3f339dacc8c9299d891364b126e622fc98a22b3111414bf65d668fa4cadaa69ba6e131b252a492288a3224682d45612049baaaa4c449b902918484ca3271444912c4855788d4144f52f529224a93ad9204308e6c090e4895eb1989094668ad3))) (br 130 (br 88 (k 4 6 0x9d96630caf8fca4186de22ca739cc511) (k 6 15 0x262b0a4c30d331ce62b0a7423ec398a9c9120489151244815293ad94442bdb294a22599729927c13b618f697cc4815ca22445b2b7)) (k 6 10 0x284a8a524d440ca6628495946440933298bb0c564278e696a3f315f95e15e61ca4618bac497ab25f87313a4ad4ad912f95a651f618c0abab4891a5f5d94cc53b5656311)))
(br 103 (br 108 (k 7 13 0x810c3a8882309222465e98a9459d3797a8e9dac49b93197cd42454a9a886a0c96a7a952fd631722e2ec4eac241abcb35292206b4ec7b44936af2cd324255a30c41a651758c4444ac2388c24091a4892a45d6305) (br 88 (k 6 13 0x4b51f1060e256cdca3aac9caca96c35618baba1573961841ce6661365698a59aac9d25b1b4cc444beb23c9059cad6446ba99a4b31) (k 7 14 0x1645aa247909188ae22a311ac8a8aaa89485316295a5950222291a952f24448a069a2951a82c241855d22e7325e23190a8cfd3b2a33317d44cbc99a76a8d748ba5f592e64dea297d545e66e8dcb4bccd62213a2671751d2f2cd562ac9b63856d95ad5dd2f9bc467222f2d14b9b9339f94b4fd438b863d955946e8eaec463299))) (k 7 11 0x11f086a8b2f57b0c2756a998589b31161afc2e4758f9b2c72ac9ca42849766c890a94992fd722bc5c9025595f210e63152e51cd9438bb3153e1363d91639cdd0d5fc4563170b11625cabc9f978c32ecbf27c2fe229e9b2b18b9094c63e1724c956d947d8f05)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, true), (109, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, false), (101, false), (107, false), (131, false), (110, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3.main
