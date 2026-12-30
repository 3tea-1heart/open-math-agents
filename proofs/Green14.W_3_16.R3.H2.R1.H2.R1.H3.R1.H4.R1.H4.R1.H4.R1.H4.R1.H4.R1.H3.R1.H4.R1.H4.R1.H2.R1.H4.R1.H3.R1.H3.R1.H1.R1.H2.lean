import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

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
    ClosedState 115 238 (0x30040000004000000000000000000000, 0x10ffa4024000000000000000000000000) ∧
    ClosedState 115 238 (0x30040000000004000000000000000000, 0x10ffa4024104100000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 99
(br 108
(br 146
(k 7 13 0x91aa70935cb32bc3f9079d87344c835ce2e20d334f9632cd3344d566dc9c9193149d1746d3e559b74328e939ae4895e0aa39b6d272ad238984395edb48cb18fa8244e37351666da6649d2147e129d88f1325ec7e261ed2321cbd0c699a469f0de91a6aab6b8db2f55f0b13251d3548c39439215e9214f9134c47b49d076d98227d569b)
(br 182
(br 137
(br 141 (k 4 8 0x8fce5659abfd531378aa8684a4e9a97b47) (br 96 (k 3 4 0x1392ab212f53d) (br 106 (k 4 6 0x1315553d4251507d275421f5310e4a339) (k 7 15 0x10b45cff1420b26750c8f469a555571105916a4a15453242d1736cff35d622c54a1322d4c4a5262691324155ce46d9fe2c4ab2349903fa84b13691aa51327d9cd840fa992acb129458956529046da3e7357))))
(br 89 (k 4 6 0x4ec5884d5295e84c2c85a1eab) (br 81 (k 6 11 0x11f56429e3e13653c7d3f90bfd092770708329d1aa886f38c5c17a7129dfe4d92284c6c7f92257a2a8ba6e84ab30b) (br 65 (k 6 11 0x438fa49c8d4d6c625a8d59535a98db2c686ff0f24390f6da6c4b5359391b98a44a188da3f6350dfea9c244690eaf) (br 57 (k 7 15 0x29d9d6257523e98a2f4d30485a2f3914d3d9829c96b29b77630d52949a2e6ff36ce226d4e42f8707131a6ac260a7283ac621e7b19d073894fb3107939362768b9b707b1e8c9a8c8ac74d584c122b3941c9a49d7d36c9ccd4e226d4f934dc4ed414c69a53a6e6090983d4c1e54a45dff43) (k 7 15 0x1312829aa634d4dd573051b10946f2235ef617a6b932589c537b284d9b727213a52428fe0483dbd5d2429aa634b23e8bce51b07d294f66d8f498a126b93643aeec66312d455359ea96176a5245625f826a96426d89ba43155753952c6614a486ea4d1c53736ca743))))))
(br 158
(br 154 (k 4 8 0x13189d0d51262acd853755cadac29baa34d) (br 168 (k 3 6 0x10f96aaaa6cc509) (br 161 (br 137 (k 4 8 0x7f9599fa9e87904559b79316c8f) (k 6 15 0x914c50912948ab29d90f98a128328e4c4b17f89100915484fe4d9091c891389b6a70ac92298a127f8526320f4a13483c48b198c7261c4f20c4d2a8bb2ac29134833f8e35b)) (k 6 12 0x4251313657a12da8a32c67f539179b909ad848a629b424e35f22e848aca2f4d1625ec1d396d5062d74d355074e6b62acdb48e6e2bc83a1287d8c8f64c735cc6dccd4e4e55723e2727))))
(br 152
(br 154 (k 5 7 0x6ac255952c53a870f2a65594e9ba471b286c6a3713) (br 170 (k 5 10 0x3fce5074fd214a438a731b43c388db418db53a269b2129ca0f51) (br 150 (k 4 9 0x3fd0639ae659a47270d58ba1f5124690a3743) (br 178 (k 5 9 0x12726caeb4b4306ac9d5fc8891e46865111b9395da1b4a3d1573fe4e296864da843f91b29d3741) (br 186 (k 5 7 0x19109b7f14ebf9c451d6b46d6c53a269b0dba6d0cd28cb51) (k 7 15 0x1172c5594194e9b9b74d14b36eba36ec271159a6a269b27236e0e2b2a39b76326e84a0f332ce9b272b2a59b69091744d5b4cebb431b691a4283a2627f1747d214250f44d1a534a6eb5950a90957513d28cb510dba681bcdba6d7c7f117a697b2750d514187f9b6a3aa34d1d84de9ae3a857f6449a564db2a34d5395189e1416727a6a36536a38d))))))
(br 188 (k 5 10 0x8d8e335545412cb21424a1ac2388b8d0d0b96aa242e8246e6a35d3542d43546424561355) (br 194 (k 6 10 0xcec557d5d5510a59c942a8a828aa135d2134d12229f2336cffa1909456bea89414dc9ca2a8491f50e426ac4e1755) (br 200 (k 6 10 0x1154e5512728aaa35d2434d28244c96bfd09a19294e509c49594250f41c9091584c6ebe32a489c559425371579c9ab1385883c26a355) (br 206 (k 6 10 0x304b110b9094357d82426a24107dd4b2a48a127124248aa2890d59a84cce4fa163391e5555341aaa1554b120cd6b2555154d487a368ba2aa152a1361) (br 212 (k 6 14 0x1712738126a4da26a1a1721121a1abec10be8e31346d55575159c83c932411f4454fa719495549e4214aa12c4715655d9a89aa42ac9569a4861361) (br 176 (br 132 (k 3 4 0xa69c4a129aa1aeb21) (k 6 15 0x8dc85555d5515040a12c62653a9559bea8247d1baaaeb3931b15050a9672a1943aaaa2a0a2ac0d7411329f373950cd552850df4b129702ac8a5355411c6bb352b69b97f4d4a74deb34d)) (k 6 11 0x42d89544579ae848a1aa29a8fe41538d54e6261829b1627f41f044e5351fe89a128d50d0b5464248a249c982545352c571ca9222a2a1c861271)))))))))))
(br 88
(br 80
(br 82 (k 5 10 0x2342d8de8506b1b46f2688745e6e50d1b89a2c45a0e732b645ce289aec43cc67fa76db) (br 107 (k 6 12 0x319fc731dc85a2eada3c214c61cc77274992066a1de164388746aac41d1e4f956db0c625c8738873164651c51aa3) (k 7 15 0x1576d4dd3d1672520c71135415150b2b036d64672730e6b4c94825b51b3325e9cd65535054845a26a7329aaba372111539c94aa216a18b44124aaba86559ec4c328465e88ba372743cc492a3e194bd16a7a27c6f2af321bcab988859068aa67592db852fc90e653d17f3143c242ace64590a25a731647a44c833f8929049e8b5098589c8f24389731424e25b8b737cab1aca313145e4aa195b839ccaaff)))
(br 94
(k 7 15 0xc11721e5220e5862e531172988aaff30cd738d0c4188f618bb9196b25b5951c270bb23d864f97483a372331891214b09e5050e890a6265244510c691cb491a8f05158913fcb921c43b0c725b57d695150c35ca7a55cb4aa10e9f186a735cc138c9c8992515531848df1466fa1c557f87b48c393fc6f488259fe91aac7b6ba34245092ea669d92d415154f48faa309a39074953d91891424b95b5614f5ff0b)
(br 143
(br 95 (k 5 11 0xaa238c73521298848eb660bfd099294e36e268d09f3fcc13987329887599b689c9c7f) (br 139 (k 5 9 0x92ce43367260a0f510ffb6aa28d1225ca9e7f9399187b11c8f61906b719a89a770b) (br 150 (k 6 13 0x1e6dacd2446691aa54f52519a92ae427c734e68e9a96330c835cb0a544c19e93992c9c20eda5b5734f20e87a373116e4e525438b94ca52ff) (br 183 (k 7 15 0x4ca0a650f57d2aa58529829e4899fe5387729d228d1374ee162e56e5f64e2451a511321192742cb73ca0a20b275450b2dc2a6cc522dc662dc7a49cb7238475450b2dc6224e5b9e4a21e49a29eff2dd1a0f) (k 7 13 0x15b217876742d22a94954912e52515142eaab69394854d5b5154693145529828b0ce529be97d234919297d414439fe48a3492adc2c8822a99b0b28e1484ac2bcada9287fa4e61904551129122a61d5b9a87713c3fb6b34b928e6d3d)))))
(br 150
(br 59
(k 6 10 0x294cd35c91a4a14eff24f3f85a1e4a63682de485a4298a0a8db0c5b5ae61a4e36d07989279b8c34c64a8f)
(br 45
(k 6 13 0x143b6ced276145cc953d13d2dd279c982a6a4b1748435d1749d3e49d1e35d276fa7f0b0cd4c5be60a72a697305155a6a629ea8660c3c618a1d1e4e9292794a631b)
(br 76 (k 0 0 0x0) (br 31 (k 6 11 0x59c1da136c669fe9397298ada929047fa5250e4e56c874f4b987a0a8bde443a4e8f1a14290e479b6c3) (br 24 (k 6 14 0xff488912a99a52de46694a8f11e52b0c290ca2494a1ec833687323502410f25924a40a241ec894bae4334a54f6f220912187791048992851a5c31a0d7285) (br 17 (k 6 15 0x8720c5c8a9d46629ea4a8514e336b64190746d439897246eda50e7a1224d2e64a410e21494e4190f5ca7a27e4a19a6b90e6310c6b90f234ccb3286a69cd2520c50e1e5fa449b7914f1352252946c3) (br 10 (k 5 10 0x10717414ab4a435ca5388aa4685548883194712e5314950a4114a51b0c20e2e42c7f82a528f) (br 3 (k 6 15 0x1432cc8317e5593e438ba3291a448ff4fcbf43d2241de43291a44922419042dd225291a44a3c52b0c3894e418479fc4b9068294cd75c8b58965ba475151e6229c839e90b2de4a85) (br 66 (k 7 14 0x26e539077914a94a246694a710d71fcde4b87b18d06b90e241d7d41573b511238890aa3795ce74419153fc8ad5eab912ab8514d484df50c6bc1d0fa8a6643e8f311be6090b2de0e4c6724a6873d27a685534e616a196f25) (k 7 13 0x48d4341cdb2cc83216a88cd246da5b5721236dc295150e621c4550a67a42c5d929044488d22516419766088722431a5c833684490646c1cc150d4d494e620e8bbfd3f28683a370f2fd237902bc59432ecb3838d7999b641a3c4890e4794ac3))))))))))
(br 157
(br 45 (k 7 13 0x8d2ae9fa9e878a32cdbf5b10f37eb7b3061d6e869aa1646e7456e864166a4693f43e17871a5318e2b6abe82a1646a4e3d22e158f65f93758d27a19be7f0bf4fd0f31a4627d463598643db6d70a36b90b52986c1) (br 38 (k 5 9 0x11d0b26a6e64ab0ada8d22691a0e8795b4c6128bd54558d7bc9865bd2745d0b052862ae6b69) (br 31 (k 5 9 0xe69c93e650e6495319caca6b1c4891463889121cd792a6e5390b4d4a350cdb8998677) (br 24 (k 5 9 0x2a99a52d842924b792e4891252cabe4f40d44925b0925bc98677) (br 17 (k 6 11 0x1134944d5fea7a1e83a4f931068389135d0792d7c46ad2aaa0ab2de4c32161482d53535329551e90b2892730cf214b3948d4f46887d0d5122aa88a2accd6d224f171460a85) (br 10 (k 6 13 0x10bd6c953d4d4858e28bd543d144389e4584fe38da505131489ae52a34468a282ad236c9114ea5334d7af8554c5274249124ecd35c46ad2a5c998677) (k 7 14 0x4c56120aaade4aa8f2b4e4cc310739a4a9ca4644890c2d0743d15af87f42f2655505bc987b921683a1e918898a93130e279d20b651395554d1224e555acb62a1cd4ca22f551e87fc2ca210e736f4b08e29894b392632353d1a4f46b90f254c4c33c887d0c8a8a2accd49a8a351b493d5bc85a4f171460a85)))))))
(br 171 (br 45 (k 5 9 0x1bea790b8521689a128dd6458d0946ebeb89334310e61c5cbf) (br 38 (k 6 9 0x42c42e6eb79ff2318621e1283c947f91e61c4c99c6c91a4a4e62e49e2624a8bd549ca36162873351e3627b1722f6f1460a85) (br 31 (k 6 9 0x11549cff4c50741461a4f172666dc4c9994e9ba622867129e4e1870927eff1871541e4a4fcbf3fe2677) (br 24 (k 6 11 0x52bc97265112329fc810ca279ec21cca0a91a829ac791be6d091a375b1d8524194e52e263fcc321e4a77) (br 17 (k 6 11 0x3fc632eca52479324a4194f5f27a92de4a79fec30a59c912238b750c2fb789e2e48329c1f13ebe56d13a788745c89aadfe415be85) (k 7 14 0x9ca9a9ba7e9ac2c92a0a98a6b475444488e0a45b150b7a6a16829254fc9fcc51ba39394953191ee444d226b9864394b9d1124c9133c8b782d9448d1b4f45cc9527cda6242c93c4d15c28ff44d27b789ca46650a3912349caa29edf569ac94f37c48aac7fd7e8649c47b0ca791f1328eff8ba146b8c38b879122651b5565bd171460a11ecd30c4c9129115655294ee15)))))) (k 6 10 0x564b909e2ddfe53929caaf355195aaaf369252beaaa30391989444cd5f4d4b798871d8b2a7905bcc4b98b8a305)))))))
(br 93
(br 80 (k 7 12 0x15c8b889a133d225fe990d73fd094c9bc449328d212811352352742dfe4549d849251ff136baac5f8d68292354d470fe55c5c358f25fbfeb64f4392fc6b3893d4c485d0d1b89a941c52520d360d63c9a5fe56c791c54ab7) (br 94 (k 6 12 0x3491a32c84211b45113d4a48d1349396e46cc4825953d18892cf44948329a0931504a2790ba9094a4c45565443a94f2710468d331294622350b20aa2288a522ce289) (br 143 (k 7 14 0xff21c43afc970e25390628e7fc5d6f4b4859469a20b2d146362064ac31174a5fe43a34296623fcc310e6186482c2489906cd2950244c51348c30a243a04e22c284a328110692d04f2d510949d1385a2e55c1cce2288fd86186831663f4388910232cf5fe2270b2272345c1e4512d47ec327aff1887fa0cc0aa31334a6426c7f25c6330d234cce223eb6634552350626e4a26c472528349532b7) (br 150 (k 7 14 0x1867f84d6688ca624d52a041347952c844091a55826a054a42904b29aadaa82948cd409442049a53a4a59047a0451418521d9a4295022d96e20d8671098902a728d86469564848c9c53152a24539468294341d4ab913f53c4f6186f23d9a1295cc849e99a909c4d299) (k 7 15 0x8129c538f2a0a94b720c690d74654a4396e1bc3d14502711561c54a8926220a7a9093a268852163f91b13494619aea720d0230ca52d8b730c618aa4689e9e54a8516ce222641a04713486f0e2a5113529dd13570ca4186f9bc9752ae499)))))
(br 83
(br 94
(k 7 14 0x790f21ca16a89041e4620e483312162e8ca0e4f25106323c853c9649b234519063fc7b175164d91a711274650b2364214b1923662174a538a2482838cf4f2898830f27b26e4228a6444c37cf4fa1bcffb68248a27d21479ac885072619e43d9c54ac1)
(br 87
(k 6 11 0x478890fca3378f62db0c449228d41c1742712c7b1bcdb2d93646a641825b61a66399b64597e46a0ea5)
(br 143
(k 7 13 0x8ca0413502d51b64da344d85b398866da2699a9422451174f25c8771cd221e4652150226cb9204d523c9152b0c2948d98a329084d0fd020c6c31cca24247d294c3388c31f5122269097e3396c3f5ca7c618f636c9f45c674b46ddc4669b7412166d93e33a2e96c8466a2646944b626c5b0fe3291e3c922c31ec971fa642d836ae53e44c972fd4ac1)
(br 150
(br 59 (k 4 5 0x334c12445b1319fadec3) (br 45 (k 5 9 0x3c9124a572a89c49ea4a5c8a3411869ea532123282a7aa89b65ccc45288328d86c1) (br 76 (k 0 0 0x0) (br 31 (k 4 7 0x58d5310b3323c433426db0ca3) (br 24 (k 5 11 0x8136c9f234a507b26cdb318db218a5354e64186320c4e478ab224831e5864d) (br 17 (k 5 9 0x9f36c495434f93d4a55618c43529aa410812e4c12449b790868d946c3) (br 10 (k 5 9 0x335310c62190620d0a2acd539946411223794a4f91227c8942b0c204c6214a53f91a8f) (k 7 15 0x8f2c68db0c4f88a46a0c4093e528a27328c6d9222e4d73fccd99aa61364898e862ac8d35448b6c861225ca04091445d294d53989b244cd4184d91a6a9b66320c4e36d1e26325354b1d5d1b619344f91a528711e452b046191e52a449a07))))))))
(br 66
(br 171 (k 5 10 0x238feab1866b97251916811ecdb08f6188f89a948d) (br 185 (k 5 8 0x1c936c31ec37a9426c8f618e69f07220479245361127323aac8d) (br 192 (k 5 8 0x2ac511ec61a04db10228913609129f25261a948d) (br 199 (k 5 11 0x489123caac609727b136899ae619225ca04db0811e489ac8a23ea7c1e4e64e5156188f89a948d) (br 70 (k 0 0 0x0) (k 7 15 0xde28b0c8107330d023e99a4891226c1d3caac408a27f9ae144e61e4fa9f25222e82a2b3946d860e27939a26a50891e556288f630d021ccc344d4a0e7311f43ca953e245b7c7186558912e502414c350d13528a3b90de28839144f6595026d8391441c9f53e4ecab45d0552eac22479558a2144f626cc3244b9409b64c4391f53e20a710f2810f28ca0b312454b9d))))))
(br 71 (k 0 0 0x0) (br 157 (br 38 (k 4 8 0xc1244c31210e6512d512468db234f2295825b) (k 7 15 0x2646f17edb10228982ab1ecc30db27ca5234891e411909212e6622948d0fe279b6379be4fa643397eb907a3c91a893884fb0c61a1699234a2294c36096c2acd533499296ca988bf3d986294334db388db908a29922ab928e37e7a79304b6311562ac7b3193f899461bd861aa4c9366d98d131124d93ec328cb63f)) (k 4 6 0x11342455b34910913f8de27adec3))))))))
(br 78
(br 80
(k 7 12 0x14342c6147d5852585936871bc4d9ae3491920c34a6c7f43b5509226b987f45c4898c9b5ce7a20c99c4eca1fd19ad96d4647d064914262a424d73fc9f9ff1385aac7f8349c53723f254d94b14505599074950b2bdb6b7)
(br 87
(br 95 (k 0 0 0x0) (br 65 (k 4 10 0x710adb0e81389129f4647f26c87) (br 90 (k 3 7 0x3fa3285b0cdb2cc9b) (k 6 15 0x7a7b38a6489038a2e37a32c32324fc4ca3359ae4d8c34cca326c8e810fa8b8c483a4a9109930ce22c26b9bd07496168c96e51))))
(br 143
(br 72 (k 5 9 0x8736cb71a43c8f65a88b8a34d4951b619312428adb53d6d97e4d) (br 76 (k 4 10 0x7f2dc9f6190e5b11661b3438c24b90e269) (br 92 (k 4 8 0x1b62d8d29f21487236c30a248d2eb7) (br 68 (k 3 6 0x7d424791a434ad519) (br 56 (k 4 8 0x36c7d1ec2dc9b1fd0242b0c3ea7c69) (br 52 (k 2 3 0x4d14513) (br 40 (k 4 6 0x61cc5133fc7d1865ba32cd) (k 5 15 0x1053e96ccdb0af2a8a622690a8ca0441a4b41085136db27cb7465032105b2fcb54086259))))))))
(br 66 (k 5 8 0x2165148489a4a81102691866d8c335d3e409c43e8d23899a890e2b9) (br 59 (k 7 13 0x17e8113687122238fe389029919a439feb7035408f244842204794a662ab10242cd526d0e1c4814c8715b889a042111294cc5579d08b2cc831fd324384d8fe815596f8f232b0aa2a08ab2de4294a638110e22cb34c8ff5b92555dcc66b02b8ac2a8a8220489354b74a66216f31108e365) (k 6 10 0x12523292c5484a62496433d13f0b27a56e621c6da485312266e1c48927a5aa6731466261c4214c5215c9a490a4a1725b8a8ff85a6631125619aa6d881224792e4d24d))))))
(br 68
(br 133
(br 80 (k 6 15 0x79599b6bf8ec6d8f24d0beb12b8cf55d9ca2a596429a9354553d6aa9a2e6c0ce54dc8c4c2f4fa5647d7fa12578ab2f5232524b19) (br 72 (k 4 8 0x26f5544c712b65ade4899bf19494b9) (k 7 15 0x8d2275546466a12b0af21e67a8c88fbfd1529b574ecbd29b3d46543898415643da2a7d424bd92826aa3191bc972d57321089c8539aaa7a2e64a296322aa8c99a89c84b9497422947fa4f2d1465291aaf2f72211a8cc7c2d8a28c91aaf214bdb08cd4248da89c411d5e6067655c7b8f95d604c4a6a38d55216947a20e92abf2227b3b2bd1f8c8b94652548466d465a0b6b9334a228cdb4688d5a8774b55681)))
(br 143 (br 140 (k 5 9 0x41d575851b37c6fa37a30a45799a8325a8d8992f5beb9) (br 147 (k 5 9 0xcd11a711b64b747311b737115c2b3696a0cb59b71325ab914ba3a767f9b72508350a5b3d) (k 7 15 0x44e43554953d17252903612449ea8487aae9fa37312623913b90a624891c56d7f26a4a5c8c38990620cb9c4883bd9fc144d51e4914c66a969c41c5257fa9e8494a4dd13227254c66a8d2726fa0e9a85c9c59d4c58528a5a5a90944d1b51))) (br 153 (k 5 7 0x14a48a14af11a90af52d08d9090250919b88a1214af2f6c315) (br 158 (k 5 8 0xaf1fd35286ab9be92c65552a32d2aac897a57afa96a3329) (br 163 (k 5 9 0x10943d192f52d232c2a4ab091964585495614085125d22232b328d4315) (br 168 (k 5 7 0x89cec9cabcbd4b496a7f191654b4bd236aa50d6155cd54b63315) (k 7 15 0x1354649dae69695f296858d2869ca4a5790a245215ea5a143612469aa5a9dc644ee33558ae5cb0a62c8a4a5c8712352724b196fcd7791219d90a9693b4648d232a14b62a7f276969134e55e14361121a1d5449e86b0aae8d9bf198ae0c4957a9da5a2c34324a34c9c9dc662b6f12746642555195850250a63651254655e9d9195ea5a554a14b4b0a342852d928d3274d44ee7ea7a1e6fc662b5b)))))))
(br 138
(br 63 (br 80 (k 6 12 0x264b70d248aaca51662d8e6558df5352590925aca1c318e6a19066b0b3b6a3305102469215289b18c7320d325b556294abc88992ae4a35cab49e331327696aae294b757cf444d56bf) (br 96 (k 5 10 0x810de5fa2645a9422c5d1ad131cd4a5fa344d93e328691749f418dec304f1ad0a3baca5fa5aab) (br 72 (k 6 12 0x5e4714643d90e4091a5b94a8522c618ab10441b0c9a42cb46a92e469065fc7c6196e7708d4197eaf) (k 6 15 0x20d250592d8d23b95e10c8450eda9e8b28ca42b08af4cf22bf9214f59110b619b88d2fcab8985f90595564c0c264a811365f83b26c8b1bc834c9c45794a23c471cc9b242974c88b5b90648586b9)))) (k 6 11 0x17a42a345790a4ee6e2bd09928af89a04269826913e1ec87378a24692e711251c65a2ac471cd0a176765e95e9113e2bd6e5297a28cbd244a2294b74b92d4eccab92724f9394589b3995e55946a1))
(br 133
(br 43
(br 63 (k 7 13 0x2cc26d025e519489190cc5d1e58221c79508609227fcb4af28722186a1db6fe4d10e4d89730c873985b2bcf6599c430c8b208662e90e66ae43c879174879ea53250531dd164b8974d8e6599271dd5713) (br 146 (k 5 9 0x1094cca9a664b5334d71a47cb74e76a427424d0a36f95e305098fcf529) (br 92 (k 3 6 0x4f9874d2dcdf25343) (k 7 15 0x94bfccd35d0949d190b790fd3d8da32a783319532ace661946a1db4244c6a198650d5558466c64e37f09f2acc62ace6a198651d6c998ec4e59141535b29054d491a8a521831f3fcaf9e92954491aaa3313))))
(br 38
(br 53 (k 7 15 0x2f4ab36c6d956194912f726104db2bd6b41ec6731166a97a4f8f658d56285476d98cbaa0e6dd0c8c959424914a64a4b66e5cccc0ba8b23c974f90e408de46943529aa55c770ce6ac7c5a8deaf6d9630de4fccc7355c4c52922494d5d08b515887216ea2949f6d95ec3) (k 6 14 0x3d8ca2388737889a6c9f21c8b5591a8112e71242389e41e5864692d5594a57a445b54d585294e519828c319861c15199ea262e8f2c113e318e65996e49c7326cff44d56a1))
(br 33
(k 7 14 0x4ec9b30c30d364788e59c7c61936690973c847669dc1c47a4f4e666abc458e64da8492aac2448e2e96a12e509c4b924f37133485855567282a6a8cc4eca1c53717b13186b9a89655ec734e45ee455b4dc5095f2515f139e82d97a579c53727a8cc4cb9496526b)
(br 28
(k 7 14 0x5d12e7921c489823c8ec18684cf4f230e0a710849e45d9ea53252e48c972cd1aa598a5245862847755c4c3c94242450a6f3d0c38fa2e30e4f6d19b1938876544793058d5347fca44cd433d6149ca129adb5198994d37d43584b0e156d4657230d5350ca34cd092b248a133d4a64a6b)
(br 148
(br 23 (k 5 12 0x56eaabca329eb227113ba0923371fe5e9228cc4cb94945c8b9496822bd2244dfe7f) (br 18 (k 4 8 0x89a4a5cc7d2d2763d96ca6a4aaf172bd) (k 6 15 0x15b5fd3710e82ae5251ff130bba7684d55794653d644e249d3b9b94327aff2f4914662616c972d57252d33929ac3591950d721493b9b8bd2451989a4a1b)))
(br 158 (br 23 (k 6 9 0x55c38a6e89d951711caf2663c98218cdb28cc33893911d4b45caf928c31d9750ac6d4ccdb2be266b) (br 18 (k 5 8 0x5087737122609432513e57c4c509c496829494b2c4e3e1c481244ee1c53744d9945d423355e7f) (k 7 12 0x669fe848c1466daad9c4a9a673711e16ebd4ed3e57a3f2527e3793b4f971674c18f9fe1bd5f130b31c429ad8438c39f8f271b687354d334b51748e6e142969e4af25a8b94257dac8f928b0a32c8ae290d953b2be267f1091836d56ce24ce6e1ab1f3fcaf898813064a55ca14ed5b2473722f2523e9dc4caf3f84445d0f48e6e247371487917487182509221d9ae4a2bcce9823fc7c3fbfe261b))) (br 146 (k 0 0 0x0) (br 188 (k 5 6 0x12d2e45cc851906b38871149099b92d535094d57351) (k 7 15 0x10738aaa5ca272111350a768fb0a4eeab3926e50521644e25ccb43897289c64898531a4c125c911fc4b4d79d388710d73744cb20e32d2f7225554d505094d5721833744cb9c288ba04c148535b08d6a7e7144e3351)))))))))
(br 168 (k 6 13 0x3356e4d4885b2fce2234b52fd022fd72899838d07120d2944d322fd7260955392668990616c832d5873f) (br 158 (k 6 11 0x12325a849825524284e3491cfc91986291865b53e60a0c2736d6a4917fa2e244a184c9427cc384a2f3711e93aaf13) (k 7 14 0x334bf20c45e0e8d9be9c88348c91c149ac4d3e19b2d25b6f45d866a88ca6b053356e495354b452c8539da91727cc335496a4a9cadf424d1fe186712e48313642ba82097298e345c907a74fe0a25cb920c796697e4e535898898fc2fe628cd745930473650e246d3f4b60a26b6161555909278997f29)))))))))))
(br 109
(br 108
(k 7 15 0x13f0f0a527d2d4ed259bc1c87956499461276d4f84bc86f24550f47d13b0bfc878a1cdd5b255fe89a3c43d139b9279491e47d5d43d154b52944d79555feaf04d65255c9d3f8987fabd3f49e2a226e12ac4c5214b5c2a8a4e59a6b4d24ec18781cc67939168fbfe0e245150fa43c4e06bf14e89aa220649a2a48c9c8787139a0646a8645c4c8aa268fbfd7e44c9b4cca35994ad5)
(br 96
(br 88 (k 6 12 0x8aacb39534be8f252aca8aca52124689a4294829735598ad5496de489a16a6a4255ca3484918adb4c8ad24a65a334a5204851497d5941a4552d596ba4a6f33d24e899034a5ae47c859572d7098725) (k 7 15 0xd720c378b68f92e50a7c408de5293eaf13e6b91e41936c3125708fa66889afc338e6af35c97a98df1615bdc26199a89c7d3329a82aa7154788faab2d46493a0e6bc852521e5accc6b95e93a1e465435f907155c90b47d214e4272e14ee3e8793390d949292e5f91b157f8474cd075590f3fcdf2fc6f9dc8f0df5fd1ca7a2621895494de49d7ed710692a5e5293))
(br 97
(br 135 (k 6 14 0x9ea629d11eb11ae0bf2dc7c26f314f6528ac0c4896a5fabc854e8714d50b1549b0519c4911b652e149890a7a9894470d54b51e5121064d89eb71465ba3cbf58d344a5268a9314ea16d5) (br 81 (k 5 9 0x4c53b04f27e2a90a0a8cb5caf2ae5796a9090b2a49b29e3eff) (br 87 (k 6 10 0x92c9d4f0a71f24a5acdc5a932ff23c8f86f4096a5f91e7fd5c49d373fd29388911225b2d616224aa47c8f42d032fdc34d11540d4f09a9496b274e91eb7) (br 57 (k 4 7 0x49c9c8aa3281afc8f35cff) (k 6 15 0xda7faae852ae6b90e931fe5fcb48ccec8f96e35447d4e5f91f5b8a73d92647d5c5fded3a14e06f1f5b97f575a55211ea7669230b78fa2b4d3552227cb72256b03)))))
(br 102
(br 88 (br 152 (k 4 6 0x2275d159574ca2ad539691579) (br 150 (k 5 7 0x47c87a468fa2b552167f8a32462a81db420485be87126481b294b3d) (br 129 (k 4 8 0xab5b4a23c926a1cd579) (k 6 15 0x1555b426cb7aac7d3b59485a3ec8adabccd43fc4d16e4297a4e87a264992124c3db2a7661c534be3f3d11f85a0e47d2789ce4879be4ad27498b6b29559d88f2de3f15)))) (br 83 (k 7 12 0x8f893c9a8647e272758c49a3f3f08547d061dd1f318ab23d26df156214f23789bb7cb73311f2d8ca498de3da8c1329d132b923e3e4162647c8f2ae3235d1f8ac0c3d91e5190e4989d146ff2e4de5292eaf) (br 68 (k 6 15 0x4d6168a939485314f4a205589ce6fa82a32af23c379059ca5ed710b5c8763892aa3146459268313220cd549a5c79) (br 78 (k 7 12 0x4151f44ce19a9134167254489a062a2dc810cab990d8449e3e55d6928e720caa0c7e425a5b9245a51e4658adb41f5c2485151ed020a92215e6f96e712fa42d844896444d5e42a0791289354856b23e824851532cf49081460683a0ab72cca324caf8fa7b31) (k 6 9 0xdf2bcff0775b887cb53648d131cc9757881146ff354b949c2c5789b28cb93fc43a4e2a5792e47337abd271f07325d5e136992a457a047fa3e6fa452715)))))
(br 107
(br 95 (k 6 15 0x39a064b8e148a4ca382464e819fe87a2c732bc9749c541cc8b25d266b115578f25708b25c9f38a8e9e9525ba7423cff4b93ab1) (br 106 (k 4 7 0x4a526a3146a742c123032853a53adc97) (k 7 15 0x1294993a99a2a92abcb129c455054655f43d2f5188b28c99a4b034f93355d154955e8396c4cd154955e53896a2c49a2a218ae4e962a3206a714e99a2a92abcb6511265890353881a2c732a458a8d3e6511549a523596253aac2bc8599a4620aaf43c8b2deada8e99c0d3a13e47c0d4e2755312242c0d62b7)))
(br 66 (k 0 0 0x0) (br 95 (br 88 (k 5 11 0x22681ae4ff16e7091a9124e81a2a3b9fe8983ba3522731227911e7fa5c22c8f5c9229d) (br 83 (k 6 10 0x1171f25e262262db268b49c9d3f08aa449729526df0f62d8bda04b93fd26af097ca6268ca0e33687294af127138fa2b03) (br 78 (k 6 12 0xd27fa047d1e490ae440a624a4d21a5fe44cfaa8a8647d1548572630914990271092a0e5b5a50f2850e4faa481a4647d22a782450e4f91f0345572b7) (k 7 15 0xaf40c21d1621d22579254ba4c49a4a91a42829fe8995c3fcd54a8523fcd5389235ca4a21d471ab278990f40c41c7b4bd72948c9c9dfe8b11652b7c354e2949fe5ca26910df43abd2624d131723cb7c87a268cabcaf1f2065c903414b948526929251225796a4bd7292a4e3e6b04fa2c735c8774892e21eaf1e4a925c54a451225cae11639ae439a44970af40d7292a24d715)))) (k 6 13 0x23e7fa8c6f2ac4148b4f94648a0e47a4d0b11624d46a717213adf3fd365592e2849d4a53e2a4498fa3ba0496a454eb513a94a1649acc2449b4e94a5c93347d4eb7))))))))
(br 111
(br 102
(br 88 (k 7 15 0x49adcb32ac0a4ca3c9666b9460fe850a49355d6c498935984eadd36274ff6b94671043cb663195263f9360ca4ba4c7312e9b8d9461e5fe4788518c4291e9340d56a709b5ba762dcd7918857f88546c9b4550355cdc2dcb6558654b50a8fa06b9) (br 133 (k 7 13 0xa52549b2e55b0ff4194a0ee833fd323fc6520c418ca48b5526a7132204ff2752652abc2868314c6ac8d333594e4e93605b8290628a9a8113a9949adc205aa4989352a8c4e9654f41ca9c9d428a31fc9ea14a79684194e4ade42049a5392b9312aba89d26ab) (br 143 (k 7 11 0x870e24092212e53d4c5993653d1d2370a4c3548f1a491498c11e54e3847944a940b68d91e28a4c7920d4e991060d53871a83538d64e89d1ad3627566115c6d842108340922d52f25b4a7b2a2b1b27526b7) (br 138 (k 6 10 0x1fe8748c53a946aa4c0a27f90693538fe4da641fe06538d69695e155605032bec28124526b72325c87f306065387f968511064aa04c124526ab) (br 83 (br 163 (k 4 8 0x2dca5354991ccff2328da4ca3) (k 6 15 0x484245313061e4250790903356333d1267fa245ba7490a337920a83a128cdbd1b21e81a4282a37651265b9165189355d6c8ca0683a1351)) (k 6 12 0x41d2b49cb0a6247c3d394242ae3287a3611f1949d0520b232327fc84b2a5b1b4984a8e241a4cd733232244814e9fc24cb31e66689))))))
(br 106
(br 93 (br 94 (k 4 6 0x1313fca32328f9fe8db8509) (br 143 (k 5 12 0xa782a7e9c92f8d90585b84a5454b9166918b33fb62c69470921727) (br 73 (k 5 9 0x34a6284a049929452a62849c421ca385a467fa0a8da12e1) (k 6 15 0x2951513d495c228905988e2414b49529cb8470e05514c4b526885a3282b8471173414c4464cc791b47f5a4b528c622054121691a0ae14c47e49cd70874bca38596e91a0ae14c4b620ae14c4ef2d)))) (br 92 (k 6 12 0x25a9ad44d294a3e5e89b0b146ac97f15146848a92450994a2a28e3e8917a8f97e25a5ea1cff20546a7) (k 7 15 0x9b14e8fb8455c9c85bfca7a168a9164d95b1c52521c489b533087415c2849367fa0c954990312e4aa4c50a06ab22d3a24c4dc7d2d53adc0fe4dade3e8a85d2552644acc0717092293496522dc9d1c284902448849fc732449d389279292a9328e3e224811c47d0e291424a58a85288d2dd2f48a4ca32ad4ebf091152712665228e1624ca32ce3e24e2a9b8912a51222499164a928d4ebd)))
(br 107
(br 93 (k 7 15 0x484e11153fd4a70d5507425312524ec64455fea1ade426a63fd53274e36d1157f92382a0f5b1054861684a4e8aa54a9a662f4e62d90a5195ea714a5893245507157191c265428b12da1257ae424d0746449aac9e9fee1aba52579574a57a1fe479565cc2d154665b25) (br 81 (k 4 9 0x2742753e10f034b44ba14ff588bf52956b9) (br 77 (k 5 8 0x7f29cb111e2d94293087c0caf4e8d6244af49962b7) (k 7 14 0x891ac9d29c2d96e5f82e4ffa1a9c895cc85d4d7a4298c5f94e21eb72653b27d3a44c0c1fe479bd3e2d94e5092e1fe94994a10af29d259496d6e1bc8d25c46bfc549948f5e8989756dda162eb62b95357a4b295fa4c40c872bc81539124e9250caa7254af4989493a8aa4d7e5c9cc2452696942122934dc891331ccf270a9d7a14e85234859e492a456214ebd22c8588725c8f5887353a14695c8b12757eab))))
(br 76
(k 0 0 0x0)
(br 94
(k 6 11 0x27cd62ea0a930559e64e175c25792f7fa9c7095e25296c854b4bdfebb0854f4469c46d70922b115623c4889128caf38a4b29498712e62a0c681a36399568b24ca3538ab21cb911a5ca447925d62bf)
(br 93
(k 6 11 0x4a51b0a782a322ae36e126c96aae348ab49942ff0ff70abc4a956b911a48d6248d5309a2d8eeb1438a52bd2f0e18d95e8ad4d2649c84a4ca155afcb7)
(br 95
(br 85 (k 5 10 0x2c51524a4394e5b8ae2c4a783a4c8494a224b15cc0c4e9a48a962a1) (br 81 (k 2 2 0x4a4a5) (br 89 (k 4 6 0xb115e47a369327494a2a15d264253ab7) (br 91 (k 5 7 0x91c7d434b48497303129488fa14e4a9b61246c4925281708e1424ae93) (br 73 (br 112 (br 141 (k 3 6 0x41d4f59d474a523) (k 5 15 0x12d8f898ad2a8adeabc7d2552d3983a462831f4b61f5312a929628f246a9a1f29)) (k 4 7 0x1294391a2ac241d94e9111a50e528d91ea5)) (k 4 12 0x6f0635388fa76118ee509cd2318d0358a1c8d))))))
(k 7 15 0x5caac831fe9b136b305ccb45c9a53b2855627ca14d95f0b47c4a5fe1355b5949f51d51232b0c2d3d243297085d2554a594ad9066b4bc331feab93d569308326d4a294c67f847a527fb852612ae13fcb94f92d55cb93fc1cd0b3b0e13589e9340d56a70934d86f24c32a7c478caa7122468ca42a06ab70842b842d104551269b245fe24c7949cff27c4fa6d4ab1))))))))
(br 107
(br 97
(br 129
(br 76 (k 4 5 0x2749f2a4bb13a5d96279) (br 175 (k 6 13 0x5c97ea32a45ca44244b9384713f92b496de48d15ada74535394ed1c495394eca42454d94a728911716cfe0ec5147a1e5bc7f3797eb10fe4e8791451e44cdebb) (k 7 13 0x304d5494bf17644a527914a4f54e948c128d624494f5d88a9fcaba1e8ba9c8baec578b2629aa5a5c94f2748f1e45b1bd7621298aab4d4e5259493145d0948e8e272a3adc9b4d62a4949a96f8b9e9b44c4a92e489288bb389255356235539535c260898d35614e4d54945cb05153683ca3c60a4b292e45da7a8ab548375)))
(br 135 (k 7 11 0x276852f52d26a9d93d968c15eac4b0aa636a7a4ca4c9e898a128553a745bcff4de865b896dbcff4de9a205416a893b0c545388726d8f25b1718cb64ad173f9435d56b584d539c2ca68ae4ca5a9d97a60ac329) (br 81 (k 6 9 0xb12ec558b6a68919fc32956ffaba15290853f93a0fc7f5887f53cec0b78b6862a909a1494d55362e8ccb4369155f8ae27cb693) (br 93 (br 94 (k 4 7 0x454928db691ff570dc7f8a555c845b) (br 150 (k 5 10 0x16c8b9feaca0a9ea2a6d13d52e4aab8b690e848b91785e2c99) (k 6 15 0x8f2ac6d0f22d8fe1c25b8aa8f5fc85dbd4f11ea78fd3f1fcffab89f9ff5716ee68506d378b62b93293))) (k 7 12 0x9d0935e89996a769117a49a772117f5714e4eaae4f03da4ce65b24e1945b2fc36a324cc9e5a2ea5b1bd2d6858b1b4994998d70c5fa3321316a9929c9ad73f9d847dd5b70ef5f2644994e62d372d8f25fcfeae7f)))))
(br 96
(br 88 (k 7 15 0x90cbc9f42c468de42926528a540d8440cf65d9262ed034cce6248ae2ecca24d0353155195852ab792546d4f5257092f4e561528792070248ca41fd36479034cc7f4f92e3654737296ab9294b5255da663848d24d464a61eff) (br 94 (k 6 12 0x42c6b26cbb48c935f453976498922bd4c1bd23479942ee26ad8a5604e15392f92ca425d764f94e49a1e24b214dbfc10a8b26d4e26db337) (br 112 (k 7 13 0x87a6c9724e8792e15c8ca46af1b525948bcca67a10f9496c6f99a4c1fe93378f64f9024b8caa706d2267149916378b902d1350234a3cb63290a4b8855291abb0ff23d2611e933d896a3cff25d4a32887ca541614a6a83615e51ad9) (k 7 13 0x11e9b13f0b15e4fb647f91340d3e37a9c4d9cc4f94ea317242dfebb0ff1fe5c91e9ea95293f881a954e11e58652a56c9ecaba165390b3fd76810a3214fe4b5296c9768d1fe6046994834872711749520572267434e56123c428ae83a66b9129a193685bfd4a93))))
(br 93
(br 146
(br 129 (k 4 5 0x57d0749cb6a625cc5c3f95eb7) (k 7 15 0x42d47275151474bd2655a461435f13b6f2472f27a7f859334fdfe4cd238393d8c9612e4d58ad5caf070cf4392c46ac56ae94af44c579269533fd3342d622175322eff2acd59e8b93562b2d11724c7328d3315eabd4c49a2f6f4790b4d491a1285b85564fd154ce52d9))
(br 137
(br 151 (k 6 11 0x2176f217932bca39314f5b33f544554954c4af9ca7a8cd5c9eaf64f6ae6cc9c6cad251c245e9425793d6caaf33) (br 106 (k 4 8 0x1333fdc22650238a4c98af40de38d1d2703) (br 161 (k 5 9 0x3f8ae4cd1d3313f2f52637c5ca997294c8c9fa4693a2eab133aba2f0b) (br 140 (k 0 0 0x0) (br 171 (k 5 8 0x156afcc505454708fe85c84a693aaf97255c9d23) (br 176 (k 5 9 0x468fe7092745e724cd21d3a3cb4a66454ff4ce737f64c49956a3) (br 186 (k 5 12 0x3fdb281a2ee154672a3d54b90fe54cf491a9b31) (k 7 15 0xaf40d6d5cd5b555312d299d34b9ab699933c297298ec4708e15b5554c6739d1c298972aaada2069968457555312bd339ce241fee1154a99eadba727e91e4c45d2655a46a31397fa7ea3a625c8ff54edb7f))))))))
(br 92
(k 6 12 0x41c47a0e0df214c93f2650749d21b29434bd9d99a4c7fa0a25f2152d2785a2b5712f50cda1b4824bf1645666294b1838250de7f1b5332d28e91a2ea1c0caf)
(br 74
(k 7 15 0x4a72281484b111745682b8a42356a2589044090958a244be52365fe6a9c4264d92a5b5a087f54502264a542642295633d1094568290902588b1d48b1448cd295594267b8512da1a7aa69ab7908ae45021e49928836e4562204793641694ab12c921bc86cbfc9d354e36d16ea994a55921cc9fe6a90548e5331)
(br 83 (k 6 14 0x4242399af499aae8bd4d432a6a190c22c9b21c8f5e9cc3996c8ba2ad90ab39a14af16e668c643c0ca3) (br 56 (br 182 (k 5 9 0x20655c992bd03b0a044852b4b61684a2aff16e3b8f24592e4ca7424879368972d8fed5) (br 173 (k 4 6 0x12142481a128ad54848ffaade484a4731) (br 209 (k 5 11 0x339465bd54d555d7920685a4e84d0d0721281cc483a4f19) (br 218 (k 5 11 0x4bd432c2399027f93a9792d6ae450720eb0de4ca94a669c23364f19) (br 227 (k 6 9 0x4253122b731177fd9d4341c45d15425fe6a894c5d2140d0998e446aa0ea1acf7912998b2ac5a4f19) (k 7 15 0x55d030ff5bd03aba5e6ad54949ab4341caba07a91097fa526ae748ba4240d21669c284897ca4aba042f6168aa2e84bfc84b56ab9114d7fa526aac3790d94b62e818d583cc4ca94a66921708d54b6623364f19)))))) (k 7 13 0x9360d63126c1a86b1a0640d3b6f11740e864865ea6d4c8ba468abfc46846a4d03409523cb544b62e93a664b6067f92149e0e4850349e123fc979ff3d28779206abac6bcd55319193322e2a45d0324e8b24e8b921bc90945eaa452683fd53b6c845b58c54a748b90990d84839ab790b6b1af35522a4e8b6b18633847f90af248515aa934535b)))))))
(br 102
(br 88 (k 6 12 0xb64ea5c7723cb70ca2da8c730851dd2e39946ab26c9990f2da4e3f8652ad460ee991fe6d4ba4c43d2324d6e585074d90748d4703) (br 133 (k 6 9 0x991fe274d52952e9326c43c8b3fc7f49adc25c67ab88b9394f594811ce1eab10545d2613a6f4c94aaf) (k 7 15 0x49d13424559322a4992bd4e3f9122643fd2244952a749cf423284a2693a884c8f2a79e855a4c72294ab2692d2b93941cd626ca3194793f8ab4e87944ccc4b93653845c0c572bd2d1aca726d6e2e48f0e254d84ff122a086d4cd02d5498af25ca326ca724d4a09b409229329d5715)))
(br 95
(br 88 (k 6 12 0x1b27f0fe3fca648c369713a7f87f972971729d246ea43f4225f1624e7f1475c9fe97838ae930913993aab) (br 108 (k 6 9 0x24c43d27291268f09743d26ff2ae3fa1e9fa1c45652b083c9c4a94e8a37fa7c8791e22c939488b25dfebd1131cd1545d464d61e57e4eab) (br 138 (k 6 14 0x28c4f8868b2ac22f2740d161b61e398389b5462e52e57a4c24d465795c5c8ae579126b10e355265496e55a7428c36a4daa40d6e7f) (k 6 15 0x2065195f5b1564351c43d03224a336846a5a7340d2244d252e52e25c91d088b4fd0325ca3c58a557a4c28d265795c2955e494da2b94d24293cbd39449ac4994a5b9fc35526252a3a4c6b5b9569d))))
(br 91
(br 85 (k 3 5 0x87a7421d054993a8b) (br 73 (k 7 13 0x1761e0be9e4cd577f93e8b0e187a9e1f9fe6706daba6621e067f0852a46345e1e4f817c3d4f27d1615d072ae96a1f333f88ba0e9f1629ec3e0621f290d70b565152c2b6cf521115408fe45a55055796c3f92258a34a1) (br 69 (k 6 11 0x5b60a9ec0d2d2bc085389026b15c5399a870b03c91abd99a4e4ccb64283caf4c64f44fc1606a70874160640d0a9d) (br 53 (k 1 1 0x9b) (k 6 15 0x50caba53230cbd7c2d8fe8f27d0f10f4e90b152bcf607f2bd22c6a1e9d94c0c57ccd0b1221574e95f41c6d48c0c81c3cf6b104ec0cf6a70429fd034a4f65395263)))))
(br 156 (k 0 0 0x0) (br 106 (k 6 13 0x6b5196c22d4e21e32ccd29455465589941d2e93146559a4225464989399c0c2a497498ae25d1210538a2c9753af49d) (br 88 (k 7 13 0x24c4fd2d2d86d13c6342a062068788a9918ca8a1631c1d2625a31a4d6540ce6970fe9d90781a7c4b8974983fe46399950a13e9798c27a1e7120ae12da8c25ab2a2a8524d2e43d6525ce60c68538546ab10a1bc8f42d0f1724ca0e934b85c9fe974f8999229fa1e7310ba686d97975a1a0e9755892a4536bd) (br 94 (br 108 (k 6 10 0x2bc9f25c6515f3726633a7e29e1eff12e5395e49543499cc2351eb08ae3292f0e34d496527b0999090e9b21e25f3358d0f3991342d1543d274b885a2516ab) (k 7 14 0x11e46abc9b21cab049a5eae27e4e9984591e974dc732355e87846abcaf0b090cbd43091426d32549ca492926aba871521283a262e90e2332d42616a39134de7a38491484579c44b93e55dac90d84459564bd0e5225c9f1c4af8aa241c4855c909215124c87fa2cf248489384792652e4853d495571272f5788710e9326d52a7)) (k 7 14 0x7b12d4587b57845d0d078188aa242d95e9d51a7c28b020ae999c6c229a6b1a495a886229e62176420e6458fe5496d0220b4d41d2570a4c49818d272906349c2d2e2bd03458a8a8e53a4c25d263f1a4ca9912f4b94625d3383a9439a4e4784998d274646b4962a11687a4e4ba4c6994834a1e49a5c43d268b858930fc859128aa154eab)))))))))))
(br 97
(br 112
(br 95 (k 6 14 0x4b4bd2bc4485bce666a4e7f2bd225493f1f1ac48a4e87839a4e9162c6d3f873669469e92957a4c213475bd4628eae8f8cd2a61e244cd9395ea721eb1) (br 135 (k 7 14 0x465094b4536daaa93b12aa5d06628491b8c86aa9a8db35751aa8dc4d219a921112cd96c7c50eaa11e4eadd4346e6250d594c6c2b109badea5a074daaaea332aea82d8aa34d2a6628c8a6c4d4b2c4b7b098247cbd4b637291214a52d51e9a6a93723e870b) (br 91 (k 7 12 0x11e37aec90a5a8ca0a849fc4ea531b0653f96a3793f0311e4ea52af16227b0546441c6cfe29cb10a723eae48a7453972154ca379fcb58195b0de3f9c41fa528329c84c95762ec8f2755f1f03fc7d292c4a781a362752920d5f37) (br 87 (k 6 11 0x92a1d7729cb0a7298a3292c9c4eaa647d5d4f10e3b8a6ab91e535394948f939255acfc8590b92a46908a942e3e25b4d4e60a81cdc23ca39caae23d299290b2756b17) (k 7 14 0x1691253a9096b1b224c9afeb182eb787e44d05486367f16ab4c0c23f16ba9321ec3f5d4de16c9f16f23e3e1945b20d0a3ba5a7f9383385b3da8727398bd4b421499276ae1f91f1f5d8993051908f5d69a4c9579cc7e0651a9c106939482dca512ac8a38588f8f8a3ab24088e7f2ec9cc0ca320d4f17)))))
(br 106
(br 127 (k 5 10 0x1312ae488fe8d9471f16e5f9a451a2a35a1628d4e7724cbd) (br 95 (k 6 13 0x14a4f894912a89fd2251c7c24a9128e3f3d0b90ec7144a7a6b0ff150734ec770fd221c59aa708f8da81244b612238c7d29348a092238d7c6d5d6069d0571b522448571fc9d3890293) (br 91 (k 6 13 0x9312667098972409225ac9e3e49e5a499fc1fe3f1b21ed0aea2d46d5d4409227f8f89d949098a927030f257c3f96b1f4087f23e2ebb) (k 7 15 0x2ae47aec1ecfea92745d96c911cc4891240a8c4e55f549369aa331b06d38a624b522408489bc8f288cd244ca55c9c4fd468d87f93cdc8f89a81a528593a5e92613c37a6b2d0a9274a3244b62368928c4618c7c93146bd53c3c1124c97248d1c48a948153a471710f5392624d3a23647c3c2050f549fe3e2249d24d4624d6a9f))))
(br 95 (k 6 9 0x13b0af29e9a42672a1cf456d6d26b1329e9a45cff9c882a7443a0a8920a938dc7c44d3d585022068246d435352216e812464315) (br 87 (k 6 11 0x1bc5345a4e52d43a2e812a441b04991525b84e92a8306f85a4e2aa24692669a60944b09662729d93a1e8b9174e6a613b3913a53d366e399825b) (br 127 (k 5 9 0x4b4fe8525a6924c49ca33f8df1f055d5ca33f9dc9392d47cfe31a3c3ba5a46e3eb7) (br 91 (k 6 15 0x2b8ca87cdd5321e49a7441a3c4e8fe3721e4321e4f26e4e99c4661f4b2c24eaa62762ebb09db795743ea611f1fb095f265619bc0c3789c9392c4de1796cbb8fa1f1b) (k 6 12 0x206ab2749fc6c1bc1f26a2d152731963628c48a424cc6d3a47c7c2da0628c4cc0e3f3711e26c49a9d0ba681450b42926a7a1837c7cb18d88f14e58c6d0f0f09d46c428ee81aad4f17)))))))
(br 155
(k 0 0 0x0)
(br 91
(br 95 (k 6 14 0x244b5498d659c7c24d23152127fa7449a9c818d6968319349187eb915c6b8f82e95703538245198f88190e3fa04e2538d24a9b44b8fe5749b342b8b30712552635b363e53b84b1) (br 80 (k 0 0 0x0) (br 94 (k 3 6 0x9338952e141479) (br 112 (k 6 15 0xab92f1f1fd273fc8ccf44111743d2c4f5648fa072f14b4f63e3b9ac21c9b40c144e9fe4ccffc892f54416ee61088ec68a23792f1f3feda1c46511cff144abad8ff27aa89631f4194ecd) (br 102 (k 7 14 0x29c9520c275612d8a25587f328d554d6125aab14465ad86a93a5b144ab4a881d851b23640c5337a171f27b2f41c57a5aff41a040cb5b0b632a542da0d02289a420dfe3793a2d89b2648b12fa99aa47c4f1fd2fb096c4d9bc65409c42751b10aff3888f90b4120b020a31f40c85b08a0e44411648190b61408a9ac3654f4aba669d989e446c8f3fc479fe3bb689d3fc8fbf85bad91f41c42bfd06b1) (k 5 8 0x849fe7114434a622091f40e12207335a53616c691dd0352a04498937f894a0b1f40e12a9))))))
(br 106
(br 89
(k 6 13 0x28abe8724d0b1154392e21c7915c6f23c972949a1c4d2226e112e714997aff17623e4ea7a94cc55138512275413c8932754210e83c9c9aa830924e83b85b2bf)
(br 95
(br 138 (k 6 14 0x139b688d92a7a8c919d0893c8893b0a041fed92f5031fe93b09c4388a24651371141668cd1547d38a1247d2d40cbd24d735109fb0247d46da29d139e92792a44209133e9222449d24ca37f94aa1) (br 93 (k 7 13 0x2ac870de469560c6558876354d0e7fcb42362e28dfe27e8dabf532a71343c7c0e28129535438de91957031554b54d70819896c1a2e7fc4d532a66340d0e38556d90e2a09721253491244ce26d709023fcae2060e93) (br 143 (k 7 15 0x731e46b224912768b9fc331fe4360c9fa9687a367fd4ca98d65321e93c4c3667f2316a669134893a1643f9c49d204389c2913693f52c52e76a9c3c7fc6c7fc9d03838a5ced2f3fd1348cae930631fe6aa891329d1a2e4cd28632a3) (br 108 (k 7 13 0xa7498f655c3d2346d1711b1cc9da8e2e0ae938793f4f60ee12462072548d1b979258392950d2b4be1f0904f46d3952d039f8a3cc52f28f294f61e8bc4c4c53544c96a4e1e4b498cd44593b39554938d946ff26292ac248c91aaf1644d2340ebe48e0e1c4911fe91c1d2727) (k 6 12 0x122ab122a31fe66922930e11c481244ee1cc632aca39689edd55162d071b5264f49728d7aa70b63497a96a062d49a4ed2d2acae29cd61dd033f8468fe93a4423c6d87a4ee1122978e2574993b29)))))
(br 127 (br 94 (k 4 9 0x4b872d9468a2449533124a9eac298a2a71) (br 73 (k 5 10 0x8719c5310b3850e8311c70902b5234195414c49b1b483439bc49dc28f0e297) (br 108 (k 6 14 0x23429d1a4ba2469054cc50e7124e41045a1ca725c6f98944534a38108738d84aeaaaa6a6a84a5a9eb844a8da3cd0484a6a4f51370a8228a642349770a62a5) (k 7 15 0x1415c4e14c44e5314487225b3328e7a1c62a13343a0c9b26646a9c3fa3c972d49a21c3ca9499038812949912c505311c4fe519bc8f25c2a147174ac4f0c6439466729c971189b28ca711a4ca3c9718c7c449725284bc7c8d708973883c96a8723d0269)))) (k 7 13 0x25e4b57d835ac6312f1992f4cea64cc96b58c71f15320c708e31328e3e5ec2c5eaac20dc24d91f5c99a25e419472d2c651a271f364bd5385ca4e89df44b92cbfa364bd1c898794ba948143866a2693a9c8147c5c13626d1e3fae4a515143b350929d0249ccd424e22e44395640b34a224d094ad1f4bd1b45d232ae6307))))
(br 108
(br 89
(k 5 12 0x11f41c43d2789a1248854e368748c439ed3b70926385275e8e14f81bcfe219272743d56bf)
(br 87
(k 7 13 0x12710e1eea691b843845e9c4953984ad552991a268d11ea312912a8f70a4c14e2e5fa5e57d3542c8717946ac2a09429922e84a16e111a97a0e60af5fe11ab4a83612125fa9e97d553149652132ff15c4ca1c930a73990642526e147aec9d)
(br 95
(br 112 (k 7 15 0x45d1f4250f5bc498b1c5d1f39a0e87d4c4f55d4bd2d4c5258b9255561287ca421e8e24c7ba98b99cd4313149e4a934b4a38b91397a471b116a1a262269719eae44c73878b98e24aa627350d2344e369388d9cc9149c87a2c4a4e289a5d2646c950e36d44ca7518a729aaea5a8d11eb1226935dbfc19cc1244a39fa4e7f92f55d278d87349e1eab) (br 79 (k 6 10 0xab0e22848d9c4e6468aa3e92343c2487a3628649db55b29e6a48d5212e932ad8b9383e9c483d0ca94d546ff) (k 7 14 0x486528dc4d3b2bea1926ff42449c9c489132350e24649a1cafb16919388729c44d0348ebe48f6ec5c9d0f84821c91ba8a728ebe8d317277faac9185aac882afa0e07f3991b312be36d64389041279cabe92aad1b23d0e558984b916438f246ca48f27443aac5584849d3510509389cc4b94349d5f41ce68d1274d4e6557f83ca5a7f3fcafa0e49c9cad94e89a3522b1)))
(br 131
(br 141 (k 4 8 0x13258bfd092aab6a94a950d27) (br 127 (br 83 (k 3 3 0x1369911aa5) (br 71 (k 2 2 0x2c4bd) (br 75 (k 3 4 0x91c9c34c2c9b) (k 6 15 0x9345c38942992c4aca129ca7a2094ac08a24e5094f562a08a598a1c5493c938833f95c418f260942104511c4a14c8714c57a67)))) (k 0 0 0x0)))
(br 127 (br 83 (k 6 9 0x26c26c8284a644d932a08a28d0e660aac89a4293a128b91f28e9a60b84485278da6210a5e70982a5) (br 75 (k 6 13 0x45e739311fb6a62a6a4f7f2fe8fa8c8f1064a8e36b0a3438962c4bd4d94b6121693a6a2261a507397089552d5c4ab0423e272f) (br 71 (k 5 11 0x26649d6ca310e5362e93a0c2c5576dd2f69d0ebba8e234c18bc4c95) (br 55 (k 5 10 0x12f28d0e711477f2c6aba4e49c368cb574e5b31a4ab43a0c9fa8e2baee8b9314f6ae21e5f13) (br 51 (k 6 11 0x11ae124cab1264846b1e5065190b8992aa526c288e2a0af249d4798a7a38471b091359c4c53d9c8bd4f47c6bab828a6270a0c4d0f2712569a0f2558ee5e87) (br 43 (k 5 10 0x4d1c48326c4707f255278da9a15889d5c7e51a5e87) (k 7 15 0x12308a38a3660a9b1716a55a9a4189aa531347d855e4bfa3ea7cc45666a4dabf558d835907571f88351885a26548ee5e8714d167ad879418e24ac6d0e1068712c562669192631d5cc11f8a6470264931d92a419524dc6c3f28d2f4388da1cc15362e4f))))))) (k 5 8 0x1327094b2f0e6b5aac42c4755925146819068f7084493246b854e4c453aac7346d4b17))))))
(br 80 (k 0 0 0x0) (br 102 (br 93 (br 88 (k 5 9 0x23eb944c278ae3b8fe47c1c1332d5bc5145e3e194811cc6f1fc8f49828cd52d4f50aff) (br 85 (k 6 11 0x2063ba5ea7146306061b49d194952e48149a5abf08f428ee204c181c1cb293a9e8b93049949860c2d273865aff) (k 7 15 0x14e41a36891fe8d9c45f95e4e9368103991e8da9d0725a48561505359eaf28abfe3e1c296bfd073488ba466f0de28cbd0725d5e2be06991c213a70c5d2f5791e242478fe831bc4ba4e51204194e24251b41ab689b85fe20455174650da8c9a4890ae579c5135fa4c0dea74ae5ea18832fd028392d0e114a823ca5b3927a1c9554b47944cbc3892e3cae260c1dfe12651a42bf29d073fe36a5))) (k 6 10 0x7f94635a94a7182488ff23ca39ff1b29dc2931028dc549d0489828ac0c77538d2455262047929d3aab)) (k 7 13 0x939ec41e96486f29c9214b539b2961a891b43d272bc6d94961495292ae7a930731dc7d498de24cf65293e55a9c44d238f8911b65a3fc8f49956b111e5c82e65b172ad6512d8baea4864e9347d7e23e8ba4e9342d5e11e6f18cbd2ad4e2aa92ca490de45b4979097e51d94214fe25d7e47ac5febb08f46d264f95646d620c6398ca34bfd76b3))))))))))))
  · exact (br 107
(br 146
(br 96 (k 7 15 0xd91b2283791ff9116549269c24547b4d065be8f2a68ea524949aaa4d046ae449a54cd55dce11556d1ecf4356b21068ab69222dcd55b5951045893e9396e40daa6cd641870b2bd4e6cd145a2ed4730d45181a39864116291364da564995b47b2d0e136499beb2a3a9aa7d26640e522bd071049b25a94996164a62a8d24e99a8a7fa6e40e531d) (br 106 (k 4 6 0x4cd0b29cab28298902bb176bf) (br 108 (k 5 10 0xcaa3274bf2a4ab2aa9684ea3d7eb14ccaf25ac08da23c812ad2958952bb) (k 7 15 0x1c45f976410e25f9858126694a3b311569125a4a4a9276062764e2755e6f8aba068d5543ba06652a655a632d5d89d4a49493ab769896e143fe1684a3a81a2a94caca4ad2499696860607b2def22cec57132a765b65b3d26d862bc9d2ac9ea8f533fc5b8f69dca57eb113b2356257894ac57ee1))))
(br 152
(br 102 (k 5 10 0x8745d3ab7122ab2944e94aaf2241e4915ba9c10a8155aa66a912bb) (k 7 15 0x8e8ab15694a8cdf5293abb06dd4cff839563d8ff2ad534a5763fcbb6989d2acbb13a84a4e87b4cff6fa6eb10855252d45c8ba0576d510342576b688baed1a4b54e94a3a1ec8ea5b532be43e2eff25f294dd6220ab1709655151d20a32ac53a26eb14a4a752854b029355d494b5aab72526c93aa684793a7fa6eb14a4a55b93d22ebb4a5aac3))
(br 164
(br 102 (k 4 9 0x545454b6668a9c484a1e8ad045d94e8ab0491) (br 96 (k 6 11 0x4bd2740d1320689cf54d24693a0653c8f87a9b2d0bba9a9a54547535fea2a6f1d02d29f3747b6a39896a6c772fdb57fc5496a3a3851da690f97ca4859fe83a26d5) (br 106 (k 3 4 0x42c85adcbf282bb) (k 6 15 0x252479c4911be13247aac2d90aff4a5764a5376985dd4c23ca534e7a95937370935d90a48bfca6ca56e252b761ac4588b15b986e11be478515a494c156e61969425769d1412150728ca55d986d9))))
(br 182
(br 170 (k 7 14 0x365152c46a8a8c2cd92c49ba1315959152c75242c6fa13152c497b669e29b373fcab355362c4d98397f9113950513485095d8bb384c3356164b5624b5b2242ff18232a9f378a9c44b582c4aea6aa9b79) (k 7 13 0x171505212c4968d2578d5819b23fcd53b8c135536364d5304cd838e11332126ec1364124aa4c8a24e902b114e44535754e52d589324e8991e49166847ac4c36c86ca5b531b34513632cdd826a96415eb74c8996faeaa69214552d609ab79))
(br 188
(br 158 (k 6 14 0x10a96a9ab737c94b04d5048903895b8b7ba8b742858add32a68bf274a9335be54d4d60848cb5296ae4455d826ac4ca6a5a22a90a5b5760844eaec105ed66f9ab37) (k 5 15 0x16e6f98242dab2d5f425a9da569bc554144d054a582709626cd342ae2aa2a8284a42cd))
(br 194
(br 158 (br 68 (k 3 5 0xbb2c4bf30cd5) (br 44 (k 7 13 0x354d92a2a08d932f64357b29b1626c8c14b4d93289d364d51aac13360e6c47d505095fd6c5b982305be4ee5e6aed4609ab131626c9aa698d96199a4dcdcd0b12aca42a096270ea41e52d609aa1e52dd88d5a08c1354b14ca1391) (k 7 12 0xb12a6c12dcd514e3f9768a8c16c96284d6c979826ac4c609a65596e3554d618d5948ea8a85bc25626ccdc55c9a244995784d818d555caf40cd2426ca3065a305b23546696270a3a990d553a528a8ea6c9f49c99a6cc248391))) (k 6 9 0x96aed1525a57a9c4ca12b13644e4c1968d92345dbe921a6896d45654559b9120a46a9a9691566ea4468bf4559a89))
(br 200
(br 158 (k 7 14 0x1528f1eca313adf1c2488af13a9bc0c84953651ff574b5622c4a752adc4b56ed511d2070958ae26c94a6a8b1265024268229642bb146a6848ac49d384a95b881385aac3112a09153554140ae250d3941c5da648990922cd2425dce1565632071d21681a991d25a819b285904a6ad66fa6e6e42daac1) (k 6 11 0x1aa4e499589811f6a248a42355832d0a7365825f9aa455414a51b7d11558a82609ab4d11290a9aa0a129c9372ae2acd))
(br 206
(br 56 (k 5 9 0xa89b26096290cb4959365f8b15c51b7d1826ad348aa8a9ca122de42cd) (br 68 (k 5 10 0x37c3691a589524e94abb35440a4248b342a4a5519aac3) (br 32 (k 7 15 0x2fc8aa42bb2c4d91b23657e2c60f5b22a94a16589b3970d596a4240cd92429bb98d925a90a6f5236490a6f2e60656a712951582519be979aa699766696e5c494ddc852524cac509ad92f304d5898abb056b1826cd34a334cdf3552f2063495eb73366f3d) (k 6 8 0x204b11948aa166c963371c2588b183d6d130a5b4a52709293858910b39608b1386e2304b1336433d))))
(br 158 (br 68 (k 4 8 0xdf0df44c9958aecd524248b34519aac3) (br 44 (br 236 (k 6 12 0x15959575504609aa9b1266c9944a60a9686cd44e16a5a162529bea835b20aa0939304d55f8d54e5754d97519a8edf55932ed43c9595d4cb13) (k 7 13 0x3546c9946096faf1a65bd9c5b9a6708e1b98e1d7a3c6c882696cf432cabab4a3672e9b1826a9412092d364cba919a609aa2c49d364cd28ac13557e5454d5649ddd589364969b3433286aaed0b2749689ab13660f5b0b196a766c8c13557e56551594a0dd5a54d884ab2e148541d4ed45190a4c9826a92132c4c609c290a82a2a9aa8ab24846a9049bc69391215048357536cb37)) (br 32 (k 7 15 0x94aa6a2b0442b54d32eccd206b7162529826a9a6304d56195722b032bd6e5cc8151d9a2c4af1626aadc6aa52c1102a3b37b35b19a9792921553515826ac4c5b8d54ed2d40cd32accd2dcaf5394d8a8ea55d4d4bcd330d39588b4ce54d4bdb337) (k 6 15 0x478cac114481484e12c42c571506ca3490a908b150606485b29da5bb52ee48d29a0909708c1336421aac1b891d275635b1623064313085454d9609626a9a65356b355396199b37)))) (k 7 13 0xa9364d51b28d1b54d145485832d2ca8aa42cd2c44571a2c4d5a69b20afbea9d0b364fa1b2c12c65a25abb454a766904589b28a86ca2b714e4a2d44b14865a30469214d92a499162a0a2a8d356fa3569a545471530b29d8d2426126f15669c496afaa6840aedaa35586205152eca92fd9a89))))))))))
(br 95
(br 140
(br 138 (k 4 8 0x19ab711e409b694b043059a69c6c60b7d25) (k 7 15 0x2da4699a96b5449a05532ca96c6c9d25e519be4093b24d8f595494b5aa55840b54a4b24a94ecf436ccd3260e9796e625751c2c1184754bcdf5f51e4b6364e844a5cc11264d96e53a5acd19a60a8c1c4f2309029d6ac7c2dd1b495a66d89329d821133d282a8a629d1832d6aca424d362349366849902d54395e28651a0f174bc6aa4c205aa94a1d4a26289b54d34f8d549556bb))
(br 146
(br 108
(br 150 (k 4 8 0xa915c245aabeade57c1c8f95283c6d15) (br 78 (k 4 7 0x4d9a6912f244a04712a46496ab1) (br 62 (k 4 7 0x6545994e51b54548e1484c15a9937d1933d) (br 158 (k 4 11 0x354a09742fab6ce5451e59170a42848f46d) (br 84 (k 0 0 0x0) (br 46 (k 4 5 0x20e51ad5412125164ec9) (br 190 (k 3 4 0x23655a9ab1) (k 6 15 0xc92d4e11c34924e70e4489063487a0aaab4b55294f832b554e5595e30475535620cf4d4a48f5a9b45a9923d))))))))
(br 138 (k 4 7 0xc109d48ab284b2484b7cd3) (br 148 (k 5 8 0x112549034ecaf58b4cdb2969fa3681976c129a3e93a9ea2ed5) (br 143 (k 6 11 0x236b12a4810a36653a2eea62ed2149dfe5357d2128d1f636c91c27f8e18db04a99538db7c44d2da99fedb131424ff4ed894d88daf97150531304538f69193848a746129c935b8539fc6d245c2d5) (k 7 14 0x424ff2bca0a42708bb608bb2ad52292c92a53a54c811be61992a9a74ab22683a5b7d3fd633d1624e9762ec46c9ab1274a99fe8dee44fd1b58e75264251bc79572c49d2ef0246c2c636a99fe6aa4c9d126bba48bb384a92d4d2107a293ab79fea72c676354b116307182589be61c6e5b47)))))
(br 152
(br 106 (br 108 (k 6 15 0x5d892711569112d2454e1372d0a5413253e559b4438b23d176599465d1f44f956709468d10f47d1796992184c9424e11e839a7ce126cab28d1b4d0ab8ba1e89cf49d) (br 148 (k 3 5 0x8fa934d4ed3d) (k 7 15 0xa3a1287a369da921478b96d0f46e5a4f4e128c8149a9c28d224b90226d5f49c8d448a33b8c32ccc229cb328c773a8d216e3894541414774e85ba8c4d93a5b9665b3f8a34987f70c7c28c7f8f8ee498611453d274813486d55c7f3883fc7d4924d92bb))) (br 111 (k 5 9 0xee3492657a7441e429691f9f85bc7d2381d4c53976ab1774523f1b) (br 91 (k 6 13 0x1530a5818d23fa5a146c9385273d13a40c97a98a6a747d2355513acd8d9fe46ca73fdc26dc7c4785b1dd3a385fe8dac425f031a421d62409c293699b729) (br 131 (k 6 13 0x46e3ea38ff54d3b9eb2434aa4b52c4af3845397613a8da4caf58b4c57956cd15e272d8cb54d7f93948ea629a3ea5b652a71f8d8b54f68a1c53ad9) (k 7 15 0x11751cff43c6d8aa924cd2753d476ea13a9ea3b75338db324cd1926d99e9a4f505554a2dd451a0a9d1934d474ba335292745494a47d9266a3ce228d1f334f72f1b28f86c9c269bfd452ad4739010e8ba3c675ad34a6aca5a9536d1f443a74a4cb48ba8db225ac7b64c9334a38f94d1f49d476531b)))))
(br 158
(br 106 (k 6 13 0x11347c6caca8f889a8ab26668327093a9cab83a0a818d941e2e91917415763fd278fcb489a1e60b2221e912968270ca444ccd608cd566a245d1f525c339) (br 96 (k 6 12 0x933649fb846cb6cc912624caf3f8af3856207a96ac6fa2bdb25da3c3351e650f65d8cd324b7386a6810c927ce64089f5d8c96cd142c5b2525c329) (br 111 (k 6 11 0x2bc2431d2bce1334c939d4c24482c2562669929d1622c4e1486721a939626ea32505a6aac649525d93b45) (br 131 (k 6 12 0x34c9d09d134696d956a93840cabe8ba47bfd532756254b6428dfe55aa6c90ff539565d89751d3acd) (k 7 12 0x4b51725aff51d0f162384db324ba476ea1b66499a70a3ce224d1f28cf72f25a2c5413847b1c2b4a82715d65f57070ac4cd3265f4d0d9589c227cc91924f956549b35113e649568119321385473909722c9493a7fb4d623c88f8d296b6d5270850502548f247a74489c2a76684594693594a99fec4ad69ca5f1f11eb5d2592b7)))))
(br 182
(br 164 (k 7 14 0x2ac304df4b6367faa63555353d1c42562a0a7437c8f3256247582bb0708ea66c6cd52767235491a089d54cff8e8a8b34a52c48718e5a3260b1f127a6aca46c70d35659ca8aa08609571b15f0743e5a4253b5152d44e0ad91b237c8f2dd6248b422c702a888f23a91a5aff46d8315) (k 7 14 0x6aafa7fa371f2caa8aec8dc5460a5ad92c425ab133672454cd4b5821628dba9155069a1b3394b5aa591518f926545095d8ff30ce1425b2425628ae444852d6caca588c18aea4b8aa290a9a82a12544d946e723668a304b737d5346e2a2a2308ff1f2ee827128a277154b582ba85d9b32d505096a89dc569b79))
(br 188
(k 7 12 0x13b60aea38c55454a5210e194d3423e912058123f516a982564609b6ff4ee9a57cb42ed1f684af96a8aa0a1290b34648c232562c0a824151d335c2244e15183fda6b12d4cd384c95b88fc7545415414b5156f90950447d3f48cb5296a8cd0ea31cb4535c26aca58349)
(br 194
(k 7 15 0x11f4a51525abb2c4d91292c69ac68fa30e5a4e51566a139122a454fa9699ba91652c5291622d0f45da6a2a23515be890a528adf4fa4ed4596915669642d546515be6aa24588d93248ea52b1504e12eaea2c4d938541334c9a68a6a124ea3ab123a66b867219b0929b294e5aa2534d5047d3348fa531d45449d456d99a6fcb58349)
(br 200
(k 7 15 0xa88bac6a9a90a528aa82354faff08fcb44d5f72aa08d53eb0c20f519ca8e5062acd0cd9096294b843852166c24a890f1a68e8f8b12ec9396f1f1826ab646ad44ab968a8c74e182871186939fe2d5698e94ab11b2c19ca8241446ce29cc761237c589226ca826099b1b274a69465ba825355fa1a469cbfcab8a92f16a70adc70c6c8d9c282b565349)
(br 206
(br 164 (k 7 14 0x1b29486c975895d4498a92945449d0aa29114a3c9b261252a893a6a915415925c5b2275154a4d91bfa1489c469992478d923e0e13ad33256e2775346cab275beb12366c9aaa28939d54d968669962a36cd594b0493aa29caeab2a8a1b34d5d56551612828fa304b58e9395159ae1) (k 6 11 0x25b1f4a515182bb2c4d9121456fa153512c5714865a3869a185454b5472a290c559a7112d6c962b293b56e5256d098a8cd89ea447d092d5462ad456f92d3360e4a5aa89))
(br 212 (k 6 9 0x12d5246d982525aa4eca413a8ed2652b1129a6b1a6354daa890df4fa305212a65a4eb643e8af66a5a1c5411fea9a36daa52c14e69315) (br 218 (k 6 12 0x1c46a91b7d24260cb49ca1290a2acd2fa66a244e87d5049d416fa0baacac4911c541122d515ec19692d42460c559a1c4b13844b68e5d8ff8fa528ab0451b6211eb11a479384c15aa8a8ace63b49) (br 164 (br 102 (k 5 11 0x51d132d475151928ad44454f3410e2a89845d88da94c91962ac10c18aa4484a72e1) (br 142 (k 5 8 0x294c913964d44c688fe557d9c95f49d435c69ab123e8a992515bec123e94b1246d82e1) (br 150 (k 5 10 0x8d9b636c8f366525586cc6d1f40dab271a6365516abfc5b94624471545aac31b345) (k 7 15 0xa2ca515055aa6b1c08d223655aa6b1365c21c4912729da4e55ac43663648ad61247d2b82a822444796eb150446f02acb062a2822ea44506368999555565635c187a7ee11a6534d1f4849624a464c545a963091a69a9d1c294ab21b2e1302349c329a6aca4a68aa09394bd2b4a51f5360b7d)))) (k 7 13 0x9cafaa6a5b1f4a48d9fe94c546095264aecb13646a94130494b869a22a909aa8dbe8d54e4c13e94d304d59691f454bb6696435652a8a2a65509588e1185096c8d21b234a2a8d1769a1ab7d3e8ff1ab3b53c949b34596890a7296c7c84a42bb1718da5b15669c4324d54a4e1a6894a34d5176fa534d59691f25b474559a89)))))))))))))
(br 89
(br 111 (k 7 15 0x11d9690a81ac4a747c7095e41dfe4da4c29d2629d1f4554a29d1555b347f88527a8ca9d1547c7f2064990a9d66adc53a664de3e2462a3fd3710ab151493608c15bb6cb5048a1492c0d6236c632dd4e23645a0642ac49d464cd8ab4c6094a66849b853a14b2d424932154e0a7498de97b842327f274a77094a4dadc992c6a7a7693936c18fb544d94a288ff2bd822bda6bb) (br 93 (k 7 13 0x354c13649d049a16d546d0e1368494ad52753f0713e9711f3250e8394a66a16a708727c6923e3e5189ea1d4d4294118471424424e32513a4b55264cc5aa494c96086916c3fa15a621c8d24ca566bfc36532529826693aaf) (br 97 (br 135 (k 6 11 0x5c55f21c669934d12d32a5223d75515299ea32c126473262a296d96a1694941152a8cc5295367a2175764e32d5162949b31b) (k 7 15 0x398b7271fd1b21c972364251b6cb5423c6c90a7316c1591e9793a06293274663623d1b0e681a371f9ba9c53e3e1254f5194ae3e3550a4a48749c9cfe4a4b113a9489e9fdab1f81824a7f6ac7d294550b2c52e136a796c97085c7e4e42b525352581b2e8da56a79fe6eb712755c8f4dd8242932af1821bc634a50a3549b2d9262dc85b552e39866c7d152c5298d95eff)) (br 105 (br 127 (k 5 10 0x15e42c2c90c549d092a1d3d57c992750a2da76b1) (br 131 (k 5 12 0xa725c7f1476ca1c478ff3311b43ac49d10e4e9ec49db24e962db0fe58adc6c90b0b11e3793aaf) (k 7 15 0x2c49d1a5032364e8d925b3165c4bd0b4796e929ab3d0992dcd55e67a1d4ac8da251953c9c3650b1fc9d4794d5b94614e58adca3276ae14d4b5b24ecc5516a853a7cb78dc3c112539cd3251897a94db4793aaf))) (k 6 12 0x2751e3d90b2f1532763e85c1c2be4e4b9578788f8391f4a51511ab6ac493555fec115e4bad466adc388c2c0a62a08f23fd8216c85274a75bb5423c878786a91e7f28e0e10a7f23c877f92728d4ec9)))))
(br 83
(br 105
(br 91 (br 129 (br 97 (k 3 4 0x4fc9c4fc5d0f) (k 6 15 0x8ca1d6349c70a6e3290252cf464d447094b2923684902529c2b145423e4e3b22a16d0ec5aee9390c329274e91e8b10e3e99a9314abb)) (k 6 12 0x13141d3d464549324e9c26696249c99a6edf1026aa366f2169ec3cef571aa46d2910e9d354ef4929416b2748a8a4663a2a5863e99a4654b2d23aa2a627083b9be87848fa21e8f6688f17c9f1dd8693)) (k 7 15 0x4ec2e93ad940c75234930db27d0b6f870a4c9f47946b52bc24c714ddbe40a3694932b125c8520641cdf4dc6da3c9d57b341fc8f2bcdf57d5325e4295f17438af2161621c17215091176a9329b29442b7d3ebb1461fa36286d546ca33f8a32fb1e1fd1bb79570b19291b214b1564a598b66be4f86ad5d430fc9f2924fa331b2364fa648da328f9395e25a84a569491224ca1cb5299e8938cb546cc6e1ec3))
(br 109
(k 6 11 0x8f1bc7f93ac92ac3fdbe47ac4244ff6f946b51311453a5591eb725d2911a2688d6c92618ca35b9564bb545196f40e3e578991134650b3fcfed5939192aea3c0d3728d6ec3)
(br 111
(br 106 (k 6 13 0x1659da3e26cf493274998c64594626d26b7061384915bb3497192ab09b326661ed1f2147715ce626c7731863458529fe5b49b04a294a84885425febb) (br 102 (k 5 12 0x4124519121245318d8937f93a8cadc971c24c92264aac5b9324d846ce69b49a32c11265292eaf) (br 93 (k 3 5 0x409cca52bcc9) (br 91 (k 5 7 0x1331ac8b0b6ab9166340c931468f89b5150981926c9) (br 90 (k 4 7 0x1ec93464709229f10e11ab130536489fec9) (br 87 (k 2 3 0x7fa4c97) (k 6 15 0x5153e732055346d364b51f21616215fe4589b494774644f91e3ccf45132526c1274475fe49840d4d1b4dcff64ac48c926ab)))))))
(br 91
(k 7 13 0x26ca510a558a52648d14461605713cb3466b0423a66ccd5328e3eaba06c921e9693a1768796d82388a31dd2224d021fca325aacc3cde2ec5b49d1b43c5da368793447cff519767723e9ba1f0324d9226c4dd2b908d59e87726e6232693654645da064713a7f9761fd49939158dce59a1dc8fa3295a6e4e62f0325658a530f28dc2c3)
(br 87 (k 5 7 0x8d6ca64c12ae5181fb04a3378abb048f4bb0cb5) (br 97 (br 135 (k 6 11 0x13632aae11f7b1749f50e7a8cb0493a12c2a52958cd2752d515094a5125454d50c93932a1cb5299e91f21420742bfa864ccb4938cb544493654a8e94a3e4a6331b) (br 127 (k 6 15 0x9ca8c9714647aed2750c28693cb45d0b67d5349d6c99254c6c3069246d179695584b548d92e5da4e4291e4b5ab310bb13248b349cb24366734d5190b44dab3d11b8f91f4f65a4990b25) (br 139 (br 141 (k 4 11 0x10a49a064dd349d4b51d55492db531) (k 7 15 0x10327aa1aae3669aaaa32a314625a8fa073d5cd2b47afea1832a3d45ab957bca32c11464785b1ccbb25d0302667a95dbd1e55a8b272a5b249dc325102529924db2e20b3f4b8e627f5750c8f5d84cd1c810a96cb254631a2c90a4d9fc4f27c6ca3242a3e4ed5)) (br 155 (k 6 10 0x264d546d5f4fc9f23cab903929ab3d25331236928a340c54a4f1bc293f2d6abc9c8f1cd0328e7b1f) (k 7 12 0xd55bd2951d8d032331b06fb78d52763e3049907f434f925127430e6818ff5b4788f5aca0c7c8fdde372711e1dce62d976a18d927298a331f8d91b51d7c46cfe2367faf8d92149340d1e4944b9469ca12d52755346e3f572ae8192b4663640d452752909f8ca1689b543b91295b2e8cc6e4f4727aab93d9c884b548f4a69298a4a146abb56328d885dac3567b4d4e46aa8b252b3432928cc6e4f3f))))) (k 7 13 0x11f1e5fe3fe9242a06992ac8f8612d8a247ce23b90a21c8d54896a4a9ea92ff294854c85d0f4972748d40b5433442bfc5125daac1087ab847c4d5310c6303f7fa8e3e81b241fc98b0699c9ca97fa124687f0e44c98c71132a92350e0c19ea632724e96a12a19fc8d528735ad1f0c1318e689946ff21d36d9)))))))
(br 97
(k 7 13 0x369e5aa32aecb50f68da6e2eefe46edea78a38f91b4f90f171830f0b647e4e3548e34e6e8b85b22f1f1aa60b644ea152e28cde1d46146cb11a68d9467f3b9562ecb52ad3eff23ea1824e3e8a96cb18d86ac7d0f21e9d0deb1818b14b881a7546305312048b89e7fb243563e93b3576b7)
(br 105
(k 6 14 0x3fc9f28db24ea52b529440c936f93e3fc9f127a3aa2df5aac4af25c3550e1257fa1c9383a4e25a6a90aff8b8ee4b48513fa9a4c776f8b14b95e0999390eff57d172bd3ebb10724d76cd)
(br 109
(k 6 13 0x25ca315e1be4f95eb13666e24cd9a290f2bc979491f43d1329b154a51d11d58c95fec10af4e82b8ca40ac582b70ff27458a04ab6f8b12ad3e1c50ec909f28d8221d9a5596ed5)
(br 91 (k 7 12 0x248222693a46a042f93e2751d8fa2e117b78ce93c7d497fb24266a2c9cff6ab04af13215f4098c408c2872663e8b89e57b342053a588b11c5261fe9eac47fa4d82204ff2757610a81a744ea4c2750260aedaa1ec8ca7a9d0658d9aa21d3b1f1024ec5430a324ec2d9adf) (br 87 (k 4 10 0x11a993340818386e339fe93608935a976df) (br 85 (k 3 7 0x106928192658b24d5) (br 81 (k 3 3 0x12eff176df) (br 93 (br 102 (k 3 4 0x8d0d583a1c93) (br 108 (k 5 9 0x1275153e9192685c1c9714d83ada1c4853550e1354d3f92e354859894d3567aff) (k 6 15 0x10b54cff1be7f92e13e4b9fe790f2b49c5092a682c08849c6a24b48d4f49d2a662214491e4428f33d1749d2350225c4b89392bfd82d509f42e0e8b94757c9f42dbe2928516a3fc7dfec9))) (k 4 6 0x7f99240d22b10ff85ad4d5)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 0 := hmem (87, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, false), (80, false), (92, false), (74, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 1 := hmem (87, 1) (by decide)
        simp [hcell]
      · have hcell : c 81 = 1 := hmem (81, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 75 = 0 := hmem (75, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2.main
