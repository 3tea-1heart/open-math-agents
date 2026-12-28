import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H3.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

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
    ClosedState 115 238 (0x40040180000000000000000000000000, 0x13ffb0802000000000000000000000000) ∧
    ClosedState 115 238 (0x40040800000000000000000000000000, 0x13ffb0121000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 127
(br 89
(br 141 (k 6 12 0x64a456d1554542448d0f29333ac86e9dd275fa7a90cc46487326d622dc588aa399dd275f93b90c945260a908b71dd7f1f0a4c3d4e63c4c32692aba76bca168f8aa44cfb07) (br 137 (k 6 12 0x20cb5324ab2fc526ee9dc3d231be1386e43cbb4ee8a2ed3b3f93b55cdc9b95e416066f95b4ecab87a9c50cdf9194987a0ac720643ca72fd373dafe49a1c4cd9224e0a5f95707) (br 129 (k 6 11 0xa0a34b19190f13a58d046f96f238e8872fd414746e93ab188cc493a1e91c34546cea78c95f8875146490f1d2b2648b53124e5b90e4b155622c67b2511d324d55faea374c958a7a82905a4a631f) (br 133 (k 5 10 0x6392587977572af7324a8ea434908590cec5a90e83a42af44458a431f) (br 145 (k 6 14 0x242638d69fa4e879be5d8b12dd5c9887716c9b5890743ace4367a1770d90cec9090e5fa7a82a4c9ea4282abc6ea0a22d7e9e88741d766395f1f) (k 7 15 0x242c90932be0e9e9ba8285f90e588a92b4b182cc6225061a0bf98c450d879372b455c1d3d4c6422fd352c64a2e6a0a1e49a0a57cc63a17e9bad68b18767d57ad99fbd9ec39a6d3b10e83aec829baaf8fccc86858cc50d88a3a9295f2be3f43))))))
(br 129
(br 143 (k 7 12 0x1bc2757e8744c5f2bc99a4a9e93da485f94e8717c7d9c853c15712c44cd518285f91c76628b0a95f962579052fcc95d9ac28b394c5624ca3a5260a7320a5a992325767b1315a56a6e91d37e45b525bcc5518293293) (br 137 (br 93 (k 3 4 0x14798a3705) (k 6 15 0x1312b4a70f69dabcbf02d93b595c53b4454d98a723162e286338f73128f3957e3a2beb13251d92a36ab021e629ead4bfa59ba28f3146e0a93)) (br 134 (k 5 7 0xbb5fab653c9c29e87538874797f2513354458a9b315fab723) (k 7 15 0x11743c5fc8d1b07b5ccab9f933a78ab9d94b41482ae6a5c768629e8b24c5063aab2ec5594b5cd058ed0d7e0b7adafeb9a868ea9c53aaca5956a1afe1e282b9d0c55c3e4e13d5a516bf554dd1ecbb286ab8d89759ca0899dfd6d16e499775b8ea0a58afe4731246aa9ba2ac87254a0cf54e10f12d063491eb10b12d6829ccf6862b65da371d1168d9565d90eb128662b257f25))))
(br 133
(k 7 14 0x11f23c5b95e53858a9290c951f18f134db242229b5894e24699a2d6e5698edd14e4451eb50a4c96869bc3c4849544d5e6f8fe879ba26d3743cc9274a72d4af45a0c8694323c87a4e9dcdca74864a52435a42af4ee0e1ba91b1c7f26eaf89aac57a3e47d074844dc4d925a956bb)
(br 93
(br 137 (k 7 15 0x2767d62c829ac2fcf6338d65792e4dc7c37e6e91c344162e41c9b438af93d4b9be3c9196a8286745c9ba5907b19056fd9c838af26e2eb3dec648419270747c9b91a0ac722e5bd6352c828fefe415232d5bf5318f1b) (br 141 (k 4 6 0x13112698afcaba929d9b30720a4b98f5f9931f) (br 157 (k 5 8 0x10d4c54b15a4c52a43c1c649ac35c7c11a3792f0d47e462230d47d929b) (br 165 (k 6 8 0x12353c4767247662292bf26c5f99c7c17e3f372f66ca3e8b9652ca931625497e82b643267298c7e4707) (br 169 (k 5 8 0x9bafd5f5048fa82b51375263f05165a7a7a9b95e928b3cc53d4cd634263f23) (br 173 (k 6 12 0x26ea7afc8720e6be3e41c77a31375f9364f21a4ddaf8fa3b8f20e86dec8fa7a86c5c8690726d4f4dd25436ae41d374f6ca41d3d435b215a833249726d5e2fd094c5052aeb1af639d9e3f23) (br 177 (k 5 11 0x41c2fc7d2513759d4f4f5254197e478a2c1d3d2fcd61ae3f23) (k 7 14 0x1375949ba0ed91bb83a9e4793693106b7abe35936af139abc7c5266ea7a0e24c5326d238f88341d1fe585f8cc932ac83c58bbcdd4f41d0d2bec5a9f1fc79374954f21a92a470726d1f3195526d3d4dd1f8bccc47c768b8c647ca64d89b23e6b9194f49dec98a82b3a9e9ba1a92a7a4dd094f63e27a47e0a6320aac9637b99dcc88a4286a2eb991783a4a26e3e59486a0a83b64af2729ec7e476b))))))))
(br 137 (br 73 (k 6 15 0x11ac12b4c506920ca72445fc59351c90e9e9aab516a5595a2ad5e63c146f89b2bd8f2320a8898e5ab742ace62d5252752ebf) (br 65 (k 6 13 0x6487a6ea1e829224aabcc52b41ee7e99a9687ac4bf091a9682b653b162b2a3b11638d9998d929d371dd3b8788ea5458a74911ed5eab) (br 61 (k 6 10 0x2a50f1e5052344951b47d525787753b244cd5e56b748d84f87afc9d91b3b87f2de9746e22375052fdb2264972449b1ad5eab) (br 57 (k 7 15 0x25c6ea0a4babc4dc9757b244aa0ac73144b91aad30487992a72fc9fa668daa488a0a4cacabb81e9ba288d63ca1a62a64255b2ad09788aca2555e67588670fc5341d1b16ca4abd652965fa6f1128635a62d98e8bf15a4c8d33b2c687a6686a36d946aac87) (k 7 14 0x21a349dc348ce6f0be7f091b04ee4c92a56a1a9712e11b3532676889f49104a9334341cc119cee2649519c9729abc578c752d0f4ced613c6f1fe8631488ac4ad0deaf6f8a725e3607f0e90a9dd0c5895a57b7c63c6c6643c44521c9cfc57b7c3fccd1b29a6c5498e6095a0fc99b7c5356d5e5f8649a57718e8bc74988fa86a3556631254ed3187a964c60a4951b6ea460674bd2d631b29dc6d566b))))) (k 7 12 0x23aa09624d51d416873116250d7f17e7a90c34c1ace9ec944fcdf418b120d5e162af2668b2ae973bcdc4e58e9995231c35d9573498418d6b116295163055796752e770723c4c50d87a6621e8ecc537435b249afc073a1a67315384cd4345af7315f8bf29d3b928414bfa0a6290a4c63d253b8393b55d495150921e56e466e8dda788b25ca75fcc450535476923b8dd49a7725153aa9494860a64c7d371b))))))
(br 129
(br 87
(br 85 (k 7 12 0x45c339832711da392e65ca3a67671dc5f8b9473553b8794745c5f93939415314444492a23906b197c4c47662929463551d89a7a1a519324c10fa3d8fea91ba8928e0acb26696a4a45d434ed278e91d354dd1baa324a98ac64612b77192b109558b765f07) (br 106 (k 5 9 0x113043a749541c64419948f8c18c907051594e91647cb349922b504eb2e321de3e97) (br 134 (k 5 9 0x32483ac4519624b5274c627112dec1a669e9114c4f6445314588325d772f1930b) (br 78 (k 6 12 0x831455858b1ce0e4b226932cc20c6f25c58cee3a8b913889ec44d928c9ba4baec88a3acb0c943d2392a7b0b) (br 162 (k 7 12 0x505234644a96240c14a4a728ca0c2c6268fa4ac920a9d9924ca46dd20a2c5926e92491854b2cbb4b9ba5712a3e902649224c9491f481324919ba992b6a226891c748fc1531445124b5414c464c1523bc98a65) (br 169 (k 7 15 0x22c7b23acb1968f926458f70548d0b196415194192e8120a589024c8f647531d791332d07b6907a087c6590641d1f46499408b48f99622e0a85898c153b4bd0b408ec4189126502491965712a54854c653182a9aa09924c9315050265) (k 2 2 0x41511)))))))
(br 137
(br 72
(k 6 14 0x20493aad1b2ce8390729e8a41d3a065dde7ea741d568dc7499a7a93a634d51cd5292b8ac2a8a633b0969ab7747c85a486eaaea298cbc1572d4f5052b6a228b1d28aa8b25058c9ab17)
(br 57
(br 139 (k 6 14 0xb5324c114ecb17d515533563249696b486accd2782d0c4154b1eca7a18d44e9aa5919652d1950d795194e499ac649825faa2569f51f) (br 136 (k 6 12 0x9fad69daeea721c97051a66c1cee7f6757c9fabe9db7c0e4ea278cac194e19b7e32ece2fc9c233314cece52e7747) (br 157 (k 4 7 0x2a2c96846f63cafa4c8795747) (br 106 (k 3 5 0x10751d3d49d39) (k 7 15 0x99ddc55d9c9eac2a6a5a2ad4554e63270cba9a362630721c7729cba54cdf41d1fd08ab138539ed1bc78a7a0f5960da163c9632c83aad1b379454fd394cd921dc8729ca5abf0749c7498a3299a36938516967b1accb262ab46e3b47)))))
(br 52 (k 5 9 0x8d3148525441d6a6098aa32642355686aa4ad1aa4c4cb5461a87) (br 47 (k 6 12 0xb32fc932ac2772f559476711c570775d8fe659054bd46545054bd274712665c9c46e3a409926ac1c445562b93a409ab1728e98a4e6f85d97e6ca763a1ecbf17ebb978d52060a87) (br 42 (k 4 9 0x55a5c85254990f297a8cb32b440a1a28daa87) (br 37 (k 6 10 0xc1ac47b1318693b2ed024ecbcd513a6ac746ac14648a2a367b4bc869576588a0a1929d06f584caa5adaab46e3a167192fd0543daa7d) (br 32 (k 5 8 0xc92364ec745fa1ed51825a95a599471115146c1440a8a2ec832ce5e6a898a74d58ea0a87) (br 27 (k 6 10 0xbec453b0f72f1aa98c744a93222264a5eab4355225f11474d59d864aac81436a225eab21cbf2ce1e7d) (k 7 13 0x12d49c358f72f1030525e2060b311aa989314ec744bd92b29aa28e4993264a7437a8e49aacd546e3a152249123c992ab2048cc6cd5828dd52d3925ea2a728ea5b9315649d173a83bbf0abb78d6288abc99243551d4bd57671176b4f68ea5e6acee227d1318693a4088127531979aa82a3a13a8dc75652048ea5ec93542aece2ac93249a35bc6b3a86e9ed1d4be766ac446490a54c14fa2d)))))))))
(br 142
(br 62 (k 7 12 0x2deb0a3c65966ab274a7a5f1b2f25851b9694193a76274a4aad459c949978a4a1e97a9f6f13b47546630722249a8e51c87d6497b260f43051a0c6ba18ee2ac47a8a4ea8cbb838d516c8b1acbb1064693a4aaad7e1cc5723c9d17e82aacd559c640a273124572b6b8ac2a499665a2851a993a4e5ab1f) (br 57 (k 7 14 0x51d51505230b3dbccba092b272a33b04a90d772874b1bd564786f5dd4ba984a9b4a5e2d23a2c644988d518ba5bd5b4cd7e4ac9441d3b48d475591e51ea623505226c22476f56d3f8dcc42dc9351e92b089d8c835a0b5398c7cb39672cc8f5e60e1ac8f2ceb6b089dc8ca9c669e27707a48592468f28ab3929455c5654b493a8f4924699a4b5158496a47398f86b16c7b32c9d10665d4e6287) (br 52 (k 5 9 0x83d25792f34124a4c96f51044afccb55a37310955591f19151a296a6ac7c478a8c7daa87) (br 47 (br 67 (k 4 7 0x2cc1d56a82a3c2d4a92ee626ca74d5) (k 6 15 0xd923e4b415844ce4a9da9f510d66291e23e0f492dea2aa6358a732cb35589947c644bd475588c9753aa9ac28d84222872274bf1951a82cc44793b1f23ed5)) (br 42 (k 5 13 0xb3af259996b0a8649d615060e22662ab1328f2631b354479aa87) (br 37 (k 6 11 0x141264c90b53a93264c1c5b8b3324b54e8955589947c64255564eac21ca3682cc413265a293b1f3544c92a58545479314e91941daa87) (k 7 15 0x5058b48c8d8bf174954bec7250755aa463ca829691a82cc4b1ac298c7c255571918a5f91e4bc9519698adebf4e9318d9ab4f12d1ae92a0a4a4aa5e8285fa0a4aaad5b32e328fc9c41e96c192a97cec59891cc51f2fd2d414a2c651e47c8ca76b7a1eb0cc4d925d3a16f494e51941daa87)))))))
(br 147 (br 62 (k 5 9 0x3660a9da2f194c435566274d54f50d5f93d4359687132649ab0720b1f) (br 57 (k 5 8 0x12a2ae0b1952423e0b3123e1668b919aa9d91f8594f32cdd52465cc62287) (br 52 (k 4 7 0x86afd0732d1f0cb8ca4a83a3e4166291) (br 47 (k 5 10 0x8d264c9414d54eca7a926ea63112772f23f0b11949481a09194c9922b7194c51f829aa91) (br 42 (k 4 6 0x23c8b2050d35483a3e41632989aa91) (k 7 13 0x435074942fccb86a928ca4a83d644653d919aa47e0a55437c654988d14468b35888182941116b188a5f3111742e82465322172547d19648b79778daa71915731232b0c7e0a6aa4442d1e409234ed1142d3a41d1fa992f42e1a6a92541d1f1922ae0b1920b31524d54890492865c35494652541eb22330d166d5209114151fa29412c5054be622628fc14994ed172628dcbd0b355224b)))))) (k 4 7 0x47cb789d919034115351e32968b391a3f05)))))
(br 133
(br 132
(br 146 (k 7 15 0x20caaaac8d2d4aa9756458a55d3b3a91a4e52f2739d1a6fa23432eb290a737ddc8af32d1fd68314ba46d674249d1f4dd514e72a24e87b2d1fc492f4e6e2c9156244af5a8b558957244af6494946cd4235462d4c9235622d50f1d) (k 7 14 0x2f259881444b35598a46cdc4466e446bec91379caa29aa432333a428b36767ab29b20fa59a9b374fcab4d52fa4c14a59029e8bb44d628e9394bca9cf592534b1474c946911474c92366e4bcafa5e8d98eb0aa73d4849ba4f1d8289bc755526e46a0b492ca58cf61e26f1d52d55545394be471f13a8fa4215b112231f23f05a486491248c1464d9493a5f595367add))
(br 137
(br 72
(k 6 14 0x2f2b0cd50513b1d49425e9bcd5735f55f52d5652cb35a851aac9d4dd9215eab3560b49082b04c929cad2cc85518856056f58cfe2155e6fd4449caf559aa4e95b21)
(br 62
(k 7 14 0x32579564bc8dd64ad225b79ac9793273ab0cd496a0aacadb3d4344158eb093b1d1926aa6a4cd35829374ed358e90517c331242b66eb0e4d5196d2433ab6a0b5958549969052763ad91354765a9191d595519b8b516a5d966c92784eb251d356da4dc4be6ec93dce45865aaea6a1d53b9c9373269311)
(br 77
(k 6 13 0xa4a0b3737d1f0a6579be59c9c27485648f245d2714ccb559116ea0b6d1924dc82ccd6337d2747c9f991566491721caf26ec758d3f47d2737c9f8327e518fe579be3b90e7b09d4353764a0a49d56a7)
(br 87 (k 6 13 0x10d107a1a1a62cb49bda55f20e2564e4dd2741c8c639519b89596ad4246afa6e89518b11cc772d53e548754193731d0a4e82a85a2090d316db391a502c911f2cea24dcd52aca731e9305) (br 52 (k 6 13 0x1bd2a408fe4488146aac1dd769f13e1d9ec5593e830c94862e48492a4256964c583883aad4b415233591719506a332c106b5235055199687) (br 47 (br 67 (k 3 4 0x16663b7505) (k 6 15 0x56a8ca7106539964de1a2c8d6629661946f9eca702d6449cdfc1841cc8df3d94f951026aa224b6466e84164a0b6d09d20c8d5588d415822d12da8a763ba3e658b3435256ca728895455a4664a0b1d)) (br 42 (k 6 11 0x3cad4dd414215922c9322a72d52d3748e724b421b2da89dc9ccec6092a56b2eb24b4b31dc8532d1f90846a64954e5b224eab32cb68f653a8e2273) (br 37 (k 6 9 0x20a870b15a8996e9928283913c6510e7b29c0b591662d4c95194e3750532499c090431d6a829931d) (br 32 (k 6 13 0x75559926ea648516a64a748d0bb4087b29d5a2eee66ca0b591b2cc8ab257063d94f950774c90a324d94e9053152b6d0d66ca0b1d132408d6222dd6ca0a87) (k 7 12 0x2acc120a8711a2cdba5aa0a31c9dc1d27222a3156cb1524148e868b2bb11a32505b8956adacce611a41aac6c996c11665d99687168dd2d5051566089bcec5d8cc6c99751193250c9cc4142d598b2bc905a198a051bd644e865ad48bae6afa0eab0ab6ccdc63a0e9bc8c4dd56adb246cc14e71d))))))))))
(br 142 (k 7 15 0x28c4da549d9b2b12bc871279684ac9c77a4a7648505659056c92d1b248c8d052f941525434ecd209b2d12a7732cd906916e5a3ba76659b29139849557232d490962beae6c9143559ab2d4155e584d52750f072764148d4b5b2b08b32b282de543a494b9c86cce64a88cdc2558e4e9aa9293743c638699bc144b2dc9b93ac94d69220b49b090f4dd23326224dcb5326731f) (br 147 (br 72 (k 5 12 0x414264d59692d21d2f256826ca0a32cd590c1cb0ab290cf4375214c9024866a64c951f) (br 87 (k 5 11 0xcb2cc5052d5596a648d982c1c58a0b371673d097b26726c8c91975f2b6430d20b1f) (k 7 14 0x494599964592547d36505394872a4120a5254129d36435494f507496da5f26a969212546ea1e5aa1c59d36aa98a41928dd4e67a32c96a466e9929b868bb2cc8b83d649a89b9c9254f507a093b9090d88a3e550a9a6e6e41937928cb4953d4861a83a3e691068f86ca228f94d5b1fd661a51627596414aca433d0d95892a90c949ca7a90c351f4d9cc414d583a3e9e9394f61a7d))) (br 157 (k 7 15 0x29ccb24ab34b53726eab051c953564a5e9ba5a5ac1cc3ae6afa6f1f43ca4ab259d3346d1753e1a27aa8c35179b8a1a7317121525929ad3d379282a8d2c98fa6c8f90d4f51f4d9f44e4df5a93747d0f4da1c365492be4a8fa0e91) (k 6 13 0x23e4953547d234bd3d4092186b244852f64d0491a2297a2f370b3b7851ac5351ab1f9c9beb526f05))))))
(br 111
(br 137
(br 77
(br 134 (k 3 5 0x12d3748d43cd5) (br 106 (k 2 3 0x10520c8d) (br 99 (k 4 6 0x234b328cc52b48ea22a7) (br 78 (k 4 7 0x32553192b12341667b88c650f2631d) (k 6 15 0x8291a4c9634528b5928b4d232ccced350c9a2c451d117a2df45162e8ea1f6f222416b2a6a6a9d8af2c4911ecc58b8c52ccbb8e87b13c911d91d1c49ac9c93371229da6a2463b53)))))
(br 101 (k 7 12 0x12aaf29cb32b44763e4268a2b537a8905446de22345b0945a99942566e5d888a555e539664155a7311982a9a9da6a11a48ab4b591a2281123465923d91a5dc59d949f8883edcc974c63a9d1922d6230d) (br 93 (br 87 (k 5 10 0x40a54ad2c41ad074c962549732053a49b244a9262b53a86b744dc88a3b193753a4a95a83) (k 7 13 0x1069526423cc91d41535324ca274ad27c88a544450699b68952749fc192608e598af3741d173d9cc9d9261dc9323e498ee391924c88f322a49d24c9f0d2888e7062d4dd326da324d5263353284e9dc4715c3bd9cb399d070d7173d9f409f231325b52c6f2f86f1942d8df6d1ecee16c6f52d231ecd628c9d4450687)) (br 89 (k 7 15 0x4447348caf24483905578962a8be39922dd9054bc3ec4736447167b11a2649d234e64895e3dd6c8ea22919311ecad3e8d60fec711c5741c762b4822d4dd258992a97761d6711c570fe7729c932fa124895f3b111b689d3d9234b) (br 65 (k 5 8 0x14b96a222750d49ad4c70a33d86b1eeb6af20a46932ad) (br 61 (k 5 15 0x971dca704d6f7371bc5891c2bca99b8de8795d0721c9bae62da1f8b56d4b2f8d63145f2bd4ea3) (k 7 13 0x17c6a98e931cd0729c770af869aa6392343c6394eb3a1f6b5196b59c5f0af3168a869aa63a4ef66b2f62f94e9987d2bc9117ca75185f29c41e8a539aa63a4cb613741d1712ca62f9223554ea33986295a58d14c7354d73b15a1ad464894f4b)))))))
(br 145 (k 7 14 0x15665a5a9d8e71d0b348c9c2755332e3a93a1c565461bb594aa4212a5491245aac813560a0d6ab58abc235915190ea5a4258c2452cbe298d6478912bd664154b4f5964147320aaf297095dc7c8f9229391f2accb8490f0f1064994626b45658cb8f852d4649c7ccb84909488cb4364f17) (k 7 15 0x23f1d10587a6caf41c137379d89b4dc4cd926e96b3b52d438f857c15172125790f3b83aec28ca72ecb38e882a971da1a669da6a52d338895315a4455e3e9233b14b8c91f92c748ca1b098b8a1c15474ed354449e9458ca1b179385594656a6c2563a9115b098788face43884aad3727487a5c742ad5ea5c160ecb)))
(br 137
(br 135
(br 151
(k 6 13 0x5252d4ec9da1caf276969b22a52725d5e5393542522ab2765793512eaf424b1559ec476762bd5683132469aa5899284b42be91b9aa464ed0e4ed5eb3)
(br 145
(k 6 12 0x13b52c1cc9125e5a57aac279229b1355bd56bea8a86b2c1671d1a4915599624536d90cac1adb6928a82b362acc78e8a32cdaa0ceab28c9b58cc4356762c6629293b5966b09)
(br 130 (k 7 14 0x2d68dc7c58a148ed952d2bc9baa64c50212ebf29cad304b18d98e9b13683145a5959326b64d8a9d25098dacc99a7a179aca3aa9a7b495465a0d284937493baca152c0a4f315788e9acb36caac52d61559aa26b599b935a288eacb375f41a662b2a7a96dbd612bf4528e8ec6e9226ea9305b2266ab5bca3acb37516a25955f2b4c92d612cb) (br 142 (br 152 (k 6 12 0x5bd1f0a5b2d732bd2d99ab6b7aa3590af365563551965937470b26c8b328cc72bcca3c91f2bd6b35) (br 140 (k 5 8 0x4b4af364969b257aac55a0c3d8c9a1afe9b04d5665a57a8c51e863589d2bd66cb) (br 168 (k 5 8 0xa328ea1a4a9de0499a774b13b6cdbc4ed56b09912d58f5d) (br 176 (k 3 6 0x14756d1f2cb354952d) (br 184 (k 3 5 0x2fa52d3b9aab349) (k 6 15 0xfe55acc46a5acb26c2ef2d5495e514a5cdc5e4c556cd22dc6cc7274af519061a4af26c9d9ac9da5a9a9f4c55593b13a4cb656547d5b599650b3cdd25aea7f4747d9749)))))) (k 3 5 0x4f59657a3f31)))))
(br 87 (k 7 15 0x2049d1cc97acc58d271cd263d87b2ddac8c9ba91d6c3754649ab699cec49d3182a5a91a3214705464de275926eb2c498952b48316e0a1533724c40a75921629d6eaec64d520ac7b9c9234d4a1a6e3bab71d45c7b398138c68b9cc3dce4915195d315314e66628c9cccd5dc38770ec35c5c23a63335d84dd4339dbd39638b135533263354164eab) (br 67 (k 6 10 0xbb1a30dd764f2b77b10548d762cebb97dbc91a8e2ee966709f5da767f0598ff37204d582a7697ccc9193182a5f27) (br 72 (k 5 9 0x20a9b9ab331967f13526e4e95b2a5571d415474b2b65255665c9c4b54756cd98ea0b1b) (br 62 (br 81 (k 5 8 0x9daa20f6ab4cc743da348111a4c9023dcd48caa24672705) (k 7 15 0x1324eaccbf1762ed1b428ee9f15a6490a6096a4e92a5f93e8311a4090a4e92a5f8bb49c7f4fb2c2d499304b33a91b9d8c752d33a8a4c939968d96f13e2b58e33d2d3349d1bb693b26b2d32c721dc9326b2d2373b0b6a88fe93b2ccaab03b966bbb783b966bb1b8bb2cccb4ec9e45d3bc38860be4faeef62cebbb189d9478ba6abba5827aecb625ea3aed4b3391d4ee367b)) (k 7 15 0xb13545f9595165a2a2a4cb5334d52712693c64d4acea8b0251d51a495196cc60a9d98a126bb56cab4ec5ddecb793b51eda278d924cbb3d94f4b2764b4d954d3ba5b1c3b926a3ae665a766ca631b8e824eab588c78e93ea29ab2d1264294627d94474cac1b653b918658d779276998f63f9964ed564fd9c499569dd0e2e73))))))
(br 131
(br 141
(br 132 (k 5 9 0xbf484b124435535659626cc8c91a3f3b13551526659b29dc7432d579aa7717) (br 147 (k 3 5 0x32d236f2928cd6d1f) (br 142 (k 7 15 0x1375854148d313ed8c6ce2c519665dd3c559964b1966c95428ea7cb53726ed9504fa58521c598a9897d3b26eceb0a1976353e929d96f9886c9126291ea32ad22691432ce9231a37a6b49bc8772ecb316749b7896a827d5c41f4dea5a4a9dd25b2908933666273) (k 3 6 0x26a6a9b3234ed1f))))
(br 101
(br 142 (k 6 10 0x127165a29aa1474749d569bd2c9b93791d8c4eace13b453564655a6f5b08f9cd27a5d4c49cbb11687a59452ad473b) (br 130 (k 4 8 0x13354d23145204ab35666b192145d1f48ea6af) (br 139 (k 3 3 0x64a8c51a42af) (br 132 (k 4 5 0x13b43c4090d4dd922bdab23) (k 5 15 0x91ac9532726a6485bd9955aa640a8a6a917274ec98c3ca348c8c2b24aa0521242c935646af)))))
(br 93 (br 153 (k 6 9 0xdd29aa092182a6b2715ea2a9aa3a6b4f0d52acb12548757cec415192ad5e9dcc447caf5898f47d9223f236a8b1356764ecd91f4af8ba6b09) (k 7 15 0xd94b443a5a498c76ca3f1d0955d4b14be3b3b0d54dd3b8ecc41629aaacdd3248288e11e8c21d3a5687d3652a49a0c64ace46324dd416c6095419566ec8eb6af0832cef6376c69391f4ecd92763755e6ce0c8e9024ed929a9aa90994594649ab1fb195e2bd65366de4f0b157db647091513654747c6aa8a5150f238e91760d2748d6d84d2c325455654f5793798820d6297ac6af1ce760b357c8e4f43)) (br 85 (k 6 11 0x1091224b496c74e6c5a764b53b93893aae9314658cee1242451509b795d99844ac5052561e7315bb796d60d1dbd931998b1486af392422260a20cc55895b4a86335c9c4492a5889a9633182aa55f23) (k 7 13 0x8492257cbc9395f0511d2bc49c9c57e2d161f493b4ec5ade9121e9652c84a4e8798eb19d93b2962748f4dd0f31d1623cd69dc74364854598e87af6358c94d51d306b159e7623a9a90258adb4554e970911d2c463a1a99d9e764ecd62048513d3945abd4723)))))
(br 141 (k 6 13 0x12335431d3598847e96bacc45bd5b4ce635951622a9a2e82a6c26e6e519054456648d35263114159626e99a931154d474ee3f0929226d092c5b213a4f922b328cada66cb12d48eb2a5a6e631d) (br 101 (br 87 (k 5 9 0x12313350e2291a3a09754cc5196aa548ba669190aa32864ce624c5616ea4705) (br 132 (k 5 8 0x26e8cc751723e57e631122292cd45d6228ea6aaca7b3b26292a1b23) (br 72 (k 5 12 0x131558a1906bf28c9f9b93a28c95998959dc74157351a51d2054598a3f23262d5) (br 77 (k 6 15 0x16320c41682bbccca328343989ba8fc4450e633545c98c8c9a94b0ea2ed64a388cec39895558bf28d3b1d) (k 4 8 0x9d09d224491a5573135498a7737))))) (br 85 (k 5 10 0x9b20a910912aea2a1a9bad86c8ef315f84d92257cc6861b3312be7a365454252d2be4b23) (k 7 15 0x9296d86a6c2f94b4395e489371f23abf23a475594c6f64be4e2631d50493c452fad85b88e3be6c7b54c9d435364c46b4f50d47c8fdecbfaae9b9184c62345274d554d41262b7a6e6ac15354bc98a3e9ea4f23a59272bc93a1a9b24f23a193143458a8649e7a8fa97234de76b3))))))))))
  · exact (br 108
(br 133
(br 137
(k 7 15 0x30c2958692a5c84aa2b0922245114965aab0952b4a52ccb9315565e8bb2f4b3678bb31cbd46cdc4d57a40ab28ea2246831e229aab4c549448aad324cdfe2671124535123491f4952e54a2ac9d29586d30acb0d3246a121666299e992b622186aea6b1152b74a48a55c909545bb05166474a556cdd25eafacd565c98a4cd6b315fea1)
(br 130
(br 131 (k 5 10 0x8daec2843b5b58e4eacc5d9265991b49dbab7292b933cbd) (br 143 (k 5 8 0x992ec9516e5d902b8922dd16e52ae44f98e5ca12a1) (br 110 (k 6 15 0x2e4bb0b722c9731cbba0aa287a5297acd5340c63972176a15b8a0942b731d3229495504712458655ca09432f55cad43) (k 6 11 0x5440c2a5246569521294ab2294b727c91b08e240a86b8ae44dcaba4aaa14958566ad94b375b824e56a527d8e5c8b927e86a1))))
(br 74
(k 6 14 0x374b3a0cad325265246893314af2a4ad2ccbb888aec461a264b392aac5c8af2ccb955a94969a64446eca49790a47d06568fa4ac32722b4b39b8dd16788cb61a83a4acf)
(br 151
(k 7 15 0x2ab394252943525159625325297a928acafa5ec950dc090d2e4c54965284a442054d86a8683dc44955a375434de9e293294d4bd536565360f510c5958dd5554f9b896b761b1106ecad4f50eda4aeaa4ad2da48a4cad8a838cf37430cbb6e99e83904839ba6199e5917b4992d042dcaba092521cea104759a8c746935528f2a1)
(br 87
(k 0 0 0x0)
(br 67
(br 172 (k 5 14 0xb72ccb92b48d2649f172a53fccf156bc95a5c867a06c3255249493288c346e92f07) (br 186 (k 5 12 0x314b92c2a8a8267c9433e4b4f55492d242664add4346ec7d07) (br 193 (k 5 12 0x4a5170a1598ab4b99f2510915a4c8ba4f9572992b748ea4b490dd34e5288c351f125699bb07) (br 200 (k 5 12 0x446c2448c54db522cd5340d5b3753cdd4350725a4a51d9b9baa091d5064a284dd83a1b4b) (br 207 (k 6 13 0x15340d3319f2552467d3d0d41c94a2e8da3a0b76e92f294749f12ebd21e96b3e4a3763e4cd3983a1b4b) (br 214 (k 5 10 0x374c52e48dab42856643d2e505ba67c946e99e9bd3c6e9431f2826ec1c2e6524ca230d) (k 7 15 0x1438525b612524452969a6681ea4a09e4c29745e932204b7948ad26d4f9aa3b2529b0d23b07091546528ba368e83a97a8ed449129f412844097b619290f15194b74a18f89716ea13760e187292661b4b0814d6c248942a094117ac4a829ad84a1928a18f925474a0ce60e4a49986a23c90652254f698e6318a141a6681850acc53d7a4f95697252a093e55b74cf92855ca511868bd4763e16e67d460fbb)))))))
(br 165 (br 46 (k 4 7 0x43486a1294a445e91a52d857124a495bb41) (br 39 (k 6 9 0x38d848bd44b0c946ec7d0711a4cc34929bb410a5b0886d85023890db88a4ae31d5356150883c968279) (br 32 (k 5 8 0x107434911ba92a1a83d445e94b6120e6ed044094ab08c23894241e8279) (br 25 (k 5 10 0x811c6c2a8cdc5bc7d0743452892af4a5b08e258502436e250a8279) (k 7 15 0x4d5714a50917a41d4b611ba4764a86a0e34d872444316d0343cc718d446e98a92a1a83a0434d7a71061a64692f48192d045e94a252bd252a5b08e224a86d85024354341ee250883c9682790bd1d481102a2a72a5536c2435072046998e31a88e237481a094225))))) (k 5 7 0x8d2949494b6117252a057118b411565298ea198711))))))))
(br 127
(br 85
(br 137 (br 152 (k 5 8 0x11d23a46ab288dac8ea229aa1ac314a8ea22a723a6191d9fa5733) (k 6 15 0x11d06eae5799a97a82a3b5152440af37120a5ed84b88529ba4692b052f6c2611725ea444bcc7528ea469322e4bf8284cd263aa116156a1a628ad33cbf315bb11)) (br 134 (k 5 13 0x4c55117e91204b9958814b5762e48d2b5a69dca461d6495a64959869d9a711) (br 155 (k 5 8 0x4748ba228ea1f331176297b4321f3b27e52d3d9992e45d472b) (br 152 (br 142 (k 4 6 0x1e49d29c3c95242ae4a1266ae94e89) (k 6 15 0x292ad90699d05594d51a5ec5d2254a4cd7b1b11b504bb528a79a97b2b0e646d3dc893f2911b5351a9492b5ec242ed2a5192b4cd7e16e5e4cd0f11)) (br 149 (k 7 15 0x314b90a5a0a9a5e96594a6b0f0b92261f054e452912569295c98a142c74cdbb1730294894906c218b2940942314c30e651a665f98a63986dd1ba62d353f186a5a0c6c62829ec6a6b0cb7314bf6e9632fd5b110bf50889629731d) (k 4 9 0x12d4e418e67986a5a0c6c205418dca494c1509))))))
(br 97
(br 134 (k 5 10 0x1c4911f4b9254a90956ea045fb12b2ab254a264aa34a8ae2aca5a991ba5f9a711) (br 110 (k 7 13 0x46d394bd2d28625505b0a832904aa5e51ca5025252245e8242503a88a32fcb70a6c5a96232b13262972314b9388c22a329173094d5024f52d4d509488a727cb72fcc588c7c94ab2b8a829a8d20c242af71b40c96a6b1f4454a6288da95095ccc44e5514c54a6293a5f97313) (br 152 (br 92 (k 5 13 0x63322af8d325ed2aaa1e96af443d1b5ed644b57b4d13e694d45eca4b4a5aa5) (br 98 (k 5 8 0x23a8897abf1365396f0f035936bd4e92a51976d3) (br 74 (k 3 4 0x8d05e69a949d) (k 6 15 0xbe96a7d0f29c645695f8f28f8d34ae5e2aabf4be366448d555358982f6da1a8bebf5cd554f88d4a5355194e4b889a5ebd87a7421eb4abe8b27c9b2457e2fd134450643d914ba5aa9)))) (k 6 9 0x5fa0a41656b921e8494d8f9054753f295734925299a5a95a7ec510f424de9690f4b97e0c3054b4bf8fcf41230547481295720e3054452a475114f58b13))))
(br 137
(br 103 (k 3 3 0x2fca715abd) (br 94 (k 4 7 0x414bf12e2b4975fa0a9317e4bb4c69a0abb) (br 99 (k 3 6 0x11729c992b4a3142bb) (k 5 15 0xa30266f28ba661922e9996d375090298aeca94445dab4445315d91e5195ad3))))
(br 105 (br 94 (k 5 11 0x11f13ac52e452a7ead41c4d51d4a51b43e9ebc88bae88faab392ed4b99a1331) (k 7 15 0x4f4954c4a110250a624c546479074991f4a52eb92b49891f4c572c72622053a4891a2e48f2227d5288fa3481474a550894a35112955a2823090288b746528483ab532b7044a2d174351d16d1b5f9424c94a222bf569312950d638bf2058a9f)) (br 129 (br 94 (k 5 11 0x13526e3e95a5206f98a5662d2e3a8da2ebf11d5de6295c3d05) (k 6 15 0x94c7d174751b1bab928499050cc54125cdd5faa4a717ead1bac507b4f61e26e8fa84b9829315fadc50a625688bb75055c85cc1576a511706ea2e629ea1aa92dcad5f976cf)) (k 7 13 0x14a4893a98942b72a4ad17e4fb14c70c55fa1e82af4445ba4f850ade0a6393141cdd1ed7e1423eadc952b4c74686e98a50adcc74c8265bab72e54a414bf2b59ea315a8692aaca5e27a4aa94bd2e60a28c83c1446e0a998a5cad3747d1b4aa95424b9314f50d2b57ebb))))))
(br 103
(br 129 (br 130 (k 5 8 0xa229d22a0acc45a36a0afc6e92a44966a5232b724e94a72bd) (k 7 15 0xb7226bd2b45994a5697a5bc3c8c889c657a2650d5b976831192b69651a3e43e1aac92a0c238c663a9a9198ba3444632464895e95a5da5c2448d254ad94a8227c892b4515414c63256ca57a3aa6a2b5134362211a35977191796447d21682a8c94929128caf63abf17e294992050d58622dd)) (br 137 (k 7 12 0x22ea3a769118481099488c240840aee2e98a942fd2661976465252fe2ebd27a9293d374849ba61cc52597cd42ccc3558ab8c898ccd1730c99a2e84ab4bd5f857c5d5d424559028d91ea5095559469b95a59986996ec445998629639a445794e712053a2968d977195ec1413a52c66a230a2246ca730e6221e5ecc64b1d) (k 7 13 0x1193744f5ba276ab3752d9294b8ca1ac317e2fd7651919254a343486a32bb55ccc9e93d53d4330dba23abf157374b4dd9292d86c6c465254365e465258e88ca3e98a74814a4ab13d8c92a98a3f3b435862f5432fc2965e4be228ea0ab30795997e5ea2c9296e86aac376623e9118f8389331d92a3286b0e370f10545e3617e86aec9b46e6707)))
(br 130
(br 94 (k 6 13 0x16154489a7e4fe5240e6e29ea74dd1395a5e4fd09938c344e3630e3e2066995661cfc2890248a82a58b9411771783c644494a8388ba0e9d1e489388a24dd1340d1741d2221eab40d02b9) (br 85 (br 135 (k 5 9 0xc730cbf44c48902b90b32fcb995a869d8bf89a845ca2289) (k 7 15 0x5292f2ecc32fdba449395ccac294892e656d3257430c3528915c9431915328e56a1a7f371895643927e4795ea5b0b0214a34ae6e24e932a895b23d3f2bc9faccbf2e5421732f4fcaf12ac74089caa2dd58489464bf88c4c9ba8617edd225112e6562e497aecc72fc29d2288b0e271b)) (br 97 (k 7 12 0x99122b0a823092b3d141145512467aa510f9590f8d9178f92b47e06296262b2a8a44715053add091599465396e246265452946d1f528545113e9063b91ea58bc64a4a528c88ba949f1141cb72949c6c247cd0ae2aca530f08cced4b4ac7b4b9bb1345c599ba5193e4b94522b9) (br 79 (k 5 13 0x52ad3192e56f0341c9b05cc0cdd5baccaf31cbf16ed3) (br 76 (k 6 8 0x89254208faa48b326d42c71028891b50912bb107a0902a889cc0d1723707508ca222d324ca32cdbab7) (br 91 (k 7 11 0x206915044114e9fa2e83c64810a23090346d078c95146692a50a26509d24cb38789d8bb748d851a3317959364984ee82bbc6d6625e8eacc938791d23a8cd051781a844ad0241d22509265988b45d6547606b9) (k 7 15 0x4642362edd2549326c7b10e83a5e0a1584a3448a318a728131c4a91250a5f1b8b92949aec0f683a05295dabc1ed8e5d926b308e9c92fb88aca3b17c889311d170c59153c5da0659ce54214ea7cec930a3bbaa650c5ec2b9)))))))
(br 136
(br 91 (k 5 9 0x95932dd3146ec351f12f28d4a9fc64629ba4c537978ddacc3c87861acd7e2fd4703) (br 85 (k 6 14 0x34c4c5120489aa45e4b389a640b659b74d389a32a50d32352d0a730e629f967191355508d448e69cab4549024b6b6c589af4849915950d618a1af62f1b0bf98aaa62a32174c595931465870f) (k 7 14 0x4a88aa72268b92aa325aa0a328792e59aa428d136e8dd20c9786a644dd0e5f89f9671916661afcd34de261864c94e59c4e368f861cbd59878c54662ebd0c35e8991315faf6068fa7c44d2f8c8d325d0f56887cbd5908f6e91a4b9a696c4c51a267d4c44c61e8ba3e89a5586a5)))
(br 97
(br 139 (k 7 13 0x1419791eab47cbf08db09194092225319246a221e9ea335123371289191455ba0a9f3f0a8c951f4367e6d2569e88d2661b4d08ca3e899f5a65052d418838791a5594143d2a2ac8ca043c98572a5252b89595c6128c84392a81102a509d4ad0335236c20bccf6b2bea954d4d5094888129c18e5d9e91997a949ea542acbb25502c52c69293a43852bca6682264e2dd) (br 137 (br 64 (k 2 2 0x12514b19) (k 6 15 0x4e4b92cd1915f17f0f464ab4e8da628239e57a1750a1565d4652d5481c4595f9568ca74c5232a93a91a232b91054b312329298ac49722f48d3893351)) (br 141 (k 4 7 0x52d7f3120434c9992d048d16b4ed2f296630f) (k 6 15 0x13113fa5a8e9989751c648ca822533f98afc2674b2fe3227652cc551205724c58aa4a86266afcc64b0f13b98cbc4c5415fcac87a572715118f31879a696881cc57e4c4bf51a5f1f))))
(br 139 (br 94 (k 7 14 0x14a94c652526a94a124fd078ca44569691a8b232959425894498a929594a45662681a44828c8395353527f2938919235036117681ab6296b5a76d32ad3317f039fa9a44d2f21c28ae44650f28ab54b511253da0e4fd4f50d3741d5a25e9d977078c94b41) (br 129 (k 5 12 0x296518f68dab69ea3e9bcfc28e3256a7aada3ea52824c8798e91aac9a65fc1d4d) (k 7 14 0x8e932a1234a513d4a5ba92a1a0bf6e9cd534cca395aac932825091a569322e4a12b53d47d2b52925434f62969dd4561285411298cae2b095aa0942a5b488d2648cc760e4d49ea5e4693a5697f4115a5cd844d50e3ca85ba5b44d4f42e50250b750da6b4c5298a4c86ea568395aa546682206e22a4ad2953db08a5a894628d42bb))) (k 7 13 0x149315352365fa5e6994723c38a9c215568da77333232589889c645bafd0f8195331d6f46c2dd4769a3687c960f3111341d098ca4a25319b8a0414a599339fc652d236262328744cbf236075117e838b751d3b2ad193298b41))))))))
(br 92
(br 133
(br 132
(br 110 (k 5 10 0xa109ea05712856e6196160571286922ae43051264caca20ab8a05514863f29) (br 89 (k 5 8 0x935596e61a644de5e24e9689a0a90af4186c24acab2d6a2414ab44e42d5) (br 166 (k 5 12 0x1124ed55795845265e94c7c82a3f3d04a4bb559aaaf47cbd409224f6a2134bb2754337) (br 173 (br 68 (k 4 6 0x2f5354750513755a64d5) (br 54 (k 3 5 0x69af499354c3) (k 5 15 0xc9a9e9360d2e41a8689c153712e57926d312e2854e6292f2bd0f49aacff126d520a5596ac3))) (k 7 15 0x1054dcd32a24155590a26ab27cd5092ae281485294750555905475862270557d4b4950f1a73721e82a6f695e895c3d4b081b4cddaa47489a42bd1a65590649c14ff21e5aa0ac327cd5d091d15669926bd3fc9f30c43e569bb57262d50f143374f52544f0a97)))))
(br 144
(br 110
(k 6 12 0x1428124c5d2529f09d1f4ad2ac8117652b704f5a1635574d3490230d434ad1f9490d5254f50d07ac84eca5355656ea522e6194f9593e4ad6e55a0f05)
(br 130
(k 7 13 0x28f794bc8b94bbcc7d6d1868bd542ce574f0ab8bbd5ebea3caef24a559a7d242ceee294c3b4ab6a6849a9e61d5cb30356af775b6f22ad86bb58d4d95d0c9ca6a5b55352d43565274d472475124bd35a793950d2d4bd6d8b8892756b07)
(br 105
(k 7 15 0x1a4a124c59ef2b6ac2aa94d476929ea5225ea55f4af9bf1d25f29958a586a4aab1072cd322854a8eadc4ba565296683a2692a660b76fc7d074ad954cd2596883a6533495262db1f59d4f555134962ebd049a5d32126975ea3a2f85352995a9e569a4932f54ac3)
(br 150
(br 80 (k 5 11 0x23aa8af4392868fa56aab0ab6a9292a7a9917669) (br 90 (k 5 7 0x156992da86a7aa514a3cb544ad4a35a9a5998ac3) (br 65 (k 4 6 0x49c1d252b6a6b0a83a4a97) (br 60 (k 3 7 0x62af53d3546956529) (br 55 (k 5 9 0xdf27cc3494529aa2bd17898a6a64a535439958c583a4aab) (br 50 (k 4 8 0x1571d535352dc4952ebd0df4bb5529) (br 45 (k 4 5 0x30cdf49450dbe61a4aab) (k 7 15 0xc227aed1b1be4f9cc348da8b2bc910a88ffc986d45ace99bc9614f52b6194344cc36fa4a971132f5128394a5994329c9ea56c337d254b87c458e64895e21a39b0ca737d254b8cc4f97a291574586b6f8a5535295d895a7ac31f4a7186df4952e3d17a5853d619be4a4d51670750d3d22f1355a4a47))))))))
(k 6 12 0x9aaacc3166d50b329daa4f91f534b36198745d3349c52aec730bb99a2e6f96b0710a566929d9270d495561be92aad434b)))))
(br 164
(k 7 14 0x41425a9bc4d2f5e85aa6fa16054a6a8d59e8595324e94e5acad2d4754f82a84929554de264d5712f4d5978b6c752a9ed444df425f4a1b2a6a6aa7a82905b8d848fa4a17a61177a7c1482b76c2a68bd29e9b8bf051b48920a5eacc5ed352252d5f43ca7cdcb54b443b06b3b76a329)
(br 168
(br 148 (k 5 12 0x1374ed4f86a3ea1d2d25092a4ca5a5b06dd14f86a4aa1d642d61ac2a4a950c2cad37495bb2f) (br 170 (k 4 6 0x1ab355f5651aab32b6bd) (br 155 (k 4 6 0x23e96d356529697ab2d525ebd) (k 6 15 0x5eb4ca5ad4a5a7aa123e86a56acdf52f0bd12892a65895c75a2091d534a5359aa3552a25722aca5e9ecb4496969ea5f5f))))
(br 172 (k 6 12 0x13741d250a58ba0a9aa4e41ec29293726fa116a6ec34605bb25949036049bca722810435bb2940dc45366ea1a4a91) (br 148 (br 72 (k 4 7 0x6a97a972244de7a86d345597ab316705) (k 7 15 0x1255d4618dd5b8ab2dcbb3d21a9ea4b2f0a52adbb052ce82a9ea1a7a43c2e902950c353cc305958776e86ea04bd9285eacc44a0a8112696b74424153747d2520add189674154f50d3d08182cad25374821866ea048f926a5156d51870528d846194a5ea0a2566ea6f05b09c4929ba4144ee7a868a5a5eb730e3e82b75023752f1866ac346ea5f43494e371)) (br 176 (k 6 13 0xc310528af492a6eafaaa96828a3abd4d5a620fa1829842893aa12966aa0a4edc482937414c20a58bad6a7c1512812e2c520a509026aae33d) (k 7 15 0x4141135561525d08a5d56ca34d652d58a3567a2d6e24f48982a04b88bd3541a4d5296263c92a14b81625a15c60a61bcb6a2e305105958ef555b6ca14b55d35710c48d3795354a5bc1459a0655926d59e83c90e89af58a226bd4153aa1))))))))
(br 106
(br 93 (k 7 14 0x1174652942429529425198ba062fc9dad5fe83d445f93b20f178ca527111337c8ba37075587122c8f0d2995a883c5e32828bd869b788b8da76ff4bc842268396c691dd035aa124e52141e0a25c8ba0b078ca041bea3c4d272270746d1244c6fcee3e3fe662965fbfd354167a1feb52ad35416f241d3313b5a97effa8a5331) (br 83 (br 137 (br 143 (k 4 7 0x2129c89ac69949ccf489) (k 6 15 0x5e58d2244089daaf0f414b52bc9dcb662a49178c91790cf42cd42a4a0a44a3284d9420b3d5e66290a135b142379865596b47)) (k 5 9 0x43d2111f4a5098793347dfeb316647d317fa2f1b04b67b312631f4652987a2ec3)) (k 7 10 0x236245470f45c25ea248c0c50d3b46d86485094c62656c84a3294c6d66166ada0e7b46e060f7031471326287903a8acd131f21e839098992f25e84c3d3512197a57073fe6626682c66064ad33244a32acb0aa24ad0d48c0e5293)))
(br 130
(br 148 (br 129 (k 7 13 0x8fa6e2cc894fe32911792335d5e91d47c59d253d2b31961861944815bd8459af24fe3227e87b0d473fc9f2dc91a4a869edc449aa629e764756e4f8bb296a9a4e9d91ca4a3a8faa6939cc9f6193d2928e976c327d6b31) (k 7 15 0x1a5865e9572b2ecd34ec2b2a4d3cb598853aac2ae4cd3c73498915eb0e562c248cac0c32bb78e73169c3d190296969d96ed37f8934ac48d0c34eaba9e5aad7315865653cb59dc3d864ad3b5dc7d270dd1aca7224a32cc245865bc3e3e20521958909031f5da331b)) (br 93 (k 7 14 0x17127a814254910740c6484a85214c41039eab642ce5424f489465021fe4ead45ac7c89cf444dfe55de4899bca7988bcad48f9431790a944855b8b881aea129308ba4e81cf56546542848ff2f28ba96429923e8c93d4bd2747c8fbfe6245e42c3) (br 143 (k 7 15 0x12b28aa1a4e9ba7b0341c819a640cb7b58ff41d03a7881a956a4ac5aca5a9eb596b5f95c3c52d3f8eaa7032b62d49f45c4c87ced873120615a5f8bf4ad3ac31862a6c327e074f13ad093eb515aa7a9c5396a4fa2663490ff958448feff698ff8d8d34fc898b898b0e27091a68d88db0c9d89322696d37f851d2da5a869db4e2f21) (k 6 13 0x157133fd1b34ca30b727e630311340c9d509028388ba0e91286323fc9f2741174ed8526c08eec38485b93e97a9c5e4ffaf906c35ad4f0c389a072709d619567fc251941e633d))))
(br 127
(br 132
(k 6 9 0x4845da3e8110226e818fca48d94243d378e8a19a91f1569394a645fa1e1431f3147f69a3643cbf61966bd)
(br 148
(br 94 (k 6 10 0x12f8f91b47e6292b4c8daac4c57d4dd494965e29abacc5255c4f30f11269986559254acab49afc81a3f2d) (br 82 (k 7 14 0x56c354950c8ba3a8fa6f6123e9b85fb22b39452d2d45a90e718691d47d2da482fe1aa1a4c771a659c7dbb5110f498ee2ec9f9d9371870f8193b8f85fa1ebada4dd8d99d614958ecc434d03448b52ad7653a049d85fc6d3b8f9339ba5721) (k 7 12 0xb7104714842761aa4a4a2ec9ab0c288c2b70b52ae966ea7e62208ab24cb727e421465fa42c321ce2692069b9a66284bb4cdd43d864ecbb29c699ba93558dd4fa0492a2e8e92b8fa06374820d3518d6c338869a4d03408ab4892b4de4299)))
(br 152
(br 94 (br 143 (k 4 6 0x97a26d32853708b6192b49912bf) (k 5 15 0x474c226aa211695a428da1f9121f552853a358fe448a153ccc9b8a16989734d56c5)) (k 7 12 0x13d47cbb09d69a5a8797e5252d142815593e2056e11262aac9f34c742d4dd46d215391b5d9378f8c309f99a9e61a4c50a6e96aec44a9c43cf21c5ba5aa769a4854747c9e9ba1ca1e96d36e21845dd442d5035da24309131f30aa72dac2a763aa5))
(br 164 (k 6 9 0x17e9ba5aaa9bb5126a5ea4a8ea845c63a5c57b6113a538bfa685ee845d17a69536ca2f6b2186bb3163b21) (br 144 (br 142 (k 4 8 0x62a8f2d2fcd353c5dcdc4ad7707) (br 94 (k 5 9 0x1a65097e9b8d32cd131f1a69ba7455a6ea718655a6ec5) (k 7 15 0xb534d2d26e6996b5926e30c9f4c90734d372fcb5228b54b4ba17949556bb274d335053d965a5a8bb29d421131f25ab4917bcaec9d3482db654f542bb224a74092d4c88f8eeb514ec8adaa690279d08286c365435a12ca86a0499ca886d95a12da869a499be869a857d5a44cd42bf10d4e94eb520e8f94ea6cb6e22371f4ec585372fd764994ea14b66aa5))) (br 94 (k 4 6 0x14f3311369a6e5fa5f1f) (br 142 (k 4 8 0x14b4cd7925b1350c5dc1d252c337) (k 6 15 0x494496a223e9da5b51a694d4094249481aca649e8815863e8184ee3e4b68765b891f9a859c7d3b4bd2b3752d8391f0a15c569b2a5aa8aeca72c240a249d14240cf49ed36262061aa5))))))))
(br 97 (br 148 (k 7 13 0x1194b4bf08714a792d63252d5969a5a2957f0349c2fcb5a592d49666558b553e770f0bd87a5b1b48447d652f52da68314a769a874b2ad1b9f9191265ed848ca56869c4814854a47d6115356e3f214b5bb17) (br 142 (k 7 14 0x47d33166b4d84c52268ba0751205252c240852d449d594a8ac2c50a5a8d1ed211f4093247d332894b519f91f5955159c649697e2acbf4652d25a8caf430aa24ea945aa062611f3cc648fb4c4ead4bf81832a325fccc40d3331d3fb5b1eafa771f87a373122e87a37090d32d52d2fe2693a2f21) (k 6 11 0x12106d408ab1b6429912d1b532536435123e20cab2d6a2185353890214f1353d4314d6e97f1f90a94558bf494ab90af413b3325ebb242bb9bb1f2433d52a7e23ea55ec648f8ee5ea6b09))) (br 94 (br 148 (k 5 13 0x3c92eac88769a5a5fc0d272ac698b74ee070f46d210529c452a0491485a69987914abf81a3717) (br 151 (k 5 12 0x21e8bb4c24ca5a771769c7c8bcaca751c83ccd1b090c5d8aa394eab1138fa42b3) (k 7 15 0x24c49a5644d568da071711789a1e8d859642a8a9b176993181b148d91b8ba06a70b74e606959a64e6260a6a9f2146509a5a26d34aca8a27038bc7c45c545398ba431f44da68d91349cdf18b1746c6fa9d5614269c7607472668f8d32ad1b90889cc489d454922669a5b395d459d9d218ecec4251d99a6244d314863f35))) (k 5 8 0x129498a54e92929452ab290c754ed314e62a531b23aad94a9a93f2965303)))))))
(br 132
(br 80
(br 109
(br 98 (k 6 12 0x8ccbcff42cbeaaea497b412822f4b521532349ff651d4aa9ba2244e5ba36912692fad6944bd1496ea42759585ecce631124a41e331d) (br 133 (k 6 11 0x31c990992ce9a511a475414415765a966579520732ee0a88b756e43cb55057b2b20a5ec4c8e9bb25) (k 7 15 0x226bd2bcb52dc464ea41555464dd449052f4dd4e882c4cff46f1a45c8bbfd1bc194d47589446f241d4f17aff45c5e9526ed1ede45d1341cdd466ca4951345ca0c1cdda8aec89aaa92a32989bb331055d95e5998e4c845d766393e5bc142b72b4c60a34a6a4cd04a75a9352fd533d)))
(br 91 (k 7 13 0x629765985494f332ec4c98b3d47e3669bfc5e8bb29da628246b75078da571717626cab2ed17998c52ed4745e3711051a751729d478d97705056cdd2b4957a9e95212a9090e752344f64e90a569bc157d0bb95a3699a4e49c5dcae0b6525e8fa4311495ba4bc21c99415ba549673d22e265671f1b69b0b) (br 94 (br 133 (br 166 (k 2 2 0x2c313) (br 89 (k 4 10 0x12b25e568f2a5a0b375e5131267fd844ca3b25) (br 180 (k 4 7 0x25e90cac286a0a6b4997cdd25) (k 6 15 0x4150f08b89b4c931215058a44e92b0a4a26f4b41469c4f424ad4344d374946a4ad4344d252189325cbe44c93414a24dd0536d6c459a6439264ad0f4deb6891374965e2060b85)))) (k 7 13 0xff8db14a724d1f09797f1f7fa6a8e8c58b94b99b4cb30d32428ed2c92c6d2b7f9be535078b898a56ff45e22bb27eada9a9a85d9673715b62976d388c4c8f88c9314bc8925cb3499571312e59bfd175d859aed1f4663705)) (k 6 14 0x2ccbf0a95d94e11283c75651ba98c458a09544d324bd2188b1cad474a92bc10341227116eaec1131337495486228eb1616ab037dbb0b2628591723cdf6eaec5dabcb32fd5705))))
(br 84
(br 136 (k 6 12 0xc58bc6c4aa5f0b089a495a21e7fa5d3f62cac15633d7effa0a6e93aaa6f8a72b6a2aaac514d99b3e1f3117e2dccf42e1f1f0c51ab555a862cdd5617c8b4dd7f13) (br 152 (k 6 10 0x51c4649ec3d1f41d4b67cbc83a36db099a4c6aaf499abe1e8f9bf290d5599b64ad2543cdd49a923230f2d5375e9373763eff) (br 160 (k 6 13 0x1024cb74c52370d1bb191aa27add50e166d9875712b4dd0d7f89941cff6d9372b72b85a6a4663a6ad245d8c5354bb6d98685a4c679b685abc41e32a495abd) (k 7 12 0x255271d1dcd517ebd23a4a5aa24a8cc75354a447632d5b89c42dcbd8787d225562f56a4347d2b7421655ee051d8c8499466dadcbb6e90f464ad376e28122e4295e315252b5195e8712b45a97e56aaa899a88d949aa314aac94dd466e217a6a8d532e4486a34ddd085a97e9bca4bd356c291))))
(br 76
(br 94
(k 7 13 0x1b5a64456b85184416236d6045ac8420a61a48724170a24288a5d0f34c8d44a52ad1940a36d616a248a822275132889d4482c851256c6434c82a4865204912ca33250c326cdb44e1e45d1d8c88941da6c5)
(br 106 (k 6 10 0x1852a28f9948c8822cc34282718c8b36d059aeccf8c9f5551515051d8cd24a4a54232bb33ca4ad6a289) (br 98 (br 136 (br 137 (k 4 7 0x2ac4dd2b0c6aab5186d313742d56dd) (br 143 (k 2 2 0x43cd3) (br 149 (k 5 15 0x506aaccb02c2a529c8aba4949555514a539d48b24e4e2dd1fe6fa1f3f1567b0db559465d95a89) (k 3 5 0x50e5f0b2b64baecd3)))) (k 7 13 0x2823491238c2c859221ff7342e829309ba1aff49d0f33e820916ea6f415c6174910f37d07a086ea0e9f96e67d062e2574185d942acc32dccfa48d249c748690d49526b2841224d3292e26796e48a422de3b1f)) (br 90 (k 7 14 0x9e9d49d22485b3caca822b551484712548985a3a82d244a519282b8aa3496e8e21b638d25136510d6796e30ccf2de522dd19b2a0a8ec7c6da3e26a5594659c4d0b67a0a5b8485130b2dda6af30a0a8a7289c2b23134ad1f4a5ba5252a56867a3e8963433d1f44d96ab11) (k 7 12 0x1bec34990a3bacc49aac30e8240a3ea71565994ec719eaf0ab4294e3eaae3495e36c4650a49acc8f289051dc6947c9330851a3e498b27729d02b713a4499e5050b4d505a486ea32a48dd69b0c859a6b733d264150b3fccf5c63e20b4937487a2f512169997667a3f8d17667a2529888cf4155ead)))))
(br 64
(k 7 14 0x6195644d4f67ab4af11147e4ea58e64bad4d510b56af42b5560af4455abb679b644d0b1554c62257aac82a3a5da22db5a844d1b42e3e88ad4956a8d35a482a346993534d6d5a867c4d29484db4ad2743c87c7e0b311aa6d8bb27489b3d1b47e0a8ec657a89)
(br 60
(k 7 14 0x47e0a7fa3aacaf4dd1595eab4c517d6847fd654d4a57a2d60a8ec847119e6d848616ab5e9aa4a9ba25285af4cf56c4433cdb94857d3e6d9565396abd2545599ead888bd33cad82cc40b782ade27a4f1f1ba3e9124ac456a2250d6a929444bc867c7d1194a355a1565a8da4edb45d0bb8513a5a935194944a59e44ab57a17e9ba325696e4baf58a91)
(br 56
(br 86 (k 5 8 0x126a39ff054d433cd31119e8d11167a6a12685b3e0a89) (br 98 (k 5 12 0xa325c9327e22db088a8d0b22c8f2756a3a95ecf474578db30e2215e3ac468291) (k 6 15 0x4a4899b68bc450b19e69c14ff17e2fca75d86da0b0b26c8f222a75ab549f06da263ea3292a16cf354d330d6a49a443490d468774a4851a5aa4f8a48cf3563e57ad5229d0af48834a256add)))
(br 52
(br 72 (k 6 13 0x3746d5ed0d618c36795e5bab42353a156ad678ea15acf44ad45aa329288956af442d9e6d96e2d537504d3949195eb1444a1ad5) (k 7 13 0x1293fc5ed341aa315ac93899a66dc1420cd42ed3a558abb6cab3556a47d1d4649aa9b315e9ba628d529a9acc7025120a6e9aa11f82cc57a62984679562fd3734c9bc143dad5314657a4a867c153529298a329aaf55a414ad2d5bb21097c2d134c5562ac9f28db606251aac8d5a8af11b5192eb567882aac5597649a6685b3d5a2aa8291a4b936bb113a4ad5ab11))
(br 48
(k 7 15 0x414910445564eaecaaacd2a1565ba5522d50a742d1a94861c163e88824d0b6793f0544ab44a4518291a44ca723e67a162ad0b4a55944c144151229252a2a72226622fd31416f28d5055a44529414ca42c2950430ab6945b91a65597e87c45590a6fa17667c44515660a15b1160531584515651a89a4a4abd085d057a42ccf36c9b114bb2b42895932af5122f50f4663ac5)
(br 44
(k 6 13 0x12a0a8cab262af45e9aa94cc44c48d579365398a6e92a20a46af55a6ac4456c8447caf5aa2233cb7252a89ba8d56851445312d485a5246852a0ab5251b682a3f195e895435aa2dc8caf58a91)
(br 40
(br 94 (br 146 (k 0 0 0x0) (br 98 (k 4 5 0x1515844b93f1113f3115e91) (k 7 15 0x13a24c9d2a2ab1a85aa451126882dd4a3ab6a8cd54d9882fe6e1ad592fda68795b82c44446fad0aca82d458122282a9aa8a6731c2890a0ba15649111f216d282c458122282cc6da1a6828d48296b6d1fe8ea16a8e1444cff82cc6c2354db19e8da3f054763289))) (br 98 (k 5 10 0x9f12f9b8dd89c2e22ab1134cc9342e22cf09f88b6c6da1688c7428c4aad4af2de2291) (k 7 15 0x11f42c4b9112154b55aec519111dcaf6792947433e9298c45564444ce2683a174943451c7daab5007b88b3d29559aa894950d112955aa44931aa598872349f448894655e2ed0a49a7442cff33d1241457a453add)))
(br 72 (k 7 11 0x5b9565797e951124148d3563e4148d354975786a8ea8925622b517e618755ab7442d136792920a86c7d8624c8d4a5562252923622ad11a14a829491156434e3e85c152920b3144882a3e898ca4abd0db2dcd388814d057ac5) (br 136 (br 86 (k 4 8 0x5555a3449b3c43d050a4da268d3b491abd) (k 7 15 0x554bf0ea46aec33c4dd7d89b54db3a8759888a1351a04467cc6aa4aad4dd1b61ba5d2542552f85cdc3ac4c4faa73155b14134b544d05da90b47c6dce93743cd34146aad70a5a505b685fa0b855b4290eab5088879948fa1f050eab523662262ab322beb4d0f13e20da58abd)) (k 6 13 0x16b4dd0b542d743351355e96a56818af49d2b4730504693ebd7f9be4995e93a3e14ebd47e3729149194314c4c546462d6462ca57a8e8bd4a4dd314953a8bb21)))))))))))))
(br 84
(br 136
(br 98
(br 103 (k 7 11 0x98b6cc350d0b4dd1f10f6da1681a269722681821a3f1340d4615a44cdc87a2f191ff136dad46d9867fa2e86a328591989aac43d5b61a867f88bc6c9f5191b5590f45c4ce6f1b50d196da0608f99ad6db45cc32ae26bf) (br 68 (k 6 10 0x3991e26d0217e8cccd3e49b6c36d0b245164650f998bf6f86dafd0f4662ebd099ad26f1f6267fa165aa2eab) (br 75 (k 6 12 0x16a9688a4892a3e9134c902c317ebd2268c89bc3d2740d13ad8ff46ede4ad199481c9426526cad4ad1385b6c8793785a26ab) (br 152 (br 33 (k 4 8 0x8199a52db24cbd25a8cb0c7f986ab) (k 6 15 0x2829692f87b0c5fa1ebd25693a3621626ab266a08afa6e8ca5693a0687ccec221f6121e81d6f4643c479febfbb90343cde94936db)) (k 4 9 0x55a8f193fc2d4832fdb65e957374351f)))))
(br 148
(br 150 (k 5 12 0x8728cbb36cbf819be8d8db8bc6495159595612fe0697a6685a2f0d) (k 7 15 0x4c51f12aac8fa2ecb733c972fe1a56ac21b7034bd2747e63370ad4ae928f9334ed49186819b7454d54d98c3c5999e6e65e9f8b32fca1a8ab1aa73f57cac97f5751d37819be1465ba4c81a769bb3c46eb2b3a5ea787a3e33ca54ae2f19))
(br 178
(k 7 14 0x46aec67a3ebf5550f093598a4ac2b547cbf679124bab45d88facd6ea104db3c932ec895592e20689b3c6794abb5fc342ed665292e30cdb25e30b374b50f4bd276dc6c36e6661c5c6d8bb36e668da3a96a73031b64bd478d97655c4d9e46e3f19)
(br 68 (br 133 (k 4 6 0xa12b44cd4f9ba1f491770d) (br 143 (k 4 9 0x11345c9343c2ec9724e2687b3c9f2f4ff) (k 7 15 0x1b681c650f11b29255ccd6f9b8475b689a5f3750a5a36ca55f881cc4b345e32bb1196d95a579663552d46576a706a97a55aaa46cdd2d464a15d97f4721e2d4ab25d0f6a881cc4daa93134663a226bf25cab4f935978ff4351740cbb8de9ac4f4243519cb85f92f131aaff2870f40f1a43c87b558926281a2644c9b8cc752fc192f44d37436b6156499771345c5ac0e8ecf))) (br 58 (br 133 (k 3 5 0x4b541c6c34a1) (k 7 15 0xb72cca50935b88ca1ab736d665e92ea72b6c685fa8471434950d6662fcb54654a36cd559aec0974abfd2f49c6dc3d0398a26c68fa44d038691744c2acd589a1e81e34a4abeabe8489a07478cb3c46e6e8ca1f1f)) (br 28 (k 5 9 0x43456d2456a1a47ccb311664ba8416549868971846527c814366247d0b2ed438d) (br 198 (k 6 15 0xc3186a696e598b730d4d2cd4e52ccc4dd272fcdf999fe52966bb00c30f49cff6d9773744d5a3e91345d0386855c4c99c3c5f92f03207478cb3c9ba3287c7cb0941869430b) (k 6 13 0x30d263f92f44d665a8ad5e94a5fccc288bf26e662fd4a59aecaaac2a48b54e4b09366aa544d0d2ad196622fe1a45d1351e32cf1134ad17aaa6e8ca1f1f15ab0a1a6794b0b))))))))
(br 148
(br 152
(br 129 (k 7 15 0xbd2dc5a8ab946b55bcb74fe3616b30d33abafc9759e4a16eb525e3ecf0c34756a998bf92b6c176bf7f9576daee9fa4e1433fe4a2c92a5dafe3a86d0429699a7eabbfd3b618ff2956e5e861d2c31489a5a6693a2ca59ac5aad2c8a836b4ed9e2d31d12e52b0c67927416dc3c6d8cf2dcbd36efe08a2ea3acf2f4db53907191b737) (br 143 (k 4 7 0xcf2f4c34752b1ba9bbfcdf) (k 7 15 0x4ac5e9271d2925789da668cc7452d7a57a7699d0492cbcd517ab56d8d52f45ab6e5608ea78e69315ca497b2b2925eccc2cca5a7aba9ea6a8696b3b61c3c4cdb64cd87270ad5a95da09569a8c57f8c5879ba5057316b6919e4496b0f2eb191b6dd16e62976ff9d89b1164d946ff354c33b8792ac8d21e92ad2b51b64d9765594b411b66ac657b1b)))
(br 160
(br 110 (k 6 10 0x32a9e85b9a493528a4af33dc0a8b0b0929a692969268c95edb0699ea6e92a1aff28a528db57a5b17) (br 82 (k 5 8 0xd52ee9645d0f9797f0d041204fa25cbf4acf44dd9e5de7a868cf19edb45cfb19) (k 7 15 0x36cc32b4af12d6294eb5354b0a9256a32bd1febf5dc14b6dc3cff45e4ab0892c769236d1b355178ca6e86cfcb0a7a86d342374929e1e1b6a7818a78b8ab2065ea923ea3abf16a55846c0c8ed257e510bf388b2bcac36908c9a545be97a35928a7355259e899c3d172670b9b85fe558186b3c2451a2e8bf3a9aa435194972a168b7132c32ec46b3cdb3e8388c3254dd198e86a9b7192b68ab3)))
(br 72
(br 184 (k 5 8 0x4f4ad216c50bd43d1f14e38c0d9e8bc641448d87a3325) (br 192 (br 140 (k 4 6 0x13b8d853c6db6524a749606cf19f17) (br 150 (k 4 6 0x62c2d0345c4a9125698b1f2170d) (k 6 15 0x6296e288be4494a59b730f20cab2fc4b8ca418654950d5f9577d1866d8c54ac59c3459c946dd7e1649e2e24b0b36cbd87ad4868cf6164a8d))) (br 208 (k 5 8 0x2fd2f8fd2481a2e8fcf4356069da2e85c345597f2b0d52fe1a8d) (br 216 (k 5 10 0x494bdc882abe92547cca46c3c47f223291b3711b585036da2f19) (k 7 15 0x43c832fcab0bd354db4b90b36d372ad9e2f51259b2a2247152ad46461e47c878ee8fd856a2bd561a57e2ae8a6526e2fe1a43e4a8d13d85a4e81a2e315612963e4cd171670b86cb452c9ec6d3b818b324e53b3d036d9be33c892962f1917e558c52b495435255a8952b4c50a875355613285f994679f44bab51a23ec54365a17f034bc8dac281b6cdf11252c5e33d1)))))
(br 64 (br 184 (k 5 9 0x92a7b0f1b6bba2e24b816543ed6445d95928e26967c648ca9449a3242e3edd) (k 7 15 0x2ad7d234156654f4828695a2ac832d43d234973e87d8e94b610b520d8a2ecb59e90f86a2443433cd28ea7f255a867a7f254361e710b72ecdb9d8d249a3edd18181852a7f034cd2b8ba3a33d85206972953f375b625d3f0e29bb3cddd0c648195e6e90d17ac2c94ddac8af24f2a2f54a19e44c3cb512f19233450af4dd9e449f4a53770391)) (k 7 15 0xa5819035e9aa6f90343db68bc64ad314dd21e5aa326ec945690d464dd2f54a45cdb42cc31d4678ba52c7c678ba6dc0c773e8bb94b1911925cbdc2c963a24c5a8f28cb3cc32324ab548caf445e328692a6e97aa513e6190b30d4a6a8643750d528b43a94a579f4e218681a5a2fe3e8d2768f8eea50ca4492a9eb54bd0af529aa2957a7120886a6e8c9baa524b1d087a6e8cb3cc33563a4650d529c4a361)))))
(br 142
(br 143 (k 5 10 0xa2274d5b88c3409535bcd54de6250d2c98abb7520f2f28a50a6ebf) (br 153 (br 139 (k 3 4 0x71b0a82cf) (br 137 (k 6 12 0x5156451d4355ec29caea2af6169d37354c5ac8d534cc4354b530cc598a7e811aa6d9665299e9fdc46a966a1) (k 5 15 0x2773128541047aa7312cd3f2f8bb38931224b3538b741a4b0316644b7d2f4ac5059f27))) (br 178 (k 4 6 0x97294b3062dc559146c2cf) (br 163 (k 6 15 0xdb9894a67a4b134fc2af6198ceca5cdc899aa5b9b72b2bb2f37d27081d059e9fc5c8994b25c934fdb64958b07) (k 3 3 0x2630326313)))))
(br 139 (k 7 14 0xc31268f89d4acdd5f489408e20899eb3d1f4886ea04911c6e2a5049b74a55d883ccd5620457b3c6797f774fd072662f29bb3c5f5deca8d126a56d8dd95849a06cf10399cfd8741147409225085db3d7741cb6a96820bb4de824dd22cf28569b292f8faf41c56d1a5456793d2751f83871528b544942d5) (k 7 13 0x3ba5ab36781274159b3e6662a570f2666ac1c6ac4cbd0a0ae2998599eb3e1e6fa3ec30c54cd22b8891a395330c46e8e99cbc4bd9e2852f655e833d33b2cecb2a253d24d4a28ebb28ea76a8cf27e98b149d9312f58a146a1a6659cecbd67c6d0708da8b654f59e99c0e82db)))))
(br 80
(br 140
(br 130 (k 6 14 0xb728e5e86a9465796b47899be13abd2d4af2ce068baca40ea2a713b4f5534ae2e8188317b138385ac4d5137d07988bd59aec2944d29e2e5b8bb2ccd529606959074be371f) (br 106 (k 5 11 0x1565797b1337d1b04bd6b1337d0f45d4e2ccb72950749ccc28ea0a9db61565ba9e2f3d2071f) (br 109 (br 158 (k 4 6 0x2cd3112f1ed415d94ea5) (k 7 15 0x23698b1cab2bcb52dc8b91749d038ea8208324d4b1749c9714b1314a5ea3b072ceca88aec4c4b35dccc44d2b4dd2f49d1743e3a4c90f45e22a091d265412f48ea83311b4a4a26661325ec4d17b285a933134960ec5)) (k 6 12 0x41c8d176a514e5958a34e3e44d76a0881956599774b1515949962a665dc4ca3a3ebf8e9332ed2741d1f18a99a3f1746e5ebd126629762268ba364da06c50f28d96697a9c8dc7cbb5e91b44d5711))))
(br 152
(k 7 14 0x25ab4a7227c7b1a48117b3917b49a6bfc8dcbc46d768f852ad54f44cd45d98a69a260ffc49b6891577fce6662f3338da0f1d272d50b537d768fc141ba933c98d2c8d228cd329d129c869125692f224ad289112daaf29397981ce5761be45926692ac3acccbd1264f956894e58a2ec5854f134bd2b49cdf1a65d98b03a38bca72bd354998d36d5799cbfc4396e829aadf43e3f11)
(br 156
(br 136 (k 7 14 0x15534d3b525333742ee6f03544aac5d4713781b14287374b58a2576d49d45aaa9218a5aa82a7cde5e90c2c5cd2b9b97e829335685e96b0b546aa2edba0d28ea8adb2044b9128ea8a9fab6bd62c4c154c75151d5e9ba2f4b52fcdd528bf5b9554ddab1f) (k 7 15 0x4ad4383a4e8ea268baec3fe3a6ea4a97a4e95913535433762e83ccc41441cd22aaf4d5aaac26d54f2fa8e9ab792769229307a18bb2cc356aa56ad4d3898bd92c2c2caa6bfd4a1a65d9a4552957a0aabd296166ac7c2cac4ae2a57f9b61a65aa95718590b6acf442e82155815e9134de3ac5))
(br 160
(br 136 (k 6 13 0x24e162067f9a5762f54e2f58a29cbb0dd56cc226c2c934903aacabb0eb0b16552a9e924ac2dadb1051d95a5d3f17d8a2ceaa0759790e6dc2c63a9cc56ea642f4b52b55550e1624e6679) (k 7 14 0x494dd51c85cf49eaaa2d2bd929e4555795a6168ea364756565442d330a6fead92a62cf45d95b2558b558393d5a4c59b90b236bd45e4a9914a5e9aa8ea0a939be4bd4364d6920add49616414ff5945f4c2268bd3a93ab2c2c296166d93a6acf45297a6acce0f49))
(br 164
(br 136 (br 143 (k 5 11 0x4ecd32ec935ec4d0f21f0b2168dadc4c94ea7a66ff09389a16d5) (k 7 15 0x2ed4340d2746c81b1418aff49d1b9bccc62c3c2cd775356b4cc7faeea7cbe6e5586fa672f87ace69a430b14724d6e638b692655a430b294df40d7610e691549162b7424eb5c2cc59b84dd7b0b2ac4c9be5ab14a76997e29a9fcde662ee0b13)) (k 7 14 0x99aca696e441e5b895e9330b23e8dcbc1f4dfb2a4a297721166fd94d217a92b4cbf24b2dc4932ff3625a97a34d2d4c8996dd349794b4b616d516d9594ea1a6e1ff1f42e9e47d51c39bf050d353e16939fe4b4bf89a6e8391341f0f1d))
(br 168 (k 7 14 0x223553153d4947f8ff36e6a294696257a20f618ea0a4ac96a0aaa98a6ec4c5da1636d5a629ba2ecb529cc5898b0a945faf63f6988a2452a3a226228296e5a57a590d25ea3a8288e9a6d226e8fa262f6aab688baed0f42d1f569ba62a24414db4496622b8de49298a3e96953579416da2166acf54a8e889aed0b47d0f414b6af2c509f4bab69f8c534ada3ea8b550b74154a208fa62b762299) (br 176 (k 7 14 0x10b36d17216a5354b8c750514e355554763e2f6171105d97e9aa3aa5216a3a769aa2e41e3abd36cdd417122ed0b51cdd5554f31469a1f1f14e31e16185215d98a3563f7988a242257a9a85ea24c542e3a6a85eaec90a270b14a5e96f1f3162369) (br 180 (br 136 (k 6 9 0x29d1324c2ae1642c935bb745e9babb1ba1e5452257b1f0db4489ab29ba89a3ead242b68999691347e3a5acdf44e8a29f2d1574d37cd2c5) (k 6 15 0x6dadac513e60532568db6ecd417653932c4ae2a6bfcdb42e7a6ea9422495a6e691556daa9555b58a1a56d3164abd226a6c740fe4ed56164f54ed5)) (br 68 (k 7 12 0x1458fa1755314dd2aa629bb130bb42eaa184916e87562de4aa9ba792aa6e98a5176214a610cb523ce4430b629904df02b68cabdaa98a18b6d37535c4817e96e25fe6da2ea5313359e93dd490b314dd4d41b6859a5115e8bb2f60b5526a4ccf6f321) (k 7 13 0x25322dd09737722c50b6d358a9a8b74d4ff36cd522e6acb5379e90b24ca71ab3d2cacaadac5aaa4b210999e85f53234d5485d95175e93d2ab0b6a89bd54dd828aaa7b812953f56e6a8e8858f32d23e89976dd1324de16234d553977550f6a691d5352e6eb162379))))))))))
(br 136
(br 68
(br 72 (k 7 14 0xdb4388b4155652afc33d4ab334c1edb636c7b23c8b0f647aac9aacc9bc2d1f678ab69ad416a8dd24a4c649b96a82a33319487b4bc9f6786fa1ed31cd2b3fd1b44e3e136b54b616bd01570f98ca50b47d6a6797ad50db5693625c9b5a95e1b6bf4f8d327c8325c9b2bd7ac5) (br 94 (k 6 12 0x41452a3b1920aaca8a8e85d2346dd14a547633852d251e0a476336d194a28cf47d6d8c95bacd5425ca2228da1889723432524824654aad11956a1ec5) (br 98 (k 6 13 0xbaa6a3a4f995474898c2aca43794ce16ab21c12f1313f34863375a88da2e9fa672f54c9f559334ad2740d178c8b54661e25cab1f49f28dbadb23e3791e217371460b96a4bc4d191bc9b5595acf) (k 7 15 0x1192ac216bb55b3cca90d2ad19ac91934837c3489d2519604553031f4d59e8ead49490d2b49f858b543dfe8fb1c55b4c5998e69a1e29255902bb82a5a33d6a47ccf31e324b45117667ad51986a9412f196b23d8d252ad4a715652926ad6788990f0b47c9f0fe8592653b6d8edd))))
(br 64
(br 76 (k 7 15 0xcf04bcdd568ca1e69b14488db21c950faab27cb762b7418aa8d54954648cb746ea1a8cd6482554ad375191681f862c5435192a90d4a51948a3ab50c21d49bca4616e8a0aacdd2d61a15ecf2ee32a5067994ad8caaa25d0f34d8abd) (k 6 15 0xaf354bd31467a3e19e615447547d6a29c9333c9f26cad2bcb76297a52c64569ba62a1a9881359ea8a3ead314a58c9a43a97a269e4414b5568fa34d8a868c52b4bd2963329))
(br 60
(br 76 (k 6 11 0x3fd8629d8e5bb747d2523aa54375195b98f0d0fe23e94b1cb75399ead0dd2cca58591d294529232904494894ac9228e8e42455b656788fb74eab52165399e8c8ad19652bd) (k 7 15 0x4d9a72921a6ec2c5e8b76a931103a49069bc6652cf0cf2e91a98a1a529864a9ba56a9c94a1a328fa6e9aa9306794ead2d6526ad94464156695a94ead67846ab47d858cf42ca76e8694a926087b0d9ead5e9346e85fc3469b756a6a97a75))
(br 56
(br 76 (k 7 15 0x186a515a57966d314a465b6bb106cf0a324586569a65789342cdb63b7452a0a1acdb296163a8dd2b54911f1914b0d6786dc6452c3576b5086a829ba5c5ad6d3f6d844d2f2d505866792d505371dd062565198653a5ccf47e1e6987d24421c8b34922b5122518fa9f6eb14949298291a0e4a51b7298c98abd) (k 6 13 0x95354c52f4234b5354bd0e66217ac2c148d2953156a1a62ca42b57a529aa4aa1a629ba5926219eb5294d5a48cf3758a6911b44cb3678cf61849b0ccf529ba4148d2955a0db2b652268eacf24d7b19))
(br 52
(br 106 (k 2 2 0x19e95) (br 76 (k 7 13 0x111d5293ea1b1925433cbb4aad44356e639860ee3292ab567a3e49b74254da5a95537420a424aa0b4921aa8d64111ba4aa0b7919e5da0a8fc64c23750d20b1994ab46195a879561fe858c2ab36cf626ec6a3eb51bcad2268caad9e30c8b06b6d92a9b2363998e69916ab1a65a8fe459229f0e66f8db565163faddbac5) (k 7 15 0xf64b8a4c649993651cdc5a9194c4c2a8873136787f2de3e85ab4105569855116a96ca59e3aa545948c9847567a3e27cab85b745f9065a9a66e8b515edd1d52a4c50d1b66185a4dad46519e868da989bc4d95e51a0c33d6a57b746190e49b4eb21b685cdd0f34ca7a86d4cb65230c9ba36cf0cf4f95edd8cb1456882ab6524a8eaa5)))
(br 76 (br 94 (k 6 11 0xcf47f0b5130b290d39ba56899510cf15523298cab48291369867a1e8fd463214db45e4c3552da678cf47d298c99444c40d5b3747d195049f4b856b6e1e1dcad26da6c5) (br 98 (br 103 (k 5 9 0x51aacb5103acb748190f1950c2b49b8da2e7f8ad85cdc85c7c538651bd562d4ab8c95b13) (k 7 14 0x6dad4ab1372828ca9cbb28c9f0831f8eeb56d85f1dc428e6a72ec9f0eeb5618358fa8ca14932327755a5c25c8334d868588ca5c488eeb56d8ff42c77185567b08531db64a840e3686a52c351851b0dfe244a74f87f90420a3236cea28a456a04124e268cd642d05b6d1464b9f556dd1562328f90446d8137d395190a7d565bab7)) (br 90 (k 6 12 0xcadd2b495065245baaaa92194a56545586841244ac99455569594752acf0916ea1a8c95a7f1a95e5914a51f6e91fa48cf4a632750555255956a32bb) (k 7 13 0x30cab16e6199e4b8249d529144fab6a1b1905d91657877638df2b26d5641a5424d4a1fe7e5792e30d6647d0b2cd8e2946d9fe55a5cb35d8498eeab25d9ead061144655645a208af488436a230a52c318649aacad15ad32bc8588553adc4984a936758590553b1d4add)))) (br 140 (k 7 15 0x2ca1c9039488fb74ea1d4ca22b3c67a528f91f4683091345d03b2aa22c872cf4a51f28ab433c932c9ba3aa94679263aaf415ecf3a90e4985ab6d3e11b6ea26a32b4836196e0be98afcd320c971057ac5) (k 7 12 0x33ca75456a95434dd0cf2fdbaa51ba27caf28b14bd16e678ad228726a9595e8236926ea62bcab49a10f6199e5e96e579458a5910519e53cdc468ca5a89382cad5a2d4828e65aab66235485ad61a0b598a3f0f16e67cdcd30a32d2f58b29))))))))
(br 144
(k 7 13 0x4dc678cfa7a6e9fc6d2b49c314cf19e99c6db695a4e8f9bf2f19e578b7112ab1bc389e44995ed3528cf2ec3b91238ae2a55a98a33e822744e922712b4c522456a957a2945d9f5ab1724e6fa0e1771741d2b46e3f05)
(br 160
(k 7 13 0x474db2673f13f50d4749e524963acf37424ca1a6edb30c9294e4ec0d9e54d034ee7e3146da669327a9999f3b2bc33d865ac0dbb17062b74bb8bb7c598b39994e354db5e55129e7e17ac313d4ee526aa3b031035a94a1957adb6786da8699b3d8b0f1aa5e90a2ec4ecb350d9e77176852f5b619e6dca6062ee0b1b0bd8b9aa16a5ed94395e55151d3d17a92b15b68ea0b07)
(br 72
(k 7 12 0x55c4d1b47d070a56794e41d8adb20e6daf40e28b1ec9eb62a8cee062f451c0e362d4a52cc1c5376c5715459e9fc3db7291866e96a0f255b0cb52dd4a2d48695aa5948a8b3ca8cfd075ec5c6196e2b56a2757b05)
(br 168
(br 56 (k 6 11 0x2d423e5ecf19f290c352c7414ab6a3b4b8b85da5661c5d0f979175c51d89af487a0e25681d2e2e2ec5dc5d0797b548185a98ebd8b8a76a867c3d0394b6c2cd0740e3e14b0336e5305) (br 48 (k 5 10 0x97a5687a06db08952c5c40db729474569ba5ac1483a06d5) (br 32 (k 5 11 0x67912bd20ab50fa86a9432b54dd0853ea1a44881a0d3717d0d6a8ca33c9d555251957a629ba51) (br 24 (k 4 7 0x5119e83b14559a6ad2d4dd0a2d5) (br 16 (k 5 8 0x45c62b6d29474bd414d50b58b97a94a0a6aa3a81) (br 8 (k 6 11 0x1b6a52f4224ad3754b2f4a505354829aa7d14b1d0bd8ba528e92f195aa30cdd355469e8bd476262f446c5d714a4d56d8bb4a60a51) (k 7 15 0x83a065eb6c1f43ea1a29224ad5f571528a51557b170a38b90f40db72912f528ab0516a32b54628ab44a0e3694b1d0c333cc58b897a27175e8bd4ad4741d0314b1717b716d90345c62a068bb6e5230cc522635af63a1a51f2d259a0ebb4a60a2eccf069215766397a894349b995aa51)))))))
(br 64 (k 7 15 0xbd0e2d5272ac9ab171866d97a1889230ca45e9ab1d17a1b70f47c5e96e6194abbc0cdf94842a3eb8afa94a942094abd8b8db45daa295073760a25ca541e3b8119e29586295b65c57a30c57b6cbd9487d1c5aa3760ba122eac97a6d945565aa33cc32f481a36db948b74ccab14ac33563a3760b91) (k 6 11 0xbd47c3cad23a8c2969b6d52961aaa51f4f2979466f90349d0f6dca4374cf949ab1714a10fa5a5f295e9ab1d))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, true), (97, false), (107, false), (103, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, false), (101, false), (107, true), (96, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2.main
