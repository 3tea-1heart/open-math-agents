import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1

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
    ClosedState 115 238 (0x30040000000000000000000000000000, 0x10010ffa4024104104000000000000000000) := by
  exact (br 146
(br 68
(br 95
(br 106 (k 7 14 0x11b2734c4f8e64ba3e4d95653b84708d2712528fcc4389a64b936912c24c5351c5612072217b314687d10e3f93651956913ca744e9fe2749ac7ca6a5a4eaed299883e93b1f3650248ad41fe61b08e2348a32747d488aea748d53662c9) (br 81 (k 5 10 0xba9aa3a51d1546b24e13646d0fe3893627d1a69a74b5) (br 111 (k 6 11 0x3fac55b27493c7cbb23e0ff292acc75888f204ab5493b090bd274bb1a52da389394a3f1b13aa28db48e52ad9928fc0c424af589224e99315) (br 131 (k 5 9 0x64a8eb12745a962275921cd8e70c7c475926993a5496abb12748d7a409266d93b6488daf5c2d9) (br 71 (k 7 15 0x55b84631c54326db246837926d94a5156998ebd0ff187278f92647d3d4749d5d84ec4d176c82ae4e4d8fe918ab2424cca8ea5a4697ab122a10ebd4b47d2bc9d6ca3a40cd96daa424d35184816c91a63962b5) (k 5 10 0x22ac930cd33845eb645591a3fac46cad4262bd6c91a96aa51d))))))
(br 89
(br 111 (k 4 8 0xb116291274a92d498946d536cc7) (br 99 (k 5 12 0x1311c5364894e2354655b249d11e4695683932b5262d523a9684287e912e91ab1) (br 97 (k 5 9 0x1fc23c993564e21d212c63681a9c4790aaf11b649aaff) (br 109 (k 5 11 0x20eb894638a62c9274a92c4b5083ad4c9988e2d5) (br 105 (br 131 (k 5 9 0x3790e589762be66a3cbc5893aff1614868aac922588992c5c30b) (k 6 15 0xbd3248747c9c3d93a84d5c81a2b37252519623e83490a849c58138451a6a42a44b185a4228f334e521899298d8b18abfc47a364295ea7)) (k 5 9 0x1e449e623118498a8b212c4388ff29d0798b54226ff4bc4bd2399c7d7a4cb844f9098395ed9))))))
(br 83 (br 97 (k 7 12 0x10a5d322754b4819344c9b41c8e28593670af43ea9a968da3857a48b6448481245b29d12946c73274ff428ff51aa46cafa268913653b4e9325eaaa2f491328a396b5422ed92171f24d1e3891d274755189120531585aac9) (br 109 (k 5 9 0x1464c51d5791d58956c90aecc4815ab546490a6c936578af58b1ce1) (br 105 (k 5 8 0x1c2bb08f649524cabcb1049cc4916a962b50de3193ec7) (k 7 15 0x9f2ac0fc9746e42989313893147439c2485abc47946915893a2ac916c96ac717a429464cb842c47183a26478911cd460e6a1a3ca35d956c928a7fa124dae2424e244d2f28e6215932af53d17a51a352d265c20fa48c4ca363b545ea7a4893a5196a276a3c9d2f2375f50c489630b6485ec84b128d8edf)))) (br 99 (k 6 12 0x53515351fd5e3657636556c935499131262c956545908854c4c24c4e248956bd176948bd3092d2ec9ac7e424847944d22b5) (br 97 (k 4 6 0x13f17242589b664956ff) (br 109 (k 4 8 0x49cb5384992acb12a4d5) (k 6 15 0x10e4ba42bd2449d1aa7097aa91764eb6441c908feff5db244bad41fd0725da6b112d23cd95a976a310a2648f28d07699c26cabcab09d87eaf216ab649c25488fb25761924eaecab2d5aadf)))))))
(br 50
(br 107
(br 94
(br 88 (k 6 13 0xff51d2311a69937596548ba2641c8ba0f274b503c09049ba6691a7e7fa5a90a2e83b8499a4f1d25256569208222bb7d69569bcc24a3921426666ca5331) (br 108 (k 5 12 0x215c231a9c9b2a49d1c47b153070c2288e290a6453a46c1) (br 78 (k 4 7 0x8997e349c5414844cd293ca8331) (k 6 15 0xbcccc4d14e75121504e153cf43c9325489a3a941484e19eaec89a4248541384b695284a8a70a77611c2599e859da89a4853d2a430a66f23ac2c1c68a608f23e93236871306d329))))
(br 108 (k 6 13 0x29cab06d4b5625589d4b47d5184eac4ab28c851c52228d524f47d2744f4b4589568f4cb0c0ba9698e8f5893a55946bf1622c67a96a0e3690a1b45d4b532bb1134852f3854e5f870cb46d58946c1) (br 78 (k 5 10 0xbf2124ce6248862268b64a5154cc914c6064250ab11633b) (br 96 (k 6 9 0x2a49929c7d1628a9dc6927a1d4b11328bcf616163711634d147178aa0f2d11558a528584896c8553cec455295894e2dd234a57703) (br 106 (k 4 6 0x4565a2ed2981a764b586a9) (br 76 (k 4 6 0x8f61ac42c606bb13d1751d3ba5ac7) (br 112 (k 3 5 0x2ecbf2dc85cb53b) (k 7 15 0xa34c47120696adc5053181b0296956bb2fca385850b399ea6620c852e8da2a4a72694d2ad264a5335b4aca133d16154e7a99a531d3024d8184747f20cab21ceec72fe761b4b48c2428db791546050a2a952412422422db6882714c65ab117e2dc772f22c8e298cb4aba4c5fc0c5197f3b58a342628528c4c6063fe5ab74ec47afc5e5314297e3bb1d6291))))))))
(br 95
(br 138 (k 6 10 0x5b9beb108d64a44d93547d0d91de4e234914f43d1f6261f4a72ecb17fb046daeaa9014692c931c7148832548fa9d) (br 108 (k 7 14 0x2a4409924b562212bd2d44d90eb14e8c32cd22558ab36d528f1b65e92691a76a293b4be4e849222d4a72053d2a4b1245c307048b0d3a5a9262a49b1c57a55a8c28cfa12eb5308f23895d4b5026492255b541f4a34088f58922c1) (br 148 (k 5 9 0xb71225497a58b4c8f8b12f60623eb1384bd84b7c5bb6c9da06c114d5a91a9e97ad5) (br 143 (k 7 15 0xb523491324bd03fa0469244d0aeab0a3ae15a9a1469825e9527517a5a8c229cd6204721752d474bd3a8a92d57610248ad48d2f527790ff54976499aa6097b3d0ff608bb64909131a9c6dbe3fdb625ca72458eb1109589525e89b22cbb28d922dca3618b72d4b154cff6d98e9d) (k 7 11 0x183a12f52d15246a929697b791825ba761c31b41e5a31d7ab116a4697a11e7f5ec6f902b524562930df2dd629d069a48c927526304a996a06bb25a8192d5497a21c8131c96a0691588968da81ac4fe11eb1354a32f526244712a46f96e48ac53a40cd53249d2a5773d)))))
(br 89
(br 111 (k 5 13 0x1574b503215624893a5e96ad309158b1c4696ad523636cb18aa06c1) (br 99 (br 90 (k 2 2 0x2ec9d) (br 78 (k 2 2 0xab122b1) (k 6 15 0x976190e14d4655ac47d11f28d3b27ab9a0e29956d4a62850fe7758a44968fad90ee2d90a16a9a9e885244ba969b299127898f25180b32748cb47f9228d58b041f532d5))) (br 97 (k 5 12 0x398cf0b475150ce4bc4e4e8da06a72068f93ab71b62ae7f64a36ff) (k 7 15 0x71505310733560e2d4b12a5fe53b242c5fe29e26a2b043fd6a4c95217aff608993054ee120ed925e9da16087428de3b92eb112d589c26a96a7f17a9690abb4544896a3e9529d7f847abea9a1c1dc7f4cd624ebfc58922aca8a70c2e0ed312d2f5fe70adc55dfe83a9627ca793842bfc85c1da62d531505aa12755cfe5192e58bfc47dff076096edb))))
(br 71
(k 7 15 0x324d5073649b224ed9438c110e55b65c2bb2dc6496ed321248b1cdb12d4744d58a06498e10712ea5ab16c9aa0da708ba3ea5ad940c934c84fc9c6342ce15e8d924d92262caa6a5eb64c94eb0c64982619c23552e23699bfd463560e6c956192bb40cd55b8b54b44eaf4d93047f638b731db63fd3736c9730d2727cc76992d1831f40dbe9b)
(br 65 (k 7 14 0x162d33047f9c25e9aa60adc70b6c364fa48b1c2649d439fe39aec5ba2e4f93d45d299f870c4d8359c8736c5bcf63e7fb0c30d4e9ba4e42e0e384c37f93e558c9354c327d6e183073fcb76d83fbfc9729d07698750bd53cf49e8febb275150fed9638b5204852449d176a9305be9b) (br 62 (k 7 13 0xbd30c2c859d52917a934542459254a74d917a47db2649c210260cf4398c7211616090aa4a63131b25e91a4ea8d8e5b84eb24c7305be2dcab2d48d3546f9aac96d86cad49930cc724298a066cb25a6a7) (br 59 (k 7 14 0x28cb522cab24cb70b563992db27c2359227499699b26da1c6998e7313264896ac4d523aa9324c19c89321ce64fb0c5b98e354c75aa445d9625b9a6264c11ed1f2dd866db841c2c3538d5384878b92e839fe558d530ce13fd6e186ff6d90722aff698ab07c4f3fcc147c7f63854b24d32ecc7305be9b) (br 56 (k 7 15 0x17a5b9265da62a29b6ff47463c242057130626b3893589b640cd9cb860d146497b1d4267a504c195b0c648b737cbd58a1c6196e6f98e909829117658922469aa5e982e11824c97a838bb648c12f4a76a9b230cd52756e1fec3354c12ddb62c4c32f5a6162c934c85244d51926aa5aa911ac1275be0ea9890abd2758e9b) (br 77 (k 7 14 0xa30fe8526240b54c114e4393e3fca76ab0c4392e538c18b8a761a0ee118649a0ed913e7faac2751d514a4bfd92206c96187924cbd2d4916aadc6496229c973fd866096edb0b14f8fe4b94e17658a1ca725e0ed31224c96a4e83fb04b59687f29cbb2649d428993057a304992f49d6cb1c0a749a06b113aa92ad9240d6e325762d5aa2d52d63858a528aced1f40d82df) (br 97 (k 6 13 0x12d10b3850a47cff4c9035196eb135498945244419eada26a3a4c65aa912258b24244a92049f2149a15c996a549968d9354dac121670af42a6624c9229d) (br 72 (k 5 9 0x1465bb24e11be5ba5ab5354d930437c9a2aca3429b2c7) (k 6 15 0xc7474d337c44c4590a4c9cca312d8e6a839cb4bd215be4996e6dbfc5b90a4693a24d924c9765e8996a84c90abb2adb21aab52dc85234996da1c5d9564997a2f4df608992a4d52f52d6c96e699b6e1))))))))))))
(br 44
(br 107 (k 7 13 0x304d53641b4bd235622c53a6c9aa609dc5e870a3ab1304d52f4ee2f54f2b0c3589b2608b1174875ea6c439474c45547562708bd609aa21cb1385b30703567aa718475455821c24dcf5330c30b4a5151d57a244af28c876c93a7d) (br 89 (k 6 14 0x2da063993ad331cc32f45eb6424d1a58b242a90ac11094c4694e93260b540a3608d2649d5293656a468d9488df324d35e8934a4bd4c8d53653a7d) (br 71 (k 6 13 0x3046c932579765ba74bd324b11926a96e6f9a66d864b0cb734cdb3ecac3a9b28aa523267a412127092231cdb3ec1c6c96e4e84891abd274992c4e29b) (br 65 (k 6 9 0x4a5153645e96264cf421499274ef611c28ea1248cac48c1c3aa2a6ca522f49d3267a36e5636d3d274d9839f46192e514c11fd8e5b95e6f83fb1caf182df34cc32dcfa9b) (k 7 14 0x2f4b1324484c1a2a3a475c2849232b09d324e617b314251d2e9c2364c1276727717642491639b7070b76a8c3588c32dcc75e8b16486d60a6c578ab6498e699865e864a756e09ec1146458f655b1cb70515a555505824e97a3c992c31924cb4c6491a7090a4cb6d4e7d)))))
(br 38
(br 56
(br 107 (k 6 12 0x1214a481514ff31cd5322b487aa0a745e90e4b5626da429b10958922234d9354912f5c2a08d9456432b13e578fe6a9522a5214e96237cd5455766cafc2c49d998e1354a9274b1858872049f385b307) (br 95 (k 7 14 0x474da3e8ea09b2bd7745484c74551ac118e649b291091485b2bd0c73cad2aa8e19687f9872d3851d3a9922e8c74851a4757ab122a6c8df3a8df2c57aa90c8b54bd3c9b24096290922364b124521b48791e8b13551a356829d) (br 89 (k 7 13 0x2348b25c9d2a42edbe638df31cdb8fdcc579be638db37cbb31e3fbb10a5493a1beb113b214bcdbb984eac5214bcdb13b61dd9dc428ba5e93a6a885174bd3549d3b83ce45690543d5052d324a73d0c37f92e5796e2dcd56f98e9b16eaf8db3f95e979fe2c4bb455bf2b162609b22a49d2c5a65b9be638b1275b707) (br 71 (k 7 14 0x36d212c4b487a204bd2c59296a833d25e909b6588d31e43d17a58b25414b67a2f10947722b487a64a829686d9a78f15f57214d940d2d20e5c979b6909625a43d3252d5067a2c4b487a64a8296cf45f7328270a5e909626dcac5d96e6998e6dc1c11a428dabb2dd824888d2457a4e8af37cdb549629b) (br 65 (k 6 11 0xb11a66f98e6d8bb4cd1536776770f20aad21ea5aa09933d129619b72b1766dc1c1ccd5549215e93a2dd629b) (br 62 (k 4 7 0x304e1364d52f437d92609865baa49d) (br 77 (k 5 11 0x11a2a8dac1244d90d34851a2e8eab127ad51826aaa42bcd32dd1a54962bd0f22c51a9d) (k 6 15 0xbd2342e9aa5497a4693a18eb14847fc4d2f36f2e2c481324d52a4bd2349d247767717a468b10f7134852f36cef7328a8492270cf469921619b72b176639b707))))))))
(br 152 (k 6 10 0x126756345a9aa9d1ab291b663b646a90a2a51d2f49db086f90a77b98d94a45e4853625f1f565474ce0ea7) (br 176 (k 7 14 0xbd274850c2b5354d92a4e10b74e9c254a0463b046096d3656a1853a214c330552304e12a4c32dd7a9b054b04b5208db958c736e0e1d49d4da3c3f8b73848d60929454d9548a93857a634754a454a4260b656a204614853abf1215a9b2252858ea8d155822f4d9708e1184d95493ab3) (br 164 (k 6 9 0x755e93aa09b26457164a4444c9b4688aa34b55f9ae6c94ec111a46cab4a56a6c9aa1b35d4257ae1) (k 7 14 0x484a92169e9b2c11b260952e113a3aa0431cd9609aa6fa7a37e5615e4f9531f4549d3657e418d924c9d4f46fcac4993abf478c12a4d9275ae304d51832b1aa60afd4e110b736cc385a5230a2a3a9b22f4b516e70952c15386d9352a67a83a9d1e0c12a63e2f4eb914a45ea0e6a96a60952d94557e2a4d914ec1355ae41)))))
(br 32
(br 107
(k 7 15 0x234304bf31d1a2e88d474da96ac4d924453a2a6c91d5a5623c8b748af4539626ca64d50d92c57a2a90a8eaa4304e12645b986a93561627c99384d53f80e46f2dcf2235524caf4378f63a9c24c96ec13554e29caf11e4892e839324d95ebd17aa915e51b05b27d)
(br 95
(k 7 15 0x6f992bb354a70638b65a28a3a6489727c9b3691ab11628aaf4790da13657b657a9106d3248d58a046c9628aaa4244b52a4c15386497b1f3a8bd9489729c9b2bc136d527ca334a42b511b70a4e812444d9023f95ec91452f60e89a36324431fd1e94aa4c16c8792dca93062a7d)
(br 71
(br 77 (k 5 12 0x4c97a754a515364305035d8862b881aed098a8c23f8ea6c96271) (br 62 (k 7 15 0x17a5496ad92065e9d454c552915e6496e6a8af6090a5e9533d0d337c4f9e90e90946979b7a90c9619a65b8a3639b79722a948b56c8d5324852f4a99ee14649522acaf37cb760959577b2504e1a48c92d6c3730c96196a5b9a66dcac9e9b307) (k 6 11 0x18f1719cd52a4428db3d0ce8b9aa548851b67ba91b22146d9ee5c33a2e6a9522f4851b67b731aa5b9be699b72b1765b9a6639b707)))
(br 62 (br 83 (br 105 (k 4 6 0x3c9b2b52146395e5ba64a9) (k 6 15 0xe149cd53fcc910b26d7a469226a8752f4d56088d64b1cab2d45e9524696a64abcb70b726d82469aa409225a9521d44898254cf592df0d528cd95a96e6190a354ab384b74c952db)) (k 5 7 0xbd85cf4751825e9532917a3ac54609a66198ed9)) (br 65 (k 5 10 0x42d29454d90da42cf464982128ce6a953611b661cac639b707081649826c92d589529b) (br 77 (k 6 15 0x2c48d244c73542c51a9ea3ac9051aecc736cb1468aac106129cd54a4754551a699866c92258af46ca142e97aa9) (k 5 10 0x24497204609d485162489aa6d1163d93243992bd1a65b976439224c9c25e9aa8d)))))))
(br 26
(br 56
(br 95 (k 7 13 0x3e87a8e8aa2526ca04dac11615a498b12b49c2916ca52538918aaf4364fa2a8a75eaa418e79368ea64ac42a4bd5c4b148491b4857ac48135490a8ad92f46a97a3edf4a236c364fa0ca12a2922d51b2b12a4f224caf2f6829d) (br 107 (k 6 11 0xa930469af45e9f4549825e89d244d52a4c110e58ad633a3abdcb9dc549823857a2c49d354a9304bd3bd842c46da0c6f34c521628ac0cd93c915a08d996a6c5d93a51d0b5884eaf5b307) (br 77 (k 6 12 0x1622f4c1484b1b48c137969698a469d0460952698df2d0639769d245aa428bb30d522a582589e4364faa697a8e962c9) (br 71 (br 83 (k 7 14 0x1212c54138470a5e909b658cacb898290962a09c2245454251d38657a91b25ea062f50395e5c8ea8a849c249d1795dcc619fe0ca3aa2a12a09c25151d424e195d846d861db4ff5151d424e19e8db1865b9a66d98e6fcf75236c5e9b281cf72e49d170c33feda8ea8a849c33db98b136c619fe8ea8a849c33db08bc6998e6d96307) (k 6 12 0x9d13a3fcaf2dcdf31c3a5151d40d15424173d13a3fcc737e7ba92da2aa3aa2a127089d3bd84979fe6fcac5e9b24e96307)) (br 65 (k 6 12 0x2ba618aa6ccf46fcac274f221cc6aa977071865d9b6639be484b1504e10e85d1b49d3b85e9927d47545424e113a77b08db2c4bb4a533454d91c277958c72dcdb2ee0ea7) (k 7 13 0x11d2744a57a6a93b3d23a4293a5ed84579bf2b17a4ec1c325228e8c1a2a12708512825b1e4c93b848db51d24345424e10da5e93a77b9945424e110a5e8da4e9dec22c4c1324bd958c12f4c983a9c378a23c99245caf3fc4eb7e5636c699923ccf43ce5c6d85134c79282c99edcc6097a64d845e17aa70e4649d4d92760e7d))))))
(br 152 (k 5 9 0x31cc32f44ea526ca6cc68c9474b53553a2f479244c92a49d6c8bd47652bf) (br 164 (k 7 10 0xd91fc9d0b548a82708c72dcdf38582a71827092f3fe56304e1838a6830fe4e8bd304e110e51a5e6dcac6dc1d4e8f0b8b252d2d5222f6824546136455609c29b04da9ca32bd826c92f1751321d7a1dcd91853ad7) (br 176 (k 7 14 0x5a9527f3649d2822897a648d52d49d2a4bd1b2c93b864b0cd336e5636cc783a9c60952708bd0bd619be6dcac6dc1d4e8f0c92a4d92f4c24c8a918582708c940a6c6a8a29092136592154b7384a9608934a49d13ad95a8e15eafc215826a93a184c11e5521457ad7) (k 7 14 0x454d92744ecf46fcac94a2a6c8d92a53abf24270893275133b8909c33d2989db98df958931d49d5fa3c4e8d995a0c5e93ad722a4ea522f56d3649d45529635094d656274d945529b98d94a57ea71825493a304709826caa49d9ea0e2526c8c22a952c1182811b2e14d8a927436529154a9609c240a6fb2304609c3a913b731fe6fcac4ec1c608e11c29bd4875276e7d9598a91b2b50d990a757e29)))))
(br 20
(br 107
(br 56 (br 95 (k 5 7 0xbd4b4bb1825897b290aa84c541e5694e95251982d9) (br 131 (k 5 7 0x18eb12669d15eaba064d666bb09d3ca426d82d385630b1766393ad9) (br 149 (k 5 9 0xc12a458af4619825e9dc4e9b26a9525ea6c1847f609526c9326197a7d) (k 7 14 0x42cd9454589aa549823857a2c49d35461aa4c10e15889e384babdcb8d923a70de44e9aa549822bcc31a57b97dd8c12528aaf423562549aa6091d4557b97d49dc589826a9525e861ac4db28f2e2a4bd08d589466de5f528f0a930470af4549825ee5c548695e8d92f6c3bb1824557a30cc12f72fa93b8bc7d1826a9325488d588e14845d2c57a9b)))) (k 5 10 0xf24ca2a3aaf45e90ad920494a2a519b2c1061858ea6caa4408a2909b29d))
(br 95 (br 62 (k 6 12 0xb5354a9304bd4f41fcb7648f25496a2a68e9d1aa5e93b2912e4d946578511aac098470d85215a992144909c53a23c9d54982d91025493b15) (br 84 (k 2 3 0x61a74bd) (k 6 15 0x70cb4514748d2129888396e6f98663c2428cc51d588d29d0a2d8484ac44a7221eb4b314eb6426c8b2353a8a962bd0b14551a5e9b2c914530893356529e8f23fa2a6c91d588aac1))) (br 71 (k 6 12 0x933649d1bf2b0d2618c3d48df959c46c9630714c308ea31db24e89ea2ac1354d911abd17a5ba64309b2a92745eac4e29b) (k 7 13 0x3fc73384c3146af31c399c2619295798fbb0e16f8a35796e63ea4429524e8ff2bce130ee63fce12bcc317a54a3a4ed8776234852f4a92743993a6a98f73d49dc579bf2b1c257c1c8a9b24e8df9589d839f437c7f24e7a264bd1d47f948c12f4a98a8a94e861385b206d5da7c1febb4facc41da6af25c609aa64b6c4f92ec32dc609a66a952235624eb7c6497a1fc5560b1ce29b))))
(br 56
(br 107
(br 95 (k 6 10 0x17a94ac437ca3354b1426529d0555895215e912a4b15ec541d5624e9526aaec5484d9e53a204f651982d9) (br 131 (k 5 8 0x5e98eb118e9d25aaba66a3aec242755e87231cbb36d214e85e8ab6d385630b0af26d7a63976d9) (br 77 (k 5 11 0x40d3b589aa5ea35692074113a6aa76428bb45606791825497a5b4e14c56290cb49693ad9) (br 149 (k 6 12 0x2a49d354b734cc324258af45890a469224c9aa5493a2bd7a771865e9f4425629790936515909b6a7) (br 59 (br 212 (k 5 9 0x5ec2d29183334543caaad913b2f52d858b731ce130666948bd8a89d4b5b397) (k 7 15 0xba3aac45b93e8d2649d354a9252859c28aaf4608f2aab641fe639b47558902469222c49f2bcb74c9aa5493a2c48744d2167d15474675ee5c4250b456ae42e76819556c89d2ed291825ec544e9526a8ce40c2c429024eb672fbb)) (k 3 5 0xbb42d153647d))))))
(br 95
(br 78 (k 6 10 0x6f9a68d5f5690b69d9263b863a447330d7a790d28116e4f97a61aa431e120ee792f63a26caf6966246ac424cd5484619262f922bd2c4f2486fa107bea72c8c84c8aeb315a4a2d9) (br 84 (k 5 7 0x769e9225d47494a2a4b5b27d03ed85b28a962bd) (k 7 15 0xa73547d47427a948af29db2811e4da3a8579465ba04fac10db2dcc94262a0c28ab2576948af23e754a5c22dcbb29daa8d0df948c99e94e32470a444f946539e5b224e9129cd98aaf446cc73feda9e828db6aa5b6d215d3d3fcc73c83aa2eff4ec7fcc48da2ee1968e129b092e83c9b5698e99237c839fee1304db15f5722b2131d1a37c839bee14757ab1)))
(br 83
(br 131
(k 5 11 0x9eb24b1484b330464b4cb71b26aaec515099ea4258b1c6396e589c2db)
(br 77
(k 5 8 0x2dcbd27a2f626909b34513a7f1a66fc0c1e4dac1)
(br 149 (k 5 9 0x2f592df384d5364a0a42589c2d30b14864e304b18b9fec31868e9c2db) (br 59 (br 158 (k 4 9 0x1024ea4260d1464c7509244e1) (br 176 (k 4 9 0xa9264c9174d52f4589826d2349d) (br 212 (k 5 12 0x13927c73216c313a4fa44e1081354c92a49d98a8a2349d4e6128e921489c373) (br 221 (k 4 8 0x90d150947490a44e11213068a84a3a7092397) (br 185 (k 5 15 0xc75891a409b26a9925493b3113e9cd144ec251d13a4fa44e1) (k 4 6 0x1b6af0da8e97ac313a4fa44e1)))))) (k 7 15 0x1c2d9214a923a70b04589aa5e8c360944699b2639e43e8c140e8a489c32d1fe70d046097a58b2430cb12a4e16c9aa5e982384912c4a9304f21f4e1354852a4c11e8a92c65a3868224541304bd2c5921d09d244b12a4c13c8d5214a93047a2c65aa0891504c12f4b1648d92a4c11b6699447fa2a81cb54118e7917a58b245e0b)))))
(br 71 (k 7 15 0xff2dc4eb1cdf10a4e8c737c8e2bc97186ff2dcdf212c70e885274514e185a3a81a2a84874173d18e6f8937fa5e2f49d24e4b96e7f98e6f874514e185a3a81a2a8482e7ba915e619fe2aa3aa2a127088d214a9274ef610af979fe6fcac6a9b228ed92ec7f275a66f96e34db663c1ca085b25c48b4e5a2a46aa74b13c8c11d4bd27447582b14686124c7f1d484c54b1365929b) (br 65 (k 6 11 0x4a46f98f1f0c63ca533710a5493a3549d9e9dc6fcac37cf231ed6aa9770717a4b93e609863fdb65796e2ec7f639be9b) (br 62 (k 5 10 0x3649d0f2a08a224cd9969933d1266c93b731bf2b1b23a9264ec1c5497a648934693a9b) (br 77 (k 6 14 0x810df36cc7468aa1e47f36b0448b54d907536c6d235aa5ba642d92e3c8c936cd34692d4748d3aac419261b5473474baa920e8f9fe519663655e5b8d316d8e61af431cbb2c45daa4d93c91a9d) (br 131 (k 5 7 0xdf31caf1623f8ebad15e639b76b0bd589b3550d94395ebb) (k 7 14 0x174d5234bd274c715e6f96e63dcc4b95e5b8c136cd56f98fbb0bd7f8bd6f96e6392721d572dcc7b9ea42f4935890a5493a18685926ff354c71229db98c92c4852a49d0937fa5e6fdcf9a3fc2eb1cdf162429524ed8776214a92742c4937f93a6a98f73d49dc2647a2e97a2f5aa145414e96b4a47f992639ab1f0c7b58f294cdc6a97a4293a77058bd1b29d354a73d06dabe5e354db30cb77f9bf2b)))))))))
(br 152 (k 7 13 0x2a4bd8f9d58d0c9505369d4a441c9f699868b98ed923e949b22a58d2752918ed93b89d56c8ba5ed94a45e25f1f51d3383a9c3a8bd244d5325262a71a0df2dd926a9531f4e8e12f44eb56521a447872288f630af4ac97aa0b5491122c92a428cea228ce6aa75b2bf) (br 164 (k 7 14 0xbd1a424d291d57a2f4d56c8364a2d54e8b8cf49d3649ed05920e4754a56a9104e8eab548932348a0b42992d5b231141648d23c9b26108e97ac92149d23e4ea52b50db5ab64c3610c3859266c9151847f365362dca36b86352d46c54d95f851b1cb32dc89936d725edf2fd4ec117a3aa5246d2d6c9aa1e9292fca74683a94ebf4a4d95a932e1) (br 176 (br 107 (k 5 9 0x8594e42b04468b4a9cf2709294caf4538ea1eaa49d17a4e952d9) (br 95 (k 7 13 0x5556926c28c8f6caa5411e41bf154a582709aa8d1261531f24cea24e522a5211e46130430b545d1c2548c2909837d6cad42d49b408425aa7930a42549b29d24260847aa521305b246b246c99254828db2539e48d708a2bd) (br 77 (k 5 11 0x852f4d930a82c92a49911ac111ae11826c91a81) (k 7 15 0x1fd151865b8e16fa4c5798ed92746a8c254982428f2206d2a08a2648549854114461a046197ae11926f98ec13b8c928cd52425b9fec334c64b6e562dcc723a70b6e0ea70c28a85eb04c9264ea31db24e8811847950451324325866f9b72b1a65b98e6dc1d4e8f)))) (k 7 13 0x1134a5153649d13b3d1bf2b2528a8a94e8c16cafc60a427087f274a624c9d1c3133b8df958d91d494a4c2d4a96ca528a8149d5fa3c6c93a95a0c2f4d5306163f8ab35529498a96c93ad72e69697a6ca2a9493a47d2d2f4d94549d4a776275154a75218ed927529c29473649d455292838d42535958d94a57ea7))))))))))))
(br 152
(br 62
(br 95
(br 108 (k 7 13 0x12f2a49d3889eaab2f50ec28f2373923657c412bec2586862a49d9ca8c1249d28d4e2e8b0af49119296aa539274e2a4c1c29c5f30b3a21c615e84d92eb5348e209baead5122d56d21d451c51a48891234b36485753dc8944c92d53ad5) (br 143 (k 6 14 0x384c94e4d50bd12e57946a5498511e53a710e64a4ff49a06aba7297a361370324d6e619461dcdb11a64a4cc328cbd6aa9c49d3f62470d5d396a90325ca33565e324cd31e3713) (br 148 (k 5 8 0xc48bd56ec238b7c5bb6cc72769e8915ea92388b54f5c2d5) (br 83 (br 141 (k 0 0 0x0) (br 168 (k 3 4 0x2dcdf28f0722ed5) (br 173 (k 4 9 0x97a72b72aea49264ee7a5ea1e8bb54df) (k 7 15 0x6a9d46aa249d206579265e8ba274c76f857927073d89d3fd6e51887d5d3b2f5ab3d02ecf60e5b85d6fe3424c5d1ee7a4ec93524bd6a9464f49d5be0c8ea5a3b93a2bd0337c5eadca3276d59edbc649c26697a4e96a485be2acff5b946274b5524932f5ab65)))) (k 4 7 0x2dca3354829221be93144f2711ab911ab13)))))
(br 83
(br 97 (k 6 9 0xd91574e99252adc549b26494b392ac28b3d3362e194c98989d294bd878bd82b5496895b2b355063e58597ada531b) (br 109 (k 6 13 0x81d845d1c5925999a63b7c2a592669565a8d91c58f0728c20f1f4252166adc83a0a49cc9334b32de3e2753d324cd2acb389a52d5) (br 99 (br 81 (k 0 0 0x0) (k 6 15 0x4e46b13d59414cd05b364bd8989eaca0a66b5466905484cd83a72710d68299a7b2148f19b1b13e4f5211adfedf)) (k 7 14 0x2a4892bc335212484494491d88a91a91f4f73a475094ad2146d1f9c9032bcba38b24558412a47164af52916e5996a5eb542bad537ca3277335a99a1b242cbd3b1aa8da7d6645d270812149d244cd8192696cf4a9abf335b86fb255ed3))))
(br 71 (k 6 11 0x2726ac7cd90df8f8d54ea526c82f490df8fa5236db20bcdc6c9c45197a54956699b657c4c31cc34e8c331cdf8fa522bc9f36cc331db2b3) (br 68 (k 6 9 0xaf36cdf1be6193431c6f21c9f6aa37131461871f1aad91ab29a48df27ad541c9a35431dbf1f17a96b65299b86393ed528e26b3) (br 108 (k 4 7 0x1aabd2d463accaf14657b0c2d44bacdaadb) (br 73 (k 4 7 0x59adc2ccaf6fb34bd1298d946c3266d3) (br 148 (k 3 6 0x9d3c96ac7354bd) (k 7 15 0x10316e6dabc40d0689cf46d8ff4ecab639865a9aaa895248acc355666351d51667472a2b28a99e864a924887938adcb52a4af1864899a6aacd3a09d3558eb32bc6aa5edb37cae30cbd354c216edf30d13358db30ceb1f))))))))
(br 50
(br 68
(br 107
(k 7 15 0x4b56294b0c9134cc72fc4dcc758b349d3645551d4148d5e8a32ed9a364a35fcbc2ec8b25c9389e43a9cab5e98e5f9224e8bf548a32a4bf29c5897e9366b7c4cd7a29d9a6197e266bd55d2d5da52d509dccd47366ff07)
(br 95
(br 137 (k 5 7 0x1b2324cd9798e8f13d648bb669525aa8c5e96ad5) (br 83 (k 6 13 0xbd17aa39b2aad257f388bb34c932e8933dc1c499b6709562ad7adf19a31d7a5ab546a90246926a3) (br 191 (k 4 7 0x40caaa6a28eba96b64b11036fa5e519ab29) (br 56 (k 6 15 0x15d4754d8fb24d52f49d17ab1163474a4d90b12a51e6f9466ad6c27cb12a539479be518bcc7cd9839abc70a937ca3356b7b5) (k 5 10 0x37cd5186a316a6697a108c27085d588d5122a31273863e6cc1c77491b258a5237ca3356b65f)))))
(br 89 (k 7 13 0x15343a9c9f14e44ca36a9c2ff0d57f94e4bcff83b4c234cd6ab6c4b5624e849ac4db2759a5d96a5582586ecd3fc9b2d5aa126cd1a57adf14e58922559b26a8876696a4eb1c8793e7f98e17a96c7d4b3355936636c3) (br 83 (k 7 14 0x26c73136d5093c7d92549765eb7ce110e8b9c255b642774349ce126d2624d521bd76cd1765352d2756ad32265196228ce64899ac70aeb556a709a654962668d963b6c40d924e9526c8a94b44d1b46cb2482af4ab6a893a6abac7cd94a636c3) (br 137 (k 3 3 0x1fed518f1b) (br 155 (k 3 6 0x28d072acdb31cdf) (br 164 (k 4 9 0x11b3545d9625a94628cb5639b655c1c5a956df) (k 6 15 0x1b70737c63a1e4a6366a85150ebb1fca327cc736cab838c7335be30cab36cc718e66b7c5213e6d98e55c1c8523c6399adf3549a1466d9866fc7cb118f330f26d946d94a5077f))))))))
(br 107
(br 108 (k 4 6 0xbd15270c1cc313a9697e48952a3) (br 148 (k 3 6 0x5352f37d3b2f4d5) (br 153 (k 4 5 0x87adc87a42df19a58c1cd5) (br 93 (k 5 8 0x2c4d5274a91be83af5034b440d626197a6a90351) (br 88 (br 173 (k 4 5 0x21eb731c90a1edf2c263a6ea3) (k 6 15 0x13b53c9f1ccbd17aff0fe9d093d5ec3476643fa435331ca3cdc49a768197b8329a6fa0f7917e40cbdb68d330cc72f54e9ba276f)) (k 1 1 0xbd))))))
(br 95 (k 7 15 0x24c7514e3a8c294976a90a91e4ba968dad93841d55249976cd036aed9270a5228ca746db28d1b223d523caf430c5f5e9b630d5230db29d0754a4bb54a04649c2439298d897424a92749b6f91f4f52d10f0336463af60e192c33848726d6eb103ba9d2227d925e902d5) (br 89 (k 6 12 0x8394ec9384d923683b4c588fe9497a4eadc8399a2a56edb0855893a48849ac482a74852459a5e976df1622c56ec70cd31d6270992489529c85ec7cd98db0c4b449b35523251ad5) (br 71 (k 5 10 0xbd20e5b9b66fac4912a430cb7589aa1b2b120592488cd2c4732ed524e8df2dcc331d7aa7) (br 65 (k 5 8 0x9727cc736cc337cb70bb31cde2c4bb30e7e21c911cd4630d7aa7) (k 7 14 0x3651f334a3162429aa669524eaec13766b7c9f25d62db1aa4fb0cc71764f9aa5198663af40932e91a5eb353a36cc958adc2366db34d9236c312e3991a4fb1d626a88724cc71767f90e8d2059234cdb31cc318663b55293652234c3351d64b6c4252d43daa9ca36c323a26893669feb7146b6a3a96aed520770e4851448d5bb34c331cd94e8e1334c913adf2dcc730d7aa7)))))))
(br 44
(br 68
(br 158 (k 7 15 0x1b70737cd56d4d70c7839be6ab6ab32c2a689241cba9c86d8ff073d90a695053252d6f89d518bccb505325aa364cd10a51a74814a464a0a96a72d5c88854b53927657a0696b7c82b576aa721e5f8ff48d1d4150997a72415096f8c948d056ad6c52992588fe66955414853265e334b19c85e8ba52d5505325ab13) (br 170 (k 7 13 0x5d2154d4e4d511bb09aa9ccdc6f98ed4a6f5b145839be6aa0c2f5fe4b95e63c4c23446922428350966899b36ba234e1a6a5a3857aa70d38d9172966dbfdaa34c53a92bb36e0e335be9b29a6aa724a4b12f8df53455b5539ad86697ad517adf28d4e19ac4a72a6cbc9ac6c46b5a488ba6497a66b5626bf) (br 194 (k 7 13 0x34c335ae3fd4e5fd0c5ea0aa38699af515da523863e42cbc47d8e4b8c334d4e23e8f5fc6c6998e3350631ccd4dc66a0d362c4cd6b97e25b2726c7f34c3f9a6353848faa2699c20553b7c2f69aae9c20620ea748fa8ecd13a30af466d144d468cdd288d01a1aa744d5a8bd8293336592d5) (k 7 14 0x45d0f2bcdf2ba3863a5ea5aa71be6aa0a96b5c5152d6f9356a8a36c5894e51b35626bf0bb31c9392d1c8fe699c2a76f90a2ec5d23edf2160e3352d6a98d5e5611ab5b31ab08df46d2fade8c6a8d5ade44a2a526ad244b5be6aed497a72429aa37cd5b0870b7d391b72f1b6d525e9c9be6ad84699c307e6a9d1e2146499adf08553945a48d99bc1c70b553637c853546cc1dae4d))))
(br 107 (k 6 11 0x1e45ec15414b414a588bc5d9dc9ca6d6e2ecbd6f9aa4cd513660e4d17eb08bd27e93a5a9cac68e48848d1a96ac4235629d2f491a89512ed5b5388d4b4912f5b36d) (br 95 (k 7 14 0x15d2f4cd4b44e97a41cb737d1b588cd2f49118eb11fc3551a1e8a2a0a763e1bea514ad5324b12757611a9d0f5a51e52d25a912369c88d83a5ab10d546b25b36d057a34551756246ca34b4556c9026a8d95444dac57a488b1594bd17b29528bb1fd9b551293549498e7f96e6aa9c752ed4a2457a17a6198e669b2790f5a5122a69ab414153a408df13ab71b25e8bd53c1d633d) (br 83 (br 131 (k 6 12 0x1472ed513645d8812449da89b36d0d33556e6f95e639766497a351624897b551926a9024293a5e9233d) (k 7 13 0xc93546a93484a43552a26cdb49c8e1334c92f56e2f4c96f8bd6acf4aa93917ab717a64b7c5eb567ba91aa37c4eb56da2f49d214911a87fa5eb1246aa19a5e992b728a4eb7c64b567b7313a5e8c935481214bd2748d3bd845b97a5d95e6f9b62dd394bcdf1a71b354ef2b16e2dcdfa291b34cdf818fe9b)) (br 71 (k 7 14 0x19c933549b9ab555b46f9ab3d12f355d925e6aed487a5f5b44e7ba917649893aa93937cd51be6ad6e7b730ce6aaaa2967b6125e6aaaa3567b4f1aa6f8bb37cee366da2c4d9aa8df3567b2b1b22ecd9b68d9aa8b1294915b67b071b25d8d9a2a0618703588fe9b) (br 65 (k 5 12 0x6aaaa366da9e9dc6aa7b4f1be6acac366da31cd56467b070a2aee0e9c98e6d9868d9aa5b9be9b) (k 7 13 0x37cd51b3071aa838bb36693731aa3653783d3d612526ccac4b9263f9226cd549c9aa37cd526ac237cd51ab7f95ed429493589223f8792453a37d766cdb431e0e978b124d6e2949124dbe162df58539da8b74bc49b7c7f99263c1f466a8d5ada273d0d330d76709aa6697a4890511a794e8579b68d2449d6c86f8df44e7a532366fc0d6217661ac4c9214d5244fe9b)))))))
(br 38
(br 107
(k 7 12 0x13a4694ab723a90a26bd31c55e5e90a2666aec7fa6e1dc9b6fa5e3fd534cd4783ac4978bd2c52b26cc76f9ab2925e9c9be6a8d54da9c41d7a61b641e5554148d5e8bd6999a424534f2aa87182af4c720acd6f85e90f4259aa6d5444d7a8d0bb4a53d5e99b054b5aa1762ecd9389aa354bf9112799a8e6cdfc6cd260e89)
(br 89
(br 56 (br 111 (k 5 11 0x53962a5274a90932dcb182abe9db345b8b169af45297ad52ecc7) (k 7 15 0x15e7fb4cdb04e91adb34cc787a46849553248d89a0ad50d95d9a73910f3fd866998f1b1059e8c7588bd948c736e3e20a9d4a4fe0eed336d4e3fd26b725e3c962909b2669473fda646cb15b8d925cb734db62c4ff2dd8f07)) (k 7 14 0xd3334c936c7f97619d8f1b0d336d1e63ce46999a97a1444d4b4bcdb226129b69da68bb43cc35e9553259a21e513267a43e5a82b546c99a51da634db648cff2ad8f0708dac493669a65d8d30f2e15e98edf))
(br 71 (k 7 13 0x31cdf45cd51b66fa5237c9741cc78d8e16ad24839628d9bf3718e6a95f1318e2ecaf31cdb838a96a8b15b9be711525e90a8195e6c8d336c7fb7d2f1524e97ad59e8af3646f8ff5b9ab3dcb8a91b661a72638bd6a9bf3db98c32bcd336cdf95857b4cdb31e0e12645b3440d0e708e666aecaf1764fb4cdb31c8fa524152d6ab0d12a7) (br 68 (br 83 (br 111 (k 5 13 0xb524e90b1abb93658a368fb24d31aadb0d55151b499b6cd162669b6c7) (k 6 15 0x4e94a177554b505669052357a1b2bb6496a558b569864a5acd63913425056db546c99a274a96aa5e851056a8736c99a2c4cd639260c7171aa8724da62a4ab2d5b707)) (k 6 12 0xff25d0945d0506aa1d764b93e578b533479639562a4b12adb7071564a4b1618d5214975dc6c47d92549aa27ad55d8bb6399adf)) (br 65 (k 6 12 0x204ff5ba5e6a9be770df5da666c8bc6d9bf2b16e294bd6acf45b97a5dc1c2ecc736e0e428bd30cdb31daa5b9be9b) (br 77 (k 5 10 0x36cc70bd6996e3658e2ddb70716f1b0e1325994254a4e8c95497ad50af6693d649aa5d98edf) (k 7 14 0x6697ab71525eb7cd50db3fd6e979aa324c72f4bb6f9dc2f56e6a8bb36cc74bcd5176df3b8bc5b9aa3fcd54bd3946c31e3e69a665db7cee3552f4e51b266a3976df17dcc324ff5b9b23d9866d8c96f8db6acac5e9927f8c931dbe13a82b0c872dce1334c7294c92f5ab3d0c9699aa5e92f5b8af484cd5d98e31db707)))))))
(br 32
(br 68
(br 158
(k 7 15 0xff31d29354839be6aa0c2ee0e1fe639c529357223b1466ad6c6ac4c699b6324cd6f885519554b5050bdb0b24669925e903918385d9056197a249746197a8524475294c9192cd6aa9c19aa337eb66a86399adf28cd553955414d589b5c18e55c1cdf357223346d2f4be1925d1b4bd5386699282b56269b)
(br 170
(br 107 (k 5 9 0x133364a3a526ccbc2fe1e82a428499adf22687a662f54d94b54999b241a9307) (br 95 (br 137 (k 4 7 0xbd334a35348faca5da526cb5539) (br 83 (k 4 6 0x2e8f70711a6c97ad517a66b7c5496aa3) (k 6 15 0x1754d3553905ed7ca94d4e18faa2a38bd588d56454d949b2710d5536526cdfc588926c91b365aaa28d594d24589b25f))) (k 7 14 0x649aa8d0f54d4b46a9be61af431e3e99976cd23626ac92d4850f464974e1a6846a94852d43dae8a32c521969171ec40e3e89b6c43daa8db0d9a234c930cc75ea9c5da666c94d3352d4ad2948d094148fa53176a91f2c5334a4bb34d178d9514d4d90d52a4e2a890653a92bb34cdb8386db35be9b)))
(br 26 (k 7 14 0xbd1925a97a6aa9c3c8c9174bd3350625283d18b14a6921bf1f365299b92d31cb1534c9474b51922c56a969b45295258992cd16a64af54f9d04528a5a3cb5c6f94628e266a9293542adbe1747b8395d334bd6a946a71b258a537f1466f9aa17ad537ca353d6f3abf) (br 194 (k 6 12 0x16119a96a3b395342f55158903545762f652334db8fcbc851534be3e6ca531b09b2fcbe23ec8afc7607b6698eb335e6e4194edf17a0a949e3ea8a525ed750546a9a28a8d695053259ad5) (br 95 (k 6 14 0x15b049a4c7cd92c529135384a98faa247e8e6c96294f1c249aa053d1a49626ca53911b258a537f1528fa52589b2711b258a525f) (k 7 13 0x11f2c4d94a44163e589b294d245d9b294e8c24b326a9b294e4437e3e6ca53370c336cdf8fa66589b294a0c31e366f9aa710d57fa1e579be638af37cc71bea7e478e46cdf31c9b587464bc85354a319adf15e638a6b618f1f4ccbb365291be63d6c5dac3a341863c7cd94a66eb315b5d8bda8a66949b2d7))))))
(br 158 (k 7 13 0x912f47518eb1364334d5529b21aa912059231ccd588244972e8971eb54cd548c71ec8b5ea9c6c8b1244a953a0c5e9766c870a9479364c90bab12f45e99aa953a3c31ce1354cd324bd5d8c9589b253539214df2dcd5538bd10352952bb2c4d9b6a269b) (br 182 (k 7 15 0xbd079244a95398419a251852d4754a5ed944697a7514e5497b5118e36cc730e3e5e8c7334bdb286fc7d97ad8c32f6a2418c32f51e0b657aa26d1d48d2f57e192a363536b1096d94611d54a294811d5aa6497aa889b58952bb0b126c8f369aa3c952d9) (br 26 (k 6 12 0x324a52a4458f643992bd20aa08d9648f29b2c295a0e364b14da0c648f22f5610bd58a526cea495e5c9697aaa8a5b0dcd0753a3c47c75529925e952949766c962bf17a48905589b2d7) (k 7 12 0x6197a6491e639054b5ae2dd7eb108d589aa5e94a548f21d59296aecd90912a68e244a9998912a63e3254d2f6ca246a22354d204d524426cbf5eaa6522baa5324a9545293f91b11e8d90b4d11b4687a42d745790a1d8a28b82d0f45554b3483a9a8dcb44d87354aa2bd588584a983a366aaf4589b5b355)))))
(br 26
(br 107
(br 56 (br 182 (k 5 7 0x19a5eac4708a2a0a7441541b0d6ca3976ada9c96946d9) (br 170 (k 5 9 0x54aeca7057a3cc766aba5eac46a8daa6ca496946d9) (br 160 (k 1 1 0x129) (br 130 (k 3 4 0x29a5eac529) (br 150 (k 2 3 0xa529cd9) (br 210 (k 3 7 0x9d6b58d1b4cd4754d) (k 6 15 0x1654ea72a48bab8e758d5d4cd5351d08be753a428da669526c9e46aa0e8e99abaa6aa694d2146d334a9364f3cd19a5e9aa3d))))))) (k 6 11 0x13a794152d5543360e94a5e335be6aa0c8eae6355075b1b2979ab370bb31dbe2a49d51909415aaa718955f22d2a9a828cd53545aa8a39c955415ab13))
(br 95
(br 56 (br 78 (k 6 10 0x1034ed1f18c18d4a548c49336431e441028ea12731aac333461abf22511be5e99a6aa6aa69613354d12253af55b3567a2f68e3565341) (k 7 15 0xcd2a4bd4f4d51ab130ea6a9021225b1dd032bd4a5491b2a4a55ea9c474cd529527f1aa40828e3e5d0348f95ecd5297a930f282a3a5e90254ca48e8f2528a53847966952bb0bd5794632457cb5223c896af552d910723663b7cb73694a4157ab1)) (br 137 (k 5 11 0xcd16a648ce336aa337132f25eaad34669ec698cd51ce46cc6caab4a14a0a6496ad5) (br 191 (k 5 9 0x46cdf4a4b15542edaa2edbe2bd46a72525886f9469b30ca52bd4e3570a29) (k 7 12 0xf62e9a7071a620b3d4a4bb51d2ddab7c5296a3857a4eb54649c2a30c9978c95545d99ca38d91f43d1b40dbe6a86496a4e97a70b5449a06df28d4e46d3929ca319adf33a5eaba96b546f9ab3d14d6c276369c94643d1b40dbe275aa0f62ec1c3653a5e9c2d5126699c254b7c70a8d4e46d3928cdf1b6d50bd979be6acf427c7b838ab6f946144e16aa9c5391))))
(br 71
(k 7 14 0x1b70749cc71a65ecdc34e6ea398e8bdfc6aa37130bb2dcc72d8b1378f22f51d1a545649c46da729798e6f8bd6a8b72bcd337cdb958c34e4a331cdf3545b9a66d9bf2bd492f3542f503619766f9b72bcb8d537c5d9be6dcaee637cd513a5ecaec231cbb838bb2acc9364af126318de4fb4cdb13ec71298d8bd6ab0d12a7)
(br 68
(br 83 (br 111 (k 4 7 0xd33541ea3a4eb2464962bd31c5e95e5898ecd) (br 131 (k 4 8 0x82b54d9334ab19a51b1c43926d316adb) (br 141 (k 4 7 0xcd28c851b294b0cab19ac7266d3) (br 66 (k 0 0 0x0) (br 151 (k 3 7 0xb52f4b12acaf36c7b) (k 6 15 0x17491364cd2a49d2d425a6696d52528da30ccd4e97a6496a5585ac3d176993d28d8e2d509415b6d5)))))) (k 6 13 0xe12c55520e9398e23f07aa90721463a8cdf35722831c258851b1c9f2bc94b7d07b50df355062c4589b28383e8c58aaa27caf18e66b7d077f20e8d8b16fcdc41d3e6395e6f9c46a90a5195f13))
(br 65 (k 6 10 0x1333642f4cd5b8bd6acf4999b23567ba91aa294a9274ef611866f9b72b17a63977070812a5766c8b75893a9b) (br 77 (k 5 11 0x186a9364912dcb505504409626f04eb356e275866c885244d9639e42c59a8e97ac9) (br 131 (k 4 8 0x1a66a992b72bcc72ecbd) (br 59 (k 4 8 0x37cc72ec3d0b640944639e44eb4c5297ac9) (k 7 15 0x1feb717664a765e9b32f4e464b7cd511b619926a8d53256e5e95e5d8d56f9b72b0c96f8ff5b9aa34c6497ab736c6497adf35657a925e9c9be6a91b2dcdf354bd95e5c97a7231dbe6a86a8f46dcbc4ed1461c0e57731be6a8a52a4bd2765761)))))))))
(br 56
(br 158
(br 95
(br 137 (k 5 11 0xc9414648cd6955532505478d9334f72f13a58d34a29b251ce452992d5) (br 173 (k 5 11 0x10f21e93a0a8ba468ecbd3912658adc4a61e81a0a91a42df13a91a0ad5) (br 83 (k 6 14 0x3349d24cbd384a298e5e93a7fc1c24c7536ce1244bd2a652a298e4eb7c4e9027fadc6687a4e97ad5) (br 218 (k 6 10 0x12917b2f2a6409054e8bd639ff072dc2f53a2a4bd9498edf1b25ea5ad51926a97a409522f5625d9b23626aa13416953b6d) (k 7 14 0x294c73fcd5204bd2a42f60e6f96eb11414bcd537d4a54aecd91465b9be63509a087a2a54d1e43dd2a749486da0a69a74aaca5539786ca8e722ed532049d17aff19a5eb1e0e54cbb17a9d2065eca4c76f828a0a9d3fd295b89d2f4c90ba4ea95ab911025e95258864a94a95d9b24e484d043d6953a13a94aa72f1764e9fe63c1c7fa52b71234e9239498edf13a52b5723c7)))))
(br 77 (k 7 12 0x10737cb73548796e34cc7366722ec5e9b24eb1e0e324c76f923415176ae444e97aa68d336e0e428c7275be5b896c7daa2dcd51be6a9fd03c8a9c589221e41d0945566a3a31ccd244d9368d55e8639b2793553b6d20aa19ab13) (br 71 (k 7 14 0x18f0737cb73552f1a65d9be618c37f98e9490f48d056ae445d9b2144750f5a55053b6d0c76fa9a9c946979aa4bcd544d6c6ac4c36d6e979aa6f887b553928d2f37c5e286c9214d9334912a49d1925d98edf0c95d966589b72f19ad5448b334cdb31e0ea7) (br 68 (k 6 12 0x2e90a489b25499a4ea9c5d98e64b7c6dcbc5d88290ea75e9225299229455669134153ad5192357222776a6384093abb34cdb0fea2b1d4f07) (br 65 (k 5 8 0x63b7c82b54b71ab2b1aac898f070bd3356e43d2941464a0b1347daa13abb31e0ea7) (br 83 (k 6 12 0xb74bcdf22ed50ff5b8d3364db978c931dbe214a5274bd3fcdb19313415aa2f2726fa5e204c93fd6e29491274bd36daa771b25b89d698b13fdb61fc3d2f5875158f07) (br 137 (k 0 0 0x0) (k 7 15 0xd52128e90f48d03426821e879d2a7430cd30f54154d054e8d336cc37f92d6392f9490f415ab910cd2ecc76f882a74ff514c78389d415abb50d32ecc76fa9a97828a0a9d585535152931d6e6a81eac2d2a8282a75453fc52b54c783e8c274935b9ab5b))))))))
(br 182
(br 108 (k 7 14 0x23ca7978c718ebd838d331e368d15431d4e2ecc735e0e479b4146bd46d1a7505fa8c53aab0712783a6d1a23cdac9045afc8323cc72ed7a5392ed51462ce362f4a76aa445e8eaa9024c977f95ebf29cd7a6907ae88f41ca33c89cc1ca346c7a30ce1d2851afd1b0731a57e41936d50732449b5f95e6394e6baf51a9d) (br 143 (br 95 (k 6 13 0x234ff1651d54a8108152b5405b2d474cd1854a79075528a56aa44468f248902c92a448952bd11b36abaa68ea8e91a5e98eb122e5e8d5468bd1d7221e8c7354a220e97aea6ad74839ab65536829d) (k 7 12 0xdf3547fa366adcc469aaa0a0a64d84649ab2b18f0727283a36275aa3346d4749d6fa6c639aa35656356c2838c331cdf4da0c81a3637e5630cff31d1b356e620ab1324a9b08c78386117ab10f29d4da3c46d866d98e4edbe36cd59586adc5031fd2b4d8db31e0ea7)) (br 93 (br 173 (k 4 7 0xdf5cc6aac28f2cc324a9519aa6fafc53) (k 6 15 0x11e5397f17206a5a5b1d49d091ab131361fed72ccbf324c7468aa3a9072dd9a6a97a5488bac4bd37cd52a53b51)) (br 173 (k 4 7 0x6ad1c8323cd71be2dcc737d628dafc53) (k 7 15 0xd5204818eaa52a452af431d1a2363a1448d4b50316c3d66859b351d2a841936a33697a1ff572065ea8cc7a3ac413653b342d4745f9b4a558952489fc28d1a7f8ff28cda5e891204a91fe51ac68e9308497a3094e790f68e2c51dd285ba8eb146a829d)))))
(br 170
(br 107 (k 6 12 0x25a5e91399951b78bd536ca2feb6a3ac48ba068490990a26bb2a299a8e4da9c5e9aa43d05425bea6ca451952d9) (br 95 (k 7 14 0x2c48faa2a3a9a2dd628d3845888a1e8b1aea5a2a912d9244d504496f1f634b111b29ae8da96a944495f384b794acaa8a8e5390746c48966d56c8df58af4a918e5448d98e6a985095063e3256554576cd) (br 89 (k 6 14 0x30cc7448c31f11f4b54a7f089a36399755264842b342d4b54a4697aa702ea24856a97a648bdb2aa254aec2948d216de498ceb34855490f46e5a5eac43557a2f69a46ca4d9) (br 71 (k 6 10 0xdb37c34e3636daa979be891aa979be42517958df45c6fa26e64bcdf29b2bb08bc639a699aa2b28c2589b3071123f8a95d8c2948a96c88d2f5629b) (k 7 13 0x12145c6499a5ecaca2a06a48d54a51b3fcc73bdcca68c9294bd2a4ef611766d98e6f8d9d490945e56294a929b2bb08bca8aca4b5626c9525ec1c6c8bb2f4db31e0e31e3636d6e54529365aa3346d4b5be9b2666c92d3365615277b09513660e17b511852916eb136536831b231cdb838c78d8cd2950536ca96a9be3348525aa518e8d9aa8d18e61af54e89)))))
(br 107 (k 6 11 0x11d17abb19a5e9bf334a4d90a5334bd978cd296724a56e6aa343351a979293349d244a95b9be6ae946ccb49b98e949ab05) (br 95 (k 7 14 0x8d89d4b5aa6faec58d445e8ea20aa524b320a3916948d4153a1c28d0f4c94152d6a8df2babaa5b1b1354699282a5ad5e3897d758d5d535475054b76a294cd2f4529249d356921931b356271f09d1751d2f4a93c87ad29aa354b746a0b2915d5d535514c997a72969654d436a934d4b636234c94b5aad9) (br 71 (k 7 14 0x1534e48f962a29b294cdc4699296a0a5476a32505ad8514b4c9415b53be5caea72a9aa26948d325054b51dad8b74bd1bd189731cc3bfdcc31d1ad299282d84468d92a4f264a5a82d3c5b9be4d5055152ddacac4e8c736cb73551a365923560a1d46d214d5244d92a65a9b) (br 68 (k 5 8 0xaf46cdf35433636979056a8bd6951d515054b5beb3) (k 7 14 0x4b451234c92526a93a6ccdc6aa37b544c5b98e37cb7cb8d546cc7bf8bb364a9a72a8c7f2227475184932ecd91265de8cef7307914772152669e74a6492982a276109d24d6e415aa17a949e5054b5bf4f16e5792d245bf2b1fe3993a63a1e578c74b4c98d8cd36cc72f4c95b92d415aa2ecc7354c94b5be9b19282b6a898c9416c2dd8b14a4bb3645df1d13d48b7a78af37e5618f1b354df2dd3683))))))))
(br 158
(br 137 (k 5 10 0x105324cd0fe66ce54d2cc5eb221eb4a2f6aa8299242cbc6697a2f4a5336aa2f60a33592d5) (br 173 (k 5 9 0xc743cbf21e9f9914161242cbd3921e4ee5281a0a96a4240cc7484ff91b7c94a4e64a5a91a0ad5) (br 83 (br 106 (k 5 10 0x11741d0f2cc47e5aaaa0abd2443865aa51b23bb2447e0a3651f1dc8164a7422ea5144bd274c2cd) (k 7 12 0x139649c29d1b4cd2154d17e6697a3d90b2f2aa64a5a82a3e4a5453fcc719a63a3f8e324cd2f4a938487a5a90d0f22df19a5eaaa554a21753964a0a968d3385351a6c918e10e7f4bcab64e95051a72dd188f2748117aff2ac69b1f223349d1b45d97aba974a8a4e69953391b26697a70d34669525ea178f07)) (k 5 9 0x1b70718edf35431e0e978bb31dbe415aab30db83a5e2f4c96f9abb571c6f98e97946949aad7))))
(br 170
(br 107 (k 5 11 0x545333644690a36a9a2a57a23d7e66cbc84aa287a6694b5487a4681a12df1b220e9307) (br 95 (k 7 12 0x4697aa89c29ac7d292522f5b25897c47d29365aa2a4e16f989534df3553947d6c2945d334bd6a8a53354d2d46d2f5be2d54637ca3dfec220651c7c2f83a9c468da6697ac4a9a9c92936636534bd335ab13) (k 7 13 0x51cc76a44697a69a6a70d2491a3631e3e949b33719a4697a830c746b1a6697b130d52c4c92ea9a0e4479aa8d9743d1c2856696a2d5353352d3686ca5ad528c519aad31aadb0d55295ec7468e130cc72357aa718e6c91f4a6360a75d9666dc7d1717a66902c76a8a4a2ebb19ac736c639b6834dc63956699b6a78382a90acd1b5be9b)))
(br 194 (br 14 (k 6 10 0x31c5dc6c5aa0ad523a9699a9b906df0c76fa5e415aa8d8df3550631c8528c5e99ad589acc669864a65e6f9aad71394785d6f946425056a86aca45db64be11f3265e8f28c94a9a2e97a66b5626bf) (k 7 13 0x11b154d50e46aa348da1282b4c6cb8431dbe97a36425056acdc978c76f9aa8318e4294631dab1312f4788d2d5462f4152d49d0f5be0e4c92d46496a51125aa4b50aa723e4a636519be415aa28cdf354be4a51f28c8f9b31b0d9469c22ab56261c2df28cd553afc5293a2959a4a5472165e334834dc82a9dbe22e8d415aad7)) (br 95 (br 47 (k 4 7 0xb551d5b0929c8ba17546d94a4b1) (k 7 13 0x33d35751753928c94b7c2899247d2982a5ad516a3563e0765ea0b1f4e85d354a36c8495890594d2446e9aba8ba9c9be51870a34c94152d6a8d33848faeb512a747146d92c482ca693c70dfad8bd4b5b2a385d588df35653b529aba8ce2ea72175be5185124535385aa0da3ab545293b390756497a51244e129a48a5a70b643dac529a4e442beb6a38d54e48da1f496c95b5891b356537f)) (br 89 (k 5 8 0x10f3fcc72bc578ae3398edf0db99a8e4b5b231e3e94cdc429466f9aa83) (br 29 (k 0 0 0x0) (br 65 (k 4 5 0x63a8cdf354a8962949b2d7) (k 7 15 0x1ec5d2152923c8bd0c94c6cd52525db7c7099a6f962355b62d6eaaca0b491b258a522ecb136529a4ed48d9be2c60e46c87cac6cc1e93a31620da3117ae12446f8fe55ac4bf9111b37e3e2f56236db294cdc5348d25f49dc88dd2a5a82846a5a5fad92f355293666ed7)))))))))))))))
(br 68
(br 170
(br 164
(br 112 (k 5 11 0xcd91a1e898d541c7d8f91fa6c24a6cd485a0687cb4529ab2906fca61e89a0ebd) (br 88 (k 6 14 0x604a517f0956489a3644d1b2bf1f84a0a5666a6253946dcd092998ab3484a2b8d13942515c0ae34d1134bd1b9c88de262b5d2f4ca9223359529452d8d5124885536b2564cd32cb448aa329) (br 168 (k 5 14 0x12d354424c344ca21e89a36aba96ad49132440d055d905184c92663e89a2a48b343fccd6f9aabd) (br 192 (k 3 3 0x11f3641fe3715) (br 208 (k 3 5 0x1354157118539) (k 6 15 0x1154a4d919a52c242366ab1abd5355d9485d1aa6baf4b523ecd96a1246e2a4266a19ab1a8b2d4d5094578291122511455665a828998a8a52461261))))))
(br 95 (k 6 12 0x2f46d154a5334e14246254d6fa7297a0e6ad6c22a90d6dbe4255b839aa4d091d6dbe97a0e6a97c40e3e9691f4b5216fa729790f6a946a712997a725c4e14e5ab13) (br 107 (k 7 15 0x14a5d21575535394bcd514a3289a2e8da37c7b214995e9aa2c4af4559a37cd563986830d54beeecfac6aca1229a97932bd35457b348aaecc3ad97c5197a4b5292e64bc85be979aaa7152669be48ccd31daa97cdc81a72aba9a5e851aecbd979ab13) (br 77 (k 6 15 0x37c354af2e90a3697a2f46d4186d17a369c4520e3615d543535393549a3346d2f4bf91084a768b8fea2956c734cdb838bb6f91f6aa9c31daa838cd6fcdc819512c672385ab13) (k 7 15 0x10f699772f11fb08a2c8aa270b545499a5e9aa5d98edf0a5245feac99a70a1242e6f07109455216695664845daa51b85090da6a97a3554acd37c90a869aaa2c95d84c9aa6f93eb3085264e694902b1081529aa66952bb20ec96987fa8a32b34d9354ab226c96d84ce16df28d0735483a738922648ae37b2528ba434319a84d453534d8e3fd0f61d051458b9fe8f952a8ce4949398fb5586a7)))))
(br 176
(br 158
(br 107
(k 7 14 0x26e41b7cd541cb138420a422c46aaf4a39111e6a962209c2484669625e94722291c2209b2908cd288f4455216f94683e942bd0689a6e3b8e12c69230ce1274bf2a5b22c50a275493548aa42bd28df4709212c4e11c2834dd13d2893252bd1c2d9be9942ed4a6a97e2956220e2961669936612c57b05)
(br 95
(br 137 (k 5 9 0x1b2709b66696264cbc519633919a4e68aac8aa529c2d5) (br 83 (k 5 13 0x23aa2a127099a710fc49174a19267b252a293a638bd40d56df28a7094ad519270952a3) (k 7 15 0x81c1d3919c52a4270a8c90a1e8aa06df354be8e1d2a0a6491d424e1334a313adf19a70b57221b29da07074e4a313adf3549bda9171b30728c6693adf28ad5d19c43fa06978c96f9aa4146c8ca64a0b07192df356b64d09d388f66f9466a97c8f8a5274cd325be456722f4c9415354755114a6c8c4512c4e183946385ab49)))
(br 77 (k 6 11 0x992f54d1b26d98f0737cd5052b1e0e6f8e16a9e48ba86a688ee1db32768b9fd712ae0e104712c5be6ab24839bf05) (br 83 (k 7 13 0xe137cdb2c44e9466f8e258b1ccd0e151a9ac31862759a1865db3532334c3588cd30d7a51292498e16c97a17acd3874a334e147545dc994294bd334b163871274b11525998ecd2ecd36f986519e42cda66f9b6619aa5897b050b10f6419748f1c4bb36cd38383fc7483a168fc14c4c85be08abcc7490b35465d5513640eaa33926a41204309b271415aac9) (br 137 (k 4 7 0x1a66dcbca30f2be939648a2829c2d5) (br 38 (k 5 8 0x37c63c1cd50f21513a528f46541447672909aac9) (br 65 (k 4 8 0x99364d537cdb324c71aac3) (k 7 15 0x64984b13842f4f21e8a2356fa8288ec1c9335592334e14251d5f4150f50532722425054752945521d1870a128ee45a36946adf45e995053276a7121e2ee5e45521415bf5b0511e465325a614acd354bd415be2ad8e22a70b558737))))))))
(br 107
(k 6 10 0x1055f4e11442f52785a1e948a527287ac5298e861144d58ae7423aa32149911d2fb7d6217a52b7d39309c385066b7d07309c27d)
(br 95 (k 7 15 0x6f984e12c40854d309c2589b914505324e23367227479334c92d4512c4e16f9472125aa0b1f3660e1c4e16a9342a88e8aaa29b2c9274bd388625a8cd3088eb7d59589c26517a2528f4e46cc1c8aa8adf309c27d) (br 89 (br 62 (k 4 7 0xc92f48d92f9c8c7334bd839be6123ae1) (br 50 (k 5 11 0x55334669b25e8bd8e8aa7123aac8846696a3114430e3aac97a2a31d5d54d4151566ac4829b2e1) (br 194 (k 4 8 0x2128aa726f932612c4e1) (br 206 (k 6 15 0x19a79264bd23a9ab25052d46496a389344750b4d59282884269324e91a5a8c40ce429be71269aaac9046496b5117a5123ad892628ab2b120ae1) (k 6 13 0x23a1453a7923a5eb25052d44d5a631c41144b1386363869a4150a3367236c9aa0ad331e0e34cc7334b56f9aa4d))))) (br 83 (k 7 13 0x13a5ab5449e3aa2b24bd0875d89cb7d92425394d5b23358e324b56d8c92d5a619282c6d86611925e9053354518e61c24619b71dce8a523a6a94ac9268bd264d536509329c49a8db2f457b1cc38e91d33482ac882b343d1748d529054a5592940ec770a1056691ac0ce5291871d2685a97a6198e6dc755932ac45d9b2559625e986e1) (k 6 10 0x1765a9571b18e669a6559b7071056499adf09d5d8bb5297a579c4669566d8a5335a65e986b1186e1))))))
(br 188
(br 158 (br 106 (k 5 11 0x4b4c911564a5a20b35590bd9699291205a10a1cb4c9414e248dc4e1) (k 7 15 0xa3b1c9f3fd0f0b13849d2a4cd2ed4e41626d72427094ebf0cd38447ccb7d2fbb9538a6df6925ad4d9b921c88d3162bd828acac521968a75253764505685712c4bf64b7c589b2549565e97631c7ac8890aa258b1c5e976df364d396a0a244812c5a15c59229c5edf5b952463cdd9119a6c9a72d414c9598e1174a6df4c94152d25a82e44beb2264a0a96d257e4b4a493505195af07)) (br 112 (k 5 10 0x28a8ea522364cc74d55d74a656445355d475b51361294a3435e12309b305) (br 88 (k 7 15 0x26a96a0a6b97e492a37d1232920e6f869c1d4e36cc3324bd4d848b7d7e650528badfce90ac48cd4caea05dcec760e19347595298ded44d4c941536174bd598d4baa9a2e8e2429055945451fcea9b1d123296f8428ba38cb48d5d4bd535654251d4160e4d10ac4aeaa693385) (k 7 15 0x42b248eaf4b52646a84d614d55297a2140e86ad509b35514a690b1d64822aa3e0575a6abaa2afa544856863ac922a96b34ca17f0737cd55aa441b4bd47592268c94b54f19a4c97a6499496a0a648d464a0e6a936e217a9f97641592df28a84b5464c1ea271))))
(br 194
(br 164 (br 88 (k 7 12 0x652d419a4b976d736cc947cbc2cd328513663a1669855a6eb1a9a94b5c9ba1a5ea31b65e976698761c21951acd2d4bd23a8fa16c934d4e334bb4d884d34215d463975395f85d2f4a52153d21282a524d18e69a9daedf) (br 112 (k 5 11 0x8d4147b6690a4ccbc2f5056b936599b65f99adf1862ecd95fc6c468ca9ea0ad5) (k 7 15 0x37c89b02a28d52f4b584a9c5a97a64afc4157a6cb5c538d54bcdf2ccd73f884ae2d516a559665fc6c5ab7d361aa795f4652d52d9392942451cb5a653446f226fa6c84a2b4325a84b4c4bc8596c9f62d09155151d4b7021932f37cc0a52d5a8a446498134e362d5bed090a2d4c94e6a261))) (br 106 (k 5 8 0x1718aa529113966ab23347d2459282a8b5128a32a0ae1) (br 111 (br 155 (k 4 8 0x709324db34d71c2bd31cc9) (k 7 15 0x1211952d414c90b194ab29c8acac529d0899b88c2324cd65cbba89054b5c23249790a9c2c46123ee14854e2c5362917663857b34bd2acbb31cc9539512c52138487a063354f915f8ec63884ac461545213857e6484b563295653915958a53a1123711843251e5dd442eaeaa6932e11fe4bc854e5f0e12457a5d98e9099283)) (k 7 14 0x43c5494e4199a5db5c8e94ebf0cd426a233559475095890b50e423345534cb3145a51948e99ab11848112d669b3514cce4599325899a5e9925f591325b6264bb12d709454caf5ae34c4ea5ad7334c928c8f9ec5f29d7f2f))))
(br 200
(br 158
(br 107 (k 7 13 0x5350ab13642fd4a4e99b213844e59a5e8bd97870952bd17ab12fccd6f8bd20d4983899334bf2f5aa51139668aa2154a1ab07488cda89177090790cb434d7a668aa0be53a6edf0be41c1c63a8d6228882425c22f642791626a98626d712c57b05) (br 77 (k 6 10 0x11d334e1244b14848b8bf34e0e6f929a19512c6732d20e2c6737d1865d9625ec149c8588a45e9155d838b1485be54539205aac9) (br 95 (k 7 12 0x40d2d14a409c2589b664cbc336a223aa340a4258ce47096234ca3538be244b1386923351d3850938c1c336a2334c94889498e55c251d58a424a5c2df19a4152d34d4322a81a97355652948aa2409c2d5) (br 83 (br 106 (k 5 13 0x565354a44ec152d2ad866f9354b52963a4466d44810c337cbb82a5241494c5e5ae1) (br 151 (k 4 6 0x1a6c91a654956d92ecbd) (k 6 15 0x31cbb19a909b24e992069a147d28b34d92952d4153339192559711c48eb24794b58e5e8ff13ec727551204ab5dc1c1635336cff4dca9274b36697a5d956242792a290cb58e5449148592df))) (k 6 10 0x2ecc7264485a619269bfc9d5d8992ad8f0710f41da6649b72f0936697a5d9b663b7c3eab24b5c2d5)))))
(br 62 (k 5 9 0x8edcc6fd3cd71aa648ba5eafc324ba6f9464292920b156aa45711863557ee1) (br 38 (k 7 14 0x36d2932442562a89225a891424713853a2f4b594b7c9699d97b1242929ba99d625751ec85a1ed420a8eaeaa6b7d6242ce4648bd2d52234c9b2fc2168fb54a562335c31b09b9ff4724f331bf1f42d622eab2a16b15c76a1b6cd364c9244bd388cda89c23853b070bdcea5a13b09294e22f5c2d5) (br 26 (k 7 12 0x6fa445eac4e11be46cdf3569e13a913860f9d16296aa2475592892d475224b5c234d89244711a6c49b35120ae110b5892270c1f3aa70bd2d45aa9d1348882c086fa4441a88d30aecd2f56270a6c3ca5a4bcd517a66cac979abcd41f3ad7) (k 6 13 0x1aac3324b52f4af192df34cbb0db34d0b5891d3352270c1c1156ac253a2e97a8e909294e229c7f1c4d3488df588bd365c2bf192968bd366e219b1b3fd292ad6213a9ab257d4b4b54892d415c29b)))))
(br 206
(br 164
(br 112 (k 7 15 0x14d4f4992eca350d1d4a51b2129ea8a9a861ac4bd2663a6523a99a8a9aee45894494a8a2fad289b09a68cd264bd8ea345885fac492a88c2489322ccab2c4bb35c8d9467fafd812454a6c8bf6acb42ed9a6197f05) (br 88 (k 7 14 0x31cdf2ecbd23ac936c24ea269b34c3091294af6396a5e95150d9a324b5335b646da64e51b61a9c46d9a5a9764a5a65e9869b1074ad3d968c4aba4946a0a4b50f0c3336a29ec76fa37d4d4be52d71895442ed0cd36f81fe727b1760e17589535390ed1e294e2bf) (br 56 (k 6 14 0x4f57d4152d2348aa7282b3466e549c9049c9a4595154e93252c2450d4a4c97b1d17a6a8a2364bd4688aa06cd4d5454759296d4449d0b96b1a34a3a476a3a112d529b26a97a64aa291) (br 48 (k 5 8 0x35cc0c1c248ba3dc6c3296adf215a111d4d539649325a88ab7d7b51) (br 184 (k 5 9 0x4f45e96a4b51d2e8b5334c9a693dba8ab294b52f4a18fe6980a1fc76bf35daa91) (br 208 (k 2 2 0xc916b81) (k 6 15 0xd5324b52f4355925aafcd7195355351152ec75929696a32aa684ed34d52147d9aa8a5363ac95f52d2d702910352656a5e8b55452241)))))))
(br 155 (k 6 15 0x85ce5291a64e5861c58e34d0b58dc48f95e6c97a0a8521e915515922ba65d2a5b5118694b84aba732124231cdb83ad6a68c7335be38481545296aa6c28d62a8a426f9516aa5ed7) (br 173 (k 7 14 0xb11c29096263b7ca8a4270a8c4e92d26c1c94a6a70b544743d3252da8951c4a72948a55651d6357723ab1b89294b517708366fa3cb4a87c1c64b7d394b642a7058a3c85979461457d4b5056f8a5544e16aacc4855156571839be978df539aa0cb51244364cb213874a385213c9513852196a0ad7) (br 83 (br 209 (k 6 14 0x12911566a3a3eab37123a56563a123a61093a669694715476e294a129120425f1f364bdbe88fdf4d91e93b564a998e55c7545648cd96d4422f2da8ab2848d594b84364bdbe8f21fedf41d9241e5b21) (br 236 (k 6 12 0x8e93922acd474e371163a119a61115476e294a129120496a9aaca1294b84aeb32334652f6fa3347a186a9264b196d4437d396957364a5b21) (k 7 14 0x2ea364bdbe93b364bd64a5b514a4bea0a455937120a96b84545454b60e515656fa73212524748292d4559a8e9c6e22b2b1d091d3084b62a8edc529425224097512f8f9b25edf4668f4204c38ea8ac919b2da891d54559425297082f6fa87c1d392fadf1e4535bec94b643c7))) (k 4 7 0x1b70728cd5206df0c783946978c76f9aab3)))))
(br 212
(br 158 (br 144 (k 5 10 0x1994e40f60e8f8b19c8ca2951f6fdf49cb32c69e4ab937839bec920f2d) (br 112 (k 5 9 0x4b496d2482c24bab1297a86a69466aca49aa9b59) (br 64 (k 1 1 0x1b1) (k 7 15 0x42529194594a59ca52594bdacdf50505ec142f54a208aa66a3a7938b3225a715492d454556cdc41564cdf5059cb12acae3a1143969926117d4176212f37d07388c92a4bd6aa9b05146a6c54a1cb6e291)))) (k 6 14 0x6ce0464a5a4551f6696a334d92f4c938994858bd3348aa52e0b431d5645519a911a66697a9b0916fafccab120a27484af499354d932b84538be7090a4ca727d))
(br 158
(br 144
(k 7 15 0x70af4cd36419a699ae5f8f4650b352b64b19c8528a56c97aa1b6aa70d95f8bd6bd6d378385e94aa76d4a287a528cf5b4ddbf7d2aecc9b255d995ea8629672a69e45fa865981f9026ca9d5b4de0e0ba9ca9aa71ac834ddbec915148e0eaba872d)
(br 112
(k 6 11 0x264df685894a559094c251d6f8cd364d72fcbd83df4d512f0dfdce2652acae2790bb6a9625f8d52a4b161c1485a068f8bb35cbf8b91f45eae10651e24d519a9997a872d)
(br 184
(br 88 (k 5 9 0x192828719689aa50a75271244e724b62acd0c99cd651d12d1459a99) (br 72 (k 5 9 0x15237cd75ea9a2aca329ca96a8d561c1430daaa68d55362ac920e978c32acbf2f5ab2d) (k 7 15 0x324bd27296b3429c6ad253796aeb4547456539968521ea0a410c3829929682e8c730c9b2d0bb7d17a61c149d95e2697ac9528992a437cd5308625e86198e5d2f65a828f2a520830cbf96a0aa52a8c9294d23245119479595491175290b48d7a29cbd4ccb44e65a3c9931566a3a71)))
(br 168
(br 150 (k 5 11 0x1f712bd36491136c4aa458b42c6b62c49226c9aa3557b59097af6fad2aba1aacda72a752712cd) (br 100 (k 6 11 0xba42aeaa68ab6aa4444e727d12752d3f83a265f55957575354beaeb4d9c830b562acd087a9d5b5260e2e6da97aa7525be0e24551c746f9ab45) (br 130 (k 5 9 0x6fafcd72ecc3122acb54990e2a1932565aabd23a619a6b1) (br 30 (k 5 11 0xd72cd624f9a6bb30c9927414e992c549beb34d9) (br 20 (k 4 5 0x184d52642e89ab111f6697e51) (k 6 15 0xcd2f49923a308d24899b750cd2fc45074aba928f99562488515253a275aa2b69bd5d7347d52424d52a5396c84551f6fc257a1575251f589949d354d92f4020aa32b34d913255ac484af42b7d))))))
(br 224 (k 4 7 0x17559763496645f45d69762a6d6529) (br 148 (k 4 7 0x28c415be51a94529549927309) (br 172 (k 5 7 0xcbb1113abaca5edf4429896f8a74dd5b9ccb4c9) (k 6 15 0x44c99668aa4154b7d055beb5aded3466d249110552491d893922857cab416737d849094ce855d1a5334a5a4dd4d0afb8d2122277d3259aa69a1426babaa3b9914a4b5051fecd1567389))))))))
(br 62 (k 5 7 0x324bd0822eafcd70ba605716a90a91085a8892b8a72610bd6999a618d53357ee1) (br 50 (br 95 (k 6 10 0x1925ec74355929699a5aa44335229c984545926a9b24e97a711be534a6d74bd84ab2136df174718e922b125a8e97a489b26a99ae1) (k 7 15 0x474c33344b9466493a4c9b25e8cd1554542762477427123a34ca324d9a61ac469a0e51a5e6fa446a9b26d986e10b54897a27434af49138848b4c6d976cd30cbd588bd30dc29b12237c99589c216a910df48a3ab11336fa726ad446ab86e62128eac5a118471544e19587123ab123a911629b3860ea7)) (br 38 (br 106 (k 3 4 0x25aa69c4e1) (br 112 (k 3 4 0x1bf2d2354d) (k 7 15 0x2f52d475356354d65466a0b751a1b2ab2c4b1aba97585ed5c129a8ef444b54b2925a5a88eababaed563810713025d97989656d6ab96560686636ea3352d9c90a2c4cd4b4b583d4496aeaa68d353482a5a649c494ac6364152d4748ed360f71))) (k 6 11 0x2d4bd0d76a89242aea915c46bae2512fa8e866b249d2f6a2489c44159aae86496aaece63ab125ae1))))))))))))
(br 107
(br 164
(k 6 13 0x115488ea34932539c2bd364639b2708c29d3346a8795f541309c2a524681a0e48cd941d039690344e52206a78e9414b62ac1)
(br 176
(br 137 (k 5 12 0x52a64ab2a4af0d92bd32c7334bd17f2f354428975cd554ec79528932957a5f94657952c1) (br 155 (k 5 10 0xc14ec6695260abc6a983030c794a421c8ae304c22a62a3aaf44551760a5ed9) (br 83 (br 200 (k 5 8 0xa9204409aac11b2708a223cd5609022f0a95e881819b257904408f2a0a0a9b) (k 7 15 0x132bd354d31c240a0649adcaf31c54b342be2a81a3ac108554a76499aa6c9564bcdf3557a6698e23b691448a994795058257d6c384c13c8a24d682828a9354cd304ca384c122a90d557d1834113a514143857a336066ca7665daf64184a9384d53057a8195e305b36d)) (br 65 (k 6 10 0x9d40d153644993a579b24bd174760e42d031d5334a4d920d6c5ea068a9b24ecd92bc97a2e8ec1eb7b51c2828a616c7f215033648391) (k 7 15 0x304409c29d3651513b55e16998c331d3a40e2a6c89918265504609446c9e5052f894a422b8c30b4cd1524270a7460b640a2646099541182511b2559e50515e1d57a6c8ec2e184751fca927515364486169993a8a9b25f14d6c6ca2a0c270982795f5695045e94505182948c185a2a6c8a6b7b517a819b2208af40cbd364289825fd6cbf91)))))
(br 32 (br 108 (k 4 7 0xc314e4d9c25e95e382c8c9c9b3854ac1) (k 7 15 0xc32bc9f13e296444d25f3744c4850a17a9da0696d0d570f67094a5bcbd8240caf9c9aaa713e9b89a27d060bac13554e30626610a7609aa750a5609c24887fb0d52669aa31e66306527f1515c5aa6f8c1a1a7315)) (k 7 13 0x294bd2fc8eb128a945575554de52c11aa3554e4bd572f8d526d0741ada9bd043651529d37609c3711b26693b211326fa5e2e8c74dd2f608bd6aa7217a991aa4cb8457926810996697b212a640842a9c571fcd926e6e42d8e6ab0453911212054a7085b94481184911e59a5e9b22428ea0689a9c4de5a2de430b1263fc545295e5eb658259))))
(br 95
(br 83 (k 7 12 0x34c3513a5e9c53917a5d0ff5493a6494a5eadc5496e7b1567099a21ca56493a3855248b7c5499a488d92dc754ea8ca2a1e20a87a72d91dd3a669c23254a5eb5426d925596e7092e488e11fc811269752952c1) (br 137 (k 5 14 0x6d0388c270af481244db152c96c93b2f1c264953391926c9025e92270b548a9b2c1) (br 164 (k 5 12 0x14a669823257b1f17b1517a64a72d9129144cd3647538aa2348c2649229d) (br 173 (k 5 10 0x4897a54c5420a816a86aa4d3b2bd9248881548a5334912a4af38a7448a864ea72518a36a982d9) (br 47 (k 4 5 0x9d36428cd54e8d5305b36d) (br 56 (br 209 (k 6 10 0x4a44899a5495e9d25e9c9aa60b646a902669225e95225ebd32491354c16c840d4a79144cd364d54ea2b6d) (k 7 14 0x1aa549fc409fe6aa4d290f24899a5495e9d25e9c9aa60b646499a4897a54897af4814e4c9244d5305b22a4918a837d4a7914424d6ecd3648a9b2d54edb4324cd244bd2a63e2a4cd322d54e8a3385074e4d5305b23562bc71825e902548a9305b28a851504498a26c9e53a25f1f454d91528195e6ca7723b5)) (k 5 8 0x164d5304548c92a5210c95ba053a8a8a9305b361)))))))
(br 89
(k 7 15 0xc928cb73549915e43d2e8396ec108f1cca5334c93554e3f91343d1d4853a1464fcbcd541d0f485b28ab4c4c94614aa8985aa6089d5bb1c2f4c1244a9538fe35448b34a54983cb34c72453adf1032bc47a5255c3cabb1cb724d8216e5858e81b04ffb589923e5ba3a8aa0654b067224ed952ca0982c740ca0a6a94c3daac3)
(br 71
(br 83 (k 7 15 0xab15e49b243cb043da1651b1cdb2dc0bf03214935b8498e6c95789f63b4c22e4858e8f9fe9933485296726488999a40c73318ff275450b3848aa076b0654094a42ce494a3a26a5a42927436088f9fe87a2ad9134852f4936a96ec3) (k 5 7 0xc13553915e5b8af2df4671272839bf490b734e726fa0f371b713))
(br 83
(br 97 (br 106 (k 6 13 0x15793c5539414b73fc27e4e519ff134ad2915793a5694c5c3064eb1a7e3d87e5b946aba731f2d2a0a6a94a870f) (k 7 15 0x43c409052045148551385324287f92699668732748118451b8485548208f3212054a64ce449ca9385893d91747d0fc991f43c935191f4751340ed62041d46f3f8c638b1cabab9271475651d3258e409570fa1b043f93e1fca38f89d4a61ea19feb7)) (br 105 (k 5 10 0x3290a9694a6689f24493649aab71374c992af1156a946c7) (br 109 (k 5 10 0x8387118481245aa2459a41d4ac70ab2a49d6f9aac92ca6a94ab7) (k 7 13 0xb08baa88e28b5eb24a30792a4e15eb34514d514b2985929514d549893294c955b0440aa266899334c90e64868699a9490a82bd838c9204916a838b25512149d10655a64916f91720c9126641ce641b4e48cec8bc7513609211c4d9274913048135546c714a5e9823046f41c83132a363abc8e9c22f535594e14e59a6a860af4a927592b7))))
(br 137 (k 4 8 0x1865599a5799339354c1) (br 155 (k 5 11 0xa52acdb304d32dc559aa669926095e5b9a7390c94e8fe60b7c579b231e1707) (br 164 (k 4 6 0xb7354d3182df15e5b9be69c1c708933658339) (br 65 (k 7 12 0xd52dc81b7c5b9be472725b9bfaf18e5bc1c859266c93b6d1aa9c9072dcdf1be5bd0d392c8b737c2cce48593b07e0861b651f42c7520857a4cd9274e3c71be6aa7224c611d4d9274e236515277822751536440d3a8a9b3a3b08af2dcb3b5087498ea6c93b91) (k 6 10 0x1b2c13542758e5b9b6698830716e31dbe31d826a8d5e38c13569e182579bf398f87f24d153649db68b737c5eb546ab045c47fb5f1c2de2a4edb74671)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, false), (80, false), (92, false), (74, false), (140, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 75 = 1 := hmem (75, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1.main
