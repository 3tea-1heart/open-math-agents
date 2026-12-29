import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H3.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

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
    ClosedState 115 238 (0x40040102000000000000000000000000, 0x13ffb0000000000000000000000000000) ∧
    ClosedState 115 238 (0x40040020000000000000000000000000, 0x13ffb0100000000000000000000000000) ∧
    ClosedState 115 238 (0x40040801000000000000000000000000, 0x13ffb0120000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 127
(br 143
(br 130
(br 144 (k 5 11 0x4bc53656a5d255134ccf0f66796660ccd2729ac2cc535) (br 136 (k 5 9 0x1090fa54cd43644d2c565c8aab452f24cd242a54930a9ebc96331) (br 132 (k 6 13 0xda57ac32b4bcb496667cf45c68b3315f9ed549ed442a4b99ed3499a9697965c2ac293a571d12f5155f8dab6a5a8695a6749256167334bd2bd393e6164731) (br 152 (k 6 11 0x5898369075184292c6b65149eb334d4aa265c4392c54ea911627cfe5d88553962b914bbc9333aaa349) (k 7 15 0x1ba992c6f335082169aacca8abccf4bcc748eb24296dd2068db3d775367aa195b536569996f58d574cd519a895a875b534cf8ed249aa869e8afacaa6cf44f722abaa335a4da429b3d50e928e94d95d8527)))))
(br 110
(k 7 14 0x27aa2b2a92afa25e6a9928a9eb2464a6a52d2ba28aa2c45d26437d35355c8fb3926a86a724693958b649ea8a46a4a9ad249a902b88514d47533d633112f52cbf6495b091320ec6f1f45542672605954269aa488d2b4c12c66311)
(br 105 (br 152 (k 3 4 0x4751126a4da22b1) (br 145 (k 6 11 0x9923ac91924be3a9a9711d49945d63390a2dc672caafab2a6aa6da46163ad904aac4812351d288ea8ba9b09) (k 6 15 0x3aaaa31b4e485354cebe4c8b7a69ec4e54b4f48f484952e53a4d97e2735f0f6429d45dc5c995893e5b95e97))) (br 145 (k 7 15 0x2969e96246a649ea4ac929a4d54daa951594b1c297d4d64a5954d9ece452d3d4c992234b112e9aa6458b2673790b949545648b11764e962c907958992bf9cdc49e972868c2abaa2dc48d9cb2abe858ce50db2a9a25d134f4bf9ada4144bca34798eb64a18975f8b71dd5745e964e6ce28a8edc54d97c244d4f2aa94d554b135535468b1236d331) (br 86 (k 0 0 0x0) (br 96 (k 0 0 0x0) (br 100 (k 7 15 0x469025ca9c7723c8b214912dcaf27a3aa64a697eb985da06a731e961525fd36d27b2429ea262ed5b54d2b13f1b40ed246d03c39214befa50d2b49d03b984fc6d03aa94f4353927d852734da5a5c37b36485132c52e5f9034cee627ab397f39486beb3) (k 7 14 0x273a53546934234cd4adac43a88a289aa889634b08b25cf3872368194d14f311aacfa588bc3a341af5f535854baee2c4a9678a959e44b5ab695a3625ccfa5df4818974cd03a5dcc4e50954490aa36558a6a88da429cb96aa6a5c53545d6225c8b2be2355))))))))
(br 137
(br 156 (k 7 13 0x51d0b1475f5624c5174ad356c99e9995b5453d33d33c3b744ccaf6eafc262bb366d285b4c4452e9994d4584592f112229ad244592ed912f03559311ec976992b4cd924cd314adbb4b1768e96725d172fd5e2ecad1a65d8b357c2eae4f5955f5652f2b3a631d4d5b323) (br 144 (k 5 9 0x524a5aae9991657afc5367a928af9fa6659b2457b4c57aaf23) (br 136 (k 6 10 0x25c98a564bd2c33e628b93197a57690d325c8ba5afc97b24c6af2b29624c59e6cc14988cf42e9add) (br 152 (k 7 14 0xb12ecc5157829ba5fa4c1774e266679775954e0a17e69a0ba78e882aa69a52d6746d5754d2f12e69c754dbda1b031052054d4d4d53489248d0554abc6793ea390f34e3aa68bcb3c9f4cd5182905275ab4910a2eb2a175ba3c86e9d66a247354685d1e43d144b129669af691a363ad9) (br 164 (k 6 12 0x21e4150f97899b370534d0f52e373d1653554d9ecac97c744cd4743d4b8d899c3d05a1a5e69cd49a99269ad325) (k 7 15 0x4fd6146c99c752f065306f23051a82ad225dbb3511746e0a50cd79acf50d15962442cc1c8a0ad92e4b68eec929aa2a6695de5618e905325171b3234ae7a868dd10b6e881a672246d64ab97681b251d9283dad234a5eaf25e359aed95966b51))))))
(br 134
(br 144 (k 5 8 0x8d26499afcd32acc91565f9a6af0c529cb164a665f9a711) (br 95 (k 5 11 0x6eaaa46afab2a82b1152a399e53d34629531115e81b24d5) (br 88 (k 6 9 0xd329e49d66538afd0657032a3650ab41a1625c993148f9594eaf22e50e4695acabeb64a0afaaa9ba649a711) (br 158 (k 2 3 0x99354c9) (br 53 (k 6 15 0x192879bb2b4fd394c52349c81a22426ca6ccbc60a729fa46939394265f911a6879aa495938326292aa37522e85a4693884b14bb3650b97d9c365475965f59) (k 5 8 0x2bd8140c62c4453571a0a136536450559b2a226c8cc4e6165d911629b241))))))
(br 146
(br 129 (k 6 10 0xc55452f08da8a72b15f49caa31d0bfa894985a72c9117588bf678b353d2b35e161a6b1254bfadd045a47520672a48564d23c95212f8156532409d4599ba48976833d) (br 164 (k 6 11 0x33ca091a4a9a627b5987a3690a6442d09978dd34e7a5fcd48da425d85cace16c9192878cf5fa5f1d) (br 87 (k 6 13 0x4798a38ac52f2550b11742d066b26667a167712f485929aa3b2b1baa71924ca3a90acc29c55ac61290a2ea0a6a22cab4ae3abf) (k 7 12 0x46d2316333246cf166919ba69c2c485324bd212fd1a3153342cbb6493d484bf9a885d0cb30a69792abf58a14998fe85941485096785da3481152b1282c94293418b09476669e99e5da165b10ba78954f6862c48d33d7e6b9a43c92e97a7a50cd7699412c52f6e88ed5d7e93))))
(br 149
(br 87 (k 6 13 0x9195620dba5d1926ea466b09d2a49325d066288bb24ab478dd53ac44b94e879ba950b329d9291c8420d3d53898ac33d589765249723ca76cc144b8972ccdd93a8e1ba4ba474323e2ebf) (br 108 (br 145 (k 4 6 0x415171ac6f12a97a0a9721ebf) (br 130 (k 5 10 0xb6d347d0b72a6c60cb4a30497bc9114769b410dd8794d8ed244bad29f9bb09) (k 7 15 0x8b9e48d1949790342d17b3a7a4591da8d043062e84a177322e84a176912b5f14b88a4e84a17551354242fc466219c8b3d91d4251149d2ebf12f59cbf22cb72c6221f62e85a12dd10953e6aa4a824d4b1988c13753f4c6230f))) (k 7 13 0x415274246ec2cc522e91a4285a1e5060a42cdd43d0926705a4882c855d535514d54121e84a9a82d26e6850c722c97918a5a5d634cc8b46d7e29c45d1ba0a4298cce0a23abf17699c169293099a08d5a49238e9338290598a730317e538fe2ad175885fa1ea745d3a026a9d564192f5b29ac95d8c92fc9743d8a22c5fd9e8e304dd5361711)))
(br 107 (k 6 13 0x1b281ccd7e978d95453387a0b1d42497a0b1114152d2f255b25398a5d84e98abf34eb6556669ec6d21) (br 152 (br 161 (k 6 12 0x82c8d4115ea488d4d5b30f15b5b4a72e5b2506924995e82c742dab114f1d4f5b2998ac92ad931533a4c6c2b6ab6c8ab99a8e21f3356d47314c62fd735a5413759e2674b5ce9a2c60b11) (br 89 (k 5 10 0x4166711475214bd0f54c82a1e17cdd2e60657c8c4859e99a7b1b) (br 83 (k 6 11 0x17e506233311199a7aa8c152f49d090a3a4e97d9e06a7c3d212ce5347533d7e4b8bf1d50355a1f1b) (br 95 (br 163 (k 3 4 0x17bb9a9f33) (k 6 15 0x15f58a0a6acf42dd355054d1268d8d91b93a124d61e1225ce94512c43ea35418e94d34e22d916288b1449e468787749cad936ab8db3c8da9eadae64452146cee364c55b83b29690dcd9756e4f33)) (k 6 13 0x207274851b0c4ab9b281c8c8ece45dae643d054853643c8f524dd118c7178bb4cc76414b9236dd238dd43d052f9233591d485113b90f46d1120a3bccd074f))))) (k 6 9 0x84a06a08c2acd5b42617270bf40db2a0967536732313349e8252d4d3254f9ca131715b26b67a4a131b))))))))
(br 129
(br 139
(br 143 (k 6 11 0x12325cd32e492b2448d55a291d5c9236ace4324b996a7e92a7a3254d5f6736927a4fd1d33d699cd849ca0a92a3ad912e5f93f4e4c18e8dd64867d14c12ab3f828d535e7b19) (br 146 (k 6 14 0xa71ac9b18256a3d5535c174932dd4ead936899ae14e899aed94e6fa992a285a3423db24b4c5a8891d3d5b26cbfa0ac4306a285ab71d2a265a16c9) (k 7 13 0x264586b29dd053909ba78629ba679ac5b26cab5f9392b65fd148f173b3aac47ae54e21c7b2bcaa8d647b3d3d36455a9d971919e5d9363d982d723a9ea4e25c29c7723b3cafb3896a0a6eb3c8717649abc6cafcfa34ca7147445566a902cf3589757d2f2327f2bcbf2325fb3d8a19eafa7f19414d32fdaf13)))
(br 133
(k 7 13 0x1275796e247414b5514f61e6bcac293334f4c5a9f414ae1e182c2aee67c3cdd3264e0b959d6459d04c953d2b9790f34daf2516ea88dd48cab679af0d27a86a4a6b86a93aa3d252b585258ea4e6ca731f)
(br 136
(br 137 (k 6 11 0x2bc968a5d151b354ab8c9474bcc1cfd276e8ab82b3c99ab662aa69792f679194152d22e4ebf20a69a8ed7) (br 134 (k 5 6 0x97c9cb715659996cf14e5899e13a5f29d8abf17ed7) (br 140 (k 6 11 0x9d304538eeab96e2acd55159e939af3329e959455052d8795393d945dd5759d9e5b84dd14d554e4f5b21eb3a9747) (k 7 15 0x62a672751d2f43c2c4c55f95e49d6ea38bf414ab15bb39172751d9e12b4ed4f23eded916d4e91e56557330d965a9f4718b458792b51e5f31266a38a2a36cf2ecc556ca9d1e63491aa11abf43cd341662d717e878a799659b3caf19ebf4bc525554ec3e62dd))))
(br 130
(br 143 (k 7 13 0x67aa615f2395d1448e8b334fcb5a36a9a473d1a1a2ae2b2c749fa669695f2af2f54d26354b92c71bb59454bd4d27ea2a5f1d5b87517253d9593492caaaaa691a5e2d691ae48f5bd1b9ea9a96da4969b29ed842eccb19673a28379974553d1d478c96ad441af5339ac25a5195251e4bd5348d7331) (k 7 12 0x1575129aa8b7426697b3cbf43cd789d254110f24d239ea3a43e6624e8ea46ab23d9e5dcc44751343d236c9625da664f53398cac53aa224693afcb76c9764c52329f5746c479566aa3727678cf545af19))
(br 145
(br 135 (k 5 8 0x165564d5324d92a31d067d9d3d92a9e95d04aca822e63b31) (br 103 (k 6 10 0x4ba8c990f2b12b4979aaab9199390eb314755c57d3d27a0a3a6ab2c86a4a1bb314950d58893c65318e90d6aafc8ea32b48abd1672476631f) (br 95 (k 6 12 0xd997c95414e4dd27262ab72b2666cc653116f3d10ea68ea163452e4d59c91d6cad21731d356322c54d98c7c3163286a6327) (k 5 15 0x1665bcad4f09cb246f1e4d35b9574baee5e63a4f69e6c86ad2d3d8c91d98c7d27))))
(br 106 (k 5 10 0x47c2ccbf67976272a8c645cafc5fb250f8f8bb47e262331f2ee571d) (br 100 (k 5 9 0x11b256a4a3292949545398fcfc9289d54d618fe14585195463e9da4f5b23f4d) (br 142 (br 140 (k 7 14 0x9db3c9756c5fa3eb313123ecf4e93156cca0a2359a71f398af40d4c67b0a33ea7990cf2ed5b4c4b325d3a28cb34796e40e2c33cb34953a3291e25433d3a47e84ea4fcc52545d9668d2884aa4cb718a4ee14b2945324fd034519e43d4e578a75fa4eab12a1e4ba558a24c97eb9) (k 7 13 0x24ab0aa22a325a493f2fb392e5615463e9593f2a65cc7d2f53c97e9662bf1398fa624fd279597e4bd474ad2755cb44e53f8fa5e4fe4a5e54d586561e48123e8d4b662d324a5957951e92b093f3052d686a224f498f961205b92e46514fb7973a50b15ca932d98c3ca8ab6055cfd7e9db65331335f956cf51ca39966ba9f0f9886ca66bf49e5741)) (k 5 7 0x1bb1353c96d34a891347e7243d4d98ac4156a72ccbf86a3741)))))))))
(br 107
(br 133
(k 6 10 0x89a1a4eb4cab1570512f57c9f5592547e1e122468df1f44e0ab31328ea264d51196835aad0da092d47e1ea791f23e0acf226ac92547e1e44e0ac1)
(br 139 (br 96 (k 5 9 0x111354a89134963288a828d09b31e32830bb49e2695a37051b30f) (br 103 (k 5 15 0x93aacbf41428aa992741474d59da5a415b288c651b2365fa270d17e87a329da5b25232829771f) (br 61 (k 7 12 0x44d0d5052b4b4ab2fc92a3ea192547e76274ab29c671fe268dcfc50d3b29e3e8684eb4c7f2ee268da4b850ab2fcb96c94e629768fddc959a6a09569697e2969cb651f9fda409d27cbc5f57c8f5597f5b) (br 173 (k 4 7 0x27eaf91eab2fd411769ea5705) (k 7 15 0xd343c69a0a87cec5393aab46c88a26aaa9ea1a7a21290a22d3177052fe3e446564f482a5a3c97f1f4af429294f50d3d1a68297e9dc7d25c9882c4d5553d434f4475a68297f1f4970a35505446ee11b4d414d5446d26d))))) (br 141 (k 6 12 0x13333d2f96c44d54754b0bb6a9b251e2319059b651f2eccf2e91fd391f238cfbd8cf4fc144c66a4cd1f6a8d94ac5fc7e222131f23ecf828137316c98a88dbd334963b0f) (br 143 (k 6 11 0x11d3542ccad639aa525315cc148ea5e82a22bf12ea6a7e98a0a31e22d316b26c236928ccee3a256733549b292a8a124ca9c75364cf829052fe230f) (k 7 13 0x4bd3f31e322e48d1dd7e12e98b654d1dda62acb931e5b1d09ca5a9ea8eb2cbe325fb54354c78c88698f2d4b8cf315195597e176ad69c44558a310a4aae44baadb22a32f1fd5f49d762ad9f052829a89db3c9accc7f2669d6a8a7a8669a764fccf3051954626274a92e662d91b26798b2d8e92b13f95b6412eab35626cf8288cb65313149db3e230f)))))
(br 103
(br 135
(br 137 (k 7 11 0x8fa7b3126486a7a4ed2d588ab2c6ca2ad1b9a9ab2f28a639022966cd653225b316a9632313a8d9652776f47d47a4ac20b28d6e48f9e52d989910f52da88ab31cd58cc74a8927182a725d5626d8e5acc75dc978d9ab05) (br 143 (br 130 (k 4 4 0x51484b54c72c6bba131b) (k 6 15 0x13158d49515478da6a93a863766652cb19dc4488c8c88c2ca894b51d3b48e8a2129db093ba9909265aa254b125d8f1d)) (br 134 (k 4 8 0xa09aa91d0c9b286b308591a826aafccb) (br 140 (k 6 10 0x2ac472b46c95ea71ac9b13321e22b317d516226aa36bf17936496d9622514d58eb2c5f686a2b16b5aa64454950e9767) (br 146 (k 6 13 0x282469624c66a3648d8ed0c8ea6c0876ca5a57d656d426162c4c723487918ab1bd732be3ab31352371d6ca9296afc46895152a8a363acb) (br 152 (k 7 15 0x4451d0c715d5749d56458f69d840c4485364af5386cb4aa71142f35911475054dd0ca191153aee63a4e4392352c91cceceb3222bfa3a2ad453568628a6ad0e96156a29ab11214d99189729e36bf084b54abcd64627481304ad2562251d51524d98e899aad613560acb) (k 3 6 0x135416b2d952509)))))))
(br 130 (k 4 6 0xb591b37a6a91c7c939494258ea79ab13) (k 7 15 0x49d5749431cd58fa4e236b0a4e8ec7e5a1af4e58329d8e489ab2d89814f590b5632d86a342471f469e491a929e8f34118e53a2e938cb49d2f2832d48e4a2973f26a88cbcb394ea5c9d5f48e26ab2b26ca9231d1b4c8999a8695881a5329ab1ca4c6d614267a2c3272eca327ea5a4e8bb1e264448d4d4b18f8b1124aca4e991a61add)))
(br 133 (br 99 (k 7 13 0x13f45c4e53b9fcac45c6d4ee7e2733f8ea131f29686821c952fa8caed5d2f9fc4c8fa1a1b6264313f4ed098fa1a042a8c5355cbf3f899452521a485114263e29d09958ad2e626dd08f445098f939445093b91f4963aac88f9dc4717e2723) (k 7 14 0x166c94148da7a95a1add3048299247a471f20a8fabc3752393adc9f8a7415826ec5c91923959472bcb7304b392864a0a88a9c4ea7cb76ec3c0daaf22ea78985ca1a8dadc36a3c9f0794248ecfcdaa78f92b8782766d5bc7c95a1a9fa9eb61214257296a1aa704eea290a12b946d0d8fadc84c5c95c3dba2dc9f43c771095b8ae4e84753282add7286c7d1346e46d3)) (br 135 (k 7 12 0x5c962d95252d2bd1f27699a8e8fc444cd6253c14b7aca65c759e913a3a66136b14c5118f88751d176284398e8ba14611cd3b23057aa28fa9c9ab64b182a2e274b188b748f91145d0a4cd4747ca7316bb3f) (br 139 (br 110 (k 4 8 0x2455e5f972d947cbb10d4b97eb1) (br 145 (k 5 11 0x2449528c5f25c6712e5d9dc8705b62a3e4d9769f31cbf) (k 7 15 0x9d9771f4bd4f2bc771fc87296c72fca8a3e3150da688fddd0dd094d28c2b52c979464b2af2625e8fb2559444aca8e88d370a9717617655936a5d0d8b59c5d8fe889b27d1771f4352e23e972fda447c9b1dd2ebb97e7b1399d9560be4d956a727cbf69d43a589b5ed8b52ca592cab4b8972fcf73f))) (k 7 11 0x10e1ed2e9d12eab4344b8ae3b9365689d4355f1f21a22282cc4974b5438fa9c8c8d947e0a14e57c7cb11624cb662228e97b644e8c24f95a57c7c7529e1de3e578beb191b1c435629a8b946e3a234b188a0abf))))))))
  · exact (br 133
(br 136
(br 134
(k 7 15 0x26cdd5a8a961a6625a9bcfc5f15b5f23d4e30c6e95a4da9d3e4cc91b0c284c14dad55f271232d5526c99248cdd93891c4cb9c9ebe4ccb54ed419bb3ca4a5251d8225513549b2d714549d426cb1cb0a56568c9aeaf2b592b2b56a3752361c7c4a4a96199e6d8919b727514a2a669ca931364913484ab36d42df)
(br 143
(br 144 (k 4 7 0x5ea848911b30eaa62b246796edd212d3) (br 137 (k 5 13 0xcf234d508926cc3a4a9e4a95a62ad437d4223d5f4dd8ac917a6295ad30cf30d8a56c8cdd) (br 186 (k 5 9 0x304bd878a9c256b9bd256134c28e1e9196a439a6c50c16196edd) (br 73 (k 0 0 0x0) (br 74 (k 4 6 0x30c4ae1e6ea6e4764767) (k 6 15 0x60d66a9cdd230649bc7521c9f2f464a46c3628af2349f294c35688121c8d474af35542324c36e861992c53775a2b4a12d4d34dd233773e17a61b14a137722a3))))))
(br 137 (br 111 (k 5 10 0x64a5a5a9a6c50c9aaaf2a10c934d436119269d24dd142a49bac7) (k 7 13 0x55cdcc9145536bf2d16a2d5424de9230d8a56abc53a7cdd14e4ba3a968ad316462aac52b49aa869d8ad53d334766f495a8b5a674918b5558592224691e5996244fe4e9da6f0936484b25bacf34c49cbb6e8b530e5a16b270cf27cbd3564f09142629bb332ee6e295a6d7142524a52f42bdb6a4a3a5e94aa15a88e94aa3ad4de6c9233745e94a959ab3736535484d726eb994d919ba6cc9e12c7)) (br 110 (k 6 12 0x44a524aaacb73246b96e3058f2118ea318edb0cf2dd2a2553b53f0609748b3cd91e4b7306b233ca72acc7518911496664ea1325b73726f43) (br 149 (k 7 14 0x42462a24c12b5291823557d236aa62884d54c5b3a543152a5d2c2aa860aaa95ba9e46c8aac9c29eaad72ab09475422530f1834124e8ecdcc9a4853b7c6fc9d1d30c93b5d8a49cc356b6c1ab092952e9d909294c36f94e8e95ea393b9b887c24a737d8ea3052986d729d676fa8e9f96e23b3f35d473058e17d9fa9a60d0462b264f21) (k 6 9 0x34d3340c30692aaa3a2ac5aadc99b3ecec1a542a4c1a484bb3cadaac875698b590bda495a43d8a29eb5a66a0d24c5608c529d42db))))))
(br 132
(br 146
(br 142 (k 5 9 0x4dcc3564d30c91b489408ab3252250a8c61a542b7454d5274ce1e33e46db) (br 148 (k 6 11 0xc9224bd1a45697a549b25c99215a5ea25c12e4c9d08c919256b76c26a4b9b8a041dca74dd462d50e4a864cdd5f6467a91) (br 74 (k 0 0 0x0) (br 94 (k 5 8 0x4dd230df33d2248cb350a8c878a191b6c31ccf4d647131a721) (br 100 (br 144 (k 3 5 0x6eb7cb726a9eb3d1f) (k 6 15 0x13d19e6fa4f59715ad145ace85955f49ecd49ea9e99a8a1ba91acb42d6b2abed8449e26519b77108233d6911edd1f6c22c9728114655d1f899b7511356867a49db6a1)) (k 4 6 0x8948ad49baa46da8433e1e2ac9f33e6e81))))))
(br 137
(br 154 (k 5 8 0x32542908ab324d5aaae4ad0c9aaa0a6993f49e6f3d1be4de4f49) (br 106 (k 3 4 0x525213243655eb9) (br 130 (k 6 15 0xa52b4c92e67b6111f29f2b49d336eaee5deaa91a84b0d3414ab59264f99261c7e7a23eabcf67699a47515c4c0b22a8ae25dcb333ec33926ea79512863eb8a6749) (k 7 14 0xb52a290b752334ca288fd148fd45ba45c8bd15725645cd2b489434562955314cf9c8b0972a9a8b5f34c8ba57692a254ecadcd553724f599eb2449d216e9a691d342c2a6a944898a5d2c2813266e242b92e290b1646bd))))
(br 143
(br 144 (k 5 6 0x5f4a4a7ad337457d4364a9b550b9676762e69305) (br 158 (k 6 12 0x408afd85a14dd222cb3b1d51757d4254ea2c90e2294ad2e4296ee67992b2d85020a2a52d4c9a88a5192b30b35290f77166bbadd43052d25460a6199f4d07f648b922454993614089be452329) (br 130 (k 6 15 0x143534b93223482954389105370e4c9b08e23428eabeb2a9a67d8502a8ae3451b2145b91a5424dcd9a8ae3491716e8a1d857329) (k 6 12 0x13730cdd48c408c9b0aa232555375225554954489377223259121d4249a8c3255553529488c9b08c2408bd509e46e8b92b4c537546584f37514a48d55525aa95))))
(br 149 (br 144 (k 5 10 0x2e4aaa669ea92a09bb2753c48da66e927314bb29d92df10536d12599bad7) (br 109 (k 6 14 0x1274fe82af927829415461e326aaa10a12a60aa09174a54554d933d282aa8c782d242825093a53a2e93a5c7b2cd925aa46c50a5a08b32a489828a994992dd) (br 130 (k 6 12 0x15b374d93246254a3a94914a6ea46b72f4a234891add1728a9ac3d92a12c27102854aa1ddc6bd6d6928addb08b95a4ad2952337702811565e8bd30eb616e499867f57d4f6ead341) (br 158 (k 6 12 0x585810a5408e22d5232914359d4b4114a879bf352829ab0c0f67d488ca38aa2a09ba6289729caf4fd3745d4637443ecb611c481504f2c9) (k 7 15 0x35440942a8aaaa0a6a5798e57541bac3c4ba1e9f98e53b7c4b94b1714e9ba2e45d865298e6a8316829196abd294c33550e554dd314bb670c52b4dd5553552522309394083ea8da96455552682246bd040a46bda0aaa9a94b67509e45054ab38c53765224555525aa95))))) (br 110 (k 7 15 0x5442a56e6790528e369194a64d04545795854182889705615e6b3290b19734198659d8459b1d379384fec359535050d733ec29baa74154666192a7ced5324e9ba76a9c1487a9e9fd3433e6e938fea7d0636284892c28daa6d0b26420c52ccd754d041c5528148490a26533d2669b9414de524a4c990a47430b79b8a0ab33d93a4349) (k 5 12 0x4a541475052b34d25cb32dc59a7c9a90e8ea0acf3548ba0abd))))))
(br 108
(br 160 (k 7 14 0x105b092aa1554ad31449cc3475b65194f030a96c23ea855582cac4ed274ce0a8ba469481ae6f53d4a4d8fe559870528e56dd0db9685b94a2deaaa15b54924e99a2e95982dd828a4a84cf8ec1c4095a1425795ab724c9f24ec333d0e2acc3518549671d21cc3192af304a12b5b615650a052b25) (br 146 (k 6 13 0x284aca728124c9f2dc6eb0ca897440aa25ba726936cb098234cdd4392a519b72915650a1e69c74544c12855e61837abcc351860a3ec31b7273c86e9a71749c8fa4ecf41e26c9) (br 97 (k 6 8 0x8fd2495ae441656d723e6bb144a69e414a395ab2dd1726292d6ec4c28d2336e522e5232adaa44d2b2724fc5d1f2dd930d) (br 139 (k 6 11 0xa526e96c4c8725462b6c5c47122683a86c30520e55a868998a5692d183356e815f6196a72c986d6444cd796a721966a355724d55a86d448f8d732527869bb29) (br 153 (k 6 11 0x414dd5ba7e87cacac8b9314dd94a728ea56d71af0d0c941493b759e6bc4c6a99214550d260a256bb2155da89134ad239ca1b07) (k 7 15 0x5260a64ab33943482a4eac9aea2ca4325431d1139aa9aac8c4ab260ae3495463a26f0749cd74d52b47e7247cdd94935475394a5591488f9bb2922735475391b9292931d4e48a2731f3749cc1d2b44ca62e29cc746eca4c34f))))))
(br 100
(br 144
(br 143 (k 7 15 0x94abe595294d572aaa0a489054d94a6e95f61d3c30c94abca512e57a2e5bae6d22e4dd82abf3b089d7b8659d47cd85ca1a97276af21adf33f0e5a5a626d3d22453969ba5bd6355d87af8972ed831319e56d0733ebe6ea0b27) (br 131 (k 7 15 0x82a2f532756f3548ba6648d0557e9e27f4fb6ac6b90824ba0a434d54890d354aa494df29cbe434d233c9b414e613eab57d053e819aaca0b3d055790d4f54a1be9f96b5f415732717a19eaf2d4bd19e73a985098aaf27ca733d5627c314a155abccf4e89f37caf5c9ab130b35c917505425058b1d) (br 139 (k 6 11 0x12726ad0ae2a99aa5a43567f553054227a8927aa55c93f628c14ccbb1cccf37dbb131466f98a53ccf3055e2acc133c399bedd898cf938dd305864f56d4ed4f276a7d6d7325) (k 7 13 0xbec94246beaac351305ccecc31675c98b1d49e5612e93ae48f8985c98689a5cb4a2489986dd9285dc9d1386b7c538a7898c14149fa4713938afa4727868a751cada832792abc86a4ab70c54f4dd898af44cafaaaa0c9e4a2bd5749e1acf))))
(br 160
(k 7 15 0x2367d83c9c7131493cac13b53a2f2737d22dd1baa513b45cb737dba95b0c4dd5f9dc34869ba3750d619ac93857e4e7d53c93a93592960e12e81a1e6fb0c48a0e60c9e4a23696a4a9ececdf869e4958dd17557db48698a609bb5924a6921a57a467628457c34dda28c51c4a18e93f1574745d0f618c31be83b754aa323a62a7a142af1be9b1672730e4a30dba47493a6ca583a1adb)
(br 148
(br 130 (k 5 8 0x4f461b7430a4e5b9865a902b913d376c29b9832b) (br 109 (k 5 10 0x3151d18248cb3305868ec953749cdd091cf5534cd394de4f0d) (br 81 (k 5 9 0x52cf445e3e9bae42bc9ea463ec513748d22b88a745d37a88c360c950d0a76194add) (br 168 (k 0 0 0x0) (br 53 (k 5 10 0x40ae4c12c2608c1294c318291d3d3b8fa6f3d434dd) (br 158 (k 7 15 0x8fa5692a445791f5ca4e869bb71277610a58fa1a6eb0493ab22baa2c7d25435224091f49d0d376e230ca5609e42e4a5b085d295821713b49ec26089447d2b495222d31f434ddb886fcec6ec9ec2294af608cc4ecc30f31f4ad254886fcec6ec9ec22e525434ddb885d2958241029c7d2b4952249d0d376e24eec247d0d3758223e9ba1a95a446120461a763764f6118652b04f24f) (k 3 6 0x45d7261983252c30d)))))))
(br 168
(k 7 14 0x26e5092d4dec2b6c4c1beb989d5419f234b55589c953d125898b951d6461b6c9e8a1aac149b8afc1d3f4dcdf33c9691d9297626476ce496ea375b654d4f4ec9daa7713549bcd67a28a61c7d2d41d1d3760b49)
(br 172
(k 7 15 0x4950724e92c34dd10f33e4a9b899ae49ec960e37d1b4956b8683c9b7274b5ba164652e52537492c34820ba8e93d48c95434dcdd4351328d8493a0e869bb8113d9297262859c9ccf869ba1853d83dc4939374b51d838b24f51b32a1e5e53d929bac118a9e92d8691d0f26d947250c23297292c4c4f65a62c36c21f5612e5074345f572b0b16e339)
(br 164
(br 130 (k 5 11 0x2e4aea9e2bcbd389865cd84dd23a2dd373750744cafa794e999bea1) (br 109 (k 5 11 0x28eb2a6a4d97ab8c9c92abc4959e838916fc4c87b066fb0c8799f1d) (br 137 (k 6 13 0x10d33a62535a295f4b6e255d849f94abb9be5156154c654dc9d1a4ab6786983a4425c9f8394f8f9712f53b515bea126a9b9256788f435378fa0ec1) (k 7 15 0x752e44de3e99d94af91f3750d6096bb0886a5a6ea456915f8fa1a711bac1b8974d50a3c3c8fa56b0ae35f15f93cb4839ba86b04bb894d429d37a28df46d33496763054a244a15c92547cc1618c18ea8c30d2208fd7d373e926969aa914d67a12d489ab3d59f42515270ad9bf3d929bac3b8945595713083aa6b3d2949eb0d8279))))
(br 130 (k 6 13 0x2baa3c1cb350ab649e9ea19139bd8493a464ed278ba8a5cd5420489584b914a59a46a189cf42962e5560e2d2bfc5d0757e7b2b) (br 158 (k 5 10 0xc9d84b72bea129e93923898cf86a0e514b992dc45cb825b4b953d27295c150927d08a7a870389) (br 109 (k 4 8 0x43571224b0c9421adf1bd3727f175794aa1) (br 60 (k 3 4 0x5ca1a7117281) (k 7 15 0x9da050d495711074ed5e8e972a119162a1a4950db886120430c944ec36c212d2ad373ed856d4950d11741ed25dd355aeaa5ae6e91e4441d3f2962e434ea5957a558946f8a653a8c5a4b35791e2c31749d25538a7839736fa464150c4ca7a3a529865c492a1b610a54fe2e6f8a583a86266b)))))))))))
(br 96
(br 144 (k 6 12 0x8fc6c7f4cd3f31c2f56a509566ea0a918c71edbc559425b5594765a918c36ea0a972b294a46235ba82c9c829babb) (br 164 (k 6 12 0x6ba3ecf27cbd13392a7a4f6564f63f0f2ac2d62ecf63e86cb42346961956dd0d4b02ac984754693b49e5241c9dc354a137254ad078e9255ed0513) (br 148 (k 7 14 0x2668ba1ab947486c9c494dd4aa1a12f0f29caf45d4637565534879bb351446e9d67a2044ce1e8ba772550eb2c31ae5697286956a51615e63e2476728e1a28c9592891a1f1f28291c35259e85aa4725acb3c6b9274ae7ab08288f30f504bcad523928aca8a3ab5d276e92786b6c95830cb54a9133d8f89f2ad7230cab6ec1436d1d2264abd) (k 7 11 0x41c959873d3145ec950d0d7514af30cd2204a1234793e94a8eda436c754f4bd6b9254f50d6186d9468d21ac32acfa4354a284c54163aa9105b08699e98a102469e46906b28c792551b79186bc9664a30dbb59))))
(br 84 (br 92 (k 6 13 0x3554313644792546acf483c1489a7a82dc4969463c92a8285bcf49e92b25b8ca48992a9e8a32ad2d94d8494891ca51d2de4a4a6c248d6438a0a4167349) (br 184 (k 5 9 0x4f4ad315610c38796a645412449b5e647251415a64ad7081235ae38a3edd) (k 7 15 0x35ca52dcc324a49dbadb1868ea8c56c140c5c8a4b0f32afa418c8cf556435279185d57d2326e91b6c955a91a18186cf4db28c515179e95b1f96a44ac892c3f221e892a3f0f0f6fa2047d2951db487d3c91a27a51cdc8b92a618f251a3b2b4355627a51c3451c7e5a49c7d1b6aca9e93a948d6ed8435e924ad8a26e8bcae7a2d29ea5c6da7acf2d267acd23928d727b27515ba4ee1b41))) (br 148 (k 7 12 0x267611c4915442ad0f21e61c16c2354bd48aa235cdf48e432b1a69197a27a51c3c59a430548d866fa2e126d52956b1f1aa5293e9d96e61c34b4844a46ab24c9f4085ba669aa9f0f1473727c918c25b93f5134891a0586049c3d3740a8d7b25) (br 92 (br 144 (k 6 11 0x3545288fa4b17266935e93345daad317a2f4d553483cd51d40861af4d5476e23550d496b32d1795b60ea18d530e7a53cd595a1b232769694f4d5274ce0ea18b56853330e5705) (k 6 15 0x40af4c335449440a8ed32ad371516fc8d7a4b4a148cab52923619ab130d252a544dcc3435025854a6ad6445cb735dab3d29e1445ae849ea05420c25096941d0241eb31730ec241ee305)) (br 68 (k 5 9 0x692053555a948d0d244da696a46bd25b1d11d83a868f90305) (k 7 15 0x294838d252c4cd505929535355ae9d8d589da51d0696e4a0a5b896d57d5e55128365528d329e9da4b414b57a34d2d6a9078296b1454f504a09a54344e3b4917a1ab1314ad7475a620434af4a54351da0955315434f52b476465554950e0b39))))))))))
(br 131
(br 130
(br 108
(br 92 (k 6 9 0x1495649ea32474a7ce54950ac246582a52f245a2e999196093a9f07d644d747e7a8c88108431106c214b3952542b7) (br 140 (k 6 13 0x1428f9662cd1f9dadab18b72a4b3a7a94183459994591859a949f22e53b24b79dabc539394dd3b8ba67130a12ce7658e3e91c745c4459993326caf44d4f2709d46d275296ed7) (br 110 (k 5 8 0x35caf2a4a89024ad27a0a948fa7c408e254a82cf3049caa2a4a36c9) (br 80 (k 6 11 0xa52dc9ba369f144c93548f9279cd851d13b49d4a22ea7a5aa3a95819ea3b4121e53c43a9d418e92b43d5e6b8db3253389d249ca8355) (k 6 15 0xc10d26d9aa30aa228852ad361355026495214e29d76811841aeb3a9682c14a86aa54c92829d304cb3d1aa649c419281184712a67a4f582890d74768228aa2388511851349)))))
(br 92 (k 7 15 0x131284c908bdc5919c902aca323547b24f531469f989825954f2dc9f9084f96f3117a52a624fc853a127311f481304af44ccc9ea8ab08a5a774f1265ba77330a26aad66216e4f97b312853a13e6a93b998935acc5121474ecb73093b3109f98a26922d519609496494f1aab52a73345e431f2428b898a9290c7d4a243174f9172d592bb) (br 100 (k 7 15 0x5842a64ea94690a11c78237947815662693cf429542b88e2a8ab2dd0c1aa9425289cced59578a71be5aaec8db3c5098333898b32851f93c649da6e33e731d1812bd519dab24f4cf465511c4a18987d23ea18ed24153aaada6eccccf266b0a6b1f93a3b21) (br 84 (k 6 12 0x474af12aa519e559b63044a91331164a124f1f4d91f8e8cf47cbb2629d17e8952889b3cbb2246fa74a757c647d) (br 96 (k 7 13 0x9b95663de4a998e55da49d8a5998c7988db2967a26745267314f4723928ea256535aa9acb3d40835e2f4555742474a3191539997653899a2ecf13e8ea9cbb8cd6433cdb44ab219f535951d27cc72acdb8cd4449d9e8f839c9ca514eaf999175dc845648ea63195a469678a5474af5397741) (k 6 12 0x54e929ccc4d713999a3f2747445daa5b9454c47344caf2966621c9ea66a5474af53848d6a99a2e53b54ad24e8e9aebd1263a90244a963e15ea511653a7c52af57719))))))
(br 109
(br 108 (k 7 14 0x91d64575394252556d519db24848a732453acca99db541932384d3453a4b47063a9491356625c54d93a12314ad5b549464608a152937648a16acf491a4a84d6c95a5b519dd042771952a13170b38c8fa192a0905750cac2eb41050e3aa76b8a9a5c54dc8d25420875f94659902a1324a0902a9166c1928d5142528cf5b98f7951e6218e4e9029710253a8459b258b1d) (br 98 (br 96 (k 4 5 0x2a5171531d1a421cd72463275) (k 7 15 0x156ad8d7476822a2b28731d1445395675508439aeb7ab6a12457b1924298a768b8348a2a10a2388ba48d463a122bd4f683091be24495a1e8ca46b288dcf64f4154493ce676505254e48caaa9ca4a5067aa8cee122373b899192c2389423e9224668290d1c4668284de44fd56bea6ea9d6c08d9955c50d052b5594e2ad67518e88dc248da071d44e2ec9)) (br 103 (k 7 14 0x1354744d4bdbcaca9ea3b411135123aa0d242a4a545e8245d7a56c55b063b1922e8ec84a6a2e13b9eab6a9a093d295259a9258e9255ec2449486ab71924b094e5519da9aa38df4951b4248c93d375539da4b27a093d375254ed099a9138b95b144c15443069290a24714663ac9) (k 6 12 0x48c6428e3a89b243eaa414e59cec4ec4d929c9134e4a554a62276c954d4d22f5924e8bd045283e9429d64cd61214b3b8ccf4c1))))
(br 139
(br 106 (k 7 12 0x5c53d1134754e4753aa1276286268eb649da1a8e94526d1d35e335113d43459d2a5fd45b25dae444d1d8cb24475924ed454651d6cd0428aa0d2cbf44e322eccf3661a17e4aaed13232d95cc2429d33246268f9ae8ea125c88f9aeb95d99f21) (br 94 (k 7 14 0x102a08871e4a344cbf5092247cacced1364c6429499c4cbf4754223f1d29593390bb8ca3ec11132954264a3b211224de42a084e97733145b0b2290c7d4223264a3aa115250d05212458a28481485355055b0913a2c9124241fb23214cd8a3144858b19ad82867248ab2b0b145358b21a3834ca32fec3391425fc6484c863eb9) (br 100 (br 142 (k 7 14 0x2834756c50521a38a354d03ad961a8b142369fa96d933cc52af47a08a0d1e720af6c99f53a8c9444d8ace9135d5422c2c5a89395052d4dd5bbcc6422690a56c559ea2bc8a12fd194868eb9109b0b22466a6465395c90354ece54d7f1f) (br 137 (k 6 12 0x2e4d90699e8bf2c2cf9c93d8c9b24ccd922ddc538a3a66bb33ca79b8cf29d5658491485194e8bb2249d24d474cd729f16f15c9351d8a2bcdf40d9e2bdb35326e4653aa99b28d) (br 132 (k 7 12 0x95ce4a8ab33d534b8cd44f5333154248ae24dea2909a49d9216294b4ed9e59d554644ea8467a36c5999196c895a4ca32aeb784557ccc99b4e7a18aaacdc62df6a3412de2bab637d269993d8f8791ac86a8d21678a56cd4c37d2651aa691851956a9cf63646c9daee669f) (k 6 12 0xa9dbc47ea6d3146b3c0c9e94b4f5539c851b1463ca362a1b39ac95990ae45667a29cc529ebb14635b3c9fd6e82a89b22947959d599c939464a8d64a0d9c22cf55e4e55127d733b)))) (k 7 15 0x594cf84972608c5365211826cb3c285b2871ae35d9e93a0a041b25c98a87a5ab24252a142d92e57e908bf67c74475b24753560a428d03668290972b7408c144d354851a242b78ea7c255764e9521e48ec64ad0d7a0ae2a6cf46ed65b29089d5c8dd464952b447e129123f211765b95ad9232c11830d67a945398a5489aa3a11a52d051d8caa4476129148490b059e31572ab))))
(br 142
(br 103 (k 7 14 0x1468997f4717f1f1194dd4539a364c51931556c14845a8896154a388fa62a4a54c24a88a0af4b51a490a44a962860afd133e8e24851259cb347c8da6e7d1c69218a59cdcab2751f8cb241ab4b2fd138c8fa53c40cfaa3d066228246e62bf20c2768244aa2c93064ad9) (br 94 (k 7 12 0x40d4244a62909828726c848a7908b3a728744d3126289ae521a389109ea359c9fd2ca0a1253c850fadb1427cdfa38a31feb6bb171245312a496ae437d72c930696ba8b9275531724ec8cc71829f518b92a454ce4c94257f1f) (br 91 (k 6 14 0x84c7c23e87a5ab22857ed9484bb08db14bb1b2628dea79768fd2c47e9791438d9ba85ca1cab536b229ad929b1f5f8c52e5492ee42c9) (br 85 (k 4 9 0x50a3209fa5a1d6728c84a832144d8ac9) (br 82 (k 5 7 0x5c952bb2131f05da1e96aca26d90fa9091f3654254d3b1cc9d8c861224a8a752128572c9) (k 7 15 0x109a597f1f0876ca434728e6cace89cec2fd136ca3f2317ea68df62a3e141465134858a2bcbf37d762bdb24ae3e875368e151285215ca6e8da1c62a435f536460df8c85dd44a1ce9828711f2850e29cde2e526a328f751613050e3da8367153a8c4e76c923e1724eafc876c82e5192868e286f2b2aec9ca4284a82bc9535853ba8b14ac9254657e51b641f4a74397e51c7d929f))))))
(br 103
(br 145 (br 100 (k 6 14 0x243372742aab39673d3168237d3d2fe329c8b537e4286c9c556821674149e32167ad8bb9989db2d052786a4a2fd214954d9b8819ca6b0914142519868b38da6f3b127a98df9b95713) (k 7 13 0x156569212b53144a1aa513a32af44866286b543488ab293e6a8d544a0413aa526cafa097a6a9350c55197f4121ad584aa49395e548a20e28d348ea157794853d434234fa2c92a86aa42ca1a8fc6490d954a283314866a204655eb04244af2748ca0509a08bb28c469bb1b2049d5289112a3ca32a52a5aad9)) (k 3 4 0x895466309))
(br 145 (br 94 (k 5 11 0x1255545052184a4e9da26c529e52a4289a83470a14e9028daed1f1728f976d5) (br 91 (k 6 13 0x23e84ae43c97ed9484bb0919990e485393e96a2729bb1443a9e4fa1f3310ed92fd1f848871e67616a874245dc855e242c547d72c9) (br 85 (k 5 10 0x28683275450944d4764a74486122be76484a193a26c5) (br 100 (k 7 14 0xa9a6e8735492a665f8df2d533908df28c8148672b9028e1a6aabca5a0aa25c971436321e6733b2429c89da76821bebf175765052d4e479283216293d43539465b32717e57921284bc942b3d6c9b9726ad457615e54d64a8a8c7926e99c858a435256c899c3525173394ae3f090d55da8e1094fae4a6a74a6cdd8a495b313) (k 6 11 0x8fa6622d4f15e28a77336ccc45f899a546b262a2afdb35113b536624f722bcaab410ea5ca76afc64505b20d95793a952be6cafea217f314ee3e2fe670917321))))) (k 5 9 0x64571285514c493d042665dc4d9298ab25cc8509)))))))
(br 129
(br 92
(br 93 (k 5 8 0x1232fc25ca58ba46d51aa92a7c91946185232857e15e4fc64b4c4d254a62ec9) (br 98 (k 5 9 0x55c7440a3a5b93e55c5c464a38ba3a89af46fa6e86871244a1518f237d1789b24c1) (br 108 (k 6 12 0x123262bf94b0cab18650a9412298afcab295871d22e91a1e23a812856e2953e246713058655c1423ca150e2e87882b0c6153d331a682a47178f83ea4f1f9b855afe5689a1ad5) (br 78 (k 7 15 0x47e46a3af4b7186a51873516754d138f922b0942a3a929ab2444caf9894287848d35475865acc561284c98fc142f4c9295058ca262c3395463f17098aa248c8d1d619174757a23aa2925acd450d1125152791a45920a4c3d2798b0c64ad53382ca430d4a13f312dd612860b3d) (k 7 12 0x9497a44cbf8eb0c9f186b705197ec32d652d5123b397ec90b530e322467120652186b798c1448d4711f49653174157a45d05559515244ad22a8ca5aa17e82d0cb32a240ac6a2c952b129415254f84fec2a894b392c2a8a8b298b894d46471f24682a924952b94ccd9289)))))
(br 108
(br 142
(br 152 (k 5 8 0xb736c36cfa3898a69ca467a8e94aac4fd7e509ae69a471b) (br 98 (k 3 4 0x9f2ac89b6cb7) (br 146 (k 6 12 0x59a46146a2654642c85b995191652240a74645a148902c0a248c902047afd2230902651447da0aa4c10bf43ca7648ea4f9175596ea1) (br 80 (k 5 9 0x878bf2ad0e49d0f529ad48c64d71aea4c4c55a372b) (k 6 15 0x4ac6085ba94c12746a5c5113070a15d59666a0a9293d4c38b54abb68912eca92ac55b049a14f1111a4ed4491305122dc48a8288aa467a1e5bb24d532c647d)))))
(br 152 (k 6 11 0x4645d12a5595a3ea942fc8d14654cd586558ab49d3743d4a14ac35bc8c255298797e2272735d3f51d0f67862a1ec3558875642455abf3156f112220ea6194b2926e9394e43987118ca6a92a26db) (br 107 (k 6 12 0x47d194444692b5050f888dd9aa52c325227b298c919a0a6a888ad445bacf0a16088da5260a94a76793e4e966294c16188ca92a5234652328ba856f05) (br 137 (k 6 12 0x49d0f4dca8ab29a8a2c64dd315592b3254d5931717e87b5425e2e3057e8fa1e26b510c3613059f050dd2b62e2acd530d7e4cd1b17d8c95a6ea1b394d59f11) (br 97 (k 7 15 0x47c9ec8cb72fd4136d054d420b1f8c98a9ea4b1722eaaacf11067c64bf43e4622f199ca6a415358fa565053592d3c47cc54962e46d0f4ad0d88db42dca787a8e324d54d5058f8dd4450d4959f630a0c1447afd3d8c8db4f61a415474d63e27b0551d3595a4b27246324609033521e5f99f29928489032336c93c461b59) (k 7 15 0x20a888b78b8952b59e2463f192533d5249ba6a8da3e91b752b1054f63295886a3eb723e9f23ccf16e95a3ea5232a4a7ab3a6e8fa1e6636d23a7894a230d4ad1f3e8c916e3e93705091296329ab6d4e142479912553d488a14153d52c647d8ba4b27))))))
(br 100
(br 137
(k 7 14 0x2926eb3c33d4747e9224481629431d3544fccf6293f4cec247dba5464b172a238949509bb0506794a509831799860c5cbb23aafb3cdba8aca096c5c8757d9f51354db596a628aa8a3a9ca6f17a392737cbb27299b3e0b1924e9b9be374c18b89d4484164e9ba9e8e186df26e93a5a99c5d8a2a2999ab175d84e5ba62a748baad1b4359f11)
(br 142
(br 149 (k 4 10 0x1232de3e59a87191f48fa845ba4e5dc94c5) (br 143 (k 6 10 0x16330c60e329298a50a8c466963e94b525420c1a5ca64a871494e4a3929495098b672323e98250894a44a13064abf0a29872950d23183338c8226a3292869305) (k 7 14 0x6d89d2f4a35116194976812c2910899f966c10429f6524a4a7bc966a8977411298ba464ea6629d292523514e47bc97929f3a5d8a3415272ed6719055a9e325da84246522a655986db1b62ed64a32be32c5166a7a8e50a729395b57c94aa262cfcdf54d4f46d2792d2456cbb304a1a090536cbf0a76d97e911766917e829cc60a6c679765393ac2a963343)))
(br 97 (k 6 14 0x14f35936aa90553967191c47d435251be8ba8a274b38ca924665637e1a17f0d93ca44352794a2e9aa0b1f12b3c8ba519b63751f8b9194ae22c5) (br 147 (k 6 11 0x45c8c843ca61a92d642469d99a2e53917435256790d94a3ebf0a1b3ca1ca4c58c852b3cc551d2386a4adb04fa9c2feb6bb16652b3c59ca6329584d94b193763f05) (br 172 (br 134 (k 0 0 0x0) (k 5 15 0x12319505491f4282409ad4f67555414b38ca8694a92629334a64aaf)) (br 87 (br 177 (k 3 4 0x94c14db1566d94ebf) (br 182 (k 4 6 0x1175d51123ebf24a53b6c515234ae3305) (k 7 15 0x2567d1b6409aa911aaa51416656960e2e53ace23e94c5cab5f9254a5b6247193752b82d1460d674a54624b1747d292ad7e4950d4a5b63760b951052fcdb8c8bf8fa4a86e2c36cbf4163259d052fe3e95a1b81123525298fa56b384a63292a56a3ba9374a4871198fa6694c5cab5f88f94e67a53194ae0a4cc86b3db777))) (k 5 10 0x12250cb388a8229d0f47cb223ea72ed43194aca0b750d)))))))
(br 96
(br 98 (k 5 10 0x40b5d1d49d0f15a3495e9391b436228991b8eb3c9499e9f19eab) (br 93 (k 5 8 0x4f4a12b51b4a446636464ca22f1f4965227d1e86b3c4c51d82865496b2519194c626bd) (br 83 (k 7 13 0x2331723a9394f4951f475138baf44150f2857ab59229f11782aac45d1f949292a60a23c974151b2ae3ac323658517159415ae93a6329476322d4ab5851b8982d4bf98a4eb1a3b2923d1b8f9294764a5061acf) (br 143 (k 6 11 0x4154d4d51d20a91a3b1911d8cd4549125b188b1f5259895d30c7d93a3b2946c35e530d093a3a92ca59e91a2e08f6793f3111d67a464fca60a89) (br 103 (k 7 15 0x4a52744505252b7c3c4f52d4a5864fd0f9885f9577723c8d91e5920b619384c6966da4eaca7b291611653d93a63052528dc45ae159134952251f5316a4689a4c4874aca4ab8ec64464af91a2e46cab4ce3a21e8cb5caf1af3112b1d94c944ccc382a3a2630547632a48ab46e231324e2c3272d25fcc6522ee61ca68228eabcc42cc9e470d) (k 4 7 0x1196ba6250d498ea4adb09f6b9198ba4abd))))))
(br 80
(k 7 14 0x17e29cc544ca32fe3ab8a8291af4918bb29d6e4f9171028daec47a36a752823d4aa755c1482a8223cab8ea7a2a655c752362b6c44a0a4b9669189194b178fb545e9aa2bd454756e1ae52c5c9f2ac4168e8badc869badb22e2dcafa3d6c6d9bb515386ba4e879be53b6c9f2ac53a2eb7628bd0d782a4e8badd7711)
(br 140
(br 84 (br 142 (k 7 13 0x36cd541441666c1931bcacaada8e9d186578d72bca5a092328aabd85222449d504919c6e24cd6551e22274ab12b2998b3c6849d2dd0594957a2a9c6baec6a8c335546354b72eaea245314a9312dd7e524d55160b1f040a5cb520cab6d8db564ba2f4c32ad464aa26c5) (br 130 (k 6 11 0x29622a0d146796e53ca757cc42f59e8f93a4488b5e54f50517578cf53c9c6a9b655a6c4453167c4c88a629ea52539be8b851652a9cc63ec3) (br 136 (k 6 12 0xdb3545f8ba35a964aa2626caf25513a3a7412b45528ac966919392751d8649d1725d47898db28c4bc4dae57b3c36d3315ecf2989f2dc8d2f43e4c49113a652b6e2a70c32f52e30d6a418af55b14bb) (k 7 15 0x2457107b2958630c40c9c194f251a7ad72bc4f49548a62b8a959f2926222681294918baf45197e9e8529bb335955b51d3d4a46ea9cbb8bd045c4e2224654093d28c7f2ed59a0b545386935caf514a9cc43d94ec39491a4a54a6a89eb3d29a0b6c33d2224e4f76291948acca6e24a494b3cb736e6230ca7a6293893e2cdb4895ecf0af67936bba088b92e5f9b6c349c9b2957a093b3d172dd864dd05ab23)))) (k 7 14 0x15957d4b4faf4999270594a5acccd45c5aab17618952fd6e9d26222565615554b51d5a896c6c4e913452b2a5ca54a4749f2257a48d294c4619e4be94a9556b3c47494b0d4a5696a12aa52b56e4a5b6a71024f856944451a58620cd35e8db25c8326ea29868bd2d6ec5))
(br 136 (k 7 14 0x898b3490b2a71136185e4bd98a8a9d62559999e4529b65a90d4eca461a924f85a92f0d4ad6e5eb14988bc94add2b4f21e6863751b514aac4e9294b3c62a5287a6e1af292ec55b165633cbb13a5dab44e97695156c5898a71565fb3c5fadcd586aa4878a927ca53566e69a0a29333105a495a98b3cbb31551899ba48e5689) (br 134 (k 4 7 0x47c2fe624f47928cbfa0b3cd5) (br 149 (k 4 8 0x28e6fcc5253151d0ab48e628ea8e9bc14d5) (br 146 (k 6 11 0xa28c521e81acb0c245235059e579369b8c346db73104dcc56187abe4c57e585494c45922e7da0c742553d5059e5b93e5e9b68ba6ed7) (br 143 (k 6 15 0xbf34902cf19e6fa34a527c6189eb0e8b2319e8eadc62af40adaba8aa9a96c29369e9bec39890305354a2a3b17) (k 4 7 0x5297a6196f0f46c8b93f37))))))))))))
(br 111
(br 143
(br 103 (k 7 13 0x43c94a32b5232bd294dd1226284153a5394a895e8a52f491568bd2b5030950c4a6e2b4922b0891a4a725353b0794dc972d4dda5a47299893d2624c5471d2f5058c93743d234cc5ad2d6744c8cc1622a923254d77849534ed4394a6a4f5198286ea1b1356ca7ccd3b8889ed94572355391911545795b4298d689d8525297194163ac9) (br 97 (k 7 13 0x1090dd52d0f88d2488ca5210c588c644750d8c82feaf2394a6a4662e4a60a274811947d4344ea54c588aa48685ab154648c9710ea34e87b4d97e10286a5d4d4fc88c8d5228c414a38892240a744e95c6b1d55e4f4751c48892238a423ac354ac90a344e3a122a326d924a5351098ba94465312e94b1d23a1ec110c6a248b253a1a4c9358989671d0874f65621d1659c8cfeb9) (br 100 (br 139 (k 7 13 0xb9212529726917286aa713172446a73b17654cd39b109464d3771114a6a64513356eeecdaa662a265295344d72246adddd532a6938495c59d5e55489375255452189a768d1124e9224fd8a5449192a331d) (k 7 14 0x14b296a323a24f0551d3524f29476a69311d69a269984e9025cc4d632964ba8d334389b88f5334ca5a7a51a26a9a1cc6194b94dcde4a48ca2682c75273b07b2351d22682a7ac597286e1d0ed384fd535fa0a9ea2687bb88715c8ed2d0544eae20aaf4eca8ae51da39534fe6f23)) (br 94 (br 92 (k 4 6 0x98a728cc8d3b256448d64a53b17) (br 84 (k 4 6 0x11d2441e62e89a22d7262a5) (k 7 15 0x894748d464c504c60b3b44a4608754cc54767691a26223162f0914b5a62284919113294915dcf646c444b9266f12182a32879d9119a8a991b11a3891294515214e6c262c245dd3f84c662e263054951146646a1))) (k 5 11 0x149089a9b12bb90e8ba460f66ea25028ec24277299890224c9545e22a9)))))
(br 137
(br 158 (k 6 13 0xa512146490e2448d649ca42b8d362e54d3745e6a2ca44976b9515370e293a6f3917286a6f2191b24548a5465423744ccfa32a92a2a126ea335114e7113a53a859305) (br 103 (br 84 (k 6 12 0x584915249acc498a6a91c4488a0b1921288a1b652c2a4922476324650d88e5c4c48cc46de4451db0aa64461b8d272475058c9235950d88e0c48a6379262414c52d4c988a1b33) (k 7 15 0x9737452d84650d23ca041a56a32a46528896ea754521e6e8ad2958d60e0a11744af4c5bcacb092dea6a7682a6623c8116aa28d49d112411124d15e5397a5a9944693a598c8913e9234d48bdbc9ade5339289d2349326c4eabca3295ba25c3993a40abc57a8cbd09d88a3aa762a1ac9)) (br 93 (k 6 10 0x23ac945c8ca228e91d145abaee9bc8c24e46a694b1764d441776e94ac98bccc22f094648cb26a305) (br 83 (k 4 7 0x3251d0bd549929aa0a3250536e7733) (br 98 (br 153 (k 4 5 0x6d8c961c44649bb17139485931d) (k 7 15 0x9749ca9095c65214e52e2386b24d0e939659bb2448d315095264b6c6dd34848978ca424fd922f5b612ec9618a12a491c25214fecaa6c5c5989f54d652d4a9648b5254812a58612e7b15cb328c48a7cc35ec4421ec345c9f5c848572a2a6e6b0bd28ea25724d931d)) (k 5 10 0xa9619b6465491957b112224fa2e52a852127e528af2fca96eb24b922e6d864d152689))))))
(br 145
(br 139 (k 7 15 0x1294846793a62afa326520bec9192548eecf36d5e15ec90c593a850e2d52905fd155994956a92525654562b2586192cf1924e98ec584899a5244976c92ac2852162a52bd5cc64a28c919f098c973372b2a08b9948c984894b0e224f4bb528c9559b64259f0d17a6da7a316525dcac4a462a52c96189ed05399d9424a4ab30d7325) (k 5 10 0x11d252a8c34dd4ac67a0b312845ea3a4ad0d9499f0912b425865592964ae511))
(br 147 (br 139 (k 6 15 0x4e5214a4bb8dbb291a3d84d95e65d86a915eb9b2509679434ee7e286b9b24c36ec64d754c94a7a62976325566d99f0d15b629194e521678c99ec94504b946666ada8e9e9772b) (k 5 13 0x257110a5987114f59e5e867966a930db68ec6494c24376529aa228ea0ac919282a84b9)) (br 149 (k 6 10 0x36cc34ed3d1112e58636d7a12ec364b14a72125ca721bb092e4d72331d94945476661ecdb12e464f6c33758a17284a3ac91ed7717) (br 139 (br 134 (k 5 13 0x14a5cd1494c246295959d4356d53146c535e52324b999b0c94a66ab28a62864ca4c584b6ccf) (br 146 (k 6 11 0x9ececc347452d438e9af29544619ae9dce41934b50d8650d735463a6b9472ed3d9dc6461c84a127e8e9439493a5d93e55864a3ac54a586b9) (br 140 (k 7 15 0x1b6a9284b93267e474b944864b0cd76eccc619725a63a2f4dd6bca4a18c950d3b4467e6d93f4ed332667b6182a44baca8a488f6c30bdaca7664ae4af426b66eb14bb1112bc73246762969d92a912be3a13a4095694aa58626f4b4ee12cf) (k 4 5 0x4850519e42592324cfa1862b2586dd)))) (k 6 14 0xc34f64a869094353b6dca4619294d9ae84c6453d6361a124cd2d1f5439db246dcd46d8db2f4c38c8679871964a122f5af1d1af0528428662136cf13ebd3246797a64c74a3b0e326bc444498ab9)))))))
(br 109
(br 135
(br 108
(br 134 (k 5 8 0x4b44e9433b45c408a22e89d3a89f3149d64ca48ba34559662bcab1ecb34a942d5) (br 146 (k 5 7 0x1ed415095b350c161ab298a13290c5a0aa227541989822ad9545d431d) (k 7 13 0x12918a94a6aa4c24a4966aa98b3b26a84a932729294a2e2dca962b0c2cd5e4a5636191730e4e5061262c5998a6094b292a2d5276c78ec64505294d612938b355464b167635541277298cab33d14b8ea7695a4f370af30e2252a82a395d4f65222c6f4ccc38e9271bc88a527d2522bcb7295ab092ceab96e93b0c49cafafad6a6a533395cc46a86aa84ad9a935a38a1187193163a30d09919492860b13)))
(br 103
(br 136 (k 6 8 0xc55e456d843da3aa0cc498b135526f4906927d2264b7425cb79898b939372ae3a28a9b9833346dae2cd5f19) (br 100 (k 6 11 0x1491412bcc18ea4e84c944258a3593746d2959c640b39dd05494a54a25d5e48e4e2745aa06130d2768ead662a1a9293584a3313) (k 7 13 0x12522646e4b31434267411ee62a4a7a4c5ba2a4892bc6095f1d0f68eb5e4a25d27869232917a565895a90d2f62e18f998e29b9673ba09734cc5fd3799ae63d93ea92ce52283372669dca5453063b191254653d4484fca54d1bb054d66244d19434e213f311c519434f2a0931434a5415412f5024649aa47133752309)))
(br 98
(br 100 (k 6 12 0x4da2644e3a61a5c61a4e449238ea26570c3187193750d44d2e5f07d26cc34ba266721261a3a899bc4249b4752e7709b15c9d93ac34b9498e9fc549562447d225669f) (k 7 14 0x4d9ae6192259c75172628e967410ab1bc9b989126e8498de5eb0d1d4b8dd1025ea3a973f91d478dd4fca45949f4897a44923508a4a32bda0850c963b09048a7d1d9488eca69235c9b8ca9a11e4ba6d271069996a50946d71231da0b04514ab99a52109adaa3412677721293d944b95240b0e5620529225ba2e699946d73749f9b89f26694cc5271231d0aea0a3ad70d240b0e3311))
(br 78 (k 7 15 0x4151d5055124e8db224f549293414ed234d65649d3548e26534a15052386a4a21b4b5bea30920aa0a6a99aa3312626ea4a1055a54198cac5e902a08cb2513eb2ac2dd54a1a1af314352210244c949192e40a830d37593290dd4a6565352931c94b766311) (br 148 (br 63 (k 5 9 0x86aae972fc8f51d27152489366a97a51b5c4b87b6b9ba1a47b95a4a89) (br 58 (k 5 9 0x6e8af44b044749f449aa5ec2432a4a4a93e4746b922d51ec9f49512a91865f95ec9) (br 53 (k 5 10 0xc32a48144509244c921213e4895ea9324c18c9376ea4a89) (br 48 (k 6 11 0x434dd4949291e4faa460c64a6a051142484a1a9121a5f93e47b245492b60a126484faa4c930632425ba4264a89) (br 43 (k 5 10 0x20dae4b91ea9445090a347a1ac9137495022a49f98aa28ca22465256099289) (k 7 14 0x4245a8a63ea12929094941bc7a2f5b27c4c5099589f6ea4b332326ed1c0f2c722c4f1869749d82354bd8483792e41b5c6bacca3a3c9f54886a5c9f22eaba3d929317a6a8c72fc9f2ca8e8f64fa25824288935498af61225c9f22592430c9219651ed1d356b63752599a8e09e30d2e93b0509119494dd6b9664793ea92129da3a93b25264d)))))) (k 5 12 0x1dc61c5c599ba84a622ad5b534b3524dd1ab2b88982d72ee2bb06c78c9444c18ba8ebf24e9f))))))
(br 137
(br 103
(br 141 (k 6 14 0x524c14853d4b8ff4f35c53abb3713d939ae9bcd4909b29ad1c60c1499952bb8751245f122b68ceca4dcae4cd3f1112a98a4b1d) (br 75 (br 147 (k 6 13 0x9aa468bdbca4a1b652473d51ca293a86886434679312345edeb2a7ba920a8ba6a6cacaa38745396a4d6123043b7d12354ede08311364adb2d9d25) (k 7 13 0x4ecfc8ba124853122ec1424b2a3a9dc467e7303370dbbb993736f45c192345f16a996c5bd6551c98a3b5159c9ac967fab0a3acb3f39b879f0ab16f8ba9e5384c8ba3a7313a439fe4c60d530cbabf8b11aa61996e7e1561a48d1ed1d09cff278722e11e4ec5c7d26e4093ab529e7f7b)) (br 87 (k 6 11 0xa9b254f4dc495932353446a9ab28f7171ba4f4dd495933523284952989830524e1ed0dc48ad244a9b293f1123298a4b1d) (k 7 15 0x5f90d5591f1721cd757c82d1d4f2233726f1d05ab5e7e7f08fa39ae3f846922ab1ec8f8b99c39aca35cb293eab515379a925a9905a6905a395f2fcab166559ce2208d559263d9ce2e4250514e4fc45172da464448d2f553535474d44d4d984c8cff27))))
(br 98 (k 6 12 0x45d234244cd516ba2e1566929c5727c6ec24c13658f1128e6c9824cd374b5ae4b48b55d338bc744ba669393ec9) (br 108 (br 99 (k 5 10 0x468a2409236aa0aa115653a0a9d14255b049f91948d052ad5e25d1ea50a71f51a3494aad) (br 139 (k 6 15 0x4e448d3a55a6e970b621af66721a4fc86c8f264fc67bddbc56897295234fc561baf621843278435eccf5712e2b4ee439564994e5fc9c4fcc157ccc26f6949cc15791e5fa66732668b) (k 6 11 0x1194dd5351c28566bb9830513d4d58684c8c6092e918b7a669ea8f3148e4e2b52513798a3256c455351c9b90a99a364bc749b8ce4bc8e7ebf))) (k 7 15 0x13f8ea0b1920aa926e8bb242e3174154d4d54e5488b953054ecaacd61249c934fd234ec5392717649833d1638c9923267b51050993059385fc452151d1d9b83db26c2abc7721c8f5dca54fe2e6b91d25ad720b371925dd4d88a8e9ac9c2bb3f26b4d5794d45c5d4e17e4fc9c575273057f171163f88e37a5a55b5d2733))))
(br 145
(k 7 15 0x212d9316326ec9c2d4530a94893e4ba2ca0a9693a66a2a963215350e4e9bc66628e85ba4f1984a1a92b3c8ea12c725244a7290942608d50d629509245424fe86d9127424c34b85ec9d0963b14a1af22bd562be524cd1ecf8c9452de99b64c54ee6e4a42848d49c975797e37b64c5276b6ab293a126cb3e1a28a61a13292de31e96abb641bd3b4b98ec59589498eaf1b260b0e4b17)
(br 147
(br 141 (k 7 13 0x2bf11534c92f5174748ca1a9b8a1aa719436cacf16e5f8c34253b8ca6e9891786a4a14f1945d0db7b64464d74ae0a286cf9d89330e2f3d24a6ba568690d6c8a1ac7058cd1c54912608a198a6bd055d0cf2fcb748ad4a730e32152609b31915261b766329) (k 7 13 0x949563998f1935d0d1ae9ea1b3b17eb7cac639ae4f5293657e2b7194967e106538ab4b864ca54545c65254359e56c0f6972fe7aada9d293642ac86cf57d0c4e521464a99e9821ab191f52517e5bc35b235cdd94892cfd8ac30e645895a32869cd7eb7895a1a9d3644aebea75788c97e57d0d674359f33))
(br 149
(br 139 (k 7 15 0x23b8f67c6f0d9c191d30eb65389311ec31bd8b4f2875f4bd2c24c8363dbc1b253847a5cc162d3d9f1bc6bd7e9635d3b1bedea323a6b8d93161288c6c51e86b988f618b633a37570d763cb747909af884a3a735fccc948d95194e25d861296e91309364c33049cabab7d151d99861ccf0e638c34ceaeaf) (k 5 11 0x252a6a3aa09b29ea8e63cfd3729e9fa8e51d4e53d3711f291831d628a12a53ad7))
(br 139
(br 146 (k 6 12 0x13f1b2a88c94de522e639a5ca355cc74d85f947a7a4ca3147a343c74648971447b2dcbf54982c30c560942d714128e86398d9305869d98eaf) (br 134 (k 6 12 0x2bc2733350d5e3054b450bf5ee865195e6388552d6f99a3632673090d957afe15e4d9825291ac93659f3b182aca7294a12d7) (br 140 (br 99 (k 4 7 0x4754288b14c128662ca450d734ed4a57a12d9) (br 87 (k 5 9 0x94d0c7330d3b06ea0aa94e54e575396c95567ccc9d89ba9cd933e676f) (br 153 (k 5 8 0xb56ba129db3ca71265b86ba3d55679b2731454a537678d7af97e8b) (k 7 15 0x26f9f6dd8719e8323a848c533d069710629dcc4749b35e525591e930bf6c87b3748f62b0ca19865b11e25d9e67286b988729526315455548f35449d0d869dcfc6b8d74fd9e425b29d9cc5399e51c4a67ea71ae84b3c53d7e961bccfb589fc7462b0d09ad93f9da8c498a5b5d476f)))) (k 6 11 0xa12a4c11829eca4a1945998af159414b7a974199c25390c364c8484ac238a82909862bcc35654564ca462b067add))))
(br 107 (k 7 15 0x1112f51d14f4fd058c85a965a0af3372cacbaf34f88a12cf054d3b8ca5b4f59d0d4de228ea6b330d58ca1282cf46094f3068227e1a4a598aa511305ba2ad414264a26625d9e538539876152cdd9faa42a6a9a7dbc4fd1262adec18cca486a322ad4b23255c965347) (k 6 14 0x25299a7aa3c9494a8e84c648ecdc137a1a6659ced058c8888b794a6f19989372061a9294f25288cc45ea6b2504b94e5bd3d5f9dc650d84860b24d94263acf1b28ea12c7))))))))
(br 107
(br 137
(br 130 (k 7 14 0x1392ec539265dc6446d1749d65678cf2f54524d1750d278f8b59e9430904fa9c67a7652ad4c39889f30c93a36cf2ee32c10afb0c9f2be6250861cc63e29576b9126539532351d8b89d618dd205812755128511559111029d3059ed9) (br 106 (k 6 11 0x266a11429999e5dc742d52d4659e5d85596aaaa5aa750a3f11117465432123e8b976b926a8fa2309) (br 103 (k 6 11 0x71544914d4c153521424bd0c325e3246c97968a9294488b46f4d509558b2b128c9a44b95e5d9ec96b0d6a2b4315863d93e9111b52b65bb11147b0a624c5256c8d988a4225d831d) (k 7 14 0x2ec92a3eb9484c11722e6428c94a2ed1f60c5c465464597a314a747d2113f8ca628fa1e2055646b648f96ac18eb0c09f4754f192335f2ad3734e8e628ab314bb156939988b9172ecc556a84d32d63e314559278cb64a747d8711))))
(br 141
(br 139 (k 6 14 0x5049128521305094144d51d35612446b2212cf296822864228290b3cbd6097227c529bab71bacf6ccdc6e98230652254a34162284cac609b25ca130d1ba60972508dd4d51d1b4c1564cf6ca4325) (k 6 15 0x50b64b982adcd52f436567566222e60a8eb0c68d5b5cd63187574cc61d2c99e9cb1aaf9b296aca7b3b9484fc8bc1a8c2b6628cd6622495093663a3060acf))
(br 143
(br 139 (br 97 (k 5 13 0x52d5f8c96a82a8c0dd11c872dc3f9f14a4fa5827d2cb6af93948511c39468b) (br 103 (k 5 10 0x1212126089554ad44a9bc52d16792526c92a8d222dd29690cb4a595f05) (br 106 (k 3 6 0x18d6aa32bcc7232bb) (k 6 15 0x2856140b434514260d445c983214444a51da59294d67a425292e64234e0ab71722ed52508ba608a1a66d34dd3b2d519444b2a7ea6c24c190824e96c722cbb43921ba860c6511424b95bcc734e0abd)))) (k 7 14 0x2dd3b0c32ce962134b51a7acf1865b99e30cb733d2a33d471d4d4989826a895ca40b54ecad4b98982b942586172c36c8989026cae4a1143095b8c167c1436533618d96796e30ccf3660a2669da0acf1295498282b0d4711))
(br 147
(br 139 (br 149 (k 4 5 0x36484d2c30db25dc149c9ab3d) (br 146 (k 3 4 0x50d1d4d4bd) (br 134 (k 3 6 0xdd30652529ab4b) (br 140 (br 130 (k 3 4 0x30d4354d3b) (br 144 (k 2 3 0x9faf4d5) (k 6 15 0x5e6a643e6633d3f27d0fb99534ccc33572e5cd8b5e482594a719f3327971304652e9295969f4b19e6ea7e6ad0c4fe973b05498329314f3750c3949ab3d))) (k 4 5 0x33cb730c6ca433b1023654b33))))) (k 6 10 0xd513b4ae226aa3a9514b678cf53d49618cf9d89ba866cced2b59e2279059b3d3b30e533d1376ca52305113659f05))
(br 149
(br 139 (k 6 11 0x15e5c982d928260cf4bb0f6364a96e94ab71122754a4a4755049d29ca1a6b544f5053161e30546304dd99b0c2da848bb5f5bd4fa58be87a0abd) (k 6 15 0x9e9128c8ab4cc935cca4314d96197a5bacf1104c58684a74891866a9c4815ca825390950a2230ca72f48960850972b70a1529125caac889825cb0db305))
(br 139
(br 146
(k 6 11 0x3745cb4c51ade50cc13761ec3182bd141a58811d535475b29ca761295051da5a86a94f63228d3b60a42cf)
(br 134 (k 5 10 0x16ead9ba9998329182a544488a5284919365114a582cf12929d4b54972d5) (br 140 (br 153 (k 6 15 0xdd2821baa9244b9306b233ca1224dd304e622273356ea152489b2cf374c116e6add516699e427e9660a7e8716d4ed1d4249ba874b1099bb46a193b59679aaa32826e982529ab21186284c1a09ab3d) (br 161 (k 5 11 0x186a30d531d3f34e5251a734b0d594cf5211514dd214f696579a705) (br 157 (k 5 6 0x31457aec5498290b3ca58dd3060ad91866aa0b3d) (br 165 (br 105 (k 3 4 0x4fcbd37505) (k 6 15 0x9bb3d4f30667a0c6791eafd4c33b0e9331d3f1824799ea7926bb27a49c3c4151d679aaa329e2b252926a3b3d73243af23d8f57d4f45a7e27a51ca61ec3)) (k 2 3 0x11128d05))))) (k 7 15 0x9a98290a044b5396ca942ddb2549832910f6ca529ca4284b0d0515633d0f2ecc741862b3c67aac50b554627c8d4745a91a629baaaa7acf18a5caf45ca22d5998cf18f3f16e6a90967ccea64851119e6aa8d539d8bb0a12b5b24747b5cadda73719e82860c842a622609b290b3d053566f43))))
(br 130 (k 5 11 0x61ae4c1444d398ca42e4d394c752d16e67cdd43) (br 136 (k 5 10 0x44cc49fa6eaa8c3a7a929516f5259e61d9c67986a30a330eceacd0c4cd9e33d464c53b28e8719) (k 7 15 0x226629e899a4e1a27a51aa454a7f33226324de124dd1928caecf42b459ab6b9aa6622a66e18659aa4bd928ad1862cd46a98c8a330c936093149537354bd84d2ca4a7eb3a6e868d1ade9d966a9305461aaa957d3b3052b3367ca459a7e98b06928c1678a92e5aa30c49652cf4a8c315260b3d471d)))))))))
(br 135
(br 103
(br 96
(k 7 14 0x8ea673709ed2d864f6472925282c6c2f53b4d93350e4e2628fca54a179a589fd2e3e1c67699ca58657943164c58b9292ae3b192523a97a9a8bf2563a4a5192522b6466b4f4956195e93c9498862aad1b8ea47131926ca4e17e3cd0551364c9919275d53d2bcc34ee530d)
(br 108 (k 7 15 0x4a537525432926ea4e48e124f6768ec7c46d3348d7e569234aa7a12a9d46c2cea5aea7b2923488cd48dc8dbb311272629b0d6c3a58a0d2e7630f065067a505433552730d7e50e2e848a1afe3b19192282a8a631d0d26eca48ea12c95f95a9e92b25133949aa64c34496464c519263255463a4f4953760b13) (br 100 (k 7 14 0x4ed1b47c93a768ed246ed0c1371f518f2c52ba5aa2e84aa2a4cf54128684822d231d26caf4254628d3b4a6b249d095fa7b192469a9612fd511435fd0448a82a38e95e93c949d95e93933848accee5227a5fd06470d11931471605518ea4713) (br 136 (br 110 (k 4 10 0x31409f5f92b3147ca34e89f9ba3691) (br 132 (k 5 9 0xa691ba4af2b6ac2aaa2414ac227d1248ab444922c5) (br 152 (k 6 14 0x2d5552968291b48d7ea9095a5ab2245460ab9992651a449b30d1b50d7e30c9b175516521c93a3aa44f21e4a3255020de5a94e910a69b2bd1319) (k 7 15 0x2a489a2a528dd248124e9dab454b14244a50b52b5224d94a95a5859a56b2564b31569151945287274757e5645aa444a922a51529b3c87928c954082fd23274749b2bd13192323e95a4664e579752a55952e764663b37)))) (br 140 (k 7 11 0x2b25e892b0c9b294afa0aa422638d846a9569bcc4a59465fd05531d14a2fca08694c5419baa42256554aac9d8ea444cc1c4b335b0c9ba59455649b3c9455659f6454630caf49d592833b9e8a5b0c5166286ccd7f29) (k 7 15 0x375252267124a811254365210329b0840ca6e221b29252a1dc4e24a43752594a6b61a4aa49197e6aa522be4aa1d049194d4ed2389a4a26e55a4705355414ec356df352c65994791ab68da762eeab9a47b27c8d294af6e8a32544da3abf9293d4cd3b86ca5533129691a7616a4aa8331514515615069699c74af9289eca51d23b2544cdd45e1291))))))
(k 7 14 0xd92e44c51222695226a56c85797e84a3a89b663244d195092324628a2ebf126b72bd72d508eadd7eb395651c4447d7e2e49151a26bd14a5a9aa5e840a82a523a9d6ca222c31f2668fcc5135cc1427692a5635ca45bc5c57c8e7a27c4eabca751923899132e60ac9))
(k 7 12 0xaea386f8fa665dc5c45d1d8fafc8fa76364bb22290c7e2e1422d67ea6c5d4e22ed922e3acf5471bc8763b5445cd5508a18c917356129f0b96286ca12c76aaac040a36a54f97b098fa22638a52adb3051054fa8e91857a943548d53cfc55c8c771129f88957a46870d22ecd947e3a46a5c5d97a5590d4653a4dc492049d266ab4358a53a7e2ec9))))))))
  · exact (br 133
(br 136
(br 110 (k 6 14 0x2b58e948a126c8f31c9f2b4b308b56942bb9b8c72ccbb8689f2ccbb2b626db24297929958914ae92a190f8fab22ee26c324e5d86d977332ce6e2a659cde9224fa95b58195a3eb7) (br 134 (k 5 11 0x14f2f253986999072d0a996d041a491604a5a6a92a8a5aae97952682b5) (br 164 (k 6 12 0x1b67f98ec8cad434bd6756455d1b43ed65694e14b795a98340d5324f752eabbd652fa788323481a4eb5226a199cdd5d15a254ad12e5ab165741) (k 5 15 0x43ca100fa56b6c95bc912ceb22b51b65b92aa14be6e89a3ec5))))
(br 144
(k 7 14 0x3aa8626d24c54f45ec9499ac62b51b496de4cd1f1671349696524892e576226b6ab37965495a7a6797b4127a86b0d254bcb45097a19e3a9126913489a4aa114a6a9671f2f69657d7b58c4f2c6418fec98db30ce76f11f3fcceb78b35bd8e2f444b1d1b17b6f398999cc324352527d2c4a5b66a99e1d5869297a9796ad4569324a44d50d0722573050b736d599489347cdb40a0add)
(br 108
(k 6 11 0x10d19e529865ea5c5698b4117259897adcbd33e4a95a3f0f129599fe5c95a20e43e9643a5e990d21a4f240a6c97a7d6edd25e208a53c92a89a84256a5a0883addba4a57305)
(br 137
(k 0 0 0x0)
(br 164
(br 160 (k 7 14 0x10d4dc3767a92a1a2866a2550d468c52542a67a4ab76528eadc50a1a435fea50fab28a1534954c862a1a692ea6a284b5528a12963a1855f21d712e379534995951adb1614f4ad92a8616edb4f52f95a1ac30b5928b58391b4ce6e87b3c2855abd) (br 110 (br 109 (k 4 8 0x1522a4933e8ea691740faa934a6545) (br 97 (k 2 3 0x49a648d) (k 5 15 0x17532368fa468c29b2ecd24ce5a599268fa56b7))) (br 150 (k 4 6 0x12f2d699cdd4321f3d2d6bc90f9ea5f1f) (k 7 15 0xbd14e5edf45115a2963e2961a4d4db27c9e972a521a4aadccf2b4bd9b8449a475294bdbe8c540c6d9669da07372f52bb98bd52ebeb5132174895aa342f666b5a9e2b56117a6dacf4f9292f958b59e892a9f4b4f63f0f))))
(br 168 (k 6 10 0x14b4f50d4141f49512aa192a1a40dba9924a9e9bb590b4b730f504b5928a592b2d36e1a47dba3760b29) (br 172 (k 6 15 0xc394cb5031796a48916eb99e8b4cf70a568af40d3bb08b56292d6e8af40d1da0cdc4ce526ed0c4f4b2b089695e8d40c99bc8a7c3c27cb59db7653251bb07) (br 148 (br 110 (k 6 12 0x9f16e6909ea5e9d936b734a6427a43536691d56f2d11f4f56e4f92a97a4c8f8935bc149790e4ab06b3bfc3e93d5165adb) (br 130 (k 5 7 0xa56052b29ea1a6ec2ae4bcac254d2b53ca7cdd723549f36d133d) (br 135 (k 5 8 0xb099ec522ea094f9bcf45e4c353e7b1f161a59b697a7a47e9e4f56b25) (k 7 15 0x12f17a791448197b691b66797b7d18a254bc9125ccdd2b9e93747caf4ed714f61a0bd1d4e35d5e4b94f5719295724a9d97b4bb493327a9297b4bafad42552f9b95ab0a345e85eaf2d4c950d4f56b4121a6da5e49d3b58d459ea864f49ead52f8f89b92b0d4bd1b2d)))) (k 7 13 0x125284c5434374b540cf50512dbc85ede64a9e98a2f28d2061a4750dcc9e4434f3890ea254c21f49526e6393e6da867a24c690faa16e86da3aa13fd3b24ccf6290324caf86a641bb790fab2d851a3a86e9f50213e8d5097a4353d2f45a143253750d13240cf4d252a3aa9)))))))))
(br 137
(br 108 (k 6 12 0x4445c9430511d96a328797e82b3cb31ba82a324151d4474e464dd2346241511c88445ba82a32a3232a7232a511982a22b3bd8dd2ec8d20ca786b0c29ca52ce32466629289743d5abd) (br 140 (br 98 (k 3 3 0x1b71d2665159f11) (br 158 (k 4 5 0x2b2d5294354c35399f05) (k 7 15 0x8892e9328c4996ad530c2f62e97a3a634dd889175e46129c998294a6a986bb22282b065bc4320b4b20b612c383d0836d6a539218ba4b6f125b7894388b2568e46a9871a16a8b9648ed854b44911416f245d2f41511476a2cf0a2a6ebd2962e45daa3565e1aa9328cb330cdb4dc61aec6d9769db3e3a33c619ab8d1aa9798659127773762333))) (br 144 (k 6 11 0x88de49eb0d251494dd7a5288ba4abb315b624daaa104b949a5a8d2724edb6794e62ad46d94a47d172d5aa2928fad59e92afcdd) (br 164 (k 5 7 0x2f4c318adb14e929871d354a898a5ad339b95d2d5335fc453d) (br 136 (k 6 13 0xbb1871f33c9aaa2ad0bcc14a14b54eae8cf47d6a6185e54246cb4b54de67311332a57e29d6a56d3396c348f976dd1262b6b545c992a49b9ba5accdb62fc4c9128fad59ec5) (k 7 14 0x2d4d528cc3186a3844c14a153a4abb0c37f8b55e8bc9e453ae489828c32d5ab1f2f2ae96a17705619b73d0831e60a312bc857a2495ac8f2a31123cb6d6a5d856d64a961a4acf050af57129452cbb4497254b6ad57f94753575112a9664c6d64b9173518eccc6d99ec5))))))
(br 129
(br 98
(k 7 13 0x2b2938bf27dff29051c651f41d4d3fd6f1d17e5185a906a35645092a28a2ebf5bc4486a6e9692e8793143d2d41e3a13eb53750213f3720d494945117422854ca48f2dc763243c4dc4594a2f194c9292ca2b94fa98f6253334fcdc94a5b0d1199990f94cc622db0a5a5b2943cd243cea43d0208340ca5798c9194c90f46622cf)
(br 148
(br 68 (k 7 14 0x9321f3b0bf86a625fd4929e32cf26653a7c8ca3eae96a4653167c748cab6a1a7a9bc5c98a6a4dd434ad5b255496ac449eac28c96a08a40a9d9f05292868974153eff0a6ac2b51e56986a86436929e93743d339887113d9919491264832b248a6337267498c9375749982b6c9b8bca9cb582931564ac92298cdc2683a32a9e324dc29f0a1a8cb19b095abd) (br 93 (k 5 10 0x20a3fcdb4ad7e2e4bba70bfa929b94e7d8c91938973650a38ca5a468cf444d536d7f0d) (br 108 (k 5 12 0x5d4356519e8897a2f4ba35917445469ec642b633414dc27dfe888b72b59ebf2329e92b05) (br 103 (k 7 12 0x5244aafea495b3d11f4460a4cd7ea0a1e43d5b312361ac8b4ed1b0fa2688d27cca83d18a5a0a8da7aa72b76a14e5b276c7ab4269148d9b636e3a9d9c6fe21c71134ada4c64264eeb08a656a7a55e3247d1d57d195f84697a4cad61f2515b9e92d4a8ff47d46cf93349c6f585b6263192d56957eea36d7f0d) (k 7 15 0x829068ba944ca228e9fe2560ab712e82b0c1963226a4a25d5abd2568f85e946712e4953c8bd418a0b551136cff2f4ad4b8954695950d3d2971f9689f494db22298adcaeb557e56d79584ad2e49582a4c5e9fe415862568fb544f93292bfc8ca4adb08d8c88d82a1e37b0c92a5abd499ac829fe5e94907525232929f44fa552675)))))
(br 108
(k 6 11 0x2e51921b114744351b47d1d4f94aff23e436228ba3a11a529731d147118cb0c4757e4451d8cb3c47632acaf44f66ea8a1e93a224f55114a9ecde32466568e919535354763f05)
(br 143 (k 6 12 0x4d43c9129b973052a254c6944902225731d13f2bea3a6e8baa73d54531829053557a204b90bf416a2a4b563b19) (br 103 (k 7 14 0x11d1492671a26742bcaa29ec9456e361132d0e226d063a93a0a2768ea4aff87cc4a0c3492941264bd4963632a1a585538b9276a9472ca9ec9e0a282afaca712259962c995f429f410e4e353266d58ec643fc814a9128d89fa7693b551b8c86dc651b555274b49fafe1b11) (br 83 (k 6 11 0xc32dcff20a8ea2e7f88295e8ba3b1926e7fcc57a61d1c2dd6b4ee22618a35654b7f9198bccc2de82465514c60b3d) (br 68 (k 5 10 0x23a88a2e44451dab1d5d97a5460b190bb27e234904655549b6cbd99cc53d) (br 158 (k 5 9 0x21a9aaee82db0dba09ab170a52e4dd8caa30552531) (br 93 (br 140 (k 5 15 0x45d11286a9a8283a768ea4a9889b90e8d37666a3b6c475b6619aca791ea326e98a8e47c14bf) (k 5 8 0x12d1076d91151a84889aabf3750512e36ca3509ba5fa0b31)) (k 5 10 0x12b98bfd3549d252631d0dd4b55398a1b1105e9c4872ce3a1077921cb388c645c9ff17))))))))))
(br 109
(br 131
(k 7 15 0x50d21525574c4a7d0452696a190d9db0ebdaaf51143a3de454682a79328bdbc4bd3b46e3293a436524a4950da0d6c86a6228d6a4361e26a8ed057e82a4223d3b4355346e32cf25e9a9198286aa1b41485315dcf498a1e8c849a06822768c8a92ed26255434148532c5)
(br 135
(br 98 (k 6 12 0x52ca9439263a89149c955b92f1526924d332915a49a4e548a31dc932853341126812525093398931a4a4a8cc7499b22a497328c35d4d339b9196e86328d3324c49a5ca949e5656d334a66311) (br 103 (br 134 (k 3 5 0x615345ae768da5d27) (k 6 15 0x4dd53408ca297379494b8dc6450529476336156c8cd54950ad256528d9ff491298ccf451926a08c8912a952d2799cc44b4bd5ab2325)) (br 158 (k 5 9 0x15ebc8d5a7a2e14647aaf4f15a4ad05174952729) (br 168 (k 5 9 0x4bd3d0d5944ba2e8914f45d136f4cc4ecbd105464dd4ce6292a4e534b) (br 148 (k 7 15 0x86a635b0de4594f52d6a8b90c54ccc34aa682906354bf2bcbd294ad4b919495524664e9324e5495b435254995c4b966569522b57a102ad2f4a90e25692aa5499844d96657952106a95bc972b698c9d266b26226ea4c649516b3137512929d422662a49493746ea263286a4a7f) (k 5 8 0x69989ba8ca4aa92326ea569aa4a98d2c86af327))))))
(br 127 (k 7 14 0x22e54a4add2fc436224de76a497a37505498d64c4ea3fa4b2925a11aad2a4a55f91122290a37314954282aec4b53b26f115a899c452546d172a5ba1d499977115f888a628da2e929a45aa2e929d44ae228ba4a90a6542c510d4b8ad26ca55f896aca88a8cbf5aa0acf) (br 141 (k 7 13 0xa49498897b1941454b745face8c8bf9ba2e9789922561565494c49da0b199e9415654927719a390520b3b4b5110838ca0abd94aec4198e4b96a4f8a2d05420a96ea5b29565313489da3296ca4ea4a5254c49b9763a12e6e9dc69409172865f9073743443b071916f3997654ccd2988b144de86a994649d4b25cb722296a8d6a468bd29292ca43792f118c85b0e677053b9a87115fa0acf) (br 148 (k 5 9 0xdd494112996ea3250d6aaf16a8cc442fd3386a7a376332d1252b632bd) (k 6 15 0x464929aa2869ea673727a83494dd8caec868bd0bd9bac2a29ab651ab3b4b50d5dd044dd0d26719375771105bcbb576673720d4b4ee324aa7a928bf4661acf099a08498ee50d063249ca988a3ac5))))))
(br 97
(br 127 (k 7 13 0x94a3a8ba1b4b5652f49498a4a8688f97b2195a5c8694b9990d678952e50d6cc3c86a4a52c9787a2e22e9316d115392f12b46e534b8f84d6962d8df1b43d1725ea5c7c4693288c35b2dd15a23f29565724a511252a8c7dba0b98fa532b98c148da66678eab5) (br 141 (k 6 10 0x6cb75052d492a7a04b9fe523ac163e152a7999314950d25f19679594148ed2c5397a59972529053fdbdb30f) (br 143 (k 6 11 0x29652d3d485063291b19222dd22295c144fd331ccfeb513d52ccf9483ea925cced432563a4ec5aacb29544d950e0a26775416230f) (br 135 (br 103 (k 4 8 0x222811338ca7a4ab552949445e770d) (br 108 (k 5 8 0x264a513b4ce3292c75110c72dca59e91e5ca8705) (k 6 15 0x1174148c88ca4d2d504bd4963a9a93b1a52d2f62e88ccc232a4d3d3d434b59daa61354669e6ea7a5aa1b3b1a5492f69692825c8648a4e5729))) (k 6 9 0x10d5552508738a4a1d4a733cf3190d92ec8710e4da7f338ca0c53a229d888a9cb96c911222ad26d76dd13d8c91195c1492a1ab5)))))
(br 89 (k 6 12 0x4ce5e8e8bf5db545dc1414b49e7733041ccd262846f53adc99cbd1b6a8b78291b1aa88ccd7b0f06ec7ca78d87326e5fd746e9325faa6662fd1b4cc82af576ff) (br 93 (br 127 (k 6 10 0x928a5a5e572d1469092a24d4a5ea845697298c1445ca352a4abf2969789550898d2d464b52e0e651b3ca55fa0b1b11da5a5e928954bc31a2ea32f54226c8ba8cad0d2949525ca9452b557f33) (k 7 13 0x8c92e5f96ed523a5fb3c9d933051028d8dd1415192a88a42a1087284dd99a42434659dc649da37055b81033b41c6488a36bf2324a973056a929092ced4690c644b51f19666bf4159e23424e3295a370524282a857b17)) (br 69 (k 6 9 0x6794e62c5c2fc9752d9e5e96f0f19e36686319af25ce699bfc7f87fadca521ecf356961125fa3246b3cd528552a3) (br 65 (k 3 6 0x28d6f173548baf507) (br 61 (k 5 8 0x29cc517e5a94282a8c928c6496862951f3753149546ff0c65b84f25d470f) (br 57 (k 5 8 0x21a3ba22cf354bd2522fc53a8e626e83fadcd59589b2f64aff23a8291923ea3679ab07) (k 7 15 0xcf364c519f431b29ea0a9098c27acf294d52f55219e5e9fea9574ff330d947d1a2dd426e97e0dd1ea0a5fbfd174deba0d94a62e8fa0a21d4eb72942f8b54391ecf356962528fa228c97ecf355520a787932cf2949f41d2ea30ff43ea60a952e7ea9b3c98a4aff20b0751a666b))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, true), (97, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, false), (101, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, false), (101, false), (107, true), (96, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1.main
