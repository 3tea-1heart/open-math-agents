import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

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
    ClosedState 115 238 (0x80040002000000000000000000000000, 0x7ffbaa08800000000000000000000000) := by
  exact (br 110
(br 137
(br 75
(br 136 (k 7 13 0x50d2d1164dd3655862cdcbbd0e165ac9b2ae73570ae5cd6126e164999e0a39a9574f19e9b26ad121a98cae734b1b267a4aa8a8ead8cd5469651d5b52c3bb3d5628d2f95826483b099b2d25f2b85cfcbdb621fd3f5ec9f957bf13162a6ba92f885305572ac62a3a5fbe8c56689b4d5171b1324d992136a52d4a32adb21564ea0b5158895a5b514959f03) (br 141 (k 6 11 0x174b52e44993a6292558895ac4814cca455c9acb51f94b0494ac2c9252d111f51e8623ec13466ab6ce44c6be47c9eb4f2da192d146bd4d98b01) (br 146 (k 5 10 0x8f214c1136a3ac23ba3ec923e98982d12f6a8a5b3942cab86099268d5e8a518a8d5e7255e1f29) (k 7 13 0x56cab42caba1e9fa062069f9434fe9640cf6959c49fcd46ca3e67a3455a563d9fe729925a86a2a1934398a5252e02a68c911e4dae4649733108f1dc9ba5c0672a311d4c5b2969515361a1436cc768e093518ff3932498af29b992d9272d18a849d2d0f2be5ed17a1aa35794849d2c97c3c468fe4b537578088b40ca32874b8f855e2aa2ca50d4ad3f2ae95c0616c1))))
(br 139
(k 7 14 0x2ac1dd56bde4c576226099a26cab9cccd6f2bebdd5d2b222569574fc99a4aabaceab11a8898256d2e862725690647e4d434966a296c1496be95895c458aaf13526c27caf26e6e55d0d5f9995f26eae06731943304e2af90161c4f4da3c4da7e968b067c44d94c51d4966a13711476da1254d533112e4c9474d962abf03)
(br 59
(br 133 (k 5 9 0x1250aba8e7f4de671152c1fd4b889a256cfc4cc7f88a2a3464a8b) (br 154 (k 7 15 0x296b9c45394c52926259c55252970107145888c6d0328d233f903678a340d3f772064590346cfe6793e4e4ad4552f57f1c88a9a9ca4a97a3623d1f40d4b4fd1bbbedc46c5328cfe6795e91e5c28e7296856abca3a58a39f836556af9fe376729737) (br 175 (k 5 10 0x202498a6abd1a319364cc4cca3b5af7574fcfec113f98a53250a29fe5228a7f9887f40d9f1b) (k 7 14 0x4dd464de667f40c518b637933a5a2d1b07533cd957a364586ca2249a028f33d3640c5b12c6b4ac8b10acdc6ca691199a065184caae369b3fdb44793e192894450133cd9296959c55e11eaf4588f27d4622aaf65d7728cc622a809268f33d3611648d8b2ad475705b55b36bd957ada573f2e64193fab88f55e6f330b124e226c97268c0cff51))))
(br 155
(br 103
(k 5 9 0x1fc50db268cfc5b02bb64992c67f4b29659a66af11d0f)
(br 87 (k 6 14 0x7d2b4e2264ad3f9aca5cd4358fa5685cb5a5645abe22e6a318ec8d2229790ac529650c5517b3f95d355853d2b51655a3c316d645a56b30c53591e67143358a633a5e1acb36088b5853d14d1e47) (br 79 (k 6 12 0x3719c339fc67d7b14c6e3f8cea306e23c5f0ae2d8a635d5c1b87d4619b111a48551ccf4b2733f10a5ea5f0f0c53062303) (br 55 (k 4 7 0x56a6cb3146559663721e81a3c2ad0b4799c47) (br 51 (k 6 10 0x819fd6b4acab22d0f06321622446060e2215363fa2d3f2b2a6abf0347ccc87a07472661a485a5a7f0b) (br 35 (k 4 6 0x10baba068b256819fd0f) (br 63 (br 129 (k 2 2 0x25637) (k 6 15 0x8b2f75317751d6b42c230bd1622ef622cd64453606ead599114e65733266447368589b2d90b5ec6e95cfc51a5f0f)) (k 5 10 0x8fa169fa8d0f1364cc88c2eae8785ad7b57f0ab0a7a7110a8ac2c6e8b))))))))
(br 51
(br 171
(k 7 14 0xfa5f08c831acaca7246d0b2fcfc29f1c2fc0c8d9469c90b9fa07671268191c8888b43cd2455396c8a5274ad42891cfd2643d5f81a3c22d36118a62389342d1e6f2963795616c93518fe87a069f05b0eeb6a58c5558f6af)
(br 187 (k 5 11 0x5467ea5eaca8a5280e0c8da075b42c435b288a074714659d1e419bc40e8e9f1561d88e47906cf) (br 195 (k 6 13 0x60d5b15687d1c42c9bc98b6bd842a7f678d94687a667f11e6f11e1ac8fb398aaf103b394788a36cf) (br 211 (k 5 10 0x4e5474fd331b30f097d1d1f031bd1b2be8da863198a85b3c51c83558c5358f6af) (br 219 (k 5 10 0x81a7e7f27c55ae6a5a3c558b6af10b4ae7e51af6a59162ad4b57c5b81a3767) (br 227 (k 6 12 0x444cf2bc9f12fa8a6aafc0c8dcac4e51f3f05b5ec85e4d2f9f89b5191662d2b4be1e43c23ce24698aafa58c55ed5f26e0611256b168f26e3767) (br 179 (br 141 (k 4 6 0x5753918a8540c36901b8b168f2026f) (k 6 15 0xd9558d62dab6bd82f98aab5ec62a6f269791185cfc4e4cd9fa8c8b19e8891e4d871234c51324723d5e24d174b25ab290a18a6b23d5e6cc3c6c98aaf93703)) (k 6 10 0x2228da730318c28d3635cfc9f91619b114555f81a3c88a069f20695a7ecf0d61d8c14bd254448e2ad0f40d1eaf))))))))
(br 163 (k 7 12 0x8b11681c3c19a0626d1b879fc81881d3c81d9c2347cb33f9bc5b29640e1e9f0635ad5750cc5359662970f47abc4d4cfa5a668190343e5e15e95d2c6ca869aa5f0f4cc4fc0d824e53347e4a257032d6ddb3685a573352e2223f2540455b0ea5c44479bc47b3e3647) (k 6 12 0x91a1e819469b31441a4651a7f0b04725b6e42d9322d062d85b20f0e26c534fd5b9196b2531b879fc4590f81859ab48528cfe6f08ba5a063161e9f2d6ada96af8533f98aaf)))))))
(br 149
(br 91
(br 87
(k 6 14 0x2647f16295214c52b43646540532608458ee3fac50916248e02c14a9922649321495688428ea8b8fa58b258a569ac238b79ac4714d639192f1f04a9264b85f631144b91671588a53148d6c99283)
(br 143 (k 7 13 0x169634ad9628311c1f1dca5a229c8b9c456b4e6df3305899b5fb7b360dd67a5c6c5a93a45c9c20d3999ac64594dd79435ad39cd939af95f66c078da467f16fafa460c93f92a60d7c771ae66236298ee458d76f59e96a30b94b4838da2e2d64e1f4712548349e962d54b42c8e24f4b28ca65a56697) (br 136 (br 75 (k 4 7 0x931fc93c2c82ab6b7a168ba6c9fa4e24e1eb3) (br 81 (k 6 10 0x26c1ed4e305365dcd6306674b2979b13353e1c33485695399f862b353999895314774fe96215373714e628e62169e5a9370f) (br 69 (k 6 12 0x20cb324c7708696733545624e9b2859b49ba1ea5e9441a6e57485879513649da583bd2cb349e2c859b309) (br 63 (k 7 13 0x49d9a6c96a992349325459d7749ee6d7b3633073538d12c4b54188345f36c3ccc938b149ef6b1862966cd49d3999cdc5ed65cb82f298cd14e6e3996aa78b54cc158974f1cd0619b634cc1b1627353d4f0f1071b) (k 7 12 0x4e98b4b1326899260b3460c144eac499af614e4e9cdb25a8829cc6f270cd2550620ad9a5c6c16a834c94a4e84c92633cbcc1539661ad36314a72cc6e4ac3c8db0e2393f2cc23b2e3996a7b23611d4fa58c182a6e1e4f))))) (br 108 (k 7 15 0x25d332831b48d0f14162a9226759133a5a475112e51d0686979418dc74a592e9fcc43249d8da4652d511463fcfd3325e3b2929658ab32d094ac2aca633f4b539316d2ccd46253432b299a5339589598290f25e5f0d26a93a8a22c9329c9b25c9d3060a20c9329c9b25c812d49d9e94697c04829460e64592f4b05a92652a0cd12e4a72ecf45c9a24ea830528e86296a310552d4e389a25cc3d1b25e5f09) (k 7 14 0x42d0543464c2485b44c10771ce66a590d4c509405464a4c14050929e1e4b8b918268c149496268c75091a301b2850d2560ca4d14244bc0442d5168a7280a1365ce94120b311a30940539c793940509344b9098a8c979fa964261f73c0a4c1cd464059a608809a30548d0b21f2547509498c9344c1428c513d87ad2a2a669ca4e91c044ba8a93a7f0b424d34921a3153d98a724d6032d)))))
(br 103
(br 81
(k 5 9 0x52c1e92a52c6f42d0f81a9ca5abe495399b95c2aece5399c36536119371d89b29a3e97)
(br 146
(k 6 11 0x109505394a4224aaa7e99888e29ca528d893a07114a53956ac42529fa6471204a7a46229c8812ce12cd)
(br 86 (k 6 13 0x19ab3ab24e49d4c8b3a4512275a3111132d2229ccc46691282ca40b320cfe33c450347d3a11b3f89e33c4522b10ce49d3946cfe5a8828744912b0f3355f012223363709) (br 141 (k 5 10 0x14a9b1ec5f47cb329c6727a2791d5892a66a646c9a285) (br 136 (br 61 (k 5 8 0x50c388c73515e2c54e3590f2bc8b59c9c244d1599fc8195e3f92ec51332acfe43d2e9b) (br 56 (k 5 8 0x8b25d030dad2a123f147b594c9386e57916a392f4314b22d062f8d667) (br 51 (k 3 6 0x6690b0bc9d58a9699) (br 41 (k 3 3 0x2076b13343) (k 5 15 0x10307f43caf25c8b1b509b58fc05bec699a0d324d9667f9395e45a8e5392f43))))) (k 3 6 0x565295899b0d28309))))))
(br 87
(br 65
(k 5 9 0x9392e53a2e52d331c4ce4a891324d142c440d70144a4a849a2ad)
(br 89
(k 5 7 0xd1123011112564e4145d2551a993241dc9780895538a71ed26c1)
(br 59 (k 6 13 0x3195a4298a6b0c638aeaa686b336225693d2c64a629ec629231acabbf99c11c631c47f12f518895a9291162dac47ca7469513f95a9a9115158b2f0a88ce31aacfe0e2892466a25480d3444c958aa3) (br 143 (k 5 8 0x1ee0284ce494a12ad0de50cb5a592f111353157325d4b53cbc57d3340d4b53a46a3) (br 41 (k 6 13 0x470c12b48e33c9c3388e3e8c69aa4f3745c43c474c50d26251d7d3550cfe4252550c1ecff0d4c4b5a86479389fab67f25c2e9ecc6445174245190b0d146a3d0d3111d1a122a32158aa7) (br 35 (k 6 10 0xb5a644c99c33a8e53d0c1fd351c43fa35332f035a9c711f5332506cc9d12389164a92649ca19fc6353b043f94320253c9cd6ad) (br 29 (k 5 10 0x372558a9acdd4349c55a6f1719c244c69387b28c9319cad2146f4698aa7) (br 23 (k 6 12 0x1fd6b0859bb15430893f8e26299c88a4a60c9c1571148e8692c5c18a879ee22344b14f64a6087b0d852c95195471114662c94c126e3f26262dac9615c18e7e3dc3e86a7) (br 17 (k 4 8 0x26a3e98b3750d2726e6726f17) (k 7 15 0x25e318fa9a884a152f62cdca1a9632a6a62a8e558c59b99c4c93752c3d2accf27055d0d35316ce9bc5c8792e18e6a2b43d98e4e0d6992748926ecdae6878c12c6be9aa8c4e8de5199c546228ea4ab9a6eafdac43d37a8cbc4febecd8631127b4fe1f433f84b8de498ce5690a5910b0d0b12c9ec7d468b1254912158aa7))))))))))
(br 83
(br 81
(br 133
(k 5 9 0x4270eb693b3f22225d265e90b0f11166ccc609728489743d323a97aa6c0d1f)
(br 98
(k 6 14 0x4a50347d0f2624bd23094046ca034d2525e886cdc236961f5cc6543c974c86d1323da748d6483b98c36a34930ee99489631114b3343e4b89387c6c2762325)
(br 77
(k 5 9 0x47484a7288cc44dc6f88a4a8e885879ac6ca4a9689788a070d0994a5825e93a7d)
(br 70 (k 5 9 0xbd24c36419afa6f39162649b29716253539496a2bda6b030911f62281926cd1b24092285) (br 63 (br 53 (k 3 5 0x429335143d43) (br 61 (k 4 5 0x50d311b287a070d12f1f) (br 141 (k 2 3 0x8525d0f) (br 5 (k 5 9 0x21a3ed451f2be3792eb7a1e81e241f51fa8db535) (br 129 (k 2 2 0x4dd0f) (k 6 15 0x1375cd3f47c92d7cafe5c496becdae7895b4af8de4bb37434d44366eafa6b8724a80a1a82dec4467f6f085afb36c38de9bccc5e90b0f)))))) (k 5 7 0x2b51c8f9b25ea5c6f43c449220cc6f25d0f4dcc735))))))
(br 86 (k 6 13 0x49447d2d1dc851ed9a92ccca1a3eb390947d9a24a4b2713b1b1294297a49c3c10a5ea3f433f89d1566a425671250f4964e1265e90b0f4cd2747e16730a4c2d3388a728fa6296a125564b03) (br 96 (br 75 (k 6 11 0x2169924b751b31d10f3664e9a87b46cfe4353650e16531368586e1ed1b3f9b21f10148ad249d0346c6e879b3a5216808fe879b38b) (k 7 15 0xb9cbc20ad9134853d91f2c6bddacfe2ae872707e23e7f3db9e4352c11e4e1ecc68590b25b0d4151f222a4a5a8f9ec4289a5ed0cfe0f67f2187bc5ccc938c611cab4bcff1b10a9399b0f10b2172724ef663ede4dd4d218e6a58d94a50b8793762d4d42e666707b08e6746e4e254c6222a4a823ea1a678588299ca6a0a7b46d3703)) (br 66 (k 7 14 0xd110343c314d63d9ce964b8fe0aa731fc205b244922974a9335955b47d298282353a1ca524a58a990fe33984792924ca459b112a22aa86444b962929436172f08fd34b32760a978c53c87f25d2a66c6c978f227f114e541344792241362244a459b25) (br 136 (k 7 11 0xc67306292699254e6cd20693a3687a4462a1642ca62692f46c3f20a879ee069d14346db2414794e881a5e3f15743668950be8d90387b6426a1ecd3d9fc879b221f2f0f34b21ecd19b052c5a316282d55329712e6299a5890f30e41a0a910f2d92169720a66a753267) (k 7 14 0x2746ca5d030cd2449d39a1e2ce4c8a624a1ed9244fe1628799a994b901193092e8913349d2c4cf1b23a82a16868c54d6964351d4e535416062baa5b64bd40e1e474c54d6372f042da29ca13034c9269697b25))))))
(br 59
(br 63 (br 141 (k 6 11 0x1052c4a325e829621f6c6a688559aac4bd56471579b0593151f4c88b2d55a42a0c9a8c1be8853aa4a97) (br 151 (k 5 11 0x10b058aac934c8ab23491254a52cd0a2ac88c2d4656c0ca880d546ab6288348e173f) (k 7 15 0x4d97a52972995348549485a5280ab493a6691b04214cdbdb56184859991611cab20dab10c8b93939536062948b4cd03dd99cb58d653082cdc976de2247e723153d928629ad0b9f923d5855cff3e055c46061ab14a39ad0124b0b22ef612f1149539b79771259bacebbaac9ba2d0bb18bbaac85a0262cde66a3))) (k 7 14 0x10345d271116291b3053d58a026cd6c3664e8b947ab11128d8a46d626c91b49e03971b249c876f18a46d628091122db3470b58d9774d55165e5e236a5d1d468bc7c1c43ea8e6a25ea2a063da8d8a46a4c4294692a4f0b))
(br 55
(k 7 15 0x2372715c59d3940c81a8ccecb86140e6e1ecb398256d0d1b15e4e9b26e50d6b46cc1182674dd36470ce9394c42e4f1f09ca06379b899a92ad214c114c7b939ac4284ea16125678fab44aa164e832060a33069e9b9fc518f65742d3616ac12156697)
(br 51
(br 53 (k 5 9 0xbd2944bef61f8ad81a66ab04d9b9b291a1e81a2c4e9a79384d3651645e66832ce40e6e9c99aa3) (br 47 (k 4 6 0x16725c7b11b588f25194342d2e9b) (k 7 15 0x274536ceb788ed3c9c274adb390b1b42cab11193a368b4cc59c858da6717202106919c49d42c5ccdc52c0d622536745c868fb37828819b4453c93951a6c2b90f46c7b49a16494c128d0b4d89b1d8a39b89b23a5c42d2e28c42a0a87a5d3653)))
(br 47 (k 7 13 0x2ad73096a02a311cd62b8a659a5f3705e90a2c62260cce86298ab20e37172129685a94a3e973434d6364bd395fd1b8195145d43a585ab048d86e5aa643fa156650d1b1032161aa34d84ca367f1549b42d0697) (br 43 (k 6 13 0x4954346ca306ca079742d4761d3751a5c8d9169988b14c4c95a42c6e4e46c851ed2e832364bc7c56a868d881a36994bacc6b) (br 75 (k 7 13 0x4451b0713f886859399bafea311b28cfec110f8da4a518c550efe9b9ec8b1112168b24d322c497926a1c2c8da1f01608c51d49d21625afe9322d0ab3222608753348b8da071f03fa174347d7f8890f61d4b978bd4b4934fe4a1263fa3e998d89d2e4bd2950a18a9347cf683) (br 139 (k 5 9 0x26c11cd9a1b4f2708593a0c5321e25a99214ad4186e1b305238ada0ca71b) (br 155 (k 6 12 0x49c9398a40cf6ab12758d3fb5acc306b25673696a02a34bc53045af6b1c45492f50fb58a69791c11c7b93a06299469b) (br 147 (br 27 (k 5 7 0x8daccb38cdb588e8daac5322238a4a50d5a299052563683) (k 7 15 0x564c91cab08e9b14a1334051fa1c453242a4a50c336871f56a0c09e239564da64c1a185c14b112152513a4455599a16212b9d0e3ead0ad3585d06494ad3045698247558652ac1f11d363f14c1676708d56459360f8a1ad69b14c8b182b323a3e7b0992b48541856a0cab2cc8f1b)) (k 3 6 0x11126c6b19b6b40d1b))))))))))))))
(br 161
(br 143
(br 141 (br 165 (k 5 8 0x49c478be6792e93a2c93b4f8f24e2f946d399e4f) (k 7 14 0x2a659a9c4f6a6c791659882a254f2733d122d12aeb496ab319a4731e5994fae6dc2749cb353a5c9e8ad53d6e2f8de29f532cd4e2253d4ba0c293834b96e938b765ccbc9ea619a82a5d272dca7db81de0d7f0b54b8fe25d06238cf1fcbe8bd184ba3c5f2788296a9733c66a0ab712ea7598b2add5349f1f9b2a6ab85aa2d57db88311c5f5ba8e5397541566146b769f1f5f)) (br 133 (k 5 9 0x9f2dc8b09ea7d2e59d5c4dd6e4dd2e27880a228b16c4f13edb89ea3ab94f4b) (br 173 (br 86 (k 5 8 0x9f0ff1757c4f2bc66a0b2724f4b0cd9babe4164e2de963355e8b) (k 7 15 0xcd4166eafccc82c9c64a1260a5f4b15f99a4e57a5e55d3357c45d2d234784f9668b9fcaf57d6f25d2713f4b5393345d5749c93aae53a2f4b22f2335b44abade414d193927a594c3059a49f0655c9782911a5a5e89)) (br 165 (br 69 (k 6 13 0x2727da256adcaf33c318d12b56e8f12e4688c2b54f5b8ae224d19ba2e2f16f4dd575ba4e2dd3749d5e55c6c93ab749d1e4715a5ba0c2b92e2b66e5f) (k 7 14 0x41adc5755d2748cd6af2ae3593d5bc6b5ba8ca7ae668aae9ba4e9716e9b8970deae93863579a74dd5749c7335e8c49d3eb78b723c5f29c47cdc7b4b89733e56cdd478f0af33e4e4b93c2bee3b7edb856d3a6e8f29c5b1575b9ad5e4f5392729e9ed2f17)) (k 7 13 0xbb99e6babb2641abc2b96ea312f6f0be2b466b445f9b8de41917d7ccc458d65994e4e5514b4a3b181fd735bd5f59adc9f22c22457ab4d1459661ad3f3799866e145326e4bb44415839b906ad4f463c6327ce64b86b2da677393a9f6b)))))
(br 89
(br 87
(k 5 8 0x479ba4e2654e2b9ac304995395b938ae7b2023a92e4999e8b)
(br 75
(k 7 11 0x26cab56c2d51615c2c3985bad95b4d89b53d3d85cfcba89f56c25a6e7f7b5bc27b5b12c935ae7e45d8c16d455388f3f8653453dad85716c9e9fd3656d6f16a2dd1d172713d406162daf642d370f1255892d2f67a66a0b1b)
(br 69 (k 6 11 0xbd46c5ea3c888b65e87f1bcdc2d88348eae9b95c1a62215a359fc6f15d7a2d90b2710bcdabe25b4f5fc2da0a4757c56eae3fcde6622249ac5054f61e4b48dc448593adc26485938991ecaecf) (br 57 (k 7 13 0x47a9c5733e35a5a1a2a7c452d2f54e22296cdc8e2bccc99a5a88911ad9335be16b70852dd2d9ba4621467a6f113d89b9fc471bc4297aa710acf559372f4d590711adc9c91956378ae679112f54e4456f1b16e5385ea9cb7858b635a370f) (br 135 (k 6 10 0x1111a48524cc9c2c4299e859ac329a25b46c0fd6e2f8de17b273fa6c29eb733e364f4b755d674da4e4f) (br 63 (br 141 (k 3 6 0x5396ebaac45ecf505) (br 147 (k 6 10 0x474dd230c132a7a17ab14255a23c5b68aac2d8d7d1c8e2ba6cc7b562d9069185bb9a5a5cc9b16d7b6b05b4155616d579ba475b) (br 171 (k 4 8 0xd7335ec56d0b565759b91cbd8b63d95cb7) (k 7 15 0x88a929682da5a49abf47239372b868a9f1124b494b4bd5395b42d6f331822dcb62b896a9c572de67ab07b538ae5be4c1ac968b64992d9b91c579988f2f54e5bdec538ae5bdbc3054e24c47a9c6895b379995b1ed6f63)))) (k 3 3 0x20c55a9c6f)))))))
(br 83
(br 87
(br 165 (br 159 (k 4 8 0xb66349c4bec215912b995a8d222c5) (br 179 (k 0 0 0x0) (k 6 15 0x2b47b71d3d49c4bcc928cc13a88f398fa418a3304f64f4b78f21ebba4fb70ad31a4e4698b170d1979825195a2b62f7b21e15896db85b43e2e27))) (k 6 11 0xa5264fe1ccfc4731487ae6238de3e90663051a7a63c7b46b3860a02cd1ac369a2b1414a32b6f67b06b9bb362392e11a92a7a3192e99304b6afa5f5b))
(br 81
(br 169 (k 5 9 0x11d4952d6ad6b5ec9eb365ddd74babf1b4bc84a370f) (br 49 (k 5 11 0x2dc6496c3f40453cad1ec6b42c9bc793743f47110f24693263e2284972bd1361fcd63da36d9) (k 7 15 0x7f17b0f5bc2f62a1e8d99c8812450a45487a1497e58cde9d9759f563643fa149b83e56a7a446e6879acb9a7a2f4854d96ed647443e9e56cc45b9124b536c2ace9bc3487cf69621f3149636446173f042a6c8494f86d2d1b9fdec10b3f4d9678d8f627eb7a6c7b46ef63b)))
(br 75
(br 141 (k 3 5 0x4b67b8327bbb22f4b) (k 7 15 0xb75b26c1daac92a22cf9ab9781d5825bad8e61ced6858c1495373f0c149499215563d882b05377b27e4ddbcd1a2e2d6bbcbd0b9fd8c496f6c78c68ba7a4453685c3c305b22d97a9c93788b6e26e98c44b09a298cbc85b067e2d3513350f1384797a634e6f621f114f62f4b))
(br 63
(br 141 (k 5 8 0x15687b64bd4b4951b2b117a05f55a1ed92f67b05) (br 135 (k 6 10 0xd94b4888d94c8632665a5690a2b44ca0a2725a633ddacbd13da3a6eb38854f9679fa2e9b099536224297b0b) (br 153 (k 6 11 0x2e5091562da6e4950d9f842b34954bc55937054f82159a58aac9b8bc444dd3f20a9f88d244059a58a7b2d182bd) (br 177 (k 4 6 0x15b1ed6745c3353d5597d5a459cb737ada173f) (br 183 (k 4 9 0x6ae7ec9b16bdaac1cd56afd6cbda6c7b) (k 7 15 0x21a8aa7b3f222929829b6ed8b1ec20b3f9bd6d0b35ead892e6c6f5cd5f62c4b67aab56e7e85eacb5937ada16d582f5659bb575b1ed6b2ae4f9f0ab4deb62528ac44bd6ac5ed6d0b9f9cc4f466e6e7e1b260a4a5e8995c4c58896eb6c58f64550d22a82a7a86a4b3f4d91185e4cc7b02b9860c9d2f2ddb2968c12157b7b))))))
(br 57 (k 7 13 0x49c675bc4185e96e6eafd6c11e4e4f84e3198aab1594f52f19d4f4fc2c5b95a2dc631b84297a49a7cceb791d436f68b85b2f49e92a3c8d62da7d6717b1793d2c5b98a319564dd3d858915164f3f0998890a214935b95a2dc633d88524cd636468a14bd0ac3b16c7bb58c791252c44b1324d1406170f15343db24997a968931825b2f60225b3d254b198a4b1b) (br 135 (br 27 (k 5 10 0x10b2169bcfc9f18c52d0b4f53292a36275275b98218cf65b) (br 21 (k 5 10 0x6342e9618d0b8aade93b0449893c4431a3685b04b69129697a7a26c8d46e0a85222cd) (k 7 14 0x5eccf12782ace58a7a9b22e36511334c67b09bbde4d0b1714bc85889265ed2c29a8b1b24a8d89d33497a149799e22126cd1b25ca149d5b8a59841f46f1d4bdc590b29c542f53685a14cd6091725a633d96c8a87a3164a8a71549d824153d4bc95429114b485668d94e84cb5a2e4dd2745e9626c7b52ef68d8854f5055748ba374b117a5a0a9e92b1549c52d3e8bb34b61f))) (k 6 13 0x2453323b2d0ab4bd5bc6b622b69f0ed1799c440c14d8d655cdd01829622dc8f9e83daae5ed909b60af42147b1be4e4967e1b24997a96cf480c14b1334ce27e8318c319ecaf9119faf63199c6f1b)))))))
(br 77
(br 75
(br 81 (br 133 (k 2 3 0x9ba7b3f) (k 6 15 0xa7a7a44525cbb9624b97bdad73f52d1b43c46f2e87eac2f67e87a361389e7f21ebfdbc8897a429b2cf2a6bda6f47)) (k 7 12 0x1629ea0a4157a8f12a8511d1c5623d87bac90a2c4bd2ae0a2928eac4f3110bd4a50545d6222eb13c92ac108b6c90a3043aac45d414ae4a46c90a7563e16b7048a3cb730487c452d25285a22bd58a7b25))
(br 103 (k 6 10 0xbd89ece7f1271c56252a2c878dea3099215162c41e8de87a8c28e7ea99167f2bcdd472224990a2948545c5c46d333f8b124cd923d3a47) (br 79 (k 7 12 0x9ea963a912499e448a7a6b182488791747542899b65011d46b16e9387c144161e2d93c528448d3051e53d808a59ac79858ea55c8343d2326f4b4f4214755ba8e796ca2c1125c8f2c121443d3f5e972992b60a2b67a7f0fe95) (br 91 (k 7 15 0x2172352c11b52d0b4c49e796c93d2e28ac14954288593d825a8a593d050fc3c319338b86cd6c9fa2e279ad6f4ce4e27482a14b58d99c2c479bd8ba26e87ac5011029d88894abeb1162b7a2a5c89a7527b01968690d70b2750a13d7b0d69e99c42e976f26e80a469ed5d1b18234c3db28b22a9c8a593d5d4e460c55b252d5d129b2a9f15336a5ce62221662dc44ea550aa3) (br 55 (k 6 10 0x58a0a8d95c4743c2f4ab1d49358a0a3c99c1d5624aa0a2b42f938274947b2b66e13c5ea2c27a667b2393f22cce7f27219cfe4e66ea3) (br 51 (k 7 12 0x9f8ac93d2ca583b58dec8ba8e93ccc1750f829620ea3d194d68b10f2ad6282c6c4566e91a8c2da3611122ac442aee93cf5051b4315623593182af67e115111266d162828d6bd2162e17a1f8b6889b2b117a889b3050ba6b459155bd4759c91ce5467f) (br 147 (k 7 14 0xada668b8b19ba1e9192d23a2c809b2b393316c9e0fcbd16d2d4589ba462d91b5e956b10b699a3645c148d8b6999173d10a95138a98c14f51bb38664cea29289c2e05b48c6d58a2c954f441cfc43d1e4f2b901425053042667b87acf112162e7f) (k 7 13 0xff0f4cc12345c3d0b4fd3346eae22b0f52d235190f4cc271058788b43d069193346d0b1468b54c4fafd5cfe5708588551a2d530ec82ab73322a42cfc0fc0751a0a2b2b82ba2e1e11551a0a68d633f11551a1e8b11cff37123ab88e26711214938788ac3d731168d9594e6671110f588d682af446e7a4aa14ff17))))))))
(br 155
(br 104 (k 6 13 0x15b1a42e83f1cd9a82abc8509d588ba3c92ad903622d1713a639985667d2c3f83f8de3192e23c45163387f2c45d2552f6c8979fc6357aac44666a5aae3356752d2f4145d579ec3faae99a7f0b) (br 86 (k 7 15 0x21e52d5b42ce642c5751881304b145893a25394a4990a90f11655a167f28c7f110fe8788a9fc5518d0b458cf51af44fd1727e664cef6c9ac6aba9656d4b2ae4e21673878ce6917260a144486b8093aaf) (br 68 (k 7 14 0x21230672a993aa316d54d1759e2294ac462d5b88c152f3345899a56ccf82866a654928c854b4d99c95ba9d845899a2c3052c4793358229705133ab8a68bb16b11e62212f1112e85364af51a5fbb0af495115894628d8b1ed6b56e0a28c8566a5f971464b933b5af61573333e963da1773) (br 176 (k 7 12 0x27c9999f4b15f5b0fe9792e51aac6ca2a67a2c7b13e5b9630b09f9aed61aeb633d5615e968594c4ced63d9161cc8b4ceb656d3333e968582c649822f56215d471ec7f2c4cf42ca61d11db88a31ecda8490f52c3b1ecab299332de162f) (k 7 14 0xaf2978f0d94590b56e7ea9d5c60ccf51f4685858ce4735ec2348cd6de93f791226085ecfd63492163d9c49fa4e9985e05e67cfd271bd9f96a4fcced6bd8cf3d8b745c8bccc7b33e9685dcc88b02c7aae3e8ab5ad7b42ef222d0ba48e21464baad6b42ee797)))))
(br 53
(br 71
(br 55 (k 1 1 0x127) (br 85 (k 5 8 0x4fd7b13c634ccaf29a6288d31546579ab51d274ccfe670febda96494c518d5f17) (br 163 (k 3 5 0x11649c7bb5a170f) (br 139 (k 5 7 0x21e91a2c2dcad9ea1b4b2c645a66d78b7a58b7496475b) (k 7 15 0x85a2c22e9652c8b418a5d9d0b22e1e99933bb99c08333c6e33cce57a67730da848a657c3c5799f23b5857c3c8313cf6404ad4f429aae9ee0ccfa589ed2c4f57a57c8eb72704fa7e999cd0b24ed7a2d060dcaf32e82a7aaba2c7b27f0b878859cc8b918d114d732b448d5e87cf413d5e45c3696b7)))))
(br 91 (k 6 12 0x10a730c54291a5895a669266705e8590b5aece2f9fc264951a48568b0acb8d94b67a264953295a8b09524d626c992af) (br 87 (k 3 4 0x8b8cf110cead) (br 79 (k 3 4 0x12f45c5713a8b8aead) (k 6 15 0x21f4b58c24485939cc8b0b645a6617a5ca64850bdb38c6b1ab699ab4274a52b6ce6709e4715a8b0ad19ece23aae4e56c99aae2e7f0bd214fe558ae6f)))))
(br 47
(br 71 (br 91 (k 3 5 0x4fc91af63d9fc97) (br 75 (k 4 6 0x42c6c8b117471118d9fc318769f9170b) (k 7 15 0x22c6290b8799e3fa66bd87642ccf4cd161fd335588527a9fc2ccf4ccbda4db78d90b24ccf1568dcceee4cd7b22d732ae8e6711baba1e55ecebd8f6a58879fc634595c87893365118d842c3c8348d1615ccfa588b2f55717))) (k 6 11 0xcf0b19f4b2ac4b501494974c8df1b0ce3799ead11754c634fd252b63609f49a5d331fc964fc9f85adc7b))
(br 41
(br 71 (k 7 15 0x66c3c732bc11c671b288c5d273f85e2a75745cd96785728c2c62edb89e674993da3c6cab866a5d2357e375b0c6b1dac2dc6715c1b46eb61ecb749d2c0d94bb142b28c36178b5214a367aac4952e9f8c7a7e97cb93e5ba8f0b) (k 6 12 0x17abc9753c54e4eab82f9f8930be96b596c3b0972be967b13fcbaaf0b2ac2c62e938cd4b897338df1b))
(br 35
(br 71 (k 7 14 0x85b4439ab58511ba38ae998ad8599e1fcb46786565c3c8d24cab458a244b9161fb4602316b159d2f13a67b364a49e1b11131435a212aab274b7096b132855c6cb74be7a4f52f1e4b544b649385885e2ba8f2745a1e33e968585560292a125c8f33d41636bd2163390f19ce643d0b3fa4c43cbbaaea3ccd234594b158762242f1fd56af) (k 6 14 0xd103fd6cab52e4e8b8ce224d14b99e9903c92a7f4c8df1b12719c4ac6c4557a8b42cfe6786757ab4968b18895b42d1b6c9264cc9357adc5b92e7b))
(br 29
(k 6 12 0x5a817c3d27458e6b714f4c94a671bc39916cf15a5babcb593e8599e42c9333e9e9706728c889a2978d844a5d23adad60ce6892e7149c6cadd1628c67a5d5613f588f29799cb725e168f)
(br 23
(k 7 13 0x45a367f2364591b9395e671bc49ccecf27c5712d214d9458a531892c6d6b43ea64f8b13255eb729652d163d95617a889fe371708b42e1e3797b21646cfe158a58cc1b0ad5642c7f5ed0f45d9cce43c57a7e878cf4b56cbda968b16a5ec6cb1a66a586699e3618d16ab8b8af13d4b0f75b2f6ada968b16a918dea5c6e4e10f49636bdad67f42c8890a6ca2c45d67a5ad6bd8b145abd6e8f)
(br 17
(br 71 (br 133 (k 4 7 0x16251b6e672af7710f33d1c43d16b7) (br 85 (k 4 8 0x17b93aceab9fccf51c334b13f99f17) (br 61 (k 4 5 0x2c48b10f2b8c67f0ca6899e97) (k 7 15 0x43caf2cea325c45c96afa4659d472de1e158159fc931bc6e0ac8318cce51ca79a2834b90f1bd4719ea389e9751c6c998a38dded6b15f52c5ec8c0b17a978dd6c999270dd9ea38cf8b92343d172468792d4719cfe45cc64b887a467f01caf95f87ccd6e8b)))) (k 6 13 0x49442d6e8dcf4895ccad0af2dd162fa91c9c7b5bd3fad956858afa586722c264ad2de0298a4a7f1be37670b3aded59fc5ba4d338da96b5845ade1627d574f))
(br 11
(br 71 (br 104 (k 5 7 0x31ded6b12667d2c5c96e4bc6c07f33c5c4f57aad0b) (br 68 (k 4 8 0x9712e51c6d6b2975b0c64fc2cab0c67b) (k 7 15 0x16485a372519e2f52d3640b0ae36b591bad863074f610a57c5c9f55a173d09333e961fc8bac4cf55a17731458dab6b58f655a1624ccf1464bc6c2b0c93f95e5192eab42c319eccb6112e3641cd625e96a5192e1599636bdad627e3193e6585833c6ca325d574f))) (k 5 9 0x972dc450b2ac7b0ab53d0b3f92e4fa643dc6c2be7e93a6624e9624c3f926978d967858f6b7))
(br 71 (br 86 (k 6 14 0x12343cfe938c64692343d6e05c6c18e36b58ac2d70f3f85d579ec2f602449624ea2c1144b18d17534fe51845534ceab08b27d3fab89fa396f0b) (br 104 (k 6 12 0x16f01494669825b93e55d8b5893b110aba16b12ae223f11652e3658d5685b648512325d16bd95f48eb6a58339fc6325d56af05cc6cce3f95e93) (br 68 (k 6 15 0xab22d0f1ec6f18c730f639abc398de334c62d6ada960da16631cf1ebdaa618d1697156398458b23f3d8c717093588f255c975195c498e63187318d6b158b1334a34585d2c61667) (br 167 (k 6 12 0x98a731b2674b5aca3a2eab42c998672d4a325e36bd825e36b128c56b582751cb725e161fcb52f4a3458458567f25d4704599c9718cfea3c5d5665) (k 7 13 0x5919a58c949492d648af2f61243ca5a1f1b2adb2116af21458af42f50f28e3655b652d3282ae3612c7b5ba5e51b644ba2e2baf4a5956af24c173d04f8ceaba2f3325c5bcf4cfa58c9946bd9fc5ecfe1b24ea3a2f3333d5627c6359c9785dcc6ca5a3650b84a2a3246c993310a38dad6ad8f64588d18d561ce164fc04a6a72648da43ee284c34cb61))))) (br 167 (k 6 11 0x9712e428df1b19e3f99c236b59564599cfe4fd9c5588510b978dc5c4f89f8b99ead26624d3f496360ce93a5ad64449336616b7) (br 203 (k 6 15 0x9923655a14ad3f92685d9caf1bc85b3c2367fb3a6667d5c10a56ad67f22d0bb38de678f6570ab96c7f07f6ca2cafb3adc8dad64999e97) (k 7 13 0x9769c2ad3e3795f2713f170afadae616e962c51685adc88a4a1162d8ae3388b2ae2e9912519d1b45d56853f8559167f15d174f95e1cc8d9fc4aadead896b5a963dc9c42db2588fe93a2caf5bd9c1fc9f2dcaf8097212667d9e62ad)))))))))))))))))
(br 141
(br 143
(br 91 (br 75 (k 4 7 0x2a64591e59d3c98a133d0c6478734e566d1) (br 165 (k 3 5 0x39a0cc7ace2dd6ca3) (k 7 15 0x7724a85d3c20d8358a0ab399a3446f5f116d396a02e97a0db7a7ebc431b21e509336be730e609c3323c3f12d2720a7f0ac3719a7341e6c39aa6b388b4191cc594ea7a8cc2a7aa79832169a9d50501c3749f365b))) (br 83 (k 6 10 0x20b414c5092b55f1053371a5948948905a293d40db32707f28ece598a0c252d81c2c6895a9ecd44a99a445154956fa7a6a4a54d4967ac5) (br 75 (k 6 13 0x405835898b5199a8296b978a32cc913070a7718a9aaee938b524a5320b8bcb88541862a8c83274bdc2a2428c7faf92562929496174f2126164eb6a169acf41ed625c8b193a6ad1) (k 7 14 0x8f14609e8a90a8316cfe1fcde57187458fe4f456b0a9e9fc214fe6f4188b18f76106a5ab4d1ad87607631a068f2982b5067f0df8716d5f59c9c31927a587352f3622c73238de20b5b14cb315a2553242a0c20ca345a8faf0992548541e6c0b945ab50647085419665b3f9dc85966278b64584f52c7316ceea388e22e4ecf))))
(br 167 (br 146 (br 158 (k 3 5 0x141314abb025eca539) (k 6 15 0x1554da166292d5b8be2dd0b314ee42d064b55719296add66538c516e96acca7dd9034b75ab115794a176714994a72cd)) (br 128 (k 7 13 0x42d8b0ec8594c27291a670552cfa2c4a34f54b9898a9b16e12e99538e256a0cb6abe1dc9b6289b5b98185866a5f7b45ca0a5a9cd8c4f57a6ce4c98ae29ed4c96c8f125b494b14178e24eadc91a670bde96d146c50eeb72470bd1859c953fd7c51b1441876b724699a5ea0c2ca28f) (k 6 10 0x5bd263ad118ad94e46ca1662ca52d1a22b5629ca82506db051bb0cd6251ace4f52f2ce97deca35bb122e491364b1146a5a5f11146c996f15628b128d4b59ebf31))) (br 89 (k 7 14 0x2cec0a8268c24b13253917b294b44e5473b95a688abc9cb79e891d5ca6a8299c449ea0abdadc0468a0a3454184a5264a5a4f44bcbd050d19387f3b87f3049d5b96b53d9c6790b316cf7f80d2440c934a51114501588b79e8972ad239793d27b01b3cc4505239e894a62b1b3939424c94b59b25) (br 191 (k 5 8 0x8f24e62cf4d397b311269ec94a9a6292a9c1b284a72a79e862a7aa798a0367) (k 7 15 0x14b59c8a926b11a29c8689b264c7662948c559c958498b59c4782cf482a969e811ac53d52e6217b0552cfa6284bac54b4145b9e51f0113116d172f49340d63250ea5b98a12268c24b2ca6ce9694b40c752dc2971d6c90a8197a94a5a2c2d929b2988d9e6231464a5284a5b6725e5bacf31a4864b343ba06b1206a318284a62bd4b64a21eaf8ec4ea0ca3abea5e2e02a7)))))
(br 129
(br 143
(k 7 15 0x48cfe8f0ad9b87f3ba8c578fe4b946539662be599fc9718c8d49d161ecb65cc8d1c52735dac1fd1e19b25175a8abe49e7b39b5e6cb6a6a55d8213286ac4ad9c93950484b364b5b15a4e4a3cbea227299a36be62d2c92a6a96a3a568a0aa32f648a099a5899325475a26c93d0d1c290a49adf2f1265070aa32de5eab6130b)
(br 155
(br 136 (br 133 (br 151 (br 94 (k 1 1 0x109) (k 6 15 0x174455942cc976ed7364eaea8a5aa5aac529639514e4be0ca58fcaa8f2529a229c7319c9747966990f2518d61ad1e63)) (k 6 11 0x52cb150466955535415649d51963250cd338cd3ecd45553234912b4ab2609624fd4b51d932d0ab60d674a99a565355897b27)) (k 7 13 0xb1262d90fe448b0cc5b258a5e96931585555252d8adb426d5bb6e5c4be2a9992f4b47126d626cd44518995254e4493a545495893152d2f296c9c5db3350ab1d8b651c434cee60e6ab35966162ab15689cd8592cca7c58bda8cb14d851d1e4bdccb0a6a1eceea725a9b2674fa58cdadb1429c5d26695314b14d957358c53d91626ca0ccd56366f727)) (br 146 (k 6 15 0x688e38b26d7b506a2b124ea702be475145d635b24e84cf4282b12f48da8c5458a12c518216266d04c9689592357d324bd84c2d35) (k 6 10 0x24e8bc25354c52d1a2589094351545d2d4c898c550d22b2d51ce4919414c4b6aa3398aa5a86b04157513153526b4b2826ca130b8a822aabbde5c27cb384a7a9aa1b0b91a5b2f)))
(br 89 (k 7 12 0x29c2ac932f56282c45392b4558f72f246097b9ac64e25ca7a7849ea2ada1653ac6ce344c94259a29c25e169a90b62ade8adcc29e1662d9e5f25222a6a7292a5e4454d4bcc161d4725ee70d08490aab1ed0b9784b94e938f642b45099295b3d) (br 83 (k 7 11 0x43c9ca13272172f2a29393662cc49ccf49eb164d98b26e172526a9e88f304230ed56223314f5254d84ce2268a83254f6174f1112b4c193aa29294d5161626abdad65061725a78b3cbc68c967b730c193a9652e668a8b3c44ad98a7a1625059a9e96c4725e4b5b) (k 7 13 0x48c59e23312b53d097588d6b3a7b2509cc54d94cd36c492fa898a27cbd8b185ab642d5b4ba3c11e67516166299f6719f179292f1a262c967a4bc97d1d7712f48d1e67d9e1a544c514d55a1628d3725091d9d1f0d25e344c592cf4ef4f)))))
(br 133
(br 143
(k 7 12 0x8f1dc3461296a1ab7305112ae52e5e4a64a8885bd5d0184a5c459cc425667f202c193d52e524b8d93469a55d825694951d83292a8a82a3adeb1282a3b344592f4b8894152479424a4a8264a5aa2cf64b2730e5396e0ef2f2dcc14469648d4b2978735ade4254b4b44f0ee5b9aeae2cf575bf16a3)
(br 155 (br 151 (k 6 9 0x5ec889dc8f2aa1cc9f4788f1cece3584bdec668d62b17b4b88e43326bd9cd670f07759c246778a90a6baba8c318ee5b94e1dc275cc9f56ca74b9731ae1f4b) (br 146 (k 6 10 0x99ac449c8b25d66cd15d16327ab92e77222bda66a313343d9a9e94685162666b32d1621aa529e8c2a8c351a612bd) (br 136 (br 102 (k 6 11 0x13f073338a69f13f55cfe3992e45a6662c535b5467727e518abccc5b8d33f0f25892245c9cee6b0a65baae93929534cf878cf4592eb3) (br 81 (k 6 11 0xac8fa85297331a92b6972d14e2b10f4ccd67325a8ea5c22c9fabb26bda1e9f962cf84e96fa315a6b26e9715) (k 7 14 0x2f226d5baa86caae7716c634fd0f0ad2951e5b8ee67a2cd74b2ae9f88f29c96b268b424734fd0fa5d9c4b8349a28f33c7729c97a597416d933f9163992e25c7322e962cab6a1aaaa9b27476ea17b939fc87e4c2128f21ab793a2d4b12752d1e73b3a5429859c9c8b08b314b393d5d0f4cc9fd2c96a97153592e2b3272b329456aa25d0f22f46b1))) (k 7 13 0xbd25291c04d12e4a29418aa7a9a84d5326cc9e02968a09629934468dc63a0a33ba652d36484a039d2149690aad9485ca930923ad13650d4052da684051651d5c8eaca8aa1464cb4d9b0adc948bd93a462c2a4aae59cb65eca4d150458b663a28cb12c2a8d2ccd8aa1ac1)))) (br 89 (k 7 15 0x49d234d5294b51d534ad199b9a9e5ed5f2dca71cd2326aa3a8a9e99b4f0b7a7a5f7f59e1e4bd572dd6b1625c9a28484327d935ec7364dcc399177f12e5ec73b9abf5b938b751d2f55c16e7f649273987f49c734f73373127399177f19911cfebfe2e67250c13f85bccd6f43d5f398c12dd2e25e6096f2751ece12fa4aa2a3a7b27516b7012e65254d5142dee67f939164b92f53e7f0d) (k 7 14 0x99a9b29455234bc12e91d5d1e2c48b1cca326e662ceb128ccd87c9443d574ce4aa6a5f3d1824ce2297c045192f51d6352ca38692914d94a2a97c369e4be7a3072764d7b25e5bd8d4728c2f6674f92897c3c86a1f3f07f61e664ba1e9fd3f1621f67bf93343c13f27a4a7a5ec4065f0fb1abea7a8ea5d9ee6a727e12a4967b2721a9ed2c9ecfd362225ea7b2712f86cfd4f5b))))
(br 165
(br 153 (br 143 (k 5 14 0xa745c535119bd44a4a12c695ad4a7ab9946a78830dcafa8adc97946c51075f29280a223069b27) (k 7 14 0xb722e40531ab87e6788bc353d5ba2c9399e5b16e9aa4e57a2e9ea9c6c95e96851a6c476c2b749d516095a1468f2bcb70a35ba9c526c2b9ab7272e6b0d4416ea32bcee5cd12c506b2c517338772149f33d1643c8551a6e224448aa3a88aa727316ae22a8bab76d0d92f549c38bd524ceaba6d519ccdc22d8f27d369e89b3b931ab8671114591133a3d6155e6e222b78eea3539112dc8329e1f4f)) (k 5 13 0x86b053953d2f01aeae479068b16c9ca5e735b8b7af8b74bd87a898a2dd471f))
(br 169
(br 153 (br 167 (k 5 10 0x27add2f0cf222b7518a33fa6c5988e26c2f56c47222b347c835ba8e8b) (br 143 (k 5 9 0x9188e41add350bbc8ccae6d6e53a6e15a830d73793dac889a25696e92a5f5b) (k 7 14 0x8f4bcb715e3f92745f364f70eafa9c4799e45cfe9b03a99ecd1acb159a0a1712f6b22b6ea82a7a6b18b8b27ab3b58b31aca3414888ad3456e46e2c359661ad6e469476b458ddb26abaf64153db59fc45c474787ec9afe2c53d6ed6ebd9054f6d68b0b78aaba5ecb757e72a34d849d514f4c5359368f0a6a2ecd2c6226c95eb708f2dc5b22e222cd3d579eeb737))) (k 5 10 0x1270a6e5e4e9f95e4959f3753c55d37b5adf1f24f5b))
(br 173
(br 75
(k 0 0 0x0)
(br 153 (br 151 (k 6 10 0x8e4795e4053dab9235bacc8e96e5ccaf18a9a96f695564a86a9c0ee6b13c5b2bd73bb9735b8b35ceaf1f) (br 158 (k 4 6 0x8ea0a45e2ab72468aa3b3921325) (br 130 (k 7 14 0x1270f649d1f112a2ceadeaea4e5bd5d33527a6888acca723c9bc9adc54527d38ce3d8cd49e9a29c6723f26c12caa496d4d55149e225949ac45825255b7505b1ecab39dfc4063e6ca9288a7f6b1112a2bd0a7bda4ed99ba9ea49499896324d4986ce498a4e5b55149e6e5452745e3f57) (br 102 (br 61 (k 5 9 0x55d372bccf0b7314cf9b9dc6b1559b8d68f20c57aca88a9286a2ea7) (br 91 (k 7 15 0x13f02f9bb36c3906919fc370aca2f1149e6e8fa9223a464313c0fe59b0f1155e6e45e3e29d179396c2c5019b9062386e16280cdc862793747c4720cb32d92c18a58cdd7357cee47906af157274b32166e2649bd351757e3e8b) (k 5 10 0xb7372224295e14e7f0dd1722e433586b45c9e3988fc9c5518c599c5172cb5f4d5168f))) (k 6 10 0xb9c44a4a0257adc444421dce4ad10143672ab98b8893721a8ea22b324a88decabcfd17baac44d94ea7911426924452731f399b95f5dd274de4b59))))) (k 7 13 0x2ae98a5292c7c2eb5745a2e67e6f152cd452a262c242deaf872137b11735856add16599576f1575b94d60865ed6a6d5cd9475099c823d7a57cbd57598a6b04abadd3913cab94d5e90a8b1575b96d3727)))
(br 143
(br 153 (br 69 (k 6 15 0x6b404ab93e51c8dd3cbb86cdb7665d06b757c3456ec3aaf5114d2cc8361d5fc2abb270bbcdca4d5ea28ba6a016b7846a7c8c471573584623cdc58d9f55e6ea7a3c92a0d6f8b) (k 5 12 0x3fc9c47545233b96e6b0d65b28c24e6b3f88649cb657acc3379719a51d5d6f5baa24f64e9f)) (k 5 10 0xb78eceeb751b0e9ba2f630b32ae8b5787f16357adc8d35b0e2bedf6b))
(br 153
(br 167 (br 85 (k 4 8 0x19a9ea0a416ae2ce5e7f1cc57d353b876a3) (k 7 15 0x15147adc8d20cb34d461d6f5b99e61c4f4784723c2b13d09eae23a6e3f29cfe60c9f22cce163113054d87911435052aa42adf3f20a556b28b11d446738f5188ab26b7a729ad650518c8292a9f08b5ba8eb32738fdd8cf27c7f27242a8c53c3f569b0762dd6643c5b91f59088a3d627f24a80a1a5be22a32549ca23054da5f7b)) (br 155 (br 189 (k 7 13 0x22cab26c3b9ec2dc88a6e724e4a4a8f114962a0d76b1ece6aea8c136d92bd499ca4a28e93aa26b88ac4628b618a3d9dc3bb4a84d84892b457a4a96a9cd615a6b2aca7c586b1579f60d661fca32225b8ee8b9eee6cd2ba66a1e8ea4e2bca8af44db64b2a9ab8a6284aa286d26724fca6dad635462305) (br 197 (k 6 13 0x19a3d9fc5595aaf28c8b0ee4793e9f96655d9758c3b9acb345adc878abce515576da9b20a9e851f0aaaa1b2948d259c8c2496ba1fca322d9b51115336222c4cd4f64ac5) (br 85 (k 6 13 0xc787631a2f5f544c50ee4f8772717c15e7727e4ea8866a4f114f58a6b09f06bb5b26773f8b639876a70feaf98a0fe35c9cc557ed645acc828b95892a9b) (br 77 (k 7 12 0x5393f054f4b127a3b18c9ca2292911c9917478f649d5f314b34fc9fb59fc82a7b0f2ae55e2292afe496bea38c1db44297a88a1b2757c938565b8cc9fb5a2cc791121516ae8c58a95d4567ea31169388b49d62cf927526b2319274e463c79054fa2fbb) (k 6 15 0x18f1255b8abde59d575314342793925628454a7404ee47adc9eab266b15274f8494ee4fc9cc5db96d9f9ac2dc55cee4297ab2b3a88a6286c9cd68b18a0acb79395e16e86c9d5f458c52dcf6b3))))) (k 5 9 0x39adcaf51c80a9c770fe218b749cb62b52557dacbbb0ea3aae1fd2f13c5b5ee4eab21e9b)))
(k 6 14 0x2f70f2929eae667b572704564a9fd5d3655d3c558f65ed8f59d3616ea35ec51aad6b9f96b0b59aceea316c7bb196b3393f398336f757458609667f23c4f60a8aab54d2de4e578a34959f37))))))))))))
(br 104
(br 130
(br 137
(br 168 (k 6 10 0x56cbb0faa1966ab0442ed2eaba6e3b1246692a2625d434cd1b4b33289f2ecb3468d92cd032bd56c1) (br 136 (k 7 14 0x52559515313243255e4f92e4d8aa364c64a54d3893f46c9bcccfe25d1b7b14d53d575655d526668da56978c99173333e636d09bb348b99aba4baae266a4a5298abc97a5866ccd3725d2f3667e4fe374311f4a4cf3663657a6ea598745e663667f35) (br 106 (k 6 12 0x43d5747c54abc33ca74d88fc74ad5496d5351a22e87492bea182e95aa926d4398dc4434ad236636911aa1a1f6115752d0f98d648f95f01) (br 141 (k 6 15 0x5753559ca5a8a9ed5d0308524c4740cbb26a5890a3da5cadcb89719f0e50d1fabacf49292b3aeeabd649499ed92aec7b028f9b301) (k 6 13 0x13347cb1a1d24a1dad6156499a1f014a44c69b5714e3baae9ba5226b4928aa1ca5332f2666795f4d63e8a95747d0394929ac9b2266aca529aabcd955d0f157a6c5602c1)))))
(br 149
(br 151 (k 7 11 0x4055b16d53aa42a5013654f7b14f3514b53d0c54af69aa8667041a1ea75491b9a93f22d63a1d9c8f93d8195e43ca720c7612ec12cc80c8d5b2a9031b28094f0fb98972f72921a91cf55b9fadc94ab737) (br 141 (k 7 15 0x5dd6ca1ca4b6abaa6a530114e5bccc1628f26e4e14a588e28f8b88326d6e6789f94a6080e498bf6723ba9296b743d4ed91666787310c7f5394b11d6e19a910c194ac2a0a124cd15214bc7cb79418f95f5ee5249cb79ec0c3768911d4f5ed2e2cd431f51f11f4edb8afa6ab6af697c38a720cce47c999b29ecfd4d27ea2da56f49) (br 106 (k 6 12 0x20c2a56e3792e57aec890932be66a7222a4a0657b3c49a06a4cf4a4a230115225caf5b901485092feb5d9c492de4e4ce871f) (br 136 (k 7 13 0x81a664cd0146db44bb4e25ed65ec38e24cea926e19f414c466d353fb584496280a2c80d9ccd43d1e19b4dbfc9c9b92e93a1252d274cf761b30f49d33bfcd44c61e3667e45c2ad4f9719b7722e661b34d4fd3193d0c568ca36a62869924d5431215a6b6bb24cc6a9a86b651f4075e5a50f3651f406c221e90ca51f36501ca84743cc912e64a6c80acef6b7) (br 96 (k 7 15 0x4dd1746936505314059d93a6a8f0974d91acbada54a4e29d2765d6d47e9c4c95240d1f365013c880d34ca2cc9b4badc29d1725cf6203274d51e364a747c4692232ccd294056f8913343e824ce625360294dfcaf90147d6eb690193a6a5056956493c8501a6dd42034d6c8d257a068fdac80a52429296c9334a63f43) (k 7 14 0x17290ab2a49848fa66459353d243011265391729c6f57a928fd0c9994e94a92809294cd015793f48db248e3e2f2b4ab290a933329c99b62b4ab2a4cf4514b9aca9290b64999b2b4a42a4c7d01a69311b252e3e80d36c2b7))))))
(br 141
(k 7 14 0xb5add5f26691a2248db2a4d0cc0a22a489336549a1a6ca1a9c29ece348a0c9d2f4ce22c0acc378b7ddebea5b2e4d55fc395fb398752c67d7eae57cafd055352c52e8284d35434d44ccf64e1747353cd3a9e793249a85d1cd4faf96c4725e9e936a1a4f4b5b88d2dc5f5f47d4f4cd27a978c1445212666a891124713dbbb0e939cc94a869ea5f4f1662fa7d2f1f)
(br 129
(k 7 13 0x12f252534c12b48f98a475b262879319fa4697aceb32634f29b4929a979ab3d2222e8fa2eca75fd755855a60a5e29d51a6894c44d54be1b372be9388b1269b136ade2c1151e4daed4b14b98a92324975bea293d34325632eeaf6b137a6d856e2a33349ca0a9b3729b314a498d85824cd374f4ada6e5cd05611459ea8299d249ba4f096a8ab94f6b2ed4b0a75db56c5916a5ade5f1f)
(br 145
(k 7 15 0x878b133e63431b2a49aa292a7d346aa9e9398a7a21f01a1a6c4995eb315e50d2f6c95b16f334a4b198cdc14593a7e87d96862cd5e2b7434dcc14bdb30d14b0eca5d5c516aecfadebb1ccaf25d6e166b7b593352d51405295ac99c55824ccaf6a95b16f4b1675b92ebb9788bd2c57d5e871f)
(br 165
(br 161 (k 7 15 0xbbab68aaa3274f5354a52f15eaba9208aad88a9b3122aa69274a59e45eb6292ab9633333d2954488a3b5b98cdc94a7a589292c55e2676549893b98a0ccc99ca62225cc14449bcbdb30d0b60ee4de3c3be8c4f45c9f4b82d9dc4f45c9f9992724e158d7a309c4f19235c5c35a7d5e2bc272dccf25c99a8b272ca44a9f5727c3b92e9393e230bcab93e4716e56a6cab9ad171f) (k 6 11 0x21b114bd575253d4042a6bdc44b6d5d4998a02a8cdcaba5f4f0b73995e2b6b761d164d8889ad7356e4e15ed53256b4bea256ebf1f))
(br 169
(k 6 10 0x1015ee23371519babf1f53c62d6b9bd5d2f27a97856a3b1533d3d98851622b99b3274d5578084ded616eb72755e3f43)
(br 173
(br 153 (br 143 (k 6 14 0x939fcbb13e1fcee26a9f1353f9dee61ee2e1dc6e2788b2eeae9396daf1272de1c88a12ab8a6aee9f2ce4e506a33716e6aa875f) (k 7 15 0x2e6b753cd55aca09572f1562829fcc54e479275990da7c44d91272ad375718f4fdaf989af889b2ab93155abf4329b491655ad5798a5f3d12913f5ec665ed87ddcc62211598b3f11c7893c46e66c921abcdc4f87f2ad36a791e25293c44d99b9115256701)) (k 5 9 0x10926e5151553622aba6228a8b1ac9bb365b8fc9c889574454949e633f))
(br 177 (k 5 9 0x55afeb69722668f20d8b5ae024cc33d5e6cae70d9bd0c9383b1ae662668b25f161ac5f6bd771f) (br 181 (k 6 9 0x444af2223554d2f71198a1b3704f22c45e1d3757f1e49d5f4dd671f24e5a61e43d1d21f732528ea9b4915ab6a9b1198887b6573266b7c461a29daf57caaa92aecdc574d99bb37275be3f43) (br 93 (k 5 9 0x364acc4488827c3b13ee65da6c7c45e3e55d5d2f) (br 143 (k 4 9 0x7f2d91b332ae16e3db0ed7a6e8b99e2d73) (br 185 (k 6 9 0x1372669fa6ea7133889b2ab9579395eab098e6dbb5ee66868a1ace86e6d7b9393133c609b3334361e9b) (k 7 12 0x252998ad98d0d4f4f42be870d14f88898cdeae12e9b49d29056a14932db11525373109743d370da1e6c4d52f327314361e43ede9f89b202ab9019ba2c59956af99e2c9ba2297899a529b0ab25d373121e579b255a9c9992933d33988a64053333caf5994f3706b2ac9b24eca6c9375bd3f88c36877b))))))))))))))
(br 100
(br 136
(br 137 (k 6 12 0x1675799c5745c7717657a9c214be45a4a9710b579164be1c25e86b689762a177d1bf5f5254ba1773147b6af6a1a1737) (k 7 13 0x15b14d476633742c99a1f2b14a8aa6698a5610f53a2ea3cad1f359474551f42cf34b2168f90b47d2a3cd9c8f98a255128a93713b25436e243444a2a99c191518a549ec5292a8f55893d757d2630d4de532f0c52de1a928992ad29536561670d47d2585a372108f4ea3e2de1a11faeafa8ba342a4f69d4365223d56b1))
(br 141 (br 129 (k 4 7 0x11d4c51526294c7ca7a5659a3e58c94b4abf13) (br 142 (k 0 0 0x0) (k 7 15 0x46c952109092a9ec958f5fc92a13674d9154a45324b4926e86162b70dd4725d66457028509ea2ac0a152e53c4c99a6294929a3a4e53cac2e3419ea6658a2697a724f61257cafc56622c65234ac562429c8d314b7a6939bea8b5f42e424844693ab109d4b93f134f64b1f))) (br 106 (br 129 (k 4 7 0x8f9671d2b297c951543513) (k 7 15 0x4c498a6f154367a97859ccd2b1acb742e42278a942c7189abc3a8fe4494e772865496e8592344d0b5d89f23c5496eaf998af938599361989e3c8d64ab0697ccd0b3f92f4852f1f1218fa2622715988bb4550b4ae1285)) (br 91 (k 7 15 0x29c52cb14be3a52d832c52f989239494d4be2a173a68fb3390c7c8a94e8fd0c2eeae49d338f95ea491f91a173d27a8a9159893d4565212e5dc7caf8ea43372724a65e90a9a12eaf40e3b2b162b3a5ebeab22132f22e84d6521a6ada25e26c2d4a56290acc8fa5c5f23e90a1e7b4690b2664b97691a171f0baaf5248f9367a26693c7c58a5f032be3b252562c66e2bc99a16bb52c9749e3e13653ac6070d) (br 76 (k 6 13 0x59d2f50c027d2d5e81a6f1d9cc4c8eca52b12f42e3e89c848590b49e3e0d71fa18afb98948826289e93cbd1381c344b8b325d0a49c978f8959672f2551325e0623acaab25d27a6b217134855f25) (k 7 14 0x2ce1a42d219babc29c97578d32b5255728685c7c26c9125cee4e8972ee3e1ac8122447e1ab6a7a8e93ab14855e2a4af09f2a4afa69345485118c9122ca95793e8b9153169a5d13e1ad5e5496225d729d16254a350b25))))))
(br 135
(br 136
(br 149 (k 7 13 0x1355955524225d564cd32949255562f6913548706ca93714a60adc97948972be2f771a55e5915a55d94b064caaa92cfc2adb28ba662c52f25653311592caaad04accc5353c83da0c5f1aca74a84d9669d1b44eab56219c7b46e42cf) (k 7 13 0x52d4f46d33266b314f85aa616e33956a3d3e67251622db3351eb233c5bcce96455479798d2c4c516660c2c66c551714158ab2cf92d0c0d2b14bc9533616b1aa64a606334b19993323ab14bd4b2dac6c0e633729e2cc4de969799b1524a14eb3aad535c65f6924e9aa4acfa1866acca5304cf858b350d414be3701))
(br 108
(k 6 11 0x1314dc29d2e9bcad1311a44e3a86b044f5374751522a9ec3501a193729e5e4deaeb725690a5253d673063a4752933e264f509486031b)
(br 129 (br 106 (k 2 2 0x4ad13) (br 91 (k 4 6 0x21b3726ca70a71e64a9892f2b) (br 96 (k 3 3 0x45492c2c89aaecf) (k 7 15 0x162be842d1eb1ac91a2349b2acb35dc95a5d172baaaab297a7a66cdd1394c94a7c7423cb3a7885c966e89d5c544a8d657d19f4192833aee2ba6e8bc9497949418a9138e9134deae991275061a454cf2348bca64aad)))) (br 87 (k 6 13 0xd5958b63d8d5a5a16a7256b31ab13115294b34788f3d9292955a0cf3729d176a885a67234c4a54547b217375ba0c0994c65e609aaa79590659a46264c189a5c45d674ad1e44d82ab) (br 171 (k 5 8 0x92a7b4f50d314dc94ab31321642d6611e4dc9515a190b58d5352e6e12e4fc962685) (br 164 (k 7 14 0x44d3d4c425d329486d574ea2a47946c9457d6267ae252c2492c548aa628494f54d2316e6792f2b59d4312f139288b25d434c52b4dd1397867a5ca1ade366916e25d66a1a4eb3a6e899014c50911542d6eb3a4f253049392f2f16e33b0eb3c6cd23f09f5695f5b98225246c9452c251542934262b749c97a19254069e9ba262cc92a2b434dc8ac4d0a5b) (k 5 8 0x131262a0ab244c352112b4cd1397ca49ea62a19ab09)))))))
(br 145
(br 85
(k 6 13 0x9749c9c95e81a655712b43533431ec0778598a4da3c978195e2bcf7250972ee926c8cd25ccf8188f57b0450eae6ca071b12781a2e4f8eead)
(br 70
(br 103 (k 5 8 0x9511e8d95ab1202a7a3a8fa574b29e59a6e86a568dc8513) (br 75 (k 5 8 0x40c8547a275b1292c56689a4c426b63d936a5a071f10a34921254b14da26bb) (br 71 (k 6 9 0x24e9bd2449a676508bd3d375dd5caba4e8da14771172aeb75dc7c4ce4a95a62496524ae3a2c61b03) (br 55 (k 1 1 0x77) (br 59 (k 5 9 0x125405362c50316c73599339b8b11173316c738fadd13) (k 7 15 0x11723e418b29b28b4dc359371f99a7e2cd3726e4e15b1f27c8f9b2239262791636a6c958da4da0d7653c85d0ca1a9e4dc04d98d892b344cac52f08b4a9629b81adc059b352b499b24dc0d6e10159ade364597c1e486a6e95a37212c53624cd941a2667))))))
(br 60 (k 6 13 0x912148f27ccf19e4f9dc262b723e36679769336445a968d8b135499368d55343ba068fc75414d5314268a136b727cb948913909b297) (br 55 (k 5 8 0x2bc42c7b579dd27093478ee6cc6c62a4e549362cc9b608956aa3697) (br 50 (k 6 11 0x33c5b99e4fa14770cf5da4c3b95a6a8511ed6eaf3648ea1a2ec8ea6a3aac65e11eb1ac847a36b1a589d4a9290eab14759a0b34a501434e25498a993062697) (br 45 (k 6 11 0x1168d9762a4912ed266cadc4d99c2556e7733ca196642c5dcdd6eaf1262b862aeccf1de6e2f881a96b7354778f89793c2deb6b13345719a9ec7d661d5212c53627f434bc9fc94629462697) (br 40 (k 6 14 0x676057355d6e85134cf27c3399e4f9dc4ad1333d769328a9ba62598b75153745e5689abc5ba3689b6489a965da36132b1254cd44e8a49cc544cda166b749d13909b297) (br 30 (k 6 12 0x935b99ebb46c8b1dc73113ab96936a8a99abcd91668982c6831d4a53143509a28b144cc536957908c12ddb297) (br 160 (k 7 12 0x8555c7712b33d769325267a2e2eccf9ba8659abcd910d9786d3656223cb366897c364297292ab99e4f8ee4993750cb3579b225447a3e59b346cac5214b8a49b91ba1936598cf95886cbc54b3445d6eb14852e330ee498cf579b225459b34369b2b14852e47) (k 7 13 0x3b9b28b4fc2b54a6a962af06d5ba926c95e67aed1b2264a4a5668cd58a5c4cd93578772bcd945a3655d490fc6933caf365761b49d18acd4b95733c9f1dc93162af3649092a5891f2cd9a971486c8ee4f95f290fd1733c33521116525292533d1b589aa9719d542b4b7578d95da36176cd2c52e1dc6a99eaf3644a8a524d9a58a5eaa47))))))))))
(br 155
(br 70
(k 7 13 0x56982939fd664d8bb2b54e03dcad9a92aed1f1119a54a4e39916771329789b60b642cd32568bb3351e1e50d60c0cac8cf43696444b75894b4fd9a9786293594a02a3c445392ad99585bafa92c4492a1288ac447d2f929e606485574fd034bc47e96aba069fc462697)
(br 65
(k 6 13 0xcf29d76399162ec8b1188f29c7f1115a4d1163d9dc435434cb642947b47abc2ae66a5e5bad8cf459362bc9298367e7ebb22c978a733d5f639590d1b253cac95a63831b2bb33e9627f114be2697)
(br 60 (k 7 14 0x1335ed6355c9596647c9cfe5d8e623c9f44d171113342d133f8b63987f4bc8f459dc1958297b6498a2284c0c55d16158e6336f6157571eec69789cc7c53cc6969f8a3c448894ed9216564952b4c50924b11818a1c462697) (br 55 (k 5 9 0x9526c818eead1165da3cc12b223acfa588f58a5e11e4da54b195911304d58186514c671ee2697) (br 50 (k 6 11 0x1031028eb342ec752b499479124eac453a56988f618d1e9507f27e22979114d58240d5b130da4ea562dc3b9ed6b2acbb52c479672b5891f51ca74ad9a4a4994462697) (br 45 (k 7 12 0x11140e1a0f629abd0389a645d95f2f07726e1614e4d9669981c94146269083f9dcb329d9ac10a7a1aa6c18991ecb7445629ea5e0b15a54e4dd0e9647c7f111a5a4ea766a422d2c150c81cbc6691711059b14a988a5e609462697) (br 40 (k 7 12 0x2cccd4bc4a99a15d2ca28fe9799a7b0c54a9626688f2a4be59cac958b758c0ca195262c4cab9113d8a7a18a642d43979114cd0b40d2b29e4a06d314ee2f8a6992e4ce4bc459764ba552118ab147854c4d21608459dc47c0d5aab) (br 160 (k 6 10 0x1ecad0c54796653b34a1aaa5cac492cf42c258c2ca981a872f484b1abaa88afa2a4e9f93d4be06335274be8697) (br 170 (k 6 11 0x5dc44458e67725e2959a4ac0cd915740e4a88a561f4ce1dcf61f58229abc14b0d5749d5894947d9a9787d2c53d4bc952caa4b36563560697) (k 7 15 0x19a54c44d958c99d5d4b1668b1b2bb07729d9a97a262b5625cc0c2c52147876158c65498a44a2629abc898ab2ed2b66962970693647399976227114a4b12e60616290a3cc52251314d5e183134ad034b91c06e9093e7f1663ba2c47aed27889b20c549d1e3729c1d2e60618a449624a8dc5344c1d27d5e23e0e93ecd2226ccac4456303286548cd5f62240e5e60c4d2e3d))))))))))
(br 170
(k 6 12 0x10328653937014f4a7cc4888976c9114360657cac63521366229aa5222b4922b0344485a06af92a7a98a1a4cca4c6e0341)
(br 175
(k 5 10 0x4ac14f4b6c91eab91381c6cab91b8195f2524286a6244c8f26ca7a5b04a588b3b92b44e06ad)
(br 180 (k 6 11 0x2ce8bc452920685a8655d038dc9459e2294a4b3120657c344ae2292a364456556c0440d4e46d774b822e2256a371320657cae8e4ad0b405212431bb38bb46caf40e2e22a56c4eaf4b) (br 185 (k 7 14 0x59c95b0486a569913188a3d6b2268195f4d55c4b95f432572f0eeaba065dab425693c0d5b42d439289740c492078b55cbb14c939764f97495a9ea199c6ca6292a1a8f8892f4a521287254c50d608938e65dc45571dc86c0d5b41) (br 190 (k 6 11 0x42c6cc6c5263642e0725434242a759d17888a725d478188357caca7a9225c59c9747abd4955e869e867a7f1128662c6c9a91a4da16c12b62614f0322641abe574b) (br 195 (k 6 15 0x12b14e59a6251c3fc5ca5a9c909169795c455708f1bc671cc8b1fc9795a7a23d41306624be1ad9136598244d933976a749c9795c0c40d4e4bc4c3068241a26af) (br 200 (k 7 13 0x13f4d5294849ac6c90b05152b48888f6c8a98195f2b15b3d13336622b291357c0425e22b2a0657c3481a3610b3b8b7572bd11a1890a6711222d92229ea7294a4b03106af958a1c4425e5659c0e1a0a6c597693acf115944cabe0341) (br 160 (br 87 (k 4 9 0x80a3cc52556756c6294c929dc83) (k 7 15 0x167242971314ad255392b4c48b4968e2732b4962e4ad31287255fe4eb3c4425d2759e22598f65b1498d9271fd9fa188b4c53d43666771276354527290a672b4c50d88d9411545d0b3b8b74392a235722249d2f46e029e8c14a51598b6442d31a7a7a868a893685a9c9722292c9e5703)) (k 6 10 0x182d912a3b90689abd4915285c0d5711e264c12b6269e9113650395911222d9809e489a5625c8f88888a652f46cc112e8da3db2ab888cad4f434a8c4e068d))))))))))))))
(br 128
(br 98
(br 135
(k 7 15 0x12d2bc58af42cec225e572f256298be359661a4d947c4424c48af5113651f1b17a2f6366c846ac49588853a6f0b52c59d844ba472b97a645788d1e495a16974554e2f84ba2ab11e4b947a262f46944536a305e8a23291a6917a4699e9196729424b5488ab25a67a6291ca4b54087f2acb54c8b32d55225b152ccaba36cf29cf2ad08323ca74dca24ac8f16d1b26d2e222731fc8325c5b46c9b59a2ab7)
(br 90
(k 7 12 0xba3ca3c712dcad24a5b95b351b28d1225ca4a3c8ad4087928d1b291239689316d1f4b66a4bd5725f2da08ad16757606b2113979469748d1b6ca645f56dabaca33a8d5b63e36a1a33d234c65a28c8f44d5eb112a5196225a9733cb34c8cf2cd5225c54cc5b311)
(br 85
(k 6 14 0x2f4d94b99a364bd5d8b157a3c5eae657c944a869255025e93a2556225d53110ee25e2225d1548d1b6ca6457891a168da5c952bc9f3b8a62f8b11e4d94791150d1b89a8c4e932ad)
(br 145 (br 75 (k 5 8 0x2565d8f62ed472f11e59a9e95936b72ae5d95e96c94a7b0a2f52d4d9671b) (br 60 (k 4 7 0x4952f49d4b1664dc6c46aeca3) (k 7 15 0x57977412836924f2d0b35ba6e176ad26e4e1b8ee8d0a32bd6e9b86e2b89b938a48da4e2ecaf5b9463315e3651a3d24a9796e8d91c8d95e5d8b75194449d4f2ec9b5ba365196c569325b9468d99415c77569466f))) (br 150 (br 65 (k 4 7 0x1a49936432ae6a7911496563b93697) (br 60 (k 4 6 0x66d35312cc66b3c1a8e2364774ca4a97) (br 55 (k 4 8 0x1621a4d946a8c25db25895234c4525162ad) (k 7 15 0x12919b492c43db641ee2a67966990e228cb76c96209b494ea88962a31ed525c8a329e4fc4cb14ca5c49d226695e5d8d92e4994bd252dd2e470d22ed326c8992e489b652e51092348bb4c8a3485136c88d9dcb344c9b4b96c244d24c9b21525ca8c88c4c5cac454b352e65)))) (k 5 10 0x16e26e8b5709b9299a5bc9c88a4f2b54c95d2c2f67b3bae6146771465ba5a1628d4b4dd0d13))))))
(br 92
(br 88 (k 0 0 0x0) (br 148 (k 0 0 0x0) (br 106 (k 7 13 0x55d2742d2b1165d88b9328da8d2123e954b847d2e3f145171d4f3230ad3c92e2367f29c97afada25c8da667fa188b16c7911697939573651f20c975bc1493a36268aba4e8d9fc57224613b91f2d87524e4dc1499498a527c90a0a976cad495a2629d1b4ad1342db244cb3ab88d9fd2742d7b0f) (k 7 15 0xc12dc99a4e8d97145cab25a3c8fa975189acb45592f4d1f5825ba9493893a3e3621aa94d429f16baa67432672f46d461e465136975b92109a449223296a4a83a1ecb496ab29ca4229e9a5d4358305115a0a6a2ec97a6847aaca0a6a97518a38d8975ba04998de136970feab5190628d0f48e36bd))))
(br 89
(br 106 (k 7 11 0x66a7a4aa369712e4d8a1ded459388b99c1422d7a49c3c1dc9347e0ab515e4584f44d055a887a6f21237054ba641de6e4ba1e25d0f4c9e45cc9b4ae46264891e5135a92313688a3e5ec6c22e4e9596e53cccaf82866adf2b5861ec1) (br 102 (br 85 (k 5 8 0xa71dc4b91a4894e4fb04468c68f07f43e6e1fc8b938eead) (k 7 14 0x8f1ec7316c8b24f230a644a5691c6c30511504a946abc3f94e5ba562dca724c773d89e2dcb623cb7458a1a2c99ded2322241a872b2465b938889824f96e5b8d8ad2348f3055f05286468b657a46898c14f4ad106b78592729c418e6b707f5b99e9b94e399e6560b695886a755cb78dc3c22c91c2c96a471b216535cc7724e9ba472b43d8248446c6c8b4792b216534f56e97)) (k 6 11 0x48e3629e1e991131ad32af2228990f226b58d90f445627b055d0d0b48c8fc6e4eab88897b3725685c9e1e234499bc8357ab42d4feab9168f)))
(br 77
(k 7 12 0x2048d2d41dd5641893a8e9b91c5710e1e4148d5d946cf0388f23bb047b4b85eb26bda5d875bc5e8b70f518ab4ac55c6c3386721a365bc3c43e367f0b782aec82a8c51a5db213a48886338fe938c15d8d94bc15aaa7)
(br 83
(br 106 (k 7 13 0x12724f2b1611ed73a5a174304559a89a24713057a4c85950309304995791b15e4aa34830f690a5db21464aa24d988c3c236b6a247122a992451a2bc7325c711fc67c6e8613ad94e487ace999396b0995654936539a1d2cbba896f05) (br 108 (br 85 (k 6 9 0x254879764ae4e468fe9908d49d674cc6c208449fd4a1fd1b4892a14a46a5d7a8f031995324494d5283fa257ac1) (br 75 (k 5 7 0x608b63bd0c938c14461e7b2ec5365aa0a0a26438b061f2b) (k 7 15 0x294bd0b716ea19e6be11ee6198a3236962748d96e8d2d84a922c113260c54cf3284becf2b44cb38bf1b37c149792b46e0b41256a594b8994ba1cdc1ec8f46cb782a0c0b7306f69ed0cf6444992dcc1959434ac2be86a7a563dc448f306968985be04608e76f52c98aa6370f))) (br 102 (k 7 14 0x4ad0b49cbb4947b23d110a3448b754922224912a43bca52e25cf241cb411aa92c65b4107b4ae665ad33222a1a672b938448b23c9c55f15a25d46a92228d15a97c9e96234b75d8388c7431222dc9cb714648a66a98dc1427e5252b722196244d2b25f4b1525bc6d0b498792c4a4965292cec5aa460854230ca2996e22495112b4a93055e2368f0dec15ec3c56982444ad23d22ab) (k 7 14 0x4995a5ea8c9149c51a4aaf0f64792b42d4688a4a496364b6829720c146af95aa644423a586094b2b5ed264ad7a2d8bd16e1650e261272b4445b8dc3c11aa350e9652d2e296a325e563045b2f4ad4461e4ae4e244879222daa48d49e370512e2d8eeab))))
(br 106 (k 6 14 0x67a354119451212911c4a08ca9922448912939bc790f224d121e532b50af1c6be14689266860f24ca3d1f9396f0516e444bd478bd9b8b7958af2f6270f) (br 103 (br 59 (k 4 6 0x12b44d1f08382932255055a91aaf) (k 7 15 0x52d934899ccd21e8b9cc7f0c6aba2eaf0ce3f976578ae1766741967296bbd0ca1ebd9793a8f2b53c9383d9466f48d5e43c2ba2e5d9ccaf41cdd1b2428592b11195c9d0b5d8e612595a46a1c9d573f94342d4653d218da3c5d95e15d468dc7c45d1124cce3f86e2b95e2ee6ea38934dc55d0d4787a3713)) (k 6 12 0x204b109120c791bcfe2bce22bc9b8c68f47d2b938772bc7920d52244a95bc142dc79958b69e46f4782e902a989c3c445171dcfe25b2b93a16ab))))))))
(br 98
(br 137
(br 136 (br 100 (k 7 15 0x214715da251b1034491a42a8cb30f65d9524887b24546a7048a9d466f12b53c8b96a4c9568926d7617698cdcab51a3c38882959364fd1b4792d5b51d09f5d95685dcc2ad13850a344e5c16cab1f51205d3c1351a4126cbe2acbca6c4dd3d2b25a53a88b4d153f253034b64a9703359d2544b2e27f3729c9745e56af) (br 90 (k 6 9 0x13e57d2ca5d5c29b554c8336c95297129624b1aac5c544334952eb39316cd4d545358bcb440cbb3f93e6795e26cabd452f37) (k 7 13 0x59a64d925642d2b9f92b818b1264a930a86ca4a8866d99685f5452b0d92faa32d496aa0a726ea33764c53eeea6a622ee6e4d97ccda5a5c958bb1124da5e5a830952c89721a7b2cd320fe9930859a64d25a4512350211e58cdc9745d124fd312634b6c8c88af25e966503719c979bda5522429595b4b0afa5ac4a5b66aa12e25ef259a65311622392e8912e98b6497aa65aab))) (br 86 (k 3 4 0x43cb521e91ac521) (br 144 (k 7 14 0x28d1757a5a2ed338fb24bd5653521e43d7a8f853b4eb159e5a5a88ea5d6727d2d14f1f64896a9db31b10f334b94b90f2b88516c93364ce4b4fe4f92d2f55992d5c2f61e9696a1345b1594952d4b8ce8ba149eabd934d48d37) (br 108 (k 5 8 0x48d3797c7451c545452997a2a991514be3a4cd5c488855d6631b) (k 7 14 0x86966ada2b292528aa8c9791594d5c8a92f546534d1712c45aaa61e4564640d1f0f685843ca31d65529a88a79129ea46e214c894ace229c8f58d259325042a5b1d49592ac92d45492a2b2958c6c8ea523251d9792f8a91554842cbd5758825ca7649631d8d85745ca908f215924889729d7254dcc87a479709697a971fccf518c942842a5a8fb24b147a6e4b31)))))
(br 134
(br 136
(br 100 (k 7 13 0x12b05f4796e5f4b717cd74b12b6707f2d49d254da52d753d93350d2b9884795f4b4489596f4b4ba8c59a7e25cb356d31b8b069588f23a9928d56296a7e0549293bd297a94c6532f27e598a6adc8959d25958892ce672111e1234b4c52d94a2eb1) (br 150 (k 6 10 0x224d9252a919abea64549b22a4d9b2899224a9366faab2d267966229692cefab50972cd32166991a489204b15595994a2e8d) (br 160 (k 5 8 0xbb28d32264d2266991a50228cbb51552ab121254a34c899588bb51552b5) (br 90 (k 6 11 0x14743121ad9072b1469b15294c7c3b9129593626c8f519312448297a42243594c54558cdc1373751a4369) (k 7 15 0xd24792a40b0a4b9b23790656cdcd28535c46ce955665059a64892c4d919a58a5caca3a928f66e1b2ab41df494a9a8b85128c4b966991a48920451ac5568d0a95199a90866a4225d67a59469914b4c9a4082bccdc654c91a8114654a244dc8f51b655769)))))
(br 146 (k 7 13 0x24641a6655ac4b520657a930f504234b54b54158cc45aa82a4a3e96ae481a3e13251a4499d841eca348952b1a49230a751c0d2d988a34b54947e82c92d216294a632346898a3b375592956457cdd6a8790347d930924e324934b6565366721) (br 151 (br 86 (k 4 5 0x26489246878a355ac4a9) (br 91 (k 6 12 0x4749930643e5242532b125a91a1e23d2ed912d4bae456ca4a42a0c2c6b2ec858d65d8b6e24c51f485495042da694f12e59d8456cb338e757523f4d9491f40d32c9) (br 81 (k 6 11 0x25c40d435ad4b42cef3712352d373b97d3350f4bcac9b92b0ecef1f12b53d47a592b9b847e521fb063a932c94691596881cae1ea7) (br 66 (k 5 8 0x990b14799b4b15e81cdc5ca9a484d94cc8ca58d9266570f2525c9532d) (k 7 14 0x5aac4c911f64a126cd845251f648975cd345251f3b89729d2634858ca509818a7245b2992469ba5a42cbb5aa1e490ab538ee2c48d16266a652e0d7432ce4e530511d444aad9284972a08cd5889340cd94c9742174340d1e43d4e40d439b8d9266566712d6ca121746b6486b588b325a91efc5de4c35a577d59ccd43d327104f3352e4c45a91248c244bae42ad5e348eec916a96b651e7b))))) (k 7 14 0x8343cb515ea58cbb65655f51f958a4a5606c9192b92522559212ac9488b52749184896a5d726c99a48cab25c6ca5b2b0af12f2d64a6e87a9c12e77a58beb7a671f23e6ca5a87a6d4625d0f424d928c94872849b28d2ad0a12eb1204588d64ab24b93641a541425625c9222c32d2bd1f6496112e7112e96a45b2a34794947ca4a3f0923ec9096957515849151b6533431232ad0f5890f2acb584a42ad))))
(br 149
(br 146 (br 136 (k 7 13 0x1035ed3f49cbda7ea3c844aa425195258ad45a937b490222f3758952ab0b74a5774ba66599514ce7e335212a69a2d59f0f0bb43d274cab2a48991a4cf45d6254d042cccf4c89fac512335532d1462fb2f484a34c92d55a528b9674869ac9) (k 7 13 0xb34fccf58c3c58aac1e61e55aa457ad428aa8c0c5baa2b3c3d1758972d0c8ca896257d690792a55694ac48ea1f51a4b2443d23a489ea3aa6d252d64d045e95e1630324d6a163375855617a94ac5515861e545674dcb71c42d6a29110f4fd63a1918b4d45a12076164c2496a925e91b43cbd588adc2d1b64a1321)) (k 6 12 0x2ca58a5f0925f1d2ab112524ca4225d312cd218d8a5e169a2ee97a19438e96d5351d88b245b85c97a588c9b2a831b2b6432d05ec265e94a8723))
(br 152
(br 146 (br 144 (k 4 7 0xa688fd3636c90c9565678dcb4accdd0f) (br 151 (k 5 10 0x545bb9b937a1aacaaa827b2ed5326f5b23eada1f23) (br 88 (k 7 12 0x56cdd275052d0b74dc3c9696a3d9474a51d5592947d11baab33315926cad9babe99a835b25a99d4c2f4ad9b91f968b3a6d6b87c0c94a6625d66a1a6e26e3e40d452b5332beb640d2d2bd0fb389bc0d2dacc8c9999e4794e12e5396ebad3d6648d41ad8c943d2db3a3f1b) (k 7 14 0x4a51104dd6f0324687a5b1b50d9254a1256d5388d9c4551748c5994f0320696c6d921228f214b713c5d1ad7288d641899248a228485caacbb0ab99a06919de6e10a9b8ee96a0620b2499c4444953091752f462b94d899a86c925d0f46d4e12d81a6cbb4cc96a6aa0c6e3ea3)))) (k 6 14 0x28d4d6496ab716264c4410a61edea5d35929aa5288929a0a2a0b9a6c865b1b1925a8c98ea5b030c92c5095ba5f23))
(br 155
(br 146 (br 144 (k 4 5 0x25b112f59516a9699359) (br 160 (k 4 8 0x24eac9925ca530b54d23) (br 136 (k 7 14 0x16d674d57b1cc9aaf6a317b4495a9aabc66c9cbb09bc5983bd89b5d8599756ecd653aacbb1629b8a8b34554d858c91accdadc0cadd4c2d4ab518ab20cb554eb2324b558858a5aab2359b3316245eb21448d66a5e4cd8f49ca3ded6b42ee62acb5568972d5332c5675653743) (br 100 (k 5 9 0x1229eca481252b15848197126d3d58613591032bd1f2c6529ed452d) (br 132 (k 6 15 0x2f53d2aeb5a869791e5196e044478f65f47942946895e4b9b988d4751f2f53640d534ce7a56ac5611612244aa6d3d4b8955a90b26d5350e1e9115e1ecee475298f8972360671) (k 5 8 0x2ac792d487897234b581a3eb121e07b3d5749d818ab5ea3eb9)))))) (k 6 12 0x475414f5354a52d193155342f485d061294a6a96a3b2f2b445d492b6964d94b2ed27858c92c4cd99c4521))
(br 143
(br 145 (k 6 13 0xa0c952d29a496831d0caa5cb723a752f65e12f2bca385ab65dd1533928add5c56d2e8709286a8a124265ed90a32ec5c993034264b29) (br 150 (k 6 14 0x12f3645195a5b889524b50992c4bd4bae427d2e27cb559912c936636534cfa98b933e96534b333e672129aa0941534b929b534ce43251b315) (br 160 (k 6 11 0x1ec54b3c57acc46cf629b1b2f94b49c50d6e88a5f3346e2a858afc6d0b2bd66c90bb5161693893d0e96a992111a58c25112429794d9eb263697) (br 165 (k 5 9 0x1295351d25e486671111b9089d5956d4754d88a1240d1b4be2ac9) (br 175 (k 5 11 0x10904d97651c851d426665a55b2ce1642515485274ce3612f09455334f686c9) (k 7 15 0x90ae5513650926a51a5ea19631124e0b749f5e27c6c85aecaf4192f445095bd2725e5267b1b22293d4c9ea5f4310997963034b9272233340d432531bcd84a9628310b56d1b50e5e58a7a972cf9bbe86958990a128ac6d5b0b397c2d03c38519768bccd5317693c2c97c0ee6c9))))))
(br 144 (k 6 13 0xaf8bdadf73a3810d7b4bdceaec595eb32aeb796729cb3879774f0b12f5593269f1b24e324b524cbd8dd6cadd4c27ab357c88abf4f64888d3e5b33) (br 132 (k 6 9 0xb309ba196959a7ac9192afaac51e169fac6a9ace15a44da53fa1c3ccbae60b12b638cbee6775995a2a34356d3723) (br 136 (br 153 (k 4 5 0x5d4b129e336872d286a7c3d5b) (k 6 15 0x12e59d473995eb30b3879774f1172cca719ca79128f28cad55877224ad3d8679670f4b515858b116ab3a1ea3565374309b2b541a1d6c59d594dab75319e4bd3f599154bd6f33d0ba7ab703)) (k 7 14 0x42c526374340c81a6c40d6e2f4cd4f52eb35889b2cd53231675990b2e454c8d33a7c3c5991da18b357858d6c58ace06544b14b4771129e91bb092d4f6e2a882691a912ac8d96e972a562b3206a9a668da9c3baa2b8d0c4aaea51a7a0b51d655292ad624f4b1b884b8f644a46c22c53da8a6e92c924653cb98d91b2be862cd5b2bc8aa928ea1e96d0ca1a9eb3ab70b10a96c6d9341))))))))))
(br 92
(br 108 (br 160 (k 0 0 0x0) (br 143 (k 5 10 0x2d5231aa60c141637d555694b5054b84da4289b551d4156a1054b8fe99b55070d) (br 134 (k 7 12 0x2c4ab1571d48c3a902b54145a95691a0b4d20a5a952938b585cbc4b491558810e44526d6a204a2226b58e8ba2149582b044b4515351722f234ba1e106914e4c14860a4844da8d0544d6ad520645886a5ab6858b14b5054d8539746b4143aac506b7) (k 6 13 0x23c8325e470a3b39054795f545434ce6e6711d5ad1c60c5c6095c2d5056aa5e51e366f23a8aa462367f82906770d53060a2ed0621f1b55a9c20a98cb47d47582455215454697)))) (br 100 (br 134 (br 129 (k 5 9 0x4ba8d5f095a3f3951c2d271095889b9cadc505321dd2b5ba4f2f10248a82d5) (k 7 13 0x90b54b74bc28c6ba1851d0d4f5396625e265b0a32de164956228d134e90b2c49db29a458933a0a5298a4216e8b1167f1aa971254b89ea3a489fa5c8b12f4b49f3a22aa349cb522a97c7894a2a97a9aa349cb7216d5c09152c50bb988aa7a85b56ca772162d2c696a2dd0ca6a5e8ba594316cb70b68b998a4a429cadcd52cf25938a5a470b49d771f)) (k 7 14 0x4ca9b2f1238ea5aa6c942e8a72c63a4e88e89129d3b25a8a6c4ba5a8fa0612d92a1e978d8ee538a76ad7c1de2a4ba3e4e96247d4e47c9729c5625ca71c88da5d0f238aa47c9729ce3431398ea429781f51d2752e5dd5c4749d4b9776f4ce4a29dab0b)) (k 6 12 0x5ed0b90ad4a7045ad67f18c711165da6c8aded4398c144b52551d4e4d62a90c3c5d92b40c96aaab4a430b29a289328bc8d2e1064ba9cbb47e0a4b5038783f9131f23e81aec49e3e81c2d6b0d)))
(br 108
(k 0 0 0x0)
(br 134
(br 83
(br 89 (br 103 (k 3 4 0x223052ad0f) (br 106 (k 4 7 0xfe9395ec923e1acfe57c1485a5c426570f) (k 6 15 0x3055244c150f2ac9589635a1615f0b1fc379f4a90fa972169f0b69560860a2483234f69e87112f13225594f5210d70525532444230fd1f216af478774451f10d2724e5b0b70343d6ec9))) (k 5 9 0x44922549330519a87a0c26485ac5093059aab2342460a90a12d5))
(br 77 (k 6 13 0x991124444ae4f1f1dcfeb790b48d2e25c5b2de7e0ea82add138184bade1ec915646a1ecf0ab20d0943c992a4bb28d9ead) (br 89 (br 103 (k 6 11 0x57a0650e4f052ae22a948466c243f8b64592d22254c15239391140c8e414ae22d033b90349d37a3a1eb1) (br 106 (k 5 9 0x87c9cb70c11ac2b3f93d44d212bcf695c7c60a4284c5415ec9266425c6230b) (br 100 (k 7 15 0x92cb4459dd392bd1f0ab8a9272bd1f40e16308af15c773587747d0358b040fe692bd1f1dd1e7b242899278f8938a7292ac8f8587b2ac8f58c4448495859215653d44d05255122bcd6991163da564ba0611b29282909d61622c7b42e2a21695a447b43c7f20c7121e2f9069523c85a5c88a1e818ee8b588889328b43cd6b7) (k 5 8 0x14325c25e52b74e482a1e42d56c10c14965256aa40de4bac51f828b12a5571115709)))) (br 106 (k 3 4 0x5aa1f0919f11) (k 7 15 0xa94bd21162445065498250d272a4df052570f1394443942d622c4bb42d828493eab1294b47747e869c92b5ad5b12c51aac9196a55a1f4342c8fc9d8249d0b9089987785aac82a5a8fc9c832d62243c8d24e32907114ca12223131dd52cf)))))
(br 103 (k 4 5 0x1250fe2dac5210b52be6f11) (br 106 (k 4 5 0x1833916a64cc46495b2120b11) (br 100 (k 7 15 0x46cab4fd2e8791b27b29388974688f8ae971bc9f4da2447a224952b1ae662a5118da1e2a606a704ab040ece2854b89726c8d47ac44442f68953c9b2c52f2525490cf43593eae28697d253d9fa6615792abd6f0712553daba5d170b) (k 5 9 0xad2528e88d4a95a82b04525252ad8256c84608ba38a7a56aa41033fcdd5a4de0b11)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, false), (97, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1.main
