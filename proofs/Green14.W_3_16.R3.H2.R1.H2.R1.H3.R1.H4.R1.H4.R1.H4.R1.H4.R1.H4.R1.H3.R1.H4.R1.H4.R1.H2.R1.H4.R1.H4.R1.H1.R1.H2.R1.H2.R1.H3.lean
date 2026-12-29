import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3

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
    ClosedState 115 238 (0x2020040000200000000000000000000000, 0x9ffa0002000000000000000000000000) ∧
    ClosedState 115 238 (0x400020040400000000000000000000000000, 0x1008209ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 91
(br 132
(br 138 (k 6 10 0x247332f63fa6651cdc4fd9c1ab499bd1c4fb1ca497abb98e31d29b395edf246218a6b19266998f9998f27) (br 110 (k 7 14 0x49cdf4dc66c7c5191a234a355a3a1029b98e3e9e4a35e94a1f49bb5c9b82a842d53328d7aaca3a52a0a2f45e9ae65a048e8ee52146bd558d74eaa45597a18e9b8672320c95a3e933e93666b2490a7a4091f4acdf8e99215a43b2c9347e52d1) (br 75 (k 5 9 0x26c8f25469906479461467d2b48720d8a991466998aa1142b1) (br 166 (k 6 10 0x6bac50128492a0250962ad16a4df0631c5fb689ed126e9389c809420e5a25697a3518313c80db5a2510715155a29e0258942a5) (br 82 (k 4 8 0x5870a91ab4669be6ac04b111f6394e69a84a9) (k 7 15 0x27caf1fc870feab11e3f95e4d8cc4f8de1324e2d88e50956931424da8c3ba56832a63b827aa6af3349bb798e2cf1fb18d1bd8c79390c65936629054a5a22a6b3dbcc758d7b49c8619272514d59784d97cd79b9559389c4192651a32a7a564d92f4a5a233443a0a55db43b91663e0c4f142bd218d495a32465015088ca64c9628a12358d0fb5d134ae91ad7974fd335a251))))))
(br 102
(k 7 13 0x7d43486a54a7081124ab8ea2a86b14dd0b249a3e3493958ab212a53956c14cc8448d7712ac141cdd8e86953ccb0ab4c8d2af8a826c834cd460a4b4af1154ca730d54d1f31e42d117a6a9626892543521516b25153349ca2d64f22954d26e8fc8c82b0448d5ab1346730120eb494a4ba2a434ab60a024555347cc768c6448e4a82a1a8ca0e8a9ba47cdd4a94ec9)
(br 107
(br 128 (k 7 15 0x8112aac93a43a3490af5051e4a125a93a2eb1105458bd8ba6ed1aa6b984322f935de8649a66c108350cc197a6e9397c97a6e3062e96a4a2fd34aba9e8ca6e8bac6d1aa6b992f4dd17a188b54e66a509e4d95e1566acbc7f4a4ee4cd37a795753ea723) (br 104 (k 7 14 0x23a86d1c812b5051264a893215524cc9357834a3c8d4146550b04436ae5ef3e4795313efeb3a5e9ba524ce9e93c8c12669e3d9f47893524a1a792141519578ab284956fc541a699926299076f48d1e5bd2724f2f53c3babc8755893132af4b61a465ab07) (br 140 (k 6 12 0x41c41d7a9ac850524282da432ca720c5f1fcf24be0aa545429ca13c8a5908a782b045a9173fa7a6fa5ea924683a2a87) (br 144 (k 7 12 0x294abd64694a4852bc94a1b2d14b4928a374c52b525ac8b09e6d2474a54167254c9d24b6f348290fc47c1692a10a29570750a4652a648688f4a50d1f82612a8f1950d0fc13b985b1e46921426dba3ca4abd40a0ac1) (k 7 13 0x23a92893205fadd48d1511d9692557ac49910d495323490d54849a5b0d284c5496722c50524a990a13ca5e58a0b39b091541492a2a82ce6b2254b141492a6739a891512545434d5a4854d0699a46af2828aa56932f652c1)))))
(br 142
(br 67 (k 6 14 0xdf1be8a9ba839072f8de3f91e8f907454c557b4463a2e8395f2111f17d07455a2929bab11ba8c94ea9) (br 82 (k 4 7 0x639964c9bf211526ac64c1) (br 87 (k 6 12 0x304d11155650748da2345423452954841942d137d8295129464c92a5a2344c9609430528695b1e9384fa7aae3062e345bf211071b50d20529689be9290548d2964982b1) (br 52 (k 5 10 0x1a2790dd4a5a28c9924ba54689825092ea31a3211494a5a2346428c9929b) (br 47 (k 6 11 0x27236a2a6ea52d11565ea526eb244a8f251b048398e6fc6441d92609a2639bf2112748c4324d1e4dd53a78c534468b1e3e09ec16f89348d3e9b) (k 7 13 0x37d15304608da152815cd476e92f4f19228d8230552370d183952485ba8aa524b92360c9c8392e2c4838e28bc86de4dc9b93e9e11ea11dcde2f4934cd234f86a91ec11fa9cc8d0725e3e1026a84ca4e1ac1375be9b0a96e8da142d12a62a6092e17a5308c3320e93a4c60ccd364b0da6ea524b879254a36094b415921026e9be6ab048f9bec91828fb453655))))))
(br 147 (br 82 (k 5 8 0x28465ce458d25292646588629907011966f9a64a9626aaa46a94ec1) (br 67 (k 5 10 0x20a4dcc79192183855d25298a8d36eb44a71ba91a72a90c7919aa6992334dbb01) (k 7 15 0x13334c5692350c146598a330992b5a2549825d12968a541a70725323455a26f894c8d9260ac43795e6fac6d192b22cc71be835145399977b981dc83578de8b09db759c60a7cc79194d41d59515232563bdcd269b0d19092a588bd116639013048b19c472310c8394c3a9328ba4c45e529ba0d366912324d1e4f9be8f84ba0d231929334d5e7d))) (br 77 (k 5 6 0x1424fb1cdd182d518250858d3d921831747da253d1547dbeaf) (br 87 (br 172 (k 5 7 0x48c55b7ccb2f64fc1c69926a1aa7174dc809526f98a6099345) (k 7 14 0x43a424aa96589a469893278ba2a50e4a9f48097a6f98a252c523d82284cb64d1447e02509626f982a525e5894a4650737cc5304c9a2e2c43a2a324d190a9623cc158882a84ad3168b8122a808c91a4a5908c9a2ddc274ab54c68c36423452a438d1404df324c15891937cbd31501304182a182b268b6d14ba7aeeb7865a0cd38f94583a2f63)) (k 5 13 0x11f6594e6ac0416365a7a6f9ba812acc790a02a12a4c1))))))))
(br 106
(br 131
(br 108 (k 5 7 0x10f49254cb2b4408ea588fe22b595451943ae4a5) (br 104 (k 6 10 0x25a9b9335264e8708f8eac2b4ab2415593f91d4550d6fae4969fa9a8a5cb63a868fd50d33acb5c96a2a2972d48c96cbd056ba3b19) (k 6 15 0x294b9087255754145c5513065b595f47d2a238ab50d25e56a1b4f5c92d48d3d0b999a5a8704f2a559306672f415ae2b25284f61132ac8e291d448fb04c9668479bf254d4ac90e66cb63b19)))
(br 111
(br 94
(k 4 7 0x7d18291a7e8ac648cc2470a12ad)
(br 143
(k 6 11 0x1014e5291354e551808e18ca133f21208ca3dd4499a727a6a244a60229d2b84a3aa51c2529732309b3394ec1)
(br 150
(k 7 14 0x24ab15c5610fda4ac25ca4e48e3a525694feb2d12d2476475108991695d5d2f4fd279cb05452568e9254151da6882a269eb5d2f49e4626ca72e58211253c34b92b539528686b30d525399fb848a982979459fca43068e0575c94e56b85452b29ac4e7e35e2b19)
(br 73
(k 7 12 0x3bc8d15152713049f8b18a94a0f22e89e6760a6c438ce2ba0c4751520c9f94a8aa6d0e454d3338ee8924e55d2763c774da3c449279fa466094a951622c47eb4501466ae12a58c8c82962c1296da48cca304a58ab5c44ae6424899188d8a94aad)
(br 164 (br 59 (k 4 5 0xa9162a52548aa6c64952a7) (br 45 (k 5 6 0x2a495294d70c6439729b0634d8875c9ae21d4e85) (br 38 (k 5 9 0x9d2a4a523c951c243ade9b34c8c9fab911a5299258a0a85) (br 31 (k 5 9 0x424a914654ae47120c951524ab5c9fa9a1750d2362a60a6ca7) (br 24 (k 5 8 0xd11c48f10e52a54708c643a6cd30fda38aab91ae4a8555c9362ad4e85) (br 17 (k 4 7 0x9b18c572ac52a1c4a8ae5c8964d85d4d50e69) (k 7 15 0x22c731fc87344711ae43a0c2a5ae8f10e52a543190eb7a6cd311d534fda38aab91fa29eba1bcab21f3e3f7122aca7148e12ac87a3a0a22a8e9fa5557469d1d05ab8d7254b926ca7c789b29c6b94eab21ee68510e5190635d1e4a86321c6f0dd554d9a6162bcd1c58955725381c3054e4a9a24d86896347155722247116a38952d149495127378c643a6c7eae4d215))))))) (k 7 13 0x6bc8c709373f4548095264a9484935809c28c89fc6493c048eaaa8cb86ae4553d46449e0270d5f724a5354f5154647092f4f5354754b8cd5f5646551404e130495127809c357ce85cca53d46515232809c357c79294f5191c280d5f02850c6439a64d5153251d385194250b73))))))
(br 107
(br 151 (br 145 (k 5 9 0x125544aca5a82a57390ce5ab6f095144e60296a0a84a8b2709e3191f33) (k 7 15 0x4cc55c53d362699a86272e627a66ab93360d73a6ebc5648189a869992656493a6e4cbdb36536e62df13c998f4d57318f06a190c898c641a8651e66257474d69a51145b7a66ab94759c96a4b7b4ae9a5f2523076f3077b4cd5744ddc2f49354899204bd53962c110258982419194ae8697099b861a60a529a95767d6f4a420497c2c9d17809334d54b4b632a5)) (br 167 (k 6 15 0x286bfd94772ff490fd40515465234ac691dcdf5710e6692acb17b4aeae55c535fe92455963f2f44cef6c7aa62c6568b866a889545a3c2476b5fe92465015e91545d964f) (br 175 (br 63 (k 4 7 0x24f4910a43d5c7722a26d47608be52a4ccb) (k 7 15 0x5594e3ba261990f5714c4399c91b2c158ce2dae614e33a1445487428ac5bab94364d6b14cee19c53498a548d966f0463bae649d265e9961f0c1455232563b99c438accbaba4e8b8bc44d1949523136c1456ae55da732e4e8b8fc808659bc8724d12bb8abd4cc74ae4649d574cc6d31e2a0b195a4d828f)) (br 183 (k 7 14 0x18c5745c8b9965b58319468a0357144cba694324c634b90119a96c65294ad4a334b1415826f07732cde4b9824f04b82e6fabb4ec9afe49ca6658ce5f15745d4d5dcab24d121bc5724d8214d2720d2e8f) (k 7 13 0x14b226a19064b870957399194b8ad5cabddc6586629906558ae20c57a5cdc91c9d1728e2b9573194743a2e45c5748cab24d1e1fd2718d171f94745c9e21c571268f2f95368d4749d8f31c8b45c0fcd2294a742927499967f37dfd45)))))
(br 99
(br 143 (k 6 11 0x1cc7f29c5992e2268f32e4652e3c589a34712e47c5c48f1eafa2e631369399a39927318fc3351d36828a325aa0535175124b8336d6be92d35175664ad4a87) (br 71 (k 6 11 0x1010bda3afeaf86932cbd9fa6f094744a946406268e9f44f4ad40a0268a6c9f87345459e7d3f938b127f0189a3a87) (k 7 15 0xa3c4d5958d090d132cde4d8d112ccb2ac689966fa394726eaf6f0cb1151fdfcff2717f3fc5c2c63a668bd32e1255ccb00c530fc6f93a2f5f0408c24b5a3194150d324d92c41f93951535464beb3c06262c4d912acb2f6121845ec0465c24b13259a2cc4394e398c659a46cb2465edae4f3f)))
(br 139 (br 104 (k 0 0 0x0) (br 71 (k 5 9 0x9fa9a60c4d1d182e149d15286102b92ad4641a4e97) (k 7 13 0x4f14a25a4f2f25a6597a26cb91f8bd2aebe0f8bd32c9ea70ce3993629854c5328d369731c7c69a865185e28d9654d434d91349c3993689c7c60aa294a332d2265188539b2d4e6f15a4a9360bd4494ae1324a9539dc09693a9c9526d0a349271299fafea79694d2949712e638f9b27f0e1405299f866c0529a6856a1ae14a5012e54a8a89b23e9fa5e52a0c4325e519362398c978de3fb4d2e87))) (br 161 (k 0 0 0x0) (br 151 (k 6 13 0x19ab320ca344d0916652a9a958c6d352c3b8478be3fb2c854b4bd5985cacd2e525394a4b9a68bd60884c4c6334e7f27) (k 7 13 0xb317a65ad75f1bc4a90e2ce268f16a23ccb599a689cfcb5a8e648e144d09c992926b01101669c3192a7099f8929724aa02b30cd28e8a4aa246dbb8b92ccbba6ab598c8328d2e15a5ca929cb85292d69ac04a3c269a0e13263284a02cd1971311965a1c95528730e6b1906519bd831f))))))))
(br 112
(br 111
(br 96
(k 7 15 0x1f8522355a29cd727c844969649f3e4351949722c187fba93355c6d1fece4a52597ab224e9f2aca5909e409d4e938ce2f6be978a72345eab4a52b87e2b4992949b13d264fc4c12665c854b1e51386849c34ab9ea7224251e930d9692d07f4924f0d9492144c549573d8e97414aa726e1a2ae3232ca720c631a46f24cab2955b0515ab1)
(br 82
(br 100 (k 4 8 0x2527d15686a9c7121a55a249b2e4a1) (br 107 (k 6 11 0x49c7944d3916922549869732d12f7eca4b10992e4ab5687940c8448527869024ec14434572ae5aafa9e2be522e4a75064f01) (k 6 15 0x10d15e49ab48fae43c962a1252848b90de41d9c5f23f931d4a1a291347d23c389f8813bea49f0ee41869a1c833793f6721a849125c9d4a197897a428fd5d2751ca6cb142bd2ac9b)))
(br 145
(br 107 (k 6 14 0x10f53272a2dec90cac5cd57a99293ba575f2564ad19435414e6af8f61ca9af6afdfc9ea66bd9535153363d7babddc58aea82a7b47151909434f0c63bc9c4ae1a20b7b4ae8b2f) (br 98 (k 5 8 0x11f0a34386e4852d4fcaf7715e2bd0e1b88e274ef572428ea132714747) (br 100 (k 4 7 0x479dc671974749c898ce434ee93a8493a3eb9) (k 6 15 0x7751d2721a4ea52a9ab4a9ae4a125a8f92f47d3fbb94f58c8f2bc475195c93a8692b47ea68710e2f8dc8990e4721a77ab884d6465c153d4be8e4352993b444e942bd))))
(br 159
(br 54 (k 6 10 0x434abaee5dc6719a4e21c7719ece50ab41d61a1e8872b8ce93a044654949da249d93052568fa4e58a0b47) (br 90 (k 0 0 0x0) (br 40 (k 5 9 0x649543f2ae99a8b5d0b6a2a428141547094926d2ab91999a8a414ad9084729d4689) (br 33 (k 4 9 0xaf28c872ae4397c4391cab90e572266751d27) (br 26 (k 6 12 0x2f5052422ea0a589477d0939324224cc532cbd2ac9251d9c6894e5c95a5e99664d448ca1290a0a7524ea10ba5e93351521408a316d3349d57516ba2c4d382a8e5f) (k 7 15 0x9328c9b11e5c97a659a68711c3b90e572ce4399c64956a749c41666a9d1c8f9574acbd34d0e938d1284ad314ee284bd13ec92ad4e51cbd29d2b33a24ab8c26495e414ad438cba3a4e132c92ad4e28d511248e51cbd29d2b338c904c499925512d2e9335153a5ea050551cbe190933bace238bd2ad4e5745541481438ce93a8e10f6911c64956a751c6749c174494388751d2b33a4e651a65192768c051227))))))
(br 166
(br 47
(k 5 9 0x2750214281414dba1127d09bc4cd2baba4ea7df42c5053698b592e699a8747)
(br 40
(k 5 9 0x1729cab49cc149ca054715a4e9625c97a285a22e4a16598a89)
(br 33
(k 6 13 0x19c9b0ee43a04aba4e9334649e575924f6b24a65d1ca315a8289cb5d0d0dc6715d27408abd2d1f50d4f49d264b496ab45525773416b255d27b58cb4e68e6d)
(br 26 (k 6 11 0x1423f1064d942811545aa1a50ab450963051421434992aee9cd1c1251e8a193a1a81d08ad5cc51a0505be92b4b527b5850ab4c5ac8928f5275d50d5de8e89) (br 19 (k 6 10 0xa350936810fcb9954bcab29cab4ac95a9cc144ce929cd1c509624e9725e9462148d274a1688b9274a1659132e58a89) (br 12 (br 163 (k 3 3 0x4cc52ecf77) (br 187 (k 4 7 0x14f6b91f6898b7d149bd94fb3b475924f6b) (br 201 (k 4 5 0x4753326689d5c4394f1f0df2f) (k 6 15 0x558ae810e46f2cea993e93256d1d64ab86e0de4e22d2b6b94e25ed71163787e1795e2791f572562793f672ce928dc56a0a771028295c82c9cdbaf)))) (br 5 (k 6 10 0x20440a1cab27c408e426c098e629a25024b0e627ca6199466f14f49ef6b383b15c67a993e93127bd943b389e4f92722657592f64cf9747) (k 7 13 0x1af5f61d2f47c49967acad75724a371dc6b8eeaba0a571394850282c9c1a687ab8958ee97d5c6e4ac8b1de4e53d274bd2b6b94e8915a2437d40a0a68d67ac927b5967a3863564b391647d1c49efab588fa39bc438ce3b9ae930636baad137723a9993344eae08f675dd571dca78f95929e5f93))))))))
(br 163 (k 3 4 0x1334751f1a651a672b) (br 83 (k 4 5 0x17a815ad590c64f956c9) (k 6 15 0x27c31ddc8faa6d1893566cedb8935af4e59f2ec3a1c274ef57196344cb2f4c54389c59d5143877ab8dc4391c47d2fb389b32d0e672ae9593350d2ba79595ae5ed7))))))))
(br 107
(br 96
(br 49 (k 5 7 0x2df0522f212c53d0f25e89e58d3cb9a66a1a472f) (br 73 (k 5 7 0x2f53d1323f91e791170544c55d6b14c8f86a52b1) (br 43 (k 4 5 0x17aa72b4578fea520a9b) (br 31 (k 4 7 0x15ea7d4c3b13d17106b9a666f) (br 25 (k 4 5 0x8f2bd2f45c2bd169588314e2e6f) (k 7 15 0x8f2bc8611a66298e68b0ec4f2263fc5c58845dbc1355e8623c73b184f91a6613cb14192b45c4f299bc4b8b626d4348d3314cde0f18f27a2e2a5a32058f246d193d173786c2c51e2787349d234cc23578be0f28115ab1294de27))))))
(br 145
(k 6 13 0x57d4749c15e99575274ce1aa2a6f2f50c5fd1ea795e97a86ad2be5691e4b95e515094ce5f2531eb387768e662a6b3d5f262bf0eb187718e4ecb)
(br 82
(k 7 15 0x14322690bf48bb2c3ba569e91350d33568a1365322de318ee8b9bd972f19645d2b97e7c077364a197bf4ad32cdf8f2de05b26b4aef7f09e942fd24294a32ad32cdf5f0fd26e8cab490b2cdf4f094a4efdaf8774ad3d142959b2999783b8c65df1f2f6597c2b95669a6641926198891dc991c4ad2e962af05c903572fea794c2f99dfa6bd9325d5a7f)
(br 166
(br 75 (k 5 9 0x26ebb8cb50c8fa3dbc90d3c22c8769ae631906a1a8f2f) (br 160 (k 0 0 0x0) (br 47 (k 5 11 0x4042f4a1af8feb795efd50ccb494215594589e318eeb3a5650e8f2f) (br 40 (k 4 5 0x1425abf457b2c2264294a1aad) (br 33 (k 5 9 0x12b4dc37c9c65a87470fd4f13c82962af226a1a8f2f) (k 7 14 0x1dc4f25f2b29f53089a85fa56823d5b7f2be4a274af659214353d14296ab4cb448b9d65b351e5faf0afabafeb3957af8cba7a8e5ed674ad4797ddcbfadeb3abe142448ee27acf594ae5f930a12b5434e52532c3faf9393f6de2793d2c55e2b4a7564a1d1e5e2713751c4fb797f23d933f92b59d53256a98eec99febe2c55e2869e0ee31decacd9d2b51e5e35))))))
(br 180 (br 101 (k 5 10 0x20a9093a812f48724c5e92643a5c9797c5098a5e9264e95e6d) (br 126 (k 7 15 0x12f5597a43927af0c649ddc285025597a43927931723a93a5a97a50a5cb7afeafa5e5789c5096a5e8d412e8fc7abea79055788151d599790c5097a5113a3b97a50a7a25f2b44d21475294497c26481274af5c9b25e9426d) (k 4 10 0x4488913344abcd9285325656b338973890b2f))) (k 4 8 0x44d6354c8708b37b4c8318c2c55e93))))))
(br 139
(br 96 (k 6 13 0x4d8e6519273f57c538a719c961fcbc4b9271f12647d4e6f14e7f09637826626a192d4e49a3ca7a4e25c655c93628d8a50c6353a7c5c8ae378731be862048d294b128658d8d064f856c95932e526af) (br 82 (k 6 12 0x21c50596669a64d9bc2731350e5e32d2f9fa9c5c837a26cb4bd4f1f14e669b2649fc659fa2244359aad285a6b1a861123bb2c8632ca12b50649abc4152124e7921d9610ecb519369f) (br 159 (k 6 11 0x14358c65b4c931216597228d8a4da7c669a613293a4d4320286c4c8728d962b31334e5e97042c856149d372c32d4a5016594321b1334e5e89) (k 7 15 0x49abd4f47c485a6c994689a872f0de8f0285924397aa77e90a47a8655c39aa6a1abd9651843962fd28c89cbd434f858bf4cd28c16cfd28d42285b22857acb19658a3c24c9f6592f32da6b917aa726d2f691fa4c99647c31cbc8f1fa51857a84bd27596478cb365724dda52e10a2f49d2e52ecb26d3e6d))))
(br 143
(br 79 (k 7 15 0x4dd6b4bc34c531cd0258e8eb592632d394bca20e68124d472fd3424d96205534dd425ca5c51cc94c92623e4a2c4877e843ded875bd2765acc10e9d204b965a94b194e93a26978892e5193c8b94660a58b049088744d96829833f) (br 83 (br 67 (k 4 7 0x39aa62fa262949959b2cc5) (br 49 (k 4 6 0x494fd26eb5aa6b1b2d2f) (k 7 15 0x97c4cde7308c10289266d225d474bc6f2669a1968c8ed534ac8b52a7ed315e2f89923c7f398a11dc8b264bd234a525acc8314a9fa5e17d3f6985f598295a6a6ac6418ec4f4ad3f17cc11826591eb3378cc69aa6599063f))) (k 6 13 0x49c7726ec3a4ea5d7c59a6e399a72f166b1a464188e3b8e60ae4e2cc7320da39b9bc4dc8b37a4e332a69f856d4d2e2343920c26572971524c9bd6619d2f32c8f9194a870ce5dd2e4391e93)))
(br 87 (br 155 (k 7 12 0x55c6f2ac1bd664b94a91a7e8752c33aae658e691a67051a699b34b114aa68664392e2972932664c9443cad6615c9f21d8752ce60c959c945990f2b69855cacb363c438c53b90959dec565faa2d5e4663d4b27e872f) (br 159 (br 151 (k 6 15 0x12d6b52cd310e3b88c698cd2b16cab11e21c5749da67310c4392b598861dce793129538eeabcccbfc8c0de2ba9ce62192f43) (k 4 6 0x2b4c11a639ac69193ecb)) (br 167 (k 6 11 0x166419a695d5c59ad652a1c4a51959a8641a5d2314a4bb964854b25e658cc5c9968733566d78cbd09214bccd2c58263c84ace4727) (br 171 (k 6 12 0x125434a5963494f452ccd21d677331e59ccc3049741d8c2b566c7a56d32932314abba56c78fd14b0d274b90968f11e52a1d6632e5590f83418b363e662cd734aca4a56b991eb79567791cbd43) (br 175 (k 6 12 0x64d874ccab24647a1c52d663b97761ef695a9cb18e649a6610ecb2b2b58de49d34cd598d34cc9325e648de49aceee13ecb5292b4952f335052c5825264727) (k 7 13 0x2f659b1ea703bb2f7bbb92334f0f6b11e1167320cd363c4f2cd4e20d2f4b50c5feeed7a4663d4512559982419a62ccd3bbcbd23b5891a3c91daccbb18304ad59b6f2f68daf63c20e5e47a2c9fa5c9c6591e5585deb2b5acd2334c834b9052c499b0669ae691cbc91dad634ae4f6f)))))) (k 6 12 0x19269cbc6f1fc9f05f27c7f6591e32d32b31965e99a62d344cc8344c9f4289f5e86327d96c108334e5e9706598a5b484b552e263184859660acf4669ac73f))))))
(br 100
(br 111
(br 132
(br 82 (k 4 5 0x484952c44a962a1196b9) (k 7 15 0x570fd2f5dd6731d2751c938a731d27398cb47c6e24aa147c8228493274a929c964a52547caa284ab29c5398e939ccbe284a92ac9d348934d972dd27e9aa5215e8e2851f63a4f232a6948a1639365c95f15))
(br 137
(br 83 (k 5 14 0x73c4cfcc14545f2e49b2948a9825295c0aa991d5052bc81609368a94a335cc3f0fa5c9369f) (br 99 (k 4 6 0xaf572aea4cfd292f51f) (k 7 15 0x525214a45a91f4d8be348fa5293f454a53b8dd454c11bd9c27f21b3a73970ee4723223a738715c5850d2e6421fa992f692456529cc9c4d97a528961f886a848f25424d5e99274a32e4a52b9495453959e4f57)))
(br 92 (br 147 (k 5 10 0x12159d2f1fa868ea2bca1559614cae294d644a944908f27d) (br 167 (k 4 7 0x3193e9fc1d570aa4095ea395d29) (br 162 (k 3 5 0x4aa851f32caf) (k 6 15 0x18b2e64da1442937570994e525869ba25936a132d1f14eaf12351dfb8111d90a537714955d0a6595e8f84a9628514ea132c58abeb36d1962c54257a3f63)))) (br 87 (k 6 10 0x55a53271034f67ca0a521a4ab9090729eb2a59743b94e8393c3b8ce5393f4964f2f14e838a13464f051a292942b1) (k 7 12 0x449cc832923775e44ccc39a664489777266399070745483a4d3f0fd4860e32cc591853c85ba608931ba2f905839dd1f4d8c5374c10dd304c63451982a6cd229ccb2f449d269b39c752f21a9aa0a8aa5254d0d2ac9c929a2c1486a52a2d654f90858a24712544a5970d099c164258b763aa5)))))
(br 99
(br 131 (br 102 (k 5 10 0x5bd73594771275087e42a335f26e9993c4ceaeb1aca93cfcbd2729aa569fa4f1f) (br 142 (br 143 (k 1 1 0x127) (br 71 (k 2 2 0x1469f) (k 5 15 0x14e60cfe259575f07cabefdaf15f45cfe5394655e7cbd0bc3f94e4d8fc4f63c3390a5197a9f))) (k 5 8 0x11e854343ea84afa7e4fa3e1fca727d72478b19ccb34cc23e424adbd3727))) (k 7 15 0xb7abe4fa2e9384db348d4367e27e3ea113e8f96cd90e66693984972224954dcbe2788d204de4f82f98e3ea3037a8c5f27d1f8986f4dc7f27d1747e3a233394750566a4e851426c8b94249b51a3c10b73a39b2a4817ebe3f91f47ab915938d98b85c99a84c8cdd24eb38fc945c88f55d5f49c27e269ec7e46162a14348fae4a7529090e691c9c8fc4dba1fd2707eafc7d66fd))
(br 131
(br 102 (k 5 9 0x1567f14293cfd2f2f51f09d2354e16c5f5c9369196628556af) (br 142 (k 7 14 0xd2931cc4c97a7d0b34d9495c95c95a9e8baac39b0e2cc7324e4e2e50d61d3727a7c1cc9b4fa3e2754a6709b2b9560fb2719d3e1787e278be8f94a7709945d2626c7d53cae558599272758d1f4f9fc518b34f95f32cfe478b98fa9c48490aacba50d2b4de0a30562af) (k 7 15 0x21a55c845597486936b108bd3d262d8ab429428f8a132d1f4f89f47ec643432e66bda7c23d2642a3e65db48fd8cfe09f21174b121a7ec144fd8d5e0faa153ae45795653a944cd1e9bade525398693a23e49a7c9cc14264ab4fa0a7f5c8b95391f17a9f5288693b2152c4ccbc91aac59a7c932aa9e9a26caa3050ee4fac55f27)))
(br 87
(br 139
(k 6 12 0x58571284b15449aa0a94b4432d0282c84d90894c8e242837c849f4a50d65cfc44d2547d374d850c4d254dc8347847c4c9f659631424591f1320d4ec11824159715196a5)
(br 143 (k 5 11 0xa5a0a66acc23cb959cbcd30b37e893972b34c9376594a9f937205826f22693a7c9fa4e93) (br 155 (k 6 10 0x1b294a928aa1ac120a89962fd49489b2c9ca8257458ce61a9aa0a94a965164a256a79a323296132f) (br 159 (br 101 (k 2 3 0xb1a2727) (br 96 (k 3 4 0xa72feb5a5f27) (br 161 (k 2 2 0x1dc85) (br 171 (k 3 5 0x5f29c8f1c485) (k 5 15 0x1c52f6266987316c5f1fc8f19c7164c834cc47c4d4f2f21477))))) (k 7 13 0x19b2b44d4f32c24d326591eb3304a5092a3289a3c4cc356667166529962ad1e7724a65a0a4999a1668949459c3466a26a132c9596665ebd823054a12625916fd04f2f304cb0cb2e88258a7c44dfa4289f659de464952932e2b2708b4ad828a9130734c80ccfa46a647132cdeb324e89b044c99660a965ea7)))))
(br 139 (k 6 13 0x518a39fa84bd1214343f9f98252a3a93b2c1f4c18994a5c9364194631c7c26c7d5e852c4d4f4748aae527658b9294dd4fcc126e3e6ca7c1cd2750a3e4f9fc398658db131cd4e8a9724d9b28f) (k 7 15 0x13f375254e44359a52936c11bafd09f8993f4561252b2c6599a7707d44ca50fdb3a6cce2729fc4c9b9b93f93832ccab33753f304cd26ca50a251ae54e49c5ca9cfe3f55714a66cbc4d99b25214ee4fd3726cb91a72711322cbd16c9f34c833ea9d1f1f))))))
(br 94
(br 132 (br 111 (k 6 15 0x1845593e5394b211892b64237535455233f60a48d472094652a84584ad49542790ad295ba92a323742b154d350a0444a9a466462062a2854a99040b768a285125167e519fa52aa45095ab1) (k 7 15 0x47a529bb2cc533421c2650e4b8ce31a95966299a374cb2753f1f50c519fa6595a21d1e246cb2929ea8f253f63e51c569fb711fa692ae4e47c2f9324f91f432929e84fa958f5f6c228ed6a1b2e7ec7132429fa3655a4d94e2b4fd6299aaf12e25cdd4564a2472f4c8a7d3423dba4ba472f494af568a793c5f29a4ba472f6589321c90a0b69535fad7)) (br 128 (k 7 14 0x89a7c29acb50cfd89b1c408893750ea724e07d63d8f138fa2f631fa53abe4f9823063e93a6c65a2e6393ea51365398a58abc44c738b936528c52c55f4f24629ca12a52d6584bb2e4e4ca4a303294dd8210e970d2b4b2a89305fa25ecb3f4c153caf52b5c29cc765982bc946214ab30632cd) (br 108 (k 7 15 0xad0ca39936929054be3224aa7a2a5d5698a48507414b1b1abc56840a6f074b5154a4fd4394a183214d96282c9c3165e294dd3162e8f98f1308ba569351d6b1fb8f47860a3efe1262b9568fb796f1fb8f279354b5293f5054665e485354a5153f69e5b4b141458a4c52a0a572ad5ed7) (br 140 (br 96 (k 5 10 0x284479131e54fa288f2bd4fa992f94b5ca3113415214bdae52b2c39956cd) (k 7 14 0x314a28825299b2122e455ae4da3a2659a52a8429542a09642b64252852a646fc94ad509a429596638a56b99a26d1d28ca533542712265299a22ad747455a5ea5132cd508d722f13909e44ba2a1430725d156b93647d4a25b0748ca54ce3a57a0427c3565a5e9291e6f95a1a47d26caf18ea520b1d18ecd4ca2425b074bdae4d95e8994591a7e8a94aa9)) (br 144 (k 7 15 0x35c60a951d21c5295a7e84f1e7129299a11e399033d2b4ab11dc499b61495828924a334a513f1d508a521cf36911e39956182a6c8d6b29543490d79eaf2a487d24f1d6eca49e8ca928afaded754cdf29c6ba3e8b857539cc8f9bec727c4da3d429910e264479a5ae4d8d757883946dd2cca18e8a12659ab1) (k 6 10 0x28d258eb746bc8d3f4546ea946f98e6b93657a3ab119a3e8cd9295a6e824e3add23b3d1af2529652494fd23a52ca692c1))))))
(br 88
(br 111
(br 96 (k 4 10 0xa38de4fa3c1268f2bc49194816bd4c56ca4ab) (br 107 (br 132 (k 4 6 0x2a663a532329257d34a495f15) (k 7 15 0xaf285252c2929ba11e498c6ab11291a9f5331cd215693214aca84af4b45a414713753d8e8992249521c8f142812b57210ec72e49352c842be7299941524b98a863c1d231731596855aa65c8fc48e3a968a589172ad9092d4d54b4bd2726b215060ad1052c8666a0a729aa5e96a4e92c0490a4e9994b4cd2f18f27a4a5b29)) (br 99 (k 6 10 0x25ab1a92405428fae44a942a5272809499f83f2465ca1ca5aba3e94c4c23d154391f23e8151d731d17217cb92957350831c8c31942892963f09) (br 104 (k 7 15 0x25a8fc75090919bac0a92934b51f8e88f5785ca52b393e7122c2317c9b8991f2bd2984a1c4b50128f8b5c896c54dd4fec21728ed251f4b65327057a06c2475094e8c3abd09949dc2ae3ab793a938ad49c96a3e57c74559bafd4557307) (k 3 7 0x83a4e5790eb9284ad)))))
(br 107
(br 96 (k 7 14 0x41a2e8511f2d3644dabc8690294ace57d4f4a6a649d2d8ba4c0f0af1da2e2786c9791e4b8932949726c8f126ad3789c45d1e55d5f22e8f0acde578cc54d1713d1e24caf36502132cd4761a49e523f0af138feafa9e53d5368c7694ace1cd232792c204fe1787e2389ea7a5e20cde2b4e61bd260dea7a5f0d4a4814b93663) (br 131 (br 108 (k 5 10 0x4550a56a0ab923c96a0a31dbc9ca42828adacb2ac097220c34c7) (k 7 15 0x5ec82a4b69257574ccc70fe479612b4dd4953d5095f5bd7f53c4f2be439feae48d05564414c7afade4b89e3fa9f1d2969263c8745c47cbc7f9684f11e389dc3992e47cad1725e3fa2e9357c845694d2b64215b219689d31c4a8be5c9068f13a718e88f2b60a1dd2d2be1ad1)) (br 86 (k 7 14 0x14348c68a13474dd2745c55ca61fc893747f5f0c7bf87e4be3cab98e3b856a194352957448a1b4f4d4baee6edbcb5a86436af4f05526c862a250c5505484a24492344d2e2868bc85296ea3c938ee1deae2946e1f8179b4412652e55c974391f2f) (br 82 (k 0 0 0x0) (k 7 15 0x24284dec91e3c48f1e4393cabcad170af4b92f1dd3d9195f2be2a2ff152465f1b294b7491906974792322a2f9ba4ba3ce32523a8494f4bc9ac145562547364a391e4ae5e5f50e9a28f4dbb8a153423e425a9b32f4b95712657a3c9bcbd4391857a5c97c8e4a99)))))
(br 99 (br 131 (k 6 11 0x27e8f8a147d3e1989f64d8350cb31f95f4fc96b907f23c9f47d7268c74ab07f2f9214763e68956cd) (br 126 (k 5 8 0x91c9c93a9451a86296dac186f23e87296af131a2a0a4292a531d1296ca4eb993d2963f09) (br 146 (k 6 10 0x45c8ba531317127c955cc9c4e5731d1426ca6e8fc245995a5191e8715f509465995ab98ee4865a2645328e3ecd) (k 7 15 0x1a6260da3293a6f175728491f66dfc0feb927ce66690f6b0875c8d166d5c58e7e294735c46937869439564fa8c5ca1243a3c4791f5c829a7fabc9d1f529570739fdfc2cc7e3b8a67f10e8f47e262deafa7f575cc80a423fcb496a429aa0b1f6693723c80c7cd984ab48e92d2ad9a84909475130be44a56b95184fa8da24a91d4251e0df1323d5b43)))) (br 131 (br 102 (k 6 12 0x90a1d2797cb4429fc485724ec7c1fa84559dc25c875c8b920c7755936af3042648b20ca12ad5ed1) (k 7 14 0xa7ac6b949c132935cabc264855ca1ca492d8ea3e23d2d11e8547c8f88750d0a7f11f264ca55a7d72505154b50d31321415631fa2648523d8990d64102932751e285321548120ce31d57b4438a4e568565268fae51d68b745666eb78731061a4148722e2b50f5905124d1721eb28f14638a7d7213f275784f9fa82ae4812bd4a45c2834d5cc84545395c95f0d3f69ed914ac1)) (br 87 (k 6 15 0x44b34346ae21c971fa8617e5e99136528aba4e15a6ea1a5e8fd349b97c97a87236892f2844bd375ca5ca569bf44bcfd17d1568a3cc1) (k 6 12 0x1271731321c24d1f5ca02508a34db34dd0ad26d9ac11434bc93bf4a35c8b952b643452f8fa4a1728bb45466e9a660a7c3053e8f))))))
(br 85
(br 99
(k 7 14 0x45d378986f95aa593a3a4fd2710a8bc64ad494c5a3abba4f076687e9bc4f242df6ba852927e43abe6fa2e6b843a66df4964e2b52566c048ea260ad34b7d5f6b99a14656c4c9c85f8395a1db343f4adaf87319c6f6fb5d421bc7f4fceed11a2494df2b46fa8d4228cef090a12545f529252b53f848a555e4e2be6f13daed9)
(br 111
(br 96 (k 5 8 0x80880c15422848553a3aa50d21e50a50850a9e5eb920a97972af) (br 107 (br 80 (k 4 7 0x3f4a915a994d4a523483a5ea3a4e91aa705) (k 7 15 0x404458871bc7e17c871192753d4748f5622c6f23f1e484b5c086f21c8fb989ab44a942501b29026908920447a65392a51934d5c15a4a8e44a9125698c8d68a12809ba5494a9304c8ea5295a40c8572548a580a128518d4252a103214bd724693a5494aaf)) (k 6 10 0x871cd271d09a9a63b570952c2a92663b2d1324e91d49d2aaf10249c4d63a94d24d24852f57ae44995f09212a1)))
(br 107
(br 86 (k 6 15 0x15750c4494a6e83b1de4624c8b1ba2b94e631a27745c5e2276f4cd270fcbc29c9748e5e83e3c425babba477f1154654a46a535f0a54a4994dcdf4f0671dc6363d2b9792fa78fc48d320ae0a4091a8f) (br 131 (k 6 13 0x10ab90562a96a46a3c17c3f19c9797a9e1175c9cc675791e9911e2bc8f4cd04a925ea792f19c45a2e995782352699a472b22d171dd1ed125ea795e5bcaf4291f19) (br 126 (br 110 (k 5 7 0x1b2484bb2f0be2987e37d7c8291a4bc7e851425c96a8f) (br 82 (k 3 4 0x675fc95a7b2f202af) (k 6 15 0x485351a29ca1290c15294745de5e5bf262ae93cbf5e2de6f0fefeaf89921467578d1254b92d51e139011a92f49c865cc5551cd928895cbd430fc5319c8f2fd3450d139791324d5e44d1e97))) (br 76 (br 146 (k 2 3 0x9ec8c97) (k 7 15 0x21a4ea3a4bd2f69193979210de33a84d9ab92f55d2d1a4d92f867578d9bba9493a8e4789ea337b59c4f21b2b97c8c55ebe57957a788d47899a2d9360d1348c89a47b712ec1a46db98c4f30689a4693d9c436af2b45e5f4d1935292e91a5f43)) (k 4 10 0x1354745491a0ac952d48d2a48bb752325e5e8f)))))
(br 131 (k 7 13 0x4f95eb946421c7327e3a2b445d2696a3c9f5c882a6a8f06d2f8fe9920a48d33271334f1378286653d374a90f1d57b444f9a23155ec10a323505609a225a8ea4ed143b74a509920d5e2bd4214262abc52a3aa7608c12863207f4cabda2cd) (k 7 13 0x24ed92ae968ee4a89399a5311c9bcb47762893a26c159529405ba49c9506e89a4eb921db29711e23d722469ba2e4492347cbc13f232264e8bbf5a20de91a8489897974331051393a2ed1608992ae158ce20e5e8bb0449d1711d32d166894a3a22697a0e2ec123afd62abc077978ceabc9d8a24e8524ea11dd9aa7)))))
(br 96 (k 6 14 0x1bc6327c31a9c5090614eb920529af89316c69214a1204fe4850146529978a157b5d3f2022c2a1a7b392a61a40a52df0e627d6d3f57235d2a809292e632d920e4061a9b902cd) (br 128 (br 111 (k 5 12 0x4b5354e55f4a52147d63565271334d62694a428f8a13753f93b1c94a5a2864ed7) (k 6 15 0x514b53665e3f95ed727e37b1c2475767d6f97820ef6c790e59cbd5e4f8a75bc9710eaf27e4e639278b927225198fb2c5cd2d47ccb6389957ab4a3)) (br 84 (k 2 2 0x2bcdf) (br 108 (k 6 15 0x8131caf35c638c72e5598392f6b9194a55ecb2c2449725d13e49cd783a142e4ddb092a525095089aa8699a5694a5edd1bb6d5e49552682fd0b69f4fd50912aaa64188751250284a26a3) (k 7 13 0x2745799a8110290a924a912334d718486c845790a818ca644f8de4b92d47d494a50925a65a3f2109f83a722559741639ba0ff0710aa76988bc844292665d7c1a52990cbc4990a7f14437a5e3fd04816bae4a99be585ae5858e225baa4a1a47c56a0ec720e97b5e3237c569be65b1ccd848994bcfd232cb37572a1))))))))))))
  · exact (br 138
(br 132
(br 104 (k 7 14 0x3ad25855f56228d2254994510d0afd4b59e925b7129c9374ed334e54d576e269702b09e41714e5351aadab16242c46ab6a6a268fa693c93528e44ba8a93290332edace935577224e70ac913ba4ae2a6aa2489515e592575495c95305) (k 7 13 0x2d23c969c2969414cab15846b9326597e1fd76710bf28a0a3c8ca912922f4abcdd4950c5ea932b4ccc8ce6c2195915a4408c248b24a1a736d272a1b3b61526a2137b4b1a653229ca928f93949db44ee929cb8385588535b5b0b224d2066590a4d49aaed6ba499499a0649d234ee938554682b90a1a6e17b274de82a8a736132241682a8d25727d))
(br 104
(br 156
(k 7 11 0x899fc9b26a2ed6e1777b5bd4b4cd3e187355449b2dd8f1f1475f91e4f89fb3ade4cd3baf863ced3346e9ed709b4b58e5498665861d7e3e16ea16bcdc09781aac93a1aa253d1f44c559a93b27c9da3f3331ca34d8811f4c12956edf)
(br 152
(k 7 14 0xabd24692e4c9172d4b12415a55ed89a49495753d649fc9694250d936d0abced0f3fd441234729692bc87f649542444899440922556497952542a09415ccd4524b95052d6f986324896391f5f9ae9b17232a5abc94234a7a64adc5d92e6196e2dcb187a0e27a51d052d285aea9)
(br 160
(br 84 (k 5 9 0x1461956260972d70ee4193d6badcb31ae21d6e83aec82946cb) (br 92 (k 5 12 0x2eca309a8e24d0e22d328da24c7f3e9e45194a5d962190fa52b0426f0a3e8da910eac896351) (br 100 (k 4 11 0x274551b4651c481264a113ac313a3fa44a5) (br 76 (k 3 5 0xc743d0737cb1) (br 168 (k 0 0 0x0) (br 44 (k 0 0 0x0) (k 6 15 0x274a10a3295224e9425d962cc9822fc35c6a32ac45f9f4c12449aa84f2274c12843cac4122849d2ec321638519452284910e2368cab12947349)))))))
(br 176
(k 6 12 0x27b792a496ae45ba6a2fccb31d420a3588a2c4a6a792e722545434ae0a152b730c8fa862de6f5396d2533)
(br 184
(k 5 11 0x4f447d274153daf89aa6f6b5b86bcdd2761aa629aa19dd2533)
(br 188
(k 6 11 0x639be5f9ae9b26e83d0c5094ab72c73513d5b9ae83aa44d543b3aea4ed354b57e3267a284a982d4533)
(br 192 (br 164 (br 76 (k 4 6 0x1368fb1d2725a82b7d07) (br 52 (k 5 10 0x43926b31beb791e4baad07182d71629eadccb0f23e982bb) (k 6 15 0x2e87a368ca790634ecf2368a238a747d284c12941fc9d64a446486413a63a6ca52849130d925374a96a0a3912723ebf37c5fc1d920e21aa7a1d135439945d2956217e9a8f251a269eb271289))) (k 3 5 0x9aa7ac9192d4a2589)) (br 196 (k 6 13 0x449529d93a4d543204aad4b25051949ea6a14a4eafc8fa8d4b44caeb42794f592324959e74a28d3d052911c5b12e49eb62a527448946791472231d0735e0b49) (br 200 (k 5 9 0x8f94265a06c9095dad2741d43a889d41cd09f6ba34a8394b58e865bcdd274f70b49) (br 164 (k 7 15 0x13d24696a6e838fe35d075493d59d4b93a6a4ed3526b5726a5bcb5274f7636d14b5b52b5b91f41d529d96752e4e4158344d8dafd745b90e58a266e67a2dca9697422c5134f64693a778550c50d3d48d3b1f8b3ac74757d354ed6b296afaaf43146639ceda24e9ba5689e94514f448c14a1a6860cca20e65da8fb9527693e1496b0693a9ba118f99aef445ad436a4ca3eb422fca359d4b4153d4eedb51) (k 4 7 0x19913b49d2b4f5924b5736d)))))))))))
(br 100
(br 92 (k 7 13 0x850ca91d8b226c4da52ac4b494648a849daf2aeab21766dc1cbf1a70f1139db7ed2176853346d204a5d886520451114cd1b5233128693a7637d1f26aaec3e63512a2818c8d45a1524b14c63e9bce4142cd5348529b916d49ad485194e812b28528448ad230cf25f97749328a15270a30b692466341) (br 68 (br 152 (k 6 14 0x2fca126e5397e4ee0e8f90747f4acba6c47d37891c4cb27637e5654d5d4f63e87d445f8bf83a6e87887cecab24d4e509974306db1cbb8387132e1e9ba3f35) (br 80 (k 4 9 0x40d7e60946538c741d27275565452759d24cb) (k 7 15 0x1512569a845c0ad232ca329cca1a8c093a459e826e9b49f2aaee04354f5621c4912c4cae95690bf0a52214e14974a258e7493d74ce8d4389353da898923d812fc452144ed366199a28ccda8934350524ccf583490c1624aba6f43a4e1426f434d551a4a1f79))) (br 152 (k 6 11 0xa734cb714ec1aec5bacc1cd91b6a7a1aafccb057676c2c3d7e6993b27d8e0e2208d22686a870d29d2456ea10fe669763690a29c9226d524885894ec72dc439364899abf5098665) (br 182 (k 5 8 0xd327692a8c7c9e963270b12769265949b4cdd0f) (k 6 15 0x1815340e953c9065cdc6449d5fa7a58c9f0231ccb2ff0aaed24489521e956244a9a4de44d49b34d8e5b9965fa1f6912b838539634993a1f59102b98aba87b557493e753da4d44a4a3e2de6f39)))))
(br 96 (k 7 13 0x524a49e4995444f4393c93233552a115271191a6961644fada9334dd3bc2ae44152d448d74dcab2ccb747cbf5083cdb59161496933495cce409b2d2a4ea5295950d512a43f84d4d84d54cb5124b4a90a4b22a4b917b49664e22e47a3e8daae47da089f2dcab2cc5bb1d4331) (br 152 (br 84 (k 6 10 0x4146b9956d4f496a0a8908f27c9da575f4dc66d3dae36e0e415418f9694b44f9b76b1b63719b9710a8f30b132961eb9) (br 80 (k 6 12 0xa49cc1a6d22c8c34f27ca493f591365999a5ea245b97e66ce427cab3fa6a1c9493893635d6e5994365843cbf4ad3943d1d3b2765eadda6b9) (br 92 (k 7 14 0xb726cd32aea89363d26a1fea2a185eda4e269b725129e41d0f6e52620e9b98c9adad972a6aec4c89ee6762ecbf44cdfa49ad07a34e5d132ee3e652764ec9b98e865449ddb4e247c9d956df4d9330ea3289b952573b2acbd5b883a6e87a1d3b2f5a72d1265d99536c5fe0c8fd7d3b3f89b064615a47a5ed352dc9b55937ad9b5615af411a65b824b4cbb83a6e2edaf05) (k 6 11 0xa72fc5d96e6b9a459184a1a6aa8aeaac89b544574cb35b4b2226b69195392885ee560a169caabb5150e5a89)))) (k 6 13 0x58499d3d5f30aa0913b09534715f656c25ed9fc8881aaedad0551184a15b6f22c4a1a4c7c2856e40962a0961524898fcdcd0889c0d1fb093ba89614dd9161682df))))))
(br 143
(br 104
(br 93
(br 149 (k 6 10 0x25d072dcc31235f9be6387d2a4c15b987492466196fa312e478fa978e6438b721d07499869512ea98c6918de6f986b9) (br 160 (k 4 8 0xa92e5490c36096691a63190c92a4c15bc0d07) (br 171 (k 5 10 0x871374d96254982b72329710e44ce197a8e91afc5bb1d07) (br 50 (k 7 15 0xbbad683a7c4fd1c4b9be83cbc8398f2330c54adc84883a9b2f48ca5ce53149e9221d2713e972470737d72534b341d236589f37cc789e6451d26cd896a98939789f9187f23cbf25cde24cb325d07439865bf6d3512f44ebe262872272a1695f1bd2330ca225f5f318a8d7561828a970891a7cdf41d33c5) (k 6 11 0x82a963865e61d24618e3a31c239b2c4ba4e839beb92626f98f1309351ca3dad3e464a944c47a6ce1918774dc8f25d079789721cc76193d35)))))
(br 111 (br 91 (k 6 15 0x97304b52a4a31f4a514687244610694a8fa489d4519826b1463c96a9b0b94b9823d9463e8ee52acc4a8a32c69293) (k 6 13 0x16a9329426f3b98a8ec28b12e6464d54a0b92fcca58b0a4abf589a6a8c18cbf9d98249a6c2764648ea6a389d224de25c7f4ee5e14a4da4f495fd1349acc14749255134de76a9a46c7)) (br 99 (k 6 14 0x4645bde49ca273d18659d442d4a5438c6a9a46304a54f986891666104b93e4dad50e6196e6b28e3d98259a466196e751464c96628c972cd869d14a358fd49ce62dca551a26b1) (br 97 (k 6 12 0x4d6ae4ba8ea32cc28e96448fe465453f64e9f09751d379888f60c3c28eae1ba96b786d4ba4e2a487de4a696660d453d3f8970a5938b3296067f43cc2358972067f43ceab7) (k 7 13 0x12e49d3e87ae44bd2e87ad44bc49d5d2e0cb49ac699ced479384dc8c8732c7ecbe06276a39ee1e126fd28f1926c4da747f51afc9793a13aa34fa1e2d4a33049d0a4609c493a0651d2470c4d7eb3093a5d3340c9549893518a559936296974cc81aa649a66599fd96126974cd62b7)))))
(br 140
(br 68
(br 99 (k 5 9 0x53985310a36da8e9193ea110250a64515030913b48cf66d93e5e932c1) (br 111 (k 5 10 0x41d310b9599473b126631bc98a1c2cd2643cbc60b6cc8a92bf9315257323) (k 7 14 0x9e07eb93297a9f28e4fa9c20e91a62b9384a54f89728d4e87b2c4bca343a763d92610e4da4ebb4f94b40d2725e91aee0e87acc21e51b04a5146a9d6d315390f0caa34fb0c17265aa4c14f94b49e0e49d4b28d4edb0e2989511c5315c97133b511c61227c6d93f3b1d505609571fd332ed0f708518a3ad8cad270a28f464d4f4519b6a730a9ca7aa8b2d42bf)))
(br 78
(k 7 13 0x13d5b429cb7618d24393695282988d25909348c9b21d7e34c9b5b99621ca763a844a8b3091234c67a4bc79b681a4f282acca73e8a726869acc9f43c204695bb2c5ba1ec329d2a21eb729cb32d542e11412860e28541918c2ce50f4d66252b244f56d29ce231cc9204fa99)
(br 93
(k 7 12 0x14a35075438b3978f25fdb4a2a9693a673d15120d323c9022947514499415820d33d09b1a6a23964a544a9523c875414bd6084db6a9eb05c24d14a60a12305c24f4a70e4754c9f44aa0a56d9324c97c1cc348d3230d52264cd7099470ae24c4c141cc320f233ab9228e51fb6518df9514e83d7d71a8883cbd4730f1ab9)
(br 83
(br 82 (k 5 9 0x634248132487304a5a66a2a72265026489960cf44393264a1379) (br 96 (k 5 9 0x931bd2f27c28e96878c993b0cb72cc546769796edf0852f4816193ec7) (br 131 (k 4 9 0x12ebf2cd272dc97b4c69b6c6db7cc7) (k 7 15 0x12a428fa61324438eaa138428cc7152649c2b30f643d08611344c90275c2b7a2d6610943913475288699b66198eb32fd6c37ca359ddc5c9022cd32c29b42d6c7b0d534beb654c6f4beee970c326ee2a08c7124873354228502284bd709396493921e75724bdaa6bad457331))))
(br 58
(k 7 15 0x2ccbf26c9f2d4851465a9364fae41ec795f9465a9664f96e6d9a6a113e509362dc9f6d89b6faa4619bec126443d664d8a36589f21c81c1db66981e52e51936a1214b519ac131e3890eb95f841acca32fdbe93)
(br 53
(k 6 11 0x304b91422d57f790c1829329dae35119630cd337d8d5c98431ca334d421c57e65cf43052e918a1bc834d2e83a4698a845e932c1a88c3192bf1c2cb9e8c293)
(br 48
(k 6 11 0x31c265be6d8c337c63a8509324c112a66982e13facc4f942409924c89f5496a52b2c839661fd0f32d6e27c8f2ddb625da66f83fdc4a9a573b57ea2b9)
(br 43 (k 7 12 0x4f98e5b97b070a149a5ca4a5e96b05231323346498e5e9349c8454379102388d328c9533542849924ed824c88526238a54b513b5ca05092be98b24c1264ff510b732cd350895709924c86598e5a96ea11e48127682b043c8b7509025a982e1264ff3d) (br 38 (k 6 12 0xb72f4e118263a8456d0748d425e94a8489d85a9314505609c2bf142529c2cb097ad8da24ce1838b736cdf6093b1875f5c4bda894ab9) (br 158 (br 33 (k 5 11 0x6f9b6b328460992bf32c2dcdf548f260895708c750936304e15f9967f) (br 28 (k 5 10 0x16ea12d4bd29479204991426697a4c96ae1175515514a82d2f6dac1) (br 23 (k 3 4 0xb318ea1142bf0bacb) (br 18 (k 4 8 0x524650c1324995998e95192bf1c2cb) (k 7 15 0xb70992a5be6dacca120a7094264afc70b2c638a50b7619bea91e482b04608d2e15990f34c41b1d4218270a54709c57e4c57b175967f1c2609924c860a0e5283a95b68762f906123509c260ce54549e92c8996070ca37ce21fcb3479422857e65844549c24c936386921fd065251e16e51b7cd316651b0cc74a86fb04c95f8a4d1d7b508e12945d0a5961b))))) (k 6 15 0x5299aa1424c9264609325c8990e8522086a3e96d50899328351047d0fab6a8465178992a4a11948619aa1424c912a5c942c12643060a9d9327f1cd442e49919432aa44c5525c9324990260a56a225)))))))))))
(br 132
(br 146 (br 100 (k 3 5 0x16683d4483e4561) (br 200 (k 3 4 0x17728a93c1d23) (br 190 (k 5 10 0x1076155b585b168430e0491384167815e571276bab6a72b1) (k 6 15 0x5b88230dc5a1273813841c48126cbf588fa225bd549515c92227371163a10e240e04e13c8a4dc4e14e55114e943d1c2511321a499388ceae5022934b48951708a8a72b6afc8323ca722562b5)))) (br 74 (k 6 11 0xada47415353929ab8d443ca0b792829caa2bce459d0e27e9c25452f515374ae0a3847a60571544ca3c9275ed5752e8349) (br 68 (k 6 13 0x5442c552af9fa2beb1c08be994b5416a24149a3e85f8fb7d415c3490979fa93a6f49ce8fb911c385292a2a9a384fa26b0a2e240ae491264ca3c95129a59ae60a1f56b61) (br 176 (k 6 12 0x1e4a9294210c441534810ca14e6541cfe498cd5d9414e76a6117a26de416b3b83a9b5115b598b583a9a75) (k 7 15 0x651627ed7456e82a495d2e2add04b8ce5622c7936d2938d0cd52efad289597f955c54d2f6db512829ca921756da89f45e87f56e82ccb12b8971aea722c4915058d0e2488a25ad4693b52922dea9a5f6da8865282a8a736d58ea44cea2cca6e24693b4b51a4a8ac4e7458b1a3a89a3e941624ca97a93d4539b6e44a48beac672a2b22324b5065d9536a379)))))
(br 112
(br 156 (k 4 6 0xa12542556230ae448d76999bf13172a694303) (br 152 (k 6 8 0xa12544a92330d1389152a8a1f79226a88895454b7e8b144e5a5ee1eb91525a942a5982a89715b65b49) (br 164 (k 6 9 0x37c6fd2c4be0ed32ec9b8b9699be534c15dbf4274b12ed6e16e5cb2e0e2e4896fc0c7e95f83c9c589422ccc32fca7246df0d45da066f935132d) (br 160 (k 5 10 0x5e5b5268a95e4ca40d0743edab91f4bca54938d330e1f252f33d) (k 6 15 0x3239940d0f41c5ef25b92fa5ade4c496e5f9991679aa9695a669da5f511824d4a8ea6b72d09ab6b12bcd345ed35ced1573611795468a4cd374d57187a272514554571c4881d46f33d)))))
(br 156 (k 6 10 0x1bea9060a54a11f5936d28e1f4a15ed925cb4c1a75b5ca47352a292ac20bf5bd6caf933235ca7a176b760c0c2dc9b2fd429696a2c46116230de48917f31263615ca925e452b42c2d8450d2592fd) (br 152 (br 100 (k 5 10 0x2f75144d6157422702d8854a75a12c4afd4489ae9a5575575466a57ef70f) (k 7 15 0xfd4152d2ae64c6fadccd1d4899685aa5afda88a8b12fda590544e6636c5be3ca0cd434e0e44dee1eb91223f50f1aea2538d332cc23a86d8d330ae562a11624894244a26545fb4914a4ccfd4da4a4492a21e26d2b539777926641e1e7516a82a25515caa44b4a1549515ca92c1)) (k 7 14 0x2a52536a3136d6d71accb52c88c2a889b92ae4938b181d242bf575ed4b49d45928abb330f4ce7a2cd5d58cd3182254b928562bc8a14e8df44c0cc09834509d244a950982fda485c934850cd30af24e962a14f42aaba22606a298d275fb49b0860a9b255b53d0b5acea5d7c9981a7682895d7d3b113057ed26a2c9)))))))
(br 153
(br 93
(br 129 (k 5 7 0x9b304a5196a190997afc55ca6d3e4624ccba390e2956ed7) (br 150 (k 5 13 0x2466b96ea398e9bcc54116e4c68e9bb44a0de5614bc2f6c1294b39798e50e8f19) (k 7 15 0x15316655d1c60962649c32f1be6b98f2314a53adc466ae51d2f48c4c4a543d5dbe25f5714d432ce92b7c8f63e4e37d3e26260a46df4bd6e68d674acb48f2bea8249632465fa89d5c91ad2848f2305438cf1c2dd23aba4e97ee4a8ab22963298a139d6ba4c49d7e5ba6e14b2f48cb76b8d12dd8ecb12356cb38c9195486bc658258a8215691b5cb731e62464b32de12bd)))
(br 88
(br 150 (k 5 10 0x5846fa9e63a6ea393b51e1f3121f4130444a8254859224a9989a2e1) (br 129 (k 5 10 0x1279c90d49612a0afd4743ce1043918a2385123454a60b5c50e724e5c2a0ac29ea4adf) (br 94 (k 4 8 0x6f9a65f9ae63cc4b4952e110f35cd35c91309) (br 157 (k 6 12 0x1735130569324638d7869fa82ce4614d12bf133f5bea79422c3692a2c987969a3cc456d3d879be93d0492a8309) (br 80 (k 5 10 0x10f4bcdb35c5b9b6478acc9d414c57e44d4f49d8e6bd5c989a39d24e2feaf8f) (br 73 (k 7 15 0xc194da3a463455197afcdb262b3a9eb0a7a89a4adf14186a266fb5c36e6284c3c2b2a09a7275f9b6495be878ab9fd2f49cdf43dafc70fe35d676f92336e4e97a1fb917e4f96e6d913495be3465e425ae87eac4c5516f8db87a5f9d0abcc498a24d1495be699b78f) (k 4 8 0x2830d675852736d5846bcc53d)))))))
(br 78
(k 7 15 0x89255250638ab6ba851236863a856618ea150646528b34c86f9972329593190b76b863a274743d4243c9d94edf4dd933124e87881accb529cbd6f93148c896bb842cd6954d7da8a6aa2a82708448c7511848f1e4712464a31cd7496c3090498c643c9d0f5f93e9b819d27dca4c31135376f89f2ac992a5ae32d8ed1)
(br 68
(br 83 (br 132 (k 5 7 0x811c4913842f633610bd5f9662f4856bae46b98f0d) (br 112 (k 5 11 0x4bd5751d3749cb30bd4b72edf35c6597e599bf131be93a6e979666b98cfd) (k 7 15 0x37d3743cb32fcdb2a2989b65988520dbe25ebf2acb336cc716ad749d4216a59b7ccb17a669965ab5d524cc646f95613e55b7e62598389bf196b98ec11319d94265b246081cc7d60902df12760a62bf35d26428bf2cd3735c4fb1d424c4c92a59739))) (br 111 (k 5 12 0x1192d4ab27ce1264c9344928af2717e7097a871824894a5a9925e99cd7) (k 6 15 0x40ca14ecbd32e4eab8a52cc6e2b90ebf16608f2715d7e9f12d1e5464d883659324c5565097e2e4bf9c8bd2fdc21c4e14361228ca52aca96892b25b4d1c582d7)))
(br 63
(k 7 14 0xb31b47b4c468a122ccc129464cf64ebf24e98b6cd327c49d7e4f96e4c59669c3c4c4a54d5a249d361e4692d470aa4d129566df24648d523694a5344fb7d82d715343d4759dbe97a4e6b8e1255194c4489333d4288992a9ea4a98ceee631d274bc6ba6e97b4e3056a70d5c70e746397f8f1af7350870acd4d1b464cc5962b7195049bcc65aa7)
(br 58
(br 83 (k 6 11 0x2e4a126567191b54d0df26cd75484297adf2fd0f4dd733104f96c96a76df8ca625fa7263b046b9965b8bf37d82342beb7ccb3d8df59b8459a9b09) (k 6 15 0x34d31304439a22ccc193afc98a1270893afd830f1a20f25e90ab33047d3449126d6e1b870accd13390edf05b5e47137cd191a9a43c71534df608dad7))
(br 53 (k 7 13 0x2a24394a93a7abcafc9f17e438c15bc3c3694a0e3511853d53582d716e608b74d9ae5fb7c31cf61c264b7cd717e9ec3d37988508e28490264c652b5e58d0a18ca7298902489333d5286f17a9696e9da8e95b7c1424d18cfda8a7abf31d82a7) (br 48 (k 7 13 0xd321c69adc3694a60b5c3e94a2f4a9709322dcb3689aedf2621be63acc5c5092e481d0a944ed2d6f98ec11be8798f318c89ba1e6d9be63acca0e154d0df5457270cc4ca099599413248152983191be87cc435d266597ae19e8d731c5eb7e56a7) (br 43 (k 7 11 0xc9565090d731d8291c649194a26491325be87864b7c9894ad71ae6fcdc8cc3d4f790c18785eb05ae2cdbe10f436631926265262bf26c96cad4f510bd2cdbe2f4cb6b9313261e183194e531272e13254f3d) (br 38 (br 83 (k 6 15 0x7b2ccc11f5b5675852549c9970d49417a96a76df31cd760c64325be63a1f312944c57231d92848b3708b354de41aec12963237e6230672548732ae63a4e97ceccb649c33d) (k 7 15 0xc93455949468c2416edf2b2d76094191c6469946608b7182399a72721d7e2ccc14c61e29b230e2a6b046d6b8bd2cdbf510c148e3270a120c12157e69c9c60a630f0da98b5cdfa8e841932721d7e4f825582669463890a54adc689c292c9c876fa1e304a56bcf4369662f4b748c6d295ae2cca52f5bf79)) (br 158 (k 7 12 0x26481142a52765eb0465ce487cc489b8450996c917e57ece2f89159d4e40cbd3390e27681afcd336c345238ca1adf9384390689b7e9e0a727dbe50a9ac16b8609a269ce46096652c665e2f4528d7609031932436d8264cc61e93) (br 28 (k 7 11 0x21e3464ebf1a27e8cedf2461558236b5c1c26499a48addbe1b4a56bde42855b3d8da5994a2dcdb1ec6fb8693a1e9798c284bd3188497bf6a2a70d7709a21c284e5c6088418e33d923270eb4fd346a38d) (k 7 14 0x32c852863295a3c5ea5a5098c97bf40c6e19a22d91e399a7275f87b2ccc187868b054d48c68acc7b6f83884ac148c6d6ba4c10a488e6bf34e4e8786d29ac16b8c9384d1495be1be93a1e6370d2f0cab9a568f3f54e43)))))))))))))
(br 158
(br 93
(br 129 (k 5 12 0x304a50d13069f2329e8718252adc21c8f6ba5c9f2ccbf4bca396e16d576095658a5f07) (br 94 (k 4 6 0x8db8505544384c193c6531) (br 101 (k 4 6 0x465414c46baa439b445b97ee1) (br 164 (br 66 (k 2 3 0x60a7319) (br 52 (k 4 10 0x11b464e172468ec56954460a3270d154b18339) (br 45 (k 4 10 0x4dc97a8e9ba575758d5152d071238ca0f27) (k 7 15 0xd1075609a33924e95d454b1a3451a31b112e11236f92e25c9f34e5e5b9ae5160e931a218d71534ab609c21526e639192d4c79391931e8a304c98d84770a96230b5124c793ac6abb62b4aa2a58abadad731e72311923068214b60c9d398c9c21545d688fc24dc2384b19ca96a88529127f2ae499398e3868a4d)))) (k 7 14 0x24e43a3689b7c974bc9792eb7226d70b19798ea1a6e4e4e150460966adc664e8391941e8a20f318d82c6732f51d4b50d2b4dd2741cb64e4c752d0725f272dd1b34d5c0b38cd5d8228689a6f579ca3685)))))
(br 83
(br 112 (k 6 13 0x12f83d2483d442f2b4a0ea4cedbea19af19312b8932a08c0d5cc8d147f2d41f4b530ec44909a5eb06325454520e6089319a4c9d130c15364e6b9bea1a969ba2739) (br 140 (br 156 (k 4 9 0x50b22b8aa256d5f60c9d4352c979bf13) (br 162 (k 6 12 0x12744cd743f02a11811254264f4450f04a4ec4ab9425e8ade05b16267660732bdaa641d5344e92c114960e44a9927b3af751) (br 165 (k 5 9 0x6f5715d5511839918655d6e283854d57141e7641cabda68e5d52541ea70f) (br 168 (k 5 8 0x13b35c8730c52567214c7ad8c7bb8cb55cabd260f27) (br 171 (k 5 10 0x135668be52ced131be871824cb5c2158264932c31022ccc3608c2b2d675ee8327) (k 6 15 0x25f5b4c5070bd5ceb65c67618359a1a82a3860d6e9256d49b3abf272a799060d6d4393acea9dd43f98250d756396a16e61abf43286adaa64cdd52587d8d69)))))) (k 7 15 0x1572142896b4918ea131a838c1284cb8da8a16ea15cc50d24699be9332e72a8b250f0bf37e36196435539db261f4125e2c4b497a6096a50aa61e30551ac89d99616955d4b9ab0b3b1859d98d4d2af02a8c3d924bcdf46e7331)))
(br 73
(br 88 (k 6 10 0x48c868b5839232721a9c8d734dc22fda3031be97898afe0e4f87f16d664bc68b7d6e699471b0a9989930f) (br 104 (k 4 7 0x1272a49892eab22697accc332cd7) (br 112 (k 4 8 0x2a4b52ac9b2ccc30fa4ab7c6197ad7) (k 5 15 0x1c45920448d315f97a4d952519562fd665b907698976ba84990fa4a9231ed42c9))))
(br 68
(br 88 (k 5 10 0x272c924e9aabe54b32a88df31e72d11514d4712a61e9ccc4a8a96938a4c6d7ee1) (br 112 (k 3 4 0xb4af459c1cdf) (k 6 15 0xab2cccb1ecd78ca8561083b2543490c987a3731244710718ca646f902a90cb37e3637e0687aa22a662d1)))
(br 63
(k 7 13 0x32c9b35c5064621d2a3da62a10c737e4628898c6e0e3d94ac92641e4592a56698b44644255b8b76b8ab2a4cd1dcb76fb844a9a23853125f39508c94c50a37cd7b98979531babaa218268d245f9bf7321557939313461e2630f9d85ba4e87ab66bb4606b1)
(br 58
(k 6 10 0x16421c9b5b9966ba84991525a9865e8e234cb350b849da928199631ca950b44a4a725246fc0d274e5c24e66225582b1)
(br 53
(k 6 10 0x1565b9a663a841ed2350b24990a93ba0631d9650b445b9a6619964a8e2688b72ad42e11a6385424c57e18263a5525195316b92f27d2743cb72fc93b1da2b1)
(br 48
(k 5 9 0x16ea120438b84910718ca64659be4653963b4468b24988e24ed2a4c5422dcb331da2b1)
(br 43
(k 7 13 0x97414812554b1ec43e32b0aa2a489b9cb4415187a86328dcc4912644b93e4d824add96619074c5ae2f5bee117e689422dd96c9127a4aa255e7212224aa3495a49292b39708954947160939988a11428552592b1)
(br 33 (br 88 (k 6 10 0x344e10ccd25a25e86fad349708a7a84bd98c6ca4a1a688c75090b3912a928e27097b68c0c344bda0a630f) (br 112 (k 4 5 0x35c4793749ce2b717adf) (br 104 (k 4 6 0x5590ebf31c3188e38c3cdf) (br 84 (k 2 3 0xd737d31) (br 76 (k 0 0 0x0) (k 5 15 0x81892b4a1ed8c6464d0571584a0d4471205392728dcc491)))))) (br 163 (k 6 13 0x14112743d4264932c890743e831914254932b0ce49ccc450a06d11ae98a0e2f5bee111ba4881d25a228463b46721c5825e95749d695e44ace5c24e662b1) (k 7 13 0xc91526bb446ba0ee119212ad72ccbf70a6268ac440da2250d7689c226ed736d62391424c8a11c5c22859240ca118f5b688650d72fdc298a847121e5b9666f98ed11423893b68e5c38542388df31da383588bc688c37084b9a75728cc743d6217ec91aed11ae83b842af1b6b98ea8a9683a4e8196987ac6b64d))))))))))))
(br 163
(br 93
(br 94
(k 5 12 0x44ac3091e59111370963491c47d3054116e4b50348cc16b9236f8c18398f1925a928fb31)
(br 129
(k 6 14 0x66962b9848fa257494b52a86a826092b14f4bd0f2d68866cb5358cc1c25da24dc9c1bd266196e4383ca4c2fc8c5730c871fc6faf92312e931be9e41ca5534a6c9eded7)
(br 101
(k 5 8 0x70a4ebf15252add3713e4c9a2549930717298952275c2d716ec7)
(br 150
(k 7 15 0x5cce4268bf2dcca546da20a7ed273ac894938b8426c87264c3a4949549515c9055f4b759d9120f51bc84496349ac94970979546829cb445b97e63a6e5bd6352d7b83cc45597b63535b4ab61a2d38e68724cb72ae0e638c795a4f19)
(br 164
(br 73 (k 5 8 0xd3246df1572d4fd5fc9c97adc44e724ad6f25e124664ed72de306baab92b4d63707) (br 52 (k 6 11 0x25cbf2c698aa2aba723863693a1c8da4e4b97e63c8c4251b6fa6e9392e2249d1d45492a93ac5514c5ae8398eab0874a91e4d9a6b7) (br 45 (k 5 8 0x5bd5d635745edae6397e6fce441ef65f98e6fac70916e4398727) (br 38 (k 5 10 0x12f564bf2dc5590ed74dd07162c71c235e72a8886d5d7b1247f938a31fe122e4c97e98e85) (br 31 (k 5 8 0x3625a1c83a7cb748c6b94eab0c1a8883956b94c5623a86b94eab27d1285) (k 7 13 0xa8992511c464ac48daaea8a4e9c9fae1305310b397ab221c55c9d7e26d6e0b14e88aab21dae9b9093f60e16f8f639dca88b9588ab4493a1a238ac551274849579ca24ee1512330cb72fade978fe2949d21d7e41d3e17eb11d49d146a7a26978feab48c93a7cc32dd0a231624e8ea2ac4b30c9f44843b5c9727d372dc7ec1cc7b1cee31))))))
(br 66 (k 5 11 0x4253949ca89325899270a8235d4348cb731e725064e8dd5c2b689aa69ad5e3381) (br 73 (br 192 (k 4 9 0x6157959d5b20eabdb56144d2525e89a0f31) (br 199 (k 5 8 0x84cbd2b49d0725697a72a5a4e8dd5c55daeaea968d93f13) (br 206 (k 4 6 0x93c64e146c6f96e83c245baa331) (br 213 (k 5 12 0xbda6b274bc5bcad1328b070959672744d1b5fabe9791b8396e2cdbf57) (k 7 15 0xbf29693b5c5165e4964edf28b07059afd5f9388b89a364b8d335e5e4bd6e46e0e49d2f41d256fd5c84909615a2544e18c90737cb754489ce6626912748dbe6ba26839312336d20e8dc955b44eafd51bedb93593af62273928641ea29ac64e1ab89ad5cdf5ed4b4e663c7))))) (k 5 9 0x4bd2325c5f92eab30c97adc9190e5198643626d72622263258b1d07))))))))
(br 78
(k 7 15 0x285250c735d421f53241ca564c642847187a7244a6a37c65c3d93311124e52a225194e66244e92e112a9d93b2448f9297b090a90a9829fa3094292ce50f989c23893231c4ac94bd8493b20650b5c9f41d0f2cc3887125526189034ec9adf31da2b1)
(br 73
(br 88 (br 111 (k 6 10 0xe14c6924c527b0a24968210dc304a9c0934a523e92950be2246d264a5a49233887f23ca94ab445f495326129c883d263725) (br 107 (k 4 7 0x47a8c7f4b44b5474b2126089768c0c3f8b727) (k 6 15 0x14aa12541ee1eb926ca59a6478a68e24391b2da2c3be8c478b64f1fa9f4ac2dace4e0e621d2f1b12f4b34e0e4c4b4b8486c261ebf2129c90f9d9563057adb))) (k 7 13 0x24f49282a8ce434e1e839ae10e449570f64cc46489741d025a4b341ea229507a095156434d02a950421326622ee83d8541544699bf3130859c9ca310e559665bc3cd350c648d9369388da6ca96f89b54c51aa6bf5b9660993253b8cc3d8625d2737daec12765eb22c089938a821f489255251124ae05414350248c247e86fa241b9fa973061e6b8c125cb393a5609a7eafd0583a26e1))
(br 68
(br 83 (br 132 (k 4 7 0xc730c48902589c33b16653586850e661966bd) (k 7 15 0x96b043f54265b247e95328cb330e5a9c90f549421ec9f2acc36090f64cc41133fb1d4b27e769597e97896a76c32cc55b1ccb87860acd4330d5193a0e1ccb328dbf19119938ab27c8713eb3aa6c3879460e659aac8728dbee1)) (br 99 (k 4 5 0x4c48da5a7f49c68a12fd) (k 7 15 0x4749c7f14d722e49581aac5ca4a4a9cc7e952939ec4fa6c5583baac6f4bc873983d84e2bb7c7749c9791a26bf0e15ca4a4da8c93a1e4b9493058556539584d14c5256f90eb31a24f90e27d2f48d4621b09304d13d91b37d2755a62d71512d5912545ac950d84982509923f662db)))
(br 63
(br 88 (br 129 (br 104 (k 1 1 0xdf) (k 6 15 0x1a693accd71c29cab6a18e1c2852b7d2f2ccd32dd2735e92b944c1c2b9326927127264a8435d2f49dc2a095b9cd84849c255992879670d)) (br 150 (k 5 7 0x414fd5cce4a4b22e110748ca5a4aa7310d24a8eed1) (br 80 (k 5 8 0x31d3735d071c29cc6c639aea8a82689c3271c30f) (br 66 (k 5 15 0x2376b0dc8f44d2a254c9ceb0b4910444e9265584711fb3118f0d) (k 6 9 0xd714c5994a3ca26bf26c9ca121a31b54486ce527a48b9434d1ab9a435d6e12a92cec756d9560e24ab6cd12aeae77))))) (k 7 14 0x3244b58283c64e14244b6629c8b4a72a1264a98c8972cdc2246137925a65894bc8ee34d421c24cc64c965909385319da5a23260a0e98a84cb4ed2dda859a5a60a0f1938509c698420ea126481645418c9223f6622cd0725dc24b4a49c38d0efb560a127512d4ee1e639aea19315a54d9785b9b6d383a4f51))
(br 58
(k 7 14 0x2b2a089721d1335d42409075c933192265085fc3d73310a32ccdf44e3292a9244e722054198b046f86a609a659a0e13254b0d2ee109a5ea92479fb091a618f2d44d0f3f66213e8b26cdf20ed335dc2206c897a42ae45998f0d27725849492850368982b1)
(br 88
(br 104
(k 6 10 0x11b49d0324e8790f4bafcb30fd28d0f2d65a1672dab8a49a67630a9b23c52ae4711365ba5606df262939097e96ec7)
(br 152 (k 6 11 0x5092a4ed575cda444eaf79564a91131cdae3f58e6fce4256fd6f98e9ba7637d4b83cb4386d2b0a823f6b2649525a4a99a8b3bda1b0f) (br 80 (k 4 5 0x35c2de722ae82c921e25c9f699aee1) (br 146 (k 5 8 0xe3094e42d612606369ca274913984cec1726584982bd) (br 134 (k 4 7 0x4e4e181a76d7272a5a3687afcc7) (br 176 (k 4 6 0xbd4b8bd83966e10df49cd756e0739) (br 56 (k 5 9 0x64d0481a770903723ca50a58190ab9849826496b49) (br 164 (k 6 15 0x3c91e52c25130bf2653669ce4e1136838c91a57eab84a4886e57d515ec4924557b594a2451e8998e950d24c9c2488c93852a590c7849c247a261c285264911a67944d7265) (k 6 12 0xd0aa2daa830906bc0d2db696d196a2dab855913ba79365fb6b390bf9c8d7849c25ee4496ab39d28385)))))))))
(br 168 (k 6 12 0x10d35c4d662a6c3c466d22f7195266260a9a3b8975fcbc609663f4c943662a6cac4656630d4360a9b270ab2ccdf39896996872a6b736da707) (br 188 (k 6 11 0x122c92e5091665b93ee114a4ba72549395c854c3d1b3f592848b3709346597a968949c869a848112e87a663250539649397093b2f61261) (k 6 15 0x5d4e572609c2851ae55a9a82a8470b2cbd4b42848512e83a5ecb4ed2d12d60a0e4d1724c8944b4bd60932398c98132d3b648c9a48a4b054d2cc8c985c22f6138d))))))))))
(br 93
(br 183
(k 7 15 0x5252d2f41a32f96a062972fabafc68adcc753c2735729cbd97a064be4ea7b5c4b64697c1c96abe5ecdc5598640ca7145a4a5a81ddc73123ab93e48e8a5ac9d7e212d126d6e2f58e28b23a78345fa8ca132f53d0349dae262a696660cbc9697b236f94940caba0696c8c91aeeaf90397aaca4a0696ade0f51)
(br 188
(k 6 9 0x13eafcdc2fd8f53e465babf07070afd4f9194f95abe2af2350dbe0d196a12a2a0b232465bcae0f51)
(br 193
(br 168 (br 131 (k 5 8 0x4ad4b50cbd9a693909304d1819192e4cd96cbca4949505194c525cca1b23) (br 111 (k 4 6 0x29b2f50d2b0c9a4ada92a1b23) (k 6 15 0x86c8c21349584d14ad25819a6a5882d5d452d64f2f54c29ac393a56a70fd515092129c9974b97a562af2321cc381886c8cc32ae4ed709f30e4ec7))) (k 6 14 0x61cbcab1492e6b0cc443512a6a470929249b465ea78fed72925ea7c91abe4b470a635734c4fd2cb3e4c3869268a631b97aa640daebf0c357e4e9bb1c4f92d4990e57d563f5195a52d64d4b34e5f07))
(br 198 (k 7 14 0x97a065ea929aa8b09304abadad105b9c4813065f1917e5b9096bb84afd053714d29ab766d8f93a962de565b4c8d250d49646618282ab8396649563bba9b2752c92c8ebe40ea640c4a95f2acb164d2484c94c10c396a1248e4f193865f51) (br 203 (k 7 13 0x14f25b2f16e6ba0e63931344e15fabe6752d40cbde49d48394e30c44d7e6bcbeae5ea244c65a2625bcbeae8197ab11627090368a629d15f25a658fdabcbdae4f85b9a72f53881cbd7e6395321b2352d434adbe2dd5757d4b4ac81a632f839032072f26b2330e4f51) (br 208 (br 168 (k 7 15 0x206b715758c37c9d7e4f907a794f6fc8d4b20e9396ec7cac93b0c599a628b2329cb330db33b8829c34942971414ab53526246619a74924c85c0923659614665a5b5614ad0727cb7496072f12d4650940e5f53) (k 6 8 0x186b5d3c63e9e7f24e9f12791afd5320e698b735c93a9e921a72752d962333949d1bab8c12c4952928cb465b2f)) (br 168 (k 7 14 0xb1415bf230d791923a1afc17adf91d3cab94959d0995a975f29ea1c0c2af43505354c468a832d91a962de57071a2988a4926b9292d1143b6a932d2f5fa24c855854b32cbd2b659cb6325dd4d2cd7b61cb734cdf16ebd8487ed2d454b60e4e561345251a3072de072f15ba499621b2357ca0ddd4d2be43c1eae2dca19a72f30c86c8d6a41519a28d12c5193258f27) (k 7 14 0x97d8498ddc5fd2d091329697ac71ae4f98e8392d214cb539315e852d7e6bcbeae8914926a7ed5cd3978bf93a6e4f92357d2f8398e25e47b5d6e5eac4af8b7a7868b5cb741e5e25531344b34f8a0b457e9d))))))))
(br 135 (k 6 13 0x9a32ae489255254349d9b6a1ab21952d5c892cd6d254cc4c115d9db2492a1b412769aa5e50e4b092c25985f98f3b52d41ad8c1b5f3b49d2fa1a1a324b94b662d1) (br 147 (k 6 11 0x48aae5a88f64d25412ae5a98ed117a68a762d6920cb815b6fb091a2928d158525ab8b336cfe195612252548c0c849124c952ccac305212a4a56609a2536730d) (br 151 (k 6 14 0x92b06a9a463f696bf04497292c2539304d15fc0ca3142b0a4a98b4c2cca72e692b08b3534b921da2172fd98a4adf2063f53169a5b07092d5ca3848e6425bed7) (br 131 (br 150 (k 4 8 0x60d4d4ad234ec9196e63b4541262c1) (br 126 (k 3 3 0x16d5845cab331) (k 5 15 0x254b9a49a286cad4f5354b5045ccd46fa973b4943467692a929aa962fc9134cdf23e56a1c0d31))) (k 6 11 0xbf246a7c0d6f4ac1834f81cec9dd7d4b31c306a7d252591a961a34f585315267634468a4b0940e56b3898cec84caebedf)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, false), (93, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 0 := hmem (94, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, true), (148, false), (139, false), (142, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 149 = 1 := hmem (149, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 0 := hmem (143, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3.main
