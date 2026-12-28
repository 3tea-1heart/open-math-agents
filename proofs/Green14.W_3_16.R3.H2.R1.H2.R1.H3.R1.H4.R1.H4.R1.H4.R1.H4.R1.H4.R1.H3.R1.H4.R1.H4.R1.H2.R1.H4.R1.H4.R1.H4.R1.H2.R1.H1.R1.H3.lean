import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3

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
    ClosedState 115 238 (0x300040002000000000000000000000000, 0xfffb0100000000000000000000000000) ∧
    ClosedState 115 238 (0x200042800000000000000000000000000, 0xfffb0002000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 106
(br 107
(br 95
(br 92 (k 4 6 0x3d12736db444a2b5d434bd) (br 64 (k 6 12 0x9e91a86a8c6d1e430a5c454898b818c8ca2438ea9d2448ba229522e868754ed5f91a22b50714e922479264da22bd) (k 7 15 0x129124951944b8e63f92223c47a6c9128d6a4649b15584adaa280a8d4e92a0d6338eea32d49d2454a8922a6788d23cb7528b328c9325448a951259092848b529446a7512610a31849125d4a4e8a55996e11a28a329d2457a6916a5b94aa693a3697a1229d2f5127109d91a2e948a0a4e9ec8d1727b2948a2279)))
(br 90 (br 137 (k 5 7 0x26f2746443eeeadcd456e6b3b13e4e93952c5d11) (br 81 (k 5 9 0x123449325c983351123c9829b1beb691a4ec64b7) (br 67 (k 5 15 0x26aa3a6e99c2d414250f43467c6d1f15d274154f66a37ca517444b7) (k 7 13 0x8126c9d2444f9664e9364353222f3513b1913a59c2c489129ba58992534bc89371bd0f14743e528fa2f4bc189926c4dd2eea275612324e8f659d2ece1370b5053548c91a534bac9ac1647d276fa2754bae90b48eda5756dba89d266ce27c5c9349d2667a79)))) (br 135 (k 6 14 0x264a3182459224a889465324e9665e96e8d1124885b92aa33c96c12a8d5199421c955993a529b647d4697079255135296e21665a25666f) (br 140 (k 6 12 0x7f0dcdb132b6a8c5193a5e8a36091336ca34ca34468ba4ea7a1c57a11252a356d4f4bd609725b17a5c9944b9b6609bc469024c8b9234810a33eb042d136da225152053a2949d26c591be7a79) (br 75 (k 7 15 0x127146651464c90e4ddb68d0b985a4eb69e4859354f49b91a3f7d13d4d64686a2285a5293a3f7313d91a4a94da43ca6a4a90e27db75f13753d3d91a4a8d93d93a3f552368f93d53d1f91d2c4897a5997341) (k 5 8 0x2645d8e63fa544da8c28a2e9d8ea4c97adb1465e9674b))))))
(br 95
(br 92
(br 82 (k 4 9 0x1466f87a16a3c595b493aa2519365bc34ad) (br 138 (k 5 9 0x1e451122bd5744d54147b3a1a66b24ef25063ead12345d1e2cb3b3d25f0d) (k 7 15 0xb5927291366dc5d2f1271367f10c572de6b21b971566dccd1f9b88fcdd3bc7847e6e8ba4e5ba6cad2aec634c9b2dc2b66ea7a1e4997ef32317a2cf3d5b447ace8fab44faf5124a456947232894f37cbe15ab6c8cdb5b11f4d93e488919b41d136da26a5d0749da523dae88f59e7a48e1a97)))
(br 108
(br 90 (k 5 8 0x45c86911adb0a975a44091a4452e49946cf24e9aa22b3302274bd436122ceb323) (k 7 15 0x232b326cab28c1c53515711598712549f4b8abb8acc9a7812aecca8295c255991a7423e4aa5c6d28d3a812ba051abb32c19a7550a44445152482849e459a47194ea1a89146224c085aacc8c4fa5d3a2aa345186d23c6991e5115651a25134ea2a9111245c2fa2f4d26e8b91649c8d3a47c5323c654b89749d1f4d893a2f234555626c8d1d49d24546224711d566bd))
(br 72
(br 68
(k 6 12 0x1a7691656747d0d0ba1a69d2b2bd4f87f5585d5294686d542945d334952f4973f8aa69944519569a9944ea1a24d5ab5)
(br 138
(k 4 7 0x15a359e49a8d4651243f93659)
(br 75
(k 2 3 0x8d2d4bd)
(br 103
(k 4 5 0x1fc8b90e8d15ad30abaa8abb3a3f27)
(br 82
(k 5 10 0x938de498ee8d13a3ba7651adc1ae768b85aa748d949c449ab41fe52274f2410e21e4fe95)
(br 40 (k 5 7 0x25e8f96321b27948952b4f212a9d8486b15cb71fed323) (br 145 (br 26 (k 4 7 0x8fa5e3aa2eb721b270af27da638a4e6d) (br 19 (k 5 10 0x93ca4ab45cbd16b4352f93a2e2b8ee10d94c9c5745c77309266d) (br 12 (k 3 4 0x8ba6c36a1b2723eb7) (br 5 (k 4 8 0xae3f82f3711c7721a1dcdb2724eb7) (br 54 (k 4 12 0x948d6b3a1b2745c3715c7708d948d2611d493) (k 5 15 0xb79495697ab2c0aee66ac73753c9bc7d0f25284c5c2ad172f6aacea1b27)))))) (k 3 3 0x1354bcb4a5317))))))))
(br 60
(br 68 (k 7 15 0x519346d29a55d2b454d3acb52ca94922236ce459acf59b68b35368a12e59d5d4d5b5154ae129d16618c872a8550c9394a48248c394a612ad2ba9e95a9502cace5999d1715d3a4d55fa68579e9552cd1f234ba56a942549d2b44d91aa594887c8e769783fa962ecd) (k 5 9 0x359362ca7465254919093362a67ab45693ab50d66686a5692a13a9b1dcb2a5))
(br 56
(k 6 13 0x11733d1b4ad2736c8ba7667c8e829288f9ac246792e274ad1554b1908d4e866a74935e8848322fa74bd4f88fc64512355a0291448daba747f5288d574296ae69a746d2b4bd5a8ca89)
(br 52
(br 68 (br 50 (k 0 0 0x0) (br 140 (k 5 9 0x4a56655a753d08f43d3a1dd46ad1574ad3a56a945595abd0c2b4a469da2ecd) (k 6 15 0x49cd306d43cb34e9268692a4d94a5595a45c9751a342aca34e99a2748d144cd19aa5ab87226f0613a6693655a357a69d5425d1a4d9a769))) (k 5 10 0x6d13a49a5c9aa2297ad291a9a0adb6b07395e49ec65698ba94cf))
(br 48 (k 7 13 0x55164490a523d0da087a28b7232865be89d51535aac244a96a56c64698398ce9d34ccd25d1a06d4e9164bc9c19d3a3992e8d1fcd3aa8cd11556a2cd311524a1e469a69d25e322ac7f154ca11a95d156d154412956a89) (br 44 (k 6 11 0x9b09d8499a5113a4dc54a533c28d2a558b315669d54514e820a32aa8a29d2ac935e82ba2e9b21aa32469d5a83ba8c379029d1cd4a89) (br 68 (br 82 (k 5 8 0x13b26d9a7f26a4dda58ca8c8c8522ae7f08eaa4d86746a748693ab5) (k 7 13 0x438ce9f24c9b11951a541fd2ab32ad3512559555454848d68b25d3e55af442419154cd8c8a3288a346ab423c368ba6b17a51c7cb3468cd5148ba52acadb0919a84a0437804468fe5e946aa4d52956545335098ca744e91a2d2ccd64321464ed6702b693548d1744451204aa444ccc94566daaea1b3913b192093b4d4cf24f2f47c23e6a91c5e12b5)) (k 6 13 0xa51542f53b33d279195547c8f14a6b33e2e2be7f24c9d1ac4e94a2a8c7512dd2797846aba8f5e5559ac24368a26790d8a9245e9154e94a9e8cf2953d4a95b19))))))))))
(br 101
(br 135
(br 91
(k 4 8 0x3295a95cbc4e8de5a88f3ccf4db47c8a966cd)
(br 87 (k 3 4 0x4a51922e9392e99) (br 103 (k 4 6 0xd73d2c74b12f2f2b2a325f13) (br 75 (k 5 13 0x48d634ad83246a3ac2a0a2e9a8b9979754b47c4e91a4091248972529e442d4d3fa8cdb) (br 63 (k 4 5 0x575dc4799c33d9c91aef27) (br 55 (k 2 2 0x19c57) (br 51 (br 85 (k 0 0 0x0) (k 4 15 0x3191a868fa47a94b92b47328cb31ec8b16c65)) (k 4 4 0x5595c47a9f1730a91aef27))))))))
(br 85 (k 5 9 0x66c8d4d454970be9294745d279192f4f4a3a08a7ac659a3696264ad8cb3c91a82a5a32af) (br 140 (k 5 7 0x11f4bc5cb712eaf11a4c8975e95a8fb3c9ea2666a3f27) (br 90 (k 6 15 0x4bc4bd754f55944e6a295732b4979399349616b48438bb2f4f513af8ad25ca39188ba8f3557e96cf2be3792e91a96264c23888744d22af1239790eb7) (k 5 7 0x2bd1f33cb725e8b9466da5c6f12f5ba4e8b84ba94ad2cd9e79)))))
(br 92
(k 7 12 0x12f48c971561b49914697a3cb6aba5e8bf1f03ca6e8f9ea6d2f170d659a3e24c952cc9f07d4358291ad489a56ab34d1e0aa498feb353d2b47d2f0f27ab695a1673515b1942d6a4655142e1e1fc6342c9b1331915c894b89b59d2b232b355885a2e8925d1569b7c42c8b9ba3e5993647d351953d6356d2b6324ad1f1961e24c9721da6b7)
(br 77
(k 4 8 0x52b7c911ecb704b8ce89265be9396eb3)
(br 89 (br 108 (k 5 10 0x2163795626b0b464711567f4b93f0f21e2649ea956a55b3c4ba3243982b7) (br 96 (k 6 10 0x339164a95651d1f24d2e2ad3f0f07d5a92a21c77134934692eaf0971dd1a4a6321268d9ab7c2352a4992eb7) (k 7 14 0x2bc9d077978751de261dc8243ad45a93e8793a5b13aab25c21ccd12a971569f878358ae43ad4cd678b519a8892e4ac65be8921e438994b8cd6784ea355e690afa656a2bd2f47e96a0843ad4899ba4616a9919e1e33c7f37d0f2d89f378952d4994b9c40ea55a3c9921e1e12b0f4b8b51fc4a52b47d0b8ca1ecd6795f1c51115a8892b1913d5f632996f9e4b7))) (br 137 (k 5 10 0xa3aae8f9698ba4ed308f2bc7b455a73719eab135c48a594ad30f22a33f1633d1547852ca6cf19) (br 143 (k 5 10 0xb719e94a469aa2a4cc649199a55d3745e96515b6d326a91c3c2269651a5e2de46b5) (br 149 (k 5 15 0x29a38d1d5721c9ab7c91cbd3749c69abc29aa0ad297d154f58ececbaeeaba6e93c3cb7) (br 71 (k 6 15 0xaf2dca548d093354549c698cca64691e54946569358a0e24691e5495a74645f1645ef286d3ca69612674b1be9f671124896a33da75b) (k 3 4 0x16aaf37cb7)))))))))))
(br 139
(br 101
(br 95
(br 92 (k 5 7 0x13127a56a041788a4e89b43af49892f2909d4f4bd9c95aa5) (br 108 (k 5 7 0x5353d08f4c66a263352634d468dd25d232473188a7446a2251952b5) (br 84 (k 6 12 0xcf19e8a8b55b49d33448af46a22447550bdaaaf2592a6a291a27caf29f1649f3a24f0fb3915296f26b04ea968a26b4544e531f13d2b48d9485b43d335153a55923a9a3731) (br 68 (k 5 11 0x4695729d154e95e48a949494a88ad447d362d48b3891abd29a5ea52cd09d8face98a36ad) (k 7 13 0x408ea329272dca3291245e8815a99a5295b1915a9aa5252c24122bd2bc2a922a513ab5335025909b948ad9c8bd848a5334ad8c9842457a5796e3759a1bb114e491528cf569a4294bd14aad9489d2ab1137d6114a818c8a533c9748d319c88da945a95b354a6127106d48840a75ba445390a4354f4dd2454a26d6a29cab28c9f2348722d5a79)))))
(br 110
(br 141 (k 3 7 0x9ea5e66c9cc542d5f) (br 162 (k 6 10 0x2324be6a6da654d0d66d99b411322ad8a6695a5d15a690972ac9f29cad9a8ad33682a6a04a583e1e6be4f51926d2e4c61e33556a5) (br 169 (k 4 8 0x2669ca469b57c98b149ca832723f19) (br 176 (k 6 12 0x4cd4f89cd515425195049acf442eb2b6a2684cbcaa97a84a2221e828cc9c264c5ac8a246acaa097b39) (k 7 15 0x1094cad4a52bca70ea5546365d02e191926c91dbd4a25d6a232992255e56939294af2d4adda941465154f74e2b4812344ca72a550511cc93d4d46bab339066af88e87a476fc5a74a793589a329e9334d5234c52f2174f59d5fc586fccc8ca9ccf42f86266a5cbcdf0d643ce76a4f531d38a5cbd1111339cc9354bd3d1b34d37edeab)))))
(br 90
(br 137 (k 5 10 0x19e60df44959c8b19ec2aef4b5a55f12e54d9f19) (br 151 (k 5 8 0x4c4a9a5c98aff73304859525bda55f262a2c3c62a1f4b) (k 7 15 0x388f647b3c7735cdf2bcad11a296da35d3a43d6e569e49192e988df25e962dd2742ece87102528238fa98a5c7735cb726a85b3cdf2e95e23c772c2af35cdf359354a4992f50f3d04ba042d27a568e44b9825d9a8a24ccaf3151a1f42d1349d2b451236521b48d27532275570ee44b7c85c6d4a1375d274ad888cf25c9d21d7aa3)))
(br 85
(k 7 15 0x2b2a2c94a2a72bcd3cc5cf56729e9e94f51d534ce6212ea926c99c2f161bea942ecf4114f4c552a894f4c53685da4a7a835f19a5c862a6b594f5095149ad3d67a5d544f6f6a59595156728b3357d31c583394f33bf866ded4ba7c3c3351a4f44b9e4a3335523358a21c974dc8c2f6b210f8b2474fa5a7a66c649e8c7abea2d35399a9334f45ece63298a5f13)
(br 135
(br 75
(k 5 9 0x1234bd274c485a8eb929aa0abe91a8ea5a4f2913d57d4fc593d4bd3553e9745)
(br 50 (k 5 9 0x22a44a9a9d51467913292e43159e919728113a94a8a8d) (br 45 (k 5 7 0x77291021dd145716e731314554e458574f96e9d) (br 40 (k 4 7 0x8946a329d24e98a7b29584b9) (br 35 (k 4 7 0x9199e8119e608eb2915a60c449913656a328d) (br 30 (k 5 10 0x1328ca75455852914e3d936459be22d9e5b8b7479e4b9) (br 25 (k 4 7 0xcf37c40a7c8b23cb713a22c6d408e64651e8d) (br 20 (k 5 11 0x466aacb91e9494a9d0ce1b9ae6961cb710222aa728cdf27d3a4796e5c95a79) (k 7 15 0x4c54f13a949737329e98f344f5619491e5ce446be624c545a7898ac29d4a6e68d14fa2ac25cda44d9290e8a544973584a2d3c6da6d1b5528a2b8a3136b0a343cd553a5c8042b3575dd3348d4b57f161e54d515612e69eb3d046099f1914e29c3f5b93e2dd1e0b0895399e3d9be4d87b5b93e478a55c898a7519585450d25bca51a150f6458a74f91247898e2d7f253731b6a5d3d1a1f)))))))))
(br 151 (k 0 0 0x0) (k 7 15 0x2253e5b91e57a7447d4caca6293ca44799f1b14a274cd1023993a8d19e529825c8f696304cf1984391e1e96e57a75292e64613e47a3f23304cf2392549d392db334f4a228ea0a4e9eca553514571cc6b91f21cb791ab69d2d92333cc122450652496a64ea8a8d32c6447d1ab68a321cdb5e9134e927495399e89f23c2791e572bc4d546cf47e4697)))))))
(br 95
(br 111
(br 82 (k 6 14 0xdd112274ab2055244522089735508c28cab25c932c8476709d5489d2b56ea8a6a49cc48da964d926d709b44962489728f1b62e5366ea971f) (br 136 (k 5 9 0x11a4d5ba8a912b11ba46ad4948d238962c52528cb34274cd9892ea9) (br 148 (k 5 12 0xb12b4cd08d4f562579464e88d5496a5ca5c498ad5bab29acc4d08d3ac8ad465b689) (k 7 15 0x37539122ad314a91026e96a11e815697254d044688db426ed3541283b3035cba2647d650225c6bd7c712344ecfe2b8d68fb4cc52be6998b8f2a4ba204732748f1175346d264f48dd343ce844c69b9562446d6446d9498953416d898a3e9718b155bac447aaa3f9268f8b12b4a917e9a4dcab516625f4b98a9194e5bb35))))
(br 91
(k 7 13 0x129444b146c3bb6c5ca6c4ddb636e4629ef69da3644561ad869ac48126284a3ecd314d9a69442d89656e366d9365f0a9468ea9a8d734cc5588a988c5426eb12748891ad90ba4eb16b62aa4798a4301c2fc18c5498c516c9b8fa5c2e44aaa44e91a2eaae8da45b68895a46c8f26d9aa5)
(br 86
(k 7 12 0x2b69999e4d19e791b7292764bdb655894b4d5b49ca98dcc484af2589721a4b1234f2234813186dd5c5328d2f9498b5f5374a4ab2e54a6b23246863235b64659a67a3ccca728ca1212f9aa04f233d5258b14979a163c6791a6edf5232969648ca5d58c5a2f3633609897572af2f6d8a6a3ca355eb71f)
(br 81
(br 141 (k 4 7 0x9b15b14cae4d88d20aa494a22549b2c5) (br 151 (k 3 4 0xb9d2d7b18b3b) (br 136 (k 4 8 0xc51e45e99a46aa44d66e91a2a4b99ed913a89) (br 166 (k 4 5 0x3c9b2c515662aa44e97a6c98b39) (br 171 (k 3 5 0x129234316969d93739) (br 176 (k 3 3 0x4548911acf) (k 6 15 0x3695f41235292fa94a1ea8cd4a0a6a949b21b59e5798b3926a4d673b169c9a92923f359ce749aa73930c54e6a65591a9a97294e244d6737f26a9497a35d4b75)))))))
(br 141 (k 6 9 0x27ca79ae9b94da31624396a528ed5b1ae9b1b656ebe294dd335361ba9bac4d96295529e9cc8d5f5064e8f) (br 136 (k 7 12 0x18b3b22d5b36ca2aa6574bd236522c29d1b7291fd5c4a5b6a5cbc4a98a469b22356a364b14e88121c489c4735e94a66a3c9d87635d366d9454a6ae1ac4b36f26978b11e4d94794c56cdb64ca62765e26266a74a5206ae1ac3b18a9b16262a2c3c90eab36d1e5d) (k 7 15 0x3566b24ec699b6c4bdec4d4a5ba8cf12c92ab52c26293af68210eb2b891a224b95892333d31949294c4cf9ac948a99e36e5f610ada2c9b36e4b571b66799a1e58a6c97b266ab23f4b97d34bda962bca555959505294d64b39)))))))
(br 83
(br 105 (k 7 13 0xbfd147f36467d5c334cebfaaf1106c93a6d2251533d332504b9bab39ae7f0fd7f27d3267c6c9493b26a9899e9a929136ee221f94554c9d2e46dca4bb44eae11ad6d34a6d9535445972eefe2ed674a636ad13e8fa1e47e2ab7) (br 110 (k 6 15 0x36d274ecab26c8597623d562da9687ae64d50b9ba3f2f0d747c8fd5d4d26d327b06bcd49b465274c93735d1f111374c58a85a4e4d89b3dc6cb3936b99395ccd698a3ead1372ad1f9aa3285936c1) (k 7 14 0xcf304a5146929828f8af23ca78ee15e8f8eec2b99368cb1423d1f5d8b6a588f6db666e25e5791e4db6d1947ccfa0a5c33e9633cc1859374ecf635cc54d89d16e7315c8d2d8c5365154c4cf304ca1ec9b4bc3c2b513978ad4d64a889375a50f46726bf91926d8226e8c9fccf43cf662da31ad695554b4648cdfc8c8bb25d8a66cdd1347a36ab)))
(br 107
(br 110 (k 6 11 0xb52f4a50f6338e64dd0f47c445bd323d862cdd4b478be67c6c2229ca3d1f5888f5a93e39a36c113626c87a3c93588b14e8814453e2da9b57d0b4d54adf) (br 105 (k 6 13 0x21eb1314b54d9265493f1113d9883ca6244a6ca93149fa684d926b18ab7c46e468aa62b753c1fd1f43c9f535112dd1b9191b37d1299) (br 90 (k 7 14 0x91a6267a8caf99e7b19e51a3c4793546546c10f660a62b0adc43cf6272a5a1f2347ad26793743e622c4bd60923305315bc944f696b9a6e2d8b160912988b6dd59326f3952b7c27a2fdfccf27d4f9188e42cc5a58bd42cc59bc6c8988dbe9192347dae97b11) (br 135 (br 50 (k 4 6 0x4cc94df305111826c97a5496e8d) (br 45 (k 3 6 0x146810ec571cc9d) (br 40 (k 2 3 0x12537d11) (k 6 15 0x13644ac4a5444609be92a344da9f414646fa4a60a220b13a23c732751a152225894b4687ca588931562262df494c1444f2291be5b8cc4c5be60a4a889112dd253051a3d16e60a2252d1a47)))) (k 5 9 0x8f136b73044d8ef2513f1129e4dc6c2c28d4f5825b8c12347b33e4a2948d889bf19)))))
(br 137
(k 7 15 0x69b3d5b4c498d5c69d346996a33e32df4bc628cf265115a931262df27c94b3da627288a9acf4bc8755ab4565899aa6214a58a6a5ea667217a58ce6c24ccafa6a62cbe9aab8ab12f4ba3c7b1314d51e97abccf8889f11e4eabd5a2333727b6154cab6093527a9aac4c11369f11e45abc9aab4afa95bedd0c14b84094adf3156a5589ab7c9953da6b9)
(br 143
(k 7 12 0x7726c92a7323162b54646fb4c37cc18c8db07329ae67719e3f976252df2ec7b579ac6f8f69b69847b3ca2a1298ca4994d56aad0c18ca4628256a04994d4a55a8df2dda6b92165d9b63d8cf5688f2b6ae1b65d95b454de722b4b52c4a54d50b6f982dd)
(br 77
(br 167 (k 5 10 0x88a62b12d4a52b4c52e42b5ba629729f0c16e98a97) (br 185 (k 5 14 0x37c97374564472e4593150919aac9466dcc5be18a3eb7c5faf8978790e5b93f37) (br 191 (br 173 (k 4 5 0x6da5c5a89db152f23246dd) (k 6 15 0xdd9b627a66dbca33f8865ecd65ed9b36f2e4ed1b54e8e19c8fc1a66df2b29e99a9f16ab7146cf9b6c197697)) (k 7 14 0x4fb1ec50896fc6415b4b57c5b6fad42b3354f53b4c45b6fa36dd18a6e8dd3fabe970989e61e9189898252b7c7721c9f5596a6985492e5aa32df2dc36c3c9f6290f27c5694a4a9315899a9eb7c52ccd4f5be43c6dba132df21c9727cad2dcc113d6fabe5b93f3946d7337))))
(br 71 (br 173 (k 5 7 0x316333713762ad43ba324669e9724e988df3051146e6edd26e9196ab9) (br 179 (k 5 8 0x2968795e5ad3c48e9ec524e42d19314764f4ad4671642cd6dd18a6f96eb9) (br 92 (k 4 7 0x4a4b12ac5e98a6f8461da5cb5) (k 7 15 0x4549b96a87a474f29e2f26e6b0d667d8425e6e5aa46cb923bf9dcb08ec5346453e1e8c8df14b67a1e66d3d565aab485887c9d354650ba790b314c4ad2aaa6246d3962d3f4642d35455555e531216a5d3c98a6fa3298accd51942cd648c42e6e5319a87e8f2e4d4c51828dc2d192369194d4452f4f4532b66a4d50f8593946d8a8cd3f1613542e9eb6aaa989359eac256a338b0f66d94c859aefedd)))) (k 6 12 0xb721caf2ac9f13e455be2ba46994812165d8f6ab4b96ec50d32d4ab988af2dd8a952243055e3f95a438c14f89727c9aabcad295bedd16a919566986d4f52e4396eb9)))))))))
(br 136
(br 147
(br 95
(br 91 (k 5 11 0x9b2c4cb19a628c548db2510c54695a43952589ae6cacc126178ff3b4a58a97196a5) (br 101 (k 5 11 0xd96e92e870a24492e52ca42748d6e9b24495a5494aab12599889296ea54af4cf) (br 86 (k 5 12 0x3749d977b28b3376fab6a8a9aa1a22cd358953491025295d6eccc48952408a9678a2c5) (br 51 (k 5 9 0x2aa92af55d4b440b749d3342cd0e4f8de2ad9e524af4ce4625ea646c8b2ae5e8f) (k 7 14 0x275454a429c9727d3b572eaa498b1b1451949d4a6d68da772f0bd2ac87488f226c9f2acb31ba9d2951225a92b3c87589b28f09b3285b4ed2f4ad1b399234e8872247919e43ac4d9478fc6e9534a545b589dab85edd4c55263646c8b4ee5e2245e90e55b744f8dec1a5eb313e55b3d1e490376764c652679c49b628669c4a9a4aea1ac4b5794c2a4e63293b14d234e90236458dd54910f333151e5d)))))
(br 151 (k 7 15 0x5995a5796f670b3b391c586ce5316632d5e4f9ac34785585968f0cb579dc19eb321c8f2bece3be5c8796743cabaa8dda08a0a736796a9c166ab678cb4b8bfacecb5b8ee1970f25d412a6dd11aa09bb0b28296aad4e5ddcc156cb1ad9e12e55ae6dd4b54f4f0af96947544af54dbb13) (br 137 (k 5 11 0xa7c649734c2acd3b58dda3abcb7aa6375195468ec1b5c56e8a516aaa8a629aa56a496ba7a8ecf) (br 102 (k 6 12 0x1374ac3c96652a521b529294b34886d55d0f60952a7166304a953a7c4cd0f608e258902af24632e1e69adc5cd4f5390f12254aad66cf) (br 88 (k 6 13 0x1ba95a3c23d0f1fc974edbaa711e8784ba4a8f43d324b50f5e92d43e529db5c43daeb716ead92ed30ad47887cad7353d4e4b52343dae12b55a44a943d66cf11229edd4ad1e42d4eaf) (br 74 (k 7 14 0xc5364c12755d434aaaba2ad1e60b74438d7949569d855a9cd728ab314c8f64d5767d9c4359ea995694a7614a9923cc12deb39f14567956a9a521ba991b28f2dcc1ace4425d0f678cf6c8af43d0d4b5ba375ae4de0c205311a5ba4e8996285d6749d5494b75) (k 7 15 0x8d3655d5b49d177ae93ab52944e5554ca7667b7495a6e879365b8bd3054e5984edba98aee67a9c5395e67ab4b316a5695e5396ecbb39772cc56952539a6cf27c9743cb7cf8b5304659bb67c8823dba6999ea72b4b326f06102b50a74caf4c12a6ea87)))))))
(br 135
(br 85
(br 163 (k 4 6 0x6b2cc4d98a21d5b3753cb08a7564975869ecb) (br 155 (k 4 8 0xa7132c52fc4cd4ba2a629daf629c7f4bec6b3) (k 7 15 0x32f2f2deb5a76dbcacbf10b4f8df4f15a5f8bf5991e5446f42d19314cf34d4e2fc3f37caf1bc3da9ccf1393352d5348c3f4bc6f1bd9ca7897a66a9a76a79633542cc534d4f8708f1ed4e5715a599368712b52d4f19659c8d53b390e97)))
(br 71
(br 162 (k 4 6 0x12921cb32533126eaca6294d3499) (br 152 (k 6 13 0x9726ca72cccb51d6735c9a93691d3c5252995996b3a9e9d1b23ca9294e645396f8b0ae35a663d8d3458c5a593737) (br 182 (k 4 6 0x4544397aa6dbca7d4d61) (k 7 15 0x123372cc26d232b16ea3b2c9b94e59997bd0db9ba56b39f4a514db3afe5366f592665be561b7639be543166e5396648ece2dd9652d37ace2c9ba4697a5aa6a6a4dccba3e0462a32cd2b25252d50646d70879a98a8c8a5464dd859b64b6d6a38c5919194d6a74f))))
(br 148
(br 107 (k 5 9 0x6dd354929b3358d5355c5769296a66a9c8caea5b3b) (br 157 (k 3 6 0x2d3554b5455752b) (br 162 (k 4 8 0x5bd6b23269d9d632cf5754c12ecb85cbd47) (br 172 (k 4 6 0x19653adca3aab191970b28ed3) (br 187 (k 4 6 0xb332ca593659862d354b959475359731) (k 6 15 0x4d94e2ba44636aa56a4ab29355d465a57a5a694b59ebb31262a514a5354798b34a4931a6a5aa9ea495e7ca68fad6b3a56a66b4aba36d2fb199b952ba99a9648eaaa9e2cae94b4de9aa3aa781))))))
(br 78 (br 89 (k 5 8 0x4ec584f2a2d349dab258a64bd137516765e9349b94ea5) (k 7 15 0xa687f27c9322c1713e4592647ab8af1fc8b9b90e14c674b93125723454a55bafc4b89712edf28cb75f98a56a6c1a78b5e5553162aa689b1ed3751662a70b7cad0b4bd4ebb9315053548d2f59e8e51d6e4b8a75dcb7c58632b2bb96e9925d4db0a8acb)) (br 155 (br 50 (k 6 9 0x5b95a9b17c557762b33b4af0e566a65ba9c55676669575a56755662a2ab2bf0992dc21d686e494a2cc515c094d3caaad7) (br 43 (k 5 8 0x298ce314cd518f65ba9c6ea9a9697ad70a6abb26315466f96ebf) (br 36 (k 5 7 0x534bd0d25b8e663102792926cab35514e5f93797) (br 29 (k 5 8 0x16eb30ce4392e5bafcd70f685a9c2fcd726cc62b4f229cbfcb959366aa81) (k 7 14 0x1be5bacc22cce6f9464b90e5bafc339465b8f6a71162de16d713618b6f65d830ce439ac43ccd7e4ad0b26cb71ed4e4545ecc5196ba042955229cd74c9b226ccbb066d95e9988735afc8aa62a735d02608442dd665f87b2dd4e6b85bafca735d021f0d35388b2bc7f28cb729c875f90b6b87965d551b47b2949dd354509b54cc5022d))))) (k 7 15 0x29699a76bf53ca7a6c67a9acb35c32c9b53d2229e91d48fa4bc97cae7666ab2316da6b8972946bb3d4d2d331a2a042dd7e4ed6d5654e2dd966b94b296536669dafd4f29685a76b329a4c99ecb266b1b5e8a731aeb9945564d7b38db4ed45a79334bd454ec5b1ed4b53840a8f4f5cd3753))))))
(br 151
(br 91 (k 6 11 0x2e66592f2d12b43a7610d8329e6e2cca925494b14a5436aa96afc5566252982b51b2b88b32b53323) (br 111 (k 6 9 0x256a7b744d5bb131ba5a92e4dc6755acc29f2d375414b897374ee24a9aa62b543b2c9b90e4b89721cabb6aa24ec515c52962a6abf) (br 103 (k 6 10 0xc508fb090b1fe3686b75230b358e8e1b854acc5b338cb23d134b90b3154eab28e42eceab92b4d4a943845b2c8f44d2eb5156525522ae6a12e712cd8abf) (k 7 15 0xdd2574b139315356ecdc4cc8c62ad49a8876592a204a962aac598b348c9d9565edb4c51565ed46ce9a971236bd4ed29ab88d0e27f4d4a9438ac99a6c9b75106e48d15b78863f87fcbb14a4cd66ebf16a629b6658659fc935fa5c25d965993725e260d649d5c870a309c439ac1b10edf3725d7e9f12e4d47f315ba294cd2c4ad2624ba2aa954498cd48a92e6eb157ea7))))
(br 155
(br 111 (br 107 (k 5 11 0x69a32266f69b22cb78ff1b13294a6b5b23645ab79b2f645a36add1cad917530dd53706b3ab33b) (k 7 14 0x4d91e971524e91e4f92b57b4d19162898da98ad43346f8c8b14b89dd2d132556a5653126b3b55acc5654f2f6adb177736d5318a51a698306b4d9b77754cc6564cd19b3194956089a6afa9699a571acabade7f26a8aaa35b9dafcabab2a79a71bcabb18632c6aca648dd36ee53d594c68e56513a98c54b5514d55946676dd)) (br 107 (k 7 14 0x2765bac45ba54bca671316234d1224a5bac48736ca34d963b094528e328f0c12deb251a266da7c99a4a315355856a3c90b4d5516e8b723c5f27da76f2f6a890d535834ed4642d51466b25bc6b4ed621628f27db74f2ae315198d8972c4a5478a92ccce4d55146448952c551852a343d5f50d4b56ebf) (br 95 (br 91 (k 6 14 0x364b52c458acc628d92a4b134d35a691b56a1a96cc4a514a98952cd12e5994b452b28690dc1915296de33eb7b14db0beb63f94f3b) (br 71 (k 6 9 0x26b3126b4f44ca8a6a8c91525d8a668af69e0c2b4b14493153d136ea2a4bb6c8c98aa796234e6323) (br 81 (k 5 9 0x56d44cd0d68a94e6caa44c5556ccd4b3c64468aaa2ab22f52948d1525d2234952c5) (k 7 14 0x599c46d8bd33472226e2918b348cdb299335bc2718aa71fd5a2b53315c7f0b96f61c1f2bc7f15dfca6b5252853a749aaf49ab76626698336d23a793b556264668a314b356d5c4c4592b5a64d8c197a7162a331b09d4d6622a9225292354d8716fa5acf3bc0993bb99a2aac5a78a75bd8753d338994d18c874ee8a26b31434b33155a67)))) (k 5 7 0x28aaa69a3c6d99a51a7c48c58ad58a539a76f18aaf))))
(br 163 (k 7 14 0x16144c23d2a2ce2658dfcbf8dd34e269f2369196760d619dd3ca0a5a69dbc558ab48cb525a98a72b0b758a5052d4e545a8a6a19b1b19a96ca46299b458c8ad23c95a36a769b3c6594e59abc5fe468c9a6b7086b76561574f4d8466b296a629dcac95a775b28b735987914f95a66a31825aa1ca09ba8cb3596375414b451c645bb4daedf) (br 111 (k 7 13 0x15111e359965f97b338ef870ee4794b6592a1dd8a25c77262875fd9c4cd96359364ed135fddc99a76d72565149aa756d5745999ecd3063217f3b42eaa4cd0ba0840a349d26689a577d5a8b527695afcd7698b321c975848f54dbb57) (br 78 (k 0 0 0x0) (k 7 15 0x9aa2a9891994ceca9a5333133bfaceb99494e53b94c8c46676a4a8aa09414ee465154d94c6c95a2665885acecb43aee23c8d90e89b2d2e46c6b516ae11ea2c6447a1add1b2ab5386ea8a98a8296a331b42c8cccd732eaac9934ed2d4c63626571536a7236b8ab578869572b4ec9db66d3ad71b2af23306515414c63646e4643676d72bd7f4f))))))))
(br 133
(br 94
(k 7 15 0xdd2466e96a69c7c11ea3cbcdb658c12de6db2e9e668b9cbe4e9dc3c5195a53966af1a6374d3b090f464b534e5225e9eb2c46a96a72ce36cf2326996a2d4919622fb4c5891e9719cdb1c64a0dd47ac5670a5a5cd34793e678d32794f23ccf4388f34ccf3d36e363025d91e52cdc8fd84b39626dc6c2d4d6529b7296084263694ac246dba35cf443d2e6eb6d96d7)
(br 88
(br 87 (k 3 4 0xb723c69a9c9d) (br 91 (k 5 11 0x3cb34d72361eb321ec11ae314cd23e87b5d1b23053629669712e304a56bad4d3) (br 111 (k 6 9 0x569726291f2b21e4969e9b0ee4788f43d9e569356e9731f23e96894a5a975368225a97224a53061e0ee3892a97225a647dbad7) (k 7 14 0x236dd18a6099a305bb1f15746c975a4dd8fb4c2b51e1ad2b6e88fcb48db748db4d4e2ad66cf033d348f23e59b3d5a495461674ed464ca9cc525d372cc8f9788f2accf60c3c48c4f23ccfc9a7648ccf2cc33a5c4356a4699e52d2e8f9294f5bd1f33c48ccf2956a49dba63ccf4ba3e3633c8f1222da5d2d12e4b51eb526a8fb744f6523752d47c3d82d7))))
(br 148
(br 70
(br 102 (k 3 6 0x16652adccb37cc1) (br 151 (k 5 12 0xcf37ca08ab4b549a2a4eacb2c5355757d61505495653b87caca2aee84c7d37) (br 81 (k 2 3 0xa2c7d37) (br 165 (k 4 9 0x52d1563264c111ed711e8f95f371830f10edf) (br 74 (k 3 5 0x304629125298359) (br 172 (k 4 15 0x55c3913c65664df2446b6b996c1274a7314a5) (k 2 3 0xcb48cb7)))))))
(br 82
(br 90 (k 4 6 0x1ad9659cbc969e43b9365ba6ea3) (k 6 15 0x6f9465698253499304ad3c8ad304991e8c113256982792891f4dcd72dc3c08f4d67b0f1dd2d465964d92a53a6e255ae9724e57a1e6fa6eab))
(br 52
(br 75 (k 5 10 0x146cb26c952cc37e7252c6d28d3d4349592932b91662a8eac1) (br 105 (k 3 4 0x1af23224cf) (br 85 (k 1 1 0xdf) (k 6 15 0x37c599414b64632cd7679122b4cd4b582304cf2243e334c12e4d7148b348cc133c89198cf2247a33489304b9238c115ab9224a226d3735cb6304cf224cb0f))))
(br 64 (br 75 (k 4 5 0x1091b64ab1462ad43689a96a1ab9) (br 145 (k 3 5 0x1592acacc3d3726f27) (br 166 (k 3 7 0x539aed34dc894b4ab) (k 5 15 0x1674d68aad49e3e47d274794e4f52765a12ac9ae66b3c34d2d67a335b)))) (br 40 (k 5 10 0xd33349d2d45596ac11c4559a6b92242b52d1f50dca8c136d23228acad436a5c56b4ecaa695699) (br 34 (k 5 10 0x4e96a44972cb19c7112e5596a5cb0462972df11f4de9616a799e9351a72324d0e979b699) (k 7 14 0x434679823686d4b8ad5a9a76509d4b46d4b8ad4b56a33da73525a868da6095a212ad315a74d2ac8f9be1966b972c148c66ace1e1e49525a36cfa86aa49d0fac14b85bb2c378963c96ed73156a18a9ca37232249769923559d4304b9878ca5346d274ad4c92333d6a48ccf698b48686d1f4ad436ca16eb534c5a1bf3d2b52d9a8cb254a72cc96aba1aa1a2f96636b14b90cb96b0460b34ea39)))))))
(br 154
(br 109 (k 5 8 0x23e6bdbc8fd84316b33712e8c91f464d76ed14a6932a51a6b9) (br 165 (k 4 10 0x56ccfa2b7cc11af2529a57cdd2f4b523) (br 158 (k 5 6 0x91ae4ab1578b29a97cdcaaa6e6992b6e9592e50361) (k 7 15 0x14f4f4dd3b2dd471ba52b7ccf2c2265721754bc64dd4b4a6ade5ba8f0fa2a6f1f127494c16795e16a5cb2cc187865c3d6e6b9be2de6e43d3751d64a2859c3d414b6c2928b95f561aa887d5cb71ad7fc591e2e70f5052d5fc65d5525538a6c3d411bedd9594148e9e58496d163e1bb0f544af1ba6cd150953e6f2f))))
(br 82
(br 166
(k 6 9 0x6b99e4bc8c95a472d10d6792d4fa6e4b52b6f8df4cd1f4b5aedd2ce5792e53a8e6fa6eab25aa2a7b0f)
(br 172
(k 6 10 0x256bfb2c43532e2cbc435331b37c5196eab9be2d6368ce2433682b6aa2a2a3375156958cf91ce49ea72c1)
(br 190
(k 6 10 0x2e4d921a5c90f37d56691829cee49c8c62e4a24359e43cdf55e845597286e248da6e2ba1a5c8df558e4464e22ad379c9392e55a810ab33eea1466fb3d3b3892f28d4b36e721e4ab2e55b41)
(br 196
(k 5 12 0x6fcf5414b5ba8c9561673d28d6b1b0954b956b9156919ba5ac356f)
(br 202 (k 5 8 0x12d4251926e6daeb39056cbd32ab884cbcdb9c8519be56b74cd5b6eb41) (br 208 (k 6 10 0x24f3d5e509464849beb5d25552d697cb49ea5b3906dc6d5725aaacbd321b2dd3356dba899465092e55a4b67341) (br 214 (k 6 10 0x4e4ba9379cee44f6725e55abaa049e8da2acfaceb1a569ba86a6446cdf19ec2cbd3237d2f568ad2dc5b9af1b37eea5b50d4b67341) (br 220 (k 5 9 0x23e67a4f1b3048fb7d571278d9569bce45d59647d278d9576f96d4b67341) (br 226 (k 5 8 0xad173753053921a9695a9ca042b5029d956391ba5aa649d8cfba8b95686dc6d6b55d324b67341) (br 160 (k 6 11 0x4bc7533d3b29648ccf3765e6f91943c79b586fb748dcf6ae991379e8cb28cdf365ba66adb7523284972ad2966da1a49e5b39) (br 64 (k 4 7 0x232a8b1a66dd4ad156a2a6f39) (k 6 15 0x11b3352f1193750f3498c9c8d2750698d91eb7a1acf21e6faad3b21a5c857434b9234d2559392de76392329c936a5a12168b525e5a368ab3eb3ac695a212c8cf52d465ba3761a99))))))))))))
(br 160
(br 64 (k 6 13 0x12a23ca337cb7594995c94ea6a5c6992e43cd7b8b723a96525a754ca9a55c8c264d9146a9658ad25c993651e4a8b52a5ae21e55ab55953b3c65a4e47d2b15acb678ad2d5be232ad539aedd) (br 58 (k 5 13 0xb31b532b50d965a749b04bad532d725435d32dd29c18d32a9334b9) (k 7 13 0x8cab5252d4cd19e59aa4d91592dc933656615a86d94b1a122d1b28d918d7126acb7dba43455a1b2321a1c89759678d75153b42491b74d9a6a6433c952cd3219e995686f8935aa64ad1c5ba668996c972511ba6c86ba3e87957235345c95a6cacc6f8824fa1237d6a6cb75325d1232cccf4c87d33c952b49b2cd52265b213ead2edba6697269)))
(br 76
(br 178
(k 5 13 0x10f4aef3454ed63624a2ce54f2470d4f5090dd8c8dd584b99e93d9ca1b59)
(br 184 (k 5 8 0x4ec9ee046cd1492c242d4b992a1a9e9ba3763359) (br 196 (k 5 7 0xb0cf49eaeb8d574dd1ba9cc3496a366e956b7a1b4d) (br 202 (k 4 9 0x1194e49cc352523655a72a2a12869ba5165b4d) (br 208 (k 6 13 0xdd0c11e67a3e9ba2d479aea1a5d27aaea1a6eeb4aea1ac69b26e9828d0ad35ca9315a655a1e34cab43f4a4e579c8aaa4f5ba5165b4d) (br 214 (k 5 9 0x5e4d94e46ca734542453aeec2919ad90d67982a69bb59) (br 220 (k 5 8 0x4f44f5ba752329ca1a92a345ba5a918c5365a64b5ba879574d) (br 166 (k 5 8 0xb7a1b2318ad32aca2c3c565099eb7428eb5de68b2d) (k 6 15 0x13d43460b745150952519aeaaa368fa2bb195d555c68b526eb0b067a6e8dd869745750d5a8f22753d8c8b0cf50d6e9d446e32aaa7248e1a314c14364a8d)))))))))
(k 5 9 0x40aa5495641a6916295a5c48154c945693a6e9b266c2446e4648d2b69ce435d529ca932d))))))))
(br 109
(br 151
(br 135 (k 6 10 0x17f672ce8f15f470935fa5c4f95e479ba11247a27474bb2c5cccb14cfe21a8e9991eb708b5fa8e2274765d1e11f6f11cd737) (k 7 13 0xcb2dc8f25452a9cc51964c4a8952a5b38b92956327c67ab894a1a8d91f6f2ef1f9b85493aad5394155447d094888f4e952a517c9ba668f997155bafc23c952b56e5783ba6e8f32ca086cdbd1f4ce9a47d333aadd7f230cb5f9414b56e47a26a39265d8cb2fd4e9726e0adb6a34c54d54e26e4ec4d094552315f46c355e2ae9b92e8f18b1b2b57edd))
(br 145 (br 135 (k 6 10 0x26cbf19c17f57bfae6c58aba67318fadc569ae94972c12dea3a629496f4a46cc369acb29e96a7a53c57cbb56358d721cb79994f4c63f25) (k 7 14 0x26c4b9bcb923c2a75753d8b11e2f93ea7cdc65c34a7aae9b9771b4694755c1b10c65a367f2ed2e55c55d468697acb4e48cc6dbad72bc4d93323456eb26ca674d9b8970d6999335bcde4a4de722df378d86b4cd774ed5a46e9e65afcb697e2956d2b48d26ad31299899a849a74d5b8ad2bc47a1a8d464bf6588d4658254d0d4dd091966b931365095bafcd39290962d294dc9bcc6731f)) (br 148 (br 105 (k 5 9 0x1132dcaf29c89a36bf28a2fa12ad96e3d8a9c6c8d96eb12ba692f6631f29a4c8f69891f9296f0f) (k 7 15 0x47c6598a11e62cdc6295c87182b735cf22242b4893ccc44c97ac1238c5288c532cd72dcb62243cb043ccc4cb0f21e4953946dae17359e8f0f6594e972769996e52eae11e9cc4d5b4666e29a43b7c52ab44badccb879ae14b4535d091b49a8a55bcc63ebf)) (br 160 (k 5 8 0x1ba8aa631f2630f4dd2511b4666e2fe9e4649b6fa1f3b) (br 163 (k 5 10 0x16ed72bcdf43c9b95e6f8a2aa69bb745bb4e3e47ca6cde1e848c121e6ba32cb4e62735) (k 7 15 0x53d6f57d570979badcaf11b9bafc99a124564a4de368cb7c609be4dd6f0f30e5b8df28cb7305614b5194966e495ae37cd74c525a786fc56ae4b44957f371128aa62d314a6f9828ac64659829cb763e11eb595a5cb04b717e5366e4b96edf0de5c96e4bb2c6b9962e65ca6f315b5450872e6d6239af4f8fd5c60b265b69a98c961f35))))))
(br 145
(br 151
(br 95 (k 7 15 0x7721c974dd3512ec549c2a48b316ce439532e6ae9b88b93ab43151f2511ea9a6e7111eb3b1649c97bfa6f1b11a4eb2e389529aaee4ad1b9b8ee4ba8cbb87f33d2e234551c4468e2bd57c5c92e47956bbcd50e4d45fd4f35af4a593b2ca6a6a588879589710ca56594d294b124e36b7) (br 135 (k 5 8 0x5b92ea5ace15ab7c5b2c434b965af6b5aa77314d24d6f2b) (k 7 15 0xa8a6a54a1c659665da5c774dc1528719d3a408de868bb9b96a4d4a925454b15564babc6acb3dbd0d65967270bb6e8976284b94a47d4c59d2ea3a4eab2bebfb171b43596157675984baad0d958974363ecf1352951f658774ad3723c95256b32b51a0ee9eb2d2b4dc2659643a3c952b56ab7)))
(br 141
(br 103 (k 6 9 0xcb10eab92e6293d65862ada9dd5d7f4f2829d8b6aa49dc64c5a78a931519a3b5c65dae2735b5f99613ed7304c52b456afcacb2e9f27) (br 107 (k 7 14 0x1474dd2718f3f8b1233292f4519664fa393bab9472f4bb9bdfc4a6fe5f17a6591e6f18a28c5d8b54d9fc26cfe2b9763f4c8a352ce21fd96608a52c54d10ebd478bb32c7f37d3c53eb24394651e7a55e969f1574dd6e5194f65caebf) (k 6 13 0x57d272be772cd672cecb1263f8bd2954156929295416595b32ca55056e11e0d95abd11eb1504a514a431625194a571a66296e3155a51d6c469623354a23ca35ee5e6ebf)))
(br 146
(br 135 (k 6 12 0x53d590a7b2d313172e67a5c6ac9347d2f772ce4ba1c4d572a9a52a088f162b91a6bd96665ca6635715765a3ebbada32e62b70a0ca50d54d3632e9e29753297299e835936a32dd7ed7) (br 103 (k 5 7 0x232ad314cb12f1f10da7b5c949296ba9e566df57) (br 143 (k 6 10 0x5ea8c5a9a64b91e57ac45ad161b2b728d3611657a1ccba5cb765afc659a6a78a3365bb66c94b2d7f6712da6b1294a834b282506525897acd) (k 7 15 0x5656728cb10c546b34d934c668bd2358a20456eb25899a84a62c513abd93ed34792b22c43116afd6c7f4cd6e4eca696ec53355abf0ada3ca34cd7eaf2822fc3b23daf59d5bbeb4e4644796ebf57e522977f63d5f6bc4dad6bf59ea62be28d3b57cb75fd6c5fabf332bebb9bb5c2ad1eaa89727cad97625cbb4da968f26a4cb2aa6a8c86972c1097a9972cb6b95f4f))))
(br 156 (k 7 15 0x162a6cdd8a69996b717f1ad5b157674c59632d1e32d3b5b8a32de6ebf11ec59724f6522e64e62e6e4a4a5d5c9ec9d374f8b927d274df1e4649b1769d936a5a648c9bc9f27a4da328f26e5c93ec132ebe1369da8d7ed70730ab9a729ada3e4ea3956cf0dd2f6ea5f859eaf2917a9aae537b18576ae369465aca456ae4a6cde1217ab9b68a6cde631f) (br 166 (br 91 (k 7 15 0x8d4f44d9663ba569da3ec52b4cb1295be62576c6848c55444cd22abab7595ed094ed2b9bafc12e95c7d3b5f8ad2651ed326e5699669d1c565674689b5fb5cac92b5accb35d599491f8685fb5ecb68d1fb7aa70f) (k 7 11 0x21a948f24a61ed71ae57a1edd28e156a9d3d1f67897578a7d1d5721a978793d54c8f62cafa7b2910e9ec35ae10f1f129ab92f0f5fb2c2ad294368eab90d27e3e23e8d3755e2cea7a3f4755c67a1e1e2528690f1f43d7e15695a7643afe6ead)) (br 96 (k 6 12 0x43d1f26aa3a4e6796e2ca5ceba5eb5cae97acb334ad948a4a3ed75cd67a9847abe4fb5d1f9b97357) (br 101 (br 186 (k 6 10 0x17e5a94154d4fcf99759cd799c9c9398a6b96f0f1af1f132132af90f352f53a4d4a52645fa8e879aebd5c9655749aaf49aacaad336525054749d7359ea757) (br 191 (k 5 9 0x4d4dd9e959a7c9d1f14f4cb12252d743d1fa5ace292afc9d7e4a59b57) (k 7 15 0x1595264e9ea3f352628aa7abd05497aceb5b295f8f243a966686ec9e7a712ae53d4743eb25654621e8fd5e961bb2735e7a9914f4d46ecf4cd93a1e8f90f33eaead1355645a9bb3d3364e6b92949cd72de1e35d358f8accd4a5b2266ca6af89))) (k 6 14 0x191accd4b10ba55535248b14d4e22cd329d135555154e93545559bee742fc9b254b33153b8d1622953a4d1325292bac946b39f454d29c48959675959d3259ce28d2eb6d1622fda6ad1622b652cd))))))))
(br 154
(k 7 15 0x62a570f44c96c7c6eaaa96a9687d4d6f15f2fd2d8fa269396684d14a7a1258d538f96651d1f49d09a29cc5faaa6e94796a968f14ea38a751e268489787a4a1671353e4eab28e27347898972cc8717ed757d131aeafaaf6b61d534ec4f5966fd1e1e2c4bf0bfad977138f82fd3d87a5acb3064f29)
(br 157
(k 6 9 0x9ec6423269c4e374749d0f1662ce26df0dd316261ba55a9e9e44d6614f0f21a55b76562be62a043fa4ca50731fd2e2da8d7f2f)
(br 160
(br 151 (br 147 (k 3 4 0x32d0953d73) (br 168 (k 2 3 0x10f4251f) (br 175 (k 5 9 0x5f99621ead32d52812ae4b92cab92ea52ceabdac5997f59) (k 6 15 0xab2fc5f91b4352543f2e17ea92d4ad2c4a51c856364a92b4bd2c48e1b4af2a8ad0ada394a8d31897375094352543ce36d12e5f92543eda7f0cb25433acca710252afd537b)))) (k 5 11 0x43d1f16b8fa564ae1ea3d7c879fd7b14e5fb4c57446b368b190bf4f54765866c7e3727))
(br 163 (k 7 12 0x2f58abdaa25657393b748da3f2d096c7e3695d2c564bd659665ae270f12f9398a16ac55ee9628b1f49d3d2ad0d96865e5eac95d9e946cb13d58596608cb97c4c62abe93c7e1e236991c4ad13d8db0557584a2b7e322571f44d0f23e53ce49594f1b37da729) (br 166 (k 7 14 0x47d7b2bebd94562c3c28b5f3163e87cb4ab1778f9bed30991d4bd2c6be62aa243cdd17e65d7c57d7e96956a921e6e84ba3d7ec5545022aec521f6d5444e25a87d9d57132972589725645a970f11ebf498bf15687d9d5707123d969708f46a9d4a17f5f5446eb16b32f) (br 148 (k 7 13 0x28a9eaa7132cc8cd5c55d19afcac6285f94b45526be57d395165a54da61bf458cc7c4ad5743692aaa5a314d39891937cab9bf6b34d5fa2a7a494dfa9c3c21f3d6595a4f636bb865d265aa9a622bf1ba285acb4d39cc9c52d2d3b877ab94b4b50f5648d438cb23c954b95725ef65385fa4c815658a2fca4a8b2d196b5c3e4f2f) (k 7 13 0x49c3750f62897af90f939742e97e392d254a129ca04548a95ed5125a5fa3e87d9d5711e4a97e9711aa70a789a1a87a1327b2a942951a4caa2196dd43cbf9398b591ba0e2810e2b1d945fa4ca5566a6b793924959328bf2d4296c6974792d425394c53d56636bd)))))))))))))
  · exact (br 132
(br 130
(br 152 (k 5 10 0x94ae4b52ec9497a6685fa7572b716ea99bb4d16f39040cf5295a99a2757a5b92945572cb14311) (br 140 (br 106 (k 3 4 0x48d0b5a515) (br 101 (k 3 6 0x28499374cd2e515) (br 156 (k 2 2 0x2f4b5) (k 5 15 0x2649f285726796a6697a5fa4e919479ac6c33636b724e47a3b61)))) (k 6 15 0x197274545792a5c97f1d1725a99a13e85a4eb933485a4ebb2f4bf8d84ccf4bd334b95b85a9733d4a523658b722a91ae5496ac7d3513d4e52927a94c9d358d8b52e5964d5494a622525ab13)))
(br 140
(br 142 (k 6 13 0xbf2a5411a4792d4355524299a3c96a469c45b8de6597e4b9072fccb6e9aa4686ea0ea95e96a811aa2e4e230981408409ab3949ec289083a3ea640939195615068ab790748d72a1) (k 7 11 0x4e507b2ab228b3941d2591af49391f1c5154cc4cc064649b544f53183a866a85d99e80c1d1528b39165a3a028ac6e47410cf456722de66918855c55192925ac897455ab0b20e6590750d39152c8c96a641d434e68a494bd17483a64b52fd72262a0cf565286b1c550b0c52d4b92f4b650d2ea5d1e36405ab35))
(br 110
(br 136 (k 4 8 0x13f5264aa0a63612165dd4d1b) (k 7 14 0x41e46bb29cbf125919235a99a62a64b926693a6241c8ac6cb991a8ebd03dcc53d49c998d854936bd65a0e17b074e42f6dabda8e8ac6d2791d049723e0a7afe8faf67b1b51d4993a66a1823d42bd264b95664b0b0c24f682348a9388f2146a932c9f2fcb5254cd408cb4942a5273167b1b52492d0c5d9965a9265158a39c1d1f508bf10b408f64fdc44950285a1d1724a83a36752f5731d))
(br 95
(br 136 (k 5 8 0x94d550753ca2a526ac946aa52839228dc8ca6aba5ecc541) (br 106 (k 6 12 0x52416e5e9633991858c8e822268bac66a94c0493a528ec344a55d1751d3893a4a9032512a5b90e4f96ab9) (br 131 (k 6 9 0x5ca8b1f4c4536729394d9890d2e68246cb95ec8cb79654f5158d91ba285eac573352ae5aa8a86945a58a5aa3394d6e6b496756e471d) (k 7 13 0x33d3aa697a8f434b91c448d3f50d1eb4c744f501becd4247574cd1350d4b5a5622a53e8eca431527436469aa2e52d8f0809aeaf2359c316474f296a1c5d1f1b0c65e84e95250d0d48ac4bd9490d16280ca4bda685f454cf2ae9fa728da4f23a088da86a6cc52557d279a9554f54329aafa871f8b9234363ab7))))
(br 145
(br 131
(br 75
(k 5 10 0x11b80acaa3af4316be3793eb1354cb2d447abebb)
(br 90
(k 4 10 0x4e9965893f5b2dc9b31498a831f28347)
(br 65
(k 5 9 0x2febb29e2eebf0128298a731f1535150d49d62658b15b97acf)
(br 60
(k 4 7 0x18a5e9733911a5ea233150527)
(br 55 (k 3 6 0x2dccf32c8727c8f) (br 50 (k 5 11 0x679364fac4284c5a2a3686aecd5334cb0f6439964daf4b9) (br 45 (k 4 6 0xbd16e6697233ccb5e976a1) (br 40 (k 5 8 0x58a8c87122b72f4a927c5899a659525c97a46d76a1) (br 35 (k 3 5 0x9b27c5b9364f976a1) (br 30 (k 4 7 0x2a65ca856917a5c9534517a5cd5c6d) (br 25 (k 5 11 0xb733ccb27c2a49127d625e9725ba3d8155454946bb) (k 7 15 0x2c4a923aa0ae4bd23611aec19e8f3347b5897a4391f0dc7b23d6e1fca35d9364fa34319762751b2e4bb508bb606fab4a82aa85409d67a3c9b2dd625d9aa5489b5e87c2a5465b9364f8b12f4bb5151b2e54229))))))))))))
(br 146 (k 7 12 0x15757d0b058e3cb7478de4fabe2a2b131501455339f88d2d45ea863e9b30acba66bb867ac4d52d4a1614b9ab8c2c7ebeb39dc5c9aaa9aa22c4bb33cc556d51a296d315015467e2d42a902a1999112f535546634f) (k 7 11 0xaba377365d852ae9fd24ababe8bd6c6a8d5a6941316374f13565a2229aa2c451751e525c9575dd6745d4f8dcc44093a949293b972274b94a596314aad15290b7b9ae6720b746c05492e4b56ac7c41936505aa1625a936b7a694d65927456370d)))
(br 160 (k 6 13 0x5cab73d33c4eada2c67a5c97b314355914d56cf62730b4759e23a93a6b3d24e4cd85558391f46d338088d972a28bd186c3179888db3d3342d5188a84585424466245d1b80a1a8aa3486a0297) (k 7 15 0x1593546acd498ae32942c42e9a3ec44b0a7ea792956d852533f2174d8f82c63b3d2368ecd52583a1a2c2a697a86ca6634b29a5094f205619291f83a1a4a535286aa88e1c5097286894a16c2ab6a6c7c8bc1d0da5df429b3d8fa1a47d77988d54a50b4450daadcc9eada869294750b2c294c949faef3526a92c1d0d0bd4950d94cc6976915594a2e85a235f)))))))
(br 136
(br 88
(br 135
(k 7 14 0xb4b14a107916495ac8cf5483c9bed24dc8f4c93716b455665325159a990226479225599bb749bd24b085b94693ccd599ba8a694795a42dd35a697ab594cc494847afc46ade2ea48479264b9944ce6ed1b169b1dc895cc57d3cde518c1574b9912bd33cb74cc04404cf4564a16e8f4c96b07)
(br 155
(br 95 (br 75 (k 3 7 0x5dd5d4f51569244b5) (br 68 (k 3 6 0x5793f3346c8dc5cb5) (k 5 15 0x10149531a6879ce87abeada2ea5a4a61a2355ac124b151225a9765793edd))) (k 7 14 0x9f4fc8f28c571acbb1365d94623cf657879264af369128d09f2bcda2bc9f3d912a11434f8f612256a6c5b4788f2254f579461368f1329f28caf6694f27c711ec338b648a3ca728d8a2bca71e57a11a858e28f2bca35db748d851b14c12ed3216ca30b6a2a16bd314bb9295b10c4fc2c51aee822bd4e9709fa7eb6494afc352d2f6525bc9f1ae662dca715951536a7a7caf85976b5))
(br 110 (br 141 (k 4 8 0xcf4e5151574fe8662c050b43513) (br 134 (k 5 12 0xa8ced5f18a534714db2ebdaa2afccd0b44c9ca6296c9d07) (br 64 (k 4 7 0x24ac4ab234d4c8926244a8361) (k 6 15 0x4cc5067e8bcc4496be2d2794e489a697a44d322bcc7933afa3c5a4fd071d91341d312492760cae4cd0b32a775309b42d1e23d274ca9244a7761)))) (br 145 (k 7 14 0x25aa0d3d3f2651756ca0a7e8b8a6abeaba935b29f0b4ce8a53cc4aa33fa98bf2d51794c9499a362f6a645e53310b567b1e469335cd7e2b2d6b1496d4499a8b0ba78c56257b5b50bbf957bb8cf5fcbf2174fb394faf898a9e96a8ab511b332664f0d18a26517a894567a0307) (k 7 15 0x67c94ad92e99cc50729e266795164a1c51a5093140525436822532541d0d20292a1b41c88abc954145c44ccc91c394f5053f25d1541efa20e86d06e65051541c8dabf1726289a0e6fb4afc8696542d33a0ad426559a2892cfd4f45d3354d1e2034f49d138d8b492aac8b254c94ad44daa19e60a63272770786901436532d)))))
(br 84
(br 131 (k 5 9 0x10f0818090f8a8e76115b679262ec93a896f6294180d144c52380aa35322ad5) (br 137 (k 5 9 0x2fd2d464c124a514d599cfcb0a8a949ab1717f570b2cccb59fa9a4cd29406626092f37) (br 128 (k 7 12 0x48c9730515236948951e4ea25d322fccb2ecbb2d1023a91b1d65b6d1291d5395249a2fcbb4d29e99a4ab58422b953c485fac25f236b0a1ecf4544793297a083ea5c2d244a185af43ca3246c8dd354520542cd0b7b9ac28c97e0d7370de9a90a8f46d82182bf8a84caf4c12fd2e6356d1554517459585128d) (br 140 (k 6 13 0x11d5e851c8d855a4894fd775129c08c8eaf49fd05764dd8a27cb2cc4432254f3311e21e8a8db3c5392da98ad29d2db29aa494d55eca44498226ebfa36a0c8c91a36cf3069e2dc9733e1f0b) (br 146 (k 6 12 0x11eb089f9bb14a71374b50f2d58a4994f330863152e2f875314d560c2c28361408ca47b3c8b85dab56126cbf9b89b2b5ab150d55a97ebe97aa699b29) (k 7 15 0x22a2d57653ab42b5763a94f6d1615da16aaa84538ad1747d3350227cea42d7a5849b4cb1448d1e594a725ab50d3176288f22448cb54ed3e5eb1496a9c939988f16d68565256824fd14b2c6d9e23c99aaea0cdd1b8a95326e91a1ead2f4cd94cc48da5217e50ccc85ad4a8a174f5066f49236a9a5a9485da16b5165235a798a2b331431722a85d066f43))))))
(br 96
(br 148 (k 6 11 0x10b2328596e13e85ad4bb2df46431339ba1e8b8accdd434e702466629d94950c41c6537939bc2f5122d483102bf25d8a4148349a6c8ca9280a4a66925c0a2693a6335) (br 134 (k 6 13 0x49c0a29f99a4a495464c96e26f335ab149395e4c96e51aec838b593b3c99a3a92a369ba4e9ca5b0b15e5d89b5196f01) (br 106 (k 5 8 0x11944d4922e9986b2564aaec04579365a96f0b1355195ebb202a0a4b15) (br 141 (k 5 10 0x464cf44cbb232a198a4c93e5ba2f010b59ba330b22f15) (br 155 (k 7 15 0x15c6b2cb6f08f4ca735b05e219315bcae35c045aa2e26ab2c5e02890d612d524d29ca324ca3c98cfd1362889b15133315e1d4893c8b52dcaf2b4890ec8115f024cd354952d5651f0b0a1998ad2042d3684392a4ba3cb72d9464658553cbf1d8a7a3cbf2494f254a32baec4cd125069315) (k 6 11 0x45d1317f3f55c98a273322691a024785fc054d21e664054355d278595753d765353b147014cd0b2ecae0d70108753603332ae93c2ccb5310f988b2aa2c52333342ea681))))))
(br 128
(br 102 (k 5 7 0xb72f43555e46c8f5d97aa1246878d26ea528116e79) (k 7 15 0x8124e9e448ee83aeccb16e3754e2bcbb2dd323889bac294abc99a529ba62a744894abd222b22a8fa989b4611cc22ebb8d9fc479323da5c4de3244a4542bd27c1ba5ec652d5396e266b729d3e518a72dc9f308b728cbb348e204fb74cf488fe519194ba9c46adcbb4c8aca6353204ac8aa48a6337262b6a5b1b51542c51075b89a5f848a84af5ea1a28caf4a976d5))
(br 80
(br 133 (k 6 10 0x99a9e7328a8123c99d84d508f628ea14cad5d9334d51b44cdc2d541565454cd259ba9f4319e918a2c8e6e5061f19) (k 7 14 0x1335ba98ca26517478a6d6e8a13f5b0bc8f2b6579b9134dc4ca2f51b796154c6ea9a92cdc4fa9a9bd1666c51375044dcbe21c648c9b4dd2266653d19226a2a709cd44a8a249bb158d11953ea6b0de444927a8dbca0aa6a2a6f334094f224a9a8b392a6b0de56f08953d396251aa9a3aa0ccd1ebb46c3da822253927d2347923123a8a055b4cc3ca325066665a29132fe36cf))
(br 68
(k 6 11 0xd26aa1a47ab43d98a9b11e32a1aaf28c9f29c5a94e15a468d2b55d846ad47d27cad628a2ab23ec64c53751341d7a99)
(br 64 (k 7 12 0xb5989a485a2a792aa3166289a1b2903d8c6cf42c93569ba5e846a9cb72d4ad16a1ed0b5697b4514e5ac345ed558b1920a464711b45dab56a4347d0915aab58a233292b4c55050b5e905668910914f92eb528cbd334ad6ea651d) (br 60 (k 5 8 0xb519e53ab4cd2f433cbb568cf1d47f2ed6a6e97a99) (br 56 (br 76 (br 102 (k 1 1 0xdd) (k 6 15 0x43c932dc9f28ca76299e6e81db146533d6a5e91e9115a5e9ba7d0c54a4cf24ce6314a724ccf18b293291f81)) (k 5 11 0xc519a4909f2b4a345d8a8aa1646d9e6918aa48bd98a1b29216499ba5e99b19)) (br 52 (k 6 12 0x8b234b728c4a59e4988d62ab427d0732cdd234ad628dd67ad4cd1ba11e5bb3d5a4b48d2529b24667a0eb728cad629262b48f5da64d5) (br 76 (k 7 15 0x24ccf11abb1074689ba4448c8d571fcbb28c9f4b8ad28e1ec5046ab6a24950b9492541cc248c4de8a488fe9743d8abd17a4dc8f87a0a46d1acd09289786a9d8add13742d0d46d8a03d9ba61174e6c5b2845b166621a2eb14619486543425c7b629bb0b05f20ce7654cc628db293a886b151b4a4fe3152946d0d67976b5) (k 6 9 0x6286e91ac5334926ad240ea5eb166e988b52fccd246c586ca411b335958a45c6e91f335454e13ec525cb529e524a443d151b678919bb3743e1719))))))))))))
(br 128
(br 148
(br 95 (k 6 11 0x133184275631722c1369d22ccf5b8e32516f3911722d6e62a331b26692a2e27b174b56252b0422d6e47d369aa32d5) (br 75 (br 160 (k 4 8 0x46ca3354af32cbb51531) (br 83 (k 1 1 0x137) (br 146 (k 4 7 0x55c9aa8a989319fc3c62cdd19) (k 6 15 0x13755d0f1b8911a49d9f4a544d45d8b7e4dd0fd1887d847746489caa6455c6d28d33871846f21e8b)))) (br 135 (br 60 (k 4 8 0x162b7304b92a4c51aa6095d0e6b30b1ab19) (k 7 15 0x57533494b4969378a435525aae44aadf49e8e2c2ac25493685d046aa4b192c2a6cb4a69aa60a4a19eb732cd5378f4498abb04d532cde4714a4e962498de510a52756e679265196c5c97a5493a26445589262dc9916e5495ec132c5bb54de65)) (k 5 9 0x2651f30a3ba7b25263172174119aaea5a28aaca773f2873747d0633d1f2bcdf19))))
(br 133
(br 150 (k 5 11 0x8dac25ca1aa2c7ca2a8f6f57d670cba297247ac691c3c4e52546eef37) (br 145 (k 6 14 0x5c9ab4fabcd51b535474642d34f8da9b3d1728c8a99730f9e9575ee6f252ba4653d92ce4b1ada17a4f976669731b32e9f4115fab95f9baee284794669e53541879bb33) (k 7 12 0x5145e93f1b4d45fd439b89e897a7cde4a4de3e5653d4944e59e9b94a4bd0636a11335dd4a2b37b2b23cccc9160897305590d59c8bd99a3ea5b491f67c6452c60d3c608c54bcde4a12e67c9682a494b494cf9a9255066612ed532e324d51952d49505378fc3c60a1a8f8a7aee4bcde36dd)))
(br 139
(br 135
(k 6 11 0x585454dc4d53f2c5724fd4fb0a8a56e6f2528ab79722e6c2cb26eb0972c11195f8b1519962e4794656ed5)
(br 110 (k 6 10 0x9d1ce6a8fa470709d0911ed3b615155e5857acb1434e66e23cbb2a6c2c118d5147fb6865a9ef62ecc132e864e5454558b1b) (br 95 (k 7 12 0x4dd451c44e9234796138c1c4885a55248b1a85b68152853fced37bd98b1b0489424daf4a6a96822a495314a126ca5468a92549bb28b946d234dd62b71352966e8d972c1052a8aa122ab1306722dd69234f2284bb2c54529569448439fcb75c8a528632d5) (br 140 (br 60 (k 2 3 0x16d3355d) (br 80 (k 4 5 0x282b924a9ccdca0d145b97ad5) (k 7 15 0xa51b4bd146449824d9325eb540f8d541a464e5259ba34a0881469aa332bab697a23d451cc813551a3d1726a91c5194e146d54dd45469445394aa28c12f5aa5b135469024dcb95ea82264b96a994b0a6ea29aa6f))) (br 145 (br 70 (k 5 7 0x2a449672d5182a79aa92cdc28ccbb698abd96f1b) (k 7 15 0x46cd50fb69146678fe48d04265aa495075c9259ba36a1041ae4d546cfe2e4d5518d51f6d2998f42c4c5519966796e4d91c4de6a0eea15b98a510b78da6e6a96c62d7f41d729ba362ddaa651aa9ba366f0a15b952af98a79)) (k 6 11 0xa69626ace46acd5254f42e4d5b488ddcd9b332b7d7cfe17d0733d46354b94895f4de8a2953199d049ca36a18bd2e6834b))))))
(br 145
(br 146 (br 76 (k 6 12 0x8d4352d2366aa1a4b50dcaa76a7995de9a4a09aa0f341de9f4ab946bda6687d6446eae4e9463fa1f810bd50a32878cab9) (k 7 15 0x43a7667aa4b91424292e578a0ce449665791c53a46d824dc52d37a0a3c9d0fe24c6cd4955caadac0df5522fcaf5caf45489b8baa9a097b4d1525e9394e836a85192fcbd5ccd4508b4a84d2284959c8af28cbb33632388bb3c8519368d0eaa12558228d72d504698a7930581acb124dd529c97226c67a0c5ca72a127254a3447946289e4a62d2c0d648fa6f392a69ba36a91e4deb1)) (br 153 (k 6 10 0x305534dd0d13d50a1e565952f57e286aed50a9cd5154c50d376aecb28e6aaa6565319bce4356fa4c53956ea62dabdd25895a489868bdaa33153e6e4ed334d) (br 62 (k 6 12 0x13d464232acd766aa3a7a96c1d1b0accd50d526bb571765e8a9cf45ccd60e65a5a464a94352d316361ab35abd3cab9962e4bb55e0e2eccb2e57b2de3741) (br 76 (k 7 14 0x604a52e4cfa1e37aaf630bb37ddc4f519aed6483a369c95d436afbf122246ee5e491c092d4354a5cec49b95743e764e6b3a326e2b35d28e725763296a1b9521a96a322455743ebb870a15b94632ccf4ed5257959354bd589575d9195cd048c85ca97355052d8392da68b9436ae316374f) (k 6 10 0xa9a6eb71730711a5ec6c5eb54abce49b9aa434d5aba0e658a9466366257529e9bc6d3919e5bc1ccb29ad5a095732d1941d1b272a48f28cd06ba6f)))))
(br 160
(k 7 15 0xb6af65ba871b2f6a1b75374c45be372d4cc515399fa6e99c644fe36b79196a9724666f1517e6ea5b0d1ab0f1ba5f8b93553750e322baa2a84dd1726aa8b19838dd998a7a97072ae65cfc9733d33878b932e624fd5b27f0733d319290750d399685edbd6129537354b12e62b35)
(br 163 (k 6 12 0x32e9e92e6ea969bc6d1544cb5937a794e99c644fccf50c97376325365a29f194b60e9884eb74974de263753725e2b35) (br 166 (k 6 13 0x4948aa86a8cdd4b0a7264c550e3699b750f143a78999ba8b2d12d2fd61514d5293378f845a5a5fc7e0e9896b4c55d4cca78992d4dca78a8995664b35) (br 169 (br 154 (k 6 15 0x6e8914cd459fa969da865148783a6f190b91c60e6a8c133e4a99c3c2e49d5257987aaa355458c8c16ea6f1f4c48fa6ea1a7287cb4839aac3a72b594f13) (k 5 8 0x11343c55e3689a1ebd2326ea6e87d644fe369ba1e96a636523686a269ba1ed5)) (br 172 (k 6 13 0x52c86a26a7d7c92a9eafa7e99c6498ab7373750f10750d61514b6b54a1cde3298aae9c899c3d194de4a464dd29e2b35) (br 175 (k 6 11 0x24ab122a89a6e87b5565099b55452e5378c8cb3556b4ce264cd075ad4f28a9b9543f0bf839ba67d763e4ce2a2e5614de4b35) (br 178 (k 5 8 0x21b4f5745b946a72642dd4e4cac48ca1ed511347a6e465aa2fd7335) (k 7 15 0x1254cca72642e4d2450998d93a9ca348d91bbf14f2fd3f55e365c93b891ba50e6e87ac44f492a2aa2cfca2c1e3231299c66964666e87b548386099e9fa670f0a1a72a12fd732d132a2b75378fa6251460a1e8397eb913d4c8de4593f99b546acde322733f43c9fc1ca74de2643d1f55d5d2af3329e2a0c14c5730f4dc41d729bc664b35))))))))))))
(br 140
(br 92
(br 95 (k 6 11 0xd5116a7a2e5a92999a252520e6a9253554323da521e662f49194a4c4a4511d55220c5aa1d4a508af28526bb05295e7f2ee824e54399a4b15) (br 90 (br 83 (k 4 7 0x81414f71b4e52520aad) (br 87 (k 3 4 0x1131f091609130b) (k 6 15 0x2658222d0f408a998c7c46c91a1e3e7f132c51aa14a349c53120546458d55488b5696115a86d053226542bb2442e932a1a726a8995089bac735205294758a494ad85a7c2b48fa1d1262a16cb))) (br 110 (k 7 13 0x2824cb04ad1f44ca828ac1ca0a2b2524aa191d505332647f8f9058a898c75372658aa30852049156943518b2b1a9ea2a9dd047b42e364555192a9c23a811ed35415464995a20e8da053554851c1d1b52aec5189960a4aaf) (br 80 (k 6 10 0xc2459c491a1e8716c47d469314aa0a0a50d3948d258eaec20a7524d8291c2c9ca622dd4aa711d3a9024b5322dd7ac5) (br 60 (k 6 13 0x22c892154abb0fe62adc8f24c9109331696bb838a828b0ca489f63e42a8c5d9465bab48589342d1f99abaa78931fe8224c89244fa92a7c5e94a294872456e4291e4e5464154124e8fca50b8da4aa7) (k 7 13 0x4a53d1023092289132c12733148ca0aba53c542651e489260fa45932bb24c8f52915314a55b8a928a1ba2c294e24ca167f2d2c11b53e23f1714c994548f90abb3144c9fd460f652adca791e4f8f685c6d2553a0c5b94a519270f))))))
(br 96
(br 73
(k 7 15 0x4cca310b5e917a08af27ca38e8612660ad383dc754141732244a3c594126505476fa8104197f6141d036f13657a1ea090f3da2a4cc6d28d0f41ede8f0e2269064ce9289a4b29252829324167283c34b4894a82bf21d0b16c6f234a199897264bd224a92861e6957921d46d5)
(br 98
(k 6 14 0xa9a6e4fe368ad6447a37892363926e8d9445d26e5649162616b2a6481434548ad5753d435022885aa04ba1ec4542d332914621f8f2528696d0bc189b284a3278a128cf71d)
(br 103 (br 134 (k 4 6 0x46d049914b1d414266c329) (br 148 (k 5 9 0x49c8e90689996a4d844759689906a4a174323e93c6d25) (br 141 (k 5 9 0x264bd146bda77412ca2fd434fede2825b52e8e5cc5b1bcbf4c63f352da2f92765afe89c150b) (br 71 (k 5 9 0x4cd0b1bd4b0512666aa0a0a145595063a85d844fca5d1ec2ba90ba1a0f6f) (k 6 15 0x14124e9cc141c66aaca8227e3a82a16415024cc82a045a2449920a811d885d852541c82a04922247d284ae0a3355650b20541414cb531036f))))) (br 93 (k 7 15 0x26e6aaa497294a105fa3d5e549425694a11a3790ea925ca5284b76917e46d425694a285326d08ea526a91aa94788d438ee5b9432f5354a55a529320ea4ca3c7750ccc9d85f23cfa4a64a0fc8f8b93b57ca10fd4f47d32a3) (br 68 (k 6 11 0x45c8be858915a8126e93a644f946244ad17a9b5aaba474d58b9332923a9a8bf17ad51aa32dd54394ccc23c8b5095256961123434e55e43d2e4fc2c459354a66715) (k 7 15 0x22c9dccd2515e4f94f59d4747d0f9ea2a948972848f32c3899623d42af1426ea7cea20c6aa844f95e6b1c852a847d15e4d92e879ac8641529129a1a4a6a9298d9d49a27caf1164391e65923375154f9d4ae2ceb54cca7c3c579964b9154f9d4c30b))))))
(br 84
(br 148 (k 6 13 0x8eb2c25c5ea5a7165e7450f3ab71965ba469912e4c53f45686ad04cd0d5a22b435bdd4205964c8812f50b56865b3d3f4556f612625164eb39419f8b55068f1b13f45d9e91a2b250e2a8a82d5) (br 106 (k 5 9 0xe22dc8ca52244493d5460e546462254abb24c9192e52c2c998bb2b68315) (br 142 (k 6 13 0x1412f4b0a46585962ee0e518a55ba0441d7aa0e2c53df45196e63c7142ea6c5afa6528e83a1e28ecb494b743d07b0887d4f1654efa8f1964e4515e8b753892a04513292554683451458396f6f) (br 154 (k 6 14 0xe3b1282992b483e7483dfd7550d39494a08ca4551a4c8eb612829ca862ecc583d148a93f4c5155068692cdc685955656abc971145592f54e14a911c53223e85985652c6acc553da0a4b1b) (br 82 (k 4 8 0x20f535145dcdc5e9229893da0a2a8fa171b) (br 160 (br 76 (k 4 8 0x2b4dd33551495551ba2f92e91d948da6f3d) (k 7 15 0x2151515a42ac265a73652fb9505423685a7292b3e464ce76495655462e8d11b568e22b672429514f5158392345d962d12341c430d4914c55a32cb56e8ad3e856aea42a7365131376ca61545254551a451252685f96ea8d14c28aa7a6694485a2a4f56e5f99a49974a9846b3cbb47d0b8d88daee6e692368390a4564a545159cac2bd)) (k 6 10 0x246915446ea04b88d254533a9885ac857b292541d1b5648dd964623469057a1a73658b88dddc9c93d1d55192d3d95122a8d14a1ac21c6369cd9616bd)))))))
(br 72 (k 7 15 0x751fcc514b2914b0b253a72539d25285e4c42d173991e40a538922e85dfd232c232a8442d414151e3289ba045e95e56a3c5a99533432f29e8ea44a165398a2b4b52f49497ab0b15331b17a3a856b3c754c9124989962a2b07) (br 68 (k 7 15 0x29c86a0e2f5ab511944a4d5a2ab23e8aa4347d2b4dd52a046694a7103159656a7283a3c9ca0e730bba3a1650cbf8fc6ca1a37379a8a3a1691b2c85c6d07ac86694a5ab2c478e6ad16a5195b3915a5d97eb0c6e0a11f0711ec593950e8acb8e84997a5fc7c56c2daaa1) (br 64 (br 138 (k 0 0 0x0) (k 7 15 0x7908f43c7f4b8e2379063caf45eb542f5063b8e2b5374459ba5a94a3eab4ac97ac5082a3abb4cd0b29c9315aaeab25e8ad26b3ef232c6596e9caf44157649ab449b56a220acf42c92a26bb16aa724d3724a89926d59e8a52f449b54ea25c5b90b1d2658aa1)) (br 80 (br 106 (k 5 13 0x48c4b891ad49b28ccb334af2f4bf8f90b999fc93) (br 141 (k 6 10 0xbd28248e8eb7aec568c23a9359e935416f2b7b3c54d434de6a4dd4ba39794f6831f2ee3aa464b99f0b10b4c97ac5) (k 6 15 0x1592f2c68eb350ea28c75054c492d042f5752bd965696e9192359d5f4fd459c8ad2169792a0e13299b155142ec232cad2dd07b7a3c2f49948d8a49923859cc85898d1d3347cc542e86504c59ca4b37))) (k 7 11 0x26a6ad142d5646ea0ecd15a6e98a42d7a2b5ab5121e99b02434d5a8a5216acf2eca716a653748229487892998bb5aab4529046516add30d044a4d523d4a1e4fa1d59a14166987222f46aca46aa5341c09294346597ad5a89810c2a8b36c271))))))))
(br 148
(br 84
(k 7 14 0x2dcd52fc9716ea4a7a6ac3d2d44c614a0cf4ad918c1282474cb612c25312e89a623cab46087aa0cf4629829b8794d474314b9409633d1464a9164b9326aab49b5a89d48c458fa4392acf17c534810f51d9898a4756757d1328b17678388c2b14ba3c8e8fac112e11e69679766297aad5fc944c5573554d26e2b662acc95138785ecc43ea9b2524a89c6cc12b57e9685697f2545d335664715)
(br 92 (br 95 (k 5 10 0x23c9293f20b3747e867111fa1d7c92a0b3520a86c9c294b56aa367f13e0fa7322d3a3f962b7) (k 7 15 0x27b251164190e1e51e15c7f1e5464995f0f29c435824c6d65af0e3e9352dc7dae91f434a1cc6822dcad4e51b538c14c47a13b41182991f4a7239311f498a1b41236a761ca25055d1f456a9cb62629ba1b411f45bd7455d6ea29223f91e9ca3651a9cf3051278fa26988815854148c62b05319294b4c53f304a5a1ec542d278e89c912c542cad49e1ab5)) (br 76 (k 6 13 0x1592456a66b54cf2dd3918aa8a1612252ad64e29219114874de7618d5189b0426cad918ca8aa668c5a2a26acac61e17a8698ac144d5918a2d155452b56b2521b05) (br 72 (k 6 10 0x1130c15f92f310b72b50f998c2538d55a9272dc2d5335baa2b142c2c2b15a91634b15830d16aaea8305) (br 68 (k 5 9 0x2665a86aa6260ad56253c3498a1a85a1e2d2c146d7f1d10d254ad5aabb05) (br 88 (br 90 (k 7 14 0x6509f2ed065194e1ec351b47f28cc14d8d528cc10652e29a5e9e49d1c4972689b25cb32513d41a3a3c902539364bb1423a474d22cc956e1315bc74e247582952ea38959a6ac21a51d20497254a5608cf30672139aca628eade4a6255f5183fa6cbf20ca325dab0d) (k 7 15 0x4da7ac2c9492c5c2b4e25b8a54d8daa2849a833345c6d5a5823f88f5d8d53055ebf4b419569146799283cad325998831fc9d16e8f24ccf2bcde17e37c953d4de2f0f21a988fe8da8a0afa1665ab8f32317e3cd2d6928685abf410c1328c22c8f223c7b1bc3c218d65da17379286aa269dc3d2717a5dcdd2d37a5ca7)) (k 6 11 0x14a3c8bd2dcdf0f0c52553e5d95e11e695694abf0a5ab8a5879469715a47d4b11daba1e51d052a378a3aec1493ab28e90f47d379291d49cb715b0b4d59e3a84595a4ba045d13e4b9d58ab5)))))))
(br 96
(br 152
(br 130 (k 5 9 0x8f54d0d0bb47ec25ca6f171768a99f4110d67a6f4f19eb5) (k 7 15 0x9aa2f1f162ac88d9ab148db3cb0972a6d44534b991ccc6e97e879122a4a5a5b594e45aa26c22828f48ce621da51412d6d29cab38f11447d345a5baa0a06a647c632dc9996a1f8c68bb14bb5c94b59491cf6371d236505729b89ad06f2ae89128d0f8b92d43cb94dd3b9994192c542256554d3951d6212558de49194b494e69a1630f2d42d57e33c8c5d962dd8e8a3a7a8a976b726d692e6830d))
(br 164 (k 6 11 0x4ccaca765c9ab411532169ea2b1b2e4d5a0c9492a6f2d2762dd5f29eb6c2e8289c3492916518d55a90b29a9d97667cf46797653c9b85a7a6145485a4a9e92a6eac6831d) (br 168 (br 156 (k 5 7 0x26f2545c8b93245a8c82905bd9b447682a791d92933571418ea1b33) (k 6 15 0x815a5791cd5992a6a96a0b530b192a6aaca0b373543564a9924a4ed330d1768591d434996e942b9)) (br 172 (k 6 13 0xcf2c68307282a5a16a6d0d1312d8591d9e85dcf48db3c45dad4d49957e7abc9630ba0c9483a8643e4a89c5505) (br 176 (k 6 9 0x85c95790fa19f3d2c63a4762aa90fa48a0a9920a8ea2ab920a21a7118a93e3c8742e3a25aa0c7485c3515b69152165ac157339) (br 180 (k 6 14 0x44d1f0b99ed041aa9aaee7a99a3e498a0cf59e3548da1646cd59ed0562628eb2510b4753da0c345d99e86a7305) (k 7 15 0x10d4b5152172506124cbb19ab192a0a991ba9e8a343c5d963370b12eeae51c6cd59293d4963aa91375d56b4953e579154948fc150d49882a1b5728d335dae46ea46a0885a6651aec9333c2d61699ac4c517a48e3b3d9294128c412e51d9692d3545aa5b0b21699d045a97ea0c761a2172545ca308ba26a0cdd0d5f9bb338a89aa4689d5c8599e6d28c67ad60b39)))))))
(br 84 (k 7 14 0x17ebd3542e271285516e97ea082760f4191c743163b2d23e629452dca2a6e8d946679bb1f5889aac6a213758c8e6611f2541cb7274247394954623ebf2ee0e2d59629d6eb920e5bdbc2c5239e923b2c6e3b3117e6e91b2dd074945f9bab998c5499) (br 152 (br 80 (k 6 11 0xa29725dac454d62a08b95266aa6c7ccf0b99aa9b512473311217a8f536a61e493409614e907283252873920e5b89d65d857250d4d1175cc1ede2fc58cf6371d19705) (br 72 (k 5 9 0x811178da0eb1091a374d2b561505630d0b08e256c552744e8705) (k 7 14 0x54c9d273612ca9ec6c9ba8a23a79525398f99e58545a89452a71d4ee672511da4a6eb0ab29cc54a48d2b5aa6a389192479a693329eca2dd6da08a4add6d314695463a494b551ca74ec92d06b29cc3417a56963358f98a1baaacd517a8a6643c5398a52e86b52fc9da4a9ca36dd8e8a0a3a9aafcdd8a8b7315278688a87156d0c1d63e2b51f4f48353a2e45e72b71178ab2e0ab910f8ea1a1474332e0a89))) (br 130 (k 3 5 0x85a2b3744ca09bb0d) (br 134 (k 3 3 0x504a0b74bf) (k 7 15 0xb0d0441e829eafd2316a4f9468db751305087ad2ad2274bb42ccb3d2b6469b8d55a91d13a5dc8c5f27aa8c1d7e0c558942b0a6735544a8d64a8d051d17ebd6ec94a89aaacaa6a0a768588b1bb172d4a744e3b2d24aa0883a6f174cc5e9ab2522d7e5388b94eb12f5bb15)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, true), (104, false), (128, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, true), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3.main
