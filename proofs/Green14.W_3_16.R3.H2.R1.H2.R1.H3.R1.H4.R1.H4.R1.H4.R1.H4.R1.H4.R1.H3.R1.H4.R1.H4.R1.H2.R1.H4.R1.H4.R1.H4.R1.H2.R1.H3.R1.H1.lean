import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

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
    ClosedState 115 238 (0x80042000000000000000000000000000, 0x7ffb8808800000000000000000000000) := by
  exact (br 110
(br 128
(br 96
(br 153
(k 7 12 0x1bc3316d4b23e6725a9595f8fa2a89a365cd4b57d13ab9dc27e7615f13b995f5ce86a7a9695d1c07d1622c6e218b68794643d1544d2b47cce57cee1ec571d4bd2acbba34a89529f152b12868a91ac357cdc2c28f4accb91e9ba6c4d92b9a9dd5e2bc88a3d3b5589b2bd8717)
(br 139 (k 5 10 0x50e7e7f22c44d1e959374d8eeaf43d1b14ba188da6e8fb194589aac87a368f94343d5ec3) (br 97 (k 6 12 0x1134bd0b27c23e5e8fa6ea1a56af2aea316695a176311e3b9369585b4b92b57d2c4bd3789ac685a9695c3c4b8ef1b) (br 167 (k 5 10 0xa9c3c838763b9361dca6234fa4ca8c899078daac879169f) (br 174 (br 69 (k 4 6 0x579475726294a8b4b58d1b) (k 7 15 0x12d225495f5314d5590d2448f3110ea28ca41fc9157a965147f4b8772cc9b51a36992c61f67e8d8dc1f6aeb18889f54555e7ea5a36450af9f8e63fa36530afabac655d459fa9626636610fe4a6ae57a3e266366f)) (br 181 (br 62 (k 3 6 0x132af2a4ab28cb3) (k 6 15 0x10f28d1b16f52d5e9f84fc4e1e51a3683a644d8ee1fc7319c3f9dd32838a444d7350d5e4f946598dc89ac6a9a86599143baae9ba0e530a2a655e559666121e8da0e41d166f)) (k 4 10 0x14b43c9db12a3a6aa6a1b2d0fb2947d1b)))))))
(br 98
(br 131 (k 6 15 0x12d54cff791e5595a4a9d2c7358d570bd2c62a52e3e2f29988a8c4465a4562e8fb4c4b52b64565a0a2b1b28297a2a3a97b09) (br 136 (k 6 13 0x999864554e9109792a915190a59184266a31ecb2a120471302b6848cb51530247a27355073221a910918aa9a86aab951636da4915436b299099589862656669053a66a31c495589996053329) (k 7 12 0x4ad3f4cd0f26e29a56a792b4350947d15a19294251543ec222a8fd0eae4a50d43e9aa304b4be53e7650a644cac481a0823e62b0aaa96d957a132b4953414c69a1665e8855054e55a64b0932b102f0769e5754d514ca95aa6531b)))
(br 97
(br 86 (k 7 14 0x1291448926417a8b28cae22aa3d0d0f44cce1322ab4d0b26c51a3f352366e22d0f46c8d8ba3c23c67ab8a39b9bc34c733346988e859368da2ca3479dc4693a4984e63ed31c48d4489948abc42c8d26d462455ea7) (k 7 12 0xb67f27ca711a9a83716c6d388feaf25c589364e93ed32125453558d6f579434d50ba5a662cd2b87cbc50d4f47d1e958995d45ed854d538ee4d9152571f9ca8c4b93225d7a4e96617a7f16c6723d4e5191f2f4b328ca7a189729c6728e1628da71b112598af20440a9cb34e92210f44abca32cc1f491579365194ebd4c92a1c423cee9b92e25d4e9915e3ba6e43d2e53ca44ae7299a3687c5d622c59b11))
(br 102 (k 7 14 0x14647d3d5d11f414cd1708b4cc49c5da6389411853385ab45652f5051114288c2c7f58a9c51a0e28c49c14a1266309a55aa91a656aad510a1518e2244794a50a47853a449994ea18895ab30a744a5e5682891a34cacad888a334d621173494ead2c552af) (br 103 (br 87 (k 6 11 0x45d4129c36912538a0d144dd5c7f4cce452d0f5048b29d422b53247d2b1cd6344ca75897b1114e29d36a3) (k 7 15 0x9708326d3248a8c3fa1e488f61fc918391e2648f46d2e20e8b5044da6546b123646c9b8394658a94265464fd1b58a9c2d847d1e89a5653c6c899264d94e1fd47075eaa42a4914c91e51aac4b93246d0f8b94e1a69b10f8ba824ca5c8f29ca358ab451843922d31cc8dc3c43a8d323e91b8488da8d4eb3)) (br 94 (br 83 (k 6 10 0xa9102549fc2d8fe99a2c1f49b36af68d8fe97132509521bc8d26481284fa2347f43936a308d4c9622c546af) (br 87 (k 5 8 0x7f4cc8d2c454a6648932ad03ea3512488459328f58c44a1a6684cbca3) (k 7 15 0xce7f216222c55a83a6c23c674ad138da6e8888d9fe0e56aac2447d26eae26d2ba38994260e22c7d9ba8cb30ad41d36599561c4b124499519dc34ca329532458a32669e166990fe49a8d078489bb4c8f26e2e9710f4d88da7249a6509598ad5589315d4687))) (k 5 12 0x3ba364dc9b1dc754791b4b90e990ee439bc4e4eec3a8e27c8f1866f332228d952b09f509)))))))
(br 132
(br 131
(k 7 13 0x17328ca9294a747c204918a8a79e83fa8d278faf4d307f26c4467292b4d275e956cf152cd09d42a765094e8f97a29d152759a146378ef1f69ae42a47f49d9e4d892b3c872ad2726da65cad425f611c48fc94a88e2a09744f956692363a25697a4f415c5321423ba3ea32768f98c5349c73648928924ca4ea15c450936915e899146aba4a939a6ab11551adea5a4ea72f622c5)
(br 136
(br 152 (k 6 14 0x57b24ab2ccd333cc52d4bd11a4cccf47cd3488b25aa8c64845522b32758a5a9c427586679a65e96a79204679565a9a629cab6297aa1) (br 143 (k 6 11 0x34c8357c4a96a4092220c9d90248b4d5f3be1428cb56199e2bca12d57a62a241dca745e66b7a968d89d9dd1769dcc2d54e61933599335bd4b5794b2bd3351cac5a93e5988b52d6f53a2f4f) (br 161 (k 5 8 0x85a6c8195e57e66a718ac2992a795cb999d2723693a96b7892a9d179991794a172b) (k 7 15 0x4bd3325e8f27699942b324e2cb3f4bd3b2cb415b4a0c752562862a9c62c9d17998aad4589316524fd2f4ce172b2069fa9a9d973205579985aad33f5bd4b46ca8a170f4ce574f16653a9e3c91242c339464c912c518ac33365749))))
(br 141
(br 149 (k 6 13 0xcf314a4d845ace5250cda0a52991243fa1e3994c559746718671081b492229e6687a145d464d04575389759897418a0b14eea3) (br 143 (k 6 13 0x14f53d05651a48d0a14c54ebd029dcc9ccf54f53b2462b342a50b5ea4e29d292f58a5ab3c3b96a28d9e93b4ca3a4e18a54a869396c7f538a31fd0eb328e2264e1667f3b9414c54ec3) (k 7 13 0x24d2ed3aeeab94e3bcf4538a110248a9c53e067b6713db3ae22cd22a0d245388fb3cc42061699a52314611c4b31a685a4455d4759d0462a167710a45d1e83141858feb69412458aa79e86798a94a3d3311e8318aafa9e634f10250851d1eab30c338bea3a8c5a98655a5c559ac264a34b91eb30cd2654242b028197a9da9e7a22e4ba3c61a9c9e9ee6343)))
(br 146
(br 152 (k 5 10 0xa9274a1153291934d1528d0a9b8a9a948ce5c529cd92928722b4a1ebd) (br 80 (k 7 11 0x872d4ab2bcb3aca64810a92cd0a4788dc493b50d1fca9616c447e86faa6b246490220546565851f493b48a353e1e28ce233cf62acb92bd1f1d1665389710e9b1dd1e248a64f49b40c4f1dc5aa5c734e546bd) (br 64 (k 6 11 0x1565492e44854d3d7b1cd462e687c2d32bd33428c8b5c99a4eb0c389722f50347ea22148fd8b42b0b24b5) (k 7 15 0x64a531f53d2b29a3a8a9a174d5657a94a3a2f552475722149d64dcc2a56695c3c9491b5519a43d61648c9468b9326522e687ae4c98e8c92525848d4be9ac0ae2992f6abdf50f5e9842875112657a768fca44ee53614c8a9348cd2d447aa4851a63a468b92bc46ec5915859271))))
(br 81 (k 7 13 0x13159a928690d4c69f2f03386ebba3cb3aba8e3b95352caf2a33353820d5246d2d6b4ed339cc7c42ec6878a7a595e47d779ccac25299a628f4ac8347d773384e6631543460d055067a86c7457a7729266bd89128495e7cafa5a8f1f5388f11f312e71d08915d1f1f23a9b2ceae1038ecf5394ed292524994331216bba96a3cad2f43) (br 151 (br 66 (k 5 11 0xaba65732867ab35254f27b43296338e65788f19da71f21f2b) (br 61 (k 4 5 0x24f434c42e55e69c7d2b) (k 7 15 0x2f5710778fa5286a6287d3459a92a1a9e86d853925287861c0c730eeaf34e3e2bc57c3e5650e4e990ae3b9032bd4e939242b9032bd2b3b8a1abd4e9394ca1a62a781b886b7a96a71ccaf28ed38f90d9597427a8fa1a6229c66abc19a8f1155e4fb4e3e9599c47ae6a1a62a785719c778fa5671))) (k 5 7 0x4551753cc2a9e9e94d50a831f0c3416665aa8b2b)))))))
(br 136
(br 72
(br 143
(k 6 12 0xabb0ea5abc478d65986f57d4b0f2d31a7973b8cd4554b9b9414d5318b88d57cc54d54f330ee678ce2cd0e324c553c892d54f1b0af29d125547918797a4935505551e4aa8f231d25324aca741d9327)
(br 138
(k 7 15 0x1c4b3acca718a6755509d28cab398bb7918a3348238a7d32554b0aaa993c91229c62912539f46294e512e653ac25e98a6699d85a488b9dc62e1433b0a4ce5a8ba6c989948964cdc5cca49749f4d859dec9f328bd56ac233ca71e432964a49a4bd93e9914e8918a5e99f691515957b27d364c4ca44b266f431174bcfe398a7938cf2f51629c895754707)
(br 133
(k 7 12 0x13f55d4b0975994f27161504c98ecccab8794dae6b095956cb45196640d4f2f12f28e7e53cb530e1e30ca72d64e99cac2b65a9793395a374304dcdcb350e5a8e84dcde4e95c345cd61147431a73796a5e9589f34e4f0723a9792d4beaeb19a6458a79dc5765d874de6713)
(br 153 (k 6 13 0x32ebf8ce65d573ba2e4794f5b22e9396653d0c538aec3931abd3c3154329d51a58a7819171c48d29d9a314cf29e4f3730e8ba6e49d9e28cad53cac53d573b8aec38c550d354ee2e3366f13) (br 103 (br 168 (k 3 3 0x44c64cb499) (br 173 (k 4 7 0x12b2628ec9d5752c8ec3d03) (br 188 (k 4 5 0x29cb32629dc4c89cdc89a7707) (k 7 15 0x499472b27f1341c4c51d349593c869a485d4487d22ca764d944b59d47531348f22bb655051d649124ced49ba2683eac8998924ec9b2e8449e868da7649d3f43ca39591b4fe2644e6e83e5c89a0e1a47932489526cb8d056ac6ca22c99524d22d63b83)))) (br 86 (k 0 0 0x0) (br 60 (k 0 0 0x0) (k 7 15 0x2548912a5925b0d2cc8f0b5a88b1127a8ad4bd16ab33f917256839ff5630d1735844d952653cb516a8bd970630cb545c1665a93d46f225cc328c8727edec505951b40d0d5191ec9564a79649962a9c4c91e4d4d316a8bc9c45c8793d2c9bc0d0f62881b154f5b))))))))
(br 100
(br 135
(k 6 11 0x146298be618c33591f3717b4f2666187d1a4cd92a9eb317a609865191e59a9f3115e618d62c5672b)
(br 81
(br 152 (k 4 7 0xa730ccf0ce9b94f33287290a72cd363bc551f) (br 102 (k 5 11 0x81a66c4af6b6abe7f154589c499a2a4e9628d1668398261a3f0b) (k 7 15 0x33d0b21aaeca51546d1f061cde5a8390b4ce564ce3e26d2b0cdb44d853a669b14d054ae86419338fa0e4552b47c4dcceda26cc527296a836dde94123ec322f025533e22d25c48a7b98a74952e8d88fd35871d)))
(br 153 (k 7 15 0x4f1fcaf478f69787f2bd03ab86f2af2e772868f99d871363b99e3394323424a6d5e26e0737141579626798a6197a55c5ca1a568f87d50d67270fe2d8ba8d92f11a4d9ed5e2649d1e4ce458c32bd1ea7) (br 63 (br 149 (k 4 8 0x538aeb390e83cfc61c9d1b) (br 131 (k 2 2 0x49d3f) (br 143 (k 1 1 0x127) (br 134 (k 2 2 0x49d03) (br 152 (k 3 4 0xaf2368f1ecc1) (k 4 15 0x1052e3390e53ac6a9cfd174b50b22caf40d27)))))) (k 6 11 0x16124e771948941c47d5e2cd1f41cb647cb341c4a23cb347d071b8af24dec47d5e47c7122a8fa350b314da2355111681a370b3144a1c48d42cc51b88fa350b13ac52dda45889b5597a5992726d5f57)))))
(br 96
(br 133 (k 6 10 0x49d0726e2ce5635a0e89a5c598ae2389b28cce26cad4ba0e8f089478a318d7340c9344d3649c95c3d1b59a1c9baae439732b543435660b393a64874d93f49e0e89a3e9f) (br 98 (k 6 11 0x89a6687a6c93156870871de0ea3146124593facc40d1b558995988951a3c2d8873f96a51929599369715b113514a51f928371dd2714e66a09295a86b19a97205329f) (k 7 13 0x7719d8745c335329c8b25b4554751226c4a8b6599fc4dabc4d6ae1ac9f9ba2e8f99ac432a892ce6a1ccb28f66193e894d87719d8745c8725c95a1a893f8a1a56599fc8bb2eb39669b859d5d2e9b5884da663acdcb393ca459c56c9573598ad4c451a6cb3a182aca53921e2d94699a249aa4e599d66e1565b24aa383c54aba961dd3745e668d8af0ee8bccc43c6cfe15e3fd0cc32ce4f1f)))
(br 80
(br 98 (k 6 11 0x266a31ec24d241cc9b21eb25a45a8935920840cfe8d9464ba9c388c246ac59a990192676921eb22163a28c85185172aa244f8e24795669) (br 102 (k 6 10 0x46a147b28c47926519664fac426562a71464c966ab09743ca367a3e4cca318616ad23e3191e8986b47c554149795846ac6c22655aaf) (br 94 (k 5 9 0x39a2c970971ccf2a493354672a3112ad2f258a72711463c92d4d45a2c4a733eb2224fa99) (k 7 15 0x4cc8924d1f12725d665696247c2c4b9324792a2a9462f8225363f9ec711033592e9928d5e4994e558a30f64291243932af5689728c93c1c3cab4712656a2b47126434b7a266b253ca798a3b3913aac8fa8ea1566cf))))
(br 68
(br 88 (k 7 15 0xaf125436524367234d0b1fc9b016b210479b68b4af33526ab4a535526b512fac2ce4aad656d2a96f41c6b8e8972ac9b23cd2cf16a26c82b68b52aa3a34b14b6882b2ab2272551279c9075915a69948a723c248ba415b43f92e479a5328eb0c8796a2648f2b6b2b688f1c63abd) (k 6 11 0xdaad2d4c533c539465595a47d6a6299e410bd2098a67db41b55a47d595a95626d0b2ad9e629a40c6c35395611a34aad8a25c9393646abd7a7d))
(br 64
(k 7 13 0xc530c3d95a34cb530cc5b4a3a6909b17c551a43ad64acc559e5e99a47cbd619e413639b3cc32f4c5988a323cadac839964792a84b9165591ecf30cc53483fa3cad66ca41fc971b4a333d4e33d5a093859863fa8cad5e83345f26c7d4fb14cf5584a95a41d656a99)
(br 60
(k 7 12 0x61acca70e64d9863094ead2d48aa5230af45e9363d95a5a8d2cf23e2746133ca756b34479330ee7f5396623c9b25c4ba664ca8c28d368b29d9e5a89b41c4d946cf334ad132b36984bb3581065591a4338ee9ba4e4b94f2911e23d2e53c5d861a616d6447cc51d12c47954479cd7ab1)
(br 56
(br 76 (br 102 (k 4 7 0x1065199e47ac447abc4b986ad) (k 6 15 0xad2d44eb0c5a8b36190ec52f42c49f2bca32b5862c4ad2bd9e023c7ab10e6722d5e4610c57a062a32758a19ebd13ac50cdb45a87f27586629a421d665797a7d)) (k 7 15 0xcf22e1cb34bd2d4c3095b3cc39899a4f92425c9b23d9e5999a6198a690925a9a66284793d1f22aae924ada5e191a65924a8aaba2c98599989312ccc52f48272599d485ecc41cd2798835a6c9f2cc8f27a3e23f0e292622d0b5adb0e191364a9070212e47b3cb309e24b816f5392b5a9ab8a6c3314d329))
(br 52 (k 7 14 0x9d2ccb530d364198a4a9ec5d1368589d26c976792a6698a8f1a661ab40eed359a0e0da3295e4e92ac3589562bc9756859b7b356942cda7595a85992eb12acaf26687a164dab4858feb56788791e36ac41fd134acfa47abc99a16318da87ab59a10a6b0a43f46cb330c1d4d316cfeb12aa44d07d4882149868d8c3acad58a99) (br 76 (br 102 (k 7 15 0x49e6e239064b90321aa31713f9468dccc8192f6962a9c5193e0fe87974492744b9d461235061fc970fe6d5387f12e83a351eb109746d1aa093e29c93a368323d62ab26e89818e66ada971f44cee49c8d25656af08b1ce66b48630b30b36a1ead) (br 62 (k 6 11 0x1fca7a8c9762a9c1cca32569762acc25c8759b4c31566cf035a7d4112e51a358a67aacaf0a7b22a761851966c59789729c41f66a5a8e161ad1abd) (br 172 (k 7 11 0x3287a0c88f4e88d1055ac30eab522a359263faf44e9464b8ea5a96225cb50f63fb0c7326c87208618d68525c451640ac5032ac4822c419a08b12b4b51d616cf06993632ac42549b58c2cad6796a4bc8d5e8511948726d8a2d) (k 7 12 0x9b26e83a568f8dc5a97a6344c4ac752751b85ab64d62a8fda42b58630cb1628b0ad2b1678b15eca4275c12b5865a99f3904b9b465274878daad618b1544415e8aaa8c9d29ab0a2a96a6a14e59226651d6d2416287b1464795e4d8beb114954732bcad30b67820b14b12b4af18a58af48585b28c6d58b3c336d)))) (br 148 (k 5 10 0x3345916a6297a339d4190c53aa3cad1365a98a56a543d86a8f92a5689e29) (k 6 15 0x6297a579868d1869d13322d46479d4951566197a0921091626a7ea319e7b17a62a3cea5692a15acd2bc9b34cc34e87b2b4951cd244d9271fc650b26d274ad6696a6997a6188d19a9d2547339))))))))))))
(br 100
(br 130
(k 6 11 0x93d0d6144a2ac115293c6c29d0728c99508a7b0aa260ce42c250d0d468395f5ed43586374923a949431de2a87a3e0fe9cc558331)
(br 134
(br 131 (k 4 6 0x96aaea34e49cd2c3069327) (k 7 13 0x42c4c5414a58a8591550485a66a3d85590bab0a9a8fd2529a1a8c112b0a57432568aa3481a66959429b51a4f391294e4cd9992e4a61e16238d7c8d12999a074326294a82c52530b51a4f25062d84a118b419788a89b81d064a2169398b2f5352594941112a19ca6417539524954da4e4687f525278f82553693ac65212a468fe9b6a585286a4a5226dcc611ae2a47d1528693ca5124a616c1))
(br 138
(br 131 (k 5 10 0xfe50d6354eae47c851dd47415a427d915968359146a5a7e55e4f512aea5a364954739) (br 156 (k 5 8 0x1435b42c4c151881cc4fe9b07f4d9dc60ae2a89134da2446d6298aa33d) (br 141 (k 5 8 0x8f1f4a56744ca1a3e89dcc1ce8250d2798cf489) (k 7 15 0xacae3495044d8af47cca3bcc434972851419b9668f8a74dc4c4ba4f9944cd7a5790a02a4a9b2253da191f2cc33c9f9b86e8f906598c34bd0eaea31415257192a649ba628fa264a8821fcee11eb396692a26b1262b39fd365cc4c56d3fa6e862872944b040bb3d9d93d494cdb894344e521ecc14f6632f))))
(br 148 (k 6 12 0xaf47ca7a672f15151a4f390af5894349d1247e16c111342a5b1b0c240a82609134cd3945cee2d8cd0c260a8285a4854b1f1345d5f50d5e26260c748e9730b5ea761315390f1b2be3f25) (br 150 (k 7 14 0xa8ac2a6a9cc30a383a3660d04679628d9833116267a3f39042974bda89425888fc0ccdb88c1aca9a35ac293433f5a7d314850fa42e5485a7a2053d539625d5353fa094328d1b3066220f4733d3d20698c7e7325) (br 152 (k 5 11 0x11b11345d0f46d1f47c94d8a72548a5a829bd0c9fcbd398e9258d92546d2b87a8c2351d588eac1) (br 156 (k 6 11 0x137715855150458b42b8982b0a83456f49eaa2a0ae2cd22f591256c5916055120ea8d059e07ba195293a855120e20d054e20ecf45d631d) (k 7 13 0x11f29aa722cc319a9390b4cc30b16c2314a9514a1336e22e30b47d07476a211f81aba66952a3159ae95266a3d075891d2070b4cd1f60c9449e0e8d8a4a768fc6caf544aba929da3f2728ea8cfc30caf29cb18f93632a9957e1667c0e4b410c38da0e285a15a4b15c4b8d464a2af1b2ae51ad2a8c96833d))))))))
(br 148
(br 96
(br 130 (k 6 13 0x99abd3b86d0cabae69dc4d2b22686a1e9346c9aa4e7513389a864cd0f86a62939fc5995d4ccc3898b29868ea25419bc548da4f1f) (br 138 (k 7 14 0x10d0b349cfe24a1e998abacd4b43d3347899c96935b10b59d9c9990e21f5b46d3349d662cca3b3cc42ce1e9c8b38b6b3ab94b42d461dd254e4af99cdcc5ac29895a4cd0b25ca34d85751d27298b3a3cbe26cd625ca39b8974dd2759d0c15dab9fd2e287575bd5e5ad2f30c55cc5a3c961e55c774de6713) (br 134 (k 6 11 0x52caf0ae61d5b4acce1fc9b3157b3b8af9b9433162f3323e2665ad0c793487f26d324743c9c5633916a59965af89b588b1a88852d49712eb328d8b0f18a26f334da8659a3f27) (br 146 (br 143 (k 2 3 0x61c6caf) (k 7 15 0x11b3144e53363e26a18972b566958734d90b56d3f50c56acd2b21e218e69bc0a4c51d4f4ad378795750d1b45e7e9ca66850a950e3a3495150d3511c7113651aa5629793385af49fa562cd634ae1e99a364ad1b4ce174911261a5ea094311351144758e9418b899c4d1743d62af2373b)) (k 6 12 0x614a8a1761089615618598b3715142cc589d3c2f426d1344abe6f43524a59438da672b2f64dd4ba1aa222ea093c351a54962cc42a55e93a631f)))))
(br 88
(br 86
(k 5 10 0x1a6863ba733718687c4c699866787325ccd45493a491b9d828d2ed31c57a46e3f25)
(br 141 (k 6 13 0x71675131465ecad3914e3144997aa94788f389690cd62a16389537f6cd3f14e4bcc5462634955c53c7cf725089586865ce2715) (br 81 (k 6 9 0xabe7561097a1aae98a1f0d09d20e8715266959155e9265793f516768fc9450d338ea5634c9b86854cde2b39) (br 146 (br 61 (k 3 4 0x4cd4914e47abd1f) (br 56 (k 4 7 0x27e87e05954cc5793eb917a6299e9fa668f) (br 51 (k 5 9 0x4995f130fe4fa169b4ad3729c879435789743e7e4dca799a3d1f) (br 46 (k 5 10 0xabaa29fa1f810af4b8c254a73456544194ecd2e42f61e399162f4774b931334752e55e8f) (k 7 15 0x9b29cb347c6291763d0b4d9668fa6f575fc69a2a99a7f430b34b8ee9b94f2f17a3b9451ccc35789b0ef134dd0b8784995f5b9f8774dca799a3c3f85f2cd2e5794e2bc85c3c4550fadcfc9baae53ccd1e3f1664f95e538bd47c39986af479241555e399179f93745da653))))) (k 5 10 0x4ca669b94f2f4c54912713638ce5330d13924e9cc35454cd0c38a731d)))))
(br 76 (k 7 13 0x143545415248f91b237815446193f39454e225f6123f513093b27f8123699e8466dc48fd44614091b5444fc54bece683252169390f49d8662c34a090305010682408e28fb14af2b23eaccb50611168aac8d2bd92a0aa9) (br 68 (k 6 14 0x2f45284d9864fc94459868fa8d1b2b42f64a56a4e8de85910af2f64a86e057271054af47747d1e568b951a042064a071104eab92948151a0b51) (br 64 (k 6 9 0xa309b4790a1a55abd2ac4788f29c858db14b505ea773343e4a2acc329e364549322a45586a751843a4c61a9d5ab9) (k 7 13 0x274a52a5050b982d044795a414ad11d104fabd54cc446d7214a82ae525478a556984314494c2b94780c22f536a947c9662334b52f4b9569a442d2f46c4793641926a32b57a184a51f5665a869146bd6286289b5e9863d93f2523e33a8e3b90b3166e43a8c4993a459861dd460bd1f1b2b5727115a14633d5256af4a5414e2152a309b6299e829050a9929a51f5c8a95ea3c67ab66279))))))
(br 96
(br 156 (k 7 15 0x2275761c89d1d170c28396aa0893abec3a829bd1ca0de55b92aa24765a2faa8dc455a2f1d86ac4a08c2a24a5d3d078ea562c47f49e1b1f0ee3aa0e227854dd1f2cca8a6a7726e3b9676141cb64d91345d0720e89cfc8b28689a3eaf46cfe127412b2a0c94c35191347c56541b095b432b36d2c35f4d66715) (br 164 (k 6 13 0x1595c5352869aab3254b54d12562a3e8ac750d23e5899a93a069f9650928d26e8fa0e998a88facb159a82a51b1598841d312eb2a9ac565a24a8aa648d868b8c2c49d8b4747d152c63b41) (br 152 (br 98 (k 6 14 0x929a4290e4498ea836923a8ba4f59103104a147d2b8eaa440e3a47d032ea8247502b90791a4758e9632d03b96669ac8b156535475525cc54b49730d) (k 6 15 0x5719c7745c12a9b194935480e455204914daf4774b4b0a4eb25c8792e632ae4eb1507f82a5a8e8ad8ac7ca1a6aa0ab25451f234b35491f5444a966a98e8b326c2f5372cd36a98aa1ab1)) (br 130 (k 4 8 0x7f1caa2268af30c7c8fc5537) (k 7 15 0x23693c2c93a369da3e3491ac512740ccd4c97d23552acac43356219b2541c9f044328ee839648399b614c881c95274ceb24dc995cc548595958a2b35162b0907a188fa2aac88a4551f34eb48fe5454ab2b15364b2d04f9428fc1d2b548a6c2c8d946c5455724548ac5c87acc744cd4b4550324a8ba3f792078918b694c84595e931fcc514d99c75730d)))))
(br 152 (br 84 (k 6 15 0x33cbd22ab947c6c5e95626e2a45469a04a55ca8c5e902328ab97ab09368f2ccb5039a6cd238882c534d62454418d84d98ab13dc95050a75e93ead) (br 80 (k 5 10 0xb947c947123a87a366998a40d254e572a32b497c3505) (br 72 (k 5 8 0x22ab94ad054344fd0f8ea2b2f2b4588c52e62b1b) (k 7 15 0x2e50d1514d47112e9b13638af45eae4cf31563252925c9392e4718a91592c6c4557a475150f238af4ea8293a2754a136628795eae22bd9e55c7492c7d0f07326cf226e925c9254f67315143a48b25ca5e4ae730d58a8c24acf2e493936348e2bd30d622f4c34694a29e0aad12f47946568a32b6b21a6978ee8f2864d9a6a32b57281)))) (br 130 (k 2 3 0xa0ccd15) (br 134 (k 4 6 0x5651d49c58b0c58b4d15) (br 138 (k 5 10 0x5126559165474fe2a851af4b3275369a8839fda6b10a361af292d4483a3b41) (k 6 15 0x47c2f4af336bea185f68e8b9fda693ac441d53afd445a6e38914f41d712863e2a6a33522f591078faa3411515063e28541538a341d1b58c748ea3e5667b2d)))))))))))
(br 128
(br 80
(br 130
(br 93 (br 84 (k 5 9 0xad88a5689cdca0a27070de258aa5c8fa6795f1717aa7) (k 6 15 0x444c111e678af8b845ec6899667f17ccf83911167075392e2653944485304aa1667f2bc9729cc75f182b9a7247d1383a7b510ad4ad3d8ba8255e6735)) (br 96 (br 139 (k 6 14 0x732149728ab2a1a88ae2236b2aaa9a98d0c89a3e4353683d444c5455451e8988d83936a923e898af21c7f43d364b9275f15a3134d4683f8c2692357b35) (br 153 (br 155 (k 3 5 0x2a496a3e51d0d5f) (k 6 15 0x5cd2d0b326d1a22b366aaa64f91ba38cd5bf2e872963795ca59dca58af308de2bddc57a264e54b2a4af4d94757)) (k 6 15 0x46ca312b47c95c6d0f44ef25e4b93676247f2a33c83a8e9b8eea3148a32ac9f1b95350d132293f2bf1b298971fc732268fa368b30d3ca6ada272692da554692e5ea1a99))) (k 7 15 0x2a53929c8893f25e0e2355912198ab33927269518cf25d5a4caf42cd1356946af364539465992ed527c838cf1446d25d07519aa12f1b0fe87a3651ccd415995625654c44d5578971c4a2ab64cd173488940aa55acd146549369a8a343d1b5e9324c55b2cd072669f97aa5a6daab9)))
(br 135
(br 137 (k 4 7 0x4b5336b06fa69628d9ab4f0c146cee43a6f33) (br 89 (k 6 15 0x1fccf46c6a931506b65195b5065eb1a369da56999dc3265369e4a519255071688a36abafe46ece46c4fe4aa0d9d0995a1c0e246af7254cd9a548bdab6b1a5725c0cdc265095e92526d8297) (br 77 (k 5 11 0x2a49792af4b11464cb14b90c6ab94649b044b8975e8bd5495a5595e5886d25d8a679a711) (br 149 (k 5 9 0x1dd671cd370e63fa1c45c894251ea325c46d2ea98a64195651b3c5196267972af) (k 6 15 0x33c9f28c9713e55a0c4f92e419ac20d5a298ee44a7a24c8322c730a61d906a3266a5aac534da98912d325e9e4cd3714c83cb95334f164dd1725efe42d4b4dece4dd314cd1145d2f25eb68f)))))
(br 105
(br 146 (br 77 (k 6 10 0x20f1f4dd3f087a3921bf9464deaf3b28e9fa0e8bdac225094b9724292d9c95353272c984bc5e7f431479c95333) (br 131 (br 133 (k 4 7 0x4e5531aa42963474d447c7cc3a6b37) (k 6 15 0x14f28b474fd576ac8faae9fecda328e9fe4c5067ea39094e63f5b1aa4e6b78312e5591e25cd5addeca0a7e4fd1faddcc9f88f2ee376b58c4b90a5c9522c4cf66a7353)) (k 7 13 0x25c9f10e4f921515394ccef372669f888964854d66e426868f13133ceec383dd34894c4cfa38af33e6e50e2f1f0c625a55a1c28d9a2790a3992e77b983bdcc5e265090af1cd673ba6e4392f732e643b0e4b8afbb4485f1dc42a7c42a5d5a46d35173214267ab3))) (br 132 (k 5 9 0x107166a791e83c6d0b434589072657b1f04caf559296a9cd60f21) (br 139 (k 7 14 0x4e6871f0afbdcdd7326f6b09cd0e6eabd8c8fa633b16b9ba864e4878382f6729db3e3f4b1439a843cde22a0a72b1ad641e96355435ae629dcfc1ee0e56899ab9070999ccdd1fa5ae6b5a9a6a9134d537b1a77210f64d94626cfe2f8ee43ccc163395046acc60f1b) (br 153 (k 6 11 0x4d9fc9f15a51a862ce228db2e7761c9ca2686a160dc772bd0d8891196a433722690a5a2148f53e368723747) (k 7 14 0x1130bd2c4ad83a72519ab21107355398fa2225b075d539909398d85660e519aa9cc851116647a0f1bb59214451fca93b4dd134d51147f0e9914642889a16bd4795a2f4b944daa1079aae2a69ab211730b1731b47d3223ea1af5350975e972d53ed3c88a164ed3952c9ca86a9cb63e3543497243a645c9f63741)))))
(br 155
(br 153 (k 7 12 0x2c4c1214a91dc5497258a7cab29c4fc8947936598ee61d3f53a8c2a56662956478c12ccb13153e7314d9c94a235522350b2a59a6c8cd6a94b334a95cabc1ed6635848517afa345eaa4c508e5ec2d1e2ac574f9392954ebb) (br 159 (k 6 13 0x12e578cd2eea628e865ca732514b88cb42bca388cac83ad66a94e9ca4b2105f51ac619e53a8c5b17266abe87170a1b3caf1cc2c60ebb8b8a6a72bb5394d4e5a71cc5355e9f132f295ad6a7a830b) (k 7 14 0x4b5394843152e25ec6a8862a5e429c89727844ec68f27c8bc873e54d5b44c9ad8c4b6c75121739c3aec89ae627297d0c88aa5354b521b1abc96a4228759664a90cda9ab7212d2cccb53992854a7c59a26af3145161662a8ed644ca3a789cc953547d31a0d5c8598a33d4747cc52a490a2f355450b518a72434f5ad17b99514d6c629d6ba98cf92e57ae7175ae874b)))
(br 160 (br 106 (k 4 7 0x1e44c62e92a7e83a36b9) (br 102 (k 6 11 0x45c531f50995a3e8112e4acbbacd1f889a4aba3e4cd1ba198a85ac49c88f3491b4e52f4ae1254a348d95aa5) (k 7 12 0x8593634a8c28e369f94c51abc2b55e5188d54acc9ea6a8591a5791f55d1746c2171aaba8b07528859469ac1c85a5d5a41d1729c8399e8154aec47d172be54a171b5db648da0e56856b64bb4251a9a8d2176695245690745c9d34aa62226b455b4518e65da354d4344bab53225c8558b142644cb148390755d330b2a4694d49aa16b120e8d93ea55d907214a34d5b2b9))) (br 150 (br 146 (k 6 10 0x2f2691f4b9132c48992e57b711723c8b9515334d0cd17668d9aa9b48a92bcbb4cf92ccaf22ed993c93311) (br 153 (k 6 14 0xaf0bd978bd8da22a72965729a88e1cc3a96334c52f4ef570a993f1f53d2b42d13a694d5c6369a9878894e8714da7a568da1b47) (br 167 (k 7 14 0x27f1305be6abb29b3f89c1d1f19a5c8a914f395957a4c96217389084511d48129499a6c6d0d11619e7d236452ecab922a2984679768b176a754af2334c13c898b04a92acad2c4cd33cbb184a79c8551f5995153311) (k 7 13 0x10750d13157899358f90790a365b6221465daf442d535289f54d72a2d349cc46d6172af25c4d60ebbca89b2cc9f0bb26cfe37946678834fc1d4713e97c3a644c9622657a4e62213251a237313988cac366aa8f93995a93071633dc3888aec83a5cb1abc445764bc6c89a233fd892b4f4a4c1c5d95f6bd18a316c9722caf20e9ca22bbca82c48b248e24cc1c89ce44c9631b2724cc46f2a7)))) (k 5 10 0x499468f18ca920c2be2eb3d0c265463991627d770717645a9c9b)))))))
(br 83
(br 130
(br 141 (k 6 12 0xb330cbd1b2429161d5865999e22d7a17a892ad9a8d0ad2551a7119f619666799a2046a9027f5cd0c47c936195a5c90a6c8d9514afccca310646e2576678a34cd711fd7aa9) (br 93 (k 6 10 0x13511a51552ad2a29a92a4e95a23c8528cad4ad5266c442a66e2349f506762a535959512a55f27e97072669c889364994685e8fe89366a2d5) (k 7 15 0x1732bf434ac9d9bc9716f5c58719d7a559352a4ab5c896a434d23f154c58607a88ae255af4445219b91195b0d2e14656b0cd5146cf334b957d2c126264fe5795a2a49951a345195c96a2690d4d7a0e24c912bd2b5aa2bcbd35566242a31aaaf5c8ad2cca367cfc2e4a56196650d9a28d7a558c33355a1168d54c198bea8b0cb3336222f48b2b4af2cccd0fe4dae5ab33)))
(br 85
(k 6 12 0x141264449224c9625999e116b12ed9a8d1b25e9625997267cd46693a2e49941d761e4993647d4bb1496a3692a22838b94c9fc9b)
(br 150
(br 65
(k 6 10 0x33466a8c7f22c6c90e5290a66aec4d89b5e9625985eaa47907f5894a54a459a2f59e24b1b618c33357697)
(br 60
(k 5 14 0x4ca6a94b14ad2946194ab12cc4d4816294a56b648b052a35356c98a54aec59b3c1fd2e5db34b9)
(br 92 (k 0 0 0x0) (br 55 (k 6 11 0x1654c57a61a8c36a7e9999c669fc4e525679666199aaf0f659aec11a995e9625983aa7692cfca6a5e49aa6a1d2d8a365861463faa459144712459a364ad3357697) (br 50 (k 6 11 0x29ac331454a9abb3348399e988febd0d91fd315e922588308c54f11d0d6288d97c75495861463faa4712459a3657697) (br 45 (k 6 10 0x9cac44358a4e57a990bb6295e6197a5299ed91762f4cf3e8af2c52a61aa41dd46428a94a4d92b88dc4d4f4f448c1d1e97) (br 40 (k 6 14 0x5ea65692044cce45295e5e98667b642bc5d99e309744753d0d11ea8d2532b489918471204b194a72294af26252af4cf30db297) (br 35 (k 5 11 0x66abc7f152bb22c8d91b95a6e2f686b988f2169e3667a0e8935693697) (br 30 (k 5 9 0x2ecaf272409b254d2c28cbb2be9773152330b1b2a6b370af4c8c238902549b297) (k 7 15 0x22cbb2bc61883e1ca6314cd4a8a95268a97d2c1b2a32ee9657dcc61d76255459f93f33a6633d1657cdc16256ca4992a58a314ad295b2579662bd9e15e5298692cbc6cdc47f5e824d463faa471152916683f8e23d91e990c683946815da5c5e95e2bcce999163f8632f5762cccf2f45e99ed930c679b25e9874b2bc1c5b294aed2e33))))))))))
(k 7 12 0x1434bc9518a6a98666d14a8ce43c9b289a42a2a7285aec4e5455de1c26b4512315486c6af121a89154a5219a89b5cd8354ef645d5d435154bd29a1a174b1115258a599762d95e2d251925908f4275e8c533db33f))))
(br 92
(br 105
(br 87
(k 6 9 0x1154849ba3e15c875991ea31025e93222e812f499a6ab44851e256261ed154c63e0ea4c9b47b4d83ea649559b54565353488745d324e465555696aa824c4264ef374fc9b5889bd6c9eace1725)
(br 67
(k 6 12 0x2ca5ea4298a5a85899899418bc1ca0aa649a76968ea20e32a5a6915d0b5ec94416ce414998390720e9e89c6c1e48b215365d8955992220c8f26c5eacc7f24d46d5)
(br 59 (k 6 12 0xab13689c5442d6c559445f1568914731146899564dc1cb3132559122266228c898a898a0e8aa8c91264ab28875274992acda2449d504ab265660b66ca749122cf68f) (br 55 (k 6 10 0x47d3f44cb311e4d99c4c9625196650d134d95646d432968d89b33b0f1f44d0b47c1c4d9465597717) (br 51 (k 6 10 0x26c24d3226c83519574d23e89936abe3c83a272116c1e5120663ca26b6224a226e892f86aa6aa09333727b678a8c2ab49b4f66222d0949455d04993560e8f) (br 47 (k 5 8 0xa1c7d1b41c17a6cab2cc9f89e8791f1b892a6c4257a82a82a32ae0e8f) (br 43 (k 6 14 0x2cc4d97659b5441d3659a8c4fe865989b1123da2a27ab499e5e3e186ad898b344f0e2b4a3bbace2f4d52044e9d4b31ee6e575414246ac960e8f) (br 71 (br 131 (k 5 8 0x2048591692a12bd11f4e6ba54e9ea0c14d520a9687f275265e92299) (k 6 15 0x166bd364519671f2664b51f3f86e23ea1ab73e87a7e4fc969aa6cc3e6e35525d393f43cd523e96c9459a7f1bcb892cdd1347cb3c3887ab51bbb947b39372ceae47)) (k 6 13 0x9b24cab2cc2547d18d3258946299134849d4d88f8a6995d96655c1c53d368f85d9571b58e0e41e2717)))))))))
(br 130 (k 7 12 0x9faac83156af20e598b63790616d4d2cc9f55861accafaf9fca098628c5dc1c194bac13f93941cc12acd420c814794641c4555966618a320ca0aacb34390720e56c7c83a4c55b653e23d5ea922e354991bcab9986f20d161fc8f518c12247b2ccab578378ca55b04832f61e9b) (br 85 (k 6 13 0xa93643166ea3a2e46c8b2ee0e23a3c182a3479dc4d4d2a093e872bc51933459131dd5e630eea391b8390e1b28f2cd07a092927cb120f41b4883d06be2ceaa22e43cad132ce1e7f15e9b) (k 7 14 0xc526c619664ecd94f95e29276c79b257d044bd259b95e1bd0f2d11e9b85e90725305362a4371fd666195e3d26e4d9665791c9a94b8591b264c1629444798657a26959665b14657936650949a4a56099a304a32b48f619b242daa79))))
(br 98
(br 105
(br 131 (br 88 (k 5 6 0x4b4cd2124ca5c1e4994b9dc4d89b14c9951956cf) (k 6 15 0x242732149125d6653d464849719c7f5d9454849125d5a445569913279099559761e49956a049691145c9956976d912d5e92d9aa220e699174c88ba8124a9ad3e82a9)) (br 146 (k 6 15 0x4a509087599155347b33c4bacda93b828ceeb3b0859a6e732ec97568a31cd36a7a64948ad53d294ca12711268f897215627906f19c9f21d1725d3612e992f55a25e9ea9) (br 136 (k 6 10 0x2872d4a51b2868da3e9bd058726e4b5134551b4cdac8a92ec30b33bb0e09956a3c9b11e671de6e1333744d8743ccc4d93389a3f17) (br 141 (k 5 10 0x12ea394725e9ebface8f0ee4b87725ee6426ceb307533447ab8cec3ace2ce8f1f15ab9a9f13) (k 7 15 0x11f4fc2e93f1543467c5c2651e298993d9464cd292670d28f1f45e862867725d17c99472867745c97c4889a428b92f4dbf86ca6498af494a669fd0eea1dccf2274345ed613e8b92e994a4812f4a392e94a1a8bd0ec225c5530ccd22f43abab487)))))
(br 135
(br 137 (k 3 6 0x132949631b3052f) (br 89 (k 6 10 0x999bc4dc24c314620d0e3c91e4e8ad46d2b4ba6410a56a34833b9091e50e574c34252e91087959362648325d5aa912e4d5114b52b929474de66c1) (k 7 13 0x28d254bc5199e772161d8d64193125c51b069e14d334df2e15661d3f1628cab25efe1834fb384390699a6eab25eb68f13f4c51525ccf8889345d33609339289955d2512ec1ada6c3c9b221e629f88f28cab1dc6b26d2e23c8726c970ee2990d47a8d8254c832ca41a1a29a8d9f2b)))
(br 85 (br 155 (k 5 7 0x4333ca304cd1d474b1463190689aec4fafe1f91ea194733) (br 165 (k 6 12 0x13311e99946978a72b1674792f430874b897398cf0ee4391e29a4e36c18a92c5460b6a693a47a5e870720c9b) (br 170 (k 4 11 0x3d63cd94cc215336e53240b1eb2a92889b341) (k 7 15 0x8d9764ba65254cc23d2b2cd078d9639f9075d8b321d2b99d04999b216683c6d3f2ed134ce5b911474ca4a998a358cb34ce838706cd063644d761dc8745e677d29e12f3f46cbb4ca4a9992b132b327ea1899204b18dc1c9ba0dcc08725e229497aa91e4c13e8a624289cfcbb3794799a13690a7d06362831b39af6b797745ec62366cd052e21d1799965505775f)))) (br 150 (br 65 (k 4 7 0x4ca8c7f2eca09622b52b1dd3261a4a97) (k 7 15 0x14622a42a7c47acd7656a6407b354cb04b1204244c32f4d36907f4ac8f51936d91413e96d13e86de43ae8c89a57871474f257414c92b44ca92cc9b618b129a5e90a58a64595a64a970d927c8f518fe5d90d13683a2686d3c8aa9e89a1a94d748aa1a94d04c3133254b9bc535323a9022b4c12ec12e99a0acca6df565186599773519e4cac51a79)) (k 5 10 0x14733ca2aec2a499524d98aa53572628aa5694d2c61a2e92c8488a0ea18a9506a23a99a2f64b3f)))))
(br 77
(br 89 (k 7 15 0x244ee13a0e991074395e4baa44cac415c8725c8512e82c1d1248a1211aaf41c871bd32bd2940f248a64a0aa44c922bd0774cac50969888a1c7787a0a0eed343d56cf03faf4950de2993eb1265a682b545790e518bd8863fa66471be1e2bd0f829561f46f1850f4152ec10ada17374ba1ec3) (k 7 15 0x414970af33d1a41845b652e23e1e55af44b92514c9967ac41be822062e4ca4a22e4ca4acf125678daaf25d7a02f1c521378a692932cf27d62d312e82b546790e0e6519f48b4951752d2e4cc9728c46a4d13878578e651ccc43d13679271713e8b8284bc3d56c12748288f45da65184797b3744d2b45e1ec3))
(br 74
(br 89 (k 7 14 0x16325355412ecc3099911294fa61aa4b115e518b66198258a651b2d1322989925d826199f0520a42c6094a6a99f519b92e20c97354c15450f0f08f2be6e28c829323a93a6a99a48a3c7f8392e2a48926444b550ed30876999eab) (k 7 14 0x6794a5790ebb2c45894ac130c1848ba192522e163355297186549aa6785790e31a6636d7d7b25d77050771828f85c3c2ed1a4faac3ba2644c4dd3299899929168f17caf25d7612ecf24c9f5884795f371155791e7745d8625244a0e813559ad3))
(br 71
(br 86
(br 105 (br 131 (k 6 11 0x28cab24c505052acfa4588f9248b4c88dc7d352164abb1322648dc9576cf1120c6491b4734853248acc929aacd) (br 75 (k 3 7 0x4c8f254c945f22ccd) (br 51 (k 6 13 0x298d68924c4dd13448be36840cde2ac311f48696b5a160ee668d92123f33ada2626e89abaeccd099216a1c963e8da26cf) (br 59 (k 6 11 0xaf28c93046a24812455e2253924c61ab89ec310544b343c8da57861398fa494614cc6f2651248accabb3ecf) (br 155 (k 7 12 0x2f49f19e5e95e99132791565ea44548d64699e81364308fa929160f2892058657266a78fa22586224c39285d9ec6b33d325585c2f5326c8c32b89c5d8c26796944899214f22ac9f33db219e992f49f5490247) (k 6 15 0x896199a67c7d432cc4fe8687842d5d0f4fe260916199e669675724aaf2964f8f8a9a671f2ccabd0f6e4cd432cd5bcb899c7d13c3943504c3bb94122c43d12c3496ce57)))))) (k 7 15 0x2ccaf264c3146cf18630d4d33c662664abb1163191a33d528588b33525968bbaf88d2a6d217c8b2eccda5a82970895e88e319b26a851a358630ebe2f4d935459b0e162cc99548af66c3c56539348af2ec9728d123c9024c89712eb3a368630cc133c43d124ca366a09212a6651aec9f2bc972cc99a2e45b0451926bd29e4bb3d53050d29796667a82668a325ccf04f2048925cd243aed1aab))
(br 105 (k 6 13 0x84885c955e5592238af41a4739299a378c2488faa0a745d92e488691cc914e99e991410fa88a6b25424994160e9e88d42512a90975e83babc44af54920f1f4c8f2d5) (br 85 (k 3 4 0x1fc9716248af4cf) (k 7 15 0x57d1a58a6aa1a1654c945da6446a1639b0ca4a722c9522c4a94c899132c34b8bb25cde2649130ccf334a93ccb430d2e83152619324bd043e8bb4c98621ca1cdc6f99c1442492a12971bd1223495abc44962974c922234b1244a966899335aa1123ba57250df3360889afe95a5d870f))))
(br 68
(br 89 (k 7 15 0x2729fa8a909472517a99242c30ad334bd12eb128c51aa64a2224395e5ec96d624abd09236ab4b1575322bc7f15c4761d4713f3721e66244cd122bd2a612d309741c568fa9921da6ab19e17b251bc60a6509146a3ccd0e15f254ccc39b89ba8eb18a395a372508567982992b695c249bcccee10a609ab25334c313251c252f0f15e35499ae82395e9aa3e870fb4728654cde6615f3725d8705) (k 7 14 0x1314354328c19e6f389064b889abc9728d1a0de6b41c471e49720d530502faeccd499461223eaf43ea1abb3352e618bb414b589a6799a77067334a63d9761f4e64b89925cd71357882b0c99226af2c53ed30a346a8641c6f1dc9f69aac1ae564196718731436270f))
(br 65
(br 86 (br 79 (k 4 8 0xd2991f40f2b1698aa54b343bb0cd9) (br 97 (k 0 0 0x0) (k 7 15 0xd92c4b306769a64a54149124d0f2ac3ea8c22d620faa1af42533d452450f4c822d7a498f6d328ccf43db2146bd1eccd54a5c82881244d951966499566f0bd17ab33352e55916519dc25c46c15766695687))) (k 6 12 0x484a343c7d4b99ebd29433cde12e6793d4f91ad32ae124c986b11095e93a5299a61a445d9a66192ea9))
(br 89 (br 105 (k 7 13 0x4a47d15b332f50920e21c9785aa6468471bc4846b1855e7727a389763ea1c8da5c39a3f076a8af41c3c8c24893a771bc23677154791f64a9da5c184ee2392e9f56a6427d07428348827f4e925469070df254b9221fc6f9989733c8d2ac4ba7c918489f1bc23485399dc3b90a39a5c914cac42be7a2649120a88a1c978389928c6f25d5aa9) (br 85 (k 5 8 0x43d2ec11828710f4cd82a91827f12256962bd0778da1ecf) (br 130 (k 5 10 0x1371826f17a21d0725d332ed526a9f415a8d07928d0ea95d9352a475165829912ec3) (k 7 14 0x42d7a5da649aa8685953250ee9ea56c316254a4a9c8cf27c772c49caf43e95e3bb05322bd1b1fd8617a5da6454c9495b0d2e23539165292666192530d2ea91625e982838ee2f52e99378871dc7f14d92a5c4bb34c333cf32d083aa4a52c49733428d5248932cf30e5b4115a26491304ee544cf2a66e132ad294d53344cb046691a60aa50e146871fc8da22cf30cf213abd3544c9aac31aa61b052f0f)))) (br 143 (k 6 11 0x13513e4386f3588ea910e518ee619135793e8d13e679e4152cd264bb4985f5184c99a5193a7711c1cd32489ad5e45899334b11ed3ed3) (br 131 (k 5 10 0x91335a69707d3352ea306c982899467d1ad2ebb1563d8932ad764387d51b3c495826c9aa9f) (br 137 (k 6 15 0x51c9329e4ca2e9721ccf12e25d439b935879568584cabc8b29e97699ac5751753c87679265589722c93589aa4f87142d9a45d82619dc264d93055e558ab2bc936790e53) (k 6 9 0xd342c4b9465590ebd286afb0469863a18a63990e55b3cc31052355e286cf28c5f2ed2e57d4321d572b))))))))))))))
(br 131
(br 92
(br 105
(br 67
(k 7 15 0x28c3f8b6428a349892cc57a96c540bb1d1ee4222b4b44e62495275053184b143f8695ad6352e5a0be2320d7358c9fa4f5b498b61b45b42aec508e23390a4852d4dd2724f5b44d360fa84a4d13478a59271d114691ed410b8c74451a527731fc418d3630ff535181f8f6418ce42a94a923d76d922a8696b53c96c6c5aad6815ce420ba5290321a09412ec4596b394dd274b515435b30b)
(br 59
(k 7 14 0xf69315b6293a6ca1649d5c49e7c51936144991847b275261eab62993c6c9124999c9aa3a828d920b7b67d6f8a84ca3d81968218a29323cb32ae362128bd0ed642517b1921454ab50eb64743099b214b51b4561642cd9899fd27)
(br 55
(k 6 13 0x9fb0231a0c2f16a3b085cfd06431ec4fd06a312a4493ab304d1e53fa1ad6366269b2ac24292cfc6ca2b1b50d262975750d1b13250d366729ea5e1e3e4fe168f)
(br 51
(k 7 12 0x294992c42f17c528f2b594da1a2e89a6c92a6a97a8e55d478d89989aec244be4daac8aa72127155368666a8c22a669fd462144d55855c54c228d12146b4a4309494994990950499628ab24cad2a57626cbb24db28f)
(br 47
(k 7 14 0x8faef4b50d37037499771b58c1574b5d8a32a48518527b71835ed738fa6eb1aa62ee37872824c51b4b505a7a4b3f12a858429427d10a5898430ad526488a3418a345845a8d1e2e6a08c6a6cbd0b115486b71f0b52c69e9fc6d7650d5b4d9567f)
(br 43 (k 6 10 0x27491109a1aa689a6c8b08b42686b1a16a328641a16ad8764da4c4291649aec22eba4154da09214e5314b54192897d2cb4d0c31d06128f) (br 39 (k 7 13 0x425310b35d83d94a931f53a45c845d96c2857698a124d9b44db6406db26293a142750385ec19258590b3187d4252613a8c05390a7284a64835084ca851e2645d2147b07b4c9424ea3d2642c8314d462244254a8f2849d5996f67d871333f5ad2d22a84b3e9fd0d171b2d5c4d367f) (br 35 (br 63 (br 85 (k 4 7 0x3493315132bb174b11925896685) (br 89 (k 2 3 0x1092d505) (k 6 15 0x3490a9ca12990993690d2ca8414a3b16481388ba42532288863d90a9313256d4349a2c47d322649d2125ea947b49a3c1a4938a8993090a9b))) (k 6 14 0x364932ccab08fc950d416724e46da5a362ec9b24cab909b284d5c47e72989b2a5a362ecab90a120717646d2646c9b8fe1c41682ae8bb9289d1b5333f)) (br 63 (k 7 12 0x992845b22a3090a9322c21496a3052a4c13aac7e2ad0b07e9331885a86932ec8b2d8308935d9563f28c6e8f04aa94692c4aba08ab1d4fa4bd6323eb4d0d7d506125aacc8aa161b915a1842a8489265760dd0606ea12cd1e56d164548d8c77319a8ac2d465308b8f845c551747c4589e86b5885456261ec331b25309eb69b) (k 6 12 0x16c530c2849321f91661c8b3d95b42d092983f0cc929328494c8318c4f5767ca7a4a4c84f3f0994257659851952932ccab13289a12bb2d9161765b4186cd1c5091b969b2bb42ca637))))))))))
(br 130
(k 7 12 0x22a6ca5a8fd0d3b11554d8c539564f853a8d3622ad954a6b4b15d5062a4eab69e91d4ad1345d216ccfc12d2b63f416087f0fea71c42854ea91529f6c99290c6c8fa62454a7276829ea7250417cce3fa9ca088653a6db32712b4fd398d91f9dab68994113ea122a52d3b2ce3f313055215f418b6559fca7319494f5314866a2424fd8c90ace4ebb)
(br 100
(br 93 (k 7 13 0x16651a3c5f19c8727c2ae569d858a0ebe2996346d467f05328d09434fe4f9540d23dd7cfe6303490a50d2d634ad3b5196689b144c94658ca33f8ae28cbe485415251f5393f0b0fec190e4f88727d6727) (br 147 (k 5 13 0x10e53d059b2838726c9f2ac1fd664d9575f0b33f93e4f52d3709bd0d4ea990e5588fd0d3e67) (br 141 (k 6 9 0x4549d29cab2c54711523d465994b2ad4e2853ec5256aca72a4a62969478ed0c22aa323cfe2d9874fc7f5393f0b) (k 7 15 0x85acd532168318c92a8e9f88ea2e8fd5e864fd3b47ee651d3727aa3cfd93a98a795850503374fe164aca73150b47f0e26d1f3154327f0bbda8ca1a168b8a32ac67142a79fdbc274c516b0b5187f14684b14b159842d3d51e72b7aba8aa8c9f96d4f630892c41eb0e29a9d3647c97ae2a727e861a48f25e1ea2aa711e9fa7d8a2428aa3aa727e174b))))
(br 90 (br 63 (br 175 (k 4 9 0x26abb2dec9a7e616065b214250d) (br 180 (k 4 6 0x4c51b23b390ab5da732143509) (k 6 15 0x4755d1b29ea6c1ac659a278728c2cd43a0ac6ab91636636518a344cb3c38d9be9bc529aa348de4f8ea4ca0c5d9326094eab2366ca1a0a659a26bb28d1b90a1373))) (k 7 13 0xab20c3154747d0b216434f9671b02a696d92753e3b9568b1122a5b24749962a8c12675264f64590b2a47124cc190c38a8d132be9bacd0e0e2870f65190e9314c832f829a4d1312689a1ccebb0c53652d49a86418a942cc58d88649d161b250a0d135d87520546a7)) (br 150 (br 85 (k 5 8 0x3144349f2ee825058ac12825894e44d773912b2cd136293721) (k 6 15 0x1492973117953a2f3929a8bd0453a96458a745d4126b4f518959fc635ed0b4d4c515ca097c4ca9c9f5dc842c576334bd2a3419c98298c94a5895a76bd9fc8f27cc55da4f0d)) (k 7 14 0x16c8b5cc4c52f1a4b127c99628c654a8c518b6a6d0c548c5608a305f4ed1b20cfe2a51e935d9271766a98b214d4c123b394c45948f4e49f5d98b0924260a73252969c8a6c2cc55dc3543411760a390d2d3f49c868c590a4e4faed4337))))))
(br 98
(br 132
(br 105 (k 6 13 0x1530d9226c242847d0e224cdb4908549429713254a3e5e8fa4e439274bc9b5b15b9ea86938b1446622665e7109797887938b198a5458d5fa38a2d4d2f4f4778fa4e4f63725) (br 100 (br 89 (k 4 5 0x1214f4558a79dd052515992ada2454f69) (k 7 15 0xbb33c1fc8e2f8ce4f82daecb14792e5599e4d9cc5308fa2e90cf5314fc88a2f3b2caa8cbe96b189529cbb4953f9584bdfc954944ba9e36a319e2969f85e48e2c9fdcc3b4ac17d2e54a2a43a9ca5a6d575191b11e53d2d6f14f2729d4c52cb1a9d464fd6f4744ed2d574b8a592e558faa78d94b5064f43)) (k 7 13 0x26451ac48eaeca904cd2d1b56d7f2f8992c52a53a4aab0ea1c5629a89ed05354ca2254c49e0c53d8c2994e4da8cb3c3829966715b449966a72c6a9d6efa5b51d434519765399f4bb996d1775b29ed226535446be9283892ab6a4a2e93a995c41c4a39eadab10a71f71a1672747d2b4947dbec46aab5)))
(br 136
(br 105
(k 7 15 0x969c45465ea6ab6aba6e90c4c9ba869a94396a27790d92672232559366ca86d049fa8a93a5e5051d0a95d889cdac73f54c32642368ff2f1923b99f27ad95349e3e5ed575141b52e67c9d1f2832f8593f89c94519261673717c7124e98c9513438ee1cd6f2ecfeb50d99fa6e4de968fa8717)
(br 147
(k 6 11 0x52d0b56ca5e0c4f92e678a119e3b94eb549d8c2d864a82a5a7c7f21ce649d4c649563f8aba09261fca7430bca16992a4894b9655596a091388ba42a5d92b3)
(br 93 (br 100 (k 5 10 0x238be3393e2151e7314c4b90e8b91e42d2b53a8c85acca6a629d8859fa4313) (k 7 15 0x226992048914689b6425d512a3596358312f795bca5c553223cad1269f29db32d2a49ba9623c6328e828b8fe4b94ea122649932248d91fc813491229d4252d2d1fcb329d52b510e1f453224a92d4994984cd2d3b5196556e26ab)) (br 63 (k 6 10 0x113143649532ce824565b3f14396dec29e7f6f15b9fd8c9da86508a71bd2164492cfd92494a75a93bab956a3) (br 57 (k 5 8 0x12b136255371f49926eb551d2c2827d19254ad4ada26992b68ac952f3f) (br 51 (k 6 9 0x2af4324d13097a595266a2a23f17494b5bd8c92d4abb7a8c16aa727cab898c64993716aa7495473f) (br 159 (k 7 12 0x324498c659d8c31ded4b117c888ab24b5538a2a9c95c2e6e92a8c29d256494255925152a74b8acb1943a5af658d6629c4554e85cdd25518dc29d6a5584d966668d45186c5e66eaf992a0a975319a9d4b90c4956623c23e1737495464f14e9ba4a2ac5388685a8cb88da7d1549121d2e5b) (br 165 (k 6 10 0xcd10b96a2a2793b4305f2454f731564f8fa43a4d5326a33e6e2544cdb485cdc2a4d9c38362a6daa79690b5951fa2a2aa3) (k 7 15 0x1450ae49aca8596c4ed668ba27ab183595676319a14eac932972a4cd6065a58ccd909414b4ab8aa8c53c6913e5a2172dab957a2a2b9319a42d5751547872be50d0b9694f2a697a16a8a3f2545cb551dec95aaf6f)))))))))
(br 108 (br 134 (k 4 6 0xb54b4286b299296939766996ac9) (k 7 15 0xc1127a5d4459e9a4298341053a2ea318c7344d922b4b54bd27698d344d271d4a15466e1469b9926997d5129a8ea7aa1a0c845e94d3063b3114e2c3594c8a744c9964a9aa08b6af2b8aa2b4a62716754d2828bb063b2d4ecaca42a094148531649a715)) (br 144 (br 100 (k 6 11 0x8ba823bd5c4dec2a6885a34b192932494ee1656142cb48b95628c7f25d1349d4e24a5f27576a1067538fa4c89e9f53192a2ebd04554eb6a62a3a58a35da4ead95b2eda71f) (br 96 (k 5 11 0x14159492cd475475892843ea4a4b51d2368250d6450924297594d54196a3e991555aa6e89) (k 7 14 0x2f47509b1463712ef28e8ad215252a8b539ac47d25a49925534852b5422f4698d31b941258aa428e6b13cd64284f2911623c922490a169a6e308fa162d3928b15aa24499611c49396a3e4297a62446d05355e4c0ae25e9819aaf24129a8697a5521b9513729e5aa68bb29e1a5697b5914e899a6559599bb354299))) (k 7 12 0x112ac953251130d24b1d32aacadaa8a7e1dd1f8e9251518f97b279894d0e25b537b0a9b312b298aa289c965a5d4a8ab2b8c9517097a19464b4e62b71fc8d062a1773b47c95a96264a7496832d49e1ac905a51b2d2ac49d1aa12d6824dc2ad17ac8a154d063a146a5977414752786892957414de2ac1)))))
(br 86
(br 108 (br 138 (k 5 7 0x972c54133c9f2baa0a2ec11622648b5d917504992c52ed3) (k 7 15 0xbb176a69aa679832d17a67a6c4d99f412830b49c609aaa1097a7ad68b89911f6b0bf4f45d762651767b4c6a8d24cad421c8f5d89b27c85a4ebb354bca62bd4b8459328baf42f85f67aeda625c7322ca32ec93b3cd35ac442848bb4d762ecd534d6a45cb5285830d)) (br 136 (br 103 (k 6 12 0x24aa10a950aec5d952b52ac5599c731052ad7627a8650cab33c9ca1a2e2c6ca8a85ace5414c5435cd258f9394dc5ac8525ad94b4dd2785a26d3) (k 7 15 0x1450996996b9391a47c8450a1a9391e6d2d48729c25a992a576599aa6698229ebb508a1306825a8992a4912c4a33340e7251f4914c91e2bacc6f166772d5a70b0896096228d666a9054b525669211b4a31168f29d760cd90a6481224a32a5a7150bb828bb5a941495a71f)) (br 144 (br 96 (k 4 7 0x692248acd4679269b49c96c2cb5) (br 80 (k 6 15 0x990afa5d629389985b344b892a5c9b28e16bd47cb50a5a2659d1d654f5a62949938a4e264bd29616102d32351ebb21c264b56983c96ad327a4e11e49b4c4f8d844c95172d546cf19a9f) (k 5 8 0x1649922cbb17a66a5c93936ab0ee9692622c48a657a495171329697abb2ac8ba8d9ed3))) (k 6 14 0xc12635922412e86b04d52ee8269d2467a3e5653512eb4d04a0d25825ac945d912b4ab30521a494b54151560ce4495825aa0aa112d4697a4b88acc53982aa499))))
(br 80
(br 83 (br 93 (k 7 13 0x1054348589649c6f2124a86c45091373d9661b23f9c435418d98989220d134c8994285b20c971fd467d1325453542ee62672613242c851d3645ac26c648509598d989a944c8829ec632f485a6546299562171136485c86265f) (k 7 14 0x13790af5312a541424ab1319692122d274c66e52a82b1354d915642ca946d2e25c9993893a0c3312e938f6b314cfe25c4baf49eaa285b341fc7b2f8822aaa420d529121d46c9222848d92a5aab509aa171bc391b1b91bb78445095e96a2350b58a8e96152b52ad1b45a4ecf)) (br 132 (k 5 10 0x15126d43aab24ab1766457f5259f4112567a8e93a5e5d85e9fc571de3eb1a86d3) (br 96 (k 5 9 0x4d64a82c6d272221cca0c6ca3928a386c2c2f64a8292e4988d24e824c8733353ebb) (br 136 (k 6 10 0x14669b3c256899fea24b93ebb3269f93f49ef639889a5f25264b5699732149927c975d869a5d470b09f4ec4f4accf5d9a71f) (k 7 15 0x4f99f2505ac2d1f5e89ca4e3bc2d1f2c4976993e1847d66925504b52649f5d8a32367f0a2aca5a66b4d270ae2599abb67c84a925a33d1f378cf3e86f4e52786a0a4f451b3c518ae4b93ebb0cd8da771f13955d1b107273f9463787f49cee214a32f52e4fc2e4a4f43ec950d41532c9)))))
(br 77
(br 89 (k 7 13 0x2be55e4c15a5c2f430a12b1275154b90c324c12f52f6f1472d52f7b21615858b248727c86bdcfc2acfe4799e3052e73087649091f52e8296ab797a24a4ca12c967a8c4257a28e7f23e3e42a2222ac9444b4c268644543b58c9485112d626d3) (k 6 14 0x98a124c93722c7f44a4abd093a4ab525c458fe895eac4ab091a1a264190d25531554794fc8b9129fac488a4aa92f54650ca33f821956831067f0cc52c43a994c6393b2493956cf))
(br 74
(br 89 (k 7 15 0x11f24ca708f69939123494ec9a2ec891a68dc7c4cc54b60da2d9bc369f444ad4d22c5412442da8248a0a7d2650ac907d26592238ae11f649fc5b28cde4f90e9b86f1f45b4ba0a5ab044bd1316b2b5d8a367892a9298ced438a8a0a5c938999fb24b5858a34163f11055951c3ced574445dc7d736496a1413fc7da709) (k 6 13 0x1430cd5323e889b2488aaa344c4b85b365116486492e63b18d925c7d51aec0bb424b671444911dd92cd14693b3c5daac14ca344d92364a35dad4b1))
(br 71
(k 7 15 0x52d1b35541414ab33c2252e3f86690f25225462ac7f86b249299a8694621b2db18a611a85952c936626bb1928487d105a4a64a742512111ae9f54129c50da709988c11f4a3a7e2eca955e262c4cf51e568d95785b24679aa21c4f9f5923252f412a685cdc265924e91154a12d31a6ab9284ba6e55d5cbb0972ad92529224eb4e1ab3)
(br 68
(br 83 (k 6 12 0x2c5214450d1aa5d97b550b56ccdc2ed51486c62eede42d8d5846f2c67e28cb52f485aee960f6418c6672c659aeca987b2f566a19fe4e4c4d94851d8db2427b2764886ad5b244553051925a97aab) (k 6 15 0x22aa3a16c1244b12a40e630a423ea5ca392885a2a97378a54cb2464aac2ac9d928fa909224ca2254b4d050438eea3264ab25d924898254ad46a88fd557358d436995709))
(br 134
(k 7 13 0x975a89151b24cf1463fb3464926ab042d2796a236364a1220db20fed93250b51aec96a0a0fa4cb24cd09985b052e304e613b47d1a95891a1a16c919282b34c1518c94244cb04b15d88725cab09792a12b10fe43a45a6b3)
(br 146 (br 62 (k 6 11 0x2ad526a97a5a903114244c93e85a3e6797b4fc59c6c8ddcc5da7e59a376354c632428dc4d4ec926e47d925596ac1) (br 89 (br 44 (k 4 8 0x11a5a932c90d22a99a43aa4348e6b1424c1) (br 38 (k 5 9 0x714690a5e8715ab2425cb1274933890aa94244b8ee4f90a66926c1) (br 26 (k 4 6 0x212a9132549565ab0469a8255992b1) (br 20 (k 5 10 0x7134a5c34aa28f9bc58992609dc5896a64952cf27c4b1625a9326095255182559524f93acd) (k 7 15 0x9969956b11a70910a3b92e5594e4f932c911a498c93f92e53aa40e2694b8ee2168d0f4711b51d4fb044293a4f94e1a52e6092c4c95223471609542149964a1242cbb24d1f6090930552870973893a3ca1210e4e9c5394255225cab60b34424714b8de3b8c96793e10a4cb250923ec12a50e25899304aa2a50916a55a3ac1399115449d2a4c1193214259a1d))))) (k 4 8 0xe2a8a1693b24a92c41ad928faaa9b956cd))) (k 7 14 0x3254f090a764c84548a949d766797ad921290848946378ee4fc7c2448d38b3d1564915097324fabb6086f425620ce3d887294bd234e232b243e8ca3c9524e94a6785f4ec9722d1b49d7a0fa8d2a4a55db641c4ab6496a6aa445eac54f31)))))))))))
(br 134
(br 98
(br 136
(br 150 (k 7 13 0x2655110b5e56f4cda5650adbbb0ad92cac9287290ab4c95906e8991e99508b526592cf0bb49d9249cbb4cacc1a48d6b43912459b4acac49b25a652c10a5976d8ccccf64ab22668d114b3893651d5b331) (br 160 (k 6 11 0x15926428cab33cb32d5322ed933305accc974cab3511829892eacd2c2da66923695e5594c8aba49a65bc2519d9321) (br 105 (k 5 11 0xb1324d914c438fe678cf3395a51ad489927999bc8fa6e50d9225d274dd63251465d95a58b0d17) (k 7 12 0x45ca70d94b98224b274cefa264a720690a5ed228cbea7666a5cca24f7d12369418a709b53899929868ba5d1b37056d0bacad3250a366d434c88733e933329d179ba845d94330cb393a665155929e0629f3712e9b4ad1f1b2a7a584d94f031764b94f4bb4abeb51575d84ae6ebb9992f4a49994f3757e06286958cf379392b1129ba3eb999c95dbc9392f4345e96c9))))
(br 96
(br 148 (k 6 10 0xbb13240e4a8b8df0f12b55d2ca6a5ea190f92a2f370b9595572d16240a2e928914ca5c5f44895a2d34a3a4dd2b47d135887747d02b5) (k 7 15 0x87d352d5951d091468cd2e8d25886947459b48bb25c8543d370bbb9a849bd5d2d26e5ac7d3221e5da645d20573410a326f0f2eca125c34a3682133414de9a8ed24c4a921a5492e6825a4692e565285035263a282c4aca79312b296a694748ea2563311a16251a349024c917b2a5ad9))
(br 86 (k 6 10 0x8d24a56662292bccc682b116248a9a992bea09a696a1e92ca496a1e34898ab34d50d895f5651a51ad9) (br 146 (br 132 (k 4 5 0x1312876923c4b90a47b4c59a570f) (br 100 (k 6 15 0xd325c8faec28e8a944412c66250915a091590a8c51a82524612054149e868b9744d91f26c5f33c8925cbb47ac267262b091f94a56a09c45d89b2252b519ec5652d9090fa0a5299) (k 6 9 0x146a497681c745654151ac4ac97223469ac4b9a0a9b21131699624b96a5f4b52c4a38790fa093329))) (br 67 (k 0 0 0x0) (br 76 (k 6 13 0x11525cb333c43d272524ad926cda495a279316284e14588c9a0ddd2e2c48496290ca512324d9425218a90f2e5090a723ceec959cbc94972284b94a487b665f4d) (br 166 (k 5 9 0x15150440cb3649a691284b920634d3743db25090f28d732f2522057285) (k 7 15 0x14e40ab258dc54118c4b94f290b1504bab0aac59943455176491a589414a48a966b122e8dc490f19269a1f892e884acd15ce89ba873108d5f559a1a3f152ceea25c5d2351d505312cd15b08a1a6f310aba1a6f150ee9bacc4da5eae324892859ea31095053b15656d625cca65e28db285))))))))
(br 92
(br 96
(br 133 (k 4 6 0xa524e990992947f4da26b5) (br 93 (k 2 2 0x15727) (k 7 15 0x103415565a8f215637abd269b5b415e93285375f13e16a96abcab948d7431432ce53270415393086f6690b3328c214cd4be530f49d267f0519fe829b827a4e7f5a8aba427f49d2982921415131f09b55a9a1f51d2054d5a9422d47943daa2be4ae4f394860ad91368984550451534992955715)))
(br 86
(k 5 11 0x6a932b52ac354692656a82a1e57c9c5a9564795f4342c6aa0a26d260774dd0329414a547962d3)
(br 106
(br 152 (k 6 9 0x99a964de4ea71221fd4641a1eb116a2b2b59690687b641fc4894a9b49d9241c54bb0a12bdb22262a5d88b9fd62d3) (br 138 (br 135 (k 0 0 0x0) (k 6 15 0x2829b2ccb124ca523caf1a69390bb98992470a2c455264312047124541134a54da7a44b244f6829c9b32d)) (k 7 13 0x1e4a1244b116253977415645a4b541512528b55552da8859c2c28d66a724c53a95422a230a571f29cbba094152d374b4d358ce48791f5cc7714d2b23e34d3695d6d693d90b28cbb20b2743cd35985d94eb54b47920ca134d0f52c84bca963a912539762c4bb649061365296657c7cb12eda687c244d96a8789b4ac90c15692d2d343d2d3d8b516b5143d12d9)))
(br 146
(br 66 (k 3 4 0x12d43cc3069a0962d3) (br 76 (k 5 12 0xb520d0f12164a1e5a4ab1850943e52a8962895345d95687986b319315) (br 61 (k 5 8 0x5db248343c64a8226e3ad3077c28a7cbae6208c34da56a3) (br 56 (k 4 8 0x58b4d2d284b50848c2b1284ea2ed415a8fac9) (br 51 (k 4 6 0x47ca71629b192449a617c6d4da3d2b) (k 7 15 0x32441505212844da04b111215ec928503a18aa454bb286164d875475a68f08f44882324a34da563509b2ccfe5789b53850c2c9b34d1e3f090c55924924250902274b358857942c919255ac51e530d38ea8296a1e2c5414c5925d))))))
(br 151 (k 6 12 0x2ee33a8f3340c8525acbacea3a6e55a8c5cd92379065096aaaa5a7f15b15e2cd47292b68a94a99648a52656b0b08f338a7a3e6ed328727) (br 81 (br 166 (k 5 7 0x61a6d5123ed31a70b13759e96b78a0b24ab8ad0d0f) (br 171 (k 5 8 0x50ca189c4d90c419ec4da9f93185a18649a743c9acc699b25dcc4a194357d733fa1655a1f15) (k 7 15 0x54447d1db8a43392568fa86a52122ecd39cacc4f67250c8f2cd3721da655a1f152068aa96475054ae73310ce294ee8b92153895ce66216745c99649a74347e2a50cd359e4c8fa562c75f20c2d94255d1c475292ae06b1d9cd322a98c5e87890a5a0731454a52cc529668a956862cd152861621d1769dfc9886144892a9b649569ed0e2b7521652d36698a52cca5a0731276819a655c56876b))) (k 4 7 0x85c854128421e1693aec8ab346496ac3)))))))
(br 83
(br 86 (k 5 10 0x162cd354c311ab4aecb503893693b55295a95658976d9) (br 132 (k 2 2 0x32541) (br 88 (k 4 7 0x122c9284ab25ccf122a3) (k 7 15 0x143938508e28d5792e5d84f672a15855950485c8546112af47b2415e5b1b54342ca4c9c7925ca364a6464a4424ec96a91e48cc485a4f291926a90a32491668cd5192e5d83d8e2c91925099eb529244b564f11))))
(br 80
(br 89 (k 7 15 0x504612d672978b192893aed3242c930deb1265ab210af16a43b4e721df2609d34da5591e539669332d64e4b857cdd2725d764cc4449cbb99a82a78939fc87216af25daa33c7f51c7721c9717658d041b8df25518af42d2743c732ec974cb241fca30ff2724e3e2f75728ca390e9bccd27858471bc85cdc9720b275db045193309) (br 96 (k 4 7 0x27288a34695049ca9505) (k 6 15 0x44c4433c9788b342cacf25c8988a9a5291ad33541123cc45052659e6aad44c902529a64692b2bd1f93aec2d59e9e9aa49d773104da5cab23c8ba8d9e5dac43556ad9)))
(br 86
(br 108 (k 6 10 0x4a49ba5641a3e89b548ba1e1a4455aa9a4c91acf1a687ac426d5635a695aa1ea6949585214c45a95696c4565468972ad0f58b045a89ba3f11355292c5a647e4ebb) (br 96 (k 6 11 0x11510325d1e89b3cb11294b93e25cab43d9e235052acb549a6c26c38a4d1f1ae528a905235122ad63430852c6528a8934d9152c4bb59939958b5415498fc9c23d4528c914854b4b96b0b) (k 7 15 0x1aa4392eb50d65991ec333442a229288b45d9a1c4a52350b5d9272668189b28e221dd0398844c9642d31464dcb4699124dd274b94625d36ab2350f6791e2673b4b51f4443994a852529ca22a18724a616cd3553eb10216b593956cf26c8d30c9b96a8295646aee2299)))
(br 132 (k 5 7 0xbb244b68b1a1b24ab25f0f0cfab90e454bb4bb4c43daa4c92327) (br 100 (br 147 (k 5 10 0x1f5434b4294953f8af5da168a89758b542449f4de3e8aa1658976c10af27e165d99e99) (br 67 (k 4 7 0x7b19e194891de2a8d06f51a1e4ba6c5da2ad3) (br 75 (k 5 9 0x1864cc54a3a52494de30986b10d53048f28c99ab8a369c2c444af859a6bb) (br 155 (k 6 15 0x14311e371dc9f0ea19b330aca3448a367b0ebdabc3359799abe4f28658d8c731125799e33d1ed343c579a6bb) (k 6 14 0x67912b1abc4dc3cbb0b62266f50c5b20cbdaa6ada5e1868689b4eae57146b792f878af15e1f0cc5b1bd9b2ac831363fa8c479466ab4d0fab867abc7343c6ab4eee77))))) (br 88 (k 5 10 0x4ca4e5d99a61a5c47aae6699e519aa97c3c878fe66aac3f92ea084bc450a25daa25d46d3) (k 6 15 0x10e93b4c9712ecd156878b625d2721e2d4c38289992f052ea265224e44926b524f058f8693562a22294cb4894de162532d41576c10948fa55a0a87a2493608ea1414ba0ac15d93a679216aa64a5)))))))))
(br 137
(br 98
(br 136 (br 105 (k 7 12 0x4b90e999865aa2e2ad1730c97cb994b3a2e25e99db70ebe897b485899c9721d17b997d5b4bd1534dc288725f2e8908725cf61f892298ba338874c833cccc347a6c988f64ccb59b99e2ba2e494d945d2ead) (br 155 (k 7 13 0x14f2b4a2d8c59982cf8cf2115142c3713c5b478cea18e73f0d6859763386b2ee4242d519fd5c2855214255a3c47dfd5719c33a7ca75d8a766ccc338ae3065daac8315c8b8aea14785715abb4b9332b49b53d4f03) (br 100 (k 6 11 0x4ad76870979872b14d76a745c5d8bb2c5124d99c53c9b5399eafc0c439364faee732ee588e25b48519c8d9628f1c55f4493f46e562848523d3697) (k 7 15 0x25c7346c45d3250aec53c0c2a5b229cab1bc3d1c48d152b5998a71fc4355c5713c6799e36264a922ec1285762ce875dce613294a9c5718f5599e064a4d92da98a4aad155949b2859952b2069b4bcb549)))) (br 144 (k 7 15 0x9713f1ed4d2cccf27e8e2b8992d50e2d45ab24a14b8949325c9b32d12ec953c6c13e4baae8bac5a68794d1e5712f4b19692d564812c4bd5c8bb25a9da362ea5d1519c8f9ecac9122a8fa5ca1593254dc12e5ad5d6b12ebb8af1b2e258c965a265252d61e2d66ec1) (k 7 12 0xc2913292526cc6c8dcc44c91b6ca9aad10f99b0496a3632494c6ce2ce929a6a864a51b3650a4cd172d50f60c746551da8942455620972d5630f14755c9745d62d3102a89561e96aa92a258b265216b0f6081628987a5ac1112879a696a3c19c7325d925c96243d2d60a6c58ab66325)))
(br 86
(k 7 14 0x10f4142d64282a845da6412ed343e4a34c912ec69a6e87976974c986b1252a913355d3f09f266665ab4c9996abb09e6e0dc6993d572af1b060ce5810cd3b3366eb3abcee2bd1b2ecab43869977295945ac2d2f111329b89b2a61e18c9b5588f4c4b113647c84a50ae338de274ee58c55a62669fa06699768790fa6cc4c126a69ce60ab9)
(br 83
(k 7 14 0x285254c65a27f4955531828bb9bc442865a9bc841f91e2249126443b548f5788623447aa497952bb2d8b52ec4fcb621aa636264ab15e8f4bb24509564ba6eb10af2ed1b90841abe8ed0c99a7e45c2c9b649219b9352153726d5632442c9b90b556a0de55a6aaf9531b4c417554a87334553f2ee6264a724db560ab9)
(br 80 (k 7 13 0x9894ad546c4de62a4a1ec10af24c9f6a8da4b53743d828dc8427cb54e5313d93f4e5313690b2ed83251266c9764ec1451c3b90e4bb264a496a24b4ab4dcc960937099ab8e23dc945a9324b90b1b07f2bcee2b89343a6ed517685b064282858b55053046ac966223657aae77216871332d55e4c5a7372ec4c9825da5e22b3) (br 92 (br 130 (k 6 10 0x454a52ce52648a1d84819cc6c6c8819cb545d89bb0b2d132cd47652aa91d6cb0425a9ecccc38aa3e2a4d35d88fcb54d60a6b31) (br 146 (k 7 12 0x4ea5ab5059a9a8aca4e2a886722a599dd4745d6223cd569d970cf8721d17908c2a8e8f98b4c19c770caaa93e27cf25ad1c879492945582456430f1624f9154c48b2ac95274b169898c54b12753654531a194715e7727e16c9) (k 7 15 0xd34dd2d3249ca5aa4a6264a1ed51316996a879931b21e5ab0469a169aa6e0992bc8f5d99ad31a72d163370b169a16c943daa2acb542d8210ed328f358dc8411ed3948d3a89929e8c99889092169a65332ae720af99aba3e98617a9ec8532d319290c3daa13261b4cc98d89b23aae8fa4caad8315))) (br 146 (br 135 (k 5 7 0x25c67b244bac42a5514d652c1182649524392f310975898321) (br 150 (k 4 6 0x60a1c95d9d772ee772169ea2a97) (k 6 15 0x4fd3346ebe5591e8e2b8ee2ed0b4b88715c44a7a9726f0e2bc9fa5d1b088a36bebbbe85da1642eee971ded2c908aa1c975a488d559210a9758888a1d4725d52d3))) (k 7 13 0x2ed0e9b8bb4bc45151112a55d379214d5114a505274954c88957d374b50543d86304ae99b11223213ed2494a1e43c609aa7d998ab9119bcccde192af46d0f1154a5828da22976183b92f113548fb056b312524c9aaa8a7298962356433d)))))))
(br 149
(br 146 (br 132 (k 5 14 0x13b2856d169556222cd7a9db242a47d24dc74b897dbb4e25cae3390e56ccf2cece2cd77c3a4f0f) (br 160 (k 5 10 0x9723694a3c9b0c92b4c1969424fd5b88a76b513b5a97488a929699e8da8e43cbb5161694a774f) (k 7 14 0x46d0f474b15444dcb6b030f64d63a89375d8c916b3743e4e5354f50e5a29296c3cbb26e9aa93278588719c54976668ee67cdca721f2799c445c9920853ea8a5db2712588a3c6d274deb20a1bcad249ca34ceb3372d44ceb32d2da25cfac988c840b13052f9721d8745e1e0c988c3cbb4ce6e29b115aa7729))) (k 6 12 0x14d304cf4c50947467d3c4d55588a5246d2f13b1184a3ab505bd4e3ba2f3352c3fabea5c9e2233d114863652e5ec909899f1b306432d))
(br 152
(br 146
(br 86
(k 5 10 0x111121518f25392eb1069ac90f4492da4a52c1051504a12d6224097a96982a9)
(br 96
(k 5 9 0x129a791228cef370979bd0caea9a96a828e93387a6c25d3b9ba5a5a9334b51b87acd1f)
(br 81
(br 68
(k 4 9 0xd32ad371115655d46a9a26d3ac926f1d2370f)
(br 84
(k 4 8 0xa7058a123ea3e9e53904648ea5ea22589429b)
(br 92 (k 5 10 0x2a2aca523d14c9b2c4a78a64dc0cbb17ab093715) (br 80 (k 3 5 0x5399f032ec97) (br 132 (k 3 4 0x17ac934d0f) (br 136 (k 3 3 0x22a23762c9) (br 144 (k 2 3 0x8ab2471) (br 77 (k 2 3 0x46ac431) (br 176 (k 4 7 0xa6a3a5465a589034697ac9) (k 6 15 0x11f11f4a8ea5e93a770ba4d4974756d3ca5a1e4755e8da0e85e2f75246ac49b9298f94e4126694a8e45e3e1cd0325d634f))))))))))
(k 7 14 0x59a86531dc8905aaa5093251220825d6a3993e9b224773d8732eca6534bd2e91f29c9b33c441cc87a369729e16d12bb6481431f45d764ba2ac94d64213a5eb250f286120c2ab26ca123aa0906509929d2ed7210e5133c47d9281a124117a2a8d23c942309029b1a6895484126c8925a87a068da5d628f))))
(k 7 14 0x252aaa76a5a6e47b254123ab528e9bb4c64a6a4a4bd27a4e97aaeb6238b24b5848c4b262b1b23a2bf330a751d2d1b49d929b89dcccc342517698489025091254a534d4756b1116a2ed171868bb4c6c8d244ad2b588a5a94897b4c918aab4475215a8b52071d48542c1))
(br 155
(br 146
(br 144 (k 6 11 0x5cd04b8a8ac9655350a1504b55e6b61f52db49456559311093d6e22a3d64aba3e8ba2b3b0cd2262233c89aca8f33) (br 148 (k 6 14 0x45467a9a60ab6b1c3c22b7d6b4fac09554555a30d0ba6ab2182511823d66c441e55558a22bd0ee3590625e58aac8334d1e6047d5652e324b553c0c60c7c2c5418aa3f3b) (br 96 (k 5 13 0x11f11f286d21c892e08b2dc9122255240d4558d2733d5b1425596b33ac959164892b6f311) (br 92 (k 0 0 0x0) (br 136 (br 100 (k 5 10 0x11f050f25529389f81a2a9b12e5999e8a9dca2a1e5196a891525da074f) (br 84 (k 5 9 0x55d335455b10f4cd1547d5a584592853630c7d2d47b44da433cb325d15568812853799) (k 7 15 0x5a9124d95ab08bb4cd1f12e559f44ed333b95aa79372d2064495a4dd0ed2992da8e92d226d2a10cf4c85a8c299568994da9e44902509a42cccf56d3253ea228591b48920aba64eea79369733d0234927207334491758d642d625d1533f2e3191e7711533cef730bc47e8a87a665aab44b99f4f26d322cccf5a493d6d5119e811a6b399))) (k 2 2 0x4ed15))))))
(k 6 14 0x505290d397c8428e666496a2869693889284a4ab5762b4b326c4793631ccc47b0c6197c57166b509b9996a671865a9dc9996acf45da711))
(br 158
(k 7 15 0x1094b484a8296c5417b65525665a8c392acfa08c9a6a6a20cd394a5a325098ac6c504b5286128ecbc284b19094ead053a3e61b094247562a88b4c6d511731549d0fa08a1204bd2c52d172264b958d045b4b9b8a8a17a7dc4a9ac9908b496ab13255f20459c3c8dd0652484ad8b11c561486d250d1f508a1beb4cb517d64ab29aa525596b5f2a256d534cd36678515a529324b559c3e1325)
(br 161
(br 146 (br 132 (k 5 7 0x12f733b96957d364fe9ec932e8a967b4915af897b9a9ed3) (k 7 15 0x545711275351506449206ab95b53e7e55e676920699a9f5f648a8a2a972ae3b95c6727f6745d276985696a992849993e5ab245095aa953e5b110c955e2a0da9b2b64e8dd0445682a7ae49685ac6d27a0b0422e4aac4b4aa4b96983ec44815451d2c59255d1b5468329)) (k 6 14 0x14157d4b2d4cba2ed399a763245b34d4b93c4434d4588cd4939a68ea83292b651ca749d670922e939494ed2764c5460a2b2d))
(br 143
(br 105 (k 7 13 0x49d2928f214542852164a8248562549415c93b49d1d848849dd4745e53251324f9628a9526cab4a088f4544191ecf2677733925266a5d5c99a779716f99a17773b89b2829f2cc3a9de4e4cd4b8bc444f88f2b6aba7cce0ae8f1fca699e8f2f) (br 100 (k 7 12 0x56d3b0bb45642a4ccc94c0c4d9132717311c5b19c51d7e664569621d7729d175d95f52c6793c4429c6799915a58b0a96418a6a7a9d5751d76456072f3465c85b0cc835cd66584653d88f28d4b5ccaba074f679274a5254489d2f55d4b54d495492262b1b) (br 150 (k 4 9 0x50982304b35ca932116b1d45490a2ad923b29) (k 7 15 0x994951d13292a3ac117641aaf5b23629c773052128e6693b3c1835393a0649cad55ca346d03418c1cd893c84aac451d4270e2829a9528ea525cacc97d6d4dbe8aacccaec6c59aed03b98abaeca3976b7aba54c6c84a833340ed22831105c94292d36aab6c8509afad44cd2f88897db45ac4549a0911576524be3a84a2b4b))))
(br 83
(k 6 9 0xa6586b63b89928d365993f46c54a8c4ba3d5fa7b2451d51a7ace284bbadd0488966a79512ce432d)
(br 89
(br 185 (br 75 (k 5 11 0x217114ec849622e90abd24c292a6cbe1e6995734e168da76772229498254ab4ad8d69da169b) (br 59 (k 5 10 0x2d6ae43ccc43e674721e399472f21ebdaae69c2d67212d3acf1b2373b) (k 7 15 0x49c3c96ccc5dd4c274c187c2d3b0fe2d9765f1a69f33c313114251d9995787aa685909305218d97f2ed1b28e764cd0b46d3bd391b42d51b388d2d52d50494a8290b4caba3a1c1fccf2985a946699565343854a1d5a37))) (br 179 (k 5 9 0x46d3b0fe69a1e51a6cb09dc5193bb0a2485a8ea8d3c43d820eed328e22ad) (br 191 (k 5 13 0x43e66dba169da36872b6772768da5e972b7a711b3b92f7751caaa1f27) (k 7 15 0xbd24caaabe87a244ba8e8f17c99a7657e4ea39dc609323d8be42d3347a6ca08b19498254ab42b50a26a764997a888d346caea369ac3cee4ce5a2b843eaf5b42d514b8adad68d9dc879768da5a9faa297bb8c95252d4ee8f4f093298f69791e2f8a3c3cee4d8972ed5a21f576358356d515dc9dd1ca8cb69f8b))))
(br 179 (k 5 7 0x43c3d91ed340c69a06ad236304cf85a2ea8a8f4f) (br 65 (k 4 5 0x33c970672b48b9eeb69b) (br 167 (br 59 (k 4 6 0x85a5ccf1034b8da3259e505828f) (k 7 15 0xada5a9751c4ba8e8915cada071722234e52ad0fe519a64b52e4ce8e42d3b40cae8ba6c4da2e2b8bc40d0b4ceaeb5881a5a974cc369826791b96d1c318e667a1d174791c2acd333c9b4395b33e8e40e2e532b626e669da3685887a3685a3d2e26d0b1388f46d2f2386e136972baee5052d2669da6e8e8b97c6792e206971a6399768745d1e6b)) (k 6 13 0x206c91e48d285730cc972ac4bda425e7ea3a662b64ed332e2927334d53a3a4e8ba670f111187579fa169da2f41)))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1.main
