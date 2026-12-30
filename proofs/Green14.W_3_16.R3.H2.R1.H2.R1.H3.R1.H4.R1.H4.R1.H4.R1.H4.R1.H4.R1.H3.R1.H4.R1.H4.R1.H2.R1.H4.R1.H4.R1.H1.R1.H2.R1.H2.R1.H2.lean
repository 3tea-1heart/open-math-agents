import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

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
    ClosedState 115 238 (0x2020048000000000000000000000000000, 0x9ffa0802200000000000000000000000) ∧
    ClosedState 115 238 (0x420040400000000000000000000000000, 0x1048209ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 94
(br 112
(br 98
(br 132 (k 5 7 0x27e44a46939cc4ba7e91ca49fa8e369124ba469d) (k 6 15 0x585490b99fa1e52e8b191458ccf4204ad516332d12e25d7759ca748e33290226b61e8a69329a5d36cc948e5215e4fa24c9a291932cad4089f5cc849189748d722bd025353348e5325))
(br 80
(br 126 (k 4 8 0x5ca932d1731dcad226b65c5412e4b183a4725) (k 7 15 0x4f56527699a574543c51e8a123615464e368488f2891b5412e549a68a0a93454ce0e23c7944d2e91c941628f44e9225d3f1aa55a26332d2941965152e53c7d19b0851a873f296561573d5064ece91f4646a9191f43d2748e9a1027b13e55a2447a8a9748e4a2c55b09))
(br 92
(br 144 (k 4 7 0xa32bc35b24970fa93b4c48c814b94a4f946cb) (k 6 15 0x585493028991e1eaaa64945b0aa32521e92a6741246204db48e4b2d2469394b294fc4b5459f92e83a471916196a92928d549ca732652fd))
(br 86 (k 6 11 0xc4aa3254f52d3f5612aac8955bc93392ac2585fb2927a3065248c4fb049a25cae10eaf32cab27d12226c153c643052341e4aa912329c89658972c4896994b09) (br 140 (k 6 10 0x1134bce29d27c2ca8c97883274998e641da5123247927a51266b18c689a267e242899b689164794b89eacad525a87a2699ca5611034560851ccd3f4860ea7) (br 146 (br 83 (br 56 (k 3 5 0x8918407102c11ab07) (br 62 (k 4 5 0x584892429715294b0507) (k 7 15 0x7325c5153440a8ec12c22499290c1d4915e3985790edb354cda699224d4344c40a0eb63358220d2183a2464a921cc8733512351296da8e6498241112a69825154948541839342a4cd448be25e94b6cab3352e24d824cd4128e0e59))) (k 4 7 0x4bd152923c23c8744aaca3a7ca3)) (k 7 15 0x2128eca56123aab1214254e3aa3cd509f328c925284a3a65538fa4a49a28b214a52d0baa6c267a475212ba95a0ea72133dce99d1f4ce8facb24284cf72221349545294b465bf70a48484cf6f24ad45064d167a95a4f1d4cd294b4fdb0a2555)))))))
(br 132
(br 110
(br 72 (k 6 14 0x4cab52b1dd154f4b08a1a7a569e8ee750ab27cd63917228c9f35934478fa3b947324813595c699846385d295568924664b145193e4095693) (br 80 (k 6 13 0x27b2b455274842064287a2697a4693d3490a9b9d0938924e89a2a91945454691e53d95a5e990e63094a49ab42de9a44efb25) (br 144 (k 6 11 0x949f4ad29449ad69194a89156529a45c9e45389334c972b4a544a040f28b5391a498851dd3e51a7a3494ac9) (br 160 (k 5 11 0xa72a4934394a990d63a9a45185ab0896208be52952810815189727e5e0ec612a50eb914ac9) (br 64 (br 192 (k 2 3 0x14b44d05) (br 184 (k 4 7 0x624995854d4551d22725) (k 6 15 0x1672cabeabaa6ada92cbd1352d0514bb2afa92a9a8a8ab8ea8a4a51d5160b61161a2aba8aa4bd114394a2a8ea4a47525b092f95f04535614956d5165e899154760bb124a91a4ea3a57a1))) (k 6 10 0x28cc92e4a91325c99254879224c92a6c252d1325295d8742264691e4b9324a9c886d43f0247463d46e261))))))
(br 98
(br 138 (k 4 8 0x4fce7535bc93d844896244942c724ab928329) (br 145 (k 5 9 0x14336d7544c9acbc7e95a97d04a0a842b449a296e50d7257d2763a53211416395e5ca52b1) (br 159 (k 5 11 0x1ad5d2b465b665c906b1a86a9daca0a529a9295693458a822e9938525224f26639354a6a667) (br 68 (k 4 7 0x5157159448ca51d614287294f5629094369) (br 180 (k 5 8 0xb5c7d5f4bd4712526485488b9588fd495422853a97) (br 194 (k 2 3 0x94a4f5b) (k 7 15 0x1212c5410ee94a32133212a491284b14bef446561de9192d69aa5c90962a0866b79327a8ca522533d253614648fa52dc8ceb5a5ca0962192425889eb7a10b94a4c72752e3518e2a4a12c52e4318e4e89d2e4c7ad944515614a4ca298ee51e7a8c919162508d44e972512425096294ef49aafa6d96faf27a9aa8294e84499b65be4d2e5f0ee9ea321e410a8494ac52e6d)))))))
(br 86
(br 106 (k 2 3 0x81244b1) (k 6 15 0x3192243956b129c899aca18fa5394aa3086138722ea2a919022051248cab204a5308a94994ecb52caf11f51cd62e493a6ab656c3cd35122e54a8a962d3))
(br 92
(br 140 (k 6 10 0x4d52525cc2ab7512a21c89b234fc9da829aa4b1527e4d62a75115a085bb2483489429d1654951da8a8a48a4289) (br 68 (k 6 10 0x156486fa588f4928ab2a50247545525b9308a6d251d589940cab1a4b0a5f6c251115474a391069d256279) (br 149 (k 6 12 0x6454f15d6529c9d0a12649d5b95e4792e57d8f2324253a464ea94a0a92506da7ecfcb0a4a9aa9315) (k 7 14 0x2acdb32ca1b1cb708b2accb4b88791894a3ab124ea15070a48ca2a8385cb99494a8236d6b5cd47a68948ea8151e7e51c8129d2e8a947505452d6a3d34a2cfc973294d5a49d4fc97454a50e84d1526a985151aa7527e2f92e3a9945e4549d29d84dab0a3e88232850c8d3f27eda2a5851f44bdb4675855249a1a96f356da41292b694c144a14b994d61944bdb53a1a6459562593e9721d27455634f))))
(br 80
(br 146
(k 6 11 0x40d6d855a523454a393e9191a1a4b16996f4d2c28a96211ed32de9b9532463a9a91cd44b8772de9b89)
(br 140 (k 4 8 0xc725e90a565067eb4a2b6113389) (br 158 (k 5 9 0x22a8fe850514ac950424a7e5292f892a629547559276396e69d3424353ada5e4168a6396e99) (br 182 (k 4 7 0x99534a4a86a08993254390a4e4fe5761) (br 188 (k 4 6 0x49d3541521534a2a4361) (br 194 (k 4 7 0x28297c7ca4cad2748d15) (br 200 (k 4 9 0x1412645163e1899fd957d90a56a0a2b61) (br 176 (k 5 15 0xada76a3a9b452932f0cb410af9333fb295b53e0aa5a9aa4a8aa19452ae5f2129aa4a83274ad15) (k 3 4 0x514b9a56fd2e74d)))))))))
(k 7 13 0x52b24691e4612a449a4430ae2909020a59ec84a89457119128af23ca448165852c85491044752bd0932b8a52610a23ca4481b0a242ad124f9462455264951204be9032108925cca468f226ac4438faa93254f250289029d27d3220552489125851d4d5710a9326c2a28c9be9612dca920d44334c744993215054f19))))))
(br 140
(br 142 (k 5 9 0x204c52e49118a5c9229750448a8292a7a969930718b230731e51325a55b3495abd4ec1) (br 102 (k 7 12 0x22a9353c91a8c3da0e918ce4ba743390e83aacc70d5165323c8851e499609522ac87135164f6439cd42a71aa08360942d5538a75493a2858e57a2416e971eca1a4b23a889a9f4792462a28f3f4552341c43e8250a5d3a5c521505514552d3a97d625714849144ae431d423c9124889348d563a89d2ad5227e972ac75225722ad82cb) (br 137 (k 7 15 0x579a665d5c3705193a875c91e6591c4552343e5c21d4665ddc9f13e49d9c91aae48e7e97a5c285464b9b64f95e25d96771214cd5717caf6092e033b0cd67e4fcc12d57b5755754460cce5ea70cb9a9926da464eca363cc948eaec7) (k 7 12 0x3049927e52d8228d1f6da9c51642c52acb09234feaabeaca2564cecea34862a13b2327e448a35ae0f6724629e0e44b6c50ac2a0d2c2b525be92d4aecaa0c868a5944896e559424f9d44ba9cc2a5e9db684a68b672cf9f2cf912ce79135a2b6c5068b4bb1ae424ca3539216295655c9f53d1f41caba5a9993334e7e4fcf3670f2268c69fc844fd6527d4f51ae6999a74b2b69f96e64cbd733b))))
(br 144
(br 92
(br 183 (k 6 14 0x2bc28ccb31502b5a4652a5c9194b8712f771022593e52d9c4cd43b0ae64ed5a95b1c1ae9e5794fbb899d3d734ad0f8e899668a39d81d29e531952b5cceab70af8ea9f07) (br 150 (k 6 15 0x41c4c9baaab8a92a9a4d5ad29452d954db0861568a55f512a4a53452562de4b3b05793f4383a1f1d2eea986ddccad586ae29cc7b393e15a815267f13) (br 161 (k 6 13 0xc3a7ea5d3ca7a772f43c4ecaf2babf575dc4f9465594b671614acad3991d4af2244d3b4493ea72269d9964f9b6c709f1aca9b169e4549755d5e1474f9dadcbb89727c4ba795f07) (br 62 (br 86 (k 1 1 0x65) (br 146 (k 4 6 0x5154b4ed49544a8a0f35) (k 7 15 0x41ca5b2afa9aa3b6111d32a0e95ee44551db0ca4b0da4b0a0e66a9ea2a3a8aea4a791295e44948dd3252b19489a799a2252b939b989d5452a0e429615d485d4ad36d099674715a555286ca5d561bea3b49))) (k 5 12 0xcb36c4b95e479b65bb4c6312e4795e8318e65c8ca7abe9dc4d33266ab)))))
(br 80 (k 7 14 0x2acc72044ca9264d1423d263adb44790244d3c479225592363c9cb284f5653e92389102a544889348b6b02a294a3ed8463a8b3d13d2b6dac514b794c8815bd5331d9214a60a7e91df59511e63d349ed96931314531c814c83530592204c744a4acd) (k 7 13 0x1e46919a894941237944891295455e652ad07d8ea26dd1292258a4789149dba56ac42452f6291e0d3132455a16ea7224656090299112156474af334521f8d73d5382be7a8ea9ccd32889a8a2259aa7928208f2359265b883b054e51c742aa95136e833a0e9320e9f2dc9915ea728d8ac9)))
(br 148 (br 96 (k 4 7 0x224650af53c9414b612460a92ab4dd) (br 88 (k 5 10 0x4b5271a4af29e93893a053548cdb8aa4ab9172911bab58dd499b71d) (br 100 (k 5 9 0x4f46592289a468ac94938fa8ea26c53741f54ea792f5ba4eb9) (br 76 (k 4 9 0x3f4a8ac248a82348a32dca58ea5e5a5fab9) (k 7 15 0x2e51506d947153f5254bd7361115494614bd734105693e54984752743114e4e95a715cd441f4af8e94a1ba6d98e43a8ca923ca525c32a9c44d2e53b1572812c21b6b9a891d2944b98eb94150289056a4a795f5555057291))))) (k 7 13 0x125414ad3751d0c54888ac4ca5509132bc44d4e6ec7515608a51536291eaf3368244c89a5f4b283274d53f3f48ec16c247463a4e53c4ca4abccda8b24b12822854192aa25466a9f8a7d062a4d51d4fdfab9))))))
(br 106
(br 92
(br 80
(k 7 14 0x49d1348dfa3e8a766915968a8b347d928a786ce48ab04b2a7258a1a92b8418365545159685a9c32dc68899f6fa24697d64e1869155c426a669fd446166c645665687a2693a8a1e8653e99a86a4a3363301)
(br 143
(k 7 14 0x10707b89ac63997726c7358c56c4c8541a9c5899a979069748c0de8ea8f2b0de6328edba694a4ec5884d2154f630ea58e8d139f87529c7b15aa7b6eb61a2574a49791a8c29463398ab922b129c6b4b89756c5741cfe1acf625c6f4191e29c9751b4c4b94a4ad062193625692d355b51a46b7)
(br 66
(br 150 (k 6 10 0x4c8ea811566d96ec12775121aa4ac23049718444c79daa2495d96324663ae129286aaa4fe324dca421d4647936d1) (k 7 14 0x4a5094d51529684c64335358ca3a8aa533b23a8aa524d51521b19b2eacaa9928c9292033518c94cfd539de748aa52869fa66929475159de3c8c9299de04455566996e4354d456cb73040d8466a3b511c4c18c9a219b198084cd6586a9687c65275451d70d5c489824a519709296894d1751d4a5334556349))
(br 52 (br 164 (k 5 9 0x545291a2a8c5439095688e2609c24d0d6571468913949e3a94a7e3262ab1) (k 7 15 0x49c93ce4a89a3192a28cb8493ca44b90e1028715c95a5d4625c8749da659d530d3a7a2d6f3b094a1c5725d466988b5b895ce4a8b85194a65bab25a949923463270a039d1564d9675188b5b89712e572dd2741e5b8f28e83a4e21d276996e385194a65b8110e4052e479366d9194056f7316d8ca524e48aa0f1996d945189fa8d534b9a628d534ccd35b92f32286aa260ce5193865b57)) (br 150 (br 31 (k 5 8 0x8715c9726aa3a9cdb34c4ee7287a5293adc8c9c24663a25443a24a72c6926da0e4d) (br 24 (k 5 11 0x9da04715454930529112d12a2e10d18eac429c6b519b629da626d6e5b) (br 17 (k 5 8 0x8b1e47f15a35a1c2c5566994689162950ad41c52a8e58a254e4d8a326d6e5b) (br 10 (k 6 10 0x30471156d14a4e118497897519a68910270a9c70a52b108725c571ad466d86b2c56e16f193854e5b) (k 7 15 0x8c8ea9da9a811c55913b8ca9b5123286b04b152430aa260963290a5559a621ca7518a74db8435856a1d464d8a326cb15bb4451d0e4b8ae204573a8d62246d1367527294ac42ea1ca3a6a992954e6d858a1c70a9da64654927697ce52949d6e5b))))) (k 6 12 0x44c55d674be268b1cc6b10e29c8e22aa7318a72b8d62fa8c18d4645a5c1d54e29d0e25a6c2245729452a1d4ed313354eca2eba622d534ad2f49e72b7))))))
(br 104
(br 91 (k 5 9 0x1231d45409e934db052356ca52529a85f246462c54a4ed658ac248a94a3f8c12131549a4727) (br 99 (k 6 11 0x2842526f21ca158a94c10a556a6c589365a9ec42447c74a144d62a314a4650929676524951d63a2965a2472729542ab) (br 85 (k 5 11 0x24e33a6c8729224cb5aba44a512958b845895b0920e2b8b143cec8e936529832d14a8c9c2a1) (br 100 (k 3 5 0x29562772d457) (br 74 (k 0 0 0x0) (br 86 (k 2 2 0x202b1) (k 6 15 0x3ba4c6b1fc8f1420d297ab6770ee5089eeecb88ea2a77b388aa0277ab84990ecb901ab9dc8f1bac41bc2f8ca4491e875891c5a8a12d50f4715c3f48758a8ea9)))))))
(br 86
(br 112 (k 5 10 0x14a9324652a8cb526c49a5a50912ab14d4fc6d49a0e4094a5ab4c84a0a9ea5ab1) (k 7 15 0x24e44d2763c044ed8e268d228cb78f927092a423ec78492389c6452b4c1b4e2308935089731ca144882d647920ac88f2294ab50ce57911319808a11850748d52113a6a7b39415255887f43c407724d523c0b3a1e4ab1891548c7e4149a25ca548cb631cab34d5c92a2a8ca033b1559ca0a8cc7e12cd20244e32b5))
(br 80
(k 7 15 0xc710536d36c10c72d602a51692956a0899c94a208caa726d8313024d4f3925c9b36d82cd2a49394a49d1f23f4d4159a49e4ab126a8aa0a22b273361a2931323e4a43525416c24950d416b2a8b2443946304f29f883aad231573f5ac20d4e4992e4d9b6c113f41d2355b1d9a47844a46b531c5398ec189c64828594644ba8d6a2d5a64d95255a1ae1)
(br 74
(k 6 12 0x11d4349c8931a51f4ee4a2c4d3a4c242ad925b90319055a9d8e25d5b5bc04e114a25a8f90a899ec3f14a9698c70a0238419cb71326e328384059a7096d1293538a9a4ca75b8a744ca52c58ec1)
(br 71
(k 5 10 0x52a4c4d4b54eb51923490aab1254259238a02b1086b847d244a55389b55b042154ec7)
(br 68
(br 83 (br 100 (k 5 7 0x11f4ed295548ea2652d24a4c3489826d268fb059b19) (br 90 (k 4 7 0xb121ac112947e269394b0120319) (br 99 (k 3 5 0x4244295701464c1) (br 85 (k 1 1 0x93) (k 6 15 0x4953923e92c04334911f5261188ca4d2d318e61c2acc4c7d2445f45827a4c9fa0e632653605d66a4c7526481418832151f2383ea4c831cc9b4b96b51c8132b048d))))) (k 5 9 0x294a90a533a0e43a4c8508524d8264aac64a8c5594a84946c7))
(br 65 (k 6 12 0x8394aa770a02b52accd052c7c808f63a9562e94a8504f89a3247d3f6ac9fccd3683a4d4e6db042954eb7) (br 62 (k 6 11 0x64ad4b716e2dd26c10a5648a5334b78088090ac74c89b22c1649b5a8cd8ca0e932331f1138ca52856089741ca523e42a5ec134cab335c2a7) (k 7 14 0x44ca4aa2c94a4e142453826a7a8aa6c650935398f136084093246a9cd3274a3335c3190934a5822922ca4d9214ecd8c832a9dc30d156518a5304935b98e47c935a8c1122709326096c5b91360a1460a4d4f0116a50d3324d6e2958e424e14b45a93a2d5524c90e70c6470c34428b749c054e710a770992668a728c91424a5638a95b853ad4d3334b78089741c949c2a716e53c056277))))))))))
(br 88
(br 99
(br 85
(k 5 9 0x123142808a1135016894ecd2451d0919125f65d7f29d4309)
(br 109
(k 6 11 0x56d4e4a91e569dc64a02a4ae6851214a5135c94a93a3a2e50166cb42f8e68e83f89a4f1f095a3e7384a4e5355f2659a2432341d7224e7ea134d1d54aa1)
(br 61
(br 83 (k 4 7 0x16c774cc1450147d2d2d9cc426b68087aa3) (br 104 (k 5 11 0x1014ec43e5a1faae9d8b68f8ef1d23eab8a39d8ef09146468774c93acd) (k 6 15 0xbf0709997c97348ff2b14c4857266a129ea4a8099442a3e6b0cd96ade809c4ad8a67713e488408d211ae21389e35a8c7f21c9f5ca244ee12192238a62f9cc84c8d335ca542da3e8f)))
(br 57 (k 7 14 0x10a3d1dd7111e690d34947c4795a44d429d9bc9690aafa928f8a53b91e8727c5ca3a66a2693a02474cd44c870543791a2317266a4e898fe5a2248f254c53488f09c5f0fc3312a3491e6f2fe35a1d42246873b83f51c1ad2e52a1c638fa2cb5) (br 53 (k 5 7 0x18c5321c12e6f21eae8fc4c8491f8983d9d9154ed07378972856e2453ea3) (br 49 (k 6 14 0x1070972347a21ca6609348f8aa3054a4790e5b1122f91e60a144fa7a47912629a428643c7480a7f1396887475134282fac643ae4912950944ca7a483f213478f8ad29c3b93f71172628be699da8cb5) (br 45 (k 6 13 0x11f17c7743b66bb93d1452d93c8d3b087ada96272c8af62ea466f0fc87aba3f131399daee9184e1f93e198a689d0c55d7f89a7628452a2489ab42323c879dd0e1c4772856e4ed3ea3) (br 37 (k 5 9 0x284876cc6694947e128e896b44ad93c8c21cee434eca483bce57b11d23ab83f21e3f13) (k 7 15 0x12b1dd0e5f11c12a3fd5d673793e8fc4c44cde1f90e330508abc8c66058464597c509dd0e25a42a92509a53b11e4750a9d8f4de4fa8c438be143919bc9f898ec1bc2f9a51623c890cc1bcbea350856d7757e468710e52ab6a31fcee2e4a321c7e08ea1e467711c3b942a35b90c48d13508711a54759d2e2849721d3e5b85097c3aa0a94c4c425135090aa48cd4756751e5a3351d8fa1c5c942b727d4653)))))))))
(br 92
(br 102
(br 128 (k 5 10 0x11f4cd130b754e7299a1f2b49c195550d23d2869b2129a2bd2e44c94a6a7e288412bd2e4cd132d) (br 132 (k 5 9 0x4b94e29d0e93abc4d14e5b95ea18b7b7a1443a4e53a8428adf1f) (br 104 (k 4 9 0x90a8d272dcad2ac9b2745055e968d315) (k 7 15 0x8fa4620eaf226a147e4aa691f2d32596ce53f12d24a69266af20ec2a4aa19cc5426c892648b578969a51f2844ec5b47cc63da8c9b2bc57aad2e564a1214af47c5595e4dcb43b438af214a147c2e9132d0c7435384dabd2d4ed1f5ba4f21))))
(br 100
(k 6 9 0x92cec8547c929fa908af47e3b074a43fa3a579428fa9c4a51d8a93b2851f6ea46b72524d5253f51d4a6b327)
(br 104
(k 7 15 0x4281f95b2d43a3e1021fa8e871bd779da8c51e5a295479da7c968879daac358462391eaf02d8d242b124087e87518695583b23d5f570dd23a4ac8c53458872154a22caf3d93e2463d9ba6b17c4394d460d2a347caf4dadc1bc871955e5b827e4699abd5669c9c474fd4851f2154609f459466f57893cb48acec4b64228e3a7eabd5627490a8da707)
(br 85
(k 0 0 0x0)
(br 71
(k 0 0 0x0)
(br 109 (k 5 8 0xd250a2c852448a8f61128b18c6b5385f5195ed3) (br 110 (k 5 7 0x12d5251f1a450a3f211218f8a72dd1f2d88749c47d2f2134942d3) (br 105 (br 91 (k 5 10 0x1092561daa645a5d7756c21ca190a12a514257a5a9cc542e8ca7b) (br 83 (k 5 12 0x44902489cc9717c8b0ca569ac5090235a1c3322a8392e3f13f295152d89a63) (br 87 (k 3 5 0xd6971ed270d687) (br 147 (k 0 0 0x0) (k 7 15 0x2fcb4d21a67651c278f9774287094c855083c8d24295a8b1cc7f082958a64b51f5dcbe631f84d1a4bba14de47c2694242d84458bc6b27e533da5c1352e3729e70c1c4287e2f869214a14b89711d161189d0a12152f8b1cca6215291ccd687))))) (k 7 13 0x7ea26a116c4ed2721cb63484d3f51350a2c912ae9387ea2e0eaf0b19ece6a1a6689a9c1a4a6257233dadc838974cd6e8f94e1cd135791f2bd229b115534da1e8ba2255938444c4e5a48529425fa2134711f31a564fa5e3aa3)))))))))
(br 71
(k 7 13 0x53c950125496a3e89ab489b745391d44d2729d124a90749cab5092744dbac90ab53aaa928e28092a6e8ee50ad4871365856f54eae2bd564f91da381c4958eab2af27ca5105579464fb860e26c7f25449aae4ed1)
(br 85
(k 7 15 0x9289a80ab4268b280a9c4045f4393524d4e4860ea10a1349524cb7428ccd34856a76669372d136931c284a8423abd0e0dcaf21c5311c49d849195b29939232753b49c579ba126af4ac744852a56942e1142cd83b4426d0e8392993ad424d36689124295e49d42092931754ec924a5792649c978093b24ccd6e90a24e669c2932154e26c9ca52e13355ac1)
(br 78
(k 6 10 0x12558542569bacd2d5290b7509ba27d2ac919a5282f8e67741c87519364bc6f2548749c8ec1d5e0eea52bd3ed1)
(br 148
(br 104 (br 91 (k 4 7 0x2bd2756452c75090ec65) (br 147 (k 4 7 0x2d4a91fc8b47c45926af15e9b) (k 6 15 0x1c2a306ea268eced9d4b54951a1c8b14a438e1296929f14639a6c8fe5caf1c28494a046408e6a31ac3b439164d83b2b6979dd5f77))) (br 100 (k 4 7 0x29c8915e4d89b9394e5bb145ba4e89a3edd) (br 105 (k 5 9 0x14e2464e49ca789a3a25d1584b14dd2b46e95eb7) (br 91 (k 5 9 0x13652c0493b7453c814b51f4d94f1272f5793360c6dd8d2393a12c5) (k 7 15 0xa51954f014944b90e226918e72721c97a48471dc49a1c97a3e10eee975789da5b591378f5ac235369ea4c475334552624cba654d493a268153848cca16a1d771138fa5aa4a5c49a6aa725a8e86d4554e4951b1429c476092e4da3e0de16ced2d12546ad12d4da4e8994add12d47d8adb)))))
(br 50
(k 7 15 0x28d123c95264b346491254abc3351d44a1c54a445b89311d5e538c6242c530466c05094d91d4244729da62134d1d5b607b1b58a449ba272935ad476699260a9c43d4726cdd5395e4f96a60853b35a6970d149adea1c1c29cdd2d4234992e4f89311da229c2369a1ce753)
(br 169 (br 36 (k 6 13 0x66c1c80a12a72128087e3aadc69a1c0f228942cd3742449318d9a4fb4cb527e8f93f57b0457b254e23aa7abd4947d3b15ecd838a714c4988ed134d0e73) (br 29 (k 6 9 0x25caf142568eab729c538c6870d34b88e57857b149fabe4fb04bba8ecd3254e24c972bc49b450e73) (br 22 (k 6 14 0x1014d90e4894a8ea12b712d299269f1426892a2390eaf34c84a9c27e0e254ad404a1374b5132c534d093254e29cdd27cb514e299366eb34d34b8a714d0e73) (br 15 (k 6 14 0x5a992890bc9b2b52622cf63253ea707b2854e5793e69a5c27ca24eeb2b7c1c34cb5539a2871a22bd365095a44cd3325014254e81) (br 8 (k 6 10 0x874dadc29a7ca714e9318c4495a53b4c14ceaafb6c325364f89711d5e16a2658264a4c44d2696a3e6327d4e334d114d0e73) (br 64 (k 6 12 0x21c629a22390eaf0299d5330cc66a66874d84da1d263dadcafb6c629424495ad31825a96e699923262680a12a7) (k 7 15 0x132931eca1668cd3c9ba15e17d26cd18c9f6996a266932953f59c4765aa4d1c9fc7d822be9fced49284af64a9c0bc3791d5e6991d5385329cd14fc1c2397751cb5539ba6d93e0f6a72bc53669a697026b34dd34cb5538a687))))))) (k 7 14 0x224a72b50518249d1d2458a09726dba6295a92a2441542aa98a56ce59b2127249542285ba62b244947162a2a53a0a569ba47593412daac84491a83ce63a227398aa0ad1054a729b2b59a26b39225a2539392a58b01)))))))))
(br 112
(br 98
(br 83 (br 131 (k 6 10 0x99d149d2e4a29732524f0d146498e693c743191f398ae3289994757214af32e1a2e69318d5350ca3a297321) (br 96 (k 5 9 0x14756426e26398af418c6811069f0972068a26692ac2732b6a6464ad86838cf4794ce5293) (br 75 (k 5 8 0x15951cdb0c6810c651a3436c7315e8a4091351d19475258691f43e5293) (k 7 15 0x1614944123f191dc1cd434cd138c873328ee36d4721d369e89d266899ac648fc66954389935d126398c689a04f60cb7f0bd472a699a267b1382d4f66b57490a05472b46b3f0856c5758c8ee32a7a146db27c7754c42ac2baa02db8ca66cfcf6511363bac29e8931424cd157121b5b13a950a36d93daccbcf74d)))) (br 87 (k 7 12 0x234811467b1238f8939f88610ca324d1247cf62a645ddd5b4fc7bcba1c5cd434bce69189f4194f3348747d26970f6999362a68725d0621cb9518834349d1461d95c1da1d27570834cc99a4e9a24d824a52d475099183353d427269332d639fc9cb7ac2329025c8a99cca2dbcc928a812e642267214f451cad2748e1a193214f63a1ccaa89210d4d0d2e64b07) (k 7 12 0x9493ab522424d2e9f8394fd1283849e967b41c9b5aa7c26c96a7612a2620ab53ec110e37a0e4ed072853e4bae44fa1a9493a2ee2c9367323294a029d5a94759c9f41ccf9072268e871424fa5d72a31324f84ec1d23113175263789320d0e46a5c4ea7d5a27451d0e4bae54612e4fab582cb)))
(br 96
(br 83 (br 73 (br 148 (k 4 7 0x5487d279133d69427e2c79) (br 134 (k 5 12 0xa8a928c949596eec5a8b21267132925487d4495a8ca8f2d226a3a671d49441d92558f327) (br 85 (k 3 5 0x4941ce329cab489) (k 6 15 0x2249ea4a732b64287a725252599873968738ea0b534645684f96a0fc648914497324e7451611e64a5148f6963281)))) (k 7 13 0x1573f25a9ea0aa54a44094a4593f49c4094b1f4bc8b3d88b2b827b2c99a15564f9cc4bd270fe5aa48b6204a58f835a5e811eca557a0c1ac7323e9b22c834088fd4d3f26c7b4c90d4154a27e93cb53b0b611b2d3f132521068127ca510d4154a4f96e5a4fd2d43c336c6bd8b639d84170b61682f771224491eab9659663)) (br 77 (k 6 15 0x4b54947c4a50d23d2651cd615a9355912670934b51f224cf970cf87093559137755caf2762669f8e6af2153b4486b308fe157214ed330b2abd4990c351d495268fc1c97) (br 101 (k 7 15 0x47d445595b3d24f2908327e0e3392e89091225565695e5288905c6f2153e391b62791e3190c398f64195e479345592e4a93e5695e5295c43d2e4f87d3351d2b53d4b52913f1941512610912648d4a497558ab2055a18d134f8a92ad1e7f1254a55e27d72529d44291a478fa4486720c6f5692a4b8894c93e255520a683c34952b54a93) (k 6 11 0x12d095a0ada934ec4f89392e39a523b24e8f4989727cd6af1075792eb9093ad85224d0692842c852f06b909a435abd72ab))))
(br 102
(br 100 (k 5 10 0x24f3f29542ab36cd310d4267e83956a722441912928d61cc83c3450a754e23255c1d36af) (br 86 (br 85 (k 4 7 0x1010c33f56ca524f23119659255086942c1c97) (br 78 (k 4 5 0xde40a244c8fe87a5d07) (br 134 (k 6 11 0x2244fd12494a94ba4693152691266f12e83a46db0935794e4da6444a0e91a04185323fa0229ca3585015e512a5) (br 64 (k 4 6 0x26c9ca5a2253992a034527284a4b61) (k 6 15 0x24683c6449164692a4448932bca3348de484a1504d14e53d4b519425324f44ca0b2d4e4894250152919405091bc80a12a5be94541c8ca1299b78891bc99296c273))))) (k 7 14 0x83a84572328ea74610c6832544850749e7e3189e6b0ba52926a709d1526b65a4a49d1d48519494d13b849a948d4189d54c2b6a52661a408ca4eb45121d48927426556a9b452a1254093255c1c974d8811024c94b0d24b532ad010d1248d1999469d508a114ab09cc27e9341c974a9424c8592654b0d1b652a754eaf)))
(br 100
(br 92
(k 6 11 0x474551123fa049f8ab9194b4759c486cabcaa2495194750d4492152cdb308579430d1f4ea4353b071166993e578ea4ec9c8e93f41d5e1f4518f942a7)
(br 90
(k 5 9 0x93579465593ed123a8ca7e36a4695157252522ac9d8394a9b)
(br 84
(k 6 11 0xd10954990651a9ca2a8249e1249e0a28b274cd414ae1a434d194cfc8f8ab2064a4f4953463a829274ad1d86c1c93a8e226434cd26559b64946da855e51c8c3e8b26892aa5)
(br 83
(k 6 11 0x12f47c1654b47d122f8a35b11a4e88d5086a28c73448a33f126bb87f0712b4850586942a504494aa1398c641926ab)
(br 82 (k 4 6 0x32c9526c852844490568942af) (br 81 (k 5 9 0x12a4191f0727e83a842748f2ac9327e0e238772ae8f32caeaf) (br 80 (k 4 6 0x49c6741c41c89829276d8d6af) (br 77 (k 4 5 0x41c838f66712123f05838eeaf) (br 87 (br 131 (k 3 5 0x2ac9d52d3d2ee8f) (br 147 (k 2 2 0x34525) (k 5 15 0x1024190a449164693e4e8d31cd1e1474e7727f970ef8711c67))) (k 4 7 0x3fa4d3b0952760e9189d9f84e95d12cb))))))))))
(br 90
(br 75 (k 0 0 0x0) (k 6 15 0x1ed4d24b071458ca524fa9a11949a3ca383ab44093aa72944f89f26ea613f49e0e52936934ec4d9a44dabd5647491c653a2cf3f535272952394b4496a7657a3e41ca529da6b90b928e0e3d94adb))
(br 104
(k 7 15 0x2529320e4ca747f27c1ed07358a541d264482267e27a1c4715c9f20e6b5186721c9f4e87b24f073faac49d0755aa428e991ed671124ea1d07519074f835a1c5749c41cfe54b2c3f9126955936b90de48d2f47d0e14641a1d7b1124e9deae63d7b4fc9f938752249d8392347c4ed5c15b3f54c4f22d0f772472721a3a93b075c926af)
(br 77 (k 0 0 0x0) (br 109 (k 6 13 0x4b452a9c4394eaf12a4b92725ca75085192242a042bca3a29127354c4c8d28cc3429d2e91ca444a529d569232bc8f54844a0ea324eaf23d72cb) (br 101 (br 92 (k 7 12 0x2a41be0e18c4f4384398caea3091a1d279faf6a9abca990e938a3a3a3c0767f1ac4ca249db3b46c78559fc89276a610e3d9566b2249d9fa5c4ba8e8396749d0751ca5b0883a4f5924e83a04a551f465353f295070b8de9f) (br 86 (br 145 (k 5 8 0x8693a94929d19dc274ef8f27a26a5230897544a14e9133f12e5792753) (br 131 (k 5 12 0x143334ec4ee8ab7aa699c94fd4150d15e99a9f2127292a7a4e8991a4a986c9c9faa71f) (k 7 15 0x93c25475e4508a296d65390af28d025593a585795af5e2189493a7714e42a7d53ad93b2cf4d54d1fc9855a9d8355f0a8909d3baa64a55d4357b59d5310c51a6ddcb2886268c24e881274ab53c9944cfc436d60abb389c49a7c77adb260abb392a5489c4392ad1aa63b28e9f13a77c28558776763d531deee2c689d9c4e8cf3b08990a3e94d44a19fa5c272849ce8a47d33a992149d5644ca3949292661aa5))) (k 7 13 0x83a467f244b3a7491a7f2f27a4a89f8291f97abca321a4a8814a5128093a2842ba0e8921a44a7556a50fd4087350cd3529462049311220a0ea555a9c27cd62e8a14060a4a92305c519269712e672669f8bbccd7b63d3f27c6320e4e91c1d56a9))) (k 6 9 0x4ba1c8f1123593aaf11241c894385b31a9c2849d838da25a86a0512750af224a31ad027b0f68391d4852e11c6b518972254e9921a9ca524ba42a5))))))))))
(br 109
(br 96
(br 87 (k 6 13 0x8f24cad2e4137131cd1235a4649c9c3704f9ac759391c49a4667086918b55bd774bce649a5c508eaa9a46b7) (br 91 (k 5 9 0x22d32489524fae452a54628d220d738f9052643f1a45347cd69b14a29572a1) (k 7 14 0x2951d24e50ae42164f130fe17e525c8931b89e3784989d3e47c96a3f272392915b0d1948f3383990649a651d4146383a6c8e8a14da5c9394254913568828c6af93294a4c831d54a5c883ae46f4f86725d1ecb0894c8ea948c592a4dac67f1d54a29505325674a456ace4daae9f8fe47c7e2627c4a62699a6e4e0f2a4a7cb52963ac7)))
(br 92
(br 148
(k 6 12 0x49cb723c9b31cc913a2b6b64059b5be9a9fa471f23e692322b49b4658e49da72d0c93591d29712534ab4924e5396e4fd2764abc13a89a2453464ad638ae578b1a469f20c39abe4ecb)
(br 100
(k 6 11 0x119434284cb2be1ab68a76693b5f09b8fabe2750a6598c428fa2e9194559a495154e8af5951932e1a750852bd9a84a2a2bccb8693a99)
(br 82 (k 6 13 0x5395b2d90921a487f27682146a1a265b56602849014551d525092884094f210734d8a689c050950840c851d5ab1c29c6928cad9094d47612d3) (br 142 (k 6 11 0x4e52113951d0e408c7319193aa432310e4f93969d021968154485244ea196815ce43071213ac544b541145499c8811d6434d) (br 154 (br 52 (k 3 5 0x4646695b2149501) (br 46 (k 3 3 0x4048ca0299) (br 40 (k 4 7 0x122cd3ac65094944ad4fa695a2fa7f01) (k 6 15 0x1514044269a91a0f7124a8ca03590428ea62aaacd1f4ad90a9228acd1f4ad8ca124fe02990ea4b44cb354d90aa2a0a2aa4a4a8492d534ad808e440712ac9214651529a2fc053245)))) (br 160 (k 7 14 0xa329c91a0e8aa1dc51074fd1543df45bd2d90a2aa19438494558d0953c5f80d346595f5f22a4b5154348ab34ad276ca1fd013149dca9214b51542484c069a9914321e9aaf89d233014c9144051549d09a690d2294dbe896c05194c9444269a47ccb2bee2af896c8d074c97443abe3149d4053269) (k 6 11 0x2b6436551483aa291cb444c3496c554921a96a2b394045656f50cb7a87732b64296a2a0f72d8089cd5569286134d)))))))
(br 100 (br 98 (k 4 7 0x12341c4da2a83a9ca31cc4da3ab5) (br 90 (k 5 11 0x48abc7f20ca322636a7e93a3a48a0ea72949fa0e52a6c95) (br 84 (k 4 8 0x82a3294cfc9fa532748c66c1ca5) (k 7 15 0x18d1328c899471f28443525226ae33923938a5afeaba4e8faee8924f151298ccfc4161a4ea954e14abfaee2267e69d778fa9c671dd1e1d5052b69194a771134486b9f94aa721a4ec9d4229d271dc93c5536af)))) (br 132 (k 5 8 0x9394e254a152b2c9b050a04a71469d57b34508a128d4ec704ea654e5091212e91acb29548e6c5) (k 7 14 0x434b726cc73145196e578e6cd11326d5a5790d13589b1d6a5b8b569889112af31ca7669414d453c4c9113246b358a4145babc4c98e46b3632a14a48e96e6595e6691e314a52bcb534cb794aa412e4328c73578130cc431cca6aee9fab62612eaf5490d1124a9368114aad2a59a698205365494ecd5b82b294ac63ca255a53a945692d4ceae112ad8f99b136384bab4a911a3ab358b01)))))
(br 100
(br 85
(br 87 (k 6 12 0x9e6b2252523c0ccd6b932c2fa469d92b8e875474a35c8b966c1c13e9b23ccb14666ae60e472a61fa7e4f99c90a5e22e0a668cd4e8979cc834489b33527271535089589e6b5c936b7) (br 101 (k 6 13 0x4cc9320d2312b631a2828b59092a14f210cc4f1ac954894618c4f39c7418ef6c78a7b3aa651e7ea5123938ce05e731fd1924d4f09097d1cae484951d60e4be4eb9) (br 80 (k 7 12 0x8321255050a3154a99f93968892a4edd4fd237e91f091278289e8490935a6c4849e359075192ab908b224aa5153952453c260a1d48b2452aa50c741e469794f595730c79ca1e90e049a9388c9372e31c6749c93a4c3d906a79f84553d90a72849fc41a9d4acd) (br 66 (k 7 15 0x66a0a94a42dd1ba9eada4d1bb49164335ba4967a7d11da4a4b190ddab89b2969292a328303ca7c3cb1d3652a2449d63425368f126424936e93a44a541d46b90835c8702a8861a0835c846241c751fd3b2dd221fc5b9ad02b9) (k 7 13 0x60a4a58d371d04da24ba27a5e3c93a4ac9c4f50f49cfd8eb442de42b8aa2a08d6b91ba8c890a0b4946525375121e4a54a85ba6c3aa548e9faaca4289688b75ccec424cd2d4a55390629d124792a2444a946a512a479070968840889609a2c789c489ba449824f0e633a0e9398ca4aaea3a0e93cfd3693)))))
(br 148
(br 99 (k 5 10 0x7317d674fc5b94aa350d130a344d4e5b9dc28c9d5c94a60a1458cc68996e918b726d85295471f) (br 91 (k 5 9 0x1272e4a7121a7ace93a0b152769388549d362154947d72dd2126e9728fc8c4d9bac1) (br 147 (k 6 9 0x765c936a710a8f99626cc549891c851357954869ba51626304dd978f2811593ca5f5d21a22aaf1fcb5689bb05) (br 179 (k 5 9 0x9f32c4cd3f4be7621a89a4e920fc52a4e3e29596a70dd4fd525a94a77) (br 83 (br 203 (k 4 7 0x22a52abc4bd5f8125ecb4fd0f) (br 195 (k 5 10 0x4f5194aebf3b4fd0f2769fa1e77106898f649946979454253b9fabc529ba60a7f1f) (k 6 15 0x13390a5e89a0a4989332cf251d7cc993d44ea6b1953a5af69988b5ee5f775fc529ba6096b56d7bbb96b52faee3ac71f232464dd9dac6ac94a849733f1270f23e3ba7a8ca56424b99fa1fb7))) (k 4 7 0x4bd964795d1ac8162936af1466e936a5))))))
(br 157
(br 99 (k 7 12 0x14f1313a2791f5394a29d823056a630951c52547d6a47d721dd5316c449cd4e7b0d2428a739a269f0e6538294b6a7318a727e2660a2c0fd120a2890fc9e3793e27d3a3a8ac9ec3da867747ca15394aa3286344d391d47eca6689a4fb755b1d546b7) (br 92 (k 6 13 0x59d59334408be4593635913116aca8cf6146119ec3b50c7e1ba9f96cc64fa9c53b06999a7271591fb4351a9626d2a66c1ca992113b81554d18a8a793ea354d3310dbab7) (br 78 (k 6 11 0xee93a0e49abca3294134cb31a266991334ca357a9c539261cd365191357b14a89a252ad42862a335bab7) (br 64 (br 169 (k 4 7 0xb093644a56a719a69add07) (br 183 (k 2 3 0x60a2ab7) (k 7 15 0x4fcdd3046e9075798a5b92560d84579466096a732128c8dd20eaf2326eb0460adcc5b0a2bc3089336b62dca96e8cd83a2bb52128c88b27d5749d072a4dd314b7306c3a70cdad8cd839828ae6462a322255537519344c5b0e2c9f9ba6088955525344dd2dcc1316c37d))) (k 7 13 0x2be48533bbace9fa9c8a96a7ea4a95c1c3f4abc4eb624eaf2a4b59f8a92dc896e818d4f13608dd1ecb5294465252854e65b044fd2f53a4eaf39854b74b72d44754eaba8e9396ec12945a29cd31092954e1ba8e93a4c8b0932954e93abcb71d9133f490a333f374c12949345)))))
(br 130
(br 99 (k 3 6 0x8f942a7294c123eb5) (k 7 15 0x32c9b21a83a8c52a2a43553688d111f0e1ac9d2ae8929515509363389b27c330fc931a31d3360e424d193abc435279fad26ea0e0e248cf4a494a83a2aa11459091347507a4c34267454367e8ac655ea70a8ace89436929e96f8c92768ad49e82f357604a15399739869ba334cb8cb043753a2be1ab7))
(br 76
(br 132 (k 6 11 0xdd464950a7456324d9455bd5350abc375152754ec50af23ccb2b9364f92b26e4e146a126caf53ae45c9454f5ba4ea2ab71425b8a7294eec7) (br 140 (k 6 12 0x4fcc15396f450fa16eaf32e1a32c8559d2f4eae42bd7386a3e4e98e4a8af2157231d42cd0cd276ae33ace3349d5397263c4c5453391a0f1d) (br 144 (k 7 13 0x8ea6c629a2910a732c9f609466296b1303ac354e65829e2647c3486cf4fd5095b68abc2848126d5e15f0d205825bb345b8fa334fd5093f13faba4e8393e5bd6c5bcbd5e5bc7d8f996b9126254d12e4aaa5) (k 7 11 0x1492269394b3909156551a298f3d504514953069216ed10ff5130672306831d0cda993a56d13254cd5c8a11dd8f1514793a2a918a5979154bd2b9c9398e92f5851d23b39ac91d2dda219b234e52f15f2b476830d))))
(br 58
(br 175 (k 6 14 0xd323cc71528516a4d9469314e5193663a84539425c90a4d98f730a1c85334bd252132b5cd4e26c8e12d5d2046f5ccee1dcce28a5cc845c9744fe4284c4ccd93abc48e1268a7244dfa869092e632cb) (br 193 (k 6 12 0x2d48f344dd314b7182529528514f731064793663946a119a8987716e8b5ed53ab8b715c67a792b9392753ccd83abc23cb931ca3909457e863c8e128cc7c5ed535794a84972cb) (br 211 (k 6 10 0x21a8cd8491344c115e9391966d0431d452a965c48c72dee635c845167286a6a92a2a2bcb949ccd9085ca7b13172cd8c85ccfd691b45cc8d153761371) (br 220 (k 6 11 0x15954491584d130450d45b9b12434c72e4aa44ccd5dd09514d72109b41e4a86a2a6689e93662c9ccd2e642688cd8c9694fd153761371) (br 184 (br 132 (k 3 4 0x62abc40aa4b9) (k 6 15 0x26aa8a7b774bc670fc9341cb7242a0a724355f271fa869374505729c9fa2b275798e60945305531307d9aa8a928ba4e907284cb869bab91264355ecd)) (k 6 13 0x5649aa3361232911ba8cd442e48cc254547d464aa4e3c91966d044ab44c1172638c7aba3e5dc931bcb7b985961aa28e655c484fd5e5ac34732ca8fae6b931c7e2e57723f1353d09514d721))))))
(br 49
(br 184 (k 4 7 0x31492a3e65ae4919ba83aa43354ec1172b5) (br 202 (k 5 11 0xc71071deaebfa9e93d245ca145ac7c83b2c608b5314ee304a94287944ccd28d26484a344d975f) (br 211 (k 5 9 0x19a771468519a51a4c92a1ecb0b92d4a9519a641d0f5393e29d9783) (k 7 14 0x31cd318ea30c7ab9dc136c749cd35c95260a14539460fca32d58f1f14e4fa0ecb0fe628a92d4c53b84d9a6b92a4c14285394a849529513f4cc9553c4c7934c608ca69b34a34993949d2324e84973512125cc9493c3d975f077aba4e878d327d0a2463f15c6f5de3e14f5743d076589d314629dc5393a5492a3c99a6994693172549828522693b2ebfb9))))
(br 175 (br 22 (k 6 11 0x27cc728caf314a719a314aaae8cba395c2bd3e52aba4092c89a125299a57a4c6289b44ccd2be1a39ade37453b068a41ca75c98e3f) (br 13 (k 5 7 0x1a69f20eaba8cc7196a724e1467b12ca553abc2a53e5195e26cb95398e3f) (br 31 (k 6 15 0xaf30448d526096a578c12d4af0fd141175759573a2924538d2578ec102a755d5e5a95d6f15e7311d539464d8c13462628d9a08f270ae518ba4693f4ac3b3da9d5f0d0cb4f9a65195e53ae45a94ec7) (k 6 12 0x24429d9aa929432d4ec114a48ad427d4265ae44852f174cd9388e1b8ce3b8399467b09c5709e66a4ca553abc5090ac7)))) (k 5 8 0x12154460953132a629e2693a8aaf2929ca1a8cae44492a6e972cd095344b99fa4632d216ea2b09)))))))))
(br 85
(br 99
(br 132 (k 6 13 0x3745f0a79d8a354c4d676bbac743ab95f919239f9438786348e4ecb09b29d4a0fea54d48d4149d6887f4910e4ab76c88a59ea0a9092b496a64949ac8453a18895185f65e46a1) (br 142 (br 104 (k 6 9 0x375414a51912149d0f3f5123fd2456521448ff2d0ea21cfe48d434f5074493350d271cccd21cd6cb) (k 4 15 0x34a5265ac286a7a5293653866278d63ca0ac1)) (br 102 (k 5 9 0x1ac39a9c1ac7590a0a8689c9fe5ad108d5085f26ca7275331924a9392d52a0b01) (k 7 15 0x95c052920ac110f4fe429ca5260a32294fd496c60d2c1344a122a90a52a599921a18d130482a8432e4294982a521c86304d1294c62250551cec65a9242942174331e480a554a20ad14a5014853632ed14a4448d701438a4b452908765942a4c072614ea53052911543542a4996d11966e9824a693019986b4152160c42cccc6345293064727))))
(br 101
(br 132 (k 6 11 0x1535ec9f891cfd53aba1c43ddc671214a67e4fa5c0d66313c8727d3fb196364d4956e4648d7bb9c9cb1aa61ce8618d26a7) (br 92 (k 6 14 0x4044d41793923438751860e1fc534ba04892a619a9ac650d4068eb38ad15e4e1467f2260e4ba644e52a5195366ace25d072c28990c742a697b3a4f2910e21cea21d12a5) (br 142 (k 6 12 0x13d4169241d3243493d26b220e9952682d117b09c4ad4c4f6893f391a3290c647a5252891c9d0768c8441d2768a52a913f19) (k 7 14 0xd12252927e4993e99c04435a2549822649fd060258d2394a444bd974350f80843ab3013064241da24852f43d234569e21cb38a60992621ac63b48cb1a4663087256c73f93a94bd8d14050e3394f48d3b8392e20d7b2433f27e4eaf2b293a0a9c84cb12b4d05594e62a92850d6539264236b252a724cb464224f4124296952a524f058083192e9f89e994d429cc627c1632cd))))
(br 104 (br 80 (k 5 8 0x23305294990d63094aaf1224d95e52adc891274d8fa2642741c8d6690557921455055254ac1) (br 87 (k 7 12 0x20a5ad3c334b923e7e45ddd5f4bc999294ad0d5a9592e7214bd724cd9b270d63d88699866519264d44ab34b94392b93d5cc68b252a6a4153b6086b2759a12a439d573070a98ce4390c5f4cc9b0470bd16833a88b49897a4f2b1263d93cd6b7) (br 73 (k 6 15 0x4649905349d2a418be25483438fa488dd4dadc8941c8f1222dd274d9054852f52893a0cad1f59ac103b13d7b18e3a4a64eb5) (k 7 13 0x879fb1d12f94b4e2dd23c5c9d090a32b50e1b8ae4760e9399a6093328d6f3b09b3f8a1df56f35912224b5306935719a2e49b1215c96a5bc7441936cd10727136938fcfe334b5132b92cebe967aba1e83c7439c9cd62523746f26cd2b9305132d)))) (br 92 (k 7 12 0x69214a12829fa8616e69264a5a4839916a72de7655d0f41e5a4a53f23d5e50c8418d3216f331cd9350e522854b2f12210a579426b04b8c741428d2509fc7540829c611d64284a328512735abca14c86365c792332d4ec6906b26abe3acd) (br 90 (k 4 8 0x7d225263495e9b37424d36ad) (br 91 (k 6 11 0x14154521204912a42ce4f35a56a9906435011f52613611a4e854ec935387912120a0aa550890b35bac1) (k 7 15 0x348b2a52644cc6450c2440c0444a924ca029489924f2951429e32949674fe4f050934ccf536132469029ea6cfa0f27d4348f25280a723cab49c93220a86c9d0129cf215b2141482a15289391a15d4a4ca0ea110750a0c7d282908fadd0b29c85d20e3240ab44c8ea4350152a9d9a4349ea427d08524d36890934da3c4b53b90921a4a52dd8eb042326b1350129542294838ce9b25d82af)))))))
(br 91
(br 99
(k 7 14 0x3a8ff2d284968c18fa2c969422e41f9324589e3ba6c4d9aeae0eea3cee1e4a4a7430a128e878864a46709b145c9d49d18a4e88d361372d28477299152b49f2e519404a113e508fac135ccc21c7761d6f23e17d1d770ef2745c8c4258a8094a6e84da646907e584be299d42673b0dd028ea526b27572374b9508814a4854148d2848eb15a2a3)
(br 104 (br 92 (k 7 15 0x14ad31ec76144810fca6215067f2021025490a2ea8cad27c8726e5226e6a0dd51a673b4a4878e8dd22a94c8c1b62a27e466ea8c9b34c42a0d326b14a489365482190b434ccd39d89390c7b17c9b1364fa0cd357a3e75) (br 134 (k 6 10 0x14d4a424d3282a52acabc9b08b26e4e3f946a50993747bac92d8289921c3b9367552b3449d269c8c148d272955f1d) (br 169 (k 5 8 0x96a7284a02cd23b5952c2774f47c659091f1950f29) (k 7 15 0x105405595a47922a7ece509149a7a1e8f84f938b393e95d3d0f36ed1b1ebd93f27d3849a8d2f1094991f3ac17164250f4bede23e7512393a3e930f8af245590faac9232722a6ec74a54245a4bcdd34c8312d41d8d4348c77292d29ca123c8519a63dabd0912d418f651a96525714f4bd1d94849a47299399a65)))) (br 96 (k 7 13 0x349425310d230ea26457a7d8a82852932b94a84cae5ba2e5428309f41a9c2532b15e9f419ac0ccd6244a6173292444d418fa528b91952a1f5ba10b2753a2c234993033b0f227a7b296296f13f3335840a0d4e9b18a3e94e4a9ba8c857c145111699868af13e40a1a9b3765293) (br 102 (k 6 12 0x534ad374a5415022955301264408d28cc84255014095309212908b8a763ac85254348fc250140995485b95c49cd34464f33b8e8518dd4593621276969198f89192e6b57d5532b9) (br 98 (k 6 14 0x8e87125e812465212a97a05611c4a39c821d5e9da3e42a044ed028f9149da3e579d48aa3e9990ae44c91a8ca840a651a5d7247c9757a4e6ec04488914ea0250850a64511d57309) (k 7 15 0x294af40a1b211428ec64285ba4895f0114a2a6530922a6e89dc547b25ca0a1280d3502274ad2042b4d251174489524e9d652375158e845946972424ac54dd4c83fced2d47c312141ca84431343f95a5703b3f984a72754ab9))))))
(br 96 (k 6 13 0x9f26cc71064a9a25691e948a14b9074d95e931026391e4a942752766892a5091348c571bc631cc7b639fc80839605454767a406b2566d2434813c90d254a14c84126c1c9064b8f2ad15e8ec3652a7) (k 7 12 0x28450b2d29044ab59648b4c6591e2841a471264ee4fb2d5f0115e5193608f4487727ceaaf65b4440509224d16592aa9099224a180952204b3a4f2968894b44a769ad41134c92250a9c65936b580a5222650a9e121fc7568946c7))))))))))
  · exact (br 143
(br 91
(br 92 (k 7 14 0x7d34c4ece1306826492d504e1a494d2cd2384941515498c8a3ada6695b7b17e68d26627f1234ba06519030fa2aa5c95a06a3618999fd1b296aba5d964ad8f59d7b40da693296938c38d8a3245a6a712e5156660a9a9193349e624662b0112e4da06256cd40d5d2b52d3f5a6b1) (br 132 (k 7 15 0x29a51d242469b4119a2e93a46848a744d90254bf4648da5d2352a254b1268912c97b3116d33491989f42749329d2214f31455622cc9748dc2ad0712b4cd548b370c642b662525262b55d589764c62ad1) (br 100 (k 5 9 0x45427587191451f4c38cc9c4889b30c919e8a8c9d333e9334553a5169b312568c8facd) (br 84 (k 6 11 0xa08aa8aa62c3244b129298ada7e8fd4b5a23f542167414b440ae73156b843f66270942c133430e4e9da8a115b8a56a0a8ac3988cb084592b59b19) (k 7 13 0x282e13344ee8a8ac044c4cd589422c4911424970848976e14c4c3688d1284cd2c4bd3cd24284d0b1240a82c1b69035268a26cc198850c9d31404fa28a9890ac1404ad2d49d618970923093d094f29d214d12d429d3a3ea8441d23b3a0695ab42067ac17081951ac15259b19)))))
(br 99
(br 109 (k 5 11 0x29ca128c98ad444d4e5197a50b642d6625ec241479fa0ea74c9426cc649898689b0498c04ad) (br 97 (k 5 9 0x304a7b645395c6c9825d1829895a15abb68a03230a4a32a72ed2a232952d499454a7599a2c9) (k 7 15 0x20445613475acc9192a09a27d1628c8fa6099331283272444c5022cca36487b32ca12f64ee4e46a32b328c7ea4f13a392709b23566132b3b994689d1ed608cc9d313356747afa1c2124899a89d1d0f532d66485d3250e63084a4e89a638f60d02d09091f49160d924c4c922a83df484976be58c98d4c4db4ca3202a4c4e8e9f2124059a48a2626c9141d3e15a589a30924531404f723)))
(br 111
(br 109 (k 6 10 0x334bf2d43253626c50accc966c641129b9897e27a35a2a44a6cbf8cb042b4792059a4897e60c045e9225f99309) (br 145 (k 5 10 0xa4a32e1424cd44c5e8752c49d24dc24649366a26b30649229dafe1266a26a32c63992689a0ebb) (br 151 (k 5 8 0x2ccbb28c9723298931534b3848fd89a4c599765f9574998ca689328cbf9892e87) (br 157 (br 67 (k 4 6 0x16a5fa4c5fa6c97192bbb1eb1a8ea3) (br 49 (k 3 4 0x17715cc931e93a0e93) (br 43 (k 4 6 0x147109938ad2d4bd2fda693) (k 7 15 0xb52f48116651dac51b243f16693923472cea4aa617f13b46a9966a761c7741c4cd6727d3809d4fa761d672fc7f1dd0725c3fc79071a73f59cb3a3a4ca383f54e3b8ce4ba4e3f9a65f89c304c953a4e5f9a63f51d264b)))) (k 7 14 0x49d76732d63da8d032124b854a9284993a706489f4fb753aae1933153d45839492622cd492a67e96b84911499fa5acd0ea5267ea0c245fd759f89e5f96669c9e8ec189729d0727e968b398a9e8498393d1ed693)))))
(br 131
(br 109 (k 5 9 0x28298b86b318d831cc5ed365c99a2828ca62bdacd83939fc98922549926c97ed3) (br 105 (k 5 9 0x99b8470d14c92a264a8f311935f49cbba9e49cbc70a4e7b) (k 7 15 0x1c266a3693a5c25d72649525ea7c51d26276931fcb78ff234bccd99aae13e51d273f4b8afb84cd8d864ced6b93afc99a5e49c9746d263359641a9c12697a599a8da4e3349746d275facca394749ad697a469399abb)))
(br 95
(br 109
(k 6 10 0x8751ca70b344ed6658c144ccf272a22631330e4f5719332e4e49eae61d671972739ccc44a2a919830320249cf62992715ca7c991e4c6aed3)
(br 145 (k 6 11 0x19da7119959195467ea3346a9ccc4d996499870313689aec5da0677266ab8ee819776713fb5a9a7ea5e27c935da064fcbbb38a32ec259ecc324c98a5a3f6fd2faba5c4fe9abd87b24d13aba5f47) (br 97 (br 100 (k 2 2 0x10314ea3) (k 7 15 0x12725aa08b9404e16152e59436d4e7e225013456649e628a95346d8357d2f127a0aa697abf6bd98989676bd0880972972368759ca7c79749e9668a8d1465539f92755d1b40ca3b5b1e6f0c2a0a0211309405221b48925cb3709a293)) (br 151 (k 5 11 0x15d5552d2fa29f1e43a8e499934d126970b1324d184a7634d337094789acc70a26c11a731) (br 157 (k 6 11 0x49a2ad30f615c6327d46c9cfc49abf274cc64e24a4a2a24e7b32ca349b1e34d3f49e8f750b3939264fd476b) (br 79 (k 6 11 0x10949afa46d932719240a1d9729a8aa82a4a7b670bbd393d4b63634d1e65947471924091332ca3a3ddc51dc298a2753) (br 163 (k 7 15 0xc9b58bb19b4625accbdac77354d1355c89b2c84866c25011a2609c319324da1cc9b21d4f44cb3a48d346d57afa4c44cd34995c1538d9fcbb59851a273f13d57172bac9d266f11b3993689a4e55d2725d0e7b) (k 3 3 0x55c69a9c97))))))))
(br 75
(k 7 13 0x2e49548c5c90e1bc8324dc293b2ca3865d1c969d8ba49cbb49a46b32445d8f6a726c489835052f237533793f59d874ed2749a46276b8aca9790149ce137df423eee2ba5e464d92e4df6b24e9353b0c399474ed2f32d264ed2f1454c6a66f24d86384ad1667349c9130d3ed3)
(br 71
(br 83 (k 7 12 0x7f0732453e1cca3c9d26d306d59aa6aba265186f4ad6b97840992a38cca392c89d4d3ebb0d32eca33787f28ed62587eaeca3146d932d920dad3214c128d26c32322f986112c32cc6197c84c4da63fb6cb1) (k 6 15 0x51c585135367e81ac62e4e19b8a399c19897870ba64cfd0e424e144c753baecdb26ec3075a3b4c1a6930935d9866f204c9afb062cccba3c9ca1))
(br 67
(br 109 (k 5 11 0x7f28d030c344e4ea5a0651d84bfaf6b5996ab8b9cfc9fe4c7f213875ed5726eabccd4630e4ea7) (k 7 15 0xb9324bd1031cca340992bb8ba25931318631cea697aec51851d1c1934d44a632f5da9c8d9462ed333f8989c2bba3a760468cd53175774712c544b14c576c94f926b30b92a238c6501384a5a3627be837c9d5752cbb28d1b09ed64fcbb28d1b649262246d2cd151468db253ec3))
(br 63 (br 79 (br 105 (k 4 6 0x4732c899c24899c77131978ce8d996a7) (k 7 15 0x28e91a6d371dc7358c8dc9c46e6e5fc2b46e4ec3226938e63192f61a9c2b586a31363bac63994e18e4e49c7729c2b46d2f61acc7b13b49d722cdc240d1b49ca761b2ca38b31ccc344e4e29e6681946db)) (k 6 11 0xc788d89ed61a68db248ddaebe18d5324f672cc4c6d6c7cfcdec351c2cc61a266f63d479f86728d57699579993344d470ee4edb166989822ed1b34d872f)) (br 59 (k 6 11 0xa32b44f90631946b58b5a36bb0ba44a8c7361a9ca10979469f5ad76b30a3aefa7109a3c6ca34f851a36a7618c31ee76d30ce518abb4c69c9d4edb) (br 55 (k 7 12 0x4da7ebb32cdb1234bd766d9a66705ca26671a251cfd7665d1c59992589524a95a46c2b12631a8e675dd762e5b646d87271015ad7d326361828ccfd462628ab0d472cc598ce9f145448cd385135994798cbda6334e127cc36581b4fd05ed651b0c8d9974726219a70b3e7317d13599832f5d93344c33aaed314d57d372fa8db6a7) (br 51 (k 7 12 0x70a7c5a95a5185c9233b17c9b1225566689c9d4edb0939469f6dacc2fab68a8b56d96636d5331a5e1c22eaccc932cbd4fb4c1fa8cae42f8e64dc24988a3b469280c4c4c43344d9b12e8ebe926e10b924d026497d5468ebbc9d3ebb) (br 83 (k 7 13 0x1264f97d2276b32636c309311236b2586a3966a32361faae4f8cb0aca39d88aa4cb31cc6ba38c924e5e0da8aa4c98a2ac961b4ccf936c3a8eab85617248cec334b924676630dac31ec9b29a4d8f69997d4655e4edb0b32f8d6398c65ac3eb2586bb) (k 6 11 0x4d92a59b4c29946bb172cb1924a829a4cc9618d3598399a6239ec399a77f6d99666c471729318d1b0b9a3b2d7730d772714606e5f246631ad6f4fd275d9b737))))))))))))))
(br 131
(br 138
(br 108 (k 4 5 0x1334dd3b464a09429da3327) (br 140 (k 6 12 0x4fc3f8daab8b9346d263cc541524285366ba933d18e9f8c798a933b46c9da922f57d5ca4e5b4b74ed695259b33) (br 104 (k 4 5 0x35c54c9c93a6ea9d4496aa63e8b92a55b31) (br 100 (k 3 4 0x13b544b68a166cc4b9) (k 6 15 0x38d2489122303475959d4ee5a16e9dab491d69654ecadb684f9236d284fa2772d2accb2859a22c8525cd35eae434cbb5caa48d04899a891c4a998836e5b3157572c1)))))
(br 141 (k 6 12 0x16248b453d49ccd3242eccd999ae9ea4f1917e4f966659a6c196e9193d504ad4653a58b84a3aeeb5aa68ca46a789190e4fafcd370870c8e4ed9) (br 140 (br 108 (k 6 9 0xaf926998b331e76918b30e6b1b6c97a8aa0b4c97aed0f27133a2a82b90a2a83274fc8b24f335f85acbc931eda6e1) (br 93 (k 5 9 0x17b2f2dd5f16e98a6cd727e98ac2a0a8a65a92b9292cd) (k 7 15 0x27e7ecc53b26210ea71f64e55d4b4fdc26bcf417c691f4b93349b458c9ade9399abf2cce6262a2a4c4996a42b8527276cd48dbe25e93698b7afc9f19659a9cb71675267666a46df34cfe638b7a4e22d26bf1c29399a91b7c49aee97b4d1226c32499a8a62cd1965bb853b33))) (br 145 (k 6 13 0x5e459266892a4fd49d6219a65ccd925145bccd7331093b5d7624ed758b4413b49d7e4d9669332cb7998b79be5bccd2758b841379ea5a1c61a9b2e64e4ccb349dc2d9) (k 7 15 0x2ee8ea99b3331522ed72153312e582689b32d065ae298aa4991a75970992264a932562344c9505762b33d344c9ad9720b9a0cec5c9932f9994550496a8a3e85ecf54d48951c2ada5450d536aa5654d4b50db082f6c286cb5455c8a12e682db17e649525e982708bf4fea2254a12a4b12f4b9a084cc934aac238afd66585412e59663cec2e4a1a0844ac287244a1a8cbdb327)))))
(br 111
(br 138
(br 152 (br 147 (k 4 10 0x109665593247b1929f28699aeeab192b736d2d) (br 137 (k 4 8 0x4ec935acdb54c53863dad8f54e766dd5d37) (k 6 15 0x55d494b496942cd2925ea442875750551565475396d2f93980a9e57cd153ea65b6933b0c78c8489829b99aa269a873f13e4e56e6d99337))) (br 132 (k 4 6 0x1495056124e9ca4664c649ba368ca92d1) (k 7 15 0x68a83334b53713348c4ed4f50ce489246a8ac29cb06325889d8b7a4ccd1b4de022a29cc6592cd0a0982cd99a469127260a021b73946cab99b238cc4c06d58923495854168a7213d4e5432346cd18c9394de02d728213b9eaa301ac860db57115f5d5335093233583595956119b4112359eae63d463227a4eaca36c659327)))
(br 128
(br 141 (k 6 14 0x2dc4cd147f31c9116e16e43d7d2f54d2624cd2127271272f2dcee42dcc8994760d775acc1aeeab2de4e4656997a6e348b73b9414650b652729793fa7a8a6b92f54e2749) (k 7 12 0x1572a64e6773f514a486da7f5759e773328a9fa732f15abe93b53c9fb865e04aa4c819fcbd4b89a8a4fcad304b72cc60b345a976ad96e59b84304b39d8b397c4e6719050a7f399787b2ca429859daccb68dabea262853b66b04a3a5e2d4df902adab2a3d16773f8cc9c979b6a5a6651d2f28eabce64f0d))
(br 88
(br 137 (k 5 7 0x15f48c9f12332662a48871ec9f48e733d063cee62a4a5f33) (br 141 (k 5 10 0x49c2674996a7a56b84c1324285c2939125699aaace451e929c95a18f47575a309) (br 132 (k 5 9 0x123a8893a389d336ca5ea7731151449515b46d4a9a3490ad2f68f41) (br 72 (k 0 0 0x0) (k 6 15 0x4b53f1514cc71a49495095a4dd499eaaae1304c909bcf53b554ad70ce450a729da925265a2932d6bcc4709a2b6a6264c9c5095acd)))))
(br 93 (k 7 15 0xb71c2871472dd4970c648ccbd37514d726264a720be5992aada4c59a7e691dc4be6226d83572f633270932b29ccb45fd25c2464c16bc6c465a23090298a72608939069321441cb49e9665fd25c3232462a323505394c6924c57a9b97b634fd2f4c7938bd8dc2416660a4c9f1273d9792f1bf06bb8931bea624eaba4c9f9189ccbe6713) (br 83 (br 137 (k 5 11 0x55cc999cec871c2a48abacf339da4d6b27a609c32f54c939338cb6d09) (k 7 15 0x4e44fc286fa7ece68e27eadaa29318c18347b9a867334cb3938d7272cd3865e4c41cd2f5e92f5deae2a33f59e7650692cd12642942e1066b0526304992a4fd42a929b99c6470870cc6672d0932b55793a9249d7a9da6f09232649ae84a7b1b)) (br 153 (br 73 (k 6 15 0x1390ce4ed5b4c55f1f56e26c6dcc4b356e4e2b4b349c56add9a2dc6d1c28943c652f4b4708e15bb2e4ecb7aba4e49cb766c8c26d6e2b90f1b1b64392f57c9b36eae4be4f13) (k 5 7 0x50b349b44c9916e48d2f44e0642b8466a2648936c9)) (k 5 7 0x226a107d509e4890bf89b24a912748d6a4c5272ee37a9248c8d6ee1)))))))
(br 107
(br 128
(br 141 (k 6 15 0x163a797f3d050c64e12dd4353ca1d24cba3ce4524bb2f6473f55c5b98631244ab33d1973991c9c93a86a4aae5ecdc54d552daa7d253950632205475ac9cc8dc251541939393056f2f) (br 145 (k 7 11 0x1b6a39cd5c73056e7357479395fa5ebb09b4dc6346672c727655c589c2a331e8e0aea4a767b27c5cb6cfe1fca68b64ea8d2663c5758c9d2ca5eaad532929ec35375dcfca1acaac97b6149daaf5d1969daae63b367212665ce52f50e7a86a2a564b94e66327) (k 6 10 0x11aa1cfd2f1c3392c66092e9f89355ccb988ac9733117ac14fe27275042af3f9da6e18f58ebe36b435907d57682b993c549f93f52e7627aa1a771525c9dcfe4e1465dcfc9fc9e5f19)))
(br 138
(br 104 (k 6 14 0x848c23fadca4a4e8cb7aceafa075216daced254126a6296ae440d2d5c88d9fd6e63976ad09ed2489968ea2621c6936d4b4da4255ab1232c10752acc73063256962a1) (k 7 14 0x2725b8b724ecd0cb56db493cb49396ebd5ccc41799ea5a894e662a08e24c5395cb04224811fd4e4f98e3348d519230bf9195646d6f571576695ab0a7b8d1243348d6094e5b9fc559066594e6096ea30fe53b1d424ec558923f946b4b358d1611c4fab6df44eccb9898da0ab444ad224af5731912bb0aa22e52bb6923505391732ba48a0ab456ac4652ca89196429272dd7ab9988b2cc4a0ae63309))
(br 93
(br 168
(k 6 11 0x262a4a7a4c93d52531708a4d15314f5a24c583232aeb3a4e5265f2d14991c3491ad2989496898319)
(br 173 (k 5 10 0xb728e5598697a5b131865bc9c98a4f090bf559865bc6c49ebe55d7e4251b49e5f23) (br 178 (k 5 9 0x384c146416d4d2752630531919631c27ed34709629d4dd5613f709fb1b4650e3056f47) (br 183 (k 5 7 0x28a49cbc4b94d27527471398da12524bd8caac60adcc3) (br 188 (k 5 7 0x96a364652b4b51f470ab21c91a4d2da3afc91a275f) (br 193 (k 5 8 0x1198da4f2f1fd5f2fc1fc9b9194d1149d4987724cbd55858c8d313056f47) (br 198 (k 4 7 0x13d51491a7a1a3239396197c648cd0509) (br 203 (k 5 9 0x12316d6321d4d126b191b438bd55a2489ac458a7470a82989a25888996d63535833d) (k 7 12 0x5253121b414b4136a496d4d4991946d0e25aa2b84413453155a245f45ad9c7570abe4da4e5bac4465312b5c258a74ac9234369258a829ca62384895c531504d18c88996d635353760cf4274b570a82988ad68962465416089726c4d9fa48cb64c509a693a9308d49cbc4ad2f8ca364be26871624292749a5a5eaac91a6260ade8fa1)))))))))
(br 88 (k 7 13 0x2250d70d242b5c3395049caf2b4cc440d3f4e4c7139ab98f319184a9a3494c4c78484d8fed1293094e459ca155b84b78d8e157e264c5410bd98a730993d1c70891926e1a3abe5b89c973314264f5b070cb4c14e6462732331d4b4fe624fe5e4e64e5254d50463a4f314be1351) (k 7 15 0x1236589fe05a9a4a84619192856a465315bb844fd454e451ced438ca5a465439382e66270983270ff3f0f6a331e26464c18d849d725ba4c44932bd84849d3b4be629fa8493a72a089316d798cb0493a1ae19e8a598e96c4d2746c93a3709ad8978c193c64e1426a2a7)))))
(br 99
(br 147
(br 88 (k 5 8 0xb74ee724e66287262a0a0256a4464932cd141aaa2a989a309) (br 108 (br 80 (k 5 10 0x9f60a468a92e59a6c7d246910994cd5f4ed6687) (br 128 (k 4 7 0x2d6ab57c9f1664db0c4f9763e92a5999723) (k 6 15 0x2549e9046093484aa36d1815c5519eea40c11852a4890571545419e9949c964715842cd2a246b32ad3a5e91360c644e46944d8229d230d))) (k 7 13 0x14240983193449d9965ec2450b24849ac61861c6532509221b6a16489924612a7087508a14559284a744ca121668564aec5596e918ab48d3221c9f2df72d48c134491a67122464cd575934891a1b59555413c8abd1d5f33489aae66c8e320b34cd235593e5ba8491a64c19c8992f58701)))
(br 155
(k 6 12 0xc94e44e5869899b2327266ccd2d4ac3462a999b295c243365a91c345bada3461266c6c4f8d12ec84b66da589fb13)
(br 167 (k 6 9 0x109919fc9d18684b64a990e409b689a63012c48aa1a91a3624701324b1668bd366124e49cc653d3f53b48e2747) (br 171 (k 6 11 0x84ccc99ced6346d53212426c6425369dc8cd308a982ab21e324d91926f2e46dfa69c4c84a3651e264ac8c90e99aa71544e762c509514b6ced13919094b52b48db60a78cc54ad345873f) (br 175 (k 6 10 0x273154f4d929b3319a5b88acfe7661a132b1870d1152ecd161a024659a8493967484d34fda3c8c849871b) (br 179 (k 6 10 0x23695c245fb3499ade9da47131b64cd2d48e26b5a8a8489b4cccd5fc91a66675ae7623291b65512ed873f) (br 183 (k 5 8 0x2ed018cb3491c245fd618c89caff19a39314b5fa69c4cc3) (br 187 (k 6 11 0x2c28da7c8ddfc86a2691afc8a92d6c9628092b424fd465134b51b5392344d4d46e662029b545773f) (br 191 (k 5 9 0x13152d3f115366333b119a3a9a86a27334b44646cc268e9da1a61cac3368e8993e61a5b1b) (k 7 15 0x44d2d0df2311b89a129f23291a8a8d8d94ee1248c699969ca33332729ec6e264650966afc6891b4b52b2da5dc8c91a373313a5da6680e9484a72b0a37974eccb90153a6634577894d95348c3362698a123363747257611595b62aa3ac33b8c89dc4cc369891a12d92c5fa176a3c8d314cea33f))))))))))
(br 95
(br 147
(br 109
(k 7 14 0xc12cc2f61248896cc53f5c89164a9c489833d0b39e9425c8b99ca5a16aa1cfc9728250acc4d972c18ca9a4e4b92a319919515054d84830c912269b514b56146430e9a59ce61ad91925357256c548aa82455618495a9d)
(br 153
(br 157 (k 4 6 0x5553d1559cd9cada7b0322aacd750d) (br 151 (k 4 7 0xada47390b39cc65511518cc2541) (br 145 (k 5 7 0x119404a6d4509065d370a59af731157aaa329ea6339) (br 175 (k 5 9 0x2f77f22a98a564790f5732c499426c97a5fe0665a7c2763284a2ab7) (br 193 (k 3 5 0x16555cbd40c6caaf47) (k 6 15 0xbd32cd340c286298f64796e93284bd119566575732e622feabcc5415754d8a8d955d824e46cd356747))))))
(br 54
(k 7 12 0x852f53b32491226c11652f53f54662227315550d9c8a8cc50d64ac4608e19c8e18c931544cd64aec4c61264a3268c54304d18c8d21c3194550d4c512334abc3673011826349ddb6a258672aca9a182a6a5682968a6d4555565394661a8a9392454145602d9)
(br 186 (k 6 11 0x32662a0a722629ca131334d4f472744995b9195632d57a3aeca3a7ea2aa2a0a32605652d5459c97b010abd1d434fe62ae8c1345094668224557a8a9b15) (br 175 (br 138 (k 4 7 0x122465b361534c1ac65b98691d5d3b) (br 93 (k 6 12 0x5988e1ba4c24e6259a1c630b330581499096c8b9819969f0378e63bcbd5723ccb4987e3349b4f4c61953f23) (k 7 13 0x11b899a69eaa2a70a6c24c9546629ca829eac433869cfcf65bd4724c84d6d8544aee43509a68a09c31943513599032cd13608a8c6585534a88fdac8e15957d32e733d43646d90932f6b8d6ca0e1566bb9392729f4ec4e4b349cbe7e0b74d99ab369563609399893f2d5592b7392724ecf50d4c64701))) (br 32 (br 219 (k 6 8 0x898b369d1c3d9138d9969f2dc33976c1a072f0ce8aa0723069a9e8e425415457654509272a2c65416c90d515414c60248e2ba1) (br 230 (k 6 10 0x1230cb4b5764e963472c238470983398ca1251e82d915d334ad9ca1a364b732d3ba2a8298c0496a6315) (k 7 15 0x6725cd3a394756c5e16655d1d834bd2321b64584a16ca74197474f9569d96e91c0491c5489a9c51cc95dd6b438c651cc94f956bb0899a6a72768e32c65d1d2d5d887166b9945899a74760ca0ddcc1ae669a7c8ca1b2f13f8caee96a82c30bd8ca9a96a1b236c84e99b394354550531808abd1cc348e2ba1))) (k 5 10 0x13e438cb9796e2f25e5b90c325628a8b5246022cd1348cd34ed2b6cd1c89a9c4f956bb)))))))
(br 163
(br 159 (br 141 (k 6 12 0x13639b66cfb2a4e557c5b02e11818c982649c29cb346cd14568b2c8c8728b33b399b0922a8ca8abfaaaa9ab69ea7313) (br 137 (br 105 (k 3 4 0x4c57d4bccd) (k 6 15 0x26ce1464fd5fd2f2a6919b648c4b10c5b36c563f5194e5233d85b4ccce299314cd1e4cefe2ce5e7f12f27b398c93127d23466be12301364a77088c94e7b4d97d285faa31394befa25e935259abb)) (k 6 13 0x1332342569ea8d2fd192f69ac6a98669635dd5d2f99c652d1399da8a2c44daec9714693709573f54d4e6124e4bb2025dccd9b2327a9990995a7648d2b4cebe4ed3958632a8931335a715))) (k 6 10 0x13955c60ccc5154f99aaf234b52b181c5a9e53d9aa2891d24ad464d184c6cbba5a9ca9e98c347eb2eb69398c91b21f0e31ebb28d53ab8c12ce66a18b327da713))
(br 167 (k 7 12 0x6193f2354cdb276559863b9b78717510e33cce765450112655a36818cf33919b75716f27c934ce469dad767262b788759e677711b6c93d588d92c6b6466a22ce6723259a1cb79983351342941c69631b545450ce6096e91cce032f) (br 171 (br 151 (k 6 15 0x4ec9cb8531232a48d3386724e4daa2a9a40662244e160c4ca49829ccb44e63298c252b19a898b770a630d21256c80cfcc1899871b21298a8a8998723) (k 7 14 0x11598cecbb4f416a70c66764f6a66dccc8aa665dcad2d257090a99fcb14f55b34cbb9887f34cbb968acced5f99c4ca9abe546770d46c4572e44dab26cdb809014551b40c9749915545762c6bb95cb3cee6723)) (br 175 (k 6 13 0x99c64a2a131b30ebbc4cb396f23266ad9763b9862369591bb3ccc89a3697d6dab2ecadb565de9c89a3797438519a65d9dc9997687bb851977194249dc546997628d2f99c4c5ae5e61c6d4f3f) (br 179 (k 6 11 0x1334b51513bb7a063b85730c771bcfe4997699c8c1de4661c6c2673b8ca562ed338489cc24c391a8a316e10b237d1462e929ca330930e372f) (br 183 (k 6 12 0x45546699773f17630d468d8e11a699c4d2d267094ac3065b0d0c161e2684c6e5ea72564053d91a361271948d1b97a5c8ca36b7) (k 7 15 0x2872346c439869dcbc4c533a9933536764ad2db590946c4667a4655399a02a8a1e5f87043cbcdbc39dc46ea634ea39d91bb59330bb9f9a699c4d2d267094ac99c3461e26a2a131b23254e36365a7a797a9c81a669dadca892396a8a4652399a0622a33a072311569946a70631de46bb1b6a191997aa691cce7f77))))))))
(br 147
(br 79
(br 91 (k 5 15 0xb325d313063254a12e14548aa02b92449b18d2462a808dac312d40d86305151b536bb13adb) (k 7 14 0x5895b3f4c5152249dacc212516e5895c460d64ba29647a36d91dc39af52d3786d304b3499095453145592c31c2609521932f2acc3033beaa3476c8d950cee51d7a4bd4796aec3248143a127089361b2c4b4ce158f66582db0e8632d162d4ad2cda6db))
(br 75
(br 83 (k 6 11 0x8ca128aaea3429dcfc8f2b8da21a8092c934cb0c424d915cb91b49961966bb0c317db2428eea39969d92f49b4c848fedb) (k 6 15 0x2c68d9fd7b0fe5b24420c053d2c41e482bb0c128632849722b0bb456328494734cb15c95c5de2c589b4db))
(br 71
(k 7 13 0x2cc6596b1962792d668718c8b1ec44d76ab24c4fc42acd2b438c651d26d331e9f87e978ae244b92e82cefa36aa2d9378d94ad924ac7334d26c319a5c91653509455a640586819621368b22a1da1abfe8c304ef8f29a8acac60c0d76b7)
(br 67 (k 7 15 0xb344c636d97663d7b59cb336d867f0561fa366f0db34ed630e361fc5f3dcfc066b3c4c635d91655b269980d4de2e992bb599260db3f22c6c9963653342acd316993d40464aed872f1b60db3fcc458acd15af87e1a6a751c7f2783f9a7155dc45cc436cfe69acf1e10a5ea0650d7cde115404d3b5b2cc336e9e162b32a280cc65eb7) (br 63 (br 91 (k 5 10 0x8094ee145454b3480ae42449d8088ad7c579e8dac32c4bb13d5393adb) (k 7 15 0xa3992ab09f9ec6363c318ea4cd648daf8af8da5d1fa5e4f531455924fc80cbc96097cfd152cc66b3aa236b652d37b0c6596a1bd33318b92accd32e26424d92e5660fd5f16f6ca5a6f61b6c61a8e5353732556bb)) (br 91 (k 6 14 0x10321a84a2ad326c24cbd40d36708fa6595253aecdb1a629cb93450abf97a968bb819426f116819a638576609872f10122d966d9622cda74f) (br 151 (k 5 13 0xc91b2aba5a3a8ee4090a4e91a6f13149b4c2f8b349b2c8c864a667a305318084493a6f32576c3) (br 159 (br 93 (k 3 6 0x6d37abec317d47) (k 5 15 0x5443313ec2a6b67268db364f515b5a76671cc9db4c6ca7a3193d59a26a39a6db)) (k 6 13 0x27631b2c8996669b6cbb08ae857504eacc634acce19c7b46ce6698c15dd7d865584f56698a2abf99db66f)))))))))
(k 6 12 0xfa568d64ec54a740484a56869498d866c551bab909456065ea5abb0b921cc33349d8aa1a53976cb36c52c60cce3284870a5c70acc912e4c1202c34263614f8daa299c047099a56986bb2c6472f))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, false), (93, false), (107, false), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, true), (148, false), (139, false), (142, false), (130, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2.main
