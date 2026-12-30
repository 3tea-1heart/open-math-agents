import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2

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
    ClosedState 115 238 (0x200040002000000000000000000000000, 0x1fffb0900000000000000000000000000) := by
  exact (br 110
(br 132
(br 139
(br 136 (k 5 9 0x2fccb22a81196d911517a4e8e2d9b69a64e4cd5658b370c52ecd9989473267313) (k 7 15 0x5848fd0427a8aa3cc59b97e29b712044f61669d063e5853d4e62698cbc8598a0bdb0c2c56ec2b7957273167a51493d84c54e63231626273193163e31662cb0c2c8ae23889329498a269eaf24ed34cb488a0cbd315c4af9615c4614cd35024491f44d314e572ad0b69a7153166e12f4cae4af0b9a0ab4a58fa2626cc931662df2722e4d911e2caaa811c462a45919e85fcdd5ba08c5326631b))
(br 111
(br 133 (k 5 9 0xcb51c51eaa2e6ce62cac528389028724d47569855188751c9766d731f) (k 7 14 0x11f32cb311934e8211a2ad44a89c4d34663e51d9e262bd62c8c4e926a389ba8c9d27cb92fd8ac90a39fea28c9a64fd1f25c545615c91f5751d8a2a6c5c7c9b498b36794947e2b1d236184691e4c925e91505318a84dd1264d448da6f1934e3e67c14247374bd2ba8936699371c4adcec9da249b98c44af42f56f9ba26996292b23cb34c493a38c534d9f11))
(br 103
(br 108 (k 6 11 0x47a949d2d4711ec2cd1f97a4685a645f94ea313252a1642ca52d63a82b2c2a32faca3b2509d46e5628f5189a6311) (br 68 (k 6 9 0xbd1964c92f32d2528d445c63a829c452a3a4bd1b82a44265652f4a55c65e91a049791b95a9249e4b11) (br 64 (k 5 8 0x12511e8fa6224a86c9d332f25f3b23232e568fc2c4565692a6311) (br 60 (k 4 10 0x58414b2f535323d9465692365a4495a1711) (br 56 (k 5 8 0x2b4c512b97a16a514a62c742755b050ba52c444be829da1632e3a4962299) (br 52 (k 5 9 0x34d0b1a689c44aca9aa392fa0a764ad1f8591b828ab46e2291) (br 48 (k 4 8 0xa68ba5eab4cb17b1125e4399a8fa1a8ca2699) (k 7 15 0x29c1dc416a54997a1623e82c0ae2512176113a8d91e316271125ea683f97e56a563bcbd4a11f2f51d7a23f2fa092f9d915495194ad1f858b0ade8f514ab46e3a0ba52ab4bd28c1dc923a9171b8292f46d2b08b9398b311564ec962291))))))))
(br 95 (br 136 (br 147 (k 5 9 0x27664a74ab2048f2244c48f99a3ad90895597ac5) (k 7 15 0x44c5e48f2cca7a889896647a36665448911ad9bd8d9389154eca74d9a61465ea24611a44ed0a4692ac917a9123c7162cdc29e6e6998b67266a89a65456d29cd308f1a4c95597ac54ce6f570d2388ab6492226f2b52513496a217a55b17133f)) (k 7 15 0x1b33747d2711f929968db24a523665c148d91e65a4f6524e82a7359236649b22be69c7c9ba7f3349e474d20a1158294f1b4899646d026c993410c58da4a56a4f3b0d934cc549d7a528911c4d3364b949e0a1fc8d49cc564cbc9c8a31c65e8d92f4799628265b64c593847947252572f32e3f1d1964952f25d1edb)) (br 87 (k 7 12 0xc534c919124354e6498a5dc9c3159689d7caf98a2ecb593cfc44e5e56a2347222a0a765da7a22a5da8f114f65e2ed2f82cdc6494ea388ca1c32d46b792a66a5f3751e4618541244c98e88932444b2e0b1f) (k 7 14 0x46ccb1374aeb24dd314a99b1113f3b13b88a368ca665da5698a7b0514723c6fbf82ceaf3756d3e4ae7f0b13fb3ab6db151b3966628db98911205514c64a86cbc42e5e929274de7a415124e6322a305474a886564cbd412470a568cb494adcd90b10b2ed3d9b90b2f32cadb79252b52634c9c985515971d2369291b2932f494a249941c2c2c42e5e3253165a37055384a94649a5e82a9d2f1f))))))
(br 136
(br 135
(br 169
(k 5 9 0x159455332676753c454c5367062a33b1ed4b538a8d652799a8f37133314d99b8a7a797f19)
(br 155
(br 108 (k 6 14 0x25e4bcb64ecd64bd9628ecb4bd57a5a9c53acc9b22c53a2e7f12f53a1c4a996a5a0a2265e39a7c29aae9793b4bcce9992726cb565afc464bf65876565273585725d1751d165652f859368f) (br 133 (br 71 (k 3 5 0x1254644ed656d2b327) (br 75 (k 3 4 0x5326cb313ecb) (br 67 (k 2 3 0x51a5ea7) (k 6 15 0x4a8b3a64f2409126489f60962a713b53d4ea30cb2053e9b03394e994e9624dacc24481224c92c54e6f22c2654e649627f)))) (k 7 15 0x1632334b2333b34c9aa5e969a618d3f23d8129559a8ac43f8c92670626549324b1539695251730e4eadb51b792d4652fa3b14a6a0a8b93222f192b2a3d4527538c946549204892658a5452758ccc23d6244969524c1324a4ac447a266a2c4aa293353f91a665494c4a4b258a29296b246495a89204c1b6855676911827d6056d07b63a89a715)))
(br 71 (k 6 10 0x1334544cd2da79965fdbc32d323c9b2448cd5653a244cd47489d0d8436e9e538bf65858b66c3311514cc56c2cd9b098319) (br 183 (k 6 10 0xbf0d53106299e6ccc57e14a649026ccc5969d1b220a9da9c8713258b3cdf4e8314d34ea9d7749c8737ce72b) (br 176 (br 57 (k 5 9 0x167555491926ccc54f066ab29d6864a98b2c629b28a8a737e1699cac4ca32b3) (br 50 (k 5 8 0x54533456569d15160d33b394b4fef259c948a90331) (k 7 14 0x4fc9fd9cbf157c598ab3cacb30c5959674f1694c9124adb23645a2643f55266c6a2aa88c52ce5749173bcace32f1659c646493351cc5454b140cc44fee6b3aaaa78992ccb1a4969464d93266233cd94550b4ce563b24a49c9bb393f51d96598cb2ce9eaa8992c6922c481989312cd6761d7755c57c9c8795924296a759c5f9593629e9e2c57e465313259657))) (k 4 6 0x564aa951a493264cacaca7ea8a7719))))))
(br 103
(br 108 (k 7 14 0x17f574bd8745ca709d488fa2aab21629d16693aae5628e9daef514d626276321628f27663610ab5f927658a5274ab898d32672798853a4e9d0d34ea16ab95dbc998916556d1566a9ca3a13b4e91e55c9c4e956d31970b92882a2651a74ab256337d2269391329da69584c54bb2d3d2751e3285c6c5455511595535054e919545051752a23cbf29ca3589271c497c2d330d) (br 88 (k 7 14 0x176c5afa8f4e4b0966ab2729d28f1b18b44ca72fcb355a364ecac5996146e274f1664ed24aca923c93a9c93522d3b33636b0cc442cd20d29111e59a6489558894088f1c4aca06fa2648f20489b085669e8f2ccbf4ec94a38ee1c4a335832a834f4794e5997f0d) (br 68 (k 6 9 0x45ca720a5e8ba1f55947533610ab2044ca7626a48c4a748195dbc64d3b17e26a4a571b2264794f0d) (br 64 (k 6 11 0x9398a6925679266479562af168d98b1911b274c5899132764a8688dc650d5395118453a265a97ac54542458a8a8d49d95913435254551e99) (br 60 (k 5 8 0x264bcab29ca744ea37190994ea36d0d242953a8acc429469166994e8cb2b) (br 56 (k 5 9 0x62e37190b34e8ca26b1b8ca4a3991e1f4a53361a99) (br 52 (k 6 11 0x17f5761c3711c7745c4e91934d322fce65053f4e52544d1f7d226276576f13b8ca2698c6c2d58b0d) (k 7 13 0x262ab494a52f4c511e89a628294a5f4729d16a2fa595953a8d91e176628294b49039135792b4b52955631636216a8df56d0b224d95052953b190fe6998a2fac5aacb0a6a9d26b1b8c98b46e9253caa8be9d2cd1313a8f928a71bea6a668a93b7d1be4edbc1f4a76293b6115a4e99462aaa59c6e5612a3b91e7f0723353b0b147192b251a2666b161a99))))))))
(br 111
(br 133 (k 5 10 0x21a97d3c23c77a7a5f2512f86a4acb0ce5e96219cfe459461565299c974d89d224c5658ef2b) (br 138 (k 6 14 0x1571dc972aa629674746c264bd31489324c12c69e698b122ecd15bbdaaec6c152fb194910c5995caa9ad5b292aa967479dcdc66a6a6998a34cc540855a369b315921629b60cc4524c962b12a89a725) (br 98 (br 100 (k 5 10 0x12e86c4c4c66ea9a763993aa30979ba1a4e9368bafd1b09b9ba36b1) (br 88 (k 5 11 0x3ba264b9665f9234c5354b4ca1353f18ce7370c68b97a4ca3c47ac24dd2b44a048ba8f1b) (k 7 15 0x9da2f190c68b8e45792a4b93a599648daf455c9789a5e4a865136a7a270d1cc4dd4c9d519592456a5ea6456451a6a7631a2e226b34c9a419432c4c5ecad32710c64993e594d25e81047d1966e8693aa327cbd4ca24256991a4895a97a81))) (br 88 (k 6 11 0x9b9378ba6d351234d52d9ba5ea7a9223cb39283b90e1feae6b0d6c4ace5751029a3e6ea789acdd662ce5747) (k 6 15 0x15328e464632349b1c48c9e4812254733855a77192324751c631c4ae16b198ba6a11c7118c7f235174d5329d)))))
(br 95
(br 108
(br 139 (k 5 9 0xab27c4588a9fc9122d568da3c4953e5a9622d6367124e5596acb) (br 147 (k 6 10 0x274912548d9c44fa5e26ce3331561e6665ab2c97a3c5e898aaa92aacbd2fb4d428ab47b148ca571d) (br 151 (k 6 11 0x4749dada86a3a23aab5c6cac513e3891ed3131476df35047cc58a9a9a695a4b15226ac95995a4a8ed4462a6a89a1b33) (br 167 (k 6 13 0x2b699c6455a1a47d445591f3512b5ed4b2b8cb4acde32d0e20aa35fc5ab2eee2a2b6e0f4e29d5b2565762c4b94ec525733146ddb2665ddf1e4cea63164629d6f56e7737) (k 7 14 0x2a647a1a970a62f4ce8d94665a9c24a45d2ca5a66bfa7f839887f4ce265664646d1529d5b9dcdc86898a8c9de4c33dfc5ab2e6f770cb53aee12550533c1cc51348c8dcee6f6f15134e6e4653f98931b69379d91b8ed9caaab289a4a9585e525c1a67315b51348c54706b7ab653cee6f57)))))
(br 88
(k 6 10 0xd28f13a49d1726e93a5e8b9ad1f331024e8accdd395250d4951f5124b150894d4912766669937495134e6a2ad)
(br 138
(k 5 10 0x2498b491163f93a46862937314750a65b244d9a679062a466e92a2481)
(br 168
(br 64 (k 1 1 0xc5) (br 83 (k 3 5 0x4649da9ac532489) (br 73 (k 0 0 0x0) (br 68 (k 4 8 0xc914d4f95e5e92f0fd27174671c592c5) (br 56 (k 2 2 0x2748f) (k 5 15 0x2949bace9788e93b245e84d9163faac73144611944f9f48d274916491ec5))))))
(br 173 (k 5 8 0xc94ec9c9bc5c8ccfc932364e8c9274e2448911c489519172f51e23d02c5) (br 83 (k 5 8 0x32e31cdd1727664a2f1915a52aae64c9d3513a4890ac5) (br 73 (k 3 5 0x4cc4be668d91f17) (br 68 (k 4 6 0x4d4a5146c929a9da2e5e9171c592c5) (k 6 15 0x1fd3526ca524e8ba349fa5e8ba6a51b248c9c42d88ba5eab1ccaf275539987346d222749f246de4bc652748d245462f51e2668db24e2c50ce5698a81)))))))))
(br 139 (br 137 (k 5 7 0x9351cb0d6c2ad379994badabc2d4af3258a499769f) (br 146 (k 4 7 0xc52b69b8c54bcb565b64334b125caf629a715) (br 140 (k 5 8 0x16734b3799a9c932cabeaea9a992c52eca5aced9) (k 7 15 0x4bcaf0d951da6bd9479a84c8f6a7628c54cd5e5cc534b844b1498cd51e4fc9f23c974dcdc25acbb149bac8c536662cb13e5cc975395e2bcb7a7d3f9bd6c34e2a5dd549398a3666a364cfa8e5a9b335122bd96a6cb166f4f)))) (br 147 (br 83 (br 108 (k 6 11 0x277254ad31474a7ade4dd0d4c51daca1ca6899c1a769527e2cd323d91b47ac4999666589fddd8f54d3b9b96ba789d95d338ca57052632f) (k 7 12 0x2b56b4bc8f13f23e6ebea370b07236b14246b611f372bb254ae16a39779f12b51c3eb153240912224992b48f16d622648f4bca4a5e92a570b12f4ca9ac519a58a5f47415238d0992c4c9629765e4c9664a7cdd2b85a8f571323c90244992588bfa8e7f27c65d3caf1c87f26e9f53caf15a44a3cda23cada7d4fab847b05764965f33)) (k 5 9 0xcb2cc8f224c9192c530462a9e4dd4f47829a25313156b95ac460992bb)) (k 5 9 0x10d0a729e89a3ea2b108d60aec1a522389124ed92c5169176c94e66e34e4a34e631522733)))))))
(br 140
(br 96
(k 7 14 0x51c40a3d3f4ec538a74deae21b1d48d379ca371f23eaf1764c567095409268f538b94de3e3646693d25513408d925a4649a3c55d7f5ca6f1f4f91f57c5c85a768b99242d338e91d4ed17a984c9925ea4b0b45e6e2c31d1138eac3474ec5861692cd4db27a92c5d724761b0f20a56455a37058a83aa0a4aa3c6b26c5ccad1f8590b1cd0d46d26df)
(br 108
(br 141 (k 4 8 0x9ba7eb3a4ebf1419b99e93a3e53c150b) (k 6 15 0x53c74cf4d4a0c148ba0a2265fc750b45d354173a2d4e2245712fb41c490f1414c62e2d4c58fa6e87d5eea0a3415448ecc67245d05b0b2c45d0f8ea46858a8c748bd048ea833542d1e314b56594725))
(br 92
(k 7 14 0x505354149911d48e3ea30c926685c74db13785a673587a464f4c51452f51d47a82389414295b0b8b9334557f2512b2ce4647d1751d929d9155e88fc5517276824cd3d51d1f4566a28c972cc959514ce268fb163a2b23ed3c51c7caccae16df1318f88fa2b054ed235f9bf1b)
(br 72
(br 76 (br 141 (k 3 4 0x246df49ccf) (k 7 15 0x10b33d2313b4d523415515ae8a5590586a6e515412ad71c4b7c938c58b90b4dc43c5d056f95b612169a89aa834554d612ae2e918b323c9d2ad376f8b09569bb7ca756d5c8ea169b85397ac533d0b8ba4f25)) (k 5 10 0x624851c462a1761156df1896f8851c6ae1be9b94f0b36d05b0a8c9ba3a85a2f251bf1b))
(br 68 (k 6 12 0x8ea64b091f649c46fa369293a188c237d2546d61724209258e8fa312748e924614ca048ea0ab08c94748695664ac30542cbd6f95a475059c91d42e4b51) (br 64 (k 6 13 0x2aca72ec4ea8d1b49467a3e28a5a5c5618b8b0a1a9bad49d1f4ab2f5be12a89b7ca55690f48cb4c5ccf9290b48e3699) (br 60 (k 2 2 0x2c271) (br 76 (br 56 (k 5 11 0x2a2b8a1a9bb7d6111d5a97a52947570ca3494aad13a67ce44ec9467a6e8fa4f1b) (k 7 14 0x11d36d234145e90d2ae3a9d91f4560a85b7cad1b73923a6da472522e6fb12baaae56a369291d145159c89d1054ea7a8a944212d7022eadf2b5574e525a889996b3f21a3718c568a34e9446341133454cf9cac247ccfaba1e14b395689d0954f682b516aaf13a9bac2ad2cdbe37d2733e3619a6dd06e26152d15659b7cad4e6a261)) (k 5 11 0x13998885294a23089ba157523f39a8ac238b2c4dc85275465788ba750b55b7c91a166fc6d25)))))))))
(br 108
(br 130
(k 6 12 0x8793e2269bd454922a93d051f2f17e538712c5418fa8c14a86d4453a64c928ac2504c238b2c44e2e504a745e3e4344cd179ba575987b04a0858ce5415fa3e5248fa7b4167a2f1b)
(br 134
(k 5 10 0x2c49923e23d1b2a2a332d7e32d2f87838a4e9967c7449d9e324a32c57f231595459f0b)
(br 138 (k 6 11 0x28ccb47c979970f2be6992f28c994e4cb9ab3c98a6e8f932314d3928bf8d88fcd58231597170cb5fa2e8799f2321e67a570b) (br 152 (k 6 11 0xc638a3d1b32e6a43d8a69c5c979968fa2e8796267c8c8fa2e4bcc117f5326d1e23d39328c50d35296acf45cc15588b97e4da3d3928cc15c8ab94f3f59ca5a472f45e371d) (br 142 (br 149 (k 4 5 0xa89632f47c55996b7a36cf) (br 137 (k 4 7 0x46ccb4e4a3a728db3d1f45c92972609970f) (k 7 15 0x5f64a65a9b594e465a9f41093a3ca392a3665afd470a8963254e57f2f125478e6b78b15045ac955650636cf25e8d941a78a0cf59646c7132d7e9cc5c53cb32fe4aa68bf979970f0c15464aa08b332c58c959e24a8f28ccb5f86055147c94b9304cb87d2411f5192a9a659536087d5bcbf5f5025468a0a3216a32529253a4ec15c854d1e1668a14e8f1eca35cc954d3068228ca096345306731f))) (br 145 (k 5 14 0x4dc28b4da8b02a0a6a4d49b315023899658afd1743c0e2b34ca6a5a97a58a2ecf) (br 133 (k 6 11 0x58d271329a96a5e81a51e3b8e34f47d2b58b3c11e99274b5324b12e6b24d4b52c4b9326930f021d67a7d051e358ab65a3f17) (k 6 15 0xd3aca6b135251f5043da1e4f97e0b0b06ada3f1652d3bbcd651f9a90f5cca7d059d938e214e44a651b6985f8f665e04538f66591e5fd858a4f67317))))))))
(br 100
(br 160 (k 6 11 0xb3b7d1f4c42eca7a888ed4498cd5278f860946a7196df85c944ee6ea4a9e2469b5450b526aa59a3e45cdb1833598c54919360ee4bb7d3729e170d) (br 152 (k 7 13 0x18b1748c8ba6a93c7c534ab2ee4751247330a747cbb1be51ac465b150223e62b7d724ccbb315562b68bb16371d2362e51b8e84dade9ba3edf46c62b2d353062f150c1879be314bb4565e93c340bf456a28f9fdbe9c9966091f4cccb3893318255973152ed363064f05) (k 7 14 0x85c948ea170d4550521a59d0b92a0b7121aa6e045797e49537415beb121e6fa568fa6ec1082b7ca35887d5b5833915b2ec5fce5138ea4a21e6fc950d4de168ba0b6110b86a5a99a6a8aa0a42d1592a6e24a8aa269bb7d624dd835902c68b254e52d9186fc9537858938b142cbb92d244e572a9a9b1f8e9375853982d4481)))
(br 96
(k 7 14 0x1054d52d43447cdf8591a4d91d93a6453882a9e4e4dd1f8b9beb91625da3e8b92529d2b47e6a4749ba4b174d8a725c8ea1aaf47d572d64f39176589356f895c754e22f2537e1627ab2ab73937e0a2ab178ad6447d274c92737d7214f2747c99b7e735124e8595e21b2747d4e26d0b6fd250f0b120aa7494bb1725d9c66a43d17468a7162498b94e54f1723a82b7d3629d2d4364f31)
(br 152
(br 72 (k 7 13 0xd2a3696c748ba5a6d81cdbe97d85258ea0b6929a29b051771225ea6c152d5692392d245464a8aa1a5191d455bf591353162a18a2ea3e28f6158b7c38936a323e99c951b8e862a67254364628cad6da0ab9) (br 64 (k 6 11 0x246c549d350c8b7d258ba5a6dda492947592a6a6a369294628eb31d43451838ac4c56fa3616293c7c8fb148ea469ad4533928acc5d414d4429468dc762a37e1ab9) (br 60 (k 6 11 0x2b51b4e5598b8a346db6b125e9c89b34dbe5c997054b42b2b15362e97a46162db9ac94272b0b156d24b354792f23e9998a8ab7d255c8cf2cedf45e371d) (br 56 (k 5 10 0xad49437c8f28e0b394b51d43447cc55466a5ea8222f2f49458a6662b7c6fc6e3a86a0ab9) (k 7 14 0x12528cdf2362464ea3e4a3147726d461a64dc151d495be23e95a47054b5155688eb7c82ab5251cd2486a0a9293334c9b315be3149b5197124f054b525568629368f2b44da8c3206d82a3a92b7cad28c733909d58862cbc28c951b37c6f97e53ac4a50c2858e8510eab10fa42c762a8692f82ae4828ad33c124195a5394795b25175535396fc150d5891a69)))))
(br 130 (k 4 6 0x146bf16299a2aa0a6f17) (br 134 (k 1 1 0xdf) (br 138 (k 4 10 0x13791a2e6d94e47d7eb1162511bf5126f41) (br 142 (k 6 15 0x13d59b7d17047cf53358afc14b3d585514cdbe5fc4c1be71b88d3d0b1226aafac532314422646226482938a237ca7308a72fcdf4cea31f0bf37e3f41) (k 5 9 0x62ac535505be9f9515063f2315924d2347d629aa8317))))))))))))
(br 134
(br 95
(br 136
(br 103
(k 5 11 0x11934cb50d695a3627e8da1c9fd9c8d8d6a726727429274bd9651aa43f927999b24795ab1)
(br 111 (k 6 10 0x574666e9d2dc4ce9a31b142a53a62d442448d629023f9260d3246b33726f774bd12648998ff37314c924e2729) (br 151 (k 6 14 0x48d3fa2ac2ac94f98aaa4c53b4fd23b7b64a5024ca7a5a7f315656ec484ae97314fda652d394fd535258a4c64f295045398a2cd6e48e4f33) (br 147 (k 7 12 0xcb36d6b26f3b488db5ac9bcef1a4dcbfa6f3b16ef6224b15aca4276a6ca52236d62a2d44548b152912224a55f69a598672dc8f5accb91ccc36e6e8c895918d523d1211f3326eb5a46c54756623c9329d2ed9) (br 167 (k 5 9 0xb8aa24eedec5105a898a8c99346c98a464ba8c8cb548f9bb64314c9354ce4dd675193759d1f33) (br 179 (k 6 10 0x5bc91d44a5262bda7729262a2ccc4c5b262a6632f59948ab414b59ab29cd8875ad4b32d4d516ee196b5ca4c55dd33918d331519694a4a8aaecce773f) (br 183 (k 6 12 0x4a493314c926ed909dcfdb24fd024fe9a6497c53926629922f90cb104c77e3790f833266da378f4ee6ebba24315294ce6f232a2a5) (br 187 (k 6 12 0x31522589b2999294ccb15693f5972667354629b29994ec38fe2523fe5d2e2b32b2b2b2aa34b4ee7eb714e339ab6b14e40952a88a6cfdb2cb) (k 7 14 0x112519962f94aa708d9977f5cf2e32d4e970a8d8676b2a66659874ed339593147587b9adc167831fd3b6294e4fc9f8acde6638327e6b1fc9fa9db2166c2d65532965599695b373f0b3acb34db48c5a697314ee5252d5128ad996ddfda4a8c8d3f032edb7f63d655a53f98d4e6737)))))))))
(br 88
(br 86 (k 5 11 0x1054bc505b636e5e5bac236e4b292249793394ce46da369ca0ab924709) (br 91 (k 7 14 0x97a4f3123f0925e87d045eeb25c94d8489bc9561536629393b4c50f29a9892f2747db72925e87a4e2e4d3504c99f94d24d2e43e621b35f43d415994b1d0a69676f4cc7f9b92b8f8a6a3f2b52c9b9fa4eb58db52d2b9793d13db7b2f378dc8c988d94ad315069a9ca3705) (k 6 11 0x12936cb9266cfaf709098c752932b6425e1e8f9673b90e9ba4e25c6321d3726ec51172797a3c9391d4a64b390b94c541918d9635418e8d982891b151f1b)))
(br 100
(br 106 (k 5 13 0x1815e5695c5616ca66247498a8b726c8d9489584a4497a3a91a048fa5224e2b41) (br 111 (k 5 12 0x2cec388e2b9299b89b4cd6e4ba745ba4c48d6e8cc7c4c6526da46c50915c531506525064715) (br 101 (k 6 9 0x98c8d052322f88ca9d2e9194b2927e6254d283259194b1f1b636a464954d1b522b8929416c212b2948d1d98b6443d3f466528fa4715) (br 141 (k 3 4 0x20ab716e6dc551f) (br 146 (k 5 8 0x9729c98a8337252b893b566c221e9fb4b2998a82245315063ab7) (k 6 15 0x2a48d0a74dc9794a46c51294257126f315052f4eca4a12a0a631d4169ac4852d4994a3a82cc498d3571ba93112e4bd3f49e622772f2fa932929a98c16c2b720a0be99a2a81145314156f39))))))
(br 108 (br 152 (k 5 11 0x9199e46ca453b2e5bae6b3a468c99e32c92a9ab78793f23e9f1d) (k 7 15 0x105535294945cb542529733c4692b4d415962e6723231d92828ae48d6ad44a6a72929aa20b4d0ba34c94288ca46b55238111b20b4d35523711464e98a54d84232cb28d2594a764a515225b624b299185191a4892b2f16b236a83552f811259fd448d9aa87aa25f5c4890da44d34a8a33238ea04478b9244859485995761245aa61)) (br 92 (k 6 10 0x6a9b6205712453144ca448e522d5412463a2460a9d13f8e8a0c952f948df46e329cc7c8fa3a6da9c36e5248d4a4bd2924751245ab15) (k 7 14 0x51a949d334c528d453117d5063a4e444c248ec9424acf20d06522a29ca5e56ca4c223a5660a5b8df49e465354a37d25188ad30ca66219e5bca6c2a92aa9da466d92f48daa8e825d2729d316595a51ca429d3f9494a44a631d0cb94a3aa0a632354a0424c65a9c895293a354932253d5a84e913235698a0a594c75415491d36e6282a442146fab5755844c63b3946d5237d6146d2319))))))
(br 92
(br 91 (br 105 (k 5 9 0x85cad5b1b682c7cb107f9ba3e569524991e7712b97a1ea7) (br 86 (k 0 0 0x0) (br 130 (k 4 5 0x60b6459a4cb112258a62c9) (k 6 15 0x13195c8c6aa3b695554126c949ab2d0b15982547d92892389aa9137c8f94ea33b84e94f412c5319589d244b14db246494a6aa7647cdf8e8df949b71923e659364ad1926d930f)))) (br 111 (k 7 12 0x48a8242d8298ad53726228c9521d2f2328e42ece9b94118a4ec74d5147294bc646292f3552e2dc3c4a51d8c840a63292e298c8d1d6289cca53612a9785b242b4a925e5252929455aaa0a5e21e1623e978eb4c1668994a5e8e894a1c5725e16ab) (k 7 11 0x11d50459a3665a5d0525e8d9131ad4665b24699925195a928c5414a934d1549d3197982a71022329595acbb58d52b6fe2d6d56086aa5c47d2e4393f1d49e4a24ed327a44a5649a5c89a6ea5a7e5e4bcad3054f0f)))
(br 101
(br 100
(br 111 (k 6 8 0x26c8cca51f12e2b9411fc6b3b8cf0b2171512a8989159d371228aa5d462269726d6a28d1325d5ec5) (br 135 (k 6 12 0xd924649e52c545457d2724eb7949b647d33262c58ea0b611294fec2609b2a09942269bb155f2de52a0cac51d1f4152e5b94e9b17fa5ab26a9b652537516eb19) (br 91 (k 7 15 0xa742d5f4a93e57c9c53a164a4d55050b9bd654b23a49e5285b071f0c52bc8b1fd154c8859f52e1f53e4e82d93e37a447f53909525414c4ba2649d29d0e12e98d848aa1653cac5bd4762a6685dcd2b2f12988a6305) (k 6 11 0x15619a4a9f5bc94a3b3f25b2f18a29c25e5288a46c528251ec6a2a4f0b18298c565eaf10b20a9b4ad1953a4e26e2da56a73f8a74391920a415368ca9d2e30462a1682d8451a0b2b4655f1f))))
(br 96
(k 7 15 0x2bcbbace2b8cedf1395dd134c56d46891a34ab4145720a7725d5225d6d15d7719e168c894a7ab51b447e528cc3e4ecf19f151462331d294991952f8786f8290f55a9c254a32649f2ad9e2accf27cb38792f4154ed9)
(br 108
(k 7 13 0x1051232e8976d90e37a325c441585114c44f5a9515844fa5f1182adc47e32979562de4fc9d1f4be0aa72168888fd450b49e468c89793b612a55124f1182b3c236524c8b09225bca519545aa262b56d84c46b97a27732a298cf51926cdb8e8b527cb74c6465860b0f)
(br 132
(k 4 6 0xc524eab0c591cdc6dc6499a3e629522659eb5)
(br 136
(br 72 (k 5 10 0x12eb548d196fb15272329396a9d12e9791a2d53ab70979396ea7) (br 64 (k 4 6 0x67c8d191bc8c9619396e54ad48d) (br 56 (k 4 7 0x9d29c5ab3d191bc67c148d) (br 52 (k 5 9 0x1524b96a85b7d2709715d32b73144ba32828b246505bb8decf) (k 6 15 0x55a0a5d3548d13a3598a2dd4e464b567a6413a9727c8d54ade12ea9b389721e5e9b94e93866a656e510cf29d568c889946a94b8cf829643f8df62a4e12f2753854ad46f2ad4148d194159e61)))))
(br 72 (k 5 10 0x4545ab14b729c47ca72dd2743ed642ec28dc6531) (br 152 (k 4 9 0x8796f1d4145a4b55051967a6e91a0b29) (br 64 (k 4 6 0x12d354518a719f1323aa333652a9) (k 7 15 0x4148792e82d448e86f33652474d548d055d56123a93ab2899466694b4de0b29a892923a82a53519caa43092341482b7e329c9a4a895b71082828a34163a6696ebb84deb266a3a995853916e8fa1e510cd8fa6e67a1e61272209a6334119a12782c646aa0aa0a52974e4b507d94d855271)))))))))
(br 98
(br 136
(br 103 (k 4 8 0x1652645492f7d11523226b5464d3) (br 111 (k 6 14 0x94902b523494c8d1904aa5e6dcdc5751d6a44d465b92e9913651a264baa497b4c91a5e948979de56254db4d93725e26c9) (br 91 (br 151 (k 3 4 0x2472b2cca7) (k 5 15 0x2463db2e56a568c9924b8bf3713e9b29cb3057ac66e66d1caca62246b19399b3f)) (k 5 8 0x9c9532d1b2ab3249bb4c4c9b666c6423d235899a898a5a5b2918d232ae5eaf))))
(br 100 (k 7 13 0x12f1f4e497c3c0913b94f2f14f255792f4b89bc7d3e14f2f4661ea346c47d274e6529da169192343c9e42cba5349b46d3947d0b4750f518929332b1234acef371224a932b311fa5a6e87a9e5eb70db94a46585319585d36c94922a38f92936d0b4d84da572947626df) (br 140 (k 4 5 0x16b231496fc744cca51b) (br 108 (k 4 6 0x26cb39196ab723a6d96f0f) (k 7 15 0x22666b7ca32469696aad094cbd591134912469478cf29d46146cf29d5a1a51d21e5664696ac292ca56e8dac44bccf2b52558a6425a69ca5622c4714cce45453125e8dac5292d646558b16986fca66f09)))))
(br 83
(k 7 13 0xb6a7c451b2172f47c1bd62cdb3c858994251967aac2a59e8cc3c4a552849628d08fa1e67ac65249d2f152cf88a3284b4c4c962db11b25f1182909558a91830b0972ae222bc9f4c89bccd832712b4666eb72364ad6f1f25e92c3d9223e87c1493cbc879568cc742ad374664f116c8cdc14ab43d9eb3)
(br 77
(k 6 10 0x46c23e46c15662448b6496ab70876c9aa9718284860c144e9271159b7c4750548d8248e4a6f95b0f)
(br 89 (br 103 (k 7 15 0x43c5a90a4e88f9ed6b46d2f5488d4ca12414ab2b72343d632710fcba3e22249ad50f2346f43ddc414a7a26ab48e4e5706cc9e0a525134955667085ad4295524693f051b284aac849b24cc66ee772a24aa4e57d6a2beb5a0a5a8c92d2c51946a1f47) (br 111 (k 6 12 0x44e52b0aa42a47194b02b8a2422552911374ad1394cc491a3255c2420aa3a5e89883294493249c443351d44e525b8b78fb0515) (br 135 (k 5 9 0x5356e92b6427d829294b22a99cad3747d6ec905bd8652608d9306a229e931fe82d51ab19) (br 87 (k 5 12 0x111304498225326a9832f416168aa3ec927429592cd) (k 7 15 0x6b52d0b46c246beac45666e0cb5b4ad3793a3f0520a589826f0c18290f196c8b13059a16148a3e7f454979053047d264958fa4c4392e4f926608411d45d21d32d923e4b8e24988f8fe9121cca4bd1f4dc54922651824b9172b4aac5921d43f81fc7316d52489947711f4892a4b9347158926c92751ab7))))) (br 137 (k 5 9 0x2d5272aca541424c879bf6b51e52a90d3679b6b10588ee9db4d9e55c246992d544ab34d9f11) (br 143 (k 5 9 0x2452750482a8aa7a4e48c6482a6e93b04b10b721e465aa3309) (k 6 15 0x2d4d32dc9f37c0ef2f15b3b8559dd25bbcfc97a1d9e16a55b3e8e9ba4e4653749e1e4c46ac24c16f96f2b21258a4a24e99305092c66e37cb534eb620ac144487ac69e8f))))))))))
(br 101
(br 140
(br 136
(br 108 (k 6 13 0x29423cc5a28c548a625294516e87e2c87dd6ba9d02bd14aacc4913153b8d1552c69398b8118b452453b7d19ea3a1e93db416f8b36d1e0e21d5b4291348925662aa8b762a345ba8e87a4f1d) (br 133 (k 5 9 0xc1ac9375dd47518c1668b76dc3cc3a1ea3b7caca1ecf) (br 103 (k 7 11 0x2747b1fc9698a98a5c44d6a2f52e295564cd494757e9112e4cc4152522792665798a4c4c554a0455b162f46994a3618a98c5d0f2274749d528917a5292a568a7c5c8751d275a9278787729d275591323c7921d2e991274c4952b65249e36c1) (br 98 (k 6 12 0x468de5145c632f46f8978b96e87a64468de559a41ec9744c9548a042d48b245be93a1e57a2436ca32552e5596aa911336f1abe8db44e5a49e3ac9) (br 83 (k 6 14 0x8e90f45d3794cc43d98247262529826b14a489828f21eb324ea9aaa2dd0fa3de487a8f6526e5164e49e8f5b19a60aaa59af3510911124aaa4c19888e4c460a1cb2244c1478af4fd4f296c7c3d6733) (br 63 (k 5 8 0x37d0f4fc6fa1cb712e4f96e2de6e2dd274de1e6fca466a2747) (br 78 (k 7 15 0x93a6e6b10e8ba6f8306b2dd4a10e6b2de7e0b7aeada912a505476622651e2dd673326e1ac549933123cb399d94515318b9314fe4e9b86fa9e9fa4e6b1933123cb399d6c9ba7e878975991ebcaab5110faea6aa2847a44a93266747) (k 5 7 0x1a4a2aa682af446aa634a0b5d11e59cb45f93ead))))))))
(br 96
(br 103 (k 6 11 0x11aa32549927ca716a82a2e22e4632d4c2b3615f62e85a049aa822b60a8586fa3d318eaac35913294bd4153d9893d938bd4b4a523495ac9595f4a58eca449d1e238b28fa631b) (br 108 (k 3 5 0x8f91f1743ca7) (br 83 (k 6 9 0x4f95f3111c8294a8f22e828b0a5e3a64c7c324978ba3a82c9c2648f2f4ab4a61623f292cd7d23cab8e88f4c62f0f) (k 7 14 0x66aee89a3a98b7682b7c0d5532351e54e63170af359664b91e1ad471ac3c4770a4f8af54a5a1354b9931d5dccd2a74f8b8939731d36e1f1f0d0a0adf2bd273170f94ccc2af23325056f95e36d4187c5453d3f21d472bd3723a236b3174783aae42a6ae8baef2946d378f866c3d6612961ccebba8f0f2bc8710ec38cea3b7cd70b))))
(br 152
(br 108 (k 6 11 0x46cd5410e24aa6662b3b2907158652a3a829a8a72c2bf255134e62e9d1614e62f6d17594cf4558e65c89d2e4e22fd0f45d0a2d7292e6ea2e6731d) (br 100 (k 7 15 0x10b2947d05454b911f94a468b8b2ab662aa282dd56111b61462854ee349a9b68aa0b6d1295053536d17ba8dbb08e29cd7454d455d62e6da2a82aba5d082a763e2ad8a274ab538856746fa2e6159da3d857594c74585398ba2b2d) (br 132 (k 5 8 0x4e5752466daf62f6519e919b74122e9ba2b351538ba3e938a9d5d399bac22f53d4557305) (br 72 (k 5 7 0x8123a8b9ccab46c8b98a6d8518e84ec74bd2e902b9) (br 92 (k 6 13 0x38af482ab48bc748e8abafd3721cdf8b9172de0a43d6a4bc7c5e851c8e529a8b645cb78e85fc7c5fc9cb745e0a1fc8737d6a2f5052731d11d82dd52e9d17a4d5294b96a55b1515) (br 141 (k 1 1 0x123) (k 7 15 0x11dab97b290aad5e52a9a6e2f494a0a3ca75371cce3b11054d4814a51dab8db4140a2794eca51d38e744e8e6ad26e1654d5592de2e47f064d6472918394a6a15b2982a834524737abdd417a46a14490752963a5e9c44697aad9492936d1d408abb166fa9f0548d1d4e9234168a49d47215576b1354b4acaf62e2b4752f4cd36e5212e9d28f2918a8128eab8ed8448d4736eca22f5351537828812ae3b39)))))))
(br 72
(br 139 (k 7 12 0x19e4ba644e97229451b3d335709762889d5cb25c86b12eb938e4c2acb972c991122b116ae852b48fae2c08994755f3149aa5264e4491d0494aa771abe24469566cad22f4c9475694484a8f2c53652e47cc522699424d967d841b2cf48c7b358d947aaa25d2333d8b25) (br 133 (k 6 11 0x10f4dc4b94e43c7cdf1092884aa5cb52ad5233a5b3d18f6a5412961e25c896f8a967d6425dbedb132cd) (br 145 (k 6 11 0x3268e4719c7725c4f4c53664e4fd87679876f8b75dc978fdac52482afa3ad68cf316b25152954e9666d5c1fdbe938d95f94749d9f1b13d454c56f95e5b99f25) (k 7 15 0x2744d09a46a372d11f9b9274dd1f94a364a5be46cdfa38d9a0b6c96952a097ea8ab251e2627a99939b2cf1665294e4e8b5c9d0f21e5fe4d0a67866c7d27146cf4c85ba4e5fcfca523e29d7f69157b8e14cfce855a64c92b667d05716471243c52adcbf15bb5c9cb8b3efe1670f1ec9764cb71b666d6c4bafc668f659c9c84b3ec219e23a9e9994f0f2dc67c9e4a3149d33dbf1d))))
(br 160
(br 108
(k 7 13 0x58452882d68625e5556b5029d05ca757e6ddf48ba176d11749d7252adab1a133d0829653a428c2275026496a36c612054a1651f23ec923ca52688f48d1f2cd731d0ca4081854a5a9651e36c51186aa294810c52a8d)
(br 100 (k 5 11 0x2951514a25ca55f9b6276968ac7c5388f97c951ec972953a8ade428d3b55296b3) (br 92 (k 6 9 0x13d36d052fc4c8bf8e9239a91d949554f49ec7e2e0bd8fa5c7b2ce0a9d12e47d372de4659c2c47aaa59a3f15) (br 132 (k 6 9 0x990b3549944d0de4b97e61166194954c9042a4d54b8de2b4a95a97e7106aab4654c8bd13459208a222f3d389e46793d8f8b2aa91e81) (br 64 (k 5 7 0x514a514a91c74513555916a3289d4f4658f89daa86793a690b55aa9) (br 60 (k 6 11 0x2548b9aa28ab4389942fd1533ca735853d3c5d6ae8da72b0d15278f93d5b45d2346fb34ad5996d4f49d0d2a2ab44d16421194b6a7a0c94a669c6aaa9) (br 56 (k 6 10 0x19a8d29420a3a52ad49706facccf2960a33ca55f8bf4153d0bf414a38f9671d4b8354ff1f554b31ac7542d6aa9) (br 32 (k 6 13 0xbd334a50cd2ccca2e90a33f161fc9d27c85bc8cf454d6a90955494a611345a97a52852a748eafa4e97aca94b29455522745293a9930964ba8652553292a7269) (k 7 13 0x47c82acd531d5645986a4cb34a50cd2963e4d08e94b1f554b354964ad13a1d4a5ba8ba476c2476721a8a52688d29475274b20b3469aa1a93b453355a474952946da0a52ab4cd4c9845497a5284e87ab6aa4bd2c89a5685d1364eab499134c269)))))))))
(br 64
(br 176
(k 6 14 0x11352d599f862a2443144971eeb6b4c5c314aca662e849b2cf18a6cb6c4bad29f8976d92aac8a35659f0b113c0972264b9acca447ca73145fd6d1214694c7c8f3152f1d)
(br 168
(k 7 12 0x1651735908d91b24baa969e94b4f62e47d3da9ab2d51aaacaa6db113abad7471b6baae29eab30b11f315ad4e89dbeaba5e95a96ca44c9aa6288fe5c87a3e5f97e7e11f3f3d86294462ae49f4b885264d54e54a2f262c5d1fad8df49e471d)
(br 200 (k 7 14 0x13e9715aab0ad35ad443c8be2d9e3fa164e94e4d5298f85ec5d3562aa43163ab2a52d92f21455d8f97762b248595d8f9b24e58ab915252a3a6c992364cfc589ad3c4cc75278f91d24b5944cac8d2cf6288598ab921694b651f71) (br 208 (br 192 (br 108 (k 5 9 0x18a9d11b7d17446db4e6b3ab5a529cada9298b1d) (k 6 15 0xcf29f3b3d5b44d0e22e9aa9cc7c472eb552b4ba95ac517a4e9563c95a992169ea3f0921694a46c90ad858ad8f98ab9)) (k 5 11 0x5ac449326c95a5cd542f471134d656de4472aa9a91d2667b1f10b5c9b28f2b25ca3ac5)) (br 224 (k 7 15 0x2a509364c92522fa3e47929aaa248fa16175556cae45cab455a529b8bd5cb149e88f9733525ad52f4c98b89ec5eb227317a39b64251f4f4baa966d91a9eb6646514db25b592c6aca133d859235f4cd9b254d148fb563a2f49d1525cc945494a5cab65381) (br 232 (k 7 13 0x14a6fd952548c8ba7ab2d64c927a92a46acb5491ab2a9b6c4f6474713d5662e648a94f4d967a47351924fd23295b6236b24a95948c91ae5099ec2c62a3e3151f6bd122272622486314a247cf617246b64a731447164a5c7d2e5c54a37d27316471d) (br 192 (k 7 15 0x5aa64d92e4566160d70f9e90f6c8df4e88d22e2b8ee439ad9e33c8e12a4eb6499324b38b1b22650b274a74248eb64c93588e4782f99e529ad3f7909fc3e165391754d474d50b4259e51cdb42db35513d6aae225ad58b93d5f57185852b649c9aaa92663a264b93665247454972bf4f66a2fd4b36d931f252564879b3bd9f9174750b1a90b474a2474f61b33f4491736d0b24a9ca3f1dadad24a53542d9ec5) (k 6 12 0x24b1737d0f1398b90ecf13d8b9594f61649e53551926c86ca247b48c4cb3c6ca94d77912333eaabc91c4d69e1944d5b53d8ea1293c7c42d72295b28f1593c959475b69e969899591a59ec5))))))))
(br 56
(br 176 (k 7 15 0x9729c7b2ce3a6d9274d60a14752e8a8ea12898bc7c47e2e47e3a82a748e9673315e6fa1eaa91e9f8a3414db1648f4b9670b10b5c9922aa26224972ce3b2913226aa98eada84b3c355294eada5151ad9) (br 192 (k 7 13 0x1923563a5253d3260a94d5cbbacaa3dfd2d1128497264b7c58e525b53d525638e92782dac9baa65cce452c9aa7a52c149cd3d271aa529331d4263e4a51d42d1317264c14cd5985aa644ea16b90f24491a5cb651e4f5274b6ab71) (br 200 (k 6 13 0x19a84a646a9274263e59a52a913d4752d294bd1ae3e4e8891acb385ae49496b4e63a46b64c926e9e8ca95ada325be47462e3a96ca494c16d645cc928b2926ea4b1699a53054f6ae4167351) (br 208 (k 7 12 0x2528fae436daa52a5c614149490543daa6f23447e3a96b24474692e762d927a9691a64a648299a5289d8e88faf259c74699488f6bd552cc2e94a5697a3ac7c5ac2d72294b93353210a4e96b1d154695b48d6c99371) (br 216 (k 7 15 0x2e4d926421669548a9dc9325b5b3053242cc46b64b92882894a972548d4c9931d1be44d83416d64751360d05abca4276da1ab1f5e4b38e94a6691d294cd4c8a5334f233499449054e5352651d84894a3a8ba0b1f1af2ce3a5ea0a9d42d724f56d425354a41763ebc9664793a5ac748d6c99371) (br 184 (k 7 14 0x11d0bd4755362d3a2966e41432dd5576a9238d89d4b4bd1671d1a652a914a8ea1266a645984392e89097449349697a5720a529863e2fc79358bf194ea12e5ac8c8fc15174e87936d0585ae4415094eada9e917275aa94893a1f6b26b572a7398e91d46b6446a5ac9) (k 6 14 0xc94a4918b9234998e9494f53782917949935723ab2a520de5bc74c95954742c9bc1529abdfc9ba528497264b7cb297a649b6a9a8e8e859a96bbcfd2747e5253d2782dac648b98ea0b39)))))))
(br 168
(br 32
(k 6 12 0xcd0c6bd3142f51d415298f92941566bc855c74694a58aa9095252c5334bd3551a52853b148f558bd354a54ba6447cc54b91f4557eb91aa9497252892c758ad9)
(br 24 (k 6 13 0x20aac9598ea52a915a4b98a991662c98ac922a4493a62ae49b95e67a1e45c5cc74c926eb0c1451e3a9699b298f894a0aa92f499324d916e64ae4ad5984c956b93651e2648d1238ea5ac92f58a51) (br 16 (k 6 14 0xc518b35af24a505599298f97156452268512c8d55698aa90733548f4682d334ad558a92952e990b348ca58e8c546a5ac9112949923298ad9) (br 8 (br 40 (br 92 (k 4 5 0x27cb723a94afc6c952ab1aa85a5297) (k 6 15 0x15c87105549326c99233452b311c414cd328cd416da9ec7c94d544c94a6ca3c4c94a4e5255491d649b25909d21475295924d117194974c95248cdb649b2c519a4c94aad)) (k 5 8 0x11252aa48a94a990b2aa852268ca62b244b97eb9)) (br 0 (k 6 11 0x29425d7a4a99a5298a511aa23cb35596e28cdb2f4a53552e990bd4b91d5fae408f555e51f3153a18a8f944a548cb38e91596b24429aa9ca4ad9) (br 40 (k 7 14 0x8f966bd254cd294c521e9b91d24e9bc15298f823b558b2ad614a6aa4a5594f4cd44c9cc15664a58aa91562c8732ad8a569135657b55ca33291d878371257b5a4a31fc5b828a5354891b6c54ba648ea522691d4a4b215653a244d5298ad9094b7d272170f2dd174b9290a52563f1d5fae4ac9054a55924a4dae91f314b3c6862a76fab68a5a7e91c7c4967e91b14b38e90b4765ac9) (k 6 11 0x691122695a628d52b652274ad134c5348c5356b2a911a2243a294b22aca55698a2b4ca4ba64aa96621e9d474b2269153298ac916e21d134b90b454c55597eb9)))))))
(k 6 12 0x2169d334db0cd85b5475067d65323361644a34858f659b245c9554557d4b6b2554992259b2924e6f8b52dd17ad8a92d4c52250967c7449e3e94a2a67c144a51ad9)))))))))
(br 146
(br 136
(br 103 (k 7 12 0xa315215aa7adb179ad2c5498244cb46f2ce9790e8bc8c45d8a45e6a53d778597956d414b64eb5156bb96a4bd5928d2352d2b4ba2e12b674cd755652b1ae4f0f0d9204894264e9a86b12a3495b311f552bf) (br 108 (k 6 10 0x13714d4a52e4f92f53c3c2d58a54a4f1714b2d4fa45c99978b5264a96d897438a92c8c962adc26ca94e8aa5a847a751d3285396a874a4fa2252abf) (br 98 (k 6 11 0x2d425e1e5596a9915669097948d2226974ca0489157090734a49d4b90f27d2745d565aaa425c46a9e1e44caf938af2ac7729c978b88ba7446ca4736f96ec9) (br 133 (k 6 11 0x29ebdcdc9729c648ab57c9c09d4a6ef37578a7cdd3e2249d4b9634ad2724f371369ad3d4f0f0cd9badeb38b348d1597a4e53adc4bece25e1edf) (k 7 12 0x37d373721c87a5eb717f272a25496e2a45b9529d219374be663129ab7d3fad93526b0f09d54b7cb72bca409f4eaa58921e8bcd652939ac54d9723d3f9b8b79184c57f374bcdf12e4ad6e9bc3e527f0b71832f8797e9385fa1f5117e8ba1f3517e87e2652a71924c9595b51a29c64afcdf4d887cdc87a5ca72aa5ed6d98afc9894e4c53b17548a91e4694245729c4692e993256f15)))))
(br 96
(br 108 (k 5 8 0x324db4744ca9a94a3a64c2c27ca736a3b3514e9b) (k 7 13 0x11b515b4585491647d2e449d3e439be579ae8221c87a2e6fd651d948abb7c8fc5e730b11f456722a527456622164f91f1726e23e2e42d2f0f1924d95232616df26a5651d85952af94a242530b87a5a21f0b49d561034121eacca4de8e90b4b51d64a9c4a45189eaba088ba34972a6962628d11d0b2a494a176745e46153414c65a2b4954c4a8a169aca61ecf))
(br 132
(br 152 (k 5 8 0x24667ca42fcd933d2f919b73509594a6a628bac9) (k 7 13 0x2169ab552910b4498abd4744e98ac903292928a5e461466e474bd29aaca528e9457e4d6aa0a31d0bf2e4a29d535935117e2d4ab44c91a6ebf48aaa1229d53593710d99197eaae044a57e649b612254972bf3263a2f4c985d84918cf2dd6a11eaaa24d92529e9b2b95f88f5555616a89d09222526aafd552ad3742ca5c76c248d4b0a70a4cfb48a2bf2f2ab556a221691a55712e59281))
(br 108
(br 152
(k 5 8 0x12304ea2491649733518a5c95d3eca45aa46c8a822ad2946d931d)
(br 72
(k 7 14 0xba4aa2645d299ba5c43e2e949aa790b94b8973cc8c678898b94eab04dc8c97455724492a0ba268fa44c746954afc8a853a2429705a9a883151351705a9c4917546f223aa6d46d224e87c7487c8d3542e925355d47652224b31eec212e598f67d19682c9)
(br 40 (k 6 11 0x5ca272918a449735905cc75298786ac3d37328de2e4a95f91d5b54d64929aad441f5028ea926a86342cb75c91d0f44d165521f53341) (br 168 (k 5 9 0x11d1a5291f4a9254d52645c92a4c8b92ac6fa08a31293eaa499254caaa89714e891ed9281) (br 176 (k 6 9 0x49d592e56d4f54d13a9ea9a22e85d36b29c969534552e55944e52810f2266824a56a505354a57e31) (br 24 (k 4 8 0x1f44d254408d22c85d35552649325b52a41) (br 200 (k 5 8 0x56462ca48e89a2ca9a4a854e55591936d474822dc2341) (br 160 (br 16 (k 4 8 0x264c927420a5429524590f68a9668e93ab9) (k 6 15 0x919f44ea9a42934592543da469eae42d49f13502428f26a89d1f5921749d1467d4c91f2527d548c92a692324a92c90b49c64db4b691f594a87b48c3ddb53d2757241)) (k 4 6 0x91c74aa8f25cd643c8a9254ca2c97329)))))))))
(br 100
(br 160 (k 6 10 0x4bc409229d1ac9aa2e7511dbdabf295448ea5e8b8ea94aa2a71225c8752ad29918be59c2c2752d488b24b6b25ca6315) (br 152 (k 7 15 0x22e5be0c4de2e91a3b5b22e97dbc535a762d454dcb991923978b92469d8b94d45e3b1f11f8ba5e47d0f1ccab46e3aa708d538408e68d44875075a8adca91148d112b9ac22a2892457e56561de94b2fcdbae973354e8b71fc9b5448d2a231a6a46a269a4d48d09b4d0b0ae64d1469a9d628baa96b9d442dd17879bf7b8eca45b9be8790f55cdf4fe528ea4f331718b862a765315) (br 72 (k 6 11 0x8fc8cc529cadc7493c2d1510a9f8f645563635134e959516ba5758d44c9a44c13722b0d6545a6851b14654686b1ecb322d5b2fe3b29) (k 7 15 0x48d1d4cd0b0b95651db0ca491a7e474a228b8d6b4aca8b4d2b2b09735d2ea47e9ac5ae6c992b9fab659c7428a8a5c8faae85790a892ce3a1115dac859a56ade0cadded738ea8a21059c75592891d5c8c6524a55d23e85a4f1d4b69351))))
(br 152 (k 6 13 0x4d5412dc1457e4b96adb1124e96ec498b2316755e4662b4aac8bf44e6acf17e5aa831d08bcd4b5252972dd278f929554ab4b6a20eb292f51d5453a23a974b4b52ad8a4a51d99a2ab9) (br 148 (br 160 (k 5 10 0x35904811f49107d4b8f6679671d2168eae45397e8eb3467ddc85af62c97345) (br 72 (k 5 10 0x91a353725cb52ac4d59e91a2a44afc2257e5ad6c5e95a1233aafcb54ea3ab917299) (br 76 (k 4 5 0x10f2dc4b9565aaa4aa91b51) (k 7 15 0x14d44c4dd4bb1b3466d6456ae46dc74565953351d448971e4b52721a93a8f98a89c0844cfa893351dd88328f3815f44747a0a91f46a248260429ccf32904c52b7825149ea9a57e8b8133435aaa234b53e98b592e313c88ab2fd3719b5515a62f06a229b5933513476c218a859f42d2f4ad0895f96aadc757281)))) (k 4 8 0x11262c7d3d4cd0b25aaad444ea2b41))))))))
(br 143
(br 132
(br 100 (k 5 10 0x244811c4368512453a8aa16358eab909b2a53aae89db6a4e2746d5ccc44c53a36a3ac5) (k 7 13 0x29452ca4d50c5578c55b9313159eb50ad5b99e172a498a98a246acac8ba6d2f230bd9199e16f236a8afa94d52f62e0a556d545eae53d13a489725699a5eaa293cc65227e91a2a52ae4b4a46898eafc548f2bcada2a6aab08b50652fea2a0aa55a6c89ba8a99a574914ad0ab53d585124a459a2b611668ad05721364bd45272525153aa91522b56d1d56e93ae66305))
(br 138 (k 5 10 0x14120a9aa7248ae2a0b248d91d43c1d56e9ac14c95ccc447495a0a62d91053991e8d972c1) (br 130 (br 108 (k 5 8 0xa4a52951844a8a341304254e2aa8c2b09828913d5b692b0861a0982b9) (k 7 15 0x504ad2555113dab88e9c4854a95a89989979bf310ad4f46b1d50b12f6138945a084dadc274a95b4a3288a94d47d49d4abf2d42dcfe9aa4e9798ae425d274bcdf98856cc6a224e4392e7109754a4e1c66b315ca245ca644a4895467a5697211a9393654a6e94a2454a52cf2e662c10e29a8449c5724a8476526a93a30d26a26092d1f45493693912208fa9d13b292e662c9)) (br 96 (k 4 5 0x8f1128111298ca45aaa691cf4b9) (br 108 (k 5 11 0x2450f44d25394a491a1ec5094a7297b4a7e52646252bf8796ab917e9e85aae692a6d045ca5331) (br 100 (k 6 15 0x12921627d12d50c29d06b9493b410b715c611ad0b27692b69029c957a090b1ac3dd6cb3b0ae429b295149d186c2157b0ca56da8902585519cb14a690e5062e5853a16e8745d722d3515065331) (k 6 9 0x5f91a5aa545a95f44cf4c5097294afa5a895f941918b8a5d3f2ce1e4e491525615050f5aae4a096a5044b8b72343c9aad57331)))))))
(br 152
(br 149 (br 147 (k 4 9 0x6c8bf25d9ea391e51d568dc4509) (br 130 (k 6 14 0x16e9aca42a4c923d2f4f6de5bd5c4a55260992a756c3256e53a5eabc553353c25e9aca54f54982cf) (k 6 15 0x674c117e6cb3d2d18a2fc8d25cb5325236653a3051e18b6761c67d1d565eccf37d474fcaaacb894d65237d3f8dc448d8b733cbf506531d0c948e5e4467f09))) (k 7 14 0xb09724a68e99a7f0f27e2525cc3d3fa3d2d2d094b24df364cf19ebfaa9273152951c5fb666e4dd47a58cf96c4494a6a2fe224ce6e53592a5c244a54721e5f993354b5b6678b0c3c67d2d2d8ec549b8cf6fa5e49c97ca48bccd1522ecf8492933e2215c8a94e4aa3c26d12ab6089d23b294559217f2745d334557305))
(br 155
(k 7 15 0xb785c24554c54f612acca52d0d9bbab6a6a2a4a49eb655b536822b4b960c146f53a416daa690523d792cca6a1242616a3a5214f0f2fdb3554a853adc94afd5a43c5ba4e84a546f94e87a8ccd62c444a59729d33364c58b8d96a84a95b29147a4ccc27ec92ccb50fe976f94e324b525e2e93b14d9888c12b459982b917260cf48b97ed9829514d4849aa911b264b062b13)
(br 158
(k 6 9 0xa987a0b2950482867aa30589b04a0a0a43cbf0e230983058990594b64305b2a0c545546b5f94b5a859d452b82a8309)
(br 164
(br 149 (br 130 (k 3 3 0x50497c44cf) (br 132 (k 4 5 0x4bd4149c93ad46c972bcaaabf) (br 138 (k 3 5 0x12d33cb72fc85a470f) (br 150 (k 0 0 0x0) (k 6 15 0x326aa5f92fa59615bc8f87a47115145554b43e233510b33e229ad048db046497eb936491ce48797e6fa5ea3a265063b29))))) (k 6 12 0xa3ca4324b9304d987862ca5156f99e23d7f1d2529cac243db243d155cc1482c2433c57b24df2feaaa5a0b11))
(br 167 (k 6 9 0x15a62ce52d475412c2266f25989d2ce26364b0afa6aa3656caeaa43d272472f33445d6937d92a5c4d8b11) (br 170 (k 7 15 0x54539534df10e5baa33f51c51d568797f274a95b1112f37d478899b29514609113059eab911938c15cc143164e67923445bf0929a2b4c59a8cf3642ae5a27f1737d9233d1737d6ac525a33c9d3156a5fab6221bf29212cf18287b648bae60a4162b13) (k 7 13 0xaf52ece59c451517f090a3db493a1e5bacd7988a2a94893a0b792ce132b1614165284a8e6c90f37e2a22adf49c6ca528aafd0f95ae445ccfa5abe2f3114e4c92e5155b65a12240aa3295b61e2a3091be5ba4e97a1e46edb119588ea4ec924ea2c3c88cb6c237cb749eb6c5))))))))))
(br 98
(br 140
(br 136
(br 108
(k 7 13 0x7d244b348c4ed712ad7ea39314fd3b48d2528ab1aaf358ba4e87e344291e8796e17eb728d2e2a4912546b44d662de463d8ba245231ed1b7d0aaa148f49d7e515358ba1ebd04e956a291f3f5f96ea3a1f1d)
(br 100
(k 6 11 0x1f49148ca2aaab08e68d8aaaa2b2afc3dc4d3b8d0fa8985f9b67d4b8ba25d1a3d8bf44d677d0892ccb2cc459653452b89da52bf52cdb39a3655cb44fd3148d3a4c9571d)
(br 76
(k 6 11 0x12d4756a69b7d2707b9fa4e599a6a71670f156288b63294e87866a9d1369b3c4d94e95966b7047c5cdf1125391ecf89847a9db697)
(br 68 (br 70 (k 0 0 0x0) (k 6 15 0x17a6b11326d7a8e95a5d1255e83e88a811cd1b1555a96a3a2f45d42afc8e95adb28c274738ea5456849afc5f92f1336d7a4a88f26a56a74954b4d291)) (br 64 (k 6 13 0x13a8e97a14c6746cdf2fa4619d2e67afc4dc4291e4d94e9726f2315acf5fa444b99e3d8bf2bd2737c7b33c9754c4c2dcad27e6e8994e48c971ed52db2fa4ea3a95) (br 52 (k 6 11 0x4b6528d845afc6534d3adf07f1cd3a3b94649936ad07d4acb3be95a96a147b0bf28d136b4954e89a03f1456667afcd3668a3495130bf43e8a96a6acd5692307689acd1a91) (br 72 (br 94 (k 4 6 0x498debf0f6a336c4b97f13) (br 70 (k 5 8 0x48c89acc971ec4b8f7830ca398494edc4631233293b17) (k 6 15 0x4accf1455556533efa2cccfce89a568cad159a8eafc651ec67a7e918f6d326e92aca9681a26a3a97))) (k 5 8 0x612548508555a36568844752d2b50a511145588524c62088a23293abd))))))))
(br 146 (br 168 (k 6 11 0x1372362e6dd64c9091ab34562d6124e5fd4ca24fd5b48d031d2468799e16e6dc74cd5de7e5154b8b9599b93f2093f4dd0329) (br 176 (k 6 13 0x474d919f0b0f69f99f170b737d27ad8f6b4a7e67a0494a3a476d29f99e598c5152522dcdf49eb65651d2f9173dad227666ca67e67a2a4123a37e160f75b4fccf8b91d94a2a51) (k 7 13 0x4a4c94d45ba4f1d1bf0b19e9fc5c43cdf85894cfcac91a94d6ccf8b9296d86fa2f291b3452ae3a102348ea46ca48ba2a85af4479031d28e0445d92c0ec48e9354c8bd5ce84568792d5321e4b55c992192b322e85a5c8b9eccf225154883cae41aa2a91108ad264b93244b8c95999e44a2a911883c96a990f2b93244b8f6679128aa44822044788f40a64b9122c9424a371))) (br 141 (k 5 8 0x8fa63352265853164ca42269948ac298b3c8f9be678a7b3d230b1be678df49cbf33d2323) (br 156 (k 6 12 0x2b66dc7467945585376f8df29caf33cf64285863a9aa64d94785fc75355b86956a0464a3b5122e596461be5396eb93663a2a655c759331) (br 86 (k 5 9 0x17e9122681949135e89ba445f1848144d324d612df) (br 81 (k 6 10 0x129475923c9733111d649325491e3257223a9a96ab925ac92a44198b7c3d9610d45ca144da65be91) (k 7 14 0x19a9911794a164c63a9eb643cae445efa4e91a8e8aeca52324659c757ec9132469928e88d325231720a299a28b9326c31d1325cca45c906a217449215895845a97a9913a2e97a9689a36d239ba268eaa40b47d969238e97ab94082ce52a28978997248c8b55e6e9917248d512fd579ba14a4a6e5c92b614886499b294756b246cc892a2a538906dae63b6125240a1264dd662df)))))))
(br 143
(br 132 (k 7 13 0x4951528a42e4b6d17f5d2b451cdb698ad5ac4692f254e64611a9ea44d919aa927ab15f898cf4ad5aca434e52515392e52991894a36b15fd948ba6e36d3745d7e2622fc9b92a729751cbec5e46bd1725749932a3694858a632913194a171b469312448a9853ac916e112712a446a446fa8ab15f8b924ab0ca49d57d924953956d1569897b13515aca3a56df12eb396f251625c93aa8ce6471d) (br 138 (k 5 9 0xd316d555729ba36a4b2445e6a2a63a4951b64cc48ea46d9) (br 148 (br 146 (br 100 (k 6 10 0x7d28b5d0f44d2745449a4ea8b4d16644c4c11b51c8a8ab09715a6bb31195a8a92306b5da54953662ae8b4cc5494e6c2586fb1d) (k 7 15 0x3d43d3748c919e43ab4c51a5c40ad4aba8a45cad2debe644732261e2fc9762d77151a28828d29ab4abb31336461dd0f33caf25d1729da69b8c092298a348e8b53d28a34a7a89a626d169a691a4d5aac45a866c8cb558a644dcd348d222f662a88919eac2d921e919a64c56ab9)) (k 6 10 0x28cbf12e59ac499102d92e42cd31648b736d7e534b333e5a69cbc297495890fbf8be1369745e261c54944d924c52d4fcb35cb7c56ccfb08d3325613670b39)) (k 7 14 0xa3969a71d2d437c91cbd4d8e8614d53a9b8b12be4ca2ea6c76724e53796a36c9064b32a4d34bd9199e3265e1a656cdbb9a5a9bb25994e62e25a4ea36c95489c9536125a69d4c17761a68a5a4696d36a68bb263a1b49d2c52d2f4146e25e8ea5ba2f1d5ccc42474d4d6a29c917236c99884b91259a472f2a2b497240c944e91e5ccc4a2ce63ad9))))
(br 149
(br 146 (br 136 (br 148 (k 6 15 0x334ac99a91a76bf14d48d339bafe4bb2e5b9232dedeb3b7ccf2968994b2d6b2aaa76a8a932f2c2adaa2a4a9a66a773f29a5e99b0f) (k 7 14 0xb52345e9322d59e91a9a4b74ecc8d3c5899bea3c5f92e6999233e9649ccd8789791a7455c6725ca76795e29c978793f93aac2a35953ccd42e9a9aa469785f96e6fd6d0b3667622458c24a93657a4552324699afd2725ca743d5643d3337)) (k 7 15 0x54487a6e679455dd373349b99f59918bf34e3a1a71db09234dea2b111d9488eca6c213aaea3b2949ea2c9091b7ca711d64ade52b91299ba6a4de7a48e7ea489497b234d5553245f9566999293c76a2474b93243c93746992b111aa899291d089bac70233d0b19eada4f1db0c2464a6aa8937546473912324f1da8ac2d9)) (k 6 13 0x33c9b8d32be4e2ee9f94e4bcdc9acbd275f84ea8e9fa4ed32fca3a9f4b4b59e55c27ebf324b525f0697cddbf1127267c546f9114a59f1d))
(br 152
(br 146
(br 108 (k 6 14 0x5ab22978abd2d134cee6a79a644529536aa91afc17b2336ca69555a57b115f8b753cdc25c9f25f374294e444db478bf4dd6f0f0bd88a5f271114a4bd9ba1e2fe4717) (br 92 (k 5 12 0x26d3f23d131138ba528ea46df4bc59a264b95647a7c649a6a709b89a6ea7c3d2709b6492eb7) (br 132 (k 6 12 0x48d13088afcab2d696aacfc29da62fe9691cbc5c53b4bd352bb295f94e445be5b89d5752964cdc6da5f27) (br 100 (k 7 15 0x474a2a6f171463daac276a6cdd134fd2788a362baa6ab3371028dcb5738b855d7f1715765d7edf91a3b5b0bf2bc7b29d56919b68ea7733055dc5598ba5e88c545988146c7d37cb75f9912c24da68bf1b95fcd4b090f5874aa2ababcd353a4bc5bc3cdf45e3b29) (br 136 (k 7 15 0xa695b292f4215292ac95274a23e8baa90e64e91e5594d949a42755253652710bf454ab25c5fa4696d6c96a3ab5548cd94a0417e69ab45fa6ebd474a2149291e8bd2b51db48819696a169694a214afcd325d2d2d52246a248e99a2a65a949374b56a604914a51ab1) (k 7 15 0xaad34cd09729cf21e4891c4311ead2bd1d51d2d434c974d63ac696e9bada6694d45c66ca51d2469490f4a63b6928848ea62796f290e48ba1e894e51a48d1d49d1721e9b89fc3e2e43e472924733454f22468ba3b5b4cca691a34d698eca56a17b2d6b29cc5ccf48e5ab1))))))
(br 138 (k 3 4 0xdb2366fc74cf) (br 132 (k 5 13 0x37ca3da4097679578d34d6d88a726fd55372234b2dac9) (br 136 (br 108 (k 3 5 0x1374753f49d17) (br 100 (k 4 6 0x252df49ca730acbabcada7699a52bf) (k 7 15 0x16a69155a699a5eca428a94afeaab4a9626645966bf9ba5a4b96a55aa4948b52ac678ab22d0abf16aad26d52811a6a5a6ed2ad29692e28d565a8b525cbd48a244694d4756a3351db4a9626e8d914932b65ab1))) (k 4 5 0x2e4879a72f057aba2edf1be67a5b1b)))))
(br 155
(br 146
(br 156 (k 4 7 0x64c8c91d648bc2c8aa46acaa238a1329) (br 132 (br 133 (k 4 7 0x2c34b514ad4f491add27) (k 6 15 0x274296aaa77151135b25eb325c8f2ef3f5f8b34fe4e112bf34cb12a4c96f89fafcb525d6f111be5b894abe5ed6c389633b276ab46d7e16e58afd3723)) (br 148 (k 7 15 0x88ef464aa2b092342d626c92356d6917dd2a16a8ac34d88d6458aa2b9161a6afa1637db1e54aea7a5cd974f6b38b26ab8ad2aeaa29e92f42d17ace04b997eb095d17ebd2b6c777222cd1235a4b4adecbd2e2285a2b3b) (br 92 (k 0 0 0x0) (br 100 (k 5 10 0x599f6fab689d9345da691a1f52d5585ba6d4f22491a2a9fafd3b112c359) (br 88 (k 4 8 0x44da459264a90bf96d64b5153449328d) (k 6 15 0x5445e4d243cb725d32265122f4cd12d2897b6d12266d4c2c9a49d2b6a8a1759548aaad214afa1e9690f4ba3e8adaa2514eafd0f45c2757eb708f5fa1e5b8da3ead5b311)))))))
(k 7 13 0x45d692cc4b92f46d294cdbe53859a9e4e0b12270a37ee656a9f4d32e62f0aaacfe2e4b4434a5974cc57252b794b36d1799d3493b166da968dcfc15f06538fe971773f8ae5de66b35fc444c939365b715))
(br 158
(k 6 14 0x91c9443e3a8d88eab291a2e1ea6b515864ad91beafa1e24445d7e2cd13879a6918525aac489a6459ab691ae448d22b0b664b29094afebe17e55cfe961bf5f13b4d6beb4d454b89aab09)
(br 137
(br 136 (br 150 (k 6 13 0x1662b4b35795b53d9f2715b2acb333cdb5dd5393afd3f27e67cbc9faee2bb7ca9867a9aa9225895668a648c2d6ccf5e652264a93255717) (k 7 15 0x4bb3cdf2bc8b94dc28a745d5a4d8df45d8b4a6e646f0e2b49b204b1366fad30d36794e57aac6785992ea91528128a2f522891272b56d449530924ed9aaafc2bc535124b966bf2528db7eaac90a76ed8f97aae2ab5753d7e34dbe5a8df64da49face6f82d53ac5cd4ab54d454ed3928a9caf3294ce2e45eae33e8f4b)) (k 6 12 0x11510f0934bb7e3a8bb245c70a25f85b9ab6a492f21f5729caa9a71722e9917e6fa2ec92e64a24a56c3cbf33c55d2f4bb7e2b2923a94a4e8b9254a61e8ab641a72f67825dbe47afcb56d9394be2f09))
(br 167
(br 156 (k 3 5 0x8ba2a59b24d9) (k 6 15 0x2ac6485491564a7425d1554ab244a048ba4e538ce56aad7e102bf17eab3b8992b4a337d3649ca72745f95aab59858a2422ebf4891a6912e9947c44b912f49d7e23e2e14f335261ed9))
(br 95
(br 173
(k 6 14 0x1354e53b91d5d5352d3359d1b0d92a2c98e8a9adf5552d2d88cfc88b3c27e47a8aa9d552d88a368ec9c2a5792248f089a2ca622589924a5615451148db317)
(br 185
(k 6 12 0x4fd5945d27a88b749e668ac4422e8f23ab72b5622dca36494548d3f45e23291154cd9293ce488a2a91a1e4762e93b645856fa5aaa2971597abe4fe669193f2ad9e6fa4f09)
(br 203
(br 179 (k 5 8 0x22297cfc6d22f230a59b73f43d2f94a5c58a72848a6cf) (br 147 (k 0 0 0x0) (br 139 (k 3 5 0x129544d943d5f) (br 135 (k 3 5 0x64ca52328a66c44d9) (br 111 (k 2 3 0x13357d1b) (k 5 15 0x151a59a6aacfc6d27e891559fadc97c54aaa977727f2316f6f12ebbb3c9da37573475f))))))
(br 209 (k 6 10 0x55c444fd23a2b3255d4488dbc52e7e8d92387a5e4fe2f290ab4ee225892784b3c43d1794b3245ec2b7a3715) (br 215 (k 6 14 0x4a4db46c9799e879298ba4fbb0b4cbc6d33d23b3833d9e7e8795743eee33d4e8b909939ac444c9b396737ceebb93b46d6e4ba4eb3) (br 221 (k 5 9 0x12312ea6a2a91cbccf0b79491d889b30f13552e528aa726cc5c9699f27) (k 7 15 0x33d152126cc6d7b276bd96c4b24edb13b52d3f448da678df4beae08933ece6723891cbc6d454a5a76abcfccf3b9151b4cf43d4e146ab4ed4b8ba4e6b1928e8ab23cb7888a94448f408b7588976f8a5ca53f48d154e62e25e4e9b1294e56248d22549b264897d9c9727eb755e2259d77678589532948d116f97b2ae1e33e4eb3)))))))
(k 7 15 0x85a22df19291a5b17129a690f2ded29f8145a64b95696c45394259e324cf34eb6a70cf52cdf43ec22a5394255a4b426cad5baeeb390b1fd2e53c3caf1569696a53a1ecf25a87c9c84b7ee648d2733eb6b3))))))))))
(br 137
(br 92
(br 111 (k 7 12 0x4753508fb4e3a23ed38bac42a299c7562c91318e9929d17e2fcd38b9aa6484b96b0f2a2c2abebf4b44eabec9262d38eca43557e8f91f699930923a9a9924c4972cc57e3a8b9024ddb664a26531913b4be6e43aae2746d4d52f64891305aa12f8755e3b15) (k 7 12 0x325250d58289d64897b4c51b254e19282a9d2f1f07f4c84ba665e3252f518d35698225e9736d1e6a860a3ed54fc5c69a0a6d898b64db3264a4c85455f38cbd465690516a6cb6d820e248983293244751f196ac3c3faf69aa4e698d929d1711747b6cc94564a4152f4ed293251d8d889455051198e8ba3693ac951894a2a82a32db5681f5b2949098fa244092315295aabf))
(br 86
(k 7 15 0x9493347ece9bb7c8713982855c14b58486fa4b2942632cf082c64e284b541bd9b16aa3d2cab67c44598a7a9d1749d9e23e33d66910d5a6a7694a2f612528bcc46794e99c44369122756622e3e711aa8ba22792224466224d1e8fa061221e93ca4949298dc15172528aa3e4eb6c4a512599494cd9f115493145c598b249c7745d1e8f9174eb3cdb0fe45b4d62bf)
(br 83
(k 7 15 0x2449292ad946446e62b10d94ce7e4ae4e9b9171f898a4ed933e3623655c9d57b5925253319782adb299cc5552e894cc4cf2989999e9fa4e66cc52519f1933c4497a1e9b99e4d5194dc6c92264a74b62747d2f47524c364dd1f8d88fb249fa628fb6536a31196c92f4951b64860c3d1f46e3a30e5592e4653182a5a9bc9e222224691e4a63692c652f19b8da5e47c14ab43d9eb3)
(br 77
(br 95 (br 88 (k 4 7 0xfc9398905425298f966df24a8f) (br 136 (k 5 10 0x294b324e5ed6f4ce6e36d338b99f4dd6f2bca4949fc48a4c4c4b3ab92e465319ba4ed9) (k 6 15 0xdb494d512992a728ca6240aa237e663562a3088b8bea325ca54e91b274df49b240a544ca53d6fa3e8aa3651aa44763651891205aad9))) (k 5 9 0xb13b91dab88e59c8ccdc6f3392edf49c6fa4b0f))
(br 74 (k 7 12 0x3250f444af15697a1e4bd254464e1bc8f438ab2bb3c15f82cdcae4452edf1aa37d5246c75354df47c9d4559241440b55b224ea8a7e5992e9d24ccf16d576329395246b662246cb32631104eaa51b34e624763e59b7c6d9173f91a93a3d62bf) (br 71 (k 7 12 0x60a1243db288a24938fa3f91b3121e96c94338fec386f25dbe9b9299395e4d54787c642953a45d9e0cd2d6622d4cd9ea2493c946da2f198489f9463699e9d17a971271fd3a499aab322aab0768d916b56c8a8a4f314f493c9562bf) (br 68 (br 95 (br 106 (k 5 8 0x849b2712324993e5299281244a499299a3228c9124cab2cdb311) (k 7 15 0x1929d2ac464b14c64e3249d4ba6f1b232928d9988c9366aa1dc975982f48d32652679b33119ea7a2ec5af2472cce210acf15692b64ba34cb133c42992d933c4445d524e88dca4914659a5a9056c88d4659223ad94a4cf88a8c0a982ca4d398aaa8a8b19291da4a7226f0545e120db94aa63229226ebd5754d1f6624de332922e9bcce2246592df)) (k 6 12 0x1054be4e1118d93319a390e33b3c465aa92a5e5599f0f25c88982af232879192d4d53b8aeab9119b8574dcb59949d4452edf)) (br 62 (k 6 10 0x2646f9522459e156cf4cc44c9126c11052d50f2659ed909d6f897266a9156cf8888b8ee4ba8c51966670ae4ea1451a2a27566d56c89d1d51f36592bf) (br 140 (k 7 13 0x5ab64a92444b94a3559e710d567a2a470d924d2933e228d9156fcc46f97e87a3623a84b7c54b55112453a8a88d89d6aafdb221c8d2a288a64df424558778d9be910e2295aad96789d1aa6fa2237d22cf1aa87982d920899355252ceab92e60b7d371056792f271aa60c3ccab3) (k 6 10 0x82a5a8796adf3041630524509325be8d89fa2e93b64b14cc93b3e22bf22a67a4e3262e2c4c94263e43c8e9b64fe23572226dddcaaa5b1749e623551121e6fd9c9717e6f9aa88d5c88c9d6725))))))))))
(br 140
(br 89
(br 92 (k 6 11 0x26d0546c8f6ac7c0f31f21d276c91b4e48ea6e3eb560a1750564adc47582b095719c4a8a25592e8f1562991e9f256b76a9930f11f8ea4647cba12e9da592adf) (br 100 (k 5 11 0xd54451b1aa2ba36a7a1e93088ca4fa8d96e6aada3563ad903fd5daa9c9058dc7d15) (br 108 (br 91 (k 5 10 0x23ab8882b0a829886988892ebd114c488a63613ea748ea2291) (k 7 15 0x2745eca4abab927b589d2448905d4e922852aca933c4482a6a9496d2f6231b09382a6a928459564de0cb52545a92b6b88a3c2748eca571584e2a096d476221234d4e220a229d1e4d204f99c974e9c50a274511114e90a712c8c2545612da8e8fb11185124444158459504615a97d2236d4f52ad5)) (k 6 11 0x712553acd0574e8e6559278d91ecf13191a76aca6a8e923090468ea82a3b296fa7a23adf8fa2a2751b4a44eab59ea9))))
(br 86
(br 92 (k 6 12 0x10b48d6e9cc7d272eaa4afd0f45c8b91523f1b5f96e879294d64a60b6c87851c7c934557e5bb540d58aafca34f64698a2e454c185869a04af8876daf49910238b55122653adf) (k 7 13 0x14b4ecce465294ea4b3453b6c8b8ab23e922cf5b52c8f11e94cacab99b3c6aa6a48951585311be99a460b090495022891b292369cc15128a8db4154e48d054a491c6d9e0cf40ca46fa37054e8d319a9d1fca722e46e9299b3e22a9))
(br 83
(br 92 (k 6 10 0x45c8f36d1f20a5fa8c2fcbe8a8c93d8db2fd4ab711f49d373260a0ed3f14db612e4dc7e171b11e448f623d2e8ac948ea0ac1) (k 7 15 0x1054ed294c46499a1f4298ce8d97c8925db255c8b8fc6707e3397ca59992b1ad9f110d61ad0a8dc940814e91a8eb662212f114559211d6cc457a6687d1ae4a8da8c1b25badad6a5a568d9b61291cc812c8463ecfd37254cd324be8a94ab7))
(br 95
(br 103
(k 7 15 0x25d174242c35b1264bcac530ce23a2f8b0676c88e8ba8d3a0faaa94b14e62359c68a28a9da4e719491755c449487d11cb3c5c9751c94ab92e9395b53c3715284a5d1f51c6c929568d8ab09f388fabd2d44aa94669565a92a792045a9561bd3552a26222469ac6d2584a3c388c2294bd4084b8de4391647a749313a468715057a23d1f08c8d1ad129f0898b93f234ce4ba8c952adb2d5)
(br 108
(br 138
(k 4 8 0x2dd095b49b8d6aacec6ad3c6da471f43d31)
(br 152
(k 6 10 0x22e8e91d9cac2b728a274bd94955ad87143eda4a50f2acbe2db650bdb6cd66e23d2b1127a93a3f1b)
(br 145
(br 143 (k 3 4 0x4aeaeb7139a8a82d5) (br 170 (k 3 4 0x1514f5331aa5ba2327) (k 6 15 0x12b15b6b53f65d339b91ba794f56e2e93de48bebc4ce6ebbabe46e9e8be2ccba662ad1b938ab8b927425339bd9c5ba4e471419291728b37889411464f957176aa4e6b)))
(br 75
(br 143 (k 3 4 0x1172564db5539) (br 71 (k 4 6 0x4ac5b90288a6c8ba5687a2cdb) (br 44 (k 3 6 0x2ba7288adc94a14a3) (k 5 15 0x298d53390a2ab5b6ad8b5ad3b4ac8b36c9b5b9467d05b9467dc183eadcfe230b78ba4e47))))
(br 68 (br 180 (k 4 9 0x1571dc8752c951471726b3743d1f) (br 187 (k 3 4 0x9ab54adc4525) (br 194 (k 3 5 0x1174745eabab6a3b11) (k 6 15 0x11f9fd463a9da0a9aae24d6c226cc9254b92d4e230b544fc918ea6b2508f93a6e5ad454ed2728b1d9fc44829b688a771b)))) (k 5 13 0x274952d9b6aba3651e2d2b23a8892b792368896a9ca9f6726a88d54339466b))))))
(br 138
(k 6 12 0x494505295cb5427c935cb6c2c93d2f49d23f415cc8c5cc1464ab294a0a4d52940ae2b0a628918946d9292a44bb96eab88f4c66e123235063f09236b0a7292946a9)
(br 143
(br 106 (k 5 7 0x414a8c8c2752e288a34487146d4ac90fe253515dd1224d4a2af5150646b9) (br 141 (k 3 4 0x6496144c14db) (k 6 15 0x64891b24a25299a36e7225d2607f64a5ec2b71052f53a5a91a4792a6495e2964a505ada569d28a7e1fd2e3252632491ac2a2c750526e36d7264ca512df)))
(br 148 (br 73 (k 6 13 0x14a9f871256620fa988d73f45f1616f3f28d5f27f2546cd537c5b9ab27ad835cfe56c910f5b9468d90f4fdaab9) (br 63 (k 6 10 0x37c52a62c9204479466aa36892444892e528f2348e23251240c4422eafc8c976f99a17a4752d2d5022891adf33512a9) (br 58 (k 5 8 0x42b242a51248864a25235cb7cbc8c91f5124b91f2524f1b112d5) (br 53 (k 6 13 0x5ac6714c0e2a92e4c944ab610234aa4c92e44e99a519889b972ab1dc8b2be46df23c225bea30db444c9448b3c5c99cde4725172d5) (br 48 (k 5 9 0x2c238b24a90df1c5525299a22593110572d55b9faae93c6cad8e296972d5) (k 7 13 0xc91be4eaa4aaa62b90df275523557224489648bc275924c572391724486a45d27d7af223aaa4793437d5237c853251208e3e9c561505315c8b746d2249cdf43f5662da314c6aaae91a363564e9b9bf5bcb90c37ca323c64c44d54493b49e46528df44663330a54e92d1f4cd0de3b956df28d2546cb75487d224cba6f9d59c474c5556484eb7d253557257)))))) (k 7 14 0x9aa3a82b7c6fa248124509334d51be5b864a7461888b504d0ec9b2553ac94244e9aab90ab6f96ea99184e92b11424c936c49902d55284fcb917255c8dbe6aa74be091c75054eb7c9a9b7250a92d53a0fa98a75926dc44276a240ac2276225cb551333))))))
(br 149 (k 6 12 0x9734c2f1a63b23c9b15713aa3147872deea2dd554c6b247c9d0612752e60c2ece28ec1abf292471fa5b7c6fcdc4ce0a9dc9c2de1626a8f1acbd5053b4a5ab0f) (br 143 (br 111 (k 6 12 0x12316ac125c45ca92549ba8c51988954f52e2b6baa66a7b6e467f09b2d43b9164da5e3a4b47d6492d1931d948975ea251514b1470b46cbe1447d45d1e2a5369d) (br 135 (k 3 5 0x4551e35b54b7) (br 91 (br 71 (k 3 5 0x1fc22d4a4eb4c97) (k 6 15 0x11b5acabad70b22cdb0d325db24edcc3e9268b8c936eda5b71abe891d5d6b584c14e63a968c934d1b4ed6c858fe4e9926992e2319246d2e2f077699924b8ec324a5a36972f91c6493a4b8d5275b29b)) (k 6 14 0xa58f64d90b2fb546cb04649b6124755445197daa3553616ad52651e2d42d1358d10f6d5745d4b465414976088f26e369f)))) (k 7 13 0x3552e4fc5c4a51232497858c12e93adf13a1029a9832512e91aec988ab25d6792b64db47851d6747c2c91c55be939153044fe1699a2ad513a8ab7e1f4f12d2f51b988d52cea5ab32536c6d9a6b749c2b2a2b54d985a2e6dc3c9493adf47847c3d2713a8ab7cd657c9927c6999285add2737cef37)))))))
(br 132
(br 146 (k 7 11 0x5c452c699ac9b91ca494b241c652d517a274bd4f652db08725c4dadd37918d54a5b74d14baf99e2d8cf458d659d5749eb62a4b749ed648db71d0b9966972e6b71173729c6f96c6ba5891a2ab729db72f) (br 86 (k 6 13 0x12f252d522c39ad6189a72e8d3de96a5aca544952225625cc144590e9b866a2d6f230b65898b225162e4a7358df234a957eb717) (br 92 (br 141 (k 3 3 0x27b0527f29) (k 7 15 0x99a47576d9365cd2fa592f95905ba8dbb59054551db0adc23ac934d6f392d6a58c95b89d9c952a323a368b1b69314fe7a5e8ae2f62a2f4c23583892ab75b49b2a53a48d2947512df282b088924eda14a5d0b43dae97ad5)) (br 68 (k 5 10 0x13d416a236d1a549a72f1494f555a891a4d9314f54969b7c829b694c6c48e92d5) (br 158 (k 5 10 0x4be0b915b46d9529c90a36e365188bac4792a5be669b295) (br 164 (k 4 7 0x274a75492336d626a9b295) (k 6 15 0x1c494a2a539046f8835118481091b54b54e94e913643349d13aaed15615b497a9cb6d344da97375b91726f2f5196d334415695894a5499a956f89bc5c599ca3628d3946ccb31)))))))
(br 108
(br 130 (k 4 6 0x4a972d528c2e4b1a4a831b15245497c8d72b7) (br 138 (k 4 7 0x135525411414e52f5c9131d23b31) (br 148 (k 6 13 0xb914d5b94731122b0aa24a8fa5c85ea9b415468a5372a1b74546cd528f0266d6bbb9515342dd5f2a4d3a59164da5cb333e3a5751d17abba9b5116ed313a5ecd66325) (br 152 (k 5 9 0x1171b73532426ca392a720fb535b925478a32823aa2eb75cc751b) (k 7 15 0x4e4a7525411aa9ca2427b235b897225236aa5eb926a1731d36d23588d51f45ad5b8ea2e97a6a651535bd458ea6b6916e51b2555a8ac226ab1545619c89b4d4a990247946b787d135aa25d235cc744a9734549e8325)))))
(br 100
(br 130 (k 5 9 0xa6a5e226366a8893ed246a962b0ae491ad64da565844ee256b6f89d37d4627489a6a5f31) (br 138 (k 4 6 0x555252466da3b4917292aab4123b31) (k 7 15 0x9d1bf29123a8a82d51235b98345d296f9236aa5e2dd5bb0ae4535be9c9614e52f535175b8b737e533113a26d6b22d265252910ab696e93cc4a28d814f5b2b96c3b2469aa3a9493a6a8a75c8fa9b22d1b4b894973572752f25223696b5a8d1b26a38a529cb544a536df44815c75948fe9badd1b3556725)))
(br 92 (br 148 (k 6 11 0xdb2e6adabea894b5aec7235dcae8b1568db48d7b3113f4e4a525d6e51931294894fdbe6ac75270a25292e8da5e519ab05) (br 130 (k 3 6 0x538fedbabadca3) (br 138 (k 4 6 0xa88df58a831d58c9a8b728e3b31) (br 106 (k 3 5 0x1411d49314461) (br 142 (br 111 (k 6 15 0x9aac50e408ea5ea2e528a51d48628cc42c5164da563fa5c98cfc654bdab96f2313652a7ea4a4689) (k 4 9 0x9ccc5b69192e57d4ab74bca3)) (k 4 9 0x4c426c8758abe9a97b234bc505b6ada9717)))))) (k 7 15 0xdb34e469789bb6e2e67c945ac9b6f99f0529a978d32a64a4a8a9c96922c254b7d131d46c56a7a16ed346c2374956b7d61588a2b3cdb2464d59e6dac577929616687d234cd2c456c89244e2a4a6edf58495cbca5ad626aa967a2e224bd2b4a96dc966293892b7c49497294b35b9256fac63b2923aa68a2ac42264b1d94a2b39)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, true), (104, false), (128, false), (107, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2.main
