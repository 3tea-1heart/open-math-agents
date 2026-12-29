import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3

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
    ClosedState 115 238 (0x4a0040000000000000000000000000000, 0x540001ffa0000000000000000000000000000) ∧
    ClosedState 115 238 (0x2020040002000000000000000000000000, 0x9ffa0008000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 93
(br 86
(br 94
(k 4 7 0x14258c24a94a4c11aa9798301)
(br 87
(k 5 11 0x212265a25f90969a2e9c9be234a560b84425a266adc305a2c3)
(br 143
(k 7 12 0x5c8995a4b9b0b84c7054cdc951c2b9a0b4418289266b92a7264bca531d165096f3125e608a5354f2ccb1225ca53057253535515694486a8fc249a4a14c95301262504e1294c3a696e4f6364f65f0918329)
(br 150 (k 6 12 0x8945b525bcc499284a930444c834dca79e91b99b849b8c734e2693a5634c8ac9e362dc93264a1868cd30647010d329) (br 80 (k 6 12 0x2c49b2de02c735ccd080ce59a44d2b48d176bb84a92823c93254b4463af65196ab9c244e57352952c1) (br 171 (br 52 (k 5 10 0x235269bc04c1344e15648ba374108d2a5378aa5e89a4731) (br 38 (k 4 7 0x709833911624ace66ae45898270a628918279) (k 7 13 0xb1304d10a525f22469830124ec0d0499a9691a5e41cd74596f3117244982549a22de024e51b70a1420dc26899180895608c8ae4892a53916498a02c142854989522348344dc22e4992a5a20cf912360260898ae42c98339564892a4c34288c5c93254962609a24e5354f5c2455174bd0d46e8248d152de623113254962609a244dc2a09334352f44d2308749a2c99ade623f))) (br 52 (br 192 (k 4 9 0x33083a5e7f515692d5276726acd) (k 6 15 0x2aca938493a2e6ba0eaaa26b6a7a41d17c992e4e509be87f5ec6d5a4b5b39011c36544d9a35c83e4d7d59c973371e93)) (k 7 15 0x3346fd9d47129be99ab3c9c89b5c36add070d3235622a56e49cb7558a9225c220260ce44d9c260ae470a25291865baa5262c4b72ac9c912e10b798ada7099a5ca4c2a10eb12ac99adc94b0c45d1370a5255861589865b8b754a4c462a4c13454121a9eb847096f3118870983394a4892a4b908d589565b9c2851f898ae4c13444f63689b849b65))))))))
(br 111
(br 94
(k 3 3 0x2cd57262a1)
(br 150
(k 6 14 0x384892649520286912b522683a2a9192a98ac52902bcc56109b414e529869314e52a4c539508b74a52780b0425562d306089b0d49d2346dc2d50b180a52c7)
(br 87 (k 5 11 0x44d154a5232cca713d91a5e84a1a4262a94a26d11527096e44d3615d4ec92128aa0e52966d3) (br 80 (k 7 15 0x16f3d585495b47096e6d22691ada7d2368aa4e4d96e9d2470d1c22a9365b915b68e126cb73690744d1b4544264689a2b7d3e913468a3c9d3d4dd3313ea9cc52f44d4186b444e541424b14043993aa29a89f4d9235b91ac7135418e64c53d918e11fc8d296262962ad709b2de9abe91a4c5235061ac1) (br 73 (k 6 15 0x43acf134a5272dd0730491a2a4250d1631520f23b996715e2626c8f20f562dc89a476541f3a5fd9759c572dd07c788f16e9b20f0241e92116b3c9d3f45513abb444f64648e2a94b5c2ba0eb3) (br 171 (k 4 9 0x214294c92c4c18aa1a89a6c8aa72a5a8ad7) (br 164 (br 45 (k 4 7 0x44d07424234b7689af234a50d) (br 38 (k 2 3 0xc9344b1) (k 7 15 0x9531cc9162d714d4c92a5496246b44454e199a6297a12344b391a1a4d53331e36346528527ab6a9a27b7d14b4d368652553a8685423489324b16892a6b9363844c8da46b44b13248aa26a5a128dd7c3f946a94288c1f54d1748d1b5a241cc75994e310d19eafab6a9a224da46a1a3f))) (k 4 7 0x951095052a54b45011524a93b0d))))))))
(br 96
(br 112
(k 5 9 0x2274d4b4586a24b4af32662a0c353914d59672beada988b5cc5395865a5055b3661ab9)
(br 84
(k 4 6 0x9523496ae496aa29cc344692986b44c9)
(br 91
(k 5 11 0xc94344d8936b99b0120219b414351540532b4ab294b4468992a1)
(br 147
(k 6 14 0x21aa2a7c5791a50aacb2892349414e666a2aae2e63e9697ad51394552d80a1a5c9a2a0b3450a1ac9151a6b3a9caba545011ea52be8ba3689330d0148e5a28b5128b392e5298697ad9)
(br 77 (br 182 (k 4 6 0x434b91318fd045ca1ad92368ab44c9) (br 175 (k 5 10 0xc9294af1864c94a64d34a0a62948f457df49894a6d131284956b95e8d0c998942bd) (br 141 (k 0 0 0x0) (br 196 (k 4 8 0x48d2d4a51f52d3321a89a4695a3e94a677b) (br 203 (k 5 8 0x41d4747d132473f23f332fe48ed62854626f2351d1347eae2e60f7b) (br 210 (k 4 8 0x404d14344c52d80a8e2f62a8fa537b) (k 7 15 0x4a4d122a89d357d1b499a2691a530d19322e62a0ac286901435b26bcb450af4898be86ace50afa4357dae97a5517e4f95e4ba344b602b0a528694d436625092945d076b8bf91e9f6895d64d444367222e62948b4cc50d4a4a1252d922a94b44c9a8f0429a6499c35ea6a3dfd6b246a341ef641e67b3))))))) (k 7 14 0x1414c498a2a9cafa2ea52346ba66931284d146864a84b32fca72f4c75f12a509664c52952d3368901254d71aea12528ab44fe255073444a966509a28d078994e41d68a34b65291424a515689fc3a202a7344b32845093368a34562bc3254e599a2509fc72192b329cd72468fa2a94b448e2c34d3455d174cd2530d22aa0a1a9890d4c5a294a34aa4dd3f4cd2f1af23455292f4c751))))))
(br 131
(br 108 (k 7 12 0xb9604a114a5c8a950d2458b456921a5c9426892f4de93612c216193a7d2f234a957d422350d58ce4165494a87d5b49f2c572689434109393a5e8fa2e3449b919463450d58853a5549504b16a8a15259351) (br 104 (k 6 14 0x1154d48ade4a9324ae965b6a1b4122aa0da497a6ea09936110d45ea35915799a1aa2a969fa5e95a2ea3a2a8fcc452e6a4ce82a8a8a9fa6e98a569793324cd358e3e1ab4546e4749) (k 7 15 0x9ab5cd305ea25aa5f9ae639394a8b123c968ba86a9ad535cc75c85fac4bd50cc40bad52947d274b12fcab2f4a32de6250aa427aa8c9d3f13ac6a7a5ec551714d4f4bd99c8e625261a27a5cac266a1aa10b191a6297a568da1b4910ab2d5c86a2e8aabe72c9)))
(br 106
(br 94
(k 5 12 0xd2b496244cf458d244bd1258cc4792a545048d373d2352f80b644c51309)
(br 150
(k 6 13 0xb6ac2869415cb64b71274488122cd349d7246953310b22468f9b3495459144ac221a999ea625a8589b3494e4c99173158572e1)
(br 108
(k 6 12 0x9b214c927a892a24dc342348b8aa46a69155391e12e9b5ac0412f015c551504b14da5448d2a8a99258afc24e699c34d268b0ce5412e9395261ab9)
(br 143
(k 6 14 0x58c2541089648ca7095258cc4266c9524a998a824c612950952ccb52669a368ba3e945506babe9414c67ad1097bcb12a4912919418aa63011418aa62b9)
(br 73
(br 171 (k 5 8 0x117314bc26e729fa8b232471522b271c25ca831b) (br 164 (k 4 7 0x11b16f334c50d263151ae4b96e99c8c919af2b) (br 192 (k 3 5 0x435134551b0db73) (k 7 15 0x59d2325f2711e4a9726725ed72dc868d124f0191933899318a8b92ab098dd944ae9a97a362f25993aa6c8d0d44d1546ecbc72deb3a9635d06c5aea36a6610e4ec9c6759cd72dee7b913f91a268aa362626d2cee7ab28a8a8a998a139d07f93b2eb392e6b96e2372727cbf59cd72dee78f))))
(br 171 (k 6 10 0x1394c53d2a298c551b1c264880a64a93253648d1546ce16b93151d33455721324a9729b234b72c446aa5a285) (br 66 (br 185 (k 3 4 0x4553d22a98a1b49) (br 192 (k 4 6 0xd14353d246a5a128aa3749) (k 7 15 0x4c4b0ce53d45498a728aa7a3f26286a7a455314353d1f81c9ca8298a1248e1a8a8d14f63695d244e6464cd4b89a2e84a2a1a29ec8c9ea6698c552ba496c98a2a2e5319ca7a5f54d4253d44c58aa3154c49ea470da4f1c426825a6629ca7a8a85fa7b23263151c31b4ae93b927298a1a9e9234254b4551b4ae93ab12752e624c62a9ee7442662a0a36586728aa7a226d12fc8da6caccf5614ae938f))) (k 5 11 0x139514638e12e67299a8b234c45d6a299c2468a66236631515284cac264b1274b970abe699531b))))))))
(br 91
(br 104 (br 141 (k 4 7 0xac8aa6bd257312f1f0da3e91aa1) (k 6 15 0x1274dd235153313d40532acad264a929991f8486490509334a18ad348a9094569b75246a291f42515a6dac86a9a8aa13611459192384a672f)) (k 6 11 0xc938425562949322149370a125eb5ca9192a70b135e0231e125e917425c25485f56c2ae7a959372345592a1))
(br 141
(br 81
(k 5 7 0x57c8d1092f54335192a9226958a14b67a534a548db2284b96499ae1)
(br 76
(br 94 (k 3 5 0x2245994e6bc04a1) (br 80 (k 5 11 0x1ae5394ad931c70b44c90e122ac6599927d17270cb491a2a449668d1c2cd) (k 7 15 0x27aa691ad1274a92c4b9334b691a668d1334d2344a72e4631f054972288c258d2541404d3571c266cb464a1270a0217369124cd4cc46b1e92386ae384cd96a1423c976986d1f4976899a9309b3e8ca1af01448b14a82fc04815054e0bb3d1b48d1f5a2d9)))
(br 51 (k 6 13 0x9330c6697a4e9923e92a689b44e89f30cc9a6a72890d321d3e4e9865e993152922ad429697b2325c2e53d2248d34446a84cd2569a438d32a4e16493a85) (br 46 (k 5 8 0x13f1f1344f986931532d1525c992d92f4a090234e0268901345c285) (br 41 (k 6 12 0xbd12e1167e649676111735e2a1149d9f966490ab24dc26193e45d934d147325b249ce417a4a9b54d2767e284b92c49d2f4c98a884992a127270ae54a35d1231c7f4b96685) (br 36 (k 6 12 0xa1142648fa4a9a26d0c93988e49d174faca94a731517a50a245097b232cc528c93e93d2686494a4da68b1324a5368e14e8c76697a4051a85) (br 31 (k 6 12 0x8abcac64399259d84950a12d4b970986525934d25a3691a66ce42ce3a9424d4b48d3f889325294e56936868d3434cdb3d234bd6c88729e664d5272358e85) (br 26 (k 6 10 0x2f45097a6cd84951725a99b4d0da3eaba9699b391125c92a40909325426892734e0254933365c285) (k 7 15 0x12980af4a109d2d4b9708d14f986525934d25a24f8f6adb244d3320d4251d1749ce4648c92daae93450aae7d4b48d3f96d635575a539368d12ce2f89a16cf57d5b4508ca649624a912689b4b69f48d2f5b251c70a8e8729e6657c91967271a3352358e85)))))))))
(br 81
(k 7 13 0x8d4d461aa46c93391a564f4bf4ce2684b84a4a629e97e28536236be11a86b65529a92b4249e97f2370ce44a6a2af9314ad0970a6a3849fa3f3597d84255495fd374c646998c751e2686a2e44c5fc8d1f97d5c28536afa6a708e13249ec8d2b4251f4365f4d)
(br 66
(k 7 15 0x12d29286dfc435b257a5a27b23436936b10d6c95e4f5614ad0da48c79699cb0a7a46d5c44d094ad1f9a9521615ce2639a5691cfd0952dc219268cfd334acb33f9a61670d4264e364c924ed12544bae4a7212d72cd332f)
(br 151
(br 51
(br 76 (k 5 9 0x29ad9324cd19ab92544ddb25e92764a84919a684a5694a1ad713349e465163ed1) (br 149 (k 0 0 0x0) (k 6 15 0x246e124cc32f43647f3349330cc989a12226918e6e186a5293cfc709526993c709a69f13e5597a8b)))
(br 46 (k 5 9 0x89a3ea5b84a934c6cc9cbd21a808e1405724a8d36b96635da299) (br 41 (k 5 12 0x2e6ab9a68f6ba6f134ad2912e4cc9c4c9ae9ba9295c242652f1f) (br 36 (k 5 10 0x335a25c8d347a1c8fd1c370af55cd947a125ec9ca5cdc34d1ea2a4684a5686a52d7) (br 31 (k 6 9 0x135186649fc48e7ea5b84d32a45367f2712e5e99248d1f6897232566226d9324cd5393518ce134dae99) (br 26 (br 76 (br 134 (k 0 0 0x0) (k 5 15 0x2a269aae99cf5391359eada7d334bd2025ccb52b4a453a9699c7d2719b09)) (k 4 7 0x27ea5b85271867f34ca9)) (k 7 15 0x4251f23f5752d270d92d51a409564993e618bf64d34386c23fa6a54a6669a5293a9684a1a95ce4619924cd2b4a5274351f689274dc66a5d42266d12f4c959889b64bd10d6cb0c86a56cd538b551446c8d094ad29435ae99)))))))
(k 6 14 0x25aab86d23542d7292d316250a12c7334ab986c912aa4891d4c9f30cb19e915d68a1ce9015241d96a9a2e94d585554684bd647d5161ad9)))))))))))
(br 97
(br 143
(br 141 (k 7 13 0xb92a4374a92e4ada0b056115da2a7a9a893aae7f2ae932c682d112734e7a60a5ea2b246092729e8244aaed92c248962a085b98f3557da217aaed6cdd94894d7d934916ea28aed0545526528a8d3968a0a8a96ade5e0cb97f675768b295552b2964baaf4193c0455d4b6956ea4854d854bcbda64aedaaf9414ae4f09) (br 151 (k 5 9 0x2dc3b89e4baa651d5c55db26aa532d16ea8d2ca9aaeb3a5ad3) (br 106 (k 6 13 0x2628aa829ed5c732be39d2c98a569eb1c98b4c535375156563d514ae628aa7a55d5d183674dd4b4ae83271275c8d931d832d) (br 96 (k 5 7 0x14b58d2d282a6c9c98a5254a2b7526295a525b551969536b262a5a82297414c56393a5b57) (k 7 15 0x9aa5b0127a91a8a9bc2468cc44c9921fd4b24e9368a025cd4b48c9ea6a96b1c498eca59a65193d63877a30a3d189b2b58e632929aa8291d9c96a9717ab8a7404645652d58eb3a2f57bf9275054b514a0a57094a6ea58d4b455014b452cee5193d63a5a4b6cf574aed6524b929cc9404b2a2eb3d5ec2b7)))))
(br 138
(br 91 (k 7 13 0x1294e5374c55d24e8da469b86895a7f28d4b31d1b3bd5c94a729891b5ec3b1deae24757c0a4c689ba9c87f25ca31ac9391a5298a6f4912350d274de0298a5260cb415264c9d354a54948c8bcdda22a55aaf) (br 86 (k 6 12 0x24c94cb4bd15e8d9a62f58e0cec39ae934dd5720294cb4bd248aba5a579fc58a12a31b4c70ee4c498c157901504995665acd) (br 106 (k 5 9 0x26e93c046095284993311f4524caceada2697d3e97ab9152d1) (br 141 (br 102 (k 3 6 0x93c050932535292d1) (k 7 15 0xbd4b49a98f490c16c926b28c19684dac501344c1df97c4f5bfa4935ab8dd5356d6c9615b458b7f494f65a26b49364549832dd49d4b0835d565894edd1f49ad356d4f5b217f1715c6729d26969015ee4c25b398099294a124d5614a5a37d)) (k 7 15 0x1a701604b11254119351334504b1429324c54126f019c89fd0d1728723407124dd23bf848ae49bc06ea4e5014b53718f23b5858cc491122d942501b089bc05414c45cac491ab85c99b0150446a469aa349c2b85e3594e2445ea8cc19ae35d5c934d897469523992325298a5b3f25b6325298a5a49a8cfe29cb3344a9578dd4b52948c8d6399f70c4b4ff7b25280a5aa0b64a0b1c6897357282a8d364ec1)))))
(br 128
(br 141 (k 7 12 0xc716d1f5ba668a7a4a4c609521a76729c9725ed731e927713d5064e91d5c5b91a4d94e146a7668a76394d69cb434d432a67291a5e5164e304a5535239689962cd50d32a5326a874331a65f9e993a0b6415b4353e5aaca5eaaa92264d52cc549663359e7abd) (k 7 14 0x9c92696cad292972f34c4bee64beca968dd4bcc16c9ab270bcb054193a6a3554d98a6e1ba98a6b5731c5b9465697eaf24e9b823dba999ab6673172deab9374a5311ee7234d1e2a4cd15e49ce55a4b52931d826a9512a33950d3597c4c32e359269b2fcadabade4f9ab1576e9665fdbc935789b365492bd8e26b5716650f564f6de49abc9aaf46aa5e869829ab664e2aed731e5b23))
(br 108 (br 141 (k 7 14 0x1495556d2933d374146892d4bd2967a29452b2464a9cbd1c5ba1c49f23ca35cd84a4aee9194a5c84793251ce5354f44cd25bab11baa4a523aa4428add9ca525ca5ab6b049aa92b789a953499e85254a559633d5161227ba51c56394b444ea9a96a920a5b0a9e4d94edd252d14f72741) (br 106 (k 5 10 0x22e91cf43054e5496b0d504565415250944d4e51a5469946bf27284a82b9) (br 96 (k 6 12 0x4a44ac9b2e67294c8d2d1296e97268c9d41127505ba5ca5b1703360e4ea1ab627e5356357e6f2744d234b539a88551a4912e6530d) (br 81 (br 156 (k 4 7 0x1494f4acb2b512a3811bb6122e86ac541) (k 6 15 0x2469aa5286a2e96d45096044d5094b52943517a88ea91212b15042a32f4a62684a2f6126a8bd5c8ba834d)) (k 5 9 0x7114e389bb510d286b2a2aac5412529c9a611eaf34e2642a4e1ba6b912994ad49848d135e472f))))) (br 148 (k 7 14 0x12b44d370ad5a4a3b2926a4a5a4fc579265ec9d2d918bd16e5ed961289d0c56e7ea595557a92172d3968aeab77310a51d94bd84a272f18214e6ea1477a48dd16e3bace53d25261dc6ea4f022e4a93057a4f5492a4c196c6c2a355498dd2b6c29e8ad15b81578589530d1736146d234f65b39) (k 6 13 0x2928da9c2b64e9aa6e5055197a6295c24d10aba5ea325aa5adcad9888da47494c5a22b45ec6e120dd9cad254cc549504a4b24d114709a888ba375721365237492f6b6b1))))))
(br 107
(br 138
(br 105
(k 6 12 0x525652723769241cb72f57244cc51b16e5e98f290b737d626691b5c93e5ec045ba3694b45090a35897a5660ed9)
(br 91
(k 6 11 0x6b1fd9f2475729d6f0a75bd4649ac6a1a0e8bd2c9e9499c9094e66a173013065a9497b1b17a64d6328e76344c19186348e36df)
(br 154
(k 6 12 0x27e2c6aba96b92fd474331c5c97e63ce42c58e136b12957e13a56a7cab2c572668d94257b1b1016399a5eb7c4c5722c5a307)
(br 77
(k 5 12 0xb1354dba18d536d4632e4b8d73f46e463655752d26c12ac91926bd0ab91b1c46e8651926bf)
(br 70
(k 5 10 0xb14a50915a41cdb609aa6697f431395458258a126cdec364a16094e5e98e5fd7c609b36d)
(br 63 (k 6 14 0xfa4ec6d3eb913adb182a529c4992250abe6aa5284ab4569aa83aae8d92d5b582b1344296469694ecd31c4a5826898f51) (br 175 (k 3 6 0x1b66a99aa32fcc7) (br 161 (br 42 (k 5 8 0xbd354cd344df304bf0a5146db5c9a236d825f97a71) (br 35 (k 4 7 0x4bd5c56cfc2ad725e97e60c6c60962df) (br 28 (k 4 8 0x6da36b9096a8db6c1126b12f4aba36bf17eab) (br 21 (k 5 7 0x25c6ca9cbf19a5fa8c15d721ecd536d8255cdf5e97e63) (k 6 15 0xa341cad9f94729e36b9126ab9aa20a0e6db0458d2e8d8a7305bebd2fc499751050760894a0284a8ca725db66a929244d5285095689d354ad46cc1589014259a68845c6ca35f8df2fd7a71))))) (k 3 4 0x344bf29cbd)))))))))
(br 108 (k 7 14 0x4352355c86cb572638ab5fa8cbd0a34ad2d8ba524b5298993f31e4643541abb0417b3f34e2694a564fc7391cbc4d9a6959c22a32d8ba5e55d2d2f4c791c1d090b92f4993045e9cf024f4c0cd5b764d0a1c269ae45c93a4695658afcc71c2c19c8c728c9b2b74316a6397a5cb4ce1a58538ce5197f431477b1c47f14344d7e60b845c97a5fb4edf1b) (br 128 (k 7 14 0x4dc9f863b7c54e8646b065a2ad433844cb4e724b66f134d4149a1aa29a9c33f182df89a972f0d357e272906397b3f2dcd35166252c50cfd3b2f66f1702fe72a3ab8e61469310c570b92d5479712960972669fe7e304bd4b58f230e134cb7b28b7a485e96f692a6a3a945c9a65b98e66d34a196ec19689ed9573287492f5574b64617e5a972e129c514c1c1b26b9a46b7978d32f491a925eade531b) (br 148 (k 6 10 0xb4cecbbad32d4fc9c96ea1c8d4517ab28b148e5b1b21a89a36c1236d11be0b16991aa8cbd1b2dd7b09) (k 7 14 0x1491c250a6a98ce4a49a298c242f663c8e6270cb54113b41d494de5a9fa470d21a50896ce66268c5c2f58270a124b4699c2609a31b4ac9fa730926e97a570d1319ca371358858c5d2b4bd1342526163314352f4ad1b236e1515094ed1c142b4ad489a0e9593f8ba47315881fcc7a4a831b6886397a5fac4b7376123854f3d)))))
(br 111
(br 138
(br 104 (br 87 (k 5 9 0xc9265294054124e9ba469a86f5725291da435926912d298a92449922b65333) (br 80 (k 5 8 0x2dcd50515b96309224a8ac29907f2256626d621fc935bd24c9) (br 85 (k 4 7 0x1f56f50d0111258d24609365baca4a96293) (k 7 15 0x27d7f93b0ea3a0eb334c34d4a4c9aa1b5626689f639920da99ac4cd31d5a60894d753559c84876935bcec608795699365101529264c9aa12add1b562668b127d8e6484c9fc6b2c4935bd2420c9b24d6e24d5a6091357)))) (br 100 (k 6 8 0x1624da2453a544dadaa8a129385395e5ba74bd98a8429cb14d8b12f4e22acc129cfe1ecb127c9b5b9094c64edd) (br 128 (k 6 12 0x93a364ed2d99b6222559c6893dcd65bd8b7ab89948b04a1af6afaa25ba6e8d88993b349fa724d55196935a39355ed5f9992d8d96e5952d93b1c51c7759d27598b349d6ed3) (k 7 15 0x10749d66d32929c942d52dc9cb1c2acb7142a507f508ee53ab4bd0a2b1639b626ab0a85552b4dd669aa4d52769c24162bd6e858932b32dda66dca4ac9120b25bd648dce5ba25b39b0aa2b682ddba27cdb5697b5915a5ea2456a5b399896115edd276578b75ecc652c1))))
(br 128 (br 134 (br 148 (k 4 11 0x52d0d272de5ac15954936cc7266d1) (k 6 15 0x31d33334638a3aa5592668aaa8d331e7a9cc9c4e64f2f15a599561fd3327254a7c931448d264a56096a5b9b6639a72d)) (k 7 15 0x4ec14a58ab49cd34dd609a65255163cc4639a3351514cd39609a21c2a8ce59b2f05bd25a2608b71565bb34d331c6698f499c85ba4c5b98f4999c6c29cad162b32be2609b4f93252c4d825456a5b8a9a9ac16d8b3334b76989aaa31363cb44b582162d18d8b7699b62bf494d52d63ca419a69d95264f54234e5b27)) (br 148 (k 7 11 0x13143456937090b129d7a5b849a62bd84b74db096ab54958a1ac71ba938b2c6eaa126dd91a6226234d95810a7528832d86b0444a3652453af5ba8689f2c536c9055d94b1578fe4252344d26375235fd3744d419da3618f1b44e92d1) (br 163 (k 5 11 0x9fac463a9c285355894e9990a2c458b34c931c9329e925ec6d2d096a9d826698e68a7a6493b0d) (br 153 (k 7 12 0x11b4bd2d43486ce42b67296ac45952d8685ea9e262bf2755cdd2de464ecc717b2341d2758cc45ee468d92744d1b6696a6d91348d1b2830d6091369b842ea9ca9cdd89a5e4c54986a468d9394c52746d62c916658a2697a1a4f42aeb7988b741e929316289918a4a4e36d1) (k 7 13 0x2dcdb24e8d936c917b090d1324bd31e7a27a56ce53f1124a9a309919234c60e18323968b4a72638c7274bd526a3314d54b1832d898a4b44c98dac46e893a769ba5e86a928db24e11926d98e51c267aa7))))))
(br 109
(br 131
(k 7 14 0x2569fa92d90b918e69c35b32d0a7294649a6b531cc12f44dd43ac9619ca82b96cc9c1724aa7b2d4d672a48bd12734e5ac695a4e89d5eae45f9a6a99885ecc527648305729ecb55549db31512729693ae662a892d536925055134d276c92764869c9dc31f)
(br 106
(k 7 15 0x131999a7134ad2745c28c9125a7f98c5469c7c8ba2a4c5515ad618fb24939312e63e282ae99ab98ab0456cc129cb993a66968a122495434b98ba921833345d37898c18f8b683a5256d268fa5eae53d8ab6498a72304b929a9caaea1cce2a9b869cccc74de1a173318b82fd8e53aeeabccd378fa570105cd064e1665c9525eadb1f4fe62959270b95e992b6cc62b09)
(br 96 (br 143 (k 6 9 0x15ea989b2a5474b31ca89c24c66f33266d1b0656d935fd672729693dac51a963654d8aa825045f98f535766644ca39b898a82aecce4f57) (br 139 (k 5 9 0x938bda1cc4c9545411570b9a1a733f31e6295c045092a5ca02d9) (k 7 15 0x98a730127224e822c2dd11ab089b6d12659ab4bd9889dcc5419bc548ab645355331e022e5b244c8f4dc955b4b317f6128e9b98eb693754ae449952b6ab62b2d167a1ac24ccc789ca44ccb3989924ccc7949b3274ac9384ee87274e499a4e5209f93a2696ce42564e5fa27514a5b22ef3325cc72d2a1b12b5a72b0cb49cabf2b4a6030d))) (br 86 (br 148 (k 3 5 0x127435012a51f) (br 112 (k 4 6 0x29acd2d4b908956513a6afc95a4f39) (br 156 (k 4 6 0x18f1525693ccc4cd7e598d36695f34d8f01) (k 5 15 0x12750c244815647927da6388b34d91a3368701286992845cab2a90b92648d80a8741)))) (k 7 14 0x9dcc551649a66697b1517b2d4ad0d19a64c5c639665c99a27d921b264c55294ac5c98e669931742546166c94b4b52e4c73342e4c72cd378aa2ea33d8b93645cb1cc93350a324b326695b34d347ce4bf)))))
(br 155
(k 0 0 0x0)
(br 105
(br 148
(br 141 (k 7 15 0x894549d4b4d9096acd8e4d89b5f85f4bac44b48558a1c2b6ce3aa3421c9758a4c5a8972d562991015f96a0f64d866b12d5661348d6889326ca556a7c5686e92f01be901248dd2ccadb3af468b241de92324b110a4b9fca4c063e1722aa8a43b7515499494065a2957ab7) (k 7 12 0x51cbba4e4b90949d3221d472f1625a95e5297a63dbb162688fe54acc9d97ab48a931374a51a3159990d93a8a2f6124cd4b4b4a5c7c3749721d2658c265eb70c73267649b024be5a6c896a7a5195ab1294c989a4e375613652d8a8dd4f61339))
(br 151
(br 143 (k 7 15 0x51cb72926895264e126c992504c966d142de135d192534c984d5c346f689ab665d879dd443268b4b0b12e692a294755e824f49e9856517275157a4a7a892c612649b31b14fdbaee4f5355060e54eaf331129e95a12ea6ae4954f5b32d) (k 6 10 0x4cd7317ed92f49ca7a5e92629abf6cc6d2d2b652562262b1938b9375276cc2498a5b0d15146d2d588d199857ae4d12fdb313))
(br 156
(br 138 (k 7 15 0x96ab53d374254ea4e93b4b4852b56214699ac5262c32d5254a525316aae45265a8da66992a431d465693b4cd6e0aa5cac5322c4a94f9496ac042dd9731d4799a6a8dc242032d534dd5cb642dd3d2ce62c9) (br 139 (k 6 10 0x1724a9754b6626e8ad3767ab132458993510c72e4e12869dadcd598a6a376370111b534a5355726e992d9) (k 7 15 0x2e45c9bad920258901224b14f50a5253dc0859cb731e925ac04ee1366ec0480ae49ee052627e52aaa95225011aa3eae42c572dd6cc6c166a6c053d29ad98dcb53126309172ada7a649b24ee670d098a92d52660240533709922633b214af2b49958a6a0c7a4c053d2c4a49de3618e47a364c93f014f65a4d53356cbf375b313)))
(br 141
(br 150 (k 6 11 0x4f6d2a6d25611692e4876152e226b12f4b78a8a4d1d274cd662e5493369b015644aa02292a52f4b135572d9) (br 154 (k 5 9 0x5cc7d811725b8cd58d24a4b1ea6d5d5911f449495893ae11a26eb64998bd8a9b309) (br 147 (k 5 10 0x34547325792ae2fdb3412ae6ca83594254d202aca834517a1726ed05b315) (br 159 (k 3 3 0x115514df99b41) (br 153 (k 6 15 0x2cb4956451e92aca9b09042952aeadd0731ccd8f9a741cc751e9231eaeb29b34109e54d525062a2af49428b7aecf4526ba3259b45) (k 4 6 0x5245169353594a3aa7091a2849b341))))))
(br 131 (br 150 (k 5 9 0x93225474cc51d72a4ac4a904a962b91f682a88b92f4bfa4a1ad9) (br 139 (k 5 13 0xd12a4c92f4af8aa8ea8aaf31514d91455455798a6b1f) (br 138 (k 6 15 0x14915a2dd7ac6adab92a44cd435053fa4962b096e8fa4ea8a62d10bd51e6299a4ec92829fac2aca4ed9) (k 6 11 0x54454d7b52d4970cc46ca9a385695967a214a959662214a92a74b57683331c2b0aa298cd4283334c55149a7a2e45ccc4c9588c94e895374d12e45cd05b3272670d)))) (br 106 (k 7 15 0x18ea9a7ea1ac2939492c5414c53d50e67152669d9b2a6c3452666a29498a93254915525726489eccdc26cc4c49e0258a2a4c4b95157a6cc5c2b509555495d68aa0a965153b5454b989315862a515319394d18f9761d7749d5799a7b1f0b95a549588b98a9522c4a6c7dc24fd15535b32d) (br 91 (k 7 14 0x9d5464e24d014ed2d99a9b0d055dbb2780c5c1a25fd24bd1934d99a628ba4e96ad6b0c549890a25ab95a5095695b295325243fa2b090ae3daeeb93269a4f54945d2d4d4a4a134dce8b95a4c94244c9726489384d372624ea5cc45f22e973744ea941fd7264a2a4ea034dc488a962d116284ab6fe4d4a0ccc4c9c28087f56d734dba93156c3fa2a80d36c31f) (k 6 13 0x98a5b472629755d094351725a99a8e939454d5478b85eae4a9404d18aa1218e5fc05311130923e9f85cc049351d3396a4e868b6aff1f4d612e10898f849a7a44c7e128aa969aad))))))))
(br 91
(br 99
(br 128 (k 7 14 0x11f1626a9414e49f355364b4852bcf655ccc46eca199aa4f962534d54e66623e97376c6831aa27cd52c5062189f354a65dc9f354b613e83318d13d89693a5713e6aa73331ab1f4d957230f66a93e20c9b23e95ae4ae0f6b91c45cb04dd284d60a695ae4c158a8c49d2b46d4246f1eb9a664ae9246d3396895a5a99a8b1b5454d3563eb3) (br 78 (k 5 10 0x534ad5096309163392648a933536129cae44d8fa4e4d52c4ab50931425395cb242f63729) (br 88 (k 6 10 0x17c651dc5ca544e64629ab45c9aca12366a9822843b4b672b3246b196642529c6a0c4a50d5c8b942542a3) (br 148 (k 2 2 0x46d39) (br 138 (k 7 15 0x12314a598a63190691c7c91d6c2e4c6525a252ccc114c91ecd5235663555d23506306467f2823d9aa4690c244c11fcf6c4aee20ca34f9aa4693484a624c592608b320da2246ae91a8317264acc7b3f95c1a2529d6661ff46c98c1346466111a172d1324c19983accf46305466b) (k 4 7 0x5c98264acc6b0ad2e66659a468b2829897283))))))
(br 81 (k 5 10 0x22ab92450921aa492254a12cd2724050d66b052925222c814e94ec927a53992e1) (br 75 (k 4 6 0x2e526d12748aa1216d0124572d51094993acd) (br 51 (k 4 8 0x406668b1ac9d50c3544399a9c21901276471b) (br 147 (k 5 8 0x20e9358cb30b9425aa2e4a94259a949012c5a229d928b) (br 171 (k 5 15 0x50d230334c15493656c046b182b12749321264e35592f51733) (k 7 14 0x46d3b0cd498d625b4348cb302dd3d835dd5f2f76f33458dc4e62a97a569489d19a0f9335cc6e93066a4c7b5acb6b38de1c33526119335989697a9dab6a1aee83ccd164f28659a465a9494ed2d1a2669dc9325b8d56464a0ebd99dbc2550147c6b266b12751763)))))))
(br 89
(br 99 (k 7 13 0xd1284ad4e4a341c1393aa8602405a284b54356024ea6460a1211b1ed827f8094e4eaac609094c56d545278aa52253512372753b2441d2b435299ca668d949325094a49928d39306a235450a5b39273071428fa5b1b93868c6c98a724c9a30746883aa33946e6ab1) (k 7 11 0x56c9515264d25314242a527648d5305a284c55291c29c9465698249c9728daa1c2af9371b28e43cccaf2bc04a390e838b60f697a0e94a2e4e49d294b84cd82e12f55e9308741d16429524891b2d9332837b304a916c91939692452eb11272c5096aa529d))
(br 99
(br 154
(k 6 10 0xac95701345090a35c9365f942264a12e5ba2af0110a57ae50956ce4968b194a8215aa12f6121625eae53d17add6c8ab3645f9568bac5a31b0b14c5724548d264ab2c5a307)
(br 147
(k 7 12 0xb127c531ecd51aaad41c809b215a7b398c12026cc6d576315683e0c8da0e212ad20eb92fcf63984341c5095a7f5582acfe5cb652945501203834dc8c5653155d8255d7f2b5099c97f1375715a7b6a8c1272b92b2a8b24d11ba5c936d983ccc364b13267222b8327a516b7238d85eb64b12b4b950458a47313460e83)
(br 168
(k 7 15 0x26ca129cb52c44563e96a6264880cb4d13253f4c529b089b1ecb52548123434a64c92c6724b53347cbd404b1abb044aa025894e12323542b19c8bd4da8c5ea9a84a1a2028aa6c7f918d952d098f8a35fd574e5094366647d31454b196b541aad92c64629e5a524cd4c46899b454b63e4c5394b62b07)
(br 175 (k 7 13 0x294af20cbd0838da0e60946b11d49d162a718256a0e51853c6c8fc1cc1648ad4391a364a7325320ee42a9c509154354ed96a901354a7275075ea6c132649ab234595e5388d9aa8b2bc3da36a79988b318a721ce60b664b04ad41c8724699355360aeb1355067f) (br 77 (br 196 (k 6 12 0x2264ce46d92468ba742933f5fd7799a5a91c54689b2a0a131f1235ac9cd4d415291b4f97a4cd2355c044fd6748e3656a7329141425b24c62a50531262a0b054e304ab2f49928cad356036d) (br 203 (k 6 14 0x14d576669ea1aa2a5b0122b31505092628f86ccb53147d29899012751b27296c552947e46252aec6d399993383864ed69195c1b202271922f2bca725c5392e3f21d477b) (br 210 (k 6 12 0x4c5091b296b54a4972a0a1268c6ca0b046cc1c0dd99a268548e362f546404a747c9d56891b651f4058214689a4699e8c6097a6b214bfa369f6a8a7304d947e0f7b) (br 217 (k 6 15 0x1b2d50998094e6ca82c11493665a95a471b1b3073262574d58539bf88aaba9cccc9caac99a3e6360d7326694c4d238dad623ed91d49d29c538cc87518d94e60f7b) (br 224 (k 6 13 0x60e369ca0f3311b4fb36bbaca4cd1f6ac4c59541354c60db36b58d5234bd29466354c92947e43a8cc1a668fc8c4254e2acbd264a330557356021425eb5507305b36d) (k 7 12 0x27e959414c69ac110160d5ca9a7e958c195715576663036560c8525d4691c6c2369f326b2595474a67e51ce43a8c95393a27ca72f5b2d513a54db291a3f07202a4972a09a28482f92ea12f4b56a850b5546132ab9ab013450929d5a14d3762a96c048094f315058232499305413660f6d)))))) (k 3 7 0x6aa0ed92c531304d1))))))
(br 141
(br 104 (k 6 11 0x424a49aa64a131523f2914a6a93f012663691ab109b22d3ed9162355071745c9628523dc2334c127c8b25c4b99ab911a4bac4e24da4c60a0e478ceab) (br 100 (k 5 8 0x4a49ca529b4f495a6694d7c5097291c9c204fa60942a9036cf47d6c972e1) (br 102 (k 5 8 0x17254c24c10ab47cbd54abe93c042734d56d2380a3ee1) (br 106 (k 6 14 0x1156c8891ed3d5b497455238090160a129b091d7d6d8098284a3484a7280a7b270850dca3cba9247d01c08a3b5a26e1) (br 108 (k 7 15 0x13348c549cc9a952a313693aac399568714611e51a849d30489255568d08f4a53e9313651a022734d49c8528c89293231279ec1d4256d0748d5207a5196b4d4b57260b848a8a236a4651a0ebd0f64790a48d422d98227572b1) (k 1 1 0xb1))))))
(br 147
(br 86 (k 5 9 0x11f2c42e5094596a3386d41d2e4eb5422caf4994a22d56cd) (br 106 (k 7 14 0x27ca729a3890e9327453a0eb393e8ba6c404daaf9654ed57998b983a2c21c855389d29d161cd8348d362b11e2768650c931ac5ea773320ea7458dc1228b5385ea5a8b5893a432ce4fa2e1b8ee24c9d405164f16241d6a4e9074d94317a9dccd074596c41d75a189326f0627646b1a5c4cd364587b10c5322f26c1a4667) (k 6 14 0x8b24c3986e2794d202509cd564995e4b962435c224ca6aaca5688ab3859a284cd4353164b042b293263152c5a20e64ba7d674ac8d24c9b2564bac4bd6c92318c545392c5154c4f67315eab6499b07)))
(br 153
(br 87
(k 5 10 0x22c156c1ab83d95757cb94677272a1a9c8712b5ee3e97a5a19a8b13e468ac1c7091a5497aad)
(br 57 (k 7 14 0x23e89b549ce1d2f2b419cc695a8c6aa73b715a2274360915515094c50d4b52ba690d4a67297d1c3068656866dde5e9c8c128d4e771156a94e87131bf8ceb786327c4f2a48d26d358aa5e96a5628247aaad9334a0b44c14c63e48d2f4b61b07) (br 51 (k 5 9 0x64b0489a5684a468ab546a97a559c268c1cad1824e9074f97a2a49b649c2455aaa3) (br 45 (k 5 8 0x8f4712f1b89e28eae771469786497aa31ba9c8719a7091697a5a95a1b07) (br 39 (k 5 11 0x1729ca62499c25e9aa66c1c63ce12f4c9ab8e183a8c3254677) (br 33 (k 6 9 0x21c7720ebb88e2b897ddcee438dc28cd52aeee1c26aa8e8e17a8b83dbc2b86ea88c93b87615a7715a3721c86a5a8fc1d1757) (br 27 (k 6 10 0xad4bc454c1318d62fa8c4551f31a562df234aca1a6b1547d17070a8c4d2d2b91547d16a9d5c50d464795a28e5e282cda8cadab94e7720e87) (br 21 (k 5 9 0x28c8ac1c8714e56870a9d4628cad3b8378c668a2c7b2ae0f6f0ee1df1e83856a1c471dd1757) (k 7 14 0x8f9270728c5751c8722a8f8c9384ee1dc76575134b51524677c792347e0e146569dc8722a96a1a8fc1d175720ea3886a3f070ab6095a77ab84c848ad6dc770cd3b94ea314f971175722a97a5707a18a1a9d571dca3af88fa9d571dd072ae44d4e95a0e91a8dc20c9519dcad29d07548d555c54c1c7709dbc388a741dc29a9074d8bba3e36597386de77346384ee1d917570c92f4e12b93f0729d461f)))))))))
(br 87 (k 6 12 0x5dd394545163e8ac1c8528c4548aa831f405824b51f23f23838c9385475714628eaf8717aad11f55d82405299c90a83a1256dec324e16091f8395b63) (br 171 (br 69 (k 4 5 0x2f496a2e97b54384ee1ad1f33a0ea3) (br 51 (k 5 12 0xd5294e1324c6a31ac872ac47c6b51956771aa3dd4d67) (k 6 15 0xcd3546aa0e56a4c8ba3e1ad1f0ad9391a269b2269a83bb6501918334d91dcaf2d4250d4f65e8f97ba384da863bb54a509391b852e48d1f8388a9c280927314d51f4b62ea3))) (k 5 9 0x94ced1f246a1ddda72278723f4725696a3f171b28aa3f07))))))))))))))))
  · exact (br 107
(br 105
(br 126 (k 5 9 0x2dc8527ca7242809b2dd17d39093126995c8ee5e94e4fa5c1265ea97215ca7aa5) (k 7 15 0x9f25ca508ca94bb6c8d22957a4985e8d249c24a292e52c85194c9094b5194350b2f4544349d16a8fa688f4f47719c71ad92f23c9f26a4992f4d27a3bd6d3242521215ba8ac944f824d73214a539345095069a21f4dbb8d127cb14654a2134d4e62a4849f24b096eab484909405ba9c869134855292125a87ac519424a94962ab7))
(br 135
(br 138
(k 5 9 0x1b2b12352926e94972c12428ca5268ab42e64268a3294adc9e9b6cb0db8c9a2d5)
(br 110
(k 6 11 0x56a4a5b997210fd485254ae52c119626e4a7eb649ea6e93aca95a425e8d994a3b0913d478e2294bd65894a94b57e8b16089d2d56f01)
(br 96
(br 75 (k 5 8 0x6da5729253370de528b16da3c8ca0429e327ea4a4aa02d512ac7a9627a56b9) (k 7 15 0x4796e5694e549aa29e6f7b0938b8936dd2c3796e4a5454d94b4789b23f264f0ce5b8bd19d4e2b14e1386f2dc8f26c9e3716e3792643095d8f5ee59afbd8dbc98867f0832b4952246f29cb3b1e6da2e9326d5226c91278571bca71266cc5c4f1623796edba5892ae5373550a5b))
(br 82 (k 6 15 0x486ef7b137bdabb695348b9b79315268d2c3f5af5dc47418be5b8de539365b027a5a9a17cb71bca726cb6371b2688b6431aa7e95aa69fc4790a7e8db659aa97) (br 68 (k 5 8 0xd52148f32c4790a2d4ab29d966a8b53153d4255b4d11718cdb6589d364671fd32274ab2a5ab69) (br 180 (br 104 (k 0 0 0x0) (br 75 (k 6 15 0x14f7e9aa2559650d6353d4b27d9ca1b36c9b06abac69ba9e3b68cb3ae6b5a6eb1a9ea5dec479fa6acac5398c355524db6c2972547932b1) (k 3 5 0x851e47f3649d))) (br 166 (br 47 (k 4 5 0x95a74a72c295a7aab11eb1) (k 7 15 0xc590aa2b95657952490ac5290731db46338fe278c66dc2462b643987aa5c04659aa5854f4f47659d7353c9bdbb4658d6f52c9e319b648656970d993a9624ce61950a2f495ae447ac52e43080e14ca216c2a7a7a9595a51)) (k 5 11 0x2a4b52acb91728f1c48529e95bf44ad3a49b54b0ae69ea32b1aaea7a76cb11e4250ab1))))))))
(br 93
(br 151
(br 165 (k 4 9 0x47ac4b72b4a92958f1ba6094b17119c7a2e4f) (br 147 (k 6 12 0x5284319d82494754b93d9197d494b713dec91e3c1fade2926c9bf0689a4648ed6b983b1cca717d9cbdb1eb5ae61798c52a9b17) (br 171 (br 149 (k 4 9 0x1ba9194db9c853d4d519494fd) (k 6 15 0x8f232c1a4625c83899613672e9ba9e354ee29f21494fd4651e2463b1fdec2ad9390a3291e3c92a3260d7390a46514ee2ac7f67152374c148ece60d6b48f1e4f1012054f49519bd84b956c1c871e63)) (br 201 (k 6 10 0x125b7ad69bdec1d83b4b8eee7b6e04e3ba4c294eeab2dedf672de03b3f8f1674e53733adf170ee68a2e4f) (br 207 (k 5 13 0x8f24c1f8b6498fd5e92309db2b9dec5bef7cb2f7b70bd364a7dcef6632425be578f2565e93d17) (k 7 15 0x6f23cb70a717a6c957836cd23b396718ee665d77b5a6e2f5b35ce9e6751c495c282a02aeaa28c92b7e9519c84c9836790a5c4c96165c5eaeea19272b5ccc7ae649e152e126a92b5825b5595146f3048ba57775292151456c25ba25b6713cb3c4c516cf435cc63226c1913b98c77b45e9b6f))))))
(br 167 (k 6 14 0x52d732dea583b9fd6ed3aff49014d0a6f24e561bc69318ee078b92ac7f5704acad17609fad92f452d37bdb1e1753721c952c6561fe2e8f0dd25cfd3b97a48db24f) (br 175 (br 139 (k 4 8 0x2044b63c9351d593647f) (k 7 15 0x24cab88715a872b3658f59c631dc4aeae1063bd5d37299573397c31a86958ee1f0bc4aeae3f04c94c2b5ca6e948ee0a65f319fca38a3a4f4d1269ba8ec117a6cc5523958c145523c7a962b5253f4ee8f)) (k 7 14 0x26eaba8e2f98d1709ea58ab866ebb072b257274dc454dd48eae4f0fe93c5f1e0fdabaf69ba4f2b0d9c793f3e8f514d7b264b8a3a4e774dc226963768e9bc5c6092f2b47889d1d4b50d370f94b50c3fcdc5e28e95a3d1727892a274752d372f8609baa6c9d1350d4b10958aeab3a9689d1cab8d26ccdcdf6f))))
(br 165
(br 75 (k 7 15 0x25ebb9159382b14c9ba3a3c3a8b69dd3c6f0de4da8f6f26e25aab99573225199784f17c6fb784f1bc8f5469edb044ae68cb6e5ec396b1be8e09a6e1132f4dedfa30894665eb7a9f7b0d92c4435fa6aaa4a597829a3eae23c53a38852f8a9378529532f0d52f4a99793c5f1526f51ede3557d5453ba79dd670ca3ba7a1750521ca619489255822f4774c90a9f) (br 45 (k 2 2 0x1aa73) (br 39 (k 4 11 0x18f08f60a4aada9a8aa7c7711eada5e8329c67) (br 33 (k 2 3 0x8f2dc9b) (br 51 (k 4 5 0x24c8329c53d5f8ba3c6f) (k 6 15 0x15a15a4adac0b4bc5360a9a4bcc1ada2a9f13e8329c29c9f25856b75152e926139153ba3c126c14f9b64489f3562a6f))))))
(br 177
(br 147 (br 75 (k 4 6 0xcb183c789e8f16f36d96b5a7c6aa72a8acf4f) (br 45 (k 4 9 0xa732cd518359c41c14b136efe2b69e32ebe7f) (br 39 (k 5 10 0xee29add7f32d6b12b0cc535ba8e8ba3d2315c4b4bdbf92347ad623d9673) (k 7 15 0x36d3f7f5aca7123358b1274a719a3ccb06b4f8ee6d847afe6bd1ace0a5374c78f0cb31e8cbfded672ae96b6c5bcaf5e196aba0c8f2dcbf96e9f16e47dbeb636d6727e467f22eb38169198f4786fb793e2aebfebd6baf8dc6d8ee194791bd1e55c8f4d95643)))) (k 4 8 0x4ac4f51d2336d8353d3b))
(br 147
(br 57
(br 145 (k 4 6 0xb113247cbc97ab4478fe279b6d5151b6a8339) (br 166 (br 149 (k 0 0 0x0) (k 6 15 0x2febd88fb78fe5bd3f5b61c5bc7fad8ce65d9d3751cb2d3dab2b79b08bcbd6f13cdb1fc47a7eb636ebe13e931bd5936ece9be4ca7b276b)) (k 7 14 0x8f1fc56848a3d625496a1bd4e56d6b09d0621424f26139bd3ec11b6b3b3695ae6c993e2f63aa4aa8cbd6f1fc97d9c60a7eb69717a4a4b94253229cce3890a4f5616095a09f2f1fc4ea3d9621480a6a5ccb4d97e8d94850992b746595a929ab15)))
(br 75 (br 167 (k 6 13 0x12b48d7356c829626d95b61515534c132cd53adec70a53ab1965b03b2aef6b98862da4767115d58b751) (k 7 13 0x14c675ac6d97360d8f59cdb218b3cf48916a589567736f2656cdb1b63b69cb61d5735ac6f0ca1d9025c8bc3787e1dd5767047b0a7b25bdcbc64ca6659fc2e69190f1e3b84395b26075978ee9592bc7df497ea43be4cb0a7a3ba564547737593c7c96f68f0533b8fe498cb214c107e29c9497b7ecfad76709d9799675bd96b64c561a7ada8eb38769bb1ecb3f4b69f)) (br 45 (k 5 12 0x6f2b6b386336da7bfb5ec78a548d15af9a7a78a4a8e6daaf7f53f8632cb72b83759692a7e6e7f) (br 39 (k 5 6 0x14e60cbc7f19348cfe2b0de4789d2c49b2a4fe43) (br 33 (k 6 14 0x4ad5652a3c3f08f5596e6f22a60912919232245ba4a9db27150acf22a515198a948ca51e88e2c4992a4a52888ba3c9b6e8de7f) (k 7 15 0x2b0559dc6324a27bda468f0a72aef63f055dec4e6f17d1966d9aa7526f252dd6714a774ac1d5676592559efe32c774786b08c4b24d6eabd6c22e6b04eb60ea8f27cc7cb48ef67f14e5583b68cdb378ab9963b25e8babe7747829a7cdb45c14d3e3b88c2dc3f4f91e3ba2e6b0ee6d896931026a8db498661b69f2989f4d84cfe23c2ce12a7a53276c79ad3e6d9fc5793))))))
(br 167 (k 5 11 0x90a5e9ba46432767709cf0c872b36d6709e9b8ee6dace5b256b3ae77b) (br 183 (k 6 11 0x59d2b36c2769be3c90a732b36f8659e26b990c1132f4dc7fb39b7931052c2adc8525978fea39c359e577b) (br 63 (k 2 2 0x5ed93) (br 207 (k 4 7 0xb9cacdb64c91ab617bc35ce56c9a3c225b65b) (br 151 (br 45 (k 5 9 0xedb763c6336c7714e4e9725893c464763b97c5a9629b8932c5723f) (br 189 (k 5 10 0x27b254d489a46b9cb52b41519256fd28a95ac25176ed2c84485829193da6ab6c9aa339) (k 6 15 0x18f48d2b36c63d5b36c27b69304ddc5b4ecbb572be189d4dc8f89a4659ee64303b28a4fb38ab3b9b793))) (k 4 8 0x26e91ab6435ed9336d83))))))))))))
(br 135
(br 91
(br 89 (br 165 (k 5 8 0x274c51368524c23d26438de53c9f42a764f1aa2144d2a53a67) (k 7 15 0x19642d3d2b0ff1f51caba8ea794753ee61274b68e8f919a7dcf5629f73cd92f49d1f4df4649d2f29f37c1a764376c065a3ca7b9c9c1362eae8f88708ebf94e67157219fc9f9d93b25d779be4c329aa298de4389499621d26530fcfe12ecb88f574dd473074f218870fd2b4a46e4a4d5242a7a74cf7b)) (br 110 (k 7 13 0x474a8892c748fa344da2a696092f126938aec14c84a9469f4ad176492d47d3b58ca44ea8a47a5224d3b4b51f215722e529608934ed2d16d1f58c847ea4294b44959495c53247c855c92968c242656f4091f9b89f47832c6924d32aecd53a24d1f49d2d4dd2f25e65cee5301) (br 96 (k 5 9 0x11736ccd03ea4d1f6499aa705b28d016dae423d294bcfd4faf6504d54a6561fca326e2ed1) (br 138 (k 5 11 0x1964dd2b4b54b4ee52b92a46291d5cb245cac2a8a422e596949aad1143958a5a53254f9b719) (k 7 15 0x2a4995dc58b144c9527d18a2b9aa832548f2f64fa2e959aab91b69b11d356d2335622d2cb54e14948969b6659a7215454912b90a3b411b643145722524eb14b9354cd8089f84d34199464d86595f1717295cec4e0ea4eb2d2b26d2e1731721897a57294ec9912e47c5f5e5ed2b152589731722e95cec7ea674232cd315a5cc5c9b36f2640509a68d12b49b2027ea128cb6eeea5)))))
(br 87
(br 85 (k 6 12 0x51cbc35a425199ac13f49ba5e55d7b2bf936cd438bb464dd27c786725d379f8974fb2c4fd1532596519fac5) (br 148 (k 6 10 0xa5abb01425150db2556668b048489bb6d2128ec227c6b28cdb4fed6cb26e2ccdb4ae024ae42297594ee332f1664f52a25cb36295afd22e25cb395a3e5dd6b4566f25) (br 155 (k 6 15 0x305432b258952a0ad26c9920d9329129eb2cad60967252033514380cb4a68a525d3e59a569fc24609a31d1a2649b315) (br 162 (k 6 11 0x1014253f294c124e33897106c15362e49d3e27a9745e7ecb0c15362e2bedfa7a43c64fd4267ea71213f67e4ba9ac51924793a324e6b3) (br 78 (br 197 (k 4 6 0x45d1f21290cbcad3f525) (k 7 15 0xb34feaea1915a6b2c32e129da4f2f22a59c9468bf4ad1154849fe1c7f465964f53548447967199794d454b3928b17e8b33855b6114f45d3b12e53a2f3f6593d4d4aaa57214665e475fa2ce4bc30a7aff354fd6b50d964f5354052149e5e2cd1d928a57e95bb512147c6dc9d96465014865e29cb3928d17e95ba72127086da95772cd1553596286cb1c64a344b34c889454a5518d17e95b99)) (br 57 (k 3 4 0x32cc5344569a28f) (k 7 15 0x45c36ccd4bb2c8ba2a9fa9c4062e23a4e43b44569fac50b3419935754b2cc4729d27649a6304db2c52e8f14e4198a454c1569a215a5d1acdb21cb1478ec6288e52d4e9390e24ac934d1e4914e569a2628974795c6595a6d96625e80a7a5199acb344ad3150265)))))))
(br 83
(br 66 (k 7 13 0x3890235481548d548c2454d04a19564091e28c8923e52b117b25fa722652a4a82b911d456526a99ac11824c9625cc842a53a6091e17a8eb0489264c555972204892a47122b512b28eb05aa32d594ed1d94c6435632a0a5a94a428e9fa92884aae6aa269a4bc8eb54fd4946aa7e279374d4b855973254a51d2531935582e1) (br 101 (br 140 (k 6 13 0x28d2113b9f9668aa748f2ae92a5ea1b6e8ba8e25c73d3915ccaac51e7e8b93e59d149f92e5994a8ab548fa2f29) (k 7 14 0xc1375011469799a908c18094d4558a484c9305bb6124a2793f5199a908bc306425ee5e668599832f1c295334ca484cd17dcc1670992ac24bc9528e92305ba48479334a380a24558c15051d4d4a0bf53f455922a52f4965249d1525255a2a66b06423244ba94bd314cd2a6122ad4524eb1a7729356033d14a4c9528a98227d3f305c2ad)) (br 94 (k 6 12 0x534b345492a9a8aa8c713f4ad24a4495a253255b4ad25f1960b84464a93052997870a5c6d305155190ed5081484b14054660b74a51096a956cd) (br 73 (br 71 (k 3 4 0x13e7330439a2ea3) (k 7 15 0x13c5b1aa73232152669cc5b34c3993d322e8b3264e26153d2f72b7e8d3334a95684f60cbc5698213cfd5f4ad3984f9493f2cc4f1adaa67081233453552947e7e22b1963c65278afd15298b8385aaa2d0c426beb5e8e56a3)) (k 7 14 0x3466319c3b0e1455aa9bc5c8ca933f099978c13f4ce9f0d5474a5306327e93b5ae52304cd90851b05c215251ae47e9467312780cdc97ca44d6322b5c2d52d92528cfd2ac8c9c2d511866c8519384384b1295729ba52385aa5b18cb4929fa6a870b54ad3049f8c65bab8973746a9fb3f18d2b518fd49470b551f1f)))))
(br 79
(br 151
(br 147 (k 5 8 0x1825ed66a68c2dcd6b39957671675cd3b9ea4b971736ac933386e399a68f) (br 155 (k 4 8 0xa4a8b094f5354a52d196969b325) (br 71 (k 3 5 0xb999c3994670c5c87) (br 35 (k 5 6 0x14721d5d0bec9a8e43d2c94961225195c8cb3f53a97) (br 203 (k 5 10 0x531acb30d9acada70828ececb24e8a9da5c6ee1ca2d1c3382f17) (br 215 (k 5 8 0x2f6a5c5c2a50f6732628ce6559454ed4b8bb4edba5d47) (br 75 (k 6 15 0x32cbd0ee8a9487eead7b28d935c93a515595589928ce7672ceb0ae76f67c3076752e1236dc29de9c44a33b728a4fd6f9d9c317) (k 5 10 0x1126e96627ead344dd0e6b333d9c5bd595b49ed14e12f93dc9a7f171094e9565ca8b47))))))))
(br 126
(k 6 10 0x4d51d4944fe528ea4a671299f9296e966871ba1474f4f65296a3a92c5c2d5ba5299358c299fc3719d8269d9332d67270e117270d84ca2529536ee6147291831d4d69e254b33167a97)
(br 146 (k 7 14 0x60912239ba8a96747115a3abe8714632ca3a3a5c518d9a5c5c609562e4ab5156f4b8b92ad458b8b92ad3d69d6fa3d0c439474bc7c32612a29c25156f574a96585d5e9b296a2b370c11359715b5516f9b99f2626e33b051525ed6156b7a8b6765d1f4dd965ed3758c7334d1f27) (br 161 (k 6 12 0x32ca309ea5e4284a6a3063a8cd9c96a3387161516425862a8c93b4d63b1727aacd1c8ea028aa5b37) (br 101 (br 181 (k 5 9 0x26b4f2c69a94dc9a5aa2c9d3f0db8ea4e4765296a2b372cf47) (br 186 (k 5 7 0x9761d172c6a7a772751d372429aa528e93b84a034d) (br 196 (k 4 10 0x1214669e8fa769761d1729eb1ae69dc9d47) (br 201 (k 5 12 0x2c2b1ade8f91eb996747ebf2724ec3cec47ecec3a2b3f276afa7f172ceb7a2b37) (k 7 15 0x9ba8fb368c25e4ea3d8cb1abf833073b2777327ec3a2e8fa765cd3b93a8e9bd844bb0e8ba8e93f3c51ec6c19639dae645d1f22f3b2e69dc9d474dec3c522e8fa4e49c9745d5f4dd47bd98b51eecd9b4627a9751ec6c19639dae647d3b2768ac9d474dec3b12c6c1a76b996360d672c6a324e8ac86c3a73069dae69ea0258d8359d5913c6b22ab1a8c93c86c39d))))) (k 6 10 0x1093852d13b014549b8b64b8a4ca537204ab33896a3e49d854624e6745d3728d1e4dd472029b8cf2725ed6c1))))))
(br 67
(br 75 (k 7 14 0x1092c4e11525892f13d174ad3f3757218ab959a6455a4a45d3f4ad726e93747d36a316212637ca58aa08a3b1612425016d858d849b2534f4bdb22e525255c2fd101464934c9524fc498fdaca97572cea5dac0ec9320ece2385b5ecbe9ba572f08ea35c880accab4a93ad5) (k 6 12 0x2649b2b49d1c26cad49f9a245c634fcdb6ea2a264ad599cc4d86acd54709cdb10a95a4d6627b2f495ba8a93c24cd13683d448db6ea2aa316a519a2d3))
(br 63
(br 75 (br 77 (k 5 8 0x7ec114d431b68f07ed191e29b262dbf442a3ea3) (br 89 (k 6 15 0x304bdbb6d53f4498de5cc5cdec86cb14c4a4ab20d9651c561f8a7ab0ab979019b92629e4c25ec9d9d1f53d3b4fd3751d96298e27e9cc27f2f9a8aba39b68f) (k 7 13 0x47ac485274a5126a329e609aa42946178e13744665e9092a58b64938b85a994535ccb3a2e8ac6428e2f4f278c13548ccbcfd9f87eb6656b91564bd1f0de97d9d474de7e1734f65e378ae55d9d2727929264d52526a902a9274a3a9e8cad5b6cb))) (k 7 14 0x13b6c39acc5ad5f9fa566d97b2debd94adba397b36d2bd395c1865e158d69e8b34fd9334e421ad0a8a9b65199c5991595a7f37067318b9d5d4f24cb9b075f2e664eaec1cbcd1d1d665355f15e572708c9c3575cd65428b79ab571c290a332d3492b1cd4328d2629455962b9345b317))
(br 55
(br 75 (k 7 15 0x893845c94aa1a3c318b62351d334ab599726eb046c929a78b94754fbdaca19ce62e5c2fd05326d8a49a8c84a022963865ed92249328d72d50c5244cd3056d1db1e9f89e2546912a66a7f1f0562d93d52112951532f0ba27c8572364b95cc94a3b7b76ca7a8e9feac9da6f931cd662cedda3e5489e7509e9351849cfd4acb) (k 5 10 0xab2b4ba2b4f26d9466709fa966da8cd3ab95c65857518a332ccf3716615a5d15a79339a727))
(br 51
(br 71 (br 101 (k 5 9 0x34473075365562f53a7914a4e9ac5295659c8451e7e5bd5f4dc4bd0e2ea316b9fa6edb) (br 104 (k 4 6 0x609367e95a8525ea19fad9) (k 6 15 0x2d4a528c4c844b6d826482792b5cd192ecbc2251997abe95a7ea79832120284a32db6c84491c551b6712f74749acc3c8d6496422945ead696c99469b101424c138526385094283ca257aad))) (k 7 14 0xa92d4a30751ce3224ce22649124e02b313a4045353d3d659f44e92624d66831a120d525e93a5a86ca12d54dc3cca43b1cc9d59a24495525996a55a9a2d54ba189d2a4b52ae5e2ad0a1cd2915cab5190147509365fac517a5994a4e90122652909294dc51a04b3609216cb745593a7e9469b))
(br 47
(br 75 (br 81 (k 5 9 0xa3a6a6db14558e6b105d0e52b36c6334a3e8908913d2b5c9aa93) (br 101 (k 7 15 0x890c18c92d80a5284cf43caf627701364e14b49da87194a62e5ed6650e7f2f13a326a1af639c5d560f31752967211526095652966cd1214f4cd2a4ab16e2e4f4cdbb8ab166431725b9793c6e8fa59d4758d3f53d5251d66db) (br 106 (k 4 5 0xc1365091330109e4992ab9) (k 6 15 0xb12cc25eb1599724e94aa1a3c2332f55d66388fa41912478b1295ba2c57237686991525588f2ac935986da3c8115dba5cb04254b14bdb24a58a2c52f24dc223db6fd)))) (k 5 10 0x52963174dc9b84ee5a7e9592bab92d2f4932fe45706cb8ba8c26cb128cab8b93cd3))
(br 43
(k 7 12 0x26cb50acab27e9596322b3f4aeae296b1b6c274fe8e1c3574b4bd24ca689e60a2acb8ba8c558bd22ecb24d46432963717ba3909475254566e93b4c478db5a88f5184f5588f1f54a36ccd3f4a34d8a526d2a17b292645a92a66c24d9252909b2a5275ba2d4fd2149b136a32ad8a1aa8e90252a554b16713d9660c84474dd4489e62a8d7297)
(br 39
(br 75 (br 45 (k 5 11 0x4bcd50ed96a9254dd28cb12ceb9ac6aba3e9da8ea792f254b11dae49b) (br 73 (k 2 3 0xa594653) (br 65 (k 5 10 0x1522eb2c952ccc5364b12ce2de9d35543c7a2f6319753d83ab8a697a862ccb947a3f4b) (k 6 15 0x1faa19469b156b31022c52f4fe6a2e71749d2b2572f4feb2b58b34bd3f68d6ba382f722b2a9eb32d49fae51fa58cb0ecab14c9b2ee9fa5eb336f260ac92d4736cea26accab2e4b115ac61d5468f)))) (br 139 (k 4 8 0x9b1365594658b053f0b168c5458a025a97add) (k 5 15 0x36c39a9649acc51d4f57c370acbba8eafd2ca5abfab6cda325eebade24ebf9360d6695c9d3f)))
(br 75 (br 71 (k 7 14 0x471622f1622b0dc564e1bda972f45c158ec1d5665c9623f1b2364fd25ad5598d96e8a3acc274fd17166db294a36592b8f9cc9b0896089540489465b236c5d6a84e9956153c4ea25ba1464712d171b63f4d98c384dd97a7a26cb33c8851349d4a94653) (br 23 (k 6 12 0x28c51956c5146b9152519560e6a928cab4481d926a928ce25cb2c659aab326c7e9b66a86a9cc5b9792129e9bb6c59b35964dcd5a1a0c1cc9320e5e26cab2959a2e4cd0ba734a4ab9092b24d4653) (br 31 (k 7 14 0x54966cb28cfd3048c9c2608b4549663b0b34c8e16594660cdc36d964a81a4e631b6c955993625edb5a96214c9b51ca42649339842ac493418b1264930ecb6b9039b6ccd5996a518b328d2a26572d50e6ab) (k 7 14 0x6a98251ae471224950e251b14d0865464e644b2c08ec59794665a4c4c8ab1d596b326c264d5aba862cc2d8e6270dc47658b18e69dd0c1b88ecb8b8730a5659725b27a44a329591d3797a0c609326a94663)))) (k 6 13 0x4548549c6d8cb5988fc952f16636c8ecb64d439b8b9b66c9a961386eb32e6bd98cafcae4e4b4d92f4930955296acb8b9cc32c931384544ecb318e624ca61cc8ea3)))))))))))))
(br 139
(br 87
(br 98
(k 6 12 0xb1244d136490a6a96a5228e32464a24e458ca5217e95b3f13f534775193f5359656a245e9622e8d92a4e119a4b2328e9525d203356590a4e5195ba5c4a52164962548c9494bd205b315)
(br 101
(br 171
(br 85 (k 5 10 0x13cc99ac9721c36546770ee3ea4a6711e2792e438ceaaa4bb704c83) (k 7 15 0x14f04b4794e35946305153291a294a94b8b650d076102b8cea30ecd64fd154788f19c3b16d2e4397b50d0649d3f4574e2ef273f5395373204b2fa3e53a5c89a3c8720f164bc9720ede9d26a16c6cddd2e4f5855dcad529354b4fd9fa9a28c279468f609b756d2710e56f077b50d0745))
(br 147 (br 157 (k 3 4 0x2f086399dca7) (k 6 15 0x69d875dc5153fadebd8f5bd4f6edab13fad95bb7abed5e8d9b14514ebdcbd6fada9fb313dada7f9313f534c1bdc4cafa2a4bd6fada9f73)) (br 189 (k 6 13 0x11f6165d1349425dcd5b226a2cdd4f0ad90689c365e9aa6e2c2aac65414e65aa6a523354f11f1390929485fb3f) (br 195 (k 4 5 0x3f5152875b2427ed7c978978fa6f6f) (br 201 (k 5 11 0x24a8acdd1f56d5f11f4a5fa8ca2aa6a72a1937afadf3f) (br 183 (k 6 12 0xd1404ea449dc435154fcfd4b97c3b99cab2028f0ce4bf06d1b36899c39da8c97ae7ab09e8a94fd9b566cf369d93b4bee673) (br 137 (k 0 0 0x0) (k 6 15 0xac8b6b6a8ad3bb6d1d6d772b79b53c4a6bfab3578b4ec36ccd4bf1665dc76ddaf69da30b78b4beb7c3))))))))
(br 104 (br 96 (k 5 9 0xec73161478e69ba1a44cd994a0c46502949941d9064491eab) (br 126 (k 5 9 0x9d2ac97a4e8f89d254a92f8a92744e44c951a88f2ac873f09d2ae7e51) (k 7 15 0x8f202a1895ab852a7ea6c4d010fb37137a5a3e955193f2954d3891920d0a2ac47e6ec920d1f391561db2e9b8652acee2942e4fc774386d1568924ea54790d465214283384e5f1dc8f51cbc94a722768352a2aad25a82a4214690ce54355e2a10680ca5370fe8f24e69c354ab7))) (k 7 15 0x14d45424b394a59254925708c93358289192252c9609f44549f94a8ace529648c9545296094325e92a2497305c30d0a54c91e519830121a4352914a8f97a4a27ec92f546514c9435293358319044a734d33466906a580a2a5488f3348360939083ada2453906c170ab452aae7e91e51849b85822a4c1182699524c8cacd08f60b855a6ca54ab))))
(br 91
(br 105 (k 6 11 0x4849f1724a95a5194e4fa9468a424852780b7414c4990b4f1272f0830ed624e9266e89328c3f10c2f3fc7d72971219d9aa9293e27e5b15) (br 93 (k 6 8 0x375152944ca32548d5276ae851576084ed5dba55e2a4ba4c9496290a3254cb42c69b29d824b94a25321405bb1f) (br 81 (k 5 11 0x9f63d4f256bf8a64a8ee5393ea7d8c07ec6316df1f12e528a7ae49d3562b57) (br 63 (k 4 10 0x3745ca9a8a9825692e16394cb5ba53c9d37) (k 7 15 0x529832f07c3f27c4843f3871f4bce1a3c864bc549629d354b62b68ab1427642dd26c8fa58c52548fae4cb23c9fc994b27f0e26f2f63c8f53c514d52f91f57bd84849b19f86433077b64c5c8cd4992162d2ede03e4841fabc7cab93d6f23c9fb196753c9f23e4e97)))))
(br 83
(br 147
(br 63 (k 4 7 0x9d9577f1cc2ce739dcbc4bd5c8f) (br 71 (k 5 11 0x850fc809aa70af4c908992f269fab6bf8e61cc9e4bb2c93) (br 79 (k 5 11 0x17f0adbb0e61589e2d9a65dcbc49513afae6dfafe9fa8e9dab6cb) (k 6 15 0x5fc3389ecb08e258c615993278b6a59a65d8549925d21cb121b051a6d9a0d6d4e46093c6583ce625d5625265434d52e4d32ec7f2f))))
(br 105
(k 6 14 0xdd052e727ea9b2d2f6934ee7e5353f8fabea3126428fe3749e25b7b52d3b9fcbc5182e62c5f9fa5e28cfe4fd4d3747f5725e4fabe67)
(br 93 (k 6 11 0x2ac3fac64867e23eae8517d1d4cd9f83f07f574dd3f52e5e4f91f2d25e1f8dd4793ebd0b91ba4f23f16cda5627252d5d5f51ec623d2f55e964667f1f) (br 63 (k 6 11 0x47d9f4bc770963be4c5b1638fa2a428eea310a2d8ee51dec9e9354bc5bab8adaaf591c36d2af4526ed1b36c5ab7132b6aaa33639695b62d470b77f58e7658d475fc89d5e3f3f) (br 79 (k 0 0 0x0) (br 57 (k 6 13 0x2872f0498be5f4b47c8f59c8f89ab2f4556547196b2d7d7752c4bf26a3a96bba3f3b9fa8c97996478464bed9cfc9fcbd477b11f23d4763) (br 51 (k 6 13 0x12e4e902558c11453874e97a585f2f14b9793c8a92e8f5fc4491a4d92635826118d54347e19a358c609837a79789e24cbd4786eb04a914bd1a86adc652f3f) (br 45 (k 6 10 0x26f2f28665b173f13bbf92edba8c52ca5a6e5f51ca34bdec21ad383e354bea350e7e03ea38fd8cd3860c7cd54bd2e2b897a5d3b57) (br 39 (k 6 11 0x65cfc3f4bc962321dcfc5655d2f49e4c6082b4bc8f18d2e2773f4559246a8c8f81f3044b9925757c8f51d8c096418c69747abe15bb1b6ea350e7e28e5f4b) (k 7 15 0x47a5ea2921a69828ad5c3194624c7e28d96214bd32c31876419471f23e51d8d1e03697c96959563190647dec3b92647957931268f9372f8c647d2ca397a5cab8c152c4992cab20c63978832ac634782f92cab6582b0c6498ee35e9c870f2329925722b371454a4aed3a6f1f34f2f02b06d2e0465f3b8d61ac7e1f1922f926358cb31a3d473f))))))))))
(br 71
(br 75 (br 101 (k 7 14 0x12114b1f6bc294b925b378f4bd3f5bc2556a17c835c8809d4899b65f529577b2729f852d5d5b4de3e5053f56d37b79579305619d474bd3f21eac730676dd1d218aeb78b9448890589f90c3639a8c1cd6a559721d54b27) (k 7 12 0x1252e896ac902e12aeb7a7e25b6c42a3e1f97a5f4a30832fea42f8db9314658d445189d5898b97a3f256c8812952f1474b1e5056aae40bea8d3d2b465b2465c2951325045f03a8eeb12d6b3256c972494912e4fd079255026db06421d45f496521d602dd)) (k 6 12 0x24b263aa4b7b52c1b8d63b90e7313c339432b7972279352c89d7e7e2728acfdb7bd8d12b4cbb78c9344adb1a8c9b2de9386726f6fc996fd788fae49b3767ebb))
(br 67
(k 7 13 0x3f43f2ac60e724da8cd51462da4ecb1aa1aa5f2249b5185f6585ab2c5e32e6f3f0d5a787ed3c4726d467f10a6a92a6e936298b914c9b518a365c7c14c1791d722f8bb4dc730ece227ec53e84cb14e13550628cd54492a6e93f65cbc5195a4952f13667214ad02e42a8eb21bb2f3f52521468a8cad9a82e65e9912efd19cad28d022ec6895aa3a389f9069713c5b1569ba8d969f)
(br 63
(br 75 (br 77 (k 4 7 0xb92c43b90a8fa7ea30b65327f43) (k 7 15 0x99494c121414f7e9aa4cb4c49c9d3f9792f158939769fcbda71f84b4adab34cab24cbd976831fa38932415aa2b0d526456471268f88e058fc24dfa6093253aba860fdd08fad9277371b2470da8e9324997d46b9)) (k 6 11 0xa19353745719c7793e4c23f63c9a8c37726d310515c70a3313bf8ce2546b2e5463653b97a873f12f50e7e4952f19e4f5b))
(br 59
(k 7 14 0x52bf54319d3f0da528ab44855b452a56a8c2b4fd3386e4bcb65dc9cc991551b4cada9e9f83714d460dd272db2c5592f47e4a10233a87291945daadfa1b258a028c9942f89eab5185497ac2a9b2f294ab27c28c9dcbd138ca42435b270cfc4be8ab7a7e4fdaa55d5d965042d5faab9970124b29484b16e8d547d3697)
(br 51
(k 7 14 0x1125f13c9b374519212873f49d96305ba13c854dd3c44826aac8528d8b2f09d32499295124fd153746cd345dd0c6ec94853f58a2726ca8d43214fd0ca2fb05a2327274fcd3569134dc55945b7a76a3ab6afa7ebf95ba7c9cbfb2e50e9e9b92965f460ba6aa3659369f)
(br 47 (br 105 (k 5 8 0x55d622e57a2554afd27c629122b81c94a49ae4954ba8cd5) (br 57 (k 4 9 0x1f495086972a1b2e7e4a9ba304993769697) (br 75 (br 101 (k 7 12 0x1472147c5494a53d724b5642a4a52e72651f4c486f68351c4f45b25906a1e3c2e4965ed072f03caa4a338860994fa2f529455125ed434192156d7764dab5eca34bd733f0a54bd4f25906a3853224d5a274f9f9476f) (k 7 12 0x55d434bca30837e9822247d51b6451a0ad529e9f93f454711468ca16722e4b12acd928e5e4bd1527e4a56cadd5d7728d3f7eb146090a6a9463f58a950853065e406ae24a97d2e86b1929505219fb74b1a3e28e7e52cab0a35eaaf3f4ee869b)) (k 4 6 0xdc4f10aa5dbc24f4e9b8c5224b91b8af3f)))) (br 43 (k 7 14 0x5ca0cc50bc9b0b52ad1349c862db2ca30a61f8368e62cae4712549b13d46178a320c5a8b6499065193d971f136178a69ba3e51cfc5d8bb299a64b89325c7ea4a6b05c4544f3588c3152e475196527e974ee8656d4f4ed969f) (br 75 (k 7 15 0x14b58ce71f4fc9f13c4989e53d2f9f93e5305d104b13989e2f1263552f27a7e55e3e4fa8683326a1856d06991c4634fe5e2b68324a5316d9350dfa17294a1a532ac5b51b141f93e28d8a95101484859794f5cd3d4ac537e890a5223a6f2f47e4a1254fb1e97d2d3fa190116c3fabb7453c4759e5e0eb7b64c5b4f85b1cc8353dc747d379f94613a6a8765babb2c28e9e178b7a6e3f0be3e9b) (k 6 13 0x18c9b2863711f1cc5b24ca61cc2e1180e58ca535a8c399972706ec9946d3089454d6278b63199326c635da4e6990647))))))))))))
(br 91
(br 143
(br 89 (k 6 11 0x5315c27c6932ca61d907273860ff7360c829b690f0e4e70fb69d85cd5b4ecfe25c9ede4312e97a764d4d547459cb9aaf7f6dcff2721823cb93552f572af6f4dd2f15e4c62952669ab4b) (br 109 (k 5 8 0x14a60d5d6f24e479fc464952b54a2f9016eb4caf) (br 149 (k 6 11 0xa3272375776f2c61f2c67f1769715aaf16f5292e4bdbad351c27443b55763f96b74d8b2d6cbb17635195e3754d69d5ca69822e5bb27) (k 7 13 0x2475758c32cff27083b7a6f4b07e3fa5c4e94e4992ed31a614690a0a97dbd475d851dbc7f25cbb146cbabec61bb6f0d1316dea316cd315a3698aaf1a697a595b0b558cfe5db745d95ec11969793a7c326b187e31577575bece1725dd9e4e2e4a727da6578ec4a5614dcd568962344d523d4a12f58d4fb7aed4b34d2728a9bd5dba2ec7f16d572be4677))))
(br 147
(br 87
(k 6 14 0x40521424c917b4ad1e4e61a0777b63d2b27e6e14152a468a9dc2713c52a2a60a7e52d108f4dc359767709d8f27d2b6892219aa5809b654ab4515293b93ea69298a92ec5)
(br 105
(k 4 7 0x27c9690add25ea793e47a9447a5d15)
(br 93
(k 6 11 0x7f26c29c9397a9e1f8934b48747b463b0a76e8da23d2f4269a52a2a770fe5349747a9f2b10a5244e296e6969265252d9192e9f)
(br 51
(k 7 14 0x1fa92d9c9ccdc2748759a566d84ea1b0536d3f7f2fe4f13e6f1dc6e99621a932b4a527566959b636d210d62b4f89e214df6f36e27566b3a5616c65ae77b4fa9616680ace4352c9e37d3c208d62cc6b29c9e6d93e37a7605e8516d3b1a47714ea78ee9f0d23b93c76354851a44f89e9312e498bc2ccc53749fbd8dd3144f219dede0ec831ba4f89ea58b677093355663b8b66d8bc3f2f)
(br 45
(k 6 11 0xb56e94a9f13c32a7adb1dc49996d3a6f4f22a60d056ee3c6dcbc17280b2c8524e9e1ba5c8ee5e97)
(br 39
(k 7 15 0x9f19649d3c65a568f0a6e185991ec111e65a5d4d375230a4a3b7f0da2f1268f598ee6df0c9da47db2193b36c585733442b59b466ddfc68d9ccd8967715759b6ed1ad6ad8ee8fc986e9338f4ac3452b53cd6478ee1996763d2b1dca625dbec61964790c68a7a47e4c7758cae7f)
(br 33
(br 63 (br 109 (k 3 6 0x14f26572cb4b477) (br 59 (k 5 9 0x2b62a52a4651d666edbc6695280d3cb7a92369324091f2f) (k 6 15 0x32c4eedec7acea789332d1e53d5b55d3b15b55d67b095b55ee62a50156e4c9de8c428d383212948b121c95a48ae8ef0efe07cb915c262af7f15b2f59c2bd3f6e5cdc3534874ee8eb3))) (k 1 1 0x8f))
(br 27 (k 6 13 0xfe6594c3b15c6f25e3791e0571bd66958d77f23ca72464ac94d1549b7d9cff7b0cb14cfe4787f29c8f4f92b32c9fbfd8d4b) (br 21 (k 6 12 0x8f4bc6f065a7d2b4dcd65391e29c6625ad5ac64bcaccb27d0636d2b298c10c948d9329b2c69215667f) (br 165 (k 2 3 0x29cbc93) (br 177 (k 5 10 0x9f23ca785e3b91e2e4d51aa3f23cd6196b91dc6f0bc264ac771989d23c9631e774aca67f) (br 213 (k 5 10 0x478df7b17f32ca649b4e2152d12ecb24c478ee2cd2325d266594c4ba463f0662b87e299bef67f) (br 189 (br 63 (k 7 15 0x9709cb90bc8683e32cae6a93a4792c23cae1b04b0bdba918836088c419bc68972538cc6d8db23d0a2a4ee659ac10e348ccde658ee17acc809573b84a93e46992b31b4dd25d736594c6092e524326fe1f69c8f2520b95c7721d6693) (k 3 5 0x9323c0f91e43cbc6f)) (k 3 7 0x2df3b1dca6498967f))))))))))))))
(br 177 (k 0 0 0x0) (br 163 (k 5 9 0x5252d61d3b52ccb2568c946435254b55746576a59a72f) (br 167 (k 6 10 0x14963d7308f2e6435715a55c992e5456e91ed309f4b976578af47a334b057ded9f5bd655d84e65691c5501ab9294be9632e8b37) (br 171 (br 151 (k 6 15 0x5b6bc4f6f69597c2577b10cbecb87c659bd370cedb9ab0efc395a8c4299621a3c6da5629d467f52c3b89ec797b28e566dabc2954d376566db4c4deb23068abb) (k 5 9 0xa32ec8a89d8bbbff0d23959667f0cb4b9768f1154971e959b6af)) (br 179 (k 5 9 0x526127e949a28506df595165a4b70f2f30e4b6de9bb4ca2a134b) (br 183 (k 6 12 0x13b0ca65c8fb0a5c4ed096883b9b6430d15292f7b6595aaf12b65d87aca12374ada2aeca292b84a5a92b4c4ed461064f946d12b4bd93e3b36d2b5791529497374b9699454257737) (k 7 11 0x26ecbcbd7f26f231495665f2b32e9b9374b656c7ddd7306e5d83b98aa30f9660ce9f61e6e0bc830d25303e4717d374b82165e97478ad1a262a2a7713cdb57d2cadb0e4bd7f5dd9f61e6e4de964dd771de7625b375cd3b6ae56d3)))))))))
(br 143
(br 87
(br 101 (k 7 11 0x23c874dc3f90f275bc335193f6ee078a70dd574dcde2246d0e69743cfc11e871bd6f9fe8c64d274fd231583f8df570de4bcdd3f12f2721856f27274edb35bce6b3163c3aded384fed6ad96d3b0ad63938ad96ca34fe6e9f) (br 151 (k 6 11 0x599b73718a9709b92d7f5989e6d976a71a24793726e9d599376d94528d2395d5ca6a761a28f206aec3884b44294eead11eb336c62876479b92324cc54bdbc4ada34dc4f5392ed3) (k 7 15 0x2cc59a9c4ca5c4a54ec114b598766da7f370b3254d14c80b9669d4dd25568ad5856f514772cdfa60d5c43890a0a8cb24d936d827e844d75254dbc9957d58e62e69ed15614a537a5adeb39293f1235993748e7e95b8492a3260b6d5a24efd305a28f24a13ad1316ae272928dfb727d3f36e6e23d0e24a893054ea3)))
(br 75
(br 79 (k 6 11 0x530fd8a6e972991296292a132535987e5cbf45cb041cd371958a53c65225195ca8c5c98f2e55d61c60cdd47a59a72f0930ad3dc993f2d85c90f27b18c5926b94a49695d6f4dd46cb) (br 101 (k 5 9 0x63c939393d1909c4dcdedfa5f5721260a4228e333f0e6b3) (k 7 14 0xecb3a56b1e2c271fa609bc1f1fc60a4a6a92b7e89fb5495bf499ab8ac1fc92a726a9fa6f2ce59d5c57931aa9b89ab54fdbe9290e22bdf537b58fc2b82db5537a3ad63566a194573785718c771bd0204d2624c471393f67e3b87c7f0b6319bc318df4b39a8c414a3255aa4f52b7ea722ce4a8f28e12f2664cbb20c519a72b2ceae091598ef371ce972f)))
(br 71 (k 7 14 0x13f0b5a476f5d8e6c98ada3a97a4b6f64da69fcdc871ba449829f89289dbb2963721ce6279a665c9cb18488fe9089fadae695c9c4864f63398d5a58399268910aa5375a6226a2cfc8c93ca3a7e376128eb6cb1cad4606d6aa733f1832b27d76a7) (br 67 (k 7 11 0x4ac6e8fe39a7c7e9529ca6e3f4a3399631aa7ea8ccb146659cd4f3f09e9f967b193f13d3f4b14636854a8d126e966a5d5c68d121b67e405ba4fd3ebb0cb39892a64a6afead3f46e9123f32d3e55d7727) (br 63 (k 7 13 0x3bcdc4166f3f34d631a69fd1c138ae23815ac6571cc92cdc59d7311f265deec60a4ba7298899b653bf85c8ae39a6f6b5fc7e16c2b58d972729a6e9821a74dece31a57575d8e158c4f8dea3a6ecb316a39969bb4f5728ea316bd3a6e3f9f8a6a8ead92bab9ba9bcbc3f6993726e3f1371fa8f5705ccb147659ce4ea7) (br 59 (k 5 9 0x14cd32ec4de721cc817e8ad51e4aa32ae2d8e61b4c3aae9f87e8937546a70bbb794f2f) (br 55 (k 6 14 0x4dc299a65dc9c6081d83f95a6e31d5d76a583f2123059182a32a39f858db35ad674de7e2ef3f59f265d863a5a8ce627e6e8aca31ba3f4bda655cbb1ce4ea7) (k 7 15 0x27a7e69a8cb78d39fcdc271a69b91c2f8dd1f95713e5e3044fcbe1fa562389e9303f13d26355b65b0570dc5f0fe7e4fe566b2c64fd4d2f8cd6e89e635192b05f59d7749ad69a9025dc9ea3cfcd339a9c182379ba7e27c3194a9b16b4d47e0f94a8325e7353aec1f93e09ecb0ad304993f44f298829b653bf80e0a76b1b94e126c1374371fa7ce60569f55d7727))))))))
(br 87
(br 155
(br 151 (k 7 15 0x25bbd144854ac9f0d93259d92a0a2b2a4c35054965a41529a891348d2d4a470c1672122c696aa2ab456a64a4af639b2e136f0db4ad8d5864a9ea6a29b7b2949748c89e3c91acd2b84a0a1dd8f2ccdb4ad059c90596d5c4ac9f8490994a5a92b4c36e5aa2a129a8b336caccb64b4b) (k 7 15 0x1414a49dc24ab94e545575986d21296a0b572d545568d129cad4790b3915a6894e5ecd92d6fe47901b596b23d45364b59c92b36eaec10ee3048f59884a834d305155698b251593a9096696f92aa22cc9f29a9299a9edef66062daceaab99aa8f0f3627fc3ad9590ee5990e4fa7ee786bc7cf416e1268982cd15f55ef6c793f05c9886dec2b1ac4316dc36edb366c60a2b6b8989f8854fe4e4627e76cb))
(br 159
(br 151 (br 171 (k 5 8 0x971fa6597c3f59248952a71a2cb91e65aac82a6a96a43452329aa5a82a56909a761) (br 147 (k 7 15 0x4f6faaad6d4b0915b61a1934897b5b94956771124a99764d516897b68dab5451348d6b6595a8f04e61abaabfa35b486d26f6a5b8eb599768d6b64c8f71d5fada26a71498695a9ca825265a9a94994a0a345fb7f) (br 83 (k 7 11 0x4ed132438b1c289c349dca5452127ea1a3472b50e424865a2b243a7b0d8c8c9ad74362ca1afee5b169dcae537717744e1a94f1c7ea12a289dc35459089d3048f30221e770d8c9814ee5289e5c5492144ec2c591944cac992e186a8a425454ee5387) (k 6 15 0x32d232cc170cb48cb3bf8cb478891cc48ada5db44c52b48321a94b2cef770b3bf8831a26295a419deee6719610d515094a4ab3a8e644b2cfd3b86ca82cb224952f99732d1e17d8a97)))) (k 7 13 0x434d129c4e6fe4a545b591ead29e2b51ec9a722a2a496a9cc3515bf8d1b5b045694e4f4d12b51e48cc51a26294e756fd7d4ecce5b4c5254d14f6d6fd031592aad864223cab5be729aa5a524d14f6521cc8f2ad6f4a6122ac9d4a62a385234a4a5226c91b34d25264ce61acb))
(br 167
(k 7 13 0x10d3049d516ee3152f4b34c2b6b490321b08fd4168a4854555d5c3f50543566a68fd4be4652cb1608fd27ab0a02cb22ac518280ab6fa296b30b344d4d4552365df46629a9cc34979fa60b4425ed1b0a02cb1237eb14ea15b4558fb5b2c65d5c91ab72f4e6a222a8113264a74ab4359b27)
(br 171
(br 161 (k 0 0 0x0) (br 85 (k 5 10 0x12f271b751ac65d9dc3b0d193a4a8c8974a84e534fd28d8a91dec08333cbda32b) (br 78 (k 6 12 0x10637accc5099385666d99c84a96257094ece1909fa2954da2a9c8707e95b7d598addb913c78ada2b6127889254ad6da56106b313d8f4acdb5fede4f4ad13cdb4ae8b27) (br 162 (br 151 (br 64 (k 4 9 0x24b015b5614f4aaedc4f15a53b6d2b) (br 36 (k 3 6 0x22501254cb2b4c5) (k 6 15 0x1857eacc59a566db054d48c09e93c94954f50113d92a27932e6cbd2d666dc836595a8f0652253d405666da565698a1f2c29594e80a7a4a9855cd614f5966295a2d14aa69b659a563b))) (k 5 9 0x167bb5cc59ebc3bdbc2be9ae4d4b598651dcadbd8b3b7a568f)) (k 7 13 0x89404ad254cb3452b16695a5c0ed4abbad23152e6089e6d97725cc1959393074b5995b304b332d8452ab660a2a279b6958d12b42712a89acd8f09e44c8759d84b7cad1e2024aaccad4acc789e6da56304a55995a62d86fb27)))))
(br 175
(br 147 (br 138 (k 1 1 0xc1) (br 96 (k 6 10 0x5ecfd8697b36e5255dfc2b8bc44c9559b1e58849accd127a568f11e65ebc8292943566c786527a56a7) (br 145 (k 4 7 0x1217ea5f3d25ea69fb45524ccadb39) (br 82 (k 5 9 0xb33f4ad10d3b9561dd8f2ccdb3993e41b2c4f5661da568f) (br 89 (br 165 (k 2 3 0xd1b072f) (k 6 15 0x1949641b8e5393b2f2f64edfd6b10e2587641b2c2590a64a3c4190e478ac23c772a4ca19c93105c9a3d923790cbf9965ac8fc99933469bab095258a9344ba485056496b6d8de73)) (k 5 13 0xad1226d93ecb23c293591bc935f56bbdb6e278a76d8d14fa574d)))))) (k 5 12 0xad94a59a476f52c8734c15bc9afedb68cc12cf4e3998752d7614a1d91edb68c4f4ada6a7))
(br 183
(br 147 (br 149 (k 2 2 0x5ad3b) (br 157 (k 4 7 0x32c66a4297b56c1acd8f) (br 177 (k 3 4 0x1b6cb2aa92dac8f) (k 7 15 0x13ecb5fd6b0fc8f13e149a295b949455361a55dedab32664eb6e3a464949fb99cc94a1a32e8a432ecee5852555492dad7329b5bcb8771669709c3b13c19270c3525404d15995a6720cbb4794d27d5b48c224661d8de13a6f218e6b32c26893c1127310d66224ad336f62736eff2f)))) (k 6 15 0x2b6a1adab0a56aaa4b971620ef976590a2fb1444a56294c2a9639accad21ad12429294560e524b1a25684c5ed96832ed234acee2cc8f1fa568a362923689dccf77))
(br 147 (br 215 (k 5 8 0x435291253b97f64c7359a5626b25a5a3c8694909f45ad98f2e6bbace76cb) (br 199 (k 5 9 0xc164d7745413f3b65a742cec297a968f2c6bf91e95a5eab092ced969c91e959599792f496970d) (br 191 (k 7 13 0x56cb6d5ac6cb02b90e4312a73ad89793b9312a829ce76364b5a5acc4356668823db2c69fab3b093c52e1ab1e8c5298247887414cd598a5e4ca59d6524bd56524a6d2d6386dec868b3224cbb095adb2d72b) (br 157 (k 4 5 0x1a329639accb9b0e9f166a7) (br 181 (k 6 11 0x274c2d14aaab729073275666da9c29523a28addde527719365d66bda3dc76fc56e53b713da2a525dec387) (br 195 (k 2 2 0x584c1) (k 7 15 0x17d23c26b65a5a72659b249539c0e5c3b864a6ab34794f830b32923991e55a5277adb765f44d6b692d2f2e52c29277ade9f7e272cbd6f6f7b24acbaf66d98329dd774dcb29691e9ca5e5db70b64ea1a69e8c4f1498697d60d519492d4d53d54473b0acc2b4ee53b6eb77704e72eb327a9c8becf53552f2f7b74c9a8ee9fad89fc2a4626a4a696b32eeef73))))))) (k 6 12 0x95a9d7f65c11ea2acc848b3a29deee5159761cc54b84c982b313c3b8b64995a51afedb04b5fca324db627a3d4f4b00323ccbaeecfa763b68d8f13d2b5389923d2ed3))))))))
(br 151
(br 71
(k 5 8 0xb91a670962850ba4094abd3249303b18d8f4fce61669f9cc9e13d2ecb)
(br 85
(k 6 11 0x32c473f87e2147737dec1bc76118662f457933263b93c0fc7fbd83b99c7fc9a5c428ee28eb3dcd931dc9e1dd3e379cc214771d87763c631f8fe4fa7ebb)
(br 57 (br 55 (k 4 5 0x11256a145696c3067e4f89e93) (br 39 (k 5 9 0x5ad5b4ef86d9d84b0ab660dcc2f566a690d1b5453f582515bb3d0489aa42a6487599ba77) (br 79 (k 3 5 0x42b74b3294c1) (k 6 15 0x28a1c2a94e4c9869aa0c6655c974448cc409aa2e90486972598c6b11068731e31b4c4c90252866c79935253b32db39f9734ecc6599fc3b9661965d21c6e94a7763c43acc6998c5e0f)))) (br 63 (k 0 0 0x0) (br 105 (k 4 7 0xee76abab470a732d07e4fa6448aae85) (br 93 (k 5 12 0x42a5a5eaae55d7fe187770c5e59f66374c1b98bd1ded64fa7e3b) (k 7 15 0x6321c9f1bc0ed29204d53b88e31886a523b1825ad35324763f03cce1668525c931dc2b378812753f7b07612cde17a3b10a27cee4b1ac098d6933386715e4c12e6e8ecee18c33e4c564f21a224ca0eca56a93a0ec1d93c2f0b9425016a9fa6f4b96d4b)))))))
(br 159 (k 7 15 0x5c6c2c119284b5490ce41fd8207e56a5a7f6a93b24e7221a677edfc3f6ffcf1826a8ee355395065a0d594a72a0cb4565edac4852d42885a497a34d268f1211fd67334df99ac7aee43f0c3fc4ef624c098569f57d770bc90a3c23c96598d67fc9ac607649857931fc9e03ec92a4e10bc7f2d90d24cab2126091f770ee498b78f51d2e13c2f1fd3759d6309e17ddc8751ce6cb) (br 79 (br 101 (br 45 (k 3 3 0x214a91ba7f) (k 7 15 0x12cab24d7f1fcb38abafa8e18c6b2a6b63f95b2becba6f932becba6ea3c943e57f7ebfb1f7b12611b263feac4dd5bcfb1e370ce067558962b91e6d90f5f4dd3b63f262b0d6af89631d8c5cc7f15ac64f)) (k 5 10 0x5fcd32ec3764aa699356993374c96083fb0539414dbbf9fa670ceb5b1e2b10a49992699768f)) (k 7 15 0x3baec730ab428b6675ac5feb656c9b0ee4dacf5f2ac4fc9827a14770324575f21d56cb59859a152d1dc226ab12c5baf90ea3b2f5e5edc36acbb16f3e166b190ea3b2ce616c7721a9b863609668ab2c609ba3fc79fc970e6bf9764b87315f659fcd325cc6278c103cd7d969121432c85af9cc10b5f3993c1935f65a5a7f25d661a7772cc9795859a145daf4318732792ecb24f1e8f))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, false), (130, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, true), (99, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3.main
