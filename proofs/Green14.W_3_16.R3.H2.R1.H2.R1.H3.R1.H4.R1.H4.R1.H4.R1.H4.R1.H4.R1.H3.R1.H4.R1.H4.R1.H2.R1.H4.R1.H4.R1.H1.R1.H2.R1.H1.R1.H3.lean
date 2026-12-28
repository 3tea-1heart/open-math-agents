import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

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
    ClosedState 115 238 (0x2020040800000000000000000000000000, 0x9ffa0002200000000000000000000000) ∧
    ClosedState 115 238 (0x80020040400000000000000000000000000, 0x1000209ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 106
(br 135
(br 132 (k 6 10 0xab2c432d7263925589254ad2f4deee9715a36d2f6e59650d5347702476e6abacb4d157a1aa6b0a5242a6e93849aae56ac3253465f5b) (br 104 (k 4 4 0x1151ec3b942ab2528ca02c7) (k 7 14 0xb9255255553d0974564ab115a5cad232c55a4c6320c55da53224c63157692dd522e58527aa1528a8ae4a1a969e8f2a18ac649e97a928a132292972971061acf61329db3526a731e32c117350ed2ac8bfa5f3b94a6e4a6664bd536252958e2e24d634ccc1938b9a872f4ce3250c9eac35b2af4d3064a25e9725297d366b010a124d2e5392f5e95a495012956225d4d2aca55a9824bd1d25596e1)))
(br 99
(br 111 (k 6 10 0xad1d4bd212a712d6896294a022f612ab0a568a5253a0218c9560a129b2b68390193b2641ea6aba7649d071cd533189d294ab1fc8525e467b) (br 175 (k 7 14 0x3c99a4a8a158aac39a9c998c68714a6096218c73539fc2d4bd2b5166594e559369187c224b155982304b13f94e3f52c2666314c9b1cdb60c639b6d16232bd246298c6773d9194a50965a3c438951f4855594e568ab15a8b50891ac6ab18cdb22c873b9013f50941d966f) (br 183 (k 6 13 0x9b2549d294ad25c82a26318a52b5b68f0bd1dc852851e07ac425856a3db6659364b8ae2f0b14787b18c4b4b93c5092e3d97a8493a1ed625f2ac0eeab1cc7b1fc8f68a5280a122152d285622c5826f) (br 162 (k 0 0 0x0) (k 7 15 0x4a50142485136c12c4318cb39a9ca3a96c9947bdac618eae8b87b93892a47635eca5cdc659363189b36e46a58db32e275719696a2b172268a89e9eccb91c9f1e58c91a275728f7f4ac99cdd17df93348cb1b5665865cceff470c689a6691c9c44f1e3451931d5d17d7a0e52d6322634519424c7572472741f3e8f)))))
(br 111
(br 91 (k 5 8 0x10d1655d0c234a160a2a93136218fe5ed5368d2733153499273dc8ca7a66919234ce5e83) (br 77 (k 6 11 0x2a4498935394a2550158942c12acad14a93a0e1fc8720cd209c631f9439d8b64ad423bad424c85284a5609565892280a12cd) (br 85 (k 6 15 0x1091c254c64a1083439012454d56c97294a148e5e4252ab925a82a52224ad2e6129ca02b121248a0252b345892250b4458a765ea02b5) (k 7 14 0x48c58e8e919cc54eae632a6c9a4e55d3b49e2657c5b31a9c278c613ece304a556e5e21c631dd2e831060c67b4b8ee8f2b41423308c732a48318d4e405096695a6888ca05474d5295ea2c405623844bc65095e83b22c2f18d53181174954a51631aa6890c6a9912830b1245123e94297609a293))))
(br 75
(br 165 (k 6 14 0x21c5309353d726f013a0c531cd27c78831ceee54e8e1f883a78de6da3c2f516398a620ec12b4bd2e5261725ea4f4624d0622d4313cdbb9b072f) (br 177 (k 5 9 0x5aaf78f91a3c49cc6415835d4db919354551948d43a794f21d3b41d5d6f) (br 147 (k 6 10 0x2132f1fc458ee17c7f49a561277b4acc773109978fe22c4f4aee7b315b535073065e3fe8d831014b50d29309978fe948434a5671ccdb5169f23) (br 151 (k 5 8 0x1014641dd26659b72305b36e4663156b3e0c91a5a7ea1a83) (k 6 15 0x37d0c92a569da4c83105294b119625516158b6d5e3cdba1896e3f2650f06b989cb06b1414db9198f1166dd0d2341a3c466869ba5649ae6516474f)))))
(br 165
(br 57 (k 4 9 0x28edb47acf3322c569bca72672f) (k 5 15 0x11e438de05e8a68f9989e37ac66b16a529360fa0c9d5ba264984f1063d87b89a3d4e8b))
(br 171 (k 6 11 0x5399647abf530ec49b6c630de2f91e29c9b3f89e1264d9fd5f4bcb7270b74982faae261263aae4d1334b50db9789ebf91e3fa9c478de9b0bd6090152891304d18aade668b) (br 177 (k 6 12 0x1365596f4f41c3983f91eb5334bd4d88f13d4e558b39b6bdc8d6f270a71bcdb26cb79396c3f8de0b54789e37c9d560fea7ccd6e49d4e8b) (br 69 (k 6 14 0xcd2d49789ea71fc8f68cb726d8325e478fe56d1555c4c214a124d7213c8f5e96a07f1bc8f4acbd54b0442a9424e9f150c18cc1d6e10e6695a7f1bd3624e27cbc9791f5f1fd4f33) (br 63 (k 5 10 0x24649a6cb70cb39a9c24cdb5b8db4d94e36c63478cb4ed5318ebf3316e53dec5b9376f) (br 45 (k 3 6 0x1966dc9c9326cb7) (br 39 (k 4 6 0xab41c9b29c3987391923454a73062727) (br 147 (k 6 15 0x4bd4f23c5b9b665dec1224e97d563d85ea7854ae4de4792f1bd4e1bd367305f63d6f53c339bc8f559b63d8734cd4e5b8acc18cb9986f23ca726c1bd5647c8ce63706745d564d96e43) (k 4 5 0x5bca757c1bd3655d3c319b72f)))))))))))))
(br 91
(br 105
(br 131 (k 6 12 0xa125e43a4c959fc1fe82308a9409224152f5c943192c415a9d24c7f5c8931fd421dd492852d58c848d2de3aafac59263f857a64a51d452ac5724cea641515465022bd654b61ad1) (br 110 (k 6 11 0x92aa454a649da5ab111ea292b4bd27455029493729d29548bd24ca15cc244be524e92d22a932f572849535143cae49d50c845ac45876dbacf5793a5a8ba4301) (br 138 (k 6 12 0x7f26e5b4cc4aa0a4b56240ca44ad7759c9dc3d175cc8487c65090b184a3290a849caf687aa45c91e525099ba1a948b9435be548c887e7f4a53348672d1) (br 82 (k 7 14 0x20c952b432e52409624b529a0ae41592dced2d2f4cb5cc845e99642a64910812b64258a841630d25652a92724eca18ea6a96a924ed499489cca553434b9286421732182b4499a428783b4ac8bab996414999c895d5d2f28e97ce796594614f49d4a77a2575729f394bf5e2e5692d2a9344a1d097f5bd6743d2f32f260a795d5c90ac253a2d6732eef19) (br 166 (k 7 15 0x5264e2e69666c844790226a3b5cc246895a40ae72910958856c854214cad1957251e0211b1748529689ec5ca92a0a72849395085713eb11ada28089c22e96ae5595a4cd90a922e6122c6520cab92850125ad1424f63515990a92204b9848df9483fd9c9bd4c97a1f173d90c58942848ad5c92968890a4b091a256ae640ca4da51252688d135a0a2c4a145da354c771625097a4ea7cf65f) (k 5 8 0xbd12a43d473b95ab12843295ab912997a6e87a8ed1))))))
(br 145
(br 111 (k 6 11 0x4ad2927d932ae93d8c4313e24b5753ea694a4c51e569493e4a5265b1ac3bb4610dd5ac699d3d2f4faa6832129089d53d47a9b4627a3255d4354d4f58e56ab) (br 87 (k 7 15 0xe1866d5b6d2b54cbfb4e9ba0ea794f4bdb6d18ee4dd3f33058d4c56826db25e15caeae55e6e83e4caba9e83e1c4ac7720c56b6eae9ba0f7b1c364f6e9994f4dd3ebd8c9d5d7b56db72717b4ad53ab97f53e0e36d7b106c5a7e4f63) (k 6 13 0x28b2f2fe5fe8eb388395ab9dfc8f93a6e2b519aba563bb5e4cc36d539988324f56c3d35635ac5c91e86a8a9bd5d2b50e9e7f)))
(br 73
(br 131 (k 6 12 0x1270b993a7c951532191622e46dcd9317246a2d53a58c5a7d534ae6625e9f4ae4eaf21c2c4874ae661828b2c4cfa7c774ae4e7f) (br 110 (k 6 11 0x14f67d7f32699af6439172d97b45ccf0f52c9f29e949014861e45d3e8b0a9949425892980a425cc9b4f582df) (br 138 (k 7 14 0x1293f917272564fa2eaf2330f13b93a1edf12b4a48f67d7f27cfe29ea3a7d1653dc71bba7a4f2b67d7f27d5e1dd7b27dbe87ccc9d9969c9be37d0f99e8c3f85ca5255a2c9f578ab4a5bea3a2e4661f43) (br 96 (br 80 (k 0 0 0x0) (br 65 (k 4 8 0x87a9ebdd4c7f37d2714f43c27a993f33) (k 7 15 0x589fd0f19c2b902df12f5ed2b45c45d5d5e3fa1e4a50d6f96c6f91e22d2b45cb6330ce47895aae8babc949730f21adf2d8f48788b5ed2b55d0f5791c2c4fe339be0fd57952811a5052f4b12d9441f495408762b8952c4a98691e8d))) (k 6 11 0x4a4579398690247a52d11a25e95b0928455d2b2b717578fe2bc7f16d8f1dd2b22e1e4bd0f51d536f9091671dd62508ad5cd6e4e7b)))))
(br 65
(br 153
(br 131 (k 5 6 0x3568f19a27cd6af2c4869724591e5b21a5c91e7f) (br 79 (k 5 10 0x15d2046b0b15bd8252a2a0fe4e27b374bcbeaf1fcdf) (br 59 (k 4 10 0x10d2ac574b18690255a942725e5f3746d) (k 7 15 0x37c7f6087f529372f860a1e52abc4e6ed4d150d63f835abaa5264812f70a14a62abc3aa3c7f43ed2484a715e47a1ec1bb8d10c142a7266f2c5527266a055da68a52f48115440d34da11f4f0a7dddbf4df96af1fd0f8a94f43c7f6e84297a53a3c1f08f5294e54cbc52a2a30abc4e8b))))
(br 147
(br 209 (k 5 11 0xaf4345e94265a0480d759f1155797a6599477149285828ab444fa6c45a8b07) (br 217 (k 6 15 0x3596253d3b59dc352f5ea50af37dc3d7a96c110f6be9ab5a4a6fc541ff5edd1425ea9243e775b2966f97c579ed070af37e524a6de45c9f4789ca82650754914d4f3457237d562060f63) (br 225 (k 6 11 0x8b9b640563c2917688a91fcb13b936a507fc19631fe2ec784dabc2b0dc7f4f9b6c11bf151be32a9e1fcee4db743b9b707) (k 7 14 0x59d8f0fedb1ba368be3db5e8a8138be9f36e9a59d17ad96c29cce55ca11dcfe6f91756c7713e3ba955f7b0c1454a55355e1b8ce6fd2c2e45c9a26b1fca75354a13e104de4dabc852f5824a44297ab92a5098a84daf48521f3b1ddba8b2f6a58b70709f15e1b9166fa06c225ab2a76659fca6a728b2b6a6a2aaf2ce4fb7e524e4809941d52453272a48a74f345075c86f0d6af37d5763))))
(br 111
(br 151 (k 4 6 0x29e8b59cdd27cbd85eb04a5458a5184ef83) (br 167 (k 4 8 0x4f5394d5194750f54c9aa7a9ca5343) (k 5 15 0x1d5393168653ac63fd5d0d17745a96b1d4ca184f6af4b58ea6d18ec54eaf7b1dcb296aa5d9c9f)))
(br 135
(k 7 13 0x2969bb6d8f08cd2cb71727a92a5e9ba137b2deaba6e9d9574ee9e5aa2c5c88cd3db6bd93553e2e96aae45e77632b69ea9e9d9563466e45d6f4ecbda2f4fb1ecc9aa764665e4266fa30579ac579179f624335215797a8160957534fd528f610a8b6ed4c97a424aab6297214662e5bf6e12a8bd18c156cddc78ee2ba54a2ea743)
(br 67
(k 0 0 0x0)
(br 63
(k 4 7 0xa1ac74f105b1c5d7b307372a6bd8ef57)
(br 51 (k 2 2 0xd6af) (br 45 (k 6 12 0x53c53cbc2e99a45d8f5ec77589073088b0be9f3598a4bd7f4dd07d1abc4dca1a3d4f4bd175708bd3d3b5dd0757aaf63) (br 87 (br 177 (k 5 14 0x4fd0caaa4a8cb16adaa6a1b7ecf9214a53556e9f175dc588d70728757) (br 161 (k 5 9 0x22ec78ef4b20e5593fab04c485451b4b53a98a8b2978708b3a98a58aa757) (br 171 (k 4 6 0x90a2d8f5ec52d823d8b152a6f53) (br 189 (k 4 4 0x304a9a94a5aa70722eada6fa3) (k 7 15 0x9bc5c2e60e4dd6f4be2e45f46c78ef4b107a5edc130b7d2dbf8ba6ea7d4c4dd822462a52b6e45d37184c5a9a2c41d1763e9652d7753d5ba99535dd5b41d179f29e9b93745eac29b5341d3753e96e1b5787))))) (k 5 10 0x45d0710a268c253a8757276aba874f0c107f072f06b15c613150a349bc77))))))))))
(br 153
(br 41
(br 111 (k 3 6 0x26c6b21c9f1fc77) (br 63 (k 4 7 0x16c4a5216ea2a4860ecb25a10d0743cee8b) (k 6 15 0x8389ea42808ae4eaf45b4b477478594d28397a96c853d36d3e172a516f8ca4268c1e5e8b05b4d9562f5735947727a97cb53b4587765c3cb1)))
(br 79
(k 0 0 0x0)
(br 17
(k 7 14 0x10f37caf59d2b1a229d4a214bd60860d3c7f43dba2e47f2760e8b10f15f3745806e18ae5b2a69593725f9309d7707f0dc865eb041fd2f43d834d15ea7a1f1521edd1a24ec1d162b9ac3b94e4393618ac13751545b6c5390ecb)
(br 9 (k 7 12 0x2d9fca709d47481a68a54d51d9d8179a52d1dc294d662abe5225494a5e879dc852bd322bd7a8b2765eaa60870f59c30d3e529b94f37e1a2f53a9b0df5288629e2a6ea0eab15e2f67736e1e41d153f94ecb) (br 1 (br 101 (k 3 4 0xee6daa6af) (k 6 15 0x7759c4305c9ac571d49d2186f2bf26346ee1325e9ac75314a7608a7079478e24a98a53b069a2bc5c8a5689834f43e2a53d0f6e84c9025e90e0e8b05b478ce53847b04dd45516db)) (br 101 (k 5 9 0x464914850915e2fc043386ea2a7f21b6c3bdec20e7f4bcab21d9d53) (br 109 (k 6 13 0xd6bd4a45f2d89e8f29ca78bfd5d0fc98be7f15e1b8bd2d92c254a13f96f16cee4390c4bd2710c275dd4a2bc69264852f48f608851ddba2bd0f8aa2c1b8860432d4d658b0515578ce9b) (br 85 (k 5 9 0x9e431be2746b21a945f11622d2b57b3e879bf150de6f86f45b7507) (br 53 (k 6 13 0x672bd5359d2b1a22a487ae4d115e9ba5f9320268d344789c90ddd4a086690651bcb5219214a6eeaf214bd6085ea3c4f1fcaf13b2f48613d3d0f8a84aa4237dbc4f1fd0f6e8a93460e8b) (k 7 12 0x145dbb7c672bd530a5374c16fd9c6f86e5ecac275573494955cee23d7a5783791e8514a4a936690de2951e97a1e7706560865184c583a2a5296aaf16abd21a2c57a0e2bc53ddd9341d1611e34ecbaf74f67d5e3061e97a2c865b))))))))))
(br 147 (k 0 0 0x0) (br 41 (k 7 14 0x7b22aab136284f655d4c96a764b6860c2305528a9a61e0d682a7d4f1820c321a1c3d2f5e8ee8b25ea7aae4798a1d4c526e1e5b060d4e1e671fc439574b4bd1dd1626cb6172dd455562f4a151cf635b7ccb) (br 111 (k 5 9 0x1dc2748e2ea9e4544732a728b1729496c284ad3788b2b8be33936ab) (br 163 (k 0 0 0x0) (br 135 (k 6 10 0xb94662e7b0f677096a2e9be4cf75322e1d96c454c12e8954f74e276ca4050946535a796a8b14a8aaac8b8eecb) (br 63 (k 4 7 0x14f5fd071163bd5c2d5176f36ccb) (k 7 15 0xb78a11df1ea9a2e7b36c9b2ac2547712a47aac652d4ea55d8a8b31eaba5e83a2f9311530529c79b736d45bbafeb794d3069e4b49b83d8c45c27c791763cee5945d2d4c5275166d883abd374b14f5fd7741c1ee2e1ec4e1d85c9d5166dd2d5e0eeaf0fc5f23eae5b2a68ba9667))))))))))))
(br 109
(br 87
(br 73
(k 7 13 0x54c95152328a952ad17b1cd1e495024661a2972f2874f21b5728b0f2d87d254a28e643e525b289274343b15ca7a66a99ccde204734bb0426c6f25d82b1081435824c95acd03ec6582569128a856d352524f1521e97b04b62729927cad45491224cab9)
(br 137 (k 7 15 0x4751512745d2382a2a92a3ac12a44cac44ce6e2a4b1938b9494a997ca45a559b985ecbd3348eae1625c99a5ecbede4a523af8c150d2f3f460a9ab4d853d9b894dbd5b50d638bc042aaa8dfec633ab60fc9ee3c4c9626fab97f16357afa2f2108f3f4cbab92f54d214cd15b79234556f4cebe1968925d1548e4f0912997aa68aa4719) (br 57 (br 145 (k 3 4 0x53d2515599a6f2f) (br 169 (k 3 3 0x4cc99cdc929fb0f) (br 153 (k 5 8 0x8f65a4a569fb4d12f7e86732e525054f4dd1ec119715) (br 155 (k 0 0 0x0) (k 7 15 0xa0aba9c9fa84a8b2f25e8ac3c45d1997a1f7b61cc70cd232c12b65e3069e15b2f4f61f4b2df2b2debbabe3054d4557749ed65acfd87897a78adc5c5cd3d1e2b68ac9d4fbf84492e15eb68ac9d976321e514fd5ed0f97a5631eadc5d875dd7f22b6f57ccb1824492e4e6b68ac9ec793))))) (br 145 (k 7 13 0x16c671dc1bd96339824c85896cc758d1e3f8ccaba5e6593e3b95761d5356d3753d270adaba9f63199ac15b932e65b0b6a988eae4f53708d5b938a998e19d5ec67b27292a86c9a6c2b4569343715abfd54a5ab865d7d8f5fd375ed5b292aa94b5793852d5d43a790d4de5e43) (k 7 15 0x58d4d5dd4b28aa993a4558e1427b16c7f22d7357297371372e58263e4a7e98e65c5c94b264e99a2d9972f1962e446b2ccd17e9a31d0d65c4c9224d9172908154bf454a3c4780c2c48d26a527e84d8229c7f19c8f11e09b2c5a8ae6b52847a5252b046710cad32e2a12f379aca725e8b07e33a6c3048d454decb11ccc9f)))))
(br 99
(br 135 (k 5 10 0x485330c63d91eb592ec10a108d8f4b6a631a67253f4cb) (br 79 (k 6 10 0x12550d3726f132de50c473314254d33969339b9cca3a86a6c8c8aa4a65a5290d7ca4a5a2852d524cb898cb998afb3ecb4b6472712790a3229aa646553a5a8707) (br 175 (k 6 13 0x284771424a94a5f1274cd423b9fcb1a2a0b646529a5d0c2dc8ca617a8b9982d942b92f4b12642452958ab4c611aa0a84bd2c4ad39a3c0e6cb5c97a5a8b5929fa56a1c2d4fe56a6c93a6e9990aa7) (k 7 15 0xa638a0e4da8487214cb2c431a9c4e6464b523b18454c629d0d5315a4dc8eaea5884a3b3352c58e6650d3331a2757bf90955ca3aa6a1a9639e3eee16339405299b96352e2e247571cd1783a3c24f075092e51c6f1423ba2cfe41c7b107508ee7f2f4972f89e117435ec6095a9b9973316345cc645cd645c4c4b51d4ae8e7eb1e37a6e83a2e531334ae8e4e52b54e0e9b9cd1e274ad1fd376f))))
(br 135
(k 7 14 0x5e94a5696afd102c112d2049d14a5a982fd41a5e25eb0dcc5abf56339a5c2b4b1335339285494252962992b65e2a4a1294ad7e9829314a569622c67354c609621f9fa97a0d2e8f2e45494ac1ac6608c615b3356d5745c97a667307399ad6ada2eabe4c434984ea4cfe58da324d065a95b58d9349d372ee9ba5e8332652a4d2ecb)
(br 75
(br 165 (k 6 10 0x29e399bc5f06594a6e4e929434a29cf26514399032916b0d2744ed0ee72f126c98b154e0e1637397a86418c520d5350c9d5aa7c3a9624bf26a9853af448a4238ac5068f) (br 140 (k 0 0 0x0) (br 177 (k 4 7 0x32ede9f53c4ea1a246a9e3ccb47a2757) (k 7 15 0x8693a13b5b51c8631884c4db339cbd8f1fc588936096a44ce69f0c1978fe8360d2353c6592316dab0d77b0de8b21a4093b9321b730b58690db998c40a1a4ea4c91a0e5e50e9e304fe48ca9a8645a0c29cad2c4c71332d1f57))))
(br 147 (k 7 15 0x969cc4f19c294a16096a849fc2855a5896a17244927492141ed07b1cb4a108539a662b126b58dc399424293d8220e92932b9294a918250ac4b53fa7c33a9e274a93f884a6ab9214dd172a94fb2c97aae1268997c6f338fea7) (br 63 (k 4 6 0x50b04b532c65a86c9a7ca7) (br 171 (k 4 6 0x17a568c68f13347a9c93) (br 51 (k 3 6 0x11e5696a66a9ccb) (br 69 (k 6 15 0x14c5e94a56a3c62ade25e83dcd6354c2320c97a6f33969332d860932419fa89b1489508a9294ad42a7c0f86e5c94fb7a4ca7) (k 5 7 0x5f61c5486e27a3c8715a5896a265722b4b113d1e9f0b786ec147b269b))))))))))
(br 112
(br 96
(br 77
(k 7 14 0x3788bae673286832a69357d2c41d5f53d2357d8c48c6f24d2b22d5f571fc3f9074f88b27d5f3308952c8b478fe48c8b1cc6f57a5c1cd33578811cc8f4a526204afca676194735848f428a3a3d2996b7c4a6424a91d23d630f)
(br 73
(br 75 (k 5 10 0x2ae91a8edf2bd4f0f235a0a89ae493a1e6fca42e8f28115e73) (br 101 (k 4 8 0x26647af621b7c7349d0f) (k 7 15 0x1292db7c8f43c6fa1e831bc4cd931cdbe37cb63f91622c4a5be5b1ce961cc371067f22e4e9f48c2e92a5894f4ad0f48cd61beaba6691c344aa3235ae529379051acb7a4f1754c66255052c47a06f83a2c9f54c8e2048f12b292e46f2888ca0f5327d1741844ac51aaf)))
(br 101 (k 6 11 0x2a4a543c398fe2d8de99a1ea720ca98831ed53279438babc09ecea984316c7b278de97106a186b2547916c7f14e6613c9716d338987b49cc69f) (br 69 (k 7 12 0x81264852f4b92b43a8d6a518a7b1bc379331bcb6296921bcd252db25e90a9f09996c8308d4a4084495a8151ca55e90aa71025e90745d2b4bc40ab34320f533994a5f529296660ba35a04a52f4828d652a7d06af) (br 163 (k 0 0 0x0) (br 57 (k 5 11 0x113939be9f12a10a6cd646f2053e48a0c57a3c20e4e3f87b6fa66a713e27c6337caf54cf697) (br 87 (k 6 12 0x29495aa6b1a4f2327caba1e9b843e962757c4f258a18b69192c258ff1e11e52d2c3f0a5a5d0c5b58e2e54d3348d17bd883ac6a1c5c468f65893cde133256526f4dcb94343f6428292a812953e83) (br 79 (k 5 10 0x4b5be830df58d065b1ac6fc4c631fc41ae689c9d33) (k 6 15 0xa541a14bd032c3cdf17b13a5e4b4187e918df4be262984f2d86fade8358c97a9f2743cc61ecd637a5c2f559264a52043f2a67b1bd2e8f)))))))))
(br 101
(br 145
(k 6 14 0x58e8a4192f86a52af21c932ac6fa4ea3a5e47a5255e8c478fe424a1c8423579278f1636f95e13d295063fabe675304790d6316dbe3f98d67)
(br 131
(k 6 12 0x1630fe4f87f25ce657906b18972bda72712569a334714f51da64393f17093abda64393f2f2ce24e8cb7d4f55a5e25e52dec4f54d5e24d3f33)
(br 82
(k 6 10 0x464699be59d534b93eb929ca910f4bab425e43a14a9275be8795344d2eab04ac5c9f698a7b4d174dea6a18839984a8d677106a1c5c8654c66af)
(br 166
(br 61 (k 5 10 0x12f5690e37d5653d9c97a87a318c24e4e9ba8697a7d53) (br 54 (k 5 9 0xc894282a5aad13a4f942c50975593eb910989a7a97a42bd2a620d3eaf) (br 47 (k 4 6 0x4993ea3af4a993eb92a6af) (k 7 15 0x4fab4a710a4893a54ce6ab0eea993eaf1a6a1926d183792aad2acaf3b887278831bcd324d3ea9a5c2452649d0fb5ab2a38d324da317a579dc49a7c4f54d2e1910a3393a4bd0f4b95327d5e2708324d0a449a337887a5eee2b4af848d41d89e318ee4323a90a4e42a1224c13a4ec9d9c49edda315e9f13e4f15a7754d2e51))))
(br 173 (k 7 15 0xaf14e5d12c930bab586325893a5f0916502a38d349a2469952484955789c568ee4267a25e8ec257721512351562047b2ad5e4313d242894095350c9658d5350cd3d990fc790f49cd3ac87334d93b587f49a8e51105beb1e2595334eb249a8e5f15a55881579b4878ad2bcab3b8c99a6934f8d3279475bea697) (br 180 (br 61 (k 4 6 0x5ec3cd322e9baa6a18e6af) (br 54 (k 4 8 0x4b93a4fae4a13144c93eaf242bd) (br 47 (k 3 4 0x11743d4725e87a8e97) (k 7 15 0x6bd051524c942629bc314dfb968c57ddc90a145ec24abac62a4a7698938787320d5e972f6b1a1e998a929da654d1727d5e27093242894284fae491284c52bca7378bd2be12351725e8974cd5622e810cc3f15cab5790c285be3990a548a72a4bd1564fabd2e51)))) (k 3 5 0x7334c832cea7a4d0f)))))))
(br 98
(br 131 (k 6 12 0x2045724e99a72b9266ab29e4f9be54f424bd434f71e535452b6b22ac9b91c84515474f53b45d2fa5a662fb595864f0d143a59a163d239092393c745156115cab928ab2bd7319) (br 111 (br 145 (k 3 5 0x9720c8751c93) (br 173 (k 5 7 0x40a8e9f20c4f9629328650d5349abc5cd6154cf62095aa7) (br 166 (k 6 15 0x20c9b1595f54745a82baa1a9707924d2e4d89c418d425d264d90c5112e5397c96a7695a4e979ec90a1a89) (k 6 14 0x2bcb124c9b13babacea7a5ea392d43d292c74f4bd47b484fd0ca3d4d8344f962d7574bd47de94f4bf5e55d4f51d2f44f4243d2fc9896d5d4f2272f51f0a97)))) (k 6 11 0x11397a5c43d56509624fa244b9264dc8c5353d26c714b84b95f4d3dab691c944a52d4e521a6894a5d192894d3d91224e9f55c49abd0fada46ad)))
(br 94
(br 131 (k 6 12 0x52d3328b4133a32ada3eaaa568a4a24ad9e8b92064b2127a15f33a58a0d2d434cd2390a5f1924651d23a28814f6431d125a5a5e2b642fd) (br 126 (k 6 9 0x2bd6b24c3ca2697a429725e206428911d4a69697a43690cab6aaa44d2f50a034d25a614ba978f289a42a5) (k 7 14 0x5ad4d242a551d2314d24c81127773d8b92acbbb1e97a3c47a049351d2e91c94a6a5e34912c4af29ea1225f2194a5a1743920457a1e935dd4710c5112f2ea8e49a5d23929238cab424eaeb3a9e97ad649502a392b4bd2d4a494c2440c8495a5e7bb48569429324a2848184df56b24b47a6840a8f254bd294b42b5254990321ad82b4a1588c23593aab0ad908ee89a4c5696235a7a97abe462b54adf)))
(br 92
(br 145
(k 5 8 0xb14950a5a942df25ea79be972aeb190568d2ba2a5a99a4eaf)
(br 131
(k 7 13 0x15717c93a6623dbc5721c90a667f24e9990f4f242a7a4ea5a3c8ea4292a769788322e4e1fd269706f3990606697a05164bc5d3d847df5595ad621168ba33215d54b27695a4f0522eb149abc2bd06318b13992f54c8350c633d8972bd274cd269f133428734cd5e2bc8f499274cd62ab)
(br 82
(k 6 11 0x52d0f34c1272b2254e5593e13e8794c93d3d2efd27250a8625e5e9911624da63688f0c45b43c934b9334f887a5cfead0839692e55886a429742942df)
(br 166
(br 54 (k 5 10 0x9921c18cd31cd2ea390e41ac4439273d88f41a7c6c8852e89715cd93790225e8eab) (br 68 (k 5 9 0x37c7b1c49d1628523c4150a24d2a4ea64a3cbc82a5296ac2ad) (br 47 (k 3 5 0x24cacae649a5d47) (br 40 (k 3 6 0x1952efd4944eb7cad) (br 33 (k 4 7 0x2049315e59c6368d7b4bd6547) (k 7 15 0x8b2bcd315eab24e9f24e4fa4c2876f43d2f28edf23a94c94ca37d2f1749db086322cab24e9e62d75264af15e9356a5c49aa62793e24c939269f1272b3d82c4e9021bea7a5caf27ed627c4fa5d2624e8e1914e6995e4f92611e56ac46b29c9d24d2e271265595e698929944ed84559274f2b52e35))))))
(br 180 (k 6 8 0x17d564d124c96886a665e1aca72c49d6f90f23a9499494d8494a5f4f7ea5c87a961a52d11e4ba14af6f86fa9687bf6862b2a3cb49d20a42bf65e89) (br 68 (k 5 7 0xe689aac8724c5848552dfa5648151e5e5ac8151dbf5b) (br 173 (br 54 (k 4 7 0x116af27c51c8132ae618cd356a9e97) (br 47 (k 4 7 0x3da5e4c9be6525e6fdccd1) (br 40 (k 4 6 0xaf7e9ed2512e57ab4558f6df) (k 7 15 0x7318c40a9e8334c9315a689be1fa651347d434ad3450215ead344ba2874b37d131a283258d1499ec5686513e57ab64a5ccd153c68a9f7758457965fa1a27b6f89c205064986f994a993e479bf7320a86ab4d13d8d42c55e558878fe6f9957328ead53d2e43)))) (k 4 8 0x5148713258d6431dac319a66f51c53a0493))))))))
(k 6 12 0x27ca51194094b0729c535775a4f6918df5289f2ae0e0f61eeb65285aaac9d4a646df11f2f246ad1564855752d2734e3a2bcab34e1a2ae0b0758b4497))))))
(br 94
(br 128
(br 126 (k 6 11 0x16f22f4f10f27d4f94a6696a4a872669d95e4d58f304a5a7a2e5564f21093cb983c28af27d332acddada93b99434ce9f2f266174932965a9092f5de6b13) (br 96 (k 6 11 0x9b90f63ad65d0a99ad134151e53c9b9b9134158ea524e97c8c9993d4953348e4f470a59490f4799a93) (br 146 (k 6 10 0xa0e1496d853d12fb08b1335369e9092e4d9289611dd3d2fd3410249a3cf642da44a71e27d274982ea4e8fbe90f2bc9f4bd2756e6a27d274be8e9726723) (br 77 (k 0 0 0x0) (br 101 (k 6 15 0x22ec72be5cac2b58e72711ed363c9718e6992f6f22e4f24e99d3c24282b4ca548e4e4ba7c9395b3994d99cbca6aaeb58b9a664f9796b24d9b0f) (k 6 12 0x878b643d2643a5c9f2bc4b93e12e6327d1e8b21e4baac7108f1cc8ba588bab812f5b899268f64cdd48e4e24c8f879ec5ca6e21eab16ca727caf1cc8b24d1e85))))))
(br 132
(br 126
(k 6 14 0x57d84ad2c256e924858a9293556949494c52b75e485274af42971262e8ad40e4c584ad409438526c485724ca92629374d52b4bd2150da45098a4855ba48a12070a28481b4a24b6889616934d)
(br 111
(br 145 (k 6 12 0x18758c53e6aa0a56a1d5cabdfca2a537725295d7d27125558f68299b4705898c795592b5c9515c5215068b2f) (br 138 (k 4 8 0xa3c9d4346535495291a72b) (br 110 (k 5 7 0x141beb428123a93a576b23a264a994a4c95a4f47) (br 166 (k 5 9 0x24aa12c2b9a9eb928e36ab44f5454bd4949ad640a8e89) (br 173 (k 5 8 0x10f51d254a40bd2640a6aa39ec18f2743e7a9488190a8a89) (br 194 (k 2 2 0x12512769) (k 7 15 0x11d4ad2923a92a52b3a268798f59e5e4bd25a388150ca1a4c95dac97cd497a3b47b492b53d2f25e95a4b47e5921475254a49aa8294a4b69de9214a5254bd134af5e4954744ca7a8f2bd0a5ca192f54d2b50ed393)))))))
(br 101 (k 6 12 0x11e4fb0ec9adeb1a5ca7a5e7308f4d5153993f330be4793524d3ed30a72751e4d53ec71412e8f224d35909192259b0f) (br 86 (k 6 14 0x16d6157915f3d15e87d0c605215ce9b6115e24cafa6a1f570d9a69ba43d2e8aa4663cd94853e4855f2509eb96d7a5c6a56f7a52c9ad6cdac9b0a4496d0d4691b489a689321c9f29cab6ea472f) (br 76 (br 161 (k 4 6 0x9ac3d3751c9aa8e99cbd23) (br 166 (k 4 6 0x1474d5230b2a4972246b1509b325) (k 6 15 0x43caf26b5b5a4dd48c24c6368c8360d1327d2e24cf612f6b1267bc9849a5f0a24d6b51d35ad8a727d476e93349e472f))) (k 7 13 0x93185a4ada9ed3455b749748c6e92e8aa4612f3524c3191a499368148d1e11f1548c9213e24d1edd11f1548ca6484b14d4909628f2e86e92e8aa468f33c941f89e2f95e4fa462053524d230ba25a6a4092691c94c2876b79274d26e97d0d1e7b))))))
(br 108
(br 126 (k 4 8 0x5bd4f25292a5a8724a792532f2ca9ac4d05) (br 130 (k 4 10 0xdd464215415caaa6ea330725f432646e912c1) (br 138 (k 5 7 0x89a3c58a2650579a6a4aad0a5908f258a26c10b121d1e2b8af5c98f07) (br 140 (k 5 8 0x12f47a5ca548cad125908d689a5ec11414969652c859094b4b65f07) (k 7 13 0x1672c37d1bab496b510abd2d674be4e3061e91d04c792f63c97a9523568ad4c84ea4c56972a51728118f23838dd608569377d63c27d9dbe8b92669a9392c84247435355a4c887b7490ac2a4d356956d2392cd415f41a5ace97ad259d2fb09674bd23a8a265245c95647a4c5ca95234d6432d143315755852f5693260937162a598297c3e4b29)))))
(br 140
(br 96 (k 6 11 0x16b51d2329e8ba5e73097256dfa2a668aa1e24283a66af53d0fa9a04455334095737d33a38974ccaf52945918af37d2687a3c48e8a3ca66a7a5e8ba1f2922641457c4d4e1bf4741cd6c7) (br 76 (k 7 13 0x8510250a42df2c294a772f10248897cd4939094b48545416d2970976fb12bfad656a4ba112e25ed79328a99e144a65e56a943366a9ea4a26b4b0df9aa7aa4d0d2f90857a4d47296662e4c796c1c2f69593f456fa52639574be6723) (br 84 (k 5 9 0x2c2df32c8524a6595a9719a9ea8aa5a5b070cd839971522b2320e25d96a5) (br 72 (k 5 8 0x4550725c9318f2329464d414b8df32e2a4d56b174932060e31e46b9) (k 7 13 0x395c4294834114425ca50e6c223c49c1ca0c55239295aa114192892c495a5907590aa2188a26289198b252b542691965689d23d252b54224c6b8394a31e467122a918e290852d848a9c491c94ad509e44995a4b94e52865d8483a462e62b2510e829c4ad50a04454a548c6595b5138951247716864212e5d1c50212f295963d91e6f86b612b54289)))))
(br 144 (br 96 (k 6 12 0xdd352a2cf4ad1a15f51ea28ad94a4cb08e2bc87d33512348f256a4a2253281292224b1638dd50e53231423895aa5) (br 88 (k 7 13 0x92a7a8ae7c9b2d42b5075c9564e91e41cdfd0883ae489be848b7c44d22ad94a4c495072b572248df2148f2b456e84f22b51237cad94a0437d250da99a2aad1be639a7075c869c1cad4490731c4da3d3294cd449b369689731e0e31eae156dfa195a4cd272765f23) (br 76 (k 6 11 0x2254d41ccb1749348c398c650c43a04a5458af43d269729e1ec93296c283a0c1f66a45f1e25cba25d2652b4c898a711e93c797923cfd44e6a528b931e46a1) (br 92 (br 145 (k 4 11 0x558f66593edf58d274cc732bc4395e568e6c7) (k 7 14 0x2d26ee7c9da968b8a71d50722686106a714e97286fa14353df78a25ca122ea7d988f25ca7d0a04adad244a2a6e9278392532c6e92ead10f07be9332845321c3919729eb823efa92a0483a9f711bb29e2899ab4fd15f0732f6641c4fbf4cbd0a4ca69775a4dd978c7535694559653cad6f97968569535fa2b64a24c755b49d3146992e63b74b8d852583cd44ba9e34e5e4ccc74fa1e2247525dbea5)) (k 6 13 0x9d48ca509f23d265694a919e40f252a26490d6c27e95a628492b5ba2b4fdbca242748f0f243afb411448949a4749))))) (k 7 14 0xdf4f5755854328a99a472525eb494afd4541bb818a84aec6a99a649c3d339288aa46ad2252237c998eac428a8eaa4991f64a4bccd415426e8589e55a3f444e3a82a5edd2c2224653760b3d12691c96521fa992b48eaa4b0b0a91a4b29a89253f4498ba9194b29a4b046fa86658ad5852b92852b7ccb8e8cb829694b4794bd05295fab9))))))
(br 88
(br 96
(br 73 (k 7 12 0x5251390a5adf52d3315e29caf6f8fe15a9f18d5345d2b3990f1dca49ca2a82882d847990871224952b53d4949292aaf949b2811be3f95e4fa3c4f94e3f89f5ed170766f2ae5b23a529228d2655e25f4b29e40d5c3193e95c9d2f0d) (br 77 (k 6 12 0x12743c974dd0d23c9394b4b9296fa1f2d21e6f96c96a1a40d5c37c431fc97348b69ba1b3b0a1a0d3348e5212537a47294dce64a52141446c9502257578687347abc6e95a23c814a64a82894cb61ad9) (br 57 (k 6 10 0x6918e5b05b1a65a971be93a9c639be8511eaf13e4b95ed91336c8a941c8d225135786f4794e2274b58c4fc9d2e83) (k 7 15 0x44d2f18e94b7d0f09712edf43c7f0fc5b968b54345344db28f096d8d8e3f9be15a960c6c737cb62b43b082652050a50d139d9b29f080a3e462248f89abc1be5b31a9c4f91e27a54d1744ca50712937a4641d4b0d1221a4cd44a0e8107ba988141c9e8ba3d5e14a91c3493ca45796314cb6ab9b28105b214d931a3d2e25c37a3c6ca061e83))))
(br 131
(br 108 (k 6 14 0x11e4cabc23c838b91a4fa4c2e64e47926ab9fc318e62bd26970929bede97a9e3b94753cfe1ec995790e4bc7f2bd4f4bb4cb525a92a2e9591731b06a9a46a192b5fd331fd5f69b1c9b) (br 104 (k 7 14 0x13e5293a428ba47abc3f9be4cd2b13b95e3c9f45c8357a4c2df4354d23578a598aaf49823ca1908da5aabce63f9ec2549323c7b57824d5e5699a3cc8515415beab12d4fa76112479cd235786913e56a84772bd56c716f53d2f37d3322eaf1dd2626b4b51d2f3d94f51d333f88526506438731ed8ed3) (br 160 (k 6 12 0xab2bc418e64294b4cd26242998fe7320d6b5792164c90c9d574cd56b9055d2696943212bd72d311e3b95e2555669b1ca9) (k 7 15 0x1a657d5c4f95e7f1be39956579b450e5a4295e69b1d3325a2855e55848b7d27106399569727c918961359723ce699906af5c92726cab01b9ef2ec0aaaaf6296a0c6a196391a672d246a5896398d699abca16383d932af4b48715ec769823d72af2ae971fcdf12f4b4af5cb4d272112e57956508df52d2731caf13e9995e9315e99a0c938e69995eab5c849c84af5acc7698d35a93749))))
(br 111
(br 73 (k 6 9 0x2056f42450aac9d22a1fca914a9d4f89f266a7d4d5e112b389c3b18d56d11024e94994b4c87a6696a8e113213456f408975252d13b4953e1dabe52c5) (br 105 (k 6 11 0x8956d150eea99eca50da54c1ed72a9d5e4248a5c429423b9fc42942870894ed2d526524ea7c5c843ae4e694aa64f8c6a7) (br 77 (k 5 7 0x812ac9d4243d94a2562ad12d457921345024ecaf4b652c5) (br 57 (k 6 14 0x2847b0a15594e2309f23ca725e924d1563f04eaad438f0a7212809724eaad437316c484cd55a0268a1422aab1fc8f27da280a42948ab938b94a65f2d10a998926899a5a9273dabc77) (br 53 (k 4 5 0x2c66317294c8c4295e2bc854a646ab) (br 45 (k 4 10 0x652048f056eae93cb49f639574bd2e57a5323) (k 7 15 0x428431e4915c99a22453689bca70be5790a29a5c579a25aa3c998a121646870578f254a24912144894cde5385090a94c8d0e230ccab90957e56a38157a4a7a97cb60ad112e4f876ac98f091535deae93abe15855d5f57214a6462755f1dd671fc8723ca72c69f899ec20294d8c130fc4787e434ce5a10d339d85047b23d2d4057266aad0a27cee63)))))))
(br 86 (br 99 (k 6 11 0x2df570fd432869f5fca1c3c435b2b0a72286d954d23928ee43d0a18d23ab8a987e8798e767b0d921490a853b25284c953e53a1ed3) (k 7 15 0x242974cc7f2130f06323d2f24d2e39927a587308c3312e9387a6625c9d1fd3b24d334f89791e4fa5d3343d56b914f4b93e99a1ec50fe87b443dabe3b95b3747e55e9e879471bcabd3d2e0c69598a2f63b17a5e5e0f69794ad14f8932154ed3)) (br 146 (br 71 (k 4 8 0x1dc5318d5348c8a9ba2ae56b915e96ad49b) (k 7 15 0x12752e5e3f8938793e57a5c63c8cdd08324cd3314c74b86ca1a9731eee0b92acd34b98e651dd3dad8b931e2a31e468526c34c83454ddb092f334d3959367115e26a49a5d8951cd9a692d33539b48579b35951d3524eb66ea4631463c843b98b09364174734e523328a648c6395ae50a7b)) (k 7 15 0x734ccaf43c1ec935793ed108948d3320d5e4fad4559262bcd91fcb534c364e6319a6c73d866abcb534c3d9a6c7448a3ab76f63caf53c8f4b8127135ac8f5cc75351a72d4a45c92a9ec16d24dd5713eaf25cc791849e4c3696a6c9cc432464f1274b126539b25a99b3310699c3c21e7348d3324d725aabc24d5ed104bae529909bad3978c74cd23117a5a1e99cbe8699))))))
(br 85
(br 99
(br 111 (k 5 8 0xa790a852923292a1ea3a4f010d6508639d8892865ad11235092743d9709) (br 131 (k 5 10 0x9099a4aa0a2b29194b21af87e5793ea11234cd5e4cd3e4e54150c9f4eebed1) (br 86 (k 6 10 0x29ab2a826ea646c94ea54a4235b2366128c9a29f1024a4a5414de252829bc5f6f15b454e614ea523535a1a670f) (k 7 15 0xc6a55367237450a929d90a6cce6be1430fc7b448ae3093b395797f2467b50d3e87a643ca4266833438b1d5d7b4cc733783318c6f29c870f9371f8cd13252a0a8ba52225439b9bede55d372792324689d5d5f45d37579094643592ad94f825c861991539d0c8acce1ecb16a6288795ea52d4c58082bd4b21425420a139a5487415136c829a86338f74d56da2fd))))
(br 98
(br 135
(k 5 9 0x614bd326589ea651d7e95a9729a429fa56a2515)
(br 87 (k 5 8 0x2a444d0248501948a18e91acb181556426891b0708925e5244e3afd) (br 75 (k 5 10 0x9348d8344c91a27572af7b25e27b068988154d4344eaf6f53c9f2af63) (br 57 (br 177 (k 3 5 0x7e95a65c9d4f) (br 69 (k 4 6 0x1ba8adcc8344c6ea2a27e0f33) (br 183 (k 4 8 0xcb6ea2a83dcc8344c27a5e264ad4553f33) (br 189 (k 4 4 0x41d4f4bc7e8fd97a0e9f) (k 6 15 0x4bcfd6ea468aa0f7328fc36cc9313f134ac278be41d3e24683d9c631fa56a0e9f97ccc26649a476763d2b97891a2645507b9ab72715b9393d3f9313f87))))) (k 5 9 0x1bd356ea2a83ccc2fab63da2a8ba0d130fd89906224dd4544fc1e664cec64cc2f13d4f4beae8b)))))
(br 102
(k 6 11 0x25d0f272af09957c9429d194050a9694225723454972955edf09568952508855cc1c19482ae4a18c84ea8449ae6422549d2a4a18486ea4741152a541602cb133142df43d3237e0a29d4aad)
(br 104
(k 6 12 0x22ca943c4587e48b7c27c8f19c8b43d0196a7622c7343cee6cad4978f68a8734e48f1ee0e13544a651d4148f1ed077e8891d46b2052f6f84494adf20a4ac1c83bf56aaf)
(br 77 (k 0 0 0x0) (br 90 (k 6 11 0x2944e53292889255be10282a25fa83abc174a5908ea289026924a56b640a6cce5e4f3992e49cb1d4da30ec84a02d19dd7b45d5e113012a5196f9434ce1ecb) (br 87 (k 7 15 0x992248d244952529ca1241d239792380a262452aa9113255b2a11064cd93a988354c23bda2ea503f50335504751967eca415c76423f46ca52950972044c90a95448ae6c8ea4f0811d4d9909741bf2155cfd1c9526bac81ad323aa529aa667320c4291e83a4c55e5723978cb4940de89586b2c792691a6497a6f35475198988aa46cb4bc4492efd08f49a92a08ea8cc1e0ab9) (br 92 (br 111 (k 6 11 0x4b41a52f3b089524d28b2441aca7408633f4954c818cfd23c84a94663a29c8752a144a90e488e63c9521ad2ecb14ea1) (k 7 15 0x21450c4c8324c50c6348eae0a3a268649d5d13b789322c2b09949dee5e24d5348e9e4f865a9f57b1a5c1976344e9a6ea2a4bc9f83a467329e9793e0f24aa3c40ab40cd2642a65162544715c8712a3ca3c8622cdd4549f330ad2544bcbd211c839ab49715865a4b214bcaa4bd530f)) (br 111 (k 5 10 0x4a52123a9489e3cace9792aa909184942ad0c650952a5) (br 75 (k 4 8 0x326a994d7b10c931cc1cca5a19270f) (k 6 15 0x8997c8f029dbb2f0fd4f45507b9b6625edd4562613c27cbe667358d5728699895548a9399434cd152a49f0f)))))))))))
(br 92 (k 7 13 0x5ec24d2e65e4c23d4f4b90c23c9f4b96c65d8c50d13378be55c8347ac64f94e8b14f3791e9788354c50a4d134f94e44e4f4b07f204d26c90a1fc5f23c1111f4114423cb2710fed14989723d962148153b4c428d92151605f3dd8cc63599623256a1a8f27ccb898fd0fe4bc1ccb6989f63e46c7) (br 96 (k 7 13 0xcb26d6310c8b09b458562d8874b15a3d9962528094f0d23d0616c6b32c8327e264ae460b70d23d26af0af35926538fe1bc6c98d1e40a5c80a724c9215043f94f398692d4eccb94902df19622c9b32d7b1424d99763318d913e9b918479be4b27c37d16631ae26c7) (br 86 (k 2 3 0xa14a4d1) (k 6 15 0x20224f1320d2312ad926447a8596499a643537688d320f2363abc9b04b98e57b2e028c9b2699a2b5)))))))))))
  · exact (br 128
(br 76
(br 107 (k 7 15 0x2c4589726091a2e4c19da14b504fad6766091e619dc2e4bb9f9123789d0f53d1f50d52871a6a46cb06551923295764fca548d6a609623f573031822e4c17e8c13e91aa10b0cd67e36912919822251b3069a829279e94d48cbba09354fd2330505506f24fcc18c972bd) (br 99 (k 6 14 0x36d4328c8290e4a9632728a4fcc19ca9a17a6c8a550cfe6a27eb793ab59fb3d535570fe4793f39918d92f66e1239a9a739305058fc4ca2ada89a9e349fa8a9156c97ac3) (br 79 (k 6 10 0x4b946b9384515364357225dc2bb23e455022a29cd345f1729727a93c566a49d3b44e46c3089aecb12f4b59f986a6a2ad3) (br 83 (k 6 15 0x23e82b0cdb0bd0ee6c997456194b2b50f21ed32acb12f4cb9d8a2aec5f1ee274d1a655942869965e91325d773f1b65097221c954fd76a50a5a1f3b2948f619765e9625c8d32c64f150a541586c1) (k 6 12 0x32cab36cb10ad7091f40d7222d4a49c52942e120ab9658cb519561461bd6282ae491385a6274cb1c4830a3275a28923c518bb1fd4743a0ab9618c16da5c9b)))))
(br 140
(br 96
(k 6 10 0x28abeb34fd2f493a3e97a8a928cd9c98f414719ee8489a762849f294e22293d685055971e51482aca46ce525b195152d4511b391727e97b65dc9448f9729c9270cd939c67b89)
(br 145
(k 7 13 0xbb15589b1c5a64a415559e95f9aa833f2aa9aaa6335134ed6d9cd5c334b99fd4428d4151d39618bf36e7628cdb6b9c26695153d3b9ec0c9d9394fd3d4ee26fd13953d3b4fd43aaaea4ed4f50d75b2a822faaaada5ea829d27eafeec9f96c2f58e4be3e7a5d6a327)
(br 159
(k 7 15 0x3da4e8798c8fa767344d032c62d93a16c9d36aeaa312e518a3538a35f8e144ccd5e9135a98f5cb2c43ca340d7eab15a12edb8db47147975fa1e334cb2d4ad538ad2f4cb4fb4c49d938999ac714ab989b2accd2fe762d4ab2e59628cd126ccb334bf819254bd355eb5cc792564ccdb5a6a52aec638d75f9135e8ad388f2409b229cd72fd72db)
(br 173
(br 154 (k 4 6 0x17f6344c9f206ab8bf44d8e5dd154b) (br 143 (k 0 0 0x0) (br 151 (k 3 4 0x49d4b36c5b9b70f) (br 147 (k 5 15 0x5156b55d65585255555114a42ac2a8d3d4b18689a07474eda558ca2a1f43) (k 3 5 0xa2b34c32969eb853b)))))
(br 180 (br 82 (k 5 11 0x6145398f455b5754f6fa5b555ca8bcbf55528b3db2ce427745216cb2b) (br 61 (k 4 10 0x7e93a5699a4badb392733d4ec9d9c32b) (br 54 (k 3 7 0x139545454ed714bd25) (k 7 15 0x952d5fa56a7a668fd2b4cdb193b3921f2f28b250ab619a127692d14835c8a15159a296428df3970a5c3f49d3356d9c8899ea764ecd79290f9790c58c9d0aeba9066da5e72514cd35e4a43e5e510575d48336c7e93a9e99a899c94592a5e5f)))) (br 187 (br 68 (k 5 11 0x8fdf46f23e53cd4db28695a7697ae2b0945aaa6a81a3ea5) (k 6 15 0xb91b253ade8fa046f23e53a1f3536c4d52f28ac1c9db125f81184d6604793853a36cc76c881cd52f49cae3672e35ede49cc753a3ea5)) (br 158 (k 4 6 0x1575d56b2df394ec93a732f) (k 6 15 0x47e8a5546ca74509c2cd9ca5f7d27297e557119a97d05612e2b0a5f9d5d4586836d1b2282a3b1eb189ad6ce6daced94aba4ea2aa6a5a3e95a7697ae2fd))))))))
(br 108
(br 99 (k 5 8 0x685350c691d0469a46a1c9c9aa62a7a4ea527282a1aa293f9a9274d6631312a6d94689a0ac3) (br 95 (br 97 (k 6 12 0x12e4c53e91a74952e47f12e25c814e97a5c9225a5fa89a9c3fa3681aac9aa4634c7f384fdd08bdbaa8c263353848d49d2e4f946b5) (br 112 (k 6 11 0x2848b2ec4c4f6659767316b46c7b9fad251e62d32faa3aeaafd4c98a731313f46cb53d9165dc8c2464c743632b93e226574ecb61d4bd27eeaa3) (k 7 13 0x69535a15048f48c26287177632d640e4ce628f311773f455a625cc181a4727087b6889305239ea8a26b454fd39988ad28cd2247354150d5153148c4c18d5abe8baaea9a5e94d21aa6d7cfe1fea22d4a10aea6a8da61576306339a26819a68793945435fab9))) (br 79 (k 5 10 0x12752d1b0e1208a64d512b90a370a4e384fd49d72146a52e58653956cb18614c82a257265aecd3) (k 7 14 0x30c21d3149d765596a6d8ad28cab24ebb2d5964a98230cb51872f41415d8641a8c82aac70872a69facb05720d46d35c8b936cc12d542971315c931306264c4977093d25489d9c8b529693051511f4ba9a8aa04a5a3e7ea27474d41767a4aa26a561851ab42354ab510eab30d9611232a56b9274cb2b498ad44ba628ab0da6294448ca95ae4ab2b4cb2f5b6a7))))
(br 92
(br 109
(k 6 13 0x8194d434fe878a2a068aa6c95284ad69afd430c38793b33545819a6b726a28d6e40cfed710a3f9165097aa7)
(br 175
(br 101 (k 4 6 0x9121eab2b475057225169f15abb) (k 7 15 0x5057e6b96e699fc0f429385415f9a66b9b4fd15b5f96e24652afd76699af030da7e8bf34d1543cd7819a469976226bf43e062fcb734d5c46d035f96e619a6bd11b2364daae45a4e7f40d7e5b88b29c9b2dda6a109f29d765b9152dda71f))
(br 65
(k 6 15 0x4fc0c85284bd09f28c51a1dc2318a37eb2cb78feab142a720665add2b26c3f9155b90e878b7214a153b4c34d7a89b0c32c8730d2e2154ebb)
(br 54
(br 101 (k 6 10 0x1762ecc618cbd44cd466b1e25d0f27086a94894b8895690a51b849aad2aaaa24e69aa2a1afd1464396ad3) (br 105 (k 5 12 0x1ec8195d6f1773f13651c7c5f19c5e90a6f1fc215364a9225a9468743ca7) (br 93 (k 5 11 0x3d0a453d046513f9aaa2709fb1f052afd8328d674beda24ebf569fa2fd9b03) (br 107 (k 4 6 0x2ca850a3b69fa66c0cbd) (k 6 15 0x448fe970439169b244972950a23666a6c8b818ad5e839cfd038f8bd1c2752247f0fd8fa765ed3546bf17928d37818a35ea7c3f5134297aa71034297aab)))))
(br 197
(br 32 (k 6 11 0x2dcd716e5d9a71f0d32ed5a269fa66c0c398874d91e34d4e5596e6b9768514a4f9763ab2c9aa0a9295734e82bd) (k 7 12 0x34ccb16e589a76f17e4f96e559975b1a71f17e3791e6b93ebb16744d2f3353781a3e35d0a7f0bf44d532ecb734d0aa710343d7e40d2365853a5c671cc7f43d8619b0332d7619c6f2ec5f9fc8b0ba8743ca76995cb7a3ead96226cab27cb735cfe23cd727d761a6855389b30ccb2ec5d90e3fa1e53b4cae15))
(br 43 (br 230 (br 208 (k 6 15 0x2f69aa8d3639a06878fe7e90f70afc8197ad70cd81aec70a4e49d0d7eb2c2052eb7a7e2f8ce379163f8bf13c5f1fd0e8794ed3) (k 6 13 0x2f5030633f4e1518a3398fe87a06bf17ac3206879c27ea4ecb2ec3d86f4fd2e5d9163f90e8794ed3)) (br 208 (br 105 (k 4 10 0x7b27e972ec671bc8b1fc5f8fe8743ca7) (k 6 15 0xbd09aa6cfd38546398b1a26873fa1e3f606bf17a8798693a9cab142336065eb5c7e8cd81aec515c293927435facb)) (br 105 (k 5 12 0x1eca3ade9fa5c67122939bcbb22c7f17e8743ca7) (k 6 15 0x15685284bd40c17b6318ce13f45e9fb4d5185ea8ce621d1f55cfe878ab81afc8fa065eb0ca6903708c648d0d7ea4ecb12e6094a65a06bb)))) (k 6 9 0x1393f4519a75716e268ba272d32dd9a4e5457ec7c34cb756ada7e91566c0c48d15294d63a94d44b2c92a2a82a82bd)))))))
(br 68
(br 156
(br 107 (k 6 12 0xcd5754d3f428d7e4188d27d825a956588db24f5fb9a84a5a7e93ceca29899ea9a7ec0c3f56a6693acb) (br 99 (k 5 10 0x1311faa52a2cd0814d8fa2ad4a66906a116256860c4d27294cd509a4348fa5289b66a14939a6cb) (k 7 15 0x4bcb1254ab3041a45589a8a21abfa4a9b989632764e2eca35295128ad349d9a34d1b49d86bf156609866d8c327645a4e7b4bc6693652a8d1b5f9fc658b58f942588abb3232a2b0346c3d996d35fa1c6191349c87146cd24ec32957e8f069a769390e9b5f9766d8fa65869a4eb13044690ebf10e42aeccb668691a71f1a30332d86972622ed362ed4a3e8cb47d869f)))
(br 204 (k 6 11 0x48c48cdb49702de99b3d20b15115c0923352e25d67a828cea6a9ec9eaa49ea28da2b311139e93b21aaa9c2aec3d1b98a8a4ee4b69) (br 212 (k 7 13 0x1746f2064e95a473d4354d24e9dc942d46548850e0551348a336cfb3516abaaa24d5435464e8da2b3114555d034ed362773149489a774d24b6322a9da193b44ccaa0b316986bae36b204caaca5091e82b6d23a893d545457e827cbf8d9fb3d54505435c369) (br 220 (k 7 13 0x56d23939818da573d256b08654167b1513d70a4e9dc945d45ae05bd4888ae04d25d4db3ecd4aaa9a27acaacaaaa6b3fa8a4e8d9658acc4384c33352b44c65d1491cee7a50d512cb3d4151b0db65d166214ac7cc62a55c70a861a25f314ee4b69) (br 180 (k 7 15 0xd350a065e94543e5e4be761872f8d870cfd513f51b91a573d2be5ceea87a5ea1975556c6ae943ab8cd4149fb5b3da893d5555d8d963274cba2cc4988a9cc712a6a762bb314f6861866dcc54d6993b4acd6a7b31a8c548aa9a3850a1a7315454d44ce150c3432d7da299519771988db50e7725) (br 152 (br 138 (k 3 5 0x5e91b9119505) (k 6 15 0xb78ca6596b755549e850d953543465414b5baaaa92cfc4f50dc0a1f57286b7a1a87aa7512caafaaa4f56515a5ae44b2c145eb5b5535b35ba8d6a1b5fa8c9cb5955919031b)) (k 7 13 0x8128f3f2d6c5902afd6c38b064e1425aafb814ee4695cf466a560af3f46dc231ebeaef5f6858b938bf9dc945f46523525939ae4f565545719dc5454430eaa329425ae0489987bd4897513a468b150e04d22278b684c0dd489b6cfb35)))))))
(br 156
(br 96
(br 52 (k 3 4 0x9b16e3aa8450a76d7) (br 60 (k 4 7 0x10d534612bea1a4e510755b93693b4ba119ab1) (br 20 (k 3 4 0x11a508e589) (k 6 15 0x1d2fa5a8caacabeb349d90b0d2a34d206bb18772390cd5b903214a14d8a140e4fa109ecc43a91a36d42cd1ce244d94a66ac4818b58f82430ccd5babea893640e4e19))))
(br 104
(k 6 12 0x7f2b4b531cbb1d45a984b10ad4f6461d67e5b545a6a2a79145384f22914a5896a55996295865d98e5b9643d8da30cd74f4e191945a6a2a49)
(br 112
(k 7 15 0x50d2f4dc2d502508c22847d254f21e452146bf29cb2a520a32d1f248d71ae5b8be49508c223e3092452142cd57450cf4b23435d4f4d3314d407f3d9cd1354d2746cd328d7e2c4a76b8a55d9973f19627b034eccb6b8284fe6b8bd7f23)
(br 88
(k 6 12 0xdb34ca1850a3ebf2d4bb4dcc45da6291891a06bf2ed4b270b549c8b52d035f9a65d91f21ca563c4c47cb74d91e638d331d421fd2f53b344f56d57428d3693b345ba75425355d81a76d7)
(br 60 (k 6 14 0x2be6dafc52b1c699962958ead1ae93adcb50bf34a8a4a85f89a4aa759a1769b1ac77276d732c830d4869fa95528a5508a7b0d1349ca514b453355a142a55156a81) (br 52 (k 6 10 0x5fa74950521462c92abf46ad21ea943291a5bab40feab63996699ae2942f92e5295c6694b5f2464b9ae52b6d7e27693a6ca535d6ea1) (br 44 (br 48 (k 3 4 0x8d5296a81) (br 80 (br 90 (k 0 0 0x0) (k 5 15 0x19aa2853b354f5152735ebe1ac2a28a7b1d6ea35db6bf294831aea294a66996ab1369194ab7)) (k 4 7 0xa70b722d7653a943b8cd2950a26a744e94eb5))) (br 48 (k 4 6 0x1f46b86b2554a390734107281) (k 7 15 0x28a3ea54268faa519aad2d41b6528aabaafcb52dcfe05516cfebf2d4ae538eaa10cd135032152a2ecbf20ca70be8d5295a5a90414e411f495528a5668cd5685b5a82957e9b9565b96a7f1ac75509442144d0d47d4e8bb29d2a1b55a5a8428fa2a99b3f17e5b96a334d7288bf2acb52dcbf310bf1f4ad2dcfe668d72326266c554249)))))))))
(br 83
(k 0 0 0x0)
(br 60
(br 204 (k 5 9 0x2b7254ad3526aa526b233051511b9ea0a86aaa4ae8a8aa4b69) (br 212 (k 6 12 0x50469a82b0c555d256c29834521e8a850a968b3526a51515a0c9421b2f4dd2b48e828293b4ae2a302bba27374ac91cee7a40ccb4ed2ba286ba8b035cd3b32e4b69) (br 220 (k 6 13 0x1952774d385611ae636c69dd048da56284e1929834541492c349d9aeb189dd364ab0c544fe8a52e76899c33512f4ad239eac24ed13a691baaa0a4dd2ba2a1a4ed615062a35ccb514c34ee4b69) (br 228 (k 6 11 0x38492a9aba9fb41283454150d4549d90647891659a256cd47093d48d1528b258192b496e648d154959624741554a5cf5154967769) (br 180 (br 146 (k 4 6 0x50996cd197452065ba8665b5d3b) (br 138 (k 3 3 0x4ad3b27741) (k 6 15 0xcd12bb6acafd2466066e95a76d692f4dd3b48e82b8cf5612e24ee835d25eb3a9646d234ad3b9ed349ba775541440c2ee07414ee6e95d14b88cb35e82aaa9b0d))) (k 7 12 0x196d74ece124a4dd2335e9a4ed4b43f1a48d3f4dcd77ed047091a5c6aa143254dd2b4ee834506d1ee26619c213b6d2849fab5555293f91cd460a470528265a7692c3435d3ba6850b3491296824ee6b15))))))
(k 7 14 0xa8a76709fab59454fe5e8d8c71c33f1c31b918e195cf4508ea9d93d5756f4de1e5d93d43ea25956d5753d8d9055968b310b75454d5090a658eb0d26eae93746e7a9592b9d8c335c9132ca198c54284b158d9abb9361565baf4a132daea29439d8db4bdb95c66325)))))))))
(br 140
(br 108
(br 97 (br 95 (k 6 14 0x15140d4716940ae227473b0851208e2309c28915f44b16ba9b75b146479565a9ec96a72a3a6a5f5474d4ae5a57d4d5471589fc5aea2d4bd23db6971b62d4b95166b3127e81a4f23) (k 7 14 0x559069f1513f50d4b482414ae41a5ca5a0a8990544c51e4e709355952f89a6241d091a1c2893044491a8127ea0982c94c498cd4a5af8384bb3d21d13415063f5394bc60b249e91228a6260a9535ba83f83e17cfc415399f97c4f0ff5f10a4b946a5a3c93a972f2971f6da9c4bd4b5ecbda86a3a3f3f40d274b8978786d94a971cd0f28d4ecb)) (br 112 (br 101 (k 5 9 0xa12349f28c40d164ea46518a54bab427ca3568a396a1ab914abb) (k 7 15 0x41cad10e51ae4bd12ea5a4e878baa0ea12f4b92b4b529da634d2335883b4ce652d2d43d1652d396952d51afc86820c9f5ea248d25c378c64fb04b511a96a954e29451a5d5a23c9728c8d2d443ab57ebb)) (br 137 (k 7 15 0xdebb25ed336c30523a2ada988bb28cfa29ca12aca32a8732f8d23f55b5942f1c572bf0b95f9a629db67f27e3fa5e2246d1a67b1769acc57e8707321d7e0e2b4d8531305766da3c3e965515354b6621b45f1a67e9193114447a8453b1636a054a29582c7) (br 92 (k 7 15 0x14b49c7343c87a2c2b57e4aa9697a4e2b68a98aec22cc649ce658d435d906a70bf29ec62fc7f29ebe4190ea307e85ecfacf63114875fa0a97aac2552f4152e21d4687841cf63192aad28d7e49c8741d312954ed317e434ad24efd34d0e4b5454d4bf4bd0538945494fd4348acb0a12248f2b456a557e5194b2974549d4edb) (k 6 13 0x15b0bf81cfd315cc9896b5cd4b4f54f58e7ed314e6384e8ba46a5b31448bb3e91e2ecc92052a2552f20d82069b6d4ec727a3ead463b05424f431cc33118f6108725d96a12ed5aa5)))))
(br 143
(br 93
(k 7 13 0xa320e9b17252a5c5d54bb19464da9c5393268b1cb6b461dafe23d726590614a732c651a6d4e6f0a348ccb40d724c54a34d0370a7c29d8232d9268952b720e41897cc55ba993f56c52856bfa0e5bd8cc613d5063a66c1ca58191d334a551a1c98ada2dd2a4189fac73128a8ea62b1a7ec125c5ba954e2dca556838afeadb1ea3b053f4c523688a548c82a5d72c3)
(br 83
(br 99 (k 5 7 0x2c6c3474cd19b3123a6494b2fd4ac10db5299aa1) (k 7 15 0x2e69db0c6199664d5b5ac98dce7ea354c51aa77b5bc618c35196e41d8c51aae6714623ca361af665ade7327e192c32dd834b1361ed2f398b9518a9a57570b6a308f66ace5f9476331e52d2d8630ca365a5c4c9fa294fdbb93d2a7452c26dcb66219a54d7b58eae3f0ac5c942a332e7e67d731772dea6aba8f4558d4b1732d3f60ed3))
(br 78 (k 6 11 0x25c9f0a92d4993452ec328c819863f946b716e5193ed30cd50932255a2c714a4d9424484ab0c9b32d92bf) (br 58 (k 5 9 0x9f0b95fa8cc336cd317e5193e30ca128d6f20d6e6d9a67f) (br 53 (k 4 7 0x5f92e83b4cdb14264b1c51986699b62858e89) (br 48 (k 5 7 0xc336cc734c638c72856e31cc35f8c76d8b731cbf27da67f) (br 43 (k 6 13 0x4fd0313f5c95ac30c95f90ea327c61906c736c5f972d30b94b95a40c3057250a8d7e40d4b1cca3658c309b2b4a528d7265942bf27da66d8c93058e89) (br 38 (k 6 10 0x4bb2c9b1eca312e4fb0cd336c60b1c61864afc875193e28d6f20d6e4f5052fccd638b731ca36d84aa84c931e64ae5a67f) (br 33 (k 6 12 0x28cd31a663d44619424d97e5caca3918f5e4c921d2ad187626ca12fada41cf428d7e50a0e659a66d8a132d8e89) (k 7 14 0xa3262d31865193e5b98e6d9a75131e4399227ed1c88954ef46254d11d8be264a93245b9465a8ec5fb69073d03ea5cbd5c95a40c2be36a559218cc927c7b5c942a35f85c99a61a5c7328d9625c9f699b6106a1324c163a2425c776189b5f9b6284cb6389b2b4a125e9f28c68942b734cdb0e22dc9b2b4a33252abf0db38ac664ae4fe39))))))))))
(br 93
(br 158
(k 7 14 0x135989450729452903b89071bd23a8a82992ce928a95952db88811bd23a89355c66289272ad865a069697a891467e334b54b4bd98893a72cb40c9ca5f2d528cb504bd91b8424f5b4c52e9aa7e91b4481889d5d2d40cbd0b6249fa19c78a744d25bc889d5c89cb47ec0cbd38b046094a6396e839072dcd268996c9)
(br 163
(br 129 (k 4 5 0x4d45bb3491c149ca4637d9c9aab713) (br 150 (k 5 8 0x51931295a6bf182225c25cb34b19869fab74b59cb39312a5a65b95707) (k 7 14 0x4e4fd41d3511e9f8a521d7e44d4b3f489cfc3054e689bc44cae3790ebf4292744d5312c872dc7e2fd4b3f5074fc0dd4691a2669986772688f5fd3f2fcad30cb6345071a254a0e7734d5c5f87e2fc3f67c96b7a9e34ca39f8972952352ca594689a473f3f4de5b8b921d3ecb2627098249531335059f93fab8c14fea24fd2b41e9648d312a4c1939fabd)))
(br 178 (k 6 13 0x89aeb4f52d5355543113a2ac6aaa872748ca5a474125b310abcb531a7a96a1a82a9cbc91a629393148d864bca5d8c98a1c98e3d7d1bc51c8d7351) (br 183 (k 4 8 0xa9cb4cb55d030cd28d2f968ad2a57a65a0751) (br 188 (k 4 6 0x13548d311832d19a819965ea5b51) (br 193 (k 6 10 0x31a53d123acb45393ebd087969fac5b2ca7a5aa9a8303272a29fa20e98a046f2de5a3057a41d3148ccd35d9649d2d4e60751) (br 198 (k 5 8 0x4fd2f26aa0c0c8524e97a8691b2cbd2d65bcb493923659233057a49d2381a5b51) (k 7 15 0x4b4a5a6a7ea0696b925ea243457e4f89f8197a9d136b097d3f5414750a25ea5ae491b5c9196ecd659394752549e0627e91a6497946c15e96b25e812dd535f57196d4453c89cfd4b49cfd32eae21702c79355060644d2f52ca59d65a5e89b3347ea14691a6a9a46cb1279fa730315298af4a2a6266cb6a3a124e48d07a89275460658d4b2967522498ae351968cb2b444a46988a360d457b97))))))))
(br 83
(br 168
(k 7 12 0x50cc31579693b95a876914354c7334d4236d5260993310cb6994b61939a9cfc4fda6a1c1c5c67e83a6230c9b35c21e3a6ba8502684815c466a8512186974fd074c861e3c639c57960883cec8e99aa132d933d)
(br 173
(k 6 11 0x16316e6d98ea324e7eafe60d4bab9674e96ec350cc7abe49d866dc4d531136ce7e878a12a4e14e95752c8b28d0f4386d96ea121f3b32d933d)
(br 178
(k 6 13 0x1c3395052b152509c36934ab4a7296a1f31186c141c44cd79886db1cab2a6bf2dd4a4b93952d2770a0e30cab31cbd41d3221eb8a833125d525e50f1c470e3c61c9d833d)
(br 183
(k 6 15 0xdb44c32e4a9ca7696cfc5e4e19ca56aaa5b692c6a98e651627311465596ec11a707051625ad4157d705b12beb3dc542a0971285414c8cb2dcd77098232d933d)
(br 188 (k 7 14 0xbba76a0a1e9fd5d6d5c56b59d5527e87d4c879faa5d7c1965e943254ec5099a70ce450cb67e58c9fd5c9ec3d454b6621a64ba041c9ae898db40a8450a649cabe8e932e1b493921b314ac668c3a2b0298cb53b608d350e0f47) (br 193 (k 6 11 0x4eccb28440972b8889a254225dc22754b692c65854387a4e96cc4335676198d2254689b05071454b4fdab92f27da61bd8f23d5fa5850da49d9aec128aaacc61e2d6bbd5d715b56757e4f3d) (br 198 (k 5 12 0x52d5f9fad2e141ca93245a59696dc54125a64b04968abcd49d997254b67e4952b2c72d60a0f47) (br 203 (k 6 11 0x11330c5e93f5a5964c67696a0e89146b1aa6a1a26619a6839d457e7e3693b9894a83a7452d7baaa8eb8ada52ed6b393f4bea65cebf3d) (br 208 (br 158 (k 6 15 0x2e6a5b0d0f2acb72fca590fa9abe1a63da26b3946bf2acc72deaea10b75095249d828512730ca344eae516d244d73af8989c3735aeaa2d4c7a9b2c989829fad2b5a0ebd296b8ad2aaaa72d) (k 6 12 0xc317351aa669a26c78d344eaea114b64505aba14495394d67e5cd7b54e6283ad2cb0c161ac6a9a26519315a4eabd33e5a722518aacfcc1a59b72d)) (br 158 (k 7 14 0x16941cb8cc4515279f8a5abea9dc54a2952e8397349c8ea0a9aaeb575155398a84bba6283d04658c332cad2f50231cab21d42a0a649ca5a4b6962fcb52852d2f67e4c64ee10c3c795628d275b98f6397e30cb72fce2c11865b9a659d5f55d4241d319d8a541d96c9) (k 6 11 0x474fd505254b4555719f9394b54560887a1c96d8d8fb492d4e51d41553988d336d4383a2417189a0a992275f1b67e4e4a92852bb49134146d2731d98a0e9d)))))))))))
(br 112 (k 5 9 0x17a56b5ccd2555b13e5194acb12ec31455a596519366ba86b7) (k 7 15 0x51d863d96e8391e4fb2c9b35c247134d9063d88e99abf5184dc8c8911291afd07558bf31ca92b4bd1d47b698cd21d965b93148c5bb2c83247252a6a5c4daea11315053b5f887cc53f48d072dca934d422950765b2420551505965055a990954d8974ed03618bf27cb55593149c98c747344c87658a132d8e2850320daed1))))))
(br 152
(br 138
(br 108 (k 6 12 0x1f4c92ecc1244c32e4529525e9432a52734cbd569825cb6c488db5c8a55d4c92ad42b114736c50cd5722834354ca3488c961afc4887d2854a4d586244bb1f52730e833d) (br 100 (br 101 (k 4 8 0x5fa9527112911273191a5496e86b0cb9) (k 7 14 0x28c8330c9b21a31ce2448714957f3b27641a6ed114e8796e18255a2676479a24d2e431cb79d9726917e4f5a24155d5ca146196e419b6338b1aae6364c8326ea330d760a54da24712fcd1638a727cb72e5a71f2be438ae2da92972bf4d93e09192972bf21d465390617e1d5b5514d4391549b49ca955863ac68da4e58a6cb95b8b9c749b01d43562a52e453b35a6a1)) (br 92 (k 7 15 0x7f35cd332c892ec142b704e95a5ca769851cb51f5dac450a6a2844a0b734e5a86a148ea84bd5885eda4a14b75a1475727f1b17a65d0d39c8afc47c8b3f9468794e2857e5596e2f5ae1a71f5d8bb2dca165b3423d0f1a4bf968a72257a8f88950596db036c9a34cb51f4eca11a7693f86d8ff435cd5320cc3ab96b1a7472dcdb519415a52305) (k 7 15 0xe2569a2b105e90b690d19d9944d9a693cb463ed30558a242fd121136968a4419a5ea2562a11137925a328a89a65bcb4b48d396a0b3b25ac8c7c691a285588bf18e6989b274d75bac543390bd6b94e224a0a5a50cf5052c5a2a92342fd1a51da949e5a50851b5c82b0c4d9128fb6d521b72d234c32947d47496a76ab942cd4f672c1))))
(br 142
(br 141 (k 5 8 0x2f4a98a9142c95a6ae54d4f55cd3b98a76597b3d) (br 135 (k 5 10 0xb92a45cad26495231cd32a68e172d331cd135ede17e63d46b6b11629d0a9588548ee65b254f3d) (br 156 (k 7 13 0xa31aeb11af6f0a14ed2d2dd62c714a4ed2d0ded793e55ebe4b53ba7d1c4a972a7aa36f58b4c31cd158a74a8b5ecfabe97a9eb78a7dad5317e68d1e5a38596bb226146bf2dec65acb718c9b2eb6330d135d8a1254b92a4e1325a618258d7d6d544b734d8f1f1a65b497e1cbcaa2ccb6ab0adb5f22769ab85f8a12154ed3b99472265ad5d4f8f8d331d973d) (k 6 13 0x2c4c7012e5bd469e5fae45958952d31820a355d625f99b5156ca55c833572609a351624e144952bb14658853ae4e1698a3294a95d85ddece14498f1f))))
(br 134
(br 108 (br 166 (k 5 9 0xbf30542469276495b5be36910bf649b691b0c5f9b69796ab9) (k 7 15 0x2a6a7dac96d1d230b5cfd2b48d3b53d53bc92336eb628654ce50f4b4c2c9e8f954f4a19a6708a7ab73d3329ed1e4e54d4796a37710b5afccb2edc21a66f5ca262ecb944c720a396b4ab4ae5132e863a852dd09864f57544e8e43db644e4765)) (k 7 14 0x2a539142b932493a7e879466385bce50f4fd424fe7653d539692d1366b99b3908996de420f2d497122869ab92a6a213f5cb5254d46ca326b6b10bf1a65b952a114a83b2d3b64979708ab9571a50ab9a5b391aea9588d31a61c2a75fa848515389ab72d4ed133d2ca49e8e2e6a28da72304e134483aae5a946a906d7095268da42d552b4964549a3392a289ae65a2a4712a2adae49eb2596bb))
(br 146 (br 143 (k 7 12 0xeab9274c9604d90c99a9b24695269d74609923a85aae4c9d08bb2a53a6cd145b54d5757e19260d14b92a59a6da5f511c20cb30d2f574fc6db4cbb5c8b13854154889b84a95055d535b32d0d9b6b7a969575155fb8896dc742c4983708afa8b893059b39) (br 108 (k 6 14 0xa8ab6bcdac96d1d2306ddb4ca122ad50ad2ce93a5e95b514a8de5699696d64e545a5819fa8ea885ed464e8dcd46d8fa5e93a26b6d568db96d042e5b6b7a5f4d) (br 93 (k 5 13 0x15106b972b1b799a9f8b95fa272d56c9c9525ce0456d7254992cb2d2bd) (k 6 15 0x3849db2450ae49697235d5254d5f334cfb5a9daaeafa6f6d5867264849d9a56a84c4b42a6cb4bcad254af6a227347324d72acb731edeb10a2c4e8f5b09cad2a156cbd4ed629d)))) (br 143 (k 6 11 0x193452dc5d96e61d8c29cb75c95258992d31a625cd328ebb5c89734d5264d5cc71766998e64d445c986699b65498ea38d320e4faa5933f) (k 7 15 0x65a76c927a9698230512489423055234d7234d3f2853b32d921969db24b9ad9795a4a91429d996c9a8a9cd10b99385cd1cc99f8b5d45650bf27e5a9fa4f47325a6558d328d6e4fc5cc9dae19b393258eb10bf64b32bc952b4a7e336722e45ccfc5cce50a24e69a24e115aa9151b48b25496ed12e65a1124eb85274e4a9324b96597abb))))))
(br 156
(br 138
(br 108 (k 4 5 0x608d3a7ae53d2c2b68c192a7ac3) (br 96 (k 6 12 0x2ec5458996a06509854f63a345259da8c66a768e96c86a9a66a3a27b2d5cd0347e9f7b0b8c950d66a3a9d8c34f69f5723a9da4ac7) (br 104 (k 6 15 0x40ca58b95b49d32d7e9eb0cc718647ca14f9565b9965b48fae4cb5f8cb63c740fe4d96ea32a49d8187d2e52d6050a3bae6b28b72fd4263b5ca1a1a95a3f3b) (br 92 (br 171 (k 5 10 0x81afca199150d7e619b67f2c3352a481adc8f942a7) (br 81 (br 88 (k 4 6 0x27d6e9ab5c4faec4296d494d2d3) (k 6 15 0x325254d42f74d3341d0d4ad4358520a4b41084a084361141585258faca9d8c2ada869fd0a6b83ec752d2b43adb53b4960635cb734a04538a6a767f40d7e6b996a1)) (k 7 14 0x1351629b2dc534cd5446119aa1bc92d868a79af2d2b6c250426e4551585858e95136ccd6446110ab11aea1586da14d5897e82d3ccd477629d9fc4960642a0aa0b2223b03214cbb096d4956235d4219aa5a84bb2c49369))) (k 4 8 0x284cb53ca530d0d4ec50a764ed416199725)))))
(br 143
(k 7 13 0x284d14f45098e68a7b23276890e14ee7e9711250e142c5511b258db4d15caaa9ed34196e1365424492a5b47d58572a519a709722c4d93864619ab9614e1368b9384c73d8b94483353d9fb84668cd9fae52e32aa0b355d60c94a78aacfdc252955a689fb85133064b2d1a2224952e464cf4d131270e158216ea8b44c134d6d1622eef268ae69b1d)
(br 108
(k 7 15 0x4fe2618eb1529c2a12c2a8a24a6a54508bb5894f1952b2feda3233f10258da6c2b913d5457e4f98e44c691f52728228b0c5e52da5b5a89b8489dbd511862fdc33d9f8c34f6d25753d60c9424660c4cc3142e19e8fd5f44d4b47d53573050a6c9d7258551305864fc49e8eb791abcb06270d)
(br 158
(k 7 11 0xfa86b04d13248e85dbf525475c243525608509faa533592b125a509a2334bb6495a8914215b2d3f67e5285496ea159482aca854b5823054d2af3f1faa532d92a713f5c54d6894d3863a475924fd233860a48e4a9d)
(br 178
(k 3 5 0x1471a25456155576fd)
(br 93
(k 6 12 0x544a92c4e12b4d115a86a4a48d4da8cb4709a25b0a8ae4c15565a6923a869a2851515c952295c268b2c5b551585557e95150d618ea4b03)
(br 78
(k 2 2 0x494d1)
(br 88
(br 183 (k 4 7 0x1612b525a3b4c528d2a899ac7276d7) (br 188 (k 5 13 0x52912a6c75726891d9695a1a66ba46b982a1a3253b4b64b4721ac1) (br 193 (k 4 5 0x4353748cb0aaac123a96a0b69) (br 203 (k 4 7 0x2952310da3cb46396e9797e69ced03) (br 208 (k 3 5 0x96a072543555) (br 213 (k 5 8 0x125555054349191348e8e81afc40daeb721a7eb6c4968ed3) (br 83 (k 3 6 0xa6a84a5142b9384c1) (k 6 15 0x435233054d11d68a6ac886144d50a9489344c14fec296a0a5693b55d2d8685095d9da5b3f48e4b47))))))))
(k 5 10 0x1695c9c282a7e60d845cc34ad13b609925cb0b25)))))))))
(br 160
(br 108 (k 7 14 0x96a9a4ed275695d32979da8a6934ad49f22c2ae47d24e9d95aa14f46994d454c1143659a66dae64e2e67629c649825e9f49d8c1939a654a5454b2c1b6da3e97aa6ae58641c5d9bc52e7e60a0f474d52370c941352d17b6d09b4d5c86d97ab93e896db52a9ec14619766097e4ed2738542bc891983273852afd) (br 100 (k 7 15 0x1279e9726893a5da3ea541c9eb04918a747d3b40ca1609034ed3f83c94207071b63b3505dc754d268ca4ed2723a52922a13367a334d1c288e99adade5855c8c324450b34b992c545daaa9d93b284d19ebf44eca18aa8e659770d) (br 112 (k 7 13 0xd30d12e4ea3087740cbd589032f6f24b5353f6cabb312bcad2495735117e4c8975dcf483b3220f472df122ed3dbc93db485ed1cbb5ca9c4a9a25d93d284b1344bb549325689982a74a28669725fa973f92869c965a51e0b1f) (k 7 15 0x1331524a86932bb12a50a9c3fa3a1accb4c92d32d795151d49d895d87f2ee3e23a9923b353f53ad11324a831ef31d35d27624a568ac449576588d7294b6a8abb22a9d2c5a3690cd928b12ee1a508b12b4c122ac3274cb22a83aeda269aa4284853f88530d4e24b0321576475255563e2a26590a81aec10726a1b1551e5a9da067f27642ac48aa7640e3aaac7da2b9))))
(br 108
(br 138 (k 0 0 0x0) (br 112 (br 146 (k 7 15 0x25c9f2fa9aa9c9548c25c8929c9561946544aeaf89fdb4da83afc43e7e8393f51527a8961c0b2c5ac6f5f5474d52e25d519f93f604da51d7d60a46bb16f47d474d5519fb4c576faa2aa2d2b2234cb950a3779) (k 6 12 0x5d9866597e2fd2a2fcb550cf4b904d196c229523cea7b3517e2fcb550ada052d896b20e0b615ccb4ad15b93a562df3f5a55b186c1969234acad98291cb6a30d)) (k 7 13 0x14246a44a38a1325232519181a874521b3d4b448cd4929f45ccaf932919ea5a86c143248336d4e918db5f92717ab6e543254e4ad3451d4d93b2e4a14e65c965a9a9fa302b6a9d4f2fe1ac3179a7ada9d93f48d374ec698dba798693cb61aa294f5153b9a84d56a50a5b270db9696a50d164ab9)))
(br 100 (k 5 13 0x1072dabe8ba8e93ac2c5411f2ec563b3d5544f62b355144497658c145894d8ea7afd) (br 112 (br 180 (k 6 11 0x26a9db1295cf4b0a769ed454527aad85ba473da8c144ed059eade1129eaeca714f05a8cb44f6c22a2b112ba8982bb5cc7496a56a393da8a3b0d) (br 184 (k 6 12 0x4d4bf2dc2e4b15464a86a0a96d1c5f851d1389124995e54f3d2a2226b65e4da40d825e67e52aec6a67a96a6a56cc18e85f9733f92c7c9ea6a8e94a9d) (br 188 (k 6 11 0xb12ec2a5433d09950a7b511768fa7aa29454d6a287a372513d48ea28dc14496a29e8d340d1b83c749e9770d) (br 158 (br 76 (k 4 7 0x2ec9d408d7304dea3a4789) (k 7 15 0x911865f8e2c113f538fe588a55d883c951d228bb43a6e4eaa45d93a275527902dcb6a71fc44aec48d12b17445098f449244351d5752544925b086456d234491441d4e5d96241c92871fa9dc484ee24d351)) (k 7 13 0x1a66f4d5232dc4b572bf10348cc1a8ade5455213f48ea2cb23a6923a85123a895b5bcc18ea0b035c8a8a47254b712bb2a2a2a6b6512d545722e66a2069aa8ab6ae63a5153f928207355cd45051355f56d5cc7525d492d28a9dc9496c77131f044a0f89929fa82a1a9a90748d3fa88c14fc60a7f615495125b896057347))))) (k 7 15 0x992e45c99628d8e890c351a0a639fc5092d5cafc20ea93329928b69102b896d474d28aa1ab99684c97293cb5354290545497c760626b1d49d96bb12d5d91544ad33d1152a50d6ba4e0a144937792a63a45496c341ae5ba8e5b1d5cac43f58662426d765b987798e8bb26d522641632da5a9abca8ea2a569dc74b1a7f352cebe858cb723155cc7c2a5421e96a4caaa469fa9d)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, false), (93, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, true), (148, false), (139, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 149 = 1 := hmem (149, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.main
