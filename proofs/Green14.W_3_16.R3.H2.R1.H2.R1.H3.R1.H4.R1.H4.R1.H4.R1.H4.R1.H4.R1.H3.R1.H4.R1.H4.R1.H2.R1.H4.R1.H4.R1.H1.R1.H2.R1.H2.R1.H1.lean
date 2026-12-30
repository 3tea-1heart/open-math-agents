import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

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
    ClosedState 115 238 (0x2020040000000000000000000000000000, 0x9ffaa802200000000000000000000000) := by
  exact (br 105
(br 91
(br 102
(br 104 (k 6 13 0x109404425ba49d0f8a96625b1d4144d15c612c60eb91055c89321c852b4a95891a651028f91f83a1f5323aaca6aa8a5a3083aa045784a033723a4e4694654a56952489270d) (br 100 (k 4 5 0x5c92b0714e4ac54828ee4297ab3) (br 128 (k 5 13 0x2e5858fa2e93aee97057ae47120d2f4d2542c47f2bd2ead29c3549d8facc588f282a9add) (k 7 13 0x1c5454349928a86ab28e97a4cd454124496a6687a2a0998ea0a712a286a2a819c82cb694ba9a59a2b39a0ae44562e59a0e93a5e8fac48693a45d1f43c47d178290f5ee04938dd8785797dac97a3e8b91f8297b555c810915aaae49d172a6d14a54cc845684c8eab2a2b41132aad4447532829c52112e3da2a59ac572132ad2548aae4b14088129456ac5ab09))))
(br 132
(br 138
(k 5 14 0x27c4f4a34cd9f52d5e52ede4ed3e52d1f3713f671966ad3c930b9a6a4a6a925cf8b13558f27)
(br 110
(k 6 12 0x3e8712054a99069294879baa6a28a321d8e0d32717c8747a84a6a4249d6f52e3a8285290f2f5ad6194b4423c3b3594e21d26a921e93951484b2ca4a5d165e14493a6929485fa4764ab9)
(br 89
(k 6 13 0x354479524747d2f57223d1f639aa7510513ca33a95c3550a1f996508eea71012b5aa5098e20d2b34468a028528572b10b94a4d531e7653c46cfb161b99f47cc74dcbe354c74388525ed27f)
(br 82
(br 180 (k 4 5 0x4bc1f5a28ca142c5421ad9697) (br 166 (k 5 8 0x14f1c55525494962bcab431d42389294acf49ba6a99a5e4de3a908cb4de52d1) (br 201 (k 5 11 0x24ebbc7caf31d2f15b3743c21c795092a4bda28c97275142389aa5c95ab10b619cd64f916a7) (br 208 (k 5 8 0x5b20c8b0ad40a42264bd5090565529689ac21d1d509a27f20ab1) (k 7 15 0x4849e8da3ea3ad12b44746d2f4ea9ea845093456942571425c929414992f4d66110a509325c9fc5cac42e44e2fa9c256568c9575852f688d12855a344ad308ad588ad4654f771964bda2568ad309625385692a9ea04b0b02a148456b44a4ac70baf)))))
(br 180 (k 5 10 0x68a155d52c2526b4048ca4d724a8958a6b95892f6a92f3559697) (br 75 (k 6 9 0x24d1916249ab4b298ea118ecb29e404a1b092f244af56a7b4d23eab98e15a9ec7cafa6a4e5de5f93069569724f45898ead466ef85) (br 47 (k 4 6 0x17749d572bb3713f2f24f4f) (br 40 (k 3 3 0xb91a2345726d) (br 33 (k 5 10 0x146c759c87d4c3485a2086e258aa4890e355726d) (k 7 15 0xb11026915442a448724ea588322ede6aae45696a589a2508aa2855e43845ab453345727b12a978d216897abcf61b882258aa5390e3547b5c864808aa438b79aa6d5c89c688c7578aa21522438d55c8589725e974a132d652d4f635))))))))))
(br 92
(br 147
(k 7 15 0x1ba3cc750d414458cb5270a414538ea86ee5493e93b32cb129eb259c3b4ac8b498dd455254ee2f211ba9aa5a8a94f2faac9749190d045988ed255183a8241d47494d58ab24b395bb096747c8fc850da690d6a849c84a7a930d97ca48ea4a41d5b2ce424acb62bd1fa28c7a3d1f2bd8e19650accaf24b0799ce4ab89722d67ad94e4acd159a9f01)
(br 142
(k 7 15 0xb38f95f3929315272970d14663e2d28a9bb174ce9e232a0cb4c94e5352734f8391fa3939345499bd2c4de728c91f22b0f94dd415ea7c1c65a1e68a95153762e2a33952519b8896ce54943e9a53c54a2b0f94d64115a7ce5194b62e4ae0e8fc1428a9daae376974f8ba1f21)
(br 162
(k 7 13 0x17762c25a53634ecafc9c7d4f1854eaa294929e4cbc20e978c88293a972ce0264dbca7a3e9292f47d4f9094f949934b10745d0f8c86eca64a8692580aa48baaea3a6ea79213f5654a65e202814de3f39)
(br 172
(k 7 15 0x32c456fe7f29a6ea2aa5d3c4ad4fa694f8aabc949a2293195052596a660c29489f8114257d2e4215e3ac36732f2dea7a5f470d5a8939484ea127218a8722734f2188f0fa2ea5aa69d4c22b93927391272590fcfe214a12432d1a3495892f53c1c5bd8f67e0e57aee47aceab88fa3b1c325355245894f297e941929574ce033725232ca164d663d8fd529ba46501496de5362a2b4dd345530f)
(br 177
(k 5 10 0x47ccb59d572724e63f4f4cd4728ec712156e9f0f2428fa8307)
(br 182
(k 6 14 0xaf2425261a65a732f31d474dc9ca431f43c9aa829089da83214ad535bd198b8a5aa7214156f3f63e296b0b03210b290a3286ce5339789ca92fd5066e87a034f)
(br 187
(k 5 10 0x4ad679798ea3a3f652cecb15b97aceab98f0d14b4bd1f43e524bd1f43e3225e974554b90a034f)
(br 192
(k 6 12 0x2deadcbd6715e6e8a797d5cc74dd472731f1970f08fd3497da55b2cd079ca961baa6aa7172b6a69672f272a0c1e4245d874de2a4861f4f)
(br 197
(k 4 6 0x25b3747d0f1299ba2e8fa1f4f)
(br 202 (k 6 12 0x296536deadcbd6712197d5cc725f3751c9cc7d0f13747d5b534b341e724ad019998723e8bd2c5370ab5ce6424dd178aa1f4f) (br 207 (k 5 9 0x25e57cb5214cd0f45452d6929652999074bc9ad2e4287899c1e2b4f) (br 212 (k 6 12 0xdd4085d6bcaacb70aa8cbc8aa52af31d3747d0f2424548ab75078b9394845867242d5d331211dd2ca9979294cd154066e48490d463e2a61f4f) (br 217 (k 6 12 0xaf36e435168ba572f59cc74dd4747d0f11f9c9b754e428a92f23c8391e4f4dcafa58a5a6f2f41f0e4dede243074dd2b99a1f4f) (br 222 (k 5 10 0x2972126a94a57171574cd299c83ba59532f29697a033747d0f) (br 227 (k 6 11 0x30eb7c1c90b7494a6e97d6d1543c9b87f97a3e8789748cec3755b9798e9ba3e242dd56d074569e5f11e63a1e8720e8aa56af) (br 87 (k 4 7 0x25d5b45447d3756d2e4ce0e43e2b4f) (k 6 15 0x99aa290ba69c9972f2ff5731d3751c9ca431f2430f0b4d2e524651f4dd1741e7299883a3e971fc9ca5e86d5d874cc8bd2e424e53745e2a2a61f4f13797a1e4650f4bd1728e80cde9e87)))))))))))))))))
(br 87 (br 104 (br 61 (k 5 10 0x15743d174dc9bccc4beb68aa9b3b20e97ddc8ba1e83a5f6d23eaba2e83d8c8ba1e97a0f59) (k 6 15 0x1494a49b9026391e2596f54c3b23d0d21ec708f21d8e95c9cd62b86b30863c75211064290e50c35624e505214613fa949b94f4de9a53e73152a68ba5686a6e585532670d23b37a79370d658b1e4f07)) (k 6 13 0x22ac92942e89735ab21f60aa940421b210cc875296254890a3a93c1d15648a980a840ea43a94a925e4cb254280a3c549224096a908184998ca94b12a542809269513b8c922456424654225602ad)) (br 82 (br 104 (br 147 (k 6 15 0x34ca443a1a82a42751531510a1b23e188d250894c5ade1bc9f21d8e86a6e2f1164f8e4432529ca924d10d31cd657139639029b98463902b1) (k 5 9 0x2536326e8f97c8fddc8710f6392f27cc74de1a2b9214e5153fcec43e529b93b8691f4f)) (k 6 12 0x29c9513b47c6913652ad25296a3e26b741fca71f6c243d8e27c7f8691ea10952b5629118e991baa909f2969cc7d4287843cfe53a86761399eab2a18e9220d6cb2555319)) (br 72 (k 7 15 0x2f90eb35350725d21142569575ad2510d5893b2f21baf6856625eb3bb92ea69213460f271668392e9094d25c90c1d0193d3c14ea92d63264a422cc6d25d075364f452962b48693eb3938b3bb92eb4a9b3b) (k 6 14 0x296aca84992b2a49528c8b326672d1133210992f60e59b2468a324dc4dda28087e90b4e37c9d3ba79274dd191674f478455432116701464d187a5e87)))))))
(br 106
(br 99 (k 7 10 0x1f450a94915445895a65ca4438875897a568ad2852252b642554221e3a1bcb0afebacfd5745e27191424594e2cc972c4bd43851cfc37962b317a8789c044b90f47d6641451a0aad478a510f6ca768facd2a47d0f65852c7d4f09) (br 135 (k 6 12 0x4a94ab34bd3d28c3357265992425294045fa688c8ae89ad851962b90ad8cb367e19b19529270ce9792c8c98d668aa9c17d274557528d724a97a4056623284a0242501a38d6b92d4428ee50acd4e87) (br 131 (k 7 15 0x20a544a1ac9354be9eb90a959850ae452ab54e0fea794aa14bb3496a4a9ec74b0972aca924dc66a5ea48b9acd14acd2d33929338690d7e8b0a93453f63a47d2528aa4a2e5665f3f4ce32e112eb1a9e25dc225a8a9c3592669bd3c92a0a8cd150e1054ba4a47ae4cb488b92d4cb05d43accaca3c4bd3f43cb5054564e464fd52b6452a4e669b2c9) (br 139 (br 67 (k 5 9 0x1b49920e5e5554f4de7eb927e2fa5ebd14652b2c285725a996a7) (br 63 (k 5 10 0x4c91f3d94ab905f47c7b5c8deb10b92d4b13265e339461f851ae4b1324dea7) (br 59 (k 4 7 0x32c9f8be8fa9a4ba2aa7) (k 7 15 0x196534a5979cc5e8bbc7d3f2b853278b92c4be1d4a72c47e2e4a72b56b31a5c6707e25e1f8a6b5ae52e2b43f65a0c5895a1932f53a2c9fa9a8a82fae4a72b45c9965395a574ba8c8f9ec10ab9538a7658f629d460d629ae4a71ec53a8d62419922e5166f)))) (k 7 12 0xfccb19c459668f22b8f1bc5aa8b3f0c62b8c94a519232519f894cfcda112b932cb12d45fa68a314647ae42fa4e51ac4cb4b88c91349cde46df437897474d466b25662b4b92c54b1f19f398a495a94c2519bba7627294acc4f8982e61b293242cd5b70c9456c264f2f)))))
(br 112
(br 131
(br 87
(br 73 (k 6 13 0x105434a98a5c853349d1f9f886cfd258b8a0aaea4a73054955948656b9232465255694e484fd4751949572b52425190528d72c9121475193f572bd) (br 55 (k 6 12 0x19a6c95a409a2224d1649174752f659630d09923566589929d08d53899232a52750d5991f58d334bd3f4347365d14958ad3f6b2475252887ea0e2e204c91d952b9) (br 67 (k 6 11 0x5859642e159b25e9fa6f1719c1470a2e62e254cb339525d2324e5218b80fc5f3646521288ce54a0432e1a232a1a28fd9b8fd5c91e284a9335035922e9c92f8c9fa102869654b2c642a5) (br 31 (k 5 10 0x2049f966c90e6c7a6e5c853ae450ad4cd4090d46937434b96497a565624b) (br 25 (k 5 8 0x1eca926e869724fd1f3988127eb1d656b3dc5c9f9664fd173dcbc59a2f77) (br 19 (k 6 10 0x11c3710a6593c6587338a9c5396c4297c3890a2355a659fcddb067719c3f52597a3a23c4f908a52360a2848d66881519627b) (k 7 14 0x8c9658d584b12428c9ec4f537409374354a475194950d3f48f9fa86a6f3f10232e8a505732125c5cb795228b214351d29f394dd258be9c8b8764cd459f96613b194f4fd485252669fa9f0d171b6a9eb913db5ab2869fa1729992d1452e4b37259172cc4351948502469925892c372f25e99a6f77)))))))
(br 83 (br 143 (k 5 12 0x39a72939534527482a4a90a5eb93345cb2439a4eb3126c58e693ad43f5215c96ab1) (k 6 15 0xb9334b132c659bc65a421bd45486be7f28aa4aae9e9969ba669c9fa8b8cb909398ccfc25693285725696a59a3c51cc992a727ea3221a4eaccad4dd962ee93ae4ad32d0b2f)) (br 71 (k 7 13 0x2722790a5492707390a3e93cfc3f946accad26b904667e95ae48ea4a8ca8526b5095a4a5c9cd4f49d26ad24256af41bd7256a5c3166f1dce69384c8ee730fd922b8f646892a32a3b6477438568878c9fad95292721d7ab3) (br 63 (k 6 13 0x10ab9224a1574cd2d46c94729542b31724a9425aa4c0e45d1bd66cb09fa3e9ca5f2147537495722e55a13249ab4a128d9621d6697) (br 59 (k 3 4 0x32c5e91f1cd6697) (k 7 14 0xcb166498b36593c9ba4e07f2107e9ca0b274de7e9707eb98d25e827542b92b450accbd4b84389e93a9e9765851c9e8751cbc1cc3f15e8e2e49d16273498b92754a40c7c2957250851ae4a94999a5e99614a309122153ab9172a3334a9172518e24492ab14b97c5696625eb3334bd32c5f4399c0f8e66682a572328e6d9598a36586c9263490a4bc3f214a6b912f22572cb1b253d968facd2e6f))))))
(br 135
(k 7 13 0x24f2109bb349528d5e152a3255214f8ad534a553b2c871a2335292e56f8c894e0527514cd90cbcaca5eb3896d652f428a7278a730896a52a2a254d29461c0abab7a3afd15e438931725897a66d351223cf725)
(br 139
(br 146
(k 0 0 0x0)
(br 187
(k 6 12 0x1b74bae4d10de27e6f0cc3f2769b95d5e3bb2c7e8cb52ab49f84717d2e4190d545294659610297519172f15e2bc9d284a315e2fa94932f596871fa5694a4bd2e2bcad25c57a9596a7)
(br 180 (br 101 (br 83 (k 3 4 0x1125292eaf) (k 6 15 0x2f499172a52a45f63e416c264839a5d32198971f852a5caeaf095579224c952649066f28c9f97a9306f15cc95797a7710a0b839abc9328cde5ea1c47c855797a9f)) (k 6 12 0xb929c9723294a1a90cbc225722dab3a3e5ad574be9e5ad935e6e64a6c2b94f52e14ab92c4b5538b92d5a2fd)) (br 75 (k 6 12 0x2d63dbf4a32b52f9fae47eaf4569725e8ad334a115aa5126a728ca91329094689a5eb92ea97af67e13e579524657a5c8fd9bcff26cb) (br 83 (k 5 9 0x2355ecb15a464264cd9fab4c965a94658cb5294409d56cfcc92a59689) (br 68 (k 5 9 0x2e4ad14f4dd5e15e5497a7728c939f86f2e50ecb) (br 67 (k 4 10 0xb904fc5ea7a6ec9a9409c5d2967e7b5797acb) (k 6 15 0x569424aabc3d89d214952943735946498cb1b53e25eaf2b8659727b27c9328cbe196358beaf37cfc13eaf2a4bd65946499dc17c2f9ed5e7f))))))))
(br 143
(br 87 (k 7 15 0x1ec3599a3da941ecfd529743f4aebba5fb32ae7e8bda7fa765b7e2ae418fe3da96be2cc4f4ae5e4bf664b27c0ee95a06ae939bd250f6bf87b27c6f658a99669fb2eae32c859c84149565a948d205614e51e484b17ea4b7d25e7ea4ac912b27d5a7ea4a93) (k 6 12 0xb34dc770b33399697d1c5699692c9c6494a0debb94aad658274a556b2c3f9f8cb288be0e6cb0b96494afd59a9c4964e9b84494ab92d4cb1961facd4e8f16640852926b932cb32c54e97))
(br 169
(k 0 0 0x0)
(br 87 (br 155 (k 5 8 0xad27294a5a8eb2ca692ead9932521a849094e5295350d95895d355b3264b2f) (br 159 (k 6 14 0x19a5ac5990b2d392fe47ab2b58449662fc344ad33bbaf6b5d1494a0b6128a948a254e1c2590fa753847decc3ced6b56d2e4acc79524aeb264c3490d16ae1b2a2c34b54864f2f) (br 167 (k 5 7 0x1669593ec3a1cc789e4fa5c65a5e15a9f24eb727) (br 171 (k 6 9 0x1214f5965acc91be4a56acd8f24b2b10d11f5919ac92df6b59886acf6e56f1e11eb311ea5536572f) (br 175 (k 5 12 0x8f166d1a56a70b5b2c8f5992556d5a192b397a721923795ab3bb8b59dcb3a6886acd8f52a5727) (br 183 (k 4 8 0x32d05334b11554972e2f95b63e4ebba572f) (k 7 15 0x19656a969291eb34ac9ca4a95dfcbbe3cad86f0fc33ad64b0ada595c66caf5b04b1be96ad892d152923ed68725d6632f294376e0ad23e96bbab6b5acf4649d7f5dd5b25c762eead95ca5ad62f92c47a1ef649c974f8516eec3dae572f))))))) (k 4 7 0x4792f252145c96aad090cfc43a3c9f5995acb)))))))
(br 100
(br 99
(k 7 13 0x5295e16cf45d2e49d23459c744fd3745d5e23c955291d43572a30fa4794ea29722b7134ecd111e37ae51223c4fa8419e3e57a9d4a23eb948447d723b8fb1d3d8296261fc7b2144b57c7c3dcdc8ec3d66fd2260ae31c7d3749d4721e2b8df69598732e45f15c3f27eb628cb31728923c9561444a1f693d9132e62b2521a7e94b4dd172731f2f63a23c479ec3dab6af29e4f07)
(br 79 (k 6 12 0x8787915b93c8505b08a751c84a1a82c9e5ecb16644a2a9922e14a8ac5c7757a8c2649096b3f938a51973f454998bce48fa2657858ace4e8b857c9d128ac942155e2bd0f29d660cb8babe7e2854afd) (br 87 (br 131 (br 73 (k 5 9 0x4344851f9faa62e62e1c58b4f1218ba0a5ec74ca97a2e60a58a5727) (br 61 (k 4 10 0x994141d4bd266422e96282c9c50b345ea0b1d) (k 7 15 0x4849aa3a8fc649ea0a9097266c5c8ba4fa7232484cd8be3c2ce9e66a4f2f10219a9928c915c8d12e4c54e84ec157119b17869bc264de8297a28d72264a36689919e4e4783c29cb93362e53d279789d13a51ae44ec34de4786c30697b4f4f49ccd3a92f2c4a32e4cd8b8a32760a5e91e2729e66a4e4be6e32ca34161a146489bd72478cc539423991a4766e334b12448d8691e3f))) (br 126 (k 6 12 0x23f3921566958ee9fd5c9c89e9f93f69ce6a71622582bacd5b2947b97cdc9b94e39c3c658e69794520a9092c6f24d12486ee4fc853694b17) (br 146 (k 5 10 0x90c5d0f4dc6dd8f3b87e49af6a9d6c1731fab8ee878cd9b89ed6ccd93acc32e2f15) (k 7 14 0x7b4dc9fc9d171299fab65286f599272ba82acc6b24e93478171ac49d669b86e8f044a7a8f9386f3f3d90b2f13fab8892aa9ec54a58ba6e0da44ab659a9c5999c52c5d3797a8c49d1590841c849e22515484d697915828a511e398ee509123f91ab3454ae2cc7e05793a1e1b8ceb34dd3f54c90a0a773d897a1ea719c52a2b171dcdecb)))) (k 7 14 0xee7358d4f17c8fad61229f94aaec7dfa224a53367223eb31614f53b43d67474dd15928b933437cec59ab63354b1f97a9c658b39792f4552508d15d6652852c85299fa2acb53c9c7e9323694a8ac5c29c91294be11f1d3991dbb8a732ec62843f0138de1fcfd535ca4e9e2e4a92946cacc9b89917572a71de4e132a10a35cc7d9b07))))
(br 94
(br 131 (k 7 15 0x995a51d334455260bcaf5cc3f4389d4551e53c53d124e927911263f4b92763ae466843a4e4e8e8ee25ab95798eb112e12f2119c7731c872468a28ab92a55e2e4af668a599b2d8ec64a295e8e825d724795e935f4a590d245e549494a7a8b915c84392fa7ac6b94763258d049091e465254868a121a2ae42eb1e52acca2ab55e4852d415255264ed9) (br 99 (br 146 (k 6 10 0x84a264a519425012c6fa4ed1349f1e5d12747eb64ba9a2e5495052943d1d6ecd425d6f5351584a828ca0347) (k 7 15 0x14a579b25cc84a2ca4c28ceb7c241471f23e264f95f010a511f4b9468791eb99089f2be8f55d1f43e1227eb0aae870d2bca9294c4cb923f098091708989cfd578cb2c23e57d852b5c8ca388ee12eb94491e44d0956890ae59627f215092d4dd4948490c2602fd)) (br 87 (k 7 11 0x12128d134f487c2487c049f8d61d92b479461275ca132122f19568b94f4ad46509232a5598a32058b2f0892b45cd351531494a32b32e87d5356924f5b9a83da2ab928c8f22e8a946ad49c94ab853d2eb92b458a8290d5e5e44cb12832f9b890ae4ad8ba1efd) (br 135 (k 6 13 0x732ea6a49a8e93c251d2942532797897c9e4251a3c3991e7e8fa77059c251e8c893a3a8f9288f7ea1ccd) (br 71 (k 2 3 0x4064b27) (br 67 (k 5 12 0xa793c474dd96abcfc65a8c659465f4943752590a3244d27948fd39a6f2f14a9f) (k 7 15 0xfd10146596928a551529475fa25313474cd1fc7c112b9a32b98f99a4f08987f3f659fa5197c296769399a89cbc484a9405190fd963390a09e1fb2d325195a4665f4f2263e8734dd47848fd5291314a9ba8f0997884b2d2f93a7c28e4a7e87d8b99a77)))))))
(br 88
(br 131
(br 108 (k 6 13 0x8fb4490a6e99a3e24c9fa5ea7a5c29e736452e45966519fc998feafa7ec72beb2b9166306b8a0ab94b95e2e4a52bd8f27) (br 104 (k 6 14 0x1592951d13a10ea52549d26697a3a93a4ce23f50a1cc7f21c6b1dc9d4dd3226aa4ab68fa6f1d3dabc8b23a2e482c349d1033757a8c5cacc2be3a2be4ec7) (br 102 (k 5 10 0xa72848ec7c3fabd330a7a5ea14b8a15194e2e50d9689d54e3e28c7b07b5caaa9e9424ea655f21) (k 7 15 0x4e98f270fea795f1d09390857c935392e9390e3f55f398e88ea6aa114290c7c24e72afa788727e97cb43da8451abc4993f4be5a25a28bf55e4354339ac91f4b418d3f3f6b23f63a93ce6a22971d4fd2723a96ab321a491d0872be3b392738123b6d58c90c9c436ae25e4257d3e82b9))))
(br 126 (br 99 (k 6 11 0xc59692d6c88fce48fc8487a3f299dae4224a555c7b9dabc9daceab9359ba8e2e4d94063e928af90c4c87a5289a4251cb32963f090b92cca71dca1506c295a422cda31d) (br 135 (k 4 5 0x11d10a29702aeabc5ca3aa7) (br 139 (br 104 (k 4 7 0x1ba44c4c3d87a4296b398da1cd12af) (k 5 15 0x112959252c214ca34be9e4495a95ce45691229c849ac0457a9e8eca52e2b52b53ae4b5)) (k 5 10 0xa51015ca52528e6a70973dafe5194a27e892a29aa8294a132b2133d3465eaf)))) (br 86 (k 7 13 0x12139cbc55c49a8d2f5c98b1f25e8f921172668fc5c99b1f4b8298bc9fa9e3b3145c99aa737831ae4a722ca324cd13f8ef1714649a5f0f07b21ea324676294919386f5fca35ae262031f43c6f5ae1257d1f2273fab8911fc849731f43e4ac72fe92ad63da5e14251e3ec743d6b4e52f8483dc9d4f44cbf946b5c24b34bd4a9f) (br 146 (k 7 13 0x12b2ccdd15e3762e9ba1e2bcbb6b26e86a2e4388521d8e8795f5722e8793e2155f2f13e5990921cafae58e531126e9669788953515374de2bcbabe96b14d574be8e499c44f90e4261e0a644ae58e2e4a1579ec2e49d2be3e485158ba1e21e44a56b924437abd8ea3) (k 7 15 0x3fae4c53648487b1fc8b5c90ec727c3d9424babc31eaea705298a17c773d9271711ca722f375782fa9ca543847e3a41ae4c526ea74b917314b34f93f474275139fabe8fae4234de438f68ea6e8fabc5ca7a44966a54258ea315e5388118a94a656f2e6122e5292744152d448f65992e948af27d3a9990844e9a52c5e1b2f)))))
(br 104 (k 6 9 0x31d4f4fc23c9365c9c21aaf21d9649c5c2b4a965a7c55d5e8b9732f18e3f92f1fcafa7890cb63a15f2118f419399b07) (br 84 (k 3 4 0x374b514183ae491) (br 108 (k 6 13 0x1967e899d3d2f83a4e41e3e3f4feb906120572939ba8f093c1ccb129b0bf5724aa32c727c44abcb5) (br 132 (k 4 7 0x5c99a5a8b565a9c48a4eaf23ea3922c7) (br 72 (k 0 0 0x0) (k 7 15 0x56996c7334b52cc32c5126481b090713a40c7c7f23c65a5ac729e42185151269699721ac89793a971fc8f47c4b672c7272a7a0832d2d90c1ca751d2f47d41a48cb28290a75b51d5158c8c794ae412d90a3240c1d1f45d7289))))))))))))
(br 99
(br 85
(br 135
(br 147 (k 7 15 0x15b4d294c127a9092a668175fc8627acecb182532efa72dcd397f69c66a42cb2dd67b30a12c69a32d4aad85357d5b4ec9a94acb276b759e4c1b3931eda72dd678311d659325696e8a982293092c4c14a51da68d9534c14564b33) (br 102 (k 6 10 0x90a12426ea80b2c424a75293258ab44568664adc8c96280b5432d2e5995e8ac94566024d533476134d) (br 132 (k 7 15 0x50cb1162632cc4ac59c96b2494fd24b439e852ab659a9b93ba869e8659b2d25908a1cf4a996721db892a542b67a6b21c1d54a3da8c52a9b752c492aa7212cf4a73166121659466aa247b2cce64f09fd0c6354eb22775959b06439194967a5884494a3d9cd475d29265899acd53ac959c192b909636f0eeb297a1edb24fcc1cdc92a3a39d0d9697) (k 7 15 0x534fd1414b4fd4a521324e628d21b78994baba35496d0c25521a1c554d142fd9da95250a1484c939aba2871554ca1a9aa99fa734ce76af15e4d89ed25924f4c5254b19484ab2cb72ccc135460bf5a2267250a5ad92e60d0e3216e6092f435351754e431d))))
(br 159
(br 147
(k 7 14 0x609acd559c8708e4a94eb390e7b13e2f94c5790e21ececb165244bd4b4e64e6c616550a9217db393298c12b4c994c560fe63f277f37f671fabf8277727c2f83e4fd1cb6b5e4894e5ed8d9713196ad8c12b4a6a731307e538fe331ec17cd644cfeeb93ecbb198c3566f63da7bfa8e0acf665a26b32cebda72122b390f93b18438875decf630ac43658cb65d7ba3c8d07)
(br 102
(br 131 (k 6 11 0x232a14b465a5a464c94cd532fe2c519679f0c9518e6a9a66af13364a329b119a9a673b0792463345) (k 7 15 0x7318c4092f4348cbfa86d794eab94329ec71310115c9d508ea3e92a2c43ba654d629baa309c94c6728d42286c2429014851996901b293942519ab92d59686ad139264bd90a1a2b291a653515e4ea94bd8c8aca9a52a6a91a64752f481102d1848a6a82b295ea52f602cb048d4330afe8b9fc37a75423c9194550d64922589652c4bd80a12d5))
(br 132
(br 126 (k 6 14 0x4deb2aaa0b234f49ac4c2c4d182a869ecac529360eebf8be1793e37e4c658f7db2923795f772a664eeed387bc92efa5398cb28d2f21) (k 7 12 0x594bd5249ac555d25c50a7657857a929d91ad10c6468faa1518f7391436cafeb09435e91557543aba76256a14ee72ad0acc56662274d50e46565614e6324e65212ec0aba9cca5134cc9cc667a15f61ce74d5bc9734f6112e57d5e42cb1624ae92b292944e762549b6c84ec4c8728c956597ad5))
(br 162
(k 7 14 0x56f271321c9b2bc5790d7b1194a4c1404c91fd4a464c989901484c9579194a50132792730829465f1fd4a29b213f505287198994d414fd41d5e0e71310539abc564152915ed93247b6f1078ca02949014a4c91ed741532fc047f528d946496c062697)
(br 87
(k 7 13 0x1294d72630507e1b66d19624ac42a2ba39089582a8c83d4ca499683ccc4dac64e4a1254c551852a46a107e33a6cc56095d214628674ddb5af55cbd7e8a5235172333b54d235f5712ba46d3442a72d7b0ea99228acd59713)
(br 82
(br 63 (k 4 7 0xa719c2b41c3f6ae02643967934cccf13) (br 137 (k 7 15 0x4e47eb64c9272d11424ba7253c046092e32cd55fd470ee67398435977f0736599cd5304fdc992140499136c19987325ec609c95375465f0a319cbe118a3304138a85f58eae5e83c244a717ec609889374ad5185f9987c6c992112cb50c992b4d568829e725f809822f) (k 5 9 0x15a22495374bea318ca69aa83ccc56e0a4392a90d4c65a0eb3)))
(br 137
(br 72
(k 6 10 0x16282b0425d83571a34d10a6c946990bda18dea6ab43a97f685895c532ab901a697acb1b26893d52602d5)
(br 77 (k 6 9 0x5e83fa192d524bd2985f454a7339cd5703fa183f25eae6bc9f5b4bd0be4bd5ca7630bd32582405ab33) (br 67 (k 5 8 0x2c651ce4bd2daab97afd0fd404754566a5eb2c6c9622f602d5) (br 52 (k 5 12 0x121404c12f4c91d4dd18a3786b1d6da178fe4f8b332f5e5353919d470bcdd1d47f27e2a3257a73) (br 47 (k 6 11 0xc12da8a94f2d594304fd50d242854633cec519dc689826ab2c44af4405aa5e9822f5922f4c9138c12f4c93a9ba7d) (br 42 (k 4 7 0x6ab44b1242c1324659aaabc64d9) (br 32 (k 5 11 0x6b1d4909928cdb425eda2f1fc9f29265ebc4fa9c64af45252d80a428c9826497a7d) (br 62 (k 5 12 0x65942b4a5b0152480ce4285ab19133212f4c113ec9) (k 5 15 0x4ca923c8de64a3207db423497b68bc50ebc6485b1529c3594e9f1fcbd)))))))))
(k 5 9 0x64c3f9cc29e33530c1354fdbfb26abd8c6accc456665992b07))))))))
(br 87
(br 139 (k 6 9 0x1071eccb153659ac9b2be17e76a298f57ce74315fa1d8c55cbecb94355d4d3059664d5b50d5733a6f1304597d421a25f65d07448d14a88a97d9741d8a2af9326f4344d96a3) (br 131 (k 6 11 0x82b44b1464c90c99b93756ce65bd3791862a32a4dbcbbd5e871d286a98336ff194552599b3e50d333270f3b18230643450cdafed1198c94cd5b39a4727) (br 171 (k 6 12 0x4ee3a92a56a34b428c878ea5b8354c335a295937232123463b3307e3790f130c168b2eaa8cb5284b6c6bfb05152df4d596261dd2d58dd304e4727) (br 175 (k 5 10 0x8e996a8a76a2a8cc79b33315d4cd0951afe6599aa2dec26cf632e6610e3bb2e4727) (br 147 (k 6 10 0x32c30443a9597631054dd367b1821ac5722a730cd963d94d305155bcccb7a9a39c8ca69376094d4553748d9713) (k 7 15 0x94a56d7b1ebf84e5a31d33545112a132edea3145b78b133559a19cc23ad10e69b4aede50eee1ceb723065a13294b5230ce4ff5c91e3edf130cb3991689d4c27ede50d25c78a5306fe47545bb98fa9ccc51a8a668e6a98d119e477b))))))
(br 79
(br 131 (k 4 6 0x1cd5350d3b09139a67272669b) (br 147 (k 7 12 0x304bea11364890ed91135355a265ba1bab99cdfa136734cc64a5a5ec4d837f2462b14e2cea6a2a9b4dc5f29ce6306663f4ad304b7d36467b16367d0e1ac8799860aff630a73321e26123488fb635ecc6cb) (k 7 13 0x1334dc6899248a6e9d87d399361fad151d0f1d12556a724dc9bc8dfa2feafb64bd5193365c244e5afbface2cf435fc1ce87371436093256ccca332ede2fe65cdf3e2929d9976fc98cbb1c4c14c6319ccb50c9690a5e996a38e83394665dbe2717)))
(br 175
(br 55 (k 7 14 0xb29971d12332d5750d634ce3b470735dc878ecdc2f91d39c1c8ea6e83cec68a02908cb8ba0ecd33e9db2ebf94e32d6f4cc5550ec5d5d3b9bc249998313dbb318e6598a12474924a4895a42983572e6aba937f299494ec77122d93d98348e0f27) (br 39 (k 6 11 0x28cc9a464ed47574cc4cd3648a8a14ed53f4a34f6121ec5097a5f66d1c26c5e8ee5f3d884b54998c6b1c94c13f6ae284a62b26698ca6cccb30ee2fc8d972710e4da4f17) (br 31 (k 7 13 0x1152fa66b190f470958aa429b23a90a44a3d1464a4621ca32c53da3c245197a6589b4ed633fb346590e1963359e66336bfafb3332443266be99253c9b06256a3d34c1b196391c9c2faee4da8a9da4f07) (br 15 (k 6 12 0x2865f2673b11533546b98feabe2c334be53d8c9b0f63245f1ed663183d98ec69192318d63658a132ca7270a5514be9d93693af70711d244cd2f86e43a4f17) (br 7 (k 6 11 0x13b2669dd5c2fd0ccb05f65852cccc948eaf2728c0e65f0de3a4deee4da8a9da4f0726e284cb66936594a32f4cb8ea4f17) (br 47 (k 7 13 0x11d565454253b256bde7c60a04356129db642c699b44b117ac94663a28cfd2c7751fb3d848158cea128c50c94bd1a2cb66d1c608f61ee662cf260f663b1858b64e652460a84a628e734cd63658cb91c9c284cb8e936146a132d9a93c5c39aba66aa27e8508ee65c76724d8c1a29579da4f07) (k 6 13 0x77214cb123136539eccb41c364f6838ce4e8bc8458d4a488434d9e441c80b5467509194050a41d2365b34668d948ac4218f6339361cd9687)))))))
(br 94
(k 0 0 0x0)
(br 199
(k 7 12 0x4ec89d5d935ed632ae26d136083796eb3c287b2dd4a335136ec9c49cc61596ea182b49e271712d9b93752889a4b3748936404b3c6521668b711365a76a4cde124ed9b09b4ee86c5d1eae0de5bccd13123658de5bd8c8997344f77479385197d378b94349e0f6f)
(br 183
(br 47
(br 55 (br 131 (k 4 6 0x1cc912fe3bb36cd49ccb) (k 7 15 0x1495952d4ecd91dc5ba4a44e6d2b0a350ccb898d52de1266d1c968b7509b265dddc722622aa11de3a66d9c26e45e7e3ae3aee9d9222dcd532e1226747898cb66d5c2fefd29aae9297f6a850a44a555cb36087348cf65bc9c968b7509b23359717)) (br 139 (k 0 0 0x0) (br 131 (k 1 1 0xb7) (k 6 15 0x13348daa929827e8508fb132c42b37686338f61223ec4ccd65d1c0f0c150cfd19d4227069484cb3348619adc3d96f37))))
(br 39 (k 6 14 0xa1404c9244debb97f28c77a3c4c96a769b996cd1134cc659ce6f09226a3d5c14d571ed25354b732e1232d22354cb66c9c4899a9b8ff172ae2af13a39472ba2e9b) (br 31 (k 7 13 0x113226399dc9b2124d91989dfc32d7766a7648d471aa7e9963347dc287d246926f89937370a2a2b4769e2628e90c4d6348901325194859a4dd9c4cd23899131de8ebb937572fe3785318c3399936174c92c57351c999bce632d5751cbf9be2691c9c48e3aa28de48e4e69d3707) (br 23 (br 131 (k 3 6 0x11d32ce6c59bd45) (br 139 (k 4 7 0xce64c7322cdf1326d63) (k 6 15 0x334a4a5b1d42449597132573b31689dfc378314d137b2d2d526263644e2266f9d88999acb50eee5bcdc3793b44e8f670675668e9b0a34cd7f898326266f9b93757))) (br 7 (k 5 10 0x27689a866f2dc2853b0acb737c9d5726c3fc5c3799a9393707) (br 55 (k 7 12 0x11d4ed130b39d8a314ccb899dc898efaf21289dfc1ce3a848736697f50c6725284b2e2628c631ccb344e773717f89b5e44e6f572462392b58d47298335662ce9a6e98253bf8bfa8f3310d633767348cf621266acd6348d6f2711d335270dd4a52758f2713bf9134ad27d7a6f170e6a293348e4f07) (k 6 13 0x9d936358860ae861ac9b3d89b338cd65d1c2cc9b32c659de8e5734f070218f63b85651c76b30ce4e91ac6b7033a8f7f1ae262393639a0f17)))))))
(br 131 (k 4 6 0x5899a90acc9dd4c524cb939364b5252c67733) (br 139 (k 5 8 0x33676630d93d856bd9cc3db66c98565bc9c58c8bab85615a295426e84c9b18ccf13) (k 7 14 0x21cb750d3323a969fa848b2c4c8c99b3b426662bb334b4fdd5d1c99d9c89acf9f64c4ae3a84a66b3ded63166c1a8699a264ec475164266713a3d5c4cd13a38598d6ad3548558d33438de374a71cc239366e983131826eccc7e1367322d9360c4318d63203333d93344c39a6659a1c57103a72274765832da284982649215090ab30514843b50a5a428d63358d6f27)))))))))))
(br 106
(br 132
(br 135 (k 5 8 0x119146d10ad5193f688c92dd671f0b34aace5190166b2c21c955693a52962d9196bd) (br 143 (k 7 12 0x56ac456c144387325ccd5697a5ba8c4392e5196e9505d414e6204c951a9c2f4b52de9a54d139f8b52f466ade469b12e9fb1eb58ad29c9652a465bb2c4e92e46839af64b09e8e67c9b918792d54a2c56e34592b3) (br 159 (k 6 11 0x12b4552344c265664ad6253d25650b344cee0f85e3f8b73b0972750e5994652848c4ca33354e21d135ab2c4aa2651a0a58b6456a32bd) (k 7 14 0xd932c9dade2c5b24ed96364cb1b265dbeae7f1139b9154e666b184db64bd32ede364bd4dc65e7c899964ddbeae8f292b9aca9d89bab5b25e9975f0b329d962c5b2254b11292f43fc7c4d0547865a76b348f3e5253b32c58b64689366596e2b8bc32d5a5896e3f0828c68f5996e5893c599625f2f6de56d4d68d9360d6348ebe0c6358f6af9dc20a8f55c7b1fd66afb64df27))))
(br 102 (k 7 13 0x294bd5c45ed441cd4e439844388949507275662cd4a44c31a26992948b5391f43d235ea845664a2bf599ea1a4cd2b48d1f8cc045295a2948d50901a88a53496e284b73c89fa3ead4082954ea14cce422ca3509398f97ab11429faca9d90a4963e26c8b28ca52de32c9) (br 137 (br 143 (k 6 10 0x26e72a58b17ea0ad10a526d4e478d651b24a4aaa4a8c192a0ad928a93ca43667ea4a4e5b46916a539827d142a59c94d4d68a82a5301) (br 159 (k 7 14 0xa515a5ea1c29c7e178fe1991e298ad1fcae2f4b543a6c2f4a52d480a9d3626d5a632324a95a6887529c7f4d9cc525b207d295b2a11b2b19c9823f53968868a8d93276b8d5c8f8c88f55ca780acc4394a23256a8452a47931d567808ad2549d244a52d4a368852acdb2cb) (k 7 13 0x183631674b5aca194ba987f3724e6f18294865c9d3380ddc495b248e035746432d321bcea4660a5ed1c4654a37c5c29b275dd19479375deae1968f8b85ace4b124f014a51943865ab4b345cae32c4ccfe4064eb337dfc1f9362cc99e3c658fd7709b2944e5fc4b1f901bbcdd1e1b248e028ca3e8e26ccb28e2e1cccb0755088e9b45cae0e6ad344cb23a91a4a528c92966e93accdf6f))) (br 142 (k 7 15 0x13d1025ba6ca510a9da3e2146928473144a524692c908bb254a43ac4c49921cc968deafd2ca5a0f1513d598e691c9e92244a5bc893d26e232496a2a2ccb72c64f49b090724ea59fb4943eb249d3b12c2cd4a5f1cc5b96a9b13baf8732ce3e879cb4486962196b56891f64ca41b90f47e7632c96294be34852a9c7f1ace623e478fec126492a84d14d8b33450f19) (br 147 (br 67 (k 7 15 0x37a64792af5980901a4839917019c915948328f28f55ccb0a27b6cacca4a729487f23d1f43db215b809b294acc9729515b994c2b282b64d140566632529c9b21e57d2842b25cb522e038327e9c84629a526c897294632c4953d9164dd8c82a2a94a022ccde3fa1f33) (k 7 13 0xb159942c9344318954ca2f012026899653ca52d20242942918a12c49559996fd4548087b0fc635d4b73c8d1544d9b388fabe794fe961667f274d929e0a2026cb3eb7a3d1f1ccd607f2358280acc3f2b4a72dd2a9b0ae378ad3d9961e505197a32c4c6c1929365019988b32e4691)) (k 7 14 0x27a91a66a5c648fa56aca7a999478cce451ab2a5cd4b7a972d11f52602609926cca496a52fd0a352e7e4a6be464fd8789ec65298f93741c94a4a8c94a83a9a3054d9cc7c2247e304bd2f8e228d4e14e44b04d14acfc29cb33d8967f4d91f2652914240b643fabe87a3ea54389f8fe8fa6d233b))))))
(br 100
(br 89
(br 91
(k 5 8 0x20f3b49ceb1f0ee4291d425628f24b0f12a5c5421d716286767f)
(br 131 (k 6 15 0xde4ae7e4e53f8fcec28e76af04aa7a82e3d3f09b25d7c7b47a3e20a573f890a0aa5379054f55f2722a828af5dd279093b2bd1f8cb341f91f1fcc647c7f9d93223c7f15e0a415631d) (br 126 (k 7 13 0x8f1fc9ea26af27684a8a4ee56918a4c86273f1239fd9c9da7f5f226247395767f5709b4ec7b2bc4e08b3ec4c4c9452e6928ea6c7e20b132bcae15f3bafc7c5284b5ac53099ab8a6571bc829b27b3e973415132c6de2153b0de3dabcd9acc9c364f2224a7519630f) (br 96 (k 6 10 0x364851a4a193a76912761ec8f938ae1a5b21ecfe9b09ec9d0f47e4249d3b9287b15d1d51a0aaf23e49c734fcae5fd5723cc713) (br 81 (k 6 10 0x1472f9b35f1b28f2bc3a8ae44d12589b33f0c633ade4e45f19a3a9b29b2bc7d0f2be4795e3651348e7e44e3f57) (br 76 (br 171 (k 4 8 0x1dc4a8c245a84af2149e92a8924ad9) (br 156 (k 5 15 0x7948447d4789ab284a4f3d0fa8d43490c748f90c8f95ca3984436269092a890da4861ad9) (k 4 9 0x1dca1214af10c3c9845795c890f2869bad9))) (k 4 6 0x8eabf1f364af0cd476be9da5285)))))))
(br 81
(br 79
(k 6 13 0x23e23e81268ae5297ab907b488f29d02fabe3a899220b73b13aaf2df1f5ca242f5728f11f5ca545e90a44b74d9)
(br 91
(k 5 7 0x19a84c7c3586b509a2af1438a9830f0a13763e87883a46a12e55e9d0af47d0f5c8ee23542b1)
(br 55 (k 6 14 0xa72bcd119ab93f4285726c83ba855e4e54e44ed62e4a72e28babeae45d0f92c542354e3b92a689ec14f3b3455e2751d5c89566c1c478855c92aa5292428ee529b2dd0a75794ac1) (br 61 (k 7 15 0x16762da32476352c338cda1945425fa4ed833f27ea3cdc2e4cdaf8cf07123a3a6e4ed479fe3c335099fdfc2f5364a9a217cbd1ac575cdbc5c9626093c868e2448a4a247120b0d9b85f29c9b3f4bbabe82cdd724dcfd6897709c53ae4d183abc10b294d5726e9a28e822572338ee53ced6517268abc9e8ea6eaf686608af2f64b0f13917a4f5bd3629d3b3455e5296f52d728490b1f) (br 31 (k 6 12 0xfd27e2f61e1ac9b8fae49fa2e3763ea722a204851ac671ccfd9fa1eaf0e657b04b79393f6be4555b48eae27a2e2e489364a72c5393f67e2e53f48cdd8fa1e474479ba53c4d8263) (br 25 (k 5 7 0x145424669099dcfc68c3c4fe2f1f0678f8cd294c19f93f5bd5747c9fc5d5e57) (br 19 (k 6 12 0x2468ba0e1cc9b9f94748d834dc6cc5c53cfcc6514cd4ed3fb797c51d574fd1729e26a28b926c738e8d984a3c31a4a60c3c224d917aa7398ce45a1eaf) (br 13 (k 6 11 0xa2a128b85c94f4714f574dd1789a3cb0aae928c1cee0f1f04dd0d4e5ea4a60c3c183130dc9b0be3e494c18782390a46ce4fd4950f14e5c9a24dc5d5e57) (br 43 (k 7 14 0xb1d1d0722e3f4dd5397a839831f0bc839ba919824f23e5c94a41d7a60cfc33a46529822328697a82c4c46c24cd5144690afd3067e1fa9c9829fa2aa72e417ca744a2a60a6cd18babc8e945426864564a295830f) (k 7 14 0x51c50e8f8f11da3dbc4956f5fe8f5717a608e622aa1a32b1a47472f891a6e5f27d7c3353bafc1c509b29dc5ca19fa295825885f16c2b11c990dd7222e5f53860ddd4717cfc528a79cad64fca560ec257eae48e4a4ee0f1f01788f435394a5ea4a295830f))))))))))
(br 61
(br 83 (k 6 11 0x4fd0f1f49088f358f28299abd07db1c7c7709d97307305274fd0f578ef3320e93a7e8785d116b141426e0eafa6e87a4a45b355e3f57a73) (br 104 (k 4 6 0x1393f45bc747ea668396f3b16f09) (br 110 (k 4 7 0x8547c1ad3e4caf45ea944d92a4fadcc1) (k 7 15 0x2b36d5242d4c132c94579b30d09f14a9b7e9054c847cfe4ea6c9f8388b2449f14d6eb9136289c4928b7868e27719a2e8d624b2116f0516e87b35367d132488d629441e92929732114a579726b1e40e2991d55e5297acd4d962172632c4534f916891231cd5e494928ba829f490dbe4e848918e6af102358f282af51f5ca3c16e8547d7295))))
(br 57 (k 7 15 0x449b299058a84b952a466ebf444d052541953e6b509bac124a15c677e9930fe57a7f4322693dfd6b60835a7d0f298c10ae673f453138dd9fc4f3642bcd66c94e9f838a13651e246af2f4fd2d48bb050705797ac141cd66ca7c7e4fd2745d0f41c662f4b505f8989e3cb04d929cc69b) (br 53 (k 7 12 0x4d98283adca384dc954387a7e83ccc4289b4944b47823d3629e1f1d608434cccd8398c214dd454b709f1fd1f43e3ac106350e3a99c1d361dc8f1b9074cc96530a54d9ba27caf1fa6ec7c31cfd823048f1bc609bb1f45e4b13) (br 49 (k 6 10 0x1425a858ae47d4790b250a752a466ebf448889a854ac11fa41cfd2757252838a8633a6707226fd53852bf5255a820a0aa12d4a529d829b) (br 45 (k 6 13 0x9b5bc3d0715d3f23e93857a3f0723d431fa479823f2869f2dc334dc8c27c334d9093347e938de5314e3b91e9f84d982af29c671dc4e90a608cf3f2b91749c338a69b4f8df13) (br 41 (k 6 14 0x92a4e8ba0e8f19c771175c96a6c917365167f47d0f1fa929822f4b5365369f1828f96a878ce22d3e2e4b53f8ee570a127d1f4dadc6f) (k 7 13 0x8f2dc9b2ee5795ca1857838ce4793e5b86ec942bc66c11ba36982b745ccc19d2550c2bc1c83a4a3ca3cc115e8fadc864950727cb79995915d432dc663f4b715c9f10a9c99b1f13f2745c8c15e538fcbe51e8633891b0453c5d6f5fc214c1ab8cf1f458af37833a2c8f4f8771bca727d6b23e8ba6e4da3c9713)))))))))
(br 88
(br 89
(br 96 (k 5 9 0xa4a5a8f88f1fc331edb3274ec47839aaf1f4fc5f25c4c6f) (br 131 (k 6 13 0x739ccb4a1524d396ec7abe8fced7704ba0b395cc9c25d731d2443fabe9fa3ecd0524de52abf5939aee4b5578e86f57c8f4fe4e8fc842464ebb82564e6f28577528b929676d9) (br 126 (k 6 14 0x2246ce05a993a1c4e6276d56489cec21da290c74b9aae21e736c8899cd7b48cb78fc2412a4ca3c7f4fd0f96ae60f2859d9b225e3e23b2b2436150ae4468530fe8fa1eb7509b2a5) (br 146 (k 6 13 0xcd10e10b7f5ad57378f65b9fc89a3a8f57c214d91dcfe0fed91dd1e4eca12b6d9afc9c5691d16f093370a55f365acb748ede2e50980a5b1f11f8495b2de4e66a3b0f) (br 156 (k 7 14 0x10e3783e1791e8fc9c43a3e52c4c50a7651e3f092ae96a761793f1fa3ecd1b2ab8474deb933437c4d574eedeaf8cd17252ced0907e43c4e7e51d3b57c91a9652a1c7b8fa8c43913b68afa1eb247e7628e4ba1e3a2848723c91a8f1f8489fa149747ca15ca6417219a8485938508ef27b792719a93dbe6e4251e424c9917274ee3eb7) (k 6 12 0x11f4b4911236ca3f09212cd2133b23e4784f1312d93a7627693dbeaec79014268e55d1d4251e5ec5d48d3b8f93b87957212bda471fb588fc85014a6c2b7))))))
(br 81
(br 96
(k 4 6 0x22444c7453c4c8f294ad)
(br 83
(k 6 11 0x23c2067e27a3e47ae42f84f0921e8fa6a1e88b13b34268ee910cd4ed1d424be87a3e1748d204275787a7b04e44c83a271d11aaf3347a6f)
(br 86
(k 7 14 0x2142321d57023a5d1f5ca1e5c4de27ca51bc5e488ee43cec1426c94c230bcde438ee27eaba6f8b4cd1e0fe3e4553b2f48f4fc4c3653b9f8bd4793e878a0c063f0914255cb94ed0937abe879090fe3ecd)
(br 80
(k 6 12 0x9fa3e87a02cd04e40c24b0a0eb9112a690247d3f2be462be2a0725f43d2e48c9792a1c89a3a5c99a44c87083ce5726890f1d107428ee43b35092987708c531ac8f349bc5c95e84a1eb7)
(br 104
(br 131 (k 5 7 0x276b91723bc741acf61996e1dc275c4deaf0de8f91acd) (br 126 (k 4 7 0x4490f3b0da4ec750944c8d) (br 91 (k 4 5 0x45c9f26eaf27684c7d0f) (br 166 (k 5 8 0x22eaf4b4d94ec4792d47cd9299094ef0e4250db884f87f1f57cafd1eb739) (k 7 15 0x2bd2d3653b214a39b2991494ee7e5c46ccdede4ecd9af8d9a38d94ee2e24652c75094863f3921266a2e87a3f8915e3785e2991e252a0cfd715a51528f5b9cdfca188bce676a49b28fdd48e99a3350e47e276b0a3ce6b69f83d14c6f529133362b6109a902651e48d4395f23d3b318de23e8757)))))
(br 71 (k 4 8 0x8a92e5356d712244fc1d2b) (br 68 (k 6 12 0x4ed1d4a43baae21d5e8fc242f826a0f5b16c698fabe0be17cd283cb489c7c454b6af4f82f994329446b10a359e4f643843a133f0b684a7ca6b9) (br 59 (k 3 4 0x202cd23e87c24af) (br 56 (k 4 7 0x9dae44ed0914d732b4f42e59b07) (br 92 (br 149 (k 3 5 0x17c4be1c650bc53) (k 7 15 0xf45161c4d5c42707a6f07a138de5905f9ca863583f4e49f21cb71029196fa908c2f0c65b9aeb645487d6f2e4e54308c6b34994b08fd9f8b0cb4bd3653eaf94c2153b25c819ca82195b21bcb21b26f4fcb727c3710a6c9cca707)) (k 3 7 0x9ca1280995614ad07)))))))))))
(br 57
(br 61 (br 86 (br 102 (k 1 1 0x85) (br 132 (k 4 7 0x16c4951e8793ebd24ed9092e144a486031f) (br 157 (k 3 6 0x14a9f21d0f11ca7) (k 5 15 0x1074cc238ca29b648511f268b63490a23db25e88f0b852c7c852f726118a522c8e538d991a6727)))) (br 96 (k 3 6 0x8922d4e47abca5) (k 7 15 0xb93350947caf364366125783b055050a43311c5125c795c89721caf628894f45ca139350d4efd099328654ad4e38837a9caf21c8d2451247832ae52a47caf62c940a64d1a4852bd7215eb9389122e51e2768f90a32ae52a4eccd2bd8a2bd3b335a20de288f232ae5b307))) (k 7 12 0x1425a8ba8f27a569a29f11e05f3b49d3f0711e2d4c125d3e3f11e331424aa4a2e95a6089510ab92b4a183885284d9479bc5855a16aa525dfa9298249ccd13e5391eb917266b44c13660e8792c454a53051e83abe22e93a3a5c94a83a84b54f94c25ca687))
(br 53
(br 137 (k 4 7 0xde50d3e8fab456a3c5286f27d124bbf4c1) (k 7 15 0x16f0dc5f23caf16f0f11e579ec24e87d35615b8b7a193749e721fd69928cd839822bc5f43c539ec9f09845dbc60a0eaf182a1c3c9f11ccc0fc27cda6285621a667b276bbd0d5a4787b50dfa474cd839826310e1b909334961828b4ce4e53))
(br 49
(br 96 (k 3 6 0x11653c9d13474c5) (k 7 15 0x29ab48f95a29cfe3790b5707f47c939169d94a43a7d0f0a73fa3f57569ec1fc9108b43e4e7b56a3c22e37a1f3b5dd135691f431094ed135694253829ab4850b6b792e4fa3e479ed720fe879ed9b250975c8ad29d4a55d0e4ed2717c4794ea524652a1cf6fd12d494fdb1b16bb8afa3eb93467613e47ae4a72668b9380df6350d2345ae4d18e93b4883f8de8b25d9b07))
(br 45 (k 6 10 0x2b2c5ac69fae49fc24cd22e9ba1e9f909334a7432f62aaafab88f1ecad2de4e11ea1d7ca1a7e8e0adc287625e030916ecd8f92724ead3067f2311e1725350c8f4f88f27c9647c9f2bd0f13) (br 41 (k 7 13 0x8f19f47d1d0720e9ba4e14aa13fd7c689431f0ad23d725296a48a7c3badc25d327e8775696e872664b533364852f57223d1725c792d4d1528d92f53384842ae4d14ce3a2f59a0bd8eae4a523f09336a617e867b) (br 137 (k 5 10 0xfe3b17c4b0449a37f4c9fa0fc77569bc9f11737d0c3793e8f) (br 161 (k 6 8 0x14e3717c60abcb70ee5c8692847720e60abcde1fc3fadc772bc8f3d90c0cc434fcbe41c434fd5f23) (br 33 (k 6 11 0x10723c2be46b70fc8712d4fe466c97a578af4784394a9556cee7b0f69185e90ead2845092eb94787b43c46178fd23cc12f92c478be2bc8708c2f17e129d99b53) (br 169 (k 5 8 0x11f51cb72b30708e11c87458c14e55751d3f41e6633) (k 7 14 0xf647c9447c1c83a7e3f91ead14ac10f68715e87adc4795a5b94a60a7e23c7f5bd3f8392c2ef6767cde4396e2569e9123b92a41da25f2b441d3e5ba3e473d84a98a5f13c7711c1fc8e1bcb73b90e8b198872dc8b16e47eae3360e231d88f2bc3b85e8f95e2bd0949d1e8b0a1304adabb760de49ebe8fa2c7f27e0e2303fa3e3b45883a2c2f88e9f1184c9723))))))))))))
(br 94
(br 81
(br 108 (k 6 11 0xa507d2048f4b89e247253f5433989f9dae44dac646abc3f51f27c8f4b8af47ce68ac249baae247433f67e8b92555cc18f95e4950f13) (br 96 (k 4 5 0x5295e6b40440a3a8995ea7) (br 128 (k 6 14 0x96a66cb05c93e9bcd4a548e7eab89f8ba8f43242a4bf4a4a6e8f9474dd8727c8f55c659fa3f7933f4b8ad29469274a1c0891286bb091965094ecd) (br 132 (k 6 11 0x3e93a514841f44e43a465ba844ba465b9a44554222ab95388f3593a8112eae9e440a6a3d850a5d156293a9906b3992e8a8a1c8cb76293a91) (br 80 (k 5 10 0x1723c93335172a4df56b21c4fe8640a4a8390f1948cb7) (k 6 15 0x9b28ea722a25c9d48902134269ad654540f3352dd234b8d6c50ca358d27527642375614acad466a24555124482c86924acad1234ea2a62c668243c7ea863f67e8bd1452c748bc4e52b9))))))
(br 101
(br 96 (k 4 7 0x23ea543c44a3c7b0635291f89a9c225229f) (br 128 (k 6 11 0x16590cfd0f16348d494ce43271199fa6648e4f3d24699c1435a3e2785f0974495ab0c7d0e1a5714651e4fd1f5389f96d7b4cd194fc4c5096e2254ecd) (br 132 (k 7 15 0x9e834c4d054f64e8f2269d93393a7c13b131ac79478f64b93e43ace1f5294d56b5346750e7a29d9b3f10e15af649d835bccd3188621ca723ce610e816cd8f15aa55ae2644d05336471f3061ce869999b0f) (br 148 (k 4 8 0x29a5e423ca268ca0ab9) (br 92 (k 4 7 0x44c8ac148fa1e25d3e45d1f4396e2251f21) (k 6 15 0x11f57d0e5391e4f88f52a46891124e9a44f94e62a645296e91d2429d9b6914282a3a10ea1142a72dd9a51c50e2e23afeabcfe271923341))))))
(br 61 (br 102 (k 3 3 0x29cb714f07) (k 7 15 0x26691c95570e6fd2dc4b8c691925399821cd5e1827ea7e879cc87aaf434ce76404439cc80ccc80c8e4e2dca19fb3f55c9296f1f24a5ba6691c9e1243c4bc1cc18ec849d97230507938c18e8c12dd0799863a1899a87214757124ea2efc6d1fa8739894ae4d930460c74a74b0af2951547519609432de122472780cf4608a71ac9db660e0e691ae5fb05)) (br 57 (k 7 11 0x47c8517c225320fd0f2bd5b7f19c48c5d929328f1194c95a13e87ab4a62472547a6c4f91e1326c8f29f5694727e87a8ead2bd0c5250914a57b662652d2349c4b8ba52a464fa6e428286743bf433a865793f14c8e99d3626d23478662bc2ea7c7e23d3f3188f2bc96c1) (br 53 (k 7 10 0x16f4d95e9fccc9f14721d1e23d6f12547cce4e27e0e3050750d339f9253f5078f98c13ec11366ec7e3a4fd721371f4fe1223d1d4cd0e6694c849479284f95eada190a47d374fd47608b952444c04c136456c241f8be4393e57a2dfb13) (br 49 (k 7 13 0x21294c4c79133438f247d274ce42918a3a3d6b0d94b5218fd5c26e126cc9e272504fab53f898f290d0c42484c062649c84a7693cfe4282bf487847c4d054db048c89b49d1d90893c85199ec1c2e60ecd) (br 45 (k 5 9 0xb71e4cd0874f95e47a7e66c8c8e8fd2de1217479a199a5316751d274f8875788bbf5433067f13) (k 7 12 0x1163bc1cb716e4790e43d1616e3391e8b918cc8288f1e53d21c8fade4641d9a4308a90e423ca464fa9666d0c5790e0a3d5e3e2f95d43459252b51e2868b5ac8f4f8fd2b4c167d8f5bc4e94e8f11e4fdac97131b25098221e9fc84794157209f83a1f21464c18e8b74cca1cf47923e9fc8505848a3a6e9f1094a4d992909485fa60c7c215fa60cfe26285072dd9a53))))))))
(br 91
(br 89
(br 135 (k 5 7 0xa5334609967ea4a7529a3ba4a7e996c50cb5ca024c9429d) (br 143 (k 7 15 0x10ed9c74cd19a9c89947505cfaded9c2430491344752763a5c99a1335784a6c0cc56a1c909e4953343ecf4b3996ada6f052528284f264ac668ba2b2e6a390cabf4c176aea3e9ccbd593d414cd1dc5ca1c8fbd97319b39175163452da5c9c21921414cdb796f4e516d59460c4750eb39276973b) (br 71 (k 5 9 0x5c9827525a3b9973710c4d41c3b90a9d0d13064e4f7167f) (k 7 14 0x4ee8eb9294aca0a90c24cd0cd60f169daef572464de765c583534c9cef165eca3d5d0e7f12a8299a25cad1dc82a772b51c32c695c8a56890525501485422846960dfc5291a32c772152d82a5260efcaba565255b5cd57bf843a387745ebc2e656dff261a4cb51f56326b9dfef645e7c4b8b9304918299a4aa7b8f3fc9c52a4e66939344c14ecff07))))
(br 81 (br 98 (k 5 9 0x22f29172608c13a8bb1d10f6894226caf60a349d8c11542951c66a1223a76978f9158793e99) (br 78 (k 4 8 0x21e8f90a26c6b57ae45c90295374a1) (br 128 (k 4 6 0x43c529426ed150909b52922cd) (k 7 15 0xf68fa1e4a4be29ae4a10be6eb041ba8b52936428811446ea959a4dd1702545d934d87f1f2770f119346762fa7c8a8f6af5c89c90aa526ccd468b984825e3eb91a48f8d2a50978fa6c5c8651c4691ec7d4dabd824ed1f22a83982af43d426b)))) (br 145 (k 7 11 0x1014a64e2f9fc2f91e7b24e1b8fe8b26c32e8e9b99f93927425632d91608d369f18726ccb4ce6e41ccb26ede22c5b32c7b21ccdab8770469b1365b1eccb93abc8492926e94c260a8e8b18be25d3665c252db389cc767a4ac68a03394b5451454243343b2d9b1f) (br 153 (k 7 13 0xaf27c578f6879dc5f2fe878af4b4a121a3c2bc4343da243c432bd722bca527d82509ac4de2a60a0e2034d50d25878a141cbe49d6f51d0f41cb7afe8795e9690d1e4fa6c57947479292661e23c3dc9d3741c9e99b0f219071eca523c93aae9babc5790e478cca6c3c96cb0ee24ea3a0e3771e7f27d0f6589f23ca13590e49d494b4874594963c2864f732df5743c87a8a66cb53653) (k 7 15 0x62cb51f11d424cd8f89f50a5a9b2ae43a3e14296a3c3f13c5ca129f19b1f4d9ac27c7f514cd96aae475093363e47c3363e7f43a2c2f90e19b1f41ec6cb0cd9d8be26c4d97d1e22f57578cd60c2fac64dd9d5723307486de1a45719c6f23c77284af19f0cd365b1361b8b99d95e6b15d4555e11a76cb12e8aa2e1e0ea94a5a4b53e27a90c3c4f27d429b0dc4d97ca743)))))
(br 131 (br 108 (k 6 15 0x3fb3e28f1628a7e98242a2ca332ec6bb87ed6536b9316cf936bbaccaf0e6b99465796699cec26d726595e2856727) (k 6 13 0x4f4e699966a7274374adbcb1a8a8a726cb34f5158ca84910ea869791d515186424cd4e4e88a93a8ec853ba48cb6552d4e68245632b913613e31a6ce626ca6486669199651b04bca2a32cc2524ead1)) (br 126 (k 6 10 0x95cf612a14a41852929c9d9092929d6d40942b92c2204512857257b645c95a254591c4a144e7ac1) (br 101 (k 7 13 0x5bd5f1a29f23c599825387729c6b12aa2a1c7b5793d344774793f2708757abe063b1a26918ee8f2be4f5712728ca7af93d1dcb0c651e584ad29d3f472be4795e399464051989c5c5853da2ad648d35ab8cd96957908b344e4f1f) (br 96 (k 7 14 0x89a5a6caea57a3eb0a3c17ca64786ca3c1a64e8a9fcc648cdf5713bb7abe8f99c4f8be4595e4792a68831ccd1f539ec0cc6b478ad34457dac538f3613d9cc4ceaeb5853bf8ce14ebe44cb51cd238f86b4781ccf22997cf61b22d4d68f29cc619c8f1ed3e9b0b61b47b8f88f578d14648d6c8eaa3) (k 6 12 0x2e619e3e91c243094e8ac84ac973010af52602526124ed495c89b2cd426cce45c95e53866a270148509142469722cce49c9aca75684b1ec56a3c5f47d375721223223e564dae4af2b672a3)))))))))))
(br 135
(br 91
(br 89 (k 7 14 0x26ebdccd472b6d5a8eb997315b5bc98b7afe4f19d3751e672709ba5f2725ef6c9ecc9bab649cce4be7c2f75b55e4e3713a1e49e4652a66933979190dd2f77306b989099a6770d8325ef64f4cd2193d336674f0f63b8a5334ce4b8cd3f884a3a5c8d16693c3719e6642490c7490ae4cd294873b) (k 7 14 0x13da7a6e97a762429ed3d1f49ec69f68cbdc5c0a95c91e9fb1a2e67c57ac6a79dc202afc9b3e2db56a7c5c862bc4f20c674313e8ba4e530c7c24cd6e94aa68529ba8a90677d184aa952f33452abef620d931e53f330ee334b90ee435df26bda6693))
(br 87
(br 100 (k 6 11 0x27e4fe5e7358c9f95d49e5f3327c13f5d0fe7a5cacc4556349ce659c842acee1bc679b94e14f8ab66d1aae2e5987e214732948ea9f15304ae2153ea3) (br 89 (k 0 0 0x0) (br 79 (k 3 5 0x1274a92790b84a3) (k 7 13 0x2867358d331838ba0c60a8c1b4aba25153b92e1828aa7f3308c762aec3b1e9ad0d934a62eab09eccc839fa2e7b073a1ac6254cd4fd63418cd999468d11768d3f63c9f92e3baae861cec61273baae660ee2baad469932639a86b984beee53ccc8358c55d569b88ea39f9294dc49cee4baaf1e22a4baaf460ab3b94e9bccd6313329ceec99cd73bd835a5e15906ab60c378c140556a35ce2ea5))))
(br 79
(k 7 13 0xb32a4bd1825997b1d0a3548a35984ec852f26ea35ec2425c9116e4225cad518a364ae45e9464b902a532631a6625c51a463a49c59a5ca78491725c4ba6e8ba8d72ab08549c974a8bda0d634cc53c1899a0c93b384ba4e8ba0d255cd932dec9d0c13f2693909439791726eafa8f3b276232769ba8699d3c11d8d46e1)
(br 83
(k 7 15 0x18a2f9425f4a32761b8962fb3e935e82a4e64eb74b3648a31ac956ac2458d4d374b384c9c6486e8da59b261258d331474bd66568c6b1aac93939aa9124e9d8d64ee420a155992790ee569ace64a8b6142734ba941331948501425569b8b08bd50a0319425aacd16953447521cfa77433982952a4959a909cc4fce743b189799a2fcfd4d15a33a94c19989da4ed9ae6736ad7b09f334988930546e1)
(br 63
(k 6 14 0x245092e493aace111d0ec7350c8ea8d5625839aad021cc533d91a334a324eab498cd2b4a91dcb512639aad3209e3787e2ba8c9320dc297)
(br 59
(br 75 (k 6 15 0x28cb3558f6498ab4c8962f897aac4b39c2455a0290b349109355a943c946668cd8ca4228ccd80af41bd5a2b4a36282791262a8ca1a4d56e1) (k 5 9 0x475152d49796aa523a52acc84a4252a3abd3842554a3e9c2b1aaca3))
(br 55
(k 6 14 0xb9304b32ac4ed565095a1576339ae6468a62ac2713c752048d518734a4c9af6ab498935ec39a8649cfd4a1cc5324ca32a40ed173986ead6a82fa76c9af6298e6ab17251a64932356697)
(br 51 (k 6 13 0x2cd92559c2c1a54354ab488951ad4a84cf4938ae8bc84a3073078969384b1ec93354ab8b87624c5320ca3279170ef465cd8320ef628c8350e7e2ee1fa8eab28ebd19a48a4d6697) (br 75 (br 112 (k 6 13 0x59c2c39f39ac69da9f4360d7314cb1b46bd85b5ec730fc7b8ba0c5ed736697b13e429327e2798a29e39c5c4f2b91759c7353d26a3) (br 106 (k 6 9 0x474a50a35c94a4953b49d1f66c0497849a850166a3a52c6428c4fb38931d92f9f967090b39792ad9) (br 82 (k 4 6 0xab19a518a7d0d57175ec49829aad473f) (br 76 (k 6 11 0x50e2e1f8f6172849224f49c852f1e4a311284a6e4eb3413c57205461ac2629a4e24e9fe4d3b53d43499173988f1cd66ab) (br 70 (k 2 2 0x334d9) (k 6 15 0xec53d2f4ed3d474cd5ed0d8302739dcc28f3f0eec6530d5d9d7b45f064fec63da0c45e3a5e902a307d26aa39cc8f55acc65d67c9b46a1909172792132f334a193dc993c9da86d1a8d7a93)))))) (k 6 9 0x16631c9c0dc4759a7e4f12721b261c37350ce7170c65709d2857a18d525c96c53e2e45cae59a6ea3))))))))))
(br 87
(br 91
(k 7 15 0x17b41c41ef62dc5c9f23ea7a769ba0f5368d2709f93aa627e9eab89f4063f630c7cbd4f2188aab6c9c5d53abac7430a6c9e9e9ba0e4dd1520d4f5a52f41f1ed18a54553726f074f89e0c9434fd4952141c1d57a98aba523366e8392f4dd4b8f4b49ba0f7b21ccc29e4320d8764d635bf6e83a6e53d4529f6364c27dbd1f55c9ecdea653d2f5ccb5ab63d907270f6c9dbd6347d3f23)
(br 112
(br 139
(k 7 15 0x90ceca090f270c141f06dbb461f93e1b7c99bc9f9f8571726faba8c25f574b4b7c84ab9ec3790ea361c97a5a9090e9c9465b26ea793e3055b5dd0721eaf7bc18e693a0cbd8f64e6de4a52d4ed3927a6698d4f4b5c7c8590cfce75313948486518a2972a9c853727adfca49f28e7f43)
(br 143
(br 145 (k 3 7 0x19320d635bd3f2cd2f) (br 57 (k 5 7 0x16b2964eb319a41d77b1cfc20e9ba1d779fadf53) (k 6 15 0x439324f8ff6b04cd5d3f32972949bc4e91ea5326f62348325c7f26e5ca529fb466f218c915acc41d3f632d6529921985621c7b10f635bd0753)))
(br 147 (br 79 (k 3 5 0x854242544f16a12b3) (br 159 (k 5 9 0x7717c9719cbda1c7b2d6a793d3d88496d0e559672358c486c673) (br 89 (k 6 13 0x1b4a1acad619a7720c7352a468d20ac908f82a424aa6412ca1325234c93c64c913b89e2f8489dd4e33906330a8cbc4f9984f399ecacad6529934cc2e12ca568d934ccb223ca584a4687) (k 7 11 0x386d5b2655c8d632c683107306662ee73b98460d63d83592c7b3b90e46266305564f41e3c27456edf2358cb190e833be8c9794ea08acd3443c1e6612c86b197721d6341dec58d0e278f614e398a5438877b13e663b)))) (br 155 (k 5 10 0x146a9a46a2d5c9ca5ac398348d662ae94c271e4f9254a6f72f16f92ccd3f) (br 159 (k 6 9 0x504998732cea7211534ce430d3f53b2427ece45acc927ef62330729d464852999851a9c97a18ab21c9755e472f) (br 151 (k 6 15 0xcd21d06bfddc63ed2a6aeea741c2cc8350f2e91868d4348cb321946399dd8f3077b4ceee082c0a8b214e49cc660f6f0a3db83bedd4f91a66b987628c5cccd6656c3b53d7328ef757) (k 6 13 0x2bb5928d3d2b2cd179b7c8450442d4e33052dea8bf4535455dedf0d2a45649a173597eaaaa6c945bf1ed198f69da32144cd069eddcbfa9e87096438cea61724eccca359c8c58e7299a3b3b)))))))
(br 100
(br 147 (br 137 (k 5 13 0x48cc115709d5fc9a2a91acc59ded174fc9faf68b8fc4e52f9fa2eab22a448c24e9669f) (k 7 15 0x117166999062672191eec4862e5990691921998cc84a2e1076316cd95cc9f9cc83cccb345e4229c8b93f730fd5dba889314449b253c86b24f2f63f93e3d8adaee8387e3ddcce64190799886c850991cbc83a464182bb450d3bb461daf614ea52643321a7b59a2e48cb34553f05)) (br 139 (k 7 15 0x9d99db71829fc1b46a30a3c18e68354ccf8d623aa7a77394854514519e86ab51ae6242a1f0c332ac8aa8ac1a8d06a9d5c1217ea2557b495727d83131392aeaed18abce48568d463995789dec152aed0e8a4869e9db26121a7a8b7b1cd3ba993d4e53526a909b2fd436273f) (k 7 12 0x2269e972b34fc41513b7a7f37146a714524652ba7334fc99a46b99b789d5cee4e489cfd5753884967575ed399bcbc7e84f6333347d3f2669bc5446a7b213f69e4648c947634fc53e66b19fb3d4951f2672f9d9054f5154863b07)))
(br 85 (br 139 (k 7 14 0x5cd9faba5f43157a1ead5328689abe2ef43abab6a329e62dc357d77a9946899cc4feb6bbabe334ac92a51d5e86b9aa64ece655c7389e4c20f5751906454e78725a9fa9ed99062db5339ae77b09ba7f8b70dab28c5353f96a6e92a539389b462329298da79414952d4a6b6afa5e73b98528de73a9882d4d076f0cdb6e33b2ea79cee62190727) (br 131 (k 7 14 0x43b0619cc54946608e1f8ce628cc6b0994f90ccc99dbc33b46628863b0a33468348c7368833ccd8320d23549dc20e669f1ab506327e98b8a959908a6b35450a38c9fa8acef460e6a0c64fd45527c98cd4f44386699c86a73f) (br 169 (k 0 0 0x0) (k 7 15 0x157518e67725c874cc919151063dc8c9722641a4677c7c9c3b68c14a9adfd6304e4e0cb7755c99ac641c9c973bdec24663e6a42d8d7b64c3b88e60a2b335cc306c699c4e4e4b9469f2f6bbaae4b86b254cd0d6278e68710e3588c43135b1c4c2bec7a64a6a953589887931129ea9e4f54fb1b272393cfcc78e61d93ebd8afaaf931cc2793f3313e3b90621ab699c8e4f37)))) (br 139 (k 6 15 0x96abe979394b6a63d8ae899cdab13ea3286b9aa689b5644c8751d5c9baa625b130de43a8d53abe4c51aa639e1ca7a6e21a5193a43a0eaf7b13a8694d8990727) (k 7 15 0x5dca727c21277bbdbc899615148fd197358d1320ef648f1e1ecb5234a15996d4553f2711593d3c25e37c4c83bd90d23c6fc7d5c91aae2277b63c8348c68acc9f93cdc9b8a78693b0712759c7c505214349d4566691889d5ca78fa6f53))))))
(br 91
(br 153
(br 51 (k 5 12 0x870875984894a43ace9e17ade1f891122359fcee1f4872787e92a92a9a912953f27) (k 7 15 0xb93349121d4d48c66b7441567bfb7eb7868b3487c28ab4155dd0859d3cad4f5a327c7791890d5ca4d85258a85cacc9f1de9a1564a4d309132cd6ec9c5993e19a43acc9f93d1c5669e9ea0a53d9a4547b3749643cdca0a42438d170cfd5c9194859b07))
(br 177 (k 5 11 0x4e835ed3906aa534fb3ade4793e062ae4654b9029f1dc8f41c9d43) (br 147 (br 45 (k 4 6 0x83a9e978b9294834f8ef23) (br 145 (k 5 13 0xa7a6ea39fd6f23d664fb464b887ab17fb385cadf675fd3f93) (br 65 (k 5 10 0x126b923c570508577b172134ecbe2b9fcb3b569d90c3fb4615e3e67) (br 185 (k 6 12 0x29eaba8e7f25e3fa0e23c6ad72669227f5987f4bca64304ed5759dbc19b3b55c870ad677f3f95b4fe4c21cb8877558cd4260a47652439fd677b1662f6b3a784eacd3e67) (br 41 (k 6 12 0x9d234cd29a913f956438ee4f9014bdec20e2f5fc8759b6e15b55dbfbfacef63bb1e0914b90e3dacc7f8f84bacd3f93) (k 7 15 0x16b27d1f0cc3f87fc98ac1fd3d23e2a1fc8723d2f07f27cce4391e2b8ec51c132f8ae33a4c33926158339fd564790e2b8dc4f92d662cc677b101126b9bd88713c9e97c7f2ac8f93e83a4c8fc9a5c5edc33f909978962b89e3b91e20e59dfc90a02cd1671f23f2642459c7d4f3394a43)))))) (k 5 10 0x10e86b98a649d3c8f30602649e4d7ba9a471f16691cbc91a8737))))
(br 139
(br 147
(br 65 (k 0 0 0x0) (k 7 15 0x1573f13f7094abfa4c8f127730a92e48617243529560e1294abc9cfc55cbd269712e1b96b1575fc98b6294e120a9744dab0dc4f49a7c24cabbd886226278569fc999327d0e2d94c4f90e6312615d97dcc9303c572f87e9f95b2e649cbd7f4fd4e4396b584949ab7325d1e10ea72af6657c9709e4387e478a789cff2673))
(br 159
(br 57 (k 6 13 0x44a7643b84bda76a1a8eafc4c558da4f4cd2acd527a9bac243b84484cd5e90e559aea6418ab519593854fa1886a42e1101485192f8deab89a5ca99aa4194707) (br 45 (k 4 5 0x50d9354c21aa3b852f13) (br 51 (k 5 12 0x5f5dc8705fa994c4320d430e12f90ea32a74f087c9aa73b0e14bc4c29451af4d54ba0e54d0ecd) (br 33 (k 4 6 0x519061c3772d6d5d3e862e4808998caf62697) (br 39 (k 5 8 0x13589e4d4317266aee9d9569320c5be76bba9e29e862f4932be9f29e26a3) (k 7 15 0x1ac7b2ac3350e334be2e4cda7a2621cac97caccecb7c4f26530a7ab27a66956334c5aeea790ee102f2fa9eab10fa3bdb563850d89a4d4320c70ada12e87a288766aee25c9f29e76a79392a455a5c8f192a78981b0fc136dc8327ca7a1a8c2277b29906a197750c8723c50d3f1351a0e37))))))
(br 131 (k 5 9 0x47716439471f57c16d7b5bca34b94f835cc41adf53) (br 75 (br 151 (k 4 6 0xb929ebb90ea31c2a297a55c4d73) (k 7 15 0xa3384d519f336dba8dab16c2db5613a18a63844c9aa287215e97c8716ca3419265ed43b9a274f306a9a265151d60cbba3a41d4d135e89d3269310d8328f132d649a0dc26ac7c53e86c58e12f4ab89aa614a7086e2e4bebbf0d7b28d532ee8faa6a19ed068f)) (k 1 1 0x115)))))
(br 131
(br 75 (br 159 (k 6 15 0x126b919b193049d8873353b49f265154f4eea6ab0cd4be32d50931cca353d6334642d4e429d8c5a9e9dd4c90887638fa6e979639399f58cb1c9d3b4652f4de1a33ea7c853712639c9dfae1) (k 6 14 0x27f2639897a3e3f93e49b8425b544faad664ed0610d939189fb1c9c1c26a93e9e21d473f8b3316b1d4e3f57)) (br 183 (k 0 0 0x0) (br 79 (br 147 (br 45 (k 1 1 0x7f) (k 6 15 0x15c770ce2b90e298977b0ce97a6ed1967c98ac5fd2f63ece14e9f3304e90abfa9e9a99d677318c4dd6bc990d99c8c8312a2e89133a4d6302b18c834cd637097a4f)) (k 5 9 0x8726787092a4254b86667f13c485c2670bd5c92f47dc33f)) (k 7 15 0x11f33e27aae3384f53ccc21d47631c2242e1518e117a484fd4e5374bdc2a313d0e384ee1c2a72d93333cfc24d638f8be2ccb52f49e1cd1f08739cfcb992699cbd4e2dc9c55a4e99927599460e62cef7274fc9fa8c24e4eb196353d2f99866c85394dcfd4bd2747e7ee12650e24eb324d631c33313370a9daa4951f49ca3475927f))))
(br 147
(br 83 (br 75 (k 6 9 0x1470fcb1b26ab9f87f0fc7b3bc4d73242265aa5e91a4fd2f55accc9a26a3a5e399932b5131ce3e93) (br 63 (k 7 15 0x42b043d90edd45421cafa8e635593e305c20ab1f93e4f59d936314757d564f9c26488c3becc13d93a32e63d8e143e4c24284cfd565496a27eab27d828ac4c13c7739ccc468f6438ab234871edc24f810522508ee44aac8d0c69f1ed92b3) (br 45 (k 4 7 0x44c13d33978c9cfd1e2fa3e73) (br 39 (k 7 12 0xafdcd1313e558c597d7f47c5727d26b995f15c6b2ac9f89e4cbf9c3331661837324c59ae7131baa6ccc559826ee3e5e18c3324c874789321c386ee64c84b259bafc4c9eac2af89643d8e7e204933563e73) (br 57 (k 7 13 0x89926b198c42acc10e2b8bd6621c43acc771d97309117accc62cc63c7acf2f090a135f59d9b5ee2659ac697cfc60b8649ac612c5d2944a8824498c875995f112bf90eb318d2f1d835a8ebdc4d639fa3c59ec607d6317d8f51e7e318e1295671f) (k 7 13 0x13f1569f09e4c4f87e2bdec2e85ed7c428569f2589f5fcae2be9127c32a3c77558f6b327e156912147b59afe2ce3e2cd3f478cc598529c2b35fd3f7305e13f7b89b8613e17acee663089cfd7f224772f8a2a1ae1294574f82ba7c6303eb38f91e9315612244e7caf957131ac2324d3e1269fbf89327d1f33)))))) (br 73 (k 4 10 0x5cc84d62e8973f60a4a8b927e4c279fd13) (k 6 15 0x44c295ab1ec5b89b269714c6302b93a4b21c7f20c534b8e11fcc91589eb30416bf9321c94d9c43e8c64c4c0ed1394a6e131c215d92231ec709922b59913298c667)))
(k 6 12 0x192a728e9b8e14251327cb33246692284992a353cfc1ccb324ca3126a51729493aa9a6e2cc9370a7c49946d59fa5c1c2c3a5e7e9bdbc599922ccc9a26934b91910ebd3254757)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, false), (93, false), (107, false), (111, false), (109, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1.main
