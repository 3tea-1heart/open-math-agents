import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1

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
    ClosedState 115 238 (0x200042000000000000000000000000000, 0xfffb0802000000000000000000000000) := by
  exact (br 110
(br 135
(br 136 (k 6 9 0x8e95e5851998a3c49d153360e3364a2fcb1564c92be629d0c54560e80d4c4cd191928cb166245cb59d933465013159a4cd5517e9999ac521e4e32cd33348723e1737) (br 140 (k 6 11 0x5150d0b9608c542ccf8e8c12bcb9648c932d3232d47612b433e3a8ba6b2529e5a913294cd19a8f5148aae66a11e5ccd68e1bcb54f52533e3b07) (k 7 15 0x1454ed0b4b5354551d4145a88eab2a6a6e9aa5e8ba3e4a6495a1334d57286a4c49c7cb0a6e86ac419aa95a6c29ba1a5cb158233d1547cc5305973119e6696f515614359633485cdc8bd85531630d6089d99a9bc5c4f97a9d97f339784dd459da8f2d2952f47d233360f01)))
(br 87
(br 143 (k 7 14 0x53d1d49c519966092547505a8b24a2a2693893ae66a24aa3946b932e3a86a2a435833908f304b928a5cb264a8ea0b31141294bd19a5e992999794351a4e2a5435155323b274359605293c764b0911729e5ea18bb3353a11a52ab4a332d43135a69624ccbe8a514cd28c97a73319b8a1abf2f544d386c04a2a4e33c53a6f43519435698226f4365864ae6d719) (br 103 (k 7 14 0x15b2751d1708cd4ce6224952855625e8aa2e91a4b09263114e84cd84654661acb0cb868cb1ece632d56338aba3a2e5f0cb15c7b2b68a86893b2d250fc6744464a2285558888ce42aad0d2b6866b0cb2b68e235514d65e2b4cba79dc58a024453a4646f34e1aa7) (br 147 (k 6 14 0xad1729b925226b596a6697f112e4ad4eccc10565a4a9d84a628ccf4c1099c4d820714e957338895a1926697a50c44adc68fea2aec998a8c44999225ac351d60932b1) (br 139 (br 128 (br 162 (k 4 7 0xa5334d32fc4492234b2c4da3299132b1) (k 6 15 0x9ca3d43060914195351e88cbc67214cb26448d314796729e5f6f2669ca7623ccb84d84634a94cd96589a65d93366a743052fb48a1a5ec134cbf48913505774c66737)) (k 6 12 0x4b5691fd452222b4b93066230499444cb29e322ed2d177112249d9bccc44666b10cb84a8298a322ed8258cf464a3a968a7182bb8ca13471825856f2e662262914e450e63339ba4b15)) (k 7 15 0x6f1695147f5da2a8096a872ce65a877716a9729c4449996ac12b6fe304ada184550598a8a89e3da721d1e29d154f5973713bb3aee2d52e16b134ed4532e6f5f20258a66538c12b48f32e6f4f15a28a735f88f2b6265cd4f11332cfe2fccb46d9cee32d45126912d52e262849a71321a96a3b4321a8eb2e8e0994e993154744ec44468fe69c354e4345d96b112bb154966f2f)))))
(br 95
(br 96
(k 7 13 0x13f1e51ab11175892e8c8694653ec524aa09374153b999374356a4060e2ae2e2c4894049345e9e9b1169990745d3645d0e26e8fa2c55c5d225a8fb1328256e4a56d6a99a9e2667d4565e2ad7d46e2e20f534363f1d026e229aa3a9f26636aaca962a820ab2d6229b4b4a8c351d47c8893186a456209faba1d335dc9c21a8ca057624e3e5062a448d29a89f24c8982845a7d052d4eab9)
(br 86
(k 6 14 0x39c9d132669697a8aa6a44cb0c65398288552ae40da99cd4bd5f4a8a7b4126289c552d5c92252ac421ccf29d52a48f24652346d1f23d315293189c042928ccc522232919390f11)
(br 101
(br 128 (k 5 10 0x4daa420491a2a9497a2313282504631bcab27d23246695491715253cbd7b09) (br 136 (k 5 7 0x9993e9d266a72f42450d67ad464a125eab244a3b15) (k 7 15 0x122cf26d1529c45c8dc140d2911455238c7425c8ba3d52bd08b54ad59e2a54e156a91c479414958a897a46a5244690ff054ec245294d45c8aa3f1d416129ca2425c8b0814b93ea9122ab21248a759e274ea25c87274fe448872444352252ccd4e13a9f13aa929ca58f90926d134762ac9)))
(br 71 (br 136 (k 5 9 0x20e84a029f2549d0c54881e6633725d1741d3625e3ab1) (k 7 15 0x20a611a42f5054bd3384a3b41052a0a43aa612711e44251321c9b5494a810b3aa32f84a4a82a3a4dcc425e4b9564fb3c979364fc54c513e9d848a931484a2ea52760e9107f548934f9094d5054e92f4962a1528724c9f4d475275055d92f4de66b913a23a912950d26c45d3689c9662b10a598a12272a2a7e9ec260e89a6a45d33504a508d5498a0d2a95e95152c265f01)) (br 66 (k 7 15 0x23e918da94953149d14a5ea36b91723cce4282a8decb0aa29ca5f570dc53a3e62a453384aa4169a0c1d138490946e72a4a5a0c5848fa8bc1e3a82b24a0a4645d235060f1909d8494a17a47e83098d91b89c041c489546129c9518c91d5c919a0c948d849c7f3e87f8490eab25c55a6e8aa6c4ce12468e6439363fa75924083e94e84b14bd488c52760311) (br 131 (br 46 (k 6 9 0x22a89b24a0c6448a3a89c450113964a9a4be82504818e8bb4064688c24a9880a94b52c63649e6e2c57271) (br 41 (k 6 9 0x11b123094e44e922c94448493689c048994ab10b223a4a868fab919247e328091b276121644e9f57271) (br 36 (k 6 13 0x325915844552341525394648caa41f682b0922b92c42ed925e89b4751358c45011928496288a0271) (k 7 13 0x4250111d2f6122a6825890964d34576a2a0a0258ce432502a0963251762453a5ea022447f44d631107d5752564854d4d1b4dc8fae63214b1b2e49d848b188909809c440992435152e51948962244bd2c62242602324529724ec25112c501388d422d8d5a46e2948744cb6404b136880d349ba1b1148957172911b484a2258ad4e23f)))) (k 4 6 0x26cb52f4c905acdc8127536b1)))))))
(br 103
(br 128
(k 7 14 0x2c4bb14522e91c6c55c4522398fa43cc441ca752cec4b52f56d1e11e3dac454ab54e4652d4460e233418fb343e88fa5e9112f7b25f454c89caad612ab458bc4c54a324bc732829ca7a98c6c27b1b97a469da737d14f6f0a329e5e8ca73615e99a2a4bd295762f58b09)
(br 132
(br 101
(br 94 (k 6 10 0x28c2152e539468114e519244390646d2e5195c548d2650329129754946730d2539424c839aa45e1fd1232a328f) (k 6 15 0x244992951914145d234764eb691f496168cad44c8975294653862e7a8ca266b5548f1f531494a155aa41964e8c87f284711ec92a328b25ca329d52c919250922262a92d4d2ac9594c91341e22c5))
(br 131
(k 6 12 0x1113e94aa12743e8d240a9a52aa4266828ea22b5222cd13a4952746556538a754b24152559a43094e5a9763a468a7245924e622c50a329d02248ae25e4394aa1585715044767a97a451e32a22bd)
(br 143
(k 5 6 0xbb47cbc51ca797a8c6497a8ec9497a82a3a0b1b)
(br 137 (k 5 9 0x5e98a2f5332f4ed051323d91e82c6c97c94275766287b5a97b11) (br 173 (k 2 3 0x47c9511) (br 167 (br 71 (br 93 (k 1 1 0x111) (br 85 (k 2 3 0x11d4c511) (br 134 (k 0 0 0x0) (k 5 15 0xa0c6d315465e9fa7299a3a91a328893392af4cd)))) (k 2 3 0xa344485)) (k 3 4 0x2f4c9434b5)))))))
(br 136 (k 7 13 0xc92ec5a98a214cb28cb555a363991f1d2c42362b51955cc5968e856a3331478ab0a1a476f60d8b54557274ee0e9115a5e87b27c8f589922a299aac589568f2751b488bb314b52f4fa2f4c92ed0f131422855a0ad4fa5ea0a64812455623c4ca4a8bc1c8d91ea71323c93f135885590e51c1ca744d9241d134648993a8db2576cd) (br 140 (k 7 14 0x3344c9445911a3ea0a528cd2950b21d32611973109952a768e99a989a44c8a93351e869c438a62790992b54a9da6289a04266a23890540a2469487b0905568ad3888f2ad6f46d611c4cb50d0b4ca4444e36928911b47f334bb839462948744d96c9) (k 6 13 0x2371d1c50d113478d325106488e652a8cad07356e8286a2a828cd21e4a49d1d8f849556a2a3f1d45505a8a261224388dc7525a78a63bb2c52a8e62c91052b4995290f39)))))
(br 131
(br 83
(br 136 (k 6 11 0x64b34d308cc9d222653656e760d6b9a65196689923ca124612c52125099abb0993259a8e92584c5501) (br 128 (k 4 6 0x17aa525e659a662c2452a32cd) (br 140 (k 6 12 0x424cd028ae6a2a08b0a4ab9408f21448d2f552204a36485d2156148c74628c92ecb52b53e378c59fcec174a5264ad48a8335) (k 7 15 0x47d254548ed44171144c950aa2a08d358c749dc548ea770d5c90d4d864a8551264b152ce46497a284a5b0e8111f46e4a97dcc9eda493a463a4769a27aa1a7f1d23b395550d1a71f46e8e4e52723e93cbe82282438f64dcf4a094a4dce49ecbe2e1bd174552549c4ca2a92a7c8acbe7709))))
(br 71
(br 132 (k 6 14 0x97a7292897a36ab34ca348e02bd47c9d0a0aa280d147f28d524a91d505115093a0ab8e9745521565274755caec44576cd22e28556475234bc914057a4693225eab2f49924622c5) (br 136 (k 5 9 0xb12b4589155594656b34d32f41e5494659a43aec285765e92562a2b1d) (br 128 (k 4 9 0x558fe69976a2cd52f11758b34a5) (br 140 (k 5 12 0x4963a8b91a9a97ac50a28fea925c9f28c698e851c74754d57266aed15) (k 6 15 0x5dc750d4549126cb110d11b9285098551454bd2c6828bc7572475361631d4368a544458de8bc75158994b39)))))
(br 75 (br 128 (k 5 15 0xc10498fe9961d4f22e6aa6a8e889378b8bb97c4c65a946598b09) (k 6 11 0x21264982464c19c8c128c5a9465ed6c4249b559435188b142959288884a05374349d4454260aec314d32f4bb848c908b8ccd62627e97aad1b8ec544d8c94894ab1)) (br 63 (k 6 11 0xfa8688e888d6bb2231517a6599b0108e11c6f5192665c7c50952519625296a3150950572172c5454b164855a1a9191c6b172a2a1a535d880a2aab28d969f) (br 59 (k 7 12 0xb7b3e28c9d2b49ebb17627c05151bc475275d9271f2125145b28d325a89bd6c5b1ac2d43ebb24d1fc38c516abb1592d5768096c51d8aa347eae44c7d226995050928f2f0e71f338c517751274b12333d47e4e9f) (br 55 (k 5 9 0x49abf151270147ca296a16a5326ccb0b65a9af064263e2c4b5574ad305269f) (br 51 (k 6 11 0xbb0bb2c9013e8d68697c3ea1a4f04ea1a8da0c5f5d92665c7c629769ea2a8f935444a52236b49516a08c92e4fa2c54549c2c622cd232a0ae4c947d322d217c8751a8abb32e129f) (br 47 (k 7 14 0x4d53f2de93a7f514f49f89eb7abf010a32467eb7c542e4814351b5d9268b9971f1768f9111458ea5e88c254113bc1a828ac948f9469911162976b59f91540547cf8b9404a52b462ad42d66ebb278a8b153d47e4e9f) (k 7 14 0x56aec26cd3136aa93a5693e2a8084f5dcfc4e90949d1d2466b5d92665c7c58a825054928d9288a3219ab12e4808a32ae22c532c35a8abb45911244cd32c1ed76c92e4fa504244a36291291a3ea0c6462a2b1118265c053218aab324a52e4a28d6bb84884a9a2650988b1488aed6a9f)))))))))
(br 139
(br 71 (k 6 11 0x62aacad13652ac40bd97c26165293a55b2c2da16c12ec568cd244a52e69e0fa529734fc58c5294b914a88af4cb2f90ea7) (k 7 13 0xcb26d3718262a2a49a165f1bc4e8e6404b12ecada29569ba374f22a4997649d3785cbc8d9965153158c56a4f432235b16f585452f8972ae4ecb9f91b4951120285a8ecb27258a0288ab69e21258a2b3d4dc52c049ec965e4948532c9b97e3ea709ca4aa74ca222223da9e367f1969b8cb19d363f8f646d1121646ab442c9e37ade8f916cb1ed4e87))
(br 143 (br 71 (k 6 10 0x105264a6a0a4cd3c82a3b13099609968711998a273710989886e1e9f47172568cd244a52c48cae69e0a632913094e4b140716202a32ecb924acd32d0ea7) (br 67 (k 5 8 0x16ac12b4cb125849728c9254b49cc65019a85d9931b32e0a272a332e3aa7) (br 83 (br 147 (k 4 7 0x24b094352d1926595b054d51d) (br 167 (k 6 15 0x5ea0a97932baad64beaea35345cce44e5315ca1266c94928bd2029997a0b1b17a62a728ca0285172ad296cb) (k 6 10 0x139a2c647d232912329cae49295a9ea3282cc4b9a32177b9a7b2f414bf0905f519971d1735190a6585ea8c5ea7280a64cb2f9054055b8b))) (k 6 14 0x12c5723b1353c5dc5aa665ea684257258a664a494f64295a2e5827711d1055c9974fabe1c8e8aea990989a9f471455c91998a27371314260a9aa3b27)))) (k 6 12 0x4950d84a3258a6421d3e978aaa124da66c515d46d9ab12f5331112584a3210250b14bd88a1498a32868c94650dc3832902914b9094353146511559190c52d6228ca7b3f9bb2c53c9f8c96285a22ad))))))))
(br 128
(br 92
(br 95
(br 154 (br 94 (k 6 14 0x41c2dd3a3550e9b9315e5371b81b945190690f364361fc53174cc2dd3b91a2a83a628b262509845b8a18389d58e5f0915aa7) (k 7 15 0x48d314b4ce89aaa842a74c1b686b4c4c19e9399693123d192dd5aa512f50b4a29ca11426094465466da58525306fa4c515aea7a2695d4f5192e94f5165a7516e4c4ca644ad5756d3c88fbe88aa3d7947d3149682274852946d5093996ac4aaa825e55547cda2c4a52686d074a5be942554a19e8a7a268f5e489c7d5ad5)) (br 151 (br 84 (k 4 6 0x2e2b2af49f22a4f52d52d045298329) (k 6 15 0x1166ca7455d1752b7c2c4758a9155e9aa9fa462f60e2f4be15a2fcc55f9489da12852754a4b50d60adca08ea276b232c8fadd7a6ad454b)) (br 148 (k 6 13 0x11f37c32cd53062e3390e44d319b94e9b0df46d4a4b582a913f47d5b52a46153756944f4bab2a1b894944eab66260adc9b91f8b917c29454ee7e4264646cdf98b4cb3aaa9da8a89a3f19) (br 139 (k 7 13 0x2aa8cd941455a9e8ad3688de5c9b8af3f5548f5e86d23683a6256af4d341045304adb285ece4ada0a94aaa9eb6a8a898a10e85a11260a6ca52e844a6c912bca15e8216dabea6caf24495294da294d32dd5ad51073543f95edf698df224a541c4494a8f4d84d9169d2b56eb1) (k 7 12 0x48d0913ba993b53d33348aebd11b215a65b8a52dd362e22dd0facc954f4cd0991ac44966ea5a7a87a7e99a9e849192daae95adf1433f43c2cc1e76d520e8fa6e55d0f4feb255d1ba790753d3f84891a373f1bf4f2aeb0cdd0f0b23554298c1e7741)))))
(br 105
(br 131 (k 7 15 0x5ba3ed52f48ca1e22ebb9a4d52c69e23cdf29e264552584a633517a574992c53d2744796ebd9ad64a7a8a84a63531625e9aa23298a3e96d1489a44bba9f7b22698c3d579ad1ca792287aae132afc7d19a2a628493f1fd1f13258a9cdf8bd0415d360fe479cd6311e4a97d6e5d887a9e47af5352650f23) (k 7 15 0x42d374e5434948aa9c4c6869b9438fa262654f170a2a2a98a3e6e539452369ccc63eb729ea0a2e5592645e4ab5aae1aa8f5691548d6f0f0ea6aa6a23c8720ca72c4ab36856d0994a2e9b2b71f44cb73d8434adb4b0b293549906a3eced0b5dc43d1fa3a175b448d50da3fb1a87cd48fc5e2a1174ed36458895396e55ac4870ad94a0662df))
(br 85
(br 111 (k 5 10 0x1523fa3c6a982b9a6c97d3c4d51743d2546daa66c1c4c8969d4a59aa5297b2ca7) (br 131 (k 7 15 0x495394dc694874de3298a4b3526a9ba6292a374b1199aa6292c3c9a93e58cb434a43cd58f4de3298a5a8dd1c92a5a9da1e4951b6a9974109b478ee26d0e5b89f16c52a1cff230bb24d1e3b94e5b826cbba0a1d193fc5c4ed6e4f94e23ca72de6e27ca92df1f2f) (k 7 13 0x1134dc2a47f478c119d3626d350bca94648765a2646c4dab49953c5c2bd3f2668f20e6e27f37539960ee41d052329c53cde5eb727c4dd1327c87548cb25ebbc4c9f21cfe25e8f6281fa6f2544ccb4d8cb26d6f0f)))
(br 80
(br 94 (k 6 9 0x26c6a83aa8c93479970709d20c43a8e0e41d0b4bd967f27647c9b5188f1fd3a3553148adc4648f839325b8f64b5399894aa7) (br 106 (br 134 (k 1 1 0x10f) (k 6 15 0xa53050727683a5ea093b9188552cfb3d1232bc7d9ea6a1d2823eac61f676898b44de7a9a8839f63291891cf5350ee7483e34505233ed748fa876d137505239e9343d98291a0ecd)) (br 154 (k 5 11 0x24d82529767d4b49694a6d2741b58262976690bb304fa9e8611fcbb29d2d36a64b1) (k 6 15 0x1f582c4cf5395150d035926c12ec7d9eb1aaea1a990456557d66976b1045668438a21ab12baa73ad40886a7283aea42a072a206fa32cd22dc4f50a9cb64bb5287f15ebb4cd0491))))
(br 87
(k 0 0 0x0)
(br 135
(br 50 (k 5 9 0x6a98a9f10e40932a08c5589aadf15b42d0648cc5454c14d9313160e659315163eb7) (br 45 (k 5 9 0x23c418fe54a1662a7c930834f94647b2c6591e41a0e4c63eb7) (br 40 (k 6 10 0x8c8fe8598a9f1063fa1c518568598a3fa3c930671e51e458fe838c542d3ecb10b41a0e479318f996b7) (br 35 (k 6 11 0x871416f9629b24c4ee6e55541ab90e83a7c65a0ed5a168fadc4e89a968459ec45949292ea8250493254a92b55928d020fe5ba7d0b2549332ca36a86fa2ecd3156279) (br 30 (k 4 7 0x439364ca3c6ab7ccb20e65a3eb7) (br 25 (k 4 6 0x20e9da8c931523f98a9f316bbac6b7) (br 20 (k 5 9 0x8b9364ca3c47a8e338ee3fa0ecb0ea6a87719d8751e524ca7c41eb2124c198a76b7) (k 7 15 0xcb2c4d5364bd16e455be83c645e96294cb428ccb2de52274279453dca6e24a6b2a094124493254a92b4a356502304d9528df45cc55889f28d1942c9daddaa7908a3089f23cb74c89bca50b4bdbe2de2e3050713647a3e83adc47b2c9327622a7ca33c8546fa2e26c8fa0eb724e82565414a5174ee32494df9688f41c529629b24ca314acb0ee47a9e8999683a7cf21f))))))))
(br 140 (br 50 (k 5 10 0x20c41ccb9f89e3fa3eb720ea71298f91f3160e9f132a089b254ad264a32ddaadf) (br 45 (k 5 6 0x26a94c7ca726a23f354198b59cc59dc1c4d54141a52df) (br 40 (k 5 9 0x53e6a94c7c8fa9c47a3e6594f170cd6a95348d3b50d6726b1f41c1c948c19aa822ddaadf) (k 7 13 0x1292464ee6eb726a9496ea70ad528834dd69106a5305235bc5c6aa6a4d55348d3b50d6726b1f41c1c408a36a8d51ab3550460ca506df11f5391f5b91f4f8c16f8cc5067e2f8ad46d4a8a89bcfc4f23c7f47d6e0d24cab26aaa6a0a0d3b838996f8f427c7f83a2e28d6e1ecb74554e35535505296f82dca7949d4810df24ca32deda2dc9524d9a56b54f247)))) (k 5 11 0x3fa7e9789c9363b95a83cc44da0e97c263eb71968f27e424afd3e3e9788f2660e9f))))))))
(br 137
(br 135
(br 151 (k 4 6 0x9f33caf2fc6698a1dd9655d375fb7c3397f33) (br 148 (k 5 8 0x56d35572fc6299a6999e55d8f21d7edf354a3a66cb) (br 163 (k 4 8 0x625799ad34b0b2cd50aec666a98c1d57) (br 166 (k 5 11 0x2fc47dbeaea9e99cdccb2629713b96a7a9ba630755d67) (k 6 15 0x2a60e5fac26795e4dd8265cd4b59374c60eb113783af432e6ad555c37e3298935999975905eac25fd3d6b354df9aa3e96aaf53)))))
(br 105
(br 148 (k 5 8 0x45c5895edf1bea39438b90ecf26e8b99ebf19a2fc974c4cf588ae33d3ea7) (br 136 (k 6 11 0x29c872fc14eab5165a9ca630755c515439aa76ab97398c5c14e43cfcaf17653afe2e4fcdc2c58a678c533d4e11aa92c4d55f95edf) (k 6 15 0x13158ab24c9aadf29e6fb3c28a4ed3d3f4de0e5797e8fa7213ab133dbe6acd44e4d93566b471314653955d5a28b354c458cde0e2fdbe23ebf41dab17)))
(br 140
(br 148 (k 3 6 0x16728a99c5d5351d37) (br 139 (k 6 13 0x9fac69ca66ab08d625779aa76b2a73611779a8bb614a55a6ca9ecdc2b667cd5955f51a408c54c94a4d53b4f452cdecaacd14294c15fa0e305bed5) (br 163 (k 4 10 0x107489b26aa8b354e5372bd33) (br 136 (k 6 11 0xa28ab5165a9fa769c85f9ab655d5355166f072bc669963354e578d55757edf0afcb686a4a7e595779aa72cf) (k 6 15 0x4dc5eab26a85591eb0a6e3173e912a69bdec9be34d51aa5f997459ac1caf1075e88f29eb7aad4557e6a28b359f935acb3c5145fcde6a409aadf)))))
(br 150 (br 148 (k 3 5 0x52cdc4ddbe97a5cab) (br 136 (k 6 15 0xcf488b63fa8a2fef74f20e67dac2fe8a2d8fedf4cc17e45da69eaea6626cc56f88b574df4cf126920e679694d5be790bf32cc13cde40afa7aba6fa5cabccaf29920e9baf739) (k 7 13 0x4fc549332f0b12a6d2d4b12bca7232d33650974de5f532a654af29caf458545839be2666e9f8cd51447ebebda874f0ab53cce5f4d10747891635335597927ea72f307a28a7244bf6346d514df9ba7335))) (br 155 (k 7 15 0x14f0872955abb27c97a7e4d94a5885f5da9caf09126c9f6295edf25e8fa2e4b89ccbd5e2b4a54d4a95d9b26a9622c49f25cbb29d8a524a9668aba66a747d7aa10cd5390e5a49119a6ad160e57aac9d8c195cbb47e2e2ed835be9e23d072bcab90c16d2e479065726a94c7dbe26c8895a6ccd44db154e3544c69aa2c4454ca666bf) (br 180 (k 5 8 0x8ba236d14a94a7aa93155109741e5e62d115e62e8da524a63f5f) (br 185 (k 5 11 0x31437c47ab92e83a9f5f23e41eab3526299c44559556aa63172ab29) (br 190 (k 5 8 0x2a32f4446ccd52923625e5ea799e8f9298b93d4d60f5f) (k 7 15 0x10d0c597a2a9da3699a1a8fa34838d58ba668da3ea10a597929514d58b9174b92945d4e37c97a9d0945eee46d174d48b94f2f83d5453e5e99a368f9514f62e9492f1aa88a535723e98ddc6ac5eaba512f47d298bb4ebb92f54d1b83850aa3175deab9b2ae2d6a7cbd1b47d33af945584d58b88dd562215745d56539114f4346fd565e445394f63699a3e584d58b95b33e5387)))))))))
(br 132
(br 95
(br 151
(br 145
(k 6 15 0x41c19f4d6ddc75b8ee4b89d2ae0e7312e8397d570839cd3ac78e37724a86aaf630913652ebbaaf4f12eaf)
(br 165
(k 5 11 0x1cd4f2be3e50a628d16da2aae99aa535314629970d)
(br 180
(k 5 13 0xd541f162d8a138ac66f90665d7c4951a9e8d986897294a72857ab7544c5)
(br 185 (k 6 13 0x32cdf41d6d0cf4cce6e38be5b6c6bbadd350cf65d7747d6f4cce641d7732c96314beb18df45e9e25d5f5f) (br 190 (k 5 8 0x578bf4d196bf8be57c54244b7a08e265b3c9ea9e0d63e50a1aa524a8f94b07) (br 195 (k 5 11 0x23e915ecd94cd5722a5ed574cd5221acf6ad6f29d3341d6ea8a6b41) (br 200 (k 5 9 0x16d53cb0a9eb6acaa2aa5514d494a1a53d2e8d9b35f) (br 205 (k 4 9 0x16b2cebf92e732364b17c57e378b2be83d8caf) (br 210 (br 153 (k 2 2 0x5fd4f) (k 5 15 0x11b504973985a2946e20896434aa2f9413495e7f04c68315bda449a9aa2aca75e8d2d9)) (k 6 13 0x29a2990617865224c5228e2b19be8d14a5ea6aa116741ccb37d63af8e24a51546c8dd3d1f41d52455315b5615250d27a86adb6741c398971f5b840aea83a3f15a8a6b41))))))))))
(br 139
(br 106 (k 5 9 0x2746e4694ea444a922a512948af45592e5d94a893642dd1e2de3eb1) (br 101 (k 5 8 0x275351525046948912bd17aa1021a08ae274d2bba94d9) (br 111 (k 4 6 0x23446a94a115f949568dac4c5) (br 91 (br 88 (k 2 2 0x27b1b) (br 148 (k 1 1 0xa5) (k 5 15 0x23c5946a7a4eaa495285594d4c5236bd11aa50ab5e9b262d94a293d59e3669))) (k 5 8 0x2156d57cd33145894a71236b0898d151b2ad61478e307)))))
(br 143 (k 5 9 0x2deae83dbc4e533a6abe5eb54a0c34399a66289b296ae3b90e21d4e4fd6f29) (k 7 14 0x1234d4cb24a8c8d52ad8b5be46316b7c8e9a2af234c68211eaab556f5166a2b75f52d4194cfc55caba6aa21fcab55e72a49aa294d55a42a4c58d9ab552ab1524a536932317a9ec65319d850c6c52ede5a4d5b3aaf232371514bb7aae55a768aa8b31a08a89229da96abc8d31455259ac1c9f8afc6c6ac94afa7f29466764a66adf))))
(br 101
(br 140 (k 4 9 0x20e8ba3ebd10745d1f5e9b35d2bc6fcf4cd) (br 145 (k 5 9 0x11767a5e8f8d583af413e7f21d6f8391767aac3549d2ae0e1431f41d363badc45c875592eaf) (br 85 (k 5 15 0x45d075496e3f98b2f43497c55314cc52d3350d318babf354948b94e5bca499a624cd319aa5355) (k 4 6 0x8faf4a919a52a6a4ca1aaf))))
(br 98 (k 6 11 0x13b0733d2923e8ba0ed323e47d4f4d85957b392c5312f2b78974e9573583c8c9da4a9997d1cd5308f83a8653af2b1aae6a26b0745d1f5e99b19) (br 77 (k 4 12 0x10704d6468ba3c9d2ac978394ebd14266adcd5) (br 74 (k 4 6 0xa514b4d50aec50a525bb34d5) (br 83 (k 6 15 0x19a176579bf4f59c9aa5f0747d0d5092f411435bd6751d3f4d50b45d1f5e95e26b0747d7666c645d929669b2d3) (k 6 14 0x1255bd7a55b3cbb2bcdf1bf431252471b5bc9d0874796eab5e9b208f91a4a8ba3655af4d9699620a355af49d1f45f156a55d99b07152504a55d99a33cb752cd3588b74957b1f)))))))
(br 102
(br 98
(br 148 (k 5 12 0x32c4dcc5634ec6fa4a54a1e67a2e5d94ed313e5399eab23e8b99f2313b5498319) (br 136 (k 6 12 0x14f4dd3345cdf20ea1b3ca724a37d33494b5a4a99d16d249712695e455a4669d6469a474927e2860e678cf54982baa4611aa13064b19) (k 6 15 0x4544e94e7911721691da4f2cc9152c92554923a4b2a0a796a4aa91a71252545436fa48d17b2ac42c55669a46456924954534d6519)))
(br 101 (k 7 15 0x2bcbd06f1dc8f21ca78b8a95ba0eab17aa3a8285af2a4a532d1414cd1f5b8a92de2e2dd1783c8c15694abe2e5b9be48e0f1906b28a6aa5255abe2e45c67a3aae3b9471dd572f4fe6f9574fa0e1ec5141ca509b47e668ba443d94a83aa56f0f) (br 83 (k 7 14 0x56549504790678f7415ea22a908f46ca154b7211aa9d48a1c4af2a4cb5292222e8ea11f8d91ea12257a52a531916e5784de768586f1b435623a88ab7d5745ccf41e2222eb9a6e8fac47594b4c8caa2699365b8d31fc8d11e42d65494a445e0e9b588b1294bd37d42ab) (br 77 (k 6 13 0x444d5296f211eb1b49e421679879a658c69cc66e37cb7a1852cc63f2946440aa4294613ca3222eaca9244b7c9f588b155952444a56088d444b13555e1318ba229dc1d7aa1) (br 74 (k 5 9 0x1316063f2941c3490311354a51aa518a55d95255852a3c6ac7d5ea1) (br 71 (k 6 14 0xb74648caa44c65288b4c1772522e0e578b16f99e27aa4a630755c5760e57cdc839076795e8b4ce4610e9bc8e82a38cf43c2a64b0797846a8669286492247929642a3f192225eaa62ea1) (k 7 15 0x1be7755cb70a157a1e28dbe21cbb418b12a56f370a9878d51264f95f2969a321828d1a4a5106b1354bd50c7c699528c83faac1ae324eaa2548fe51a1cd3156cf0a58c9523f9629f2ed422329f28d1307)))))))
(br 87
(br 157
(k 6 13 0x50b04b134c5baec5897a69a6ccf1934ccceb5afe4ba1e0fd678ba6e14c8ad449bd7c9b92ea922e7f9788cc952d4a496c451510e8bccdbebf12e29486ab57e2eda65e90d53d9ea7)
(br 152
(k 7 12 0x2dcd30d350a3c34e6e4e92d43cd3a2a531f0a14d5296097a58a6c8b8a992a724b50d0a6bd889114e52f1bcce34d514d529569375bd294358245d3526b294b52545511435bebf0ad5f9a66797aa72469697e378a929556445414d4a5a2a1a43cab2fe52cb)
(br 172
(k 6 12 0x43d0d4644d97eb111965962699765fb540da46a3d43609a6679112948cb5446a32c137d7e354d32f5365bd6127487a5ed56594f4f)
(br 177
(k 7 13 0x91982679a45e9aa7d25abca321966922519b48b4db47d2973e265794671a6d0cf919378ba329117e6599e7f085a84bd2c51e699235fad659d970f0a529eb3a8f0f2dc87cbd96589a645d2f14aa75d92f29494ab494a32d532d7e21e2a5795265a9aa5252b2d9f45)
(br 182
(k 7 13 0x22f6f1964d97eab14134e72a48c18cb549ca669692d43cd38fa876109734d7e4d94f0d2724e52f54892a72a9a694db28ea21e8caa4699a8cb2ecbf37d2f33e2229a56afcab42d0d43d2d4654a14252c64916a86aafc9b29d6345)
(br 187
(k 7 14 0x11f26ca714b4e533979bebf1235bd56b0897a4a9952539465aacb06d224a525cb4a932d14a6ac64465aaab659626991934d0f29a4450d2055a4654acb1a686a9d9e1aa7729d762b4670975494acb3557f45)
(br 192
(k 7 12 0x23c4caac9d3550d22e91a5f8d222a691947d237b162508ab434d548da45f996679fc50936659625e99e55a8cb09aa9ba1b0f094a6b0f464529432d65962698a129d76294a1222b13557e15a52942cb29d9f45)
(br 197 (br 162 (br 103 (k 4 7 0xd343c6b0a1a091721cb78ca1ecb1a6a7) (k 6 15 0xdf4442244b97e46ab49ca9aa58b90e539511fececb2c48ba3243ace5f962d522ed311e539115f9aabb0a565936b7)) (k 5 11 0xfa1f4da4d5234bd223fa1f1761c435225857f87a5c5d88f4bcdf43d7f3714aa7)) (br 202 (br 162 (k 6 13 0x11f26c37a5a8c9565c4873552e4a51947d4a44b2cb134c9ba9e97889354a58f8a553aec568cb354ad4b8b1448d552afc1a7295694a1414450d4d55aa123ea5658a3b4d4ecf) (k 5 15 0x2949150a3d4347c9b2f4d32c4bb12f4cd0f9bace4be2e4bafccf2de5693a465aab0b2c4b99ea7)) (br 162 (br 103 (k 5 9 0x46442d5a58b4d0f1ac4ba32469562324cd05114d5422ad4acb1425894a94a1aa7) (k 7 15 0x46ab4a50a6dc4534f5520df0f464ab4c88d2ad3a25c8b90e4bab54247d2d4a50f4350b4654acb1568c97ed526a889aab123294a6a8bb4c8b8a18f897284a5539113557ebb23e294ee0de7b2aca525d962c536b7)) (k 6 11 0x47c9bade86afc9b32c69976678d5658cf539f4304df4bd7e6a8d5659a65e99e9111e8f8ab5bd9637d7e4354ea5)))))))))))
(br 82
(br 157
(k 7 13 0x16e6fcdc55902232c12dce66a88154d4517a439beab1ccd5509122852b07086a85826c97a9b15650a3225a8cc1c8ca6f175d9622aca15ea9c5baa28c9362dd1b5489cb54568d6ab2748396e97cdc5bc6d318b9394bcad3069e1aa55a8b17999174b5190a18cc6c435223f93ab72b54e26e98c5d2d4a51b1352cc55bebf)
(br 167 (k 6 15 0x2a5512469ba1ea99538fcd5431194b50f2326fa1e9ea6299a5a8da5eab11e6faa59622e8fa9c56a85764348d9196a95b1721e8ccd57f45) (br 172 (k 5 9 0x273414d50b4351b4a51914332ba55d486d469a284bf60a7331) (br 177 (k 6 11 0x21e8ca0ecb33cb12ec465558b935bcad641d1b435be53afc839be5f94eb590f1571b94af237d0f4a66a4a45357e50d045e9433726f0f8b8cb1074e62ebf5e64731) (br 182 (k 6 14 0x14111ba0c8d172824eaa735142156366fab8a6acb56b3a5051943eea43e9a4650f2adaa589191579c95b1729254cbd7e2fd194b57745) (br 187 (k 6 10 0x152a1b7c7d29d6b2a31748ca6aa64ecd48394e4348caaca914eb7659aa5892d5d856c5d2d43d0d4657f45) (br 192 (k 5 9 0x13519e5357e589771717e5896e6a99edf17e43dac143372a32343e2e52c2b50d5fcddbe96ad731) (br 197 (k 7 15 0x43ca725a8c94e5490d46556cb0a137d6e55b54b111f5694ebb1394a4a965d354662ebcad65ed5f545be53afc25e8da0ebaa9ac4adc4a936458faa927b3550e8221f574fd5b2b79750e2e43d2db58a1ca44da8665d04a1c5dbf31) (k 7 13 0x11f52ca92b6a9a53351962ddaa465765fd1415ab71dc8f37d962ac956796214d8becca6a6f3337d7e1be8bafc3c9b2ad32c5f9973513d45d335f92aa954662730ab658a7679764655136a56cd57e252b714e65cd55198a1c47e5243d41918a1ca56f8b85591254b2cd92c45362e9aafe8a9b)))))))))
(br 93
(k 0 0 0x0)
(br 152
(br 67
(k 7 12 0x2a46ca84cf0a90d65399e8d5fa5240ab44d55156b2c3894d509124a4895692965af42ae6aa896ec116e565390fe89365295e92a5686f91ebf29cad5485eaad5306ca34bd2b66aa8cdd0d4a58237ca72ada69b)
(br 62
(k 6 11 0x40ab495274a134cd90d94a55a44942bd0f2248e2c517a94b044a58a6c9a643c7f156478ff0747ca75e86fa5d6e41cb737d829b)
(br 57
(br 77 (k 6 14 0xdf23c47aa44948b5760e8f97e6fb14445354a58a56adc88a6aa0b642de4a99a9ea385766f3b2ae0e8f9be8b91f94b049da528b956d322e94b2c364c15b8fe2dd2e2dd7ebd) (br 101 (k 4 8 0xa2a5286c3d6915a5e88d54a6b4152d2d) (br 98 (k 5 7 0x47c3b92f4f11b45ad683d74c8ad250aaadf26e6fa3f33) (br 80 (k 3 5 0x234691d4c112ebd) (br 74 (k 2 2 0x544c1) (k 7 15 0x1114349d364ca3889325d5a23471608ad1c4c16fafc2b4df1fd7e2c4ad5b98238c1c2fd5a5b93a4f9b2519827711a2ad5a4e8ad588b71fd7a608ab679464b9be8317a89025d7eb72a463589821452d5e8ea8f))))))
(br 52
(br 77 (k 6 12 0x1474dc60a5c87adea3a7ea1996b7266305114e66ea7a7ebf0d32fe529cc7ca78d5cdd45928d332e830728232cb7878fe69894af4b7304d34b929515375fc5c1b53d4b5625098a5696e4a52d60996df) (br 86 (br 111 (k 4 7 0x26e8790db1a77294d4a1) (k 6 15 0x28e8f9849d2c56e1bc716783633cbd32d8f69483d8c031c5371b9292f48b412825316d88b12506ca1bd1a8f88d9a9625e96394c5d33)) (k 5 11 0x2849d5e9c427a96e257e4e9b25e9746592a679424b946559522fd63110ab5f8bd50996c1)))
(br 47
(k 7 14 0x2b4c510d19449568ab5498a4cd1760a345f9a66796e60975291522a66a949d42a4a1953295692a21aaea3f292358a810b725d5614c89364c52b51e2a50294af4252a96295a6c9a6102a95f8c528cd95b84466e8d54c8f43529608b716e8f2045b94eab14f504a78396e8fd4c5f96ea3ca57a9b)
(br 42
(k 7 14 0x1434137c5095b172361828d3290286ddc30622ac9024bd2358a6a2fe829488d902a9365295e8bf32c97630d3588ea4697a0caa91e50286d3c2eb3215c5a2491ba98b14d48d328c52f502868a794cec2c51e23d1a3a86ca3d7a18a6997e96cdcbd26e8d3285766ec532cbd4088d204750b788a468faf44560f3ba989a9b2bf32c88a8ec5a290f5044bc8cd3948bf37e1a9b)
(br 37
(k 7 14 0x1074dd1f15a5f996298c34f1292a57e23c956c99e2b57a2f54265d041ed7a4dd692f4ea2a47f25d1a408cb94c5c549826588fa5244ac55a50b7d3323e26ebf13f2b8d63fc1c9ba7e9aa470f2531f9290720e69cdc9f2fd1fa784796ebf20ecba091f998ad32cd3304bf2de2e06d5f9a662ac45fa042852d589565b8f6659d5be9b)
(br 32
(br 77 (k 6 10 0x11e1fafc948c2488f2c52b46295a65aa4d912d5886554cab4351ac106f87a3e8394e1b307444cb5f96ebd) (k 6 15 0xd92a4bd20e9b897a3683d34ad1c4c137d7e37d8a13a8b37d9645d4f6318a5eb6238a2260d3c2b4715f85b952bf41c7f33ca325d06448ee152a8afd2a628b73154f3b))
(br 27 (br 77 (k 6 15 0x9312e4aaa4a10acaab1748d353c92d2b5521ee52c513b4d5292358ad336428c9162942569b2b7252cb0bf2ad0f5a52d11e96ab56223d1746b049298225cbf29d5214f379c8ab6ca52bd) (br 148 (k 4 10 0x6291a1a8d982bf50ccb29d3b) (br 94 (k 3 5 0x47a6e55aa45698ad9) (k 6 15 0xcb6c88d3cab413ed988b12b2ab29a8f2c5304a919e5b9825d0a16c9527508f5f9825256956535445892a58a2ac6523d0d0a204d243956ac45f95262ab281)))) (br 77 (br 94 (k 6 10 0x43c83a3e5388b8d653c1d7e3056f3717e5396f6f14111f254560e2fd154b54e5ba3f5315d4f565b4965aa8b750e8329) (k 7 13 0x711624b8da8f2842746d4b4935889750b7c14624ac67248c58c5c6fd6446cd4f244496ac5522c55315c9f1ee52c512e26a7918441c9288a458a315424d5114a55ab711a88a82d910788a8e8b8a9a0a6a94b2c468df06f6fa0ebf58b4c43486e9447a1b915a455cb447ab56211f3754cab4351ac1)) (k 7 13 0x2fc2fccf5e55d83a2c2dcad3057f1718a5f996a71623ab7c235522055a628c52fc56b4d62444b16084baa4d92257b4f17e53a2e6f8ad102c5146b1162999bec12f69f7711753c35cdc94d6d7e0975696e60afd06a18a0c6c5fcdca0d4e0e0794a48956952bf274a117ed92a694b3c509a6b4aaa96b154f3b)))))))))))
(br 95 (k 7 13 0x41c67354df3045e92a2dd0758858c1cdf5492d608971be6d0d6c111de4539194b6f39d15237cd51aa65224d647071244b75e925354b76c92a41cdf548549ad820d244af4a923d54429070ac536a84492ed52a5be0ae9741d6e2348bb5582a111945e0e2349f2c62a9185d2142b85eb74b88516294b7cda163372ad2960b1455cb729e6f0d) (k 7 14 0x21e6b1f50d20e8b92e6fa9a54c8743532a1083d3d3f538fe4f89741e1e4644ba0487a32734a49d6fb14d93546fa1ed310f45ca6a4a8b8be2c62a91cdca71329294e8bc1caba8e83a2f436293f37daab714f4fc6f838ab25cfe41e1e43c6f4dd435b9074b441e9f372dd4ebd))))))))))
(br 131
(br 92
(br 132
(br 145 (br 108 (k 4 8 0x6a9633b4bd254c48eacaae93a98d04bd) (k 7 15 0x2630d2771d292989394c6a24c5451c8c9354bd26931bc9172f499589570ff45309394bd313ac7c5a93e6996e34d63471394bd318fa6a8909b57ca92de3ea3a748fabe3f869d8c874797b5149d2d57e23e47d6d3ebb142698b14788f4f96ec5)) (br 160 (k 7 13 0x5b672c8a322c34b50e7b1f46c2f4c9b0945c4cc462632a48b1545152d67229ec6c5c8728c58aacbd9e8bf61cd32a3712f4ab93c74154bd17f8f53cdf57e7a2eb31475398aaa2adcec9e9495753d8fa1a434bf274ab3262a1573d5464f2f22a2378b0bea7d0e7aa4ada2f66335) (br 140 (k 7 14 0xbd324a8b54284c5adade49cc55cea24ed256c89faa3395254527343286a4a73278f82ad3ba8922816c5892f5919ec7417662d85519c91d52e769ea6347062ce53b2a33d8ea62103394757d5e932649ab170c92f6625c5224c54335) (br 105 (k 6 14 0x12717a478fe5b94e9a9932f25f53236a791397d1c5b66a9c9653253598c5c1029ea84c9b09622d6e2a892f16b394f7224bd354e53dc38b9cbd354953dbe85ea4b3d2e25e9572f2a2b896335b4a4f1d) (k 7 14 0x932c4c513b4bd1d4d4f226335477222e32547d1747535be92f47535b98d54d49ac76d2bf054c75355fa8418b1d2653535696b522a58a3e4d5255597e50d351264d996558ab4fb169624b35cd93526a9884116cbf97d2f222774b54d2f45c92cd70e495355449ada6fa51d174bee64bd4745c8a98a92cd6bec9)))))
(br 140
(br 138
(k 6 10 0x13b54c98a76a70bd1a4c998ab35d0c189ab24fe6254491305319db7d25226324a79dabb4716527d0d4e67741)
(br 108
(br 142 (k 7 15 0x9b18b8bc7d0f27e5e85b8fa9c671dcb19367f14e5a9261d542494b54dafc4945b4285ba587116e3e4da3c2d8e20b4432c74b26e76182b522d253aa7c5b94620541304fa505695c5892a2b89d4510fa218a2812954248860d75514f54531260a7b4148ca2c9cbea8b398f850cf49ea15391425fc7c9b4796b5761a2ba5396aa091352dd5c52baa0aa25d0b52ee75393066287) (k 6 8 0x27a56a2e9dd04369d48f96750c92a867647cad9193b2d61ad528248a624f539515259d89b2fe46bd))
(br 98 (br 100 (k 4 6 0x7b2768ea469f13b475464f94edf) (k 6 15 0x5953b54d230a78fa9e3b8a316d1e3f93e879be102a76989f97689a7ca745d6a1a63297ba555c74ac9a68baca5aa644794e262751745091e539a6bd2649f6f87b27d535bd654f45d1a498af66f35)) (br 143 (br 145 (k 5 9 0x5444dcf4479a65f93e8908b43ae28b95c6f9926128a9aa727529ebb) (br 139 (k 5 8 0x14b4fd5b2e7472e6a595f5cd0e57d1f4f1aacd14b43b766fd1531) (br 160 (k 4 8 0x5145c5b9c6971a8a7a29d3dc197b1d) (k 7 15 0x43d39bbad74f1434516ba7cc4a59835deba2969ea1d271ced617ac1a9e9e29cc9308c7dc4876e4b5af51629e9fa86a732c9526ca309b23d6ba79fdbe13d526d6876e5355dc9ea7f83149d08d5c698d44aca9edc56b1d28a64d7ca7a8a17b5d53c8b2bab5b2ab58ed4c6ee8a988a5a1c69e0c53af63b47)))) (k 7 14 0x1434c44c7425871a44c749bcec4fc8f8ec5c5ed0448a82475415095950662215355051747a1b3d1318e8b0c75531ed37a3a828bdbc245419ea6251d4145d1e86d9437d47a191e86d6c3363aa088e932a0b4c3f92251b268f512862167e215659d8859e853a156126f3ba386a9924ce3451a1561a093f2147f2a2b2a7abf10a8f8b847a164650d312be4c541aea373d0c12871630541a1d6e6abb)))))
(br 134
(k 7 12 0x8acee828ead228269c54c5acb2450525589275d959594c96291d247474eea21933b8acc4a5951a089da8ea8d2d6923ea3aa3418e91f51d1597ce448cb5a4a2a3064aa890f34d23185791a74f32ac1a7725272b529e3a25e9dc954f29d62d9)
(br 138
(br 108 (k 4 7 0x2732f4eca4d7c4da86af9a7414dca0a4b0f) (br 156 (k 6 10 0x22ebc93292d2c5fad2496f637d472d2c2b1a4a17f4356d259dd053730e3091d2f49d6f9329291d49682c924a5053d2f4adb48b6d3) (br 96 (k 3 5 0x475654d46521f41) (k 7 15 0x11f265252f6c69352c6d25e4d3a58a1a2e8fa7f1d565474ee5a2c4bd4b458b4e6e575595e49db7e1e0f64928c9daeadf5749d97a6faba7125acea6f1764a4b312f2b1a769285e9c4ad0712b54a40962649cc4d4d356ac3651929f32e6341))))
(br 150
(k 7 12 0x179185494e551594989827505d4e66228f31545498fa8223f414e5315944899a51d4592a7282a8aca51d65546726092351d1f98aecb0a921031f46c69d1d519c89cd454798ac42d6724c5618fab6a889ca9c9f64b144bd3b31592177235053b9ca6325)
(br 152
(br 142 (br 135 (k 6 10 0x1612a29eb1424d0e655833a941184df29f255ec7c585bea78c2a0a4ab129ea096a248bace982306752f64a1759d306ded9) (br 160 (k 6 12 0x2f42f5174ea7a30c7c27e3e9317a2f67aa723eb1276b193f5b4d345e3ebb1a6a1936b18b1a5a7f472765ea4a2e982d9) (br 145 (k 5 7 0x151364bb11e4f8c34f1764f98ab523e5898adf14b54e3e2ac8f2eea325) (k 7 15 0x1650e35128e9b3148f9b22dc5da1cab2f46f92ab1b496a21d922d31737cb5574a8c977214e8ba4a6fda44794ea110ec92d75e58d3f50cba8e29cd1d534974a25ea1b649791e6fd1d1f4f736625754e4a78e246f129caeb69c8b4cb897a438b5c7d514f57e4f54723e874ed6a2c4c5559475bd934b)))) (k 5 11 0xb1204c91a697897acea7af4c99193587a962f5ad636831f16d2f527a0aa2d9))
(br 108 (br 142 (br 90 (k 4 8 0x123142c8d24c104dc9cd343b2a9da2f41) (k 7 15 0x14956539494a5ae660d714ecb6a8654c5cbd5f85f9fd272897124f834ecbd2d88707d2856e54a4ea1afcca1437145d3b2f50649c9b50d6d3cd0453e729293d4e525b499128445e7b695e4b4b4b25a887521d71a488bce52f496e624a5d1cc47d3cc28a192ce682d30bf27d1f526820f25d9a71f312a8afd2f27e4a34e9f2314fa889fdc5832f53ba0995565832f64b0f)) (k 5 9 0x17e8796b3d5b48ba76b113a750ea438a19da2ed525e91a1ebd)) (k 7 14 0x32a8bc742ae3abb0a8d0576585172f5498f8a0aec2d33557e82a8951b699a5064f1f9298ac92469da820b1a7d05235163e2756d2b541a895954e7a23ec8965b89611449eaf25e98aa1b48a39028dda4b9d5d4558864d5ea2d30b1293715952f8fab646d539ea8ea8d2ca88c14f551928c56f96b2314528a5a984adada2f6c21496daea7492e844087eb18f9b528658994956156da396da8d063b39))))))))
(br 98
(br 132
(br 145 (br 88 (k 4 6 0x4e486d6c436a28fc948da1a669c45591e95) (k 6 15 0x566731d3248ea4abd4d4495274e53b8ea6ab29532ed93511398e97a64a6a326a26123a3aaca4c9927119238dc48ca3686a8e9da8a9124a46d0d6497b3125e93965989459ca7711)) (br 140 (k 6 12 0x2a2649b233d3b5096148c74b2a648e922bd181476769ea73474c44c97937d4264b02b885d98cd44c551a2ac2649315455717) (br 170 (k 5 9 0x1319da8ec90e28ba4ac0aa2b89894945d98cd456d5192a2a9c867a74a8aae4e5b66311) (br 105 (k 6 11 0x4e54349c8695658c99a2cbc9ea728993d8fa3698abf470b1246f21cdbe2ad1b64cd423d452ae5e89a4f111394c636b995717) (br 100 (br 175 (k 4 8 0x9cd4d6f5846524aab46d0d) (k 7 15 0x23aab2fd1b43424b615bd3a495564c63686d2c1f46d2f556585535bd3a8da1baf23a4464a9ce94a3a2e1f5564ea1b9b11d1b4bd558914ea3686e445bd564e9398da1b872729aaa22ad1b436d37d0995593a8da1b73)) (k 6 12 0x4fa7488de443531469111b31d5091dd288dc5c5ec451dc88ab4370e17aa11c4792a44dac6fa445170e6b1d2ee6565350e26fc7511b4afc0e24ec7565265354449aa2286de696b5))))))
(br 102
(k 7 14 0xbc912b128458942a91426088d34c9115992b52c8b0ab7a84d211d4d4d2a143ef214e1cb06b7af28aaacd30731fd4528ea223c73206b6a1060a3cab274d68d4c95134d0f454205435b54c448e912488d2508ab304691e4892451a22a48cecb0a8a6f853a3e6e28d458d93755cd5174c826542558c12451b510cf2654246d6e2319)
(br 72
(br 136 (k 7 14 0x12d48cd912a658c95ad324dd451949d32ca2a9a9bc354e232a733e9e33d19515655ac9c4f92a6588f33e9e2750d539452750d5a9236fc74534dfa292fa99794e88ca9d97119a8e0ca8de45391e5fdbcd99bc4cc1ae28ba9a2748cd159e45db33123b15) (k 6 14 0xa2c7561192102b793a8d97e13b6146f1238b248db648dac2a99126cb063b311b260931265930d09f1e66ea9a1a2b4c198a8a133352f4c91931789a4e08d2f54264d84649b3893063b19))
(br 77
(br 136
(br 138
(k 4 7 0x1170b19b93a27f25a9cec98d651d)
(br 108 (k 5 9 0x2d49912e4f91e91d3c43676a29459ba622671a4fd37c1aa325) (br 178 (k 4 8 0x15911f3909f5a9bec92248130499) (br 183 (k 2 2 0x49d31) (br 188 (br 152 (k 0 0 0x0) (br 142 (k 3 5 0x8f3249d2ad0d) (br 137 (k 1 1 0x137) (k 4 15 0x4dcab435623d93ea9e04691f5635b55953c8f)))) (k 7 13 0x45c8b9fc8b95c8ba4cab8da51a9ca29779b93a86aa6264a768d4f9391e2772529cb58e84ed155389d6c157274ed139288f4c94e6fa628be5c8688c9935b929325393b475316fa2f8d13f54676a78df2d63a5454f93a6383))))))
(k 7 12 0x286d291c752d4dc45cab54d9247d1747496de53b92cc44c592549331526250a46a89330d22a868ab45cdf8eb04508814c44948a5aa84df8e88ea84df9a90d43ca32d59217b3b11350cd52349d324d48147583190c95348f51487a763a5e93213b1d324bd26646d9))
(br 137 (br 52 (k 5 9 0xc9264c1364649358c9b216a45afccf32c9f2ae2273) (br 47 (k 6 10 0x16ac91319aaca409922d4ab23d458ec6437ea2adacb1136464932265820da3fa8b5156d658893746db27d) (br 42 (k 5 8 0x4c4c10c93063a4cc64264c9b284f1eea2adc44d90ab2a62244592236a71fc8f6ca6223d827d) (k 7 14 0x56d6f5968a98c44d945454a62a2c6416aa18c8b5648b5609b31d1024c992388c998919564d9265820ba4b5326086d64d4447a5aa2d6c1c53240d949b9192151ed9889f4364b1a2a369b86f1fcbf558bcc442ae22a8983191c464983313e8dc2ad921831d8c83dadb515945f99e4fd6e226c9315444e89d559931123a9ea2a8ca62a8b644cb04fa4109988a2a608998c9926c8bd0ab88a4a8cb24c1364fa4b)))) (k 6 10 0x2c28122464c9485144196491c45d6495146e4b3109dad92da8a2a2ad9311065da5562aeb256c958cb04398f254d1e45d3aa2a36d9))))))
(br 86
(br 136 (br 138 (k 4 10 0x1962f65b99e652049d48cc49921ecd) (k 7 15 0xcd14f335132c6a7a268fb78b4a32ada453b16313232cd19b5113365a293b51448cc4a6dbcb7c4d56232cd86b3cad9aab284eaa4c143a76989491e51930447a859abb1825396e5e85146543c345a8c2d51794356d43a74379324d9cc2a2a0b5444af29d4350e7d1c1a0af286a32919391e5bc5153723c2ea750db7a444eaa68691f6517a9b988699cc69a3c69a74d52a29caaa98cde26d9)) (k 7 13 0x16292cc5391495889dd2569a0a73152a4992624da2605b8e258b54bd9da6d1392858a5f274e53186b645c6763d899306ca1b25dcedaa4c49b0cf29cbb938d929cbb529373ba086ab644c89952b3c2151f52aeccd9184f51f454936453291505310a567976a114a66b066b19))
(br 101
(br 108 (br 96 (k 3 4 0x9b2371d44ca5) (k 7 15 0x474a544c4d91a9385f28f3f43d2f4b8de25d2f3b90949d134752f3f8872949b5391349d9eb51114be4e4453609b514d592a6286d4486db44956b4f68291c9c48a1a6ac663a13a9f2324d99eb523aa184854c448cc7626bf10d466229790d23421d176a8ea46a843e936b52a63a4348ea85198488dc744e91a48953119891d4e4595b5554c5194554ab7)) (br 136 (k 6 13 0x44c459924f9465396e4957a54a7484a26426b64256eb2aa22757b4524e899824bede4c49925519306caab43464982356124b50f66a3b15) (br 96 (k 6 10 0x4741d66289a3b154342ad3545e3293a1a92849cfa52aac54a4f1b2330d8e83b93e33aacbf21e26cf) (br 100 (k 6 10 0xbe93a8dc750d14246e62476320fa38cc51984889d464a86b3c97825a74d54363a1ab1da791d22484a748cdbd1b9891d93c7c97a6a89a3b15) (br 132 (k 7 15 0x13514244b3ab3a1a8cc748ea4e3fd04a0ad32f0a1559174644cd0450933354756a142a52057e4d4a52648cc755252c17f1b2046b59e7ab6a634148d195eb3c5ea824c53a6a9192fd7d5a45096b418e9414c539918bf97c7c8ba825faaa4c63315) (k 5 10 0x22499055c7542a0832a856556d1f9a932a70a5548a14893544d32cf26315))))))
(br 80
(br 95 (br 143 (k 6 12 0x1491c4a89a7256c962435922d5492563253c743063a8ccc44796e3885bd156f43646af8a78b87397c24325093051916ed3232a4ab70f4b63b27) (br 108 (k 7 13 0x29aae8da504fa9eced1314523ebaa096a5391744c812c67a34c8993789282adc9c49d0e4da2623d13a2d464b1d08f46e3b3104091f535163a4dd1b6491311721b2a89c748d6ac649eade4964697c344695b4748fa08715148f5049b5899309) (k 7 14 0x21b0926284a1a9b2944c63a8691348e128c8851c4c123ea22a247c7513245092971a214713048f2a6a5a476fc18ab5148f27491dbef2cf2c2514c123c64a759f5b0c1214fa56d4abb11e45d35539766a91d4d43889f4bd4e5da946faf6129c89cc6662117a5935af9692d68309588a5355833d))) (k 7 15 0x8ca1ad311d4091952ad45b922a92ac16f4523cab8e93d56ccf8989ea3f192ac9eb229cd06125044b8e24cc654abd17a47d4a23655a94bd8490954aec266320714949a9e92537c9944c657acd2364ea6e8684eb34a55d89955b24488d35b91d295765ab64699b26490966ac42f487334915e5516789f4dd5113ecd4257711))
(br 77
(br 95 (br 108 (br 142 (k 5 10 0x2833d1aaa291f1929a23d1f1f489ca8d55148689c945b9824951f3132a219230d) (k 7 15 0x10d16b314549f937a2a962f25ea2b11304b12c30d9d93b5466325058cee4a8ca6309086a7a98cee4a8ad34515318c93b4c64a8aa134147c92a32869255451943662b189bc9531436b23568a21ab55064e2f61323)) (k 7 15 0x8ba13311124ac94a0c34326629ca6a548d58c94160860cc62e18254cc5490fe87c9492d66224c5354961235535536261823ecc4898ec5491a8296a1a43539455131a7174c5254d6128c886ac4894e51960cf452d2354e3a8ba2a8c886c75316488724b8363c5be632357c98c5e1245d831f)) (k 6 10 0x1023653a1ed4747d6ac91155449964aac2ad0d64ac4245512651155a3e4dd0d2ad62cd2321fd924ba8a4953d4566e1c53a55af466962b7))
(br 74
(br 95 (k 7 13 0x67c4454623412832306cd54b1434c19b331888a98a9118ca44889024493a6a96a60911304c94353d14f19488a8acaada3ec9304fb1d182589b29ea325453d9291d1f62b1313a5496a2a4b58f897a224ea7ca72d5b2324d98aa7a4f50d23e479cc3995498a1a9158c243c88691b09588448ab539630948855c2552475094359237d176091529e32a5) (k 6 11 0x5295243aecd30c9265115db34cf1121bed34652726592ab23a33e2248ad44c94ab70c92d4b748a12b1))
(br 71
(k 7 14 0x1524f93a609636309f1d5226a982589cc4749f6c98287048a1d8b11a73549aa2ad7a14539c94890e70d2459f62d6309089848894356243582a515f5a51b45d554c612888c1364b19289f296331309969826552bb33e3224499275b25292e558585398ea224c931849116694b194b4ab5e962a7)
(br 68
(br 95 (br 82 (k 5 8 0x23235522408e21c4df98c249888d86ac48ca1ac9) (br 132 (k 4 6 0x55af44097a46aa44352234ac447daab5) (br 137 (k 4 4 0x46487c74ae9bf150c93ea6325) (br 72 (k 3 5 0x1191be389833116b27) (br 88 (k 0 0 0x0) (br 57 (k 1 1 0xab) (k 5 15 0x1252d4a726260840aa4c9274932ac9f29d0e48e4e354c12d4aa2d496304c92fc745593e69))))))) (k 6 11 0x1114d46787d6496b13192a59531d0d35a956263195ec248c9a69b99e5a9b264a94911228497ab10bb545924895258a12cd))
(br 95
(br 134
(k 6 11 0x16a42a1248b64d513a489bec91565a93e48b043294e45484934889b25948ac414f1f4545a94ebcac6128c90929cdf64982208faa5)
(br 146
(br 62 (k 6 15 0x2f228a93411c5114c5518ea26d9152469aa3653d5ac642d622aca3a4297a475530919e6c9098fb24c1) (k 5 10 0x2745395638b24c12a4389345491113ad5324bd6c9451ac39b3e93c7d3158c251922aa8a6313))
(br 140 (br 56 (k 5 8 0x23a8994a22ce7531099aa82366471b1b33713e4994ad5) (br 38 (k 4 8 0x5ea3a40aa51123e8ab248e9aad90d98ea26c1) (br 32 (k 4 6 0x4fb3ca747c54a3a6ab6515) (br 26 (k 3 5 0xab2d44baa49f23ea5) (br 20 (k 4 6 0x29c5a94ea50c167a3e8a8c1355b27d) (br 14 (k 4 7 0x52a6e730c96794e8aaaca08d991c6cd5) (k 6 15 0xab16aa514aa711530485444d5296da304d92ed15bf945356b6424a5a48d9898d94566e19cdf214a090b1b2ad4e7d060952d914a5b982cf47d153e8cf2ed15222d9aa8c127cd92a67a11))))))) (k 7 12 0x5ac7416b41555526cc24c14b40e640c54e247d156084ea371d6c8a55885d1256113b4d5238dac2718494515260993152ecb103eaf2714ea8a9bb662211b8eb64b10a5364c9204e30919f112c8c92c46c9631d09d38c248ac44cb31))))
(br 134 (k 5 11 0x529024e91d4ed6a48956c919a9916a48c446493a4c922d91925b99e3259ab1) (k 7 13 0x1412956a5ec251d4b45a9351c592425522771b275151c5b2969410f646ce2c98e915594bb3662258cc45b9924c87d5a8a92d52252888aec3ea22bd334a524499a285ac4c91294cd9b8c9584992445d9b29ecec9dd1ca2a77418d8b73345ab24528ca9955c6488a6a8f869b65192a2c919269c7e3a2a288c76623248c9a6d9899621924bd2cab554d32aa9ac661254464aa499156a8c45094659b25))))))))))))
(br 134
(br 95
(br 136
(br 103 (k 4 9 0x4ce4ea78ee53c4c304b7324a15949f4764e87) (br 111 (k 4 8 0x112a68be919833354498ab329) (br 151 (k 4 8 0xc148eded92ecaf2473312798ad329) (br 167 (k 5 10 0x4dcc4af2366a8a1b64b12ecc56092e4ce9a4ce6327) (k 7 15 0x4d9e46323c879998a5d84d90f3394cc411e65cc666af16554667132aa595294b88c9539bccd8216560d6754e6692cdcd34152d9885dad465b265754dbfcce472713325e269d899b047f2672325e4f5f0b5495414ce62a28c125e2626ec126eaa9364bd344ccb5494979bcc41365bd0f3799ababfc8e4f57)))))
(br 151
(br 132 (k 7 15 0x11ad5314df19e3551b0ce8f37ebe5055fa198a69d9c23cdfaf9a662d5c2be7f34c8d3151e4f6364a5aa6fa5c698d36fa96a198aa704bd7cfecb1aa929972710691b5e1fd2e2c59e1fd6f47ccf2595f14b4d2accf28267ae6a592eee29cc533cbe22a8dd054b9d92350e4eb7) (k 7 12 0xa533d1514a47a2657cc424eb70df48b16522be72a0b04a12522832952a92bb9418a8b760a4634d6d2dd2798ae425d1d6aa36658cf469299398ac91824dc7d0fa69898a1274ad0b798a268b61c56a9c4594e8fd3d33489312632926291ac572d9))
(br 157
(k 7 13 0x15a8da946aa372316264d34ab9332d6fe92b04aba3692e5c5fe4660e2c60a9b4326264a524a4bb5a8b746d4da08a6ab4aba9ab75382dca74d95f2992cdd4f28650539305252b69ecf1575053760919505aa5fd6f0f)
(br 130
(k 7 12 0x52b3d4124ea0aed1f23e5d94e679231923216a891ad365bca448d3d4e94e5d93193a9e87a3eb91264e94e4a63e5d91946c7f67b24a1a725b4612d4911f4a7938c123e9e26c9146c8fa28cb354c189849d4f13c8b9cb0572d9)
(br 142 (k 7 12 0x4cca731529192948b1284c93669a2dcc5325196094b183194494d304c9465495053d91c7cb3aaea188c98ac1a7b3c315196095721c97478c1315be26d196591934daa48d6b52c3993643ccd6f0f28a27aa1b0ac9b04cf8ca4727) (br 160 (k 5 9 0x24b1f4f51526e92a36b12eccf09b2dcd34666e67a1e48ccf4ce1329) (br 148 (br 132 (k 4 5 0x2472733c57e868fa46df) (br 143 (k 3 4 0x14d304cf0a5a699f27) (br 111 (k 5 8 0x91b4a2a91ae51918ac114ba9a4687aca8c8c54659331) (br 147 (k 6 15 0x3542e4cf5ba869c9aa8c996649575ad0f60a2c336aaabea9d5d6b60a72247575adaa1bd8d5b996a1ccc354a56097215e52b05434e4d558ad4534cf5b996a7) (k 5 11 0x12345421d4d546aea5a6610ea6adcabb04cb50c609925895f259bcc450d5f54460b14d39bc4ccf))))) (k 6 13 0x2be9a5356eac95a8da4ab116546d62b924e62b246499e535592b4cb324d546e4e35572d91bf1914d294c932cd58f9bf09))))))))
(br 101
(br 135 (k 6 12 0x115142988cf47cc5b0ab2c95055124e6285296e9d454c55cca49382ac972d65281534992358ac124e4148f4d862adcab2d63a2d4ad15acf89959355052d572d923ea5a6eafab2a3a8319) (br 111 (k 6 15 0x409223e9238e94a22a9b4666223626465564751362b24988a544cc564a844652991a622662a52ae43166f1111d6291d44d9ec11924bd5691a3309) (br 103 (k 7 14 0x52c9d1347541029abc9391a87b0ae65288d1fd0b3155f55ceec90e260a82992825846564a84294c114b2948e4e48e62305278ec6498860ab4aaa0b6126653b2ea1c664e8ec4415a4f94f2743a6241626d916ea898a93a3309) (k 7 12 0x13117266a7c6f2bc5052384972888b9325151fc8d29d0b579832f28e3653e8593a4b5193f92d97825a82cc5569f5bd2f538a51726b19758592849729d1fc2652e4a66ea757c9c5c95a24652a7515578de454d943837abcfe2bd1e212a0a3294c8c84d34a54556e2134d2324d95aa54554f1f))))
(br 98
(br 103 (k 4 9 0x47c96a1e6498284c4d4329c8c9a691a1ecd) (br 135 (k 6 15 0x4764a9796eb11362e89b23e97a2638946b5494cd5893b4cca44f9565b9313a89eca5514093258ae48ea264bcb75cb646fb2519) (br 111 (k 6 13 0x5b9473723ca7304a112f53b2460c744b94e5698313142cd1922a359304a59373147d13948c148e3ab904db254e8ea325ba4709) (br 143 (k 5 8 0xc92472947489d348ea2aa6adc9396e7f16e8f22aa7) (k 6 15 0x25d3129f4d2865388309a9494d1e4632645aa32a3ca488ceede9b133939075f334b919a8f9b88899a5ccde5eb7)))))
(br 83 (k 6 10 0x16e67a646699eb110e48936d91424bd6e4749154469992a5232a7d6d158f83fa324bd1f6993166ca48a94a94c2c649a634d4b1d6f892d6c97cc64eb9) (br 92 (br 111 (k 6 9 0x26c98cdc4fc4d1f94a2444d37949374be8ea0a47150a52dda65089b27d929d15e479a64f9151dc874d96f0b) (br 91 (k 5 11 0x8b4cc995893a6c8bf37162a1a3c8289ba7d0655a1e9b12f9194a8a9831f) (br 135 (k 5 8 0x1194f94669b54988d394a8223e472513749e4a60abd2f) (k 6 15 0x69a3d131238c936122279169bab8ad8d691d3d1326e8e9b8ce24a97b2505284d35787744c9b20c64a468294269abcfe2370b26c7f2bd0e28494c14832bd1f1f26291a2613ea795a92d6c82b063f27)))) (k 7 14 0xbb33c94a4e9791367a3e44e2a49e164c4cd2166919a815348d4491f5db0421749544794e682828cf2ec60a24d58c93aa119a6a9a647a3e13699c9d315b8a567ac4669765b869c4c8f67c4424e9b5ba3e67a26d9))))))
(br 101
(br 140
(br 83
(br 102 (k 5 9 0x1451fcf246aa48d91e82a65091be8ba4e224ca8d98aa11428493252a2aab) (br 82 (k 6 12 0x479027113750a1285156992b42fd5647a53890bf33d5647a6f7f1021c542849924cdd423a85a048f645414c68aa994142e6f3926e51d1f9aa5225e171b) (br 87 (k 6 14 0x46a052912e46aa5091029123c95192990468ea8164b32bea7ab7aa63253d9b91ea10814a46564a1220542b511224932ad) (k 7 14 0x8f444439569b91f174a416d6a3f9164284527c8d5054745d2327156948e247902449b21c48fa4f6137c93c45231d17a569924c8a9cfd3737d2751d2945d1d48c4c5090a4a9b22d5924c91d48c248fa4e24e3b24e1f23fa711399408bf2b8bf25d15be8bfb791fa991f44d27949270ae40cc66e264891be97455569b))))
(br 98
(br 102 (k 4 6 0x4fa8f0f45c3c9424695adf132b7) (k 7 15 0x5ba048f4a45b93e6fa6c889548b96e5f1a4889cc4b99ea3a4633e2e39c9c2dccfa28ae2dd1ea98b7949293495637ce71d14743c5f4b91e4f93693a6e4a51d6f88f33cab8bc4c37d2e5ba3e9384ca3a8f2ae2f0904788bc5a27175dc4795d3719dbe146df3b815c67a3b7cfe9386fcdd1f49d3e26515244d922d6eb9))
(br 103
(br 132
(k 5 8 0x3249aa0b3d1744e54a64d7447a364956146d424487332af4479571d)
(br 87 (k 6 11 0x2b4892a49916d245594c6c2810ad508914c94a37c4bc2d520ea65648a0aa4c9294ae324e74512e182ad1353d4b51d5a91737993290b51785a9b51d4b59251ca145dbeab) (br 82 (k 6 13 0x205292ad452269918230942298974cab4508e2569339d252264a15591f47e4c94a1623e878926289a9e44d4fa1dfc8fa4e6654145687752629394f49ea6285314d68b3924e98a271b) (br 137 (br 67 (k 3 6 0xb54a4ad2fc9f17e8f) (br 79 (k 0 0 0x0) (br 71 (k 1 1 0xab) (br 95 (k 1 1 0x97) (k 5 15 0x147446369495640a5c5f18c67156339bc559824c8975a97a569cc771ec7f))))) (k 7 14 0x23e7317cc58e6d9a9f1721c88ddc43aef4714551eb6a9a4694a361669e8f82ca051b2acb08b2ada3f2925255c5c2cab723488b72b6a7a451f39c9c3991e9485497a5091f613045ae74479579315694e2439dfcdf15647c45231d)))))
(br 108
(k 7 15 0x5acc484a6692c9c20c9b30a9e4596a2de12378fe2b4509164d95ab74390947c7c475095bb0e4b933282b54252593927af8afc9e9e2b48ea8ab761d278f892c9d4522294cc494c4e6ebf0ab2f89eaf90957d0b378a1244b92a45cab450e662baad7e152bf478a5262b926214b8badc750949d6f172524793693a3a475272c3315c85b93e47dad4a476270f)
(br 133
(br 63 (k 4 11 0xb94768e33b7d3f2bc7743c9723eb7) (br 53 (k 6 13 0x2e6378ee9b864cdc6f8babc83052c5c5711c7719d47579066fc3ca38ee87a6e9f11757a6e1aaa2a3a94abe1e23d0f52a1297) (br 48 (k 6 9 0x9723c9f0cd57cdc4b94a9badc30542528b2bc99b0f0da5aa46529831f0ee4392e4f91e19aaf9ba1e4de3e89) (br 43 (k 5 9 0x25c7721c4246f8babc9f0b51bd095055e4fc7c43e8e3ba2e4bb7cb7) (br 38 (k 5 11 0x21c8f06f0ad978babc9f4dc8badc47c3c3da46529831f06f57a6e23ca187a3e89) (k 7 14 0x52a5c7721c8f11e25c6f8babc9f0cd57cdc5792e52a6eb709729542238a52caf266c3c5868a4f612a7c7c338ee37d094b819b0e37c5c975793e9b8a1879174de3e890474ba6e4f96e8793719c872dc9f8f8bd2351d50837c5d371dc579368727c97448e425c9f37d422bc9f2dd37a18b74dc671bc9f37e3e15e2dc5c6f4dc7720c9f25d1243))))))
(br 138 (k 5 10 0x25d87129505be91cdcb71316fa2747262a0a4684c7c44e52aca8ea0c3c51e3e51e1e7f) (br 68 (k 7 15 0x2b8f66a99a50d4b8e91d336b250c9789c5c5fd436f96187d1c66943898bd4d55d33663370cd4755e87917184b55f93f270d58eabea98bf9aa46948b521e8e37d47338569465f26c5e4c9a586691abc949bc57936871728f35408b1d1a5724d4c92468a949aabf8b935105b0aea9ca37313366e474af43d4716a4cca64f1f) (k 4 7 0x43ca3cfc2f95e43a4ea3cc421c98d1e7323))))))))
(br 137
(br 132 (k 7 14 0x129314d9252cf2528ba9d1f23e6c8a15dd9e14db293e6aca511aab0e222a1494b9be9293552fb9911356d2bf0d99298a5c91722f2912a50d36aa5b45d536d2c9266949b24f5274a5318f854e632724f1f678679b3655dcb93562e53d1f4a5bf05) (br 136 (k 7 13 0x2632d414bbcdc988bd5748bd35123fca449cdf45d734de621655166337416669d0b2ad6aa2524a68b555cc2a5568da536964899a84ad4c5254a65a16b2746d634cd5f37d492cb4f82b3c4bd4f5391e14e5eb244b94eb56f89ba9d5f93839b259ec52be24ebfaa8bf9ba0ad9) (br 108 (k 5 9 0x2fcc94a49e8e23ea92305425cc14649aa43e528bc949898a25ccf8793d4e5292e60b1d) (br 148 (br 96 (k 4 8 0x4942f4cd82a4a50e3a8922e93b3cc5) (k 7 15 0x494c52b45154cc4414b598a4a64984988c2690a582a2a17a3aa9b31315927112a5698a929e425d278796aafa6e11dbab1256cc5518294d145611047118592890afb250f9284ecc44f66256aa60a8118a87a5a262c98aa4492a648e931828f6528df2670f51e2ab9)) (k 7 13 0x43e631d09ac7e630521e82c54c528e8ba3a37c9f45539262cf82b0433d1fa4a5a629722acb92751b98a1e09f98c7c4cc26e3e99a74ab98a9c50d2798b3c6797339828c14c51d15129d7362a3f2f19f17928913044d5beb5a67314962ac9)))))
(br 152
(br 146 (br 132 (k 4 6 0x5faab3f2472f29a324b594c7d27) (br 108 (k 5 7 0x17f2946cfb1d1928e89f3aa6c2d4a18e89d16b1d4a4eab9) (k 7 13 0x11d3353333c4dc542fca727d3643cbf2ad5e17b0f2ad9b2924e6288f2ad9ea12828b8ab10f2946c43a2e738e84e9024fc7c8ea824fca53345536544a2a4e9bc7d332869aca51523e99a855ec911b26aa1ca5330bd4d99b154491b4a4af21d276789b3358ac117ea787f17aa950d272aa5599351448bd5051d3241e66aa196e548c329129648c250d453a252df23e93a7cb76291d26f299985fca5413262ab9))) (br 132 (k 6 13 0x54d41283171895f9425a96b5d5a55360aa5aa52317a5aad2aa9422a54b4ce0a91adca0a0a64db44a646a5aaa2844ea52c982d44c516b4fd5b69d7e2d6a6afe0b27) (k 7 12 0x1730f364c916a6488759d172dd7e5acdf5fd2f25ec125aa0d36a621e5aae44498a43d3a5cb26c31d0a9315925a8b787989a0ca5271beb589b2c224cdc4a8fa9d4a59229a9d5084091e9ba528911e94b3d82054a4e614e8fb414cc5b95ebfc5c2957eb515e43a4e5bdad7305)))
(br 155
(k 6 10 0x15b94c9d49515152729e8a09b2365125052d60d65725043170f2de17113668a4e48797e62d534cd5f11938538998ac44b922455ca59b25)
(br 158 (br 146 (k 6 11 0x8eb3d1523b3914558d72b08816685f96a5ca063a19e5cc768209b42e1e5fa831d21e55b35832925258d4f5c90ea290f265365050f93b6437d294d69709) (k 7 15 0x11d1052d50f48d69173418e941585494fe4ea2b65394b4364b93054124f052826fc3e3a66a8b2923b1514d4769606b3651b295434d11b50906cf45682113294bc40a82b4c757e545652945a952529134d145585426c912cf4560b09)) (br 146 (br 132 (k 7 12 0x4bd2947c8fa4e4d43bd7d9e15e5fcbd274b92f49d1f50cf637d2fb9a2ac90cf2de7eab94354533193159795b6f8b54a63f4b0df53d4550e2222ac985a53550af859525b9365542df1694aa6510bf2890464986a226cca9be55a1cad9be5f9b262a5cb750867cfd2f0c54baee3bb7e2323) (br 102 (k 5 8 0x18a53a168a983112e416e81505113061e3055729) (br 92 (k 6 13 0x544a111f2feb68ea2e47d6745e469fce515304264c94ea2b410d550982a09020f691d0455d44c18eb644e8a88c289282c18e8aad4491d068b29) (br 87 (k 6 15 0x1615c5151ab511455445aa75792ad336793353896c9cdf29f2f50e168ac44a2aa6a8891b2616538cf53d278fa2b412469fa2a44ce48fa2ac110f2acbf549515059222495354b58e98329) (k 7 15 0x29eb6a8c453347d4145c60c2d2d13349d9285a520975faf653956a10a15fb24b5225b26095119e5398a48e171123e409534130427481a28cfa991e27ca32ddaa8db64308a2409126c8a36090f293e8872668fd2c6ca528fd04949b30f39c7414f0b4ce229ca825051f42db260885c45414e45f94e5ba4e87b64a09b32918a6cb063a9b))))) (k 7 14 0x11d0c11614e9ab492c2b93163ac90cfb0852afc89525615c98a60ce40fb412e64e54cd5514a0aa22d505a4ae4c58eb645ca8aa4889304d9182306c2b91925ab163b290a55fa0a6496a17a4cd053947505082a7551a094d9cd55422fca1416922fc57851555493657ea7c8ca5a0a5aa467b17ea51555f8f28296a895c89b48c29d92a12d58b09212505610b0af57e64a0b095c98a5699b15)))))))
(br 98
(br 137
(br 136
(br 103
(br 102 (k 3 4 0x4b56957d19) (br 57 (k 5 8 0xa29568d92f56e52970b55557e649a653d2596a3327) (br 52 (k 3 3 0x2132721317) (br 132 (k 3 4 0x16a7d274bd) (br 47 (k 4 5 0x14f8d9572717e4795717) (br 42 (k 3 6 0x37963450fb2946cab) (br 37 (k 4 6 0x25c5aa9e92a672715717) (k 6 15 0x12e4e95642b247122481264c1252515028d93a47a445392e4ea364785b5588c298da29c972fc8f488b4608bf23d223718223c631ed2241))))))))
(br 111 (k 6 11 0x4591f3719ca2a5220c8b9b8ce4deaebf09bac49d284e63e95b1fd36971622c49d2deadaa5365ab4c2c4b59b92e9f06527592389024c86d25d2284929275364659aa7) (k 7 12 0x96a6d4f29f372624bc644bd2e1829fd5ccebb89717c9b5393f5dc4dd34a695a8ca2484a5a99a333129ac1938bb1bc2ecab22cce47aaf3317699ad498936a79bafc4deee97ab6988f63057e1194dd1260afd1e5155b4a43fa6c5f2530926e94a452f17)))
(br 132 (k 6 13 0x1455265eada9e9aa8e325591319e99b2951d35b4a2ed3064b7d2eb392993a8e8bd7c93a5237e76a3a2f550a759dbea3a4e37e2f19) (br 140 (k 6 12 0x48b3c67a9d674dc5e848a62a72cb379ab7d0f49c9a99293a1f47137192b96fa722e64a60c5c679656249f6f9828da4b2919e878b953c9f29dbf1d) (k 7 11 0x19211b6fb264b312e492b046097233d3545e4b3923e87a2ed91822b5be538d33259e4cca75f86096239afc6c972d326258b2454c2fd15cbcbeae4bc3e4b2910a2d2c9193292737d2e5be2e51e6085cb7cc146e5a08f9294f2d58227cbf6fd5c479826ca629751e1f1d))))
(br 143
(br 132 (k 6 10 0x8f2e48bd946997e1724eadd1791af497afa4c89b4e89b34c8ba9c9f5ca36c911934d1e2328a9a6a727cb75c8b548d3b1d2462624fb25232d4be4fd231bf314d85fadd4739a4f29) (br 138 (k 3 5 0xc94bc6493b1d2e4cd) (br 140 (k 6 11 0x9e936df46d39139ad96146e7e9191b4e6622f4a72dc9fbbae445d235cd3c4a51733c94dad826242067e91a1451e6267d84c16f86f93e5b982b9516731d25298a3acd1318d93760a3b27) (k 7 14 0x26c5eae429c9f4bcb75cc7426d1b98a4e1be92973318eb245855333d172e63ac12165c8a32dcc1183318eb6493a6211e698c934d4e6093e5bae63b392a213a5e8b5554c9a6a6e6234d9a2fcb745c25adf23c9f3d96e4b4b560a6c37d92969a68797c2f97f9f21ea39a6738ea4f29))))
(br 152 (br 140 (k 7 14 0x14745c4b93e11e9dc5d475b8cd67a4f4311e56d4f6f93e37d6e9391137e1e9b1294451d28f6f5cd676f8a2a36dfa78ad4e62e46d4f2b64ea7099aca60c465aae92d6f8a7d948d5de2e2cb115d4c187a4e4a4bd4b57228b114a59b370df17a46c443491aad0df8ea6a8895a46b05224451b3064e2531123cdf4da12bf) (k 7 15 0x60992bf2226ca9d43129475822228acdd6ea789da9e9fa2a94c451d6f8c13251523b298b961514b8a9b37313292533587a6c21f5b4ce228bc9c454a13c9354751214eb1548a988829cf228ac51130652cd1339b936479a653c9b539294f847d3c9f25f3787a4e48d2d43d6eb9246a7866ca58d5452397a4f09)) (br 155 (k 7 14 0x28b114ed232526c92529d1743c8ab7e3221699a7f11223514e488a7691c664e4652723e9e44539465351238ccee8a9b04d53b4f9026497b19147296f89ac64814e4bd2c455a1e93ca56e23293aa694a173f53a2ab92b2548d343d3b94843e6a91a2e85a644cdc45d0914c9a437d828d0b79f952488da2a32d4d50b60a47111274faa685ca632cd) (br 158 (k 6 11 0x2e45cb6443cd38e973293349494f37e9669a4f0912e87a2e4ec8ea9e9db7ccf13e67c9e8649d3953c9f252df43d3628491276a9d454e2726fc75274257f19) (br 161 (br 140 (k 7 15 0x23a418f69ccfc84a5c29d179f92e4ee2a25d82df252afa8e3b94e11d174be3d96a9ccfc974ec9db062eb70b73054f37e3a84afc5f91145ca2a3b299f89745cbfad8bf60c9c5f848a3cab8e91b23d9acf) (k 5 8 0x5449ba5c7488a3b2708aafd6e97a4f090c16fa4e5bae488982aa88baaad394a5acd)) (br 95 (k 7 12 0x2b48891ac11824789994f115b8a76fa731d04bc456e6091e4a48f6fa6c8dc242c56e609194a5bea7a2e445194a4d930447982a79be8ba6ca7a5e738e91934c5b9829b9391b1564a6c2a2a36478b15bcfca891eb0a2a94a36df2a28aa532f49e1325) (k 7 14 0x11909fa671d3352792c3c8893f1fc8f92c5c8c846c667622246c659a84b7caba7ea3a4f4919a2995a45d369393b17c9fa1299a76bb93bb791b4cd3bb393346ee6df45c33e229ca37278ca9c25d476fa4e8b9190fa2f9224da5d2f2aea3c3c5ca13174789745c4967e6d4bc9fb0b27534466126691b48b3d4f4f))))))))
(br 137
(br 86
(br 95 (br 136 (k 6 13 0x9d2d2ada9a4b93a49ca417c33b2aee9793ecf0be67aec47ab649d379888f4b84c4d3655dd2f67b646c99ec113a67976a108f48942b1) (br 130 (k 4 7 0x8a3493f292848a94ab92528fa2a67976c1) (k 6 15 0x4d4d58aae491284a93046a9353564ad92869a9a65484090e4faa4bd43d3518cd335439ac64a93ca41be53a6e8d9aae23493eb2902529aa234812945094ad58b86fa37653055326e9f3565319))) (k 5 11 0xbd5794ed32ad0f4b4c121e6fc6427cbd354af878a7699571523e8ba1f05))
(br 83
(br 95 (br 111 (k 6 12 0x99a4a4c533285398289acc5494962ac922a456764b4c98eae44bcb18aa0a92ca49da6a94962252d397c25112228ea5319) (k 7 15 0xd9284b92c42e6e2508a9274bd2e6c258c6c93a2e25c2e6794325ccfb58a14c5092be5e2af298d88d97ccf158a14944ecc46a13b3133c7e56d4d4c4cf248cf29844cdd1b1379892aa488eaa9949d214ba2a4c92c4cf11)) (k 6 9 0x97a641ed318b8b58fa4f2525214b054c5294be4f1b2524d42c32f94b4e2a262d34b4b58e869da555286124d51d4a632df))
(br 95
(br 111
(k 7 14 0x8b9114eaae9bccc4ba9a32e5795d6f2a75b4cd12152579364794a893a89d424a52e4fe50d351fc9b46527290ee65d6556d294b8cec38d34b488d7e2e4c54950d2544509bba6eb108eb4d5543e6296957a495350d25948abca60a27b17534b5a87294be129bc7c9e982182a5254915c89ea94b94e89723d5727737589374cd5f15)
(br 106
(br 138
(k 3 5 0x23e87a1c87d5d37)
(br 82
(k 1 1 0x119)
(br 96 (k 5 7 0x1191263aca51f08d5092545d565ab64235564a93ebb24ab1) (br 166 (k 2 2 0x424a1) (br 54 (k 2 2 0x4a519) (br 68 (br 180 (k 3 7 0xd91f4a15b53d4748d) (br 187 (k 3 4 0x4250547519) (br 155 (k 0 0 0x0) (k 6 15 0x13d4ec45e8633c9d5753c8ec7d0f22e33892a5eb2a671147509aba4e87cfc3390e55c84cfe2faf1579393d8ba1e2aa8fc948ca850f9fe848ea223ba4e8ba33931228896385)))) (k 3 5 0x5097a5ab64bb)))))))
(br 96 (k 7 15 0x135236c953497a2f2923e21c8f55c972665aca61e8ba86287314e52996c75371332d63e9c99e2348b57576475b25751d4ce5305133a49334a6625086cd4d2992c44c39252d5339faee5de1e93894c748d8ba6f19137998bbccef23ea4b15) (br 71 (k 5 9 0x1254e467c444a65e8ea0a88d5c97aae45a1e970b984a62aa92d4664a2a4a1364b188c5c2266737) (br 136 (br 51 (k 3 4 0xbb0e2cf15255b64b1) (br 46 (k 4 9 0x8ba5e45e6f311775511c591f492a3285) (br 41 (k 2 2 0x13122ecf) (br 36 (k 4 7 0x6c9633f56d4d163310e22baee3b90ecf) (k 7 15 0x25cadad2a6a624cd6f54d452ae7e9bd0ccf15f53e864b99f6b24a50a632f038c9c571dc976795794c6c2369b9c5122f8772ac87678ac25d5f4fc58c5c99cde862529ba5eae49531978938ae3b92ecf4a63635155ada9a9892715c7745d9e3f))))) (k 5 9 0x8cd3c4bb22509630922c54929a8838a2481455722131f556c232519364b9508b92856325))))))
(k 7 12 0x97a4a2ea9eab24a9b03253797c555b4c8558ef2f1929fab698c5d279289fc7c9321f156a88aaac8fad4a160abc939053252d4de3e12644a32c114755d2794b561e9f22e9ba5a8c96a50866a3a89276a9a6a8e8ff1525252a128ea7434e2e11ebe96a6e87942b14d8a120d1e55c449624ecdd3edf))))
(br 146
(br 95 (br 143 (br 147 (k 4 8 0x3249fa6260ae47d1829b26229abc33e831d) (br 132 (k 5 8 0x2c589324d51ab292ce94aef4d0eeab94e5bcbca599e64945356471d) (br 142 (k 6 12 0x2c52923c6496223e6221db25bc8c5448d50e964c5298793191a24504b1545235c9122a2b94a48923e625094123c5bcc44390b295f4d56c9b45099258b3ca98d94e50226cb75c8b76aa52c1) (k 7 13 0x282a4b645c9823068267ce42f4d5525511415450e57ca4c9252979b264a25724d854652b9284da67d149784e9b28aaf6824bc5bd0562274bba8297a9ebd0752f51739912a7ac66a6489524c348aea093e871639f94844a2adf13a5896a509b28aadc94b05361122251eb126ab9284c92b494b055f31)))) (br 132 (k 3 5 0x91a6b3f37d27) (br 138 (k 3 6 0x5067ea199e2be6f3b) (k 7 15 0x49c17d8ecfd3749d3b4d6662e4da4ba9c325722e53d8b93b48d435e460cf5338e86d25cc193aeca293f1125dcde76224973245aa66c127ea1b7c60c3e3b2917a9e9414d529253455c826d6e5397252cc943cfc4b8eebba8653d3c4b91260c5e3a0ce5b8e65595ba7a369ba1c888d5205452ae3aa0a6c136c18ea82b993b64a9a362ac8ba3e3acf)))) (k 6 8 0x23c449294f67ea714eb727ea79438aa6e50d3753d4edf2ee5ba2e42d153666e11ed9a7c3c6c97660a6727))
(br 140
(br 86
(br 92 (k 7 15 0x27c98a9e9388ab35274c53953820cb58da9d0f1f1a68f16aaf09ca373116a6aa833b9babea79314a5238f85d94f055048d94a609aaadca52393afc5a8296cb431b377505393557e1065a9ed0b53c5c5e9236a8615454a22e8f8cc9f1b4a51ed4e29d5f51d1f3362a85adc54471205416ac3c1a4995dd0b27c38b55120cd0b27d4edf) (k 7 15 0x19e39c44ab2048928440a5282b0456db2d5117adafe236d99b88753911287412228d9a48d93911bb85399f1137eda3651529ec64454337d1ba793546d610b72350e29f1e2266f1137e8a25240a868d9a48d21e8b9159bcc676910a72ec695488d609426aabc5da2a499124894ea5))
(br 83
(br 92 (br 111 (k 7 13 0x115595292668f8a296b3f4cd3747e527b10ea7a7c9899251653412ca9fa824553f4fcec20d925e8164a4321393d2f4a247cf644a2b0b0368e242b6291545414e67e3d88fe758950d754e4a39718fd848fca6631d) (br 141 (k 5 10 0x27f41a2a2a2833f4e6124dd2998a9f1f08fb2ea7d053b9f8d9bba632713ebf) (br 81 (k 5 9 0xa791f431453d89fce51298c7c9da9f3716aaf45441942b78feb7) (br 91 (k 7 15 0x6d1eca545498a2a52ec44914a6467e8aa149923e4f97e476628a88ea76a9b65694de7f3924f93129a1a3e9da8e28531939438be243d94a49d3b3889245c49c48a142932414a8a631d4d6737f1399ba3e93dd45f93927e4e27327335318fa2b6b0ab18c9b56cbe2191d36850af4cd3da2b61) (k 0 0 0x0))))) (k 6 10 0x49c4dccf4a51b38c448ea122a4b54893652adc4da82468814a55e4a4ab8ea124257a5a9094f542df))
(br 95
(br 111
(k 6 11 0x1aa292a2abc40aa63a918bd5744d9675592f1d1a4d594a248e95e8b8af2863e9e8a115e50c7cae304572ae523b92e931412549b5c89526d6f15)
(br 136
(k 6 11 0x8f24e5e89527cb53e95d5b54f515314d85acfc6ac9cab8eb642beba4dcd55ea5b2916d5752d57a3abb2da1f64e9697a2ae3acf)
(br 141 (k 6 10 0x93acea1ca4d9454cf13f4c5b29d92767d3c505434f54593852c9cb94c6529ac7c17ab94c5b28fa2b37) (br 106 (k 7 13 0xb5448c922535528672de46608a54d5271f1512054a9192e2e51245c47a873747d2760844c757d23612bb18244a5a5e9932916e0fab72f44b8faa12ae3a25291c9c4392ea7a4f1d4d85ac745d1f4511564a9b4bd16a8948d725051d45d3547d2384b6515) (br 156 (k 5 11 0x5cb64cf45409ea0d4cab2e64e2d5159f8d933e2e282b98fa6ec1) (br 96 (br 181 (k 5 7 0x94c9caf20ab915b45d1f999771d0d947ccf4891747d27cca8343) (br 186 (k 4 7 0x8eadb7f23a8f2dd1524ecc89be3559a0a2b43) (br 191 (k 4 6 0x415294749997667927d7a2b43) (k 7 15 0x3652947c8933d2245d795754f279534a4b92af5e4a55f53d1f4dcd933e828ad0c8291a2671743e3a4de868f1312831d6c91d50d9eb711db0893d0cb75c91d22f43479432e5495b557930812af2621f1d2351e5b8af2945aaba9691a9123f9919f414568789)))) (k 5 9 0x9996a848a245d3749e624bb649ba3f1511e409565094acf)))))))
(br 111 (k 6 11 0x16f3128e47a9e69c8caea7a51e865753b4f66e23ac9354af23cd30cd94a6e3e891069d929505352253648d3b9ba3f150778f87f142871dd3626d1e6986b45c9b1dc8723d5e4f91f14c7726d6f0b) (br 135 (k 5 9 0x1355051d09f28c8f8fa6ed55fcb70d52648323ca32de3f6b) (br 91 (k 6 12 0x6692384ad71f4dc4191e4fd231339c977a1c753127e98a470949e3e1848b42536d91238fa171513123d1522e999325f106858dc418ee859ccd2932ddb1e858ef772bc878fa4e7f) (k 7 15 0x24cbb48d156a9823243ba363593747146570f26711ba2a63371829ca3b274f84c99d4349c93a7c48d5eb3a8d1b3f96b28c51a7233ad6d50d642d071b2bd0e2474f21d3720caf47c7c6a9829b8a63593617649aad1f17)))))))
(br 138 (k 6 13 0x4cd4122ca75cce4a4b64c913545d726c9414d5176088bd5d1e22f575689aaeab9304c96f8735dcaf9792f9c92f8dcc45785e90eb912f5cdf5616f85ea3a5860a58ae497cc4955ba362f2a4ae5ab09) (br 132 (br 106 (k 5 6 0x4a54d2dc2c51349584545125751d2f6465554ab9) (k 7 15 0x2345799d17247570a0acb052c443ca4bbcbd399893120c9568d49a687110247a55490feb929c26c735ad434bd723ea754a2c414a9b22d3a3f962bbd5d4d29b2f9187d11ea167adc509410db2941662a68812748ea5eb91555c8fb29529655351d4a494c1446d55122ee2350f57263170e6b791b7c9ea4e24f3112798a7eb9948cf53c5ba9ec39ce5f1b)) (br 148 (k 6 8 0x56973270af26dbeb099260cc4292c13252a4485ba933f56ca4b0572137572a2c49a6df2a2c14be631d) (k 7 14 0x2aebaa9ab0a6f311260a23fd049f48d652ae56a5ac198ae549052936df98b24504b993b64a49721be5aa7a13adf29cb5528df2d64644982b99c848dbeb92852f30592142c11aa60a728924644982b96c814b575cadd3905b9a69a9b48ba94515c89b4485b92d5ea2eb9548a94d592df1352dd17478b74096d1cec22a4b75cb06631d)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, true), (107, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1.main
