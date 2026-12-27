import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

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
    ClosedState 115 238 (0x40000a0040010000000000000000000000000, 0x1ffa0000000000000000000000000000) ∧
    ClosedState 115 238 (0x40000a0050000000000000000000000000000, 0x1ffa0010000000000000000000000000) ∧
    ClosedState 115 238 (0x40000a0040000000000000000000000000000, 0x1ffb0010000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 143
(br 93
(br 96
(k 6 11 0xfe9b28cb316651afc59abc40932a7053999466f29a26571386daae93349e3a5ea7c53adc49d36c3)
(br 131 (br 153 (k 4 5 0xbb93e6ad34b9adedbaf72f) (br 151 (k 0 0 0x0) (k 6 15 0x1675c527a8afb394855756c62521afd549ea36adad691d254d2e68dad6ada47410639c946a09a6b9d1c90a8f31))) (br 89 (k 6 12 0xaf0ed1e4294626daa504b138442a6c2f5497e8711e0b84e6a93285c9c4c946c713d47a36389aa5094623c71354a128d12a7) (br 68 (br 106 (k 3 3 0x4e489a5f31) (br 81 (k 4 7 0x1625097f51036319875f3150b) (k 6 15 0x5ac638de5790f5717e9e89b42ce189a4e9998669a3d2f11e4a98a5310e4fb0e29a66939a645446a5e85c85394a4a6b8532670e14c9c493870a349f30d331b13e998b62c4fe27d8e85))) (k 6 8 0x273132e4a6c852f09b9ca7a28d7e84a67232a2a4a72356622429b2fcc52e4862429b5cc84cf4bf15)))))
(br 105
(k 7 14 0x131163150fe57c1c44d295796a5e962891f4589124545bc1c89cb89f3189f89a842a55e5e93e5b8bd2bcc32a5368f09d5b9624da542534d44ab617a8958463a6e628a89b2bc51a3c9996e6398e0eb92ba575211466da429ece46121448942cd3f898dbd85354a98a8454af4749c3795f071dd2927ac74491d33562b32d2549412e62aada0e22ea341d5ec5)
(br 109
(br 147 (k 5 11 0x8722c8527c5ed5d0dc7918ebe9da3b33066b54a93facc26c7729c9f2fcafb5ab6c3) (br 99 (k 4 6 0x619fc4a9425fa348aa624558283a6c90a130b) (br 148 (k 0 0 0x0) (k 7 15 0x11e4ca9d971dc1dd67572ee9b9074dcc1a169995c6299c83a2ebd941475179c9bc35616629dc6aa8287aba8cbf10e27cbf29e668b11d9b850972599fc5997e8d1328ba6d972a45adb44dca959c2ce1ab88e94e43a6f33c38a32cca9a3a97ccef6af))))
(br 97 (k 7 13 0xdd2113c5b8ee3791f570b3314862d9464e515486c618a8bd5f26af2ce8b8ddb18c52a4a72cd5e7f077429321594e8b96e123dbaff574bd4665ca71477745ec76f11557539334862e4b61365cd5d461fc5523457eaea9a6c9ec2f2612a57932b329cb9b1b1c28f7356c862bea0a9b2108767c99214dd39b18d52a4b65f9212a4cd2c4bf57c9c2fc9b27c7f28d6ea38a353866d7d8e4e5315064f1b) (br 91 (k 7 15 0x2cc83a7a58a543b906318d64550b2c48551a842c4cd83ac294ae44cd314853a85a6c53b6e0c599dbd46028a74b1454c199a2cb31b8b13848a98aa3ab99f2724fa8c28d2f99ded572d933314ce28cb38d858a2d1b2ce4ebf) (br 89 (k 7 14 0x385271548d2849b21512af07746d121b90e8b1121128395d3654a8c26d5e51b14b10c68988d2a6cda3a6ab12bda6c6aa3b274486aa8c7b85883a350b19b275388d2aa94a1c790c63ca533d484cd3f846a44b933562c7) (br 87 (k 5 10 0x1eca323490a269b12389c2d270ae37863c8d3344cf62d89b358a74581ed128d1549b31546bf) (k 7 14 0x7721ca713b8394e2f689274a9282c5aba8c2256d29c9d2a448b154763226b195357e66384d64597b22c9f51c6c2768eccd168dc9c22ca30a3538b54698ea228c63bd846a8c63af88b1ecfe54ca0a76b9a8cb3a7b2313dafccc99c4c4f942308d65c9151853944d4e3fe2444ca3538ff6d266b3a277b4d939485098589b266835ce4ec7))))))))
(br 157
(br 105 (k 6 12 0x5b9fd425c8c22e5131510d519524f88d4353d5092a1756d4348d4d972b128e448b1505214d94750a745549bca44fc4d670b142b0a2e2e2b3456129091743682c5) (br 111 (k 7 14 0x24f153153351c6ea8260a430b133a4a62a090b9ca4641cdd535234c6129085c97aa30ee2697aa72aca1a729eade2a7913983a4642d3184941425394c62b5517518e8e99a4697cfc84a462dd0b315a98aca422ede97a7e584874fece27a5ea9c87c3931386ae1bb0b50d8f13) (br 109 (k 6 15 0x49c9f91793ac53d13a84ccc1466090ab1235530b934b5541af931486da48541938a0d5d27a1c5451e7eaba6641e4ec50c558982a19c297a8329) (br 91 (k 5 11 0x25e83ccd6f266add5c6749c18c4d5ad551fe2a2767a58a5220e9b374a12ce16c7) (br 99 (k 7 15 0x28e2aa71ac41e2a7f2249d266304a346ac44c509afd1d3d13a358fe448a32433344d4e9e86ad7e8e9b20e35612306429ca83271412836f64d278a9719ea8b43282a1a1289ca49094328c77282852f4f22b660aeb3948509cb94159eaa4555b2b2c1146b3524dd898b144d674f6530b) (k 6 8 0x11729d476314751d5c438d528d4e354a355e8e314af83ccc48545398c62931542507998aaac4af314755ad6727))))))
(br 164
(br 94
(br 93 (k 6 12 0x1071c44d9f483262a8982858e2708c14da2441946484a34da3c90a5e898e131d9a38546a126226d827094638942b30714496e5196691a2ac5) (br 98 (k 5 9 0xa329c2cc5f455234291551afc48e7ab0a56449b6df146d3) (k 7 15 0x5bd5d37ca9921243596554d5c446ca5131514626cdd2e4ab28d8e22651b1c8f5796e6d9a6598c73ac2c518a1a2c459cca36f95637d5e5b96622adf2650728db65fa9c454419897d2e64213669ae4bf1352228d232dd429d)))
(br 59
(br 95 (k 5 13 0x2369a2ea1a9e912308d71523a869826a88b30d6eb13429c8a35ba9c519b644a74918f643d6ec5) (br 105 (k 5 10 0x2c4a92dc3f88d33562b32169493a58a2442d2959a3c9530c235624ea6c4568ec5) (k 7 13 0x831cc8b23c609629b106358e645936af13a549624394e4fece83a8c26cf2aa91548e52b717326e8693a46536661ed89504d52c42c61ac6a7a4e89d509bb0bb889d2849b21ca30f651aac90b04b731b1c13d8a99aaec3c63ce68e9590f4865e22a89a174763d2f43d77998599e483d564edb2c6ab9234ad216385899a90a7b1515f139f8484c5254a7b99364fe7b151664da2a6ec2c47c764ec3)))
(br 52
(br 93 (k 7 14 0x5052127aa09278e921be8a0c74cd22895dad2354d0f5f14546d2b49e3a486fa1855923ab14857d43e0c4f4cd5f50f7112f908e2a098298ae24c50f4d16e5f93e3f9215450e534cdb898c5648d13b7d5746ad353615183afc8f2deee534b242962752165097e5b98aab15b4f63690a16e1) (k 7 14 0x9d2849f13ec513eb130442d726296260a8c4e9150a358a3c791633f6f98aab057ab90e938b142cc544dbeaf1aa3a907858ab41c5749c9f5898ab309b4ad3d3cadc2354d574cd8a90d3351d58886a3ab32861628ca6a6d8ad30fe559a62c4b31bcaeb3aee16255a3e4e314ce49d3e5791542d6ec31239985d2751d2670d588b7146579ed2748d8abf))
(br 87
(br 131 (k 5 11 0x58ccd6f56ca742d3d4549ea9a8ea828593397a564ce46bb5ac97a833f) (k 7 15 0x2ed274a5392664fd33ab98eb3c4c99c8453a666295d94c3c9f97717f2f4a52354e6658529316b70d2b624e9b29d8231d2759a470b10e63a4e54d43538dd29c824a5712ba66d6490ae34d73494ae2aca9bbb4488d374b96a4914c489d0c6396e69dbca6abb592a53627edd2358d574cdc29234cd275f89fa9a913367b15))
(br 45
(k 7 11 0x454b12744757648e164f62a4ea6c5da2a4e91d4f49d58afc485135d96e5348d4f62a1d562b30a6b093644a560ae7b4557ec5182a0a6230922dd13e314b15f94e5988f5ad6e29ccd49db629cb5a7e89c5489a7eb142d8e23c9e937132ddbe16e635c45b8c74d0bf5190a4556e609d466b0a1bcc72dcfa9938576a1)
(br 38
(br 80 (k 6 12 0xa313a55a16c72dcdb34c385be274b15f96e69a3c58a166289e99ac78adac51860ace9b42d8e31d666d9be69c4c639a634e2a655415898b3f29a9e94d234aa53662234fa4e55149e3a669c2bb) (k 6 15 0xe246ac46127a30c2cbb1d459156478de4fa247d2165da2a4ea6c58a2aa6976448bb27536952663351d5d871235624e9952762abf091186163a9124eb742a53626ec2146b348d155f8dd48e56c5))
(br 31
(k 7 13 0xc715c672461d5665c8c1505bb0b17e598fe6196e699bec51398e8c546a7a66aec1c51aa69724c5ba9ec54989132ad831442d21d298ea7a20c8f314714699ab110b29d8e628c55f96e69853962c736cd3b58c72ccdb34e7e162c721cdf1b6a759e264784ac354d2c51d18e478632654d399c28d22a9eaa2939a670b3576a1)
(br 24
(k 7 14 0x16258d5d546531d1d42ed345463aaccf44d8b262a345ca7460a62dd162cd3844f9a65b97e29c53accb736cbfb58df2fcb716e44b4d1e31cb31125898ad336e7e5cd3d14e3394663afe2614e8d27cb719a9921a988aa7538576a1)
(br 17
(k 7 14 0x650d4593347d2245193ab908959a54388c2609c29b0ce93a7a9589f44936c50c2a098298b7499a4251d338798e51afc4f50b639b6698b719a995c429d325bd7cc297f4d2c45f94e7524651aace15d90713e53aecbf36ed64ccd314183a1abb263153167e10e63afc3057ea759e26a1)
(br 10
(br 66 (k 6 12 0x593144c4c1ac9c2d08e1c4d748a85a1ed345598a5da16574ccabb1b546531d157545274e63a175233d27a1847585a522e51262b745c962cd) (br 110 (k 3 6 0x11a85b1cb7314df) (br 102 (k 3 5 0x46a9c63a2455aecb1) (br 158 (k 3 5 0x3a9aa8e88a3d) (br 142 (k 1 1 0xbb) (k 6 15 0x13138454982308aa6292a229aa6957546c34628b48a9aa4a8e162a8aba8f41688bbd0b186e7462a2a1e85b4d))))))
(br 3
(br 80 (br 93 (k 6 11 0x17d4349d4f48ea1a28d1a66a649e93a66dc43a91a588de5bd7c274eb4d14e6393e5b98c224fa4e99aab112e1) (br 159 (k 3 4 0x4eb1cd31a6df) (k 6 15 0x1365186ec736c4dace83b4c519163d9364f956918a63997e5b9a68f18e5b9a64798cb3ac2d791e538a731d7f13))) (k 6 12 0x2c49d0c15da168a91a4ea6c4549d4da548a9524e88d588e15dafc3e8ea4699ab314d4f4ba5f4fa4693a8eb143152260a62dd))
(br 80
(br 199 (k 5 10 0x2a29ea16c736cd31a65fa3c8da2b6b29aa0a4697966699b73f10ebbace638db2fd4f13) (br 171 (k 6 13 0x1154bd1d2c4c542c5351a8e9224e8fa669ba8913f1b68f5fd67b993f83ac2454bb315335fc3485a67230859f4b95153dbe889aed0b4f63a476633918ae1) (br 227 (k 6 11 0xa1a3ca1dad3f306919a6bb44c2348ddf54d474e15d89f54cdb4795b1c286d7d2f5054d48e7e1b6a731e261b73f46ed773) (k 7 11 0xb736cd317e41db65b9a68f246979b76b0c75fac250d36b3c4c50523639666dcfc9ea1a31c8f4c923a696e29cbf2dcc658d1348d07559c2bb0a36396e699b62aca736cd32dd1e31cb334cdb9f8db34cc7898cd2a315b58b719a8ea65710de5bd7d4d13a66aac4e88f2de1aa6a7a753857773))))
(br 199 (k 6 10 0x27a8e91a4cdba5cc2c4492a5f973152429895228a744699a5f86a4492a5cac434cab37cbf43aee5ba4ec5) (br 185 (br 110 (k 2 3 0x914c4c1) (br 98 (k 4 6 0x156ab99c4d97e95a1c9fc9cb7) (br 95 (k 4 5 0x23abb4549d18e4e91ab1) (br 77 (k 3 4 0x42d152349d) (k 5 15 0x23a9e91a66ac50b184bb0d4591d4891f4559325193a70ae47087d3356695))))) (br 227 (k 6 15 0x4cd437346e9378501ca465d8bec71fc8fd4b0a891839396999a46bf2a290cf4949769fcacc19a691a670712162a2a4eb9a2a29b3770a15cc719d12176b33760e455335f9415467b57) (k 7 13 0xb159cac952168ab74c51666e98b611234ad8a6ecf42ccdd639be478ce8924e85a269fa5699a869b18a5893a8a9159e90e91976bf2fa91a9a8e9c3071225c87d234dd3353dac951305318e8a19a7a727b912177b48e8230531a69c357))))))))))))))))
(br 171
(br 94
(k 6 10 0x23b0b2fcb0923a897b48d42c51425aa74a6aa69ba8a9ea5e85c845b9be45d2f5d90985b8451d5b15e51942b35d9ba2362b31)
(br 59
(br 98 (k 5 10 0x47471285615446e93b714fc5f9b66f9a65ee4e9fa1f410c3a6a829ec842ddbee1) (br 133 (k 6 10 0x24670c4c631864c8c655a4683a6c5053951d5d6396e28499132af6d891b1caf61acc6f927a0912dd) (k 7 15 0x9f8dd35a7a4c71a546f23753dcb8cd3753dc19174f6de2729196b51adac411d9cd456298a2434cc331cbf58d1c3da0e6e97e4753f41c476730d27f09485621a6a8ac52144ccc2c5365592a4395e2c446b758e66d41354a9599275b8a3ab74135446a7ab11ac6aa74895f8b728c58a6c83162b32fc3fa5489618c12bcdd6fc54e1)))
(br 87
(br 133 (k 5 13 0x2aab5a2683a465da6c831a68f2b691a2a83ae4c309b41caab98e1426ba61accc5) (k 7 14 0x5042ad174f4d62853d3749b3f91d4bd714f70645d3db7ab6b123a57d234bd59475623f886a42b1449c33316628307476a2cbb1a4bd2745d232cd07c191349d3fbc91741ede41e662ce7abb266a2a6e9fab69e891d6d3da09975553f848bb70b1490aa25b4c39c9392a73357460a27434f6b20d661ce509be846aa6aeccc33a2f3f4de9a45d372a32332eaad0ca1c9e8315))
(br 90
(k 0 0 0x0)
(br 52
(br 66 (k 6 15 0x44ac451205c11c59130417e83ac4898ecc509484236423898248a137d1a6165914c5563a93d3762e4f5555d5694e6bf4127a449098a98b4d18ae1) (k 6 13 0x59c8354c8b26c23d3616aee58889379076faec5dadcb31765996ed3146609526998a4395659b6c62962bf))
(br 45
(k 7 14 0x584469ba2c49d8ece42ee3b314849c88d90df490a634d0fe589766668e1767a859176657b48d39ad90b2c58297d0445d7685b8459883ab3415a50922b31263a71885fa7aadac53317f1522e83aec3da0f0b9c8a3aecc521247673332c283d6c9ca830b86856d765f967391628acc51241cdf2dcb317685a0ec7919c2a1)
(br 38 (k 7 15 0x1612c258ce4589128a93a6ecc52122a629bab4b329cd0498a134d38466a9a47559bdb32b499986a4617660ac2214ab25563596842c59ab68fa4e9bb7115fbcab2b6ad2b09831d2168ad06724e5514dd2f4fd414f4acd36422a299ab6bb13a6ec5442ac6622c51d53612315c2a1) (br 31 (k 7 13 0x474616d58d1d53d13fa0a4270b148927284a4270c2c42531574ba4e531225ba2a4a346c540c53918a5d2263a9e8c51c51a66ac45996e5f8c70fe54b4c8f2dcdf8593142d1222e4d9128d4f469b350d37562146bf2dcdf34d8a0aa6292a315730d0f54d3853d1824496670a3427ac2c74b142d719ca8270b3576a1) (br 24 (k 6 14 0x30551534acc84328e22cd045d8ea448dd2762b31384acad29e8cd5151d1bb591a7a748d0d5a68228e40a6c891a644e5c5998f07146bf4f6722c4c54754d8482f972bb07a4e9bb15989c2a1) (br 17 (k 7 13 0x4c4bea83911418a907ada177b0e23e92a5c97e6ece498c8c58a425f9be98a2466b84ada1618d6b44d3f182bb9c90b13a2fd9a3e9ba9ece722177152c4c50bb9ca1298a9b332e6b0a0f5b1619ca830b868bb18e43c1c9b2fe4622b590de5f9be439022ace531449c2a1) (br 10 (k 7 13 0xb32a4ab2dcbf18e6d9be4796f0b21a8e91a2fd9abb0c7668aa5d8c245ac45d92254b1458961ac85cac4891724796f0b1ba60c5466a3a3a9128ae5672133589131d37662908ad98a85c7515374cd4f682505594c509a69c285) (br 80 (br 112 (k 1 1 0xc5) (k 7 15 0x1ba5dd45473146ec550b2e241d6f56d332fd629e8b719abf8a8ada670717c8eb04b35d91519ac141cb385ce44e8b72fc93aee2a0bfb8ac28ea82bece509565622c33928321858b72fd0962c34329368397e8da7e31d07162bf37e728493398c8c4deb21bb596544147545334a2a3a668a4a28fa6690f9f15446a06722c66289)) (k 6 10 0x322bdd842e56260ce41ba5cd6673515342133d236fa4f52fa6c846e8b1236bb8e890b0ab7a2eacaee9b312866992f22b5921799bd95966722244b122a989bb5922adeda4ba918dd9cd044699ae1)))))))))))))
(br 94
(br 199 (k 7 14 0x12f0b348e668aa7f5122a85a5f7118e599b6c15849ba7e375152cc9f48cb5a882891ac51f5792448eb2abeab2a1c8951b893742ec309107999825553f4f5378aa17210c12ccb72fd4e37cdb62a16e1099b7ca949d4e1448941d294e959655295c62b31) (br 213 (k 7 15 0xa712356d0762a7a5d93b0914d9ec845668f312464bd125d93b292a290a5291c5484a5290c2c98ac2a8a42be9c2314bb2dc9d94929e89332d74750d23df9332ed15176629a712183335153f51d230b75d9a6ee4250743d219793d4cc9d2ed29305318e923247454bd4750e1773) (br 220 (k 7 14 0x544234991947d50902b89c30908936d8248dc3292168ac84c2a0e29cdf2ee52a39298acc49e98a85a8a45ea22eeb228a9fd4481246e1305159484552350b525c96b510bf50b53915c4e1849073049ec56425448eccd4714e5dca446c566373) (br 227 (k 7 15 0x46d7143d0b0db609c269a1e8da7e8aca41947d50ae2275021072fd46599a6c52752270c249ba7a8aa172122a41d77310db6297685837577a29728ea17515c485b84c194850e448eaa685d45713861256d334bd0b51485a2b3d909291a71514e59aee6373) (br 185 (k 7 15 0x2dcc71221bb13a2972bba3a85d4485a5f712669fd8428cb35d9b6c10b95e442d84c2b88822e5614089d4891542c3169c599cd2350c24306bb8d34d57e6693a5697a1642e8a42d159ec842cd4e2ccdb62927425135d84db04b348d0785b8420e9d9988529c9d9485ca2475275714a62a56513484899a4a3d4d1d4bd7731) (k 7 15 0x9fa2a910dda2a7e8ad446db0418a4e9a451264651f5421725ad450222a4ea04c5b885197e69b149d48c248dae2a890784b84a89539e9378a92b4be172106fa26524e89ba4f5151c60a8e599438518397225075d9714a62b31))))))
(br 87
(br 206
(k 7 12 0x70a42a71212b30943d1da8ac470b1447672a6aba42517a8a7e44e1f2927290a625dcbf94c54a9ab689a469790f49e6e43d37a1c2c6567e8aaaa5353d84a8a426b249c45e52a9cfd3da890f7092713da6cfd2f90883aec4be7e91a872928694c566373)
(br 213
(br 199 (br 133 (k 4 5 0x4dcaccf49ba5e91d0543) (k 7 15 0x204c32fd5d1824bcc12ad793589b3f913c185f9356b4fd13b7ac44497e5c9675b18261d2f9ea26ada9c36f2e47a7e89889b6c3360d4f3314356c9ab5a7e89b1462923c2891d05394867a44a0e2868f44d7f1514127672a8a129f993878892fe2b29)) (k 6 14 0x4f54d143b898258ca49fa9aa2d84a1d649397b99a5648e7e2ef3345d3f50e53510cbccd6b2ed13a6a8a5bcd4ade86d367e8ba5f2117685b849196245e525da2b3114334e2a31d7b93a8b41))
(br 220
(br 185 (br 112 (k 4 7 0xbb42d7d5b485c3485b353d) (br 152 (k 4 7 0x27ebb29aaca468eccc5b90a5dca4a8aa715) (br 148 (k 4 6 0x9fa86a2d449fa86c12669ea7f61) (k 5 15 0xa6ab25ad44a8e4485a2b7127ab11772ec6927d2f44d0f4ad17a6aa6455519fa8a4567b21)))) (br 133 (k 4 7 0x11348c9eaeea9ccd2f11541da65b9873724743) (br 98 (k 3 6 0xe2b89430938521) (br 138 (k 5 10 0xee6fa9cc2a84b32e49ca62894f48b9530711abf) (k 7 15 0x475832425f85fcc50748cc1375623f889ce51270ccc97ae22fe66bca9c284dd2fd623f8d3385125986f98e8397f3353d6c8b99a8e89d204b184a4270cf46e9174fd0f4487d359093a8fe212df2ccbf31d4e2046fcc53b29)))))
(br 227
(br 185 (k 7 13 0x2bb9122b7114d99a16a294d9ec844572258ae290d6437515476be2d706516e2a69592674d4ad451133d90d445da16e10b7ab73f50d2349e2a48e169ed0441d762ecb1476665c5418acc431d17c38362796e5048f09ec109eb7a8cb71896f4548f09ec12dc9a2eeaaccd2f25f3f50d414f50b29) (k 7 15 0x1ec91ddda761c53a1d6741d2708b508a3538a341d7228d2144d36c722643acc1ecab4ae66518a363aa6b70c7226a72429d4a66665eb6859858a94d4fd5d454dd9eb6c2847d1de0e4488e4788f41d724d89b41d66d30a723e2a8592b4848962966c326663a1ebf))
(br 185
(br 148 (k 6 9 0x5bca1c54a92ecb7282478dd4758213d6f5196e312de8a91e13d825b9342ed0ecb9833baee44d8e8b96e85) (br 152 (k 5 8 0x246bb09d2ee9aaca468eccc2e50d556b2b8a8315) (br 112 (k 2 2 0x314bb) (br 160 (k 4 7 0x4544f64263af7270a72ee2aadcfd45) (br 168 (k 5 8 0x535454cca2b525cdc4a6d6437515476be2d7062d52750d45b89232d69b09) (br 144 (k 5 15 0x22b3f4ac0f6c19b68d0cc6927d2f5dcb7a6ccd0b171afa2ea9909a6cf545) (k 4 6 0xa6e84ae915ac9639126685a2b7127a5da1761)))))))
(br 148 (k 6 13 0x2d4c518a8121e5518a6b4c48ba865497761d6721dbe5989b5b9a626d3d6397e311466091721c8f5f94311aa3639a65dd8721d676f96e4d1365996e628b3699be31d7e85) (br 133 (k 5 11 0x49c29cb326927b592747aab3916691c24a9ab6a8a8297a7b2120e60a46599a6e127313) (k 7 14 0x224dd2fc58d53a8927bc8dd26cfec18b9374bfb7ac42dd425f883a84dd2fd6259d6c609714bc7f9e93dada9c98a42898cba7e89a848f26cdd2fd6244d1d4ad5323a89b6cb320ea9b1c44cf6c1aa66dafd4f330df5391e50846952a7284b32e45994f0a4dca8ce53144859d05094867a4fd2745c50966d337e0e5055150ca95fc549ea7e4dd3f49d0fa087b2dc9e8fadf34cbf909c2c5))))))))
(br 112 (k 4 9 0x6fa9cb72fc892ccd342c44a1691966bb) (br 132 (k 6 10 0xcd474ca9454febe2cd562ed15a6dec5354550ef7a71ba468dd3ab2a4f559516fa8e8bb29d15a69cc2cd7658a2b0d27ea6a6323) (k 7 12 0x27c8da6a5e316b33342c62d143a96d516faa6cf44fd2350cacc9e2a27f1549d45a391548e7a34d211a72785d045169a515d1c494dac91d5351720e8ea2e7323a85dec8ba7d23a0d44a69aa8ead236d4e51d51475764cd515a521588bb27cacaeab4ae2a0c359d634a0aa29d3762b31)))))))))
  · exact (br 95
(br 93
(k 7 15 0x11293204ab12634a1294b15310de49b4cd72524485b4852e16d3335d219893946d094ce468510e234752d49f5992e212af25cad284ab6686d25dae8f12e4ad1791a6259a8c2726d4ce3ec094625c89a1a93ab8b956539968b11f4cd23692d50892e5594e4a9ab9390d25c9525890b1b436925250d51cc54ce5a4a494c5d5e2b54d097469264b4ea3e90a58d247915b392e4a922e9c8fa2dca63ec1)
(br 98
(br 148 (k 5 9 0x28d0a5ea3e5ac6c84946b1a2eaf2ceb1a3695ab62bd830f18259a4627b6e48ebb33) (br 132 (k 5 9 0x47c5196e8dacc39aae4b9575192f57a370710a4b8bbab48557a3687d6c57851d5d634ba3723) (br 164 (k 6 12 0x11ba3a3e99b046096e8dacc8da668fa7b4d2365bd6c89c8c24c711ecb11f496a25822ccd725d235196e2924628d1239226ab8ce8f95e879238da4e49) (br 52 (k 2 3 0x18950501) (k 7 15 0x10f46d7111b211214b8e61425ed6d6f51d018d87319d279984accc895195e28c519e45255cb528d2d237334847219d570a33ca271b49caf24d645e8af4ec772f51abe8ad50851a4d3b27a1e99aa12f4f379)))))
(br 128
(br 145 (k 4 6 0x2731b4cc4e55f8da66cd12ed7) (br 89 (k 5 10 0x23cad2dca325a1d4b11ecb78f8b184a1ad32724e5892263e685b74ce1286b54db) (br 152 (k 5 9 0x4bd174ec2d86b2c6f2224e2284af2f52d43959a6b4c57572bcab29cb5487a66db) (br 166 (k 6 13 0x3030f47d1b097d28a257da162542beaab0921234ea47925e335555766686a363cd64556123cde499a3e8dae4699af29) (k 6 15 0x9354c579b64cd2f43d1746c6dc7cf64cc4e334bd1a8af2f4862a649a1c4519a5e96c71267632889d9ecbe24c42539b6b3ac6929be91a9e99a7b3694749d2f4cca3a670f45c99c6d135b)))))
(br 83
(k 6 12 0x13345c1c7b19caf28c9743ca3a528f91f25aa49278f95557dc666c1139424e61729ca13334584b6668bb192e5190987b5457a624ba0edb)
(br 88
(br 96 (k 5 10 0x38db57d1135d11f51d33a49529c9214e53338cb412e42d24429a68e3c9524cc9794c349ca52ad) (br 107 (k 4 8 0x10f46c949ed855dc8daee972669dc1d23) (br 109 (k 5 7 0x224b325c87a3c1b46525c7bada146993d5464f07) (br 85 (k 0 0 0x0) (k 7 15 0xa88792852d44e668b2d4968b393a369743c5692d2f4ad0d443988be2523ccc4da17a268da86a5a85354ad64d85448914852e25299ab499b54adadd66282a9c7cb1a371749d2f56c46a1b51273470f2aacce0ed3)))))
(br 143
(br 58 (k 5 7 0x3044a9e449524b94a42a4b96989749cb96a8a49732d60a5289) (br 53 (k 5 9 0x18c19d2f5e9aa46b4d232369187b2e4b728e9726da62dc5b26c9f9995e93) (br 48 (k 5 12 0x60ce54912e57ae46d99b094a42f284a52ad254a92e5a62b59a29298b5a54a3529609aa89) (br 43 (k 6 11 0x9ea52971cc98a0e4bb4c698e73311eaf10959926126973348569ac63988f2145ccb5095786aacc7b26cad27e363366689) (br 38 (k 5 9 0x46c83a9ad3292af4a434d5a6a9824bcd56690a234ad214c154a5289) (br 33 (k 5 11 0x5453d4a425c9526c3792ab32a4b9698a92b59a15a949528d24d8212eb31ec9b2e5aa89) (k 7 15 0x1092e49ca133d26624c9f1ec85254bc88d84ab446aa4b96989315a694bc598e249a359a166999cc79166368e64d8b6489269715acd6a8af25c9b27cad2e4a960a24b1a728dca4848cdbc909c69399e8d336cc144a5239)))))))
(br 73 (br 153 (k 7 15 0x2857d4b4908d52d6121c8925450934a929c9345c8d328e0e1cca384a1e63051d5d3b5ce0e91a4219b578d8b9868a3dcd8f87a5a7929a565494e55183859ab4b58493187d542ce8e3b856b05ae43c4c6ba7329) (k 3 4 0x2925ec6d0f)) (k 4 9 0x16725d4546d825cd244bcad25e8f69af53b))))))))
(br 107
(br 94
(k 7 15 0x12b2925c8bba69b44f4ad36aab5b2363b8a63152956890ab4673548f9e93643d474ed134b51bc28c55fe9a1be6a91c6a9867e970ad99a8a9093387a3680cc4968bb44eae44dbe9fa664f63723252ccaf290ab2348f22c929484fa36d213887da4b042d49148533588df62a1707)
(br 157 (k 6 11 0x10142c9992d85a5280ae49994e435459483a963575bd634ce16c11139fadeb19469990144dbec521a25f3383a2e6fadc5a96ed3) (br 150 (k 7 15 0x48cc12c24da56bb2869329c9fa5ea6a473324648d4da8b14a694d99dbca4ab28ba9a6154d8dd1c97a8615b592e5494e49ce858229258a72c1c285ca5cdf314f6137571fd8758cdf4ce466985cb1551a6c2c59f12d49729c9b70116337d33919a6525214067f3d) (br 164 (k 6 12 0x86d548d5045067ebbab6a69436116162a16770ef85182aea9a91cac5896f070b762962549aa699773d) (br 171 (br 59 (k 5 10 0x97184854c89328c51aacb584923536b2c534ca6a62b718ac1) (br 80 (k 3 7 0x4b956c534cb72ecb9) (br 52 (k 4 6 0x49a6c5d9095898aad18a5ac1d3d) (k 7 15 0x10d5353d0ad2a5766995d5c96e62ee4a193f91e049ee742a4c1328a93060e4d85cab284ac58d3155a850f22891aaa98d536829e96a3128e998d3858672a57680855946c534c9f952bb20eb92dd263f058a7284952934d8a956a0e9e9343293683a7a5b)))) (k 4 8 0x5da6a6acf54d29a4d18a6996e5dab48d))))))
(br 109
(br 105 (k 7 15 0x28c47a5c54ab294ab458a6c498b198897d35854492922f474cd2144e7e24eb683ae49f2523aa1658ad44fd2e2029756889554974fd5e5e91e4ab3423d07137a2a4e90a6689186168fa829f91f4cd2927cdf3f8909469711f839fca958896b270b4cd3b27699c251f4fe02b3) (br 102 (k 7 13 0x217071469f92eaf2a4bd1122253d4051f57ab456a545895a8092aab089d1d5b4f533589332bc57c9e1612e438f647c250b80a3eb309724d661829fa0ea358942569071273b9269721d56c50954bb0e3f8a35ed45277214e52d6f8b35789ea2e83a8d454867e8f8932cd439393f2ce66a7) (br 96 (k 6 12 0x10f485134a4518fa4cd362255a0975797b2728c57ccd670b17a268bd4d8b2868bd26d1219496a1ab34792a4e4894a55ab10b393a1e51893d6579525294b8b925289acdbec513344cb3ab85eace4f1f) (br 92 (k 5 8 0x50b7c9915653a143691259a0ea314e4d8891b55e5196683af539) (br 90 (k 5 10 0x28c71166df097585274c8d22b70b45eb249e1294a3ec5) (k 7 15 0x2b294abca31219f95e15adf58d2722c792be8a41d455188928d3199a9c20eb1518a31c54ea110f4b8854cd1283a6c23cad4b8f229d46b3095599365094e0ee4da0ea727c96932b32ac55936bd13244a52ad4b8ab12ea741d0a26f0f55c87a434d3664a9123da424a62f3f21286a16b32ae85aa29093d9fc1d46c5))))))
(br 105
(br 89
(br 93 (k 5 9 0x5093e57ace5713e8fcdc4795e4fc9c284af4c899478bd6aa5c3497a2a55e87) (br 128 (k 6 13 0x5797b3755d532774749d3326ea2a7296aa655d2d4e6763548f93a670b4fc2677329b81509335ea5b1b26e5667657a5b0d129588f22b59b1f) (br 88 (k 7 12 0x2830d3346691a8695b6745b9feae2343dd5f0251d3f46ee67721290a1a25c9f136173b10944e8ead9854fd07255139ea164fe66a109128d2142d2e2453e28c7143af485a668da7e27b5789cb40dd551e5134b981554795b8734cd914fa531f) (br 133 (br 58 (k 5 7 0x953544ba8c3ba642aae64ba8faf12a6a9335b1428f97b07) (br 48 (k 3 5 0x157245214cc4393e7f) (k 6 15 0xb94f4a4aa22464e99933d1a422f6121ec9f8f85c9a4af37a252913e5e9323917a3f90c4793e13ccd3f9344690e4f85511f472b55d14257a5d1257))) (k 6 15 0xbd1aa3894219a39af46916d1e25cde3b9323d8995793e2264a8f24896a5099a8d17250adc9f3f8b905d1c5072bd7a3d9325097254a24eb1f)))))
(br 77
(k 7 14 0x13d4a4a3a6e8baed013261fcb12f4bb2f82faec4e2c46a55d1717a6d21cc49e8874de024de668f9ec1b50d6157223c855ea2494a3e5e9215da5c5c95a57890aed1f404935e91f08d36aed6b4d266a8858ad5419e8b12e4892f63f07)
(br 92 (k 7 12 0x24c5d9274d17c28e9a4b70a8929a3f9852b6ad2264251a5c2ec932a495b991f404bb25ab14a55a4a6c21298b916b12eca62432d5547944cc4a39474de669491b43d1780cfc4e61644921225674be3e4345d15ebd0ca41ab56307) (br 74 (k 5 9 0x1514a50b404612c45692ea68b183adc890932255acd) (br 71 (k 6 11 0x40529126669ec5f13e4c9525195e5da244a5011d57a2846f5d9294056e9711280a533120294cfc49a1707) (br 68 (k 5 9 0x972bca912e4995ead13e6f848a8a90a5c58a7caf56af44c90a25c671bcdf11aaf24d5abb) (br 65 (k 5 9 0xb1569ec5f0ee4a49ca8a90d6ca356a5c4a55b3103ca856249a1707) (br 62 (k 3 5 0xa94c47b17aa4cfd07) (br 59 (k 5 10 0x85a3e80af45eab4af1092b57ab1080ab52e439465495e5eb34a6a0eb7) (k 7 13 0x4c42f6b6972e74d2669bcfc2c52f28e629f8bc588975da16412625352e9feec98a7e3d8bd17a530ca414be5c2a66217a29d6d2e5469a272b12ee7f613665794d334f62bd2e8b8bb44e7f3d05ea1a9711766abcb758a162d5270715e4f89310cbb1469a24c8dadc90af4a9aecaca0234a534d4b85da6e971b67e16b394a4a99891f42c5eac60ead))))))))))
(br 111
(br 106
(k 6 13 0x10943507087a72a7668a49669ca9d5789a5f3316a5ba373d2a28d9464c4c187853aaf33898bd2de12b121a5ca12426ae2de77012462249741cc1539370b11342d1b1a65a2b4b349884ab57abb)
(br 102
(k 7 14 0xbca9c292aca9cad99985510a395e8d166609ed4e8914ea0cf424566358ee38951478bfacc931eca32bd1215184913b35fc9e9ecaf5091b4cd3d56ac42e85a22849956b3142b12dc518fea708950ab6122e6b32dd2d8da1f01057a5d4d41cc15385891aa728d123048d4a822b5a1697a4d1e51350c2c41d621eca30a4934fc491a449c254957883c25495384ae128da0e89a347b08949a9296ac5664256ec5)
(br 94
(k 6 10 0x12124287a0ea71294ce2683acc5195e28d2ead91216e5dc251b44e464d51b9f83cc2513598a71e484a8c9eace0ec5)
(br 93
(k 5 10 0x172a4a52bb9b456d6c93a6ead95bbba7e8948c49acc13e424992d24cf2359628da26c1)
(br 92
(k 5 8 0x2bd0b4a49d8755f54d968b129d0a42d0d41d5e4ac9b41d42c5)
(br 91 (k 4 9 0xa72c45cd2d8da1e34a9294a12c5) (br 98 (br 148 (k 3 6 0x10942d335149ed253b) (br 132 (k 5 8 0x5390157cfc4f95f0714e41d6c5795aadc8c2c4a34687abe890a34adaa8f2b3) (br 60 (k 4 7 0x4990a50a5aa72761deae96acc89) (br 52 (k 2 3 0x14950501) (br 68 (k 4 6 0x2b449acc41cb31b890c2d51aaa7eaf) (k 6 15 0x44c4ba5a6089357a921dc534ad0641d3f4d92341d3f51913598af4b45996349d488744ca32cf3241d23524b3c496428d492ccb2391815555e5092b4f69379)))))) (k 5 9 0x3ca265dd532932f53cccaea5a5395aadaa2b107d4354e4a8892a55b0b15f29))))))))
(br 106 (br 83 (k 5 9 0x2da7260c2d1744c2b59a9ea271f089a258526d3d8f89b4913351512bd) (br 92 (k 5 8 0xa890b44cb72d23651962b3933859233062693139899624ce5f1f) (br 86 (k 6 12 0x8fee4368c447d124d272690891b63f8113d9caf2ac952448622a489268d35704ba4d12268d32d152bd) (k 7 15 0x4692e11a4cacd0e4f96e650873296e590ca6b0934d8d70d25a5e8d2a4a1271292424795e9f45b8de4392e25d668302dd24831b52e21d32549464d8b324ca34f8693fa248491f4b6c20da3f994b55070a4250b47ee623f2715c5e47d274dca655d1f44e7a436562272d4f5454249ecfd368f)))) (br 102 (br 89 (k 6 15 0x8d1f4890a498ac14486d1f4795e9269ea5c7f21c4051a60abc1bd1260a9ca12569e912a31264795e2250ead) (k 7 14 0x10ea32dc5babc66539565094b9413698225d12ad0da44a3c9fab645e464dd174493f48d5e28d4142c572264b08945d32631a4299bcd6b2a9aac451a4c51af52ea10991425791e389468d22c47af51228c8322c631bcbd2ad2e22582a7)) (br 96 (k 7 15 0x2672d6055716d17214bd18a5c95a398c629d1b2de6617b174fd2b56c59c7d0b2792d2f4f32111f4cd59909ac3c89e4ce3e5252986cbc2ccad2b8aba7e8f3389b2a4c52b62e18b174f8499fc9fa725b273214b8bd25b2f53c4c4e48596c4d969265ea8c4352e9588d4d85ea6d0d4789726d122252911294a5d5ab1) (k 7 15 0x12144c349421e50b6b0891fd335710b2f13e5395e4923e498894297449d2e25caf9f96653029a5cb348d2b22532710854b8da224971b67e670974994225c9f42c6c24c874494e142992c289425294b84696a8726c97265664a4daad09f4b9124b5572f5664dc979182d55e7e8ba8ca491f49d1727d2f4b8adad93d4bcad4ae46b7)))))))))
  · exact (br 144
(br 94
(br 172
(br 138 (k 5 12 0xb1468b150afab4ced5530c34d895a6775314d6266749544aaad331) (br 128 (k 6 12 0x13755d1b4bd2b5a53b25e95a369da674d132509725aacc6999a63a3634cc749d355690a892669ba76c11b64497331) (k 6 15 0x4dd351795098258aa2bb4ec4bd4909137d1283a8483ae450b4ab48bf41f3ab6c26b6c5166488ad1748f37c8524499449135c846c1d6260883984c1168b1304b944d5e2a2a12e66333)))
(br 154
(br 92 (k 6 13 0x4ed3f5344495a1b68794c42a24bf2b42a225612fcad00d54606aa6fdf425da6429276d9aec09be651be8f93e99a167912e669be938df2cd3ea1) (k 7 12 0xadb49a4cd07d262c08b1669a449b4a841a542911312eccd4795a244cd4c57958a241f4cd9eaf2336a26289158a642ecb19e844d6d8abc927334bb9989fa639d3354da893b4cd2f3634d85c245454dc489f966992a6b127e9120612bc8b353492212d32fcc336da95e4d211ed32ecbf30c7131c992151301))
(br 190
(br 92 (k 4 10 0xa4aa70b4b53b4dd3f0d656ccc93c049ba7715) (br 132 (k 5 10 0x2748593342da62b4d342d8e6fa2453533011129fa4437cd228cdf289014ca844d8bf28692b1) (k 6 15 0x304b10d2489b6479be536021369158e24488fa4fd4d4f4d36908f98eb0b4cdb44b6a8a89da9b898096d245626096d24545bc8b7306d2990d24c88f37d121a45126533608a12456349)))
(br 196 (k 6 12 0x2a369262314df23cad50a24adaa2a2a64a888f44af24cc04a2c2419a8f2646dab4df448892dc99a88cd9e98a0d34790a89122998089ea845089b012b6134d) (br 202 (k 6 13 0x1016a450b4225b69665321af534bcc340ae4d09329694260d2480aa22e4a1b6901b089fc070309262ceada85a5a9dad2225628092d4ed4528aa8a77995a5325453b5ca1371) (br 208 (k 5 10 0x13d5150126569424b927aa2c2ca2cec569696056d8484491a48c2499808c327d734d) (br 214 (k 6 13 0x18a8aa85011314fee2c0aea4dd3bccae4cc9a45c962609e450a025ca2496a77a92c299a6296a7a8593d9dde4c0b32b0ae309) (br 220 (k 6 12 0x5ca1298e750b4b55f514bccf450982a2b523ca62454d2b3ac0decce8c5bd2a2c09746fa7d72a4846c04b928599606134d) (br 184 (k 7 14 0x8a98a97a850119166b0298da41a7696693dc0a8a98a2460912589e4449824893b4c5623cea448a8a8aa62609c5695b567491335324b55f44de425ccd37ea685abea68ccd54655e5693346c581e68c530db16078a4ef4b2d44896d450b239551be66da52d5e4ba37cd74f8b4d3537d3ae41e69a5a885e74a8d3531b4b2309) (k 7 12 0x404c1037a844dae4c1b4a9266581849a4455515cb5217369226026096967599606128113dc0aa222fa5305bdb4981a489ea5aa8ad2b6a844ec24c1cc85b70eaae6430ede2e46f49a2f695273a3153d524c14072299))))))))))
(br 88
(br 154
(br 143 (k 5 12 0x4693a244b9ad89cdb6d29eb4cbb30c2b48db6a725cb1cc525e22e28a26b6bba0e59b34b6b3b31) (br 157 (k 5 10 0x10b605130a1694b53c8db35f2e89d6c54e2656703692033f2b331) (br 192 (k 4 4 0x55cabcf55925eb1a270b) (br 171 (k 6 12 0x2724496a84a37332d2acb149ca12b4ab2a0aa687a5f0b2724e95abec044eab3510cdb49175b509337533d) (br 206 (k 3 7 0xb99436d5f45d2753d) (br 87 (k 5 11 0x274cd4f4aca726d71c8922ee3913692033f1268b97f074c4a8a72a0ab3ab) (k 6 15 0x2d2acaa6a0ab48b9568d4f49d0522891ab4b34a0aa29e8732259a4693aa12f25c4758495554d51ac934136dabe8ba4ea7a45d9a5b15a66a7a6f9b65f9866919a6f94156542771be4f9095654285)))))))
(br 184
(br 190
(k 6 11 0x27eb942499a029d9398f9595b542ad2029d93b1463e5d1532e5339caaaa0c34a08b99ca74dcaf2accb53d)
(br 58 (k 6 14 0x5f9329ca8495314b94245793950a830d6345d282a985dae46924531b4899d46b32d0a1426da544914c73ac6a753d) (br 46 (br 158 (k 0 0 0x0) (br 150 (k 3 4 0xa0c7d0b28351) (k 6 15 0x6349d6752f435334c41454166b5a34aaaa83ad5694186d5cd298e62b9aceb1a4e99a28ad2456825acec0caa0ae4c56693a5aabc5055b1f))) (br 202 (k 6 15 0xa11342e53954542a0aaa555415479a7348ab6b34565515559b9d6345658950a82aac34bcad298a0250ab227d7b5c9128689a225894a82d1344566cb44c85a9d) (br 214 (br 22 (k 6 15 0x9dcc58d4353d4b42850d3352d2d676aaa6ea8d65891614ed554b59a48b02434cd4b6b29913f96a7662b1a6695a86ae42e4af47f4a0f6ad50a822696a694a1504b58699a9ece4aa96b09) (k 5 14 0x15a65314291e5415544d6758d18b0d4f44fd3b4e542a0a12cd2b266b132d)) (k 4 6 0x5058109be96db5733b1f282abab32d))))))
(br 190
(k 6 14 0xd31ae991d485aac8fa2b954ec9d863994c0926b9a76a4a249518ea1468ba2770b404a0c561a55d7313389ced5a5053b4de5b59)
(br 196
(k 6 11 0xaddb450e0491334335326932b6922a8faa73927a8699b4913351045508a2b4a8252551504b5869495050d46866ced535a541b6850b4ab4ced81569335465b59)
(br 202
(br 172 (br 150 (k 3 4 0x5fa575120f0b) (br 134 (k 4 4 0x4c5552770b27687a4f15) (k 5 15 0x13750573226b5cec9caf757202a893457d5599a3693a56c0a5eb98c15a6769ba82a8a92cd))) (k 5 8 0x615070aa66b049c9729699b1f139c0b1aa9ad2bac5551))
(br 208 (k 6 13 0x96b6a9eb1b4115556a1a19a38a645693e86ae456a1b39a08ad4f4f25aa5a84eb4b6a725c941435494b6b27519a9c8bd96b6d67449d6f9dc3462b3549302a8cb6b28d) (br 214 (k 7 13 0x2db072ccc14fc428eab685d4352b6695a96ae4c2aeab6957c0b92992aac2aea47d55b6ce48b933b9b3a4deae1948d504b59d8652128d269374e49ca76a122b415559a4dd3122a98cee1a2675728298dcc0f260e6d011174a4682d11542a0ced5a6065b59) (br 220 (k 6 14 0x22aa8b350d4b53d1d4455512eeeac2a5a43551674ad4b4bb5909ca6ea8b0a84a62e2b3aaac34cd4b6b28d) (br 226 (k 5 10 0x334912dac09a47923e96ae5c91565c8f3a927b492db3915786937b6957ce98196a9359) (br 232 (k 5 9 0x2d2cd434b54b42d53126339b6a1a96a349699d6051a4511a2691586a5a75) (k 7 15 0x34ad8b936d6a4b9435390d2a4a1ad49496691f4b572335759c974429a5725c15e5b1508a18689a2a30dcea922179d6f5b56965a33a28aaaa0b34a0b3b0d2d4a8cb4bb5921a9699a4b6b24e549244b9142869a596d64ea452da6696d244cd4c96d3367213b264e655e72bd96a84db44ed494e73acd30ad8b52a0aab0d2aa5473ac0cb6b28d)))))))))))
(br 160
(br 92 (k 7 15 0xabbd92d618c536cc3869152767224d3e2d05a6561a284934f8e46190b456f6de8579b4ad2753e4555186d348fa2b7d0abbd8b72661a9c93e4513aa8a3e628838fa66b15025d2a221bad5357d8a9074ac654e9a45f98e618c334cd74c9d41d63e628ad85aa335) (k 6 11 0x4b6f2ac8db27d42790bb315834911547d8339046c551f5458269174629a69a93a751ae6da2a2b48d4fc7b4558a36d9a142391ae752f2c8ab68fa92c52faa699b156093a99))
(br 154
(br 92 (k 7 14 0x41c9962db4619325fd345790aad0caaa96a9d15622942cd08169418a0240c7d3b14afa328932bc31461a6a056a3c9742dcbb30cd7335326905db14d734cbf50a72448db264ab30d6a634f2214ba27f7d3e8c335d3a75) (k 7 13 0x4993dc090a5793f9da645d9a4791d48107562a446f98e499b61ae5dcf53218e6d912992355a1134d4f42c9128d204c0b2ab6ab2a68bb46a658a15e991a43491a9caac9166a8444932468db2ecc337c6396e559866da6481568246b69faf2990a14695a2e8eb0915b592b2d4d358b01))
(br 184
(k 7 12 0x2669da736d2d4c51741e55528445d6901beab49ba770d0db50aaacd2769b9334dea32d18e559b66b8b6a8aad4f50d628db668db30d7218a8ad650d66466da5824349dd6450b4a96e260236cd7336134d)
(br 190
(k 5 9 0x109274a1524a4b04569425c8acab4b969959454b9618b930cb56d9ae2b30129c30eb3152ed8299)
(br 196 (k 6 11 0x335334d09d4249931569a6c0419a62b6c9f44a92848db35c2342da6b14535b65db34a6ad53234a8416a669ae6d96ea14c84cab61281) (br 76 (br 202 (k 6 9 0x545374e46d22acd22b0d112a8cb454501455722dcbb35cd35093a4049d2e45659946a858a23e8ab6cb730d9b4d) (br 208 (k 5 9 0x2aa5aa1a66a5bad18280a34969d466a925258223e9d8f4652d572425914b6034d) (br 214 (k 6 11 0x22b815459d5545465a24d175bcb0b1ac0cb5424ed839914246aaa5a99a4f772a8b330926e5e515ab856a9a66d14aaccee64dd15c0899a2ac72dcc134ccd35e76605795465b59) (br 220 (k 6 11 0xc5454b9174cd2b52d15a46ab234a8a66886b147539aceb1b51275155c8acd4486b151560981544508a25a93b8556612285596756154509646034d) (br 166 (k 7 15 0x5a9b66b98a55104692b74515a55b3462a664bea28ad654918e6babe42c93cbd536d8d736d564f92b47d494b586b9112225c158585664723ab1a2350d62a2ac134ac2b3aaac045084eb1cbb34cd75a8c335d5a544a11448d5559b09) (k 6 10 0x435494b418280ceeda3161a3065a8d0c530cd75a61a2036d314fa2d51a515c55b5bd69599969d486a5a8aa025d)))))) (k 6 11 0x3149da5a244cd4c5590a6922aac3a5a4f98759448acb7cc334b042b2c8b14cd2c8d20ab20d8e6999a314836dd6512a1186112a16696b09)))))))))
(br 128
(br 94
(br 148
(k 6 12 0x2d2d35ecaf2ecc75bc5eed263d742d76f2d75da3a5e11b4d95c3c449669d98291a173306b9a697224b33068e988d7a18d32ce7b1b0ca25c656da5e5dd2f1eb225a91b3f)
(br 172
(br 132 (k 7 13 0xcd0b55994ecc8c2d5214ad0c2368c728c8f2eefa1468d1974ac896a9911e5ac8fb491a5aa4425c6d2251a288a9a6caf12eb7b496a8114650d3db589a479761695eb10bf2c4a36998a6b9b66685a18cbb2dcad334c2a1) (k 7 15 0x50d3d29aa3aa6abccc6d9af3b0732d542489622dd82284812c4d23049218cb123cb9d55322aa471749f5c92750c8d1829b1264c95a428854d55747b4d130f2872326a5b931698ab9a7434f53b8a8d34c4c193c5c49e8e95a9a988d7a18d32dc5b9a74349e7b1b))
(br 154
(br 132 (k 7 15 0xa8abaa1ddcabaa2aecc497d3523041175755fb22439316d8b9d5d5b4cd27978972cd4d9e98cc095a5b9aa4d29aad8c749e6229ad526485448c74ce47971336d9ae535a68f0a16d9664f5af3f18e99946bb) (k 6 10 0xc747cb34c45e6ee18f77448b95e69a2e66254c3d231669189125eb944953331124c48954899bc8a15ca473f))
(br 166 (k 7 13 0x31497a7a66a4459efe8ba84c10d530cd35f90b1744748d9a5553fb390b0add691c5d6da5eb90a72851b214c1668cd348cd4bcbf6a52298861b4d2f42c6aa6d728912f5caf29911268481164692ceb9246d22244d913691e8892889922491be8732b4b095a891b651a6497a451a35cdb3354309) (br 66 (k 0 0 0x0) (br 190 (k 6 13 0x286b3d4d57133a9895e05715e4c1a386d8dd6b18e765d56736e875d2776d2a697ad68b9793068e4ce7761312349526056db495384cf46049b224bfccb22b0981c4af355) (br 184 (br 92 (k 5 7 0x48c98a7f2d2629f944449365fac35519a5565a57ebb6913ea1) (br 132 (k 4 6 0x91912651524496298ad46751256aba5756369) (br 76 (k 4 6 0x51cb4b52db890dbb6b2a10703992db79) (k 7 15 0x2ae51a1f2d644b5262c099a304812847d33a96cc4cd349752fd2f4b555306c097f5d4f4522b4c11cda4454c15492425c6120475969821e9425ae6498b021465aa5d3113196c555389262c89425ade4605316d8d366898c3d1547daa3344d9a4e235636568cd608c12b55289)))) (k 6 14 0x32297e766369585515b57908d409724896958c24a8ac2992669d93119a5fd456144af2204b1848a3244a15c9320d2892667b89034d456145531c4af2237552857284eb49889b49d2b4cd314f713a1))))))))
(br 150
(br 88 (k 7 13 0x4c5816545cada9895758682d08a3a77571674feaeb6d04b6d8d55cade41569d97475b8b42216a1d4d3b4fd41282b6d5d55cada45a59acaadb390b9b08cd0a24c9744c973ad1142db8e24caa765e6e37d) (br 90 (k 0 0 0x0) (k 7 15 0x2ed1521ef2c4d9c5cb12db1af2f0cd30cc51686da464fae4491669a5f45c8b54d4bd3d4c899228a6ae4454e4629429c97297a7a99288b9172992a45fb34ba1145d2d34d0c56da7a99348c7314993ad044c552489325099a628cd2b434b046da5e992269a8d)))
(br 143
(br 148 (k 5 9 0xd316ebf1a65dac4c12dec328ac70d3a3a9a98a831b28e5a5a660ce434e72db) (br 154 (k 5 7 0xb91e45da645dde4a9322c1aeab3c9c99a76226b64b8bf30e4739) (br 106 (br 151 (k 1 1 0x133) (br 109 (k 4 6 0x10b2722668ad3272c72fabbae2a6a7733) (k 7 15 0xda9da6622509534a6e8722bf1762dcd32ed2a2e4822ecc7278b32e4ba31cd62b48928ea0dcd613c91556cc72ed624e4bb4394149d3b5fd9ca2b1251d0e514c64e5458b8d39d9895e591a68b9a0b34518bf264b12e4b56994e13e20c994bb4d6646d274cd5f34d6e24ebf334a3a8d8783))) (k 6 8 0x36c6da5e59cdb4be9a991b6624894269a8d2d45868e98a5e9b8db9d869ce4bed5cc899b1b22a98c9e82b1))))
(br 157
(br 111 (k 6 12 0x534d54cc60ce46a9829aa83270d52e5a65596e355892cc8d4fd715359a4fd6962c2413dacaba79505554fd625051aa698d55c6d2ba9e9e4371b69e98c4d4fdab15) (br 109 (k 6 11 0xc5059d645d1c562cd2645f8cd5cb54ab8b1b888da685f972d350daa55e83150afb1909aba72a288d34cc55352999c3458d469cad2aba8a3167f17) (k 7 14 0x28f3355c972bd270b749d359992755ebed51aacd1525a88aa7e972fc9f27a1e533ac9339493f9aa1498a668aa7ea35889fac5321673951497425175a54d4c446a82a6c556e132b32dcb91665ba1c952668a90dacac45997367161598a124d5a2456ecd22a8bcf44cd6757e128aa2ebf6ab4c8a858c550bab8aca9b15265a6a28d52c44a4d3c1a5f0d42e662c269d9d2f26e7ed7)))
(br 171
(br 106
(br 80 (k 6 14 0x13d16a5ecb548d0dac9e486a46692fe9886d9ec614c6b2890998dc999ac86b4eb3b9087ac8b28be6421f2ac196d4f6bed0923456faa09418ba6b392b29196a9cde45896a609b66ba641b6bf868fab9) (br 52 (k 5 9 0x449826f922630f21ea1c752aa3ca64265662cca35f8b3618bf28d822c4913056e77) (br 45 (k 5 12 0x4cacc9516260ab29cb5c84a72bf0d357eb22c6faa095fca889b88892e69a35cdb4393f3a93293) (br 38 (k 5 6 0xad13a56936890ea8b88f57d26b11593c9125b672c1) (br 31 (k 6 12 0x890dc631464692e4c92a6b936791124c9a68f1664dd553f0cd64469d653daf95fc185cd7ee22e26da837923d5f318b9a68b93a93293) (br 24 (k 5 7 0x109164c122444983392be369b75915f23d454386bd7d45318ea93) (br 17 (k 6 11 0x226bebca8a87112a298c9917ecb86e9f9d431a7e10e8b9e4609326324f6b1664d97f551366bcff72224c126702304991324aa273a77) (k 7 14 0x875c54d2648d09b3cb22beaaaa08ca21c995a91bb910e9aa825b6e2a683cee533d52d2aca722c98210eb3254bf4486149d154c9594e50916a59a24599ae99c084cb026322e6646125517c09e4a690e4c86f9722e4ca3c6f9af3fea9dc468db4d8a298c755fa7a5a4609623ad64991324aa24ef9d2bea693628d0e16a2e2cd324d541173711735f15a5cd342d2652615))))))))
(br 88 (br 154 (k 5 10 0x2e41a731438a24fd323a85fa746d2b6e30916691a63592469fa2f39) (br 184 (k 6 14 0x1696454121a2e4a2564b9169598b9325d33ab69598693b9526ea1a837d1d456569ca85a144ba3a9342e61a1757d1d44dae93a6696cb4a82506fa8b89fa8317264ba3a9a46697eaf2f2a1) (br 190 (k 4 6 0x21c9910eaf9324797759) (k 7 15 0x86de5694e4bda1aae8a3d757b61498a1cceb4b8328ea0c5c994688d0851e51b5d4f4ea16b5d5d53d67462c5c869d4992ed645c8a29c932266b2212c0d651a0ba46a1b593aee4aea822ba4cadb594689eaba4e51b593ae848bab69797bc69152861a12f3055b6d2728d1759d436b395)))) (k 7 11 0x2e4c511eb727a3166a17341a6995535b6811b61b6a94e559a095936c5922509a6a341dc852bd8e609ae6989cae428572c735c56b14a9305b6992b2578b244a12534692bd3208f2ecafaca66fa536e223571534752e49e95e99a084c9023495f0945d0f4e66ac3)))
(br 87
(br 192 (k 6 11 0x34cdf212c50b2bca12316528d0c546cd419b594fc9dca91a4e53dbe93f43e524fd3148e6ab10b142da6619824f49d2c58e99) (br 206 (k 6 11 0xbb19a5548a3a91abeac42a4b9b99124da5623d7e9ecd44251a4cd34314a930481b49622e4c1644a2304b1aa8c337d1b29) (br 213 (k 6 13 0x595e4bb5ad3f4249fd04699b69f97735186699b7292649eafab597694a6a2ee7ea0ac4434cd656b2be88f5ae825051a42541a68d323e6a31d324e50f94863b6e7f8f) (br 220 (k 6 9 0x5c9534118f351524091b292869ea7e236825f4cdb8ac46996e618b0d553f63a64224c12a51a2048da08a92ec8d949554fcbb4c95b5553f5056373) (br 227 (k 7 14 0xadacea8aab4162421d622c72a2c4eb595f49ba828d11b4d27e479bf351a65b956609b65f98f29156349665b9b660986992122a4b9a08db1d66a1a42d1146094461a048d948bea6ab5a53432533d4fd41588b72ecc118edb30d3373) (br 234 (k 6 9 0x4a48a81535352f2536b29c952a0a528d19a2b2cd2748a5651a2753d9aac46996e5d9862c5295558e99) (k 7 14 0x5c845549ad348eb412838908745d6221ab6ac72a2c4eb595f4a0a344fd794251b4d18e6fcd42c5a65b956609b65f98f291a65a96e63986991024257d665791154269b592a51a27ea2a048da086d9a46196e608b46091460972512048d948aeaaab5afa9aa534319b3d26b3f505622dcbb142c730d3373)))))))
(br 185
(br 66
(k 6 14 0x69304792646391a5b9b64cd0414279a389ac0ad6aa976a9a7a5a4a1a0ac45f9be2e4bf6d98f350c55f9824cdb729)
(br 59
(k 6 13 0xb12fcc1334d529cb72acb31622c59a609aadf1466f9a6db0d593946c30b72a51a31e6a4c8a1d65694bd3351d314d493d053f588795e460a656936daaa1)
(br 52 (k 6 10 0x25c9f2dcab2cc5d8de4f92ec310e4f92edb182629664bb7c60986669aa4b9b6bf13e599565b8cd314c16f8975d94117e9745db6a1) (br 45 (k 6 12 0xc3334db46c6d99adf12958b045ba8e3394e438d32febe57f1625cda6db54619b669a649a93e468db4c8acd1d3f19b3d5f4b4d05355893357d791e45f9b6b9265aaa1) (br 38 (k 6 11 0x51eb22b66ab11d42266a8d16949d634153461ca42256960962d511a17666d6571505620dbacb32891b6790cd3cde499da5aaa1) (br 31 (k 7 12 0x25cb73044cd5f2e5aabf3345b9766098adf1624c96ed30e65197669b0c879466f9a629e66db0c734cdb4c8db9a8ea468a1d65535a53f4f57d362b4a1b414d562224db1595e4f29fccc6397269a65aaa1) (br 24 (k 6 11 0x2344f6b29aa82b1069b475f4ccdbac83197e89c48cd5cb5446a829485bd7c8da7f1717e874a5620b3afb42c58da6da1c95a8a2febe631d5aa93) (br 17 (k 7 14 0x50535535292528d26431932d51aa6097e5b8b1668d528cbb618b7698d36d8b1504a94d5bfb90df9a8871d4996a93d51d552ed6230cdb94e74549435552f4c53551d6257cdb6a8d3304c336d33810db40941468c7304d336d3228619b59a3a7aa0a6a7913d505353ceb497a7a98a6b815acbb5886d98d6b4fc6da2eaf9e4669b6b9265aaa1) (br 80 (k 6 12 0x1033511254a828d18e609a66da6421b59a183cb03595ae8e9fa7abe95949d156c569a088d9aac499abe57d3336eb20d331a7f3327edb3135f448bf36d722cca72c4b5304b936d32d5) (k 7 15 0x13d5054d4d5292528d2642e4c63ca7e4cb544c8ad2e4a91d48da089e975a1625952357d2d3415893f9a85b98c5c9b6871727510e53a65aa2a4bb94ee44c855932c4975ad6548d5f56236cdf9a8871e46da9ab91d4996a8c336e539d1475653d5f5624fe6a36e524c8afa1cdb265ab81))))))))))
(k 7 15 0x22b595e509342be8a25155fb88bf5f4d220d8b36cb7d7eb2cc85949d59c4879566f257d179c972d513f2e5396acd436d5a3551a36d3536a6449eb2ad893a1f599ba5e5656da3a7e9e959b8a625666ab1))))))))
(br 132
(br 88
(br 80
(br 142 (k 6 13 0x75ca8a3c188d1e53241d855a6bed32f48f2ec598892cc975db3483a4699897ab97ad71565eb6c48cb32ec794ca0e57c875b97ec7) (br 154 (br 152 (k 3 5 0x2aea9a7f4718f51) (k 6 15 0xa25fc1c5facc2b33355e0e368bb59a469fa724fd2342f022753d2f6a26114399a8e2edc1adaa37f0cd6b9725a9665b9b6605ad698ab5f9ec1a6cd236b24e8d3a197eaf)) (k 6 13 0x611325191f495b4bfda423cbb5f51a5b73a268c736e1a604791357d9e97d1569d91a611662d1ed5a1a6628ad3144d3d84d57e54bf8c24533ab6a359a10769ada615454323d273149b5ed6531)))
(br 143
(br 148 (k 4 8 0xd3adced474f4c328e9eb14db) (br 142 (k 5 15 0x41d23ababaafab6a8a8f395a5530d3a4cbca9ccd3710b5de92a9b0b3d) (k 6 11 0x525912aa23ebabe88f5e93a2fcc33155b713343c8a2334ad5b5ad5744eabb71aa895c88ad2f49dbe85f97b6d2756ad5)))
(br 94
(br 90 (k 4 7 0x4d91e538a942daed5264a3) (br 70 (k 6 14 0x9fa0e91994949235ed3f456a2a49045f93683e4447de4294c451a0e47a624d179567428aa62ad1915f5329895a89) (br 50 (k 7 14 0x34d0b2a494a1634e662cd3f87883dfc2d2bd4642d0734d8fa52533128e85a52b6ab2ba93fae84dd24b918e89c0ba26f585e090b4cd3dd093d4a559d8df444a46479ae598ad26463a5ca3698972753769) (br 40 (k 6 12 0x10b2a4b32fc1245d41ca31bad626a7e146a48dd3f5aefa13411224f2c501d51295c2cc5b493f23efab9) (br 190 (k 2 3 0x3ab14ad) (k 7 15 0x926f415074250b46d56de5497349aae4d284898e99e96e234a47d093dd895d4f7665c5814f79a894c44297e4c93d56929545721d4214a724c992393b526fe796284cb143cae616354a335cc52b5376918a2fe23a5230b14f22526a9e42ecd50b26d5b91))))))
(br 87
(br 95 (k 4 7 0x34c21da66193a6da148f) (k 6 15 0x99b6d070cadf13251b1cb508d4289ea15a68398e5b81b89a94a7e1b6fa515548d6fb1437d8a9523cbb0cac4a529aafa274cd28866afa894d52baaae45c91e5b9766d9569b))
(br 157
(k 7 15 0x2cd352b4b88669449e9e5be46846b7f42c52d4b914e5c96ad52dc2ded0b627f326a34ce2a27ab3314b9adb0a334accf6d25a90d2d48d4d662d32ae9987726a852dda66d869c55336aafc6a512c2a562567a5f86297e1ec8756d6c7f15a4c946ab254ee146894ad3d2fc3990e2ccc5669dc462b6771fc951886ad6c7f146ab2e26aa54699465b1f8ada62772549ac7)
(br 164
(br 66 (k 6 10 0x55465234451d4d29a5b4abac2c741963a1951ba11858ee540cb8123cbb6463b7d23a50d59668c59e8bb556fb35) (br 52 (k 5 8 0x9d1345f9868f4fc62da4b8ab29ad546f9a666994334bf3293d4358a79) (br 45 (k 5 8 0x1314fc8aa7a9fae2511724a8ca46a1c6292a4793634d269927e75) (br 38 (k 5 9 0x2a25d931a3a169e8c516d7c314f22774ab48cd31ccaaa91a8727e75) (br 31 (k 5 8 0x18b0d27eaa9b43c85232b348ea3443489256b23366a25f0d5f6e26448d5a47923e3a77) (k 7 13 0x1354758313a4a8ca870c5434f232a646297eab234b890d3348d2749518e654388d18a869e4654c866a650723ca3558654fc8f3a9dc43ca3c08a95e4abe18ab21c6e20e5fd7d2b30eaa5d86511b6b0a246b86558ea3709d3366aacd544d8ca5f86162912793b88c0ef5f8eab29ab2ac185a336e2254b94c93f23cea31))))))
(br 66
(k 6 12 0x651e48d55569655316257d1a66dca45692a2551359133b491ac89919caa29889bda48d8e93d55539646fa18a5692b9117e4aa26b357)
(br 171
(br 52
(k 6 13 0x894c469a1cab112478f29923a0e244a64629d48757cab238449449f91e751ae9fd7c992acf6308753551d4aa6277)
(br 45 (k 5 8 0xb934c2fcb33ba7a511365f8d349a1c6292a479365ca646b49a9f86e75) (br 38 (k 5 10 0x619c4894c431e7e4d66216d7c24e6a16b2a42d336aab2469692363a8716a75) (br 31 (k 6 14 0x26283a7f5f1a68717244a646faac2be4c90e795aca3d548f4fc8e56d6b6b49a9ab551ab3f23cf6144b8ad62b66b553088f4fcd55552a6b5a14bc8d4d66277) (br 24 (k 4 5 0x14649a1c9918a4492a75) (br 17 (k 6 12 0x2ac871d42d569b8abe169560fe71224412e533816b45c90e55932132472ac614c4ee7926e9edac50d334c537b8afa5c59d6066b55) (br 10 (k 6 14 0x10d3346d16aaaabac897d4777246a1c146e28eab22d082548a924d0f9519a2fcdf43e0c4a97e5c8bf28c5fa7e93439976056b5553f16d7c56a0e499b6519beab21a9aafa335aaaca6475) (br 206 (k 6 11 0x954c49316a23c868958e8da669dca37160c459b62fc9b3bd7c22e3647926519beab09b388c523c9b208ca449724aafe99) (k 7 15 0x17e83913714d5591a68711e3c96a991beab0b5146e24cb5a3ab4246969ca844ce559be9aa1128f6b4798e87131495225312b6b8a1c35cbf28d7c4d4e2209129911b43ca36b9b65faaf02770ad155dcad2cdb894760d514f66a126b51e48d8e84aa24415e6b3d5)))))))))
(br 148 (k 2 2 0x34cdb) (k 6 15 0x41ca72dc69844972cd5b46d4349db89714f589bea3aac9446f98a51d3d5f9a687191544e2144b5449729917eab))))))))))
(br 80
(br 94 (br 152 (k 2 2 0x4d515) (br 48 (k 6 11 0x2252327d6160436c6b334c69f8c50b4653c8cd5da64cb8c70d467c0a7e3c976df22a2fcbbbd8bf4f8bf91adc4f8f29797ead) (br 204 (k 7 15 0x17e6d99ab4d353d2166291b490bbb4a933508aa1cdb336a64693b2ed3f5927a62e24456b29eb12b689d2048d5b589a69792c70b9ae042dd274d6ee4f9495bd8585b1231515c0f0428cc6d689d4551e5dec45ae925bd3d456b25175a5a5599ae44d2a6e4f4a9b1515ac89fcab1361) (k 6 13 0x16f5113262afa5bcf4a8cd4518c55f97b1cd23668b56d93d5444c98b1d10762976bc93b7d16ecc545232cc56a247585a6629e3e334a35d8a32dcdf4e95b16e6fb742ad124fc1d23629595f62b7f)))) (br 142 (k 6 14 0x159624a69a4810c522e0e4497e5b9666b9ba63aac5d96635ca72ecc55ba645f9726e98e6ba7c21d4d2ad463d8752e4814291edb) (br 154 (k 6 11 0x2dcab2b6336a35918e3591253976234ad62a64628cd469445ba165d932691490b67a2691a4e89eb174218b3d2754da8a62751be2ed9a81) (br 64 (k 4 10 0x176cd10b1d45729d8e5b9766bb1299) (k 7 15 0x16edd156cd0c2628bb2285998c8f2ed1a2acdd334539564996a59972db35e9a19a8905a3d92ac54572a302c55453d176c08cda8a7b4dc49151768ad66fa9919a2ec8d5357d4c9a4314d72ec6d9766bd34314bbacdf53275)))))
(br 72
(br 152 (k 5 9 0xbf6aa53830bf6ae44645aa9523e94cbc468ea5edd535) (br 200 (k 7 15 0x2b2c3629ae63a64579575266a8aa351f14916eaf6296b1d0d331cabb9b3a8fca416b4fca20aa8cbf21c83a7e8aa3451b6679628c737d121e57d22a8d569a12646923e8ae2497dc48ad65babd0bf8a94e4be3ed5) (br 184 (k 7 11 0xbd5242d1ec6a9a66b8d7c19494d51d17aa4d66ea871a66a8a9619ae354a92f6b22a6ce172568511e58a49af51dbaa8c5a8b55a5a62a2bd474c36e8b729daa1ba3c96ec5355be31529524a76bcbc555aa5aa3a950c78fa528a93a538b48a2beaf58abf) (br 208 (k 6 11 0x8aae4d51948d12ab50a35eab2dd1325cd3b47e521296196ec52d63a27ead9aea2b1451c2cac97e892d57a47d492f5ab61) (br 216 (k 5 12 0xacaf4d54749ea3a8117a9da3f291970848f4fd7a6a8ca47cbd5a9a52d51a625596eaab51) (k 7 15 0x354c52f42257a455726a944d29a5ba97eaca5e8d15e8f97ab51566257a226b2dd2526ad5462a2a4f42fd8b8918a8aa640f2c56eafa4696a8ad657a2d4b9112bda685eb150b15b9ea9b8f29cb591f4918e40c7e3a5cc4696abd2b69fcec97b0abdc7e5222a9363d3b25f1f52444af5ab6111527a8a96abdac91f524bda69498e89fc55aa0d31d23e5e8d34d2933533a375155a4b55ed66a3c1))))))
(br 152
(k 7 12 0x14d434b8b424be9a9d21a354c72acdba6ad5354a46392f6aab4645aa6198e535354a50737db64a469c7e5ebd06da065234c9ada4dd5e8bb4551f2f5aab90b53757aca8dd408ea468bb4a66a644b54bdaaa9)
(br 64
(br 184 (br 92 (k 6 15 0x2ed0b6a94e5b986949ba6da76931275703aad4511e5556aa526e98f1f19aaf097336d2288a36e8f2bd) (k 6 14 0x11f2f53b2bc669c45ed84354c72acc35a93a4c90b5e99a0f4b5569362f4cd6ea245f99a5a8a23c86f912bd335baa9)) (br 176 (k 6 10 0x16917663986b53745ea5285ab4cd0795e95a6696a2dcc76e9576ba6447e52174895e91f55d3b2f5aa37418aae57ad63ab925223ed52f529d296a1bebd335baa9) (br 208 (k 5 10 0x1bba916bc117a17a66a35275f95a4d8cd6ea244be9a94a729a866da45119add2d6a2b9) (br 216 (k 5 9 0x652b4713745457a37e52535694e551565aa9aa249d844d457a6a91f2f63ab9) (br 224 (k 5 7 0x2bc6e96abd15a105ba4ae0457a76712525e9aa9a8af47cbda8ae43c91a8a8a8af4b9335baa9) (br 232 (k 6 12 0x181664d6b54a90cd18d3b144ab44a342e5325491b8909e99a892a28aae69ac4af43034d48d6a546d2468bd6ec7499a7b3516922b81448dd556f359) (k 7 12 0x36ccd374df0594c88f264df185121b644b7572bd0b95ea145f9865499a6fabc999594d6168ad5c8e91a655895e854a34b5555aa94c7c41d151b55a4a8596e8cd354e212ad52645faf4cd0bd639be66ab49b17a6f99add4482fef2650f6ad22471375522772925ebd2ae8f97ad50898597694cd57381)))))))
(br 56
(br 176 (k 6 10 0x2a4b5224645526e96a5c9d54d23e5793ea493b47e5224e9a991328d024d12bcae6e21c8db335511d5154cb12d5) (br 92 (k 6 12 0xa8a2ad51d5b11ab3b1322663a6ad5c09342d12a8b56e28ed245b9323a9516a86da647594c7c8e8db4cabc851514569a6aa5381) (br 84 (k 5 7 0xaeaa3292e2750b528b7a6e951c0c7428a2aa896ad5) (k 7 15 0x17118a6e96b1d2e29a96a4a9d4bcb2a94a3427447c77438f63aad6e21c8952d4a2d51ba6a94d356ae534d54a63e57a921124e9766bad494a0e9ab149792aad0d66d92ad50a26eb36e25d4328af5adc7829932a4f857a931d4c8992931db890b2eca8c7d156a91f94e44ca8b51bb1d4c8dda68b594915133291514a5333519a6ec76e22ec44b6b1f134614544e9325ad45ab8111f1dc936aa5241c9b2b53279))))
(br 168 (br 92 (k 5 10 0x5eaea4a5239799add55418d6b8eaaa9a91f94929535353a9aa36c669be8ada57a51) (br 84 (k 5 8 0x44a3591252dd12944a1a35529c88ca47cbd5a844c75594a5ba51) (br 52 (k 5 8 0x3551a8918a3292a47966a48cd2f45ea7aa2abaaab151251) (k 7 15 0x5eb150d1f49510a5e95e4119a5ea9a6ad842f4c723e3a9a9ab490619bb1d23535156996288d4d4752ad6a2659a1666290a6fb6cac9753d1ac53b3447afd7a2aa5ac7c4ed245aaf5aa890cd063619ae6991e998e91d2b2895e8b535c44af4cda68c5554b5194899a8af314b547e525918a11a991f57a6a8235aa14a277217a4cab294a274a2f4cd3294d275296e8d54a6aa61)))) (k 7 13 0x1666e8b226cdd2fc63e9512bd0d737532cd132374d79797e66ab4289ba4685daf4855bc28ad65dd6532aab142157a569366288eb1465354ad4c9e43a91a9485bcccaca3b575157a34cbd2ecb735daaa90bd1159a1046b195751aa4c90adb2fefa148d52f4bf288bd1d5293c88eb6c795d494cbccd6eaaab9))))))))
(br 148
(br 96
(br 143
(k 4 9 0x57e8abda8ea8b1c544b144d8e5f98b632ed1b)
(br 157 (k 5 11 0x506de44d0b9cad2aeb1c36e2b6322adf0db44d9bafa17332be85a47452be18ab1639be6da5f3f) (br 94 (k 6 11 0xb710b6f8936b97663ac426d0b639666f9762b5af1321e5b9ae5da669fcbc8594e6396e59976a323a979628a9334de16db) (br 87 (br 164 (k 3 5 0x85d150f4cd3f) (br 185 (k 4 7 0x89b1cb32fcc30b761b749fa66db) (k 7 15 0x2c454a164a93f25d3656b6cb3314b722a9fb7c6dafc569ba8e9234be8a8a937878db4be7f8113f4cdb65998a5f9676f96e1bb7d534beabab14745894456aba8118e8dc0ee44cdb64fd8e6f96e0b16f9b7395149bc3d3fc0eac6396e6f9515751543d3fc097f9d))) (br 156 (k 0 0 0x0) (br 164 (k 7 14 0x75474b11ba8d17643dae619ba4cdb62245136dbe9310f6b9b66f86da645fa3436986b14288c8e8b72651a3751d588c4435328e82a526b74690d3751d588fca09523286ba4d1a5163a228a23751d589346e8db4ca3a475620a95ba4d1a5b16262aa2ca8fa436faaea9a8e832a64a9224ea1beb71124f469dc43d332ed7e2c5be619674bdba23aa8d1d676d8c2a6d2b2fdae69) (k 4 7 0x4ccbb3749fb0c51d171dc9787a66db)))))))
(br 92
(br 143 (k 4 8 0x51d4d5253150434eb659a466d9bb391bb51) (br 157 (k 6 15 0xd313e97ccc5c5a14c6670d0d39cc2cae8aea750d374ad2f435d462b4fe63e0456f056248b4227d0d988caab4bfa0c545f6821ae62ac49927cc786a6b3f) (br 94 (k 7 15 0x2c5315d56942d2302c5ba59d753555531a395d6957558d334ae9224531a6c3c25f0f28d13475ba1130f45eaa23b33b493e91d44a8a2654686615439887950cdda48db28e6e5a53168561999374ce47151622c74a51c521e971586aa159ceae743536d2146b16ec6c43d628b91530db634e5f3f) (br 87 (k 6 14 0xa32dcaaa82b12e644ac24d9465ccad5bb4cb32ac2c66e4de2e4cd3f4ad8edb16edf0df589265b956c52ec4cdb663956bf) (k 7 15 0x1bb1b5d5632635d4fd152626c6e3335442dda64fd86454d36e93f4cca76d83fa3c99adca886258a8c30a6491a489b2fc699ba6ddcf3a12ed32ccbf35f1e21a8bcfc524b76ea1a56c3d1b4e70293181588dd98975a0aa22fc972ec3754d8a87a309524b9774917e34cbf36ee79d1af8f27e87a728de05265b1a64fd86558c32adba4fd3329db6262d0b02b09e43d5548ed049faba99df498b769285)))))
(br 76
(br 88 (br 143 (k 3 7 0x2d5a65d9b663ce551) (br 157 (k 3 6 0x6998a63c546bccd3f) (br 87 (k 3 7 0x4d96ed32ec9531ca7) (br 94 (k 5 11 0x1af0f28cc72d245e7e8aaa2691ba45551348b5bd4cc8daa250e2a99d648daa299c743c96a91) (br 66 (k 4 8 0x47515a4b1441224951b6a7) (br 73 (k 4 6 0x30cb710e4b96ed32ecd7) (k 5 15 0xc2a3a77599864492a4db4cc5236a8a1e999235bb5cdb31cbb1865b9a6639765b))))))) (k 5 10 0x5a966d309f25db65395659b142f51f629a6c3166bb071584915ea76d7))
(br 72 (k 7 15 0xbd34cdf0a20a96a5eb148a95a5b8954b9152de1e5784a9128528cb722a9fcec5fabc23546bd47d8e14656c3c9e97a56cfd1b47cc761937149506b6a1a8f1b544224652550a2a4b326d4656cfc254c52b50a54ccda627a8eb14ad4ec2358a5696a47af45eb1dbe4348d8ba47a5431e2a9fcec25c6d5696a47af5aeb1) (br 68 (k 7 13 0x5597ac511d42d7adb0715e96add1311857a288ead330c69986638515546529d0a479be314b32fc3486ac32ec51b1ee61ba552ba99a37594c4c0aa2690dd8daa31da48652cca723a34a62df1336d9ba8f0d2ad5e869accbd31cbf0aa988d3330ad63ce53f9d9811bb95475315463eb1) (br 64 (k 6 12 0xa34ccb746c62afcbb0629a702deab226e628eaf46fabc1c5318aa729fced1f062c8c24d6e6db743e98a974557a3155e2dcbf9da3ea9) (br 60 (k 6 14 0xbd0bf2b57aa4a768fcc4476929da3f410dd4557a289c4619761ba9e90a46b2a5517f3118a9a9a48dc7692315594ccb097e56cc4b4aba99c757a2f4bf37cac8d243663334e53f9d91b6551d4c63eb1) (br 56 (k 7 14 0xc52d4d72fc62a4cbb0ea6b9765fadc8fa921d531654a222a3ac3262918c56ea2abd0bd5262aa8a368790d2f4dd548dd4e5510ad374fe4553fb49154e546374bd214258796b81348619aedd1346e9b48fab4aa2a42bd3b47dba55ca9492f5231ae5b9765f98f152ba31e1a8bcfd1f1512a57a2fe930f2928fc6e6215ba4c6d695755128f334e63ab1) (br 52 (k 6 12 0x11d1451f51d20d042ee826117a5d97f3117e15a59b4cdd31424d8a85b990d5055511d699be65186dda4823a1654994c515add2d57a314bd5a4436633317f394fe762631b5463eb1) (br 88 (k 7 15 0x2dcb327ec312ebf2ec154c54692a4e89b614bf98a3a5451d604011846f9245f98662aa4ef492b2c0a3ad4a624cc2a5a66f9948323c54a54a723ac5a4a142ddba4a9366f854e05594758a639765fabc6f98a2751e2a51d4c50a1b53156af42d2b8c5561ac8b49531548d0d98969c082cd64a9156724367f3b13d2c339c0b52aea3a98aa31f) (k 5 7 0x514c46116e5d97e61a34ac8df988c2750b5234ca569ba2b4c2bd)))))))))))
(br 96
(br 156
(br 142 (k 7 15 0x5045fabc3f1345b1a46fa4e93214469bb491aea8aeca712720e93decc7a4883a868ba26b1abd1c4d90a348891d5422ac9b585075791336e930b10b0ddb0a62b1684b6d46af3308d2dcb1639132c5865d99a6e87545db71f) (br 106 (k 7 13 0x26cbf0cd8a9dc2af6d434cd8a90d3361653a8422e9b2af9f1124d9fcaca8cc78a8b8a6d614ae1626cbfa3cb457d5586aba42d332c6fb490cd4b52358a2e35cbf4fcdf2daaf96ec72dab8abebecce2a31e173b27696ada22ea0cb47db8abb1f) (br 160 (k 7 14 0x11f4ec5da3e30a2a9919a6d91451056933ad8a976859a41b6ad8a96da8e557d0639b67f8aab6a8a8e0b651c552645e3e5da341e58e6e97e7516d6f5955644cb346d96a3e9d88d6a5951bb5916656b36ae2b4a72ccb72ec96a76d751ad217e568b58eb1) (br 190 (k 5 9 0x1152ec1b50d2b6da4b4dd456b2b11762bc932159d4b53b605628d) (br 70 (k 5 9 0xc3224cd3753335cbb08bd5d813b9262b50a194892b65a2fd5eb1) (k 7 15 0xd6a2b6d374612246eabab686dac8aa66b420cb6d5750d3359123edd14747e6266cb4b5112455176e95b5919a2b6b3a1d6ac496a2a616da2b32d25aac89a2d3344292696a3ead25ac8c35639525a3e9336e9764b44b53bacb756225ab11f72a75))))))
(br 164
(br 160 (k 7 15 0xb11d54321f5f23b270bfa18db2fd525b8aac35bd634dd1d54daf8db6f5b5614dd3354d93c54af96e4564ebb21a8e863a647711b6111ab12fe2ac527e6293f43ebe46e875b0cd8da4f1f18e5d9614aec66f97358458a6d07ab8dd5f54d9394d87a3b0b) (k 5 11 0x12d374bd25a3e9714ee1aaeb548d099a3591696ba455475bd5d49da5969bb5926653a3ec6d351d))
(br 160
(br 92
(br 106 (k 3 3 0x1152ec93a371f) (k 7 15 0x133153148f89f30c998a923308ab628b42051fbda466561a24ca14f8e46697e42c9f435b63165f4d22b7d1b64f8b69da3e428cd4c9143172a59d2fa6afa5111f2ef5aa6afa6908e91849a054d3753e5f9d487a371d))
(br 180
(k 5 9 0x13f55d0f46c969625daaf5129a34afa3a9791c561335628ea1f0b18eaba371f)
(br 172
(k 7 15 0x14528d1b1323a8c5544758e9aaa123687e3c31e2aa2a1eaf1625688bded456ea3abe86eafa56c5466a3abb42f7a0ea4cc54bb2bf0b1884cafa6ec54bb3174e15b1546e47572f2a3a2a456c242d5163c50af367cab4e2475742d0743d1b4bd4768caba378f4ad562c48d28ec52dc5397662c9c5e75ae2b4acad462f2d0c728d5748e2a27e173b)
(br 84 (k 7 14 0x2fcada168fb6ca8a3f2f1622b48a374ad3493242d4747cbf2c4bb46afa3a9672650736dab790cd4c47d474fed8b1a4fd1b518a187f24266f2155624554747cbb2c51a455aa3aa3bb92a2284af6053b47e8a28e2a87a3799) (br 188 (br 52 (k 5 8 0x3145f99451cad47f5ab11d4a11ae6e8656d99a99) (br 44 (k 4 6 0x264b1055455326ab6d75) (br 36 (k 5 8 0x3348d1148fac45db54752842ab52a29ba4899a99) (br 28 (k 6 10 0x31425a79ca879c090f4b6da13295a2d9c6a91a4cb3455ca1a3aa28a8a185a3edb16d468cd4c8eb75) (br 20 (k 5 9 0x11f24cbb3144523e96ac4a13546e8ca154cd5898a99) (k 7 15 0x3154d122668da1e8aa8d084498b4628ca4525a9da3eb11621a8ca4ab5475284518f202830c2c93315156d962434c52c4aa31575488c5374a166a64a68ca2359a869421954d1543d434dd24450b353219)))))) (k 4 6 0x31d632a32715f0f46cba99b15))))))
(k 7 15 0x2e45dda4a915286ac42a4b78a88b9132d57487a2edd27696ab435d36bd588c35d8890f25a912b12ed1a2a28aaf4a8d745ee8f2d4edab5912dbca1adaa2a4b55d1147525a5692a50dbb5921a56a245ba87691baa958858de48911b5dab68ad6499a3f695edc43c92a5f893c7d716d8a8cccbbac92d435734d1694dd62157daaa258d64c6912b92a6c6aa36999a371d))))
(br 152
(br 84
(br 88 (k 7 15 0x21c21daabb2d4ab2bcb737cbd12e5991e5eb6cc30bd6d91a5792a5996e61a1aa71865d90a5065ac7b02a4a7620f3325b472c246d6d155eb5c26aa0976851ecb5adda6619b6bf1a66d8b09bebd6b8d75cd6edd) (k 5 10 0x10f1a71f27444d2f6aaec35c5b97653afc898eab21d4615448947cbb6accc285aaa093b15))
(br 80
(br 88 (br 154 (k 3 6 0x151172a4aae93d1d1f) (br 160 (k 4 7 0x3c972b4c54a4b12ac97286d1c4fa471f) (br 142 (k 5 10 0x852ec91a8e5dab6374d38f8aca266d9575747e6739159a8ad299c3d1b) (br 106 (k 6 14 0x1474cd51292acb2a228eb0d2d58509ce55892e61ab4db59d1a65b96ac2b5aceada4d0b79c915b4912ad065605a6938e230af42aeaddc5899ca929d) (br 94 (k 4 5 0x146d349ca4a2a349c48d) (k 7 15 0x376d21e52dbc89dab6cddb55318f0d4b6724357243513950799ca1a6e899a3f391688a148bb349125ceb45a65a2696d6353a869ba449d434e2a91a268d8b749c5db4e5ace89a4e4592251a4e416eb4452352d568d35bd5b51cdb868b56ed642b4a392b0d274ddca8acc356d2b4ddd68892ed1b89)))))) (k 5 8 0x1a66ba4c5ea3e36d7ea717a9d1414356d1f5aa5ec54bb))
(br 72
(br 88 (br 143 (k 4 7 0x141474699465396e63b54dd) (br 138 (k 5 7 0x3546a9be9b18e6b9ba551666f98e6a9fc5c8f2b70b23c9ba8d) (k 6 15 0x4fd592b3572b2a4a1b271a693a872d20e564b95a54965589226b9cd4d587a7e26f595265b512a245d0d93d6d1b16e5fa4e699be6e9272357a4b4bd6a8c72f63b33))) (k 5 9 0x4f49d273327412ad531d7e89aea97c7c6aa8315))
(br 68
(br 88 (k 7 15 0x2b428cadacb1c2b62e114a2468452350ed318edf2b2bd14349c5468ea9a1c5148ca8a4f174ee5a092ac976ba1455a2a2b8cb46d2d4a89514dda57ad5169a8a8636cdf30d36468c787a371d28e93889d454387a3735) (k 5 11 0x18336d694bc69d6444e5a49a76538ad8a889cb4b58f97ad511f4d90fa8a871d23f35))
(br 64
(k 7 12 0x19459064ad3744908fa6c831ae5ea3c96a3e619b6bf23ead374d3691ae5fa1a2f5ba37535b49e42b58e6f86396f3b605ae0f25aad35747e3a17f2d0bf2b4d22c994b56ace45e92d25b814e4969bb515889cd1eb62c54d354bd1ae93998c74bc93b6cdd8f810c97605aa61a4c99a272d22697c7caf5d8ad434dd0438ea9dd665a289594eed2d52b3412f62ab9)
(br 60
(br 88 (br 154 (k 3 3 0x24f472371f) (br 142 (k 4 7 0x9cd1c17e77216ae5eccc34cdb376731f) (br 160 (k 4 7 0x10f41d0d25a4693a86c54b6d6d1f) (k 7 15 0x12d09a5cc34dd2748fa5aad1865d97e2fd6ea1a4e4ec6ec7da65d12634a5aa4f14275865f98e450da969394b61a30dba4e51f56b5247d73ad25a2e93a8689a6e9d49ca5a4b48d25aad376665d8b930cbb2fc9da92d38a949add6496ada47dba1dcbf4e96a47d2d5693b526b3890ad565a69391abd)))) (k 4 5 0x4cd1f1d447d3a3aaf515))
(br 56 (k 7 15 0x2aa46aea4eb3a9aa3aae924a0a5a24820f534ed23b8a3b330bdb8a8315b491da89a48e9274b46ea4e96a1a91d456223693214af4b5762c4752dc58c6d512f65ac9e3e0c2b4ac4939be5d96ad52d2289ba5ac754d998b16b5a110d58d04bd8aae4144b54e90a22b2d644dd22e50e762897463914b48a296e542774a6e93751e5ab912dca96a490512d4ddabb028fa931d2a6a4e25622ecc73a8d71651b39) (br 88 (br 156 (k 7 13 0x9513bb68ba8693b9690d3a93b951be6e86ed1d6f11ad2ad26ec546eabb33ab8869bb155bd5b2bf479d91b48d3b49d3751e5b5904dd5d1f524429a428a2e39328b22d52a695726ec744b4b54a88fcb45d4746d13659b0a5fa74ca0da208c2655a454e8e8fcb55a6e83a812108d3a53749b91f41e8f2d5c969374329ba9d12dca92d2e8a28ea547371) (br 92 (k 7 14 0x8e95a650a4510ea42cb4dd15a4fa4617a65056aa28915a08952f4752165a6e98456a1a2897a566aa5065a6e8041aa614752a4e8ea42885c48644b68e49d2d8f9418ae042ec85476668f8bd3549f8ada42f72d574bd376b26aa3a9192d4761b51) (br 164 (k 6 15 0x5f90a2a8ea30cd510a2e9866d9aabf20c8f26ca72499423cdf625712bad524a3ac0aa29511e539513552a869645cd1e6f96e6b97add) (k 6 11 0x13b0b26eccc8ae0cbb277795bc25a5930d1c5d6e65ea775b0b54a8ca2bc6f9b669cb4bd2c9bb511414d44d541474bd32a74dd3485a9a449374ea2b50b69)))) (k 5 8 0x2668f9771d0349d45da54c2d50c24ea2abd13e8f9764549d5e82ecc21c9f495455aa31)))))))))
(br 142
(k 7 12 0x13308baeea209358c1d5b3768e2149b2b6b4d84b0aa289157078595b204558a2b8ac35d51e67571ba57957b88dda885dd5d439d1073756240907509075a55bb08afa84512d4dda88dda39072fe831f28eaf8a3a16b1654abd0b8247d8542ee22d31f42ec2376a349)
(br 106
(k 7 13 0xcd24d62d0ae2a88c4335278113b58a6ae0b422c6e2a89a491981505611a62a45561a88a8a8315a3cb42d541ad9418a94191c7c5f55d43563490bf8688f92b2d1e88ad852b2fc9566866d84bf4acfaa1)
(br 154
(k 6 12 0x5055128483959ab94663a662770b44d1b0a25fc7ca3c5f3e37cdd4d9ad504dd576a2b117d4e9411f6daae8c36e9d46b9be56ada20eb12259a81)
(br 160
(br 64 (k 5 9 0x10d1f4ad2a2cd12d8a9574b68e8faa3950fa8699a4510d58aa25d18e75) (br 58 (k 3 6 0x8dac575162c730cbf) (br 52 (k 5 10 0x34c458aab617f2da3a3e33577ad1078a9768597e8fdf451c66c7d624eaa25d) (br 46 (k 5 8 0x334ad85896a4c85a38dd8fac448e5a3e99a6ed44bea1a9d) (br 40 (k 4 7 0x15a8691f9692da893b9525aa3a3f7d) (br 34 (k 3 6 0x8524dab19b574ed1f) (k 6 15 0x15a9692b66a1ab15442110748d3f27e950a3639866f9b495b350d37442ab56212a42ac4213029690a718a86e95ab13093a2d04a956998a93b36e165863f7d)))))))
(br 190 (k 5 11 0x25a9db020db968db2ea1a4e95b0b1773347ee2b1) (br 196 (k 5 12 0xa12e2428838b48566aba0b4cd86995569ba4e971229474cd511074fe5a5752d47ed26edc4bab1) (br 88 (br 202 (k 5 10 0x9d083b36e256adb6943420f716152b66a1a4ea845653b8390bb4a2a9fcb555) (br 208 (k 5 9 0xda868cd2546d69542564ad6eaabad0da4ea1a75) (k 7 15 0xae99b7127485ab699ac2a895d1b4152b50d19a5691faeda48fb74a8b9254702d8a3ea3947e695354463d1f0aaecb6e21e48ba3ea3cb48fb778a5d1715a579615b596b7ace8baae93a5c4798689dab2d36e9d405acd435426eaaa2a38196836db55d4342a29d9a49347e0e6ad5d50d1f91a7f2d06d48cb34fe5a22869e159a86a849d91341ea28fb76e3ad))) (k 4 7 0x756d9570b54c6ba7cc3))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, true), (100, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, true), (100, false), (112, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, true), (100, false), (112, false), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2.main
