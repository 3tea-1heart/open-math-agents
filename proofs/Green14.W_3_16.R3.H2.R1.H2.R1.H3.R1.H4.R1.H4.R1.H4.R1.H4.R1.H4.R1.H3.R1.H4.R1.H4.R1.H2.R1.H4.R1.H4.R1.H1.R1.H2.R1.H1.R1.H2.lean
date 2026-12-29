import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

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
    ClosedState 115 238 (0x2020042000000000000000000000000000, 0x9ffa8802200000000000000000000000) ∧
    ClosedState 115 238 (0x10000020040400000000000000000000000000, 0x209ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 135
(br 99
(br 126
(k 4 10 0x2bc25cdd4fe569aa8e51e4b0919284c7527)
(br 106
(k 4 11 0x6ca848cab296a4a58a52a8a2a6ca4ead)
(br 101
(k 5 13 0x3495e9f91ea3d8c1ec671ac771cd255787347ccc9f14c4689f2358a2b8cd474c1424ea4ea8c63)
(br 96
(k 5 8 0x92c75635144d9152c55ea31728e9465323a6326727)
(br 91 (k 5 7 0x80a134d109a6a4e531094069ad325c5c98a50962a3) (br 146 (br 138 (k 2 3 0x5cd6527) (br 110 (k 3 4 0x5ac248eca4c9) (br 75 (k 2 2 0x23ca3) (br 61 (k 4 6 0x51a245c9628f2549399aad0d328d735b) (br 173 (k 4 6 0xaf0a7935fc8f112a311e5f) (k 6 15 0xa323c850cd12c9b1a6a9abd6349f263351d42527d78a31391d49c9b1a83f14c6728c862e4cd475090a72728d3418d1229946338894788f14c6728f0a5f0ce224634794777)))))) (k 4 9 0x26caf4b60250d14cd49c66a8315)))))))
(br 91
(br 132 (k 6 11 0xf6b98a6b932c9b1a65c9aa669364cd96a53141fd7219c4328c7f4e91e2c4bd6aacca29965e8ae9498a4e8bd5cb74479aa629662194697) (k 7 14 0x115474bd18257a4a1365295ec12463a15a4dc9d2b282a8853609966ac752f4957249d4f47caf58ca44e91e20c9399a8ab4cb328d7245426d724cb34c523d621424da0ca319ab360c842cc8312d94b06c21831d3364a2e4c1294cd6a8cd3165f191521534553d72ae8871734d45cbd6695f01))
(br 87
(br 101 (k 6 10 0x971ed1519c4b95f55d4f93a6eb314d56e4e3bb0ebba7f6325e19eae8a8a7e0da38ba6ea30cda2894d8c599834f93a7e53e6f33) (k 7 14 0xbd335151375c9422f4cd26e93ae4951a6a991e51a86b613749d72d30b54d94556af438509b5aaa1bb369a5dc8e99a4e973571b33749d663362a17ab324cb54bc94478d328cae2f5573b866a8d7334e2e2b64e28ab3334b510c934b8d39bcbc2e64e8b92e4a48f2e56625f06b995761d37a9ac64dc6723d2f99866c5c3a9633745546c115a2cc93b273328d822252524eaba2ea1648b32b5a6fd))
(br 79 (k 7 15 0x5748552d152c6a7936570b32f870b14ad39847966c14d99c2b58a64a5e659dcd3946baa4a97b162e4e64da9f37196978933d9970ce26c773f8b693c98e61823fca537274b917273599062cd6b20f060fecb1ec734cec669c9c28c73569624251d598fd5a94a3855324ca32cd82970fd6297287) (br 67 (k 5 8 0x26cdd2ccd52b43554659936b90ad518a35999a6aa5c8b) (br 63 (k 5 9 0xb31cd5d4546595c671dd170a324cb3609aa25ea3a4eb52cd9697) (br 59 (br 71 (k 5 15 0x5e9924b53c4c93aa391a649ce12b3284a3166a53849b212529c24dac4ad) (k 6 11 0x2d4ad0fcb1a0c53d2f39b269309d0bd6a99673848d52b4cb6692948acc25ebba2e95e4d6339a8c7ea6c8b)) (br 75 (br 77 (k 5 10 0x23c832b64abd2d43164aa31935e8bda9873b99665abf43daae33847aaf633194659b04cd) (k 7 12 0x45d7767cbbd1c94d3c5e94a569475ad8cbb9495064eadae7931ab5ee9e9b89ee9dbf55c4ec9d3fb1a0c398909ce9eabb86d58b5ab7274ff2693252484b18e89290a7e9aabd0991c4e6c517a0fd3237926cb84880b5537162569cc9d66acc598cd424a538457166379962b9128f2f8cb23c6a997632124899ab339a8c8b)) (k 6 12 0x166d322ca323a70a14599975d1826a9674b454698a3294b94d95a5723aab9362b5c22cca326ccb8499ca2a9e4a5418e9c33710668d6353d4624d3717)))))))))
(br 99
(br 147
(br 105 (k 5 10 0x2753d4a5054b46e92f2509fb58f629aae92ab484972b721243b545b92e649b307) (br 137 (k 7 14 0x11f1bcaf29c970c18f95ec7939136319164fb04fd354439b24dab6fe3f524b7b1e26e7e99884a851f366fe0b2e4d3f5b51c4dcff4e27c7721ed6532fe294dd3063e37925214ad3055f572423763e278be26e9f9cd5e2bcfe3b83fae4c14f87f13c9f4b94ecb) (br 143 (k 0 0 0x0) (br 153 (k 6 11 0xcb0b742852dfd423b9967f10e5b9bc354b732cfe37dbc589922deafd3523aa8c1cb8cb2dd4a32652af0286dea3b2cb7ce52563d5f29939494e69f) (br 57 (k 7 14 0x6ec6aa739313e1fa9fafc1c27caf2face23886b04a0ada9cc944f9366ebf4ad354ceab6031364587b5795a17bf8529babba7f7f2df971ded61fca4a5b3f142a49b296a7c9fa5c37a2e0e182a0a526c972af25d9763) (k 7 12 0x26d5f1bc0309ba6eae3d83d90d96af09b8396e65a7c1ed96219373f0b6ab8de5b8864584c4d8cb57a7e3305f21c3fae2a70a7b1a6ebe1fede58cde2d626c7f29e0e65d8e7e6309baf8de41cb732d934f9675bd7b26e7e53))))))
(br 132
(br 143 (k 6 11 0x11348d4734c80b0a33a8c699854046751a3cab873a9827e9b3f4e5298999746646cb14d574dd9e8c99ce8a616732516a5194a4a96244c9b53b5491ade669479caf655d462bc2b4e5a6b7) (k 7 15 0x2738f4cccfb16b1d7c2dcd54e51f6f0fd2dd426c9fc2dd426ca7c949361ba2aae99a1463d91e28d4eaf232a19c8ac96529b3d5ec85410cd90cd5154e42be7b29112c4a7222686cbc8c9cc659628d4348d134d46cca4524af32ce618c7328d2f217e8a7294b52c5ab3f))
(br 142
(br 144 (k 5 8 0xb93751f6f1fd7f2869f2da5be965bdba9e98b17) (br 148 (k 5 11 0x12b5fc4b6c2a49961139f44c9bc7afe136b93255f3709cae4c53766f6f0cb4fd9c5368a34e731f) (k 7 15 0x1154f4c50af4498a169296c260a83372c3471371f09f96a92659578fc1d7258423d2529cc54093e52c1c4da0e47e7a44b05433911223e8183982b111e3fa3e3055141d1f8288f5bc305159cabc9cc7e2e47d7ac90b929e7229d7a43857997394b62eb38a4afe8b997394b60e182a3ce63f19)))
(br 102
(br 128 (k 6 12 0x27321505254ac48d5344e72a197a226bd658b12f5ab3f22e92a8a89cdc32c7f9fd1c37546a9a462b5052c4bd356271f) (k 7 15 0x105435252feb793908914c654f542cb14aad9f95f1fc28d433f8387317353197138fc844fd1f90d048fa7ea6a2a57caf1429697a57cfd1f90a82b1090a0a86abc952851f2167247e4a23eb92f4a7839aa49682c915f5bccb8ba8e41c1ed4e52972cb19683eac65e3e7e1aa83cfd6f13c571ad7a22a62cfc7f2e65a14665cfd5e28d5348e3f19))
(br 137
(br 143 (br 130 (k 3 5 0x9eb04ad3553f) (k 6 15 0x354155c2d5d495753fa6afab29479ace4535832d172534abab73f17e7255d6f5ad53659454f5393258321272a28a6dbd874e4cb90ca455e7325)) (br 163 (k 6 12 0x8ca2e929a7394553716355e73331194553999b3e24b39406af7f02fce515416668b94348e336f08f32d5791a2e998a4997398ccfc4cd2528719508fda493358d969f) (br 139 (br 155 (k 4 6 0xb9434c9306bfad6a1c0529) (k 6 15 0xaf23c485966a9fa58972609926ca0a32cc1356324850546672464cb96cfc272c0cfd9f2bca1dfd6f90a4b57)) (br 171 (k 5 11 0x18f5fc3790eaf28a64c69ac69729b391978118315909459b93927285575154865a576673f) (k 7 15 0x63c404b5a86d996943544a1ce6536f03793f6f94dfcb7aeebfa879f2decf95ebfb4c6fedec7afebdaef3361c1aa5ec8d37809b21aa57667013266a22b239c89cc065a18339534d52b60a2c4c1325fa2b34d15ac3ce4a6a72c1326b79434ba72fd26a5288f29d7acb9086a9836113223caf29c975ed0cb895b9ace6333f0cb4f87ecd52d454c94667f67)))))
(br 87 (k 7 14 0x21b3952d2d06da68fa969514144956cfc51a87172ae5053991a5a92925af83d4e427d824f07b23d2b57ee67354c92a33230f652b4e3e4ad5711e338574b09ed3193a6982331366990c61296959a69b9cc67c2ba5a7221d0e2e324659fa73286619fd1457e8a28c66219a6ada862b430491ae8c3459faaf63) (br 162 (br 77 (k 6 11 0x4dd1757c6094e7f14e478bf3f25a9f0e63194691c7c6c93745c47374c94790745cfe41d3e1cd0754d238f8735be7eb9) (br 72 (k 6 9 0x3f93e731ba56dbd5d0e74b15f4feee2b14745cb7478fe4fa5c186de1597758f26438cb41ce64dc9f57c43c7e96b9) (k 7 13 0x29cb19173994755d37cfa3c9b94eab87526535839bcc59474e461b188ba64e67f119a3aae9ba2e48d1722f474debe57d171ccfea523292a5ab7a6e2bf6348d5359d434de0e9f1430e7934b865a3ca31826e9fc9fb7aba0ad96a925e9967328781112a329d733f1a6918a5a72b92f94b3e892d4d2308f5cdcc5c93e7f17a52a8f9f2a68b1724fd23d9a8ce71f0abc5d37af87354d238f8733f4975767e87))) (k 7 15 0x25b475fc6f051d2d43cf933a3afe9f037ce696a3dbd67149545159593932d49a3d7c1469b47b16b190e37d5c6c943ab939509962ae51a3e5b1724a5350d9c92596cdc37642a8962a4992a0a723766a484d94e65a524cb948b1aa7074e4ad828cb1f4ad80a333f))))))))
(br 131
(br 147
(br 91 (k 4 8 0x2ccd35c963210829fd66b19064d916c1) (br 83 (k 5 11 0x9b8c586a728ea0a7eb842cc6320cd3a2a1a4e96234c7f5cc844986ac7c4a9bd3f4bda62ccfec9) (k 7 15 0x23e3fa4216768d9348e0a959fd72b30be3786f4fd66d322c45a6c438cb2f8b3354cd34cde334cb3f8659a659c85354b5153f67e19a6aaccd397a5c434b58cee18ac14d724e8cf7b52d662d860acd2e172c13145cb24e6459454dd7b0c5399175b59e4625a45ae4524cb9ca5b0d274365494b4e62348ec615a589665a93a6490d6587314c4f16d7245e4d269f)))
(br 105
(br 112 (k 6 12 0x13f49ae442af439ab4242d947c7739a9eb30b12f86e17eeeb1a9c9ca429f966464b35294e5499a2cd7a5dd6a870875992624aa12b57a97) (k 7 13 0x1cc974e4a936462d6d28aa72dcbe23cb7bb88ca726ea8b3f2737f43849cfc4ad4749890a4e8a8f22ce623c7f10a96a9cb7b189cc65374bd174349c96e3fc844e6429ba1e9eb90a5c7e5a29e5294f1cd634794eb90b93169e879c9621734f23e4264c746294e2dc82a3a6aa9d7229cb75895225f2d47cbd8c992cd))
(br 159
(k 7 14 0x354c11fc8fa8a0e7530c54bb034512f6f1fe427ea0ae145428a4ec84e128a6ac652e10eb3324b13f89d3553753b34a0a6e8b866a1c4399a7f14551a9c9f1465b909059c853d4351c866a28b214e490b365a27d1f1fd394bd354b4b1a86a996e321666594e4f94354cb7598a88f10eb327c4fd8d53454e6b9)
(br 165 (br 75 (k 5 8 0x9ea6a9b97c386c6a79bca79666a96e8f14a9f1c266a9f2f) (br 57 (k 5 10 0xd515a5896a3398a9f1dc8733470a3aa791e23a96a3ec63b99a0dc673350ea3) (br 51 (k 4 8 0x11d05f5398251b849f21ccd) (br 45 (k 5 11 0xdea347d2f53c77013d72d92b5571155c952c9305468f06ec389eb70a3294be258a3b190e9f) (br 39 (k 6 10 0x4fa6cd9a1c8eddcb7abf6323a378ee5b90e28d615be427ed3c9094f4bcb31bc51a7ca72dd73451464f9663792f47d4e28d0ee1) (br 33 (k 4 5 0x28db755cb30de8fa5eb7) (k 6 15 0x47c2fcbc346ab98d3611f4d90629dbcb191f0f97c2ba7a29966648dd5751a3c126b92cd1d55cc15194e6f14e7710629e5f1bd1f51adc1b2a38fabe1faae47b6e87187518569f))))))) (k 7 13 0x9b14358d234d9674f136599aa8f28acfb16bb84b5368f62f1e123439fefe475458f88fa43831215151f43a786cae4bd1825eb843f843ae4a51ccbe2e4bd5151f5f1235cb1e8e9c2a1a7c9ca2e7e94390a474f29e91a9295dfec653c37a9f631454db1650e9e14a5495a58b64c91dc96af6c68f0fe4eadedea3)))))
(br 139
(br 91 (k 6 12 0x9719c7f0fe97c9cc1b261fd4fb195ea31463fa4e535cc9088fae4a794a02284a9485195281fd72a529ed24b929405ba4862ad311ec3a5e4be9655d8752d5f43) (br 87 (br 105 (k 5 10 0x494b51255351553a8c64bf4952f48c9371dd7a5356aad25e8a915928a74555a495152b546b9) (br 73 (k 6 11 0x4eb34d92d4a7b048fa9e17ae41797cadadaaca9e898ca5ca3c5ca5480a524fd925a9722e493c359aa7047b4f4bb9817d2e869b) (br 57 (k 7 12 0xaadaca6cbd9357d5b2729bab74f29eadc9cd38b6b2c8f2f6f6c9ab617cfd97cfc5654d44e5e95a9e8a88f5ac674be97730c1a78ee1425692ec124ac92e51e1825ca3c6697a4d97cf76311e4a95a3b844d3c5095a5c97a43a3c5e972ad97c77b188f93b3f1dd96a3) (br 137 (k 6 11 0xc92e4264ad66982119ec4332693a9a9f8406aea1a7f933db56cb29e304bd324b0c86ae324c1b194d2c4cd3264e5b172649828b0a1b054d2af3fb1833a7e43d594323d169b) (k 7 15 0x16156d1528b3f0cf6f11e33d2cabcac515462db86516b62728a99aa328aadaafc39f8a294a9f88757c9b0e26c952e416d1e33a8e97430cda2b3764d5b6dd1f18252a2b2b13633d2d47a302c536c1254b9a584366eafb051f182bbd3c6094a8ad5c16d1e5388aa6ca733d2d478349c26d824a97210aada7e8a94ac914a8aaf42953f9c8d3ae50da190d92b344d942cb95a284ad0ad152e51ec151d8d73))))) (k 7 15 0xbf89e339279793f374a58f8bed325e8fa2c9f9c24fce1b1a3a4da8c609969b94328ccba78a19974f2f84de86e10c639926cd14653e4cc9c9c233451cd37275964dc4cd39f865a329fc4d4b64d4318ad329e3994aa397a5c2d53669869946b9146b5146b9a3ec9539fc4fc6f51a4e4593f8f8a344cd33f8d326e5493c5f1bc7f4ba1c518fe898a329cd935451a2644ce653b2d2e8f)))
(br 143
(br 91
(k 7 14 0x8313643a9e136cfb16bb921a7e0c84a3b93ab94f29ed1d2edea31fc4e509c590946466c86ee2df394bd572434d3769ed312d101abe4c8ea137b91aa6295a6af29abb94a6e9291ba8b19c92b047f4180cef621ba6e1b46c99fc90b4d6727)
(br 79
(k 7 15 0xa353d3f11d52e6e3babc4a55a22682ca444f4e2cd13c9d1459a2737609b2226c1966c12b42b5c99264c25dec15c7f2e42bc9af6b309dc989e8994c3386e64c269320d972706ca034d5847d294af2c4c55691e51870ab4af28c8f929374865ed3)
(br 71
(br 83 (k 5 8 0x1662d926af2ae8ea8c8b0b354ca357d2cbb8b98995a578d549592d3) (br 67 (k 2 3 0x39b2cbd) (br 155 (k 4 6 0x17717b014a5052bf132ef1d) (br 59 (k 3 3 0xc952c59aeed3) (br 35 (k 3 7 0x2d94a9348ccb28cd3) (k 6 15 0x28cd317b598b92f4b348d46898c944d26495a657146698c92f451b04cb2be9dbf212a5a729aa5a80a432f20a89a135f064d2d6611a3facef645a260ed261eda627166519a637))))))
(br 67 (k 6 13 0xc3afea386e2791d64eae64e7ea349c8b0a316691a4f256696a27ea996d7b14532972948671d8f6b30ce9fa8c73121425292e56727659252d57aaf) (br 63 (k 5 8 0x8118228d965707344d824c846acd97272ae771a6658a332d5e136d528ccb9f8b320e4ea7) (br 59 (k 5 7 0x354ad33c9c6a95ad328c5992f5e96a2b43d94633c95a628d92af) (br 83 (k 6 10 0x1964c9aab320c3d936056cb598992b526af0999295719c8ccbdaa2253f294dd56b4c374a52bd5a2b672978f68b09fb350947492d2cbe0f6a6a529fd1482c24bbc755e1134d4fd36a3) (k 7 13 0xc14f501274952b4cb183530ec2de37a8d96811391672f518bd4155a4048123ab960889966a99ec6b09533a8d9657292a0858b04d32f4cd5dce180a521a6a5d1577928c128ccb4b5778ecdc19d322f4b5334b94b5294155a19c9b24c599cc92c4d820af130ae33a26731ad9727))))))))
(br 91
(br 155 (k 6 10 0x99a4e6b3146695e29ea34cc91c9c99946af34d733918b26c87196af8e939a7869a7c6f2be4f291a65c99a96a8b01) (br 147 (k 7 12 0xad3744d95eb11291aa65a474f4acfe6995eb91a64e97a6282cd967f34c3794269abd722bccd58c8497a5a21a6aa8491cb4fe13eb358c8b2797a1226a99a4dacd6348d2e4bd574b4bd3392357b046987f22caf19669916534ac9b5c8a52cc5094d630b9a7937234e8cb34cbd2be52495ab09) (k 6 10 0x212a2d1c9734c34e1228d72305194044b66ddc4788f5c99a2aeadb4c418b6a1d2c774f62c608abb2cbd304a1218cb334bd918b969946af)))
(br 87
(br 155
(k 7 15 0x5accb033b2c977b52cbba4a8a9820ad3d937ab5ed673317f2f6a5dad67a303db04b9334324ee35b2e6643182669720c9bfade6715a7b59e0c338876585721cf616660aee8ab2c5dd9bafa96b799cbba967b999cc2aec1a68e155d969c850b2cc12f5fb23086b04cd2e4b19c992a4a528a9fb13115568992164ad3125bd90d4b52915a50bf6de3f5014e52d2d713ab8a2c95394a6972f)
(br 159
(k 7 13 0x40a5397196a19a689a3c34d434ce427ea5a8c98b69d095165257cfd4655b89a9c47945324b544ccd5399c44e8ac5ac25cd5cbda96166fd27aaac1515196430cf2615a50b04b9172c932ce632c7ea5b2f2b4c125eb951626555490bebdaeed7cf54f918b91924a52d455967313b13b19394bda727)
(br 167
(k 7 14 0xcdb76ad99b52e66b990d89d5cd322661d57698c12f4d350e9665a5c5988992659d5c2b60815a6a82d5d5a2fe15b04bd2cdfa0e649966c1b590d4d486ca5093f65e09d2e6f61cf16b305ce143b5656fa698559ccc44e9b631664bb04b1d6cb7a525cc8d9727)
(br 171
(br 169 (k 0 0 0x0) (br 161 (k 0 0 0x0) (br 147 (k 7 13 0x11324cd31132cd236593256a744edbc708b332c475fd97609396694952d3948d922b5a70d22643464d6690a9b13306bec19266995b91d14898cb1964cd5513bf8c132d2fcb8ad65cb3166cb438ad3052f32c8e4bd4eb9) (br 92 (k 3 4 0xa714f2b48d13) (br 137 (k 3 4 0x1455bd0d19267) (br 145 (k 3 3 0x5e9dc5e9968f) (k 6 15 0x24a9ca6a84a0296d156f434331926090c84a4c92a4284b4c23c3b99b0d0ed6623d0d52c662cc8f19aa749dccb7a1b33)))))))
(br 175 (k 7 14 0x334b532cbd52ccbb0e32c89e9c8f9996560549a5a9c5c99a4345ca1a9992862d4e3b9b2999785cb4cbd3355a60513295292537f11c8994a94a432f5aca4a4a49481bf92a5699d8227ab348d2b16650b04bd7e84f8fe15ad79313e438ff7b10c2b585aaa4a5150d71e7b332829e97f6be6673166a697f11d83132ee60a276316d569299ec8d9727) (br 183 (k 7 12 0xa4996c92f4659662ccd344d1e22659b34bd3b8be972564b8cbcbe1d7f0ee671455461a4cd2d51456ce4fd5ac7ecbeaa555514b4b599745ad8fd32d2f1722e52f96a83611964a9427713233a6e923f65727) (br 147 (br 215 (k 6 11 0x18763ca4e9dbb292a0dfd7b34e919355254148ec6cb2ff771a72b141526fe4a54152597331824364b4b) (k 7 15 0x21a949735b32ec3aef9307717d66732522e597adc4c56f2ec3aeed348d3332e5ad87d1853ab5a699d2c56cadab56126e726a597585299aa82435972b56197aee2ee73958539ecb0a92cb99895ab697ae529b58ad3032530492d26977f03d913c992ec1454d348ec648ef6bba5e49666494b0cbe978f)) (k 6 12 0xcb33486d2cbbab61a763ed2a684b19f0f7334f7f10d66952aedde664a545324b52e4a69668693a33b341bd66d31a64ba5a9c2f4e621926a18bd6999697))))))))
(k 7 13 0xad15b2f25e1fd5c999a61ab093845eb265e378cb4b53e08115cd549e4c8318c65a5b139f99c9b8ad1eca59793e8b1962cc8318c94c4cd30fe5e22669cbccb2f8b337a5c2e442c25aa64815acc5998d967f))))))))
  · exact (br 99
(br 108
(br 86 (k 7 14 0x1270556a287a464f0d12786a3f3b4954546447d1546ce2a09229b1156d8de55a2e919671315d2ce622cc792373d21d2d8ca72a516128e528de55a46151e6aa28f55455454c72229a9894a4ac9b91d547a5c5514c438a62b1b49614c55108471468a6cc5915868309) (br 134 (k 6 15 0x156591046914e599c4619885d9c6a2952145114e55a4430c9144d4e30d1359956c10a72cce24aa648491343922b1) (k 7 15 0x38982fd1553248d2445e9f6128b8bd3262b3117a1326498248a9cbb2cce25889a2cc952d23689a921c581645412c5311318d9b69dd25fa5748d534ae88d54e9a5043d235fb316444c479a69fb85848a19a63cc25132269b92a5413a71514c112b314d88d3249d0c9539564693a96a5496acd8617b3145523144613062627aa726ccb2344f4c24689b3248d60a54539969d4b54b19)))
(br 100
(br 143 (k 6 15 0x9e9f42ecfb252c49da3a939fa890db26ec28dc644951d4247d2454e529765ba3258a5445cc66da4689946bf2fe7ea4a9c858a1d1915e8e2948929d869196eb3162899318ea922c60a9aa32d1) (br 139 (k 0 0 0x0) (br 66 (k 6 11 0xa4c744e977193f4074a6935122746d6354d68a331509d2ee327e9198ae3c268bb3e8e24a860922389fa892ec9d4de048aa9a7edcc8c9fa2746d535592362b65) (br 157 (br 38 (k 6 12 0x9ca969389e68d7c19d4e68a7c2ce4ebf09f53c3c49cd32c61a3453a7ecfcdf12a1868928c9520c8d53a2a4e96277) (k 7 14 0x52c2debe4f97f2724edf0bf3db26bf8ce27cbf519bf3f09f53c3c28d7e4a87f599361ec6fb6c9fb0d4e7709b449621cc9121ec32ad4e2553a1514ed5ab6a3a4e28cdf9f8b737d7f3f61e28d9319c7f50cdf2dcee230891b655a9cb18693a3463a50d259e9fa310c31dd4e99886308d629cb73a8a72ccd13f95d4f4913f5620d1baa4a9cc355d4762a3f)) (k 5 13 0x53c5854386a328ec9c86a3b635755152d4524e9ba1a82bf53f)))))
(br 104
(br 101 (k 6 10 0x9113a8c96e48c749aaf646a868cc4c056aa1e89d1cca25aa0b0916e8c83da828ec648d4e87d8a92a1c48ac9c9523512a5) (br 150 (k 5 9 0x2862c3435461a9aa2418686a254a4c95b15099224858a895174b58eaec93aa25ba6ab1) (br 143 (k 6 14 0x49d1313a5f8a32fd134685217f551e9272dca244d6ac8c253d05d4393e6196e91c14a8a1e9396f1d080a9535ba8c38da4719) (k 7 14 0x60aa2ab1358da86a6c8cc3162b729a4663a6927aa69378e8fc8a8d24d26e9f93e5b24e5289d2258645e2644d314169249ca52448bc4f1e44d0f1ad33526e6850fe41452927aaa0aa0c344ad753d4748544d624350f0bf86abab54f51347569455122ac7b21c9ba4ea1a465b22a8e9348ca153b3b))))
(br 96
(br 83 (k 7 14 0x25d366b9ec26ce648a269f05b1d52a35a2628b0cab0b535cf64889515c5144d86558542fe4e256a21f5fa8c8ab45f66474911f7422af1e4b0892d4954d84ee3a7b1d5132acfa45dae4897422586c79226b9bc4b4b54484fa6cd730c9a0dec327d2a18719554b53ed64214e6998214e67b22d3e318de8b83ba546f2151361956a5) (k 7 15 0xfe3891a911f48095651a948a846512a31fcb529493ac67628ca52c4ee225154665a11344a7d15264b15eb5c4150112a894558689962b314a3e9660d3491faa6c7cbd80a2a2f46197a8b95647cbd4fd1c1a5565e9661ed465d1493493e4650a96a3e5ec8c2930d4756545d6a51ad28fa2a0f2ab30d0a47c8f5eb6d129b))
(br 140
(k 7 15 0x474ad10e3792a29c896d94a32cbdb48f23085e9f4a5b0a467129651a0a918de47d151fdb68eab223ec335d1d30d4456d15a394a28e4629d156dd045d67ac69fa0e22c89d44a9452ab449ca75296afd6584ccf58d1324a90efd428a553d2748e3e44c4ff02b48fd34969126b2895ec0531)
(br 132 (br 94 (k 5 10 0x22491504b10a744c872d56944a0a22563311625d96a4c87a15baea44b13f68301) (br 101 (k 6 10 0x12a56a4a9d45498a4a1c47f34eaa0e2a6d54a21fb312b56a8909d48a4a869e41ed3a275225043d5696b011254055aa68a786a3a99) (br 178 (k 4 5 0x10d584aea1b3115d80ac2576631f) (br 143 (br 76 (k 3 5 0xa556d55011b725) (k 7 15 0x13129c5a94f0149410f73084a3aaaf280a4a82ab493aa269955288ad5a85d29489c8d1a890b58095abca4ab08ad495627929a8e8568ba3e93aa6d5591145052373a08d2d50598af2ad4077218844ab501474d291)) (k 7 12 0x24aa71d49d2a22268d989556e4a2146d25aa2444a82790a54492a5f94e9121a98a4a2b654533ced550d4955ab1262388a2b496a087aaa4a82ab5623c9342252258aba544912c5814561a2c50d09d87a9e9f9bf5d3f66269))))) (br 88 (k 7 15 0x2f4d30aaa825acec59a469fcb549868a747d49808ad8aa943f4954354b1d5441672744e02388a525cab2cd124191e5646f2dca544d2a0953996699c9d1356a1c25489405a69a8fe4951f4b4bd568851dd4e9124e476a2a1a6a1fc99c9ca350d359d9274d47f3b891c9d434d65a15b2754535154988aa349c57ad7) (k 7 14 0x1a446d234366210eb514541939ae89b2c850fa3695aa6c7c388694d8b544d962469f92f2750d356b95abd14a1968f8ee9d4892a2466d9a69acc44dd657a47c4895acb524a2087a3691a94877eb2cbdb48bd10e3dd1cab30d235aa2430d4f44d278f889a4f1f488d20f6a50ad4ce4e9124e69c4c5db5d9629495429e445c9521e4e294b32728fc8e269289aa4e3e93a7ec7cbd61886b2c82af5ae99))))))))
(br 91
(br 88
(br 107
(br 129 (br 96 (k 4 9 0x6521a712544792648b72d2a9a8692b01) (k 7 15 0x16a519be87841a44b528cdfad891274b5d787f24c519bf5bc9879194b54170a37d5bbb8b5b49ec45d3e49d174785c95a7f0f68f1bebe9597e6fc8c9e93a534bb4e61a4ae3aa510d52522519765493b15)) (k 6 8 0x1e4472fc8314687dcc8da4e99927490d1b0a9249d2386a0a2e63b2d14f4be66a58b524c6b36e4e13a96c55016f827c353540468c561f3b))
(br 93
(k 5 9 0xe31d42440d0e459269b136831c24389d2d5333f5368f11f4da5449e0696a3ead)
(br 109
(k 6 15 0x14a99a8e2fe1e81a468aa3f3b0a72ce1a7ec9c5252a86c75250ee49c8f819be8ba3e9b11d2830d2b6764565a4750da490149d238f91d49e06b90a726e764ec9b5cae6246a6d751d8fa0709)
(br 105
(br 92 (br 73 (k 3 5 0x1ec458e293a5d15) (br 129 (k 4 8 0x17ea5454ad26e8b97e93a3e7ea5c91) (br 143 (k 4 5 0x1e47ea5c4290695a8cad8fe4b8f691) (k 6 15 0xa312b2b584bf49c8684350a92c76ba435fa568fd2b44625c6243d271f8fd2b49a554d33b2368ba0a8a8ad2fe1aaacb48aa4a86a0b49)))) (k 7 12 0x25c8b27c9d22aa714f090ca2ca44a522a52a02832127094a42449d0e70cc4970f6388fea55fa5425aa797f0d7090f938fd2070d40612434592554ab3097275c25356953d0925d314890d4552d13486c0caac7d4aad))
(br 111 (k 7 13 0x3848e89b136624c4da4ea7a711161835d5353d3f53638509598fd53c052d14a70a121c4754db443490a546928f8852944f9224d9743dae91fa69030f264c7dfa45426bf55596ae448c4d4050543d163484b92299a6ce181a5a8f89b295664249126d26ad) (br 77 (k 4 8 0x96a67274ec9313324e4f0349481a471f) (br 89 (k 5 8 0x1e44595a4792e8710e5f1163f92e8fb844292aa5) (k 7 15 0x25a9dd0d332130324f2312e8a9820714ba628a96c8aad69189c91a2a819835f23e4e25cc197897305238fa4c4c4974550e24dc22f845c9d0325d4f45d1f5c94a6317227849ae4429730910ee11a516529ac96a661233b4989da468b1169f1de4e24ece5251baf8215722592243a2c771270fa3a2e0fe9348e3e7b))))))))
(br 128
(br 96
(k 6 11 0x939766b9be931279e9274cd237eaba43e1b3b23693a469b93386d246b97235cb93a93635cdf49977032062d47d236ba2fd374bcbb7e945a6c7c6ba1e53966bd)
(br 104
(br 89 (k 1 1 0xad) (k 6 15 0xb92b4c315a46a1a27a8695a576849edd483526ee2b48dc2a5c2d4914bda44692256d342d53393a6e8ba3f230b565a768fa9224541664fe16a8ccf4ad534c2a5))
(br 112
(br 89 (k 5 9 0x4bc7511f4b916952b4a52f49b919979091a5334aa746f97a5f94ea3) (br 152 (k 5 7 0x2f4291244a964a317a569a430aaa51865146d2b9) (br 145 (k 4 10 0x24e9b9366ba9f3d2546ba8c93a2ea6afd1f) (br 82 (k 5 10 0x86cec28dae569364e9770310d4665e939278ba1e5fb2c4ac7d49) (k 7 15 0x86c9ca0c3d3747cdf16a1725715a4120d491a8bf2e49bde871244792d74232c9bc98691e47ea1a4a95ab9c2a5c56838922ad2e4b54b9442e4bf26d2e5f09d8ac6fa6e4d95c65936834bda42fe1e6fa3e254912b49d2f52e2e4a22f4bf4d)))))
(br 93 (k 0 0 0x0) (br 60 (k 7 15 0x65a922fe7ec9d3745e068fc8c819bf4d0d728cee388fe6fa94970f64b95a5712e7524c2549f295fa3e95a2169a21b5b48cb323f4d294fe32d3b15a3e94a91c7cd6106972cd2648c49a3f4d6943d5745d464eab9) (br 56 (k 5 11 0x3f905184f6279be42cc54d056afc954164f2315a49a5c5f90e6d92aa5) (br 52 (k 5 8 0x154518fa3124c529fc4a9d4611265684ea1b551d5694a8ca91) (k 7 14 0x2561657e4da3223c9b29c828517a1ec411650a652b43f50aa52061050a49a543ea9a5e90d534bd429d41464e429be2d47f2b46fa4c56a129d0953a927775a4f6214df13a7ba691747c4a83a8a29d5fc9e4617e82ae44a9d4934b84a95a7f0b29d52a44459a62950a3f54d2f4ad1f4a54b842944bd16a4993a4f9ec3dd34208952b9066da5c2564e9ba2e8fc8c4695a4aa952261))))))))
(br 78
(br 100 (k 5 10 0x4953d28cc54d48c416626d12ab08a2309644dc6515) (k 7 15 0x711ac168829510a468f68aa9cad22ad7166659ae5f1316baa269030acd2a539ae34c741447b4966256a2a4ba1c1ae712ce32a50a2946b4ace7ab08b5988ad27ac6a3a9514a1fd699e93d9798d2631d4f52a711666b93d6589a32c9b4a9e6325e4a0904a096b31585497eb841fa82cc52ab0a4a56851d55c30912a9194ab0aaa5688a8f6ad16432e627d19681a54988df91a2b252f61291))
(br 93
(k 7 15 0xc326c972548523286a34b529a98a2b1d1ae8e986415594762a35e462554aa923a86a62a691a4295a8a8ad4555252c24529e4344d729d6a3c90a25c6d48d5a10e2ea127128c79528a554b8452841a4a7d27a714d89b4789340c4dd174f8be5052b1963e9b4a87d2a4a5061c7cb66ba554e28cd726c7d1a4a2a3a34aa48568b0498a468a85f206498fa42b05154d89b3051553996c9)
(br 83
(br 96 (k 7 13 0x46c28c639dc3c49c9d1747c1264f10496a3e49a56958783b993273f85b1fc414163621e954347b2e47d1fc9b24d46c321e4649b4f49596a925e926d7126434b92e90d4951f464662089326cd68a8935fa0adf) (br 112 (k 5 13 0x1725a95a5492a1fce27b5a4516625f5349110a4a9165a89548a9454946b3) (br 100 (k 6 11 0x30cb910d474be4353d2889337d2747cdb3116a489734d0878cec3548da458fa51972b31254897315) (k 7 15 0x8f996952b40a31f4aa1a42a95150b31b4a5434208434125aaaa0a6120a174ca4dcc50a10a6d1ecb3294514590524c9b104751454621b3b06536a0b1f4b493144429271548ae4474714c5414350a5942114a9f4345145947194f47e9098697a46865a930d196ad1af3d28887b0d0910ab95a4f61fca334d1b49d171470f8a86dae5091273f89520c9321e1e33b0d66a9))))
(br 73
(br 111 (k 6 10 0x4242a63a70a12d120c1464fb4522608c154b5c489c25249117c83495821a2c15aa6c609c284952b3087709ae4da1225ce148870a5cb335d52ad) (br 107 (k 6 10 0x13e0da60a7e4e97a2c254c12a64e49d4db79fc27d2b53e6697a8c0dc1f4fade48cfe47a4f030ab254a35c9c22558212a38b05530f) (br 135 (k 7 13 0x59a2a6994620cad4bae44a8c2690b34a897214b35c9c41676112a97947415ca12790b90e241b0d668a92ea904f97a41a5d7223abf21ca38a8da1b59254a445f9461e4c30b9244b58e8aebf28d2e1c48323c9536b8424b1953d2b4a9190bd2b5c86910a3e92ab92457ec1) (br 151 (br 96 (k 4 6 0x29a38ae43ba44929064a91e20d72c3) (k 6 15 0xd328c534514c34f916715c91a5a95a8c83a8fa9123448906b52b5a2186cb54a5c2d4ad688f28c9926d1524b87f40cd111a976197eb3)) (br 163 (k 6 12 0x27c7745c9c67d2a9e92e51a962e48713c2da546b93b0c2b52e36a2ad31098d897a58b34cca6992439668b1664313c5996c439669734e4ebf) (br 167 (k 6 11 0x296971fca312e36b4c1fc9993e8dafc59b2cd3af8d33071e10c4f25c4ba2acb2fcd3b590512ebf30e4727) (k 7 14 0x3f8c9549225a91f4b82f5fc9f45c9c40d4bcfade414874ecfe2feb35bc2f1dc5985e3ba7c3f8b3306071f16aa5a3e4e13c874b898a5546c313e2b54d1b456a5e3ed304bb0c8726e36182b9426062e5a60e215b154269a6490e21d0959a2c5995a5a9fc59983031223053b48e923693b2ce3a9734e4ebf)))))))
(br 138 (br 53 (k 6 13 0x2a47d234519164f95225ab95291a569fc389e432d72b297b0906925c855c91e35ca55f936c110514abf3fb44c9) (br 48 (k 6 10 0x1225489132a4ab91f531345190d732d0e0faa51723bab57e17268983614c51982896d84bf4c519495b67f) (br 43 (k 6 14 0x4590a4b8854c546b926cbd2348ca94ad02d8fa5e956429d5724d95a911725e95b0915a43d7e51b44c9) (br 38 (k 6 14 0x11e42b04513c8fab92f48d42465972a9324d110a549315291a4155a2b48d3c842952a32fd0568846cb4774ec85609927f) (k 7 13 0xda1e57a1223caf70ab9173254641e5725491b0d152244790f572650915c9827d0bf4152242952d123219442c743d2950d0d26d5c848b3ac6a3ab9304fa156bf2a44b54a6498254a8c54c15a21c45ca0a914c5192a4d1569fc1b44d952755c81687a36ae49b3289b2a4a3295a22fd5a43))))) (br 105 (k 4 10 0xa512e479465295ab90fd2b5315cc6509244c9) (k 7 15 0x60a76a323282a12166954bd0521cbf8d8598c64fc9d2e20a5f94b5b15242ab67eacd4d1c3238191b1dc68c0cbf5185967a951ac872fca387b0c6ed674f48759855494bf5342b4a93467a9790eb31c323818b38d93d2fe1ecb08d41566359061e443aa4c951b7c528df5ca122a52728cdf60922db)))))))))
(br 111
(br 157
(br 83
(br 73
(k 6 12 0x489c2b50e24056ab134c224ad295c22f4e2808e1488529c4e11c29126d62bf26246a4a8cb24b324a968969329b384d78c89fa671943d153ea02c1)
(br 85
(k 5 8 0x464999663f5875c88b5fa1525324588975c982bd)
(br 109
(k 5 11 0xb31192c56a14aad475725996c54972589345f96a599dd2d21428d723e97e5a92ebd)
(br 79
(k 5 12 0x51d592942448b2d8621f966b90e623966bd18252966b5234d32a6a1a2639916454a5225a6c9)
(br 151
(k 3 4 0x10ad322ca5)
(br 49
(k 6 13 0x266a5a7e87a4e5b47c772f41f8c11123a9fc9ba4e8b26497234b6968b52fcb1305132ccee113595e9ed43)
(br 161 (k 0 0 0x0) (br 43 (k 4 7 0x28c6b22c264b1519052c56699a267b) (br 37 (k 5 9 0x3b90ad344c3b90a731acbd22c5fa0a4fe66c18e1466262c5667b) (br 31 (k 5 10 0x5c9625aa8d531ac8b34d130c951aa6116a9d7d1f899667b) (br 25 (k 5 7 0x17e51a66272b22fe6a52d7d4726a9fa2a47d9234d4a87) (br 19 (k 5 10 0xca4696a64c4d051725e992a31acbf15944d72568b94056a5f97a87) (br 7 (k 4 8 0x652d4972eaf51f0e4c9) (k 6 15 0x294c949c459464c91a428ee1125a93a5d5ed7c40546c1a66295674717a5a82d8629690ab91dcb52f4ba61d7f08d7759d4749d3f1fa311351f648d352a1c529131debea38d31923ba8d0e1b))))))))))))))
(br 107 (k 7 13 0x25c7f48d5344c872fc4c93558952568a588691a24b1405725fa8c44a024b97a6097e8b0a56095a5f8bf43a6c2e4b140515348894d4b12757aab0ad122b15f95215aa92657a2c501344a526c7d2fd8293) (br 95 (br 147 (k 5 8 0x46484a2a8cab53d232b91438aa3e8ed24c5abea4a6701) (k 7 12 0xa8a8648ebe69a4c529ec24ebea7a5e9fa3e4d48d4649b57cd3bb87f2349b2025cb4d19d3a1ca7afe43b7e979b63d869a86932949fcd523bb8adcfd2f43f4e972be979ab58d834cc6b47d0e47469a1c8e9dd2655d9c458d350d2e28d332cc69a5cf64ccce25cb31667b2ba462149b05d2d2f45e89c6755844b4c9f8766d9665714a2726d2636c8b24d834ac52b4d0f47)) (br 92 (br 128 (k 4 7 0x11347c3d13e4da624b94aad2d25a9458ca3efd) (br 88 (k 6 15 0x12e93c25131564faeeb392e43a4f1d0852ee344b934afa8670a4e6d13e4ba4e43a82aaaf44f92e9390ead4b43252747ec2fd) (k 7 12 0x9928c56c6dd1d674fa4e21231a4e9f2b8a334c29a06319469f26d0e26c871232ccb68197a9f3388708726546a5d1caca7d234ba244b4fdb0821b2703c690344d36428fd216122271d2b4a8cb62a7f08c8fe3aa8d0f1f))) (k 7 15 0x146319266d93eb5232209c280aac9ea4a80ac42d53e529624b9191f50155b044bd1328dc24c9522648aa02499629b44c8cb85822a4e1475134245713e634bc2653684b6ca569881b85134257ab30655185291a44a8d6a4d9524744dac5562c4a92ad92608afa6282cdd6720b2713f4725d66d113a24d011e4992a4892456a27c9369832956d15891945448a2643ac57aad)))))
(br 143
(br 145 (k 4 9 0x4957e6dc25352629ebf51941513) (br 109 (k 6 12 0x386d1afc425365f9668999c572267715a5e97e8729a5994a8e9096de624b626a723b3715a4256631eb321ca7c98e669a2727) (k 7 13 0x2feeecba1c474a55fa1259a5c5266284a3adb9134b6eea716b60d465f8e635931294a35d884a3b67262569670f293510e136a628ea9325498a340ca8a1e92a4cde9b84d94e5ea8cbf21298a4e933dd1c2e4d13052e0ce7344d665f8a93f4d3474a544d194993714a89a4cc614e8324c97226bb2fd0f2f)))
(br 129
(br 163 (k 7 14 0x2c51534d0e3f53646d23a292d51702454b1bb95d4b545b1ae45c8b9306329189b7e895ae4933061ae110d2b572344b9589925ec2423cc12d4b3a484aed250eee8912b50d12751fca1a57155cc743d9362e4a92b4b551a462f526d7) (k 7 12 0x2b4832cc4da7d231b68794d4fe5e872a617ea6a7e87978ad6d88e17e609672f3bd9c2fcad2ccac94ab99792b8793697109a9886d4dc2386463265e135326be9f54e260b94d95b1325db73713650ca1d2d331269a94b3f143afdad1b14b374f8a324c49afc974de46d7))
(br 94
(br 92 (k 6 12 0x8eaacb327d23708a919555186622fce248a2434e1e91a2612cdb8e8929e5414b62a18cd349e124752d7eac42ce8e9a9b610eab4bc84b6d0a28e7b10c5f549461ed2ea7) (k 7 15 0x262b4a253f54962871f495a328ea267eb844c5122c915b08caaaa7a92849cbc99d1d231c2ab8c8e1304fad716245513929137084bb84792a632ad1136096229629e5e51c651d247133f5c2b31ae4891d12f92c3cfd708ab2d4a329e32bf0c2488828ca892a5412447d988ad23444e743d0da5199448da64b09))
(br 150
(br 92 (br 52 (k 4 7 0x15b5134497a468910ea98c655a46bb292b1) (br 45 (k 5 9 0x1374fc525554650e3dd1c9f8b14f8c617e51e0cd3504df2f1515054e58b6d23) (br 31 (k 4 6 0x12f36d234355525e54e3a918a71d4c12c5b64d) (br 24 (k 4 7 0xe12c5613448c99555123448d627cdb539624d) (br 17 (k 5 12 0x146a9906ab1fa8ecbcdb48c28d56a993e97a46359b62247f3a8ab27cdb539624d) (br 213 (k 4 7 0xcaab4bd231fa91ac44496315246bb) (k 6 15 0x43a7e4fd1cdb48c43aa6318f6465566da46504d186aaa0a352c9fa3ad689a5e91a246b1127513e559b6a72c49b8f))))))) (k 7 13 0x2b576224792b57f0d474b504dc350546d1d5d90d56aa45d96a2cd5319055aee325aa6417e53b84a5868a7aa870c367a3852f2acdb8cb049e95aaaac449935a991d49d3f23aa4ccd3743e8e09ea0b5ce12965e44d1b41646d1))
(br 73
(br 192 (k 6 14 0x46ad28296b0127a4e9fb19182549930d1765a97e58ab444d19404e15a9622d582474e1295135f90647858b84a5599472bebba8f2744d362ecb1305af49) (br 199 (k 6 12 0x5dd67212a708ac4cabafaee44e5e305b691c9c97141455768797e60b5c49d4e4797e5993624f0d48d1b5291b48d19708a3c9c93c6e3a24727899273f5af49) (br 206 (k 6 11 0xa7a7e87a66ab22a7ea1a99a1e9fd4c6cd6b327062794e69cbc59982db1a26496260aa323122529325494e27a8ec6486a268d555821c4c123c93a269b152d16491d4056226c5f962e12956749) (br 213 (k 6 14 0x43c6b9575f44c44d5a6bcbc26cad9390e4bb6c4fdae89c8c8ea262875f44c9712e5b5e57e4191e162e14751359864d51afb4ecdaeea1a8f274cd134d8529628c952c12edaf49) (br 220 (k 6 10 0x12743c6099250d1b55d7c4261e9fd4c58a0260b6c4c4b38990184cbc6b92e9fc8c5355d8daa2919fa9f99322d512ad231828c95258b6e4e475454c513344d72ce5f49) (br 227 (br 164 (k 6 15 0x25f2721d7735c46d4b4fd43af9b6bba664665ea3d9ca3a465f0b3979275ad2f6da4793247512469fa5f25) (k 5 9 0x10f9a9826493368d4355d7c529ae3461289cbc5996a60b6c6ba2723)) (k 7 15 0xd193cd45719ca735cc114ec9059d7d4393a7e2ce1e99aac46d4a13ca7898d184983504a76bcbc34d0e44ce14254e4b8a76bd4c5895a5996a60b6c304b16ba1249d3135e27230e15a9565893d4658214b2744c48e4e89d7c809c3455e57e24471304e14191e2a6a3c6c46cd3546bebba8f27177afa4f134d858b8493a8e3ba6ca559897d9c8725e91c9c9722ab3d1d51688a0a2abb29cab2fc82ac5af49)))))))
(br 86
(k 0 0 0x0)
(br 59
(k 6 13 0x3240e46f24869a9c9b2cecea8a4a6bd245f94546d2753d3f4de932311ba4a1c689ae292b32fcd7378a720cd72fd0f2f0bf264b3305012c692db)
(br 66
(br 192 (k 6 11 0x1192273d1530d23264aba7eae46da46434da10e36d9d511b8c9c9d5d59c476ce48cbf15544fe2e522519fb49) (br 199 (k 6 13 0x24e5faad9759cafa9d7725d531665f855ae47d2fd0e21d4f2f14e4392edb26293c8c8e8b926cd19386e2e4a8afcae2fc8f26cd14387b2ac5fb6d4e4fd2f49) (br 206 (k 6 13 0x4dd0f28c4d55664d7d531195557217e6fd98d12e43d6947923555529932f16260b6c9bc8c48e4e49c97c4ce1476ce4bd5318c7b23adb167232f8b12cc92454a33f516476a349) (br 213 (k 6 13 0x5f8fd5caac2e64e2ba6e4392edb0ab36d7268cbc46d7284a264bc8c5193a58822d56699464ba24bb2c57222501274bb4d94727d2325d664f5a349) (br 220 (k 6 10 0x10f1824f535559935f21289d4c84a26306b2d99932f212db48c162a727a51aac87afaa6234c95ae5e475136da4749) (br 227 (k 6 11 0x49d37182559935f0c64394355b0621f6621ed664cbc58982db12f231b63f4e1475133062aebe97c9ece918bf136b32488eb6d232f87ed1d355ad2f48ea349) (br 45 (k 5 9 0x25c598c14d9929f0bf29e5e871ec4facf4719260a92db166a392f23) (k 7 13 0x2b93e43aac4d53e3f21f7713d4d55664d7cb48aeaaab9346b22fc5f9bf662e5934aed664cbc4355d5cb6c9392f2329a8e88929cb1488a3c9d1b3f91352d462470d53666465057e93324e99927c1aeeab26e89d4c599929f155acb4259d2ba39932f226db1663fc8c7e24eab54c556b2d09932f0d34393f47172db0ff230db2aece2b92e539234be6e4bcdb9388e9fb5159c8ba388c0f49))))))))
(k 6 13 0x13324e50d8328cb34ce8ebbad6ab13755d4c2c96224f4725d3735cde3185f9bc5d43cbc8aa0a8c88986c8c2d5825f8892c572db))))))))))
(br 107
(br 94
(br 93
(k 6 14 0x1bd234545f4fd2f1e4ab27eb496958a321f4ad495c229d826d061b133f4bed25b2324ca0a60a1345087a3913558c197a473309e875899fadeaf8891b497479232fa5eb510197a928ca0afd)
(br 75 (k 7 13 0x4649d9170127eb3a6e46e5e38470c04db6922a236128090182a369111b43ac6a68893a94e4ed14475094490129cca29cfab5046a2662b0a0a93a068da9208329d12c1504b98c92f46d2740d3b46602fd0b92b5151d4b12748668431d4c83275264ed6b36eb62c54f0f) (br 69 (k 7 15 0x40e327eb84994249126687aba39a0682c045f85fd2d35425122261e2fc8f2196f58d3343cbe13e5a93301494ad2e4a736d6c5853d424912135b44ddc70aa2a09224ca122e440ed2c891baaa26034d10518519232e14491a568d23848d2b519388b5424ad48848a249329cad5c89116a8954cc443d728c8a926c9d4893136e13151471124da4b59454934f94ec1) (br 129 (k 6 11 0x8091a9f2b4b115d5055580a4a8ca747909b27c9980a1226dc21b4bf22562b509b4493a91a2a58aa427a894f9254d8fac1) (br 135 (k 6 10 0x93225152b499156b1112386aa92a7a8ca2a9d0962e98329d339a9b6b5172ad898aa31944a2aa914ec1) (br 141 (k 7 15 0x49ca3a6653cfd8f22e27d4729e4f7f5bd4f06b29e4e158fd4cede6f1224eafcb7a4e9fa6260cbc1368ad9d223c96a249825bcbf53d2fd4a4a370de51e5e5f90c58833125251d5223c839a2443548a76093cb78de5fa5e67) (br 57 (br 159 (k 4 7 0x46501415094552324a91a2b33) (k 7 15 0x12f4552309f4716227b055552d235223c92356d4d5a91556d5260c9ca38158f69f1868ba3d4f13abf93e1c244b5516266193156d15b9947a19bf64d6725e65c96676f080a3284ad48ae34fd4ce4f6328e9789f63d174bd4736e4f4b)) (k 4 7 0x9b2aca713a9318c49c8d33))))))))
(br 101
(br 84 (br 93 (k 3 5 0x8aa466f4bc32a2a93) (br 78 (k 3 4 0x9315a4ab0cab) (k 6 15 0x1c40ba9f2963aae9fa4f4a4a3298bf51d558fd474a55a9864688aa129f2355a890a336e2a7f0890d68d6196aa715643d41bc89198862308892b4a0cc48aa448a4750d174869e52f44c952b4e293))) (br 112 (k 6 9 0x4f89a3e92a9d12e518fe12f194493aad1562755ac30a75293abb11d44a023a8fe2244f5184f19576b9) (k 7 15 0xad2d45dac25a891a623092e55d55052d55a8915a92a1a7e9e4244a325d4a275561c465539760fe7e93a46a247ea1a590fd44984711e56b0115a92a1a0e29d1f48d5350d80a64a893f295233891da089d266028aa63191463a8fd1c4879fa971fc790c298ad460ea28a882a30ba9686f7ea451213e9120a43a5ca34992716b351565189728c3952bf54d1fb0d8088b8e4655044f45576b9)))
(br 129
(br 135
(k 6 13 0x3d946b52a4ad1153d8a54d546b912ec122c405351fd465895a5a93adb060ced464e95a58aa6930c12c5b6bf1b60ae35d2d3751aa7170b5479521d46b1fd461bd0e4b8bf2949d2b456aa526c3)
(br 159
(br 93 (k 5 10 0x236bf88f28d27232cf4712b455595192a9e89382b0c46ca3a393561a1c5fa7b17) (br 97 (k 6 10 0x344a90a97092b608928fcbf48a4c4393a61126751462a53a7f0a33d9054896b46e56891526898315) (k 7 13 0x13b48d1714b26d12808772548f498e149d624ad15548932c54ac12b464d7f50d1b4d892a6c8347892922b14f89d2c52b51ad412295a2525518ea3f50d80870a8d62256a34788a8fd488524547a4948ea324a7920d260f73b48d472eeb593e91899a3a4d2eb92765ad436d94323d261359da4c9f45d46bf)))
(br 95
(k 5 10 0x52d5f54d4306f5b2467f08f5ad3946e4658eb658d8234509a6c9d2b)
(br 79
(br 90 (k 4 9 0x43523a3adeafa2e4f64f010ca38a4ab1) (br 97 (k 4 7 0x33f475dc93dbc93d7c3854647cdc9194b17) (br 88 (k 4 6 0x80d1d5f45d271353854651d9f49d2eb9) (br 86 (k 3 6 0x385165192e8912e93) (br 84 (k 4 11 0x28c9bc1b5ecca2a48a247f12d3f57293a4c9d) (br 78 (k 0 0 0x0) (k 6 15 0x1134757d170b4ab68b296c1448fe809870dd6f1fd263f4f24ec8b67d2e4d64e3f66e4d51548e2eb909345582a5)))))))
(br 175 (k 7 14 0xc32ed3336c931b649aa245d1d2720228cb52a4a56186d8c64391eb5588a35c8c324c875d9fc5d853194a36196a1b4c14554128f2b4787c10e8f5a98221d865d82d4ff47518bca3a2e1ba4e20247ad4b926a529b693926c32ecfe3f13a13aa321d866092630c8750c935da4e5f11728e93163235d8bb608bb304a9295866f) (k 7 14 0x1232a2935acdb14621d771749ca3a4e15a589725dd1c61cdcfe1b6b52e4c113751b0c31aec6187e2e1769b9fc2e5266d91f471865d8cf171f94759d77187171865c98327278529525a9825dd1c5dd9d7749c26ea361983172fdfc5d9824dd866f1469d89b23c4f17d8623c5f18d761fc5f20d2630c2274749aecdf6f))))))
(br 73
(br 93 (br 150 (k 3 5 0x232899954122715) (k 7 15 0x24eb929f892276f2de5c933a0b068a92f958c44bc729f89732a568a9a499a4e9f905a0a564ce2b49292999155267e2754d93ee4a3a5e898654564e91a7fab25e93a7e49d13329138aa564cd274fd2b456939d25e919699f8fd93e3c5046593a7e8ae0499a2a89a4663c6325e8aa2e4e425014567f65)) (br 97 (br 147 (k 4 8 0x25c3992e3fe94d296c9d5349dae70f) (br 135 (k 6 15 0x25e89b6d5f53d5314e4acac53cfc5f94a4e95a2551354d946d876a9a7e2a4a395ee49f89549657ab16144d528a94f54d3f4aee79d29e1d897dce7e596a78129e25d156daa695cec4eca79faa72d) (k 6 13 0x1b9514bcbd2559d47082a3afd5465eafacea3ced1329625d152a54629a4ea8c6e25c9b219054251548cb62a51525cce48d2f59581246a1d252d39cfc4151551a276f2328aa127f))) (br 96 (k 7 13 0xb78cf2f0cf3b44ca48a39d9155369e5bc6728d4d97ccc1857ec654d4352597a5c4ed334be1a91a4a4ed331fdfa808a31fca1cce2a24658a8e0b3f14620cdb54c7f5448d3852e2e44aa8c41a9d528ac3c7ea1e1169f116bf29c87a8a97234e221a3e91a911b48ca1afd43f1e4b69b27) (k 7 15 0x9728c37a5e2332f59d4f4ad2e245453f44247954a2aa31511d52551a8a489fa731467f9f87f0fea323c47d3c45546488ff3f29a52cbe664ccfd0fe4be94458fe7ee3c4bd364e15297a8c54a5c559463f92b22d2f3b12f2d87ae45349d4cd0f48839a1e99a44fe4bd3b48d9f61d6f1725295aa693b271b70f4b85325ca1c9d2f43c7b4593929236a5d1561c70dbc9da5f4b43d46bf))))
(br 150
(br 83 (k 7 14 0xe15a92e51ae49122a4baa4992c451a827089728ca914719384b6c32924aa7a0df2f45cb645c9fc789f9d91730ca5038a52646f4bcc30a9551471943444cf49511b048baec43582236324c9c2559624656a4657245d763112746d725891b28d19264e161897d651729547609763f) (br 93 (k 5 8 0x22e91ebc52a4799247414543f53348f5e4649729523cc9694ce2a6922e61a465b) (k 7 15 0xcab0ae4ad2fd190a323c97244a55ca1ac117ed113568a327098212e52ae4a92b4918de3db04b517e97a7e87b0cb61fa91454620975c96cad2fc37b0416cfe295234d6b6c31f8a8ae4a8a4e9ab44e116a518a32d4f68ab049a384d11c28cafc218dec13ba24b0a9236c52dc2a891393dad394be1a5263a46d3f49e0ab1)))
(br 59
(br 178 (k 4 6 0x43d192b71544c4564e8d9455465e48e7f49) (br 185 (k 5 10 0x58d3f52d0f44c64cfd50e4e9794649d13a590d465159f92f48e3749) (br 192 (k 6 11 0x992aca921a8ea0a8d946b10fea091d46d4158b04c33061ca82bb4542d4ab8095221eb55887b22cbf26c4da7d82455873b) (k 7 14 0xb7a8d2f53c45546c9a46618ff3f2024ac9c4b9825fc3c0f7272b63fcfd6a6c59954479244e12c57e1d44fa247f24e9fac51560893a2515618618df4721ca2aa2a5a4e9fcbc9fc8d774914a55952385015d9795358258889a8691b04c39de7425f1b0ff3f247275a88b1b6a326d8228eb5c6d2f52d3f5f8fd51d2f1bc875d90f09787a4eb51274f936c1246a1afe778f))))
(br 157 (br 38 (k 6 11 0x3043f5355c9c260a250127487ac41874ba3abe978fe4352548c345464ec5461a46419fe7e4fd2f998b52fcb1938b92fcfd4bcdb1b69fb0e1e5b) (br 31 (k 6 13 0x21e9f89e4397ea30ea6749c53d3f2185ea3a5c4d93f619fca3abe978ce20253962a36ad5b147479fa661863dcfc974dcfe19c971ec9b2fe4e304bf30e1e5b) (br 24 (k 6 11 0x19c4da667f1b69f8a94889d95a8c435190cf159f92f19d13a589ab0d231acdb26c6793a66146899ecdb30e1e5b) (br 17 (k 6 11 0x5c98660a251517e9d2c46190e7f28e978fe1128093a53a8c3d9fe7e48e4e28d2f998b92fc5f9ecdb30e1e5b) (br 10 (k 6 11 0xbf0bf14e7e939ec8798c5fcbc5f90edb48c9fa4e4fcfe87b0c2e4c1448b98089b2fcab21d622d53a69) (k 7 15 0xa715e3226aa326aa3e362a9188ab0d7f19c7b3fcfc2fc8ba3abe5ccdb30e5e04f53b56a310cced1e7f4b2b69fa2a91c9c4567e93a5f330975c8a725d825fa5e6d93f61c3c2729392eb9272c33051222d272b901309013a89b404fe1463f8eab93062a2a4b52fd3a1ec9b2fcab21d6269)))))) (k 6 9 0x11b236a8a965367ea31a25496260a4493aa2a59199fad48aa32304b14051586ccc4e8f280a3a82a32fd))))))))
(br 95
(br 139
(br 142 (k 6 10 0x49cfd34c5cc6493a32d11725db84a68d14b93d4654a1d4b160a2b031fa304972960669c7ca8ae21736b36ca5b092a346f22c2c1384d18ccb4147614957298a7a8c9c2bd) (br 137 (k 6 14 0x585b25ec9ca334d6958d4b4b503091af4cb93a96a296917cc1296070103aa46d993996a5a5b0d206a5a7325) (br 112 (k 7 13 0xcb24e4da5a65a3e7b17621936299a68708f9eccb399a6a192c3fa4e9892517ca1d467e6f0be36aeaaf8c3186a350eb6302b1c95519f93d988a347d83472868f925ad9519f919b4a63351b2809764b636495519fa4f23093d9d0f6596796a3ea5) (br 152 (k 6 10 0x4d4a548c5287164a3257c5736d7268b2c24e87c35154890d4951561892d748c96b0d53572d910f1a661a4727809b28aa32bd27f1f) (br 147 (k 6 11 0x13d2549fa46529126498268c6429c8cae5b24fe5a65c3456d3f81861a950334d3f48d96173234fd7b011b26092d869a315) (br 162 (k 6 11 0xd12327eaf238992b916332572689827d28264a0268a1c929a280a449697a9b09134e06c0aca969014663ea5) (k 7 15 0x1a4d90d6bd47cc9233a12a669a478b2969fa1e5714bdbb3e3fd7cdb0d140522244d26dcb1e855f3252314edb24664abe6de7d721b74d454c9139506c723d49632cf23246689b57536cc9ca919404d14d5233271649486a7b234d4919131929e9aa4701327022e519404d132523bbb0cb383ad49968f92d32d3f40d6761aee87892a5)))))))
(br 147
(br 157
(br 138 (k 4 8 0x6093a68d255b43d1931a3f9b343) (br 145 (k 5 8 0x9f0adab2075f58c609c2a093d5893b7521aa4d0d39) (br 159 (k 5 12 0x12d2b2b0afe19761b9a3229c9351e930d0a3a9669a8b8b62539526028cc7c57d8b86ab68f9b709) (br 187 (k 5 11 0x16330cd340cc12cc609669316660b2459a06338d340cb3406d6a50d3b5a862791659d1d35) (br 96 (k 3 3 0x11947ca196785) (br 89 (k 5 8 0x2be99c057f52436545b58bd60cd397d6c346b64ce03bd2b6bf899d6e5faf) (br 75 (k 4 10 0x9d16184a0a809b2a2a1e8ca3f5b) (k 7 15 0xce9f22d676f5852928ca0234d0eb193a6493d525615d66a891a62b4ab3d89ca3ab26dac636d3a6493d5866a351b664a6a51143a39b66493a9a97c87a124273a5263a969b4b193a1389f59c773d91d46501ad919404407764053b85e587b2754134f7a13a6330b6736ca1c0f5ea5))))))))
(br 145
(br 168 (k 4 9 0x2928f32c81a0aaea5a86dac4e9934353539) (br 69 (k 6 12 0x48dd45ea5a819b4db2733325a8184f3449da49b651d5953d4d4e666751652f50352539bf965524f6525474e636254ad385975f0f640d2dbf92d7ea7240d49e7a8665a3c8ca0b45) (br 179 (k 6 13 0x2ec1ccd6499764e6669f11b0ad6340c373f893398ce50d76999bc26749504fd4fefe24d96b5a8777196adb0632d265accb5da675f) (k 7 15 0x1331bd7c4985c7710c4f96b46ccbafaec5a9226713d52539af9fc4883440d36349c2271b23fb0d450999053ebb8de2868aa82bb13c7f138a4dfc7b46ccbafa8a46c4313c7f40c5d89c26ccb4f8963d9b66725f7e37f1b32c338fe7b262c0a8270d0faa5f0b1405363458634501488bd5c9c229addac664966731665a99c4357270aec2c49baf8de7f07e4fa5f523652d12d8aa034919696c349ec0f7e75))))
(br 109
(br 96 (k 5 9 0x4c5454746912a911655996a7d0894f92ab92951f) (k 7 15 0x13144c550d21a82a7e2f52d32e2ab9115505315cc6497151246b64ba1a151b5a86b0c349d3f51f988a8c351fa6a7e5854d8ab648aa7e1939d1fa7d19662224653648eae70a3f52a2634daa85ab65812256540e1b0921a7ea1243d4a4b90959ab60b56cacb0d3f6629f9bb4c44f17b7f34e55d0e2ab1))
(br 97
(br 135 (k 6 11 0x29452a247b0d1326eab3534ba8a74f8c936567312eaa6c545289f988f6325668aedc9896647c6b1fca7baa2a2b0c959a9a5cd6514e8fa7c649a2b398a2a6d22b1d) (br 179 (k 7 14 0x4fd4d29a55d0d0346d7356c97853cfd5b208564050d368b356e3b6b27eade6c4fce65feb61cf36a58b3bd95656d1f819a629d1f56f46b9d7c6bd4a3d92e5992f34c439931b2aeb7830d98c9fa80a068284ba9d831ae1a2ea819976b8f95777) (k 7 15 0x1012ccd11668a9bc809a25cd1c6c9c26892c4891270a3a68972931224293ac913e50eee97a3a2cebeeb8b325d314578a1ec690551d13e8e92c27262ad8e6d64c47b2cd153790546c4b1bc4946515476b22cc8945592534c914428cc45a992b345467a94d4554d184a06a48d92d54986a8a25ab9344c98c8a4d6e3a1a264a462b51)))
(br 151
(br 82 (k 5 9 0x59aac699662ccde4351d46427515264654555d9c6589d25a819b481ccd1d499570f) (br 100 (k 5 9 0x13350d132ba6cd3450ef6b8abaa4cc481cfc24c71255222acfac110e89a1227ce6b3) (br 163 (k 6 15 0x1a691182e123a24c851a45b09c8fa48a2aad7a5365a65a2c1b51d49a66699662f4d94b50e55c3cb58b35ed4355efc84d44a8a133f) (k 7 14 0x569b34d2928e89dd089dc2909a6a5cd990f27aa2c4d43bd8d34fcc48ca12a8cfc3e972a6b043e885555412f50eb315b305314ff4a4750944e9a4fc974e967d70b613aca3a9099f89f9896660f148d9564391b574d92b69a50e6240d519f89318c874b94d6088e99449af4d359d64bbab66090d62c489c25c9b460ab75f474ea4c55bdf849cfcadacc49a5cc1b391da88c156e1f6b))))
(br 163 (br 73 (k 7 13 0x585593845edd448a6270d253347423b73bfb02a4a5a115476e6c0dfd2d29897455960e24e992709d464b4e5ba1816f06a19674932d2d8da2c4b61a8aa32435195d51db59965c6875113514cda8eb46bd88b5ed334759659b4f0f) (k 7 14 0x22d3f2cc34c5d3a963a8a1e45a7c4faf68791600d7f59e0cdfabe32eea4b4da8e872648b350ea206d14d3e27b4d7b87dac9f966458a1997511670f22d3e4b1365996b60d3e4cd7f50ea22cc732f89f459bc2d46734c8b598ee19c4b9a75112e698727510147ccb6996689a670f0d35e99696a2d3e1a7519f9ec1ccbb4f873bd86cae65ea5a7559a7e0ce9f2d6b34fea222659af4771fa854b5164ce1eab)) (br 175 (br 73 (k 7 15 0x46da714e626597c34ccb2fa24399ec5db04b3048c6cb65d9a6399d4b58f669997511832ccd38d9976702729c139eefe29949594ada2b7360d038d9315348965a2c8988b5cc22ee77b2cd3f2ff0359e361169fc6cb344d330dc45a7e4313ca659c53546d647996ab) (k 7 14 0x99cd5832b234cb3c197446ec65991e659159aaac65b06365031dccb55b244f8b3166ab2e82a13a6a64dac4797f32c8f4f88f32cba1365d1241509cc9b589fc251547e6a631355582e29889966ab8d88b2ad1ed38734fcd32eca72aed66f2ce9f966564271bc99a3f353253e7b07b2e859976d62cc81d445f59c8b649132cd034cc65a06c92cf3555a1c3b996818d34cc65aaecea5)) (k 6 12 0x19681905452268190d44cda1b76ec5973baa3a7511d27ceadf8cc59a0a81a32a2a3b5128681967672070f))))))))
(br 135
(br 163
(br 105 (br 138 (k 2 2 0x2e4b1) (br 174 (k 4 8 0x5c9c28ed6c96d3492a7b3f294b3) (br 183 (k 4 9 0xb38a34d1ec163854f9166d98bbdcc465a94b3) (br 66 (k 5 9 0x4f52d4748c94d234fd27603a5237db0b1368f64653d52967c92128ea9e61a27b7) (br 39 (k 3 4 0x49dac4fa3ca3) (k 6 15 0x1869a7ea8a969b42953dd0913db95c96a7ab0e2c80ac29edd45296297b6c98ad29f8b127ca33d94a5981ca2a9a7ea7a968651d1c23594e29cb36c9622b2623d94a3d)))))) (br 112 (k 6 12 0xa314f4b86d474ee53a4c1b5264b0963994f23d134995c28da749ad73b4bc478a324cee538ceab1168714649853a5ed209c4f0dabadee9a2bb259f82d485c2a6abda7cd2cfe62c3) (k 7 15 0x14f555315ec536124c63a364cb92a2a7f0f665a5e5183c929554c6d665a5e1d11eb5a5e519962b25e659616348547d093f8e4b5946979965554f4c4e2471a25ea02425134c64a4c62a96cd44956180992689b28a8c9364d1a89828d22627ec34c486a9468c7513b590d4b51dc490db091330e3692a2b191195156353d721729328d339885caf4d943612173614c63a2f52d12653a5ab913a65b46d932586fd)))
(br 83 (k 7 11 0x29627cd395c876dd879fb0c34cfd46449a66a5a1f6661c9d14a411b51d61852b0d834cca3c5a272f34e4763630d1b34ece34d5159e5e1ecab33d4cc7ad64fa5e465894d4e162d1dd389ae9d895ff8e5ac67186a30a3badfcc0adeaecbf0f3b) (br 75 (k 7 15 0x27d8354cdb1872f11f66d3e9f9514d5892ea8edfc98ab76b9d93b4fc9f63db61c48d18d8b5ed1938470b0d3b97e5c6dacfc7197b5b06c78e197aa7b71266da6a2968cb6d1b4fc70b172f23a9a9c33bcbe9c4353d7e91abda32708b7d6453f06dfa3f352943da5e384da93618b7a3ec32d693a98a54d67777) (br 67 (br 179 (k 4 7 0x47c3d1cc8f9875d23e99ab74b2d697c0d15) (br 211 (k 5 9 0x13b8a96783306d59fc22d83a9a5e9d9b69347c23c575ad3b4bd2777) (br 219 (k 5 10 0x16c2b1fc8b2b6999cc59b063fab75d455030c95ad03978f61265995669a3c3ddfd6ba998777) (k 7 14 0xb522c5893e5593a850ac528a5c08f453d3b4bf027316653f064eeb68fd744fed697c0c47c5411d34d1eb5a4ea624d862d77f9d89319252a14999cd811c34b40e5f772a6559b62acc318777bfa760ce8911fae90b31b58c38df5c133476a6c19a69327cab36d1e2675330d3b1334752655a7777bf973099b4d1949993779788ea67534be37c7)))) (k 5 9 0xc1ade3fb0c61cbccf986db1b69781ecd32ac93b5cec7ea3270cbeee77)))))
(br 143
(br 157 (k 5 11 0x1455456311d69ce4b5a3282b12a49b6466ea92a733f26260a7f4b) (br 179 (br 142 (k 3 4 0x25e6dc0d63) (k 7 15 0x4fa8e979b64da7f4548c81ddc918439935b2cc80a82a89a34d4fe8abbb0c51d864fb1ebbaa691d8c1973f58d032ed2f28c92a3451a6ea21ed5b5dd23af8bbb0d2f25edb6985aa8f01585fb091963d94bb5a5e8c8c8a5b4d346c1aa6b1d6cc14fe36e1)) (k 7 15 0x2322958f36da651976a71b7b765d2325b770bb2969c977d5a387f2ed035dd0e2253f1b47b3054e27c4668ec324d234b8649b6a75df5275098b4d634fd4e27ebb4e55da38cc1094e5a74b2ed3f135386b6a6a7e60c6e8e237314fc7b3054e0b1ab7478db84d34d5874b8e14d6ef252624fd6f1474bd2c97a46bb28e6db4e122ec6cb4e0a1a664c74c34b53f5163225e9721cb1e1e0751)))
(br 163
(br 159 (k 7 15 0xe157d634c5512ba9caa26952d70cec436769e93d4c55197935b0c649d982635c29e9634ee1b25276ac93b8ca9a9cc8c86a46fd28a4ee1b011199d92598c541370d48cd346676a297305262b392f2bad992b0248d335e98b272b0d7cdb4ce770908c9c35930ecea294d5754592a131b) (k 6 10 0x5dd132128cb4c494d184a1a80a337b22644e9ac2aee44d6647513608cb52ccc54612464cb4b61b4b2028488ed253d7e8e144e3228a84d9da71b))
(br 167
(k 6 8 0x42513464c3919b398733b4c6a48bc38d330c33d4ecf1b0ce4352e8d86da5c671266494a87c3d2c338a5c3acf332ee5445f4b96b9d87ea87235ad3b36ecf3f)
(br 175
(br 83 (k 6 13 0x34ca30be13c6d332ec69a9699a3667113699468da665d8649b65f09f0e5349d324a5bbdbcbda36999fc32ca32767f4ce1a28cd32ee4a7ea024260a28d4b2ee3228e2a21367186a2c96373f) (br 179 (k 7 15 0xb33fc0cbbccc82b4c47509439871b07f81a3677206d9b466196669b6e2cca348d1533ab634d1946c3f94ccb4984bd0f0345666156875d92f30c531ed1b14b46f2eada665d99cae0e651a4cd356cdb8ce7f2ecef3f) (k 6 11 0x519fa2d8870322c52a0a89aec67126699773f0c93394a112935acc95dd4d2cca5c38a2c95775453b24abba77a70fe8de5e7e87)))
(br 179 (k 7 12 0x6191b435c284dac9f4cc86a2a5656b8c9c29acec81a669db6cbb9865ddc29d89da065727d7724c7f2ed2e24c2b9fcbb3bc8c50e1a92a32133929a3512666d987433f6122e3253f5014151ba290350d3346cfd4663a4fd3331eb5e2c8ca3bb35dcc37090d3851d50c99c66772f) (br 183 (br 83 (k 7 13 0x2ef3b46c4ce7634c7f28d3f46d8632efd5ed51c58d3464a346cbb8993b2624ea9ad346cbbeb9330e2c793ad346cbbe383aa4a70b0c8b2371323270992a1cef4e34c44d76699466f0a58ca269327eab30eef2f) (k 7 13 0x9cced2546c474db9d92561b168dcbc295135d8fd81886a3293564a530d2e54481a93254ee7e9993b17689a0624ca54bcbcae27697a5ccf77067256bb22e5e24b3b46cc592524b094994a295866dcbd2f87)) (br 187 (k 7 15 0xa5aeca191a7ec0c8c931276a51ba1c4cc6f324a54399c19e9699a9c5453b495192335910954475495269de3ccbb5653dae96202869c34b5d945bd91d515094ecc38194a972068a91945523a88bb40d33928baa4d496ac43525b594a9a992a722a81cce773f) (br 83 (k 7 13 0xd3926519a6126c3a8cc334cae34d0e4fcec9d9773346c233874993f1474b46d8612645e1c7f30d0e51505424e147551c5884cfd4b27f339d91b898c3b4d3346fae21a8ca133f28cbb4cc19da6519774b2331be38a1dec6093b3392f4b21292cfc69a3245c6f4f2f) (k 7 15 0x151494c34ed031869db4d7b46ca89234be4a4645756d259dcfc516a65ad866d95336e4a20a8ca2b5b0a34ba4d974ce762129362c498ff3b11b4989329706c312b5db2ec18913fa6634cfd4652664898ea53b52a1c50e76c584999252d2c52a7e59a06c5dad3b43a26570599750e529926d99e5f8709dd2d7b24b3f46e5e4ecc310149526359762ec8b43cbf0e77))))))))))))
(br 135
(br 109
(br 75 (k 6 14 0x24fa718680ace9ba4f7f0bf9c4834dd254058684cbca31b24c555495521c489294d98ca02cb1668f0d9225668098258a54ad) (br 67 (k 5 11 0x2650122a5854f465b280ae48915234c7125aa95ca6e8ba3c952742a4d94fa024e926ad) (br 63 (k 6 13 0x5c9948e358fa4492b4708e4195c47d4f5c8fa4492b271dc44d3b30cce2b8a92ae4e3bb2c599a651956658ae8b8ee8f) (k 7 14 0x152b9254ad2ccd306b619560e27eb0d664a88ea5b190898ea5aa95c8c35699c23a6ca5aa95c95b870298be23d1d724a9fa464fd6595cad95b4c56747d4f5c8b94a8a927455a445ca2d962c55b2716b93952699fb372a2619a67e86194630c934b5661959656d1c8e0e269ae4953f4cb2b8c31664a9a6465615c95b470699fac3a3e5c226b9a395b87338cb28cc32b62e8f166609224249145d1e4a95a77))))
(br 105
(br 71 (k 6 10 0x51acd6b29c29566568b553ad69f1469ea4c9ed4c32d4e9b87e2b8c6206b31b22d90aa72750e2954117a7149cbc5294693937568456e6d94b44a9469347d4ec3) (br 67 (k 6 13 0x1d47f36417c89455865886ccbd6a4b48959832cbc2e4b4855192d8da9c5386d2241746d8695086cbca346e5a28d2f9d9b2b9) (br 83 (br 97 (br 138 (k 0 0 0x0) (br 81 (k 0 0 0x0) (k 5 15 0x2b4b9368be4494a13c664b4832f05c8fa5b1b11252cf4672ce27c4c4c65e0b8ce6b))) (k 5 9 0xcb1b22e50a658af2f25ea998c5996a19256cbd633b052ae65e4a9962e63651a4c6497317)) (k 5 9 0x1464a9625a8e622493145156194aad093ac49d3654ab3))))
(br 89
(br 97 (br 75 (k 6 10 0x1192a68e790f24b0f26f13260a025653d495013c84a934d449d261fc9319d1b9a91ba3a1c538cb2a51946e8e95) (k 7 15 0x65a8e4715f5bd4f58d834bc97d1c9e1e49547ce68f25e9d92f54ca0a2a9f2388988e8f1bace7f4dc8992644c1bce2ac9929a8567e9e53747860903454f29f3f99c3648964a3e126b51cc68a151e54a1c1c50a6084e91a41548a9404c13f85ca02411533d0b82765f191952b1524ecf49e2b249aa46d404c113249a149d4a899234a91b2429fd0ea7)) (k 5 8 0x28eab1569bcbc648a3529b2849729f226848412554aa709f264ab0f2935c8951be1297))
(br 101
(br 83 (k 7 13 0xa545586999ac49827cc497294896194d1aca599cbc61a663244eb0d1222ec31f4f628eacb0cad4b94a951861873113889d78ab30d3bc98c3219312f855b84c33d98f5ed6727c8b52845b849796b09264c9a693b5362b130e1498d38de979a12751fa3cfd3759d8630e2ea3) (br 75 (k 7 11 0xa30f251a4c81a7a5af062068ad1d4649aac4f4a3498a92f45c97a52a8c51a4d3e33248a2a80a8c9355cec5188ca4ee61be072f206c190622547170a5ae438aa4a53c889294935185495652b64892752ac3) (br 63 (k 5 11 0x4bc7725f3726ea38ee93ab622697cdc471dd2798a7e44ca38a8b9384f69f) (br 59 (k 3 4 0x45cab17a569569f) (br 55 (k 5 12 0xa302b62681947474f9560a3a3a7d866713e4595c449b228d8697cdd17) (k 7 14 0x2ac22d3f2718330c794bc9528d1f17035a2ca34f89f4991c225159393527e2e4f09d818b6519160bd458b951a251510a51a953e5702b0dc5b4f89f2ac55cbd3b938c3306a359d2f8b97c29586548c65592618651d1c9dccc570ad425123d9ac51c7c475131511642947011725e986b58ba753642f4ada38a54fd3117c7baf8ae8ea4d3e67))))))
(br 104
(k 5 10 0x6094e4f1f4b42952a4054697040c854b68e8f89c519bd2e870c14fc9d456068fa5a8f)
(br 86 (k 5 9 0x892748f24ca5122549bc8a94a24d1e7f0fe379268714d4d63e52a5a4997aa7) (br 83 (br 81 (k 5 11 0x4370e4e93b8fa7b3f17a96a76272329e8ca4f23e9697a6317349893276764d63e5ecad17) (br 67 (k 5 11 0x3268dcd57f23d2f11259e6b6b564368be44a2a6f14d455b28fb2493) (br 137 (k 5 10 0x2d2a6a2a35d4d6724ec9a3647a7c4308524d3e1ecd93199c4358298a2a4f) (br 53 (k 5 10 0x6565c92a03730744b582988f68ac6449a768fcac05647b06323da9a52a569529a98893478f73d) (br 138 (k 0 0 0x0) (k 6 15 0x4b1bc96d1c930c16c926c92d66494abfa364790d4f4a399252c65b23247b51e761b3194f65a071144fe5b23c731ec9925cab23eb2a5a6f0ae2792e379564cd650a1c28517baf93227aa52695)))))) (k 7 11 0x1468f0734fc9c47cdc64c5c2ba2e5f25a5e9b211c5f498a524cc94799c19c5ea3f274dd3e6f10305d1747c8a91c45f26d794c834f9fc5192a4c8e24fa1c518bd80a2a0de874bc54a54a34488ca5437a1c43cbdb2152871e48ea8d2697))))))))
(br 139
(br 79
(br 105 (k 5 10 0x2ecb52c45896b6b294c91b2a717661a54295763845f2457acb1c24d9356194aad) (br 97 (k 6 13 0x15149435aa34b12eada7e98a4b3d35eadd9d1311392acea892c9fa622f8874ba2b352ce59d464b6272320629d96236a76cb246cb2632d1f366ce44c3a4fd1529cbea5) (k 7 14 0x35ebba253f4c523246d08deb5992c129515206968628a9b2b90b944d2396b4498a4e8989109144a8c7526293b65155c86cae49d5496b2268911344cd523275155e845ae49d64851ae51314689a1c4bb84b39168aa9576cb039d4d4319696c4d7641a9c49d1365936ab)))
(br 71 (k 6 13 0x24e81a4657172bb26c7b28c6324e2e49fa4e875da9c32d2e4daac28e6a2591f32d92528a348ca54bd2ec32c6a591630d1d197314ba26db) (br 67 (k 7 14 0x40c830e68193529506cb2069b0ea0df5160c630df251d576a32ac28e5d8ff2d3650328f3f5c92f5e996d30d132e6a97b0c4d8de3fb6c9697a55996618a2a8d276d8c334cbe46d7f2ac89b2cdb37852956d94b4bd0be52b2cc3978bb2ac45592c314669b6d2d3f89faeccb36e3ea7) (br 63 (k 6 12 0x93ae4d126c6f12c631462952a5ca5ec3186ab0c944d3529565618c39691330d3f8fa9c2c52517c8fd9d2f5c98658d1330c5c9926f53b4c28a93a26d927f2d47d4edb) (br 59 (k 6 12 0x449566892a6d9966f1866997c51962a5cfc32cde559b661cbd1f0db58e4e8d9a632cde294c92ac64b0cdb978d330c61a8d2f52cb19f84fcc94d54697b0cd336e3ea7) (br 55 (k 6 14 0x2c4a35e8b128d15969b29fa5e8fae4405366891f36572bb085365724bc6b11f4da8d135da9cab0892edc246d1598a3a4754e89b2c5192edb) (k 7 12 0xa32c4db196558c6699866d8d126c589b7511b7259fa5c2595625ca3698938d389a9db6196559b661a5d4a32d932f14a979864d4a50c697b4d4e1863da5d964fc1f0c617a5c4b5d9b71f0c6939566998630c93b6e7e146db53830cdb6ca5a5ea9e5e1a69f8f6a72ecdb8f99c5192e81889c9ca346c559b697658db4d4c946c28e7e6da5e97618cb1625a99265a9da65f)))))))
(br 143
(br 75
(br 105 (k 5 8 0x28e52a0ac34ec28b2f5c9465899693135599869f) (br 93 (k 5 9 0x14a9ab0c8e9c284a4e1869329547d789532f3246527a088730d7a9f) (br 88 (k 0 0 0x0) (br 89 (k 5 13 0x97471746f4d49348c1fd5149c4ba399718d2710479414de49a469ab0c51c934d58651a9c9b) (br 83 (k 5 9 0x24c7b0cb46d27a394a1fb474d49351a5e24e0ac3) (k 6 15 0x25e8290eb91235c94a9512724e20d859724f4f34519495724e94a1fab95493b1f487424a549d5a28d7acb))))))
(br 71
(k 7 12 0x14639b0c3f4d99ba8ecb0754968e32e6e24b4721f3222661cdc8732d7a20692d1c874de82bb1512968ed30d32ecc3afaa21a6933ab06b58cb1a75117e8f27146338fe44d4727c52b0c618da52a4da615317d2528d13a3a1c378ba259929aad69f1929ab0d7621252a2659b4db6a7)
(br 67
(k 7 13 0x48ae4a3294c92f451f5e3246dcc94a1cca3a097abb0fe519470e64194689cbd76a7031b24a55d8cd881a7ed625aee8e2ec2f5766713764d7b5da7e7fa98a732c5da9f4b40e5e28e7649acc49cb3379019a87f262bb28d92498a0c6d2f32c448da59b2459dac89947354fb0c2cc21af6a73f8e6a59094c491405464fd4d29606db)
(br 63
(br 79 (br 109 (k 4 10 0x106a70e6bd93b56d7bc1b2689c9ca334d03) (br 101 (k 5 8 0x28c93cc4545134d4fc4ee6e33a4e53acc81c8c7b) (br 105 (k 4 8 0x2b4528e6b30a53258751d7b97a36a7) (k 6 15 0x14ad3a76a3ad615c9d3f12a89a0b1b4bc5c8ce9b8ee938c168aec5c95aa3089a0b1b61ac646c67939052c67e41a9c7b11b4a8c948e0a89a5e1dd3729cb5c9d76b3)))) (k 6 12 0x34c4bd922cd3f3791b5fccb44ca34be8e9a817d2ad4c6d4ac3098a55274fd131aca3619ec849a6518a3b0e4edb))
(br 59 (k 6 12 0xce2963668912bb28cad016d2a8289f1b25e7311264a6a498dea361a9c53828d2fb58969f25e6324d235dacc4fc7b4d947186a319d4e27d66d31311eda634c7393a06db) (br 55 (k 7 15 0x6595c4f09b44c89947775d873244a54c5a66d99c50577370b96d8675dd6b344b95d84aa7a89a0b1b14d8727017d254aa271b618988c69fb0cb351882946c369861c146b44ca35d86097744d666199651a964263646ece9bdbc51a2667978d328db6a7) (br 51 (k 7 15 0x1724fd9659a4c6492a1466cae4a72b4bd6588528c708ba52992d359a7c648c92f53f2f48c29a52a6259a9da63989f9f859b271942484b663310c3e9225318c7334d13938ad4de06db10512ca78e651e2644e4e9318c258c7772076b2ce62c371ce9682a9e89d4c44d66539a32f48d3ebb) (br 83 (br 93 (k 4 7 0x5f1ac7328c831466309e1ad3e418c72f) (k 6 15 0xa3926528a24699292a5513415871b13f13c4692236912c924d3561966a31964fa8e9d85beee9db3e27a4e5e518894fca551d35112a361b4c4267e20d2f69a4edb)) (k 7 10 0x2f6bb40c5ecfccb36cd306e279b61ed2f2cccb698cb4fd761063d8dd8713d3f51cdc344b3518e617ca31d6366994713d965705b6189318ccb59a766d8c320a6dacce62cd1b32da646ccb18d475dca5a7ab3dac68b0d7727)))))))))
(br 109
(br 159 (k 4 7 0x2e5312b49e96196c6498bf48cc1509) (k 7 15 0x6590d8330d1327696d1c6499659e3c618c659a1c5592611886c1966899152cc65c4c5ac7b32c3ec34ccfe1eccb459a75f0b599c7f25cb3b7861a149d2447f34ebe6f1865985aa4d832cc64c4b2ce96c344cce1586e1666727889966c59fc98e7d8f2d85c9625aa4d2d214cb459432b76b2cda69f131364b12e61a296324663a2545ecc6132f))
(br 93
(k 7 15 0x1bc23a5d44c6b37cbc0664ad9e5e31916a5196c94d41a7675465f6b0cb3186c92c9f9bcb3916a51b265b265e11db9aa32f10c6368d830d997b4d63b5a1c1928727cea60d6334d3350d2fa89174717305c673989551c43a18853662699aac9a9921bc97294c94d6ce2f44b51cc93a8d9516a2c3)
(br 105 (k 6 13 0x3648532c5a9624f8722c4ad5297264cbc3646ca6648ac4ad979926f05cc35094751997a4c456a2df9174727e4265e21a82a3a84cbd0f3b12f23d3f4891da28a5455b2c3) (br 88 (k 0 0 0x0) (br 89 (k 6 13 0x7f51d2f24c3656a429168727ca8a766483265efd1fc8cb65451fa1b8fe6ca773d2783fc146613c8f0de6494a7f276974a86714aa39fe262a48524d0ec3) (br 97 (br 75 (k 4 6 0x59d514ec3aa76a394a950753792705) (br 51 (k 5 10 0x304258d94b417379924991527c149789b1d416cabc98cd3e3196727c4c2a4c14f89e3f91e6b) (br 141 (k 5 7 0xa4a5a9527e870fe4f89f1318280d9c499965ea5a75) (k 7 15 0x973f0668984c4d8d67718c1bd2a43d8c5690e8c9fa808890ce128e91d20a2a24c6f828d6732763b8764153b9f849bd90c1b6623250d405054751360a2a4f0cb44a2a528f697837a246c93a8e9b515294439ece65b)))) (k 5 10 0xbe1f91e3fd7d4727f3b1925ea6618ca544d33558a54992f2f1311ed1589866a1a66529269f)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, false), (93, false), (107, false), (111, false), (109, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, true), (148, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 149 = 0 := hmem (149, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2.main
