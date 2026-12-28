import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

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
    ClosedState 115 238 (0x10000a0040000000000000000000000000000, 0x460081ffa8000000000000000000000000000) ∧
    ClosedState 115 238 (0x10a0040000000000000000000000000000, 0x540051ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 151
(br 105
(br 81
(k 7 13 0x151bdd3d6b4ed7323f574fc5296d55537bb95516f1fa691f98a7f4b252166972de3e85e4cbbad298a7e36459c7ca7c2d2e42d1f27e044354a4b91f4cd6653d1f4a69a9fa6339165628875dcd72de662cd3725cb78f89721caf2de16cd)
(br 91 (k 7 13 0x52d273346899250aec9994d859398f90b47eee336d27b0829659156d4d0b9bdb26b9dde3e15a932bcbd948b92c49527ca185a5c4593e4e4971a2cd3f91f4b4ad284af5882095a58a84e15d93aa50b185a5a999494b6524e85ca5d392863e47d514a49d2d97ab31768794b4e4bb31aa89fc9d2c63f31) (br 86 (k 7 15 0x849427097a628bd314c358d6c4dd2787a1ad92b6b0aaaa78bd4b53b6b88b4ed2e43e6f291395053b536da5b4c5c288f1bc9f1fc6725cd7aa89f35ece29b5bb08bb9af5b2b65ce157f277735856786866a769759c22d2e4fb5e9f0b0e25c9064ed8567ca5a9f8707e2c91b574b8af13e97338a0decabd6eee19ece1c2a0a6a7d144a2e14a5cb66f1f2aa33847d6d55939af33) (br 61 (k 6 12 0x4d465ad8aed91fc9d24c59c2c4bc7c66aee93ccc1266547d725098acb8b3316c2284c54491f43da299) (br 56 (k 5 11 0x384d917eb911f5293e2bdc2d114aa10a692daaa2572598fa4a98a50945535a299) (br 51 (k 6 10 0x5ea846dabc5c97ea525c6caa225e3f3105e8ed3720d424a897334c3295a223e8923ea5252975c8b92d58a99) (br 46 (k 6 12 0x25d5e4e926b925424cc34dd5e6ca3ed1049d54951f48fed44492e36e759120a84e15726291f4dda299) (br 41 (k 6 12 0x25eb62bb06d91fc9d1af331864faec4b9af0b0c34ba6f1f12735c938c56b8ee9220a975c850a5d1f4190f9b92a99) (k 7 14 0x194d11222957227d92335a250d842eeae2eeee2eccd6b98524c45966bf938c3294db4bd342cc9735e1699a5225d378fce42098a4a84bae4c5254ca25c8724e4bb22c290553692b935c9517a49b14ada6ea4a85124ccd94a46bc2d3712e23972b3a6e4ac7d0f68a641034d4488735e7e30caf52887598cd2ec5797a5c88b5fa6259c9c59aaec3a1c2857a3999a5db5c59cdd1e49)))))))))
(br 109
(br 147 (k 5 9 0x1552aac11dc60972aadb461d242ce66314b961d844ccb386afcb6ac299841accc35156186ab531) (br 155 (k 2 3 0xa32cd0f) (br 107 (k 6 11 0x94a5d3260a664ccb15052951b1422ca380a1f3525299b842b6e6d18866199330e1e41830d2f9320eae458a755e670b) (br 83 (br 203 (k 4 5 0xaf2b44c67ea322c5694733) (k 7 15 0xad4998642c85a5c371895ee9a70dbd31518a310c4b30d5e4585550d4ad46579174dc3d2c262a3a5f1c4595a2de892de7b13bbfacd4733155c38af9592b0674ac8980dcd4656885cacade3cfc28ee664d739f8c35cda3578a39991777)) (br 75 (k 7 12 0x56a8c83276508c651dcd532d48593a2c4a8a6abd80a52b32028595acd32e5cc895255b2f82cf2f935ccbf8bea354e1e5cd5356e962ccd1ae6a354eaec52524292b53ca59dd8a47b0c62a52a89c2385295691ebf) (k 7 13 0x56e4dc368ce147a8c2ccad99aa6af0e1568ad8f98a6726645afc2fe66458c34cd4b578b9926b3878a32ac4cd0b43d66af126bf30c83ab9331013f97f5743c59abc83db842d475752c8b1c262ccf4e4cca322c5791651d5c599470f20f2e77))))))
(br 107
(br 91
(k 6 11 0x54509406625298220c9354c630ad4990e47ded2b91aec1a24095aa5305173318324ccd0c627aec5da776f80a522952342666a306193c85335824a50b52a630f)
(br 133
(br 153 (k 4 6 0x60a9e39a7ca72f627b6ebb) (br 145 (k 4 8 0x14f5255bc7af6b3d5c9f) (br 69 (k 3 4 0xbb5bd0f1762baea93) (br 93 (k 4 8 0x2b6dec318fb7dccc1d9c49987932ce41d5d4b) (br 171 (k 4 9 0x9716c70c5b52d7364cc14bb0c83) (br 65 (k 3 5 0x4fd2dab23c73) (br 57 (k 3 5 0x10f2d455b3456b0cc1) (k 5 15 0xee4fa1e162619dcc127d2b498b635a5c5312e4fdbc7b2ac63))))))))
(br 112 (k 6 12 0x21227ec1c35096c8bb4fd0994aa2a30bb39a1e2ed4b55d1629d4c8348c28c832ac7310a6c8b6bb86a7333) (k 7 15 0x10525a87ac445a669f13287a0abd2a228c2b52c8b43d3f80856a5d3fad851c05761769cc066629b4f56c8094287d8480a1f55345311ccd487a6656cad4ce6a4717a4f86b24cad2ec5da8c80cfc2ed3980ccc53aa266c3e6a6305be0284aae994b84a61a995d84b986559129987880a6625d3e991b3291294ccb55467e3d91291ac5462c50f2ed82c5))))
(br 97
(br 98 (br 91 (k 5 11 0xbf49a5c93d6d2d2971f12eaf1dcad9ec3b95f2321eb3) (br 86 (k 3 4 0x264d12c4a7) (br 81 (k 6 11 0x296b7b0e5deae8790dc98b9c2a5c2fd4f4baae648ee53d343baae65d2e2e72b1dd4f3f2ae5da6f23) (br 83 (k 3 6 0x256970bc7b2cc77) (k 5 15 0x2ec75ab95164d7b54d2b1d6969f9378799a9749c5e99c2d5b29697a8fa7c17ccd4b8fe77))))) (br 108 (k 6 12 0x1271dca890f93a6a970ab4c8975299c710ee7b2142951abe8fa86b043b9014c6a210d4ca244c9de4e4c66aa712b2261621e9759d3729e6a345616dd4993ae493aae33a1e4b946bf) (k 7 14 0x2169396e42d272dd67012170d25455ab449cad2de02bf17d82a1e16e57c150d5d8ab92697097abdbd4b2ed0f24e29b05a8a6aaf8089f2dc5b932931dc4c956af8589392e9b8bb43d6f651dc5ba6e85aa2af2164e89fc2e9b499484df6e4bd5c5ba6ebb52e3ed117630453946ab265718588524ea897e6896eaf94a3ec9)))
(br 91 (k 7 14 0x8791693a930118284973331334996287b44988be53962c9162e112ea58b33366628d9354cb32ae1e938cec51056897a6294e509056494f4ac428630a5054995ed11a25e85f62a845898a5e9c266ab646424af28417d26298c6a9906d124651b84569096292acd4b857b148f1594ca5282b4495a9d82142c92b486a128fb45019894abb) (br 89 (k 7 14 0xd1384c924eaba1e2d95e2b92ec10af6299aad2ae4ba8c2250d2b4b94bace9ba4e5381d52eb3a4e9b90eb1142bd26e42a4e53a959a2b4a327c9924cbd6289949d6715d3721c8f2162355ab123e56b85a211e42933271054c91e51a9d3713242a4e47a1d92bb) (br 87 (k 7 14 0x4cd232e48f29cbd384708fe85b442e5c248e4e8591ac91c25e90b23592853145fc8f29d573466691926c110b4cdb248d33708e13157aad08b99a4649aa62f645ccca5a675348c9360845a4699b84a5568709dc6729d46bf) (br 85 (k 7 14 0x609224eccc99a2c930ee438d9314c9939cd0f28c20cfe5f87f214ad2465692699afc4fa7e8f0675f91eb3b1e17938246b9cfc4f22d1e6721abfab95721641aae93ab48f439934fd7311f5724c47c9d2e0c123c66e3a4f3310c4c98d8320d4e21c8f35611aaea364c7320e6ebb) (br 83 (k 6 14 0x24c8b18ca592ecbd4c38551608861ba4e2d8c1314c933ccc64a8c5bcadcb8e12fccd31462b25933990b6cc3847f69cc542d82568cd5313e7098a5f95a63998c9418d94b47099abd18a85b2546bb) (br 81 (k 6 14 0x13f16f6df26b9b4ea792ba5a7e5ed3faba5c384933393f670c5326ae314832b6ce870c5bdb26a5cdc5d8c52f4932948b326ae4d4a538470a1f673b85eb14cd2945db852ebf) (br 93 (k 7 14 0x1236494a67247274dc6897252a1c18b2314c739390e9ba7c435625298a709b248c8324da29717a708a124c389c29f22d3f938e142d0e52e6e1c2832f52e8f26e4392e58893a949723db247d0d12e47b65c223c975e8d95f8e1688972f58aad0fe4989323eae0c5345974fccc4fe0d2324c49a3c45afe4e2fd4f24c4314f2fe46630c649d4d2e27c4593e6310d9352cbd9ce6ec1) (k 5 8 0x2aeb3a1f530434b8e645c8c15b271dc87458871dce73318a4599a2c4a56086cc9d573451e93))))))))))))
(br 156
(br 91
(br 107 (k 7 12 0x3b93e831ac4de029ea52999374f43bcceaea30b0a633b1c3499993342d37aba2c49ac6419154a54629f3b524a199d2c809a242cb2a165884e27aa733ab94d2b49d508e1a4aeca6a168aa9e98850a96668ba6ed3) (br 105 (br 89 (k 6 12 0x20258d015893a94cec1de770b0a159549c2ccca4cdc1fccd31ca3274972b531c287f2c49d2b53119a6f1f) (br 82 (k 6 12 0x344b907e46ab63e7f1851f4213f947334f48fca43493d5095e51ac49d942589730b03b42d4270aec9d) (k 7 15 0xb8c7d3b42c4d602858ad2763e8293b49d3747d2e24d0b47c8fa5c3247c9d15e9713d6c344972e4bfad90c19b0123c954f50d524a12feb6511a25f8cd276b65f0978f84bc7c4e638d19a8992d4d1384c9218e132450a5ca225cbf4d13b5363e808c99ecc41022f92eb16e4569a2b390ca7acf4b4d6762bd3b8b94f85941595499b8d12fcb92b63f15))) (br 95 (k 6 10 0xcd5252691953a5a2c344c14588bacccc8093a5c975525a270a5c2668156505809729e91f4f52908b204ee5c942a7649c2a3) (br 97 (k 6 15 0xc752ca322a85a7a42eca85056e179358c3b63931076b1a16c72da960843b42d764b8b951c7c47d0b18eca2e4c9a6a0b490aba3ea4b45763f8d12e52e51a4c1f47b24c9f20c970a4c968946af) (br 99 (k 7 14 0x172509565dcccaba92a7a7695ac699acca4c8c3b8b1275662cd2a2750d5c936210971ed064a4b12ee4647d4f58d3d4a4b14052349d663b13345d238aa52594af809775912e4e8c13589f808b9285625da8ca5a6657b1e56e76a49614f5490b391a975bab8d7c8cb3938526aeb358e3f0b) (k 6 14 0x246384a12bd4947c764a4e1e093d43442aca16d128c608b084a609b48d508fa182a1868af47da253b2458a020b14c8b124a4c70abd4947da23254ecd))))))
(br 96
(br 112
(k 6 13 0x42cb156a276d00e9a4a523e81568ba468b166d5447eaa7d524366ca9d91335edaa6cc42c57e2b5491747d5399a5796695)
(br 133
(k 7 15 0x12716c6752ca32bc9f25ca714d4a51a23586234beab529226ada934d2930d529022830d4c96d12a53c359258b1c0c386b24b163acc32497ab8ce2e50d5264e224b92b58edb15e2c4cd3243383eaf9393e3249f2b89fcb9274b94ebb14916b4d21b4152ab2535414c93b94962d7)
(br 147
(br 109 (k 4 7 0x1b261d35291422855a66c7c959b294c1517) (br 99 (k 4 7 0x99a9b0d4a51721b010bfa6adb1f) (br 97 (k 4 7 0xa4df44d91b671d486b4486b2480a3ecd) (k 6 15 0x57aad2324c86ac4b18e62caaddfd5f67d6323d5799a46bb2028f962cd14ad10bf998c6c9b0691b24b3))))
(br 77
(br 182 (k 5 12 0x535712c61aaca82d95e565102b8932ac96217f0d64c5464a8258a764cc7c294d255932ac96301) (br 196 (k 4 7 0xa4a634d6747d5f49994f526bf0d) (k 7 15 0x5954957caab2268a62a4931526f74d14559e9b9d14a559927d12e6b9a2599766198ead129535b24cd3f44eae9da930d094dee9ace8c327e1bc11921557d5691adeb3a2dec724cd759d172ce8bdee9a5261bb314d6753b5262a29a3eafb15b2882a94992c60294a3fa50c95d966688b124c9927dae638535b21d24d6547d8797)))
(br 56 (k 5 7 0x18f4d204b15044a5864991a234a5505296d8ad235635f) (br 49 (k 5 10 0xbb325372cac750463864aeca72acb3166c7166db2aea48ea66b0cff5f) (br 42 (k 4 9 0xaba7ec336c2ae33abca345c975f9868d) (br 175 (br 35 (k 4 8 0xaf2ccdb30cc716253992598af31d866b9b67f) (k 7 14 0x5347d2b50d1315269a3e99abe9334ae1b892e24cab264a8258a1a2c6036d14d5b5762cc431cc8b63e945f8bf649a25993745db66187f56c6c8fe44a473347d292c58e8d1663b9571dd175f8b1638c3324d12cc45b1c61a92d7166db3f8745b5491d4b1638a4a3ec32cd330f6298b3b5b1c61b5cdb3f8ac1b6da668d730e1a0ee8bafcdb30c4cd5786b1d1a39)) (k 5 14 0x61944751b5b2349034d48c99564b10d92ecb186b2541)))))))))
(br 86
(br 97
(k 6 11 0x14666c053d454d10d119b52b38a32499a930d35885fac5264c972690b124afab399a68a14589725a4b6ac4b9248b12cefa14ad3b38c76899b1f0925a4b54099a4c9a2af)
(br 109
(k 7 14 0x1c258a2a4494a69ae49735c5c9b226446b645cac5164c4a524858da53fbe82951a288ca94a82d91a69391ab19d846a24448e280962a525d42c70c75096223f5b4554d9a8c719c7745c976994d4c64e116be9ed312949770afc2c49714258c9d3769acc1330b47c9d9e90b34d624157242d1f23f3d70a02cd)
(br 99
(br 85 (k 6 13 0x8d051a6ae2aca829a93d586524c562d908d26db299033125b236676d140435d7f858b1224b3469570fc673f936a1) (br 79 (k 5 9 0x1b2349655095e8f94c8fa1652d33699366715e8fa767b1b258972a3) (br 76 (k 4 7 0x364af47cd31e482a82a12b26b8d266972b1) (k 7 15 0x509a2510891dd426c97269038d95535097371143412169a8458fca329ebe0fd5728e7623ed34d5278bac46c91f4ed7f216a358ca4346823c8a31449acec9dca517589ec9d8b15095f050af5097247c8528562811b242d41509292ae8fc2d27086899fd6287112bca62b09131c5422547f6895920b312264d589506dabea1a51a95628d))))
(br 107 (br 108 (k 5 9 0x25c988a128d4a555417090b55aec1e852c890b4568232ae470932b51c2bf) (br 80 (k 5 10 0x26aa0aecd12fc4d62a8ba7a85ac5052644daac9f) (k 6 15 0xa9a664c6469fa260c2228ba82ae481344b133489b2a4c2e4cd55d26691a270a145593e42c9b172d32fd624c9c2215a33b))) (br 95 (k 6 9 0x11615d2eb1105809629f11a2355634c9749d234c562d9097498975892327731535b2e11015297229dc2cd) (br 89 (k 5 9 0x2695ee11322edc25089d91650a5c50a7d6211f5711d2752b4c415622c5a6126bb70956cd) (k 7 15 0x2164ba843f91e4ba4e85ac44ba469883496294a344b91b4124e8594457a854ad90338de4794f5f24699cd46349d0b6c8d950aac42a3e11aa548d3111f45a5db2e11322547f5889728556d107723ccd3d8cd4b8a11674dcfe378a13852ebb3444994142e3e505b247ae54a2ec931b245d4228c4f8f88f9eca34991f13a5c4991f24d2e6f039b352e775887b4a493a2e9ba62b52253ed3)))))))
(br 71
(k 7 15 0xb129c9f3844490b8aa46c911a389c2cd26e3b94e338e65f64e2e52e5793d66b0c4ba0a61acc2e4b3248b325cea2e51666942d30cd29c93579a68096212ea734d8634d7259b6c2d4b122db250b5c539b6618c36b853aecc322e3392ebf4684b992c32bcb3192bf186db35d363644989347d86b9324a1698db334b13646da866a1865dd5c8729e164f52942dc2a3)
(br 66
(br 81 (k 6 11 0xdb30cd70bf36d4286a028d17250917565929b0ab27d8e539b26d98664c2c36cd7366aa2c4d736e03350bf5ca62e1) (br 107 (k 4 8 0x30c5c98658a830b2033526ce1) (br 109 (k 4 9 0x16289334c916466986b916264972a1404b3) (k 6 15 0x19a44926b125466ae4e1176c91769b0a15da7c5c92eab1b270a9c469c24d89b649052058eaf0b163992b309724cbb27cb32bda24a8b32ac7727d363654e324672aca725d72c3))))
(br 61
(br 81 (br 112 (k 2 2 0x1f4b9) (br 133 (k 4 7 0x955c95653b1cb3166d3) (k 7 15 0x45cc32ccd726e8b8b6972acb24a56385a92ed947d866b853a7ac92957e9b19249a025a94a0bf5392ed91b29b6199a598c930db6324ab294cd264b163a3465d6b10e7e89850e5e6e405299d937d5a964ddab52cd65352957d414ee3e4ed1f498c719c771015997f574de66d323eb094335))) (k 6 13 0xc7294b509d234b926da6af0c641aa6a713653aac4158eb319a638c7539615c966db07f8f9b2498be338ee24ed95247724d4e578d12e52e66b0c699161dd8ed7))
(br 56
(br 81 (k 6 14 0x2cc5da6c5f93e31db6619496b90566ae435ccd5ca1a9e92a991b66996a66c041a455515125c92e5253d91a2a6d96298b645f97666b84235a65d89d6b8b52e4b36d97ea1) (k 7 15 0x234689431f24cd94ec639c26c8af6694e5989d335a6335b6284d956d236b8c72ccd3136db35c2e3449b2bca72cca6b4c59b6cd715dfc639c26c99a5395e599171f501698b92cdb62cf1f524cd618cd2cc6c93ec736c4a5a24d972c329dac3455315e5996a5cb0cdba68a12e45796252b466a8288ad55792850da08cd364d736dc3571a67094a668bb505055094e5c96a2958e295ae6d8af2e58667))
(br 51
(k 7 15 0x48db29f2d4b9294e1142285616ca3ec9142689c25cb34a993e46a6a3648129e16c71426694a4b98e5a972d32025cb6c285766d9c2689566696a5cb5c26d0d1f425d4a4f956d16c8d2499722e505a48448fad157b0c35db24a844a1a3ca6c952fd4a29d326682350b30d1232a6c5d95669a54a09862251abf648a0b4c1b49d4354a649329b07d6c926c327d727082358ec90c946a6abf34cd724d42a3)
(br 46
(k 7 14 0x5a9664bc7cd90d1a691a2e53a668d95248d86dfc689ae5c8b94e852ab270b44b94069a162c7324d936cd786869b44d7668858d270d367b570a4d569a454fad693a1c3671b3931c2491714a54aa29c2759e853b653b8690d2e59b6b0c3504b1364b91925895463af898a1a589b35f4690125493364d719a2c4aad2ae5a603a2aae49b1925da9e16534cd9a9c2a3)
(br 41
(br 81 (k 7 14 0x30c6b9b64ca82589862c4c3afa6c6d887afa345095e3654f55c80a533b2d69d90f2e27eabe5d4b35850c5c80a533bc194f57c772035713f3735e662cca0a84bf8fb4c172d92851f2cd8e166c73793e2e4b32852e3b8b336d0f0b0b94eafaa691a669123e8b136d1f585433510b5c92ae1) (br 181 (k 5 11 0x4b93ec995e39aa6bb2cc9e99ad30af688c727d365cb0c669865c966db) (br 191 (k 5 8 0xbb1a6af2ac69a1a64acc318b92ce1669936c70da8a93659b6c4992eb4a46d7) (br 211 (k 5 8 0x1a621da26bb64931671f166559af3b10b638c7598a52cda6344b9619b62834d48daf57) (k 7 15 0x3348d10b5d9c2649625a9a626d866d9aed90db6ca4c688db30d671f166559af3b05725d7634d5e5596625cb31dcaf618975b53d534a0c345c962cd1a25ca758e30cb92cdb624cb12ed6f4ccd94f5af57)))))
(br 81 (br 112 (k 3 3 0x2544e8fab9) (br 154 (k 5 10 0x1365fa757d23430d734d2fabcac2893347d0cd58a3e6dac2a1) (br 133 (k 5 10 0x619b6972bc9f1dc699b25da1c4b85cacc9b43e1c648db2c5425849b5c966c71b65a99261976a7) (br 105 (k 5 10 0x202b31f459a541dc9b22562d709d58acaa0ae45cafc5953d2350d56562a6a822bcb92cd92a1) (k 7 15 0x172db2c2d70b56bb0cb68fa80891a2a44b1cbb5092a324db598a533445d92a14057e8d0d952a0a5659217ec9264db46a8232499224afc34b94058635d62235411925ca02c3e08c759cd745c7d40766324649326da35411729fb0cb1d288bb24bf35cb130f2e29245d12c926464a84b1407122fc25c776cb0cdb35ef69b))))) (br 171 (k 7 14 0x294b52e463a6c2849b63aacaf1724db4c5cb6c36d2e2aacc6c95ec30b16c8ee61b5c284935d84eb1c975595e5983b95ed12549b2e5862e49b2cda6284b32e5b61369328458b65ae1712e3b95e558d3325661dc976d8952e49b61889186d1254b926d8e1265914d85a8261e44db6b80c30cd3469532028da68d934cd73e8c931c63992b336cd78688925469ae4d766861d350b54cb13867a3f) (k 7 15 0xd72347d23ecd0c749ca735e1646c34246d91a54947d762ed5626d8354d13578c73841f8aa82b253b598cd2e4b36d96d5353d274cd6981f99aa59764bc7c59abc6892a59d4ed9618619b68d154599b6631875f18e6d9869b06f27d8e3b94e4bb2666c2ce115e42e926c95b9db4c061b2a4a3ebb2ac4db06a9a26af11f2bd8e709929dacc5c966db23e3ba926c936c31b2404b39db4c2f6b)))))))))))))
(br 96
(br 166
(br 97
(br 100 (k 4 7 0x93d256d58545167311670d) (k 7 15 0xad087d045262a94cfd2b4c4ff5f0d63f926539764ad5f80886b12a4cfd418a9152ee3e40515b6a6c5161a80905206624a4bd0e901434562ec989fc8e2a92d2f4c64a4e2344b34a51b512dea4b06ad8b929ea22b4b95263e8a94994c9c43468aaf4953e7e2f493d2656a5a8a5255b5b4a71c4b92b4a4c368224695c0495d265b0b086d052b51531689ae22ad1404a76696ab7))
(br 109
(br 147 (k 7 13 0x314a11264595e5f98f7f15fd9af69deec98aaaa4ab75713e458ab3f83fa7cab25cbf4985f1c59117e50b1285d6ce7930bf99e8cab8bfa929f498c78311250a0a56849c7e624bacc31966b593b506af63) (br 139 (k 4 9 0x80972aaa273f4b53b2de4bcc541) (k 7 14 0x15e37a6cc52cc42a2a7f2fc31602adaa24ed2b4fdb229e89a933f4ad4185856cfd418a95b44d8794a5c479365f8af22ca32ac971fc3fae4c52feae670cd99a1ea5a8a9da62326caa09334acabc7d13bb93b44d2b4b9dc1fc3fdb53615a38b64894551a202892fcb9a885ea850d224b92b61611386a645d1d44d2b4a29228d1323aca58ac72a24a5364a58a4cd29708a4ccd454a52d4ae16d7)))
(br 107
(k 7 12 0xf65191e9908f85936a8ca44dc145d98e518932eca720333455294d849c3d332b74b25315334abaee16a508ad24b952ab2405328292d94adc1b2a7b29134c6a2ada5243e161467322685d2e66252a51b2992dd76e110f4555f5456d4d84d6456d524ad859c22856ebd)
(br 99
(br 94 (k 4 6 0x4c5554da2498a0232adaa111285a4ead) (k 7 15 0x2acea58503292c2558ab93881a8abf0506c98a44a6cce112c52b54613648ca35091256b65154a489adaa485ac555a345ad363d94618a4f1e44494e82c34629752d18aa355a64149266028a9b36d4d8b692a86a6d2b1b2d11b253972ad28e16142d91fd1a4cd8348e4ea52528aa023a83ba5a99204579228d62adc53927a491224e8929cd998aaa2e91512a2eb65292de1ac9))
(br 91
(k 5 7 0xd1384c929c2959a94c044a51a40b148691a2bd8a6690d649c2bb)
(br 89
(k 5 9 0x9489749b84ab32417a977093e64ace4c5052b64e27d4ebb)
(br 87
(br 93 (br 181 (k 3 5 0x27f535cd8322f23) (k 5 15 0x9f895ccd6748d3f93aee6725ca70ac2ff3358e4e5345c93a2e53a3c56c717094a5e99357)) (k 5 10 0x99c9c25d263648922ca324d1a55b84a514944aaa98a1ac9))
(br 85 (k 6 13 0x3653b5248f999272755c53a4e8b43ca327eada562e4c525cbfab89f2fece13f331cc9315a68c8e4e315278b8d3ccd1353aecb5) (br 83 (k 6 13 0x1cd7f99b85051d466a4e4db24a507b25d2743dc252a4c52c97335c2a32d6a98ce21611b26dd99da79991e21845ea6673995389946bb) (br 81 (k 5 7 0x18a971c2649fc9f13f6745c4f94a325362ecd970887a6689b858abf) (br 79 (br 93 (k 5 15 0x49a179360d5348d13b3b4e9999c5c98a4dc5c56d4b99ac691c9c27f6749e476b09348e4e8f) (k 3 4 0x2270f49c22e4f33)) (k 6 11 0x13f33a4e8b92324d2ed90ad2b8a52b52e93b84bd3242652770917255928f06725c931265d902ad2e49898ab5295c222e9b29592bf))))))))))))
(br 181
(br 171 (br 95 (k 4 7 0x2ed4b52545504a0a97270d6b7ab73b) (br 99 (k 6 11 0x8fe4d9b28db72929da8315262a2a829ddbc4b93bc9a146ca0285a3f6325a98a774b28aa5a76b1a8327) (k 7 15 0x12752c5b43c972a6c1ae617a588d69791986142974d8c938468c8c4315ac347aec1fcce30cc92ba2e3852e3b98aa31624dc70a3d2745d76ab22e23e4624e85b458651abc264572c4c95dacc68868b352d61a76b710b5195126ce142d5e23ecd2149fc54fe9394944d3756d2edb))) (br 97 (k 5 9 0x11526ea2c05311316ca5aa4c3480a6286accaca52d1112b4a52ad2528295ab9) (br 95 (k 4 7 0x19351276b6a6d5f252c52dca5ac727) (k 7 15 0x162649ecab58c4fe4e53ac6bb2c7a3157931725094e6499a244b16295652c734555ea310b49cbbb18a3c18bbb998c4dd7642cc5539493d89faec7b57d4c85c4c6898a262b163acc22ac7324cd51ae62ec7ba98b159adc89913dbaa6cbb0e4feee44e2e26cc557e6e2ce4edb))))
(br 186
(k 7 12 0x32482992414a55f5a29898a8d1624a54aa288d49e0aad0a8a16d94a549808c95082c536d91e50b49d5abd1a96f59594ae2b2a0aa2a630d15323f3b82db4aaa928095549d154143857289eb4aadf55a26c6535cb2afa59c04555b23cad2ad202a15e89daa705384414ad8ad66da15342d2e42a4e5f5715db85651324fd336c972b4c142edb28ab261b57)
(br 191
(br 171
(br 99 (k 5 11 0x2831f56d4b42c42da351ab73b58cb3263131055569628285b79415262b331419996727) (br 107 (k 5 11 0x162c5126e126cb70db49a8c8aa2c53d45504e131646a5a26bb10da9ccc99a1f0b) (k 7 15 0xa49629b17256b84d111f70b144d962669562e489ab5c2649a28f0932caa895cb2aed5b4cdc2116d94ccc55894a26d2745d92bf06726ea64592349d1f4dc5344ca9ccd76af15a93a6e22693ab291b84b14b85895c975facc589922b286acab6a0ad15dadc28c4d9c285abc57accae42c52d1e9b2acc5338b32964e8b88999c5745d7e1c24dced4b5154949d410a32cd5344cae35cdd2edb)))
(br 107 (k 4 7 0x1294149da6e456669b176b710d94b1496a770b) (br 109 (k 5 10 0x4d98a85b1c54e664ba56a2e1d7713b99b0659ac7272c6a5a4e6293e52d271ad2f3726f17) (br 95 (k 4 8 0x234752dc1558a6cac468a94cd21ac927705) (br 91 (k 3 3 0xcd31462962c7) (br 89 (k 3 3 0xd131458992c7) (k 7 15 0x434892e4d1314a313693a2e8f1366898a970755290246ab2829322857a42d0d649622c58ac713e4cd630f6509cca3639926698a49a9c58a1644d332672763aac4d99268a1662899dbc62a16a9a62add2d1505399c9d8eaf)))))))
(br 196
(br 171 (br 160 (k 4 7 0x5f52d185516b6a7c347125abea2b49) (br 164 (k 5 10 0x28ab6b8496a1680a2b59043d7eb9b85239690d406628ad4d5f) (k 7 15 0x4050f56d1347d172cb51564b6a1b4f105b0ab28aced272c293d2c2b6da4a8e16294f2273b8690548d6580cb486915ac91f454f2434bd4b5122f5933115f385276caa216564c354f85a3e326625658b45))) (br 91 (k 4 6 0x17a9920a5e9e54918b29162c9) (br 81 (k 5 9 0x436be30ef69b0c7b6a348299294d44639426499a599766dc2cb2a52c5) (br 71 (k 5 9 0x4a4af9fd6d12e525ae8ba6c4bb0e44d018ba34515af0b0bb14d7161ac6999665157f27) (br 61 (k 6 10 0x56466b2f6529496a629da8aa8c149da26adaa2a4ca442e1a50b2447d3b8290d4152d94993cf0ad2fca193a164a58ba7) (k 7 14 0x25264c2c8d17f273145d8db2fe6621b062eea649a264fd294b5316192735c93a1662d6cb69c464e443667e96a7699c0494a7713298d70fec72fcdb3146b8c32eeb61865dd6c7638b22265298095f4ee26530b8db2fcd754cbb44c98b0c35c71b68bf2ccc3808b32fcbbad9294ee26531593f53d314a53b1766bccc53966689429921631c7745d2729b6c58b147f93))))))
(br 201
(br 171 (br 100 (k 4 9 0x5542dd7b310d92258e589665b97e2dd770d) (br 172 (k 5 7 0x16d27eb3a8b0122a5ea5b3110b3165aa2c4c99a0337) (br 92 (k 5 11 0x15527655a2ea51d4bea5a990b4c350b47ecabeada4dd6d4c65aaab84cea1abeada5b8b79699b05) (br 108 (k 6 10 0x5f52d06986afab1264286da8696d5465b0512e5698a4cd3b5f956514c5555316b87156d136db8431e022ad1225ca32ac7731cd756af541) (k 7 15 0x1653450d5554104ee1aaaac6f225b79828a15e9797084def30d6b682105bcc35ad4b4bddcb525a555594bcd0732792fa8291a5e95510db4cc5c2595052f732d4a246696d5852d5560a5e895709550eb914de82556d299))))) (k 7 12 0x27656b6569093af5b22f532529737125aaaa2a2dd6d5ed642c5b244ab25c8b896240b64b952d944fd1f4dd3b4d8accfd1f4ed37af840962d95a6a226ec322adb2fe4e564b95bc14999519697d43477364bd4b67e31cdb9d92d315159bca414ea1226ca82aaa364bb42d534a45bcee1ac9))
(br 206
(br 171 (k 7 13 0xd95a4aaadaa2af4588b134b322c512b497365262aaa92c9096d253715196cc565516a643555514a2a4f0b9192d8b93342e76e12a299961858e142cc9b29134dd01a2d6447d3345536325a55ed6e515334dd3b938d947dc305) (k 7 11 0x999b65fc9c64c2cc52b2b290b49d51948a1648b1a772726e0a7b192b2a5254d71566daa88d785971595172fe4e22e5fc9c94c2f4e8f1926f5516a59525ab2a2a56ae65242eb282a8c4355b45652b290d4c562276992be0a5e992b7))
(br 211
(k 7 14 0x13b3469dae69993746d7c8fa2a99adc9fa9260d6345533ac90d2f6528b93f9dc9c95a5aad92959692a7864d968a28ac79dc2c526ca34b2d4550d94b142b62ab799a5d96547c2cd765f98f5f27691abea0e5c4debf7b46891ab3454cc599b7374ed492fa5f693419384997b1547c68aecac97b012c56e1655f8bb6b9b6d94cca0c7dc2564b1163712b258d945261a56a5b416293b5a52d25b4923ea4d061757)
(br 216
(br 171 (br 164 (k 1 1 0x159) (k 7 15 0x70db50d2f482cb43352d434958297a70a82990bd2a23497ae14c6f2896a4586768aa4e435159fa6e22b3f53d37aa9555454f13d374eda5968b2b8662a0b6496842d76d490b2d709321750d3652d828cd5f52d18b0da0ae4509a998b24b0a6e4b66359)) (k 7 15 0x24f734acc344d5358c9bccc82866d7cfe1666dcdd8725d174693f1ae8baed334da1658c934ccb32fe4e8f292a2949516ee3377a53d374ed53d7ab68aa62b718ab6af62da86cfc86f2c868f49da5c86ebd774c6de10d9fa92d7aee98dbd7b27673d289fb64d7315765653b66886cfd1f4cd314de2aa3))
(br 221
(br 171 (br 94 (k 6 11 0x1132b3375b4d70aab651589ab49badaa112d5556db4ab24c89392e3b9ae6198e9b22aad6cc0444831e5a895155fbe901ac94349) (br 190 (k 6 13 0x26ea0aed9724d832776f59456acab116986a27330a596a4e9da82b2a8b0b14a6d96eb891a4c962a4ab3012b315) (k 7 14 0x2e54544c2ecaca360a665592e6ca649c22eee23e8e14155b6d2b2a8ac2b8a0ad6ada708b9326ca5a4c9526aa47d01a2b34b48a8cc485db55516d6e6a749708d92e4895a4b6b86ca524a4ac299262a4b86b226d1f2dd513860a34b49a0cb442c6c9124ca6eccac4a5b889bdc5920bb3caab79665692d2e1234b12d2c9b28456aab92aba31c48ae4537526825e4b92ee9fb64c95a60b0d))) (br 91 (k 4 8 0x32559525455dd6945531) (br 61 (k 6 13 0x45d271715291a4348d4c93e58992c72ac2c4c963acc469365deda2ce4e4a58abf1364a58a85b5c469ab4db2e4deda58e4ec3) (br 51 (k 5 10 0x4f9869b13745d766d97e8d1fd0b17352d869997f2713631cbf4692b6193e8598aa3) (k 7 13 0x10d21ecba669b26e8b92e8d11b6d2535142c58d865fc9c2e586599b66ba64594b130d364f91a26e8db68c94a6a259529628c725e16a30bb3f8c32ed3646a162629bac6c34ccbf938c35dc2ed36a8ac49ba34c51156392f0b518fc8b92e25cd74d917238aa3185ee6ebb2cc7736cbf45d1a859632fe4e13e7f11f61a6c8d252c542d4653)))))
(br 171
(br 94
(k 6 12 0x595b2aca9264a6c4d8b0df559a4a245b93b55515113055641f5b244d95370118636cbb8096eb323e85a2a80a92a121625ca31dc939c2af2acc735db23c915acad2ad)
(br 102 (k 6 13 0x11b41414e1324a52c42933347dc252992bf16255acc5050568992314c95fadc40542569722cd8adb149589328294ad7141525596895ac3) (br 150 (br 165 (k 5 9 0x5b4e16a49da2ea9a82d952559216a0a2f772b331) (br 93 (br 98 (k 2 3 0x8d59541) (k 5 15 0x44adac29418695aaa85a56662b2a6e8bb84b730c70a0ad7)) (k 7 11 0x11f43ccbb5aaaa26a323e89a1fab22c8ba3e36cd74592347ef648d7320285a3f7b1239da92a090c80a3e5b0b7639b66ba2f4a47d0b18a70a3e85a92a0d8ca0a937bdba5c70a82d4941a4961ac9496a5055674a85))) (br 134 (br 130 (k 4 7 0x2ec99224a0ae49dac29fb64c928369) (k 6 15 0xbb5a4655b2be912a4ac4990d74badea594693956579665b93b315335f8a9df57142d655db845f8e12665da9572454b14c937b4a9341022536c75191e5595e5996e2cd7649d152ed7ec9)) (k 6 10 0xc9384709924060a596aa5268a324e13edb4588d264ab2365598289570949584a134501be8ac9936dd6a34555455a6b64ed0f5ca26594b938569564acad305b6941556faad)))))
(k 7 13 0xa59764ba6c9bb0e8b92e8d6959711b6d0b994d450b21694a2e5fc9c2c4bb1767faf89bd7d1a115aca769b1c44c9928db690532529a88a5a2ac7324cd2ccbb12edb8588ad656514b2ecab234b196a2a86ca58aa3115acaca528995a5592e60a4352d948d73357a28592b7))))))))))))
(br 91
(br 176
(br 171 (br 100 (k 4 6 0x13d5898ab32ec26d7731) (br 132 (k 3 4 0x2636556505) (br 164 (k 0 0 0x0) (br 92 (k 5 15 0x1155699a96cd45d1d499295955f44d616a9af45897a9a977ccd9498d6458a2b05) (br 76 (k 5 15 0x34e6ab36141776d245453346d9ad6ca526b153225096b695e48aad2bd22aa7a5aa5a6e9dc1559) (k 4 6 0xb14150134459a628ad643466b69)))))) (br 100 (k 3 4 0x66a9c2bd86c50bebb) (k 7 15 0x16d5245258a30cd34c9ae31cd75e859b1d4a525694259b0113380a2a22a52c2d6554c7b6997e61901455ae2659a2f4d730d8ab915a8a9265a97242c935e94e34d765f8bb455ae172bd2648d62a845654946972424b99493d23e9da5c94c5449acd3219ac2adf0b2525cc5501529014560ad1)))
(br 181
(br 166 (k 7 14 0x14991905b1ae6a9b44e114968a0284b3495a4e2554991a2ac903b9ecb7a6cbb91ae618c95a46bba988ad947b27d415dc809155ed4d062164bae4a13154642c9d2570131566c714f43d4b4ad315650a4c53d4ac77a48a4a62c9292d12e5018f84192ed1314c957a5ac324e87927538cd34602bf21e615592fe4e8ba76d3) (br 95 (k 3 4 0x2c4adb15011471f) (br 105 (k 3 4 0x13d42cbb16701) (br 97 (k 5 8 0x2caa9ab33719aa4afb411a256cc52d15ba0acb3d) (br 99 (k 5 15 0x2e255a9ed3a0aafd05315153d28a9ec2c85d2c53e62a5a7b172828fc9cb3a629eab73b) (k 4 6 0x98a2ad12f470b149bab626e62c9))))))
(br 186
(br 166 (br 107 (k 5 9 0x43c53d3b87dbd574ccd31428ba5641531689c2bb1a25ca5315) (br 105 (k 6 10 0x16a2b697c995b696af1f4cc1729a9335b4ed2685c9c525814d51f4ecce5553ddcaa31505f2bda2809c264942bb) (k 7 15 0x23e85a5693a664a62a98b44a52f4e122a82b242b4bd3160248c97454b311aa55088549cbb11a974545691aa54c5a22676f19d5926687a5295acb014c572455292ed92c710f70a024a4c529d924cda2bf15a5a98a5c8b1c7cc9b06b1c9c4d64ea7c2cb1cada2214772bd92c3))) (br 138 (k 5 9 0x2922b50d5cb1cc32fc5d8b917d7e4c4b961b2456afa53d359ea1ad1146345165da66d7) (k 7 15 0xbdaa6a794999ddca7a6627b41c2acc8b8b99aa935b2b69eae6566664ce77310a0dbdb7216972aab3c9d8114258aed8e6197e42cbb649c21c2bb4cdaf231739eafa868c730ca9a8285a769bb4d2e45d0b26b232b6b9cc450a9498edd7769)))
(br 191
(br 166 (br 107 (k 5 8 0x45a2a66ccc99a174b14a8aa630f1358ab4c59d5391a2ebb) (br 105 (k 5 10 0x5d92a47dcc4b9774f2cc2757270a12ad2a286a1642d768aa2eaca02d11595262abf) (br 95 (k 5 8 0x40515202a894f0938470942c522a53a5262b24d1) (k 7 15 0x26456a1a4cd412ea6a3aa6227e0a48c6d25c8746b44a518a52b84bd0995654968a1280b348293398a2ac91163d9013151542c8aa168b2eea614238972a51365597c5c9927b456662e4a131546315312ed061d49d31566c7)))) (br 95 (k 5 8 0x404c50d78a95b62a0219e66852028a909629c48a98aad) (k 7 15 0x918998aa62b98f2a4ab285b44bd14938646b48995a549ada2ac52b698b24d4b2ec28366895a4056728a9dd6d492e901554d12025cab2adb28a55a8a4ccd271663190651cee1a2673ba7b1c149b3aa72352d0b5d898d4e6658d7354e1e5cd46d71a2194d1389731674f0bcd1c4868a5ca54c8126555ce3eb12ecb99ae9d12e3d9670142d5ad3)))
(br 196
(br 166 (br 100 (k 5 8 0x4a8be86a74a721ec50a2538d1434c52faec869a315) (k 7 15 0x18b2918b4956463986478ad699ae52a6410a48c04c52a280a5c33aa3152cd3252499468b52449965545948a4c2d15133010922c9854ad114a5a869a95762cd315e97e6b951689491e4971ed8aa117e939a612ebb4c63eaca0a87b842867a86a62384d1b694e4f53b4c60309)) (br 100 (k 5 8 0x3462a336464353d98966952469d9499897c5d98a83) (k 7 14 0xa127acea62c8b450d17b6d2ca5ec04b3901a7d645055348d5f60d6248d4b47d415660a5e91f4150f708b1384b34914a8298a434c5565495895b4092a4888d688bd1a369565c27923e43531c893d4c5054a8b348d31b693580c248fa4e87868cd53bad8d1436d2176d13849ab14cd30c4d45f5d946d7918bb4049d528c7344bd384d35989aadaa4a7a86b462a99)))
(br 201
(br 166 (br 100 (k 5 10 0x62972868bb1ed42812eeb9b963f1545d94f3110a4fa770510a4c4d12e63ec3) (k 7 15 0x6b98aa10a534a0ad138462a1a22f6d64461a0a4be65a270a029918ac2a1a98aaa42d334046918699415a270d64a5a2a275155449dc050b699867088ad55854059a28533216790ff556391542d01688aab1caab0d8ab90d7aaa1a30cd734e027089763c4f5871f68ca447d334a5264e976275514cc754a50b2ece24190b5c94e4cd1f4ee0309)) (br 86 (k 6 12 0xb14549d404a0a0a9a97a7912a5909d31cc35994a91a2a56d911873717a83b4a644069e98a6f5918a8fa16564bd80c248fa5a4293a454974997ab9) (br 76 (k 6 14 0x629a2971fd0f28c5085d11d0d53d334ed6642d0191864af2d1555598a8559427f2754ac72029ba9e8aad236ab63448f2852e52aec5292759b4c91ab6d7) (br 56 (k 5 8 0x21ab94242f5054d4f253cbf26cd15c90584e7482931505a95c9153492326a70acca54c613b1) (k 7 12 0x1a45f986b4b52b92629eb246bc24b3a6e98d643f92e25d865da3c5e8c35c90d4dd01ac8d7848cd4f593d92b2554d15c8c564a122aa479a2b91ae61c249eb250a424d3172d126b552ec1a2e45ca15591a509172c910868ae5591e50918ac91723cab230e124f592851a9273354b2ed151723c93d64a12aca14939d)))))
(br 206
(br 166 (br 97 (k 5 10 0xcd28a98a6aacad252652d12030925a98ae43167aa2a628691568972c9) (br 107 (k 5 8 0x2eca58c542976669b49499a7b14f45d772325315) (br 95 (k 4 6 0x101334e122ad1324a4992c5) (k 7 15 0x27d0b4ca6a46a0a84a62d12f447d2e98a46e1132aca9280a12cd24e54e468ab245d8b9408aa56a0a23ed1285092e52e41481424b9324f62ed019888295a672536f45d018a89d31566c71495e992455051224a942974c5a296969565095692740531126974557225d2745566d3)))) (k 7 11 0x13b23e87a4f772e6bbe14296b96a66aa4d6c9ba4ea494f9690b4268a35e76302b9425599ac8c669924d4c9638cd605276993561acc52d27998e13463e9e8d335e0241535565495d91f4f5933120a4ca6ad4992bca9315))
(br 211
(br 166 (br 90 (k 4 7 0xd1264b6da55921a98adb09324a7) (br 64 (k 6 11 0x4344c992aca8434acae114eb6c2412e9329cc5456aa456da30cbf86ae53118a619a64b97666a2b01) (br 51 (k 6 12 0x99b44e1334c90f65d886518c641a46c7282858f691b5c5090612e98b452a6b9154055a40572d32fc2e5264f531ab9274ae92324c557a5ac3) (k 7 13 0x12b434b9d2468a12508c364cf531252414a568a1250896a9535414bd5c92734d925657321264c1493a7a95a5ac34c7a63319a62825d8a80a6452b2aa2ca494d65096889942559508af4b4405869925a8093a53a9480987055c8d32edc22ec8f96691a1e95b0d054c59385)))) (k 7 15 0x262b92630952484992a4ab242549389332cd8358cc31dcc299486b448fafc64a933de2955405492776d2f45fc352d4f7b2850b11a48d42da248c8d5dd0b6288b28c3498c8333eb992eb36393d618b36990b48dae22aad9674f28ab6a5aa4e1496dccaca6ad14f762992828297a2b6b6876419a501b48b22949aacc80c8d152ee61da5322ee91c2d1f40461c557242d1f4061228a9ac0533456b2ad))
(br 216
(br 166 (k 7 15 0x14927623505a4b5222a8fa9595516525250521b29ac96d52612d10bb949490c5a4a6db9425514cc0442602aca049ea1a34cbd2fcd7344c5a4869d48bd2fcd7346124c6b2a113a538d194932acb848f99a4ba2a9390b4546691599a63012028ba744097ac56394e49ccd384d127d7e33499c55ae23f414ad314b586b90cd2ee6687a2e93933958ab95f555242a9c25cb14a1436824368a9d850936bb29e62c9) (br 56 (k 5 12 0x171414a0a5a98ae4aaaf2b6a5a98a2a690809a323294b35df32416f28aa644dcd791a7a98c2549) (br 86 (k 5 9 0x5296691a2a996a44568296a62b924698c248aa6359) (k 7 14 0x505a91af0922a98d654913bb699abeb24619ae709928f10b40577529662ecc55bc9ac2c9ac064626a66adf9932579526b65e5598aa649698ad4a123cab2a49922946d2ccbca935b25a628d15d9866bc8d154c8d4a0b528493b5053164a924c6b224e66b06bcade4d61680c8ccc992bca935b18e61accacc553249292ac9492cc9721680c8d5b455325d))))
(br 166
(br 97 (k 6 11 0x4544cb14a533447d99405324c527a491f2bd655265242d014a6b2d113253a9280c245955752493c7e8247e5647e6a988c596ae43150a29cee3149b2cd174c4d12e4bf8f95ec9) (br 107 (k 6 10 0x10f2168bdbc13d173334c99946275a62f89d52a634b1012054acd16791a568baec2aab94a50256a0b15) (br 105 (k 6 12 0x33666a88999ea4c22e5cd2d2725d27290ad5c932649a3150ad6897255549aca5b0b22e5fa7455d8745d7b4ba2a66c044696a5ed2d508794255abb) (br 95 (k 5 10 0x52480ae50938440942c504d916952e45f4e899ac68b43ca35398ac9116d1) (br 99 (k 7 13 0x79565492164faa69913294973416924eeb298b4486a02315014c8974c505a489f42eb2a112a38906a493333603092164cd294ad654c52d2666b808833f8676150145d3a25c3da058ab90b92853a22a4da8576c9) (k 6 15 0x991733695a829052f9494a5091a5735652e42d298a94998b44a51236294ee12f4565496890284a02cd2128b86d4091f4355945e6282a2ac9))))))
(br 86 (k 7 14 0x9d404284bd389224192a809a2790f2708764a964a0ab6c294a34d66406465b62a56d9117b3717a83b4a645b50d4069e98a6f590ad984b1276162957725a5ecc63e4c47b2960235cbd8aae447d33bbad242d015290191a6309) (br 56 (k 5 11 0x86ae48aa7b49424345725094a2ec6294297ad84db1ce1344cd2fac319ad7918c730d665262a99) (k 7 14 0x2935b2ac2e4a1324c64353d3c90d6894ac7136bb105a48f2ac8d15ca12d727a9892a5cb0c709a2668d18aad2ad8da1c2c511a8097a7d23ca14b94a4355329eb9a92aac8c2acbb91d6c5ca9417a83628fa28d7250a5c2c4aa9391f4bae6b36386d0faaaa924ab349d5f52d4f586344a1294b36990b0d153d7651c8dae99)))))))))))))
(br 97
(k 7 15 0x11f29c91a3f5b5b44166a4d8792ae1627a968f698d2d812ed156990f125591e43ca5b295a5b62658a66c0485a4647d2d2f4992489d4a501be896a3e3db1cd7b3898af52d87ae49f9762ecc7216ae336ca49cbb8f9294d5052655ed1)
(br 109
(br 108 (k 6 15 0x10b3121e449286b28d101124a1ac8b42346d286b251712450299cd1a439445d143414a42b31525d8e5594e4d8c76995e5e96a9910d5f96a6990b5eb848588970ae4404a7639a61e4d32ad72a5) (k 7 11 0xaca0a25ca346a52b4a247917a5998a94a642245d82a6a43e522fcd35293226a5754c8ac2d7ab92fad291a82ab2b48c535cd32f6523153227498c7d295cb8462a021064f49a31626236038930a5aea512b490118d4053246c2eb2a1))
(br 99
(br 79
(k 7 12 0x5fd6b28c69a1628452b6462a16bd5cc94c7ca62948933822d322e94ad9214f634d0b274c551e4c214bd2bd1634c6c9727b1726728e7619c7b28e1e25ca52246750eb46c97a4a50b40453b5853bf923224ce132a0a52d93450948cf64254745)
(br 94
(k 6 15 0x44d23136229a69398a46853a025fcd49b112d3316a6112d349cc5b284c9b294c04b985e4c405a68590162a4fad22a9e93d91a5293a7e54c8d9a90f404a198d7c8591a62a4f2b2da84a6345)
(br 76 (k 5 9 0xe6a12162066a93a2c7b2cc50a6c6ca5ad308d42d416ca5a22542ab) (br 70 (br 132 (k 4 7 0x9529c4ab625f8e24c50d53a956d) (k 5 15 0x11c529646bad85226268a951525c7b4a8a528d4e41b647114a892448111234ab2a1)) (br 130 (k 2 2 0x212a5) (br 82 (br 92 (k 4 8 0x4a5b23490a849e442d052d) (br 132 (k 4 9 0x10b5dd412ec4d1c4aaa829529c42d4301) (k 5 15 0x9529d013caaa28a5a29c8a29e82d9205692442d301449b2a120250ad2d1))) (k 3 4 0x1a248a1329)))))))
(br 105
(br 112 (k 6 11 0x43d134ec5d87aa593d66d5c3999a772ce31a7e4589d598af24cee2ed7e4fc9c9f89e44d7639b5c26e3e93a269f8b99d99a97) (br 79 (k 6 15 0x10156c2771f4fda722d2e3143b564bf9387f8b9ae5312735d1729dfc6898a599ec468ee3c9424492626d8a6887b1b56a15c89295335f99c8492ea30731549b3b9ae8f) (br 76 (k 5 8 0x224d9424d12e4b308213a8a4785c99d6b4b89b6baf49d) (br 73 (k 4 6 0x4bae4af142bb334518b947a8abd) (br 70 (k 4 8 0xd9424912cc448f2409222261250af4d1) (br 64 (k 4 5 0x285090bb5c8bf84922a5) (k 6 15 0x1722251534ddc448e23c92250ad247d334557284d4c80ad25c94365112388f248942849730b172488bb28c9735c8f2bcbd6c9a2614bf84a94425015eca4449b27b22b05)))))))
(br 107 (k 6 14 0x62936810ee558d22ec8b26cde314f6112bb2e497498c51dcb54ed02e14142ad269da5a6c9429910b43c5d9fca325c795c9426897e66a949fa66479469f13e2e61638829425c262936bd) (br 104 (k 4 6 0x23c97234990d9438fe4b942ab) (br 108 (br 93 (k 6 15 0x12e458e68d2e419d575aca3af8c625d3647d179a897859234ce4ea5085a254a38a645388f2bc925b591585554f6fa26d160e2a2a1ca7b3af449c97aaada958b94c63e2361a5b612e107f2bd4aa1) (k 5 9 0x4584e4490e28d5657a345dd8954e6aaf98a93af44d61e254b9868af49cabcce3ee1)) (k 5 12 0x27a8aa64894254280a94bf133449092aa895dab2e1156b31295a44b9135fa25c2384bd4c942c5))))))))))))
  · exact (br 143
(br 109
(br 106 (k 6 11 0xa72cc2373a09a8d33aa6ad6622d70a328b12ba58cc6aa8916d2f6627d14e34d7e5995258af2526da24f5d5b459d3662950c319a97cccfe1fd0b5194741d272fda6b9) (k 7 11 0x584a6a82a12e4a0b749983b8ceaf22eae2bd871ce96a38167572b8ce8f69cbc2f57119eaea38ee52d4e142dd1731515253accb2cc6722178524c69cbe9aa327a5cc1cedf535ed8e1725154e3b89b4793ea3a585ea9b315044795364d662c4c55fcbc2fc77a5cf5a660c732f6b334e4f07))
(br 105
(br 106
(k 7 12 0x5fb84b12449b11a1c248d269a66a544de929cde49ca936d58444952ba9625356d5f9365ecc42d555b08b19c8d92c6828a8b726f3b2f662ad15d5b692aa9412d69a53672574ad2ba5fd34bd988972dca320e51a62589fe2ab9)
(br 151
(br 158 (k 6 10 0x55d6753c1bb6763f06c9c6c5eaca41dc2a6d4ca9acea3dcca4b0eb3a6f3b149b7a76b9aae55ea733) (k 7 14 0x13baed04bd2a22a2a0b749bd849bcc6bb290952e4c5ae97a66b24e11a2a89bac8a72a48dd2b59d34549a2df45ea5270dd43268b6d12e19d2925d1e25d4653d611bad12fd6e60c5291a63384bd83d9498a9241c9f16d524fe3a976b72daa4a5ede54c4b9615b93f6f339315856d1a349498a4a849514244b7494b444c4e1c691256e52adc29a35256d292d92ed7f4d))
(br 131
(k 7 14 0x515314f49ca7a4f54b3d8aace5315253346d343755d9ca629e85554a649c339525454f531a6d9451962a7ace9e9732fcb14f666292ae9c54d32696add04526ca709925894952d5d9ea8298d1ca6aa22da4ab84c912a64d34bd9e8b2cf68a29a70cf68214b3d324bd2c66353)
(br 141
(k 7 14 0x9ea64e12da6eab6aea924f6cf4d24eada66c7af6b3ddc9994ba0dc41bb855754959e9b6529255ef6c78b12fd8e4e6cf5f0dd9caaaa2a8259d5d9ed1c49ecea7a7a13eb749d67a58ad9bb670bf2c6b69e9bb7da3ca42db4d193830fee12eea3eccbd5167a17b3d52e6353)
(br 156
(br 86 (k 4 6 0x68ca5712db4115b94ac45992ee1) (k 7 15 0x534b32f663c553137464962a30b3688fa535425f9ba1f4bf5194c588b93756e5d14d42d414a56e649c26722a989ba8594d4c4dd519c44ecfe58a16324b1519ec5266607d3f8d25fadc771629751a14a5a7a6697e30c7727cc925d468f1665c861294a1505ba99))
(br 176 (k 3 5 0x6697e9e9474d) (br 166 (br 81 (k 3 3 0x2fc4f97aad) (br 76 (k 4 8 0x283556156d1e4cd15aa9cf549) (br 71 (k 4 9 0x9312aad1e4bf334216952b4dd4dd6dc2a933d) (br 66 (k 3 4 0xbf0fe48ad2b7) (br 61 (k 4 7 0x3592644ab54b0935ba933d172a49b2bf) (k 6 15 0x17b572fc9306125d153f8ea5d926216955b537375499e8d1374b9a599a5fadc3355b7f27a5f99a4cc8ae0c35d2c9bada6ea933d334bf5b99c4f98630d7e4987519a7f2ec932fd6e71)))))) (k 4 7 0x153524b2a7b411d54512e932830b))))))))
(br 99
(br 106
(br 104 (k 4 8 0x14a4e95ac8b069512a4eafcb1) (br 152 (k 4 7 0x4ecb72c457d27c9aa29dafc5197a5a96375) (k 5 15 0x912c4526bad6b1a268da545414699aa6af2950914a9f46ca9258db5612728a975614d958682ad)))
(br 131 (br 88 (k 4 8 0x13d0a3afb062dca39dd94288eac95c4bd) (k 6 15 0x8d051d955366ebe0fe5dadc9bc4af657e4e28efab8927a0a9452b0651afa66ae2990b354e7a23546235275f99ac909f235465f99abd)) (br 141 (k 6 13 0x14d4a4ad282949429916e1f51a62a8c57e7295a4f67141c28fa535292f712e0b4ab68a0e147d9398b3d18acd1415752928a62b10bd5b49f31546bf) (br 156 (br 86 (k 4 5 0x265295c4b8946b117e51a1741) (br 81 (k 4 7 0x27ac93745299a892e42350b64a824ca84b1) (br 95 (k 0 0 0x0) (k 6 15 0x3353d2c49da6631a464d976618b330cbb1d8dd108cd0843be093d85adc58a7a084619763b42d6e03b5be9c5b8844cab6a6c2c892890b3e9c43364639a666711258858a667a7b)))) (k 6 13 0x2de4c93e9513630e4e85cf4a3334672fc55451b7682a48b1989412f67aa29152ec9dd9c6ea925d12a6b1674a8ce792ce8a93b8328ccd1a204b8554d0b0ec676e867b6a933da6931536c2b7)))))
(br 97 (br 141 (k 6 14 0x1ddba688b0cbd634aca0d4f2e535414a78254d4bd98a32d74ab71b2669bb6d2cea9aaf5f12ab394d595414a4bd9e962282a3a52af96c975f99b270c8b4e4fa655fa0aca274ad5753d376522c57ac5) (k 7 11 0x334bf0995792e518972ed4b334a32fe9ab7097aba8a5a9572d55a324c2b75473917e16b273999a334fe52cb5335764c5574acbb58d46d502b2ec5d9fd6e3552e27d5325c772a65dd1c42daa54cdc28cbbdbb8eb7a582b12ea390c4f6ac2dc991dd2e8596ca9d2c2db567f123dba8eb3a8eaf2f)) (br 91 (k 6 13 0x5c8b3649a28b14b49d57499164d91b59a4697266670a76499a62a8c15ad54f4b14a5a24c9c25e831d4d3328c4341c68c5523648ad3459a454236825097a68c1d8abb) (br 89 (k 6 12 0x9d2f47096251b542c60e8d9aa356b6d13241929583a5e518b12f55ac525e8d8954c4a315a54a172f085a1d5a5eac5aa5f856b54a170887534bd3859a4bd1b162ad24f076889928cad41d8abb) (br 87 (k 5 8 0x11649c1c315c252ab4a30bd5684bcbcc94c8a6ccd2320c93839234cd4532672bb) (br 83 (k 6 11 0x25d830e71b22c3395a978cd325168dccc399aa99a3763192499aaa325e95acecda1618d9b42ec641883d04c79174d2f645cbcafe6c41e5e4b998d54bd1ba9825daa6342d46bb) (br 81 (k 5 11 0x6aa6c25daa58ab4bd2848591acd142c91925eb142539168d6d2e5924997a529aabf) (k 7 12 0x55d269193697062a4e4e25d4941d36b1a46731074bc4f90e27d6fc7a567b26ce7330e12f60e3855a669928b1426681f10c4f337264b9160ee2792e9326ee618a7bb195799c6c5e9a259d7751d2725e36247675dc9751d37978d13267256d4d45491d9d7724641a66b1cdcb1d1c4994d99c9ca99064987f58e46976a88f28f63132b897a61549a6ccc2c5aa5e8a1649a26698b2311631a0c2d5aa62a4e0ebb))))))))))
(br 148
(br 108
(br 141 (k 7 15 0x1329513d2f172b1302a5a2aa327aa68d18a9279896791afc6294d2b52a2fcc52f4adadb225c9bad30b930cb12f499a19854af4a2672e374bd2e71226451a2aab2f58a9a94d48dc2d72629e8a25289f94b3d534bebb26a2b4718a94d2b47193976564952c5322aa58a629ac5546c7) (br 151 (br 76 (k 5 8 0xad25493a7e95cf430cab629ae5d9630d27a6d97745) (br 86 (k 4 11 0x17a5c96a62b4ca329cab2bc98afcbb) (k 7 15 0x6eb2ac6aeabea7a3761b611a29e9ba344954f4dd29d34988da529ba490d398a7e4b94a295466e9749892e3694a6e9335199c4b946a68d335cb9988da28cd7325ba7124e999a62634b34d33519eca692a86a7a6898a28ca72adba85))) (br 76 (k 5 9 0x123611c495081145911c5ba8688a9c52a12ac718eb12d4c512a58b5d5b43) (br 86 (br 176 (k 3 4 0x122bd384a5) (k 6 15 0x4d58e68ac48d24c5ca94bd384a72164eaacaf1c25e9ba9eb5c4eafc4f84f58ed160541244bb529315e8bb2f5c34d)) (k 6 13 0x35c58ac26e8dd5e91aa68d7418d31527ea593cb195e564bf998d7a59cc53a1436e7e698dd3aa7697)))))
(br 157
(br 111 (br 110 (k 5 12 0x22aae92b38a8ab3a82a310268d65312bab2a8b4b14687a62a2cbc68b02a0a633d) (k 7 15 0x5849d4c58d2b4bd04e89944e1470a833d53d6162a622c5592eaa1ac33d4bda2314bd31d5b5b0568ba54a7c990b39eac58a988c55b89eac2c54c57a648a1ac52f68cdc2b697146a2acd154fd8a988bd63992a710ac68da4e8af5698e2d9315857ab9)) (br 151 (k 5 10 0xd12ce4c4dd568a39eaca172b124cdd5b932a2b4cc3ace9397edb) (br 109 (k 4 6 0x1632bc588b1649a64297f39) (br 95 (k 4 7 0xd328c2c58e7099268ce4a1a62b7) (k 6 15 0x2f58f630bd63c9ca717aab2bc57a8c699ba18e26926b12d4a92e4e1374d15690a1418695a5cac2c737469b2533392aa48e56a79ba375a627b6f58ca31726eb4e86b094eb7)))))
(br 94
(br 110 (br 152 (k 3 4 0x1526da9c36d5293) (br 168 (k 4 7 0xdb0a3a194b565be29f65575459791281) (br 184 (k 4 8 0x13f56d02c4d957d0c7b0d7545) (br 162 (k 0 0 0x0) (br 200 (k 0 0 0x0) (k 6 15 0x9e9b4c74cc4cd3f53c89b0828e869ba9c751675ca4c89a6961ae8c92267a1b74346e2a4dd674f55d286a3ab2aec57828125e6dab22267a8aec418681a6a37a1)))))) (k 7 13 0x51b84991928124464cc410ab0cbd1e4c561214b3235be4ca24a6aea8a9b90f4656456929b0f2de6229c69986831c2b0cdc3ce457d1967aad22ab2992194c9308c9488b2aba9a82b690f4652ca9ae44c9989755854d29aad216b7bcae43c91a322adbc93d326c20badf12e44cbc850caad2dc4189b1b70aa22d35d594650891488932cf48d31256de562c5))
(br 87
(br 185 (k 5 8 0x6927ea193270ab4146c734e865dadc34e4e53853b0ce1568d34c887518d32ed6f2f) (br 178 (k 6 10 0x1a7271dc8729c5390e63a8c1a6a0972dd51ce4645a2628c92a5ba5cadc34d232cef656d5f52d2b4fd23b492f4c4db4f68a374db34d46df) (br 162 (k 0 0 0x0) (br 206 (k 7 13 0x2ec2cec7384d32fe72a317e5dab4b716f4d16750d3d698a35f9b72f2d2519675c92bbf97759eb628dba53b7c458815696e5654b5f5755449fd3464b0646d765e5853d29add9c8a91b58d1ba384ad629b669a8dbf81) (br 213 (k 6 8 0xad26695adc6397f4317e6d9772f27a48cb35cafe5eca36eab6df0e150d5a1a7435b8ad3165e17eb528d7b9c859b14d336d8d171629b669a8dbf81) (br 220 (k 6 7 0x52cad2dc6e95a3754739131aeaea4c69a50d5b5367b2f172bfab628dba538dd5a46d634978d255a8f02df) (br 227 (k 6 9 0x27a2fd4656ce4b71464d53d699b74313d6997e2fcd36dcbc36ef6cf923b4b1a29cdb34d46df0d336e864f6722b70d4f54d97836a9b691b77b0ad629b669a8dbf81) (k 7 13 0x2ec970b3b1d3734cbf9ca9aa31c24c93ead10b69976b71372cd6723da628d7e34cbf6dcbc518b328d72bf97759eb65a4a36e8bb53b7c6e9727088b2a245a8e861a7435b97d535352b73d27add9c8a195a5196f0d2b69bcf49ed365e4d56918a6d2e255e34584ad629b669a8dbf81))))))))
(br 99
(k 0 0 0x0)
(br 178
(br 59
(k 5 8 0x1ae619a6b714e6ea8d1b162528db59b7c5196e3763649cb7699b614a58b25be85)
(br 52
(k 5 11 0x388ba6eadd751a244d353946cad9badf28caaa7a989ba12b2f3754d37da285)
(br 45 (k 6 13 0xa1b1224aeab09c29ca9ab726634e862fce1c4892ba8b9b0a9a9ca8c69c6c6894a29d62df27a374c336e5e2dcdba1a7212e43cbc9514d46374d3386362c4a52e4dd24ed3146c936dbe85) (br 38 (k 6 12 0x1a6b717e5b892baac2a6a72a317e5998a70c6c62b7c5194e4f462afd6e09734d4b5bcbd4321eb48ff1b09b5bace53a8d866d846b4451b25be85) (br 31 (k 6 11 0x272a6972b71ecdb11e33cbc409c258a8c58b7c538dd8d8b93469aa19339c9694cd0f5b84b94e1baef691b57b43dbe2c458add671ba8729d4685) (br 24 (k 6 13 0x34c538b113d472f5353928624b12baac29ca9ab71c31b1a252962df099c9c8729c2fd4eb399243a8e5ea6a724c54f50d395356e324c52c4e18d8b92c458b44db1ba5cb25be85) (br 17 (k 6 10 0x9997e6996f4327a6e946adce42c56f2f1a71b152529622ceb66e94edf2eeb390e49d331a6a329b0f5b8b0b24c5374e18d86d2c691af6b49fc64c3c53a8dbe85) (br 10 (k 6 9 0x125755854d4e45c939589c2b714e4394b1c34d29b615b8bf324d31a6b7a189eade72851922349d62972325ba6bc6c91946374b929f1e136b715c9713687d5868e4459d6cdd29d26df) (br 73 (k 6 11 0x2e49394e2e56f2f0d7172d35bd0c4f4a72e4dd5bce49ea6229e865baea1bab9b08b92748d294e1a68dd9ca8c2c58a708b7314ab2cdbb1b166588c52ceb66e94edf) (k 7 15 0x3fda57b1b44b94ea31a66d9bea6c3d33166699b65f8d32fd595b8db2fc5fadf4e34f2e2eeee43ece5a4a343d2e43d33938bf53e3c28d766d97e1a269b745dd8459cf56e0b73fda458a8d0f4b8a1dec6f96f0f4ce4fab0a39793350d615356e314e13763773))))))))))
(k 6 13 0x15b2e4a737425cd76993d5d55d514d12b58a4f61693cbcae8dd29e9a536c2b70a3264b72b7222b5722b4b76e8db2fcb753d0c5cab6539c26e9675eda71b)))))))
(br 138
(br 145
(br 95 (k 5 9 0x4a9af5729aa485ed0e6a536831b4e45894a5eab46896262adc4cd3bce8b92b4d9ad8936b97ad5) (br 97 (k 5 8 0x912825689348a8c2b5563a9325eac46e965aaa1aa4d64578d14997acd) (br 111 (k 7 15 0x2944d5023892250939b88b1abac9d3d855ccadba96d4dd0d55489d6985277732b489cf8ad22722a31a234549314ba3691a5697a554bd5256dbaac44e5babcadaaa93f868bd2c4d5a4d64525559d899294c9508c52ccb74986891256a2d3f28cb35797acd) (k 7 15 0x354d115a6ab34c514f26d4653e36b71aa5baf450d4d5682b6829ca9a95564cd15a9cac56e285675646cac4cd2f6363653b16556686a4a6aa6a728de0ca6a73332721de870b5186cac4bd335aac70bd5694949d411a3358d8ad345aa1a3492be72bb))))
(br 141
(br 156 (k 5 8 0xdd16d9aa8258531b2a844c4ddb2a4cb6ae26a935cea9a9e9bb49) (br 152 (br 169 (k 2 3 0xad52d3d) (k 6 15 0x13f0afabab1a195d57d46574bda5a7e56e7b35624c92ae9f93552d49afdc450dac2bab1c89494cd55c1aea17eba963434fe6b6517552eba5771a30cc95c54b6e9851d67b41)) (br 154 (k 6 12 0xa12ae6c95956d42b296583db4b99b2b2de46454238953c0ae21c4652244db1562a09a3490ad589590c23db3244e0542488a12c447d08ab68855e9c9b60c7516250af722293a76e6833d) (k 7 14 0x19d5cd57aaccc2857eb09a2594b73554d5646adb4c599d254b2ca322b09ab5959692a6abea9d0c3349d5754da49ba55d65366aa5c6c2584a6d24dd99d043358618ecd6f9735d8cd2cc66b1e673f0a1245a164561ac8bd55d49a69495754da08b0d654d506673d))))
(br 147
(br 111 (k 7 14 0x143166c3f0cbb09536cb1578bd24cf2174894359a283432cd6345859cec59a84458e65da4cff8d166399162e65bd5a7e5cf261cf0e354bdc68b9e4c689ab8de18b35cc41e4f3e91306a1ae65cd8150d4d595262cd42525354c57b7b15b49b463194151e86b9841aacdbb18d1282d559d5c3b97a087508ee5edcce6298c6c19062c4a535566c7) (br 131 (k 7 15 0x499369f59cab5ec66a2cb990627e41aced9b1af629a9aded8f0d1a6a829aa7c8b99aec99886499335dacc5dadc2cb556454d17f41a18a650cc650591399414d53b9983dccc631ccbbb98d54f450ac4bf59b1c5097a499414d66663d676c8b14f4bf63b4c5454d5053ba1943c988b1fd26398a725c8327c73b19a65ed66db) (k 7 13 0x31cbf30cbd1a65bd596389eab333296b187f5fcc7bdacac32feae137abacac32ecd3b58bd1a34db0adc1b2c7a095e5ea9a699861559d97aa6b1cbf34d6f4311a334bd5cada1c54d11ac8d461a5055a194c95066269591325a2d5)))
(br 152
(br 155 (k 5 7 0x51d3b2f4afa96a994b9db549da86aba0e322b16fcd42af5d376eb41) (br 159 (k 5 10 0xad55cdf30d434e4b0a722f5aa6fb6c365766d95e61ac29ca874b26b3d) (br 153 (k 6 12 0x27ac735c64aa69da83072b45e95b612caaf95a2c256aad5fa0d0cc893b64acb391ad5d73a8695ab693b328a25b51a64a82d5) (br 157 (k 6 10 0x2cc589835197e9eb1c6ab6c5ba726d8c76adbcab95a57a725bd2cbf947a18dd9cb4c56b1a5e9ba6da7adf) (br 165 (k 4 6 0x14f353256b5046caaf47) (k 6 15 0x165574df4f595626de9cd7d355ec34c6db7ef6b7d1c2f735324afd9464d1cafd0686b5d5c9ed4c506874f))))))
(br 155 (k 6 10 0x534a6d24bd20e6aa86d955c6cb5c579b2508ab9b2a1b697136579628a153c773148941e922c456a9acd68833b7d070d133d367b35) (br 156 (k 6 12 0x1a379172604d150db44c99a46adaa6d2456e82b894d29eaddc4a0e153554eaece955376ca3755b1a3559d8b6cd4d55369333) (br 157 (k 5 10 0x2aa9ea92b73544f58b07099a970750d4da494f50d49688a7344a8d6c3469b499ecd56b) (br 153 (br 106 (k 5 11 0x6c95a5eacb61123492c5594d429b49869b256d0458ac253692d1) (br 131 (k 6 14 0x5945090a4cae248962b6d6468ada245713469335149586b2b2d54566ee56742c4992beac33d2e23353d566c268d3455d0e50cc54d4b7558d34c8ddb8a9b412cac78b0cf4b13358e31d665256f53) (k 7 12 0xb1325651c4812854d185436be55932a6d0455b3a698fe6bd84364a1a695e5e9732f59db09592bcbd35c5ed36aead28653575b297a3454da496529b49b0852ab23189a5b54f564d25097aa4b1c3189e518bd45b5eaeb7))) (k 6 11 0x3554d0a6d253d6f9aa151a498ab6deca9d5d4b83d1c5b59d4f579207024f4b9524a11c457e7aa4ac72252c58a970768a83430a1b69436288395ab13354b6884cd0d4d2b6b6c1e7b3f)))))))))
(br 141
(br 108
(br 99 (k 5 9 0x4fc9ecc49acad23262318e23f93d2f66ab698abb0bf9aa9a98a82282509629941c712b67b27) (br 107 (k 6 12 0x2c28d384bd2c559554a0a961c34997d3458a8259553504dd958dd17ac597cf453ab641d76a5d146196234d7b3126248c85187024c45f5d95b176bf5669735) (br 105 (k 6 11 0xad9baabd24a98bfb390ebbaaf3d514ad8ee1775ba3aaebbcd4bda0e3baee52eaf310bf3b93d262a0e14a6aeea3cd53e27d35c789eabf4d52d4355535b3c9c83aee41d7627edf33) (br 97 (k 6 10 0x2fc50656a6a6a64c9fa970f98a9cb3862a9cdd3448fbb9dc62a8a52cbf9aa57470ce5f93148d0ab7a9757097cc5414f7264d53db3862974bf2c6fa4c4b14d4eb27) (br 110 (k 0 0 0x0) (br 85 (k 4 7 0x1cc8b246672b48f28c93aeea394ebb) (k 7 15 0x14714a4492a5c98a28a1c268ba3e97c254c52e50e671bc41f1e49b569f12783a3c3164e83827a4cbb26ee6d193141f06515354c4988ce4dc9e864aec641c772deb49774711757999495053551646bf10aa58c559d7751d075da8cb1b06998bd11a8b49946262d526a93a94bd27d76a7)))))))
(br 153
(br 171 (k 5 10 0x18e5b9665f9a634d123858a34d26cd0a4a2c675f8fe6146354daf6f) (br 94 (k 6 11 0xb1384b0a8438692293072cc89ac870d958fa9cf4244e1a4d3458a7b311225c95a628a9a9391204913867b351524f5315257745) (br 164 (k 6 13 0xb7b14d5334b91a26b9c262afc628c56badc62acc529525c89ec1d694c56262b4c988d72fca72dc464fcb3b98b7c78629128d4f462b0acd1f8d3384c526935384c5508c551d072dd26bb0c55d8eec7) (br 73 (k 5 9 0x15327cbf29cab09f69adcb318a83b2ebba8e5baec5b96641d7f8f) (br 199 (k 4 6 0x5fd957726250a1cc718e77) (k 7 15 0x9ed05911a66ecc462d84e116151d764496251541215895858a4e95f534e11197b2b2afcad3f1412c576c7b98bf2dcb334cc7d58a527ab13873aa11655f9655b9666996c315627089ecd5315346ea8e5058b651529ceac62e75426905893ed72dca72ccc734d4277))))))
(br 163
(br 171 (k 5 7 0x4d49aa92a9cf53f0c5619ae69cbc9ea925b5554f4dbd266a56e4eb1) (br 94 (k 6 11 0x5956d4acdd50d3f49c4bd27538d338527a49bb3d534625819e98a5c850923691625397707536933526b45) (br 164 (k 6 11 0x3867aa78b6cd6d234ccd4e53d83a7eb1186559666e9426f98e6ba9c4d6b670899385663867e6eb144d5411679acf53f2a72bb48509ff1a5353f41d462858ebb) (k 7 13 0x554dd4e53d535613843858a3354d5c9ba9314e709626296c5058a6e9a46e9dc60ce19ea9a4f4b93756d1754e67ab68a9aeec2e157d4db286b98e69cf49aa8ac52e4d1374b2ab2a6a8b79dc895a7f3d2e49ea8ac5344dd587564f5274fd2b27a68cd73aa1))))
(br 158
(br 94
(k 6 11 0xa2aec9ab142b56241cb158d0fad93a4d0a3605764e8489c258a5c4ca2470962b362a0c3865e938e19aa9b4905498b2f27d42408c930e6226d62a7064a458add)
(br 171 (k 6 11 0xe158d6c4290c5718e61885264a1589d4327064ca9a6b0776195d639a67f0ab9aab2a69c28924c58a822c4712456129f414c9922fdc2c5) (br 164 (k 5 9 0x34d6d4cd6493d04a512759eb654e0f3526b4d0e24ca724fd8a4e8a351576e1) (br 178 (br 66 (k 4 7 0xbb2d25192a6eaac98b22b0e0d4d) (k 7 15 0xc19c37510e714e5615342c58a6e8b13859a61a4c327065156970a9a231c262962311622e902648c63a83aac4c9c18bb70a9a3f29a70934c19c2a696c5d53917556c18494e5c2a69a4558a55870670a9a77)) (br 66 (k 4 9 0x5342ad623a93252992a0a9aa1) (br 59 (k 3 6 0xd314158a9a4e94ea1) (br 80 (k 7 15 0x14ebeab75954d4129455cd49fa6b4d15b255c25670629e9b73306634a32b773709562ee9bc72b2a094a9aa9a4d5415654db9ee42faade06b2a692ba094b56e6bab26a29e9b9d1624e98aad8b6ab6e169d83534e25654d4a9bb8f) (k 2 2 0x2fcd3))))))))
(br 98 (br 183 (k 4 6 0x1272f4a086ed265e91d9555) (k 6 15 0x70cbca4d05530851c5b15d562b09c21c2afa4e85175615d523a0d955514148ecb45286565b11c4e1504d1ada561335ba4858d96ab352ca5b4add266a594c9aa96156e8b8301c5c3650bb819aa9379)) (k 5 7 0xb5514b4a8a63d2463ad2a296aa128a5aaf4555414c6d285))))))
(br 145
(br 108
(br 106 (k 6 11 0x9525e58ae42c4bd4da7c2143bb461ad1697ab9769984faee4ebf15f2f4975c92757ca35fb0c98a1a589414355ac7) (k 7 14 0x2f50d4b90b572ce5798f3f051a94bd2c58e5794d5f8a52f5764d4992f4b1162bf35eaead133262ad5d95e4fd336b90b618bb14a5897a57d24c3375332f16f9989325e4e294bd2c4989a25c93662a7c9716256afd762c6bb55d335181c5497097a64afd5e294c92f499a8cbf2c58e286a0ac4bd385af07))
(br 133
(br 162 (k 5 7 0xd531cbb15a24d492f5bb752935926e354c3a495a18a64b7d3f4cdbb2f) (k 7 14 0x2c43a932d52f44bd76e15c46ad94a78b3d54b3ab349ab9792b6ea1a2aaa93575d46f9ae63d753fa193f50c56b4468d265e2f4ad345ab351a23aaf2aa852aced1386934d2aa9b9aea795b2eaacd55496f86ed5d5a2935d5965e1bed7155abb1caadbe862cadd55549a6d04638b6af35d5353719ac1d56ae5554d5e489347022b76d5e555b29655e537535421872f2c5915d69339))
(br 153
(br 99 (k 5 8 0x334a315b91262a4931526726aac441d3153539a497abb15b9aa1aa2a92c5) (k 7 12 0xd5384cd28caf0952e5926895a6aa746a9c28913a97a1a2f5aa6495eb114621b0728d4939b145550d162d13148697ac98395a2830d0b76698b49978a6d24b74dc83a6f8f29aafd94bd6a851a0e5bd94ada6e98aa7499caec9795f6a8b9a68ee4fc97a73b567ca6cc69229b495085ba5e6ab6e631dd3fb992f41d7a26c9fa8eaed7))
(br 98 (k 7 15 0x55ea29dc35755b46f98e5d9435cd2bacab65fa5f4528209356eae57a7741a8d5412797a876dad8df56d43aacd46fad64d55d97a860f25d9a2df2feb7492ae97ab62b6a1d556d9aa1a162df2d697a8751a4e0c9da6eb5a86ab935a8a1aa4de49daeab6a8a55eab6f1465ea0e2dc855b4c4aeb790df50d63559aa1a4bc5c55f588a15eb7e925c53b5d68365) (br 93 (br 178 (k 6 11 0x135505752db2f2aa98ce418e9d3350d5891b490a7acf49c1926afb554d142a6af45554f53493d8d455060eb59756f97b29ac6c9cb55a65f5b) (br 183 (k 3 5 0xa8dcc852bcbd) (br 188 (k 3 4 0x14915aa12bcbd) (br 94 (k 2 2 0x284ad) (k 6 15 0x8695198b1ea110d50a14536f6c3a72baac6ae95fb498ea28e11c24ca8a50e557113a66cd6a23350d4d57d385715654dc1951c6d2420e5bbd8c33fa8a9f9beaf))))) (k 6 12 0x1650bd57d83b29c2b8d24b299270b12b8d54645a22e4b4b1a66b46922ba46b44b9aacd46753ac6ada5e8bd6ab133113b5c93b644e250d0435cd1839aa356630d))))))
(br 147
(br 91
(br 133 (k 5 13 0xa12c4bd354aaac29ea922e4862e4a22fd347b1aaa68f77718e9718e69acc6994961a5e34dbedd) (k 7 12 0x30cbd26a12a439eac441d31589ac5e9311333d4ed636f08330d627f1311223fc1d629317e61a9c2f56abd8a4a0cbd5ccc363aec1c28b335264e85e99298a2d4e338a110659ac58e2cc5095f074c4a498f1dc8b83a6293375a62829ac1c434d12b60f7715b4d149a6cc577330c715d2b67aa8b7d662ecbf838c92f5bac5))
(br 111
(br 133 (br 159 (k 3 5 0x63af648d8c83) (br 110 (k 3 6 0x29aa49cd8320cd3) (k 6 15 0x28217a589a2639933d4e49ecd6b6aaa94ade4c5254b771655667a9ca2439b26698b0a92bd2ed274d))) (br 93 (k 4 7 0x1831425ecc5499fc508b6598c64197ac7) (k 7 13 0x17ab318c7321e488bd63857a9d92688d1324fe3451269cf453a4caaa6a988cd344bd324c79e8be94a64cf535c18e1325714d49ed66f241c7b225314fcab98f3db29394c56d19a55d0f6897a6498f3dad95550c346929ed6c9ea57a127a5ecc53fa3ac4b89c24caaa15ab125ebd3245897b6533e3faaee19e870acb3d3261a2faaab26b316669c1d3f9a9654fcdd1bb3d51e82c5)))
(br 131
(br 109 (k 6 13 0xcd31c4a93d4c5664f5425c89ea84b9adac45992631e7aa705b5ed4ba1b6620f46c9850a5c7f4989f25c324bd5398c31afec639858936bf1dcc725da6d9175b285ea7e973645ed767a3261a34e6ac5) (br 105 (k 6 10 0x7726a434cd2f6caadac41dcb331d633d0ee5042718f1e0875fcf52f506ce63b642fcaf9996723db2bb13d5897ac5) (br 99 (k 6 13 0x50da364c7358cb3224bd1422f53b33262a0a6a2be71356caad97a2b44aa645f9c67ab12e63545db28b65eaec14e7314c635cd333d8bf29d6f4cd9360d362c4bd41b649a97ac5) (br 89 (k 4 11 0x13d31429298a82aadcd3758e662e733bd96abb) (br 87 (k 4 6 0x999272b5ec8b062a7c8b99855b373360ef6bb) (br 85 (k 4 8 0x8b165524bd999064996abb) (br 83 (k 6 15 0x4ed873992f2b07318d433d9269f5ec99a7a8b1b25e82243ba6ab2a0a56d921498af66625733b98862c625b64855cce633506bb) (k 7 14 0x28695a4c43095a4d636c98c9b2664498ab793318c9992ebba7d264d9cc4d99c7096266a7a8b17abd8d9334c916cbd2d50627aa6b6549398d131526282d95ecb558ee6264b127cd1324a124cc563c434ada4d3ec7931bda56d9256c7af7732f666bb))))))))
(br 106 (br 93 (k 6 10 0x1331fcc718330d73bd85f962a5cc57399a142b34dbf94d478a4932c34ce5eb5b64266d12b4bf978b34c51e9309b4c5354495abd) (br 133 (k 5 9 0x344955249b12ec314961a9c689494ed8eb326a56b4c2f47d2ce9229d72db) (k 7 15 0x2924997ac32cc61926bf17ac70a1d6d7e36d4e2f687afd664c5472b5a650c1fd4959a87574ecbd63ac44d8bd12f3989e45a4c52ac57e525731b73b2f54e13abf29d6611e4fa4da62f58f3316a588619311cd7e4da7498af4a514eb54485eaba97cc5413e853cc45398f49294b14a93132498992bf14eb52c61a26d630fe47b0c6da9c9709b3392ebf1674d94a4792ed35c9354c49b29c98b1d5ad9))) (br 86 (k 7 12 0x141b3b1eaea7f3d13dadcd5314346c9664e93314c731324697a832cd8e1c25eb648927b0b698d92f57655d874d0c72bcbd534e19e8b14cd47316829886cd0531224a0a62b1315a631587430a1c0898ac46395b61c2eae266a3a86c72fe7739) (br 151 (br 71 (br 105 (k 4 6 0x27ca4a6a5367b0b0bf324bd4fb64bb) (k 6 15 0xe13242bd2655b645954743559545414d549265b2545625cd9350d6b9e8dd584b5cf616c316661a66bb)) (k 6 10 0x173611dccec2d2459a66282dd254c5619332cd762bc9769cf49ca9a535870d0c334e7a5c93d5cca55369335)) (k 5 11 0x14ec726cb52e4dd2cc5393ac9292c31626eb4cbb)))))))
(br 133
(br 149 (k 7 13 0xa2b1cab2bc9fb0cb793f5bd76478a3acf3f5bdb62d23dc3d6f375af2f2869aab4528c36e966b7172524b91736964d4a2bb3d545555156556512264a527aa151549302a8a92bd6e8a4907a32d72f6cc97a7b9350e7edf0d9568b15656555495344b9a48bbb466ad527a5c96f2dcc331d6616abda9c9de1ca4a76c74de7f39) (k 6 11 0x165282b89c25eada4cd242ccb730e934d276b9a6ea4d142254d346933513e5791e5cd4360d865b8a5224973754d6f98f16e8b59dae2fa9aacabd69d4d4cdb73d))
(br 135
(br 151 (br 108 (k 6 13 0x15150c97292a08d19a935a8a7ac335c1568d4d57e5cb6ce11425796ad313d434c54d58657852cf5414d5a66da643857e4cd565794d63c714dda6ad0469a6a1afe629a93153ac256a1ad5) (br 98 (k 6 9 0x2c571264e12caa3d142f4e1a28e1aed44a8b024fd626485bac4bdb2cf44ed3359ab628d332bcb330cad9fd044f55164d2e4f53364d664f67f35) (br 153 (k 4 6 0xb124cb9a7e6eb5c6bb0ea3b6c5b962d3) (br 88 (k 5 9 0x1314342ae6a5b953698506bb314fe873d1439ed6c4492a5097268a824c5499a93b2f67b51) (br 158 (k 6 15 0x1ae5fa9d5b2874710c6497a4d16e570d19a96e611926b1ae6d9d4d31a2699fc52a6a69a242ddae5f9a693) (k 3 5 0x173584772b4ada92bf)))))) (k 6 10 0x1bad72bcbf26656b1c8f27e991693767a9998ab717a999356cb54a1ac2449314f5622cc893758adf))
(br 156 (k 3 4 0x13b354c0cf533) (br 106 (k 3 4 0xbb4cd3b276d9) (br 111 (k 4 8 0x141153c08a1b2ae642cf44cd4429cc5508d347) (k 6 15 0x14b4fd3351cb28bba38af98ac718e99afcd72ed379e86397741a88a51a26bb868a2ec5db24db2954198c1c4ee8270ac2ad18e5d95399a76b7161a0941a3a624c5b24fe7b2f))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, true), (111, false), (141, false), (131, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, false), (130, false), (128, false), (132, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3.main
