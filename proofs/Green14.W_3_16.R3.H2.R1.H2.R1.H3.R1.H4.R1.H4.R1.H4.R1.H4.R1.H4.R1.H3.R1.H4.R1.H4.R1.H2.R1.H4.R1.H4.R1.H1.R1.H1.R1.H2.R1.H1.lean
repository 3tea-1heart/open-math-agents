import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1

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
    ClosedState 115 238 (0x4000a0040000000000000000000000000000, 0x400001ffa0000000000000000000000000000) ∧
    ClosedState 115 238 (0x12000a0040000000000000000000000000000, 0x440001ffa8000000000000000000000000000) ∧
    ClosedState 115 238 (0x202004000a000000000000000000000000, 0x9ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 96
(br 152
(br 143
(k 7 12 0x6dd5d875ec64b32a49725bb1c6a95741d92bb057d5db626c8d2dd8e5dcb45e864c145b91a549d4bd8aa9ab4d2cb8b0660cbf52ebe5469a44cc38bce46a8752c4589fcb763882b24d15d95731d376dccd29)
(br 148
(k 6 10 0x50ca5cdcdf2ca53d37a69895ed51979bf0f286a68c736cbb37d61578d736d43216e6134356147d171b0a9add5eccc536ca2dd87286c735e922a5432dd7b1b)
(br 138
(br 84 (k 6 9 0x504a10955db2482942d1374234a13a895374c62857a8bb5c4d8ea4488952cbd83b6c648fa689b6bf) (br 91 (k 6 11 0x1ae6e9e449a5a578d550956484bf148dd34ce42c4bf8da1e9bd2434666ad8d13f9052b8c22acd645d052ad2653ae44a9bac9) (br 77 (k 6 14 0xa12ec930d5428ee499425785b5f292c48a1af85b711a26e942ab037ef739664c99ba66c49592e6da4b4af2859954e86a8c14d29723899290a6f1725a82942ac9ba2eca737592bd) (br 70 (k 4 8 0x63afcbb30cc91124ab5c64a84a7ac2dd) (br 63 (br 168 (k 4 6 0x14744ca4b32c7a430f19317) (k 6 15 0x63d37324df415172ac50992374c90e8aa38d7c64a5bc110fa4a5bb32b2ba8b1374c7afe945794296e5c526878922e5594221493286bf7b1426495682905326bf6d)) (k 6 12 0x14752d4f43d1720a6e9925e95e2f5b66f8b9214bd294ab0ab3257ea11426117a509ac6b9a26e9566d9be9319250a9cc743))))))
(br 93 (k 7 13 0xa4b24b9344df2a689a566fcb54b20e8baa6afa9e6fa97390d53257a634892c551abae60a72ad6edf3565b330d12e4c9c691258852592619ae68c854b29248eae51ce6a36f2ae83a9e95a2e968a716137ebebdcdc5bab25897ad73466765165545735094e5f9121724ad3c892fdae112d7618a11a4bbd24af688c92fdab5b151ab946a48b2b24a535d42594df1265197a50dcca9d5e6613638952d537e5b47) (br 88 (br 163 (k 5 10 0x55cbd12655a2e3a90aa4ce54b1524d933a8a872d1b65f98f0f) (br 173 (k 4 4 0x1670f292acc846b97b33) (br 178 (k 5 9 0x1915259d5b445e72aca9264a54dd43435cb72fd1ee194b33) (k 7 15 0x2ac8babe7f242a5a1e9321e63a9c3a75f414ab50d51ab9052ad5e9697b3324263a1e2f52d0db389bb69564c94e6679712a6ea1a2f5595a4c999e3490a968798e35cc799e0c45d495a559969955d61e90882957572bd2d2f6676f)))) (k 7 13 0x18e5fb0f0f1b635dbe2948f5388537ca72b85b956df1529cb6c63a9c9a37ca71be579b663934d62ccaf2dcd71be63a9cc2564a94e4b91925ca72a7a885b8cea3b7cdb0df54b5c5fa9cea37d9761cb71bed70a99694257a9cfe37c5eb5c2adbe5998e6ba9d1333))))))
(br 104
(br 143
(k 6 12 0x48d132cd051274ccaf4991262afc94a728aa4e4bcfed8b1a99939525295b85fd0551415aabb12751682506a2948c1d5d1352d4512a3ca26c79ca5ec3)
(br 80 (k 6 14 0x9b31ca52668aa0aab2bc6b92654adcb30892a62a234b762afc152751e5265791e3fa0a468d24d8acacaa48d2579d490b141d4514c8923c8fe954f88d22e171a454a722d26e8b9bd56bb) (br 87 (k 6 11 0xc742cc51334fa4c859269918ea52cc498fe24cb58598ab71054493749ca4adca98a84a8fb41144ab2cc8f85b0c14930cb695a08a24a60abb0c55596abf) (br 59 (k 6 11 0x4e5891ba3fd25815cd65224c515649d214e62a9306badcb3294ab2fd261575926489456e7332266e9be234c51274994515243413769329) (br 171 (k 6 12 0x42ca08a26ec54d5294506a2c6aca20e8b8ff394845250758683278a92fa392316b2750e162fcdf0ed8f2cd5399851692b72a58a93) (br 178 (k 6 13 0x62a34dd2dca504d9524badcb32d5be455335f8970f282a7d762246ea92df2fd562acb52fd4a42c97aed8693) (br 192 (k 3 4 0x51d0b45539) (br 164 (k 7 14 0x4a5511d48931462afc90a8a3faec8aa72c68c54a5514564242cda37cdd48a8a93216448ea6297e5d8dd6348d9bf211b5454988c2832951d26449215d93943e165062a6e8c449a46899665f98e455295b9aa6194a3f0a2a4d232ec27cab34b151a1a49cd1d15314f26352143e826e9343153e469326a94a25e83aec7f22cdf46d265b) (k 6 12 0x8da9ab92a499a36a6a8ab6e2499a8b7111399d84a8d652f2a22dcd799a168ac842ef5b6969ab3a26a187d121adb144d44d43b0943ce927869bb29)))))))))
(br 148
(br 134
(k 7 15 0x28ebaccd0f4bd4349c5d55b2a3619994b4cd4f97a6e24cbf2c2c71b663ccca3a1d94a1a6e95a83814e41fcb142db65b943639765f9615445855b99d0eca286895849b4acbf2ef564ad372caa6aa22fe7343ce8a6ac3435454143d2bc0943b9abc489733f94d639614bd4d8794d18b2f4de4349)
(br 110
(br 164
(k 7 14 0x43d270575054649c9758972c313e4d8ee95a9cab1434ad86af2c251ad697a36b314658b3e97927b3adc4da561466d94c6d21ea7dc6c259e9a52e36c721e8da8ad7143ac943b3a8a16249d0d63a5a5edf)
(br 176 (k 7 13 0x11b52cc743d330c2b5e668db1e4e5be4ad47c0a4c2a6969caa297951a7a4e1865b9ae6fd2d4d53e6e0b64f0b63514f2dce497adc29a4c27a725ba16872d28697a6ea38a19525bcb569a5aa231e2a3425be14a7dc52b998c74cd8b93af43b89e4f966b3a2eb8899d0c7f5444bc9c428faa96d96e639374bd1549d336fa56af) (br 212 (br 194 (k 5 15 0x1b74d46d2f4e437e8a97a669ba5aa7afa47d5b53ecab8ab29ca24a2a728fa5a4112657a5ab9) (k 3 4 0x1372574d46c4da9f39)) (br 218 (k 5 11 0x26caf4ac5652f5457ab99455453930d2f37d5e96a251f23653e7271) (br 56 (k 4 7 0x4e51b2bcb32dc5c65ab2a565eb5ca7a56df) (br 92 (k 5 11 0x137044cb70b4356d4f11396dcc44936930dfa1a6eadae6af4ad1f) (br 224 (k 6 15 0x56c18e6f986af186932be82af44e70b2da192d35cc39b8af27cc331c5eb5eb64be3e89044a2a85962bd24c6f98eaf4b6864b4772f4af9ba6c5996e56daf7331f2b) (k 6 14 0x15168499dc4a7ce51b2cea7a56df159c99a52a5160aa6d62ece879454e6e21f5395f57156743850a2d0cc542ee2a8f64143b8a4f8547e72ada9e60539b4a8a6169a535695174237ea3cd))))))))
(br 176 (br 98 (k 6 11 0x147ada86b2b02930f2be95d6c683490ab36d7216eb9a1893aa285a86752a6922acb32dcd72ee6f2d17e5b8a958abc5f9b71f) (k 7 13 0x1b66b8743a8ba3694a074a521493283495970ab925a3c9922d4a51865aa4d730db492151f5c8d435c3a54455324791a88547d72410bd64a5a4688514396acaa4a94b706d1d65aa0a0adb0a59695ea4b7d724d06a36cd75c86d96eb9172c33249a7117a3c91a6b9be6d9856858d57592264b72bc85952db10adf35d727d)) (br 92 (k 6 12 0x24c1069ea1a6e4d9132d2bcd0a42b884c94a9b2a34f18a55986892fe5a2b2b8aa290cb47a4b4a250efa2574337e8349) (br 98 (k 7 12 0x6ddcd815952d47c53ca7ea65a8f90447d1a2c55d255371f65ab491f4c92d4dd566da246863627cb736e9a97a8631cb30ea9f264ab2c468636a59a190a2a79d294d514a7aa39d564589523ad742eec6aee14c2dc65a43caf2ed275152b3431b37d43be843e971b5346fc868349) (k 7 13 0x2368fb0d4312196992a190f6a52d22f02b8e1435e5a26d923c8d4428ee0db4d5c44297e5789e5bd0d8e6d9431dc936ba54214bd64a5a62c5346849224c7162290f4511e48d3252a4d0bf2f4c336cc9268bd3246a47cdb236d74a9c45b9926b83248d4496ec735e3636cd7978a735dbe7d))))))
(br 144
(br 134 (k 6 11 0x25ea0a6e524b1b2b14a0a4ea2a935115b5b4b1abaea224bb324a7a694d1635732565b094d2c557a0a73330b2d854d99a8a55e82a4949686730b) (br 98 (k 7 15 0x24aecc74ca8496a2457aca96942b9099538e25c8b95a527516b65952d9bd845c85b98ea14cf042e542a2912b2a5a6e4992e599b0ed444972968cadcd4555d2db0ea49ba5aa28b956cacad337b0e74449615c89bda5994ce442d4a15596e588b72c47d235a93cb32c492d25e9bd5caba5b89665321029f15e5996eab265736d16e2fd56588df4cabe4b52f4ded606c4f26e9f136b75da2749) (br 164 (k 7 14 0x12735cb704d959619c8afa9a559333918eb59bea6cac5ecb5121724dc6844b1cdb3ac2c91a569384d5b46f9f4715d95f4a97249c5bcbd4f512a6918b757e6e5864e2d7856254da0c5485aca676a28a9391ae991d52a254e2b1) (k 7 13 0x1765cd942dd72751762c8bb5cd4457942a8a9c4c9929c92b4cd414e5730b040a0b3348d72938a13266ea0c543aaca5392d63565686162e5418ae14324d75d94e44d5b85a2a2152d5ca246f98663a54b1))))
(br 156
(br 134 (k 6 10 0x2ae5da9250d44a710764d4da89512bd49da8b8a9a55d24afd08af58c2c44aa2ab98556d4958d1c5c4add46ae20ac2b7a6eab75758b4333) (br 110 (k 7 13 0x4b49b1dd0715e96a924b549a3951b2ab6b11864b5bea595e2bcab2ccb716ea5936c335eae126c32dcab284af2ccdb518b72266d9fc6b11aa8abe8929d8f150b6aa293b6cb735cc754eae23dc3b2cccc2a8a55d4b31e9e49d128395245db71f) (br 176 (k 7 15 0x55ac57130a23f3a991123aa2a1d515193510e4551a86a96e52b1cc93345c6168fb6c22592bb2684ca2447db65d9d45299266a0b6519b15c28acd9515546daa10db334c9509c44cb42b885fb243c97e5bb54d7509f485a8e8fa664cd1f26cb742f4242d474cd1f4490b2ed3347eca20a816855917daba5a8fd046f99a998a89696ab6a65a1206a2b9) (br 164 (br 88 (k 5 9 0x15d18e5997e1a9d426afa1aaac991524493264a543a91271) (k 7 15 0x2ec75dad1da128eb8d9441c839fca324e89a6d4b5dd44546be254b93aa9a4c86ad7d4d2a29944c7c6d883aed6322d1b36cdf1123a85a5cd5cb62ff3e44cdb67cfe534ab1d4a12e47d2545c8fa50a654611216a347f2dd8f152469ba9e5d9071323ae146397661932afa6d4fa58be8eb8553e265c475535b70b)) (k 5 8 0x23f5117e32255cb5572670b1505ddc60ec293765)))))
(br 90 (k 0 0 0x0) (br 160 (br 134 (k 4 8 0x4dc50d4d2bee6184b1546af3343d49) (br 110 (k 7 11 0x5a4c925a57aae8fae44158e6da8471236b5b0247d1e31ea42bd724c8a7ae55996b0264a3f91127b98a1c2d33969154cca92648fab993612c6b4aaec6ade4b55f686968d8caae32d4dd2326ec0e362a8fab749) (br 176 (k 7 12 0x23e2e576859d4332b95a4ea710b93a9f5c9266abb1e8fa5a284753ee341f57b53c9f5cc541d616ada3e4de2b492c42eb22564a92e4ada675a525373191f49d37cb9495bd4756d1fb58a34cc9f2921cadd76c5) (k 7 14 0x2bc6268695a9f2d47c9195b5b75212a66a64792a54229e5c6db2d214a1156af55d1f5c8a9534792e4e223e991e453e5a8fae722c51b52e49526f478a85b2a55f51d8a455710f2b5b7ea3b147158862aad4dd09234dd2bc68a6c54b1314bb4aede50d275353748c37cdb96a6e93c1d4f4ae165ed4b49e3e2fd4f41eb749)))) (k 5 10 0x15b47c5457685a3f2752cb143c4be8e58c6c6f94337471254a193a9e8f8b3254dd2866f15))))))))
(br 104
(br 143
(br 106
(br 99 (k 6 13 0x2c62164dacf0651509a9a464158749098acd5348d335898682a965fd6c4d9324f93a2dd4a5897e50a5498a6b13) (br 97 (k 4 9 0x1514d5270ac5b58c7352c4b91e4f898a556ebb) (br 91 (k 3 6 0x212a49925a952bb) (br 89 (k 4 8 0x15723d2f439274d52e1b9492e60ebb) (k 6 15 0x21d6221c995496a4e87111c839fd2622a36a1d3114d6b48d360ff155dd3148cde0ec2763c4f2632b45d1e22e93a6d7e1fc9b4d53349c83a4d3e4d5274baec7b)))))
(br 131
(k 7 14 0x49cc913e31a46b189cc8d92bb0c95dabc162a293ebba489a5cafeb30afadeb1c8d76b727295a4698aa6c1966c706697eb724c990bf52c7bab98e5aac4c99c8a4d2d574e553a09514e65e2c4bf4be6a4e662d3)
(br 91
(br 151 (k 5 9 0x9ca12bb28aa9b4d6f0c3e0d2cbd95e4e54554da6a595484a0aa6cccaba66a5a6373) (br 156 (br 133 (k 3 5 0x4ca94872cd23) (k 7 15 0x12ec7095910bde9da661ac60ead31d8d367cc32cd9a3c90e58c155a7339eace7f0c3b79528b97e48cc31d83d896d348cc32aac459d3d919a648cbea6a6227b234c4c34ccda34d234baecaba962cef691a6693)) (br 176 (k 4 6 0x4dd0934ea7d2531129ad9729ba934d) (br 181 (k 4 6 0x9ba6284d5d4b15761936b996727) (br 186 (k 5 9 0x27a95c24bcb323ca7a267796269a5cd053121329) (k 7 15 0x21298e7499abe93ae6648bcd05724f5452e537848bf4f652989274269285d344154ba0a7a9a94b49d334569a536e255e9294a64c8ab66e97294a1298a924cd354f4a5a0a9ed24a2c2531abe24a0a621a6b3a4d0b3169b7f))))))
(br 76 (br 156 (k 6 15 0x1234cc63438de508febb12e919a6b12941a65b1fd335d9625ca7c9192e499a6af176b31764b93e5791525d2358b1c25c2cabeae4f95b534dd48cb3a289b27c772aeaf1ed8ec3) (k 3 5 0xbb4cd4b30d29)) (k 3 4 0xbb1264fb4cc3)))))
(br 87
(br 131
(br 133 (k 5 8 0x1439cac4cd0c79ca6aa1a6f4b24e9bc54a9a469aa5721) (br 98 (k 4 6 0x504a096f5b16e7125537) (br 138 (k 5 6 0x4c49ca62a6d0c638c7a094b9ac9c3faae6f92337) (br 72 (k 0 0 0x0) (br 78 (k 3 3 0x2644f956bb) (k 6 15 0x7149ca921293b4cb7132c716adf13e4847f51557a88ab325124847f55d62485575174255f2e5053545d314ad37c68b1264932ac9fc18adad72758d5745d2b4def22c4932ac91adede326cabb))))))
(br 111 (k 7 14 0x484d62ac9bc1939486deb112758a4c36a62bb14aa68936ea63290bb24e464bb1491855d5c24eaf13a186d245219382b97757484919bc54a192791943bb9394269a50d278ac2c12d833366e43a5e4ae4e2629aa7d7bbb89ea572769c9ea6377c792765d77ce9274bd77b995309c3b1dcababccc4e98a5d9324992eb3) (br 91 (k 7 15 0x9ca1edd29531133231a75b2869c93922f434ad2749ca43da624994b332ae9ca9a54cfe4993321e99d0c54e673969c54c793e418ca6492726f4d14b5769c2cc526c264422671a2a81ae869390c35b4cc348e1642cfe254505054a96aa5284995898ac712f3686d9c991414c90d2a13169a2726d2a5299885453264953572169ba6694b23398a8694150907a82a64c52852ebb) (k 7 13 0x156b12749310e49992bb2cc9ea525db0c5994a49b4c9e8a8b0d1394a662ae9bc8d4d2671525ca8a2a27e1694b0e722ed6665c8f5fd371374be42248fe2eeaea2a6739698a5c2c7f4cd29274b163842eae69af6a2a67390958599a3fa669493a58b1e8699))))
(br 80
(br 106 (k 5 8 0xb52a4b71665893a167392561621641ac4b751692c71264da665889b4cc571ac752a96ebf) (br 76 (br 99 (k 7 14 0x16246ce5431bb0746c58a8e3f9122ccb78590746cb75d98b491174ceae4ae0ea19158d8b19cf1cab82ceaf47624979ca861628ad26364550b3160fb9123ab94948636a18d32ce0fab058d5e72a1951224b1454c583e748398a2ec9b5b96652e3c5453d45576254cd23562484a5334874498b81) (k 6 15 0x26c41c893f8de4b92f247074cd3ebb334c50de1fc9b47b2483a663f91eab176b32945994a3692e0f2328f42d1b48a9f44b8da919a49b5dadc25d0748d62559071fd0f5b94ad7)) (br 91 (k 7 14 0x2b2c4c854154482d24211768ac24c9176a931264852e269242cdd45552490648d5625da2a2c4bb24dd41e6b22ed158482d1a509a48bb2446b3159222a5dc24c914b4924d3418e7550481324938a869a66939fc9714ac7588d335e16121114b1324be4d8fd912357739) (k 6 13 0x418bb91aac9317663a7ca518a4f992272b1294c98d96655887ac4b5294ab6b9ec12f3fa164dac48d24c9f5d88da0ebb559072d4a5335a65249541d7e8f))))
(br 73
(br 178
(br 111 (k 6 11 0x20e4bad444936bb2cc4a8fa4092e6293148c973756a46adc35c510b6be13a795f4b53750e49e52455075857582ac45889eb391659aac3748d589562c56aa5) (k 7 14 0x2ec7f14ad312a62917174c55883ea5d232cd1a314a92e74a25d152cf2245efa1af154bd2325cb31734d8289ccc45dc8c975a82a49f999628aa2e85b4dbab70d3105698ff335b9ec27d7613942e42c6a8a9f2969624ebb5b9576b838ac50b295a707))
(br 185
(br 111 (k 6 12 0x131152849336d2868a94a838a998a5454b52b09122a39168d61bc89922642296127124ea890946d4b9aa8698a5ea3a8b4915955c6751e668da128ab744f97713) (br 141 (k 5 8 0x973544ba0ebb2acb306d2d652999234c49741d76b71324a55b2ecbdccd6e2c54a1ec4badd3ed3) (br 106 (k 5 8 0x4bd135dd154b1574bd7625ebb5996e25ebb5fc9c64d574bcb75d9af33) (k 7 15 0x54aec7f34c37427ca999a5f3169a4659a4e4a4b14b83698a46d353125d76b7027e66a9a168bb4caba5d6e7b1235d92e4cd1725da693ac224e69a672197a869928aab8b7a5827ea262b06bcade8aab6bb938b1216a2adda707))))
(br 192
(br 171 (br 133 (k 4 9 0xa5b4cb330d5351d2344d43) (k 6 15 0x2268d86eb27391fd0722cd349ea2adac42b73949d1b224b558d1c98889ad90744d7749ea244d1b9eaec6fa0ec52922c9214ca4644a122ee7315)) (k 6 12 0x1232249cabaa58d38aa4e8ddec42cd39caba8aa369395d54527c69fc49cbf8aa448598a9ea2b21176629bb45))
(br 199
(k 7 14 0x1ab4b5448aa728da4f7b127c6a166b9fc2ecb76f91583a3721129c691285a44cc8a59c8d258551549335c8dd848b6cd53d585314cd514271a132bb30d122133d3142fe624f513a69bb33ac8a5a5c6334c7f2ed6754c8b6b8d32ccc32b659ade1757)
(br 206
(br 171 (br 70 (k 4 7 0x10599a16b714adf46d07) (br 187 (k 4 6 0x4c484a2f7d212b52629ea6aace94dd) (br 161 (k 4 8 0x1bf1549d474f4c534645ccd0b) (br 31 (br 110 (k 2 2 0x2ccc3) (k 6 15 0x52c4b99a3f952b10b964d668a89b91ab683a2f7d0ea388da2e491328a4549564cd3158ee48da0e5116722ccd589aa559595ba46791311ec9741c9b5894ab526705)) (k 5 8 0x21691add2f13342d6e52b7c99a16d541cc9ace354b75a8a9cce0a2acb330dba25))))) (k 6 12 0x3742dd4742cd39ca4e8ddec42cd39c9395ee362ccb737e4e7f2366448d93a4423e5e839be8dc849498b45))
(br 213
(br 171 (k 7 15 0x27a6998a2a4691e57699a9242549c6ab2859aeb72364bd2e3f891adc7f5d8dd1eca5698792dd056ba6422d7b59d765996e619336bb54558ee599ae2c5a7071762c43fadca53b92f49d4742c77bd8ab35c3e912bb45913b393348d0744d66df) (k 6 12 0x7f236b78fe85adc6a96e9712ebf16f4b236839235baecbdb5c5ee3683b4c3748aa528596ef64e5273f8c5489275bd4b4be42df))
(br 220
(br 171 (k 7 14 0xbb2acb3166729950c5da7a62a2a9990952531c6ab22a6b3c8dae2ee16b707f2fc8f619664f5335b9565d9a71b1666b8bf5594b071050fe1b9724d8fc85d75775d93325dae2ed0b61b5425d6e5ed0d699364e9075494a2c5335593141d675d89eacf3949d215a93349d0748d135984badd8adf) (k 6 14 0x14d176459be4be4e69a362ecd33682ccb6df46c85b544a29a9cadcd51b8c32dc5b9b4937b0d39ca2a8d8df93893a134dc69fc3992ea59be41cd55454b5f9a69120ea9a4689a5697a3721))
(br 227
(br 164 (k 7 11 0x4159146c52a0a4686b8923649c6ea6b1bc497444eaea1a0e52d27978c8e3483d64898da64aeaae426f663509376374d23646ef65f492374da5753d2357d376ae6448d90a8b392165f50509541abb1a25d1b49cfe504da37d0b48a8ad5) (k 7 15 0x1395650d44d6750ca8ab36d2a28acc53d1454f6f2ac93352d355153d9097d27a511e48d376722735b50d674f6825654d35539988c41255f0bb55abe5d1c4849734d45d6e528b71c45d58869d0482d45324c5096a9a456521424ba338b7248f62dce2a686e91ab729672978b78d8ab83941415aa4d))
(br 164 (k 7 15 0x14b49cd527c8f1aa3565e4f89f8d92b27d1e83aec152a293ad52649f5daccab1158da4ea58762b6cdc8d2b247a36cd535d8bb85adc13757245456a9073d8bb478c6a2ccd25d6ebf08f2dd075d8bb25e96d714755e3661d574bd6e93a16216b724227ac47783b4c262bb25c38b4d624893e34c9f514915494a2c5566691b51c8dc9d075993d4a4d756493a970b5b846adca92c58adf) (br 38 (br 106 (k 4 8 0x792e2ada9a5ca72acd0505) (br 131 (k 3 4 0x1766fac4ab) (br 141 (k 1 1 0xb7) (br 151 (k 1 1 0xb7) (k 5 15 0x2c4bb314c4b32a6ac298ab2256724f531e687a1534135d39564f246a126ea0ab7))))) (k 7 15 0x20e425be8dac4375be8d97eab30c5aa0ad52166badc626a2546f2625a9146621ab5b132956a4dd346626b66eb52a9a08a9ccd0bac891a0ea1aba14df48aa7a512b2792344aab74137672414b537612311be1242ed56af9747117284d35175b94a37cb71c45d588a1972cca7a86b53415c55920b514c8b541531425aa69)))))))))))
(br 178
(k 6 13 0x43c7b23e86416d65d0b1314bb2f0b12ec1c5291a64a865ba0e712128a98b4d18608d23ca526eaeb14a4abc2cc55b84d91e4b98e59ac4a532431d62599155296e85d25be2c4892755b42d473160e77)
(br 59
(br 185
(k 6 12 0x21662ab63fadc972acb316e35956bf1628596ed330c2c5a634c9b5b84dac4cd294b76b9562dd7e354b734d8749)
(br 192 (k 7 12 0x55c1fea2c189ee5c988dd44ea383ab82aeaf3d48edeb108790734eaf5158d6c4ca5e6aa0f471a6355864f8d5598d741d565f8b1264a52456f151072dd8e2dd8610eb7698b72d5bf0b0a4a42998d9be30cb35ba0ec5) (br 199 (k 7 14 0x4c4dd5dc4c6da6ed4443ea35b186599525f87f1ad6f150d311ebf58913331a66b97e9d236649be5ba0ec51861669ba65715bc2c2a3832627f27b6f21e91a5e43ea35b588993249f294a9132479aac32fc1a71b43eb62b8d634cfe6bade2a2ccc72fc3f962b79484cc6cdf2dd8a2dcb330e1749) (br 206 (br 164 (k 6 13 0x48e0a28b226e8a93f8bf2b8c92fcd637d13151be6a9294f63637d4387a0e30e5e91ac42dd239cad6a6a86839aa2c5bf0b1be2cc7b48d6ec5) (k 6 15 0x4e497a6aa1a12878a548cdd9990f4ceb64cd35a3863ce4c94262a56e7ab115fa88b39e8df0950f8aa667f11551d3dada666ea249aae2b0ab28486b30e430b2f2a8ab241e12c5)) (br 213 (k 7 14 0xab1ba898b34c67a41d1badac483d1c57d05265235bccc4ca0e6f8a92c4915bc54839bf0b06743c7f5ba6e325be83b14354899a6619ac7f27b6f1aa356a35b588d541e8e13238c6c6bb5507166df123634552c6b66b8ae48cd6b78a84cc6c58966df2de5214361abac4add073545bb7e16132b0a9a2e8ce38c6cdf0ce3fadd8b49) (br 220 (k 7 14 0x50ede87aee0bc9d60c57af9273fa6f1522a97a0f472868dac29c9234e531a892f9e8c7a3ac48d9be5bca422a998d9be48d6ec5272839aaa19436fa1f0b0375319ee0c9ee5c9199b30cab9edbca09314e54145ea35b5892f41e8e0c73d8c719b0691956b1226662c4d513955966992726e9623fadd07166df8a8b334c99a6eb723d4321ed541c50d6e69b7e16132588e31b2465aadcdf41d8b57) (br 164 (k 7 15 0x3241ba93a9684a4351c18bbcf6de4bcd520e6ad46b6b10d541d634708b2de7b1c469a6636122bf6aa0e2c49f294c96f8488bc374ea268c24315c6b1a67f5bc542fcc78d838ac5be2c56f290c79ca9aa1a0e6a8b731dbf0b0639669919c718d8b33254d6f87b48d6ec5) (k 7 15 0x109a3ac4b6d445892244cf46f9128dccc5494b151929d314848ab2ccfe2b8c2359134f55b454839ab475886aac51224655ac4899984c90ea6956b741cd51a6df858b12d4c92fcab4e8c4a9b41585514258a3104a936b13156e2de362ae0e505056a934358491c45d2a2993556244884b1cd78a9594258a69))))))))
(br 106 (k 5 10 0x54493d1ca2cf4910c920a9911ea95d96e6b98e48c542dcb331cf2c8afa649230b) (br 166 (k 5 9 0x9ea5290a12bb0ab33adea196f151725296ea1a0e90a130b22ac5) (k 7 15 0x42c5496ebb3142acb32fd43478b92eca92ccc52348a98ac9294b16f862aac2d4a45d98a598fe875b85b92a549771551d0b2c60e5d12f5ba861ecb748e3612158c54a52cc85c8dbe2c60e712dea3891ac49b95991adca5ab89ba52a8a96a2a1e95b7ed616262b7cd335e861135b294dd27a62c8c9e9799aadb158d85b9aeb12ee91ab64aa96bb3165e20b5142d471ba90a0aa0c560e99)))))))))
(br 132
(br 110
(br 80 (k 6 12 0x20e5194ebd2945eaacaf0a362a2a8591f27b1542da6b7324b30c583a36859452ad393254614635c550b2ce51b156ec726697a7210aa724c1251f5190a38b160edb) (br 72 (k 5 15 0x324c336c28ea326c51acd7a648df28d5e46d86639b6c54cca496a63a9c2e2bd24dbf0b20f1f) (br 64 (br 143 (k 4 6 0x31d7f5ad2b2e3071a72f) (br 171 (k 4 6 0xdb19254973152944f56e6fab70b) (k 6 15 0x42ca70d734d524a986187295448dd05725aa4c18e5a9276194a7a99a2a37e16584ea2651246c8941f421465aa9d151329322702112990d589536e2bd))) (br 160 (k 6 9 0xc7292cd23ec52923155e4ae3eb90855c904690af47d727119a8f95e599b62dcb92cda662aa48f882c9) (br 56 (k 6 13 0x892ca6694a5b966265869322a498d3570df30d8a8aabc69c7c5c932648a894ab9326ca8fe445790a15e99a891f4550b649138114a334b9314b330d262cccd294b5314893491557883b4c8930e3f71) (k 7 14 0x30cb3132b5146bd17aa923e5eae4c8852216c25cb244c8825ca1abca92448c926431192850c7c7af442b126495244d944c9935708f4c8f252d26c214a648c93cd8442cc54a6c29ca242f6c2a9d0939324892e65e889b29a1a4d87222f49531431532528f3612c29ca24b0aea9caa7026122a858bd5ce52082a4a64a9266a68519ca26a371))))))
(br 134
(br 171 (k 5 10 0x4bd371ae35d2644ccd470a32dd5f2667a2cd2399a8eaeac449d3783a5e4c9be25d6ec5) (br 164 (k 5 9 0x4bd272c2a0d1cb728687a46b4a8a90d444e54d939a643ea33d16e49d41b0a86c5) (br 87 (k 7 14 0x36a9bcf4c512e59ca497ccc4ca0f5b27a5b93251a0e6fdcc9e98a2ce5250e66ad8df41ee7c70b72665e9c8c5839be50d0737ee7b915f5349a37e52528df5deacafa9a37e524c94341cdfb9e7434cb797a86518c531e0e4f5bf6527a2a4b194ab781) (k 6 12 0x544b9204a920eb120ea68cd354b1247225352f41d7229b474ceda41eb6286b92a4b1b28c51aa9cac70293069a3e5e36cd331e0e31d6e4ca7218e69cf4a6956bb31702a1))))
(br 98
(br 131
(br 176 (k 5 10 0x5455951457a972f50ca8aa6aba9f2149d412a62f656b3cf45995e6faae5b95737) (k 7 15 0x3229528650d63b3aa75b15e5ea9c5eaaf3716b2347958972649411c4b589ab11e4b92a50a2d63c89ab12f442b246a2495747cbd4c895d45354873a487136d16d485652cb595759d42a8a1771255d732f5835bd1547cb94ce14a8ae2908ba2c55f5c4c9624e379))
(br 111
(br 145 (k 4 9 0x5b5794ac4ad43506d6268f25dd2537) (br 138 (k 4 5 0x46ca4a87274a42c6925797b37) (br 89 (k 5 8 0x48af52911a54d842f52942ae39d624b8a5271176ab9264aedea3a5299) (br 61 (k 2 2 0x12697) (k 6 15 0x265610bd1a8a244a6e16d3bac4b92dc932bc48962bdb493d12258da77a132bd252932bf5e214216274260d6f42c93c99295970a97)))))
(br 141 (k 7 15 0xab266b656d6d9ea9e348ab49d5cd0b0238b62c4ac365162468b743dd92449ec8532248b1484ba388b92d6b148491d8843956b12473a27aa0d6cb3456c349085265618a8991447b91899448b12dd2ea110a4c8b18aab62c4992dd6635ca4c8491584b91625ca651226646bd) (br 91 (k 5 8 0x5e5494dc59cf4a99375264659cbc918f659a2b6b1668ad841754f8a8af49e4743) (br 151 (k 6 15 0x5845da1eabb42c98a1c2a5c6997e5dacd231765583ba56c327ca329cab4baee3da4643cbb5995764d854cc5da675b1ed236b84fa5c4bacda699) (k 2 3 0x99c5523))))))
(br 92
(br 164 (k 7 13 0xa0aa3152831f2430b169588c29092f17a8fe457d2894747e82216d734cdb50a0a8f142a0ac212658b4cc78f93937cd5858b1285415862a7910797a569c92b4de1626eada72b1a3861cdd398a8c78fdac5c48538a8224d71214754156236d4290a949aa160a2a0b550737cb637f1a334c335ca0b1a42926d537cfe47ca15195142d379098ebb) (br 188 (k 6 11 0x10746d4d2c290d94a8a6a9ca8453e66a3a869bd5c95ab683abca1a9a535be839615a591415aabd14d28e7293a529ba56a39394adaa147bdabaa6ae3394ae0f1f) (br 194 (k 5 8 0x15d505150c99485ec54a12ef1e53521b290b456af61) (br 200 (k 6 13 0xaf214a12f42f76b1f2436510a5097a4e63e456ca7d2529cb32b8a439d162b4a42b0abaa8a2a508db31d9d579612c5395042672b518f86facd5b48d075e935626cb6d) (br 206 (k 6 11 0xa3a4e99d458917da8dc537167a8b82b8ce53526a9bc84a1a729b937b3b5a4e529d19394df1eccae24a53742e4361) (br 212 (k 6 11 0x284bd5045a4792d505189425e9514e6ca7d1425e9398f91fab9945ed232d56549915ab86ddcc9cd95422168adac6faed5e4ad37504aece63e47d7b6d) (br 218 (k 6 15 0x4c97a55d457166589575412e2a0ce441eca42d07456ae545290a4cd294652d47941464a0a4d272a8d963e4e541485423257b61) (k 7 15 0xa9408a2a88c248c7ca10d58faf42e913732bb572729493982d9420a4d5790a5097a41cc74e63e6355dab93954521b29f45790a5097a4bc9928c51a5f378f90b47eae651923ca0a1b74f48cb55952642ca8c56ae0cab9a56d72fcd331cdb508db2fc4cb1c6faed5e14f332430b2bab15e9074bcbf2bcb3a0a97accb70a3635156ab0ca78ca4d8b1505278397ed327299a562a65edb20e95b1e3f6d))))))))
(br 176
(k 7 12 0x24ebd18e5997ea50e290b34be8f28aaa4548a726cbf648bd264b5334a9448bd334c932842b248938cf45a859a942657685af45dad5a634c8929d7e2ccbb17683946bd1765194e6b95e991765f966ab6684cc1d1b14a5aadca3638a715b4de0e52aed0b6485391249c1db6a1)
(br 182
(k 6 13 0x4560aa0ac47911aa0aa4a084ca72b11e48fb24a0aa52a0fac938cf413d59b4d625a95635d761a69928d7a34d7e6482ce7ab719c2f67a33c6ca3639b6a1)
(br 80
(br 188 (k 6 10 0x29d4d167d1b1ea9ce4712728da5441d1bba8e29ce45372365b8c733421e0eada46b19cab25669b49) (br 194 (k 6 15 0x24eaf96f1f13242c5436e730b10aa90d335d3228899c18ea525375ea0a33f07af95221658b4c5196ec70bed736cee5353946c851ec63adc5235c5b946c736d5634d233d) (br 200 (k 6 11 0x2dc8391252d0d2f1598da5ea1cd435e578f133533025ea6e8dc853917e529b6668a197eb136ccd42825d8e6bc1d1b0b12951f69cbd3214691ac4a551483df67349) (br 206 (k 6 10 0x4dcad8bdc0a6ea8d9c9bb638f20e4d637210c4c1d69d1a6f2b17617e5dac4a92f5ae132af97ab12cab4c550b699434e54d639b749) (k 7 11 0x51b1cd336c599b6455ae63a9c7122a605674ad21d1a54538994a8e22a253d9e73b5236246a650551342a8cbd439a91b90d6c55d35485a64e59a6bcdcc0b2a0ead3294db3350a31cb732abd25ebb0955894e85b5c9eb35321659e899184cabd16924a969a6855129a9ae059516557d5183df67349)))))
(br 62 (k 5 9 0x91122308e24094a32642326833d0d74298e9c932245aa89) (br 56 (k 6 13 0xaf2ecc30a9ce9aaa693426505ceed46b986350bf4859a650a8e44796a94a90887e4465415625494da0922950cd6f85496ad337ccd3252b3d2b620a3aac5214498125469549222267b79) (br 74 (br 188 (k 4 7 0x46d3953420ad5588f248a4349) (k 7 15 0xc9594908c2489642cf04aba3e412241a6a1ac5514860a14ac099b3918449265215351a654cd2e2992b6d55368349162a09229086755dbdb1a63a1eb1484912740e8990f6a2d533693910822c8558622ad62669aaa6d0452e824f702b8a652124692448b1274cd0994e562669ab49484892472247d9385)) (br 188 (k 5 7 0x33437d6240ce54d15b47d055888219505106a2d5) (k 7 15 0x82879235694173a31cbb26cbf328b4a0ad52153926ac4235055f4d55886a41184910b12f6a285a9b2105aa648529339537023097356db533a83a7349a88855352241d1b90cf49c84d83a5fac4914873a3349d2f41e45141562d52685e99a8519a638c290a64a48c3399ee4449d2b50d2f3433d588c24092f46e4385))))))))))))
(br 100
(br 164
(br 141
(br 52 (k 5 10 0x938d349eb65baecdd176d0861588a122cb798a4693a83151633d12748d7e5d9a6c5) (br 94 (k 4 8 0x9ea9cbb314b4952a122a4ea4434e7a94c8531) (br 45 (k 5 10 0x9ea2437cb7488c2a0a42c52742cd3194a0a43ac459a7a5b8b16998aa1) (br 38 (k 5 9 0x1431223156290d9c4e9625dadc62c3ccd093b1e2a58a7a698a3d7c5bd3454aad055d98aa1) (br 31 (k 6 11 0x94a8e9ea244c6be5ba4e69aec4a9129eac45f976699bec51629e96e698a3a8aa0a575f2dc63c9cd35d8d33758aa1) (k 7 12 0x1270c2bb27494ac44e89558aaf4712a2457244c54549a73d1272dd8648ebe48d5295b14dd12727293b1e2a2a67a698b7628a0a8e95d7cb71532734cc55da846e8a262895588612c682988c5909152c53d2951318a5398e5baec62afc5db4d42230b931562388c24f642a09ba4a4dd9881fd8f152fc891aab109dc89273991abb3154231))))))
(br 106
(k 7 14 0x15b48d0b4f48943551534a394e8f96ea8cc46396e5f8b1275a6a10d38f899858ab98f51535415d92321d63272624f5516857793d2c489312443ba9cbf448a8aecd328c91214695c8a72e4a90fe938cd49d8eb320ab7146bf50c545393a284b78597745)
(br 111
(br 83 (k 5 11 0x4bd45242256a350d134a9434acfe50d13978dda29dcab0c5908e2a8a62bd) (k 7 15 0x5888b57a24771f50d1519cb1238a9a41c9b246a5a4e90d7c5da3c85a52a1a8f2b4288753485962852d8bb4a50b5789d5eae42c50a2ed0b2c5360e2bb1fd0b2c47e215894e54d268bb2250b2c4b63ba548a95158461506164e56158b74a692950c9ec9d3721e5bd7d798a8612c5ba162b754646c5))
(br 131 (br 147 (k 6 12 0x50d2334c63ac639966282bb42e46a19a62dcbf34c69aec278914e8f951505762ad62552a2a0d745d9a773) (br 138 (k 5 9 0xa6b129895f53672a0c7c54576a08bb5be625f89ca849cd45a7471b669a8343121699b737) (br 165 (k 4 7 0x27b0b0d38faa69ba862ec9957e1739) (br 144 (k 5 15 0x12b2c73d0afac6bb36e569ea730b56d5754d4f34c69cbd37) (k 6 13 0x91b06335675995133567b1aec26f635de1c23f7b56d635ddbcb716259cb323d7757176bf1375d96eaf17b56e3e254a51e56223f7b56d575d8db2c616d311f42c6b41542b096298a9ea9a86c7))))) (br 91 (k 6 14 0x11f04358c4f3b8b68fc9c455474b2170f2bc2e4771f49ca54a14e962c724e62962bf22a59b4c55d6b5353991a6248d592a5395362abb) (k 7 15 0x4c50b4dd2351498c3ca38bd9ba98d7c875363e65696136bb2c75f13ad39ba864f64629c91d7cab85893cf5156c4d326e938c385c849ea9e711baada9f5115b3767aa8d8533391666e927a686a2a48d34d279c8a9234a1a8cba1630f29b39163273892734cdb3d8b11fc9d34c93a9690aed1f242a34291f1235a6a249cc590aec62b4d332f))))))
(br 94
(br 152 (k 5 9 0x8aa84b30a15b91a4d95256ce2a720e6fa2497a0e5b9be448b920451429529d) (k 6 15 0x374628b9374c299d845ca442c230b7cdb6ed442cca79eaa299a528a8df8593a4cd2942c9d3286fa373d4490737c83913616284de0e91b14a1b6885d857321))
(br 143
(br 148 (k 4 8 0x2b6a6a7a6ece5454bd31) (k 7 15 0x55d4b49d455fd6b58499a2aa2b5493a47072a2af98330cd344e2e10bd0a8442d43911f4892c70a132af95fb39078ba86c25e4ae895188c2b6d445facea16848bac45349a4a90765c9b2fedb9122e2891758e7483889b4a5e576b7615c8c76ece4a99b117444e75898394b31cd36a8a5a7b5f2f6a5a1ca5e3d4d1525b9a6a6e14af993544b7b598689c5e722a7572bebdce66731))
(br 87
(br 156 (br 192 (k 6 14 0x15107f42d4e5f93644ca7334a51b5420d383a265196ea1268b32fc53a84cb3d21645e7a711179edb451915839be5bcc417f0728cdf2de7a94a170d14e14edf589b6dd) (br 178 (k 5 6 0x5845cdb499ab66162b310b75090b448e33d0db58942a8a62dd) (br 206 (k 5 12 0x28c9923ca553a273d2a2bb27a98a4315242a8ca50b2a22ee7a4c62a57e1757) (br 213 (k 5 9 0x42cd330cbb37cb7217072fc5096126d075c97e599bb57) (k 7 15 0x2fc85a536117eb0db45f8b75b51326d42284ca389213ecf4a6ab6839670d1be8396e8bcc437d1730d6253b74a0aa2546c2586da5452f56e622c50b8687d284db2ccbf50e7a6ed5c5f95b868a1b686da84a72fe7a37cb7988a76e8a1cf51527aaeaed0babf1c85a66584b14867a4f72214244cf70ab696155d212c61a29d3d56d159886dac5154a5bbb9))))) (k 6 11 0x284b9315613748b8b7948ab2de624cd0c55a8a1ba9ed1515948c5908a798b7cb318a584c599aa22e459b14dd4f65216f2198cbc93886d0453cf52f4de4252d3d26ea5c566307))
(br 80
(br 185
(k 6 14 0x58952a323c9f162bf29cab1628591253acc5894e62a16b720e97aecdb2ce6996e4c9316a8dd5860f510c55ee360a75db165e246838d24daecb35b92f699b721)
(br 178
(br 144 (k 5 11 0x4f42fe9ab090b9cadc125612154d9ea6e26f3d2e67298c1c9998b2f176539629e98b1b) (br 168 (k 3 6 0x16d266c7a2a87cc52b) (k 7 15 0x46d0f2a6bdaeb152626eadab0897aad951629ea63832870514f4dc28dd4f7822753d4550bdb8dd5b5610db5590e82a9b85d19334f50bc78b7a9858cf56d2e561b3ce407dc2aceab9c88391e51ce7062668ace60b59)))
(br 199
(k 7 13 0x14b46c69ac6a5a4e87a822fe433d17b9ca1f512422ee626ec549ea428aaa2c527290c2c9e8d0cf4dd9c93d42cc5b086ece6a21c49b2a47f2dcb325e8da0e5baecdb9893d5450b29a9c9a44ca9a8bd6e8357)
(br 206
(br 152 (k 5 7 0x243512f25dcf428d079cd1c8918e87a428da9ca9aa2226af15) (k 6 15 0x15783a9b3d4ad370d39ec6d2f0a88fcb7235762cc7734c8f36cb785a2a2c458c2d511216155364576448c75396285cf56d27a58a170d22a58b770339))
(br 213 (k 7 14 0x4ad6d48d7b3750d1459e9bb391854ae7a8698b690cfa8b394ae7abc9ba62d64a3a7b6154434e7a4f6da869074bd8a85a2b210bb52e7290a368acc459d7b3774248cc537499c353da085da7ab3af685ce6c25ed17a889cd849ccf44cc342ed6f6d90844cf55b51cc2a428dccd152ee6357) (br 220 (br 144 (k 5 9 0x24f3d3151542c586722b2b12754d3149986a4757) (k 6 15 0x1151595a662e0b421b6b127abbb0824f615b4dda3ac5a1274a28c755d4530945148d34ccf49e9bb1521b0bc0ce4c527a4e50f4ce6227ab6ac33943d4549e2eb3a5751)) (br 227 (k 6 12 0x8690b49cd39ccf49edb4dd3155114b9ea8ea8a1e54d858acc449cd39e98a8aa17210dd4f54336d6223742314dd2670d4f682a8883b153d16e4cc364251ca98ff332251520e97a365baee6357) (br 171 (k 6 13 0x10d5ed2717f2315399a1e5ec898acc448e6297d449b8c55850d4f50b5b95197a37210c68b9324f4bdd1cbdd4489082956b12270a90ccc6396e5fc545d91e5bc2c7e1466a932c72dcd3a18b142db739) (br 144 (k 4 7 0x4c4939a73d5bc83912c54549c96f0b) (br 152 (k 5 7 0xd32ed5b2973d2a30f1539ec6cadaa2c28d32eea715) (k 7 15 0x224b142d45534a6b12918a2d9d4d45d539ccf46eb14147399e98a85c3445d854ae7a8698b6902dcd36457653a1658ce67abc863ce4b76e98b59162309274497659d539e979184b14f617611aa59c63d4d7b3767351)))))))))))
(br 171
(br 52 (k 6 14 0x4347d22458a5451afcdd3142ed0b27a85acd2a3e9122250b2c73a2757e22a588fb3116489c284e8ae35aba588fb31164989c6da26f2113a58cc49096285e75a927298e15415c98a4c5ba85) (br 45 (k 6 14 0x8a88b8fd5d234b75d8b358cc490a6685d844492a59ab73d374c51bab0a7b41162375124e8638598a77) (br 38 (k 6 10 0x4347d2248596295216dd2fcc512f90a7ac2a82224b117341b0933224a896e46aecb1162449515dace622a50b225ba4cc91a9ab0d058a85) (br 31 (k 6 11 0xdd4844a9bab12250b20e41e42c52429eb0aa08b9506c2136598ca5caec6f97699a241c4ab598715c912b1989ba49d2f4dcd49726e8e2b0d058a85) (br 24 (k 5 8 0x10d2e46288dcf5122fe1a2736d5cc8437d8a45dba3750b410952e53a45533448b72357731) (br 17 (k 6 11 0x9d1f489254dd2fc37e42c516644d7e4c4591c6da2c4bfb085f936449764ecc5615c9374bd41629ba85) (k 7 15 0x1665f92a6eac48912a6ec2c254ab2fe622c8fa44a7483886e0682c513990848ae4b32747d1c4288e28916eae91abb1565f917414ab5c912b1988414ab5cac458a250bb089d224bb176b31625dafe7a225ba4dd2f26e99a7a6e8e2b0d058a85)))))))
(br 98 (k 4 5 0x58499a6e37e7b2125351) (br 110 (k 3 4 0x7194a250b) (br 158 (k 4 7 0xe2989625fa24308e27d0fa95) (k 6 15 0x26e9cc845c8b9144815da5216eb9588548a2957356d4e8b92c46a2e5292ec512c4b3269152c894aec5cac4e24a4fa50c38a6d13311721c53144855ae48958a1761))))))))))
(br 144
(br 80
(br 109 (k 5 10 0x34e7a5253d54d4f4ae1628d4d214712e53d2258b070c55191e9c88f49e672f) (br 99 (k 7 12 0x45572acd344b94a59a645292434d2e59d84c0a92294b1236ae4cd175b8cf39115529724156217c97294b34e56e8522a4b9661a646ac4ab9ca8c69ac6518b1316464f55ba59491474b2c353858c3c2d5131656524b9246599a699166698fab793c1c4d4b7316b64d4c52745fac4a79e84c96ebb64ccd4e6671b) (br 105 (k 7 13 0x10b4cc8baec98a2a9ea934d1334554a5885994b3349c5dc5d0b5b91f3902cd633342e72a327a8a98a275153166e26aa098a98c55512d29ccf62e57d5b1675754d4f85c1cb589a23cb7107a8a657607f4ba0e9928d8a163613150d99cbca4a7255d072aebca929ccf5655d8bd2e53a2f49f62a671b) (k 7 15 0x2648983a7c41d1b4bd4a4f8bb1175dc1d1b4bd6213d58aec9f5a9071238da0eb127d8a46c8dc1d7ad709192a24e0e8a97a991e4be2a6b9a464e44f4ae66bb1062ed3999c6ca8a2a99a8d0f6b922b72bc83a36518935b8b72c45eb12790e3790975bd248962afcb310b2352f46d7653853c1ca34bd7a14983a5e8daecbd5284194f0746c8f35d5641d5e598c52f57ecd))))
(br 76
(br 92 (k 7 13 0x26b694e5b9694654146158a52d044e5ae5b9666199a69a4c314c7b4ae68d94d24d1b2168ac1e8231cca4a60b490c727cc35d94e31e662f2a4a2751628df4cd372a2a4cbe52296a4a570785cb4a4ada3e9795b65a2668598d134a4ca82af445cb36993e5a98eaf) (k 6 13 0xceb0a9eb5cc7334639496ba545e8932f54910891966df1492f67a99c6c5ea5a38c1cadcbcf22cd1b4be522f4935fca4c6e26c52744e5ae619666395f0d))
(br 72
(k 6 12 0x4344a88da25299ea1a98a149383cda48d4b4b5628899ea6286d857518e6697e698c5978c542d15838c52fcd3335338d8af5243caf5beb9)
(br 68
(k 7 14 0x4d52f15e6d90a5e95652a72df12d4ae1662c1c62a6b1b1ae31498a7a62d85be4785d98e62b7d952d546235274d4c5979354f6360dba492a98d4527314334bba492a5ca629eb7c5f9ae62c1c9aa7b1b3895142cc549ca8a6a85a4e62c1c4a98ac2a6395131caa8c3f92a9898a93a6b2f13d62a6b1b4289b20e6fc9ca496b0b4d672b1)
(br 92 (br 141 (k 5 10 0x25ea4a6a506b6c520a565355354196aae498cd5eccc968bdab32d52d39b0af234e9329) (br 111 (k 7 15 0xb0a1a7963d3110d4c4f3731b6628f43ee457d0fa655042ecd22ad295892952d24544ab5897658475655712ad4d8590b948b162cb46296e559a66dabc53d2b5e54985a524b562675b51f62a29a9727d8abd) (br 131 (k 6 10 0x4b5971a76b23c6998e529265593ebb2ae5e96b65cbbb295729b2d2d6b1a8b149ca4ea0a922f4851a6db3166f150afa0a925956153d499c834cd7b0a934b96a570b) (br 91 (br 156 (k 3 3 0x15752432936af) (br 151 (k 3 5 0x12929ccd4ccc5) (k 6 15 0x6698a6197e4d9c4a7ae6619365fa1453d5b434656150599a824169296a634d12b639a65fdacab9265e95f7525aa4a624550b316af61))) (k 5 11 0x2bd490388b518d1ed7336a23f8bb69a4e2cd8b2f))))) (k 7 12 0xe2bcce54111b30cdf388bf30d294297d4167349272ba90a4dd3d16f9d21499a2a9e9e4590dbab95e42ce441c59a8d24e3311499c89bd25592a6a7a6f3983a5f0d22a16a8aad3611be56db18da5eb0d24710bdb0de4f22375b1466facd159492912d2d6eec2ad2ada2a83d84b2c5))))))
(br 148
(br 84
(br 111 (k 6 13 0x25ab72c4b50492147114655ac5ba3757298af45ca62bb2cc2c46b42dba5cb4cdb17a2f52e204ceac2b126428caf38902bd6e834ac4992bd66c5) (k 7 14 0xdd4546bccd45266938925853133aea35cdd314ba5253d2932d5153349ce230cf63750b2f0d397899cbca56b9769912f5c966455ae12f5853d1dd268fa2a85b4dbab72620ca4da4c9d2ed7230cab186b31565897abf2ed8a1124b932bd4b5ae34ca72ac0d21857293455a6b72cdbb1b1866d9ae9e81c56e5a9332d562d36ea1b39))
(br 76
(br 88 (k 7 14 0xca8bb0a46e92d335c1bf9d614894ad72c725444cf4a4b0a2372d2f6d250cbdad86fd0cb746e2a8fb141c53734cb34ce5e4bdae286d75b8a4b4cbd17ad78d8b534cb91163696a46af4af6f86965ace926c32ccdf2e4d79c869973398fb750d) (br 143 (k 1 1 0x139) (k 6 15 0x12f46c30ad248830922acd8569b8a825c561a8cb4690615049196a141a65d9be6b98e61b0905a0922a8d2418f61308e20cad20e2dd6952d0fa38e44610e2ced26a248af4af06b98f6129b5196a1b39)))
(br 72
(k 6 10 0x11b28cbd0922cd151256e51ac41ed266185cadca358b4c95a862f42de5a5eae636c7055ae5465ab6c524af1258a98aea2bcc72f572df)
(br 68
(br 88 (br 156 (k 3 4 0x4f495434619bedd) (br 66 (k 3 4 0x9762b7c4f58b1b) (k 6 15 0xc7133a8b2ebda8693cbc2358a5997a5d827a63510c4795a498ad24916acaf5449e1d050d6c24b4badf0bd5a6c235ce31b))) (k 5 9 0x17a28a72df1468d8bd6f9c415e8fd850d9c8c28114351a72524af214db2f5bf5123731))
(br 64 (k 7 15 0x15e8fa5ab712d47d6f61214a317a9690b1b115628bd6eb7d391316ea0a0d33166693a1eb74bd1b4e5264acbf57879575695445a55db096557662a8a14a8a634d147536d2d2aba37465a89c57a2c34f4dd4316ec736cb8b7c0e589b0e14c52e2b3b0a5454145e9e5c5518986fd85719bb765a4e63eb9) (br 60 (k 7 12 0xb737d1f2f436d2d524ba52a3e428a73149d5e9c496a3f4122a46d26a48d35ea3f311be4b4bd47ec2594bd47e6233b31a4a7a2cd6907b8da875b4558a2964b65eb2a86aca939d1bea48c5968a35ed85ba5948fb753d9c8b7524a34e61ab1) (br 56 (k 7 13 0x6e9ae35e86b7286a314998a7a1258a2f5bb1b2c298a929e8af2f5badf06937cdb6e9aeb09768697f3920a294bdb0949b89654b4a3a831b2c2a5a1a98a6ea3cbc2d6c286d36d21469897e95cbd4d17e4c65ea6adc5e95e5757196a924da56dfa88195a66badc5eb7cc233a32b4cc335cdf15e8f9aedd43672b9) (br 88 (k 7 14 0x25ea1a36c50c597a868d99447a36954f5314344b533979694b4858d8c54f5312e5bf9d0496188f5e8b4aa230a14a55c8454620c842851444550a492b6590928d62899cbe1b6106f98497da5515ca1b7525ab295e214a5b085ca3e7516e691b48fa34d76e816ad335d6e47b74854aa7a3761b39) (k 6 10 0x13937c23c6badc5eb7ec20fa52d86e2610d731cdb37cc2b4aa228d048a8bd8785ec6cdf4bcc20c92f51ed237d2fa88a331)))))))))
(br 98
(k 0 0 0x0)
(br 152
(br 84
(br 88
(br 110 (k 4 7 0x8745c21d174156ed336cbd) (br 134 (k 3 5 0xb52ecbf354c3) (br 68 (k 5 11 0x6b92a599bebb2bca705ab5ca76a9bebd36cbf03ba8daec3) (br 50 (k 5 12 0x854e541235052d42cd175d95e5b9b66197a5397e57c7545d2d1be87a5e8da0ed4af5ae71) (br 44 (k 4 7 0x34cccaf2a4a736d25a4d1aa95) (br 38 (k 4 5 0x187691b661cb54116e6191a95) (br 74 (k 4 7 0x4b4b510ad330cdf36c5ba0ad5) (k 6 15 0x1869b20c26cdf5d96e579b68f2ccbf147cc97f55ca350cb72fe668d9692762a4cd1bbca921e4514b41ead6736d20a16b2d46d15b6ed461966ad91e5397f3d))))))))
(k 7 15 0x959368d92b26d4e3f8df2bd125fccc9d04f995076b9560cad741d6e5997e41db6579ba41c9d69c540c238a4ca8cb5496a97e46d8630da66f95e50aec22ea8aec41576b325daa5e95e5f96e2dd8615e6526c97a74bb699bb1f))
(br 80
(br 92 (br 93 (k 4 8 0x20ed324c8f28cc72ac9f) (k 7 15 0x13634cbf31c9b23c4db54b756e72b1051ce5612148f1a64db54b758cb51b0b734c9b588c73f8c72f4db4e93953ccc6a8db354bf18ecb97e3b1be724e6671f122518714d45393e7f2ddae579660a28bac4a51133fa2e44ca558b54bd699ba1064dadc58a8d8f15)) (br 156 (k 7 12 0x2dcab2bcb32fc545aa83889a8d1a28d6ec71568b98e5faec54d49af8498f287ca85650ed546c8518e1696aa3c1859add1b1eca335487b890734e2ab548528ca22a2aba7a8fadc7b214d3b5444d6aa346e2ed3) (k 7 14 0x46d074bc99a5a8ab54838f647897a0f692d2d2ee4dd36ce220f69d492f26779ba90a7916e1c879b08bb249610d73a429aa2dc8aad224b54d3590f66a90a890d34291555d4b56d1f12447d44a0c6dab49)))
(br 72
(k 6 11 0x21442dd46a9363fa2499a930d3742dd62ada362f4dd2fcdb37c711be3fb562a1624eb4cdd31cdb37e66355074be3eb9)
(br 68
(br 88 (br 154 (k 3 4 0x354695ab151ab1b) (br 70 (k 2 2 0x28cc7) (br 77 (k 5 15 0x5acb54924d5f6a9468daecaf1aabd0976aafcdb30c5d972579b6df) (br 161 (k 4 7 0x30c5c97a5797e619c455) (k 6 15 0x31cc347caf1b663986354952d4a72bcb32f44bdaa9ca0ebf37c5eb6cc3388bf31cab5118641c5ab56a231cab7b))))) (k 6 11 0x8f98e4295e30cdf16adb38d442fdaa6d9be1b6d537ea257a6c1028b5447515e7f1aa9b1ae6d95e6f9c62a2acdb2bcdf31e67431431e62a97a3735))
(br 64
(br 92 (br 143 (k 5 9 0x456998f07534a5b552f0b1699866d98f390d36a96f33) (br 93 (k 5 8 0xd530d512ac3193669a4cc98eaa8dcc356a26f95169cb4af) (br 138 (br 87 (k 1 1 0xdf) (br 94 (k 3 4 0x215893544286271) (k 6 15 0x354711aa9b88a389be8529e5ff1c5a5795465b9d163ab25b8f0752547f9696c34e5b731aa429635712d6a9a41fd0f26db626da693))) (k 6 11 0x35c2f4ab969ba9c85d1c48517ad54e6664cecab12675b034dab2d2a33943d634725a1f9265e95ea7)))) (k 6 13 0xc75ba36479bf3935441672850bd6a906479b66f9ae428d337cd79c9c455e730d1e430cbd3cab2dd))
(br 60
(k 7 13 0x41cb720ebf20c9b266a3b5cc337cdb16e2ddbe5391e599b646d494b51f6197add27299c3435cdb49893968a72c57a0e2525075bb5cbf16549a92d30b138af62a2af335854d50d394beb617a4994ea5a5a99a2c7543e8e24d2d5d89cadc62dbf1b5396997663a5b074be3eb9)
(br 92 (br 143 (k 6 9 0xa8a0ed353463adc53d6e5f8b74d92336e0f39272162d32f4bf1a6db8387f34ca36ac5434daa2fd6f33) (br 93 (k 5 8 0x133545651519ca374909b4d5aa69a4c6a9866f98e354c74d86f91e8b64d5169cb4af) (k 7 15 0x25aa586537434c9b6a96f2da88851164da4d2d0a9c5cab968a21572dc89bb519c84daa339b28b7ada36b11ba18f0726c87d3cbfa490fb989ca9e31e0aa09ba85ab8b0a0ea7b7a4d9fc4a8a52ad0ab10a2a7968d345c6ec6d1343d26294310e24dac49d5e8df57c541fe5ab9aae58455a15622154e35cb14e91b2dcdd26cb334c51b6d26274a7136b15e95f33))) (br 180 (k 6 14 0x1d41bf9d354922f4d720cdb23c5d96b28d1b4bd076996e6dacc8d96e838bb6b9b6bf374d22ccdf2ecbf36c6e89d59b4e7271) (br 172 (k 4 7 0x5d4d53492d644b59ca92952c29c97add) (br 156 (br 110 (k 4 7 0x1335ba3651b4cdb16e8d946c3) (k 7 15 0x1ae699b65f94e491a661cf496a0a5a8d3afc9b15496b5c92952da9e8479dc5b2145b96a694a8d70c9042bc935a832350512352a4d17e619b64a8bc9aa95828db4174a254c729cbf968e430eda26a7a2dc8f37cd54a9646f9b64b44f6a3054a8d38aa9525ad72486b9b6713492d414b52c9942fcb3ab95bc0a930d)) (k 5 9 0x82a550d10a38b32869ba434ddc0e7410e5ecb6a286b5459)))))))))))
(br 143
(br 110 (k 3 4 0xdb31c63c1c89) (br 182 (k 6 11 0x589049796307117589326526c51a0ecb8b11fe9e4db1c69aec24cbb2c5a6bf18e4db0c4d97e2fe0edb2b68a94da79155f936d5) (br 164 (k 6 10 0x5c5a6669c4d520e4d8d30eadb3373a25ebb44d6b328b89d48757c9a4aac44f96e5f9b6669aaa1107288c6c4ae26757d4cabf51) (br 200 (k 6 10 0x334d50db3360e5fed48a9365f9129515158e7418e5a99b0717f5b09b15da897ab73554571ce86aa24fb61) (k 7 13 0x34cb733444b54999a653cbf518cd24cdb838bf5b9326522a2c5365f912951b6669aa26569455072eabdabb5b328bf30cd53ed848a915b09152e297d84ca5f8a5a5ebcb4cbf36c589325bb360e1946d99b072feb691ed4587068b94156cb72643fa5eadd84ca354fba9246a7abeada9a2d57da8b4234ccd36d622fa3cc55072d56956ec39d)))))
(br 150
(br 133 (k 5 10 0x1432876d44c58b8241ee2a8d2445587c1b2655ae24dd53598ab9af4b49d3783ad361) (br 163 (k 6 11 0x1155e4a714969ada9a8a4b4c9b4d60e1a69a9376d8a8b6af2d326d27c29bab1149839baa6d44a1a2b41) (k 7 15 0x48c4091f072b22caaba96a9a04992db59b09490d350c3a566da9ad84a5ab2a49aa6e99a5292b915891348d4d0c7a7a96a9c5ea229f7948d432fb61a0c5454d174de2aa70a934c71b0962a090722ea5a92a9c5489c8d4da894db7acabb)))
(br 164
(br 168 (k 5 11 0x44cbf8aa4683a84839444c81d706afe7595574a228da55747b910b1296bb83df4dd) (br 184 (k 4 6 0xcd31cd5107cf8c73552ec49870b) (br 176 (k 6 13 0x2ed0b4994469a4e5da16a126aa996d57d4349e8e4d57b49f4220f951855dc1ade57d051e4dd51d95b295f50d272deb621c4b9878357cab85ac423d62b796d8a8a16461699) (k 7 14 0x11513ebb1ab0b24e20e66b4d4326d271b3415a655a6a93e868e6742ff6365169d8b6b951a6a196f855b62a6c616454af3630be8ac44e94d26d852fc518a869a869a97e939374728f6f33abea6b0b1b1c2b2a9ac556226a4dac4c22bace89a86ac4e391))))
(br 178 (k 6 14 0x17915bbc95bb6ac45a8510a11e50542ac4a50cd508f2818a99f10a6fb1cad977572d45aa4e8e51d1b142819985296ea185d842376199a177106eac5a1206c351) (br 171 (br 87 (k 3 7 0xb12dcc736cd32fcbb) (br 66 (k 5 13 0x117545c114760d6f56d625da66414529c46144882b5cc331cdb8a97d57ea3612a244c34dd) (br 52 (k 5 10 0x31cdb50e754d574a8db45094758adb85162a8c34dd) (k 7 15 0x1152dad0905376c24cd0bb88dda88c4bca2a206a22949558e74308d331cbf3a83292a3ab4cbf31c35b6d6241cb74e8d7334dd31e2a5da848a95142d151891514a4aac73a5455b1623ac2d150a323d6252aed423f2ba4155db0b3a2d361c28b15461ab69ba0a3699365bac47f1a65b9ae63c2c63c549d2ed424d22a6150d3756d268afd8499a1771544625e5155444c9b6b1ce86bccc6dc2c9d18f152ed425b)))) (k 4 7 0x2d689b1c32a0e4db4c42d46899bedb2fcbb))))))))))))))
  · exact (br 105
(br 153
(br 156 (k 4 6 0x4bca6ab294d3ca48bb6cd4c8f9b35f) (br 93 (k 5 11 0x49a3c5f1bcbf11e8719d7709b2b48f9f8ada9b5cc784e17ca5a9adc9f) (k 6 15 0x1dd07db84e1d99b6c566a9d5c18d67ab16630e948396e6b93cbb9ae83e7c8396e6be1c35c6ecfdec478be3788ebba0e3b9af3f)))
(br 93 (k 7 13 0xfe670ff175dc4d93ad719a5e8b150a5c8b8a51bc509fdae59c515f4a53350e2253f21d3e2b4d71624fa847517a8f98acd4b896a1d66990c34b8979f86c942bd18699385ae4fd57439664fa3c57d41534e245cce47d32478d956d1f5e99307162808528962fd85af4b501508694c507285a2284bd4b529405aeb7) (br 102 (k 6 11 0x12e25d663b9865f96f1f050a5c892963e9325a8b8978fac4525399e8ad9fc0441cb347c7735d62c5) (br 156 (k 7 15 0x54d1356d62a152420f6d534adad883d6f562b57dd095f54d2f18f5bcb98556f065b57d1c2adbc88ba9e9fa635315a5fd367ad92caa49b30117256d3f295b259ca450965505552ab35b6935ce8ade1db71dd072dca2d9d9716f5f4bcadd3e9a1675f5ed674befa53e7b1f) (br 75 (k 7 12 0xb72845f498ea132a117cb9449874bd5b16e59d5cff1f17a89a924984d2049b8f8815ad59adac45e8932f56e2dc8f2f8eb29262a284ca2ebd344b19e94952e529fc045e847d014c94656af5424e8bec5) (br 165 (k 7 12 0x13d2c4c54a5011bf635b2644b8a8aa9db5499e931809694fe52930508ee9f3d8c623d8659c6727d265bd6c639294b5014f69a4f5494bed256d3d5290198858cf4c556e0f830ee2fca36395313d871dd8f47898b1c774f883a4d6f1f) (k 7 14 0xa0a924494d9aa7a624815c53598c7c98909524c99eac4c50ba4695a5e8b9368ad63b649ea932927a98c0494a3eb5ace97cb453d2fdf96743f2e53f5632e871dd7735d07ad92f1b27f0998b90eb3a0e930599fc67a7eac24d0e3b8a16ba0f5bc98770a55fc1e3e22e43a0eb3abe9fa5e931ad1fdb91715b53e7a9aa5a97b6496a7ac51ae8bca42b67e9ea6296c0483c7f4a73)))))))
(br 107
(br 112 (k 7 11 0x16234a8a82d2499a7a4f6532d0fa4c55a5c98abd1a24d52d62962274a498a56a636518b2d4d666850abada2653d0756d7214641a0ab94a92d282a2a6a96db58a5f49dbc97d505054b69213a5ead4a6a8a79194a5cb6622c4bb17e5d95ac52f67ad9) (br 98 (k 6 11 0x14140b644fa852d5249694d6c9425345dc4b2a5152dac8d94b66a9904cd347d4f4ad6c9972665b2919a56a7a089b2ab53d50a924d65a94ac448c97428ad2eca13888925d325ba0ebd) (br 91 (k 6 13 0x55a573328d42609a2bb16f4be66a71422ee66b10a0a6abb28c9d509221764d946a1524ad589a33d2723c972275323aae240962ac949515398284cad25ca95233057b0125a5ea6acba7329) (k 7 14 0x5fac4a7131618c6399061cee651939c1b6454ca39fa46a2a621335348e5a9cc042f4c14296553541b7887265412c5769ccccab97a2aea5cc523534d294d9ca975b6c8b117a1fd42a738eb1a2eb6a26ada96d99e8589565eaec96b3539998aaa7ad94b65335272689814e5b25bd835e498a8a9c94691aae9fc0480a7480ac45eace95a9c27c632ad23398c14294f9cccd377b))))
(br 99
(br 98 (k 7 13 0x15729142609b28d0a11de4651936839825983ea34451ed56990b99a8d92e68212320db3414091f312a11b33525b594c8972eda594a7c4b6b24b45d4f4aa8493d4897225b351734166ac44d956284752dd2e56c6a25c86288b983a46bd) (br 154 (k 7 14 0x1572f42fcc8d55615e5725e54258cc344da22e4b198c7c2e63e2f498c7d6284d942e4d15d96147d79554d1c98b93459a9cccc29c89265425895784cf44b6aa9f8bd4b51f5caf29ea1268ca44c53eb28ba14a98cf51291b6e2273f4c54d13d23c085ca2450972a54c5235d8bf4b69656d4d48e72d9) (br 91 (br 196 (k 5 9 0x404295765893a2f602a110159a5432576358c94ea6c9ea5280962d1) (k 7 15 0x4044ce3e50ae65ee4c8094f58e04cd142589a24a931808bdad992bb23f390b18f97a998b14e82f94aa12c4d15d993604295424d9a2bb334acce6036d13a594c3808c95d962273011633d27333165a6a831fb6f0433eadacca38f9394ae0261c8fe5ca39992d4ce53b3051a84d13257645d624cd314f53980a53a53029c8a14cd3a949812b3393360255d49285622b4bd285775f)) (br 77 (br 196 (k 5 8 0x5f545131c8a92808cb4d262bd1421ed076c94b4e497609a36d) (k 7 13 0x948ff8317a94aec5c97a5cd53a4a62a71b3791064c6a654d325e8989f5871f14a948ea4090e4c95648d7b012eea0aca264bd5da733314e3f9769c939c19715355926460af6024c52d29ec893f414e63e14e80a2e99246bd17b7159455d067a1b23a8fe53a7cbd14f6cb525ca93b70a352a125eaed3999db4405761f5174050a53672364a521c571ecc9ddd412349922ec34e6db97)) (k 7 13 0x2acc30a15293258986ad14a4896a539862e5325595a5d0b2a16fac68992aeda7d14e534ad5b6729d29aa282c57642a72adaa91f5fda256d835e4b1272a2a831f4a69229261d34c92c4bd56662272b127450a1260d945d8c34c6b69cb064e6f2344bb4e666d92123eac2a494298c7eda262b6c7c4e509b6d94a0a72326635b28282a5b334a72e1f465614955e4a4db4a2adad129ab6cc7128d)))))
(br 97
(br 98 (k 7 15 0x5d9fc2142f912bb3f99c3652d3fc5c28ece2b4a33f9671d72ea598152eae669dd772b644e7e344992b4a33b8d92f52d8ba7c172852b4c936885274a30ee49a9239cfccd3d8cd32566a7089589a25c83e9d5934c9658799a6a50f334a6264812e5012e8ce2e4c999a87a64e22d291ac466c04b9518b1264d1204b93da5c4ca6aaca5245c994a56248e122c6024b49d5c89ea144f50aa596d92b7) (br 100 (k 4 6 0xb0a62d947d3d2625267a68972b7) (k 7 15 0x26abb2ae5296282c045b8a6adebf291824b97655e6aafc7c4e97658961405315397219c6f1dc9f0cebf20298a9d1a13db3898d7d674ad0fcb93dc4a9c28c4fbb93db39dc3b97f5712b50531429679cded3629cbf4c44eb44415414b54eaba2eb99ab646893d212ac909d2c044ce5d6e25ab7bdabe3466acd)))
(br 91
(br 93 (k 7 14 0x4fa5d264297a2f64641e1217e022351f60942c5212809014258a53b34ada02202995e559ab858a7a94a02c0a4cd22c5014a4709633d252589c269a487d26a58cf542405491835358c98cce3ed1107629a2538d2246af9f46926d422857ac9) (k 7 15 0xb32d9463394915b5bd2f4ad2691ca5094b8c216ca4a5c60a8d6354e96c50a52f60240901524ad4f672848a74057270b344ba7a2353d47e523848d27b296284ad3946d35054a53d8093d23562d114641d2356cb917d3a5894ec9))
(br 89
(k 6 14 0x974a416ca33bb0e8390e43d2ec50ee4ba0ed126a5591f70884b858acd1c221d8ac90937097a6698a55ca1264a5324bd2b93e047a5dc2d1314c927eeeb38b9132c51c262b250e4f49b324c58394ebb)
(br 85
(k 7 14 0xaba2e53b6453b3441ce63394666b142735b48d316c9a243c67604a33358b350a3ab849a2d0e4ccce83b8483aae8b89e9b2be509412c48baae5290e53a34636c8a76699255c53853ab4a13451a15aa717d5731b64cd9a8cd1326497a450cc4b8677710e8d14f2f10a5097a9f6288f27c364cd5694647a1d7725dc2bb)
(br 83
(k 6 12 0x4d42ba5e252ad2151a2b4859aa94c527c41ca36c88d41c9b315623148d44d3e52afc5d89962b049a96262b34235763f8a32647b62af6c9)
(br 81
(k 6 12 0xe1314c91c25e846963674d9923251741cbd62a1c26cc9439bc709928f18a9710745d67629924792a9f1b2669494c5794f5292ecab97733708b3b153e52862c1d5745d92bf)
(br 79 (k 7 12 0x4cc732476724c772a6b19931373999a46304b9acead9cc9aa2d27070c5c3a5c4a5c29a89358d236293624c9b48f571710721d176c8565326497b070e68993231a1c97127176288392e8bb448bb666a45dc2bb) (br 95 (br 100 (k 4 9 0x22e9b23c8b3045899a7b154e10f6c5) (br 82 (k 4 4 0x1c245d36d126a708f6cd) (br 94 (k 4 8 0x2b44991e732d49d20e9b0e24db14cd) (br 112 (k 6 15 0xd93446131422c8f4f5b21136ccf5334c52943d2662ab497049a1c8f44c9756aecb916a4b5729b17298a464f60e6288f235a24b496db57d41582b1) (k 5 9 0x8d26222f319ab657b1a248d31116d12ed1b5f10748db29b2624db0494a2e43936c5))))) (br 75 (k 4 5 0xe11492271f70b4470942c5) (k 7 15 0x2e4ad69d4a628c56499c7085c92ad926d4a64c5c5cb124d9a29a99262c1c1414a51aa526c226ad52cd458ae5b20899ab657a22ebca62ad2e5c211266ab42f99a9941d8a3844cb15928709b338d98b9a26484693170a2e66ab49b3250e6f1625095741d366891721cb9648fe3466a27a4d9a3172ae6721dc28f)))))))))))))
  · exact (br 96
(br 143
(br 157 (k 6 11 0xa26a8fa6b51c359364b8ea58a94c909f2bcd63f962b71ba598fe06915d364f9ac911fcb15b8e63f) (br 137 (k 6 15 0x514b897fa68a727c8f25d97b5d2ca5e1ca2d9d2316b9caa2a2cdcb5c9c2b88f28f4e4f62f574fc9c9b2689fa80a7f47) (br 147 (k 7 12 0x567f10c971473f92eb303f3fa6cb70ec16ea38868f5993e4d92e531665695e4f94e4d95c4d94e578b751d5b6bd3fb183f2df8623c8129457adcdbc98af23ca751c562dcaf219ac4fa8e2989f2cf4e14ca5bf82e1f829a7a6aa8e4b2951e73) (br 142 (k 6 12 0x505191291fda28ccb4226962e8853c875c18a71d546192a72ccd19e9b658ce457e52a0a3268c3cfd) (br 182 (k 5 9 0x5b99321405252c3194143243f48f2651cdb294c948d4658d234e497ab8610ad6f45) (br 192 (k 5 10 0x24a9fd2d9160d674f4b14144151e28e6b29d46404fd496ae1fd6f45) (br 197 (k 5 10 0x16ba6ae264c85014949ec65050b748d475752e25ede404c214ce65367345) (k 7 14 0x12914796a1e9fa441fe026895a53a9448e5252a0ab916636ca53252351d1e48c7e28e9193d5d1ba539cc52a469724b395195d52c80a4b3928e91a9297ab9392cc9b5bd1452a4648e92aba569ea7e9c85694ea31923f14a64a468f2724ba4757166b7a2ea491b1e2456e8ba8e34e3f2af172dc9cabb47a2e7c9c8a548d476ec39992a3a46aea73a71b65299291a8d572de8b95))))))))
(br 87
(k 7 14 0x102398fa4291e6b234529272391e8b9fc9497a890ba138752449640848cfd0f129b5aaf27214893787d0ec6b28c9122592254ad1574dd2a7f0e637a24b6a713755d1743d2a5187f0ed324492755d3f08d370ec5197c893791e414ca264a322556d122619c8f9f89529d2119cde4fd21ab891a3c6f93a1eb3)
(br 94
(k 6 11 0x9f538d71910f53a7e7d4048793e890812954e8f11e11e91c9d174f844c85294167e4a5013661edd1625394a2952e4d94748ca54f8a72c61ed7252809214950144a32ad)
(br 108
(k 7 13 0x814151920a9b08f3e89b4a86f43c9f10a9b06b37a3d7223c46a6da2a52244a9a251d1e4ad234debe4f890d2c4da5d3909f4cb3b159f88f44cb98ba8c1ccde414c94651e4152e0f2309128f11e7348d3227e8798d234dacc415134d90544d66ab21a3892514d0d4a946b1)
(br 66
(br 171 (k 6 12 0x32689dedab16c8c9af630a3d8d939c9129198f49519bd8754173e8f11e26e5b5393655d7c9da6e9187f17c6f25cb64b505bd85972721b1cfc495053f92e5588f1be976f) (br 157 (k 5 8 0xc99aaa6cfc6ac3c2e8de6487352d0f338a72ac577f22e87d0c35962b7) (br 150 (k 6 11 0x14d2fe5b93e5251d4951f270fe4f83f63d1e68cdc28e9bce54d4951e44efe4fc5cbf94d6a4754797d59ed6a1cfc90a3292a870f) (br 185 (k 4 7 0x2429cad692c9c93c5c49e4b0f) (br 192 (k 5 8 0x1392da68c550d475191b6a5a263c94e2acd64356349) (k 7 14 0x87d0c8f5acb7326d396e4fefe43ed658d1da69aa44d2735c8ea5286cdc92c3e923f27e0cea78788294aa72b53e27d2e5b96c95ab6a589f298ce4fd8743d4ba196e2327a51e566aa32a194721a8ca5691a273f2fe9290d4951e5bc9e93ab15994a7290a3250c89a2b3f35d4715f47b4ebf96f274de939d27a86a3a8ca4221e4f96e9924e92d7c93a87832ae938f))))))
(br 150
(br 45
(br 135 (k 3 7 0xc1a861f8a6b596e97) (br 159 (k 5 9 0x14155c8cc558116353aae8addc9ca2a8cdb490a331311945546374ceabced45) (br 171 (k 1 1 0x115) (k 5 15 0x18f61d476fc94ebdb716ec5a76a3afea1a4b9f9b8a2cdd23bdaceb19476ba7d17))))
(br 31 (k 6 10 0xd541436ec24769a7eca46ba1f214051911e5ad4d9f93f356ce4feae264db9b88f27dae224b18ba1e69) (br 24 (k 5 10 0x23e4e8ba7e87ca50148519129484fe808ae35499448dd3a96269) (br 17 (k 4 7 0x24e53a7c51aaea194f3f24f0f0869faf67f) (br 10 (k 5 9 0x2c6218e67f242892c423d174fc9dc3e524fd0f90893a2a7f68a324d) (k 6 15 0x5fd6f93a4687a7ea1a6e50e7729253012ae4ed579fa1f2110f6aa3a94c644a6926d89745473484fe808b93a8d54488f2ccad589a42c51e53849ec68f0acfe45d3e16226a3d4355e7e25d274561e07))))))
(k 6 11 0xa3b1e6ba7d6757d372528ca428ac3c19d1594a2e272a0a8d1590cfc4a5faa69aa9c9154a493c3422b3fa6a726ba4f210db93a2695a42fda49a490a027e88aa6e7e96c4dcb75f5bc95cfe7757)))))))
(br 146
(br 108 (k 7 14 0x4d427caf47af4c912a19572b126a5e9921668f47d6253172588b123d2a64889a76b132566324ab6e9745895e2bd927119ca69565e89526a6525cab3256648dae44c9d204ab6ea645c8ee4d8c947d0f599ba91bf447ec295a323b8dd479124a88f47d3657a8c5d9225195644c5140566d5) (br 128 (k 6 11 0x16f2475f0cda68cd56d2eb483f2d56691c7cab12743d6f47c9f4b8b92b4cd49d1242646bd246a2a825169b2d24659956af) (br 100 (k 6 11 0x11d44c4796f2711e9ba2f571366e9673b1364c847c9ebe51ede9d93b9b9dc23d4e5c8a70ee9ea8dba42529144b9245412c646224571dcb129c7f59c7c49d198a9fa4847144ccd59956af) (k 7 15 0x1623a932a88e240a15491322dcb4b8a829ac7c4ca6a1028925d155e91f43cb92b4d71ae87c548fa1eb358c84569666b887a6e91af51f4ed73292be2c4812357d474b7ca4d516e3e558449728113256a442b513211724495ab15e85697a8f12747b5d3717c6f162489135f0b14870a1d8b7b79ab1f3b8b12744cb35150bd4492291a2aad2cd5f09147af93e51efe578a1da5152ce1e1136956e2f19))))
(br 126
(br 104 (k 7 15 0x57aaf21272a5cb55d2af1f2732b11eaf95e4253d8f86ccb52b49e7e4351335d0f45d1dc990d45d2d4770abb91744d0f47ed227f2744d1747c9da831dad9b4478af55ca0b652d9f8aaa1a9ee4c9e9d56715eb7939474fd094e53d8fc8c9ea7686a8689a6a95a464d52ba3a2e879212653d27693cd63e26a9996b7442a769689d6c95e264b926c9d8f92d4761eb3) (br 100 (k 6 9 0x29c4c90ab323e3b90a1c54121532584511c51f22e8fc854add1ba9195e538b159c3426c5b8f8d2294b32c50ab9) (br 108 (k 6 11 0x14120493a1e2552b43d666bc0451887a6485255665d90113695d0444cc240d854add10213e792157a5849ac054a82ae46ab0230a02b0c3425b614ad724a8eeb1) (br 88 (k 6 8 0x2cc59a550d12d2f51f918a72dca323d4a2150f47d66ad0850fe728084d1a4852f65627f2d2f4a62955ab9) (k 7 14 0x14a59ab48fa92dd2f42bd1f84892ac8af9c856c7c3f8ae539dcaf2f53247caf2f4b257cd71331f524bd308d7354bd2b4d213257a9416d3257ad452966ad354bd3896f57cd72529ac7c34d242654a5acb4f3012c2a891f4ad024ec4fa7f2d2f44da5656c7e42585510a72f5614ae7e6b92b5863f21a489da928fc8494d8430a52812528ed467220a4087e2dc7cbd84834a6529295592f602b9)))))
(br 106
(br 108 (k 5 8 0x714dc64938994148759c0459c3426d1943e0246501274e24092295) (br 128 (br 94 (k 3 4 0x47d2752d0f) (k 6 15 0x4e54b514bfabe9cc9c3f8de544752dd1e0b7a4c9d354671e7716d0f2525a8524db394152b4a53517c3ca969a4b8ad2d4b729497ad8d159868933394dd05465294d6471f)) (k 7 15 0x11513b1d23ea895138ae243d1f16c854082ee7ea5a2b5750da31911913b1522b0568d24408a52cd231232dc7442c550d68ce44b5735253b47da32914a8f90a9108156840ab6761c4814ed2a54561a486b2ec6d2dcab146a52768f976ad275a24ed1f4897b0912244c21f1d2350d4493aa313abb2dcab68844a6cab2dca54a8a5255661499fa6ec7a4e77051c65123694a59c7d4ec9)))
(br 91
(br 161
(k 6 11 0x25a9db0f372deb19fca3a3d570b6478d6af13ed791e57c5c9b8338de4fe4c2725e76429199695f0f)
(br 156
(br 87 (k 4 10 0x14b011375bd570fe47c5d271bd4a91a2ad1) (k 7 15 0x1274dd1711942d5c3f91e4fcb44fa4f3b26e938fc4dda25693b49c8a92f174f96c29296cdede2955b48cb3939dc195a25ca122c42826993e469fc6d2d90ad10b6b9528654ac8edbc8cd5e460feb94b8433262b52d671f))
(br 176 (k 6 9 0x8ba332d4ec49d473ba3ca3a2e42dbc64565528909756552d671f11568abc808b325e3e47cb64850f4293b52d471a284a031f3b88ab45094055f4d) (br 181 (k 6 13 0x16f59c96a4284c9c5464eb1ad2a4a5290a1280c7c80c3c345094f64e87abc1a2a4a02774b4859ba8e19296a0327474a0a92b1a8e95a7b098f84064e8ea5b37c7863e6e8fb455f57) (br 186 (k 6 11 0x5bd0f1478490f8095b90c7c52e3e8796c49d4b8f9dc852128fa4287cec4251568abc8b8b2a16de216fe4845ca934529ac2966b4c251d1671948e3e14a8ab455f57) (br 191 (k 5 11 0x3451515e8fc248496701464525591772d4d529434b4a9294c55a247caf84a034d) (br 166 (k 7 13 0x2154b0d126e4f494ec80d1d170b12d6428ea521ba68dbd492e43b14612514cd5b50980c7c4b5294351568a4247e1280a7c5c8ad84a030f052922770ec8f08f588ea3fcdcb7efc2dc5c848ca91c7da2af) (br 87 (k 3 4 0x1010de8ab446894723) (br 199 (k 4 7 0x9bacf2752c93d1c47c5d3b) (k 6 15 0x14122a8ea5a42cdd3b2e29dd1d171496895a282a3ae3094b501485bab491d4645fad856ad30936895ae49b4b88e97464f0695d954b598a0a6f094b6471f))))))))))
(br 86
(br 156 (k 7 13 0x16d4327c6728c19e7ea3a4e6f1159a927379663f1154157268a028ccb4b7a6ea38de485192cd15af9194b5659f86750c3f1be767714a5c9a2598669451e5134d48cb32fa66a96025153b8c9415bc1969b0184c7c47e42689128c8378f2a51b4895ca1449d1f27e8bc653247e52908812950524e9914b1780852a2a6b1fc9d265a2af) (br 171 (k 6 10 0x11f5cab32122b41282a2a7a9da6a908b55be3f0924284c044267eb785daf4854b57d5451e2153b3795f43) (br 176 (k 6 13 0x4256d9f93ebd43c87abc87cb53b04c9ba8aae4af90a0a86a82435156891f21f2d2f6025cd3b47e134d) (br 181 (k 6 11 0x52c84cfcd72130f51c2253f43c8fae559908acb44b982a1a51d795660243c57a1ebd5cc80c7e134d) (br 186 (k 5 9 0x109202bd25228cb9908a548d3d51e131f59484a82908cf3b08cc3d1751e7651d0f4fd7a4255f43) (br 191 (k 4 6 0x82b4489ab293c0493a565ea3f0927f19) (br 161 (k 5 9 0x4267ea393e4651587af49fa1f2d11987cec43e1268a02af) (k 6 15 0x20284c7c4faf422eb990a8247caf68844e531f5bc6f27c772f4af5660215f01564bb45612a308fc850d5ca8247da215e94d15135660243d73202a3c7cbd84a3c8097a9d98135d0f51d734ee1267))))))))
(br 81
(br 166
(br 156 (k 6 13 0x86a92c2a24a2cac425294b67e1b337b7aae4debe56447a95358ba8e14aa3c753b485098fb4447d3f23c796884b8cb1f5be029b1729ea1a8092a4e99aa7) (br 135 (k 3 5 0x12d475152c509) (k 5 15 0x5bd8757c2f4af90a46a2a6e9ea6a28b2196915948d98694984cfc6caca9dc5d47)))
(br 171
(k 7 13 0xaea7ab2a6a96a2a84cfd6f23a96a02afcdd4708fc85512047164a12465b23360223a84a0337109296b6b4a471f14a8ac5c9aab296a128ccfda220a8aa8a84a769d1b49aab23edb49fa3f2d06f429238fc75721925c9633f56c589731525d4f39)
(br 176 (k 7 12 0x4b5154245e959a5992b28d157cfc57a7717276505652165a57c3d4715b8fabe8ba8eb492d4a5099f91d4254745e2a4ec9ba32c38b68bcb44b94a9fc7c4eb657223e47a959325c95cfd154d886a333f1728fa8e9bd6c974554f39) (br 181 (k 5 8 0x61c9694594a2a2be133f25a8ea1280c3c95d1c4f95ebf92356e3e47ebe58d099fa8f39) (br 186 (k 6 12 0x45587405091194a5b2c7a92b297b3f1155a4dd9d9374295e5ec3c58a02b29a24d97b1751c90aa2a0a0214a9ac7d4728f5b21b3f22ea39b3156884dced5f4754747d720b19fced4923caf47d4f39) (br 191 (k 6 11 0x11526b3f57c8ecdd1751c3448929c82a6e7e20b3f368a5c7d5f45d472573f11e9b52853c7d6f57d3fad8b6ab33f5bd5f13668d1c6cc5e2b39) (br 196 (k 6 13 0x25add2df150db6c929a497a2c65a424d157cfc87d1c9fa2a4bc5c15e2b90d33532a4b4440aa2b930e9b9f85ccfede0d94eda2a49722c4b953cfebe4048eb449723ab929e3e14f3f25cb7c562f39) (br 156 (br 83 (k 5 10 0xb112a869125c99a58cfc9fabea3a3f5b1723791e9710a4795f15) (k 7 15 0x27e8fb2e8922e9fc648fcaca5b7e21a990566c91aab4a4ad8eea5ced499f90d4a48ecdede162af524d94eebe57c47cfd158b93b3668e26b5b5a53f0ca95a83238fb4451d5f23d4ac992e91a2a1949bd04c5b0eb7cac8ba82a89a240c567e9b)) (k 6 15 0x11517b3f57c96d1d17203371292f67e8ba8e25cdd879c44d4acca67e4766ea391d4661e85084ca53556565344688be7e8ba8e2789d97ab908ed14f93b4b4692f61e27e87a6e3ba9d5e99)))))))))
(br 102 (k 5 10 0x27e8ba3ea2c64b143410eaf294b65d8f21dd56d114e5590e95176539569b) (br 157 (k 4 7 0x13f2bc9a9923f10d51d4e599ae6728f43) (br 168 (k 6 12 0x4f91d589668c91a69956d11628cad496abe9f91d0c4694663e4646534d0ab923a82b2436e1a94a0ad9) (br 58 (k 6 13 0x40509324b52b2224fa8e886b248ea1b4152b44849098f8478a6319363bd7c5793839d7c3f2166e2168eb32024e99242a9c2423f8f88f3490ab9) (br 201 (br 36 (k 5 9 0x2027d172539ae59a748d1726891b4d1a28c9ae5cc750d) (k 7 15 0x770a73fa14d90bc4f0b13ba2e6ca3c9ba4e8b94e59abc474a24670ab7a2e276031f15990a0a86a129a94143632948af365299b91d4d529465092db018f84f956d12e62e55d176b97c57a7e2e6468a87f0bcaf23d4a5996f57d4323f5710f3735c6c95f172f81c9fa465285719c875988ccfd6f48d4357c48d358fd5d3735c9fc5cbe1d)) (k 7 15 0x2bec789b8f9379f95f571b257a3c2069aad94a8adfc2e562295a240a0250c3391ea1cfd6f57d5735d1711e29aaf1f2f92726a919b7576eda750d6b038892cca51a25c94a5f0e89ad353f16a57c8c3467e9b9aea54549fa4e8facc67a9)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 0 := hmem (143, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, true), (111, false), (141, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 142 = 0 := hmem (142, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, true), (99, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1.main
