import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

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
    ClosedState 115 238 (0x20040400000000000000000000000000, 0x1048249ffa0000000000000000000000000000) := by
  exact (br 145
(br 107
(br 128
(br 159
(br 93 (k 6 8 0x23349494bd2322fd2fa891b4359a32e4a63047aae922d8ee57e06571321b5655597a1b47fa98992acbde895149ce12ae1a93) (br 73 (k 7 15 0x13abf3341d6be4cb04cb2e44baf4275469392eab15f3853b5f99a28d2725c675593b1d499608cd535726586744d7b8b172609574cd7a4cd561c29dafc993349392e33aaca6ae44cb04cb266bdc5f449d9c24c9132fd7a13aa34cc9755f0c558e132cc15448d26e9a384d132cc15448d26ef249cb9228b92d8e30d06d4b8bf2e4cb3fa6753) (br 153 (k 5 9 0x4ec9b2764fa8c5e8fc4fa5e4b32c27e069d95c4d93e51a6edb09d2c4b531e9231d7a65a76ab) (k 7 15 0x398994ec9e5f98e9b28c4b97b2d6365198eab2be9d8cc31d56308fc4da4e5592c46a32a9b6c558894d99651a7c1f8462d8a13b8c7c78a349c5b31e92146b52e4bf818385474749e765729a9d93ba38bf31ccbaf8b131cb932d3e57c3631cbf198cd31ccb13eb91f8bf1729d9969f258b1334b931cbf2b86096aa323c4fa5cafafcc717e519cc4ba0ccb318c131ccb2e4bf70ca6d4db67f))))
(br 151
(k 6 10 0x16a5349d4dd47090bd67d3984aec55d395b8b7bd9654f63221aa0a7298d349ccf5c31b16e4f873499961246d2d57663d572729aa7a4a32d572eca38c93d535578d94d4f5255061b33)
(br 167
(br 141 (k 5 8 0xee6593350aacd3b2a992b22dd9a5897ebd2ceb6a874d063c7aa6b3a06e1) (br 161 (k 1 1 0x127) (br 166 (k 5 7 0x4ec4c6c631eae54e670928270abe5766b03133af93d9a96f15) (br 181 (k 4 6 0x15355cc721b2722a9aa9258e7a55e7703) (k 7 15 0x40c8197b330fe70b2c3860663ac6a326693adc8caeebc96e36cb15e9374c4ea4cb2a4cdc24ce775713d4d55d81b0e6390331e4e40e66465310b747cd6afa72caa09279ba6240d73998932dcdbabe4c8c9354f6064c6138909f93a064c6664249aa6e9dc0cb736eaf7f)))))
(br 155 (k 6 10 0x9b31cbb40d270d6a38ae99a7c4ef1e7f1561fd364f9272dca4b06a3b870a68dfc81ac6a396330c8326cfeab98e13f0331d5736cab9988f2ac9b1fd775f) (br 171 (k 7 14 0x995353b29b472378f2dc51d7744903455368c9a22c4a3464cd26383206db44f1e334db6ed5944f5e40cdb13668a338fcfa3c38b1ebc931147333a84daa7395053320699add5134e61aa735a691b49d337091b31d034cc935e86dcce76bf17b63e4e564bf36ccba8f915d4499962f97f83818bf255135d87b32c8326cc32ed8f5f) (br 175 (k 5 8 0x99b1c9c9599ea77030b59d935ba8cb362bda670319b199cc9d53) (br 179 (k 5 8 0x1196154d266638b793afc998bd60cab4ecbf63e4e9f) (br 187 (k 3 4 0x2669f5fcbf) (k 7 15 0x24e89e558316289af493aacb1a068d9832baaaded735acd3b3ac4b26b5d8d3b93e3c5192e1fd1963840f4e3796f634e56b4cd3b51cada72b5e7e4e2ca5ec6f1ebf2aaaeaa62fc7f8d939605594ee065ec9ac0c51ef62793b81afc2ad3b588975fa26aca7e4f7f)))))))))
(br 138
(br 104 (k 7 15 0x54549504755344e852a746d435622c48221aa0ac49e4e4ba2ae99d3d27358b15a509465393ce0c4f8754ecab58d9c50939af8ea5b50da68a6d2551464a6a1b414e70649d3fe4849a7681a5ab9232712329397f764e45097286c675a464710e29b2dece1d53912da4b1636aac9cd7f3ebf14da4a86a8a324fd7d536733d0abc9d352a6928c9355367313) (br 132 (k 6 11 0x2e4612a42fd5936ea2911c4af8a23aa9ab9aca5ea042be28a9a4297ab9408e3811725e94d2acbd56912545255661a5a692b10a7e0cab5361a5686691a4e9d4bd2ae3341) (br 140 (br 96 (k 6 15 0x50c86d5d272b29ca7aa4aca2b9653091244d3d335775f2aeb2a92818b4284fe308d6510fa2ea7a669d49993f53d4669d0dab98f3b2ae9998ebd) (k 6 10 0x2f451977214db28d735114a5f4db2b4cd2f573410aea38a3498cb2dcb93f8a325c5597a9d1fcaca7a75d08aba9f356543f8eabcd676228c9e9fc75276820fea0b357559d594f44293663a8ea2a1)) (k 6 10 0xa12a325152a8c34b907d92a92a69254f4615091226f5f0c6afa77432dabca7f3515a49adca95cce49d))))
(br 88
(br 132 (br 153 (k 6 12 0xc7a4eac3108c4d16c28d0a268b77355ca0931a4ae6aba4c434c6a08ea36e9a4953270c0c56972bd) (k 7 15 0xc649b5ea0d25032f4534d64beb64fd2721aa6d5d264d42fe1a5cd06065f535a48ad50493ae57b51156d7adaa084ea644eaac86d7d4da88b95057b6514626f4d564929a37d504b9a48a49d4e1269492d94d1d4992aeca2aaa689aa8d25812ae40dcc3a93255d950a16e5db844daac994994d4e541818892e57b47)) (k 7 15 0x565c29ca631b27f1318303276a8a9a4c8a7a0e5fd2428a5a4be83332935b2933d13da0de4283499ee044f6fadcb4aaa8ca4ce8296d44aaaa2968bf9e92dadd65c20b5a6a7b5115151aae9998f4168899a76b56454146c53dc29dcb6630d))
(br 78
(br 146 (k 4 9 0x50932c8a833d544547433342531) (k 7 15 0x892b531206d15e44cd944495a989a3332061c268d249340d765ed1cb3a36b4913a2868942a31e444afccd4c45fd16661a298cceca2672f59cbf11250b36a21a240d3b2f5c25d56b4e52f17a9d8ed424c8bd4ed076d16b514cd6055150a824c8754eda227f694e5c349142cb272a2c4e7b19))
(br 158 (br 146 (k 2 3 0x609c2bb) (k 6 15 0x5245f20dbebc9971910344ccb525c268860934e13449920683182a89a270d24a09c2cb28b138c94932c60d967227ee12a5413466a2da89c64cb98aec0ca95aedc260a772d)) (br 68 (br 140 (k 5 7 0xbf28ccd5150d1829889655860ae4cb49ccc658ad2f4cd0935e957654357747) (br 80 (k 0 0 0x0) (k 6 15 0x99b84b4a365acc4709a2988e110332d333189b2587923526214c755e0c4f26a98996650ad436a240a6270cacbd5dc2499aa32d))) (br 93 (br 140 (k 6 11 0xc12a4d10cd4990a65a0699984a4a4a1c4dfa29d4868ad5197e89de42ada24be82988b759cad1beb1aad5f2f68f6509925cd6198829288d2b50d518992e59a2d4ad2ad7f51) (k 7 14 0x99292a6a662fea2e1282a8b4463a668dcc41a48540cea3095f41c6697f0332c9a9c349a897a1c34932cbdbc8852e486aa486a64bdb292f2fc93a4cc312642aacbdad85f1565e94667091326093370aa32d262a0982385093a93138509bc909c68e1998c1386a325)) (k 6 11 0xbf708a33366268c343a8cd2d81b4fe2d8e6cd4bce228d7b4fc9f6f85e95a688e292afef31925e5f8cb1b443518714c59b09))))))))
(br 111
(br 138
(br 132 (k 6 15 0x2dc9f408ea5d8c2b91c421a515c9939121a5ca441d4bb5cd04214bd5c912b108ca2499408e2c8922a096d50562ad28289962b316e5f8512af223a856e456253626d1) (k 7 12 0x49c66a4a86ae46687f4d4b726b3b16e9ad657289ce42859a4364e89850912cda88a59c82c6926d5454117e5bb355d43572c917215ab9645629ea4e4e56989b446097e15a575dc972dd466d85c9663392e63a844b96ec1668bf36c31d42c8a82a8b364e2b2a4d5c9ec9e2719))
(br 134
(k 6 11 0x569a22ccad5fb84a516ea34bcbbb164c4c9938b32b56ecd12d14693215497096552612898e11461d48b55a14a898c5b27d135caec97)
(br 132
(br 143 (k 6 10 0x3847096e54c9531099385671929a9d9c23f4a92928cb84b126566950b159976518e12b89dafcbd28cbb4993b5bab44dd4d4ec993f87f2dcea28c972fd125dae42c70638475c88e197a26d1) (br 93 (k 5 9 0x59a8f072dc24d7e529723453134d9456eca772822fcd12e68e2e53131ab693295a8d2456d5abd) (br 173 (k 4 6 0xd1cf8e126d25032ae9d97a81a9351) (k 7 15 0x5f537206a49fcb6a4aa4aa6bea4c5f54d56541a4a6252541aa8932f64b4717a81e5ca49a25ee3440d4d27755a4a722f64a494d1745491a256df6a3832765ea9229b4929b394c68f790bd0ca64d464a5c9a298a82aadbc4492a19aa6d44fd10a4d40cbd5c94d545a365))))
(br 140 (br 137 (k 3 5 0x595772731d57) (br 79 (k 0 0 0x0) (br 92 (k 4 5 0x2245e9d4429fa8f95abb) (br 93 (k 3 6 0x23e49d1c7749cb7) (br 143 (k 5 11 0x2765eaa4c92849915a13a3a93144a6ab32859a5567a978aba4c6b1d450a257ee1) (k 6 15 0x2dc1892a5419eaad3b2f5252673550912545924ca745ba4e266cd2d4bd15ab728d3a4482dcb52f5419ea768ee1)))))) (k 7 15 0x2cc712556244b84b905c923514ce629ec1c40dc29394a9d2ec1a331324e183c7c9ea6255c689773731e3f130709929399a8a384c92e449cce3611b545c29c92264a76b19e8b95d93a1c25c9b74531cbb5052d8fa062731f19cc74f62725)))))
(br 99
(br 143
(br 137 (k 6 8 0x424b6cc52d2db152728aa6e98c0480a9296a4aa2a63352aa989824c53d6c931346124dd3f27cc34d602fd) (br 132 (br 109 (k 4 8 0x13a4f97e5e96a5ba6ccb) (k 7 15 0x3f4ad27cbd2dc4f96e2654615a95449222e8f37516e2764cab4b32ecb74a8a0a54822cc7ea8c9e2e8d1245413cd9c1365dd7c7e4649b1fc9d9d97a2729fa837d5453b494c6bf09b5ed1944932465923256ecd13b27ea22b56e7e97ab1)) (k 7 14 0x1a2609325453941cfd9d97a18cdb1453b2f66258d513f47ecfd572f58641ca0a645153d448c24ea859b194b44ce6266c942ba56a6c7d9c9fa488a4cc5251e45bce53f4659a19a98ce58701046536a314abf36cb1244c39d850c64b14059b15)))
(br 131
(k 6 15 0x1250691cd498490a6694299a5a929fab12325293248a4a58cf4989621dd09649a2bb09f2757e658bf53d6617e5ea7c5f98cdb4d9274cc5697a58c252d495224654ad9)
(br 155
(k 7 12 0x4dc9d3b30db30d0d999986287493664e28cb127a58c9cc329ecd8dc0449e02fd26a98847a7e4fce49393f314d60255c6ccfe1b1324e6d962668d989846c4cb79cc542c545218fe8aab62ed1529e4fd1d33a492759d1328c51a6c952ae8d946b36c87f0c74f27e762b57a226d94559709)
(br 147
(br 128 (k 7 13 0x44cbf334284d9b787526cbba78635f93e1ecbb1f8a3831625f99a1e452936bf33484922b131939424ea4f49533438ac6bf1fd7c9a9598686f27cc3898a14a89158a64c9ad67e9365b866b2c772148ca8452b64c34e868d24d92c699a84cb19a58e3c322fc8999acb16266a848a46d6b2dccb59aac899965089b424915f830a859a28562bd) (br 138 (k 6 11 0xbf4f5a233491588bf1fcdb2c5834916260d64304a12c692d915a68c24344a1a4aca2eeb264c9d2ecc7acea4d5ea3190d1a499741) (k 7 15 0x6c89ab66631304a9a3494cd3b2f56232cbd5d85757e58a27312273529b496cc252d2a2689315253b849596049b1f4c344d0916289cc453e8ea8ab7496c86ccc5511b2bad24d19e8a136666324d15dc342dd4265abe4ca765e8ab4249932cbd5d89eaea9d998a4ab6bf15ba1b6ccb1565ec4db319)))
(br 167
(k 7 14 0x84cc5414f545405134b4b7a671546480ab689996fd0a6dbe2aae93b84a5b4317a968c966a8a2f6131b142969b24fa76405151b25ea7719b7880dbc8619a61e9c80a12a0a934d202a893a8ae548a8e658cecfe1b26193e991a2ab534bd5d866c6535546673f)
(br 171
(k 7 14 0x11330c9d9fc30cde5f18640489275332ef2ae5b062ecb15e913a6a3c26e12a2945b18a3334db61a775f21266a8a426c62f6ee50d19898adc54b19dafc449154e5b21b7156acfe4558d4eaca456a25456244c436ae022ee61a7689c54b1aee89c04b1a394530d76426673f)
(br 175 (k 6 12 0x22a6695c8a9fc66ac53d162bb4ccbbac62f4cb84c046c91543519669435d458c950d3f676989394c4fd5768a36ca3334244812c57a9dafc62d6326db29da548f1b24d9869dab4a4b461347) (br 179 (k 6 10 0x17b09212cd2673b0acaab193f509b7c4c6c9015d8cb3fa8e364cb2f612424a197b014659a25a5eaec89b65862c5339dcfc51d438c8a3a66adaf53b8499abf) (br 183 (br 163 (k 5 9 0x4ed1503fce51580a624c6871313b9ca4aa1c648ca862b57a5ba7709) (k 5 15 0x434b13248a9652eccb3652d495159cab25663313514a8976999136c9195ec246cb0c89a4b3b)) (br 187 (k 6 9 0x13313665b2e60d3347a7c92996a1a7699afc44d156ca5a9d9753f53ba399569c632acbd5d97546e673f) (br 195 (k 6 11 0x30c7b21217e769f31e9d9011f93e22715365012c68e11f4728a9fcb88dd1d435acae3354530d135da673f) (br 159 (k 7 15 0x14530d1358c3193e3351330cde29309c78d94b4bdbd901b1aec6c9625d913808bb5762ba713d544d95952d19d7629b1330f2e4047bb199758f1657101454bb5ecbdc6d36a892546cbd8c85ec4cc3515fb470c966a13331474cdc7b9cec515776b) (k 5 9 0x4b458a7c8493f7b2333346c8499aa288c936a323c8cb2ec64551917a8f32e6617b0933636bf)))))))))))))
(br 131
(br 109
(k 6 13 0x424cd29486a4a8494ad9182505354b63e8ca7a4e9092944fae5b303262609929aa82968284b53f92ebf32cb356ccb8aec1ab69f6c8fd4667a4253b27)
(br 101 (k 7 12 0xfe97b84913252513e08b93a36bf498e1324a14c4fd4942fdc25ca36935bccc93a0624437ae4a54f89f5bc931bd574bb642fccd19a4fcf5354952d3f60608cd3c5f4ecfeb799c7c4a97e23e9f25d7257c995299abb) (br 91 (k 5 9 0x12756d1b51c22d2627a3624e9da4cff332329d47c424b14d899cbcb147da2bb) (br 89 (k 7 15 0x9b24cca9314d8fa0fa952c4795c94a9f1264d99a8f1b2a285dd24b14495a688b2d25795b45dadb558c8e19e9099a94d2acbd4ed1998a5a1c2b10977094968d36d91b39129abb1b25ddfc5ddb61a0c12857f5b6628489a9b1f42852a9eada8fb84a57e8bb22c9746c55c253b334574cd998938db864abf) (br 85 (k 6 13 0x67ce68d8fe5bc7f45a4e245093453b3316f99aae59c9f939254f606b10855f95a5dc6712681a3d2753c7f25c9f5c849a5abf1fc773999a262bf3054abb) (br 95 (br 93 (k 6 13 0x26284e3c98ddd2f27c7fc198c1fb1e97896c9d3f4d0e6929fa3f93f5f1635ad4355d5f4d95fbb8e63f86725d3e5714549ebe2e4ea21a96c9e9a93) (br 143 (k 4 7 0x4991e4bcfe4f87333ccc5c99b03) (k 7 15 0x12714d4ed16478fe398ae4f9273d8939cc398dc4293d1b17aa69579da4e8b0de979fd27332ba46cb7ccd63470fd70a6264a333d09b31916498a12d4ad26c571369327e3664c3854d39856b849b45dbc7ed76664253d4351921ab93f6060e264a4c9f2ce4f9ee4ed914a26e329299a18c31a4c9b2f6129d))) (k 6 10 0x31932b93449b1728f10d3f5195c8365370d04ca54794dc664e254792c44aa625897a9b8494d57d4a1f5a29f)))))))
(br 95
(br 143
(br 153 (k 6 9 0x1d4e12726dcec849c254e62cf85724cdba7ac7570674f96622b4f6cd9f62d3b3f8b919c7f51606b7) (br 93 (k 5 8 0x14d384b1852d7ce1bb9dc1de9a70abe49d5c70a9aaf93f4714d3193e97) (br 129 (k 6 10 0x24d2ebd57caf95fb1b4e2dd6da697ac318357cbd8ca5a92d145b8abce52f53d45af89b5449725eb1ade9a464b75ec2484a3218cce58d6ecd) (br 159 (k 7 15 0x6727c58d7b3f51951997471fa5eddc28a5751c67a686711c7751dc24657b572ceb5aae0898ca4a969fa80b843f632bd135baa1292a033bbb83d99661927771385717a70a7777c78e12ae65a4e8e2f51918d3b1d53e97) (k 7 13 0xea5e87730cfe4fb3f4707e30cae224754f89f5dcc69713b80901324a14e97b3fadcbba62a2b3e4254522a37b1a9e618c33b9391463bb46b3a57090ea709453f57b192b68c983154ba2626c4b1accb1ec84a028a919a7a8c5ed3713338c326c8996631af6b3a8cff57)))))
(br 147
(br 138 (k 7 14 0x2741babe6da2c2509220abebb2926da5c64941bd9a256551a1949565416369a293192ac8cd6eae6d2922a34964951304b98c94132e122af5f2c64eaad3b809fc624668ca9eada86b2692224c156d6d4f6b234612616821c49d55e0291292aca329e9494f682135bad2541bf9495653d5069b3310d6755d2f69296a82526329e826d255b4f69a09f4936e86d9) (br 128 (br 56 (k 6 11 0x596933154444e9335504989a4afa36caa829d9e4a8a928da62d927eb6aea5f595a4a82a8913296ca7ec6454531624a8c66bea095d1b4ad4d4fd70a7709) (br 78 (k 6 12 0x22655eab39544555993ca726ca9f412da50902a0b1331156a097b19175a0a62fd2dac18d91d5225ea76a0cf49c9b22faa89165baacbd4ee122f62735) (br 89 (k 7 13 0x2dc7b097ab9fa5a8976c850af4e14ef2e25f062f1b25a837470a12c4c136556294cd424c6334c33a83a92ea1156d9709579d9fc1d4bd8195fbd92e3851342516932329e94a9899a70a124c55186cccbb) (k 7 15 0x7e99b192b5311417eafa9dabb35292aaaa29dc345b89b2ec7f30cb79763faac972dead8ab3fade0622c7f2ec3f977033b87f0dc97266b75dece2ed5f0cd770fc3f89c4b07eb5aae3f91e6330c459dcb725ef60de7f25d472ee7f63)))) (br 134 (k 7 13 0x1c22696b494b4566aea4a5ab2cc459a9b510e1a4aa219239a4e624c5518cccc4c4d158cf4c0a7a4cd434f6ba2dec1d35654b465cf6b21154d50ccba8898aa2659734d8484acf5518c9514cc44e8ec1a66a8e84aba866069a4fa4b6418270aa399137af2a23be0f422a26d197331a9a226333546dabb) (br 140 (k 7 12 0x399c481b24b316550a827e96a524b5505a219aa1346669d0a1505314e951525415e9415689dbe8bd2cc99a9261a269d3268a505317e8c34c589504a0ac6e19eb642066c90a3b98c93c187e8e46898298db4a4d5ebe0ee6cd8cc927556283554f5c2bb) (k 7 15 0x27b311b24f54798c4d3340c536aec69225a95556d494c44bc6e7319c499fc988ce89998ad15a2f663334e85357d1755d274bda4a8298ac68e13eb551cfd2069791e65ccd415d85352b492e4ad4d44d55d2f897c994da8cc5b3092072d)))))
(br 163
(br 159 (br 75 (k 5 7 0x366327eaf43658675157566333b2ee39a7643586e1) (br 59 (k 5 7 0xa530cfd166e10ea2c556619fc39986a2c6c7094abb) (br 51 (k 6 10 0xbd89b518e6426370113b6de02aeccc28e76969965ec54bd909605194553951a66425458db64399364f956bb) (br 19 (k 6 15 0x4350a9c90926ccd536024e89b8aa8c30d477b09b3853b51d8c66a128c92557d198accc4bca32b870a6e664306f26c61936575191e22aa34cc7bbf8a64f09b519871b156bb) (br 93 (k 5 8 0x1d4512a2ab21a89a7224ccb8ca5a84b8446d19425c217) (k 7 14 0x8c9ec2b1c32f23c398d9b1a6615c96e9d1e144e14ecab1eefe32ecdd8c9dac7331877bab91944db330e5e659fc1cc9b44c3aabe2892f559c257186499c2173f97a43266158a62667bbf93358eae4f0ae2459a2ac7330dc2a2c6c849225299aa29c2386ee898809fce19d83fcec9d384bd4d89dc053d137152de544fdaea728ab652d1564cc2f70a4cae4ec9d93f013848c9fa0bdc29313ebd1b28a9d42ea3)))))) (k 6 10 0x2ef094654f1c26698b84a8a40519a7901365871b0e12dc67c5a8abb95da7ccc9997646d875717713))
(br 91 (k 5 9 0xb981c05332c481ddc46cfd28d5180962576674f103086ad9275f38602c3) (br 75 (k 7 15 0x2c4db434c309ac24b980c0d3d5bc809631b1773193ebb25ebb8ae0db01594d94f44f4d924d2da6919546765453d4b5c257cb89dddd9722a9e95f5613e2bc0484b6486a325e9b73d0d960a33150e14ecae498754fa5f67b784272f4d18fcb962b7aa29eb8463f2e13cec2766dc049d2c72eb79978aa7ba70ea304b140676212d95450170d9c61cbcfe384bb98c7527d773f) (br 171 (br 151 (k 6 13 0x999768da074f0fe2319cbb92c5da36818bb22eee372665891c709625d9dc56d015da7f130809fd6f24e06c3) (k 7 15 0x65d6554444ebf152b29d8df332eccba2a40577a7177771c29d866a7242c044350a9cb642b5429da5a4e44f30db31515f8aacaa8a02672be26b15d396280c0d1bcb89cb651b45756455092cf0d2ee672b2bba9f0346e6658c2e4a555a02a6d3c80a36e144d455d95c22aa8c6535404e1518ce365654549dabed5c04fe202a8b857677)) (k 7 13 0x4250143452c0c202a32b8a338526384a55dcfcbba9e53cc38d866a127f234fd81909294ab3866628d0318697abe7f1c2bb21270b4e9d8a340d3b2b8aca12a7a76d929f01277153f8e1998ab5d99e7f67)))))))
(br 147 (k 7 15 0x2c4a909f162969bcc6a68c93a97a9b1fa99a2a2553624dc2d1176848709431932499c253a58c9aa1b2f59c7092f4893c2e65e6b14a5a9233d2663f9025c922cd8093d3362acb068abe750cdaf944afe9c274b524497819963b94f49b849e93eb7cee0226cad534e15d93d3362ac32128a93adb) (br 143 (br 75 (k 6 11 0x40d7b5bc61a7b3f2c461acc6194abb19a97ace3352f59d2b535861c297a9ac31873d819465886895ae12134d2f576b7) (br 91 (k 7 15 0x70d4c96acc9f0b39da9edb08cb353db185fc586ebb96715a4db343fcf586589451fdb7031b60be7f55d770dc97ace2b4cfa6d9a384c1344379eb0cb136e065b2066714f9995784a2a8ca061b69b5bd0334586a316210260992cd59d3d2c53618258a6d2a424e1688a533596bb) (k 6 9 0x28d0321244d36528b3a2667227375caec44c4dcdc33d1c775dacc899139b8ae8193f40e8ecb26e5d897a7aaf97b474de06c3))) (k 7 13 0x5349ed7c9f81a929dc049e99b151c218c849d4e14d97a2f55abb32c8a9fa4ce1a98b6c09e46d2e45b2e024053336f1627acb6ccfe49962156a6b45b31a2e10bea5334ad5d88daa3014cc658e168aecdba781c31b658ee5187f29b4781c0480a4c20251688ea70aed872f))))))))
(br 151
(br 128
(br 107
(br 140 (br 96 (k 6 11 0x44cc32c29caca2f53b57eb27456528b425b0bd4eeb2d0933a52dabaa920fabd5f6aa92914265265db7cb294ab4b4271) (k 7 14 0x282acd2ca5c256f55cb7c3c51c6c6d96a16a6693b552737d1fa2d4871c57b6513a5acf5120b55b6b35516b65494db692cabe99a5f5492d359505fa30ca0a167a9a8a5c3c61c6d33bba9425d765657351d35176a5558bb1f8b92ecbf258bd4ecae2ec972acc632ca34f840afca719abd102bb2e5262fcb928db73f)) (br 141 (k 7 13 0x131143392630914da094d98a720d369264c0d25399e8a1a2b844e9be2f4b5aac6f30dc37b212709c4304619dc5ba4957344b9428b52e542244994c5415ebf4419466185fa14619dccb2854a52485284bd60adc558abc9b065b95b3058727) (br 135 (br 132 (k 5 6 0x851725ba4c5f931566e626f3544af49389d2f5c23896ecb) (k 7 15 0x56555544d11fa93cf5254d41625a986a54c46d29aa2a4ac1ac96424ac1acb52490b749e7aa296956d4d4fe82929e41fa4699b31535454f50d4ceb28905099aa51b4c126a8918249ac93d435451b525304893ce64ad94a51582344c3306b29905eaac6f30dc227f31435fa9396eb9)) (k 7 15 0x9d5453937c9aacb314fc4fdfa708c1938a49733f17327516625157d55455d766f95b99a7efd0b530dfb7b157272624eccb2854a234b536a6ee19c9392b33f1c29b87e9c37351cc3a4d3531197458485097a65ccc4f5555166327159b39433f9ac4c9f91a4c6123f53d998a4a76fd5ee722b6c9b0a9facaaaa63a50b689e3c49b0689a66df13f4c54fa4a127193a830d03bac25faf49332e1250a7b25))))
(br 111
(br 143 (k 7 15 0xcd38498966609243f4e19c8e14c6829ab32590e130672989a4386729a9e47e9c2891c2994944b97e5d852aecbf25ca3438a5304b35b8b74d5b6b90b34c6a2294b34c56e21cb77094d545454c5fb091fa9a98319) (br 140 (k 6 12 0x1c2bf334b52e45f9a2569766697228cfc5c95a554fd4d67e6d2122853b708e12859a4ec6919aa15cacc5a856a24a16685bceca15ca5c2cca72aca166aca21572c1) (br 141 (k 6 12 0xb310da4a62a0a7a8513e319061bd665b9dc599563891a938b35ba844251a099accf5414c5394245d93e89966c1d264e2cd6e9311a2cdc23056f03) (br 135 (k 7 15 0x86a847ea9aa8a8a70a1a92da4126a5277312ccc1ac964a19c289a4e5554d9d9e450cfd49e7a566aaa8a9a4c68a868e192a24b6a4a1b4b330492a6a79126b22867ea4ea8cf5252b2d0cc51399264898654ad42224b33060651676b9141428438c62b9b655afcb327cb7498b95f5414c67709) (k 7 15 0x4253955d03126d1b062fb49544b0d053551cad4c566a1860a7ead8499777351d67491423296b31142abab33986c9c1828b4f8de6d82248d5395a4cad4c13452621cc11fa9a93f21c7593a4c53aaedb5f8b52e4cd2fd4627a9aa1453d249f10e4c95a935d8becf5091fa939c3394d4938de499b79f32e2270a9e97f310e1aba4ead59c4c03749a069dafcb32dcb92ee1325)))))
(br 95
(br 96
(k 6 9 0x51c98ab244e728ca94389672711a525395b8b31c64ea89258cb34566628990d4947193a445356ea89fa8ca4eb9)
(br 89
(br 97 (k 6 12 0x1e41ce4e3392e9d2d425d3abd08f98d2e0e2971bc772d88faf52b398970758ca6b475bd5b0bcce0c69d90f573fa243f8b54bb8419d3ad1) (br 102 (k 5 8 0x2b4bd0fe4e926a111a3a8725e8e62ec8b498bd1bd0e89) (br 112 (k 5 10 0x97a30ba4a9455529446d1f4d52e519769f1466f146b71163fa7eab) (k 7 15 0x1272f42c4aa1b327348a1344b1b697aa092703a4b97642d5cbd506b25b541a283663281a1b279d9574d4556af2715a4696a58db4bd5066295a1c9d8b51e4b71763fac4d14385a26a5b8de5da1c821165da1c962f4aa0d2b12f8890726daf49a8feb49fab139c243f93a51843d5c51e0c9dcad124ecf21fcbb5887f2d542a5))))
(br 75
(br 109 (k 3 4 0x2130f1869dc9519) (br 81 (k 5 8 0x30c319269d96e5b16f52d3b8f8c34ee1e27d7b1fce12de364ee4b4d) (br 97 (k 7 15 0x3fc3d0d47c3fc6c9a931878a5d6ca58ca1a32cd92971f40f42272b521e9f2e4b72976e411315853d5a61e95a728d8d94e5358fa1a8c8bd15dd43861e93a06868e18d9513f4e18f92b4950347e6a6d0898d852a6309938b72d4a58ca1b49) (k 6 14 0x13b60c5710ec1a9abb1162197681d4c818e66320631adc3191b434d1438b75e858a8a5693a98a1c69244a5334da47c9396f1b19aa9c650da494f4ec668735caf43f656872f663087c9e8c5cc0cae93))))
(br 82
(k 7 13 0x9330cc3ade0a755c6e7e730b5212912769d39c9c5353b499b6618439c3735953b398db30c43a4e7321c3c3b93b21c634990f6193f6d9fc878e62374d21c9d55893d5d4b43d3b6199cab90e19cab21cfe236f644cb930dfa9a8ab5b865a1da5274a0a8b771973f93c0c439564f94e10e49d5ca75dd272f853a4e8915b93ac481be9531570324ece21ca724cab66aec2dcb6384a3bf4b7a68fd2dd3aa3)
(br 68
(br 166 (k 6 10 0xbb1026d9fc84a2695a4a8fcd4246262461224d72fd0999866f12eb228e8e2ed0243d494251f9ab842150387a5640e3f51) (br 180 (k 5 6 0xb2a7b1913d8cd449898f21d72fd2aaa8a329ea8ae1) (br 173 (k 5 9 0x5e96c33522c18c3ab97a871c430e8e43e3c334c35e9229d) (br 187 (k 4 8 0x7319cbb28cb98739991393927818ce5d9473f) (k 7 15 0x2ed1b1866dd5c87a1c3361e9ca974710e4f88749b0613b7b27d87270cd514e14c50e4671643ca3214755bd034e4bb33626466762ec5da4d1393cfc499466daceab881a4e4e1266194622ca3d3a9c61d5c49c9e639334a489c2696623f519c792705ac9cfd24526558935dcfd0e233715f53b85)))))
(br 152
(br 40 (k 6 12 0x51d3536c18d3b45935559766dc4c4d58f559b65be4c459565de0c5dd4c398fe27e4ec3135a696e2dcb62dd3aa3) (br 33 (k 5 8 0x66c3cbb46cb70a149b0689c9c50559488d2364e2709412d5626d) (br 26 (k 6 14 0x30ca31b241126aca6a5bd7c5195c3646956539aa87ac8a1214ad230cab64d8322c9328e821c5513856a6d21e9ca7edb) (br 19 (k 5 11 0xb90a743d3b459766dc4c22c7f2ed265b9b79328d53146c3) (br 12 (k 5 12 0x7319ca32ec51986e110e63292849c45d9175f54489a3f3508755b26c1866e949d21d2661c9cb7) (k 7 15 0x4ec5ae26ab36c93a8eab8cc6314c559b629e4c5de0c389023488b4899a932aea3d4c878ce3f89f93b0ca68b64ea8c89a4a45873214cd8797655c7ea9e3646d255b8ab21e21cfe5da4c6312655b26739397c87a3e43d5722c55c9d1b16abb898bb24e5da4c63c191b4951fa987f49d860ce40d345b2dd460b))))))
(br 159 (br 40 (k 5 8 0xda8727c4ce8eb5b1eab1029aad6bb276a3172db) (br 33 (k 4 8 0x7324484a1d453343190f131266590355c9cdb) (k 7 15 0x49d031263194e7f0cd2e5267319ca393340cce39aac6693abb14724d35a693a2da8cdb2063f97354c39ccd031fd561cc91335263854549d135d9571dc4729c9d519b66d07349d031fd2615a7340c7f558ab5d9b616d460b087398ab8d87393a0620631aac5b1ccce44d5749ca75d8a75186449a4e24cfe818ce18ce15d9466d89c57d034cc9996d265d94d16c9d518ab0e666a4c669c2bb13aa3369b635))) (k 5 9 0x1b28d1c42e61aa2a72a0bf484a27352b223591a39029ab842e61f51))))))))
(br 135
(br 109 (k 6 14 0x173471193f68e2ba3d3713e7713e7f05eacca52c4958485e91a4ea8eb78feb328ca5255861431966a5c98a121e519424b99d86e40d86b7) (br 88 (k 0 0 0x0) (br 91 (k 5 8 0x8324d032762e54a4eed2ada9a98845ae49d28566cb) (br 89 (k 7 12 0x538fe6f2ac9f19a970de9a94a10c67296de0d87326a1397c9aa326708d36aea6fa38b913297498819269da5d3719cfe16a66d1c2e52e66a4c7f4387316c46c0ccb2ce9b9fc4ba4d3e304534de4c95643b644c9726caae5b1724c9b252cec4cb2c4ba4d4ec3) (k 7 13 0x49a4e35e3c4bd353729a9b9fc24d2e8723c27d4a21c994989727a8c9c298a8ccd132c15e8a52574d27a95cc498a32c16ca9c9894a53ab4d112e9395a5e96a31851a069755859c9e81a5d27618850a3cb8c31c4be30ece97262adc9c559dd3e0e62f8966f27c424d9a696727ed298b0c4ea9aab2d54ecb)))))
(br 91 (k 7 14 0x4252b49425e3e49c6ca30ee49a7727084a1a972cca56897256c0c5c88fa368ca5eee0c34bc6d254cd03b48335671b54459c9d33ad82e5094bc6d0d4969a46d0d47d6f49c9740d4a2925cc6d094951f98b2cb4ab6a68795691e5892a49cc36888153884ad2aca04691c4b1988a760aec4650943525999164ba06db) (br 109 (k 3 4 0x14f3352d03) (br 101 (k 6 11 0xc311b425124c942b30e65dddc619662b8b355a5cb993e4987316cbb89a873f0b29c96da4a4a86a13310a5c393156d774bacea388cacca8a6b4d4c54f1f) (br 143 (k 6 13 0xbb20653498a1d375dae4ad256518aba8e9ba5e964663663d35232384fd4d69abba94b594a9acc452d1b61a5cc15da9ca12a619ad6258c65dc8744d3e4b9264dd6f26f4b2968711b4b8e63fa9d86b3) (br 88 (k 0 0 0x0) (k 6 15 0x871dcd925b362755660c4c632ee60e0c4b98298d0d3326a2663286a36364935292546d0d9890d2258f2327160b0c8992a3648d1dcbd4384bb646caae5b14b3b0972663284a6a89af49361acca1))))))))))
(br 134
(br 108
(br 131
(k 7 13 0x5244f1a5591b6286b2b49498cae44f9b74f1965c9b73b09fdbd655ccc432cdb93a9e9d85f9976f60d4798a443896248ad2b08589736551e62ac93124692958939a76f4cd47928bb234a3cc4c92d4612b561206330915a539525c962609662d64f6b26f205a6e1)
(br 135 (br 132 (k 5 8 0x30235289b88adb0d34a6acb5929a36eb6c1a8eb2cc455d3fb6acb19) (k 7 15 0xa12c430cb9a694da3b06ad8afb17595d67a21cc3b2cc427b4d59663810772fe62aa85acc67a96dc45c94228f595c56598da49898211a69afe2634d0e1533161d845f9625c9824945ccc58669b845c8c3305c230d6598a7b19)) (br 95 (br 153 (k 5 9 0x684b14e459dc4609229da73615a5191630919b60d532ae8e42502e1) (br 158 (k 5 8 0x5250f272ee46d6598a7e60c4c4896ac31472070ea98d2e1) (br 183 (k 6 9 0x4c425cea44cc370b064fe778f20650d8b4ed839392730e374d21228e9f70986b313b8998684a32c9) (br 193 (k 4 5 0x14d4c45da968d8c14c64f47) (k 7 15 0x2aeafc9c6490ea6a9c98aaa8ca5aa6aec8993f46dc2236e13f9394c5fa4c6324c4c12bb3f5364ea1d1c60a62a692750c55e4ea5cc4abda68fbf12798aaa8ca5bb519243a9a44c899272746543a397125b651a91934a73ab29249e628ca5a4b53946c8cd2c5b56661d5d89c9e8fa1166b8982b4a3284a62a6892a9b27262fd25ae114eabc6543a3e5c24e5ad1e924fcc18ca4b8d))))) (k 6 12 0xb52c4ad25c9892ecb2e4c10b169926b32ac152b334d3343956bb21298a7243854c95674ec5493243a26c22c3394c72e565392735f4c67a52632c309961972db))))
(br 93
(br 153 (k 6 12 0x147a496e6585bd254d5a50a81b84d119a214cb4f5c25854932e4f19058ac270d264e8da3232e4b090b749a92658fd2de07391196b98f51cb7465037085b9af1940e1341) (br 158 (k 5 11 0x4c465b24a0a62d10d193971a7a63190448f3595a49996a32132fd596922a49965a06e1) (br 178 (k 6 10 0x535490b7a4aae98c9c5ecfd93aaf190a7a4c4cb4ae283ac26094f54d438ccb440d1ba0aae46d2755e3227ee15a5713051996a9a4fe6347) (br 183 (k 6 10 0xa4b029323270cb45bd5ccb25a819312cc97535073a9093045b92e3a9666fb871a4c57130c934b55740d1224d6347) (br 193 (k 6 9 0x10320e752ae96a068914fa099249e3284e346ba0eb120e20e8920e752c6922c6ae14adf2dd07969975b) (k 7 15 0x14d32c689c32d40c64a6232d0368899335c220ea3b2d9d1dc8509970d25034b74232d574b503cb9d493ab62d2b0b865a35d0718298d1e9256eae81a242274724cb749dae4fa0e3857eb10bba7ee2ab2b8ab7490b7ada0695d0525708c150525648a7a4f7330d431c26196f5b8c861ab649d24cb40e138d))))))
(br 88 (br 163 (k 6 13 0x55d654b4498fe55d2439938a0d5ca15952d7e9c2bf17eb312642475535b6b72a424d27548e27096ed7) (k 7 13 0x4c5494e483b849ca82a49c2bf262db24e70b5c20749709a238682525255061216660afcb735e73331595245bccdc25c941565925252584e34425413866614d2d692a0a129cccda66be0c8385cce54109ae15f9416d9ae262a0a9491334e126ed79edbc5f61243e82969494c67b651a6838709495053999b4d6e2dd5f49ce14cdaf5b)) (br 158 (k 7 12 0x119584d11ae89ce54114a6199a5c561aca7619a2bf2752a76a18c8c335e8214240b26722dd1b49d390acb354319165afb069daa6622728cc9ca4ced132e29dcc5824ac32c8e266ca30cb43f9595252234eaf270711644d96a7650bf4b4ccdc2a7) (br 68 (k 6 11 0x1311b66b9466fa37491c260a629ca14519666da84519666dd5d2d0e1509194e50a3853b968d318250c64335825cce492a9238923093452733) (br 153 (k 7 14 0xbf2b48ca12931525c992384d74ed278ca12464d11ae2059f6d677411a30949934a0ac2a4992849c22831942449d26ca39182528a71930728270b06ca14e83d94a0b04726b4e4b0a3264a124268214f19424849c341b2949277414e4727f2e260ac217f3b20e60b5e8268941708879af4149612285039c9846885f538df11b8ca9d66465254b60e504d14e69a75) (k 6 10 0x385092329c907a495344eae969d4464ea70b3a24e9cd8507a4a5ba11ab8c9929c8e1565414e65aab9846d96642531465494b5864c549a9898c9d2da1931555492b62765)))))))
(br 132
(br 108
(br 95
(br 140
(k 6 12 0x16753d5752cc6afb5b4cc4e97a7097216751505313e8e1da86a2d4813249d234649c436ae6da2a2a491b6d1029d4ad9417351b2afa208c2256822e36d50662fd32aa493a32549bea6b25)
(br 146 (k 6 14 0x18d5b4bd2b4b0961525312c56a36ed34d32298eb4c915aa6e84409635914d1936156549244b16464e245a77d292489a532662ada66a8cd4584f228b222b56ae1) (br 164 (k 5 12 0x2cc894c438ac248ab2709514a8b153541644b55c95198c9c2352a5cc4d2b1faa6a8b1f) (br 176 (k 3 5 0xa8acaa6cc545) (br 92 (k 5 11 0x9fc9d0f9adc5b1605514c423e87b689fdb69b412a27ea8b91) (br 200 (k 5 9 0x648c92352a254b52c95d6b49d3f595388fd4495b31) (br 160 (k 4 8 0x6d5349709587a568d8ca56a3f31) (br 154 (k 4 8 0x2f91687a8ea895b3115a89) (k 5 15 0x38b424393a8d146ba69451baad26496aa28c92c4b512b6d2f6ca254b53269b31)))))))))
(br 131 (br 109 (k 4 6 0x119166951194f9a653ae4cb) (k 7 15 0x27c99274a5232a732449ad44959b18e6629f062e48d2b606a1926bb24a70a3249d2b47cfd46576b311949d4e19293a9c8b0dcde3f92e1bc7f258becf919bb919a78954c4ae97b2543cb69fa5ec650ed3)) (br 143 (k 6 15 0x32c698e681b0c61aeca30a74dd3e318ae659b661acc7716f55d1b9891b55c53b6eb67f26e3b8a6b4d4b4ccbb53a3c46d579891959986870892552b465865195a5897a5a9665d9962e5192b53e97) (k 7 14 0x24b732e7312e4245512d6924ab225c97198a243264ab2a9a5ca8249663610892955b4c6ca3864b19176ad1125052a8c8895852b4657226a70c95412e656cc49a95b19658cb2cc7f30cb08c9294c32d4bd8ca1c2f4cb8c95a9f69889464951669f0894653eb96dc3d45))))
(br 143
(br 131 (k 6 13 0x52cb709339b162b52522597032664cd0349b96cd94bb589340c9626681a1cc62cc40ccd034f8d15baecdb145499b6bb96e1fcbf36c51d4e5bddc962dcbe2a2ad97f3e24cdb2de9ed3) (br 152 (k 7 15 0x28a65a5c65e1d9f13c671fa731facfa8abb0c3a7c89abe1bafcb75d98729ce65c55f3fdec2fcb75ddbc5296e28d7e339b628dab5ecbf36cff570cd2cc933254e4b856b0cbd5b919658492dccd5fc6ca88b9326ca29b4169465324b5589715353b2f512d30fd274bd59722535925b4d3a085ed9632df) (br 140 (k 5 8 0x166add45391a24cc9ddf4bda0a7236ac292ab3a8d94c2b427e941bb8a5a66abd96b76d) (br 82 (k 4 11 0xb8952589227e9c2891f4a69fab92b45b9c2d1) (br 68 (k 6 11 0x16633742162b3ae9fa2c4913870a545653f6b657c8d3f4e1a6d24ad0c896b513856657ce15c55d546b616aa3d44b092258a92a8d7ce1a6c94ae9fa5269aa29bed1) (br 89 (k 5 7 0xa9384b112b2fe9295065b0a9e5056195ae47093258ab45453a56aba5869a2768ad1) (k 7 15 0x1492a3612a2ad344a8c94b8aa65692a5c55192925504b9b0a925255168d34a6a4a5359d5694d68e4c4a8fa6a459569a385038ac34d569a2430a49934d4a8fa2e2a9a92b9a4a544752eec34d5c9a25112a4ad721be976897cb0a92688a9102d3384d13f52f5b)))))))
(br 153
(br 146 (k 7 13 0xc49d134bd0bf9f89d838a327ca736cbb44a04464c2d0a925113a9daaea48d2819c44e8a734d129127e62d45ce8bfc7889ab8cda4864afcb781d445cad22fd12d4b422d5695f69234289526b2a8ac465976e1) (br 140 (k 6 12 0x13ae1184a49c4acd04d12a20fb41544d1236fa2748dc68e1505515ed9411b3edf6cb7509d0bd83aed5bb28619fdb441cb34fea2525b138a824fda2fd) (br 135 (k 1 1 0xd1) (k 6 15 0xa4995b51f59d614952b56d28e6bb440d746b84b125692525a22cb4956eda526a22c2a38aabed269a56883d25433f4a5535612b68220e528b138512a6d24ad3466b27058afe92c295a6896f1b))))
(br 93 (br 168 (k 6 13 0x13a8389359a63650892ceca5496ebd32c38596c08cd2f55da483fc1c8f27cb317c9762cb730e0725196506062f56b27) (br 178 (k 6 13 0x5a53930e69a074708d263a53257d506f6c68b93456a2e5417ec9c386925a6631b4acbe97a7eab298a0e20f6d5f4fd2f6b719) (br 183 (k 6 15 0x56cb4adaa696a2249d7e8892c47f49127a6a4a4d14d5a56da49497ee043f8bf5a870d25fa691fa8516a7eaf4cb40d45) (k 7 15 0xd741cd30a713d2b448e14e85d335625354751706384b1c68d15047127466ac425562b0a838d498b1384b311254962d11c22c5a259e0cd3491474fe9252636958adabb493f64e3f632850e14c585585122c64a8c9661e5692c58d514a356af4838b334e4e8cb2d03)))) (br 88 (br 173 (k 5 9 0x322569a2a4c9c68c6d0f2fa35d6a64c94929a2a4a76494d15061f51) (k 7 15 0x2ae2f4a2c896a64c953b0a2329925acac4c57a9d9a30f05c9a2929fb73534994990a5754d2ba66c96924c49297298a24ad5ea0747292a0a6229ab6cc5395252ba8869af481a9351929fb6f2a25358d5756d4a8b4d4495449274ad135c9a365)) (br 94 (k 5 8 0xa2b956483a0423331546e236d0740a24a090230a648ca0ee1) (k 6 15 0x489524ba36c322cb528c6191651d5cb72ccdb0cd4c956a68872ac9944889269312e5193aaa21566126289547022573113255c66ca1c491a4a4d37151a4ac253662099386cb6d5f4cd3f63285)))))))
(br 126
(br 140 (br 143 (k 5 9 0x599a65b9be9dae44fa76c32a2bdb022e6e2c2971ba86c93b7152a7b31) (br 108 (k 6 12 0xc336c2bea49b6a761977271129f8598e636dc4c11a6262e313988a3ae2bacc5725442549d20abe6daea9ecc586bf1725fa4e6da7707) (k 7 14 0xd72ccc3295913445994b7114b412929cab230507296822866243d1b2beaadc49f9be8dd667a13aa516a5eb5cb9b7969305070a9b8942a0a0e60cf6ca2951324e5fb0cb9ada9c61a629ed44898a58e251b05ae28481304b2d049c92642cf4429fd4a30551448a54eccc6b8d72954f30d271a47744eca2dca0a146922677ab8d1504a5b0551a48d1156c11aea798751968d744cc32cd7abb))) (br 156 (k 6 12 0x14ac32e54d1312e4892c4a1539a66d8a10a198ac44a88fcc542e12e42e542c927a8fa66d15f8689933d47d336f868aed3329c99ae5af13) (br 143 (k 6 13 0x41cd10c15dd07709b264883b84c9dcaca55d33a6cf4619338999d1f507a2cd469aae284b122460973492a45fb66362ee0f312629d9c2187354f60751) (br 131 (k 5 9 0x1b3314f454662a2b6cd71499985db64d73867a98c9c504d193cb49e9af2b) (br 137 (k 7 12 0x4f45d85f91222576e11766bb067a16660cf5a3490c19ed144f4b14cdc32d0b8acb3da4949a29499a8892e53587b645eaae1825ca9cb4ac68e5a442a77599e8c334cbb07343cd328ed62145ccd4ce514accf583dcafdb331) (k 7 15 0x5d9a2e130c5f9626cae4a70a76ccc468a7a4ea66a094e4f662d706cae545aaa82688322d9acb0cd135d459e969564ac93b4709d9a2b1accf40ea9318cc9a1d8b5f956598b7a9c9726abf5ccd1973472be5fcf5862fcb330db6d998c3c0c36ccf6825c9a270862d7e6db66622e6d1b06bf0a55facc4c54ec32dc53b5e372706caa268cf61f03))))))
(br 140
(br 108
(br 131 (k 6 11 0x1a62ec5d942b32e699b2cb3a7ed343c9c13ecb36e4f4f24f311434fd4950525938a4cb69e98ae45992743c5fccda6e1) (br 143 (k 4 8 0xc129455ca7ad9824ceeee114e9ccc53b) (br 135 (k 7 11 0xb334c9dae4604852a4b9699568725a9e965544a39b6a8abf3d98b0c9ea5a2e4a51735b17a9eacad2cc6e230f1eb3c9c619a66d8b52e4bd30d0e26a42e05935bc7349d7f1319627c6f6985ce2d7557d86e1) (br 95 (br 112 (k 6 12 0x4d24eadade9e8bbacd313053f4f4df6b27a5d2daa4ad230531b2aaa4b5495064a9ed1cb6aca9ca4a9ea0425d7ab696a4955a50a7b35) (k 7 15 0x126adb42bbacc49a5c5ea82539a73f0fa348b89c49e93a96a8566284811059527a7d1a67e60c4c4e5274fe269acc498a76308b8ac230a82b34fc974c64e49e964f67227b318d8b32265ac313b49e7ead93b49d2e5b4bd4d6624b582b9)) (k 6 11 0x38443acca92b4b926252a76c911350e7e5b539ada62bb0b3225314393b529c2cb1c24fc9758541294c1386922cb7d2f58d5b5252fb3dafb0c5c94a4b8851fd86db)))))
(br 143
(k 7 15 0x584a132566cd225851554f59ac129666c1c6f93366a37770a13059aa529ebbb0cb3aae21cc30fe5ad3d662cc75274da9995b55d4b4cd122dc4f96f5b5289f30d8216aabdb58d2f54927230d8babcf555c2a0e1be44c6d33bbb84aaaa69cade34cc31779f62d4f21c5ba5ca9afcb8ce6aea8939a5cc415a4e912a54f4cd386664cd3141e973b)
(br 93
(br 153 (k 7 13 0x37c53cb4ad1a228881344b98391224c9928d82d7141305aea50c16b951324c18396ecd13f2cd0ecf85294655afc9fc5851cfcc16b8c15bb8460a0e5b94a66907294c16bd3c538cb65d2d55ca75f85c902709a255cfcc16bc4c528a724cbf598934953d28268d24cb2f60e6158f55d493342ad0b3d2f58327) (br 168 (k 5 10 0x35d390df35e5b4f29e5c9124c992acb34c32cb311923f9615aaaf27) (br 158 (k 6 11 0x1312cd070fe51a7296a7e9395728f726f05b609659891349d31565a23050746ca3a0a1425d024b58205bb3185c2a0e3459ed29f93156cbf2cd3f37eaf35) (br 178 (k 6 12 0x13141c5264f5b5a4a3aa7571ae93d2c0ab709a260afcdf30cb7ada0f2d2b617e5b9bf5bb688998693d6d6996afb39) (br 183 (k 5 10 0x18d07f2d67f555a55728f1b52d3924e286d749e8f2d) (br 193 (k 5 9 0x4e56d49470a9e61a272d0c1a4a96a1adaa08b3d6d0796aeb27) (br 198 (k 5 10 0x5ea933f5ed7555d4b4945567eada0f2727e8391330441b84c32deb72d) (k 7 15 0x16a93215252aacb0b610b474d57d4e5555c5613f8da5856b2d2362b2855c54b9694b17a85586b6c2afaba8c935d079a89f97d1a6b72792a24aba96b482974760953a12dab49c2566c3b5969d44d531b496abdaea4feaea595b9ca4e3264a9d))))))))
(br 153
(br 78 (k 5 9 0x7d1a53b334e10fa3485a97ad37099b07224284896689f41ccb2ddc2b31ae5b8812257ea5) (br 68 (k 7 11 0x993246b94a66a84668cd2954371173510a5548cda89c46b9355ca04ab97ac11825285c90777294c16b8d70c655dddc219a529c48111a5e99aa109e41b0ee1156c1898ad19271204b9902a1544c1386764f483983870e151d664f4e64ea7) (br 63 (k 5 8 0x3347321cb94fd0711b2b57e4f9a6a50df708e6334e12967689a4e3852744d96a7) (br 58 (k 6 10 0x6ec1cd4f8f3243352655b7c6b97adb19a28f1323d4eb3126689b4b0972a89c25c4d7305a1334e1968d7334e19ecfc6999635d2707) (br 53 (k 6 11 0x69b849305e9c49937dae899c2c113519339696ca34c5f9325c982a796893be95a1a5b2db4adda8d718264a9e7aa5) (br 48 (k 6 11 0x1cd524c97270acc6d2da4695a66a6a204992e65a2167aa50e169c1cc116a334b9598da334b935d822e4d7838db1a6bf35d4a93) (k 7 14 0x41cc10a50c53953ad28398239042a9d4a83982571990c4792a539b6b3a2965a5e8bd608a9204e1127071b45c9c26696e126df28dae6db071a4d13f41d425499240a82709825045ab04d118268c6cad205260813254ea51aec119a709af072688da8541304c9344e1204ad2bcf44ec9697a932b5724fd07668c141daf51)))))))
(br 168
(k 6 10 0x96aaa9cb346fa729fb5c9fc9d3124ea79ae49d9a49d4f13f3fad251b34d7b88a9b0ccd2a6d7ac8d7336833d)
(br 83 (br 173 (k 7 15 0x12744c1deae5097d33535658c33365a4126293a262b1965c9826d1be65a4e89986992aeb4a7e9c89caa6891d65b4924e89b6c70aef071c298a8230d3121eab96b2724f594ef4624f715653b44cc3204c150493b871a226a1644c14c541429275bca355c5a9471bbb93f55e6b3d) (br 178 (k 6 11 0x5dc7098689a1eb3227691c25ea92c11b73141cba90fb49134c51b5d569ab9c23056941e5a2ae87a141c25bbdddcbbad64e68c60a16733d) (br 183 (k 6 11 0x525590895e9573093b552ab7d061276ab6d4e4709436ba4f2d32240a6273cd72766be3493ddee24c4d7dc9594ecd7d692d4e5c2565816c59127771be90f46e833d) (br 193 (k 5 9 0x304d761496ddd1349d3141c4ed825089dcb53949ee249dc255d5f5551ba09573866b3d) (br 198 (k 6 10 0x22660d85491c24fe8260d5470a4e5ed4baccb46b9c289cd5071274ed1335d424fc974086bcfd1b4b58249cd743cc141e821bf3f34c9fd5cabc9dc33d) (br 158 (k 7 15 0x990c221f815a6b2a1324409c59110f619565996e335be2be9d96cdf6b8df35f5a57f42c14c496aeab4975939699caa6e117587af651ad26149caa73141f4646d27bbdc43335743d7b9394655e37412be2b2a9e067ebab32ab850cfd694c63735) (k 6 15 0x5dd4b157552af3510ae1142409825ddc32d09894371564e166b2a4d5955e9a1c2955be92752e4a2eee149e5a892965c460b34b4aeee149e5a7519642a925e9428391349e4a9d))))))) (k 7 10 0x18d1424c9a3691465aa1e38531b49692cf1b1b0c36b97e19b355f498d061f57083decfe1ff1a192bf37cd7ab94159d7d2ea37dc58d879716356b2719a93a625e8bdb890770cfc5b9ae39b222c8d16450b39)))))))
(br 129 (k 5 13 0x99a3ec910720e8793893c1c23c974fc9f93b4d222468a8f90f61a76585774fcc147e26d9) (br 137 (k 7 15 0x29a60c9cdf4fc2fe7b4547c24eaeaae5da666bd268e26b499e8a696660ccc6ba1f472ba99cf6b28fb84b0b622fb2734f429a9333053f709953872212734d43beb2a9ad2545c08c12deaeaae2a53396ddd5bacad28f8c14fd6987b642c5492ed812b287d5d3f5168e2872760c9aab34743d456ca3f31) (br 143 (k 3 4 0xe6d34cd2d) (br 135 (k 7 12 0x2c4264a96a5622f4cb58666e1324698b32ac9729c1c64ebf34d7228255c9d0e305512d2a696652d4360d6586584ab286cb5049fb4c449829fb0dc2d917aab8a9324b12768e52cb6a82acad77b4fc584a5afd8669a87512f6a8abb831b69fabb5b18b57d86aedbdb331) (k 7 12 0x27b2724f77a4a76c9145438a6cb53339b16bb864933aca1ca6ab3515064e16793b4d224ccdb9db645c97a293334fd961bda634cd75893326659a2c37887a3b4db2e10e14d469b0727516a22926bcfe8f31))))))))))
(br 154
(br 128
(br 143
(br 109
(k 7 14 0x21e6fa1d472dc31d5a5997e5b8ad5754d5c8a548856ae53745145a6ab659a2ac316e2fd0f34cb7132df5c92243c53cfd4a5153961cecc993e5f94e6389f29cc7c485ca7cc7bf9be5e499ae69aa491540ed629ac79cc4ca2a2a51473455b227e735151544a9331)
(br 137 (k 7 12 0xa7a9a266f2a4903a9ad69ca7c28d3e27d630f665c3ca35f9794e5496982cd42beace8794687638bf28cb340d274713f5fb0e17f7761d679998759d376f89ba7cbf29da73b0c734cbb9386cd75275161e24e9f2fe06c3) (br 88 (k 6 8 0x27cb72669ca7ee10a4addc3630c7a39495bc9ca98b9ccb52bca93311676f94e4393e37d495b8cfacf3343d7f3b) (br 81 (k 6 10 0xb74c5632325349126d31a3d1458e9a534a5a3947c08fd17f03bb9155deda14b835c54d51e8a64662c326610e49b7caec3d33c18df27cb721c9130ecf3b) (br 186 (k 6 12 0xa3d14e149c55eb6a6b0ca4b128c8d9575312debeb585eabe931ecb32f7830df498f65bb4c69d8e8e51cafa9b4558c4b94e466aea396ee1a98b897a70c3d392728ab4c51572a4a732740d86bf) (br 193 (k 6 13 0xc737c40d335ca928cabeb5899b8531a98b324c4db4e8e24f4962ca6a2b339d9394542dc8f4bc9c1996e92c0c2d7425157936b170f6198ebf) (br 200 (k 5 13 0x1472af5309fbf55d534bd5c9792c9a9494d2448c35b527c4945384bd8c94553672bf) (br 179 (k 7 15 0x16ee149cb921ec321e4fec26f93b30e8e871453868e21e76464b95b869ddd4d618245d98e56cb36185c51d53a29477095f938df9d986332a6a39634ccd337e765b89151d86251663796e1dd472dcdf31d0e5dd4d6190449a764ee4e5dd4d6193c5c46951519bb8bf2b4d1466b69fa2a5d12e9d9454ee9a49e2a6b27693986708a3d156328ee149d3b18e5db0d0e79) (k 5 9 0xb324c4558b5257a70b0c2f692c5adc9c95330cd3c596ea4cec2de7733)))))))))
(br 140
(br 107 (k 7 15 0x13b0d70f0691c57a688a3adcbf508a113b3edf4bd5cc54be97d6b62a46975516da6667a18792d88b6c3f0222619d096d6b672a514b36d72639765f8ab5a8b5508b52849a156b5344c72fcbb4e8b52ed1a36f1a36d132ed7a54e7b3f) (br 111 (k 6 10 0x13f12b5993b2fcbb9fb84709330913f454b39d9b7130859daca1fc6b8193f515421f481286fa2c31525d3f268ba55c9da5d5ab9) (k 7 13 0x44d2b0ada8f8b57cdb4ce7625d578185b6776128575898a3aa71363cfcb714b40c85b6afa9e9635ed752a695c941474724d87574b94b4f44f676958c34ecb740d47bbd5c899b25cd8432cd984973255993d2a69dafc5cacc3f9464bb6c5cb4cc79f8b197a9dab2c315fbaa86b5c4c5655a9d93b3eafa5eae62b0f)))
(br 146
(k 7 14 0x9fbbabe5555117f4b9895f27eb72724ea9cfc99996d737c5fa7e5b8b12b4b32e5bf3b0b75ea766ccdd2b0cb849725754b619ae424d72895d37cbe564c335c5cae2559af772a66de4d2e18e65c2432e137712ea5b0c30e9ae149d1216a5e93258b27092e451d33bbc9d661b6a5ab4a396eaf9b773157545636d68e1b64ebf9885fc24b917e69b84d79fc3c9f9be6b96e2cd2735d4d4fe1f03)
(br 137
(br 147 (k 7 14 0xbf58d0316169d7f5d56b5f99656d3f6ba1e2b68ad65a94c45097ab927f092c298d253e17659a7d0f29d6b37d275f0a4a72a15f46257f5166259a2a8b5f86ccc5152ce1e2848b43ca76984fad7314553f2adae5acb5dc58327ebd1bcab63d1c31d665f591234798a82cc66bf31c4959eb621f6b125495d662c3) (br 153 (k 6 12 0x13b51c5f84fb2cd314daea968aafe8eb398357cb334d4f0f15f8aa9a2853b9f88acec5c9625fb6e1ed704996653d9cd79da06a49b6df29ea49154fcdb2ae8ec7) (k 7 13 0x4eca2b7cc709f34cdf31cc3a1a96287874fe770f0db639be6bcdc36e1e09f5f96661c3cd734cc7a586cdd67ea2d1c9f9760db47accd111ec30b93668eb3b2c61a9c5cb5e1e53d5f29d4735d7e2726c8cb7d0a3911395268e55a858e206a4a729f172db4edbf15)))
(br 138 (br 107 (k 6 11 0x2fa84b32534bd5c97d9ca92510fa4e89a9ed041f44d5c962651594f4b15e93a2e4a313cfaa10fa244a1b68ca8d) (br 147 (k 7 14 0xc732cdf0d955d0ec18d9b885a2897abf05eafa9bdd6be2f699d7d8fb08c737d5fc182756eeeb5a7c6399609db0afd0f31cdfaf8c7b5aac11b493c8b1848bf2c572b72969e8f221e6cd85575fb0c9b90fb5951566af3b) (br 135 (k 6 11 0xa78f2bc9b229ba564541acb0c448d2bc8bd294c36ccc458537127913cb4a535bd6347d32afaa09594dca7a567d5097ab9) (br 99 (k 4 7 0x55d4f4dd3f56533282c3) (k 6 15 0xa3a9f2b4c42bf5d5457f4e54f1b73e59d46c69592655fabcec2ccd12e6773329e988ada62bf29e773f0db2c5725d85eae498d245195a58c256f37))))) (br 135 (k 7 13 0x1030e649a062fcc761c9c4ed5f0df499895d509a3dde4e276a3c9d0999acc1869de0c6da969355c9de5eee538a705717e93618935ba8f7793a5c1956d5c979365c22356152d345bb0e277a7348c761d7b5d55137d56a285ad755157e9eb0caca7ab718b15f122f54b8496b55d3d6cd1caca1258a7b5f93cc53f) (k 6 13 0x2566895a2fcdf5991216e9dafc6f23d2f771332729faf8c5a2cc8df54ba3854589525755f98f7d4dd86272bf9dd6c598912c72252557c1941644b562d37ba94730e973128eb3a773f)))))))
(br 126
(br 143 (br 156 (k 4 6 0x2c4524d1556763458713) (br 152 (k 5 10 0x2c53b384a9061544895f979ba84da853b899555e4a158ae45f92751627491139d986d9) (k 7 15 0x1b55159d19432b3a895543c962c0862b9162a94f434cdf8994727cb75f824a84a92267a6195b514a3176639bf1341da244d0717ee15cd244cd4589a064ee0ec92929e93b50b6417234a92a7afcb14f5c2649b2b1a8a61a7751))) (k 7 14 0x28298cf49dccc5064e4f49ecae625e5413465b0f21e96c0d390a4b42b928e58b459128e6ccc64f09149a384eca15c8c7588c75dd1e623442c4e12a542659479dcc67a30cbb2630f21e14798a929ca84b993afc2ae6261b1db2173204d9b0b85091af3b29a9fd1c84b6e664ce5b131716c992c0b22708d94ce921b299d25422b6bb4cda2324d91a26cd267a2b6a9b6487cf6631b))
(br 132
(br 108
(br 99 (k 5 9 0x9d2a22f6628913a2e91232c9444eaac4889d546b625564c579496761cca526d3ead09d40a8319) (br 95 (k 7 15 0x40d334c51524b13326b393149586b5c6c1955d2aa32d4662b68ada92989924893a71225335464a4c55150498af45e9345d5c8a8d1caaced5b2709dcc4e2268b24955544855db4bd1345d5c89d2e63211ba69c255d1c8cced5b0f) (k 5 7 0x9b2e492a6289a252b2b4464b9619136589f4644fae5b70f)))
(br 138
(br 140 (k 7 14 0x1672fd135641f5123295ab6dc4449925cf4444ee29cab3c117254e844ecdb2dcc92a6e2711539119a5e8bd335125b502648a354cc42655a4e87d66afb410934ed7254cc32accb4edbd6b49d9977d4e94b44d3b32d5ad1) (br 104 (k 6 11 0xbc962650792ac29146da1dccb1a8a9ad2871453b26a742e4f21e8b9329f4ce8a4a76da32d34ab8f265a76ad) (k 7 15 0xcd2f5516859124418181a726d5349358817f033c8cab111a9332d5b6d2246d986558fa449ad6f4af97babdb45c8635d6745c91381498892b4d25b47d2e6ca2e55d2349d2247d2dbad6750a2bb416943d17f69325962b4aeb7a6519a8d326761f4244b15c95b410f43e9228d5a57b3104d2371a329512c4711973aa6ada17232e766349)))
(br 168
(k 6 12 0x36b3104ed62a3a66ad346aa2ecb12f4cd674d1a48b12edb54de6327126a9a6e5ea924ad534dc329930316abd52562658bd54c5fc0d4932d7651d532a78b99c9545)
(br 153 (br 160 (k 4 8 0x9330aca5d8c72fd3b1949d49) (br 104 (k 3 4 0x851ae9332c93a273b) (br 112 (k 6 13 0x12743d2b20e9f9ae4e9771910f2d4bd274bb35e33790d78ca5689a1f6d02c4cd9dafe0e9fa1e5b9ae27f79225965dc94839af49) (k 7 15 0x38c955513992a24b4d2441eaa87a3646ef233ebfaae9fcecabd1c2ecc735da79fad35f10358b6e4a28ec7afe895e56527483ac54f44d1ba48bcaca932ec6ba7435d2634a06618cdc420e93595571ec9f40e8e5b949489b66745ea92655b428ae4b6ab563a1)))) (br 93 (k 6 13 0x2769a66a244eac4a39565b9878d23692a577913f8da56898b51fe4e9309d5e692b4946852621134792a921c2898c919bcaf42de8f0313ecb11233572688a3c1e3365) (br 78 (k 5 12 0x49a7681ab4d10992e2c4993312049138676a48892fd0a3857aa7) (br 73 (k 7 11 0x2324674261102489c2c097aa4de438902a4a6270d944c61e55966699b62369fafcdb2ce0e2ae4e6ba241b45d52466992719289897aaeafcd74484daf434d7a5d335722aa98c9d1b44c55eaac885325569a2b1) (k 7 14 0x23285276a48e15257b8d1227097a42a93792322f4855cd94292bd5b55d0cda49c64a13b2dc9a2ea144daf489c0d7224abca62bd14d1b53192a1e95a4f3b40d5a68ac43853159676a490a49442ae4d11279dab562819fc6d9272049115a40cc4e19d891a48a9184510e4813857a42893ced73215572f2988d331e4abd17b5d1aecd2aa3c97aad58a0689))))))))
(br 138
(br 108
(br 135 (k 6 11 0x1367aa1162ad2c2b6ae417ea11c51a32c912fc51d8e872e55a2fccb6e4c33267a5ecc4585315cd04988d232d4a2b57d4b4bd5c8bd2e58719) (k 7 13 0xd4cc4a11274f9136d850a7da65d9192e58630c9f36d7d2851e27cc34bc7c9893b5c850b269dcfe26262b96191b5fd4d55c56afadb262bed1cc34ee4ebf12228450a44691cc1b4bd48a1e62043ab28d5055b314649d95658a854a4f450d25414c64e464525315c50e4c97b471398fa6e9fcecc9af2ab89859a2586c7))
(br 140
(br 104
(br 93 (k 3 5 0x2e4b735cc31bf13) (br 78 (k 5 8 0x17e5496663a945face639bf130cb87a3e63b0c5f95a54986d7) (br 53 (k 3 5 0x2e4d730d131be93) (br 48 (k 4 8 0x3fada96a94c92a43eae4ad) (k 7 15 0x47d0737c5ca7a529321e86fc4ca3568ad2fe5a294a92e9fc6b96e8fa0e6f9134f4a52643d226518f2ad4b45d3f8bc2508256a5aa5a7a2e97e3c8e42e8f231e26a597e431134f54b28c79568ba2b4a9266a4ae65a2e4fa4d0bf1e4fa1e8a31e55a1c479204852e9671e4bf44e5a57)))))
(br 80
(br 157
(br 152 (k 5 7 0x6bd5c9faaedf2af432aea5a7f072266c5922b5bd5b6b2b88899a73375) (k 7 14 0xc755d392a56920eceaae9ced45a6d647e72bae649c8adbae2c37cd34ff3ec696554d4757ca9d8cbacfe1e4e4a4b177f596d235ccbab86faae871846b274a727cb763e044e972668abafeb2b33813eb9a5ad7f2d381bcf44beb6a9c89d334b92cabeb327d14e41a265c984639969931a9ede703c118e698c95f8c747cdf6696d5247120d365d5474e56b89838ab265a26ad2274725dafb1))
(br 91 (k 3 5 0x5197ed72945ea5ab9) (br 169 (k 5 10 0x47c639325e8c743d5612ebf43d26cd0935fa0e5393e5596665ae463a1f13) (br 163 (br 79 (k 3 4 0xb91564ceb479) (br 73 (k 4 8 0x4d26cbd5fb345eb5ca5cc48793313) (br 61 (k 3 6 0x20ecd294b935d13) (br 55 (k 3 4 0x262c737c29d56d7) (k 7 15 0x2cf4144c2120469264bd19659dac32d9a52972899ae4c51253aac639965593144864a1d3b831ae98a2623556c193144ee22e6be44cb9289323326235d132acfe2ad4e3f1661a4395055632c89c1931b897a4c92c6b8b33f8c23593a5386ba275f6b48f4ad5657))))) (k 5 9 0x146df43d1314ed713144d4f41d0f5585faadae29253aad8f5f)))))
(br 100 (k 5 9 0x5296e4693254b3461b225ca044693a5c8cd19b79c083890a17f5752db559d89533117341) (br 76 (k 5 7 0x33466b0cc7093668c737e26166c732e767118623ec337e7637cbb30d728118666ac741) (br 68 (k 5 10 0x6bdc59a5d9c44f48d2b4bd336e33126220d646194a810bd17b91408e20c3ad2b2cd2f662b9) (k 7 13 0x362bcab46110420a3e288c2590d72956e598d744c52ced961a57a5d828b34a54c513b09c42956e61a045284eab59b4107d3350e1be7f0e48555903216be2b2852a4790727d334ad49856d847d5f4184ad43a772d2f5020873e8cdaf97b612be43b12613887f32cbb0c2ad23e566767d12665952cd2f6620a2559f4a91635671aad1632acfb7d3025487149af682b9))))))
(br 104
(br 156 (k 5 7 0x29452b7abe9546b947899876d16d2695ab90a11e6da7d) (br 152 (k 6 14 0x58889996ad5b47d2ae65a1f3d34da456e954107d21e6bcf6d2d2a24a0ae44ea822ed241422c83a85224914e8aa3288918e879be5bcf49ac9) (k 7 15 0x6446ba4e64e047d034cb49a6455a3eae40712157250d34a6a94529525ddb49a0a964a967a4b4d713bb493296a947a2c4294a9b49223ccf4ba244288bf509776d3e87d0b45fa442a4916493bb4a945285a48d34649436d4ed24be94f618b9264c952464cf64e2e5af41)))
(br 100 (br 92 (k 5 10 0x588b124662be9b45894d5249b39545410892446d98848cc539b6b355d) (br 156 (k 3 4 0x528c766a8551) (br 68 (k 6 10 0x6684d2349da4ed424461205512853a36e7446a62650e25895d5e483da49198ab209b4e8cb31a899b3d) (br 152 (br 50 (k 2 3 0x8d1346d) (k 6 15 0xa9093074bb38a942442ec7f52a14812c6da6d0a72ece28d1651cccbb6a74509875d1225881d0d53a1eabb9d1023890b3d14a6691a2269d2948d335424d0b13691a1be65ced472ad4259)) (k 4 7 0x32ada8d274498912ccbf55b344f59b4129351))))) (br 152 (k 7 14 0x1690a3495642f6d2ad17a2cabd52466aba5eda4a2b9694b48f45657215a2eaf6690fa1f6bab922549b499417a7d1944d2d2288caad1b456b3572a4a7b410bd274d244a9244ca31ac2fd56a76743eb3424cab66b3a4d0711a8fa2dcd75389a35962bd5ca8428adad2a823296d34a2890ec8a82ad33a4295abd5caa48d) (k 6 12 0xcd29f8111fc899ab129e8992b4fd1fb685a2691f6695a47d8396d84b4ac2a8a822774d5b4cd50de4d093258aa349))))))
(br 150
(k 7 15 0x19aa11428138483907b28a15c441204a9346f22dcd727f4754cb0b6cc256c6b99b07358b89c2b0af33b54cdb3fccc35cb0a9c63d5dc16c4e19d89f9a18798e83a9e8eada2440e8e9f9472de0e1a270d1e66bb153a2881344bf618c8d6c59563adb1b6717f772cf3f7094628e895e4bca859a335456dc7c998bf28cdb8f84b966bf36d132a61e2858ed9)
(br 140
(br 108
(k 7 15 0x1612ac4c5090469515414c425d5a3c902428ad5a942e133abeada4c51a9eb0c99ae49da624fc8f2cd862e25ea634727f3b36c9894a59b0c4ee7f6789b1c18f134f5339fd3c31ece27d3127e9ca673b30d7e27d034cd3b9e8c35149fcc5b71f1669f88251d4b98931204d22848127a6dcc5135285a4554492e52a9c2f662b4afc5e9414eacd864c436cda99db4a0ab57227e2f662bf0ad2857ecb30dc30f)
(br 143
(br 109 (k 6 10 0x66cfcc31795c5b56367e87cec66ce4b68b9334bd2b54234261634a260d5f2f683451be335714ecbd9f8aacfe1f31) (br 158 (k 5 9 0x4c5071c24f95761a8f1b20f032a6236abb8470b3531a3cfcafccd3b) (br 102 (k 6 13 0x25c99a9d0f1668194646d0343d574e47097b3f4c52617b3f4c50737d1c30933498e243d394cdc298cec2b5c2504e125d3254b0c16656a7461708b3a09452a66264972b7) (br 81 (k 5 9 0xa50a54fcbd2687244ae42953f4089768b0c9dada4e97b31) (k 7 15 0x2e48da1e5db0cc737c20e615c89da7e61528b932549285121f4811075deca4d0e23c902b50e13ea82429038d324b2b1aa11c379b68a1468205264f984a51c33b276390bb70a2444cc4c3112a1568d1224a14e8e12e4a72757abf)))))
(br 93
(k 6 12 0x51d5b4cc99d5d03066d1cab30d3268b1cb714744af2b2a7a6892e2062bd1c6327ac32ac2fe8e55cce7e98b5c9f966df17e9ea9e9893e2e4d14c5566696f07)
(br 153
(br 83 (k 6 11 0x3849fb4b3ed71c2b0c3cdf3621c33b55cc21c25cb7c269c24db36d254cfc2e4cd6f96e63acc1b7134ec6d4fdbeabd6ca995366a8a5168e2e4a56646696e599bee10612259aacd867707) (br 68 (k 5 7 0x584a50a1438e2cd19b710a15f93e4fdae83a4c5f9aee1) (br 63 (k 5 9 0x2e4b731ca398eb30cd40d7e4f9ae63cfd5b17eaca7a668bf3368f07) (br 53 (k 5 9 0x49b5cb731ca9a9eac8b7a285f96ee19d94b28abfa399b070cd839b75b) (br 48 (k 4 5 0x692846f96e34cb98385cc1dae93) (br 43 (k 5 11 0x5994ab704d509722b5c240ac2688d13853b3b1673360e9fd1cdb) (k 7 15 0xdf33aae6b8bf838e45b9ae83cf46894a66863b7e262ccb732dc23445f99b071b4669533f6ba74274b56b9a66d93e5fb265b98e10e33afc8f32cd336c9f43c3352636b5cc79fab62dcd332c6990a4eafd591a254972794f4509c264b360e4d)))))))
(br 173 (k 5 7 0x13f55c70d151b18e709531341c41e7e44cc32fe073d) (br 178 (k 5 9 0x89d156355c83d2d1b4e46f8cb645136656d0a1b491b98a0ea787a073d) (br 158 (br 129 (k 3 5 0x27687a37071c33f) (k 7 15 0x2fcb341d5724cdf192324d12b93141e8e2ae54aea8d993310cb66c1d4e29c8dcc507358baa37311424093268da46bc1cfe2a4c9284b491b3266283a9d122ea8dcc4baddd070a7509024cda5270f20e8984f841b1d56a120450a6465b24e153858d13a3abe4f9b6a11bf572b85aa9d57308509c2a722747448b59b7811a7c0e74a3e3d7355cfe35ca994f0f41d273f)) (k 7 15 0x10733e41cbf36e7631cbf89cfc2fcdf5ae7ea1d8c51b07570d3838b89c33b54e7e89a574b13b2655f685124fda13d8b9368c34b9a1529666d4b75b444d4bafa746d6866260d4b83c3c2bea132d579f957b4a9283c6c9fa26598a12051218e59c4f4339))))))))
(br 131 (k 6 11 0x52c6697327565410bf3353d27a44aab5928f515266663581142a4d456227f4727cb74ee3ee10db4fd534ee3e5d8a89c264cfe8f31) (br 129 (k 5 10 0x23ea89be9ca82c91834f55336e3e54527878509730fac93f89a76d9) (br 135 (k 7 13 0x19248d35695656d5058629a59d4541938b389b645469a2974d6c933aca824cf26282c6a96d95467ee126e17abc952b1274c9a38c318689b6caaac244d4bb6d1db215a145792d51258aa2b92a2c91b689b663f31) (k 7 13 0x27a99c9c70a97470d737ef33f0c7a3a67390c76654ba3cc41b69fd6c6dcce4eb3939524c0b4aa5cc68e4c5674fd8ed92d2a09494fd474cdc251d339c89ca83274dc61b1db252557366631b266a6ac66caba9f8d0ae270d6cc3ae2adac6aaaba619b73f9c8a4e057b4fc9fd75639889eb84c956c4f8cd6196f310b6d6d9a9ed0457eb69fce6371f))))))))))
(br 112
(br 163
(br 157
(br 97
(k 6 12 0x10d3f5012dcd71a681c4d3725b0f24e81a6e89cf495a74424afc9d7e9ba1ed912e69a1e52d0f5b90f44d971f)
(br 85
(k 6 14 0x6714c809b2a30cd98a8a96c3d2741c2753d8ca06809fa84a4e87b7c14f19495076facc464fd495096fadc92a4e4b96e4b61e9ba0ecb0a78ca0e4fe26d7)
(br 91
(k 6 15 0x26283c652549c4c4a535e32929fa87a1283a9c93a5a929fa83cf483a1eb11278ca669ba56a6a4a86a1e98c0435d078c9fa87a129d0d34face958d6659362132752d671f)
(br 43
(br 107 (k 5 10 0x4e666a59be9fc652725a7ec0c5f9970d26658a5707) (br 111 (br 143 (k 0 0 0x0) (k 5 15 0x22545595264ea7b1940d014b4fd24b0913f8cc9d2b25b0f)) (k 6 14 0x43d0747c9684c50f4652d518a6939f90f83a568fafc5fa6e5387f8fa4eb317f32e3e9392d4261ed3)))
(br 37
(k 6 8 0x22d3f21e93a7c50d2689afc49d1f6facc8ca0689a1e37e3ed3042b4d3e99b2c81a864ae0e89996d7)
(br 31
(k 6 12 0x12799a86b1a26bf266b1a8621a26a71be95a8c41d2d425be95a268fa6eb323281a3e89a1ed323e8394e5497259b2c2e46fafd264d996d7)
(br 25
(k 6 11 0x471dd26bf060b7d26a709f6fa6c465266fa1e9ba8c47dbeb323e6f88fafcb123eb34fb4c8fa0e4c5274b52547d7ecb13f8ca068390389996d7)
(br 19
(br 107 (k 3 4 0x21b0129c9d) (br 111 (br 143 (k 0 0 0x0) (k 4 15 0x93495374c5392753d40d013f52d4252b49d0f)) (k 5 11 0x41c0ee935192e4652d87a0e93a3ebf23e9bacc87a3ed3)))
(br 73 (br 107 (k 5 13 0x4fc9b99a7b1949d2b494fd405031674fe6681c4d07) (br 105 (k 3 4 0x37d1f40c5faeb0f) (br 101 (k 3 5 0x2fd1325b0f41d1f) (br 89 (k 4 12 0x1dd0714e58a729ea6281a0296a1293a3edf) (br 95 (br 59 (k 0 0 0x0) (k 5 15 0x404be3fcfd4314c87a3edf0d41708e4fa56a5305271b4a4b16baa5c92a129ea1a98a1e8fa5707)) (k 4 8 0xa566a9c95304d126ca3)))))) (k 6 12 0xb335cdf1fad3152af9194b496d34a22d17e6f9a68d21a87a2698a3e9686fc953727f2747d2d1be99be9274b46fa0eb1366b243d2747d2da68e426d7e4ea3e53996699be81))))))))))
(br 132 (k 5 10 0x40e1b2b20f1943d5b237374e49fa0f1f1faaa89fd550156a3327) (br 126 (k 4 10 0x56cc141d2b21b334c42c61b2d25b0f49d39) (br 134 (k 6 10 0x2c4abae6a4c9466ccd31133b28ee5090781cac6baa29e899b5cb35894e5b9514f4a76fa1f2d13f2ee6698a7b19) (br 128 (k 6 11 0x37cd747d374f48faeab6aaa9ea9427b1993a4a9b9772f4bbdb63eb32ba9ba1e8ca7a4650f92d6c1a66fc7d0fb689ca931f43d9aaecfc4f637692da66a7b31) (k 7 15 0x16d52469b65632ceac9b3452963ab6a2938d5da7a47d575258d5891f5dca5cfd076cc6c699075394334cc3305b2634a334cb7335630f145838aaacea5c7e7e28ad2cfe56565855f4cd294c14fc66d564e134ab984756d487a562f49f32e0e93b664a2aea5c7cbbb6252983279ec64ad86cc6e4ab2a06aece4179b6d156566632464b15954966a7b312b66ca1f2d))))))
(br 166
(br 157 (k 7 15 0x21f2b40d674f428a6ca67018f9ae95a0693ce4297018fab28393d47d3789cc449e7a1495f987274ddb28098f2dd4999a621af334de270d1b268945272ceaf2a2a548916ad131a5a9b3498f9491a65bc7e6689c2458a129f89fc1db21629330c58df56b162b78fa7a2671f23f374fcd78093386899c7d3d89c952d) (br 132 (k 4 8 0x809b22c4cd8fcdd3923f3343456aa327) (br 134 (k 4 6 0x80a7b2b2c6a5ccc5ca969ecc525) (br 126 (k 3 7 0x4de7b1b4c5394b50f) (br 150 (k 0 0 0x0) (br 152 (k 2 3 0x10152507) (k 6 15 0x57c87cad332a6618795256f1f14921e5c9b2aba935349953c7907558abbe90f6190f524ab21ec33790f2c4bb404b95256f2523e99a5739)))))))
(br 169
(br 157 (br 143 (k 5 9 0xbeb1edf1a6cb18f5863298a02bf1a62c3194957e9f2de33a964b9096f9013f61eb727ec3) (br 137 (k 1 1 0xd9) (br 135 (k 4 7 0xbf34e666cc653719b2d) (br 140 (k 5 13 0xbf52c5392e6bcfc126bf53c9f40c7f2dcd79993a4cd03ad9b307) (k 5 15 0x12b0beab25271e5bcccb156cd94fe4b073f50140d09))))) (k 7 11 0x4ad3f10753e373d4dd390d98dcc441db280a6e868d987c9427666809076ca7b1910d99a0695a4a9fa1f2d27e998b74acd9a295752d339e8bbc3c5baeeccc6c83aa2be9b345929454f66255d0f969251265296f458093f516131f))
(br 157
(br 143
(br 126 (k 4 7 0xa58df89ce55151458a273120f3d) (br 146 (k 5 10 0x1415c57d5acb717a2fcb1bead65b99b0927e84a8ab1897a5a665b98f205bf071a659d776f8ef13) (br 132 (k 5 11 0x17d1e49d52ccd1755aefa34cdf30cb75aecb49544808cdaad045aa67393665b93a5e89cafefb45) (k 7 15 0x26649ccd4cc1b37dbaace24d9b3f52eab1913f8c91993d255114b59d8357c95addad5948119aa52ea8397f7d8cd146692e699beb7b02b1ad6a5967a2cf437f0a1552e336b660a7e89ce4365658ca7b31))))
(br 108
(br 131 (k 5 11 0x1334c5192e452d274fc93cce4a86a1e49d33204999763298a56bf) (k 6 15 0x80a55091acb113f4ad4e4f91352c9f659a70f081232a88db6b565394b64e49d4155d59928b5ab327809332b695a7e59c9e1234caeb029cd5d7719e2625e9e62d335d61ebf))
(br 128
(br 137 (k 5 9 0x1396fcccd727e36f5757c9f6fcc4224692e4ab30c9f98c3d37) (br 135 (k 3 4 0x43495a671917f31) (br 134 (k 4 13 0x292bf29c9f59aeeadc9d3f53d374c52b) (br 146 (k 5 11 0x27cbf2dc57d6f5b5dc56d776faae53a24974dcd71be6b8d7b5cfd31) (br 152 (k 0 0 0x0) (k 6 15 0xdf53d3f13f2b672ae9fa1fab32953fa0852ab67f55c3cad4c2a93452b6bb91252a8aaba873d4fe3235d3f81c9c55d4f35d3f4f633334dc9fa6f2b))))))
(br 168
(k 5 8 0x14993a1e99a630d06b97eb14ce1b2d1495064e87a8b09)
(br 88
(k 5 8 0x11317e35cb741d2799c3435e664cd4b4fe0e86c9489a1f09)
(br 78
(k 5 14 0x4f8fe112df41cd74fe67194dd394c52b44c8cc3d09)
(br 153
(br 68 (k 6 12 0x7b538ce93afc4fc635f9a67f27d4f43c49d0f5f8bf2acb353c1c838d21264f0d4698c9fadf02b6aaa4a8a9ea4cab8ca6243e5a2fe1ad7) (br 63 (k 6 12 0x14e98a0e6b8bf27cd79fc6437d0735e330f2329cc9c9fa1f2d3f4609ae17e9383a7e4c61a89c9509) (br 58 (k 6 12 0x465394c52d499077eb7ccb10f41d2749afc5fb5c43d4e938bf2ccdf8386fa4dae305029f0d78ca0e87a62969fa92a12b7) (br 53 (k 5 8 0x1275f96e6bc1d4f17e6bc3c305074c63289a4e2b30744e4adf) (br 48 (k 5 12 0x2eea5907c68df55d4f35d07b3a062fc9f35e7f193f50d21e6996f09) (br 158 (k 5 12 0x29e6b8bf35d4f37e0eabc65313f52d44c83a2725) (br 188 (k 4 7 0x86965434725150d26c6487c242fccd83a7f25) (k 6 15 0x1694a8f31944d394c52d3f509040ab3554b443d8283ab252d96329ca62465494e531899399388120ea4a6293add8f86913849095264a4d))))))))
(k 5 14 0x132506bec7ae2a4c9c93abaaba97074dd2b4b53124f0d3f513))))))))
(br 97 (k 7 13 0x1771b4ac8c9faa887f25c6d4c60235e0617eb3544bb84c9c86cdd3f262aea5a7ea124dd694c6030f1453064eada7e46e4a236a58afaceaebbc667a466724f6629683facc974c602296a2acd5b4fe131f) (br 91 (br 181 (k 6 13 0x81a86a5a6296a4e9292740d0728d438ccf5092135127a95a4a9ca62968a541e131f26ea1a4e8f92547eb6b493747d665266301) (br 193 (k 6 11 0xada6259c05514f498966b4ccc80a131f25a8fa4a80851c0572a489d4055b2daaac7d3d8c91f41c97546124cd5b2333d25692c04bb23298a7a92a5b1fd9884a5b3329c8ca4a95c0484aeeb377) (br 199 (k 7 13 0x4f5192744ba6259c051f23ebb23e879ae6090f4b91f5991f4960e930d69993a53a3e5d94f35d0f23f0749ecc4b966839014cc8ccf4bb24b1f31e6c4252d436664667a4952b809258f9ec4de024e94e5daac6096683898ab7014f493ccd1f3d8b341c56e029ea668f9ef664055b4f49bccd1f2ef364053d2ed575f) (br 205 (k 6 10 0xad94791202a8a668fb347edd48fd9c8fa4b3d2b699d644952b809194352d33575999199e976465314f52d4963f77) (br 187 (k 7 15 0x13d27493a5692a6259c0493a12bb2329ea5a92c7c8fa1e49d0f4b919494fd6088cc9d0346c6f97f1f53d2b59887ccd5b4955147e0e930fd6092743d2e136df32d6647d258388ca5a86ccd3d274a712eada6259c04bb1256697ebaa7b1f3186c8f9094e85f56c972ce025d91f43c7eb048fa5cb323f0749ecc465094b50d999199e9194952b808b14f52d4963e7b20e848971ac938093a53976ab) (k 6 10 0x8fcc55b5a44663eb33050713156e029e92799a3e7b13d8c9fa86a0284a4c49cb34c602465259e976ab)))))) (k 7 14 0xa326e6b9ed9b21e84a1a92a32304b341f06364f75926e539ae49519ac8a70d89c84a1a92a1e8da3f6b17e3064e53a0e6ba4c86a328fa946ba0e37d0f35d07498d741c8794e3698259a0e93138d741c6ba4c7237d3743cd741cba4cc65a1e6bc04d92eeb241d094354a13b3d24e539669b996295af0120684aec87b66d6ab)))))))
(br 143
(br 128
(k 7 15 0x13f5bd338c936a30b130666b79fc2cc4c572589862e566a313f5554689e4c2b19d4ed316729e66a584d9666769afca39875350e9baff0f0d3aeea759c5f96747698cd2b51a2e48751ea213659ae4bf8c9829bb7c3393959cfe54ca7ccdbe14e4fccdab266a3b78b930c9169931515094661eb7)
(br 146
(k 6 14 0x504bece4aaa7eae92757cb74085bd35855dd5b4fd5fb08bf37cc72dd625753f98c24a128a84a9663abe5b8d90d9599834160e4f071a634c9f54abf13)
(br 132
(k 7 13 0xb89c4b12454d1272dd51a6afa368a34cd0f41cb76697ab914117d28922a0d25155c9f4a2aa2a499ada858d273a16458aa349c2af2335795ca5499aca8a85b9be9cb4caad46ba19246d95416697a29d9731d472dd51a6cc48a87d45545be9455e88ad4589504614c59b19)
(br 152
(k 5 9 0xa9db5652f4cd4f4a0919506ea31cdfb594b14ba9ae6c737e0e11aad274cd9cc554d)
(br 156
(k 5 10 0x60a82b952460a7e8a89a4fd15be8ba204a15f55a304a166c6513)
(br 140 (br 158 (k 4 6 0x185454c11839398f0737c2d64f6b) (br 138 (k 4 5 0xcd5f4518993058f5119aa8a8349) (br 178 (k 4 7 0x186c4ad6b31365c97ac115aa521f07) (br 162 (k 6 12 0x22461c68eabc9b2a11615e67e3694a83a0466a56b697a6cb046b6c2baa0f510cbb68fa5697a66d042db0725775a8a837d) (br 96 (k 1 1 0xbd) (br 160 (k 3 3 0x3657920f51) (k 5 15 0xbfaceb9b133f61507c6b6abc9b2bed84585b2bcdc419b610a74aefab6dd67e59a0f51))))))) (k 4 8 0x16254982895b4a0ae4ad18544a823e95b51)))))))
(br 128
(br 135 (k 6 10 0x2dcd337c6997e2fc50a125c95c619ad6f2b0bbafcc327da6b69fb1322aa8ccc7e9be37d153f65719) (k 7 15 0xfd13f1665cc25be55e0725066982df8cccd3109f9fadf8ccaca8a32699474fd572ae9fc944d9a7330b96697e60c6451d57b4a83316fc5499a9ea382867eda4a1555bf5751e631322a2d2a0c54a19891595a9e284c153e32b743419a7ea9e9fce6324fe622333f55e4a4953153e1a27eabccd3189b5c35e2a959fa89a8b37))
(br 138
(br 152 (br 155 (k 4 6 0xd352d571a70f12d5057260992df) (br 135 (k 5 8 0x14b2c45298689afc6c93a58ab454a32d7192cb23296992b4aba2c6b243682b9) (k 7 15 0x1755a45acb73f93e5697e65dbd4b0b9325414654e438c14656e2fd3363969424c1325194b68edf0650f451424c109b545123897e5cb252d505bea5d5c44a325699619c2b32c5334d7e464d36fcfc63a961413fac4a92e6ae2e67ed715757e960ff9f365571ce7e63855d633fd7d512a743465bf07))) (br 140 (k 7 14 0x1075ad254b4286b996933b8a4a41cd743e7a212df35e728127e1730f192c7938a996a73512eab2b02606b2b6a5a92a7a9c9654e54be89594953d4b76228cc7a8b0427a7f364c72de4e878beaa77599a7341) (k 7 14 0x1252c44cc83d7d4b93a825ca6e3045cd064a9589e97349a8b2460863b0692bc83cc942364f495e537c0893d25374b6e2b485cc9d3743e82d91336149699b255c912282a8ae55aa4a1b3912754539a4a56181a4aa3274e52b5061a17281169a4882194795a5125cac64b09)))
(br 140
(br 108 (k 7 15 0x5332c33a866586732cfe5f8568cf7f272b7a964293ea332e7ec70b33f9a64fcc10ceb35f85a92a5095a9f98259afd2e2cca74f89f8fc170accb63c9c50d8f4f0c32952e43893dad3e5fccb63c3c52972195b71fccb94eadd8c4fe0c53b0632ca72967ab313e4b93d4dc0d439389b2e5099290f4fd415966307) (br 158 (k 4 8 0x35d250a52cc97939ae294b34c68e2fe0ea7) (br 83 (k 7 15 0x27edf35c59c9c5ba7210c9fab68913254a5ca540892a8a96984a24fd254b4e2224972866596ea52cd4212e4494abca84aaa5a71d8892a8a7ea72892d2c2d9579c09691bbb0ad69ccfcb3a885aeaa7eb7d0d14284b1c5cb5cb798d1d07) (k 4 6 0x668a36097ad708b29996bf10e2ba4edf))))
(br 132
(br 153 (k 5 9 0xb0ab74d5461aa08c72de93270d7b1f4d2cc59ac55f93a7f25) (k 6 15 0xc0acaadaa21556ca446ca75811b351a48a8d542fd3f4ae9347589479c8d9a0c9c95a8b0f44c89cc49f96e6f92640a0e27f2737cb731d075893f41ec24fe62103274fca3c1c8398eb14c5b325))
(br 146 (k 5 10 0x93b65310d751d2d98a729e9b3130525834db660f03139a38d957eb64e53135e670d) (br 137 (k 4 6 0x4c50d4e463a1ed94dd2d) (br 135 (k 5 12 0x1865cd36a230ec30d93a664ad33a0b65311721865cc35b32d) (br 129 (k 3 7 0x29a9ea72bf6cc352d) (br 134 (br 149 (k 2 2 0x4e54f) (br 152 (k 2 3 0xd741d37) (k 6 15 0xaeb0231d4ba8d34a6d852d29aadd264ea78cfb1ebfabf272e60e24e9f53e6ed924e6bccc1b258b04a505f98ed9b6aceaad355b93a9e6bce541))) (k 2 2 0x1bf3d)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, true), (148, false), (139, false), (142, false), (130, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1.main
