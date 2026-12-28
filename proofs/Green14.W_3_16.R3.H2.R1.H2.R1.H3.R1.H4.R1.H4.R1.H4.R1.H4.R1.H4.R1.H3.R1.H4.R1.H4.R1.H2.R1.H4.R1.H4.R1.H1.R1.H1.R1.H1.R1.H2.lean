import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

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
    ClosedState 115 238 (0x10000a0048000000000000000000000000000, 0x440001ffa0000000000000000000000000000) ∧
    ClosedState 115 238 (0xa0040000000000000000000000000000, 0x540151ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 94
(br 98
(k 7 14 0x33591593c97956532949544a6aa9a9494de7a91051cfd132ed3220e369544c89241244f21049144a842147d4b93e488531944fa252b418d6142972bda66d86b104971952b41c21d624fa5f7351ae448902588915648124a0e2ec6da14914487110559225793c883a8cdb5cb8421692b6ac2508286b6b2db66a264890f329594a19e991194a1a2c241129f20ea72857657922699b66d57362546c9)
(br 92
(k 7 14 0x959665352d448eb2915a83859c9cd34496f1f4eb1526a239c26992712e57b4ce1ac84a3855196adeb12929d9552b5675ccaa96756ae791247795b4a6cad0729b4996896a930722a6b2aa96a2aa4a2422515b09d4fa2acdb1ae639b66b29a8aaf2752c6df0b)
(br 86
(k 7 12 0x2dc8d42c9ea2a9321646a249ea6e4a4912a9a967579ac8556a5895a559b693d5bcd298ac4bc929938d2988a724d69b696d1a616c10b4cf5552357944ab217589a17555e652e117658832a7f3d85a5309)
(br 80
(br 152 (k 4 5 0x34c551a69ad34c11153ca9271) (br 158 (k 6 13 0x72492654d1265884f963712777d4c8b1324991a884a4e9ad313234a133529a5cc3f2ca6b69c9c4d53284a9229cb1c4893525095be9a551764994eb711b5a589127354c8923ca9271) (br 182 (k 4 9 0xbb1d4a72c2cab124cae2a6a6b0b292b1) (br 188 (k 5 9 0x1d444a12a48d4b2aa28aa8ab7ab29a934a2a6a65) (br 200 (k 5 9 0x2a2bb1d4a72241c6cab8afa96a9a9ac2ca4a6b15) (br 206 (k 5 11 0x69aec4d54475224a7071b2afab8949a6c2cb145535) (k 7 15 0x30575455051c5350c11c6ca30aa23a94e176d329d122e289544c12932d292712653585882d262a7d038d952d2c2b4982b89330b4d5153e9623514d4b53585a665899422a968d44ccd6c2c4aea25a8ac2cb760899524e3b514d4d61658a2ba9)))))))
(br 152 (k 5 6 0x29d1534c709a689292349c2489c434d12224c132a12d7) (br 107 (k 4 9 0x53b84994546092d14ea6cf5795548170a2471) (br 68 (br 64 (k 0 0 0x0) (k 6 15 0xbb454852c5094f422ba94af12da96b5367a455514f59db992e8da0aa710b2354f9120a8aa5a9ede4609621630b1c48d53d8444c832cc7e4ba36828d755)) (k 2 2 0x29d15))))))))
(br 150
(br 96 (k 7 14 0xa4973512a37912a5c9d4b49c2a8973651c28925e20a97d4489b8666a729220abcab351525124a89b334e156ac4228ea5651aa6949a0949588b1236f2564b9b2b1444d723ea1a6d9621729f2c58ac494a2cec4a5f0d5250f46dc224d235bca44ee6659aa6d28992e549b69292e4cd5b4b162aa3010a6a53494ae6643549a994941d2641d3f2b52b9185653e992b4b115aa5292e127691ca6270b) (br 112 (k 7 14 0x1292b4991494ae1694ae45691b5cac4b52dc6c58929e9ea64ad6152e28cbb2bcb74ae462b416d3256c4d1b599574bd359f94f2ce5ba1f554ad49a6b145d96a5895a94a7a292b3ae616d30ad4fcb35358a31572db15a11b9ea271227a89b48b15448d3490dac8c553692cd) (br 128 (br 102 (k 4 8 0x14aa6a0a46a92a8a24b9) (br 98 (k 4 6 0x991354cacd693024c91aa2d3494ad25ca92b1) (br 109 (k 4 6 0x5244a4b18594d9aaa2c7) (k 6 15 0x29b0b29b3554454d4a98adca696282a521895295b4d5c4b14a616b69575366aa8b1caf2345256d5a4694c56215ab126572d3)))) (br 92 (k 7 13 0x34e0e898b0c1d0f4c6a2b109b58a9a5594a891362655169aec9da9a5454dca955536e2526829a93f41d234d541588a0ad3651d579224b152c2c2669fa7691b1e169a976578b1264af2dda66dca427e6a29a9f949b6166868621e8fa9f4c97150453ec242933352c29dd9562c5) (k 7 13 0x568baa8ac45894a5697685a1a9e9a42c58e6ba7a0eaacad2b11f58a791a666ab22c4bb1e60aa698b4918eac8d25658b2909eb350b35cb52ec98b1cac99ac5589291630b528b1294b32d556892b24f52a14916d65810ea55282cd6286956885d8466d250d35a468eaa0a6aa6b14a4d445c53ba0cf54299)))))
(br 87
(br 98 (k 7 13 0x5d3366ab924d092242d581868fa56a7b295242ca52849128d09ea259a26e892e60e214892445bab4b2a3612224911d44895b41292a099422549a8929b38ea8d86b8483a262e83a8929122424a861a0daa12d44f93685b68c48fc8994f732c22e90a814696d244fa215891747d9eb242d4c9236da594c14545a234c15549a2e8a728c932cb6d454499733566a521c44921561095848aa5d3367ab1) (br 100 (k 7 12 0x2dc9b23542bb1134da241343b16e8344d430b113868fa9eca423542b10b78a86b226162247d214995d962d10d32dc9b8a8fa26d761770726691ae7272de1658ae4304f6a09621cc830819fc4caca8e1626651c35312e5c21365d90695ccc735ce4e10640a25554351aa7) (br 104 (k 7 11 0x4f4cd16a5690e2feb3add272921a5696f0520a9e8fa8695a2165dc8c935ba644cc7324d3248c934ce521549b82aac2de020aa752b61642d262d50b44a94948ab24cb92d61626475214892e576e126680a168a9294d5419e965454a0cf505be91e525134dcba0d7234cc7344c4bb4c2991e932ad9ab1) (br 93 (k 5 11 0x295011672dd5a4db844990eb12e449a26294991cd2344d425c907385665395ac1) (br 105 (k 6 10 0x70c2d15404b72d48093e8a8b2a6a9eb35625ba843aa528091270832b344d17562b91265ca6c2b4cd2e602b3) (k 7 15 0x14e0a232ab616e140423512a12ac448ae26d263a94a26d0b1d4a74a5c226d56c111a2e893a6a85a7aa12170166ac49a9c2136891d4e160acc5391258ad466adc44a025389aac458a02b766ae4217015095a404b124cad28582284e120249b05662c56a49cb330572db))))))
(br 80
(br 100
(br 62 (k 5 8 0xd32343ac2c82d44b2a0b3310b5dcf45d9a6890e61b4a51ec9941a26a7) (k 7 15 0x10b154538aa33c9cb734cc50b726d7644869aeea20a26d62949565918ad34a68b434ecaa298a1775129268c569a3d115b6df431487b2965b68bb3169a29b495f62a8d024983655d8494c498b05398a8ab264b9aca75858a6abe4916e539469962c34588b2d851543616469a6cd16e5398a42cb734c7614e5b98a3d18a6d15653934cd338c52dc85aa26996e62e14a21775f26cc52dedf3d))
(br 88
(br 158 (br 154 (k 4 10 0x1320e99a5689a3894e89a4d01) (k 6 15 0x7145a53916db0ae74942585af97558676315272de476513284eb415ab693966a121445a41d0f5f2033b48cabb2b5b892d29c9391a64da2509b2df454d3348ede26f09524ad264a25d4992b52741)) (br 102 (k 6 10 0x56d6549504a89562170a268b922449628c556d942b6b242452a1cabb2db480aa24064f0518a479a9ac8c5345262884ca4d51566f335) (br 70 (k 5 10 0x15942451404a52025d9a26285244a13650aa52c545d8a249a0305) (k 7 15 0x2729dd9469cd541025712c29c90a75264ab41462a6631cc5809011a689316ca4e489265415649c8f244a82a58aa0aad1392b551b28b44c66a314a5b28ad0ea9c9565653956d946288126c7118b014dd5b35b696554515be8f43a95621c512ac62d654156a0a4d))))
(br 130
(k 6 11 0xb7524db334639ae6089caad9a3ac546696a8929c8d89ca7c99294b76089731cb36d9ae66c0426d4a5596e23446a7c9b2dda22949b2dd82518ab2ddaebb)
(br 82
(br 160 (k 6 9 0x676c4515bc5b95a668991d5822ca8ad35730b0e641966a70754558259a4c4ab128d902568d335c82bb) (br 154 (k 5 11 0xf24c9727f1730b22a3a965b094d5caf3332173d29c265096696a9310963973010f2bb) (br 184 (k 5 10 0x44a72b4ada5cd94711825da6c60adc595769da2ad3) (br 190 (k 5 10 0xb92722ca1244944538ab5da02b48b231cd12ccb52ed1284e242e52a31c49aad9a6d9a45da2a99) (br 196 (k 6 9 0x2ca44ccc2d4939e94929d09b29130b0ab639666b96e5a89960c0405b4d2ac994a856912c6d34f2bb) (br 202 (k 4 10 0x18d4569a368fa4699bb920266a0499) (k 7 14 0x1090d73467a46939225695699a8690b15abb2244b95b1519b01a69a44354d348e4268fa468bb4048956a1a66a046996925c81212ad85915404d23d9095253f51527bba5e990a742e7a173732b4818a8ad10256c2c5526c8d2de020e443692692043695a409e44f4d24f48d1c90266ce57917640c24868fab9b2ee49c8b2bc97231cd336ccd4084696f0129a98c553d27a3a956bb3493d6351540533ad)))))))
(br 76 (br 154 (k 5 7 0x2ccb916a5c98a166ad1b7029f17668adcabb023c91edb) (br 160 (k 5 11 0x10d4f46d2b49e97699906519664994eab115688ad3c85f1b4c15dadcdb) (k 7 15 0x8aad1d4a4b1b0d3356d11ad68eb150f2305761a559515a2101568db81173731a29e98b494f99a22ad1304b928ccd5589f15a5397260ae6a4c2c8d4bdb74d14d4559f468fa66901525154ce1b9528abaada18a68a930d234b6a2680ab4cda6e245350d80880d36669ea2b7d21a202ad15a62cf50d3369b71))) (k 6 12 0xab1b642a726d6357d1f53d0c53695a3ea1a4999a558ad6da04890c5a68ea4383489244882c133485976d1558bb212d15b8c7315b636ccd3166a8d))))))
(br 73
(br 164
(k 7 13 0x2ac70a9c599c23053ed136c25d4ad708d689c24f8c1424b352aec2e8fa4f50a3852a38582254bb29d1ab713e52946d32023856640582cd1a242d0134cc1236da1828d416fa2e8b2a52a08f2d11a2d336e7a09759956d11ac7723c47b5ca724e699a26ba259ab113b4f5c230479346823853d9494d385323353d588e14a49ea66f22aae14a68ac5)
(br 185
(br 132 (k 5 8 0x1665da0ed11625194a5bb4c58932cd36c5047b2350b709b611b6d202ad4f562c5) (br 76 (br 188 (k 4 10 0x105588d35b2550129ca0c348db348994f3d) (br 180 (k 5 11 0x5b49b2fb45612259126aa0a777f1055b9c2136ad589c513182a7) (k 7 15 0x13526ae121a9ed04628b72cc44a0a8ae15516896a3147d6085d33562194b5414b180e249ea82282d296ac6a1f3d40713d910da0a6a9ea3697ac216ae12c486c149ed0713c926a708d130482ac43ea1b01c4ee4314fa4155a66a1a4368359))) (k 7 13 0xd1404c12dabeac4415a24098258856a448126256b044551323d5a66a7ab1406d226a66da53dbc9a46098a52862db48f588c11f4e129ad1314b1436b22830d4f6f27920a688ab2eca77094a4fd4b49d3b4bd314f56289)))
(br 178
(br 132 (k 4 7 0x9e91a66ac4bc9a20e268cf4cd58912c5) (k 7 14 0x183291847110143531609a414b0d4c54d609a662a7a791826999a6296a5594a89095b6889569a64f5ae6d96d0b58a4f44698aa8a24449a59ab10692251a1e60a1a545656522529c8f28d4156e565391e52958931124692254ad103cae33d555312629ef2599449314f43161ace91ac4aea9e9e6f2262689828911249ac898a1b69348ad5f50d27a68d357546e524f42b62683b449ecc672e1))
(br 192
(k 6 11 0xa6c0453602b7a536118a6694e6bacf5b44ca6ac33d4c45596e5d90b588b16293b294b1505359e8cd314890b3689766d98a995e5598a905264a536e0357)
(br 141
(k 0 0 0x0)
(br 199 (k 7 14 0xa6adc80a9ad713f6b94ec3d6cadd9c27f015455b82a9b6144ca6ac33d18331080b4cab2dd9a5a97660810ab285adc9f916ab11ebb6885da7a85add07294ab34d363049eacea9ac5ae34cb56d8aca12b726a8aa7ab136d8b57) (br 206 (k 6 13 0x13553497a9b0109968db4add84b0c4c68ac34f4c494ac33d0455a280add314269a6d89ca12b736e6a829514f446aec5d96b0b708ad5f45d234cd4f56357) (br 213 (k 7 11 0x53461cd768ac35b59c315614056e6bacf4f29b1306be26b6a88ada6ac33d4c45b4c5585019a96d5850182889454c516e6dc069a534a5414e11855f509adacf41869353847b4bcb1989093847b42d3b2c5355067b57) (br 220 (k 6 14 0xd114dadc04bade49aa8a66a9b6114e89ac2a6cf53127a98a024350144c58a03551c33d58466a7b792b689da532344e12c53d9c8a0a6b3d2354d3c858d8531ac858b161357) (br 227 (k 7 14 0xa6d6c5f59ca717f68aeb791a262db4336fe97a9aa7c04bcc4c56a9b3118a3169b3d12e2c5660421dab285b456e51859d6e83b449b2cd76304b16b84a95a31adca528c84aac80acd9a27ab12d452b34b76989b34db64f42c53284912aca145b53d27b7952d32b4912848c4589358b57) (br 171 (br 66 (k 5 9 0x1e4c1314592245061abea7a6688344ed29920286ac298d646898b09) (k 7 15 0x4356d1825ad34809154c91284ab4a6a833d2024aa2640866cd16212ab12042c852c19c90b1ecd10c5bcb044aac458a7b391629e8f769565322c512294c52c4f22dcb33161231169426b6a7a26454adb6af229b4f16313808b32d61a405152c6621629aa8280b449aa82cd36e7a6914a6d8b55453d2edc262a022b36d334a0cf562316124d)) (k 6 12 0x30e6bd6ca759cbade4455a262db44d54da794fb3c04a2aeaa6c4c93ace5b9ae698d759d276898b6118a699014269ab0cf4699af31))))))))))))
(br 66
(br 164
(k 7 15 0x68a82a5325050b1689292c5822e5925358a6d064d34da82e74324992969b8d21694a2a264db27cc962a025d10b4a69b7d252998a58594e29cc5406da8a8c9829f4949855bd015898a315933d162535653859d42484a2b6d628e212284b16028d0a523582848b7708a51e572594afa358b0d11a52a7a8299216f51384c55655f588a541602cd)
(br 157
(k 6 10 0xb919a234c9a6a6ac529e9baea8a87db6b44234c9b28c5a6a0b610a5688a0a536f11385589933d16331066d65094a51a4a6d236cb12dcd73360b01)
(br 185
(k 7 13 0x53a02c12c4c51056889270d6458b32aca245d8b12258b09055d04db408795054a29cc5708cd58ae41f57298a7a6893d62b248aa164354d4f4a2424992948d2c4e13270a29f4152d534bd314f6de325053e9414bd3344eb2312a52648d2c5594160357)
(br 192
(k 6 12 0x10b4f4a699270e1498a7b6f564aca0b0121294992505374d5314a7364a4c92370a4bd414c53db784699255a0c4baa6631cd2344cce2358520b0dac94d565354a48d4160365)
(br 199
(k 7 12 0x12942499324998cd2349ad853120aa0c36cb592c2586ca989a354d13ace6c224c14a6ca849924cd1360d4dace14ada2618329424c9b289faa2a5a8365acdbc44a7a8a98a0a23cb845d21268a9462b2505b29f4a6962828b19a88318c6398aa344ecb01)
(br 206 (k 6 13 0x829939b4f5852629edbc829f55926a82963010e1ac8b144868ab57d43468b847d6553d948c584855ca4e12c5723459365) (br 213 (k 7 15 0x264a52c4e113284ad264944263234ccb31de6ca0a7b6f2269bac286a635922a62a7a7d12f4c69a58a6a2c60b0127e9b8a7e4e5656501a592bbd90b4af8652f665352f4d53dc191518e6698a64a8db3319933989f16e4f9565399c5891b85192829f46494498d6666564c1224caca468c24b95986898a56db50d4f531918e12c48d3262765) (br 220 (k 6 11 0xf359125891a25898aca9c329163091c2204b11490d534f2564cd2b682b929a9e91a66b24a69c25a4c92b4a24bd33585314f6de18acd23470a0b0dcd8c53e9614c6b236cad334b14f60357) (br 227 (k 7 14 0x2c4c51a270d64588b1aca24689825898a305c2caca44a5594d4e12c6aabe852204694356d2534d3c9234a56956467a0ae431546318e63156691c2426d722c4a568a62c929a708996a569424c928851c8cb368c5699b3326251cd8adc8d4b4ccb3cbd314f6de42d3d454c53e84d6db4f4dd1343531ac8c491aa526535565052c60357) (br 171 (k 7 13 0x2474113284d3491946e1132d4ad2849925121256afa2e8c58699a85884c34aaa137d324a39b05199ac2a895559c85d3e8298a7b6f17644a7a8a8c9629f426b6da7a269bac242d15868b198d6484b129aab28291a4f5322cdb620b6d4f56301) (br 59 (k 5 9 0x14a891c28691359162608fa62b2a70ca459c24c9) (br 45 (k 6 13 0x204b1324e11c258982649449b1765b98a4691e4a92e4f94e672aa8299abe8ba505058691b590bb52a0a649f414479529029a96246a0b01) (k 7 13 0x2c4529628915a8691234d64295a25898a305c2caca423563092524a4391a541529c258ae45c98ac9162628d1386b22951227ab131460b859594870b16121c258d557d0a4568ba86a9a79505722e48d1f4d1315923f0975b8f66d87952859a5d622cca2384db37923558694251a28d924142926a68a0a3154d709627914e3c9444f9bcab1593c872248d284a344db244607)))))))))))))
(br 59
(br 164
(k 7 13 0x14618e849c23ca95667f1ac335668916e4058e1cc8b2cd82a714a31d093854f0b1c2acaca26682948a7468a364b14baa2a0ed592b301136da5d56d416fa2e88923cd7344c5668c509b6f335b14067ab1)
(br 141
(k 0 0 0x0)
(br 178
(k 6 15 0xad25562d336cc7334c519a6b96a6398a8909b2549f5896e52b4427cdb2dd6699a46c127a98b845994e62c246898ac9082a136d234cd2ef3d5888122479424c152862ac4c16d9513150b7099357)
(br 185
(k 6 8 0x1792833d27b3126a82d844f54e59f0669eb76b2dea7a7eb3d3499a172f15944d3625c8f698c56d915325461c45296287a4e9fc056757)
(br 192 (k 6 13 0xe1629b66698ed1acc565678313722c8726eb725d6735eb685b4c6b9b66698e64c4d2322a14616cd8c5b78c51dab2414db2960357) (br 199 (k 6 10 0x36e7b26d27202a31ccb3ac2adb4cb39af1348c2c5364591e4b858a5da6314c95184dccca334d6f57) (br 206 (k 6 10 0x67d2b19badcdd2f4fd4b16262a2a85d3c56d6e4b8c542d8e6bdbc6cd6669b0689d9c455323466a829354f559588c54cd3d42dc23149b1f59357) (br 213 (k 6 13 0x4553553453db4a6d84a6b145f56d82a6a59e9b014c4a7aa2a5ac249d674c69b3d11318d363da4641916479a631cc53254614a8318ca32172334d6e1638967c29202ad4c56757) (br 220 (k 6 11 0x536b7014dd2b2eb7928aa6d845d6b6b3a8aa8a96b0a9b3d29b3110d4f54d3258a2547156d13859354149aa960220acd4f56357) (br 227 (k 7 12 0x10131497cc53d18a4d54d809755367a988c4165b53447162af2534a52c4db80a625d54d9e934b694d9ea62344cd36cd730602690d35b85aab4c5325465991316e6392e8336cd3262a316298acc6242c829b70119a9eac4d2294acac4e13249b57) (br 234 (k 6 11 0x1612be6dc04c54c458a8264cf4304d73360262a625067a1522aa28fab699aa69419e9349ea6253602691922de1626aa5264db8097d5b480b353d588e14d5415644d3258b57) (k 7 14 0x29ab6a6ed1584a6b145f56d82ae2a2a529aa9b014c47096264cf46294a6d9c24d53d588c5649345b98280899424c1529c25f44a91b6d14689b353d5899227ab138484a94c926d5cb694d9ea62344db334d7306023250b1b69aa0b01202988c94d5019eac6ae69))))))))))))
(br 52 (br 171 (k 5 8 0xbca63152da98ccd3d27b0b19a6094f5b9b70114d85a7a304b34494d14b3d5d8a536d058096349) (br 178 (k 6 10 0x85912ad5343855a58db53d0fa9eaa2a6cc434d665b97260c043248d2262a9e8c12daa6ae6162948d1734d4f57629479305594a50580852b356349) (br 185 (k 6 8 0x2f25be63154f49396f332f29ec2c529629aa0b010c1859154494d14b3d5d94d334a5416024f56349) (br 192 (k 5 9 0x9ea62359131527b0b4a45b9b66b99a5cc044f5a27099222b4d435726693d4156349) (br 199 (k 5 10 0x40535203054c53d0c180d3464982588c9334c1294b72c5a2304cd2c5ae455855357349) (br 206 (k 6 11 0x2ecb714d94ab270b04953348ab248aae49eada82ac44a5358a9494f616304b9336022b4cd4f5633b) (k 7 14 0x304b929a44a7b15182535730b20ab697245529a68952967abb16e2dcbb5298266c0466afa2e9b14067ab11155e533266ad4c53d3f93d4c4ea535315153d4493d948ab28cb736cd71b6d32e4cd808a0a0aad4d57d1748aa6acd2ea28a033d58cec66ada809019a901a69015366232485dd54d9e8bb5b53d4cd150b72ed4a66983013122ac2cbe8ba6c5019eac693ab))))))) (k 7 11 0x2cab9254d14051514e688d3809154d58a8d22a628ce304c580905324fa454674047d268d11a26294f0146db468864e1559628b93462a988a518a6b9a6b780d344d5724a8b1144655058a2cca5688b2a0ab1112a580b34628b7708a52d5a2314529f592334296eb85585622dc5ab44a736cd7336033d)))))))))
  · exact (br 138
(br 108
(br 156
(br 97
(br 58 (k 5 9 0xb150428d629895f50c7d22582dd1466aa9a3754d60ae4bf182d1) (k 7 14 0x131354a6881518d14c9aa585312c4448ab4da1668b048b98f1b17ed519886a7b5f18317535290ee4ca68ce4793250d0b608bf6a90b2c4bf5191319c8f1629936c899b6c10b9608a258a7a98a8c5cb54bfc993d1a299354c1162a323e5353d6dd8e4f4dd344bf8b8c16b91352e6f93ea8a6b045121ab134531d497c26562288afa86b6b74b960894d55612b29aaf2dda0899305a37d))
(br 107
(k 7 12 0x262549828d4f425572898b94c4815194e548a15d894a54a344d829ea9431cbb27697568a0a6aad428974794145d5f4ee0e26ac734cdd1ba86ae54657d4326d0b60ac42c45897e8d26d5a31c973d88b26c9747854ae4c72fd46ab)
(br 109
(k 7 15 0x162a0a62ad2c2a4a1a98912c11415698254b545053156b4c4c61a94b24838414c4a54d58e2b5aaa729a568b12b5aaa0a529aafc1ab614c5416a5852fc52b04a0c1e5a1832dbe89aac4a53555aa6a1ab9)
(br 105 (k 7 14 0x2a4a32b42346eaca469c45d8390a1c5371a4b926d5a3622aa821d5ba42a1a56ae546b10d11a5622c58e99089ab49b639522b57614647a0f2d1133f91e4bab4a09f572a503f906a48d32d1f4ad53572216a6ab49b638a6a7aa12b4b115aa09635b1311f54258dc57ed527a2e8d54a61ac9) (br 95 (k 6 11 0xc92b22c4c9b6895168d55e4b2b26623ea349691a64a52b8a9a7110d4f5924995641cc1588a14c4c92c4a6b0458dc5aa182d5505290e28d51a6c5895aa911a1636d674af56af244972a49a335) (br 87 (k 5 12 0x42d352347126c58982ab20c7b41c8588d4da8c52932ad15285a6a4790b8395abb) (br 85 (k 5 11 0x15f1430b29268cd4a94f44f4a3528569124aaaa869ba19ac8d22c662c7) (br 83 (k 5 7 0x14638d0c51a344aa2651a6d351324694a4fa6abb) (br 81 (k 6 10 0x1311a450a6244b549f2b456a7a44a9426d4ab915a5c91a9eac49894a588969354d434b15c89f4a8c11c4b156942bb) (br 79 (k 5 8 0x2b4a52e45d10b56a1d3d26a85ac41929b42d2a58a7abb) (k 7 15 0x505310c2a2c8356ac45081c6be2348f25d36506165866aad20e478be4d94aa158aec5885d4353d4c576d1136b38ba899622c576c10a525d5a44d8247926b9142285315055a588b92c53d1161b49958a82ad5db545089b5d9bac9)))))))))))
(br 148
(br 141 (k 7 14 0x49d5a8723c4c8ad3454a58992c712a588d15da7c8b89b1bb353158ea31363b95a2b4655da9c569a2314d163aac18ead588b93157a2b54a64b4c468fa29ac92f58a1f4b12f5722c55a2f4ad989a2bf08d172ab262a52f6862b48f27cbd698dd3466a2ac812f58ad705b9697a133a56e8d1696fa2e4dd346c652cbf254d1a6992c3) (br 96 (k 7 14 0x10d0db2fd2a3897262d24d10714dd4d6949fe253657c4f468a0ab5493745598752ae4d185879174b159cc736c58afe4e62d842f536468b98598a5269b75352a49a21626db0cc9afa5eece3aa8ca7a8f13b0dac6e97a072c329caf344bf0724593f99b5f7e52d2725a5e8d44de96c9a4e4f262692266b97ed1d28d72fc6ea92c715a374ea1f57a3518e93a7e4f21a989a45fb44a655549344bf35e4743) (br 161 (br 76 (k 3 5 0x374a7254a0ab4d1) (k 7 15 0x34a446dd041a5220055ca1b6140881c0a62a0963a50c321ad35c92a628c76e94d234a5315ae0d44093d7e531ba29a5e94ab9316c2c08dd988e42fede6b8b19fc8c5e8bd25d6212eb16898a53956579b61555891a7142d4d638a6b1e462a57ead186699ae5f8d32fd5a8f)) (k 3 4 0x245812c25fd04d1))))
(br 152
(br 106
(br 80 (k 6 12 0x10e3793ead294b127a49e1a2b61386260db50d469133e91328d5abf1462357ea707117d1356d7e528ad58a6e5492d5c992d3) (br 95 (k 5 11 0xad43458ab2b8da4b48f45114328e4469a872d2b660a354111211a58ae36d4f4e2c9) (k 7 14 0x244852a4c1046a9d92609522c48d5d885235a6711824897a7d25a608ca4689f2953d649592f4413248728cc131c5eb6d4e89162529825e8c143d4e17c9b619a68f1364b9464f94e4348bcb57628d864b55ba0ae411a3f93693a1d790ca28b229691a71638639c496cdda634ca75c8289175ca0e699130ee4c58a2d76ad)))
(br 131 (br 160 (k 4 7 0x2ba968bb9ea94db26eb127ac9) (br 172 (k 4 8 0x21c5c95abd09a1a9425e90a2e96d2f582c9) (br 100 (k 4 7 0x3041c5275f975215361770d5097b65) (k 6 15 0xdb1b91b495195ad868ba969174ec87175ad3455a9e92d2b7420a1568ba2859186a5a7115a96a1c45caac42fcbb305628d1a69395f1af430bed349ecabd)))) (br 96 (k 6 12 0x23455a76ad375591b626c6ed0d27acaf449d7bad179ac8ad3755958e5458a946e97a8695d5b457b74bdaca36c906daad3b45e86938ddafd042b562648a532464af5362f4e2326da46e4f71) (k 7 13 0x2f47d14a5e8dd64a6e851922c6b29a92452a6a5eec45f97a5d1939d143610b15c97e1a57a649c45e851af4c91a851ac4c967492324bd26b9d2e84fac435174c93d89eac458a6abd11b591bb413250a27a6eac48d0eab8af46eb24e31b07f49c9b34cca8c2715889b27ca329cab284d72e54a22c9a9c57a1795e97e2f17a68a83370bf5897a1aebd349c686ad))))
(br 164
(br 106 (k 7 13 0x60962549b66998647896b04b15fc3436c9f2f4a7608a248846a5ac15f94a891463fa4e2c5415f8c10fb412c57625ab1505a650586b9026536c1518a789a7a5290e588919272721a96db55f25aadd0d3513b4b6265b70247a357e548acada5525aad9047d25ab9294c7324b12a5a6a1) (br 131 (k 7 14 0x294bd2e4b1162a092729b0b2a55f5097268aec519622948b2f576a72669da7a93a3e5b50b5dabc2c576638b15c857952a12c5416497ad313d4b47126d62a69332850d4f5925eafca0a7e9ea769b9538fb6c589434fd7a9ea762f53d8dabed7) (br 141 (br 97 (k 5 6 0x2c464a825897c6e992a6868cd75250c68cd77e75) (k 7 15 0xbd2e4b1142589a21925e9547d2e4e249d1e1632760aec438a12c58ea311a6497a58a9c5390e5c94a5949f504b163aac535414694d6753d649715e93d2f562bf1325288d375626497ad30c1468c15293d375623057ad7)) (br 96 (br 161 (k 5 13 0xab95e53eecbf35ca6db4d12caa08dba697b274ec2c58e689865fc8ca6cdd2d) (k 7 15 0x1ba38a1ab1324a52f462abe6eabb411466b98635cc3326b2434c52e5b62daac9228d1d57e5ed3464acb9d0db64567173594d923b982a9228d5f9a24b54147c45c8d3f11733abe24a0ab224f5936c4dafd37a698b7f2669da6e8fada62dd46154f535895b4c596a6e8fa776b099d654d4c94a5e96361)) (k 4 8 0x58ccd414fc9acdd3b2832d27f23)))))
(br 176 (br 172 (k 7 14 0x5b686a3d35411172c73f838c189aaaa9a9ea095553e9b2d0a0c1cd593cf496a86a0a7e186992f4b19ec6c55696a196da6a8236cd335d4d9f941156a6ac6ad9a66bcff4653541cc8db2f4b10d350b56e23755ba986ed556dc2ccc534bd2b499a194d1433d5052d8d96d5053d17e53952699625ca85ab35) (k 6 14 0x4f4d13743558e629626197e6da446e8b45f8d59ea96589546b904376668fa6b950bb35cd331d5a2ecc15088768a941b69a29a68ab4c141d1b5288a9a8ab295353a9351fcc156daa37562b9)) (br 180 (k 6 10 0x14329b334ec6aa9b2d1815c67a5c9bb35029572adbc9a246dba535072b4693547d26e6aa942b4d550d667b41) (br 184 (k 6 12 0x4f5474ec69aaf334c97742cbd4b69abac1c5b5359eaea2c6ab1b1ba62942c107d50a1ad52aa4f591375555e4d18394f26a93cf5558d93d554c56069a285ab41) (br 188 (k 7 13 0x11b17aad3549393d8da6b81132569aaa115b36d1a569721bac92f6aa264d52f65ac111a52946ba93d28e9a2849e942689bb1b4c94d2e499294db8384a8eab9285550bac518a50a34314a55ccb430d464a9aedd608c527cdd296518d1b3843b1e7a6da953518e6d9769956847cc196afaa6ae5ab41) (br 160 (k 7 12 0x50a349932410f91568bf59ca5a6b443248daac87639a63049946d86dd0a556abe609328f991314d114f52ae69a17f274cd5983899a3f752fd598dd54d514d53d3b4b52314aa6ab6862ea56c5c9ab0aab1a26998699536362945928591838ad285ab3d) (k 7 12 0x24f3d55412a56c9e7b1b2e53511b175222f55a6ae44c0e849a8d34c992146c7324bf6aa849a93337591284b945c2f55a5c9422e9332d8393d644a12e636142c8cb5850bf50cf5aab10adaa9425c89962863987556e93b49f0ac1))))))))))
(br 104
(br 148
(k 7 14 0xb12ca59442ac6865fadc9912a5fa26c118e5f82c6aa6eab4c1b2965154ef390af58864d9626df1be8997e0b9a6adc52ce489b7cc1b2a4d1b15eb38952fd822c4bfa1a37731418d9be6482ea545c982bf44e9a46d672648737d13368fa162df282649bea6d753a2c48737dbb492d2639ae8997e35cbf9c81f4a563ce532608569bab11f4be9265e53252992a4c4dbf3b)
(br 152
(br 106 (k 6 11 0x10d0b156a1aae994436d23d1865b8ad5897e5105fa147747d3a17e5d4ed65aea1ac90bf2dcdf2a61a2a53a16f395e4a956a841734bae97f4113b2887ab88a950b422b69de251f64a833d) (br 100 (k 6 8 0x505711ba86e241fa86caacb39171b6b1a86abb0710ab88afdc5395063e50c6c5b5625067a18e26df) (br 160 (k 5 9 0x4094b4b1ba2d2696047956a1ab109daea1abf0b0d6cddb491b2b5533d) (k 7 15 0x44cb086ea7ab79c975585be838102a5508f339569614e40ecdd3c8dd1c8b234972ad27234972b4b7cbf0b956a92b0a724295313b28b743507272ad2d26e9beba8ad4362765c4ac437562428b15b86e93a274855cac53d6f8b1839171649326c42ae55a27aad1865b97e791224ee2442ae4894089e9be5b86956da54b35))))
(br 168
(k 7 12 0x5953b2e232507b289941e8231d57a6982324a1505ab2715f3918e618b1264c94e54d5b8c909dabad263ac5be26582176bf4f5ab23058ce42aa64c95bac22de9a127394ee0e19a5fd05825353d6ac7c6ea7a27463b76722de9a16ecd2fcb183855b353d126b16f9ab35)
(br 156
(br 153 (k 7 14 0x649aa9aacb0b35c57982558d35996e4f5be354c12dd7e5953b27b496ba946998e5f9496b8d529abea6ab2c2eda4356dd4904594d51aaadb6a1a9e9ba5514a409322eb6d2b50d4f5aa376827d1925893234c859da9234d3b525260a4812b55e8fae426aab408a4d95714d424a3e9d953415290b23e9dd049bd3532524a116ea1953652d2b2e242deca8ddf48fa774115a40cd562cd) (br 141 (k 6 11 0x2c5892954d354a687f282a69b4c7294cdc0a842d34d4d692851356254d356929326a382b74d58e4f4fe36935cfaf71f) (br 143 (k 6 11 0x61d5c9b2af5f0bbabcd45d9246d1355789ad8d135d9fc16ecd5da977b26a4d8b33056ec72e25bd3b4f5130b166a277b3f8b7102ad16fb11b8bdadc8f41cb669c3b2258ed3) (k 7 15 0x1aa59cb63744b572926fa7e4921659d3d5b8abb2e6bb7d3fa19b4525769f9bf7b0a6a93134f4cd85899354bf305365bb1c37692b28bb34c91a86df143a4decb618652932cd19a569ba40936b152cbf141668baa69ba250cd524a15d9be49ab93b45c9da92cd15a2e9492b481669bab144cfe2874b1494c9aa6fc4c9da9250b34bf19a56ac58f3527e595a63b969578bb22c5bd8d3f1dcdf2be4737))))
(br 176
(k 7 15 0x102cd13d529626aaa49eb1e57a6e8fda44d5274deae1c55bb995b8fa6424d7b27e665352745d35b2a6e2c55e8fae449d1f4cd9ab3a7a132b6b026fcf4dd0d75b986cd0996067a5d9a8cd26541a6aca19a4ca848d9bf690df9eb6a3ed054a19a5caba52d053d4dd1f0754dd9a2e8df6ecd4b68ba6ed95620b93edb46d09a36d34a6d75ab49)
(br 180
(k 7 14 0x14b6357d2fca597ebae149aa3e2b5895d70ab5985d4891e15be47e9acd0df66b7455d81ada3e29f579b88d99381335bb3d17e99a7a9bc34a68df163072dad55366a09966a9a6ecd6863554d576821ba83a866aa9b355ae765359d55d6b9e8abb7d4d41ca6b545b54d44e8eaecce6e5055d17f4d3556b2269eb7d439182fcb1b6a9a6ecd5410c5a95819a935b6cf499a829ec8e364d56516f4d26a9dc1e3f49)
(br 184
(br 164 (br 106 (k 4 8 0x910a11e4fa36db58d302b6ad73d27b4d) (br 96 (k 3 5 0x1334d1f43ed04dd) (br 131 (k 4 6 0xb397f4d1f452a6acd18edd) (k 6 15 0x334dd066a969ed0532529752ea4dadc9e9367118e99589931b5ac648a55b96f18d66add334d0cd44e6a24c515be9a195595356e526c2adecd4f49d5b5622bcb72c54a5b4dd27592df)))) (k 6 14 0x49ae68f93b2859acaa04d519a58ace534d55ad1b9eb6ae0b5286b0a25493a6a8db353dbca64569aabc9ba9eaa4a693d59dbe6aa36c9))
(br 188 (k 7 14 0x2aa1349d1b4c364d349e93aa699a5d29b951d46690e5f99250a9437d93650dd2853252cd4274a964b4a4d7221e8ca50b54529922b71a4e9ba3757d5350d1e6ce2932746d35a58174c95b982529ab4d4357e204991436b532a6e04c0a6adf132a6a6a54ab448b54c88a9356923566ea59e824dbe5d834a17a723f7b53d0d5b841c9d374d586990f22dd322bc6961a042b4152850d4c8993491b54a959b41) (br 192 (k 7 14 0x2aa6eb6a35752c2a1ab92ea254dd56e7ad4a1b8913d437126a932a69276151bbab24a1a0e8da3e26449eeaab1376fa0f3b57cc1a08dde2860a9742324b12972a6544eb0a32b42a0b235d4f56d6a8649ab3d2ea9ea76bf2371326ecda6865284b3e45411322eb766b49) (br 196 (k 7 15 0x4cd5caba1aaaccd1746d3d15541d3dabc9cae95d9ecd4b9a4e9ea2e91a6aaf27a86a2e4f6473b2faa6aaac2a7b1f362334954f68218d2a59a5d2e48fe546e93a9eada4dcd56237507b2866a269e99e9a41ca9123cc92341091274bf3369a58acb55529414fd3d4ed3347c3764e99c1c4e9ba9ec6d92534a0a95656087d0fa48a758d06926d343254b3d5b5ab49) (br 164 (br 154 (k 6 9 0x9e9ba19aa127a58b77621a4d5156b1c88dd4f58d1a75deaecae46837514d35499508d8a65bb6d1ab65) (k 7 13 0x8ddb5916355d06fa37750fad514ac1ae9ba133575ad1b3567a2866fdd4c16695d634dd1145288a6eb06ab411b9335a11a6aa1a46d334895097521d673353da082e9416690f752369bd9c3c922b6cf5134c889a7b1b41c9eadd92323130cab6afd3d6ad342854a2845fb2541839411754aa4689b25be174cd609755ad075883ea758d1423edb4b6d35ab65)) (k 6 9 0x2bc99ced1f15aba9ba86a7aa91326a8cd6099153575554f23555224c91abc91a673b47f32b927a86aaa4ecaf2851f65732534d526752c9))))))))))))
(br 100
(br 148
(br 141 (k 5 13 0x912c512388db492744eae48d11b3113ac5374226622c9726e98abd) (k 7 14 0xaf2f5510e2c696349e76a68a8d35751c4b757855a8d7a29b490dac691b3116edd4285ba14af2f51e5449150533431ba5797a30e2792b4915f0da6b04282b9305316e8dd1dd4f53692286a6a24ba93260e149b579bf5954108953dba4edfc46d0d759d848902c523cdd10e6da249898b4f5eb7c60457a9559868af565556e86eced724285cb3abcb76cb39))
(br 152
(br 160
(br 110 (k 5 9 0x46cc117353eea6a57353eb29eb7cb3146a1a36c314360a7adb) (k 6 15 0x11f08d36d4b5d4ca1e860cec6947c5fa152a10a9529c9b5d2846d2e4ba9aa9d0e2b48a521454eae52a57123465f94f3b2beea0f5aa355433d057c1cb71c4dfc48bf36d4b6083bd2458a85ab0d))
(br 184 (br 110 (k 4 9 0x1be31b046f9c49ece51b5b4d4a9e9eadca9) (k 7 15 0x2b2b9a8e8baca2ccbf2dcd39d85b9a73b254d21c45b9be5f85248b544d96e16f3b69853391be5d97e5292ac1508c12dcdf57c3426cd3519be2856e1473937eda2fc896aa748fb029d942285aa6f93b2beea169a5a9e8bc7e728dcf45f93a37ca95b4d39d88d9744ed3d2eb549d8f8c157d742ccbf38942bd)) (br 196 (k 7 13 0xbf2e44d32a2e994bcb5a9517e539174fce222f1f2153b2952b3d14a4ae34529aa214df2ca953553b6d16260b1ad68bb29ce24493a8d1122935f5dd6b5954745cee2be5ce86c72dc31cb6bf16ed39d8c141cdf2dd5f0d13d5385994ec146cdf44972bd0b1274a74d91bd4853d0cdf46ee62f67add) (br 172 (k 7 14 0x2f44aa7aae91a5e8df6ea1450ae655e762853d839be8d9246c52a3285491aa8d75ad1b50d2f6ea6e9741174ed0a3ba54a7ae942b68895e83aae75753cdf6eb0455d3b595425c8c2d5d3b8685cd946553dba6456d6167b3911a2caa11234916e5f95269cee1a434b9aea7ad5) (br 178 (br 169 (k 5 8 0x4ec872daaea1abf2f441e768f95e4397adb1bf13) (br 163 (k 5 10 0x10d376923750d9da3e5eb6c60a0e9cafc4fd3a57d3b8694f6e8dd5edd513) (k 7 15 0x892853a5276f9d2358d2276d375a3434a1aa269d7469cfc609aa1a62ed0d0746f0660cf246d5737d0e46cb14a91b5f95737c6fb04a4a3ed56d8d546e2613b5d1b48d2f4a7b74bcc357b29ebdda6ea32e5fa75491748d376735f))) (k 6 11 0x2e4539763fa34605420b150d7d53a4949615791636d9dc341dcba27618c7c851dd121e9724ed4986d741345fdb5429d))))))
(br 156
(br 141 (k 5 10 0x1812e5ba9ea841a5955898229ab2b4cb72a55f50d43491726ea7b1f) (k 7 14 0xd32bc2fe1a6ea7a17f0d374b95790a282a6c35792e33d3742fe1aa1d1d4214258b625cdb4dd55676376ca684a9a17712da9ee246ed9460d369333059a92cd1a4a514da4db52a224b15467a5b54d28eafa9b3d5094d274668da4ea93072ab97162892fc4ea6d722cca92dca0a2ec36ec7c2934d274cd4a8cd53542534bf16e4ea6d7227489136c337dba25458b74a15667b23))
(br 168
(k 6 10 0x173509559daaeb28df41c4ef12bbacb4355e932713d5b97e5d8a1d25821dd7353d3d2ba9ed05be2e5aaa6c8ca0a8e9e9aa4ed4783a9b1f)
(br 172
(br 141 (k 5 9 0x15527e17aa6a84c59995da094d33462d74bd9394d354a0e267b49) (br 145 (k 5 8 0x64571535431beb1162d512a2554d334bd509bac1127a194f4f5be609ab41) (k 7 14 0x1732fd8357534df1322db5760b12374b91baa1838a12255d6a893912c1575893569b3310aa69aa588a13746e913c1608a12c7034318267d42878aec1e4f3f15d374cda4aaa1b6dd314669bb4956d5599d046ab12a6ad60c8a9f5742942a4f1499e24d5a0cf42c7070a13570260a83435369214120f71bad24a0e24c10a157489a4a7ad55355799ced17)))
(br 180
(k 6 13 0x13d4ec99a6e9dd951f46cca94a66dc581143a6899ded5f47d1bb8a44376cab8ac446d1f48e7a4f58a26e3f95652d8ad4d355d335855c84f5be6dccd1f46dba362c49ab331aa6fc8e1b41)
(br 184 (br 164 (k 7 15 0x8396e51dbeb28b693aa16a866d55915ccd5a6ccca698a5361a6ed04839aa93cfca6ad73d1731bf33838c528f27a6ad73b2eaab96da685ec1d3d30d4d93cdc181c4ad6ce9433d5b4dd83a9a609ab1f1865b97e2de9a374c56fc8ca3a8299a3e49cd39e93d5e9bb1b) (k 6 11 0xe2d4b0abcced653031f1aaa6aeaa10555ed895ba1654b74d48aac0b2ac50df534d59994d37e470d)) (br 188 (k 7 12 0x1335d46197ea1d34d514e5f8c89918faa7954491f5952a46d1f595bac10cd609524eb22356ca26773a6a8449d1b2869b810bdd0c669439eb7c9e97f0717e4a942c1142d5998bf27f07286df0956e942c1938dd59cbf1ab3d9189ea4e91a86362934d304a120e6aae483b763f41) (br 192 (k 7 12 0x33450e355d2e42fcbb91c348dae646d1f4897730cc254d773892760d342fd3d9192709cdd9d93f49d474ed8250d274f4bd8d93d8fe240bfc4af6b718e5f95e6fd0d0b9198d5345369391314b92846db74839be6acf64e22eafab757534c13563e4f4a113da4aca50c9c9ec7e3741) (br 196 (br 160 (k 6 15 0x14999b0aaa98a6e9dc5c9ba850b98698a6eabc316673d15552d3d20f4999ced170cd9d90a9e8b741dba5cc9c629ba93a7b1b14a669ba46d95629731f) (k 6 11 0x9fa7a871be6aa873b2ac9ea3e9995651ca6a7e9ec8d1b47c54ccd2391122669956a43d234bd334d499a694493b19a9dc9c69868a3c9d2347dbac1)) (br 160 (k 7 14 0x8fb6aca8872ad1723785d4b741a4cd19addd48df46d4d265755c99962d549da3e534d5d4cf45cca6d5d3b998a14ee470d1ba4393237d0755a9a2746db74cd5364e9e907286bfa9b275ae764f483a7b3353e6e29f75334a1afd674f6462c4bf3359f52d3d8d9954ec9ed363f492ca8f991277755767a6282cb529eced1f594c5aa8b2ccd3b48e1bc9) (k 7 12 0x10d2a45b4cd509335761ac10b5db543a12bac2e446a8d5174850e24298442e64792a5625ad1b142d5d088fc1d755ac43e4e99d0d1b15f868cd44b55836533217e9e99b91308619ab914885dafd132f4cd19a3285a9514e93c34d48d266a26c8a25834d))))))))))))
(br 148
(br 84
(k 7 14 0x2f4392b46197e5ee948523c9948c24cbdb08528fab9254bd2b5316d961628d725c3b97aa35aca72acaf2cdbac10bd50dae0e41f69adc4b55da497a4c4b3d25a61632d524bd628b72cdbb1b13a2947d2357db08af869bb39)
(br 96
(br 94 (k 6 11 0x7d605592b23d234792aadb12e3c91aad2a25ba8646cc436d8e46e6631ca72acaf46cb336cb751a1edd) (br 157 (k 6 9 0x2cab3a9291b1c6e96e63c9c6db3f632b2c4a86baace2b48d24c99296264b5b6df0a1c34dd5558e3f95f42e6739) (br 150 (br 98 (k 6 8 0x1a54d29aaaeb4224bf4f9564508d8b75a0d24d1b62da6a04526b2488d22fd59255375b9568d08234ab2b1) (k 7 14 0x2730b5444fd4ba4a674314353692388fab08bf29c5891b6127f39868a5136950756194b132fd72234b12acc356b1c584b0aca5f9d43adac27d35395c85fd0d61868b156b6c54626136b92ccad6d962df13240825165574ea796b43aa65722a2a496f4337f2a27c5d208b9c09133484c8d381588596f685a4f615ad39546b2dd)) (br 87 (br 111 (k 2 2 0x36cb1) (br 93 (k 0 0 0x0) (k 5 15 0x13986abaa6b6c86ae48d2b4a72ccbf2dcc309544d8e2c434d0db631d339cb742c58e5996ec5))) (k 7 15 0x15517699a1693d8436e7e3fa6693d0d1b0fe6394d878df36c2ddae4fd3342db68da8c491724aa9e4d95a7f29b0f499614c4b91262c5b6dd2d8a1a72db1bab128cd21ba933bd944498a34a79145411ae6fd561a1e4515573a4371a3e8df315230d341556ba50cdf1132ad8a4492b4d6351a2b38511a5897236d0b612971b162b3b7dbb49)))))
(br 76
(k 7 14 0x9695a5ede4aca6a8db74639565e986698db2acbd6f96e55672a6d442ad46569be8da44564412ae5a0832d5d50a4b4dda48bb578c35ed8430d5ba592a4e5b6526eb4116e20c772249529d8e31cda186bd6fd5a31cdd9185552d5e93ab92fa9a8775e8ba46b14b0ab43495e5c8b91a57add6f8bb0755f5355cb2b2d604aa8ad63cee7225a5e93b493745c65aa4d5636b1)
(br 72
(k 6 11 0x15f4d16e57d84712148f2b43165a49c6cdf21622a364f986bd06a248ba4291e4b4bd4edbf48d5a17ac730c9695a5eb5e3615e5e86a36b15312e49d18a5c97a49ab5beb1)
(br 68
(br 88 (k 7 15 0x3145d0795c93653c348d374969265e8d21a77e91ab48f155524e2989494c50a375315689fd6d4955531c485e90a56ae455564a54c45ea6257e1c35b085e98e530aa5ca626d48c35262569a686df0bd555a91248b5692a6295d234bd9883a9172d6346d2f48da48d72f4c36ec6c2abb165495968d8cb5554ed955686924c8523caf86857b0dbb39) (br 168 (k 4 9 0x10da19d4932f5612154d10339) (k 6 15 0x1c5be479335a55abd14475038cb55d2b4bd0f5a5196f2869ba2fcc30fcab24caf2f6c228c30a1ead4e7228115a6f8bd24e3731)))
(br 64 (br 92 (k 7 15 0x5846526cbf283554345e95e2f69a0499fda66397e6ba8ce2162c725ca72fc5fadd0a1a66b97ea32bd1f432169b85ba7769064e218479181c8d04a0d550da6ab4362a0d555a368faa682b5a72d4ecd78686998f2db0ce425c41a66c72ecc59695d2b5399d95e0b1b0961c29045191e4b94a530d258ab57adf1ba1625593e6198b61605419689fb98c54983aac4c32dd7b1b) (k 6 12 0x15eb718a63ace5b9169db7e91ab44c55a328bd6e9591a59562b7c1a4bd4b55aaa8ca4a98a1a5316ec6c52ac24ea1b39)) (br 88 (br 156 (k 6 10 0x4ecbea6aceb0a296ab2d25ad6a82172accb6c29dab49daa2a0a545c8b73491e5692d4292657c349d8935c95e6d92d2bd86dd) (br 141 (k 6 10 0x2b5552e4951364a9726e9be62a4caa97228dba22c7598af4a78ad194dd3146968781566c22b4bdaceaeae559aacb4675555c8d33289d4a88d62961175bb49) (k 7 15 0x1ba490921ad8431d6e5d1ae6e9b611aa36298e5e97e7118e519ecba8b9b085787eb92fcbd389b46bc8c1a4da5f8389063bb1cc329a148f1862758e499672dc8b9688b5e96f58d279d8c34b45fcecbddf89dad29697a62b1cd73753f91ab4586b2348554c52bec20db32a170a4dcb41b4751e6c2c2af49d5c85cd541dc8f969262e57b615689d63442926ad2f6622ccaf2e43a8e246af424ce246b15badf))) (k 7 13 0x15e6f9844e90a6d9c4308c39ca9a2bdbf512366fcc412a49957672a29cd2cb39be6136e82544a8d2d1336ce22b51b989a45744d388fa5690ab9a92499612aa8510b492726fcec8da4e82215494ecdf98a94b48f2518df126ad3091b1843137e620e2a32c2df536a2bd))))))))
(br 96
(br 152
(br 106 (br 94 (k 3 5 0x891f4a14b4b1) (br 134 (k 5 10 0x46a8250d7c9c913711492a5713287a2fd1a50a833b1b717) (k 6 15 0x2b2a3a82b09d428f7b49d13714ed17328a9112b0e24b95273adacb42e6827d09dd6565449593e93b45e5a8d09dae65a508a11c51b6d))) (br 94 (k 6 13 0x284dfa1aa2938dd29d365bd64509baa936a6e9554b4a13742dacd2430c5096c452a7792ccdf2deb39524e5b853ab453b76b389152bc8b09bedd56ca7aca9365) (br 82 (k 6 12 0xad55445f06aaa5a5faea2a49b1fc56ac4756d9422e549234a163856b6cb16fd944b69236d7236d5341) (k 7 15 0x1ba56d64bf36c96aca4e4a94a92d5951216e5d57565ce889c6ada0e2409225d2865b8e33b1579cc5c48aac564ba55272950d23ca72756e8dd50495215658681a537592cab89173956ac42a48925672a48dd2ba952b6b20fc38c5cabc48dd0c66da7655d246eb761caa7591a46d9e6828d))))
(br 94
(k 0 0 0x0)
(br 164
(br 160 (br 106 (k 4 8 0x132cd1752d1b636ccb4d574ae9f50d) (br 88 (k 5 11 0x3352d0592e93254aca468a72cceadd1c4aea5a952769ba470d) (k 6 15 0x534ab2ec792a44b58a5097212662af65c93edb255ba86a9a53d9a9919a0656e942cd5752d4351a3369a691523c8c7534cd1e4bb4c9d42565a36e9a5085f9323ba559a2ad714cd3f4ed3748e1aa5))) (k 5 7 0xba66adadd0a1b68b996a1ad51713354a6ad941a5714d95f42e9e2357f4d))
(br 168
(k 6 11 0x1ad65565534d529a691d46692748dba336aa86a64869baa92f291a5b5916d1aaa0c34a0acadd58555969413554d8f858a82dd5564739)
(br 172
(br 106 (k 2 2 0x1612c341) (br 166 (k 1 1 0x8d) (br 160 (k 6 15 0x96b75b526662b1a3eaba6ee1496d85551ba66a5a990a96e98a5697496aba6eaaa4b532509a4265a9645ba4b6c2509d4adb224cd276e979aaac28d0adb52596eaaa2b6c2b1) (k 4 6 0x374951ba9685ccb51bb0aaa99))))
(br 176 (k 6 12 0x2e46ea1ab126447eda96a1ad521a11a3ab347d295524b496b74a1435324b55525aadc34dd9c88fb34dd5752d19b4d29ad519a6e9d496a9496a9a66a657341) (br 106 (k 5 11 0x1411436d6832d59496a6609ab750e8266d359d57457d724c9524ce730d21aaee144d84ccb61b6d) (br 88 (k 5 9 0x954346eaa40e24493371505ba2b49522499aa82db2d4cce244dc61b39) (br 160 (k 7 14 0x2b45b956c51465f96e35caf2ed26558668ca7f42c4f956c56d986b90db2ddba86aa4335723e96596866ae4ada69336052d86ce46e8ad314f254a3437ece3ca964dcd48b248b74950fe3598a869f486ae5b61dd9a9913266866ae42e59a996e9d436d5a1332d287735e55b53d174dd23868568fa7915a49164691b6b9266aaa5) (k 6 15 0x40d3459081bcb4216846db55f42e9aad5f47d224a114242c14782d4aab6596afa3eae4323574ee670d2da5093386a6456dc4dd))))))))))
(br 152
(br 84
(br 88 (k 6 15 0x1ae4a91e53adc27e27a2f072dd1b6b966bb2fcbd30cdb13a869a65b8d729d2d5eb5423d6e6d97add) (k 6 10 0x1ba6da044f986bd2ca5e8bf30e826da94da9ad32b3a28d1386907436da2830dae838a4d1f145914b541568511a4a14b57ad5))
(br 80
(br 92 (k 7 12 0x38e753a869bab10dd58d645893e269ba4ecd486a6aa52ea586cacaab21be268fa6ed94e2bd13a869ba52ce432a82b2b3a2fcdf868d335c9a436da34d4b2fd13674fa14e8b20c9b2ccdf2dcd30d2a32457ad5) (k 7 14 0xad17ad51ba2ca71354523548a9a92d3768235430ab6b269159699665d97a34d7e791bece9aa56a245b58d234bd434ddba90d21a96e7489428a88eb0d5b49d2f5ab49034eb2ad28d8e15ad35656e6f9ba09d5bd95ae34d7634cc75f8b4946d32ec5bb1cbfb88df35c2b49d69a86a8b1c4eaddab39))
(br 72
(k 6 10 0x2f41bb61124712166a7510341051868da4346d968931455a4b57ad515a2e97a6e8dd36cd530e4e354df4d82e52d56b1cd5236c33f84ea1ab912a691e56e3751ab1)
(br 68
(k 7 15 0x273132fcdb0a597e811a65a288cad50518a26dc347d2b5aa4ee245551321c7936ecabd02695b2d195ab5909d28b4a328f335159b08e2d6a72ce8b4b52acd755a32645a76ad6d59d194acc372a2366fcb59d20e9cc348692b3d11a64c8b4ef2aadc48698e2df2b57a30c9b14656ac22f6369cb4d27b8883cf46d2f48d0f246ab66a1178680a5ea7a56cb45e9445f90ad2a7a2b32d1a4858692d36995aab1)
(br 64
(br 92 (br 156 (k 5 8 0x1b59d1349d96ead1f48694754dad96b424b47db2b549695a8686dcb5ab59) (br 106 (k 6 14 0x1f55d4344da763faa23d11336ea627d4f9d89d97b895a68ed68db2fd13b28318ea569feb32d1659694424d1f568c1a2769585c95e49dee5ad5665a655b968535ae8fa650854ee1a3ea3e56a5b41) (k 7 13 0xbf968a2712268521a6e836aaa3ca14931a46156ac413e28da5911e55a3e9bb352d237cad17e6dda579b28c31a4b2ac712bd17e21d5f4ee9627687ab5616dd042c4932acc33746eaf5354285eb7d7916e18a1d5b59))) (k 6 11 0x639868797a9d96ead37437d5a4a9bb591865e8bf30cbd56a1a7925a328f237c45ac9550d59d08722d3b2df2a30ab495b29ab39))
(br 60
(br 88 (br 110 (k 5 9 0xee27a2eb72928fb4c9c90eb336c1d54656b0c51a36bd) (br 97 (k 2 3 0x9b966ad) (k 6 15 0xa3214e2ac97256adc2746d2b572d32acb316e69aec69af42b5074e5a64dafc69972172d35eb7c5f97adb))) (k 5 11 0x7a5689d956214d71224ca24e4ad34a9437d4b41564568e22b4a234ab2bd))
(br 56 (br 156 (k 5 13 0x2886a22aaa2565a6e82d1752d14424d5a96da591374451a6e2b12e26e9d4b6a5a249ba8d) (br 92 (k 7 15 0x5752d0d6d2aa9baa4ac406aaada55d52562510b4d75626906ea5ab1b4af2750b196969604a2a51892bab16b65a16d434ad2f5632d69458e472ad092d28856aeab6e25a132b54cca92354bd596d22bb69328bd6ecd46b94aad8db3fa6a22eb1348ea435ab41) (k 6 11 0x356d36d1748d5746aa870d2e2a0cb45750d4b492392f49697aa88bd37cdb31c5ba828f17ad7165715ad4d6ba31cbba0ab45eb76d269))) (br 92 (br 24 (k 4 7 0x89a765ba95355643e94a2fc969950ad5) (k 7 15 0x2ea512142fca21466aa51755848552d05590ada092d2b47528b5424c691d4a24eaf44e92a3750d2f6ea5d73a5949d1b4bd4350a25aae97a85296c218443a944283224b92c488524cc36506d1950b951265050b35564bd568450c2229bb659c99d2941a49ca14a596db55d14142c34bd2b5aab1)) (k 6 11 0xba90a9506924b2a30ab4dd05b97a9a971566ba376826956da42c8b737c5d674854a8b76ed2456a1a15a28a5a611a6ddb285b9be69b748a10a4b6ca594b2adca869cb465374450ca3ae56e22b5ab39)))))))))
(br 106
(k 7 15 0x96d0496d44269ae5fa84a0ed4a09b57d2822fd42cd126348c2ad14f2fcad335626047d508812854f2fea36d302a09352259a2a24d0ea5fb36dada8fa56e445b59a3e95b8511f3e91f6695a564ace0c4dcb730cdb3fb0f1735e5b61099668cd58aa265589968cd2fe9b490a4ac45fa85512874196a670d)
(br 88 (br 154 (k 6 12 0x17d334568a12bec2ceb744ca5a6e99b49302375974b4b0b349d2b4bfcf8bb2fd362850233466cb4a52149d2b7236d) (br 172 (k 5 9 0x21a17f0d53eda44d0bb09b12650baacb4669ba56ccd1b) (br 190 (k 4 6 0x6252347d2d23e3a9569db2b41) (br 196 (k 4 10 0x1ad29595362a899a4e88aceadaa48ad115bb65) (k 7 15 0x1155515aa8a5a13a5859b55143a55a49db06b0cb45b9b64d9a661b749d95713d889d3348a5852da0d9417ebfa269dd55851ba50db76222b025550da0eb41d4656e99a2c2d2d94a556a1ba114256a5ab4a8395))))) (br 82 (k 6 12 0xaacb4aaa5b6d1b74d323354345facaa108524d91568da4e89dbe8fa53cbf126ad968a7cb53786d044d4ab45d6b54c9996850a3e7d4b499be83edf68361) (br 76 (k 6 10 0x4b68250eb469575a09d595045a0e2436ccd254aba0df42ece23356d4094237683351753350da097d5b50da89434d) (k 6 15 0x4f9b655944a130c50aa3595043695a1572db08b7644ad6696527cc3b682bef2dab22ad1b455cb47d0ca56aaa557226db3496e1496c346da3e96d8682810c2eb46d1f52d1154d43466981b6cd50269)))))))))))
(br 148
(br 111
(br 150 (k 6 14 0xb3314569021362ea721189a57a7cab36ea253e82b92661f4692e4a597ace1a5bd654b9286a5898c56db042b5725b842ac256da47f67ca5ccd0f628a7a6ea1c4d672674b609b62e4b72cda6e1) (br 164 (k 6 11 0x4fd0f6256b0899b63ca258226cdd315921a4af5cea46098a4c8c1315c20ef9f5754764d84b1afe52d2f99a7f4f1933d) (br 163 (k 0 0 0x0) (k 7 15 0x4b912c5294d30ab99a4eb918aa91764b93e5b88752b4497ace6db0495a86518a79f97799853a457b2d5339397b4f56928c36e6e43a5e53aef33123bd92f99c9eca2e4972dcdb34cc112e5bacec52270b2ec5197721e6693d97564f48728cc10c1346cabbccc999232714739ceabcc6a7e63a1e19260ad460ace4bf2651aa33f0da5a9473957e049394e10f70b14d10a5979b6c1b28c12bc913870293))))
(br 156
(br 108 (k 7 12 0xdd4fc4d8c36892a6e94d2a85794ec32ecc93e8d299053972b12babed4453d867e1c581584c92c5ba5f8264db95a6f513269aa30d336cbf3d89d9573f4bad2a6ab46156235cdb2a9a929a71348d4b2ac33e8851f4816543e9145117572c1) (br 150 (k 6 13 0x5055112653976c120431c8d24cab3748160a246a4faca94a0a238a82c72ecdb35d4f2b572990b891a2df4aa5c298250c5198e5ab4cc135e7e564b935cd36eac49f969699baa9) (br 157 (k 6 12 0x1dd826eab7334fca094b29c8960941649a2226b33046096f5b1473f58b1c6396615669204934bd412c58264b6c2a4795295a5c98e9993f162dd2a4c951b4c24cb129d82d7966bf) (k 7 14 0x28cad16e4c95ac70b92c5952958269840a8c9930592db146bf192bb1ba49c5894ec70c346962dd608b734cbf2c4815c840a8c50d0b358a72a94a40b04b764953810932c4bf29cdd2ed822c459c812a8fa52b04b7649522b4c12fda3b90c92c5a65d97e2c45bb2454962d31276196e69a9addc0eac3754ad48c95c8c1204a52a4b134969ac817e89649023494ac12fa6e992b918eb12a7039d))))
(br 151
(br 159 (k 7 12 0x28eb3aee9392f7314f932b7332f6859494b4d9538c52b48f29c53a8cee2ee5f1a27543d2e5252da38d11a29917b2d5ba6c9a2c12b64ec304eb0d934ccc51528dc489da8d33cb8a34cdc2d712e2d6adc9cd725d1e2e699a96b5b5c9750d46d3) (br 135 (k 7 13 0x314aaccd835cc9318aa316b5ed672b64e264ad62b0c68986b3192688af4b586b72925b8b73058a4ed2d365c2d71335f9921c29759c60b5cbf628fe4cc83132b330e4edb24e27e6e6b92725b3735d1e214ad95b998862b8dd3aced2d2bc0f5627f172935b96f59d46d3) (br 147 (k 7 11 0x18c8b2ad8318a9318333292b305ab04b96e9926889f12e99172c16cb0c578c530c5ba485ab45269693359db2bb1722ccdd254b92fd8220d332ccc356b6c4ccb52face4ccb55f89f22cb3478b53655ad3) (k 7 13 0xc32fcb718a5f9866b9b2bb29e9ba76a0a862c4d9aaab253d434dd49bdb3e2ceded30c128dc22a68628d8a5b8ada9c6cd1cb75d9476d83849e4295b54976b769861182a90a96096a5f9ccbb6bcccc38d95d8b7698c52fdb62766ca2c4f1dcdb6ba8e675612645690a4cddc4cdc285a86c110b6194e99a86579525b9ae69b765b4b))))
(br 161
(br 159 (k 6 13 0x235b257a5ac70952b4b9b385cb162e9b94e13dba6485694e5591ab13258ea30a9519621a2adb1caf29e96c10c725ede49a663f8588f21d2b6332b6495691ed3) (br 147 (k 7 12 0x5ab4c58b1cbf2ca9695e549a2c30bd9fc97588d6162d1638dd275a64c523534c95fadc8f15e9698625ac35b9b6990a7619c231d623c8354a8935b9bb2bc499b24f15a629ba696d8b92554d324a72a57ec1) (br 165 (k 6 12 0x31cbf34c5dcdd6395e31d6e6dc2c6d96e69cdc53d6e2df954c45252d5b95b7757d4f638b75f9b62b4d32de6f33) (k 7 15 0x588851cd23635691b69760852b04b9c08c35696e25cb7bdb1cb4aee6e91e5bb4c63aee4c8bf5b85f9a65b9b5bf18e530d15be950a182c734c99694c210a4c98230b1cb7c98c10adb7afce654ccc5b96f1825ce057b2dd8e69863e4c612a66751))))
(br 91 (k 6 10 0x24c632ccc3276a4dd44cd2d6e94ed19a15d692a359cbf1265785da4cbf176af998b3a7b65604939385fc9cbab225fcce934d) (br 96 (br 181 (k 5 9 0x45d3b14b8992d519870f2ed270b1d26966eab73f0c2d9e7e4fe934d) (br 186 (k 6 11 0xa5ccd174aca5abaadcec9dd54bfae6add1d49262a394ed195ba4c9c35e92adcfc9ba8e28f7319365999379fa4e4fd272fe934d) (br 191 (k 6 10 0x4ed3718e4a95d2a57e5895d35f3e6dcccb394999842db2b9cce9b4b0ad6d94b29d495face1b249b6d6752e9b2729699a2e31e7652d554ee4f2d) (k 7 13 0xc31734ce9adb59c96c4c952fcdd93324c39d8cc3a58c348ece43d33899ec2c44f35e963c92a30e2629689d857e2964bc3d336da3c177334b6262bd334b5ba25ba1a486b96749262dd9f8a5aba5dccc5d8c72be973fa6a8c2ecc3a58c318adb262b16e983ad93b8983cd2c9fa4f67266db44e9b932debdb02b4a66ae88f4cea24cd174ee5a93a7e15143ecea32fca4a4e99b6c57b02a4c4e9b89)))) (k 5 9 0x6d93fb9b8422d6749d0f70d949926693b4499a4e5f9764f8bf2edc26d932d9)))))))
(br 108
(br 112
(br 105 (k 6 14 0x25daabf26c255aa9f274a925a8ba8c93c1c5cab451abc5697e83ac45c89b6aa9a24d4d56aec47a2e83936c9) (br 107 (k 6 14 0x525454c42cf3b42e5a988b2cb62e95d849faeeb4862a24775854f2fe922472d43eb2304bf48e8a2ecb12fe7a1833f48d0f98cbc4be5698a474d2564ba4707) (br 109 (k 6 10 0x2b4b92bcb13245355abf04bdb5139685ccb6a249e9a26693d9444c9eb6aa795536621732d44d27a4b042fe4e4594707) (br 78 (k 0 0 0x0) (br 87 (k 5 8 0x29298b04c0aaa7b25e8f25aa31724aab456846afd2f2c582bb) (br 85 (k 5 9 0x8509199c73608c197c9c45a3ca322691a9a4fd274ce5ebb) (br 93 (k 7 15 0x2632716d565459fa9aad94591b02b88b0cb54d5154b4ced212e4394e9923e924fd4b49e632f2c255e922c4c92349f98aea586d6525319792b15b27a6b044fd2327b619689ea8eb5cb66227f2d4bd23a4a9a4b6a24b52f5352b45e960bfa4a7b2f5352b48e662e4a9264ad29e4ed5) (k 6 11 0x4558c8796d5c55d2f50e5b4b151a6a7a6b66250e5a9785ccc549918c14ed2f89ccca1a7695a66a4a9a5687b4ce5f0f14e4ac9f9982b4e74d25c5b21d2727))))))))
(br 106
(br 95 (k 7 14 0x43d331434cd4b4b6624c54d9ca928d14d4ed1a9692d8ba475126691d7c31d3b9c93b21e5a2773126339262c14b62691a6c2daa1acf4da8b02167a6d46e29eac22ec5895a50a5499a8643a9c43ae66227c4bae4a726691926a12c69218f4d25ca1ac6c19cc9c2934d27b07173319393b968958b92f45e26d3) (br 97 (k 6 10 0x4ccb46dcad2349c288c240927489136095228d32a712d519524f95910f6491a96cc54e9524e96aaa4b6b24b49b4ae724b692b9) (br 105 (k 6 12 0x1311069327c89a6c509134d93145d4d518fe0db2d45d2eb9172ad136838a322e975cac4499525a933535134d95abb136c912e839134cd2756936c7) (k 7 14 0x26c26d2aa325a4aa63130a19cd334a89b51a26a72c427f4357d2798893cc4a12c672ad21627c972d52b939315489fa0e60cb5330ac9d4875c65b3149ca69332326260a47134d89b2a49fa6612b4d45c9995d45275395abb087a7d8209f60a858e1832d5183fa4e99a5689a6c9f5a850cc699c9d39266b513319e4ec92c54e24f3126250ce4b15689f19c7f0ff2743d72db))))
(br 100
(k 7 13 0xdb1b6a7374bf2568b94391a9299a8c6ea564ad332b297a7695cc54d45cdd51ce4246bb36e5e18f3f534950f6a137672990bb54d4d9ca662645d9a66d97f490d3acd3499a8669ce4a18e6b9a6669cc64e4dc5397f318b9312fe47070632acdb2ecc393a2630e4642d3b13350d7e58c9c93a172f45cb6af285a66a6cae722ee61aa697d34afa4fad14d93a4689e54af8db31a7655d9662c1)
(br 166
(br 64 (k 5 7 0x2650714b36cbf608db83d446da4e8393297a2f39) (k 7 15 0x6095e5698e69c9ca345c98ab3230c74bcc52ecbf5693124546292bf2ed3160aac14589564c5958ad31228b064e56451595898bb6c519a2524911453160b0c24e6dd156d60a0e48c979b661c9d0fac951304d11b7274cd2f2a7179c89cc9d23a4a646395e1465f2557e698a3344c1618ad34461545394c9a4564690af619b6509765aa665e2732b4cd314bd23518bf35cdb2660e75))
(br 178 (k 5 10 0x2469396196a7aa4c1c49e6296cbc17f4398aaa50e5a97ae250ec2ad079234dd98a92c1) (br 70 (k 6 10 0x6e92b4b4dd4cce49cab49f9ba91a62adadf2f0ad136bb35cdb34c9cafcd158851aecad2bcd736d3f07) (br 64 (k 5 10 0x96c1d73390aace52d8394613ebb1765390655a86c512d3453d97a72c336d3359) (br 58 (k 6 11 0x639a2b1162b52ecdb02e673593752358a8c4790a16250a8a68d65394ccbc58d235d9466b9b62e33112d376b2d0ce4acadabad244c65aa4e556249c1c246b1839595a65e20e51a6697a266eac6737d) (br 52 (k 5 8 0xc0ce48384cac65aa8a8a16a5f972b19cd646090ad697164479374bb31) (br 172 (k 7 15 0x328dab1176639b612d83932651e4612b43695b95588b432ab49ba999c8999790a32ab1838e427d766d98e61aa2489a21baa8a932744d230db2d58df42846d569462c4db35cc534468a268b8db93ce462cbc6dd0d32450c550d3249d134bd235249ccb6fa4e44893968a672a511a24898e345396197d272651275d662a49e52d375625d) (k 6 10 0x24e30575265225cd253d0dd48d8445dad839baad90737573391274bd5a8389b49d825185fab4c128c8a30493c1f5a25e87b4c56c9cbb31)))))))))))
(br 112
(br 150
(br 151 (k 7 14 0x14f4f49927ea787529eb12e6bba26665398a31ebfb79731de16625419ed242fd3d48e93711a15da169e98a2ecb9c2f2a42cc55953da0da4858ea2ccd32fcc6a26b8aed124cd99589496294555cc4a83691ae62cfe7a4fd891e599316cb6127e2eca9a4ea79e8b4cf523b79694fc6bc8e164fe8f59) (br 161 (k 5 11 0x264792058ab916262b6c282a7315496fb34d52dc4cd3d314b65a48ab1afcd3) (br 111 (k 7 14 0x1472273342ca3a7a354ad304cd858991c4c12b58b572825c8b348d3f4f6b298ec4a093f48eb298e9c91923ac95129d3d98e7442d3dac93d98e4c42d9ab3a2651c34d765b99b3d15a579b66099b0b145acae2a0a92c5abe24a8b06b7a9259d4ba38c534e7a54450cf57634cad36cc5334c185dac9390b0b766a97334f6a6b893da087931541666ca42eb361) (br 106 (k 7 13 0x149245694cd655445d9af0b2922fcd799a7aa39372273329347117898e29ba933d5d84797256aec56972d785d5c17e33d5cb334e664494e4cd7635e165dcd7a3dfc5b96669a8e25693d44ac8824ca933d5d8b92b42d90abb35e176b) (k 7 13 0x34cd74f4bb314282bba8aca2cabb4494b36e8e28b4962835e4662adea0a8f49588b3a96519b749506162c489292c52a69dd4565b088f25cab2d255d84af2ccb71765396262a8ebfbf848d0faba974942ca4d1ed6c1)))))
(br 147 (br 152 (k 5 8 0xc136ca48a1a8aec55d655269a91ccc5da926f9b7472b2bc9933d) (k 7 13 0xa6c2d471475968ac52c45d96e5e582172852af7752e9b510a122499c4af214257a445787f9de34b2d149bd5d4daccf4c7aca28e999775b29c509937f34226879264c962e468a516aa2a6a229a83a0cb2a76a71523c9322ed92acd6e7b610b7214c597a9a2c5826a8bb30499b349f8875db15be1670b2ec83ae5a64f5076d899a8eb12865ba9ca6aae55daabb3157f49)) (br 135 (k 6 10 0x4c52b2929d8b19786fa87655ce57331bea0899325452e4add265e89a2ec51335fa6e2c4c529e5e6fa2f47) (br 153 (k 7 13 0x594536ae536ca50cc1a3cc5552af3d2cb510ae9424596c415e69a17f5728d43a3d246a95b3b0e615e93292c55f8c12dc2fccdabb5576293753353d6fc8c2cc69cfd5b1765898ac1a4820d269a0bb6b97f4991cbca0ac29885fd357f2dcb0b545b9670750d26534d550d0720f510e2326cb6120e6aee46f9b7ab508b737d3716285aca5bc1d5e4f54d5e561ce84995f4d41ca0a9aa8d0f1f2b) (br 145 (k 5 10 0x13d5258a304d785b7c97aec5246f9ab5115f795bd769e8b14f5af3f27abf) (k 7 15 0x216df2dcbf5797649a762c6a19662cd5ec7ae6df2b29eac69db5e7e35ca3a7b45a5cad490bb4ae7ea5cc46fb0229cb32ee7e4f50b2165dcfd5e42a76a5cbc34d4235c691de924f4689aa569834798a769ba2f13))))))
(br 104
(br 156 (k 6 11 0x534a6c9d1345c504d5a8a7a49d2f44e178129a2c48d5654d2b660b564e16313988bb35cbf2a4d31a699aab2797898cf5418bd5c98a2631cd744e16ada8ea285b551639a713506673b) (k 7 13 0x691455bd6421c6fc4e9a9ea6565354b12b69da8e2c4cd4ee7e516969ba7a2fd4d354df3353d142498bf57b1f2b9990b51d4b4f45558f55e66a2c8e5e56c9d545474ce1e48e2f411be568d5504c999ab21aa56ccc6a95a89cf4ac9ab515894127ed52c456982a121458abd7731))
(br 100
(br 164 (br 145 (k 6 13 0x13d25f0b3142dcc12c49b534d55d9895358e14aa1335bf330bf2179535541534c599ab7572aea198345216998b19ea773f) (br 137 (k 5 10 0xb0ae73f2174508797943a3a9b3310b34e5f3d4eca694d97ce53715fa3ab731) (br 152 (k 1 1 0x133) (br 147 (k 6 15 0x1615ccbf23c9937cb198641d633d28e4bc8f51d63330af2a60e2bd82478a723daa9796e6f9a62bd870b274b099a5f98258939304cd11ebf2c542bb14d6f932c5) (k 2 2 0x51d3d))))) (br 156 (k 7 11 0x1134bcc749ca6a4e97a27332be93a5e89c2d5b12f5349d12750aee7a282ab5c52f44e178129a564dd56d475364e4f4bb9890b17f271de5e4f4bb8bd5c2c49d0b169c4e6695860cb350e5699a9689b1e173b) (k 7 13 0x2770b2c4bb52d474f49eab6a3c3c51cb2abe56514691dee69dccd571072ab2f3554d6ad6555d3b99a7f2345c8994d624a14ee66ad93f2bc609aa9dccca1588af27e93d9457a27334ed4e24ea72c4639bf572973ba38b71173889251581a6855d948960a857731)))
(br 152 (br 96 (k 6 14 0xb2a94695c4811576d97e91d0430b54a0957b516556daaa72e38d0594a7afa9a9dccd176aa24b2a824eee236cc730d564e62eb128224f792269a58a2e55aeca489dccd172c4bb6a8bb29e9b51) (br 88 (k 7 13 0x189595125753f4b6b225e83b5cbf30d522df595c6733d01856649c9d432a5aa136afa4e54b56724e65e4fe0f4724e24549184a95d5aab092b16ec734d27838aba18a3a92adabb1354d2b9cccc93975574b509a5dadc8f9ca862f2c734cdb8385add5ad6959d2a6b094754e2e6d6772d6149692d48d3f9dabf596a8b7584aca930725a0c2b95248950b56cb51) (k 5 8 0x13a49cccbb5055910796a76a48d71a6931fe66448a8cb4a896c8ba82a6a1576d5))) (br 96 (br 160 (br 139 (k 4 6 0x91a6ec50cd2c6a2bb2e6abd1d5b) (k 7 15 0x15b18a58ccd470b9b29421729caad5e1aab918a85942794e69a2ed0b2c4af4c90b9dcac5c8d258a929c8db2e26116e6db14374c54cc19b699ab11715d91f514c8615444c94a6adc4c65950b2c458a672a2ecc51a485a94a4a34376daca99a48ac556314639670b2c3339dcb42cb2f99933ad92f3361659cbf2358a1329dccd514fd6323)) (k 7 15 0x66c9d2f2da5d96da8cb4a8c5c24eafa569dc2d12bc90b5897616aab977273432d4aea217727ad93b57d532772f4ae66d5117bc97145d62a51274bd2b9997649d2f4ae162ec93a570b449576051345ea34d)) (k 7 15 0x6acb54925e14723e0e6e9ab2d18e6acad27a8ac45052f58a9a9d1529382c54183cb6a2bb2766a8aca77074fd69287412942c4814ee7eb4b565a5052b9794d354a5938d52954d89c2c2b64f5b14a342b1545aaa0a5733)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, true), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, false), (130, false), (128, false), (132, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2.main
