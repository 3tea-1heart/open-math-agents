import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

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
    ClosedState 115 238 (0x10008a0040000000000000000000000000000, 0x460001ffa8000000000000000000000000000) ∧
    ClosedState 115 238 (0x1a0040000000000000000000000000000, 0x540041ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 109
(br 81
(br 155 (k 5 10 0x4ac9ea2a414a8d653526a8d4b8d93159b4385e4fe0c8aa7a61d71c189761ec6afa7ea7) (br 151 (k 5 8 0x256bde4c62a168fa6a42d1fc9d2c52d4f629c29a85fc6753b163f732964ba7eb98fed3) (br 149 (k 6 10 0x6ad731455261658aa25067a62d8cb2a7a8faa261cc135d63afd2caca0a5be823153db18c5536e73f) (br 143 (k 5 7 0xd3149c1b26506e757149ab94f7b1655367a5365a4f549a0a634b) (br 139 (k 5 15 0xbf972c512d5c8e23e8ee4191e4494256a62d92aa98c553d13d55545a5ac6a7) (k 6 11 0x9ea6aaae1d772aaa4a8aa0dbd7f0c7e4ef669871d4e2838b49e4d6fa58b0db4b921749b185095ad929ab0b16e73f05ca93635ce7f572ca53559b797ba8a7a1736360e174f))))))
(br 105 (k 7 13 0x87284c52646299c6299a439bc770969c52f3f932b32b447d3f4dd0b455660354e8ce3cae49b2b47349a3c589362c49d2b58a3151559a5c4c92d5ca1250850ab52e45d1f23e9fd2d36c71394d6b6b195b5ce3e2b79355ea6968ad19c2c6bea0aa71fa58d9166c5296adc7e5e1734b5ec6b5ad6365e2ebf) (br 99 (k 7 14 0x256aba3f4b2569aeac5b09785aae628c54f67ea7a2e4f50763296b5aaa9593db1e4c6b94c35e16629cc27cbf2ace627cab29dcc2e54b4d8d62d97e47d4f4583f93f1f4fce62fc9f198732194e2a2a0a6b1f4ad0753) (br 69 (k 5 12 0x17e60c9d174bc9753d6f17e6bd5d0b17e4f8e76309f0b95f94e4fc7d2f4de9753) (br 147 (k 6 15 0xc9b14a12b4c114e4368c2fafd2e930a74b97e5b2d6bdb1298a0a5ed2e2dacc4f505292aba5d67630ad1c57e9593759906b19cc5390e4b956314538ee4b956bd3045c9824368c5396d263997e67) (k 7 14 0x2c6adcdd0b0a72168aa7a629fd66167630a72cec773319936ad63419930d7c998297498d72ccb612e9320c633397310b59ae7494b45aa4ce73f216ad85697ad7033ecd8a85a9cbf498bf26cc6142bd35cb527d074b))))))
(br 105
(br 100
(br 91 (k 5 9 0x2641b8c65da84106512e55950a3c4353d245429521658b445897ab3) (br 81 (k 5 7 0x565172ea2e932a6c54c8ab246ce447d0b5c92acd) (br 99 (k 3 3 0xa113a9b132b3) (k 7 15 0x1fc5658545e9a344b99c8a52849b1a87b1f89b2e4c52487b298ba26c3b2e532af106268765c8bda84b91f8b94da3c4d906318ae18cce4384dcfc26e7e138a23f21d7b0ed1ebb23e2b8de3b90e2bc9126c9547932b3))))
(br 112
(br 108 (k 6 15 0x51926ad105276723889a2e8da569855669a86ae44ba4e5caf42829edb53168d91524b98fab64993d8b93999a4ebf) (k 7 13 0x993345e9273d09fabc772f5625255b53d2704fd1b6e596a74b4fd273319b1f58559858a257e2bcb52cc892c45aa75a21a4992d24ca12b11324192a9d27a89569794c56d5244ea93051774997f4d5cc7c06566ab55ea49624996a5e8af21c8b23c93689ae09749ab34d12657c35730b))
(br 94
(br 92 (k 7 14 0xb724d2f42cb0a9e9b8b0a3ca59a9612b65a6292d596da45662a4894969534dec26294b49eda36505a48d998ddd3f12d6c9624c5378a849de5492932d8598a3f2164cc3d2857d4b53542e964cd7742f4a3150bc9b026686942e2b91) (k 7 12 0xc55648952438a9a036a7924b1a4ab2106298d44918aad448a49c54d2b4d2a113d15b9ee44ad4dd49315429904ed24bf4489b5654d989a92aa469c4892669be449ba67791633d15945cc55a0663a9c44d17d3762b644f512989655e53147d3d2c5424f55a4dd8b09))
(br 91
(k 7 15 0x1a28d1391a4fe1a6165d8f24ea95052044993a91292216752935123ea4c55a24ea64072931d63ea89514e9911d49d24e2a2049a94296a649693aa585ae48fc242b4689725f8fe3e15a699692d3b89d45c86ab53d4b54252c8ba5c97e7c97a938749d33498b5ae47725486b455eb1)
(br 76
(k 7 14 0x1611738524d174b496923412666ca2b951425a99b891262e52fc2a2e9689ecb6837d17371212b69729bcd44b5726cc14284cdd68cd3a8b9255554f5152e91aca848a1266cf71217371be8af25e999b32d54515ac883136b925b379a84eae496ab60ab1)
(br 88
(br 86 (k 6 13 0x2da9be4c0d13f54d4f4dcfe4fd4f6b88b5fd7c2cb394c553505358f98a4b5b25b4959e8779bc5c2e4898fa5b05) (br 81 (k 5 9 0xaf9ed8342c9312d24d0e4b4ea3353d8ba0a591428d18f77) (br 46 (k 4 6 0x1724ac5d5f14428a5a3aa2e71) (br 41 (k 5 10 0x438a2b8a0a8babf3920a8b8d43aabe4910d3353d2888d2753d5f90b5065a4b48d274cd4f62e71) (br 36 (k 5 10 0xbf4151721abaa964f67266d7c9c9d45d48db693a24e1a21c755067a2362e66a5a71) (br 56 (br 130 (k 4 8 0x1b2349736d27499aa30d4b4cd) (k 6 15 0x155314b9525615d50d22e8d274cd1265f8c52562ed0cf485cb4a9a5e24c3b2febe4f62f892be3352db8df43c8d25ca2e45f12baa7341)) (k 4 7 0xb52923c9b25cd8456505868b94e99a45e7b39)))))))
(k 7 15 0x21a9ece42fa6e891665d995a0d245b58d1749d534ad8f871175614994d435424ce5ab92929117247d122d5262e53a1734d50449c16662d4b92b616d11715063e2e45d2b5770907929a4ec14a15052d5c95e26caf28d055a896ae48ba849b15ea0ab45317576d9)))))))
(br 107
(br 81 (k 7 14 0xb709b869125c94256ac43853599a74284934d6a2af9365b94a55aec12eb9588a14c94b58d3355dc2c52daa4cf458aa24d9055047925cc12c4ad2d53d2fdc227ae162b64b99564fac64d4c599933a594b3662f15) (br 99 (k 6 11 0x85936628975d906bd0835ea6448d3e1fd7641ac4319364ce164cd3526e4641aac18c974d4534cc6b5d91655936a5) (br 93 (k 7 14 0x584999064590f0b1829b4d441aa24b66a4d9334ae16b1087858b92266a11738d453526d0b58a4c18c1b15c8785a6a1fd352570b2929b58a64c52ae9f96f4cd578589962aac18cab26c83508c19687f48d3349adcbd99d134651f5555b53d2b6169a827a84c15b98abd) (br 69 (k 6 13 0x295263b9315553d5e9421546b4c6921730b5bd4f9695126ca0afdb33314917ed99989eadd6f19c7f49b1f5316e5fd8c970bd2d4bf2ae664bac757) (br 153 (k 5 9 0x22a4fa4c6b55c9b0e127d7e4c9494d8cd2d556419ccbd) (k 6 15 0x13d547262d83f96d3e304e695a4cab26c1514b8863393693c9af64f4e75326a55936830e162abe41d8c0b6a6dcc83327535ed632b6c98b6b18abbdc8d2f5712f187a98ef0b4ad26b18e6419374b))))))
(br 99
(br 94
(br 65 (k 6 11 0xad524892848f917a2a569f94691856a62d9324b9b6a6c2b53150a125ccd45c9422855b270712b576b7) (br 169 (k 6 13 0x6621ccc2e489364c5c881625c7e6094c6f16c30485998862d9352dc9ec2d234598c85a6a5b98a224bf314a66b) (br 145 (k 4 5 0x3056d56c5097f49136b9) (k 7 15 0x22c9f94a09846338334581f9829b29864a6cbf1bc7729c8fb1e9390a9f2dcc642c3894e9b358ad315562b4c52e29b18a535dccc18aab99dccb2935314665b89acccb2b133f3185c993652de1616362d339fa3e632df4e525562e54929c362e4ad314ba1b2715b54918a58ae69e2e4ad2fd3ea3))))
(br 85
(k 7 14 0x5f254832cca324611333319462c458acc952fc84a6cd34916218a66ac6ca2ccbf64a14415355066614b0b2c40505c60936920bf2368d9360c2f97ea4cceb618a46a64852dca32cd2a0ce2f96ebb274b14189919cc153a84a492aad885d249568ce616f33314a6c18c5256465189b41abc6295a2a28d27f0b19ac54d56225d832d)
(br 100
(br 91 (k 5 9 0x1a2850fc8596d731dc5c9a31f27a3e93aa1172509a2af) (k 7 14 0x7b2cc4f6a6519669183e93a95327312e50db6a6c28e9a2e8fa4e899a6cb32399a454cd2a8989a22ea829fd353d334c7510216a34d9899d1f495b2931b088ba5531aa9a28683aa2e4ca545da2aadc34d1b6a341cc835cd4e4cd36255665c87f1a49556d0a1a49f2c44d9eca614e4d9727b2e8bb2d4a72bc731ec9b2cd3260c9c5f6ca4eada668d1aa84ca844cabc48d36d9868811ae7b0b))
(br 88 (br 139 (k 4 7 0x19a9ed44b6ab6a8a3451adc91cd4c5) (br 130 (br 150 (k 2 2 0x54535) (k 6 15 0xc12dc6c932a9a4647ebe5ba4ea8dbcaf96e93aa3b116e93e6c8693a6695a5111aa89725b99a568ed3511a56a1abf)) (k 7 15 0x4356d3352d2da4e89d4d71a4c4d9869396688b2ecb729c85aa64f55995acc7f5f09d6745db2a1a66afa9ea5a2470d174cd4b6b23353d4b66a20c533046b11a5baeca327b7d2629ecd7062c32d4f4cdb89d41ec8b24eb320ca8ccca3a09414f6be6e57191846a4ea8b2b4157efaa986cae6a4c346c95a62d5485a66a8cb6b22479f2d66a99))) (br 91 (k 6 12 0xd11e5350952cd424ea948f93a8ac148118a91083688c23f98a4ea6441a2a858af2853a62ae45063e5d98b0912d3a8fe2358ac1) (br 76 (k 7 14 0x2ec1a5765c9825698c5302fa84a75d96a57982569cc15b333194b59d6b64ce691a6c5095a5ca2c569a25c96a8311f2bd7241a8c54c79284b54d94d48c451ed9b24699d064e3466a12aa125cb51bc7b4d616a5) (k 7 14 0x1451723e5794268a133513364d835cd239389d2d569526a22b49d244d19ac148a9b26088f9fc9d29d5b142bb161509233d2a691946d9af866ccc9994d9360d732e67348c3dace4e4e4a096a50a5ab9244d14266a17268d34aa96b5f1b2510a21dc9134902750b9a6966afd053585a94344c52d4ad28e9a9a8ad28c912d4c1828919665185a2cca25152bbed7d350ad5092268a134d13b0545d4a8d)))))))
(br 91
(br 93 (br 98 (k 5 12 0x13d1050d4c97a3c97caf11f4cc244c91ad117a8f85f5095ec9132c1) (k 7 15 0xfb4947caf4344350b4f646298accdc959991741946a1142a70871625f24f8f49b02414c92c6920fa5f50893a4d338f899414c920cb12847d1430d2b55ed114e1f542bd21a68b052d1925e84aabd1f6895acd)) (k 5 9 0x334c5127935cd6319a62c9c29c9d668b168cccc913364a3e26635b262a539263058a315c2a3))
(br 89
(k 7 14 0xe12f42c58a669a264db43258a4e9628adfc6299a64a54384c13263e344975893a25d27490a32748d285622c54a2f42b87e2150e15ebe7f10e5f93e6321a4aa6e5ca6c47d2a5951550a1a8d04cabca71f89f29c7f18ee70b649264141a50eaf8ad82ac42853e99132c9688b930499324ad2f58abb)
(br 87
(br 93 (br 73 (k 3 4 0x2945893ed117ac5) (br 65 (k 4 6 0x10b2c4bd17243b245890ed11424a9a2ab) (br 145 (k 5 13 0xd12cebda568bab69b97243b2462af4a51a262aac3148e19239c9cc54cd369f) (br 153 (br 57 (k 3 4 0x4f8cc4f92c6297eab) (k 6 15 0x6c6492c62aac468b92b4d13f98a139361fc9bd185bc78d14589e2349b2153e330333fa6a38a164d8bd6284c22c963045e94a672b46623)) (k 4 8 0xa5192528cc9f42c6493e4b06625e8cab))))) (br 85 (k 4 5 0x934f4a34545054d9591733) (k 6 15 0x8d49c9b212c534454c7b39ae60cc539227b346664ccc591933302aa91ed96549109ac0b144ccc5a6a1ad1499234cd363149351b8422ca36c99abd07353895ccd234d87b51b24a5)))
(br 85
(k 7 13 0x628a6cad491a4a48d29f4b4e73318a68a2e9355c6893366a2c8aa8c4d55f3f8b1246a1938a18584792a5f94ea14697a0934093296ae509284bd62899aaebf42ca727a20c8f938b1af8a727c8f85a8450b14bd6484b90e5f83fa1646cfd1747a4c608935ccad304fe5f90b47a85a2bb)
(br 83
(k 7 14 0x7326c3982db64c9334f7330c5a9936cb8c69392754d3e52a4c0cc635449b19432a4c4b6ca4e66a2c399269711aa48631ed9218d7a2be4ba2ee149a8c2352f6c98a1fd0b3148d0a1a0a5e28c9b46b6442c8d50d24419468bc7c4be662190651af5923045097ac91cc64a0c93ae63993626e66d9528c50671fdb22856330592631b24249b649cd3ebb)
(br 81 (br 93 (k 6 15 0x2350b26ca5264bd14286972c918c529325e9269717a2f55a8727c4348ba35924f92638afd3512a5691e5f90ecd1323051a17cb927c876492621c972857ac5) (k 6 12 0x234c53344ad7b99899b651f4551a27a99a545f62b249313352d1a62a6a9f29455cbd628b1ccd5752d172724b8c44f54999aaeb3a56a5a2e4cd6797e75b2e1)) (br 93 (br 100 (br 65 (k 4 10 0x85ac69587627a7e8b9fc19d426898c87) (k 7 15 0x27cc12fc4ca1c608ce3589f4d92758c065f89ea14992f50e4f50b4786b304bf23c263053d1fc4ca1c9f31c8c21c9916a4cb64bd9191e4314a4f97e530a13f98227ca113e53338d6292c7a3e9f4d882a6d7e2a26698c334388d1fc9b9729b1730b48c1347ccc5f98a4cd934d83f91e9b6c90b17c6b19c9b2fc46a4e4fa164da3d4273)) (br 98 (k 5 11 0x26c9d2849a84db647d4d50946850ccc56535286e6c9ac67325b234c8992857a9f) (br 104 (k 6 11 0x246498e74d23e4294335266919452850daca6a9921aa68568f93752442db51a47cfe9ac144345d334ad3f8729a90d49d353888f15c7f26641a3e873351a24c8727e16b1) (k 7 13 0x1411425cc1438936565095090d1752d5c82348696a1c5145d5ab110b0e25f15999a6d3e2855a9914d5e52d4c53d5087d4b5721432742c9b11c3f95c3f99d5a2848d26d2e2e4c1174854fa944b88325d5a26d1e4f53ebd15f4d48d42d426090e5f8ad2461fc8d4192ea15897acd)))) (k 7 12 0x2462479316c9a9c34b5bc5cc5b48d3e95c9d264da5c9387b1623194a48c974fc9d264d9cc3d862a7ccd23c10f2b5899718cb9c9d3e52a4c82ade7094a18349255929b39ccc435622b456ac53d7097a47c1ce3e218d6256e149ac74b0ad70aa33304690e49ab49b2e5c2656c99a8b))))))))))))
  · exact (br 96
(br 148
(br 111 (k 7 11 0xb1d2456a8b3b4b49793358e966d852cb57558c2c99ac650c93266b7264a59792d524af295b70d1494ce5ea5849d94b358d332155558899cbd4b96c6c599762bcbb528f64ecb33a84b9ae9f4683ca944f4982165a9d95e9f4c8772cc974dcc76d834cb56313) (br 109 (k 6 10 0x133574a1d2d5f4e44b58e4fe6eb38c76bc2c35e664b93963c4c96aaa868aaa8ac542e5e1ae4bc2d5f3169b0f0a957926b997b170c52fc8ba598f1f) (br 107 (k 7 12 0x4cd4b574a1c6c57e1a87cfd450b14367e879434e6669328ea599724c49ac58a4d899cbd675b84cd9cb3b1ea4c4d2f48d3fa193748d432c5672672f85cb46296eb5a72af8a957e2685a46a1cec44d2fa18c72ec979633343e16af96ebd) (br 110 (k 6 10 0x1a4992ac42e2651af4b78a1af51f8d8af47d814355d9396547e72216a196f8165453f52ca9f65a5f54d15e49a343c9a68ac3) (br 98 (k 6 12 0x9f2ac9915a96ac4254852a53e10a4d95256a7cd211f51a7d1a0754fa454516e6949959514ad2a556266915651b4bd62bf034a7c7d469325352d4356ebb) (k 7 14 0xb72ac5496e47d0d93afc47e5e2352a43d0d89b0c16253d7cf2d2aaa28c9544cab2d4bf2c55e5355d2c28dabaa6df69218c528f6619564ca6c7f09ba18b3d2d334fcb1b0a730b2965fc9cb7968a5a7295a92a2c2caec9c58ade3e47c85c4ca32c4b72b57ac7))))))
(br 94
(br 138
(br 91 (k 0 0 0x0) (br 147 (k 3 4 0xb12ccbb17650952cd) (k 7 15 0x30cd7226af8996d9465891b2cd4d4fd234eeb24b53bd28d92645d564a32c72e29b2d47d314ef129b0539677b35cdb28cb14d9c44c712bc932acd4496a4626698c4ca31c4b16399a2669b2b5b6365af431565d91a28dba50afaa9)))
(br 150
(br 178
(k 4 6 0x2c46b96e5daa44c71231ed2891b6d9)
(br 166
(k 6 13 0x18e599766da92bcc4d0f11328cd2ca9225299b0b234539565795a112a4c4d6752d8e6dd0c66932b49b2245316ed44b7)
(br 196
(k 6 14 0x11b36d3153d434fd334ad0f47c99961b8c2c5491a5b8ad85a4e8da3f2f21e95a368fd1c6d95e5996e95a4f3b)
(br 202
(k 5 9 0xcd0db3eb029899a65263d10b4287495e6265a6377d)
(br 208
(k 5 8 0x149644a49126cdc56915389a765ba4e8fd845496e93a471b)
(br 214 (k 3 5 0x2fb692648db6579) (br 220 (k 4 5 0x9b2b446d362d0fa5299b612365257989a477d) (br 226 (k 5 11 0x992aebfad69791224ac235cdbbed24b8a9298a36b0b6569) (br 232 (k 3 4 0x87dc4b8a62d924779) (br 88 (k 4 8 0xca6ed244896498a24992a579) (br 76 (k 4 6 0x6dafb49093db4a5b8b64b0a1779) (br 40 (k 3 5 0xb49a4590e4b891ad9) (k 6 15 0x1232926cc4cb4b231b0d728cab2bcc32dcbb548529525da6cad348cd374c7448db336d2bc85d6443a8e36d4c4a56cdc4226e26caf239)))))))))))))
(k 5 7 0x5651f24f712e2a49b245eb3551623598e5190f47db765112bca926c8234d)))
(br 106
(br 134
(k 7 13 0x4fd574ed134bd232269da4697ccc3353b99897a655f4ee4e216a191a9dccd2357d4b89d244ed4391a4e52666aeac249ea31516922549c4989ca915b893f8ba76a6963310abd358f3653b50e664ee5e1b35f265474bd3b9395f2dd434c62a49d378b8d92de5739)
(br 152
(br 166 (br 54 (k 3 3 0xd28d2bf55) (br 30 (k 3 4 0x272879b28d) (k 6 15 0x44c756392a9794643db6599be5ba845b8a44d96f91099abe6930a328a4899c8696ca921a4090a48952712aca345b90f46a2f55))) (k 5 13 0xca4da567d2be4e712ca8af9a6b21a589249b28d0ac97f134ad2345c3db4b225aaaa5651b5d))
(br 162 (k 5 9 0x44c8ba34d08a234afaacb3434ab35d11f5ba16afd3430ab3abf1fa695f526cb6d) (br 156 (br 166 (br 102 (k 4 8 0x5ba8c6d1fc8bd5ca4a3f3355569) (br 54 (k 4 7 0x48d2b47d1757c6cc2d51) (k 7 15 0x8fa768ba6d5123f0b1469792aacadc6f8ae93269564a8a164129546214fe28c4dd2557bd91b47e661a4a52ec9530db28d0ca3a8791450a5652a529571fc8da3f332da5d92a61b651a2d29c5656eaf91f85aa24cca33651a3d))) (k 7 12 0x2768b9f585082528fb152369da2f5523e91a362fcd72844ed46898f27d8a91faa98915f46d94afd549b6d2aa328fa2468fa7765b69b45087d46ad245dbdaa955c2afaba955b688d2862acd32a5c91349d1bacada28d6744c89a37593e91f5959b5d)) (k 6 12 0xb95e5592640f27d14466a86dace93b3371a2e93b2669ddb452942cd46abb4917e5e5495849ba76a196fcd268a1ce8365423651b334ed1fb6933142656759b4d)))))
(br 172
(k 7 13 0x1578ba2636637395248dd142dcdb99a2ea8a4661c541278bd95859cafaba9134ad2746d65b68dd5f56d33579aaa9232add5f446db49caaacd2b46eafb5d8aac497a4695a4e85a36235556345d26693b75511874d8a8aba86c4a9b3346d3b0c76ec9e9246e8a99)
(br 88
(br 190 (k 5 11 0x17ec2d2452da50d12d154a5a4af36157496d95554542ac934b63739) (k 7 15 0xa9625492259a1325d6b475348334eb491539513389b694b2d23e969431d4b74b5855d555b4b12a492d5551227655cb5755b4dd54cc418a790a4492269252561555324c552d4b3315272a5885127398da4e0cd8bce64622e9dce63e2b61e0d266adb39aa93919a98c6d0fa48585bb495543348aca94663ce62a13f97ac3495561a28691ced8922455a7691a3f691569dce65b65))
(br 76
(br 138 (k 5 10 0x2dc4ab145992a6297426f12afaa22a96e3d5b4554a12de6691c34599124a9428d) (br 134 (k 4 6 0x1451b29dcaca2939516671345d23) (br 162 (k 5 9 0x25e268fa1e8daee1942912add61de447d2b46eda5babe4ae1739) (br 164 (k 4 5 0x46d130457d085489676f4d25554b2d) (k 6 15 0x5ec2ecab30e26b3851a369fa5a5ede9a59518e6d81245a444ab0a36c9b32aaa5b88562ae4d916e62616a51368fa3626edaaf91f4b52b48d1b45d1a5b92d47e1739)))))
(br 184
(k 6 11 0x5a5552d331455996245861a66d2496b6496aa4aaa7e8b85bcb61ab9172e4ad2a49b2515530d2a9cb50d346863645d17295c4949624e2456da28569625492e56f4d)
(br 58
(k 6 10 0x1cde55122549066a8bb91cb4234ce4364792e4a2272b4cb4cd534724b4d22c34d5262aa50692f234a369b31)
(br 52
(br 82 (br 190 (k 5 10 0x2569da5e93a468591b45e9b3914f515569da9aa4cb49c9a315) (br 196 (k 4 7 0x25e35d465f8bb4d2924e515a6c35b5) (k 7 15 0x1310bf9cd34cd0d9a6a932d055cb6d225b57bc92fa493917f49a6c349c9526cf44a6ad286aaa2274d4c62a236630fc512ad4d968ad4b48596eafd3672b916d9ca63b5139a68fa5347db696d3462a568b4a734d8682de9b394c44e69b91235554b4792a4d9a290ddaeb4a6a72a4a1ada8a6ce573a1))) (k 5 10 0x62afca32ccaf2ecdf19a689b2c30775f9766faac978a3c492f2fccd59e92b7))
(br 46
(k 6 14 0x1396a561544b91391c9b244a9253561515314b5551528d1e4b52be9391a5152ee4d49721b2b4af254972a4a97737d122bca726c80ab968e43d42ae549292d92a49c8b65c9526cdf54b89)
(br 40
(br 82 (br 190 (k 4 7 0x63ac22cce569364368fab9) (k 6 15 0xb6a5a0c2229e4194369b396645f94656a5aa68a453672cc964434f2968534915f50e9ad925a9cae44b54d9c939d4b326cf444b4868b2e8d3672b49b20fe951f57389)) (k 5 7 0x4999a59d6e55ce4514cd68672791395468a2bcd72acc3488aad9))
(br 196
(k 6 12 0x19a6d9573919a891ae618bb36cc32a922d91b64e54943531af8df336761f55643430a5abe8b2e8a1b395a496b640e47f1852a16ebf42ae69aa5)
(br 190
(k 5 15 0x1172dcab9c8ab6c8e422ad0a9a537a253702d4ce5611a19ca1b995e56925ab92a472a5)
(br 208
(k 6 11 0x42d453156d33549224493640b4cd9cac20b7a2ce6f239010b2acd6f67221b3b9687f234968568b4457450d9c9b25c8e69aa5)
(br 82
(br 202 (br 84 (k 0 0 0x0) (br 92 (k 0 0 0x0) (br 108 (k 0 0 0x0) (br 44 (k 0 0 0x0) (br 180 (k 1 1 0x4d) (k 5 15 0xdab0abaaaaa2a1b394552d6c48aa5b8117ea6cc5612728aa5a98ac242ea599)))))) (br 84 (k 2 2 0x4b545) (k 6 15 0x13b29a55cb51f24cad284142c75699a968611e52d0f3457450da69a25ace4b699b9925a9ca63690c26896a5925a2ec50b6c9528d675d69ad912a3692d455315d50ab9)))
(k 4 8 0xab1b68b96e1f93355ce48915e6b9761f956d9))))))))))))))))
(br 111
(br 141
(br 150
(k 6 13 0xe11fca91317093654aec9eace97adc9e92aa5915a3acaa0a5252e9ad30a0a9ad35b966dd132a08dd2e4b34556225cb370b1452d132c652a993d52e8252e9ac71c238666a298ecd)
(br 164
(br 98 (k 4 9 0x9f18ce12654d29a6eca54542515) (k 7 15 0xa5455a24dadc2c56edd284a70a15b94ed51ba24eb168952d30b168942ab1c238562cd02ecbc9392eb11e5136894d12299a8ae16693349da6b331ad8ad299a8a2cd2650aec539764396e4f9564f54b21d134c8dd9494344d62c7))
(br 80 (br 192 (k 5 9 0x3698f394243567abad6495d34669766398b4514d9c923151ab31) (br 199 (k 5 9 0x2b33d425314544ad439c8ab60eb2a68cd31e7a8a8c72ecdd35e6365) (br 206 (k 5 7 0x6ea9aa2cc45358f3919a6394a6acf49cae26aa4e98a7b15) (br 213 (k 4 6 0x49eb33d4c4a6c54aca9a5355f98a2a3367365) (br 220 (k 5 8 0x1aa4ccf5151a65d9722c58e2b54d2e48d6a94d4f50f514c76698b65) (k 7 15 0x4bc8956509a6cc484b324ceb33d26698c545b8d55a9ba559725d8bb2dcb96b8b327ab12e59a136b350c8344d8e62d949892b4fe7a8a869a7c8b31cb30cd315c263956afa9b3f68d9927a8ad9c98dec59caecbc7)))))) (k 7 14 0x27ea1d055f4bc17d4f5b8ce4394e8accc6ecc42a656978dd98aaa4c69a44c83314dd34e522c4a99ea2a1625696ed337487b3494a1254a8aa6b152635c58b1ccd3142dd9a6998a932d8b4d054d18a6eca53d4546698a93348a916e539ba598d32dd0f668b12dce15154d62a4cef65))))
(br 138
(br 152 (k 6 12 0x1335894a9aadc49cb75894a5266ac713344d8ebb0a495f5f2733b21d62276b19ab4c19541286be5072a168b9288c62e56524cea524a1b8a76d5) (br 150 (k 6 12 0x795854909cac4d79d939a3d957d234cca769932a529392e5496693b6da7b4111a36c5c95ac54c94b4d15652b223c93964562314dd31cd7296262e479315b735) (br 147 (k 6 13 0x3344f612348f24485d1bb65a48ad5cac42acb76695a5d98a8d087a66d3ac9594f68299282526ca5c976505a2a50a123692625499e85c9327f5c682d51495886ed2561576b2524a12bd3b55e7b35) (br 155 (k 5 9 0x15f214773154329aa398aa1d24af1569d95e426aeb2862ace68b758d153baaaf3d5369335) (k 7 15 0xa1595492e55754c31692cc973470b9abaca50d3d508a357cfc2e542b2a9257c4caca6a29c4ca1aa79135729aaaa6b9d14f226af8f498c4912376b2b4d5d0a5a4a6d65414f5421b6c5344cd176a5176d504e91b354389eada692453255ac6921dc8719ca713eb757ccc6ba8eaf96d53eae314b93457f50ca7d5e6ab5cec55caf9fa8e3467615b9ab0aa9d5d3b5266739)))))
(br 137
(br 150 (br 112 (k 7 11 0x9944ae60c43fb0ae45d8eeb12d4989364b9315d96711a4ca9b5725d665ab4c15a4dd34da3d92e59b14629525c91652b6c538a7449a6479614f4cf9614f7124bcbcb4d4d4d59869204934e4a95698acd) (br 82 (k 5 12 0x14d42d165196642d294dada1fe6ac704c96294c2d3563aecaf152b8a9acd) (br 109 (k 4 9 0xcaac5294c54d2bcb929a98b1c4ed62cd) (k 6 15 0x1665c9ae5a98b3b18a872e2750c552566bbdf49f9ba59cd45a58e629ba59ca494d349aa52a6a342c58a66a4c6e87b374b39aafa948c535e9a99)))) (br 148 (k 5 9 0x31c63d24931a73b14e6b94a6d98f4512e9b9a66d9ae35e7663ce435cc7a4a7733) (k 7 14 0xe12a54314d52616bd93d5554d7096554ce4584dd9cd450f14da48d7524a79d8aed5ca6a14b8a84a6d24af2ae6bcee7b3312f9cd1455c7724caf5269a18954579abd3549708a6ae2a53544ce9a3baaaa4a1ee197c345ca8aa8a92526728787b37459d253b2be67350afd5d629b93e4b89c912d55a885284af5c89d942b924dae2a5352c449b54d32bd76535592c5355458f31)))
(br 135
(br 150 (k 7 12 0x294b11ed4d4c45192a58a7ac72ce166b159d8eb9162db23c4c5623590e4aace9e8b36db4c24ac22a441a26cabe91a2a4ad2e45cace82a6854ab5c2cd14e253696154d4b8992a4b15989528ccd2c5bac5) (br 148 (k 6 9 0xb3314d118ad316c6296e2dda62c4c52cda28518a6d9ae932e4c1ac6999a25c9b62cd8a27a6dd85a73b) (br 149 (k 6 11 0x334e13144f6d2c29baa6a622d458b1cc53bd949aa6231cdb2e4cd3154373296ac9623859a6d8e1629a3492be5359a5a9726e9b63758a2cda33b) (k 7 15 0x14714d43692a8cbc3854d86d142ab931a3435265f41157599aaa08d13554a6e9595354136c99354b52aea4956d197cf4344db334d59e943a086896e1a6b16e99a529ab3d5154193cec86943a0a7a5254193cdc4f566314c76e8b9344b3534629a2dd97cd497935a2a1a2ccdd56c6898b2fa492735d3551e77331aa6e9726385cdaeb72cc9d95ab936e5f31))))
(br 132
(br 148 (k 6 12 0xc5374db34c599766d9a6af062aa4b1296ca9314a5c95f810b1598576d2c6a7eb116248a8ab3689726d8b34fcdd62cecc7) (br 133 (k 4 8 0x50450e7e6ecad394d49f9ba93cbd4d) (br 166 (k 0 0 0x0) (k 7 15 0x1c2a160452932af2aa86a7a9aa62344dd3145550d3696552672cdbd8b1912cd2e4bb3445c8b366d6cc5375313f8c52dcb9344d548850aaaa0983c9b42a3acc59ddc1a7354f56657d6cdd4c6ae1321f89a2dd2441a858f27))))
(br 134 (br 150 (k 6 12 0xdb31d7d438c736d562ef06b8a948d18a6da64264b52e58e629a66dca415250acc44952ad668cd5b8db5c9764c8c4916a54c4992e4d32ddae25e66a973f25e66acd8ae1) (k 7 13 0x5653f514c51556696e5d98b494c462a64525396696a5c97663a94448d23c9325ca722dcbba4b54688b7629b64cd4b4fe924f4b498f3f1725298e6dd2ecb2954c19aa5234e12ae7e18f4552c5bccd2714aa2a9693d947091b8150870b34db2ec70b155f2b)) (br 147 (k 6 12 0x2e4c718e891a25d9336399ac9ab6a50734cd8e5896e4198a6684e96a4fadccd314b116e8b23da6dd0bb2bec6418b5515a73f) (br 150 (k 6 13 0x4cc348f2549325b962c51aeb91aebb14da1a7e52e66c713f5358a5cb6c99b4cb2a6aa688d2c4e1669ba2e5b63858a315772b) (k 6 15 0x63ad2498ee34e933f0d19f9b6af4ec9d98f390a7a929dce69ac9863b2f39b4abaa89ba0c6a731d67147a320db314257a779350e7f2b13da4b1e5794994a773326aa8a722ec5dd15392773394cbd57)))))))))
(br 106
(br 93
(br 94
(k 6 13 0x1592255d6a489a469397cb7266b49b24c927accf5512634d2d21967b4924e25f1349d179fcd4449b24ca624c69a49d4d9ac242884ca1d671b31328ccd468b7546d315)
(br 108
(br 86 (k 6 10 0x8d246b510e3491a4984da168710e53a349319e4c25ca75292f44d33439268b29ab4a461448d5292349d2f7d11a6397e44ca3438bf4ad2767) (br 95 (k 4 5 0x1b45d24e69a54539468d12e91a62b5) (br 92 (k 5 7 0x9aa2b6d1748987a8ad7498a2b0d02a288f21e8515561b4d) (k 6 15 0x4b8da9901c5418a9b523535324ba6c85132891323289f25d368d1324291a8f112958c729c264faa691a36df443a2c5f4da943292e48d272eb1f46d3d44d3695))))
(br 143
(br 138 (k 5 10 0xabcd54b52457eda6688dbe8c7a6ce4a4ccd274c44c99fad8cd3fae341) (k 7 13 0xb28aad962eaf897adb5591ab62932356ebb3902ff224ae5ebae5463c4c9796eab98e439cd342cd4d97a6e596564bd1716edc95f5b722384d1bed36734530a4baeead9092668aae897e559159d4b2969790d61a693391d046394e5b95f22697c8d5b53672a88afab6a6ce5795268a93cd48b9c2a686996270ce57914d9ca66b942726273134bcbe5b55d1734da896f31))
(br 73
(br 178 (k 6 10 0x4551b2ae3391e6b96f5f22a89dc42e5958da1686a2a42e26871514264698a368aa574d13916e438da1a85a26e1) (br 164 (k 5 9 0x448d23ca9495274d111b4aca34391b4adc2b111e4b9ae99) (br 192 (k 4 6 0x1451b46ba648d96f5f2468a92f57d3189a3757) (br 199 (k 5 9 0x369329735cb726697a4e859334e51535d234be264f63757) (br 206 (k 4 7 0x25e51a1c4ca5cd72dc9ea8a9aa2b57) (br 213 (k 4 8 0x59c4ba4e6d12e9957cd72dc49e2a8da2757) (k 7 15 0xbf2ce33a5e51a1c3c8da4ca5c89b5cb70afccd3152d278aa5e4555f91a8a859310999ca2a98c8d2f899454f4c38dd5c516fec99465b9314553d8d8b75a65e24693c5498a4e97a8a9ec6c97a6313abf1c5f92f28d0e2652e48d156b96e48c91c5497c4ca9a7eb3c6eafb9)))))))
(br 171 (k 6 14 0x29698c4d2746c4c96668c544c53752cafa6a5b91b3349e2a979159189ca6b2385891ce53d4c54b25eafccd158993952d3f1a7278b9155049fd7e3685) (br 164 (br 45 (k 5 9 0x21299a7f23213271a31514697c4c1330991a622f699c264e8688d8aa2685) (br 38 (k 4 6 0x46a24711e4d12dac6a7a66a1ab1) (br 31 (k 4 7 0x2c486a64a687aae8ba9e99a69) (br 24 (k 3 4 0x1a2632c44e94ae1) (br 17 (k 5 7 0x534e1132411620d1698da275f4ac176362664685a2a28e2669) (k 7 15 0xa8a6426b551e48db9ad3c7132449620d2e75f2132b23c175318d8994d53d9192785a2a8988da277d4545451bb9194791463f98fa50875894b69d59a45892746d5f4ad320bb1b13261c8c93a5e95c2c639c243c4d1534e3c688f221d627086d5349d4f5322c43ca7a4695120abe994281c589411e5552356754532234a5344790da2e99ab113ae113a9ea64d215)))))) (k 5 12 0x1a4792cc21d464594e1fc694d94ab90291e54a89344699c2afac44f6aa1e917346823ca548d)))))))
(br 99
(br 94
(k 7 14 0x2caa689b274a32c4a735cb7aa8aea25095a95929a8950cc43650b48e7e4ae1e8493148cb74fe4f3526695a362b68993893aa2acabacca24695a4d99891742d2e4ce473d0d72b4a2aca92097acaf2691644da24995088baba5bcc53d1365bcced315)
(br 143
(br 152 (k 5 9 0x2d428d734e8fb6d0a1555414e87a294b336d344ea823287a5896b5d1395096ead) (br 138 (k 5 11 0xcd50b22226fa545352dd473952523149335433349c1f6fa56abaa699b41) (k 7 15 0x2be45f0b3909959d0451d5f9ca66a0d6c15d5696e696545ba9459eaabec24616165bb36720b7c2a2eaece551a294b29733a085b99a85ce6574d2f249d39ad8b6b0252ce5510a13992eaea72afafac8d169b35051c2c68adc7f2be9b9c89add49ae0e6723)))
(br 108
(k 7 13 0x9d24499a1e95a3689a4e9924e9511687ace44c954c8898ff3546c9b42d27439271f48726d3ead0fe939360c24ba4e792166d936a156a945193a5384d2750d5087b21d5abf097264915392a12e9b2554ac3)
(br 80
(br 164 (k 6 10 0x1394ad354c53d1274551b9eafa3d16e37962439129d13a4ad4e5b9f493a4689b3450e4e89a4648e670d) (br 185 (k 6 10 0x10d14d86a6a36eb289302a896b60513ac9a4919e49194d51d0b50523999b7690f3792b226d5a3ea1a99) (br 192 (k 6 10 0x13d0cd9ca7b1b0ad2750d9c995535792c8ad275133113a564799ecd44f672acc9c4f47a91a6a8a8ad29e9a99) (br 199 (k 5 11 0x45d0b46d2349d3507d2b4cd42e7227b39cc9273c931b4af2656b365) (br 206 (k 4 9 0x8aaa2a6a8b695e5592f27922a99) (br 213 (k 5 10 0x27b31b2da4516d2a0965991e46d9274d523abd657916299) (k 7 15 0x27abeada568fa66ce41f4cd9c92405aa2cf56d5f4cd9c9642b4cd07e7d9c9a456a7aa699a792568a9415464698da43ca9a2728aab6dabe99b79306ca90d654eb590b491269a873189a1617f392262e8d90d287414c64642e6a27ab31ac9b32eb5b4e4f57)))))))
(br 164 (br 52 (k 5 8 0x2fc2887ab48f268acc554795992a5f9a2b10f24d9a2b7) (br 45 (k 4 6 0x10a8903faf90eb8ac44ea1a99) (br 38 (k 2 3 0x651e4d1) (k 6 15 0x24e9ea1a9aa4685d7c4c904166823c9d52b14193a1686a2a89a6a2fd3518e4622662959dc689715895559d7d545321511229d3221d7126562230e23c9a221d62310f268932434cd615623f)))) (k 7 14 0x19b6956428b0b4564e9fa264c53f8d94d4c5419192752d4348d0b9a8c3899296b63f92ab312abf2dd0a49d1546d234d4b48f2aca149a22b274c53548c3cad2ac932852d88ac9d1346ca6a63232628acd44cab2b4a14d357))))))
(br 109
(br 143 (k 6 13 0x2169ab0ebd91553ade336664fa8c2cc9bab9867f136598c39311ecb3ab89e5711c30cbdabb3e279dc5f99d1e22eb92ccc33f8b328cad264b130d3ed3) (br 149 (k 4 5 0x2670b45c5e9865c97f0f) (br 151 (k 4 6 0x1570bd468fe365092e66a4f509516170f) (br 139 (k 6 9 0x14d2869ec555b0c387cc46b94e43cd35c99b3f1b2b4a7a61a7666d1429e6a6997e6199b3913f34d0f5c90f5e98737) (k 7 15 0x50c69af6a1ce5453269ccd4a59a62f53d9fa2629d571a53b52434d72d90d3b4a6a2891abd998b917b339bc5417b4956c5ed0e669fc250b0aea83155c8d35457f0d055d651dcd9b0a7b354de2ab5c3c4e47f1ce66a2a7e1a65c4a3696946517e8d5062a4fe124cc61c561a13ed3235352aeb5c561f31)))))
(br 107
(br 141 (k 6 10 0x19a5f94e61d24b299a538e158972851c220c9b5b94e589395a99a5ca845b949224b998a122de2abd) (k 7 14 0x26ab92d4bd0b98785ed244fdcc2f517579989aae67e2933550d6b9d89daaf334fe7217a5b987359bc54a5a8a2e45c97b1354e664ba7e86a1222b5917e5896a61a245fa2ab94261f3115b2966628e7e29c9890b9eaf484ad45192685ae4b7126c387cbc1fe2a45424e2aa30c357e2a7fab85a893518ff57848e60e15192eb9344b52f67e27ea32f47399c8c87ae619b0f9dadea584e542b5334b99f97b17))
(br 105
(br 143
(br 138 (k 5 11 0x4eec6b7a36a5b3ea3292a0a628d866a267f28e737b24e9ae341b4ad5c9864c97ad916ec3a4f33) (k 7 15 0x1612fc9b26745276a5a3699a4f411475955dc294151f7ad7985d08cd5d56d5555dad86c8a326c9f448ad3dafcc30d98baceb912eb7167ab844933855768a99ace9b3912eae8aed6cb3a274d9caa29985f93f5b59e4f3513946c51d3e59a2f7515345e9a5eeedad13a5ee448de7d7e4cd3b51824d1555a585ec6d395893952d3346e2731))
(br 141 (br 153 (k 4 6 0x33539292b75dca497b4719b57) (br 156 (k 5 9 0x9b2b42e53658a96a1169b2e3c3fad2850b12dd463fad2a2d244557e569862b572d9) (br 158 (k 4 5 0xa4d651750456569449b331) (k 5 15 0x10aaed5d1757e9a93a82a18bf28cb15669e2fd59a98b7a4a973109f25e633f)))) (br 139 (k 6 11 0x2829e9b31552d454fc6c9722e4bf8a8bd2e67ea2cc42e49f30db217ed5a845090b57186d9988bf9dce43f86b51c7f8a87f25d13c994598aee9fcd44e4b950e628aa7f27) (br 137 (k 6 11 0xa3accc32fc5c95a5897a1365192a871728f5998622cb35157b5f8bd525774fcc44795b5f8bf27c37a397f273871669fd5d0e3647f27e6e2e49926cad27d7b2d4cf33) (k 7 15 0x14750ca5a72a1ced3f05fd254f50e8e33aee29e9eced495bccc60d46a59629ea673721a85a1e3685091e4aaba872dcaba665ac24a2a82b0c3ca4c356627d450daa2acd0d4b90b9f89aa830f2869dcccd98ac9c5697a4fca5cdd2726e9fa4f7517a9dd0c4ea7b398a9335d5432beb5acb278697550ca3ab64fa66b5a872787a9b31)))))
(br 159
(k 0 0 0x0)
(br 91
(k 7 13 0x534bd4299ab30a4c8e36599232cca7159155246963c8acecbd99a2c0ce364599c2922ba4cb3abadeb1848a922b96a932ce36972ae4e5338f859c7d3db1a565153d2125c92f3129270ce6362cd2b4e61a5c62a46ca78ba8c8497228cb3158a354cb3209151ed632b93b2f6670f14625e6693a971fc5f92253972a349e3e28c9749c75498a687fafa4692c3)
(br 89
(br 95 (k 7 15 0xab96a27284d5e3eb1a1a49e46958c3ae3578aa5c93a46a2a2a89a2c4b8bd9391a1268b1a23c936972d5c31b0875dd273993b03e870dd2745ccc2b2c4c9d12688acc9d630f10d708e14d5672d4974486e4e8eea3) (k 4 8 0x978f26692a971cc2552e66c6c2f4b9538ff0f))
(br 83 (k 7 14 0x45c89a2e8aa8d2f22e8aa5c4bc8b27e2684a3e1eca32362b3311a12731708a31eca54566b0f1174d89326ebf1b0a5c9a62c1a66b1a2b27216898a8abe39a174b8fa125c5878a88fa8d2f19c73b78fe5b55f17b438d8b926449b261999aa50fe4bcc5159384f52f44d4a5c92a4cb656526a8aaf61ec3) (br 95 (br 147 (k 6 11 0x13329298a6aa088ac355d2f4cd2de944551fa48cd2d612284ad6c93348f767110f23e9f26c9761a6625d2624d169d115458d1a5631a4c8b3983da5e9f22d2b99a1c4b88accc5aa67234598763) (br 77 (k 6 11 0x1174ac47d0d4ad17a998691a5c8fa8e45a564b9394562ea312ba3923ab8bd8bc6c5191646c574ae8e22d0f33) (br 112 (k 6 14 0x11b4250d43d93398c68b21f1348c55d4745aef3328e22d0e1ccee48d0d43d2e9308496a87a378f5ed6722eae29531a38a6d5d475dc5b3b884a37234b85b06c2d90d9751e2ea3) (k 7 15 0x10f4cca5b16ab91687a92999395643692e3da2ad92948a8a33d94aa1346da28c7322c9cc6d0f28e43ccf2e62ca5a2a45a1f516854910f33c488ba8c7324c8b12e5ea2f1b2570f25763116714cef68d024d425696a8b46d7c4b91aa39394bd09212ada2b2345c8bab92b4bd13a584f94645e0c6b22b4725e95a2a18eea938788a94684a1e97a57475dd2311697aa68fd5e6735)))) (br 104 (k 2 2 0x25cb9) (k 6 15 0xee27a8c52a4e7f14a3ca5c9f093a732f58d4b44ca346db225eae46d278f97ab914645d1b4ba4e4e93e5747d434935ca5428cfe4fa1e4997aad))))))))))))
(br 141
(br 97
(br 94
(k 7 12 0x3148f1476125e668b95186a62d34849278a9245498a26c98b4d1e5d05c902a34bccda68932d88a670ce69976668d9519527108f48ab28488d4497254ab42c5931664925f0f96a12136539661d1670f9ea2a99)
(br 108
(k 6 10 0x28c3d8eabea1e51d046ea468a8ea87975213672574b4f52fa6a26272a2a134d48d15aca6426d464793d4bc8f28e8229646d0c5b5464aaf69b57e9aa5)
(br 143
(k 7 12 0x15f25a4e51b4d08da6abf8929b7d5c418a81a68a5af851a94ea534a957d1b410a39ca5e62a2a968a34be829924e5057d5c6be4e5154c52d60c96dc4ea4cac4898d12eca7ab6c717f5f5b91a57c9f4d94b296a4d9cb12fe4e5485dadc5aa64ad14d4b9baa3628a3e8c5b946c727cafb2e93d9da729)
(br 150
(k 7 12 0x27a97b2a992c659aac2fc5cd84ad588ca972b14c8cd2c54b71147318ea31556468ab5c683651325289924ea5314ad2c68914ab16e97958ed2287674f4bf918a3b14c759ca45b902287295c91231532245ba2872917497a655a07948902a2b151a66866adc66d0d4b4d)
(br 171 (k 6 13 0x505595349e93d5142b8feb1b2ea1d064e2b7415254d4be461d48d5055953662770a52c567334ee4d054adcee51d4648d325b27a938a7ab7415254d4be4611aa6b4e6293) (br 59 (k 6 10 0x1463f9c4589521f8eb792cd4d0972454a29a996289131c97589522c59b4912e59559156afd054d2348aa66938f04699a62d35594a69381) (br 192 (k 5 9 0x69ac54d294cd314a92e4344912669a694dd94ab349) (br 199 (k 5 6 0x1411318babeb1294a6893a0ab22ac93589415654d4553349) (br 206 (k 5 10 0xdd162549c54d294b333494b142469a344a994ab25c5594a53d24d634912e5196e153292c6925b) (br 45 (k 4 7 0x136b728c1fd6e3d946252b71eca327d2749) (br 38 (k 4 6 0x711754d29a5e4549c4b3536ca93) (k 7 15 0xa938a9ad32cccd166a2a9ac50fe5198e5bd4787ad25d4469c45d22a994e435d672def651a1e63ad34dd5854ca4a5136b125659a65261ec63a8a9928c4c946931194d5c449d05591526eca42ea7249ac4621af415646eca4529ba6299b4d16e53ace93a4c7f49))))))))))))
(br 105
(br 94 (br 150 (k 5 9 0xd95a69a2d259ece5251eca69071584992b6a6524b93369a94dc44f90a4c96ed7) (k 7 15 0x1664b94b12f895dc3291a4b9669fa681b4b932d35915a4b32d6ea3746ed0d49b28b92cc97376ab2926693c54beab2b8a2e554b54fc972ccdd94aa65654d99cf449d1e638ce5689f2c4a32b4b387851d34712b542166bf50d3d28d6f31)) (br 112 (k 7 14 0x94927a09ad11451ace8a5171aad1469d11f5954994a669cdf49cb34b289ca8b6598a128fa676d0972ce724e54ba0a86364b91b37b54d4998a7e5951f526534d1314a527b2b0221e5bcc54d51509ab8cda4d74c0931ab89ca8e89a86ca56c8925d4d4fd69a495b19b3f25d4d4c5262fc98ad5b33d097b48bbd4d674cd274a49ea3f47598b32dc990f6a0ae4d93369a10e9ea97531b25cd36632d) (br 88 (br 148 (k 6 14 0x14b4f42167a36b1a46afa5697d349bb6513137527552aad7a62265bb491672debabe95d5f46d2b6eab2c7c599bb2d) (k 7 12 0x4e49ea648f942aba935f0add68994b53d2e889cb53d3adc4a09429cc5c9695d5b555525574b683952724c8a0e54451746ea7a99b89314e6be8be249e884dc5392b49965682afdf4969534399d6245cd845d2dcadb8b062fcc729eb72b6be15a5faeaa7cc5475053d16942943398bd94a497145e7a5954998856d967359)) (k 6 10 0x2b4c52ec51b3e9eab2b72be8b91766a962fcad2ecc52ceb7a694daca341525aa7e5a2eca92d4ad2cea7946b78f8c52a4b7a48a92d4bb2624b9bab749ca4639765496a254a34f49e947415656e99))))
(br 107
(br 94 (br 76 (k 4 6 0x16e459372d4244d8a727c975496f3d) (k 7 15 0x3742ec97c78b6b190f612528aa63751c24da874d0bb70832dd45c93f61548d44d98a548c5ac898a46a6cb50970a1410a9ba198965d7b215520a33d5752d14d96aba84a15c26297454884a15c2bd98a33686671316c931a49528a943949c425aa92e52950d4a2ee464c5438a9bab7)) (br 66 (k 7 13 0x2dc5d9525ba346c91a9f1765c8dd17d6e9916e4695214645adca926ef6a18ab27a990d15b936a1d3712a50d92a51a4f840972b71765f972a950d4b6510e314a95593215d9cad3658b9654b72a131b2c5c99c4ac4364d146868a353e22e43adcc55893d4cd64468fa2eaa5d045bce531a6939ae8b6a94a12e4b10c645aec9194a98adca4b165ae1) (br 108 (k 6 10 0x629526896a5da3431556549765aa645a976a51521429928ca90a14ca95762ed6a4b47b5c86d48d8ae1) (br 80 (k 6 12 0x8d08d5d96a5c98a388f62ec9b1ed6ee10e11ecb79c88d249713852d38ac45ba9411ea2b849b2dd766394d565096297299) (br 150 (k 6 10 0x14a872c458aac1c562156b1c4ac2584b9a0dc44cd235b949a196162ca54d29a5d98a388c52d4b93d8a50e3315356ee116263972628b72c4b531cee1dcb72c47e99) (br 45 (k 5 7 0x9eac4e114a15251add1a1d462a1d29588bf315c349) (k 7 15 0x53559234e12629eac4990ab58943948a9235c253463cf5321ba5891ab716e58952c5146bf162cd31cee2c4a527a994a4e107f5b8b12a58a5f99a639dc2a38451aac70adc5b9766396299118a54a4248bac4ac29cac4536821e8a246b8462264a95ed433145db84519564d976b729c7e294a0a629ea72b1287293849b49)))))))
(br 99
(br 94 (k 7 14 0x2be5be1c51dc55b05d9e8b7315465b4c58999a1069b49cc52dc9928f12690b734e6ca1adaafa4e628e226c7131546284b95b8c9a4621e0cbb47c6615a8949c671c4b9284c52dc8b650ab26c6ba19462472d4252962a4e5ba7c4c8cda1913336f6af834ab66e94235cf4cd5b90962d4c4b5152ad8ab1) (br 88 (k 7 13 0x42d74ad1163d85f294e21aca32ad0c2244966491428a12055a2d5320f642932b350c43a0ce21c4852647210a56932b350cab2712d47d5a47d72509ab2ae50d6c9cc7d33598a151adc5b57d2b44095b5da0aaa5262a5065a4b652c5) (br 82 (br 148 (k 5 10 0x5d44f712a093eb2d24a197650d6767d832fd4b9396f2d0c651a271f) (k 7 14 0x364b916e51944509b25c9a49396ec5abe8109945e7a519494259a57cad28d7ea5d048b94145d6eafa4fa119a968cda0e5455abe146a5a655fa0e24569422b4a36c843933a745d95a0df41a4895a4b9568e25196e1b33d28cbf52ccda0dc444d4b2fca317e89deca5d7d3628c51a26a5a6ca491c4d94e551c4899fe8628d6715743e933d3356f4d)) (k 7 9 0x11f5245c9a2b70b95ba1c16b2d4fa3e48c8328ccf8d19eab2b7a0a0450a5a6c94618a5acb4913454994aac2e753a6aee47e524f4a3566821e4870f24398c62a531328d3e27d774b4451ed2927a51d055699))))
(br 110 (k 0 0 0x0) (br 108 (k 7 14 0xe64f9128d1274fa642b50e5393ea6a9457d274d98abd04b531448da52a1d5a4b5726282fa1c6f65d774d93e21d975dd1749d1ee112306d1ed15b698aafd349195f3169b6515f3169b594688ba4f3127aa29135b093b39463b8a3aba8f4d27aba90a55e9b237092d0a293cc4939531548c23516ad28d7abf) (br 104 (k 6 13 0x2c49923c9f14759d27a4b1ec091e61d6749e3e27ab12354d296aebf11e8f90a4c93e24c9f14a850b6398ae7b5facc5256691835a2cee11a972d48b498cd8f9232155747d155dadc5b966524eeab) (br 112 (br 95 (k 6 15 0xae97b2909794d34b492e3ca932d48c99a8a2250912d59692a2ab29ea129cacf0a4b4a2a6739a6927296a0a6739ad8a4a732d2673d91b34b9) (k 5 13 0x8490a96ab45152ea1084ab49965d5743a4e8b8ce3352e4f96ec5)) (k 7 13 0xa2c9cb711a27d324b54913297285155b899424a12a57ac505190aa149c792451a548a90f6ada462f92e815b9272dc8faa57112244d354a29284972b757d272a57a1e44f9528110a3da4e1a56e27cea2dd234095654ca4246919494254a128aaf425d55a092394a5a8aac58abf)))))))))
(br 151
(br 107
(br 91
(k 6 13 0x28d5330d4a63d5322cf614330c9f8f0ee32e8d7b54dbb0f4e422d5387a7221aa2aa53994a1643dba2fccc94a6284aec84a5a5da6723)
(br 81
(k 7 14 0xe14c53d5145c93562a629ecfc32eab6cc939faaebdaec58a8aaca729accca68bf2d5c2385622e4c32fe6a1dcbfa08c3988cd9ec3c1bac58790f2edc2a1ca4314bf2e4c387c24ab865224774f67e99c8c265292469bac58a51491d04a4a9ea5ca5521b2bb112a7ae42da46a6afdc30d)
(br 66
(k 6 11 0xbb176991ce7e116bb99c4c4ba970b42429c932fd5658972669a23448b2ad330f0995d88f2feae23e6723)
(br 61
(k 4 7 0x10f52d3f086b7a1ea5a647317e8b)
(br 56
(k 5 8 0x4342d4bd23e7f13424539162fcc33451f0f2a29c8e62ec9f9fa6723)
(br 51 (k 5 9 0x167434abade998bb9fc4d091725f98614e43dcc5cd846196a55cf4d14cc3c426ae9fa6723) (br 46 (k 6 10 0x99a7f292ae21c47aec7316e7e2ee67132cb091c2468c6668935486296a5ca5c7322d330f27eaba6723) (br 41 (k 5 12 0x2aeb785ed768f27e7e99c4d29097ab97699c2d091330f12f23) (br 36 (k 5 9 0x2dea5a7e7316c4d5335162685a1a94aecb4a628b) (br 31 (k 6 13 0x5157639a662691a1294cfc4990d515762da7f5752c4fd5342d77332c2a6885a5c2e52e9330d330f) (br 26 (k 6 14 0xbba5a669fca41b25a8d95d8e6999f8a2aeede4feae9995745c4d0904b98ccda6aea126bd2c4b52ac4b912c32e4d113c8b4cc3c9f90916d3faba6723) (br 156 (k 4 9 0xab8e6b7a7e99c4d094a50d) (k 7 15 0x2671342d091270f4a4a5a7e9994b458e66690b5dd3448dc23195375021cfd454b49fe4c61b276f0c387a8b7b4b82c4b521af6c9a5eae106498d696a5e961625a95624d870f48c5e96b3f3985596a739989aa66a2c4d094a46cc35764a468c3d1699)))))))))))))
(br 109
(br 76 (k 6 13 0x44ab42530b2352eb328c51a9c28e9bc3d3f55d2e998fe4fd331fd4ec518ad912e4ad1fa58fe4251f51aae4dc5991e62a5e1ec318a61a72b9) (br 81 (k 6 10 0x13f2124258a5c89ba8f4b61ca451db761c3174737a58bd314c35ceae1dc5ea9e671f18a6c9870d15a4cd732bcad5e96626e97629724dd870f) (br 66 (k 5 9 0xad15a2bc975994ebd2e4d928e51d572bd4a2bd664b8a94ad2947ca6a8296c355abf12ec5) (br 61 (k 4 10 0x12e12ee123f352a55abf2cc56b3447b0cc5) (br 56 (k 5 11 0x2c4ad0a987a56949338fa12bf15ad921e9495ac30c32ce1e8faf4c5) (k 7 15 0x2f4d930cb92fc29d7a599b26197225d7f610975f9666197266d346697e61ce455d3f4ce26958c586862a8e9b9cc6690c4f22c859666299a97879574ce3ead15729737579471dd37878fe2f5164907fa382f5095cd0f44d5e61d5ceeb38af9b94c314cd4b861a96974fd1e23d3f39a6630cfe2fccd459744a4b9aa70f47d7a1baaf1fc976189709770a6a5493aad5f98a67))))))
(br 95
(br 91 (k 5 13 0x59c9c5b22d3328c1ecab30c9356c972cd9a12eb3688519869762a630f0c530d2e339471f) (br 81 (k 5 11 0x10f4ad094352370aa248cb329d52cd04bc3d1fa6a4659b1489a1ad9) (k 7 15 0x127544a9234cd0bb49d4b43d9ae128eaba4e4bb648795e1ce4ec30b11e4a9599765584593ee124cab156bd6c8ab24c70a959a246c561ab4669866888d334c33155a5d1232b5c25e94a23d5668893a3d866299c54976384932f5b26199a24d0f334c317aa69c24bb651e711165795351d4b4ba4e12ec514acd13349c9f7095649b655a7b0f28495212e5d93ee12ac932f5b2668e11124bb651e85)))
(br 91
(k 6 12 0x968b568c8d6956c2fd3434646e12f46292a5694ecd2953116f52539949395261a91a5a595455644bc2c4cae3232930993896c8eae10ca31ba66cb45b13294a4caf878d193e95abca32ee3ec3)
(br 97
(br 81 (k 6 11 0x29c4b94ebb1438686eca6163152b2e48f1dca74de3f4b05dcb5314e6268487759e3f570af6e92a6297218d4f0f) (br 86 (k 5 9 0x4b53961ca719b270cd578ff5715e66d2c5797b0f14ebb) (br 61 (k 5 13 0x89d5c86d2c162dd539064492a5c9a2bb96647c3c5991e91a1f27) (br 56 (k 6 13 0x19b0f14f4b1296894e6cc9cbb21e2749f2d4b12f5ba6c90f4a87343d6625d0f1fd8a5d8d9224b32954e99) (br 51 (k 5 12 0x9921eab8fe2f4b50bc5b2764e23d5edd33455d4b2bd0d5151343d32d11b2b910f1e5134b8fec5) (br 46 (k 5 9 0x42c8f4344b91f5710d4bd2c29c7f64dba3169abb8b92cccd3451f0f11ebb) (k 7 13 0x18c668b3938e65a55ba597761296879774d2965da4f390a2a1297ab83449e3ca5d51a58c527aa8acf0b149ac94a94c364e1fcaf08f225ba6297268a5c2bc932f5ba5998aa78789729d7699047d6d3111f234364e24e8fab8afa597753468a3e1e5d924166af2385c9664f1e4b14b92752c59abcee44d0b52c2bd2f0f0fea592e578e7272ed1e53)))))))
(br 104 (k 6 11 0x8324c8fa64ab89993a6e490994bace9ba4e531b28f9744c9c2670d92c532265c27112b4a51347d3285099c7caf70956ad) (br 98 (k 6 11 0x2852e991336124652c834bd3d2b13f55d2e1bace9394cb092e3699c5852b4c9265e9c428c6d328a9b0a9e95a144b8da599294257aad) (br 102 (k 6 12 0x2cc8921c49c46a8487709265e9568f2545e90e5594aa72e4528409a489565097084252ee12ac8758a4ead) (br 92 (k 4 6 0x28c8f1468124c9f15a42a4ea5) (br 83 (k 5 15 0x14b3328c11a4395a3312ca52ae7ea9917134ad0912d4adc24fc3527) (k 6 13 0x9f25d2712ea31094346b43a4e49c4621d3749cfe2852e22684a1a8fa1d271787f49ca6ad26e4b90e93a3c95)))))))))))
(br 91
(br 161
(br 107 (k 5 12 0x5653d98a6a55cbd99c550942c2b6afaeb312653587a72083498febdcc53769c5d2922a9ca5b23) (br 105 (k 6 12 0x26a526669897b151327097aa0c9c99a4f290fe359394f5155154d9a88ada45cd757b55d514e54598a5245435b764f17) (k 7 13 0x29296c9c4992f7b5bd631a26eb3e49ccdc9ade45c6b336f645d0bb1abc4ad31578cd4ad274993d96c3c629ba57a8c49d755293294929c192922a99ac84aabc94cb43592a41a867a25ab93744ca8494b15464b41dda2568f248a959a2bc4c92e42a92d112e8ab14ad0d652a85622164f8ae4ea8c6b3357ac7)))
(br 156
(br 107 (k 4 7 0x115425292771742c9e976abc8c86a5333) (br 105 (k 7 14 0x133535313124d6ba5682aac4a3335ba19adda6929534b196949e7767147753d87f31ca31463f9552e98c7c3363e99a5a266b325e4f0b26693a62a6c34a691f0a56116266ab37b5ac8fced536e8e126f592354d98c5c9da5a4c91a4b5624edab5348db293b9aab315) (br 95 (k 5 12 0x812e4e151a8a2d8ce45945938e149d5999b3456666d1) (br 97 (k 6 15 0xbb2bc58ace9eab2c728c16a4991e41ac55e3393a4b83fa55592758e2654628cc73c84a962af1e4c768b74282a5688ad4091731d0b28d622c481aca9acd) (k 7 14 0x589c2ad09996a9556cab919352662ad14c4a1115b3a7a668b2cf4cd0cd4b6824f9629aaca21d38509a258a7a66c8c8fd8c632cc762468ba66b92cccd374a12528b942b15188fd6d5727b6309b5853daba8d3354e162475726b8159457ca6b2c7)))))
(br 176
(k 7 14 0xc9b0abbab65d5ed6524ea7a670d4249ac3c69caee450d53e665056596a1e58d9d56e4f1526ab2985456e229ebdaa7413855f595353f9416168aadc7c8aaaa93aa2a2a7ab4a768fc5c384dd1ae5da9484a2e8aaf494e454643d094351517294e45675f915ac9174a67a564b947d154259b4d)
(br 181
(k 7 15 0x9ea82a2a1b2754d4f4ed0f4b42f47b2957756e4e87a9f0b0995c4e11c327a0a76a4a622776760d0b2fe5b2328a9da471714196a629b86399a5fd053784859d05315464f1f2469da629492b45ccd87a8a334bdd9cd32fd0f96a7a4f53b47cb3cb62b4d)
(br 186
(br 171 (k 7 15 0x4d4aaddd8556c2bab2d05274cc6bcd613234c45753599a62505274cd3184c7c98c3453553998a4ccd4fa094135e7a989412f55943565938accd49aabb4949ca4af2b3aaaa7d064615ec32f4d79bc549aab29ea6284a1b4517356e4ea7aa70f26293a6a9e93587a8b17) (k 6 10 0x8fca55942d0d252505454c63e86ccca2a6e9aa7a98a1a4ce53092664b8b2b1cbf336568bc3c9ba3e624ad5766715))
(br 191
(br 166 (k 6 13 0x11748d1512e6989ba932d42c85a6f2947d2312e5dcad47830e196a8a8ab125ca9284b3494a169193b516128ad6434cc756945689174a57e4b65767) (k 7 15 0xa7e2485212ad264a9a2e43d17c88852b776bf127a0a76a8a5aa4a8a2b776cd19d54549624ad264a5b89314b5c2b2a8a35d73292ad9aeb12aaada92bf9ae0c1ae9dc5509515a25155a34d7f6729248e629ba8b59))
(br 196 (br 171 (k 7 15 0xbf9aa4e99a77234c45366693c349989ecd565505714ecbd93c2c998b2c36472d2829e89ae45a743666a984cd056553583565494b535918c535e77151592fe4f0f282a7a6a322d3344c55f99a4b5334252717eadcd7064b54f4254949c93cd6cf1f2621776756d6d555274f53b4c62a4c61f17) (k 6 12 0x8fa67414f50d4c5294ad170bf95a5266c3c99a82c0aca4ce768ba6a4d63f15069a671f43d15518b3b2299c7d154a97e5259b2d)) (br 201 (br 166 (k 6 11 0x1dc9da6cb29874f4ac99a4684a2b5926a8aa6e23f294de8a4de5a95d9cb4b7234ef28492b5dcc3acacebf2468ba1e45e8a2ca2a45572ac9334550f84b344ac9987a2a84a533d) (k 7 14 0x1675cb3259ed284d04bd26284b8484cd42ce2a8bd649aab225aa897b7159484cd5592e93556459b84bd24e74b3a7ace8b227b41548a9cc983335674f61238567506f2711674f595a0acabe93150545ac85cd65b9665092a66a565092a51a424b9528d3314d1294bb7097aad1354352d455622ab4151535b3a7a4cd23456b299)) (br 206 (k 6 11 0x1315256371262a2a7b65162a49095257e4272242549b3a7b35117699766bb8487a2f592d29493b58d734ac95a468aaff06253094b515b3933426b2455094a67a4f549565092e59b4d) (br 166 (k 7 15 0x18b5d214639a6972ec4faca61c544ce3e8aa1a87a7695a4626b1522ba95a529c890f22b33d6afc9890f94a469993343d3b8493b8ad64ab976b78bb515374d5298488fa776f2ee5a48d2d45d3b4de2b672463865a1e4d18aa92455672f572ac9494ed3742c9bc7d0f84b345661e8a932a4a1243e533d) (k 7 14 0x2c42f63e87a2a84afca09c25eb348aaf296ad2a4d9ca4cf498aa29e8656e68723f5f4ecb4c5e825e9414c549708d13069ed25992e5099a859c5517aca149688acd4e12c70628286c9d451666ecb515b39174d4e19e86ec9d3348d15aca646396545484d053559d6228a70d9d2a23e9da1a87a2ed33157e295094554566931516b256d154cd315a5174b67aad)))))))))))
(br 86
(br 161
(br 109 (k 7 12 0x1354ec4cd365a55d2d99c4c4b54589a669d97a9fca44bcac4fe6aa0a7255e76575694e54d5066e4ee6264c5ea2ccd99c54bd94531d2b4a6c651696ab9319c863924a13367f170a6cb5398985eb1c8b2bc97948a723caf25e570b) (br 97 (br 102 (k 4 7 0x2bd2d282bc8f284d355925ab1) (k 7 15 0x22ed331c9892d49e462f62a24cbd449ba1fd272bf7e490b494b2d4e55789a5655cbd8ba162f55784884dbd57919174364f67246ab8898f74d435232965a5957355d2d42e8a93df42649396aae44ca357869226532ad7b0f)) (br 87 (k 5 6 0x19ae111789946b8af494a2e28c7b528a348d0b5e84f1ed32c7) (br 85 (k 5 8 0x26466ac458a536513d99906628a14ccb485a2651962bd24e1767a3589b4a9658994642d7ad9) (k 7 14 0x2c4992848d314adae2bd33444ca35c57a2c4a3628dd5aa7c43ca344d715e9a25a99a8f1334c52d4a5627f04ce5b4d22691a4e84dc46c9431719b5f52896a965225c255b250a7d3210f5ce2e94a14314838babe4ca8422e52bca564ccb56244ca320d532c42c66a98a529ee744d87142d46691314a62691a1293dc454d164199f4bd6d7ac70a5429b25c57aa7)))))
(br 171
(br 166 (br 112 (k 5 11 0x2732d4f53116996a8a506729ac7c96a669ec2d094350f2ce89946669533157f23) (k 7 15 0x915f98a8d10f699368598a4e422673314b5154250f468819ab0c4b58e6297231c44c92af13557d9d0f61a64123b6abe9b59c8fc2c8bcd58e42d9a31d7259ccd43d8652ca34f51330ccd5d97ea52669fa129e8a18a852dc5315a65abd)) (k 7 13 0x34ca336cc72fe2e34cbf9d8c7334bf3750eb118e2e5b69926a3197d59d32c322a49d0b234bf36eca5b52d5f4dd9aa945759a5f94b4f48fafc9b28c439465f94ab92bdb225a99c4d1f4251769899c7db6e1))
(br 176
(br 156 (k 6 12 0x115224619b68d16940ca44b4af639866e99a688896ca944b49fd9e6acaafaa08d9aca769922a56d69454cd8f8a53365a9dac4698494b4a9669b22957e335b6e1) (k 7 14 0xa325c89a3e8ba2abd2cc5eae4cd12d1471f6c9a266aec1599aabe8d6c8b921286b65c2364796299abf11a4f9322530945448cb57a17ab2ca51f0b95a49989a1ea2cb5c2d3057a126ca3f0b216a9cd44b972849b29b5292d4a53e216d955896b6489c7c245b65290eaf4c91f45d154257ac714b9ba564ae16668cd8aa8a296af8790f45612c3))
(br 181
(br 166 (br 93 (k 4 8 0x1394b50d48d09454b1a2a96a96b3c7caf9a717) (br 105 (k 6 15 0x2972d9ba8e59d4f9fca453e5a5a55d335459baa69fa829dc3c5ec250d33b1525286a13312524c97b17) (k 6 15 0x51aa6bd2cccd31423e57942a52048fa52db0f659a64bd8585ca94992f6da2f58a246a52acbdafb1c47e9625a5ec2c9b6392d87b0c8798ebf))) (k 5 8 0x49d0b1a6b113255abe9dd044ed324ed635910bb2b0249d2342e5a8fa772917e599a26d9a6e1))
(br 186
(br 156 (k 7 12 0x38436d32529c2af06da2aa130cd15291756d3149d0b709354ad2949d2358d9431cb93454a2ed322cd235888f619452d6161334567c69da5331fcde295471f07b6397647d0b1772370869284d10a2b936d4ad9) (k 7 15 0x8faca5cb0cab0b48a2d91b2790f284a858e31cab5c99a116be8a2d9284cd5d9865fa941a5856e6e6c08c52ed424ce3e0f633b0ac72bcd134c52aec8f6ca644fe6a84a62246521a662a862abd0655a56550652989455bd4b58d338fa46e1))
(br 191
(br 166 (k 7 14 0x10f22abd4e44d5b2af9c2565291e58abf0bf6dae470a16cd19ab3344349424c8f252d596c97e68884b84c566aec62a1e4e99a57976c317e226bd30c3719c99a7e6e47e8e4550d4ba2ed3156949866d91f364af1b6a14c91345d1f4c489cb5094557a6b479644471543356795ab686a270b22e8fa9e5196989a6d4ac7) (k 6 13 0x91b8451a9470afcb514a4fae47094a58b3455b44dd0b37093258b4c45d7e66b6c5595b26d0b49d4a5f5295653249cd342d62c723e499292655ec3))
(br 196
(br 156 (k 7 14 0x1767f2ca5790b8fb1c2958e709a6469765fb6470ad533052b64bf33576698d94cccd6d8992164da944da16ab6392d595862fccd374d336c52956c730f7667099b84992c5a617ea5204ab264b13358e2c6a9b1ccd4cdb631d692d4cd619ec5f99a6e9a66d8b561a3c5a8d321d66559b22aca55f90b18cd326d8e5d88f9b67724c95abd86a3) (br 81 (k 5 9 0x14a70ae57956470a2491a162bd2d87a7e99ca45e94a70b648fa6309) (br 71 (k 5 12 0x4baf4b31c2bf0bd2e4bfa38cec392ed3344bb17687b0ccd) (br 61 (k 5 10 0x266bf1c2d309b528db5654b4f44f25532c719ac318a6e99a599a225d176998e43d8793) (k 7 14 0xc53348b2cc932acc32fc5593e315064d9163fb1c4f936458ff870c526c7f6397e8718e87a5c8aa7f1712e618c35394b43d3fb38af2f4d95951f63a2e314cd14a4c93e5eb1cd319a5c93e46b6c89a46bf25a91a2a84b0f4e21eafa7eebb6ec72de89a7ea725c89a5a6cb037745c639a62e4cd6d9235f8cd61e9f9e25b6921f4b24715424639b73f4cf7667)))))
(br 201
(br 166 (br 71 (k 5 7 0x2f4b317abb334578fe5d99ac311aaf986669c2bf0473366e4dccec392ed3) (br 81 (k 5 10 0xbd314cd2acb312e8bafc52b1c63aeca72168f94fb1a4647e6ec3) (br 61 (k 6 13 0x134796c98abf2e4dd334b3344335c245c976db4c4c826db23499a429e4972fd4a55b1c36d5e3f98e8799ac3) (br 31 (k 5 10 0x364bd314cd1565eb1c45afcd32a659e16db18ec30ee22c9b14a7f638bf438d34ba6e53) (br 21 (k 6 12 0xaf45c2ad0e279b68999ac713ed30813853ea094abf2ec3fb0c669133358e4f95e3355344db644d235f89f6998667) (br 11 (k 6 11 0x13e2bd362acee3fb1c931a65d9263fc5c578fe8709f69a5c6190f371135590619ae1294bd5d8c52e4cd6d862a7cbd698d35f92d54d3748d8667) (k 7 14 0xa5b0c599564f88b4d91f2bd062acc33b8fec713e4d9163fe1c47cbb6998a30ca53fc5c6289b1fd8e2957e8718e4f9565995e5f8bd265a6971561a6776190f371b26694a5e8bb20cab10b43af58e2f4c52e4cd6d89f2f5a63848d3145eb4d7e26eaf2f491cb58667))))))) (k 7 12 0x8d26d0b49c6391e51ac4b69528592d69abe93d049da7ea5abea993f42430edaa9ac6a0c569e47d1549c93a97796455dadcd4469b6618d94ed3224f654ed63591b65d986b28899b7452babed0485d2e3e96a77292168f92d668cd5f9666893f4c493acda645d1f42db6e1))
(br 81
(br 206 (k 6 13 0xd342c6995285ca4a51868fa573521684a46e10d33157a52956708db468d331cf6314e1b28d32bcbd2e4dd36cc73153e2e45eb1cb31c25eb4cbb858a514a511748d10bb399a812f5874d) (br 211 (k 6 11 0x1415f5591b685ca485a946ea5691cd46db846c97e57966669ba2f4ab26cc56390b24c9f33489b85a642c9f235b623e5e95f0b139948ba4697ad317b6d315874d) (k 7 13 0x61a345598646ca431e524395613ed39dac43766a85a945f95e599a66db844a68e9aa7e58e824d541a794138535a2ec434d865598a2acc35b434cdb949c47f26c559bb35408b3374ab1125598a4895ebf2123c922c32ed1a12329565090d248afad91864fa16b92857a0d96397a66966335865dc2c9b139b3ae2b6cd54a2fd79564cd36442e5ad336dc34d)))
(br 71 (br 206 (k 6 10 0x1231b22c6ca5f77e491a68b28458b344557a226bd698d3598e134d7e688d33457634c7f2ed0f6199b4d) (k 7 13 0xbec7cd94b457a2c5da8458ab2cd14b60e3e968bf458bf1a6d92272d878bf2ed4266d348fa5a2ed164acd94b61e2ed4266f144cd7a25da6599a2384d35f97634d0f618d36683857654b34dd36c93b4c69a4e66b0e73bb28e384b16fc99248d92bd162ed42668c308d5e96661b6c69afc69b369bb119a6e9b649ccd699273358634cb334469afcbb17d698fe5da1ec33369ba7)) (br 211 (br 41 (k 6 11 0x4fb1c85b6c87afcc32ce699135f8b34cdb661ce4699b65f9861324f97ac734c2953e8591adb0d38fa1a87a2691afcada46c3a685fa7c2fcd39cd945dc2c5794d48e5a5eb0f3a67) (br 31 (k 6 9 0x8d5050b30c6299a2f58e5f9a619b0b6d896df56743ccd61d346990b6d8cd618b3b1c93afcd330e727b) (br 21 (k 6 9 0x6da350b5049f30c2d57e48d33639867b069c3d7e294996391f618cd22666b1c66b0689b6c91afc6d97a1e53e66b4c5789a5eb0ccf4d) (br 11 (k 6 9 0xb3afa66b1c63a1ebf30c89906698c72e4cd6d90b5048d5d93b4ad8344d235f9673350f6199c639a66d97e61866962d316abf19ac730cf739) (k 7 12 0x34c23f0b5b53526d4a4cb1ca58d387afca5a1ec30cd2c5a6558b55f86c95e8b1a7673358e49ccd61ce46698e699b65f92d61870b4452b342bd4a21d324f86b5eb1c5eb4c3d8d3314cd8593e46b6c1a74b60e3e9da5689a46bf25a4b6fa4b6ce2be1e66b0e9a67))))) (k 7 12 0x17ee117e8d264b32944cd7e5c98a66b6cab1b626d4a47d32c721e66b0c23493264b16995647d673358e4cdb649ccd61ce4699336d9673358e49ccd6187093e52afcab09b5291f4cb1c52eceb7a1e66b0e9b9d))))))))))))
(br 156
(br 71
(k 7 15 0x117589725a99ad72ccaf1c25593ebf1765797ed9374136a56c9ba2059ac319a589666b91747caf55d86db1864f9c2d31a25796613ebb6c9ba2a32752cbb25c7517d8616ac3385a634c8b284ab2e5b699)
(br 66
(br 81 (k 7 15 0xcd172549ba4fb4c0892790245b4d725594eb10b12247727da6b316153d72d7015c974dae4dd2bcd7528a54c894b4d351295994253c2d624f956c70e12c4ab6b98e4faec35ccd529564b52b4a523425c2bf) (k 6 15 0x4f95257b44a5284b929cab2cc5ca1a4365a8bb5cdd36c4b5725389d535295054a42d564f93558b1c6b9b6699a2d9))
(br 61
(br 76 (br 107 (k 3 3 0x45c63c8d29) (k 6 15 0x2bc970951e4872bd4a564af5a962c72849695eb90fe1e58ed109526d866896ad938427d665a9721dc970faaf618b370b4c4d9c25295212ea727ca92bdb2699425990d27572db)) (k 6 10 0x27c34ac458ad466ae4d92ac5c8b166b5c45d097093e55afc35d6252a6a334a5a68af94956c30893654a6e8d335d72668d72ad62c7))
(br 56
(k 7 15 0x2ed8127e91cb496c7d3b18e6e9b26b89b44d4b619b73516661967589b6bad042bd86538a12957659d345395e5a966699b6e12161af174ed62162d32cc58b1cbb30cbfa08a72bca9364db374b32d4bf30e6a1363766a85a94539765fb6452b34a1a68c32cca736cd714a58b1cbb2fe5245c9acb5294ad2342469c2dc2a3)
(br 51
(k 7 14 0x2846193e6dd042a5864f9b7351864693a5a9bb291865a95e26ad72549b5d99a638cd5fa16a52128599a579b66997ee10a12a4b5294e12528bb5d765c9ba4a54115e51a7c8593ea0aad8e374b52a497384b9698a9a16c734ca96d9271ba8aa82a6cb4899b6d911229497539a2af25693d258699)
(br 46
(k 7 15 0x4b4d94eca296a47c695258e2d5b24b53b364577f16a384b56c8c749e3ea4a776b1b26d89717c4b9dd865053536cb1564d9639236bd5c699865a973430632a4e16b8b16686bae4dd5586da62b927da634ca72ad6a1b2992948d2c44b93eb926c8bb5c8fa2eb7a9d8609f8fb4d6614ed916294a6a70936d72cccd5d847d724a94f0b34c529ba9b6385acd5292aca511aa0b857ea3)
(br 41 (br 81 (k 7 14 0x3f8c670b5ccd2acaf162a69c2262b1264e15c93ed3098ac499385a655ad424c776b92a5c87f4d95ec304bac49927ce169acc6192945d336b93ebb142598a1254b3858c327c599ae32ac5a612ea54db1c5594a4b5292cd23425c2bf) (br 109 (k 3 6 0x15e58b1cd330cb3) (k 6 15 0x2bd4b25c1369521d4a4e9595a962c70b19695eb918ed1384578d65a90ed90952c58e70986255b2bb1665a86b25d6204f1ad5e41962dd0d957d351525c9b2e58670b4c89a16848c74ce468ba52d7))) (br 81 (br 97 (k 6 9 0x45d2342c91932559bb4122a98d648fa462adbb3508d255b21029b2fd4a4d486a0449a65722059b4d14385a463763e4995f29) (br 99 (k 5 10 0x16517e9f09597d724a96653c2c2e4d719562d302e5163e96cdd1e4a0afd4a295329b) (br 109 (k 4 8 0x43ae4d921ad70b120682aca9a529c2cd) (k 7 15 0xa514a4c95670ae44d9325cac4969423bad42c5ae4a94e5cb3409a3e91aa527d762ed56538bb5ab64dd2ccaf2525293645d2d4a52b48d09708e166afc0d24eaccacb346ea62b55893329b2d4a494a670b425c2d3)))) (k 7 15 0xd336cc329c69b5c85962c70bb619ae6d94142d272c5295658e42517455a635d2734c9396294ab2c7018d927aa5a269396294ab2c317259b6cd71668ab4c2f6b1356394d4f4b156458a97356190b50535528c32e4b36d8db709134250d6b8dd294d931cdb0fe57b0c89a129aa46d715d5c8aa46aba96939592c44a8f34125b29639236b89aab294b1cb96d9174f52d4a52756d09455a743)))))))))
(br 109 (br 133 (k 5 8 0x28a99ade384bd9fcac638ee5389e54a6e4dd2f29) (br 132 (k 4 7 0x15e9dca45054d2f6669da6315) (k 6 15 0x605799aacab5ab213f2d9d8a751e6e2c4a6d05592f666566631551499cad2918a0d7538ff35555515153d4c453cde7e5042e913354f53b4c62b17))) (br 105 (k 6 13 0x4a486a26b8a764fd099493f8bac44b91761a3445d629322a6e91543d0945d2961a645a90d2653543d1744d1562a7c45d7266b8484a664fd314f62e94929426e2bd) (br 107 (k 6 14 0x141b399a9e86698662d353b4f6272d4c455acaacb06a6a771514b142a6c3e6aa2a829ea7698c5c96a928ba772925287c242e4b53367e4fc772249bbd8aec198f23) (k 7 15 0x17a4eadea72e443e9ab4855e2e89cd5378aa46c5137a5844cb5314ae1e4dec6abb7491b342bcd95c9ba1234cb64b93358630c4a52b48c638589922c9120cb94f986531364186b48c9d5091548d8a690dd96a6294a1242647715e86192e3ca6c9506f42a2a4bae54a42c48d152991534ae2c509762a0c89095b14b6b1a164eae4b8906a758848e16a1254831329497a58b1556c7))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, true), (111, false), (141, false), (131, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, false), (130, false), (128, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1.main
