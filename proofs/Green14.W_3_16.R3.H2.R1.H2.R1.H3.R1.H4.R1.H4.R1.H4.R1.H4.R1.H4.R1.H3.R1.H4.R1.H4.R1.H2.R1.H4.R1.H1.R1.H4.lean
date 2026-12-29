import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4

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
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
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
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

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
    ClosedState 115 238 (0x810060000000000000000000000000000, 0x8aa0008780000000000000000000000000000) ∧
    ClosedState 115 238 (0x90060000000000000000000000000000, 0xaa0808780000000000000000000000000000) ∧
    ClosedState 115 238 (0x30060000000000000000000000000000, 0xaa0888780000000000000000000000000000) ∧
    ClosedState 115 238 (0x10060000000000000000000000000000, 0xaa08a8780000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 142
(br 159
(br 157 (k 7 14 0x4c4d71b16e8db2552f59e321b73135d678293135e96670db59d2f6e85aa4adb255674be32af8a8a8f3137437ea29ac6451e6260a72b4c96964c60a7d2922a2c54d5ba1bea3cc4dd182c0c94b39af49a584c56a539bf51525252b735514d6aeab3de6324655182a4c5754f2975f3f6626e8adad4df5e6332d) (br 169 (k 8 15 0x55b0697cc4bac942c4c64f5834bd326d8c55592550d4f3fcdbb9b7453cffb9b24a7af2b6869ac42bcbd36562dd5c4c192da4bdab662cd755a5e2dc9b65d7c849be1befd4e6623166bda4aeb529ccc64b4b15916e6fcf6d6a58a1add5dad959658ff3d8a109cc849537e9e51b2c378955babd56156972dcc76dcdc2ad474bcdb989374bcdb6e94f264df5467b050ab414bd5a8bcae33d4c89b2bd4e265ae5c64b19) (br 129 (k 7 19 0x264bd0cb0d31f9325eadc975f0cb2ec9b35ebe631bda70b75d8d7b30632f56e7b13d5d6bf8f25b832d684898d2d7325d3e378f747098d2ca5d6e8ec5a4c4a9624d8952c4316965892aafb58a35baac53d63b889d55a9a25cd729ca689b55a7f061cca6d8c9bd388ca5b7160cc95371e58c5b35d735368edb0a5abe929895f9e8c523c7d605492c7314f64b2f) (br 161 (k 8 18 0x1475b1374b03e2392ebb1be69b6e4fa9ecfb166b85f26cd7af89b35c53f566f9766bdaf6653f4e2e74f62cd712d2f7164d9af5fc1aac93176a58d73189b558b7af29ed8cab12e63a6cb9e2c96ae6a5d3cd7b58bb1ae4daac5bd795ed7da79366bb176bdf8b7aa29edad5bd994b2ac5db16558c74ddad4fd384da9e6b896ad9095d8f76bc7adc6296b52dba57509a4851e0c6ed9c98d2f56156b15d5672934bb798bcbaa20f655ac5675d559bcab652e7aff2621266c97c9b58c639776b3fd6a146c931cb72ed4e1ae60a5cc72ee9e27aa4d2e12db28a4c54965d5b5a83fed749a88bb538ff1ff8365d5b546ba62d9f14b5af3f83c3a7b2f) (br 165 (k 8 18 0x6b95cb2965526deaca5ab72ca96ade2091e19c4b37c22afaaf559bc579655bcdd23c4f5b8af37a4ca8a7a9f2d637896e2c3ea5b9f3198b17ad726d575f33e2deb2a92aca5ab7b584b55ecfa9f6b55e9c9898a6b9595252d5bebe49e0c3ea5aac8c12f52d5949b0ec4b9be6b96ca6b2d26364c134c966052d594ae425254c4c6304de263254256f47159575356295b4ddba2d54f37e62426922126fd95499ebfc17265cc4dd5a8b5376b6a49494c95d534606daaecc54992cbc163b5a8e7fa5cbb2d697b1cb75a9052ad833fcbba793d5261260cab5364adb) (br 181 (k 7 14 0x24a84e4c5785781156afa6f6f20b5d10aae95e431069babeb99ccc38db9babec716e7f93614e92a155d5595d65b4c29da66ea3246505338ff2acdbb78a7aca5abb0dfaca5a3eb1abc94d2f505484ae9f5592cabccb56e5252d27e8e0ee53b4c971a64badd262dc9ba5a6b25abb7f96d20b31978752fa8ce0d4d41429cea82cddb763) (k 8 19 0x57d8f27d474bca3a5e49b2c27cbbcf936e39ae35d562436916269d7cc0af3377f8ff24f1eae869956b529d5f4965e2135f4168f5b31e97a8e5c496d35054dec6db1056d9372ed5f2baafa4b2f2be82d1cdbade4c5e4cbaf882adcf6499fe979b60d984a4abcd7c4968e7fb4c4f5254b6be6de1eb78b2be18a6fd7d76979fe0eb19535054ddb65652d1a655976ff5749c9767fa4aaecbc464ea31a0a5d8d755a6edb12569d1eb78315b7f9833d905318ff37890bfd05558b7a0aaca5b5b63d6e1f55931e7fd6db620a7b4b4d33fd832135b36e8f7b28ec7abe979266594d415b630e84b75252128cabaa11a657b14a3abf7935eb773)))))))
(br 157
(br 129 (k 7 15 0x26cc54d55125f5f25e418bb4b935559754bebe4bc6fd7f3657c8d54543c3b742558a5c94a6097a26b253159250967315ba12fb0a9298897cde0cb0a63475ad2c2aca3146a8956df25ea7649876d89f2bd8a2e4af294bd6b862a4d5f2acdb60bec2da9aae37f61d6551d3da58b2d2eea18aa3a7ab2d2ed21b6a119e7124511a2867cf47dd2cdba8c642e6ce59d2a2e5622e2a89f71953d31a58cf6da5f2d) (br 111 (k 7 13 0x4dd193f52d28aa8aba849fb752727ea8a96ac43768aae8dd9c9fa96a6251633672c26e860d156d4b632988fb35f0629b2d5171a464fd4d6ca3f5094b6a34b09cb24d74495152c295964893afd3e92a8c9bb0515f52cfba8962414dd545434668b3d) (br 165 (k 7 15 0x1fa3ca7cd71362d52d7e8f2cf4bc27f3e67a9e19efd4b4fbc188cbf52da8a7ac71ae6598e1fa3c94a7d2cebfa4c7ee152d1fac6aca9ed3d3e1fa31b153135cfb18a7d98f4f2f8526a29ed3cde13e559f59b4b6be9726a52a8ea89192345eb1535a29354665a31612af25e26509c292fcda5abb) (k 8 19 0x29491c24c2d7d2d12d4fe3c96d3c53a5aaf19e5792e2332d25eae92f4525f39399811e4fd214974e54620ad6d157560d512bb2d425a52be91ce53dbd89ed7c7f1b74f4bd76465372bad29772d2bb0929eafa5f39e187ea7d2d30e9ed3c4def77f26e9eb3c9ca8a9ecbf6e30f191675d46ec152fc0aba5dd146d96282a5f2d176aec275607325ca35ef02ae97745176aec24c092ea79f6aecb47e8ca98ac26ea4a62ce73ec720aa8a129692d4250a3092d18509c0896b3d5f4be72272c72739f27a978ee4f90f5f25acf39882a5b5d25a84e04afa0a96ce4fe0f37f13ec763c9ed7d2e1f64babb2d5147dce55e1fa84a7caf9fd2f2bf2d2bd7763))))
(br 145
(br 111 (k 7 14 0x60898d1d6f54c84d3d0e3592d3f4f35918e5a8c79c895495fa84949a2ac4588ca3892228eb7ce438cb6628c9bb052865454351e624a896d0c55cd5474e4a1cddbb211432e6924b488dbd47989496e94992a334b28650d193068a51543a89496ae96262cb596433d) (br 105 (k 7 18 0x10525e9ad448882c58e43a2c9b5ed5b398829cf0227a99495814b94f494b55d905aed1465aca2938127aa4dc511a2d2c2973d4c8972ed4ba78dd5ac84254b148686525259a945575219bc24a494984aba15e62ac4accc64b392b6375315be9e4c4fa5bd7bbc9494e56a4c6bb2d) (br 99 (k 8 19 0xaf4e52f15f53eb6b78f62beb7a6c4bb596f2bdf66d9cc4314a27ce62ef5f2fa9e53c6327d366baec5be5e5c5056da2c96a1290a7a57e721b66727b9b136a7aeedfc309ba7f1e2ee9e60e5e1b67d9cca7aec8bb7edc36d2fa2aa21b76f604bb908dd4c54935e5a484db84eac97abe484854e4974595d25f5657450d2f57f03454e4e63f5095d95d2d525176399fc4f23c4b9762ecf65b9b65f53cafb7e7ca9a6e42545a793daf8b157a5e2ecfb36edf930e64d95e4b511524b33269e484fd4e532314dd525195a92d516ba92d2ca58e6bca6eb39ae25b054f4526b25170ad5a5ab1af86f62d5f1fc5c91e5f26ede20b45545094b71e2c55f7b) (br 165 (k 8 19 0x1b26291e611b25a956658f448a14439aecf8632ce9e196b93142aca64ca1cd74f8c535d1e3649132d5e315fe9704f9b6cba79366b9fe1c4b521321274b3578ac5c9ae6591926c275ed5318cb3578dcb791e7f8b296a6cb14d732d5e4318a4f94f23c9f20db66b94f27d963149b32d5e4f05f2cc63a787e8c659d3d7f378c9314d7479fe32cc12a2d92ccd711ec55796c6b996304cb5799caf93e6b9fe3155e730b33168a989fa32d322daa4d0d354961223cff5aaec21d7655972609b64c59627298c445ed958a365668b) (k 7 16 0x4e5191565eb14c1136d928e579feb3ad6d79854b6be35e864e4559324e57ac5156c12129296a96b249e912989ba92b642e6125ab6ede27aa7a876fd594517a4b90957d1d8f5cd675ac7ea8ac2d7d4325ea18c1364dba294f3ecb5a8aba496727e8dd3652584dbf3e63d832bc3fa5b5f50c2f51163d8a6092d649b26ddbf262bf39495454c53d1366b8ff432cec79b76fc3996bb)))))
(br 151
(br 129 (br 158 (k 4 5 0x14f14edd49492d7c6297a3168afb) (br 163 (k 4 6 0x4b5435243999f43bec7d9b74f1f62bd7b6b) (br 168 (k 5 8 0x15d1963252a5cd24575736114e34df6dd17257b14b599229ac936df731) (br 198 (k 6 12 0x1110fda5cc4a59fb4929335067a5aa78153575064c9549a5aa6a6da4a5abea6d8ca7a9b2d1b629298c9457bec4c55ebbdae96a69b3a994bb1a5a5854959e8b6f) (k 8 17 0xfeb1a97830b5aea969ca8ad316a64b3cdb1a67e83f0a45290e552d67d9ac81b785cd2d3998ac4a5abaa9a8a2f55e0af5aad27ed2d4f537065cb1492ada628c9989bad929eb38d9a49255b4ae9826cd2567b785a9f62d4fb5ad492e6df4b98f245ae96ba86cd2ed2262a4d2eba9695d1cca5a5b8b292b3a62af2ba87b7efca5b32c994b57f02ba8fd4d4fb57eba52d5fb1a5a54ca4adabaa6aacac34b58ca59f7452232db7ed4b48d96994d6292d7e87d4b6be58c732dc55b3ca5a9298ace315b37dabc87b7eac4956b3ed61a5acea4967a282d4fb98ad2575a33ee6a34ec34b4e42d6969ca6a7ed24b6a6b4f0d34d4fda4cb707a11f618ac5c95875ac499b6fba595f3eeba9682d4fb98ac34b4b53959cc5d4f0797))))) (br 165 (br 163 (k 5 6 0x2f49960cb6972b0d742d5a66e9fb2528a5ea5afb) (k 8 19 0x5658a9a9ba5b62296ac2a4d3c62a22b0d7434d26319b6fb49460543446c29aa9a2f549365fa18ab53ee72232b53ee5b8302b4fb460ad5e698d72bea63f52d33d8e2934f574fb496b7ab1394b69eae9f69282bc5669ad462a6b4f3ed25c1e84ae86336df6928a9966d31254faef07971319a89abeeb6525252925e9b3837e94f5ae5aa2e3432f56888a4ad4fb9c857687497e8fd16a7d973493747dc665b512e62338123ca55797a6ca5aa48c72ec8ca2c7d4c4a4a5ab5b58b72bcbd514a2d252d7d86cbf64b6f)) (k 8 17 0xa294d51539629bafb145486a65bd430e74528b39485f629f53558ae9f739053ae5194596fc7cb46ec86b66589c9fa90d6d835cd43272a2a4265d4f560fb16743a4a326ecb52128745cfb4c315f6c1aa656d8350cb32b6929975369a8c16e31956fb49583b787ddbed62be7ddbe86bb139486b6a28af9af6b62cbb56d252b66dabf53b7b1c315f61739ca8afb32da63f52db5a8650d760e6a7b069ed0d8f8720aa89312b66d9774f0bba7ad59557672375052bea1cf4b0d468a61c699776b53e4229e5356add4665b63)))
(br 155
(br 165 (k 8 17 0xcf28e9ec245798f6b53c525855b5194953d678b5574dfa38b751c9f2bed6a98976dacc6fa4a5c9654667a2f67ed853516b194f543af2d6a99566d86360cab36d6b4f8bb95f0961cb55759e2dcdb28abddacfda79835955b2125aabd3d7fb14b587f99eb549706a3cc49c9ba3fc6f5fd6f53d421bc8727d5e5157a26cb734d35a48c196bec33d9f58dbe6dd35156699be67e0dab7fab62dc5b98ebbb6d8333edf43) (br 111 (k 6 12 0x50c2e5314f6427e93d9cabb5319260909c18c190a7aff1a660993472429c9096498e65a7cb4aba5eccbb197b2f686cf) (br 99 (k 6 10 0x5ebed6b56d430a7beed65fcbfa9f6bb1a863eccb5ac96d6d43afadca1ab353163379835ac4dd0d634fb6cb1af66da86576b6cf) (br 105 (k 7 19 0x2a6a1ad6bd8aed4eb64853d65adcb5a8e7b03359896d1a86c78c6486a664ed64e545c395350d6b3d96b25ca3459434d93951425d39a9a8ea2c86f626c8b2deb6aebfc9caba3fccedba8615f21576a6ab08b27b5350d6f576f650cc1dcc58d5f47576b6cf) (k 6 12 0xcf21cab5acfb60d472feaf98713c7f56dfa1faadb3cff36c6e19e4faff8767c4dab67f3c865a7cdb3fd4a56cdbb783b89ea9adc4ca8e9f3fc26b02415facf5784250e9b36cfb32c7fabd2f63)))))
(br 165 (k 8 16 0x2c36d2dafb37c304915e90a5155e65939425b21e6232548456d458ca4b3515d3ee322cedf22cfb6eab72d1fe2dabd2c4c9206b932dbe5a881a5b6d2e5f6605115ce4b31232819031194c606bd7d898c0d21b58b1585212be12659b292cf45b5c56eb6ad4b0a50a223fd5fa48cf16f5f8c8df3ed091f65aa9ea129e7da12dd3366797159ebec59c8c199f2d909212e488b7488983492b6c1c666a3fd4f2e5491873eedaa49736f65c2e56aa79f783988b09630933703192829baadb667b43) (br 167 (k 8 15 0x28aaeaded32e6b4b7cbaace2860a524dd59d05969b64b6425a55f4167a928298d32d1965d9b77357e636325aaeb6e5e8d3b7b3e34ec64b4932f5befb06709f9367d5d6985b9fe67b4ec61629ea42cfac6d357d6cad9f66d967564db13669b747ea844f8fd589b6b996a8a60c75264cf5d55f9a8fd544d31b6fb988d35f53557cc8922afb767b0328a9a86ece531b9965263032f5f627b3927b45576be44539484909746b1e440d72db1ba952f29ca845cace90cc65a1b296b4e0b43) (br 169 (k 6 11 0x272a893d84a8a90b4c4155d5a51969e4c579697f96967d8c4f60ab4892deee67db7c3ee723ed199e8fb98c0caf86e98b394f531485a624d49272bd6f9592a33d4c467ce60743) (br 173 (k 6 13 0x63cdb2ac9f1a655b3c9ca6a96d7cff2be63d7f57cff13cbdedda625aae89ec78ae98ef6d3578aea125b34ccfafefb57d4315f7dabb391f68ccf60625ad1af6d340c92abd8f27cff5cc7fbeec747) (br 175 (k 7 12 0x272aeaa250a8a5eded6f1f6ae8bcd265a84a4a306b5cb4929f73998a8a1b3095167b630a137561464c19e8a8d25195d53d9a96b96c0c5968a848df3ec9ea8f036b4c1a0b4918f675767260d7559d59575454f66a1beae9f7399882adbeb597663d9c67c165b43) (k 8 18 0xff2dd6f1fe262ff2def6d32d6bdb7c9ca8a9692d515a79f0df4b93d4c5190b5cdcb6f61194c52dbd9ec8b2ec5750ecb6996f0bd43b7c6f17a25b83cfb2ed793d68f1e4b6febba7df61bf2d1be5a9f7314e509b992d515675d5312d28ccf4dbb5c0c81847ddc6992e63a076b5b87d92eb9dbdbf6bd9f2ed056d89ea065ddad5618f6b36d833f8bbc0c6db1d3e27b7726cd712e30527476f88b2ac2fb6c55922bd9b777116359cc6f98e9b35d9e3ed73162b39b72d7fd0c2066f24ed6bb87dddcc3dad3e6f977678b3cb5774f5fe1fe6fbed095742d56b3ecdf2d6ae9f689256922e6da3065ea22a199f7968d6b6e8af149acacebd8ccb5212d66f921649034e5457da0a306333d15e4f99e0e305465be27ed634cdb7dcc46e9f68cc968f63)))))))))))
(br 140
(br 107
(br 98 (k 6 11 0x4fd3b4bd2313bd4b2ab1a8b332ba515212f53da09234bdf62dcd32ae66b9302ac8973ed7391046a7d2333eae4fd2fc094130676819215ea2325) (br 92 (k 7 13 0x2f4fd28f2d216a996e27e638f69f2de5e9d93c4c85b09f2952e7b42cd39e8fb979742694a37c7da7e8ea987f0c655b7cbb9d8df2ee4627cab37d6f999332ee5e870a554c4f1fd0e9792f1fcaf498974f96e1f52d16e529b556a32629ea769187dcd53d4ed319f9415b4bd909fb0509f2958e29546142a31469f2dcab9f97613ea14949fa0e06db) (br 96 (k 8 17 0xdf96a829aa434754d434bd330fa3289dccd2f195b54192d4ed45389335acdf8093d4044d276a29c6925d4fc4b5214bd3380896d2d3340d3f9283aa7a9127b41a48accb5414f53548490cbd3fb69cc31b06a9a7650c92cedb650d214eca4ccd9e15e63cb53b85dec4064aa8880d64a562d779e93d604522949a12e37d6455244ca37c97a7e65b696d29579544e391106508fb37d3b50e5a51e422dd3b142cf99d949790eacb2a9d8795d492a933d36e8a4064323) (br 106 (k 6 15 0x19f24e9697abe22d216f8fe81a7c54aac1b6891c5524c92e4bd4a23c7b1c53a4daecaf1be3fa06578db1950525d76b305e9424cd2c611cd163fa065490557956cf14999933379333ea4a2edf6b7) (k 8 17 0x16f1fc85abc999333ed2240d32b72662655ec7266225f6458fd1b532bb099cb47dc0d110baaf5b89d48c558b36d96e651c46da257624ab32acaf67aa43893d2352d808af418579770115e8354a84808a0a464a9694191a621c5112b333296b6c8c29747596db310711953b253c9251945766696a6291d2f22141a5c9523c1851697332db3148ece565535053b16e406b3334c4a5c8caca6251ccf444ab99a479f165999fa96e45832669d96d98a4767439475b491aef91266558d24cc05414c4a19e8c72b292b169eaaa2eec69dccc99d2cc68a19ea032d0a12671a4e912fd9789dcfc226dac8cc5238287ea829293222cc7275251ed2c4ca4a852eca3a7ea1b7e42bd)))))
(br 152
(br 92 (k 7 14 0xdf2f4c5324d32ba9e98e2d5fb2f25ec193e51c9f37d234bd7a314eb212ac9794a57cbd1d53e4ed263ed6e1f4fd55a8c5e864a771a685652f6da5ad419e89eb54bd16acb31dfb0505dabe66538af48eba2f95367d8348d3b3f9f629d5d3ed234fabe6c4d54ec53996bd27cab57d236fa5e872ba9e8fb5765adb) (br 87 (k 7 16 0x2d49b2ac59912548e250b3c67b7c20d37484cf44889348b205b699f646a44e2538dbb3ad354af4bb0895eb1c539161c52f5494b28d2f2c882a5ea55096acb090a967d5a94a4dc5aa5ecb29d425e89714ea154b54ae9fa9e97a5488b2d542c5) (br 82 (k 7 18 0x29aeca325c8b29cc93545db6c919b6c71766392fbf17a5a96e6a9b663ebc0e64b91651b2cb52cc4594ebd354c931ede6f1b64dede7f28a354c9abaa2a59574ed4b5754396d7c2dccb356be2dcd5a3aa64987d98c5d9f675415b662d5632c82a9e773f1f624671b68db34d0613cdb21d4e8f0bd32d3b9f95d28efda5aa32f) (br 67 (k 6 11 0x29c7f1769f23c5bd67184a999a969db3d5f13b5db7c28cb72acb32257a10365a6ebd508bd29cb74e8bd2255291) (br 62 (k 6 12 0x38a22c931c851b6215926397a16f3f48c5497aa74d8d3354b731cbd268c72f4be324c72cce3a3314596227e882a74bd3f45ecb55d4dcdc4459234cc95856a6c448c45615e9ab6d) (br 57 (k 4 7 0xa12a430942b5089649424e875414a15aa44c5) (br 52 (k 6 9 0x156bd2cc9d28450aa47e8922ead44fd911bf674198a22cb537d962a4bd25aa2a6a6517a353166e0e26aaf4b50d55aa26da9b) (k 8 18 0xcf1bc8f09d67a4655b7d5f4bc828ea1969f31cdf5ed8c58ce217a5b96b6365e2c4e96a6598e32cc75ecec1769d648c9192b32ed5220c67a9c48912819bc8b5e8c9093828d63c94632cc931db68925a5e9956a4fd231166f8c25ab2c918df658ca710da5e95d306b2d0c9a2f70a4d55d1c4cb37509336448b2d58a9b06d4b5224686c4859eaca3a91227cab268b2915e86798e9129cc94e85ecdc242915eb2ca75088928436ccb7e88d248ba915a8891c437e6e65a84816a85ecdd8a4b0a123c5091e9f2ad7a3256644485548fd1756a1aab5324a914233d52bd31536551925486aa2446b24a95a83888226aa482a24595e8bd274a70ab5e94653a245e92e7e91246aa47e992b516a651564dccb5e965222d58a5f))))))))
(br 157
(br 92
(k 7 15 0x4c94aa0a5c83324264ab2f4a73067e2ac937e8ab5d87f52a8c25c83284fb6a9926598a4ea546287e9f4a16f94e2f4c9315f6a0857d1e668714e7da829a9412450199a7f050a325abb4f94e638de4b4fe31a80cb67edb0c72ee5a20b816dcbb9f8bb998fd416972f)
(br 82
(br 151 (k 4 6 0x1755b555266b5933539f72d1773d) (br 159 (k 4 7 0x14e7ddb4dd0a34056a4054f2d5044aa0b33) (k 7 19 0x31cdb48c184735d9465997a6396a31cfaa09f631c7340cbb5390352d33dfa7c14ebb2f4cb4febc6f0856395229d235d92e81e3c1525396b2d3f5965997629c2cb2ca36097a264a72f4b52edba2674b63abcabac6a58a329e5a4b6075f)))
(br 72 (k 6 12 0xab36ca728cc12d4b3166c7142cb0851fd8e81946bd25a2a54799b3c17497ad4a96797a0e2ada82bd274b56e899374b56594b2158eaf) (br 67 (k 6 12 0x36c81a975f63c5da7c2a4dd5d95660996df1becf046b54ab60897414a15997a2848d679ba264a1375964ccbd629f6af) (br 62 (k 7 15 0xc9314bd4cca331c4c97a91956499fc5998a5e9bc6297a2f58e9f0b5649666098e51b7c325be63a66cf0710f4b2aae99a7f4119e6298f3d09e5ee7c809bb671aa5ed64d633ca9374b53152a2f4a1304c5518a94cd4b97a0aaf) (br 57 (k 6 11 0x3248d354b331cbb126a1a9c5d98e53a7c5997660b7c53952cf0936a862a0471224a96787e9ba4ea7b414c89333d4eaf) (br 52 (k 5 11 0x1032ec59976c71765a8de7da5c6397665b7c63b3c2553d28d2f67955164a165976639416297aaf) (br 47 (k 6 13 0x6a956970feafa86a719663b7c63a66cf27cbb0dd32c5ea2422696aca0a9ede444f04d61af3a2a49517a89aa957504bd629f6af) (k 8 16 0xcf4f4db4145aa54af0ab235824e9ba6297a548fb504a750912297691fcc728c539befd1be53a833f13e918af5599f331be31cfd4f8a36781537591768195e37d4b28d032ec50912afac92c2248d17696ba975518c782a7a1329509e2ecf505168a90715d541579474b12a9ea0a51b7c55a5c5ec0c4faec4f8de6f99e194d8bb0d53155e638de112af67abf4b15f0316a5e982df1761925d145398e2ad5f3f860992973787f31d3e2eccb31cc16f87f31d336797528f3d18f0528c7da825397b590a7969ba5ee54224a9304a79697a6ee04238992a4d6304bd599f76d5789f1fc6f29c64982df33c449be5da062f7024084c9ac472ccfbb68c12f6b2af2590431d3e5d8fe379461fc6f4b8bb374c7324c16f8a9678b52ec234fd67956c131c264d6828bad5374c513262af55e55)))))))))
(br 87
(br 177 (k 6 12 0x6a93e7e976871aa75414629f6bd0a594690af59592a7a4867e10f0b51e5a51ca3dad53998bd3142f5054fd1ca3a1e6f45) (br 162 (k 8 18 0x8d18e9d19663d7454ea2b2a8e80cf4be8b531d3a9ec84a3a7f670c54eaba6ea5a2a73f48d3790a7a27b234b485a5b3f1bf334dd2a48ca9c2d37438df51aac9ba2290890aaed659d2152ea652d5b54d3785821edebfb0f5952d2191e54608888e2d08c5a0959b0983252c33318b372232da59472ad0b54cc15181bb4792a5b4b48d374fca3a6e4de46df0b7a3a46bb908a9ccd2d4fece37cbb12342cb7418de55b067abd27ea99f64d6969e8cb33b472ac5ba8f6b54e6632c52e1699b1e6e2af514d463922a10c79bc8647050a3415554f56751c5060a9edae662669528d754f6b6908a8ccd25486a6ab8b69ba575534464a90a7a2d52596a6747a585aeb29aa22cd9651679717e8f4b242bcd6e6e1ab0528d3d13d5083718d6662aab4b54e16cf) (k 6 13 0xfb27c5b9ba5d9be65982871d45b97665c145b982930a1b892d3f72a82b54254d5374c13e957629427daac208fb2cd222154b37ec2a0a02bd)))
(br 92 (br 177 (k 6 12 0x9fc854b50c37e8f374b4a9ccc1925eb7c9eaf75da38fb9f86dd756b504df9ba421fb4718a59cde4a5bc2f5be9fd1d6b10f5399859acf2d27aa12d6bd32e5f59) (br 182 (k 5 12 0x13f54d03105564739fa8e91a5f8b123c5aee4b4e681ebc4868b670fe4f9be97acc96a8e91a5efb) (br 187 (k 6 12 0x374bd18f5acde2f92f3f93e6fccd5f09f99ad653a4a6fbf437e6703246ab8d536ccb1b6c74f8de31f1e41491d745e954818fd472ae62a867d97ede48ebe10f2342c6ad1dbf45) (br 192 (k 7 12 0x2069f25ec737c37f1637d41a19255058a27f2d7d97c30721254db318db288a73aa0a73116929f6539be9b092aba5bd1e5a5066e52d6f97a1c42d234f96e3f9be2dc6f1fc5d96681a7cdf4d89b1fc6f37c6e2bb4317afb17ac52be5ee2d052f8a5a6491d7c65c14e6495354b55348ca5cdd0f45) (br 197 (k 6 10 0x4850315da3cb437e8e5596f37e46a9ccc9098d6d53d96cfc31e5a6597b2f286918c74ccb7e3d7f378972de7e4fd4b50d3342d234f890cfd332bf233f94748dbf45) (br 207 (k 7 14 0xdb12a519b690a646da42631b6511b6750fe4debe8724685aac509970524248af47da664ccfe29c318eac1a0a734f9232acbd6f83f1d4cb978fb16f3314b56e667dcbc50acedf438999bf4317ac51839697afb2fd64afaca4154b4ced6486462bf2d26cfd242dd2f437e862f5f62f58a5f25e99a1eb395) (k 8 14 0xa2abe6f2be9f246df4bca5a667d95740d3e3f8b9ccd4b9787ea84afa46fb6f89f1fd332672f24699b7f522669f1673ee8e99b7d2fd99234dd33266ae9fb2fcaa1c859b64cd8a3176613343b1447ca8afa5e877d903a197c1325edbcdec79035fd3e2f5599f9452adbe24cbd40d2d20a519b62f6b2a117a81b144b8fe4f9beb33ef8e4cc99a867f63c9f2a629eb33f2469fa5b5f2b255a16dfde8999bca197d8f27ca0ab33f26e91d7c85b7f524fc9f1bc4395685b7f6626e99d6490af46d2b2a9a46fd090d668662b772a9b))))))) (k 6 13 0xae9bb432be82d1ca3abeb5a0a6da973720a196db28d059acfcaecf4444b32f4c11ce963f9056387f5d9415fda7230bd4156e55b3e48cfe48efe9f93f3315643a8e3050b4457a1b651ad6bf2d))))))
(br 136
(br 144
(k 8 19 0x2969b962c518ac1b697aab2854d2a697a8ea6a66dd25ea3a672d0df42eaaa5a8e97a6696c8ca08aab3cb729f530adaad1cad8dfa9cd66e192a69a7254d56599818eb5dbd9327cdf9baaea7d554752d33918c5156ad156dd282aad34b695aa6cd687092da8482f4d52c5a655abe4a53d412da4ec258a508af21355b0d149a84b5a65ba6b3729c96a9a95aa9374beda28f4114134cc93e8aa9576d5151a4e97b3729f2f4cd8a26e2ed5696d544b8679165b97b4b5597697db55a25d9351c9bd6d4f26ea2a826490aa7adf5328264c2c5d90ab7cbc69cce4aff1564192e4bd3350da631646d7)
(br 150 (br 110 (k 6 13 0xa717a5d98e53a6c37ca74da1c7d14e31d369116e4da6a26c5095a58cd676af16252c9b1fd33216df2bd7a6d853a8caf6c897af4ab116a524a97ac5a626658a4ad35b852e164d8fedf4cd92ff) (br 152 (br 109 (k 5 12 0x18ea722c63a069b18e6a9625d9925f1a49d9cc649f46596e91976871926a976ff0b1a1a46d7) (br 88 (k 5 11 0x1554e56553428f255b6f6cc94256d645368a55a074b0ab53a9e63e0c6fa6767) (k 8 19 0x57cb72a455e46a7a0632e669b9339d8afb2d6db38b3af74753d0328f634df222158d59f068731219663dec679fed32df5aa1ada5c503ac899aba6fdc4ab40f22306679fed35b4679feb757d0e1be7f99ed357cc6add431287f99ea7dec6fa4b891bf6d50c37eda53ef6afa1c662e2e4a06558d92b782d2b2e9b0b343b06b59567f99ed357c679ff43209451bf71575032e2a2a06872788d306b59267f99ed357d432e8ab2ecad284bd2a4659665b98e649bea53fcf34b26e9d9474ed5fa5a86206a5d1cff50f224ed4737ca3a7733b389dc9481a9f06a3))) (k 8 13 0x7f9ae8b059a79f457ae2a719e608cf58992df0faa0a66538bc9128d25d5e2ecc136cab33dfe40c8b2ac7d4cdaead1fe6b9835969e1b6c89974fbc8af3fcd76f8af3fd4e35ebaa10d9b696ebd84495a58a3438aa45e4d9ac9625e58b5569631db69b9d86a982112af6cd64b110655cbcdba28bcd64acb0ac8ac469cbcab976a7a1697b6dfe0added8f645626c8bdb1eb1bcd64559a72f25edb6bc94659b263885d2d2f0b15ed42469564bd3d5e32cbd0a157b3c2357a4bb64db12f6592f29ca3609625997aa59d94b59cd92dcbd1465db6c28c7f508b36f95e41b3ca59254cd62d37f933254df31c99a4ab12cea314f998bb2bec663cbc28d825596e5d98e58b6daf01))) (br 145 (k 8 18 0x51d4f4ed31151a5a9e5ee6297d74a797198d9418b53e4aad9695c6aa50a92af294b7a66aecc6964c49ddb45d5f444a6262942bd275620d39298a50a92af141b7cc4d7978d491325285431423292a92d242f64a54e8355ac8ab98ed76dd14a09be99a765256d3168a2bb332ca58a96df98ce453d56b896d5768a2b4a13745b99664d2caaa4ab4aaea5e0cf218a64d2cba2bb4b1b45dba879b38d332c93294b71965b4dd629934b272b4aae999394ce979106fe8d7b2ce97830a519ca93251a6e8db7512e9da67674385d996629936d15e5ba92b6b74ad4a8a2aca60c9b6d08d929437d1749d18ead588aea5c5ed6f4693a6eaec2ccb14bd5c2756e58b1db709) (br 151 (k 7 12 0xaec0d4b31d3329e1bb555767250a6669abc216af558a19b9490731768932e4aa48c550abda74529e34cc992a6a2ac6cb4c69a6b4b2beba0a5285a6a09576f14169d1e8a57673311a6a5a6a5746ec966618a2ed122ccb72ed4352ce69cb4e8aff0732ec894e5a6a8956514d349666d7) (k 8 14 0x58aea315bb3b17b604792b3695192a58963c8cdc5666e23555565414dd5369d145566e2830b51d53698679562d6afa9cdd45524629926ea8f3b84d2c14b57aad41374c90c94da467654ca5a6e6eab73b849af031a655e6e51cab50cd32df37848a0acf4340d4f554d3ae86798b3b0bd6fa834750c5bd4750eda324d32ecd932e9a50ebb09a5884cdd4f4ec53f06b7d54a1d955d9c8a594baf85eae34baaa822836d32eced316d1be50d1d01a5cdd43a2cc428da6b38b3b4d0e5899232c53ef6cba875d202aedd4c6abaa6a8345a58a58cbacad74d28ebba9b459b9590a37fa13732d65fd3b33d6b55d2c34eb2cfa973713153ca6c2696c90794ecbb519091e54fa589158b764b33)))))
(br 144
(br 132
(br 101 (k 7 13 0x26aa08af558976dd2d5b09e9bd8fc597ba7ac625c9b31d6e3755f532b2b882be96abb596eb1a821aa4cabdc718e6fd3d631ec52d5757a9e871aacfa9cdca69325593e4d54152d9e1576f15ec5d2ea7331b65bd6755d4b4c537c18ddca88714493324dbb886fbf56d282a2b7462ab5562b53323) (br 108 (k 6 10 0x52d593ecdd5043767e3767a98a83471363fd1a628dd5b9533fda73314d6e8e25394d6d8dba994127e8f431fe16d7b10e9b5bcdc1aaad15a69df4ddaaacb23) (br 87 (k 6 13 0x55a46bb2e4b510e918b548d3e4996e224b928556c537c0c250a8291aad8a5d8d32ed815bb742b6469fa8ed70e29895a5cb5469a6e505ab596965bd4b99b3c2dc9333ede2df2333d334fce6c7) (br 171 (k 8 18 0x1bed3262a3a8323282acaa6a3d0c4b9bf3f1fa568b9584c54c9563f499caa9a67a8434c98a8ea0c8c4f9bf4312e6fcfd261524648d5351e8637e7e193832ad95534cf5088c3150e64956a699e18c751be9921cab534cf498c49198e48d4754e869f86993ab9374ad36cb5314c931ccf508fc56a9a5c47521d955353f4999e4d12ea58b96f96c285926e95a5a9a49fade518d333cb327ca3a58ff17ca1d8d2e48ccf6f9dca191a172ab0b94b916b328d8a48dae6a99e85) (k 8 18 0xbed5498cd437686a3ab74d1be60d532dc629aa6fbfe7e34cdfa3a46554aacd54513a449634d509351bb555154d2de6f86ba5c7337cc79f8d337e8e91a4c6258cd322cdf31d23087aaa6aa28b12269aa11f8db3249f98e91a4c9a2dcab264c929651d539f93f58cd534dfe6fa46932d8ad192a13496f5fc5f26e91bfc354c97fa8f3f37cee324c51fe51ac6459be91a4d0b73296b79be32541192fb9f8df919410ab5d8e73329a5367f4b131a699f4748d422542e6fa4f5514c69ac927e62bec98c8d0b65)))))
(br 127
(br 100 (k 7 14 0x5f53d14d69b12b6897629258591a4f48d42d0a214d3570df34cfa42d1228d722ecd317292a8c7d62af425f4d5d6c2536625348d2c4c5aa90b313573167aa117a554bdbe931b68a7a7ea3a8299b14a14c69a5b67ad914253b529b8fa44a7a5c94d1732398ada2dd6d42e4b2d) (br 85 (k 8 17 0x14b15ea6ce4bb2964b976b92649d284b1246b7a969983e9625cd950a224a311a85112612e4b15784b95f4b21526214bb50b1457a96519760b57ea9b4b11292ce450aeda6bd12d28572498a15e93f59d6a59b7c18c97c2c96bf5723f5765b892a14932858a122d32149d2ec8b5eb5ca709fd2d3348e6a4d9355052d48d2585aa22bc579fa56a5cbb2158ac109722e96ab93f7da6edb16aa092d50666a794b56d355066ecf) (br 103 (k 6 11 0xa14d68f2d04da8a96ded3531543370a14d50b96a82831419b8c5a388b52d5b99ad49aa82969551cd634e5412d6a0d2d2da39531174b56e6e2c4b52f4aba5b4b4e666d3) (br 94 (k 7 15 0x1aa37d432d3145d91631499579bf230ad4d8ca3e912c4a7a858acd2d6f10a46abc57aed8a608bb6b9befb125405aa4484cc04896cad41fc8b1e47e4dd31536ee116bdccc566c2a6bec80ad54f092234b5a69aa7e864991365a9554f55e1f4b95b9845b8f696116478c6892d49d1e457ac49ea02990fe4051e5ba85761bc9eccc99202b54967220c714dc9badb310a33ecf448963252e5bed3) (br 166 (k 7 13 0x2666a8c52ecdf36cd5a5ad213149b14d5aaad4495aa6b856adcb56ccb427cb31259fab6af53d2f4cd8a2e5ae544284854fb14df35d763156efb0992cc9d285765196a14298b552d5c98a494914c4b9315262d45ab656ed3) (br 76 (k 7 17 0xfd2e54506116e7325da66fa4617662a3462bf4ad5090b730a15c9b66a95a5a8971858a6083bacc7e2d9762d4c1284d227a9f9aab9314c136c9ea8cb3498c142d5c2ecb128250ae47e93ab56988d4956d3f582af07d3151a5693a25ea2a72a0a6f55b6a7ad9) (k 8 19 0x51b64d30fdaca62c9860cb53d3168a48ac4a29223656e5d1a46f10a589ec6998a930a1629ae6fa7c62976db1825a95a3793ed5031542af2ec48972d325d2529cfb5b8b7c18de2dd26468d52e4bb3645091ac54f8bb6d98c2bda64f96a5b58a6c982142d328ac53051a1f6c54993d175b0a7afd6a9371174b2edb64b485b546b9b2b11f6db27291931a5a8395d38b9304b121669cb46d9aafd25b3db89d45d98a6c98252d0b1f7235b8c53651a2dcdf4989717659b4d376a8c52ed3e6d831682a112f372666fc8c6c9b6fb12d12afd5889b2bcb32edaad3b88c0a845058a6f982505aac0abc6b8a1235aa2c4d5699b72d1a6628a75bb6796283334dd474bd230c5508db7d87eac4c569dc7725847dae2b2aa6a0ccc6994b54d337dcbcbda967d9b7371b26092723ca84f5234bd8a5d9a66c9b6fb1f72529c5c9aa60b7f0687)))))))
(br 107
(br 145 (k 7 12 0x50cc992d59696266ae5d8a5abca59a6c737d3c25d396995e5d8c527b65a5aaf410afab94f2bc57d5d8efb29e55501ac8af53e633309512da1a829ca6b6d568955094356cbb5b572172b6af4a2ada9ad952d9e85edb4832e662df) (k 8 19 0x17926a4192b551066ccf424d5754c50cbcb318acf2f69628226a6647a7f4b57857acaabd2d4624b2f4cd76504bd2edbe15792d2c5db7d33aaaac9e8354b12ce970b55a5ca092f33e6642dbe24b2f36d0b5592f42d0652cab1be9294da3c2d2f2d04e54b97aa6a3abd571fc9731d3fa78b2a5a5e9b36d55682216bd2edbf051576daa617adf06f2f4b75dedecf93e28296abefe2f5bf4b13d2f6974f85a662f45b8419429f68c8b54e96af0a12bd2d36696c9a8cbb24abbcce5e36ca997a5daac9f2a2999825e9772f9fbec51ca3a973f4993f50cf628299a9f47296a8d4d6e0bd2de7ea5a67535594b153a5a7efb2daaad04adaa7252733397849541a5abc2ce974f1fc51d7adf296c98fb9ccbe16d3))
(br 92
(br 152
(k 7 12 0x62ac44fd4352eb29a933a6adca58b128d56439373ed4b5bd4c21cb7699925a85bb54bd324d38293325caf34cdf9b97124cb751697471f65a9332ec5bb1cc934e0a558fb4cca7b4cdf314c9588c529ed3324df3ed0f23296ab93e3fa7e51976db1a62974d1f4fd508b5579253ed7a495972f)
(br 162
(k 8 17 0x13e97b1cabac63769627abcd326f3f1f6bb14b85a9e9b93d37646df27e58d3f39b6e53caf55d3f28ede13ea7c2cdb5acb0b2eb7a032f54e9642cb6b0a6ec8dbe48d2f2467134d77732465a8ab96848d7a2f4ba9ab74b54b6e7b52166da5e9fa6e354c19186395e6fc2ca6cd485a5ed314257b16e6290d5305564f45d4c858a7a99174d55857a27e611cd4313eb3ac297a874b37e9a5513255ae67d94d5668613ea7c2e969b93f50ea65b53d91a5c34c9ea86fa91a824e9259696a6e901585253169a37c6fb4d7b471324eb1aa7a9a9696f52d816349d296bd2eef21a64aa747d2f6c21267d2bcbb36c265613eb2cbd4b6da2bca12f5bb05)
(br 177
(k 6 13 0x51d3f2a67e8fb8592d3f65ea18afa3e0463aae4590e57a668527e63a676f12d8296f51e9a43a5c8592d97d2c3149fa3ad66daec4968e4956b97a7e99925594bd41551a0a8759)
(br 182 (k 7 15 0x12d5042f5f6b098ab3cfcb5aa66dcdd2312d2f4cba5cbd432e243a466054b5bd8f37cbb2dec73055e48d3d13f4dd23a0abd05326ca48cdb536ae304c9176db4be5a4b47ed2c4f2b464dbc63992df5e93f4b52f2a62ee4685a5ec513f3ede485aa697d9d974f) (br 187 (k 6 11 0xc76ea0aa0abca6a8428ec55ee4a7eaf5572c365165b7b26bdaae998bdaaf81699352f5654953da592354d0b13f476f84ea8455abd774f) (br 192 (k 6 14 0x14328e9ba86a728641565b093f50ef2c2bec7ea9a52d3796b7d4126e97897a3c944b4a1615430fd9aa7f752169ad9569506f24b4fd2ea7e95aa6957356e94726f354bec24d5434b54d8090b2ce4b4f) (br 197 (k 6 10 0x18f2f56555c52d47bca0b2d5cca3a6663d2d42cfd97c94c2a026fa83672e6abd0c9f9a6ab93f31d574b92354c96bf56b4fdbe4cc919b68751ede2cb234bc97bf53fa58ab36d774f) (br 202 (k 6 11 0x14b4d5334bc374c57ea5b3727ea6a836726e998cb4b65f2550c32ce642c7ec8d2e2166dcfc6db1d574cede25ab2de4dd584b0c969654c5e65ab2b0a4ac8dbe1bad093b231972f36d774f) (br 207 (k 7 17 0x52c37505bc94252df75b246a3d9d433145f67ea5a6ea3a6697d84a6a5f85266b294e6fc0460cbda58c5a3a9b2513d91a8e6da5e17355e6a9eae2b2c8d4d51cdb4bcc61574166b234952d5354351d2fb58a1a6e9aa7a6ec8cb7d1ca1c2d2f7e885d2d939f8a155caf32d774f) (br 212 (k 6 15 0x13f0c56e942a0a0a5e8a165905ce94dab93796abc4cd23cba6e4df5a5049a5d92f7ea1d43056de5254de5a9b13550499d36e64f54d659055e90b36d23ab9414d54d4be5b4f) (k 8 17 0x13392b0a80ac32f27c999f691b7c5697a2f6ca2cf792f3374965a9b085cb4fd5d535416f24d4fd2b4dd3166e3f54d4bf0a8089d37505b08a3a5edd1672d18a5ed064aaf13d40646a39b69784066a92a9b731bea5b2c80947a8ad2a1af72d26a85a8f652466dd5cc615e63a676f0af8596e6da5f4b37c6e17a9ea5ab2d2d5710b5798eabdbc63ade5eaaebde4c558d350e4685a8edfb59355ed433ec6fb06b7a970b3266fd4cdb9f89b09f829324397b932b685dbc43b7c5964685d2d2f7e8b8c8c2657191a1ca5cbca198aab0fe62b6d774f147999672cb3761501918bd979614067ea19574fc8598eaba6660e7f6f2f6b7a669faaf93147858c62876b42d56438fd91b7c91956b59b697aee9fb3)))))))))))
(br 87
(br 152 (k 7 12 0x157534bd472c658e5e9fc143f68eaca5e156974e4dfa9cdc32e8e9b99f2d2a64d5599f8df4945e9b2b55c68e1a72517ab553e5f4b137bb8bb37c9f08aa5976abb594b31eab2dea62ec32e0a5a942699a4c498a7e9a771a3cccb7a965d8c517ac732d1619655dbc73197392af4b2ee6632c752ac7eaf56a34ccb6fc8c246b727d3f63956fb) (br 172 (k 7 13 0x2dc87296c7b3c52ccfbbccc594fd99d4c4d5bac293534d3352eaa4dd41b6a032329692a72a6c2ca59734b53952e672f2b6698d36255199af7472967d94b3ed414161617a37aaca0adc93a9cfc9686ec94aad068e51ea69a9254056159e5e5556156e7e1f6b70bdcbb15355466e5564745) (br 177 (k 7 16 0x829555061614185adc9f24f0642f1f3f0dd34d6e49d4ccf2d6a9cdd3310b6855b40702686732f2ec2c2fd42d89c096f3f58148d1cb5a8e28faf24e7e51e6e7d89327c82d1d374b9474dc4f65ab2dacb5a8e4d5569628e9be5d559c92f105a3a1d7745) (br 182 (k 7 17 0xaa96f53535053ecaaa6a9fab652d35abaa64b67b0b2969face2eed6a8aa72f25f371396e98262a7b232d6a08b2aae4cd2ca59847325c65e0469aec659a6df9199ea986295a6f99e6598335297414f43066b398594b3ed055343ecd35c58a8095aaba7b0b161264adc0ade6fd4e7e181629f622eaa659b280ab6a88fb96d2e5f4f) (br 187 (k 7 15 0x14b4e485af69a8dd4972a52f7a6902b4f557596963990a9c8bd6f8bd52d412af39de9f450646a3a5f811376fb029790a4bd41a5a446ac8b5eedeab892aaa9eaf4b2a441570b92a4757504d34d69655cd3264a71734de8eaa95725506722f2aaa7a92a834b5bce628e9bb3cc12f5be27b234bd7745) (br 192 (k 6 14 0xad989a98ad316173f2a7370dd9aa6ea0c8cbdd1d2f0d3624b72962cb1535a38a3a8325284c55855553d3f858c521662d550197955a9a4745) (br 197 (k 7 12 0x14bcac8c9fc2c9cd4ccf2972f20233ede969014b77a4151c9fa8e51dbe55e725ad47b7923a59f451d7b4cd3f6f89e42d0a4ba5ea5a44cf8bdb78d34e6b627aaddbcdf4e646216a393edf28f6f9f892acf6f979235eccf54d354be96135a5ad7474bd7745) (k 8 17 0x4e497c2c99a5efd5ecc8a9abacd4626469a93d4d6a69789ad2c6097adf28f39de9f4a89fa859374cd2351dbe42c6ed450a354d34ba961f6bda16df12585af74bdea44aaacab0a7aad96baba9e9a8a0dbd3927a9c8d33764a9aa834b14b92aceaaa7b531a6cfa7249541a5d6e8e2a67d8bd85a8f6f155a9ab62f616a393edf2ee7e29747296cf63e6e2176f2ec58616629a653f129ad2d539785597add17ac517b5450bb897b3d91d144fd374cede2a73f27d0b33d3348dbe5ed0b4d6961f67227e9ba676f17a6ed2c40a46df4e45a24667a176f1bb4b37d3920976405251b2dd34899dbc99a46df52d2249561554b79a62ab0b4d6972f04bdbea66f9773f4dc6ec8e8b95))))))))
(br 67 (k 5 11 0x12ed32eca7d2c45976698fe55ccc5dc8cfb37c3f9464b897698b1325be911f72f) (br 62 (k 6 11 0x6493ab72ccad2d464c1442996ab1d446af46a99627c51add7a354c52f4ea27e4fb1c8b3189734d562ac9f51dbe9b) (k 8 14 0x67d4467bf452e0253d0ca592e6fb4cb79436f8fd2dd0a4947153e9652c8528edfcf92c698c7116fd2964b9bed32975114f43a78dc5cc4fd5e960e2bd284919ddbe42ddc6388b28cfbb78a334e9629cfb4294d414754bd8c48e9648e726f87917a8925a711630131453e9633e726f97627b89352974750d3711f23a289f36c5e95a96a86cf3f89719696b7d569b0b53249d448b24b4ca52cdf25c854bd5a2f4a72b4973895337c679b652e8ea998f91dc4a3aa691d147f1beab4d97c5e93a1c4fd5089737d5a2d46fab5aa2859225d4f1fc99b1c30a3c8b16a378b536d169f37c5198e2b4d56f850af516cf4d9a433cd3354c99690a3254236eca33c63658a6a0ab72967db6c96996cf0c52c4bb3ab0682c8d3673))))))))
(br 133
(br 159 (k 0 0 0x0) (br 150 (k 8 17 0x162c1b7cc752cb1949a5a7a182659aa8124d479d858a7695224adacabcac8dba395936f0231e5e17baca938150501a592f52cfbb687e9f54b3eec618cfd9dae49e94dac97b6659162539575492db8158c33d8258d66960c72e6bf4b33db652d63166d331e5e5657b52d2f9db5c116b1536b258d579e8c1354b96d85ecafac8e2b12af3d9d8b9b4ca31aaaf147871b77b9b8b7a8eb58c645ac6d397bfc17c4f8be6fae73e52c60b7d0e2de4baf745172d31875bd05a2b7f1652d36284b33ec494a152555a594997a0a9ed155e14157d2ca09f6c724aa0b4c5c9824155952d8edf1476fe2c31e4aa09f66fe04a58a5ae4c131dbe7da83456b8a5a7a9712f9294b55e82494b15ab4ca5a7aaf2b25556fa5a86afb7dff23) (br 151 (k 7 14 0x13928a3fe736f18750491282b9a29aec7292aa9ba9aa029cd2c28eafe4d5da2848cfb2acd3579474515e51ae4d7b782d4aeaded357a77451a6d763839952d3574dd326c61b263b5d3b17ad59b29dabaa4abe9725) (k 8 19 0x2ad950b15c5519e838b1e6ea1c149e98a5253631cd32bd7f13d5b57a60b7c6296efb505ae0c96fabb494f5ff390a0d1d4f2ae5ecddfe18f2353dae14658ad458b26765b48d141306faaea9a6e8f3591a6272bd57d712e559919ba9da6eb10799d972a9a6ea326e3c937b4a763fcb96ecf47fa9e4d9ae9198edba29352ae2ad7a6ca92d70c7365af591925ececa384696ac11838108db5b42c4aaa55a76a3ab3611570129ac29795b6a74157867d5c55b56bd15f698af27cc523cc14b9f6d92c2c0d253b6b9491ba589466de045aeb4bea826e98ca6abe5edad7345a5c945a9560dd2d5a66097b377f89ecdd7218edd2d4564c7abcde762e69617b4b37caf34dae24a82a729e89ea0b45acabc8294b4d64a52e7ab90d3304bd92a722bcdf9ebfe46fd))))
(br 132
(br 152 (k 8 15 0x1352aab693a56d1d332c658e8ea7963575375ccfb9d858d55379fe0c9da9e99dd437ea626b5d534fd9dabe54d5f4ee7eb794d9993b514d7a3d2ca587ea9b4b9d8b1364c9aa9f64ecfbc694b16efba3b6c4cd96bda765d837d96928c53650efd2745e547ab996a4db4c1943a7ace5c4d75150e2ad5f61ea35d145546ba5d29e4f976b7a8e999e696071314d92851b8d296639766f857d5da66cbf45c98ead15fabb06b2a9231d5f6d5884f85b3f917572ae9ddecb7aec2a2cb7e976b7adb4b6dc8d3d) (br 146 (br 72 (k 6 10 0x15265254b9224acad2ae83255667d654799953297474ce7a54d479fe4427e6bac7062c4ad354dd2f2c8b26b251d5d516eb71) (k 8 16 0x13f4df06a32be535f6a3a72a4a46db0c933d0e63869b14c733dae5c93353cab2d54b48d3fa48cf314c79d864d1d235246298f3b498aca7aa5ae24f4fd277225114b4ed8a8d0da46a9a35d4d4ad544494d4a93ab5578c52dcbb33cb511a2e93a5cb242bd8a5c9bf3734e0619271194ad6cac4629924e94757d3b193592ae5d27679a58accdd494ef06566ea314b912655b74659b2c99e93d52c4f6973b51db65552a1fb3b2a6afa8e9dd2c9515f4ed8a639a63759e365933d5d49da9ea58c9a38b931cbb2ddbadb3894b2faa6cf464d6434cc94294b4f49aa49c4a3610c91646b9fab92550a16b794f4625549a2dcfd6c8639ae9d0b7518653750ebaab248c9b5b5472ddb7793670256479254a3a469cb6d754f7624d5594e4a9ab2a3a767ed874260d754f53956456de4bce84892e46399e5ce056281)) (k 8 15 0x162508b15f4a1b2abac50c254992575755b5c16c5a9644e2303651b75d50b7459cb3d2cdba8965508a1588abb02a12ae5095ab1c8d545d5396a5ba50da9696ba254db7e8d931ea99659128455d3343a77672775936eaa59d4b564dbb6d043756d488c22b5625f48d50a825f4915058d5b4ddb28c0a83595454b286aba72a0b6ebb492e238b625b559a8955564b96a56da085cbf56d27562276a49b2b128541a58a0a76c75ec4bd5d4b6dd14a59b65895763d6514230a6e58e046dd446dd06aa2c4db5c8a127458e74b9162ada48ac9b74117256ac6db35)))
(br 150
(br 145
(br 92
(br 109 (k 3 4 0x4d94b4fb1cbb) (br 130 (k 6 12 0x2949795eb12dc26d6e498714f8fb58b1cbb159429fa63af427c3eb1e9e31e664c5165ab2c34d332dcaf98b22d51f6d716ac9) (br 88 (k 5 11 0x20cdd3244597a6e992ddd0c809ba64cd4276972858efd26c496dad3136b7) (br 74 (k 5 10 0xa7a8ea2adb51224acd9460d71a894260b22a0cf52518301) (br 151 (k 4 5 0xd751459d64c9101a5933516de87) (br 67 (br 179 (k 3 7 0x579fa7d2ed414ccfb) (k 7 19 0x49492d2c34cad559ba3f57a64982692666f8fd5ec77a586c504c1ac9f620db43bb1ebd93e832dc5be6651696b4f243fd41d1a66379f66feec92a62404a7cc697ad15e65cfd0de66184891d5019289f1dd8f6f85e94ad3304cb459f79f1be459f79124a52cfa6f9f783145a59a66fa662dc835297624cad305fb3d)) (k 5 10 0x1333f4a52ec31cfa92976a0a5c5db24dd16ed313edf)))))))
(br 107 (k 8 16 0x52cd317b5d855d2d5e29e7faec7f2beae1c4d9202b1255a66395731cd31b84b91ed331ca72515e5e96e40525638a52f5410b7549b32531da67d2f66c95e5b97a1792ce9e97a8292d2d7b63993254b1699bc20b575d81cd3ed38af8755d8efb1564eca52ad766a98259c5d8fe872ad6e5ec4c50a53d2f92b4d7a2dd3e63ccc5583fd7cd30ff435e83187682a97a30f6b363d7668cb363d8252c4c55b58943054f58edf) (br 127 (k 7 12 0x2c54b12559cf29e8a0aecb74aa5ed50b74bcab99a965d8a1a7c972adbec916a10650a2d333ecb55d8b55bb645796edd2823796a256b22f4d52ac95324b72d6962dc5dd7d7f53cb7a9f330bd45d2d679e94f34227ccc59b7ca78de6fa5caf2dd6216f59b1e45dad4f50d6752e5ed3) (br 152 (k 8 18 0x10132c418710f4892b4ab65945a4a034f15f2ed9641a033b2663f8c95d8db638c769a6c31c9f448531fc893895a27d4f63c5b325365f2daa4a0231cd336d36690808e2a5639b66a992698c7354d36f9cc32cc937cf2358a7a764db2c639376d4060a31d576d9f46f94932da62edb61f59225cafb4c659f664aed36870cb458fe2d4b12ccc94b8712b4854958e0de8711e6b29f052c5a691055d2d4753d8f55d672daa5d64d66394f2d4c737cbb2f4d315a26942d582855976d337c5293e50956cb438d937d62af) (k 8 17 0x9e9134914f5467a44de460b3a6ad541c4fdb8b0258b75410b1505a631c6327d6e5066a505fa0cb2dcd352a1c512ac34d4b0504f1f6b727d0e55a0b95a8951524496e2a3a9ead97b3d2e2a0d2c9ec168a4155b16e698b14bd059a9fb4fc0abc58982a08a49ba9ad2d3d4142ecab52d5b68c632cda66096755596255256a9052c58f4f57db49ea92aa9051965b9626097a69a1c4fb7c4f97ab324ace9429eaaa9a957a4d155f591663555a4f52a449425fd6d32eaa24c832adba80935544bd97ab6aa33d196952030518eb1578cb2ec6e8a527d96af4389731c6e99663abd221bc5f2bc9296abb0cb5789f5d89f3f90f3329ec7abe57b1d373b)))))
(br 107 (k 7 16 0xff99aa49b2dc1b6b32ecbda8caf608914052f1e57a5e55a2f2c8a62306034b5486f92f51cae652f641164379bead2558f049989c4bd9bf5b58a345c95952d3b4beda5b85bd1ef6fb1b236cff0b16dcfc6d8de43b5493608fd2acb15c98e971475acafbfd2f589b20fab754897ac51a498b757cff4bd7a4bd56d3) (br 127 (k 7 16 0x14d06496ab310a7d5488b4fc58dac58a82acaeda67ed1d5553c4f6d6c19b6accdc5d9b72f2f62c6da7e8d528c609726acfcbb6d979162bb2f27ed8cbcb7cabac747aca5e58d573f67b3b0dbb6936bd82f563474f54d5053f4bda65bbec136168b2378d6428f3316448105722da66493b67ac4c1ac858b4cfd979713f53b4067b33) (k 8 17 0xfd9da8f4b296168de2c90a63d642ad9e699b264ac4afa7e998db0f299ad6a59b669a3825475d08a92f5126c899a8287bcd64649ba6c97a5d99eb11765192e6f98e31d9f4b296316daa5ca31bc609fe7e4f99e5e58edb03e9047140459c59662eef27dcf67628ea0abf4b0b137cc1506b237d5fa58c740db73ba2a6c978a4ac67dcbd4ba294fa0897d169a1829ecbd47266a3d3eb2145a5d1c2c68ea0ab36b988abd652f4f44698c711fc1629351edaa91577b2b24c56297a7afd9dabca0ae23f67618240a833d226b228ea5a67591b6588e2c48fb3bbc85bb4cab2d4a0b24db599592acdb16f2f4edf62bea31973f4bb6d47543d6469a7664ac463d3fbca8ec696280b6e62b9))))
(br 146
(br 107
(k 8 16 0x13f4bc314d52ccbb33d4f4e6764ed7a4ef562e6922d69acceaf4b2ae5ea9228c559fe9acf4589aa5c98ea4b6c525b74b9f86297a63a7da713e51e973f18ea3ce67607fa9add473fc62ced35998579769acfd3397beca093da29fa16257e7a51adca48b15ebfc4f6a6ab9f881a92b72ad5f12643aaf47a58b14f5492bc55d5cb5b666652c3ed4bc8a9239cfc2ecbdb1a96a9a9f452922c5b33397b4c7f91e578db4bd8e4bd3d2b6a3ce5a62b29ed155d6f8db2f26dab345ab97d5b54756d3d2f25e702a0a6257d3ba3a7b45a58d35ecc51a69ad245eabcbd98a9acec5b98a69b6451da69ad5e6723)
(br 127
(br 153 (k 8 18 0xab58b14cf3546fc047db053107933b31184c158501ac867d31699ba7dd65231f747588b1305015865e34d899e9914f531dcaf42f67aba8fb5865fab09f559f6162d348d762acb137c55a8c97962bb5e87d0d597962af1f8bb1013065e4a962af2687ecbcb62ee7e9bb594bd35348c534cfd4d4ee314acb4ca3a477b25efd4d50b730b12649d254d52e5a62f4b9354c17d9312c597624ac9637b648fd272b1585bb491534d5625d5462ec7d9565dad6e0b4c6ebf4b4cd6b24d4fd9ed5c6e8dd518fb48d0e4a8c532562324fb9e858982c53f65f3b) (br 126 (k 6 10 0x9fb4d412ac9fb74ad97b3713f2eeb6a2cbc97a8e9b957525bb6312f2dabea38df58e6ea08aba7ec52e5bb3b1762f53916357699be6e98323) (k 8 17 0x9e95f4713d5eb1f5353d374bc699be7728e6fa4d49135589555be5e24db69e9355046055e5557aa4cbca4a9f3d36eb64f47dd24dbb586aabc51a7abda9cfc5ed6d4f5be57d5551d5b24c9506924cafd1d014b94e56d013f976db0d5326aa6ee0c2eeb680cbe7f3b126c78a937cbb9da92176bd25f815ccdb24c146c56eaaaa09f6afcec7dd267f6316f979019e9b62dec1ac658581ada929dcbc51dd47d9ba304b9375264ed0aa4b6c5ea933d9fd74ac8bb6da7a9ba9e2a67da8ca496d51531244b9bab5acfb22b12a73d1464f9765cb6e7e5655b91d5c678b1a83474d49fd4d5b53cadcdc6998280ab723ab92358d5353c98cfcadd1d7a48d3fa496d55c919bb7b4d55f4047dd1e7739)))
(br 92 (k 8 17 0x15358c31ad2b5976a096b2eec73b13d606c72f0ddac9463756257d5353d23405476d87d9765596a2edbb6f4065e48dad2ecdd9ed1453d019786d98d6b9d87d3ed31282c5098e06469b90197941ec8b736f863716bad12a589b6978b12544f36d2f1bdac609f630501b48d357e82504b16e98c589566daee8b4b055d66a6a3a463165eb1a6254d2f4ec7d956649bb771a66ed154f4c4c6182c52ccfb4c5762c52f5dd630fe97ced31b5ccc2664fa8efb979b658a7a26a7d2c25e89d25cbda08b16e992c5141304c76d92a58858de69657d3397bee7628280b6d4b4f4b1a78ab2dd2f0c951d2c5ba5ea59741fcc75a9566496edb2c6633f169ac97da7a7631460da55641828af2b11c43d245a6304ca30256562c518e979f5ba5aa62fd) (br 87 (br 152 (k 7 13 0xb5504cf2ad4519f030da3e90a56902314a2354c546a823ed41baa1c6598ab18ab3ee7e4fdfa34cab3ec6cad68a16b454fe8e2d52380cbc5a9b2488b540a8c5a91a48cd31fab52358a2c9b231e023ec67a34e2b1) (br 157 (k 7 15 0x5d4bd2445192a588b6d2ca32c5363f860d2cb15d66a7e8c155cb162ad4a2a9681cdc418952c4c5558b14696b230bd629be6098efb26a14ecf2f4fb315622c4e219ea93f522dd2729e89fad74b515594e523b68b1d652f4f5fb41) (k 8 18 0x12f25e692969e9f462666aba7ea59fa51ef6911822c64648d0e679712e323a3a8251d460fb99aa7971a6a0b14d0ac3893f4b0a83474065e2c34d504bdd1c60a835348ca6a8e48a4789a5848ac2dd0910f64667da67b4528e3f65e28e30646a0d2c3f6de80cbe8b812669c9fa4bca75055351d75122b094f8913d91a8ea6decfda2ddc4f54b9fa72555412349728265c8d372c291adeb8a032f0895e9472ad9f754f68b6d296a093e30680c0c5c6de9ed165e998b9d2e8e4bd539b8696049151c7d25ea9a9aa5a83456e8872d69f24d2e7dd8c5ecab4dcdd99aaea5a82819479c858982bd05e91ad8a256280df42556248a036902aa249127562b0b7413abcaa4916e8bd7ed068b59))) (br 77 (br 162 (k 5 8 0x2035928cb118eaf9be67d2ca0a8e6096280b6c7d9bb3d1816ad4940e96519b731) (k 8 18 0x1394cca0ae2809a417b6117aaac0541a58a093f3f31c9f93e6399f4b6d9339e9f428e7e4f6667ea44999332ad03588b7abe692ad03a58aa9f69bcfd4b27f036dcc4ae85367edb5d55d0ab24c9f2f4c79fd2e764edfa1b6bab06adcee07810afaee764c6960dfa5cee0633d4b4c6677727e6ac65aae969c852e7eb7d4e060871bd924c99ea30fb9fac42bec9504fb27e7e7ea726798edb0ab1be7e2ed3e2aabcb25476f98e67d2d3d9ddb419edba9a96a694ba3a662bedb12e32501af9ba36e827d8a09ba9716f073f4f421cdf81d2c649b67da8eada033926ea3a7afd4ce77632722f4d99987d95a91cce921f655ccf1e818af8febf9bf031fb4b1beafa02a3ce467b1e6fcce7759161525414f501a586ea838356d479c8b5375233f535316665054b9f9034e4392fd3495681d2cb107fc1a46a3b6e634f)) (k 7 13 0x2d632447b4e96809972976daecbd571b33b0ab34cc7978d62dd46234ad2dd633f28e4fc699576f4065e2f4f243946588bdbad14658a32c56e3ed23c48cf163235ada73312f2c5335a8bd2c5a66c88728d96fd))))))
(br 126 (k 8 17 0x2ecc71bca5a5c7f272a08546ab055d4c556e8a1a7459eada4d54127b45ac8a88d399a8b3d50456a7b35a7abc182aca773d57a829117154533296c48dda8ced599e93b9a8dd9c8b8a8463962a1976dda2a94589ba5697a314b72ecd5176d91ab3b9e8dd2b66a60bfc285432c6f2b694b1834514552cdeb6dc4ff2e299ced599e8d53759132ea2323052c53d18edd9aae45446ccf516a0a666f8bb37cdb31d0615e8b17a57906b50e2c08ca6a8fa5698edf28b41b69332775960c63c152f36e6e15f2fa9e9dd2c16e79528bb3d179568e228adf44c14a596e3f98edb0ad5e96e5d98a8713ba78dec78bb4fa6c14a6f1be99a7cab2de0a43abd96142b14bda517a6f994c89745bd57a789eb2cd399c1455ad57331) (br 156 (k 8 19 0x5ad7463bec47a93330bfd94d99e912a4adac0aaa4f58258a822f469976abd74abbec576df3327a58b7e623753d2ae999be7dcc6b2a52929e96db8b022f5824ccdf58a8227b33574fb37e625553d4d45eaba6f9f731acabcafafe2a2a0d54a5d25be2a2b6b2cbd31cc5578df2bcc59885792e63a979f2977f57d373b28a978c74bcfa34d2f3785575eaf15e4f8c59ddfca2cbe662bc98ccc57d5c55ebe57b1df61fcaf4be822b44aa845f55a5eabab6d245957a56abab6cc4a4aa254cf5bed70fb504d95d96a5e9be2f45267a4c57b3329280d74aead5416995d0d36fa66aeaf4d9141575a6b76e8bd29297d74a4cf4dd648ad2556d40582ff) (br 162 (k 8 15 0x544a113b6d96379302a898238afa329726ed24af982a0db42f56dba9aa5b4baaf5622827d976a598f6f51e5e31db731254312ce9aacb2e542316ab3d15bbdb2e9aa92ac85092a6e972990d57518e5c9c45cda5622f2a4a84b1c08c4ada5c9aea49c4a4aaa5d5d6e2171b6d2465a933d0716598e588b15db76a20e26a9f48d2dad6979177656a85ce74babd05d4dcd5cea745497a4e9438d31eb28b932d55cecf66305) (k 8 14 0x4ec545fe5469e5ed51ac8a4ab37b546773d09eee5a75ddfe149a5a1c6b25eabd5567ca94b2c5490af5274f5125f95a78dd32c69d67c6b4b4959557292abe56b227abaaceac9ac60aa280a1c809e453d57ac9015cac677352ea428b156b3a33a8752cb15e855ae2cb364bd98aa8cecbdaf67a674b12f53d546ca2e47f9bec7ade9bdeca5ace9e937bdb4cb3a9655d46bb312920cb578fe479bea4b4c9eae6a3a92a5adc56a7b51988c4cc549098ab2af9ed44b9a786fcc48d65c9ed45499d8ab96e6997264d3ca89728096264cee6b05))))))))))))
  · exact (br 138
(br 158
(br 156
(k 7 14 0x25e91c2c96a469995947509c292dcca93912464b6b297a9bc10cf2f56f9fb32c2a92d0ec450e665a4bf97a3b610d9b697a52a3a25aaca3b5f2476d2d30b50933308d9b0dc4152a1c8d4a62752b6a9a97957acc0442546abd44c4ada85aaf21)
(br 79
(br 157 (k 5 8 0x69a6ad517a5d8bd69992df1a68598a5daaf252a23250a21cbca0a0343) (br 161 (k 5 9 0x284b0aa280af42de662fe5e8ea46d91a655c0c91a832d24a5ea5b57) (k 7 19 0x245097daaac1ab29ba6a8ecfca6d6c9ba3b0326f5723a9aa0692d3c9bc2c9b9925f9a6968aad6dab2ed2dc193534ee62dac4aaca126e4deb6d3b58db818c985cbc6ad2c979776cd5d6986bb4cc923afb4b712157413ecd39accc42d356f896b7d6e3ec991d4bd6a891205015064b23)))
(br 145 (k 7 13 0x5f9ae7b17a8f2dca8a16b6dacaf933932d690a764ce2490a837f2beb6aa2283495cd3bba8a116e93a44aac84b5d473a26ebd5cd2dc99514871228493ab341244aac86fedf0ab2f6b2c49276256db894f808d94b6822ba64af52da8cbc9d9424ee02aca82565b22ccdf22d4bb4d0c34ada35cb725d3f37d0b50d22409695653f80a8325) (br 167 (k 6 11 0x1374d4bf50485a9699adca090b90a5a99b54ab951909379aa3a4b67e57d574d66685b7c4d4df406668ed0cb6abe85a66a1a7f2510b50d3550a0234d7750d35a083eb4d6d4cee210abbda557576a32f) (br 57 (k 7 13 0x5546798664b7ca5adc93a669db549f92d99a77251375087f365a65fcbc80a4b431be35d4337cd550a5a30c6bc94a316661a76d550cdf7d92727681c95374bd432dd7e1216aa5ea1a84c52b2b6a8290c9593a727e4b537b1a0685ab65cd2d3664e5cdaf68c6fa835b97892b24fb4b66624ed5a5899af52724ed940d2da1e44939259da5ea19254752f519254752f4893b4dd2f6c8fb24ac99994b55643bd) (br 46 (k 8 17 0x4052106cbed865d9355f9a74119e55cd34ccd9a092290e9490d54b8a032d242c920610a49a9b572bd49364bd7d9595052f968d5274c52f438a95a649493d0cadcbd7e48549214d92f5939110248a02a48bf34e8233d43504912c321d2aaa5c501969216491d0c524d4dab95ea49b25ebeca0a5f2d1aa4e98a5e94ad324e9ba5ebf2929290a6c97ac9c8f4c6798aaa85192e499be6b95eb714993a7e9bae6579b290b0c9faecaaaf51d7d8bb33cbd9692f28636923251b2d528c81add7e50492dc55148490b1593a7) (br 35 (br 222 (k 6 13 0x3652158d0b55c6fa4b3329a3edbe6ac9c6ad2cabd0c6297e64cbc19eab486822aeaa494f25c65a2dcd935cb312d6aae4bb3154215ec32ecc57d9215c592495432dd7e3265fa7) (k 8 17 0x1867d9425f97b4d1a65f8bf56cbc5e94d2f55b2517e485a63ed5e50d2e4fd035dadc9ba7e56d4b55e4e4b6862f65ed519233cc32f4c93c937359572f64240d0edf2761aab92f497b14bb16ea6a875f50aaa2dd43a58ad2852f9685ba862ed2d929be6b4bc6b9be8736d56176d5364c313f9296ec536df65252d164bd1216fa866a96eb925ea1a84c56494b5cd6350cb1a872524b3b4bcb75fe9c5f66e12f2dcdf35a4243aae822aeaa36d2f968f22dca0b54df4b52f50d4263c8b186b34fcdb7d8df23cb750d253152f648d51ec8f495434bcb75f8cf30cbf2f4a5a169fadc5f9b7431225355a6497b2524ea1b54a1a6e42e4243b7c85ad66dcbf23d3)) (k 6 11 0x7d29c5657a3dc943ec972869a92a5ead1632af4b1a6aed6e4e819255356b9b8d3285219f92da18d397b542e4c9358c32f4c93c8bd9090edf))))))))
(br 128
(br 151 (k 6 15 0x6095a579665c93e5b97a2ddb26dcb53716e6b9826f8c12cdb6ab17a2ddaa6bc8c4d4b749e8292a9ebf) (k 8 18 0x34cbf1b6b3cb5352cf21135495b6908b74849b544a6cd5460fbabcd5254859361d5e28c792549da6aa8c84bf6986999ea315b216fcdc34ece90a6f4f29ea48a7916a8cb4d34d66f4b1b625a92b22a30c34b91a55b6d4b9bd0c286829b89db5cbd079aca96d50bda6a866b9aa28d4360b6435d82db7d85ed646baee9bc854b698c335c234ab6097661b6cb796ccc09db55f68734ece364a112a4397afb12a6cb4eb21871155ca0b54a0d0e96276a0b548f0a788ab4b73049bc957e54d3752e43270bf266d734d6e4e56b568d730d755ad821e49da829cafc9cacea7c85aa52e86564bf92c8c6092d49d755652a4ed8326f254cc9add559518c12b4d528e961ae4f9a65c97afb1a75552c9ab5b3748e421aeab06d65b25265825da5c519aa28c9baad822a29babec157bedb73f))
(br 125
(br 146 (k 7 14 0x17a96cdc60cecb689130547751395258240ac2a0864b0464a45414a941438408f7335053b51d6430eaeb48da15653cfd0b3f8e64ec609933f5191630cc93064e3056199885a4ec12e55edb2ae0c9a6b149b34e7e93a1655d53a083051a64d3569506769c9414ee6f2117ba0ab63046f9daa649cd3a1a46bf) (br 98 (k 6 11 0x1412845b6b6aaa6e1c686ad14999a52858aea9b499394b5366e4cd0b49ec2b58a8942a3a1adc3c97e518a6d5c8ed25815b8972767f4cca31cdb62da7d47532c1) (br 164 (k 8 16 0x25aaaa45415846125ac11465f851a351d1b49db68a32ff0a21c6aa10bd50aea5f9b6b6aaa411aa6094b1aa9ca968750860c9d3b5f9b64d0d517a4ea3a96a870a142c137c9aaa964a8a826085fb54853046d1468d1465fd349d475426513250d5751864a8dbe60843d2c8ea8c93a7651afd42712864ca9a6c893a6e9491b4d5b41d48dab8b7a6cb51d6091d4ce7229a9ca668eb24295725db5c2dc93acaeac16fa5425b512444e97aa16aa7228c95565be89) (k 8 15 0x61cfd2349d3b4b4609aa61cdd430a1a9f2d2751d3294d28d8926416b052a35cdb3549326f2d2bcbd5692d15796d45a125aa131a3f946c126a9bc86da4d5330c15190e6da43372425fd3c36cbf408e24898250d0f3a1829515e5eab45095e96db722264852b4b6b049090e51b7cd5c2ae46c932364bd3cad2a086cc842351d5b97a870bd9ba8cbf5082834d576b69bab4b22950926aa8a7290db51d388af214d92f46a9a65997a5fa84fa17ea1448932bcbd15e5e9456913790a6a8ea8457943415cd8446a9a304d99684d94e3fb04b330cb6aec61adcbf56849ab4d9324ca11a4b482c88b2c11826997ed90b730e6eb68db2fd4e41ab4fa44891adc991ae61ab49097a57a5a64b7c26aba1fca5adcfa56b057355))))
(br 146
(br 95 (k 6 12 0x2dcd350436cab81903458ab1ed535195e69cdca0a929baa6adc9c1b6adc0ca349eee84d0c69c8c93972698af50cd328cde1471118481245a1606133b) (k 8 18 0x9b42c2b4a9ab95740ed2304d533cb3518dadb15e9dc846099e314b308e51a72c12e5b62d251b14d737e5e9081764753e224fa07ad15a629524fa3435e5e6dd349d152488c553d81535825cdf539a0aac146c12a411d3960952ab2e5b6305412ae5e15a55a1446964a9a1693a6eb24bca30ab609766a9865cb6cde182d7354c31526a986db3c8cf2f4c32e50607f28d825689b54b6c33cd52a4b99da9f594bcb484893d642550b49eb3915d449ee32f4884b6dacaa12db5d4276da48cbe22408518e24aa34273592452b2d2f5822b32d5349da091126f3b2f642c925eac8b0a8c3eb2ab6ac32f388a9cbd751122f4a93cd66222e651cbd59a083cb14b93245ba4e9baf642d313321d222ed3313664a1d82a088d5b455c855565a4eafab6d65834a848dc4a1d6462a8669d065f23))
(br 164 (k 8 17 0x55cd32bc94a3a6aa5a26496b7d09c1a8c47523253b14b6ce951b29992954d35aba725562255cd759dab4b116355614e6969dafc314b95fd82536d6b09274cd1d889aa54672db2aaa0869aac45986c119f03186505426291279141509125c85c6b89499a12618cc4497241212999864fa58969934b2e9095042de5aa0d2d3333b755652a29b3752d411a69ba97330c09833f5756352e6e81c7529282a58dfc1cb54626f915cc7957d695548d156a6d044cd826a9865ccb49991262972c96d8445819aa4e91c24a6a6a1bd532de5b4124e5b946a71164bb0d7f43) (br 167 (k 7 12 0x2da9ad5caac44d54e42b4bd476c2355615c96d544d3aa856d5d3f4ccd362c842a29ad2d3b4ba0669afc206a5a86c25690b2dc6fb4eaa34cb762cbc5bace14babc8caacb51d4cd2a12b552b4a7584ba2b355315613c9332dc81d9ca79792d4bd2325d3b34d7f43) (br 170 (br 155 (br 98 (k 5 10 0x5b4b960425e7ddeb025cd74a69723ed04c342490a1333) (br 92 (k 5 7 0xa14845eabb6117f4d1b69917ead25a3f936a695ac1) (k 7 19 0x30499444694244cd8288932a11826497e416b42651b6d534bc9b2609432d142644a19692dd68dace846b06daa693452932609642fd4a29f0248af42822692ac1468baa6a5a6513225d232fd822fc6f99ec1508a12bcd32fcc36c93337d7a7d17e5ea255d12167a5e6d9b237ccf585114857a5b54357d826188d2dd7ead))) (k 6 9 0x206bf34c4feb2a597f2314e5baae618adae9bf2d0d729ed629eba366832f1392b54232582a08b9b094e52eaf33)) (br 176 (k 8 16 0x4a97e4b93355d6925d7250d2c284e22fab64a95f5a572d315b50972a695aaed04315812951d6d8629872954539476962b6425b51d424a52a45e86120479629527d5585691a3ca5ec5354bd4483ca82c54a8a315d3eada61a12ad15a5ea3b291838129456a24955f92f6987d2f5215351d0973e8c5578ad8197a51242485564b97ebd9212f4bf4fda4b3a5f415c92f4cca6c742f644acaca9f5812e467b2b6da9a5e8ec846fcd497d054337) (k 8 18 0x545aa4c95a28583571b66095b4d29a90b7c568c1a591d4d6b225a558d7699921b27c89518d517aad3057e15a6aafcc96dd0c50551aba9ab588ea8d591829536c69afe876725a4752da895148d5914653afd8290830e224dcb496d2c2af2dbcb0284ae252d2fb4aba5c69a9ccdd234855a5e49ab43694746acb5594849b97ead50db49193b4854d5766e304d5614df5ad2f15a6090349cd35f8c96da5f435cd6c649a6918994cc3ea1341389414cca09c49a5f51d5352a2dcdb28cc15c899286ad282c15ac486828eae22f6a3111728e899c1a965fd34a0cbe6e24e81dfc60ae453511bcad6a0a122f2aea6509cecdc84e46ce5ad4d4bc93a7e819a743ad8a1a473557426a3f95f3788b0ca8ab614b9bcd55988c26dac5)))))))))
(br 136
(br 128
(br 150 (k 7 18 0x15d494a737c49edac0a629994a12e5790650b3cb72ecbd1be5bb74b59bed330f06b1055b04832c4ad679ba6c93e5753353d7a2f4b125cab6182637199af5a649d774b14b2c5562bc83678ad6e9b224ea753d7a6b87f62caf6185bb7d4169d9ca5a6eb58a79d92728d4b2ee56bf12553d336092529d3358933598c12c5336b9865f94b4ad76db1ba37cdb1bea1609ae29eab5b86b9b26dd3d255d97f2f) (k 8 14 0xa5cdd4314da08a32dcd92f5ba5fa6f2b0dd9acbc55cdf9b8c0ad2b1355595d5a62ae6b8d6aaced7e98a6a4dcbf97d144ed794c64a6c94e15ac333cbd3644c586bc91abfa594252c9521d2f0ad255aa6199ebf17e5da86822345fa74ad17f2515b652f66e52cbf08d2868a2352236ac4508da48b54d92f5a615e5693958b3cd92fcd314354541488796caae3fd7430eae248da6ca5e3fcd5bb2724e294a137cd7354c3a094d4966e26213b25194bdacaeaa2a6ab128c135774b6993149cb726258b4d354bdbb33))
(br 146
(br 150 (k 8 18 0x1527d2ba713742c92a6e875609212fd7ba12b4a2946c88c99797e90859b16ced65315554532521da89097ec9374ad2f7428916e4890a185824c5126e9aa225521826b90459154914c48956e344895a6e848afca34857a2344ab1a2c9d44a9845bafc3e91a56b22ab6098336d937912210b34ef25e50b4cd665edaf3b23caeb76bda57472dd5316f4fac8a9b069ba4ea3d6579606625654f34298af3571b43993e448824595a38a8d8d2f321b692f54c67d5769957859373b53c645a6abd0d31aa9432775529ea1aa79114fb69c6d2181aa966a1a2444b42415a450d69c194f5a742909c4a9a8e99cc68ab1) (br 110 (k 8 17 0xa1ac4db4bc9dab2a6a62a4a822c56f9a8db85aa6a78c534d35978db2c55b5be875715f9d89729e875d079225162ac794b8bddcd872b337504b613257d5c9215a478f6bf276a3a62a1afa9bac4a0cbd224bcdb368db18a5ecbcff2713a3a8af1e48f5adbb30e9beb59f20655e456217a5b99e62d643c91f75518a7aad6b4ee5e162c930cc56dccc5190a16ebf4e89d1575fa258a13750d474cd46c54c8bf28d5b09) (br 105 (br 98 (k 6 10 0x5d53328e2eca9a2a062acaf93cbcaaa6e4c9463889d28d932117d555135911a5eafc1351a23592234bd216aab1) (br 62 (k 5 9 0x42a2471112519e42fd1233f1aa92649d12244b5454a42c9) (k 8 19 0x292795ad55599551e5364197eb108358a5e90b24d506198aa410a4da74f24c99254835a86af9e5912877d4dca28aa84a3b693249d8e68d589c42f42ab5d3291a5d266a2ad31d588b1324d5bcb1a291523245faf6650c45d2baa2aaa90a7d623506523555589926a904388398be43922b32d29bb229b20d555884eac4bd2a49149d095f8b1326424d25eac8d3af6c89948d555622c49d485926a9645e85fa35aa09a8d58858a346d3549d2f4f211abf28caba6f2fdc8a6c859249d09487222f55d26731674ae9658b1937923f0e4bd4325ca1cdefa354a1b22acac4a32febe17a4c9aa64d1521426aa89))) (br 95 (k 7 17 0x4267645aa6ad95e97d5c2ab3ba2aec629550c52df073757d4114d4c54962de56f306b7d3d434beae4dcb754d6f53d2f50e8a50d2faec0cad9414d67695a6e5bc8498a866058ad095bcb8c5c6981bc9534dd474ec2fb7b616b6a9a77452775711ec0a46be5e58d51e8327) (br 100 (k 7 15 0x912aa4ec979b658ab737819be4bd774515597a86a3d742f6aa28d8a98a865d4b115d85adf2f50e075709d5367660e869589d2c66f091576d94397aea11e62dd49553453b6ebe206db9bccc2a6be2ec1ecc1a2cddb6baa8297c9cb4a9a31682162df58ca32eeab21) (k 8 19 0x29eaba5f21182a7d14979b6564dbbdc9c4cd0951521cb8c1225a156f02b587d5ac6d962a2a4297b484b95f2156c90d5cdf2d26b9826a97b030c1356da5ed16aa12f2137c566f32740e820ad37cc32f512a7e0d0b14690ccc5150949d21628a2a06db4853ada8c1a8d21c6a8e97288306d0b1aaddf5695058a242c52c4d52f51381283ad0409336d629aa5897aa6d54b62f4c3093ac59e6a9666098685a8e9732837e428194193de5472d690cccde2dcc136c6b982a3a5cf2266ada8293b14df2dccf30c49d03629ae6a9865b90349e1697418c535cc12f255caf15f0940d27629be425ae6a8c51e4d55ba5d1b37))))))
(br 152
(br 151 (k 7 12 0xa0a9f575d5390b74ddfb4b0dba594f2714e2d739516aa1fabf324b72775749d45a09575dd875ae976f0c96f8a5a2ca7b5a82a7d1c9b9ae16e64d2c6c993552b6a1a2eba22cb31fcd72dcbba793749d4f83) (br 157 (k 7 13 0x55c504bccdd5bab9be5d957b7c242b6c6d7579a095b51eab032dabc93755d5d53f065d5355b68f4b282a7a6ea3b1a5e45f1c4dd6f94e504df53cb39b6cfa9ede574a7c1cb4ba8df96b06a5ab6aace4575ba64a826d947a594ba68aca9e5b33) (br 153 (k 8 15 0x5046e9b32d15d5e93b1d25a699ba3ad9484aba9ca92594fd574a3aa72dacac4ac8539a7599695b5c57b9b8a13168264a1ca9aba9ca920ee5b98add0bd6ea9d4915633cc5b5cdeb2a318aad9472b75f698a329eafac5ba1ba62a8c79a0dd46e95a1a6452e6c89e4ad1a65597cc3a8eafa8693b74bbaae938c943d6c7ea5aa2cdca296baea6f49258dd34a84aeabcd35950d2dc72a51eeb1d0c3b8b12bca82a6cb5452865c64eafaef5d3289be349baf2a0cb5490abe45925ddbb5d5176e1ba969766fadd574dc9ba8b770df5baef5fa7d2c33e829b98614ea4a6ea5d3449ebf5d475924dca9a9e5a2ccad2bcc3315badb) (br 149 (k 6 13 0x1675f98d6dab3410b3ab341939465d94181a9e634b1565bf2d2829ac245956d9686cadcfdaace49aa5aa6b1aa3ab61b455a3cb750d861944b4d5be2ad5515735849875dcd959e9f4b) (k 8 17 0x14ebc916a7a8f2d1b6acd043baae4b95d5bb5659cb7add2ca9ad6ad82fcc9a0d5cc8ace58c2484a9f394b6062d6ad903a294d9cc24acd05a656d596f84b3f44b8ae3b9436795f83634a19fb791facab56d096da2a6aa694dadaf3090e26a95a5b8b757b0c7ea6a4d6f2adb7cc1a6abcd3e97372eca0b062837b9ba8e36cbf1bf2d61d372ceacd06a6505454dc559775751c566f753b986dcb45e58684cdc2adb6a3ab341a19535155906d9448568d86bca126fcdcc396736cb169c58a3e1221cb16fd7eb62baa6e1c649437115d5c54dbdaad352ba9a95d36722574459bf35d39712eef65c4ae9b39125d6c504df57496dba6a22cdf5eda7ade34bd95babb8ab0a863224dc973ca5abf374b8a9ac92ad861a362eaea1d759561d79458baa9b572f6a68e6b726abae4d4384e0c37eda6e8a6c24dfadd1e9727)))))
(br 149
(br 110 (k 8 17 0x16b3f91a5b99ea7265413145b8c35ae72af15efd18ab5b269c96e316c7090c5285434b85bc252f5785f99e55c25474b15e58851a94cf2c57e6c846a8c52942589c4856486cd3c53a8f6b5e94f2bc5797f0962c0c32a7b14c6769cb72974330ea4ec462e8d860ff7b1b45fbf46799291366822867f244d91869cbf61327051adc915094e28d565990b49c915891d49d391632d5357a2aca725d0b2c47123458c9c5092eb4946b7648951e4bd564b161b7c314b3ba8bd16e51d34b58f3654b6b249ca1524c550e96315b733) (br 98 (k 7 13 0x25cb2a9eb715e3e93261c9d67146499b64c9492554f55850d94731754f418ab2674d469214255912aa4aad2f412ce48551a0d544b8a3a595e53e065064e5066628caf49d034cd0640d274cd1a52d0323ab2ccc57c9d4337146578c249d032a4af28c35d56a3aee12424fa5bd03b587d40cbba78af49d86bf13a0a3a5d463aa4921a093330e9a52ca340eaac9) (br 86 (k 7 15 0x595a16345b6ca9aa9ac2ac24d1b6419769d1595864ec2af251a0699a922cecf30e96ab051c85392bd03a0d5428d9e5e84d6092752ca340d564191a364d72ccd52dd2f3703666b0981a9a186fd296b7b66722de425049ad2d5f5264ebf0af2ed0349d4e1bca740d4ba794b0e5a16343fa424d3668261a672d) (br 164 (k 7 16 0x325412965ed6593a7284db425d479b90664e7484963550bf2adfa0db6db2a3aa6a54509395a533648d4aa9094e55529f3e4ba8e1a8b1ce852bf5654754d4a9048ea9a999fa266cfa8f372fc4ed04c9509344695633e4ba8f37212bf5054264964589aa1844d23a75274b1509945fa96a0992710c39b8af40d3749d4b30d7e29b394cd9289) (br 170 (k 7 19 0x29a6cd94b125aa8a9684a422e921468ab265fabea9b791639158424261bc92d52d7bc686d52d0928d2117e8d2f4fd5892d5f54d3f6caa11faa6ac2634913f5214254b322a0af69ca9e84c0d424d2b6c8af624261bcb42b296214e6fcb450bf54d4a9645452e5f956649b258830de44d1465eac542652a2324d996afa7e8484c37913426a978d07365509f446afaa69fa2f4a535496b254289) (k 4 7 0x2ca6a993211fb4153535))))))
(br 164 (k 7 16 0x40d455054b19d5f6f63fb62a88dd52d57504a0ab4a09feba2caaed0484abb4b7e941a6a8b274e49c8cbb7d51a290929d4137c65dc3156a561af25ed8da09bf650bd619426fd144ed43cb9fb4d93cdc1fb67674b35e4c593a87350fd535ba64a826d8b7a5864d75454d65e294aca96fd5154d9bccc3755d212aed2e4e9aa5e58cb19a739514566c66dc9ca3af34316562909a1acec6d2e6f1d) (br 170 (k 8 17 0x52ca740c53a9f2f50497cecae987390b8d3cc5506a22fca3a84c5a290b546722f6a9ae232ab2a2d2d6334c2d65baa37ba5aa63fa074f09b2dc734a95ab18fe57b0c36d4f81a9cb1aa6b58fd5469652dbadf96cdc30ca7103a79be61cde5a224ce956b12852f6e98b3509ca8d56458ab579b619d6155c7ea6ab8aa2a3c24c32dab8a5e9a92fd0acaa8d3e9664cfd4e44d96d2f4a3629477ed2ed613261a134ba9ab62654169860e96a1224ad9125edecaddac5ed4dbf21) (br 167 (k 6 8 0x13352d370a2c0cdf9bcbc9993356854696b1aa69762c849ba5e3fa065d90355cb74cc6da5ea5cddbb2d) (br 110 (k 8 16 0x14b5ba8f3313999cd41bf5999a9634d5f50da91bf6d9ca6b37266b2aa29caba18adb18abfa091db98dbd955d5356d47551a5933159c095f3189b4d4e45fab34118a2fe829cbf4aca9aa5c74a8a83359b94d23b4b5044ce9a7eab2a0a3a9acdec24255d297514e422431b027e99c2fa69655356d9caa29acdeb7272ba9a94b8e9414d51d9bcbc30cdf29ca5ab26d8d447296ac9b67dbc86197f8336d594bd6652ca5b7ca74cd424dd03316af9b75d0bf81a4ea725f4113749e96c325e4de9733a18ae986b1aaea5a448528cd315eb58cf27cb7294c92f5be1fcdf61cdecf2d) (k 8 15 0x6cd04538d9a09872d535351b23f9417e8a730e5b3726f2f297211379394b90d6c4d54d4ce6e978a0a8b274745b50928eb2d1642ac8fda0a6aa694b49e3a1123697b454765f3750d84266536f34b181a687f3f6db41939419794530c849874b18d615514d54584a821934b61c85030d2a154b8eccc325868490929b410d3ab8db3d945a1e5c6e325414cd09268b2d05091215055641ccdfb272c23f68281cbe6ec5)))))))))
(br 133
(br 144
(br 128 (k 7 16 0x6caf4b933cc31be5c9ae6c97a61af253d671ab555ad2c6f9165aa4a49cdf2dee6be82c5bea796b3faa85ab554d1aa5896adfa5b4c28b474be4a37d25959259ecb415b274b49729d565896e2d46fae4b76997a52cc12f4b71bf2f6b855b04d734db20ce6bb05b62a29ea972761bec2652b4f672569824f5356aa5f23) (br 146 (k 7 17 0x6fcbd3917b2b25ea3ae6314a337cd79d8fd4f535abd0412e6fd5cb0af5395068ea9a9e346c7aa659aaf732f64e49c9737cabda45ad0676d312b4e6aab4a825a676c908f578699be6d982af9790a504a0a8b2f4997a0a33b8c64fb14b92f4df304a7324d79daa663d3b95beca3aa651dbe0e66fd1da61799dac485ab8d328edf55e5e51ca3b7e572d) (k 8 18 0x21296db56948cc91fa4e56f519393f52e4593f4bd475bcb957864a84af2f4a6cb5bf5529ac2aaab4a5e91992c55845055ba59869f8b912d5cb4c265452444ca84b969af4969a65eb3c4bb0c2850ac489d9f6c2bab25be24d3b5046a697551732d2842bd8a5b966595474ed72d31276198b237e8df29cc317b23132938b933c93a46b76fb4c53a76c96a8cf31462d04d51bea0a12d3a68a2d9464ad7579ccf44e68264a462f53b6f8b7b18df55d634fc9fc8c55dbe6a8bd55ed67ed2d399ed3c2dcc30c39aa5ab9177a6a5aa2caeda4d57d534a6af4566ca9aab45ea12569c417a429465696f65365429a9f48926a64ae6c227f4d4bc4bd453055e9f9a75b53d8a27ea7a574d0c536d5e9f9a72f1a65e992df1a664ce6aa53c5698b4d053542bd255a628592df4e67afb)))
(br 146
(br 147
(br 109 (k 5 9 0x59a06499ec62a5a499f79312e5999f575fcab8ce7dabd2f) (br 151 (k 5 10 0x3142c68a64522d32acb5060af53b7db24a6ab2b1cb41fd45b0b742cd8a6099341) (k 8 17 0xc934c73282b54e45e4fb2ccc6628c5cb9395052d479fa1ba699aa5bacc80bec5bb14f21d539225013147d98a792087ea24732d423c975996e629e49e13a3ca4561405412e85bcdcd31a65b9e4d759037566cf102c5306b25ea1ca2a5a7da729bae255cdf5fe764de6a55d7b314aba8ab315b79147969476e9f68f18262bf6b211f530c55a93b48a8a7ed679226a244b5ace047d98a5856dc59e49bbf7765652b4b5354e447d1457a7747d689bd4d354ec1f64d9698a56cfd4288f8192759cf8b5276c3b746296647aa6a2a735f2569aa929cbeeea25b5726f534d496d1c2d88255c92c6a124b52349c8ac42e9722ee631e48f3f8a0a92a6ab2ad98cac9e4645935d6bea0a9aacab68f4890317db0922a0a025d0f2319414b4fb5cd1e23e46ae5cd2b4ed3716280ef68a15b59a0757516724dc33d625bb74b928255b15fb3d)))
(br 129 (k 8 19 0x282a31ba96ac4aa8a76ea8359182a0a5adb4f4a6a8a57c62dcc62d0d5bac8afab3572b3432b3455885796ac13741af574b9065a9464da8ac52e44fb25b655d394b5455c4aba5aa2dcd5b9ecdcb992e35ebe5e543314629e4631325b97afd5566f530a0a5d7729f2eb7a7a6b8acd5c539af7f9bd3c6098a1dc628326aea2a5aa9cdf069712f9f29d46183594392a28b374b45166eb4a5aadd656232e43ad253b0edd1624ab4c59a866bd04a0d56ea29f7126eafd85419ecec51496ac706163afa8a972dc6eddc96cdcd7ac85eb24ddbaa7b2b15564855b14c136ca1aaaacad2a2b266e4de5aa08b8962b0af4db1629baeec56e8438af57155abac6b70c5b9cdda72f) (br 111 (k 7 16 0x979465859d9eaf497a8eaf256a7a5e6bd24a39af3b30654d4748eb258d431174735e5e1e48f9ecb435c896edad67d62518dd586b297a7a27aacb2291a5e770ec6322c5890280a829f27b5396d5c104551934558949256ea4ed9d6052dac8b1585019ece425d4f2dd2b51d86156d35c92f5e943679aefd1625c9a66a8b1564dd6199e4ed9309) (br 105 (k 8 17 0x2dea31dc6769d7f0a0a5b59c58fb5672ead8fd516ea9eafecfd5cd70aeced41147454e6ea27296accc92f4b99e8ba916adac4c935451ced4dacd1c5fd579da8b4f1492f6722ae3d96eb15668a2c66a96a829ec8c96858cb509302c9d145ece70655cbd1615ea76abd15394b67a0857ed5c9da035d2ae9dd153932222d632daccdc58a8227a44b6a9168581166b15065a12657d756f1bab0aa459ac491152c0d068b2f) (br 87 (k 7 14 0x5dd2f4ed471aa58535186b128ca29567dcf4469f6db9b9092b2c3356461fa7d946c53565e25e8f5718a678c98b651b14db156cfabe1ca2a12619aa4dcb5234fb6ddec9c93b55d474be5a4e53b55df763) (br 171 (br 69 (k 6 13 0x428ef3754d474bc5550abd94924cdd50480ae2a0cb686a989ca5b4354f2e7da9e2ccd73ee8e30c873564697) (br 63 (k 4 7 0x80af35921c9dcf45ab6ca1a6e97943a2a12a3) (k 8 19 0x3ba8649d754716254cb56f21442c24a9a76a3ce450d392733748cee5d53d9d8fb37523498b142880a86db4f5592f6a19269da46514b938ac65a26e5850bab1225ae4d6328ea3524679ab3b2469316a30902c09a6120ee3490a4326ea9a8e91e4c589b77b7ea5ca98ee28cc184ecf945baab29e9478f18c3b5ec4b4c933d625a946db54d2e5b28e96ade848fb9c89bb6c6325ad5b76cdb26505b78f27d6b5ed531aa6b99f3b2872351ca9bec27cee4990a96a137353d2e67))) (k 5 8 0x9dafe69276772146aa4c9c9fabd155afaa6a1a5e3268f2d)))))))
(br 147
(br 128 (k 6 11 0x16e56843b4df652e5a566829ed5c5889d576b234e7b39122142b12bd9e5a9723ed2d6083ba5add2d586df26e91a9617afb34d232867a2bb5917aabcf672d5182a096a6c9ab2f) (k 8 17 0x58aa335515094e4c787659965b3a064a5351fd455857f0ee678cedfc67e2f1eb3d5dbe15b094d69a246d3324db31535978abcb5616a94148caf0af9199d2ae5a55d2e4b4856eb0c6e942db206a095e2c65acf355fa18b56df6aed5c91d14fd9ccf4316824b94255cdfaf850bf4dfa597a6a84b97473968a2ab673595a6648d5918df575099c85e9a7573245b9932f192df1723655196a7a84b5455d4d9697262b04a68b72c5429e913397dd24ce8bd2e4c3568b92f494b02b716e7ba689ea9ab7429294f4c0ae24f56f4d4c89e861cd509abadec22e4c55154130b290979aa8b61608a6abb49615454f47dabb61425aa2bcb12d4a096ac536cd92929aa5ac12e45ab54bd7e86dab4b1524a2aae7ecf673371866a9373ed419a8a0bf4a4d365a27a9abf4d5848ba962ad524a2cf6732b))
(br 149
(br 129 (k 6 9 0x14ea7a133713d679726b9b34113d59d9e2c4976b8df1bc8d2d5ab2d17add2824296e6a8b3962df3054396a5e52672c9) (br 111 (k 7 12 0x4f501524af94a6b450dd30cc194cfc324bd539652f56e4ef0e6bce461a762dcaf2c59e6a8a14ed930930e9fa8e2dfa72bebfe5d87c1943192679866bd7c80cfca0d1e7a16e5c9aa608c1b4a8b9735d47ac8c30fda0ad26d0ac54541a6ad6831aa609ae6798655d7ecf2d) (br 159 (br 87 (k 5 10 0x2c464d7b9b8735ef0ea3daca3a3c9e962b70ab3ee7242adea328f2f) (br 63 (k 4 8 0x33cc15d47ea9b6729a96d64679933d4bcdb) (k 8 19 0x29c5391e67aa56f14e8516a4e6ea40539ac9394a562314c36d9491867dcb67a970db4f6c62a426509548c4892d49d92fb725e84e056f19296a146097a5bce5462764997aa3bd8dc19262a8d2e28eb3a8d1e192974bd6755986430a32126aa727ee5d2ec3ace306b3a8cab2de6e28e8e4f1094e56e3799e625475390a5e5095d496d64b136c7dcf52e5b0cf5489eb78c133cc52f6c34b99c192834dc64a5c8f518c93754e6d98673))) (k 6 10 0x5055f30f233ed2d187b596ebba5e2129ca5a4e5f6b71f6871f63ecc99c8c92f4ad3990aa712d61ebebba5d4763))))
(br 150 (k 8 19 0x10157d3b25e4fdf7491f6448b536d7235cc336e022c54b36d2f57eaa19d972dca7172976ed0c4fca334e024495a3e9ba3ed724bc4e5a6a33f41ce92c1ca95d375490fe57b0f8e404a1a737129281b077a16a61d5caecfd03d989ca8697c054937555d48b92b4a59a7013770229e773728a529724bcfd489022946b986b912a80987455893b2e6833d25eb7aa69face808b721cd3296d759e7a55d4b1aeabb7c19b6de96c327cb3aba2e8723) (br 151 (k 5 9 0x13f50cfd272c3cdc9fcf50126e4fd4b37dba0df2468a9fa733d69840696305bf450ee53cfdf729) (k 8 17 0x135504acd1452c8b37e922c66aa0d0ca0a8a6a95756982bf93fa1cdc9b9379abf412b55a1a6e37caf4fcd35d54ba4ce45169228b71206ca0c550a83655cdfa9acf421c9552e72a0a7b010c52e497a5955a09553164628c6c97b4b14e5baaab12ce53b6dba2dccf31455d435ccbd4eec2516e2dd27657a07412ae45a825069a2e5be9c8bd53539a78df9db4c50545b2a725eae7239e8629bb4b4ed230b16ea8291d0e9212e6fd0cc10a730e8634dbe60cfd397d869941679826dcfc3b93b9cd2c5a9665b9b66b986276fb2d5834580862cfc2beae6c8a9157b3c047d3167eb70c534cd75bc0c4d67e81d0c17262d367ea8a6a31501aeb049eace2c4db4f67e286bca5c73234dd2d48ba5941234b58185a99caea7b8569bf4a0abaaa95d809572f5039ece66f29)))))))
(br 129
(br 142 (k 8 17 0xc118b252921f54349d72628a1ac499a4f613064a2ac3f6c6a8cad4f54c95a7b275fd7c35ca153ec22676142459cb925d5b35ec3432136d53d8a2bb4337cc9a495d53d332d4c9535392eea3cbc5aa66b7147649aedf988bf37e7b4b14b6f85c98b294e53da193d97a4e156b735c389232753c9ecfd2f162baa5f699294b4e54316ab749451e972f98b4c5e83392e53d0d4629cb553d3397891205310bd9390e53a3c25d62358f254d4f43a5e40a645390ea3928b1264a52bcb32d431ae45392b4cd25468febd25e43b4dbedd06dde68697a9e37d4d0a752ed6ae9bf43a48a1b7d394bdba14751d0cb71a66d99efd1fa6f96f4d4e6632d) (k 8 14 0x7b26e6e99adc16ebf34e7a1b6bf34e9b434e427ab96999edf1565b93d69a62535926eaaa16f4f6bf5716298e1cb0a635529e7629ac94f4dd998c9254b118add4f67e0e2c5354d713a56ac455916ad9aa5bafc5597f911562c67699ab75916240922c8cf66f252726f8811c5294ec48a529ae4440e045f992b192cac34d3726e991a66ea3e4a2fc648f695cdc5db4d6e17edd2e4bb364c5569492be6dc95ab27))
(br 132
(br 145
(br 146 (k 7 19 0x20464ca9ab8e69fa661fabeadaaeb3f5710f974dcb7698b76f9764ccaf24d496195764d3f4cc9faae99a14936b93b648974cc8b34c4cd0b491a6930a9629be5d9a6afc8ac49d869d5c932bd3b5890359057ead935ec6a9ba64a2eae15bab9dc932bd3b69976bf) (k 8 18 0x974fd2715553d490eed6558dd5b45b53e96314dd2fcc935df6364629926c97e971cc94abe2d8b355b4c4a9fe865dadc619ba266579a65fb745895ec0cc4699bb495b8dd56ce4569522857259898d2d591323aa525595ab14858635d764845cd0c90cc4bb698fb2146eaaaa11bb3b64b7c545455058a2aec52b6da19cbf49dba2e4714ec52eaeb9a76c50af69afcdf085ab95ec3071c8b6416ad3364c3a58af5fb766237c908b6b4cc5365623654a52d2161cc6b61b261d5ca5adc55ae37757d6726aa0d0eaa2fc6e9b25fcc69e10a50ae456eae2bee6c54ec9dab2df2b2dd3644b95b2bda6bf9b8b718a61aec6cd2c316ca6ea766ccfcdf95bf4c8a821c541a495a2fc955ca4208b34cbb2bcc6168af28a76bf15a3ac8662d5))
(br 146
(br 164 (k 6 15 0x4c5434ec186629772750d334fd3b589aa194515a5755cbecaea9a5fd5428e93a66bea353d475625c9aad315a4f4a32fcd32e5222dec52fec2dd) (br 157 (k 7 13 0x354a327aa68b13151a5ab4c57eba4ea7aa6b245c4e248902c0a624c70edd28e9f9435753f938d327aaec9cc5c3aae324938e657b6d592fd3daf93d24c64a1736fb0fb58902c0a4234d4326a9f53c4bad6ae3f54353da437eae58ac6a2a4e2b4af49d7e5c4b1586b2274ad3f64228b21193619ecdc2ff1a28efd26b5d2b5624a4fd15d2eb2a3685d7eac6e24fc49dd4bf36e622fc61206c355) (br 73 (k 5 13 0x18a588c327a90b14d57d84c58adb2c33d6ecfcbf34c51d614ad314e53d4fd354754d2bdf727) (br 87 (k 6 12 0x6dbec55da6619552fd3d56521adcdc6e97b37c7dd5e6f5326f4727e9b95f5f53727b7355eb6a9c9c61890e3da649d395a828d8b8f36df66e855cdcdb374d33eeaf3309749e6e7d9ba5f93f487032b) (k 8 19 0x56c9cb26b7ccc56e6f4351cbea6e3ed8bb9a865ceb727162adb0690cfcada86a3a7f8126aa6a52ad95f4a54d4d6661f733a9a9e56c98cce86a3855ab73718afb37458b4e4e2ad7b56cdb554dd186fb9fa14ad8fb5cd5b9ba86a389f2dca3998d59f92956c69ccd5353caea7b4351c649a66ec9c4f68654cfd0a151739bab6252adcde86a38db3ee669f8fb54d3d4a55b1a73353d4351c7d9ba69c9c6dcfd0a23266a9a9ea3a7e49d7354d4351d334fdf6bdab649db6312669c9334fcb37d93553547ad93fb59b61726f99e61aac2c52162986fb2bea3a9ac914698b74588e298a86a3a4ed3428fcbda86a9ab62e2fb56ee6635295eca6d6e6e3ec8b34e6636e7e4d2b6a1a8e49d3999a7e6d9434f55b4fcbda52adcdc44a9e9cccd0a5b0fb5ce6eada86a392199a7e19ead3150a69)))))
(br 142 (k 7 16 0x2a2b0a4f3d4dd4914d5093d2c5b252e921b34b525812be9b9379f9a697575462ccc90b8d95ba3756153542c09b2a4a6eb74289fa5d331fcd328d1e26e959baa896f49292d730c5b96a61962d94cd0c2dd3f508d09633d56eca16f374fcdda4ce49e9f66993d6e8cf34ca537469a48cf57926df1434fd354e6922926c95e2e4afb4cad7e52d6a142a4b14df33ca4b666e15ec09b337296acd25a6fd) (br 144 (k 7 15 0x15667cf54f4c44d56da5b033749d3f13d2b56199ab61f73334e9ea3a4e0c356c9e629dd342ad3b6998629a8529aa127b3b6491a1b133b0ab79273d2356226ecf2e4bb30d5adf0b293f4b4ecb2cfd6955aaa4eda65ccaf5f85c94151d8a5fa84cf1a48519e5fabc584cf9ecee6e34cbf2ae99d55379885f956a0d953b95bf45ca9a5694d2b662d5) (br 149 (k 7 15 0x141b2a77392969b9865c9764f592df262d54d4508509494d5416c95e1624d0cd85bf96f5f5f898d056a4c4c327ad92e4bf5f5ba2ea98ac2a1d249ab6696314d59bbf437d396e9fa3f4619725db7d5e27efd2bd264fcdf9d8bf4f48d2b49bbf5b329) (br 152 (k 7 15 0x2965a82e6badd9d8a5d758d6166e1a77599bf4a5a669b9579dd0c36e674d26e33cb92ee76df0bf679866c8abd2d734cd535b8a6962a9ade869c94d0d9284b952696a1afc2e4a1a5ad45269657d53b9b749e9475269699aa7411b262cddfa1fb4b2d47dae69ba8254696a1afca5a82db6a8569fab14f4abaf67ed2dbf27) (k 8 15 0x10a375b234cdf9dd0c071206ca6ca8adda1cfc52eba42b0a2fd57a6a6a28757aa81c4ab244b15fab4aaa82c56c85cb7cfd4d4bf9dcdc56d4babae66c85dd049137cb19da86172629b230b74fb684b19fcf41be489635d5c5515366e2bb379c933a096d3166a5353314d5b8a6b2246a54b96a9befba4941574a58fd35683655449bce4376cb2917536e82a5d36863645cd4b2feabab8e6b71862967dca559534735bd0c2e4c33252233cb72e45bb24c3ab9a76443f9cf1adf1ba645655597e5053738854b7439d05a130937408cf2dcb9488bf2ccb74dcdf374b9315422853758bf4aba86526667e95e3f4b1b2ce67b27)))))))
(br 142
(br 158 (br 146 (k 6 13 0x49c2556228a93ac58a5cb3aaf0b9da575516e2308c550d4558ac218aa1ac67e5c56193a72bd162a2ae2b08916354593a7349) (k 8 16 0x53ccc38ebfa9e67177592436f998b7ae2dd34d4b9f8fb939274a53f9b94f1926987a308e73354499d2c4cd3fb8aa3451f727a19270c9284bd99d0ec2b71326183995e5dccc5da9c52b0c6e8b121d429914298e7493a3db212a6e97653ccc649bafb162c3b2869a97372d6a79873f5447dac727127a2a569252c6255fb29b2a8ccd4750d3f51ce458d5110add4e5322a32312769dcc699b78f1a655b646cb245bb0e93b766653a6e2ec3fa8b272d2b0aa2a995f334e5f61769cae733a7cbcb0a624d64234cfb29cc91313c845b4c49cf2fb3892229d927d065145a64dd3f49d2164ae499a7e93931b28abb9b757a30ccf1f6559babd498b92cc49cb76e8fabd2ec6e956c333d5e193515c49cb3a42ac4a2d847129a93ae692df)) (br 146 (k 8 17 0xb751da73f48c7dc9cb986dd36664ce8e51dfa038da58abcac45ab068a1624a946c51624a9b7794c67e16260d1460a4f4d51d3f4c77229b3349c48d8258d149ba473fd594d4d5534fd6958cfd49c38b4260d173a9cabc93ac66ea7e7ea462c4692049119e89304a2a7ec513f4e56248a62dd57e044e6626085655da1a8f331be5dd1491a6f3f1a73926e7dc9d624c54549c913046ea467dac4d64e52716248a6260d6428eb1999819ce44a7a8e98a7375438b750c5898251ec33326efd2473f1bb279794357d3708f306b2baa5e5dccc69a6f3f16afd30339518d358d3949d7ebd286af97b918adb74ab34ca196f23246951a691cbcdb9f81925c97a60a446d588c5979b6fb182bf07348b7aa2b22d304caf562c8ac2dd9386dc9c4ff065fc8e7234dfb49) (br 152 (k 8 16 0x629469096f57cd94b697334dc15d5395d5aa8e7ea5851dd49b937aed645b9aeada6f4b36e674314399d847d8fba594352e7e5945db666634d3f53ca79f74b50cb2858d6e7ea5cdc675b2b2ccd6f39272b7abaa88545352de42fb26e9cad54f576962d4a79fcbcb3a4251c43d64b12469bc84c7b034b10a374e29bcfc5da97395e92f50ca5cfd26172b52a6978b199a72dd5794b4bc368fe6ece6922b39d6c4a5a42a1e249fa47391215c97a5ad365adf052b5dbe61a56469429987d22c1f4f2df0d751ee733698a12f4af5a85ccaf69ccca14acb5af85ad2caf29657a432b5f95d5ed214fc142529625ca8f6b45a9e5ad2c57b7c5e942c78a16ccce6e52d71525792bec4b0ac086fd46f2a4a9b2b27ea3d0c53e9657a7e6fa86bccdcaf87dacae2646a333969810834dd16998fad916ac515e5ba66c31a644b7e46fd) (br 125 (k 8 17 0x1bea69459cb049d08552d2260b244b6f648ac42664e3049928e72a6a841fd926d94661932162c96fa245e8428da52b24b52ec5b946bd2fc5f97ad736c649ae3a93330b1ac150851d952f5cd8f3ed849ba56284af2f64e2f666624c4d0e5a49c994845e99257b7ef237cbda5ec689937d2327a4ae425ea15b93257893add435886f9a4772bc935a89790e3c962df214438f258a6499a8cb75e8d34cc93a6499a8d726d8a2b7d4b2dca3143334e5920fe57add86dd12152e6659e6e5154748d374cd82524bd4c9335254648ed6292a7a6a28e434b34c3f945a4c9c57ac3339785b97a428b74ca5f2734c9ba8c5ecce86c5) (br 149 (k 8 15 0x49d62b0b7d4d4bcfd122342a8cb5232fd824c9435ad614bd624e8a5d0cb35e592950a1d9581a5893a9d4b29a9796f4f26692a114b49942bc95e50d273f692292fd50d4d1be7e94258a437996ae4908c39b2b54cd8257ed6918a7cdcbf0a1a5ad5237e8a4d2d23a1852d23579b2b553e5ec51274cc999c46128467ac5615b8245463c90e58af42e4c3b3966af19d5b6a258cb452e8659d25be2925a94f3f52c57b7e5edd) (br 164 (k 7 14 0x49cdb14f265fa36d672de722f296e0d5959dbf631fa9c9ae30d8a12fa7e0d434b27297c8c26ea359d2f08f25f074b5bd63296306b2d2e6e91a2ed63f4c11236297299ae84bcfd6f575275383fadc3252a55b04fd618cf30c588c248a9ab08e2c92f496b0434cca96992b92a25894548b75bf43) (k 8 15 0x1bea9dad4d07eac4bf36e5a5e943430c17ea5ea68a8b12545891d5832d0c258af4a1a1db452e875b1425e94baf8af2f42d4b7699432d696938b11d4c1224cf4c94ebc8aca97655ce66a19bd84ac97e16599d85822c250ccc992d5fa2d55d5165e3026cacb5d0a34cde491856e8a7e973615e5426cad44997ac3142469a6648a12f6c2bccce86c52b2a5a9a2ce7128e99a86729784cd45292962667e9194b97dac5bb0c162b729ee2949659c85ed2d2da8ccc5f84b8e73f5453351de4698ab22d4b5e89a3492f4992d565296150adfa1894a4e9cabebd25ea124cb1945a58df9394b36e6737b08a59672cd6f39127214d31fd6f431b291a6f2fadb7450a8650d8a50cdfbc8df0ab5b9be91a5f436e9652caa14bd8f24ec34f)))))))
(br 168 (k 7 13 0x16d24e5d92d2f56d6094757099a76adbecbf4b5834d17e4e8af4dd232acb51f696a465aaecb716ebf6c85bbecab2fdaf2f2fab293a25eb2a8f555e9239ea9ad50af4b5a66184cbec0daad821f56d4b56a13248972d32d5aadf) (br 105 (k 7 15 0xbb1f72725c9e97b3913349d6eb0a3c4dcfb4cd3b9ca8d4d17a4fd2666cb5dce7654d355356e2f4b7388934ed2d3d8975192747c9424b374cd23be89ba62a7d1539122c6c953a5a45da73555f58d267755957a273332976b2d3259e9334ee9ad50af4ed329692d5b85095f3d12b9d12b8d1423d2677d17450a349331292cb56208d50932b329ab90d6b72edaa4cca10fa9d91b6d4b56adf) (k 8 14 0xc197d556112b4edf62f56ba5d34609772525acf1565999e5db7d2316a2e4bb35cb5aa6a77d965495454a66e9d861c965a91836c5e956d79fbecbbd2d2d48eda9b12f2ae964ed7e1426cdf4b0ab49d4f66e25e56b646bae4b52ccbf30df65b5554bd4d968d54e647350a6a529acce5a1af2d97a564ac9fa6c972a77b4d66e4ac96cdc55e669bb5cbd30df65f957176d730c2ed3d5eb5646b716d2f6c2a2a6a55a5e55d252ae9dd142d55a55b1b652f53d2866e2dcc152d7e2ecc12f49aa52c32da2e91a56b7df62cac126a99b552f5d56d4f64727)))))))))
  · exact (br 151
(br 129
(k 7 15 0x99304d336d5e1a69928cc9438c14793e244a528e94ad4a692543b241ff222ad924fae4bb262929429e93ede96abd304274e2609025c95ec518adb5b851551bba4e4e50eb728c5b9b660a3d7e2a2890fb61193254f41fcb764ae49295198a7abd0a75e96257966325725ab7469c8753898a1eee2bd775b97753e8ed324a5cb05bf1d)
(br 133 (br 107 (k 8 15 0x2e45153b90aa2aea5a9c8a7ab641943214b460a5b1913b90a8b25a58a29434b4e726af02dd06772ac930ec55a2c90a732b0c12d9324696edb57d5c36c77578af589aa13294abd72628b9559a353ca7e3c91a9f675bc9c1a4a14f94a10e56a2c2b558b0d154b49c4952691c857a1732149d4b4e5622f4ab2b4934e5aa24fb724e23e3d4f28a0da9f6702635856d59063da7d2b5b927485454e4af0c6dba4c3d92641add82df1252868a93a422429f13d2b5b8bd13c9f57850adc89588932bc53eced1a56b75c83793e992bd8ad3) (k 8 16 0x14a43aaca32522d4ab2b4b136c48b245090a48b04bd9385ec9d0ea710e519a62f52d1434526a0fd4151d35a4a0236e4b2753ae45c9a69f10e51539c5945bb9572954ba786ab2262a465c92252d9c52722a7a463b247a312224521698dd3facc7736e4eb7050acd3f5293e5496226572515275b893add3f276a32b58a16e93b4d4f4ed7a4ada34fc9f6f84719ca753c2394e8b4acb71629b96ec52cd825154f27a92c9db62b44052593a6ec124a50946d3315b2af)) (br 130 (k 8 17 0x6049923cb71ba6cabcb91456fa7e9cb5c5f8bf52972515ae3755f311ba5e96e6985eb4cc9988d317e5a9b23f9a6af9d8d32ecbf3257237c2a2df2bd7d175235e972711725dcd46fa965d9465cadc1ccbb5cb4daf2128a809ae5cca42ee86605a637cbb65c6fd0cc0a42d3a286b9bb494f46b9925d9a64aa7721a8aba253494ed810b76b99321a586fafc5bb5c4a9bad39c8d337e5a2f45ea76dd324a12e6671d17a5f82ad315b44fb4cbb9faf5ae5282f4bb9f942d75793152d5d17b6d5c86a9af3f52e768e8c92853b3566719) (br 142 (k 6 10 0x142bd36cc9192699b6cfa4464b1acf9fc5f87d2956e23d5eb5173579471926294260e3ca892250e757a56d534f5519dccc2f4a12d56e519516b9b61c461254812d5be37c9db5d832d) (br 140 (br 152 (k 5 10 0x28d3b36cd71b6af2145b4489af3d5e95664b7c9eb545b96a3faae2447f166add5e7b2726b21) (br 147 (k 8 17 0xc11724e93fbed84656c2636bf411013157b592a29485baf4ce9666dabca199891b22b72873e189215615e956df23c50646b7c68bd2856a524af3f94952d41304a0982c5abd74143330a1276939f13b57aedd41fd57644b5b0ab227448a4b8d1fd57aedb4152df36cd31a66d93b64e3453e7d22524a114abd4ee662b699d2457cecfe305013079115e6be9eaf3d142304db488fe284c140469ee73d5453b16f4bab98d52d6b2d) (k 8 17 0x2f4a5c9575266a8d75350c1c6912a8cb44f54256692169acccd255e8b9ddc566e6306933328eba24d5f67c7b2ac9ea6abbcceae55d55a88aeb3e92af53355e96274566aaa8af6422f4a1484b48cac15465a5cd49574a8a9692af452d594957a9ac84c6aa32dca8a34cd59112aad5d5152c5ec852dc589aabadf2525b27460d7b214b702d725a17238e447327c24ca55e9765c89336ce61b6af2ac434d4bb918a334cbf4fcfdae17a9694260b5e436d0d73255514a64ccca0c857a6359d4e98dba8d755c6bd56da2ae3b90edf1aa5f982d796831666af35d575467b3b))) (k 6 13 0x5889ba35825a94f3057a515763f8bd5b8bf2d4b79aabc60857aecbd2fdb26ec9c2dd824f9b65eae43883a8c6b9274bb9a85d2667d274bd5b89d2f64ed7))))))
(br 111
(br 145
(br 133 (k 7 14 0x15790962b916e4fd3c565459695917b212c4c1162b912d5ca5c5b562acb1eae4e4abaf9575169ed70d75b8855c8772858e6ac24a78b121c4fada7a51d4f5b8b753dae2c5214f58f27093aba4eaf88cc84b160893b5d7aaf) (br 130 (k 7 14 0x13716e5257e649ba63d142deaf331395d581508a917b452af394b66231cbd2fe76a514234926558ad6396e6e9762edaa16e63976dd13b6eabb5564c24649764f57e638c79ba331d08d275194f8a1274498c6a52f4ab5f84b922bf5887d26ead4658e1fd194fd475d8931425e81b49956d5d7f49dec2713c15a7c4c5551f519ab93e775bb5c57c94a7aa92dd195e96627ed75d96a21c932ad7eaf) (k 8 19 0x5e8b9b295ebf17ebaa1c50cd74ed3117a9dae4af17aaed657e276afafeeb450919395e9513b50e4eb7a8f3d1751ae93e457e4a860942d717a93abe7b3f10e4aa7b3314393ade304a298e9adb48d2daaaa626390abdabc84a1a6a10a3694264afa5ec849dafc4d69ebbadeafa7f595c94f2fd5e276a4d653f2f6c995931e7e9dafcbba773d484a896e9a9554f6864fcc7b5d3c16fab24d935ecbb5f57e2b4bf3c8a52dd2a2b4935f4c12f6435727b376b860a3264a5431eb28715b4ed5f55e92a78c7a18932f4af8c95abf16d8cc84282a55b6eaaccf64f1525653d59a4a6e9e8bac9d338cc74b1125524a1ac8acaacac942b72ed925c8ad565aa2858e2b4a1142b9156c92cc578ee50aec3b88d50b1d6209d2dcd5a49dc98a4a56a4c4995654abc38a7256a8439ced7e285311729d97663ab4c93764309)))
(br 133
(br 147 (k 8 17 0x2c4af29a4c8f252a52b70792554b529622c55e24c7912640c84b1558932423b63c94a9a4f4ad6ec114a4f4b116f216baf45295648b74292ba93636a1c1d89e95aad4d4a56e4b52b5685593687343595d54b5c94b5e96ad514a27a92a4d7a2bd7216a4f0eda34e4244b52f49a4e4912d4f2949dc536ce2f6aea7a8f2b5bb4c52a925c9425e895294792c556295162ad1e244a5498ab4d9092e5a65bb244288752c5b9ac6b982b1a48c8a727d0a15290e5b9630113b5290e5896f592af2d9e8b114e64af44dade4a0a10fcf2909622e45f43a2c771fc2b87ea710e8f16290ace2790e7b2deb6c7) (k 8 18 0x14b28a64ced3924aa9c55190bd2c5ae84cac564bd324a5638528d651b1f1ea98b92bc5e9354ed59968acade7290b5caca425ee7acfd146b902569565cabe9d9aa67d3b64c265658cb14ec5e98e5bb5c225ae911254859263c242de5696a96860c9a2a832528a8494b3d4e53b1aea2cd4aca772d1ae57a5ac7a7719a5d5c9da1295835e57635145ea1d4b17a555733b244455419da8aa5a942dda74ecc995c26af671924a515528356764d95660a5c9f24294b1c13e42324bd51a9c4b94ec492b455c858b04b92f55e1925696321524af2e5391572b4a4d584cfc324b784a029f8bd16e5c98f094e64a4ed590b1565496b97325968a2a96c8ab2b913d5665a82b5e33470b91565bb04dd34c5baf4c9908c7abd492129cced3f94a8e242b916a6097a64aacd314221cab536aea497ab70a693294adda65a9825eabe574f))
(br 163
(br 130 (k 6 11 0x20699cc4d709cb24d781a8a9b8a6cc5671ba5d9a7434dc95466671d0bd98ada4acb431e769b8c740e5309) (k 8 18 0x6b8bf4f63a94ace52d1d9a86a93edbae49b4765a2922ba1d5f4742a4a13550e4996ebf2b2951422fcb3498c72ce7663c50b1cb35bd2c2ecbf31d0e379574996f3d93849a7727a19354b5591ae4da4c2e6964aab29f9f8993242855759559a2acea592596a1cb296a9694b93ade562ff454748eb1f892554318280892af57d476c24c4d74eeaea1d644b56555cc62ee9f2ce774b99c645989f2dc875c8ac94e9eaf45b96143ae4c16b93d98843936379262b3434f94d5bb24a1a56d30b7295721a65bae5624f57ad712a9e972c18ec0c59e929e822c639a64b438f6a11228518e59cec5ed7e649669393a7e35e069b8a1524a6a4e6255d3b2929dc7656192349aa4fcec5b9929b93e9da145b99259a769fa4e4a3549f1a4931aa4692549afcc70b116cb75c9a66ac0e5309))
(br 91
(br 147 (k 8 18 0x141283650a1625259ecd54d634afb2a24b5f9aae2a6de455caf526be5dd45292be4a84a692a0d7d7e57db3b382ed5d4953d2d9ec54b29658a96b211264f52d8ac74af8874f4bf9aa4294c044f5774749e97f29566ca52d3dd3899475290c63ca535f12b318f649e9cba57caf4a56b190c7566caa884aabf494962a90a3a2fd21809596dcc759c4aeb2b397f5f8ce6c6cc5ea9b9b24cee20c9b63af6465664ad735ec59e924aa7b15494bdc054b27a94a97190fb1dafe3c50aaea495e949672ccc7bb8872fd492e4950baa7cf62a26aafc25392d64a454b5908c725321808e1975656b5293235f2d63383) (k 8 16 0x145928952e63a2e6335f13d6b9aa6e98e284bd55d53426429682e4c934e0627b03a995f09404bd4b64a1354b60a51a7a90ad6d7242b913d9aa53098a84aabf0529264c263b3705352b4f8aa0281a3a53d5790a322b263535b6b5c4095b0916320e2b4f4c4a8ad22e62aa5a1240a631d292a0aa2a5a6319af82f4afaf96357e9f152bf0351501213254846bc670626b4f474508d32ad5f09406a72b04b2b26366dae564a35c84f57a57c152d40e3a13d58ebe9bc564a595055cd0155e421ae631e44dab614e92cf54b28dae5654b255721af0316abd8e95f5f8c8535438e8af4052598d7c4563b4fc782be9e8ec56a733))
(br 79 (k 7 16 0x137262808b9324c72349d2f4a5cb6322eb1940e4a4862a84921405034b4cf92a9ea431549450e0b1d9b9214b5294742f52d8ca024653534e2a84cfece19231e125cc85334b50140c64a6e63a131d28635ea29aa0669a6715a7cec17664973358a8b999a6227b3b4dc9dc25034064a4ed0945482ccca19af038e9875bd6323a5d9722e57a6a95e6bccc2ce774b266a5d0c57c553f0872e4af6bc0e335f) (br 73 (k 7 16 0xaf2949b0fd4e20321456ee2f4b1594c14e5ae848d72bc57a5b0540ca5424b6a6a51a8715ab92542435e7e59c86de4b52915e4dc8509b3a3a17e5998264c64a51931d0bf26caf399a7150b34fd7e49593099386b9a7012cc3266b1542481966b39af1da7cecc4b3eb7aae23a84d3d2981a96485154267f53) (br 67 (k 8 17 0x214af24ea12f5454042064f1915e5ec7493a525ea028ea8b4f40c47503649af331ae296bf6385c98f5917263cd45ca12c9296ae35c958ee204c94494a0efa72ed5cc71cf1e4948ece463863606b26494b57c39572bec713d8f079296af2bbf85298c6397a4754a4652564d7eee4cd2b4651d0b931cbd326328494a46480cd62b57b38d5324c712b505726254da49575367b1522b251568ac846498e8ac745e98e1578164c6501938baa72a6aaf1518e5e9929ac74589565e99321a7cec61d895b499a628ea4b5f9d93b26684d3e0630252ceeaea589dc55254851d4065753) (br 169 (k 6 10 0x92a133f5bd6707e2bcdd1d1665fd7c406422f4b92be2a40e3a324d72bcb32ee12ab0649ae579666097b3722a5fcfd566f) (br 175 (k 7 16 0x4f4992f42e4a535d462f57e4a8739ec55014746bc0c94a622fc813263b051625c9aa6991d234d52c57f0903cc9d434ed7e29d2a5189b35c4894a4e95b2e45729d425787f9dafc6497e9528e2a8092735d158e864a153b0b12e4bb93a769ba84af84a06ab) (br 55 (k 5 11 0x57cdd0315614aaeacc9b35699ac62fc8e9caad4b9395149c44aae6f3b09b9b9192267777) (k 8 18 0x34f2b53c9acdd4317e819425797a4d4d319cc724a9b295090955ca1252d5c9a95240da7371669f9564dc9cf6304d52fc5fdad3524e4db24a5092d8d039a95269aa20da4cae44cb5ca5ab89b69cbf2ae4e4145a98e58d6463cd41f53684b248aa967e7b1f8bf26659a06ab4fc9655d6b5bd7f2433f4dd4b04cae509296aea1a9669cc7b7ae631cd752d575ce7e938fc90d3cc73b15e6ba9ea1a6e55c58d64a51a65f98e6bcd42e4af35e32a189652a6aab2a255cdc55c9d4f9d9092bca550d4b1512ae7657cdc81a869dd3c575665595f27c195c539aeb3a9ea18939ac971fcb51095398e6b891295091528c9a6892d6aeb38c735c1fa9cab2ce4e7b2126b8a5ab85e96a60d5ca735d5614a9aaad4b9395d4f9de3c475099b93f49c891aab526681d3e7777)))))))))))
(br 107
(br 171
(br 133 (k 8 16 0xc322c932dcc734c25a8cd1dbf5dc265822664b8f638fe31ec72ad161625695654c94d53052e2dd3931da68f12e5e91663b7e1b77b52c8ba3aee5b9a62dcff6f029cbd92a2a8f46447c8c2c51e3f638829b6c73f83fc952b69d7c4b9564391e5b890b1ec12dcfe459a74f08f498bd529322f4a556a722ee22ebec12e5b611e4cc955630252c9c91a6f536dd8f13c55a46770ab16cd627cac1ac671dd4d2db6d6eaf) (br 140 (k 7 11 0x9d88f6197b55a472513a5195648d7d1752d5c97a2beab51c875d8874f52752cbf61b54264afd94bd12c639d87b24cbd265219188f57d86c113554d5f95898c0d2d2fe8e2bf5962d635dd47998a595e5fd7c5fd1e4e2bd5f2fe46b7) (br 129 (k 6 16 0x16b3f89e4797eb727ea5a66db17a0872eca352ebeb797ebbcac4acf631b0651cdd335b93b4993f52d3b276bbccd376dc545f83d8fe5f91eb722ebe49857c995351eb736e8f27) (br 130 (k 6 10 0x1393541fe56a7a96a1976b72769b9a69c8c35bc8495a430904b97743568b92f4bb6a835956498509dd06af2fd6f23) (br 128 (k 6 12 0x1214fc53db6afaa69dccd3114d60a724396f2d2769f93b99c94909262bd5f9dc9c24cc32f5822bd6e2fcdb6aa6e2dd3990c8d47) (k 8 18 0x2ad3f2bca98ee4e5b64395733159535a715f8f6d8af18e57b6cc32aebe2de8f270ad356bea397b4e5911c4a9d849192cac568af31d33928af91f270ab2e5b6b3ab26295a58abd6e25d336ac8c3fa9e16f6b1592b56e57a975f15e3f92edb29e4bb0c2debeb59866dcd6560a32eebf2ba185b69abb8c3afcae7e1fcaf11e1febe5fb0c2bebeab24c5fabe304b72955edb9381e5575f18c8707f4fc8faf8afbbb6e664f5552a3432ab392729e95196a4e99b045ca7ad52eaac9462bca34fe82b89821c673259d82755a9c8bb6a8936096ebf17e5bd9c57956138afbb96e304915c74edb05b92a921aabbabe5bafc96a56f35924a5ba1c36cbf5b91e57cbd609ab7d4de471514b99a5693a46505355dc9ba86bbe0c609865ecec5b5355ba7260c8e2b21))))))
(br 147 (br 106 (k 6 14 0xbf1575f25adb2873b07fc695f1b5472aef61c49da2a671915a9e95950e3236cbfbfa732315f51d3b9e9235fa97012545fd5f36d4e549565694f5c94f23d6e17d7b0b28e9dc0c2e6924c6ca36e0709) (k 8 15 0x4a6466da771540c4f4b1858792c4bfaf9214651d40db642e8e2328ea067b103b2a3b7f9d88c97e58c8c8cb6c5fced4740e86c1119afa16a3a0631eb7a9edb2028cd1c5252d3f91e5fc8e86b71295c95a16f354b6162569ec2e428e95f25adb0db4870231a525dadc56a3e2a14284ade061b65b9425ec55454b46da77214750360d341337f19caf8c13f9ec609a663a3c63a7a6198aad1b627a563bade164c4c52a457ab6128e85ed33515015bd7d3b81ce4afa1642c931b685a8f7b23a84ce4484ad6d97a40ce22ed325dbf84e6765fe8e6d9bc618fe6d8a72f9575f2773f2fcf62bd9f2fd6f4fcce51c7f15abf4fe862334717b5f0b12a5b2a495e499a625ab12b58624d7b0b2ad1e4cd211b62bc7f1e48f85a8f7b0a4a8a8ca83032bcbdaf8af6d8bd85a8e5d20696ce56f25)) (br 167 (k 7 14 0x2669bc550540d2127e82c8ca1c2c8e89d987154c52142d5b39115485a6b1a8e485298588ac2d2b4b696919154e66622b2b51d0148d7648d0ba1adc30d332de2a2ee468e89ea729da6f4b85a06c107f22cbb40c2aebea5a77338a9094ccbb91a16d5) (br 159 (k 8 14 0x4cd2b27aa59866d894b6c6dd7c3fb0e5636c57aae66304d5297259dc54ac93b9c93d6a8db2fd3d928ad17256b54a49b72584c8c9da4653613211259da42949394952191c044e62a0bda1ab6461725e97723425ab0505f8f75f315532ed474cd314ae1214649676bbad69f24a9324a608c16297edb8ac0caf93b27cdb18b3d4847b2fc2752d2ad725d98aa314b4f5215ea3e4a28c7f2744965ab925a9eb0cbd206bb6a84aebecaa52db5ecc32925e95e2fe4b234ed8319) (k 8 14 0x2871d4652531c99dfd2312548efe69c2c8194660a725853b50e324e6124053b92863c952b85dbc49632848b72b48ece4d54b45e98b19819259d82f53b6392e2dda725859335fe469f1466aa0a8ea5691afc858f64d916999565ba0635469aa6b730c63c2d233f8b1314c340c9da5a3da072518e459594ee1684a6642606ad18a6992540d72a30631ec831fd216994681adc4ccbd30e2a84a46d54f91d16d8a9538492d1629ec254585a3a91c9427ab736cab8aa0a262a9a3a94adcab31e1222b4b5ecd35be174d15154d2342d6e699232ad8a27d8e21691adcc73145599ca3cf90bb7ce55f3723ab7a669d882a131d95933267438c9099286388f69c952b858a1b1d33918b7125bdb1c8ea8a84a8c94a2a80a16d30b92dcc12bcd38a94984a8b63213331395365299a564ed3d162439730992c0e6f5f)))))
(br 147
(br 91
(br 140 (k 7 17 0x2fb415255d293155652d4752917e4788f17abf2beee6d9255fd45505753056117ad5af8439325ea3ca497abf2075fa39255c5438e943949745fa4236e8eaca5a94a3a1926aa3cc336c27b7725747abafc6d9fc55d8e3fd7caf2ee9c1fc6d97e90b06c215f772bb5f2fe5fd1eae5bd4736c6da8ebf1fe87650bfbb9b6af94b254db2fe8e35652b512159c59acec9afeae5bc8f2fe8723) (br 129 (k 7 14 0x156bf2bc23eae9ca9a495aa628a6c9592525b64e54d3045db263b5f27a8e9b78f2fecfb1eb7ace36d3d314d3156439a6bfaf95f830a6d5d9f13b7b244b526b1d5f91d17f25378db57ddc2c22fc76be1525ac24d52f4b13051f47) (br 128 (k 6 15 0x264ab5c4bd595292aea1c8c11e3c94a9915ea7a1cbdab84cdfc3fe7d6f53d29304d32ae722f64a2574f5fd6f6ac2d5f17f2fcaf596ee50525af95f2fcafb0655b566a31c61d0e4715) (br 133 (k 8 16 0x53424adb487025fc6e2ac873c8875bcab52a52495674dd6fcf929c79fc2b34963a564acfe27b575cd614952b157305325ed1f1e56d7b25d2b2eb4734ede8f17dab8f26e99255d4d585392725ba486496c2791f4b34d260879aa7ad54e458d346a9a6a523d424848f5ed3ca493592aeab0a7252d3d0a24696a96b034d1624a89b30db7c31b6638fc4aefe4af864acdb282c320cd39b8eea7a1cab2f49a34cad2f4c115a50a92b7ab6c74789e89e3b9b6a7d349ece65218e60956a11a6952b54aaf) (br 142 (k 5 8 0xb91f4a10dba6b153d5d45c9866dd84999b6919714a686595815269a1ba5cd2499a966dabe4b09) (br 144 (k 5 9 0x15f1516f47909bf88aaec8f4a55e284bd5fddcab94257b6cb2afa6ea868aa7323) (k 8 16 0x912be18cab296ae157626c65da675f3f87d3751e24448b4cc51fd7e77034b4c679992253eae25448b6cfe8514ba6932c18d3324c5162c75854d136b0aeebe2fcb5bb8585433fa9abf13550d4d3f8dec76da8434c8f52d7ba3869afd6f19eee932ce9598a20c9b638dd2af414d529535864ac63d3561496ee2e4871426b26cc36dabcbf97e6dabe15e8759c5255f4b282a4a96b3d7c9aa52afafc3b97e9695edb188acdbcbf2bc62d35351265f9495852557ddc4a98a18b3d4dd255850a256925e8ad3149557d7ca497e9695edb2e8a08f3615b4952c2a112b49b29575249aa9aa1cb42f2563f2928f2fcaf13d2fe9a27a7f2edab5fa7c549ca6aa0a8e2bb57a4a9e9b9aa18c6d8eeab26529a185e982b91f4a12b425cc12f4f25da52c54f49eb562b23)))))))
(br 106 (k 8 19 0x17a8cb0d3b42c23d86499564e5292b525858bb80a1295115494bfc650b1bcfe23285dfc3fa16a39ec8cd0e7e0a1bf9fc92a1757afb6cbfa3280885848b3858be3272637861a167f1ccf634cbb47a1c4597655d493652d6d9831b37757d865fd5750e7607b23d895fd6143a87471bca3a4cab14a43b6c4e96ac38c8b92b53d13b55d4a5e9731908b2eeeea38df434e64630c934ecb2a4a9ed1d2380838abaa68824886598ac2891b27d07d4e89d4c4915ac9492a549dab436d4949ae61215b09232932be43cee06bf) (br 95 (k 7 15 0xafa12a6a6a8e95fcdb06c324c30e1249a3a80d1c24caf619236c923638db3145052d6dabe5e9874d0abac8d94b5b7258aa0281ab46d992326324ed4b2c526558de15e8cb6d29bb9194eebea39194b54f233434e6461194a5b691962af2e642276af956324aba1a4b198ea0216aafc7606c1) (br 87 (k 8 17 0x96b0c4f56161972629b25ec2cab9665a972db07161a166c91a49c25031211866997699bf90a1219fb0cbb314ce264bbab8ab48d1f3920281a329186da67154851d40c464ad4550b6da4258d8523bf8c530c9eac25ca428ea068cb6d2333881294932ad5f31d2347836efe5291f0b475039c8b91496195625d492acb96dc546dce49c9632327a508ab48d1e5dc842b258c2d83455234ed270113b57d8655c66aec118a13b499b757608c1158ba304e224cab36ca61b6c13388a9b2c12d5030b54b6168aa12c32f55a152375325e8fc031524d2ae268ac4c9744550bab957159b6ad1b62c49540519ab9a515b0436d322e8db568c12b49a5318655b06858b96dade67c0858d5b9daef7f1b6679f8ac8afa0c9740a6ac32f4375868713f619a69317a49aad1e57d7725) (br 75 (k 6 12 0xdb15a92b1c1bd86559b68586db057f494ad639fc3f8c12c58e5693c5f13b5358e21690a02c79c861a32c7a18c74ed4792cfc2958e698c12653961939919568f1b74f) (k 8 14 0xc32ec29db68096290a3ac709b0f6c9aaea72eebe147bf9933da86a79f8b318e5d8a92acb92ed32a73fc940d637a85161ec4f17d4f0ff434d962598bfa86abced8351d0b03f1be76859fc3cb262792a588ab42c4f254b1abd7d4ec10339763f50d4e818c3364bd2ec84a0285b1d0337880a2a27b1c5355ebea7896b0cd91324694ac73fab430cbb4c8be3d858976132b92ecff25638a719cde12d618a5639fd5aa7a1c15f92a029cb648c8cebd4b5836192615b09305014668e0fec322cc934e16087848878cd1c0d643c5460c650961ddc496128a8878cd7c2b53d9ca924f5754e54d60864a1458b645355b58a969e91a43cb4a5a7a90992bd92c2c4f4b16090e9cc8d8e8f))))))
(br 95 (k 7 16 0x12949557465052b5230af849869892b5349dc552148c61c1436d23579725298f0140d5a1358acecab92ea3c8d010c391a570512e4b4bd61a6225cbd5cc64bb2328ab4c928b98cc0daa192469225e94aaf92617284b54a52b8de24a90c24b92953f3b15e63d7757eae33aceab12b84a022e4a58cd1d4612d9dc642aca59d973150af29676a7c0d833f) (br 159 (k 6 11 0xb946515425312125650985a764cd2d50eae91ab48a93b90a629185895b2327b294c61253d3147947392462933b53e2a8093b48c61ac7438cb0430d4b36e769193b48e121416d93990a973b8aa0325) (br 87 (k 7 15 0x99b595134ca65acce477273955ca3051d1616484b128e128e94b8ac9485986c122aa2a16819214a51547485a528e91d34e2b651a7ab22a8ea4294e7491d252d40e724cd0940463a8aa0a7a53e72a5c2d2d0c3554bd82a12a9c84628c5618c742d2ba7c56ae33f4515a699726e98e62c252128a90a470140c84c551d92863c252d40d0518631e0b1d29e84c5498d5481a5a80ca69ab7) (k 8 19 0x4cc8f2dc5be772527729415011494b48f92a8719047cb5452e49dc264b0b34e5696f57d6e608bdc25514b6872317248a62529368198642d232ccb1adcc3638426869ca9a92b1d2e2b290a7a82b1cb190ea34cd033f8b7a66819867f0fec753884a8c80b4c8486ca93393064692a02858d9474c336d3b8a82fccd632786ca4a9dcf55914936673053fb1c34d2b1a72984a8b031a642d8ea7af88491522b0956d0c8aa028ea12425014c4c36ca5b2515a9294739206294b940c4a607092f91512981a9309b19151425ea5a42b1d364b496a9233d2c7761add3f371354b4b985a7691a0a4c53b4ce12246b1a8ab70b7848b78aa769890995a475f18eafb0c9d85b94ebdabe7f61dbe6f57139304455454269a9c85c9872142431d8691c550bab91d4250ba5884d34d54e557999094855769ade6f4f))))))))
  · exact (br 129
(br 147
(br 140 (k 8 16 0x26daa62adc4996ed70b7305224ac8b6bb3c4cd256a9a61925b4ec8b6783d96ecf19e8f1fd4e2dc8f57a1c11eaf439ac19260a457521d9e156671567eabf675fc8f5788ecccc6adb4126448aea579764dad433c9960d679595b3db164d9756e9531ebd956ad8d721c9724acf2be7635ebe19f433568e33c5d1cd6f3d0a55d9261ae3798a5d89f5f106559fcc8b4e494e61cc5b1fcd52ed6b3f5b85d9bc7f4386097662add2e2e4c9538b707b304995a9929135c87678609aa5a9737f1aa5c99c5592e5096ab757b6c23cbbaa6cfadaf635a565d8c11835323cd55593d64d5b5ecabcac6aaaebe17f7e94da719c19dfb434945fca633977a1b045ab55b62a6a7494b50de9294e2456adb16a37a838b1414451dbb897626bf2b15d3e8c253a4aab5b8abb04a1a4a5ab5676bf) (br 142 (k 7 13 0xab4949b62d4f56c97cf46f5a76453992a9e1115bb66564952b0ab5cd5392ab6aeadd7e24a4ad6ebf5ad7c12f5b92e5fc96bec909955842a57112654e4452e24acf51d2f479114ad5e4952baf897a3d7edd0192b5c3af2aed0e92445bb2d) (br 132 (k 7 13 0x9cc954324a6ca873d06aafd599a8a4a9a9fa729dafe4a1565d942b74e44d450b6cab5bafe7b5f262a185fc954fafb24b294d526862fc5356e3db6e620bf2aeae50add439ed04928bb31622569112b48f578ad36c8f5fb7418b59254b118a69cf56e2d4c5374d5578b76b86aaeea18ceab12525ebe55add7f37) (br 136 (br 155 (k 6 14 0x13319341494deb70d33268245a4a9729c2556e629ae7f1af4f10e5bace6dabc1aeb750db62de569d82b52e46a8a4395edb1b6b72ae4a45843b6caf538c1b6c6754e9ebf) (br 175 (k 6 12 0x1414cc4bd334792fc593bbf8b733ee72559c5155369d3b4d64a99d6cada66858ab4bd0b8099e6bd3ca097b55c97a45595754592d24439625295e6b9494ec2b47d4956e67a774115615d3d7f2b) (k 8 19 0x56495354db2bc578af4e542cf35c6da5c9792e679ae4ac50d652fa0b4c15360db267aad9b4957b156bb15716f5353e6297b6c55d2f92acea4cec9dcac4894ab2aa343a0afc9789796e5fcc52b52495166bc9224dc9682c919269897a45411545f1a4731f59e1facf2ccbd314d35794109136682ad1c48f15a691cc7d2bca55f897d0d2bd285eb3cbf2949b2bf36324c525e52afccfc88a0b3cd32f47721cbb23c971f4489b27eafca50cfa09b6afc38bb324abaf64bd22cf19e97afee6dd2f233e9e26c5fb768617e5d8f6db2dc6dab653f06cf51e6228ab12fd2f8089799faca445fdec36ea6a6ab6acd14b19b697e364b2d))) (k 7 16 0x125404929826dcb44bda6609b74132492a9a6d89cad55d5067e3fcdc272a52c4b92d5a6609926da9c1b497a44b5699820b758a7b37628b72e5b6af12e5088b2ccbd6e86a942b32f5a61bafd25aa9a9ea2a76a08acacdaf62c812dcc99785eb767b2525e60a4a6ac049eca52234c2ce8296cbcb757b3c3f95e254db2c5423f4d55344bc965a23c2551e57adda6d7)))))
(br 107
(br 140
(br 159 (k 8 17 0x26c60d5f06e5652cb6264794153628d3d41576b716b5babe4da567b1051aed64da56a5d1c92a82999322e4a553b6c2566dddd1d9284e97b25a0a6636d1d4c92b53b3c33e56afa8ea98d63d9361ee76294b9355b610563d8357e562d936b751c2ded6afa8e4d9eccf14ebba3a98b6f225d10552ca5e0d470bf9598b6b26d6e57c9b3d89915e6b24a5b1ed9e13299bf499b54548c16795e5f98a5cc95b67313a4c8db5486da0ca120aa5a5d721ac9b579a652c9b1ad7a678a34958a504db1ad3b5fa7c2f4bb53a663f5326a8bd2fdbe89) (br 155 (k 7 14 0xb93049e90643936bd314f73b13b22d7b28ea1d2d3d5e86b1067b22d726297e414a34ecc52fc9b22ebe9f043e6c9e98d836ad534d94b2d8f655d4b15f4741656b72b257a96304d59e8d582c2c5b912304a7378a34f86f41497578a9629722dd255057edb) (br 163 (k 7 12 0x5ac82decbb262db5646456d2e6ce16edf506b282957a5cac4454396959416570b0de678af27d4ebc853af418c9f4b9a6b92cac16fcec262bf9c5012e69652d421e4d633c9f2854633ece57d7921c5b10e62a35b733) (br 171 (k 7 19 0x5053d2ba6f94b1ed7b2ed0b92d0c42d3d2ee86b1ca53127a37e6237e6a1325edec146a5ae52e468f26994e6797e5997a9f27ab69fa5512e41b5e33cbd5f9ae4b3b2ce8297e2975f5ad054c56e498a752c5fa964bc959e85cac9597652d6b4ad9e54e6204b5ae975f1ad3e33c6327e7733) (k 5 10 0x19b50d83a5ad695adc2f6767b1723d9164da7d0b)))))
(br 130 (k 7 13 0x1574fd370b754c9f9e9b646d0c17a4b973434eeae9b86a95eb917a5891ed315eb72ae5bb3e570b4c52d29e5853d224d92ae9da92a7ae66a53456856adca3509126c973359b856d844dd5a5cd55499489ba9c55d393544e6be85a6b375b848ab59f09091424a76794a6aa774f95c5416e51ac489a4972132a6cfc9fa13399e87e8b69fa723f946a79889892a5ca9295bf69e2fc9da7e9eaf5bf1d) (br 95 (k 8 14 0x1b74329e1775f4d5559fc95314dcaf99e494d511eb7948b743867ca54149cac9baf6126df505251bc9f9d8a7caca18acc952b4d6af3b183a5a773f6793755c9baaf4b296bd99f432b24a6124df062cca318dbe55d9f2b5b9371434a54d5b66f250c192a833b13b52e4b3f1ab096dc542be57e775715d5a55f9da8b4f92a724ee621359dd3e5a55c3f8b64892553d09abb3caba4c6fade562f69f1574b54592a82db2dc21ca35bcae6f110a5ad69f36e869d811696afc95099f89309d2053195addbf1d) (br 105 (br 136 (k 4 8 0xb30795e95252d646b31427e6e4c6aeb1) (br 138 (k 3 3 0x13727eb7172df) (br 142 (k 5 8 0x5cb7c2f4b92ce96acbf49dabf250fd50e8e4c492cf55912525d2e7eb7) (k 6 19 0x1374945ba4b2b13d9ca120b592c9321c6f566974f5fc95dbd531beac8df3b1665c843ac53b5ed7c2bd6f3792858c966a535394dd25968afd2c5eb7d3b5dd674de530b)))) (k 7 14 0x6da7aad28caf057b6e2a53caf85b042bc9f4fe4a98a526f894c2e12b12cc53d2b2be1621ca58aae4678df4684996e4bd9c9bb6d5926683889592bf1192a522f49294e4bcdc1729795d1e1650c5ecc44f962b98ecb42dd3b2f66e4450995931998acd1d3717a267474dd4fb389bcc6b2163434cd314ddb7114fe5aa589dccd3f53c51a7ea7cb44ee7a4aa962dd47378a93f57d4f2669fa9f312e63aa1)))))
(br 103
(br 132
(k 8 18 0x9706714ca5dfc5fb2c8f69d2e5dda753cad874cd3b0a5c56726a8b096248d2cb0b22b8923553764a415553767a0b5a59bb254ae633f2726aa9a52e228ea52a4a636709759e569ea769992b4d5294754917723d2e32462afc8f5bc967f5f15959656a09254566a4d5419da7a4ac8f32e62999251654ee2b2b4c45555f95c2c9ea0aa0ca67f570589933b1bb3f92a228e93f94a6250457966dd16e6ab4c5bb24b195b7c376569994d4e63a4f65347)
(br 142
(br 67 (k 6 12 0x2ce3e91f2b54d3b0b3a972b6fb0eae84a9966f9927ec650519258cc667470a3aee632978324e569ea774f0a74153d958c9928b75755128c7f3f6632f) (br 87 (k 6 12 0xb31429ea6295ace1bd354ecee2acdb32d6e4ed2b34d4f3f0a122319998df2529fcce565e67b47082cacfd4ed2e53882cacdb4f68f4f1be52e629ea4b2f) (br 57 (k 6 13 0x3249d1a6c50a71e4c998ad4953749930460a5eaf9bea7c94a3860c967f191833d15b255490d698c954d1963dd0e7e2dd6720b314f65e276a725e9e4654f4c48ccf68e91) (br 52 (k 6 11 0xb39be770d3466ee156be266c66f92f2fadc324b53067e9dace970c15a8b72d4c16f9194c53b99d1ca38ae324b53052f4f) (br 47 (k 6 11 0x2fcab375050c992a629e98ab72ee6713a4c97a60a9c314c12d47226260e943e46549368a69ed1cb9adab09baa4a569e93da3d7c2d4c92f4993054f4f) (br 42 (k 6 12 0x32c92ade7f7709eade7f631314f492a3298dde7e37e56970bbb064b9fd9c9fcec4cc95ddcee31491495314f56f2f2c2a1ab69591950d2b9da7ab1d1c12247aac99284c12d45fac52e315314f68f4f) (k 8 19 0x5396e1aeef3f59cc3ace53cbd4715335650e961f5b649657779f9335854956d434ac574dfa1d8e8e2dc7751c98ac2a4a4a95dde5e370b70bfb2e5f94e3baac6f9ac3eb2cdb4aeee379face2ee538de5f8b09692eafd9cb15d4db2634b4f68e4944c64a9c9f67e59ca797cec54c6e5a495a5d3bcb8713f4d34eca1a7697c387d4952b4ec5cdbab4a0aa7bb895a5d3b1faa7b38dd315494c53da3d3ca792f57ccb59cdf3b89f2cc9323c53d7a6598a589826727677a39b361d6736c92ddc92932aea672f2674737d6e4b)))))))
(br 152 (k 7 19 0xbd7e9be12eaf3f52d2b50d5359455e7f411bea1ceca59436dd1c5196e6d85f65abc3f5228714d5966695895a66afa3a862862fd557ea469e52caa8bd2c68a2dd43aea465f1114b999539fa8e1566d9465396f3f4ad5f050a3af5225a98b290aa9ba914065f25) (k 7 12 0x95a7a99a5a94a4b3f07712e51e5c589b6a79fcec0a336e773f8ca236725696a529e97729cb792a0a4ae2b2f052e5a6dcec414cb52e8b2b2faa4cccb09fa8892d4ce77598ca5e3f56194d1c4b94e25a911fd338aa8e106a5cad3345495cb495a5c4baae2237485a2a972226ea9e4b4f))))
(br 111
(br 142 (k 8 18 0x1772bd8712cbca62a18e625b0ec595e262a1d2c55dac9bbbadd832622ae869e8f64f56f532f2a498b98a573b1661924c91e65a7a608f251aad2e3d89526ca4aea9e95f2b2864d95f4b54c4f4fa28d45a1cfc64ccd6e4ed3323d0f5f2eec594e9d8ab52caf263775b89ea928713f53656a1a7aa4adebf670368fe1f8cec92ccb532cc14b92b276b4ddc5753898a7b3b2bf2b438b4ddd8f21c59e96b4a5b3b4984bcec4ba675f4fd3c32d7398882a5b432cc5453f82cc54e24a9e9f4a8ac67e8d34d4a317a82bf696b9cc50e2d3512a260cf53112743286a4a34fdb39255242e696b9cc53d2924aa7b6b24a7b10298cad6f2f0878cabe95a9e9e92b53d1aa18b52dc1ecb75988747af45ba86b96996720a5ea9a59d3534e773125f4953c978de6996f2b29a5e93e9796f43648a32e4a714aaf2d59629643c653d2e58347) (br 132 (k 7 17 0xc917e6a9933b15a5ca7b3502e4ab2de7ab696246b4c2ad96dd1ba58b24d595c2c0cbb6a549da8e85b7657111721734b56575286b164853972c92cdba1674b565aa2bf3711c6729c9da1c9fa4c95add7e2acad2e4c91ec8742d97251559daa62fccb88a573109bcf57229c23556b5839ac75f95add3b276bbace5ba1c9d96e935f8ad495aa27aaea9a56aac8742d9729) (br 152 (k 7 15 0x2bc2feaf3b27f674dc5ae7e9ba6ab70b34ccaf5e96a5c96e52d9265d1c2aea6a38cb2ad01978d32c44bda6b32fe7632e6662ccb4045897f3b4cd0e34c97a6ebf32d5e324b732d371113e5ba6e3268e2dd5e2bcb7438b732d37052aea396f51e5e5b8ab21caf2dc4396f478ccac5fa769b8b9a3997290d348a665b9352dd019793725) (br 92 (k 8 16 0x29ea3cd501276accb4294abcd4c997ad64fa1634cbf5acc94d6764bd33bb90b25a9aa5f3bb693b2dc55d37a7cbc5fa7735276cfcb6c617e429a73d40464cac3ecd464ccc60cb6b315035b4cb585ca4699925b9575c58314babcec504a1dceaf455fc6eddc34d0e5bdbc2c52e43d7c2c52e5390f4f85c949f855abc7326c631ec5192a9f21ebe14f3f31643d5e1627c7b42c99a1ca5ab381a389baacb7254bf21eee1fa9aa4b3f55c5bcad4728f37b686b25a9ba8e9508317c8b1ad56bf21ec621c4393e1ecb327d2e565355592d5ab5412cab5190e4ab2443b4cc10bd43afe7719) (k 8 19 0x203194944dc87558b153b04dd14254882c656a58b4c4cca5947378c93f92a2ac921688a2a24add2ccad29d7a2d4a14dcab608872ceab157375f824ac1559264f9ba4b5aa58966244fd5f8dd5ec450519648a6715a796eaf2168896226f194959232d332f422d7a699964dc975590e4996f190b72c623251475b97a65c2d5f4512d504fd4d67626a6acee024068a4b666406925ad472f50b0bf324bd6e95550af2a4a02324bd306173b28f4595a0a2b6522f4914cc26a591f449956a15f896a6ebf6a9662ccab2bda65e8a164cee2aa5)))))
(br 95 (br 151 (k 8 15 0x5155d06127682b594ea7852e83451fa5b8ae6da8641d754f48a03312d61755a656fd5153128b01a794faeabc20b31538a7a48b75a85bd2d67ae898a1ca7a7896a76b19634b597c3a9cb55754f12d53ca68614660a9c339834f9ec74a490628b3729d5e1baaf93168d43b7a53774f4bbac65c8ab32d0e9eadca78ec94809415752b4941fdaa659834f286549a73b5c8a12e49d9fcb4d8d591256a9526da44a357a3b15) (br 167 (k 6 12 0x29db64f8ce55a771d24b094ac9dc5455961494bfb54c1062c24b92955a6a983579d82632d88a2aaba98bfc45b737) (br 171 (k 6 13 0xb1c5d7e7a98a8292a7695c2457e8a2574548953988c19dc649286d93f5f4ed4184c542975324b3b8ca2a5054522d25888cd94665aad7b062ab659c9488cc5294f85f19cd555cec95ade1337) (br 175 (k 7 11 0x80a569da87771b6970b54f4488e2b898258973258e91d4d49eca4488e258ae2b0b6632d6bcfc9612b71438c9432bd7f585119d892a87194468a4545195aa1996ab4ec28596870a8c453921d6395af64a41cc873ea872565ade1337) (k 8 19 0x10959ca71961d894cacb8b2cabb191d2ad09c5909b38b914d2accb539193156b1d495152e2a6a529894b5564b09bb88aa132b4948496555daf660cbb58c655c7453a5aa0a0a92cc45dd2ba5a0aa0c274e2e6d5b164b52c84a4c84a4ab2aac495092136395884ca54d659576bc78b93552542515c1adc948fd23ccb9885bad49c96ea78e85bc764a4a53116e47c94d58491d8ab6c2d515495b6538c6379564c4b9272ada9a4b6869ec75254556f5322a8c827d2e53a8e4a4955a4950959dab3b14124aa1aa6b928aaf0cb2ddb636d53a1cc492cee32276af15e9dd14a5888a58a9254c465ca57b20a94cac94a5692aac35512495114c4a1ca53e43cee1337))))) (br 151 (k 8 18 0x11107332c9f8a892c2e8ab915d4ccb525487b098a12aa72d55d21e922ac3ead4d39282878753a4ad39ec7415a5ea8e80b2c9f0a12ae82aea962249462ad4a8b245cc163b3126e80a7a2e4b32f58b30682056b2cbd98d046598a418c546b0e4c94f371512eeaa9a9fa62b74504a798a6ed388832e9f3796898cdcb74b462b749b94e5bb4c5ba765c97a609b6628b723cbd3049b96ec55589aa233729cb769c2e4a32ebb94f459493d24ab9b742ccc5575a69296b6957c438a14c56e2d49957533a3d2d2d8e8515636597b2b4ec95b4c545962cda71d829254acd312569982629b73b1aa6296729ccb314fe4dca714ecb316d232ca748a674f4762aaf) (k 7 13 0xb094ea0c652d18a59a8685c942e54355c2d5aa6999662abe329690b5364a88d14554b92833d34c56b64389625ab16520abafc557751e662bebfb2cd52bf579595545622314a6911a9d2c6c98b590ad629b269966b11633d92c2469ac232f26a1aae314db1b69f1fcaf8894355e525bd3f848872c55936e4b31)))))))
(br 133
(br 147
(br 128
(br 99 (k 7 14 0x13944419edf9eaf21332f44539a092fa585cb7d79ada84ab96e3d91150cdcbca82baa2297c8ca5847b056225b954a54552d419786f8fb2f565419c9592c64a9b8979beb3d2e42b514b4853d5d5616f95952e2227ab0d045bb7e5edd0992dc8f928b5506722c622d3) (br 83 (k 6 11 0x2dcb51bcb31423e9665ab3c94abc5c96b5f1726b97a61d04a49394967a1a757446ce4965f2d142595352755d2b6b235cb32867a44557b3cdc5e91169986dd) (br 111 (k 7 15 0x304d530ece5caf26b8979fd4596aac5c8d72e65aa12f29dace969422f64eecf4b675865c96e30ebe679676aad45a8b3ad52d5e5865c9af411626a8af2852d1cc7d5a8d514296aac8322cb75cb4c2c4b391ead61896b0ca15a89b30cab5b9a6dd) (k 8 19 0x13d3041213fd5d395a9bac32e459e6ed514163d1ea79729fb4c9088524aabadc58c45a65c89516aa7cbd216085091ac5d3c69a6f25242b56a82b4d5a5a4258ad46f11e33af2ab61abc699862847e354d3478b334cdd4fcd925ac12465ab556e972b23068a304d5141478b559c94929172f488a9132ad2dd412f4b52cc821329296a37acc8b0dd48a3c962d4bd0a148adc8b24a48accaa374d32acbe2b4c12f4d217a6ab4cdd2d4e64952f0835b8a11fd66873e8b34459332ec0a53572529fadca7cbd5e1ba8f1ba90add362d447aacdd61b3c92a5e4bd39286822bc8b27288a5c58a866e24b3d59c92d2d2f968a7a826ad5d394452f9188f24339445a6d7))))
(br 149
(br 155 (k 7 14 0x60a04ad30c5667e5ee9e178be278bd354b63f9a6b72bea786dab34f63c30e9b3f5ba5c379091ec5e9867f0fe459566fafa9ed70a115a61d653d2f36736eae0862daf65aa5cb329c40a7a8b3d859d0e6de04c0b4c3f89e2d9a6794fd6ecf00b94a43d5c6710e52adcb1ac835d6255add7fc197f294b725a69943579e839a84d70b7575fdb6af) (br 150 (k 7 14 0x51cb1d34c6a6a5894d5c8cad5cbc9866fd3541a4821d1e2e5ae59ac42c487488c1446ae3fa164a494df6ed645ca92929ba3c835de44fef2c5a3ca12cd6383179ab85f5635962591929fa0df609435f0dfaf97b47a4959596724e6a2494fda0cf4a8a8229aabde4afd65415c9573f5ba9ed9cb78adc959e15f5769ebedb) (k 8 18 0xb12225ea9ccf13d565475bd67cd8ad3670e36ebe514fd0c52e71adca132113ac69be4d55b5959c9dabeb3cf5561636789e18a6cadc6723d5e2f5be37c8645aad06524c54951a314b333caf2dca72e44f5825993d5b8872bd8a5ca852e2bd3b364bd284c5524b95a92136cbd4f5934106fc9562b39572467a424b1c855959c90cf682d316e156b7378c90de55adcfe34ede29e324fe2fb1eb74ba7e0f7114943cd5ca0a7eb76785050e41b4cc933c8b147508faa71412aecec36f96f06c97b415baff4f4fc649863eb7f0e444fd0fa92b7ebedd)))
(br 146
(br 71 (k 8 19 0xb3166ac84697a6aea64f18c8b2ce834f1dc10e6cb14b15794e6791c579be894e4a0a735f06cd4d4755d4d90ab2978126c3d79665350962abcbd354a697ac717a6ab7ccfa59454bc6ca5e5ed06beb508d588c72f4a79ea5e37cc7a58bd26cc3a0b242f4c5d28bd2a51a245922456a28e9ca7aa6c8511247225e4c535c314c7439212d55e51d3d48dcefa0de91604a3ab2379936125f11af8a717a548e262abc3652a9117a5396e63b5e82d31326496a5e88726d095b8b52f4c734dbe2f48567843963112f54edd2e2a9a725e5af5b55f282a4dccbda8a9cd6c234c9356be43a9b472b6b6d4eb252541534a6d1f225655f56c33eb2a6a8eafde44b96e57acc1ccca18896d7a58c7166cf2b6b7166af1a655b5e5e2f61cd7ba2a735f2be97d7460a72c8a5e6beb2a0d5d4b139649ba69d6e7b2d) (br 60 (k 6 12 0x4245ba5e6d9f45e9826187334c2f1bd2f1fd6e1322acde3fadd2e57c7f07f48cbd8eb317a1fd4f4b9062c4bd2a49569869a6f4f55b5c6c9265e8de9789b6382adb2a4926b74b8ab34daec5) (br 126 (k 7 14 0x52ca5ded5f4e4890b331682b514f1fd5f31db22c50a1446dd055e9d8c131d1a5e8315626dabd3b2f56b370b12d48d2aca5a6ea39aef237f162f4b525cab5988d2adaf2d0b3679be5256e2cd725252d639496292f2c5b2dd) (br 49 (k 8 15 0x4b4dd14eaf8bd30cd32adbeb7869214bd6785ad5c6737d5e2225eb3caf358c729ccf2bc6a52ca5aaea9b7d5f10f6f2bc8f791b64f47148511698db968db4f66e515ba33c5aabc4aa422ae7adfbc8c92b32d3745799e6fde78229cab30c8731ccf16a559beafd792f36c55cf7167d25e0ce9130c9b678c734d0e21d4730d4e4b89915ab516a6f25e8d25d5eb3191979b633ca9af74f058a7a6dcdeae3dd7d414b94157d375582e5629e92a851ecdf2be9ba65a6d7) (br 38 (k 8 15 0x34d2d1926065a6e93d484dbc59f467982374cf61a124d8d32ad0e4b8d31227315637a5c7f5b85ba447d4249b162876386aad49734d5eb305a9badb17b4ba7a5e34cc92d59e4dc6095ab534d5e2d4dd63b146a9525bd2d57d4b5052e52d5f153414b556645414b5a6d7077a09a69689536c909b78b3e8d31fc9731c62caeaf8ce6db3c3556a4b9a6af598cf1dc9734c559a6af31d8a282afa5aab4dc1ee6e9718ed36bf0c4b71615a3890a69abcc762863cb5af97) (k 8 17 0x12125f8b17b31dbe31f4ebfadf79314559a6d714b2fab136e6e29ec894b566f69caae825ec5ba5e5a2a4598656b8fa6287b7d504639672d698579266ca5adb0c55e682a5c84b15a8a0a769ab3d7f57c53d3c2acd63eb7dba37c3f8d362dbe37f0652eea8729e679beb114f37ee653ccf37e82564cf5fcdfa5c844b4b567abedb1a655cbc6e2d4d3234dd0d362d4ba7abe678fe57a5eb318e2ce4297edc34e4258a969792f2bd664bc77a30ab2d4dd5894b90a5e59e3ca5962376437b26eafa5a419ba46b6c1781))))))
(br 164
(br 158 (br 110 (k 5 9 0x14242b12df5d561534a09415c9232f01da5ac7508a1a0922fd) (k 7 19 0x5e5092af4f0c15698a5c8df55d4d4bc6298efd508a7bf54d4bd04be84d55f7ed3c8b1fb79425420ceacbf54da08fd35539329613557f29e84a774d4e4de3f4d54e4f21b667bf49dd35394194d3f4d54e557372f64aa7237c7ee447e96e6adec5765e732bb39508a0bf4d54e52f2d055a3cd71e4a16f98e4d65e18edf30e73231459c9be2457a245aa37d574bcd55c98ad314196a721aaa5245425c98ac9)) (k 8 16 0x84a765cd3b379876f13ca712e3dd7ca69fa88b3c1ab35516ae609faa68224dd3cbf565516223f65b59222b2a8a30e5a3f56f326bfd7c1a6b75669ab0cfccfb3a543d894d356ebf94f6a9354b5fa504a730d4f545458885096aaf15e35abacfab94f2bccfd18af222b719c6795f57cd8a6ac2cf53ea655e46db04f5b8de16f573551157830d83575851167a7f4b109212a9a6a94ade9a515322b5454d4c56095d18335b094d51622b11454255d628c32a74f575b739))
(br 167 (k 8 14 0x35c6bebc6d96b9d0b0cd49ae9d7f6d939446b2a5a84ab9fa296a1b0de429b590d6ab9864db6ca2d2c4e5116d8fd5cd1158a96735b88b5654b5795756425eaedb26b4b69d9ec52da4e95a6a9595969a7e97ab903fd5d095ba22315fa52d9edd06ea82fd5349c9fb731fa9799f8f5094b37421d1e42539529faa1ab85592f4134ca5aaec948d264bd57534675896faaea6c846eca5395e815128d5cb74bcdc4bcfd25ca3232ae90852d30a53f66e4be46a5a8433d425d52e5355669d055f3d) (br 158 (br 110 (k 6 10 0x20c8f33d4d25a9d98a4b58e162a0cb59efd18e594bd4b447bc9bd2777b12365b392d4785eaae9691c7348cfd50b7c4c96ec399e539bf2f) (br 100 (k 6 12 0x4245bac3792cc55d825c521585be294c3424df486722ddaa979f4848c61564a962df3554aa10a16fa5e5bae4c5) (br 105 (k 6 11 0x19e57d5d2309963b0ea2a43392be9198a2ae5ba5b912ce7348e82c3cbc2856e588654b4a15e8ab22ca7346c79429fa52af5cb7c2ce96942b933cbd6fabad5) (k 8 15 0x2145ba82af1aaa6cec2953fae9fa2e6fdbc93f33e123f4df25ea6aae47047abb562e4c52dccfb9e44b096e7ea9b652be6fa5ea69ce821fa238e741a5a846b98e678c7529625c8fd5696e61d576a95d30e7237da30adb1cfd55dbf391a164672246e35d1fb7931aabafe2ddfb4150cb44fdbe37ee65e55db38578c6fe16e3f8fd579be67d946f9666b99e5e8bdabc9733d8a311be67a5eb391e8263ca0a957d566be33cd72dcd50c1286ca23b7cc8cbe5a2b34d0af67bf4aeb540dade6e2b75d187091866fcb672ab1be2bebab29a35e55d96835c8f55b7d79be8df2f4c732a823166bb7cc73c8fd2e65765ab2ce46facb5948431cdf7ede497d054215ea0bf49fce52f23)))) (k 8 18 0x445536dab34115b6d962a5d7509282a5a125883fb3caf59850b6c67ac54b6b84c9b76f57d3f29a28593b0b3c21cfeb7d5ece59ca730c95161ae9394d56a61b6f3a36c87254b152c67afeaf95f20cff676770aad0b19aa228489196b7f69cb725b573f44ba8250d855b791934edae575595356e2d4284d32cd0e1429717dae61d5c6da97a70d3326225097b932225e9425aadd9e31efe25d571fa88b3ebe2f4cf25d0930cc79f939214c14447ea2284a6b592234b57b1426461a12b7a68af30d092dc7fab9aa2d5097eae4a6a6a84830db74d9685650e6da96c7314a7212a0b3dfa2dc50509ab9093d8a74256ecf5fd5f06e7eab23c9fe22dd)))))))
(br 107
(br 111
(br 167
(k 7 12 0x1214452b1725e9354bc5b9865ec8696ab27ac393d55642ae921a885091b9fa2a1218c9fab9254f4a14d521425a3a5c8c252b71599eaaca55c9522e56224694cf57a27a90af4b1282aaae64a2de02d32aa4a98648d299ea0305)
(br 151 (k 7 15 0x9d2468caa4a4854cb5158c8a14667a29cab92af4558919dda30ec39d9d2b5bb54b09239ea9292a56ad1421387627956959194953d2b57aaf1194f5255e8a11c4952254ad31424860a55925225a6b1092cb54148d564f49d52d2d8c86d52c915144aeab213f5420992f55e5594f2b14e3b68c6312b5b9576722da6b9142286464060a2f4998cb1c50a9629ca926490a96a18c8af2de46c1) (br 175 (k 7 14 0x4eca3a56295479dcf425e575928a9c959a4896ac446a56862a32d214af9ec8c4b93d27e474b14a4f91b4113d91a0c272418f73d91a228092d2824cae4af2c4bd95a84a5a463550e4952925b235c8b94456248d115eaac163099592b96a468a8a72ae4a174b12bd2b5ea02d30a131d43918b11633d94a030513b645835d56752d2948d2b43a2a31d4b3ca0b19) (br 179 (k 6 12 0x948a72e632aaab73b242c0a770152488d4cb9a962dc9f55d0c486321126d1065b2b11950d499692d12e47b4e5747) (br 183 (k 5 9 0xab44452e8e13f4b50d562e5a725454a5a429da8682c645665a5b9a6485755668f2b) (br 187 (k 5 10 0xadd2d49445154652531e63aa743232b98ab54e87231a620b3d91a6a8885e67b218ca4b47) (br 191 (k 5 8 0x4952d46529296558ab4f9a73b13f43125aca332324688923929594863347) (br 195 (k 6 12 0x19b464b75acb6a5a92d6d732b73b277530994faa65bd0c56d4392a33230b796a468ccac4f52152d592568d969254445ecada617b2550caccf6461259dc85598ca0b47) (k 8 19 0x15d54495a4692d1492c2434c9795a4a91a0a8cdec41495cf68ad9a77cf23282d8cb9d2ccdb26bdae6b591146525a3aa691a7609ea5b069f54e8651c7750cc7c59635ad2346490ab29eefe561834f96f4319b34f16a1cec4b4d348d0e34c3daad6f2bdbd5c2f78b9da462dd2d48d1995ebcc5a5691ae64b521604bda478ba3995a5b264ad7351ec628f25186a0cae13a7091a969f2de864b5a748d199589ea42accb49ca429ea87234648cc154ba3e7c5d562ac85baacd34b69624a90a5b4b8c852ad7455660225ab1485599585c97a9f2de860bd92a334b5d45368b21136a6d6505a3e5c92a464ad3214246d15635ea768295b24a4955ba2ab34b156bd9a6ada973b2962f4b755d0c588f24aada2ae868cc8caa8bd4ee5a486468ccaeaf8f)))))))))
(br 105
(br 151 (k 7 15 0x4452b23c2e6574122294839d15391734195a642656d9ca5aa0a974913319054d15328aa833d1294b51145519b5ac6a71399ba5aa5a528aa228cd744ad5d4f523486aea5d3c8896e4783989e54b06a3ac79316154d5cb589f4ee6ed1a576fa28b4aab616049129f4111663a3d2d216964462a245417e87e91f4b169a5d5da564cb1a9e734564325) (k 8 16 0x4f52b27b29484a38bfd1ca3d7c7e296908b14050ad38fe9e02e992960ba7c96841a7d323f11a4997a5f1feae24496ac4908de3fa64a60f22bc931bd629907e94a1c95484e253d5733c944dc4c98a5e97347929ec2ad212bc91a8e49a42bd9282bc9348e4abd284a72958e8f09f5755b92a5a9492d8c96f24aaf9582553e2796725242aca0b2ba78a7a57575dd39918a5a5757b384f4bd9692da5a1290c94958ee4799f4fd5c92a6a96adea7a4339a38564f25892a9f27aac9fc3588327d2a26562af9badc4a5354e451573050c557abe9ccf6569685e98a5cd2d594f64a2f642fd1250bd4fcdd0e4ad0128a9bc952d58a4311))
(br 99 (k 8 18 0x9f23e8f2528f3d242aba8b4324aa1adf3b03795e53ac49f2f64a496aaa49128d2428aa8492856ae7572853eb38a15ed4b05cc24c3a18b152cdb3045b30cb92ce4b57af8a1c94a1d5c9f468a14f46f57c8c5e97214a469665095f57609574853288c647ea33052221161ae975724a94e4f3e116a5b6cb1a1888a869c9831546525b78a1bf911534fd4f505564fe4652d5fd6b24a8aa5211ab136e468ca0a465421433d414ff5724b6faf8a12727ec155f3707d50a0a4dd4950d1a4648ca96b1d04de2ba8aa42a1465054590548d214653246563539634553d22b0548c4deaab098aa4a36d614eb12f49f46446c8e4b2f) (br 87 (br 177 (k 6 12 0x23325264a756c2ae5a82cac504998cab615a4c9fb419ea5653aba12da5a4295c645b9aaab92cbc9089792d1c8094b5592e4bd4716eaba5f2b4060b4f) (br 183 (k 7 14 0x1632522c1391cd6e6f95a5e96a4280c1416b1b53b96cbd0546c644254f2cc8b5065696a424860248632a124a959254ae9e55e7652d052c66eaf93927d5d4965eab25696a4a416321ac632b455ae4b12cc56b14c1ab919d393754d47c9860cdcce3051e97) (br 189 (k 6 13 0x29696aac979294b4163212e6dc94cf4666e56d495cd194de462dccf125559ae57571374ad4b4eeaf5f2d64796e22ca116cdb1aeaf4729617a12b4b5b91eab92a574f) (br 195 (k 6 11 0x25636cabbbabe4f8ab36ccf2c4b32f47e95ac515d5c4b66ea3852d3e09b1e3b8b683abadca785e98b772566dadc59b3eae67) (k 8 17 0x25cb31099593eab0ee84a0c53ca7c798b5cdb629e53e2d5f5dd5b13784e6e565b20a6d905464b9aae5e25cab95a8e8b14f51e422feab4e4a14852d48d5f51e7a1062da8e37c8c36e9ea3a5a9708b9c93e31e4f27e9eafaae4a305390b9d3d774ee2b2f4b54515719d2e4d4b755c966e574a4a7725504aecb420b97ab96b9babf45055aaed1c965f218cd2c91ac218f27aae4a495199babe4dd194965e18f92a569724aab05b2ccdb9ba0295c8c4dd3b94a5e91a424553925e570525e82a4319abeac20ebaa7a129284b98c932ac53e3c92b6cb64dd2d4654723d1622b5d0998ca7aa3dac48e7a9bd3d091354b48f4a51a9b88d8c88f4bc96979f31e3396e4965e22d09bf892cbeeeafa8e495114ac4ad3dacb16b6cb436e56bfa6f234644bc148aa568ca46a108f45aaeaf93))))) (br 165 (k 8 17 0xaba9e5e8c5354b333cbd3c94f55c8f4a892cbc533f4d543aac3548f2b65240643050cf23c6f51d2f40642a10cfab9822991ea19aa27c8997c648c850a4b43a7b76afa8ec98b12cc3bae49ba4a559669098afd1425c96259ab53e0fd436783147192921315fa22d532cd5a60d5cbe304cf36c6dd3d4747a5c205568c9fa1bc5257559b3c9b30daa28ebd3549b30d1e60851521609faa1d3c55962cf1217ea7ca3a3d2e4f08f354bd33d56499366187e8df4f64c22d828f0adabb3d2e5b19e0a1cb4ab92b3c5f4b85ec94564b790a8523a7892d3c3f17e6e18a5eaae5e670b94860a1272f4de3224cb3508cf13e6791f4f57c47d1d2e73) (k 7 18 0x186875dc56421cfe1fcf5824c9b6559665880b856d51c453272a2a64948db96a828ca46c13f43f6b2b5a466d8fd8648d1962d7c4f06d93e6e559ab918a52acad2c60b4f1054654a4e942548a55595a415620b636a43234658a8f1525094a56921589660b1498d2ad26e50aaa92a5afd5ca7c548a7265414648ca858256895a533728519628568c227e4b2d41562cf))))))
(br 151
(br 92 (br 167 (k 7 14 0x60442d5c2d905b1c5490a8a256cfa4ab74de2a16f154288a9faaf2154e5489ba8a54e06aed316e4fa874b143495014f529c3987d59014f6aeb1850eab214d5015253da892332492b4e2a34cb53749f7ea96df) (br 157 (k 6 12 0xab34d4124ac70cb4958e4394a992966489357952b511552d8e9f125638c72249f8a863e1d0a54a9c24ac72c4ab34cc11a6d5408ab27cb1162c7ac929285014b51552890a4ac713ea72ad92df) (br 177 (k 6 12 0x55d6751c87055b25be9f15ea72e2a68cb55adc3264a80a7a8cb1c152949be7ee2cc531355928b3b1ca7a19299e98f55e5745) (br 182 (k 6 12 0x26a55e42a8a5a7eb7c37d56afa9b6f27e7ea5aa4d2c4b6bea6c5430ec74fce6506de4dcaf506964950e1cd4b4f9414956e5393d505354ad55404a1a03212aaa1c95bf45) (k 8 15 0xdf28a153455b9469f8b5b1e9631d3e31d155392d5cccb5645ba8f9f6f9cc63b3e4f8a16ccb995b950bf9f6f8df53a1c928d52c6be3a8df2854143a9a504df558d34fca48b52ae4b6f2a4a4a6f4b2aaceb7e8a2d459c9450b7f3e4b54d274fd2b432ed32ae4ab0a924166e95d172aaf15e2d67e2bd4e12540567a2dbc854558e15f5f21c9f9fb712ad4d15759cc7359672a8c763d67b9923a3d15bf8b16e4f86f9cd4e156cfb7c285be60a8aa727d0e2326597a60992dfc5853a6f9f24b452338b21d8e292aacb44d1754d274ad3f42ccc55564ab0a92959239bd155f811a36fb625a91592ad618e9f9cd6f2af2526f4b2a48724ab73029f9a6ab952a7242374c92d64a80b7e8b77))))) (br 157 (k 8 14 0x4ac60a1c659aa770fa4551150d326f96a8cb1c4f50127d2b1ba9ea32c7c384f62a55b7f564052b31d19b188c96c80b7d63ab8c79f8c769a9c41596679195a8de638ab98e9bba7591bc8aa32a544542354d914e9b89f63eae29d599fb2cb11a6bd1be4453ed1a569fab2cf0d392a325767ac7aa832ceed5a9f572ae8727ea72329eb1f162d519414a114b24d8e6f13e29d4a5762237b4d661a7255253d4dd5d1a74f2851926e8cad58aaf) (br 87 (k 8 17 0x4950a9e95357142628432ad2341491a0a8b1825e96eaf151056ae560a195d54c55253d6989ba7b578aa224173f390d348eae34cb51cc8592a032110150b1655c8ac95014f6aadf0c58aa6a8885ac864aa4a034b141445054b6aa5045f51a44939b69fa5ed565629f1129f2b62822ed653a9e6fcad114b529a48639bea5a829b98a8d07d31eaa4acc7478bd354a9598a962b4c2c9c162a9237ca5c849144ad4888de4996eab92850ad49a96e88b3cdb364a092982a9a96b2cc5b04495494dd6a50b1e021556fa7f232ae6fcad259ed144b6aa2eeabd55c7314b795255e2e4a9e94134c5f29e560cf2f60a69a1c80867c1450b4e56d18764f9b6b71555a9a6a751e9e8cd8c5cd8b6164a5085898a7ec96aab0862c96926357d5365626ea0df49d536024ae7a22b572aadf24aa4a6f4ba7a3359) (k 6 11 0x1424aa7ad352c5aa8caaa526259f51e5680a86df23c9f1116fa9c5467a1ba3ea7b0150e5240622c7))))
(br 103
(br 132 (k 8 18 0xa69be64cf4c50d59bd240c5abd3c25d37aba9248cfc4f5615098aaf5b81f67f39518286ae974ec9c96aa0abca3568d5d5d9320a9edeca358c51ace3267a2bdb73f65856986dd34c50b24b16f9ab2b296306accde5711082a9658cdcdfaa9054ddba2833762881244c52c67b29276505559f83f6974f4fe7b2115eaf8af52511a58a5d5ccb9d857ac44ed5958b4c58b1c0dd554a6ae63a8cb08b1c0ae64d6222c2a39dd2c2bd633d9b89d276c934c649ba9ed3caaaf2afd2dbf25) (br 97 (br 155 (br 99 (k 2 2 0x45545) (br 159 (k 3 4 0x4a52b2335923345) (br 165 (k 6 19 0x829ba8b2ac831bc4309c470c52cd5e17060d155945ace3f6eda714521eaec3e4c5b1cc972777f28b43) (k 4 7 0x4544b88898a97a29595b5459ca2b57)))) (k 7 15 0x179abd155558cc7ab24d48124a8ca4359abd0cabdbc58eaeacd9c2d9564b9254e5154a6bf3b047a5cababacf2b04b95682a965ed0e4296a761029acf5614ee524a5394ed59a4850ed7212432d4d496d64ab9be6a9973b8c9570faa191e62a5c3bace53d7c6f8de29d0259d6315c86ab95cfc37e962af4b4ba56b394e444a59bf254ad3f6e89aca52127f2b82858d965ed0c4b8ddabcac6f8b14bc956b4f)) (k 8 16 0x90c652d4a5490975bd6a53a832b14f3d5744f4b718acb0c1b5b54acd85118c95721cb128cabcf4db1825196e88a9b4b9285b9975928cdb4f465a830595cdc286ae27b214d5299f83eaab5795b7c34d4113952e7aa4966aa98b371799fc06521498285ed5505588ab967ab58db73954432e0a58db7450cb82c56568885ed5432e0a69cac82da54115a5ed2ca0cf64234d5f5046998a339664396f4b13d514db55515ab959b784d6aec52de9659cde4b4f24a94865c667e37d3fa798724abfa9f4b32e6e1464f9964b95635d5d6f2bf77256aaa9211a4edd54b8ca6b3f059c952bab92b6f9974f166a7853eaf4b1fb594f5bb1f8564652b555154a4fd518735ed3d65cdd5f3b)))
(br 155
(br 99 (k 7 14 0x1259ca96c32bf2d4651116b505fa416ae4f4c530e72a185eb042e6c2cb50e32466224465a5bc7f0d658a7a6d8de5aabe4b451058a9158c957586525651592957495514b5117e888a87190c3acc968a3f4a30b530d3f57a5cec65a9aa1827d3f4b9a6a32bc2455a5a973052c46595e9dcf65228e22222659bd5f1492bd5f43d64509b260e22284c52e55eb12ae515297ea7305918af98a57d6457cf64b09) (k 8 17 0x49541246abade9292349464c147334e2a496962d56f574aba4a69a2294ce47ea5351105958c594cfd4b09f68c3b4fe9682c555f4f19f9f89aa473f52eee4acd34452552e9e1fca31bd4b439364f5390cb829615ad4d55d396dab29ecad1118f67d57ac962a5a7a6dc94496f24454262c6452e4b2d57d1427d3fa2891a5a8aa533f5ecb65ec94a5691cfc4a55b9fa465ba787f39894d3d3fa58ac9f45916a2b501828954bd54c557b0c618b6c992b142354918aa526c98705129629b2b1256929873d57946142b112995cf4a4a22a6a575912b4393e94aef67698a7a82beaeeac9572b0d93760a58c8c659b3299f82cd7ba793e518c33155f2527e57ca69709))
(br 111
(br 132
(k 8 19 0xdd2e4b12842c6aea39459fc854d29654643412833b4e4aacd491ac3150555965896e6ac155a46a9a30cb72e4c76eca46599215f6d15f69956fd275722e4c344890ae4c9132529facb508c32e4b12dcd556843aacad2e4b70f290b0c5b996d36ecac2aea3b0ccb31e469d8a7dd465d6469ac657491865c96e1875f2ad3b648649635759cb751da6192a3d7e8228eb932c55b0c6eb1c50556a3a76c990864c866a9c8ad374b12e4b717258b1c5cb4e521932b8acf450d4bcb8ad28691a969db244e92e3b96e64b746495eb9246d513b64a46cb2f2c5aaa4796235abab9b4eae276c948d8e554dd192aad2d2314b48eaf43c38c90ab50cc9376aec331efe276c92ac32563231934bbb8a2a6b234ec589bb432aaa1d2d21b78dd22255676c90b964b2e9e0936196e53b74a9186b9354d31559db268f25)
(br 97
(br 167
(k 7 18 0xb14b88e3396f29243411626ea82558cb324ab90cf41933d90a7f3b4e41bb219ecd4d592e238cea396e25cb751e7b231239ec549da6a8aa73494445aa922e5499199212e9190655c85454fdbb2b04ed62dd90a7295a230113e324dd2874b48dc7243b72babe52f4e3392b48c974388b5ec3b19c87bb9435b9454853948e8f25)
(br 159
(k 8 19 0x1054f5615552352496a92ab8561dc5f59cb743306b3a7a588872b232a69494f6469ca5a9095f2dd4d2ae57590a2b7686bfacec8ab656ac2aaa922f6339516e55d4731cd62dcc7c19214aecf8b2c2aa84cc863225b19ac896d6692484b110dab95e0490a6a9ca2a32cbd59d358ca9294ddc9ea42a0a6a9caaa96a2aa4921565352b32d8c8a69cd7b28e5bd66576d06ecf4b1949195565a9ca2a25d6712eb795d8c0d75752c55dfd758ca933b)
(br 163 (k 7 15 0x4e54b14423d7f5e55559e5a9cd7ca0a72a1a028ca42959d49ca1c9cd342f4cb92a029aa5a88a5691a32495354b5234652b59d6a57d2b64d1496a3224249936dd12e4db25192f8d197e964852bb3aff3b05f65d4b92a3363) (br 179 (k 6 11 0x4a4874ed6d56496cac808acc8686465114b5352033b654a2a92a19fb81276a1db6960ab7ed8c6e9928cdee5757) (br 183 (k 5 9 0xc7a1a7725287234acbca5aa4aaa9592541495d664664d2ba187d56d2b1ad4352e7757) (br 187 (k 5 7 0x253432e6bf8b1b1d8fa1d5ca5af6afcecd1af66395b18eacb6f435feaf23) (br 191 (k 5 9 0x96a732b52d43acd5ca5b1c43896a72ab52eaf3b) (br 195 (k 5 6 0x4a54b48d2b65ca2929a19439d8a2d0e462c53d4ec9ed8e5757) (br 171 (k 7 19 0xbc8fb254e5354a4a2a6b19524bcd6cbcdccb8d545d6424845babf29a2d0c82a42a5a4a2bf4325b49ac8aca0a90d15158cc8c909629e94d5e543accacadac2ce945bca92aaa022c4baa92afd668695e04d5b266ae578b0a6d65559595f20b59a195550e976d12eaf9562bea6d653d2c6576312b50c5f5584f6567d555434babe2577b6ac5bd78976ac5b3ba973b) (k 4 6 0x4f54b69c6593d5658f434ad3b))))))))))
(br 92
(br 167 (k 7 15 0x649421145f2b5aad88ab324fa14e55af53b32e87210a1c867b3510e9da6b151ba58941152d33767b295248a8d3324dd48d41909414d6b2534fd525455052a13b2f6429ab4cc958cac276a5b4e425aa8257e57012427ea9632cbdaa8bd32e8725) (br 157 (k 7 16 0xc7254872c4a2dd5a752c6494a94a6a3253514b5996959284c92562a4a5fa50450cc6c09fb596853532642a5d5c8ca96afddc7e94a50d2e69a965654bafdbc5151594a5628294c84fd14a64a6ac5cb480d2eaf6715592a6ab1a96a894b59e5a59d4b8c856e04bca8663296fd90d1c2c65a64abea09bab085d1ad895857552c958c92d52d352c6aa25a4fc652980a933f) (br 177 (k 6 12 0xabcacfd2b295aa74528a8addd6f14595d9d4b159969fa8ca7a58a968aa6a1833d2c6533f0fd92a6ab3a8747) (br 182 (k 6 12 0xaacacbcaab4b0beb8d0c4ad23c595929d5e485194dcfcabdfc80a2a4fd5b52e3292ddc4ae7ea1dbca2a864ae7f6708791a575f24692a6b47) (br 187 (k 5 9 0xa194b50e7b214549aa928a8baa873f51d7f9ec8cabace4667f2905ed0e8aa3a9690a2b25) (k 8 17 0x5355917a96ab33f14d4d559ab945a5aa62855591891a3292d168e872528a9214a67e49535a3a6c465559f95791a962ac7555d715359d556b225757b7895d66be11c5897aa717c5a942a6d668eaf14b4f5474052bbc92bd7947ce8cb56547a1afe28b474ad43b7947b39254552948cb3a872bafe7c95891aab2b52d014395e26c8cabe7e50d154fd2b48ebf9512d48496a32aad149595f25d0eae4aefeb7821e8b57506ce2b321454a68b759eb32b0d690963299f8dd505594654950c2f54da2cac32cbd5568a7ec968e61cc7173acd1ca398f5f91e2c4ae8a9aa825e555a585fa184957aa6ae321202b12ab4b29b59a3afe2ab234ac4652ba2d1d43b7947b38a5c95434552948d2baf8b0a9b215d44dd9c536435952c91a9294a6a80ac67f81))))))
(br 87 (br 157 (k 5 10 0x29c5696a5589ecad154a54acb2c44093250b544686a558ab358ab21d8129542c11129e95abd) (br 172 (k 5 8 0x14f5ba84812a491919a5a8eaf890c8d4ba7b04486028c8a11427d1dc835bb4c5293ecb) (br 177 (k 4 9 0x94cfd875dd6f57c2c6574f52c92a9f47) (k 8 19 0x14b34d22b72c49eaf491a82c120acb2f2508bdaa9549ea02929a4465424e890c652b4956a28552142b75888f29ca3a257a29ca691a95306a59f4539194f68e8f12b4667aa1608b52a49f65d142534f9ea9280a949593d4169e2dcbd29ec1a594f29d2baf88cadc58a9ec12f49094653b2e7fa9246286964aefe257572dede4ad5729ebe4e48c85f65d4f35919414bd34ccb479194ad4345a3e7ca582f64258d3e5680a33950ae3b94e484a36a94727a58a0b4f5b844b4d7a28a8ca833d29f21246b1608a3c8d978b11990946829194949b2b56e285621a725464ad5e905658569434b60e048ca4a2028ccfd531dd6e589194957a14f9ec8c9fc658251ca565ddc465255a8a7a84812d5aa2dd6224a8ca24ad5e94727a58cfc589435f246a0d3d822d4ad27c82a95976d)))) (k 7 15 0x58c7328c9095f51e4ac915656b54b390ea394758d3f53b044f50559d214fd926096a5694b07ca74fb1c4b67aaaa9216ea8982a3cf64688821d833d1451f67b3b555499482a92f5751c9eab2584649624b5833d5d6ae55ede4b55fb38a32c67e25a7ecf68f3b95860a96304b19dca5591456596e6acae0216329445234569ea5)))))
(br 171 (k 7 13 0x57d4d61d640fcdb5c94eafadf45050e4b5f61adf3b29427e4a9ea6a48e430915d30e32296b546484939a2836b594ed3929454245f91abc466be43a9a1922d52d34d5f2520b194f68a5154a50c69ce5414d5054853d84a3c30eb2186972475da292184a773f) (k 8 18 0x4e54148cb592a7a8cd14c3424928de61a12246a59f4c52bcbe46523a182e4950150cafcb943232af25d4f9f0a5c953d4649eaf505a292d416b261c975757b52e7650d2384e3c8c93b4e59390a137f29a18f9291180a334b2942e669abe4a9e94a8cdee8a4954384a3c8c901466b24f5354b51934ca19fb232325370261a5c94d768a48d5d24664cd5394a5154f54984a773f0a6ae3455fcb8d6509296566ff3b928a099325b08a69b7094ee86496924951150e322429aa72b1a97434b53b455494667f6f16f4064250e329188cd6496a33454253b9fd9c50e46426529da02586321455b53b286b5d8d865156f58cfd52d7213e58b4c9dad55e324b584c9484925a2c8c52e4aa1a469fc668f5f))))))))
(br 111
(br 130
(br 140
(br 107 (k 5 16 0x242a117b17f573d8962d8d64ed3745736c5b26a1a5e2bc99286d65d95621696bd) (k 7 19 0x54491285211faba8bf2dd222f4d5909434510250d642f68a908bf375fa2fccb354a1578b72fcaf43cc417a4e9bb3167c9ae04a1a9359262a4db44fab6a1ceeae2f4c92d4b36386b2ed6e2634545521c38fd50cadae6a18770b97e27cc747d5eeebf8a8d14abc851564d435fe6e2876b16cab2ed4b4ee7ec326e17a9de2d9d16b439f8b6a86bcd455d4c5fa28f516868b1d))
(br 158
(k 7 14 0x54d1465abd1d11d38a920dd558f73f575333f72291054923452bd1d389844b549122afa292f50eda4b6b24de76374c98e8912b5af51085265393f52a25a952c89135cca0932152ac312aa50bd47abce256ac4b88cb2ed5e9d8a2a969125a5de72a79fd434d5aea1053d4afd63b4e6756bc3865bf6ee5cd2d596722de86286a15b5ae28ab2ce54b64d43a3865b3b455465f31)
(br 152
(br 151 (k 6 16 0x54dc752d8b50cabcdcb69961947d6245d27438b768a8ea969c9fb512e6aba6e60549a89498e91d6be5ca9b16a596d604cb52d21a8e345d996a5d1c4d54fabaa22a29190a735b) (br 155 (k 6 11 0xb74d49ac846eaaa3756d84d453333a2a5515b5ab452b2b2aa23568b4306b95f65514bbd575a32d432df3a595556e8b78ece45f873474a55ea766e93b684834758e4744f956af4ed96fd) (br 163 (k 7 17 0x374cb526ea6ad44badb55f2b6a5976b714932d5b2b74fba8fa6ab4c62ccb389525bec432e662deafa71764856f4cd092b69dd5da79d0af53dbaa497565e4c524cb4752d375a656cbb5b953391ae8495b61642969974318e6997e2b6bf31cbe354bf389ba11e5fa9ea513ea7abd96fd) (br 167 (k 7 14 0xb2ab2b596f512a4b596f5f0cb474ddbab4d3531a698fa2ddbacea3a96e24aaa52a2a5ac69496e8c610ecbe3d8525d525b890ab4dd9a865a7c8b69d5c618c64f9aa5f8cb2fd0e32cce14aa1204adac58e4b96efd096d5cbd659ba5b9af43) (br 183 (k 6 14 0x2b6a5a762f4ad5b597771ba1ed4b4ece29aada65b1c65a5c5dadc52ccb2e35b357b3438ab2dc87244489565bd6d43bb8712a454a6a7e8ca389ba7731c65a5cb76195b9d88f2fcd19dc972dd5f57) (br 187 (k 7 16 0x155adb2e99acb39302b9a7634d96fd50d6d0fd156dd2b6a2b28fd94a661fa89284ad0b85e13ecb31c8b2ed9b5ad1e2b56d6b8b70ec43a2c9f16ec7ad8ccaa6a2d45292e3794cc5da7627d1627d564d4975bd796d1fa5bd6d8d5e533b99bf4a4dbabec2de49cd968757) (br 195 (k 5 10 0x1454a5652d68ed44b2ce494aca595714a6ea277752b9915cf424a69250d3baf84b675654a55f57) (k 8 18 0x3167b2ed4b14552dfa5ba6ad3877197af2ff6ec725d43129a5a7616e47b0caf87e4b67d3bb58b7cd8b8aca5f17bb32853b2bc170bef671c8f09747abcc3c996568cb8a7cb71a761b3e5bdacb8acb7bad9515253516badd1553b98c9abeb9b0d3ba1d5c4e9a60d76b54d4b4ec5c57babad75b67ce24d55a5e49ca96b74d5422dd35b98add7e86d714b2dd656192e56d4b2acbb16b45933ada965d956c30bb52c63a7d864b05769cb76188b2acb752e1252d225f18ed393e5bf6eae0b8a1dbf69cb7ad9775717793d994b052a2d8e4fa666996e55976a5af687cf83d8d67116e9aa84ad2b6a5d7dae52f17970b2b0c932ac4b8bf5327cd3b6621c7727f3e9dd6c2f5869dd0c24cbd27c47176359dc9761e5eae13ba8d5c552aefd15babcd58e2af5150cb6cd5af8f))))))))
(k 8 18 0x4eccba1c85094d52d04ee6ead20848ab284ab72210258952adbc884ab4b2122ad328a1c8539294a93243c95220c5f48ab4fa21235e422062a9cab5135506bcde6ab2a5a35c912957132d3b2123555e1ecab6b9599dcdeaaa1186a7a76a38ce294c35b981284b14253b24428521659625997a5babc484cb2153ba1a6a5bb0c9cadb1d9bb744a9ba35d420d6b71af5f4d6d6235354bd3954516142b72c5514d55665a7630c96abab6a768e98684d446516284b7458ab455ea2569c44fd574bd47a8a4484ab28e9374fcb7618912b4716bdc4574dd849b18eab3912e248ab2c8a129da868749))))
(br 132
(br 152 (br 144 (k 3 5 0x509aafd374b8a76ad) (br 165 (k 6 14 0x555350a7a8779ab8a0a6b5753eb6a8d7455eb694aa2b7894d764ea3decae9bb451625b972699aa268b6354d33490a889429d8abd3d96fd) (k 8 19 0xb91229d125b6a726d1a661bf4ad2ba7e95a6eaaa508a15892632ca124d714ed92252b29e4b1559aa5b8b71fac69ba5115e65ae2ca98c458d65d99655d3995a1c4eb1a4d6f2b28cba8962ab2aa92aca93ca7222acb32aeafa8f2b6ad3b5ecd324ebb0cb4aeae9ca4f91eb8516bf9f2cb395449cead931569d93731cb7afdbc50ebb4f2a2aaa8b47143aeada7ea6b27e48b764c59656a1ab75765c287ab5ed93abe3ccf956bdaaf772f663cdc5dd1cafa5231a57ded57274ef765e56551c5556d596aea19fb5126e5968f395145dc9f5abf17e14263afd5ac69553695528250afdfa57c554da56ac6da122408f2a52a4b91946d2b5bb75))) (br 146 (k 7 14 0x1925b8872d329c8afc44a925272359196a4d2c619922be94d2c94cacee2b69f9de922cc4eae4952b44d21676234a934c699868925421d7e61ab52623cd72aab957ac418c871d52916635ced62322c1992b12765dafee2711ae2ecb9374d50da3fafcc7152cbc08bada56d4e559d89a148a0428a559229dafcd531cdd3251a324dd2c56e166b1374d56989d5755311) (br 155 (k 7 13 0x28f4914a294ab2dcc92a5ba2bccb5693b2bd72172ab2dcc91453b50afc6eb1a56945b6a2a7ea3a477225551daca542fdbb18f83566925b55d274fd508c1db55d474fd2fd722855ab1135b6a8a8e8578ef572844c98664b2d11aa8a132545475bb21) (k 8 14 0xa132c50997430908f6d232cca64942486e628b5751d5f32c5055d274fd5099743b694750eb655ccb57c9d99250de45f942b6d0e9eb90d5224fa2851abe89db54b1285fa27ea3a76a2bf5722bca14eccb568cb284a78b9ab98ea3bf4ada345d6aeafa8f6d28f5da1d544fd6e2eaa5a435516eb3242a1ab8872868e2827ea3aa2a5464c84aba4f4b31c49abebf17e638cecba1b746bb0e52d695b8bf52d59af8b5979456bebf1637552d59ab8bf5654b4e5579f8c1aeb694fd57a3851d57a8b02a0942bf2f6b4abeaba8b4b15a6a942a0d642e24aaa3654d48db695a606ba254b98eac68749))))
(br 136
(br 140 (k 7 17 0x47435d8d596b298a3a7923a872557523aadcbc3e9ba51c56e634b0afaf2a4a44c72ee8eada62bf262adcbeba264952b29d374c98ec9d5505eaea6e996914cd5d988c73547d1415fa464e2f4952fc5fd1d865663afd23a93857a85315545494260d6493b3aaa9af835d50e4ed414c4abb2e6396e8edbc92a8298d1ca88a123cb3ad95ba4a632718ebda92c1cdd7e2bc91152fd1fac34752b45) (br 146 (k 7 16 0x16e699535952451d4f64d6f6b57e15b5fd7d3b2adad5886bac51dc1947ac8af4c4d797d14a3abe97ab251d4f4be675d2be162af35cc3a2d5c312af8892c5a65babe8a51676515318e8b761d2c60952c49a65b991565796b9872d0bd6b98715) (br 152 (k 8 19 0x12751c49c731f4c3449223a9521f5426e95d4753a12d52db49117753d41add755547696b2899d6463a4efd555651a51d1ccc335eea79122448cb509525e42f5a65595e5d98e4b2baa2a3aaad3c50996965bc672a46e94359baa1c2aaa52bc972ad12408792247d488ca10e559863886a2c9e5411947d4e893af465cb44dd4afd1fa2ba4cab12d1f4c2b2adc48a7542116af9769dddc4b6b6bcee4a4d2daa24ea52dc96a04912f5ba4b452943272dd921c49d2247d24ea2ddc206b6c6a8f4b54afcc896d52f72296c8ab2cedb65a6495d3f6aa133aea8a96b5d1d30c9132855a76fd09159b4cb76e89396ed70dd438d39da94af50ac47e8fdaea9614bbbaa75d9388ece54106ea95fa8e95f4b26f45b785eae2fd26f454768f2f) (k 7 16 0x4dd3b12a588a157a774522a9c92a1fca91b48d16e5491a959bb5c54a5a7eb0ca7a768e9272b3650c3a7a7652a735524e9cc766edd28a5ba4e2acd71646b23b7911b556ec49d1a4ea84dd5fb224cd57ac91d97855d7eacc54dd95a9749))))
(br 126
(br 140 (br 142 (k 5 9 0xb95cd3b172cb05fa24b954571488e22b3511e54b4ce62bd) (br 97 (k 7 19 0xbdb265712aa5a7a5fd1c4ed59abb26c5a1c68d4364d73aba5ca2e7cb695b9da8fa72dc47921abb1c55d73989595d68b97262b69479de3c9092a52d59a2a7b8728b7f276565454eeaf770a964575439454a84ad467a32d652f4af5fd7c9da8b3f10a4995e166a1d2d594857a2cc9550e7727) (k 7 14 0xa15d448a83594f40cebdbb96e2f86aafd214f55e242acaf5732bce63e8bd284a943cc42eccb2f55e63cec6597a4bd211565bafcaba66a3a1d3d98848966bd32db1684611c44ea7aa10b72ad7e43aea9ecc68a17a20c849e9ba6b21c959dae49f86f14255a1c7313ab92bd7a10657af5265b8bf16550ae5aa6e8a12e58f27))) (k 6 10 0x5e4b324ea3af343243370fa224b12e56a16abd328bd4ecf2564acd7cacd3e5b312f24ee86a2ab29ba543c9122457a0af5fa76895897325))
(br 142
(k 7 15 0xa3d655d4ec65969a4a6aa39492f571206b2aecfc2fd592554328e63aee6b99657cbe7f5105f2f44b30c5eae47d6bd3b2bcd79fd2cc095d608c218391684e22b2bdb890252d3d18f4329257cbea32717a64b3aba932296bad953d608c24f762d08e227a5fab33f57d47a8d1497a8650cc990982c2a6e1963ca76c12743caf4653245ecc7a8ad2ac96954e4260ae67a304bf21c5fa54895669315)
(br 88 (k 0 0 0x0) (br 140 (br 107 (k 8 15 0x4ba64bb2ccaf27657a7cb712f484414c90ed32fc1f46d3590e5faac4c67695a4222479122b94293b4bc874854b389454f52f48532129457023889dcfd33b8a44b8adaaad064abd13a5f92f4854b2657aa105fa5f31449022acbf2f54228572484794cb543e89317695adc875086316c932ecbf23c8d2855e1763da0cb94c87b2048724d5d234c34bb042469616e915f97355e5e245599e8bf0a150531ababf4b4f68a494b2d2d3d4be661e53d2fc9ecbe4ea9) (br 147 (k 8 18 0x2929bd74b2ada56541aeb045b585a2a82a4a42992fab2ada98b545095f56ef2e995b989314f55bd78a0a7faf16eb35e531b997d37565cb9655b55d56f17750a4aba8ad5d7e3c8beaeab69bb57909499eec4b6aea3174b2feba4ed739ee9c177a34dd8b5f957456429ee74b9a7e28ab6acb7babb36525314f696c5e4cb2a7ab8ada4a6beaeab25c94b566622da60eb6cbae7454555dabe249d8b72fc9ea52c30c65da52afbc98165d292f79d1719ea438b3e84d0dc7965cbb5084f6978f18c45ded1e4f4a5976a2d767f7f2b656eba56e2b2f126609925f98e5b8b315cb712aab5c8bd4f51517e5b956b93493b2ece615c41264ab9b4fa27694dd4bd12a90a644ad258743) (br 152 (k 5 12 0x2bd4b21d754f45a8b2adb5751d434bd555e9952ad356ea7b21197ba921aba8e243575166f33) (br 97 (k 7 12 0xab8b35e66f595d49bb16bfcf457555254a4cf6b33f0bd4feb2baa7a9bc545557a6ea7b2115523d3d9f8accdcdd5d53d90db464d43a8b4230291185a1544c1ac95f2645eb047168541a5838a755f306ea21cb731d3751e7a17b574f4abb2659a873751e4345) (k 8 17 0x159b5af655ddcb72422fd215cd7a5d6535712a9ea965fd7c5fab2afa5257efe17b214f73ac9b1217e4ae054192d1c2fa2fd95475455b55e429ecdc284bd524e61ac5b22cae93aa15545e93eb326ec392f95578aed54a1438b9add8731cbfa87470c15468a8ad7ca4cbf16141284c13557ec1aea574dda592b4517b154870255d3f52c9fccc5eaea9a9bb2115b624975cd5dab89edad255fe6e2f4a1a396b9f8bd4f59745bb8ab8bf9babf45142aacfcaac56dab915fbb87727c9317e4ea5eae4f4472fe8e4852555d514566e4f42ea7a6ec84bf27a4ea55722f4cb34c9512655afc326424a97e25d56b94885cd5d8731c5468a90d1d0f3b))))) (br 147 (k 7 15 0x2fd2125b6d17f50d42171506baacdfca8ab35b242b95e8bb5ef1e56d5e56d5f5657f9d8a1b1e5b3d06f5dcc72dd7e4a9415c5515b49da66a7ab61359fc5dfe7b490bf1ad7f5c92a14257aad3ba4a7b37) (k 8 19 0x15157c5095a5eadcd34d492a8626e43d4443b4c4850ab750c2de42aba673517ec7a78bf4bd21ca82156f4f31f162fca7a5487487025645cd8fa7cf5494dd25bb95f143bb9219a98f4fb6ae4c3a6e2de7a2fc53e7a875ca945fa924aa6e31d379e85ea7b21156bf242afaa269a55724f52555d0e26f512be9bd0c8d489774dc9ad5d5f3b286276ad62d5f12f9a8df2bb693f27eabce53b2ae97abf43aa9551435fae4952ae55edb2f9b82af2bb6a76a793b9bafc872ae48a8759a482e57abf10a63aee57cb718343506af5929e9fa82a19a72f92850cd49a8bd1ec873549faf9519b9fc4fd37a493f53e5ab724250b4e7ad71439e93d9b8a8d64a497a96cf43bafebe4dd3d5266a27b2125cbf0af526beb8d656ec3)))))))))
(br 107
(br 130 (k 7 15 0x9752cbb2566d94f698bddad2b36cd3aba9652c2b65698c2442a9699578d9265471bd095dadcab84bd5c9ecfd861a91053258c06ba17663ab53184ce4b5a764d83fa32b92b484afcb34b9395ed091bc995784ca12afa58c3575471bd095db546998e2ed9b52d5b0d9245814056d31e7eaba964f49160551a2dad32264de132d31335731e9f2f) (br 132 (k 8 17 0xd912ea5a7c9330c5daad290ab578fe999a65acab9b8af34e561766357cab0a255b4d29a1adc958d32baada1a649b96d56937aa8a12b4b5ace5fcde92524ad9595d2aaad98ce463da5486da2ad5b5ae6e5689ba66b4c7565576f255c6998f3753eaa55d5d2b4b5afa5ae3a56cde920bf2ccc34bacb57292d3958afa9e6c9435d167aea66ad98c44568ad26456b1a95a49434dd7213abf36d2198b549885bac4c52e47b16299354adab9313482746d2b5624092298d5d0a0bf4d55e3fd5cabb4cc751d3f498b12e4ad1a4852ae698fe63a4d7117331c088e8daae91d575b13892a5c93331d5ab12446a97256abb31a49595242c5694a4e39168481163814c5b23149731cbb16218ab15fb4cacaea6dcce2325) (br 128 (k 8 14 0x2da5eaaf25504abced590bd97a4aaba773328697c9c5d8bd1b221d2f5ea164a29e55cccababc61aecd349d6e14fabad67d4bd390dbaba7333159468f65b9262a57b252ae9ba9ec36097b0db5792f57157a0a9f272ec93976c32765e943336ac541f45f986972ec99ab92d63915265a64bc991f4c39c82ecbd976ab5fa5e4ad047d276c32664e07dacc944c5626dd7453db697cb667110b7999862f49d4c93355daa16e6ad3cc3a189eccd3f9c92725b332665f21) (br 136 (k 8 15 0x4695ac5354b32be8cb043e92d4564a61afc50519574fa2a4b73157b5151992932af132494c52643db0d2e7f0b12552d4564a485194c8ab53d862ff572bc4564a1b8debf0a3d151592a735fbdaecab861d5db62ecf6c5ad653d371ed6b187579d93630d2545457e4b2dbdb1c46682a492f4ad21465322c52f162ac9599ba5f454564ad32aeb582acb3a7a6f592b6aba76a7d74979b6aca8e9bd164a6257b34d37a48ab9b75f13758abcaed3e6236c5db168ecbe3333186a794f505376292f1333c93b52cde922be57b6c5968261afcaecbe320bb53d7e979b74115baea8b3330e6327) (br 142 (k 4 5 0xc34e53327a99cbc5b93257533978c15c64b19) (k 8 15 0x5556d26661ab45b6ae2832728260ccd3f9ecbc4fd6b2672f9eb5426f335b67aa0ce42867a9cd24c0aa21c4b9a78bf91ec7c9d372ab4f4be822b45cb04b761d0c57a964b8de6989761cac569726c93d525592874f5b45798f81488c23885792e63a46e257c8318ebf1b64997a5b98aaf172cab024ed8118f39b6cfcb6a874f27b373032f608caa9e5cab2c518e97a6f431a7aba6f7b34e83251566195949d314ee665d461a765eb068252d214c82f5835d15d3ee55795ac2fd83412429ea668627a5f6aea1d0452d3ab697a9e93dbab0c9f9324566f6b2af336a8ab1826aaaf412ba5464e9ea6434e82379764cdac559b6a597652cc7c593d93cce5e31eaacfcaada5815253b564b6b02a4ab35d2da9dab3572ae505494ee7f4b17255d492f582388baab3574fd37a0d144ed82b8cce4b19))))))
(br 99
(br 151
(k 8 17 0x4cd212b52d3f4575672b50e5f9b71514b578ad32c992dcbd0ad4397eb916eafa86918a9fa0b94ce029bb2c9ad2e0a405373f6221339e850cd5512fe02a1c54fd4454b4f2da88a6e6ea922b6a9ab2a8ccc61d338ad3e7a4445d9b66595f3f31e65a23338c9334464b1d26a8e96a8c8af5042e57a579b31d2ae4395e2a34ba7c15117e83eaea56c156b40511576733102bd4955d73ad9766dd745da966dd046da965d96f566ea8ecce3259d494cd4f2dea3a9f318885d9b64ccf4b3d045dd3c4ca83438a9152961425fc56b62e5774f297412d603270b58c5a0a8e60e9f312baa7aa3430cb4895f2588a7a22ccb2ec6594b2dccba796b3113965cde0b45)
(br 147 (k 8 17 0x6d987154242ee321ed7b2ee2a6da121bcbd2034f1196db565dcfe86b70af2fe32a4a9e23cbf4fd4fa1a3a2be5f8774b5ec7b50e02c12425f8bf6e98a57541266830a19fd9daeb74a5dd4a0db4aba86c1abeb8adb650c3b6d16620feced754550e9252cdb13b2f682bf8c857caf5b8af264c3aba86db2869b4ee6e21ca7a62c9a874b297672fca5976b180c449f9099bab650e924ccc316f2bdb65897e56c252198a7a2fd2180ce453c6d97b4130e6253d3b9b8db27a90a648b26290ad44d91e4ed5e5fa7f4127e57b0e323756d2e4ababea3cc4a1a769ad6c36cbb56e634f2b69dcde122f79350c4debaa2c663afd) (br 159 (k 7 14 0x137494a2ab29d8db2fd3b9295d494c30bd5a98759a189dafeaf1924a6197218743175374e5498ea7624b3b475b64ed1d5fc549c84fb2d7ebd96260c5dc84659b2db15abf2c6861b65897f43a482c502db92c2414ba7ab33d4ddfa4253b9cc1453eae484db2c68692a7301) (br 167 (k 7 16 0x5e56d4c52515d5b6865ba9261d6f92c2465a4aa4a631116f36d3b56e630525a88a4b010b14862284a0b330bf6596d57d514cdb69da4a2decb20b5d495fa0b659a6669916876fc9da7c5fa424c8aebf498cd551828cde055dc79514d4c58ab2cc322a20b6f57490c5596b728a889fa99a02dbab882a3a2fe222a298c145fc56ae92b2f2611190a8a8adbc4ed11405154f96e61d5ed737) (br 171 (k 8 17 0x57987255cd4352430c2fd7e96b78c32951e13cfd5793b99b224ef064c53b5fa43192865259750db69d8c0c94ad13d39adc242e425d397e96f09196cb96f3398a930512598987011310b965af7094f882a7c82a32cb36ebe1923dab665c2492aba9ccc57e1629f2fc4c445d160a41519ac9159097ecb20a5fdec5f962a2d6c32c4f4e515439595ecb15b8cbaf96c98a8a80a2adb5785fd6c5fe6c14a69e1c9f658cb45abca2b6f3e4245b2bc8495e2dd6cbe0f6159b65ad96419a6bda7c32d0e4fadeaf1b75f182659a6bf9d95f2d69dabc9f36d8737) (br 175 (k 7 16 0x1312dab3ab7091814ee4b550a2d65912fd4b92aceaac4484a67055253d28aaea4a9995960d672fe231940430e29ae309ae8c3937114067296d0c3d9fa36d3b88830cf77b06760a9f5ba02aca6c8b36e724452526d5bb782fd16af22b3b22ac322bab4ced622cd31094767288ad733267ab67d9617f09414bbccd1949499c447e98292a223f484a6711524c33d9377b223ab1624d9876bc98db64e8737) (br 179 (k 7 13 0x3f6124cd41424b12fe23314044edfa99c6432ede5bcb79bef64ec535fd0ca19a665b265ed4356c7ea86db32ca1a233bb7943197935ad33c78cb5ed33196ddce423acfa7b3965a22bd963932f76b5794364d6b5ed7f37) (br 183 (k 7 15 0x88cc4cb64d89263555d53d4044cd092fe6280ce44d97665a964cae29dc944c525659b64e697af0fd59662aaa7a8086eada65cc5019c8b752ccb4ee4b8b0db8e92136e12445192fe774322a197092a305406721363da7709475197e97b6acdb17e6da62cb4ecacdae2232d6b4ecbf2c53d928ada3b212fc9db6e8737) (k 8 15 0xf65b9979f17b56f3e5da66495336587d08ccb5b97c84a5a44519cf98f909a6c9d0c36ccba18bc1763997d8fc393963d93a5a67af193495438c98f88a0282949496128f14364d114956b1b665ce70e22a9c96ed7b6d3d272c9b1f05bda673727a29699c65094064a415019c865917af23cb148622495114e445a676b222b59366dadd7b10e3f5334e60a58e4c6d9364e596c9e7e6eaf137a9aee92ad6a18cf9b69dd0c43b66bb95f935acd3b264795a60a4a424af4ee7233f094ed19a1d1ef64651140696bf)))))))))
(br 95
(br 147 (br 132 (k 7 17 0x9db14b915694a76dd0b8d7529a1ace576725b696afa8ea88a3c4539356ca9acc4b2a8ea5a6aa88b895694bf48f2b6862bf316153b6ad6c375fab29aa2bf5d50565888630ceab4a6874f1aabaa72b2a6a364274fe6c9165daacbd95a6aced71a1d24ae8ababf7b64caf5597b45b362226ad5cb8aef43ada7737) (br 90 (k 4 10 0x932bca12f5fa609656aa5f192331d) (br 97 (k 7 14 0x6ac551912d56a325bd0d1d1525685b95adb1b6bd8ec8b0a9ca9ec8f438a1a6e8b0fe56575485175b26257632a2d2d7a23c671e49d364a90de439fcaf5589ba337b1cd4b9dc44525012decacc6228ece456cdd9885297a912225e95ea92e6324663afd) (k 8 18 0x2bb2f35450966b38a2db56564662a4891596865966f110a3c449355c6f8ca86444dd6453798a7afd2928ca7b152225697b5b9b297aae9cc04594a1cb6227e9724f62a808b930456d8b989312ee9236d49a195f110dd354732be2301222a1c54a1a6f1dae8ae9fa609ab191ba58c074606ecc5494dd1948c44fd485154044de2260a028c9fa874772a8b14b2aca1a2c2920d5b14add989459b8fd4f43d867314af559112bdb75d0a8c46ba7ea7a9dec41ec8f889fa609aa8b0a093a44aa311ae9fa9ee8c294dd315fa6aa865765f958c9194f62a286979fb194de3a7d2224653d7e8c1126fd282a8a76a1a6f1128688c551d3e8a0c448ca3afd37823d2290c448ebf5177909129450575595ba2c6b73152454db6cdab73788a7a4bd43525378a86c9bb2f1b31155e034f)))) (br 151 (k 7 17 0x8acac8b1ecbb91d438ab22cdb2624168a8e9dc6d96627316ad95647137559b66724a8769d472625aa3b6757dbc20b77b7a8ebb0cb3556f465152e516525112448733945579314ad4f6991d5768e53d6f4b08a9faaf2ecd3a794a14f88a4282bf4aece66226eaf34cbb294b5a9eaec168b570a3ad5258ea8b3f) (br 159 (k 8 17 0x5caaf4f5052512e5ba6ec34ec34c911beee2f8e62ef573e95e2454192897355432dd256195728b6b49492b0677190b51f63260891204c192a731d2ae2a2c3a2937183254663afd17257a3a9d8399a7432bcfd3569e36c4bbf539354ad0977ea6e6aabd864656b051963b9b25085b902c0c95432735715da78bf37d583da4cd92853bbd830c57ab1b21b8be6b62c7b142db252cb0a4cae0ac59b6659879314f31ae294d2d3b4b81ad4b4ba4c315057e95aa14ece63f4d54e4d5b26bdd5d471225886b32d2ea3c946a95630d9737578d54e52551d7709056ad57255e9e23e4b01) (k 8 16 0x88ead254e44ec87d5a8f7f25668c4f63cb3d5dac9d8be0ce772bed398c55b6d5e27c634acdb21c5f30c618d6418db30d0e55abc7f21d5c1d56b4f8c643a563d8cb445862a6cb35663d6721edeb5aac19c8725cc615aaf2b57e4c4256b4f8cb438be6d986272cb2324bdac30cdb32d2bafb1e3b8fd304cb43d5c0c63fab8c365e7c4be4d5e8b0c31bed6731869d95d545210db889fa3f60b454ec569fa6a91655c255f7b08744562528425197ea3a8b4f9571cc424a588ded6b4ecf62de426ae5aa94abaf59625c8b27c7b6a9092e51d5ad5b087bd8e6b59eca7b2d6ed3))))
(br 147
(br 75 (k 7 12 0x8aa12d52b4619a64c57662c4539121989728e861966db8ca7afd129a1937ab8c52874928261cc62226f114f5fa1429f95e49bf449d0ca098711176a5d5e3212a9096ad530cd3808bca52c52e459e7e47d2452ece599b7314de12b7) (br 71 (k 7 13 0x5ed5b27b4b136a5a9e31af79b28e1320c1677f9992fae96aa793f358bfcccb53d880a137f55b4c2d5926a98a4a4bd3d8d629509559fc2137f4bc4e2d4c3424ee425394be7ebb0d5a59115887d22e5e909673044ab544fe4243bf44392b11296ad97645cbe321871134cc14e44e6424ab552f80817c937e95b97c651d0c534c9197c567aaf) (br 67 (k 7 13 0x2f4c63054a4c4675dc444de228ea13392628e8db24e329ebf46c9825c98a69cbca58ab9ba2a17655abc5f5bd5f8c8bb8083f8bba795f31314a7abe9bd242be664ca8261c64559365dc0622187310fe6eabe6189357c6430e32a7c749bc25fa262a4a6f11186fd475099c85dc54ad933505771918ba0a9f314065eb7) (br 63 (k 8 17 0x5fc8ca6e3b8a633a54445578ca625d0c6379ad9332613fbfb26fd44632db1fa9ccf4304bd374c58ca6280cbc18d2a9e8c32b29ea422555ea794f4cc999796caf95ea796a4c8f62bad84f1d8c34fcd6254992d44cb0d095d89ba329e909a1af6ddab65dc8410d332ecd72f14a849e4569ba5a9228493d56252c52e51514257a23191192cac1ab6a2a3a8ca2a94dfd2fa1d254f0632ae1294a428ccc48acf5b6b7) (k 8 18 0xdb2ac84986bb13c62d3627a996d9767334c8887e1e4b136c9897d762795769d7c28655aecd3a9ace19d5b0bcd3598736d894ab69b20284aaca5b56cd861c4515ad9b67334c9f4f14f574c316a61c65012bb09a19494053d9c9fb3f2966d9015c84f1ac6f1ecdb398abc6498c45a628471275772f23a3154588a2a284b305d9877f64cb76d8bfd656590bf4609326a96e304d5a5d5cbface2cc994a9b7112b290aa259d6da0cbe322ae18b5d97c669256cdba792f2cea78b7588c36d94122d4f97c45210bb6da9635643099884858f2833b17c937e869ccc913f65f190d997c55399e89096f572c49aa7a61ce4ab8ce4a963111aa2cd826ecbe02af)))))
(br 151 (br 79 (k 6 11 0x6b999966da96699771d4c4b90cb8ca2a2665d957a5c04999fb3d1a67ecde9e5453520b3d5254f495378e8db22d5720282ce54b16aa7c866208392a63114f459a629bc168aaf) (k 8 16 0x4550527aa7a4b1d24b45292969fa143a354d432ce3a173154b5333f69ea29214e662d322299d5c21c4f54cb369d2c40666a084ccbe399fe3a4754a0a18edddb31cda625705a2cfc21e3a98aec2424ecccfd2424ecfe3228492b4e2a589213f42ef6d4d6af152a280ace95a6705196628b3316ae339055bd2c2ce59cf537315258a9fad3a78a5aa29ac64a5d3d491594155199865cce3245a9f3d1672522a90cde3a5bd11414a0a9e8296a92d5caece54b045dbc734e4d352d6aa7c86620b751e7a2d6629bc14a0a8ea794755c8328e5bb4e4a2d66ddbcd39bc468aaf12d0be3990ea7b4caea4aa7a667f2ee3a444bb989214ad3d2ae99c54fd2569e97a6ec14929fad32924ccfd8c882ccc8b53e7a92c745aa4a9ca9653e4331058cf5318294753ca3aae559a72588d155e8f)) (br 105 (k 7 18 0x2be9faad5b4ac42519aca028a939456424067a58abc958f63393e7302ad670beb78764d6f1accb5ec84a8292cad5e0e635af655abf3e2a6d5b2c52612a0a4abbcad7bbf8cb4aebe57cbe870b184a024962b4f) (br 153 (k 7 11 0x56cbfadecb2aea4a22c324a4f50521d56ad97c27d3f658d655d3c2f49129f578285f5252555e32495574e4a984a0210a54bf4a588a2aaf15bb7aba28b6f2a51588b2636c61a7c7f2bc4d9b75f9c8db929654fd5f1eed673) (br 171 (k 7 14 0x349ad9b16ccb3262dcae125289f36d722fd3c65a560864ea7c5f4bb0c658be219b6bda1c266ce455b64fd6727d9bb5ab636cab4ad5b2d8b7a2b4f27288d1454d96cd9562da5709d58658b6d1c15672cea9a2ac1a339b2cf6b0a1245018289fab309b3cacb1c990530d0116b358b655c26f6af) (br 75 (k 6 12 0x16b1966d957ab12b26ece32d3f931b6619cc69da3b59b676c7b26cab4acb62bd4f2929ea3282dadbb4af2615658a0a6dabc5fd58db39cfc8ea637b) (k 8 19 0x20a7317c50cd6c35ec3b16c619ecd5af6a7aac61b2c65ab692ad636e7e2be82cfc9ea0a2b20a5ee8d5366c13c8a9ad059faa6ab56c90a7a82905359072b2229ca4adb22292996ade7f56495394459b2429eace9fa6d5b1fa92972db12b13c9f4fcd6ad9b7ab2b79f39861ce4b642465c14b1203395fc2ad2b4fe0a8ca3afd13658c472656c4148765e4cc320c8290eab36c9b1cc3164a5bc387ec150124a61c46f6af)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, false), (143, false), (141, false), (131, true), (147, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, false), (143, false), (141, false), (131, false), (127, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, false), (143, false), (141, false), (131, false), (127, false), (125, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, false), (143, false), (141, false), (131, false), (127, false), (125, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4.main
