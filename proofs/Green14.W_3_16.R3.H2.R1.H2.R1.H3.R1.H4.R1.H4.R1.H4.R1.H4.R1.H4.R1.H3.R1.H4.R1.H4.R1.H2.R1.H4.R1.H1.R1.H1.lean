import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1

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
    ClosedState 115 238 (0x120010060000000000000000000000000000, 0x8780000000000000000000000000000) ∧
    ClosedState 115 238 (0x2020010060000000000000000000000000000, 0x100008780000000000000000000000000000) ∧
    ClosedState 115 238 (0x200000020010060000000000000000000000000000, 0x2100008780000000000000000000000000000) ∧
    ClosedState 115 238 (0x20410060000000000000000000000000000, 0x200002100008780000000000000000000000000000) ∧
    ClosedState 115 238 (0x20010064000000000000000000000000000, 0x200002100408780000000000000000000000000000) ∧
    ClosedState 115 238 (0x20010060000000000000000000000000000, 0x200002100408784000000000000000000000000000) ∧
    ClosedState 115 238 (0x80010060000100000000000000000000000, 0x20008780000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 139
(br 147 (k 7 19 0x15f5eaaf455d455cf4346c6d5d61a2857ec2bed15715b4586cb314a68e9f85fd5e7ad52aead8ad976bd2b757a3a56a993d9f854d599092260af46924d03a2c944c6661535ed1e5fb26ababf6d65c356db855fc2fcc9afd856718d5fac2624a1bfade4dd6cacb3e8a54d5b317474ae4b11266ab957284bd9ea4b2f) (br 129 (k 8 18 0x2ad9eafccd3f4a5372bea9a7e2bb311acaeaf2a19ba524c4b9b0f332fd5f26353b5b2c28b3117e98cf5474fd3365a77572742d6acccd5b58e8a27ccf2e73356e8e324cfa98cb62dab56e7e55d4754ccf0cf55906c393f37cce7a0ab678fe9fcce76af94758d5f5756956c27d96d593154d6357716adcfd4527f3b8e850a62cb34cc5304c99bc1c5d5055942e4fb610bd326c280d166694b54a999e0de4b93f45594cf58e8e2bf452bb4755d65998dd5b6760cb29cd75ed14c91aec52fcc19bc442fb815c4add85690de49b675d9f8adc44b09c44eb1aadaf291a2a5227ec15c53b5167b25) (br 144 (k 7 14 0x27cbf244c32e454d7d143555eada6ed8469dac5eafab68a12f68a2de5dd5d8f10a5daf67a2d4bd24cab63c8f27eca67c1c4fd37a296514242976bd98aaa55c8534c5eaee7ad52fa177455e96b55caba0e97214bb9eb042ed965beae399775167e56c2ed7a4999745a384e9bb595c56d5a5619d8b7b0b574ed75515475c56d5ad6956e7b25) (br 153 (k 8 16 0xa733cc741d652d6cb44455c63b2c9796956597a59e98f57eca4bcc15863a356aa8519eb096532d7383855b2d3bab9455c45ecf5316a850ae33d5845eaaf559786598e62d16226084468accaf46a93e65ae4c52d4c11e8afcf5615151d2af553089edccb9b5ecd9bc32d4e609af5f20e5a5595f56588cdce76f107265479d9826ab1e354c1ab907b2846a3b61415af4bd5734cafa7d0731d9603caa3613155b5eafb4588aec64864ced476955122267555b0d157a0acc457a60d14fa82aea354a5b286ad152f5953a2ca815146997460d64a53267a33d2f6eaa467842b136516b6c47198af433cf6b5956cb8393fba8bd32ec227ecb5ad47ab951978a155caba0d82594619836756cc7584528faacb2a2eccb54983512cf4755e235d) (br 168 (k 6 11 0xa3af69dabeb5b2c4ad294f59757277071969d8b6afa9eb2eae2af5b2aa60cecc1aa662b2e5e1599898aaaa5ecb097604bb8ececb6d5e0f3f065b4cc79b91f11) (br 171 (k 7 18 0x4ea5cd313ebb2025c8cb234c92222d4b95f519a62ecd30be3423c7f2fd2e698a51fc6930d762ff465924a9ea520e2cb44662c730e4c6beb2ab29d96556657610b52a66280ac283a4add037586469264fa5cd365976558bdb2d4751ab66a8bf32c65a16c72165fb4c52aee5e565459d85cb05911c4ad973615c4c8ae291928a9d7545566473f) (k 8 15 0x25651d7b98d8465a7707494adaa6a3a7711088d4e4a98a522df53918cb4466e197374c49bb26aec44a9b2725a3925adb1c67959889966a8989114fdbc2f6d651a4a4f9aabf33e8e4dd074a6ce32d25959252de54b54bb9db4c98b1e5da0e9287f60aca31d7f2bf4756c63cde23631324bee615980cbc55589428e3315e8bad551d516762e69dcbd8218e4fcc53b2baaca8b370c728cbbaaaa6afa3a54ebb2f6585a65e98d546597b3d515aa4c44c5795eafb5526260d74a392665d1537b089b12255582b0b2c376c25856daacec6059148af64b3f)))))))
(br 147
(br 146 (k 7 16 0x33d830af30d322c29ec84acac381244c15e8bfc186764260af5492bd9f47149a3b6c56cdba3dc41fac19ea96a294b5e702b8ac24f58140861abcd70c15e95ecf36e8f5f1592b3575768ea4a0e2f26bd867e17a57983abc849152503a2d4c31d5d18f59a394736d7199995a48c598a891b6735ee8b112b66d8d7a4aae56cadd26a62b75d5867e10a5eb045d5c67b2f) (br 153 (k 6 13 0x1b6bbabefd5847e898bf68aaeaff4728f5731c7eac2ab95da3b0433eeeaf9b62655da394752dfa31f9323d7f57c67d1e8b114a42aeef072b6ab8d7316ba6494955cbd2867a44557a8a8f2f) (br 97 (k 7 12 0x15d1264fcada574727f53579bb69d935fd7a245612cec157692fd2be6b8a3d753d478a72fd5f27aa4abc7f17e3fe8dfb570c72ad1e5398f6fd7f36d47578bd2ad7e4ad375159f1117e15eb53270e3f72ad50aba629bd6565c19b6bb95733ebe675a35e4c5a3947526531b) (br 90 (k 7 16 0x2065ed65239fa964c68e4c6bab28db33d5da4bf43f499498f655d5c5f9475959ebba5223c9729ebe2927b19cc1265296dc6c2756da2857aaebd274fdb2b5417a67b2b45576a6bb8406a7454c5575454b526caafc1ca4862d2529182b1d44a8aaf31ae9932f) (br 174 (br 83 (k 5 9 0xab5ec22d535ec9b49b1cd3236bd8f64d956cf17e63972db) (br 69 (k 6 13 0x1ae5fd5c671ec8f2a647d8436e8aa8a9635e9215f4b36e631106f9195647b3ebfb1ebb8d7af8c71bdb70746c63a0e579af2f) (k 8 19 0x19e498f65d9b70720e8893b7f15fa59775719e6dc6c5fa372f1faab9238394788a5e33e364f4af4fd4733d2f54d294cefc88afe2bc57b3e0e41e3697e1c36d5e2bca54d93a19cd3558c1314d725e499b6c717a6095e55b3d321b09b1ee4625ec72fcd7498af6d8af2759e3f51130556291825497234ccf31511305564e85da5c478bec733d3237126979116d99e305562ac8f18a5ca5c47a7e979b6c714255b3d324518e2a4af6d99e444c1558d32ecc517257976c733d325317e608af36d8e6998a2bd9e3055615ec1374d31b6c7314cf4c98436cc4c8e0e20f234a547bfaeab087d37531888b19a6ab2ee5e36d0733e366f))) (k 7 17 0x1535968a9ec1c3068a90bf42ed07a2c6d1103daf260a367ea1d3da3abe1ec4b20e9b27e63c6d2b678bcc4494a22a4c6d076d9563f65e4c52f4dd49151a3ab294aa636d2954ef239d1497c5497cf762236cf24c88a3683b6d534bf4619f835dcbcd7cab4a5534bf2aa7))))))
(br 131
(br 153
(k 8 19 0x32d9b1035ef36258c68708729e5e7b1965d8cd8c7734dc31d2e8e9f06fb7afe4fa5f7717157b3e32cb9a7e5e60dac63ca940d5e5398f40d672bd1e3f93531f594f86bd25552df3d5445e8c94496b935749eaa288aa44593e5aaee5e1fcd75fc9f292a8cbeeeab07f438834f82a74a5aabc7f0ac61558abdb8e621cc708e9f5d8314c94f94eab21c5b61e0629cc3c0cde05eaae8d5dd3f7f0c532cc94fe7e973b0c7d153752551b5ae25bdaf27c34cabb7af6b5ae6a4e3ca4ae6a5cdd5159eb2495494f6ee2ad7715eb2dae0a63ca2a969edfd779a8af304658f5c309f8de3e8e1825395657c0c5a94e4f1845398e730ddc38afb98afa5956a99d93b32c9f31e5ecf)
(br 146
(k 8 15 0x16f57c33da74718ed0d4d3b14e6eada6993b524e232caf4ed0263d5f54d47324a3e45224ecdb2ad833f1a3634c7608e2634c78895fb0860d2ec3cecab57d539fd5c57ccf608a3abeb5d84e213abce052262c44b1b553162251d539fd2c36ca5b3cbd60860d14814bf024fd3bb08bd2e4c5b8bf4a9860d4d719e8c10abafd2d619a93d1825ea7b4b31e5e6bf579d85866a6b9b75f182b8ac23dab66dd4c38ac260ab73b9fc0c51e6ab88db9f8a3e2c5ed5460de4c59dc6c19e55d16de4b959a5a360bb5e99f45a38af46ccb9a94b26a9ea8b4736e7f21)
(br 90 (k 8 19 0xb59830b33cdb57e6e33d31a3aa74515f9baa31d2aeada96aa9315568ea4bf51b296baaaaa2a8e85c8455d3757e8a57d5356d557ea8e57e96a4c8c81a8eb3abeaaa92ad9035ecc7a9a460ba4cc0d31284b68cac13569618298942cf8d8275323e9836d376433512230501586965d9613058e98aaea894b55dfa27ca3a92a5b3e373b0af1924ea7c55e3ca8a026f9d8adcd6162ad0b1ecdb1014bade42e96819bc578ceb798e54e3ea636d0b176a594e9f23ebe31b353f545475512f4a2cc521a39792a6afa8eadcd521153bcd15612629ad5549df9454150b4755f2da306beb4aceb091badcd4a2d1f624ed832bec1cd455adea59523dd4d0b2da7ea3b47d1860ac3352bf31ae8931019d9bcdb42d5fc3cfc4c42e48a2da179568cc698a4ed767e2635d5a561556c6524cb4eea32f) (br 83 (br 188 (k 6 11 0x1cc9aa433d10a228dbb50146509325d825597a4d51b649f446e6a7e97a9ea43550ab36ccf9ba768d91b5166a30642590db5d95e6999e6397a27b3f33d1b64cc44fe42989039aa368f) (k 8 18 0x34c9da6b031831b2aea8a068d93b9f89bb5eada867a9089dc6eaa4789333e621b685cfd6397e1ca88bd2689ae451217b6bb692f17b6b3e96d9e840ed73d6142a36b3e87d9ecc431cbd304fa4dce89aa5e7d17a7e8fa89256aa46c97dad1e46d2f25e7ea06aba3690e1d43cd2423063626e98cfcd32ecfd40d5746c8599f21c3efcbd93e26a7d4f4134656593f9d26ab0f4daf5088ea6a9ea84b24789333d2f15e69a376b98ec41b6b9196d624d0b36d2f17a60dacc3b0bd313a4fd5f4bf0fc12a64fd2fc3ebcfa324bd4c4bb2c8af33d2f19eafa5f6b27d43a3276978b1a85215548f4c49fac72fc3e544fd1b5566a4fe6230467e74594c66e18e5c97a60cfc9d5465f5d)) (br 76 (br 181 (k 5 10 0x2aea5cdc9ec8c2bd725ec853b1a65b6973526b0346d2f) (k 8 19 0x1659bd142f68ac0adb214745166eaac0d1b0db42e42afa3b3f137a2a3a9fa373b08ee0460ac3699fa362fb01584c1a2a4335216a9a3a5098a51d5b5555328a69d2d1b9a8a9b06afcd67e51cdb4d67a516462c33f5465f5d15351e425455f91a364751b9d8c12f4c59b9a54866a2233548c2f4fa62cdc56d539fcbebbcd28a5150352e6a9eb4a8d9fa2ee42475710cb9faf65169634d8381a37355253d48c3f67f2faeefc81aae9fa7691a369092346d372a73ba2ac22bc3067f3b444a2c0d1b4866a28f370c181cd52318a4eaa32f46ebbb1276a99fa9f945475615466e2a34591a364fe422bebb2bcb6b066a46d5313a82aa73715f9acfc9acf52327f2faee8c5751b4866a714d32f68aa486e9a6b6cd51b5c51d4867e4756d2f6762a33f97e549ba068da4257e7e5953d556761b73f97e1c95)) (br 174 (br 55 (k 4 7 0x31ccf314639a6a8a9681a368b) (k 8 19 0xc734d6328f5727a98a467eabf4b5446998e6d98a60cfc9ba630327e98c6c98a4697e1cabaa2b1a963f5a64d6068ddacafac6a9a8e97857e8b37555494f547ab8aba8937a586dcdd31819318da2c6998eab9313f55fa5aa231cc19f8af33e064d5318d8af57c9f4bd5115eafd2c57c0d1b4586c699b66798e144816258a33ca52f57b48c972ad824f54752498d155113e4795f4b26e98c0d1b458a44bd3f55a163d902439264bd3f6d8d331d0346d2f678dc6099e6393a629722ac3f9af5f23d2f4591457e62a3a928e8a1165319ba6a97aa2a59374c6068d8d734cdb33c5e99ec731491a7ec13e94c579ba699314bd9e6398a31cd355d5152c9aa630346d1661)) (k 5 9 0xaf8afa5cc4a3c84a5aae69c8d1b15ea59a68dcdc69a428dcd52f)))))))
(br 107
(br 151 (k 7 13 0x28ebb36c29c9931db63d97618b492f53b92cfc9f8bb42ebb571b69fa17510bb609464f53b92c544555e2beae918ab27ca52f4bf455a76b06394e8733c4e8d69f9d813abd2bcb94f9836b459112e4bd33d560de7158c5b2adb636c22d5631d0e525b6891cd7733) (br 159 (k 7 13 0x30d5d64457647571766189ea64a35c891a8e4993291585215e971628bd1865edec471cc5e8f65c9864cc8d83251766097a2ecab53b2a3e853b04792f4bb17abf2e4ab9293b51e662fc4eaed86d519e6d88ea66f22de6dceca5d1d1d929374c6ba2ae662764fa5d331fd86fd) (br 155 (k 6 11 0x28aaf52d3329661a668190b14e99b3cc31ed8251d8457a668190b48cc360947570ab1ed7b2fedbae8a5a646fb589f54cafaacdb458af33d4e2acdb33e66fd0d355ed6515475951d9998711) (br 175 (k 6 13 0x51976b1d14b1d449dacb4b17627d4657ccc58ed62748799abb031613064a91a621874b2ac9f4ec7f24a3f97ebb2bdfa525514ed3d8a8ab4ecc3116558fe28cc39da7e6617f3b27e0757) (k 8 18 0x1fa6ad5c7b18ea32169da464992342d3e1a76b1275728e8eaf15e6f10e7f0bd60e8e6398648c931266da674757a3c14b4f956cfc944fa2eae222971fd86bf11e3d8bf17e9db1c5fb46bb34d0317e7f0d340e4a889aa9f1255593eafabe3cc7b3e2d7af23d5728c3f511495b334d1f8fa396b4ecdb30d7f870fd356062bca399b3c49529a9a462472561c5fb0e764466624299b54aba47110d399a429ebf4c8b4e24285d2d334fa4725a3dfc1a78f478de1fa889ab570e669a3c63a8d3e575251bc25c5b19c7f7e9aa88b0d7e4cd9f772569e89767e4a98aba998d544495a629dbf46aa222652b2fdfb6b14b22d3e519aa6099e6dccc9ed7490aba1cc53a7e8a27d3b33e6725a3dbc7ea2236e66ae94b4ced66196b61cc35749dcceaf67)))))
(br 103
(br 151 (k 6 12 0xd331c69a4ac398f1518e57a161524ca2b3b42ccbc38ab42ccbae98b34a64d54c592cfc4fcdb574c76554e57532266d62a55d5ac6c1825791c57b4d5f2aede1b76731d47ae96729c8751d524ee2b33) (br 155 (k 8 16 0xba1c992bd5253b17a9dde45aa8450a969fafe3598a4fd4b98b2c28ede2a4619996f90a2a30e7e2d6a30fccba58c34cefed50d69885f9966398248a9d332d49950959484c54c57a4d4afd154b3153117ab6acb599d85aa84c3a4c6c559526098a30860e94af0725fa44d55a8af2f53b315322776715e9dcc54e2d56b276b5946af3ebf41593ea631b31cfd5454e2b31b52ef21fcaf31d516184c6df4552551159a2acb4b17a7eaa66711) (br 175 (k 7 15 0x10346c30e36192c11c5615c4919293b7ea5c5553126cc3658ee5ea921f542142cb28d5ea70a76a9fb670aec6c9ecf95dc088d93f260e733c385accede2571b27e961492851e2854e4fc6e7e4cd5152c9dae6a48d2509973f59c9f2ce875193b32cfd2849fa4a94a571b1874b4b899a96cb5fc99dac9dad6a35795d182578ef3331e3493e4895e4bad60747) (br 179 (k 6 10 0x14b99986aec4426b3356e236b4845a9864ced6d514b36e66909335ae76fd0aaceec251d8348490cedfb3f) (br 183 (k 7 17 0x40cd32771b30e2d5fa8daba54e4a971a69a88dd66eec1ae2828a14c6768eaa6a713b92b1c9294eae847ad49d2f49f16a4f9dc98a9c6393a649f43998e5f0fa691255e98e6094e8722292ad64eabc7a07399dcd3f30ee1ae70331c47d2cd3b26d30b569a971bc78aea663baf4c70d62a4d53eabcc10db46cfa31d1ea715e63982a12227e9ab31388bcc6cd31fab55ac9d99688a93255757f47) (br 187 (k 7 11 0x7ed2cd357459559a59594a6d2aec6c27c975a94ea8abb0315930c7a304c33886761f1e63cccae8c36585aaba61cc4aeccd217e890d553d5255d302b6d864a1f5254cca726cc36a95540c61aba99d6573414819426593661cd429cb530d79326aab0cee373f) (br 191 (k 7 12 0x46d256cda760c2f53b92a367eb1c494d5444fda594528b5d545a624ac7d2e4217ac312ea5ad45a97b2524b5d8d8fd236c319d5795b9d97b2524b5d9f85ed7448b1eb58186f34d4b40cb9a9669aa66747) (k 8 18 0x3072546c8595bc191db9898e5ea6a712ea59dc4eca77e9714ee4ab0829eaaaca973b63d058d93b42cef871fa4ee4a302a5b2f3b415358db1c90a6616a61cc53d5742bdb6a5b17332c261cedfa3f55d52c7328cb0c0c81952aeac2a5ccd961fab529cb8acab0cccc36a860571aaa7aa495baeaa65b6c33f13fb09a745327212e657996c79619dd2cb8ac2a5abb33929254d5312baa2a63033f4b4b5ecf9735e5715a549c797158716aecce222d55d49458559bca4a1b662cd549aee0c94aba5264b5b0cb6e59d5264a5967694e1c54cce36262b52f4c1192609f45e9a4c32664eabc18660d16f250869d173a4cf1652d51b6a6271182578bd3056d4c4e26188c4ae375b0a925d5d8d9b70acc5a5afed747))))))))
(br 99 (br 151 (k 8 16 0x46d0b36c2ed1e8889117aa165982294c1324912e63636dfa46c934ed0b36f46a715b36eba2bb3d4d62a575474c5374d6368b115859966d9767e9554a6364f53513e4998358e16ad9b65dcfc6dbf462a6f1bae8db3f51b1cc4fe16cd9166d9fa4de375dd1a64216a8b1a628db3ed767e26f5d8a95d8de546598217b554c90b36f2614260c2d5b36eba5d86dd75fa585914c47d2ec918dad49d84fb2c6b36d3b2ee7e2f5717ec945d906cd96f6dd152ee764453b10669a7cc9259b30df3b2b8d9e6daf1fd732b69db4d0e1c49f21cc9a2b1b66d5b4ecc608e3183f731bdb733) (br 155 (k 6 10 0xc35fc9d987571325396a9995d4cd79b0b2c4fa8c27e8e91a765749929db6fd0db99c442674730d3b67d3e5fa7f1b) (br 171 (k 7 14 0xa7574a5a1699859569cbd2d1b4cd3e69e3c28abd5c64a27e529d97399dfc7eb46ae93b99dbc1a7219294560a227ea66af2de5d96a2f64aaea4643afcad97625c854cd152ee7682ab246cadd1d051827eced86a98a2ced7b2ee4613253b2d3b28e173f) (k 8 17 0x58d8356c65a668d8fd297254451b1b73347e3c135a5c853392892d1533285828895d7eabcae93b8d9fa889453f52152d5358e4abf2764cd961263ea6461a46bd1973b09f9d9479a8cb4eea6a39289752c91e4ca332d3b7e86da9299d1cc314bac8bd3f6aab0cee373f11b28c5ab0499b2cfd9d826f1e9d9b7253f4cba9b0685861abb1b132c3846d7e479169342d6acb3f49a83d2364f214bb5e8bdce93fb993f2b34b9dc949da4a7ec44574de32e9652da733a3dfc2668fc791b13b8dd2d5148533bf97e17a65a929dbf4659495867632d7b2528e618bcd55619dc6e7f77099b2e8e32e768593b1829dd149dcccb895ba997962cc59d94b2ed3b91cfe4a48d214c491ad4a74945fc9d5aa4b3b7e83157b254d5310c6cda7733544fd88dbc4a5214ed331794cd159d933524d3a3cfe3630e51cedfa4ce2367)))) (br 151 (k 7 14 0x8b0519773fa3aae33a6eb504596b4755e3669aa36b1553167e7ec9499ad65a81dd3a2bac6ab42c93ab8b398b5d0db2f67e62c956b1966dcce8e5446291665ccd0e574992d66eaf13f2d6ba55d51b5a4a55c67133b3a1caead699d1d3757a7c42c935c9765e9824fd3365898a2acb2e4bb6d86aa25010de16b5e9a9f42ed15aaad6ae964ae85ed5535576367ea2aa1049e1d5d9f93b8dcc57ea7) (k 8 16 0x47c942bb2354e4b5761c6f0ee6dad4356ae8db0c27d6a0ea28aaa47b2d1b6187d3148f92a5c60a4a6593b32c6f5dd262428ebf51b495b632cfd57d3e558d561a9c618fd4752a6ea7a46c6d956a761c7e982b518251a365ed746aa22c33e83ed746d93eb5222c31a83894552ed6474dd5b6c2cb28c6dbf434d1b5653b54ed6a5b0e61c44b7a96d5988db059aba4236e36a5dac1aaa76de1c52daa519237e982b518269d75422bc8dd746f2d4c362cdc4f88db6c6f48c9f5a9872ca889977928caf34d3153860a84609f4c5ae8d52bd862369327c525fadb2ae2f5aa609057ead48ed741f73a9d93b2f6f24ecbdaa8692bd8b252366591e339aa276cb3f4d557b0e7f47))))))))
  · exact (br 99
(br 151
(br 181 (k 7 17 0x1253991c319dc0ad6f318e68f1924e44cbf5151d4812343991e579229cac49ba164e85e47a94c620233e1d9f5bcde8b2de2156f454674596f0ce8b454fd39a4c21452adaa8ce515458ab89f450a54f51739455a613d9ca2a8bb7a7c9baae61d574989313e2bd5ca8a6b6f458ec455164191e217393f6de0ae8b08d459fcbf099458869f20c93ab8b92fda64b2ae69d6c698d38a89ba2e72cb) (br 146 (k 5 9 0x159a3aa7570b7d5e1627d966d9774545430596489a73f) (br 167 (k 4 9 0xdb08f3796a4f9b79b34c9aaae8ed6c69a6acb) (br 195 (k 5 8 0x872bc932ce629bb0b2168b2ecb8b6c65976859b6b5) (br 100 (k 0 0 0x0) (k 8 19 0x49c284d72447d2355a3054a589bf0dd5e0e669a0a6e94d3e0dc5349c2cd58b64e5576989354e7ecb08327d3214c37b8b6cbb137b7aceb98996d97610c5b2ecd3659bc2b65d9966dce545456ae42cbb32cdb45485d16de56d0b36e4e8b0576169bce5511b6fdb78629a7393f6ae292b3c2cdb2ee7e29335514bd3f5014c64eb50b7b06b998c5b24c8b2d6161a645aaf394549ca3a5acfd965bd5711a8aa648ead5b7a3))))))
(br 131
(k 8 18 0x1984edb0a509d166311639a4d1713b4deee279578bd3c5da2e15d17a797c42c73b7a4e2d8a788c5f16a5894a3155a2f0855095a4b19d163b852a2cfe4185c94a26491569b6588bc24d969d8b66de6cd74b9bc698a52c5162f53626d266db4e52d6742cdb37a2e5d8458b66da4e6f1739aa937745e9e8f052a2cc66d9268b917a790b1369336da753d1f9f08b55db6498db45c93aae934794f4ecde5555359c858de6da7a8fb7e3cb7a1649da724cd3c2c7e24e5b42c8bc789bc2d3b20c8b32cdeaf09ca2d0babace4dc4e5099bddd6b59d5b0d1ce5314dd16d5977570ddb2cbb22d3724a65c2eae51551b5acf93cf95710b3144fab977454871e1b7374ed89a789daef9f59c9dd3e969f)
(br 101
(br 139 (k 5 11 0x414a2a7e8d27e9b2de8f91eab97a46a7e498b94fd3ec506f4fd7a2957e5c96ad3) (br 159 (k 6 12 0x42a2b21514d315d52cc63aa768496a5ebf4bb04f904bf3e8bd36c935a8c1ae39316cbb84ce42fc9724cbd6092325) (br 155 (k 7 12 0x2bd1d1a69f36cbd021a165ae4c8bb79a7390bf61ca5848a2dbe9f1113565cfd17a62b4d3e06769a7c9b1dc962baacdbe162fc9722cbd37b0f6b017a3e994384edf84314cd317262aa22992e439a6990a6338fe314fdb59b68b4f96b57) (k 6 19 0x2727e93f4b54c085dbd9fb6acf395249cc754552d29ae89ca968ea535dbaaf22735d8885dd154b4e64b470c55450b2d672263454e521a3d5c84a529a89ebf525a3aaf4f))))
(br 181 (k 7 15 0x1cc8aabaa893f7b5bc5b67a8ea4a5ea6207e61e9c859925732e9f9ca2b4b2128ad4c2aa99606de5f9556fe3e1454fa16566776f155a2ded877e817b6faaaa7394854588983370aabf4c5292aac2e723f551988d798a69945889fa9f1838f4ee6f572968aa12ab9579bd3c272a2b1f0babaeeada76b390b304af2fe6ed724a316724452569ab62a7394953717) (br 171 (k 8 15 0xaec05551f4a1041ae8fa8496ac51a6ada76a5b74486aa2173924e69cc53b52eba29684a2ec5186dda966dcc68b1115b0af56d169d9766db154b2b23e8a184b0e8296a61c2c56ede6db3e5fc9e72ad28a56a7ea5a2a1639f134b5204a290b314458a22d174fda651d1f85c949fab2a4a96a2a22908ad264b52e4932bc57ac58a56d3b516a24e56f4dd1f4fe164a53918a5cd149bc564ec10bf9ca9663c5d9b76f24a84afcc98b645a16afa3a76a784169edb0b6a7cec9cc2e6e2ed4b29731176a5c95535454f2174727298cde3e4e5454957b4ee7efd) (br 71 (br 136 (k 4 12 0x28e98a92a2c9d2552d6735d1f23ea3c5d4f) (br 146 (k 5 9 0x5170e62edea5d1d4f09f52d366d9773f27ed727f17) (k 7 19 0x2eea9c2cbb36eba6194984cfca3b0e43abcbf34eb995da3947c9dbc52e7f6735c84973526bb2728ea5c7c47d7645c5ca2a7a11a6db1f872fc6db1685dbc84abb27a3a9626347b38a2c9cbda7836d4bb2db4d31946ddccbd9f93f4251d4c5358fbf43155ec091d8f97a4fd1f61c8fd74c345e72c1))) (k 7 13 0x27e7ea3c2cbda2d4b13e438b627cc31dc7f21e164589393282d3d3f6dbf44fe16c1306bdacea5a9e6dc444fd35a5adebd9b685c941a641ac4b53745ac9532454d74c44f89f30d363f91585861cfe6b39568c345c9aa1725608424c3aaa3b3752d4f69e221a6af14b60d331f2fd4f0dbb7a72a5cfdfa67)))))))
(br 147
(br 139 (k 6 9 0x2b49fb5ca9afc2857e6cb54c12625b59353c73ebeadadec9cc68b11098c44c13768a5ed7f5cd679ca8f57) (br 107 (k 6 13 0x444809726288f1fc5595a9e97250abd3f2ae48cbd3241d2f37d749a9a65f9aa5ca2b091aa2fe22c3) (br 131 (k 6 13 0x8b53d0923cc13546708d2f4b5425aa27abd6e84291eab2f44f62abc2a6ab13d8a9732455a5e2ad1e2ac438de7713c635792ed307b45939848629428b23d8fa796abb0ab3252e5da5edb) (br 75 (k 5 10 0x2da46a7ac12b42629eb6d426c926143312e450cf48d57bf4c918a618a5d3d0930d7f11) (br 71 (k 6 10 0x5e902589922b5868b087bd9ec5e5169f8feab2ec289ba375163057937532314d335612354bd2fcc1374c524d6a0ce4e506512fcdd1fa9cad586af) (br 67 (k 6 15 0x264c3050abe7aa2a129aa62d38af1ad6728531338f64c54f516aefd0abd76629b9315955d7e931a2c441f8a633a1220d860db316aea29827ea2c7e95b09262c35fce42d8e669976324d3459332f) (k 8 17 0x17a8b0a1458ce19ce6db0d5848d92f56a7b09bd75794589e848f65daac2f455c4516c30526eea3d5c7b4588b97a4c5a8c62d8d62ba9661956418508c33748e298ab30c2e314c32ba2c5597e932724298256a0eae26a9ebf4c127ad528b1126eafa8f57bf8bc94298e9c7ea238f12661d1cce36ca7a2c9920298ad65eaf02f5fa9ca22af139a6354994444d8b250ace98bf4ce0c32e5b6a5abc8324ca64a4ab3d8c5116a7afc5fad65e6f0677e8fdaba72285aa608fd2f23f662b3d5c2ad0b36f1e30e8e67578b513a38992bf979dc2f5fa9ca2229837dfcce4c537057dfce6ae2f4c13149aad65e2fe671ec9b939526ef571165a89da7cbd7e7f)))))))
(br 105
(br 107 (k 6 13 0xbb3144284fee2c8a64e248a63250919294a8f04bb025dd5d174de8aa890945cbf4767290c44b598f4e54b92a128bc1cab9b25f97663c9f4ae8a8aa7f2f) (br 131 (k 7 15 0x294c52e490aeca497aab0ce3786e3149e2e4fe22eff53c7f59c4f4bc775d8a129596376c5c5c7755a1c32d565494253d57524a13fd72528ff0bc6f589929709e45956265764b8ab629922f5492856a8f1257f86594cab8dd0e21d67138771994b2ce2737af61f8873fc264a565852904952c5562de8c5c8b77b3186f17a8718c9eaf) (k 8 17 0x25c51d224b9632553c2d68b17b7b4adfa32e7227c7f2bc571edaa1fa6ec26233707bab8438b59bd155709c4f63d67579451965daceaf4f8b5a2c55d6713c9faeabc33ad67226eb3a4aaf8a8b59fcbc9b08f5e9425a84f9725d97a8b11d5c98a5ea645c97e5ed3c4c4b93b8b94c4ceb57e84fa7e991bcab90e8b53c216af364ceb5978a4a635717eab9dc2d55e5fcddaa61c978649ab31244b1a29319ca7f5792bfc4fb0e90842a7d3f9c84e4c94853ecbab8b14c53992898a4250d143d14a53255aa09da29699baa25a67290a7c27e8a9baa35f8884957a529566296a9f3f898aa290c4428ab4dbd3e2f4ff3909da8f574fa9f25439395452118a51cbb98d145494a4e57a9fb2d2513a52942d55f85d9395fb549fc95ff17)))
(br 159
(br 75 (k 6 14 0x15d52545117629176090956ce45f81f58a4dce55f8bb2c5f996324cb4682e91a56a4481604b127a56b055236cc12048fa2e5fac58a4d8ff2be6b250c32c53e1ecdb52ccb5f95655d3b304a1365fefd) (k 8 16 0x157571ecaebf0cb10d7e774bc8f11f1713755bfc36d064ac7b5f8bf12d2b498db1ed3ed708b98684b5d5a608bf35eae35c5cafc6bbfe4a13f171dd9697aec5dd8f2ee771bcbb51d7e156218f6bda5661afe6e978bb8b8c32ae4faedfe1529aaa2bb4bdae671254bd564d9175d884a4aaba5ebb6b9965b0d52b5766086b8ee33aee4a979fa7306da76499565d95cb3bfc42caf1f22a60e4b2fab88fd5ccb2ba8aace92cbc55a765dafcee55d2f3ff0e0cb30e7a84bf53955c4696b2508f30db69da9665976bf0bbaea4b2fa38d5aaccb2af1f2aeff9b82923fb6cbb4693e419572509f36cbf2ae4b7913e498d655a643164a9cc25aeaf))
(br 165
(br 107 (k 5 13 0x495391feaf91ec12fc95956af0c14b97e4313c8496c5f99c60b0c6097e579cc9288daba0ebb) (k 8 19 0x2e55fb892acb2aeb8aec671cc1fb57b8a2c0990ce3baad966ca5cde22c4f59e9e4789755c5e97254d149518a6a84cb14692a4b1244b92d4c94baac4599d3e3989891e875fd4f0d545b5e67c9755ebe25f7e4ecbd55e9e9f5dc1c988d92d5699ca2a4d55751d31262549692f58a21c9fbda164c5499ad1498a6b0913192b0e84ce60eaf196c98fd4e467a389ca5371252672bcbb306aebf1924d8abbf4ad3243058664ce52e8390e4f9aa0add5d16fd2af393557e398fd4e4d513e45c1d762af393549cc1d5eff))
(br 93
(br 189 (k 7 13 0x12511ec32ba515153f64a272976196aff2128a8b3e9e7224a5ace515abc7c64d3b889534ee7230539ab86099339446a2444d59093984c5c27e7290aa2a4a6a9ea2e1ff393f52128b3154549ab94945c45cb59ca9357b389f63c7ebfcaf9d84f64a5ad14c1c26bf07) (br 195 (k 5 13 0xa295356d8f59dbb4eeaeff51c57cbca7aae9ca13072ae26d5f4ba0e84c5c92a2ad7) (br 201 (k 6 15 0x27a9aa8f0727caf29eff2fd1f24b2f57c6ba3e1fba36dc9f1b6bcb1e992d46b95e7fb0cb6aa290c5f7645d9613e8397e7f9ae2cac55462f394a48b9af452a32f2534f28a8ad27562d51735e5757) (br 207 (k 6 15 0x27c4ed8357da36ad3ecb69ca3abf072bcff2fd1f4bc92abe314a923486545970b8bd277722c88d2a5626e892a2f6d625972da7f22f519c8b530d4f4bcbf47dfa45cd790a2b57) (k 8 19 0x494a3abe4d6b707084db4c55468eb38799dab69f2bc59efe83bfcbf2129cc7c41cb522ebaa2a4b2f14226238db4c557d51219512db5d0b8629529ddc898d44b21aea8a344aaa5626e8aee259724a5aa2e47cff6d22f519c93930cbf47cd78a8ff51d0735c8d9093b3fd4f51cbf29f2f1a39caa297aa71f7ed5c53e0e4f95e7f97e8fa5e4ed5144498b12376a2af9fb452767ec8515abedc1969f8b95e5f9fe1fb3d4c53983a5e1652c4dd47eda5b4dda2b2ea7aa5491865f95e2bd178fa5e6b98d164dda2b148b929a2d44929871520e6bc849d9394edfea797e53e5e4e54f8fbf6afab)))))
(br 171 (br 69 (k 7 14 0x94b56cb272988cb304d9324ae962db30e6ebf51cab0c1a2a4231456aa672a3c5c2b4b5659b25c98247c1c3f58630c9f5f992ff1563bb1e14c3f32d0e1973710ea8a17390bf32e72a7a62fd1b692c563ea38414c2279054c4b154d145f96b1dd064c87709d6b3927315978fd30c1fa5e858ee2bb5456a4add7f85c55992a2282d152152547183391573132e0eaf) (br 63 (k 8 15 0x858509acc320d5232d0b56c7fa7685aa76b9c8a1234834282d6732f47c359ba5598a61bfd0735c57ab18d3765e18d537fa3e6b90b425512bafd695211feadaff39d596c9ba56978b5d456d3150b9ca9e1ff394dd4f7e89c8c2591b6dd186164dd30e368b932b62d4b9304d727cc385a566ddec4c87b53ca796d0b4dd1f3fcfd6193e314a52b4b52e53741c3fd8ac1365565f860b5cbf6d95f0ad30c869f2fd9697) (br 51 (k 7 11 0x263215151515e2fccb32456218d7354c92daf68d2ba94a4abda2a2755d9c846a1258db49d262aa9425cb135da29baa92422bdfe97860abcc98f8c32adaf0b0bf2e4c132cc3d58db2fcc3bd8cb30cb6fd) (br 45 (k 6 13 0x29e5ad153945451cc53755e6d8af53d9707053d0943abd5f83cdcc3216bdc7ca7986af8cb8fc5c47cc53755e61bfc12f454e64a314d584986d7) (k 8 17 0xb598d2b42cdb30c83a16509ba6b2d6dda56830d759d1755b7622eb394c7711f239ad9611f6599261a7e16958c353db69707736d5632c65c2c6bb6d2b319862d4d61acc3418bf47cff4b82d5253bcbd4f47c3fcee41cdc4e64a84932d741c2fe2e578af839ae45dfe8fa5f562b17a5a98635d073fd1f4b89cc5d4741cbfb5cff47c2ad2b158d636c9f2d4c64ad06afc984295f9306bc9a4249b751fe193c45d07658c3d58d66b8cb59d53858d795a766d84acd725c560dab627d969d87721db66323e7fb0c21cdb4b9092e4c5509075a9ac15a0d5e1ae83b6caf1adab22f2b15e6ba2e7fcec1ef270b56f8643132929723fd861ed210fac12b48f3f42b4ad7e35d076d850bfd0735c6ba3e9488330e6e30d3f0b56c6bcecdb4ad5f7b))))) (k 7 15 0x15d139544fd456ba54532544fd5acdda724b4722b6717f28f3912bafdac65b3695ad72f9bb4ebf13b5eece0c3aace5094555f4ec9ca5f519bc7c4b9934beceff1832f4ab629821fabd315b217345485096a863264872ad9707))))))))
  · exact (br 107
(br 105 (k 7 16 0x4dc5d92e55bfd094fcb5a761726c98a5ebfd5f23d3f55845af4b5b368491ebf2ad3e85bf455a7e7f8a527cc72fdfaa349cab88b4f848a42bd314b92c61655a4e9fc94ae88b5ee6684a4a266dbaceabb5a8e639254861707) (br 130 (k 6 16 0x4249930d2b18667976a697a02e93f1f5c9229fb0c5d99f09989318ea6a95bf44c5374adfa85b549ace507) (k 8 19 0x1328727ccf61c67dac6f10e4fa2d0930c58a42988929866a9349d1f4bd54854c1ea223a4ce4307276b5ce49fc958a2e4c530c5691e6199e970ff54d164f11e6796c4591e6799d3f1feafccc224937f93e4858a6a99ea308b4ad677faedfa2646291c5e95e8908b5ea7d1a3f4d541d2519c9babe1620e4b8be45d7caf4fccf13f83aae472fa3cd964eab1fe3f4ad3553e6794609f24eae9ba2d2711e9c89e9d8de7faecaf2c457b3c45932579464fae4d508f45a4e3ea7ebd55a84ab9fa5588f28cd53042b53e47946609aa17a3393e47bfcde51d57499394dd35475576b4595723d3b18a9a9fa931bc5e88baf8d59da7c1f546cf2724faac679572792827d176b08fa8d2749ad6cf0d5af99eab84815815d5d5a6a8d91dd1e33a2d3f08b19c8f7ea5d86bf)))
(br 127
(br 131 (k 7 14 0x1474753d4c8d333cbba796b2129e28e8ea9b215aabb3f32a8ea9f390ab34d5f33e9e59511bcabb354ec55867abf4519f871925699eab5a8d327cd545cc411ead9dc270ed56519355789e5d8bb2bd1634c8723ca32ec8bbd8be95ac5355493253f33) (br 106 (k 7 14 0x13333c9f53c4f54f28e9bccc99cc57a5494a5c976d330c3f66246abeae95747e9e61afc5d9865fb24b59214cc9dcc51f3392b4cd454870e23cbf0fc67bb9454c6ae26aaf27ccf9b91f574a2ab649cc4eeb5) (k 8 18 0xaf2fc19c7769aa24da6a85b2ab51a327da6bda6b331ba5595223ad35a9b2266d353c67a84b55e97637586991215a916999862ecbf30d3542e72314c321739abab45a9765597eab8bf216b56784ba6eb54cc2654994a67576285c95ab56195552592c12426ea9a47c535a6bdabf310a3cdd3990a3a99b58ab1b26097a9926a8b2ee9e4c53547d2b4844d57e559baaf2ed86ae89a9a664d1c30cef7718aa8cdc62abf5799c444a84caaca14cd4f1468ead45596ad3628b510e5894ad35c85aaac47b4d76146438c52851ed35e8047b5a9e8b2d57a5ad9b58976d3294ab5f8bb2fd822f4bb17ad305592f6b53d163eafdb213398a22c536422e629ea729aa9e9596abf6e88ea654f1573311d4c74a1df7ec5ad59e12bc3a5ca499c478a62d8ce5ad1c13e4bb6e8b98a724c4dd4f63f574fca3ccd672ed86fd)))
(br 103
(br 131
(k 8 17 0x1224cabd1b28c47461928af15ebd24e80a228ea45322f495274c52a4fa49cc584b742a461928a3378fa29ab6a7aa984b2490867182ada8cfa24a46a3b03488519f4919993654d214dd1d4c4998e49157a4eab125486d6858b5d9c15cefa312d7b4d98e2f51e31d4768d5f5ed0b519a359c4f64abba7298c0d56d316569d9b51e670513e47abe859565784d55e4f1791c8da349ab6d34c55c24bd13e559024999291d4898a3a33a668d98e699f4304957e88f6291a859a67309e55ada284956291a69a16af2f47a09532e06bd8ee4198e4f91e699cc5e9a685abc98a6691ba849abe55a16a495f354ceb62bca9a4cab57e4eb5)
(br 147
(k 7 17 0x4acab2fc889fac51ac7d266a7a845356a6e97e85c7c5590635888aac9312c439ad2b3392b25c6e218a9afcc92d48f94288a5cb60c18fad4c92f6bf59ce6495116994f4cd8e8f1428f8b2d34d517a9abf44acc3bdb1e63c451fbb11fa69475162247e4a6a869a146e9925f9a6bd1931f2851f9305aaeeafa3cc623cd6398b56197e18c7330d2e30d3631eb52fd271b)
(br 155
(br 141 (k 6 11 0x6197ec527ca30c661e5c27eda9b13fb6b4aa9132a7a125ab4c519365351d4c4d24aa8a60bf49898335) (br 101 (br 153 (k 1 1 0xc3) (br 81 (k 5 9 0x1bed6990c5324bf34ae255a8b090fa5784f4fce6b5) (k 7 19 0x1dc9f1bc2d5153e8234890e315352a4775789121c2607e9f1dc13b78af1bcc30f8561fb531dc6e6b0574b93e3b90e9b29e5ab4ecda56a398c07d1bcaf4b8ed8f30cd62b8ee5f8774f87727d8f4d89f245154acc6431453f6125a93c3f54d175594d6a661cbfa3b1e5b0ab30c6b18c9ba9b1f3f0a7e6c2f0fd4d6d7676dc331dd2e31a7e73))) (k 7 13 0x15c88a727ea5d332229c9fac734c418631b93e3b93930498c443593648bf52e4246aad49e17e4d86315a5ce6998d56984cce511304fd6389126cc31aa56abc4f4cc558c61fb4c7eb1c2f6b1fa8896f31ed6485294770e3f4c1536ba23e95c453928afd356125acab9987e9827d1cc9cabc39a5d6aa3)))
(br 167 (k 7 15 0x5ed7f46cbd8cb2ad3e47e076b17bb5a3695e6d5f42c46d7f64e7ebda5632e077713ebb977818bcddd0b9f888dde57b706746ccb6291eaae9cbba064953b69e7e85e1cc7b3685abec9858676afa5c4d91e585262b9cd3f4cd0365939515294d4d340ed7671a68584fa5caf40d962bcd3c9afe47894a737761e36872ee4458f30f4e24b77cd91163d9bbf971b585a936c161e763f636c7) (br 143 (k 8 19 0x1475f4ed0b10e314ce1875c4c123987cbabe1b9f4b898fc3c249b21d4613b9f93e31afc929367721d05398c9272b5818992d50557d1c264c3b89828191b3193f15936af9494c45a93261b048da548d99703cb89f5c4c140c5fe8ec9ac6dfa173feb95324aaea124d9874742f6e245151035191e60996b5a22650fd0ec9b3ba069fc6c9fa0650a2a99c3a5c4ca12999860fd98a7e9ca5c848fa48a7e9995e670c37e9527742d6a4ce0a64d9c3391e8d933348fd3147a30d33326e22d582c7) (br 175 (k 6 12 0x95a5c4f97f1b15637a8ca4a3c46d2f8759c4b93e4d83196cd3302818ac1b0e64d92d1e18c21caf39ced336583993e2f8d343cec8290e1386e4b5189728caf32cb3e0503b5827d9642a5d332bd8747) (br 179 (k 6 13 0x1354744e66a64ceda742c94a6223c569be122629da6a94c24b5477464a53514584cc6d6ae811c9b21cc7519973b1964ddae660b64da5d8747) (br 163 (k 8 19 0x6586f51992146bf468628fabf4b98e3f5356e97363d1113e63ceda657c9428ccbc58da6a8bf1c89e698895e86597b8b354a10cb40e6250c746d1268da0665b14fa1cc9f19d031dcc72f846952a327e319cd0334c7731c9f25cd22626abf55134d2228aadcd551314d357ad45a97e4f93622242b145b52bcb8a14148e690ac9126c875193b595113991b26c88d145f96a695c52e146b12a4b5698ad2c4c5819115a4d557c249aa528ea5613e5e9cc912bd6a2448ea6add46857922b54b8b55084d9464b4ec35a076b16a8f69a640e64b239a631a560ce95a3c23a56a32d88f31c5623ca32fe9de3d361dc9b27d3b4ad97331355696231d6a9995e19621b2e1591e31ad49b4b97ec3) (k 7 16 0x9145458521bcb1698e5c5097e69ab2649034566a2b397dbcec92b2fa742c8d9a623639a5648ad495a370929b5d2fa64a6b252ba929bc92a37874b85fa5cae16a4fa6b1b0bfc3a5cce262909228aa569761ddc46d6a2d4c161a4ac7)))))))))
(br 131 (br 133 (k 6 15 0x53c2d4dd2ad9f27d4f57e8b2516aa7cfc57e8b3b29e34e4b39156649a67ea2231c55a843155669abc55932a7c44a7ad76590cd53709fa3d56439365e44fd565eb155e4fd8f27) (br 79 (k 7 14 0x24b97659aa5ea92af17264a5c628f26aa2c414ab156a2d74998f28d9763f658ae91a56aacb5629056a8a35c49fa370307e4daad922d57116b4563cec19651855d3d764cf3e671775733ec79dddc1425aabd8a5da0a4cc92b7499c1596415aa28d934727a244c92d4ab928ab988ab9f8c92ecb5374c54b8b8a033146eaf5f) (k 8 16 0x15740d6f3190359c66a9abc5f1768f2a62fdfc32cde2b98e4396f40d2726d1e17a62ad5055790521c8f20aaf32e8e93153b7a9f770b54155e47a9f6b24b5f06f15c3f9f98e4c505578af0c91bd465dd7d0f3b1531dd96649a64951d11c92a4ec559c659766299331af96757d3ba78659923f172649bc9134c4c45f5f9f94f17a88acaab892cd6075f5dc629826a992244bd9fd4d1e1929728c8b24e8e8cb92d7c40ebe99a3d4f29f3b4394d0fc3ba1c6f0339bd5d629ba6a9822d55d5a47248887ab97b5307e206d32f4b697ac537dad5eab))) (br 99 (br 133 (k 6 17 0x5bc87534afa2c953b24b3924aaecd430e3eaba2b47d61cf5fa6096aa4a2292a522d6731f04f9866496b1f9ca6a8aa8b3727ac79718f8de2d4d357c9ca68c3456733f) (br 97 (k 6 14 0x26cb691114d5ba8898a4a9ca771f53d3f7e9379a9775155393b74304adb69379aaa256cc12b51b5de4e264abced4d2f5fab522260b244ed3f55dfb05) (k 8 19 0x4c5252d52924b3f59d570bfabc9c3f4fa499623791f34c6f2bd6f24d324a53128a98a53871fa93e8d5d5a8315275faf54d4a4972649ab74d310ea6b245f92e23497499926f928af99d1c4cd2524c9296abf5bc5fa382ff0e34d1cde4967e9ba9f7725217afd544c54d44f1bc9a89f6f14a8f18a5a8de5fa0a46abc57a6e8eb38fdaba9f6b24a1964f2fd6a4cadebbace264a357aae2362725e9e30469193719f91f55c92afc2fd974f15e5869f374394f236348fda2ae2b3a9e9337cec5a91ba794f2653326747b89712e34f55c9ca7a9aa524ca665a9394f49e932fd57533b8d1ed61a76b2d53313d3f6d6aea67712982f498a6e8ddc5291726ea66d64a6ba2f4bf25cb12e4dd3264a4d66623d6b4704ba76d33f68f5753e8a17a4995f255e6b69f))) (br 147 (k 8 18 0x24a9fa3cdb933572ce304a6354a51825ec451e266af5f156494d52b4c55a9bac31a6444ad2d46f25d874717d234d5559424954d314ad3556a3153f69c2c629aa534992b419e8ed514d3551eabd4d6a9308f31b360a28b2bc870ee5798ba34fd2b0bd1dd1f4595e46d2f5f15fcb0889ab574588b8d9114befc98a3e22d1fa70b625af79b1315e4c54588b1dd3f2d92f7761825eae47a5619c96c3a9818a8b2beae4793f8dd1c4595e47d4d2636e23d5795a7f5f2caab8d544b4e92d4d56bf) (k 8 19 0x2ac9304b5e9963185aa12a32ba849cc5749d1cc31963197754c63498aa8b2cb23d869715131418c93458eec7aa687a3ad6af846e7e3198ac7d1c879d811e8e1b8ee8b4fc2d95f0fd164799697618c932cc3146399865da546595f64986276afe5c6330d2a85a5c3251118a959d926cdb1eb5abe8598767217570c3574ae932674fe8e4394766d6b1fb5f18d7b42d2e4a498a53475ec94a2b5f42eaf7104b32e8f034fc7c28e76858aba2d1b255860ce6598d9b4ec18d168d9963551b0c6cb9da7d532a645a9e22cc5b5aac9aaa22226746d8a9f92b32d1b4bb0d7f3712e619561aac32ae6e2a4c553c2f5ba8297e609aa93276276cb2c5ba829725a976414b55e8b56aa7c6e97e829252b4bf2d58a6090554b0c61c953056a82c2e3eaf)))))))
  · exact (br 107
(k 8 18 0xd342d35055cc61261a2e1865e9629ecc5154a467c2d359cab41bd3255a7e5f9765e9576188595e4f97e5d99e61cf53f4ec4c987358f8db2ac67ad6a71575454f7918e5d9b70904294a97ab8979f976c3988a8a2451e729fa84b8ae45ca7e61cc63afd2768aa3e948a2cad1f4c5294687322d033188b40ce29c87120491176849873127698c7dfa33e16d50af2e516639a61a6aba8a9db1cb94c885a3b613f4b0ce47e9429fd242fd4a6a97a3f53550cf45c5815a58d225fa8a9453f66ab9ae88d34d391a65c99e9ec2e2f2f15d58d5145e5e9d8a4c767eab88bcbe729a869aa29cc5e6307)
(br 143
(br 106 (k 6 13 0x13f47146618c357cdc4dc334f99c4bcc39ba8e859bc2e4bd2ecc3579dc3b89da7e6e7f09953cc34ce7a9493398a1c4fe628aa528f45c4ce7a9493f98b3ca4aaa94a7a989fabf) (k 8 19 0x2668ab1c85b3cdb1525da2ac329a1522a47f5bea3572af632a2c72ee7a14657976a91523fd449b988ab98f3753d3d94a762c33d16b354a5315d42d59e8bdac2fd3723db6a394d235478bd5e0619e7128461cd53b8a94d31c45d6bafd5e66cb0b9ae8d94ca9e2d65dafcaf33e061533d475514d54999a172f27e9da661474f9264c962c716bb0b22b8a66a8926cb0f6d916bab8b163b0c6197e54962cf9e863997092d463a06cf2aec34fc61ad667cce6218f6f2eca8d8c679b303186a7cfd339a92f4ed312633f4ce3afd142bcaba5cac24ed330c39ba7699c26922b54910333ef2a11424bd7256d866a28e9da935f18e67aaf7b4d6531b))
(br 139
(br 142 (k 5 8 0x34c4c4c74eea24be66cb08d34e7eaeaa3072c2b3a626991e11331256a339) (br 156 (k 7 14 0xb299681cdc32d9f331312c592b589ea9a6ecc461606b24fd6f33d3719f2b13e3259f33bd8a6aca98962b4cf501d293164501cbaa44dcc9aaace30cc719654962619934d2cabd2aeb5ac2b9a073d98d446784f937014f4dd1fccf998dd9790732cd52e6b29aa818bf65cf4659374d37662d3097ab9a615a55e7ac74fcd3979071b49932cad6153f2ca9fcf463d566f0b) (k 8 15 0x85aa2a6b1c6aa9b3f216698b1a8c8b2ec6bd3785b1c59ec258922aab4e8a5169a555672b6a32f151659aa584549a73d5355197c0c196b5dee7a2af3d32d2f535a64bd4daf8aaaf33da8ccc1a6cb17654b568b2b0c75ad9632e6658581959ab091523f93663947535074bda62d6c4b2ea918e4f99ed329ab5d7e662ca49d16c60cb28d3e83b4cb5d7cbd9a632d7b5aebf45ab8ab97663b2d0719eafccea25455f34c639a70728e64b567e056aa52e99976638c64d8bf69b2cb695ad584854b129984f91f6f33ea24d84fd5d6769b2c65a7acb8cb326a269cbe0731)))
(br 131 (k 8 18 0x8590bb79467e9525dabe2c5a74505dd868b630d32ee8b510fa34d6b3f17b4fd3646ada698a4cf6a22f349585fb1d2a233b49615fa69953202b0ad42a542675559e8fd545bb5d18f4f97ce457434e8b6bb78d33267f3515f5247ed467eaba72a28659772f5dd5f0d59faae9cceccfc3849aee55abf87459632ae25ea7454eef225e9db1d6325e55b4c57d5ed7311515298b3790264901525695466a4e5492c4914046599263d45319d9014c47ea6b2fc789aa7d4f2925266b2fbb9510770ecbd3546322d5e53aac7b4eed64c5514d4d3a382f5494890258aa33d2a3452842ad65c7ad6a3cc4a49633567ccca39b627d5f9d93b9fa665243267665a9361142b595b8119eb19a8cf36ca7ced3f8e93b2a4db51d3534e731b) (br 103 (br 151 (k 6 10 0x10b2ac639a62ad2257dac2bed79513d3ed742ae068d9a663d3c286c22b4a1a48af2a2ad9f4ad2866246e02b514731dba569429ea9333) (br 159 (k 6 11 0x4aca69a62d4d398a6a8eabb3925634e63612920fab54253330e622c4958ebf46190930e624c666d5202475334e535509394d533c589acdcc726b7751eab1b) (k 8 19 0x13346cbca529ae5c16a84c0d3998a526994595935475294e63611c5b1bd3534e67472367eb1c51e6656cd532e62949338de1cc3a6646cfd6391d4f5294ac6e95a50cce8f7f12b476069998e8d894c0cc734d2b26b1b1faa49a69a94333a3ddc95a3a8da6663898b2d394f5351ac9997edb4749aa3a9cc6c9a9a72ba3dbc53e7226a94d3d33659314cdaa17334e669ad1d1d7ed9c6a9fa5de3616b99b2c99b5498a7aada3afd109949428ea9aa29499aa671ba3d7c32d73286125a86a94745544ad45485ce498bf55e32cad273634b857d4240a62cb29a98b546dce44e579515495366258bf49cabebfa9b519984da17393f58e29265a6b556bd7916a40885468bd2c5365490929cb59aa863737))) (br 99 (br 151 (k 8 18 0x45977512365dbf4d32024555a5c93945542b3c2c3e9728089f56ad434d1647822d3b3996a65b03452169a9a6b1ce4a8aa71522b1b3788b236a70ccd320cbf2b82ab87859a73955c2730b4ed3265d151546cc6216b1ce442e73572156f4551b56d276b0d9b0aa24e9222456d5457ad782f54a264a323e8ab3a2a9fc2c56d6b6a5559cb025aa9a8e99d19555134d94f692fd07d276c335508fd2c3355c885d8571245516ed7451e8a8a93b46dfa2d75559ea213edd524b969a6b4f292b4837e1ea259d552c5492e5a733) (k 8 17 0x21d3335eb1a7c5ad09b1a668dd1c6d90e15b9a9a67ec6c989a763a3afc8da662769bc6d33a3e3c4e55e7ea361faa89a7475fe1c9c9fa30e369989aa6e8ea731b4a533a3dfc4cf1e4cefe1869da7e6e212db4549f4ed7f77084d1d6b56d3b30d53989378ea676f1094cd961a7479c9317e89d9869f13f478dd9ca389f21c21c9f7eaa269d1cc398a2a8da67570fd46d356dad63f51b4d4aba373b4faa62a29a943392b4b0aa2fd1624f96b4ecd3b69457ec6e8e61d3c4d6725196d2c26e9873534e361866dcc51b7ea173f)) (k 8 14 0x15269cec595fa9d85396adbaf8fd2a58636c7ea4e8f2b237351ba9ec74c389abf4d5848fd35587311faa889a9fb6115371245513e87ed154d4f458a03354e5155449c9ab29aa86ad150940d3f0d54fad69d856cd5b71b4e5151394fcb97ec75421975758d393f4d528c6db0e9da13031b73f98cdca4a7a4c47ead5aa5895d53d336e9312d5a627afd2ce98b4cdd5c834e8e58e6e6f0ab9f48b26a9913a66870beab6588b2ad761a633d1d37161224b0ae4fa2bed55093d3775f5d07d236a123d0e4d55640d1b34d975dd4737d3c34e8e338673da6e49ad57e2ce99b2cb12ecbd1565c976dd34c5e9a74f2d43e9425a8d3a7afd3e043cad72d311e98942bb22c139332ecd537b2c4fd72529625e9970b1aa932da3546a94a58b4cc9aa8af61cb5c5839a728aabed53254228a9cb54c91a76b98afd4f2f)))))))
  · exact (br 175
(br 141 (k 7 13 0x9fa8d03a3aeecf058a6c9fa8d9e459b661cdc21d4f5fcbc444e63f9a60d8f64d9862f503444ad5fc9c61a7e36d7b40d2b26aa39a695cfc95d3d9e10acf30e4e9713724f354ed4f2229a947475f97b22d0359d2f1f26a938cf9da7e6da0307) (br 147 (k 7 14 0x176bdc946ca06fd15711206ad0fd265563f452a3c992b586186fd21499495116d99b62d5b36e5eaf1b66195a4786d956fd265112b48f57a5c61af624abf6da171f0f62067b5855a266a39eda7889032bda77e92523efd4451e2be5ecf0bd214ad9293251d5353d338895b4465f17088b14b92f4c955a5e5d8b52e4c96d90342c9b2ad9f07) (br 131 (k 7 14 0x14754d2f4ed374053514592a029aa6e495474dd118b98f5363b031254067a97a6f6328aa3a7a9da6f5114592d5c8b8911c46cac465dc47fd864a496764965e9ba024bd5d197259acfc5c5916056192a9a9aa6efd13f4f64a888bb9daa309) (br 139 (k 7 14 0x1595c5619ec951d0c5af75731ecb92961a6a024c63a9b9254c65f3f2060bbabaa69fcc51d4dd29658b0c95014a5374c8731fcd32665f45069cc52b4dd3f65a23090c522c4f40cbb65a5e1a665d34a6cde2333) (k 8 16 0x55d3325ead843cbcdbababc57d9c61ace0fdaba072f59d5e772074713b36d5eb1888b2cdb30e66818a791181abe5f374fc5daae2bcbb8489f81a5cb187ea23374ed47ab9095194755d766989bc7e06a28cb56cbb36cab15ac39f95d5454555d6b4dcb1a8b4f0eeb54fe5ebf1635792e84af62c692a5e51abd7ba28a3c9492bf52f698306cb4edfb315351d1464ed2e32cbdbbc952f9f88fa5c659565192f7759c8f9fb478191f34c58596565fa88cdc11d4615e7769d1e66cf266819871dd7755c38ac298d14a393b5ecdbabcfc55cee11e8f339288b66d0b4ed334ac698ab1868b34eae30e7e4dd4799cc455ca198a774525699cd425c7751d77678af628af2ad7236ccf4acab5f987257e92b23aa6a6a9bc0cab98a64d039bcce22ff)))))
(br 155
(br 141 (k 7 14 0x4257e874fc7f26a62b0c4d4fd2a4c55fb6c31586116bf6dc7c53d0f2f29a9aaef2709da3e889cc911f52e63858a5d862fcc715ac34389aaa4c32c4ad4d89dabaa2decc710f2b4fd46cf0a3678cf6da7707) (br 151 (k 7 12 0x21427e6244bf5394a48ea06838ba568db4ac50a62cb9c9314d5fab50295967f9b7394d529aea645a9014c8c531c4c96ad39c89aad499445fb6b1a67eaae2bd2b4ecdb1b69da7cff16abf8198f4f20663a1717) (br 156 (k 8 17 0x10349c3f4d3509174ceaa62c1c2b19c679fea3153bd9ec3daa68b2662fcc97f85e992ff4d8f6a98c75bc999ec388ae9b6789f33c9731cbf2b62f6b16f53d03575334f8b534cc52a4475a6bf8baa615f334fd9ecb16b53d3367a2f2b25251531ae927544c5a78c5b58cf2bcff99b6c444af15d3f2ef3334d276791d4ce0e2f4cf325fe196d319f9727b6d8b9273157eab2669f98e4cc9731d364cd3f2658a47c992eea9c464ec3) (k 8 17 0x13f40ca8a3f3323a94a1299881a7d4f4fc8710b5e96ac72bc57a7e99b3c9a9a6475353e88ea6a7d2244623a7dbc87daaafec24cd714752923a90ace486aa485354754361bfb2c4a56322e8ed14639a721117bdb2e22f7b65d5269ccd976b27a1a6bf216c765d5c23e62a073317e55aeea9a1667c9e9a2bd5731d5134e421a7334255549e622aec0adf214c5030c353e4e8ba134db687fa2f0317e6399eaca6327b2861abca334ca890ba7aa72740e6a2f669cce3b111966c8b1276b54c49947c56596b9a8eb2a3e88ccd9e4cd3f262c5364d30a162ad4b97f8cf364b99388fa7b5d18b4f13e67a42b54257e2d7354f46d99f310b56d99f2119f2763bf44cd719ea2e33d5149e02534a6ccd17556221a65654755dfaa8d54a99fb6d4f5459093f18e6795f279a8b51a69ad146dcfe3b07))))
(br 185
(br 147 (k 7 16 0x5fa3e6798e51d5e8f22e6717e7b09aa8f39678c333d5e63a649eab219e564af4d9528f22e6717e7b9c855a2e8f64c7b4957fb0ab4a7a3e2a6a3c957e54cab57d5c4e53551d7e51d9e26a6964d5763c441bea63da8e85888a3e8f0fc7b64d9efd17e578af2fd56358bf3db16495332d4c75da172f12e6495367aee2ac92abd8b31cbb978638ef354be170719f1b) (br 133 (k 5 12 0x5148fa7694a6aa2a5ec722e83a2c5151197a8e9d92540511aba52a8a128ba42d3) (br 143 (k 7 14 0x314a90ce3d952469214cd039aab42e24aced479ca8c81a676b0a94c88d56af7572425894654d47534bfcb8a340f6661d03c48c745ef64cd039ac949da8e92a62999333191a5bd5d545634ce6b112724ed8a46a6a99cbc9993f4ce764bd332daf65ed3b3d8abac681d1d535ed1627cc35dbf44bd6b639352a5b60fdc3a9abbced634cc9acfcbdd3d9f1b) (br 139 (k 7 13 0x13f4753b4bc9fac699a069b0bda5eaeb1a120ab5ed2ecb41d2f9f8a3a625fd5d6342516272ab4bccf2fe0633cc765e66c50bdcfe4a94a1227ecb27a9cc94b5cbe064597b65e66a9067a7e52ce5329789787a5595252a7c9716abf6590348563262a3a4b5718f334be224fe0ed3) (br 131 (k 8 19 0x13b1539fac684a064fd3b7e8fd674351672e4ed33bd85c94738dc591685812058a51d3f69c950112599c4469857cec69d1e673927258a2215eab4ecc71a657b3c69bfe673524aa6a8eb19359f85ed8a9a9a74f4967216a92cfe771d1b6bdaa654d4734e7228f6f5ee6a54d479fa67210879d851ced354cd9f1b16f5c501a29355c51156eba2e2c8ac3254d5019f869d3c5bec2b8a235d9c815cd432e6a88b4c3790669e5e6614339535454d5fb2f) (k 8 18 0x14755d1b13e31a5cc188da4c65a7e76b298330669b67779a9865ed572eca34ecc3a987eacb31514cb1973d30f3b4445ae6339163a793261ad7351635157a9faae7e9a69ac94c3ac6abca44d4de5bda661cce8ec70ce1f9b6a3aae498fd14657b1465a7625b4c3791e3b90663129aea7232d5bb7a4d8e2ba7d2649ac6d034950e176319a6c71dc4ca4a81a1d3e4e4fd515114d52928a7ec956b18a3ed3c33ad57f2f125474dbc6d2e186973384bced8f54f0e54d8e1fa88c256b30c584d39fadeb1c953524a61c74b1ca46993663cce8e21299ad74754ece4f5294953559d4723687236c7a7855c0d1b1034fd3333d9d470db57922c729e92a1e5ecf27e8193f59cee495010b597aa73125f33267114a6ae5155758d3f16f57ccca340e8e27efd27ea3c9492ced1124aa2cd51d4a52e1975ee4b455450eff))))))
(br 180
(br 143 (k 7 15 0xaf33c2e4af2d4fa338af49976c745c17683638ee2136743b2e266cf27cbbbba2ea3e6c3b8ae0c35799f6743a8e2068da7f47d7a2e6f1471be369998621d4755d5e8b867b146199efd42cb7d44c0a725d87c629faa8a0d8e30dff8724227685a8ebbaaefd9ea3a4ee4a3f51b4951d9fa52284b12ec8e8fac51fca99c8a3c0c7f9aa5c4452fa8a724447b28d8a5492560551485117e93b4bcc751e6abf) (br 95 (k 6 14 0xab9fa5e7fa2e3f53545cb232d1128cfd2e48f55094a1361494549c491485965857154491485467e8c9889f41d4632ae7e51d9e0df4f2d47ec965e40dfe2a62e8f2428892f478f65198ec5) (br 127 (k 6 14 0xfd4941ac9b23d62508af2855256885c94fd5ab3cd9252ab855e06b12064a162c0903257ea22c5266abaa2264a32b606495357e9b6b915792a229cb2499a7ec3) (br 139 (k 6 12 0x4ad452ce3e953ccb06488f6486da9b26692a52cbadaa913e529524ca0e589725a8b56798ed32ae84a7f0b) (br 131 (k 7 15 0xfd2bb3944455ee2364d355caf2e56227f814093f48a23251814464b3517b34d35a28991f48b2d6a22d53d1a72553e7e1a74f496731d24a4755342e7eb5a8e55e7a9ac849aa8eb5a764ed3567c6c61c9ae3d9ebb855b3d3e40d113665e223514d67634e8f33) (k 8 15 0x1214a53346c9725299e1c5b13e85b4c90aa28091db698720f06489a73f2528da664967f570d39daa63f5512456d13ed3a3d3c55c87659725d88751d8a2764396d214914c9bc7eaa262a1642c8f8720c5ab4cc96388751c9ca669f90669b1d3f2f2f209b9da8b1bc3b4e2373934d3dbba666393320699a36639bc90a7a94a678726a9e94f8ea5295a5c266a1314b1889fad3a38c34e55d4cc4a53365d3ece2727e9974ac919291d4ee36d3a5cd316146d2f8708eb2d35a6a727ed9c9aa3a95a6669d1cb29a65195ec79f8ab0d399a9e5ad9c2bd3292a1cc39a74731e5ecf))))))
(br 195
(br 170 (br 148 (k 4 6 0x98d153320290ce45da7299cbc67a3f1b) (br 146 (k 7 13 0x98ac33f4249fc0d3946cc48872bd629090288b14a3a2e2c5212058a9b1224e56298a229088dd1d3f4e74a4c49ca36b144712d3242889174d9175491145da77b10e638cf2668e51eb2979815c676fd0cf31e8a84a430b) (k 8 19 0x47d2f4ac8fa568dc25012c64ccd354547b091731caf4eeae4ed5951dfa34aa2b1eb1ad469c5e5e4be373112f5667e9993babab62cebde249d9ff775ad1754c839fe4062ea9d9497eb49fa2e99a5f59d28529b73b5ad2f54c58a02a8f447e98a6c963595f4325657d25eb5aa654ecad68b1ace945e20f2f5955945ec614a4c9ff2f2fa7fc5d594397b5b458b155164ce48da8e5956f56c97b4c63256629fcb2bf672089705fa9ccbd5b4aea3111079fa9e19efd544d3a3a164fd47a99574e4ad8ba2321))) (k 8 17 0x1255751b5b56554449ec2b397b28f1d46e9eab9655745fd5da3acea7bf5278f9215864b39139aeaa2b2a4b2922f2b1395451b8e95d564b57ea4b2f252bc9518e8d4ac339485fa4e5295864b3322e545798e9faae91754d5d84865aae8fbf6423035d56d6192cfc83aae9492741e369799d6252731490e152b28f6d9c9fa1fa93a3c90ae27d2e2c09966cb164b4525e4cd4f41d6b55ca7cbd25d78d349d0bc59574a525bc894ac49cdc55162897d450b49e3f3d))
(br 200
(br 170 (k 8 17 0x1ff3f46d5b4bd1f0c7ac6a6abc9f9790b4bdaf34e7e4c5354a5fe66e3f6709f69e3e5f85799f674965e7fa1c4fd0334d1159d9e545fe2ef3f8fa5c223392231b49533978915dc54c4648a5cbf34e7e20c972fe3ec70d331e72848d390961264bd9a72524b2f9f8cb4bcd399c5c4fc9fcd5399092140ca9a9a9acfd3992939495119796b1232f17a6cacaff206b2c5e668dc1c2e285dbe42ae869c9492d3492a7a9ac1d5b4be7e33a34ab7354ad294bd078d9354253154606544c7acad399d1c63986579fe83a2e85885c7d3f2bc94bfc9cc1c2e58a54a17174b8c342c9ca7e9718a54a171741cafd7897a5299bfd0b25e85cfc7f939b6a171721688c1d5627251d09b6af6a917b92a3688946c5544fd5f92f5ad3f45c2fe2e7b41c4cc4b1aed6bdab6ff0ff8ba0eab42da757) (br 158 (k 7 18 0x49d0b34c9793251a0c772e44896290902213514a5215c4b1388a5424915691d566c22f4b129491266024bd2532caca12ad407828f146658b12f4abb1e819c5651229087484a4280f051e5c91c23d6593b12bd8d9a8a169a96442d278b93249d7b4d6665c69e84909e0a842664ca85512c6729aa5292a12c50851760e4a6aec4932a695992de46594692a5f1f) (br 156 (br 128 (k 4 6 0x53d5109d50b3ab3d355d) (br 168 (k 5 8 0x4248eaea9aabb4f23aa6a5e84a4f6d0bfc595d3ed852b) (k 7 19 0x1110639a664d9d9d62d3347e22b08ab2ecc95096d51c7d90a742bac5a56acc451290ed48fae24ea2290e84b3a0eab971b7b4259f2ea3959296668fac4575a6b0a4a93ada8f953565fad923a1b29b21c732bd42c089adb559475625356d2af1f88b14aba429aa9b29))) (br 159 (k 5 10 0x99aa34d1a6b695ba895146ef290cd4aea6ac0ac32556492c7509) (br 153 (k 5 11 0x1595851d595292b2ca97248a029491f90d34948f290cd49aab284a428ed4490aa2cba4e5c5a747) (k 6 19 0x175a7c455d56d79585252febcd354793979535fa3f6a256d479094756e37354a493a3633e8e5f9fe8bcac9aaa2949fa4a6372f))))))
(br 205
(br 170 (k 8 17 0x9db1d6705b28e364ce0626da64cc52a16d31358d96d8e23669b3d034b93340d3f47090dbd2931d034ce8eaf28ebf236a9a76a3a671f21651503272a2a36c733cbf18e5fddd47ae85799f6769cc751d6a11b3f4d363b4f63a7a4a31e672f206b190e40d33a392e58eeeff0a9ab74551e4aa6a22584b149565405099c8c79da7a9a9354f53956d47909094e5014d5219985ed9e9acee37072766397b42ede2f739485a6516c616aa2b14d32736d5ee063152f34e6717) (k 8 17 0x4cc53f3ac0aca604d2ad88da72bd594cb40d9e2f533595034fd1c9ea6631e8eaf0c7a3afca3ab629aa6859b68d8bd494fd46c535654e54f99c459e40d115f8568cf88e4c37b1e43956a3dfc8f57c9c92aba8ea6a9ca9e4d6364d4a7a4b394f64e090abf1e81aca88ad6cf51e670720631cad9ca0e40e4a495395bd4740c62d4d2b6594d54d654ad2588c5c92a5295895a4b4745e66ff1672a2a2a02b0a6a94a4b9d6c95167d1b658b69fb7140561c79175752559e062bb4f58553546232f11b9c90b4a64e97a66b28b1485275967a4bd034cd27a89216068e4d52f49ea71f))
(br 210
(br 170 (br 95 (k 6 9 0x18630d2f3f27f573fc1dd6a92b4e43cbc90abaa8a128d88dc24c35767f4728eaba7e97b1c478a96595b17) (br 85 (k 6 11 0x14d1767719c36c8d4a6aeff21c97257770c3b39fe4fd2ecf1399293f4f5392ecd355e424d525425214e667070b14458a32d0769939b6a1717) (k 8 17 0x10346d9e2bd1d3f4bd1f21d771214e66697a370725e244bd9fb1c4da171725e5792f679575de3e7f8c526ca942e2e10eff2bc43b3c4ce5ec724a90a668dc1c2ed8a54a1717e189f21caf10ecf19e5dc1c838c3ab922c712f62ada54a1717eba0c4fcaf83a2e485392f44f63881946cf20eaf25e30d17ab91727b1d065b18e57a0e679fe8b8ff41d1f45cde364b1314bb31d294688baa4b131c92aecc32e5921259f96f8fb1caf1252452b9fa8ecf272ff2428dc1c90a069cc5fae22e85cfd1f46c4a5a38da1655cd959717471fe5de4a9aa528da3f3b4af86972ae21c9f4ed0b217576390b9f892a23472232f6793355c9ccbd3f42e0e091659624ca229f25c445215e96a5cb1c5ab3e2e24a94ad4c5252bd2e5fed3))) (br 95 (k 6 14 0x14725e7e63aae54d47939fe5765e223278ba3c5356545d1d54d474beda9aaf29ec7c4a53565a5e4d64a486367d14db8b429eb02a8a22c5) (k 8 16 0x26ab2a036762ca9e157954493a2f1f24e97a2f2b1214e67ea3a5f6d15181a3ec7ab2b2cf445d5d49672546669a9512b7214067a22e97b1c8ba7cff2be7e4f5514ad2f4d53326a97d6c536729ad9ca89424d6c2b890b90a2f3fe19114a51d5953520e97cf53925f511259ca664967e41d2f4967a4fd67535539aebfae830c554d2754672546529594d655175e51d4967e23f2726cc5545019e8a89f5019a8aea3f39272a6c952922f2b2dab3a56bca4b3f2cf3512183a4b3dd796364d0311fa3c6d7b5bd2b257571479ca6b67242b0ae251cff4ca2f3fe1a5c628ce4385ea173f4bd574ce0e2a62f499979b6af9396715e88c9d2f13357937076792b20f337f867c9cc542e2eab13392a428ea5295a5e5356d1fb614952b9c901535399a9574bd6d56d2ba8884a8499a4a84a3cc55e67a42c9ca4a909f56f56490c5e7ed3)))
(br 215
(br 170 (k 8 15 0x24b2f26631ed321d9e9fa5e8f8499873f5bc875fd1c40e8e7fa7e46d3b27f478fa5c4f5354a51b4ce8e4e51b4ce5e25d478f8912f4d39fb1c9a98e9da52998fd4454d46e8e9f86cb1e88b1e5e7fd9c90aa227f21575519aa8a9ca7a9d93f2bb39979012c751486664ee370725e5ed3f40d8a27e81b1712485294d95d5bc4baf73f549392633f485a62437b9996f4fe171728e0a95fdec8d2229da736d088df4794fa7e5fb4c9fc2e2e22ebf9788ba5c5b236bdac6bf8f8c53f50b1fabf13e43a16d3638c747d5e4f5394ed3346e0f57) (br 128 (k 6 10 0x1a693aa2b2abb3919e6197e9991141e4e49d3397cd4b6a4e9ac8465a3697ca4839274e55a519174ce5e45d6b4cd433d) (br 158 (k 5 9 0x49e2e49ce579125bc9259ca52b125e9cd4483a4a45d259ca537123e6c925ab94683a7321) (br 146 (k 6 12 0x23aaca6bb128aaca3f394a462d8547b3a3e893d153f4cd35bc9398fc843e91e14d38a739762b824e5fa56d8bbda177117123c7d2469e9085fd1d3fade0469aba9aa5f11) (br 188 (k 5 13 0xb5a9a409968d8fd50cd420eb19ae857126aa2a372147453e9aaea428eaca665215455d9ac4529) (k 8 19 0xb15c4589c4b8ab2b2a8a7d20e569fab916ba8ab248a22c0ae2d4a3c605579ca22b2ab2b8a8428ea9aafa19ca5248ab24d53990b0226b4d88ae3670b5a374f51d9e9fa5e7f8ff8b97f2b129909214a74288ae255ea37f1fa88a5e8dd6c425956069a8e96b9a9094a539b296555d53d492f5cc7c84a3a4be22b89712e4fa2955923b114a57126721b389ca3b114a4a3d4521958a7a8ebda4ea8ce493a37294bd338fe14a6ad67fab28b8c345d399faca151a7ce51b56d538e86d912b8aeea8ce68e484fd49e8a29ea896a8bce5119782ef4f88ce5216566b6d))))))
(br 220
(br 170 (k 8 16 0x10eff2bccf13397a7ec724299a37072171723eb1aa69d848b1e7e57a562169acfd47679fe46e0e3153f2a56d42e2e217172165dc7d1b10768e3649517c5a174719e7fa3f3b4af869710ba3a7613ec79797725e92d1c99a4b3f6793355c5dcbd3f42e0e4bd3349529615017f89ca7a80a129925f07444122bd484bb4f98e4bb2e2ed30c326692a53577f90e4b92bbb8ff25d9e5ad254849aabb338393f20e8891141ccbd9b4c98a576d42e2eab2ae4ed534d67e2d4aba6b2521da797957425212ed6f23e97c6caea1261cfe8e51ca3a77574fd2f63840d3f658f6b695aa931465b4e2ebf) (k 8 14 0x1572168dcbd2b4cc9a9659ea8b5b2ba9aab65ed2ba6d9cb2a3a97a164992f3ea2f3f139abadea2a6a5dd35b38db62d0b46e8e3fe5630d835bc931f47fa65179f91746c46e8f1f24a94a375713db799e8fc9c61a1292a2f3f1fe8bcafae970bb56cc1ada5ecfc92ad7574ce0e21c6dabc974a64e59c88c9c88cbc2d4af93a670767897d5d294ac83ccdfe5b44459f2742e2eab08de0d9e28ecf55cf64cd2bb5a1633d6b5589733d034fd574f89fa56cb41d254462e4d529273337f881244b14456123c88a849ca6a88d9e5ed308ba136d25f5b4f5252eeaba4e7fa2f794792f2573949579444fa3f4a34458a3528bce51d4d5794949ca8ea9e14a8a6a93cf63ebf))
(br 225
(br 170 (br 95 (k 6 9 0x4bd5b3fc9f92597d5c1f65e8727e97236b796f5767f4714f4965e3f4d3a38ad9db1c3d95a23d8a32da717) (br 85 (k 6 11 0x63d4d58c771334a6aeff29ebc91661a128725c97ab6a7ddc42e4a9aa4299c1c53ece4ed2b3fd2e62d5b4cd3b83b3c9593f40f124fe1717) (k 8 18 0xff2bc43b3c9f9254ce5ec72428da67070bb629531742c2c77759d3b4acd1a9e61937476795e42d474ee3e23f57253777f9254860e172c52a50b8ba5c839776789b2ed8e42e2e2773f276958a7c6d9f5bd03a3b3caf28e9dc7cff10b9290e90c1c1ecff4ad8a54a17174b8cc61843d752553d33979fe176c52a62e8593b14fbbb3caf31cabaeeff2370709f9ff7b58d2b628fe4695285c5d2e4723e8b98640ca36795e1868bd5c8ba5ebd638bbace9da56444c740e8ecf18f1f2bcabbfc7fc1c54a17174b96c3fece43a0e63a2e5dd0759d1747d1b51c3d9ff3b4ad2e6f14759d4f6789da16c797887276cf579254cdfe33d2f3fd0b8391112ecb41c7b2569d8f77b27e90c2e2ed3))) (br 95 (k 6 11 0x8bb2ca344484a2e45d2fb0b522ca0249cff45d2fc5a3c929473fd4f9aa529ede47ea3651a22c527ea3a9f1f) (k 8 17 0x7b18e439364f99edb30660e3ebb93e31d335dd9ec3256ff24f1724f0b23695aae33d0b9f90b2cecf938cf24d5e51ca3c2e3e42e0e4ad4f4fdfe2e288b152720f0b8ba5c93897b6d3363a36819765786da167fa2f3f59c8bd5c5d9fe85a374f2366db1685d1c679ff2b4b8cc6d92b9792b7fa2e85867a530b36c81ddc9fa56ff24e85c5d2e471274cd0328d9e33cdb4bc4dc5d8e30dfe30c935794742ca7903a3b3d1f19e49a3eaf41c9fa9e95bfc62977174b96c83933bb92bbd9334fece42e9e2167fa2f3f4ac85d3d6712685d1d2e6f2ae4389767897c44a129f0313247abe4e2b6a7cbd5725edb42e0e53d2b08b83ccdfe2064452f2742e2eab1fe256cf27d4719e95c5cff198b3a22af21c9f29ebba5ecf3fc65c5d5613f1749c8db3cff258cf4bd572f7173fcf631c9f33cff45e16d3)))
(br 230 (k 8 16 0x2ce59e4ea3b3c9f99e93b1c4999ec28fb1f2d6a9a17072069faaeff07e858e646a53170b5d3d5b243530ca5ecfc9ca9f5725f33838c925ea99b6af25e4e15f2706599c1c839dcb7a4e9767848cfc94d5d337f92742e2eab25e8598e4f99e1dc8759dfe15e47cbca3a66ff27cc706b5798e5ab3cce314a7a5e671d888a43671128f315792ce47539628ef0a30258902c52856723b79b784f98ecb41d2f495118b89ea859d5e54f19e7fa3e02143394050927335485113eb4c6759657546889176157f53c58c94b8ac3a94049aa7e9792f4d6da9ee2d1e4a5273f511bc93f4a52f4d5c16d5a9675252e5794f63e3f51b28c9ac458abf) (br 105 (br 235 (k 7 16 0x585d924a71404b92aeb69394cefe45e56426b64769e41c779ea852914fceab6c2a4a9e9645b542cbafe45e56c2a7a929ac5ad094973a8f29e94a6693de4938bf8b9ff8b1594a5622c4a1b88fda8925c093988b144bd633f54d9ca4246e528896b4ce6b67) (k 8 16 0x294691fe7b2046395e992c44462ea39fe97a7c518a35e98e285625ad3b18d5e5fb3c5f8f2489525a88b9744b4450b3fd7a3fd074ccc72d5095288f27caf4c8995890751c8195f353fd11678cc2f4b12fe2e838bd2958e41d5e2c4bf295fe2bd032fc7faf59e8d19e4f95e5f8cf42e7e2369db1cbf97885d1c975ddfe16acb4462e46d474cd2f839bc21e5ea7a7e4baee6791132e2e13922ccc5f27288cbe0eab04b51d9e33cc653ca3a9ecfc194759d1141ed628e99a4ecf3d8c733d3e41d4f5ad5649d2b4a4cf858ab13e3b90e5a98e5fb2c55579b0a43252429999f074462e27f25445394d462d559cccd297f89e963394a4912aa9eada85dc440d754e6aa4d6ceced846caae81abb511339ca6a92c465f7d)) (br 95 (k 8 16 0x3f5114f44d6c2dab0a4d52fb6a7a21292a2e7122258f647eea48bc047ea6a59ce89fe556b42517497824947fcd5294f6f28f139446a246d21445259a91193911bc9f49aa9a5c91d51d2f4d6da49d2f4d7162e2a8ce52147529c2a4a243354a6f25c67b1f16240b02a8951425fa2c6365191b29eb5aa68bce52f88b1430e7e979fe2773f16a92cbc7ebfeae1ff5743895a7631cfcff55d2e54d3f4ec3e96a92cbd8e55cbb26a7e8c6c73266392b519773f1fa6293f9aadb1ba39450bb4fd962629cb2eda3d95aa905dc952f47b162f55) (k 8 15 0x16f4fc85aa71f49c5d8c336e4eaf14fa3ad6a9a17071b264986ff12542e7e94a364fe567fa3e53d679392549e8ecf18a4d93f858ad4464f1728e619762374758d534ecab92292cfd8e2ed3b5796d4ad6769c9dc7c9fb1ca8d1d9e515397f93b4e53d4d51b8385cb147f2949b2a49ca8a81af69fe250b8bd54314fdab90e2d72f56c97a43532da5ea5e85cfc9ca9f5726a97cce0e36cc925c3393229553619b6af9390312f8896a1f60657c9c4967e23e4e9712e770af819462bc6599c1d9e59c8725d072535720f337f8c526c5a8ad4452f2727f0b8b8659725d9dc672c63f48d42eae2675723b4eff1fe8725c4792f7710b92a6a2ee42aba670712f3fc8199ece2ca57a773f2cf033fd2e1ff3383b3c25e7eb7ac64bd2581916314a95da1699c5eaaab)))))))))))))))
  · exact (br 155
(br 100
(br 98 (k 6 12 0x139535110db42e7e2069737c1d274bd1f1179c8cba6aae26717889358d917978ab28cb583a7c8890e51a5eff23683936659564b93f45d1b425465ab3ca28926c8a93da5e4e9093fd46bf) (br 92 (k 5 8 0x5f9a693c6c1c66aa69219ea3b0720e8fa5e42d3e4d4635fb2ca6a7ad5) (br 158 (k 6 12 0x5e45949d1f0d5698d5306daaf939548a7ce61693a6a84a842943494b394753514709509c44ee0eb5aae18e99a4ec19c8aba5d3334d96979aa7d) (br 152 (k 8 17 0xcea3a5e8d488a5e1d509365966adb5550cb5352f4e48bc44c3356da5356d2f46a96a8d4770a174bdaaa245e91a6a88e91aa6a736d0ba5ed54d5449042860e24a729791730e222e8c34291f33d966a934a6aaa5e94d47512592229c87b272a344935424c3429aa6517a8e91d2f60e9ca5e2e8b691a5ea3a7b889514d49ca236d1a6bd475964750a6a9f429d526196222e7fac4912fca530cda1946d2e9454d4fa16da2ac458d351a25e65a374516b5e68b6d5957a4e63a71) (k 7 14 0x69a169cdf5155b48a9a69cd34274bda2a129cafa236a2a66d357e3a4769a51d535154d2faa6a3b4f9a935485394544d11a6d26b4d182afa16bdaa8aaa13352f41f4bdaaacb114551dbc8a2c45095343569f354751f29a63946609ab55b6a8451622515559ca2a4d51f8e9394551d4a8d51ac952671f388bf1565e9174f127399fe364a34391547522a74cd4349)))))
(br 80
(br 147
(k 7 15 0x66d0714e53d8e6b8d79f8b516a53a227b11153ebec1c6cafd5d7e2fc9b8f9115e46098f3d2e55757b6c2ff4eab8c53060e2bb5718e9fc1db7531112d4db2e4b13155e559a634d2e575096b86a9b6b9304bd5399355ca72d50963c2c18f0625a1655888a5da734cf6216c729c53dec7b2acdb838b1a5c3d9a6bf122a7096b1a6e36cf)
(br 153
(k 8 15 0xfe8f99e57b2ca39b6acce5571fe51d4db5c1ca39b71b262bca3b1115d4c62e559b67f95ea4e5c5162263c63a6ca52c6b2c462e13e9b7f89b6d8b5b3da136c9ca9eff2c2b2a9f1154dec98a2a809156085e69ab0cc5156a898a7a8eb3c22d3f1765aae534a6aaf6159432d7ba6a3b3117a579626798262d15018883f93f5193ecf29e375f15f63d110a5659aa88a7d3f8b85cd4963e36afd64afa0498ac2a2a931167835d3e26d9f6b1555256b67a0f1b4ae8e16a57ce4a94548aaadfed3156a39b62150327aa94e5fe51e0e35e3efd)
(br 132
(k 8 18 0x1a66c9ae4ed8ea9a1d0b17e69c5c57a3632d5a588cb5ca2e5a94e276cb5f883a36889962ae692c55b3b42c85c5d8e111afa7665afcaf45da623e8bc2dae9f15a31d6213e42c455746d8a8d0af47d0e6b89db1c63b14d335d3e14d638f6aba7f1f29d2b85834cc59eabb0751462ce54d4462e991a65389dc7d59579625a888c5d7e0ad4fa2b3b54d0b45d8e41ca745cb12d5b2a517e6c94e6995e4fcd36b91734e0eab14d54d5951e722bd354860e4d49fa8c40abd961534d28b5928b471bc638fa3f8aaa2937358d8b797f4953c18b1b28cc758c4d6344dac55a3ed554516254d3622cf)
(br 90
(k 8 16 0x36e9a569ab1b2373f1595e93a1a7552ab0b316fad697d5ad5922e85d96da1f4ad264bd33eba554c534ca93fc9ba6ce4859fe5b5491f4a597ac2586564bd3b51c5e9aaa3d54a39ff4d98bf42f55d5b6c2566aaa490732c6728c34ca920b56634504eb4ca99cc0428cd5264c1a28adb195d7e9614c67e17e6594edb47c5fcbcc7182cf8dcd44f9b63f457b14a3196d39c8cb182db4ae7e1a6639329f0f660b6ccf8d95f2de5cabad7b4c4c8cb35314a6de68b1d18e4b8c13566a3049926aad2758a13e67a8f39698d527c9cada992f498cedfb21)
(br 139
(k 8 17 0x2b2b0cf54753465b1e2ae234512b12b9c92e54d15a623f3985e1cb6b0e5163b81043b1452a6e721ff3969dec5ed3613739629558585895262c453d47453ccf63af6518fe6cce5a76f053ce6164445f962a693b3917f1d2e5a76918ab691a1328398b398593d2ca42d6b61ee653cbf33ef73969d74b0a5e26c5fb4e728e862983455962228d2e1469b63d8cb6b26b1af641c5ae72a32ad3b32d11355a72131e1edfe528d6136c725ca365907d595614b395354585cfc34cc59c94553662262a3a034558e2303)
(br 83
(k 7 15 0x304d364c2ad9625ccb3d8ce2adb26083fc6c43b269fabdaa51845a7ca369afc34cdb5c9b242d5e5890b608a542d7b0727e57956699625eb5c51956579625f97a81bfc2a6c642d2e25d399f851aa497246362bcb12ada6cf15741d1b22c22d4acb4f85fbf5b66789ca2aabcbe16c7)
(br 167
(br 69 (k 6 11 0xc518b9312b818d536d6b19e3669afc2c5b64fa5cab95f8dc1c8db562372fb5aa6bd8b8c852f46db6c7206ff) (br 55 (k 6 12 0x33d0713cdb27c67a0f635ec679ff3f0b1679729712f6d91548676c712b5ed3b27cdb5f9fe83c0c8399e4b9fa33cb927d371b) (k 8 18 0x2e65e6dabc9f25c46e76a9a7e97887579b6c711557b3c699825599eff1964f92e1b6af4fd1b25d825e9fe4fc9746cd3678871cc9f09c6725cab5f91b2429ea6b3b54c9acbc4be6adb33d8e7d20eb78cf3fec6aba7e36c32d3e9933d8e4ae0620e361b065cbcc55790b4b89f25dfe4552134c974fd1b6789da7d2f33d8e25caf1fcab5f8a41969f6387f12cc727cab26d9e7f87f956d325e8aaa44cbf45fa0e7f99f3513e8519e6ca6c4c97a67b1cfa37041cbcc536d5e278fe4b92134c974fd1b6789954ccf4bc9a98adb638cf7f8af19cab25d7e4512f36d5e34d0b4b86dabd9e46ccf1fadb639fe32c2b16c4f98e39c6cdb5f8cf2fd56531724b9825e9fe4f4434d57e46cd3678a536cbd33d8e13e579b6c71564b95ecf15667bfd3261)))
(br 76 (br 174 (k 6 17 0x645655e415f6b294db97ae2be96da3acaa9ce54d29b1b2da9e93d2b6c3354044bc5697a9f6392f3054d2b48d5787d67c54a4b2260b02b8af25c8fa5b6c31d) (k 8 16 0x46c63a0e67b4246cfd42e3f6f18e445826718e5599e20eabcf5456097a7d1155c99e455825eb55011ae4b9393f4b6c851557847672652f467adb214558e23b393f515485a64e52f4f50125f155152b486ae1b6c741c3e92ecf8ddac6992e58d1563921b7897ab8cf8d9031825597a7d18e8391b67dbc60b5501bcefcb18c59c9fa5bd7b54e428a862ce521516ae31d0733e3646d011fb214443e91b152de338fb1dbcec46792e4555e485a64552163921456ae33e364ad1b2f44463a8aa36692171f54ef3a3115485a64555f52480d16c65553b516de4054951521456ae4d54d51549206a4c443ec54b78fb1dbce549ea2a8ea8a2db2f47d1d3f49da8ea9c8463aa71518f5746ed787)) (br 55 (k 6 18 0x29a55abc5297ac746c4bd074ed5e8d9464b93e27d4a2949f5f9566b8bf678b8a94cf6388d9ab353f57219e5fa8cc75e82ae2a7eabc9c9fa8ab1c659b70317e4ba0e63c6d175d) (br 48 (k 7 13 0x55ac6aba2a90abc9ca0e90a2ad30cb19c854f9b6c7046a9adb145628a6339aa9f5f97a4d98f1b11b40e624c5faa2a029e8c18e9358a8a554d1d5f55951e721ecaca6aa6dacb5d1d5311b5f98e6ba3a9791b8f95edb23f0b2ad175d) (br 174 (br 41 (k 6 13 0x5ec57d3f6b51d532368198edb2ac979828fc2c14663cd6369f863cc5fa808afcc68a3f50b9c9394d5019e93527b2f4ed3f55d1b10a60d562a2e63a7d) (br 34 (k 5 10 0x19f1b4fc98d15014f45852f9aa36aac551d17a679573906db1d1f25caf9ca2a81a368b) (k 8 17 0x13b18f2f15741e76a3a7c9d902cf26a80a8a9ea3adb42cab0c798a3a9ea2a55e3e4eaa69ce8c2073b9a8ab7e93b69a1617260cd485a948db6f47db27a8e97b9caae2af3b57cab7e92f4d51d8a89f33cdb8ddac4d8cf2ada6549fabda166de1c31af63d846ebe9fb583dc6c46d3f6ba396b5eea61fb4d13662dc55f6d8534bd9ca6a8acbc2f4a59ca6b1f858af55a2c9c851afcbd31ccf9886399f354fd398f897cd62a4c53f8e85f8eec720ca38d8b1b1d6f34c2172f47d53596724bd599ea03570db32e5e8ed1465c546d9570319651a0e63c6d161b0bd8d9824c5fa808bcada80cd4c1a295951e724e5354067a4d62a2e63a15f31a7d0b1725118b4d216bd15eab458a44091b19c8532d3e3d87b6a9625e8af55865a7c7b18e60b3c7ea02a2a7a8eb6c6b9355faaca3af4fa37))) (k 6 12 0x9f2c4a50db35cb13153e57ec641d56af15ea31366293e5892e658d54e5215fa0ed32c685827e727ea2a632f65e6db1c25ec7355074f85357e9731db71b))))))))))))
(br 90
(br 98
(k 7 15 0x262cf30c9f19ec113661ac41fb1b11254d353998898bf48d589823f5392c4993063a949652a71d90e9460844ce5793050215f395891b4bc8da4f4d0b1a6ce6622b4c14e642949b45691d7e9293f5394758247444ce5625b49d4e4fd90a923917e57a3e5898e2bcdb30e724c6525653b4a54555643570ad909fa9c8fd4e5459896309)
(br 128 (k 6 13 0x12f0af40cd93e852b02acd55675757a4ece48ba76b28d3546ab212c249e0e97cd42768dd74bd6aa73312422bcd940e6a40e62ad) (br 86 (k 8 17 0x40d270cad5559a8aba60a9b390cb40bf50915149d1fb28acbf551aac84a8981366422ab812e5591f6c2544c14863e36449ea2acaca6cd873ad48c7a52b2d5503c8cd45448fc851248722576c2848c1a68909b3613066b6d26a6092948d242459e61834902cf1ec124814259e8d2acc323ed54484259e619aa891282ea449a8cf468cf2e556619aa89d0891152892be9393625b289fa6657b3cc331c8b49ea2207355446d9572726cfd4e9575acd54be522adb331) (br 74 (k 5 12 0x15130467d9c84a528ec7c2fa609f45d2a2fd53672a28fd90a535523ab9) (br 92 (k 6 16 0x1944d030a2ed5294bb310f4aaa626d5f4b0aa2608d5989f49d1355293e4cbf47e93b091aa978daa6ca47e93b2111fb792e3f4d33e931484cb1d) (br 152 (br 50 (k 4 6 0x3f46797a6ca8c2454e678915f93ed5) (br 44 (k 6 10 0x5954517a6aa720f6cf2c4bd355fb551aa4d1462f5aa354a57146a9b658d35fb8511d2f4ba2751d249279c860512409b35d24e9caf5aa545556155d474911e5fa7d) (k 8 16 0x8d2f4d5514084494e5964e46d5185fb2cc719e5297e65a8c677e851afdab6d17a8ea725b5a5425fa2b36d6aed42f596339461ed57424a34d4677e8bf6a874a68215ea720f654b3cab2c4bd7e84da34a52f46d6ad5420e5d2072f3d8679868e97a5d0ba8e925961b240974215196d27440d751d9c89d95ecf19e558f2cb31dfa244aca6b274e447d22614a469322ac97a890d230b65aa7d0a32b2d54e8d55e8d52b2a517a6d956049634d7e863b7efd5363a19e839ec5e9b2a3272cb081ae97ab6b546a8ba5e49d8ebf4fa350659b48d2f6da9c82f4abb6b2dfa3f4494e43a30cce32a46a9b6d1b4bd6a8cf1b4d911a3697ad519eaa23a5e8bacb05d4259e699b2a31968ece432d9e55bf4308a54e46149cbd448d22249f409b2d53e9040845e9745ece467a5e63d359614c63d5c44c25fa07d294ff5399e8927daa4d))) (k 5 7 0xaace47ea9a94a3a9120e51ac45889a23a612c63f61)))))))
(br 105
(br 98 (k 7 14 0x4e4fd07d67abe4f8cf41d6b2bccb4ae8e445ff331fe214fd3ed3c2c451a06bf32d3e35d2755a2c2ab3948454cccbed1622445039797b5ad0b8389f65c5c4f4fd5891a14642ac4bf234792a59e4e4469fb114d5570907d35c9b889fe9a9023f48d3fc39a149b16d035896b0a23ea2f1109f639ae8399f473fd7a22391162849c5795486b9fd3f3fd7299) (br 92 (k 7 14 0x10b3fc471aa52a5e7d22e7fd9cd722aa2a9a2c4b2aacbd7e8bf6a843b1caf2fd968dd542ad3b42dfa2ad9683a37a5121b39ae3e92f32d1baae442f4c77e9968d9aa291fa83a9e658bf6a87d2a57a5892f12eff4c9947e8fd264d56046bac46ac8501148d51c4992c4cb6922e7f84f515cea65af404a2b54bd3e8fd6b855e466251) (br 74 (k 5 9 0x358b2b108b46c7b3f6aa3e9aebf20e8b9522a57ecb) (br 128 (k 6 12 0x8da22b13549f99e4451b4f956578a93648b234aaa62155f44f94d98995362ab116baf442e2283a366cb1caaa628d9aebf) (k 8 19 0x9da36b1244d52a445d3332d1a57517c8af48b8c221d4e84a9440a42389b22fca92f42fd4a559525e98491484f2b48d52f4a2328655f4bd14a548f6f22f2bd31f5e6b86ca94912a4ab33c1e48152b1c3c9363291abd988a914a6a95232a04915c52108d3f57e6798e489655457a6a9b331aa9f4b38c72bcd62fcbd364a5356aa2f4bf6b83d916bf2acaf10e6793a6cb1c1748d3f54a6c9aacb0ab3fd479997b4ec63b2e2e35d072fcc726c7fdeccb45af66289)))))
(br 95
(br 98 (k 7 14 0x1ae9f36cab2bc4f956364ab4395e2ac7b1573946cfd11a5195e55b04fb5d1563f4c1ae984b58f651a226f13e5e8b12bcbd17a81a7d1630511558c13f4c24bcfd37d3c2bf1b4fa7624f114e5564459f0920663a7f170a92bd271ee222369d22d3f2bcab27d5ac3) (br 107 (k 5 10 0x4bd153927655857b6cab458c1308d540c7b49cdf5d20655a8e67c2463a7f170d593a7ec3) (br 143 (k 7 15 0x7b3fcdb08dab4b5b2c46b05b6544fd4e52919e7fa76355b73124e7ea2a94a3ab91b6b5a773d3e86598232b6c9c8a3154bd98a7e36d3b9e9f4a61966acc4c12528aafab90f33d3086dc0d1b4fd2737d7449d9e13eaf9531ba3a77090a91fe3657a7e93b0c81a7f17) (br 152 (k 8 17 0x49d5122335212fd4744243a1527ed756b30d17569513f481abb35474cab687ea24591aa65404464d51d2523a93a6a9b25e944fa2227e9aa651aa38db4520749a9faad5b4569aa5c9f49aa3a6a8b97e9947b9117a5291b039569b2cb4466a574a34d545548c34255d1b71b93847535ae991b5dbd0951dfa7923a9d92f5353b171535b65599e9ddbd29406ba1526ca226a97a7dbc87eadb5714f45486d61aa589747332c56a7d214594727cc733e124fe2e8d129aea9a32cc6a526cab55221258aa4569aaa6a8e8db691b575034853f9a88ba12aed848bcbd39a885bf42da9b258957c6dac9ad7467c247fb0f5151dfb55) (k 8 17 0x1fa6522561127bec053d0b132a7a80e447ea6a80da444ac28d15e44529af87f446a222a90ab579b68aead6619212c612ad4f5019a890a129519422aba84ab4b97e901305110ad88d445e99f7b1154855a2c52a80a3430c90c255a809733515a2c4cf1852a5ca12fd2cd549aa4e7e9522a4b898279144e24d511484939fa909833d5a42b4c12f46e9093f7d1273f55a608fe5e9448db09394851507246cd6da1657d1452a49cfd1fa54da493df47e995720d9a89527e9299ad84a893994a228a8a93f5b391117a8a723f6422346340922272fd28a24afaa29a9fa2ccf49aaa21e9522adfab9aa9211fac8a4248982795f47ea6a512bea89527e8a93f5359ed54892fa4e9fa5eaaa14ae7823f46a9fa3f452b90c11ed57b4946b59aa7e8d53f6aa32cf6f27d)))))
(br 70
(k 7 15 0x35c7f8814f92f6b95ec535483a6653a2ecb33c628fa33d5ac10aac8531568998fa2e32cff17c9b15a428f64c996ab28caf628db2bd6228a93a07116b8fd2bc5ad4f45d5acb236c5678458d722d3253db667ab49d11756a944c51f569126bac48b962679364f93a51b158e12956a035d202a495a33d8b4f23b171454747d2ad8a5495e3ba658297)
(br 65
(k 7 14 0x2651736c4d83ea2ea322d3e6d87d3fd5ec51ae6095a83a36b913b22d3e6db1c17d1f2bd8247d27474c78891f31e36c318247e7e578a314d8e93b3c42a76579274fc7b5e84d572af6a962355b26d84452f3f9b243bfd2713351a7e93b5c4450a9ca5e1f50951abd8a18a3ea66af45ca76091735caf22d861fc4f4fd3b0c599ac6af49d9eab)
(br 60
(k 7 15 0x1338394ecb2c4c314eb3996c11037fb1462a4e9f946d713f518c599a4ecf2229d90a3b84386b22d3e839b64cab4d91875c55a3b94e6bac58e2630729d17048cfc4f9331b56b3c27cdb56932c7658a794e8bab49e9c5491ae56c04409b6956084c4892553a3ea3b112144f4fa4ab048da64cb6189922e4cab4812a454b6ca4a766c8cf3649b65aac4d91642a06b130d8a97)
(br 55
(br 75 (k 8 16 0x58ab4d73644c55acb30c2ad96589ae61ae483afe4862249e9ab5a2ac518e6c99661855b2cd730d7215b113f58a31c47d5a4a94acb30c6b986b92727e9075892740ca331e22c51e8cf30cb9162529b2619731f17230b025889988902c522231dfad70085cd9c6c9865cc7c5c986d70c2c0899888fd58902c50a84c902c535cd9294c718a409b252b2cc3081485967ea0eb914df4568ad639626b8c735d721f50167986082ad28cb7b0aacac4d920ea6ae481629671731f35c0ce85589325cab240b142a1f45cc7cd71faa6a0e88b14a36909965828b2d226b8af28c816284c91648ab58e31db226cc536cd7364c75894a3f54d46d7246d87550ab33cad162a3629ae6c85346c8b28ca76384c92238ab4a76593f46d272c458b1cd75c91b32d8665) (k 7 15 0x33c6299e65a5e8394645865d754fb1abc2658f28caf22cd957d8a44507a894d5753918b7d20e6599e6516f4e6b26d9feafabb557e8af4dccc8b8ce3fd0b4ad473f10745d96589072c4af62c0c19c535794e36e0e6786dc1cd733ccb27))
(br 50
(k 8 15 0x58d3f1034cca322d3f0707f28c99629b6132c54f87f61bfc81916a71574f8bca67112e53b51b5c30d4e6bc9c2927f99a7e93b3c28d52408d745cff5584caacad6d862a023ba8ca718aab1326bb6d8229e8bb156247458895c249962c6c8da3f274fd9e27e8db3c9f08ea727f171524fc7d9619e4fab41dc5b4ca9e298c28bac4a763863a2f1f53cff045c7d968b98e7f9ae9f1aeab2c57231463c448f98f1b13d80a925c92ac132d8697)
(br 40
(br 75 (k 8 17 0x30d624ea247d32c4f4fa38a92c12a432cc73e8c7989aead1172ad966096263986b911b266ba2e48d9f69e446124462e46d86c52d6848b922c60a655d425fa0aecb2c4d731cc32e6163f8ad548db30c3ea128b986571825c8b94c91184a2e618f58a594fd4d5b3552422d6aba727dae916405312e54e30511619118b935446121756d4f45c9f44d612aebf45ad954c91653a2eadaaee427a7d609521f53135d5a51cff5c8c345d09628b9182a6a226cb14889fca94d49ca12aebf6aba515213560cf49d3e84cbf5352a55a41cd7304b1162c730d7246c2acfb4f2e258d750930d8a80da45886bcf47152501609551f445a2f1f35d5a32d07304b131cc35c85c95e58d3c615750927f1730d8b7d) (k 7 14 0x264c33fc2b57e4c839af570c35796c548afaea9e8494e8bd8c62883b14c1354cb33da915cff330c52e532315392a50b8b8854d4fa41c448facf36612a30d75e98660a2c459324fa129989f8b88b95ec5365fe53c0c5794e6b99f27))
(br 170
(br 45 (k 7 15 0x20e53ec6af19e53a0e6ba2e45d473f1faafccc53c0c36d8a6c9ae36d965c98e15e5731da9678cb3055731d1b61844a025c95a9922c63d3c6597263a9c638b12a59f0919e63c5c88a3663b0c7a17262cf56d5744a94a5d1726d1724abf41d8ce54a2ead0093d2ba5d08522c7633ab254a2ead2025c9b4569724abf42a97) (br 35 (k 7 14 0x8b19e3b90e6b89953d5f63111294ffc994fb190751d5c95aa63392b51cfca89fb3325e8b94e7fc0c35d722048b6291215162548c730d724245d1346d0fd1b5123d6286d808b94c56d5285494657b14cb30cc724440a7a80b0461b6432d079ea62a5196ab9fa8dae4fa97) (br 30 (k 7 16 0x564594651515b1abc7fa0e51d5cc989e339473f0c5afaa22bed59b759535fb3325e8b9177f94f0306d9564c952cb5694a6c9ae5891146d8613285ab4c3294b1638fd608cb304c331d722c48b08b449146145c559b64f8f67d30c2c9125c86715c5f3ea658a97) (k 8 17 0x33cff5127aa91fe8b9ae4399ec5131acaa69da5efd42c33d172bec6574c328eae54d2b58ca39f8aca9afd1fe6db1551998ff45e0611557d8c518b3570cbaf8d962aa33326a7f9b73f14f0305857ccd6322f0319e940fb9318a8b28d5e29eafb18a34ad179f90745e0699da41fcfaa68b9255fa36842e3e839ff5758c55c0d1b31d162acb12e4c11368d8d257a7ecf14edb30cae25460ab46dd4831d9683cf55d5b4ad528c131cc52acc32c5b20a74892a4493219f09264d2ad09f36cc32b92131d165d0cf5692a809726d08b2655a6292afd0a851982589734d5b44a98a5ccf46d18a5c92afd1322c4c14594a6cab40297))))
(br 45 (k 7 15 0x951fe679f56719ec5146d718e292ad4053d6788fab4c1254a56598631cc35c8ad2e4af2acdb30c61ac58a97157578a39f95157e66818d733cc331c45ece33cc78f9aead1ae61a546198eb90ff47ccf31d324595984986c50d93058a4a973492f235ace6bc04a794e8491f338ad548c52e6b28ba02011096295a5c8c3339522e6b22b62e808552f69) (br 30 (br 200 (k 7 13 0x196679f45ca02a4d9cd7182c50d75ca925692162a03694c45293a216cb41cfd5ca9244a020fe2a9f4d7568a32ad512e4c10854ca1261ac58a32c1f48540ab2529feb95243e95d6bab42e4854c8991d4fa84986c5406d297) (br 210 (k 7 13 0x6b1f48897258982c5146d718a5c8fa2c64260a03691615693d4aa923fd595c95d30d09629798093d1865cb5caea1261a2f6721280a2e6b15a529825c9f45cc7c424c358a22c5bea5c608c290921474351faa6a3b851fb3d5ca9228c61ae4a92ad8a314ab5847d2e512274bd1f53d8091d31) (k 8 16 0x10109e95b0745d966199e7d0fe32c89bc9643e90b2cd9c1fe0e7f8549b311184c1578af67b142655e33888b14b12e546d7172568c162a025e46b3f47ed9c51b5c58982c5beee447c6b1c5961f54e6b8d71f5851656156a9235cc12c4c331d721568b57456972991626c97309236c36287d59c6b35e0240435a2f670956093a1fd4a568c35c9f46099e63986d709935ccf3655a52962618c35cc7c30cb938b02224998898222c4518421c7b1fa0642a64c358b16fa484b127ac28b2b0ab54914a7fae4b5aba61a12c515b0115e22290ab495295966198232d075c8957e9516051130431e1261ac58b7ddca5d311829088ac2ca95c87fae4e2a4861ac49d28ca91827d2e45caad8a808c1274d5364939fab917271524891126088b30c7b1ad62519720bd44933112e4b130556c50fa1ab0a9ec06fa47))) (k 7 15 0x30ccf0c32bcd97f99ec516267986d70a9364fa6b91f31cc335d7245c529626c98263972b6c7c63b5d5aa497935e0213e6d9568b0c19e8b9abae29930d0962a5c9084cb04b16285498251962c5388ab47ec2a48ab31581156c1104618fd55c84b15c8d759e0247)))))))))))))))
(br 105
(br 180
(br 128 (k 5 12 0x25cbb27b334ed49515111622c4d599ce47fc5467cac65ca463a0f1b) (br 92 (k 7 15 0x6bceccb0839bd4722a4b4cc2c1bd474cc5c5196a3f4824bcfd58bfc2f6b2bfd2e28c8b25dae5f9ec4760e8d9fa2aa359b55d1f44ae7ab298afd4ca04519fa274950de53dfe654c8b1aa8ff1fe9950a1c26722a796a267354252183a4a11d97a4295e45652d5fa41c9745d96ab1424e8e21432f2d5fa5192f21cbf65a36a512183a4a8d93f4bd96c927a4d49149521454fa0d74d3689ecbdfad5) (br 98 (k 7 14 0x212a111e51ad45aaa47f9528389f509465a98e99044666aea4ad797a7ea7850cbd11495fe4cd71545114952183aac2856a2855e1f5252d552cf19e9787d243252d5fec924a999034c96a212459cc42d3cb546897214a7a664596b1d1258ed345a4953322e7a20e88d3445a671d5744ce3ac091684a149a0e71128c853689922cb54249dc951b273214adfab1) (br 146 (k 6 12 0xb52a46b94e365034d97eb12922c9622fdae5105fac5af71162639965f9531122321322266422a429b8ac2516227d16228ab264ae2554c9b08c990a546c9526486b5889f2a5ae71) (br 62 (k 7 15 0x9aa3a908c94eb1a3f4c96ca2a09b8d36515aa87ece5094758d4857d45555ce95d555654551dc89354451d45521bc864a75a1634d9454c6a42bca2b55b6a848b890922d52a432ca33ca957e2a4ab678508f2a533d8e152cb355933d) (br 56 (k 7 15 0x11d4cd0945429509b094d4e4b0c751542521ce86d3f49d1a864c7515425214a8bb2fcca2128aa67495344ece465487222674951495486f25351d4fc97d15154e433e9f2b22d1742521b6a8433d1ebc851ac4cb324a5099a94c965a0e6a9348ea426d27497a42fd425433d) (br 158 (k 7 15 0x1492928f5e5552f2d70a325562659925283263a9acbc6c99307369aa28c83a148f354914e853cbd09485faa116252996648cb369fa54904458de2c48733cc73260e0bf50a94c9659fa285216a9343f4a3589b2245aa6496419f072f69ca8ccb18e65a64d53f54265) (k 8 18 0xda3f4d5302aea8a8494a8e917c5d84aea72369fa90ed49a15e529ae2d6931d485094552a28a4e533636c31d292ae9164ca2f1145495c24c693a8aa1321ce8d52128ed84474a5426c39d11a7eed72223a84a2aa2a439d256f2132b1685152f3114d48b3429aad5090c733d4e4c9214d56a8babac59176ba1361b6a845896a6a858b1a6ca2aa146888d36922373a0d550a36da4d54542515ae93505fac51550d34d5234da18e6596a5f9aaa1525fa2851113267bf55d2cd54284d5368215626ca2aa146aba7e84d9926c9aa6596a5d8b5454d92c58e5f8bf7fa869265))))))))
(br 185
(br 151
(br 139 (k 6 14 0x68511aaa3a60eda286c22baa16bd5535cc52c5719e89ddbd6b60e63392aee5b56cdad70349ce596f58533536773f) (br 167 (k 7 14 0x1b24c9723c952c532567063aef3db89724e46d23571aa91d4d692a10af62959314b952542b3e449ca2b811335c5295564aa48c9705559e9428ea4414d9ccf4b955542948b6ce529c0a049ea923f50762aaa4d6ceb1) (br 181 (k 7 15 0x1494f53b107ae952143714c485c444f604219629aaa7274520ea3c0c9e8c0a7d6731e8a81d5c579476795b51d6761c85d5d8e2ae710af5ec2c5e97fab6bce4a3a528ea7a63c67b1eba4f55219ec79cccc35e7a9daab1518e3d99f1b) (br 146 (k 7 15 0x33b716442b28fa2a6a9da9311584b115945702948a940da14a4b1b8899abaab95781a2a61b08aba8f4588d549da0642cbb4ece241cc755d2740e22c509f5d841d973fcbf29e064fdbf3694a8e4fd961fe63cfcfdada7731) (br 153 (k 6 12 0xa29fa5666a8ea84b0a52b8a3ab911d50ace6be458507bad9769d9973d2524d6ceaad242ac8b46d3b5893d525552c6e2c5065d9d8535cc5a491d526c311) (br 90 (br 195 (k 4 9 0xc1ce53b525454752951d0b) (k 7 19 0x13ab1b035d9fa9a9da8f31276a3a9b612bb490ff3254798d14adb42cbade286164c56156d0baece52920ea3c740b73f4ec9d3254d51e62a4a8a322c0c2d479c90769d7751e3a94f3483b4eb3aae42d8ea3efca484ed4a7fa9aacd754551e624c5497ea5241d478eec431e364590719d2955a17a3)) (k 8 18 0x21ccf2ac27cbb2accf50855cc42ed5549449724e5594d515474c693a6cab73115eafcf4b9102c53e8d731c679565ca9c522c4b917a4e9b2629727d1b8cf2acb9063a95353fe624c6b24885098ea55f4ffb8a227d22d7455865a8467956a4a24b927288a3a8aa7a9a9f6ba611969da368584a5555296264a8f311f53d254b9539bc27cb12e4a706e7eaae4faecc713f5b13d5e96262c2ccbaea2c5091eb38b0ce5355351547488a528ed253d142b91429ab16ba99)))))))
(br 141 (k 5 7 0xb5abe4ce9e57d4f93863cd67ecf09f9face07d4f97f3f59d8f3b) (br 147 (k 6 11 0x8bc9492dfc679ae5f9ec6795617b0b1ec81b3cab92a3c8bd5c85aeea38f68b97e2bcbf67b54858a2d7ca75588f69d932ba6767a2f1128a98a7e2ad9e55d51524a7ce61707) (br 139 (k 8 14 0x207314451d15798c8451e63252ae62ccb1975758d7e67ce49cade84a062fd7f5bcffabcf44f6135f1571ab3990a4a4e54794d3c0d532e6292dbc4e96b67adebfa3b879c9874e6433b04c98cc194a9f0a725f2c971ec1f4de4b87d4faac25d9214655cc54ac7eed9627c9731d36262929edb3bd8a315d51c94d511da3992c793152b2d7f9dcfc4f99e1314a552aeade9f13e37a1cc7658ff33d3f4860e161b7d34a6ac2abaa35d88961554d70aae749535ef6cbdbc3e8714db3e7333) (k 8 19 0x2bd576b0c61b755dbcee4faeeff09f7f9165db5d6757cc706360d9b26d5b0a344535494cb5fa66bfdad8e32c8b56e0e3266dcaf1ae66c3dac92a66bb62c40f26b1b0f5b7f97f23c7b254c3a06998d76b62cc984dad651b1c9f9ca061eec75b678c9adec39ff4527b2154457ac6b79af394d617470ab2d4adabab79769f68dfe8398e31d5f56d6b1ed07145485294cd03b5ab6ff17f5bd8e839ff0ba3d5c55d479289f6a8876794e5ad5e5f996515254848595667ce533838b7b2d6b56ccf63d3c31e4fa8d6b61e8ebd8971dc90b0f4759dfe2de32d3999d1d8e29aff6bceca394e4ed8e579ae8390755825c1cd513e6baaf5b0f6c18b52af2555e2c35cf77b1466bcedfe0a731c979d8d655a8c558d64daf68f12526d3362e8e4b9ed9f3f)))))
(br 190
(br 170 (k 8 17 0x6324b8b1379b60d5b6389f28dae4f60e35d3341cf74716f574d7a3dac6ba5694c2c99a0ea7a7eab30eaea6692894a431b2674d3f490b72cea9325a38bd63d6540e9e485394f49ccce0ecf1259fa7a80a229ca6aa7892aec854e55d99a2a94bfc4f49790865acb334fd4f9c85f8baa697b39958c5949454e52192a231722a9ea6a9c8b96556da893954702b893908952972b6d44536728ae05022c2acc55495142fcb5324faa695d5ece460672b8bf542514d91b25e8bb391b3352728d97f294f56251571565034a4a14f522132a11f51722ec50d9a2ab69ac96232f) (k 8 16 0x11d5650928aaea6a4d511b0c9455d8b2ae6cc1ea2294d52f4d91e4c9b0cf483a3688c0458a22389294d6c24a8b156535585119292980a7a133b0c94488cb3d4d4aea6a8ad4511404fa495014f492a227d32480ad46b792923ed9c9492a253711845fe041c717612669aa9b119290732cb0c967a3fd0780a3c0fb614266ab6a22a291d4d509a4a0241ca332c8aa6b2f9ea848da4a88a5e2be4e4bd275f9117f93549d1b4be0e534ff41d252a3112fe2ec51625194e5792f494fd5c97e2ecaf5e8fd528fd2222e47d9aa028aa528955888a2a99a52bd28ca72bca52c4adafd3ed7))
(br 195
(br 170 (br 158 (k 6 9 0x1174a48f5644e53251cbc98a06949039ca42d525e8b8a563b2c9fac6196d5c5e66858659b33940d8f97a43071622fccf6aacafd) (br 126 (k 6 11 0x95b8ac5612664ed2f51f4a51d5943ac7310b5679ae83c245ddfeb58d52f6b2b2ce4544c597a764bcd79ca3695c449fa665ae7321) (br 94 (k 7 18 0x14753d6122f3f4c498cec4c68b2f4ad5119998aa2a2ccc58e630308758cc998ac216f8ba665acc455575425656339065a1d6398c04a2a06809aa9cca417665cbd174ee8aa88a3ab7454ee629592f56d2b9cc44444e64c5299cc8492997150776792f4fccf63a0f1b) (k 8 19 0x92e556512ad52946a88a5291b4da12639f45286f424c73e87462942808c52549ca22929ab31285013e8b418a991688ab29562228a9f4892554a588f4222ab2951e12aa5325961f4f6294a9254a1405aa4d2ea6aaa2889115164a80a128aa4225e83a3642ac331514d5312d0b2258923252a2a2a3711455211aa80ca71a214d524311655292226a9336dde92f46d2535511515294851514592a128aa436dd69094852507d286626a91b88a4a90a538dcea348d8b5212b931532408f64385aa033b63d034459e6a8b95292535c58d1331102c54045ae62a146858c9492c445c94a5d26818f39509732f45488c943fd0e3ff4ab1cc4fb5d)))) (k 8 19 0xb5a664ed51b287e9fe8bcfd1b58d27b68ac9ff3f546bb3153cb28b5a22459ff5d596634929262a76998732d5655ec35cc98ba665aaf5ad196b294e56ed65adb4596235d989337e88dc453b4ce034525e8bab6a7a569d829e0e65cc52b4be7e53d2b4bd078da8a5856f99c74a4a8b090ada1747939fa81a36aba5697a661feabdb4b6b1a7ed847fa5f495767e4fd5728eff4bcd79d92f4fc236623e88d62a2498a93bd32d7b262b51fe8bb268a162c55869f2505aaf68a2072553d2746d2faeaca5151b8eca48da5ea8c54bd9961726c97a7d314abacb3135c6c8d5ab9514cd7aa4996650e240ac235d62808bd32d65988a4628c54c9aa6794a588f722184914045ea3c7e99680cc4d70fd5890265a62c53c96b24f0755ccb2665fa62bd996a7a0efd32265a9f2f509173fc97b3d933d))
(br 200
(br 170 (k 8 16 0x31d4f41c83a9e9faac5de7e4e54f446ce46d3356d116389aacb3383b3c8aa4a98a5224a9aa72aea9b0755e66ff1395754d98a4a9489cd5d215be7aaf8cb48490abaa6ce4b8a9b259f89ece65632db72ed6f5753999c5c9e93d45db74a5675de0625703ab9354a6a2142bd131544fa62d745d135ae85597b5759ed6a7bf48ba534d29e8b98b3d9c931272a4a635d307174967e524c7a93354a52527a9199894b1cbf8d9335ad5d545258acbc495514857a3e911aea7a4fd3354499d3499a4b5d2433d278a124292af463eb49fa674d3489fa033549531546db47) (br 158 (k 7 14 0x2e43e98a830fa5ca743e98a80db45493c428b1819b2545335ea9265994595ae6a99698a4a2c5714c58a808042c6066c9314cd7a65a922e4a92c440962c516240a02d70ffabacb31288a49896218aa91326aae4b1288f44c4e2628913ea027904ccfd5749d09839464fd094cd964d527455aa4bd0b7e9337fa84929aa4cd96c9) (k 8 18 0x93a3684abb470b2dbd5d679fe161a6c462e2234d93ccd2f24e979fe574a319733a3933accd4217479588ba4f4d99a5e94d5c3168dab27fd74fd4d6625753546e02b0a9a20e8d9fb312e63a8a8b6cc535535710e36192cfc8ea522456192d3c8a8d955d6541c4fe2e57a0eb1a5ecb98915b0a03512ba575295aa9e84888a6a8aa12a125e5797e7f9aeb9ce8fd535354547ea6a8aa245f9feb93290949c538e265964424fd98a258b192b88e2b0a228f35e4a5452742484b5c426628fc292727ed73fd8b49)))
(br 205
(br 170 (k 8 17 0x1672224c5215448a4ce93470692534528b9f5be8eb1a66ad88dd1e7685b1c33e8ebf14f6789f266afa38b3afea7abda74cd2543aee2c4658c6679035da16d3abd4e206d3a9d2551d7e1115aece51d6bbf91e9927a5ca9c94ad54f4953363cbca2aa290b3e81a664553397b5c35e5e59e9e5155148503a39475ed8f99bfca293d53c42e2298a7b452cea7ce65ead9314868e28f8f4bc3b18d7b31e668dc1c1016597a88dbe8aa896f9c92f57d4781888a072f426c6909654e52f4ee6717) (br 100 (k 5 10 0x479278d946a7b3d2f12f53e8a99a069394540d2b49d2f172068dc1c6aa0eff) (br 90 (k 5 8 0x1475dca3a9c97a363d933271314a5aa9293265c5c8da4f07) (br 80 (k 5 10 0x53cd712b53ace455af2f10b1ce228d93397c9c55a1697c1cff28a8eaba99a0697a9e95a4f17) (k 8 19 0xbf1af2f3fd0745c5453d2adb299c9c98a5e99a6a49d15426929d8a2c45714a4a2ab73128b614cc9526299b15354045e93e3f6ca65cf497cec49e4a53a1349dc898d1d2f4cd5b4d480ace988fa629974525f3b1ae98acf49e69e54f14718b4d9884ce634556d4dc2898ae284d15154752b4d54d4eedab092a49d333fd3517a65d1d3b92858c949524ec5a491580893a2e84a6632cc429d3347a2b011625491f252549892b6724a4aa02d726251622b8aa2c5262b092a809f79a263474cd2f4d4b1af7491ff3b5474a8d)))))
(br 210
(br 170 (br 126 (k 5 9 0xb7d1d0b27ed72fc9a8c52f4b1a3b3ca3a7e55a170713f92a422153957666ff14798b02b8a232f) (br 158 (k 5 10 0x17f1731d47081a8f17426629a8cf3fe67072632f2ee95931aba7f39) (k 8 19 0x955853119289262c52e44251135512929012c52a48490c458a4450950890cc58946c9fa4284a2a8da0c8a912639926296a691525a93e9a31501254a14549892284911279214c5b94a4d34dd6894a0c5493f7a8d1726291b3642871a692668b8c592a12831424f46e745c92912ab146a2a3d22e6a92a8094a4894246d214fcb7ccd15a69b4162a6cfd0392a2284a2a90a736d0ba8aa42b0864cc4914864a6a88bad684ce4d53029ca4325b69f49aa12226624450950a4a629310d533cb198a24c5162b92e8bc89ae84d99ca8551315714050924463abe83a2e7fa6b31494fb5d18a302a1544b1406724fd1b5353927e8da72b12e2c0a06919291b888929175dcfd294cd3990a2abd))) (k 8 17 0x4949729c23d4ebbace28d6b0b192a6a94a671b2d69b2a32b56e8ecf0cf2bd4eb390f2f2665753113f334a55140eae4967e5749eccd514fd1597b5c2d6629aa928e95734e39b5c9fa674792925455aa4cd5140e22ff2a298855cc5474bd0b9faae84a3707125445074bd2242db224aaea25a7596ae4bd1b41c5f9ec995a85599f2b56e672714d47429d973d999bd594b593a06594b0a66cb29a93a3b8b24b7b42e7f17))
(br 215
(br 170
(br 158
(k 5 8 0x31ccf1038baeeabb543fe67072a2b8a525ada345e632f2ca5796b4beae819b339)
(br 126 (k 6 12 0x10b0451e56da3acebbbfc83a8e4793eab94f2f0ab2bd8a5c9595eb5c1ed6b979febf1314bd3e43a16c72424ce62264d53e93b9292acf) (br 94 (k 7 15 0x46d815444e52f28cd55362e235ab998ff5ad63aecc458e628dc04979aa9ca3729147252850b4591465c96a57b1e6231ee2224b92fd632528ab1a9a9da5e95aa29ca3711256399313651b9caa251cd545d77211af15) (br 174 (k 7 13 0x80cd46aac7311353fd0eb1ce5154945f95f1122214acb55d032bd111a90755caf445062e4a54449e58e725d10e58911c7ac64d25215e63a0d0e49511bc93fb19074fd17dd88dc444893258a232514232b56da46d114949e8d) (br 182 (k 7 16 0x1954d5652944ab544e5aa2294a4e5014866abb91b4d9178498e7d1aa5284ab54a5264fa1d11135525454fa27288a4a7d264b16292a1f542d491b486022d11b4d5216067242622baa4a3d12547844b5250b2501658a1405aa495093d934368895e5aa2c5794564a1b4996292a808d52a43a255654550116857ac4a91ed345453f46d959895746d03929258aa124266a46e428d) (br 62 (k 3 5 0x5d32d11494d5) (br 54 (k 5 9 0x2fd2535495404a12128dadeb1a7e9991190a2b4d) (br 70 (k 7 13 0x2369fe05335d488c8454a031524a88888b14d525501284d235d072231733cc7455063552522f1127e34446ea90a2a4c50148551c68d94453b278d544525d0eb4485296a9798893f4cd1546c9da224fa6ef484925285314071b9d) (k 7 19 0x44cc4c52e49513940d1b98a6a84a2aa10b998a446ac848adc5012c48098b111624c96a2a487324b12658a4852a808b15c9744ce6288a2a80a424067294b12b88c9264c52d4b92e8344cd5248911588a92c498b24ba1d24a88a428aa0294895406724c4912c501c492f456e2242953142c58b312e5012e8b45c9622d4b92ea2a3d)))))))))
(k 8 18 0x712c5294d42fcbb528b8d15475e8595948958cc495252989029ab14b8a5298cf5012f2a7ab62fc45af439ac45eab619717c2917da94d45d090ea24589526526684b145e9f662277115657127e93a3684cc6da4a8c52542c90abd264a9089989c4628736b8b2b12464a515515644cd1b98a569fd35294d51580a3488a2a4ed4759484aba9aa4e8d9179fa777929b6726684d6e624ec8ba1331b693151465cd5158095729f0728cfd4be7aa113d222a7156c18c6872229ea5e2e42d2f8392529d9e494d541dfec915e49d4e7f83727cff14251a9e2e25e85a3ca733e0eb5))
(br 220
(br 170
(br 126 (k 6 12 0x2c4952e49990b2ed3397a364be576f12b485325aa6684a4a3b0f64391a5dc9729cd741d563fcc74f8b56799c22572628b55593e679f4a3a569f96b979fe67afc679335ddfe4be0ed5) (br 94 (br 141 (k 2 2 0x2fd07) (k 6 19 0x2eccb6343e98b0b49529a2a9a9ecbd5b24b474ad510c921664dae5e5acc9ada5292a573914798a56bc8b192a033f0d55766294a5e929294be73330e69c8d55dc8515)) (k 8 19 0x2a4b52e462aca8ab244520e88ac4c4a6a54b54485aa5ac83c2517889319288da7f815d488c8515a6975212989234d6877a45488a529090198911a8e375a16a84a4b8dcea3445e222a64a314453549cac4848b1989228da68745496a5c99249511588a96a98142575454429aa4262292e345271ad0ef48a951c6eb51a2d23692a129fa028a86aa9b31405352568da6b0945498c951b6d10988a2abaa4a2c4baa4280a34b94569a3d2128aa52988a99298b5d18a929526a9214a8b1808b0a54894c448539988d2c5404b9a69632c4d51aa5ac9498b1452962b9ae97497921889aa4864a1a150ce5454253144488c9515ae89fa8f3127f2b26b2f4543266325b69f47f99ebb933839bd27d174ce5e25f07131404a1326c2ba8a94d5aba12a298a02351034fe2e8393d9616f5fd6baba07174ad334fe733d)))
(br 100 (k 6 9 0x13349e4a9fa5ecf16ab5a4a84c1c8ea7a9292524b1128d4e2669f43a0e4450728d2f171b792a0699a2aff) (br 90 (k 6 11 0x6799685d1d7755c6abfc6791e6593597a9c9899e8da5f0725e8594aa3c9c354a332e6284a0294a4b17) (br 60 (k 6 12 0x5fa949f3542957ea92ac449424f9113f57eb11626ab3c94a5697a6622e3ed16624c67e5b55d509659e89949692bd131495094ad334fe2e97a0ecb11db8a9294b022acff989429a902c5) (br 50 (k 6 10 0x179122589ab310d5989976d0895e95258c949516248d248ac0427ccb25901665315266a1633140549889014c53d409fea1) (br 40 (k 6 12 0x17a4092258cc4591f495252576e2a8b146a92258d250120e8a90746e8e4ce6a58531405024c54940561106224d5fea1) (k 8 19 0x11257581426da4cd090e88232cd726a4b3124a54a3c929647d25498ace478b29292b4926642533b78ab2c62e2acfa418a3364b15fb14516da9aa2b0108da4f793547d405322f75d3fd164f48aa4f79539314d5034ad1b456d63fcd74bd2799865cc53d4bc5868b118b88d4f47d3f612a12f22c64a444b15c6dab08d504144af4a520444ac662254a2946b1a49158097126a8ea2b611aa33c4a3648245cbf58cc49aa2b010e69793e65cf484d2542290c2a247d316624c6da5b47db092a8a889254c535692132c5354a9929158080ea125749ab68fb3145498a3a8aae4a2b148ac04399fa4f99697cf43083284d25423d)))))))
(br 225
(br 170 (k 8 15 0x1334394ea6d9db755d4728eaea7699a4a9c87ea728ad7533978ab27e7ed7045a0695a76871ee5e16a7b9fafcad93f9d8de60d3b22d5b978aea4a8acbd474fe16c715b2b699aadb31bc659ee5ea393d4d4a4cfd2185c1c4bd314a6babc9072429fd1e4a24a94ded3ba78aba8f8b72d5b1af3b99bfc4feee4ed8eb3a224ec9dd9ca7dde5e7f881aca99c6c92abb5b4ad3ba392f4ce0ecf20665933495214fc88ce69a445213e892a0294e25211544cd21ac9927f9aa516233121681d1d7a16398a1294a95252138f3fc60e5e9caa31151eba2569da9ea6aaecb5fca32670727699cbcb7a5e95a66a7ce67b17) (k 7 14 0x1250233897b45d12809962ad1f311179892b6724a4a91180b5c17ea5244cf2f6624a9f488ae2a88b12accf98b1483a5e49d0735d5635d3e46ca34452f41d9e4be167f851e8a93a67314750928e95c462ea1177679fe33cab538a12bcbf29e4e33d0b838a727e2eb525e8d92525f11678ab42e0e14eab12b6590a5192d0b8b9314cdfec9))
(br 230
(br 170 (k 8 16 0x51d77043d758136f3b2d76fa3a16c72ac63ace4a46ac24b568c90dac63a93252535d2deaecce8e354fd494a3b4f1ba7b3c5753588a4a9ca7ed711e56d5ea793323681d1d1167956486170713f4e64a4fd4f90883aec854e4bdaf2c7d76668aaee94bfc9984f9aac92be3797e6aa1d4d9890394a425acff1966ab267227f31425214e60e28b314a5614e4b14864a515514e5214ae231732ab69252554db0b02b89354e56229b616050227361525815c5424d4ff2d4a74951751d6b13f8b96a92b254d988c1ad73126454a72a1315952a317496232f) (br 100 (k 6 12 0x46d074bc9f25e88a4a2d4e653b3c29b3147495a5d96428a6a7b316a92f40e0e51551888a2cc64b1708f4564aff) (br 90 (k 6 11 0x4052508bd1db744979276025ccc42754d989724ad9c204ff29662585315266a84a02a109d98a3a20e93de58f9a9f4c5) (br 60 (k 6 11 0x5897a54cc42a6626bc946bc04951f498a6ac50a55ad473fe62575018893d8ea2a53ca7426925266aa1) (br 50 (k 6 10 0xc2a62c50bd98a247d2623e9af012542c6626bc95491364c51d4268e4c5022034d47545526227f9115266aa1) (k 8 17 0x2ba538b1074e245c8b424b1b68822ecbd32c9b3111724f3398af26bc0416331449af252545e92a7d1311c4812c6de2c62e5f8d9264fac521293a0288a6a33cff42c564c54547498cd444aca6598b11229314d511978a395d9fcc4426629da668ed1446e6301cb96b5754f30288a6509a49276051b4be2aa116d07441136626b9792c4d78093135e4a4a858dbd172fd8a4d531404953e8cf4544fa17472128ae3c98a2a8ea044fa2e85a9499a2aff262a4cd430a1254c45422904d5b471988b135e02224d79292a22289264b1628fa4750144571604559fe67a162b3032f1474fe628ea8b97135214b198a3a476e288915152d6aea9e45a1349508f44cd091c6621628935e4a35e024a884cc58a3e933454988d24e8734723a98a0499a2aff212a4cd420c454251))))))
(br 235
(k 8 15 0x1473fca727eabc1c53c9d1708928c9f40662494fa4798abf11b4ce6a41d1b8094546d6b12fa2a4f174ce625153f46d338e88ddac65ccca2a9b178894d1f53d3f6128aa842f49f9890258aa280888a034d22284d14a6af23eab24e9fb35266a2c7453eda4ecf51550994474fd9898a8089d6345a9f49abf498acabd25e6a9fb3d2668bc7515509e45b4a4d34fd988fa8098a133a2cc5092f299a1335292fd262b6c748da5f1550a34494a34459e9791b55d2f4fe0e22265946a721c889469741e2e495314cdfec9)
(br 170
(br 158
(k 8 19 0x192cb2774f5946b99e7f85398ecb28d2f35e2e4cd2f83854976cb1967ea84bd17757153654ec839fb034574241cb5a66a7cbc99b42fdea86c324bd9887948a42535355958956579704b11fa8ae8521508fd2c898a42a1329214a9595854d2b2d5808d48b94e67aee55d174cd4f978cf42d2f838c733d071bdfa831216ddaa51cc77e89fa43172bd96404bd196d5acb314860e4f2ba4bd6b6592f6256b4a54dab9b25fe064fecb39)
(br 126
(k 7 15 0x23eae43cbd4f15e9791e4fd1ca38ef7728ebbaaf3f25ca716a6c8c52d585589aa0cb590ed85354a15ec1c14244a9a22acaab142af629212ad725657ad71258590e4f96f5657ac728e9f8928f68718d4d979febf121628b54cd0998890a2499244652fe4a44491264d53e92acf)
(br 94
(k 8 15 0x10bd0b02a1112b15449c8c751d6a4fd4529acb28cd58b8d9abf6f2a5396ae6625eff58d6baecc44ed5140d3f51e628dc044ce5e6aa369cca43eab21697251db5684d94a4b9084a398662364aea5239a244d16464ae5224fd3320e51d14acce5632515d157a3c94a3c5e8a5ed519d8c6d155b28aa6d1d3b98a5625ea8c5d2b9ca37111779fa62444cb46ce69988ba5699cc54f3651b9c917404d55dc84639af15)
(br 174
(k 7 16 0x11118a990e49aa8a98a239519e4517e495315a9325cb548b97e5a98e515155ca948a901285aa284c513d0a153312c491929254c5355450946e228d08a5c531444b95290113c58c942c65e80a12ada76a3a4a9aaa281a3711469342a49917e88ac64a2c4d52c6a5265122d4d52c6024c4b1628871ec98a948dac5725d)
(br 62
(k 6 13 0x1151743266250a028aa43611526492290c951124a90b543fd35114c9262a59c890c5ca75e4a3c262219e489528d0842d114c9928c54c90951503203396adb4b9)
(br 182 (k 7 12 0xa931498a4250ad4b135498a128a909a6849ba9214c9455451b485095e501889314d5096a8b11928896290a2458994954564a8d25e2c511665319285896a81c95094862e2de22d151b48515338b132ca55f931255aa4d6026d) (br 54 (k 6 9 0x315492fc589232535495404a12ae4a6ea55e1241d2f8d9355d5019f857e629adbe666059390a2b4d) (br 46 (k 6 9 0x324b135458b14a8a4258a55011714852a325122c4c92d6625e4411a499cc58a242b18088bade99325734d) (br 30 (k 4 7 0x2a4b52c490a5258a028d2e515) (br 22 (k 6 9 0xa92d42d58a8ab24b928e88ac480b544858a9498180a2a204b1364953546aa23011314866653a9e84a871a8d) (br 14 (k 6 9 0x2a45494ec9152c520e88a72b11624a98a8090a42517888bf2a4959293146c98a3683152649a45493e9a8d) (br 70 (k 7 19 0x1752eb792ebc922b8926690e1490e5484a2a94922908c5c4824cc4914869a126c2315498890a6a9212d4b12fcd5222a92464a24b61545212c52a355118088535511425438d32a21480c44d5c6898b548518d84af31127b43bd21290a2a4fd3322265d8c4060654ade5f24a489424acbcc74571bad16262a52848a4b15254c4a7a12a12665ac071b9d) (k 6 9 0x1028513e4393555aa4549424fad4b91725398e54a2ec92cac6a5280b544fd3942a222d4734a4f6b1)))))))))))))
(br 100 (k 6 13 0x12f46c4951e4954649e2297b3c5599e85a5f071468891d4953d4cd3e146a72f888a9cde2629ea669f284ee4bccb214a3438cb28d114b892cfd0383c5c11f454cd034564a6aa0eff) (br 70 (k 7 13 0x3f663851814ee636d10746d8998c0416d4d9891f252549892a809f4c523a88a128a99d17a589947d9882c4cadacc47d45495bc96b4249fa4e8da1331b685da9d5d53c889aa9942692514aea8a54963111b25496288cd51580931455094458aa1) (br 60 (k 6 14 0x7d1123ea03313149a9274ad654753545509a493b4ad094d51d456da62858d259956484d8493997719e8cb1c45ea3b11196853f6624f602a1) (br 50 (k 6 12 0x17a6793f31204a4d44b113132d45aea6b0119e41ccb23c58a148ab56b24268e17e9f1625497e6a8fa5ab3e6a4042c6ae9dcc50247533455fe354992ac54af4b132e22a1) (br 80 (k 7 19 0x5b4c513f4ceba7ead67fa6aa3cc457662b6ac25ed64b091b3f6634d0fd9ad244bec2a487fc5d5d4ce634514d4d5aa4c8a6cc60e8dc04b8949c0ada46d3398933b0c74aba2e576668da4e3f45868a9a961a6e643217f315354948933575531129aae8fa7ec2497c5493a2e49e0e519fa22e9f53e5e17e4fa5f1741d973d) (k 6 10 0xa720ceecf14f2719e85c1c929aa4d60eff13f1731428c7b448b25c92a2c64ecc4952e4fa4798abf)))))))))))))))))))
(br 100
(br 180
(k 8 17 0x2228d26d0b4e51523a9a8a742d354ce9222a8d514a942d35bc94522a9c937494d509b6a849aaa222a9aa36da5b4a94d46da6d54508e2bc89b2a5352293542e133d16daa839ccc9c90b2a6ae83a5c42d356089f83b1e7a7d22a4e92abcac22c49f29ce25e4fa3fd6d2f24f9567d0ff1f6f68f2a654edb1f08d1f6db5523f9723eaae25365e44451e8d47c4f94e4d9f6be19561162888ca8d6343d09b3d27448a227d0fa71548478faaac1cc72fc8397f5f47c9fcbe6a1173fd1f4bd5cc785c948a8bf4559683850acf072fd1f24b2f9a8a6cd4aa24b1d2753622e83a4a9722aa331c9d85ae4b19358daae99a062373b4f49dcce0e51c848fa25cde4fa67079f887978a34950714683a5c378fa877f88da06495094bac43eaa490ad59e2a48d9ec4b90e8f28d7ec5)
(br 185
(br 175 (br 147 (k 6 14 0x53ca7b472f30c978cfaa24da2e221428b608e6a717e9747d1b08539a0640d829794f8db3c5864a98a231717707) (br 139 (k 5 12 0x1564baa2a69259e8e684a3a97cfc538e67fccc92a1303) (k 7 19 0x27ccc9740c8197e28d4e0c11c48528c8f67c954d4b892afd61bb8cf5de36b3cfd5753c43ace5fcbcabace4ba8e67c7c98a3e8196f5ed6355cabd151540e4a0fb252851f475824cd0388bfc29325475099f892a133f54d1b98981236a4a6a8eb033f425519da5f07))) (k 8 17 0x11f3fc81a671718e5e8fa495215152f4553b46db45e561a6a62235423e9155e8609f67a4c5252f47db6aa484b3a427124c5255c5150da088925c98146e969a3eafa41d175e8cb9e8abacf4d1f57d22eabaf53dbd9070bd5d9168f19ecb11aa697aa3b6b145e899c5d6551ccf659494e60e60a23512ca5caa262963b68c72691b21d534bccf133c6ced1a2c46275ec194f8d5e46797ec518a1d18abc8b49fa6684a369a9ecd4445074f58f0b))
(br 190
(k 8 16 0x1094851511746e7e8fa929c9655ad1799a7a47d4752539b6a6c9e973510a12c45e962a4acb519ca2a92883ce5255148dcbe22c5111156a12e4c53e8c5a68633167a17ea993e630fc874bc5fb3d1b3508d2f54625692a227fa0e97ab91628c8f1bc9763c2ca29912f69fa6761564c6dc447ec2acec5750c155ee2589b2a4b13459294558499aeaa2c967a55cbb33d3f4cd07342b8ac325516122ae6790b97a3a8d94993d14a2cce224754d59460cf5518a888a36365455fc9d2f26693c7cb797e4d9452d4facf14f3696a51c1e6b5f)
(br 195
(br 175 (k 8 19 0x3168a48c950945492a2218b25a4aa25155198aea44531b2b5a8aa74515254e9f42aec0cc561595599fa9eb1a4e53e1240d3b88865a5f314ecb093b254268a446928adb4a485d9964ce228dd166251503b6aca49d6355d3340d1b16f7fa5e67a2e5fd164a5462abd12f9fa66939aa839275bcb0dd56355d335164a47d3355d27496124bcd58acf45ca6223e81a8b255ac2ad3b9fac70746d3614e4596b490fa8fc944967eb1a37314692f47d173fc8dc1d8b1d) (k 7 15 0x83a5e2256588aea24b148398288ac64949b304d581916639f49da2e2c5212851162895548c1446a285888a8a8acec95a5e87131a2aa284a431724acfb689dd651142d6dde97124a95a5e99957a2c5c81b3f5a484c69b2a8cc73a8d0cf24d172436d4daa249551548cf41d8a85af48f8a11074b9167d549721f49b4ed712e6a233cc78592f32c67c1d8b3d))
(br 200
(k 8 18 0x314a8a429a897304d59f98e7d27e4396167a2e24aba9aa6099f3f5451151d35b6850e34d954497b173a8d2e4b6a6a284692d48d6288524490a35125c861972c5234da314b92a4bb4d33648539b695241c88bfc37906cf2fd8a4e515306a228cc785af43e9715654dbdaa29aa163552f5c9074bcbd1f58b3d26a2628e8fb791364b8e65da065c561bac941cc9798a065c56192c5c8b97ec39f93f544aba7e5da4a83cf5358491f4749fcad354be2a125a3b3d4f2630726aa3c7d2f8d959635355d5654545aa628ba228aa4b4d111a6a2a9adb497a2e4ba0e67cf64e103a3acecf49c93a9c9898288c5ca6ae2a7ac229e4a60bfe675f)
(br 205 (k 8 16 0x14f4cc8fcf54d11a137454e606b188d2847d1b52e22a8d2f5466390331db55129a989423e87d5bd7a9e8bd1f49728edaa8aa47fa0e979072fc7325ec641c972fe062070751e6641c7d2f636c520e46e5e41d2f468fa4e521b6a7b3542c2c69ea3b1722eb3cbccf1777ba292fa8a2a41ca292ea3c5e064ad3117b60676a7c1cbf28f1f4be360c146d0367d1d975dd4f4bc53551636231747e660ab92af2848d53062e61afc889824b8c32f52f8da9c6091e979318db3c9aa5e9ec1e4f5f) (br 210 (k 8 17 0x4f48aa429cdb5895448390e67b15352c70b13e53861a36a79f907978c542dfe27e3e28d036788ba6d514d58e8311e42d4e6798e9aa363fcdb26c7730c9fa5e7fa9c81b3ca8a6ac74196c629529a8952251a3e88d24a609f6da19ecb41cc19ea5c30e7e40e2e24a8aa1288a428db687dc4aa24951b444a36287d4f66abf07d9e85cb169a116c526d0b5eaac1965ea8c9155e4a3e92f2da8ecc465aca97cd56a4f5254762e45cbf618c141d2f4fc534bd92adb495456524b3d1b33524a8bc464e2ae6cc9492a3ab528f17819352749fd34a6db492cf6124952f8a935262baa22b2a2a9d2626d1f5ad24a8aa2284ad74d1613064a88af43060e5fc752f8d839ae24aa07475dd674bd272ae93c7c88c5c29e4a6abfe675f) (br 215 (br 170 (br 158 (k 4 7 0x98a669ac1c99a169acbcd526ac1) (k 8 19 0x88b1426d35818c13567e639f49285fa8cb52c58a425424952a5d4acae28aa432512fa2ac6a8a128fa6a90c449ab549a942c1b68bcc445d354853077a57d7120e97a1c90aa244521c6c5c8fb3f5a24a59284c69b3315473a8d2e4172972d58aaf9315493331e6a484c122292a624498a6518a493551a4c44aa6c98d7ca94d44bb143a2552524a90a22b8b1442946b15e5152e45a1314bedac4b155f17335368b90b9bdb148d57ca92ed34284ab4d931456be92972a89073fccf2fd8a2a331515394552554a16bd)) (k 7 16 0x11520f355142668dc455720e97b2cd9b3a97c7e9a46caba5e8dd15655e93346e3b31109a2ab2b895725f3f20e97c9e636d2128aa549aa8a29ab6c25455ac93a7f174cd1d98a84516629aa3a8ab0ab91751b3459897529b7928b898898217b4547d31b8c94d0a1241ea2b89074be633d)) (br 175 (br 75 (k 7 14 0xa322292a569dd5c2eb3d98a9a8e9824c561524b0c264a2c3259acfc9fa6a84a4a8ba3f03088962c562c46d564a2ab259d8b1c5ccf4fe629ad148f88f5fd571ee22428db42e0e60c9c92c54839068f86947d1a2c288a634d368fa33d1f2fd072153a41e3b1b) (k 8 17 0x8a97681d5c4f0c343dbc6f0bba2911998bb9f899a9b114960639c5c51e7e9786d9724e9572593927ca93f55c8b21d4718327bc8978c155c9d975de9eb585da13574fc929aa60c9c93a7f038b986bf08d9f9465bd6317685d5c8ecfd091b2aba23338b845b55251361239f5449b45c4450b041428f8b87b42e5e731116d98697c6e4ea70bb27e7eab93527f314ee362ed1b9392f1259faae9f81c1c2ed8f55d4992a7a9da3a21c6f1dcb7a9e668a853a2ea3182838debb9f895a1e06ff2eeb384ec44852d485af64e4bccb9f8399b6bba3ccb41c93a2a39a9c9b27c5f93e9993e3616346e4a5aa1299ad74727e7fa16a9ddd672128741d4641d4749e06cf)) (k 7 15 0xcf1214251546db44a9729ed4467a7b352a467b1451c2c444c13e8486da954c45db144857592ac22ea251a2f6c52346291aa918a4683a254a1168db6d0da46cd69a45ca733d0728cc19ea5c508fa4bcc128e7a5e87d2f45151f4ae2284a42a48b198a36da4c4892e6a22354d4f66a4450346c39a8d8abf26a4d4da18a859b67a08730d8a859b6da3042ba6a52a5c8b4ccfa2fd5120e5fb149b42d7aab))))))))))
(br 95
(br 180
(k 8 16 0x28f4d4f48aab4203155153f42521162516f28ac951b6d15a1b22862a90a028db69fc5267ea291f45d3f54dec1e55a2b3252d51a84a7aae8fa495455250914315484a6ce6da47d3d53463cfcffbd8c15c51128712c5092a36a713b5de4a84986d7276c79f95d5ad3946e5e485fe30d5d2366ac2497cfe8f3527e9aa5e889352d53f4871a486da4d67b510c32daf230d653549aa8b9543925b8850ad4b930cb12a48da6853a4b2f3fd56304a92c59efd1fe8fa2e5150945497b188ad8d5e51509456de2929d93eb2c5497a4afdab897a3e7fa1ccb9354f63e9723f5725637916849358fb5c32e5f178191d4053b424548fa35ca76d98a37c9423cd729e4a97a8f359f892e1d972564d5015852b56e7e94d1c95d3d5730ea6a8eabc7c2854eabcbe375f)
(br 185
(br 175 (k 7 17 0x14729e65a5f635eca3a3e88a4a978d731651ad72fa2a128ad5c4ec98b2651a9c92a7653e8d0930e8e12ea32ec8fbb9aeaba5e196978bcfcab92ea79ae2a33d4fe2f030679b73f69d4f53a3e2bab5cbd3fabc6c679865ec4f3db1621cb15ec569aaabb0d16112a2acaa7a2dc358d9b0afcdc0d56354a51ec53a9eab51d7627ea7b3e3727) (k 8 19 0x5354753d174fd0914d97c6d1f4552128a634b198c9469e373b0d92d5b6305392095e29a94a76db2ad1730c5636c412bc6d97a8b917559862be0911e79455756f29a60cfd1bd993d4ed3f51f4aa92128aa7ea6a421b2a2c0cd2af2a6cfd526328aaca762766baa71f4fd1755d537b12165a7288d44979fe9f9ae56cb6cfd2131d63bb8bca133f5468f3509fac6a2cc5a15c4b127ea2a6a33c864a27e8bad6abab6724d443ac739455035165e276c740cbb8884faed3f3d88baac63af49f51903254bb2a4a127eb1206cf2ad824fd2f55e36c514758d3f98a7251d4f9a82eeaeb799f470bd56e8f3f53e4a4fc9fa065b63d635365e2076b66cbb8f92f33e36fd))
(br 190
(br 175 (k 8 19 0x12fb7d145968b6325e4ae13571638fa5697aaefd29e9ac549296a9aa564d53d8f92b5de9e2bb5721e5e2d65d9972f8bc0c4a52ba39358f8a755e5f1b0d792aa280a125855b302c6d2551101a4a9aa8e4c3655661a3ca8dfca4ac292af2adaba61c6e6a8b94d2931b55e5247cc9a36b7aaeb6d2492d75651827ed35511827e9b3354048dca68e18a3eb3a6bc95014d529a288f91f252c2a6aaed52aec19e8db29ea9a2f5b62d1b97c9ca6a568a996456369ea2ea2a5e5ed095c5810c536c8d4795a7eac4bca0436cab16962c12ab619292546e3a5e4b6a2b615466b3f) (k 7 15 0x28a81c944464b0945446e7f2108ad8c87979218893f4bd1146d44b69458891184a2a9e88758c2f6db4d9ca52284a33051b446f6272872728a946a2a7b635e6a2c51fe3193958d51425214feee4fd2f6b897d34874a58e575514fc63a3cd44951b9f9fe8facaaca9a4fcbb536428893f47cd731d479a8c0ab325a293f55d4d4851f9c8b9524b8ab2b1c94a7ad71110f395365efd))
(br 195
(br 175 (k 8 16 0x25f6f25f632568fa5f5725e4bec6bd88b8b297a635d1a397e4eaf452de5799312ea3abc249d94f97c544f64a97a56a79252d50953e770318292a3e4955d565314552908bcc5425ad1551dd9455d4c1125a3a8a98bf4a3c4726516fe08ba3afed52a6fd256bdc945462e5599f114799b62c50b6e5f272f6ad976558db2ae4a355258ba2a5d4a39b725456764ecc3958d53f5251b793939258e89dd64db97cfc9489da57472946f12ea3b0c495479da56db9fa9e24a8aa52db27e81b3c6cb0e4e2aab2a9f29455110cf5ed8f1dd0e4bced318f867a9d5721e5f1b) (k 8 17 0x4bcc136ccb272a2a431122a2c703515014565e60a22404caab24528a84a2a8727e8aa8b7958d21b6894a5698a1d635e481a7e80a4a84a2a49549456f2b1db7122633b45d59546f68d27e24b3f25e8fc5503c790e20725bc9798dac65dd092c4a2a2b8f28ea2a1c234bd5664a8ade563b694755c4be7e81adf8f2068da1c8dde76610f3954caccfc9fd1d3dd286da8e88a065b2068758d79a88cf46d1f53c6dab33fbdaa4b5ab2908b1184814864a22a4521d639789dcfd474be360876967290ab45d2348d8babd8887322d114bd6327e97c6cbb3d91146c90a2254942bd1218b8ce6baad460fa2cab4a12d440e3ecf15a9eac4ab60b1427e9edc4639166326290af448636cf5968e29284a8a9ea733f53d1bac91f53d2146c98aa6a3a9f2b88951525451455454eb5a9f1110f391596acf65efd))
(br 200
(br 175 (k 8 17 0x15d58c3f6c7095ec8fa4a95a5e51d2b4a49ec5e135725653e5e9ac5430d5d4257598a9a8aa2e63d2b36c6da5747929258e9174555d494db978bde04cba8ebdb2d659acfc9f90953c87bb85acbcff4feae4fdae495292b73f8bc0ca6ac28f9b24d4d94f582535594253d7e8d91dd1f92949365478887ed3d0945c3db36b79572544453db661a2e558ff2614b171fa3f9226caac95956cf30d1e53cc30ab81acb3d5446ca2347bf9494a5512b26da528b956c5cf4305b65da5747ab8cdb06b1aec8b14281aae94b26a9b6c4469e8bd6d8b97c9c5bd2ba3aae14d1a571566628a94d9aa52db23e6cb0c94d5c4d5296d98667d1e4e32ea751c508ee819b2a39872755e7e4ae9e5754f5ae5f1b) (br 126 (k 5 9 0x27edba9d1f21c2eeee9727e8fa5ed711b97a7e8fb1c5254f445254f65ea6acb57) (br 154 (k 5 9 0x14f4bc9794d2f783bbcfc97a9c9fe9cc746c60edeaeaa25367f47) (br 168 (k 4 6 0x14726294a2b2f304b590e7fa5339) (k 8 19 0x14d28509405214445667e84cc54716b9cb9231e98d36ea46eba24b3f5351b40511425154e6da2d68bd5cb5364a6a723e95b6dd28a6dac5d694a54479e2128ad5c60cfd1bd9aa497a8e22a81d5d6f4fd8d206b55498c888d99887733c8725ca7186d718717549fc9fa222ef3f55c9fc5d537b5245ae728aaead6aba535094e51b2369cc848da129ca8484a36b12729eb049cc474a2aea9a9f034552125f3f46f665354f3051b4454713f98ab28da2a88cbcaca9b39b69494a53d4e4a33051146ef6c5)))))
(br 205
(k 8 18 0x8bc0c69c893dafe97c9c51e4ecba768fa5f1b22a1097ea4bbb0f661a9fa71b655e4d7f24a53a2ea7cbe4e58d4623f255ad0945e0613131692a2c9d1f4bd4f8d88bc0c929fa275a58891753e5f2723e97a9f1be69e440d1546c1846f1f512bd9572792925b5867ab2a3aa327848bcc9d7ba78939ff3124e929f54e2226cc9d038b88aa8e8da4f251564f99e8fa770924e7fa9d17d2a3419f1b939fe49d9751cd7aead62fe9791f2746e9e0db2ae4e8fbf429a98b6e4e9d93e67c6ca332e1214d88c9d038ba8458d0946f2e2528fc6e8ebba0602e95f31495fa2e525285aa56aa24a582db11f6da8ecf07f25e36c39392740e2eb529e25ebb1fc9728ede25ea7a8f6f63863b4e6bcbd1f53d17b195d037ae8ceb5cbc95a76b542497a9c8fac697c5e0628a80a229da42949527ed1d2f47ca3b1e3755)
(br 210
(br 170 (k 8 17 0x186176cb28c8da4abc987a75397757d53db8db30c67986a72ee31edd2f3f27eb5a771f10358caecfda322a9fc956bbb8aeddd1b43cbcb5abe8889cd749ca376b1fb2597892bf55f5443ea7ac54ecc37f9154e492cbd4d9fd5c2f26511ac52e49515e612727d928de2075d5e51624b39b58bbcfd5b4ae1261b5c8f93b534bd1b7539f89ca0294a6ab529d6b4965ec716b33e42a8a1236cbd30c931969da5c95ab6a3242bb9f89d97b3f638629712f5fb254f5014452954461ad6a8c86ae1632540497c45294844bede5e67eaecd6374713d9fa1290a722e6a21ae7f90ea1304b16290358d4742452cfd5317) (br 90 (k 7 11 0x4fd774bcff12f98a028f9fe94d5c187319faaea893f5461218ab1305018dd1c4d5256d93e1f4a117c91678fd979fea72362c5fa6a95a2ba3f6f33116260c946ac25296d8a12f50367a5f2727e84a0717) (br 80 (k 6 12 0x11d11d4be7e4feae4bccf938cf8da2aa719f476ba8b2ae8ddac51855c9d1f4fd4d7e92b4d53b889970921288a3b17) (br 70 (k 6 15 0x26aa397144561d18731a4af3fc5220757244a30d94754d354fcfa5ec9f32ca6244a337c94237a792af66593ebca2c818a58ddac94a6a244a3a3aa29d8fd9fc2449ccf989fe47535544faa727f17) (br 40 (k 6 14 0x30aadc9484925574c34263e62d24a4db460aa33d0b19397651aa2849574ed2f8da7f312626bc0492acaaea2a8ea524254798a5e29ea64550149e7a4267651d5924a8ab6e7e5756b4266a79) (br 30 (k 6 14 0x11f365524497230883315451140455b04369b2b118a5491132cfe45d1d5acda2f4c329cab2c5b246d15519574fc8498692dbcb8e8c98a2258a7dfa79) (k 8 16 0x2373114647cc58189fcf93b4f70a8ec949e93e46e629aa8ecaa2c49e624c64aa724e98a529aa7e9da7b0909abf4ad3564e4ee3625e7ec32128ddac93ac684aa69fc5c446ae8aaa222e95d8d6f8486ba5e8fc946f1f50945e0616284d64519774736d359f94755d1f4be362128b986ad2f46c8daab922b11b28897a3ea9cab93994426929292a9ea022c9354f63e236ad2c4a52a4928822cbf6622c4c1628162913fe4ab5a2e61a3c9aa9ab6aa29e91280b5c424c3a4af2b6a7b1f0b12e64ea8a1255d3b4be364ee7f312127f986c5328541b2a93549dae662c0aa288a0233cd52ad8246d1155cd95894957455e3e455294f5af616046c9fab122ec124b110fd5894b31404f229)))))))
(br 215
(br 170 (k 8 16 0x1114e463e76afcfc5acce43cbc47d3b2773f4bd57928b14d48b1beba4fccf84986d70592c6ae9a93b4bc25cbb4698630cbd549fba79f99e7fb6ea726a9ea72afab695a762569dc0e9e356b1b6f03978b5a4a58cbd4f47eaf770b1ce5454551b97897d34632f67e4fd2fa9b1c6d9965d9095dca32ecb147d2fab95d2ed6f6385eae298a432524aa8a029ed74a6a770930e7e27694de4b7aea94d35218dd1c2ae4bc0cbb628c523b3e55d9fd98c5638a556451982c573db39f93f18e9fa065db16f655d034febe2353f5e521a89394853f18ac73189ca1258cfc8fc0d5317) (k 8 16 0xa2a529ac94444cba2a3a9a93b4febab2cc44bee2948b298cf50114d566dabc9814a4bf947a2a53711463f9fa9ade559928b8a6aacc959d26aacdb55a2f2caa9caea2c7eaeaa2c94aba376b23e9fa770924f179891714598a9e028d22a8ea2e8495a3824ecd51d5c977058cfd273fef2caa9c516ba8b2376b24e55d65a3a8a9fa770924e9fc5e622ae97d7481dad4f45c685fb099e8b5a9e9ea9c93a7e81c5e02a127e4fd1ba386ebb92547eae978fd1165295ed52b446cfd98aa294b6c81b3c98a4b2f9389799e4f9ff3111b4bcfd9892a213312464a609727d0fd98a02a15392740e2eb5))
(br 220
(br 170 (k 8 14 0x46935549fb3f4bc8fa7619d6f0fdaea1c92aee5e1fb8f2a293294db1b6671b64994a979fddcafa2231f5d1fb25139b1dae5e2638f5e4549faafd34aecbe7e3f57b57d5125e9eb153b30dff5725e4d497a2eba3791f4ecb6a727ed5d2f26b3f9293f84986d723e3f5511fab529d352c76b4965e5e5494c509544fd4d67ec725e6588fa5efd5448fc2521ab9573f54649521425764845dbf49aa5f6f639455756f47cc72d72f8d9351359298684e3c92a6a7e97a9ede492d35219fd1c88a120fea3a1d7948563a895758d0325f3f18ebe40c2b8c64f956cb2c6cf30d52186972b69db1cbb15d25ed6c79ff6327288a5e60c0d8b17) (br 90 (k 7 13 0x4fccf3fd352ae13ea32ee7e8d82e2bc4f4709ab3ca527cdb30e7e4ee3e40d63515fe97135495b64f91b6796b979fea71fa6a95a135494f6fd2628f942d52a2ad252c16d94767a5f272064767ea8a1317) (br 80 (k 6 11 0x13b5ec9aa8e9ea2c9e86a94660cfd27bc9fea728a8d94f6b14636c9f2ad4d605fa4d52b4ed45889970912798a06848adb2e97d150388a3b17) (br 50 (k 6 12 0x94a6a3ea3e44c94c528a8ea6a4febb311629898b492633d4044fd355164a2f4b1988c1a4909628a7808a745c9f2c52e8d) (k 8 16 0x6253b9898b0922d01162c49479d93f2529c47f12d193f1715a4a98a5ec8932c9f9285d32c9f458cb27e2e15a2ccc54e010b127e4a27c3db6e124594e8ba5c574c329d09256924ec38a92b08c13e92ad70fa5ef04388fb9d92892ad76135c81244b19e875196a50a593a3651af44122e616bada86a9e9649392f9f93d575fa8dab42f4a5939f66215731104616044bac4813058a263175ae027911f6764a29d25a48812c67a8089f3f4a5146bd2c6624c5812c4c1628a70ad3561253a4a1d2ba2dabccc47d53862b6cab33e136f24a53a133b1152f5467ea7d1a3d18116345292fd4564a1847d22eba4fe2e162c584858cc54e33b251825692b491633d0fd569275e9633123630b025890260b1456c04f251)))))
(br 170
(br 126
(k 7 13 0x13f47cbb23e2ee5e9f93f2ed2b84986d753c8713fbba5c9fa567f8b1ddd3f46e5ea723ea791f495fe40cbb46d4d97a7f571264393e534876db1c4952b4b86dabccbb79462ae87535765c487534bd638b7cd52f4ae365758f17b7917b215367f47)
(br 98
(k 8 19 0x13f454a2a2b2f1814c4a12c4aba1d4d4855b3909797aabcfd392b64e50ea6a3db5988c216c61114875e7424fd45b89094e4ad58959535b351d3590c944868e1f58f1b139486ae31d5740d1e8da5e2ed0346c7e25f5751d1731ca62a49254539514ba10e90ab48d5e49cd34cf111761b7579ca5e2ee22243474fd2f8d9ec3c91a378f63388d4ba8e8d9175e9092ba9cc5d562253ea308716549569764a9525093f40d1b679495e4b522d1758956c1)
(br 154 (k 6 12 0xc6ad982679573f4bcff10358d514863e58dfe545639793b30c67986970cb92a4297946a79fddc0f64794725424c39fa5ed7051cee7e46e5ec71614bd4d4267ea8a424fd215763747) (br 84 (br 168 (k 4 6 0x2b4bd574889828725ea7a3e8bd8d79) (k 8 19 0x2b4fe4969abc9833f22c67a8c6195643abca6a7a56aec55f1e43af25669b031966095b632baa6c6cab976b193b818b8c950124a97cc67e31b254a52f21d63a29258a894d1d574bd1f8dd7c8aa369c91747d2fc79454253946d4db58d730d4a4e56f46d4d88f3c4aa025086196c4521d635688aa138d3e93f45539a686ba3f0346caf5e87d28c244a184ab4c14e67bc111f15b09aba8a8a947b78a39b725534c19f9478decc23731889822c6bca364a8aa723048aa34b5a6881a36cb2367b28d7a5651b445394251556db41b6a729452d5e7e43a3e6b8bd2c4cf30e2f7b)) (br 168 (k 5 10 0x61ab55d2f456996608a287182659b7635e5212f2909824565e88a345e884a350e90af263) (br 49 (k 4 8 0x1032bca6cfcab98e8a8c1366069f915a6a428d) (br 189 (k 5 7 0x27e61c5ccf1319fa2e8f8a9a2f3f22b3b516da8d) (br 196 (k 5 9 0x13f29d451aa61c5c97a3f5746c5160663929aba1251d57262c78d8b0c95314067e4262a8d) (k 7 19 0x7733c8725c9fb6ea7a9c61b5c4fdaa61c5c5e58d225315667eb1a06a695da4931a2a0246cab98eb7a3745889318492f4962a2af3f3fd174454590897ac745277031615c64a98a033f27697c5447e8f1baf96f40d3f4545d92e63945818c78da2a8727e8ad3494a8ab7de4a2a228dc87668d)))))))))
(br 90 (k 7 16 0x4fca30db30d779f93b8f9457fa5c92a5e94a3e7fd5c19e3b93ea39f8519873f55d1f8d88b0b851cfcaf13895c6c4ec914ad9e5293e6d9873f2771f3fd2f4707ecc5354ad256d8b1cc4a19793e0fa9717aa32859e7fa9c135494f6fd10248942d525292ab492a8a94b05b61b695c0ca12f51f6783dc6c98a4a9abf447a3ed52b587271276a98a6199717) (k 8 18 0x125584ad4049fa4e33ccb92945ca91bb5a2e8496b45d1f3112528f6d0744119458a6b019891c1ff5d6548f42465c5e622bacaa2e84cc48f8b06598931585124ade42777b22ba727e4ab5af24fe128bb5c4492522d179884ee4aa7a128ba1d4d5692f4ed2b1f252a89454251146e62c2af2c50cf364d52b51d2f6626292a7d15798865a3688b6c872ac9f24f4733d2f3fd4e09ec9d1f6d93e49d564f65f5d4594746c45d5ca7b597b2f636cabbf91e97c9c93c6e9e0e2b0a9a56c6c9aa8b110b16d94a5593e8fbf4a323ecb84893cc509062c9e8a97a07114762ea1))))))))))))
(br 99 (br 75 (k 5 10 0x135495fa544da46a644d9fa46b0450a3c4c93b51d296db2c4eca147d9e2e4914c93ead) (br 65 (k 5 10 0x9b1b69da2e7305b9da2e2f66280a522529da9c4f9ad741f58a22d655455b7e91727d3739186bb) (k 8 19 0x6d9869b234c51324952165c2c9dbf4bb216514ac9b67313f0254cc333d0bb78c54058b28557ae82c50197aa69da3f0b48449d8c449874d9c97b58c6daf6858cb5fd376f13626ede61316abd744d91e61a8b39199761164f9369914e4db051b41ccb1266193e4d8ccbb05dcc42e5e8b8979cd9326aa8ccc8b99683dec979964dd8d1b2eee79b30eb1822af2b1a17732664f26b9bae885a42b1a9a479c9761f121405314d441d266d9ccab93f0223efd5451725f0b0ad858c37ee1c57b14859869b25e6d91f6789b8bebe724e5454044994a6dcc4a8ca4ada5e33a03352728093b45e6294a6bc326a94a5ea3a2fafae832c9bb1ce49ad746d9879323f7b46f365d96ca699e8ba7664ca8ce46194abb068cb2b44bc53514e62f8d29915b87132568d226597af3288f32cad538ad22ecb2787d1848d48861bf57a6f))) (br 131 (k 8 19 0xa898ad0b221f5426096d5894ab0cbd1b302589812947d50aa2604c15455b3526b491339aa370151454561536668dc244257936467ac7022c72219f812c52216d3f66b7952539608609b27d51509b0c946d8af679b2405aa23699acad5314d91fe53b6c9995e4cd878db3cbd2d96f14e4f95f3f55c45e8f452cab5ccc6c9b66291e679171e33d5f59467c5ec6266b1a36cf2ecbd32cabb6cd5a6cc44d5476787ed4d3556d1755d3f4ce721ea362d69aa8eaf4cd1b3094d60d1733c8361ce615755b2c55b6cd922ec14b8db2ad7721) (br 139 (k 7 15 0x2c49923c92bfc142a6a7ebe26eda3191a54a1626d5f7fb54c113e3052ec3152498c652a16558c31bc932a49b28c8d2aca52ed034bb2c5588fce5215143994e7fcfc55dbd4626292cfd2e16d732ad513166612f488d23eadaa90c13e94284b1606cf) (br 143 (k 6 9 0x1869f33cb1abd870af27e7e8dd1c1b6af2ecee5cc7720d3f5715751d5e2bd33678c533d0b4f99c7f99654d3b2fa9acfc81ad7670cb9fd1d9e33cb92ec4cb0d3e97) (k 8 17 0x9f19d4d1fa80a529cd5c6d8d52e4bd85a9c94d1c9f9465d8af22cbb1567f27eae55eee25eaea6611edeab86e81abcbb28c8588e9fa38c13542bd826a93edb30cee3042c52192a9a4c5257eb14c33652e2b42be7eb19164e5464e6665db54db53bfc61e3681ade28ebe7f857d7c7eaf6afaa23995285e1cab9f854aa294ad6a9a17875bc5195f5f3ff6e0ab5cc7333cfc42d4d4867ea358c97ccc7ea5303b3832d0b9fa562f8fd2a60657d351232f8da9eee14d42d219fac699a076715fa746c9595657c5b1be3681ddcbbbfcee0e73f2bc4843b94fa924292a56538f5759fddc9896590a53871355350b4867f6727698a52bb973d3bfd2e4c51b405294d497a5699a064d6365b0db40d1b4acb62f0bd0f64a80a529ade498aeb4d2a29ab03211964f9b65793f5bd2b518c5262fd81e3caea068dd6e8ecf)))))))))
  · exact (br 151
(br 79
(br 107 (k 4 6 0x2fcb7b1c3994227cfc55ccc9d956df) (br 106 (k 5 8 0x4851b47c50e06aba374f4cc528a132d925ba5a4b4cb37d142a4a51d45a8f9933b) (k 7 19 0x2ac8725244aa4911052d4a1c091bae93b374b5286de27647237376fa2ac723ebb254558b5464fb24d460976b174814ca365bb149da6ea1a621254628c422e9158590b92851d845d496322558a4ed2553c6ec64c53386b20c8b2ec3ee3a98a76a33890b8d8ab42e0e083aca9f0b56d1b3ed6ec90c7465468d96e549babf0a92ed422ecb7828a9464b75f88aa8cdf18a8ca2c37aed92232a32a556cb)))
(br 91 (k 8 19 0xa1d8cd725aa29ae93c2c34e5a62e069094393bec324dd98a6e80c6cabb028fcac4b58147ec699a064b57340d4535d278588fc2d4362d333591517a8194331406362f51f95ab67333ec5b022571db193f486624fd336b9034b64e405190ab56d2b46ec650f1643c74a8a069090ec5cc49f94699b5c8ca6280c9c624c4a6a2a4154d98d8c638da33c7463a3b8b24251a66d71be6994249a5a8198f2702887655815b463e2c4a53f8ed8c489469098f3114699b5d270d81ec4b08c6bb5ab68da17632368e92198a1c1acb16f98f8b1be33a7e22b6b3ed0b69a66d7238d718f5b2066ba4f0b2666b46cc0aa28fcace791256303215155d8d91b9691b486e622aa2b4d2d5cec6152aeb4eae2acfb42cd346cada36671ce4e8f95b63d3c429332a4e60de4c9cc42a8a39a1da61cd8e31e9ecb) (br 99 (k 8 15 0x1770528c8723e6597443946408875088b4754f659bc2757e34cdd2fd1f0d646596a1438a15386b1a6874581d49d37b4d1f2fd46a51466e91bc58c18e84f28e0e10ed31a705464b53751b4ca4c5ac44a9f3b14256b2d1b378a32b49929cba276a0a36d35552d2ba93b27191a68cc14dd2fd2626238b4c5195abf262dd0414ca854abd08b1ec93c2d3b46da646cd35f90b2ee0ab10d342d46465274ed0b21dbe8da0ec9) (br 107 (k 7 14 0x19cdf08124ca55597f270d39da5a8fccc938a324527485429988ca949396a3e34cdf4cd7b912760ab3794adf4cd7a4656d2c65a8fa24a28a319e7e5fa4e6f976999748fa5a34ca32fd266a890a64bf29d335e9cc699414b64f4f) (br 131 (k 5 10 0x5a53b515765199703177631a6b1a8b33055c0c7dcb5a61767142d924ecbd6a982a7) (br 98 (k 0 0 0x0) (br 111 (k 8 14 0x4ec4ed2b22cde4acae43b2442d92bd0a3284de28c9d2e92b46ca949d43529276a8a528c576489158afc3d9061133b21d0b4ad462d6bf45b4c4c46b3b8d39d8b1264b550850cf5259694320ca94c63ebb14654942262a1b4d374b4a12d54a10244a8c8ca1cbf22c43a4495216a12d59228c7b1dc8722d32cb10b2c93b49eba6089bac72d4650120690cc481a5b1d1429683727c88465225499252af4649626ec0d2d0d35ea5a40521104a33fa15121338ca178b1464c97cbf23287659032eecb19d6aab) (k 8 15 0x2c51b4cc1f8de991264ca8c294ab1bd0a1bca350b54bd3044c50a4c9a6dd09351b240a3649ab513887b28cb16986a956bb576321466ea94ab548d53064ebf1371bcab6a8a36493f50c5d8e645c64a949d7e770632946f6a93224282b54992b5565e8f62ad8226254af5ba1dd032f4ab6485d97a2f51f378c629556d5146488de9392655a36c93757e7f0a14c956518851dc52a85aa5e9ba6087728d9234ca9564464d31fd4a4592a4894255b541fd271cd764e91654ab4c15f8d34659687))))))))
(br 130
(br 101 (k 8 15 0x25d3304f5bd1b28685d5c4dc84b54bd3c15298a33572ed2e99c7c28d2e5a976999bc37a66771312f5a68c9362668ed7d324997142d198f89ba7b1c23690a5c4b9ccadad691b1c548fe9e14256932c725cde26f038fadc26d1945a0626e8dc2d43465034b90341d4d1431b25d521c51942d3b21d460de9b25d192a5769f2d6156a322c9b9570346d525d8c66384c4e24c6c2a5534d56991d4863211d1b90290a5c24aa56ebf) (br 131 (k 8 19 0x11b1235bab6282a2addf629eb75b63645a760b7509f698a3e61142349267316e8516e974d8934ec9dcfc9dccd218c85dd4242cdd2d4f49fced1f85b1c8c93e58aec9518e4f52d9f976ab9374c52d536425653b9993b4fd214b636c9098a773f22c9dc6d3353890cc5455d842a3e974c5335bb545cc9fd5e6291a360e627ea6d952e932f6422f47f55d7f998b11c5215047d09b2ae9e5967e26cbbafcc58514748e636d29eaf8ff6728e99a173d96b4c42d8e1472d699762ee423ed5b2ed3b2ae7ed7) (br 141 (k 8 17 0x63d7daf59cc31428194d506bf792f235820e9eb72fcd550e5c5bb7481abf550a12f53b638b76a9876d20613ec7324d5508d63028aaf5654ed03aaace9b1615c579a2a9aac8c3a0a5b0b1baa91416dd15476769f9932ee424564617d3f27e674327eada8631cd528290a2abd215039b8bd8e9454564629a83104a7adb1d4de5afb0d330ca135485b29154757a1525dd16ae5b5412c5916165b2b0d531e8230ca0926c7a69434dd339093b24cc72868b01) (br 106 (br 166 (k 4 6 0x5d9a6999348fab412a3d2b6f32d) (br 161 (k 6 11 0x22cbd34d03155ab8a39f9a65da06571039e95a9097a4128a8aa128fa075f141484fa5697a9921333) (k 8 19 0xbf2329f206b725c85ab4819033193d9f9c41bd465d9562bf452bb0926d4f5b87f5dc9b4ed4f5390b6b896e05a52ed5d40d7f6b1034ccc65db021a681d3caec7cbfb5f14485339893d4ad2d63459a290b9da122766bcfd5f47cb1aee6ba76bfb5eec40d33319319f9195db022db315c5195a54527698cf55db5ec45b94f6997d4f632858b7cc53b53d1f29ea7232bf35ed7a728aaea5a5a67a28c9b14598ae250a42970e6bb9369da9ea72325bafc5ba16d7b5e744fd214ce626352b1668a8496da78a29cc5f92f77137a2d8d092074f1165da06d7b5e4cb8b022f2a2cb56d1f4ad181b5af6624c55d2fb3d2f32d5091580e24b1936a7a12556762edae2833b2574547d092074fabdfc98b02574bda2ad2303375a6065053184a2a2b64361))) (k 8 19 0x474994cd5f47cbd2669da7c34e3aafafc4c942559a6d71432a57e2fc6722cbb6198e2074342daead08357d33d88c734d3225d3340d5a25ac33244b557adac685b1caa9328ea8c90a5ad332e286aa8fccc85cfe9a58d0b56d33081a0d5f98a7a57e5a99d5f3a21c8fa576318e99b0cb6d3c4b5a651a669fd372640c2c68a9ea0c7dd7c994cc5e65a8aa7a4ad3d47d5599a7f4dc49334ac7724c6bc7c859a699cb496a3e9192d28e5699d5d03bf896a7ac74cd3f27edd2fcd726696b4c2fd1f4fec662c9934cc7a7d5ed6242c74fc95b4c989454565690d5d03b088f92e20a06abb162ae66c92fc4cd0aab8ee4752681b4c2ae7e2f5736993181b5c47d2e99b0e86b7)))))
(br 95
(br 142
(k 8 18 0x11931cd312b699734b64e2ae7e81adc162b8a42989866eade9a206b7b09272992d4ed032e85a5454856ed314a48b74c9388d351c6c5889d11f4bac4a1a94589314f54352e7495dfc4ec6ce223f9154531204519124e9c71214652af50347ec2162bd4b51fa6b7c968714854554686093989436b2baa2d0d618c8a10e24551bb0a95a62429740c81a456ecb13db493a44922408b75893f98c94b0a325b92692956c1)
(br 175
(br 101 (k 6 12 0xbb31c2ca865368ab69611bcc7989234f52b8497c5586f5189740cbf770c650d1b5297a12e5718d9207e975b9cc295a60da975ba1c21af6458e696a7e2de36c309767e3650ca98198f4f) (k 8 18 0x2e3555b4a0aaf3d4646f9465b98248d2b92a9a4c6364f52b27a592573127a4ed0eae4c459374b1246b5a5757c091b56cabb989bc6d4d28695b069ed5eca772628ca569ea865352527a184754f5ba2c98f31092cc95271262208c3710ad6f9aaa6d44a6d0463b065a6907b07f3d976b0a94ab6f91b15695a4e98a5b4d2ae1ce37615b895a5ab72ad4625c8b21cc72ad8224ea2a368a9f54d1342af472d6aa8449da6294b12849127452a0c509225893a8b2adbe22a55a7edfa189f13a58956df9289fa027f50c52c9c6faa55a0fb69a1ca706f50a4a569569127c494918d8a69d5b83f916a106f9fd2748916ab29c9f6a88d9bf632a51518e735dcff51af449d25cd92dc58a3bdad628cdfad92d49d764dd2550c9f8d894aa2a7a7f277dc0cab98eb1b06968fb81acf1f))
(br 65 (br 147 (k 5 9 0x13f98a571b16f4d16e5dc9463ab4c114a4fca55e8eedf) (k 8 19 0x55a8cad3049310328c55d2eaea0639ac2a52ed9625d032edaa09796a82a5275be26e9eac2a5609c4569824996b2633f2ec4b6d6b0a94c1389541a47f1ddaa639be609966309f1ec81659be6b8df25d1b3fd8620640a46cb5584946d4a23e6ba9582a91be2569fb7f1eb98b19fea3ab87e164d73b92b8f83da568d9a52e0a78ff1b6e992973052606d1b47cd78189185695886e18e610e369708639c0d96b714e2547740c4ab2d6e25c951fd264e9152444396e7faa49d24d7a55d1b37498a379d584d52044152962d312e81835d464892e4e9c58917b616f93147cb5aaf6d4f47d584bd6a93b1ab55584ceb126a98eb0cc4b0a4695a771f6598225a3ea535527696b5e4b19)) (br 54 (br 197 (k 7 15 0x23e8197aad1751b1ecd532cc1121a093f919ba711414b5236f9234b5aa1ed3b48c333249d9be3660c9c2571b49ce66f86932ca140d2e206972aca129c951dcfe46cfb4e982b7081942df5886f9c5615291b0d6258c72b236fb5b8b70e2b0a95966ab4c2f4ab6f8b71ee8614a712765d585965b45594a4acb4bd6a98319) (br 208 (k 7 15 0x38a95252065eb542850398a1290a4ab10915e8d24b92b3ee3e305421ccab3ee0625d0334d96b713b2f4a132d674f4c1a2860d16d2514d5306c62f49d6453d9f8d530643190e237f122f53b40ec245636928bd6a9832707162561659465696d515156a98351) (k 8 15 0x2f44b4a346ce22e8956aa9440cbd285beb10a132e36d2869284cb7247fe952e1a74f35cff8a92d1424893a8da7f3114345425be1cd0935cff81adcb08a140e624b509456568085d5854d40cc19e8d792c9c21cb72adbe5b52d2f5aa27ab0cc4b0d1596609556752735d3d92c6425d1f40d6e4c5614dd2b14ad3206b74659660d446b9be8d863a36730b7a2a3696a42df29e7fc545594e4e94b275e8ad15b2d304d253d272aa8ccc52d4dc96a629fa6f832528aa5b911be6096f3d818d517695d0c519f69fa06b74663e0c740e5a711465eb4c46d2e8189769adca18b528ca598c65962dc9d5f4318e63d9ae25c8b6f99651a367130543b7))) (br 43 (k 8 17 0x2b4dd24a6aa7e8183da5dbe489825d9467111f40ca16f8bd518bb6aa4a24ca147d827f1766fa4a608bd658488febd51c641427b1acbb25a3d942ab6f94625d031cca32ed9660aa46a94628d7a58926d3152698254936112b9d0d471312389a68c975be1be5d2f5462a4cb568bb17a7f17ad32069e97b196a8a9465823ecd734d1592e84176559fc636f996a68bb1865e956df28cad13e6195725534c15483e9bb4530c6f9466acc46ecee3214e9db54b09466aa94932c5a7cd0bd2adbe2ed962ad8222a90a07412429da57551be3db742adbe9fc8e8631cbb1925e956df12e5a976d512d52956c18c895a94bd12e53b544b96a54b2da78b) (k 8 16 0x14142445a4a6a91249569325c528522bd0fe5496b586a2ad23292a3edd252aaa0240c5bb2d5a31d29515215e94d0ff29424ba485ba4ad1f968bd32cc1354515576a9832d3763249c5eb4c30c3daf44aa94fe274a9458b130d2e55b7c69a32968d281a3e34d7ad513e4652e5a9a627d5255b2c49a062f5033f8bd40c8e2a8a53fc7fd057d48ce214abd40c939383494ec31ec9727d52ad0fe4993e2547d4e81f47b3fa4c4fcff1f32d2e5154f4f465ab465b545e8ee8f9974d48adc529565490324d6ec11581a55b414a5450b72c652a2975192da8fa332d2365bb74698ad45af4535ba2744eaf4c92c4a525cab6f92d5b54d2f5aa34ca92ad962c7415f43f8ab5548c5ea0649c9c4b5864faa55a27f4d29ac1acebfac3414f44b93b5713a5292a9ed156e4f4ad608ac2b8b))))))
(br 144
(br 143
(k 7 13 0x13d554a1db4356c6a1a7650d42354df2f6975453b41cdc2c7515b52e41ccb5ba6685cb44f69a16f4db0943929434566e37cb717b253568209c6f9045db0eaa2dd6d42e5ac91964f9469987f31576838993258e315fe4c5beb512d2f58d31ab8cf56d555619890b50dae2caa1aa73d5b49d9dc6456a0e6f884a9f0b5bb7442e4a53d31839825053728d6efb)
(br 101
(k 8 14 0x46d3319313d1b4bade132975daaf4f12e8a90ab7aae99adc8daae1464997a6f2d6de1fb1c2369712e39adc4b9165a8e65ba2ad331e9e5f2366984ca0446532933547b0996986bbdb2651aac3797b34d1b2f846398434dadc2365d2f8ee9b85e4a89ec34b8a314635a4c2f87e4dadd8f3f13b6350964c91a5b1b55d2e99897465154cd16285234b51920d8e518a148c91a5a8ca5d769f0b521ca0aac9f2848eb252d4d8a138864a83454ed09858a689292aac712029e85a2e8fa5367650d378ea6439af5a6202a1554a2d0d5910ab0cc632df)
(br 94
(k 8 16 0x5d1a655c944eadc22df6555a622d4299354302c9b1cc32acb735e7e46c8b286a8b1e9e22dfe85266324dd30cd327c6068692b1cd79f864a46698d651cfcfe374d330cc735f1e29c8b35cc716e6ab4e9e7318e5b9ae8d98646c7335cd55093346c8b142a31363aa159241d1b2ddba28d576f1f6558d71323eadcd5698abadc69b554264c542826ea32915596216edd18f192ac44b24914f89e9ab1950cd3122b7122ab508d34c822ed6ad95685ddc873fd3b51b7c24b4f50cd53fcdfc094d2b4d537e7e3549a374fb4065327)
(br 150
(k 8 16 0xc258a8507494c9374fb0a7284ab27daa609ba61850b54dd23a99b0cc15b9af7b24a56db42ecc74ce0e354b7aba9a2d6abcc5552b7074ddbf5110746c83d34498ef25142d54b907354b7398a6ac4ab262d54951b5d85194224ac48dadcab262d52634d495bed315754cb1d1c2b781c5b2e369073b929454956d35e0e2ae4fa4b454ee7b0b13e9f9ab305912660ae776b64dbe4fd5b8389fa14b2b1cddab8acb32b6aaab8a258d4f64b19)
(br 157
(k 7 14 0x1929d10add354a19a6b698a376321a64baac9f31ca714e8524c176b0c32aca735cfe46cc735cd3a78ad24d3e7f8c335cd32ae48f5a34ed6c09a44d8fc649ba856f98c4f8a6a3bad5aca6e05be30cd7569821beb7a4e69a673d2b5aa4d069a4e628ef415a64a91a029889d374c1356328ecfc4f6466e86fd0d4f46c64c968208a63cf49d37632bb)
(br 80
(br 192 (k 5 10 0x16d3757d1f698aaa6e90750d55a0a4f4d29a5357d6ea1437d1bb698e5569a62a64d5) (br 171 (k 5 13 0x405274545da4eb2af6a7a82215928ccf44ca7b6d2827d89a93d343890add1fe9d) (k 8 18 0x6c4855867a4e8fb8ea9b0717669c6c4f5321a66d3890a2698e3ea9adf23a55b0451527bea36a6b54aa8b741ca31badf25d15a69154f45ba0e8a9474d3891d3753d5350a4f47d31cc5475324f51d609552d73d13426d35ab732d6c2b5aa0afa25cdfa6ada27e3a3562a27a5d93a8ec1c5867ab6b7cb6c6c58d27bea36d5536cbc7282594d55167a594699927da82a2d34da1fe93a8b3dbe9451ab3d3e8c94e8d33263a6eee46fa36838df536ca534a6d950a1b51d1f5325351d608a2df54d6aeac93a7ea697f37ca7dad4d9e9695b54d8a97d5b47d376aa5544660eb08e26087fdf5ab3d134132d39e98a609b51b1336d155699f74d11b9b9f71d276cb9d0a7d35154744760ea6a366fd94d59f8ab46cc13549a585435b420d34ddaa8992ad778f)))
(br 73 (br 178 (k 5 8 0x186379aefb2d46baac8396e2752e93a2ad313f19) (br 192 (k 5 10 0x252b5141a6afa5f68a8aa745ce9a348eb6d20e429345befab69f4102c52c49d5b9315550add) (br 199 (k 5 10 0x12f3f11b9fa52b5e4d1549c93a376f0979f8fe2fb4a48e2a93adf571f691ab6ff) (br 206 (k 6 11 0x30d2f3f0859f8df93193152c32722a93dfc91a8e93a7b6f12eb7a2a9f24eff13f53c61a7d2e4f5fed2ade93a2b57) (k 7 19 0x5399260986839275b98e6bcfc8ea2a27efc25d1549e7f9f11b9fdfc83b2642ede8aa4f4f12eb7a2a9f1a693bfc21cc317c9ea9b4f27cff4b93f5fcffd293db78c98a92993d5c2c661a5cc71cd1549cd79f8c9a5c7318e69c5527a78974553e48dffc7084a648346d074767ebf89ea9ad2cfd1549d7fab96f4553e20ed3304d730dffb90a77d8c9376e649ca3559a7ab))))) (k 7 15 0x91da48da9b5529a98bed192122aaa0b24d34667a49527515434f6da5a49ed069a34d3a37d1b2ddba55498a4ea1bed2327b1903da5c9d5b89d2ec8b24592559bedd42955505191fed348cdd232919f66ea147e46cd530464a468c9ba852687d4f49d27a4e964dd15564a464f63216e972b49d6ea14d357))))))))
(br 158
(br 81
(k 8 17 0xdf31c98ada8e9ae4c60647e76294b726cc7a293113737e7eb7ad31d4ed454b93f20f3337c648cd0498a7613e43926cb3049db552f2d1966b903424bb4a6822dd0b968c1354df35e32ab2660a7b5cce32262d51c4c141e5a304d5a09094c5556cd7735cab3fc7faaf2d9f9192acff2752d2c576a123232ce64d9fe9d91d46509514b14b531584420be62b2d0b1cd5b0a75ea5a65a6cff9f87f50c9b31450d05192332d5d884a625d12b615342c25d536128a8b4bd4b4d5aa86faaea1ae271104b1071a8ae258a1410a49c24e220d84d552b245049396ae62af6b66d094b49b0df3565a4d97496cad0bc892d1750b0d96b42c8e4cc4cdbea69aaa1dac998a184a5b9b2ef2b42eca27e4d9528aaf5574b4438fea127e93bd8df5bcff1be6aa967657c379564c4a12b8a13a85f35b7d0731c2fa0e6f8964dcfd96d3)
(br 88
(k 7 19 0xdd4ac3749748c2498f2d47d032f4a1c483698e8b1428712e5d93a3251757388a131c5f42b7c25cdd284c931dbf6108ea62b799aa284a4f4d1424ccb72f49d326d2aa9566e90191d0c26cbb2dda6558a88be63b7e6e91a644c533699ba284c59b9459184b9764998e5d216850bd31f12d89c65b0723eab957a28b4b4cc518a5db76069397147c429d434dae8f974bd96c945d9ae4b98ead)
(br 67
(br 146 (k 4 9 0x489832d4552711549e824091fb098280aed29) (br 131 (k 6 10 0x27cc92ae48d5742da68487f51557818d35748ca8250cc4ad32666a51be48d57698a14c51f35e0684eb4628d3464dd3271a326b22adaebb) (br 166 (k 5 8 0x699771555c699775113734cc9aa977332fa5dc9d29) (k 8 19 0x23e7f9744753c50a021b533ab8d72849f1766198e1893f571243897762294a1142a8a02454c7aba14429244c5014297726144712a37f40452aaaa1ce91f40d511564f98f315c5012aaa1c4b7c25d23374a16fa643753748d8e2ad866bab45594218b1947ca1abb048c9368590b2dc8fc646fa84ab16ec90ab6f96e6385ea7b4eaecb145b2af6c893e13196a82b9a5ca10cbc6a165eb4c1654a4faac8aa62c9abb54659829b9271ab375085e9428ab7c8ab54af9425f55951dbecb6982fb7cb735592142df2b54540dbb61))))
(br 53
(k 8 18 0x10117a498c72f5428f9334aeae31c39ccd57b58ff2575747d37b09575bcaaa8685cfc559a73349e9a5c52d5052792adc6283fa4e379feb769986495ae991ba379565d92e639aead17647c2fa769f4b897378ee1332785e2f8ded30d31b8da39a5d6e4b54146417d2e50b4d8ecb16e25c9b2ad920e6b72eeab22c9b699ae6592d4dd8e34cb0a9a411222498e570a2648eaa69b51d1a6659ae35d564552d6488b5edac9a23b4348d031926b956658ab2dd2e639376b1b9274ac559bb434dd2312f3b40c5b9926b99663dacc608a5e9259d16e6b98e619925ea144f97448d065ba3e9925aad2ae84d36aa34cab1366992d559973325a92c8d0342e7e37445b4c9b25cc79488334c4faad76df28aabade5d85bd14ff698df262a8a83574965a4ecdf3fcd78191934ca1938559865db7c55906529769f1a639a8a93adc55b5e66d5)
(br 39
(k 7 13 0x11934ca115a839ae5bd3c14a6d514914b9becb1034b93a2ad769f1a66b9cc85a4e47d8e818c75da6e27ca510b9fa06c9a4e971be326ad931cd3325aabd6c6fa4f3b4ac10c6d64d2ecb1aa6598abb64907176df126b76e830892a890b9fa127f0e280d145e96e65ccc65b1da65d)
(br 32
(k 7 13 0x40d4524e99c8c2caaa8f9af2d23e24f4359cc547d2f190b7294bda18bd2deaa264d52f4a52c9ae62b4c4b682b88c5b0b742f52252b248f98a6b89f1fe6b93e2f20f3713f0b534c9be8c51931f35c9f2f92d284d33262a2ad5a95)
(br 25 (k 7 15 0x35ccb34c55c86142dfbd8ce37cfe3992d6987d164c535e4e2ac9381eb42adbe3faae55d2e2ac936992d466076b15a4b6ca53d452b6fa35d4f3fd7d2b5aa55d09a6d5469a4f290fe4b93ebb0c724c9f30e5a1bf2d1773349e46514539af0331d3349c63a4e651be3225665adc9313653b544e936bd69898cb50316e4cccd27514bb6e89b11f4da444da545da7ca71be5ba75925d) (br 18 (k 7 16 0x26693c8c0d28fb1cbb16ecb24c1f51f639769f0cb37eae92b0c53e3ed54bcb4939be1f4c547d2e37c3fa024cace972387a25ca21326aa5ccb1927665a5a17cff498992a49b5e832d07969c54a25daad3143316e250d074952da0ac237e62dd1aa25c832ee3e184811f525274d25e85152e99a7cbb29596c91866a98a4cd2737c9d918c58c8a5355a627c65b7d56304d5275424959295) (br 11 (k 6 13 0x18655936df1a617d5661b5c1bcff699be3fadc5da7c6fa4e1fcc737d278c85bc2d2b4eccb31c639aa6fa6cbb0fea769896d0462dc4a198b614c4bb6e8851368fa44952743898ea529d925d) (br 46 (br 193 (k 7 12 0x49c85a76a2a4e47d311be989665a97098cb5274252f4107d555673151f4bcdca28df96a4f231416f8cbaba4e5d9612dd8ec9282b8ac298b74939ae29cc7314d72f8c735e9e354a7adcfe216bdadccb2ec9b6f8bb2ddfed3) (br 179 (k 5 9 0x1aa6f95761cb481a66938df1948c3fadea78992f485a4eb76f8bb7fb4c6fa9a83b7453afac9) (br 235 (k 7 13 0xe6639be93c653710349e328486d96a5c42451c88bd24ca514a498f6fa29e3296b4c4e94a539514acbb32da15c561be93f49cbe4ecbb63b24b8902b08ad98b7449e325d8a2a7e93c654118e838db2d4b8aba4f912be9bdf49fc64a8a4f4116e5297a499372d69896d057128656d845bcc5ba2632d1ff1f2f4539a73b32d93bb) (k 8 15 0x10326693c8c35492b0ccb1b493a765db1d2f2d1be4f90b26d3b30d274b92727693b269737c646590b32cff5b8ea3d8cb409265e89729daa0f63e984969c54ad324e18f1f2f53649d3334e7629e564b57627cb725d96c91274b682b89432b6c213edf534b798b74819454cd279180f6c7644fa2ca3e27c9398a5c929be5a29c9f31c3d93bab92253a5c63a4e4b52740d934b91c3d2fa2faee8f94431d2e6524e999be32196992047b24c38a94bd14a53d9649d4f35e16b7698b729c42ccb4acbba8b42b8ac37d25aaba7e9397c8fa765db1d925c48118aaad8456cc5bb9f)))) (k 7 16 0x1374b4425274ba46559a62b25aa2df45b9831524cad1259684fd5d7b25b6924a60d1430dbe32d6e4fccc619924f9fc929aa6093a91be94d5849914248b2d25142c18a8c32ac8fa9e91adcd727cbe3fc9f4989756e7ca0a0250982ab92332c9727e8a2dcd727e6647d235949f32c4b488c924e99a8b233feec49e469691f196321764fac37d45493508992dc93698812459383)))))))))))
(br 88
(br 200 (k 7 15 0x1bb4341d2b3ec5ea3e9fcdc8f8a12aa42af51f49d03cc85eab493d35894885cda67dc755d53555a8837c9f8daa34dc0cc4a6c04ae95d8e95b0917a5a4fb4de9a4cdba34cab3ecdd8e90947eab2924e4fa16a89570aaa6295d3e9ad33746eb0cd75b94628d333324cdb7a8b03311371f2daa8cddbe33aa699d1c589536f2d342cb494fc4b3a56db469b760e16d12ab76992756d8e61d3cdf27e372d) (br 172 (k 7 16 0x3f56e0ea788523665254dd2b66e2b657792f3b50dfc0d542f55b6d0d3969924b6aa6e85b93669cb4c9375554892d554c2052b4cad31e0ea69bf2d326a33131295aab451ba2f43759d70551bca632da68ce92a93cb4a15a58542ac31d4046485d0a36996e56a142e9ba932f65a5552d2f68a314dd1aecbb02df53e06604969ba64a44c75164f25) (k 8 16 0x5956d5546356955dbe27e3651c98d3d5b55d334ee0f2d15798aa293d3420e9bec4e2a694d53e6345404516aa9698a2edbb292aa5553798a4656a5309098b7d0746ccbad6b749d9246d866b98b1d1a67d95d5b4dd405294b5615b9325682b66280a3a94cfc64a7e361a71d0a19baae8fcb5016f9310593eea2b2ad22b6da605bb2d8395d1a661da4699f7550b716f3f57d4f698d36fcb4819765e98add131aeaaab0a8ab4ada4c63a6e9711bb3196b264b83212b6aaaa891b8e8d726ea7c0d279291b37c8d8f46993e61a54a7c0e5a24a9ba868dcfd6f2369f53c50cd73ba065e942dfa286f96e83a9e569038dcc5010c5aa9bb291314dd1f6f8bd1be7fb4e0e214a337c9f30e372d16ea8a4e62c76cf9f)))
(br 81
(br 193
(k 8 17 0x27665cfc659310f4c531eda2e887454a556a3a47424d8f458c8ad576829723e23e9f494932dcc123ed54bcb4a8a56a29199892535561a095740c546632d47ebe4ac9da0f364b52b47c988b72c98a8fa0f0e4eee62f45d3028aaa32d2751d9b92d20caddac9697b552ec6646541112c6a2aa8a0f2d5b4b698a6d2a28a98b1d4bb24475195052dbd91d1316acb541466ca0e2c935cc1354e621cdf65a84205aa4c98a64926315fe83862cc5411048120664b55014f881404a132dbe53ad43545bb24d73f89db24d535cc74fa3e50dfefb14e8398e5b9ae354bd2dc5396e6bcfc2de7f7f5bcbe5dc96a764f14e6ba14b6a3a96a1297225152d4fe4ec529ed0b20283a1cb76f93b26292a0f2d4fc9dc25fed3)
(br 200
(k 7 12 0x4dd294b48e827d06d534e5a81a37311036fadeaf93ed708341e5a4b62aff2ba8e95b0926e839f6624ad2665dd355598a5655602a095d14abd2671d196c0aaf3f5b6323252b8a8c4b7cc153432e627da575746ca69831d0ca5692ab6c1e5b59)
(br 207 (k 8 18 0x4c5012628ea52c98b528686a6a373715598a3a8ab2431b3346d6f98a028aa527fb4c8aa76fb23a9d86fa0ebd4ed57a291f81c64a8942c08a3aa69daaa544a1606568fb7ed6659824a69a2d7314ed4526333ab89f3ed2b8d860a949de060f2d13f57e629daaa0c1aec64c9405375566695a3617ac495b315b52ba89375569a3068a0a1afa327dcc5374ae3a192b09834516b1b9293f4ce2a4652541c136312a475246f2c691246ecb310622b5237112b3eed6c084095b3152a32b6d44216f2b2a2aa13065b59) (br 214 (k 7 17 0x50cc45aca51d25258d574ed1d6f9574fadeafd14475beb7abe7fa3f03276a0a53150372ec75225154a4ca4752adab52ce91d4c70a55e324c55faacb450d0727efeafadf1b0c955662a6a8a306324ae3a23a5ed1464c6e4a8a84aef2a3b1ab2cc58126248a3351504a13048ca4aaa9046f94192982570851c8ea448fadab524c73a4aa3292c1c34e62a8a3260c765b59) (br 221 (k 7 14 0x9746d095b48dcc51d0ab2edbe3ee3f6323e4cf6627d1fb192c819beb18977716f4ba0e5b8a134ccb6f9318fa6cb793e8f8994cd1d6f91f8387f53cec418a16f956af93ed715741e5a8492d81bfc9696d465455351d454aba9b2d9f896adcc924c9f23a8a8fb3051996cfed64cc8092250af56d534ad14260a6698ae32daa8aaac331205012b4c152896a3a4eb24ab27d7759) (br 228 (br 172 (k 6 17 0x284c156cfb4ac60ae3555b4a6ada2e2df2dd0746d4d9696a508c5aacc54519d1f66262b0ab68c55d931529831d4048390ac49960bd428badfb589d4768660c6499a5b1522a9692d9898325) (br 141 (k 3 5 0x14e5b9fd6f1f69f) (k 7 19 0x2ed032624a5194c5016a87f5a501d39852556dd88c2adbb1388b534d324073a4cd374a46acc7264c712df2b4c104d9bcab6f90e4fb2c8e95d2b51d98a53430d358d295565a8a95584d344ed1f96a122ee6707))) (br 172 (k 8 15 0x40ca6ccd1529a83a672d26646e625148ccce5a4b5453066e2aea1a7c6bebc95dfca2aae81a2a96b7ca1a6eff1bdac98a9a8aa5a37cd72b48ca5ab724c5aa7cb0b26d621060a834546e4a8a9374ed5b3ed2b4641b9128ac965b8113b5b63232eb695b5d98a9a4dd4d3063a8a885cdc55ef2adcc56d4651596cfc92931244a15eadaa695a5359d494a1305334c57196d54175923253a5595abb0ceadb2d2d5555866280902568d71fd82a5) (k 8 18 0x94d34aa95541d1fcea3235507b6cb4a2a3e405febd192329514a58a304c58cadb1d1826bab45a92b283572c6bb9566ba773317a9941d1d6f89d89f3331507476de26cbeddc96b5c3f13ebe4745acc52d4253e196df41d578f9094749dc54aba0f2d7f8940deb088745d98595875246f02266a2a068dcc5365153346eee11b96926abd151fb192d4651f9d8a0b24b510a49b4e1237ccb3063a6b8b50c998aab2d107037f9741aa529bcab6f8d532cc54f96e4b50940dfe2acdf27dae95))))))))
(br 74
(br 193 (k 6 12 0x5149ba9e95a3e5163283cb48a8d596db47d891404c14b96aad2748c98b1d13f51525456faceada4de3a20e92a6d8d092859695b59) (br 200 (k 6 12 0xa0a671515747e9a3eca427e9e6b9fe93a0e50557b6cb50946450ac2b6a3262c74569698ea8230cd74dcfb5b50796a024756d4b63359) (br 207 (k 6 9 0x9da9aa8c54a6ca4b6c649b9078cc7455e9e606563fe3e838d5624c18c8d52b6db2d07d2762aa28494fb7d5b6325c5518e95a2457128495a0e8ca4ac129e7da32b6d465b59) (br 214 (k 6 13 0x49495a6e5e48992a0e8c971aacb44ad375552541e5b4d5b49fa06b9a5b1d29a8a90a9d2b48489d2b62a455455f47d9496d27632465378e9552832b47d3726e8fe7495a6e2bb168ee15074665b67) (k 8 18 0x1191455563219745929258adf44ee756d22b4d2c23ecb5609195b6a31d182a88a130541555b56a65646d1d7da0e8cada21571305152264b2d24a809826bab45062a5360225699c268a23693d347d94893a8b7d5556d8c8aab0b5128581504c094da8cdcaba374f2ae8db16fb29e7fc7d07142a0b136d0a16ab122dd831996951305611bea1a0f195b63b6717941d6d96a8a1827f245338aa02214b732d4325ac18c8c1928546aa636db2d51509179a8b4260c75291be83a871929aa2a3301b3f24505338aa02a28b59497d5b6324dc3f9fefb47d0724f195b65a315198e8a8a82809824919250ccc609ae649864fa4410a9dbeb3ab6a9a5552516492c8d652265a569fc37c7f3fd862a2df649264fad6b3bb)))))
(br 193
(k 7 13 0xd32a2b2aba938dfa2a2b61232989f68fd5c27e8aaba76a39bf1b13b96a3a84a37070c0a16b7ab99606f81554bb928a2a8f5f0ff6f27e3612d2c8d63e9aea3c9492ceca3a772b1a7016f89da6e7f55c9126e9dc6e0f59)
(br 200
(k 7 14 0xa9ae2aed5c594fe81ae2aac6c32e10cc5792fabb4a55596d344b515426ae2335753561bdd041a6bfcb4da4892d505618192d405094a63747237371be65aae83a373310796a6e81a4e4b6662dcaab7cabb2d0308581c1cd6976aac6e62262bcaa2ad58682506021be855fcabb05892cb618c92b4ce2b59)
(br 207
(br 172 (br 138 (k 3 5 0x92a027dced33) (br 146 (k 5 9 0x40d2728a81a363065b810dd326f24493a6298c96d54bb) (k 7 19 0x4ec65d5c4ef3ad8b1256c6e624dd82c09bab6cb41831b96d54839be1972d32663512aa6e9314acad3755596a4f4d2f2aad144c636959966f8b1cde0e60c750117f585be6583773a5d6c4855860e5858319))) (k 7 15 0x9dc655547d0113b515be56996465828ad84988cb53c9fa2a67571a628b3147d016f97693d342027dadcfe1aa859ccd31ac9b24cc132cbb378834f9016fc6c604c15465a8fa122772d4655f98a465166707))
(br 214 (k 8 16 0x31b31123255a51d11dbc912b2b1a3058e134c748ad32d26296d5caba9a8cd444ed9d3ec8992a028c95f1bea7a4a5798a3a62c9c49522b4aaf032c2a69019292d5754d475834525aa0c545565abe927649316ea321be939834d24f61262b09831b2770711b9895f4dd19b0a8260926f64b4a6c550325a94c6c60a028c926d20fe5393f1b29b2740cdf46491a770748896a6260c6c7dd84152d326ade939be5da534d41e8a41d194ac6aac64995a8dcc48a9f68ccec96a327dd16af67) (br 221 (k 8 16 0x40499c1c9da8f1b2ab4d28e50547bd89241d221ff3bab8df1fc9fa292d474ad9990453496d5c96e34fe8e85ea06499fe8a4b5453048eaec4fca4a536981236a6d55294885293e53b245da5253b4e665d232aaa028f9275ed4519333b0b12266b74c4ad3049da6299b7d1f3fc9fab869a66a528b812ee0e2be7dd153751c9f8d89431e5a3b88b5e8c765a6631caaa448da0f333793320e99dec83d948929a8d98a4ee0f7f3168398a9988e44efcb29138f1514565a5e942919135f3f88da2b25475274ad2d545310a1a28d763923471872b91bc5a0f3b1a68c89164943336f9075fd615352546c4b922cb2b53e49cbb5451540d5714e8395a60ccdff59) (br 228 (k 7 12 0x1195551f40451662809f65566f1b06d1fd4f5454596a46426664755d51663072629da4e4b4dd5da5240571aad3480841a66b4cb5155169a26662cc54547515406364b496a028cccd4583863a8b014b481a36aaa5b313064b59) (br 172 (k 8 19 0x37d4d1a65cd9d6fdfc6f96ea793ecb26681c1c12da6a0e8daaea11dc6fc0ccb5b87fadd2632d3e1ba854b47732d86632364fa0e569be658df2b4cb12d99c1f2e4d24aa7a9a30501a2a6ea8a068d8a292263de5192f244c965a25b25a0892cb5415862b8122a5b4ad8d92d456fe2857d2b4ddb083071b2d4cd15a6d546592e53907304df2b55621477618df40ccb4faec9888280899c1c8ea028ac6d0a4c4415049247515b088caab2d4758225c833755aa5) (k 8 18 0xcb1978caaa4ce3e80b7c96aa299a8b571795565a848bb4a64f4d0c195a6e80c6c544a1604c196a0284a829192d4266707095a028fd8480a3e992b4c109727cbbb0e4c49d2d4ee3280e7498e25be47d5540469d85964049f585aa315331fed516e539fe5da649f2b47f912bd93edf12e999be69976cb1199695ac1ab82b4c152b02305772d4051d4249dcc52328b33838989f68094e83d3d7f5bc9f28aa3b7e362514d37e5a84a4e4b6364b4bdb7d2740c9ba771b3f884d351bd88c132c9f20298b7c5d89a94d3496a6307a28cb3550330294aaa80c6d0748841d2f2d46453976dd3242edbea79fed33eeae14e52aaac916e6593653b4e665d))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, true), (140, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, true), (140, false), (145, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 146 = 0 := hmem (146, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, true), (140, false), (145, false), (165, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 146 = 1 := hmem (146, 1) (by decide)
        simp [hcell]
      · have hcell : c 166 = 0 := hmem (166, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, true), (140, false), (145, false), (165, false), (130, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 146 = 1 := hmem (146, 1) (by decide)
        simp [hcell]
      · have hcell : c 166 = 1 := hmem (166, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, true), (140, false), (145, false), (165, false), (130, false), (110, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 146 = 1 := hmem (146, 1) (by decide)
        simp [hcell]
      · have hcell : c 166 = 1 := hmem (166, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, true), (140, false), (145, false), (165, false), (130, false), (110, false)] hsym ((((((closedAll).2).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 146 = 1 := hmem (146, 1) (by decide)
        simp [hcell]
      · have hcell : c 166 = 1 := hmem (166, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, true), (137, false), (139, true), (92, true)] hsym ((((((closedAll).2).2).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1.main
