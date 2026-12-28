import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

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
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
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
  have hn : ¬ Goal 116 238 f := by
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
    ClosedState 116 238 (0x840080000020000000000000000000000, 0x433c762000000000000000000000000000) ∧
    ClosedState 116 238 (0x80840080000000000000000000000000000, 0x433c762000420000000000000000000000) ∧
    ClosedState 116 238 (0x1000840080000000080000000000000000000, 0x8433c762000420000000000000000000000) ∧
    ClosedState 116 238 (0x20000840080000000000000000000000000000, 0x108433c762000420000000000000000000000) ∧
    ClosedState 116 238 (0x840080000000000000000000000000000, 0x2108433c762000420000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 149
(br 108
(br 152 (k 7 14 0x17b234550b50426d622a695524a752a82454b72950b708e128a70a94a7b09cc85a3d1d11597a1e2a2af2944aa6e464ce164f48314b0fa092f20cbf8eb544ccdfc785f94e97a4f424ccd35b97521f3d0a76fac4bf91ca46a9c29792f2c49524e524bc952c458a96df30e46858c337e3ab9) (br 142 (k 6 11 0x296b951457d6b69a7e4dcb9514df496974927eb1ca5410bb52cd34969257541496530527e39aaea59be5a576bf) (br 112 (k 6 12 0x39afc39e7d1f0bf355174b2524093a6acfc22b631ad334fe7a4548f1ccd55f89cac317455252960a97abc4e5298f90b26e7e4789ca2b3d59d5e48ca714f1f97b4c2949f30cd59ea965ad7edf) (br 107 (k 6 11 0x1415452a38b16810e24ab169d09ed260ab2aa2a6a8292d142ed054be4a5255a494a12b67a13e8134e4fa4d2b290c382a9a5e94ab9) (br 157 (k 6 13 0x24729052ae3512ddaa54561a68a9c3d63a090f2de5230ca564cf46f8bb3254a4893d495864e5254a572b11766298245d72585395287358d6e506d7051761acb9172a72ee1e4567f2f) (k 7 15 0x13d494b7314a4d8ca0e2c5263f77081b894260aa22cec52b4a14953ddc93d414862fd6741492cf6ee41482cf6c2af162829054bd5e9121637d4a9b09ea0ca750aaa2525ed1450afd2fa494154491ca52a254a762897a528a929a2cf555252a0a72c5b693392b0c6f85ae0a4094a5ec5c14b052f4b18bce52d5448b9265bca49c93d94c8c9cc2c5ec968ab9))))))
(br 112
(br 111 (k 6 12 0x1212432911d295355f93b535359ea431507f9ad16264ab26c3892a65a2e3e99b062552254ac4558ad1ae8a2931f475154aa969d135484b1ac5a6548b15c9965ea96a7) (br 105 (k 7 12 0x1318a8cfcbd6397123495179e844b55178a8d545e52a704fc5b3e2bb6b29481438d99cd39574de575814553927f2157abe2bd1f0b22ac7a724567ea5ccca5a728a949254b95a99f5dd87538a599c61e968a83e398ce6f1dca78ba671f) (br 87 (k 6 15 0x1639e8273b350e2e90cf6ae4e6a2a71ac9fa5254a4c6197a6aa742a52648525538d52f53b330c9548bfd767e24ac12e4c935ce635e722bb3d4e6af0b26215294b04bd2fcd74a8d7325424ce4b15) (k 7 14 0x15f4bcbf30e4dc7c7f86f3fd2616927b04b52f4cb3fd4e4a53b8f85755f98a929eb04bd2fe173f23e14f1547e7f6327e5f91f570c99f8372833f55d824885b926bf27e6f2a71f152ff45807d4e3be7d8723f3f0e69cbfc9f4e8bf13e649fe47e7eab97e735a88f9fe8b23e4f9fe9d278c1244b51729d1fe8fa965fa2cb64555d0cb2d4c1828cb2d69a9ac7c4d46f6096abf1825fa7ccf33))))
(br 100
(k 7 14 0x25e549830f18a53abc18aa0c3c94c951547e5e15e3c98329545419e9633b05791eaf94e4248541a597e285252b5820c134e7f292532197c742669734caf948af4ccbf85a2a25cb9172af49b5c9ca9a5ce92304d718a92a16504b9316a62bca99e9625de1d371829cc7e660f6418c143899e7cc14f94e2c70ebb099aee428eabec64cd0b2c4c114e85abe7eff)
(br 96
(br 105 (k 5 8 0x4d4b75ac4a5054d66248e42b92528a88f416165da3f1d1178fa665da16d7) (br 106 (k 6 15 0x2e53d4ecd74742aeaaabd1d3fd4e5a89520cb9ae8bb55ed64a6673115e5c897ae4c594d44979754f52f94d2487a2e12b0f645496b9fe8ed044fdfe42cff4bd239889fc2cb5455295063b21) (k 6 12 0x2965dc745153b94a3a82a42b9176ff16a9ea2a85a66216b55749fc951713f4a9535fcce52173294151d909332533d42e82d727eb191f3fc8f9989722ad78795ec30a98e9055c9fec5)))
(br 106 (br 144 (k 6 14 0x47426e626b85ac2e3aa923a794a46289350a64999be5ed934cd7627e85a677916ec516f3d13240b42a6d4662bb8525769fbfec62e2bb16b0b4a63a16a99aedaeb90fa3c94a948df3fd7758d72b1) (br 92 (br 164 (k 3 5 0x1bf1f4cd0b16f29) (br 168 (k 4 7 0x6f95e2a96a4bcff48d0b1e94b37c6fa563b31) (k 6 15 0x13b474829c4a12c45aaba6fa465745753253aec8525ca5ad4a9162df4fe3e176a72d491d7458b7e522a7054a6664fe1731))) (k 5 7 0xaf292b6b5c6f9265bc7437d4198a6e1bea9529feb1))) (k 7 14 0x32cbb34cdf0af37e528fa1653ae409561cc498ae5213fdbe5d93169ac448854a04bd4149111d5a97731545395ca4204cbfd1d90a7aa291d2f52ab96f8913fc27abcaa32398a2e7fa82283233065cdf4ff9484b92254bfe42df5884da5255cc44f5024e56248ac2a8a5a42c99ac4bd266b5c15299890552d218eae5a6c5))))))
(br 133
(br 159
(br 100 (k 6 11 0xff4753b2bcbf14690894a434f5c8b9146af9d89eca52d173217f9c3712420829aaf34f1a657947295c9214551f4a5c214657c852d4a5fe315559de1c3fce1a495a16a8ab867ac1) (k 8 15 0x9c922525312863a4751f56b842b5c2b111d225c2b905cd25318e95a17228efe9f06f4f4b194a3ead145a495a23f292e4ab98c75c2c12fc5193a112b6c7582146e15494a10e51b84a95684f92256b85623fd6a385722dca319c972e57acb11d2e4bd4b91d294af1228eae5a6c523e96a2e8e9315152d0a6a29831d9b8569c24f9635924c8e936b7126522aa950e24ab14a1408c14e53a4749f4e49cca48e8b19c86f27d471711da790620b4f9cb4c8babc57dac54ccd72d91c26c9696744d0d9c290526cc450b3a55994366627d2524c95212e62951564aa24908f26cab25f913790c1989b36d1b355242949b2c50d924cb529c629b23d20d2e314a93993b57ae63ad5))
(br 105
(br 154
(k 6 12 0xb9504b104baedfe56844b1ebf9bcff47dae5c8b94863ac11828eaaad52421477109e6791e535c9828e92152daec9)
(br 139
(br 143 (k 4 6 0x61d4528a35e729ed2c9ca8acfa7b4f27b53) (k 7 15 0x11d5dd534cc9ca5225666d72664cede4e726272b7b851d2b29ed16ae5166eaf6fc92a7a9be7c5ad4557a3ab3a6e6be3ca9dfca0858ab36f6ad539ca8a9ea6ecf85163b395053d486974f09bd3d722e555a285cc952915f334ddc264c64d2d378eb3d5f))
(br 144
(br 143 (br 169 (k 2 2 0x4c529) (k 5 15 0xff53d77094b24e12e4c59caa29ea5b7b59d7367d931ab4b)) (k 7 15 0x2738755c5c97348c489ae2de73870bb4e50e1ab614b963575ddfe38420d497f97260b2464d545c8a564b5cde3251e123a7dc49535d5e4e4bb2e4c967ccd5f0c93851d23a876799f479ae23b311d4c94f42e662a4a73615069f4b))
(br 164 (br 143 (k 5 12 0x2bb294f52d4e56f59db767d9306f929165396ad1931325394f69eaed2ca2a9f53) (br 165 (k 6 15 0x53ca291d2eeafb5d455c69ebcce44eaa655d053d08fa799f371821bccf8ecc53323b2d14a6b99315) (k 5 11 0x2b264ae6aaa0a159b3b5cc92ed0594ccc6b98264c541af2999cb51d))) (br 169 (br 143 (k 3 4 0xaab27450d798a7b4b) (k 7 15 0x1592b2a2a7ac8aaa82ce551282555519ea8a58579554a2cf673232ee6bd2c92a66aa94b2ae73372b29eace2b4671fe4799fb720d5518792ce6664e66ec99b35dcada59af31056672e13047094a60b2666a5c5448d372ae7264931b89af29)) (k 4 9 0x2668fabe9b942a359ca0d2d05))))))
(br 153
(br 107 (br 139 (k 5 9 0x4f56b5dd9f2aa2855e5ddbc3789e92b67399765253d45b3c61d1667d5ebf19ecf8e69f) (br 144 (k 6 12 0xa12629eb0433daa52ae44c5825caf47f97a6097e2aab7aaeff27caaa974f4b8972fcce152acb3c9f3fce64f5252e55ee112e494b957952c9) (k 6 15 0x4a46c992aa9571926a90f5919e43d9cb399ebf94a829ca7a2ce5fca65a304c9252d98ad2417f294f5825ca7264cd425c7357582649b2aaa962b2b396f5fe1e5353))) (br 100 (k 7 15 0xb92a66a972af1464896a5497aff1465299cbb149acaea90a7a17590a7aaf2ecb128d7214635a7aaf9d8509732115ea0aa35322b497f8a11f4ad2e5c3710bb5c9aa28ca92bcbb7f8ff4eca4ae4a9a9236a2e90a2ae1b88f453d7622a28642a3575492edfe1e55119c737094a532429e89097b251f4ad2fdc2384a148851abe76292a996a5ec94a117e58ab5fec1) (br 170 (k 5 10 0x15357a92d915f2112345d494859e1cd9645daa5fb84ff) (k 7 15 0x6294217a9198b64cb3545085a99e509b2811cd3e559aae11b25799e304a32bd3eb91726abfc4a52345c45d82bf2f5c26284bb84a5659b2ad0a48cf53d732115e5fca5aa33ca56594959c5797f176caec276a2a635345c57aa3496c96a24a56972cf2fcbd7082fd5e98b64b9484b16289d5459739))))
(br 165
(br 81 (k 7 13 0x15a6f17456d652308f27d7a5b84f9231754d7213f4913f175db6460afc4e88ea46e1568e15496a2748158a6a9097acf09bc95414e51548d21709222b587528c1284ad8e8851b4a54b4795d5875c572c9) (br 93 (k 6 11 0xb933c25b215c9624c5825fb54c524aa7a8221c2c5729733c9f2fe2e4dcd55e937516bad9053155875d572c9) (br 57 (k 6 11 0x2759ee135c96aa68bb64b731457daec119270abe32464b5d4f4f91d38539324495825c9c2649b2d727cde182d7314d529e3e97) (br 51 (k 5 9 0xfaa9156b570b3c708e147642d531492a3a4591f13cbf6b86b9163ecc4e16a98ac11aac9) (br 39 (k 6 10 0x354c53244d63a9c992b91c2911aa871216a9722f53a21f3e2e4655149d575538f8b92753ed71354863a33d4faaa723853551553355ae8b) (k 8 15 0x167152379637f47c5b94e2ad373549d5f87eafa9e3659e4e4ad47e7cb09174d68a5597f57ea635cd96ae1c2f59e629aa6086aaa66f11daf571924953554dae15ac12dcd93146bb54c9a788eb54c52b4c9df8b915ac131445e3ad532412d825c99214c771fb5c4386bd3d175752154eda35cca539bc43896306765d4d954dae2f8f84e9565cb045c93ad9314c94f86a992e11543663a64ae43269e911aa64a6d1e97))))))
(br 91 (k 0 0 0x0) (br 171 (br 93 (k 5 10 0x18ac12e53922ed90d7314d56097217294c5db2954f45c9feb127253e862be2f21) (br 69 (k 4 7 0x1c235cd5316b2908e14867aaf) (k 8 15 0x27cff22eaf09092c3b11c5388e35e4d5e2b07b11d5e22e45ca74dc8711c6b15abf26371215793554e76a7a929bdec53d4190abaa4a6a969355263a27c8f26c908d6af8b95357caf64e764f5459b90c9ba4a2bd3b53d494def648537125accef264f24258870cf4579af212c486247534d549486f66709b21d4348d8f8e9294e52548dc26ba76324c54f92147495479fe324e12948733cb9524c535c6798a8eaaa6ba5464a72aa9af3d18a5fd825054f6bc855e73))) (br 183 (k 7 15 0x5ac33e42a795d4863f43121a7c8d1709cc84b5a87498fa2f5f2928b97f3726aa297ba99294d52d48c2556aa086e4c8fa35c7d0dc565dc86864d5454e49c839b57414e643538b8305598ea5a94d244aa8b174d66eaf1438fa468b8d745ebe325232c5fe48496a461cd410dc7d264bb90d0c4e545a7c5d5e972be47d926797e7f8a1a2ed92a65ca46a1a6ec922e4ca425a97a64b3d5ea3) (k 5 10 0x2434f64d735ac3fe9f670d5364c94e69296a6b3b2929acdd23))))))))
(br 145
(br 144
(br 148 (k 5 12 0x2669bbfc64b0c5d862d9e9b4cccb2eece5c6a25bae46f992c29aaa11a66f9773d) (br 158 (k 6 9 0x284b5324c10af6490628576b930c555aa15db1aed3364bfc2edaa60cc4113695e6aa2d5559c992e1) (k 8 15 0x109294ff09b29632993048bae576d52d425ea1c642dae576c9172e112f538972bcdf4989b9bebda5ea5d457626e97bfcc32c731cb98717654d8d4bc691d59c2bd2f5ed76aea966fd44b7c18b723b51bc857b254b0af64aeccb0b1a8a72dfb7b14356628c9722bd8a23a57b1462b245cb86a2354c93871a4c45d996b9193191be65b1706176b92255531519bc84d9be65976b926e9cc66cacf13a628b94dcb694e9b8df4193e649aed65e5195ec9119c67a0c41d8d394593111aff2e4629826489babcff295aa5f4a15ce6c5cafa53dffbb1593fea2aaa9b7b5d864d3d391826acc464c24e1a585d946cf1bc53d7651a7c61b7d9733)))
(br 139
(br 165 (k 6 10 0x2b29294ed92b2929252fa92d153b9c992b93046495a29cb99c85ece4c95564a4f66ae10a321cb15c92ab6aaa5b55b09) (k 8 15 0x57ccc9734c5f8d6df1525898264820537569933d495c24cc9aa6e8b16c7b849736b0df1be3799237bb95727d0e37c9759d57618d32a69ecb16f15c8719c6f10a9cabda6398cba3ed34591f4b8af58d46109b786e57b4c97c5a6c92ad627ad92f4d517eaca7aaf26c9eab2b9a284fadeb919bb7abc57d8e9e29caf27cdf0ad6792e4f9436fac4589ad591634fa1c679bea333e579bebf84aecb5983c38b93867ad59511be4e5771fb199f555672ceb9a3e4f55547f3e6f98c471724f84e1787e238ae67d0e538cb314de47e5e662eaacd4431cceaf3b))
(br 154
(br 112 (k 7 14 0x1555c5392e4a585cb4caf4d9962e5614c6a2cb89d3571a26f254c4b9bcb3c2e3095e559aaa72648ff568ff928c95cccc60a8a61cbf3059214cbf5167329272555252b539324b9999a71f13337d4b5a4a94a55a2aa5cccd0634d3352d933d) (k 7 15 0x53a3e19ecb94ae4ad285552528f97331504274bb29cbf929866f99e16251ace5fca6630911d17687aaab12a309988424af67cc6822ed3d94b54699295453d988cb5ca3aa095e2e492a632984853c3d33618c6ca4bd6ab04058b3cbd84d4d614dc5c4533061261a77295064a143094e6aa47d294dd5a1625da6709564b88b192ca429851d670f615ca7ac9))
(br 169
(br 101 (k 6 13 0x11f33c67a9e7fa3ea30cebaeac519ff871fecddbc1931f6193e6ae9ec5a5d57212378c57fa3ed309122c9ea0c588f27728c9770852ac4ff2e58adf037b189f33d0f4b) (br 165 (k 6 14 0x1cdb26acc539304c9064a67594f5415458d5564a9886fc9672e126247efe50845ecc9b62d7792931495414cd514ac2425f3315d1f24c961a6cf24d36b9) (br 77 (br 73 (k 2 2 0x43d8b) (k 7 15 0x29ed328c379877b1b29eaa2abdac1bc776992f2d8e6245165bd875ed46425458790fdd8b1abd872130fc58beaa36f58d8755c8bb5b3cab8c3ad6d31a6a3b795c678b5b4ede5ed2e25eaf970a2a7b7b6994587ad71f)) (k 7 15 0x27aff6f214159496deaed5571999cc3fcaf99b0ebda5c5bd5daa987bf8971dd5a29f254dd92d32df57048abb550ff69ab666465654f43650938552aea44adb18cf6f8495b269ccccf878b0906aa9554e64ab6b8e9bccc979fe6fe5c619b26f98a5709ccf5c284b3c94a5e9e9ff1fbd8cf2bc8ca4a915fc6c899bfd4f699be8fab41fe976dd5d999a66fd56d68b))))
(br 148 (k 5 13 0x504b1ade99aae9da72a08e16ad9c356822569b75514628f238516ba9b359136bf) (br 143 (k 5 9 0x14352c9894260a33451828f0cb6994b6f8d932d46b93fcd5) (br 153 (k 5 12 0x16728d4b5ccc4a1304c928ae15042e4ff4deb2b3a8a5fa5f3917319) (k 6 15 0x81354b9b599e0991bd5e1b8b687946cf4d9976f29c4be6e1b32f52e8a6a9febb1964dc8160cd52e5b2c52323655a509725058b65))))))))
(br 153
(br 154
(br 112 (br 170 (k 6 15 0x37ca999ea94a95b592a69d9ff49544c94e42c6b2a89533fe922ae7220593254248fcbc13a539630966465d652a13955bfe4b212fab09ab17) (k 6 13 0xb129d094851f4545857228359425b52e67a47d29a4a4ad72525c64a5c541b0a44ac88992a2e49652ad2a628d7294b24a594b5cd7959e4a569672fd2f47e9227767566c339)) (k 8 15 0xff554645815853a4494e274a790ae458572aaa42b15044e4bb35c6b97e61e6d7192a865c469a85414b517a4c241bcbb27d0f84a76a29715c8bd4b517212ac9725ec844a8bb518c3ae696a36b25fa43292e25ed05ae4a5095148a95625c875dbfcb969b0412d5f576419fe6bae47fcf55590a9214f87a42b95265250d49254a4a1f5584b542d65d94c5d89c90cbd7232d6b618544c194aa6545715cc9543284ad2a73d556122e34942427f7192a93290afa4a12c19d8678d6812e4d54a493455aec9))
(br 144
(br 93 (br 107 (k 5 10 0x1414a49e9311f50930692659174a572d52d4529febd) (k 7 15 0x18b29a33e0a492535149434e81295aa6497aa0ab2a689d292d597a53091496d5aa29ab9648c9426534f1729e8a149492a932f24a50b05923258a29f2f18ba7b2e8faaeb5a5c97abda634dbeff1517fa9b31)) (br 100 (k 6 10 0x15e60bfce14242e4a4bfe5e224a1584c55c6524bcd3b59ec6b869ae4d5978d7a9a9aa0d2c35ce130e2e30652cb) (br 107 (k 6 12 0x4943552f53559258cbadf2f33ea649a834b22a1c29d56515534d54599f7b0d325d7a5496a5c88b2e4972d5aaab27e678b790f1f1bc9f33c938b86aa5ab928652cb) (k 8 15 0x92b854f1c2a94c4b6a63494646096e6998667c241535961a627f96a848c55c9821092a52b5505791655b04d37fc95c29105589d4df3ee1424275c2679be5eb0d4f182af3feaa832520d52fcd6629beff45ed65dd4f506963fcdf5586f9478b53d969f0836a97e6197a6294624515699151cc8519e609aaa91c26ad746999e6a982834594f33c9f99f4129e67ca49f65d8c4c5c25ca964a54145d964c4af2dd8b39))))
(br 139
(br 107 (k 7 14 0xaf08b4f4d34569238515b6881c8dacacb36b594a5e96a2045d295aabb0d52b6922b46aa8a4d6467a2ed421499eb84ac97b093552b4b05eb64e13068a33ea62f5192ecc14e8e1325ab3b11639857179261f90e224d322c6b24cde28c70a559e9f93ecb1a65195e2be7619c931dc6ac7ccf2bd76b917aab) (br 112 (k 7 13 0x15362ca9dbc9d355370a952509aa93e13ecb4ee72b1992a10aecf549aaa52b1a24a4a12213554f955cd8d52771a5559b11533eab3b419414552255509544aad056d526c694a541464ab3c894082a612a0a7b5566d634e53a58caf9ba52ad17730caf4ee724eec694992b9) (k 8 15 0x5dc8f1cee22eec69cb64d51b250af4294b141519b899b94b1a564871ce72648566ce50aa2bbb1ae45d8b1b52aa96129736e5b76bb1b2509525c57260dae8aaf1b2679aa60862a7e67d4cb0a5e8f27a5b5412d65ed56484f977192a32d4f482962416b3390b59cab2aea9a96a7a25eb5a4b25721ab192f415e9511d761da724193937c23aed7253b64a98bb2bdaa5cb254b3b18a5a972608acafa566733b6c8cb64b0c56672c7ade37a7e2bda609f58a525eb2d826197e2e59e23256dc44bcbf5db02b7d8db226e94ab4a12a69b91f1914a4f56ab96489f92e57a7c96a8aa494b254a52c572bb0b152d0237afb5512f2fccb8cb25ab09)))
(br 164
(br 148
(br 93 (k 4 7 0xc93fccdaf69dddcac95928e76565ae7f97f61) (br 85 (k 3 5 0x8cab4d743d61) (br 101 (k 5 11 0x37627f06b3b04d532443d826a9926b38469a1c5e97270a8d05) (k 7 15 0x15d192b89ae97171649cc495926a99f1920adf25e82c3c5496a609aa21cc36496e7fc5429ccf4a8d933e5e8282c2c2d9354c1386b25b851a24d933d927f86c68c59585b2365826a9c237ce1be8d52d525455927f8ec6984eeeeb0c3cad6c96a49515649aa709ec16a8ab24bbb64e137cd59d9ac30d452b467cedb26a9c28b))))
(br 138 (k 6 13 0x16b6ed3152c6c96a61d9229eaf30ccb608a0cf4a0a1d4b6a93a558a5b64a12a4c135539a2ced4d09fa3ec3a7b3b5ac9eaed92ff0d92be8a9d9867f9aa5aa6305) (br 140 (k 7 13 0x156cd95160576aab54c9182649ab590b8aa2bb6aaa74f0bb33cdf5e8bb2cebd6c89516bb8cbd3d17654942a52dc2ed82b0ae3596a84bd674f5b267d4c5d94652ae4579ae5cb55933b0b897b095846bddc356125797b63566d6618bbdd867b55539dd049d8d96195a14248ad6d934d712accb2ed7258cbb555ab05) (br 146 (k 7 13 0x42531262b288160448a9531586b2d902a7559dd65b2c12ce5c6b2514b951a7a0d9aaae253d14ab2e65e49b84a98b0afa812ec8f19eb99db24609be29c934e4df35dc24ec2f6b29daed92ff09dce5557090f2edb305) (br 150 (k 4 8 0x17a609aa43d932f5342e4c343d516cc1541) (br 152 (k 4 5 0x5ad532a6545aa7fced05) (br 160 (k 0 0 0x0) (k 7 15 0x2b563709933b54d0f1655e8acb5cad2ec6b9767353c6adf461e1c304c35e9b2555615f5c22eccf2e5ab3b8fc241c264cee3f4d0beae592708bd38447d72c99793ba6aa7391c25e9721ab55285826492f4ee72ff14530c2b563a2b84ff28a5d9c2b92d45c976d52f63f05))))))))
(br 159
(br 101
(br 158 (k 0 0 0x0) (br 160 (k 5 10 0x18719304d72aa64b842f6326acc43992e51c2458971baacf294b4ac946aeacf0f) (br 166 (k 0 0 0x0) (br 169 (k 5 8 0x2c6b8c64e14c5250a5495458ca6315064ae4c335e3329) (k 7 15 0xbaa54c1ac41737d5894a5b929426ce648b143cec58e3ca8dac172b194a13650de384c9294479da8c30cd78c96758e1e2cfa7386f684909c797164d6d29f8359c2a4df8ca3ea29198a8b0adaaac665aa89c24a6137b1926291c4bade7759)))))
(br 85 (k 5 8 0x2b4df34cc535470a4a8ca135514a5eda661c3c495c26a972d7) (br 157 (br 146 (k 5 8 0x15d94b24df2c2d928a5894535cb1b0ae2e11af311b309) (k 7 15 0x4f8c5648579465caa464a5db2365ae314c32e5bf19054b26d95c96a64da55e97b2a582618a5628d96b96164975565054bebb0f0c935cdf8c9c2546121aeb90c652ad65bb5482b8ed3d4e62a6c7c6c98a56a522db595563238f5559e82384c50896b9be62bfd533566315)) (k 7 14 0x2b24aa1270aa2a2ca54d232a8cbcff14a848912b5c2579ae354d77f82ddb2699aa6bd4c9612a41a4ad922abdb7e7fb5d862fcc5354d7498d523238a4abdd4cff0d78aa3253a4a93dd8a9b7e3f16ebf43c94decd73ff56464e14c484986699c26bca4aacbc709aaffcda2caca6254e822b430ec6b89934135c355ae5ccbe3250612968a8aba8ccbd0592a3f6b))))
(br 169
(br 148
(br 101 (k 3 3 0x4dc67c6505) (br 85 (k 4 7 0x8c98a9bd64932738f25eb797eb7) (br 157 (k 5 9 0x43cdf3848ca0a6fa1f590cf4bd759292f27ccf53e325861ea0b244793ea0a1eb7) (k 5 15 0x1a70f35ce14e64a41adad1a6f5921f8f212619bc6ba4cc5a6eb7))))
(br 160 (k 5 9 0x3469519e4f9becb4dc65a6e4e71e32edf192df0952cc59779da970f) (br 127 (k 5 9 0x159544c913b09262b0992a8a7284cec9ca124e982619ae6aa2c2635560916425514c6771f) (br 130 (k 6 15 0x155262c10cb566629dd8c18256c54a9316b3712e4495c25e973392c69ca4ad95452f16370ae22aab1ae2e130d825c971a8870d55b31f0d332ec64f95a30c42abeaa51461b2cab4ee73192730f) (br 155 (k 0 0 0x0) (br 166 (k 2 3 0x9dc7d15) (br 157 (br 135 (k 5 12 0xb6acb1927b2f57555584bbb0f5127ab0aab095153927315) (k 7 15 0x1395549cc642c6aaae857d5632708c6ae325848b1466722e3199ed3cc39672734f2389cd3d87bdb3c6ba12b88b6d64b8d95252da92d55514e6332f23211d9f31172709b2aab7c2b477326ce364a33248b278192a98ca639753d773388ca6284e5c9ea634f17d46706c699231d9d2e6fc7c528c92944aa4aaf8c9555b53d709672bda755d8753cdf988a7c946fb2e7315)) (k 6 12 0x355ae61c6492a8b5124a9ec24e1092b5d632e632aa9258f88cd662b6b4e4849c29caac5bd87ac85bd516bc96128aa734b))))))))
(k 6 12 0x7faf3310d9a0d84565711b3314e67697a0b25262b094f715b72cf454e5054de4b29094cc572509930f14260ac24ee631f3065fa6e28e8230cb98296b2ae5f19)))))))
(br 105
(br 169
(br 103 (k 6 12 0x8ccdd4343c495298b843dbcaf97a3e87e6c21d4f0ae43a6e5e9ba876b22a47d2943d377b0611ccdf4886a9cd064de7287a2c6492a43aee28b17117b7cbd1f4d89b1d88fa453945d2c26cad7098aab) (br 143 (k 7 13 0x2c639aeee124aa2a7e9ab5c35e5f0926aff3145c555a78e613d7b7f96f275936b8849bf3d51531b1839a5c4f58c6f9fb2c6ca12364c5569353fd22424e13fd9232494b649d6b9358797b0d737a2f6f58cdf43f961b262ab49a9fe911fec924a4a9fed72529ac3f76515254c535d5a6c56a1e43cb723eee6baac9f864a6c989314493ad717f33adf639797d5660b4b) (k 8 15 0x26eaf3fd5f43d4b0ab1878aa436b1b28a95694e4e5e4be96486864bcdf2be2f970ce0de19abc8abfcd64dd17d593f50d3745dab2b89b5dcd7558af6ac8f2acdf58d0fc58c536515a586bcfc5729e8b8ce6fcdd97832b26bafe467365fc949258ae6e5e13192a932f4246bac635d5558e5f19b588f37d562832522b314a492c659604c6d6a8936d9454c592cbd09a5837c94af37c315154d8d9454c5a59572f192ac957298b96ba18b92ae1f6f)))
(br 177
(k 7 15 0x12d2fcdc7c484854fd175763e7b6ac484f648517cdb3d8b5bc526de67daca70cdcbd378b83d9af1f4f642564c9a484b0d897c5d214f6d6bb0b0a6f1523aa6a5ea74b53d9face1aa5f5732f62d61022d4f2f2791e67cdc8acfd3d9083559537e7eaec755f5352f8f86ca132d1b2b2d154150c0963d14cd75c8e64e91fa2ce467a72a1a829fc8430ea2adf1f0ced3d3d725095aaacbc25e4adbd9e6fcde2f4b)
(br 181
(k 7 14 0x11d57db267b0f4914e8ecfd351a537e7ed5c5c9ea7f210d75c93aaea8a9fa6e12f6bb64355459aa5e9bb846f8cf97a6f098b8d71356ba6ee13262a384c925e2636f26d7227eaecc4b96a850e936f4568a36f2f9bb64a492fa8897b64c9b2a2abb0b93267e8bb14df8e88edf53723a649c3154f6434b)
(br 185
(br 165 (k 7 15 0x32f2f5c56714997e7d154851f26297cfc9c9226491d52ada475813257233c6f47eb247e131727fc711547e5e2deb92aad54de2e1aa9bc5cf61eccb2ef074f22f8b11f6cb16b084ec7ccb2ed72a2956d726a98a4377) (k 5 7 0x3649a9ff1f29ec5b3c47dfe6baac4bc95484f60db06bb))
(br 189
(br 165 (br 154 (k 3 4 0x485254f515) (br 130 (k 4 7 0x4fc9ea5a5664a8ad253917321) (br 166 (k 0 0 0x0) (br 142 (k 5 15 0x2bad929cbb33d4f978cf366722565aa1a6e8ad2456551a7951929bf3f22b21) (k 4 10 0x1655657d324d58fd25152fa9bc853f))))) (k 7 13 0xb516d524d66792f8fe6c030cc1bc5723c870db6e339ae19e0c5aa128790e39b1661d0937c8fbb91f7f9aeab20a9096f4d521a7b0e5453d314d9ae89d33cc55aa127b292ae93d90882c85353d8a799e9ec84acd2706bb))
(br 165
(br 154 (k 5 14 0x2e531137495c29883cb863a909625c9aa4dd92cf0c1a8aec6ba6292cf498a9315) (br 139 (br 100 (k 5 9 0x31412cd78f99e33c6614cc6b93545bc5719e5e5bd9f37) (br 82 (k 5 10 0x1ae569bc871b2a0922365429084d90f3935cad708ad4f6124b0c5339be35cad3792f439ecab) (k 6 15 0x272e135c4750953cd726e3e5441fd24ad554c5978e12e59e385be812fa3a82e50921c9bbedbc43e5d9355d778e95a5bd4f4bdae6f162545096086bc94ad6c858b64e15c86cae45ca6d8b59))) (br 159 (k 6 12 0x1214dd2f4b497c944bcb9355376c892aba53b6537b28d52ad378ac74171b7b06c9acab92acbfb06d58e8d558579aca9b1f) (br 179 (k 0 0 0x0) (br 144 (k 5 9 0x2aa98af28a8aad44d7456fb2f0b2e0e5f372fab0c7d3d) (k 7 15 0x11f535055042de4e956a2c965e496ca1c2649ab2f416a29ba7a6cd9b53d9361c6aac38324a9ed94a79af5f16f3557d97a5aa18d598b075927a5ca63058f9055062b4923e47ccf4b4b29256cc753d4569211d6c95a5a97a6aa625ca2b4982a9b851311aa64a3a96cbc4be3f5941692a0a2b71))))))
(k 7 13 0x8716c670d93892aa49ac4fc8f3ff06cbaae572ba42b266fa1ecf09ce1f061af839fb1ebba1f1f11fbb8e67f9aeab09601b0621e6b0bc87a9c87b3d5621ecf364f78b06f8ef7757e52b2a3e5770e37eae21c77879374d4abd2517484f630eabc5d212fac7ab264d2706bb)))))))
(br 101
(br 169
(k 6 10 0x2bb1f2831961d5718a1c2cf8aa2e146ad2463edf05aa126fdec632de3f3f19e9f93b4163e15c8bb3cb7a7f151931f518326768b9271f315154b91f485bf4b)
(br 177
(br 157 (br 159 (k 5 8 0x94ab2a5b06a714ec55944f90937d6bbd8a3324c622d6f1f) (k 6 15 0xbb33cc545565095414a38fa6e8aa6294a3a38516212709926ac7d314dd15a591f5453d4a519454b56f8cf87d2462a3a8a85a9866fc7d154a69367)) (k 4 9 0xa4a6f1d59c9bc854d43c3562a8fcfd41))
(br 181
(k 7 14 0x64d2535bda2ebb23a96a2a19eafaee2e09796a4a5f5a717664d867682d2425d3d849c3171593862f218fa6e19e5bd3c67e7d7f57c98b471f45d2ca79ae2c245c7e773f11f505314548fa3ae131676df)
(br 185
(k 6 9 0x10f1658ea9b3f45c8bddcd71764946f947176789728aa33fcdf43c7f9aa53cfe2a3fd0f6dc87e4c28cb1c1cfe533b)
(br 189 (br 157 (br 159 (br 193 (k 5 8 0x31492a32baca4ab18aa8ae41bca75190e39bfcd5) (k 6 15 0x2c5255c9aa1726ad2d75c9c7d15314baab2b3ca459d590d5a5e4e3fd32b2b3a965881c29eea426b2a58bcacace519624314b8f98a6b12ec3)) (k 6 15 0x47e4a5c99f0938447e1242672c1aa29e91f4ba6e584ab2e54592a2a304a92e4b5354a8b25764a61e24a94b84b56fd2437d5d8fa129691f8ea2a1772947e4a4a55121e6fc7d15c98cf37d8735)) (k 4 9 0x25a8aaba9ba429fc754d22b35)) (br 193 (k 7 15 0x4de2e11e92df12e564c92745894eff2e44751cfc25494972a39fc3c2d424ec25cb048ba763e53aa28a8b92458a2c48ba7e4f99f3717a52a744eae5460b9274d54fc5c53e2ebfade67cdd763173f878b92c52123ee1315bf4b) (br 165 (br 201 (k 6 11 0x26e6faec37e2e9ba1ecf262c52a379146cfafe4fa7e87957152be4c60acd870982649ab495c53f1726ac5e76475271f) (k 7 15 0x319263dae45d91687b544a9829d2ac498f655b5c43cc6559cc8ea2e92a7a8a8b9274d58fcec9291f4f6129ba628aa1e47d158ea0aa088735d3b27a8aa3e67aec7313d1cca2ac33b8f91f5455f62e3a9722cdf8b83567b171933743d314b51d4566a19eaf8d74f9bf171394f62eb2c7e43b310f4dd762df1743d9e62884a8a6bc5d3743e7a26fb38a8afacf173671d5363fc3)) (k 6 12 0x11d9aa2ebb1175de4c4553d4a5c28f96a5c97662b7c5451598aaa9e8c13269255ebb0f18751929596be5b85192f6753d9b22d9361e3f3f))))))))
(br 97
(br 169 (k 7 13 0x23e49cfc487576f64d7b1cd571ad0f2bc13c2f9f8628b6712e4ab879296f83b578af232d59af0f35894a2edf0c59795994a6b0f6785ba2c73105565b26b9930f08b16c9b87b6f6312256a1edf8f88cabd5f4bd1747f2f3b) (br 177 (k 6 11 0x10f14945dbe2da6c364c933e9247c7316e8b60e7e8b89ea9ccf5788f1ec8b26c7733d3d253ab2c294e0dbf3b) (br 181 (k 5 7 0x649ae45cfcaf23a8fb7c47dab1cd7b6f9214ed5f43) (k 7 15 0x364c533c6c99f0f1be23adf47dc28798262aac04c2b5edbe24d492e457338d913f43f371f4ba6ca7abe2e49b16cab07655ae6318e71f09b16cabc1ae6570b664956a700fade3e8b9f99e14e67cd51706a46cfd5e23e648b94f4c95393d67d242b3292fa9d23eb96c8a760d1f2e5933f19267cd61e4148f87256ac48a98345d62812aa9c87322e3e87d648fa9470a8a9494254a125ccd5bf3b))))
(br 154
(k 4 6 0x9496284b5494a12c12529b9aa21d72c9)
(br 139
(br 171 (k 4 7 0x325155449ec651d4e43659e57) (br 111 (k 4 9 0x11d43529222e63a4f55ed91b26ac2440ab319) (br 195 (k 4 7 0x16327c1de8a6a92ed3c7caf) (k 7 15 0x4dd77082ecda314b6a993971cc32546a5edc82a73778fa5f63050a04b9354c94fa9e68d636786ced61f2322e4a76c9826299267d8da78fe7c8aa3e67e4c514d5324d71cec6678cfc7c9d4de9e3709da798b97a3e971b26b9928a99eaf))))
(br 88
(k 0 0 0x0)
(br 164
(br 111 (k 4 8 0xb09aa94b644aa5251ae4ad2d4bd) (br 135 (k 3 4 0x5cb64c115194972c9) (br 165 (k 6 13 0x15133c6c9054f5aa6b8acb65829c9931f06099282b563ea2cbd3711f60daa9bcc46b99e9e93a3053da2c94a293b15) (br 195 (k 5 14 0x1f2e5b26099e415aa648d77fc7c9c8cf324ff8fcbd3128b292c67f92a82c5525) (br 201 (k 4 9 0x28c9ca12425394de3292a532f5646c9ab05) (br 207 (k 5 12 0x4dcbd3d454306a23ea12a2aba585456c9a367992274d5514ffb1c7ca299325) (br 219 (k 4 8 0xb1c651d4952f47c515634dcb96c98247dab09) (k 7 15 0x5ce8a5ca52d935c546324bd5984a52d51aec1182c90738f9454a541afaff6309ecbabebfac64a5636795c64a5f371fe97a3e459155d69e5a8d547612364c992f3c4bd05a8a7a92a5247519b1abc4a4b96c9296a8b93fd9297))))))))
(k 4 7 0x1094c4d53fc649fe4c6b26aca46ac5565))))))))))))
  · exact (br 84
(br 97
(br 98 (br 140 (k 5 9 0x2ecdf2b252a7a64ced5332c4a49d255be579725dc8c5597e2f8ab6592a5397333) (br 144 (k 5 7 0xab13655d0d53156cb0cb99a529ec6cb1a7aa797723) (k 6 15 0xaf33e36b7aa64bd02a2d057113d2fd928ed84b10be58997392ac8ea0ab927a4bd3d2c52619a81be8812c6b227b1b26d2b2eccb64939163454f448942cd53c40963595ce4729))) (br 92 (k 5 7 0x2ed1b32ca712653b3c498df8f99e28d4ee11024e5c28e85dd64938294ad9) (br 86 (k 6 11 0xa346ccb14e57b3c46caf4e89524e5228caf6789d33e3e53b84b505b579462bca32fe36c919e2bd4ecd) (k 7 15 0x1094a4a71ae5f94e247451ae9daab8470ac4b512652b64539b2cd1924e52b2ed4e4d92b20cbb4a8cd4ac9590625ca7649f5961578767c670671ccbf1dcab26d9f1b5bc499b33f2edaf3d0d74e902918d74993b4ad4e24c9b2ed9232ca724d23325825a8c96697917e64d85b2a10bb35cbf6c8a52ad296689d137534a4852959319))))
(br 101
(br 81 (k 6 10 0x23a7d1264fb5ca521653b34b112a5095ab519ab929e6b853912bf2c4a13986bab4a140972e11ae42a12384d75695529632c9) (br 153 (br 107 (k 5 10 0x4ab3d3f08b678ad378be9fa4c830d559ce62fa3eab0ad45a7c49906bb) (br 157 (br 111 (k 0 0 0x0) (k 5 15 0x4e98a4485e0d8f6972ecab29c8fa364e54d459769f15a9c97c6f1164f94e55b3c4659a569933f)) (k 6 15 0x24cab04e95a50a2c5b19c9746dc225cdf5c99f37d9a27256a2c5b25e125f0971268b37cad0df66d54bf8b09120d2b17f3928450b25c2244833245faed3919377849395c9394ad9a73))) (k 7 14 0x9fcec891366ba771b4acbb37c2731f4544b9bf83a5a56374ad285553145da6e369312b2529ba567320cd74ee3646d5b4ee7e2167324cc54b9bf7313b4ad2e2cf1f57c9dcfd6fa586bca52b4ee3627aa0a729baef4b4ac9ccedbf5311fa584f33ede52d2e1265f4edbe17e9b62d774ee3723)))
(br 133
(br 81 (k 5 6 0x136cf2ec6497666a9c294cdb1936bf0df2fdb26099ab9) (br 85 (k 5 9 0x5659a2a6acc6dae50c8324e3b290c52d4b9355ae35d9a20c938ec842e58b39) (br 73 (k 4 7 0xc93648e95e64aecdf1214f55ea59362bd76d7) (br 77 (br 65 (k 3 6 0x14256962c92fcb9) (k 7 15 0x37d0527f1b25c9fa9631eaf2249f4fccf8d8e12e45cdf45cd648d9bc57a925095ac9b1833ec6af52c672ec95b7c97d198c53efac78b9acad64755d25d920b957d8c5b52c6715e218cf1b192bb25cc652e0c338de4fc47b7c97a194c5c9ba236b93759e5d9922bcbb6b9cc9fa366b8bf46c8d916cf35c97298af23645b3cbf35cc635ce753)) (k 7 12 0xbf25c6b8acdcc6f2045fd6c57caec6630af6ba762fcd729b7619abf25caf29e573314e6b95e959cc6f94a132bf2bdae6c9aa830ee6b88d8ce7f1dc7b2994e4746b95f7d1af8f13bd1b161ae494ee87594d4c93185cb742924ab6572a10872552bb1b5ca73985c9826a94b631ba6f9aa4e54b833250636490a72b92bc4a5393f93d578875fb5cc91b29ccee66bb)))))
(br 85 (k 6 13 0x34e316b29d95d205ae84ccc6ba129d86ed656d37cd53153b82d0ca31ba1ba60df53524d590c16798a58b351d948be9aa52a6ad719b5947642252dd354cd84c6c334814d49394962a09832b) (br 81 (k 6 12 0x116a71ec9b284df2fcb91825a962508732d49b5f84ab3cad183152d5ae27abf19e49ab4a1708bf2c5b229c6b936ad649731b0bf4ec5297f1b6ba4614a50b657235c952b49b679625a9be2fd92bb) (br 93 (k 8 13 0x3644a5b31d1296e9aa67c2442529b19294d53da18c5acd14a584db3cbfa1b5c2fdb2648814d56b29419e5e57a4dae2523da056b294931a794d0c2bd26b5b5e8b2b27aadafe3fa5e20ca4c548adfc9f37ccf081564c931c7c2849b29e3e73b188ccf484a731fa1cec304c54d492204661aa8356c5333c829aa9aae462a96765044a572815ac934d46c99e629294e573591b25c8d94a9aa6098a5fa968a102dd2848c9ba50b246e92a67972d5848990c12ea34d55ac97a4247d0e8111a6a9725a9bb351164853936506a52526c85c942d94a85ca064243a4daf330a12b506a183f19d364856352c52a5262a6b595c8bf17e58a7aaf27aa5ae4be94ac99164dd668a324d94d49e963194e6760a55fb74cf2c4c9172a192a58b561323) (k 6 10 0x47592a72e4cd19abf039b253ad7112354e12c52a4a4a1b5dba24c7f568af5cb3c35d1d949724a53d90b1494906499c315)))))))
(br 74
(br 140
(br 105 (k 6 13 0x2aeaca12bb2b54518a609aa9fa82306529bc74a4d541a95d90656ae4cdac8d584866d568b331294d8bba8ad60a63b94ebb22e67630b9284a2b14cb5dac6336aa56c8caaac753) (br 101 (k 4 9 0x2eca3067dbd76459466fc8c9dd4c56aab33) (br 145 (br 81 (k 3 5 0x334a52b4b9282c1) (k 6 15 0x58d552b43559a2397e5c86ac24cd2e4c62bd4fd18cd3148f98ab9294762048fca49d2e58655563398bf2b4a1555062777b61d4f28aadd5e86bb0c55da4c2fccf2b4b1244b930cdd315769b)) (k 7 13 0x1371f14558ce66faaf430cc3647353d02631b26e9aa8328c2ed3f25dba23ebb6c99a4f5be2044f5ba5c98a66d64b1a9676c354c29522aa95a3544c963591723755984986811aab8b3641986a55d861a12bb498cd518cd3555733))))
(br 108
(br 105
(k 7 14 0x23649a949d28caf30c425512049ea4ab10faaf28576176a530c9d28c51abdae30c81354b14891f35c97a3ee130e56b914a6185d9864ba56a55c93a2ed2b58c5f35d5ec51452668db0d095dafe284c5b1857d1492986e195a9c384d78d8a52bc91384ca4e892b84912c572ad)
(br 133 (k 7 13 0xd73144acc6418a6bf33c970d74acc63354f2986e8b67d1724747ca135ce6256a0a9f6329e8fcecaf35c2fdae9dccd064ac66ca541a1aec5784faecaf5ca9e15e96d8c4f97f3352dae35cb970a4c2ec915c8e14955aa3) (br 97 (br 107 (k 5 8 0xa1a3cbf8da8c4e92652a2c519cc132cf4ad5f2b90ebb) (k 7 15 0xdd2e4408ba50f1e25a8db74a1494c5528dd496464a7364ed23c6afe9112d455296ea4a629d433c9394a5e374a094f3d494c52e64629ca14a4c52e59b998a72845710e53a04c52e6761065398aaf57e36bb13322caf2ed265054a37e472b)) (br 93 (br 145 (k 5 8 0xc513d4968aaf0a72b67a92cec9ea4ab924acd1ba5697309) (br 149 (k 4 6 0x2bd3b35ccd0d799906a513e578af4cdae93) (br 157 (k 5 10 0x204aa314b946eb26bb373311f299ae47d07631ae56a6e5ca8cada12a0a7b43) (k 7 15 0xada8c8a8af2fccf11e53632b75f141b1d5c4b53d6e95a6284699e62d8d5e5b5494153d5c896d8d91285414de124a5094f537668a5504264ba40926238e7296b94535d0910329cdccd4f05c9ab7135e6657ec74b17d61c7f33d5f27e52a0a0a9e8d53366ba6f29504a0b373d4166743)))) (k 5 10 0x9992b04ad334a1099ac89f37926bf29cb90ad9ea4b23)))))
(br 112 (br 97 (k 7 15 0x2566b906569a495a3a1422ce548d47526126a12b525be9335fd634ae4635c69a672b9aca49ea3e5856f5395d1847737d2633c95cd4b0a4e5349126918a9a4a8de24a1a8b52908a7a4a6423a9348d3594a3e555634a4ad4754e5553d58c242c44ee357f56ac616499aa84cab50613aad374bf6bd645191d2b53a67962b9) (br 105 (k 7 13 0x274910b6858995a52995b0448a3a33656af122b1053ad457a3e4db34c140894a12cd2d4c13293aad16a3a962a10b1aa8df95a3a13b4f5dc3723e9b56b2c578a328596d71be4b8a1ab51d1264dcacd7c78931464bc2c585268f9344998482a4a8933cb11e8ad11f959ae56a4ca325d4ab9) (br 101 (k 6 15 0x102cf4fc932346f27c458834b89d46d2935d46ad3543c91284a9422d824b83999a4ed5546a7284284e6458735dd466fafc6f84fa752e51ae42849320c9f4e89d46d82b1) (br 145 (k 4 9 0x3355a5a9552b5825097e5ca8d2b) (k 7 15 0x354b55793ad7284ad334418a6bf25ca72945f94e509ba5c93a2fdae932366694e5296237d7e5a88db3cbf5ca569b0cf455824e892a964bb055a35d6a4d81cd336b873a191ecf45456a4d7e5099a5c8ad304a111ebf2e616a3))))) (br 132 (k 7 15 0x11f4a4a12e42ecbf99ae2ac94a8f8d346e3a949554a51f1f562cb2664e9355648d2667a8f8a1cf652d70bb46ae2ac8b9525022ed3252a3a4763e2e4a9cf652cd094d8576449620d3659aeb7aec5d99669ccc91c7eaa135a8ade99aec99a751fa4b543a8fe30481285760a5a0a9aacaeca744899b55895654d4e82257655b563e2fe815ac8d295599e899aeccb0a15d9972346e52dd) (br 144 (k 8 15 0x48ab29aa0a6ab5c4f652a49aacd24ab094156692a511b6b88d94ad75d8bb538d753d96c30b545692aac748e91a8294a5f48d695592969292a7a267055351d1032962835da5be98aa4a6a814748ea359a23aa4d45291846b9fc6bb153d6aae44f885d25ae5fa4a9e98a354cd30d6d08ead652aca0ac513f3d495729914b46e8652ee62ec9f2a6d75fd55a7955524dd354cdb18cd315150cdbeca63aa1058cbb6ea4b590acaedbb29264c561972b1) (k 8 15 0x5d92e5654f57b74b53549e9253751d27a6eaab355749298aaa9ba99ac9593c8266b2ca9aad72451d448dd4f51db4858d4fc094f3e8dd4f535a289d27ca334c99acb5c91082494e250ac24ae7ac31599e95a629355664acd06f92a3ea188dd054347ec31d9482a8b529cfa4895e8126465a866995323daea50cb679a64d52585a2b1d354286a9d1563123596ba9e4d57d23446944752658627ecb34d434ad1f8e8a7cd46f66ca692c109ead44fcb5023c8795092d489625245d926619a65191fc1a5e4d67a8109ab5d76619962d5a64ba34858de8fa65822ec7f22448d766791325644c52d2c094260cf491ab234244ad37d2d395409236d668cb4d45dc8daab9))))))
(br 79
(br 101
(k 8 13 0x48c6709320c70a766ba133348d828b11646d1f918589026aa2e66cd09310d7256884ccd232421191d828f2a7a4d8210d2366956971194255a5c956213239d85c9564eccc41c2d0e4db7c8499a232d546c33334b99d8258f6b9438a2a12872728ca6f3b2ae9ba6cabb269bd3e4653d26bb084a52ad25290c9519608559128cb356212685a949d26a829625fb35724742e696b9a46a9d3c94a365cb5d3b6489313524d5a529629d041b3c9342d5a811266bae5c2a3)
(br 85
(k 7 13 0xdf0e61cd9a33cbf8490e9d8c557ccc5ca8c08f6797653ae4ad669ae4d57d6a92962c6c12940afa1ca6a5fae45f53535d728e943216682bd73595f58a073acb351d2bd3b60c2c1ba816cd355ca824a53b60ad72b)
(br 81
(k 7 12 0x50e7647ac71b2366c99a60abc94a8a589b266b7c25a94a4ad908e29b35beb90c1335125a8d78ee96d256d568c196a7f1accf92972d724a5c86494b8315a5cccca9afecf6bac619ab985afc4ed4f6795e37d725fc8c5293a08e23668cd1d8cd50c9a9f4a619582275be14a9291c3b14c97335b217363236cf9cd7ebb)
(br 93 (br 73 (k 6 9 0x1825888d6c84eac592b91056c9825a8b9425baa126c2bc9b37e0ac523a1ed72848b94750939936bf) (br 153 (br 87 (k 4 6 0x66a4282ae494972a127641572c5) (k 8 15 0x53b64b13049089e29535273052528ca73453989ca566ad150e1ba4959d5120a5897e678b16fd16c6b9236a28c6b466e962284a71dce607e7d1fb183ea3eb9374b1a86ee11b4dca6dd919c58b91d8d79f33fbf0775cb3c9647c7d314465828dae43e98a5cafd0ecd19a35ac633eb9508336c79f6bd4e2e57e17e3fb3c673986b2fd0f0919a14d7228a8fb16b9508cd628628faaab179f53866b7489284c537cd73b)) (br 145 (k 6 14 0x48612a299a6b0d61db147727a62a369b1296ea8421c76a181fd1f66a42589cc6319c62a1d3625648ac52121ceeb92429e890ac7574f69e0ff6353d4b8fa9cacac617252d5e8a8488db350958c9ebf) (br 57 (br 95 (k 3 4 0xb594b2b13d8d83f43) (k 6 15 0x4eca626acd484b1414a7a18df19c589f4ee8fae519082d0d1f5ca6d250cdb196a2053514a928eed95c982649bea105329c9b9d8539370ba193b28294d1656dd)) (k 7 13 0x9b29e4d94caf4dc14ebed795e67c6c4d95f2b066a0a531dd724d91b5086b6294f3b1579d95f8d84c62ca69ba762e49b28494b14bf9588c50982a0a129091d53d094ec84a771b27657a9f936492b46d4f2873b18aaf1c8c94ec629731b2589d4dd3b2863593653c6eb246e6a4a54119aa7a129d8c5a1b245c8c2bf99e392768dd670663))))) (k 7 14 0x60b5caf1ae6f9625385d12d355f94c15f7358c6bac8bf37a6a630b92b55e6e94e22d7e2bdae9319e609ae3054e29cd737d26730e62fd267b15e6b94e4597e830d70e6cd1fc678d8b91cc66d8c5a9aa5898a5c99b1b578834586eae45895a58d72cd172c56f99f17262b7d1b95a6c29d9b23)))))
(br 64
(br 98
(br 108 (k 6 15 0x29c6b14d5737e77431be57ccc5393d5793337caf4ed764be56c30bb61a2c5da4c9e97649c8c668af57d771b07d4654e508975285f619ae29d371af3d54d5e23695a9ca528572d30cd579770b) (br 140 (k 6 14 0x1575153958c276b1485be47cdf5d95ea9b0c4b9ba53972565455dccc6f977232ac30cb9475be5db2ca294f56497a7e82aae9cc75455ca6e32c55ae537a98b5ae53754ec630cd7998c351646d3) (br 96 (k 5 8 0x58d551d4d7474578ea569ae8e99b291ae5794b41) (br 100 (k 7 13 0x5763d7d4744d9964f5864be9e2bdae8ed04a992f2c5254f5955c9ab710b935e96ba9629ed8457976475961e4bb2c61624ab935e969d93b0bb2eafac3474d723b5da0d6452ccbaca9e2bdae2ec9b9da3a24a8ab0cd7476835125e2eccb246beb0eb226d2330ccb2ed5b14d2fa792f8e9af292466552f2da6ea4acad64ac9965d3557246d86176531fd2f8e9af21) (br 92 (k 8 15 0x3225959182a7a3353d59652a10a1a672f33496cf652829ab8112d41672b128aa1a7e4ae5e58a7a4bd4b4949fcf4d0a64a7a4b0514296a0ab1097185a65da96737120a4163a415622c53d94d843c9855752d4952221c5d4f4cd0c38e94a790d34395e47469a94f3a517665c1469ac661a469dcb4968ceb19cd642b2d32ed4a669614963a23696a4b5926635d5f4de5692cbc2d57db6b22cd949629ed44416b2565766194b42caf2ee9e30c5a942bbb1865d64c31765784e2ba5f4f4885dca505354a56b8a8d0ca5a7e96c2e3b21) (k 5 10 0x91ce491ca432e9eac8cd488ea3c91229f235645a9426eb3448ac695abe52b123a99))))))
(br 101
(br 102
(k 5 9 0x9b5c9c22e55a60a24750b99c92995982aaa1290ac4918a335cd319e3ebb)
(br 112 (k 6 12 0x34c9d24a37a8ca508b6fa364898224c8329c9b698279893394ecf57d3f14e509bc43936df51ab427456a4acf518a350899a8d4ec302f4999eb9) (br 106 (k 3 5 0x2e448e3eaf99ebb) (br 110 (k 4 7 0x14f90a32c335ca527a94ab26494b09) (br 61 (k 0 0 0x0) (br 92 (k 5 8 0x14285194ad1f52512e1bd466bad46ba564acd74991f5d99ec1) (br 90 (k 5 12 0xd72951d23e8598628daec91af391ae8eca48ec849123a1a6ad64922475130914a92ac4a1) (br 88 (k 4 7 0x389128cc2446d4f618752b4855b4bac6612c9) (k 7 15 0xbb4640fa46a8c9360b5c3ea441ae64cf51960c249b064a3a929227d60936a723227aa33eb0c67aac6f976a10593e8f238a1235d1d8ca9447c6f33d464251d6f9a611b4ec9e1ea8c19c5767aec4cd3d84aa2a0d2c7941582ad)))))))))
(br 110
(br 93 (br 63 (k 4 6 0xa1942b9182cd26e99a864f57f33e370914ad7) (br 111 (k 4 9 0x26c2c4a1365866b52d0548509) (k 7 15 0x2aea5a873b2b69e99b230b16ca328493d5252b50e521af3357d6353d4330e431f26cb18338bc3b9264f0fcd715c1fa9c5aa5e66424b9334d7a59364251952676066afaa0d8d6761e8b2952d4995cbc949722449b2e4d78c9211ac5d3361226c9d649b2cf))) (k 7 12 0xb929c1ec3391e67a2d2b9989fcec64ccd2b4b8a52d44d97294a32b1212cd485be45466a433f5bc8f1aecf8db0c6799a2e483274a52b4a74d9266bc2c25d1b42c83b89210cfa099b0942eaa112b96b86bca656ab))
(br 107
(br 85 (k 3 6 0x872bc47b3c6b1d509) (br 97 (k 6 13 0x8f91e67a8d6f0c156a3222d425cccc734ac295b24e85aa524ca8d0936479484b967c6c4ac9e2b4be49b4c1f438a7499295825095a4bd5f47ccf5c96abb) (br 93 (k 6 15 0x1329494abf883448ca3892956852cce3292b0456a0a4694a2848d4959ab90a128d728da12b514649522368ea4299a20c51ae525528a524d421f4a11c4894cb648484e91a52cce32d5) (br 77 (k 5 9 0x192ad3853b0af64cac2bd92a5c2cd5031ab4d58db3ca5) (k 7 15 0x998a48e241b24d933448ae5a6af0d35783eabcad5c94267a4c304b52e46ba58f65784954956b2499284d32943e9124c94284ad413512418e268d85555915fc71568cf2649d92b044259e8ab341f582389a66699244942d90af6cae636a3)))))
(br 86
(br 112 (k 7 15 0x1254d4856493b1ed0b5a9722970b6090b66a8c8b15e42d1f669729b4ac668a367c6c19e3f94e5ca6c8b2674b46d0b518b93060a0659a8ea42b24498fe519164dd2953ad4d619e1ae16a322c9eaa28f93794a6d9ad32529e857b344d91ea31a66b67a3e2733d236a3498a334d4ec3) (br 102 (k 6 15 0x1e43d05dad46508b459496282a7a928bb22692b9284a4858a6c89264a12bda62c54961b24c126a9c95b4a67a9b9724a53d2c6da4769309) (k 6 12 0x2ad0b052a0c7f5892682946bb0b184a528cb4c52cb94ec5c94b84c6d469584753d2313a5894e5ccec9b4ac4994e58c6d86454c327ab6a33092531d2e5a62b2a31e53b15e3ec744954658ae616c9)))
(br 80
(br 92 (k 6 15 0x4994ed337ca5a16959065da3a58a0a3692f176b11194ed0b5dc151a162bb42cdf23cc352b641dd255da16589b2cd0b14287d3364ac92563d936d5) (k 6 15 0x51b0c82946af34c848fa3a93b21c351f51d4243f1253ac92c4b529685916959926c93b4ad86e115e5ab54ab))
(br 77
(br 92 (br 71 (k 2 2 0x354cf) (br 143 (k 5 9 0x8eb4d2342c21d768eb3442daa9290ac9252a4a7a6494a6acacc311d20cc969a16e1) (br 35 (k 4 9 0xc96792658b4c69b7cab28cc3) (br 26 (k 4 6 0xcf20cc91b4a50bb33d2b42e86d5) (br 197 (k 4 9 0x3353b46686bb474465aa42a4ac930c166532b) (k 5 15 0xbb10c8912c7b66abc6f1fc3259acf4fc67a7e8d294c30cf4299215ebb286cf6694a2c5aa59)))))) (k 4 9 0x7d57a3a84b24a5192b130ce1))
(br 71 (k 5 14 0xb933c929468c92b1ed72c322c6f9064b9823d828c531b4635c9063eb254e6a99e45c2cab) (br 92 (br 143 (k 7 15 0x64922a714e2b0735392c831ec42c7b0ec836f9a6a307d2d52b1eda651a4ccf0df9d8966989737e56c30a36c99e6f99221cb1244976a91a0c66f9b2609863da8c6c9aa67a94933b84665e9ea0a90a46d5304c317d90a0ad313d6aa6ac94954ebb11d4ad9aab) (br 179 (k 6 13 0x7f37d76a50734b906b124420d76990fa3d96a4cb3c354b133c8d225064cabc37d766487637caf32506a31be588be67b0cab1866795647) (k 7 15 0x11b2ac1eda6619565f156618a391c9455ceccd26667a568d95e3d8a737cb133d862362bc7f4be56d34993d1ed5b30d1b4ed4637cc129cd533e165154f14a5190a5a8c95387f2bc462d4b35125ea799e6fced765583faeccf2bcab17c4766d0c3251d4ad7d335a64ad8624aa75d8cd558c319295afa8cb4c53aecab1a84a4bebe99a9eb4c67962c31b29ea4abb2c88f8b))) (k 7 13 0x35460a3e67b6469b2464b84848c1325c2176d930ccf2569cac4b527684b24a2b549599261b84fb3d03e93a8fb0d922568db0ca347db270c94176b5a3a55b4ccf609622c2b7d5525648a292184aec4bd215d962a5475ab19))))))))))
(br 54
(br 69
(br 98 (k 5 14 0x23d4b194a407591ab2c394a32b10b19ae5da958917475354b18ca8294b048d8ea949aad9) (br 106 (k 3 5 0x9d9c284b746999719) (br 108 (k 5 12 0x15e9b91e4ea3abf3349733c9d92999a464ce6ebb11e5094a6bb0cd3) (br 112 (k 5 9 0x274b12945f95e52962a11861fcca32cc38d91e30cc14eab46591e5f9824b8b14e94224d5edd) (br 110 (k 5 15 0x24699a7f459aab3296191b2ad9a9dac4991ae35e52a0b051919709) (k 6 10 0x13255986a1424284d24c8ea284cb468fac10a11af1960a12a50bb475095052941582ad11928494a36ad2ad9ab1))))))
(br 81 (k 6 13 0x30c936b9a653996c1284991961746f2959ab108c942b12659a52ae430d5a6b9962146515485a9572c9186609ae59cd71bd96e1) (br 93 (br 111 (k 2 3 0xc35151d) (k 8 15 0x30e4685dbc61a5c670b162d723068a56e5248daa34d9f48c6992691d2c85a4763a785ca8b3346c61c8ede34cc3296ada8661d3ebe4f0d348d338fb0e354d32751b4b8cebf861a96192875ca432342d1b4cede2966bb4c8356ccb4ad4330d1baf8fc1aeb92ac9d0fc66d16665169628363958a8a67194e6772f04bd657235676498ad8e84bb4d9a4d89b24dae7f055a34891f4ad2449d5c9266e8d96b893658b924536cf)) (k 7 15 0x186335567305399e736191e49956c1186d91b267062b0d9a30db2971567f066a12c10c58d8d64db0d4e12e32b34794155a32465c244b942e130d6225637a5c4b33c8321c7b32c48a3a5698a95a6cc35c8ad30cb91726ac752b35d56d30b1162b9618c34ad36334c512b4d90e61ae5a613aad314b12e596df))))
(br 49
(br 69
(br 145 (k 6 14 0x996c92b609be679aa629361cd1b3559abb24ca59be8db2c6f95e6797e2b4cb609b2a312b32d4e5d8cd5698ad3) (br 154 (k 6 9 0x35c56aab1d0dda2ab2a7ca46ba3b214e451a664d89d47ccf6194b69b84285825696223d29669ab09) (br 73 (k 5 9 0xc553c328ae39956d70d346db262a428cc746999e65983090e62b8ca4ea36e1) (br 172 (k 6 15 0x19a5f8ca42a649d2c46b95ac136458b148c8bb176c332dba62974609ba848dd2b5b22b4dd70854608e1176ba13a5da48c5196dd9089c5f9a634d7662986679564b09b25caf85946699966f) (k 5 10 0x619565da84891423a912c11ba99274265b260b1418aaf33cb185946659a66f)))))
(br 145
(k 6 14 0xf6b921c2e5621fce643a9e6faeccf0fea732c6f996a304eae4a15d95a6098a539973b0a765b84172cf5d9469b)
(br 55
(k 5 9 0x659ae56865d2d1b2373f53b4c53849ae596a31364790b32d46df06b54da697)
(br 100
(br 101 (k 3 4 0x126df17ccf) (k 6 15 0x19a4b1ac5b42d4e4190e0e13369f0b1cc6b4ad2ed323c6fa6c37ca785a8c6693647e3a8491f9d90b56d434ee9e2e4c56f99ebb0b98faa61785dae5be2f8e65bd1ec3))
(br 154 (k 6 11 0x30466a8421c512350560ab411f554945d66ac4828539964da34959221cac50566ae490982dd252a4a8234d5584b5437d8651926659a6e1) (br 73 (k 6 14 0xc1464d90c5374fea78c58f88da56d32acbe478ab2ed9e65ae49b17635a16659324d95651b5c659625c9bb091a66b982678cf19ca337d96e1) (br 37 (k 5 8 0x6a986468844d99e558eb29504e1176419964d8a76199e304894255759) (br 172 (br 19 (k 5 8 0x30ccf2acb8a9ab11564e9365394627489424d95d9625d) (br 10 (k 4 7 0x828c5374bab90ba4c91ac1424e1) (br 46 (k 5 15 0xc34a4999091ac8b02b09bab91066bb0509176d938441976b1) (k 6 11 0x28ca730c2b5b27b33cab14461a165594699186e10c2ab4912ec8322955454c52c8b93164217665e1521b2a9ab1)))) (k 5 7 0x2e4ab146c11824e890a34ab50aec51b2c94a826c982c5)))))))))
(br 44
(br 69
(br 96 (br 106 (k 4 6 0x23b2136452a46bb13342d2b48d4ed3) (br 71 (k 3 6 0xa52c4994ad2315ac3) (br 141 (k 5 8 0xa733cd71ae5f94e50a8c5f99eafb2c3fabe67aec24e7e5799ec3) (k 6 15 0x284d342cd72fc3e94a23e9fa5e3795ea5414e130c9932d14284d75296a62d84564915153b82a1232ccf30e3a314dd4c8a73154a58a7466a76578a52661242e3b37)))) (k 8 15 0x4f64648d0bac8ba4f66acd24ca2a9e5c59aac8acb754f2d66ac30a530d9a5a98a6aa3a0bb9b89194a36479aacd11b6e98ac3588b13553321142474996295a252cd23c9d589aa0ad4a56248b0c49aedbb191425d99614ea11e44ca259a225296ac24618509aec334ccb39ac230ccb1ae65b4c37ab249c2e52126c333ccb8d8c342d1e14b0b48cd332daae10579629314c835f92e6796b0a739a94831aea7a129313d4dd1b52909949626ac8d7612691afd4614a6baecad28cb133da628c9d2c44f479334b16e8d75098aa50a1275ba62c8d86d9))
(br 93 (br 63 (k 4 4 0x33c56a34d51aa66a76b1) (br 111 (k 4 8 0x2b290ae4374c534e8a32473acb0d3b1ab09) (br 103 (k 4 7 0x2aa0a9d1ae932b47b1929b) (k 7 15 0x14356c61c8cb1c2c61cec6ca6a217214e4d94257250d5b163234ac49948a521c932c529398d34e87350cd348dab1f1635c8e60c92c52d4149e17ae45c9267312729276661cc9da5882962b95153735676282949936352e572f)))) (br 105 (br 81 (k 4 7 0x46c43c2d1f1728d8ae4e9bc5cb7c4d8d67f) (k 7 15 0x284ad2c46b15a6a99a62962162259fc628de935ca6c7b15a10a829aab92744e572c51c2b14db3c2b4b149b2c24d7260a0c2c4df49a1c47ccf2568de7c9e4d88db349b38485936b99f8358564d9974b4cd1bb785b11a4b3fa9c12d2b20c7b32c588d24291a3da6d7212c9b8d8cd26cc1328b926d3a2c4e697053ca52315d362c691a6d7239849cfccf8d91f37e56c3)) (k 7 12 0x1ae9b48c2e5925894e2e4895a82792e3fa9c67669820deafb347f8d9aea30f64d9291ba4da3c58ae5be2d92b16ce609aad284a71ec5b26d461b24f0ae3997c24d463392e8f33e36c30679cc678d8908d666a973f53c6f4b85aa4c8326dbe15a8cb24b90ca5cb355f3054f1bd46cb))))
(br 39
(br 69
(br 98 (k 5 9 0x364c12c42c6526a8c347dc424e521a7374a48f355b232cd38cd744754248d822bd6321) (br 106 (k 4 7 0x5553d374cb48c8c8cb91aec29d42d3) (br 108 (k 6 11 0x284a75b43897685b74ad464284dd29e8a568a128ca72b6522ed0b34e6e47d7461a561aebf8588dac29ba533330d7669d2435e4a38a32448bb6e846d37918ae41926bb34d5a2ed4e45) (br 110 (k 6 14 0xb11ec8733c2766615ea7c8c9c9af5912e524a4974fe3e8a899294af67b0c568ad65a569309333d871b024d8666ac48935e521af29225822c632142a51432984aec35dc30b) (br 112 (k 6 10 0xb129ccb0b1295964797e539f45f9ae8910b28d7e538b129cbf65a849aa9230c99328c129cd7292c34e8b18d88fb0c7b2951ead) (br 90 (k 4 7 0x23cb112b6599e5f8c36b95ac1) (k 6 15 0x7d20c8f2fca74e99a24c9d4491946b0435cdf34d1a61926a12641f48f29d09464659aea160a94294c324d0523582ad2323351219d424791911ecd5697eb1)))))))
(br 101 (k 6 14 0x274731631b354294c34b8f6439214152b4994f3353b48d3333d762ed467d29e67d9c5d9266191c649aa669622b5c2619ac2757260962c5146d7) (br 105 (br 107 (k 1 1 0xbb) (k 7 15 0x4acbb18670c947146447cdf95a363d8b527576b384b19cbba18bb23ae42563d9771f11d72830b1669c23252b5ca2485a36358c35d90b4ad1b1ec5aaed72a10d62d8f64199a17d2e5d946146c1334c961ab446c7b4acbb5c92b2ed0ea291b618972844b1bd9ac5)) (k 8 15 0x964acd62da763d99e41b7c3da7695a5c29e762873b398a725ca6053b54d733ec73b418d714a4e942539ae7314e6626a25e663267695ae4570c9509625390e734a5860fea7284ad314c391aec6c8cd314d95399e0ad679fd771b0a1212dd1b2c526695b257630dbe2e4c56794e9306294f4320c3f9bf3324d770b1722c493365862b45cb34c337c9db25762e5422ec91b248d976d93854e2e47f304bb11b174d929576c3325aea3))))
(br 34
(br 69 (k 8 15 0x90b14d5374b48c5584893744b99aad948dd1c46b95e892b6921bad7334c3476421af334ed238cb041baa7ab2608c8af2aca9edd9ab0c9ab36522ec8311e559ab718c846dba60b0ccd90ac42651923e94ab5826a88fb0479265bb090bf5893a6b94a264b12964a448a320cd313ac356860b2c918962eab2c31070b6eb84274b1928e28c9122fcd746ccd24641926bb34d5a294d714a4baed0b6e8a30735dc7d4e126bb34cc35c58ad9) (br 98 (br 144 (k 5 15 0x9b69a37054a4d5488d3b18df8e9ae37d76b91966f9768e9866bb2455b04aca9e3a99ab1) (k 7 14 0x58aa29ea3ab927a35ac22e53b58b2464ac258c6494b0485986d90d32d4df2ec6692e5dca57237c619ae359aad31fcbb649826cdc421c5d5d46b4bd3d22ab133652584c12c632a0eb45c992609b22c53d4765219a8a9566ab4d634cc30d928c9b236572df1fcbbb8e642457294a824bd9230db24a541365835d)) (br 92 (br 71 (k 3 3 0x28c97186df) (br 107 (k 4 6 0x24d1b2ac61c5e1f8cd67aeca3) (k 7 15 0x13661b7d5f53d2f1055d98655b3c26cab6783f9f0c326d376fabea78de97a7e1bcbb17685b7d2f33c474312643956174cd4b8ce6f8df5d8bb19d2f519f430cab1cc4da56858f6419863707da62563db4c1eda69b30cab4b8cf338dd2c4d536458b24cd10bb7b0e3383c25c8521c91618e62187c24ccecf5d8c3242bb6f8a5324cd3043d9bd471f))) (k 7 15 0x18651976559627d0d348d4f192326b9c461962831198e9c22adae8923c388b18ca6c7085d9ae51b0512294b1384cd92870c94b5328e235e32cb0a3658a3618b11634b4bd0521d825a8912d282a32b12659a13653b4c9332cc30751be524793aa34bc61ac44c92e47b3592192a32c487335b2ad1b2608c1364e6236c342c61aaccb4b8fe15ac32d5be236c34eccd224d719266c24d91ae3fb0576dd))))
(br 29
(br 69
(br 154 (k 6 13 0x141609f471374ad1e4894e45a9822347956913292723c91292c842ed963897e4e4a7aedba4a53b3855ab12921966b9c33334e7b09) (k 7 15 0x931ba56b844c95ac110b6e98a56b642fc79335bb0915a629aa6cc645041854a4495e46d85b22b61247420af24495b29585511134142435e66ada471960857b74892b5c35d0fa6e99a948a0933595ac4ca4c6f0fa5391e56a958213a4cb5c5299a6093add19aad29db217f0b28ccb34c56b0dc349069a4661aec8314ad7475823153229edd334af424c55889cb7489495c321))
(br 144
(br 107 (k 4 7 0x34ccd2d4a528cab07f34d72bb) (br 142 (k 4 6 0x2863e91eb955464982c5) (k 6 15 0x2ec70a2465495190cd354df5d906246bb42d92b9232286c90c920da6679465597661c7d729b216558f68f10953ccd5d91b61956dd0c32e5925db2c186c9304bbac9392ed9ac5)))
(br 154 (k 7 12 0x304d53347922434d33a88c360ac22e4cd35e52c917295a8ab10a321d4b4bd926694f3353b51563390d23c8c3649ba6a91258d0434c7932466b055a27a35b2cd5448b13053d5c86bb04792e4d5a4c248d8fe5189da56cb6f93350c569af1b4ada6e1) (br 164 (k 7 14 0x448a2389ae6e95ac9424d905535449274cd38ae432e821fd4e32e562ac9328da6c1186335a651b84324d51928498441a88c93649b32cad38861b2509366822aca334ccb6091b25cdf19ad328dc21d172848155726595ac917265b54d938899324d52885db250936682354d9b0843aecd31fca3608df1fc2b60a4d99ad328dc231) (br 174 (br 112 (k 4 8 0x2d4c132c5191b4a6f2c8ab453ae465a24dd) (br 96 (k 5 8 0x296794bca0c14cd21c5c95a47996a30f297a0a6690e23d4609) (k 6 15 0x2e4892aca3294b52328485a94a42a12b91952923cd50848c9125698a31648a5264ad6cd4430d1d35d92849b341))) (k 6 11 0x1cc6708326c9361996df1fc4994e2b4b133536d32ac559264d94ebb0ab26ca73f8ad6f89b35d1ea3))))))
(br 24
(br 69
(br 108 (br 164 (k 5 12 0x1948f2757e6e9aa67c2c4ce36beac2949aabb02e8823c99aa524d59275ba5fb0cd3) (br 194 (k 5 9 0x69cdd2915b1b176579ae2c57e539cc295868f3549d) (br 204 (k 5 7 0x33c52962c328cd31aabb11d328a739a52479ab5d) (k 6 15 0xaca828e9944c94e51ca45294e7323cd50dd2851935cc561a1651976464c5948dd2b636479ab7126e2665229ce6479aa22aacca439d14425296ea7a56c6c8f356e3ad)))) (k 8 15 0x334d53143159a1768db74c5618cd35cd5475421ae6a906a14cc8430ccd4765224b29252dd2b6b24c8bf28cb13351215a874bcbf28c9922432cd328dae66a3a61ca6920d348d76339963ab34519a665b5c65b0c62c7642c119a8e959619764cd96ad8dd304d591a77191325094a3355a3356214256b356a504c14a4996e8dd6ac244e494c9555524fa494e2334cb30c9d2c5422d45893ac332c60c2dba42c61a3d1b2755ae1))
(br 93 (br 111 (k 4 11 0x28cb150ca1649b262ae462a3b29274d5) (k 7 15 0x41926a5a66671076f10613b3348d0bb788324cce2aca31ac2b14c2e4c92766691a176f13b871565199c3f1f085dbd9f8fd3c69a6697883c392334d1bbf987af92342d334bede20c97a6cce19d6fa78fc1746b2c4a38498a1aca34be3a356762948d3546b6b9fc498f6558ad32d5519ad71aede1825d334b11af0e1622e8fab91acdd35cfe20c7b182ab15656a4ccecf)) (br 111 (k 6 15 0x62abaa9a86b92b5a69d87f95a6d230c52d526cb0b13657239b0c1ac9b1ed868f18615a6cc2d3b30d231ed722e596a3) (br 81 (k 5 11 0xd709b1ada66b982559fd2f093619b26ba3ccb1966f) (br 105 (br 85 (k 4 5 0x3397c6bcfc8e8cecf18a7f) (br 97 (k 3 5 0x19e9b1cc67c6d2b) (k 6 15 0x12c828f258cad1b0ac6f1ac5c9622b4b13f8932f8b137a6c7b15a314b14db3c5c9626b9828306f49b2c1bede49a1c1734b4cd1b47ede29eb1b349b514e19f8e1424fea7))) (k 5 9 0x304e1364619964d95632c9b669b267182429222ad3a30db2730cf4d9567f))))))
(br 144
(br 19 (k 7 15 0xcb1ae418c3334cf1b2365b1567f091a6d1b42d726b996618d75583aa3ab19073f07d4ed328c699964998647946df14bb7b3e34cd531469b351d3f88fae49b35ccb67a5e6faec334c3509124c86aa84894956a176cd2bcc32fd62216a1464b19be5da3658d9aa7ac5ba26691a84b162832d770916346d5348f1665b34c32a6a5a369f95ed718b1d6093d1966195edd495c28b) (br 14 (br 69 (k 6 12 0x2b28294ac111294b345098b1d19a4a63ad5142990d591c649ea3227aa56e9ab0908db74c561a123159ab127a30d1b6ea4ae1) (k 7 15 0xc92ec70a2525464559862ecc32ae8630cbb2acfa21682aecab30e3eb923c0d32091c66de4c3153699565d9871f23d723ea6c2e5926f9aaa118261976d70c92aeb2172d348cbba794342e3a176b96185dae5ae34cbb46cc392b144cd1b5d91b61a46dd0e135d094767eb794b48e9e518d73797646cbb678b9315becb)) (br 69 (k 6 15 0x4488f2ae72356323153258cbb50b341768cb74d3b196aa78ab46d9a4c91b32d82c318a2b329414a5608cb6a8a14ca32d7161509aa30d8b1d292588d79ea324a5ba6ac244e67a30d1b6ea4ae1) (br 101 (k 5 12 0x35aa699a173f5bca5a474f28c9f92ea79ae6f2ec8d976cf1c284a3adf) (br 110 (k 4 6 0x37c336668daec8db0c2857723) (k 7 15 0x2ec70a24651c525187191566183f9becf177291570b4f686474c92ecfa2ecab30e3eb923c2374330c52d53699465597661c7c8f5ca6c47467668b9649be14e8ea36358f64db4cab6aa844e555186c92eeb2216d348cc32ee9e2acc32ed9a182d32acbb1a65dc6cc38eb1426cbb2ada66187f33cbb1be362ee16d7))))))
(br 154
(k 8 14 0x19f5bc9bade6ad2d330c95c9ba2c4c1244c96693d565ae19ac1354b13768a48d43a7ca449549375722be48edeb95f442eb36123ca7ca5933914f325ae30cddac8a13563aa2a721929cb0d63411be4d8fe518c35ac67abe9ba9ecb26ede4cd439f8c335c7f33e362d74332d330c333d5a8e9af1b12653cada6e10bb19acf568c119a65d55a95fcd72aa6bb84c99e92f3353d5c89eb04e13569309186a78914ad9a5a9aa53cb0aab1d5144ad5f4f53f6b8ad1aedda2a9f2960a722b4bf334df16246d2b2bdba5f9ae4e55ac324639a6c4e91ea30b530d4244a4a56b4dc22665d9a650d24a8a52ad0cd3866669cf6128b)
(br 164
(br 19
(k 8 15 0x2de7352c7f19ad30ba64926bb28c5d9726e996df29642da647ca31bc8f4bc7f9990bb790938636374cb6fd74658cd28da628ccd4563628d2f5d8bb1463c99ab9374cb6fe64699564ed8634cab859973f0ab23c9b398b63f8a732c9330cab698cb30c8f6f8679363fb352f1ad0524d7629c56b7d4f4bc6f23d46090ad52a3a16a60c2ca332cd330dc25149d23e721bc2fc737094697a4d59948792fc69b845fb049bb34d5848c1354d38c85f9aa67c2ccd4ac2fe6641926bb34c294af2edba5fb0db28b)
(br 14 (br 69 (k 6 11 0x125474659873d176698bf61b645696a6e99b390dd2d52f49afaacca4b58e1266b21d4993852611e7d32ca12b54ac10dd5295a5a982668d370a3a32cd36ac2424d86659a719) (k 7 15 0x274ab15633cab30e86414d5bc89334ccf2acc38f861a5e43946e1244fab91568f052b24d53348f5ca6c6197669956a113346d2e34d3b1b31b42e7e294ab3f842696d330c508d6aac6edea71a661a16558935db5c46d86858c15588db0c935db74384c1244fa32529464e1358bb28dae326aacb)) (br 69 (k 6 14 0xad4ae4aa0a7a8eb84a9ac3390de384b537526306b26aca411e4ea3abf354cf85a5625e8fccc935d9a623ca12fd86d90bb35d42384cd3655a2edba6ac2499986659a719) (br 101 (k 5 8 0x1be67a7e7d0e1504fb791be6694682d5451b5c212ad374a5709aa6b) (br 110 (k 4 5 0x12621aec99a7e9da36c3) (br 86 (k 3 5 0x61b84cd30451986c9) (br 107 (k 4 5 0x28cc10e6c314a6aaecab) (k 6 15 0x4f4714640e2489c2656746a99a4edb44da18669c491304e18f891384fab914e4ccd35d94649956891568f030d92479c491385728ca6c8e9764899217c6f1fd4ea1))))))))
(k 7 15 0xc52d464a122d485294d55c9b236483510ad6c88f648ad848a3265726aa4435592849b3410bb34d723365235e8242db2366121acab8ca848d91b4ac5b698ad4ad56334875d85f33d9623ccb51b043657226912508b94bd5a6eb8424ccd48d599494a0915068a509956114e73142b0ca48f355b22244d28465b7447ab5c237452ab53d848d32eccb56c3991e94c8e328b)))))))))))))))
  · exact (br 101
(br 145 (k 7 13 0x28284aec7f28cdf1be4594e2ec9722cdf629355067a30616314c999a1c84a3abe8c1315fe8d8bb2c4c55c91b54cb91f8ff31dc4588ff648ff669474cdaa6ed34988dd4c61214cdf5cb3c28e9e6f8a753cdf6693622d1b37dfe3761329) (br 153 (br 107 (k 6 11 0x14a335721e4cd549565ed839fa3e9716e4f1526698224c4b54e7e2a73fd799e8f9fc6097255a8c6096e8b) (br 67 (k 6 11 0x334e109cae6b22e54970a122d70b98929a7e4c528a585ad694a829ade4649c242e628490ba796c20dc2b1a632b) (k 7 15 0x2e28fde6b22dae56d05328eb2b6b343568ea682dae51b85cc42ee8294c2482a16a684b9488faaa51a7a23708e13553746e6230447cfecd05311aeca35ca1363252a69aa4dcd54a5c23553798a1216ca337cbb5c867905c984e2dae531424974f10958cc53384eb85310d68db35091524e90960956aae2d2e1aa8dcc4316a63d886cd4582968fd660a9aadaa6a52b1a9eb9236a7ac64b98245b3494c25765f))) (br 149 (k 6 13 0x2ed374fdfe2593655dae9314b29cbb37dfe259af730305fe4d94b415ad76ab9415ae7e22c31a9d418d90763282abad69292e3fdbf53) (br 133 (k 6 10 0x11b2eca30c18d9465da7f4105cb355151976abd3c8d946a797725126a705353e7e151a9cfd464195349ae6df) (br 169 (k 5 10 0x6aa2c8fa8ecd274331164ea4ca0a4a37b0ea325c45b0e37a1241547928c54a6831b1266790edf) (k 7 15 0x18755d8328e12e36a7a5c26cff92a824591f84a9ebb12e94897c1cfc409fedf27e8f8ffa38d78da8c28dfe2f9ae1c2933fd2935e37730fe4b91651ae6835ac3fd1622d3a6694750576505464dd311477f9ae70d0494a6e98c2451cff4c4cd31a9e3763))))))
(br 133
(br 81 (k 6 12 0x224951c2329f652c58964389539956cd14a08c3ea36536ec495624a9128320a4a96b432a59a3348323d82b90998965aae6c6172cd325febf) (br 93 (k 7 15 0x11b50916cd132589510b54c8f71b2bd9a38ae4494a766b049324629a8699926bf2529c93246cc12bd7233ab893c5d64b14629623157255b7c62c535c8e214d124a936cf1514b4c15c83068630666cd26e524e95921d56dd) (k 8 15 0x314a5608b9dfd495496ad737c6b97eb68733fd4e2051b3fe4acd05318d7e53b84409734ac50d8e520ea52ccd4b285ae70b74305c257814d8254a5c5b9c28b0deb18fa45abdae314e12bcdd6f97e930608b6976b97e0ff53b349fafca10811959a529c2dd45a0c1cd3f10cb519c7f8d8e13346320d23458cf2a45ca4a4ab14a1a8e20e36d7579312d4ff2e4e1324cf05ba8a7e968ce2e54937486a5d0c5c91e7f98c6e85cd4d8a679cc831ba936fa6c2fcd7988d7314255725f95e6b98a39aca3a18a6095f5906690b5962cc4d71071d2e8504a75337c53a826fd0c5659ac5a627090e579af3318283408669be3cae5313051d9a860ccc5fa0dfeab)))
(br 145
(k 7 15 0xc92fc16eaec38cecd2d462abc295925496a1735a92a9ab3572252a1424b927a8cb257e2e5821731d2947f94a539728eb258a253375fc3fa9c4ca1258a549b0cd2449b4c919a6a52bf2524cae5aa1729695e45b148c92a5cb55be50c9526c6b67840aba4394e6f96ab914e5a972cd2524ccdf52cd65459352d3652e87096eaec608b7304bb2e4af6e8733fd7ea3)
(br 149
(br 93 (k 7 15 0x8eae5554f4539365f8a12e63ac911d5c85cccc9b9731d64b14a591db194999cc4538278fea70f6b55aca3ad7b364c1fd4f8339a4a51ca51f4b1ad4a3d756ba1860c145f9ff291ff4799b34b99337fa62df12999a4ab5a8edd) (k 6 13 0xa735cb72d4af0b0b628ab1502b582feef475b481708458b957ddc5c9c36d6b89f95ea5a666fd1e621bea7275153146320e3a08b53b3466afcd713366b14837faac5f95e93))
(br 93
(br 161 (k 7 15 0x11f6ac24b51029923ea72ae0f8cebf14ea0b04205325396aa0b145ca9253b245a936a0b3c0ab6a94a62a53595aca3a3ea5a9f4d1aa64d8ab399f05296a7cd57253c3f92ea7b04ab8ff632b25194d2c6da0f92f1b1355c94a4a94262932af6694d4a46ad0535848c529c2e54929daa6698addd1d6b5366333) (br 165 (k 6 12 0x62dbb26ccd137a8a3f7333c67a4ca318a3ea3e5651f0c1cf99f47535356694d5045cb3d1f84867ae5511aa679bf475ad4d9893d23eb9324c518284916cd19296b7dfe4d69f33) (br 153 (br 53 (k 5 11 0xc911238b04b52c427acd4c57ea12544f6924ab54df132648ee9eb1460916578bf5352947e12dd) (br 41 (k 7 15 0x1fe9adad4f2aea7ad79b09ba3282b54cd37cc95c8b937ccf4a8df22542334c9167da9779bb557e4144649eaaa0b4725b294f5416283e98a50ae4cd29a94a3f096ee2c1056ade4a930572508b9182cd5f8cd628bf314b92bca9648af6f8316b2b926acd5adbb73) (k 8 15 0x2a2354c933cdfa3a7aa6ae437d727728429a7d37d725352928e12668cd37ceedd1711a49e0e7475dd1f3faae6fa9c3fcc6425313992651afc2659a5a9aa64882a32cd11a408fad537cc91aaa95c85c96a609be5b4a8b92a4c1324df538b91ab311825cb358a14e6fa9eb9182cd0faa6a5217264d1c8e8fc25ba3b2364e9823758a64949325fe6f84f55c5fc6d6307f4c87f53b048b668b90cd265725f12c8d5794d292d537e6373))) (k 6 12 0x1925c97e318ec31a6cb58c633136431425f98a6799ae994c6498a9ba3f731095c98a4259267a4ca3))))
(br 81 (k 5 8 0x4e96ad71825496acf09567a52cd12544b24b11ae4d5252c59ab9) (br 73 (k 3 4 0x2d4671fcaf) (k 7 15 0x2fcb923eb38bf35cc535ccc6294e636ec25299a3e7325caf669c2275aea9dcc33cb11fd72508acb5d314745ca6f476297e27ee39cc7f53d0c55ea647e869f8c54fca714f6367ce629cfe338c52c4a75a862b3ca9a867f1ad5e9b1725493a709ae578fe19a42a9c7f2bd368318ac994e29c7fb9b7641862d4c6320d368b))))))))
  · exact (br 74
(br 112
(br 101 (br 148 (k 5 11 0x2a66250a3ebf64430d53674f4989428fb349994e9d19a9e8d7afa3ed3) (br 92 (k 4 6 0x99a4c1fcd36fc2c92ac49d) (k 7 15 0xb12b461a744e8f256b7c53a163fb34c10df33662304b237d338f9ae892364f5154d51db0931c895d5acc346c8fcccdfc493d4770223f3343d1b37ee22373d5151d4d7724d51d26685a2b316044996371cc91b30cdfb493d42e82a90df8f88d998a59a66fc7c8fa25259ea1749))) (br 105 (k 7 14 0x5a4d9252b49b33112966a0aa5d246c929524b24a5493acf418d8166c752451eaa8fb250cd94866d24d2526d22ad124c9b2ad099569aa589b24494a14a3ea9c8966a6c2c5865a8992d59a52a8430d4b2155a5794a6c9820f29d5ab5c1ccb526458c953321702494b5c9a9624cd9ae87f275beb9) (br 133 (k 6 13 0x1cc5f95a5396a5ca4ca09728314e5c9ae4f8af093329aa8b5f8f624c9f41957330ff27e677b0b92d4cd57d5c24d825c89319c8b5f9573f0b90ccab48d7e6c96a6684195647afd16df) (br 85 (k 5 10 0x9aac5be54afc5793ad70b12bdbeb92d41e442aa4df4e95e3594ec3116cd) (k 7 15 0x141495b2bf3749d2d4ad334b735c8f91519b331737b13a13aa735d52669ce1e334588935f9ae335ba738d8549829315256ac4cd15aa488fd2437a1e97b5ca154a741527323d7ed94582a48539ab647ac49327a258d61da5258d1e4093aa7115398ca4eb74ad578d92e4ad6fb0c538d6a38d947e1e275bf23)))))
(br 108
(br 105 (k 6 13 0x4154ec32449d1869b2c4a298aaf15ea12b4618fa92ae42bcbb30e8269d9163d4794b5c52932304632e5aa42e82175a11732351e5331) (br 133 (k 6 12 0x1235799a7fafc9735c2e4d598a928a8ff1ff3394a4a82899a94d75a477a0aec94a82ab8d5504bf6fa7e9b0ad579765c929504d55f93258a0a93) (br 97 (k 7 15 0x8f3110f46c699896246d694ca8a23731375555856996a2b4d6243a8bac493349052cf452cc63643e4692d0423887aae999cd912fcb18e24eecd2608ebd8e657c6dfea396355c9dc3e47291421748f48ae23893213a8b43d25a09635142bcbb8dbfe5305) (br 93 (br 130 (k 4 5 0x13b294b9252a0a4ad72c24f682ff) (br 146 (k 3 5 0x6b99a99294b1) (k 7 15 0x4b4691d4a8a654507fa9e7a62972a4b5448d476f9fe4ca66b1246b09625ca1e8d8a6dcd71155a6a25ab310263234ca9a99abf3d7fa8a4f545546766ba1f411fe2989da8a7fa62abc8d0fae91b35d0fa094799ca44ce5315))) (k 3 6 0x14e92afcd7334b9)))))
(br 160 (k 7 13 0xc3156cb48c99246d520a4cad48d932b4a46a3a1630cd30bb98a76d53fe52b12b430cd78da46dd2aa3ba92b4a7a4f57e47494a7e5dbfca565899aec43e7aa9a4dae3fdba35cff0d74f4ddb1aec972bc3fd973f8590f176d7375861ae61a6498a3b4928a61a3a58ca46ba25a6c1) (br 164 (k 6 12 0x5bb0c8b26d4e3f912cd2d424b295d899449474cd0b24d296a93ab937451d0b9a91b34daa4f4be90bb9a6f5d1a65396a61e1c43d0b356eac197f330b56b9a634cde9ac9652c1) (br 168 (k 7 12 0x4cb55694d4989966aca430e7612ec34ce8a7fb748ea6a132bf16d1fd6a9299c5aa634394899624910df5a6969788166c74b12868e881baa5e34d322653350d9a58ca58a0aea66bb2bccd98a646f030c743d2457662b7daab9312b4972224992e4b530d5d8e9629a8ad5b4dd2d2a726465ad466b0eaeb0ca3acec3a1e9bccc37a6a58c9652c1) (br 96 (br 176 (k 6 12 0x53a247d0cbb5aa4c32e4b52e35d1ab3327e57a364f5475d9a62ecb15758632ca3a7b5d538d330d6a16a61cf5434ff0e35c8eb34d32c64a336b9b133f4d54754d3743e6729) (br 180 (k 5 8 0x20a58a3b1f2bb0b51c32d236196a1a66f2371f4d4ddae8699bd352c64b29) (k 8 15 0x4cd5d13305474794d429d33264d5c4962a92ba61a66b9135247876193d5a8d8cf4d2b036d0d391abebe9ff311819eb6ad8b3ac293b4fe631f4d41491250b76ba14754e62d0db454e62b6d14b1185a2adadd4d66613346eef5d1a1aedb437d149e865d5e77352c64b2907fb2ccd3555251d3342c5ab157230cb517d9893550b3ad48ceea6da6ed7451d539897da28ff589ba9accc2e4a1ae86fa2a6a58c965371))) (k 8 15 0xd337ca91be892646f9521853237d47b4b546184ba0ac32ad336593218699cc4c518a912859a5695d26462ccdaa1a47d4eccd3542d5ae5799aa11c5ba4ed453fc2bca2aed1525d862c69fb0ccb9d9337fb744ce6251c9748d86d3276d558ca442e6a8e85a91a4ca6692922bb42e52265251be4ccc491448698d34b97654a944b92257ac44fe3e99a8e85c14a5a769f93f52e8e85c742ecaf4ccd334933828d34c83123a0ada4b8a3a5103218c149298679408cb2144cc7c6f2a479509052852258ca58a28ebb2bccd23e15669cb4af4fe16df11262ad35d0d38294d34d532be1687a3733082cc5615b6664cca5aab9)))))))
(br 84
(br 97
(br 98 (k 7 14 0xaf9ec6d0f4745850216379584b0a849a204ff2da3e9228eb24d73892353853ac440a46bc9fecd41597292a624c9db249eacf2394ce494ac213682d927a669ae3350507726d2655ac596539b3312528ea0ab9) (br 92 (k 4 9 0x10f37ca70915a4e14e60a9791b37d7ed91c2c1) (k 7 15 0x1313eb6438992b12741f4cd415b258982649c2a726c669c28a94e0df66ac4c129c9398b2c364bb56ccb3eb5c4e89d415965f90f53926292aacbd670ea4dab6456923894ebf12953c15b209d579bebf4bd92325825a894a367fa9d9aa10872fd2f20ae110e82b053a20ae135d2f3252643d1b53976ad)))
(br 85
(br 112 (br 92 (k 3 6 0x3f9bf1f42cb516a93) (k 6 15 0xcb2d4b7335153050b5248f26c9d1be609aa89045afcaf32d12d711f9989f9fe8fcccfeaba9659d432531f13ad78d95edd17e1f4dd14caf37cd54496e4e926a1)) (br 96 (k 5 8 0x2be8a32c7d989ff3318aa49ba8b1ba991965f9bb41) (k 6 15 0x1becb2fc315336592f6b97e6f8b135c40a62c52859a196ff25ed70a1628c258b35bb29046cbb4fe534314d531aa7f9ba935aad633529998cd6f8cda48dd37c62b3672b9)))
(br 101
(br 112 (k 6 10 0x4551f0e645a8249cfc4f916c7839c2c8b35e7e4d5398fccc2830599a2a9499a58c3c9499f23f7758cd799abb1b19a1728d2949b5f962df) (br 100 (k 4 8 0x21e1e5fe52cf47f94ab12fc4cc939eb5d1d) (br 156 (k 4 7 0x514ff1334fd9a6b840b34d724d8b2918ab9) (br 160 (k 5 14 0x3550509e9ff1b43e6213f37d4742d3639cc53b3fd8ab1374bf14a8e9aec1) (k 7 15 0x2054546cff266d519a2c446aa691b356a284c56a8936e8a9b5c7d3fcdd1ba5095a62b350519abfae816363669ff2354c836f8cfaee204b7b1b34d799ca48296a1be37a6649ca499c14a5628bb253336aae44a6ba538669af2999b0415db1906a9a666fca59a35dba27a49ca58349)))))
(br 93 (k 7 12 0x17e97ca50518a4f54952c98c152f5cb5421d2f414bf94a82dd13252a826a949474d54a541978a1314dd2e29ca6653ae60a4750512998ae28ea0a8d12991a657ed91314a58a419125c84392699ca49917e97d05ae29c8b35d33505bac113a5794a978c5438a1236a5a6696b15fe4bd498eb244a5ba449fe36662b1) (br 145 (k 4 9 0x29c7320efe2c70e49aaeaf18adf) (br 73 (k 4 8 0xaf15e5b9924cdae2bcb78290e29cc92dd630b) (br 133 (br 69 (k 6 15 0xff14e6b9cc8306b994a3bfc9d23d375f8d9354d73155e182ff5396f332ce970d73155e99d5c334dd354b53154e374ad5b9334dc9d5f8bf41cfc5f906df) (k 6 12 0x2820bf334c7631cd4e4caaeaf0a710e7e970bf355726ea920d5648ba40d8cb88d27fe0cc62fc66272ab98c33a98872c4a754ca6334872fd06df)) (k 5 7 0xc92b6c51b2cd2822d48b3989922d06bf132af131a18813256b476c6a7))))))))
(br 64
(br 69
(br 108 (k 6 12 0x529224e99a7d1c489176578bb9b8c32ee4a5849a38b146294a41a84b1216509be58982334d75d845652b150586dd1055d962498e12c5a6a7) (k 8 15 0x2bcff4752f27a988af44aa266da4792644ee7a97aaa3352f98d246e8d33760a2be7a9799b1f45166ca46996e608b76b897ab4833348f618d534cc34d8ab26cc36e83eb4c9326d0b37cdd2bcb73554e2b4a72dcc365b8469a36224dd66897a74cd61996a106299b31b48cd354dd3c837c97618c2b62df1f53657b1424ccdd9d3d619fedd18a34cc34cc25cd8b53142cb74ad28469224facd9493119a4cd0598b1672b1))
(br 85 (k 6 15 0x125272a8a3f335d89996b2958a92cd35c286cd4f46696a53ac652c55042ba6fa66b9669ae65cc423cdd2b59a4cca765b046099666b8483) (br 101 (k 6 11 0xdd2ecd5252334d75264a253234cc836fae49d0cd35e6637824d8a6bca5495564a53b049ea963c962c91bee1) (br 93 (br 110 (k 4 5 0x2a2d90b15c93366ca541) (br 83 (k 3 4 0x1933d21d05) (br 80 (k 4 9 0x494b524a9919d9a3358a6c9beb9) (k 6 15 0xd923ac90990cd254cc8287e33a8a7316a4cad692a665326677669820a68eb358a267316a894ccd256c9beb91929892537c935c9629b)))) (k 5 8 0x25c70abc64ac41f4995792566829b34a1ac4669cc836fa469b)))))
(br 59
(br 79 (br 85 (k 6 13 0x2670f162628ce879cc15b33669ba272cd629967f0731fd62850a4cfce68793350cfeb5274335722e562970b92c59a629ba99aec3f93a83) (k 7 15 0xa735c304fe42922669336f92ecb043ae54918c9f8d67310e836f810f6331ae62190691b7d3319c97659270b2764d8a13660a3586aa76b94c5620fe879cc53d0c43cbe43d0b39ccd9a24699c3c64b7d0ebb)) (br 108 (k 6 12 0x5b96241b26998f635d26355374a51d91aec5d9bf0b0e19ea0a58b4c508e2534451c4bb1fedf6e98ac3) (k 8 15 0x1236fb0cc534c91354a396e9a9aacd0c36f996ff135449425686d5c4669c46fb2ca70758b3118a6ea6b4116747d86196ff2dd3566a6230ccd11f3162ce482ad22ad124c8bb0b643a6f5d15a6e9629799a451a66187f43d766d19abca629ecd6525a4892ba5748a2c70a3fd3b9aca6c23549919a97ca6a235466a5f29a4852b2cab14b8eb4c5db0e82c12c64d98658e16304d535ccb274cd8d8c335d0b32c6bbfe663052f8787d13a891628299aad23c9b15a61a844e95a5bb2c43b5da632cd530dbee1)))
(br 54
(br 69 (br 112 (k 7 15 0x6e99ab123ca12b457473609be6aa249d35c1be8dafd6210edd2b53a1425b9624cafc9d6cb0c6093a508bf61a4c5f8d961a469b0ab6693a1febf6c9ba6a9ae266bf2bcd760c2c3355a4d942d30a539a367f9aa4e4692253acb) (br 108 (k 6 12 0xc526248cb79491d9b86b95b6327a9491a30ccc94a63237f931315aabb0fa388aaa62a14957e415416e89d284a562b0c17eb717e58a4d239491e4ea6e2fccd7f89898abf6ac2c4a5aed3) (br 96 (k 7 15 0x6aa66aea3a891e49915799a7e2af731ff6343d335d89ea8ebb1775743e4624d3d8d8a9b34d5559a623cd761ca4448f28e932354c537653511aa1a661b35754bc9acf653490796598a3fcbb4eca4932c36e8c5375ab41) (br 156 (k 4 9 0x1f49361a3edd29cbf31531) (br 160 (k 3 3 0x31498b5535) (k 6 15 0x2bd1525c44936cd2c666a8407d6ea8586579565db7ca71febf34c6f9a61f467668c32ae76c50dd2ed5e66b54658cb6a838ca48962cc45153b3fdba669aa3566351)))))) (br 85 (k 6 11 0x569ba29ccb98b34d531432a6a988611fe922ec892c5aa2bdba3558a4d4c59cae42ec7f1cc83538c24c93592a82c11123f95e6f93ae1) (k 7 15 0x2fc1cd0f19c7f8d8b9578cd1626c94ac56fa469b06690e48a25aa628a1234490677f8e6bf31462b55b217e890ff5fa847fb15924c525588af28a32b35ba1ccff1331f4994959a5352c1f59a5f26c92936871326fa4a4dac43e87b1cd4e4ca4abf5caec2fd922e56247682356621fe9da3b414c5823349d37dc2cb)))
(br 49
(br 69
(br 108 (k 8 15 0x8291abb19a58a0b0b34c5b9fec310599a4a6f9294dc653fcd55d8bb8d9a651c62adcff61892a66bb42cd318ac30e898aec929bf0b34ca396e7fb0c63850935347137d7628e7faa7332669fd0462b7e16698ff2dcdf618999bebb2670b34cc30e853cc4d72aaad0ca2b9fedd3148b7113f37d7e6a98a6095e82846a3b232dc9311b614dcd53fd76699875d06e9ae9323e8e926ff3557616ebf35d862ed0530da627e6fafcd32ee1749) (br 88 (k 7 12 0x61a7670855abce109d3784e5bb0f0b291c3411c2668cd62ce46597e32d8a568cd30465b54b33115e4a58648c272dcd5668c5334d5988cd23cab9c8994e459708d3354cd1bae13046371252b8ad24a6764eea22666fca561a28cd6546ab7cc398931226824ec6eb867335) (br 112 (br 97 (k 3 6 0xba35ace43a5e9d) (k 6 15 0x15e2b4a755936cd35cd52451b2dc5688f538ad55ca735caf85a468db045595e539aadf11e5596e4c9ae50b4c669826fb2c37d969d)) (br 160 (k 5 9 0x30c5fa9661da4a4a96351a699a166192c6b9866117ea5d4c9d9873d) (k 7 15 0x2ba99a24990af2ad1a4c9635e4bea467fc2c3e9ba56a1c69cdeba132d72451d3ff0a6193a1ae65afc56b352f1ba56e148a4c53b3fd459aca45f6ba30e6a26abf08a9a9aacd4be522cd44998339aab9afacd19b751873d4be5349)))))
(br 85 (k 6 13 0x1fc2f97e7f98a6eaec972bc6ab7c1fd9a62ce441929998dd355324d64aa0b04659725fb844ece194a8237e621bee14e5414ed319a93b5049acc4bab1) (br 101 (k 5 7 0xc12744ec3c324c1a0a4a3254ebb192708b927562df) (k 7 15 0x3eabcb129cbf17226acd6f8af8da469b0cd4158a2257e122cd1aabf4953931482a4ad937d72245416e87fafc19c994959ab9172c5375422448d1d45cb5499a4acd375822ce6ea1c285733d0a2609426eb341839f7fb0e4d8695caae3063abf6489b3346a8df6ca62b92fd62bb))))
(br 44
(br 69 (br 112 (k 6 12 0x14c830ad304dd589ae305262fcc16cb0ca718759d475f8bf6b8bf304872c4cd57aae29c49a52bf9f8bf2b5bf0b0d551529539421132956b4c5fa96252b1454751fca71848d668b12b5a652582cb) (br 96 (k 6 10 0x141354414d28e8ad98da43360a3aa76891ae5f9ba98a6426b795a6835106ba766acf52fa0d24354a22c4ea3550b4767630e0ad9) (br 108 (br 105 (k 4 9 0x224bb29c9b2848eab4c530cb1) (k 7 15 0x20c5096235cff499065046ea4a3aa9ab0ac537163293564620b9523482cf666bb1624e88d127052c5422823ea94931ac91274711854168a49a844895e66afdba08aa51429d6b8a562b0c2751a6aa3a294d566ace1babf588974fd534ce0b0b)) (k 6 14 0x12303ecd5be579764bd1586dd13551c7d2dd8662cecd51352b4fa338c329ccb46f36479aacd0c358dbe5fa1666c672c27d66bfc8d91e24432ed26928489265ab31)))) (br 101 (k 5 8 0x16c7f19cc125c928a653a66bb1823094e9d0c952e4699906df) (br 93 (k 7 15 0x649425896a6f9aa60a4a19341495054a4c162bfc295256c9be629aa60992b91626e8d643abc46d22508c21847d495b22859258982cd0a7b192947e861ba5c9833d334b191cec28eb52c5354149e96243b557260933504a76c9bf31) (k 5 9 0x6bcf5052fc364c51cc836f89320d5e1b2bf2dcd70e6878cecd12641abe369b0cd55d364b9bf23))))
(br 39
(br 69 (br 108 (k 7 14 0xd755494a72dd2b4c54c45ba461ee6617edd4c48f35c6ea84c5619262b5a62fca13147fb76177117e5b88ea627fc8c5320c934cd762b4e135da65344561d74499069ea6619add0469c4df5093a5bafd8635ca769899a7e6fafe1749) (br 88 (k 7 12 0x9911e34d4e9284bb0d0b2edba5698b291ba62ce41be60b0d3b2465bb3460bfe5237466b16720bf9c9f4a1374992b5c22fc6998665b14ad98dc4878c33368a19b1b48cdf4cdfe33662306821ba56da437d0f4cd969eca4d31a689708669fedd19669b867335) (k 7 15 0x5a46196a186a12446ea34adae86115a98a348a1875746d0f34e6b2916e48c834f926891ba6288a98a642fd2f94d446aa161aacd2fd2f94d2426369ae88a30a929a88dd75494d67b411825a91e12cad5b9426b8ad2dcbf65a360dfa4a5e9d24d862d453b04dd27e6fafe16e1))) (br 101 (k 5 10 0xdf46d1f172649c26b93b331ae430fe4e92e609be830ff5d93a4ba4c9891d6498323) (br 65 (k 0 0 0x0) (k 7 15 0xbf0930e6bf5c93b539ba494c129ca1374415475ae6651e862fd0549ae6ba0389f51f5c9125393d629bb291724494e62ce4629bb41228a1374bf1ba64ccca3ad652d0c5c9aa609926ea4e9217299a46cd37c50c934cd72a0b54c13266abb))))
(br 34
(br 69 (br 108 (k 7 15 0x2fd052527f9aabb15ad318ac3082b74ad4f4c594af2374c59c8dd554c5b08c3194ad35cc520ca798e1435e629291d5698a584c16e93d262c519aad376bbad0c54153d94ad270af2b08ad35cc529e6234cc3aee6430c6529e626b89ca52bb19b0b34d5a0ff5890a4c95a66ca5512c3416e8d562dc41ba5fa0c9eccc935d8dd618ad6984eafe1749) (k 8 15 0x1e489264568a723d313145dab60a2b6ea35d634cd5348d7e234992b59a2ecc397ca44cd5315acd4be53491054be52576d2bca6a52d2fa4d0457866398bf11cd717e73558a6334b74189d8da462dd234d8df275962acad2d5a627586e1112a887fa8a3fd453ea3f2925244aab516e844ca55a1e4bf224ad988c12b4dda08668f2dd2b4899c81ac7f9f51f6e8992b59a6a8cd62ca4629aabc99a4c95b31131b4a4a6e95a4cb84628996e8dd70ce6e20f25f98a56cc45e66299262709829286b2ce3ca0a7d1ff1f6e8994c55a2fe65cc53b62ca45698a384796ece70ab1)) (k 8 15 0xc94f4bf09320d5e3346299a7320dbe2450f19c7f15339a1e33b34af8da6d2313324d236093a126c13252e48d3320dbecb0c93364a449962fc52912d9629ba224c53758219add224bf5886f8b12455d3e87324e3e62ca4c92868f98b3913324e3e244fb495caec23cad669765f99662a829c90b0dfa1abb292d67fe0c8594e5d94ca395d4d6533316244d4c334dd37d4e85977491ff395c86e9cd531fe5acff98ccc66a974950582266118b9398a747053a3e3c1af536553d62d452e667350fe39bfdc22746693a7f2bd06ab))
(br 154
(br 69 (k 7 14 0x10b44cc44c53d262ad94b34c88abaa2c3356765799a4cdfedd1ae32ccd3c8cb1c50b44865cc487cec9dbfc98d165247d4742c66a7b29a4b04284791ae8ea2498a3b4960d0430cbf334ff6ece429e7a928b1304b09613e892a1554619a73d21e8fb74adb4855b04cd34c65a75120c28a9beb12666fafc9295a6eb348dcf652604bf4bc539128db354b37e9235c8fa2ac324d2326c4eb2ca2b4e72e1) (br 112 (k 4 7 0x1fc5c99a6b97eab24c99926cb) (k 6 15 0x1332eccb24a1ecec5e5734594929a4b345cafcd71aed55042c4559235da16cd19abf32cd75ccc4a2a766ba625a8d7a0b04246bb20ccb9da3ac9)))
(br 164 (br 69 (k 7 15 0x69a16d519a336ea57ccd4de7a3565f2929614ad74ecd59ea5f410659ab3358c835393a27ac12bcb54994b336364d865c1487335a64e55d37ccd618d317ec185b845b8d729cb1afc5fa5e82a4c82a7a5fa0c46a7b335d8a14bc9d1c42760a66b74234df335424c9ba4e96ebf618bb52d056989faf6a988d54e666fafe16d9) (k 7 13 0x15e244b519c7f2be366fa6c3e8d629d424d9ba2c7575f9573354b416861726eb353d1bb052991f52ca12fcdd999250fabf2d4c1374c949aec334bf14c872ee3335e66498df41b2c538ff5d8bb225aa6ea7219a9eca5413fd8214ecd2fdc2ab)) (br 24 (br 194 (k 7 13 0xaf2fc1cc836f95e366369b48c476525c672354cd30662bb176589c26693a4c582cb0ff94aa2589c29caac6e9691a4d9a88991a48e9aa5fb66624146ca164eb8672082d74d5374c5509324eb66525446c9bb39314365867fca5621052c62ad2b025d891286bb29265828b) (br 69 (k 8 15 0x2646594e4c8cd2658a13325508c3335ba30d471a7239eca444933310df5fa0a133293fcd55d92342c8354d364bd671e53d415a653586d91824894a56ca720ccb508a19290b535ba3655ae119a5f8cd0d4276287fb7d0b6e83553d5f90653aaaa10df5347161a165db741c4a7375223094252b148dab5b215a7117c8329e621c4a115e42d9b39143891626a8a4495a4690bf5095a6ea645f96e5694ed97082ad1a35542285155a963293842ed7e58b6450a658371) (k 8 15 0xe142c60b2c0cc6b91926374fe127291bb4160aec6a8ff94a829c9c2ab0b15797e0e641b7caf1b25799b1b4da462c4bf58d4303f90eb97f8b998ccc94afa37dff231ba64962935d8bb1e4cd26641b7d962c551385410dfa1a6641bfd6b55dc42d55e5897e0e641b7caf1b266c6d3637e460e3292c42c652c91628ed046693a7fa6f391055ccc494b05762eccd27429e5298b0596252a8a8298d1c0cd1f998c139906ff17557c10b5579625f839906df2bc669b31b4da46244991c4a12c4c132466a773923b4119a265726fcc5762ec70b3453b049d6584c96ac12c5414e47f93ae155eb437caf19b1b4da4628525192c53746cae576334c165894d1c99906ff558a150494ac2a0b044766264ae466b842fccd5db66bb99))) (br 29 (k 6 11 0x12954531504d90b91d4a5375766590655b0465b842895a19a892b4a5608614c46b9bac14c83657e66a5e43ab46bb75c28b) (k 7 15 0x10b06690e5fc8c534cc939489118672314a1376820d95f8a6b91726097e62bb1be648a7609c2cb0a9a67473fe52a09c2ab2d249421ac28fb14bea8ea11425ab74ad94866ca579a888332e622c699cf57f5a5792d34d37c6a8d566b22baace82c2c56b4c3769a6fb0db229cd732d3113441996a1322b3a969790ead29a85b75c28b))))))))))))))
  · exact (br 154
(br 74
(br 112
(br 105
(br 92 (k 6 14 0x4945aa4aad4c52f4a42873d4c55b1f23f7f48c33c932c55b71099d1e3694a0c16a735745aa14dfb0b0a2366150c7337e9250e630f099c6d2f47d3a2154b4993344b5c67a971d) (br 107 (k 4 8 0x13d4e9268aca44be3e276528a9a452a2509) (k 6 15 0x8fd548fa66a1c3d1d19e538ea3ff1ad4b325888116d371829d44ad223f49348b184887e3c9d4de52ad2129495645a844c57f5693352e8e4f54747eaa425235ed735ad152ef3387a3acb)))
(br 101 (br 145 (k 5 6 0x2628fab484d546793b949255566659d8f8fc3d1d) (br 165 (k 4 6 0x33cb1424539632519f1d2b315) (br 141 (k 6 13 0x730ce3f909a68b69baa42c54d16d528b21454a4461a5c3fc919499926f412459e4cc9899e49b0e2aa30fa28f1f23a3f43ccf619595268284a74cd) (k 7 15 0x1cc8b878a74b9bec321e8321ebdb0e929295451d4567ea313daca925449f35d715853d5ca4aa0a12142b3c3c92b5d47949615c5415653d8acccab9065552542529456675b094cce4a149aacccff8fa2b53)))) (br 145 (k 5 11 0xbf0af37d5a12658ae4a129c33652dd8784e91f09aaa3ac315213b59426665c9592e67a24652a3) (br 153 (k 7 14 0x9d0d72fd9e8a8854ea8c60962669aa6b27a6e9cc7b1468317e5095a2fcb5334cf55a2c609aa932b2a49ba17256a747515ac5ab6932c53d376362c4a79282c94f49544539ae6ed64791252c61e6bae63e2cf0f24a49b5cb3d1e524f62ac3) (br 141 (k 7 12 0x2e536458d727d1db99cca998c5c93a669828316a84d0c6797e60a4c22c94c94a0ad59e17ecf2e526505094e8a1374b58aa8c2dedd28b49564b7ab649941a3cf53a0add78f648a763e28cc12bcb5123290d79e8a356aa47910f474e6b9678b92b5621af3d3762ac3) (k 6 15 0x4951d4548fb2e539624fc8b9899ea3aa28ea2b0f13f539426eabc8aa1292a3b5737c4bd9e58ab69e93f8fa5343))))))
(br 110
(k 7 13 0x53d4530d594bd2d48c2d4e227ac09545788d61d648a9feac97e7d0c353e9238a0b4503c9d4815c6c24ce92cd6089eb2282b5cff334c350ca4097878ea568c15d88daed472b7328a94ec316a53a6ca3bfe52b1)
(br 102
(k 7 14 0x659aa919aea3cc430cc3492b49127a1868d3569217e8d1464a30c409ab69644409ab551125497e61a345397e7998b041761c8d68d94952a10fa286662045d91267d85a92356a10b40ad4d54cf2211abb2242357669928891a6cf11a0ae815aa4abb1bed598899a4aa7ca692b92629288ed54ad525254a46ba04a3cc4699fec10513051ab914a40a52a15d898a244f5293a94ac10d294a854f09)
(br 92
(br 132 (k 4 8 0x1334f529224204c15d85d9272951e62d52c49d) (br 96 (k 6 15 0x929862056b5124a5aa2485cf43e96a6190b4dc91176651e43519e61408b50c22aa0472126cb34ca3564bf228cb57497234bb288b54cc9996a8d2e88da7687a7f252775d1a6b54ccc3829ab29) (k 4 6 0x2c3331f53d5745a4fa47c5dc8dbf31)))
(br 90 (k 5 9 0x469628919e22a8117663490af30cb1988cb22f0235cfa34d232923a469af09) (br 96 (br 132 (k 6 11 0x29c8714e43ccd3d4a4a10ba9d6664493358a6232a9dc6d0f9e9692852d94b2c9e925125524ea9d5c6664c652d717e8ea4698a92d5) (br 148 (k 6 9 0x15e61ab4bf0912b491a670f618a324c8dc8cc37fb2c7f8a161b4c42d1b4594f3e88da8c9334e4a53ccb6185fab34949666d71ae999a6d5) (br 164 (k 6 9 0x61b3d3b0c3a8b6a8aa04c68c38a9ab7123e54e2b5910b4cc896993daf91d2048dc548da6640b2d3db892528e85cc461a6228d654f236a5a6f1d679334f5ab41) (br 84 (k 5 10 0xbf1316193130cad7f8c4a7a58b02accc54acb27a528a9a2c6f276c398b5cd5) (k 6 15 0x29e2bd4f314f45450b56cb12264a35cc39e9334feaa5845d224d55046359da08f4a5d548d27e8aa4b052a2151052262a414899e8c6635913d2c662968d744da417e65cc52dac8c32bed279))))) (k 6 12 0xcb29d330a753cdf98ac5410b3d453351cd7266bf8da3a2673b2fe4646d5348c659ae5fca54798848aa2bb4ce9309)))))))
(br 69
(k 8 15 0x3fd96cd33c48d3366a9cbf17eb51332ed476695e2fdfedd196224a12b59a5793324c8da9e99c2dae15a6694acb112cf1964994b24caf85b5cd598b0432c8d9469fa66d7355824ccaf4b5236ed0465a173927a32ca32acbb66865b059e6f9ae5a832e46a9a8f316ac2433dae6697e2366fd4d731625fa8c830ad51cec92a5267947336593655b844c48135ca12244c4ea61ab6522669daed0b0fa52b2c56942c30a798a9284b3435ca73e8409567d33512cf6089e95b295a84c509554fa44b2c8f10b32c7198b34bf5889fa1ea5b2c4f597331479e93d6ba62569431b07d2157e50aac9e8cf275ae2755a27542c3708bb13d98b2c91a6c8f25e43b5ca16a8d7050aed1b579472b59a51dfe54c934cca36bca491ce44ec9d8a8cf2c49d24e368f936244d7559294f51f91b85baa9)
(br 64
(br 79 (br 133 (k 6 11 0xa135c35e4ac8a7a52c2398ae492aab390a7659ae2b53366b0403db8b3465bfc9b2e250ea4a79ff7f35e52dd05aa8d722e4a15784ed156eca59a6ba3ac9) (k 8 15 0x286334dd37d464951f99ae49b284a719a1f46b67898b34c95d91e19eb92c4bb098aecb15cb35564d8bb3554233c8927442541a490692972a326dae53c6c1c24fe4a37a124a5bf3b24aa8a3a8ddcd4633d3da5ad621253c6d3d498b931f1b2370f19a849af294b4335c29cc7e660a3274cd1fcdf99a7725212a0b0e37a671b23699c7ea6cb0d52f94e5089eb042c59ab91728ea7ac9355963985db34f643d06498af35536334b515ac923cb95185d8f641926659fe4dca5bb23)) (br 110 (k 5 9 0x305722d4ab669fe2d5336bca4a523ea5894cccb58d92991b8541) (br 92 (k 5 7 0x44b85092173111a70a0a66ca45299a6aa9270a133d) (br 86 (k 6 10 0xc32ed0b18649a16d714682b2c94a7284b34b514624ca72758612253a8ccd65b8429d464983ca7497a4ca761a468583a94ea327596276aac9) (k 6 15 0x97275967096a32d92669f464994334fa9b23c4a5092d4c9335a93eb5c42c0ee7d51a0acb609625a9aa32d9a479363854e890a3415966496a6a99aa1)))))
(br 59
(br 84 (k 7 15 0xc3274cab923ca711256972cb14643a5ed714e588b165936558a16186bca4b14e616cd0b1618c34993619e60986b9558c19184ccfa6ba52aaa473d23691cc482ab482ae596e10794f596479364bd3d6b8ca122b0ad4a737d49304e1247095c942d5142658c356b241af0b2ec35e662ed4e5ac6d23949239ca8243d531571b1468dc8dc2dd) (k 7 14 0x2459a609aab91bea126c29666a5b74669065c8cd539426b8c11ae84ad48fae4b133546499361315cb3449962d55dc6c51af6b9ad64188a976a3a8ccf29e7624b1b33cdf4eea607d35d724e95725252a7a770f4b45c99b1b1931599b2c6f8875da36304cb375464dc8c29cdd11b98aa2b92844951f5caab3966851962b929494b351d35d930b))
(br 54
(br 79 (br 133 (k 6 9 0x2c49e8b12fc8d98ae45caab3919a6b8d798a82c10b93fc9b2767fdfcd794b744ed71a48a3244af24cd794a82c9) (br 93 (k 6 13 0x46c334b15c9362e4ff5f9429ea4a1bf2328c9317266ccd436eca4669962f32964ce46ea73410a74957254982659bf31) (br 145 (k 5 10 0x374b92fc425419999e9ea628fb2c6aa52930cd8d9ba9b) (br 77 (k 3 4 0x15e5c99b1b) (k 7 15 0xab6ba25554c5251825796e5f9ae668f641992ad19e588fe1c29d2c4cd51ae4a10fe4ea9c9312547464c551f28284c6d46237935cd6b4988d9becf1bf1547ea615584a92a0c6d2d0cd70a731f45666cb))))) (k 8 15 0x4a48ec25390c32bccd47582a092f33542c909493aad146932fd865591f47596e1354bc93a33591356529c89d225c2b9192192669af29609723256218699c6d2f0c38dca523455c20cb2fca154e365c66697a2ae1a08d724cc34ecab32d331418dc3d2f84cf4156c119a7fac4a19485caecab32e7219655ccd4f708244ad8da5e4e646e13250ba0b74a086491b1b475232c458a3acd356129cd543e956619966b9be848c32ecdf2fd625c9152c5c232cb9195ab31))
(br 49
(br 84 (br 97 (k 6 10 0x32541236e130446ccb538bf3253a5da84679964189d29dc266846a9c9d6491baaab4236cd53a3e67976588cf29dc3311c2b9) (k 8 15 0x424aca62a08a320cb924cde324d5334b92c6123245b9726e89b1ccdd64a8c6eaed4f1b1ba649625b8ff53972252a09ae48b74d5325762c4c941864aed4b49870942a0a126bc6d573319e538bda9c6097ecf47cb151906498c9355772307fb7456b34d519a48b2499a9ed7948cd354d737e62304c9a0a730b0ab20d82648cf70a7252d0f2ee9e1f55b2377342c38531554c935e3685d4d23a0864a8c5d9472324d4e2c52923687cf6122e4c9375becb)) (br 133 (k 6 11 0x3c91ab92241357291172a10912fd72aace428d9a659aea0b0437cd794b742c4bf28d4f5c95e46d9aa09ae2fe3ac9) (br 101 (k 6 11 0x37ca5a8c8ddec7f8a78d9af7320c2c51527471172bb47d4653cec5d99e43ca346cdf94a7a8fc8c46cdf6791b37d4fa3a3f53) (br 145 (k 5 13 0x2e4bf0a70ac5f5c8c95f9426eaec5dc6c375767b1769320c375768795e9b) (br 141 (k 6 15 0x4546f60962669563dab4679123fa3e27546b9284a720c5c8a647a4c2a6cf4555e49a6c3549d3044491acd5c936334b124d42bb) (k 4 8 0x6e83e943254b49cc7d733323b43))))))
(br 44
(br 79 (k 8 15 0xbf0876499a478a4a4aad20c7d225ae334c95f9731b15e5a9626f9925f8dd2fd470b3546f95e498670cc73244cd2bc8324e3619e6ac6e469b1234cd4942458b2446b34c15c91219ab94d8c137d421aab9224a12a4c1212a098250b24df5385099b292764ea8b39305416eaec14b929be84cec3864aa0a131b2366fc2d46115a5e4c7f94ea59af735ad0b4983364aa0c6d7b55d4b2530937ea61498d9726aa2ae11c25fa0a669af294e5410bf8da5a94c26662e50926299a12c1212a0b24d537646cb) (k 8 15 0x19e588cf274b161850906c349c6c375826a992bb26e2e55599a46cb13935e523a99e82c2c2ecb95092258982324b52e4449729eb0571246129c88da8c53a2a58b0c8da96cb70dec354c94ed76192bb8d8a38590b48d3612f234cc8319ea36589d2c5862ec84c6c98c2c5197267b2c2e53a58b0c9f67067912d72fcb919a6a9729b1422f9726e9cc8324e36505398598728299c6c3eb049d37d09658cf1424d9ae65a4c609729d2c5875321e8e88f94e58a8c93262569ae70972c38da9630e764a5095066630d7324c8aa8f3b54caaa82849733352d96304dd325414e6173f))
(br 39
(br 105 (k 0 0 0x0) (br 79 (br 93 (k 6 10 0x1095fb24b53349292644996c119a60a9c649bea1236334c937d4642d2625284a727d2851f99884b34bf304cf37e86b9272a28b93365260a82dd) (br 101 (br 153 (k 5 8 0x49494ab4a12c4dd334d51be28d2537dc26a99ab9) (k 6 15 0x2968594ba9a4649c944952624aa3a986c9294c9d9ae6f5ac9199e85d054f19794a7b0919e85972df246a7)) (k 5 9 0xbf19a6491e6797e33c7fafc568fa92b5c42592708fa66ae63633460b748f2fe46a3))) (k 7 14 0xc90f619e58993334c4679630919e58d046e99ea78d8dd32616a3089518b1355063d92e4cd5348c975b8a348d4e43c82a96a14c5551627fcfd26cb1965f8cf6b8d70ca94a7ae12d43053a4694e49b2453922cd1828dd555a334b12d4e1988a7274931ed42236978938fa3ae11c26fb3ca75cb0c5f90930dae539962e4cb29daa1af29505ba375921867fca4649ab094e6f6bb)))
(br 79
(br 133 (k 7 15 0x4c44c596b112958ab429cd72fe525da85510bfda8a7d84fa5694f544bf92a7a52d1b2fe62b90a150d2347d7229d122e4fac295a92aab3914e4cca7658936b8aba972529d3366b0427ec590f7153d3b27e9b17eff0cdb8943a92767fdfcd794b740a794ac4a32fd7214729669ae4952d45451a7b290af51d26764ee3ac9) (br 145 (br 81 (k 5 8 0x32c56b24b53348f11f23d9260ae494a82dd2523a99ebf) (k 6 15 0x29ccf10e262b9424c1668c935562304d62e53637d42212cd19aaba3ac93557e1625094f29305416eaec5da4c66a0c336362a4c13361e2627d2630917e43a9d762ec932751f4b85cb2531335becb)) (br 101 (k 7 13 0x4b9be1f46f53ca737cd7b9ad69322a2e7255046f42636a306a99a7d19b2542637530609c3251925cb7cc9c254614641b3c92a9f1fa994f3b0a7aa43ea744ea8ca293a8ab7dc229f2935539668bc8b7254b51b2849cc7d722e4a9acebbc6d2d4a61221c55972a3335af33) (br 153 (k 7 12 0x1cd4e3a9c2cd0e1425725397ecf17e9eaaad519ad7092b5d825892567892906ad22592668d762cff5f89d2c572a319e4797e9324a1ec849612c5aa649f484a734347d72334c1538c937d421465f99b29505babb) (k 7 15 0x8fa3b43048b34c15ca8c33c7f5c8b92982e4ad5aa82cf47e8616a9296ed70d72bd5a44b244555a44b34399fe8fafc58ae5462c51547d06212d52745308539b3483538cf498b51cc398cecd2bc8324d36304b92844c55d4257250d0c5899250a4c5ca8d771b)))))
(br 159 (k 7 13 0x262a9992aca73154b48f849cc51d5a94e4f612454b1556831b23f4311b45546a9cec6e92646d962e4ad94a12556833305fd853d5095a0cd53c6d532c49350e6213ae129d72c319a6f9aa94992374c9a0a730b) (br 169 (br 29 (k 6 14 0xb929a46195413fd152c5462e4e641c6c930b94dc2c9c893569926bb2cab1ae4197e26c931829d4555a33d72c3) (br 133 (k 3 6 0x649af294c464d0539) (k 6 15 0x11f454298b5505092e45b518dd2e4e642506498b5425561c2ad4c4a135cb961c6c5555b559262b4b961ccc2626bb3c9d262b18d87d4c62a46d338fb2c30e36a58cf554c94e59646caf47d3723))) (k 7 13 0xd5325090ab32c5cb0e5229f3356d294f612c11965584e9aeaaab4679aeb961b84658e25f929385bab1216212a38db2646d934185caac5596e5fb2c64a12bb42e662671ba193343caf1babb918bb2c586141425773307b8da8c50577430a3658dd5dc8c07970ae53a5d962c31d864aec51c2c5f9466fb2c9994623d6a6faac47a869b19e58b0c2ee6651a86918b9618ec2767))))))))))))
(br 84
(br 145
(k 0 0 0x0)
(br 169
(br 133 (k 7 14 0x1ba50b85410e13fcd565cc4c9525390aecc67eabcdc41666a1a6e5d45c9c298a777f1574ed69ac9265bdc482a7aafd8ca79c2aca773918ac99fca498ae299a7664aaaa385fefa8aa8aaacc5053253d283291926095eafa673ba4c6c515555766264a9a18331a4a7a2c664da55f5ce531f) (br 101 (br 165 (k 5 9 0x2f33f47cc92629f992a6c25374e53309ec263e47d3d9fa8f1b) (br 141 (k 6 13 0x4ed31141b1a8e64aaa47cbe47dae9dccc498e12e59ec325264ad44f6767fc241c34761830e32b9ca5416b9fe2d509212aec7c4257baab0eb8cce773f) (br 111 (k 3 6 0x27682c7d3951d37) (k 7 15 0x27f1533d3d0d7556329886b99aa3c64b91866bb24b0b84aca82708b11ab159dcc54d4f67f331374144fcbf33d865c85ba8f3f27f71668a3335af1999ca4253334f67e67c2423298a534f2d498ab6b0c255d9f8e1354b153545325154f4589aa64c6470a62b8c16671f)))) (br 153 (br 165 (k 0 0 0x0) (k 7 15 0x1723b1ae67d248c8c58aa3f5b5ac7091933dae509054555a62a2c59ca122ec6364897f864972d9225ae16d5b5b8d7324ad2fdbb56d9e588ad0e15f92a5095a5ca2a58a0cc556d871b0ad92a50b0cc520c538da4c6286ba0c6b949a387fb8817a32aa6bd6e36ab)) (k 7 14 0x56cab9fc649fc7d0f21e1196293a849631f18b1511f629726bd6e7f3b20a515095367e16acd2e4c33246196e64b5cb6a7ae10ad3150561abb5919a58ab309145455056196d5a86ab5c26d61ba9aae11aa82db683499486aa2b494f42ddaea4ca48fd34454d5a4bfe6230ec3129678a5dfdaf3ff2eafd05091092e75d8fcfe771b))))
(br 174
(br 159
(br 133 (br 143 (k 4 10 0x37546377264997d246c7294e4c936543) (br 142 (br 98 (k 1 1 0x143) (br 170 (k 2 2 0x58d43) (br 188 (k 2 2 0x1ab31) (k 5 15 0x59c7d50c29575565965797e6f96e5a99a6a9b331287a90cd3666385)))) (k 6 11 0xc9292bc9634cece4ed4550857d8d3362ca462ce44ce52a2cdc5c57f09520efaafd8e533150c32555998e132546384c949a871b))) (k 8 15 0x11d47c8ed6cab2528f9924a4c96289cca561515b24a4ab8acec538c556d1fb98c92ad7349a862fc94a769ea3ed7082a265229e7a15a898fb346bab68fdcd4351864b149ea62948e6a724ce161c6c1931547dae2638366ca75f92947d1922c1c31545a328da3f8b0d9c8a9e832528da3f5b50d861bac524d1f30d573323e4c4c324ca731494cf45b50994a9b1fc1853a3ea30c15398ac3d18c324f2617cb78fed756cc54dee65d5672fc4096e499922fd75c7ca431f0f4de53595aca0aaa33633475351f9982854e6f9932917594d6c6486edf555b19871f2528fccc2959ac50c94c5464aa9b159d8b1cc53756c8e992a6c7d474f696cb))
(br 133
(k 6 14 0x32464c546aa2b3115f5ce76aba9e2b29521c5eede67afc4a97e7090f6728d4199a0a5fd319bca5391151d5a5514a56096a6a8a5afcd76c9931d10594a7aa1a731f)
(br 141
(k 7 14 0x35cbf27d4aaad051d0dca335959d618aa8b291426097284b54b505ccecff516525363284b7426c60b3e524749a4a509bca7a4f4ad464ea2951d2d555355052329b44b349492945676356b22863ac91094a57925284a3a9db5c459568f136a5cc498d0d9e4c49eca48b27d26e1)
(br 101
(k 6 12 0x17664a9b1f2ce66a0b1d2631516330c8b8fa628ae1c971c2a69930f186df0c98aa328fccc8fab69ea674b)
(br 153
(br 85 (k 1 1 0xbb) (k 6 15 0x8fd6d3b14256a2c2c2a5b651a9e99e5a9ba6a9928c905354c93063e2e4c987aec9d916252d92d4b9464c922a8fb0576a3))
(br 165
(k 1 1 0x13d)
(br 157
(br 85 (k 0 0 0x0) (br 111 (k 2 2 0x4a4c3) (br 135 (k 1 1 0xc3) (br 87 (k 2 3 0xbb4bd09) (br 75 (k 0 0 0x0) (br 93 (br 132 (k 0 0 0x0) (k 5 15 0x28561b190545b266198264a871f4e5374c52f105b19931d)) (k 0 0 0x0)))))))
(k 2 2 0x47d31))))))))
(br 179
(br 159 (k 8 15 0x5cca32e6a1ad48b163095ac2b4bf518e614cbfc988b28c5c93abf29e5a8e6b7b18299465f8bf41b7d1b2ae870b13b2ab476b97e4a4419c347558b92fcdf2ae1733058c24b537ec62d4df25e1660d1f51d0b399471be5a91fa7c2dc308fd3cb585d8c9d9565cd6d4616a8fa8ca0ad673c9947b999b4ec8fa8d73a597323eada7b098d8e146c46e62a2a5b3b22a9ea5b0b3245f62ac89631cce13261687a5b29276b5c24354c98aa1694a134199b2c554a564972293294f5c2129326b6a3ceccb4cd0f142b091d98c6d8a384c91be6597264a36c54ce3e0d46110651ae4adb5c4ed31c8af62e5c31b2b620d5b8da1e8fccc17ad646eb699d0db2384c92868da1e64b1462b2d62c3) (br 97 (k 6 13 0x97a8f191766cc7499c3c97c7ccb082ccca3364bb58e3e98a5e56e3a94cec415c22959251d553251d21eb928a52a1eaab5db21fed72b4c95d96b1b) (br 101 (k 6 12 0x2d4d5414cd949293262a84a3f332129ca2a98a524b9054e4c94550b29f29999336fcec47d2db1b26b98df505054b50f99d2c28f6335c8fcee6627b3b476131b) (k 7 15 0x10937d4b1ba568e13256a84973b5c6c60d7e6b90e9d905505311bb29424948d9204a14c4ad82ae4b52526eb049e9295cb54c95d91f2ed57330c198a8ea7a765145c9922acd56b9c33353c99cee5219252cce2a2976364d838f8ad1aea3a77332d499dae370b))))
(br 184
(br 159
(br 133 (br 153 (k 5 12 0x554a17098264a93154f465a365ccc4aaa9282d0458531be96355eea5668aa494982a83292872d) (k 7 15 0x304c92e4cb1c25c8b94d90e7fa8c32682b59cc6a8a1282c51895869f31131bea837994a5a252a0cc55b524acde63a53ca5de56b8fd8c65a36bd9564ec872534f3fd46504c53988eb7c732bca09fea3b1e0c37c731fca32bcbf2ae52364c99c9c21c2a737ca32acbf9891d968d9384c98fa3743)) (br 101 (br 165 (k 5 9 0x51d3b8acc51f4b51d11fa3a82969fe8ed8c4c549325398aab773) (br 157 (k 6 9 0x53c543554e952665a8d553b34385461bf29669d41c47d58cdf988d533632555bab10c34cd624a8a79bf294759ac5) (br 153 (k 6 15 0x2e4c1524c90c5204a4adabae0cab668cd324c561a125c9836bca4e15ad4d18a55ad6656ea51b063859528d7f41) (k 5 7 0x1426bca4c1a7b3147c336528ea3f9309360e52ad9af73)))) (k 8 15 0x3153d24d0f47c8ea128fd6c8e9be8f8b151a1e9b2ac192a735cb519a4ab16523991fa2897b64c55c9563149b255452ad633b27a5c91da185aa82cac5464a9c20a3153a82d9136b15191628d2624d56384bd9c2d924c1895a5c98264884b351f2e4e6a72329892a70ac5871b29a1925cb5cbf6c91f3f8bf364c92d54ead962384584853854f6b9192e4e15fb651f21253db256972609922e5c2a723e56e7645b144598ab1618ad9168db0d26374b935c70b0d5733)))
(br 133 (k 6 12 0x20a9eab25bca44a9466a96e8297b27d395f93353d72d925235572dd13353e526aa3a27b15a0b044cd3b505058da728eb845197ec9) (br 101 (k 6 11 0xa0ca4abcc4a0ab73d2368c8ea8a915a38bca7b1b4651535682284609aa8dcc4d794ccc556f64f929ba9753c86ac56b247ca1192d79e91d4a4df66cec47d3146e76829334b6824563b4b) (br 97 (k 7 15 0xd92d4c118365d5751f46c3ca5451825ad048fcf4e1129abcc48d8ab46d732dcee2acadc6cc65e48d956a135d55bd8e11b26796a70afcad45ccc8299b46c4c636b594e365392d5764fc791b25c55ccc19d2f6c992bb37cee4746096a64ca539bdd0c8a92f47529456f6334e1324df3b8e12b5173b) (br 153 (br 85 (k 4 7 0x4a9ba5fb3c7524c295056e9aabb) (k 6 15 0x3fc9f47dae3fce12e4d71cd7ed91fc3995a51dae43a76cf16fbd8ee4596aa70b73fc81414a56c8a58ca121b267a63055c96a4a4dd608cf252b96a992bb0af0c63bae4ad284d71428b27d7693)) (br 85 (k 4 7 0x3043f99ec9ae6a19271b) (k 7 15 0x5654b4f52f2626e95a17951dec3b9cc9f538c92fc771ae5f9826794ea3a08cf5a841a7c77b5a12276a5abe29936ada8c7320d935cd16324a349873354dd6446a97e991baa74246e9aad3926b9a2cb50b9295b25a9aa9f325771b)))))))
(br 189
(br 164 (br 133 (k 5 9 0x1c2a712951ac6b9d3cb5252df1076b1633265333) (br 165 (k 4 10 0xa308ab2d739da5a82a1e97ccd43) (br 141 (k 6 13 0x1727f936306f2a714ec9ae68b2f2cb2acb529a33e0a709479493b51d4d4a4aa8cd96555573306aceeb2a69fe8ec244188ed8d934ddac5399e849825a972455924a5c213699a84e1585b2c3) (br 161 (k 4 6 0x12f60d2925a8c945414b594b0c4163287a3f33) (br 173 (k 3 6 0x1872f454ff53529) (k 7 15 0x95414a302c84a0c97dcc94a8e8a9aeaab0c29cd941858542aa9ec8bb9882c65154a482c7d762137323e84aed47331296e9aa61aac948649aaa6c64e1415094e53743d1515f2d5428fca44559a82c7676cb)))))) (k 7 15 0xb0ca5470bf589822f2a7384b542546c9850962609c2b0ca4b0ced86426e71b15b8ca3a87a363651d46cb1519568fd0c94a8e4656114262a86adca4e125258c25863852955ccd4b08fa8e8aced46474a3ced86b9ad647d47b1ab6354c9534e12c66495b87ca4aad1e66a5b2c458c94e4d916acb2fd4628ce60c99e9bab0ca539418aaac3154f52d1929bca6670b))
(br 194
(br 159 (k 8 14 0x11f37ca343d2f5ac5191f2dd6cab252a299a3253a5c8a14c451ab282ae5b2285315858a58cec9495641ae6458ab49866992a745493365466f53129a82e443258a499cc4e90a82a2a2b526e12d5871b20aaaa9a9da8e1927fa5ea6a53911ae731619dab74f2d58651cc355ccc66c84dfe528e88fd84e12d68e47d151fcc521251d1f3990637d86b122a5898acd0c953a2a58a8e7651d5f4754d23e96a2b3b22a58a8d73a58d506aa8a2762b3bacac50932456cc1b1f63ac9465897f2923f4d99b2c508cd366628f91f4e5612c2a2cc52d454515bea7af329b18cb27264a4cab1cc64a5a8fa3aa3c98df20cab29e6fa8f060c56faf237ca3a79325aca4565ab5263b314b455c7d1ba188dcc4c94b415ab92bec664ca6670b) (br 79 (k 6 10 0x50ca309b24d4e5a8832ad7324ed684c6c5c8dd2fca15d9573314d4152999866ccc8ec26364553d4ce96cb115415325396aa7929999bf0b) (br 199 (k 6 11 0x2aa8fa1298aed6b2accb25aaf92d82933a3a3a28f3394c6c424c35dad64d95628f33424b58dd0c55d325396a6fa9e4a6670b) (br 69 (k 7 13 0x1095d95f6337ca32ac669b2c316a5e5092d576658e12d4cd1315fb646baed8630d262b7792b78742546426e71b11d8d8b1a0a51c7d3d455974b0a597e82a7abb30db25a94d66929295826accc2549cafcb76c95a5a9ba266a7ca5824a5c30b) (k 7 15 0x8d26484b847099b1d1424899a4bdc298c1460b223350598929b0c5435d76499568590965a5ed507320d435d8bb36546498cd30460aecc999933558a3abf1b4ecdf25f336191b29a94a0b3323b4b6585bb64c938616236a364d7352c9b24d43193332aca1a5e99b0c9e99acb13382a969ec2f9677)))))
(br 199
(br 133 (br 159 (k 6 15 0x4c42fe62e1364c92bf374e4a794f50d5b29f615253db194127c912eaadbf8cd64a73291fea2cb498a8a53ec6a3ad71f28f1b0d5366b2a3abea1905a498a26270b36f24c6ab1d) (k 5 9 0xb558c50d4f94b7c9bac6a1d5c2637545505a0ad65ac6c64a8e53d6332652364c98aaab33)) (br 161 (k 6 15 0x10f27e8f9bf5b11f9fa1e9b0c92fe823b9725aa12619299f9271b21e3649316acf2c636a31478daac4fe363fed655ccc5aa1225f454c50999992364b532586bb) (k 8 14 0x5262a9ca1296a335b149a295a629fe8b2ac193412d56bb193f2d52632439a3e6c9fe4dafc2b50e4db3c5068e848d99fb5d4651d5f3fca3ccc64cb44fe82a6cc498ac31d6185c9ba62d1c62c3c51931566e6d755c6ca094256d476ba126e9725a8d7414b96a99247c50b742860a4a94a98ae4b5304d5326664ccdf2d4c961aec1ff412833f426528f9572de8fcfe624fe6e18264d254706eb84aba0a92a6a73154145acab9fc645cd5bb1a9e5655756d7753d63a4ca427dc28cc7e66cb)))
(br 159
(br 133
(br 153 (k 5 8 0x29255547709b31522ac94b45e54953d43b199329) (k 8 15 0x14153c57a9c5b19c6089d5fa2c8ea82514956fb2c669565896e5c9ba2b51d609b22e49b2ad7e28592a315e5ad41658a7304b7458cd374c1325467327653c649aaa71bb4137f062d71f15920653314b432e6315262aac76c68318a5b9726099225cdf65864b7c5cabc8bb19755bd6b15f63d98b1ca5374b51f1725098abcc77462c6aaa3e3a942cb364c951a4c2f36332652aa864ac7299ea729b8acd8e624a65a052b34d9354c5accc5495563a5563743))
(br 101 (br 165 (k 5 10 0x22a9ca771f4dd2d22a6299a5fc74a0c6c4de2a58a5a4763e9ea8c9ba3773) (br 153 (k 7 15 0x5d4a4e0c335759492a5896e528b16a884ac5933b13130ec68796346d0fc195b2eb8355cadaaf6115556efac4b07639dd64709936b149586534d28aa6ab2a4a1e4c4c9526aa96a3628b29324b7ac69dd663347276d5ad6555795b54dc1995ba96b2528ddd4ee4ed8322ae116270e56b214ac12d4c90e655b854651d6330ca35ad7f41) (k 7 14 0xa0d6d5f10f2d509949098e8e12d68e4c537a0e0c2deafb0e52a389ee0dff9b0a4ac2b7ab6cdca53129b1f618adca53147d47a3061a13592c4cd94a6e4a63f930e67f9af730a52dd2a2b2c51d4a761ae651d1f41884a9e7314e62b0c83668a3ab64263f6328e830fa37e6262b0d6229d83162a6ab2529931f14e58d6c6fd1c61a82a7c55473b))) (br 153 (br 85 (k 4 6 0x18a4eb5d0f51c6099a62972c3) (br 97 (k 7 15 0x4651f1298aa5a8ca3f5b032476ada9cad2e4d720cc65b851a9c5398a5c8ecd720c565ac51d845bd6c832dcec2fcb728dae64a1ea3a861cda741ab71b1732f8ee5f8462fc6698aad1d8c52fca34f6daa4894b5cb7ad9068b) (k 4 6 0xa3e0c6ba8eaadbc43ec2aadcd5b))) (br 141 (k 7 15 0x15547c66972335568322c9491d55d0c579569314e35d313256a307294c53ba096157cb18486b9b264d049ee1d09d98ff4ecd72c49db655b47ee63651fa1a8c29ca1398ba58919322a16496a569294753123ac962947324ad6097207394a32c5274b9305ae35cc92628e975b2414a2a0ad915a93263152c5c2c3) (k 6 13 0x4a4ff4748ed652f21e8fdac4751f37ca32d91d47f2637ec75b2ac5698a19a609c264a9c5ab5cac992a3b165217473292e1a292d4c4a135ec229a9c8e26bb155628ed9304a7315733b)))))
(br 79
(br 133 (br 111 (k 1 1 0x129) (k 5 15 0xa34dd4351d5f8da5aa5d04416835729cb517f6b53c564e13feaea3a9f33)) (k 7 15 0x58d4328c5f942192bf35d1f192634d8bf4195761cbb20e862fee62b526558ff61c5aa12d728284ab4b951c6c4ed43c3a6e2e68e2e4a3304c9374a11b25a9ba64afd765ccbb55ccc6f9061aa50a8282c649d9af290ab9dc7e661ab412c6abc242aab6afabae1d479dcce3647d3d1615ad159da8296cce96cb))
(br 69
(br 133 (k 5 10 0x4cd392257e4a55ad92d435cff94b746b9aa1af296eb0453e6651e368ea3ee1) (br 97 (k 5 9 0x1a32b6b31b13b67926e12d4cd1472fe36d9196274cf7096a669771ae41a85b333) (k 7 15 0x424a09326fa124d98ec62ed0661d4b37d473b082a347728b3d6c97e679825a9aa42470c3cbf20a49ad6a6c7d964dd47331aaab05320a5fa0d5b2125aa82cb0b542596931a74ece651cc69bb18a6a9ce1504b523f095195756c8f9ba6096a6aaec20ec6ada8c58d939db2e6655d7f4dee64a55b105304b535576424b565d8c9d95687a8e4ed973323e9bafe4dee658e8eada8f471b)))
(br 59 (br 229 (br 133 (k 3 4 0x129267051934b2673d) (br 101 (k 4 5 0x1334148ab348da528a9af3d) (br 97 (k 3 6 0x37d5f53d434bd33) (br 85 (k 2 3 0x1335cd43) (k 6 15 0x1054bd4b0e64182dd052654ecd35ce1266a095ad92ed46c9c6d431335da869314728d938da9649a869b))))) (br 209 (k 6 12 0x2d4a5a7a82aed730c18d9bea3286ab24c4edae56a1ea38c132577331aa9c8b76c9c264c2c4566652d1b9893352ef22675928c99d2ccd6bb2c2de8fe9d9b5ad7f4ed478d9bec3) (k 7 15 0x2654ecd35ce11475bb0ea0b64424b56b99e6f9b220d436a992bb098ccd092d4df5da4c33e369b0dd8daac2ae669d96f67d7f136cf3fe366fb0ca38e15352951d375bcdf99a96cb29633e82b58ff999bf0b))) (k 7 14 0x2528d0d9949d5412048d9096bb848da16c919e6e9929e97ea587f9aea320c9b8d956374c9858c9374cd6589dc6d87150d933522375420dd5db64cf30ccba0a6246d2f70c142e5054f49526cdd35d76499562ed1d35cc985996d5)))))))))))))
(br 101
(br 153 (k 7 15 0x2c4e112a9ea5d1504eab5157094a4897e8c9622c4bf64972a311f518ce458fe28d7b42d3d4b8e113aa5252c2926d78ab0470a12b187d3550e4dcb19ae63e1e9bd6458b54bf94a9a5e58f5345190763a38b1a6e5f8fb2985b348aa5a1934792a32df) (k 8 15 0x29e9d3fcdf23e8799a6fd8c92dcc8ea3ea32ca262dfa3a3e09d3f962334c92c4d7290b1274abc1c546f91660abb47182589925c9571f51851c7ca3916ff18287aad073b23e2127f0cd64c9752e12aea9f1f9dd4c3f99a4b87f4188310d3a22a7f2766b9ac92916a0d1c4ec8735f06a3d4c64c7d460ae99aff62d3b3164aa0e0dabb98b997d8354ca3146ff26d2653c6c09d70992a32364bb06822628ea3e5c8faa3a78589ba6297264ca52d0937098a64c75be58d4f0b))
(br 85
(k 7 14 0x15a8e982cd2e4df17f94a3e96866ca572dd19ac52fc47d4356850c815693650ac475012b98ffa18b1ba97345a9d9a14e518eacd5f822d9a4e96aa70a726c676693abf6a9ae2325898298b342d4af5cb5d8b1b)
(br 77
(br 157 (k 4 6 0x1cc326528fd4c830af35ea71b) (br 141 (k 5 11 0xcd0cd20c5b1cd7e6b8c51ac7f42d5e2e4c94256b530a743d9a6c9ae57d0c5f95e93) (br 95 (k 0 0 0x0) (br 91 (k 2 2 0xb91b28b) (k 6 15 0x22add3fc7194a72df3852d474d90ad314731fe528eb240916296b296f8cd386626ca5a3fae51f08366916a7)))))
(br 73 (k 5 9 0xc92fc648d96288b709ba3251b539294b51d23a50a5ac96f88b5fc2cd7) (br 81 (br 141 (k 6 13 0x334d909d334ca2dd1211292b04e2334fa334c95a89d5cb5c27489424996096a5c99a35db29505cb659a3262a2d50a1b270c950922c7d22a4ea1270ad4cd2e5ae58ab4364652e49d6b8e6bf) (k 6 15 0x4cd1d669295ba5a8f9824c96ab9172e1172df17299a5a8a96e8fb2416a5cb34c9948668fa5cca56e96a3edd1925c9c26c93abf)) (k 5 11 0x6cabcb50ad66adc4a489244a14e59a6f9c2a7139669be6c83bb1b1429a66347290ec9db1906bf))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 0 := hmem (90, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, false), (94, false), (139, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, false), (94, false), (139, false), (144, true), (79, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 80 = 0 := hmem (80, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, false), (94, false), (139, false), (144, false), (149, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 0 := hmem (150, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, false), (94, false), (139, false), (144, false), (149, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1.main
