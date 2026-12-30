import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1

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
    ClosedState 116 238 (0x1020084000000000000000000000000000, 0x255c771000000000000000000000000000) ∧
    ClosedState 116 238 (0x1020080480000000000000000000000000, 0x55c775000000000000000000000000000) ∧
    ClosedState 116 238 (0x1020080400200000000000000000000000, 0x55c775080000000000000000000000000) ∧
    ClosedState 116 238 (0x1020080100000000000000000000000000, 0x55c775400000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 103
(br 84
(br 175
(k 7 14 0x9da6f1d4351f4c51b133acca48ea6294a3f3d23e8da3a9d91b2ed3f81a1c52537a2a5299a069ea1a29e9ec0cbd2b34923650c363a8fcbc43499a37035263a2b5078aa3ecd23a948c98f92f50529a9941477064a51d4eec64f6064be67211538da064a5be6a85764298b7ccb9d84cd03a2a7ac9244d797a8f13)
(br 196
(br 144 (k 6 11 0x97a468ea525d17d5663a409c464a52352824f63a94a142e89ec750b8525e57a0e46e3a4ea829ea3ea509a9ea52b5) (br 102 (k 4 5 0x20f1518e5520e5595ea514ab5) (br 137 (k 5 9 0x2faced52d481a5e8de2c6f99697a37750559bec746ea637d1b8692f46e06990a56fa36af) (k 7 15 0x1ed0737c4e537a2aaaa3a1aa09078aa5a4de3b5923e8da52237035c4bd8ed2c96a828d93941e5228e9dc0e3b3d0992d84ca3a5b4288ea14fe48881a645d23a85004428ba131fc91192a097a94a3a2510d47d92a0a5235a2894d151d41d7523b57244aa474bd5a8bb47491262689225d262409e54b2f))))
(br 189 (k 8 14 0x13941d1b3546fa3647d4f89a969e99a10a52b2c7190d04a091a4c85468b715b52d4892347d215d91b2ecaf6b8beab3455953d19647d7592325412f444e8aa0a5ad51aab556cbc55565585be6a865ab455576722ed715fcaece4aea1ab2b265e4852f4f60e44d218dca491a3e32f6a63868ae32f4cd1fb993d267212a24ceb72f8d83ca7ad12f4cd1265dc0d5b1d157286b2b3a36205419e85d9742e8ddb31be59a6d4f35c55966d99ae4f978df41c992b59b47) (br 82 (k 0 0 0x0) (br 203 (k 7 13 0x4852f09d4a65ea5a7a4a56190df497a9651e2631e468fd9c17b41a2a3acaaeab296a8aa84a59039ea428b3344751faca3640e969e95340d5d9788d99745154a292285197152d626555152d59a4c59d1c5612828edd4baa838523b552d64351) (br 210 (k 7 13 0x97b5497b24bd133979395767a4c55d54ca189ca44f5a250c748ea2a9113f6756194a7b213344e50746d472cb2f648b0c852f9490d2b5391394bc72aca525d114993263a23b1b2b45155d1ea7abaab72f2ca5d996df5e8b5d654b2528eacaaecbdab51) (br 217 (br 168 (k 6 11 0x1154346f99683a36a38bed155d5965ec90cb89a969094556e5f2927a5265e4bdb525d1b90c742ec7b476364c95a17513245962eccb6faf4206b2475655765e4bd0ed5) (br 102 (k 0 0 0x0) (k 6 15 0x12152d1d4bc246ad27cc94748d6892240a436723ab2a5e4ea7ba9252aca7aa5a3a4750d978856756190df44767aa590e276428b09cd1595594b5456528e865ad57aa1))) (k 8 15 0x204a134441e5259e3b3d23e4f63b4b504a9a5237d1b91a1c86a0650726d49294750dbe891b388ed95752d5432f123d49234bd03c9864b44812444cd3a94d06ce2ba86ca5412f5431311b4bd9d586529e8851c53b21334919395751510f1f4cc99c76b22448ead533a58a4a7f2347d29206a4c74c6d765e2931d5067a21a99246df32c9bc6caecbe262528ea1471584b8a3aa0dd442aea2ee1410a8147575a0d545ead642554991323f95a83c54b566d448eae29090228b2f2ce50c4c9fb3a38ac32194883a7329564585b590c744ca73855d5459e88d26465514d54e8d54a49ec762a12f949218e9134868345132a09414750b7512951d41204aa505294754742d548e929476364a60e65c5420e8194a3a4bd7ab511daca624a51d4c55d97b56a3c1))))))))
(br 77
(br 102 (k 5 8 0x30cbb1dc631b48ea7e2b5259186fd46761f636c711a5d94a53a2c45aaa9294b21) (br 99 (k 6 12 0x15b6743c8d472ae6aab26fcfd3b1ad1b24a9da7e8dcf45b67292a226a86d4782b65298db5be8d86fca49bc8d1bbdc4c6f8f692a3721) (k 7 15 0x138c648a7e2052d9087f4fae4ad22c3ca5e2462645acc8686fa2283a469f9081393ec922b11475a20e64182613cbd4b4842b51ba993f135e85e9cc8348d1652d7b15a7948566af25c598d12cd5e45a744bd1b41c97b553d21d7a4be1a5149121d665ed6b59d5f53d4b10b1b20e59cbc52c452510659b7e42bb)))
(br 168
(br 56
(k 7 15 0x2cc4f51b409aa5653d1e67eea97f37d5b516cec713a6a8972ec9d2aacd408b3030c308d324da45abc66ab2bb818819e40caad244b95797681a1d135988715e398ad53d6655c4c88a8264b358f711265592e4e91d5a856b247557b44ac8df4a5418999b0d0ea469a256529434815a850573112351d4a4d1aa881a2899a7e9ec464b21)
(br 49
(k 6 12 0xb916a4455a68a525d09f888c2489a250a82752422b4d7948ada0a04a5a5ed5176c91aa568ad29cab6f92e37d3a156df1ec35a3d1b3558e40c8131d9a8d)
(br 42
(k 6 12 0x8196a4cd8e19a39ad6431110329474d5176c915a8d9aa25e3c8b324e26911cc876f92e4e92f4f57631d9a8d)
(br 35 (k 6 12 0x19a4f9566195e5dc0c4e99257c849bace9fb1c5cc348e99257b44399563f8bd2b55e37cd54e88f2b4793558e224c94f57631c772059a8d) (br 28 (k 7 14 0x669926197627d5f030a6358be3b90619512479aac709d3362294a3a64c846ac348e992409aad10b3488be43893398f23f8b327cab3558e4b8d54e8811e456a24c95d8c921465171649234555515579212059a8d) (br 21 (k 6 14 0x17657c0cb513f4cd9aac8ab89a7ac7081508815c9932117232c3464b442cd223f855c4cd5565214f58e4292e4e8aca44b9325761bc5d1e4568ec671445e95b59579212059a8d) (br 14 (k 7 15 0x2b45147555525908c989a7aa599a67090c8cc91755e2457644d216399b6f0bd13a52b58ba409445792e48a2a3298e66d644398ed528e978aea92c72048b2c29ec849f192d1cd85dc0cc728abaa4b21434a215f0322c89a7ec727d0d344579aec9b784cd3f88992a0a52c722c9f0b988a8264c0d0dc2868abcc324268ad4adac9aa7f) (br 7 (k 6 12 0x25289b450d484618e645956c740c31d5acd15645b7c6499a2e95abb15a4cabc2cc9f2ad8e126df489164b93a2b4d55d8df126ad2655e4859a8d) (br 63 (k 7 15 0x156618a15d9164893e4b93a2f24e90e649b48b579bf0315759e4681891a62cda3a7a9f93d23e668d8aed1d6737e266ab1c1e4814a4895a93a66929234815c8af64c84476428999b0d142559864756a1d55ed1) (br 102 (k 2 3 0x14920521) (k 6 15 0x1669117c87126731e48b116368c23c9124893227cb3648912257a24d0327d5aaf25c9d13d8197a59a1a49642bb08f46cdf8992590a7a45465ac9aac7)))))))))))
(br 175
(br 56
(k 6 12 0x459254f4b21ab71284c93692540c0c8eaf29ea53212366f89f57c344795e4593a6fb4481a36c7048dc46d206064a58e4a64230cc7869a28d)
(br 49 (k 5 10 0x12223d3a569424fad48e91264b3455b7c5090356aec2b5764e9476399a8d) (br 42 (k 5 9 0xad1a290a1a4f606b53349fa068db1c4cd1b8198ebb0ab6390a459224e8c72f57631d9a8d) (br 35 (k 5 13 0x1031125290e47b450d27c4fabc55b7c2060686b34bb26681a7e8db1c5595e639766689f346968d) (br 28 (k 6 12 0x5eaec9d2bc489029ea6290b1ccd0f24eb4464a42484cb408ee4fd3e2be1a14a359124386b4793eb530c59d5aaf6893f46d8e7f) (br 21 (k 6 11 0x97a7ea3c0c8360c94d4cc31766698f331a26f95f130bd27d764858e22656b256b564a557931205215659a8d) (br 14 (k 6 11 0x4798630cc93b87340c0c659925595e8b27c57c345c9861ecad57b449fa36c718e5d8bb2bcc7242cd33881294a20e689b7c64ad652abcc7336de31ccdac9aa8d) (br 70 (k 5 10 0x13e649265295aaf2745e8df90aec2950e4c67a90b1cb890298a42cd) (k 7 15 0x978c999c0c5c992529164893a6195ed119b0d27e8db1c92c8446d334862251d926aab244d0d4869aa994b4cd1b8e8c74352194864987032bd0d1bed197e9446e06565292bcdf688af8691b63955514b590db44be062be1a37d3f22d03274c32bda246d8e4f5794a64389)))))))))
(k 6 13 0x1725090e851e42ad727f15a21542bb0d53aa2a9125c558d55da7443a3637d1b8991d4a67a90b1c90931486524863a2ccbd97abccd)))))
(br 93
(br 84
(br 148
(br 144 (k 6 12 0x46ca0b058906ba4c9b27cca3e93a7104107e8dc74816091a585926457a850c13250b5511d5590e1a90a6099246a545b90e638936590a175452857ab5) (br 134 (br 99 (k 1 1 0x11d) (br 90 (k 2 2 0x354bd) (k 6 15 0x14b0b76acbc4bd4326cfe950fe43a5e4ae3419291ded7d6244a9847125e8149c669888362d1d41ea25096ea3))) (k 7 14 0xb521c48e8a8a96a99941304d56356545450a6345aeaf4a9906b1a46564a0cbd3da29454f7622552f4f71a504a39fef627a832bca1a5ea8927072d92f48c64df551123a08e3671925ea854650d6146c46e2a96a8ca2cbe664f497ccd8b41d6b3f11b37d0e2b64dd9d3f5192a2567ac7)))
(br 145 (k 7 13 0x6b936a32545250d6a8d25b91aa0cbc64c844091a2552f485922554b71142514d5224912d450912489747997893ace7720ca120e429f43b93e7329437a6d4616b5190af4ac92fb391610a5aaf6a228c44b7eca4bd078fa2a87) (br 142 (k 7 13 0x15b53d4750c5192b3346c31ccb2e94747d7945497d45aa14b4bdaa65a44a19c88a9aaa34f49560d24568a321c956a9824f60e5be361aa4aa8b51595475253d3065f032c2c0a829ca5ebcadeb295952d4911b39506a30d0a2a051b9792f938c740d4b41c40cdc9bc6e7a2dcc118ecb2bf1b4be6721) (br 163 (k 6 10 0x1394cd314bd2d146ac92b1527a9ba6259d4b8da3f5f0a34bdaa40a7a28d3d52aac51a96979155c51f6491a6328647e5e2dc8537cad354f220ca116e309427d106a526d46bd) (br 169 (k 5 10 0x86a2a952868da1c8fa069fa36a1aa299c840875e9671fa28a51931b9ea5a2d4a54b53390a1b2f) (br 172 (k 5 9 0x27b274e53722b2d17355abe5ec7d0d2a32123e90a1b2f) (br 175 (k 5 8 0x40d2149d3d15d4ce3628d674f4958a8c720c93525338f93d554a8d164341) (k 7 15 0x13347c436fabd1aaa56248fa5a90dc45150d5eae2c910a8a8204c65ba8c9512759e2a31e3e8716eab6a84aa96d511f6aa1cba3493d21d4a4848fa7a8724299e5498a3e97a43716482de2a30aa2a359ca8cbc8a8ca42cf5215ed0449d1f4fd4647d33436ce23ed53252a47e7a49d2d47c96c365f65))))))))
(br 147
(br 144 (k 6 11 0x21aa6dd58529ab5554286c12e70a5356a2ef4353561aaca42de5e65961a1a6e30ab0d0d4f4c69a2634d586ab332c25bd6b5868617b41304c92769a29b852d56137d5594cf46fc7d25) (br 129 (br 158 (k 3 5 0x51a0525102ad146c1) (k 7 15 0x37aea60f2250a8c8ea8264961a697b2f07f1bd4656982cd5645694213f5f53d3f51b225051d53525978a6a8cc72b59a475395352f496b35114a5ea4a56983791519799a54525ac9836f09cb248951a4a544b96a89f60d942734f57c7f495462559128ccda18a8c7541524a8c965f331461469f57d3fa391dcf887c88c1ac99b5b)) (br 134 (br 151 (k 5 9 0x4c4bd4a45ea25912e4494b5118b55ea84a5b16b5961646f6354dfc7a7e59ade91) (br 102 (k 0 0 0x0) (k 7 15 0x245510ab6f8fe2e53e2928ea849111241a3b51ac9474c515dd9152f46ba4691d684c7074748d294ff3ea30dfad8feaca1c4492222b5950a62950776f93eace4456d39555378ea9a2f4a1326b2b7aca8a82f5be1f93e3fa8c534b5a8a626494f46c7750a568f750a79bfa129b8b474af9486fa3a4fa8cb330e8f4b))) (k 8 15 0x2554d21c998f25a8ab46c9b956a337d4225ed517455a8c6a8e64088ecb488912be8f87e4fa8d8250c599824fa8c51e7c509138d16c50d25aca96ba91b2ad5b2ce5e91ae8c31824fa8ca096ca0ac2911be28d56b7891305aa9bd26f6bd1925e95a584ad4e68251daa26f414b53d4e525aca9a2844fa8d59336464f5599488e94aa114a4e97b411be69354792868da4a66a7a8106f295155d5462244d456b2912e692286a4d044a99aa12bb511427919a9ea3a94a04aca9a8ea44b9c29916043267b415346fadf234a4474a332d4250ca332cd5a095960d3d4084aa8ccb4897349bdb1cb18af57cc3948c3a385e992c72ccb0a9aa1d2461d7cafac8c95645998e4a96b2928f4d9e891a8ccb6685fd4661a837320c6ad0c4f766b348e5f3f))))
(br 91
(br 96 (k 6 14 0xa9d144accc5b123a28b75d29ea310247d292364a5038523e9d4a855a248d274334c33aa044e8d44523615f292b9024ea56aa17aabba8a7a472926ea9cf68a92c849f) (br 100 (k 7 15 0x204491025b4cca3094cf48da634d475a54a84de221899a2e9029528285aa91b4ceea15f5110b294f68a92c842747f508954f53e5194f27c17e9eb7c8d1b4db1c4a91a508aa4e9866689292a6acbd0748e5246e2b0d) (br 64 (k 7 13 0x8912a26d4646e7a668a3336e2c70f2448b64f4793358f5327a6686f91361494d55e9163552b491469f30a8e8216523a94e5ec756a10b292753da294a5664a18329d6a30c444a9244f51d5a91a4e94a711752544c84a8a2a55a525e89b0a5ca65ec332d430d) (br 60 (k 6 11 0x24627b1c8b14a9f0c69488d476a290c34a7454949aa30af412a90ca51b5ea924f91d44475294a78be52896bd638bd26c75294af8693aa1) (br 56 (k 6 15 0x9528c22b3346d4348cc359d2a89085495420c7c184b88a6927a245d1d51d5a99a4f54a4f9172114a6a8b5174d594a2b0d) (k 8 15 0x831f4ba348ea46a84a53349d15199885295254a6425a897abe8f9bf1b133a9a426f92f57cdf8da6e57083308aa51aad42bd2665a84957aab124a53349d90a2c5a93a6aa7c142952d6ea14295b3853d42952d6b22d4a527642146a530e7a142a51f4b266847e9ea12943e8dc4b14a5f112c326ccd30889266a4cf42852b6712b591741d4c22493a2d49d44c8490b34d2c70cd276824a4b52349d334a590820cce4b946bd32c97b0caf295430d))))))
(br 161
(br 94 (br 77 (k 5 7 0x107204a316ad52b41d4552d54656a848da0e5694691) (br 42 (k 5 9 0x11d469d447545469856f4cc8ea1a8d9935128a6a96b2923b3d) (br 35 (k 4 5 0x2349096a8928a90946c10c6a0a8e91) (br 28 (k 5 8 0x25321204aca46a39251d47d46a448da3a92a9651a42c112a3e94e4189f2552529d1ac9) (k 7 15 0xdf09eafa7e2f9be28c91284df8f25286a422072f27cdf92d6446eca9296a51d1c4f90e51c8c4a9224194251b249089f28d8210ea3215922b439a8d421d5228d12213e5aa26a2648b52f83a86b755944a95b452d5424f4ad28e89928aed9448ceac9aa37512aa8d14d515a44c951a0f091a2b1a48eea428284df8f0a1a8a53231474714e41942c9318742f92f4fd866ba464399230479204912851a2b))))) (br 99 (k 6 10 0x5bcdf30eb7d3c59dbeafc6c5352991cfca48c328ccd5668e58eb64865337090a5b4f26d465692d495ab0315a28cad354c62434f1cf6617d4f5594f5270733) (br 129 (k 6 12 0x1fcaf0fc8dd7c872ac37abe35c873fa7e21e5e63192608c12ac8d2b2d5324c6451826b897ccd476a93c3f91a30541324d5319649795948499cbee235ebe4f55b438c155a04496b290a7a9f) (k 8 15 0x14d5051d1924494241c894a89546ca44a67e496ce27ccc53541b3af6a9a7e99cf4235824891c94aa246e7a4a53da98a296b29295112467e21ca2a4a814cc608df3d279294f4b271159535299faa69ea6cb8aa6aca5e4be3a476824be9a1928ea552d17264d14b52a35594881234c9496660fe6fc1d3f2bea6a83339e98c4f4c994a6292a4624a8104accd2ec48a14967ac132d3190abaa9a929f51c5097123529408a10de3fa048d1d93746ccba984095f2956e7e354cd32c9e1073fa054f1c4b2247412351d53432d03291c76cd6f97a7f5b19266d1cc620e9fa46d532d3f0d))))
(br 77
(br 168 (k 7 12 0x21a9fc1d310a78886fc34b331e522aa61c452990a63372229c95a6a89f2be0e106a4cfd47231261fcaf818ee3246721cd5458df2bc914a8815051d868df61451b558f1b24a35449ab221daa81192458186495a50c0cee48453d3181aa69fa7ac919261a452a28c5ca82d559cbc8d894a6e48cbd1b0ce6f518915681bd469106f48a05aabd) (br 182 (k 6 12 0xd54e4df207074448527e94c8490a74bd2eaa296a4a62a25345594b55ea8421a7557d025998e4f9214be52b92628885e9672f1e448d036a9be950de6fa8cea4e9592551d8aa4291) (br 196 (k 6 9 0x8ecdd2f46c5e931afd1c4aa1a5ec54a0a42868a346cad5ea8427cc34a95f4097a90a444a58e4fa0631e1ab9) (br 203 (k 5 10 0x12314186ae2a697aafd1c97d956f12154d039b8bd97a373d) (br 210 (k 6 11 0x445815c54d13ebd0e290a22324bd4097250ca56524250cf494a3a81a471517a98a3a90a0651c954c5292f5218da5f5f) (br 217 (k 5 12 0x17aa0a2243463354b3254bd948bd9ecbc97c0c5c4c73f93e41e528ac8c8d890ca65f5f) (br 224 (k 6 12 0x12f3228894943555a09d492dc488d349793e51af498d7c4866eb3a8e9fa46435212f60e2f52131ebf290df9b94b838a340cbd8da47150c72ccbd9ba069f90397a373d) (k 7 15 0x9f32288a827525e50511475553a94492dc4496e2c0a234d0de4faf49086ac3495484bd9785ecbe8e4be7e9192f27d214fcc383ca48386529d412f68f6526e41e52a0a3a8189f91c5424b2154e6e41d119fa062cd3f2f65f3d0a31471b6397a13e51af51b839474951d8190728cdf5352553d5340d4b46e424a65f5f))))))))
(br 168
(br 56
(k 7 12 0x5653d1aab327a4f53f4a8950d54aeb6ce334b9244c9b8b1cbb91a1f90e5591d354913252a594c92548a254b2282b9274d532491566e30313a4756a11b75215452d488c95424451d2aaa68caa2d057248c849491a8e9ab0d)
(br 49
(k 7 14 0x1aa8693e63ae4434c75cb3495102639164aab45c9565a95a911566393ea104a90ea32848b27e4228e0663b246a86bcfc9fa92909271f09588a734f27d4628cad2f49f14642a84c92e4ce46cd524311bf844af4952cd219789fa5e4fc0c33c850d83864a4495224732e5be8d)
(br 42
(k 6 11 0xacaf49d186489ae66a842f542811e4298ee21dbe6aa0ec918e4aa1a4fa24b90a12e4ad3560610ead32cd5638b93361a7f)
(br 35 (k 5 9 0x13a23abd2752266a34244cd469e44a98e2cca741c9546b24b9) (br 28 (k 6 10 0xd544ad421d8ead334909aa8693e63ae428d2a5c98ec917a5693a354772b2205aa49ab49d4899a5c83b24c67355928d) (br 21 (k 5 9 0x8d30cbd27c3551a911e44899a43a044f98e214df10ea33551ac90ce289aa8698e4f966b9) (br 14 (k 6 15 0x5c9228730c9f1425793e63b2463b545195a2da8aa525ea8466a047917a5793e3b92ac92e4ce488912e45cb7ca237c852b6de24495204c92e5aa8d) (br 7 (k 6 11 0x325028192a4fa8c519264f992cb37c64972d5206ad17a2059256915255425c8bd35479204c930915184d51d522166a337cd54e84aa8d9a8d) (br 63 (k 6 12 0x872bc4f95e35d422852244855a256a66892a05732117230c875195a324b96ac0c21d5a659aac711a31d72669430d) (br 175 (k 5 8 0x8a9464bd2299c0c569aa4490a48af42e50a21c9f519bf211aaa7a7e4f9bec7) (k 7 15 0x1aea12f439b549d214cd1425693a6a90a6b99a811e43995e6690e2bd7ac918eb90874bdaa1d4ab49ab2910af53e5e4f95a13c9f6a93f1672f10e49c7c339bc9f518c925e9115a64a1caf2e5be48457c0c51a7e0f7b1664f91d4bd222f666555259091b2550363837a8d7f5ac4fc1c4ab7c5e8b3ba8c94a94d6acbef7cf06f9aabda99675758e186a789543cbc9f2be0629b2f474a6c4642263234761b97)))))))))))
(br 70
(br 189
(k 7 15 0x19a4ec8471051ca51f4757a28d664760627b5d1acc390b04790bd2ac9230581b391666a04b399a56ae4354ea3553a4762a9108fdad2f28cdf9e915178a6d1515a786099d2f214a6ac6df3b95aa111f4bd3f2453354d7a4cd1f4a6424cc9ecbd4781899a528fa8c9f2667f37d8f5f)
(br 196 (k 6 9 0xb31aaa6a3b032e24091b354ad4ab1c94a3abd1430d13da2aeb2112f81881146a12457a54d3f40d1b6393d4bd1d4a6435f) (br 203 (k 5 9 0x63d4cbd25e9ea3a5ec0c88d744ea2b0d27b2111b4be06a995d51d1d6392f4748fcf6435f) (br 210 (br 175 (k 5 11 0x92a3a97c0c50867324df27c8751a6648af49ea9e9f8fe4f9bec70b694f119ea5321) (br 72 (k 3 3 0x1d486c549d) (k 6 15 0x83254b327d463f93d90b0448582692429896427b216093a711e40fe909256722d8266a04b2875ba9298aa8a4295aa119ab9))) (br 217 (k 7 12 0x354bd565212432f1335553146d2f8198e90c44aaa7b1d1453557a4f5115855590a1a639454750d655155097329133525534bd1d5e92554d1d46d2f81911474a2a23299091154d1d51d0337d1b4fd8f5f) (br 224 (k 6 13 0x635556d4aaca5152744ea2aa2d842f5822ca22388f24089d48973072065eab4484bd474c9ba90a4451d8aa8b3d23a9791f1fcdf638579cc895e93e4a64232463ae48aa24f240cbfb1f0e486975f) (k 8 15 0xa2c853113e598b327d462ccbdc697157549a295551575908ab1dc9f2b4fec10acaea8ec85827126279129144bd2ac920c19495649c99215c6ce4599a8116663a4266ae46a8bd4850d475553a8d54e91d8aa446b88edd485595155167a28a8ab048537cee45545b089ca5e6f9462b146bfa5e63a795aa11254752f8192f21c6493e43a8c915e8889bf591bf3d3358e4a64229c90a248109a8a93a3aa4463ae4f22c699aa6bd12f99c0c99a068d9be9fb1f0e266bd486975f)))))))
(br 99 (k 4 6 0x5fd1b2ce3990ed532cdf) (br 129 (k 3 5 0x4951d4bd2114733) (k 6 15 0x1294c5b34cd5328292a6224b119991f979128e955476f22c661cdcab51488d4d4d20ea5c767a1822c902950f4611e489284b92d48da67552aa9ed165321))))))))))
(br 138
(br 147
(br 78
(k 6 15 0x133494fc65b6c689b686b246b8b0abea09ff494ed6b47c6b993256d90e1834126747a58d189b5436cd11e6ba9fa1a6fa3729)
(br 63
(k 7 15 0x44d594f42bb616095d6591f4c5aa92b6c5949bca6bad109127d32b28ea4684fafed2a6e63b04cb46cdf8e8db2acdf2dccb31daa0df3568f1d595a34919646a526496348d736aa3692cfc48daa648cb37e530d)
(br 53
(k 6 13 0x23a6a8d5224228b66fd1cd75e8d532cdf4953e355236d86fa371d355a34917a6d8ad51d5563868a937f51d556f95f5d282aca533f06fd1cd75e9aa35e530d)
(br 48
(k 6 9 0x13d494b29aa31cafa094144a535d1256d99a9ecfc64a530d0c146ccb37e8213d596c2c132c639531b37e3b49)
(br 43 (k 6 12 0x2525ea0c9135c6aa7ead13d344bd36e931d043a7ac72529512264aaab3344dbae93d9f860a364c9971d4ec6bb545992aa590e5799b41a4947554c94a61a75) (br 38 (k 7 14 0x1926bd748e9226bd250d11d5067a668cb355b689dbc5beba86e5c35676aca4615b6146e528ed6c585825253f4363644daa928a36f9134f4db0c335d3f519b689b0444daa4ca52b513f51b7ccd3ad1c6aab29da828ec7c1aed54969333) (br 33 (k 6 12 0x37e8ebd0dfa3d05293555517a948a36ab5c5e95e910cb37cab9bec117a6f982d5266931d1aa3367ead0bd2b6b6558a32cd4b4f4d136c2ccd75191d6dd25824955e4f53f6f99a75) (br 153 (k 4 6 0x12551c51cd76a959aba4b49) (br 143 (k 5 13 0x28ed5594c928f592baa4bfc6a982a3aaa6493e599529fa926dd051d) (br 163 (br 23 (k 5 9 0x5ea1b1b55d250b751a26d5146df2ae2530d4fd495a8a336d136399a4f5be75) (k 7 15 0x89b1ca91224a96a6f99a4a5130d3457b282ac9ab4916edb1873f17b51aae3245b6390d5256a669be0e22d9bea30d143546298c7631366dc8d7344cc34486c284c94a61a35541a48dfae892cfc929be6ad24c7ac66fd7494c35122513d9f8b0b04d137eba2d4df3361aa48c1236abd8c7116c3c99a51b7d1239)) (k 5 8 0x659aadb335130c9356764eeb24ed4f4de4615a6bd851b9488dd263b5b)))))))))))
(br 91
(br 73
(k 6 14 0x99234d52264a9462bcdf15aa3912951e456b34a38884cceb7128cab4a63a2471328daa2bca364b442bd6f949fe1aadf2be468389bac3414c5238dc34b3)
(br 83
(k 5 9 0xd51525a9be51af49f14661c3451acc226664c946db)
(br 78
(k 6 14 0x1d48d15a993562666a7a5183555a4fc4ca34f6bac718e9c93e548a96a9af4915e1a4af4f8ea48daedb0754e49f4c95250c344daa6aea1ac9)
(br 68
(br 189 (k 6 11 0xa16897a5499b3355c8998266c6c27da26d91b86a8ca7a7a30d13c7866ce5334f6f21325692a6926ccd38894c4ca323a46b366ec713d254cd4193655946df) (br 203 (k 6 12 0x6194648c9da8f132553d28ecec715a4f513083a091acd6393e54d4c37d398992a5194b1e4a3889aa5e8cd1064dd9d2330e3ad11419995758d1fa3a969e89f20ea6aeb6c53cdfa38d5566724f9af0d) (k 8 15 0x16344d072529cc6cb1986b3c7463c7c9d93d6897a5853d6158f2c34758db652ccd36ea73329661cdf58e4637e369293763cdf3592337c9bb1ede4dca4c8c94c4cfe63d5758cdfa38c38fd441ab374e53b9196337e528e8cd2acbd8f9394ed3d47cb1c746d87d336a733aff04a5a0e899538da3e27ad136c6dd4e6637c63dbc639466f9ac61d1c668db6b9fd1fa8eccaf971689525e93952d5158d676d88da8c8330d234ce9227cad11b63892b496b51a98992f61ba5)))
(br 53 (k 7 13 0xc11e4306ceb8b1c2558e6099b530c7508d230502668f34904dd9d8ea9b244cd1d9ea9689a466184accd234759ad1264334c34ca525e9aa334af41d9268c344b98e57932db2262bca330d1368861b46924c8d1868c72bdb67f) (br 48 (k 7 14 0x2264a83687633a659a518c2ade33a64c1b8b1c51902648f35d18f490c12bcbd4a52aa5929324d5898f266b444a91f255be3c946b30af60932db079254a325313335a2254a987ec891acd2526ac4d8e47d2341db67f) (br 43 (k 6 14 0x15e95334a3c4c51a26d11af0d15e55b6c28e2becf132a73d0d2288e240b34a3638a31e6baa484aa5cdf1e4a359857b24a18682bd82951e46ac4c4cd4959e3acd6884b946c12bdb675) (br 38 (k 7 14 0x19aff17c6f19a51b7caf35c5189719c5b22ca35ed8e8d9bf470d5a64b5344c1669b76f11328d8e598cd68a926d8db346bf330839a26d9f4c333582348a31e6e31f1113251d08189ca5a2284d141e1a1374cd47949ab133358e4cc774f4d141db67f) (br 33 (k 6 11 0xd22e88f4d9ae57c4c6ba8c7906d4c90286a9226c8f205a260b34db0ba28d2944da22bccd86857986cd15e668c66598713638831ddb67f) (br 28 (k 6 12 0x1a286b34db0c72daf6b1a968d9be51d1c25d8e344bd8d9be51c7c5e9b617a9717a9568a933319a89aba4f47741db6262a9a488114694c74d5325a23461a7f) (br 23 (k 6 11 0x2aec746cdf0d26b99a4795e54dfeafccc9e96712e60b445ac359a599b76f0df89a963c8839f546669b71f23a284a344da23453e14cd141e1a335136386b95f3347d0748db67f) (k 7 15 0x226c758d4b46c4fa8c66946df0df2d626a58348fa61b1c973052a3c85ea0e7d51949344c1669b71f2bc579134f4b392ecd688791a264b34b3a9857b453d265b618e59b4b1135541a4ccc8ea826a841c44ab204c328c61946c935451ca437e5313688579869509932481236a6a49a2cd167a093794a8e99c4d8e37d1b1428dd84d141e1a0be579af3318651c7c578ef2341db67f))))))))))))
(br 84
(br 68
(k 7 14 0x23a876395a28c7965b54810d563a341e5aa56996bd1aa558639a2d5438d59484f956c12b4b533502304ad3351a20edb44c7921d7b7b0b531daa4091a5e8ab4a48719a812348daf6f7b309ddc559305aa3565235529408cd468c12b5515ee943790e2d4cd4091b40d7a3351a3551b41cad2bcd7344cd32cbda8e5c28c876aa3627cd52351d6095a579a212640b556a2359a5ad572b50746d7b5f)
(br 78
(k 6 8 0x13256b1cb332c658c76082d568c1544814cb246095a65a3636c954ce0f292be2ccc726db63c86db1d0ed5)
(br 73
(k 7 13 0x5a982598ab2b4b3a3a46d52349c9aa83a3e8d9712664643b246095e6b96620cad659aa41c998b298a6483a1d92326a21335393ec935cad2acaf272cdafd04558d732cafa49662c255b04d541d1b818558c7336dc744b8d721d464fd5f9995e2b2a9cfd374ce0e4fe3729)
(br 48
(k 7 13 0x992b5074f4265928e95abd36cd70bd519b656b54b317a3db2c35c7d5192ac11326d9076491acd0f65691d609ae6a9a22ad960d18eb04ad32d9a266a0a3b5f1b666dc448971388b2991aa872966dca5927f)
(br 38
(br 83 (br 102 (k 2 2 0x11e99) (br 96 (k 1 1 0xa3) (k 6 15 0xfe13ae2aea06a323cad14656af46490a57b6c5690ad703ba1ac95195ad52cc519b6cb1aa48996b5))) (k 6 13 0x26c772848f13650a7c6d91e4bb0464916ad2bcd115ecd1aa4cad44d9066a91e569828db1c17d32cb))
(br 33
(br 63 (k 6 15 0xd536c8f25c28592339063ea8c29d92d70a36bab4ab2bc57b446aa266db1c20db689946c10c94c5326095a4760ecd09144cad4c8c73d956cb) (k 5 13 0x20c4b09b5191ec935c519b6d510281922ad2bc28daab52cc6d8f6cb08f6493246b34c1))
(br 28 (k 6 14 0x31caf35cc9304cb0410c682638916596a25ca3608d521da240d9c91a3a5c45fa0ea44888f2b4d5639a25a89135d975114643df46095a83996cd) (br 23 (k 7 14 0x4ee7e4793f7fa8c4389e4fc1f55c7b51c6c4196699a5c59abc6698303192264ab544ad31cc9a39474b6ca196ffa993319b2dac8cd32c43b244295ad519b5f5468219657d2443b6cc7267038e89f9a2a321cc7266bfa0edb2a265c4e527f) (br 18 (br 63 (k 7 14 0x4fd374c5335ac21ca36a9337111328daabe9713193255d1c21d924693365267591926ac8c6395e569ae6099a26596558cb305ab411b646d1f48d375069248d3381c745a9566094656899325964cdaa8d95936e0f29) (k 5 15 0x1953d51a0e479314cb24ad35cb32d49895abd17a4cb2c5e93ec1131245466d982d5)) (br 13 (k 7 15 0x32c4f09e324599828335c919f89dcfd5faba8c3990659a5c59922af16d9f8be5793f0311d5593e31d0e244cb15a98b344193ec14c899a468fce499c1d1b146cb648ad41cc13351a36c7b20c7723c9728ca72acad146cb31c51b05aa7f) (br 63 (br 148 (k 5 10 0x1f5b64ab046896aa32b44c95664b2c17e66d546c4feb22c73f54db707) (k 7 15 0x51b55330c91eebe439564cdf441aa76b12a28dab712bf651565698e4c51f4cd934707f956d557e663348196d646498228e36658996ac8c27d826a856a64ab1a596668c13350260c8dd7c568da42a645092a8764d0427ac1344cd156cb2be924cd8e48d336d8d12bcc9336071d)) (k 6 12 0x2bc32ccd20d04311aaa0a53310a3649664a90e5aa4483a8451b0456a62488ad9c85ea8cdb25daa5a966659422b4956099a11))))))))))))
(br 77
(br 182 (k 6 12 0x6d93eaf15e6a9be4eacc206db28cab29c91a45aa6bad4c324644cdba38db256de27e87254949bf13222db3f851a7b1b44cae4dd134fcd6284913253ac70d1264db88992cd) (br 189 (k 6 13 0x53c519568d94e6b9296191b28ca75ead44f66e36e464f4db479258993d8d88f51b1c56a0e518ad28c872ad1e23c5e496bea7a7e0db8ead4a72f8decd18e4999a5594653966df) (br 196 (k 6 9 0x918ad2cd2ac94344894ebd07f2758e2b4ab2cdbe66a042d5aa648c7335024a97a99272b2a3a5e8a3275aa46e22d1) (br 203 (k 6 13 0x41c63dbc6f20eaf15e9f15e9bbfd4f18e59b7c0a76497b254a51d355079d95d54d039b8a3206cd54d4b59e3637e275f) (br 210 (k 6 11 0x4c9224a593711be66a0494a545bcd724ccd889ab4943494a3ad115a6a94ebd13f52e4a81871604a14c67689a6e4463617ab5236c930cc737e5240e3b5f) (br 217 (k 7 13 0x6b986b516a53af4c923a8db3427d925a894c6da25eabc5794e55b7c35b06a38fec70db2549f46d6a579a213eaf64868a8cb5618c924d6636c9ba36c19ac44ede6aab34715e572468d9fd8e1ff1b2bcc726492906a32b4d529d7b51) (k 8 15 0x1b65194e6b9a2b51a26babc22c9f5794ec9206b98e6a9946c720646d8e5ab0c8d98e519255794ebd1662451d272a3a3aa12b248ab4449229d639ae264812850d66863ad4a337ca72b4b36a84a93ead29c5c58e6d93eaeabc49acd921bf295c5652051d355a231c9928cad354a75ed4414240ca433c451d5658e6b9114759a18e4fab4a72e2aeabcb36491d6897a28cdb565aa1926aab33b54cff444639bf290d59da6e89cc468a1a51d8e5ec6c9bc76bfc1)))))))
(br 70
(br 182
(br 102 (k 3 4 0x81c44c9192c7) (br 99 (k 6 15 0x2b5469e9b689b04551326d2445598657887569fc245925c43125582408e4245469e90e3f9b643166509565795a3f95c6089125556569ac89ace6da7a9d) (k 5 11 0x21a6dabc9e8354eaa32acaf276064744792aa32bdb6c104a9d49d60acc4760659a1ac3)))
(br 189 (k 6 13 0x558bd6db04c930c94a74a717a60b7c60d755193fac92a6d93f4ce7a36cc3c38fe4eb1c5195653b34619666a97a28c9f2acb32b49115a7f6393a2b4b3354c96f99b51) (br 196 (k 5 10 0x324b337cd513ac7334bd2045ea446da06ae97ac1) (br 203 (k 6 11 0x4cc4491b4dd8f5d18f532729ba7a929394de768ec0c9d9fe4c5aa83a22db18f0d0c32b4911fc9d2cd8e31d0d2ccdb324d72f55e2b4a72bcb3354c96f96736d9b51) (br 210 (k 6 12 0xad2ccd52f4df0c92f4ad338dbb79aaacb1c63b342557114639ae661d246ad4d8e4cd3b476062228fb04cd324c329caf6d8c1544a14cc792448929d7a31e1b5f) (br 217 (k 6 11 0x44af49d1b65eabc8197a2f4af6db04c33344cd1b4dec24cc9da795ac719240d5a599aa5e9be306baa8ca397a48993135649536d8e2e30359d494fd9f29e55b1d9b51) (k 7 15 0x15ec9206ad1264eaccd51126aaf4df192288e228c87255422b4af11d124889135911324d52cd3d4e843ab4fec7206558ab63b342257a4e8db2f55e52c8b1be57c0c4ed1f5195edb1464f912bd6088ec0cdb435862c253a8caf2ad036680dd1c5199a4dd133315a51a371f1564cd5e56946390894399a6d9464310e2bdb64d1465695c4745944a7a5698427e7a2aee6569ac559864f95e569fc9ea758f5f)))))))
(br 63
(br 182
(k 6 12 0x5644dd8e9e9b7110ad585323c902509932924694c74539565698e47d92a9ab21639f9bf074dd132733346e522bcdf31cdb40e2259d4940e3b5f)
(br 189
(k 6 10 0xb516ad11a2c3324ad19a55c0cdf13e56843ab58646d56c716a6b8db28da26f855946d110747d46db29d8229c36d465094ec1649034cd8e23729475875f)
(br 196 (k 6 13 0x196d530ab892a3561a9906fc0cc75694e31cdb57b246f9aa64a3ad127246d1398911928c326458e7e57a9689b6d0d37cc794a3e40e3b5f) (br 203 (k 6 10 0x23621d5a6195657b1c579b65598e2bd866ac0c4ca526ac3494a8e6aa3ad1129475564451d579862cf3346d8e222a9acf3344d076d8a0a3b1b4f457ccd258191346e1b5f) (br 210 (k 7 13 0xc959464c8d5911b1cd8e31e0648db7110d15a9926f98f292531d2668f8a72acad324c76a8ff264c7326caa9899b6d4940d3fac86fb448fb6c8d993032668db1e2220e89b6d0d31e5218f4926661c0e3b5f) (br 217 (k 7 12 0x6d9aeb5113335564fb44df11146c8dc75a26babc539334fd6b4951b57b242ad29354df688a9acf3341d1f44db6c12068da4ac32668db1c27cd15a90d3459a15a83b24d5344cd819be1cc89c0d3f46d8f51) (br 224 (k 7 15 0x153132228ea40d05470c733532229037113249503590af2b58e6b987294741d51d94b44819b6688af63b2428d595a9926f98ed510d7f8a72acad324c76a8d5a991fac84cd5e6fb454926692a0e8fb6d032668db1e2252c61b442acd12bcc999a2658e0edb434df31e52236c730e8240e3b5f) (br 168 (k 7 15 0x4c9025093d564acc4d5ac709e9b7114a51d6393e86ad4d71294356a2d4a127c3aab58e8eb2c4c8ea2647340cdb88a3acd09f5a9be63b54334c313741d46b4a8aaf819b6186ad63b2431cdf949aa4a63ad1) (br 42 (k 5 10 0x28da24cc99a0e8fa8db653b0460b24c315656986c7) (k 7 15 0xdb51aa6c1344cd324df31c6896ac30d130d6a36c9f609be6399aab13e63ab44cd3162d59888b0ccd3744d1b94a3aaf185beacaa98ab2eab3a7cdb2069999c4f94e559b76f23699e1622446b2334c930e823450d31cdf948d140e3a304d12b4df324c76a8743551d23ccd5a8ad519ae6f888a3a8db44d757868abcdf6483254657b6c8e9aad1608a9acf3340d8e71))))))))))
(k 6 13 0x2b468abc56b3488932648db2473f40d0d338d715664b36de289aa750754459a689926a98463942648d1568c9579ac33532336226aa745796693)))))))
(br 143
(br 147
(br 78
(br 144 (k 2 3 0x64d3525) (k 6 15 0x1394f5250a31cd825b99689986205251b651b248d29460d4689b558e182a318c7344d634f95236d675d09ca3729536bad129a30e9664cc36d94d2967b3f1476a891284d1a6a8349))
(br 58
(k 6 14 0x12951c5348d4a4c9146d563889a7ac74f87330d13335b63057b5d2cca3a826894d28cb29a11a51a2ab04cd505134919a51e9a9da833f19237e529da4b21)
(br 53
(k 6 11 0x8115ad518e41a9444d8e9f1129e8e6689395066661d24a4af499a266191330ccdaeb6cc9ae73f25321)
(br 48
(br 144 (k 0 0 0x0) (br 164 (k 4 9 0x44a626894a48d3436e9a9ca4b1d2f541) (k 5 15 0x12d49415a40906a344d3d3258e668a5325295488330c91325b65997b5d1b636cff3f)))
(br 43
(k 6 14 0x51c31cc9518e651d4189ae6295293258620c91325b65ed7424b1d4e7065e9a239b2631d3d2f4d161a67492b6a5a762f746c9ae73f2cd21)
(br 38
(k 6 11 0x35525129639665d4a56897b5d18235722a8a82205515067a598df46c8e9ab39689475069f49186504ff3f29a6fa4b21)
(br 33
(k 6 13 0x22481495472522958e5491330db6122c714aa92f448b45135d0c10b248906c7106a3a728eaa4bd448225235947551595a2a791d4967b491566d9863fcfd21)
(br 28
(br 144 (k 3 5 0xaa9934d37d25) (k 6 15 0x1474944ed46898e628d131ccc920d8e6189c90648992a318c7344cc36d97a59d743555168a829e82454639a6661b448123b51505134927628c7320f46c991b49586b99673f))
(br 23 (k 6 12 0x4f4ff5e44f6931d29290d446da43290a50b24192349638a4906c74f87944d7a122a344d331ccc368851d6d4b4cc2454661a275d5edb6122a337cdb30d739f8df4964289) (br 18 (k 6 13 0x225470d527aa53258e668d5294c9549661aa64aa4cd6d8a95ed7494a82b985eb0d7344cfca0aa24e51d505519e8511a55968941a7d24949be64a4b21) (br 148 (k 5 10 0x37c44c7328daac72ccbd27aaccfc9ca7edb1552d69b21) (br 68 (br 144 (k 1 1 0x141) (br 159 (k 3 4 0x13b244bd2e741) (k 6 15 0x147054c753919c9f3446094a91518a0abea6a8f26399750d1a6a73472051bb19412544b244bd3458617a975048199d244ec689b7476a8d51a4a5a698320d7330d491a481a08c12a57b5d))) (k 4 7 0x1419ed745651d5067b494fd21)))))))))))))
(br 84
(br 68 (k 7 13 0xa52f4ff1f4cd0d55b9162048d318d54755659cd12b4b5284cd4388d3565231cab36c8b1cd7b7b1555256521ca0ab297aadaa949294697a28d3331c6aaca46b45555263a9ed442f5658d8aa96b395d56563a9699a7a59d4b5263b5f) (br 78 (k 6 11 0x17d10a9eb2499194be97d305322437d64d143293242a3432aaa42d9495192a50c1204d23994a0ad419566db1d0ed5) (br 83 (k 6 12 0x13946cbca92b2a5a8e994a88ca4127248a3b731928e91db98b996b6554483a910a6aaaa9c93e489925263b0723a4f9933d10e564cd4f67ead) (br 48 (k 6 12 0x6f8e64b9463263699b448eaa34936ca0a5291cfd210e6438ab31d3f106db28c876a8ad244874a8d5324ca12c913254a7f) (br 38 (k 5 11 0x50906a34cc8b23c4cb2cdf31c20d8ea09b6b71164fd966f8a8b7d3322d661e4a33356e93) (br 33 (k 6 11 0x55a5c8b28c2ada290c6c5290edf29f3f1aa43ae264a3a1dc64b46ca57c9921caba88a9bfc3712c8ed8c7344c879e8c132485194b5356527f) (br 28 (k 6 10 0x60b7d1b25c64d442acd25c946b7192cd146438df31ece23d6721c97122ab2f855a447321cb9a885a9a47d2e4a55b8cb2ad9a7f) (k 7 15 0x4c5550d153c83cfd144ccdf6898ea4c7421cab4edaa28a98a76d5409322be2890e55a76d532499129412e3234eeaa36cc75263a5ed444bd4a648ad326829d9498e97b3d12eaeaa690a7e3452132636484876f88d9bed14fcdb16a6a92a6fb1cff29))))))))
(br 91
(br 99 (br 68 (k 7 15 0x236c9a6713146559076330d3b29ea9b268da66ff14a209fe3e972bd051d8d4f44f0644d4fa096f5e8a37f99b7b11ba097a7f896d3c5ed8cffbdecc94881305114847228d7b335fe4857ba51ec474ad308a336e723452166d7c7f9be669723d97b51) (br 58 (k 5 10 0xdb23c410f62f9fe5299a771833d12aad1966d91317e82618c33d895266cd7f9fcbd) (k 7 15 0xa10a59e856899b739065a55254c8955695652b3461aa6b7a6697106558f6df0b92853d9c8a330d924f8d52555a9d19a518459b6619ff061e4cd28dfe3d97a4d2726495a26713266ff30cfe570cd486c648d47898966191317cc3a0895335fe3d8c92b53a5e98437d338995320dfe6193a6b))) (k 7 12 0x16ad136c08da29097a0974b3fd828b1b659a742e8f22d512344fe22479b193a9708b325821aa52ad5a25ec6c19da2909865e86dce46125cff30d82a308da9aa7a55256491baa8a515a7fc451d6893328db6cd051966391eda228d7a32642df))
(br 70 (k 7 15 0x2424cc35696a34fdb648513254db28d665eb0490b34509864f95a5c8a6d15553553ac70a12b4b93fc5698636d727f0ceb79aa9d638b929d9b510a32e58252899a36c12e5565e986538519873964c524db9ce056f0ac4f912733344495a6110e9d9866b15a4e56f172559cd12669d4cdade6aa758f5f) (br 63 (br 182 (k 5 11 0x19b515698632cd546d6a60972c72664cd7b5198e9fb6c4f52f5654d4a582509925c96b21) (br 189 (k 5 9 0x252d1484cd37c4f5562455a5cb1c518db486668d839a66cb5fcb1a3d6b46d8f5f) (br 196 (k 5 9 0x58d5a61972c728c20d8e559465ca4253b7c2536361d8e27cdb51a375f) (k 7 15 0x8eb44c32524fc844c87325c3453d6593d6a618acb0c4ba1d5a224ad34572c71a2a3266504ff63a4268b3463922559465ca4253b7c4849f525460e661a8db636f0eb79673355348666304d18d861906c2ae2a992990d8c20ec68b171b1986b3eac486c661ab7872c67fccd1b63d7c6f95f68830ebe9ba26c728d4b37eba18f1b4cd4b37ea6167afb1ca34f95f9093328c61d2db797)))) (k 5 9 0x92a9a9eb1c66b6cd12e23a92a409aa68a744f622aaa532119a93))))))
(br 148
(br 83
(br 96 (k 6 9 0x28d210c990aa69527c36a665192a5545ea149590aa44f555514649864fd0e422649f485527f1218d845c8666485be51adc28d6eb3) (k 7 15 0x224b726cbd3540fedb434b36a936b916a5c8d541d162cc91b6d2128a505316a90a2cd2a5acfd4610656cfd2e0aea6d926b95aa30ad97a76972729f9aa8ba583295544b6d074fd219989eabb3f2c242c8636a90ad474a95e9662f4db2cd0d48475167256485ea3586af097aaa9b41c658695290842d15255e8b7262bd2cdaa146a91fd96df))
(br 73
(br 111 (k 6 12 0xcb15e2856e4bd3d44d822a596d116e5595e65c343e95e2734f22d4b4bc6d16d0d898f2b316e4491a68992328eab8857966c12a6ab21) (br 141 (k 6 12 0xc951c5095a6497219c8b25d6e4d89544d862a47d5188eb4a951475513f64d155e27aa2ce5475c55506b254a3b3c756ad113d4be3ac6ae22876f59c5494d6f59399a8aa1d7eab21) (br 87 (br 159 (k 4 7 0xb92d4db4e4c31466095d42a8a92b2460972d7) (br 153 (k 5 9 0x1675b8fe5486ba9b44d710750eaa3286b4a86892ab893eb75ac84b3aa29296735d313f952db) (k 7 15 0x2ccdb0d1b38952a6a64f9666d96c4dd13b393e599b7ab1526893e54d4f6d9cc83a2ca096e5492fa1aceaf868cddfe50d375bd535455f89d2c6895290a46838a5d4e5e6de7c599b65492f54e8683a4793121978a5cbe867fa0e91e1cb78a6b36b395b6f978a5cbe862b5fe484a5abad130cc94966e23e477b))) (k 7 13 0x2dd512a4ff1ae2b5965598620ea945856a8e4f9fc3f9cd6b3f14335e5e4be9e4f9fe50ca28da90aa43f952b59fa5c152db1932135e5e7f90d346262347fd0c6493e305ae7f90e5caa454a8e4fad67ea31b62ada2908ab4696612f215b84ab44559925995f65a5ea1b6c83ac33f161aa92b215484b8e6db182569925caa4b73442555321518db59d534fd2127ccb2cc659726aaa412c8f17da27fadd6b33))))
(br 63
(br 78 (br 144 (br 162 (k 2 2 0x3252f) (br 194 (k 3 6 0x16a4a90264b0485) (k 5 15 0x93a6eaf86a83adcab114a30c928582952bca91942a6aa850ea8893eb5))) (br 99 (k 6 10 0x54c8cc3083449363bb6c2a6ce950ff9f93f938c39bcf44ddbe4795ec397b4defe59ede2377f10da191f6f27e8e12a6ad7468c364f13) (k 7 15 0xaf172a99164d91e4b9965587fd7d431ab276096a0eac957b44579725baa420511449721d481689420e6a322c970e64bccd4b2dcb4883326f69fc9d8210250b04d1324b72e552222c93444ab0d5edb1a24a861a64b9204a13456a6f9530d))) (br 86 (k 4 9 0x11392897205275a8c3154874a9aac72a485) (k 7 15 0x1464f9029095e1558eb92542ac8324b432dcaea7f276daa627caf0caab6889519d8e254451944f92a8590b041369f32cc72ac5f22c4f9066badc876a8d51149546902a910aa11a207b39214a93385198263a4a8135486a663a1032154d3f0d541ea2909030d2a5aeb5)))
(br 58
(br 68 (br 96 (br 147 (k 5 9 0x5551c9cac3551b6638db2048b27c9551d74a5946a3cfc4f92a5351d5a8ccad34d504df586ab21) (br 70 (k 4 6 0x11352d2f25463a8c1eeab21) (k 7 15 0x2dd39554d5282619fe2b4a12549f18e6fade861d18627c6da64955b91c25c9f28f1eada8210a4b8ce3d6a4a308c21643415b8e44f94631cb516a4ac84a35be94a09fe2426daa7554f54d49686551462ac8330ca35b94b2dcab7b10a6f93346cc7242df28d6e2dcab5f0aaa4adbb892a59d7168a7e143aaa5c5193f4b37c852564227cad28c95bd89f2b4a3256be71))) (br 111 (k 4 8 0x518ad89a7ac7484d114290af4cb) (br 87 (k 6 15 0x1565185ead4c728d33a6b4a16a5c92ad1286f231cd135cbd9b83210ab52e4952f642b70b72147b27da26b97a9b06d90ed131cc35a90a7117a8d) (k 7 13 0x9f9b66713cab0792d49e0f3391e84a956508aa3dae86d254794864ec716a5c9568da6673156850ab5a95a8b15a23c5f4fc49e5e9f9277fb6c2ae8631aa29393c39a1d6a9724e2c647b0c793561a9f9271cd1125cc39083cae4950e2ad2858ea3)))) (k 7 13 0x254e24db44d73246da1a9087321c90c9c43a6da25c88144532b507726db69e855d0c8d26e2661571434d19c8a13446aa36ba1863ea652e574d114268c353f93a42c71665183d2ac6963b7c44ca32558e25ca36d93d68871908b0b6c31ebad12dea3cfca199297c864e1024aa7ac70da4a8c340b6c09f4f1bc8f27cb9aa92a5ac856e22651d54d54951ac1))
(br 53
(br 78 (k 6 14 0x243271c48d2dc1551a888d2c2902b28693252a32481928ab28daac71aa2b6860c681264d59388f5b936b51725b93d2869da6e93c4d8e86b7c5b8e2938d734932af) (br 90 (k 5 8 0x272672ce8698e2f4512655e2bdb71d16e4352193b5cad) (br 87 (k 5 9 0x349325693695136bd0e24d91431d6e4dc944da4a65) (k 6 15 0x6709b154d5254da2d8cec71e47321456a2c5b91a93895595253558e970953558ea31a29f8a12f61a2d94627a89c9489d94d563a42df))))
(br 48
(k 7 14 0x13d1e46b9525694d4b666d2a8e9515460a143452a54a1a2e64242d54548b7519be19cad63b5421d136387126caf6da1b2513f59856b04a92bda212a47adc4ba4e99aa4af6d84aabca986841a67134f48708a1824546a9b4528b8527b651b68986b2510ed52558e35e429d)
(br 43
(br 78 (k 6 13 0x68ce46da42d72b436cd14864eaf881354e24686bb6cb35bb040d24393e9e127569934fc7afeafa7e4f4db7f8c92fb1c08a9b6495a6babc44d3d54da29fa1a44d8edf) (k 7 15 0xa331cdf1a29f9166d98e2848d2c87a25ce48d95e24e7f95edb59d2e458ab30c93b6d8214c6319c7330d8e6f88d1b64598e6751c74428d53052e519be830e63c8b626d161022ec853f4354657b5c15493a54b53558ead))
(br 38
(k 8 13 0xc71643d20c92c748da4ed72b42a4dfbd8d1b48d563a4235c792b56b6f18e2b4b5388aa4353f5764e214b55487b28d1b5b0992e4ad2f5aa228ca428c12f64a1b69f99c86952d72b56b470c7535aab29215a93f4865a16ab3a72a6b6d53486aa4fcbd92ccc434ce1e8af41925648c73455a6b8868431964f63c4c38902889427924e5a9166395edb0b32beaa32a8a5ac84434c789911284f249cc72bdb6326421bb78c7132689aa349027115e59a345a9ab270b3a28da515653558ea9ad822d148519444d8e6fc94368b2549a2d509749cda2ca1a68ad68e28c388815b8891955293b6cd10a92ddb7534fc1a48d116aa968ca5ac86669d)
(br 33
(k 8 13 0x3450d4ccb513759c6ad758e2bda22d61b130af688551bf253558e2d61aa30b563a1a792ce31cafaeaa645a7e8682a9aac72bc852e55287068ccd525193d1dc9b638b75a95edb0c9aa9ae328c935e8a5ac84619be6390d2a4c71522a56a590594c8d23d12e7236ccb2f455946c117a5b854d54aa6ab1caf4185190e2eb44a889b28cc32bef64e525356e2db15e6f98f0d034b04c32f50a328872f4512056b218e8389365b85bd853954ad4869525514354d6a54a1b552ba8697a60b55ae081928795a9aac721440af55a89)
(br 153
(br 28 (k 6 13 0x344a39024bcafb3965b8b6c2ddb7531473f0c928cafaaa5a5ac845198e31d3f54d21388c72bef631cafaf8aa25ca32bc4ba72c75b8c72bd1a243555f5651032d548d5242a69a26aa73555964e89) (br 23 (k 6 13 0x2ce90b2a2f69ab529ad50c72163b650a31bd6f57cafc195f2be823d9ff552863556f2d18e5ec946888151c9749c57d9db6a9a7e12e8d9466395f554b4652d6429d) (br 18 (k 6 14 0xd154c326e6324d53468edb4fc5aa5b210d5174691bc7b264e231c8e1ccaa16a4ea2caf28cc75b8c146897a9b215964e254bd2d4d55955289) (br 13 (k 6 13 0x344db0db5491b534fcaa96a96c8414767535aa4294d5a86ac770abe91db2857e0c90d047b3feaa2de5a2f64a89) (br 8 (k 6 10 0x4fd53484b387158d4d6d8ab20ea6214bd90adc25d391cd8e630ad40aaaa9102a3a9a1a52f534bd90acb27) (br 3 (k 5 11 0x2cea6b54852ce90a9ab50858ee157d594484dbc192159cf6486827fd5451e8654d6f2d17b25) (k 7 15 0x28cb391ad10ee6894349cca27d2f2becedb1b7530a96dcfc2048d2e4d1326aa96c846396724ab3b6d2124b3fa186395e71bd86aafab2a3a929c6be354c131c8e12ec724ac12a857982a08f6db59d5315ebd12e9cb1c4297b215b8a32bd1a254caad46a92154cdb2d50246d54428ca5a97b7d1a2a9d953f1aa978d14fe872d5488151d4d12a5a94d586ab215964e89)))))))
(br 163 (k 8 15 0x1271aa4ab1c8d89563aa4df132b518e5492344ca36a8ca4292725d1b52cdfaa8c72f4c19291b31c9728d6a8905e9ab256398225ca35a8d554844304ce4b8c12d54625434b543dc9489ad58e28dbe16a86a8c9746c5b93646b1c2558ea937d3a1b1b62654da286a3290a4a8c73064a26cd16a8995a88eaaaa9146df1aa2a52ac717a60c945591651ad5122512e8d84f24b3925d27638c7548796f91b25ca327e56d372d3615e6ba2a4b5868a396a3ad518e6fa968d947251468d9bf55448e4a9a1a6d85c982a35a4c76a8ca428a8b1e4a21a68a8c795a859a1a49cd563a8c58d8eb792ea5a3693c4c6a9ae790d5939522a52e3552563b6d3a2f) (k 8 15 0xb2aaa92dec57da46da263c95ab516ab28f26aa4ac72aa328795ac8424ec71aa5ab450d898c73c8a598e57d5465514b59086ac9d4b16ac72bdb69d18e25cdf2bce234471938bd548c728d1a13925d8e6fd0c4fd82b0a1a389a32718e8d11348cdba28db594953558ea94e8810ca31d6a6a90aaf8d5939c45a95a93954519276398c5e8872e46f6aaa451a34264811a4d5388652d4d5938929aac74686fd145b0f26daca6ab1d529d1782bdb68698e7157c55102a91468d17dae93d5f5519fa1b2704099365534d5a18aa5753f4364e31d0d4686dd159f1b64a9aac754a74735b))))))))))))
(br 83
(br 153 (k 7 14 0x6495652c849f196529925e81fd83212f53e18ca36d85592edb6697717cd7818989aedb2555f4306d966d52f56a1b64292a99668c957d44242af64890912af5e9aa1316d9164aabc44a0eb966a344ec979b745919419e96d969714f4bd4ec97c0d5f8e84993e9dc748d324bd90aa44f88f5bc37c78478ef2136ebe7f8548be27dae97c84db3f897c84bd8d92f3fd46b7) (br 168 (k 7 11 0x4fd2f1925596e5997adf1aa889665ead48e91d8191d5061acd27e9da7298a5e57d3b8eaa48192f505118da76989112a48d2f53b28ac95564235cbd1be66b36c956539928bd9bea1cbc5e96661c0d4b24281c6ca4cee3b3d) (br 173 (k 6 9 0x2ae819be36d1b40c51af67b430bd6f8bd5795f66a34276df4be464ee3aaf95f2f63611b81a931d4bd314b67aa9) (br 178 (k 6 11 0x14313e5596e598b75eb7c8e8a1868b930d6d81b345b936b516e3fb0440cdf919398d961604c18eaa48da0e4e65e96a7627cc94e64a2969dd2460c0e3b3d) (br 183 (k 6 12 0x2468e97b8daa48d9b6b72368188dc0ca966a5e6dd0c334b53a92d4453b6d27e6dd7c2764fc84db27657c0cbda18af3351a264df2d4814d91b4ecdf1be5aaf49f2ccdb5b8819b71d277214b5533d) (br 188 (k 6 12 0x11156456a7281cbd3b4c4a94b481c751b2a65e91d9dc8440cbda18df112cd2f536166df46d6e4686ac8d1b2c2c0c755347) (br 193 (k 6 11 0x11d2d4b1aae458ab2ddbf0d09797abe4edbebd27cb3246db09fbd89d2a6db0323a9da8697a5a98a22222a5ac73740d3b908aeaf454c0c6fc86373d) (k 8 15 0xcd304b72a55f0df2d536147033352f36e86af91b37d6e7510355d1ba18c3334c13f91a5c4bd548db5b91d446be8909b37cb750e462ce4a8d9529d25e41d3b36c9f40c46d3f608f25191b5aaf4819b65e956862ccc937c90956cd468ad2d4bd324814d8a3242df17b1b5b8a296a819b71d4c45057d5eaa6afa7e27c4ab2677214b5533d16a334b525a97c0c5aaf49f36e8615a2d53675236da50d1d4451baf86fc34db2cd6e1aa5ec8cab9b681c75521b64f86096a638197b4312157956569925997a8d1865e96a9b1be8dadc254b58ea7e97a6296aa67b8d))))))))
(br 153
(br 68
(br 94 (k 0 0 0x0) (br 78 (br 136 (k 4 8 0xb5214a55f565354246e2a3c94a396f2d) (k 6 15 0x49416582a4ae228965496a238a64950916399666a9432854b1cb93354a4a8a540d04097a49a34d938f24aacea5a5e8da2632c89b1c7992a5ad5)) (k 7 13 0x15e5295acd32c55840e3a7521525354e2c106d956c132e8666954b504b9d4632ac7fded822e59a8d196234b5294d5558811b6d5344cd2d4c6a909ca7b111713a897a69571d6889795e47c749f35e42b7)))
(br 63 (k 8 14 0x1564293e6bb04af3344bd1b44da229aa3c952f44db62bc9f2accb10aa5b04b5908ab27cd72be075f2262f8d12549f7f890b05032b5ae4c468ab51b57d0c36cd127d726595a4849f5a8d157d448e91aa094a36d3219266b5cc62069bc751348556a91114b455c7513688c927db3152d744e42b715224a52b356725513638ab31e06122649f4a91c4b9284a0a22529927722252994a0a5e52a5a89a233d6d9134b4b296a969ab1149da219252d052519296cbc5c72a92c46429d) (br 58 (br 78 (k 6 15 0x31cdb222909219ea4a7124690a4a4f551496226aa3449513638d5445b655642b70a53260644d8e1823892252942a892b4d324d56d8d5325a290c9c51e2292a422a93d41cad2e56f2d) (k 6 10 0x2f92eab35c4b95a9f0c95792e658a8b4521668909a31d324d5609c45692a2b4a1242ab2cd820d66ab052e12ac12b546304c92e59a8d11e1f4b93342b48b59c9f8e992af68966b7)) (br 53 (k 6 12 0xb9578d5609c42ad8266a34192af6893eb71b6204693545ca9499388a135ccd324a52e51a44c6bc843bb6d6e40ca0d246d204c7234a53546a902d14864e9d) (br 48 (k 7 11 0x9957982710db6099259a3452992a89134753231881c75134855644d3d47521afaa425c85334af28da290966b7156388a1304c9294af2cd1a226c736d215b851d41a2c4d554b52348552494c292b4d345494864e9d) (br 43 (k 6 9 0xc9182578b92b4b31a2afa89c42ad825c95a304b93255e59a3422ca3192af68966b7040a64a5388ab2cc59a364babd1a524d70cedb4856e27b033446aa826baab494864e9d) (br 38 (k 7 14 0x2b4b515e65966609c418ccba1954648d72ccc6146be47532a915a5c96657a3418c5168966b724e5b890d7c6aa4351243279d8ad0d536b3293902712dc8d0c789a3693aa53235cc92444469e32a0e68d1c811a31b28854b1c4864e54acca99b6b731a74bd) (k 8 13 0x46aac630cd68a9259adc474c931abe55aa45596a18283c0cd1388d14751b0c723548a68c76d15e64d0c579935f46891a3ad12cd6f65156468ad2dd9a324b73455e5a84cc8c68c4d210b7654c6af92140d564cc7553510cb304b5a18aa0c655b04b33251a23cff524b35b91d4b5132bea9c85533d1aa294813544f9b640a64504d5639b663a1868a9290d34a50c99294b113551a254a344c4c942a094a6aa22db18eb3155649ae52c856e1aa31d3da09394f6764bd1ba3c4c1b74151e27554b44ca77234855214a64cf52530a4ad34d11aa1a3471569b49282a6c864e9d))))))))
(k 7 14 0x35c9f92d25552aad118238ac2236c1a4a65210a393eb1a06ca4bd1b68a42a509d9ff5d28ea6cfe4e2cb2797a2631c57b6e4a15e6b90b24295652ca4c94adb2cc6de14a6a5e52c0d49938d7255852965a295034bd4954e36554534c1aab24305938529643410a4b1e725b5a250cb715f2deca5ace44aab4c99793e304d126d895b4b79684099260d54aae34aa94b6313eb5909471b690b264b11))))))))
  · exact (br 99
(br 102 (k 6 10 0x21c9712e479024ca0c42d2e4caec418a54caac14a9998a82888a9388f20f2ad294bd11356a92a94088daec3aaa5129b) (br 88 (k 6 9 0x4c9024593a43aec4c8c64ea0c3f90e2649724556294875988f132448e26911e870fe9141ab40e68a8469f459665696b274318ff5707a4ea3d06d1) (br 137 (k 7 13 0x11e912266a8cab4c103aa34a52749a95285a45a24191944aac3ca2a4886d24479435322c6b7b26530ea48b7c4895a9da3d1b54886a7cad5283f0ad931294968e9bc6d565ea6c6f892ab4894787e2590b2a4ea1528cd3d775bcce23c8c99d7fa38d127506b3) (br 53 (k 3 5 0x47d0681ab49b) (br 46 (k 6 10 0x88a1c21d06912044448143922a915a5484187629ab4a543b445694a45a3c888fa5d9024491a4894a17a6320d0e9b) (k 8 15 0x119235065dab4378964091652932b3166aba6ea9a7641a6c59c375453b1064d8f687568515353c9c4a910f515043ca0511598a91514da763eab491136599064ed5156a1da20875496a52982d14944d9124894a2667b54c9b1228343ab4529125a88ea1d524cacc662a48d2f49121a1ed5320c9b43ab426d5a5aa3cc1087569566096ad10a9225355555a86a3210ea92ac9b68acc835910e418298c6871192350e832ad5a13287275664f))))))
(br 96
(k 7 15 0x24a5c9128cafc116328f6a723e320cd17e92369d49f35ca4d7466c7512474498f68eb35135caa42725dafcd7928418dab12469da3abf2e6322c423a932ad9a89ae5530314e29c20d4e972c51d27cbb8c91a22cbb54af4464a923a5d97a1609f94a768fa468d23a6b93f1942d7e59c46a3254c6c9694a8c9530337e26d1)
(br 102
(br 129 (k 7 12 0x264b121ca911d549062796a1d5024ca4cbb25e9988fa8ada21c892c66a264b92c63244c4bc4a9a91d4ceee2d7229354ab45d8f645952147456469f85399a5aa92ed26d7132265763991655893234732ad72bf) (br 94 (k 6 15 0x3988689a6cb91251124095236a5c55d63318ee5b4da662247d45b5c5919c4c82d9166311d624e844972974da0ca4a1a9995d288c31d1624e82250258da536bb) (br 69 (k 4 9 0x1c54f0d0a7448a705b58d2e8323e1ab12ecbf) (br 84 (k 6 14 0x4cd1d19c2965b14c7f6b8ce970ce8ec6d2625d561578d9d51d4dae4464d726a3ba7f311574ba370d21a3fce536b112e0daabb7d4b26a5aaaf1b4cd262369337ca79f89f9fd572265b0b71b25d36ad) (br 59 (k 4 6 0xa726cab2fcbb2361ae7f2d576b1) (k 7 15 0x1234bc4dc6c2b4a540b7c3f8e2bb1235c93225c39c6d622b45c9325295a5da6cbf4081d52e339be6d2d4621728112e5c95a55976b122cfc2ece23f91b37e323b12e498974093c15a44a6ca523d02591565f96a0e69b20c7f588bb1fcb52c48f1765aa5d0263))))))
(br 111
(br 89 (k 6 12 0x5f1cd3b23e26e5e4bed2474ad4beae15aa9274da1b9e45a5573cd2c25eab9e54b2d86e2a48536904132bb214a92d8a9368a92b6aeb126a1d434ab55242ad3130be39a76344a91ccaaa162745) (br 93 (k 4 5 0x112a914a26d530d2f448d524be1ab9) (k 7 15 0x136539531cd565489daac8781cbc488912b4a568a06428568ea86a6d531309b29ec6899134f8d6266074b04d62639a7c9d4fc974d84fb4447cd4a74589f2ad5234606136b9224a940d2227c8993e9b56ac45ca265389d2450629d16bd)))
(br 93
(br 134 (br 180 (k 5 7 0x282a52f4b5232b6892a896a991199784f5057eb9) (br 90 (k 4 7 0xb08d640d649acbcbf1326597eb1) (k 7 15 0x1414551d4b531b1c1c26a92ac68f1b07326d62b3cfc4dcdc51e369b9ac9ba1ca3afc2a69b62ede5ccb6d4e7e9aa072f09ac1d6ba3aa61af2d1375d97a9e0bf4d90e6bcbe7e9b8498ff2f2fc6e294bd102992e448d074dd364cac4937b))) (br 129 (k 6 12 0x23244a92929354b57259ac42d79f62ebeb79355451959e7e4fe4648e9e2df0719e66bf08735cbf8c93354d232ce4b5918b5ca4a4957e15143c955a11ab92fc91ab69f2f) (br 94 (k 6 13 0x42c9b48952588914ce62ad12d98a2411a4d967355750b47d2d475134904eda52d195361ac8746a172513597a1691a7e2ccad998a91b88124a8b19) (k 8 15 0x46414d33588d64cd0e8909aa22631cd0e3583ecd562b9107ad88da4cab18e66b1a464cc6358d239fafc24c671fc9b4fd7298a325691d2088926c8e91ab9136ad3c82ea245c97c711dca9a7eb1a66ad26d0e1c562a9091a64e62f8a92b4195125c93240ad44695a4926e4d66637438234a526e5e2349ba5ae4ad081ac84d96c255a44997c64f209f3387f4957499cfc8591a4da657e2a28c88c97256cbef65b09d2b66aa889d0fe1654ccd62b3))))
(br 129 (br 84 (k 6 15 0x24c9709dc751b4a69621e5e89ae48b226ab226d713e898b946d2f44d26ad099c75554e6b256899a76a4c75154a696205472b65e25e752cead89acc45af4b1) (k 6 11 0xead12045c95a9103fb45262fc8923c9f35d164bd11564b1559112c48131899a5eac962ab38d7c40892afaad888bf156ad112b9488914348935d6335)) (br 78 (k 6 14 0xa89fc8d498f655846926bf21cb1458b14be7e0be399fc1ce6a8e9543dade2fe96710e7511128d8d92ed112e4491a85a4abd22697a4a42d16b31662cc7f2b51b8990e226895e8d727d62a9) (br 75 (k 7 12 0x26a2192646d1f318fe46a1c5c97a5d0931fd356893586cbc6b9224f9163fac50b1725686d868e235d3b279514ec822e499a8a36af4f22b45c8ea9322c9b43836957538e23f9229b0e25a8763b9a24fa2d62a9) (br 72 (k 6 11 0x4fc4f19c5f8ca8b1fc0fe9f32ca52ae6627cab459132aca52b636d113e68912bd073998ab26e362f5162b4bd22d0e46e262f562a9) (br 69 (br 84 (k 6 9 0x8d3cad499acc3caf45a9740f4f2468ba5ea634b14e4753123519435665ea1c4fa661d51227ce2b1) (k 6 15 0x5447599a467118c46c935f8d6a590e8d1fd3e858875292f55b4485a641a2869c46323ca71fd3eb1)) (k 8 14 0x2648d3448116d55549494819a93258a7cbd1ae4f8da4b4ab2c4cb2e91a5ea3aa926a9f97a2a5a23e91298a1421c852248f2fcb12949f6891315b2f21cb1548499964da1c54ac432cab54cbcbf9f8899329332c35c8f499969faa49ba59fc5c962544b18689f17e5295a9332c9796244a2aab6897a07317d2635d564dcbc4bd264da1c658b532d274b147444ea2fc4c434d155c86a26ae8be7f4d87326d5d55ac5531b)))))))))))
  · exact (br 134
(br 148
(k 8 14 0x1ccfeacdbcb7a7ca3a86bf37cb0a866fd3c9189348cb3b78be21c5f2cca1a6d3e28dbe28c955654ba7cdca5aceac95956a9e35ca0922a3254a1ac44cafe473f26ea19432cede4f9675667e4fd435fc0c27d3550d3f17148d3c4fdd52a5c461604c6b2221ed35128761ac94750d4f1433fdbccfcfc9fa9f7b13f2f47d645374953665ad5625ed3528e98a829ac8c4fd0d7f0712e4f8be27cdf13e6fdd4b75187528ec3d448b2de9624551151209512d9c6b22869ca658b0b93f8be4fdd56209131c8250c4e2d97c658635cd448b5fc9c48a6240c892cc9fc1c974c5365ccb5225072cd315497b5b84ba7e98a6d4b2965a53639ecd4fa19030962e992499d5a92068b2de4f2f)
(br 138
(br 145 (k 6 10 0x282a8a654d0bda0932648cb29cd7488bd264c940a8ca0873a697a4cac426ccb29d325eb345069a4b54164d32bf) (k 7 15 0x5fd2d4f2e3274fc6fa7ebd2ac6f85ecfcdf4d855cfd4f6b89f902a313eb15994e126992ad7f47296a78b1c9d1b40e8f6524e1572740d1b4953f4e68f5913f4c637530b393a729b89126e9fa96b1685810e258d466b4d20e4e6364d4cd59e6f41262654a9ab31969cbd5454d4d5254c67e24c6328c832a73f37d632ce6e1665697f474d4488e259d364eff))
(br 168
(br 184 (k 5 8 0x1352865354ba3a6b2728e9a9fe93a9f3713593acc92a3307) (br 85 (k 5 7 0x4e483cd531306aca9b274642254d25d078dd04a7a0f1d) (br 94 (k 6 13 0x131042a24cd31d2a5194444984519e42d99a519125aa042b5466396ab1146a909b645a5504794a9962255a91) (br 166 (k 6 14 0x1758cad2992974113263cc44c91a6104158532790c74c9c430ab438a62b51323891225c8956969195a55052a9117d2d64692a329aa82b114650519234a0da52a52d66b9) (br 67 (k 3 5 0x15359459a6e8ed0535) (br 58 (k 5 11 0x5051d13152d374e6fa7f8add0d398eaa6b28b337d374e68383) (k 6 15 0xa4a6e48a63230c8e36469cd051d093ace2faeea7d0d410873791941ad94151d492d5374960e28f7d5ad6554e624dcb917e58a6c3f5993159450d6b919938da734106fc8e86556829cc74a383)))))))
(br 178
(k 7 14 0x2a48ca0ed8ae4a735c4fd8158ae24b53fb0a837b1434fd4b53cd797a9a2acb95c5914c66a50d19a0a8c54ee253e62a0da47f966c7366a99234c49728258a62b8a8cb89435ad19a0decb8a8264da4c73a896a8654a33412eb3119ab10529fca349836a9dc532233415c5075a454a8cc75e8c7558b8aaa8c98e92ac5614c69b47)
(br 183
(br 163 (br 166 (k 5 8 0x915e4bd8d75a98eb10c931cb546563a1584a592a5898f31) (k 7 15 0x2c3232070731331162b312347682b0aaa93a3292a7252e625053196e545a682489625f589988a0922989d44b6825aa6289262b1ca8b1234b498f195ed27e5a644b51b4960e24ec79892d25ba1b4dc41bcff1129f4d8976b8b553966bd)) (k 4 7 0x18f1929a97c9c264792c4ea5eaa543))
(br 188
(br 163 (br 176 (k 3 4 0x2731962525) (k 6 15 0x753244b525cab125ba32559195e85bc6d234669ab129a6116255a9a7117a810ab2fedad9b4a8cb129aa9b311034be5a8da3371)) (k 5 13 0x48b32559fe5ea9a2f722989634e6e3356242360e98db428d6937e5e8da4719))
(br 193
(k 8 15 0x25e91a628db12a90bdb27395a65e4bd078dc644fa0610292a62a318eb159851acd2a569af270ad93d0c9391a5352d8c9522c209ac92e662512c258e625f25ea5c1c1f5462a52a3caccea2d2acaba9cc9d254b5192868cd0458d6993a32a1cc4534ff5a64e8ca87614485651993a0e5265e92a7361139494b63adc426edabda868c95341c692346c9194a59c9c634fe5198f1924e63d0c0fd3656adc839074d96652aa56347)
(br 198
(k 7 12 0xc90eb412827112d3aa449faeeb10a9d2535588b72a68249ec2bd28241d62ab2c64b535506d246eef712e2558b1585412864964e9912258e5497dc466af4b658c91a5b1916d4e65f273a8ab2f48dc6543c98aea72cfa7e93cbc978bd45b2655d64b0dd4c0d9d535b)
(br 88 (br 203 (k 5 7 0x534b3295312c68dc1d230d716727978b34f9234be9e48dff5b) (br 208 (k 6 11 0x4d6e6a7c9d430ad3f9665198f191124a966a9091afcb92ce4e9a93f12a59a652328651af45187d2256b4d4d842deca331e321d4bd2ad522b5235356f47) (br 213 (k 6 13 0x9f93ea7cd54d48c91bfd2f2e2575552b771b5898aaab8dac394c8ff27d7aa6955574bd537362fca955898d34ab49a4747) (br 218 (k 6 11 0x14663c65352325b64c3fdae59aa43f96a5c75a5c57b625431fe5ec9c91add193a89fa6cad29b192fcb62ccbd2ad5347) (k 7 15 0x1732b5199faee839d44b966bba0e9948c2d4a34da3254af498a6e83aac5cd2339aeea1aba52e634d087264ab25e65dec3f575433fa9e49d432a52249d1950c7f2a5461fead2cd8e1dc711f48950d6b5b2e24ca460fd7750d31a695626d35464c75e8b35492748d350a38c9192b64f9125e598fd7750eb7bf))))) (br 208 (br 48 (k 5 9 0x4897a1cc9c9398c3249193a34a6ae29890319122a08874089150573350abd397aa9) (k 8 15 0x4a882a924e9aa325491a8107564d25335465a98f311522a5274491a910bd624a5d3549334a4a266231c254ea91b8889244a9326c2262a599a549d48c952992f502091a36a5d74cd4b4ea55e5454af68347147448752ad72648b941c4312a5f15217a5aaa6b689488b8a9a5e919336b6892e2b9324a9989192a48d09b49cb7464a93a97b474089453682c092f2fec225e5fa44c79890239092518752f68eb484497264952a3146c88d656e5e66ad4c798885225024d)) (k 7 13 0x20e59dc49799aa591952eb73116ec4a33410b4cbd1b48e32505719a9b323b635de86585714e64e1d4410ea50d325597ab4d045e9274b6e2911325ea0466aeae4cc45364ea1d868e891752650798a3a41cb3476e22332f2476731e822f56920f714c5611759cb0ea9d6d1397)))))))))))
(br 129
(br 92
(br 148 (k 6 13 0x12f2aa3113c2b52713eba4515549686a891d2b5369391a95155c7b4222a22a39937120e28d279196446acc978be4faa4a8aeb35) (br 163 (k 5 12 0x19c5f27e2f89e7f25e4aa644cdc42f89f5f2ac3f89b49e46590fe978bea90beb3182519629f) (br 173 (k 5 8 0x12249d07c1c755325b4114f2ff0649d3323018f235f5c57e66aeb35) (k 7 15 0xa31fd5f11230afc83b34a9abf2f2476725ab127e4bd414651b475358397f25458a7d2e919675128a8eaaa5884965f2323b0723ab3a8e0c9a8b35ad1b50d398e92d2a51d998aed453591de483a5e12597c1d3f133232cea36f2baa099a26a8d24e8ca476d2332d24e91b366765))))
(br 86
(k 7 13 0x4bb5c4ba38a593923296de7f0fe5993c8c91949448d55124960e52d7c286b1b69159b8b6ac56737d3c9288ca4ab112e27a5487b38a34ccb52659b3f0e28895b46561a0893c9519588505121a98c44a1d0248d294c923224a50ee52c948114a9548afc0912c46a13c1cb313558a5eda49c4b9662f51291d445aca64b2f)
(br 140
(k 7 12 0x21c6b29e3fac4cd09ea326a918b10fea3a39251c6a29b123496a24096295123a7a0e93b1e256de28ea3515339facc514cd9996d9c9452922c9024aa64a2af2b7e9d952a34d919335463a29f41247154ce6abf)
(br 146
(k 7 13 0x48c4488652a2a872ee4b13f48eee5f13f4cd239ae7c9aa5ea8c9c48b021c6c22f56222622244bd122652da71a891b48e2a9b0be52923576ee25335cf95193817e4648d3f8392f514da5440aa24bcbd9a8514a3a8cbd734553f4da4eb313348e0e0e2b18a8be4b8b749d82d7)
(br 176
(k 4 5 0x5448aaa29b23a96b5cb3)
(br 182 (k 4 6 0xa6abe55d1d512222fd2257d022dd821fd5355) (br 188 (k 5 7 0x151305294449aaa2a19515949fc553645511475ae5456749) (br 194 (k 5 7 0x94d754d282cd2531d1154ea9a8ed244c8b324e8896733456927d) (br 200 (br 62 (k 3 5 0x91a8f4945529) (br 56 (k 4 6 0x4759d554bf2cc48a8ea889d2365295) (br 44 (k 3 4 0x28f5545529) (k 6 15 0x93a526495341444c117e9109944956504b3adb6a5074249f0618295c6859d1ede264c126962b29832a4912c6a26d4bf2ce2b49)))) (k 7 15 0x2cc8ea3650db594a6eadd048ee04506ead69374cf0648d44c1a831124e91a66a8a2a132a1a6aa6abf472bf6f22b652aab4d453648d33544afa9a246a29b4a8294dc5f0d49aa5a8da228ea54c189e99aa2444c18a9344449a4452a591625493a13d512452a716b897c9d514d5664fc7f17c91a668aafc9b2cc58a54fb49))))))))))
(br 99
(br 86
(br 84 (k 5 9 0x175225354fc59a4626a7fa1d136710e21d125bd645d10e449e495) (br 76 (k 6 8 0x13710e4db347913643a547fac443aaa2f5624a8a525d15668875fcfc26d661bc7d0de874494a21d2f67) (br 88 (k 6 11 0x20c1e54632c8325b254c5224aa244e922465131526a349067f89520d2220d0e971124a90e2a88b3eacc154711fd0ea5) (br 64 (k 4 9 0x51b347d31a2428c712547f2d512872f475) (k 7 15 0x9a97a4acc44494a59d23294895181fd0e89296b232d7e4aa444d4954899b11222294892fc9548964528a512c754a99a610c25aa2228c4389e292fc43a5522669a45d483448894c66a5f99a2868925d232cd2a2c9c44d4954b94a4e8bd08d1d5fe5e90f254651279)))))
(br 95
(br 152
(k 5 9 0x1494d4a0a929adb4408aa649621f47b5d0b1a48c99ad345292a112815196a55932cd27f2d)
(br 140 (k 6 11 0x5c44ad444e92a2c8f238d0492a7e612833515f60c874e92a10e9d4b51d4ca043892a9ab24a6ada4ea5ab1) (br 146 (k 5 8 0x4fd151cd9327eb3ccca6a4e49d4b43132a6c8ca3a7e93a66b3) (br 176 (k 3 5 0x11d574268d6aecb54d) (br 182 (k 3 3 0x4cc8c5893ab3) (br 188 (k 5 10 0x91cd53f04e99a5aa046696b510f25ac44914496349) (br 194 (k 5 9 0x9b1fc9aa8a8a923aea9a47d158e844a051166d2417c8b336927d) (br 200 (k 5 11 0x1234fc44a2a13a9699a89a09238889548c8d489622557d334a38d6a2cb4e22c4911c4fb49) (k 7 15 0x3f91a8919a4689d3352d2352a24659cb545454822a2b8a22a0a2444a44b116641aa82352d44a04bea3b112c49a22479104912c4cb4908aa2692488c2a0a225913a66a9a9687314cb34a9c4a09624892a7d)))))))))
(br 89 (k 6 13 0xa321cb11498e88146a5a4ea544a9c44a9f4235523c93b6d584ac89d1f546544814a89d58c64205114a89e4fd0e205115192d275632515d4d6ea4b56331) (br 74 (br 77 (k 6 15 0x555192b251cfc9f946512826488948d34548e22f52948902888324444e2ab67335111a87124481445122654d8c91192c8c51a5c4091f4668288a16a52ea2247120496a659a0fb754895331) (k 5 10 0xa320d22348e643a2448896668fb2313ea514697)) (br 152 (k 6 13 0x8cdd40be8f8fe9b13641448c2292b8a64e226cbd35a9960d0226a714647d64b340aa5aa245bd3c4594a773e88226a5a5ce4a8c8e2b1) (br 146 (k 6 11 0x5293a89264a307f89e5ea051288b340b56544ac44c9461fd62cf99a6516240c6450d11438914454647c7f4459a9b) (k 7 15 0x14ab12a420d0e359462349d1e59a9b1f4668cd3294f28cb13346a245413e86b5bee667d835d63210687292cd0654189aa3147374d85199a588d405222589347dc889aa3acb2b2ba85d588b166d270a6157314666a6c65c66f210f5904d20c6ba4a6e1534965a8c1c692cdb086693b991524ed957f5cc4ec65291494dd4666a6eaa89)))))))
(br 94
(br 86 (k 7 12 0x4c4610972d88725d460aa9799ac4205318a93383aa41f4c24c55224a2426d0b2dc18c94438f29516ecb4b9254de2a50cb7246a190e0e644b1545310298a92f611a8871ac790a485a4ebea5b254c51291) (br 140 (k 7 14 0x204c124e5465e28f2f42d63a9854e8e85cb4adc95159f885ac5414c66a2c73528293c773e58d412473f29b275b565454225632d162a0cd71a5b19a58a0e18258cbc9f57d3f92853a04b751d0b96a3a095564a944a043e92ab19accc1f62a8e96540aa2988cb5892a5483fd4e7d254cd608b12566aa31022892aa8a620fa951acd76095345) (br 146 (k 7 13 0x95304b312b73584a72be5bc1c3491a234491a4fa409329b1963c94e60907234794a904609346096407d4d99683ad533588a36099450d354fd5b49cb62cc4b94e46966812c56a56d2732e6649d0b25a5aa6d2289) (br 74 (br 182 (k 5 7 0x13f4b54d12335282a88d7608f24c84ecd55d4b56349) (k 7 15 0x4fd3511f48a16159a6a6b274769e4d55d5150b5bd27476e64751f83d2446a5a63493d3451ade85cb54546c60c7693a90892c5515949aa74cd5d458d7545476939d15b42d1f545224c9824b5624a44a52260d152d98e44a491b1e491335314a66aae8913045a5414898331a2a3b8529e98832ac5319aa3e0a3231e4c1a28a79834996a5214d4da463b79)) (k 8 15 0x20c8b2ac5aa6c9914ec10a34bd96910fa4554d4b66641cb633465ac5515a83366a3362a96ad49fcce621967d26d221f43ead43ea4465d49355355d5a53311d41cb6204b15a85d1f43526d2241e6749ce81f75283a625b2528ea5ab506a3e8351f53691c882d66b495a49aa6685a525b1524da444896a99c54b4d751dc289aab23cc8d290f3152932d476f2575754bc2cd82288c1b491d4b54d5a87d0d49b48d26c289)))))
(br 89
(br 154 (k 7 15 0x4752724e99d5442e67194c44564e83a6e858a8a4ab3a8d074b6662f656a5b335465e6326642d27475512886c28972648b43191596aba8e95a3f22a4cd1588b22a09624dd071473f4bd2708988da48c911569113e8511851a96ccd45b8a1c93a3242d474cd628a92549d152b6a252cb5516634d222aa8df929722366329) (br 169 (k 7 15 0x15142d191195d44ca535960c26e3f4b2c2a494792abaa695b2fbd97b11a8cc9515cf858a5f7bc696cb4a96438dc96a52acb0612b1fb3a964fd0e0e2badb4a95465f45162b3ab2d3a9627cf227e92c2d2d4650e52cce28b512a496c665f33125aca6221c9fa5840db5512a65eb5) (br 174 (k 5 10 0x554b91079f217695148589d0f47d3a892147c1c9d6d42ed2a290e5ecc15a48d42e9b49) (br 179 (k 7 14 0x85c7d372165acb53329ab9cbcaa8b5a6c8cb0ca4a09625c54d8cc5420585a894769d4d48e322e243a04b4946b14dc94a0a8e8a89d4544bd46b4d3499cb54528b1d8c8cfb057169481468954648d275524b51d23a96adeb4acaa2c6533456da4fd6f24b452d5338598d22b6d272a5c76a349) (br 184 (k 7 14 0x125555691275468285a2294afd4d2e6466672f25aaa92d55662b4d2caad644450b92a2a4648596325516fa0a8c451a85d152746515b68a0a6246c9c8fa2b0b22b6d4669a42c5f4552509b2746499a8a3d96844a4abf25499946b152ca2a4b2f4e92712b3723eb9cbe3b49) (br 189 (k 7 14 0x52c5556196acaa2a2a52e4a991115052f5691a3ea1c85919aca9697e9c56a4b2911997973a5d340922f85f3ae0d020f2a597e812887d2350e5051d5b49d095409f48d4c8a2a2b6d2ab7d1464a90f1dcf99f5f58d20497a1691a832d07b1d1f96d6549d6351db992f13a468fa8ea644687a8e8fc96a224be3ab29468e5dc3f2b29787eb9b04ace85812b3615069b49) (k 8 15 0x4bd592fc274ad1e53281266a28ad4ca5456aa41f5025552d5492a871198aa4ba72dab0a6292ca45152a979692d6974d266ad8cb8591da897552c8ca4eb7cbc3eac4ea1f50b5b43ac774e12a5fa343d4747e13a7514b3ac743aa832d2882d64e54a164d31a96afaaca345196b1d0718c9129d11d9391a28f658ca167d4c88d2832d29693c750e162a092e2d6632726c93a7f0b28319a6d2496afa4b6da43acad3a524cd198aa9a4548adb57d2aa9d22a93a168ccb456e5e5f9515190e5ac744ce4e8cd36938f1154955a94885a65332d5293ea9a5156d2d697a829d13193a168c96b4d10b45546a2c769385)))))))
(br 84
(br 154
(br 85 (k 3 3 0x1194c48e91ab9) (br 148 (k 4 7 0x12a916051155448a222f91aa8ae531) (br 175 (k 5 6 0x952e55d28ea8a2b1d2748ca62aa89350d4783849c1e2aad) (br 67 (k 5 15 0x2752d47527a495a8caaa4667ebba24998be45aa30729438ada4655156c5531) (k 4 7 0x20e9894a95172569e48aa6256a8cb1)))))
(br 169
(k 5 7 0x119232a2cbc9693ab152caa93148d19968cb8a93b49)
(br 174 (br 164 (br 92 (k 4 7 0x1475e428d442eb1b555148d2832d) (k 6 15 0xaa9234adec246438d239a54ba1e91a916343c8a5636aa8a8ab9691aa32cea5a5a8a9642e91a3052a4b48d288a0aa31d4543d236be559954522a96a8b31)) (k 3 4 0x2b5554b545)) (br 164 (br 78 (k 2 3 0x8925545) (br 70 (k 4 6 0x254b91032d5944b52a8cd1515) (br 182 (k 3 5 0x954644a9831d45531) (k 7 15 0x2e24c9568c973470872d49b32d125c5415ca05310a5175125042e4a740a8f2d5149a5070a226aa2468a94aa3564411e4ca2972f388a8a8d2f566324b52b1d24e8ca62182a30a551c6452a1e3a4b68ab2aab7d)))) (k 6 9 0xb95551525ea592a2872f8ca632d16752d558394b10e458ea94cb51221ca34c54b8aab456a2a4668a9d)))))
(br 154 (br 64 (k 7 14 0x51906950b23992641936066cdccd5350ca326d3e8713e42c4b27ee23f2162d28941c974c6e2630a556d46a190e998a34cd434f95b54515cd89f456a64989f266ada2b5366c7e19a4ea25070cd449233331d7c8b) (br 69 (k 6 11 0x24ce2a0a23331fc2b5075397e41d235b90e2b4cb52a4444a7c4d83990691a442257e5b92e56ccc3e8c2249fd2a5aac4989232952ac9) (br 59 (k 6 12 0x495191224ea2448a6c91a9c1cd2328d4e21d51a0828a624ba7c571a42b4c639a1c85a9522144299069196c3e9fc56a5a4ea456241ca50fa4699b314659295) (br 49 (k 7 15 0x1254644cc9383a46b905f5c8645f883a4699c743ca352d5c8bf2ad194ea248e89a46a5c5c842a26220ab4494551a08a351662444a8a63410e6a730931348613c88ca92d6a8288ccc5b388b75b4652a341588a693a2ad5a5ba4a2752d42d4da4a243ecc44fc8c99a8691c1c23b5f5e51152eaa48cb7b690b48e9298944438872ad5ab6a9a96a3a97489234c4df2459295) (br 44 (k 6 13 0x1194c47129c9b2d4336628883f8e69f2dc8729522244cd348f217ca538a5459ca352d3eb924a8c8c24a51598a82c9) (k 8 15 0x14126254531a69564395f53e5353051528ba4696249883112931cd0e5469a42d5108d97c94cd55844a0f25122b94c6533f0a350ccdccc51a8699919a9d7ca222b7128e8aac5514c69a23483d540b48d5cdb42f9124bc9454ebe83cc65241c730faa3438a308999a8651afca755a7c8c93a648a7a32a30e6872357224ca348d7e48d4e4441f4cd5c94455972611a4a09e44cdfe329c4a08e2c907142e663fac52a3b0ff58aa22c51151d511868212489514e23c9112c572649292ac46d2748eaa2749b929733f4894d21d79455290714aafc8aa5243a6c9192f6d2221c57e4dc9464c641689a3ea52a6ae53e4509741d72126b9275121e4913249d6594e21698aa34d106399268710e28a0eb294d99d7c2fd5f326aa57cbf928911e48d5c97598ca44bc9f2fd4f1073f44a624baad2a4f)))))) (k 6 9 0x5743e93a952e4c9a869196348f3ebf146b1a662a34d91a863254748d6194d9c2fd935195fb195157ea6a1d2c49d5f50e92b088d51491a874d4b63359))))))))
  · exact (br 94
(br 103
(br 77 (k 2 3 0x898d6ad) (br 87 (k 4 9 0x8a86a2eb7d1b10661ab47b30420c7b6f95b0b) (br 96 (k 4 6 0x25c8b13341a7c2967a8aa3b190734f91f0b) (br 129 (k 3 5 0x4592eafa32df) (br 111 (br 133 (k 3 4 0x274911eca59628b) (br 140 (k 3 5 0x4908435174ad) (k 6 15 0x122851245d122ad11348d3e479665895a4b98ca68ba5683c154fa28ab24865a1d0e63d90691966898aca68ba568e44f9625293a4713e4b95a8d))) (k 3 7 0x25cf642c6ccb41d0b))))))
(br 88
(k 6 12 0x23cb537c0ca56d0b42a8c5196d216f8a326d5e9f0cb668cd4293e57a0c578ab2d4af8d8b52be0ed709f2ac970adca54742e6a9e9378aa8c429b5bead)
(br 133
(br 81 (k 5 9 0x47860c55023290b6126a5299ab913e64a3b29051122bf1072d6f961a189f23d829d) (br 86 (k 5 8 0x2263da4652d3da68956089fa1abc4f99655922df) (br 101 (k 5 10 0x27a8f27c2ad35475222ad822750adf1238e992b53346099b33) (br 111 (k 6 9 0x14b1d2429f22a910915794220d3e1b49148556751222453e4a96e5097e50d566b0e6558ab5f93e9d) (k 7 15 0x2a6838a91d9194a08399a4689b5c9f4769aaf06b113a690a899991393ad44f9ae6d966478b3a5ad62ceae2ccdb9f8db35cb31169f998b627c66a26ab3986bcb4cd4f51d1224663b5757b0436c5ba7d5357a7f43)))))
(br 78
(br 77 (k 4 5 0x5c8be8f2145793d97a3e4fe86a3) (br 70 (k 6 8 0x37c66a8c32b040eb3d60d1427d8266a145167a2ca64cf50b9511e36cd760946b510a51a0e6f96b35) (br 140 (k 6 12 0x4b6ce89c543990f3da69154bd3d1771221d3d47d0adf29a8e9066b915ce8ba42b3451a0e4291d9ea66af13d456ca4f7124f51fa6a3ac1) (br 154 (k 5 7 0x6b4a54723a22b471933d6f8a35a98c2e90a2a294a153d6f89e9756a55) (br 147 (k 7 15 0x27a99cbc518c6b09292ec6c474c95ab2c25b4d585898a8ca6252a52b7c8ea5a1aeb59e93d52851e9589144a18ab044f8a34cd29a39ae64a142d67a868a6b7c855862a5365a4f5821d25a8689f35c5a92ac2c74c913e8e992639e8488dadf12aada8ccb214c18a8df46e3e30515998ac8d996254d2c54b0cb5be254a512ab5195823916535e7a13d5ab063a5865a55) (k 4 7 0x60c750d0ff8e93e64cf494d1d33))))))
(br 143
(k 6 11 0x3048d26c2ad1b49c5bd45196f9371511b25d6e4d9272fa914b493c7512b506d5ecea5a9338eb34a3)
(br 138
(br 58 (br 77 (k 4 6 0x2dc5babc44d6eb52368523cad) (br 140 (k 5 8 0x41c51cc99eace89b7c4f69ab2b044a94a6b95ecd) (br 154 (k 5 8 0x975bd343ca271b41c6d8d64f6b6a3b7c4a94a5ab345bb7e326661cab6af) (br 168 (k 4 5 0xb70915bb7c4ab34254675b95aaf) (br 175 (k 5 9 0x182b712a8eb34b516edb35c9f30c20d0344d6eaf) (br 189 (k 4 5 0x4f428b050316eb512acd) (k 6 15 0x326527fa3aaf304899b6b533455060d1e62aea7aa6a3694a3b89192338fa6f96a6099bc111b2b91b44e8e48cd646e67b323a53e529ee954916e325be5092e66889add6a27a89ad58327))))))) (k 7 13 0x1223cb7c85334b5304b8a521246fa443390ab50e893abc97334c109119d1665956b51c82adae8ead4a392e91d2adc608b732d1b5a99a2dd0337ccdbd8b537ccd2849faf98c2d56e12e4aadd9a2dc721e4a16f996236b540cdf31d44534cb41d6a57cd4122af5b8b75a90a17d1e9b))
(k 6 12 0x1e9d4951948509525f134dd615ba36839964345b97e59d1d0ab524e4696ec284bb5c9f51e7a196b5255858eb04baa7a8e8ca4690adf)))))))
(br 102
(br 88
(br 107
(br 138 (k 5 8 0x4d92648d0347c448688f2be3688a8c4b95e57d4d445470709b9b92386a367fadc388ab9ba26ad) (br 133 (k 0 0 0x0) (k 7 15 0x1ff355550d09bd356a42aba9692746eaa16a9711ea31fc4f3fe6b472ea5aaab83055ad555a39fe88dbc49d23a3d9418d8357d4611ea3498a355955436a35b16aba953b295f2ada72db5346c2b5564f3fe6a29eaf9ff35aa8872ac56ae36d6be5b3313544546106974dc894794d4c56e4d55b3d)))
(br 86
(k 7 15 0x1b49742d3431c8f46e9aa512346d3327f1fa6d54072a5a6a233d28e9ec3455c230e44f3fd2e12e5bccd51838871d54b350f205569464790ca8cce5511a4ea24d4aca89da8ea596899a9e9cd1c54e32cea7b3b1134ff5723a687925c508f2839f4509333c92e3ae142192e52a9b2d14a939a8b4cd52d4e53d5362315)
(br 156
(br 37 (k 6 15 0x1f57d4b4a1447226d84a0ac55551945b996a52668508cd355db68b2db67aaaa1a5355543732544c2a1b714d43cd940d4f3118a949292a1a333544565575554f50d7f8df57555434ca75) (br 30 (k 6 10 0x25c23c7e6dc548a8955522a6504d5b996a50cb2d98e3688d464a3aa3354f57da4915b89354f49a1948d1e62275) (br 23 (k 6 15 0x451e451094fa328db0969a48e224b6cb1529aacd541293a1445f25c8b3519651a941f8a29d8c6851274fc57decfe3684193631adcab32eae32d6a2ad8e75) (br 16 (k 6 12 0x25c2765a1527d1b63250c5555051af88ca6b154cd0b9d88fa690ea51468da2229596479942bd33a685baf8c68516a0aa221448d2d66ab2aba2a335aa89ad5465956b523519a694d11b119ea1a75) (br 9 (k 7 13 0x85c5446cd4a9a36998af4fd2f2892f0d93f4bc5b4d08d16c851e4a251d3342c7f5f13331d6e658b931d4697cec4298c32c8f8aaaa9aaacdab0ab68df23c712243511e658aaba24735aa85aafa46c467a8695d14a558ec251961890a510622884a44e169a75) (br 58 (k 7 14 0x5a8ca8cee4b6d245b4f2c896b1116aba96d445498a86a1e4b92270a3ed34b7b325caa65f62b6557491898c2d23a6d549fa9a11cb6abd4b9991185957a897d1e5198acd451d0b1f69a152b5055915f48d88cf50d) (br 66 (k 4 8 0x248b63f94699d348594699cec63) (k 6 15 0x4652db89713e8ca46511cab121940a85b19286fa2e8a14b485994db14232a5a25a68a15f52db2c54a6ab35504a4e84328e8d9445f25c8b3528e999114d6be4dd1b2748fa692f32ca39d90ea5))))))))
(k 8 15 0x42ced23286918ab85d342927112461a154dab95f2ad4d278c32adff3529a96851a147fa967a4d6a246cb7c454d8a8a32de1641d4348c32cb785a769fabf4d27a52d6457f6241d1bc4a9a1191b625fe4ec8757c855354b35aa898a93152eaa1a363feab355644fc8f53d5f65a0e8d9155bd349ea6b11c693555465a0e8da22a694d3fd1baac545ba230bbfa0c4cd0b454e2869334d50ba691bba8aaaeb3553441ea62ab3b4c5968d91b91a6aa6c555116f0b41dc44bd464541fa22a68a2a52ae855b87f61911638518bf070be8f558125562ec1c5591e2a52e4dc444588322d2e54936b707f1246d5587f5b98edf15713d6e853a9111571b09755c1c529351514b9365cd349ec44eab72e29aaaadf1e9111871b09755c1c8a854a231508c4f3aadc39a06a1a46df2149747))))
(br 143
(k 8 15 0x13951c20eb0d54ea9887516673154b4a4a7e4655f49d0b23291a1669624a4a7f470d2c4a8f633a95d2ba22a8ca95333aee451a67899c899d4d851ff5d4fd5b4d1494fd39a693d56d642d47257c9e7f93f09d1d552cbabe5bce4598aaba14b3d5f55d5685bace4daba9fab53915a9cc2e9b111825b9564b54b31c518c363a678316eafaa3153fece5ecc70c72ad463593a3999349a46670f4939d69212639a477b1bf8d12339986c7107aa8ad528ad4aa8ebb1d)
(br 138
(br 136
(k 8 14 0x204ff2acc728c409b6608c3a3947418a942cb72369bcd63a2bcbf17481284c16b85a8ca69204a556a4c4f55353547526664f55b8593342e961ae6598e5b986511874d0ce418ff569358eaac2955a30e3a6ba1e6e26b390a5175563792661a0c2ea6aa6ab47fb5e7e7f0c70ca8311459156812967218f39bf853e7251296e209b6199c5592661a0e8e2bc42d2aab2a465174a58e8ab2055a9d26691a3ab2ac29a8b72bcb0936a92049d102bb956c8ab4f22661fef62dab74a1e949584b0d3435ef2c8947b0961c4cf49c9ae4d11e9ce145e672a7a3a989919eac2a6ab56a5254d4c454db44c56b0b32838871206722073d8ead432b04609529dbe93753d612c74915b3148ed275)
(br 142
(br 58 (k 6 12 0x59c99c0c32e669ddc5491491354a4a93a3d030ee2a4cdd3b4ceaa546fa650df41c5c64ec1aa9445356e4095a449524cf4a79312b08b7a69969ca0e23d07329715ed3540d5ab5) (br 52 (k 6 13 0x5254d60a0e6f96e659fc4b5494d5a322cdb40d5628d1b37ccb318712a5352890e9304aa5b4d4ec635b98289) (k 8 15 0x38871249825485bd3487449614e54d21c4d4e8a921d2771093a1654d55393296b8916e24c4aa745c66ea49fd560fe30aac12272ab9d87f272286c260a247e2b48f37d0743a044a95a608b42b50e1c4a68e2891f8a498c9bcec87408e425459276e21c8ab21c4993b3912a499c4c14091442ca926da1b389ba7696c9caad7c9bb8a069a91b37d0730502512669ca0e42c9da73892dd5115f586aaa8a05a1b39514b6069a860a05b91ae1e8e6925d)))
(br 166 (br 82 (br 86 (k 5 7 0x8c8ca339d52d26a8594238936930471f9822ea727f) (k 7 15 0x49d374f53f4d449c85ccc8ca16e0ceeaa123aac9d0b464ca183479eac675093a164dd553d3a96424f55584a10ea329a85d1947116712d0885d541d1949534afe30c7f0eab726d35b887f1d489b1a0c16e85abebca335363d3f59d352885bd55196753dc4ae339)) (k 4 6 0xb6a7ab522461a7446e325a8f2ad)) (br 154 (br 82 (k 5 9 0xbf6fa0e8dd1d75174a498925b712861b390a13f8ea2852634a7f24e5aad) (k 7 15 0xd70711656a8c8f22e30d124a2145122bcc331d3a2b689a92b515e6397e9d40ce426c493a92615e754e83ad1cd74a89cb2cb72bd538917d54dd4b6aeaa8ae2dc82a14ad207e672a4f227283a363a90c499ed02ad136498cb548af4e9120f25a8e4215681353a4496e1276d1f56b3916b8913a498eaad4097441d1b568a91ae4922438996b50df46e3223cf25aab4ea69)) (k 5 11 0x93a0f3b2aead99683ccca3a1731196839646752441e8f2d2aa98923be9429689a48f3b39)))))
(br 133 (br 142 (k 7 14 0x5944ed549ba7ab51193a8df28d1a952cabaaaa3a96a510935b9965f13743921af9379d89bd75355593b59ca1c84dbd78ab297834ef4226ab39b74346537c991959caec84dba6a945196e28d732cf472c35da6a2428c812ac55a955a2be221ed96106a344d6c5a8df444ad4387e31cad2d4c615b55294b5a687f9025c98eb744463b7ccb3ac8c2053d4a96736d4ac1) (k 8 15 0x2732d2424e54796d94c48b72e6aab88c118eb3972b7a393f5745cea69fabbb927a4ee25595c6725e53d569ae136b73048ca42a53ad3452a461d48351ca5a694d296ea31ed6a19239c87f98ea9d5454eae3f98f3951dbe1565ba0c40ce596172834e54648c91a05311fea556cd4a695337d6352cdb5741ec4f9fcf662306b39d461276469089ea6e4ece42d45955a9b47195296f29e93aad15ed79683d94b2d4844dcf6b6cc66b11)) (br 153 (k 8 15 0x14d18c4baac870875795665a0c1a451a34814a94daa90a23cb79ab5c4d45d8ea2252ab42ae6a6086521463cd51a17e5795b354088ecd485256222ae4ddfe329643d92c102712a55e8352a741356ba4e224455a195358e843a4cb72b54a61051aaa6a4b6e2a390288893a32a512e91cd4958e9ae568cb16e6592c5796e65a0c4094aad2229ab5d266b10732c8f214ad15a559b6659ae5ba4e6a4d4632dc8da693551cad08d9a94a9d1392b5273d888cb23cad3042a5195cd5e3048f1edb66b8ad1ec834b8b53052325d6e2369722d96938e9d45193a96a4225d3f11b079a8d2ac90220c4b2b54a35cad08f4d4ff6bcf52d27256a762214628ca2658bf5b1b4ada5c4a9965c87b2953a9bd344aaea5854daab063a7f11a16e6592f1d3a8953050235d1d9a8a32fd4a2348115e5fa953a89) (k 7 12 0xd72b47215a75c48d71af892f88d28913350c32a4ad2ca56a92c13ac745a51914493a5b65a388de26aa9c8c089ab2b0b89684aa8add5519ab9fe518e863d1d634766aa50c12b63a6251b214ad9aa048d92f4b68e3ab1a4d63a9c95b11))))))
(br 134
(br 138
(br 82 (k 7 12 0x3ace463ab48d9528ca4e0a39cc6483ab4cb49e7691b24af86fd1d3f4de4e9ca762dc89a6f274fe4631d5b32e334d29a2c2a9659274c5134b5be83d941c60e5b99656d4f44e72146b33249e946b72fdbe10b1b171a597f07122ad37cb75788d96e65e2da116eaf57d8e4f5455955335) (br 100 (k 7 12 0x6fafcc727cb11be83a36af236a907f24c89a755e44c7f4f449b0a4da8dbe1ecb722c3f99d8516289dbd8e4d451a2665ca552ad15e54838abc89b1c44e6a94aa55a750716593548e361c60e0c79acec65a7b3f44d370b7a3a773146e7224ecb41c589263a922b7a689e947370a47132c67c4d5ab5) (k 8 15 0xb331cc32bc83aa483ac231265a7313142b4d2c4e46589a97290c734dc4ea1e4c707519626a59461cca69a31ca129651ca4baad0ad32e9a6d8db8382b6263ca971b32d072966da27391395b9b683ca427256d2e6a6ddc421cb7a58c4ab53932e269e9b616e65c4cdb94d34eab515a9396e28c632b4b749d6a0519c4855a95b1b2376b2965f8af89ce4a597f079a8b3226bf0b348e2651ab5beb2a044e49f51851abcaaaa60e27ca36584d9b6b741ccb23626d6e1b6a32ac5f83b5c5b95f534af48e362c68da6ea324e0e9f5a8438fa48e9a9aa5296b1d5ab1)))
(br 103 (k 8 15 0x54d139c95f546de4292f484b14b9391932f48caa8ca5a94b1d26e97aae5b47b5ecb555e8e55e7b3554c6c192b56595b3f10a214718395a25258993071931b2b5530316a22675205552d4aba7b354a430a269aa955a46c5d294b14a50a14aa94d44bd4b1983abc4bd134f592acaaa409571966a94828f571fe6aa2a532f28b3d07f9aa53134e8ad1a50a1e497a2690ae4ad3251a26c3919491a1d134d54adf24210e58a7b3b4dd232a254a6b130d65897289c6d5a2471b4795932491c75292269d295bec7) (br 148 (k 8 13 0x2a4970df1acea93595350ca9aa8cc709cc4d375b93f8388d0b2b0a05460feaf11a54a8c9c93989b224e66eb71469fb2c8192f2fd219fc1d26b516e518a925ca313eb50ea28d1b3949a141d552638649ae4d9feb71074bdae4fa8ccb5a8a925c41d3eb542ac45190e2bc6d22c972a4ea5543ae150a1ec972a4a39a88728c6b15eafc4c9192eb932d6a31d62ad091b095a9c8548af2a6cac919656ac4519be8d328b127adf58539152cb41c31dbe65a0f653a8af37ca9235a55950a18e4bab451ce4cb2a4205669192e3fb7c6f953079a82ce72b0a9a3265ea315f9c9228e96264b2c1c686a890328d1a147672fe6b0706b21ca13aa3a64ab56a9d) (br 158 (br 73 (k 5 9 0xb53acd56525e9aa94528f64b8cb59c748114d36875528f6c914a5696ab1) (br 68 (k 4 6 0x42a946bad44ed4a9a9374e63a4d5029d) (k 7 15 0x214a3a7697a941d472108bf288ba51d8d2375552cd414b896846597c6d146b615a65d6d2e5993746cadbb88ca9465a6eb5a6c7432cad6163ab2a042d5693d93b5294d21e7ec90852d596568ad274a3214b5a38af1926bad65e2d497a33579a8af31cb5485feb1))) (k 6 12 0x1394d49f1d45492e4ea146ba7217d3eb52b4648afd5d835284fa94752149d548ab36cbf214649ae4d926b70716455b4dd136b835a5ca54fa8d6a16ab728d8e26a52b1d5b47)))))
(br 138
(br 90
(br 88
(k 8 14 0x14a7123c23eaa328fb4d1b421d968391e9d1555254d88a769acf44289b5bd1c5292e0be7d4f4294976391f4d5b8a321438b1b292b6aaa934d4f49d8d88729a9697c42a46cf25c9d888ab1cca324c9aaa25bd34479572d09a9fd51519269d83a7c9690348d1e5b8a6c44b705d9ca2283ca48123c3ea9a9ec6c83a754614707274ff6d90715e8f55b5c26d270b4479461d8db6d24e9a28c8da6a5161447aa49312a6d9e885b2d3ac9)
(br 100
(k 7 14 0x2dca332c4d55abea3a5c4b7a5239d2e9a11154adf1d2b4b7d36ce165354fd539e91141ccb6d9fc2529ba36ce93555a694d134879e894d9d034d63a21caf26d5a930651b755a689bab7112dccb9e8a5a269b1369323d5a7523a56a9a32d1b9ea26cf0ad32d6d0ba56d44fe28d3628ccb858cb2b64e9d)
(br 136
(br 133 (k 6 13 0xa98c6b9b0659ac6aba468b26259e6ea49962554b36ccb39ccc4f53f99aa621d3d59b066da465fabc99a9251e7a4a89f5fb1c9b87f1ad634fa8e4dcab8e8692ad5aa3) (br 91 (k 6 11 0x5353d4b4a69339ea5a40b5c31a9a5594b1d1b69f2b4998c651a466b07d2053e1a41b2ae3a56a4c07ec89973d3c9b675) (br 154 (k 6 14 0xb3ccd07c8b0a98a929ba1c4f8d24092655a545689332cd7b3a8c5e5496063a569aea3cf441e3a18ccf24d3e6bafca9b0a9ea9298a0edb) (br 84 (k 6 10 0x131afcf4585399eaab1d4b43aab48e95ba513e5594a32cea2951267e5c9e881cf5398e8cf1d55b89) (br 196 (k 4 9 0x2b7334c499c751b27a51cdc955fc98a469b) (k 7 15 0xab28c29134515474fd29adaaa8f93347e7a7123a95263495fc474ad51e7a4cd53b3cdca494b28e6e146511a52a2949f1b67538898a47495fca594737257660ea714dc95e08a59466d99d8524cbfd2a6cb3942147372553797))))))
(br 82 (k 7 13 0x83de5815273a9d4b53d1b6438d24d53f2266da0e751668e46d071b651add3e525550ca2eaaa69488afa169a944ceaaa9ee26734d13ac48d6c9d35a6dc441ca59b73944cce216c141cb74f86dd346d0ba9d21d133ad9449d0b60935839335b82ad3a449c48dd254646c9da6b2717ea942c6dadd96126a321e6f1d) (br 142 (br 58 (k 5 10 0x40c304cb2de92625b19acf42dccb9ed9cb3a0e5b95a792ce6591e83a1c9396e65a0edb) (k 8 15 0x32d370c69d8ad32d9e4390323663d27723906d93e7f27443a4ccfb393b2accf4dd3d9a8b781e248390746ece41d3b81ca4146b726cab21c9f3f8db20e60dcc4a996a342d26535a5305351c51242d9e6904998ccf21c7235883a37671370394867974490912546b2e9c4a5a7b4d304d245051ac67f4f8519fd56438a4c9d3542ca926d2618f3542d9e152cb28d070fac13494455a764ec4ed6eb59fc36ec29ead72742d82568ad54444926b72965fa7a6dc2d359c8932dc634a440e7aab8d93b4b5374d455ade0e81)) (k 8 14 0x8d9961760e9a9f467a0eb0ab483cb4255ae568439fc9333eda35d9b58d47b08b6d9eab4d13932c65cd62619683ca5b632c8f4388d9969ac4c41e52dbc68c4cd51b26b073053a36883849c1d396366a870a9a59e48d85799ea8c6d399ac4d5a2b683b6ca9a0640f52bcc4c83937a588d99649a736d898b76d8dba4cd69a58c4eab4b1adccb9e9d45b856add0b546724a84eb1a569fcb749e362b52d15ab78384aa9271146b70e24295b1b14f38ab6a4ce44eafc33d9d4c5514e55a272ad4ea5b131632b6373d9a90720e5e65a0e3074ecd6ca81))))))
(br 86
(br 88
(k 7 13 0x1fc9b4641b4312745543986196a516e1db0ede0cbb7a948c8aa871289ac4539c29394a5115365a464a1194a68ca168ea9d11b9a8ea552526d3eb1cb792610f3b51cff0b47d1b94d8fa349d493b2291a7296a96e251d0b48e9a25aa69a43aa9a870a39ba9e98a269b948872942b913afaea839f46390e7f99d4f5133e937850ab349365290e9312967591466ea83cb66adf)
(br 137
(br 100 (k 6 12 0x27cb726c7926aa68a8ce5755365232a36af15e9d13a42c6349a8c19d6f614ea2bc9b4e89b46d9ec70c79c9962632918f354f636a9) (br 82 (k 4 6 0x4e4313398cac34d29b71) (br 64 (k 5 9 0x1614e4654b4a8a8aa9b1231d479ccd494a72b8a8f1b55cc1) (br 46 (k 4 7 0x3962450b72c887a32a5b29) (k 6 15 0x11b2bc8d93a63b7d3904e533b0a62a1644ea1bea14e66a1687a3287296ca45798e304244c1509a5b90b4a88f561194394b6534d)))))
(br 81 (k 7 14 0xab294c914a6144e41b27c7633abcdf2a59212b514ec4d618c9659fc204c930e520e22be6ec932ca9438c9304c63050355a4c16a6a9e92d194a11e4608ab9692a3c942818e89b8898352c57a7a6724d929d) (br 165 (k 6 12 0x46e3aa699288db461dfc42d0e40cc33ccdc599875b1869523a16e753c90e2e85d8884d91e792544e9fe876488f1c49594aa449d0b3592ac1) (br 158 (k 7 12 0x1190d29521d692849c93b6f9965bcaf2746737c93a6b24810b799a5a8d89b2dd0b16f2d6393a4b8756b416975522a583111ae325be0c2c91f5476391154cd4afb1254aa22a592d29423c8c79a94753d3b286071d) (br 60 (k 3 5 0x324b7a5a3e95367) (k 7 15 0x85a3237c939aa940d29ddc503aa97131cab1a65b1d0eb2911b09234d350b639bec90579beb70f4654646390ac9b7a5a5493a32d2618e7d27463cb49313a3fabc2cc83638c9465fea9438c740cdf304d767)))))))
(br 82
(br 142
(br 91 (k 5 8 0xf4a14b4aaa5b71276969434d12a518d6ab1570b0ab23db63583d4a94275) (br 154 (k 4 5 0x1793234f322a5cdc32a5a50d24649433d) (br 147 (k 5 15 0xa59474edb65fa7a2aadb0a95d5247adcb4a2ad3b96942c112d4ed82a32769ba7adf2965fa7b1b) (k 7 14 0x19f672aa88ac35d04393b374eeab710a9324a11947d9c9919996721e6e40d499ed7cb384ed5539b88ab2fda50a57d194c9af9c463864a54db28c87549be28d032ccc937ce37b152bd9464ed375ecb36fa6c9da6e9ea9632cdfb3b1e28d4b4ccdfbd9b64debb0b))))
(br 100 (k 7 13 0x13749d3b5c531445454d46f9968d87126d0b88a6a37e773d11b41f1246efa5173a8881b491ce9b61d016729a93944493a3226f89446ba5d329395c5695749a46d114d53b9ea7426a7fc6d074455e6389b2bdbf4d) (br 72 (k 6 14 0x9ccb4968ca9d2f20a4ce8b21e8624a8a3a72b1c649a390242ea771214785884b725a39d08df4647f13b3509a3a8dab7b8832c4ca3254d34d) (br 79 (k 7 12 0x4d5550714e66a195191bf5db290a272b2c65527d4443897d9c8a946527576ca2321ee747d2ba659a95d88a749ca0e4e507586ca5959dca867d96fa4dd539a88733e232d1636fa3631caf645554b6233d2228396e25a4e9fc85ccc4ea8d45608609fcb32ddbe26657c4d231cc7b0b7449624e982a36389197e39b1c7f215374d) (br 156 (k 7 13 0x752fe65a26b0d948ccd4d28a331cc18c9d15c4a15f6f22dc9b163191bf0baad342338914511134ba58b22d68c49069aa225d2abad2c49aa22aae473a9d2c244488a6a833e9194d4ca4eeaa445352ccb45885b8aa4da16a14b62255519c4afb3d) (br 163 (br 58 (k 5 11 0xb7089a7b4d5851b5b91b4793d88b1c2dd0b5f4a14669a88b041c56214249eaad4d352adf) (k 7 15 0x17b645653f93a4999ec1276a916e5999edf2e29a889aea9eb1cdfa68a6a6a44eca44cba7f0815f9b689a7493558c714654966891f99e6711333d82304cf6f86fa22a699fa91826fdf4b7284ce2f0bf44d8e4293a4b90642d192dd823d1654cd115158246d522fd136392c536b638a6e898ab2cccf30d0659)) (k 7 14 0x8da0eb0a22a90755b99e59b7c91a2267b044dc99a4f3b24f231beb9c2e9a24e99d358d232a596141e677d4c52db291f23eb742d234c52d8886f98e60d344da165b97f111e89dd9491d34a6c2c4c5233ac44962be4da174d444b229a7548d0b2464f4ea5fc44cf55)))))))
(br 66
(k 7 14 0x175921b4912692d58912a925c2056e489966489f58b7c5893e488b160c816babc35d7e5999f515574cc1fd2742c9b649aea32aa28d33859371104faa69b9fe6a8cc1d5e4a48b49c3eac3331924cd6307192be9352ab574cd62266b194c6c3fb62ab875a288b2bc6e2fd612ccaf99c455213e3aac428d92bf2bdbe9d0a942cb71d622408d2c1)
(br 62
(k 7 13 0x3044756e4894225caa8f4a1638b7579522dca9465827508e93eb71b55e6598227d469305b9448727e2215e2492e63adc8cb04a93a9fc1b58e2a9526fac45f996608af15ec70db4a5135599ec12ccea15e255bebf1b6839469eacc6fb1c8592a88a32c14089f31c1d552cb13e4798e36b7c3788a3284e66ab2a9a512cd3ea30af51b5d629d)
(br 58
(br 78 (k 6 9 0xb331cc90a2c2ade63ac4c30718891b4788ca4e6d245be4660eaf0c732459c44f61c60e1067330d96a91424a8510f4a18ea9a1ce22c1) (br 96 (k 4 5 0x50a334d4f41ea16549431d) (br 84 (k 5 9 0xcb36b7b110b7174cb88a6b3d16e3cc749e8d471) (k 6 15 0xfe489028eadca1088dd53d206aa4745f2890e1453e32942c7136c911616ec73692eb103f9234d5b956c301696235a68a6adcba2c60e6f88eadcb1888e2af))))
(br 54 (k 7 13 0x51684a10d75bc44838a931c5d88ca435e2222243cb63a2bcc3499a437ca131cfe499650d45d13552c918e5485b90e535bec72a5926bac49cb4230c85abc83aa59221654b265238896943390e31b41d1d17e57b25020ba57b7c508ee41a8c7112948d1b51952d7588b32c4284f66591ec7b2e38962a919258d7c5996264c2e229d) (br 50 (k 7 14 0x15248974690ba8105d1c44d24d52c90bab130437d7e659866384395f0b1c463cd42e92a3caa62237cc727c3d91e85a4e8cabc9c86a2547988aa5922bc3998657a066f98e1444351b243d12c65828abc872cd4647a0c51b5d629d) (br 46 (k 7 14 0x548af15e85b04a92887a10ec72ac694a65a50c742aa50c773a24f12b298294a04638fe6195e42d8254c443fb24648c24f9ae57952b1186558c9588ab32cc32c58e36c81091558c924c9151afc518767f93eb16f850936a31c4952368f1332face50c441c66a8cc1c25522df5786198e7b2223f98e8f192bd9862da67071866393ecb548525b96952d93a162555250c754d0735498711465829d) (br 78 (br 100 (k 6 9 0x2fcdb1461fca358b7c588f6c71394454647a0e65b0c10739519390d5be479198387f88abc839964e4354792aa9) (br 88 (k 4 7 0x124a3204712546395257a7c2bd4d51952d7) (k 7 15 0x63ce4710a319caa9c47b9cb12b092b2917e61c6c3fa330713daa93d4b5656e5a593a168cb0431e72839bf3517e659866081d02471065522ccc3304aa87aaf2a42a42c9b0285f9026d99d3d18363554afa6b1d1a82889a1ec745494657a0c9f4a8891c5353229e942a910820e16af0879998ea91695f4d43d1e4448c2388aa1a89f4ab7242ca9aa9673c94472186609448b11))) (k 6 12 0x7125ac14a4579821c8af3048a10e7f152619028924e3a4743d2689742cab2bca916c4423ab730d264746f9865524512690a349952c9192578c96f952b1)))))))))))
(br 142
(br 78
(br 148
(k 8 15 0x21c60974b0a34c919e0a46b576ca1be8399e54d95922ccdf2a51a6510e37d076da7a908aa93d46942c118ecb37d07b29d4b385f2e60690942968b8a42cb29a4499659a8cb686a9eb0481c1eca2a3611219392e81db4352973dea9032cb21e2943103a1d9481c1ca6a0f2daa88941c23481388be5cc0c4e579646cb71d2ad48d9962d55a2f9122bca98389325a9f60860d952f41c4d1436095a83cb4a140860a3683d543d194a13a8cb29aad41d9295142b28c15351a50c8d26d514099345)
(br 103 (k 7 14 0x13559449ad4df13923f113d8ce8391e6f996871be6593ba4a364453b51d1b818df28f1b9a8ad4d4df3ccf4609232890357712b8a22648872a843aa464d7d51a28972f659abc59b7e6a1fd1b2bc9740d6a0ca1570a4da329a9225d52cbc4cd0b889374f45c98e61a3e364bd3746caf4d551838a925d96295112aaa95b50b60c841533365a0e13ea294aa98d8b58190311a85a2d82bf) (br 133 (k 7 13 0x14a2aa6a5ace49cd3451923204b35755e28d8f11137938a34cd232cd8e1fcc754b2ca5a9a91966ad0ba468ea1fcab52864b6cbf91b7c50a3230a3ea7ada944752ada55283fedadb2fd6748591156352b463cf56a0be9f4ec752052ac1) (br 143 (k 6 10 0x73304b32325aa8c9712d4f52f8c891dec7f54945556a2df11926d515192a28cb34b57e9eb1c4bd1154aa28cccc2fd3d6591e2c248956c1518b5a682d5478336d3d9c95a1d432922a5255bf27) (br 163 (k 6 11 0xbbab6a6a76afd9c57d275a92a1466fc9d3bb2d244a8a48e2b5255552969aadc0cafcd44bd4b819774ed5fb3a6b33) (br 168 (k 6 12 0x13b2acf75b224b8a772315ab35344b9022f87256c39dc840ab561d095b36992449662d4c940dc56969b3d) (br 173 (k 7 11 0x1714d49a927c8b6c55527b8a9aaf95f8193957e6b4b14a3a92a4b58f5a8b6d2d5f9acbc4d5654b555b8945556be9dd9c93b0615b2750d1b30b3b81989464a5e8450e7781b387fc9d4b4ed1b4469232a9de25195266b3d) (br 153 (k 7 15 0x32c5859632cb0a7a3aa96228d95a44ddc9c9659ea5a4a9374f56a3229694343234a94f5854668a5c56748493d8449f268cef440d5f484ea484934346eaac12da9393b9aa6e8c8c128cadaaacc53e32b0a6ea2aaa4e6772324e12f270e3432364226e56c9c3a91b43b896d256074d) (k 7 13 0x4e4514a5c49021d452a8a5aaaca4cef42c10609d4ad555352970ab3149609be8899632c88d256ac28cbaa88c8ea510e5113252a4ed49232cb5295f5266f4d24e526de15b2750d1b498486c2b7c9cff46cd777)))))))))
(br 86
(br 103 (k 6 11 0x552d41d4571066fb1d37b3aa294a1c2e4ea9b91e8d8b946ea294d2c2e529578b92ad296f95b8d9674b8b5296072f0df6396d818a92d66b3d) (k 7 15 0x1825998c5796a4b952872ac359ae2e90e4a9d4368a321d7b40c65a2991174a1554873a89bcbc8728d6718259ded035a85ab0481c1d2b2916aaa92aa29bebd945254df81aba9ad44aface255455ee52aea6b4728a5a92a52a6b3d146294c19998628c9716a4a94b2737d2637cc131eba30c5a92e6f8de933ac7c3052a528ea2a4dfb38a59d49c952309ed23054d2cea63946b3306e20ea55a94b348e6b0b))
(br 74
(k 7 12 0x4652d579965fb04a312e519be638df28c38aa5131f0734cd23639224594628cdf5783ac44715489da7a511d5830b0a3469022498248c7b224c129a44a0e2dc8d60ca4a691260cf52629a6090e83a4cfe305071228912e571ad2724e938f84498248d6f6f0d63fab74b0a34493d4a583272a616b5)
(br 70 (k 7 15 0x28c870614f58242eb6839fc42c7120d4681891a9b0b6fa242ce6685a4c6098e9e90e122c13597ecf1365185b9828d87b23eb6838b356e7a5f4dc948eaa8ae549498a30c7338b289146919ac7524e938f85cb1c55b04b728e1625c49ac66b87324cbf1ac973dc6c4bc49c85564b94a85b048dc1d9eb5) (br 62 (br 90 (k 7 15 0x5497d372e45124e5ba0428d82528c632d375256e9a9073fab6a3881a932750d35182b79e936932f6af9360eb715264e49c9b49c7c57a6624ca52ad825b9461cc6b24c7f28d970b2064451b41ccb548979d424a2497cf66a32e16cf) (k 5 11 0xc105d5cd474455228cfe49c7c6d86f9528924c75aeae640855a8cd70b1829e90e3597ecf)) (br 58 (k 7 12 0x2e4af2cc43a4231cd6535b70b0c121e4e4b9be63c7c9d8a92446597a9631e7a23ccb438d6cf0cf20e87a58cb2dd0747d1142db64a51133d0b90890a07292b6939529cc2c52e92bdc7c32d52a8a169ab3e7a26a1e552cf236838ff2918e93c7caa9970b3287f1664f98ca931ab70fe548714e66a60b3c40f828d971b9b1b2929a36d3d4858265c2edab5) (br 54 (k 7 11 0x304ff0b043b06811e4725367a2a53794a4c24c8725d5250b3c36ccf21c72a890b47d294f502891466189bcec870c2ab858999c49b2a49ba1c1449ab2dc443afa9bc2c30a7aab4989b2a5190392e70a4f461594b9aa9225d2fd9ea5) (br 82 (k 7 14 0x3d17e439347f8ba508cb654f463a4e0a296aa4b749d462ddbe57c9b2dd270f56a8910e224ba1e984639826b0c12d69a28cd60fea3484bf18ebe972b79ae7656c7f4646b4382ea425fa253d0f46118e3b9ad570b1562acbaa382fb054722ca1268a104650aae7a2e5372ae161ac9743a4c0eeb3a065d9793355565154711ad3526d0b90871112508e25d9e88f37ccb439033057ecf) (br 68 (k 6 11 0x35c5495e4bb3cdb2ad1f24c5597e6d9263d16e0f4655561625c590f63e565ad30555948c19ea042de9a8898223e85aac91a06b71369333c7a69) (k 7 15 0x48b052315f409523c84ba9b33a8a3e1591aa045d47c85994a9286ca0aaa05824bc9d0b2dc9b16e4da84a99485d2a4799ea4ca696e859264b848974a160a0e7f0ba8888b27c9721ce221c55a3c933c8390cb2ee858d0ba54a172909765a0e69305224a542cf))))))))))
(br 90
(br 158
(k 7 14 0xc12dca1b16ad32da15852f13f2de728d286979a42173951cd7cc90b3daae42f0667c443393ea50852ddaeb10935ba5ea193313e6b95a679269760494aa49ba374b3d854a9693c6cb732cc0a974324f2fb684a94654a971b4bd0b18e9ba37271926bc86ae4448da7d4726ed721659ab5ff35)
(br 162
(br 143 (k 0 0 0x0) (k 7 15 0x5554725226646a7cad8894a9d111b89239c992324afce65225339326b64b6ca4ce8e536a225d3952c41d4d48d5f9ca9664ccc88a73652724a6975b54494d1d3b352da4e851d3789a96978d65fc6d2d2272331aa3a9a968ad9ed575253a4c52db2c4499a7e46e26aca962357f294866acf))
(br 166
(br 154 (k 8 15 0xd7156690874c4fa75051de52a3eaaa8d0ad4b6f254cff2691223771d0899a4ea5d5493a96c9226b6ce65252d274a44ba4e3924e52d7b949feb646c4de9693ada98a7f29a3846b3b5b272a3ca6a293089a43b9284ea5562252d1a4bd4b50d135266652c1ecb3a5a4e4bca6b646c89adb29a3aa29d03890a65c4ca5acf1148d213aa522427f1c59252842aa31b252ad41d1acf18e9394a35c9f51d318893965939518851d489ce52756c2c9b8649fc39192712723a993c53288dccd4742c484c993a629cca6da4cd0b545474e4a3b26aeb1) (k 6 12 0x35c67ab49751c93a3e1724d595298591223d0725d3a67a3449856d0d3a51cad4c61667c44245474c61628f278f99ea51369392717cb76b896b1))
(br 170 (k 7 14 0x2732944446d9e8593994a4233e237d15f9999e859074e6536d24652e3624b0241c8f32d2e9390b49cb6ca67288a748599e98ab2ad0369b73941d6117b4853583ac2a1a365208d9cca6b226aa19128fa1667943b0ca559348a3d95355287b51d5760ccf888b755c94c1d112224b32d632d) (br 178 (br 150 (br 107 (k 4 5 0x2528911acf2745b6525b99eb1) (br 79 (k 5 11 0x4e5612dca196f0713a4694ac12624cd7b51c8d42d614e9265893542d9f11) (k 5 15 0xcf5b420e89acf855848d2b36d94943275318894aa3911679598fce4b1))) (k 6 14 0x13912954cc72694b41ca32dccb4bd474e4fa51d397f921abdf457e668592144d9e41d3994db49792f52d218387fce45d6599d63499d26229d)) (br 182 (k 7 13 0x2865bb6a67a1651d4f50d3958575468a3a4d0b349754e5632908d9cafeb0939baa1658d644e83ac6d2d49ee2af913485a127264de58d67867ae2afccd6212f2fd9e33d62b4c6d3149d2da393f32d0712667aa4baac62b6379349c6490258867d3cadd0d63564b1c2ae232a4d4b49f94f57e0e5999f9128ce65249c949ff3925290a47432de1735) (br 150 (k 7 15 0x10b4cc6951c42ce249d43b092fac9079a8caa6a24f854d6e2bece4c2da55924e2268761408baafab895b4fcfb3956493a863dd851b2904f9264d858aba38a395a9329f85584d7948469aea3ce5121372b66b710974f95b695853a2630b14b3da8ee2aaf3567c444cd479a83da7e22a516e4d60e1962211f1141ca3214b76b84f19496b1) (k 8 13 0x24c51c2cb133d31272d8a23496b48599e58e749531a11acf449625f68e858a7a737d6b5595a6525c4add270a2524496285a8f7d98885e34326fab1ce9f4a48a3ab73910b9ca2349545bd3292a11b99de49991a888d758d242c73952e3689a4f4716264d450bce99d23694b5abece70a9d342a3947d69696858d4e91312f8d252a8eb464a770a24751274baab2a5ca489ea491a37792278d678ad99f2949d2385846d9f7951d0b11bc2d4464a773a6359d42e62ad))))))))
(k 7 14 0x2f29196735156a510e9314a499849dcf4304fe4d51126b7d534392ce40a22451748d49ca4948ba4089321d3d52c7c226a942e522e902226c71229998e819a85d206221be6126b8d4f54acf0af4a8af31e6a4d45490259eaabe91622e6a5d88a742e48711a55254a52157d56413d0a554cb2906594a17356f88d194bf88f3508b174da951339d91f4cd0e67a958eb1)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, false), (108, false), (110, true), (133, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, false), (108, false), (110, false), (106, true), (103, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, false), (108, false), (110, false), (106, true), (103, false), (93, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 0 := hmem (94, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, false), (125, true), (132, true), (112, false), (108, false), (110, false), (106, false), (104, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1.main
