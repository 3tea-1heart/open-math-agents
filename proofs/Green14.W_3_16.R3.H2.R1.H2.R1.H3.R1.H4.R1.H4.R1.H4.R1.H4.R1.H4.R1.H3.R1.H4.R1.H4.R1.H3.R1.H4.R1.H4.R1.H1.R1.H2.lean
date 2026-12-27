import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2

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
    ClosedState 116 238 (0x2100a0000000000000000000000000000, 0x104c740000000000000000000000000000) ∧
    ClosedState 116 238 (0x400100a0000000000000000000000000000, 0x124c741200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 138
(br 94
(br 146
(br 127 (k 5 9 0x7116f2112290b2464b04ad2fc69982d725e8ca269eb444e976c5) (br 137 (k 6 15 0x18e60c64c52c219291304d19da5234533a6aa65868a3467a5c6835f171556bf6f16e4d9a662cbc69abecb8d93458b4f) (k 7 13 0x909a2c52eeb0b0290a825f9322dd222dda250581244b7a2ed152d1446eb203b411c4c1182d32b25fa37193154a1929b4891918aa51bc51982aea375957cec4f54bb58bb2349129ca633aae364d34ad5745d1e2ecf6608256be95d656e36541244bb3055ad7)))
(br 141
(k 7 13 0xd12beaac2cecc55844e5a262b8419f412d56b576aa4e53714169d54ad508288af358fab7d9c9de2ca16898b13155b58a16556a15f6122d550afb0aaad323ccf29da32b0e19ba824fe52968aab45414de771923afb)
(br 151 (br 128 (k 6 10 0x3246399e64d44632346c9929b2a426e26b1ab257adc15e5db1ed623cd9ac8d95296b2bc5195e3890aa56884d91ed93456ee1) (k 8 15 0x5a4cf95b44325a2535515665656de573050aa3392b6276116a68b223854e34cb538470a84699427d224ad31627551163d8ad55936324ad346760e14a913551a6a8b44c52b6574f1669c99295b225045b98251b44689f6aa4495f385422dcff568b7628ab52d2bb0cdc15152c748ed8c33a57592ec2825d75dc51cd4aacceca8bff22315512b2bed7f4e6a51d58d591a3453fe722aea2d4452afaacd7e9e11f3958d1d4acbb2564daba6c976b716e4ad2a63b05c33d)) (br 156 (k 7 13 0x1673fc8bcdd4f614ad314515464cd4f55d374a626d118a68cac6091d45d05b08c1c89334ad1d4b5a2264384faa8b04b222eafaf61a6794b5c27d388e134d73415422658a44ca52dcff56cf4898a59d9ae28dc301) (br 96 (br 171 (k 5 10 0x13c9eabeb799e47b5d4f44cff2564fe7a3888f3fe32e1) (br 181 (k 5 10 0x7fb4ca927e95a5ac0a835f27b5127abcb851913d2a4e14666619ebbccd3f95a4361) (k 7 15 0x8f2a28c8ff54937465c2a32a6a59fe9ba261c3614f6ba4f4fb57501344aa6cadca8a32bc8ff6886f174b79e95a3851d44c5d26e9fadcffb0e9c384a3379fe649374fd2b3656e52e7446666949219ba5a54537959839fe4cbcac223a52a567a4651738854b5c912bd134eca5809a22a4a556e245667a9f889df490a5b59226b7324ffa6dfc959f6284a59e93d3895a2dcd3689334b60375))) (br 91 (k 7 15 0x4a49faa3b1264ad16a2ee6627b333ecaa2fd5a466ba6cd3499a7e95e745366e4dd5b9fa2695e4ca8ac69f890ccc35d2a9097f2b28b3726713a6e241ecfb9b9579592b89dfc4f56799a4294a5a9f91355e5775266a5a3a96a7e536576b2422b4d99596f61c673fe6616a56a54a32fe7e58d59515131768cbfeaf61) (k 4 7 0x226a895262dac899aec927aff)))))))
(br 112
(br 141 (k 7 14 0x2d468adc272b758da3373048e93e9c9399bb14bb0d35a99e2d4c12942bc964fadcbb61c5a9845a94a7d62912176c54c89508f5ba5a3a93749abc992949d1325293ad333da32b12b5b98e62982b197719) (br 96 (k 7 14 0x4cd2128cc7272a54748d1174844d6ba5e48533958a34863a952ec97a724cd294bd4111b2b026ccd5728ec2a59b33d0932de9a45d1ab6cdd2a2db2b2351d5ad545557da7af24c82dd2a4b1655b5a95b9997d1e43ca437f34a711338e9ae41a2f91116aedb457d6c6ca567a4ac8335e6e0ff5599c9731ccf35e26c527e9ba5633e6612a52a9d95576fe4ed3f4ceea4b52b22733b5963254bb316c319) (br 91 (br 151 (k 5 11 0x11d5ad8b4e441a6c9152c48a973716a5394555c912d5a32b27abb1b301) (br 156 (k 4 7 0x8ed856d554d1266539a33d22701) (br 176 (k 4 5 0xb529a6ba549d2569ba32c5) (k 7 15 0x4ea1495a644e93d48513628429464892ed13152a20b2b5ad341ec9b2ae6e26f0555e579d232535219ba262be579313a254d912a4cb149d1a2b5a6e249b937a5a260b5a68aa40b46577f266a9a9680a277515765d6799a028990536557959134fe976b)))) (k 7 13 0x14d4f5174851d1a2578b56298e3162631c4b56a63b3cd9808bf94e2d52a80a276b16a4ea04344c531e7aaea9462a26ff4c8d131cc52ed0b2f06f52a9a829552a5136789ca269d234a9226a56392d44c2272f80aaed1535373656a5da32a3))))
(br 108
(br 127 (k 6 12 0xa50915f99260ab4a7a66c516ed12225182ea9ebb97a72698ad4dca54bda21752128d6e4bd5b52d3b5fcf49ba73490b7ab8a0a6aad29f1d32491978b72fcc92d67313) (k 8 15 0x18aae9f4b8a233d222c4a3492a728d89ea5680cbcaca03254e446c6d4a36c4064a9ca36a53e892a7223636a543cec9da442dab5414951062ca56c53e8b0b048098b2f46d1a14e80cbd2525e9ba9e5fab282ce67a24501ae85f96a6498e8d26c64aa46497e47adc6545d295a2508e2c509b2d54262cd55b131364b9525d9820fa9ab0489add4a22e9da951a0a56998a46b045f9528f28c28e6e8ba67114a868ade0a2fc5094ac5344c916d2966a62b0495a829aa671118a4dc9489add5ad708d2dd294d55a25e7d1ccd7628a2cbd11688b4ab5050a52b67e99ce4314e2309024e58229da32f0ad97a9657d2f95c467aa492b4d4a295a3067a68cbc34d35a797e97ce62626c5b93556cbca2a6ab515a99a6a95c46031d))
(br 104
(br 90 (k 7 15 0x28cad475133fc46d5a4291e226c923aa551a6c236ad4da4a4790a6098c2450157897cad018e82b55e3c9827d0ad3e8a249a862644d55495feb705bd153b9583ea93134ec429569d9a55a2bcc736c37b3cab1ec89adc9596e7323e3a4d99224aad475fec50b7a5852cae5e2de262de0ad3) (br 105 (k 6 10 0x9d1664754ac732463b04b727a3c91d514c7978c1214af89b1412f4d46d2f2256e64982950b797a3705) (k 8 15 0x4fd2f57cb333c3494a8e9fd192ac6b8d752adc3e86320d5a8292a6c569516a2546da8c82469a92850c74d73fcba44a545593282a9421926c69133fed224cfe99ab56e2d252a8b51465662b4b723c850ff475395b95a8890b8d1fe56a368891e42da452ccca7a734562abc6284bd5a48a72a518b6b15a8cb26762bc4bd5f5114ac5a793328cb74451b4bc4d96f018e951464c511b2943b57aae26e5eb789b1c35d13569fe4e90a4b54a8e8ab2cc559ae579673319e59d5c89b1d8a29462b5d133fe3235ca52145295e899fe474ffb2a556ec1)))
(br 100
(br 127 (k 6 10 0x22295152ad524c50914851a222bb2b4b54d9a635cb32b56e2b58b2513b4dd3f6084ec94a55196f19) (br 107 (k 6 12 0x117b6ab5192dc232bf26ca72da28902ad9283fc96725b84f97e96cdd3388a8c4dd3f4ce329ca4a29b492b30155d254a86f2fca329d4a55d334955ac116e62a22d3) (br 142 (k 5 10 0x2dd110852de5689a54710b7444a5a4a84aaa6689a9295ab4c5087295825b8afccca526e2301) (k 7 15 0x44492a324aa8c28d1a71214166a392a72283254bd5a2d4c5495198d827602a0c95392851b1f650b044054660ab54a24a9ca8d1b304e614663ab44ae5e9c9258da950e28c85305233b0508b235a569a0a1609365ba551a2354a2dc6096f0116e99c65254e98a0de4da84c52955b13))))
(br 90 (k 7 15 0x912bc5255a4ab6c56b1c0fa8d52473679b7352dc7fa3aa48ff4aa02d30b0af32b4a8be1496094290c7430459225213e8d32b1429f272b4ab626292c12844ad39608ab4791d5ba4a9b92c60a365911a499134ed1d5850250ab456a7d5e22697a845dc853615a5dc94304a156cddfec5) (br 86 (k 8 15 0x4cccf0fb4ce96218de5d11d3e8dec715f6ba3a496261b2dab19fe4718f4f27aa7a4a33e668b9f77b0f29698ea08fb22d1a28d5731caf238fb504aa2bcc75122628253d5caea92bca8253a8c89ccdae44d1d2bd9e474504fb1363cd45b4fa5391626e89e55a95b5ae113caccd5e7faa46ba3a4d89917f257f87d171444da42e343c943690f227c8b234a55090288ccd5e2bc9da95131424e89242c758e2bc49b5d133fd5226ed7295130d72bca5c88ff296aa50ccc4ed374cdae2fcab8984ba267d7fd5c14e2652b1d82c5) (br 98 (br 76 (k 5 10 0x16e4e956c131c3e953132ec54a6c4ee7295911304c78e89d47576a505fc95195d8b74fa3aff) (k 8 15 0xa5227391a71d4ac176529e4e2908af2b234a1503250bbc0942b0c6c4748ea250a2bcd347865224e213e4091a5591eaf26cff295175086d926d726ca53fd531109fc95197f8a2c94559255dccc57e66adaa6a5ade8d89b2ae6efb579135158eb713b4cd4a0a55596f33898a52a4b711e5b99f336b892aed1d7f8bb0935496e5084797f3b52b5c4955d5f92e5b9af1324aa7a665dbfeae25eab2dc9d0ab2a4fa2851692c4cbb07b509765bb5cff90837aec6b2acfb093379377da4b2122c7d07da79f69285494a5d69c4711397d3e662516e294b7998dd5e2bd1d2958ec1)) (br 74 (k 6 12 0xa34cc99c4c89a9e911339ac741566a4d4c62ccbb2bca126aa326b334687d23c8d1d493295525041f8c79f14f8960c814a56ed717628dae4392228c91579fe2be268eb6c92a36898ff45d374be42d3) (br 70 (k 5 11 0x24519329591a49138942d70d75092238c748ebfc29e8baf65bc95196b9426998ea5) (br 66 (k 5 10 0x11924a8c96c3eab250a4a8cc84ff4748cb1caaa4a55c9131e3234d42a5) (k 7 15 0xa934c548549a68735cff245429d1a6591ae489fe2854a71093604556b90e35d1b31d227f86bd5d2d52c64388126591c4a56b98f194e8a569c945b89d90e8bb5d4f34cc75292218f3d1ae92a3250a7626285fe65142285a654a4a2ae8da9632751132d8db99a4216ed75198e486c6a7a761ae63c6471488b74b450cf63a7f8a9554a14946ba3663c644c956b722663b4d4a7d))))))))))))
(br 90
(br 130
(br 146 (k 7 13 0x8528cc69223dae24795a9cd3c589025c94a282b92957648891344c556a569ccec2e55a4897690a73310c53465648a6256a731307d2bd025cae29892224531264895e8a7e3da52cc6955953686628a359d75a21f4692eca51fc94b45b31d) (br 141 (br 137 (k 6 12 0xb722cbf34c365425c9a2629d4a6a565912962a7c6292b7093b4acb768c74a4a446898a4d4c5c6ab42f4bf36cd95095ad798b39) (k 7 15 0x5d5d561214a312a639724d5396292b4b5395692d4fd2f68939a492b2ed8d575394852d344d97d86295aa4ce5214b4d13666ee11c22149928d721464cae69215e5ccac9168d142e4adb694d4bd45bc8a19a2baa8b2b4e6c227f2b4e6b61b2b1a8b2ba4856b14bf2f497b44c77dc745696f2b48f2fd8a688c5344912b66e2c75f5bcbf4de933b)) (br 144 (k 4 8 0x9b2bd314dd6e4cb146394696adab9) (k 7 15 0x344cf36417996b468670b02b098ab4ab4344ad31656949499fa6698ac2b719e5f98a5b5295868625b432b692524a497345958a798cbc18a5ecc6b6538c53669339122475471644e9d4919786995ed1a690a4bc9127d4d4c92f55c9f51894da56152d575685f870ab4992de62384b1c2b1462b64bd9cc4c628994e4bb21533979461c2cf344bab155b17))))
(br 142
(br 91
(br 95
(k 4 6 0x1825e9f41ce56ff244a5)
(br 74
(k 7 14 0x149094d5549405c2d308f16cab1eda6bd2ec8926c1d93e24263259f60e6362d881284f6559365db1457ec2a6a4a18479142af44c92bfc7da6eea0c6a6e05821bd4b26e5ad11821027d26c7da44c61f9015eb242ada260976db)
(br 109
(k 5 12 0x912bc1f45d235a2639761cdb2608c11fd3499a5eb795eab113494a73e8763465b29)
(br 81 (k 5 10 0xaf89a922264a5385b80b44bb14e70b047f97ac9) (br 144 (k 4 6 0x1434c44c68e99c4c50a9c69a6aa299301) (br 137 (k 6 12 0x15f1bcaf3fc25876ad8c64a49798e3613c9d34c973d936559f418e524c89f70956931794ce9ad387e46c7b26d7a15f3359557591474acab5154997a0f01) (br 165 (k 5 8 0x5b5491a649d6c5784896c9d17ac93c8992ec943b) (br 46 (k 5 8 0xbe92a674d12696a03290be968fa53a02e1202990c624b4d4065f59) (br 179 (k 4 7 0xc1324f2a756c2bcc997c043b) (br 186 (k 4 7 0x294731929b2be025164b2f) (k 7 15 0xc75f2c64eaacbd16b4ae92584ad808af3ecbb4ad6b9287353898ac2aca8aa4dbc64e5d474a4b0cccf215f2540439a9cb6ad2aeac2aca8e794e44a2c6ab62c5b15efb28f2b0debb2623460292a92649e4662ecfb145526decba8e58666649e4832f)))))))))))
(br 81
(br 112 (br 96 (k 4 6 0x2aa9515b13082b0db44ad24b9) (k 6 15 0x11352450cc414f294e52d1d49d34ab497c043ba9222c9b539494cd4b4e626184794a8a5d0d2f80b44409560f653984809e4a12659edd2e4bb1a24c4fb406d60de46b449fa3af45e95ad9)) (br 77 (k 6 14 0x6caf4b9095378d224e9d9bc9723d1a24b0152b4493a2e23692ced8314ebd45ede45f1e2866f61c5729c7f49d35979319f8d1af9fec901fa8e979eca5688a19f6d14c521648eadb) (br 147 (k 5 8 0x14b5b0a548686dd2e457d24b88952e5822bcb968c94a4a865665f01) (k 6 15 0x192d1204a11b264857b04c967cd47f8344bf2f4961acfb39a767d25a908bf4eae4ff3f85e94e275215c9fc8f431a2183010ed2516690cec929cd132277b24b5f4d4fa7f8894051345cab5295e8d))))
(br 96
(br 154
(k 6 13 0xb2c52b44994aa12b2b92b2c0a739d13941d8b9125e51d5b5968695a27612b6b2a9ecad2431a9993a8d326be11a3aa72d293a649f44bae4af678b355c942b289e052d585213e8c75c8cf5794b01)
(br 112 (k 6 8 0x10420a55911648992a2c89544f22c512aaaae49c92f44f162551329ae36125e8997249d696352b49) (br 98 (br 92 (k 5 8 0x7736cb3126c72ac4bd134992a50abc4aa5c50eaaceb2250edb21) (k 7 15 0x931ec8b25ca1a0e25eb8a7361164419283c97e6d90325148db484762fcdbad991164d1898db1664b165214a9f40ba7d1e42ca552622693284ea2b47d23c37a55214689340956af12a55895a193f9292f49626ff)) (br 105 (k 6 10 0x4e4599434b175752e42967d3fd265994e9512951e86958956352992cbc5c94f33d0780c84539165598f13) (br 147 (k 5 8 0x15b254b91724ad845c9f7492432b0db2553a3a859a56ca6cc94b0a5e4a93b9097f01) (br 175 (k 4 7 0x5659e6399223cbf4e9b28d) (br 70 (k 7 15 0x149345251a3292538d17e59a4a1a91e9d364295564b9665f95f012544b91e345666c879485566d8ad6397f4312ba4a7ea389536cbfa1ecc4bc411747936d13689435c9013655ba51a292a024e9b2486522acdb2fcc7a1e5c6895a2cc9d5c92b8918e55966578d14792b7b) (k 5 10 0x539234f4ec4b17c6912e6397e73126409323d9b65594e5fae4ff))))))))
(br 86
(br 74 (k 5 10 0x3cb4561173012444e9024c972e104cb84914d59e409766d99369) (br 95 (k 5 10 0x374fe5794e4fae413a811e4fa3488157a7250b1450a02d9) (br 109 (k 5 12 0x9722caf24da2639929b10248a347dc9c285367fb145095735) (br 137 (k 5 13 0x11b27433d565395e4d90146b44202e14d59edd2d2b91a25a55e55b14c93642bd8a32536c7) (br 60 (k 5 12 0x1b29f22ca72ac264ab97a6c64bfcaf244a3ad6409924bdff830bb4d99e57dd4679b26498b67) (br 46 (k 6 10 0x63d3922c33d22d2b32494a74b7029ccbc97b64679725d98e649b3750c926cc79792fc798aad9b367) (br 179 (k 5 6 0x50d5f15e67b84d93146e8e1244af80863cbc915a5726b) (k 7 15 0xb93458332431cafd293aa6992232d38f22cd909e31cc9b48c75a5225a48bcc829f235dc084a5016897663e465a9c8a76c863da445e6453ad38136539d686b1ba67a45bd694c79179924a53a5b815a5393644a63cd91998f22cc5364832f176639925c899176e10c797ae463abcd775))))))))
(br 76
(br 156 (k 4 7 0x17a6c97edd0651edc269936c522725) (br 131 (k 5 10 0x1a6c5244b92eca38b93852637b3cdd2f45db64a5) (k 7 15 0xaeb857148490cc4ae87fb14a3a2ee149f772f2425765f8712290a62691724492a6ea6280dd49087f972c5384d397daca491280a74958f625eb9315016997a7f93b6128e384d324526b59277fd34908aea92794fcd32029d97d0ca29b2b4881ba94d208f2364c55f9318992b25)))
(br 71
(br 131 (k 6 12 0x10108b559662ad2a1e93ec53746993ed92f45bc7f165c2509121e4893e922cf29e9d95e2bccf35ace2bcf24951b525294b52ad1) (br 146 (k 6 12 0x3aa524ea44679ba8958461404235399893ec520480a62d915e4883cd14d92775d978a526caf13b4d95e79a592ad1) (k 7 15 0xd14053106579274a2a5aae949554dd3ecd14c6365d2f21dca4a037f2028d3ecbb6b262384d91e48108925927808d422af24e9265f751a6628dd4c6368519e26375575a26293144da6344e129d133ed494c6376109529e56a493b899679898d4cc3651a49d7b471746f24e9318a69a4e7097b8f3fe5f4d242aea8a3fca5ba8c73153a344bf968a7698952fca78dd0ca4a6259cbf898b0c4c69cc65f39)))
(br 95
(k 0 0 0x0)
(br 131
(br 46 (k 6 14 0x1c26dde4629926ca5b311c29ac84ba8f2ccb1aa2a43611ba98a4b390e13747f364c95393e4b9366989d9372f14e9527d66314b94a4d16d8b9295767b) (br 41 (k 5 9 0x53cbc791ad674851336c6794362abe36e6a468d9708a72eda685) (br 36 (k 5 8 0x62ace6b08a649e462c4c62a54db06b89976278f24a89b4d5b67b) (br 31 (k 5 11 0x4954d0d63c9b690e94699b4529b7712ec3ca422bc7d898d617acea692e584e14a5214a9b685) (br 26 (k 5 9 0xf24a89f2f15767286a7937211571313694b6caf91a7085d9167b2bc4f1958a44cb0a55a685) (k 7 15 0x25e6b25e792762ae73131a2314912ecd1a6b6c951368992a53d2f6dc9457925375015d49759cd62949b1927d59cf22f4dd314d932626314bb364bd3264226b69203454a52d1c3214a8bb156c5235356da143ca263752a4d5b61a64f1565789f1314252936791926e98a9536d0a21142b897617668b6e9a44cdb9c89dcbc9536e4a44c95172629926d9f4a38de499926dd345999e6d9b25dd9d0a2b))))))
(br 141 (br 46 (k 6 10 0x29c8d284c9294b0a4270e1c90a629498a6c9a46eab67da4ba126292ce426da2909c2408c729ca6254da29d422e4e1295767b) (br 41 (k 6 11 0x2552f4846b12e4594f1336d270af5c94e6e943aa870a56b6284dd31491484e1898951e5f64fe62585a14fd714c64a85) (k 7 15 0xdb29c34cbb4a8f26d8846da27392269f9b7250b0d1d6757e2637498a86958d2b94949cc4cd6374c5494f2484a1384a1d847098a694952a13f43495b68525e90a2629cbb4a9276d870c4d251ba929e44d94a6b1c29536d0a350a53c9b64a95f89a4a1c34356d1322635cc452ec298c950a3f0929ae96374a71ee5e3847b899356d9613452a49))) (k 6 13 0x252409e4af22c50d4f97a26a5a669f94b44db29ccc43c9726ddc4579a6324f233caf2f52b0115e91))))))))))
(br 146
(br 137 (br 100 (k 6 15 0x10459505612e6d290a8a5075e9c9f4908a2c890248a8256983550c13e93a5ea8abade44ce426c71aa29b29ccc427da65696ec5) (br 156 (k 5 7 0xbf33cff53c5e982629ba99c844d4d36751e3058a9d) (br 86 (k 5 10 0x1313146092268ac298a838f262689b24498ba52aa2d2a4b156d4d52760931aed349d) (k 7 15 0x13ab14849da52810b0e3d6d2f58298a82d286997ac1506f22df354ce4213260c858d07d13459609bb69a68b94fd5433cc12e4ddaaa4434d825f89d5c875294596c9a26e85b94d3a94d274b2c1182d8b1aa2ac5213458b2b)))) (br 131 (k 7 10 0x36491404d1374db0ad4e58a6993627d394068aaf1a26d98a26cc5a7ae457972324db4d9211925dcbda64e45db32698f69b2e58a2e4c99acc44688d529229895e14658b24dd36d36202c9374cf3066a1629b2bd8b3b) (br 139 (k 7 14 0x23ca31495195ac91a6484c90f7592c4a34dcc480976568a32b592374d330493344c9488952b52f2fcbe324ad2424a97ec6a455b34939404c939891324ad28cfb27101264809228f3065e5890116644b24d9305465fa9434c554b49d2b4c197840a6485306425f84db24c12fd46b9) (k 8 15 0xc128c5d95a2ed394eb4a2b4912d8a55bd9227c9128662936ad3266e316bf9f4a5dbcbf9f88d0bf28ca7b0a8268982b9246af3b29a9d9595353b4a6be3454129b5b9b8a5abd14569225d8b664aaa9c8acd74d9515399b85f946a2ae45fa46af311394acc92ec4d9225da56b20fe5b8de67b24ad172bb5189bce45655e9a94b2b324bb588912b4bb5f8b92fc731f5392b49cabdb7271a65b9324ec2dd92aaa032f09aced1e3d9334f4d8c716e42a9ec911669aed39055a3c932dd8b265a6649ba919384ed6f26cf71b09380aaa31656c11924f9ba559825fa8c4eafa46a65724cd1b5146099e6ea4497af299cac4ce4ea7ce451a7c69c055e26e99a4ea3304b7137aa94d959925db1460b6c2ecc997a9e93a6eb2b4dff21))))
(br 150
(k 7 15 0x2e4e1a1a8cb70b9a1a02c1534609461374ac85909a2a0ae68a23d4925651b44b1ab5c22e4dd34433cbf5c8cf2fdba28cb136da3430d19bd56765549bd6470b134d506631b1729886790ab895651982b94c6422e49b486530727628c90c1cc15c8ad3051b7094d4e4e134e63170af58cbf4bc254b9ac8d1375625fcac4acad11c6bbc9f73712a5897e6dd0c2fec645eb6a1cc63727)
(br 110
(br 144 (k 6 13 0x1554e4fb404808af679b66c97e5c976a32aa9c8af1c2851ed22554fb5da571b26a139478d63b92acf709b66c89b2bd8a5c97707) (k 8 15 0x13951c1e4af27672991ec12339515328506c97f393a93ea30e19ca9aad132aaa5e56c044e54d568f64e4b9365473514d594aee355a1556d48a56aa9b20f72b554bba294557497a7f6b57cdb59489a873b0ad2eda35556bc19b74d56c23ca15856731626a495f9ba87479c85d147392ed2b17270936ad2866c98a44d4950e72aa95a98a3e6b1b0cf36cd9344c52ee361394ed458d8e657b3cb936cbb9aa5e80c1c2956b24c499562b58f132c4bf5667215d97a86a6a645d9625fc6caea9a6cab66317))
(br 94
(k 0 0 0x0)
(br 154
(br 144 (br 166 (k 3 6 0x5554f89adac528f31) (k 6 15 0x4e5c2142c121539404c93e8649f45a3847b5d20e4793433cd932501306ba4c501554ba9c9b458d55404ba324fa2e50132582405659cdb4404c96097d42a34628a3305724ecab2be029d)) (br 131 (k 6 11 0x315013248995e5297257462ab53915a9cb04d3708b0b14db34d392ee8b1b2baa295551637312aa56a0264a732f0aaa72c52e480b04d3899b729) (br 141 (br 152 (k 5 11 0xcd89b62897952cf70ab4a6aed554ac5bb2464d144ed367094ad9) (br 170 (k 4 9 0x183a1b4ac2a09b29cc4caea72a1ac33b) (br 92 (k 5 7 0xa09c24912b3d97444d2f70ab450a1456a92a1a56c1) (k 6 15 0x29a4e9b263976e130451d734f8ea648b73266e60ac22d29cb84c1586561edf6176e1a1b14315a98993613961626bc9f6a1b3cd92dcbb26ea1aeaada26c570ab470982534a12b48db4a72a2d24a5)))) (k 7 14 0x5793ac51c2ad324a31692c8bc8b250b15493a99256aba2f3810b7c0ccd7517256da55db0ad6c115d5e6aa1175599a8e6488b2ac9b80860b56a695b6395cbca4b22c2ac280912404fa404892875e53eaa6494953d554bd8b39))))
(k 7 11 0x26255abeb726468962b09c22ecc924eb6a6f4d596631b13247c5c44e6297a2e5dc1c3847d2bcb98d84fcc5a1257814e4a1346268bca49b9371f4af3fcaaa7313132b9ae89ca3eda50d3144d6d3ee9b21))))))))
(br 130
(br 86
(k 7 15 0x52d44b750c9b2fcd713626c892850a4c4dadd23a57976c53844c56d4958eb49ae50c2163a28e27516e88eb1c8dabda270972910af4957562913385ba5ca7492a365f9b698a9e16663b463a6b892b452946d5e5d93a2dd294751b50c8ea75355c8d146dc32d0e19ca9a29c8b978b9b48b5902499c3395d5698ba5696a5218b1338636a9)
(br 141
(br 92 (br 84 (k 5 7 0x7da744e9852d25a3890a7d1ba4e8dd5a4e2276ea96d043166ea0a5b17) (br 78 (k 6 15 0x1259d3768aa4a32a0a4bb113547525638b623ac736d4626ac733cdd38519a29354752b4971a610e24cb1a92a4451519b08ba5053292e047d94e92dd431cdb2f4c59b9f6a1a564ae4b2114e3ea4b2d) (k 6 12 0x2825d1ba712644dd5e678d12c4a1244a3398912eaca475c2853129292542cb462a5a518a35e8a36e8994952224a97b1cdb33d0b21))) (br 112 (k 5 8 0x9ba9250632c734ccf1176399e242992dd765895ec518e9692b5898ad1) (br 142 (k 6 11 0xbb31c4297652c945c56192af45d8bd5798e6797edd13a38942a8ad228471545b290b1444c7d494bd314c76cabaa28bd31e5ad1) (k 7 15 0x5db74b11ba4ab642c4e6d1176589a651c50a957a374b15f9a22a2478e25096268a958b3b1a66788cd14db2c52b2fcbb33d6d133636e84dd414a53bbd94996d15a262abc2748d5f98e28467c649cc957a1395194254936bd2825ea4aaf2c4b1a569cafc95a4acf6e89957525628a0a4ad912bbdd15a313))))
(br 146
(k 8 15 0x2148d039b289abc8d344af4468d35eac4475722e522408b926e8bb5d4f9094a16eb958a7427ccf2ed2b4eb742e45babe42c515f50c44ee2b0a624c94f57d1ed31a65f98eb75e8bd2dd624dc9d1b52162ce4d115f3153513ab728c316d69acedae45c4da6a62ced4a2dcc52d2bca96da0bfa195f2fd7795a2e9bb5c9ba6eb25546891e26d7a5f98ad717a62a969e2ac62d5d3314b5747b5ba2ed75548b98b398989d10a3e9ba44a44712baa4a52d18eb642549d488bda42d32dd1226285262b75c88528cb9588565712dd31428f2459224b8b757b5c4fcb769cada32d)
(br 91
(br 140 (k 6 13 0x34c69977435ac6398a9d605755a44eaea5898b5148490d849098e12b4291b455d569575a262d34a9) (br 144 (k 5 10 0x152589c26c8bb2e58b434cc15eb96997e6c98b2b18b371c22bd8b31) (br 148 (k 5 11 0x244b95a575574c5286a4a7abab64a1cb5614e42fd2f6c952b0a7313) (k 7 15 0x2733318a20cd15589151f76d5b161a253e6d372f28618a69d0e5e156a2b164dcbe2638551345690bb97a86d99e87098a99cf4fb585499ca631d034e7aa4d5db24b9224ea9a9c8d14e49d2e4c5579522e2c0af2a4a5ed95a63b2b0bab44b93849d2ee86a6a732d))))
(br 151
(br 81
(k 6 15 0x3643867a68972b6ac2246aa17343a48914e49d2ecbf7d93998c752d1315e973291722e4bd345562f7362d8f6458d14d91d22f162f51d1ed399dc4c51d7a639c26c99f21)
(br 66 (k 5 11 0x131384b918e6899e5cc4d354ad2d173290c75e9b2709765cc7521) (br 61 (k 6 14 0x384b914e5e9a65598e5d8bb989f71d4ad2d0c78e97298ca4be83f98f3b58d4fb583e2f8bb26cde498c747c5d13) (br 56 (k 6 11 0x1164dce42f67248a6445d1c98a8651d39245332124244db32b4b5290d99c92218e6cce51f170d12e5229693a156c52f5b31d) (br 51 (k 6 12 0x2ec9d1565e976d91f63ed372fcc7365332109990cad2d0bd8ea765ca632923a709725dc5c4e98a4d95e699a26793b6397313) (br 46 (k 5 10 0x9ccf4fb4c4a1a629bc841b29990cad2d17298ca469952638b95d8a947c5c2da564593713) (br 41 (k 5 12 0x13936429c9998972a1a6f212432b4b52914e679a663977171162db362bccf95a7713) (br 36 (k 5 13 0x8351c9113b1d4ad2d4a498c84639b3171221b25ea946ca04939c8b95da8e95a523663a2e64299) (k 6 15 0x23a9d272912a52b4b5290c5a6ac29cc846395317122314bd9ca8e2449d176d98e945476562a65211e5f902a089d532aa5de847d9777d63c639776b1766f18e938b8c73664299)))))))))
(k 7 14 0x276669f9519ec745e9a337153314d43457b2d173290d79faeaa88bf33d512f53a54c6413ed7374bd5c97e67c8444e661c26ec5e623865631417652b14bf2867ad918add2622854abd8ea521c28eb1531908a535cbb176d919e6caf44fe3a90b754739))))))
(br 110
(br 84
(br 141 (k 7 12 0x3ed1714d8b9f739504a89795c541deaca70847aab4125efb45e734513b505175e547a29174e53144eab211474ad322e54e26247d1683191434ad31a0931539078b92f7dcb433ce1a08c94acfa33ce17da7623d4f35) (br 140 (k 4 7 0x4cd410faa191e3258b072652b) (br 144 (br 149 (k 0 0 0x0) (br 131 (k 5 8 0x2f4bb1165da66c517a6c9b6629931319e5d98a9aae451c5d5e972e1) (br 81 (k 5 15 0xfb1f412aaacbc8f27df6998fa670e17d8fa999e5872632d5348b09bbab0f39) (k 2 2 0x4c4fb)))) (k 6 12 0x4cca294598852b1cb12fccf31672990fa1e53245a8c4cab4a6867aa92214a49ce5329696525b552555b170c5326724e62e3148b9aa5b07))))
(br 108
(br 127 (k 6 10 0x2fcd131428ca75e8ab265a2628991bca722d7f1d0d188cac88c9c5f95a9aa724b9362f4bf4d54713) (br 137 (k 6 11 0x47cbd6fa8a4eafaf45eabec909b5193526d5a62b1c5887d519310d48f56afc4c93a629626897aab) (k 8 15 0x92d0d5111e2772f23c7f51a0e4d49acc5635163616335316229b30eb1aa24ea3623c98c4497c6d3646c9a864a764a872a9114851b2f8b193a874851b348b32f4c531cbf4ace62fcfa2b43257e97c6c92c4523271273f98a4692526a62cc5278da0e50caaa3455cd4c526b2788a9414b3349452a9d7a5595149c9b4d5662949b2ac4da4eb36889f28c4b91753d0e518a348936ad1254dacd8e2c6a8acc6393ea5284ab628bd08788a0e8d8a156946a525eb3946911164869e9b5d8ad2f48f2643fa8aaa8aa1672792a4473146539f57f1d)))
(br 99
(br 144
(k 6 11 0x274bb27cbd2bd0b25266a09f6504fb9c89d24eb927abd92a8c9ba268c8b93149dbcaa2a3c6c0c2aa92242abcbb509134e8c1adaaf628a8a4e852757311)
(br 150
(br 78 (k 4 5 0x24a7dc6c5164a8dc6445cd19397311) (br 54 (k 5 11 0x9f2229da4e24efb8e9314ee6692a2ead08756b44b5a8ebd15ac9) (br 60 (k 5 13 0x8bc451b2629cc942871d49df68da6692a2ead0fb528fa9122e3eb248ba3292af442912d1) (br 42 (k 5 9 0xb9225510fa68e0ca893c652f44454a46d4d44517386aaa2899a24979d64a91) (br 36 (k 5 7 0x32aa51d452d548cc945c9665695e28d4b36d2f8da1535) (k 7 15 0x324b92f48ca36445f668d446497a32ce42e4ad54456934894050a2b4ca22e711fce1528b9324a53aa444795a2966dab29109b5693e652f50a190fb346a23867225e6d97f1b0e270936a31f63794b1124a3294aad488944be4a528ea1c24da8c92cbc5ecf4db428c43f8c638ada4451da191146e3270a6a3d))))))
(br 78
(k 7 15 0x1114043cc9480889a96226112744e4a80a448990a5298a15b133ed119aa4b392729aa4a2e6228da33b126a9292249d1146d3549673a524e9a972929353162670a3399062c4d4f524fb9ca7a80a32232914e64b8d29a46d199a8ad2ed3992e0444d493ee2280a32929134d5111f71b496737514692a6a496320fb5797e5dce468c65258dd14315454d626344fb515358da3351)
(br 156 (br 72 (k 5 10 0x22ebe91b45eca8ea14651c238a94a19c35531a80d14a1a6725) (br 54 (k 4 9 0x4d9c275115454d5253142f55e85) (br 48 (k 5 7 0x5797a99136a34448f17a5098a31566314992f55e85) (br 36 (k 4 8 0x2bc569925e91d5298a92a6a79) (br 30 (k 4 6 0x1c97a629c2af0e2a1a6a7098a79) (br 24 (k 5 8 0x2944514a753153549480d14264d14d8fa529c22b4a560c992f55e85) (k 7 15 0x165142648d4a53153549498ab2708fa1a88a284e152a6a62a4b5d14a62a03450632f533384c52ecf244cc53870e2eec647511a8834ab4bb316362944f60c809c2bd57a146291ba28629e5635451b14a5eabd0a19236264a34951110a9287152ab4f225))))))) (k 6 9 0x88a3668d948ea94266558eaae8da8288d5498a4e10b1349d17978d12bc91928a12448ea4a9adece1594929e63745)))))
(br 93
(k 8 15 0x294a72746f4bc4bd21255f64594e6d9452755d4b4811722249d2e4db57c8497cc49192a143144894a8593972485394b63a988c92c4c52e4a52986d97f2d18a64c84ba1431d26c36d0a4eae4ce4c453a2eb9294c53dc445094e4d90e5286f27d22274bba4e9113eb9139978feaf93e8725e3f8de1fd4e7da6d9227c9129c87295b628aa54c51d13ab929d7ea311946c5e98b4553d4a14ec928aa8a94a136c90b163a4b49aa4b210a153a4ab3b6c9093ac55c81e6424e90ac557c1c36d4a70936146852548ea4edb4952212a892c47911b45d25979622671d41d17b3a444764e9ab6e5a2e42a8fe544ab3891a915f8b92bc9b3853aad)
(br 78
(k 7 15 0x264928a8ce56351e0e494a74295a4cb3cb336c928992b59e6dae44c91e56afc286228d89f8391ec508cd14a5495012b56223290ced27232ff11f135f84f95abf5c9b613f132732709651d398dabca709f57aacad24e57acc93afd9e1167da6ca110e7f8fe4fae4a724a53916bf1fe89ab592a3)
(br 75
(k 6 10 0x4890e2c499122ad57b3c51acc4894690ae41ac593ca424897256966c9099c848583846a16364783691e27cab1d48d42c8622c5)
(br 72
(br 87
(k 7 14 0x88a0ea12644aa4a53932ad2265747da16364c84294b1d46d5a2ab212332d83870d5565514a59c89b2348ec9d1992af490a4a8ca22b317a908854968a14e852f6a2b936c4c88f28cad264390ea47938bd36c59254fe46895c954d44632bf20e89a4e8ca4a4e498c6d134951941d7a215251d57246566d1)
(br 95 (k 5 9 0x1452644cd44299563e9164c94523c9c3a92a52c648d) (br 92 (k 3 5 0x4dcbcff27cd1) (br 100 (k 5 13 0xeb6f12a928eb2f57cff12acf21c9f19e7f93eb316646a94a711a3fd36b1) (br 109 (k 0 0 0x0) (br 104 (k 4 7 0x92c7415b2d4a919428309bc45a368f52a4abd) (br 89 (k 4 8 0x2f4a109922d7a7da4b1d46511) (br 86 (k 3 6 0x2667d91692962bd) (k 6 15 0x4941f461428ea9291a59525514e21f62aa3647a1525419251d4ff08b3aa3c854d896a33330de4793efb5052abd2844792aa50ff2957a4caaca7)))))))))
(br 66
(br 87 (br 98 (k 6 11 0x7990c9497a6689a3292c1d1b095d85998eb2a3e9731113f5d23688d4459892a7cab27925c1a561e57b39) (br 104 (k 4 6 0x9b38483a034512d8da3283d4489a0e8896739) (br 109 (k 0 0 0x0) (br 92 (k 3 5 0x83af49317b2124b45) (br 89 (k 3 5 0x4c9368caf4a1) (k 6 15 0x29c9594e90a84992369391a8c8ad1791d64280c1d1946dc2099c1d374ad1b70a3293a4b215444dce51229532bd)))))) (k 6 12 0x5392138519234f218451666485f6e13883d27d014caf4db139555015e95ad110e7f93626cb35289b56b242657a1fcad6894e1f668cb50e32642b9))
(br 144 (k 6 15 0x2e4db2fc790611e58a3149b5081c5c261224795e973070e12c493628795ea3c928a7509564a96b2728e93e32d149549450d557a6d850a4abd20470936b15992744c3fa6d920fe4fb25722e57ea3) (k 7 14 0x2c4b92fc2b5063e90e47912bd3245f96b3fc895e92a649fc26270ce5515e9661c499678995f88f628fb29c929252565abd36ccf1399292ad11399294ebf17a809b626b391959e689113fd935d26a4a94b515188da8d2541c6297e5e94a4c870af4db2cc59b3cc92fd4739a29e42257a4092a6797e648990e259a3d5118b331395e9666d91b44d926797ea306497ea39cd14f28b))))))))))
(br 98
(br 146
(br 108
(k 7 15 0x2b4b7889022649d2b58231c4cadcbd34e267d2aa28992baab25da7a2375590a26144c92adb64a898c74bb2b4f29b093cc53d345115698227cad26d7a27c9926d6e5db5c8ea220fa36a3ac11826126e59cc481444a1ab25e806aa525790c3816e53144488da47a305313c992a5)
(br 96
(br 156 (k 6 13 0x13f27a8e8ad1e9c53718e9d2cd210569c47a9b966908543e9ae57e95912262b5ae4ccc757937529e4569665794b55) (br 144 (k 5 11 0x3fd5944c2353d5794f7f89d4f5732b08ba4c9525d624c8995b9724eb5c5655e2346d27572bb) (br 186 (k 6 12 0x2e58d3fcaf09dab86e294af274dac6894a353db48cf3fe66d72ba9e93b71222be89a4e93d296a7c4d1a4f4f22758d8ccac529565c90a4a8c8e3da52cd1b5527653d7b898bca962ead) (br 174 (k 6 13 0x19129431eda27abcff13f4ce320b94687a8c8c4471ce268bb5c44ef62bc8bb5cffc8a9f5514a579fe5caec5cb1ea693b4fd432d38d2d94d2cc6e36d134a52f6392f52e671d) (br 198 (k 6 12 0x469068e977916e4adaf2b8adab0e943d23a88ae29aa9ab2df44ca9e44f224ad5519176568d71af133fc2d98e99c74a5c8889cacff5c45b972d715e528b61b98e99c74e665e9e29a952c6cb69) (br 204 (k 6 11 0x155a5ac29a86f571194ee7cde9194eccc8eb1c0b6ad11b2d9f51d29a56ccc1e95a2531f7a296899b64a8db2b46f332265696cc74289b9ff7b09ecfd3b8ee44579cf4b69) (br 210 (k 6 11 0x8e9766b91d52d1bbdb7a27e97a7b1d217224742d1665b8f4850dce76914b46ef62bf222bd7112b55274e66d08ebd9fe5c84bb5cb9274b3554e7570af8e95ac7) (k 8 15 0x2b45f6aa56a6663a9a0dd4d31e3bbd16dc79552b66e5559d466f22369a6d02531efa6451a2fd138ca744fe3a56a7a52cff2ec56b3a4ae7aa6d5cab894aab3a9ea3a2b49522c4b3315ac7de8ad13d44e5644dfe44cf7332266b9135696c56b1d0a2e429f2b5796e9323ca52ad7112a5c94b552ec2bcff0f526559164ed4aad36da4534da5f4be98e12b228d4653a2b44ac7b3fe662b4b663a14558d723c953e8ad3494a5c9b6d3b1))))))))
(br 144 (k 7 15 0x4f4f29b10a83a2c9d35c3093ab91365fc6cc8ad28c96b564ac97369694a5a669e9e4a6c66562e4aca7679465ae20f735a493a0f195d8b2a669e9e67205a5f8fa8c9b45b90aac8fa811122890a49102ae9545929a5e98442a3688ae6aaaf2b27f99288af29e8c94e8712e4b13690723c9922e9acf4f2d317226cafaa8d3b893a3c8790f5559c976c7) (br 78 (k 6 13 0x8d2b45cd8456992515c48e95a64b44294733c8792e6c28c91928992c085da64c988852abd4f31cc968d140fa529c4f244b020f37d688793474a264a534502204d1c8879685812fa68a05911499339) (k 7 15 0x989a2b311659ac4b92ac6348f2349e5ecd15c54f95aaa0e2794463a257194fabc2c55e2e933a793e9723ac70dbbda9e4fa2298aec44ca526c4995a52936af0fe99a2c57a5c5897a52b4c5295e4daecf20f2af14ac7185691eaaa648579164b9e43d5549eaecdb39)))))
(br 142
(br 108
(br 139
(k 5 8 0xadaccbd2b441e7a17e5ea520f1325e89b845f93ed7)
(br 153 (k 5 10 0x3e9c33d59c9ca5f4f2229ccc49c9b63cd6d2b0b5cf52b3593d9c8f28318e97a7313) (br 104 (k 6 9 0x1491c6966b2b28da0e7913d41cbe13aa51e49ba48e32f16e26d56db1515754597a368384dd3e7313) (br 167 (k 6 10 0x4c90a56cbc97a26c132250ad264a633922695a4e98c4435cbb3887d1045f1c6daada27070994eb7a42921575454e499186fe26939576db43) (br 174 (k 4 7 0x5b497d554907d5b65e9ca9b312b6b6a9343) (br 181 (br 62 (k 3 5 0x7120d5b44c529668b) (br 55 (k 3 5 0x4fc97a5683a2699) (k 7 15 0x38455a0e3a97aa520e88b5c4bd674854b44dc25f8bd27c737f88552dae274b352a6452859b849f2fcff35ca54c8dc6b97e2fd7713b4b106ade34c74c9145292f1ad2116f132fd32530794bd134853261))) (k 4 7 0x71524831072156c5e957130d74e97663916bf)))))))
(br 96 (br 153 (k 6 11 0x2e513295390959eaaaad9720beb956e8636d3b8c8ab36cb7899ec275a32e55bb0955a683855f5fb5a7ea1cac909855552f89a86ff) (k 7 15 0x3791341d2968d44fb45d1b26b5d2263cce44c8a6d3c993ed9559535c694f2647a3eca6a674a2338f536ba4649da7e95d3c95a728da76fb2dda42cccf709ae509075798d2149d3e8a7cad070a1a7a56a3c4d16384d719eb93fd324bd472e51350eba53d274a53b4e5072a34325ea1d54b6b462f9073d7d879285558bc84a79a28b96d17e70d6cb9a193da494f5b4d33449945e26294bf2bdf65354344632c7)) (br 78 (br 144 (k 5 10 0x4f5132265c8b9b088bb6a344ca9e9ea0e4591b1ecb7264c71e5f7910fb4cc61579a663a84c9) (k 7 15 0xa89b6bb2225747d57b3e7f26a9792f44c88cf535466a24f535d892f4474acc91b46511c6935c0b1ca185dae3516958d6065e4656188ccc3c9425e87f699761c2689f67969468995912858e56d1350e6739161389a25085cdad958885bbed11285331847d3455e2fcdb254b95d8832e5493ed134658f45)) (br 144 (k 7 15 0x978926725e889545ba5f5122e7dc6c7904aaaaba0c2409c25cd544cc7d69512409442dd1b95b067fa84279728d4288d1f461224384b915d0b551331f50a51248812aa892228391e5ba84aa25ea3c1d1b3cabca28831fe9515eb94284ae8cb930aec409922657253c3ed75171769946cf2d3) (k 7 15 0x384a10aac6d4d41d1156df6998faaf22c41d5e9711b3894288b4c6d96736ce1adaec16d665154a5ed33514855d889a15490713ecf27f169514f23092533578a116e5685e2dc8f228a52d931385667905b96c2f1143d214f249099b191e598a1429858f39)))))
(br 154
(br 125 (k 5 10 0x256af5547b2945798eb72b47086babcbb90a5e94c1c2a60e3d96f1909d5c94a6c9af11) (br 167 (k 6 9 0x4ac9cab54d0aace52f9996b4e4fac1256a1a7a55d4545898d34cf378fb1114344d3760845aaccf2ab4d88c844dcb92aae190a6227237c8457cce2707) (br 153 (k 6 13 0x4ad451b223c7b608af3656e36457b04b7b59473265e4be731350c2dc972be26abc1c5557989ac29ea87214fc1944f1ee0e3048faba86515135ba2319) (br 188 (k 5 7 0x23693b0464d146090ab0c84368fe6c9134be8a9089d2d290b04ad366ba8b) (br 174 (br 55 (k 3 4 0x11325260c1d19) (k 7 15 0x851e4ad4e470a745c88246f224f5574846d31e324f4c7b0b04242851fc6d2b55e4e9a6137b48b690c4d27609b28b0af31d0a3c96e56a722b4ab1ae8b294a1609b2370fa56a72322a1a0e2ca32b09f5826c91483a869796e49ca6c4d4360aa2a2a726c94c6c98234c9d1818cac28da4ec14e4fa61)) (k 5 8 0xa687d3a957132426ccc446556a51218ca26e120e9fa32d7))))))
(br 166
(br 162 (br 144 (k 3 4 0x2dafb52c7da2f19) (br 108 (k 2 2 0x46d17) (br 78 (k 4 5 0x445334bc709a21499339) (br 156 (k 4 7 0x694b3952a7df4c9152508c244efa64e156d) (br 136 (k 4 7 0x4dcfb53d1746c8bc9d33) (br 140 (k 5 15 0x19934d263a97ad13ed5f1b31cdb2eca926412b58b44fb57976b7) (k 3 4 0xb71531b2525dc1d17))))))) (k 7 11 0x1313845d54f88b044cca7dae264c62226e2e3051134531386ab390b5ce551898c18cda495a5e94936939c2d924e9d9a5466261af4f4ed2724e8ba9f13ca9fe51cb750d3941dc214789c1d432de6222283becb9ad34f45edb21))
(br 170 (k 7 15 0x176bd1f4af1a62e55e484db44eba3457d3e8af34cbb5ea1498a22326429c9b43ec69d756d90a365b622d9262253132fd7a22c7d53c88bed79b6aa414f8995e7f9731197899c4e622a29c9a27dc46561c298d765228b114a55d1529b967393062e304caa22d48af4de8a5ca627fe944452945da989a8a2dd737b272e1544a7ac7439082a4d3306264aab707446333d) (br 174 (k 7 13 0x989598d913839658bce4899f66c51b98a9329226a7a86265072de6e7d8d7a59932113148636b0a8683c6489a8ab09494dd453843c94245c5b4cf2266cdb5ee6eb4c4e7244c89ce54b98830627294c60e28f57226b6a6e5ad47c896b51d42b4ce494a8f0728f43909072aebaad65dac6c150e333d) (br 178 (k 7 13 0x1114e44656188a429ca741a3194ee344852983a864a53145e364c672bd2429c96e88911be9936d1339c8939274c5324291f393062e839072668ba8f392da5cb04306ae2ee0f9120e5ca7369909455bd331139c9b27fcacbeb0f314845116d90a6391888a3b3290b04a2c46333d) (br 182 (k 7 11 0x41d21050dc5534ee4293d3c242a3b5e2294a5e93bec6093a4e53188b4498a224e852ad6ad41d119ca431722e344fb8d88bce52934b218392f46d2113a90d3c6f0a13266ebec5c8d88d32642fb34622485113456f45) (br 158 (br 144 (k 6 11 0x13b45d2951d611266dad694a8eb4ce412ae12e583432d6ab8d7a9a5228a98a654fa3c1ca3ad67fa527da66b70fba289945d72234fb11) (k 8 15 0xa2cbc5454955d4f4ce5e151becbed64c54b5ae8e1b6a7cbea739139305a3290a93649d0e12c531328d7292bb3c931c888550a66724c49d0a593a63395684ea266b87970ce4b960c5c273132e66294c1c365ae56a72322bb51cad0a18995f39978adc4d8b53c9b35cb98b9952bc46a947d1b3592e4ff9594b53d5b32289ab73934aada86d998c442760ea1931889514457550d52b48fb345335ad4324f751ae5dd458319)) (br 94 (k 5 9 0x64b42c09631322e8dcc47da2ebcca47db3abcc84688a934cbb8396f19) (k 7 15 0x6c59d46446d524b8d7579b3110e2688b1c4e62ceb53392c28da4e46c8b2bcd39b9114ad1346d1798a92ce8bb8c85d25e8594917464d1674da464f2232fb45d4f90a3497a4ebe888c4c952fe32284d144495a66a3df464e348b993619c88ba9f3752d195e6429d)))))))))))
(br 94
(br 142
(br 82
(k 7 13 0x8d8c7a2a443254f689224bcb746ea2192d1186ba9d1a25f98e5d9a6344d3838d18d8d331e5f2d24a9e92d2bd3d688c998ce428d3d186622b52249489add275a60224e650a43d68b64a11a2494d14f4e20c4734e49d5b84aadcbb31da627b4341e32c1)
(br 127
(k 6 11 0x24aa32b42dd2a5393a5095ac1099979825b939605614c4c192b4c2dd824e54f4fd475db5c5693a5955525582d11753054daa9313a8a1cc53d42a8ad9)
(br 100
(k 7 10 0x80b652127430491284ab551192e5462aad93055a4653a8508dd45223c88dd453a34e4210e48d947353d829515158572286aa4e49d68a33450bf809226895d46582b483e87db4c04c132b316c8d92249d9c89d5e4913668b25)
(br 91
(k 7 15 0xa332c05612e4809733d2b42b4f251e1434546a58654667a2e501908af9943d4662765097c0480a24a12e642544c1898d126cb32846ca15461a72111b6c9ae69c4ca34b4cb55142285554b5a25ca324644a2e519428b0b44ab4528a94a72a1a5693a0e9fa7a5165e364c7518a2d7d2f89c940a7aaa32e1609a6305a295098c9455515b2bf)
(br 163
(br 37 (k 6 12 0x12144ca3272839827d8fbd2a368512183ac260a869c8ca8dd9490a264ccd151d541c2c12b66614d55284bb488c141d1bb494346d552eea23050746e429514f83a7345) (br 19 (k 6 13 0x2b51b2324f4b940460a85694b6ea25b754676a3453d15b794674a304518f29d244d9c29d428d13608a33065a284892e64244ca36c8cb550e251932b0a9a9ca3745) (br 10 (k 6 11 0x4da85694b4b918580a629e9728c9011f4b94674a8514d96961b48d734cd1baa5428c68a565a34e421a670a55131c23da8d8244c809a2a36cd54c4aea42ac24669a8da7345) (br 55 (br 162 (k 3 6 0xd1699b30746d39) (k 7 15 0x8994697883982e150cd3466d63848d34d19d9896dd5b5233a59d86b44c7931879244d9c29d498a7a8c919d293dbaa1490a2635860b855150d1926d475514e5799e2bc9d6b839aa270a8da25e491345a695)) (k 7 15 0x5149500c512727512a34eaaa29452886c5549551706364d331ed625545288304c770939af8e2a19a68cdacb5a33833a8fc8d8d956a7ca2943464d3b591b9d95c5d8ce4298e8d8c72ecd9568af34cc72eca12744aa9d8263)))))
(br 55 (br 199 (br 217 (k 5 9 0x4ad7b41c69c6cbb2565d93683af6255138d9ec89a3693a5699e6c3ee4a8392b4fe364b) (br 205 (k 5 12 0xc15bd1b494a88a11d4852549ee1545708c7399132f12fa1adeb1c9c69a86ada3707) (k 7 15 0x28c3e9128546c35a26519948cd1451a2725051b067a29a542b51b41cc1708febd8c146cd7a887308cd135e862bcb32eda68cdac519192b48942a36a28ca35c9b9293d14d2a50c639ae25582e113e6391659976d3466d61b1a68c87335d133d8cc44eb649d138d9f6958b0b05251a71b41ed64b))) (k 8 15 0x26e4a8dc9ca5a8707286639a72f11e255822bc8927d0a631ae899362ec9bb28852544ac974ecd8d92ecd331e5e7b2aa25e60d5495595451c6a235e8617659b64d7236c715a429554ab05c28c86c91eb3244c710a4cabc8da7da76b20e255825189bcd91b4ad9b2594f4fc50cbcf618e609ae9cd446bd0c4bd3946d456c9ae6389560b845998e9f90746d5e4fb4c83c66d7b323692907bb895d388f214c655485255b33d93959d07cd8d127ec12b52524b3946c69c1ed7a1)) (br 37 (br 199 (k 6 10 0xa341d1b125ad9258da567d9ecc8912b2ace83e6c3652d31d61568af58582305453664a4fe362be0f6b) (k 8 15 0x11b41c4aa4ac1176a30c1689a6ab13992aaaa2dc42253946ebebf94b46ede52d4383acf9b182a1a7283a365189cd7c1cebea346d6f59d07cdefca194360a364cd4650e0f770c1596b68d9f655c5c3f8ce545195793f28c70abd825d93e2bd392b4c144dae5f87f0caaad0ca2a3451b85b2544e16393946cc169dac4f54592a7283a360af1fda2a327cbb35cbf2a2a191a70b649ca3660b4c8db1ed7b3107ad9278d9f6364fb558fb46f6646ca341eee2732759f361c30746d394946889f23dae5fd0c9cd4460b4c92c66d7a1)) (k 7 12 0x2568d9a45d9448d95c4ae3649d2b52d4f929394f53f83919235838320e6086c89a5613c31e5e93a1c5f25eb3a4ecf2fc379b0d9478af2750a274a129d82632a22a9a68c91a0d8a728c7e25485288d331cae46ca341d3f6b))))))))
(br 146
(br 96
(br 127 (k 4 8 0x1591a6dac84d144c898b28c9a35d5ccad) (br 137 (k 4 7 0x29c5195a5592ca53244ad7f4e51e57a5eb7) (br 107 (k 5 11 0x93c850745c2956d5867aa58999084b58d742955e6b1664794e5bb64ad) (br 87 (k 3 5 0x2949095a8dc9d4f) (br 147 (k 6 15 0x12b590b12acd1254b3aca445f0bb53eb248859d66724b2421395a8d896692029ca56731465995a559f44e95a3eb24b713d8ca36a5) (k 1 1 0x119))))))
(br 108 (k 6 10 0xc927e699bc50d366989b5bcc4beab2649598d9362747990c9c98a76345318d95f34e2ea5286939a64c89d5b85bcfd338394317659c9c4fb4e2ed70ab2756e1ecab4ae4e4d95f49e3626d162ada713) (br 144 (k 7 12 0x3fc30a02a30b927cbf7da869d1368d8a0cdd2f44d6e2e4b726e862be321229d2be4ec714657b3c4adfe2648f41c95a82b757b5cacad67f9925bac2588c4d745c932589b449119aeaea79071489325ca76ca2637d5acff13ab7177071123292a4c93a8fbc94f55d07264b78084c92a7927461132b12e67ad3) (br 150 (k 6 13 0xc92fccf28258b1c9d2ec68a62d313a2bdae6899e35d454c5a70727ac485d94663a149d1e562c08b128d5d68864cee022a6b2a66aed65832fd231915ba2a4e98a76cb93b49d31b293b4c6df1b) (br 156 (k 7 14 0x16955d452c46899ea331c58946638a364aec2dcf2af071b2912a08a2949a2808f438962688b1344ff324a54292463976224b1405294f5a6611015797e678792c58e5d9b4679625f9ae64844eca58a531b6394b2ca94c4cb1698b15da44504c98b8d78991750e369d) (br 78 (k 7 13 0x89c64b90cab11ae64b443092301173610798cac2649223256153da246ee235d2b5c51ba0d1434572ac868ec68a12a68d14693c8689ad71112809726886a3ad7523a5282b888cc0561aee645c92a329a2162d72ed01aee04649715ce82406bb75) (br 60 (k 3 6 0x48b44bb28c5db1cc9) (k 7 15 0x161344b10ff589292c4a368da41c5192e495344ea2265f9726892a75d08ff2685d12ab73fe5246562910d1255221fe913465212a91bc8f4688754a4b14899251976490916499e33d5e5d98e611629891321d2f2c4bf4894624555639766d))))))))
(br 162 (k 7 13 0x2868c8855d5a298c6c98aaa679a307058ab2d145e32bc8651f483cdd5b98d3441d4f5c9a32f1211a3135856e485274cd2b4a489a6e5d547179c8af274bb1294c921216ba8ba9e9cb4ce122e485318cb3c94a6698b660e2725dc5c5ad2b1d53755672a7c4e5f3d) (br 166 (k 7 15 0x42aaab2ce5510cab04b74a8954c47d428ff38531aa8ff5b4e14c6cb2122707155beab2b5c5c28f6555642a8c641f4658c8851465897f19c2965bc8b152c4850b659891b24f31569192b4aa4860228642cc4ad404ea45d2122ed1406ea2b29097f1945d1baa86992157cec90b5d273fd2b2d) (br 170 (k 7 13 0x2a4c1022e0256cbdb2ae870ca5825855138531182ad28673132728b95d98a5307226ca95ea79fe182954e5c2989732113b56583190fb97982838a1cec9dab3318d8bac1d1b1fec19091b1fe5fd0e332d) (br 174 (k 6 11 0x1214e490d1cff4b51b2368ba028ca421319cc4d0720f19173759ea14384d92748ccb60e1c33d60995564e14c5694b67225b1927317a19318dd94509a298939938c14c6321a298c6c8dc665aa5) (k 8 15 0x305072dc5b9ff214649798256a372d27235298ce626838c1183518c89cc5c98c6c21470b06868dc665b8527a27a98a72b0a14d9c29d41b541a8a86b491322f274ae724e662838c141e321829ca63171825fa0f192325654198c6e5aa5117689174866280811f015e53197b64c11ae98ce45b8e160a732124298abe97a5a9da53072fa3a93b35ed69896b42875214ba4c52d2633952c5e7b751fe96a362a4c14e456c5d071f6989318d93146e0f2d0a3c6e5b19528b5946be9fe5bc8519232464b98dcb52b6d2eab49274c67216d4c56e7fd5d39909314a60e08583c8575274a933a6ba624c4d1bece62614a70b0460c86322bf174ed2928e8ba769b982afab7190c11f7894ccbf8cd0c4c62f390e156941988fb8cc6e5b65)))))))
(br 142
(br 82
(br 100 (br 139 (k 5 10 0xde4d8b2638d959972a314228d665152d5ca14aaa32c11312850a3ca026c982ad) (k 7 15 0x274d94e4c160461182711b24e982a2c0445d44d127e52cbe15adb2554b44d3e5f93115b011c45d94e4eb04d11fcec2ec9b9f91b4f97e4e480c94fb344539f668cec7f8307da572f24e9c9fc51bfc9f3d8c14950746db60fe53d5124d36699f72f46ca7c9d2bc18274c1c89635a55152f4e398ad44a732f25e83d3c9f2fe76203251827d23651a2cfb16656b46be87)) (br 92 (k 6 11 0x4662250b4ca331cdb16e5a546428c735d2e36d7669cb4344d396984186a268a022352d546229d17ba1a0e2acbf17e49b1d1a4b519284e21565396c6d31da62647b2ad6ec1) (br 104 (k 7 14 0x9728db29c922ad055895aa8f59118e2918f2d0c72791e7fa85a61ccc717439226d38c863a1c40cec519a66bc5c52c6221c9da7aeeab468d2d4480901b2aeac2cb4a1a4b1938b0422ea34f53a28b2f2b507a8a7214691968beaaa50b4ca326db2b3182364a32bd45143391a64dcb451b055644ca325532b7) (k 8 15 0x494a109b8087f49c9b2351226542bb13650927284d326d66c7101928335ad3234d56b707905722468468f325388790f2a89c4b29683a875352353daa88d2769241c9f93aaec94469f42e8fa410db2c934a1a4a718c88f2fcbd91751ad299b5cd926a5b8fac78088d49c712dcbd82dc952fb492548b4c438eadb4a93d5555d46455932228d34650e38ed418ed38b9074e5564cdf542c11165089eb39466d87f4d49b2358e6b9662ad6e2baa1157350a1525b24cea280a346b9c582ad))))
(br 74
(br 78 (k 7 15 0x22cbf29cd329a3ea4ab71465994229cbf36cbb318e228ccf8c864902a724ca12cda618c5d5bb04af0d721c9160ab42dc7f7d8c18b8c13ea4ab919ea897269a425f4a8afb615251960b842848f579a61c451154a149c51c64d360992d1) (k 7 14 0x324851a28bae4912ec526ca439223fcb928c91a19750910daa2854b64e0da42a5a4594e1b5ae6a0e293d45990db7524569a782ccb5554d5752e8d1169544a22eafa3c9932714648d0d352a8bad3d2d25a4908b23c936b9765b0925d28d1a10a369443885240a662aa35c2c1))
(br 70
(br 86 (k 8 15 0x4a53d1c25854d5a5293a829916689d67b7527a5a501d297bba929ae93dc8975a7c94baa9e5d54f9ea0335332c08d1304e1ba931446ba18268dd4ea9ab64584d1608753666a27ba55d55d27b912bb4f929e44f5294066616eba6386f1928b45ca76ca144cc8b3ecad97e4ccd16cd5455583752a8e13293331c70a02d942935344f351149404ea2e4c940531429a22a8d13ccb45c860a5a6895470a14a7a6668b4a5ed11ae90ad9aaa4a91) (k 7 11 0x182a11944cae45cb44d90d92b296ae70a3667a30632850991a7111f71b2dd7228cab31da2444852dd92345b3450bf2dd92121185434f5753360838c1d114ccb7305733516e14e4cc44915c8b3324b92ada25645ca234b4fc28da25d5595cd758215653b4702202288e248ae453d666497255b468b25))
(br 66
(br 86
(k 7 12 0x14692ce41f6024e64a9d13e4046ba732526b316483e93693b25661fe872ad7631cd73256ed90c735ccf3265a4eae456c3db1c91364998da6c92271a186f1f48b36496a72b48da6c9c42bcff9292b1ecff378fa559a84ec95014ac288f250cf64ec115e5d96e6c8514b582e1)
(br 108 (k 4 5 0x31c6387d609930118e6498325) (br 112 (k 2 3 0xb933cc1) (br 96 (k 5 10 0xa70fa5ca02969928c96c5d52d5c8fa25142348a143b1c2867b21) (br 92 (br 146 (k 4 6 0x5c5611922123232ae2be98471) (br 158 (k 3 6 0x184296451928521) (br 140 (k 2 2 0x28d13) (k 6 15 0xc23899571445a53241749932c04308faa128bcd22290ea44d0fb9114390ae280e140e47190b2a9aaea0faa1a2aa361)))) (k 1 1 0xbb))))))
(br 62
(k 8 14 0x9cb32aeb6431cb75c8f32d3840ab815a4a7d74e16cd54c10695c250b06aa5565a75088afcc72629387922e22c96c95e5c84f57d1e64e3a992550da7160c942852d25ab08e3014f5829c8f3351215ca329e84cae53d464ca172569c25851960d748cab32d2765f52d6099270c845858270ce66a31c88932b0ae468b64c9a285e62240afcc7302ae8559546334c712897d1493f4f632c10b095535608e24d8ca3cab456a8a2fd2f5bb24d299260ae64a9d)
(br 58 (k 7 15 0x1c4a1438d26b936599a226c9963b64e12e43c942999654d451916792d29af343c857b926aa1938a11e4c6284e2555351546d5d5c2c1071608c135dc22a8f32d18e5d891404e15d469c6428c7130a8483a232120e88cb5722e4795694909fd752d5c9254f4b3190e269a329aa8582125639e43cdd54518ea1464c1688689565f9e468a85b29d) (br 78 (br 146 (br 92 (k 7 15 0x575a15c4d14645b8924fa9e114a72fa8cb457158501aeec43588733c9f2dc99328a28c992911593298456469595b93285228979585928ce6444d3d8c85228822a8c7b2dc3564e34a2871be844b4592194c3752ea148a2c1) (k 7 14 0x14669accc7139195455d97e5bb246395e3ed791145517cff35d395d592ad048d0cb335d7e2dda615a8726d8e6894335c8124592d9035389a208aad134d10e53534c7115a38954a21c57d148d1164718c992c1)) (br 154 (k 7 13 0x5bb253d0a794e8735c8b64ab45253d4646a29c691c6da11653a1cd7384715684a4056b57519184452ab0445aba9997d324a10d54ed90cf5f4a19ae59cb51953ae457ccf4ed7221cd72a2cc8caba95196ae55a559c2fb) (br 50 (br 186 (k 5 7 0x20e88af2d14653d0994657240519649b22ada345) (k 7 15 0x242445591c4e1486f2b93645396655896c4572366f2d11221c5b2689c25cd253d4641332f46d115c901464b7649016c863ae4498f6b32ada3450d9a49c2908a72ccab6892d485729e8e12e459956d1132a6943791733da2e549c8ace4581aea421a2711726ca654d1a29ece68b85)) (k 5 8 0x31c2ac93598af63b4453ce150ae4508e268b64689728896ec9)))) (k 8 15 0x31cbb24e8996e7f8c931d3670b6464488a0fa56f4289b4556c97270a44638be5b9ae13648946c75c97670cb41fc9b17eb7385b2154e196d54489c2c113310e55a2c9da9db20a35db64cf709695c8439fed94b4af3c84522ca75ada54b4b684580d7440666ae95583351312cc88b1cd10b75da6c689a51327e45a36b49496955d5a4f228a4468b5db228c8926288b65925c8911b43690245051938f2489546ba86710de3c8e222cd58325))))))))
(br 146
(br 78
(br 86 (k 7 14 0x44c968d2a31923254f4d92232626325aed90d9c58af26dae5985553cd73fe8648b4431cd135cbb32852288c76487d29c6bb465a44eeab92228d8b9081164fa349225c8ab111731b1af13939133fce2272c5c4c83b5cff2e66ac1) (br 108 (k 5 11 0x4e52b405111828096e63d0460962a09064893e80df4638fe2ad6e3d1e463912c9) (k 7 15 0x27a97946b32ac29c7d0a5a6264ab5b9913886ba57752b739a08d32dcff968bb1c501468bf5959960417f656bd74738cb04be8651c51a35cc71ce324044dce5a2b10a36b9a25147f69896aec754058e5943153c736088cb048c984d14449faeae4589762fcb95b4d12866bcb45fe641fd72689138d518a35e4d73ed11ba8a344430974519aed1246ba9ca0e222aeae53929cf614e9c995011f582c9)))
(br 74
(br 144 (k 0 0 0x0) (br 162 (k 1 1 0xd9) (br 108 (k 5 8 0x599633d1f41fd356b936a7969183111371b9387f26e26ad) (k 7 15 0x2cccf2fcb12ecd31464890ac916d634daba98d46a7a25c6b46e5a1ac5525d733ff2246c2c4b32ab4accaea96c9c5c8ab351c457a355a2028d1f45dcf4469a6a1cb41671144e4e25ea5a7a46c46869aab69e1d4914043eb24e6c1))))
(br 70
(br 144 (k 0 0 0x0) (k 8 15 0x2c4912acb731c519164b98e232b14050a48b24225925f99e26d8e48976ad2bc2ecb75898e8089127d5a44ae43797e57843b235f6e57123680cec58a7a80c5c2c501438bb406768be9c6235d2b404bb244c931e9e404c939888a2ed72bcb910188a37270811151e3eaaa23d17346f7130eaff1724cd014f64e35cbd9f43ea3e267fe9c6b95e27b275c9fe470b14053d8896d4d60e556274f56932c116e48a9e638a31ec58a158d40592344b14057345))
(br 86 (k 8 14 0x9887f2dd4a4d4bfa78529e53f1625f9b71b05fc057f4acf3119391717e58a7a45c45ae49d5f2c49b3445588a38ade26d9226338d744cff4c56d518b6cc51b53d112369fc9c88a4e3fa948b91688b5c5bc4db2c92e4445176397e50cb72bdae679222e5311726ba62a31ae7924480a7aaf688792624c4d73c9fea364cb4554a562e265c9fe2269c9644f1b5ae5997d63cb9204c9294589491557e25db697c445f9626dc6c4e5aec5c4e4e44cff1264bae4498872e52e45923271562bcb94b94e48dec899727f89722e4e48db4bcaaa3fc3ecd51e459235f3191311c591f57946cb92cc6d97e7d9626ca721aea5244b98b97b5d53953e27273887d24438a94b91ad4f5ae528637f92f93c4452972a5c6e86c1) (br 92 (k 6 12 0x5748ccf46881e8fac936cd12ad0a3452e0da2c9668541c7b2dda62dc325a68563cb4466ba4658d5767a31c7134cb796875404fac1) (br 100 (k 6 9 0x1a33936441ca3388f636c8caccb142841c8516a243d3c87134d832d10a4b8851fdb212e49b4cbf31d827d) (br 108 (k 6 11 0xf4baa821ea8a653442dd3d4e4ca809b4329745bc9350d17368652ed748904992e45b04b131da63f9132cc990e56e7d) (br 96 (br 62 (k 5 9 0x46cb25b1246d31c969c46ba56cc9a71926e55932b7) (br 150 (k 4 8 0x404e245d3b1b72239c649ea969796263b4cb7) (k 6 15 0x2c4d1404751651ce322de022e2a0b5d2b404c790ed1ba92b388b71c7625056934732c6a733d18f1c5379ea72c69340cad34d4b73689a1ce335d))) (k 4 9 0x4645191e598d32cd5e5596e63cb42de5a91)))))))))
(br 131 (k 5 8 0xbb3249ea9e99b5d31146609522ed37174a468a631b) (br 139 (k 5 11 0x5b470d544bd4d9d8d770cdd49276938c119455274cf2a5c249e7288cf42a5925c9c331) (br 148 (k 2 3 0xd152555) (br 147 (k 4 5 0x1434dc9797efb4c4a091628cdb68a5f11) (k 6 15 0x1222994e9998eb92c49b294d1324a1aa6a38d19b99f4dd3d2469e99b5c4cd4f4dd72aaa7aff05ba15552957250da331146679a20dba1aaad150676344e1506631b)))))))))))))
  · exact (br 96
(br 98
(br 86
(br 90
(k 6 11 0x45b2c23d022e91b133fc559968d966639a41ac6f288ba34a520de288d23c98cb32528b468934099eaf)
(br 99
(k 7 13 0x27a8fa4aa7dfd230fb4dd1a6784e90aa110a3e8a28d43c740a3910f54155417516a09a2a143829a1d9e21cd224628ab2948e27d1a51b1311616cb30e28b3ed1a3ecde11637a34a94099eaf0459a31349c50c750e0f6972be7622e2ea5)
(br 153 (br 80 (k 4 8 0x1642355e4b9765598c3d94a55a2ca9) (k 7 15 0x257595752924a419969bd85855e44b88b2054a4bccf16c491279e9f689a93870046d9666922643a0d1a19e6ba5ccb46cbb11a54abc8f2886599f1335cff4dccb9115e22e26234fb7f8b5a36b0a34b0cf4fb33e3a2ad3b45d4b552266b95e479161a29723c8b45d4b41)) (br 171 (br 36 (k 4 5 0xfa68c4c4b9165db5c4b976ff) (br 45 (k 4 8 0xa52966dc8d1b0cb4e64aa0a9e68c4d17) (br 18 (k 4 8 0x14d1fc7d1425d2041f52e2d22e8d0fea5) (br 9 (k 4 7 0x14ad115e52bec204ab899ae52a2d17) (k 6 15 0x469f4a52a4811fe52bec2ae26579ae52a2c9c8bad108b1f5254ed2b3eca59395e494fb7f8af3ee3617e55c9d1b2be26370a593c5c2bdf6528a568a2e01))))) (k 6 13 0x8d9771d35c68c4c4992e528fb328f21a5421f51a65852aec9333cab22652afc8f14b1b32ef644cff0d28d28541d89fc8989fa96d72bc92bfc0b4a52ad1668c4cff8d)))))
(br 107
(br 87 (k 6 11 0x4853b276aba42a5c8c1d8c73322caba42277575acb77dcac99cbc1d89e319575ad634ce56295171313f4ac8ba2847942b790a6727) (br 91 (k 5 9 0x1555d0929fc931ce4e0a2709fc73999769d176a5) (k 7 15 0x22c208aa1052643a5c4691722d0e50aec4688d21d42bf17622d174cc8f2ed0e25c8f21d9e348fb45d26a91579d86b1bc7720cb6998419763f3f94b2edc223a954be2e2ed0e21d174587fa4eb79533b3851e498ab9f6bb49d7ea5)))
(br 93
(k 8 14 0x8d25cab2a44957e514de8fa429d27a2686f2fd1a55d3a24a8c9f68d15d8ba967dcf4a0a329da2854d169e27a5d134b8a34a28a945e669d93a944b9214e9561f63790f5925f171f6a7afd4b1d045a7f279ea568d8468d2289025bd7d29534ab7d84097e33a354d92abc265662355e2349955845a344c916469033d52890c9d1734abecac99c7cadc653ae126629690ccd1f49d3f7d84c92a9d234fb8c84a8e28d2b25fa764aff)
(br 142
(br 65
(k 6 14 0x439265b8f223c9331d0224d0a14c6f3ec8b46abcbf1a2a4a6412a8d33d5e236c743a849d1161fc874ed5e6d97e2656ea50db4452f9393345a7e3ed274fd5eab)
(br 37
(br 141 (k 4 6 0x4cccb16a5094b135242dc935794afb) (k 7 15 0x11aab294a1254e121c7333ccb0874aacc8f8439b6ab33e668b376384736756e2c32b5251fc988b2cefe888adccd4597c9c4ed17528a25a865ab689a1c692954259b1c93840a23275ae564cd3b48d277d9feaf))
(br 51
(br 87 (k 4 6 0x4cc99a232b273133fc95966fb) (br 80 (k 4 7 0x1565f98e872e6694fcff) (br 89 (k 4 6 0x9745cbea5e88c9cc70f2aa98e87) (br 90 (k 4 9 0xff0c23c9022e93a7d226e11264c9a549) (k 5 15 0x93254899c243916ab04291e4b9f57b21d395592adb33ccb27e4aafcc70a29d)))))
(br 23 (k 6 9 0x254bf18eb30fb4990eaf2ac5a90e9d0f2a50bf439567f95ea10b54cd2e9f9334be4e226975758e17f614cc5b444c7578b5284c74ce363d) (br 16 (k 6 10 0x254bf264b32ac512367915e638fe268874ea845351baaad49ea42254a5208a2688d15a8f231cb550a923d) (br 9 (k 6 15 0xa410c4f3fc731a4af214ba0e93aa10692bd424e956511565094a7905d0751370ad40ec512b75945e660d6a52ccaf0ee39a858e22e89a1cff386420e634c4c34942af3fd6a3d) (k 8 15 0x57a549915ea52fcab1024a9564cd4a792745590a3ed2a4c93a5117e4b99e558cf2ad5e908772158e3f88da1c734ea840fa4ecdc9ba3e5f23e951fecbb0a2619e3b9f65d076aa2be92b523646c68cbc3ece47d91b9b997615256a2e647abc5516c4dd1332ee68b5751b27a89a5e6622c89a2e7fa5d3f0ffb0a5f27908871ac5794a4e9425519689a5c97a925251fb0d745253f9b9f71b2c2359134b8fb8df4c17ca19b949269961f627b7638f403a4ead4a5b08952ac99288578e6c74cd212d5422d4a144da21562914463a6690a841a4fab5aa8519e85292e4297e57966c725f334842bec268adaa4ad44c956511292758e5aa42a11e47a05)))))))
(br 156 (k 7 11 0x2753d132559527d13d2fccb5089755a1c55471a684c92eb32ae7a504834eb845b5525095670cec2e90a38a825a85a5482cdf56d0f4673e83d2867aaf1133ec9bc94b23ed061c289897551e4a12266959d708f67a0967d1343d31eda20d915053aa5) (br 149 (k 8 15 0x5593a1c5525e56a7d19e4c956509644123633e66559164b1545b9522a4fa691168da664b9960ff27559525353d23566874ec2dc932e868a665d4a95228555a78b72ac692856a53c7348cb50f41cd2640956593e9892051b25c3d24e4099d1a44cabced2748e7aaf0ab2cc732064e2046b4593d11b275788d11aaf32cb7276362bc8b46c7a266af275062acaf4f4b2e126a227550cba51e4a19e83edf555286da1689a15e8da4e4592c2f4691925cb74e8579164bd5c8bccc7a236c4d153317f3d274b2a5) (k 7 13 0x24ea512e999165599f130998ff2747d56e124e97a268dabc5753d1743ea36261f433d5e5da28af264ab2a6764cd1b2bd13528ab2bdc3551164b8b78d8acc6d9153d2f48d5e2bc45ccc4992e5b952c714b1b898b72bcab70e342c6af25cdb32e36638af9fa4f7f2267091357852a27332bcc722e8fcfeab71)))))))
(br 86
(br 84
(k 8 15 0x13b44cff1615d52f9ea9a96a03271236ba7648d2f57a9e7f90193893d054d4e4a7a766398657913c4a4f3d24f01091dee2755de9f4248d2a79f61c41a885b08e2691394d54d0ca1ad4561349067a30d17246fb1ae49d5e899873d2a95d4f70a12393cf4fbbc85e9f4899a60395045c4c4d20ccb5083e94f132bce2635955048d4d4655355091a4d527a0cf4468c6a85a53eb2b4db094d1ae8995e55d4d93cf7522574d505652838d3ec29c956b85f33c7f31d8648c4bc839998f275787d30c61a8493946d789cf7222847124e9ca6b61c28618a7255ae65cf6f245cfb28d1f0fe8da6663b0c194a1276a7d7cfaa0c4c10c8552e6663b2eafaad64619ae22c575b6679f4a73ec6e10c2d58449128d730c57a37132d83ed7433c936b9fefb29c0ea7d105164e9260b52ac33f83e88e65d74a73ed4644caf3ec50b0d8f6d)
(br 147
(br 90
(br 70 (k 5 13 0x1d4b3116fb6d99e47a02af47c3ec4c2f8fb47c9a89a5e31e4a80a4492bfcc9) (br 35 (k 4 8 0x4d55746c792fc55d1b4993adb4bc57992a3) (br 28 (k 5 9 0x7f25d9e639b69144c2859eaf11b4952a899b6c3) (br 21 (k 6 12 0x1355246d993791b67fb444a9b65fa262f8d236ccf579fe51d845798e6d97f1b0ff1a4c9a68ea5b6cb25) (k 7 15 0x674994247abd3346c5793a558951e51336d3761a2cc71fe4ea5cc9146174811a4af6798e25513618c34bc5f649fc57a266191b5352f49522010c325cc72bcab899b65f91353e5e5183c30cfe4b95e518ff32a91abac297a4a1d)))))
(br 81
(br 178 (k 7 15 0x9bd855b5b5492da8d8a1506c28fbed0115996a826486bb24aa3252db6c9423cd792a6668a2e7d804b0ab6b6a925851f7da025d2924b54192a020f0c9283615fe6e80a22325015c4bb928acb696d8fa024b5413264a39067d2cdb9ba9220d6d8f86ddc4bb3264a586024714b3eda26b9924dcfb404ba7f) (br 35 (k 7 13 0x13d5b4fb297374049e8ab45d4a23692c7d6f23ccf438d133d220fd1733daf7b2f2aea66b6a964451b2f26bd2d339bab64cd17a49377d9331931b52e4a31cb380e44a5adaad94b1ae59b45335066e46d377d8d7474715b63e4cd173ee03a7) (br 2 (k 6 7 0x1a5116c91a28fa6b2d093509923451738974509923ec968f2d145ce3a71fe6791e45cfb44c7da2e68954bb91) (k 8 15 0x57cff35cbf33c3cb22a09ae649547d9ae8b9a2010cfa09f69683c3e9a28b91e1d0aa5d8d7b0a222b10e6b922528d72a8e4379f6649ae1f71f57db667a34328f2244a5a0849ded3f7d83d1e6668b8439263b28268a2e4f09c952a9330d640926d112252bed170085f9af3d5854925b1f4051307979504d1202fb45c3a5b450a8361444561ac951f668a828b9c4721947921cd733c6ba2e7da02c93f93d5251f44d0114c6f4cc1fa7694a02fb45d1a5d))))
(br 99
(br 128 (k 5 12 0x142619674b3179b11e5992f50d6d7b0ac2cd163b0bc9674b44f2250859d2d7b969ac999ecfb) (br 100 (k 4 7 0x6da969d23c59a3e47cb39291e8744c45986a5) (br 142 (k 2 3 0xfb4f52f) (br 205 (k 5 10 0xaca9a6d8a77f4449ed5c7d8db52e4a89c6c9e8915f9ec92a272f) (br 212 (k 5 9 0x25b592272312edb44452d913ed85136b2235b652e237f) (br 219 (k 5 9 0x6d91c379b688dec6dd952325a4f4bf2be8fb6d13bd87b56d3b23f1b4452f2eacb7f) (k 6 15 0x8ebda9f59227231224bb6c9ba4b110e217a6ea50bf31892d2d1b56ca0b6cd79673747cfb44c6217a528c40a2b689d7461ab7795044894ad145cfb2e93744cfba795b47cfb36ecb7f)))))))
(br 153
(br 100 (k 3 7 0xc323ca535c7f25ccf) (k 7 15 0x4753d2333d011ae6783db0d2f2acfe36ccf35d2e5d86b99f5764c7b4bc8f3c85d36c2a1f4a51f6479e4522568088e38de47d35cfb23ca23ec9112e458fec391ed733c8346e44575354769623ca7d5e7a8986b44cd14d4ffa6a2297a8444eae3d91ec9aeaa6a2244e5f41))
(br 63 (br 145 (k 3 5 0xb0a3688b0cc9) (k 7 15 0x534baa225d07961a8268a2e52d617d91b2ec6893a41a2c3b13c89ac78f05d6893b929f72b0bb17c8d5c325868b9f60d6c345cfb344bb9f0816190e30e263ec7d2957e25c61926679766764d1112e4999e5fd5c6b99e618d68f9ed1b2edec52d0e5f97546d57584bb6519e558af2ecf2438bd9ec532df5723e7a09ed733c595fa5e47)) (br 189 (k 6 12 0x59b6cd71b6ab06ec333c5f9ae6199e2546c6d95667a5cbb1b6a49a22fefe4789544cbf9294b36e221166b9568f1b6bf33eae44cdb4ba360f6d736d7691) (br 207 (k 5 10 0x8f68a2e7dd5c4692b36cfbc99111589285237d251da599c419565ccfbc98564b89e3746cbb) (br 36 (k 6 15 0x20e4a67625750ac8f5fc972ed1b1665f91e52d564188f2fc6daacc34588bb183187238a2c6e23c8d15661a2c832186199e6bd2c9ed8d350e25927a3633cdb4b9775715746ccf4752fc3) (br 225 (k 5 10 0x6da5c25eae17f57bf88325c560c6af478f62566da26af2fe369797691) (br 72 (k 7 15 0x7b23d165dd2449db420493296965f94f4aa27250c3a59b7110ba2fc8eb2a471b1b65f87f986679ae7d9ac57cff6199e6d9447de253ba594929eb2c94b22772b4a541bb90142d5c5f9594a991235b689a5fd5) (k 4 9 0x274951064307d5f956529868b46cbb1fe97)))))))))))
(br 154
(k 7 14 0x25a9bc74575465da7695a66d713d3fb0c2bf6351af618cb0a535f2c29cd0666196b5d3d1f4bca8cdd416385b6ce6bce697130878eab221dae61846b1cb55ed4b8989ca1caf18e5ac4cd72886dabcd72dea5c4cc631c8e9fc63dc868d5d394f67644e532315d8e986614a6d849bdb4b3d262614ad14cd7930e5644cc38fc6c999862734b4ce26a7913a48a5a8ca5abd3f9ba3eff)
(br 168
(br 70 (k 5 8 0x5295e6ba2c28d16530918e9af1709128daefb226b5) (br 49 (k 4 5 0x35d132bcc718648e2630d3b7d9ae7f) (br 42 (k 5 7 0x529e43d194c927b410d13c8689e74a12a29196aa64a827f) (br 35 (k 5 9 0x4888746caf48cfb3fc74cfaf63ed46abb5c3590ec3) (k 7 15 0x1ae89a8c8994b5705d1a4a59687a32a829131c5e90e23d4a5794b4f5630cb9ea0359618a7505552d62645d13226a355caba97236b9fc294f21ea5a64a8244c53a2e7de7c9155c89b1c8f9f77b1f72332cb53f8744b4655052247d135198e1e55527aacb0d1317a49abca50bd9cb5cfe2b16d585ae89843a8c918e8d1528bd21caf294b1a7a406b2c31a26197b1328291b5cfe39)))))
(br 189
(br 175 (br 56 (k 4 7 0xd74ecff44c40666a7a4a8b9f68d) (br 49 (k 4 8 0x3fccd574fc970febb31d1b) (k 7 15 0x52c8ecf46ba8cbf0bbb5aae2273d444cf3d9173ed4630e365d1869d9fe3fd3bc4d949ea265f8872fd13c48c464ad446eba47d1346e66a791b44cff53e4a8b9f65aa340bed7244c74596a2fc7d986689742ed947fa768ece4b53f8e40fe2f97f1747daea794b619fe471a246d867d8fa17a6da52889f51a55))) (k 5 12 0x2ac475539ba529ea775d2267fd3c8d9164ad29899ff2529e6b9fe6f1fe52bec91a261a5feb5))
(br 175 (br 56 (k 5 9 0x13311c239f423c946ba767fbed17101998c73e9297da2e5d18f4f23a5791f6b8a37f865286267f) (br 49 (k 5 11 0x3ec7d1ae2fa2c491167d96c9111d4f192b531c7d861d64c94462e6b9377f86796b593fe267f) (br 42 (k 6 10 0xc332464af4889fed11869db1c5f947652540a9923c974688bf2c993391012566635d3b7d8ff44e4a8ba9e8d) (br 35 (k 5 10 0x2ee489fc5f21c4ce2e9785d9467f8fb5c7d9aeaf53c23e7a43a968db0c8fa6eff) (br 63 (br 90 (k 3 5 0xaf12a54e26c33fcc9) (k 7 15 0x819e8816791b1344461c5cfb3fc52aea5f88d324c34584e3ed2b27acea991d8b98e1869dbec6bace27c4c6bc5cffc8974175f630cd78f9ffa70c34ec51bfcbb651ae578872034b618c94b63a59dff39)) (k 6 12 0x22c5b1245799e911799985247eba35c5733cfa33df6146d78b9747d95ec70fa6389dde4295746b8ae6798e7d2e9f7a70979998f4f1b6649feb5)))))) (k 7 15 0x6b9d495d34ab2469da36116cb645238988b28dff5d13b63946291ae459ff79157ae95d48845c7d1b44d4653146639bc91923899fe239133fd97251223e8de22d1f29645a4b1363d3c4ad1f48d3b8ea9e4ec65489232455728dae2ae51ced4a28dfefb1013e8d22f880a527d8991327689b6ccf5784ed5e5192edb325feb5)))))))
(br 90
(br 112 (k 6 12 0xcf99a7697c4d1747c2de6657cac47e9aaba444ccfa4b5020fa35a56361028d9f4bd4b4b217e2088190d54ea2f25996ebd0310d4755c6f22c853cce567d4895f4ce73250a51334d25f2d9293a65) (br 70 (k 5 8 0x12b2444d59664967015242bcfa4eccf32c57d263a809353fd9295) (br 91 (br 100 (k 4 9 0x25d2229a8da4a909fc47e4ea9a5d869518701) (k 7 15 0x3e94e5f8812f220a924eb0d2a2f542910af2452a5149ac9c3e97b13295a207f12c3d9289e4ba544ad844ad246713aa161cac46c8faa8fa46d1f3ed8e6d861a569225c3ea548f0af4a91e4b12a53a269168c7444ca34952f6884cc844cc4d8701)) (br 147 (br 35 (k 6 11 0x4bc6191368cac0a3b0a851b9bab71d256534598ed241bcbd479462bcb328cbf346ae22c7b2ac8f5851356e5f0112b47966688b328cbf3460325202c9) (k 8 15 0x4bc618db26aa8c4da32b0db24ca368a5495a3e1436146e6e3452fb6c74b18af0b2c31579697a0de8fd64dba6a452a3454d8ed242f4ff4a9a216d0752a59b0c5652144d1e3e97ecf346572503a566dad28565251bcbd47966c333c89b46c21263d99ebe94a7d1864c94a9d1866399e59946bd12a51cb6ae1263d932c733cc48d6509fe5f0111f09d4b51d47a3e7db0ca34a895599572cca54be02c916d8e8ca344914a9921862f48148a54c99284bd225094abd4b430ca5b0c760239)) (k 7 14 0x2fca715961a26209252042e95e7faf5222c2c38e87db0cff64a543aa56488914752a7d11361a5e6498e5397f012d63d95644ca3529026d8a77fb44529fea112b3191314b2b475a24a89d4b42cc7457a5692273134bd2b2772380cd43284ea3cbf29c5391ed1194fe23a44caf55e92b0891105a2809fd2b51)))))
(br 94
(br 80
(br 147 (br 141 (k 4 9 0x8fab695ac35934468d2c64c4d2f) (k 7 15 0x639468f5bc51d7c7f33cff12136acacf63a22c7f6b95730ca35d9591bca52de576105d48d4f9e8a2d84954064228c7f33e279d29268a02be8fb26e8fc75634aec3931463f9fe1fca331ec37f2829eafa949954aca0d65812951d31ec3751f65d9564f47d265174673e688d627a8cd649eaf28cdf4ff61abb4d0e6a7a26566032f)) (k 7 11 0x11335cff0c98ea8a6b8a5899fe7f18e8d88f33dae21d1f48d867faa431cfa46d22529fe1f653aed5d6badc1e53da2a5e48d1f31c8fc84ab98e90e0d3d61851a3c4f31c65a467f33e2625ebb6b88b28dff19))
(br 104
(k 7 14 0x795048dcb45592a539465787d244ba0552d52917379fe7f2363fc6f4ad1b3f98c3fd133f88f264915784cc7cfb51897c748fc4e36b71235acabc4d254f491cbd5e4be668d91f2031351c642e9fe9192b8c8b32dc92a5e8da9523968a52dd2316e59b5e8327)
(br 128
(k 7 14 0x31c514b4254710ba7fd7ca2be95514a5a649fc6b99e659568d2762c297cccaf31e2615f3b28df64fca32bdff19055ca85d3e83127d1a51f553252d52aa42ecaf3ed136b91363adc4ed4fac959465219e95d3257d4b4aca773dab93d44d7dce92d4972627719234c95952dc4864d5efe24ac94b6ea1ae8d27f19b091949491a9f3d22f514b65f27)
(br 74
(br 140 (k 6 14 0xcb28a6353d7094a294b741d54670fb5793a519665b99667a4453829d5e458fe2ce3f5916652e0d13618c8abc9929d9e65cac48cff4851f61aec4892d49d4a14b2529dfe28c8b21626c9) (br 146 (k 6 12 0x1c4e67f94a28d1b648710e6caa78ff2724e8d11648cff5794a6594e1fe8bd554629d8607a148a24690657d56e68db842bc7f2edae64a36b7) (br 170 (k 6 9 0x474912942c99242a3eb2d7c326be8d0bb6ba36b727ea5aae2cca38ba567fa264ccc31fcb74fe3ee1) (k 7 15 0xc923a3a97696a82649c470aae386d6a696439aca4b6a246945605771934d23f1b9395746d6f490abd252f46e4e505c3a928249cb7506939d16e1c2a896ebda4251c7cfb48e7b912b2b8aa2659595151b32e9385151234b75ccc3ab981a68aca8a529c39f2f6c88a53999670e2470dcc18e82bea5ac39ede49391aa089945c2dcfad8e44b18a46b9777d24e5d946579325ba34385272ddae5dd067b61))))
(br 62 (br 140 (k 6 13 0xa92658e6194a31dc2832cc67057c4d8667cac30ccf5795651966911665393d61d8c116912348f5790e6196e5287fa2c8753966d7) (br 170 (k 5 12 0x52d4663b848d2dc1491a11646ccd3f31c8ea8dc247c51a3e9f98ee1154632a48daf96f3d) (br 176 (k 5 9 0x1272dc16e93cf4f22bd1b2b08b2bd4e0aa79548a246b5c7096e57cb70f2e19ece428cab2651b1d) (k 7 15 0x35c959ae71764b8aae908b88ce8e9e48d4b4e2a0cf47092b35e4e5757d5c4b8b132d4e5419eea41473d7086bc964e590166fb3d3c9134853da0e7422cb3294af6b8accccaf486568ea724ad3992e4455d3938a822566b9c64a474523fce149cb3851522891a384d72dd220d68d4b6565aec779)))) (br 140 (k 8 15 0xa329ca094e71264428f2324d74ae5e11f2b35e260e2c951a43250c332d760e2a5648af295af3d0ab2cd2214f595bd2d528a54c8a53ad54196599157346e4a2ab25a08b37d82d384a56251b538ab2cc7529ca5274874f5861d256648c935e7a294e1928a5386aa290a32bcb32ad22274fb429323a844d16229f6c4a3691154e1388d420cc332c8f31d4a53966518a3186af2cd224c99d14653c9464cf4e241113488ea4c8f2294a92ac8f32c52a9ce24d) (k 5 7 0x29cb32349d1c26b9666b1669c8a55d99253dcc5295e4e94f1b)))))))
(br 82
(br 142
(k 7 13 0x6887d2847120421c7d45d4296b4495af9fc68933514a3388a13fb722852d3a871155569dcd43e9a20f4d10fe63a86c2346361a33d18f4f97c9cb5996889915b5a95852a45e92388872ab33245174ecab5088ba76d732cdb80a34409a26198e31ca11e53225ad128556b7)
(br 78
(k 8 14 0x1224698f5f11663c9cb7152638a94794f190a710e9db5cc331e324f66a590610fc6f29d176b9c2639c45b92e13c4c8eadb21ca3478a92657e264a3245065391736cc729ce231d2730d35119bea6a551c4b30124a505251492d4f4e22c92b4445bc96f224b7918e711ae290f6da0e16bcf5390f6c21163fb5cc328b2b31e321fcb72a5190f428dae6198f2d809f48b9561f5175052d3f8aa2023e995414b66a574244d7405464b98663cb43d0c3b19af41939135ad7f58d2b18e91a572f46e32d1)
(br 150
(br 104 (k 5 8 0x4054663c9c4ecab38cd446e771924e43a2e558ab269fcb7) (k 8 15 0x15f2a5272be54d54b711a9aa2e8d96e65d243289aa4840cec4d2ad5f4687323447938ab5b8c7205c3251377092a5927a09a4098f27102e118eb712e4a8ee639028d929c45b86b8eaa91c48d272abb84b7257279e8afa2e9396e708e2d7164708e2751c25b8b646cfe99cac31ca320dc25bce64a7d27627f3b54d639389daa72595a668f9f63863663c6414f9f7f99f9da5631df64947d22cfb93893a1ccfcec522667dbfc7dced27c49231ae6598ea89957d4b95f24f3b2ad8701))
(br 70
(br 174 (k 6 14 0x6057ea4adeaca4f3b26e872ad17157190c963a845c5114d5795b43d6a561266a58df556bac68c9427d) (br 182 (k 6 11 0x709568b29e7d159102bf5bcca116652095946561268e2102d731cfa80c946b98ea78bf28cc79d956fb) (br 198 (k 6 11 0x45ca4ac25267a186029509531ebe1e48370c94292b0a8b25256be70a6a710e141961515356b85bb5c70a0e4a35ccb809f443956a1) (br 214 (k 6 14 0x12b5528501464389424be028cd15514d43256b465495e64ac49731ad195e4cc94663a8b8997897626ae8892545c55a76fbcf917a89033d) (k 7 15 0xbc95f4ad5589604a1179a2c0491a5f191454cd4f4be4a50a3252d578087140d6444ca146501aa8bb256714064b6122e8cd453514f6b98e4ccfb2e2bac967667d514384593b51b5c9732cc78b9562edc33d0e1286aa808439c28b9f688a5480994809c415f37255136b8af41a027d19663a867a4dc99cf633bd)))))
(br 62
(br 174
(k 6 9 0x119344a11a250a3246440a0dc25b9535509ec66aa59111a08e12deaa0f2aab84b79295f60ce121e321fcb768942d7)
(br 190
(k 7 14 0xd12273d16e708df551f6939331cc8b49c962dd1949d352a435a36e11092712d2f1785b1ecac345061ece470a56b8aaa6753d4d672592964ba4e638419fd272a532146a5c4d2b3ed27558a943a2f0126ab5a4a9c9fe9789728c8b708a34387f30e2ed7)
(br 198
(k 6 12 0x277894467a290a92dc714d4e19eb725b64a7915f5b6aa4c8aacf5c29a8f4548e25b8d7135c29ad0435cfe2ad6ea1)
(br 206 (k 6 12 0x92c6591232929949292a7918ea1155b08376a5635568288911c4a3256d4f1c4b749ca1385552c692d06e255c93a3e88d8d714aef33d) (br 182 (br 99 (k 2 2 0xa110f01) (br 80 (k 3 3 0x2dc711ae7f) (br 170 (k 3 6 0x384b70f5191bd1f) (k 6 15 0x1574467a51ab29aa7249ca380939688d74e443c04f24ad614d5392f651c0453910799e92a68e943d0d4d16564f5456b9614be0319)))) (br 140 (k 3 4 0x4054555525) (br 170 (k 5 8 0x2151f31c8897b4449de2452a0aa455adcaca82b8b1226a72e1) (k 6 15 0x311a54d6f2cccad01515894e571444888d7d29e43d16e38871939799aa8499aaed49273eec649d636a57fac8386c297b5ee341))))))))
(br 158 (br 30 (k 6 9 0x1d4ab4ec129462498f2712f32e6632d1f4bd4649cfb4ed35ab93b5549963c649b8b65198e4c956b72324cd5728d2ae1) (br 22 (k 6 13 0x64afa952022048f2a501c88e26389564934352b08b270935494452b4134449cfb4d6ae565495064a11f35e664d55cc797c6479) (br 14 (br 38 (br 112 (k 0 0 0x0) (k 6 15 0x97c9c50a32aea8292852505596194e689450944916cc70dd7c3f892a28eb712ae92a5f3b1a265aac54a4f17)) (k 5 10 0x7d9014e586539a35f049aba5f3b14e871a25095193c5ce1)) (br 38 (k 7 15 0x8c9427f0ea55a2e70ccc68924c7080aa6aaa896e0a5c29289516682689233ed1f8c96c32a020aa4e929a250a828ccdc227013863250a82711425b53b465f6285198fa4f630c748d2f939273f8639c47f2a6765447149e2ec9) (k 6 11 0x49c8c9354be262ecc331e3e5652f93d7c1fca93a927419762ca6493885446a2870fbaba5f3b0555252aa88b2389a25095193c5ce1))))) (k 4 7 0x554652322aa6a5ba84b7aaa49b4517)))))))
(br 70
(br 74 (br 112 (k 5 7 0x35c8d9328f2564cd3d6ba3ab307592a329ea8c418ea6bb72a9) (br 101 (k 3 5 0x44c873fcbb1fea9) (br 103 (k 4 8 0x35d131257da268dabc992848988b6b95ea3) (br 100 (k 5 12 0xfb4948b1426f02ea8cb77da2e25c6b458ded70a36bc745f24b1324a8b8de5494287) (k 7 15 0x4ca463a97628a752ee36938baaf2667dc744d55e5bc4c17e519ce022652522d768ebfc99a4e4b85b4cc7da4a459fd5e0feaf5f8af22cfb45d766a425d73ac8ab9161496a8b791f76d58417561a2c05522bcb35b8b71162555c7f5084a4e7250e6612b69dc5cbba96fb22c459f68b97546d7))))) (k 6 12 0x4cca3514e2d716638a4513192ff1fe092489c429525ae4d11e59891384e223cbf26c645f8bb24cab28d0628d1e59824946d7244e3011465b88b6b8a321d136789144d8ea1))
(br 66
(br 78
(br 104 (k 2 3 0xc72cca7) (br 146 (k 5 10 0xbb6badcbe8a296992564c990a8a3f98f27165ac94d1d523a28fb19) (k 7 15 0x2dc7f0b51d155450a254afa969f4710b72a586399274750e0aaa92dc0deb28ea8a30d45b898e90c9cac8fe63a22909118ecd67a27ac7084fa186438876b8647dbca842b2c34848744d2f95afe3a8e15d84f21dae284bb2dd9263c646d99221d8f01)))
(br 142 (k 6 11 0x3726f2748467a43351fc5b8fa4c9211e8af28927132b74d54264cf45094e5ba9ab0933013845794257cb08734d2652936cc95b9c355) (br 158 (k 7 14 0x1132bc268a945c6ba9cba659fc284fe4c9f43e894be9924085a9aa5a35c54a325b8a73fde4612e88c97499094fb33091b0c5517c731f487aca768996d2113393af68c96e152538aa5d0b4fe2d890c9d193eea45796e4c86b966a92dd27284c9464ba3245a1442d464fb45) (br 150 (k 5 10 0x911f4ff0b74647148a6623268974733fabc5ba9c204e25bacc32a323ea02a9) (br 62 (k 6 14 0x2a4579440e9c23d16e2e932a10af418b233aaa48a0270c643f9a2928a9aaa321e8a6a52b71eccf338b2465224181ed22438ce41c6479169c220d337d) (br 30 (k 4 6 0x5c48c8bb5923238a4fa912293e04e1) (br 22 (k 4 8 0x10125648a025dab270c64c9) (br 112 (k 4 5 0x12e57d54549944c94f19) (k 7 15 0x5d4046190f1908ca03792e9942aa50a3379184ba65944c9232be993450a2932c335caf5b814286c20bac326632aaa4a5516e44cff8c850d84d193ea440542688acadeab811925b84516653c6501344ba91)))))))))
(br 62
(br 74
(br 112
(k 6 10 0xa23cb5cbe8a32b12e5396e5491751a8228ca3550d74ad3a49caaa8c7a4d51d3c8539fc8b49c9b3d10629e5719)
(br 101
(k 2 3 0xa128ca9)
(br 84 (k 5 8 0x5a3cc046716e6790ed720c808cf8c8e230d427520299) (br 91 (br 167 (k 4 6 0xa59222d94b7dabc52d8697) (br 145 (k 3 4 0x28dc49924a8da5b29) (br 46 (k 6 15 0x464aa8838c880d34712065a50a363f02db0d13418899f6a32bdae8087f29d2204f5195ed74ac970851b2474e5105b578ce8d98c6b922a58d74045a31e0c8cca499) (k 5 9 0xfc6326a30cd1b294430eca99204144288528c8b69a1443faf8673190391)))) (br 63 (br 145 (k 3 5 0xaf25c99274a1) (k 5 15 0x1d43a820cea2d8dec336c9321cbaaf2649727446c7361a9ca1)) (k 6 12 0x1e5411448127a95a268d98c4cd210ac80a455e4f50151c9c4990e0de3d144796797e4e9665389994648a02cf24d42710af808af274b3959224842520c6da4459d54c62bcff44ca1244e319))))))
(br 104 (k 6 10 0x28391093c891355913265467f1565998c9a9c44bc968caa32cc97946a1c8c9cc8c6428ca2146d7a088ecd54296a333d) (br 146 (k 5 7 0xd74054655c9c899fe145aeb70b32ddae8098f19) (br 140 (k 5 6 0x21cbf1063eebe3ee66d71867d93299cac6198f01) (br 128 (k 5 8 0xb70d643b0c5b9868993229645a850e51b1c5b87a28a5adb) (br 72 (k 0 0 0x0) (br 158 (br 142 (k 4 6 0x88df5a512f93a6a3496ea1) (k 6 15 0xe130cfb1463d96e47881144290f57d286c26457d4b7121fd4528efe1c2a3516d62666dc9cfbab86f47e5ed70549d42d2af35c887abe94296cac899c339)) (k 4 5 0xa330c4d63ac7187210d7288d359))))))))
(br 58
(k 8 15 0x578ff271c41bd1f5842db682d1675209ab2974cba2c6450a333511938a6ac08f4a90190b519a28af21cd730c821e81ed849ad5d252e2aaa828c935c33d146082af2aeb32a46ba8eda0de8fc647115e8f9fd232d0a3264ba4b66a2847f4b64e3441d2852d3881ed547970c7431d420ce43aada214e65254d12364ba84fe5142ee4e91474693185b64ea112750a833d097a232750c052512750a4a64964aa24e911545f1a4ff3882d1424a87a318e2d2a5b1d33a2867ab68ca389a41a2a1504719e8a11c6da559a82a83251db489927485ae265fe44d8630eca91a7b4513f28d1bbb85a0ac51d2533264de8fa46325b430a0c1a602650d4a285b191c44668a95548498ca4ac65c29d)
(br 50
(br 78 (br 112 (k 3 6 0x256419766bc6539) (k 7 15 0x16e318659268bfc5b8954f44794e598c750d643220250d672a1b759c0adac305dc9c8e17649d46471675d98e631595092a539867f0ca1c378515b87f43b5c36c50945860a88730e262ed017f88ca1cb76b90116f254644396e3fa859221d3255186439561664c94e8f4bc5094f1b318991dcc92a8ab3f86398c6f1dc992ad6e38a4489851a3c61a84a7809660c750b0c5496ed729cb31c67a23cb329e4a69)) (br 150 (k 4 7 0xd71ccacb0c6190459a1c23e37a5d6e5394691) (br 38 (k 5 11 0x23e1fedac31219e9a2ac90149482d70f6379cca6954a58df451ae339068cb8459a3e91) (k 6 15 0x35cc314ee10b7488bcd245b953552931912ba49766bec6b25e51148559595ad605a94659da28a144497d167a4f5c26e4a11528c9c3551fe89a3e9ad24d122270cf6da5d))))
(br 46
(br 74
(br 150 (k 6 12 0x28c5ba7a30cff3263223e57aa4b7aad6452eae3eca7554d13f88251db48c83ed8640abc972751f3f8e21bca69a31f5ba4449d1b5ae9280aab1d) (br 142 (k 6 11 0x2233d5b4d114d265295b91744d1f70d54579665be4453946809a2386aa510d14052799880c9e42489463896ea10a33f9495b53d9394d4bd6ec9) (br 158 (br 112 (k 4 7 0x282aad8557ceb5c1857928b4abe87b2b) (k 6 15 0x5f4c94642bd192882da08c22bcc32c6bfad7410f4c94669202a2250d64959766484cca350a2379ac9041f64cc84bb28d4228541aca22552aa2dd424bd1164a3345)) (br 182 (k 5 11 0x3eca32dd3550d251934450a6a22670cac672c69123ec98c94b2431faa8a1466c2245a34d) (br 166 (br 112 (k 2 2 0x23f55) (k 7 15 0x9a954c92c251a85013455516e9aa022c32b2ecd75e50150b4a406fa5259224295a5eb7aa8af0b52f15e51d24a18cd642b280b0d138c8b2c64d1a8941187193464e1bc8f9fc71465013456e9107dcacafacadcb2632284c94660345)) (k 4 6 0x285613449a8cf8cac268df4e1))))))
(k 6 12 0x35c83244418e30111902a7a3896443839244158c8b32a83b8e6550aa91318e218c71154699a85531d525ba840286a14493a863a18c711ff520d59dc08a1b688730c48a84aad1))
(br 42 (br 78 (k 7 15 0x32426ab28d41d1354d4f6324664a5927a9aa024052528959525012a5925253da08cf8ca540d53d1c88a30c734a843a2661cf44d5b4d20c3a4c9cb71f71948a8437a2e47502309c421c43b5d4659835a1cab50b44e1) (br 142 (br 22 (k 4 9 0xf3015b4294f54964421d5e4c944c9) (k 6 15 0xc35097659a2e8733c931ecb720480b24e1048a84c99394d4a49948d6e4cd2128e6a4f5c23d04cc9d425b9022dd921e5c24d)) (k 5 6 0xa1444e122e169324acd7708b70b457952e12669a4d))) (br 78 (k 7 15 0x1a96ea106b19494a7a548c85a1dcab1bc631fc8a1564502861a267f8b38e9226314e499467f4a9642ca64114618e66b934285514d48a593445ba543216851a84951aeb78e9845648a1467f2dd2a0a38c92a318fe91475a2810b722e932da8ea05ae489c4187134bca3508535490e8c314749b686b26a840e89a5922a4a6903525632e1) (br 142 (k 6 15 0xea84344a2bea5a4f592509c429cc33450e28d9e9dcd4324e64c942518730e9967f05792297d3cb0a376531901324a1a6a522694f309021853226646b72fa5851744d1f076aae1) (k 7 12 0xaf0b43915e59b846199e6496e910e614f19709840e42114481ac9599a8d71024cabc8ca1c26b0c5a0d63d2aeb0b5c26a0c1d0a0935ae958b42c8e34d4d5c21c37da2cf41682d1971916e8cc94579873d556b205b59d488c8b468cd43f94640df42bc5a51906da091abe4e630f6711fc1c45a35cde8fadc388b7a588aa6a3e1d488af49cb303f8ce3bd2d1f48adca916540db49b2d)))))))))))))))
(br 93
(br 112
(br 101
(br 98 (k 6 11 0xf23d8fe44af48d21c1168d2dcf25090a9b1124690a9f0439e62e27a8691a79aca948d8858b855c298545cf299) (br 130 (k 4 8 0x13d2a4791b5428cc7d1b) (k 7 15 0x11729c4fcb0d048b29cb4946998690d4b6aa448bf5652d8c89aa570d0e28d12e95cb6021649922422d222c85220913799287121a35a3e7909f3ca867aa50990ee8d22ca78690a50912a9043c5d2b3fe021e63e06b28ed20ca72548f2a19e85093e51aaf3313650a2e3248c9fa3e4fc5c48d061a1dd3d27aa526ca3928792154ebd)))
(br 81 (k 5 11 0x11714a599bc4f46d5f27c09eaf8fe9cc5d4a4e952d71254e51b529ae50afcb5) (br 107 (k 4 7 0x23e939bca730c1e48752d21428852958b25) (br 97 (k 5 8 0x4046296ab718a4d94e489325ac948ca4a43a0b1b) (br 95 (k 5 10 0x16d20d32c52a431d3253a94b54e427aa691a9962823532c55ac944c8c52454271) (br 94 (k 5 9 0xdec51274ad1f378a65a94eb712b62a1a59cc58ca4b1b) (br 98 (k 7 15 0x2acb545c9b27c3da66aea82515414ad058b96a2164b1b2328f8a0c353d2356d0aa7109449c8d418e31722f5b97a9a5b54d474bfadb3d56e724bca6c843ccf49ea431792a64ad94a1071f4ad273795b214ada74794c8b6c7d6a27a675664ab7) (k 5 10 0x415394c89b4156e49636a510a4ca344ca74a9142b5))))))))
(br 100
(br 97 (k 6 12 0x28b21244a517560c48942854a8f2233515c441504916da9633c6c6289d4950a3394b1127288a568d886d653d0db21b8813a9154501ac925a5a548caab214f69a1428fa546b24b4b13a4acf6beb7) (br 127 (br 136 (k 5 9 0x13d4e52506d2148d5b95262ccc4b64b2713d4b55db8b072f) (k 7 15 0x10d9f8fea752cb54cc5291949e0251642409221fc9b13b5f47d934bcba93b273ed334fd472514739133a6a7e5a94e4cd455053f28ca0cf521928bd214b59c92529e5eb71b56255d45a824fd7b539015a9414864acb)) (br 142 (k 5 8 0xfb29d1b32ca32726592788a369b20214f5f60e22a514d4e511a48e25254291) (k 8 15 0xcf2524a9789f4bd971727f23102508cf1b11a711172296a850e25088b2d4ceaea9cc5c8ca571b22e5ac7d964047192951404912850a22e7d9c42164581152915448bc05464cd2f46e22a5092a3ea52459688d3cb713d8ba665a844a949b20491101484814d94a48a8c488554b481519c426c815199c80a824890e7b9285ac950d1c4a1314929f66061a62942a518e9b21636254a1136c5406220a30d2843796a53df69b1cd6f27))))
(br 90
(k 6 15 0x89434a11239d8918fd7353d2547d5d7fa3acb23626e4ac323e569967d8819292534850d341fc731dc972890250c6ca4ce52507992c858630e3a435493ec312848fc8490c9536c5)
(br 98
(br 101 (k 5 9 0x45c91a6525282264a90f254d067645d5950a22a513f53d794cabaa0a4aff0e288871429431d) (br 91 (br 172 (k 6 14 0x2ea84ad0de929c489189c78a4ccd251bce214589b1a8a2da427911202528541998fe71145213c8f41c5213c924388d2408f23788161a142f46353505378a1205869d) (k 7 15 0x47d1b274fb1bc8da46c349449d5e6b98627dfe29f273ec7f9af1f46f36671f637986928509551d514491426906f509c4255fe4da642a8d28933ec47fa3e97a3649c93a3f4d1332f46f3620a536dad4905c0954279b6690c34cd176251272b4aa260545a0a2290899388c0954695140d484a228471274326053912905484622647a1a51d0d3451c50a1c521144f385)) (br 136 (k 7 15 0x23a2b4a29913258c52a0539a091a9d12a0e8ba5693a90a842751d9cb0246a4292a24186992255a2511d135322b41d44941234714e8c4a891a908ad18652a7532274af35ce2508f438ad2136512353a4908346a3a13a569448d40851234e24489550a1450897a84db5690a29517389126d142a0aaa3691f5693a2b5f60a4715f4b08e3412867aa9) (br 146 (k 6 11 0x2945556855429e47f87952a641e41523555568e2235554649da7e9ce050a4ca04568a29febf4cd04ac917a293321) (br 141 (k 6 13 0x851f6428c321cf64ce04a2a3bb115a3de44619365295ea29498ed8461a2e7d8fbb49691bb624ecda4eeae49ca54758ea2d444ed274c8c3515273dd045154a9da3a3ed335055e71) (k 7 15 0xba54b028297ea1544cab034111f556c217f1f2754d265421327f1b55731ea217c8256e8290887474af11d52a64e248d452471d35cf62650b3912b47d1647e8249c9b474d78b9715051f998436daadafeff0bf5fdfea2a94ad941a78a186c9c2675b9e96d8fc75332f))))))
(br 107
(k 6 9 0xa11577d94e37adc43a0a9e8a75bce486a4e1bca75bcbc254b748890a1419104a5244e224e9158493d055b25)
(br 89
(k 0 0 0x0)
(br 97 (k 5 7 0x21c869433946480a424da33252968292a12a4cc650d289431b) (br 87 (k 0 0 0x0) (br 101 (br 142 (k 3 4 0x244aac048916ea1) (br 127 (br 146 (k 1 1 0x121) (br 83 (k 3 4 0x24250cfd7b) (k 6 15 0x27c5149118cfec38792f8ae27e6b4f90e990aa35ae64516e532a227ec3a66326f2035d1012551fa8af74f))) (k 5 7 0x11945ca91594b632549514645ad258fded373b13b4d96f4f))) (k 6 12 0x2644652597a7a909014bd5f47c9b518e612c6f48d0f271123b8714d942a512f4964e528a550d149ea031d))))))))))
(br 87
(br 90
(br 112
(k 7 12 0x11b4e5556197e63a840d61ac7350cad6e47946d126e2471d095a693a1cd432b236aaa9e9f5b85652b1b49d1ec5061d3656aa91a5e97e4f895cbc9528da216f2b4e58b251864c96e214a3284b7939ff01)
(br 94 (k 6 15 0x23c8991e828ba992369285d294fb51882a3ab1c6d2f53d2309b4fa0248c4c1fabaff5b94d4952f44ca393b444cafc3464e46932cf0638d890a03272164ac3) (br 76 (k 0 0 0x0) (br 104 (br 81 (k 6 12 0x9dcdd2513ea99165589f294ab494ad54ebf133ec36d5a08ebfcbe03271134f9138ea024749f405f693adc9b) (br 71 (k 5 14 0x1334ee028ec9d234ac4994a6b0d6411745b9e56707d185291e526409569523705) (br 91 (br 146 (k 4 6 0x2ac5b10a3991248d3537) (k 7 15 0x35a14899fead26ead9b6a7a92869572669f2443fab51d8991d53d331b7277d9ff4d133899fe91dac8086b16d5a13e1e9f4ad09525cfa692846f1cca2a1489a6d84a694d36a1a2b66165549136fb8e886ac69f244b4ab457cc31d8993726e86a92db44e4f1b1b65586b284a526cde47491405129fcbc1cc9b2ad1b898a7c4cd664529979b739)) (k 7 14 0x516569ccd5630ba40b149b26e89cec296572726ab596610a3a9a497a367d3325461a414e4898d6592452624e49e36934e50208d98d2697c9c9b6d8db2264a9b67fd3491d5c4a86326e269dc6d3ead0b3938408f297ab58b25)))) (k 7 10 0x2848d27e28481958a12063a1eadc1a4852056e9f1392dd024acf3251210da3ea04a19592f225138ea3c44889a08899f73926e89a82adc6c2ff02a0c9420a8d23d172f40817a04511751d56436864358f24d986449a542ad)))))
(br 112
(k 6 12 0x1332f14b22d4a4291a6898a4cc94b72daad8a34f8d13166e17f71264d13164a8e9259cc6c9b90d234993464a8e9252649d2de0327)
(br 98
(k 7 15 0x9f2373b2da4fa6b4f11b9ba931d1a2294458fa449543d11a850b64da74a9568ad46d2f9288b474ad479932ce8ea5f3313e56a3b4b62c9ba6cb3a6eabc6d6f1313d556229289ea856e222abccc4cd062d936b74fd23a78672dd5b26f1b2b73348e3a27292ab676fb25e478a114a6d0a5348fa116a138912550a14396e9d2a55b27)
(br 94
(br 84 (k 3 4 0x49cb723286c6cfb) (br 76 (k 5 7 0xc34745296f1314a5bbec9ca3686a325bc8c2dd5a80a3b27) (br 56 (k 4 9 0x692944be1a8c8a548cb714aad9293e9ca0291) (br 48 (k 3 5 0x525129eadca3) (k 7 15 0x559687a8291a465013e919234b7268b744a445196e1b47d569274649b2dd13411132105ba2691c9493a472f10f1b489044649cc048911aad4894424b2754451c652228e025915a26a028c8b72b51269)))))
(br 130 (k 4 7 0x475334d55b4d4bc96ae2aaa3a3ed5b1b) (br 82 (k 5 8 0x12724a978b73b2aa8ca64aa9d43f87238a328724e2b48f9aa325b8faa1) (br 66 (k 5 6 0xa24c9f4550a14388727d461443e922a154626ad) (br 78 (k 5 11 0x55144715691e5145551cd44457156a3a1c4a3264fb80c9c5168296d4449a6c4fa0319) (br 72 (k 3 4 0x2472726cb7) (k 6 15 0x264810814452393abe44d6e9ada48e882264712ad443ace49c834154a21a91d0d4a4a3a5550a5aaa86444523939365baa22525e438b7898c45b87d264aa3d))))))))))
(br 84
(br 90 (k 7 13 0x30d132b4082ada0c345165e52c042e8da21b1364a5646d3e2855a3e8ad4ae4e19686ce499324458813fab5867fb1448aa244d273fcc35091222699922cb33cc749cc380af446ca3678da5e98628cbd2dcc38092ae1) (k 8 15 0x44cc321a88a02a523446ca55352f325399da0223286c6c4053244d449d89864c656143497c064e61af43ec8b9327d9873d48e76546269396e3ec53159439b6c344d92ad0969f442994892854daa93313a9925e51a0a89add4d8093e2f4a50b6a6c3489247016590144c4147c6517a4ea86721329f4e636e113948d96979398d89ca651b0998da7ccb89899081445329b1f4fb569173ec7d9393b44ccb4454ac5))
(br 81
(br 90 (k 8 15 0x5091a3cb2c5b95f5452721a80addfe524ad11749d1320ab2a2d042764b211892b4859796e92c05361fd3549d5104bc9d3392c054ac91518e99692a728085d2acdb0476369ca7c82a4cab89cd4fa11b4bd0147e3a7d938c94752f10a9cc4d014944fe4a8da3b2752825e9cc6cfb1347cfb11d3e9932720244a956e2b4851fc4aa266f0c9378babeaf444d927b0f6db11724a97c9d4544d92585398e9394948980a9419e3a2159280add36d108987653c74676883ea9a4e8d71345d3eaa85363ad15552a27cd14e64a0d6459372f4cd5b25eabc4d27494ff8091d27d255550149d6e4744e63b1349c89c057a2024cc957ee1) (br 112 (k 6 13 0x4ec4d27266869164eaa21c5014950d8b91944d375852528539476364051d93af446501488e23a8714692744d1b4e54a4c87d22c8d50afc4cd4a509012751d9391ab3) (br 104 (k 5 10 0x8fa94809932747505135898c91ec8744ca54d84ea6c918e9113248d91643886a593ab42654ab7) (br 86 (k 5 8 0x4744952f48c9c93a941547da66699388d8e96b235258988b3ed36c9) (k 7 15 0x2951d07dced171d54abf21480889465229d2dc4de323e88d9f7191f43e9328b9f69b9d925071284c98d917192dc80a1b51898a50bdc948e399c4494e2c94f4246e30d2644353d64a848696e7d15b434739796f019385ba4ea14063abd)))))
(br 90
(br 112
(br 141 (br 146 (k 5 9 0x17e2ef4b948586974d89a2e52d33516b32b0995f9a37122739) (br 104 (k 6 12 0x142b0c766e4dd229c87f16eb6b726ecf16e9cc7c0f695244932956e0e647cceb74f9172b25663ab68f) (k 6 15 0x4dc9f2dcbf56cbd23ac704ed454fef3375863a27ec66a459586722da4d0a5de69a9794d9aab2a8a72c2c4c44cbf4fcde565b59d1656127d2b8fb14cc93e4dc5b91e429332b2c248e6e89c758a95))) (k 7 14 0x2268ba3ec715b80c9c6188e93b3927d8a11d2765ec72fcc38092a99081459219f8f296847ccfa5a2cc720295c9c408c39917f2d12d939e51e4851323cf6535012549cb14aea03bd66430d2b3f1e533252569192b494b1a7e96b46665e97e6188ea5ed1226bd2fc8eb164e405253152e24b1f13b1349d8eb7))
(br 98
(br 127 (k 5 8 0x5ba4a978ad4767e7f2ae6da5e5992f2fd5a8ec9c86a26929132855a97) (br 97 (br 86 (k 5 9 0x991e422e7299a4e5651336e3692a0424c9b23e365101945a36a1) (br 100 (k 4 8 0x90d3430a8299aaecb4e49090325282309031b) (k 6 15 0x12710250c6c8b196928a18d9134ad374fd174cc9ba2f1b9c927b891b32ec6672369ca4a4c8f450a9a3eabb5523621aaea8479658694c9649c9131e5a16449f91e8117e47a26a18d93f46c8ba65971d))) (k 7 15 0x1394bc952148f26e95c6ccb040d45413463629e47a3eb723ecb33d2e23ab733ccb9998e30281484790c75690a0814fa5e8fc6c795bb44fa1649f32430a422b5a23c9f4be13e5595ad10a12656e2dc994999e65916639ccd3130d14ad2125f1d3ec9c658ad4752e4588f9f71d638284d19bc76361164eb1c971164fd8c23499638a165c6e264bd1b49436d5a478774bd6e8db264e9b)))
(br 104 (br 147 (k 6 12 0x256db1ad13a6901b0a4ab70a15bcbc2451d325134bd6e6399f1b1232dd223c92a6d8b78982acce4bb6cb74bc5b9232546d364bdfead24aa68b0ada9d9514b6b7011fe52c965e2acff1cd2a8f) (br 91 (k 7 15 0x914045c4ad4e542aa9338fa920e71b4cc972957f95a468082f91f1b4e4db7dc744e52f8ed3c3395761c6f47c95a7248a3a569fc8fa5e4325e2463e678d933064da595afc6d2e54497a3f1b63c4c9f92eff) (k 6 11 0x4d5250568f665c4e6a7d5446595f49626910cb9aaa2ff23647a947d88994acb45a4a14b65a2ce6479254b913639130a541676526268eb2c4ee0a8ea269f28a4aa26aaa4a86a9e369b))) (br 100 (k 8 15 0x4e46596e54571506360b74888240a831b0cb48d3692950f216f594aa5e899272de42309020c333d1e59c9ca697ab732e825657148545294b22b2a49274ccb7908c2b8a834d09118521478289f6914856e9d32c94af96e9a84da5e8f09544d2f9286a24adc46b2c5bce522282b740c3426c852965e22d3325d9649c63a96aca6c4ea5ac30a7978f265a964b01031a3c932dca8a027f618458f6348f36d5243cd0431e5e65c0536ad) (k 7 12 0x22d6346c19e36b710145aae8dd442264a0d6918684bd1e5bc9e023490143532226b757d2750b1c495362be9543461099afd04a18d9965248dc3539406a2264a1434b893290ac2a084d933ab4b6032593b0c436365093208f46d2297a54a12664ea891acf)))))
(br 112
(k 8 15 0x9c93a32c7b8da7c46d424c842ce49fa371d2369f62a1a2364cc75390dea14e9272369f0f69152adc488b71171345c59d3789c6c874f88510e4f9c4890e22688b21d121ea454a5d48b1165d0a6c04aa710714590dbaa453f4e436c6c48add4213e8ec6d3911b37add3abd09d5ba4ac312d545390c24490d48b2c9c922990869b53e9cc6d4a47d1b24a4e636a55e85d1c4915353946c9950afc274914e54a4694262a9a22d2d234c5928a53156eb3)
(br 98
(br 147 (k 6 11 0xdb4395450913590874e9a426cdbbf8d31313a248db710814ea7e7d071284da4b9115473624ae2a515a88a3697c7413a36a1d5a5b843ab57e83) (br 142 (br 66 (k 4 11 0x5b97a59a6c0fb46ed2c0a72a11a55a5ea1c7d) (k 6 15 0x46cb7142ad14290b2c90d342855a5b95152c4410e81224d156823d1b56a1d425e9665b8fa52a7450a424ea223d09d40a428889d68924344fa46ccb2dd1122e9952852a649c932a15e96661)) (k 7 13 0x85408fb50932ad2cc8d9424e89f1551b1f49d5b88da7c732857e0873687a2490438913590e2449a255132689366908b68912409f55b130a1555393444c8e6bf89d148daa29f93a28513136399973b4f89fb88508cb9d8b789a7eaa1fc8b0d238a22509b55aa5)))
(br 104 (br 91 (k 5 8 0x414c32463a4f64e26c7f2029112747e367d89ab446d1f44e0a44d32a5) (br 89 (k 5 9 0x1332f24e8cc9511035a14972464e8eab44bcba35a7505) (k 7 15 0x44d0522647c6d110a6cf54b4152f20b1b3ed234da6a2a29dcf48741586035165933d27b2f076871230523648a7e2a8c75f23697a7a82d449ecd63a48cb3a3e86d44284529f5376d0aa4be36a892f4ecd6264f4a6a228714f26b5b4360211e91a6c6b4ee7a4364b2f08b5465e8dc4e4ead))) (br 86 (k 7 13 0x1c43891348d365451a296be565232964e44d6e910918d8913f927458cea1080d3480cdc46a1d2244c80a44e20a58e9875f236a6c9c89add425508744d0548a141b6852744450e6da5e550534397e6d97c43a5e6d9a64e444285013f91a878e89aa1d3349c8d2dd25898479163390a5098c529544394a7f08f89add860fe552029ca3688b0cb88dd251119e8aa97c5c8e89da1d8736caafb22e7da1536c9) (k 8 15 0x11b45d1103592639a3d4a1258da22a53dafc4454ab306b4743593c47d87132453ab712548a3a429862323887f1c64a8f5292512550592a54d81c63f5f5467211e914e51d30c48aa210a918c8c94e4e2a51928e87152a6e364e51d2028ea72a523a9b4c889a3b1b1214d932a788dc6627254f92746430e3293c6c475278da642469b4cce54221a9ea028ed4428536a509f40626a2c659611f4bcc98daa24ec4c4be021f69b64c9c3ed423ea7a80c756ebd)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, true), (124, true), (126, false), (132, false), (129, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, true), (124, true), (126, false), (132, false), (129, false), (108, false), (105, false), (138, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2.main
