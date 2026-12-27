import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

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
    ClosedState 115 238 (0x2000440010000000000000000000000000, 0x8380000000000000000000000000000) ∧
    ClosedState 115 238 (0x2000440000040000000000000000000000, 0x8380010000000000000000000000000) ∧
    ClosedState 115 238 (0x2000440000000000000000000000000000, 0x8380010040000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 96
(br 134
(k 8 16 0x5151b4cc8d5752540c38513918e14fd038f8aba67132c4195613868b4b40e4b490b14ed334bd13a48e192b649793b386fa6168a526ea4ec53ebe91d26da4ed4fb886fd7c28772ccd2c2bcc33fce1bed264a49471d0cbecbed24bc97db545b284f96e8d13b44e963992e6fa44489424ed1b4512e5b85dced6b4bccb6db08a78d2a29c2af2964b9773b145a59bf1f276cb9ec848d89da86af2d6ff30e42b38ba3c9451a414ac2bca45624ed2353d819ea5e194791c47d15e8d2a5c34114f90a6e2c64a8f83c96a99a6d1f45c5d382a4949be8449036d516c3215d447d214dac5059da5e4852f41586136b0a9eb49c6a0c851f2669ba0f4b4bdff39)
(br 130 (k 4 7 0x33459a66368ca9ccf4c7) (br 146 (br 80 (k 6 12 0x11e31a35511ae8b2132e5dcecb196e598b71ae66ff4bcac95729c97a2945998a71bf9325daf4ac6fdde422bcbb2adb3132ee3fc9746d76538631453b5989d97a6526e8da6d2ba09becd) (br 56 (k 6 11 0x5053d3ccec910f2e13fc70ac2a8cbc428697fac49d97a919571fc5ed15335d6724e6a229dc2cd097a28b08ea9d97b45a58a4d5c9170a66a89b313) (br 68 (k 7 14 0xa70f33b2c4a5a7658abcff15e61896a9dc659b345892e4c93e1f44d19b2d5383e90b2d558598e7453fcc72aca1a8e99a3d5e65c8430cea5e8cb2f461a06a73e8d20b14dcecff2bd1314f45674aa2bc9f1e4b146a6b490cd4bd1744ec2113d0afb6196a7a0b366a2761b8af22ccb591eaf32eb20d7214bd13a4b845e93b598278823ec855e0aeaf2ae26d9) (br 44 (k 6 18 0x91a6c8537cc331ce332c8b2dcb310aab1d47929c709fe89a640b66595e992164228b493853313242c85590994ce926ca4241898a92f4f216721669f4b1) (k 8 19 0x10332c31226d92f490a26669622c4cd429132c5b25ed842e2e1565322b299469634917a6c870a72790933d0d224b3513bc85596729e8a6ca671306a93d3234c844d90a4591a559524c8a2418992a54e659ac4da266194e659e6927d0bba46fb16289c7c319764854166a267d4d93b484cd4bcb1162bb0cb135984c91a42c8490a5a99c4c5b9acb147835c852f658a45e932204752f4852c4cdb086127c6721470a645210ae1516920f266a27794844d85ba6ccb4c91e33513bc8a49a952485c22a6b2a2d24fa3508f20d323a8f25e9624884d8a930cab89a5f49156e11369e99b3913255923213e858ce52171903244b111f4c95e819227d0fabd538c314790abd96412a2a08ac9ad2144c48ac40c2814d92253b36c22728d242912088529e925c49e99b7944c32c8d909b29c9041e51a6ad24fa4d))))) (br 80 (k 6 16 0x4d514251f59da4c4ccd0fa26db5a2aca1736450f52e8a6536b8d6757d33b2d594b299aca936c219a4dd157d4b47fa5b49c2855abc1f54e4bc4c105454ad33b0a5eff1fe71b36db21) (k 8 17 0xaf3355938513705392724890489a8b490719ab130d2acbfcab913c2a7b454be924bc8da5ea2d65c24f53b9ca24134afac8be9c2a1a0f131e52f4f692a096438682a4a72082349c349245127106d335c225ee151559a4d84b295750d2f596faccaea14e559f68a5f5752364ec5595ee16386d3345d2ea750d27da2a2446d12a28894e6fabaae2d4904355453ed249da262ca89a28896691b515c2599e9656742874531cd5579138f9973dc892f0b7d5ebe95ad69da5f455d565081264520694b712ccd151b33512514e1a491b334992d48226cf70a19642a92a28d215f4558d4f4ed1328acd44cf535328af2ad77156c70af9ca5e9729c4ed8ecc8cd1d41a512489f68a215c73db682a87520db4afae6a5a1f454b448a8a66cf6c321)))))
(br 131
(br 150 (k 8 18 0x564a12833d1e50514139936464795045dd44d19d9055272a1e505c5905c0aee46468a8359b1ae48ca8212b19505729108ccf67682a8691abcaca5e2bf3d59d4b4be8248d2ba487931caf2dd2f6cbfc2870255c494cee248ad2292b9246c225c3089254d84286f6b4e0491ac94b4bd332ae99a5f49a8848ae4d52ae48aace3688ff354b36cc4c6152a57949314d1366271d24aaaa3ac087d2e6a24087f15e5dd5c5796e5dccc24aeea8b1c46d335998e5ba4632cd) (br 141 (k 7 12 0x29699a7b2527a58d4fa59627f83452b752ae65b033d5663b410e192b647f99a4f4b13353b3663b394d49c9225c9b24f51d28299c95c30d0598c74b4ddc3359761973d5644f7086f98e5ab852a4e4acb033d4d57209face765da14692f459976a13859b19) (br 159 (k 7 16 0x2e4953353b0b2ce53b4aace3653b4e562524afd45812c67a3859b1d2722c63b0d0cd166e19cc144153d474abb36333517266ccc4345d4167666857e76b370cbc16abb356327185dc66665585aa67199a871d253d15ba8a7b19565358ec4c505378eaaa384b1336732b) (br 165 (k 6 14 0x2a67d9d8b37097266c652f50d173142e632aca5e7fc342cd3d578fa2cdc25459b251251ff0d5789bc6466a6f25434ff5d9175b92359d43638af4ed4f4d50529f0d4bd2344d6733) (br 168 (k 6 14 0x564cd4f466cdd5545c9e96266c8d2b4d52f1729e99a97c644eccd8c92aacc1470857aae9db352f2c259973138ca9227689c64e19e88f555199ca829a8cd44e0b33) (br 171 (k 6 13 0x57acd9a9ec94a09379ea7666c7519026cb9c099b3b3854f8ca869bc147099b2b1c2a48278d6af33437cee322bccb2ee2e959734162733) (k 8 19 0x91a5e95a8654d2b50ede25eb338ef6c716a5895e4f8935396e419c665d8cafa8e8ba9e95897d7c66dcce625f634191d2bd264753b4bd664f4cd45d2ba1aec5c8e153e7aac9621c31948d598299adf18e579b291831e77554dc97d1d535949d99653d75b98915d6cb598cad20deb9ad3131e4b1a4919524b1585699e93d2c49db349e99b199c8e12be820af2d4b32ee269799b195a5235066a175acc656923297a4695ad3494f49dab33982882a5e8bcec5495ee13fe1b3321a919233fe92a0a6a4cc99ab2af266ceb02cd8ca3b5d)))))))
(br 145
(br 99 (k 6 13 0xe116a5e95e5c9fe2e4af66a5e9912143533430ff215664e97a3455e58a8a122b147c94a09a2aa8b192a3a6ca1a346428cc6c669665a96212b1d51556d5172415625e956df) (k 8 16 0x2e556df30ccb2862ac9f30dbe226ab2cdaa65abc206d54cc8f619250f6a3856b5b5487a6692a3d5e4cd03658c332dbe771aa4797222c7b3ed5e4d956658e30f647c947188f61b54285562ac8ca2d5e245414fb7c999214cec681b2c4f50587a27434be8e28e47972771beab26c9f32cb3cb95c3ec8b92a86979aa719be27aaf2d4bd658912a5951d465b85868999d1b1968f8df46ccb2aebe2374f4f9fe9782165e8d91eb337c3da4a23d6b6a8ab24dbeaf1c24893657a3acbbb8df38cab2ccd532c3155e7196665ce48ca431be382665e8d8ff6aacc55a26df1aa6fabc57a3acbdb88da0647a1eb337c8c921505196f8cd44e4a494b931672af11b9ea0a90a5ecbd384ca366aacc8297a55b7c709224da428eb2f2e972869799630ccb44cce236b3236cb4bd9c0cd2c55e5e9b32530cd532e6632d059fa5e416064663737))
(br 89
(br 106 (k 8 14 0x4351d19a8988989366984659b241146c221e3fa66cd12d66a3a954bc53c4d431907d1c4a11429526696b3466a9f2f8cd448991da8853c4d43490a599a5119b2f4d52d496a339172224952e6726c8b944e1ab10754ec3ea664a4296207352e7a59614291049ed852a5a8b4d3d1f29749137130c689c95422843fd8e20d5e5a92f5f16f7313b5798629e274b8681ed5732e76af2544aa9e4296ac326a50b3457c4e3321) (br 101 (k 7 14 0xbea7a7639a5cababc9ca1225dc31b4ccbb0853f93346ce64ed0d4951f2771b4b4398665596f3f4b92d818b9425769511b2aeae4ec73245092bd2e2bc332ae8e4ccc35bc842ee32a2a3e869371771947d21848398ae4fa5d47709872f12d4855e465672dd2d99a0705) (br 91 (br 146 (k 4 5 0x17b6b1fe8ea3d3b18755) (br 141 (k 6 14 0x464b9849ff7130a2a4aeab3935a437c0941565354b4d94e50d2691936539506aa4651d4367f3b2124893d8e8955c9fe9912a508d928642ab0a184a5a2e99abd) (k 7 19 0x12123a5e9c48ca5a8ea144a8ff90a6431cd94cc418ca3e8e8c256682588992c495316433923287a1a829392864296a3b8924282a5a8edfc8ca1a87a3a269b28197b7509726642828974fd338ca3b6b0933648563919365219fa66818ac99b190caa498a6c9432143440e771dabd8466a6a82a4299a5a4ee3b4329e555034fe764850953ccd828b93fd324657b2f))) (br 141 (k 7 14 0x1326f27c39932a71764f9324bcb13fcdc47d2a4d94e4ed2655827976954cb1c50a42971322393e364696394e4b97431c914dd0f9d94b1bd36398ab8936393e4bb84912324a9430927b1d4c99c4f8b124d8e1ccbd53870a7a6b2727fa132f142954c9c470a3a514ff8f9211c25d654b1348915152f1cc9b2c51d6c9265ea3c25d9a255855e561314a18484ccf5258e9194951d6389b31dfe85) (k 8 16 0x2bc932f4954351f4b42563299a6a86a5b4b5641c6a25c9c286c1463a3a21b3b4748f57919254c5708af215ff210d22697a485095d8bb1cc979f89fb0c73638c799822d33509225ec651f48450a3e90c24ff27e999fe86c4d3242cbc48489cbd33432769e96b1febb90a5e4a9338996b15e4723e25f21525397f8ab2663a9db1c3fd4fd697652ed697a5d1342857a7644b0ae14751318e8e95e61a9e9da26853386398d6b162bb44c709228ea2699388bd2e255bfd1d4ed13063a66e14aa42358af29e26993d8b144ca0a5e9ba268e8d92f68a9c89b474b1152e15dd5c485134bdbca2a3ac718e5157b50d479095751e26af0e248a5e9095751e263fd2a58ccc909624ac3d1f25)))))
(br 159
(br 68
(k 6 11 0x8f2ac498e63d90624486ae556df04aa9cb52c5263fd567db1c2adbe4289d2d5aac309351cab30dbe6cabc5c986578952863a25e42cb)
(br 75
(k 7 18 0x32e56868b929ccb8ca7a578cb1c453997191218cd3c65caec6930cb8c8ee9585bb2cabb19cc65a0c3197641e0c96a3e1429320cbb32e335325ea791d4b50595c0c272954f632a2a9e8281726b1eeaeb094f4f4b98d8e69cadca72329caacb3a42cb848aca433946d6b8e850a9d9a1215bce4a7355fee3093538bb9795713)
(br 54 (k 8 16 0x5794e9323268a5b5340c5396a5c956e319a5da06718932acaf21a62aec8fc0e72b721a8fa42434a2a1266c85332432b4b49ba5b1d5bd0c1fc675d926172bb4790a6398619a8caed035bcbc336932d88f18c57a4ebe172bb2dcdea594b3d8bb2dd0681824c63af906a5a9c8f08384a3ab77189d172b12bd862547d2e4a10e3a3b0e4759c4a972b729cc755b7c212b7334e14987f97281add574dd564750d4657624d8e2065ea9c831fc9323cc771c6ca4a5a9aa1a2bf0d16e8ea5ad1908b933632d51c699a065d8ab2ecee254c32ed674f66e1ccb930d032ed6e33885244a3c855ecb) (br 40 (k 7 15 0x10344ce31263f8e6419c657986b395c6f99657a8e67196771aa8dcdc24c2523cab2bc37ab96111eaf30cff33642484df2bd0348a8a6cadc57956c71c60ae53b7d1b5591e7d9262972f1dc89926a9a66df46d7621e9da4cfb2ad8e156d5578388c51cc712e6c29cc248cabc86bfccd5b87719cb72bd967b) (br 33 (k 6 13 0x2acc7272476862ac93abadc499c63f95663c6c0cea393a58a3d766a9c65bcbc24c4759cb731d5641947a5b7c55b2c71976498735598e6595724cd537ccb57a267b) (br 26 (k 7 18 0x3391d3356e3baecdf09d849fe5cb8c6faac55b0c50956cb08eade869c9aa65abcc70c3b7c8f46c8352d375d9266a9f637c77558ab215c62e4e33ecbd21ea59767da9cb12ad8e3548537d5e25a8ca1a7517266c1439972ab2f56e384b92bd967b) (br 19 (k 7 13 0x40c2d91e37a96175672dcc755b7cb398e2acbd5b9672ded3430952349d2c56f3909320d035798663b544153b2f56f2f15663c6c2de4297b2c38c81ce4828363a97b434bd6e29cb12acc738e3644caf1bcab52dbe0e33aadc89aadaa2dcab2bd967b) (br 12 (k 7 14 0x28e9b98eab19cfb30cbb32c55a0661adc32c4b2ecc35b9dc89a067d98665abc338ee12a58a0a5b2ad6e931c6479f62ad33638c743cfb49897a6444d2bc3a9655b7c4f4d1a1c6d76156d537d5e40c9d956e34cc935b8ab2bd967b) (br 61 (k 8 18 0x8337c8f0bd5ba4cfb0b7818c6418ff71aac9b90f2f49d2dcb14ed267d956c72a68190637e56bb1be6aabc3b8ce5b95ecb1be97c4c5591e7d9261629da4cfb2ad8e106df4bd1b5d8df5784e61266c1471aac66af56e1dc672dcaf658c3aed4b23cfb38caf354ab89e842ad4b6f871a06a72ecab8d9aa38cc797866c1471aac82a5a66af56e2dd37658bb52cfb38caf354ab898e305729dbe8daac8f3ec930bd84a767fa3a66adc29cbd274b72c53b499f655b1ca9a063350695aec9c9aaaf156a09f69b95ecb15e6a9f655c4f7bd91c61bc832a6ab52dbe2f686465655153d4850d4763638cc723cb717abb20d4b3ee5e465454750d6a855c24e12e4af65e14a290324d3350d136a4ee175392092141489c36c220c7324d3344e7a17b8720d0f4dcab71913415a369) (k 8 15 0xe331c6ca0640eaeb705baaeae23aab48a8a63b7c8ca7228642d5126719be5598f1b16e6f9c661cbc90a7a97b2c6f95e2acee1dc6e38c8e32cce4152d25e8dc854530e3b91e558df573656e32c61a06b715ece3551b9b8e363e848d8ee238cb3386f2ad45245213656e24d0311d1315ece46e6e63903242a298e2bc472aeaedf20663a423f9b3392429cb549b95663c6c6f9c661cbc9ea5ecbdef648182dd5757514c76f8c723ab7a1839c650d6a88f24ce337cab31e362aeb737ce330e5e4f52f65e142732147d1d5b91f44e8641539143214d52d2eb1d44dbe4850d44d2d6a849adc5ba6eab31e3637ce330e5e16ea3c853d4bd9769))))))))))
(br 173
(br 68
(k 7 16 0x37ccb4bc19b612c63a8fa5e9aa564755996a0b3918ea5a068d92287a0ad11615265a1332d9ea1a8eb8418431ab98e5a9228794f8d93b474cd9cc64296af2d455dbc4eccd579425a985be978a73fe36186af46d97211565a94257a26d9)
(br 54
(k 7 14 0xaf6591e7319647d8c47a2c3887d3550d2bd4e628b750a4c49c0c632122c572669fee309338dbf130ab27ccb2dc8e9c39f3988d9cf161c75743c5c8f2aab7d0332e761f665d0d7319a7319a9340d5e38dfe11f52d4e4fb7d2f899ecc3)
(br 47 (k 6 13 0x1aa479beaf38d1b27c39a9681a36b728671b1d2f32c40c935856e206af31daa2dcab8d8b72ac4b24dbe1233d16cd94850565a5e89a5cc3) (br 40 (k 7 15 0x9d6fa0612e1ea59f655a9c87a4c5393a5889d5e956c715951487ced727fadc40d6e50d531571340daa2adbeaf32c15ecb398cb23ec6458ab172b70b746d7239b1c5c98aaf498c62be0619a732ae436733b3fdc61c6df89a5cc3) (br 33 (k 6 13 0x2768297ab7136c71be4f98eab0936a91e899beaf15ebda06cb12d47d2b6f92b47c8fade7254d0337c9338c4aaacc76a89b12cff8d93b4747320a9340caf65a5e13edf26e2697) (br 26 (k 7 13 0x29d16479264db7cab14e7f9364293a5e9621cd4355b1c44c9340daa429beaf19a7f9039d9568297ab732c6287338c9340dbe126af31cab6a96b2075722e55b556e29cab2dc38d36c73fe362d4d9484af65884a4ccb9784db7e2697) (br 19 (k 7 13 0x2c28d91e7318d03038add723b94e50a4c4e56e26dbe47a36e315eabac67190549a06cb0b9335272f44c276e326cab6f8e340c8523e72a188198e719d46328671a26ab6a8ab3fe3646ce34dd4b979f61ccaf40d967b) (br 12 (k 7 16 0x3c93639dcc472750f52dbea72ac3ed4e4e93626d7a58956c709b40c932adaa2adbeaf087ced72ac95e669fe8eadccb11f4b5be17463b091e428df4c8e324c732bd036589ed85895d5352145c942998d90d19b192e5496a84eae45ca5457b1440aa26ca92466427d9c866a4e5e15e4db7e2697) (br 75 (k 8 19 0x9b0e665ac61d5c649a064d1219c90a659326a9e4399c68f1aa8d98c8daf6658d532d1b237833988f46ccbb1848ae4a132cab29cdf11b5cb1caf498ab26cabac33b3fdc61ff1b3191b4752d81e8437c6fce51b15ecb60ce6474cd2e74f62c734eda3277932bd263551b3191d334a4a1b4f2ae39cecff718952c50581f642c509415724f5554a87738d8a265424e61b690af38d0318eae283212432b4b5be4850d6a92d4de37851962e45c942cd49cbc24caf26dbf13) (k 6 11 0x17326d0f2274b6fa9cab1724859a7fa3ab70d52dd2f398c6a19c60e77326d0f49b1c81a26ab8d5a18752f4ab5b97352cab6fabccb))))))))))
(br 75 (br 194 (k 8 15 0x12f16e5395e6f9763d8dfb9a0c32cdf29e7697a562ecff136b74ad07632366596152cd546cdf41d4c668f25896125ea8a93191972bb188fcf54f2132fe1b661732f53f4654559524792c6a69323a416926caa284c0caaa1a9ea8a92aa24ed2b90a92e308f5da5f131be97a364750543490886ea224a1c48b12a49d2546fa3665a248d1965b976c2292e11455148466a85324f5214250a6a8aca5f2121a90943415264b69) (br 201 (k 7 14 0x1beab2368b32d8358c2acbb5c9125094e6586fa9cab2dccb3995e9316282a5f030cb1ce128e99a4d9fee31766fa5f130df4d95e5d8b14152f81863cdd4b58d2f60ce618a9294244cec73112af4990d14286a6c9ca26a64d53954521525c6484d9514df4be2769) (br 208 (k 8 17 0xa0a76a4c944de8270cf51f45ca0c6c628fa45d3b8ea8270ce52f27aa4cb49ca4a9792b0d25b051174767a50545a791b9b93d5065f09044a92831cc9338cb64796324ebf2125abc92d6f91e4265f130df25556658bb1ec6595e6fdcd06d194b4bd2b25683b188f46ccb1765395e6a9be0f33d2559683a98a7d5d8724244a331b43c5ad551e67ab38b92859a58d4c96a5697ecda3112959218cd8d264b50d4949da56969c31d23b098193b4ad2523c9d8b94ca0ab726c5b8b96f91eab276af8b94ca0ac70a18493648a3acb718bb4be2777) (br 215 (k 7 14 0x57c5bae68368c95a36a5a5e26c8941d8c959962369b4ac8941d4c5ca5643d123b8cd29ca132c9d99b2f8ca4c6591b4d9123fd1d42657031194157223a8fa569badca731c4a8f2cb8499a7fb8d1312fb98e647ec64ddfe2e676197394851255490d250d4d85da0c65c0c933b91f2ec5da0cafa6e979cc8691235572d1a4e7a43541544aaa3f0927647c85c6242df23c44cbe2769) (br 222 (k 8 17 0x2accb29ea585dadc8f29ccb2bcdfb9a0da325e958b74ad07631be8d91e658cb2ed07530a166a5e58a4243cf25dad6932c2979579c9b2475c24ae13032c2b8a4219b6109b21cb9053370249549484f241517b58488e70926cff47b8c6f9565da5f1324282a4a8692a24a96a1b41604b1384c5426f24b484b144ac950db0858c94c54344c99647c84d921ae14487d27297b85412c6921c3395849ea1282974475c248a64d55c84a99b252149921ad55093b4d54b425454be2769) (br 180 (k 7 15 0x354cb13da0ab31b40c9ea826ca932d062ac5813863aa0ce44f63b350cd314592f47d17aa1a09615c5419c951504a1a4c948d897a06730d23f0527aa5aaa16270cf63ea2a821c681c6ccb9ba6a2c73d97c245085da0c7324c4347d28702cb8c6e32db06479631cc93afc8427b575ac7b23e426ca8a4854b515096f9454265f13) (k 8 15 0x2bc6faaccb15e659763d8bb29ccb224af37ee68368c97a562dc9b4ac6d22507630793356e479be8d91b58d2b658b732c3daed075321e4f4894acf22e483224a1669622bcbb31c44a331b43ee6464aa9218ca1f73e192d18e8daa7192570fd987b32d2fd1897a561d196b5a242456e5394265c66c693176658cb3b84aadcab29ccb958b14153632ca72bd13030b694e3daae44ced364884ac65055c8b523c9ba561ac7bab8b19cadca711e6faac2860a4f52a3cb2e1212650a9d9a7fb8c4b5be5588f5da5f13))))))) (k 7 17 0x52ccd4bd9141466e049da6e2164a18adf46c429aa47aeb259c8d54bd1b9aa0ab1162a124492a0ad10af11eb192a5a82a1b5915631c9f314a12d4498e6af50d321436395e993d8aca267fc951e2b28f16ae315e61c343351d5396ac723aab6f853b0ccd9791d3fe362ae5856fa3abd1b65c844f50543559157216f91d485968db84a49135097a9796ad9))))))))
  · exact (br 96
(br 134 (k 7 18 0xa0a7299a6e4de224163e5162eaf09f544d9525392ae8ab914b20aa0a96af14157a1c9129642296229b93999a5e2034b504a52e6368bcec4e50358e3e99941406465253907248a2642c31b280a46535455053936642ff0a6a866cd2cfb908c337d2f88a0b13) (k 8 17 0xac93b5167ac2ae4a1272c50b9a098aa2d25131c160559504619323c90252ae67a1369ea56992948da49495c4794e4e2e10b332d725096ed92768998624745534e1102488ab448b232cf26cdb55a2b4ca38c89294e25253913961a26899e871d24ff5082ac8d245122acb2af1666f95ee114257bfd8b211be50a3e7d9666589bcec486734524287a6f595793d1e52d2654a2773523759247515145798e65cf452a5e52d2f9dcb57247ca59f665c845c9225292fa2cb46aa9f236188f95e5eb1ca111f2be7290b54c57fc0432d6f23d534dcc780891294e22bd5a508cb5648b93f395ca262829cae5211726fa427170c143ca2617ac32bd13449655354248d2d29234a72a2a5ae124513628a293996b0caf2960311))
(br 131
(k 8 18 0x4cb1c2cd724895e2e49b48caf6591b4b52b6f97a1795a65a9cacaab97aff2e4af6392b48dab0144c1ab2f4ad2d5295e5263a28ac52ecbd89c44599365395629596719220a550b555e1339db2c6a946b338d6723d724b4d58e8ab2bd3389905355be475765e84895e994749dae50163c644cd3f59d4b8c93b8da5e95891a6f39515334bc4acae0a25549464b18e94b59d2f516222aaa2c048ec458a5eb847094a4991327cff13eb929576449135796e4451d44c4393689abcb116297addaa28c954bd961765bc657ad9)
(br 89
(br 106 (k 7 17 0x2851d5453551450aa32d23a9e996194ad196712a4d9a8844ca59f8a999cbd895aca78879dc6d43192328693a5495a6cce4464e221d5a232248a23a8c2cc8493294e8710e9309330a954225aa2da46123aa94491d2bca56cc445093213250b5cc33fe5e1c67a1b48d1c4991398ca1e8893ca73fd0e2e4ff518bb0114b48e921d49312d1aa1aa51576ba26998ca222847130cff51602465b321) (br 81 (k 5 10 0x2e4a52643fc8f709125c95280b14bd1324697acb) (br 101 (k 7 14 0x5051124486a02476221015050f1b55d118c88daaf195265b592225c91d84a036723224cca44a8aa794f5289713cbb4cd576b9862731984cbc6b95e2bcc380a224ed515061246509445226c943210a8c65214ca82425224e4ad17471266020714ba82c0977190ba91c04968e280ce5733d0a12e55e2652e294b94b57663a0705) (br 86 (k 6 13 0xa91165784781b840fc54934931a4af43a26445414d5012a4bac535c235ae49aec47caf3fd32246128089140512c70bad9) (br 76 (k 7 19 0x709a4a12bc485334752dbf96d3391e09570a12690c49397884a3a7fc7c312bc97a4ed64852faba9a52d214be86424ff242489a4938d844a1d55435011748ca1a80a552188b1c46495284234591a888b9254934458e81aec14319426369ca22bd18e8da1e38451245014986281909244d2194914751310e48d3c8988b148697ad9) (k 6 14 0x31ca936423d8a5d9425e89111931495485c2a2912849c58e2ed0f6b9b31118a6c97a4450324cc72ecd92f51f1b))))))
(br 82
(br 108 (k 5 9 0x23cd512b96a8aa0d54659426ac6511224a69aab9) (br 106 (k 6 11 0x6e4f2aca92c0cf5510f2acb02a8a93450b91c6a24bc7944d424fcb7ccc9ec6e0254c64348f252d125461a296a18ca031109a3894580a7a87a5a0b2868e299134dab0a86a863321) (k 8 19 0x4bc2ee5e991c438a03112dc25e8db024492f50ced1d8c886a84914644d226222a2a0aea8eaab1915546543494f489848a0933aac24a18af4cceca0ab210d149da8b118084be33510bb41632a110938892a6d04425054352d4cc0572cb1112030951596bd11d1494660a51a7b09405965eb8c88b84225598089da8b01659727097adf0a925a44a3e5e95e50a6425d965d9c6025c91b25a90b2c99906bbade32242df7092325696d6491a872f17644a1eb144d2188b5c39aba8196e2bd962e5460a938b3ac4c050d2e5be2e4812a4892c492a690146622c3)))
(br 75
(br 106 (k 6 11 0xd9284a90b1348aaacabc80d1491091a249980a5a1a64210e2e9cc8354d238cb5c9089ca1e329ec7414699226026c952ff25ea2a36868874bc50a8e32a48ad2a428d330106543a06722b2cb2adb2b9) (k 8 18 0x1fe1cd22b729c2456e56abc24e122646b254712b50e7f936c7021d1b498e67d9c69923d8e57ae4126399569923d8e51b84499722e546485c60c5465c29338c9b2e58edf0a312d8a46ca32b57234936bb2f4285114055e4068a146994848ca863a10ea1142511649b25413cb72f4875092a6910e4d9c45092a810712863282a24264ad224718ca82aaa46124bc4f41444a8c478e2508cc5709980942a092244a4c464ba829464aa04aaa7e2254681a460d6c712bbb8e73f46d268727254502206122b68245d2d48d1b8086b2b49521d22ab5cb2c116419768f19e22156399165d9068f8d83154257a2c89906bb48c3b95eab4c89f235132ac9b2ed5a2ad1320dbe10e4aaa6730ab39d8c4323646c6621c8c8365b5c136a32b499445765784aa4251aad2f15a991469093f438e693658bb5b97ad9))
(br 145
(br 40 (k 6 13 0x1112266b98749504314d5619aea9142b1223390c753d864e5fe155ae48c044f63a828ff35d4f80a82a4ae4242ad445861724eb0c67518ad55a362e5be5e9ae22cab63b846b97ad9) (br 68 (k 6 14 0x28418f452431da49492f581bc95a488d7354c32461b111ae4acbd2b623390d744cd54c95250c64d909eada7faea82dc6726ca9248ae4639aa29687e0488a44b95b5ae30caf2e69e355ff01) (br 26 (k 7 14 0x32c6197a6c98a659dc314cb3b8dc6599c559c68d9973718665d9c4bd1161887b0dbe5ea1c549564f95e419427d93665b5c8089326cab70972c71326c8d2508889865e9af01314a1465c21966b9aa709b3192863aa28874dcd731d726d) (br 19 (k 7 13 0xd932c719be36596770e337ccb3be9c6193e5e9b26599c4bc58972df315865e9b2870ad32d4b5789f2bccb285be8da1ed71966bd9c619966bcdc2adc22ace358972c71494051970870cb50d4643b197013557235562509b26d) (k 8 19 0x88b0caf26ce32f4d53646cb2c61956719be5e8b948511244a1659b34715e658d932e8e371b26599c978b92c5be28cab46d8a5e9b28709b709565c9aa6c9c68d9973718665d9c5593e579067d8d54d8df65b5c46522255624bd1b13a55b7dc25cb1c5894235d13474a18c941285721466aae6022331146c8c942df186b397a33a8c254b96394299709b26d19638cdf2f4d932cee1c66f97a6c8e3659df4e354cb9bace15ac3186df2f4d943891475450ab6fb84b92c58e23cab27caf3ec6aa6ccb6b851b0ce326461b7cbd142cb364d513280a2258b1c355567d9364452159ca165b5cda19)))))
(br 159 (br 40 (k 6 11 0x1015250d2e4509025cb14bd1428e972cb17270a22c32029096288b54d9222848915c8cb2f4d5809b289) (br 33 (k 6 11 0x419aab118a8c92ae1364518874a93ab91965c97aa10c32acaf629be5e8c36a9b21dd4759d37659092e4b137d8e89) (k 8 18 0x37d2a933ece329c2bd422adc2c52e42e58abb2f4848d25794211f4ad2d80a64a15cb2c589515cb544a9c25cb0c5cb64146c32acaf62888a4258972c36f94e28ce32acc36a97a25e6a9cc49ce54b132809726137d8e4442ad1ebc8c78f8b250c64fb27a50cdd962f5b2891267d9c6538ab38d8a5c9135d97a284b9658e12e5862e5112c5aa2edb231cfb38c888e2499aa47b0c2ad7284986cb1326f93d65abc6c99623a8ca74486431495404d5588c3146d55c8c72ecbd172c3708b96c870b14b932cbd50888b151b37ca70c36fa02b92f423caf619267d956c718e58a02d511957cc75c942849f6444a19bb2cd94489c29cd55885940471196954c8d51c46ad454130d7230c950e240b15c232cbd508b96c911284a922661c646294e5e99663c245e9be7f9ab0111940a02b93651235))) (br 173 (k 7 14 0x187115053d1b30d1b2869c2a13149ea6a86ae42ad8a1625cb0dbe5e845a069bb0cab6a8ab26d131bec36b91b1565cb7d03658579ff01464b94258e21e96a2e8dc0435d1b32e0250c8465a370929286c44425965e8df3558f19b78c0a8a48c04659ae63c24a121b11202488d2b94e90523687a5b011aa89987192024894262c8455a3e4da971130881b2cbd35db289) (k 8 18 0x12d414c54367225b39c0ae4a917aa1245492c46fa364e5756594646d196ac0446672509192846b95e8eb2d332111b39b0281a97093649ba268da3a90a321471944d434065b1112b88a8250a6a968d9a4a7a444a10eea795e7fb661a222e1628e1142a0c25722c5092a4d920aaca9284ae4a4a1b114492113d90ac50929250b844ab64b9152849b25ca244e445414b46f9c26ca853d16288b14589b30d27286ae4526225095224349285794f6126c90542572891a838c846ba850938486b6484ae45895232cc7849b22057289218b91b30d4f4c5272589526ca1225a815ca24a34d)))))))))
  · exact (br 85
(br 144
(br 96 (br 137 (k 6 11 0x22f6f2143454e8baec6ca5c07bab95d5e1b262abe2e2bd0e14abb1cd3f538709b3570ac7b28d2f4b12e8b94efb1aabba8723) (k 8 17 0x1490e479364638df60ce6364d55990652dc618e8d9be7320c6fb8cf268813542358fac5a1a7d9cc6899686d0c8352cec9f18a479a222449276993e84c9b2b725c87286c7b68833648f5293b2652250ce320c284c55e543a58fbb4abe878c5a0a0b4fac94316eab92e63d24290e4638e66fa96891773924a86b668aaf25aa58d11be9690a659467923d0e09f4759cae12d4f50544936529a232d5a57ab842ab4216ae6fa6c42acd8e2153952c42b1c732ed4ec327e25d1e1667d8b2631e495939a3a3cbb9284b6b2a0a9250673253e844d0c44d25251774f18e5dcad8a1123e94b7d46d459e93b50d3f4f52314efb414a4ad3418688522465a235928282ce4493655ae12729a8a6d24794e4d9a08a3c954924aa69432b3665a30cbb1b33f29d4f284b74edf646e46ff)) (br 98 (k 8 14 0x590ad344952ca02612c40f656aec852c8579166590a5936a46a12042152570a926893b24d621cc871471347542792569ea4aa48af1464795b49584595894188a0227f415346d48da33911db48f230d1a494c4a929ea4b2d27accaf2a4c8cfb22257d2dc211eaf0d720a154252d1b4944e63aa31469ca3da28902f92ea585f91a1ec712ebb116b3708a58c242a24bb296971a247c8dae52d3f2eca338e262dd1b495fe990a14ee365692b8896e2b49746ebe658b12868309) (br 97 (k 7 15 0x12a8524a80b7ca3070962851dccb44512444cb91888ac5198a8e132d66ad15a889466595e9d23232cad1e49180a940ee43a243b9e51910e3bce54623e4a14a774455a51c571dd3f15e51d5d6765b442b515232a5245a2d5) (br 101 (k 7 17 0x9f9cc85638d94b9bea527e9194a465236c9aa0a5536de6fac6c19ccb7aaeb1d0c8338e76af0d92854a488a49b2a53555f4504eb658e364d5274e648d1b4b95e489414b62212ea5808af1cd4212324d4280a95bed71a286a7aa0a5a18e91b45f71d13d2544cc342692b195293a0fedf27e9728d5a2bc43a8ca18d6c746da2e127ea4a7a27a9fa963250d174ae0b09) (br 104 (k 7 16 0x3994a3da2a5047b9cabc4c926d91e452c6c2bce6419268b23a4894aa3091926999c9159284c93a2654b435843dcad258887324d3b58d5925b1d6a88ab5c91294ff5694324d6e3842663aa521c911414f4fb8eabd46c727c2644e942a323cd5578a3718af1e51b10e49912c76bac4296af9f6a7a7296d65ae7f95957857d2d41b69c215a58932e1474ff16eaf9f83eb02d73fd132831d3862abb) (k 8 16 0x13229966a5070a8680a14a38d82993693215be5b90d2552b88889122a72544ab7ca3588aba7677089489324ae13112155ac70e6499665095e4e9322b54a24a9f8f286a64b129427479295ae294871ce764d92346dfe46612ad28686a3292a558ed90936b95e6c893809225889f9664b54a47a85012456ed527c2dc24d4a8aab54225aa188a12808ad1fe57a3b1525d3f0795851328cfb5692a8ca95b208f4ba2ad7222af588a6ad252a2ad7708ad2c5be1fe6b8ee2b49552b64e12c58ebb))))))
(br 130
(k 8 16 0x1bf01384a1b4430507708e130497405963058e20f2d55d0343da2384d16b861a9463a1f5b4fe132b212608c19ca92688a15e4b93045469e6bb466a524d11724dda2e196c5425a58a77072b5a24b5826ba5684c4d0d0af285966fa0237d13609520d796a2b514ada3172ea8395237d072f69232d078086598e60b854535e73231ae9b93545431eaf3754596919be4dcc74ecdf2f4cb4f52383855ca365a7eb92ccb72ecc331cbd2a67319)
(br 137
(br 132 (k 0 0 0x0) (br 162 (k 6 16 0x5854b2eca55c93659942a1b04d517725143609ab354351d053cb3629b26ad2e4a9f9699da3a6b861c95553165b11) (k 8 19 0x1ae4ed193562e838619824bd84839822d92f8d26c85abb0eaf117aba0e4392ea30a99b28ba77576094a146e125c70b069a2aec1a193b29b5350e2207d526aed14660e50d35c3aec0a75d95e91d25829a8d135e9aa194d88949465116ad8c1a2aa98b11222d922260b865a444e19daa29ea1a11141d7671cb65625b11355078ea6a0d1609ab2d4d5f6186d51a2599c25ec1e333f26a5d888b54c12327096c734fc838e160aec97111386ae4be7c708e64ba44346a2a4a3270a8c2bc97609aad996d2c179a1d5d4b1865dd25699691d7da4650c60a5757494d56c8929832d48dc22c2baae4d1257251a25da4a599c25ec1e3315)))
(br 88
(br 145
(k 7 13 0x344c1524a4c94525c34514928ad992d053d1ae708d7514d927ae192ce46ca2a48a8b350a4a06c331dc224a83d24a15cd0368859b1db31d0a1525c26cc346197270a82a48ff35ca5b84b99c8e19f892a7254972bd2863681c045158a6c9aa68ac66391b28b0f37dae5b4c71dd3711e6fa874535d860a1579366bb44c51675d48dd38a9438de15246d046fd0b0e3b11)
(br 125 (k 5 8 0xb39cc951743468c7435cff6c9862b4d568983152569ea1b3f) (br 165 (k 7 15 0x344a08306033b9ea72848385b281ce62a9ac6d110974dd3b0a3629b25d9aa63d155e2bcb337cd5304c74392250cc737cbb142b37083f0ee57d0c5d2145328cdf6191525c3658e4bacdaf250c5304d13655e439224d9be20dae3661317) (br 135 (k 6 10 0x12b27695c248d9a33518a60aa2689b31704b922d742657111113566e354df50d499d91b37cd59ec74344e195a3a9ac54629434dd4f61a8a29f11364d16b86cb049bc549770a3b25) (br 170 (k 5 10 0x928bd20d439bc6c2b34346e4a9f8c746e6f1527e84a0e92a2b2b24a80cd517) (br 175 (k 6 12 0x9bc750143435cdf364d5344bb8ec4420f1d9ba1b15166a6a065654f54e2a25cc72ecb7c55039bc9421c9b4764a9fa762ccc79bc6d17) (br 180 (k 6 12 0x1b31d3444e66f011376b90e48a120c74fd1b9bb14952863b1126e5066b151578d939a18acaa73947551177454551b9bc9517) (br 185 (k 6 12 0x50d0d55d074f453636a8a069cc9430cff1c31b92c541834953cd18aa4a80cd483c7483a9b2b06cd14bba0f394564a84a2207f5764d0731e562ee3a5dc5da0c47acd038dcdd17) (k 8 17 0x4e459b06a1c6d154751727e41aa681925619c6791078e9398da2a4e64a8b93957535d2925524a9ce567e6a3457a068dab25dacea12728093d848df8e89fa0f1d4e6229a89aab4954e5854362a1b254b051b2369ed3460e36a8c1c50c59286b3155248ace64a2733f4954d305074f657410566871554d4540e4a84a229e9078e883c948ecf5358d8c141e561b29ca2a81c951120663cac639b25dc7517177a196681c6e6f91117ac91db3a7a5c5035e597206d112e83982bbc891140cd93c8a3c45033651a40d1b35c83aed422069ca7a9ac6d1127ec2a2a839bf1d20e53636a1a8f2518283cae83871418e94d84a1a15e48cfd09516221aa60cdd0d8a93f56d3d11e418d72468681cde361b3452071b18259a0f39454a6b0aaca0e818c0b6450d662a56673415264b7d)))))))))
(br 158
(br 132 (k 6 13 0xb9b0aa21ae59ae63270919569354752ba0b2c8cabea591b9ba1e8ba56bd2ec8ea325795a1af195eb1c506562a63ac32aa18e519171b5552b708a94ae82c5) (br 140 (k 7 11 0x9ab7c344e18ea6b5718f0718648cb3345ae2e4812a45e67e91b463a2b55352d3731dc33915737e762cdae346b24e4df495c32d1aa9289756dbf0f0b9659665e9766f9aa638b32f4ad2e4bb176d17096910ea517ab317a65c8daf1b) (k 8 17 0x2a240cb50d082a492346cc35c8b92a491268b22e47923c81264913282a6376152512147612468dce58a4e5492b289244952649ca82ad2a64a4e5492725dcdcfb504912a63a18f375854b206a0a372317254c761ae128a37d43091acaaf1b48cac953259694f0f2e115762966564b96192346cb8c9559605c32d9c9591733b3142b279524a96195e70c96829a8a2c8d3945e1ac1082304aaac9227097955465a869ca4692b0c52a46d727292b8460996a091270cee5a9a8511e5418eb44386064dcc73057aaa926659032774b9291ba09f617a609a33b17b255261e9a8d126e839fea9a831b5242a6a0a6f1b50dae37e76a2c3d3f968c71a326d96618bd63b8417a96da5378da1e43d47c0939b6b5c8d9559f94987d3c6397268986ff9194110796a8291d0c70bec4ecff96e76562bc8524cbd32e2f01)))
(br 165
(br 81
(k 7 13 0x292d9424354c3a7b4461a12385099cc650d445450ff425039cc6c52a1286a3317286a28c725dc24054941ce37fcb47fb76a79be59d0d27296b854553eb635870a1ea2b1e8641c8c62a8a12a5329fbb1ac8350dc22547d2b4c51dc11a1d8725)
(br 74
(k 7 13 0x42488a12a08c78cc6c889fe848b320ec4aeea9d550d8cce46b987152331715e31d0e3e922345016b883966c5708b4a24b345587250df46ec66b9414fe9e435ff231665d9be6c98a63ac661901365ae2ddff2d)
(br 53 (k 8 15 0x41c88a869fa121a263ced3f5763253e831b0c780a22848d5344c331e33390df355078ccd46aa0e4e6362844ca0f191fe63aa68db466b151399b9a2344d9b3aae838c528b0150c6f98e39966a1c1e22a48acae4a13462a31cd71bee130e332d10fbf9113d887b5e3625cd76fa862f4b346cdf83c8c609a241d8a5e881abcdf0b34db1e76304b331d22504a1404d917a91a283198a39966a1b1cd17088348cb36b8608ba42b1caf40c4d9066bb7d872512e5798a31906a19bf17) (br 46 (k 7 15 0xd531cc30df355726198e464655e98a4d14e30d6662cfc619aa6298f5515a608f64956e247394b53f83b441c69ba767d244aaa875951586628d9405ae2f4c5305c24b491a2f0d21b195c90d7f8c33161279) (br 39 (k 7 14 0x315093d98711186d507b6894ac11826adfc42a22628b3639aa60c6c2e4912f4d7304c731566b19253460671adc6098edf112385a25257226ca7186d11aab9aa88911644ae686364d1384bb2f5426253949485354992ddae2ec9cae4c748e1a214c1264b74258a79) (br 32 (k 7 14 0x22284a329fa831b18e8cce44e6333526a86a33231aa31cd530636839bf2d0c53464644a0e60c9444a0e609071727248d3b889399ba6a37c9cc6d11968c72b280a826c9239cb84910e1bca86aa98ac310137e46d792a2e35cb930e3246d114661279) (br 25 (k 7 13 0x41c6c98f391078ccd425cc131d66c1ac641a071b232bda8a638836ccb4618c730c9a384c3aa8d7385a32545c444a2c253f465418d8c721b199c9199a861cd62a35e2e344e12731b1c261c64a2c451796850d8e439bee12feabaaaa19be62b0c3862a4bb5e4a79) (br 18 (k 7 16 0x1af1b5352544420ca56ba2271add0737c38d7259b54c512240b1cc325a9aa2e92b04298e35ba0ed118e1a262adcbb37d723652337cc7528d92dcdf354992a4b94e4d11be6ac05ae2651141cdf18ac17092d4050d7f88cab4aba86c12228cb7d864d4d737cc33161279) (br 11 (k 7 14 0xc737cd530c6198e2f4c331cc5d6901446ea4d152408b92f4c5112c331d7526e041f4a92b572369035520671a2e31e5a4b646a51aa3d90338d6e48e0ed111126e88c2519506364450931d199c8c39a861cd62a344e12731b1c661c6461c465a25b5358d438b8c718e6fb84a1a9a8aaaa62b0ca1986d79284bb5cdf38c6fb0e4679) (k 8 18 0xda6c98f3920e41e33350e188a128a9555763231e8240e7e4fcc79c8bd37cd531cc541cc19ac6c245453fe0e4e602a4863acd6320ce330e332d1825569a31c85306364b5be3460f2318631cc530c62dd49a30c6398662aea4dc08d72bcd531cc530eaa2dd0768c946895e37d07170c7304d950d1126e88c253f27eaec65418d8bd424c72aa6ba1b199c861c666a1aa84987358a842943492f4d940c37d87119193517b398b8a1a0ed12725cd55851729cc04aca8b491ae61c644e636a4a2ec5968d9344c70d1639bee10a1adcbb8a92ed715a4290f31d5750d822b4d76fb0e4a79))))))))))
(br 172
(br 81
(k 8 17 0x50a13415a52b3ed0118670c450d186848cb37cd5446571945c285359f883cae82b4a1e7dc748cc6c838c331e2a30e1e365157d91b8cc948e8d142449364a923a95ae4c1a0ce41ff6340eee31ebe8383b92e5b8e163cad07444889b29cc7483c667e1c652ac3191724894aa29c21b9c661caeae31e1e1c32ba9903544cba0e8ca737710e959c62bd1dd196e8390c8c8d138d1941c9a5263a819bc8caaa62b1e8e1a292d4539465458ba372d)
(br 74
(k 8 15 0x27ea8c44fb2830912b6ae7e84c647dc551718e6c98a689c2808e1869728cc6c2867ea0a068a9f60d15a622a0cfd5d2225cc6c6294a8cc266f1d21218f19575093269fabb1143488a134d8d8a0aae9baa3113ed092131995a2f3b1b280a3231ce1344c387aa24dd4136606364e14662b2521a849575ed698ea56504d992a2a8b91b454d95ed6945eaa475f7390adb44c50c395d55071ae61c9622a086b95e83a7e61a3ad19c9415e5555c8c72cc1edaebb2bcb93fdb212ecb37cd12ec68b1c6a9966fb0e332d)
(br 53
(k 7 15 0x1833f4ed2b43cff45d1b12d2bdbe6591ec315e879be23d868315e6291e658b7639bed1a4c46cfe4fd2e294b7354d93058e304c387acc4ad4f6fa1e9bb8c599b2479be65a37031634b897bd8b63992d4dd1935e361ae68adcc111ec3878a5314539a262a02c12dca1af67b638cb30cc725ac16f892b2c538eec33160679)
(br 46
(k 7 12 0x30cdf2bd0306524572244895698a4d115a0a1e7dad22a6321f51996cfc2446d5cd541b47b9fa9a32d1260a0ed12066f8c557a3c34484b655a5c5392728cb44e1233015c8a19aed1384d94e883b44d94c8d530d5238509197415258a2932d4558279)
(br 39
(k 8 18 0x18e7b2c69f94c62c6c489b2719a2116b358dae6398ab709139891274fe4b87364c5b58ce330d5e4dd4f4ae062758ecb32e629019f8c56894ac11966198e60b7c244d981a1e6f94745d37579528f2724dd2b4e6225053986a6a5063a3054d92a2a8b89ca03374ed25425352131d45517b4863cdd2b474a0c951545ebe4ad354951545eaa1a2b7304c730e1e495174e50d4fd15475f63145c98b55115709ae7f9872528349968d53446aae468aecc730e3279)
(br 32 (k 8 18 0x96b04a541c468c7555194b60e4491d4b54a1ab253ed2d609843994a32d06819071c2c1294c22d0c731512a691d4b54a4b4fb60a0f7f1ae37d1b1be87a375321fd330e6fa3687a7e19ecc6fa1e9fe4c87a7f833986f94e3f93f531be538fe4fe0cc6475394d52b494cba190643d41819ec8ea4a8c916305be3047787b8c6c982629be65c5c629aeaa9be5798e18a89306c62c6af37d0f418df32cad23cc16191b4751943c314c18da2cc7598df1a30f7188dcdd3526eaac951d29292cb452d060687) (br 25 (k 7 15 0x8946509364b92b49d2a43e8ca3a88b1fd42469526295a4d1426c952405833f142549b21aa7d194ad5c8db551ae6598e4b582a50c71fe7e87a06d105b579528f17284862495b22e4e337cd532d0931542b88d932cbb132c730e224dd353ed0f4448da7f1945d258085ca069cd355b4fd076884bb2cd11b268aecc725a92b14c3708fb43c969b28abfc88a2a96b0c80ae4a524a62b858279) (br 18 (k 8 18 0x4450d4d48da73254751721a9aa2e92a8488a7284a1a9a9076164a4d62a494df2de3b412723664a88a129aa3a8aa2f691099ba72959418e8e392a2a8bd7c505679ba4a9ca6a95a2e8ad546a9a26091d4d53b618d11f5014d5254758f0f22a8ebec4753b4d67e9286b98f3b4dd358da124d62b19292356322e6aa1f481a648d928b962cb420e3695a3a46d252bd42445394250d4d462c7483c949ac56824e5114249bc953547515b4883c951b0c78da3a95cdebe27292c6d3524b2b456aa8b859c953523711425154761e555491f4a6a7283b45253165a0fe2d92e6f95ecb14254b54c331c83b463216e6891f0f32d392323d91e56a573f31df687) (br 11 (k 7 17 0x30c9d37caf40c1d4ad5c942629524d0c5449b24e97254943811198da2e8aa3a958a13047d96a94315426c87d5c8db5515287a06d123c3fcc335cd921ee192a2286a2a3451196a3a2247d94996b0496a9507bf863a1e730e76340c7da4c52a0f7f168bb18764d8363a36879cc63aaa7da1f4318a65977033d8971870f718cb314d13062e79) (br 67 (k 8 16 0x81a7260a0f2b257354552513941e4b3b2768ea4a9ac6cbcace2072b46ec251cc737d0346e4a344e1366932d20e95a6a92a2a4e4e13665a8bd5471986272a29b3254d52b818819872b4d50d4767e25c304d9296e67310c5360c6096f0310339a0e364b4b330d8f3718e3446fd265a8092b9aa1251e2a8ba3a16f3745d2b53e4a29eb31cc8360d638dc3c58551405721fc5b21a719669737caf658832cdae454b3618af22d0f495a2354e13458f190b723e1e9c99630d8e32c7b23e7efb) (br 179 (k 6 13 0x87c950d45d1d3ed154644550792a334123665cfc8da069fcec554c59baf2364d192a0ea48c730e332d1195ca3a7f98735) (br 193 (k 6 16 0x384a95066f0d16f9baaeafa7f11424a2cac8dcd436636bdaae6fa06b1c9484a071d454608a76198f0f3ec9a8c39fa1e286128ac648ca923fcc39294946525bc8d12e6aa7d98b2d) (k 8 18 0x4ad2538441e4b3b1398ea4a50e37371019b93940cc392a769a9378ea2b7345c35cc392a6a4263a8ada495a7e30ce39bd7c6a9c6689821f4936392b40d3b61c3c92a6a9ca7e8ba1a8aa3afb20e3ecd79298a5cab641d25316f2a4cb44b9764ec9b49863977533985dd4cc6d19065ed5742515b99c661c641cc8340e6e1b3378ea769a9094451d57e568aa2e4253545d154761e32df64fd094551b4ed358c8bc9f683b44c55246a9331996e7c68a4a6098e6191127283c94a1c6c48c75179b915475f641c6bc94c52e55b5e549968a9c44cb2846320c9da7e9338cc38c92b4e50d4d5170d99bc7515196fb0fb41d796898aa4cb432ea6419c661c673fd7)))))))))))))
(br 179
(br 81 (k 6 15 0x38545475073fe5b4755d1b53c1a2c723a7fadd0796a1e8bd0c92a3a8cd04525418e919709867fcfc8ca1e80a2e2828cb448cb663aa29fe61cd470a3aa3a0e464e1639fe21d4331d8723) (br 60 (k 6 10 0x12353d3b0f671c3c4d5965bcfc32e4661b1c4ee4a9ab7d070ff809825c901709b24fe329ac6c24b1d152c3889726c91b7092d45d258093b4b63295) (br 53 (k 6 10 0x9743c8c8b632d8358cff1b1234dd256591e8dc0c2e54996a3287b7c8d8c559986c70b98784311c8729e062dd2e6f98e95) (br 46 (k 6 11 0x70aa4a6a5a80a24809c2b9172d91c25c9871918a5c91b8c91b40f2e14f88c8d1b187199f8a95248ca92a09c2b9aa84dd965bc0c8b31d0f41da217254c3d0337c5ba151e87) (br 39 (k 7 10 0x48c7f1b2449730314f4de22929ab0f26e9db1c92a6adf12d496026c896a24d98894f8cc6c9ba3a4451da1a82207371b28aa074151e4a46d039d8d75051136519222449973b2225c8df8ca831d3fe5a95) (br 32 (k 6 12 0x1234651746d3b494344839da3a7fcb41661988661cfcfe20e3611959c6d1625a92b2cb746e062156330d8e30e41cb541465be87) (k 8 15 0x8198ecb23cdf21e91dfc8791e6fc950722220e331b202709a2284d16c91b5c92d203374551748d254d51243c83cfd1529f1b8ceb4a491b475254ed35b493baa8d952535469254768246d3b8cdd431d0791a2e8d881d1d1746e5a40d0f46c8f9b91b9ae4443d154664626f4d466368b9414de3a222499426cc3cbb40d1b9288cc6d039d8506c6d7464809a26c88988a8265cec5c8d18ca831d202ff96a544551991a368b89340e3a51e4a46d039d823aca65cecc318aa0c74ff9688ab04d118e45a1e81a36d923a8ba468dae48ba3691aa46f9aa6898e61c650e251c6818c79bab61867fcb46fc75359fa9e40e768b89ba7e86c04d94449f907198d94340d1b4fc8da073b27632dae345515063a7fcb52a33)))))))
(br 186 (br 67 (k 7 12 0xa92e4fb43d091726ca13550c5549394ad015ca126cd04689b28d27653d5d8da4a91a5641e8243d1b9b868cecd99fc64425453fe56a3a2e8ea36237415a4fb18684c666a51d1b92865ae4a92f486b04d915ac717254b1646a3) (br 60 (k 7 14 0x1194469e84a8a7fcad171ff1b4747da368ba3a30e3335139709fe61c944ba8e638c746e0f2313b88a121a31142515a09234dc9d9c284da55d8c919424b9435698e903928c3a7e6f97646523cf96c4b93a5d9b470a1280a22c722281a8e7295) (br 53 (k 7 11 0x28b6355d3f22a8ea4b415a55523a92c3c4d67e8da4a95a2f1911b43cee0b9a7b2d2e83c8c46d1d496d2314b936501919f64e50d247114049cc2484a2e86a4a15aa854922d121280ae491a4ad9a08e12a4d1424d94688da4b3b4ad234e463cdc65aae6ccfe3295) (br 46 (k 7 13 0x1392c2a8a3a92da488a13a5122344e1165698e9b25ca13412125cd5468a126ca34618c35c8d9709695753943e3a84c648aa7e2132b4451b47525a0aaa4752587947196971c28eb1d079186c996b1ae4c33843ec2632a3) (br 39 (k 7 13 0x344c51223aae4316468ca248ba0c9c89bc6d235451d496d24356140525be93748d174ac426568da4715496aa3650946895c25014545cc75234968222f39495234ac86cdc8aa47411a25d9866ccfe3295) (br 32 (k 6 11 0x445174249ba47194348ca131d1415551918a65c8cb62e489368d1639b33918391a0f252128ca2e504fb43e3a8d9199a8c192886a3b4712a6295ac741e46a3) (k 8 14 0x1094e492a476910995a469286d4942b551b284a34958d99cc649c92347525b489c946fa314b94253924ad9a091d4951a27e9ba1f3b24741494639b3398ceec2333b8d8d13ec68d055d8e9154750127e84a2b1995888a32cb3164646d2b50d3b92e0c13b8ccdc68c7483c8c83cae8227eb6a1319455174ad23a891d28230e329196c6893a6a98a6d088b450d8e9c284b1cd99c9114050d4269b9f084d06028a9f64ae328b8a1d04fb43e3a2dcc7466365050f4664a0d18aa3692a3a84d056923afb0d98ea1261c666a18ae1204958ef470a2ae4e1475969712a5698ac71be8dc1e46a314d9b93ba0870cde328b93f173418e89baaa8b8c38c96ca0aaa7da2e8c9b4c736672119528fb11222a0c251d4065623687b851d1f64a29e84a8a7fcad171f687c751b10770a3a619ff250d130682345f68ccd54633))))))) (k 7 15 0x84a6a83863d050780a2b2b3eca0ad287c749fa571946c6ca2218b072226c98ac71a28cddc8da1e3a2226cc755e46ec62bc4ad49628faaaa32c72368725dc223abbd5cbbb0f3f4acc721d8650d074fd1b7fcb44b96ea9a0eaba36237772de8725080d0d1946eeecb9be32d2e504d9464a1b84435c2af514ff63a0f23))))))))))
(br 130
(br 104
(br 131 (k 6 11 0x26a9bc644dcb923e3291a27334ac99a6a4ee5697a9f4126e97a665459a899c295c549d8e3236272d) (br 101 (k 6 9 0x13345c30dc31f28699c8d1926691a33511375791952666172e15d98f150e163a9e30dc7211155265e9ea5a8fa4703) (br 96 (k 5 8 0x11e63a64a9276b6a9f4128289d648fa5b01276a799b21) (br 151 (k 6 11 0x35c5194e4793f40d6e5d9aeb90b9465768127e6196e81b8c3d8b92b6463854a3852d8ab1c96a7681a9f37) (br 91 (k 7 19 0x8f14a9914a8aab452ab2a79ae66917455734d29a2e67e8aec4334d78a9379f94a121a48b2b49336d294cd26680ae69ba718e719155ce742e69a9f94a8ae4c454a55c9635658e71e24639c63ec6f295737f27e35e2a1bd4a47d174869b7519a6b937a7dac455322c91529573611aeaca6e71866a9f152957343) (k 7 15 0xfb5cabc5caecc329281a8226663d25715062a90941524a4aa3154868623c99a86b938c296c6acb1f1230cbb31efe2431514b4dba852b0cd72ecc7b59592e6c22271556ca522e909132e62a52d36aead))))))
(br 96
(k 8 18 0x4b5155a4515729da1b3913d234ad9cd655113395a5e86a3e91a5b0111e4ee1a61c842661a9ca7a2bd395649980896a94a28a596b0d3b564994e572c71592a5414e68a24273204c79d88f4f4c743586df0269594e4cab6d149ccde024091f4ad39171a296eaca730126572cd44cac9593288bd86d222444a829cd84acdb55a12d456c2891e4e263865a768fa826f2727905d9123a8e23f8c740d865aa2895d862aa09432cc799c9949c871a0ab2ad13365a3e81a95724cd131123234db4a8abcc84b924299d04a2aa2a0d861ae1)
(br 102
(br 128 (k 7 15 0x515214cd2d2ae599235797a96ce4b08af71976619674317950ca19593954533918c75063e0f2469c33954632224a190b2c8c8bd2cd968527e5987d4b9220f64bae485234f2528e21e539485622cd52b70c790a72999392de5e162891e4a98f9398b8af2dcc78cb7c1c3194cd654bca1cacb1c8e721758cccd2bacaa2a689bc654d9f850cacaf4cd2fa2a5b07) (k 8 14 0xe390a6490de551167595042ecd729cb3979bf0920e4843895150e142deb2aeaa29c994a99f53a41cd74bcc32ae99b2cb79b93f4e45093254a72af32cc32cdc62cca50e23ea649163c64849154be82264a9164b0a8483997531966fac22c29d50922651424ca1265a72e30b329ce2308f2528709c47d4c922c78cd54c0ae250ac2ac8a15860e4dd336583e9f63ccac4f933555c444ae24c9036113b2bc772f5324bec24aef2b19c92b4cd2f6452d5848aa7eb09555d53b9c99719a089593e5eb2c205264f963392329ca6b2f2aac2ac2c896250a64a0962b0ade12b9))
(br 101 (br 112 (k 8 15 0x9b0d4051904ea0d123092e4cabc388b22891246acc37e8a51976b1aaea88b1c7d2b8484b96691c349d9094148d2b8188ca5e95c1d4d2732399ab48192e4552347d2d57891a5aaf1e497528576a541266a525d0d4648cc557648d1f4b566a109d89ea0a5e41e5739639230ca4ba2f39579764ad2f4e6ae31ca32ec32942af9684bade91a8c9baec95a5a9ba462d92ec725aaf8a891ce459aecb6c566625b151454b93b1f14b2b48e06b9) (k 8 19 0x1c4512048a8891f44b91259902ad84a64115a8903092bcd74ca9541059a2b610d49bac29912ea68bd8a966ad0daa291921666a584a844ecaf52859af28cab4569134984859a4745274e343444a8a8ca9215e4bcee1a47a95432119d1e51952857a951215ea54b45d9be4b95ed74c8248e34535d424e54f4ccc35ec0448d179c8a2cad374bd1745413a4792a972255b41e5624e5e96a2f39b0897d25336254d4d5455089ec7d2f4cd352c2c0a6b2b266126972254d41e5691ce52d409331079ccad2d29b1f43682059c253b5058e25d5e5dce49cda44494a5da0f5725e9b8af308e22ecaf50c5483ab22cd07a0943338c8ad966839338ba1a95a473926623ca150e56868af8fd145368a9dcb602b9)) (br 107 (k 7 13 0x22f0909dd25095d8b163c84909c2448b3589860e2992c5015e92b4651748c4b523638feaba657231cbb55d1f3908fa57093845dc855b43157297634b97b21b2158c8cd5c90a65760b9295269192d4256699638296c63992e3d916c712ebb47cbc5c85cabcbb43e2aad8a12e5195290f59adc2c4ad295762c49f2eca56196e11549c24c32c57adf) (br 80 (k 0 0 0x0) (br 94 (k 5 12 0x4fe761615052d5cced459c9454ed15588589155c95b2f27e58a2b3984a02c70ad84986df) (br 111 (k 6 15 0x44b85011c647ac44055a9d1129193aa92944713a5295e5719c9f95252d9c1ddc6a28ca4ed5c2b612809c22b490c0562c70c75893254adc61952bb) (k 8 19 0x13f58c959f623e95a427dd352f9fa72ad92f50d399188ccdd66ad1774b65e22b779ca8633877ab88953a8c5682b65ea6c242ce12acce44265ea6a73214c8c3266021079fced59454205414b67648e8a0613eec32b4f5714dd0d4cd2dacce411e933ed0f16e97c7d2da285e656932bd0d43eb30104b94a59a4c7747d159791f4569a25693524a0cecaf9cc25725142e68a57a2b3928a57c845692a4ca7283cec4bd5a4f51f5ee9a4fc56c56730958851ac44c946b928a51533959338ca2b0720224d3b4b43ba469692a97083a4d334beae9da5a790352cd2d1f532388d6655cce5c2c70af9cab29da4217290cee3222b4d13f56d4d2cd72569412b62b39848286b5aae4398f1f4ad39848b190a02ad16257add86e3)))))))))
(br 125
(br 93
(br 159 (k 7 14 0x8addd8759cc729c31ca790a6e95a325665a3347d30caf3850a2e4c331d1f390de30ca53b94e44cb319d4729d3244d2e4350a464d12f4c329d1f2f0c7344c390a568c8c78aab455d7729c979092d4f5334be26524b930cd18aa024553786b044e6329aa6e96a8a25cc790a5ecb) (br 138 (k 7 15 0x6698258ce4a923a95a6a16251adcc132e921326596e608afcfb34524a2aa8f3751feb1a5b4b9c94b4d52da0b442944f2548124cb15c8ad23ccb6b939305374b5fe2872d4d626d927292947294af35d4f65a2719065b5ccd57d674766657e729a859a1b334d541a78669af338996131d0da19611b2c795a2f21) (br 96 (k 7 18 0x1610af4c9b254c95c32d070d84b0cbccb3365a5095b5118a28658b854b9292597a6e95d24d12a249513a4d142ae99a869bac2a28e262cb5c33d0cd2c64a9ea674113d959fe14658b84d0b34c33fd6992a5f390bd2e59a619a265a2f010d94696e408a7398b7d0d2b4bd33478c364c9cd2d2b44c70902529625bb2f337fc8490853eaf2151cb799a6e294b930e5e89a2f0d) (k 8 18 0x49464e5e9923ccb2dc4992f5196e28d977710a47a8a9c99619aa2c856e4953924a9ca64a324a8ba42cb2df5e4950d1feb7c84acccc8093a9c973451a313c9901364a7a5eabadf2116f4b17a5ca4345bb8b92c4e114612d6f2bd272144d2e23d391a25ca8c5eb2c68adc3194649a26971392d4f4a49626cc950d2b2349c266c8453e4296ce45c96f45272708a324e4289a5c6a2926cc8495ce45e9865bcb48612a62a8a3652f2112e2c49790a2f012428bc34a21fe4793aa292f21162525c26cc9499a7230e5e5cc3470962979a3132fd34709525c8486268f4354f4dd452269babcb96c890b84b92bd9624c852c4b96698eb30811cccb43465c053222f21589525c8cb335c215a3e92aa4c85b22645866697b2696b2cad2de32a5))))
(br 99
(br 70 (k 7 14 0x4e55913b2769b24a86bfe7228b39126c23fcc54c85799725316b2c10314b77f9625798652c85834915a272acab4c5609234112322586529fe66a6a294d7968a58eb44669aa2dda31904dc85154655a4e946528ff2bca560962d9) (br 75 (k 6 11 0x35d1d28a6bc0549505394846b8a348e42b116e658cb8c851a64b19cae4569ae4da8a2428cab54a5c97a59b6416f2160d592c54b7fa762948126572c1) (br 50 (br 94 (k 3 6 0x186669af0136519) (k 7 19 0x9ca02b908629946d13045696e8c8d9304d1578315461289e2e8f2c1274ad3645796ed17f939455194ed726b8c52e63a9915a274ad68851ce4712b5721ac8fa92a324a809e582c30ad35cb7808ad265a24f5594ed826cb543fcb9475461ec8708e461d886258a32dc7f23ca6146872da7628cc628cd63051d344a5c05862768ec84b936566b1)) (br 60 (k 6 14 0x15a4c96f01202c0a0541202a0a448098b211239098651ac42da8eb0d46569965bb449c96e56996b90a1c85254655a5cb645696e58922a288540451cb58632d4a4b50d5cb046ca6a5ca32bd) (br 40 (k 7 16 0x9c8c12648753539a49a434cec689222832158941464d7809828511951896318d629cf6459dc4398a59982569466a8b35bb2c4b51952a4a6ab640ff2b45f459ae4794e861826a95a8b9188f21cc6358466b2b92148c94368b3444a8258a42609b2ff2728ca4a6ac75462647f29c8f21cd5398cd28cd9314c12b4bd35cd52dd96274bd2c47f2bcb729c4e5435194e5b8feb9305865b) (br 35 (k 6 9 0x2468b1ac7332cb728a8e95ea31466a9825bb0c619962e4478fe9a294b130cc63fcd74c9413a8b732e766f) (k 8 18 0x125404d11a24099648a02609726c8a330c80982b72f4b7411826a96e598b9304d95294e159524c14057228d5e99354bd132b70c1334b9255866aa9cb624266a64a716e598cd528b3539bc3f2d14656aae55d6e618d96a93b2de72928a3494a72b4d530cbd2dcb71908f2dc7b1fea342851a64518e75f4ecd228cee2dd962cdb249451b0456996335469915ad527a66af460adc9194635986b12d8a44750a3b9969d9b24ec349b2a521cc32de824553549501aa8b7182a529e5a264d12e4d98c8b12dc632653b2f480d54305865b97b410c14c9aa5e94e5bcb491a7f192d8cc449a232d7224251bfcc32e5822153b588ff35db240471205414844c98a6a96e56b44405326196eb936428dfe61a769e8c390b044754661ac4b63d)))))))
(br 87
(br 101 (k 7 15 0x1872dd774dd171325c9a222b8d16577acb06950449332d475c2a084eb467245d156088ba76021a24ca6a50a763226572cd1334fd3a25cd745ce630cd745cb725ede30d1d4791755d2310eaba933fa29434fc99ac659d5e1b21073a991e868bbb85413466e244c1a2cf4326bbcfd4f17286c8c9cccd0e8baaea3) (k 8 16 0x46b344d86745cd7498e691b44d92cc7f9b2314bd30cff57cee2f4c3bb94e8b8d10cab92ccff0c3364c533d5c2c59a62a9c5c9c26c98b179ca8c22a44ce5865c9b26b8a96297a4550148686ad17228d4d0a9265fe24d7247c54a56897a08f68a428cc543d94249aa75b295ae34586485392e49762adc51962284e1464a91c2aaa329966913132cd6b96e112a496691b84b761844a4634a929cb852162c943e8971cd3729d128096629499509723fca0a728d26e9f14641add8a11623c4c6b1325ea6c4cacca32269711e56a1a5cc5d372c5b2619250a32c64aa4892a872d9ea24ad2e492a7a5698a7fc8490a669ba468bc35c24551f48d5945ca344d3d4047f8e68bc85a2c1))
(br 97 (br 135 (k 5 11 0xa751d0ca6adc8c9668ac9468925485c25cb0427e95a7ab5a4aa93463260a02d5) (br 165 (k 4 6 0x3bd5c3bd2492a331f29262cb4bd) (k 7 19 0x23e9697a4550f4710f7759c44a2aa710eb70fe1fc5f20f0e1bb2e29d214d50d466ce21eee11951a1e8e14e3c8caa33b8ae9b919385210a343d1c5759d37218195467715c9e32c378be43a8cb648496b0496b4537338a715c5dc2d43a8e339214654ea34dce73f2423863247ccb23c709fc26cde3851e5e99c32a8a245016a9fe771122f5828aa9ca6add4757))) (br 101 (k 8 16 0x7f1bc48d1f5c98a5ea1c438dea7a5c9dac6bd9ae64d662197b1214f6766ba3f9327a9c9aebdd4d2628697d3d8b2877764c264de4bd8c9351d5c54c90a5aa325e737092f9d8b33144bb059a4651513d3923e2b3778ca5e971534b96c8f55c96a3e979cc566c6d1d1d375c82655ae13044d52f4550db3aae28c8fa3a6eb93fcfc2e4913648543a6e478ee6b926334d525e66ae4ad304fe0fe6f27e26acd4e485c3842e1f2e576ce385454774e47a1c8e99c772c7575196f33) (br 107 (k 6 12 0x26c6297a5c91e3155a44d8352e5e2c5aa971fc2f4ad3164a464d16ac3c458fe2f53733090a030fa188b419261194862a8b17c45a9666b7) (br 83 (k 6 13 0x22a5e8ff2f4a16098aa324c225414e4a9087a85016a93b1966821f196aa844d24d725e8b9244ff44d827089727b3f43d8ab3) (k 8 19 0x149505234e44ed2e33c84152694e5614dd1a4fcb42c49f4ba7f1f042a1d5719d4628c674f88524d2e87b14bd11e5893e38443c4d7a5284ba8cc15cb642725e9ccff274b95188d2f4b960b349a88980ac22c899a253d09750c66b208750c64c211944c04d238aa22849754a7243d3d588acaa32d4d515065438ae4bd6b55d424bc64a896339405722e450a5a8ab34d944d82d50b9308f238887ae51d295424891d4cc24cb328d394cc9ca2d2f5c899d45ab19669155892d0a52cd9b0f19a52cce0251642051a67575cc657a0a34cd73392021e4994d972cd6085ca6e9dab32d4f44bcd4aba9699bfc7f963254354947486a3b390b358d4b4cdff216283fe428ca2a8eccc4593641c3c23b2d47c935ca8da2b7))))))))
(br 135
(br 75
(br 99 (k 7 16 0xb715a6316e318ae7348c16c69968e14257a3850a8892b09613b665b94c95a1c3e91e9bd589bc78ee26c1cd724a936b71724da1e3ea334e172d91a47739a468b1625b8731be6aa373b538a329d1211253b7c7b14cbd274a56b843a771b5ca4c294cd5890926d5a24cad5c982e3132498d510e42a64889bc5ca4e361625cc74cd4256e1a511215462e51eb3) (k 8 18 0x22258952126b728ca711151b8c9b9a76553b8d96e47851c44e6b384889404a912188c255e2566fc25414752d524c15cb1414653967092bd8abd049abd8a5c97a51b841cc5054d4057241a4d6e2e42f57239add462e49d5388c94e28ca74cae5250a384b14c17188ca42b70a12f636a6a8c90c945ca42c1598c11ec992dd5ecd16e57966928b9294e329cad2bc24d7257ace322cca337caf2dc449724ec9328471226323cc059a4958224b5916656a65191e51d908a7adca728cb347622d50b96a9825e860ae566d90873344ea4d7a33566465aa4586aa4cb35c8408e65ca4d8ad7))
(br 80
(k 8 19 0x1091aab92a4bd444ad14ac119a5495ad13148b23c5ea225698a9326c9f0a2a8c9ba64e36695a23254b35aa6c847c84a3514909a2a0b34d96089191e8b304ad1c643a8d8a354e13649b314c15cabc1cc9f23dc635509458b12a4bd2b4d54982259a8aa4670ac4a92b4b92f4d55188919ca52a4c14db7c8e8b947509518c128cdf2f5363546d484bd37cc549adc484872c56e22a52adca92bcbd1be4295e54b353645b5c21d0152c9d2c5216b828e32d55c9c65e838c9501504a92e4318de498a518cf6ab84fa1496a6ad58d8872f5464b5416053792c642f63709668cd6084396290adc90b05b2b3)
(br 60
(br 97 (k 8 15 0x314952e4a4a2284a4225a90b7c90c945ec44d5b48d520288a1290d36ee890a3a1937516222a4ad244b9485aa5b8db3f0df355439d9114cd2d4869a0fa6940c85318ea5ea94aca92445625c8d58c8b9708e3356431524a56a026a9be708a5a8c955d44397ab1888d52b6432306992a9ea0aeeb69252e535a2a76ac9598a92519a9dcb6025254d5153b17192a9a9fa768ad64accb6227089d9c2c7204e309f4535642c1) (k 8 15 0x1ec8ec54c5304a542516b708a9aab91b48f3156e9314d334c13456e9b11d6898a849bea31720e64ea6c93668b9305be62a9c5684655a4ab64692154a18d4e112b11f495294465119d890c452539a9cb72e5262e52544491ab43d926a713352982b74d82b4bda196e889aa929cd4b12b4d612df21546c70935c8b93163a314b98499a4d8ad2e5152f4c13454e4fb8c5c94e12558b1cbd2a431d6254b14b949899927151eca55b906294892a45893284a3252952cd31d36d7))
(br 55
(br 89 (k 7 16 0x35cd523292b34c52b2a4912474b726cd7354c58891118f1b84ac46693a28cad848b728cad494938ca226191e6283aabf112c5aaa914a202a5424ad6391122309629aa990b78f8d231e368c926405aab90c7354a9618a95059a5cb04909625248ec958e6a8b723cd55c982d9) (k 8 19 0x11d42458972cd24cc526c9f15a5c85c94a60cb477292851c2a2a1311518b9334854b5c60c543a76b10e1224e69da9cb949b1c8892a9d95a070a8c95264e396a76c75c952668b128cad2a58a608c14f936df19a1aab9304830f660a9c21d9aa7a3ad1315460d1aaa3ea1a947b30515458d130536b70a51cd151ed6e5c98a548425014452b454d54956253972c7498b74db5c409721528523c4ed334ad775893a4f952df354484a2ad449570b963952a31aa6d15a6aa267e26eb8a3a96c4521464e115996926b98a8ad242d525a90d345b8ce429be56cec224d12c49a4650942a06631092a4b96f9d54a2749f2945894a68d2452a246aaa46aae64624a719a2569a48aa0638cd22cd2421d4e4591a4d93e56a246aaa48aae582c3))
(br 50
(k 7 16 0xb31c2690c335caf80a226a9a262a24629aa68a0270a642bcd52dcb3669a3191864e9665b8e1628e168d242ccaf2c4992258a569c26f9ae4449d2b4df6199b0916268b644498a6895a26d3b386924c9b2c10a728c51abd122dcd13d86aabcc32de7e38470962c33362a59cd791848912c5484cd464d51aa99598bd254d16c89f28c9b384889c2890912c9129e9a2569c35928a4da7670d24993658283)
(br 45
(k 7 14 0x335091b2609aa304d566abc60b7cd7152ae99a3048cb56d629cd7a18d726c9f6fb0c3d8d523e2a23d82b7146718d72a4d92b4d5344c5157519aac3448d13546ab0c4cade7e11158a0268d2499364a93364631cd935490b362a1528aabca4952c318ae1136389a262b35828d)
(br 40
(k 8 17 0x3442dcad688e2489c2690e44918a888d5809a28918a80a22315c2225a24ece160d2457982809ae66a64619aa6691d68982a906faa501385862a5011c4995b8e1638d738cc368c64639194059a13238962b32258b09126d919a8ea12334d507e47b8d1757916499be24dae14a5e9628f1528cab434a9254b048c9126091944552d510edf6188f334d5364d75991718a15a1c7b18ab337d4626ea29cc39916519271b1ae8f122548a9406326cb556e83)
(br 35 (k 7 13 0x6fb0cb71462dd2240932589c2cd24659912c51228c8ad449624cb542c4cd5788aa2d6e6b88961b442c57a4a9a2d919a514cd386d23865a1c34936682c113230d62162c75996e6b89120499384b1669490b1599c3092646695e8962891265aa1c661a95234fda221c7545ce12be438ea529c3491866393e5999a57a2499608d1305b28d) (br 30 (k 7 17 0x1252dcdf2f42c5464c9be5bb3454932d53646183aa947b1b56ed10d14fd1235e4622566c5159225864859a46e7670b04619ae52a7670a2e3849d294d52a4d93050e1b4c1314709b260a1f06304d1ba8c11aa6c8ad4058287ac8ad2dcc53044ca024d9864e94a6a982b390854b0c994754518ae1518a9264e130460b44c513309668a4c2448e8b1128b2108962c751558a34b9) (br 25 (k 8 16 0x57d7745cb7117449322de9284dd4629a22324268e3c8aa3aa516e5736488ab24ca6a92a928a91568915709b284d54246e346c733650e2cece2bcb39b87b6b8d921cbd5bd0456622a48c1908d75153b808b716e99688a3709b32d11b528b737e2a9f8a323d67191c24e9526f94a2c4ad6396630cb36b9b230daa2bc70a12c72cc44ac59a31c36a4652b0da2264ad2bca72cd8a15a62abcc737ca4ab21c91254b0c66acd82344d913ab13049945d6e8d) (br 20 (br 70 (k 6 11 0x31cc1314568d559860d2d814555f210d934643590c1568c744a026888962ac4579b2548fe9506d344a5455175b9326a89960b3423cc561ace718cd4244995ee11d499638b31ed4e5b8c13162ea3) (br 150 (k 4 9 0x11906980902a09c2cd2226ca5459c84a3) (br 140 (k 4 5 0x29466aeeb319a5ea373f132709bf15) (k 8 19 0x18a4cc8492a6ac124a8da3a90a7e9dc4462c24e122292b44d90c326cb36b94e3ba2f5f0b36b8ae3bc8c24c7b30d8f27d4e2b8af2ce6e3b8b36b8752f56f411464451d4555234ab2849b219a90c04336033d113251f4951c6c519a70b44d9b4ee44551d548d2849b2364334a392859a0a1290c047d2548aa2290a6ad126e6891271b144266f3db4e9430ccd5254592a128aa3a4750999a7a90a6a46d1d47d2129c84cf6be166d715c77918c126f1548e839114a3d9a2629666091d9fa468a84851301524592927d24325146c525488a2a92b44d9b4df4166a956499526028a89528e2230dc26c8c53661355)))) (k 8 17 0x8fa4695c4459c953518b094548896240a4270982688b348c385823d9672511fb3a9651c451d2668ec5552222871dc751a2619af5f3853bac8ac9ae8e9522ca3caca3ae31ce9230cb335cc5848d1255b3411a2ac93244a9219a429bec1908d70a354912a4d145b9833b8095928d21888c335dc26ccb45e8b7334bd16e7195b1b528b737e2a38cd1364cd2f51b9f8d530c5196e6ab35671912a80962212ad2549d264e10af449c284ac58e31db22dd21365016a91511284ac49d166a93546f93e2c4959dabea56186ac64b116e429ab0122a59a4725668a735ca927cad112368ad50cd51d6461aa6352b0c3d88745d4ab76890952499133230872c612a4842c2532b31466695e896292d345110e1449a36920238512569a359186a794a70a762bca524d24569a2a91c299365828d))))))))))))
(br 140
(br 75
(br 99 (k 8 19 0x22acb5248aa56934b424db2449324bc256aaa9a7aa0ab31b12b5716639d2c97a9686d4438ac221d332d093205615052d5cc632ce5e4ace5733b0e622ab9498ad459365d849ae4d959b5c5d9463b859538fa2f51216e519beab8ba28cdfbaa0e7d0fa2ea74950932e9374ca4448d04277551227d47cd74c8872656e715c848912bd80b345293a12f91b2cb3a8c4ca2c9ca4d7228c935d846976448964893acb28c931461890e49ae4d9598bb19a9328d7ae126e9daa2a4826572529b3072dcdf355119f8385915467ab9274cd366731d17a14166a436165890d8546569354af1230e9baaecbba8658c7632ec47ce643a8c1f45947d325b912659ae9317647ace5e132b9146bd2b5be2832f4fc4fdc659cec5697b354de3625e1e59a9eae45cadc95234e10e14059a9d09d2dd265d93651a7abd2b67309) (br 106 (k 7 14 0x9eabca309dcfd152771b65a96538a322dbe24c80cf55e24daeb914257a3a16d1ce7e8d87d8aa1c935cacc0fa4ad4452d354749951a8449c0572548992855e2cd0190b34579520db3b56572364a14e63a0f3014859ab7) (br 108 (k 6 11 0x13e4695a4a94abb2bc23ca35eacc4e5764795a5792f6bae445d3b5c9765784fe5eb92ee128eadc9ca128b9460875ca1a932769bcb5179788f43642cb) (br 107 (k 6 9 0xad10e4995765af48b09d5e952b31225795259b342da262c68a9cd2365836abe48a65662b4af49ae4295152e47f3c9662cc9798c6f2799abb) (k 8 18 0x1c450a14ab8da05d1c51d5ca4d2290932b705e93249add72a329c1471b275421429927d72bb1018396eaf16e2452155c39abd4a5189528ccd5d966485572544893d909470926caf5693d0932ce5e43c249b28c5088da84894c922cd5e92d45428d3253d7a29ea324e2fab0872f489488fe1aca50fe35af5464bcafc6c238d650a8d2653d1d91ddc475238f8af2ed6647a1b910b31847b2567e19a99142bd0fe932de368b95e735cb2c284a324d6657891926b9294479690de7e46d0d23d22b3122ad2f648abc668f2bb08d2649f59ac649d5c28572869022f51ea30bb8d9022b61a47c8596e12b25189eab3552ea9dc7ca15c89932c8752d1b41c9b27ca719692a0eaf126b366b8c1371b2755a51a3a13250b8d9a0a11dce30cd2365a265394631916992049f5c96e13a5ccbd3d1425496e53891504a15c87f4eb357adf)))))
(br 80
(br 102 (k 8 18 0xda6713cf642c6c99b544cdaa8b089a773383aae354e355d379791610ec9b549d21537929fc236e2af9c238ce143a8c274e32492d428528f618dec4ce0e7353d236a87320ee34c8d551859a2a91b5459cdc9d928991a4870be2b8f691b549f275beaf1461bd5f14622a1daa1aa3e9ecdf579264faa439a6e234930896aa1e7e33a365189d93f31a2e8d1a41ed156aa1c2366e4eb84255aa9b9c69926e9f5781ce66ab8da90abc6726e1b4cf1b52b2c2668dacca70ca3ea8d0e4cc7348d164d8a3498af28c53a3a9a9b41c657c55071ed4e499ae7d4c8cb2653eb90fe1fd463b93e53843af683996a31fdc61971b2647f6b89f11b4b5c6a710e488874e92671a8dbebd12d4553f22b251964cd5c9f90699c1d2f9b8aaa6a6d1ae838ef3330a9fc84a38d859a0e8aa34e124d3a12a9907d4ca7d72bb) (br 94 (k 5 7 0x16652aeca59be871e48aaee91c4c1ccdf1c26b94abb28e5ecb) (br 101 (br 144 (k 5 7 0x11711b5d8df55d5e15aa5225373b0af52a2a91b5c52a6b09) (k 7 19 0x2b4672ed5745c928feab899af6b18fe875742b604585255766696a127312543c54c39069b9ad5e0b6871fe366f8b73c91541c14b615c9a284a4a955d9151274156d0d51d6428dc26b843aae83a2ea337d725293f41d7628d5a27e732ed6f2f)) (k 7 15 0x28c255218d8b35195a2349f4760e1378ab851d92aecaf132579262424454a4f44c79237155db5c53d1d5195e4bca3475764548724c43a42b36badce311291b7c51853e2a3da46a36f9366b8d74748ea8d6e2669fa1c7b1d49b12389a8c9513383a7e8ad6451add5e5684cd1652c95578a72dc969d4955186925a7511552b959b5438d5e5189bc452f46c57a271541d76d1))))
(br 65
(k 8 19 0x89acc9326cb714a4c84893ab31fc932bd7ad738cdf039a448528c1249ec0a223990a8aabd4a4c859aee9ca42e126e8bc249fced5a14a913656e1cc671fd3f37c70a8d7acb15e2a5015bb541223f9168528cd5598a3719be28c5192228dc2b36589fc6d370a38da6e6aaa5091218da6e995b871c05211aaa913ae157b3422caf5dc66a3b074fc66933155b87326c67474358b247abd9656b445b8794b4b0c85136b9b2668d71dca721ab725f378a8909b254a26d733466a9d6646d2f32cdf0cb4cb367e226d9344df1329ba0259b360ebb06a99647b5c9eab266cdd672de6622cb71aa3396eafa584e5a288a1244922af1a27f9f848acf3f454b76f8569bf1529576c3)
(br 168
(k 0 0 0x0)
(br 55
(k 8 17 0x455464f94acb0d51ed4947d464f93adf10252b1c5293a6ab5c1ec7328d8e4d9aea71be538a363ab4a90734d8ce639be7191627e8b8f652c750951adc2554b518a7448a090248b2ab928240aa432d7266a6ee18a85cdc475101a49968fd7ce191863655111973b1d54ac31363e94e5c8b730c931b44295a5c94ea59f8992a43e8f653972a5b48d1102b9294ad2a4998aaec3854f35d9624ca32b54e22ea5454669ae4e95a995b9522a44d93a3a93e54c8d1522488996a56186d0a72b5c26c952a55d841ca36695ae13549919a5d9866aaa5668d)
(br 50
(br 70 (k 6 19 0x176e10499be6190a53976c727e5dcdd1b70a025b922cd1ae9907118489565c23852548a742b4f63682159abb384ad44e0e2b646d101847163cecd744d325b9a266b545693a6896e2b576d9) (k 7 13 0x21c61a8c5c9b42715a5c926351464990c5e95a5b91b47d0db9a6ea58ad2dd3752e7e7b113335a232b391c4ad355726c8a7708b74cc54344d58ea265e99a708569ab675cc1c38451a93392925d1ae71355724c8c3568e15ec8c1c5393557230d115397a89))
(br 45
(k 8 15 0xa71269f1724f9aa6ca8ca92b4172a3264ad6393e6b9c6bd08dae4df4f85e9aab95193256b2c136731ec8d9ae9338c99a2cdf28e2a21a47ae4998a6a598e45b351d8394f2f53b424cb9fadc28cd513a30d6d3f4493f52c6accd219186596e56ae4e34dcd58ab0c2a465d4c61cdc56ae50d8a8cd2e4da35d4b4dcc3a6f3f3d8265c290c56d2474cd44cb983aec364e16389b44cd76891534507242a0a0247dc26babca920e8aadd9a26633aae63b34d719aaf28c28dc26bab596424e115a4e9aa54a24569aa6693a4f95e54913230d52055270c558661d37153151b466c1d768d)
(br 40
(br 60 (k 8 15 0x5394a6aae4bd13a63a1a5caecad30c24d8e2956e31cb77185ba74a52b596455864448ea270715b155d8b732cc322a3da0ebb0fdcc2f4ad639ae718bd5188f2b5962d29fa245c9c66ac54a5618b39aea51b51541d7624ca315acb146ad9be28e2a52b0c479aebb058d529c6b99651af46bab44454a36a2a83aec52b0c8f5f0b7458c7518a71dc952b4b91f50d35d764553f38d874b11e3f839a9e6bccd763191622515295861fea671cdc6188f9aab95188f28d7a2f54a4c88b53d132968d8f6d756851b0d5323) (br 145 (k 5 12 0x2946a9b2af18e6ba26ad08fb34d730cad70912809aa4cacc4cca36199aa9) (k 8 19 0x6c9a2871a37109fb1c7346d9a689b256b842dcbb66a226895a9945c4e92a449024c9aa6c9a22555a51ce121cb75dc6c953151b47b16e66c1d5b1968909d23cad7093254acc6619a89abc2259a4ab1d1b16edf1b2bb196619762bcbb598cc164845d1c24c92268952cd1a25dc4c3f7309e2e8bb2cd468987d2cd9a30c549aed13345795a83b2c3e9aebb0a323cad709aa4c952b31988f35ca72b4a90a352b0c6baec54acc208b351a261659a1f058a535cd9354d132cad1a2bb30c449aa4cacc8f5f1a2569331cca3639c615e890af9dabea5455862547d434d75d842b34bb1c2569ae4cb1cc3355674b16e4c889254d526566548955689552c449ae3e932cd5797737)))
(br 35
(k 8 17 0xaf214a3569ae5d986e118e618a330d1535cc756a446f9ae89176991c244a74093599c4592247d15e2ba54a7709011047d488d729c7d1ec894cb3433532889025bb545b996569075d98691b446ba3a639a25b976d90a36589f28c8b355be6b8a5638cd3454e132c738c4fb2c32ca770a9e89a8d7a32cc737c8b20e93212a35b86b9cd3348ccb28d5a2e4cd2b4bd615771be63a66a5a432315a5ba96538d551c545e8eaa5618cd44cb91c2a08ad2651368a4315172385218ada45c95a35cb193e51d5d6b6594b88a943663a2e59a89c1d7679)
(br 30 (k 8 18 0x65a1c5d4845291268952cd44c2e8c351a262ecb32a59a38511404812649d10e31a94d52a4d934466385012745695e4eb64d5264a913254b34d105d7c13a71abcbb669aa56881385862a56e638ad2ecc3689b235471b0cb731c61b44d919d2c59986689522bd1f66c8c32d0e358d12a59b3707d2e4892b57752a0ead8c32eca78a8bd44521196519326aa2256a9446d4b7756c54d762e4d5618c271c5463a728da2b0721a28dc630cfc90889554b9164ad52ab61aebb30ce38a90d23e0e29ce328e7e0baf852912c737c88a2a8690d83a7ebb0c7398d54366689a2c2f5c289a8c5eb8c6ab0e963646b91665ccc65d4c8ab0c9fb8e6e0a365a9237d4b8f9b2b926461ab470af4619ae71aa64679) (br 25 (br 60 (k 8 17 0x25a99a128daeea556c5197653cfc63a1a9f92d8dc1c42b3e96a925e9b31518e5e96e4cd5344d767191f518e361d2c2eca35dd1b52ab62eca79f8a735cbb8a8bb31e0e2dcbb38ca330e97af13f639be6b8ad659074fd155d915294e3618b729cbb44ce328cc3a5e6c888e32c8fa358c7b3a1a8f9ae6190745465976619645d9478b59c539f4d7434adc7ebf870cb2eca71325eadc63a3777528999bec31becb29c53aee2a2dca732e0e37cd946eb7730d732e661fea6454a5619c7370cb37d7223eb95193210ec344d5a32c8f38c992b4c328d7a28d5323) (br 145 (k 4 6 0x31cd1334659aa4cacca90d13a9c2c3) (br 155 (k 5 12 0xa0a4ab39415a70696a54689525dd64689865dd2c5496e5d1526b1c72f0bb7093268952cd) (k 8 19 0x14b211b24c9a2549745291259952cd44c99a128da428ea3e92aa646d099d8cd48672424d99ada470902549b2688e152cb42bcbb6695a6c9aa384d9639a2365175b9152cca561d2caba2e2dcbb2944f978c32ccaf4388db84992a4d1669152ce42898c7344a92b471adc52b0c52aec6198eb3a5f0c31d2a2a4af2e8e1344992a59a29e42898af2a4a730cb34396e8b870abcbb3442cdc26bb1c5994ac31b28bade97af0bb2dca52cd9a90a2618ca921c9938517b48b31c2a59689f97c439c2a51b489152b3a5e6c3450e2cd07b88d13a86d224b34c8bb2cdc28b870abc6cb1cad34497aec5994a99b0c6cadd17a5e1c6b9aa6c8d92646ba259668851b1cd1569524546891284952a56186d35ca55d84795ae1354992a5675f)))) (br 145 (k 6 12 0x1aa6babd13334638cb2bd1f2159a6aacca91a23a9c252b0c23ea31869b1be9f355720e26aae54a4c8a528c9f2e4d92657a087356c65eb0c4db5d135693328d5279) (br 155 (k 7 14 0x84ce46895341494599865dd9c344e6ae89e345525dd6468889295865dd2c549ac54ad632e7e3854a68976cd1762ed8671cbc6597635c8b20ebb998cb3189faeea64fc65a94a5c55864fdc67905d95e7d59d1f35c6590ab3668a93583657665ccc5dd4c9fb0cb3b8cf21f0d93452a384a9264d166a5e27c59cd799aa6bb22ac338cf229) (k 8 17 0x484689746197659a8c68c4c5797659b345c97a5487715c6735c9f29d4a28c8f2f851a96ee36ab6292bb1726ab0c6138e2a31d1546e0e29ca31867e790df31d3644cf631d0d47d46434d75d8e361899946c735ce31128a94ac31aebb085669863858e5dacd1a334bd146c70fa2ca1abb176d730c2dd9a6c9ae6895a63856a251529586344d75d86aabd11215668d0f8bb1363d93f331364fd8d1318ea317ae31c6c31a2568a36390d35d76718b731cd559863a25152cca561a34534b2422e8b341d9a2ee2627ca75dd5b1be8d97653c55073c8538ee4faece330c30ce363a366f9768d0d1908b32e95559d1f35cb366a2631c83a2abb38c8ab0cf21f107455767198631cb72ec6b99ab31a2e322ac3468a69773))))))))))))))
(br 145
(br 80
(k 8 17 0x8f121629aa6c9136097241d9a8b1a2568b13544e3d911438b12e4ee21eee314c1344cd83a8c28d827099a5ca6c89972405216697a7088aa82b96caccc392e33a0e27e10f6b81a668d8f2e118b1db392a1464b97a6289756972e12965e504892e4a0c059a514cd90b2c314cd5788f24c974be7e8d8af65b8c12a589966aabd13889254442b54797b2ccd708c544ccd90b7c5e99a19c90a5cdf2bd962431b4ccaf59865a4266b7d26d7)
(br 70
(br 108 (k 5 11 0x121504e14d55b4912152507579ae6ac34a92c48694f65b04d1) (br 156 (k 7 14 0x7f99ac12a4d110133562334ff60952474cd3fcd732da287182548a335ccb68944588cd609a2630ff33582549a2750d17fa3a9924a5698a968b6952cd3fcd72660218b494052b909a39519a3354b68a2290dc480a4aaa9a24952d4569615e8f996a4c9511456ea4052d4565e4ae42e1) (br 164 (k 7 19 0x147318a21a50e3a93244ca530e22c111d2bcff639ae44586484c162ae2b118a60d82b8d04a5a668188394645936c1639966f9ae61921494a32655e52ca344d4128a7fc8525568a1a0f0d475255893a52b844354159a4a969866f9c66b9aaa90c37f9c26bc049b98e4f9c6659aed1) (k 6 11 0xc37f9af2d4353510e3c896b0501448ad3053221a80b0d531123a9ab442a65a92a8ae11699a90da2c847088fa0688ac49f294ad3c8e1334c13455341))))
(br 60
(k 6 17 0x6fb0cd715acb28c628952b48fa0eb3ab6c5a56a315a5191e7b2749b1625ca4d8e4f866b1dc65141c54a3aa4a4498a5c9115eb84cd658b127ca52a4b932c21c9318c7363d8c8346d4b26dae97)
(br 55
(k 7 15 0x27cad314225216698a11ee160acce310ec315a5498283b7c6fb5c336e6958ff494cd59d074ad8b518838e6b9225264bca323c66a274b14649a5f3f12642a231b40d6631c9b27dc6294ad44ca9354cd2e4c117260a7dbe036a8c957093f6c91d4567280ae45cb1470a8aad27e8da06b3658b937c6732c6b1cc7b46d4b0cb2152d8da96b326dae97)
(br 50
(k 8 16 0x62982af26c58a7cb328c70af45797a51896da486d162215e8735e42890a32750e2b8b33388da7ecd4f52f9b8c13460e4cd4b46cdf6bce428d0e2bace37e0e4be6f491665e9366a9a2719966ba642bd7a6a9a2659aed91625e8b140486a031144856c05111252b4c54468a7fb042b4b2388ad80b86720891658ab1274ad404bd0ad70b2cd51c2898b2c1a4842accd72bccb354658b363946c12f53232cb328cd512ab12bc28b0d59946639962bd5ac110392a729aa5a44a92bd6c85554996ce54f5151312f1ad1396b84d906b9ab3d3367244db31d08b196e1196cd6393e7195e46d4b6bc057297)
(br 45 (br 75 (k 6 19 0x23cd50adb1640656a35c982225624e91e4a87f8be43ac49d4595ac715a9b17266a7c57dbe7fac649a0e4da6eaf1be9ba0e4798ee31be63936d715e4d93a5189935d5a6a8ad2747b5e8df40d3ecb) (k 6 13 0x2747323d0d3fd0e44d4b4cd4f838cd21d3f9babce32ce4dd0d38c7343b0c2b4cb2649f28d0e1b88e2b8ce354cd83b7c8d9bed7)) (br 40 (k 8 17 0x2a59a62acc3ba2c57a4c9ba7ee337cd71162873757848ddd21304670d55494a90b5dbec31664ea922f4c19c932569b2cb0cd364d132cdf438ce344cb37e0eb3a8c60895589c20ea3d9aac1314bd4045e98ab1a48722bc70d252144512444b11af014c86bc0456b851120256b06721aec52c4d5334c15488199646e5a8ea2ae12aa709418e86bcad498ace45b672a0a5a5788395ac7304c5354af38dfe32caf314ad70a9e46d4b6bc057222492ab55510796b0a8eae46b92165c35b297) (br 35 (k 8 19 0x10110e33a6e839af39196909a260d2465b645898a13c7b609863157a304c52c4c311217a0eb320e33a8c521c665987375dc572668d9bf0713a871bed7008c130cb12f44c9015293a3d0ada4809a288851b469228a8728b3741cd79c8cb6cd5446cff38d0e2b8ceb39013460e6bcb4529c25e90735e72294b235e922f5b341162408b22f51251572495b2384b11c244c04d921a80ae42c47b24c9f2959531ae22c4d92e53232cc1335c20af35e7aa4a4b014d5154457a291214067ac289328e9e19a6aacc9337ca322d1230247ce55152d1b839112e501718042f5128689cc05722242ca64916292a15b494911570ce45797ad92e4a797338e723363681c06aa485011663b95ee1294d90a5d253d70a364567235e02b9968bd1624098339183491c24b67260ae45cb668297) (br 30 (k 8 19 0xb338cdf1c6c5132cb30cd9146334df26ccb38c39a42c3438af7717a66886a8d1b659c6335bf070cb439c661d9c4591e4f936719451fcd96593f61cdc3f95ea5a36385216fb5c4767e8da8a6ca4a8a92545672146e1474af44e220d7c08c647ce5038093936642364c11c240c35250fa92a1b1124a3867281c045894b21b49492a4c12e45248f9ca07013646cc84408c54f515588e180972609b290da77224a9ac0435e028aa3b3927311364406d26cc874a364e123a86d255120701484708c54e6224e6022cca590a6b69c8881292a8b84c11c2659c6579af0124ad9203114865a24b39183490ad70a7260ae460aa45ca4ad9a08e1504a92c419647ae58e32d4f51c046b95e89c445cb66aa97) (br 150 (k 7 14 0x11123e8a8d9c67fa1c5724a809a26759c88a0268c1c3f9be57b5c14a62d255170939a093d90925556224a8e332c5495ee115ed780889c9555255b219a6ba3b3927297b0aaab6497a729eaaa8fa26e10af38dfe315c26bc0572970cb30cb3438ae338d132e0eb39ae2bce337ca319a8eb2c4c94a59a3ac71b288a03071668e9c689d9c57a9659b5d2e33) (br 160 (k 8 17 0x3fc9c95213cdc689526752457147671bed71a3071fed90b2a48cd2f55218ae109180af4c15c8b96ca5c40e02909c26086735d0754897cdd0735e7241e926c82c5894a334d14dd6735d07548a2cdd0735e7241cd7a49b22c4711a49cb049115a48982b91ae66aa45cb652e1519a978af37daeb38cb3460e102528b958d341b1b37114a2b8f62a526e11b2750d7548d26c97231ccb1ee5e4faf52e1f1529c9b232e6e37c7fdb86199621cdcce2b8ee32e0e32ece6b8b119a659be62a1c631d5710b93669a3aa4c599ae2e4c71cd0e31d3735f7e31caf2b8a997b84549b25caf52ea38cc1dd5e5998637daeb38d1838d927c2e56252d344bcff5886c54dc43654ae11d4314b917d62b3a969e99a1ee5e4faf52e29) (k 8 15 0x1862c4953355f375dc5737c99a968d9bed71965e9dca5a668d9bf07172334c5525393649cae4c618b11364b94c8a918a991ecb1294937089eabaa6a9292c053524b114557a972929c8cb314c38088b40ca3688cb6c9154d492a2a9eb8492a6b390bd7095e6ba27110cd9f96d9ca07014b84cc05495150d4d5150a9266028ace4629af1113957a3681946d13642a622a4a726c9722233f1473940e029714854af24cc44266234924b3910230d524cc045798665946d13649ca4a70a1a18ee12bcd744e220b1638fe51ce4a7cfd0380a5c6755))))))))))))
(br 150
(br 75
(br 108 (k 7 18 0x2eca92ccb73045d95e5b98265166d516e6d2945d93e65935851966a8db791765996e6ad549ba2e8e89b1de3e958c189ae4227071dd2b5c889ae521c2aaa889f4c28c1584e14869250a2429576638d55ca5448495578aaaccaf2ecbd2a4a1708c76b8a2aee2725) (br 128 (k 7 14 0x1492a49c912549c616ea9a2b34af16e5e8a52566398a8719a2e94452b068a4cae49ea422a5392731b4ad21668cb7185cb35822bcb72e4cb6f836ae5212bd8b3b1724f57a2ecb32bcb7668b328c4d966c7609c628c83172bb2a4af2cd8aff0b3979469e88dae58e578b92a4af6f8a95a59a21ccd28c7919b7319a7762b844493632c9b39906444cba99534ecb9498a92e566d7) (br 136 (k 6 9 0x4a946a91ae89a737912f9b92a35e5689d847098a6ba56132c5898a944d2b5515252c954855e4c8a12f5892a5c24ad372cd536b8e335e2725) (k 8 19 0x564a9584c523eb9276accf47fd2458d613153b6693b579fe4f4950b19f51f164c566a768ea048da9283a7a5c4c55856e4f9c42d961204da3f98466ab29db05415c8cd3fc9da3a4f431a8862b353b4750235cc5175571fcc23fd3b60ae53216649d5c60903692b24d8c12f5fe8ea8c5997a7f35d53390bd2ec5a5398fb144de5e37e96acae4a344ec22731f44eaa166b8946b4a64794e41acca0b6992e899314da5e8f2548993054ab9063a6465b06b2a091f45dc1166727d0c15ca72a09c462582d88cd4895211f1b44eb215e8bd86d2153615a6e2899e94b2072f1826f9af13476923345924431304579762bd8226d435918234d454129a21ca36097a3154349296518c12f4b39eab3392a64ae10f29e92534842b548d2969213ec124d124ad1352452d515354960c953d4c860c955b44d3d0bb6392f7fa8b49295c321))))
(br 158
(k 0 0 0x0)
(br 65
(k 8 17 0x525590e4891aa994e5825a5395059a54c95551136084394eb370b14146a92062295089244a9669c252932628894e549265830127e528cd4ed136091d2ed1383b44d91591828916725183491c660912c590952aa82bd4acb1554956e59912d53046bb162209366aecb7294af5246ac745dc4c5db5da228acd3146698b3b0bb66bfcd7808d70a35db2c6b976af112c5089659aeb37092114d7091a52aeca92969f97657a4235946b71aa5bacc89b05b2a1)
(br 60
(br 80 (k 6 19 0x7094abb1597096e8ea261268aaec896b94e54b44e337c132a6d2470c9576535a2d9242d533424a80b84d133576cb1fe6694ac116e4c8da83912608cd809c2c5171a494d304c5a09c26a4c180ae4bd) (k 6 14 0x44d82839127d0fab8a8385113132549f451a24716093944ce14462a83c944fd07505a2909b2951a252922709b35504f932d16095252d24618ff60c042ecb730d464a94ec5))
(br 55
(br 80 (k 7 14 0x1463890a5c9becd3541c4a359b64429463649133572cb3442e4995991e4f9165194e295c66fb04659ae53b144890a548d94051d51adc50ec2b98ee688d7294ff9088f445213148bae63ba4ad92a6d18987f9366745ca71dcb7518ac9a4992e59abb) (k 6 19 0x1fe89acd0762a6481245213541a6b2249255e5321c29099a99b0b0426c99609ab490733347f59a24a52a4951522f91252913838892a4992953b60b44708d135d522ca9238672448d74cc046892ad9))
(br 50
(br 80 (br 155 (k 5 12 0x1668da7e71a06aed645b9c6599af4b2ec5dcbc6c97280a5480972cd) (br 165 (k 6 10 0x404cca6446dc2b90d73864aaad64908bb68a025c9c3490ee6b84cabcb72ccd7c88d12ecb735ef6449c2d9) (br 175 (k 6 15 0x17b25384c5404315c2d4b329918a5e982929a24862280a24495a956d1390b3a889c26898aaad643564268a0270d2470946b90c14fd5d4555e5c8af38576599aed9) (k 8 16 0x5d9731517280a230709f21cbd7fa2666a76c11b26d15e6b94e5ea242f51238532556b240513564e15c870aed5d6c98d5dd3547c386d2cca64609a288a02892e470a8290b64584c589ab6aaa4b592392f60c3454759167212a2889c25ec4c44ab25cb343e166891aa99564b92e28b9c2d905e9a4992e45db64e62bef6659c232cd7314bd4496c678707f55e5e6f95e15e87ac9765bd812ecdf908bb898b94052a564b96687f59d2f16f55d5e999be5dc845ca544d8d12255f131c244ab25cb34662ec5bd8157a3629d766fc84429be38cb357a1c5ca545d9c64dc4c44ab25cb34161672144c44ab25cb343e59d2f1772115e5e9771311241eb25cb345ca54b773)))) (k 7 15 0x70a42991a4894e4ac9124c889506c2494a34be72c10e1acb329cd5427ca326d39272896087098a89b053349139609224c9ae70c049508970a829088980b342232560b54619766093e224cd244992731d44d46d11a2aa92ad9))
(br 45
(k 8 16 0x29d01364a932caf0d95794e54a245d96e579aa6c9533f0cd21d3b24513689522bcff809b307044a86cd709aa6ca93150cb30c9b2649f2a512264491364ca24a93e88f808cd4ed136885d98ea32dc44abd8ac129235d1d44c3ea83591025ba6e479aa992246bd25a25c89528d674bc719a2b09ab1347443a26d78884db04d114644d2f474a34c9264faec51976b735c97b2db232cbd2eca31a244cbc6c93668c4c3495212526abcc544b35c24bccb35c9517244b360219aaf1be2bca771996c11966888547adc7faee42a1)
(br 40
(br 80 (k 8 19 0x22280a645ea24b924b59364404d138511104d95265e1b268a1eb22cc7f1c659abc8b37ca4a8680aee42564a92e52a224992a4b94059a1a23baece3176af898b70af4396ecb14eab95e81acc35ce64794e3b96ebb24c16112aca926cc843493254972cd15f130fdcc355a2958770b86cc94b955501524294d51986d532195540490d24b21a28919990a22991a290d24a92e6c224289abd6346c57c0e3e24288a0299243492a50a40444532449525c84f6855321d846597649966591265d967771468da071f121445014ca9254a141612659c8449967131263185a21a3e42a8c4c9525cab2cd0fd7c344e1a49525c95552525ac949494d1225b34b2b27191638cd72de965d87faee5e4a99b37) (k 7 14 0x29499354d1304a90d120289266d234555ac8d1264c140692305599c9535f1329c95235d8518325132c52730120355afe1c808c5295c22dca5688a50e559265396089922470983591c280d2460ce73625499101b4a2451e4aaad6441da26a98339c391c30499a4a22548a934521384c1ac901306734b14a4a9a254cdcd9))
(br 35
(br 80 (br 155 (k 5 10 0x2cce340d5d1666bd2c65d9cbb0ff6ca2280a54819172f202cd) (br 165 (k 5 13 0x1826890a6a9be51a06af35cb70cd838ee68aec3360eb3202a4972e3) (br 185 (k 6 9 0x1be872562e4d14ad64819bf2f0b72cede1a70223d766fc84ac8d1385124c972cd0b95d9be7195f13) (k 8 17 0x1172f4e11078d9027f9aa9918a5e9a270a02892aa5864b5916e59aba5db6458555615b2809c2b91b25c89098268a645e982892e46592128d76d9b08d720eb332c9324266aecb228c70a23131ae3ba0f2f0ef21c68a72ccd72b2afbb82ecb390a2270a02995250a32c9338cd78fd7c6b9fe292d91a2e11331189899a3e9ac4c95c88bb2cc6fe1e42354689c28924270a64b966f0c8b97a708e140512204d54cab25c861454bb6c8406d28922379564d9468e12e4d95668238c37ccb83a56689c78d05c34626b3a5e9092a41f465928671a06a9d845da06439966b95f7711140532a4a14659ae71c7ebfaf11d8d9116a92b7f9c6404e15c8688a371a578d08719f0e3bace38eae4460e6ba2f611666b95f770d54ca928547ebf9b)))) (k 6 15 0x4c91240b14a51124cab2b0b05410ff60ce4928ee95860c95123e8c5c294ae12b29cd541c6a329d12315326a94b4918252a92449330114a6aa54839125291329582d11a260912d9))
(br 155
(br 30 (k 5 8 0x4cd3f31c9da8b4b18a509a35917438e3640c5d5d98f2f1c2226029c972cd) (br 25 (k 6 11 0x1252767fd2c929a262d645d1526ca0295152529332f202cd07f344e1366b22cce32dcd7a5976444b9196599fed94052a2ee5e15e5d966e1304b94059aa1) (br 20 (k 5 9 0x314a117663cbc9797430d1d88a727f8c72cdb25ca5470a0238542cd) (br 15 (k 5 8 0x2ecc70c532d426b1742a569545c2142a9226029c972cd) (k 7 19 0x15eb340c6338c719ae5bd2cbb1165dcbc549726ca029520270b348da4a365494e696264e11f525224a9305494e4d13645dac85b9a271c6c6b94a61aecc79789d9ae8ec44ff404d94a854ad29cb84349129cc059a8d1494e4d1a58c5524d1ac8a92965e27301669114052a6c82c4ecffa58c5346b21aab32a4a5978d94052a4059a15)))))
(br 165 (br 25 (k 6 17 0x18ac12a462933012c2448a54db845d96e6bb44d91526c946334c5344a338c2ba6cbd29cbb2dcd73988fd052144501b28999c681abca32dcbb2cef62ccc52f512345c2a1) (k 8 19 0x991c288aa4629aa52952808e168d24629254492b590ff51aae3858f39364315035793e5e94e28cd15b9ae173134bc294e6953344328d76364d72e4d559843abcb729d3f40c43a8cdf71a8444aaa628c130ce38092a38cc72eda26c85460a829c9c2aa8c1264d529692548d730cc73548138da2225494e6026c80b84e3b8ae81abca727c5797268a6cbd15e5e94e51b8c9099a51aec709b2b3136d7146b75087c928e1444a53eaaa3060238d8a4a85db1c6bb548138da2345b22bcb92f4204d55797aa3276b735c838d7335363b9a2bb19a5c9aab324268ab2a4b8d42290c1354a992aaa44ce135da2344c1808e1404d1264a7629b22bc9f29c43946b735c3d8ee5c90242aec439323551a42912b310242b8c7f9113846ab6626978b9385462ccd62a4b920f596687d423d)) (br 25 (br 195 (k 6 11 0x21c7522680a64aaa039510e90a26e145c608c12eda22cca7628a94e49980901366ab5f0e1978d13859a55d3337e4289857a1cbb37c5da566f99c43b5d071dc5d94631a9ebea1) (br 205 (k 7 12 0x305113845db4448512688fb491665d8e35794ec519ab3a430124a2c8fa4a9a229d8a808a4809b355095aca2e2e8e197901668b745e4289dcc3fdaeb3a8eab8cb83a2e3b94e5b8d912f709ae89a3c80ae4689965cb546bbfc6f8ef1b2ae51b8ebea1) (br 215 (k 7 13 0x4bc3450f59174951c24e602cd1665394b2144c14ec5709aa52925315825492a4bd8359d21808bb29da26cd7c2bd0359d0e2dcb314ebb90857d947332d2a15e62a6701345413859a38c9b898df21d6709538d5e43d1c709be90c5d071bed715e5e9ae771665d8c651a9ebea1) (k 8 18 0xd94840e347acea19668960953250a92664a7d2545494e5db444c88938c775794ec519a4392a256ce2664301202689b3552922665e49555344c5ac8ba2a5013652a2648936642404a9668af89dcc26e8ecfa2ebfaee22ece13c41979114052a46d571833337c53aee4217721236d13859a26c53aee2623a5c9c27fa8cb4a66344e151d645ca2280a545c9c26bcbc1c28f35d7619c6345c7721cd75794e59c4c565c260a825ca02cd0c55784dabccb6089b3457659c86bea128a30cd79793950501668496d2cca24609aa68d246aa64d9908d189913aa89929480b34a4a1c95132a49b32115f13b982cd5e45a365d9bf2129237e4287254809a270a42cd1365dc4c979ae28d334392a2ed3f37d33898e1304b940541668af32cc518252aecb390d7d43c3)))) (k 7 12 0x484609532504cb04a9929f55515260976d11c24c89f609a2c50914cd9ab3a43010cb26cbb18c932ce422bc6caee261c2891a470a64a92e59a0ce4b18c9351a8492860953253eaaa304bb688af29cd1628cd486020bb88a92999c26cc4c5998b212662264224b342592631a8d423d)))))))))))))
(br 97
(k 0 0 0x0)
(br 137
(k 0 0 0x0)
(br 80
(br 165
(k 7 16 0x40507445435250d20e86c54629ae6c9a260a2286c7c4258a53da2a18e357e9286c8433473364d7a2a2a1becd166d78d8a93650286c9490a4a80cd44362a80ccc92a3ea4a6a889a28aa12335360da2d9b283106bb95f4354c8aa13335d92547e062e4d5444c12f484b35664553549462c45095b8a4c55454d5011c268a03256b9114d501425c737)
(br 170
(k 7 15 0x222708e168aec8b1725e9c26aacce327e5da66a98cb819a21018d9a287718999c6cb3593354d0338cf2344e34ad9c4d5258d886a4a809631b5be8a8ba569f90152667591c2a2ab2809729aa12cd1111b315576061af112e4d1366372f11fc4a9a2b737534c8ccd3584a1a47c6bcbe2253468cbdb11c4ad46d112cea7a5f378a89fab7095353541e561b288c548dd364b41)
(br 175
(k 8 16 0x344a9304b9314e1294d535ce320659a669f9c6579ae871a271925aca5449509405112f576719666bac4176599af013864a8aa12cd092aeccb38e062cce3ab884d150d456372f10946902495153057a266d72d2d111d5d95e59972d95891d24acb37c8ab5c95a6692b14b93448ab06b24951fb3949344d921ae12e42569715d6755d3765a2a6cc2499b5e5e5855d5b5014ad1d45459a2a54c9492b7c8e9a292a145a4a99294ac166892bfc92c6d454364341)
(br 180
(k 8 18 0xe127692a2a9aa67672669a96792ac45369e4251b55d0338e3e68982384ff868a4c26229a87f94da7a0f614362a92cbc8094642a6a8a9820f34555d513451592a3acd1254cd099d9c35929292b0638e76524c51fe66c969a32d8386ae3212064596699a7e5158d40509505254d4a0ccc99c5d1dac84b95e9fa062dce3b3a1cd61b270d84e33448ba4a8ed652a125525b284a02bb2e4e12f4e33543fe2a9aa4ad11c66bb156247d01354c108190abb2ccd78093368c94839aa92c759a5cd932cc16ed14362a8fa4b0314f4ecb732e06849c75722286a2a9ac6e5f37)
(br 185
(k 8 15 0x2bb1b1458daba84aae435114960699864d03a2c6d5d544af4cd0f590e146e4a88a128ea2a951255d95e6b96e5e9c66a870c5525445a262ac42b2e13064a5c84d1e4bb80a3a9a93584b3484a0251622a4cbc4566653c84d3460af499cec6fa668718a68a9286a22929065e4cc6ca1299a2b2f3c91f18a689256ccbd2a1c2bb16e38ae4e337cbd344c5588792c495a9e871118da4a95aa284a673b24a8ab86b25347149499a568aa6a92b7c84a1492b059a294752ccc10b35b9aeb3a66adced152da928ff35e92a2a126299b4d5c64341)
(br 190
(br 155 (k 7 17 0xc532ce335ce1294d51596592e32c5b25c7f4d9164f95e6b959598af71a1c4fc819365b9c767439ac809726caa295092b6511404e15d9725e9c66a9156898ab11254555d8190338eae575458dcbc5cab223b61214c54be12809aacd) (br 75 (k 5 10 0x86c6c86c5497a7e4fe2286c7d1d25eb1a2a8dc9421589586128ea2260a4b2b109659b26b99b21) (br 65 (k 6 15 0x2134d1966296660b8f3b5c4bd0df90e9c406126cab3870e35b9be5e93f6299a772026898a60a9c8ea4a8fa676722a59b5c92a5699a5f07) (k 8 19 0x20262c24d92e5592ce58e7ead9254362a2bcb93349f2f58283890d35712f4e15670e24a90a1b153053f41f8621b3f222c145507121a6ae25e9c2ace1f5e5b1829fa0e35c86a948124a9f168d72cd0721aa5204b3a7c608b12de9a3fd79073047f99a84d3481172849b2a52dca235d072ae83d34c64bc6b2552125e51a434d3a96753ccb9ae83ced0e2dd4f14e33a67671675735d07c18cd486e21a262ac56722b59335c24846314a2dd829fa0f3b14f4fe762da1cb3ac2aed3486a3a8aa4ae1eb86b98ab118259a7e8aa0e424ffa6cbcb8c848ea868aa0290b37864fc6bace66a434d29a8724a95b845cdc70e6f))))
(br 195 (k 8 16 0x2cce35453340c4353549636998af545338b8878ed6440c81d650e6b2c2689c6495114251daca545655142501445765c97a719aa445a262ac4a88e1929825ca6a8e9598091d4d612cd151495355655d819358dcbc92a6a8ea228aa42267674bc8eb35524551f4d52b475015c8b3a5f254d51d485b232cd70ad658cd579765b865946cd5e9be2ddb26bd842f583b08e2a6ae4959af011619f8da808bdc2b1612305354cd154852526692b86b341) (br 155 (k 8 16 0x1255d982d9344c535488a4acb23ae3266d7159598b3acc9b3f9164b88ea36acacd332de7e57899ab292b2c8b27c88a4aacb2e52accaf818a0a031b2bdc6870b35457b4cc565966097a62cfce31c699adcaf439ac659252e5665496e5d98a689c645d1d080ace66a8c96b29524a838af26c9f6884d8d6d95b966719722dcaf38d11345aa5e8bda0d5322a52913331115d92eb36b88b35d8ab122a54959a09728e88da6725475c22a5332675954541809155454d1c48526612cd17760c88b1b611665dd9ca8ac37b2db152128ad7606455092dab0b06b39165b9970338eae16f7b0a0ded4557567b315d59e8d932af8338e372f) (br 75 (k 6 13 0x146ad15ec52cc4054a629beb71c2b0a9ab91c258aec3845ca0ea4cbd9645525b3962bd2368ab5c8fa9e97a569aa3a8aa4acd2b25199ac110392a2a8eb645790962a4aa4a1b21) (br 65 (k 7 13 0x37cbd314c10e384a9e4269a32cc5305c79dae25e83d94a599832118ab1d3adc869fe718d138c9bd7d9c4cda2709be5e9826cc1c6be2a3d966d72928483fe923fdb284c84b14bd6e4be0e25f152cdafc3) (k 8 19 0x92a1b1556c6f9762dd973f09b5b93e5eb05070bb4cc275294353d1b51d338a8a727cb7608a6d5cdf2f8a7b46bb16ecb9f8b3b2cd9266d751d664fcc1c6d33838d759c659a26696ea523ea48b986a573f1b26baccc1292a1a1b1512b9fa8a45aae8da66305bf07d789facd034cce30a7a68d759a7e60a0e409674f8b452a7e60a0e53d5355c8fd9e9a5118c599828392f28d2154e9a751ae5994a4093e2cf4d2894d3a8c7b910353e76872cea7a7e4fd07d790759d4f55d5d3ce0c294ad6595765d475d94e335666bb87ae47d4f4bd2129c672ae9f9c67721c9093b97adc70d1c8a8f659b5c97c1f866f)))))))))))
(br 113 (k 6 16 0x11f52410ab727cc78da72a688ed9ca0aa33d12244d659613e52b2d9b092a44aa96669aa54c55250cd1e53b3fd5192a92c114a2bc5b95f1d62982305aa2b4c1294af255971118e88a6a95a2f01) (br 129 (k 6 10 0x9292a5cb644456692b145b972d510d4d5256c98abb04cab4bd316126084aa5ec2c250d565724449792b1527a9cc7dc2cb24a88a2aaf) (br 169 (k 6 10 0x2cc8a915202cd4f5777b2bc3663a88a563fccd8ad5c8aa229aa3f4b1662cc7b32eaea5c24564cd4f63a4763f3f) (k 8 17 0xc726c9f35d1b1365291eaf22a2f48f274a52de36254cdb795ecb176a594b8483353da2adb5752c3853ba5c4464c4322eae55ede578cda5c2452e12426da4f68a66cfe3e9a85caaa86cbe2a2648532cb7424d93544392b118e89caec9caa2c70e1549b29cd5c565c2809779cd2c6b99a7fc564a32cbd3549923e9da228710a659bcb70d5264da32d2267111aaad68eb5cb58cdaaa7c5e9967091147cbd2229f2ded65ed5706f4389e31edf2e27d7647dcc5e90a305961d4b788f0c8f8d5304c58890a30511659095ee4c4ee3e354c588909428911fd7ba38dacc4549f95ec5334d7488ff23ccd35cd5368fe16f4b4fcbb255b224a88a6a8ea2b6f22b514248496e6ca0f4b23e8ecfc659165b86d1fd771bc194b23b3fd988d96e6099a6a9b247acc9b11662b5c5993e5bb2c668b7a5af6af18a6c8d72bcf63656e7faeee683))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, true), (100, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, true), (100, false), (90, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 0 := hmem (91, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, true), (100, false), (90, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1.main
