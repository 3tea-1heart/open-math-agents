import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1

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
    ClosedState 116 238 (0x500a0001000000000000000000000000, 0xc740000000000000000000000000000) ∧
    ClosedState 116 238 (0x500a0000000000000000000000000000, 0xc740001000000000000000000000000) ∧
    ClosedState 116 238 (0x100a0000000000000000000000000000, 0x4124c741200000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 140
(br 142
(k 7 13 0x1234fd0311a1d452972c5635293e97b5d27ea28752949797ec5aea6497ab235c97b163e958d7314db81848d64db4be4f332aabaab29797e6594a33d2aa71a663a7e2cb2350eba5555d566064bd2b999455755950d332b2aed1cbdd6ca1a8e9daea6dd964f2509d5d4754950e23f332b33f23eacc9cbb4a847a84bb2dcb3295b6c3)
(br 107
(br 143 (k 6 11 0xb7a7f6b17b25d16b59435da7f5d097458b617b5949d76322aa972a4a8cbb2ce7695ccc9fa4e95976439552e642c3) (k 8 15 0x24a538a55056b12f2581cecc8ad69daf73f2d669a76ab8db9f837a4aa0b6c8b10292cee073713db59b65d95f33d3f9dccc282bf2832181cac519762ecdf2f2d65d9b62ee5e5acdb5ee7ea184fe677b18699d94619752f9dc1c5352d4955d3e92dc08aec554948a8a2fd4a5e8bf28f3b5ec2bcb7284fa62b6c2657f2b37ab236cbb26694a8f3b4ac4ee425f9b6979bc316426d9534ad7e4ed8b978b44e8da3a8af2858a5e8969754a59d18a52f44e98a3c9424ecbf5297a591256d97e909d6c327))
(br 149
(k 7 15 0x17e516ea57a43271765995f3b24e17e4ac9d034bd214fe4a59d2f48682ff24a99ae40de277272ed338fdd5234a852aa4a6a8abac9cbb5887fef493ea49ddb4b990b0c2968a27639a8f252ca62d049fb0d33938bb24a61a832712f3f7fa46db28a5d9729d890962bb7fb2c58a5ed3)
(br 93
(br 101 (k 3 5 0x9da468fbfcb9) (br 105 (k 3 5 0x12f12f919419da8eff) (k 7 15 0x5f942a51274cce691a544bd4151c92ced6352897256b2494531bc4aa65725789da5ea3c957928f5d17e52ab3417f84ad868a0d639a43272bd16c529c36cb15291f3fd3a5397247cff0a9579fea1a3f2324e7fded2ac3)))
(br 170 (br 127 (k 5 15 0x12a162e8c945f56d7f29cbb9636d3e8cb0b13edb4aa4b7024ec5fc8d67a29d46999661a451f) (k 6 13 0x48c8da5e83a473b24a142549631b9d8a3a5465998d3996958f93b918ce2cf1b4843eccccaaea9dc8c9dc7cea5657ac305391b5941891a0d86a2922b9)) (br 72 (k 7 13 0x2c493a767516b4ccbcef4cbc2a545c9feb6a765ee4f2516230cb939a467f89e162c336e4f4547c514fa4a94a575810774a94b2711f1dd2a53c55862e4ff6590369d8c30d3b4bcff3989e5957b48c99b6e4e81a3e4cc49e3e839fec332cd3b1e6c4aa4a3fc8aaba88b0cb9b1e3448d1f3fd2e2cadb93a06264938a18ab0cd332ec77f) (br 58 (k 6 12 0xd32bc8da4e49d1b8fb0d4526e99a464967633e4e1334557541494c5594a732dfe1fe3395e47b6cb2d9c91a3f3d4858747) (br 65 (br 198 (k 4 7 0x12558c8fa468aaeab2a4ac3) (k 8 15 0xa6a4eb92bc49e4a52b0c30ca74cd4a30d334a98a4fe4b3b0b131c424fd2724f5f2fcaf2cd14162a516ec531d339389db155e29d722bcb9a295f4fd272669fa4e63c7d876307d2f64a4a98a24ac747d721546524e37a551f6188fcec992f54a2fc5c9872714b2f40d071871fb1ea45c95e61857c6d675ad7356d374cd2341e8a47e7612faea3e99c9d454eca708ac6d3331e3e57b0ec79b14e2e4c3bd9251893b4dd0747d03b28c336e466592718aaf2e5450952864e83a3ec332ec77f)) (k 4 7 0x32cb5a7665a66b91b6af17ac3)))))))))
(br 98
(br 142
(br 146
(br 165 (k 7 15 0xcf264ab1b691a1c7315a4cb5c2d5260aa8e91ae4148f2a5081569765596a4e8e62edae5c94a0d13a5c93b5296a390ab4ee0699a362655991b4c9dabaacb022bb3b5f547b0db4b2a8aaab02afada2aec294a472b) (br 109 (k 5 9 0x1665b9567d1a45b9cc93a6663a368715a4a96ed711b4cd0e55a76a5) (k 6 15 0x2ac56d264796e959765594a27fa3634c7358822ac993ccbc93a66292a29e5695543daca1cdcb46c6a3e18c5121ccfaca5445a0640d23ad8c78d9274fd034be5655976bf)))
(br 153
(k 6 9 0xb556ccb161a58a12d6432b48c5a94291cdd1f13a34f0e2d4a152d2f8f95948e6f9114b36e5691a6e52d594be3f55)
(br 90
(br 164 (k 3 4 0x254972acaf) (k 7 15 0x99132592bc57a84a8a522047d90ab24b9962651f639665789955ae4aca42c0a524a6564ed2983a3fa90af284b9aaab39d11f97a761f66e8389325cab5c95f9111f4accb1269d99e5b902954dcfa24ccf2dce613a7d3495e24c812ad7361))
(br 167 (br 62 (k 5 9 0x26e8fe15a9675611665795a4cd549b856946879115a5293279) (br 69 (k 5 8 0x2fd0ea10e23a8f240accad10e348ea6790250abc49ab2a5) (br 48 (k 5 10 0x4c8f4511e4a4b3aa10815acb733d3ba59b6acd84509895453355) (br 41 (k 4 8 0xaf33cb72b4b92049da94439079097e99) (br 34 (k 5 10 0xbf6154912a3a9022ccd712ab94c944151323d0991edf45296e4c9e407a995c96e5795b55) (k 7 15 0x792845c95e3a95a21d023c9715148fd3543b114a3d5544e95a35c732e4f6678f22bccf3a85a3484ea1cb72ed039514a5c9035d2aa12ab917355288c7508cf3ca64485295085cd454d5742e652aee16d25bd1f24343d495d547222964ccad37a4843ae4af28469132812b6aa2916e569724093b33d7d16ea14e93b529274bc8898f672fd3237)))))) (k 7 13 0x1915855b5543c94b4315737107528af29542126529d42d534abb5a2c358b74a8f240cbb5f937908a19aca89e49ba3e41a1ca8d9cb2a46bf486ba1ac79254bf0d65b50e595235fd7521d88b5a5f1f17f2b2bb07d189bd75550f24ac7c4392b07ca92f0ba90a0ebdacb5d48f0e99)))))
(br 107 (k 7 13 0x267434ad2524e49e7633ca599a525053b9ba57154bc8705295b1592a56a1bfca189ec0e569792b28697a43b90db4cd2150657a393c445dad692a66116b7cbd334ad3b8a9274ce231f0a7d2c45c867ea18bb23c7f33caf9d9454f54199955505515153d9789fa6725949254a4a524cb733e3f07) (k 8 15 0xbb2b5114dca7a66a2949a0a7b2b4952348456a231f1764b9636399f1b12b9384f53b95c9c54956bb08b33c5a95ab62a4ad254a495c9c2c53333e9f1181893c94ad2ed2b8d8b5ab6b19568da76752ecad83abc839252b5374ac5054792c6c8dc8d1f40c99a5ea0ab311938acc550722b4927a95d051b12e4797695a8f259d848d2f2ad3b95c551141e8aa524a5a892a565dc860649c5d86f9588a4f4a74f17695a8f331f62224abb83ae451cad25ebb928ab51cbb9092713230aec95a6f335245dc963e24ad49732b51cbb818a7a963e85dd2d63554afa0caca7cdc50656c8ccc998faac92ba0a8a9bc9caa9414ce56acc845d8fa93a671f8885296b255545564abb4de2aff)))
(br 146
(br 92
(br 158 (k 5 8 0x235694b533090a374a5c52196ad3071216b95a63c0d2b) (br 148 (k 5 11 0x11b40c40d1f4a9692350f752ba5da06bf28628f832463e9ba5699a4681d2d2f) (br 178 (k 6 12 0x810a33847a14881969f4651b4a582a32a649097e4cad4969021c54a2a8a520555328a552c81484da488a55a8e4908b2564cf328c32965a25b592896a9d) (br 87 (k 0 0 0x0) (br 78 (k 6 14 0x4a5f5691451d236b2870c32ecb71b4b3a5e0c4750f75029144b58ea0683cbc3288d9696b210776b8c663afc328a2969a65aa8c5aafacaa3a1448a95) (br 198 (k 5 7 0x4b5ad2aabea5a952fa5525aa514b8e97eaaa56b5) (k 7 15 0x26ad6ad2bea5a9515a6d24455a349691ab495670a9452922b52f2655ad4d51d0a45119e40932d6994bcdf52d4a9752548ea563d1952d5284ac752b5a9845aaea194b51f4c290ed44a91a5a8b51c4c225)))))))
(br 86
(br 138 (k 7 12 0x62d1f4dcad9769da568dab2af2768fa6695a36c328297ab69d861a82db296e24bd3bd4b365da572724e97a6e28d559f9968f986ff03153e761b7414ed5b939595566694a564ee5e12c9da34a37f9334fe3ed7) (br 129 (k 6 13 0x8f28ccf2bc371be769fb5ca48b4ac38f0a2a19c43c8ea872ceca1d5810ea5ad2561d08a4a7eaada5816c93f94961525a55f53b1d0bf36e3a5288f50e4f1b) (br 131 (k 7 14 0x99a7ea346c4ecdb9f95bb78fe4ed2d5195936cb18d8519676fc093c474cb36cd72ad1609f3b5dc67b5c8716b2f5188b53e6633e3607d2d46f27a8d3346c322450932cab08b6ba8d1b1ed2c54e769194716655c7e96b78d73fd3b9f8872ad4b2c53d9993b57a362accb2766bd2d3346d469710e5894a1143725e8b6b97b22d963fd2f6d8af2ac836194ebb) (br 141 (k 7 13 0x31e4f68c4bcfc8b13747d0e52879618c384867de48f50d1f938c74fe774b08d4b5c261a1251e4eb108f57caf4587647c9e49d1fbd8b893c47a2f1e4254b474a514ac32bd8f5910e2ec8b33cc79395ebf097579864dcbb8e857a7f7950e4edb) (br 132 (br 127 (k 4 8 0x2ed2949ca32744e89b5917661996b124ebf) (k 7 15 0x51decb33583aaad2c54cb350d1d5d8ff6f14728e9651d2eb7cfcc71765593551d3f4f56fad8bad651d51e8626a8e8e1584b5a39aca387697270bbbd98e9f8a3cf4b1274b593cec4ee96b798e35d1d93cdc4594658a7a29291a5a7e475470f458df4b593ccc4b9335daba27ec325cbb32e9625cbb5894b2ed7f23)) (br 142 (k 7 15 0x13f094cfe3e4ed3f2f58e5a5294d51621d3b9bd2ca5a7e91a5c22e3ebb23f3324699a7f2f2972b2669fbfcb0ae22e279564a5da57d2d6ca2545bd33c884aac92a5112a3ab2bcd6e4acb23a55f448ad53a26a52da5595f43e9e5b327) (k 3 5 0x518bb28e5f331c327)))))))
(br 56
(br 142 (k 7 14 0x294bd25433cc32ad3a4a52a5e944274a25e9693e94bb91914e97a94e94ac98d1cc394a52a5e8f44a52a529e453e52708724e94b7d0c8d86ea5859127ea4ab68fda4a1dc4391374223e8dd244d4d71a644254e8ab9488484a528c29d2beb28d) (br 149 (k 4 6 0x15393a07151359394ea2c6cff) (br 107 (k 7 15 0x5194f334dc19e97d2d461b6975297a5785e9674b56ede4cd4b17c7f2bd2f5d8af39c1c99a77152429d8b3276a32f4a5a592f4de2a2352d2449d2f4a32f6a599884a8d152f67f1f0952347b519355988d5786dccc46cecaccbca5d062b2727653d37a086cced41ac84b9026cced3f838952f64303) (br 163 (k 6 13 0xbccb45893ba51957d2425fa964695b5856552cea49c97419771b0a1b52bccb48d5f613234bc54d3b9691abe976ff12e0ea97c5ade296965dc1c4b479589765194b1f) (br 93 (k 7 15 0x4a97e6b212a5a669790991a0e81acc8da5e81d0c2cdc261c7c2fcd62389d1fe57c1d1540d66292a5b855330e3fc512f65d072fc953588e48d0941d0359a868fedc5154bbc8912750941d035991b40e868fea43f8de238ee8fa865f94e12a4097a871549123ee159e6cbca3e619c38d) (k 4 7 0x156254d64ba36e1206d32b2c3))))))
(br 50
(br 149 (k 5 9 0x24e618a5265c31b18630ef2c0a5323484d740cff) (br 107 (k 7 12 0x1769dccc99a6ea0a7e1be76141af99f4b4ed5b939334bd374fc5194b3b8fc542ec4cc9d461473349d66538990f64393240a8cb293294ace3f091594e92a5e94b4a53d50446cdc94cfe2b030475194a2fa3cb4a9ed6521505712c8952f4c7a9442491aca8290a77222dcc3244bb0775d986a514a972f639a8c97acef307) (br 163 (br 131 (k 5 10 0x63d99605374852913daca42a0ae25915547d5d41976291fe709877911b47a76aaa3f49) (br 127 (k 3 4 0x2eca72fd1f) (k 6 15 0x951f4bf20cbb17916c9d52825256122d4db1e58670c6c5253b3b237331c33712a5f9763853b8dc845f8bf29e13234bc618b5296131f))) (br 93 (k 7 15 0x32c2f8de7fa5e2757f791965391d43186708953b97e2a627916a565c7c36dfe2f922939c2b312fbc88e40d273856612ac332e3fc512f13abfbc88e59a8614acb30e3fb727697a46a18ff30ccb8f91f8da07a90a7256f240e86244e1598c32563f7f0551cd66519225b9864249132ce14697b55) (k 7 15 0x4add4bf5652f28a61a12b293a94de45d692a0aba8aaca4e89b9125e90a2ab289a949044eaca5912a5a91a4ed1b47c53c8c519b64a97e6594eff03090246a54995997e5e94ee12966db0ceb551a66798641d1f0ea36c87b2aba30c241d5a681bfc6db0eab7f23e8489a948519570930eaa83)))))
(br 44
(br 74 (k 7 14 0x49c5f522528ea2772747dae5057648e571515e4b470a8b553a861418b13649d4896f644971b2beb84736b84107a55244a55dc1c2b2c3488ea5d94a958579cd2332e8a0e7472ecb593891121a09d52b70c6c525595c65a47cd7b483aa6b7926ad9aa96b09090d3dae48a56aa8d7554e65ac0cc8b02237494fed2b89b93aa6a145235f4732d53b1d) (br 149 (k 4 5 0x2cb1546cff13b6da5f1d) (br 142 (k 5 11 0x6d58d184d9274b884f9db6c871e4519b63c8b52949db09234b2d24ecbd59) (br 107 (k 5 11 0xa522a5114a3d12121e0e9ba5e7fa4e4dd2f49e2b4109dc1d4a48cb42b31541d4a79) (br 163 (br 132 (k 2 2 0x29cb5) (k 5 15 0x8db84af4fd4553c4eced374cd2f23723276a7a5f210f26dc9c488f71f23eff)) (k 5 8 0x1352c45194e4bcdb5a8db4c9627519c588b127458ab297ad6e291))))))
(br 38
(br 62 (k 7 15 0x505211218aad28fa12d74acaca131d28e46cff40e562cc9d20e84abdae5c5092549d4a63a2915d4b6e25656a2e2e0d573256612948d74ad1db48914acd7475091ae8ed67220b1aad159932a3aa3b91425290c9a166416b3391425694a48a3fd27474d723b59425299b846abc9929cab9090412aa596242643553a858a43552750640cff958db16655d2d592763b61) (k 7 13 0x55385094741be829e8d7556b2b4a12424528ee44425295a5912d355c7a429b8a74254b6b8bb2d5218f9047098f57976424d75396a52d1f424849227323ee12d5661452d2d53b490b52c58f486aa4e91d555212751e31a30a524ec747fa4281cacbb5991d2ee3f61))
(br 32
(br 62 (k 7 14 0x254a70e63092e8aa068314e418f4539565a92c4196a67162b2a2a9489520eaa29c95bfa449491a2c4a523696a9ccb3a9334bd210c24bc6d1f49d0647d2d2d47933d1c93a5249d2951636819ff2b0a70a691a1337065a50972551a28aca87114ea33b695c5816d4d0d84c2264a56c96994c7422c70a54915193245509579154747523b6941d2d5294ed7) (br 107 (k 5 7 0x1034551d10e9ba434f23a83a567fa3ee107b265465e94e73) (br 143 (k 4 7 0x16e5a9475516b472ed1d) (br 161 (k 4 8 0x16a959771b3fd2140c3aa531d) (br 188 (k 5 12 0x2aa7520c912ed2f4ad2125690c9c48976ff11baac5503) (k 6 15 0xaca92b0a971517684ac470b640c2453fd1540d1b20c5b14e87486aa12d3a8ce4516d21a3a564a63a8f))))))
(br 26
(br 164 (br 90 (k 2 2 0x45461) (k 6 15 0x14a611b455234510a2911e4408755048a368aa1491a19f6b2492247491294f273052468da2a8a23c922294292346d154811e49139e9c63cb383a5693a068aa124b5698fd3ca0afae114ecb)) (br 188 (br 93 (k 3 6 0x14a61124912346d) (br 149 (k 4 8 0x26a70a8a90c6d2340cff) (br 163 (br 65 (k 3 4 0x46d74611b690a3f27) (k 5 15 0x17b594cb384eb1b4cd374852f48d1f3fc6dc1c84a0e67)) (k 5 12 0x1412829511abe97a1f58112b091a56d30d4511f4ab84eb5503a9b28fa5503aa99c1635daaa0683)))) (k 7 14 0x95a3e83554d74742c4bd294c23e91a22845408da364f295052468aa288f22ed154ad2740d1fa7855475092974e282751548d1665394a4914a7939909474a547e465f495a3a79144b17091d5a82c521aa9d4a091540eaa832067fcac3c8612756a46ab2aac744997b385655195e5394a4eb5cfb61)))
(br 20
(k 7 14 0x424af2367fa072b256bcaaa8fa0c4ea42bc855aa88d8f966bb2da45507529074bd2b49e8a8485793255424e627a94c1d274ad1f425c2d71665296a237615265214a61c693b1d15e5892741d1f12ec0aba93a3e83a384c93a5b95e52af3072669da5e93c5456e4ea1a6e999ff090a52dd15a58ff99c7dae2071528b1b3fe5658479144b293ab51294a84a8d55429f695b5715853a6ce463a7d)
(br 62
(br 188 (br 149 (k 4 9 0x5053593a8b1b48cd740cff) (br 107 (k 5 10 0x25d5d01e91b4b56e4e81c544f5915a52d93c245192e4e9665794b0709145696458f71f) (br 163 (br 65 (k 4 10 0x2ab1b4853754d334bd2347d07) (k 5 15 0x4a8c3424e13ac6d374cd21187234bc7098665c7c8f996ff19653c1c254cb29cea4b09584a0e67)) (k 6 13 0x1596948d4b5415148a96248c4a97e538d365bfcaf30c2c63e83b8491a8297d14eb552127098632cb52546d4899c30ce140eaa83)))) (br 176 (br 107 (k 5 15 0x25c054a2228d2308f202a8c248e6a787970a54bf12a47adc83abc5ba742763a83a943ca82a7) (k 6 11 0x23ea093b46d1f16234b0c58b84b292b09aa9d4384b1aaa0c8da067fcac5ab5a52f226e4691e7425a47929791c686d97eacad4511e6ca52e52297910955aa6aa2da53b1d)) (k 5 9 0x11546c8340c5652f49e2a455815a63e1452d84b5c8acac14479b2b42295b24eab31d)))
(br 188 (k 7 14 0xd72ed272666b9225da6e52ca58c3332ee3e0b329cafaa9d483244bb9189151ce12d64f092829686d488911851f4183ac2559244afaa8a1b84a0a9694d165647d771b282c891a4acd7288d7294c31516b03) (br 176 (k 7 15 0x11e4ec746724284a3a83123484ff40d1d66c41e1425c5cacbb2b2a29c284a3b5514b49e3a5dc7c18455635292763a958af5dacc1851a2a85525cc328981365212b3154a42dcbd28a748f20e9e555915f47952d034ace620e8e9e4550e49ea4e8a945c2d7) (br 212 (k 6 11 0x54751b4451222951d3c8da41d274551b2a837c1d2b49d034551b308aac1d2b49d1546e963653d2761349) (br 164 (k 7 15 0x40d0750c94c7c14612a29965a86b91f074ad2746d1f70e9420e367fa0e41daeaaa86294bd2dcb54a63f8f08f35d4e468a257a1c53cd75c555ac922a288d1452d5c491556128e8551457dc891d4244f1228ea531f398aac1d274752b47dc25aacc47722dcb4a53d5996afa566823996a9d) (k 5 9 0x849d4265c284b5ca0a3e84ab2156aa910aabb4ad1d)))))))))))))))
(br 92
(br 158
(k 7 13 0x234ad1979528ea6d54aa99451c43a74cb6528e9d9472ecad9aacb2723e56a8e9ba6a99a5aa52462db1f485234a891cd4ca35cbb2b6caa28569771f52c1d2b04c986bb52d3331e3e48e571113329e4297a5694a4e838c303)
(br 131
(k 7 12 0x14b8dcd54526b2314ab6c74acaa29aa665b5099692d4d63e515594b53591a5416b754d4baafb6d5248fe0d2b292360b3b6b22a4ad4a78e899b2e3ea3055ad63a91cbc5d4968cad2aeb6d4a8598fb1d5856a9a89d5d48d2d6f321)
(br 143
(br 170 (k 6 12 0x4b4ad4d4c32d4619214c88ea8e8ddc48ea6b235ad442d6a24ce858d12d4a96a132951546d2b4b5a893490ab25f946152253e8da4d55b652120a3a8a563a3431d46d6a61) (br 182 (k 5 8 0x4ca74ad2d250a5a9508a4ca13750a38ea5646d2231d5a90ad45aa22a5) (k 7 15 0x253756944ea9432ad25ad9499cd496a424ccc31774f9a8c3266ea1864c9944525aadb291b5a8c32d499528c32ac952d4a5849a588de49489d4a47d96929474a34856aca8aa565115751d52ea452b2aaea3a2366ab28914756b9d084a429d23461cd4b5329211765acd51d6858d25a8ed452a4ac913e89b912eaae824d2a5f946b5267958eaca2b493abb1d9a856cd4b54254b61)))
(br 149 (k 6 14 0x972bc5949d908a5a8a9296a6a94c0d45061d844ad25a1134618ec9c2fcaf25d6a539964fd2161a671b2a253d6baaac3232665493329e069385469a4ca548748586659a711) (br 164 (k 5 11 0xb2aa3438ea6a94c6cff11d57499a1a670315d4de4f112769ba5a999ff09) (br 167 (k 5 12 0x2daaaa8eb2c74bf4dc4ba425dbfd111ff2f1454a54b2ee872724296a4e5463b03) (br 170 (k 5 10 0x46d452caa8c842d6ca4b53b4cd45a8c7491a6f112372f1518ea2290bfc2d6428ea2303) (br 176 (k 5 12 0x23b2316b211658e95a16a529424695a1ec74bba1c6cb294a93a469aa42ff2665396b03) (br 173 (k 5 9 0x56935a1c6d2924e99c24ff11b51e872340c4a686b294b1d) (k 7 15 0x5da8e9bc8cb192948935545094a55a5dc6cff24e91c442d642266230315f4fcbf4de3697a227fa076726e30d094aaea0c3d455949d5d4a6871d40c93a36a6c24818969b8cf215a911528aec45294268b6d))))))))))
(br 86
(br 158
(br 132 (br 131 (k 4 6 0x32b7561450a955526b29) (k 6 15 0x5a52708dd294293a94a9a4fb56544ed912855352e14acd54a59525064f3728eb18e19da9652e83352aa93ccc52b6a283274eeeac2aaa99cb499c4411ccb4eeeac2a6b29)) (br 131 (k 3 5 0xe130c99976a5c8d29) (k 6 15 0x30c9d863d3d865053322cc32b2a0a66618c4aca5e4dd4ba091ca0d3c639869d9772393a5715115619156ba4f1f25e96ada9594f9da4f034a4e1)))
(br 176
(k 7 15 0x5753556555525332563853749d1f4ae6b1b2372340c32d7f9da6a99929207334ecff26a99c7c5d98e4b91b23252b293b27a19854d6921c3032aab296a61d2c52cdb46cccb2a6a99c9e5629f4b29694d745969e99abb279bc748dd049fa6a52d23046abcab2cca36d8a0a8c7f55d3f65bfc99a3b2714e81a4e8fb5ca5d3e6e4755330c4d52946b5c9ac9e57152ea26f552763a49e82075a1dd65309)
(br 164
(br 131 (k 5 9 0xa7a6a5a94e61c749ba6a9989d134d996c2413b3b4cd3f8494b2ed434ed2f8ea6b1f2cabaa6b29) (br 143 (k 7 15 0x25ebb58d3f49c4a511a5ab2978a52964ba228aa5697bfce1b5a2c4452946d175d0a14dd558aa6a88ccc444a9cb529a5ab2564f222acb3852ac311d7094b25586b514a2351daa84453ba5d55670a36c5713665a99a76a3dd4b53a89a1d53b09) (k 7 12 0x11d4cd294b5094445749e4ee96475798ac6d2f14b5985a9c31b21260e3763bc93b6bc9c4ce2a97a5a939c28dc0c187652558593a6a176c3186b529d5d4ce362d4b5b0e3a2769fc6d114cd2d2eb2784d0c9394b16a61c9e3a9491d8186196a99c9e2a49ce14be372b)))
(br 188
(br 170 (k 6 14 0xa59772d4cc9a93591c1d2b046dc59591abeaca6e4de6b0914b84aa31b40c81a5e8da4630e568faa3115040d25ecddfe27f1f40dae61a5715) (br 138 (k 0 0 0x0) (k 6 15 0x52d164b9772d24694c1d2740c70c6c83d655d54483d0440d2746d2329737b2a3eaeab2ca92aa8c442532dbaabaaca2309)))
(br 194 (k 5 10 0xb5c8cb5154a5595444aaa2ac94a8a9c4a122284a3a8a915d491d45507c894355) (br 200 (br 131 (k 5 12 0x30caf296472d4bc70a3735186848ea2a96a52b4ab2abaac88b2a2b526aa730d59426ab1d) (br 149 (k 5 10 0xa58aa52d06ca8e92b11454595331334696b511332d6064b8e8c1d3cc3506228aa3755) (k 6 15 0x50f2ab2c6c48d1bb2b4a4ac445c58142686acabb1d2469bd451509bd2d6f48d3325cbb8ea829794f48d2f88a2a14f51365114de060a984cde3755))) (br 170 (br 80 (k 4 7 0x75b8ad31d0ea128cb110b3b8a83151b335) (br 212 (k 5 13 0x46c2669fed569204eaac9b31d0bbe05995c63a6cb1a58c2491a5e8fc454126f15) (k 7 15 0x1094740968258aa2accdc3852a4449a54509445965466f1f222a9cac3fd358faa295a068d847cea6c905434d51b848753645ad4599605095643aaa26cc1c4a8ff4b9771f041b491b2b041a8aca298e896a6a97b42a8ab3430c320cae222d53347e2bc1))) (k 7 15 0x32b65b8ad32d1752d65b091656565b1125a0cb2db2aea5aa23512ca84ad3294545c55996aba4b612594b55765288a2ba950429ed284a825f52d5c5594a4acc2484a4e95a068dd04a09c3a54a8ca41c96c7d1db29695454152a2a7117594a124a62a8886a6cb1142682a1))))))))
(br 62
(br 158
(br 149 (k 4 11 0x99a7e4b9ae9d9334d53b9394e4ce0691c5511) (k 8 15 0x145a32beb8a9aacc553b4844a8a38ac7d2f44490a230324281c1c29f15565454ecaf9190758caf908e1655775653b8fa2226f3b4852d4460614d3ac7d2d44613552fe5292aaa855194952964e9b861a9e57c852f15f2347e0e88893c851181d1cb19b6ada969d857eb6a5a67352b69ad9612255154cd434ee4255565059dad3799a9628e77158f84dd17338894e28e9dc8456eb3334b5292c327446062db214bd1f56e0ed7))
(br 170 (br 74 (br 131 (k 5 9 0xea8dcd458d152f0d9208b28dcb51f0ead0963212c25af431d) (br 143 (br 141 (k 2 2 0x4253b) (k 6 15 0xde5092c61234d732c7733c831427f0da30cd732ccf99a2c284ea197334ee2a6c8cbb7a5c35d3b8aa5a9aa3b3f2765b932679b2a3)) (k 7 15 0x6ca6696a4269c253b474e135c8e94b1662aff2228dc0c4553b50606969158ea229a9628dcac4ae2a848a3a66e4cae3a4ad4b4b5354451d81d3c4264697a5699a060eb09565454ad3b8d891a36819d63b43))) (k 7 15 0x8fc74d73fe6e6190341d2b47d0648c6347ca931d9628d2f2fd4e7506ba1275094350ab3a9336590a2215d4876a758e9114268a5a93452c2e96b2f7263a611458ea82d90631dcde1fe95a3737a593b6391d4ecff30e3f15)) (br 149 (k 5 11 0x4e927b296b1d16e49b66d0ad691c54a513a5fa2ab3a374517e6dcd541) (br 107 (k 4 8 0x23a9ac9d214548ac0c458f69dc7d07) (k 7 15 0x135295450aec6e6e999fe36cc393a064dd3b4ccff40e9e34ca783852a6ad7a2ac78fc7483a3e36cc730c7fa6f4f1a653c1d1f8e8bc34e3a8391d4863e4b13730d2340d278ea3e8399c90a2a81a4693ae257e3aa79354863e83)))))
(br 158
(br 56 (br 149 (k 2 2 0x454c3) (k 5 15 0x528952964eb2a8a9aa6696a422565247d2183a2a81aec12b755964e52a6e246952960e4860747)) (br 50 (k 7 14 0x30c49d1b090bb4247653996a50ea419766192b2ec4d5596ba57278aa52082c335c6b96f2fca98aa9452a4f592961362aa4b863e33a83b864224299a5e95b8559256a54a52741e062573352d0348d4588852aeca5a5ca34fc30d76205594d5ae30ce129535a3c9cb1a82aaa4296a2333312aca4294c1e1295) (br 44 (k 6 14 0x83b5c81cacbb30a49a0c0796b9425dc9c50cad558aa3e56470c8527446061d4832ed2147e0e60c7b2ec28250cd5ae5da8f27444b0a3f0784a54a29451552a26ac2acb274cd2d4451f8494a9d) (br 38 (k 6 13 0x49d45424a2ab2709ae0ea97906e135d298385535d596548ab863e35d27818d7516224a41ed6d5da7e5b6971f166a687a1cce1ca94151d4f3876ac2c9e12950e14252a9d) (br 32 (k 6 14 0x35caf424ac9c22864e91852cea41a5e94b84d747e0e385074a527818d7514c388929176a394b2eeab1f135565aea39772784a5413b50c563e93a0648e0ea5) (br 26 (k 6 11 0x8b42488a0e81a942a94584a74a2ada708c1c7d21838e156527296068886bb529d8e14ee8e5dc9c939772944452d6f49f065d872b6c7e1295) (k 8 15 0x455955148fc24cb111959076b88b32d764250323f8524d06a51865383ac9d1147d4584a7452ab2708791c341674a19392b9194720cbb2671f4860e276a514a97d64e10ab214a52741e0630cacb5d4588850cf628732b6aed3f52c36c8b26b4b1435b2b3436b8a08f4756a576143752f335a3c9c5d87b35e3f3314b0e56d8fa5a2a4a194c1e129514e8499556429ec2bca92e12234514296a925e561524a18f850b5cbb51e4f094a89920ec320ea74254a1d0cac55454251a4266a368a4b848a9c2cadb545054b5c8310eb6aee3e26ad72829aaeca6a6b4793c252a23e4552306542bb20688d1c8aa232b0a12fca98aa2283b5d4a29)))))))
(br 170
(br 50
(br 94 (k 3 4 0xb329dc321) (br 90 (k 4 7 0x3fe56187154b44d48a1295) (k 7 15 0x87244d732c36ce60ab1f41d414d511618a74388aa8288b0d3b48895a5f112ee95c54277598aa5a9aa231f243076b883c852b16e54c5411ab333ccb998fe4ba7ea4a6a5bc7dc228f1f44454c6c439c323246999fe10f2d4463ea48879bde429e4696a228fb661295)))
(br 44
(k 7 15 0x4753b30c28cdb3ac24910bb4de461ff378e891474838a9378891d50e5e485354b51147606565454ed1d2768ecde3646cff4b51d45692474b72770346c48a3b115a553958155425d96e59962c3364cf039acccf1fccb9992e9f96e58b863e1849113f4ee3aa496b4ce6a96a8aa0d4484ac275242a2a5ab123ebeb660e951811452a5aaa2b2ab26c8c33853f4eca8cdd594ae2a6d57da491b41e8a96a82bd)
(br 38
(br 164 (k 5 11 0x235152d447d865153253a66a0a1229d335048ea2309399095a9c295) (br 74 (br 176 (k 5 10 0x1374ed1fca9d457b1f51266516569bc548ec85411378ea42a0b1a309b309) (br 80 (k 5 9 0x1d541485153658d2428aa234b2225a63b1f1222354d47f1a309b309) (br 212 (k 5 8 0x1152c4849c28ea2a290ea6c9378a8b3d1915bb8d98496241) (k 7 15 0x475114542d6870346c25cbb5996254a365ac7c5b872409622bd1d22ae14591d456664b48ea23956186f2c54e4b41a475325a915446822c408b6490e361391121a191d424e18f855282e10c3599325794f1d4272229)))) (k 5 9 0x8ac852f0753663a888ff32e4235c918aa34909b41d52b90a2ab5)))
(br 164
(k 7 13 0x23abca2a994cd352667fa228fc24b55f44ae2aa0af48da8aa081d63e9aed49ba6a7fa8b794b61228a7568622322c0ae3092d66196ba18e814b30acd63b5c7511a88a6a6a96c24e16c91d5dd2b266249025ac7e2a95)
(br 32
(br 74 (k 8 15 0x1769bc8d11137d0a5e48d334bea31d266a5a5f152424bd354b51136687032768e8bb2a31da1c6c5463a30d6b8a8186c2b4c75354b521446068dcac679860ea6b9b2b306ec3ade2db0e665b8fe30c50952d733c7b2dd6f4b93b9f8d7245091ae8b2d54622cb7265091525bb0cd95d85496e5ab0e371f23e9a9211b68d99560d71386124d52d30933b51095c521da94b24f24ea675815153526a8fcb6a223e8dcb5455892d545b307) (k 5 10 0x29ceab2c754526e539531504266fb53aaf24de2a454522a49341a349b85253986b5))
(br 26
(br 80 (k 5 10 0x7517614516c336c84986932dc4866645a128d1b558521155658e890c74918aa82bd0c2b5) (br 188 (k 5 7 0x22a21dfe912bc95a069aa3ee122a60dfea1d144de46888bb8da3f09) (br 176 (k 6 15 0x2a23aa2a9bc755922b45505352b3210eace9b3091c284f642d63a70a129ba9c8ea2a90a3f7f2428da13a3) (k 3 7 0x40a8ac6a1261364b1))))
(br 20 (k 6 11 0x8aaca5521288a423fd1f8aa346d15e6b9814ed21d4915506da44507a29214548aac240a6b1f708bb23e8335e122c3332dca706795ade8fc54645665854e57d463a9525611f4ac548fa5b515963ab5) (br 14 (k 7 14 0x14e1e9331d4542c4d984a825393223aa29159523a9a9848aa9d41426c2111308031d24430ca78ea829ae850926a30e3448c54d95084451561a8253a44e15142ed3791a22615378d891b0cd93863f09bca544545d1863a3392224467186f2196539d51518542b5) (br 80 (k 7 13 0x47535c88ba9084a2bcd72462b370c224cea90a2a8332cca8753651548a8a18617455d098499171444c3158e8916342463621e468fde4d984a542666194e75045658e830a568aa093b283374ae2abd26e6594e4a8c2b5) (br 188 (k 6 10 0xd32ee87234451524297a6a96a23030bb84ac6a2a6f1b0ff4551135d2236b2d446122669ba7f154253570c7c7f9ae455035053570a8b2b) (br 212 (k 4 8 0x28288b1a75155152c40c3b58ea2b61) (k 7 15 0x995048ea4696a822eea5c1d2b47e42b1a6f51424424eb8d222b13642896aa0c5416ae18fa36a285a9445d16a812879518537039144153084bb50a330861207427511f99a8a4cca72d54f9bc563a2a28ac755990854b027567491a9a8fb661361))))))))))))
(br 182
(br 56 (k 5 11 0x6563a247434fd3784a8295515152948da3e14e94a563a2ea95595458494f29e2b49) (br 50 (k 5 7 0x96c6d0326e5da57151fe47d871141c2564e7fa0e9ba5b09) (br 164 (br 38 (br 90 (k 3 4 0x425151d52b) (k 5 15 0x13bb15ad716863a94a1288909ba9c295213455942852b15)) (k 6 13 0x14545461a12b51b43aa228aa94bd23e276222442851653e1529147511d4a58e895a6ea169461ad62a0eb1f4b51d84a5452a1254484d152a2862a255094b56a41)) (k 6 11 0xa0a8a754545be4229d095066e30d6b22ca75065622c3ac263e9517590acaaea52a0a8abd23ea0a2a47d864761257ad4a5))))
(br 188
(k 7 13 0x2d509294a394347d76958d452e1481a2a52a8a5161290a545db1ab8a8e41d09ce935425114570a385454a4a2ab31540cff0a54d5fe70891564b58aa531f06b987356154b1124e29a70dd4b58fa36a2c252a49d4528f09252514e18da0614b2b8aa224b5113fcbac7e129532870a529545494a2b1f26e7fa5a5d5855963f0941ce349)
(br 164 (br 56 (k 7 12 0x932ac475b68fb0c48a3a84a34bd2128fa3a8aa9450d2b8d9fe22aa53863e47e0e4545a5272793a22e3f4f185a7a2b8730e8aa9c2969d635295670a5668ac38e92d1b2528ea4ec7c1c3855153ac6c761295) (br 50 (k 6 15 0x1274cd2d4bd034a51111127e5ac552b1f12b3741c84a2a212958fa0f7f24e255358fa2247ccf4728eb1a0c2529a99627612958f84aa6b1f4bd2983aec948e149e3681a2a296232b) (br 44 (k 7 12 0x13510ea52f4b54546d97f9d0aa2c2613654a8a96a297152957b85134257358d9075152d848a5267358f847e9eb5a133529456d3aa8d14a79868482dcbaa1186514ee163a5449d8884d696b38995fa85a50f4a7996792b2b55062a95) (br 38 (k 6 13 0x5ed15855949d048a34c75f8f3152d42b2c329696a4e94d3c5a53b6b8e91d2654d0b78fa23758491d565418a9114551b58509a2846c748ed1529505c2212914ad6a95) (br 32 (k 6 10 0xd2a51b44d54a46a125a8d48fa365462211fa8cd4a2932754a63a57c6959dc3a971f26652e9f378a96a4d5a13661295) (br 74 (k 7 15 0x11d4bc53d332d62a4fd277fcac4765693c0c29657110bd1bc49f16a11ae571b1358d8b593345615358ed0c2d5754d64e1434ea6b271d58d8e86cd0e37091c222b4b5d55932ce161850996c33870e4c888a2b4b5bc4a69697111a5c9d3fa7959535374b535386661b2968c3851b2c6dd61222a70a528ea45095ac7c9a8539ff353424eaa3451434e84ac6e163a30aa2c75754d6522b32d4a51d4d63f07) (k 6 12 0x296bac540762a8484a9d59535234169b2b2a94b516ab38bd2d45e94a87a58a5a94a33c875256a52d5b64d5452d65e2f4192d45a922b328a88aea8aa779a35030ad4a50e9675d4794ac5ab6c6b9d))))))) (k 8 14 0xb52944576a2aa1222d09468555e85968b1d4d541529374aca75a8d48e830c6a9d9aaca5148d8a97a365095154a5ae1440d1b534a6a3f15c089991653b5c4a5355351653a1c9d92b28ade4988fccd1b2ee8683b0caf8e8838c329c91ccf424ec751b3649598715a28871cd232d4302b4c74d72ee52536438514347e52a0dd491d16120c284b431d4551f32a9d9b28acd54a9528aa08d28a96a254b584890a52ba883c772a2aa55651a15949d36e3a83d15152d586235072d55e4d))))))))))))
  · exact (br 98
(br 141
(br 142
(br 146 (k 6 11 0x9bc155510e3c93752d0252545ac89f6dd8415e8136ec2510afc0e44bf15e69976711371e69657907438cf5f9b731) (br 153 (k 5 10 0x2a2b927f9122290cdc6dd849ba0b5b554a8a426da0b2b1674396a61e426dcc52f) (k 8 15 0x5eabc9b12b9792a828c72ec9d2de422957e4c52b294bfb58699769b2944c62252a4687d186b255052fc49a1c79ca92f41d314856bc3a64205314c9f45f94a5792e8397617252b1c5ba148b25c5cb2ab497e93aed32262c72bcfb5d05f25d266589ba92934c59e5d98f0f53e48c2f91e65a4c47adc4a9169f4d8932dc9f204a157823cafb0aaac8a05311a498ae4793ead4a5b3ac2a8a2ec9b52ca5db68650c57d153bb092b4feb62bf2b48d3baa85fc9d3f17e57abea3a7f2b4ee924fd5948523838b522c970bebb2be62c3)))
(br 97 (br 93 (k 6 13 0x22c1c56757d2a439415460a7f1232635f414ff8f13d210db98a1a92dbc5089e1fcba51d59257272cf3b4a89da05114393b4952982c7c204d9ac91190a0aaf) (br 86 (k 5 11 0x6956c47d0e41936a920a7f1b68510754a2c5fa0a6dad4ac97e82abcb1) (k 8 15 0x17f49d5f5250d1531f14198a764c5454fcbd549b2578af97e8faa5252bd06106a92ceaf2d4962c97f525252bc499b67533d544e92e47cbf435524452957816d5e5aac492a8694afcdb52cb1c84ce0cea924aaf24ab51e839af55d36c63535291b6672585897e90a4aaf3645897e484bf579b2672c894a847120494ac581505213ad1caf89e5794b8face232c0a934d054d36965368f1129b1549436ca3419385b9b74d57cc0daca6c454198857a7f4d59457ca4aad068b2b))) (br 92 (k 7 12 0x2bcb12a4a5262579629f0b7a3ac621cb1abc9d4fa5621ca5115773328e4f84f98f3125f4549d76262a2a4ebb2dccf4b93f33da64ea64206964a93b4ac81828e251c9f4ad621bb472aa27d77594ae425552998c9447c4dd3f3b90aaa485075da9228f21554bb92a4e958bb2bccf27e62b5) (br 147 (k 7 15 0x12b51c56976959452329bd054a99256a39cc5da6caf0a1d055aa3a567d13115b374ae8242a2c2ec534391e4992e5b99e4d8ad4acfa45e1c2823eab58e06b56b1d3626efe4b95ea388b265775d2b240a6258b3626cb12be8e205414c49b2bd762ecaf2c6572515e95976b5) (k 8 12 0x2a4bb4942eccf2ea4640a64a395a589f44c962b524a4957660d5f2f68e4cd2fb19474be5614330d0456a8e7d4cca395a5dc967627d472ecbd24a52666388bfa7cbb2b682a89633baca944949922d76446c650656162ad20c22cd9506aa9f0b597ace4fa3ebb141e0a222b59f634dcc4a49475564a07ccf3e850a7d6a2ed252beb792b4589f5aa4a4b15acf2671198897d7d4d2f4cf2ce97ccd5d08f45d04958f26ca8298c945a562c0a8267a62889f68aaf)))))
(br 143
(br 99
(k 7 13 0x24258a64871f51910e92a3288cc4a5a0a53e5e5fa4652caecbd052fd322d3050a524cf28b2fed619f31204fa17b4b50e4b1d2c6baa7e52e9e54d1692c9c484751ec9327d3658ad48e9624651dae8b14148e9f4829869e27ea5c15279288e87a5d87b4fc156ab9)
(br 93
(br 69
(k 7 15 0xca811318290e4aaf69b30aac8b398a944f5314e52b64ed627295daf0e5248326353ae9534aef622b4b9296b2932f41e66d72bea3a560ee7b1bc971fc82e1ed6d38278fe4bdac871fb2648e0ebfa96c31a73d8a630eff27)
(br 78
(k 6 13 0x21cbf25e438bd4aa42828dd2e48b330b99997f6b081445214397e82a640ab40972972dc734aa42829212648143b0c61936225725fad4829bab88e23764325)
(br 168 (br 97 (k 5 9 0x14d2b36352c4f21d0514a4307b21d329087c8295a5594a31) (k 7 15 0xb34f45cadb214143f8e64181a952fc4d93e5289792a5facd6712a5fa7c6b94a296d25ccad3225ca535ca614465554c26ed3c6e92f59c8ccf4b690521414bf4cd744c8154ca95a65724c58d475552637d7f8952dcad6b95950d4a292ff1434c956b91fea50f85ea0a992b4a518ccc54d2abf99623a90a55720fe9927d36b5)) (br 51 (br 177 (k 6 9 0x13e611144f96e5995a439bc9b16b53d4b9595d53ea621cbf4f85ca4e7326d669909f2ad722dd36b5) (k 7 15 0x1214c4a5d3c26696cfaf76b06f265724adae19490a85ff332d226e0a6ec9490a6293936b51fe6b8de228a613e59d3d3213e37ad2b9b5aba27cb39289927d6a4c543285378729e8ab3e29f4b4e569c394bb7a4e4bd21132d721c22932b999a4a285211cc9b5aef45cafe4194b49e9e166bdaa699b592752d539298726d6bab30e93aba2fa82a66664864a49d8729890a62ae937752fd6b99)) (br 42 (br 195 (k 5 10 0x30d25322a1ccd6917f151435d287271674152f9992fb5aba4c471285114c8a1618c326d6b63) (br 204 (k 4 5 0x1328714288a5498c14bf) (k 7 15 0xc096643a04710874f52fb7b0aac97eaea4f311868ca671112a97a0a5f8bf38a842552f23b0521c451be662de93e0450e447117f31445320ee2f96ea7a544f21d0561840942952fd6b63163988e21bb33132c3888c09b261a9e4c96a95414bf50ef4a7a2a9389928561ae89521d056191d4c5274e4bf5aa4bab))) (k 4 6 0xc38bfb5a643ba0a4389ec31867fa5e4d97eb5))))))
(br 147
(k 7 14 0x1f54f1573330c95a962ae664c881605213764a4ac5b35c7b20d3b61a7423e666187d4949930d3a8507b61a6618765656a9a7ed1b0c289bb254e9fc3db26bf91e35c52d7447cccc354a2c6b906568619572b4e4a5c745594ad720cad4ea5c2632b7fa2a284bf8e95ab50f21dcb34392a61c5bcfd631ce961cd7ed9)
(br 153
(br 108 (k 5 9 0x12b20c9f35cb712a9f8f29719c8e88edad9323d076193e2acc327dae8b) (br 90 (k 4 6 0x15ac3166558b14baa6ff13eb9) (br 75 (k 5 7 0x35c445727f99c791ae8b1258ea72418a56b95a9d) (k 6 15 0x1e53f0c32cc9f3fd1d35e56bd87335ccf0969f2cc3ba58c31fe762863db0d562ccab2da742e53b21cab4e9fe6b99c6b8c312a61b5d528b))))
(br 75 (br 183 (k 5 6 0x2d4d91e45ad449ca769d13648cf630d562acc39d9973f) (br 189 (k 5 7 0x13a5ac744eae4ff13a54b5c274d9a791d458b9474b19296b3f) (br 195 (k 5 8 0x5aca7cad730b73b48c4c9166194f22d2530d3a30cb926cff5a85994c8f41db34b) (k 7 15 0x671544a93e6b8562d476958b530d569d129baa2c45986ae89b2e56b511864c939a791d92899106c354861c144f174952c56a1e4956ccfc13b4b16d863e8c34c91652e4a2a34b22c5b2cd21aeedc4ecb750d2b8289d3c881285514a9621fe95d453f22c45986a91162dc8f61a4a9d11d27d2a58ad697ab0d74ad3a2d6a22b2c3295312e44ac7495b5e7f9f1436ba5665a628e8c326c9553c4db5cff4ae9793)))) (k 7 15 0x2652530c6188ab0902908de3ea4a50a7420cd72b5864caa41d4ad61972b502ad7ea1204996b90e4d94a92847d2d8648c5988755897b5c8723d7e61d2c35e7f7b17ea79862fe7f636c8a5b2cb3098d2ed6c3883aeb5c8729441a469595a6ba96c35483a95ac31624fa6d6a8b))))))
(br 129
(br 90
(k 7 15 0x2e451cbb988aacdd3151d2b2edfe28eaacad372dc5927d5e12b4dec61895e4e9329f2ed73212565c97727040abc7d4a9615c839a0571484a127eb9a1a9213657d6d491a69f95eb99885c95e815c459af33192c7451e6294a76205915c531484af2863a484955cc1c7f9768ea5715)
(br 146
(br 88 (k 5 9 0xaf14f4f55b5155f2b13b4855e52a0b3927293b1cad) (br 144 (k 5 9 0xb9565715acaca57653fc99a569bc149c9ae6389d415763fc535ac8f57cec22d764ea572f) (br 152 (k 5 7 0x17d27699d54ca9e49fa5e4fd395798e5dc14978d3a59b707) (br 184 (k 4 9 0x998ea0a9d2bcc73c90541d7271) (br 56 (k 4 7 0xf25d902af17a6995e5db5cff20ab9) (k 7 15 0xdd4eae4793644bb1e6c9169b9053753a5786b95e5ca3b052b26dc64559e4ddb0844973051e4ddd89751ba9d22caf15e5cab27fa4e8ed87428118f4dd024118e3c89d2bcd940944579fe93a3a25e379329d22ccf2bf0391))))))
(br 153
(br 108 (k 4 9 0x14b154bd2b4a527414ada5641c7507) (br 87 (k 6 12 0x107465153fc29966338c65b91f2b2d6c5af614c8f19e566b1074f9025b97a22aecab2b695955475154ad567d2d690b4e51d1e4852983a5e8b) (k 6 15 0x9f4fc4756e27dae41856d2bbcac28cc75392b5662e4d76791d295569d09f6ba2c419ba528675c8a54745296eb941d3a971726b94a295512e4d72a88292f4153255ae4d7338a535cff4e916bb)))
(br 167
(k 7 14 0x995d9b6a5a6f2f2629cd0c6b976a3a964bd479891631c6f22caf9b8d74c427532b9a1c847f87d579726b8aaa6eaf4ed313fcb9908af2e60b2b0db98a6e959474c52b4de429ec9c2e65ea3ab69f8972ecaf19c57a4c5dafc288ce611762055e52a2c2055e6c93a7d9589d284bb31cbfa4e679055c92a99172612f24eecaa39f6871d0d71265eabca59585da772f4fe7b152429b8a8c75395153d97a6307)
(br 174
(br 69 (k 4 7 0x485154752725c93a5ebb23ad9) (k 7 15 0x49c5caeb210d7474b990a2a52b4c69a5c98a8a939198ea2a52b1c8ea4ed9232b085cc752949e6234c97172af9088cabd0534d627d12798a4222b514c5214c9392b562450599629723c9f6984fae4d72957649d8e5794c6b9435263a8393f8ca2a939074651549d2e41d1d09f5caff215d91d49db2611215d92e6c98e58493cc5212c4fa6f))
(br 76 (br 195 (k 6 12 0x90b5ca52e44ae5e9fc74276569fbfc90c9c4ed4a5c8a3acf21454bb4fd1d1063dcbd2b7f92b445af6b) (br 202 (k 5 10 0x4c498c75074647fc851528a28aa9366c6366a22a4d945a7e1bc58bfca56997d3753b79) (br 209 (k 5 10 0x25697e05a9294b92433112195a0e9fc7490c9c4e53b1f63a4ed724fdfe4ad39445af6b) (br 216 (k 5 12 0x98c645ccad2f49d294150712a82c7498b028ec851523a95a0e35d31476328aa436b) (br 223 (k 5 10 0x51d76639536312a41a6ed323a52a2c8ca3a8acfc4762290a74959314ae3a8391d8ca2a2e6436b) (k 7 15 0x11d0b90de9b33aec6465e959b3511cc5da1433b1c9723a2ad4b978b9958859bb4c475a73f0ff4ad318ca2a4c642a911da88b94762290a7448662a292193a3a24ca952a2c958b99793b4fd4b4e4ada225ccc63a838d32a49d476328a91d4c44c67695bfe436b)))))) (k 4 10 0x4f65e8caee4ae8e9fa0eaf26256a9488a0ed7)))))))
(br 127
(br 87
(br 90 (k 4 9 0x1214bcbf959564dc744f95a5fc3515) (k 7 15 0x11948d214753b4542a4798ca4646642838ad8a8bb2b46741c9f20e93276a5378439266f29d046bd2f23d279ea6e95a52555472ed2b4c6429192b4be3a4a60f3313ba393b26d3e5697619c5f9245d28e4fa567d2565da82538c8b1869555c4798a8bf8ec9441e6691890a7b274cd3f958b616eb6083b1a672b5593d59d5914254c8576c3))
(br 105
(k 8 14 0x1672f485230f32524a94d244f9af371069b8ab2cc9f2eed65af0e26ea490699ae92f2acb3246a3aee822eaa2a7f4128e3cac49da6e9fc864b1925e9b85e91f4735cbb90a5251cd72ee4a284b524c2ce7f4ca4a5aaee4707282948a0aee462c64a5ac342aca52f4a7a666ba58a5ccd0e4dd294cd254a86326c40a622b89e2f91eb31573f9784ccdd2f48d3f4cc4fc7751e9699cc6431d0b35065e8a92f98a3a908875253722b3d4bd212c66711)
(br 93
(br 78 (br 90 (k 1 1 0x10d) (k 6 15 0x9ea932b4ed2349ca294a5bc6507484c34112788a4690a3a4ad2786a0e112bf486329925691a428ea0f332a65b97f2dc672a6564851d99a0e91b0c5050290a3325)) (br 168 (k 6 15 0x1314a5454f458d6f52cbf4c9565289953c834d8de5acbc97aa74724697a2a909418ccec2329930ca2d04b5d894f2d70a36433a96992d57f2b22333) (br 177 (k 7 15 0x21c888db175424f8612d52a51119c0b42308e24be22b0e148cdbd592fc23a8ca425fcac83a42db10f534c88ca422097f2b13d5350883a3b334ad3e6709f888ab5083d97f2b15a55b6d5313c99a7cce1f16f6d90e5f85f9b6992aca12569f338c44bd074ed5324f2b2cd324bd3b5293e43) (br 51 (br 204 (k 4 7 0x8ca2a90cec83ccd2724e90a672b) (k 7 15 0x49c285555a65693c45294952124b1541c9da0e97a57191b6a9a5e49531466760634a69e6196a8ed2d692fe8e97f27958a7a4f2b4c52514f35e7b1599a0f8710750aaa3296a8c9274a5251279ea4b1525698c751941f0fbd23252e5e838ada96db54e4e29e5a9868ed2d7b48657ab)) (k 4 7 0x712cc871428c96b8522232e336f5644c942bf)))))
(br 75 (k 7 13 0x1214667691a5641e6693e1ca1a46a5a4e99987751214a50d27e0e8a95b3f2324863aa38db256b32ad3e465154752524b574cdae35c9f36d0650581444a156a741be1a4ad2321d5949d338e95749e2224f3d8ab6490a6294a465684eae57f25450b6e3a4acad86a2ab5) (br 147 (br 108 (k 5 7 0x28495a631148c8ec5495a8e56abb0d0835b93673) (br 90 (k 4 6 0x12b2b450c75234849ba4b15) (k 6 15 0xc323286cac24cce478835fd1cad11e439265f92b1ed6ea393641836d0d38a2240a42c311556a8f412432516f333384099cc351c832da74619254ea1430ca9558a96d9362b56e7f))) (k 7 14 0x9f2cc4963a8aad4559334950ac08ad4762a398adab89913f331bcc3a585450aaeb02b7ac64ac5ccc5374ce971d26f1512a4fc356a7f0c348d21959362869b24dae4f95a27cc32ce66a91154c8de61a8241e66d9))))))
(br 131
(br 142 (k 7 14 0x16eb50b52f6968b11639b642dea3db45ae0e969715fa889922cc3b189dd3daf63d5fbd892cbd5f1fedebb2724297a2f5165d951286b61776f9193f9dabc678bb2784ca9e5aa4b4b50cd66accf0faa796a92d2c67e0cf20b35ee9f4b16627e0d794950e4bd3f4dd294952a2ab4f5e55d26325ac92f495294c498d0d3f829374fd4b27e57dac9cc8c598ee9fd0e42d3) (br 145 (k 6 12 0x18f25e34cea5d95a5449d4fab216ebb27cada7a945daff3b28e4f93927e8a5ac9b989579d976af0af3a95a04eaf5db0c1fd2f2bd76b9) (br 144 (br 107 (k 5 15 0x509723585f45936b18ff3f156af34cbb2c72f0fe6996e5dd2c4b9a61fd774316f33) (k 6 9 0x9f286bb262aca724f94f2728b566c65dabc578af4f947267595dae44fca94593a2da754b8ab5782e6674f50d76c3)) (br 140 (k 5 8 0x1529734c9dabca392e699d4a1a66b795e97aec2ed724e9360de92ced5e9f25e4bd725064ad7) (k 7 15 0x28e9dabd3135c5db0c2d66d99757a9af632ede54c4ed3d454c67e56e6e5bd5b2b73f979762b29ed85916046ba045796ab120a43a5258cc6661a65dcc445a663992e294ab69976d7162b9a5851ec299a829d13b3f1595aca551eae9fabc3fabe9793a5792fcdaee7725)))))
(br 149
(br 147 (br 142 (k 6 10 0x1612ecd90af619325aa8511186b0b2a4469e998b4d868a92d2c5fb1e274551e69e9fb6cb48a12d5694dec321) (br 138 (k 4 9 0x1451716054238a434d24aa6d7c5869aa4c453b) (br 140 (k 5 9 0xc35048f4cc50511186a15fa429d25c5faec92a8250531536424857eaf) (br 144 (k 4 9 0x1aeb2b1a0caf36d15e4114157954b9) (k 7 15 0x36d5ba6abeb2a7a4f531a3a76c32729e947a6a2c58a657914258a629cad43fa9e479755252a5054f57db6588284a91fd86398fa52a74438e652aec27586d95f89b8ceabafc9cac55f1115fb0a7658b0325))))) (k 7 13 0x1a65895257d153b4c49fb0c9f916579a65da6319484a893f5155e9d8a5a769fd3d87152aa6195e4e6631102dd774f51cc3a4b2fa595e29751285219f825d9f23c4fa5d3c90cfd371264796657cbda71d))
(br 151
(br 147 (br 142 (k 4 8 0x4e9b3332b2b529b195254f2e325) (k 7 15 0x5055d4ccc5ab66dd1c751724e8a94595ed7031a0a62b8942505712853139aec5795b428d614a6bcc5710d998de4b14c89d2bc5c4b1be942b4a2c5096299a785dcc5712c64a26c2c53639ce4ad2ed6b0d1325a8a0aee32264b556a73230bbaea62a6c844e5454854950e9e525435168299c449eadaada9e8693d5b55b53d0d2d4a0c95764cd2556c8953c92c650d6b881284bfa4b414455b15)) (k 6 12 0x24aaf48415ebba2ab256c35190af5d906a38af34e22908d38ccc46386995f5b20e629fa665454315f3f8c8b5b3ed39ba4b1d0d34fd31495378e8bb4c632b9))
(br 153
(k 7 11 0x17d5f552ec53d6f51e6236d3f92921564db9bc74a2a9e92a6e8ec54a794f9e8af9bc445794b2c662a496f53ccfa18d751c4eabe2dd5ebb8c96a1b6d72d49e9b6ad15ea4a9e92aee2a364812c2409e49ba32928be3fb6ca1a4b4b26f218ec9d05)
(br 155
(k 7 12 0x8e90656a729d5442776bb796eaf22c989728cd5c9ca3ad31218ecfca9a766046da7b41569415354b4edae2b290d757929690d3cb0c963a31c4e8d754a2caf1634e4d76dd0622274c72bc6b95ead98f5d1ae579d5254763327)
(br 157
(k 7 14 0x36da95667a4f6e6a4d04a1147564db61830962793764a2c4af5ac352115e638af2953d36dae5bd5f2bd7649587a3c6492a331d29e2b6de579869393f929272fe3f95ebb1767520d3f0a0985255295e9f29f4786a422de639a693d0d254fe3a176aad04c32ae9fc963323)
(br 159
(br 147 (br 142 (k 3 4 0x119204bcc8525) (br 138 (k 3 4 0x10d282ad21a92ab6d7) (k 5 15 0x7b2b57f0b1adaf6a5d1c55ab739262d706197e832bcc727459b1aa63aa8650cdb6bc652324b21))) (k 5 9 0x514a8b222d54f574c3aaa4b1d15516c9da2a3b1928b0d))
(br 147 (br 142 (k 6 12 0x147515230a5ad4c7366c61b6c32d4516974f4e82fd6aa7b6d8f5ecbd8ee6da5cd917ebbc3d0ca1a9725) (br 138 (k 5 14 0x578bf5dd8d23176a9c94b18ca8831c4953e94b632c773a0ab2ad8a7a96bb20e473d4a4579af45) (br 136 (k 6 14 0xb1adce54b2b6288cb451452bd7558d4ba795b52f2a2fd4b2c70f3108b25e9e4e95e2bf0f490af98931a4a437928f411476196348e8319176b7ab6a39b217ebb51ca4ab53a1636f33ca3d3ec743) (br 144 (k 4 9 0x5cd4758553535314f45dd0d23) (k 8 15 0x2b2af6ac5b8a6c991f875d44a94f5bd5f6d9595367a30f392b5635b27a5895b2b2aba2cbba9dcc5fabe29ea9cc4acce4accf74e2985f9ef264f6feabd8c9e936529ae2fd7614abf57e8eb1d2ca799e1fcad2a4972ec9d618b12f8d22ed4b39856976c357458a9a994950e2754b430afad85f93a57a0ec6a1857d1d4325cea2c6b9aa75f5bc6d9bc43abc5294257afd76262a1afc45cf4bfa924ba8692b6daf192528c87f2fc5fa2caf5d94753d314f5414193156a7323))))) (k 7 13 0x459a73114b9ed3c619a743176698991d4d35285dcc50e176a3aa3314f45dd155e2ecaf61c34618bb57a73211479898651e8b1924a868c34953d52d295169eb3c54556962e4d31e6ba5bc5cab74b98a4a52d25a29194945fa668e2f74352d474e4af466cf1d)))))))))))))
(br 110
(br 103
(br 141 (br 86 (k 6 12 0x1431864c5272bcc3c793da315592a3ea18972bca998cfc8f20a97962bd98c2a4b52c66270c0c97a0ac7) (br 58 (k 6 9 0x29cbf1214bcbfa3ad44ed6d24b27a3ac42fdc25798684dfc5797e5188b1dd6a63d8c2bcc79892a9da1355) (br 170 (k 5 9 0x13b5144c45fc253b2556a4c55251a44a0884a76b528d2259) (br 177 (k 4 6 0x8b28caf0a928e3e2a4a740e86206b55166291) (br 44 (k 4 7 0xb52e53b1230925ea5c9c9da137f16331) (k 7 15 0x97a4ca6a829d9bd110932fa762c64e5c8bf2e4c76195e13a47c95494dd1f50d2224ca32bc538d6a1a444249d3b17cc32bc3e91e8fa86911790929cc72bcc315eb12e47a384b930caf232a4a6e8f94ea1a44974713b3788549a222c4b947c8fa468f8d2eea2a765c95e618af30cb926f094ed237f)))))) (br 129 (k 6 15 0x159266a3a9e545419d851cea58af257ad4b9988b99ea4b210b52bdc25c89dabe4b0749c57a4f11172a2a6293a8f19) (k 8 15 0x2e4a913f61a12425528b055d2d3384ad46196a244b5bd85c9570944696971c2a196a0f647c252f465359d83d9e50512ed635a9645b1c2d4ab14c4e9cc8784a8c424bf5a88f28caf338af12e51a4a90a3e88ac50651c4e97311465224c44d54558a630d21b1f485119c94710a4aa6a98c4488c7d5b2716a5c96254996495194856f2aa2da4255ccd63579334bd433f86195f33458b526c2ae66af5bd464249b16b212e69707)))
(br 101
(br 127
(k 7 15 0xb548d0d41d254645895a28e5b4ad375356a41d25c39294ad25bd91f2969ecaec643525aba328b21d1105497e8b27256ad63e13d5697e5ac7e1207fc9c7d4150e6210d5f4dd4741d1f94884c7d2d5be228ca4a25298c353741c9dc9458c667ea3)
(br 131
(k 6 11 0x136a92940ff1b2f32509184c7d46ad13e56adc45a365389f47d46a7a76b130c156914e4ad8494a2969e4de76b529e8f8fe17c9b1529f276a511f52a1e12bb)
(br 145 (k 6 10 0x1095bd574cd1928f1b4ec9d93647dc2a789f2fc43c7c41d3e12bb17e54843a4a5fc255ac70ea31b0694ab2a791b61a76b5) (br 149 (k 5 10 0x46c2a7335da1a9fa36e14ecc30a592ec38d94a9da9eb5) (br 153 (k 5 11 0xa544436ca598c6d45024576a52a4b5096ab2de3f091054f5215d96e559624ee36e10ad8da72c3) (br 155 (k 5 12 0xab5ee1292a8d6f2d4b18a143a96c74fc5acece10e14ed5a4249b5153baaa8f1b) (br 157 (k 5 12 0x31c8f5bcb798e6f2aa56cfc2b421d76a52a4c7146ab84909a78b14864a5a9871f) (br 141 (k 5 9 0x2d541445224dcc414b1198a4250d3194a4b090fa4c5168fa122c4912b64ae112256a8ec3) (br 97 (k 2 2 0x22c97) (k 6 15 0xa5415252d5191264a956529225496aa192e13e45d8cc759d464a67e2a45baecc725c5ddbd3fa9856a72b52c643a8c48aee97090529430953d255d8bb494fe2ed2e9f8a52a58ee1))))))))))
(br 99
(br 129
(k 6 13 0xaf4bc4c4fa378bcb85312e4af4dd6a2e4b592c845dc9c2b66e2ee6249e4b1b1064ed3e5d8bb92c64529274c8c311)
(br 147
(br 86 (k 4 7 0x143495311323aa4a5ac251f14a47c7fb2a6b11) (br 156 (k 4 9 0x2853134ac2943b2a4b092632321b1f48511) (k 7 15 0x1252845a9870d47d21425110af2349925c9b5c8851d5422654f50509548b2a9ecaa1525c693b2368c8cb5bbfa0c5990610e3aa76a528c9726d1211246afc9d28dc26c94f425722749b4356a4bd1f50884a95454d4852d552bb)))
(br 141
(k 7 12 0x2d44d95e2be762e4a1274b52a61261884ad4a32bcbf3ad1c5091f4c5254289e262a1266ba4b931548b92a6aa832be484a54154b28e3e3782a50e44a94b522c9d28d7e97aec496764d46191d232d497988bf41612ad)
(br 151
(k 4 7 0x1470de5aaec5cab311485191329296b1f)
(br 155
(k 4 8 0x5fa430946417270d8ed6a58699da331f)
(br 143 (br 140 (k 2 2 0x176c3) (br 136 (k 4 6 0x52b0cb90bba1aa691a6309) (br 134 (k 2 3 0x5fb84c3) (br 132 (br 157 (k 5 6 0x121242484f63d0f66914690dc4908d25af0eb894783) (br 69 (k 3 5 0x28ee23fd8d23) (k 6 15 0x8154523376a1a9e58f1650f56cf89cd8f2650ede50ee650ef65eea691aec82946416da5350548cf76b2f66b))) (k 4 5 0x5ecbb306b6d2c4ca4a618d33b))))) (k 6 12 0x13edb564bf4fc2ed7e6dc941776f6d88b2ed7ec3cc4508872fd76286aa9f87715ebfa3c34aac853d29e5668686843a955598c444f906c697719)))))))
(br 97
(br 93
(br 143 (k 7 13 0x8b21d2a48ac4529c2b7162b50e25ba74244ab22c95438be254fe5bab45a9625694a21d3ab930e298f62142191648636939ec1f8a6428f693e6cee0953b84e319eede07f2b2145313c764ac4a9ed6e46c9d22c2796e3b4ba86a1) (br 131 (k 5 12 0x50c0cf434ce4291a4b4f5bc14a8325c8b21d62429225395a13c6322d42af) (br 147 (k 5 11 0x13d5649536e12868958ddbd5f13a4890a528db4853d5095a4aabc60d5921c9b52c9586a434f) (k 6 15 0x48d5351d3b04d55b555492b73137c6eceabdbc578bf3304f46cdba195e999fca194298d7c86d3caba8e28531afa9f2b))))
(br 108 (k 7 13 0x13143446d4a42a0b1f444246369f9163f9275791b41cce46d273ad8c2c4a5215169395e49d1f52d2e22ca12bcbf3a89ea22b1564bf33d1c3a905265224287b2152a50d5449e22929278684da3eb11ac8783a0b3924e4cc7f25d278fa7e94a469285892b270fe5bd2e1a13ab1255272154b8d8a5c6d394960b2b) (br 90 (k 8 15 0x4c53f50c51ec69c8bf98c9c1ed6b4fcab0ab478f68b25d223a85bd2cbf2555b1f13f57e62a4a3e9289aa83312628fdb4674eeaa244af19d43b18b949d431231fa3828662bbac74b25ca0c9e5613a4991e45afc9556c6c9ca6296a46aaa4a08f5fe9693a2c7f25e3eff09923693aaa9ca3c31a6d622c6b209b1de72a3c9c57cad230ff1b6d88d95e93a6445ac57e0b1a6a44994ac349c9424d8af4fc459374f58c708a2a6a53474e642c1aea25cafb393f46db64a95b07) (br 75 (k 6 13 0x4147523ca70eaa11f4708ea852447fa5693a549928e9c82f95a945394a58a3246ca18fa498768d91659958b11e4db29e7fcacce46495d14951fd0646d2b47ee2445054850747e729d) (br 72 (k 7 12 0x47c52c73478b63394f334fc11f1fa5a72399fc3d88b478e64954533c9c14b955fd112e6960c8ad284b92964e19cc212c52984b9445634ace71b20e8da2226507284672b6ba485119c87551455284ad2949593979255511d4a52650aaf) (br 69 (k 6 10 0x14256c1c83ccc4a9325295a9fc8d1b2732b15a8d89b2705999c991ec8595886a3e4cac4e1286720de36d1e4cac4a5a391f46d254e470a13272155a9d) (br 87 (br 86 (k 3 4 0x4451b41492a3707) (k 6 15 0x24f1b3fc4289329499ae8db9388321493264a133d1c36e4e9da464ecab83ce446d0d4f531444ff48d42498d27092a4953355050a6252a1636919212fd3d2ac5090eb1264952964e416732b)) (k 6 10 0x10aad20c4797e1b6ff1573f15659afd4f1668f9399c91a4e429c252ca5c6d8121b279598141921386727f11b4fc5f96f2712b4b95846cff53d33a5b032bb892752d3f1fe7273))))))))
(br 108
(br 91 (k 3 4 0x14a579052b612bb) (br 89 (k 5 10 0x57c9d4b22ca321abb47c47d335d843aee4f091095dc142fe2303) (k 7 15 0x264ad2a44395727127889278da0aaf1032be2229703434af95a5293a4649e3eff28e245324f83d195255752756c2414b1b435039888dced314d9254352b44505266a0a4a9dc6d5e22255d048194b254ce4e47d2349cab12d2053d545114c4a18f93b4c6369389591a944450e529274ed3355ab612bb)))
(br 109 (br 77 (k 0 0 0x0) (br 91 (k 4 6 0x212b520e8d8be2ad0548d4a1ac952b55ebb) (k 8 15 0x3fd0928e95a724e5325291b4155aaf1094e9fc5693a8b14a568a0a9f273fd094ea448c9278da428294327d3d84aa42c64e5793124e39926af296369089127d1b8490d7f92181ad415ab5515052228da1a8cc9d2241d23247592feb787797ced4f12f92a9e2ad6a999172752840e9ea09bc91a368b1525690ea712144c955e4852517f26292d7cfea78a5494b55f8a13795f270de4fa9f3b2be57a92a3a4a57d4f2be4f3312751e86aa943a786798a4b2329e485294953eb79233fc1e12bb))) (br 90 (k 7 14 0x13252c9caf0931bc9f458f6485462bc7b918911fc9522576262992de4f0911e539263d88f5b9322a54a4c4a95c95e23c91a6495976a52de4e126912b4bb84c6c4364e579462558749d6f28e3eff13252972909ff03) (br 93 (k 7 12 0x10d40c4ea0682a324c6372503d8fe44a9495274c2294a32749f37d044a93a12327568ad2ad5e2b5c28b246122528eb318d9c2a7159296be2cc63a1852d8e8e15643a456da592529543938874a47b3844195ea527e462b4b91bc7b38482a963709) (k 8 15 0x2e4a7a8284aa44e9e423c879388fa62aaa0c53cacad54c6c95a72554758d9cc4ad392b64e9885395a9d5c899465272a5257fc0c528559558da0c53cacad549fc2c4997fa1212b5548327e1a82b848da4f0923e8ca06ff54a2c2cc73938ff13256c9c8f458a5255194152181839c24a549e361576515695207052064ca9552912c656cad2b690d8e4e10d2cefeabc9e5616b19c2ce9f2f2e53195c45274845ac679591f1981856a2c9ccae4657420e630349c731624ca54589328b045d74a75894a4caa636af2ce9f9161d4ad0a7b39164b28e0fb1845acf631b845d755e399351d4a584fbda7ea9917472b7392b64e56c2a6c63995e93c6e5e265250a9154ad2e4a5b19631b8531fd3939aef0928e56a73278f8424995ac8b8f8ab97d8c506c6a9c9c9783a94a4364e3f4b7f856a73315148ca4aff49e06a3)))))))))
(br 112
(br 99
(br 129
(k 5 11 0x5e96b315b5554dd410b13e9733d132b0a922ee631b0995c8b92f4b598a931d26e8d91315)
(br 141 (br 142 (k 5 7 0x1792f34316a61d854922c428a15aa6b3111a5a97b25) (br 93 (k 6 9 0x17e8fd244caba84a8261c3410ab51863e4cae44c8a5a09865a8c32d71b3113e9385ca8e29d2e3e364b12f6be10ea55f8b92fd6b25) (k 8 15 0x4c55b5b5612e53747d490b954941a5937ae8b542937524b922a47d3bce89b21f0e1e4873fa8b252829dc36fe172a92834b5748519d22b8710e7f929424b61aa4dff525854312f494344d50ebba7725cd8929425ca928fdff1a9f292276b3abec6a3f3125b0d27e9da3e8ac953f7116112eae9076d32c504eb5b8690da1a6e12f0da484295b4496d3eac457936d9264414eaa517eb59284fc947d264c308d9293261a0d7347))) (br 147 (br 138 (k 3 5 0x9ea4abb2bd3f) (br 142 (k 3 4 0x11f14697d24a597b25) (br 144 (k 0 0 0x0) (k 6 15 0x5da733d14a5a90658c94adb46a494b2fe4a13a519325e99e45d6c51ca3addec7b1acaea4b3b48d0623e3fa0cb3284a32fd770d)))) (k 8 15 0x494b397e9e865ac54b4f4bfa389ed1cbf4185f1fcbf5dc352127a495769cc5430f2117d4b4fcbf5c85e95e872fe6292c74529125a8a52d4b6ac64a5b465508751169da12929329f2469d96da5aecb1a76838684faaa7d52430e5a9fae49dc949fa8424b6da386513d3e5d85ad1f074b8285a986a790e928f34b1725a97abf13f4b57250a4b058e85f20ccb1c4894349ec962b1f23a0d2b54252516317ca5ceed67f296538fcdc5564a9ba721424eae4834dc57c963a51c8324abb868476969ea429ca1a8aa6438906a4a2c47572b517a5c96252c963f2f))))
(br 101
(br 81 (k 7 14 0x5892a4fd5a5e9732513b34e4b0d13d5897a5cc84569725ec745d8c226a94ae4ad4c50d15b413e844ac4952f4b947427a7e4fab4bb9291610a92a0aad2fcbb8493f57c25ecc98a4b3b99c6c9fa6e504a0cfc9fca484a83354c61a27e4a95b092ee4a1729dc954b8385cc1e424962aff) (br 105 (k 6 13 0x2fa7ea3a7290ac4b91474955d4cd7a5d85dc95374c562509731b1338dcac27e6f57c4f17d624950d46d4a2857a559730709cc9492a7b092470d58a2a5597645492a770d5e91550972ff) (br 75 (k 6 10 0x1c50d23e45ab48fa9eb928456a7a5c94290c8c86a7630c4895a9ccce3e0ad848ce2b516951e5219190d4c636a9) (br 93 (br 127 (k 6 13 0x14129e4694c354953caba76bda9f254851551ca49060ff6b61cb5ded16276a5216124ee4b1f29ea5a8253a4692a432b) (br 145 (k 4 10 0x1364894e52972872c53d4844394abf) (br 149 (k 5 15 0x82a424154b484b117d9f5dc870cd5399a76a7c7ca7) (k 6 12 0x22cafc950905f1cd9fa5abea994b46e4a4769e16ead1d49ca96131f058ab4a584aba92a8253cec2853d4945288a54ae421c9e45ab63f33)))) (k 7 13 0x48d214dd314ac84c7d070411222555b4b8fa5629684a7261c7d218392b244ad4848391a2c9ba0e95d5c488914ad5741c754590673131908912ac9f30c6197a5095a8b1ce3e47c9c9fe473304a962c357509868954155a5c4ad9884ab0c5b93e98ccd731b)))))
(br 103
(br 143 (k 7 15 0xb32c49149c548a9569231b051cea2fcc3215076b9228da548903aa567e4f8be8dc353154a2c5c9564e5622e4ad54a5c9897261a962d91d4564e0aa4ea547d4c414ab482ae52e1dc7d2fc8f27d631d492a444bab6361672552419c8f48a5516b5) (br 129 (k 6 11 0xb1224b92c7310ad5256a2d6622552f5cc744c63b051725a9622d663212622d4b98e96d2555590c1c90cf515) (br 131 (k 7 12 0x51caf54a6238a7a5cc844cd5e39a962d5162d4af15f6f519334dc8351d392e5a72524b0d1254c562619315a85aa7d7228cb116a4ca7da32537b20aa593a5898d5a525231b1254a8b526c55966d3276af5c95b1d) (br 170 (k 0 0 0x0) (br 151 (k 4 7 0x15b1ae8f0d4851526f1b) (k 7 15 0x4f45196b25057d6c951ad3ba38af568d719cad54c35212e450ec2a484aad4b92be4b1d1376b9068ec5413eb515a972a4d35c8ad4fec22c49925456839a7c4795aa3178ad2d858a54b990ad44f96a5cb4c5a86b56abe4a24a9516a4bab456b3aaf2745a9a62d49b25cd3a1ae6922c4b90b1569727d16a34d72569ac495475a952519a7439b8a8952ad58c56c766228eb112a4c962ad15ac32fe1b1b))))))
(br 105
(br 141 (k 7 14 0x95a8ea5274a110d494835293a50aec4a93a50abc95922a38a15dac41370d13e228df434c437a3e4a09b86a6325b5aba508a199af450458d651509139b4aa5a0695d252a23cfa4dcbb4ad075254298ad4262991054994657ad5331615260a2bd6a46c963a51d064bc4ca6692abc8715e939585acad4349576b9) (br 129 (k 6 11 0x98cbd830b94c65e5d5d4871e45b97a5cb06baa545555d4b5495ca626cc145e44d5a85acad0709f435c8654d4bd2d66214eb99ec8416a5ecaeaa166a52349d16ea12acaf2ee7b15) (br 127 (k 7 13 0x13d1765b96b2515520c5cb5c5cd1d3916a5cd6e4aa5c1c4960e2f4b53a9254e4a1489765cc8c92a7a24a98af4b5274b983c8427cd759892a9459c8cd9274a15d92d4a4a293b5965a9fc957b0d050adcd99e8d727d56578a1aa9765e852aecbd8684fa72bd2acaf2dc52aec999283e92b252856b15) (br 149 (k 5 7 0x1554949fcf45d9665ec35212e49fab6496961725ed552d4c6431d) (br 131 (br 142 (k 6 13 0x14f2f24aa4951635254a52a50ad455abc50adc9d3644952a38a6250af49192f48ed64bd0526eb65593f2cd7b26e96b9) (k 7 15 0x5189ca956e539562ba9caf55e4c8bd589550af99b5d394dd6652c599f4955a855ab62d8f6d720d732509cc95315e899c94955a93a1562d8f6d720d732106bd2d5d4fe4aa1c340b35895e4994f552d4ea2547d1c4892850d4883fdbd2f2be7323)) (k 6 12 0x2d5392853d0b592aec4bd4b3664a495722e5424be629b85a973431725ecc6431d0b515eb192a6e50c2414255d63555996e214d092257af4a52829d28443a9d770d))))))
(br 108
(br 97
(br 94 (k 5 10 0x28a42a4a711646521b555248688b4cc7f8fa3683a545895331) (k 7 15 0x41a4e9196283acb3d55450932aa9630d4c4599632515e548fe1ed064acb22a52212ea129ca941dae9524a15e4b8f2a126cb11fca94a9d45551f41d4212b0e4a7508a2aaac61a29e6212ab192a1447c93d2542b68fa9e852e5648a859114443da458cb61a9d))
(br 95
(br 141 (k 5 7 0x5251f4c4a495a98a64a4a634112ab08fa56c244a8a327c874757a257272ed5b25) (k 7 15 0x27e8b19c732bc4961a8ea2abb14b50e4a4954326aa3a547d23612919258aa3b2723a91a0b3723a1770d919378aa0b2f24aa0853e2a9ccfd4b2ee468ea0b2b1234ad4349e1a49d378abfc9284a99f3fed6d396b1fa5e47d2ca5d8d163994f1cd0993925083aaa0a8aa35771f))
(br 94 (br 134 (k 6 14 0x54962bb27cab2cca314b5bd3b4553f8fa0e95a3623e4e49d47251235da7e4ad5e93d3ca1a4695a0ea7) (k 7 15 0x42a8a25e854b4b192a92711474ad1d92897ab32521eaa30ab2c6d2541d1da4a2493a06594a599aba2c683a7e99c7ca340c439471d46d16556822bc58c6d1d9290353ab415f2547e0e8da0624ab7b0aacd562a95)) (br 74 (k 0 0 0x0) (br 93 (br 82 (k 5 10 0x8b26692b6c7d2345449d2384a2a8dc9448d278488b8da06ad28646e924194ea1) (br 86 (k 6 15 0x4bc71318b2459666b11b5924b3d125265358fa3a37a664351f9791f4764e4bd678da06264a70cf0940dfe871094a539594ea9a90346d0942a4ab120659952a3) (k 5 11 0x20aa10e2455121746b2924194f0528d428d14350912910ca9e942a9075388a142ac525))) (k 4 6 0x214912a492a3ea521a8ea74ad))))))
(br 97
(br 131
(k 6 11 0x9fa2c5691d19c912b56b1b23a254b15aa5c116954c4b990a1a12a5cccd6f10648a5e3e1731f918ad24636a912a48563143334fd164cd3f3591d9d8a4a62a120aad8d956af)
(br 143 (br 93 (k 5 8 0x7120a9e89e46c7b43962ad27a5248382962a11622749982a3ab9) (k 7 15 0x938b724c8fa5a7e20ca98d9cc8d8955697a1ae2ab3f9595a9520cb94cd1b549fc4389f9bc7fb58f6284ad8d91b4782f95a41a676b15b1b0ad4a9ed528b15a2f28da129094294a555292a445552a6ba72489065c8d74e51d20d3a97256999474e51d2564a109414614a52222e3a951d692988955091d51d1b5c8414ff3f4cd2712a4588b5fc6d5ab5)) (br 141 (k 7 15 0x50c20d42478be2c8e23e95ba18568fe22a93a855e54cad2b610fe2c96a5d84daed5f15b3f0cebfa1ae48293a579762d473244972ee87490ad5a95e4b9215dcc44d656a395a5052d284b3a1cb15782b6d2d28ca26aada09429512a5d2c53a4b8af17c7f5dc34568bf2c42fcfe578bc9896d215a8b94b97725) (br 149 (k 6 10 0x58a749117e9eabc57aec0e58d1d56a58543494bba5c749fa3a57976abc8d2127eab95e5d94b20d3d4852593c5505) (br 153 (k 4 8 0x15b525234fd4324aa1c7492c5505) (br 147 (br 142 (k 2 2 0x2fd21) (k 6 15 0x4d55a25caf4acf45d8bb9ed245a9772514747a7e3d90e338e63f8955492e22d3b2ad5e22c770a158a7aaf1fd770d48420c972be7a5da4b15)) (k 6 11 0x1254f49d89da5a5c2b51da7a8e8b2bc15f671fd4f29e3fd2e1a908af2852584a2abb0af25cb99297690a6357)))))))
(br 95 (k 6 12 0x1374ad5721a90a12bb0a19ea56928a32f4a986a422ee3a28cbb26aa984c9c2552720d1629e4ca123894b92ab4832a4b913292a95771f) (br 94 (k 6 14 0x29d4911653a830d14eb92564cd157f89294f0d16b45ac6b7a6692c7d279791f4551d40d0e4949d90aec5061a8a94e90aa4273254760e9b92729e1a8aa56172951e606af) (br 92 (k 6 13 0x13a5d95f2113298a67074b52f4a45da432b13b9fa662895f2526295a0e92bfc5263a92c9c4ba6647499495055da4e266b1bfd272ed531f) (br 89 (k 5 12 0x1031cca312b0b64b8aa48c7d0349d5a4e95223f0d15250c54929430540d4abb) (k 7 15 0x7b2a45094a4255248c9c732430321a81a0a83915508ab16d52a312d4c5294952b86a1290933084c1692265332f8e254c8bbfab48695aa925e9993284a0aa113d4bd0556c963e2966b21a8ecbca34864e20a51c752748606bb17690a064951d4860eaf)))))))))))
(br 108
(br 94
(br 134 (br 83 (k 5 12 0x28a4b6b2b6ac25676228f42c892ba8a627102d38a626112ab1) (br 97 (k 5 9 0x45458922a8d559108738aa3692a2988b238ad25107558848e44612c5514acb49895265) (br 146 (k 5 8 0xf24e742c0ac46be44578c26b9376115f5664e9da5e91a3731) (br 76 (k 3 7 0x1949538dc5512c531) (k 6 15 0x12d455454e52f4ac5465a2c5514e49ccbe3e91a56ff28ac290b3109cd65455b491554512c6e2c088d5a555b091fa8a621525fbfcc0b5d3149cc34f))))) (br 152 (k 7 13 0x10746d1d10e2e97e518a2991d48ea8e792aaac8c2108a28510a554a54965e2e8a5215253c8612728ec946555475439255fa24b1116a788d4ca82328b0d5541654ea1073322c5f6555b29d0a28d536554a1e4bf2c452a724fa8c28cb183d4e4a48e4ead25a22c6140d1a0b196afa3cc1d1b15948f231d9291f29d2740d1b322358f31d11d46eb2b0c950a2471b49cff40e8a71) (br 146 (k 7 14 0x12d085acaf294a54415558ea2440d2746d5a1045926c9198c2c9252a18d1341045215225051232944ac9274a912612364e60a4a4f27106750cb249d122540a96446d2a698f434c1489488910ba5fa2465414a249c891646b994c3810b244851caf30cf29cb2282d6448ed22be0a69514e235ca530d84a29224155e9395ab1) (k 7 15 0x2c63e8dcb4a0c544a52a12945722954884faf261a9e91b8895476a224f1b45682544a2328255394548d48e4494a8a93a2b715451d38d24429394548ad255d5e48a88abc92a52a2c995b52253923a095138ac23fd2940d1b49d62ad))))
(br 99
(br 129 (k 4 6 0x14b1b445312369ec9c4c8fa4c64b1d) (br 145 (k 6 13 0x854553927e45591a7aaa8f8b75ad119ea0c9aa8a46eaaa3a722963a2e34f1fd5551caf4be1a4be8615e97c367b5b21256d1b98909b0a7a46d3d9da533715a25f31205415293a34d6325) (k 8 15 0x10d495591423e95a92c74524834963b3127e49686414a4a96c70910a2ee8a9a89992898aa7352629ea952584a3e88a2a8ec9c4252586a868aa3a2c427152619fc52dc4698fcecbd91da5a7626a928eb094553910950a231d93cdc525258e892c351d4464f2f050cdd518ea622948a89eafb590d50f2a5af0e52427d4b31a090d2cb271625094abb84852ca9a39770d525316185da94288e2ad10a5d94a569a6b115a8ea764b1b)))
(br 105
(br 89 (k 6 15 0x122a09634b97a67254352909b1ed314f8750af83a228aa9576092d3ca1589324fc25312beaa9c931274711323893b258ec8c8ecac8aa0e94a62274a18ea2303) (k 7 14 0x7f93e950a4a44812652aa511a26e7a35c914a93e5e56352a84494fa448911ae8ea127d5091d48cff4e8992250552adc2850d7f97695aac2c93a8694212aa1142a55dabc849093fd063fca55082370986a545912a7112b254c47704fc248b4a9329b29452a8576b1))
(br 97
(br 82 (k 6 14 0x11d4ec2d264754142d902566624896325023e3e8d8f7051d4ab4890241d1f544812c5119ea4620a55a4561204b192a542be929e90920eaf09b4bcfc5e22abb23f0949c7910d3f46c8b116afb1966a1) (br 78 (k 7 14 0x11f0834e63e95a464252393cf48daa623aa0a72a14251f93a7b4923682a3a4a8b125682d84e224e911c4cb251251d4e2d489154511bc9514d69212b71584b1148750b2a2a15252888da4551444ca49d434fd3b4f54924ea5a7f394d50710a9ac7d232929ac6d430d) (k 8 15 0xb1051554b329d630d19486a44419365994e991642379b614588d63ca0a672a50609138c35794f555bf895a468da2d271b682aeeb653a8483a3e444815048aa0a8fa8482a4eb19e88d85d2054b8aa0aa12a6c20cea1244a92c61a14eada14b6d16627d04da0ab1244fa56c4b9528312e7d50a92750a72fcb310238a62af3e85d9c44ae361cd3983a3e829f563251459a8a68e25998c318fc8fa0f0521cba2bc793a8af25c851e4551f5022bc9722c16c974197648a1425e5625cab0f4a15d9c44ed4d1d65a4d5794f5425d588fe20c578febb0fed74c84a54232a5b0d22222d0a4cd545d9066bcf55295)))
(br 95
(br 78 (k 6 12 0x81a4e8dd951f2546bd8453c56942a72663a51495939274752d3fe12424998fd245162247e1282cf42474b4fd1b458a94c9454d61253c3493939cdb6a564fa4256220a91c0ac248e8325) (br 86 (k 7 15 0x459465d8aaa2a91496071d48c24b034de3a1255dc763e8723a88892aed3f28e3e22b0395a5ed70cfa2c6e23ebbc389eb792350d37ab8ce25eaea2d4129d4661d1d4a51581bfc8aa528ea1a95915564ff4753f5ee46af1258e93157c6c48d165195e48d254d5762eca32bdfe13e370926245535a7aba45682454711d4fa50d2b605612c443c6d1f455034764a263354961327) (k 8 15 0x1111c4339064fcc4268b0c54e253a0a32a845393289112a28ca3e8e28aa0a22d0920aaf29e849544de1219c7b458e27311d35c7b4595e8709a389f45790ea750a3486a0a14e579672527c41de4710ca92cc4fa051134713286a2aa344251b0550a445093244886c54a5a3e65414faa91420d4e2434849548fa1281c94fa82ac40f64d1c4fa236aa9f6620be7d1328386848a648ba4a4a7527e8aab28d8a5cad2948d1511651c7d037f87d29299505259394f20693a8499505256b8a3c7cff49d2324e9949449d5e47cff5d93e48ac61295)))
(br 93
(br 86
(br 88 (k 5 8 0x8b43932ff08d1d48543c24b688b164957fa6c9292a9111629a12378eaa5) (br 74 (br 72 (k 3 5 0x14e45a1cab156a5) (k 5 15 0x25a9ea229aa34ab266121948d224d22a9c4a5084b08a54562241052964b3209154444341)) (br 81 (k 3 6 0xa7494a536c37acca9) (br 109 (k 5 8 0x92c7448ade50a5ea523a8da5e9592593abc4ad2786a068e9418aa0eff) (br 53 (k 5 8 0x51284379324597c2650e229664d0a222d1a5593271099488e29ec943691683) (k 7 15 0xce53aacb714e8d2ca1528b1bc9998b022d2469c555b0aa22a2989c465262a8cb4425843a90aaa87b312092549d0346d15a09232aa8a94b2f152a1d2c52d66224cc388b28b22a99288ff22a42a4b2f1bc54e5a46dd4928de53916a989e549675906f2951aa9d9d2287))))))
(br 82
(br 80 (k 5 9 0x93a473d4c4b311f46d1db191f4ad1d48c5e59e1491a3e4c6376f12a53a3743) (br 74 (k 6 10 0x184812c421245a463e20c8d8da2b495b42e9094ec535a4ab4167a51d84645454892d46e82b096325) (br 158 (k 0 0 0x0) (br 146 (k 6 15 0x1151391113810ab32b2246e5aa0cc56120459844a09221d1915052d98ac2290d44c63645a5a115124125a4bcca82964b1) (k 5 12 0x46e0496883515040df492445f20ca73283a1acc498db446a0b61)))))
(br 74
(br 84 (k 3 5 0x28288cf44cc34a1) (k 7 15 0x20bfc55244aca8a9aa7a21aa1a3e716448fa877946ad28292d4453548d1baac2484a0a56eaab0ccc579695e5591765a19eaa82c9449d0935e7a4f5154a63e2be562047151571506925064a5c551204a2c45b12121551a32dbe1a0cb0949cab35e869923621b1b47d2384a4e23e94a4709104458fe57955fe2529ac2527454ab6b922a1))
(br 88 (k 4 7 0x591ac7709b3a9c448a14418e242a8525) (br 84 (k 3 5 0xa12243fcd74593285) (br 146 (k 1 1 0x89) (br 80 (k 6 11 0x2bc9b213054544cd091d89a4150636ca3b1954539ae4893685071469ae4d92265136488aa8aa0a2450a6d04d8ec4d13657a0c579c51a75) (br 56 (k 2 2 0x1d515) (br 158 (k 0 0 0x0) (k 5 15 0x29d1504769226907312a8c28688a888ea82a2a8915b20ca72261a85))))))))))
(k 6 13 0x4f52f0b3a58f695a66359cd050d615a6b24e96829fc13285509525293a3ea1a53832a749992a8c4553635ad655a5682abc4a463264f2ac8995191d27e4cc960b03)))))))
(br 90
(br 92
(br 99
(k 7 15 0x35d2c5d8bb13e4d9274b294d61764de3b212e89927c932bd7f1b2a2409424ea5a4c63692cbc56a5e90c9c474994a57e17e1124ed0d329dc753190c8c909765f921264bf4f95b030bb2be364c45dc7e429b8bb4c4bf919212b64f0904dada1cdfd93176569376b32c408bb909ee3e2b65e474ad15b1f56d490bb90c963705)
(br 105
(br 81 (k 4 7 0x9ba6292c7407a99294ab8ec1c2be7e3b8cf1b) (br 149 (k 4 6 0x57a653b12f52e3a90c0c4bd264c55e2954f1b) (br 93 (k 4 11 0x1fe863ba4a95244a72747f90537a64a51feab) (k 7 15 0x1eccb26c205263d8ee659361754e1ad05b892a4271a49549bfa448da5e7fa0755048c860e81d8c4d8fe55951204a12366b1045093e5e1664c956612a2812444995ea14a94340d4b585552baa5cdca8cc6424fd3b2f21c93b2f4cc90c6e0b1d))))
(br 103 (br 147 (k 4 5 0xbf46d03212ad12f2fd2250e431d) (k 7 15 0x1714882798c7451e862653e92c84489024ee42267214d4ad28eafc744992ec3187634ee8658551a489329ca384fc85618e9cc2fd3f634ec4fabe6e14f2f15a5493ebf98c6c48606578a1a632152d058dc1c3d986a58b6658a5c142ae970927690ccd2e19d5516d3158caaa629da5cc32b4bf0ce1cd3b4ba7e371f)) (br 79 (k 0 0 0x0) (br 95 (k 5 8 0x46c1de3651a4ca523632c548ef1b11ba5b032b48c4863a8dc9cfec3) (br 151 (k 0 0 0x0) (br 87 (k 0 0 0x0) (k 8 15 0x2545753c4abfc6f1dc476425450248a5c9b11f20a7f8d856c152e23e8dc74ad2370551a4c4cca38fa5628dfeab14655a0a95a94349254c8994081bcff4890946e3a4ea5c0f71f3baec3187e1eca22431d4c9fd2a475251278ec848fa4a47e4293c24908e6599270727861284811fe27a122b8de92a449913a47d4d3194d1f84a9844d275324752b53e77212e94f5653148d214ac5d8e690c7cd604ec752f1f07b214998faecad12ea5a7f2b06f4753f4ae4228894b43494952247d431b82b0ca7))))))))
(br 103 (k 5 9 0x7544abc46e3e838a3a563a5791f939072bd274764a1bcaf2ce6291) (br 99 (k 5 8 0x22444942a517727242828a15453152a4b1d08f50b0c1d46747512af) (br 97 (br 80 (k 5 8 0x33c9d3f06747c6c7f8cb2a47748a3a1a46533a2c4892abb) (k 7 15 0x9a65a44a911e659524d93a4c91642ac45d8b21072be1a5910a3b9058525a5792786a87790829390d176f36d1215889aa091b8a869134591247b4ea53250bbbf91fe0a66958bba986f1ed411245d93a0f4948890c74bb4c83da44f29515265)) (k 7 14 0x435054bd032364f889285233108da0b31448ca50a9449549237314492aaf14250d254b523868a190931286068abfc5e591545222554232891544a14ae92486622456192c745895641d0d46c8dced2324a98a6e91d654f4d879414a35285e65a4ee4a95c345d92b2312a92c845884ad2d634589551c7c2bb17157f84da85491ff3129525179524a14952a4c642918eb2c8d94a23a3a9474b5bd577fafd27)))))
(br 88
(br 92
(br 97 (k 6 9 0x4d90695c6d33256a39cc21c778f887af86f26e9e7faec2849b418464ab8fa149d11f3b90242a55769708d96f1f48d063395ac7) (br 101 (k 7 15 0x2160e8da452b1cc438ce10e5fa54a1296120ce5f99882a94a1378308de87398ee1bc774d8952046f4faec2b4670fe7ebfabe1071b4f88c956b89225eccd2510a52c263e425114645dc95fea305694b094463e8c86d28a9dc943395a5dc2636c7) (br 103 (k 5 8 0x27cb326c27e3646cab8196393abc938ad20c9b4ea5c274832655a4fb1cb1aaa12e4da4636d3) (br 95 (k 4 6 0x1328352c24e369f2b44c93ebb) (br 105 (br 149 (k 4 6 0x2428ca23031455b54e99a4b1b) (k 7 15 0x46d1a8ca5b25595755149541497a0e819fe4d525142951b44ba14bd1f4cf4720f6327617e1221e221313193b9f8ee918d898c6cb22429112319444597fd548ca2244525818849369dd54a3aaa37a7f2527697c6456d75aacc63614298c6d6383a0c37925388630ec97285032cc77428ff165321bc40a14772e8991bc4c8de8536842c946153c91a37091fe43a652a1bd4f2653a0e2874154abb)) (br 132 (k 4 6 0xbb0c24b9771b20ab8a4a60d4b1f17727) (k 6 15 0x13d6d55d06439124692652852c6d2147d234f95aa79f48da4e15f1b49d2f41503ab91b46505b68ad27d7b25049c6d0349eae416da27d7a99)))))))
(br 99 (k 5 7 0x45d65231321c53a2c9055088f2650556b0c47a3246cbf8689f1d512af) (br 105 (k 6 12 0x43481855416629b1368711216725585214a52a5095d177258c91981939276a1a7e9cc944d93f4f86bfc235128c93222519265362aa35c94994a844c9492a549ca6e1aaf) (k 7 15 0x91092ab522a3092c9d369d116359368d925256062374758d3993abc538af274de870e224e42c652a4661a50836a6c9d284992149125422cab14c832163e379227711f53c7237a1d7613a4793253a627110b0d24a828852ee323fe1a9590d93a555e2150510e4890a20c3552c30a7aee4a538bb458868ad51cc522262a2a724e64695aec4ac8b5da7f255748fa4292d3ca77f9313fd0d54986cb))))
(br 86
(br 92
(br 97 (k 6 11 0xa912a414954ec6c4893241495549fc26e9629e8148c8d9bc41d4e4ecd51143884a36871fd2a82aec2749943a0ac7) (br 101 (k 6 12 0x1290da4890a4fd2f0912325276195af244bd4fe3f3324a84c1c4c51d4a53f2161292bfc23a88d3cde4c64a254a509143a0612bb1052561228cfaa91098f9719291b445094f646c7) (br 99 (k 6 13 0x20a81c9491c24990a9c9d1b48e1281a0a4258d2644d4f46249555414a331302296c21bd46369524950a810a54c91f48e1351135848652953311) (br 145 (k 0 0 0x0) (br 107 (br 78 (k 3 5 0x49aa24c9c491) (br 84 (k 2 3 0x10941c95) (k 6 15 0x494ca5a2da12871bc1bcda7b29c99a4a10e2a93d272ee1253a8c358f65f889594475d9fc53a0a4a87d29d468520e9288751a4443a7a8292a14ca74249522493165464fa5c2560692a0a84a0eaf))) (k 5 10 0x829c44aa449390a4ac44414954be36aea064f64eaf0714ea5c848af25cfa4454ea9))))))
(k 7 14 0x1868707545586bf4bd052561bc8b2661a8e91d81a0e21abf085488e24ca5446e4637a1d0561abc1c92547482c6d0349d2f57b3c82b2c4a94e4951549d2221d052553254942244488de8710748c14a928586122872550565aec24e989bd2229441d231d13fb5a4a53bfd96a32b2264712854a348a11463a1e48b2a499578994953614237a1c6b41586c7))
(br 84
(br 92 (br 99 (k 5 9 0x90a3291a7d4f26e9884f9f49d8f896c7d4a2964693c24828cec3) (k 8 15 0x12f41c46a5a4ae32aa855d8d3f2beba7d11f56d2b40cfa93de44452b3edac8fa5681a4e295558cad66124e88d3c94a6e88885255758f8ab234bb93c242ec8728e0688a12a723617f1b17e4aaaa7f14a4ea5d06484872fd05338b2b1a94c146509a94a0a8507f0fa128da552223f0912eff41dae1748741488a128da5443a744ea9576c30812954691881234a58da7e4844f9225dc7d2b444aca629dc6d23998bba78ab1ec8124c82a7cbb296124244192233c6d3325d86cb07d2f4c2aca82a14954885e56548c6d03aa881d2d6b4ecab6b81f4a74260b1b14f0312e9ac7d3ecf)) (br 80 (k 4 8 0x9097e438ca82b0c245558ab5cc7) (k 7 15 0x121105654852966251531ce92948430ca53acc4ca4a5454c70a262756141963345414a5276da7111b8a92132a8a0ea7198934a083aab3452151529633615542fd4a7f9270bf454a545c646129dae1953a90a82cc4412459e63a245f946678cb33cd7a086ba2cc7a78914c8d7539870d)))
(br 82
(br 92 (br 99 (k 7 14 0x151584a1444414c2a89792255198909264c3889431d14247523b0a23a924e8f91f5de3447d4f5da5e142bb444592f64e81dfc88942185999892553cc314682c2577711098f84c9871f5d91f9789ea12a7aecc39382fd769981d8c40d23989428885fa653b41577471055ad3b8489d94682c243890298c963626f258183ea1e469f) (br 97 (k 5 7 0x2a31b20a7f4441dcd6278ab4a93182aec2760a4092a97) (br 101 (k 6 14 0x1850e37927635fc4b61292a671d24a99d1c83030a1d0599830946874ed05848814c64abb20e41d767323aa39768513e41884a1d3b23e95a37055da5c7fa465da56d3) (k 7 15 0xa7a4a555643592b5124a38a232d15643821c6418c7527445324452d3e92d4c64aa325aa89515da5c938a34149938919a8a745d9331bc998e830aa3314660684898ccd3740e220bb8191284cc64a13292c7511466562ec37aca4eaa24154e4cc7509166b0b02226632583843a5e82c74b3a06bb4ae364ec07a24a22bb1cd668751c8ea232b91b4c1ec7f20c39a1c8ea8e9b2ada618546bd099495463f93abf)))) (br 80 (k 5 7 0x5049930c8daec4bc952cd768b24486a664c916d3) (br 72 (br 97 (k 4 7 0x9520a8692aaf105464e20b2bf415061aa1a9d) (k 6 15 0x415771949d15105314950d082c95765925483a5693abc23c6138a626b88f8691b435191e5054488754c4b28d06465254ab4cbf08ea3f2d4a82a1ea323c97e4748f917194c50d119999c546cb)) (k 7 14 0x22c639e42147924e3144cc432898a92869fe6bb4cbf1763c90a45b2c4fa3ac7448cb146794a98444a1a4a8659af0d113194c682255311843cb2e664ac9520cc718e892fc98b5e4a2bcbf5389d2546131d867117e0b29d1546d388891885fc950d30886984251a65797e63a266299))))
(br 80
(br 94 (k 8 15 0x834fdfe48dacbb1225cccd4f504a7023c8795956bf52c5cc864e23c5f99e360e2bf23c5f90e90a0a6712a9120d164849541576c323a10e82a649d22d36265720f34b4850561b1c8a91f828831c4a722e420c2670fe8b4a89bc7505455072731f23e82a0f495b4998bb6194f192e53ad70ff4c44c643074ad194551b999792256509452652bcd14a58b295257154c851d144394690d54435197fc5421b4b21dfe0b9226ba5516d3) (br 97 (k 6 11 0x8d8bb211ac18e3f0523ea7a369523e9193d484872fc95938bf1b4958d94723e7fa0c3db5d2e414955da748f8de93a46c7) (br 99 (k 5 9 0x9908327e6a27cca072658e9f44bc613ea070506534d3210e37c7483264fa85127849769d) (br 101 (k 4 6 0x13353cff42443a8c1bd1abb) (br 95 (k 3 4 0x254bb2bc9d) (br 105 (k 6 15 0x23a30922655142acab352520bb3d4bca34c85d13cc63d84f18c774387d5ad4f14ca71c956264a742502852f24bd21949099ea34bc8ff48e66a78b6ca51b48d3d84a5421cfa4991a21d4e9d) (k 6 11 0x2072b12d072ac212853da761b556174734aa8c424ba5192f12253c151a0e6418f6578fe992ac614aaec3d90929d1a439269d)))))))
(br 92
(br 99
(br 93 (k 6 9 0x9290e2ea0a9926ca3119415322252340c874f823c7d4f1bd2748d869d0814f88717442c45054c89927cde8d) (br 79 (k 7 14 0x991bc92a6ab195f9d925a583498431144aacc4368c2c992ea5a04718d9f48cade46d2ea5a7457636bd09ba8fbf68d875e56b276a1a3b4f3e851e363d9f46e15f51e36358f6b59f54f2987b26d33030611cc9d5fa421f4bd275350d50f23) (k 7 15 0xfa4693a42a6b1f4bc9ac9d030834dcfaa1971214694663e46e5e187194451f4c64e91a06264a325c7a13b1f48d03259255151b4445c4698fa5f0540cb3471465783090b1b25d06978bf17e57a0c979189953c9da5f2581d542bcb2902a3274fa2347d2740f6865563e8ca6285515054c893a3687485056192747d0584834c44af4c3612468dcc64b1d)))
(br 97
(k 7 14 0x20a8326c911bc4393682a5c7f8fe2467f21d1b4ca547faf64a88eab20a3b9aea700ad231fa588e47e569190a2971f13352e3eabcad0739888d2c39a548f8889fe56adafd3d23321938828b393d7bb1afe91107471054b496a0a91a1a4b1d1453990a8e859e3aa29fc87a5a4f2b1052c88e21cfa678d841e0a329654723e254fa830c2a88a238b5d2e12288a1c8cc850509aa4688a1e3e2f9fe42a55769d)
(br 101
(k 7 13 0x9192a129b20e99a56ab0fa415354fc8292a9fc263e34e4a1634ee3e9f21e66030d7533b1a929f1053e90e938d96f4d4a5a549fc95fe1fe3b922872ad4720d0a24b1f10a246bb1b3fd7aa307710b094d8de0872247730882985030914c48903254f9250de92a7d1abb)
(br 103
(k 8 15 0x2c2c0aa22664288c0c6b90e41c7c4dc9c0fa2891a73212630fa934f9094cd258ec6c558a721c6b12d5b2ae0624b1d4c4849329f8d8ab26d1b93abc1ce3681a4e4247d2653a7f11b49e42a889b38a2226c4463b1b57a1490a8a5f91f1ed0e2cc9b4a8a5c6c7f0fa53c0e0a0718d93c4148d8da1453c0c90c9d5e9124e4d8594c6362067b0a238cec9dc9c9b0fa2ca3b1b4ea5c47532a78914764a5387b122259069b52cab83905254a1a4a98c744963b7f09b1ec9948d544854b4bc954889b2589b50d8b605774253b2cd1c4b99e36d3)
(br 95
(k 6 11 0x4cd8c4ad2ca989e2c92b274bc2561292bfd0329681a4ead849c0c7f1bc9995a741b4888ba954c9462653abb20695a5eaf)
(br 94
(k 7 11 0x40c7f20c872069f206a70a781a4eaf246959fe21c832bc8e979596aa9b112ab2f6b2a8e4a12f8d9fea3181585514c50a246baaf20e95aae662452112241a6c8720e819feb308597a0a4aa42af2367fa8d32d3)
(br 105
(br 74 (k 7 14 0x2525d21c519a451a4cab03d438f6499564c8b716629a1c3feaa9ea9a992acc2252b71ecab234224f4499325598444a529e89a5511a6d13d4c8f483211793084c9566199883c8503a783d186135111b42519a89444acff48e663e92148e9e5556d46d075253d84a04378faa7a12212b32750e4095691) (br 78 (k 6 10 0x4d4611259787b4388ce0571829469109330d844c84cc0d0746e4a4cd2f4ac4ca5f0382887234a32de6b2110a0960a359054c9051448d18c77499c4a2a6b11) (br 70 (k 7 14 0x94c0d071324da8a9d8831b4944cc8c84a5681a3640d1bb39aca8d6448959a28a72966f35d5963529428519a88992a1c29d234cc3ea6a99bfe2283a4a84cf43686240922244aa1046d1566a2253d92c849fa764951d97a66959295e495a263705) (br 54 (k 6 10 0x10ea32bca7112ab14699132910d72dcab26c18489aaa4a9997843a64ab26e962667a47511222592448346d4685) (br 50 (k 6 13 0xa3154518e63122511144598a26112e30a04910a7439124894628cf64d86349956444911dc634c8411c4d21114251baaa6b5141484a0b654a430933194f50285) (br 46 (k 6 11 0x444510814c9125509a44a449aa0a6104c94629ad94dc78ae1111c913554953d1e911204934965a28d594f44ad6631cbd258c9614ac40c6e0a85) (br 42 (k 4 7 0xe26b13c88a36a304a95a363591b5189e7d) (k 8 15 0x26225244959ae26469204aaa4a41a58318ee872ca81ac82d5954d9e8590ec6918c30b1a94a7a8197855a1cb722493278591a4814bd1b51a1410e35946856445221549968a33506fa1898ac3254867e9d894a44814652197a664852553c99958992042447240932309127d8dc144f4254b946449220d64f50e51d5454502988a488e447f8be9f93318d2597c64466a238da4388894a52240891206370542914204892ca911853d8288a5546b0f52d4642a31d46d11aaa332f2573d06b0f53d4b5664113c94a6695a128dc150a4d))))))))
(br 87 (k 5 8 0x4252f4851112b4293d92c644f5219589325699358965dc0c9da4225485558992ad7707) (br 93 (k 7 13 0x10923492a0a1036323e83a4f09111438d75142a6446a0a97a9c1cc451c50e348f6408eea30c6978be278eeab16f50ea2968ce0aa9929d1a6d2123fc5d0fe3990a81155114c8426229949481469092652555a5482835a0b210c296a3351232512450e245611c51a9d) (br 78 (k 6 11 0x1334ad032671949c8c94e84d444152e518ee414a34f91a4c92fa89c4495468ca563fa0693a448199310e5ba589921d0595899a7c9949e7721) (br 74 (k 5 12 0x1841574b54d635d63e99a0e93c244a6a293a4288a6409e7f9853dbd93e39a5325) (k 7 15 0x12f40d5b49d1923361644309c4c78e24664f210cb711219fb3249ec69688cd8d2dc08f449cab1113e498833d8b655a44439264c87b132ab21cee0f6872ac9e15635a652529c8f9fe93c25022649721d66852a29f95584a5a26a928e208c84909845115590a044f93240a4481c44fa6d))))))))))))
(br 68
(br 99 (k 4 4 0x45abc73246184ba1750e9b) (br 101 (k 4 11 0x243255048b4d89b82aec7f916952dc7fa9cab) (k 7 15 0x379fe3fa2c8290a9910d4ca5445aac4aa9e4bdfea72424a89992b218394197a5693abc21b074ad2757a448aa828391f8291d2463286a744f94748c42a0b314d90d12148b02b6ab222c9531262995790d2c26128e7113951e4a2aa998cc8441e4aa49258ca1a9110d92cc5fe4c4a093299c6515435aed315ebf23a2141bc9d25ab645c0d1b2b3275788ec950510349cde428ceaf4891b4eda6cf)))
(br 72
(br 134 (br 97 (k 5 8 0x14446d3f4acb51923327093d652d4a8955fabc2bc774a90ebb) (br 101 (k 3 6 0xa312913663254ed41) (k 5 15 0x14712f96ab24392abb4fd2725e4aa56af09fa972553c555053197a869da564c6468db4cbf))) (br 152 (k 5 9 0x1552321844d4a64a2eccf32ca33a84a66630987850ea94c950a34cc328d2b47e0a71) (br 56 (k 7 12 0x8ea0a8aa826563295090ccc93d04c38c8d482a2aa293482a2a456a26c5955449930e338513351c4514d4113ac32663379093d057930c998cdb493a3a57891a8f1d25eaca8e90bfda65f84aa74d32bc83a567fa3f470dea395e9ba5e95a3f056b92916441e5a8c8f282a744aaed8725) (br 146 (k 6 12 0xa31e52f414a4b2223a8fd2435c8a3099e619641ed866993637c653a24f1923e93b231d1af03bc82828f1753a5db0ccb15ed78a9412fe5295) (k 7 15 0x75454a8a2aa0986593422ca2ba92661cccb61a9ea0d248ea2a187511d541456ab91093d3c474351ed3a599562995e65b0e938512347d15aa95561a8379292bca822989d2bd876d1325f99e20ca66582a86ab390aaf26cb32eccb618d32fccb5043da4e1ece61ff1549d5e5db0d2b19)))))
(br 56 (k 7 15 0x19d2b07f6ba7c872ac33d0a35ca713ecf30d2aaf0c31871d8cada24e7f95eca8642d5b430d0a3297e4ac74d392a1a9d11d6797e65a8cc728222a792065da2b5164571486324bd1525446d19a28d341645219283093a8a92b455b541645518690d46431cc22ee532515463c166299) (k 7 11 0xb28c23486398451ca6629927435d334120a5197e3c8310624113431cca7998ac20822a8ca98a668213a9990c64a894ea086bd04328aa42cc5330d0d3134a2518d75050d494a4a82d328cc21a6519844d645192db2590919434679ae939874109922dae619846188c9a44192c84f295)))))))))))))))
  · exact (br 99
(br 144
(br 130
(k 8 15 0x47cc4cb53d014dc70a8c62a03391c2618bb4e677250bb2dc9d2f4a918ab54d85a89f5b70e96b2d252c6b75c8a6a65352dc429325bc943e98a549bacb709871f08eb85355b572474b0ce5ba1c28ea727f15e9dcbd8a4fd3519d9badb4129a9f8c52ecdd24682e1137ae947a0a7f450bda0a8e99cecc38c8c3476aa4642ab59536665a932b93745e9625a9bac32326eb863e2e48d374a6b14b516a4e88d1e49d5358a5ed656d30c1fd195d9354668e9ccee4b1b0af998914ceae1725a98b591ba5ad151d8d8b5234dd3146ea6b314ee4a2364eadd35314b52c672fb)
(br 110
(br 136 (k 6 11 0x11330c9110aaaa6aa111b544b749d0a16e85aaa4a9aae43a8fb45d892bd2744e4a2e4a690e694be6a9d0712dd722e51349c14df645c750a474c2c5) (br 128 (k 5 13 0x45c8e98657aae9fa66a6a5e938a6a6cdb89adc93a2697a8c5e96a8ea869fa66978a94662ecb) (br 139 (k 6 14 0x26c5e8b35c84798a93dbd6a4e84fcecfb2ecce2f4e2139acad73b3dc949f899d751da1a9ab994db691db0aaa50d234fdf64ce6e92c6c0f29f5e9265093144c89d54c55497e3156acb) (k 8 15 0x2469cd1531474579364ea6a51cc9938bd544e12a4544e1a3a66bb9332beceaba3ca2a4a9a9c636504531bc2be368b4cc26d7a93a6b255191f544af55c2d4a92769a19d6147539948c6db2662a29f628ae8e85653c7657d2c4955e4793e9b061a0cc98f8de4dd5757c6d6e5553516e50af4508f2c52fc4893ea923a4d97a48ad597131458d85dd353d1974524689cd6824593d0e12a57664cd66616657a14554d4bd619473249d9926d89d2dd77271715868ebcc6e4b19))))
(br 90 (br 128 (k 6 13 0x17a67ae262cfbb28bd97a8f2713130e87172862da7d96743939435b93626cb7297279791345d971d19e50d278b8fb25f278ea27452533519692a5f2d) (br 137 (k 7 13 0x11b3a91b2dd3f5d2349d2da98d349d862d747d5345ba768e384a2a9ea0db6aa1f49d9c88f2e49b2dd932504fa3cb732c9b3e912bd0c113b25214ea314e19c8c5494a12e53e2e593351964c8b74d542236a6db465cc579628c132d731d) (k 6 15 0x429824cae4bd494a131460d335e66f1d17298a4e70817eb9a1a62575339bc6d2f23c9b8c524542c129ecb8e97a9698b32cac9933b0735c4c99ddcc54dc2b6dac4c8b962a4efb46d431c2a1c7e4b17))) (br 98 (br 140 (k 7 15 0x24b1b4ed334bd1f236576ae5b99697a9a9e8db4fccb4ed374cd2f15f1b92a0c9ea4a5906d99697c968f71092d754d2f53d418b35514d4d4a9658514ba46d7470a74bd5363613350d37ae92f1b3ed1792a7c275c298a4e4f4a927572bb) (br 136 (k 6 12 0x50d25a291b4d11b6d0bb50ac22ee4a5166a9d2da45c9f51cbb5b5635c8872e52545cfba2936505333ed5f3d135a79329b857c4e66a1a5e50e369381ecdc3057257ccc9bc6df71d) (k 8 15 0x16b4ed4d1c227cbb5cb2c9bcbcc1272aa977250e11f5625493a5e8af2e4bd274790795557a859289eadaa6d54a6d1cb6aaa52cdb9ece49ccd428f574e5622355e4ec95824cc285062753e9cb6d4b28a13a6d6e2a4216a224a1eaf5162a87d54a7c9c96597130934c99628582132b716e5c982cb2ab4d89a4693c744f9c29c9765645e97f378ea6247543aaa9a263552ed39929335044faaa9ca8eb3d145568e2db55abc942666e99acf1d89c6c608b1976b91455ca6c2dcaf3066e8bc7636fb))) (br 94 (k 8 15 0x4c4cab4c04b90aa60a0365464a19c3552aaa19d4709869d97654d434ecc92ee4e23665adc9b11b4f8b951936e116f3267719136a5a73278991b7d8bb1c293937392868c8975523ec98b8a59767dc9cb5c5e03251722dccb898e149d4324e32d6f1392925535f62aa44ccb2ed3f24f3b4de8f258ca37452629293d304aa993258b892c6d2f16efb29a97a871f8c860c8d2f80cb428cc13a824f7532c053d1f50a1f4a1286a89c2651d4a8a8670a14c1aa93d27a89ae68b1d) (k 5 11 0x143586228ba26b917289db445d275ccf50107d2e67a51443cd602c1172e1))))))
(br 150
(br 141
(br 130 (k 6 10 0xb19bae4e10859b92ed11f63892e5da7256d24293595c9a270c7c244b1345869d885274d12a5c30d172689474cd4d505494e5597089b1fe7725) (br 134 (k 7 13 0x111504a0cec56ca95291b311b6c315e57d1759e622b71717ea596298c964e15256ac586bd0b1929961e52f36c30d1eb164ad457a224464e324a998986dd24e979462456e24d5e0fd2f45d4a22ea5588a521586d1048d1cbb47e4a3e89f2ec9291691528b14e891275ba13eb130cb7295a245cc3504a3977255e952e1) (br 140 (k 6 14 0x1c3591799ddd4db1654a4a53eaaa2b294b229da5e852a4bb999454c5f6122b121d552eca56187daab592fe4abd13a6897a57492c9c97488ce28cb717e9d1b5922fd2f5d952dd) (br 136 (k 6 11 0x12715b5513749d5a389136d344305f6618ad939a2a2d0c12254986b93455b310b1d9d4757cbfa1a6e93842d945f89aa555662dd137326f2b68b93ecd1569ba9d) (k 7 15 0x30cb154aba9cd5461a3a689bb7911e295653c8a68e247996a9604bb4e4afab7275f8a5196b55889f2fccf47547312eac889398379ac893d145daf6b6a4f59adc9449489214795e88eae47d4953a4c555548a8cc555494565674389f5188d2449d5fae55a49c4696e42ae49d29562544b117eb95a8b9555491592fd4b938a5c9d86a2c9582162ad24e3c962b5295a228e9aa5249cd64d50f4b15e8fa8dbafb)))))
(br 136
(k 7 12 0x52c68d0ca5a87371d4438ea8ba949bcd44bd47c59766d95f21ca6af259a62ada58bc966a2d2ef652cdba1c94346869ba331d29e9bac636e622fcdba18bca0298a867f4be9650e46dd1175292222cc345d25649631ad4312556d2da30d)
(br 140
(br 146 (k 6 15 0x979712156244a4501324bb192b92dcaf26c70982688b95d8c16492f50cfb80a94649768085ccf52f2b6a9d657a9d1c23852268992dd) (k 5 8 0x23a2f5f62c5a261d0c5ed3455d435eb043062e458dd475a32f))
(br 128
(k 6 10 0x52d292d4a3246a1946b74e42b69e56ef256d2350c6b52da32f25e7d97ea5acaafc949f9f6a79462874f117790a5adac6a18d650e964db465f1d)
(br 142
(k 0 0 0x0)
(br 143
(k 2 3 0x51a4b43)
(br 145 (k 4 6 0x1434f4db5b8b53465f0d) (br 134 (br 146 (br 161 (k 3 5 0x979b7475953b) (br 125 (k 2 3 0x5fa96bd) (br 165 (k 3 6 0x16517a689c2c8a6347) (br 189 (k 5 9 0x34f5945cdb028dbdbcacb59bf8abdc47fd1b173b) (k 6 15 0xafd0dfd6db7d65454fd5d55d5f28fa313ad0acabc867d654628aa3d6517146abcecbb5897151e5f5b36c97a76c89b78b))))) (k 6 13 0x1519a96b5b10a9a96b6316b3b1392c4a336eb6c5a96b72ca518bf19ead9dd0ca2a6a26aad324915b44d20da25a97a345ba2ddc32f)) (k 6 13 0x1391925d97f66d6f65ef259b164bea62e2bccbcb12fcb8d66b64ed8b56df7251821935b97864d6ee256d767da733d24a3ee7331)))))))))
(br 153
(br 147
(k 8 14 0x125182a8cf48714f92d2c47a8ca7adf4326a5a95b60a8b2f27a3765e608c1629432a260cbe3a50e8a2bc979762c53da2a7458a5e91087809922763a2c52f5e9b64758ac192c651f1820db4eae480d453914ac13463a032d2d7b1ecdb60897b04bb48c955a23b4528eb1a3ac14e4a9628a5119406ba9d4e5bb1111951dbf69d1f11f2f3196fd9af666cc355d4f11ecf47e9625ebb9868bad84bab57158d471d4c9245b7130c92ecc54e67a5a9134bc97c45ba29a9ccf51950e3b17)
(br 130 (br 156 (k 4 6 0x1372b78526f55524fb2bf25) (br 90 (k 4 9 0x25ea2d1d7147492a5c92a1492aeca9) (k 7 15 0x11d384708a3ae25dc65352269dc9492c76ba9d0adb447bbc9f62f3472ee322bf3744d51466aaa48e1345493c8a3977195253b450b8aaa2fd76264392252913578ada891944e7661979554b1196dda29c2a9))) (br 146 (k 4 7 0x62d659136cc130ea3ab6bbaaf13162fb) (br 142 (k 6 10 0x45ca35548ba1c51a23372636736d2f28ebb870aa32f27d8fb38b3af78f384cf9bc4c9896743946fb) (br 110 (k 5 8 0x28b19444515358cb6c59d3755d5e2c74d2ab354463e51d774dd9f130e12733544626a4a332f) (br 94 (k 2 3 0x13944d2f) (k 6 15 0x44c28b5d23457a74a9418b23a86da74b52babeaa53e1c257a76725153b4c4e15d8a3c4d5922745236aac52265153b1f6af4c4e162d3463d475dd67899f6ad)))))))
(br 156
(br 141
(br 130
(br 112 (k 5 7 0x4dd670852d5436130a2d6c2c50f6489bb490b1ce98b25) (br 98 (k 5 8 0x12f59d495543e96aa3aee574b533e6eb3c4c4e84cd84c2206a25096b1d) (k 6 15 0x136bd2b64da944893aad1423894b89041abd2fa2a2652a3a435255e95ab714145e1aa4a6eaa8a54753b6ed453504cc4d3b6eaa4b121a9b951a4a4ab5)))
(br 136 (k 7 14 0x275a25895242aa30d26aad1753a8c345d4a344c39a9171a24c9ec8b8e46542842a94c92488ea95352aa85309353683f8e2a54892744d3add1a242b0445cd193a6221e3a21cd1898852a536345413ed5ec5) (br 134 (k 8 15 0x28a24e75515229d54492a8ebe84ea6ed65baa2bd10a989225085b9644b0e27527438a45baa513aa8885275515eaa43aab4244d62bcf22a57e56d4747c3c8832f1529396f130f65b996db26a54afdbab50b545e4ea8952b5ac44c9511ec992455a2b54a52c67cbd135a9865356e30ca558b445a8912a4b52b76a2c261344b72845196e914e9352a4ad294a31c4b758838a94938fe9d14a5e93a3a95aa911e56ad497adf4223a9dd7ccf2ff2e57cada77272dd35c68a51f513474c32973b14b49a38529873b60452d64b716ea5c4c44d6aa6a6b278fb2433cf24bcd62f49f33e2649541226a92745d4d49336d0e2f45ea145eab45eadd5e1514c4f68e8bd4ed5a5b93221cea4e9e44caa54ac5) (br 139 (k 6 15 0x7da86bf5d52f565292c268ada98b1aa893b50d27262e15faea3854697c754d14a94d544ed63a1945475319b93797a52dd051963754deca5cd435ad37acb2325) (br 125 (k 6 10 0x56ada5a879294a3688c12d69298c74489824e9622c4bf5ac94a38bf2c64e14a57d2caca1c60afe3ac52be8f89ba8f1d4c6963363dc9d3147546dd) (br 146 (k 5 8 0x56555575490fea4d2c9a9bb47dc25b95b275a35754962d1cc9ab727) (br 142 (k 5 9 0x19d0cfb6a92c56bcbeabab4b0f6728ed0b1a94aa2ad96bb4cbc3455d62a8e7084fd1d6f37) (br 154 (k 5 13 0x6556a5b54daea82c558549182d121462a74a5282a49a25b4655056aad1162b56a619a247e82dd) (k 7 15 0x2b337167c1b42c6cbd270d1c2acf470baa856747c708fac5a389bac6b55d4c5a0a529d8c2a1459d22349c2989514c55e384914c5326dad4aeb169a5a5412635db2862d1d6718b2f49e8a1176b15197a535d30cb6af6c3aee8fd06aadd)))))))))
(br 136
(k 5 9 0x43434b751d21a4bdba62a6c2fca34bd356e96262aec215356ea1a589825058adb)
(br 137
(br 109 (k 5 12 0x2baa7a82dd263454d50d2c421a99174852ddbaa2a6ab518b2512f56b2462a4ac1) (br 173 (k 6 15 0x5eca318947aae51ade97a2d632c769062a2e5e22ccfbb897a2ea64b2e65cd89ae98626aaca2e4ba52c6e19479b1739aa9a9ea1b912ea5b2ba619a323) (k 6 10 0x28d7f15741946bfa2ca7dd5632c65b03fab65e4bd4754d1e2654d5c4bd5ba4a495479b16e51937bd97f28d166b)))
(br 128
(k 5 10 0x1255145ecf4c88c32dccab494a5a8a34bcbf6e95b495435ec3523)
(br 143
(k 4 7 0xbdd0cbb36c2c6a8dcee2348ff3b)
(br 142
(k 5 12 0xb18a2b892224aa7aa35bafc353b50c8693d28cbf2ee866ddf4518c53461afb4dd23)
(br 145
(k 1 1 0x13d)
(br 134 (br 157 (k 5 11 0x8f17c7f2bcbf4fda515960ede5789928d7e67867d6d51cfa7e45d5997dccbfade94aa228eb75f) (br 161 (k 5 11 0x1597dafb9973ca3dd42f68f631f7514fca8a7b1716b29) (br 177 (k 5 7 0x2b436d5b5715a7b169ad94c2b73653d5dad9b72f17a68a6aa3) (br 173 (br 180 (k 3 3 0x14556497a7b3f) (br 125 (k 4 6 0x315752746296aaf5453f) (k 6 15 0x5655f29eae94faf8be5496a3492261dd46896aa7a4aaea74d2848a2cdb5096aaf544496bf3f0baa6b736fda2caabb91))) (k 5 9 0xc32bd3f0d2b8a8b731466decc546be66551a3a7e3fe8c9e93a57aeaa8e6ca8e4c2eee783))))) (k 6 9 0x4c456a5edd534a98b4a82bf9d9625cd5333eb25cc5d6b33bb7c9466d3653d514fdbb5d8c5375f73d)))))))))
(br 159
(br 141
(br 96
(k 3 6 0x322a59b72547535)
(br 90
(k 6 12 0x474dd4a4a2cbcb14944e99223aa39927927787a58dd32e5e588c55fc3449cc317499a597e58bec5c95e2e54949676495c28ea6e4368b05)
(br 84 (k 6 13 0x5dd158aa6992b8c65554c42b7455456b504fb30e8e4ecaf3854130efeaac34869f661cd44645466f554368a61947555199d9c305) (br 78 (br 168 (k 5 11 0x1770d534dd415352b459e8a97d1cc95c430cad3461b1d) (br 180 (k 4 7 0x495055653b13e9292564a8eb8d151d) (br 186 (k 5 12 0x26b273853b1f7475c4385416046ea45c56a576495923ee8eb8d151d) (k 8 15 0x4951d28eb8a3b271b682a5c8b9f692a865faec82a4a9123ab889d9c2acd1cc95c51d3088ec15252b52228a70dfcc3d1d71474f35d1475c51d495762e292d14e14ed1daeec45668ebfae28e93b3876249d3b5651d30864ae28eab659d5b3ed25a39843ed59a393e64ae28ea4a79a2e94abb065e8fb4952e4764e3ed255d87daed25d891d4152561d225c46194a79474e12768e9c3b120a9aa4a8e97a6120a9295a91aee348ca6a929058e88cab6a1aecc9475711238cd1c6dc968b81)))) (br 162 (br 60 (k 4 8 0x6ec9c64aec97125a3ae29b93e8e99285) (k 7 15 0x10d494a53745ea0a5c9babb25c8ea1a434bd2aac55888ccdd354a60a6da5e851752c5594152f36c82a5c82a5e6de4d0a1f7475c51d3164e3116282a5e6d892d1c9f474c9188b12f47bb485eaf2649a30d1a270c14a5494dd488f429b0d5ea3a929ba23aaac1559314b14bcdb429542b70d1f4b9555315ea4a2a2a332dba5d4b159c62a3b5926e9aa53054bcdb4298486a0a176a332dba2c567414db4bd0a6d)) (k 3 4 0xaac351d23b05))))))
(k 7 14 0x15b48d4b4f453e969ba8b432972512f9e93d8ea8aa68b797e58ad49ea5f45929254a4c52771d608fb12fa299e5fc94a1a771d51c5c0a3a19825fa752f8e860c75455854a147434bdba23ac1629431135b3ec5fa7a6dd1462b064b1947c7d9a22a49117eb55682c56a619a2a7d0d6e10a62d75350af5b95ab55165e404979625fad452cbf5ada497d164b0d))
(br 162
(br 141
(br 96
(k 6 13 0x48df692a271d504a49a311193194a5350faaa91792a8294a6ab51f644cfb41854abcb924a889d459aa84f0ea1c907831ee3ac524a2c4c94a632bd)
(br 90
(br 130 (k 5 11 0x19d2a4915cadb372f49badad13ed49292ada6b0d) (k 7 15 0x649b65fe842fd1e3396e4ca7464ac44bd36c5035b09323750a92e34a4996979b65f9bb792835110a51d62acacf5b09962ada4dd2f5ba6a5853132b514295765ca0a3ac528335135506ff6da59314d4c95494755d2e3264f130a923ccb5f9624352997c5c214790cc4114c9b99caf95eb7266961e491544ba4a6ce23d7efb))
(br 84
(k 7 13 0x65504a130c23cbf52a2646b2448865c4c28aab0da08914c8a37d9298bb741873b49d314be1a94af44a551275378ca1a20c912edba554c345d193ec712dabc99d7daaabaa9b4126eaaa5f715c96226b0d284b970c144f976a3aaa26d2729532264a60c258c65313e9318b9592654b2fdf6c5)
(br 72
(k 7 14 0x34422226d25255c9c31d1a10e226a74b12272992942bd0854954a4e897d2d810af7d98689c9c854957a232e1588a11f4712f4a5649a30d13b48d2f86a6e8b9237da823258d545559889d30ea0d1d632ee3209abf52d1392b74a4a323854d264712328552e6e4de823855197955524b13465305)
(br 60
(br 66 (k 5 11 0x62abcb12f42f55e24d1e97a0c7517a62a4b1d2ec1f57a589429f0af418ea4149b4948d4fb44c9) (k 5 15 0x5d94a3a93e5899268c34bd314388ba62cd4628fa64942709a31d1bb051a3110bd308e2589a325))
(br 54
(k 6 11 0xd11c268b1438932dd2f45ec145c9a25ec7468c942e4a1325ba1626da0c3ed1c5893670a7cbb628d11f4b9325354754a4951d5e89ba7694b44dd2f60a85)
(br 48
(br 66 (br 100 (k 4 7 0x14b254d49d99e92a4697b7492ae2bd) (k 7 15 0x15e3eb141f58a4eac5052942c4fa8691a2c4af4e8868f69f52a4a27d5562b441f689ae232c75294c542aaa3223b7b32ce18294ab91b69792f28c61abd0620eaa2e48d264a509ea18e92f5db74629054a5315c8e2589c2bd)) (k 6 15 0xbd324418ea8e8a526cc32f51119c5d1ed925dc3492ace9b8ce0f725374b72f5924dec62f63b7b25f231355451d5c97a2e58a68a7c56e1aa4a862ee32e1))
(br 42
(k 7 14 0x27c5ec74c925c41525a392f5da3a17511648418eb4717b1d324638115b5dac664a3a5b5234655b59cfb4dd13a38c52e47d466cb691629392f5dd4436d8a1c8c92f4eab2a525891d32488d1d8d172648e4889d486a636520a64ac498ca7023143393a2c8eb470eb5517a9f474c922eb5a4bc9188c5274b171427a0b2959482a3a86e0c7b2f6d2193173456b3eea285)
(br 30
(br 66 (br 180 (k 5 12 0x1112c4628a24a4c568a2230dc2649624f26a3863bc523a82a1b832f47b) (br 24 (k 5 10 0x2849792e4be8e8316441d544e94a6297a7520aa697a9f474c9) (k 5 15 0x49d13588fa5d972c5474dd295051947b14abd1423497a5ca62888bd41562314756899381))) (k 5 9 0x12548c8e9934b0b14796e3d9054753288a4b811a22ed596297a6ea3a82a4b69))
(br 24 (k 7 15 0x9f17b1d32492a469723ab88ea3752564c9cc6821635714185ea0eaa2c4c5534bd3a8bd4fa3a6483ed8a8297a6ed1d7121a6ed551d327022aa4ba0c7517a9f474c90bda3aaa8e99381e48b1d6c61d1d2921a6ee648ef14284e18ea1a62e0c7b2f6d2192d12636b3eea285) (br 180 (k 6 13 0x19268c342cb14a397664b745093270a231d25f054944952789a0a979626491d18a4cc35053773241468b778a4750543706444f62c57a85) (br 168 (k 5 10 0x123097b1ae24656b3ee8e414a52f53e64a3a8523a64c9c4c6be5fa5ebb) (br 66 (k 6 15 0x43537465314951d2e452acadd4a45cb14d10b96294a1f60ab132458af4375426294a3497a5557298a2251cbb588756899381) (k 5 8 0x495111749924a888c35b8f64f23a64c9c5ba5c4f9425fa5ebb))))))))))))))
(br 136 (k 5 8 0x147297012962757252da291c753505b8f69d235930d0b92a5764963ac5) (br 96 (k 6 10 0x2869dc74c919250d4d13a70c963a4949ec757a2871d62c6420d9b56cdb2468e4953564c4c50d2f8ea6a89850d25a597e97c753544d6b01) (br 146 (k 7 15 0x2d49d1013c96a264911c4b1345014e96911e5190b4b1b6fb4589da97475a51d4055f0d15b4ecfb57d0a2cd8f3256a26c54d6f9797ebb56c5aab73b57d413ed3a56cfb45c5c6498a4597acc95e48880afcb113b50ef7592033d4ec6462ca699f4b29f5b36e8e1628f1c4a32dd9313) (k 6 12 0xbd17eaec3467c5c2b6912ecc9868db918c989a028e823a8facc352317fb7c6686b716d23d49262b6a92a394f80d2c68abb432bf3b8694322d3b5062e26a9b36e272f)))))
(br 165
(br 141
(br 96
(k 6 10 0x16f4756cc08e19dc944dccf57e8630d375254392bed4123b290adccadaa0a3a64cd4554c53463b11)
(br 90
(br 168 (k 5 10 0x1413fc34a0cd50524e5fa8e9babe8f94c9a98dafa829bd6c94a0a9bdc52f) (br 180 (k 5 11 0x435052525f91d899b64d60a869fc94a8270a264951d4a60a5f9629bd6d7111d86a6f2f) (br 198 (k 5 9 0x8ea6a4770eadc4cb698aafa6b0d26afb24a8ea6aadae24d52582a5e49d4157d6d3161b5d) (br 204 (k 5 9 0x4dc6ea829ba628e95b4de6b132c298ae247d7f4bebb0d25247e62fb) (br 210 (k 6 11 0x49565535294753526b054bcb6a628ec3498a86a08a63c95217aa098486992a93f8b3a6f8f2fc9aa837fad905b8a5f5d) (k 8 15 0x26b7f3251d554b3a6e8fd8caf96e70adac4a878714758f1e5f935506ff5b21a82dc486a6e70b129acbc8f91d899f6829055498f58c9d324f224a8ec4d052630dc389adfcbf26b5fad929416e22be9ac365f7520a15714d2756e2725262a0c350548898ab2afd6c694bd71262619c2bb2e21920aa93cf543154349d6d868989fd875c5f656d87899274c51d25e8fa6cc324a86a528ea6b132928fa4a94a6afb252a0ae305baf2455d415b48e98775131afadaa1a44a986891414a92c4bf7d96d624532aa8e9fe27bd26a8eae24d57182a5e23a98a449aabcc3868bb66cc94744762686d6d714bebbb1))))))
(br 84 (k 5 8 0x10d3ed41445291f661cd49aa530513b4dd2982a6a7d98751) (br 78 (k 6 15 0x42aa30d1378ebec9da869ba5f4d504b298b11292a0b749bc1497aa33549486a9a4be3a82a6a92e3486a92a0a226e93782a6a56e4b8124660d1f3fab6b8935a8a5f7512f86a6a3ee3a82a4b69) (k 4 5 0x52c4452acaaac3497a6f05)))))
(br 96 (k 6 13 0x18b0bd9eda44797a518a359d8492a9e50cbc5969e9294f7dd0c2ea17f79ae98a56d1cc992a0224b4758cc94066b130c992c7c23a64a024bebaa3ab48d92aea2ccb6c766a133254d54a475515d58b11) (br 90 (k 6 15 0x12f11d324914eeeaa6932428c95b95b0d2d2405472eb5b5a61b2504295b0d9790da1c8c5356e92c7c9a9473264b13) (k 6 15 0x295114bc5253d545358692f56e4a1a5495053d4963e25eb88b749451b44c93861a5ea6f5d8e9f64952f80911496269d080ab4a34be1a89a22a9))))
(br 168
(br 141 (br 96 (k 3 4 0x2267dc7519) (br 72 (k 6 9 0x3ed115046894a57485b2c648b9317da271d276a0a62374d15a9435253b4c6ea2a4ad2c4e1b2aab0d2324665e9ba5305) (k 7 15 0xe162c3486a949da5f1d14189a1a7dcd4568e25e96270c140cb492f63a649053750d5d935474c9939135c4db2c52eb50c55d4a58ea828ca226e8fb9a8e1828c923a64c9c619c264aed6a7921a82a6a4363a23a1966b1345c6d9630d4156a85020c436319d9b17ecdaed471325aab55586856c4cb530ce1828b53edbab8992a9))) (k 7 13 0x8ba830147c60a4719232c512f8c894a14c52d4fba6a3edd28650d95315758ca9a2337565430632c59796a2b65b947434f4b7a8650d7650d4f08b2ed6b49adac72f80c745056189a3a7daaf3517a1f7575b8db14a5eab48b9f6a3a1c34214a5315356e9438ea1b11))
(br 96
(br 141 (br 154 (k 5 10 0x12956a4a2d525a3892ab555c08a0a8e70b1506649478ec4c3858b19) (k 7 15 0xae9c2a690b2f4ec3855b596ba93cdcfb24e91a7694d0c8f9274eca52bce1588acc5d0e0c35925d46cc8a3a828ba332767c615f9b62774756d495049dc7ca3c9e260c52dd19a3a82adc4f1a282a6a768fd651936c93c4ed325)) (br 154 (k 4 10 0xa3b36b1906648d713474adc053b) (br 158 (k 6 12 0x9d9f6ba9922b626a3a3f251f689c042957ab1992bac64929255d63256a2ec52ea978d2d6d439283d9f75b4ed438b8adc954d5d6322b72560d8b1d) (k 7 15 0xe268a44aeaeac94048ba5e88a021b7434ee4a3a925294fa4693b36d0b1d286979434ed498ba468fa2652622a0a52ad25e4bcb18ba52a0a3e89ad48092f8ea52a0a468f8b4963258c8569928b89af44e9175695934517494db0db4ee332f5a5118eb1464b02506268fa3a4948eb16229486663ac58caeb4d))))
(br 90
(br 141
(br 180
(k 6 11 0xa0a9ab2aaa57493db5419a885694978ea4b1324a97a3b1728294a6a569414eda2ada922ed714764a7dc149aa4a50cd1565254d64e415864d63b0d)
(br 198
(br 174 (br 60 (k 4 10 0x495294c53b4dd355048e992611c264aec85) (k 6 15 0x94a6a82a1b5721a82a3b831b6829c2689ed412f4b88fe4fa3a569923155f4d4e11e89a9c3572f50a2c577991922927da1a9ad1d7127cbb326ae414f641535a097a6121a6ea4a829c291)) (k 5 9 0x4955b829f62461abb1253ed0d829b689b26972b2a0a6294a6aa6a3b27))
(br 204
(br 189 (k 3 5 0xb0cd4a6ced4121aa9) (br 171 (k 3 5 0x12543486a6a94a635d) (k 7 15 0x475294c4af20a588bfd1d6789a5c86a62a92822c5413869a17992bb13589a2e28f354ed2f82a82384fb94a1a989658e9935d12fa6a6e4de8226a92a531347559a3a879329a97a624c686a0e1c949474be6aa094114d89cd494a8305436bb63)))
(br 210
(k 7 15 0xad162c947449d57899b658a5c828b17da1abb26294a14869571ec652f50a4751336cb14b91d939845d886aecc24a53150d0a7920a86aa4409624c5c2a0889a0aa0a6b4743492a5298a6a86a7c70aec3d8ca5ec74c9308709623d0e18eae2589922b1c2bb1626dae29721a4a5354c50d4f8ea38576284bd8e992610bd8e89923d3e6495a19d88c90e12f63a6498470aec9aa62a1a76853c905435535d)
(br 216 (k 6 13 0x11336c9345d432c44960a30e1abb24a94a6a4c61a8ec9c86aa492a3a56c9dc8d912637d5061a24a86afd2f2c5298b8bf2c5f61c3471d49158cbb4ed1d1768e9fc8e9772f28286dc60b5d) (br 222 (k 7 11 0x13550c4ed57899b658a5c6495a8ec9c4960a86aeca09415e47a314e12991f4a65eb89351c2b8d1cb8a1a9f1c2bb17b1d324c35d12521b0524a94a6285ae91336cb14b8dd4950538576911139aa9a4c541868c54360aa9) (br 228 (k 7 14 0x131495434d42831f56d25828c386aec47d254360a6da269728298a9a94a6a8ec9c86aa41ba51326624090568962415c25e49aa834726a86a7c70aec3d8ca5ec74c93090d51c509a31d28298a6a86a7cc92b43225298a4f133ed41434989c292b74a0a1b0548931505294d51d13e2663a649846e85e3853a22992bb26294a76853c889cd50d415535d) (br 234 (k 6 9 0x7dc75414a489c9498a830d12e5d9c305252283139aa1a82aa44a68ea1a761c36306470a7445325764155279) (br 174 (br 84 (k 3 5 0x9ac4d174345ca1b05) (br 60 (k 5 7 0x4346481c2f63a3853e649847085e2293a64aec9aa62a1a7685) (k 7 15 0x93c4d413ed0d17198a4add1a286c14315b65897e2c31d5053126325435274d6268b9f64dd2f5052928335829844a5314353e496aa1b67b194bd8e9921c325143051a30d375221928e4d50d4f8e15d87b0e4652f63a648e12f50d37486c152249))) (k 6 14 0x4c5434d4829f68690d1888b26c92bb04fa742f114c95d9e42460a6da2644d23c9a5c82a1aa915f525174ee4ab29baa0a6243541a6a529aa3b27))))))))))
(br 139 (k 5 12 0x21a98a832f534a1c7497a26192b2a028ea3c479745f9ec89a14adba98f324b32829d22f5725) (k 6 15 0x9285249155cf26d96375ad858a5e8f1ec992b54d9d89b1a4735ccc3274a6a5369a1ac70d098a929ac365e13b0da1c8c9da9a45ac71f06dcbc3255d97d25318690da68b79a9473264b13)))
(br 174
(br 72 (br 78 (k 6 15 0xad44448d2f5061a889d4bd47486a225ea3aa5276898a3a9e88a93754ecb14dc9dd659110dad90d9dcbc4668f1393c945666e8ea4a9d94a588a15e9c305) (k 5 8 0x46ecaaab7446caf6e9c2a52b4bd2ca588c34ee5305)) (br 66 (k 7 14 0x4bcc518b0d4d54d2bd11202868813451f435134064a1c30d2f525a682ee86a7a4a9da1b2f25e91d64db8ea6a4753588a74a6a2282a468ea4a4943297b1d9b9471955955e6a4d525a192f9d91914d70c35054441f58a529c264cd5531b) (br 60 (k 7 12 0x1065d91e56b15354443a98a5690d4f4dd44d414665e9a8b134501928dd434a5474b1346229d2828ca2294a6a82882d64929f45d97a4f99288962a50c540942b8a226897b1d141869ba9a9438eb853b1b) (br 141 (br 84 (k 6 13 0xe105298addb1ae2aacc4314e186d34265baaac64a6acb294442aadd8995a889f661cd418a5d6254d1629989843ac7415353543676619c305) (br 48 (k 6 12 0x29692a0c354d09986b148989f9ba77051f64656182cd5110f6329434ef071d23abd13bb0ae2589a325) (k 8 15 0x11d294c91868e94a49572708f45c8ac82a6a92aec5896e4795a9717a604dd2b4c9408a0a77054d51d435c244ca36893558889a5edd535351a264c76224926a5e8b18298a92965375414651123b35142589330516325c08649aa4a294b9132e11e8b91593b48d2e204869ba9aa3ae1344b14448e992568ac8e9c2bb27691a5c921c2a34444f992b71027b2b46ea1a2c48182a4a3d11e888f6568ac9da46970cec48ca224766a92962384812c60b69))) (k 6 13 0xa53753511ec52bc2b52f2dcc516e8ea961a8985e8818ea94c58c93d20489e85915c48c97ab1226d19289ba7b258089296e80c4cfb9a8a1a27250bb265ba589a264a950d091925731d25e8ecd6229d)))))
(k 5 12 0x13d1bb295054d315354445055b56555535193ee0a88a1a30e6b1b))))))))))))
(br 141
(br 90
(br 96
(br 154 (br 137 (br 100 (k 2 2 0x1f4ad) (k 7 15 0x5ca938d28caea832512131469284fa5c8daa691b5508daad8c5093ab6ac2a49a292ce41fdb72350aa5a722727f22e4e0fa4693b694e4ea345611794ce9b694e44ad445f91e67a74b32b0bf9d9c24e559c68addb5994ad8a5b495315254e8d1316a31d0fe6d97e6191622d1e51893a536d2732b5055e33ccb28cdb4b94ead)) (k 5 7 0x9cced551c2619b6ad1a29cd14254db486da53c74c9)) (br 150 (k 6 10 0x38492a92c5c9c51848a3a952b4b96196311aaf30d4367890a7256c94b6ae54970bec8e94a57a8a2bd1aa196f07) (br 142 (br 139 (k 5 9 0x1514ad64a732c3e972495c2a314e65a572f1c262a72494c593afc2e6a27098b21) (br 131 (k 5 9 0xc54a4679864795f830d13e8db5c92a25d5b6d2bea196e70a442152a50af4a7) (k 7 15 0x22e96af23c972dcc329ca58af9394ba2a542555e6194f6709ba2d2b578af5b94f2f0b970992a32c25098b210951f4b92b5257092b67afc0973fa74578fe40ca6be2e4d1a887d345252fd6e2cead1f4b9495c22f695b3ccb36c57adc2ca9695afd8b13))) (k 7 15 0x4ac95c845cd543ace41f6724e9642b52133e5795a90ce5c2618a32fd3f4868a244ad4acc915e61993694e64e57c62a4e70a43470d149cb738521a3a44a5b26939472ae5868ea0c9e8a90cac629c293ab493ce44e64e5396ec9898af57cc32dc5cb149c9132555ae18386592e5398ab11865cb1a70a54a324ebf4862f25))))
(br 112 (k 6 13 0x122458854da4a3b943051e4b112e4e93e4c95a24a9708b2e90299136b70bead829258bb14bd1325095abf0c32f4ad7d97e58946dd) (br 97 (k 7 14 0x56896178a64dd9c471dc0d52a829b77f10a3d90726cce1ecee1dc671cc975b886d9c568ce9b1dcfe12a829b67f17cfc5b917122a8c14db3fd7c50ca91630d414fb9f8b112562aa258c14fbaf97c3d8892e4992b49b3f88e1f6989fcbe1ec3d937073b9312c652a62dd3256f1f0f656a0a6f) (br 98 (k 6 14 0x545212854125e90cc44c92aa0c9c2346da4640a644ca84a93f87f2382ea3a31a648d4d8992a49d26cbe2651f17d2e234ee255051233f8ea40a649089d4760a8b9ed3eb9) (k 7 15 0x12126e0a8d2942de4a9a8b72461a4a89ba2848a550d8e85b90a9b9394a1278ba8ccb1ec4aa43075cb243793e43465286620de97b2e3a3254a93af4bf03f8debd4d90219683a6cb749d6217a3ae3d792754a274b15f972dd0f652a6a339465ba0e64a0a23a7f2344695b3523ea915f5bd7f3fa7e2fa3f0749d72db)))))
(br 96
(br 94
(br 142 (k 6 11 0x9396f45594a51513f91a5bd54aa94a5b87099efb45d134a8a528a5bd8545ed296a54e34925a386cad0aa294ab4c283e986a112a3ecb68a4b54a4a551aab44276b23ee9657cb73862725) (k 7 15 0x91274a929586242acb0c595785db0e761f5c293c642ca4ad1d51555454ee336d18630c5957a4e70d247da92aaab49d9514a49d93856a4e9552d86d12325d996a596e5785752b2ed6290c658623d3f2b51f1fca3906568fe9ca8c3fa3ebb12ac32dc4792a56abdc25944d1d49d21c951765799e8bac464d2e4e14e5794a649d447a3e5ba7449d1eaaa3e57ac47096e1dca62725))
(br 98
(br 142 (br 153 (k 4 8 0x226af1b6459767b0b592f134855e67a7f2b) (k 7 15 0x5794a50e95bd2149d66445e924ad3bb0a223eea38d14a5795a2bd43391814a90e2bccf2de266ddec5b56155537526ba2275d4c8afc4e4a2dc8b24c971291fd265b94aaf33c5786ebf7d8ad61c92c4c8b2651115e6797efb2dda43ed7e494fb6bc391f72b3455e1f6a55d87dabd7233d32234a52656e2eccf2dd3a227830e52b1ed43450bb1ed2b4ca2245897cad3950d074ddf62862f21)) (br 162 (k 8 15 0x1a27d916af36cbf32c4971a259963024fd0a4be3425e9a218c92f4a4cf15e837da2f2b1165784ad41579971944cfb41d1c162b090aaf25cdb162b0afccb41d541b4659f54d275073912e5b95f578bf1278ca8250abd634e69a1742955e5f9967d16e509b6ba16e45a94972e53a5915536ccb33d3931a99a7e92d1c9ca423e936ba2bc8f2fcdb32cda1f4575167da6692ae6af264a12e51a15e43a4e5c9966da6b2b15e5cd1d39a69d424a8ca748d5286d2349d4fd2f5c89d708871f6aea6692a355ebb) (br 166 (k 6 12 0x1132eccf5742bd2b89ccc57b448ca42097133852795857932588da4ecacb225c93abd3b264b93a9475685796e56c4cb9aa97725) (br 170 (k 6 12 0x1174642427d296ba5f4ad574a59995d4cd21a08af2fa679969525c9911aa52dc65a72ad92c4c44d595b64ab9) (br 174 (k 6 12 0x8997268db489a87792ed6118da39771922655d33484529b459274ada38af36ccfbf93b49d7644d273867325) (k 7 15 0x83899769dcd41171349ce1959063848b49d766892b2ed3992a7412f13999a2177333453b8528229313998a5274db688899f6dee056992ab4506262b48d28e9cc4e4a256bfa8e9cc964f7d06d13a7f4e57b486826349d6892b634bdd1cbb0521e8da4ece52192db470a76938af1776d1c2ad2764b65))))))
(br 142 (br 82 (k 6 9 0x4b4649b67f172688e3511328ba232729651a268890e2a3139dcd4c6933346a24ea342671aa8aca4e9b6b7) (k 8 15 0x5941f50a2a8eab2a8489cd44d5736d30a24e3f91a352dd423889ab6a6b4926a2a8ead120e41cd147a2ea19f7252c2385272b2fb50e4aa8913227254292957d6510b5150eaa29d132931133e36af7b507583a23a12f624955b4e5c2ab5d5aed2bdd1c21627335945562668a0ea4d466aad0da5577a555614296d9696d584d10b32d0db554d4aaa16a20da42aab514b49a1a2ead4468a926d2aac29a2a4cb4a89376a36c6d2152d94894cb4ea4d5270bb61a2643d24a4db461a92b0922ad073174fe9aa4eb92fa1fd42d11139aa4e7da87250ba91adc28ca2be87ae14e93295)) (br 86 (k 8 15 0x49d3b27670a94c2a142c58630dc283a2f65127386f2c5851d7539a1848d5970abcc308f5197e5798664c9df6296acaba9cb860e32caeb85274e470af66dc7e272522e7d80e65b79634b1aca275524a0af4b5c261861ac4afacc943864a64ac7417d8a5c94db9488d49ce189a734d1512a6b23453793c446195e5c82c6f34b4e5597087d575395551f1c3292523919e5fa3eb1266acaf6d3a3e9ca76264ecc396a5e8894335) (k 7 12 0x4e5651343d20cc90c0d944d634b11d4db6d139324fa5c9a35d0e110eb29c3592f63bcee321474af1e9bb85f649ce18bcb4459f68b8c9192951c47d588c91f491c68e145c9a2ecc930a3421d17ac8c31f4b72fd629d)))))
(br 98
(br 144 (br 142 (k 5 9 0x27f075b4a3a2e9f97f4325e9fcac8bcc4959e495a5e9d) (k 7 15 0x5349d2360a2764a1327da7c4f17d8f1328bcfd2fa2919265179dae492a2f3107150525a2a225ba629dabc47caf4eeda2771f4fd725343d2f49daca622473fa2b0c5793e2dd3a13a4fa14717d89d4c88d534dd1b422cb78c9329d82a2ee1)) (br 84 (k 7 14 0xc33ec990aea1e4e5797261d5c86a0a1870d3764e5ca7620ac34ecdb690994a50e2fa7e4f97e578aca7f4d136579870d37450af4fe17e4fa64cb09899186529329536cbf248fb12aa59b6c336d145c9ba21cdb4be8a47d199da6333) (k 8 15 0x15e5ca544f95e870bd21d5e9f9e421caf86a56264af22e632f36c2be5e194dd3250e6d88138426caf4389938907b19921325ba94ad2bc56a6ca1cf9fc4bcbf529365797a429434520a6da5f333c8a522457986a126c43a5e6da14db391c2232811459123ae12486da0ac317afb2649aa3286a0b57a8905534dd232e14ec95c752599852aa30d37456c15194452536861a04110c47120ae14449d9c26d15eada5f339c85c8e2529c29f0b727d2a6dcfc6190eaf08726cb72be1a21cb72be572f2fe8a9d)))
(br 110
(br 84 (k 6 13 0x49c3095e5c9c293a624648a2bca74126270ccc658989eccb5fc5c325364c57257a9c98a8a939072dd92fb) (br 144 (k 6 13 0x10a83a6cb71e448a8ca71864d94648ac45897e951178e986c9146888f61ed222bce142ae44fd7f47e8630caf4c56e4ed1d4c66aa115e4be8a5f9179d9c29d) (br 78 (k 6 14 0x12708521c438be53ab4b719d5eb7927379450f2e149e7e16e389b59f4cc918fb0c4bcf65150a49d465bb2451a8abf) (br 150 (k 7 15 0x2949b2bd1d4c4e112b45162979c33328c17afb444db56a8a47e0e26ca7658a51869525cb93d8db51a443f89599946172751728917a648e152aaaa2d4456946b14895452902649125e92a136cb09e6da8c232bf5292e5c9ed226115e45936538bf448ad4889da8ab14a8db5c8a75e8a32dd926d117afb1e45cdbb795e28cdb37a3e47e5e85) (br 156 (br 66 (k 4 10 0x1b691112989c28892236ce243a9465a84c9) (k 7 15 0x52a4a82e3450dd55d1f73314258da470936a320a17a5899325ba8a326ce1aea44284af2feca58a53451626497a414a0dd464d752217eb14a68a4917a2c4bdb49422b42f1c4c999a8a5188ea95554950551522550a52f4a13f8b132666518e1294a3174509ec929c522610e2589123849b1c5225e89b24471509926d)) (k 6 10 0xb2aaa8294486e144c67e8fd0c53afc45c4a962bf658bf51836d7ea5254972e4a33d8db1863da5470922bd1b697ae48bb250b45))))))
(br 112 (k 7 13 0x514a910a90a73054b5354951d29210b4522e8fa832d2a61a0be37a3e874e64aa52328e94225a54c5d2586af445e5a4352254ab42e56d4660a928a186848c352545c2449b22e5a2c8b954a730513a42922b1568ad5eb0c4b61a8ea0a2a55abf) (br 94 (k 7 12 0x232a2a432525a29c9b92cc42564b2726292a1b1d07b3b8ae48cce1e4b1b1f050f291a1d213f8a71fc9e2622ca1a8512a53c1c93ab55e14a851ec8292a909fc86a4a878f8a721a82ab47b37b0c4b682ae921929438b88b9164c94f0d4152552917464ad47c4fd2f8ba830d14b2598883a452d4863acb) (br 100 (k 7 10 0x8ba868ccb496ce483a823d9229d125286724952296895ae43d96f494953b1d1311b4c396845a94c354850cb1a2a44792ca26941bc962a94a8529227b14a24e5947c954da8cb74e94524e4da6a54a96730d) (k 6 15 0xdb47423ec396a6a4b4db92ab4216424e88ca9d631855213a994cd41a2a3a28a54a5a8ea142f8de17c6f3da74a511d9f92d8fc1c9f8fe67264ad61c142b60a88afc56a425489791d90a5a852a60acb))))))))
(br 94
(br 142 (k 6 11 0x49d43143a8a52105613a942214fb5513f52cbb4e48528a4296e712860e3262f3d08d25a469c6a228cbba18b55b84a942e2afeb5694a1dd5654be4f01) (br 150 (k 5 8 0x12545c152d730e0f3d14730e4a2bca33e8bb4cca33285db0caf4ac64246daa78d79d95e2a58701) (br 162 (k 6 10 0x49c70ced430e1939772b13ac1beccb1473264e5bc4c5e5c20d75b6a73f2ee325bc1c61c5c286c33860e28d27898d73851330e2f3d) (br 146 (br 112 (k 5 10 0x2acda1e9655554d1d50aaec64a58af1d50aaea73070a7a9cb72ae66938b551c4d17) (br 161 (k 4 11 0x19e2b29dc05472ed866b9f72745d1f) (br 91 (k 4 6 0x3fd131014c9224e92ad7) (k 6 15 0x2bc17d1f4b5acb0c8d33e022d4652368e64a3e51cc9898c37fc9ca0aba29a855749dac84a94646d648210a658ee410de429c45890a65a55222bc9fb0cc928cfb19)))) (k 6 10 0x4645798650c65aa8ea2158d4a98f5ac5796665c8cb72ae5450cea324af5550a3e9a4809194a92340507b2db40ca7daaaea35d2752d2ae1)))))
(br 98
(br 142 (br 139 (k 3 4 0xc7ccca1a7b271f6bb) (br 137 (k 4 6 0x256659ae8b116ae96aaf14dc2aab33) (k 7 15 0x7da574b58c95a8ebb257332da95c9c9982e6969fa4e65ad4a5a8afb2ab3395825ccba5cad354bd6f257334fe9e49e6eff07221cd7278be3f91ecfafea39fe52d6318f9ba5eb1becab5782d55da58af36ccb91ac64bdb5162648b5d8991f48b2d4b1d567f07))) (br 158 (k 7 13 0x28651e7699c9c92bed2328ea2976b69255b5ae2ed722965799e5b99747116d74e5c3072dea784e90a659ae8b2869651d392832b938a59569da567d2da419ae8b579354ee67132726b8264ab15ae44eb857717091a2eb95da8e9c9253ed17a294b28292abd33898af2468bada20a8abb4cdaf11) (br 154 (k 7 13 0xde29aed27272a39aeb1939a592532d39999395364f1350c44e726b87d3846d1c294d1d3935eba19ed751d3a0636d51d1a4954522d7707070ccc899567fabcbbae8d72ed3aa6c644e4d7286bbb6a8b11) (br 166 (k 6 12 0x14b0fb959fe65a271945d110a0adea3c9cfb47c3eab25c91b33888ff51d434bd2b2ca95a8f278c9554ae262ed1335e2f25) (k 8 15 0x45d76959074509ce7451ca91a45cbcb1a92d04a0994b5464b0b1a8da29190ff35eb2ca9192d5724671b25b291931b13d6a7453d2f5d93749d43165959af258882764ad728abb8393931b4589db47d93935cbb839fe1415dae48332d378b8656aed74e6260993a9f4d720d392ec2e6ca9d2329ba964190745d768d92d747f9c28985dc1cb94451744e8a3fd2f45c8991a4655eb19075da9745ae907256ff44c9b9fe5e60e89d16db55)))))
(br 140 (k 0 0 0x0) (br 146 (k 7 15 0x13303ade49d3e8b6a9a7d208e1268588ea7d274cb2c8468dab12752a5349d5cc4cfb26a1554e6da7d0fb5d235c307030cfb273ed07ae864c9eda0fb27a196e0fb27268b92bd1a30c8d4e94396c04202c9939c317) (br 142 (br 90 (br 128 (br 101 (k 3 6 0x216a2a19fc45a3463) (br 100 (k 3 5 0x2dca322ec33fccf) (k 6 15 0xab93a567d9474341c3ecb393a6a0cf516c23794fa5c9c8bccd35a19295b95e173612beeab5a0ec3))) (k 6 12 0x49ea2b2e749493a951c122f9158489ae6a21543d234a1ae5b5128ea2e653552cad0a524e9f4949075ca4e89db42dd35b0aaaa1)) (k 6 8 0x96ad250a553520e95850ccd4b89d84a59465d943385518b87d2e62289cf4429272dd854a9435445091b27a289994e61a1cab4ee6b01)) (k 5 10 0x22683a8483ae49d9565c8284ea7d17455a758641c8d67c0480b2483a2e2bcc34d5432de032d))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, true), (124, true), (126, true), (96, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, true), (124, true), (126, true), (96, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, true), (124, true), (126, false), (132, false), (129, false), (108, false), (105, false), (138, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1.main
