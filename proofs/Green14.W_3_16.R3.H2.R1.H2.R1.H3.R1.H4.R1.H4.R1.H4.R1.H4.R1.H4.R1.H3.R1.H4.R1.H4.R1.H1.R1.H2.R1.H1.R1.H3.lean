import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H3` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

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
    (hsym : ∀ z : ℕ, 114 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 114 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 114 238 f := by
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
  have hn : ¬ Goal 114 238 f := by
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
    ClosedState 114 238 (0x20021000000000000000000000000000, 0x82507c8000000000000000000000000000) ∧
    ClosedState 114 238 (0x40020020000000000000000000000000000, 0x92507c9000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 138
(br 106
(br 127
(br 94 (k 7 14 0x2668b28d1134cc3232466e2518b988a629f0c54c47d5197228d3e910d33888f26d224ccd328e221452d98ab40ce60a9c9f2fe6619aa79f935465464cd37698a1a8c8734cc32fd5793c048f8a98b93f93898a24a9ace9b22c8f24422d363ca644687ac8a5a3cab4a34384d932b5922479468737889405191f443a7e9b122c54f880a22cd21d05066b5a8d4ebb) (br 109 (k 8 16 0x1579da169b8bf8ba5c3066e4dd1fb3aee40466972871dc56a029723eae296a1a175729f264dd432970b45ef6b785c96b354654b1925c96a60cdd0bb1a8c51a0e2c68091951ae4b5324c3538c130d1e13e9ccb49ccd46498660973311354c57266993013f9494c498a82ad314c14052f3f16f4fc3f5fc8f16aa32725b61c54a6a67538a30cea716a62a7e6e172a323cb52feae2450127c9aafcc107b28d3ec54b8bf27c5fa1ce733186669825f972304b52a4c3262a72fd9229ca3245414c55b27) (br 134 (k 7 15 0x5190248aa427d324b8995195a54aec5d946a715a5db341065094e809dc812a49f518404f649a9cbb66ad427ca928d7656b145493f49cbb668d6c324e1334f9934917c914c501ce94e5256d404a7b889996a56b4d174b4c542d27c38c924693a85318cafc2ed7e4c52d23296a66812668b518f2c1) (br 139 (k 8 15 0x18abf26aa191a628c550d3e16b23cce21d8c5c96b2d54817f35b19ed164e54d50501066b5d0d1f2d757bd95f55edea309fbab3227aa931535969822a55f3170e2bf495154d22335292afa6b414044f90554ce6c6bb11628c54a6abb30cc59e8f2405414ec54ce52d82941525012ecc366cfc2e4c52a4ad25c9f5d5465d8b513ebb9e85c96b2d829432868fd8ccfe4d875fb4c6497655d7f50e0259d43292cd4f68236a624f5673355327) (k 7 15 0x18641c8f5d9a705176699e49b8eea30c548cc3968c59e8c3668539a65dd7d230514ed5a46849d7e7a4ca8c9e8da46c142764ca9d5a25d722b59228586cd9f88c98b2d4f56d3341dc9f51a0a28c4f22c7718c9366cfece282b0a6349ae92d4153d4fc4cd4ecda9aa428d5a2e4b5538b534e7261893a1d4b23ca728d7628cc32ed3f11152e7691a7e3bd9c25c51b8b064cd3fa68ef771765c9873729d3f35)))))
(br 131 (k 7 14 0x4ed0d45c14e499fe7e438e6938b5314c14bb6c8282e4c93167618b2945cfc7325db69f2168b9b65051e4ec8f42c334a529cff3f4cd1b64836d3d415173fcfd33172974facc8b86f4352236d3e45d298da4ec322ed320a88a7e868a2a633d414a1b362ebb) (br 95 (k 8 17 0x42c518c54f95a5d9235050536d3b42d230909f4ecbd2569db6d4eab92eb917753e469d89785b3436cb32869f4ba36c311136cc946a8617b4338a1622c9f36c4ad02368ab5e93f4f27e69ddc3693ea29b76d26a3693e4d52b409b7632222f66a6dcc57234e7606f98a46206da8d131506c656e369fcd458d7651a7e8dd0d0b6685396a559667f27c7313e9761c5c98a020bb28d931748d0b4d4ee958919931742d3522e43aec3062e8ccad0212e50b347d17c7342425e2e9da1687599354a44895b0b48d7a0a6a1aac4b8e72b09153926598e6c90674896a30e874bab5b72711966a1226a5ea32cd30c9a22e5eb35093888da7cbd36d7292a4f1f) (br 83 (k 8 16 0x5dd8cd346c245b645d1f2706dc9cd38bdbcb7a7622e919566d9fe4f6705f1fe36b7895ade8db34dbb19a628266a7b174a4932ad3b48c51b6e4f5f0ab27696b6cfeb7a4649ca3176ba9828d8a336d05bf91b4b4c1cf96322d2d3071e7f1476f8b8bb28c96a2f2747d5c829a69f1b69d85eb34db9189a9fcbb18693a764f2e296a72a0a6bbb1274ee62a4a039f19a5be624c5869da4e4b93145b6c4ed9b75262669869ccf44d57749d3b668815ca8d058bcfc6d94a286548ff635dc8da1d9a27eb7b34db9888736c972ed869d86dc8d3b1fe4f37) (k 8 16 0x2b51f1fc8f30c66972b336c528ab2b52d668b35c8cd2e6f6a3182458a951dbc458fe26a62d3cde2ce3e30d1ebb1055cb4c2ed1b5c94928cdb8493130cee1766746c7f61d0e48c999a661cd52e16b286a7e0c7b51aea2ee7a16aa34f58725e76a505489162d8d6f46d464ee0ab913d4c636b7ac64bb0e2e9f2761870528d2e3b8a54f5050b35db3466a0a6db0c51ae42967a6197282a7c2ecc34ba3e2f3f2224f66a919b636cb330c61aecd30c1ad6a78bea31473b52862d8d1b2770559d724f49720a5dc6d869f0a530ec6458a34bb0e4c4c31de3627cbb4c4b969a1e2f371356690e2b52b9e89a90a7f1bece4adb727)))))
(br 109
(br 131
(br 147 (k 7 16 0x25c8708713d463058e30c48a9c56a5e7e234fe186c78fcec306c61cc89488639833b6493f5bd1f56d0417143d8c4f424c1518c12b58e57dbf6bd9f3f89da9c56a5e7f2909526cc5294a9649224197215a669495e8915c8b996a8d09438a321cee498a34b84a93156b24a513164ad46495abd122b95388326c912a426522a732586ff) (br 99 (k 7 11 0x225254342b62e4b62282b343355ab926e4fddc295295693e9cd14afa86324bd85aa6a08ad2f62294cc460a5a27cc335643282b293ea314a6196e7e23e92a633f14a5cb044667f2da593fabcec315579da5309) (br 159 (k 8 14 0xbd2e48d13646d954112a5694e549a23fd7a598b29a48d66a3c62936489065c8c54989d936b3479315048d0a523592b513b649023daccb9539fc598b36897217264cec5c97c5a95a5cbfd462e4c52b49e17259d8d7b27685a8cce61a7c2f4a92b4cd26d1e49848ae4ad15abd5384695a82ae4c54fa2c4e4912149f529322a4a54e58a4e4aa93ec35a854b0d3126d66569092ccc368846a94c526cb32d4ad608a920ab5314b32b59a97) (k 8 19 0x62a7c8f24ca709db3e85cb49dca6cec7925bf85048d9d8ee7f42ebe5fc8f63eb650e2e11b9f10e3b99cafdfc6f27e6e06e21dfe3b95f4b48d47afe4fa3f9f216496be5063e24a60ced0bbf9fc4e6be42efe9b93e965054b2975f5dd8f5fd172bf1fc984f8ded7afeafcdc7f1823f89f4bbda8c7fa6e8b84c505335468f2cca7a5dbc57d6f42cbba2f1f5182357a629722a485af4cd47a8c106bd305465a9dcc37f89c99241a8c8f2ccfe1467f53d5c496fe85a2eb789f9b862bfd7f27e9610b26d825a9526898a50d86ff1feae97))))
(br 147 (br 146 (k 5 8 0x52abc972fcc90c9909862bc972fd833b15a2fd93410a5568a72fd9257e5717) (br 96 (k 8 18 0x28c9b1fd57276948bd254a548ac62346942d31504a54a55a2334d64e56af1471f45c0ce25d569a30cabb18a55688d1a49b294c32ad92ff0ad1edfe3fcc7ab92b57a5ca695aa0a5264afc3faae534a511a52a4494ab4234b54669b2b578bbabe3e0a546932a0a52af1fd2e0de56a7e978b857a4494ab4c97f84669b2b2b4c95fdfc11aaf5e8fe4b97e6294a11a52abd1f45cc72fd5a505291dc7f45cbfb18b1a4663cdeaa31d1f418bd2fd1795d8412a52abc3748891505233b8a0a452e8b97e63849abd3f45cc72fd5a0ab1a4897f9fcbf64a5743) (k 7 16 0x14e57a7e911414c5feb7a129f98ec915e4ba2e63a7f2b0f6858ff2fc5392f8747d3f1329ea1aaaabe42264a54b59148ad2486526886395f5547d3da093113c974b498a52a0abc94cfc94aca98a82bfa1891d652917f4126a858579728d5564294971346834db08aaa82b4ab2af4b448d5e96d0eaead))) (br 139 (k 8 14 0x11eafadecd2c6b91394ee8628660a723b99c379b97f1dc60a3eae4dd5f0c147d5ef6b7bfc1e54660859b0d1e16a60a8dfe15a5abfcc35f957b7a5c518fe6187fb14c12cc60b0d2e147434e452c9492b0d4e037d8c3756ae49730d7f3f17a62c7321cb7a7f77528a1a96762728b4fd2d146c113f5694a95a73314ed7215a23c7f47cce21dd42363e8b1252f92525a773f15a95cb59a4951110b2351e5cb0586c7) (br 127 (br 136 (k 8 15 0x975549aa7294d0d3103386f632f45ca7d4617aa353866a8d2ec38a350cafa6a4d686519836361d5e12d629726697aa356c6295668a6260986971dc15a80b34c34b886afabcdc17e73ab8fe55d3725ca72ba82a99533155fc393e55d8759ca7b784faa76d4d55f25c7fa58aae2446d9d5f121c492f575bd410be4b95e64ade9f51cec4f9575bd462a59757d6f4d55f1f1524f66a4689f2bc53a8d72202af2e5a20a95692b015c5395f88b4049b936731524dabea1cf5316484855a8d608bd9128d54d7a26e9f2b57f3258b33) (k 8 18 0x2ac8d80af406e0248ae4c52d4554915057f62a7ca0a528ca62c92feb7aee4b946a5ace5567e85a3e9b80dd164d926af2de57a9c4cd5e8715ea093c9999c338a0d8d7b4c5334391e2f54ea317e97a188713c671cc4858a5799a97b593521d6757d5b30eb3d4d4b42d371774dec680aab4347ec24850b4d5694b55926b01145518bd334b5579564797e2fd2f43abab4619524d94e4f956649312556a5f8bf1a4cd1293aa82b9294c95693f2af3347cf60d264ab50a15c7721c61a9d1e14ab9214948ba52ab45699ab50f64fd1fb3a6e4feaec951ce44cd57a6ae2ac932a0a524fca6ab2a099242d7b572b96d3150b11a62a32858f697c384ccfd6342d330c9b6a8662a1757338bf10199a5d190c9b6a3262c850b47eee28c9b252af47c96d5cbfb384697e4b98b333b94118a56ca44d94a4695785abe6ec1)) (k 8 14 0x8d4b94eaf424b924ac30c985a522bd6d335314ed5a0ad28c8f66d645195b3b30d319c82f656569929cc2d3317261a132306723ca3a6ad6af8a3abced8242490a633b1399da63412632992b1c4c53b998fe61a7e11b11414a9273351831957c9ca4a7716d52d5a928c39ca1d5e1394251133d9d2508b998fe5195e874f830ccd4c6ea4c516146b94c466db535578cd316131130e989162fd5e505239fa5b390c7c64c5a6846ab4bd1fcc5889094ee46c12669889f30e764ee824fd5f605094ee472563c7c5b5355798644662088a34a95798b4b9d846c45354148f96f55d4b57b0e9f8af1bd83451114957f50e8b7728a60b0c5eae22f4aba868d11acd88911a094394a6b3122260a4aa1943c389b1ac672452babced8f37)))))
(br 127
(br 136
(br 139 (k 8 17 0xab2fc45982a18bd2429aa5296ab25caf2c50a927d2d6289f5cdb45589f2a58a5ed849ac06c6565791433253eb2db45697b614045ca0357bd95f55edea3060a8c628ff075fe9e20f450c34ba0f4fb196d6243068aaca3e9eb16d61febe4dd412fe47cd53d4c6b625a9eb155fa988b4b4c12d68fab6a999c28cfe26b4f5fd535dd1f33d8f262c6b4acaaf9833754d3dcf953c3835dec6320e7f0ab4391c4f15c318fe6719261a3c2acc34b66a3052d62a5cbfabaec518a1af4a32425198aad2fcb58a6bb4f86097aa34145dcf54a404ad2ed92d3) (br 144 (br 157 (k 5 9 0x2bc974cc631414148d629a21eca35ca7cbc97135e7abd0d3b6a7ac9) (k 8 20 0x2af355053908b5585ae8aa0864c7c5ba9aaa67055aa6548ec8bb1b5660d5c4f94d764f54118a4dd545ed5d460c3b68a35fe6a54d8dab67d87578b8a52c5324aaaa6bd69cdc0d5a7c8b9bd8d6f518bd93e4bcdd7735c45d5d774f2822a5530fa5492651a7cc3152c99bd2c0a0b14a94fb46a9917630c55794f8717651decd39b8bb061aed579bdee9e18abda7cc94e541a5c1c628f620ac54f81f58a5c97e9f18b7f46862a7d32584c53453d5e8252adc88ca20db4c2b148964ccc9aa830b)) (k 8 16 0x17b57d8950d1f29aa7a977730c52e62a6a9e9da530b1314cca1a7d5e4dda62af334c51f5dd4c1a7539e90b54e5a9ba536704ba8d7254936539a6578d72bcad628a347ca95d85ccccaf13b4cdae56b14bf1639b97b22d41a7a3ebb5593747d8635ca728b8926e8fddc2ed12bda9f530bf569af0b30d7a4ed1f1434ed8b9f5d53d2f418b371dd775194e4bd2c23ea362aea9ea9614c6728d7261abc5293d1e55a28c995797ed313d9b9375cd46a594e47aec28d7617cb95f85fddcee28d0e17e67539af334fcd499aba3766a948b930421d074faf4bb30e9654d351354faa6bd09523d3e27d56bb30e7a0b1abd4b2ee6b3726b3b17a628ab5dccc57af6a59a64dcb95daaa3ac7e0a1574de6aab2f4d726abb30c619529cc7d9a1354a57a5bd729f35c4c982b7aaeced1)))
(br 131
(br 97 (k 7 13 0x9099a4bac73747c2a52e6bd5c315192a53e3583390a9f4d8a94189b6b850abe8d1549b4792d4c5292b226e9541446c86539f12d8291a989059493d2f3f18a85894c644e642ac99b0b2a4c59f931a992d4a531a1a3eaf14e4aa1a548af26c8304bd8d5b5ce7e29cc6bb32642534c95950b57d9a035d36c73f50d5f5067b27) (br 100 (k 8 16 0x771fc27e7fbdadee198c909ec4fd534b4cc49e428b9cc254fe4790e408878b846a168f2ea6291a875e82a88f33a1d52a30a723c87518c6409525ea6cbd840a829099d9f072376e29ecfc794254628c4fa59093984858a46952a399a7c4c5195e88d869528b917434a93f9655050943846952a0cfd174796d24284b1450aa49fc653ebb13e47a6660c3ca129f15a871ed46d72865190d45cfe28ca12950e2f4a34788723d76d3) (br 94 (k 8 20 0x6095314da59470b2352228d5541abc2455e7711620d461a50b08785a8d224da3c90862a866925298a3498a530b5789556cdd26d1ead15342d22234a52a442c4b9fa3d0654d5a2bc85a1d46216af45d8c4ec939f80e1264da86569334b093a5a16a32528fe4c11cad26453a5e1c1e46f358a941d8ca1ccd5e4fc42cc526d43a595a5194399abc9e3748ca16a1a62bda8c9326c286b2e6d3b519373318cce4649342c85a66a345a7c8cabe938a354caf22c8d5689f83f4b21d3ea722e12d5e4fca347916106a3294339464cabeaa10b90ad2949a298abd5ad309fa6da69993ed7163aca52464ad4a559909a28b95f45c2633f12d174794e5790edfdac4395e53b7e3329aa7a0a8bad6afecd831ae63468485312450e8d35cafcd869cfd5b55d4f52d3745c6cd9b5395e47c9c98d7d19b286323c8b59cd72beee315191e53ebb) (k 7 16 0xbb2d4b93350554c419224788724c8f6b9415d94f170ea4195a3055e4c5aed114a03ea633f45d4a629baa35c8a52655a538ad11a82a5228c9b9fb15494349957846a5b0524329295172524ca0ac55a8af14ab515eb968838ae53129a4feb28494a45d3f948a3a0b145ad339fa9286a6c27f295aaa44a4a5415419f90560e96b2c65769f))))
(br 96
(br 95 (k 4 8 0x2b442e1a8b8a345cbb468ea4295ac9) (br 144 (br 156 (k 3 4 0xc3292c9434ad) (k 8 20 0xc316554d0b5e91a49932619568f2825691a5597a85a8c43576809ae5684a8eea32ecab2b4d764857c9d1942cd75ed5c28cad34cd72eca76483da550d618d342cd729d7ba70c94a98a5692734d0b292b2c65315ee748ba662f4932acc3ab8c9404ee2f49330dae4654f9318a8095a2f5416b85152b4d2148caf48d2b593890519865d94e9521592558ab344935697a62dd4699762b54e35d754a5334dd7b7f0bd315768095a26cc32ed0b34ca764dac2d45ac9d9b62553234d34650b5e9321ae85af58761)) (k 8 17 0x11a5a95a35c8f26693a9cbb4ab2449d2ac315e04eaf17c6f1de9608e3b9af4b4794e14319d5e699dd3735c48cc354e86a7143579a65d8a9d0c3f53d9c42d5e4794f7517669dac1e4b5579766bd5d2a136570dc4da328599c2ba7e1b8ce45a3c349dc34a9d46bd17a30c9724ea74a897c1893a9ece2d4ad11a45902a50ee62aac539a6bd51c5c404910d73eadaaed2c4aab4579754a1af4b5e8314bd4aabcd72eece3c956d1)))
(br 86
(br 156
(k 6 12 0x4392e7b26d0b1a43a8909a3291457245d7e9f19a5f8bf29cd14f9769913d548da6692a32250a176d1a666e7685cc53d90aa6484a14c61a34d418bb244d4d38b93e21ccd4f5a2a5)
(br 171 (k 6 10 0x50c4b97e9912a8d0af809592428d4b56915e5fc069abd080b34b926cd768a2e5ea9445cd721ca92f5465597ec9) (br 176 (k 7 14 0x22c6898a2b2a5a42b934cbf3aa7c2fcc54f9742fd3e93090b14bf2e53e54a3434cd121c3e9a6bf4fa64ac96354ce2489a298a0229d3710e4794e1a9128d2669be44accb4bbaa69eda69abd1764c57a6693d1746bb35a2a5) (br 181 (k 6 9 0xb3a97292629ea7691d65410a7324ab90901485298b9232ee1a29487264bb2ada248d1f4a52142d7b4d) (br 186 (k 7 15 0x14126425cb94fa348ba94645014f54190a1aa590d9da5291a6e34e2ec905cc851a64ae2bcad296ab234d5f4b53580af462898ae4c53366aa99522a7014a5315e9094a531688a721d67868649a25e92e5fb4c98cfe2f43) (br 191 (k 6 11 0x2fcaf1a4d10d1484eab93144858a485728d17e57a64b4a2ea9ae268896d360255642bd14650e6650e4e69b24a6a0266a2e6897aa5) (br 196 (k 6 12 0x484934a4994d490aaa80c344f51f43642a0aaa80a7ca51354b6029493d90af4aaa825ab441ba96956bd2d493b24cd80a524a5096893554d173268343) (br 201 (k 7 11 0x26280cd46ba02bd32498a4699a4f5914b989224a9a32926aaeaa664a2f411636355594a8242c5f95e9f4c8b5314629725aa7d1a13d939a645c851724250a030d648d145d4a4d5815c499a6a9ec85694a460cab1a6ee4fd657b4d) (k 8 20 0x1214b53542d1757d5348d1f4cd2709116ad14a8d15e517435734f722b691749eb65556d2682f64e9ac849153a028f10122d928ba529a88b42e1a4994a1929ac84b94dd414053e4849ac057aa327a5a97e34d09648a50bda343d4b52aad956bd26ab527e8bb2553336020ada629f5f99b3543464a6a46926a9508bd54ca5488994c52968855cd55332517a0d0c4cd3f4f899684c51d57946927b2a82858909a248a556d404a7478d34cd273d8a518a9f11ab291721d3e85af54659d17202989a29f1339aa52529927b14d5556dbba3480ab298d945ee6693e6c98c2c8bd0687a70bf4facaa0a1633448a544d29d0147866cfd3349cf621a4fb24a5202bd5192d4c45ea633542485b3664aab2914b9aaba64a2ea9d06879d)))))))))
(br 156 (br 71 (k 5 12 0x1bb4142c932948ba7c2ac691ecc342eaec393e438a927d4e26a54aee2e99) (k 8 20 0x9f8e64b95e2bc874da176b09f9dd860fc735797f570a993eaf1cc976196a5f93364d0c3fa165327a3e9bad304db256a499323e854a32a1a6acd3252d1f4dda08ae26acd374c9b28c985869ad4b92ecc93753e282858ee4b8bb4fcfc5c87a578ba5d99b352831752a8cb2a826e84a9a54155a1643926324dd4f8953454d17668c353d4147d10b1a556cd192dd17e668fa25dbac34c99c85894ad4dd4f90e498bf17e3e9ba68a7d321b475414b5375927109fa168fa8d33649a21aeb525cd16989f3257e254a51f49327cdd5c9867b1565d9724f4dd6494a13ebb2ad0b2fc6eb24d104aa527f29e7e4bb0d3285)) (k 7 14 0x529bab92645a94ac93146e99a9689f35d019f92d19280cfeceaeaa42e4cda0a9a9f8536c69f9a6c9938a12e4c994a631718a2ad2a18a5cd0471149374415058a5f8c537573614c53e34e03350a142c914c59232602314c919280a63174fc34438d21291a89e82d2559465220d29126e2962e9fb0919192439566914f9b15f7711e8b90e53a3445d2a479729f809771a50142e62bd))))))
(br 130
(br 131 (k 8 15 0xd72f45ea1c4e48329cd72ec8523d4b172c6aa9ae4e5174b53752c2c2f5ae9312241a725da6418aa1a333b53d0b579110a66f24d722bd1b6b91b4cc7325c85b1c6ba3e9da2e45d3f85a8c5e9766ba148f52a7c28d3f12a50a2252b1e762d5aec90c3ced1f4b58eb189f22e5ed3b4fe7c6b2f62d8cc67eb2b584fe7d4a379265ac6f24c9e979f85155990a7a96abf3f27e47abf170adc5d6363d3eafcdc96c7d76465431070b27e9d91194a32672655e1368ca864dd3947ebf492be9ccfca0a724788f96c5e36c3) (br 141 (k 8 16 0x294bd9fa9e5150953d3e534c963cafa6ab6a133761b1c52992192bbb1f3f0a5c7adec1a9e8f618a7c8ca34fb5c5653eb1a0253c5a9a26397a3d92d2f48d5ca7c8f1a65e87b5ca9d4a0d33d90a47a7cbb29c5c97a639160f6b92f54e5d86296a9f5191ea56b8a56689fb1c3fade9fac6a793531d3e5fa641133531d3e6b99c9cac24d4ac97e8d2a5423762268a142fca52d69a29ca5bcac6439668f61862b5c629bac3335931718e9b89aa8aa0d7c9aa828895f37618c34392b15ec3bb84d4b9aca12a7b1ed71f) (k 8 15 0x9d99aa7b1c3753d618a73759b1715eb1cdc4b9432f4a0a7296a9450cbd5fb362e5395e4e53b334a79b89bd0c2ac934fe8669c5d5f2733b22e272c52bcb952a7c4f9398bb25ae22eb5a164b676a563a8d1f0a3559861569199c7b28cc34f861abf57478a523cc31469f4b92b4e4c91bc54e6e4dcc99da7c9b93e64c8c8490a4d63ec3638ab324c35f857d5cc9051d5e765daac9f30ca7d7c28c854f95661cdc5dc8dae30c55ae4a72fc054af5729f3244f992d7b1a8c6198722e8a23ec66baecba89bb5cc94585bd574d4f647a94c396b1c27b3b514a7528a55cb4e2f11)))
(br 100
(br 133 (k 7 14 0x15f1bca3056932cd30e7217c7f30e873f1314d94a2b29dcfd9a61c1c4d94a6998627f31484279469b514c34258e8f0cd27ea334ca5a428f8388499ac792c9c116cd19ac363c5c9f82564aa530e2e14639a949b31cc383a7c11e61942549364fa544fc8456952cd638ad4951141da643450642a5c94cd1366198f0793b5c4e4ad53d9a60a12619ae938b1b0e60a132792a22bf) (br 145 (k 7 15 0x8db0d3b1674f6be4ed3e15b5959d3d0a14c95acd4867e4fe9e30443a94cd8bb1c4f93b15acd484c39f8cd30d3b8ba9c44525638c360c7c8484e716bba9ecd4ee7e8b986bf182a78a95f93e29aa1a4aad17ec19f863a2e61cfc9fa7cabafca1d3e362fcab27e66d727ec38a735c27afc5fab63617f1b13f2fe36c74284fd4ea790e3fc6c8dafd3226c9313d484fea729e9fa42c71226bafd8327) (br 136 (k 7 14 0x31d3346c26a99a7ebe9da42618a2a62a9a769f0fe4fb0d8f370c3ced3346daf4f276499568d986bf30e43a9661863a57094c44c6a7ad64495d2cc34853e30d7f1f09f63a4231cb361c1c5293b35ca727ec60fe47a9c9f19abf5d8a0aa6a684fcd4cf751ae8b3058e15a44cc461a86c4abf0137427dae6197ec58d85b5456bcf435d473b4c487485a717) (br 154 (k 6 12 0x405291ae35c6bb133f3349930e2f4313fa1a4e61d5c6b8c35062f390d718666a04a4ab261aee4fa846bb365f93d2fd3e61cc42b26697f313753d569329cd062f1b) (br 157 (k 7 11 0x55c47a3e431e4316c63cdbcc10a35498b3f1874e5525d6ae0b651aa67e6098728c43664c1a1b1c29e4a6098eab83054e8f31e863057e9fc9c51ad66b9829ca86938e643b4c374a5c94bf9fa869b85967e37926a313e51b1c8cccc878396750e4f29) (br 160 (k 7 13 0x8da0e93d7c5fb0d530951b48d2fc5f8ce69a1cc793880d353d2f48d31492ab5ae236339827f27a5fc9c60a34a920ec56193916353d378daae9caa44786e318ff4315f4fe4a46eaea193da693256c9c534998da359a27e46a8669a9c61a7d1f24a9c93260a0ea1cdd4b17) (br 139 (k 8 16 0xc6d7294d311b6bb1443c9c53b3429d07488a75285f9471b3054341dae1331b2630766a346082f95d0731d4f1bd1f2feee451aea797e8f8a741c56a0ed72948da0ecd46e6c60a0290892a9aa1a7f2735d2114f4feb2caae331bb8d7495214c539cd9a46999a2024f642d734a8a26e8f9a5454386e98a694895947d0146cd746853b347321c46d9a48a34514dd4f642b8ad2809a64f8911a509ba27e6393156d0ca1a3c3798e47ce4a19a65698b1b11e56c9463c1dae285010bd56a7a479473152a7c59d31528c741cbb66d4c6384fe9a9e9ba854c5019289f2fc48b422fd4298a14678d863067319014c529468792fcff1b27e5da37394786396d57e7e8da345092aa9090a7c775d9aec5838254a5539ae7f13c8d0a7405294ac9c41dba469e4a196a46c8582c3) (k 6 15 0xa1a7292b5d3727e989af0727e8dafc10750e4e8dd648da569be0d2a5650e26ec735e969097ec30c39b93f15f53e862b3219fa36c383dac26ea34cdae93aac6397f53))))))))
(br 97
(br 136 (k 7 15 0x25c6098aaf07f478c161c608cda7d8cb1a3d1f5bd2e133594f52123d3e27e371709f5493b9a8c1a182a52a5c9bb6d4d63ec711b8bafc6091b11b515094aa7a66a4299242c16388da86c729d6325ca7aed1f3062f3725655c5b9d957b7ac64d6365d85393e5fc6d632ee2e53d6f27c674866ed7054a1695484cd63ac6244376c64ca7d5e13e3155f215742a4b1d0d3eab91f1747d7707) (br 145 (k 7 13 0xdd9faae5797e8fd654518e13c876b891404d74e57e14f59334af0bb5799b272024fa728bafd3210ec8cf479142952924f9ae9cafcd142c6c2b29ed05014c8bf4f49ed850b2517a35c6f53caf27ea7cdc9fa1659c9c93c5d1f4a8d62032750c63a345364ea1af4a6a3f1924e8b9ae8fd067a49d3729d1735e42c1) (br 148 (k 6 13 0x939aec1060d652a4389ccfe43072fd2514a4990746d25236b89229292560a543052a4fac907358afaa6a7a4f594d493438565766392707126c19082d4fe4c91f1b49c974957f17) (k 8 17 0x242c124e287598397e991596090a4c899838f266a9493a6e13e6b98f213360e60af490926564935c561406366093d6b575127b198eba93f9c93f31e0e17e4312a8531d698d8952d583590fe934c90b31414e63a3d3f2fe4e265215498b5911e8f8be5fa048da7e935e84950163892a3c9921a3f5912d306b230539b88a1d6527a6cf44c9ac1fd1facaca4f9e42351ecd52c5c929714853935d3760893a87215660e0975297a49cc74fd32338c74e4d73dc9427a7f13d3f539395f9ae4f8ce2347f2951f1b10e2ecc790a7b070d717a6ed8d39ac88d909719eb062f410a0c9d37928abc9d4f4dc5297ad760826525aca54873360e2fd3f17a4694a236daa1b1c47afe30563aba865fa7f278bcec25c339773f31c2d2b8a8295ac8f24fe7a11e4ccacd727d7e66c6e2f35))))
(br 136 (k 8 19 0x3cd5c8f57b5c42cab579354852314b4f8df3b334a9cc44f9632c73b4a92357cc19e99a90b5e6e48c15e9f505371ec93afa3646d4357e464ce7633616d7a793b34d1b42d7e15ec3d14b94c53763c9b8afa9ddc98dac23d5e5f8af4d4bf3388723cbf519a62a76361d4b1464db4e6e61cd33058e14ac723c872fcf73b0575049f5797eab2bebdc8e3e0a1abc52a62c7a9a7c4c4cda5929a7931335459bc2c62a868598eab90b3155fa596731d57518a99a2c599cee0e2a4c50bfd16869a8d72958b1b05494b594c53d3358e1cc5b22d7e499577b18b6f17e2958f5713e59d8c4d4a913e63b15723154a66a8c11aa0a3c6f6b99a52a3e4faec21ca34f98e2fd7210e2b67a4ee429f1bc9d952bf6bb4e2ebd) (br 94 (br 145 (k 5 10 0x27e96b1cbb22c5c89f6b8d722d7e66c6c9913fa1abe62c94c124e60a4b0b) (br 148 (k 6 11 0x35c6bc9c4ecd7ba86ba7ece28a93cfe43072fd25063a95592fe6234c53e36c39599fdfc5fa7e69d8c6394f2b5c84092298d65671a627c8f2d4a98dafd21242c16b94317f1b3064f17) (k 8 18 0x52d825695524498ad6c794aad83abc56a4212256d2d7515e4dc860e8f05d264a3294a594693578a3278b1abcce24d169f0cdb5a4e27d4a2452b40b1c18e9f83841e62a1d2c4092683c851e2bca5609314855ad712593afc0faa9aca1621cbb10ead48480a561335956afc8da7aaf97ea793808751a7ad342e6250d074fe769f23d270de69b1cb3a9d4a29ca1a7c27eb290b072513e59ace5394127d7f1b146539a663c1d7224298d64932956b0de5fac69f8ab939772512a42e4a8f095ac9314dd0e27cad23e7ab389f204a9131acab57f1b1764fc1c2b5a65d9275396ac16b8a9216a1a8c9906bd064e2fc93a19531b41d9b172d20a34fcd35c91e4fdae6693317a18bf13d4fa7e2557ed7262a513e5fa7eb93363735))) (k 5 9 0x1bd3f23caf1729f0b915a92b362e5790e1332593afc9395ed7)))))))))
(br 147
(br 128
(br 106 (br 127 (k 6 11 0xbf3b92ab38954e543186779e95b50d3ba2c5ca1cacb48a791ab69f93f56cc14a8a32fca7334c9272c125e50b0cee2629aa9cb52b4db0d0c1539469a85fa1b2f55d179892f4fd239e93f4f632bd) (br 95 (k 8 15 0x24685b3485a129d2b497a7691cf5255742aeb384cd485a328dcac379415868e648994084bdb4874c4e112ab99a85992e9f98291a6a64d2423d0e61922990c197aaf5f9e8431bc42ac3474d4c913c4d692209649a8de6498c46ebe4d4c94fe924c9de8b1713f9789fcbe361033d4fda18b93f595175764622e95c961634d0b4fd239aaf49ea5e4bc974fd021872f6493f305265f49370ab24bc6725d33a38a3ce52f25f310c1a3c961622f25545494e52f4fcc19d81a6ee3998684accaba5f310a170a733f9a93112e3993184986b3186c92629ac2e470d) (k 8 15 0x9947a7ea7cf42cd0abb8da2ecb328d4937b3413b353fade37d9c257195997a8689facebd236245829fc3455566529822f56d4f67f199788dcf49e9199faf55d15f9e8b2d254755d43584a499259d642ee7e60d565e98c36462af4b4f4a348d2f9a8bd30ca524455d1b5987f13c6f3b97acd11e27e0c2964a868b2cfd5f9ea6ac1a5447a1c1bc8747a7ea308da54cd28ede27abf670a54c4a1cfd5f9e93b1dd43a291b50e1a9acbe2ea7))) (br 127 (k 7 18 0x2bc989ba52a32bd2e486a2ead26415e9fcd4cd4b57a6887099236cfd5b0715e99a61992dd0bd30ce1324e33113f275925fa6a619ec2757a851925eab44d67e9ea62a2a661a1354fe1a999184fd92619315ec344c457c8c47cfd7a2f54656cd64213f5ecb6332f0c3384a59aa7a28cad969ba30c8186ce416aa292f4ac35922aa2469298c355d4657a5284354997a4685af65ac1) (br 112 (k 8 18 0x13f9dab70d16b0b25b190b32aca92bd9a4297242d172157a45d0942d2f5a94a09747a9c2d4bd34ebe214da99afcd73dc9462485868af45e168c90d4654126b2f42c53a5e4ff4241c5e4a4ed3545d0b0558f73f2cd5b86a328bcbec245d2f42eaea3028caf9fab659986951f4852761a52859ab66195f0d92a6422ea0a570b61c4fcbb8ba1684d7cc3a65335f94e57859ace918a79fa5a4e95ecfc351797ab41324995691cfd4e21a52cbd23579af4312b96a4a26252a7f254d62e256a0c9633390989459fafe5e17a4c61a4c55b4fe4abf8ba4610252a7f2f48d5f1b) (br 133 (k 7 19 0x2fd5908f1664d4ce63946bf1319a982af5e8bd5285fd6b35335410bf2552147af4a53058623d5f2fd932518e5192d59d211355055f2545cd753d7a2f4a533496b054f61d5c28cb925a27f354b4e24d6c29295a91982af5e848af41dd255eabd3216c59932af30586494ad3054a4953564a2e26cbf2acaf295af2f0a32b66a4d5652b5414c94b39) (k 8 17 0x294436423450d8da729909092aaf12aa731d7a52b043753223ccd5285a94b253752f9a9822d45398ea5313852bea3a869897d2d4d3acc945653f92b136d09ea746d6964b4110e195196397e2fcd318e6d2b2a3a146b97eb592d944c53f92a86b0a835d146a1851d055992abacd0abcc53d236ca595615474ac29a5928bf5ac349e98297a4286b74599a652a7e56d3f97cd57b1709ea631b585438694a5686bc356a27aaac6d9a305ba27f4328a5a9ba514b586c6c33453a1eee5f9ae2cc992b4a5a08bf61c962e35ca530e6a46cdd4844c9825696b0d4d4d70aca86a8abea7929ba4961a21a59ced43a2a6a5fc5e5ec9)))))
(br 132
(br 106 (k 8 20 0x2ec2930b50433c8d29a39925dafc53a7e11baaada92a62bf569254c5925d856acc92cfc6333ea59926d478bb3b8bf186bb3250217ead2ed2f350b39a9359d92e28f2585cac569475f8cfb06a5d1c5db0ca68feadabe9fcec5da5e6a12d5fd1c51aff5f4ee522eccd2c43f8ab4895a5dafc5897e9791c34518b6618a71ccab5f90e24a952ac992349d2c42548d294fe5a93a51a9d922aea1a9c7328d2217e51ced0b9583d94ebf24442c915f8df2b53d2e3ab6c85a82949b71f176262a30a325e8eacd0d93624539325694659e877f0c95f98659ca35d8bb5696b4d147578689fa1b4395851a9c8729298a5a2fe9a86a445390e5fb252b18a619725890e756dbfc48cc357d29166b3cee1a3fc9330cb34a55f9f89129c53b25b707) (br 141 (k 6 12 0x952b66a639a26293526a98b261a6e94a15e5f96a2d5930d34457cd563230bf2be6a9490d4d646e1) (br 146 (k 7 15 0x2ab59106b117ec90b14c6be5f95f3510664d349f83398e992c4c95fa3f472ee4fcb318a2cd3f56922bf47c52e7f072bcbba7e565355fcae764fc2be7f3b02be7e951b6772baf8a725d1f2fc30656af535b62fd3f27f2b14d5fab6afa7f3536d1f35e8ee12924ae426d89a90e4cab4dd31458a94c336d8e4ac8f30495a0c912b55e4d52b0c95698a61b1daf0b) (br 131 (k 7 16 0x266decfd557f2ed5f35c868c59d9ba53d5f91b246296248d5f5944aa43290a35aaca629a618c455d986c924c2ee7eb38da244c93bac61a52858a9b0d294c5375a2ff07f29aff263231865a98b2986929314b59682e5ff4d564b119cc948d9adb0c3649226bb0a182589329511a65aa8fa3a8ff4e8d74298a5284a96662c355a5a8c957c29c8f649625798659d34ad48d9ae1) (br 96 (br 110 (k 4 7 0x7fb0c55c2c91a161574a8ca98c35fec9) (k 7 20 0xbf2bdb6599a2b50b1a6a52099bfc9351d2a3fcd75aa774d0bf2c69a5ac8d922fc488b29590697252c72bdb6554850599ecc3234b14a8da3e93a568db42d343fd47a6a5365615c23fca69b698b24a6a8e254652152d91b86ae1b6850db64ad6c30d04a8cae1868af6da833d1c26daae18e5fb6c6d9c343969434a67ac5)) (k 6 14 0x3849fb6c1dcb1868c9314b96dbfc1ba52a6ac72ce4619252d3452962d17f85fac4dd2ae160bb96335a6a5604cafcd72bcd3339634d3361a9526a86acdc2ad))))))
(br 134
(br 106
(br 127 (k 8 16 0xc130cb52b44fe0eab946bb061cfd2b5d9a62f493255468f08f1cd76126bd25ca91ed466d97c2b5b626c9318cc334d1e6708f5d94225497519b6619bc5198630cd34b9dc0ec4b0714d95a6345d76224974c5466da1c25cbe4996d5196250879204db29a98a8cbd2ecb1a495a1a650976568db4d0c9519325d962c148d2abf040d752d6099a6296a5689f92c83aaf2318d7612a5090ec9244cd315b62d5867f15bb3b6ebd93b6da5623c3869aa31599ea32a5e4caca928cdfd4329b390ef07b192b11236a0f6329b394c4aa11ec0aaa839319c99c6695258a444794683aeea24bd074c45dc8e5a0bd2a8fe4da8c51d2c498e63d946a1917c9abebf0bbb38c32fcc647cbc4bac5821769559c4ad2c4aa72a3cbc618de5696a5e8f64992e5db34198de2b4c13d926a32c67ea7) (br 131 (k 6 13 0x1a6e12c427ec324638b054e69a4485d8c97a468584fd4f2f3349546d866d9a61e56330cdb46d0ec911e4ba46539b669ab425a8797a46bb) (br 95 (k 8 18 0x42d2e44d64369122db4d08e3fd25664124a53cc4589563697a408d32b4b12eca32ad2a2ac8736d4e535594ed2f92a442acbba4a4a538a11b6a7495225514e559623c8b14b8a725cab5d8bb12aab1265e92aa34897c4b851a9d6d4946998a95489a4498f66d8339924892aa12f4bb2c44aab43da9d0e730db53a4a1fd2a25c58c945f142409629529d0e7d081263353262eac9264c535a3a764fd319785f4bc9ca55254c6163250b91b342ed662a34d15a2ccd497ca495c652a57caf8bc5b58c87539355344bd35aa8524d4f296d858960459a9a96d645da5b319284a8a2b3264b108733d1d630ee48c8a2c89ec397a36902910a737a4643956c3aee92e112e4089a25d2a06d4292267192339227f1cc48a2e975397a256479264aa147f1253392a975982cd25255a84e69253a15251fc9125556c3) (k 8 15 0x569fc244ad6d96db3a7b4f13950d9a4e67b3f37619aab359469ea3c91ab2a39266d9861b627b71536decf943c7c5c6496660cec6dc8cfe1ec59a8d57545873048ba8e91c6c8b926d3af870a549167c33236bfa864f246afa776752ca3ab250d1b91abe1fc4f9db34b112637a2ea39f8ad2763d8e62ad0e21d87350ab4392261ca419c976ed9a518a321c95304b1c195f9ec5d1e21c6d93266936708e1aa99c6d88d23c4693c9536d864c5712c51b669a6166b3a2ed343b2419c73246989331b4b586559621dc40a54b1126a360a4428cde4395633487182950ac9961887264a3255522cd1e99aec4fcbd98a466dab65ea7))))
(br 109
(br 87 (k 7 13 0x554d14c8a394ce40955f99a688bd2cc6d48a66aa38868a64b14a5319ccbc5356925e569cc9415465aa881174b115537af5454a8652d4954950b959299cb0429d2516666b8491306aa182bd4d4f2306521c5a2ad) (k 8 18 0x13d7a64a169da8c7f0feb330c5360e3053929ad3b1ebfa469dc1cde92883d3cbe41cfe974bc5a84ab2475334c551906499566184a4995193a50b04ab182aca6ab52c4d1146cd0b183982c34b826d47070cd5192aadab4a191a9caad0eff097b855a5a8a3588156ff07c4fc38de67067569569d2be2b5ff6325e4bc8d5a9564c9fd922722765e94a64555395c4b1325654a5fe97abf0761892aae83d7c5545ab260e4c4792255aff0792d5923843d932c94ea5a56cbd7aa71629c8b1609074944696253a449720e2994e4ba4ac321cde272a1ca54d51d234d42c522439365fa788391aa73fb1c324e121c31922aaa533909533b0e2453b2f4c8b14a4c918a4aa447d4940ce7b1fd4b4a9264b95658b8582244871c24890e63a9c98a4206e9770c955abf))
(br 112
(br 146 (k 7 14 0x4c52b2574512bd0b1e17a62d86fa52cd72fd9257549516424aeb33b0bd28aaa5dcc364d3430ec26bab22fe174725a35cadc7a621525e8b31dd3f4a95aa727ebf35d9214ec14b453cfd3135e8e20f8731ed31766babd2daccbcc09552ab81b0ab298b1a1574730ea3350c14c57e6b581af8bf3367e978a73f95b438cd1b4752143693253ab4954792f56d31565ae2fccd5652f17) (br 141 (k 5 11 0x2ecad28c4d5514652a26ba126a6ba8e4f1928b90e61a9aa3e1e92bf2462b4c397abd07) (br 131 (br 98 (k 4 7 0xa315e51b5cc32ccc9166ad) (br 162 (k 4 6 0xbd2c260d54919fe8317a6998259ab4d7) (br 194 (k 4 8 0x5e5c1466b6c8d546ba1475) (k 8 20 0x3fd5f35d232530b4bcb4ab4608d729cb32a4415e8fa4c8891047d4e99a5dd4b2c446a9658b042cd9234906994a894ad2aca5551568c4a54cd166ad128ad5dd6152c235824c82099d51568b2a5962951ad54568d72b4bb9622c4ad4eabac6d54cba52296c1264adaae952a45192489ae5687fb04992b6aa6515a12a41ab561aa9d424483619ae69946851924c61614e61b24d72b65e0cd6495ab39d8a72b4d3304569a650b25ff65)))) (br 151 (k 8 19 0x4fd771463ad6d2328a9a98a5d08fa288f9a97f2cd9148eaa2cd8b610b323eaab2a8a9a98b4d13a0af59a3d2a594b33a93148cb3a28b1284952766a629c4146a7050cfd46bf34d922fd17488a36b9ec449312246d47a1428ea72cca32ec7f23d1718aff1525d946d70fe351a67e0a364a8e9512aa745c318c92ee7e62bff0e314b34e89135cbb57a64242550aa96af6aa14f5535d3a29cab244649ae9d2368a428408ae598c63d9865ed55450d31e54e5f95e51a46d707b5391e69a2e6b98628d7e59b2459947474a8bb51cd762b042cc6d5786367d4e19c33d65294a8a767eb6ad) (k 8 18 0x45cb14a54d2ad474ec2bd4e388ff2bd2a1ec97246c92c491a623daa2bd12aad9b4adacc5557a59e169aad14e29d7e7f955514854788d18b0b59485d2cb1519172ad4d51ca6aeed1ab6b88ff90cecbb8af58c8d0bab93d4b5494c43155e2554b7f9871a57f4dd387b12a8f14585acaa5a8c4f6ee42a9757ce92342c15e55a34c32c646858aaa5451a9d5b7fd372655565614852b74517e51e7ab8ad242d23908b121555a4d5f12292b152c9dc841bd77578955388d215775f8b328fa342d464a54730d0ba59634dbf856921aab0ab298a3fe8a3693b772144aac54ba184f57b451625fa14a585d97c4d5fb16c2c1)))))
(br 127 (br 94 (k 8 15 0x1dc6314b5dcfc5d92264a645da142c45dcbe622632f4adbaa32b6a688923e7ea1a5220e6229cbf28ab427467278c52b6ce23cde1062f98a6ea1cee9f926324835c4912b5366196718c8f5d955264a2aaa4ca444d91e9faec19d85ad92a94a62ad5785dcfc649dc4fd765493a6353c1c1cd4e6195628c8ba3d7669841e7e95c85674bcce19cb128c8f14f2f41cde14655b252b244d33b8b3a7ebb12aad095a6a872b2d55ec1) (br 100 (k 8 15 0x29a3a96aa2cfc7716a176aa96a62cfe5e9915523ca72ab3950e7e25481a6929534a72c5396e8a959662a304391ebb2c4c34a8c33a8bb34c9d28cb1aa8519865da3c9fa9d6a62c1c539a65f8a72fcd33683396a4dc84b14aab44aeaa1d89e228b215abf318ee0c63f946a726c53b0cd32ec51a3c5397651afc485292ab52ae9295c5213eb03654a833b0cab25e558d251962a75a8b52344d9a6619765fa5490a965f98e8ac1) (k 8 19 0x4bd3904bb44bf46ab41dd1a6889140b0415ed13349b244bb29e0e152cd34d4616b394a4b8a44bb6089556ac44e4bb978b156cd42bd7e5a9a215e999472f6689fb1f2f5d89599c912ed8256485344a92549ccd562992525884896294d554727e57aec5559a4e8cd6e92a53495556faa4ae258a53394c8952b6a1d350b0c77748c5da732f60c5dac69ce245da72aadf55f5c5650bb25d2a5549e35ca42655e5393f4b93f5dac60e0ce48a342e92a99176b160853b34b12fca39769ccbe6ac3))) (br 133 (br 100 (k 6 12 0x30c13c7718d362a58655b5d171663049d12a909367b18cc3478cd2b4c32ccde2a4c32ccfe41d3526b399fb1c17d492545b4c98e4c546568b39292559582bf) (k 8 19 0x5552548b1c20ea69824e95a31a3d8ed711e4bafc17cd12d51e518b560abc4892f9a8bfa38b32fe46bd1ae3055e5f82b92295abd1735cbf5ea044b95e2f4ad5fa721235ea72af59d1797857b34d1246bd83a1c2bd62bf946ab8a32be5e254b52f60e8d0975f8a321d5e2aa6095a9599aaf15ed745c56afd7a93125638af6896a2bd9a2458235d1731c4d64abf5ea642fcaf5888f5e97f23c4b97eaf8fe57c95320911646757d54854e51751cd797890a3c671637f16325253394bd82159479323390755106c7883ac98f48d8c5896a54a5ed704a90ab1316b216ab1a68caaaa952d6533983b0c24a674890e6689e26291224c151819eaa9ccbc44a8cc157a2e4b94d4c52325c97abdaeab)) (br 100 (k 8 17 0x5fac2c1187431866e96a62ce44394f4fd870727e0bf3f53c4f1fc53a1cd70a12c5313dafcad8d8ad21d4f2fe8629cb127ec72fd821af4f10e7f83c8c15abf4fe3694a4b351324e8485654d67e59a654e4fcb35693f30c912fd8221e0e2b4c14fc6197f1b6b86190e122c134eaaa70ee9fa3c7514eb531428cb560853d9da6147652d67ed71829f98abf94cbc978d2588b123499488ad2647f07f49a8cab6b8a73058625466c9466cd4b5162338b130c979cc7f539461b48955b5d1e1fc9524aa292a8f28cad4389511a9925e46a8cad3057e2b446b3e61d1406e28a3e365195b350ad3056261c958f17) (k 8 16 0x244bb51ca3afcd71764c8fe13291538996b97e2ed5e132a72bccd21cbf338d72bce24fc7f2fca71369794e5fb5cf71b0bd265294a8d629caf2d56235cbb50e4229cbb1fc5dabe5ec106faf95557827966af57d4fbf857a44a7978afac4b52a52f6b8af35c514673055e1f9dc3b53cc75dc1c2fe369783fa54cd50d2512ebf4bd32254bf1ae5dcbd1a949822b2afa9ecfa7a8730d6714e489a2cd1772f1224793251a5e56afc2fe3629cbf34cbb9784191e5dcc47b9292f60b5d7a2ec9725f253049795a6097e51af55620cad2ec92a5e48e36d7244cd18e4ba7e24a9ab1cbb25d1e5f839b5c75244bb97b0d6317)))))))
(br 110 (k 0 0 0x0) (br 140 (br 106 (br 131 (k 5 12 0xb334c539a692843cbd2359ace09b49552a72ccc324c730fe7f8ce876db2421d415ea5291966bb) (br 127 (k 7 13 0x9729cc32ef06284e1668974d50ca492ac9a629f84ad9ccda68bb9e8a4b252b51cbba2c5c5ed71a39479f82567e8f21d761266730c60a8c5394658aee56bd2929f9493153f4c65a27e91ce59d2bf932f51755d439eaa4224969b47b4c52f338539726092661937391864db24fe324a74384a99cb15f9451474d09b5a94e5499d2edb) (k 8 19 0x13f17c8f11e750abb7a7e47aed2b11766a7a156b32b73f2a5339795b4bdb61555956d14b3d535662bf3d5367e2cecf2f13f59c8c48cfe519a628d3d4bcce2e72f25c5c61881254cedb9c814b4959e5eb348c28cb13369a52451d7e7a254a9a2c5c30e431565e3d897b344d9f4c3339174a48751b6d9213f97acc5e82faf52b232a450d254b59a9e90e13fd093fafa935b9788751c5d76276e111e6dabf1795a9d1f0c318c87266ab24e5e326522aa6497749918386935558c91ce4bbb386f15749466d35453a8974748c3790291aec5593a5190e29cab2cd86c98b8509d4a70fec914e671425594e872e5b64ec49ae32f59c33c8d170ce5ab6d7a0bba3c5d3b24cc9276a1b6e56bf))) (br 146 (k 8 19 0x6714d4315ea327f070cd619b6272b329ab7ab73f1af2117ac6a5a6694a3355e485af2b1395797e83b6e764fcdb25c6dd04d7a3b8451d662bf1e325474a8bb51c64af457592bfa8e959f89fb24af2ecd7908af14f476dcbc4fc4f25cd71fc55afd4625ca563d3fa18c9286d7978a735cbf25c7e55cbbacaa34bc9225ea5298a31cc7f21ca5186c725c36b5cba0e142a9c8725cce1464398e6baf49719270b349d3886ba56bd0b52fd7a489aea32566bb84f614aa72752f1fc5293a51b5c972d4bf0d770956c560864a9416a33acc896494acd27a648a725d9a52b8420c7353956598b6304b32c5765197e1773d1772163af51f17) (br 102 (k 7 13 0x4e49d95edb0bbd35b6909395152d5497aff0c5a685298b4d9c9395068a96c5c528c94e447a7e57d34855a98a1fe15edb51d36aa3fcdb17a8b9b6e196cbc17aaaceee21b634468aec915ebfcb1a694d058aef4d6dced92534972bc6da7b3b7094d16690b852d0a694ac94b53953b6e5e2ecd73255d2a355516470720e64885aaa8a48d074adc31b) (k 8 16 0x31d1f2bc8f0bb5395e1933f45d1f2f15e29d172fcaf97a8c59d8f97a429da2e7fd5c29ab2bfec61824aa9ca521cd331d9212a48ed4daa9eaa27eff5d9496bc1c6497620e51982c951c57b5d4e1925dc1cc1add0c2bd6f0af61cfcd19192f51dc31b29ab0a7a0c74fe9a2eb3b3d83a7235d0797923386362cd2b45c6397edb2aca6a424ebfd82c505867f2f27eb394da4c1c2ed3f4794ec15e85ed353995894b05471833b0aad356560a53614e45794e5fcbc948b59da5e488a79cc1db61fe6188f28e5e8da76bd052cbd7b3f2772b0bd60a7297b6dc214d589aeb50d75ad84608a352a9b3917a489af2f8b86dcbd074e51b12f25f296d8b370b058b2d)))) (k 8 15 0x534c12722ee58d74428974a96612ebf28d2f6dab4c51766497e6baf64a4e45d8b34c53f64c959a2cb2555cabce67a16698ab6978bed6e7f254e66b172726b8a698aff30c62c8d419e85795aa498b4d15f2330c9c95a4c5932f66836cc321d92569af2f92c1c83a724e69a12f3ed7495d3431a568b8c9598976dab457a9a56b14aaac695992324936baf64a15ba69065352fd1aff550ad90683d36ab915e53112e15b5557c959b0b))))))
(br 132
(br 131
(br 109 (k 8 18 0xff444a724a90a46a38ff1fe62a872d5051127647c9521a5a5c9da22445195dd217f84fcb53148525c7afeaf896a42928df8f5feb63369e4ed2d44541486968f92d50486a5a47ca4a4c951fa3929bd9254851faba8c29a335c2af98b2506ad2ccd8ccb427daa51a4aa2c7e7690862c846aa43317f8a6b552d12d4953d4bb149e906357026484fd8d7132726b594cfc24692a9492ae58a1424fc8d29274c586847e76c94459ac7) (br 127 (k 8 16 0x29a9ecb42ee7a2b6b258ca416a9f304c930caf27e9ea46bb34e52324d515194ac4cd52d3d99858ca53d52e621ab318c860d1c11662aee8e69b553b1235d99b5927c91b0c34d6261ca65b0d16a69a32619530e122e9aaccfd234cd374b59a27e9f30ca0aca94cf4cd05d8a29f948a5a7e232d628c1314d327cc33245b5192b5926998670d35592a26dd8d9f97b4fe9e96a7b290c599aaf2386c842ecaf34d626182553f292958a669bad1) (k 8 18 0x4dcd127d5f0c557dbc970c557abe435254fc6c8f9aeafd5c2761a6e99ac713f4351b54d3e05296a9f5dcfd252cc284a56eb1c9faa70d6184353f4349463a37374ce4609faee530d54e8e09f91abea3aa69fb768218f5d315512153f4cc86a4a99c8e76c91231bc5da7d8e1ba62c8e4215e2bda2dd295250d15db15860d3a9c9563111294de7a9f94b2c56f14b9dcfe4aa48c348d2590923525214fd9a494af27cc30c930e7ebd95e3066669ca45798a6b99261c8e1ae1097998fea59a630cd34cc3f93f23266a59873b868599765393f234ee924ec1770d586b258ca67ed5)))
(br 127 (br 106 (k 7 12 0xa6aaf351574fe6b3b4c499a862029f9faaf2342d1147c60ad227ca3a5ade27e7e20b119989f94a91a7c19d3e5398c88a057614323d4e51d2d3324685cfca98c691aed172b0b14bade5f92b889314ed2b0c14d69a4b567a1ad73f8c9574ce3edb27e5d870a773f9693f989314d53b4fe664ec9dcb559544c3a32b2ae3314d656162a70bf3387ebf94ebb19b3355e470d) (br 96 (k 7 14 0x4849536c5292aad04ac91165469726cbf6d8db68b146d9552b5c261aca2d59259cca901b2a9c9751e865c51924690b8499326ae4cd4b524e134d45302a59b69fca5314ed1914ec1ace5fc8e9b0d25625586559a2dd) (k 8 18 0x2570d0a52bd3f9594d55e7698c645c5812158a648c5958c59aa1a325b7290555c2cd4b4c99089eafcb94fcc94f9ba2d4cd688d34a5314ec5dc8e1a27e98a8e96c34689ba13e52cd53d6293f9694729e1b290cd2c67f23a192954d2353448e870d346d64a50d21a66d34d1b084b95e9fc8cd11c264a1a68c851fabab4a6a422575529a36db56129b3d0b1699b65595e61976d1828b92544bb44ad13342e42959ec15b3d959a2a566820a9ecce42486a69f09d4f5354fcacd136c2266a689b76917f55d4f52c7b42d3b90acea99532247b30da26dd6c4ad695193556d5a4c8ad68a958a988af20457ae40cf631dd46a595ec515a55b24c319a61b45bb11))) (br 107 (k 8 16 0x3152d236afc34c124a8698a15ac74ccc099b1b30646c9125465294fe8ea989a95b254866e9598227e3dcd6360ad4b86f2ad5e496668da548696a95a427721a92a0646182c5a0b8448d6248cc33258a2472b18ac74864a1236898eb166c4427cc72a72128e4a948b5a8f3f27f6913eafa8c899594d0ab4bcae2227c579771191831cd1589c3230f6919129f09f48e7e4fcc727e6ec38dc14ab858986c74ac23d2e57a9a91d5d5f18e95cde4a13558b1caf18ec515eb198e64b362222c2c52192b1cc5345830b) (br 95 (br 143 (k 7 19 0x42cab1468d98691a169f244bb091a0aa29c4815344fa9b492e4a38ee956a98248d3b1874792a36abcfc5b4c3a8f492e4951776b6aaae314cd1c53d88a372b1258598621e77210739995edb20a27f25649b6c7) (k 8 20 0x48d9a58c452942cc50bb92a364459305182db09731e1655866976428aeab24c9f2c41c29da5ca731d3e25a02db13e55d3b42b244ac914b95ec316225dc26d897619ec25cc931e76999b68f2762769fa39569a8ab9492964a8e4a4f5252acb142cc903dcecab48dc30d60923086a6b234a52da6ad6b094748c7b2c64a25d3e48e86e129b0b56894d1c19aa71dc37216ee64d7fc5a9f230eea3c2ca389f36c599b7631b65b1266d91f4b9d880b262b0c64322e464049185a5c33a8e13f2351c48b6d2f3328e4acb30c5ae92e42a969f2ae764acb385a8c4baaec794eaf82bd5c7729c9791967859fc2d6bfa877753e46bb6a89197cd53844f98f4f2bc4fabeab89f53b0c7097620a9aa522da4c9499a7b19a339c263977232f86761d1e373f)) (br 99 (k 8 16 0xad4d50d2bb3b04fcdc92cfd1f568cd2ee3648583230a9a7d23176b7d1d1f6ea6a21d236689f48c69a3f2527691b3563111ba9a8cd47d219292112a9093b25295824dd5723d1f14da392e9b88f2b31f56a424ec95354fc92b35630b12dac8bb58a7a28690a4a43c8c1cc972ee6e2963f1146dba246dd4e83f95e9947c46d1e9b95e8fc450b6688d9832386b0c12a996189523d621629aa569fa3d4a16253a66a9a6a95a3c4ccfc589731f3d93b27d230913d88f4fa464ca946eb24c307e30eae2985348ca54f8cf37888a3a1cc9111529929f16264a3f0b5189f2d73f48c58977470c9918accfd1f61b36370521a25685a3c3093548d9a62cfc4f9931f9293f47c3a93294a7a92b1494a470d608c533622db) (k 8 19 0x36c36d828d947551b66720c37622306372b2ecad1ba28cd36a8b6aecaf1eca392a361462529dad6b34fca336d2333b549e94a569ba19ca548dab1146ece1239faba51a43250ce688dd90c4454d76699462ce6728e7ed5222afc6e6e146bfad692ded6330f4b0ce2395125246b550b5195a45cfc2ed4b30e7ea490530da31ba3a7c0fd76578bb2bc9dccd5746e423569252caf6d8ad68a1c445869da166d8ce2b50e28cd314d1773f36daa4ae2241637471768da1d3e8f176608ce4c90b47a4a21d5a21661c94568d333ad62c4c3908c32c65668c44c98ce99818a5a97305b08b192dfc6729a92dac7b28e7e6990548e92223054b52395b553e97))))))
(br 144
(br 128
(br 127 (k 8 18 0x10d4d49acb4cd30e6baae2e33f5ac5aa8c29b815fd6b5ea144d57a8596a86a6454ab5122ecb5514cd434579765195a5a99a86a26ee16b538ee6ba6b3f177772b42ee7e45a1a4fe6a56a143e95a5aa1a9936869d4e3baae6bcfcabccd773d8619775721c5db5c9aa653f1ecadad8bd3242ec5d9533f9aa1a99918af0bdab95abb1555e97256cfc5ea1654c36632f05f9a65aa64a35760a9ea1a5699b39098d95751d4a5a62b52557a214950eeb39ae53af42569a992da858bb69b261ac1) (br 139 (k 7 14 0x24a566364669a9793f4be6abd42c5aa461a65dcfc8946d235ec145d97a51aac28e0a1772546c2ba92a30822b8daad648c725ec9235b61514f53b8c86da195285c945dcbca19531b5eb344957a17aa346e0a335056dae48d91b9791b31cbd4c982c3) (k 7 20 0x772ce43843abc57c15235e882d5d8748d6721cc120b1b1053052b57d2cbb618cd64829b65555252fc989dd7a434bd4c8779aabdb72f08759e5e9f25c1872f2ae0a0bd434cd57cbdb6335314d4db64a9c82cdc91a0a4c4cd10b66b267ec708517e54b352d8da72608abc953930c2bc992eca33267e26a325473f1ccf72f46c4fd375654f8d88cc6e5f23828c159c3055757cbe16d7)))
(br 112
(br 143
(k 8 18 0x1832f2ad0b1b6559862ac45a0adb30d5f5715e1566d986afab9fc6189ca64c1579dc88a373717630ea6cbe362655e98a1c579b631856abcae0cd4153d388fb6d2728dd2525255873b844a62af46d0e8f08f578cd88a3282a5c2fcad10e31986bb4b925325399f93915a9769c5c2e43d9554492eada692b2b65e4d6724bd399885d93a9595b2d11ebd60bfc3055a216bbad6a9abd110ad57a672f45cdb30d9a15f2506f57986832b57a1d4ad62862d560a30d93072360b39e8f71129699c1d2f46d8a535194452f46e6a177774dc9725f072d4166bd5d9a71742d1b9289907b5c98664c1c615071ed8a5cc44acaa2a090725e9a2a2a4d8cbb36c941dd3797c6e0a4952f46e5a9f)
(br 131
(br 102 (k 7 16 0x95579625a98a9910b4bcff9f94626d5e8d86190232a544095e61ad4a92c4b2465253145e1633f12f5199d1b1e8964c519414eb392466d8a3859868327eab91e145a525f552aa6546d0e2bc3d29d3255562ad08d8ba16978a345d0b146ff30e7e28e6645d4d48e36c9) (br 130 (k 7 14 0x12e604975793f5aa7cae89d57ce416a7d2229d14e8d4f885314a689ac298a27ef29d0c75d232929f672b91464f89f57932172813fd235a962d71ae5e54949672aa8b559b4c4fa5e13e6bad6979f89f57b0c3c95d1f5523693a6190a1746d5f4a4db49d49492ada7d5a8b330d8ac9) (br 134 (k 7 14 0x8f64c8352c85aa8af0f4579843aa4aa914633a36855691b126af6b851d2ca92151b4faf45895e518b136c8d24d5a15f2342cdb41b042353e235a51952556b149ea5228d2942e7e1ae4fa8d2354e664bd0b152ff69a36c927e419ae64a36c3) (k 8 17 0x2aaad324d70354aa8a5a9844a96b5d0a37f9b6a0d2c2628da296aa91712f53e4e8609346b704468cad296a710e227d712f66f791412ca6ebce155a5b5199c9292c628eb658e6ead3242bd2a4fd572f979b6a96d7247399e8a1d8c9ea7264d5d4b4ceba15e8d13fad8b39bab451af491a7e0faad305399bcf6aa27cad2e26bdb53946428eb652cadc8856e46da38cf69ac51825797209eb1aa6891b65125e859b75527e8da66c934cb11266db0417443a08cab9568c92e422d5a5cb14c34293935d551e4c912f45d0b6495e588936090b4bd72ad4a845d2d571473f0c935e5f3334c35e2ea6c6c35c9f9784fd2e1661abd7a27c4fd955310cb15dccd965aacbc619b74d26297c2d6b25))))
(br 127 (br 156 (k 5 12 0x9eaf2536aaa48a38cb341b57e5792e5896a8c8a35ca47054c4c1) (k 8 19 0x18acd2f52d4c425592132955f86d5d98b0d4d46b8d7ab8ad264da19a3b8ad53aae6b8b654d173f1729f952d34ccf61725d99b4d18a9aaf286a64a4a3c5361a5ca6ead4484d67ea3112992b44c95a6d27e399a653cad999eeee2f4b53353521a5a98a9aa642246d86ab6b62ec9d4d4cd2d4c521aad918b12e49d09da29325690b0d98cbc42e5a569192b57a8b8af17e5d9325889531546d70e61e90a5da9c2790a7725c6b8af2ed4e4bdfc4ece6ae90a5d92f7514e3b92f6b17a2aa95568ad2fcab648bd1b47d214ad315775786b0469a2e56c2346562a5b3d13d56e669dc3482a5ab926f5527685e152e2aa86d6d1226aa5db45b666b3a9ea5a8a94c346558ac2aeab2a6b3d5550b176a5cae9a1953166685a7697aaa15e69cbcbba2c34a2af4b92aa2568145d8a4ea1a5ecb58311)) (br 107 (br 139 (k 6 13 0xe642adf1b0fe2d864a7d166997649882a6a8525f6f20a9ece4f6494c525f654e5592f4bf3f25a88a249e8da2c55a5d8bb5e93a62a5ac1024cda3d983255691b5e93a9e8b52765b3127f23) (k 8 17 0x2a74353c535774c4c793c6998eaf3b21661a9e3da632b1114c4c1a7a33330a8ab6bf223332bd4fabc8c53d1e5f94f5dcaf9193f1b1579d82bd0d64d5bc7a9abbd5e176f23648cc321d7eb795e2ee61a471142d052464fc6e9f6715e409929a89689b0d4153521a82a169aa334d14d86a0aa2e4c32559a6a6aa2ddd1256cada731b2376f23777326cfaaea6aee9cb4cf613bc7a22648735bd1b214f631c343db145ecb4a59a70b30d825648696b254d66226cbf2ecaf21a96cce472f13392a7a4f51e5194d4a41e52a6294b6494b4b6b291cbc4990264a5f258685955756e4b3b18a4e8a334d929acbd2382864a8aaca6b2f0a94d97657c8e373f25e9192d304bd48e2225d3f48e0b37)) (br 95 (br 139 (k 7 13 0x98a4acd1f53d15266a72214a7ce4a98d88f4b56b4e49dcfc9fd8d2e24d462f7251532d69ab48d966494ad4bc82ce51b9f9252b5394452e4948d4b4bd415a69f0cd2f4c597a4a4295a6089ecfc2bd5d46334c54d49ec95058db245189698a872c55a4699a12d2318d6a28e0abb) (k 8 17 0x10b4d4ad21a85b042660a9a95a9ece4416569da1b2546c379466195e5da661665d9525193e6734c9fddc51a6669cec9c97656abcc3b3857ccca2a3286c6d4b1a6a6aee98e1d0e28d2d304568af4c93f3d94660c342bd3269947051831153cbc20b2b929466095a86a364ad5b2b696a24c148c56aaa4c52527f67556ca5972e4ad55bc8dbb7c345da7229cc16488f29ca39aa47192725d8c9a696d555714e4c39f89991c1421f16579871b97d5ca298286aae9ca0a8d8a59a698e1c60a365d9a76725a86a0ac79232727b458c3546566dd5e5f4f)) (k 8 17 0x548b28dcac9f2ec2250d2ad464c8bb4e58256d9c30cea4acb236c62b0cab339059c847a224caad7656d5c5695252d57ad886288da9ca9a4366291a1c0f2c31be562c8bd4149933576434c156a9cada3660a469892382cdc60986494b522cc164844b254626ac9b1825aee9dcfd5a41897a2461cfc43a224cacd2313d5eb05766989fc95053149fa6260a8c751b64a96628d8a5c8732e54ead18a61a0cd306fa786e3198643aed2e2c6a30b94e5464594e698da29ca25685ea8cd33dcfc5d856c95054b67e8924a8896f4bd4f4e6364bd1146d3969882ce67e132b52f576b3058e7e3cc953944546619254e427c457669a5c56864af4ad92a7a96cc53f17))))))
(br 130
(br 81
(k 8 18 0xbd1569791736cabbbb342acb9bbd148b84bc5cbf559626d8bd1ecdb17e6e91eab66d8c839170b14fc1d725f8db27d8f4f0c725db64993e858499325eb365e7319a41a2e5d866c1c66a571f45db627ca7589f463d778391e5398e8f93e558a1aab4f23c9f47cc78590723ca797a1c47d8b4f98e5f94e95a724dd1f19317669393e91f43cec438fe4792e53866a8b079789cb1e769b1ba5993731cdb9c93731d3e42d062f60eaf05b4cd53d4564cbcf64f90e2c5262fcb527e4bac6762733f1399f976b7cbc50d779faae4d51950d6f979ec8ca5d56d725644ac286aaa978d34d6724e57736cb14b99761c95a96d755c8caca4d9a694a6b399f899a7c9bb1e5d9a68fa6697b16b9a1c17a3ba1c8b998c52a5334f9414de2e5be5f9b72c9ca5e25e96a734b14b1fe6e97aed3f831724fd924cd3e7b18a5c97adb1ae9ca4e0eff)
(br 141 (k 8 17 0x177538fe7e3797e57b5cbb2c414f91af43dcfdae2f48f57cbc93091a7ebd978bd3029cc8dae4bd729f13e314bb34dae26a69b5d6266c5c9ba0e979454fc4f9425898e4bd4e5fc8dae3362ec9246869ba13d2b2468f9666eb1c9fa2ea714f97a2e8fafc4484d93f774be7e13f775654f91b5d0a18e6b97e97a2e36cfcbbab6891554368a45d57aca9f2314e5798eb34c923126af1bc9cd3d6f2d73f0c91cd3e8f95e9913e57864a7cd71bc37926af5bd3f3392491926648de4e50e639ae531520cebb53d6346a325d15924cc948d4f4f8dec7a7eb7a3e851ae9c9c60e14f97a2ebf0bf53d0ab7a72278e63fb5c278deb794e9fc1d1f17745e7e8fb1cf619b5d917b193faaa568d15e599fc4f9aec1a5e9b22e97a3f3527e97c648b917c1d0d1ec3) (br 131 (br 100 (k 6 16 0x8ba5e53cfd332ec13f192a49fb149b20c8713f4dd2f338baa727e8ba3d766d96d544c5998b52a49d2c5a6ff1a663b5c8f89f55d6f31e6e27d6fa1a5e29c8f29ec735e7ec3) (br 109 (k 6 11 0x272b9344cd0468ceb94fa2c730b5314ff9c89f952aab0ca752cd14193e971424f97a11a3d93a9f4e572c7) (br 97 (k 8 16 0xff23d1f29e91a6e27e3ec70b1d66a637ad667cb8a7cac9ff391fe3793f631197fab249b5d674bcfc479234bcff9c8a1ce49626f634e48f41862a8685a3f632733f4fabc6388bcfc9f47eb231e9f47d2f888315324dcfc4fd634f8c55794f3747c4f9372f7f8aba72ff63d2d2bd2f5be4613e8fd648fa5f1104dcfc8ba737b4f9aeff15e97adf232489f12c2bd8a8cbfca609f5c95e5096a4ca345ad444f9424cb144caa4ba0a99bac6abbfd6f47d2f1197fa5eb5cfd0a4fd2f26c88ab24dd0c4712f7fc651ebb) (k 8 15 0x12a5a9422d4a14d8a154a3247aec9d0933889bace8ba3e97a7e675db14628adaceb1a7e8caecce3dae49fb5c56d734cd4b4fd76a7091b1c9734cb56b9764d8dd234855c8c7ad70b48d9a2329ca0cb95549927c4c9524daeca712e2a936d7132d37fac43fd23579265398e25e49b4cc7067498deaf6b8184a992685d2ce254abc1373358c532a4b324d5e6729e4d9aec74f82a499438ba428a94654e6b88ccfc8b47bfd171197f95f2304fcce3691e42a34797fa7d76bd)))) (br 136 (k 7 16 0x2147b23e5f98e8b9aec317286ac4db2562e49ad8525344acd563e4ccafa798e4ad436b95753d438bd34254a94b8974c9124acff47d3334c893de1425d576994eb78bd1565db14b9176d199a963fd4f30ccd979552e4c51c66e2ed2f34dae1ae6698a5caee2f5b15ea7a6e5397e63a2eb325e8b97663a672323e6684fc7d5e53866a724ed1eaf29e5e2726699262b1cbb34e2edd) (br 146 (k 7 13 0x23e9b8a96392b4f9365cd8c6491f4dc6397666c5ec69923e39a966395e4d8c96684dcfc7352d3312e599bac742cec5fa2f5918658d652876f22f5108b2bd566498643126619467e2569dcfd2ed702c676c7669724ed861579dcfd0b6b93927c9fb5cd38b88b4ccd397a3e7b13536d8e579366189fb0d3b8f93b27ca79784fd8d5921d3b8b8639ed170933247fb7aca54cc94d6a33f25dae8f) (k 8 20 0x7fb34a699a32d25552544d8d76698ec50d79f8a97fc34539ae8b89da9e66d353914268d84da45ca69b6ee535392886bcfeb629b49272a719b5b44917598af6e86899a44d343fccd34caf5388b3b88b2bcd36ba2f3f14e5f93f2ed8666a9e2bd3f6bc8cb34c8538ee43bfc5eabd171a657976d71a24fd5b448a1344da30ccd53cd791966992e8abbfc5b45c2ac936b9367f9728b0bd218b639abc579365c98656cad91eabcfd6f7f9aebb34c4fd237fa765ccccce1a631533395c429d679f8afab8a6a6effa59a72b08b9f95e91b5ce223c5b45c3344f4e5ae29dfe5ca2c7f8bf2c5ae5cb4c7f99a5ccccf613e8b84cb5c9b3fcb945cfc5bc5391e2baaf3f7f9aebb1fea7a765cccd0b2f))))))
(br 134
(br 127 (br 96 (k 6 13 0x21539559865e99c58a9a5916a4292a29d3324cd35e986d708d20e9b42d462ab399f84aa6e6626da6c912a35d755e85e9624ca54fa2088d4285794e51af4ab264c94468a98aec8589569ab4c5) (br 136 (k 6 11 0x589b73342d4516522666a7a9685a5f5b1a6a8b5a11ac599a16234c995aab4d17a5899a9c85d95262d2ca5a8ad397a9a94a7a17653b2499334a9ac462af66707) (k 8 17 0x2a49b34d1942c234c9a69b453992891755e8b5649633128a4fd5b4c6da2be1662a64459ae999a67b27eab8995da66850aa90f2fad869d35771ed2325d57bf836b4c974a8974194ead0d32ce6b8be53cfe5e1934d26512c286ba9253cbe624ba8c8597d5481b6eac28eaaacfc69a334d16a56cc59210baccfc2656a5690b315882ec7d5190a56cfe53392729685895552d635ed656b0ac98763554d734d7a64d4c556b2bead69916f5e98a5d9866b932595929cd346452d5cec656dae2b585c6a73299f89c95a4fabca327ebb11a6498a548bd2b539324d7859652354d326334b10e26cbb21d9249962d39785aaa254aec23652c519b4a55365d894d94b2eda662952bd09b2a4c55ea645b5465d8a321cbb699522ed5b62b244d9a6a89525b5a929ea4e55811a652b19985e9936f61c54aa262ccc1dcd74cd7a64d5e4707))) (k 8 15 0x1a72f9fa9a6092f83b5c4be0e6b98ec312f41d9a9d8c56b82debba78b3a9ebb578a74fc1c64982958a6c6dae5797f3f1ae83cbd872310eab8af13158d4557af4cd3249f93fb1992c3838579932f59c9721d7e52d23064a65652f59a4e5873f59c4fd6f64d5d8e246559935712d2f69664a5261c1c55cab5789f325a72f6bc2c2ad5e3f856a733b33523157452b6bba46d7978cd30d7e59c5e9635710b91982a68e23254db68c9adb5c618956bafe9e15f0b48d4f30d8e2de4193ea596327d525daf48592697b5ccd19ac92862f66393e91d3d7697b0e0f1108ca9c85d5d5e25ecd21c91a9e94b0e0edb))
(br 110 (k 7 15 0x15f2f48c4d52e8399b1709b29c41d2f3052aaf5d9074192f95b0c9315e83a2e31d2513a5997258e6a929c48523d869f1a663c2c6394e06fa7cbc97a4d2358d5e15f2f4d883a7c8f47cb129c224b94f94ec705546a4a2558a9aabc53c6d8630c5196669892a7d35579871f55d2f45e76bd04ed1a9aac4c317699cbd5e538182bb61a5c9f8baac10a60aed1b619174bc28d2a92c1d9ac9) (br 136 (br 102 (k 7 16 0x45c37c1ca723d2f2bd1f569454f5654d4c55067295b6c569066288d42d562a29aa16aba6aee2674d56cf683bfca8a9a428971c53d2b46d534b39a897cb54192ac4ad8f68388b9fe57a3e9712a62a4b0748d763144b57695b88953152d49656504c59cb0c6ba6a929354957695af41232c8a1e44a196422188829512a652b565247459e8411666a166ad41ec226685c1e4ac9) (br 98 (k 8 17 0x934dcab1454960eadcbc5166f232473b5792331d1741d7207196a24699ec5490ab7a9e6395e4f977070e66395e5dc8daebd08d4bd76578a32bcbba698222ecaa52a5d153527a4ae5aaa96d2894b34cbb2f8da34cf74d16ba29935ae7a3dd6c5c9ae5793747d4b25aa5a9a8fded7652d3d99c1d3e2824e91aaaa5cab2b7350bb2ad2f4d05da7cd12568a8941cc14c9454cd4d28c569766b8bb4fc1d7aff1ae9c9060978b94d7fa569789ba869f4be0e6712eb190c7f89f83cb57614d55e3e97a591f2cc6bafe3627d394952f106d2a562ec83d8c834ad1a9c9c55ec312363a5e8ba0e4b97e182a30a32ad5a5fd5c95ccdfe61b6c41c8dc8dae2ed860823ec1c7b515fec9) (k 8 16 0xbf34c27d2f2fd555c95e305fedb2acac8aaa369e4da767fac426e6bd154f3fd592e6aa297075e46f60eaaae46d2ccc1b6945556c248cb3182598ab6d1aea790b535fe5cd54608b95c6aabca555a29ed74dd0745da20649af072ccc1b6aa21c72a951376b9514de9e7fd541c4851960e31caf919664a832a6c8d344d360d167abd14d589fe599554f4619aead9ec554d15e572a2a2447d45579868b972b35ecd44ecb1aaa95af4ab2764fa6695ac6db5c82ab4d3057b1f12b3057b2f09f58d0b5ec1d5e41c2f5824fa0f2f42c266ad60a9a4be0ec92adae182bb152af6185552b0b57a55962af17a95aaa58ae495b0d3b25))) (k 8 17 0x16ad2aaaa2aca8b9b64ce46a0c1cc146c3fcaf2e4bb324c327e51b5e5e1b664a8e728dcd42f5455960e609ae30cd78ba769aa5e0aacbd6545c4fc96c1d357b070d75f57ac12ca9789da636560ac5357f88327d2b6dcb46ba0e1865daf4c926a5d8214a945cfc7334cbb5eb5e2e45d074bdb72522e6b8a4c5c5762edb3fe7211eb513a9995f3529ab08f628d0b551766ba772d97831cbb112a364c5c97b6e4a1630b48c5890eff272db0ff4bd23aa8ff6b8a6bfd2f48d76bd24613f28d2a5ac5d2f48e9a2ef1742e4ac9839458db345e9b6648db3fc7faf4c95188d1ae7faf47f9ae92b260e514cd8d982c5)))))))
(br 141
(br 130
(br 97 (br 87 (k 6 14 0x2572f2fc4fc7c959225d93e43849d14e109d4f21ca79788d0fa7f0b6a721c9f6397e991525449997a7e5f99c2ccee1de5e4394e2bec7cfd8e5fa3c4dda2122aa9776b50c70e0e9286a7f07) (br 99 (k 8 16 0x9cd3c4ad414e44faf95b55cafe3d1e1ec8713c8fa78a54fc5c2b26ba7eb63791eb5aceb1aae4a4cd5052d4e69f071455dd6d564490853f9065d0fe4690e4d8fc429c50710a6faf89b1be9e48d8f4fcdc9486baaa64a57592aa465aebfa567d19219c5d0a29ec95c4bbabf5513eafcad520de4fb47373258f41c8f5d85dae2a7c8d254ad9a2aa5ca1a66d66722caa7dddbf69d8f2b2b2d7e973f095976be2c75fc7991239074fd3ed3a9e1924d6c65d2b24db2fa7152cbaa2afd3ed71f) (br 131 (k 6 15 0x167170ce27a7c4f94ea911e4fa468baf448d4396a4a19e730d14113d3e6bb444f992479aeb5cfc17a68ae28687c6499c4f4fa7e8f89f47d0e4fcc945d1e4fdaebb027cfd4e43a3e5b) (k 8 16 0x16f0da215662a5359199c33b8e2b1433850a2cd23294e1398dc48b06a0a56529fc53569325129fa4652aec4f27e9787f21cbb8b84aa3e5611ebb2e44d91ea56888f4d437a253f27f232957a2a280ad49f91e4dac49faee1a1cc9923d3ed71592a4ace0459e7d6d3f825adacf9fccf99c4f4f8675dd5747827a7cc92ed399f89ca5685b793f6687f23c2f64613e2f3f2b691a7f0d27dae151b3abe27aae9fd149a936a8a324fb5e5ea70ceab94d13fb3b0eabd1419c9fb3aaee1979674ad574fe9e0a92ccff810dc53e726493f3f1668f19a26a9cc8c7b2cf0230270a14d52246e2cd1e738b88f16c5a9fc9f6bafc2cd0e4dc4715c7f4fc8713d3f1f)))) (br 139 (br 112 (k 7 15 0x9f912a322c4b246598b39f9ec2ccbe6486e258e69311228c64a9ebf2ee7e58c319ccbb59862a8c8b32459992d32ec8552a7c628b32733f08c372ec7358d7e771665490a4e57e25976398b3296c67f0bb448bb598892c43d9aa5d932b3163235fa1c0f75b2cd3f5fa3c5c99218539629624793f2257e295762ec8391b5c649664f91e2c48f6b9a707) (k 8 18 0x4b48d2145fa7ebd29234ca95e8c71dca72827f0859aaf646a8669949406be8387b60c9351a7c8f1525da82bbcfc3d93f4f91f2f52d146389f50c8d1bc4f9fcd3272c729aada469fafd734f0a3479760bec52ee9f8a9a7ac434962c92f58e49854e2c478de7325e8726a92a823990f7712b5e86964d654e4052b324d53157ecd123538a725ebb25ea790e3fa8c8f5283db14b92d56f23c851a645ade4d48d34ce6bd4f93512fa89c4d350c3d9359fa0e2d54b6d1464faf6a189f69d3c31d6f46d8d6224a9a9c4630e231d0c7f16a5897ad331592d7)) (br 151 (k 8 16 0xb9166bba56e12466e96221c772c4cd385322649321c9f3383999a43ddd57518bba1d1eaf17a2b691d1d5716686a1dc255ca6a1e8a5b4ada4639b84534bdc3a1f660b370d9d4755cbd4ae9e1c34755d4f21d7259c932c55ebf19a57a9c3985191ea5c1b3629c95a7e5beeea7ac49a89f95a1ae113e5f9365156d9faf44d842b4c30a2d3ea53d83d9162795e39a7c961399f8ce279ecae27ebd294e134c2c50a9c89e39a7cbb3189a8ee9f29cadaee64a24589934d14e5d95ea53788510a5d98c539a25f9ec4d4e69ca7e462f48b27c91a9a33c350ed7) (k 8 17 0xa3324c717c639bc66c7c8f514a72fc83b845fb5c17539639c2539af350c72ec9cd3d9a5397e6bc34a394e1524eb1e7e9ba0e21c9fc1ca731c9fafd72292b3a569f98e5fae69e51ca928f2b60d771766986e25cfc86b06bbc1c59e7ec1afdc210742e7d3f27e27e3c1ec5f1b58e279463f1dc839cca694a0f72b5ee7f6f27e3bce43b89aa56a522507c1d2dae31d3f57a7c2734770a8ab588b66a9e14eb5ae459ad686b860e29d3f9b95e932928684fd4b456383d94a4389e5e8de58b1ec76693f50cb906f63926cda7883a7ebd2c55e70829d8e2f89e3f9773f1bc564e63f9070f73f64c73bba7c215814fd3c1cd394fabdae514669c2a795f3f0e65db5d7f23))))
(br 128
(br 106 (k 7 11 0x516be4aa86a52e4a2b0c5465e9fa86cd2be3fd8c46a9e2f4ad294b52edc24897226270965a330eb78cf7761a7c385664665610eabb861a262cd30c6190a5c9fc6697261a34ad86f2166291b8455e625cb4e2e4351752e8e05f7099a5cc5d231398bd3e7ebf) (k 8 15 0x34497c348698ec107533525a6a8216546a864c541548d7255a73d1512a4d36b98666c34dd16abe8cd35d5227e60b5cb969c957a2a4cd2f54b171ae97847a5545669ba13a66aea6ea1a96a5497a144be1a9b9a3555e83aa5abd2b53e45d4b111255250d6b8d76689ea82c727e9e9897e2f54d5150d14334a825491acd0a98699a6eb0c929439ea962e10dafaa31727aa2a1ad74665e2f52b1af0d37622c92464f89fabd6716a57cad45123438b399c871dcf66194557c3486cb45fa5a9f97a6e0af2ec28af65ea3a470d2952d2d5256b8b5254bf17a4a8a32ed4a568ad4fd7f2512a5a8854fe4acd0a9254b34fd9a4fd146197624ab310b3129f3f48d7f0d17648ca592a8a30cbf28cbb86b5e2ee1))
(br 140 (k 8 15 0x30297b5c6bd153113e5793f57c4f67f4741e8a4353598c8c9198626acd2af0d13e3daae6190f6d4c65e11e60cbd5e23c5dd3186a7a96cbc9aa7a968892968e9f13a5093ec348dae21c9aa5a62a7c619824fabe3e48d0d83b8426a86cc4e197abe29a60a465298a66b5e8e13e5fd1d2357d8e314e14c45e9c261d144ad8697b363f11049b868e9199a61a620eeb327451d77709725dd8698a7c599625e93a9893e878f82db4770aae09f59b84894396d5c96d61a62bf978c32632f58d4e4a50d48e0ed5) (br 146 (k 6 11 0xa3a7e27e57b5d0770c8cd50bd26a319a6b16ba8a4c535262c96695933498afc4d51e5fac586335aa28eb34c53f246989829fafc9fc1c91a5628cb19fb5dc317) (br 148 (k 6 10 0x4f97f1731c958add14a6dd42fd8670b162f3d05faf62e6b8e14c4c38fcd4384bd1869cb162e45e5f2d29e98a3e978c748d5edd1454b53d27b311454f662a78b898cd63ed5) (br 112 (k 8 18 0x27b351354b65e91abc8f098cbd479aafc62a5a4bcc39ab5c4a946b0a625d9322f495569525c8569733512a9acf4529aa9acb4528bf59b153e254a5262cd4793d2e45194b2d27a9ca4696a6ac56bc5c4d53f3068e2eca31354b5124b5355994f98a7e9f8b94f4fe4627aa7976b7acd3126a9ed6c61cfc0f69f2a57a569626089f3058a26ca927d86304b15189b264a9314a32b45f5db5e5e4fcc113fa3aae3262e6b97c326629e843aec9f35c98982c99793f4b531acabe5c69a1832fa38d751e6a4bd4735e474912329a91d2511978c148e2e45d3525e91d267e955f89192b3b96743aaf2f0c19793eabb5d5e5256d33453d6f9ea8723535474ce0f0d) (br 136 (br 106 (k 5 8 0x2b6a8cbd6f21b5f13d4c54a4f531618b15ca7c5c9234359a10dafab71753e62bf26b1f) (br 100 (k 6 12 0x14ac30c348d9a98b1c619314fcdc4356f6199a98a9ca2a9f2f13f1f10d6695b98afc14a36a46a6b15318b98e515319a84be733534ca98692f48d9ad7) (k 8 18 0x2cd9a5c8a72a5af17068a2453cc4c16ba3e4c4b35fcbc1bd8e6b8d75fa5f23166519ba6090d4394191abc59936478de3f847c5c6f53a6e4ad39978dd8f85e90f2f0e29ac7cc15792b0379c91f1747d7e29cb917e4aaa44da9a3db15aec30a72fca96b9362559a1549521d235785fc34869a29527486cd43e92a68a1acd25e8f95edd3158699186334c35f84388b24498cad7b2f57a4c6ba5e4a8de5f8919ae57a34bf628918da59b0c9b13152e6ab929e4392f4ad239b98eaf12d4d5123686da692f9890d2be46d75ea7c4a8af26dba628978f62a4af4f98691b5ca7246c713e63c7c4f9a65498b175ea94254959a3555e94a11f1747b10e6259af4a59a8689d4850af68a9463a3e57cd59a29a9892f34d825ee46d72fcc70d34d5ae25e4aa352d4d5864d59b178691747dbab1))) (k 8 16 0x1755142553d21cbfa8af66049faee6a27c872eda62ed8a21d0754b5c544d14c66aa1952cd1318397e6b8b8a5487334bf8b9234ae8e4e53113faca8a98c8e9a35d5f2fc5fcfc3152a6697f1724695d1d7a2bea697b179789fb5c5452ab395f4fca6d6e5e4c67a16cb5669314fc9923d7f179ab0c4b531a8a864b53154a6a4d84b6ca5ad453513ed32a423dae5397e4fc8f6388f5db0c9126a549355eb362eb11313360e5f8c54c5ae18a50ca9315873948c35d853a96b31152cd8b8a298b3905fb356f35eb323a38c0a726689ea3d871751e6a4c462b5c314c1618d34d4c56b8a4a733566c5e5ec924651d63618bf14e6184fd4ea4a457f318b8c326287a79362fd9a4c5233360ed5))))))))
(br 150
(br 128
(br 99 (k 6 9 0x1ae9b9870b02fd7b474fe170d098b0e6e51d37859379989f6dc4430cdb88a164de4b050c14d69f23) (k 8 20 0x16382a326da47252b4c1166d9ad29f9726085a8dae14150b49511294dd2b4c1578af6185994a60c450b27f25a2857d5c82a22a721e76186829b6af27d232ed4ba7cbc4ba8e578b2b74894c4ad14e4a96ac117a618bd9fcd42b46d1ee5ee18682ee7e368f661cbe0a1ba60d5495415532ed334bc4ee622aa4aaf49d30dba60c345ed6fcba9e21697c396352ece1534ba3cac4b8b3ab4bd60a62db0a534cbb30cbda68bd34dbb3588897ad450ca551af45ec4427f571dd4729d7ac18c860c350591bfc1655d6562f4cd6d94d3766aff8885ebfe0a92cdc3fe7e535769995e61a0a8583848f44a4698af4cd2947b8890d1ec8ccfe4a435194954624a91a16bd14b5ec3582d7))
(br 130
(br 106
(k 8 18 0x1234943770ac6a2a9e9d92566cfc12e5763d2f27c6f9fb0c58d66ad84fd8c5f9fa465355729a4fb4ca4a733fa78a4ae53da28a334d3f9d82c52e53a8c5b6933f2ed9a13d9ca926d93e91cfcbb61c5c5d851e92a0c5e7e3854536ca3a4b3f27e47a5ec34f8cd384a3d3d45a689f91c7c4b93e45d7636ec622ed3a78b3244a7246bb6693f4ce7622e86aec5dcfd870712f152a8cce1a29d6d8882ce9ed1d2f58576699870d2b261d2413e5897349315764b9871f1575ed375d84ba3e3faeda71712edb8385aec69ca8eb9a7b49292a3a730d4ae7e14962aa317a68a2aed3f4ce46ff)
(br 131 (br 109 (k 6 13 0xc327f453fca785469f1742d4352ede293174967e28c977fd8c9f8a5b19fe61a7c66986a793f9d9ff39125cfa96b78a323ca7ab92542c8f9f8d12cd2f47) (br 97 (k 7 15 0x1495856d23d634e4d73443791e8f93e48ef6c72722cf6328739126529fe9f35d2f3f25e7f84b9bc6b21c859528312d431fe6718e599d6c610b4b8e654a3f6331d3e4fca59c93947abc4698a548864bd366393f50d1ebb) (br 82 (k 7 17 0x1ae4bb4c9b27cb322e85a468f831a5c794fb1ca704893e6b97761216a49a6bdd3442e929ece62e1065dd854d8f9595264a344314a9b1aaebd9a71713e57b1e22a318e539ae4cca94f9063f27231dae0f2c74ccb34f90618f393443f98a46a7c66a0c63b5d46490d748c9f638ff45c931578ba873b27666a8b0b5194c6397a254c2b88a248a2227c8335caf689425d23e928c788a2e8f) (k 8 15 0x51d235da7e9ec5c9f9766bc35492b24bdfe45c46acaffb19332676322cc727685d2d3e10e7fa8c51a7ca734e8e1634f90b23d5f5d1235796a4f984cd52dae2222ebfcd7334a35daf42a5fe97b064f9269da1614b25edad74ec5ebfc4ea72b91259ca8e6b9493ab34e24e4b8ab68335c9f1f851b5c9b1373b3fcb9272cd248d719b4f1ae57ceca897669bfca635c9b4e4a92c6cd25e9fcec66bfcf64ecaf3fc45dae9d9fe66a34631fea924a334a1496929b0bd27cd12ee1b4342d1eb1)))) (br 136 (k 8 20 0x18663c356d584d149469a66a5d6c2bd8a4492a31c6d689375664b4d0a751e5e8b98eb30d74e48b51d2fab98e99c8c4a89f10e2553ec72bc459529a97ab48bb2f52a9ebfc2f5fe55d698be4d2f5289f2ecd74bca72feb64d4c736c52de431d4b6129e4f98e57b4525a68af3fc629525ca4ae10bb6b96134cbb7f95ea5449172fcc759a8cad8c79187d494953469a0bd5cbfcc745d5b5346dacd465d29a3f897d5d4745e46ad91659937999a62cd8e35cbf1b6b3225466722e45e9e12e7f17ca72feae146a5535fe9784f97eabc5d4750c56ca56ba8b2f3fda62da86a7aff998a522f532cd4d14f52966a6adf2b59c52a9a5fd5d234cc528de5f93e48d7b47639ec68a4a494d14489522497a2e41b454a45d6622f4750cbf34d2f52d33ada9a8f) (br 146 (br 61 (k 5 10 0x85952708a6ced5b55d47172b2b69729dd1c629a6a18d750549709415a6db3f4bd1f) (k 8 20 0x16313e8f97e57d645891755d2fa0cec27d2f4fca78b97ee10955292ed71866b855e2ea3a5f0b50cd31a7619d8a5708e135cc8af34119a5ea1aa8d86da1c31751d1faca3cb686267e97ced6d56682408b50a58b95e979aea3708cd35ea23519a9d853c5cbf70852a7d0d31c956b8cd35ce128270ac33b5651e3f11e5c92f58e82409412069223ec222e57a5e6b91e86d8549505c2a88c5434b08ca5cd0579546da26f5b48eb24910b35ec650d865854126e8fd8dc22aea9ab71748d3352d4747d37ac89f9a71721d5751caf4dd2f35e765313b17ad758e82ac90b50e92408d3b0aa22bca530cb911eb5709744b8e136d66448d730c5ab851e671b66b97261ab2b69599d8cd2b73943549564525595a91258a3dc271)) (k 7 19 0x4fd572ec08152d85374fcdb5c9854fd8a17262b84d704fae49552a7effa4a7b3951c5d290cd245626d966ad8a393b94a733f28eb31af5b97c34b4976a3c7c8b85e49a9fe85d262ea39cd341fe85cfd2f56e1a6bd0d23)))))
(br 136
(br 99
(k 8 16 0x17b5729e5f8cd5893146d1c1628fc78debf8ff0714116698ac48da3a6e8717e57a9e8394f50ca958c8c48a6a9292a4e9355c96f1d54f4d59a4d4c52a5570bb37dbc2a5ae66a3c44a46bf5ec5c1c53534d5a4c49b262d714698cdc989525dc5d23152a5a2e5dc1d7a9f22e9ba0e0831741d1e439432a69e578d32a53e9186f21caf0511e68e9ba0e9f15266c5d235ea942fc6b8da4da3c52d5d5ea7c2c46d478dea5a3898af47f9b86b99b0d2ce66af53783c2c8ba9a11e91a9e5793e4f28ea7a2e9b9cca9112bb5e84f49547a9e4fd1c58c5ca7a8627d4f2f677078693542d675643da2e874f5ba0df4f0678b976419fc1588241a0e8f2bd9a23d0b2629f4ac5653b6e96660a633753e96c30de3055e2b53e2de8f1fc9cd3c4e57248a1a989869f838cd1fcc323c5ca569da622e5874f2fe2edb)
(br 107
(k 8 15 0xaf18a5c95a294bb4cd2a14a54b149395852d8cd38ba1a14aa6a0ec52e53eff037a5e47b453545c9f569524953510748d7660a561a34424d4657aa51766ac445d165493e9a98a2b4ad8f691b14c186b841c47b629234bcc586b0c978c19189f4ed3348d0b41ca9a164f9562ae672f12f558734bd275757883cbc4fa82a9a5e60ccd163fc5f2bc8f4d44aa4a9aac44794a3c92a58d64a7a467f95f3d334294c1a9852da55b33507b7923306af2f5d86b15b4494a152934ccaf26e0e26d832f08f4c5525c8f65293e871764f95e9aac43dafda6bd)
(br 139 (br 105 (k 6 8 0xb1b797f3117eb914a5ca0ebd25e4f8c5a76ad2f57ee113e5d8bb3745eae4c1588a9a6ebb9e85f2e57eff) (br 93 (br 177 (k 6 10 0x4ba0e8f5bc6f0c32c52f4f06297a86a56ea5a46f20e8f3056241cc5534a566ab2ff12a6e9623feb29f) (k 8 18 0x23d072fc708315574f19b3754dfe28d0e23d869729e3f93e564cd7f99cbf86ea3d2e25c87a7a5e2348753cab2c57e2fd4f2c460a9a98dec9894abf982a6d4dff571860ff4f8394e3351e4f97e29c9f708a6d3cbad1d534dcb6ac2a9d5d3d7f8ff27cbf53d852952598a5fcf1fe3f89bbfcce29c58afc98a7a3f97effabf0cbf8de097abac4cd4f5fe12e83b3483dd53da793d4f94f1bc873fcab27cb15fa5fb70bf2629ebfeae5ed6b60cc1ab79b74c4a6f6b597b56f37b748c91ea49eaa2bfb2ecdb06c5ce69e55e561754f6d6c1aa2b4d3d5b9ba5fab05598697a78de1bb4f4f8bab074f1294d69ea6aa33754dfe53d2354d5b1fd7e0e14b8ff4f183bdaa63fbfc7f95658afd2fabe4c4b898ac29bded534acbdaa695a3c7f7f93e2c57e97e1c384c34f8c3538e130d2e1566a986b0962971bca7146a3a9aa9a7dff6f)) (k 8 16 0x1c2971fca6967a38a55a4c19bbfc262db3852e106973f85ca5c609fdfe384ff47d3c629566897aac962314b1354bd7fa7c0a39d8becd5fcd130d2e304254b9bd8bd2e456a31cc41b0dfe18630d1e36ce130c9e97272bf986ff2fe87a78589d458ab4ba98aa35fa5e0a548a5641a5cad1c2559fe6a9644acad4babb612d2a6ab735374fe182ff29d2f2fc5f9fe9745d5c559866e92b1c2669725886f2c54a3c9a29719a609c283a3c23ec6a71726897a58a7d476f))) (br 95 (k 6 13 0x2327121b6d29c628be6697a6d93334cf74d14e3b9b65485f5ea1b310a78692a2e5b6c115b44a6a2fa1a6d8388be4aa4b570e2929dd5b146999a76751d661c30d266db60857ccc86aee472f) (br 131 (k 8 19 0xa742c4a8ca5294f4ed31aaafe50d4fb1abc9195f3310b4652a52a4a97975b896353d31aaa8c51dfea198697a46bb12f234d57fa62d305194e4be4a5dac59a4ec5ec2d5e2bca3087a3a5e57aec45a9c5710e4bd294ed5e69c2c2ecea53aca116bb4aac5fe15e69af5260ff5d952bd15ec54f8c102c5fe4bdec8b1de8ea193e0b6ff97a46bb2665d93e98accd36a89dca48f53c29ebf9fe54dec9fa3a46bb4bd6f61c348692a4ed312e56f33457a62bb5e89ba0d4727c66a5e58aed86d11437fab6c7a9e9b8a71a29f1467fa58a5a9cc3b794f18262bfc7fa7ca59ff6f30d2e4ecc322c2f48f518c5304b14b986ff5bcaaac647d3c7f9feaedb) (br 127 (k 8 17 0x9ba5e4794eababcd3053254c19ba5ebb5bccd08cdc49dd54bbab8ee5545daab4f4653da397f5552f53d74669434ed2faed9c588a5669aa5d93b0629646f52963852c637a66a592661d345794e5898261b752a2deacace9ea96c52c4d530cbb4f8a3147332ec538ee52ccd9babc8f5ecac3d92b574adb495314f2b98aa45d97a3159a568c334cf64785191e54d5b4b5d44a97acda68bd17b19554892ce978a566b16d22669f0a54a8ee5c90258b341474b4f902c530cd32ae69a66146954be96bd6ecd4335594b96d1aaa73269560855535a5adebd156c5162cd30dba2ae57af4d314ea2aecc398c3462986156c518a53a334d2bc53b54b130d2e3d84ae5d4f55d6717c2b4d54ba73372e58255c5c98652d575ecde62db) (k 7 16 0x17132686d2c1babd304a31666734491b6d35aa8db54e722aca52c4c130d7617a8723493294db56d5c70a8a9d8599c4dd27670d6d23ab8dd294b15bda628b7f99d9c21c61aed7a589b6a717a6194b34ccdb853b53ea6b39b65166b37)))))))
(br 112
(br 146 (k 7 12 0x12f1579da5f0d27297a46a0d1c2f52b9d8bd315475649fc8cb0ab32f86b5c978d7abc2c4c4a9e4d5bb18bbab931698b14bccd625499f8b5224912f4a52b635e7ea31635867eadb54596c62fc97a2b0633174dd1f) (br 134 (k 8 17 0x56bfd4f51ca4ac2292538d44926a5d2fea39c4519f851b5d17ad95551cbf598da35cf6919232cc6baaea3a2f5b112288f694a9d5b2f2a2a489d4a5695c44693b4997a86136568ca6d8ee8d2742932f579aea5af68a0eeff51d2f25f1715a518f6d762b04a492353866a7b3f1874f1fca7a1c4ba3c29d22958a75d95abf1315d9a62fd3d9fa7e2e16dc590e61a9e9dafe5e34c97ccc9715942d125f1526d1ec5697a62cfc45d3f4ad765fcc451962244b153b045fc8dfed5) (k 8 14 0x6d897a1aaeff1ff471312cd6a4e94a62c5c8b916d717aa599a2d46d0b52c51e4eacca526a5556529569c4965294b9b0af6da6293f112bd1b4a51eca5b6dff2f05192eb54be2e2bc9745db62bca7275662ec7745c61976d725e6babc5a94aa75eb0427253a7cbd9da5625e161fc8f12e5dcfc95976bf176ad8b14f67e9f8b8bf29ca53053b97851cbb20d2f172f49aa2e98a5e9f8f8b929c4f54554d3bb493d5172698a7f1727f350a75da2f2b0bb44a629f94660af5fed5)))
(br 110 (k 6 11 0x5ebfd2f18297c2cc745c98d94a4a2e810bd7fa1612f5ebfcc751d6430ca3cbd39305fe638c185a2f2906693f397f9868b98f35) (br 146 (k 6 14 0x565895255134cc55ec5d2f0d726d5a6696a5eacb0b13e5f95e97b6c61a7e334c38ba5ed52c241d17a68bdc490245d6d589174eeca45db620e51cfd2b1726199b1742daa22f3b2ecd797c6541) (br 134 (br 106 (k 8 17 0x262c309b4fe7648cbb66894cfd870709f8875dc1d9a61cbc5f962b8858ea2bb2b6a31633f27e5fcc4a896298d3d9a4fcd39d8433053158535262bb61c5c5d9a6999951a56d5652e3688ba8c5198a5fdbcd34ccf62a2b531427cc5a58acac5512caa8ab34b5be8e2df478baec2a34753d5952d77572868bb4d33838a34cc51af456a735734cbf13e45a2e95a66bb30e622445d922669498bac56116a589a662cec66ab248ac244af45d9865e50b30e7295cc67e2eca49495a72a910e2b69a453adaa4cc5822ed3f4ce46ff) (br 154 (k 4 7 0xb0cfdfe6dce42c33f7fa472f15b97a86ad) (k 8 17 0x1074e4ff2752f2b413e53bfcaf8389dc1d174792345d823052397ad5550a8aaaff58d3b838915b551525825455a95091a77715a4b8c6491a2f612e2b0a766da2f898382177183ab653cc55a654b51fe35caf31e1691dc5821ff7130420e91bfcc335ccd5b6e34997af436d61b69575e81d563079889193f56e1731a187fa2e85c1c52d3b2adfe85d5d438c8ff4ee5f6508d595550bb1777538923594ba9516b9fab645d55a7a962de9b2a4c56268e296ff97a765ee466daf60e0b8963075a5317faf4ab25edb42d463fcab36d0b568751a18395aaa942952d67359276978bd9f95618b3f0a96296a5684a96a56aed630709794f99aee0ebd48c2ec914a95a2ed4b5e9265a95662b05fe41d231ecc10c12f4d38393f9cbfd0b8b8ff2bdb602d562979f89fa8e97bfc6748d7612b0b48cdb2f58f070832c4bd2352a5ab058729))) (br 106 (k 8 16 0xcd4c44a52ec31b6528a71466dae6622af6f13e5fb4c529b65fcfe764ed0e4c44c67e67162754aca8962bb6684f4ce41cfc9f26ab0a62bb61c5ca28c38b8c35f8a8c5d9a1866693e5fc5e631f1b6599a6176cd30c9fa7e2e2ecd34ce5207527d2e51d9b3f13f1cdb74b4ce770717e45d079dcbc668c52f69a4d54944866972b1528a4d14b929582256b3aa65ea6b4d28e95aa73109f25db707a5841a562d4b93052ea727c335553054e2e53d3153e7f18a2a48125676a6866a5d673a8a6d1e2e5e8b94fa8c51d4b3353d4bb0e7e2a418a8351c5cbd0a38b97abfab84b97f170755c8ee479625aaa55510e5faf498a7da647c60a8aa9af4a5898a7c9893ebda3aa6a6cfc41d694c54daba3e534b3d1cb397e66aeb1fb194d3053d4c6a62c4cd4f67f1729a534c12953fb394d4c62e5368f2b1124b94a9f93f58cd576ff) (k 8 16 0xc714a5899a4c57aff1fec3a8edb276619b617a46a5255d619a9133f1b74d17a6d1612869a248baa50d79f9a67b7fcbc19a7128413554916cd7fac46693e48857b34ea4ab6d464080a945d62cd7f8cd2e5b6a35298b391a622eb14bcaf6184a67ea5a7ca50d38bac434d62a97f93f5bcd152db61b6ff30c61a958a3fc6d86baa5493444bb6d6aaaac44fd1e8ba5e535fe25616a5668af0717fa8a989874d5944c69a3fcd72447fac71261d1c0e34b31e7e689533b0b89c481584aaacab17fa772f1772914d4bd762c59a54c5c12f51a3cb329e9628ca79f89163b6d7b071860e4d16254a295025356220cd7949331ff6f1554aca77f9aeb6a635d1fe978b3a92d785a534b1fe94852bfe5ebb5e8ff1fe94b6d8ac1)))))))))
(br 159
(br 153
(k 8 18 0x5257ee13fd8218e5fb0652246e13fdaa3fd7f31e860af7098a6ad242bb477fa76578c96bca65e3566229a9e99aff3550595c3412b326ee554c99d947b195ebf12f325563253ed77093b4c5aa15ea4a5f3b1772bd3b58c2f95f515fa6ee182c949e98e19abf544c79289daeeb1b84af35c25cbb7095e608c17f8ff2bccd979af2331e1a988afbfd2536cc7506570119a47828c3d34c97bb92f48f16e114736dc3630a7518ce27cdb4b9533b4c49d93b97a465d92ecd146af5f86060a6d99a91a8b2555d436384353b51b84c11924fc8daf190d554e52277258293b0d794c365e6a49dd8cbdabb477f8a2c14324cd829c26acec7095e6ba772f8cc1c36d3b4d5316a95a5464a414c935427d633260a6aced314960f1f)
(br 128
(k 7 17 0x596da989fea7b54389a74d16aa7a83352461fe9d94f9bc5cbf6a9435191e48d5d9aa5f0524697a630b0ff829aa9ecac2767fa8e9a28f1aae96a9e92f1b74125ee14f59a276b6b353d19a0faabd34cd5c96aff29a9e93a58d3b66afdaa534bf4f583191410bf3353d5aa82e18ba6a918639af631a63e8d766cee0a1c2336c64d677174c5376ac94dd0d595a629aa4b0d)
(br 130
(br 167 (k 5 9 0xff2bb0b16f65c62ac2e15450b8bcdc435612e4dd8bcd52b) (br 172 (k 6 13 0x2a2ff5ad3b619072acbfa9a166ac34375614f62eaa9ab374d430d32c49aa85cac614a99e9554d69a669356e93b27ab0bfdab23) (br 127 (k 7 15 0x57d2f534a3ab63245db0c5da7c649764f9265355f61c345c99a6192edb83853b0e6b92f83dbca1e344fa5ea0d1d3d51834d62c919ab193aa6ad4c0a9a7099abb176c32e5ab194dc5d993290d586972ae9c723d8b4ed07546929ea86374a8abf3d9ba6b1727ab099a335baa482d67a5caa52b27c8b26ea6aedab23) (br 177 (k 7 15 0x6fc6d638dbabc94af09f92b5c57d866d965466762825da7cdba3c1c35676619570d19a709566190734d3e4795e5f9ab0b2a6b59af3728e85cd42bf91385815064a46692b095f5066e43434dae70d8549a387099b198581f4cd70962a0c96cb170356c2aec34dd9da6e85ca415285a32c363ace9b9255ac4fc65af2b) (k 8 18 0x85afd3724aa3a169ba5f0713d53a0e4b93e1539e99a8b34cbbc593d334461b8a4aaf3d334bb61c5c91a6e83d346199a27d8e30ccd1924f9b661b1e4a9aa1a31e1618f25434146d9a94c930d8f0b958c742e5216cbf919232af2528d5e42e5e19ae131470d6cbe99aa6c644fd1cbe99aa6c2c29d924c9264f95e325870d2b657cbcafaa285ca60e2a2b4aa61b535b0c64dd43486a9a5bd6542cd397a4749173aea82b0aa655e8e626cb258bcec9eb1a4d52b48d3aa686495d4e99b254bd2b4a54d04f98f7d536dea399b1948c58986949354beb6a3929a8c3676d7)))))
(br 112 (k 6 12 0x58c97917518649ff07a6b3430e2e919fe16d5993ebf29cffa68ada92b347eaad505895e5fa5ecd51ab662a3e0b23fd2acd275ab350d523c4aafd9abeaba9e95e19a36afb3b5060e4f5af25) (br 110 (k 4 9 0x2c58698c5caf0a33065264a6297aaa53656ff) (br 146 (k 5 10 0x11719a6dd048bcd52317e9e9512c59ad506bca58930ccd4c5922a3179a866987174a5ab0d) (br 148 (k 6 14 0x187072fcc72ac4d4c56b8fa35ca1315222ecb54d4c561b245cd2a5fa7a979821476d4f5aea7c5c302d8adae0b242c6eb91143b54a90ac2a6a42c30532349929528c16982348fab15abfcd5) (k 8 18 0x216a6bfcab9fec90539865d92ea9535fe85aaed5151669ae7fab230e5e61497a7a6692f2ed47619fed52c464d666317097c1c8ba8c22e49a472228b42b89422ab2f6489731caf23cd722e85d8d634d0ff51d059a2625d5855557d7f895614b53162e254b53165e16affa6b261a35c9d85f98ecd3261622e9db34c56d82a56252b34d32ec669770d7fa8e6a058d8e9a53676cd1f4b930c9f4c4a89864fc341b73161cf4284512ecb142d9a4e85892e4f9a73b19b170b166853a8d6a1363ea8d82304fe61d7e1a30ecbcec7759c28cbb53d7d57aa94959cb3a8f4b1824b986db1425da82cda685f6a2a3a92b4aae5a646a1c5c162c9164c4ad54e61829d528bb24592d5465dd7d4d9ebfc13f4d34e7627aab8eb7153453aae69cedff2f22e9e99a98c7ca6a6a4ed9a9896321a9aced3161afdab19))))))))
(br 162
(br 153 (br 140 (k 6 14 0x66c44c14e52336c5296691c145dc70a7264cecab48cdb889826ac7c60b5d431115e888af6764168227d6fa38bd91891a8f059496f709ab07) (br 128 (k 6 15 0xa69829cbfc5dcd734caf304bb7f99a63a8e9b9aa1770d354d1294b3166c197c4431ce135622434d797a6f25) (br 134 (k 7 13 0xaf35ca758457dfc6b95ec128e57acc23432aa4c550cd35e843dc547182d727dc3072222c2b9a9f11183499782a55e6bb860f230a5a7a6dbfcbf53e220a3889829cd1cdb63851d235ec4460a4666b860f312465dc874ed692bcd7535499798e44427e22a6a932f48e0f250a8b05434e5fe63a0b2b) (k 8 18 0x1c3071b6d5171bbace5ed415b47fb4d513860ea68bd36dab1f50c4ee6a2f50566d8e68817e9f62db44fae44fcf4d1a99561a35312f357f8b3305b6147294d75caf45c5771c5675ecf4c5584166bd2ad676299a51e0ad109f2bece53b6c59ad33597835e7abfab7531af5d2e56117a6db464657c57f26ddd4cd136c689b6cd11f6db5663114ac6a852a86ad95705384db2b4d526a639b6c51b7910ff629b682b453188ca4838a3cbc9da4669c1d1f09f2be0e8fd4d7a20f53c2883d4ef628f5328f3b48cbfa8e839ed8e47d2f58db725)))) (br 134 (k 7 15 0xc72ed5734c1a6c11ecb341e232f0d3535923244eda46195656d9265192751f485192cd88cc4187718baa66da76979fe4bcb3376b2a68db30cc99a8ff35e0b2b20a3fc61c5cd78885ab24c32ad8230e0f1931325) (br 128 (k 7 15 0x8bacd5b159535414be2ecd070a86a34d470a864aa6abb262439669d93170972d38bb54dd069d34dd3562e97c1469a6a97854b355d98c44af93e2edfe57a8e4457e639ae9e95b9a96a6085dcacdb13d1f5435d9a71757c525358bd5c6daae28cd32ee2ebf22e6da6b476ac64529412fdb62c669a631735dc212ab08b2aec5dab25) (br 130 (k 7 15 0x50a0e9d2d2cda49691f6c2186b35a67aa68992ed2f34dbb1729a45d66ad93b51cff24ca927cc314a4fa96c736e0e524a96ac652917608bc3aeb5f2fd8e1b654a6a99578bb6ac8c97a46ad8b3a871731c57b6d358c9434d55b5c8c71f6ab11) (k 8 20 0x41c52986c50b366a7a4e8cd4d69aad96ac9304698b530dfe3257e685238f93de08b6c5d2b48d471a71fa0ac229a5fa7b172ccdb60b54192c715edb8c88b9b6aec652fb683258f19388fa4bd2356841976c336da218e57b6d7245d0b0c76697261b6c6db258a2da5c9a31f50d5b0c72ed751aeaf52d9b194be6a0cd8c969b68b3305239ec5cdb2328fa5f356ac444f4e2e0972aa8a69074eb14a4ab73d28e8f8af83b34334bb8b8b5304bb7fb5632e120e152b6c5d2b36daa45cc715a8cb6c61b442daa19c3710a2b4a32592da449735d112a98b9b6d588cc4344db31d4d62864b166b290a0d5cbb27a5fb4e2e36d8e1b6e183c94dd)))))
(br 165
(br 156 (k 8 20 0xdd4f4a510b86a6ed555425485314a394ed5554baaaa6a9a7ad86aa6b2a0a2aaff3854f9acbc4d5494f505435317fa869987fcd4c5167051670d4c65e1b7476393126252a7a82bfd434cc82cbe226346db1a63a9ab692faab34a4cf4c50b5254a992aaac454d5885dbfc936060a27498b4d924c5b70d8388891164c34a56086dda4c14c41a660bfccd30d3b86a926da6b2f50c26b4755dff0b4cdab1918735d677fa5e638c3aceff4dcc78884d4a953ace9bbfcc76e9c22be70b4ec392eff4dcc7808b3a6eff31cd782851982d390d2bccd414a3c3bfcc3a5c60b5d5731e332b04d5fedd314bf4bcd58884baceff51cc710b30cc560b5e1b2910e6184661694b1d054ee8e36c829b6c727685d2464a0a6dc360e4ae6f25256c2a62222db385496a9ba1aa95c467a94a4b1f) (k 8 20 0x15341c3855e2fcafa9aeeaca9e6bcbc6b831e8f114048f98ea3a03053550f3b20a9ba0e8f9c21770711143afe5e6308fa5f3b21b3153ca7b26224453721a8cc1d1f709471314592e5dc1d3747daa2fe8fadeb3abe3554daaa5e80907a3cec83a6e8fa6a95b854f82a7c091538eeaf97a9e4a66e223254663edb21a356e2a3851d34d550c67d75304af5beee2b97754d2e28f0e29cbf28e8e9bc465621ad5374a522214daa51982a1cae022af3551d61565419785fc8f28e22a1cae0a4c60e22236e9a9786325c3336c87a1c3488cd4376229794b05948aed354152441ee33d4c5554ae3eff))
(br 168
(br 153 (k 8 17 0x1fea7cbcc71b69a8a1aa6dd4f46ea9ac3a7b2b7f92b9b93b63891a573d25f356bc45310e197a6e6a98e27a6e8b33766b2f8889e9aa9abfcc795a630119a6b9b62bcd736d3597a6e2baa9adb2f4de0b25139a4a4a9493b2be22639a3070a6a6260b84bda3aae0bd2ad7e57a9f579194d4c539252a6a864a672c128ed520a4e5b61bb75334db95a7b1155c55dab237f90563858862c1532ff384d5222709ab234c52583c34aba9a639b66aa929a9855d49598edd2565db1483b545c67ab09726e92b62d3468e7a5c8b96ecd46da6a1c36d68d379e8cd6ec162258ca9a6aa4b850792a631f036e8e91b1d9a1ab3b48c9f83883b365e4ed6341d5e5ca62494c5325af19) (k 8 18 0x14d9ac5c8bcbd23374a090a9e89ea558564864cf58ab2aaa555019a9554d5a156d236a84ba6e64cad3529c9aa5eab9a6ff41c61b1dbb111aa6ecc44d5ba6aca423d6f28cbb34e2e6b98f2514d30ae0c443269a536c65d6daa0aba9514d64ad4c55559a58cd689eaeb17c292351ef6b8ace30d31598ffa99b74d1fe6dd95556a8d748e4b19083d8cc74bd355362e35c41dff4711736e0f434bca6ab66d8cda4cee3226aff2de889b6af1174d5fe6b935acaec619b69db1e4613d83ab7630a96153566936579c26b95d3e9379ed64dd92892d747fb76530513b7fa529aa6292826a6ae0d53b3d8ca6a62bb9592b4c5ae2c44652960bfc31d6fa6b0ccd058d5cbb31d9ab30a3aecd355daa58a4aaccc62e4a4589766d98694d1c5799f63aaf3b1626d98630cdb3fe531749492cc60f0d))
(br 171
(br 156 (br 134 (k 7 13 0x20b2f51cc741c6ba0e97c2c66c5c8ba6220e98ac4c18cbfc53d2f2fc99c1d9a4bd2542dae14d51957192fcbb45d337fa62c920e9797e579fe98b6c8ba8e12e98c5d9a4d93b2ed334bc306629ac5dfed5) (br 130 (k 7 13 0x1ab2362d0b4956353c6ba4a1ae9991cd44967661a0e9ba6688a46a7b1c57a9e5f9fedb03f57d2322dae2b86eced4f97cac7fa5e3fd4f4585591e5fa5c55946ff0bf9aa0e97d3c8b31d3a41c55dfcbb29ec729a6ea0e8f0cd30d8f5f26aa69baff29abfb18a7a5ea52326ebfc4ba0e5fb85a717) (k 8 17 0x1fe2e4c52229d95e2e311b18d5345ff1966d3418a3292ba92b6712e6da68aaa28cc930c8f9ae2edfe3fcc342ec635d5e97b3464a5ec50ff4ea7645ca6bfec669b5633351aa628ada9b8515e4ea95650af61992c517e7f982adb56233d20e4d483b149b618a7558c741d924bd5345dfedd0c59eaaa5c8cd5552b8c81ff198b95295cf54d6a9194ad1f16334e331748e6ae1232aa87fd34a9445aa595552aa8cb548baba68ad67a26cd3555bb3115d5b5913353d8b95e19a57b8541839af251861c34d5559a16334dc230587174dcd79293517e9a9614d52e3853169c5c5355d4d62e97a6691a166dbfd376a891b0dbb01))) (k 8 18 0xff53c2a6bd31cdb9e8ff6e9aa53d4719280cf4d75654197a471141cad9ba9eaba1ab3541c41c5fb04d57098a53cd59ad2511918e1286b69c26d8af9c3753a8c2aeab1136549a6a1af4e1428bf6ac46630d10d4d6766da46101526eee12e5594ecaf97855a5e91c4454d494c61ae12a697c05ae9b88734caf83c940b1afa8f116bcac649aa4ac1c497ea6da5c9a23fdbb355855d564979b6b3aba36c7b95cf5418893d838d5988e14449731d0792c7c82882ced6f83a4648cbb5797e559238f82d2b356cc1c58a399280b86ee17a5db8572bf2bd3b9795f2fce113d88a4aab4bc9ac8daf19))
(br 153
(br 140 (k 8 16 0x36d2322292cecc14c454d3d19a9ea83055762230b3b21c4fa5daa60c7c2bdc227c88b1c3453f9f1c26aa1b7f105a4aa6414cd63c7c3357a70abe762629f5fd6fa388695e8fcecaacc6470717e41d5e3042ccce609a61bb0f772a6a3e2c33b0e870b351982af13ebbc7c21d66a99395793e2cccd29c9f2bd7b07708cd0a55191e60abd1f061c67b9d256668acea98e157c1e772f135a388391260c465e326461830d18325247354adc2d7) (br 143 (k 7 15 0x5049d9c22aaaecee83070e164ae2384d13fe832f4d427295ac662b34b8b3657ec73b1ba83bfce19e89d99b7f1ff2b1077fa7670cf60a2767f9c266d4cb89925697a66a72db0ab34d2e63cad5da68e11635797ecfa1c5fc8f6eca37f9569da5c3b92e2e57ea0d9c376765c99a6db1e6b1127a6e9ab311359d8cd1b781ac9494d4db708649071ecabb1aff5312e63cd441d7757cabb1d762325) (br 134 (br 127 (k 8 19 0x2a4d34d42735b53d4383cf44296a13f071ec970f6c109fa3abea3292a1abebb9ac51a227920e51a1c51e0e4b88b1dd82b1ba84f8ee458af34c66d9a7634cc7071a67b346c7b046098a579a6dd9787b14ec113e5253258a5d7e0a35e9a2628c55d8b11dda657c1caeb029cb749c95697828a394e57d349712ec16dca4536ea5f9b6374376ea751629eaca8514756eea9e9b6d588cc460a9a4a55512f4dcb93553d5d4f529536ee12f4d53d55c38a18c69761cae2a7775bd4f29eaae1cce29aa729aaea7aa9ddcee0a3ba9626dcc55d555350ce4bb0e5dabb4da394d28cc16b93514f439ccac2a531192e13160e116a72fdaa254bf60835692a6b8597315351c29ac065f23) (k 8 14 0xb3a8c9704bd1d3e16653a1c4e9169f9789f25e764bd4f25e46e128e9da469ecc4a7a76293252ee5e25cbb91b343853e3849f91883d3c55cec2b6464d62294a02e10c170a76a7b6e5eaf09195e404ef7718291a9c5dd4f91a536730e6097753eea5497753eba52555b7d1dc29d92366afc6d93b24698d1d362626da5691d1d9a57b1c314bda38a3af92949469af6769a8a3aceafc455618245b249f13ebd534ab2265e25e60b264648d474a4a349417775274af91cbc4ecdec113e1472f43a47074adc2d7)) (br 131 (k 7 15 0x27662ce4e120a6a835c41523aedc65eb3ac6bd31e7aa6c44669a26acc4bd83469e576767fc14d588a9a70ca45e85ec46da54d8a4bda61a6578afa9c45c25b4d3c28a9a7d23bd862a7d236397b172e134e9325) (br 146 (k 6 12 0x12a60cecdb48c919b6cd40531061e92a9c15c2aca7657a032f2a695a6a3053597b5c36d0148d8f37) (k 8 20 0xff51cc71ab2f17a829b64e54f9a853a8f355653914ec3a7243cf4479415654d5bc36d5e6097630547774b90529b613744b9baa6cf54e12f4d4f70e19b4d0ddbab3335a3cac95a9ead95b586ba6da9a29f0536e6b291ba6d9ab317f89c97f3146728d7b57ce1a686e99d6328d5f9ecad319b86297757e7b2b30459d879e8b39acbd315f93d48c9199a95a6347639230919832f4c57a63a573d27ac514759d4f959692965f356bc4453e5ea3a6e6a98e35c1af3da98b33766b2f0ddae9b66acc6221aa9e93da188295a5eb2b4d4f531709522f54d3766aff31e5701))))))
(br 105 (k 8 19 0xb1cd692629ba9ea5e2e4ff6ac5d074a41fe62c5d356a9791f5554f60a23e63ced3126a9797260bfdbb1104f9bb1757e765f95e6153d709ae51d5b83c944bd4645d074bc28d438ba5eff22e7fa5e2e8fa45ec73b828a69c3174bd313fd8d02e67697a63172cd2ba6aab6d1742634d8b91f959f454e2e7fa868fac645e633d6a85753d70c5caf14a60b5d07929434ad3b62c6435caf9798e83882b5e2e27685ca5194c483cbc5da1dfe2de2792e57ac57b4988ba0e5be5ed708797a868bbfc5acc5922ce4c55f50d4f4d62e85a5eff6ac344acad495317084f56698973171314d62e859178cbfdab01) (br 99 (k 8 16 0x5c98a24698b267acd11747d9b35066c5e5615b174448598c3430caf4ed2ac2aaa9a90a6294b2903fd0c7126c58e2f3531622dd1596259251d629aa526d8db83c94a3a4615ea513b6494a95a6aaa4eca0b364a51d259a8445476195e66a548528f358698b1910d30d358b8cd85a466b90b9ba9f011b66b93e52842a95726195e24aa4ac211e5fb34d70ce4fb8ec395c5c92a568bcdc334d78ba529bd1ec654d494a44ec5c58d3e8b91f9f1638cb3e91d9d472fc4a5414aec75f13a51917b18a319daeafdbcaf9d93741c9a9522958ab7c5e9f05) (br 93 (br 177 (k 7 18 0x8728cd709521d866bd0cb325cfe35c54dbd1e12a519fd6f35d05af9313853e35ce14c498a8eb3304975f8809bb35535314a50da7c5c22f0525e5614d6acae3294a1a60ab6a794d3068eff06ec162e0dd82c5e4b370b7d1d5f88a0a18698afe9f5bd4f1fe2e11982d1d377fc1c2334d8b9119aa6294a4b1f) (k 8 16 0x98c5c9194aff22ea1c1d3720e86d3d1f15350e2ea7a6e8fa0e7f0a1a1c7335e2e54d477f8ff91a6e8fa0e8b2b655b06918a3a6eff2fc95a1a83d3d1fba99c4dd4f54d238b9313765646505599a22a495b151950e1a1bb1118b194946a9630d4146219b113546ac04dd4947fc14839af0d45dbc3351f435329291e414ff8395aaf0a6c5cb36a95a929ba45d2f35c3563256bfe1ac126e8fa0e9194d7fa529294f1aa68aaaff8091741e1a24651a0eff8291741d254650d15ea6ab3050d58ca224ae0a26e1aff53edf87)) (br 87 (k 8 19 0xdb54d2b88a02cd37491a3247a0f0549439ace4b9aea7a0f0d105978a63fd37a191e3860e8b21aa794e6ba169ba0e41e3e92a8c59d0525c5191e60c65a74a50b7f90d2cd49232a9d9d6f53e0e257114c66e59d074dd258fd8c88a62809ba35d3b53e0a9294f41e1a12e8c90557e5285bfcb3adea7c1c98cdd1fb1edc445494ad9a4ae026e91948d0782a4a59c9735d4f41e1a16725e5694a16ff061c3583b3adea7c1d372ce83a6e92c7ec7ab12341e0a6e96735d4f41e1a8fa4a08ca5e5694a16ff2de9da9f071b73747ec79f20a95a8685a4646523b39ae48e0e9ba3ea78233675bc977fa172b41d3747ec7932464650d5392e4355b50e0ea79ae9b8cd3763e9283063294a16ff09f9d9ff074dc859c2a4a4b1fb1e1c0c1d8ece53bfe5691a6e3450d83a3f7b) (k 8 17 0xc138486d3c671a260a3d6f1119d9055a529a789d2b5c298a1a9f20286a9a15d8ba945ca5c669934d306328584330486a9a60c5c8b9dc4fd9e5641652ff2028892ea19826ea5229a86dfd6767c929c36f29b5f263438b8535feafc5e8ea725685982948ab12e60bfc4b982b916660b85318bafc24aa526a94d35313062e3047f931af949cfc5d6f59c86d3e56d70ff314d7869a23fd0b27adb2ccd14355b0db42e1a82cee322766698aa1a1b198b90d4f662434a3c5e4b070b319b078ba628090792cdc22e95b54d14469a628cd3fc7fc466a9ea526ea4b1f)))))))))))))))))
  · exact (br 106
(br 105
(br 79 (k 7 15 0x82acf170f28cc7c5f9265b95a5d97a5a85a97a792fc5f98a5ea1d31508bd284ad2d4bb2fd3224abd565312b4bb2dd5249462a1492a6711105564bf1f285924d5535dd4312f3f8cbfc16687224ad2dc4bafc790a36296ea98889fbfc5f9471f8c85183f3c90a50c5c5090a8729d92a522e7f8a39b8429431724d1f2dd929488f83cd25399ba847fb26231d) (br 139 (br 100 (k 6 15 0xb32ec4fd1f13f9d8fc6f51851932b32a427685445464694ab92850e458b322c874d976ff0ae18d8f4ed6f3f8a34153b9f91137a9c225464e84293aff4750e474d24151d2848d2b572b7) (br 148 (k 4 9 0x5ca1e9e93d9d754fccf222bf) (br 136 (k 6 13 0x67cec5d97e5e85ec05392b53d2fd424e4bb548bb60bfc4f52b33cbb54a945e90119d2b2b4bd509494e58254b3425cff21ca71fd9a4c51b4b52b8293b2f466a5b3912ead4052b518bd4ad7eb9) (k 8 17 0x17ea10b545d44214611e5461fd7e12e5fa8d8d5a59a828a75aa0450a768fd0451a0aa95142e63a514bd5d8b7172bf1fe5fd9d7514e4b8eac6af6a2b348ea8a96cf672c10a523aff5194528d9a5f8b711d2369227f492a65a50e768f97b050852f4a9176ff82a1c4e5425eafc4753950a3e5eb3573311724c98228cbf1fecd2f29cad373127b9eac2fd32335739d27a66e3c9aae2aea1a43535175178150850c9c598bf5099e2856e5d982ff19e539825aa6c539825096acda48a6ad69fa049ecd4218ba310ec8299a9e97e451725a97e4f1665399e5f9645b94ea797e93a7e6331a5ac34334d2428862e9b44b99e6097e3fd1d1f56e779d826546874fccf2fd7b01)))) (br 134 (k 6 12 0x277270b52b54915abd27eb4a6693a860254825e7699ce4bb6093b0b7519dc519665ba8592ff13f57d4f9c95a3fca7335930b0bb9393667a0f29) (br 94 (k 7 15 0x4cc0519938398a35c93293c74bb464286d2999470143828e4e43c04833bbfd1f0993063a19a7721d37958a12d60256b3c3b90b938ff43afc2324498301152808fabb2b5fe305298e88ea0295a8c8d2561e4490c63a80a84a92b572b7) (k 8 20 0x874fc29cdd2705ca5b4b4452949cc92b60e5fa3e12747d4682ae43fa6225d3da7a4e83a1c88a7a2595aa55b836adc4392e85e1c8ec1c9e96f3710ea796e3ba3e859012ed1d93821d3d99b251d83864a03634cc469425293a4bb3480cf66f4905bd4e6629298cce0e8583a993834043250ecd9bdecc3a0e4f66e18293c74bb2651926e93c0466b26937126e404bb93d9c52592326225c9835d1334ee029c9374cd3b88a33350639ba0e28d07478bb2b52f3f7f875574ad26f2b26a3c9378e91d1d59a8291a5391d528a795ae4992571926e4fdff0167acc2ec5759256a6b2719c2cca359d922ce724dd2759d76ae93949e6a871354e50e77049ae50656a5dfe0bb83a4e4bbfe3e139324bba4a6aff27256ae4225394ad065da956e538a710f2b19a3990e7fa0e672567522294ab59ea9)))))
(br 102
(br 136
(br 141 (k 6 10 0x53c958c322cb38ba6acf0a1c5d35678dea713545d9e147174ae9e91b5c1928d50d358b9aebf19f1f) (k 8 19 0x9354cdb29c8f3fcbf4ac55d9e9b8d7244ad54c1b4ad678be47a3f2b548a73fd6615a9b47d358b87fd5db60cf47e56a90ab4da3f1736ede15661aa4549b4810da8b20eb336c6d9674bb1a5cb7896aa5352348ba6b4f26a5e95b4342cb3a929aced6f7f88bbfd1e08fa1c5d6756d5742d2b0feb7aaf375383fd6f9bb6c4ed53350fa2a55a5cc5ca791e46cadae1525997a6da6a46bfe3e5f85ea6a52bfcbf4ae96a30a725dfe8397e14292972a92a691ded43a48ad41c5ca7a4f55aa93266a50d531ae8ecd4a35e89b92ecf54e5608d5196615aa9244c14bbfd670ff4bcdd1f6dccc0feb9304911498097260a043f8372447f45b0e6309b29d7222d22649b4808fa778b9514d426ca35c99260b0f1748d66244c11e57abb))
(br 128 (br 139 (k 8 15 0x33c59982559bc1964e46a86595dc5190d16a7250cb24d8bb2b73f46ca19ff27a497726c5a9435446f4498349ce859143449435aa1b49c788da7e9ea7349c09274e44ba369c8a593d5ee629489234c1b29dc3f8e2468d733d3646c46a8eee28d272c840c9c40c6cc649d5f24e5926d661466f1ae51a6d16a127e4b8a361e86317575254393cec28d5113691284c11a69229cc32fcb32d48d28449dae9b44972bd) (k 7 19 0x12312748c5b5bd33a49371dd5749c9721d424fd261667654519b892724f3b21eceff0ffaba7ebf13b19c739fa36cf02acbb9fa9e37c8d3b6b90e48d054793335cc329240922bb232a35c4539af677f8ff4ed3f5f891a3b1b67af41773f4ed4b12f3350dfea79512f5439b99f530cf9fa768ea6e93cac4ee92a89ae4ecd72f57e4fd1b53d696785dc8d392bf330c3afa77277fc344cd1d7f8ff2f67e26e6edb)) (br 140 (k 8 14 0x85a470d2ccbd2ec9d8498d25ecedb6176bd2be55aa4db918db82a16d7262105bba2c9730d234ee5642c9aa829da16a9216c12668daf4859830d6bb3c42d056b90b36d3346d925dc1c4ac836797e48d7a6dc7c5e9868f94114645966a127e19e1a599b6c19c8609165196aa9434bd6b90b47d572cd0d0c32cd0d3b8b348cc350cfc8b648bd4b45ec7d76ff1ae8390e4ba568f90d36c4fd5f5497a6db5cbb9190d50428566459b65c4c186b25ff27) (br 100 (br 152 (k 7 15 0x9aaa68ea166dc1c2ecab9469ccfc6f5391e0de47a9d43170a349d1b8b9b685b5c236a10a10fe6a28eef578baa661a16bf10742e4e479ae1764594251a371742d7e5b20e6b97e14e8f2fd462da673b24e8d97e931764953946d7f1f) (br 156 (k 6 11 0x2ae9d9768dc5d4f2464ee2f3f22f370a14ee2ebf1529d9571bd4b3b96542d4b50bfc6d952999865d93f4d57f1f) (br 168 (k 6 13 0xa99b73d23e49c9445d4e4d8932fcff599b633b1736cb32d5024ad234eccea571d608db4892748d1d23b354ad4241d3f46e7a142559231736c7facd720de4daee9ea3f175955348e4b49) (k 8 20 0x1b689434b91454cc624ecc8c5d054d552323174343daa522a113f46c315990726c51a37174d502458a1868b56d8f243523812869ba3e47e464998648db64c8ea55aa64ae9a49c93cce762bf3f22cbb46ca949c448ee2da7a8fe262e50cdb4ad3d49e3ac124e2cc7faa50d5080d513274dd354f48b9b644c948b9ff0d3b8d72fd2624a5cafe3f4127624e4a8680f248a7a32c9d0d3b8892445995671434d249d4254adb170db2cca1938591c4a154bfc4095250cd505a4dc48687faeb272a57b4d50db8889434b94885f9fea314b274cd424348ba1aa113d93a673b24e836924a86891c9d4f20b3f26a82a3b070a934851c9d1d3b891986a92cd42ff0c32edff1f1354956686afe9359)))) (k 8 15 0x4d40ff1f1a50228c9aa2c9b50922496820d281244db1727e4d53f58d0ba79239b8974cca726aa37f8d1936a1245418b8ff8faa4085a04872c9fd424989fa668da85411059e11f26d02bb4b94eb327e9ba2e8fb6c4cab25c8a9564892e5ae3a9062e5768e828d533f4acdb11f4ed2d92c5c2a67e95a2ea122e8ecf42772d4cdfe3fdb6277258bc36721518b8eab8a9b2d08ba3a4d5365ab92770d0f496a9a91a76651365c552a122e919b65e8b9284bd435176b927338d74f4ea419172f50d3fd7631a891c53d2e63b41a4b046ba6e8f94916453942a4b5c93dc52b26450aa2a1ce62e264bd8599d5045ea66a1292718e8cf54d1d42c85cfd2711d6792e8397693acc4d44da04b3508a38fc5c8e8932adaebd0a36ba2e4760e8fb6d721ae46943171470b1af412164fc5595a4db18cf29e5647d179cae55331)))))
(br 96
(br 109
(br 81 (k 8 20 0x13f03243b1d5013bacf579d93b33a7e99a3a4953f4b51d8b83ba76c924e4e272911bb1d233014bbfc375928ec7c2024bd5d771dc276c94e64a96c5dfe8e848d5d4b8fa3c4452d9993b4ae2e09ec7aee1365498b2559dfe21aae9267fafced1150d2bab8c52675f9b97f05f9da2f5f9386289d34cec468ea1e47b1d47e234b72d0595de76a0a52939fb5c99a4e4dd4357d4b4cd273793b52d0b4cd273f8246774b49d5745e3eb7) (k 8 15 0x1bc9d952ff59d2b1aebf96e5f93145d5350d4b42dfe286d783d5c132b50eaa92cdfe2fcdc4b6629d967122977f8488b6974787f2457f3260e10a9b23c93276a6a82918754ed5294a5dae8f9312e44bb5d7f3f06757c7f1bdae3b91e294b54b9265f9568b054a5c6292e677f8b50853fa942a4b57face5dc859f8de9714abf6b8972ccab9ba3e47c975bccc64ac6598a55fa0e2ad1d4ad2e2765bc573f852902618f6499fc8baf8de9b10a9fade138de9713a1fd4abf6b8489fd1f0fe4ec752b25d6f27))
(br 95
(k 7 15 0x13a1d4c935c8a10d1f0ea8cab2ec730de2e65a9d93f8f90a46e22810fe0e63f9de4e1565d8e27762a16592f63989e2d92e1dd76630abd3d9e938a14b49690b27444972ec3e97262d5cc690a28cdf1b8b88bae52735e7e8b05bc5d0b9899ea79171f464ca50b9392725d332edfe0eea324c4997651a5dae12e939fe771f45d96e49b5cc624e7fa44731f4d745c3449ca34ccbb13a4b9cc7d7fa7eb3)
(br 81
(br 107 (k 6 12 0x3d93f23d1140c5c14b17475113d91140b443d91e8b2a49fa1a931a2869521dd0d2c3173f91713c772fadc4ec9dcc52d495338688b205832ee2eff) (k 8 17 0xd127a56548b959d3c1722a4bd4f51b2fade9f1710213c1f62e814344d972b323abd5b9bc2dcc58b91755ebe9d9dc1065d992a512eb926e2e7f0c98b9268585e94317af91d0de5097b17a78ff274fc1731d4eda22f65617a9b599524ec5ea3a96abaa7abf835d4bb173574fe2f1f10b379568f27e173173d91e0814d9225cc5cde498489726f1fd6ea727e6e91aae976292755c4a49034d19280cec1bd2e992ae9ba169da4e5de0c5482d3f96f67101a4d756629d671679da82a6a66672669ca4a303392963214f3b0b49998a82c91273b9169127699917012ee1a4050d314a922c245015b86626c8d50cc52bb2637880d5ef60cc6fb79314ed2d939635ed272a5778327264a3a5da4ebfa020ff639b8bb5ad4f678b84c953312922c933014657aff))
(br 158
(br 53 (k 5 13 0x49cbb22ebeb3ade344bd4348ba7b5c1bdae974dc6e9525ec7c86c1c4ba1a4752343636cf) (br 166 (k 0 0 0x0) (br 39 (k 6 14 0x2edae61a4f171278bd7d5905dcc54f8bd4d411ae3264f2319e29c972edaf114ec8b96635da31d12726c671864dc6cbb5b91d67854c6c8b2ec54976974fdae79) (br 32 (k 6 14 0x47ccf0c9989861fcbb6ba4f1722e67d7d590bb8bd4d3b42c6897b1106968c7419e47a84b72d5a286867c8d3b45d525e96679) (br 25 (k 5 8 0x2468bcfc85a468b87939c9c4759e8388b986cf4fdae39c6c3791e41d539fa3ebb) (k 8 19 0x9fb5d4f49d1f28a2e2afce4c9988bb6b9493264f17257590bb53e2f530c98bd053b0bd2a59e5385db452b2f5176bc4445cb34b9079fa4f0b0bb8b96633d3968c7452a1a5491d8388f8ee8ba4ed14ac40acca5434bd2a56e4ec5ec759e18c5a952b38ec811dc54a2d2b434bd24e5dc5c5ea2eaca973f6b9e45d96e2dc68a1ad712746edf1741cfe2a51716f2741cd7a793325ca7a469ba828ea0f1b2af176786b94e93c8c8099298a73179f854a46b727f1733e3e0922e6b8b725e9e49d33af883c5d0b9f9178f868c455348d174ec68a2eacc759e176a78912963e8badc4bc1c45cbd8ea7661b3c315525b96a5289ca32d12a5425eb5cf2171278ba0e6b8a92dc20cfed7a791741cb7af89cc5d0722eacb5e7e8f84bc2c68c45174ed1d6791d49c14293a32d12a56e67b0c50a94689165e91d95a1a2ee2e48d599fb5cf225))))))
(br 165 (br 46 (k 5 11 0x21a5ebfd2942cc30a5274977faec2947f689525ea56b71529fa565eb3c5bacca7) (k 8 20 0x2ec6b9fe678765dd9c592ce8112e5d9dc4b9865d98c5dd4c679265daa68b1865b88b67af45b97661a530d19ea9a6e5d986939ae94cac4b87d375425c9765a93234533234dd5481fd9e469baa99f8a95e85bb45014a511958b7505291fe93aee1a0feb7599e4294b58e885cb6daa69ba5e9112f4bb54d169f94e374bd549412ec5b976619ad29869294465630d662524e1ae53c9d0d15286cfcfe446363fc7f91e53d4cc35d9663304b97767688b20cf3c976d1318c32f4bba98cf54d3b17aff4a4ee9f8cf446565353b4a61a2dd3f29c9cb3c1fc8f29d766b992ff1ff3b42d520feb7599044ba365d916a98bb46d7a2ed2986a563446e97a9591686a848eaba969ba86a6c3148d3750d3fa8aa92ccf24f)) (k 6 13 0x2ed391ae5dd255d54c88a672b1765a35cbb2247723d1a6eaa449d5d59d071bd531ddfe202ff4ba564cd0723b2746d2b5bacc6b99ebd))))))
(br 84
(br 93 (k 8 18 0xd749cc946468992505538cbfc3f93f290ff5c5414d63264a524944d5b4bd2b5534ae2226707186a996f1f252a0c9c88a6a9ca3264a1a4353593bfd0f59149376a218b494d4ddb891fa09179882dcdd349223768b491dc525fe4fdcc98a6b1f2472d6888bbfd3118645d357fab44cd17655fe3268a98b447f93ec5888d74cd3f2a69fbfc8fc8e333d232a8a629ca665ea7e14ab727296a325ebfc68b0e6a1715465a64a629ca6a99a7effac88f8bd9ba7effa99074fc9f23e9fbfe8218652adca716e5382348b54d0e6727ca71a2b79b95f2f63eff04f94e637fb065bc1e224dd3f54c9f94d2c47a3e2ce59a969ba7e8b8cc4d66ea5a4f8322e86dadfe17c9390e7f47cff5b8ff2e53e11788b5c9f55a8c4fa2e4794e15ac35b9852b49ba5a8b93ec52ba9e95ad113d6893ac9465fe1194695aff1fea70c2c451a6ea7d7305) (k 8 18 0xa31ae95b6c46c142b4dd518a13c8ff47cd727db64c4a182ce41a4ab6b9277f97226a85aa691ae282cb55d14a48aae4d6373d3769224e9fa7b1754d233fec21fe8f96e4fb6c41ab73d0f64993e5ba7685a8c2b5227f97295c166226645b6c5c9e51b24647d717fcf48b9366b93b47d6e85a8e72d1262a2aa2ac93b1574edae5b96b4e5fed109d9c662591967a2933d9285a344da4693949d1f24d5a0ff98926a31e61ac927e49e0e8f8519b6d716f1f1b664c1e6a29cb722ccfa984ecbd6dcfc6da5c194b94092d30942a1a3ea349dfe4e5073247f986b733d2b35e161a29ccf46ba3edb9189cbfcc32e60b190d79fa665ba4e25cb712e3c9173757d3f49e9645cb716e4f942d726d4609153a2e5e92d2f5af3f1ae9f6d89992e8da6cc32de0b29))
(br 81
(br 90 (k 8 16 0x3fc9b08b2ccbd7fa84d70534fe85a05298b88cbfd1f25a42b5db608ea6b392ecfeff25d6612e9ba628cc7c934fae43fc939f93e3389f4ea360773fb6c7b1516da2e55b5c8f47c86bfc9f2dca23088507f235fe5b9a4730a77f9ae2331f4fae502c913b1dca18baee45ed610ab328426e2e9a8f67722c5091b0d7f88d4653e4995607d4089f174ac9f5b97b0108c9373f14a2b9023d9fdb6558205ae52850b5cf6559fc36d3f0fd5f3d83d9fd4a2f97a9b8b91e8fa1611759e9e8fa6c25269514411f4feaf8bed723696a3ea55b8772149314b1f46452add3ed1) (k 8 16 0x8e99288972136299bc06cde478ff8303fa05722e4996887f1bd0f6b1a23baad2f17087688d155a1ad703fa04b31dcab8bafc4889baee871debe2941f49168a031d1058fa22b98b84698b175fa7c45e9e52a4e6b8d7434be314a53f826d1248b448caf63e2953eb703fae4c54066e4064e99858d574b527cdb264b7068125a2deae4b6f76b8b9011492e503172666a1676b4b67e4b49ac7d3352c96cfd3e4b61a09f4ca33011e4912923cc457aff))
(br 78
(k 8 18 0x4ad42bd2cc9f082bfca75993b2862e4f8585255fa7a4ca33274148b46d7b0136c22d2746e2e3fd1f2b49f6db249ca326492746cf252cd625c9f6db444f4bf8b97a0bf23cee2050b171feb327d815cc2fe2e4fa445f8b37fc44244b2268d2388989228ec1512bd8088509f43a0abd4c8bd13f7f98693a663213f23a48afcee428bf8f93158e222fd17171174d6229f90a474ee9f6488f90aff1572f5117f88caf48555d2d6bcf40f2970859ba3293a3eb591e877f843bfe0e6bd2da2bb)
(br 75
(k 8 16 0x2b4102bf4162e21d2309b315fe91c154b5988bc443f20e8d87f1f4fae44fc644f9172cc9f5c95b01082c050a9487fa163227d178fa644762e9ba0e6b91d49e3e4f9495a5292e448b14ad23e42a660a11f0f24399d5131916b5a7eff27c4c93e2790ec323e9fd4e960ee3c8d2910f2b4ab4999eb443fd3e59a1a348d6828a51ad32448244b7448c3244a54c8b79ca32bf13e8b9ac8b93e59c16024fd079488ca7cb32031724649aa685a4e8b831a849347d3ebf1ae85a4e4dcd74fa2e6b5c91f55d2741cd70d74751747e467f9263f936122894a56e2e47fa3e359f46d636330509135d05a4a329ccf5a229421a5a03f2af1e13aeed745e7e464937f8b74fb45b6b5)
(br 93
(br 95 (k 7 15 0x11727c2251b10e7fd5d4a13ea516d228895b014a51914e55a1a1392173e88c5c8dc7c331578ba228da3e19cc54a23f178e84394b172ad1f9389f434a77fb242456580a528ca3e9903896a538a740a142ad4929d17118ba3e47d3eb9) (br 130 (k 8 17 0x2ee9f2ac26311262a2b253e222c9538516229f5c8bd4b63b1722e598b95654144433cc51946d3e47c7c3262e95856936d14063a19256c5d194044898a56b4586b705c92242a22d14d96a23cb54595a538689728cc7c58e2f114f9334449bc7d2345d661665393f4955e7e1664f98ab99689f23cb726e8ea665bc046896f310f253c449fa63195ebfc223373456752dfe458d19f8c527ebd4b5118b84d2255a5c8bd5385c9173f1bd56d7) (br 158 (k 7 13 0x272a4c5c3caf41e54a488d28895a16569122695ec0488a7331464419195e8d75a5395687fa6d6a458b73fd2224556122795a539165194fb445a94a41c5b489fe244ab2963e47446a1c43a44ab2945594a791ad0a29ee6136b7294a713686966ffab88d2aca711722dfe8394e62a949188b244fdfe9188727c7f9e60247d925248f2f49f087a4c7da299) (k 8 20 0x96c5d5323a5c8b746e4e6ba0f5f1ae3264e3260f4f16e8cc7c12299b45018e88bc7c915ca7c27e3e47e6a214bd17aad2449f6888fce50d648bd809354b55b54e32ff1fe64a3a325393ca524880fc9943acc3ca7d7210eff4fcd780854d22bd4ae222f4b9325012783fd2359a5686b252925659c44ba1fe88a7cbd434d75923e9f89b29c8b27d3f04f91696aa30709b68a1a5693e674398c3193e9fa1a410c6c7abe4f09f6890d64974319ac1ac5363d3e538cc4dda29fa1b6b24f837f8d721d1f27ca76180ce4f8a6d12f66e9fbfca7a983fd1f4d9294893ed146495a1a53b256f4b))))
(br 141 (k 7 15 0x12347501127535350cfa49931d68ab24b51f9ca622ae795645262e959a25ec76028ccf44f56e4f4d72e59e6b1353c8b735a9a94d2c9ba0e9ca52648b733c8b27c91a6f014e52909f9fa0f19325ae29cd75c880a7cb32f5870524e2dc27dae61c8c6bc151d80a5245cc324c8fa7d72bf) (br 147 (k 6 10 0x45b24a1345190ab6b8b3465fe4045ed656e7909b2adae0ff015b9ac2deafa6cab6b83fa7e7fb243267eafca5195396edb06722d3f4960294a32bf) (br 153 (k 7 14 0x35d0729c35ab28697e6d93b1aea147cf241f327f05e9722db6cab2fdae2fd4e9b8ff83cfc50e624c5a28ccb41b6ff47d074d929325019a8db5b9070fe83b5e326714e8c9fe2e51d3fd7e17ecf202ff6ba0e8b) (br 159 (br 57 (k 5 11 0xd18290c1724ca7cd12ce0aac87c8b9aedb1b6bf22e679176b8d73c9b62e5012457e8b) (br 51 (k 6 12 0x13e409a259c15675646b9873d1a25d14e29cd18ba3e26cc36bb6cbf1726b8a735c9f6d8b935d7e8b) (br 45 (k 6 10 0x30e0ab34d482c5d0d105678cf8ba0e13d176ba2c5c9366b986791175398611648a9cd12b5aedb172bf) (k 8 18 0x7fac635e967904fb5cf2a5d643fc7b41d1f4f90230d662628fa73635ee2f0527655d268fb6cbf0db52d054c4bf5c8d768cb46b9351394b5ff05dd90735ece35eb235e963fc9f33c94a2ed73c84999248a9c9f6d82f84ea188e29ae47722e6db5d7e8b041d3e689677b8286629e6ba7705b38912e867a7d0dac853b5db65f859c1567564db47cbfb1855d2d7f9270559c6bd6445dae5d22e2f5aedb2fd161f1ae464a1405639e841d4d45d0bddcf567458839e6962863da7cb1af7171724d9ae8b8289f1fe83922a76d8b94057e3714e6ba6a2025097268c162e8684aeb3bb52d1622d4b564f20fed710a4897aa76d8b95f90c3fcd730e7a4f6ce35ca7ac8809929f1dc55b44b3828d729db65f8b1ae45f5654f26c599b64fbfc8b85ea7ccf7fb5d164f)))) (k 4 8 0x14f14355d9f3717a29e16ff2fc8cc1d2b)))))))))))))
(br 110
(br 93
(br 91 (k 8 18 0x46c23c7f649a3174a4345015ea5a82a3e41e222b4971e4a315653b250143c7452d3d5c56956542a888fc5d1da08a4a474f20b8f55d1f9088bb2505989214b6521318ba46bbb1e9f23c47d5c11e41c5d434f15746d4b50c7cadac69ba3f07888a7c44a7a1b1b0ef5713a5ab1c9aa3b27808968f29523e278751a479478794f86f41a84484874c6228ea5282a5c94942ad68831c5c25e9e50aae8fc8477434d160b0c9893757d314f8de47847c5efe187170c3bdac6a1a968da671148e9e1bc9f296afcde3a444c122260c75458395f1218ba3a8f23a5f93a6c4de3a9495247c55abf1d56531256486a74f2f44a4790fc75509a29f889012f4a2a3a98a52d12a60a30c689831d4460e0c14ad7b1d2a64eaf) (k 8 17 0x474af24e2372791901485254448ea9d078baf418e8ba631128d255ea7c505272b2b4a7293cd48bca51d83826c9147c5c5fe2e9f09a9123fc5d8e4fd3caf18a9a95b1f09f23caf9098eaea6a29eb19229f23e2e8fc1e2210a9bb1d1f2bc9d11e57a3f1113963ab4222cd415219aa4f076884f8bf214153f296829a28514b485056394ead5c846f1e8f53d5f27d372bc8ea6b2780847a7f4349c23e2e949431dd3747e230748c48d4b94a3a88a9c2f51d93a0e94a22af60b0c2a4772846f2f62e94a3a22f1b494bd47a225188f99b174a421d3f45d0542882a15868fc6c8e9171bd1e4c4e31128d8e11f4291e26c712e62f1123ea34f842c5c27c8f53d8f47e2f1d2ac235774762ecd12131d3e45d299f819e42b1a7e9f1dc68a1d0a284a7274888ee9b4788f43582c349e0ec9))
(br 105
(br 103 (k 7 15 0x334ad4e4b715a9289fa2f298d921242ad83882b1c92a2e72b91378ea3e3e898cdd07579fe6692b10e82b1c53936b32f57209356ae442d732b27d031110e668791ac8759d5941cff45ccd8885650e3696ab99492a9908292b29568c7a6266a3e9dac2ad496424850550535266724953ea91fe66a724789dbfd1d5b9050f28bc763618e5ecdd173362301) (k 8 18 0x13abd8fe99c448f28d251594a4955694692ad4c523a51a4e1a2aac1d257f9074fc41d257fa172747d1e0be4189e3da3e37c5c8742d8e11183a7693146a98a99b53328e2234559444a983a4aff579170509b53328dfe63a2f1122290c953ebd11141480a23595a482ce44e69e479a24ca0288a1e3a257175bc59e2f5f159277214162e41d3b4ae174f0bd42e9eafcdc8ba17270a348622273211ae2e82c7d724c52147d010a34f5a29093e4dd8e83c44889524760f0557880a65052931d2675954468d045160256aa4414bd80a3b3113282a6e16a4cc75a33927282953291a254a72b923a808a49471d9cb042a2a0d2c56d9d05689294e55222e51c7583071829ec945ea2e2f6b4a662793ed10b93686e24af696344ad264b98286d1dc9d2f4b3439399e8bd51c45feb7))
(br 102
(br 103 (k 8 15 0x691d49aab28ea642e4a12aca70fead9c88fb1d339284eb1e0e5055147e36286a88f7250f71b08163a665c95707a4b249c90b928968ef178dcc4508974995e8f8c75251f4ccaf838a18f683aa2c942e4b2114e478ad204ab31440ae52e2b4c52e453ace662449726c26d3a246a22465aad0812655aa123ac530c4a98a5693a409425cacc99a6e8ba9d8e4d49b13647accc31434d62ead29e360ea41a3a712b5811e43ca655f1120a91a3a46c753251d56a7253c9b45e2301) (br 100 (k 8 19 0x1ddb63da16a327e93a66ab30c4ec834c8f648a0e4d88bc44694fc9a8fe93c7d5a08b49c7f11d54c7f49cc68f26d5b1708756c8d0b508db1ed0b5188bc452546d661172cc834145526d0b508b63f91788a3ead6184cc8c2368f2b4c6398fe59937171ec8f8d2db42d52c710b9f93b4fd3346e0e305071dca124d3b1329295a88b1c47ade4c67f1b8b830d8283a766920ea120e7793a9c3f88f15747b04ad50c8ec1d0193a664cd2722c83a853b4454e0ff252b492ccc3fa4a56c9d115988f942a195a83c9d861ec4ce229387f23e3e3bb6c99a4eb34fc93c3546ff) (k 8 17 0x1a254c1c2b48f4fd2e53c5c568c72bc93a2f076884d49b56b1ca7156b1c1c68abe222864994253c5d1f41caf48c8bc458231caf095c6e3b2780b0c4962e889118398f0b040a3b414e58280a221a30728d25102b895a549174ce3a9cb0501045cd6663455e51c45561398b9528eb0430539558c357b445594e8b947114cbfc282a9a6426682691d51d1eca39ca4a8387b23d07496422ae97132a34cc5693753b1caf15e7914659a6e8fa2e63a0463aae3f8ad8b8a324cb32ae3e2ae3f94ea34cdfe11b1f1e4ff57ae6222b43fa17112231f49d1716a61c1da24cd1d42ca0a3b274fc4451d7fcdc88a3a47c7c88a4e8ec5c28d4b88c1d820ad2a6668ebfd3f45e02db)))
(br 90
(br 94 (k 7 16 0x9fa4e8b9fe858aca2e7f893abdb71d4ae5236c5bc5d0b1295555993a2e83c7642c1055db7273fd5e093c749f4accfa1abca1ccd575b91f51849e3aaf3fe0e19f1d48d178db4448a56a90718b9fe26cff112af5b946474a348e3701) (k 8 18 0x4e4ead1272839468dae4a91469cc044e5076d94645d0b3fc5ba2e254b37fce58254861c5ccf18660946ff80a64277072dd3745d3128656c9c4c96e93abdb636cb78589c92a56b0441d396db45fe2364cae46dacea5bfd9e13f3fcaf26cad24d82db254609732161ca42bd868599e20f2928c1d44928652b72043fe52839a4a8a4251a2483d243fc7b83926559b61b6af25cc75b9473968883a72d1489514850718683ce4a35c93222e57a3e15e9dc864e83b0c619570b24e2dc559872757a3edb1714e5316d89568a2eff608af2dd173fccf5aca38085cb3c525319ea525cb0d6728e371d))
(br 87
(br 99 (k 8 16 0xb92449947d070a35bb04284d12e49928c9493b519814a56d4e4d698cdd6e2e4991463f8d641add3e14b8e94b4f4a39dadc6f83c444f89aa3b3b2529c8d654cdcaba36889331f5bc145b856d0d3946d252729da3b075c89d131b593194a862212b484d231672a4c4488ae52250d512228da6d35106429365cadda22dc59808731ac98c6d3949446a77072dd522023095295116874cb3c11f1d4151113247c0494a22c13f84cc449b93721d4b565331d4a5052de8da0b075b84ca53112249123a94b051a3452126a90c752993b0c5c911989229088ead6b75455f1c582549119293b2029da8b67286929f4446768edbca1a3aa2e1c8ea8b339b89acc4c35148892b90a62b6923a2cdeae11d9bae49ba4492a724ca52a94059e4e498a432528294b05019f8c12653115a60a3b292a4a09329aa63574964edb) (k 8 16 0x90a3a94b0c48499a364853328d1b93af63ab70b94cd398e9329193394a821595257a525571d28b3b0c7c854528e3a30d5b294964e2f4b19325bd06aedb27694cfc4e5b68ec7c2764cb6d1a5597aaf98a36c51a663fcdd2126e36d218ea5498af44ad539b97b4f5bc441535ec756e5591d61c1c23b4b1e5a25489151448a674b1748ea8a48a548ea8d7a1273baa69fa1b4b56586559295051d14156a028ea34246ae57e6651a6c339573b9fc56a02a92528ec9db6ff))
(br 99
(br 97 (br 147 (k 6 12 0x36ca78fe9f88eab51f432642663a95a02285494ed2d52e86b747c4ed3548d1ea18c92f43fd0535a7a3f571925c9a290a521bd1f6dc1c45e7a9a93f57e4694a971b0bd85a2f25) (br 143 (k 6 15 0x11136d1d4142969ea6e4393f512762220a67d460e92a368d1253fa375f088ad73b4af564ed8354cb641d57c98654779da62acc451d4169696a36b727288a3735) (k 8 18 0x11150d3646ced231731b14b595055bd2d8ea625ed1bafa764ed2d2845c8fe550843b12a90a24bda7829db61ce429e97a82dbc88a734f2f6a1d7cb797b93105a7a7b1b3793946d2513a996781fa76ad13a9913b88b26b74e5254fcdcc385bdd6ae2dc8d16e5997b758897b16c739c93921a4a485012844cd0d391575ee9e10c5b9dc45254e9594f4db4965a2529c89188a542f51e28a8eadc9b3fb6ca1a9f2160842d3c9ca6b0529f3d8dc5c649b69da2e94894a42ad5fd551295392f2ba1847a6d351fc6da46c19c93b92864c153d52d318dcfc2438f33d5f12d8edbe864f52922e9ac8505a78a1d654fab957858c113e67a5b1d07b27f0619d3e6e3445c55590a7a9ca5a9ad6494aa74f9f8cf36c496afab30e7319e3796c8297268cfe761a3054f63707))) (br 147 (k 7 13 0x4ec274b94b56e16f21255824f5298da4a25533171594f5218bc8c2b51d4ad6f0b10e5c9469d89b2756e4886f1ed3b2dca327691d5d824749ea7f2327b178d84d9465cc2cb7839315045cc2e4ac923e56a3a1370750d256487f2829aa773f47e429895f28664cfe52db) (br 142 (k 8 17 0x4ec4b55a629662656e5cc45614e448d3da4a571b05e9b6ad45888a2d0a17b114ecdb53cce2d2a4a5280b6e5a4c93b36d2d518891f44f8fea799c68a0288cb56e0b929d9e6da2d2d9c85e96e6f16e91d3c7f6085256f5f1495bc14bd5fc4e60a9aa969eb3e373714f4ee726058f5253b2cb7ba189cc145271e67cf637172d6136bbc2e96b3abe4deb611660cdd8ba983e97c5bd9eafa6c73a183e972a8a5ab754c5ca0acfa79492f5655ed2d8b9054f4a898296d2e762dd2d2f4cf8dc1c2447f314a32cc51ae6221547d4b56e60a0f1f) (br 92 (k 8 19 0x4ed454fd1f0cf4ec81236228588ba7648c450b4f8a1195a7c4491215924ec4f2dc64a17074941e8b729c457a16eabc450b0e6a5d445ba74c11988bc94c122e9bc44d7211119da3691867abe3fc46ae85833a76acc463e25b592dd1b8ba1c3d8de4090ea9a46469322753eaca765e8bfa7d3b27e4eb260e2b51148d3b21c9f2667233caba728fa0f751555053b4c62283a729d5b86953c8d264bd325775b6370508dc151f5b93e2dc7b0a69f8889f55ca193e60cfe16a313e41d5745ce62733f2af174d91f4392113ea0aca3d12d88a426956cc19d894ab488b252bca85493a51c7d0724a60cff1629cb71464f97c4f9cc9b21c27f0e55d334fcd2ad9833bc08cf4fc9fa7eee27296cfd171831f1651e8d2ad9833bb6907494c94a4b2a768fce4c1a291f4fc9fa0c88a4488a869f222a1b248fa2f2b22282ce662db) (k 8 17 0x2cca76498256adb2136c3f91b1127f0b41448d6567896c45254f9514b5874cd293060e5bc2aa5acf30e96a7e2e29286ce464a2e60c1d259f882e1d514b41ed4346e6ecf3047f23c6da6f6f0a39bd7c35e53c5d9e3f90557d1e05ba3ca76da4317b7d5c909254e52d6da0a36d0551cfe6219f5757d4309f33a22969833b06da5285cc53960a873f15164a2260c1eb245d37484a30b78ba7f052ae838b7414c927e2e9f89ca7f21152952968767cee9e2426dc5d0b4a505121929595468694a7283cee8a9b)))))
(br 127 (k 8 16 0x12729c59a4e54adc525432055d4fe4ec32f429cb79987f55c5b99e4e459112048d4ba5425d6e559ac17a2de2f5993e0c2556f6721a5e9262f586434c923b2707919da286a5d6f4b11f2849b64a02569294fc8d16e99598b711e39acc8b1bc26c912ba3a399dca4a9c5bd9cea89f3f5e8c4ae2c94053950452d932986a8c55c5765d7751a668b842a5a80aa4ab87e42a228fa66ab13347d564ea3c4067e9322e99a4eb330c83a4ea33f899a2e9b23455e66a5864d0457475467f3b92923a9ca0248aacc31569b2744cd1788917a0a528ea4eb311aad2a52edb) (k 8 17 0xdb2ad2730c28685c5d374fd1b52d860812545d8bb0e4e51a3e45c519568bc74c31299fc9db6971219fa3a9d8631bc7b42d1d4ec772864e838aca429ecfc55ca150d924ca3a94c9d1b21a8dc1d86085c9e7eaf9469b0b7a7f2155e4ec35e93f08f90c9d0755a9ca7abe3fa3e83a2e36d2b45d2141e4e45e36484632cd0724e47546db24e4ba569bc2c6da37175c864a4b2746c8daa693d3d072ae2da37172226dd7c4ba3d364454b47d070479dd2504ac5d21595926da460eec9a0d5d2d3fa3f27127a788d4b4b3274fe671239ec6d86b7))))))))
(br 128
(br 102
(br 136 (k 8 18 0xc311b4ec46cd3b594a3c852aa58337a494b585672ca8e98654b1d7714b58d3ba8cdcd3958a950c9b136c11edb6cf234bf11b67abeab83db258e68939505774cd3b15157abe67cddb6d707b2e8a2348ea4090e46926528b32b5b64c5574ad655ec37dbd4f2fd464aca8cdcbdd7c9babe48d2531937ab1b74312e51af79f64c324bd36d5f4eaea4e5414f525516a35713734aa62b987876395f1568f1bc2359255afd7618e5fb24a7ab25c9525faf42351e5fb0c4da469ba5626f5152545548649726d31349a1b3e360a124e768da8695b3ca317e51af5a7170cf345a66d84f6e2a9aa4a9d7cd399a721535491adb1533334e5a5ed3354e4a36c99a734954e8636cd329269ccd259d957046b6da1519a6afd0ca4aa25db0e69cdd3d1a751adeabcec69ce62eff) (br 141 (k 8 15 0x4fcad4dc930c75ea9e4387b9b85dc579f90ea76b87b5f89b49b249592b9ba5a2a52d2cd5a18e46d3cc12b646cf0a1a8268c9d3791b0c524b95e9920b0d24c92b58e68c9d864dcd72ccc767c7411a528b98ea845997e609dd9e11dbb8d337936cf498478ce7711ea124c23d4a8eb04ad618a310cc10374795728d8233d5aa10de1b95a5182db3d1e4397e93648a4b12c0ab2491525cab264c954d1526994cac9362a992549a65d08f5399e6399cac8b234952165891a4d12243698e5ab24b28faa9479c44794e29264c9cb934ca95fa8cab86e519226bb057b17) (br 96 (k 8 18 0x13f2fcd729a255925e921434a92f55ecf176c30a357e7667a6e276a6b5d374b8aba46a697ad74dd5edb1b648d3330e4228450d4d50a5a2551b490a4392925911a509a6890d748d275f51aa9987192e2a95e8515529ca9365153715354a48d334dc54d6530cb230e96bbd5c9fa668ca4f752476b2474306dd95539d9735ec9592ff1b661851a7ea697743286cbaa45dd7c5d9ff275286dddc8d2775330c4ed379f9a65dd352518633eeec6937576484d952a724248b5ccf5ec5c325592e5a6a88679fec91e45552dc48ff33d921b77752cd34922ea9a56909b636cff22d64b9a1898b252d1e454e87592e6ea3fc69c5ed65645365b492e6c31d) (br 81 (k 7 15 0x3fcab2942c6aba3e2e9badea7834c5e7e36d5e22ea72be4e24eaba9e3d9b69f943176393b276db16523692b3af454cfc524d317b27bbb1a9ea76634d34f63b172670d7fd0c9b8db294c92f44ed925ea6f212b250e830d7f8ab2344d9a65c91a54af45e8d24692636e76c98bc949d8a58b89dab2691ec9ba2e8cd05b739) (k 8 15 0x9bd4464a6c64b4c9b9fe2be7e938d32853b8b8cf474af4b58f43054b3268d0e0a4b4ea1e489529272fca6a8593750c32951d579a65d91d638938bdac52a0b6114a648cf45e0a1929ba6d5c6da2e9398e2254a648579a62a440d054d12240af4c99fa86112bcd355932666565414864eff0a9224c99f8c9186bd54dff230a0c9c9b23463916a95eb02152bdb293f9d9271747c94a093b6262eac8c753c49a47370d349c5c2bd596da9aff30c40a66ab0d17fa2e6d83495e96a060a5954d346da4da955b39)))))
(br 96
(br 136
(k 8 16 0xd116f2b2f45da36b39a6519b62571b34cdb6794f095689b6cf4b94e1494a91a5491d6d97ab757cdc968a91765619261a564622c34e7ab3a966dc74a89519ea974f09d6dcc4a39bb1cbf12a294a330da24cd595e98e31d334eca36db5c31db63c97e4c48d528d39d85fb3c8d2acdb5c85299f1b2ecc72f4d36b86791e3fcf4a1945565834ab1c47aec4aab37527a1773d4a95a7936d871717a15ea957c9b152afccdb636c6dcdd66293334e5a236c54cccd154e8636d531ecd19d869d0c69cc53b4e42ed466dcde2eff)
(br 142
(br 141 (k 6 12 0xa7cf5672fe92b28d72946924d7364c5d231375b94648dae59ca7cf62ebd27aacabe2c6954de2e5fb3ca2a469895fa584ad24793267ac3) (br 166 (k 6 12 0x2ed2b4ed3315d6489edbcdb28d5d2ecd3a4973371592bca199a8aa1a9296a46ff2925cd499ea8a909655256736e6e28e7717) (br 181 (k 5 9 0xc35b9ae5c992286af6dcdc58e866dc5c9ba46ff) (br 186 (k 6 13 0xb956424e90a4c90a84af4a95a4e86b99e7fb24290954855113531675923d16564e443feb2a15ed0c585732d) (br 191 (k 6 10 0xa5cac5ca933748d2d4cc18eb6d26cea59374ed3348db6276cf2babd276c936e42324cf31cdbc085e9867fc9cdb48eb343) (k 8 19 0x524b28b5a497296adc6da8c8b9fe27b1736cc71b6a5a7abd4c49dae7216489ec5d234ccc795f273feb25543271eb7c9d5f3fc7fabf17a486dabcb1a6e98d946dced2d5cd0c4dd3d4cd2d5b8db51f1428d7a13d5e94a8d2d52da494552d33ac97257d17061e3d1ecfadf271274c62ea99b6ffa1eec524909fea5a7b4312a5fea532584d219f2152cdb648a5685a91a573b12ca13244b728d2dab54b6924f533ac9722bf3729e33976918c3579565baee9dc9c58ccf47a9f17146b39b668a2effa1e9c4a93d254a36957a296996846916a96d869249cff648a5255739d2b2b9aca968529b68d17330e7aceadab54b6924b5722faa9abf370cf699771718f478be3fade57c9c6dbfe879305c936db30d5e3f93b2ac9db0cc99394b6797e4f4cf50cbfaf9491a26dd0dfe0b2e3d1e7fabf434ee2f89))))))
(br 127 (br 100 (k 8 18 0x1234ccac8a35f6ee0dbbbd651a4ccbba99a14c58b57cdbb28bb36d875727648eca1ec6930ee3b105deae8d1eeb2b893152519486ca61e9cbb9862f56d434adb2afb9d11748d59ab90a54d715eacb9324e91a662946d92a8ba745c5659893faa953a48a534c345196e6b99ebd2b6af89159a1a6e9195799dfc5f53a528a1ddd7157d23595535e8bd2561a56dd48ca6ea5a76a18bb91dac56d550d3c3ae74999a9e4cd65a5a8aa186954d659da2e8c94b5966e2b33f121c4aa7332fe4661d3423451a74b2a16ae36ca3254a6d6451a957a1b76554e7725) (br 82 (k 6 13 0x36d173450d524a59866894451a2e86a92689a446549265b68692368d342bd33265b651e54465b6255a24b4a35253954e2486a4ea6a2e52da37d152c4a9226469a6dc49992a6d946bd) (k 7 20 0x36efa955b42b8d2618c32335d2425998628db69546899d244c8d3794e61a1a55b4d26624e992bd3f53d4b525594cc2bd9e6b98757276acdfd7527669dacacc944648d34e7e92a674d90835d1aa983261d645515e2c9327d186914a8aba42af15735f12cdaeea9ccdb636d46bd))) (k 8 17 0xacae4ac97ad729e9fcec4858e5b97e46c5eccc4a97ec76b9279db2449e7a358f249cd733d4f5c4c95364249eb2c309fa929ca9a99a949d5dc4f54b592f463a665fb25ae61a6e55c679329721a55e7ea2a9aac97a648ababebed72ae5e8afa6a96648af51cde76db17d4a8959e86d93a34ae4d711a6db0cada68519b661c34a49728d2b40e295664a3236fa0e246a55499e95b5908d6d8db61d354a187596a4ac9a5492a498a4e2a5ae49cbb61c844892730c5534cb21c93230d129536c52a7e4794ea35e9271ae9da4f77276b8a9b9b1ae9da4f89142459123132128cdb4e8ea4291a4ec8d569a4a1abe939522291aa51571e5252fe629dd4ca1a365d98e6db0d9317))))
(br 100 (br 90 (k 7 14 0x22ed749ca71578ba7e86bfc2eeae49cc728d3649d3355d6b6b986b70cf2dd0a5c92723cb749986ad15330c93ab84cc9facbfd532957a566ca090e251ab293ea9bfd3f33d4b9da472511730d26a4aca30cb99182950b491ae93d963a45cb733d234157b1b) (br 105 (k 7 16 0x11727c255195e972ff09d97a27e42d74c62e45d72939374ed176784fa931735e0a10a50ccd455045ecdd654ec49d3342aef437fadc286cf8b8935c91e5398e9393759d277f85eae56ead0d75b84e95aa113e6baf5498b94945d9e35d3f4ce0b1b0d75e81755a429469b35cb99d85b95a42885aca7b3b09d2a6424aab29eaf5ff2519e28cb98b8a326ebbacf4b415fe415af11) (br 99 (k 8 16 0x9fa9ecda824fc5d1d11722e51d0d424c49ba2f1d49d7a286a7a8ab94c4c349eaead266415175c93745cb2ae63a2758648c6194f57e475793adc57d0e5f8bf5c81bd7b772e6a4a7e2e45d86295494dc5fc8c2de4e6ba62bda099e29a8ca8ab926ec3232d78282f4a39ba7b174ad6749d4f24e22ebdaceb749d7b8f0a34f54b9b9aeb3a9e48cb730e4f4914952d2b9bace6ba4f658ec6c24ebd30e2f250b9296569189aaa62768ab90ad2969ec31364f6be2eb53525675ba6b1d20a519b7319b84e95a5e8b5a7d4154d4b311374968a98ae423e0a6d92a52b0e2e0e24da54a912a5c94e50952bd1462a63645a95af11) (k 7 13 0x2e62226252a14a12f63692a7c45c9b8e854a549d61adc5ccfc0ff1730d6e186b78da4a2de3b270b98ba468ea4ebf266152bd28448ea68ba16ae4dd23b596508528e6252ab2bd928aeaf4b3344a0a7aa7a6eb1c5e22ff)))) (k 8 16 0x222b714f5b92d4f93ac30895b986bd2e48290548d0a5eabc45d112ad7a4e986d74fc2f62e8d8b78ec9c524488aa55af56e9c8792733d17a2ae670552c82a729ec5e22ff111505355baa65148895b05618c3486462dd4b0c3958c3a1a8b1129eafa831b286889868dc8d9e2969ea42c315ab2a5aa4b3ca4c163a2e427622c34762e2872345e7e30ca36b91793b1c5e857a5b0520444af451a94625b9448f31d5b8ab2dca95688299e93c8c5b98e8b9726788928c595ec76369cad45c89aa9ab7265fe27a5aadd1b8ea2222e8db5cc724229ab79993345e22ff4fe0a10a5a9462d63a82adcad46c4cd1d5a5fe6ba2e51c457ad3))))
(br 134
(br 70 (k 0 0 0x0) (br 104 (br 182 (k 6 10 0x4e431652beaca64c8445d6e4a50b64a8c1ff399a98664d2c5b9296095edb07f9b647987394c4a346e6acd) (br 173 (k 7 16 0x131058e76a348487334c38395731dae4a5213253193c2c484c9839074fd395d894c856a2caa0a53212958227335594bd66bfc9da968589db0557335439386499aad23256a726bb05fe28c5eacacd83b6c4f4dba68ff31d82a1c8c4ed2d4fe822c647d0e6294c5c3362f1b) (br 191 (k 8 19 0x1fe5e8f264d2c2f62e49e16a333c3fd7a94c847fa4e49d5edb1b646d7acd129266423fd29a59b636d46668db45d823fd61545214a4c930ccf19adb45e0e19a63cec8524c6d92642d5c4cdfeaf4b6728da0c18243c2e963fe4242d4628db636d2366a362174b1e449e16a333c85a532124e7f95edb17acd3885c326963c90b5199e2f529909273fcaf6d8db2f59a1924ca53210c3859ff4b216a3146db3351b418a4439fe3c99219ebd264c99099a518a3335b68d8ff10ebd1e4c90ff5e99f2122e5e95ea324e518d757b6c6d97acd388ec4a485a58f24c98235cc9518bd48ccf909273fc7f932af6d8db2f59a2966dadc5b9b6a319e6da2ec1146a58cf909b6669274cd3f8c93948529b0c1d068d9345e98664a521febd48ccf3264242d4628caf6d93966a365f) (k 8 15 0x504811635c52b8cac2b48cd514ff9ca94b48a1bfccf46e32bd27693ca4949295a98e5db24949575b8b728e7219b0b33cdb4cd17242a8a5249d214a53345ef3af26a9499e8b9b62f581514cdc2eee0e2328ba72a52f5824a47f8af31eaeb712993aaec12ae57a5a63ce44a6426d99a484c928ccf36d29253858c94b24edb3352198c1f462ed4f1295a98e69adc6da2e94b04ab9174ad3dc8b0257a5b39242a59276d99a4ed294fd274cf22a7c1f8e45e362d4c710ba5a7a909b64c9474d1b68ba52c11217f992678c16da5254521b38db484cd98929aaa9f072764ec93214a1c895e3270296ce48bc6f6a83)))) (br 96 (k 7 15 0x10b139524a91176b97656a95fe26653a4685a2ed72b48367917618ff57caf266cf45db645c9120cbb4cd047f919859196656591a92b8a2e1af0b45e621b68bb3e82bd1469399e50545283255c455d4999ce434e77211399dc649da32a1c9dfe3fccf2fcd749e165c57d276abce461aa7490bb92a869c8692853d4e637418b94324d3b59485d0428b575d64ea0a177109babad72146646c9) (k 8 19 0x1412829db0c2667292a0ecf15983af4db48c34ee21ff3f52cbb34e82282a9987171ed0b9884ee4e69bfd0b908242389233b5664aff0d755d4352dff414c492c2d350459a69f9ff254d6831751892c84934c4a15684c92667aaf3f35c9a98e5d9a65050b519312855b1736c4ccd352e76c0971a4942ff9c85c5ff2754d334d51742c618bd2861649db7311732f56585aa66dc860e1416397f3f17f2735c11ebd24ca14e4992b6822f429e8269a4c69bb94961c5e36c9055dfe9ab24c735c9a941325497fa64db9c8bb2941aea97faf4cf27285a76c92725d9933526adb83a4624e5fb24d733e3719))))
(br 146
(k 0 0 0x0)
(br 130
(br 102
(br 136 (br 104 (k 6 12 0x13341d1b15e47834a5ca323d56156995293746d8663ab4a998aa189918aa126d865eaec559862e62e9b8c363cac5598a5097a091b14bd3da83491654ad7) (br 98 (k 7 15 0x5914a6d9865f8ce295465dd24294a32ee933922e908a52358e61a84409166d8a563a64999465796635db65049c922959ae7b67ae41ed775059e4993255986d692b4e4c6ce939c882bed72b58d396b69229296a6f2b4e59120d4aa9) (br 164 (k 8 17 0xa1a84649ae19e529072b2c6912ecd705d308722ec8a528aac950db4092a926c1d094da0f2a926cba4e4c92a8992f51b8515e5ac649c47b2645e956579868f1e42f4c947932bb508d41924c8f6a1b68a10e904192b8a733550c550f6a09fc619569b5093429a5d2354213526c7fe6a849a26ca91b41aa341e5524d8fe1a4812a83546ef440eb70a591524099214699a36c918657d8cafce42acc354abea1cad4265081234932f4ab324e246cd33d8db24c6b95eab2f5466159d5b53250d351569b34c9a2443fed7395fc5acabb2aa63dcacd71b8ab2f4c91b6499565ea8c649659ca678635b394ac8d9a6d7157c33188d1a6999ec6ba730715648eb46999cf22ad76b9) (k 8 15 0xa0d6431d5164902ac92226ac722c814c8710a4a124c9926e34b3cc35487fa66c2ad2c208b2052159551566daad4ca724d565545937925a2a68bd0d5f34d0250cd390863ab66a324cf1339a862db17618accc729aac9146d99e96a6a81b696326ac3cacab549172a4b32be9a959b6b6caca72a0b3c9a8b290acac9c297a4ac95b6d5348c8d24cff264909b659aac48dae95af6c2b92668f869c1cc72fea6296ade359b2ed6335e6a4dee218e679871f29cd7958b914a5e992a35bc1c4ad2e552468c935d369ab1c6495a5caec64b4e2f31)))) (br 141 (k 6 12 0x1862a5434d543492b459589474999cae5412729597e8f85caaa9c9933f272d741d9e498bd2bccf08f5eb5e471914a579324dd0747d86294bd8b926d1) (br 131 (br 104 (k 6 12 0xaf037d0d35a49722ee3254aac2ed1d55a64449224391e4b8de7f89721caf23cad9ab0c23d4659986525311dd2d4bb6c2974334d35a4891548d724632a5) (k 8 18 0x33c4759eb31359ca3ac7272a93fc8d2644fe5a34a3edb0a32ae3a6baf426b61ac8bb4753230d433fd359c95a264c3629433fd51a48811ecad1428f91d2ed5e59aac8d264db23a6baf5722ab575251f15ec3234992aaab36cbd54c849b9325395150ca6cd49faa69205dd26724ce159d196f228cd30ab3ba3e2ccc7508d35e934a4aca8f854d2542286f26538931133a4a765eed45ea85a9166619945ee742eb499c9424e54dcee44ce8b336ccb79448afaeaa19a7495a49da67594d54d0b331d4234ce4a4c857209fcdc8350a3f315682aca93b9728fcc55148430e3eadb68a4a3eb330cbd23eadaab24ab8bd284af186a9a166dc846bcd457a93399f89aaa49aaf4dba18db4fd358f8c72a4bd18e5497aa118e5e9b69acc42a67e599b6a4d46761929cac7530ab64ac77717a63cee6719)) (k 8 16 0x16a5d9422e5924fd56d722ea71b6af22e6bafcff0815c9222fd528c863c5cbf35c909528cbfd9224228a8242d0248ae5312a4c5465b65286dae4a90a12e62e9b8b9639feaab2454a566d861ced8f194cce41fea164952276c78c8a11428cb2546142a3a69a28f2864486d93255c8572242cf264bf30cff5486baacc3122ccad2a528654d453168826d268f9436d1a650aca9dd0d9233c4c5371a59e4c9fe61a842055e34a7636d264c956b9041a84a5a4e6215693aab2672ad))))
(br 100
(br 105 (k 8 16 0xa7a56aac844ec5253b6ba8c9929e2e7f99f431436b90e6399e7fadc28c998b9315447fab54d476760c5c0ae252d348b99e7fc753da48ff476cb390852749ca6b4d574a19a294c753d1ae77a494314f54e629ac5c85cfc54d297f8875bccd7a50ca9c5d3f49c1c45cb914b98a7aff1a31d838b95bc7c544d18e97245daf1b242989772de664cd53a1867ddc5266258e569f3fd1b16f4f89fbbcec50e6295d4e2e1fe67c5d6714526d3ea999ea5276c72e4b78f85ebfc7f9268ba94b935e0f11) (br 93 (k 8 18 0xa323e9f89ba7d1f23e0e41cabc7d6e0ee9f57c3444ed253e47abf174fc8dc7e8a1078fd353d0f6b2c3041ab6859e94a0b747d3e40916892853a157074444f90eb75ecc4216b2515314eae45b8afd0c526bf3752e0e09ba575f8dd248f11f8f2f62e46d7e8fc7461861ca44fcbd94942a8cdd314f55752c5ea928ea629eaaf172533326299c7e0e4cd372de9a1529d2f54d292a6cccceadaaad144ce92aeaa68bcf44ecc499a96aeca62229a8ed25651535744672ff) (br 84 (k 6 12 0x18b5d0da9c96e8dcf47fa3661ab45ba36bd1115e850a22bd26288ab49d5149893aa2ce5362649d11f83ab42b6a2254a14eaeb112b64e898ab6eb39619072f5112754a2949d2b5592f636c7) (br 81 (k 7 13 0x1a29f2e49b136a713950e761feae5ebfd1f11741e920f67f13c674fd6f9d8ffa58db3feaed722f1b08546d576b936b70571bc87276439ec9f9a87b11edb10ecda3b174d84fc1d1b8c83d8aeb90bd2fa3f1d26e8fa2e9b23a871729f5b8b94749ca9447a2e9b2dd6b55e16c7) (br 78 (k 6 12 0x11f3f3fc1c204fead22cb71031b139488b740a4216ec3888a4add21445425151d4851156842a84aeaca9c8b7a4a8a4eeab11485722169aa3ead137110ad56f22b798852a6307514b746e32c7) (k 8 20 0x137638387f9726bc1c49a934315b399f9fc27cad30cfe992dc47d5a8b019f914aa14bd4884750b495949ea325388b4faf5ae3454a5c827e928fa44b361c6c4daaa476a2ac9514f51d13150a76ad9c8d72f51913e67adf0b2621d9aea7898a1491ac90b8b93130cb935ccf3f04c6169aa954f2e4d7232c39f8c42e4c335e7e43276216b28ee645e890d346d262aa94ebd9f9545751d5297a2849b10d5b750b54d93e508955389b35d5b518382f6eb352ea9b095619ae5e8309fc7126d5b518895753ccf068a626d2d4ad6197a41d398e85095ac34750e19c554dd448e8b95557a3a95b755b91927e8f88f87a9127aa12b6b2c30d15253d61d3cac88ca44a14454f5e95ab9071a8a6a0bd9facf238cb5c04da14bd48a542f56e4da869253e524a6a268c7636c7))))))
(br 94
(k 8 17 0x9f21e2254a32ff35d1d23629311aa8c3c451b4665612a2e70f1141e7644483a851946cad6ba3ac706bc457234a3254976af20e56a36152ff2e4d788a32d302153e56bfcd788a0e35e363686bc451b3988ec1c27c9b47e3ab7083478be9fb5c21c9f838429173ca7d53136c388bfd7650d0720ed346ccf4584cd2d5ba330713f4323a6bc6d2214ab721d3f23d0723a4daed462524c8838d67f9e53eb713e9b16e3c95ac546423aff21cb742e0e47d0735e228db4d5e26ea7aae5da6651917525a6b7163116d727d5e4650b9f8b7999a613eaf518af34e3a0f296adcd35dc1c33c9b9169f6b95eb1949a78b0a964dd25298ec6d6ad1)
(br 92 (k 8 17 0x25ca54298d549222a491d492120c974ef36ad0af1552d5b8552a6224b6372b14d5ba3688d545293ed71228d94b1d09f6b95e34a9f634a6b5c98cb438c760e0a691a7cab55c3f93694d85215355a525198dad44d92e559462ad1d2b5322653ebb11d35e2e7fa1625d1d2543a90252ab4228ea855b842952a52550e10ad721cb74991d2b532d3252206724e6320e26914493285464e53233e3629e8fc451b0a7cb62294a332b096a443d236236d25b8d09d88d542965a1e8fa164994ece45b94a25a8bc453e9c850a7c672460f3b27290c7488a36d7638ff5acc320e7f98e990a155a8d7641c6712b67c6c38a22a3265a6c5) (br 90 (k 8 17 0xff20e51932489592463223b2194a8448519619197faa427dae399175293627d5e4b495976aba3bb111d9089ed5e339d157aea7a8ee2496a92596af610d34ecafa4a4247e334d5b9314b45799e6dd8c62485b68b2ca479b0931ce8ff5c6ba46549a6a5a9f119225515266a9d8da5265a0fb8994a62d713ebb16d98852adc28cc72ea9b0b2767134e921a76126ead927894ee531d83951584348b2a8da44de8641cb3312a449943679564b56e33cabb593756ec32956894a329f1494a68aa519e48d835dd3e25a7b27d6e313498bb5c22e67a469ea9433d23535aeaf87651ade92292b7448cf94c7636d1) (br 105 (k 7 15 0xff2221fe83c454aa90a988c851933c2ee22a192a11f88a0ec511da4932af9524995f1b2d22c932ad04f9531731e2283a36b352836a7a9691f8e82698430abc85448724753294a32a51fea922e4b51d838992146122519a691f8da54578fa35e522bd3254ab56ed1) (br 104 (br 99 (k 8 16 0x8e9ae8b847c2ca946586294b32a4f70720ea30ad2a49b61c445251147ca4d3d8630d5e30dae8e852d24592a62f1b2922ca528ca0488a1c116a58394622e2218745177232bd1d8da641bc948b28c952a5838a7b0cd7476362522c952a588a7c29e83a23290e483d24508b6a94655e1ec8f444ad61a628eb3c1d4a58ea76988a51314462e958752ee926d2564c5768515e914c883a9e98aee99b496d515312aea515a52c446194b1b5489695e99c1c53d9f1b94a32b7) (br 85 (k 4 7 0x12a4cc1c8f0d74aa3a2badca323ead) (br 79 (k 6 11 0x14d41c8b95e45ebe9f91b4463e4d5111752d83b0c9bab696a7b3120e8fa9b1d16ec52322a56d5754d4760e2849b254a931622ff) (k 8 20 0x41d3725caf47c2beb3d0d7b52e0e95a6625254abc61a3a7f9b91d8fadc57d1f4749b5b9ae630c55b9ae9f9bd530c350545225312931d2a56f17057cdd1747d6e8ec8c4c51d5b88fb0e0e11ec34762e6ba1c4a682989298ea044dd4b47e222ae57a2283a968fa46c327aa695b414749ba0e9995d6e37941475025051d43bfc11eb747d3f2bc57c1d8641d171fc8f25cb79891f8e88fc450711dbdace0fd1d8baddfe99)))) (k 6 12 0x15e7fa3e4fadcad28c991326bb1c7f98ea916e47e2e47d3583827d533513f532cc54a92aba6a9ea5b177f9ae0a94e95a96a94db19e5b952af0919398ba76912054ad763c447f9ae35d8f19))))))))
(br 102 (k 7 15 0xd711d5791d62857a6469569664cdae1ed1f1a4569068e9ae45ccd0b27218b375bd1f4ce3aaf0458c68b9a66a629338eaed56ff31c3f95e3788eadeaf31cbb8391e31d1b5bd072365f23e2e15a8398e8dcd4c58f88fabc5791e3faedfec30932ad5e3f88e9af3311d57c2dfe126af1bc4d52e8e91d57a666bbfe6e2568eabe3e4ed1f52e0e2be8fa8e2edb0bb8391e2edfe8ba562ac559e4592e5aebd) (br 105 (k 8 13 0xc727647af45697a90b5c28d3d1754a988ad2f5ae6392f1741c83c2c28b3d1774b1e4338f647c853e0c92bcb3908f2a5a7d5a4984ce3a858874fd2c27e6e949375266654e772111d4c59227d32a4cf57a28647a0e4a5074d6ce870b33fa8a998d73d52bfc3c972448894c9665087f9ae792bc854f8af27d463fcaf23a63a6e95a3f4b17ba4a7254cf49f13b4f9ae8ba3ea3528af2e48f9ac579ae52cf4514a69a47d7f87d9d8994e4c98e9ae25c935cc855ab7) (br 99 (br 97 (k 7 14 0x19254974649526054d2e4994ecd711f4ca5b1dbaa5423b75274af4aa1c4389e28a8e8ba4c98337257574a8d68fd2c1ec994e820972b0a8a9d42c846b9419ba3e04364a722c9724ca7441abcc19089092b3747e96ad23a2a4c99e91f4f4d60979ba546b47e96a5) (k 8 17 0x9ea371f45c2247b8ea8c8711f578ae9b52d5c93d27cbba28afa9f550aa36d042a8c2652852d15e96c1e3a9512d5c94a8511d4a90e9e883932af90ab427cad9d84f95b3747d45578af25a8741e3ac502a53eb2abeda2bf020ad4b52a9e8ad90abcd20695949f27341a793aaf1531f438952768fa1d4a53c52e9a2293a9509d5d69e8fa1c10aaf3055a4ec857226ebeaba22a9a951369d0b8ab55d5355e458af2953a871720d2ad57c853da28956646093b212969aa429ece44aa426914a4ed244e55a608d690ae4b3a7aa5c7c4aa43078e92d2149d4f662cf19eafaa69d96752d3d28e6eaba626bc2c5688dab4519ae6d5ca76988859ae6d1863a22c91c6d4a26ab906b5c9474342cbb2a4474b967a168ba6c5ca953ac9)) (br 87 (k 7 19 0xa38e8fe811745b9d4a942c968ea2ea4c8ea1683a3e9923aff1aea2a3a7fa3edb07ac309726c816792661ab4ab08317cd64a946a516e4cd02529567fb1451889524994a56e474d74ac55a6e86484a385af4315862554952c475459e89e43cdc13f4f4752a62dd42b4bd475459bc856e09f47e42c3838b72adae4f42b4c39bc850707f4f91683d2c2ae4227cbd9e8bda5ccdfebb) (br 93 (k 8 16 0x2424781fd2b4f2b46f27c56a471f5bb0c2dc9f23e4fcf48f89d4fc85871709f17d3755e4247a3f071861f48fa6cc348c9bd7c8f94690b148fab56e2dcc383c74286c31fe0e3253eb92f64d49b99aae2e4a9525398f89ba3e9aa837b55e2e55cb75b5615248e93a5697b3713362a6a5bc1ca693a6297b1f2c65dd9ba7b26c5937b59634dc7f25eb6a99352f6af179093555c30c2b56e979b85baff37a9937abc87060ceb5cdc8f09f99adc52667872a7572be58d6f1f2a7179e83193eb725d8709f30cad2f4ce1e57558cc1183b12a56e07d4a9065e93eb729cdcbd93e45c1c6295a2753e19ca9275924757b33a5bfc45e9eaf8b7ba8c345d233164226eabc84874f5337f83fd5f9aa55560f294c843c8b33d5e946d7) (k 7 17 0x26cb30a92adb6208d616e4095283102d71d52a3fcd7628c51ec7524cab568839fe61d2d4a9711f4b9163a9024c91e5995609b4ab3d4a8384a8d6a56b97a26c4abfcd727aa52f56f3304ca548fa94bd0de3fa2e8318a675b8932b4a56ba8c35cbd28aaba9ecf17b50e9ec6aaea2a631747e7a4dd5f47e961ae8fadd471b))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, false), (135, false), (126, false), (108, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, false), (135, false), (126, false), (108, false), (132, false), (138, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.main
