import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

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
    ClosedState 114 238 (0x1020020000000000000000000000000000, 0x82507c9000000000000000000000000000) ∧
    ClosedState 114 238 (0x20020200000000000000000000000000, 0x492507c9000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 99
(br 100
(br 136
(br 131 (k 7 13 0x26b3d2c4a324a2951a2752b1d2ba4a94a9a8aecf52192ab49da662875d4d56729461a567a276abade99a56ea27d462353d4c5254edb71513b4dd1f67aa62434347db62769bc951d9184a8df434ed375fd1f61b349da661325c946b7c29364f53716f33b79374ed332886da768d1fc9b339552a31d455374a42eeab214ce86dd) (br 107 (k 6 11 0x216c14c52312b85a466d97e27cc348e6e48e9f152466094d28d4f8ac74a3a3613956a4b5126e470515f53cbf9189b2fe160da3d9628f53db6cd) (br 143 (k 8 16 0x951721a2b727c1dae73d4a93b518b94f4a91c5316d8715f85f95260942951c44aae53146c545d8a32fe2aa50c2aea725f854a1c4ecaab9a54a32fe2a90ab42944eac6a3d767a5fae2909b72505dadc7126c91966a94a812b5f4cd524d9a73d1b54d2754a19c5bdbcbf01fa1cf64f8b3618d2a956c146d843ab4a32ecb9a893d4842670a51cce8712a909a4b95b99b17652dbd1a5756f85b7430cdb1c6a22fc674689527667c94aec15521867f1b6954d89b85946cd) (br 155 (k 8 18 0x19ab18fd5360c399a6b1cecb742c20a6f9593b276bda865bc8ece48cb71be436f06e97c66d8c635be764ac7f9184e9628297d6e02fe7e57575bd7b8589cadc7314f0b4ecdf5f24a9e93d28d25528a32963a454951e410e6dc68de92c14a32c41b62b3d22a92a7a26e0aa5568ad469054f4a515a694e899ade476728ad9c9ea0b2b176a1d4dba176dd90a7c2760abaa9aa2a7a9095158d579a8b727a58d4d214d63a4153d2772154dba48d9b4f16e9d93908756c5505294cdc28829b4d15c521b78cd284b3294712dcc128843a0a90a4aad24a98942cd29552cf) (k 7 17 0xad4f5750732e49b56c1456a2b1d2c298a7acd0e25ca94284b3a88995b8514db742feba4e8cf9ea9a2e52510b26d4a958e8954e4a55153517e304cf5367b255693d272b797e54d52ad1729d26a5b93648ca554a560a152286baa9e1d35067a9a714c64a49722bcadab097754cc342d5a534cf5cdc452a9ea684ec9646b4a5433e7a696690b19ab3a0a9edbc4d96e85944b790baeae26727ac1995b3d0dbb47)))))
(br 143
(br 133 (k 6 12 0xc358d276e94a5ad5ccd2aea2945b799a69d232465d594b7a7eba62d6349ef6565052fd27b893149db65144ccee432514615a66d74b55c64a36e3b39) (br 130 (k 7 12 0x66a2b512e6b3d7cd3242ae898c8caed7d47ab890a6357b5ac2b713627cc3548993886ea7a4eaa4a3a775d3d8a95689b519a612a6ed756f250b113a4d9ecad678269ecb15b894a575f60cb729a5da7f474f9294ad3d4fd871b) (k 8 15 0x5cc54b5575453749e8a92e55f6ea4f071ba5ab04afb3293c94a68568fe726095528519ac8ad3057e55cb96d8456bb594fc575152a54a2a5395ab6cbf9285b95a60a9a4ee0e951575156ea6a4a8712554a0e60b6dba454b3d345769aad13f576a29896256c9459e72a7a669dc1d9b230ad28c454b59cadc134a59cb0460d842bf7b9cdac93ac6b5a46a0a7707b3a4a4e4b730561276a0c1c48ac2a8c96ba2ba5696f4d1b666c949eabaa0c1ea695c744e4bb49d4a1215ba464f9b649cbb618b72ecad2a51b43a548d8ea550b79ca9b45295ba0b9516cf395a93d058aa359568c14f5bb5d4fcbf36e4b29)))
(br 80
(br 130 (k 6 12 0x9ec5531475210dd369021c52a9a9534a51d4ad3556ce49a89ace55a8f04fd63859bd4f35d3721e72a32463788f67852ab53e1233f4dd871b23a46d354ad57a388da738155e6eb7) (br 142 (k 7 15 0x2df4348c4f99e10ead41cc152a6b371b652a2a9ac9c54d4ad2a6b4716e51d82b5ac222b27a6935a799e50d4d9b95d295154d52783cec2cd6e6083e8a33b83a36c28c123c9941d1b20ea7e154a2bb3741d4f5ec83a9f538a91b9ae3c2549d4d56e5f90d4ad5d485829cac28d83294a9aa3d6f146bf27e8e679ae46d61a786d96e950c153a943353d5392a5c994d34560f65) (k 8 18 0x3746e8eb4519427e7290985596529d858a034d4654128ebaa7630c87b2ca61a4368a950756161aa2a7421a9583982a51292961a4a4a32fe8aad13b4a8c31149b6e8993754a6157556a8b3d14f9193e2eb29535414ed2a48c87ac8d62832327d7e2dd4616f232533946d9e9ec5423e3629b15568a52560ecd0c35691a5290751d4d13f398690715a5fc56466791b21aad19ea7c1d9b350dd295823052128f0d4792949d2127693c353d8389d51a6a24e90c1ca366b6c514956093f4dd21a185fa7b3f27f5733cd749e2a9a84de2a56aba9ace49d89e5fa8d9b0b)))
(br 52
(k 7 16 0x1454ea724a94a5aa2a9a867c34dd83c8ca316e67c2c859b70513f93a6a5356ea193f9c982434dd3360e50c51c9cb09468f2dd5f4e49e96e6eb054f037ab686519833727266ad2a8a2aa9a6a93c1e3a4e50730483c759e3048ea633950e164fc9ea626ea468ea4f070b120cb52761a8e9bac16d895a42ad4de0b3b)
(br 157 (br 38 (k 8 18 0xa71b685afd5f0b74150b4acdb4791d42cde2cd7f6f2ded316faea56414db42d7f872463767248d3536e9a435355c52136e4b272be23efe2168fb795d829b63f97f570b191a523da3acf14d4e68eabd3c2335342cb19c8bf4842fcb1478cedb928db4a50b60858b6d0b51cfca78c667986919b657ccfb188ea3e4e11aa9b6cc3ab861b6e7f0724a69a66535253764e49eae3042fa8cd32d3634cc3767292c9c998b7938fc4796e6093ebe454d324f5f2bf333795f3f82568fa3c947f1bc8e9ba82adc2c5614863a6db06de0a517cb3a38f7251b6c10a5335573da8d7e474b71b68eb059e24a7b30c6f33c92ca50b28c496466eb067e1fcc128cc89bccf9b923146db09612c7b2dd1db185bd8c7f5f16320ebe1f93cafa666f0c67f2662a6c6cf4fe0e77) (br 31 (k 7 17 0x29c85afd5f15d8e87357e46859b6475235996e4ddbcd3028c750b48d1e30cb74950b36edeaf8a728d7f2711e22a8f8592b5760a6d8fe5fd5c5baaecf1051ec8f2c4db28e726092136e4b3f13626cfe58cdb4799eaba7f070a393a0e1ed2b34d3324a51c9d9f1b7074795f4dd0734d333785bc9d073f8a3c94919b6c12dd37b78b741d376792148ca34150b9f899304a35f9dc9f) (br 24 (k 7 14 0x16e43a3c6f2fcbb2714d494bb3f23a4752548cba48eae23e4e9fc1c2172747ade178b741cfe41cde678ad28d079f90c9c95a4356e0b9ada324aac48127f31928ad474b537583471253764e24b2750ebe4946db04b70bc5b93ede24f5f16f6f378fe494c128d7e304b76786f1fccf9b925534a3246c19f8a32466da3cb70bcaf93c6f1fc6694a689bacf4fe0e77) (br 17 (k 6 13 0x91a0f5f2be839a66f51c83b3c2754e4394693aaebf20eb0a8f4f0a79c890a9e4a609664d8db51a0f3f0a951a6eaba865ba0e278539a259c1cc12dd9e3f87b304a341e7e254c128d7e77) (br 10 (k 7 16 0xabc1cabd3d6f49c2f16e2de0ea79fc9295a2cc5f20cf6839473f24a6096e36e0ecf099304a33d8c66d90ebf0273074dd27b19a6399465f0f6839464faf84d54e5996f07678c128d079f87b42cdb21ca35f9dc9f) (br 59 (k 8 18 0x494d34cc92c9c91a4f5711e608439b65f519a65a6c699891ce525938a32dc6db049f5f060e44dd56d1e23d6e2e286d1e4a28f253755b17892adc6db049f6f10b9389cc9ebe42d0536ede6f16e7f04796747929471bcdb60946bf11d9296e36d1d60b3c9289608f17e0b253d8de67858c96528594624a6ec8d833f0b792a9aa18cf60947372466d8948963da3b6328ebe23d235b85e2466dd7c9e2c6d5d7dbf4ccde3f9ab23ad59cc94d8d3367a7f07) (k 8 17 0x2d50d0f6439b6bf2d35f0c7c355d8ea4698a564ae4b6f34c4e61a57d6faea56474db42d7f87246434dd9c9465b8bf48d3536e9a454dd1631d36e4b27135afafe286ada168fb7935829b657d0b21cdb3f97f572ba6dade69ac60b758c8eaecf135ab8a6c8d29a3d3c2b55d535153750d9c86dce5462530d375824a42b562b0c1482afd210b147b6ca392cfca78c667986545b6546462bf1d4c4afc9447c66c61b65f2466d9fc91a3e4e33c92a4edb30eae1ba5ab6c7b59e7f07))))))) (k 7 16 0x41ca31595d4db5bcbf1fccf4dd3f928bf121319b667c34b51865f9b667c54dd608b53746ed7c7f33e0e26ca39635f1fccf5bc8c1ae8f33e4a07f3f13cdd23d465bc2c47a56b79255fa7e679ae30d5342d8f21e6e24b0b23cbf36d462be67cdd6f05))))))
(br 110
(br 109
(br 136 (k 6 13 0x1424093a5c932b7132af03d8ce9f2442da74a15c8b91c5465445191e8d5784faaebda67152eaaaa2a62ce49ca3a615bc7ca706f1fc9f57e8611d5b97343a7a3e2e4b729c92abf6355e7707) (k 8 18 0x4fc4fa8249c93a3f2954c94aa74d51c93a8f4112751eae47d4733a87234c92333d4782a3a2528ec7c774b4f739091a9e99a6286a2a2a4c38fa66728f1574ce76918a4a67234b52942d3b4ac276cf57e4695d5e8e1425cc754724696a929da3b390a7a852d2be3a958ea2be774329f57939272822837b94a3b3915f54d4715e61c8e569cd5e3eb71474cd3b8faee0ca3db0e8ac7ebe2731fab84ad5e8fa64a6a52a39fa4f250b6c7ac647d7754c7b1228d2069a266162772747d4742c4aa2a81a084c9033f47ca3a862ca759cc9e522768f1424d946a78c32355f2729a92c7e3ac1038955a6903234c95527c93a454a47c9c93f23a0834a0c770ea33c7c3982e94a38a72a996a3e9f14e13ca79c84f4189f29ceaa194853e86a11dc27e866789cd0e9f2d14db7a9f27139a7a4f1f28693cee3b07))
(br 103 (br 130 (k 7 12 0x15247d66538a3a9ea929cb9152619671f3d95f1b11b55d475089d2a55e2842ca4aa98fadc1431b14a5cce525c0ae62a49ca9ea11a547ab89712e66d34d3af661c6c54923258fab44e94a0a6b73149b1a44f9fd422dc33ae50226c8d8f633aba479fd2226da311) (k 8 16 0x9da4739282a6a73570b75ac5c9ef0a4dd6b1749b9ee5a2771f1fccea3c4452a2a808a5508aea1b4d204d1445252a87b23d2249462a8252ce5524a440491528eb392731d42c96d5c2b4ea328a3d754952c44f3590c549702b2ae6514d14c63e968a114da48db81143615448db45018ea829d9254fe164cd29524509235d292409a2959a4ae94c4ad499baba839fe233d1495351a2d545316529d929858c0a37078e855244d12e45c94375194c588883c44a992c84ac89b5469a4691ba089b235511323db163a5444c9429b1323a94a59b162211fa6ab49bc4616cd)) (br 97 (br 130 (k 6 10 0x88a366f2227f236266a226491468a13456eaf2729293b5ba7c2aa56a57575b8b7546222b4b92664a2dc9bd7d512a3858dc7c8f95123e72614bb99e362e64b3f) (br 136 (k 7 12 0x4a491a7296a5290d0d6318fc3ace57aff3b2c68d89ea42b729a9d9bc959763397ede2935959d3d4853e0ff43544929c49ca2a92add5f3713616eaf5bc4855b8f17e6f5729a9ea763193b46d1e5753925cbb4fd1cb2a4a2e4fe55515494a5468a996dab2ecc2aeab294a92d8d9328f5728f1b5b95d25ccd64cabe1c4aa4266dbe171f) (k 8 17 0x13e954c90f670994a99b7509ba928f9fc5b10250b34911e4874cd644c8af2af1f4fece26487ac856a2a992351b66d04b38a0d9d01a6acaac83dc9c4c9fc9b2359a20359335673ca94aa9555151b2104ca846f27c46abe868d89f2bd7f9d89da7c2de5a7f03fab52546d0712a35b06865babe6e0ff3748c9ba852b5953b0fea196e33636afaf98316f3b1324696eaf15a2568dadd5f5f09ed7e929d93b90a5a8f08dd7d8357a5a7f9389dadcad1429dd7c56692a9a5a9da3c9fa38c149492a344e4acd352a4ae7a4393dc9adc9da8ec9b0695c9e3f1d2e259493cb53b2731f4a89946d594391f9ea4224eafa8e9ba7e9547ca3a3e4f23e87486472908f4ed4a4fd5f47c39a7c4fafeb727a90a7e8f16e99a694723d3fa18aecf4cd4864a23c9b1740fe3e2654295485830b))) (br 133 (k 7 14 0x51cee8fc944aa0a90892d8d7b4dca326d3e478fe247474aeae5051153525474ad0ad43d742b0c36f2de58d6fa6ad6929552b6ae97095c14a5505552b6aea98f8c19329dd5c1fd1f8ea8e47d5a2b547b7d3490c964eb7) (br 130 (k 8 15 0x1bcad23c9c95b3b0629ec9b8891e56c8c5ecabd3d239595a5da724ee3a0fe9cc44a91dcf61526292a50a0ca0a7a526be88aaf2b1410f4974388d15d5e52ab452a82bb14292c763e13ba7ade8f91ea123eb90ad4963e9c92523d393b942a9a3adc47d3726ca99d8c526ca991851cac7f15795a3b1f12e54a734712b58d1d8fa8f675ba6409162936699eca323e2256825d475c937112bd6e48d1d4869a928ad28cbb23ca9222b74963e9f13f3f) (k 8 17 0x1369f2728aabc28ab31f29b6f1214f6deb181ed2a90a7b6f67c5fe5669d8e3f3b15e58d7b21e3e2c71f2bd879de0c57a3e47d0e2be432322a2e6de2ed15bf90e0d68948c9f28d5f7715d454bbc28a215e9dcf451b797b2bb6321eb230ab7dd48a9439cd9cb7a733d2cea4d666f5f1395795f48cfe62d63256b1d4ccf95f238fd5cc28a2576b248487a988791a764ad532a6a4d64566a73d277219bd3c4c84ab4499284c5306b21e4bb1849d5284b8b352a544fa6ece0969da544fe1c5f2649b3067a5c85d92f594b50e20cbb12a52d3c9f47d474713226ca51ecbb5d52a292409a260d649da6767358a1294811e44aa667a2668aced462875317699c8e4307))))))
(br 96
(k 7 16 0x4744452b152344a52a3289527a9d4863a4f5298ab0d0d11d61a528884ad1512cad2447561c752323a8ac2d2a51a94174acce51b8ea522962216e85c751190b3c142255212c55f1d9b850d5e50a5b1d93896c768e46d234859e33e524a452c349d454a39ae4ec75b612ab133d452944fd4358a52b52c225b4d5866e93c745899ea68d757c9617010698891d48511678cf4449528d4ac5)
(br 104
(br 103 (k 8 19 0xad8fa6f0554c8fa474728f352433b0af9bc2c8fa7625a9d9633751d1f1f88d1fc4d96643c2eae10f0b51d1f298aec152d4d448a944dd1f82a7b154348aad56e28e9fa168fab49d33890a33054a44dd1f4ed5a9ea0294c550d38896ab4f74d28e55e3e56a3c216b755c671c50e20c50a3ead1c5624a442d6e33c767a2d4ad3d8ad47ce428456abc7782850c150da39479a94912e3da734f16e33abe3a9482c49f2d4f6478b956c163f1b1559e935514c5968b70daad23e3a0e24b4a943ab62a2846292e438da5482daa52d4d93720d4247ab60a414629c45d1364b90ead29238a3d4a2b53d1e5212c53b1122225a8698b3916e62e056f2a5624d462c449ac764307) (br 130 (k 8 16 0x4b53b47c8588f2be46a507b23ca991856c8d4a0f71f0a53dcdc6f48e771112d48e6e9f95f8f857cdd1f88b0c4b53d5291a11525cd3446fea5568152971bcd352c44f6478ce9f22237a1612b47d3b52c453ea314a5691e9f95e15e50cdd3f12952c7c5a5374fe3e50d1d3e48c9f2b47b444d747d871b27a5696f58d33a695f2769f2bf7b48c4452dbda66149b7c75559dd366e4dca6ced334aefe17b9ba66afd36ea48d1fb58446f7375cd6342c9bc8d2b2be5769b3bb09110c38a89b9194aaf12b4a6beb5c7e364acbd96a859fc2958658abc57a16aaafeb1897665855ed215694595c7eae1436b48d3b2769692b11b7158e22b58c0abd4927b118d8a12c4afabcde9e25b235a53169c96a3288a3f4d23f7f08d316237523f6b22361222a48ee5363f1b1318fd5e8eb7) (br 97 (k 7 14 0x11b284af23c4d62248e524d61648d5b15e4fc1c8f9ec2c66ead87680ace3aad16216295adc404ca48a568f28e8f9ec1f8ea289625d23e9385f839ac9ba3e93cf63aa5083ab483b5e8f4ac7b8e9274dd474fe6a4751f8d93b4dc47d1d1f8884a94aad85b344b4a18ea2220e8dc748fc450b66911223754391d46c8fc467b1527248d294860e9fa370d) (k 8 15 0x23d1f11e8f90e234712a4c54a8df3b11d9a8e26995220f1d2d283cb53d62a7c669072b58a23456b163b2313da3a0e1546d12e3791a968a36992395a963a4744b9772d052a1ca32c5218e95a6113996924969b44e54a59cf58a09b47d4fb3a54c507b4aa946b26f3d0da52a8c4b52a6295b078aadc96837a963a4e99a1bd1f0958fa1c295238e98a9f5684a966ad2d51e3149d13ead405464a457a1ca91665bd3951d2752c74a6a7a8ead4b4aee91966c52ce2ea959ba7a51c556f0b))))
(br 128 (k 5 9 0xc3474216cf5296225ac32bccf4963aad19e33e3b1b216a3) (br 102 (br 109 (k 8 18 0x49d4f57c6f4fc5388ca2b4d48d052c8aba87236b8ea14d064148fa0d1d0a958ac2989d482b5d4623e9920531338a509eabd492867e4f64ea3a9e42d3d8fa64e33911d48d4da4a5a7b050cfd4753d1f28e728f0cfa3a4e9f842d32d71af2757a5a4e63e8e87735d2d2bc4ad5f3f47d1d4792d4fcf72526a2daa6a68d720d63508ee8f94d1635529a9a854a0c4b58ce6764ed1f4b451ae4a18ec1c8e8a9267315351511e578a9a7c8d0b6b82e5ae33a3b434ee0e45467a2aaea7b2b4763f11) (br 103 (k 8 18 0x11f29a90a3ead29a16da6d5d5a1d52b14d4353252ab47f2315a4b4b115b4d9194c4350b4c91a672562853991cd428646998d296a5690a3f05085a6b37298a7ce4cf1d11d569ec56a3c535351dd2d9b8ad8fa8e10e52abc4d51cb147e0a8e8f64b5230a71f4751f25142568b11d46197258ab4348a98c95a5c9ee0a4dd479a84795aa11dd372be3b1b0018563de0d6b9593552495a3b7799a465fd334d676544bda16a8cac62a3a3daa349237359b9331ed6b4ec604a5298f6b5cdece10e419324594c56c6c4d916539ec8faf93b58d1b48d2b1214d55a9c89dc2cc32c65737ab8495532b18b874d4314a5266cac498771083629a68e3151d42c8f18a929739d15a339324191f871528598a698fc443a9063395a48d2d4dc58ac2a8cee3a4e4ad4b4a12369dc766a242aea6aad18a9ace49ac762307) (br 97 (k 8 16 0x10d4b40a28cabd324693950d349c9769595ab10af9386711e95a64ad50891c1e5a15a90962af2852d9b9072b5258fc7496a3e284ad47d2d8ed1c28532338e23d8af2851f25b1d56d04a1a4a8394747c57a3f3912d47a3e57c1c58c963b3b27263daf57e0e15156a56af524a14566e4967e57d3b15e50a761da5b274dcb4d1e3b350635c46f2be864e57f1be7626a2391aaf18f21d327f9b84d54258a3e8e0a2529429b624b12a63f1115f2c46f56846abd4215b3914256c6c96c967e13654962ad236a14663f0515a4b96146456dac7e2b4a64d47515e2867ea3a3eadab93f27e37ab54733856cfd47a192715e37a5aad51d1f9291f51e230b) (k 7 11 0x4b4a90df3b23246562445254e45091f58d1d0f0527615a8dac60b1d1425295a8e98a14c4795ed7928a124a50a223d8c556ac42369fac4f633a34578de444f654c691ed1d52a660b230c54953228f39509111ed252be9392d2867e21c9722e3ead15a9f8ad3da8d630b)))) (br 91 (k 7 15 0x445574cd2346c57a5a8882692b1119e3792a3f9dc235234194a51abd224b457a44e24ed2d3c89cc8c88ddc4684ecf2cc88a5a97588c38fe4ac44774c84ee2a3692e67a465d9fc52a465da55433730a2775d918912859e59885a475727691c951b4b8b92844893250a5656d5c56c6e2a48d771f2ae57d6f53d1f9196616f604bb88a7eee0834bac488a32912859f47) (k 8 16 0x16956c2b5620feb1ade57a3ea51bd478884ccfe733b1624b446a5a9cac45d888a14d44de728dac4a9568a144446a3a56ac533231225c9621bcbf2bd5a438912a4b12b64a13a8ece5330b14656a4647caf8d92388813734a8e7b46e7a46a5b1112d9c95e8f8af8d88d4b622a317f46d42ad52a7c27d52489722a4af2c4a112250a749a8f658cf495a672d8889b25c870af92a368f86929622911e492a228da3eb10fe439221234aeae1fcde7227caf26e36a156b3c27532264a9929155a4cf35e22db))))))))
(br 87
(br 110
(br 131 (k 8 16 0x669a6e10c18e9069c9a65dadc93895a1aa69da3649d6fac93b3859ac333c6688ec447fa952928d6e22294b1eb7498ff55834a3ab715652b35c2236ab8b79395359ce2951295a64eaba1c8ea2252b3586296875459ed109da869ba668aa5b4b6897661a7c21acf34ccd70a524a5a2a91826893e44446d5352d16869a31d4a59e28627e6ea9a3693c7449e3a6793f411768da3e67ca45684fcdcbdd0d1f5d9a2abc45864a54d4454119c5599e5497191a9abfa229114148c4f54d866999a30d116895245ab42465b93d534a93754cee4dd274a5a22832333d171d29661a7dc3212a69d96a6899a345fe1a2ff4ed873f) (br 147 (k 8 15 0xb3346b2d09599dafa2ccd1528a54868229652c30a9346768ea52ab12155c4fd2a68d0d392eb1b61890aba46ab50e30ccd2a5322b487528c155c8c30d0d4752aac84e676acb85a24748d909523469a2425da56820c3b3a1ae12a52194859d86d12a4279863bc8646b707099a55b04d3314c3139949c26d868a52d4b9458c12949911eabb0d664e4b72e4c5304ad5488ea948714d4e63a59d5d94adc56a72e1156c168bfc43932528c13494d3fd2929586a08a5276e116e60c8c34860ce587293a870a824cb04a34886096e688b761b8541958a518953d4d4a94ad11a29dce4b912a4d8708eab4a426b4b83ad34959c521558b712f436191a5ec6d245339cb052528e3adb) (br 127 (br 159 (k 6 11 0x292abb0d310ce298c3334b9a1aae4b69aad23ca321a4c88d61956203296db0470a9a30cc5829462af394ac9f6d8c327cc54ae7b25) (k 8 16 0x2e4c52dcc109cd4eaead8ad91a7647d2329ede5fd5728c8f99acc99a7698a46949294cd3b48e86253434050a4cd1e47ce1ab8b7153524a55b91f1d23e9da672926e9991ea9a46e19c89e8c39c93f1f4745a57157697292af434ecac99a27ea6bda93338888e8d247622b7334ab60b444e4c196a4a94862d2c993052528ccd99892d5c95334c14ce470d2de5dd8727280d5ca799833947672aa51afe928e19cd5c51a4a878fb6c62ada5490536e860d1889836733aee2b4c12cd4e5ac6729d673b868953054f4276f62da556e2f6bf8d11dc618b6aca556e19a9527cdb51c445ba6e1dab251ce41462f5b88e4394e16e51b14d130466982db31e53b0ecf43a597f2a2971dca719c678c135956b728c12d6e53d0e672b)) (br 103 (k 8 18 0x54d4f63d7f0a2d2e3e9d8459674f56e37972662f6484d14bd2d4f14d338fa47870b788a3e4cc43916869a25bd3e3692ddc95a363072b54c4b936db5bdbca72221b7115bb4eb594b5acad2de3e16f1f48e9b6711f2a50d5b8699b6b743a3653d7c3454f9184ad4f26d6f23495b602bcaeca46a8241add254e4ad82853e57771a365504c38886dadd3944677572420b94f8fc6994d5707e29a92b33462214d42accd12a6362847091a871e415a441cc9721dc2a8936d125668a429f129929238daa55a236a914b21e569f236b34c90511d54d264db456f3715f82a76a6a5248d4d5042d673294c921415235063646c709363755c67099a091aa9129a6a36d126ebb92e92a7d5b3f) (br 159 (k 5 10 0x15a5d93e4ed239ca4a2ee3cc8eae8db849294634637052569ca4adb) (br 143 (k 8 16 0x2224793f531524f8c11779592ba9b4428da262a7c6893f2188adc15368ade22ab13e47869c852b67d335b90e55cec13f114856e34d25a9a7655ca44f9492eed170c8c23c1e48728d6f1168a9259c7416e51b148b3342469f5bb4491ace22384ab1a2b7a68b3928c52a4d18dc1452c91d5ea6628b720a52a52888b3dad671b246bbabea9a0b579585c52aaea4b115349baa659c1495cec8dca6421575bd5a47b851b30495ad6a694d44636abadc8dd45a224c29dbc9913959e96ad49488a72c9a4ab74fb0c9cb0e66ace2228719c8f28cc14944758225a9f4ad86b7a596b5456723a30d21274ab95ad64754130e7230cb94fadede444911c22dcd23856d5455f61ce457e22529c32b50492c16aedb) (k 7 18 0x11d5353b48d2904ba24714a656508a5a372b619211e57611a5da532b52583111574e425b0e56569215dc141b4d651b3e2552170890a260a349425c8bb52c274e15db0ea5a4b21618569432169a7c4eca514d4e52a5694244b863a29a9ca76e194a4603d55eaacaa9a8e8da4ee5a951425c9c37513d228e1bea9a3aa149e87f43c54a3146a58883bb0ca6c7424ede99a9a9f82b4460a0aa9)))))))
(br 112
(br 131
(br 102 (k 7 11 0x12747c9dc8c255333516554ccf30e6a9da0c618c319e61d4d6654e7e5487f956b154cc368ce49d8ea889234eeee4399e204a524a8fa96874ec86a428fb3ea60de4196a50cd486aa68fa7f3b44586ad12727916598d14dd39b7891d0cc1967370659ba876b618c3a98b528d4b9d85a95a46acd0d679571d) (br 134 (k 7 14 0x294852b49da8219d4352d3f46d3e2ac90acec79a3234ee3a1477f56d2556b145291a296aa16262c8d530834aadcab8e91d54d2356b044cea62dc9391b5c28454d2abf90692ab4a55b966d32829aa5210a5493f212e6b14f6662b49f476369db3c2cf43516469ea4a59cb3c8e3624694d0d3d4d64ea98919da7ec3) (k 8 16 0x12948d3726e9495535e7b211fe9dcfc28d5a4eb4433dae4f91936810a94db5194453e9c9b58a35e7a11b4fb44cf30c465114fa72c54e8c534d4a33cc32369f1214ed114f8da28d6645b155b3518a618a5a7a3cd4d6618b35574d730d3ea48d73054b9f9350aaad4659aab446d654d13356c46420c135d5530e42554659aa7ead54c946992716f4b35ccf34c819a9162ce9213b50e965bcd54935cc34f85bd2756b0c5bb4ccf0cf56b04b109baa693cf5796199e9d16f61a966999e609620b3b7b0c4d33d3a32d5493827967232ad534a8953b893c8d4b54d164fb1429693d558a2de93d555a891a644d26422dc49c8f4e92244c8423c935a8dab121ca3162339464ed232ac9f5aa544ecb7a590e4464258946c528a3592a4394251ab5a31d)))
(br 147 (br 141 (k 5 8 0x4d5295049a8c125cd18ea52c314a60a9a9fa8294d7c282abd266a54919535354fe1b23) (br 146 (k 7 17 0x10d4fcdb0c0cacad4e5556094a0dec359ab616acd52d219f82fd8259a7f2b4e5b73b0ad6088f599859dd64568c3869065d9ae6dd34808ff18b3b36cb7b295a0f2cd2d4c52b4d24ecb736d62112ad23cb761cd45ed2b869169a8c321d7728d662d4c128cb76dc7412a54b04abace56908a3295b70b) (k 8 15 0x6da1b6916269a826da94969b72325a5a8b3255216282b6af3b2769fc8d29868db8eb041075535cbb86a7a23246a54cd8ea5a4354a2331d5a91d2aa9ec843fcc335cd34a94b0d4b424dfe2290e3450d61cd55a13a5d9a25094b0d2b42561a9095a6889134d6b1d1b72d5bd342b65a12b40676cd9e98a176619b7290ff30d5a5dd34ad982a6cec3155a55583238698f2dd7710d524b72788696ac13bc8c8b1865b946d116f2b095484cd2d58251b6e3b431a20ad688a76d9672d5a8ff2767a276a0a8cc12fab2a32a093aa89634d1a256cd4afa9a4790b569833d668b73042b6166196f3d628d1182db4d63b39))) (br 107 (k 8 19 0x12b2a73348d1b062cae165583f6d882c951b30511256ad67858a82a9c8d1b2472b5bd5cab95719babb3e5654e662d7578de5c15325ab9a62ae5db044d54babb3e5629a9aa83579196b1354ad9f5748e378f0b7a9aae2f6a991ac7d5cbb91a9655e16306578729e55e664446d96e5e533a9d5cbb9184f22d6b27e377f22295a169196b48e360b56d95649c8c3458a82c2c55a8291ccc91c6eaf7724aa78c155cabb3e56222b750d57506665acb5d5e376f1826794e54d5799856882a0c535b94154d27572ee46246b727e37672563054daba1626a4cea695d5cbb91d7c56a4a48c60a472b0b7a5a3669cd52a19f1b11b4459f214ad3e16ab74449d12167a464bab4a36892d2555337040ab50d4d5414159e4850520a629a293918afad649b3d534f88296a62c94a3558c1275b73f) (br 127 (k 8 18 0x9ab350504f6434d6696a5d97e19d6b14d9e435216991f4b521436ae62895b35292fcc534e86ad14a435212659a4ac9f5a966335b65f976435a6629536250b152cf0de4baccb52ec85afc9aa1ad309721d66c527d5a13f4ee028f8975690695b34bb10ed347c9467a5a2ecbf36c9592847ea6bba16ad1672b2ed9a25c892d2ad94a9f1dc95aaa95046ab6aeb362c4453499a56b3669624aca55a9394adb619ca75f9692cd8a4dd6755cb316686a42cd2aedb9fa8c2c60a86886a944a93e972aa56a5692a67236297620ad143456aa59e494b512b0d69adc5d4a555495a7e1aea725568a5465651772515a9c9b74d668ad1b695c956a24424d2e3bacd8a214c5234ab8954b94ead2665396eb3a969faec3ba4a5bcae1ac1) (br 95 (k 6 12 0x139474bb2ae8dcac61a169dc8496a4adb0ee538b348d7757c97246a74983152295c9495c6c166572a6ae53ab58629c97859575585296b25305b73f) (br 143 (k 8 16 0xb33447706fa5a7e9718292856acc60aaa9ccfd2115ad19b9234e56b0af4b4ccd34b830d5a429334b4394c32f3f52cd329923c393f34eee1a290ab499242c19b8d360d4b166909a3372b8a5ab49943dfc4fc20d9e6997668d355a33c952ec4a95a42a9a82b344cd6667b16222b4b5242cd2ec9fb14d336e4a1264cacca919a44a5a92b6d826713d494a6a4acd888b52452b4153227e4596696d3485a7ea0ce4556429fc955a33490a56ad2d44aa4659b1583570cd2d5051a2adab834646259b655d5cce1b757344bb438ab4ba3c445392a74d688a54ad3e929114f52d4954d33cc1909253055213f051831d495b6b71113067a5ba52af84fd877712b619a36b13756b3c526575f829054f59a60d4957e4b1b) (k 8 18 0x1235344ae0a9694d624b5246ad8eb444e94abb26a99a3625497476d24acd127a95529354ae46c516ad30a54a952c12364ed2b1164ad3d4350143c6cc1bb8674e4c164f0e1a254a1b2b2735314a5ab6d6e26b2119a2a47e2a4bb110d62cd9a4464227cd12232125c87b5ab459a429924a4e5259994c5299a4855d20440ab3352a425e0a90b455a23a9f404d12a50a495331b3042c55368a822b49d29552b79b8b6a93114e54d69d6b266299329c94bb58a95b98337b3869a9a91add6b46c4966a12b829631b68cdca7af891add0b256c14e4bbaca85c4495c6c44895ab456a745bc14a55491146da207f6689e3992643ab49959cdeaecf0b51455393662a164a2ae68953234352948425efe25ed633aaf25272a756939066d04c39baee33ae6506aead246998d88b2a50d36d833f)))))))
(br 102
(br 109 (k 8 16 0x52a055d8ec9d4f4fc8e8815755b93b5c8ca6695898d5479216a0a949acfe4e4fd4f6794d4f63e48d056b93355ca696652a632753c4d64eabcfca0a3b1f35d46284b12026ba8d0b3911d3fd468fa3c9aa9a8292356d4d456161537f61d77264a355dfe4052b29a4ce6a82b5e7e1332b2146735c2c5471d9384cc8d33414a6a6a82cfd5f3fd9e4763f250ce2422a43f99a5c95a3b6724a90941aad5dfea78675052b1338ca171d8f8b113b25efe338d12954628d334868692c74a1aaf2b165368cea1aae47546476673993846a174d10a92a16b12aa8ad042364e67c75aec112d19e609672b7f899bfe3a53515152a8a1682caca8a171d8f8b12355165d352aeadafebbace26b57afccc25e678715f4ceaf43050e4a98a3c370e62d9e4d1abc8c9ca86a7a470b2a2ada6685decab8fea899e99933536be85dbdaf11) (br 103 (k 8 20 0x9fc941dca135d3282d5c91a1642eaec10f252c448ea231b0d326d0b569054450b6b8d346e56808a694e9bc8cff5851d4949923a91c6c6bc1d1145835e9a994d51123688c74b22b4c1444569ae95c6d07404829824163688a0e8b368c1445073bc8424b23589fe5282c9423e97253cacb594a3c9d4a7a3e672d63cb5e2212b4fe4a4fe37051058da4b35043c847fb5861cac6e3cc455a27a88b5c92ab53219cd72b51183aa4476361272b2147514267476221731d19d558389321c41c875295249a2483a6c55c5b408d28390e338de1bd074da850156acc91892ac51b41c99b2ab241e7655c6bc6cffa081ec942c64661c1d1b9a94f2369dc1e3b0d) (br 97 (k 8 18 0x53a0aad42c8692b48480d5d8265c9755e4a0ce85a96a1d5ca756859cae22ff21c958ad4052b548c16895759cdc54a4295b265da7e4e49fab482caeae4fc56d5c5657d1947859c155f2d6371f08aa66b252957566ca0a5ad92e60ad30d2cc46ef6d14863a3fc8d962d12ce9a2a52b50d3946e82242589532555d3946e6a4e5439d86093d391833f2f62dacc36aae5ac6c4e67e99918a6a4a1fa3a52ab490a64c185c9c296b2a98bb589192cc90a369a20c9fce49faec5dcdd5350c1fec7d6c9ea9966b2977239a9672ce761a3372e62d521a1a6e3feb62b76791967599699dc9ca1aa691a6e62838a5a9bded21544c56892754d6686dbc59d27a19839bad71b8e8c6cd4c518a9ace51d18a9aaee2307) (br 88 (k 7 15 0x484bb4ac0c538946d1132a955895d4d2349b5c2648f28e4a60a7288880977251770717660c464223a5dc1c8f264a3304928ba42946609a681132519828385a9c5a521e8628e6a1c8c18ca2e1a4ac83a0c21e4aa0c055226a5daaa8ec1da2ff08f28d11485fe688ff46c99548ab1ddaf051823051128d43458a3264ee495111ae99548d7294ff28da30b) (k 8 18 0x4ad1d1a25488eb44a94858292c9c4864e43afc21521889214cb5c1572b4951d2b51b8fa6e345af051662c9423b8a142d162861a1a511202576888eb450d608d11dd0d0ae3bacc661d483405521a2ad0592b6f69994307444c128cde0d12a6caa6a16a550422d423c9724a845d0d37305a31d17695c4505558a90471fc9c4769a474ea9d9530711e42a5c7703f1d50556a4a88982571578888ea83271fd0b2a5824354608b93adf1d2a60eab4091123c1de3b0728c889433152742d5a2b51e1d4ad2ed1d83946a543888cac50a0260c84b32a51a15268b051122ca30695691e608f24495251a95262563a9075d95a9fa5460a830d2a44ba424ad2a4761a4ac7554aad32ff)))))
(br 128
(k 7 15 0xdb14a58c750d0a57f99eb521667a3a52ab46da8d1b1b6619323fc3fcb16199e6dc741dcb733db72552814b4d57d294ed2b7fb6c55e762428d4f67e8db3c2964e67b0e1a0ff61a54678ff13993ca4cf61c34b314ad15a852b0ccf56b042dd5a5888eb6cb52b582b9)
(br 83
(k 0 0 0x0)
(br 96
(k 8 19 0x2526bc2c4b5b62aa95a5a3eb6d4a51a7a36d0b3fd2b151fead05ba951585a467fb14295b614adb485ff0d11b41c8dcf4ad6794a559495b4b92b5fe4f44f61846d8a85b3c5a8eab730e420a12d5feb707520d6e9346c83a3693a2a56b0d2a157275185fd3b2e4c9d6cbfd243aa7a1d7124bd0c9ea93395ac9c2dca350d6ac2aeab2aaa3ad3c14ab7a7b3cd71275ac7c2565252ba1ad64e8fc5456e4e679fe52c3425649ad64ea79152d63e16eb51bc931d5ae956dc745b926618419ac839fe9528d4a0a39ba0e8fadc8d8d690b3cff628cf30d5b11)
(br 104
(br 131 (k 8 14 0x16290ccc5698a206b25292a908712dcc358c8c2446d5152a49d0e5bd1b142aac9c5190862c8562151464b79dd2c58a971b679471d296a6a425689552cb112a4e54b4dd6290ad447e52ad24258a763a26a7528694a8a52e6f1d294b16294b4852913927d1d5a98ab12964749f58a961a4a51d13e67d9c79095529278ed2e2aff0ad274274ad90cd44853b619632d628c32dcb119e5bd2c2c58b6f34e3a153a5adc5a533a5a7cab0a92dcc5a5b3cc328e2b11) (br 141 (k 8 15 0x1354f58a5295a314a55363ab747c3225cddcb15ac605778e88917ca525d3e58cdd6e4751f16e52a7d2627e469f88aa46abadd3f26e9192e9fa7daf051550db714acad829155363a4549f9182b6bec1c764e9fa5215aa692bc1abf054a63ec31512a49b82a1a6286bc166a948214c582cdc9755cd70b14e9ae52c7467888af94aa6a6a91cdc9aa537714d4d5239b8cec3088b15359babf1d568d747c4ae3a9313c7726d6ecf) (br 136 (k 8 19 0x519574cca34ac542544f21cb14b92d4f51d61b12c50814a8973ca4252ab45353d4b4ad4f86d2b58658c145bb26b594b09726ed61ba963f14ca5ade6e2973785882a2b379196b9d8bb99c6dadc4b552628ab5bcde662dc99ad737af838a723a8cec5294958cf05186bba16adabb3c23aaea7ad2b12b72a4c3274d38a869c754a254b9568972aec32b58a5758d09595b1a5dcf469d34339b430c9b2de6e4a972ad82c7c5b9864f97627d7f4ccbb1c48f4e8955289acf49559d5a4ad5527aa6a541f45d4fa946791f61ab60a12485634aaa573d174959b44853d3894a9d16e4f92e21d4aad6282551538b141fd454cc6d5ba9490a669d23c4cd9e4f98652ab63aff05727d0b5b9b633cabc8d372669bed491e249762851b163a16f575bc67b14d30b7316af238290521699b3c67a7d5ad7) (br 81 (k 6 13 0x12925252cfd3b47c6295a24f153156e8fc2c286b5244b3575b65895a36d6e2dcb12b63e16a4ec9d154adaf1d0a5a57372ca58907572aed75b95b05) (br 156 (k 7 13 0x30c61a948e88752b3c4a69a33d3796a8a9e88925c2d5fe61a4629e916da945894acf8e9292e210a52c48db40c744752d53d1f4aa7a6da962a22a4ba8b1d1d53510e4b52aa55689daaec8adaff53cdb2528eb3cd78690b24e8599e6ba6f234558ab7) (br 161 (k 7 18 0xabb0c23a6d295872735c2ef1d4d5314a5214b53b82a4627d538589596c4326e95d2ca5decd30ee4fa57337f8ad2452baba9e42d23163572aedb6b825e3a4f50daa8a556a56ff0ee2c5ff2304bad63a4752b52a1adb93adc2a695a92ff53c95c9d6e8f) (br 91 (k 8 20 0xb8a966bc5490b3d2329616618ad7f9b73515a23edb52d644863e7f9373fd86455234f53715b1f8584f4c342e3f2b20cffb282b66a9ea5a9b92d4de470b6bc144dd2747e564150d6bac42167f9b64fad66a9693d33d620a4b6e4e53d5359d495cc978fabe9b99e255217fad63a2ce6dc553d4d49f24e29e67b6d2211a2a699674f5ff1d52894c54908954856a50c7427e1667cb55a4ed0b14b5163aaba6696a6255e473714b5dd334face4cd576dc7c55e46d7828db33cff5b61b4d09695da4c75354c5299ba469da9e2d290d2ca5eaca5e4cbb8f885cad3b48c85cdc4de1695a466db5c56a5658c7c62a0a58bfeaf6b12b4ec7fb0d0b172419ff651374f616d782836d6b1d27b152db0d2149e90b439496da941771d4c66e8fa469dc169b61) (k 5 14 0x13726b234f5334c52d4851f82a528eb3c42d9e4aa944dc528da9516c833f9054352d3888ec3))))))))
(k 8 14 0x11f4dcff0a95299e911525592a6719e75152830fa9e86746e3e50d2b4dc677fa7d3935c24291679fe529370cea189792bfc50a371f35d3e1d4971fe871371a725679fe9313746c69c959e7fa7d5245ab45289fbfcd74f91690966a32468a888aee8a91191cae6e2ee91cae9e13995c54aba37236b8ab9c5118f92b4cd1548d252ee85a2a9da462ee6b3725699d7c95d3cd747d3e55cff1ff230952ae6eaba9eb488da7e3e9733e42b7))))))))
(br 105
(br 104
(br 131 (k 7 13 0x2a6c914242a3e4b51516290ab622b705a95b1d44423d6a52cd50d5b8cda3b84334a9314952e4874b88f5988547d491378e97b21d4a296234b24e94a3f6711d6ea6a86d65215b90d2cccd7085bad4c53350d5885a96715294c543592ff) (br 127 (k 8 17 0x10d4651f414dd12e11f668fa9726cb3529ae4ed9224d3b4f9154d50d0a54a62a47d276e9375c55d5263a9523e85877939ac52a1c86a3f210a4c7d57216669ea6a27c8d59677055b8a527c476669d89755e3e18c772ce4eb747d349daae4a5334351d465275b8b7324cd47d0c4753d8aa6245489294554c56a8691f4a493a9553475ba2c4e14ec8ea2a669631f55d5b3910e2e52e4783c91eb3166ad2a4bb4f8b92948d474c52ed92415353752970898c14a52b535334af90f1d588ad13d99a96a19499dc1458a4252c742e4a5a5a7a4393382b756f1108e916cd2552e12b1d435594856ec1) (k 8 17 0x10b53c4465660d1c649c34313f33044a7e8eabc6c55cc7aa6598c63d90664d3d6e3b94f4388e853e9a9cc7529859922956f88adcfe222c938490a36859922c4a329622b74f85694a14a9f5be22b74bcdc2be9a85095add25cb38eb8447a9f295b8abade1727058c44773da8ebf8ce4454642ce19c9054563614652c449ca232929aabc2c3869a9c992296231d0fe292ae93bb3dbc372669eacea5a8e67a694db08afddc95d1e364ad314ceaf0512985a3a82cb48896146e0b155b947052982958e91d96a2a46d5782add1e236b10a56ea2a569632c65f60c4f8c67b24c88ac33b82adc4152d4756e8db852f1f)))
(br 134
(br 127 (br 147 (k 7 14 0xcd1665d88524c915f8ad24c9b2a4ce2ccde2cca93b8bb2cd2e43b54569015f8ad60976e116623a50906cd4c4bb3150e55d432b45db84c55fac48e87718c9c8e25da0256d9da315a8eacdaa55483166ad404bb70894c0539475bab70c623c4aa2a56add422866ac5492d3447d6e76c9) (br 131 (k 5 9 0x1aacd384c9162214a166a7a2ae772854d90a5253cc5285413752996ccc98a5a4b6674b) (k 8 20 0x1ae5fd4dc3aee90d2460a72a110aa4a9a536435724a6a97159535abcb424a8ca42cfa5f2e2c5596dd3d28a2fd6ebfe5ede15992a7ab75ac674c51904b9a5b754cbaab25719c8716e4a8c8b7536437fc39354c52961ebe5344a546c11299ca43875bece4e412e6e9dc632cf0aada9b2524a4f6a66ecc46096e98a9b2118a6ea632dabcec9c9aa4b5354c6ae4b6de30494a3b3955cd599d3c649aa1ba70a869a9caae354b3ce54d36e972726ae1ca6a626ed5e774b058a1cbfb3abe17e66e5c5f99ba759ede14b253751956d31ab84faf63badd7755e6743))) (k 7 12 0x9aadc384dd3556f1d096d3d6eafca490ad62926eadd67999399591d8d91d4d494cce0e41d2b4eeaecf1334adc294b5cafa025a8a16485cebe932852d948b12b4d5142c98e8b71577090f5f0e12d4c13756e8f4a42b2a5add1e4bb54a69014adc29494d8eafe7727))
(br 144
(br 110 (k 6 13 0x2223bd9d9e4a4cf415114951b5bc7c5ba36505053863f5729c4a5115b91b2a646c959f3708ea22b721dc24a5114759f071294756e47e7727) (k 8 19 0x10733c9b89bc45737fa169394d54d0b8f849d572dd6664d348fb3c8fa7e76e1054d5d274dc93cec937f92735e161532c6aeb2b850b4eca19aad45b87f9ae8fc95435355a47d5b33d1b2d09b9ff114ed2d568e24ed2d4aa9250c74b9049962ff42c649633b222cf928839ff1d23a7fc9d6a5548b2cc812d51d96b045a99e5b89da6a569272564c041775ba4a9dab467966b526267b263e6b8c94cc9d9924ecc98fc9464963117f9730523ea9a6e6ba0e102ad21c832ec518ee30676889425db2456a4dfe20e2fa222cd8240952378eeff0a97fb5ca7588abaef332cf3b18288a3692c7c92a368ea23372374f1fe88a3b0767b344cd2d4953b7f99e222ab90e93a36b3099476228d93719d5acf13d475fe2cc934759f07648a7a0e8eb3c67bfc7f99eb32559ac5))
(br 149
(br 107 (k 4 6 0x951118a982c910b64b342d582e1) (br 147 (k 7 14 0x13b21c4c4b36aa4a9dcd449c74478dec90a32f8c138460cf51e25a4a8a359b54a52c57f0b049b557e97053c8f3a90f0b57c5257eafa3f3b505aa6e88ac2d9212dc2ad247dbb3b5dd474d5c21ba59a9ed52d4c9166e12063ab7) (br 155 (k 6 9 0x5bd5723a9692d55eb242d1dbaa974f1c2889927f139708ad2c62222b3b6a9929f10e21d1b53945245334b85bced7706e27a1c669fd665fd1b1fc974f97f55d16cf) (k 8 18 0x1266746d3b12d4edaa9ca36971aa64894aa63660adc52e22b2a921a15386ea5aef7f5ac99966d9adc5393f1b258a5dfc8f5acb731e13c975493f1b2feb5c950e2929698245c75354a69e4951d305119dd1c222674396f5bad69d96b285814e52d4ee9f67047e7d0e9da9f5f24a8daee346bdad771306225989addc96116c7a6a5992f164467628b0ba7d5c355114e6161dc4f55d672fcb1a769705f4eceeb312e15c9717d6388a728b67847946772eaa5d1c5fdaa4ed0b51a5cb3a8e354cf4bd84a399e709931b4e53e4cd5312bb76acb3e4d1b2a68da8e9755c4a8d61acce378dd55cee3f93e5991b1ff664b15fbb99e8586add53d586a6a595f38553444b3ab97c25d6f255aa5054733cc1324e18da72abd3c376225863a8286ad152d4f51d414c927e1763162b79521465aa8ad5ba8e12a6c29cced6f1f))))
(br 154
(br 79 (k 7 14 0xad414b52ff3b4046dec65a963a397799a16ff2675f53c152b76a9762dca35896a808b51fc9767cdc5ab5c8d9329d83f947114ccd5495feafa9e2a4999b9ae50b142333346c88a773767a9e4454f595aec9) (br 74 (k 7 20 0x23aad0e1599362dd464c94a839075395256854adca75894749cff5d9334b51d09933b0a8eada5d95a928b380c9d7ed508dddd532c69a29e478feb751cff83966b503713c5f19dfe378fe49d2e8384292645c9d7eb941450525544a10b392a32e17fa1642d37538e1839aecd1076aa0a50b1483907a3947a7a6e0b3456caab942b793a1615b47c9e76c9) (br 69 (k 6 15 0x3fca71624b94ea50b31ddfeaf8fe4794e15b274cd7ed52169b87542d3754b3d0509723e4e53a6e67c04829aec517e28ea7a96b383a866b812d66ff24e4ee1137679aec9) (br 64 (k 6 11 0x598fa8cad51d1725d95a474bb26ead59b54047d5e4e8ca3ad559c05051274551d7f87f91eb38392d4559e6bb3483919679aec9) (k 8 16 0xcf28e93ccc418cf10e5b99f0727dec176872ddfe4ccb56797f670cd385fea79575160e9b8e16bd4cab91999911286362ae334873fb3e6e33eabb3c8f25e9e1451fd338894296b3cb7838b741e4e267470871be765ba17275f85195a67ac4265768e95ad54144ce76b2a93010699d94296a228ca52e11aa82b15feb3050c6d4f42d3767850b3cb783a4e5f85db85012e44cb54c57f89bc6c9ba7685a5a324d593a328dd5c355fe29c8f25d9f332027097e82d144c96e6aa36b55498c35466a0aad3250167a4e6b90733cd749e9e2624bd1ccf2b4b735d017f8cd3551e4057e2c48e9114b55ad541420b2556a3ae10a5568cec5042c9d3729ccf6ac0467a9e83a4ec9599b45196a468475fe5fc04bb589428299a264b1628cf49d921ae8f0cd384d5a3a6e80b3c5a99a628834e5aaff2fd5277)))))
(br 164
(br 79 (k 7 14 0x11f92a32a52a4a12551d11a5d892a32b10ff4165a89234990798f90a9559b5423ebb94ee159a9e9bad43fdaa54c0428566539765a86aa4a82acd9e14a50acdfedd20a6a90546d3b679055fa3a85abea7a6e23b1150c56e8f257fb14d7) (br 74 (k 7 15 0x20e6ecb5fea0a7653b548f99a5a9aa85a4a8db844963f0528e21e76374e12861625c475aa60a0a4891d70ade3e35501385159b84b1bd3702a47e349d5012edaa58a5c1a5aa4c90a50a1c376722591580a3a48addfe42d375382ddab1d1272ed1d6aa2aff060b54e17fb360eb3) (br 69 (k 7 14 0x22a2c4bb235aa6ebfc6ac2c669c3110ff2fd4f99a3f050405aa5892747d4f7093347f36c5847c9d4fad9ec66d834392dfe11599a3e9bbfca7a994753c88a4b1f19a5a9ab074dd9e49d0515753d6f49daa52bfccf29e16b3) (br 64 (k 7 14 0x19e9c8accb48d375fed54046ab34e119a70a7b1119a8c9c26ec140ff5d934225193a9b452d055cc748d6a8b58092747ccf5ad571fe5399f1119e93c6dba3853d2c4b560828c8f235016a9525094a444c158bfc385ff070ce80b3d9ab3) (br 59 (k 6 12 0x42c8713923301475aa12e752450158bfca71fe5ac1c355626696a50b3c6aadc27248932d5454dd1aa6bb15fe0cf9691ad5404dd31616334c58886796f1f28e48ae29cbfe0aa9) (br 54 (k 7 13 0x2d4d550511414c523e2dc637fa4e8394e831725098a75083b56235518a5f972709ba9135d011c24156e222d5314dd1476ac2ce11126698a6ec14ea0cd5ca32d54145096ee126e8fa4e7fb763a3151d2e4c13752224e5399ed546e02b3) (br 49 (k 6 14 0x792fd4a6697262982176808fe1ba5ca56abfc214d55291150b3ca719a589726088ebfdab071ba589826aadc4148d6a9829ea02628ff4ed0b1ff056e91f46d274ec3a906809af332d59aa9) (k 8 20 0x2ecd72d420d6e5f94e6782edfe4794e83a1c5aa0ab724c4da02cf27dec3856e4459e3357e1bab735cbf21dfe42d451baa32d53327d9c21e5a3fdba808976689dc95c21aecd8890b19f1f29e0b5304b1bc62c2e4e01ec5b3aa8c8d2149b6097221d3254b549299a21c6f1fdba5c98a474bb6aa941461faae999d5012ec912b8d54151d4951143851a5cde5fac5fe59cbf92d466674755d4f42c4ce8eabc6d1f1aa4ca37376789ba36cf538cf3542c59a48bfcc116ae1838a12a4d523a518ff82ae496a3ab1245011aac10911d4dd52b856eb3))))))))
(k 8 16 0x55ccf957b1a76354b14f92d4ed5767cdc4ee6f4f25a8ea6265cbfe1d772ff4715192a635799a9e16b6a95a6096f2d27a25d9a58c4418c4b95b6b2964a99a63579b85170eb78b79b87919a43a3eaf2524b334c45b97f47c544c53dabace5bc6676ff2ae2229b99c571dd474f9572549f47957264b127d2e26ed54959e0d5baaae92a545d5252a52ae13244ad9c25676256c74b1933d14ab15bc7c125465c33d505394c428b594f4b13363e508b188a623562b3312e3faaf377f866a84278cf1f1197fd5d9e2b5152e4c10b1888b18fb556f07)))))))
(br 102
(br 107
(br 136 (br 141 (k 5 11 0x1155741aa4796eae9bcd533548a94d53790b3d23) (br 93 (k 3 5 0x95bfc688c63bac4d5) (br 81 (k 5 8 0xbf2af5f4dc2fe5747256ff11e4c69e7fb6caf9fe3268f0715f5595f5dc4f17ca6a2aff59db733) (k 8 19 0x1b69b29c6aafc4c468ae4ad315562b4c15388729cad4d9354857e8b1163fc47a2d4e4d97e5b1b63059e6295a5c8abb6d4e5f9fc7f9374ad9e4ac7fac4a76d87fac49933c679627fb6ce619b95ae6cf36d160eea7a56a9aad230b17faee2c4c1a7acedb0bbc85675252b4d6ae298b151cad47b3c31a466aafe66266cf3fcb38cf42cb14ccff95aa4953445dc8f99a1629f575fe4683b6f5650d3712b1dd9e2c4a76d96c2ae5683a6e8b156919214d52b6788f50d7759d4f6dccf3e4cc6892154e6695bfc6f26e36e66cf2ff264cd4726685a8e95bfc2f17c5495a55a3c7f2fc998ee859b6cfc3842d9f2b51cff41d3712154d563788f6d83fd5c533159f33b784e56b5dd9e42e9f2b3fd3741d471475599e16255f0eff2aecf5dd6f59d4f6dccec697)))) (br 133 (k 5 11 0x35499548496aeff1bc92b3d4f6d8305166db3c7f17e561ff2590a5c3fa9e346be4aca94857f27) (br 130 (k 6 12 0xa319f1b0a9aac9fa2ac91aa50b3e5618a5cb3e368b049ae4c52ac5199e7e256a323c9b39919285162d52e25e46db28e9b850aad5a2ee36d1) (br 127 (k 8 16 0x354ab31aa72351c909a33713950e56116a9a5d2183d2c2b6f63d8b52b51e4188f45836eaea49429914924d6252533710b16093592845926a96a95acf5352e2d5211fd4e29a4c9932532645943072b5573f26a9ea5a8ea964d4588ab3561b2d2e257d0d5593264a9a214939ac949a992a6a83219f84fe6b194b4a6a9296c951da19219b8bba5cc129250a5b3f2869cd2e56a30990aaa5d56b12364aa9a2a163255353924b4341ca33549a8b190aa64a9a2869aa346475723b73428b92fcab29c8b1fc90a8c2c4bf3152e518fe3f16251a824d1625b2428a9de924852b48d155089ab54ab0a72aca354a8633db6b196ccc5c9aa9694268962bb) (k 8 18 0x2ad2b12aa10fe930994dd3f53425e568da1e8e27e774b48524d56071369930d10a8116c4ba4d2d4ac49a5a55aa646d515795854a5c8b2fd078da7e12f2b4fd2642a5a0ad4952696942a94849a83548dab9323fa4c4d487ab96b2d285522a50290a5c2152d8684b956692f65b285533310a2a5431b91b3c29b2d485159f855d2142a93259995712ecf53e5653d574b5470fe379a35f4fe4e2d4b929c64d0a0ac67a9e5b1ceae24a83ac54d4d4d596942970215628f4b8a714c8f3f8a72d8c1969433325a5387f4fd2e2d93f33c9e46db24649d2695a5a54c4ce472124f0d649a241d331421bd8f51ede28d712ae9f276d90d21a3bc6d9f1d)))))
(br 103
(br 141 (k 8 17 0x5251f8cc15111a15de8e9bc749598f22270ddd162228b9b8ee4463e83c8453e0a416421bb012b6473f119a390790cd49ca3a8094747d3755e5641e4251d379a91f2728ea034920a91cfd353994f30c889cc8651d3741d231365694e732792b48456a0e439124e942e11495c4b5a3aae29a0f3514283a3f1926a8ea225cb14ce1e48eb548563c53ca7aaf37a4a6a9fc8c55d2191e6c44521d989fa9f9f2fc4f15b1e7b45acc4e48f19c55d41524a1a39579ba3f2b2ae19f3ebd87799cfcabd7423d25959922855b218284acee568ad6a9c3571ab6526f492866a4e5012ae12cfd33575214d49aa86462af2b5c42e693055745c549a3a6735149829929ac8622a92ee99a92908754046495aa127ea493f2d525a3a629326285918aba92429428cd1d3f48e6a26b07149bd97b25f1e2496a99d1e3b0d) (br 153 (br 75 (k 6 12 0x18b11464c125686ce486888a9a8b909b71d11e4f51d60a9a314a71e48f1f4dd888549570d6a9d43064249418d624c936163353854a53b54c53061a8306ad5c7326c4ae227b2227526552ad) (br 63 (k 6 10 0x1826a90d4ecdba79fe11164a7241bfcef5706ad5d67a7a1c4464295888a47572477f59cdc918556feb39aa923853544642384ff48e1b07) (br 45 (k 7 16 0x1d48316640c84594c92c646a7a827fa3b0d0a959cb31dc53466af3536c3551117c9ba3aeeb389e9b8ae1829b12c6336eae28eaba6ea72ccf62995715d6f1374711918c1fa3aaea74789b21b3920e0e8b) (br 39 (k 5 9 0x29c9b053a3a6921516d50abcad3536d2145c44ad136469064394e1d49b20d1707) (k 8 19 0xef0d5240d2b387ea9204c61d8833b8c92b5675736c5994f41e1a6ddbc2ba6e538ef3f03f538a6285111dc549368fa3a9e9b8ff4460e23c875541cd4e29d074398c51d3595a1a6dd7c3044a36a6eae19295c949690ad59fa2c53d1e83823cee6357c459b69bab9473047741f3e4954d256d52b67e1303f215661ecd98fc9b15c2721c530be8f2429c96707459b61f0b317c5710aa71deae6d86336c3e534574dca71de7e24a0c947aaa42c968e1385751e229b9aa5390d4848383d5c929ab3f458acbd8ee3aa3a2157b23a77869b79aa920ee8f2ccbf9f87715c876d957156ada14530b32ae227b1fe399362a6ee538ae8f28eab8ff538ae9bb042c8ea8eb544367307458dc549661de1a9a9b608f57d4e9ba0e3707ba3a9e9ba0f6f459253567e43))))) (br 159 (k 8 17 0x36cb314226cab86925355666d86dbfd4f1b67fa5685d8ccf5709b53ef6398dc499664713b30d53535354164a2a5aa4ecaba56ff609dc1aa299dc47549574b4c5525673703fa643a932ad0b93395a1ceae1b4ad1b8fed52020deaec12c32154851d6341a5680b54ad30539869231632524a8f089348a54292650b05b6970ee2b8ff59d2ea3a6e4dcfe14ea3cb47747d350ab6755bab8c54d56a5353590a144b51e51e569aa6e7b2664a53d773fd8b56d0b4352b1b496a4685e7c85a7a36a9b7b25a9ea9a92da496a7a32555a6a4b2114249a6e3b9fd8212bab9dc41cb4af9329321495da4454ee4990a6d0ee9b9fdaa8b) (k 7 14 0xabcdcff2ae9bd1d0b125444c1abc7c858a490f7f53db75dd577f8b4aaf11a3911152c18f99c8fa3c36e8e59a429bc1c25711534ad49642256b524b215494f2d56751db6132889c2754dd012224158a1873753e16444b1a8a332b12b48e9e9b91122255cad39a38ea41cd4305069592b88a0321121406764e69e183234ae8edb0ea60a7221d3ba3a9e1834795c34264278c6a9cd488a6a6acad0d54ab6ae97))))
(br 95
(br 127 (k 8 15 0xc31236a9830112c4694a43aed1d15a8e852ab52e938b31dc2f518ab25cce24b2748d76264568ce5db85173518630cce2595a80992a90972ed4a28d332ec976092512d93a965da66c11829745851a4a88a9496b0552919330f64b9772724ea359cac55d2e16545886279b4492d45b25659a5e4e324d50ee8b142a4c9c97998993253525692b85190975293255aa4c5518c14e52d285770d0875049956a564441ecc199a569dc959249892c9d1128cbb5598721) (br 143 (k 6 10 0x67474bb06725cc39195246ca98296b28ca985cfc4ce2242d8228c954cdaa8dcac88a763252b4461721) (br 136 (k 0 0 0x0) (br 163 (k 7 14 0xa092d172ab6a8254b36aa5aad49897618d564cd4292d59a9525de1a95cec51a565a6ba9a9698693b4d59d21b73649871d0ab59af6b8aba6498654c8c9ca9a496570b0932ef23708e1a091b25d8616695c8d416a89db551b12764a4c4bb0e6a2ac49956b34d4a982851ce54d5ae173f) (br 167 (k 5 8 0x12305791891a0a579dd5d0b0856a90549a16971013549aa7ec991a1727) (br 171 (k 7 15 0x1355ac0ce4ba05c22b501498e146895b85321464ba4ee15292b19d561fcb39663fc9c9f99d9243cec938e64ba568db0c57e76bb88724d1b2349ca664e5289cc9d565dc326673b49daa0573f8ce4bcfd87230c32ad5248d1705) (k 8 16 0x6aa473b42cc30828cea31fe7661939859dc2ed1b093bba2ca9918671c22b8de82a8e762a496a2e16a709d8ae9690b236a9268593961a5c46d779aa9a4d52b4363a16c9314370a8c3054d708fc1f8708fd46a50673d9251c34d50d477727e3b926234935994a6f037c9539535779f93359aac8703f92ee1929639ca86c3051a9b7d326ee5de6a4352b1f92b43b567628664b054d26a54ce45ac6c19e36c32da524934b53b598b33261ad5919214fcb308795a6a90a1414b25535466a9dc1eeca51a4ca6a8443a7e9acb45567290dce17270e19da0a22cbb46e46859354754d48c8ea46c910db3a7e959533b0a93fb0c24aa322ca15fe56b9c2e4f5f)))))))
(br 83
(br 127
(br 93 (k 6 14 0x6726633a0ec6a7e3f96a51a54142ab21cc945c849094222c67888958398c3865a50c342924aa02609a44d215116a90e5099241d4ab3) (br 147 (br 69 (k 6 14 0x8d21ca51aab12ac55b04b91628c92a559665c982304b9ce8754ad01c7a146094693139838a560a84ad1aa47858b56d22d60e56982247073f9971b7550ad498f73f23d472d) (k 8 18 0x2b03b15cdb2acb32856b6352c6d967692566d9560ed6641ccc9295a2b60f210db42a5a508a915a631b67b2ac8eace0e25450aa52b2cd1e1429d98cb1a667b2ae867f0ee9da5ac69491dd3b908429663ba5b071ec8f3f90c4c9016a966286d5264fe4791d4e4833260e5b1624989ca0e60b86750bd1d20c37676b9b5ac92b49a0ea56cb573524a105895aa4db09ab31084c93b524eb394ad010a941d6246932832b41d47f4a932469066d8de50b267e2543790e4696264acc2c676a492696b6eaa2a4950879dacd1ea3060d95494b61a4b54995a420c64991ed523499132c3092cfd219db255209096d725a9573b30c9328290946559c3494b5b667)) (br 153 (k 8 18 0x9acbaaa4b11c36f4ea383db6ee165efe4692b1930d36e862b60f6f23c50e5a3ba92509b73f1239c875a3a56235518ea0222ca9568571dd0697152529065c962559b65989b8b13047f110b12ccab3047f2d0e285182a10e11347e2b4c62f88e23182839dd1637090aa66dc45494b4231dc6e50c909b67b41ede41cdb9f87096501152ad0ae834b90c2550a64d3769d438894360a0e478599d4594045ca0d2e5b12b70abe29288a5a2d9427b548adaeea5a5d3f9a82a7767b18d3b52c33158b30dd3f25d354790d5253515a588de9725686cfe8673121445c2b6abe3554d9f92d524b39b92b43495a1b5f4fd37a192b36ca490a50cfc9fe1d1e26b392b60e7f0952a67e4fd7f51cb15983f92e4d0ee598dc589933f11b553d858cfd2b16277198c923a8099387674445537116a4ca54af9fdb6a3) (br 81 (k 8 20 0x1a46f25436c9a972769ba5667121b3a5683a6e7f17795a6e0b04d2648d4b94341d373fe5c57e765de569bd543fa5645a3c4ed498ca6e36d3b5350796a4225b974de4ac792141d25c58525679cac283c644b72f2562e8e2cb3951d2595896a576725b9763e8608d2a676a4927254dd3545420b396250749676a19261669319af8a1bb856c952d486e73f09719e56afa0e9b895a84935cc36d8fb1ae72d9fe4cafa0e85a6ea3892a433b64c92b269ccac92a43739fe1c85a56234b1264c91213a8ce64b6ca6c2e7f7b0b54a967192774ad3f23c87548569629360cc945850ad4455078c93f41cfeb92869c91d4860e88ac5b74b) (k 8 17 0x1aa4295a60d0c6a91a6d9926723c6d8c6a9a6e90c1ca488f41cad24ca15a9079084e54da49a53b0699db8e3f21460a844295b4319256c1c13a4493269b18b32550a41542285167b3f90728683cb5735248391f3b218771863d942a910adb1423da54284c1559b664a2cce1422851e436863560e7f39cfc8095a41a5628493c694323cad27696c1ca15a8b3b4870c954d41e421fc429aa50ad480c85b621a465154760e56ad5694869697)))))
(br 155 (k 5 8 0x61a177f2df0712b5253b2a64f5f4fc49d6f59a426f) (br 159 (k 7 16 0x12d28ec794296cd40ce7b5fdc207b54966e151cec3254d2ccab29ac333916214a157d8d3f943b4846d6654b54c95aa432313551851cedaa162a30939dcd64aa1b6c4e53b6aa9b0b25a379316182c4d242ceca114658942c902b8cf3b17d4645d1db64ed470fe45aad0d30d331b661c9d2170c1d05) (br 163 (k 6 13 0x28cbb1923d926619350c70d4ac8b8e88b2a5af91c9c869b60936aa4623dc285a2c47a8c51b6cbb93d7c88861c352b36e4f6f03cd7c630ee4e2ecee11e60a663da372728d666f) (k 8 16 0x28c386773313b99c8c91a164ed65214a16d8e130cab27642942db48d0bc7923166919873b42c42942db3782b90eb3384a9097c798d2b133b9a86ad9172347c9c55976a5b1e2b8216519fcbb46d0f7f93e1c152598ce51ced2322e4f7711b919866d859aee37cec9dc8c1bdaa25a6f83b6e4f6f03f1bc876a891ced922cd864ec85284a36da1650c6f48c9db1edbb7d9c4ed46919768d87f28c1fe1a6198c7722c3864661aa461a772b42c3549dc1cfe504a14ed46db93d7c91830e7642942a6a82cdb6c7098643c8c958db43c2c9d8c930e46859b78f9389aa5648e1a355b61832341c5f27a3617d4727af84ecff27b7856ccc98a42c928d5f46d6f0e19d95f63cb322c868935491659b564648d87274151f57)))))
(br 127
(br 67
(br 93 (k 6 11 0x2b49928f11116294c959a1a2ada3075ac45a1a6899c59a3c10a5258788cdd1f08dbd8ff2b06fc190a8fc9d335988516e1aa3) (k 8 15 0x3249f074dc1f14a469aa64d5c6ab263d91f8703cab48d214c9356ae21ac9839fc528f72732e20f53bd9073f8d541e4e8b029916ad24eae1c2ad99851c9356d5d631f8b149c538390a15349efe31a0f330fe4d50d56a03576aa5c629ba8a972808709d51d405662943aa3a2c4589c2972855ab39a84ef2e59d87bd9254e64eb30f6529268b4cd4b95850b2442942ad16654b1419250906569c4c52a60eb1868889c2b31669723b071734d90a8c1aa85a3254e048aa0e4d5ac3fd5572528dd45507554a56297b1fc4313d9751c83a9ea391fabaf655d975ed4799a8c3d997294a151c9d6624eaba021eacca54bb6c458ce6d93536d212770d12f2b518458dc908c92b5175710a569464f61c2b6aea19462360e7f0b34ad5a51a0e97998971e4a5058d5d2d45ab47f15a67079429423b94a7b0ad4592e33c1caa94aa323e4eab))
(br 75
(br 93 (k 7 12 0xab0a117280aac992c4e140c842150250c3418cab23cb5958852861a29296a3e88aac56a22e190a2c4456218b11559c22c55a60b4451840a0eb598c571bdaa4b56b23ca341d1f44485469394950744562b3) (br 97 (k 7 15 0x15b4ad4351c54cdb9c8ce54cdb41893b6cb325aa1a3e73a38c11b652b56035714393aa691a3ea3b86d58e621a576f135344b39ba8e8592154c838f9210ecd110c27a038f0589deaea4a5a50b6c90cac3a956b393d8c50a9210c73273633a9274968e1d6562a4a1338499429941c5496ad541cfc2aea52a4b1608a92c6222a5ab4b) (br 89 (k 7 13 0x315272aeb58714760e2ac9342860aace104d83ac51e06f83ac48d385462a45251238c647d1552d89a34a5470c35aa41c8f35458a8d57889d40d258cec7724daa428b12ad821276ad5c2ae4e70a3cea3548d1aa92ac4e151c04414ab31455c9d0b588479a5112c5c2157589a51f444631bdaa49ab4aba169fa4e30475405c244485469072148eb04ad23a85c455659) (k 8 20 0x4355a80e3c4864a60a732b23a56a5623e8b63c8ea027723f2bcf8851dd07359111a286ab49f33080c842c9fd33215829c939215328388b3455a15a8b49cfc3450d4fe7227e75a388b33849a3ed14349556d5c15a2ccfe1a958338c541c34ee2346a8ab9599c4ad8a7540448746628928e2b1265073567e35656832b55215a3aaac8d10656a9456972d54aa8c448934c942286858ea2264e99d1d394ac4a9131d0844c96501285820ea10b054a23ca11aa83405520ef2b28e95a226711a44a0a50c74836281dc5f448733848d479d4a113b4fe4a464a9839aa88a0d62182a0a232b4e4888d2bb9d449d3323d825ac743a9a2b140556db))))
(br 59 (br 97 (k 6 18 0x20ec660aa4d12cd21ab8b1d5f2eb38b319d4393852c9cb52cd1e354c147d435ac59956498d68fd588f59c8649e967f16c2a5064796673) (k 8 17 0x294aba2d270c9abace142c9838ada768f14d074ae4e2b916386667f095649ba5a8ae508b606d10d922caa4588ea6495c6628f3f13d5715ed6294629674115c6482bced4b654745a8a932906d50ae6aa3b831670b042acca94dd9220cb56aa0e333f8b32545cd9762d673b1479fdacde3da8c55cfe202e1294c52c5469310a6094299ad610c275ec4c94b2723b0704f570eab33154629499459262ae2a8fe1f9c2c12cd1edb058b05074964e6d83a9a541474b15188a9baa327890b04a32d48b3393314153433a3a46a83a760822d338ea76a6a82c14968617c92aea9ca86a6d95414750b51c9c9c90618288946c91d48334890a22c920e828591b5706da42b8b24d256d5f4dcb38e91d4cc8346c1cfeab)) (br 55 (k 8 15 0x9997651acc95344689214348fa7e34b6cbb518db499865599c4853f4cd465d8566886da8cce618a322cdb4ccc33db2e571b6499aa618d3accab3d93b5cc6aa7224d3b6bd83a6d9cb3a665352560e76b9e5d372431f51855b6cc33468727051b2464a346491ae126e99a7ed5598a128c8322db62cc8b4cc7b28c428f73f55c1c4582acb12360ebbcfd461a33f5db3e28cbb30cce0b186a8c9315a95344c32ec4fc851d51f2fecfb16b9ced4649956b31462d94296a3e8b18e4e8f) (br 51 (k 8 17 0x468d25096a5ec634ad272706090693284ad2147b0a0cfef6b1a5645a3e4e2f6b1c9f0e8893f22e0e15268cfc632c6db0c5a473f60d4249a228bab9fc25aaba433b10d3865a90cfca5caece1273f2f96355e3e24b3f47d2bc389fc852b9b92d47d111360e25a55926a48a6d9d639dae73f23e2b4c549d564e1a51f4449fa4c8889c8695c55cac8b0e11d58224d56db47a8c3848f90a5620f214ac8f4592d8681faada2bb0c668a562b4938b68323c1faae88aacfe39976c3) (br 63 (br 131 (k 7 14 0x952b4a50b33947404f2bd4d7199a1ac905799a2c6a90a5094a46a72285933f21a54850ccc8d475661439f458418ea649a47b2148d9faac1432764a3a47556418a120d1e45b6d4b0572351d6d8c92345ca0cad47466142c91d51d2b4f622ca155a8c4a94a4c87586a421432143592688d14fc8b43556bb) (k 8 16 0x524a12ae13cccaba869faac832ae139568b24d4b26a2a67e4fd4b95a4259a8c96b0cbb04f23c8d356ae5288b234952867e4852b19250acc9fa562fa16cba2c9dc354628d2629e8fa8c8b16650a3c936d84cd5d862cc8b34576570931b7634acae4652152d1f296b1a7e58cf649cdd4661977670f6529aa524a11382719895a3c9d22c479325182ea147c85558a349820ece29827178be0fe3ea324db61c4852b45694222d2b1b9ec5312d47cab13a3c13a8d6647c2ac93bd886a58dd8622d2b2cca35d8409a28f88b4990aab36c4b45b214f610a9da5a8f55926298c12b4d51aa6484e199b62fabaccbb2385b2849332432656324a159a8c234753248351926db14a49932c32ecaf27)) (k 7 16 0x5725a3a90a8fc9c11f5995d9b1993f1422711a2b4c152962579d82c42daccaf3bab90d4aed666d3b83a8c54a4c2cc70b040aa753856259c1ca951b6c1b82e11f8ea15112383736c50d5b9399f99a7e8b83aacc327e8f8d122d2b0a319896b39393f434d113f6ed564c9aa8b162b383aec4750799875519075d98673)))))))
(br 75 (k 7 19 0xad58d4b474a320cbb11f91a7648c88ab467475561ec8751b841bcea8ea8e438ad475560c72351c875db54c78d12a5534863e48d3546d2137846d1fa3a72e14867ec309daa6a7ce59f61c9cd2ca7d8c1462dd3e4ec385721e971d20cfe087a7c9cbea38ab28c4b53993d3ca7d2cde4795749f1e49d4b51ede06f9dce44ee72671a79dad68324aa4942989355a55796d1e7edb) (k 8 17 0x3548b49cdb16c9da8cbb2228da4e458d12cc8b5d893a2d56384ab5182335f9da6a4954fa3a3a4771ea36da3ca49c290aa66194b49db628e7691c7c13c8b10edb1ed469195621ac95d9865f166519565d98628cab30c51b6d1e670a14edc23d82851f4567670a8db73f2469d9b613f47b6c64d1c7b519274cc88a8d5646d3f619bc619762ac635ad531573b1ecc32bea5b6d1e379533452136d3b8f893b0d5336ede9f9dc11f99c8d0e2a49da46b322c2ce7e8f6d891a1d3b21a6a9c3331b73f558304abafa3adb12723b1f6d854972db2ae76875188757d767f)))))))
(br 96
(br 104
(br 103 (k 6 11 0x2ae9d9498fa5cd74b0a6ca67b3f1495cd4f9ea2294a471b4cc8691b628ea4cd0718a83c6e3a474ad88c842dc5b19c7399929535113fd15177b69aeb3a8e8cccc435153fd4ab6a23574b9153167edb) (br 107 (k 6 11 0x23654a552128c28d338e8691d4819493347622db11d435b6ff42c444858a896a371d4ea1ac303fa5576099ca65a95548952e52e4e96a1dd2d274a92e4b76d92944546d5) (k 8 18 0x245494b97224e9fa5d564a51151b6c4464211e954fd2e6db0c4aa1a46d4a35a4257cab06ec7d2d4aca44ba0f5312a8fd3494d1caba6693cec4a53ba78de3f89397648ca53b8fa8daa4dc6f47d21918a355c1fd1f529aa16f47e76cd9fe3a0fe50a5b1d5354f4b8cea394f57d1f94a472712952c57cff3b48e4e4a547076d91d2762ee9eaf8de9513c55ebe9da8c0ea954852e8d94628d215dc7ca7abe2ee3f47266255215d947078894f1566ec7c488b3294ab3563a80a569c9fc28450d3e4ea392b2cc918fa8e16b70958c6972a4a15b9265283fc9d3f618972562d64e18d2b4badc8b16e5493a5688d62a2abb4a90715759a5c4452e9b1579392eab1568b1566199c949aa1667f93a966f13951d1d93a66a59dc2ae66a5a7e8f6d91d29a8ec3642ff)))
(br 110
(br 127 (br 109 (k 8 19 0x4fc4b15759936558a151c9c8f9464dc1c55d2710788a5a55d26a330c9d2e240ad4a12acea272a6a6455c7485c449c956e12c8a326c6b2ccab285221465093a61d0c9b42ca980a5c0fd4649849a8d2e55c3492697559866702867f075dd7f5bd2e3568f9fe4e32e9719d77999bc55d8356e4ea9a969585323aa3998a5aaec526caca8294a3a47549a3aba1ee572713993a52e14b9dcaba3e23470abf579d89b1464e943432a57b57e661c21dd2646a8c8faa4c3a590728f2927264c967e8f) (k 8 14 0x80896a4e99a96a99586a99255aa67ea306aa9c93272549c2a58819986393adc4cd2952c635ba5cc3958a1ad64bcacc39fa54a592613ba5c9c4aa02975bb06070936951ed6f2722ece49c97619560f67724d2d23a80936b72ac95922e107b2448d23e7623c9b24542c951c344688f1c29712eb70fe4be7e669fa4e4e51d40491384b1a4f2b25693aaf5d4353f5182356e8691f65ca14a64e436aea3c189f8e13fa8c4ac9b51adeceb3)) (k 8 19 0x23e9fa1ac32aca3146a91294754655d6f49c94a8f3f27e6f4bb6c6d92a4b88f519767f2424852e8d9760854b4772863adb4a45fc83475436da432342cfe23a63e5291946db42e9e4352b1234a4fe95b6cbbaf8508ef212ed1e0bb46ce195a54176389527d95a8c536529d9534ee2285c842524e5c2954ba3642cc951acc42d1d4a64e273274cd5751b6e3e1474f1bc8f0bb12aa395aa613b95992a354d66129bda969da572723db71fa391147499a4f23176a5a4251c346aaa42468e9fe4e53c6f1fd1f51b6e0e306a5d3db35dd274ec3f976c324e4ed23b78955ed53a7a3f2124685a3e90aa407f70a552e8d86646c9e242a4d3d1f51ace6eb71219394627691c9ede12191a1727ab842e572714251c36be2dc9528d1e21b5f23e8e1c26494285a552128e7e28d4b15347afe3fa7f212a60ea7))
(br 106
(br 109
(br 131 (k 5 9 0x1150ff23496ae9725a948419229757cafa3e773f07f55c672452e48daf270d793a8eb7) (k 8 18 0x13b4ccbf00d39751aae619d49d926abc045aa45fe41a5c136971bcc31fc51ddcbf11d3fd9dfe670b326d1d2452e3393b12f2d24d4625c9345885a869722d7f4715faba8eb3adea58a359e56459dc474c9519162352626d863251d59893091aba5a13a2c5596a3d92a25566672be7f5f84492a48a8c9b2cc1934087e4c8f6b5338fe48afd2f27123476923b89d9693f0ef27618851717fa8291cb52954891d5c914b49d5f849a64a95c89b27e4b4859992324affaba5c4fd2eab87b50d575f927275892d14d9688d498eeff4754615f4a666a388b5c52c9330cb34ee4e15ca32ce6649d335f828dff5751d1f1f0919d91da781fe76a7d2d5751885a531f2fc3a8958e877489fc1bc8d26929348eea30671d50a2247d4c52534a5e4e13a589524dc9d4728daeb7))
(br 134 (k 8 16 0x1071234adae809225aa5c45c9c8ec6cbb12aa1a7695864926a72ccb71fe5992e45ac64e2cc6d22c839ae96a545b9566b9988516d491dd77753029497658916678bb8de0c6b9272c46f5d87f57c6f5b89dc9d4728e9dcfd4e49c8b2edfe2028ea5d9f672522de76162b72764996224cb12ea9c4ce5abb7f84abfd874b17729a7353c98a5a2ed662ee9a4c5932733c589765bb5e464ac39a67239d893a4d2d0b39399f3b948cf246a5d242d59f4ce4ea7cee3a14e499ccb324e59a5c93a568b10a96a76a5ccc2daedfebf17e5ba5222abf57c8f9d9291bcab9f851d1d53693274cd2b0772cd3f92a96999155364e1dc53b46bfb263295cec4e6328ea569314770b069dcb5fe1271d25699bfdaea3) (br 89 (br 169 (k 5 10 0xa5892754aa0233a5c25d475ba0e25dff332663fe7ea5a2cbb) (br 159 (k 6 12 0x1591fcb509991a529d9295587f25e16bf0dea34dc859571f12b519234ad272323ea8eb24b4a71f496d656758bfc58a9707) (br 131 (k 4 6 0xaa92d589d51d2e2a393258aed4b) (k 7 20 0x1fc58a3c3fd3c525675769e47a8c8d94628d4b9589758c7c9397626e9da576330695a6e9dabb2730680d5d462c6277495764ea355eb220295a8d5714653aeece25b490f69da8e661b43a992a355c38657332ed62ff02570b48d1d404bba4acf27292aaa634f3481574993aaea79a46e2d51f2ec9647491cec93c2ce12a831c2d294ecbe12b1f3eaba39880992a316f3325cbb55cab97767176abd75febf)))) (br 84 (k 8 15 0x96db44e92a1c32b96941386db4b0bb5552ba5d74aa98a8c8aaa5a7f149294e15bc7cff4ad9c4ae5ab68c1ae29da532d1714452996a4b6d4a84acb51531446c96bb590951fc8120c892356e4b91e12e64bfd4e24d296ba8c4ac4596c6d1066b98aa32ee5a24695cb64a554c528d2519e6dae8954eac44b86ba56665d84ad5d4bd5d332ec6d58d4c539474ed07aa81d48335e5a8dd5c9d0946d4cd622672d12996aba95ac895a5892926ff097325ff0b1fe369ec8d47cd72ad473f) (k 8 15 0x2ba474ff42d23a494b0fd1b498e12ae5a8889fc8eaebf04792eabc2e4e9b92d2ed117f91942d373149767ac428f494b51155d7e9b8ff539aea32aea49114a4e1aa838692a2d5501292386ab6d6353a30c9da22a32e4992951a4054913ba0ae213ab7234e188a5355ae89da9288d7488db49d92893d0d7f5ad1b18a859c3112d71f24f3b8e8c329d691fe8892785b5eb4a7f7130693a169f98d234ee5a95093a7ea72ec28a74995f87533d623fc6f23cd75182dd27464e1aaa748d088d7c8392a92a0d74466928fa771d063b885cadc8f29cea9dcb52a81)))))
(br 128 (k 8 17 0xb72cd218ec9d2924f0b086a569ca4a952c52193aae5dbfc284b34863a94a1614661d5c4554655ceca6a2a50a9dfe9b84ed234a64eb68ff0d1fe91a2a85aa4b324b21125918bb9ce2a85cfd7e0bb7fa52a3c3486ad56ec921a2670d7fa7e949161930d4a55285b5c8ea2a2464da767fcfcb71212de471b8684a67e8dc3515236ad54b3c253332bf2b86896cce3a29aaca3b338a87f25c4ba47159f88ac7426e6651c35ae5b821a8aadd6d42eae974fd9edb) (br 98 (br 89 (k 6 13 0x28cbb0eea7aae28e8e1dd3955c9346e4e28cbb7fafc36d0b9fa4e0ee8d24d2d51449a4459126ad2edfe9712636c414dcb128c954bc1c93890c7c8ec449349d2e41cbf3fd4647e36b7) (br 109 (k 7 15 0xa78cfa3a7e24e4e2c5fe83a224ea5c58a6c4da94488d225d264c855dae9c85e48a5c48a2d6225c489fd4abf24e3fa0e7f91d4baac0f67f07f4e93e4e49d1141d2eb701de4a968b286922ff4b95f25693d1d29475116b92741d6ea3) (k 7 20 0x17e559771f12585c9cd721691c8425d1b5ba4e839465fa3e7f8b724693afd1f3fe5617e7fcae7e9523635cb751825cb724d624e946d716e51a451d12192cac832ecee16e5b1a4589465d9dc8a28d1b1265593a5b9465d9dc9e28d3d52c23a77a4afcb212f3352d1b2ecc633d2741cd7458b74ec5fa4c8ca152b0d))) (br 112 (br 134 (k 8 19 0x1194845b9765594e5f91a67a0f1d27f290839fe7e48d2e2433f4ad4650d3f53494d1ca6bfd23938cf596369324e9f8a9a9b2599a428c844b1abf59c99af32136caaa4aa6ac6469e84ba7f234f42dd2a52acb33a0d5c4752323b271045923293996aaba8da4768a3fd1d929255152648c91a751d42891b5c4cd1b6bd045920ca0a4493c74a6b72d6aca28f275163a854a88d54c9321483504bb52d2455cfe24cab5185592627afd5f4fc254ad294ab5fa8c57d575f9fe4e1495fc9d1e49c834b8518da2fd5faba6727a3a9e14f270d22d8ee2754ea314693ace539fc488b24e849acca72548556a5dfe24e4ba542aa9593a14a55b91d4655752c7fafeaf93dabc9ca7ccca5cfe0e4cc4b9633f67cec33d275290a2b73b2aa42b6aa2c8c52d06aeba93f28cbbb5853bfc7fa7ebf2de864ed470b8d5cbb4fd626dc8e4b2d) (k 8 15 0x958a56154cfa2caa43fcb723656950ee8fa4e4b8974cd9e28d6e5fb6c27eff42e4a9ea460eb254f5024844ee43254f4999165dd4d521fe61a169dc852a27725085afe4a41aa435e5aa2a7a88a3e8b2229da565608d2ad2f2512ea312e49ac44fe4abf2430759ab44f552409669d08190ac223cbf5984eacd218ca9252c4b5496b91f4197edb10bb2a3e468c9a695a950976d9654a57e53acc4cea6b28ad9da9a49e172192896c9d4f4dd1f33cd7192aa92795ced4d1ae526774725a90ca67ab50b35a8fa4489d24e428934dd4e5fa7688a3f2b57441d67534a8891ae47a3e9510735e4e53cbf33d2e4ed2d47e6651ad5b626e5964e9527a969649e93b490934a9c4899089dc852523e952cd5b1d)) (br 134 (k 8 14 0x28e91c9d3f33d1b24e8389d7f85fca58d4f54a27eff49ccf48e2a2de8aa1147939ae4fe46a099e6d89399f7b28d4b948388fa5399515252838e65f8a191f239f80fe9a949cd6b41dfe46d869517e67a95436507f3b91651e4e28b215088a93a9556c7112128e4a2f8e22dca34aab6777f82555b99a4a90942ff49c936dd5c52c55927575195f3fd673f852dfe49a3aa355d4e296ff4a53351d6e16e46a8d7e57d6f2429494633adc4e52a52a4a94afc909625fc8cdb1213487b23469b2942cd962ff93890acea5bfcbf17e93c8e7e2321debe5bccd9f3b) (k 8 13 0x4f5192845d92942d3d9f92942d194f6560ee4793d6ba8cc32fc83acdb695092afca354893a3e7fcad2a4aea63fcbf5993b1171190ab449d1f3fd2a24acf12792afd5207f9fe4a9ea0f2712567a2c8c9fea36da94928a75989fa4a9dc9d6710a51b5d0733db629aa9a3e9dbfd0b90867a7f0b4a67ab520e5889512aa11fe6b99f1147c3fd2a8f95a8124e8fcecb3958d741ca312b5fa0e6bc9db627b654453b5b561276ad13a4aa86431d))))))))
(br 93
(br 110
(k 8 20 0x484919c248da29095349061b44fe25753a78de2e3334ac7f28d3e042b0c4bbb93691a7d4f90c44909438ea532d186b58c35ad4d4e66eb397fa390e338bbdfc8719daa2ee99aac55dad4627a5a47f4cd2a51c456b2231b4e46aaa6a912a8290e5185590e51c45235ad3946e5622353415238ab441871b94aa6928c3204d188c856e234a92cc43d4d2107721d1527da2b74794d51c6adac674e52528c8290250a427091d28482e5d513851568add2f1f29a9c91e51cfc51cc3474e148da2324e14761a47e4247657270c99095223d5f93a7ea72428f8998fe9e9469092191a844fd2194c7d9224e4fc84c909f61c363a4dd0d23e2ae7f2921a68c8daa4cc99d2ca313e16f6f91b06b59562469f5bd1f61c862307)
(br 100
(k 8 20 0x28d3722ab73fc4751e3f890c747d434a54f893a8f0d14a62cfd217f858a549d294c591c1ca394e48cc39384fd219294749daa857f892cac91c9d4f51d6e129144757f95661a8e9a8952c47591c344f53586c744fb144fa949d07f23c338be9f2ce6a47525908ff30d5f23cd54d5479fa160e042e7d874f89e2f8feb789faf86194f2951e7f0708583a8eb72fcef650d551c774f90e4c91e48d154c427b4d8aa62b74e4a346c4e63a8ac1da25f8871dd274e48aadc5bc6e561053853f4728f530b5a9ed54953e47c8cc309fa3987079f9252dd0790c7c338fe455a24154b2d34795a42082cde5690c8d4d13e98a5654a3e475a3155b94e5f85c55d8a966d114e4cd6698cad217f857d4b5188f30cb657cfe99cd416e61cf58a9a94b92c860f11)
(br 106
(br 136
(k 8 16 0x2628aaa6a4b445a5152969e3797754d634fa4661cac51a9616d633524a2fe47947335982a66eafd2ce130699a8cb19aaba2cd310539ba0b156888e8b7690635994a98b6619ccc98a4421d664b897b5a8e56ff266519234a95d2dc8292a58a74ad548a5a0b1526f3148da25dc28d2e9bbfd4748d671f0632548b9596624655cae3ebf089b4a4615656d64b128da22acff458954cd1b9a9154c5232c552d72b225aa4d65a225ad1a5962ae9661a768c8b51dfe4fd2cb14ce6b07)
(br 143
(k 8 15 0x91d24a4cc4a4adac51461fae48e95a5ad1bbba4695019d6b28e2b494c50e11a4ea2471254ad5b91e5256d0f491934449728d2753e18cc35ad2383aa428c31ccc21c9751b3eb7dacb5cadfe4ae4616a3fcdd4725c772c4254b14bbfc47a1ea6b32669492924482b5eb7a6947599499888eadcc318655d7d4d20b538a899d65052c6465156b24f4d162b30875355f9ba4e999335160b1548c5c963317f91d2ce58ca52383b445582ad5330cee1f98a4cca425aa661c14bfad647c8d3e30e0f3f)
(br 150
(k 8 17 0x1355b8c34cd634fadf37094ade6e4fd3cbdc8c61aa6a38772149528d0555cfc2ac872de8e2c4a7adca791c9ca3a4655933244774f93548cc35ad4b4784ac8cfe2acc3b7825652c7b0e7f0727e93afc2a5c25ca622d5624885897ea6a0ab51fc4aa4449d4dc1b36b5a8f1e41cb723ca6ad4989c3452449aa2a95a7ea3d5870c343189eb8aceaea6aa9a7ea907f47ad64fd4f4cd46b3b994b53d234fd691625fa9682ccc93a6695a7ea31524ad1458ad4408a95c92a58a144621c95414b89c2a6a0b335a43727e9aa1a4a952a3162b50eaa6a0a70a14622cea5c9d3f2cdb10e1ac9625fa9682ccd6951486966b5336c1a8c7e294b11274de2a52a4628e7e26ec1a1e0ea90a39f9354fe0ea6a544798351a0eb32d88290e3c93358acc910e241d5a516324158aa90a34096248a54d2ff)
(br 59 (k 7 15 0xd729cb70bf91c9c93a629fa530719f1febeb786f1fca322a91a3d6f25e4e9f893d7d6f061d9e473f6b867c979aa829f13c8f5bc7f16212e9f13c8fc7c8d3f83855cfc8715643c9d7f4916f0b7a4d7ca7938a4d7d6f2be7f838d741e7e21d7f73) (br 66 (br 185 (k 6 10 0x1fe950bf3fd2a6310d7f8c6a9091bfcc6d116b7fa8e3798655cfd5322c7f94e839075ad1b54d0eb3) (br 192 (k 6 15 0x83cd45b6473f1699ad7443c35532bb4753443aba86a9aff38483ca5051079ab2a8aab2aea1a2c4a32fd75a6aa626a9d5b54d5768e7094d43515465fe455198284aac5013848122c93a0eb34363b49) (br 199 (k 6 12 0x1274fcb5bfce154d4d51d234152926659cb65ac1c4d61aae91946e9aa99c2a3975274b12fe464dcb735e0a27d0d22c83ace3b49) (br 206 (k 6 12 0x49c98c1c2c6473f0ab9ad1d4d2bea6bfce120f292bb0511946c8dc366aaca9a4d5314dd2b46e8e7084fafc4ea54a6a7eb19188d2760a12395a549f4347f97e93ace3b49) (br 213 (k 6 9 0x49cff3854d0ffaca0e5897f2317f2941441cab30d279a847923274adfe5648da7eb12fe464fcbf35e0b49) (k 8 17 0x256c1b2aff11a4e945aed7c86a374754d4d2568db844357e345914052a58c8c83a7e5fca44adfe5b9aeaec14af8b33fa7e41d3f4f9232ac9f5f90d5145ba57331fc95a7ea37f90757c8dd344354d93a3295bfce114d4ac8c6bc1431aa645a565993f1d1fd245f87f2fc6354d3f4ad2a0cec98562988747bfcb3abe6ba6eb741da21314396e51bfc7f23d3f27f0754851866258c6ff41d665b0ab2349d2375d9aab2868ff4fea62bb354368ea69c213255d645aa9ab1236bf918b741e524fe0a53c9f2fc5364e8ca56ff3844a90d5754d5896b46d7f2321aa99164f943959671d14d475fe5ba6e6bc1693c72beb592b4650d7f9c2a995d1570d2764648e9a1630794a0a2be7fad686cd553534434ba26a9a5153b231019aa5659c74475fe5f9ae9fc1693b9)))))) (k 6 11 0x3fd2316d9aa4a82883a763a46a544ea6646aeb4d20a41cff8ea9ad10a313a8f1fdfe53a0e1e43d54d1d43acc4a882d153aa9))))))
(br 104 (k 8 15 0x5bd5f1865592d445472ad23b78b71058ac442dcfea1afcdc0a352e2a4689756c456e1236293a8ac44a155d3c61cfc708c38ec9c4169a8da224c65615b1159c61a3b0548e2b1f2464449ed252d82a3a46969455236296a20a914548e8b730c9d8ac453928c25cb382a2b1b8fa7e9f09f23c939631f8e899cd4a5b07152b44fa3e8ab0cb188c1c9b9298a9058e9655cc90c7d6a8685352b656042d515b2ae661a14b147c8a96349839152754947c5ac750d9c91f4e55a08d4a8d64deb6b489ba8f1d83966c523aa6a6259ab44ba8eb4a9a8f8979589badd6b23cad989670513d4a95a8282ea54c52753e415564dd0761c5622ff) (k 7 17 0xbf0a309f2feeeb4cad212a4b38895aff0eed709f4b66e22b1148dfe222958f93747cee285692de7fc8e42b713e558a3abe9f2ad238fa6e93890a5ca5435235b8872644ce22a304ba562b94c67888874284bc45469f2dd0d7f90d2a5ae4348faa48fa7e9f61b8501095a4259953117f9aeb9)))))
(br 81
(br 90
(br 95 (k 5 11 0xb71fe3849947cb94f8404ad9d9ec3f27c93bfd660d74056e40526892661ad509f35cff7096ec5) (br 107 (k 7 14 0x1aa46b8427c7b355c27d1a33d5348dc146da5690c74af8e15b95f4fc7ba394f4fd476d8db1aa62c3519485ff5728e989c28ea0a5b86898a829c34f2d73f6d898a0a8aac2a6b5445952e1405ff2d086a7daa27d055ba025c84ae8ea1a0f5f27d4f415b6237056295f51cdb20eb77086dc9d1b8ed2441c996d9622a56e5ca02069204b76da0a4f0f67f23da2a1) (br 104 (k 7 12 0xc9157bda56474db42e4f4f17b4ae9e9da164eca6a7252c2e4e474c9af9fc4e52b94a168292b8e9931f1392dc1f56e8cb557b20b338fa8620b1f8d8db42e7e9f11d47d3e5b84f92e5bcd490b744f8b7a5a3693c75c24fd8f19c45676c9af6a188fced4d51ca6c74e1a592d25a8ca633b385492523bc76c69f1159da3e93addb707) (br 98 (k 7 12 0xa3966e11258296212a59a4241a5dc24559247497838ab56bfc4fc978295a8d9354851d2c44fe7646d2690b860e3749bcfd151c3071c2ad0e12c4b9969159d927437fa7c7094241d1f4fa92376423852747d056da1ab7) (br 110 (k 5 10 0x12d6da4eb3a3a2a61a25c9f95bfc2a5fe9badc4f96f1f) (br 112 (k 5 11 0x13b4753e5489f59a430724a95bfc9093e54a56b708095aff599524f96ed51fe24d3edb) (k 8 20 0x932c486a5603fc352b414d249a2502a893209723d530d58bfc2b5524ca7ca4c7c112812a5478693eb713b0854ec7792a3b214ac4ec7b3b8b70d7f9290eeb3a569092142bfd3724c52c7d3e09292aa6cfc86d9cb34ad217fa6e83a173b20e8591e93539210a5bfd279d9270d095bfe7649a9c22a4aced4f86a6d6ec913b55c42926214938693b95b552d285fe224c95bc042cd2b27daa204c924d0753ae450cee49a3e0e27f19c7723a4ea6c9dc34957f8348b17fcec93538648835886921502a70264a72266240bfcfe77040a24992c51d16240a0dfe9727c4fc7daa08344c7ca95b8408a2d547d0723e83a7d72db)))))))
(br 95 (k 5 10 0x8a9254d46d2354a294ad8293b2861ac913b6489fc14d755a223261655cc97fb14b9) (br 98 (k 8 16 0x4acad1aa499dc444ab3ba164fd0b9b882a173f3768e4dc272b52522abbc45870d53ba236727f471925684d24daa8899dfe9f1ba0d54193e569334dd931510d64acca1aae1849192b75fe871116aa0a8591522b334fd5727e59c94ad1159689f24eba22b2d268ba24c918695ad509192aae245aadd7fa5c21d92122971fdaa56c9c23e88a7c67245b61fc86a7eff07b43b6c4353d9d9269a9b688a7d924a44fa7eff6ec1c2ac9fd1cdb6a883aac9f36d92266db51d5f8891527e8ab55fed7) (br 92 (k 7 15 0x8290542dbab716e9749c5295a21c4e8c92a1b4dd2b49720cfe4a5053fc1b44d2b63f1112e8da4d3e2948f91f16cff8890a6d1343fe623fd1f8acb4429051fcff3391f3fc934f91f21506dd5b93f04e20cfe8cbfd4ed541c237112235d28e9f9ff2d6a8d556b5d01) (br 104 (k 7 15 0x375271779584fbd8915986ea530b93d3cbbd1c9da4eaf9fc6a89aa291a3e92a52a7a9689594b053551b4e4c96ea2b1f19256888d8c6a9bb3b28e94a5b3347d1b5ba7c4ed9b869428f8b36d8a2ca5352cdc2889630712d23496a528aaddaa354c98695ad7) (k 8 20 0x4c441a5619c8d156469d48f8ee7fa0d0e20d4a1752289166529229512b244952cdfe94aaa4fa8f0d1aa3550e85852c149d95b252764294255cfc989259f9252da928fed5254ee50c35217fa3e464529c50d23ead4f895234d5166499424ac356e2b5554f434929254ee509270d4853514a90c460ec90a5455fe5bc044492a22242942ff0cf1f27c4948d2554b076496280b6cc2aee08f8390e559fe4f96f0d13ea5415926db841263f9fe7099d124a8db1dca53fd061dd3e077256871367636c874290d49d1555d42ff47c495296da423fcab9fc1c1fe3e9ba0e49a7c959054394127dc290add9241d2156867085285fe8f90d484e15bb2566dd04c6228d4652d44a4a4a82362a95648ff126c986a027095a10d64b550138562d7))))))
(br 78
(br 90
(br 141 (k 6 11 0x93162d506b2dcb12fdaa7728433cb727e6ae147c2b59e5b9ae2dc9f629726489f2cdab050d51aed11aa6896c69a4858b4542326cb1d) (br 147 (k 7 13 0x618db4849517d66558c9354eeff10d285868f18655b5c4ed921fcff4b5aaa709a9fd1f649ba24ac935cc537642126c93761a0893fb54c53746747db6b70bba46a39fe49acc1353b2af1f448990693391f8ea264a3eb6daabf) (br 153 (k 6 14 0x36c9b29cb72fd0708cd5d616aa869291e5ba0f2d12eb3a6e8396f1f0b32c43ea3edb6a98a355ba2dd1f22d92691c26e8c9479a23860e7716e58a0ea1) (br 159 (k 7 14 0x1070931dd1f6a8a7568d74c8e183ce436daa47c93569323560e50c54166694ec7724d1f6a83fcdcbf35ca75693b8393c2fcb11fcd136daa569321267f8396c47e72929aa4ee0e4e5654154d17ed54949dc1e2a3548f41c9e6726e5392d16c77285ae8f97e2be9d9fe0e7309ca64e12858a809ba6883fd1f2ac936894324d3e80ac44fafc19e7649b6daa1aa8fb860e97) (k 8 18 0x5fa647fa6ed52b44f927071fe6794f2fd1f458db4950d4ad1fe18d11236da0ad5c08d13762a1666db54b9314dd11ed113e4996f07a58839dca147c56a0e7308f41cbf3ba3e1b656b54dd349422b17e8f91e56a0e8b12b47daa4795aa18bf51ccf5b88fb54b9404dd928932de0f4bdb81f5b6d5404b914270b150d0db6a91e56b44ddd584f9662247d6db54b9142285c2c529636daa4795ad13773e1666db54b91c2c520ed13772624259b84b9404dd1b6d50db6a91e56b470e24259b84b9404dd1666db546a91e56b46de1662247d6db547091250b14b91aadd1aa56b46c697)))))
(br 141 (k 7 17 0x1bb212fcb103faaf4b2566a344954cd6229735a0a3ed515a49c9aa674748e1a354b3345bae1033a42b76e95a2b572588b76a8ad628499429b96e58b3d926193e3254e2d652545a3abecf1ba3f9aa64ade3e2c4b95fc144849aa56c92e4a2a2ad1292e120ad52c59e12ad52e49bb256e5397f11) (br 147 (k 6 12 0x929258a96548d3586b24b90a72acb764972dd34426ab2b248d2c4d12ccc3868c96eb843fa7e7fa3e314c3438afa76a09fcff282a39ff7ba594b9986b9927f4fc6198a64bfd1f6d962d5) (br 75 (k 7 19 0x1ec8327d434e44947167ab42ccad3145696e8716e6ba594b4a8cf2b4b72ce0a3fcb32ddb624a62912db2547fc14ab2b4b333e7e0a53fe96829b6b71b6c599b5435c8f67ac4b907fc651f48daa3fc9f33d1f8891e56b4501055d1f4cd62d1254ad6aa1ae10ad3556e41d8a68972dd) (br 69 (k 7 14 0x67428b321cf64c9aacf0b1679668f19e9f08aa6f113559256972a7067b16223164a56c7c62973070cf6497270b5c494d5678cf2cd1e4f95a538ad2e4e16b847c94ad8fa0f3f042a3f25445925696280972bf) (br 153 (br 51 (k 6 13 0x19243b3cd7142a726cb90656791eb311164a025cafc2dcd7649b63259e6a8cf6e9a226cd7629665c97e7f) (br 45 (k 6 13 0x6a82e58892a223fa0e6eb24d547b3c83acc2226abfccf649ae5ca9c64a026e9b62b4c96a9ae5cadc3fa0258972bf) (k 8 19 0x20e9f20c8726cb31aa6b972a71925cafc9b956a1aae5989f2cdfe3b91e26c8f2acb383883b24b35388ab2501374db12a829b6d52e56e2ddae4fcd7404b95f9fc21a539a26e9aa8f14d9e4f9b60ab649b636daa5cadca716ed72466ac1cbf3f84c4f9064d9665386bb24a72e57e13e77157071925c9aab736ca716ed71925cafcfe2b0649ba6aa3d076788f6b9724d8c95396622aa094a86b250136cd720edd35455b44839aec5202b32e4fe15a5396ec9404b95f8dc23c7b21d9e0ee50b254e6d966324b95f8cf1dd1f41cb90a66dacc8f135649b66a972b70b7649b659972a711e5bb5cbf3f90c3b9064391e598b95397e33cab2cc7723c649c26a9726dadca70e19da47070d13559e7096ed72fcfe4f))) (k 6 13 0x30cab33c4b672929ab371667723c92a7c649c26e9665ca9c6889533daa70b5d1f19256a025cafc649665c9ba6a9c307)))))))
(br 75
(br 90
(br 110 (k 7 15 0x4fcb718b2b30c5b9a223acf41c49da29fb850ba59ac10d2052268952ff27daa31532495150c39dc9c629871d0c3344d59fca60e23b2751d0b4ec9f5b89942caba16b767b6c4edc26d856b861649d372b51b29ccf8ec842dcff709024f9293fd86858c32ddb646d8a95) (br 98 (k 7 13 0x35d4947c934e51d09f6b93567c6c55ab44d4ff4f9b6b720e41c4ca0f3f1079ac6d4916e83a37214f88d47450a3a3ea7b350ce50a7a3e91b3f4a839124594744750a3b92650c1c93a0eb724246a65b626566e143441436a5ae12c6ae36d4b254b14748eb860e33e72475058d83890648b845ba3e0ba37051ad5ad1) (br 106 (br 109 (k 7 17 0x22a48aa294a6b3f11286858cb4914753647566ff0772447d2ce0ea1a56214932cc7d9fa669f1154a4919f88e906890839691aa9245fea70d11439daae754e52b4b5fe3fd228e8fea789f9d4672460f2712d0d6449fe4e4fadc4f962488811c53115b93d5d49214914fd12bf1274ad0d12b48d055f9fe77ab83bd358d5b45d2470d1a31da48548a99891a71156c0ac298c650d2449f8be3f8774fb465ad7) (k 8 20 0x256a91292e63eaba8e93926d1435070ee9f216d72462b9265583994a349c4476796e33cb73184ec73679fe83a0c3856e7540496a6c918c67fb5cab6881cc75679af0d408968a586b3d2741c9b2ad160d2d71d42acff6b87b2dc713a9232d1ae48d294ed9e2ddfe49c355220c931ac41b3cab2921de5ad74fac4319264f8ee4586ba7c13f1996aa5625d1627f87d2e4ad4f92d2347fae44fd9e5bab5521512a4e12c69e1baee8c8931ace6cf0fe4acb18f83767adc8ca3a9596e4d93e58bfc48d314ad1da487d42a5ad76891b2569fbfca759c1496863ab9264b53b25291a773f1054ece19fd2499a37354f88515a20902994b46905b40a62809494b5ae56a2431a325b912b10fe5b93e91868388aa3495a990ce89202a4b8566bf)) (k 8 16 0x8ec948e8ce48adc46c90c7d7e17e47c9d1f5b8b113e46a54a14760ec309093e859291e56a3620e4f895479dc5b1b64f91d4aa145493ea14b586d724a56a3624a99a6aad0ad92a64b746d495484b53d328e3252dc2a32546d2954ab6421234eeae7fa7e3e8f725266b76db3c559264fa7211f828d74d67851eae1b6829634f9995762d3991a6ecf14249ad6b0a724d505254b121a58a2b53abbfc4dd2159d49a6ac24b46b2c6af1f0954acb17f825b4d8e9fca697db7275b8b113f35233471b6435622c6428fa2aff02c65b3f6dca46dc8c27cff19c7b6dc745696216e49d2e3ae183847523a4a42cf55c214a124d9e5bc142c49f2ce0b1f8db4421451205396794ab9))))
(br 110 (k 7 14 0x1c28a94a4691b8291f41c828ff95ab49592b2d8aba671fb399c9f6aadcdb29c267056aa4a908a494305486362ae7fa1618e3e9099c95a42ad4043395b3320aa3a531b5bb3c16ead6a93253acc122d567a728da0ec5) (br 98 (br 130 (k 6 14 0xba3e83f13e48cf45319c9e8ce5d0f67d88a5a55d3309136db436b1b5d175aa2228f942711272510e3ea7e398ed5acf0ab3da86ab8ce2ea965b55d175aa4c95aff0fa96a364c89f2655abf) (k 8 20 0x12d1f47538b6cff2c43da0e26855d6261b5ccf968fb1114c1d6226746c67a523cab447ca2328f2a094b49c2accf6ba8e9ca5636c733397160d1f4ed07571ae4f99e91033d2d9e59a46839b636e7f4514748dae599568399e8fcce5a2c49536c619665593f4f89f21cab6ba3e122b121d9f2dc68b3907a5a4e87083ab8b699922b10ffabad63da4e27e0edb2e2c193f2c4ea2227fa1c48ac488b6cdb6dbe85b1dc93504792e9254e5410b6d719cb0d147f23e52c92b6cb1498b1254ee6d1a23feae35ccf36d232dae8d727c61bfc1dc5b5890e8d8fe99b3e1a1632574b46d9e1b5364fa1cb31e55ad5)) (br 106 (br 92 (k 7 13 0x6324ca526c9f35c2e86d1fc7e222ad23419eae93cb436ccc372689db3c5f47cff2d8449aead295268700bcdb4b1f88d2b49a10e7f23526791220b6b74195a7f87fa1cab6ba54244ca1e92a4fd33524ba27c914688fcac9f3fd5325b3f29d5b05) (k 8 20 0x36c43a0a6da2425b256d90e3fe0a7120e7f9066b87a2681d4894889ac0a83495565a1fd1a951456da0b311574c54596c644a9ff0d25a43a0a6daba06ba5a0a6d1265d1348d36d122261a47d111a44d4b43aa350d4a882a0cdb47adc4aa6a82836926b7136da126b736c9b27cd7ae883add1f26c9f35e5a0ceb755843ade1ad10968f28926d19344718289b43a1a2448f5bb3c1c475234d22624b475689341b53364d0796ab21487a7149483438692352d4a8631a4553c8cf3fce182ab47fa3e47886a0d124f834a1a95488755740dad744cb4369236ba370d0f41ae899693b868dc86ccc9f112916787724c0ddae4fcb46b8ea5b21a444ff6b9066d68ac40b63fadca73fcea112b71350d9c8ff29e5623e7fa1d0507f0dd4749c36c7cff43869154f282add5ab3)) (k 7 16 0xdb35c4cb3c4950d5f92aa516e445291a4c34a830d6b4a93e46adc8f50d1b82a1a59b44455055b93e0d2a0b85016794e4d50d5f9aead075294d12561a0da9691ad182ac423e67c454346c718284fc155ab9)))))
(br 72
(br 84
(br 141 (k 7 20 0xd52b413d263b9865993e43899cdcfeb991cab94955e8e6767843b3d1e1375de7ed55ccc953867abe4deeea393ed12e4c30da4695ad53256e142cf27e52b14b923ec95fc142fe7e90a1a33c67cfc9f4985f92757c79055084a91ad53150d3769323068c14c9494e10c395a7ed58f943291315f48d2b5aa33cd72fc4d1f4ad628c53864311) (br 147 (k 6 13 0x30c324b12e4c3559072b49917d66ff10e7712526d926aa3c4c8c92c4ad6a8ff2c501325861b6d55ca9ca3b5c9295abf1c25c87f2ac1fcb69525a1e8da46b6cb16a90d35592b7) (br 69 (k 8 18 0x41d112b4d523f3920e6aa2247d494468b15111354ad3387f35d1e4de8683d2c83a22223336a95a4f0d5444ce35d1e4de8683882943491ab1120e7fcb483c7e67b72868387b23d4341e661ed073feaca48d5889074dcff969078f86a8d58899c6ba3d4341e979f26e8fa0e2fcff47d0799e4c23c7724d434c8e1888cf6a91152e0e56dec48e8eb394e6b8d52b5111edfe9ba0e8fdbc7fa8e9ba3e83d8c10ed52659e47a3e52e0e4cdae41d4e5fd5c6e8bf50cd74c858b3cd76a95a2d4b93160f3f) (br 153 (br 51 (k 5 9 0x27cb733cdb1aa5ca02649bb231926795a809726a98b3b0d17088528511649b629daa73) (k 8 20 0x6e9a26aa3e8f1ff430cf43a6e7b19eb7c1c5f94e679b7570f66aa8683cfc21c772dd07679ae868b5234a14147d43592808ad62972415a229dba254db47d116a9fc41d3e33cdb5997e3554e21ac936cd72fd0115a82b44b917ec514edd1b634b54fe2b19e6a9b64d9ae33cb95393e444b9314ad5f8c935cd12b4b913edd1664fb1488b54bf3f8dc5988f6797e3d9b60fa46a1ac936cbf35d012e486a0ad13148394edd27e6da3e88b54fe431ae21cd75397e6d88741d9e20a46a1ac9404b913e83b44c53744a9b68fa22d53f93c23d9e6b9b64390633c87538ad5f8cf4d8828db6a8d5415928090770adc8292a6dacc4fd926e9b6325aea719e9b2fcfe5b)) (k 6 14 0x53c1471abc957f24a4f99c531ec5397e6b9a28f17f4319e61a3e5f9ae53a86ad19e4793e559b653a3e6b92ad50db649ba6a9c307)))))
(br 141 (k 6 11 0x475a26e82c6470d4acd16a8939665fc75c21ae5bb14b908d6bb4468b560b4921a68a4216ed182d5c9288f2fc4fa42b782a8f1f) (br 69 (k 6 13 0x2fcee8f8cf49a6433da2589c26b98b071624d835cff6da5658a9ccf2fcd20aedb1eccf3b8bf15668c9d26d5156ad) (br 147 (k 7 17 0x448bea7add0729cd72fc254b343483b6d925c98a808b741cd7689ba126db1acbf345aa7f16e619565983fadcb33b8dd344d54794e1fdae5f8ac36d6e3b91e6b97e192b741cad1a2d53f8dc7f8d12fcdb5b868912b72b5071a2d53f93c29cd721a95add925c8b362a026e81fd4e4cb6cb14adaa085b6d4ab72cda25b047acdfe2163fa6c5f23dae5397e73) (k 8 17 0x314dd1b69926e8f97e6b94ead11f6d91f68a1ad519270a526ac1c5b9aa8388fadd3755ca735d0742867adc474dca735c42c1ede1ab574ed4923a6ac7e721295ba0ed1325013748693ed58a8cf1ec9914e67c1cad354db398cf1ecab11d4147768a1ab716e53b6c6db545f99e3d9b673218d72b48f1ae679b655adc70a5258c1c4f9b68fb549e35c53b3c25566418ee7b2fc415a290a1a6aadc5b94e39966db2d9074ed49284839fe8fce4215fe8e880a16469ddbc7f9b641e774b1a2809ba6ac54374d1679926a9b6509cccf33)))))
(br 69
(br 90 (br 141 (k 6 14 0xbf41ca3962126bf2c5aa648c535539324574dca735e0a4844e68f492de3fe3d738e8d741d4747e52cf10714e83d258f6797e31e8518f709a2a16ba3e9f18b22b4f1cd9e938a7b54c549d7f23) (k 8 20 0x62a3ae12e44fb250105767a4edd04cd2b0dc7742d1d9e13f42b3dfe8fa4e33c7b6b86b92a59a4e4d93e8524d7347d925c8a3a6ecf28e9f35d0562814edb9fa9635a42cf6ec941fe85a468fc959e938679665593e539577fa4eb9c9492c7d926e9a28f13e6b94e16691b85015fab42a4b12eea39e453825cad624793256afc91a7e7e33d47a797752e6e33c9f2533f4ddae20a1c49f205b65f93f58cb46da9627e68b6cce931626d9665fd5dfe29c2de9fa8a3fa9c5719e5aff4dc2fe5ad75cc5f9af5714f15d9e9b9af499986da873f52c969fc33a0225b0b958935995abf23c5f8589c32d174bf24d4e59bfc2b57e55b5e4ed5022a7fcfd636da7c7723c55b5cb36886d8db55abe36cd7a3a96b1a668ea7d23628e12e490b14dd4f44951f4ccff70972629bb4b67851d296dacf3f1ac4fccc498d627d1d6dd2dab07)) (k 8 17 0x20aff0444412650eb3222ab222a77f93e2ccab27e3e434ad6bb246484c47d2851b42b248d8284291b056884cd2142926c926491c6d076e92b41c7521c6711b056ab3c12b05435926d9056889f20c06921ceb0d4b59e939065b325aab109fd5d8d107a594a4a9fd454cc53a0e6bc9c205268890a8d10e33cd61fe83a9c9f6d92a4d6a80b68753b555a46cad0a736d074990729d0ad56ea02b909916243a96d526e4de660ca55cccfa28f3396c44958ea6484e4f94733c6d9e294b1354ad3760e938d5132db1928dc450b6bb144fd1b10a88a367d07725592b14b48d82a0286888a3ec956888a373d2227d13ead4348da7e4c95b0562972bf))
(br 141
(br 90 (k 8 18 0x14749c6aa7a629baa69c2a38d782cfc918b18e8839ae67db51d4649fcf5c26acd43867e1932948e0f2105fa970d4ac9394e83acca912386a5654ac5aa33d476898a09349da31d708d73543864ebf26ecf2e4c53466a152d52e427d216b96ec5042b0695a7ca52a68e5b89f6bb460b4916e679522fccf13f4fb15c28097241cb323acf6886794f496ea8427ecf4854e9397e2fc9b29dae49ccf2f7075bdcc689ba35cb2d2cb1166bf6a824cc659a7f2364835d07a5854b3cbf2df6e2fcb393cd5c209599c77499862956ecf29c4547352c9b68b5cbf82d5c05b95a43295b96620ac34f97e2dcad3249f1cc9fca59e526be2429fc169a4ad0519e629cc6796ed15268f1f) (br 63 (k 7 17 0x1aa59b742dc9f10ecf6acd432527454bf35cd55b9864fd9f2914a11aa112ba7a4c77679362933759d662cccf6191e33d3e9f94e19f4f5f8b716f5f27d3f8fc14324a50c39bb14d56793726ebe47821ca5454d59b8ce3bb3d674f94e5f8d50c53559e9f2ddae0d18aadcbf4c4b38fc44454a54850d64a0a22286b258a5c8ad255056a93f49d0729dbb23) (br 51 (k 7 16 0x9519e9f8b78fc1462afc21cd741d9e41cd7a780ec63438eecf26cb341e3e4797e5b27e4a9c21ab5959cbf9189ab54c588895a7ecf0ee9f9064ad674391e5f9371f4de0b5726a4d6ae88ae6a48bf9f88f53d674fdae9b891d5d498385b90e47a0e4fddc2cdba5f98a9f9a3478fd1435d6e16647c14874f4bf679052fe47330ad574954659292867c158a344c58685bca4e148dbb21) (br 39 (k 7 15 0xa727ccf2c53d19f052fc51d9e5fa0e8fd14708bf91a2282d5c33cbf91888b3cbf41e8e47ebf331929183bb3cbf29e0a92a1a6ec845391148cb729cd7a6a3769286d1c6be575f09ba4a22abac66bcdc4864694c1d9e0ee53b3d0714ed79fa9e10749936cf2ce3e2dcd74797e5b) (br 33 (k 7 13 0x30c42a3e88b3c2cc77678a76188f2fe4630e7f450a72ccbf678f643ccc679ae5f94e29d87210318ee9b2cd9e5388faf97e11ea3abe635b8bf2ceb73d8cf47cbf27f5f51d861365b94ecf0fd4f59d3f23e465b) (br 21 (k 6 9 0x52d665f94ecf1ec515216ba0e53a7c5f94ec3096c188f2cca7318cf1a28f29cbf3d8a7618cf2dc6ba3e465b) (k 8 20 0x51c9bc152308729c77678cf29d1e6ba3e3157f5728e9183bb3eaf3324a868bf29e0a6ec8406a98d0e2f94e35d013ba5659d5c29d474acb3aba0f9f678319669588ecf41cd7a788695b4741cdd344569a2d7478bb93659986a0abe16e59cae8e47a0f578f8c55f96c6e85bb3d4f23ca727cbf16e4fc7e0a0d76a98a2dc7723cd76896ca4a7b3319f218894f23ca727d072fe476f0d51ec936786bb3d1e142d74f824d92589722c5596aa96cf5387723e3e57e0e2027735ca75fcfc9f935708649ba68a3cbf91a532719e83a4e8f8c95f89fb3cbf41d1fa2843b3cd729c6798abfab84ad0ecf1dcb323e67adca399e83a3c33daa5c9baa714e5b91ed718abf12b2cd9ebf8b347a9e8fa7e3157f452d8c90876794e5bc153d20a62c950d19e5bb76421f)))))))
(br 147
(br 57
(k 7 17 0x324d1839aab30d5264c51edfea79868724c16242a425abfd921667fb24e1355868f0838f6db7fa6c192858c93fad53630d1e49b5c1aa2687b1d4a51a48326d6a3bcec9f87b56a4223d6a93285926b97261a9c70972628c5568c9478c32023c96223d66d536cb93156abf)
(br 66
(br 90 (br 45 (k 6 14 0x859fda2619926aadc314c33556e6da4c5ba6c10b4a95a509fd6e4db5c3556e8f0957facc62afc36d01384b16a9baa7) (br 39 (k 6 12 0x35c26c4dda2619aa932adfe6d97eb741ca18c930d6e324dd3451e6aa3e2ce0e142b723c9b6b94e3157e7f) (k 8 20 0x62a021ace118da22548d649aab716e932ac9b2cc25592599ba2dda26aa3c5b9264795659c1c324d53456e3551e4db5ca72025c98abf070b44db26ac93556e498d55587f4fd868391e1235b9367f1ab3f23dae598d523d4e3157e670d14349517cdb5ba0e6b97e4784a9b6b741c8f10b30c4b5b91e4db5ca72fc6b9a21adaa5fcccfe1f1ae6187120531384b16aa026e8e12cd8a0fe952cd2b36d9209512c633f936b736cb3688ac17cdb5b9663ba0e6b94e5f86898a25592b72b4d523c689ab07085a54a15b91e4db5ca72fcfe37))) (k 7 14 0x6aa0f2917f2318b350c37fa0ea79ae5391e5fd5c315aa649c33318a6ec84454a564972688b7494ad23c9b2ccb929dba62a0e0eb390955bb24d76a9fc256ff53d6e83936539ae4797e0e1689926aadcb326c5b9aa4da3d0729c2de16d72fcfe5b))
(br 63 (br 90 (br 95 (k 4 7 0x2be6bab452adc4996e294936d966d52e4c5) (br 107 (k 5 8 0x995b91e77216354c5a4a6ca718a2dce168cb45b936a1) (k 7 20 0x7094a5491a10b36cd2529c2a12548d688a1384d12358a265926aadc474c938441b0cc55b9aa6da4c11a49b44c95b8f6569aaab1b6629a223adb6aa6c6aacc0ee8fadd926e87091a85adc9b2cda22ddaa8f06d9fed1276c93556e2dd264786da7b7b4cd561aaff59c1c47512468b31dc4d96e6964942a7))) (k 7 18 0x7fa469ae256530e1a256b7495078a94ac9055c1ca76496edb35c9c92d24dae29d3f569564e4ad5989521d1f36d92d506ac556e4791556d3f2cd5a6b836daa46adcb383b4414f3914ead35daa80ae428592569665c95f16e59a3cad42d0768b742ce0e6bb14868c935d5a62972bf)) (k 8 19 0x2dd5dfea7add071dcd729c8f18abf044a62d53251518664bfc91d3d6e838d53b8c92ccc32e54e6b91e454b93157e6d1aa6498a6d856b24db2e4c55f8d547a9e4ee3f33083a4ac930e1a5c9a241d8a6ec843446db54c908aa5521689ba649866abfc6ad3d6e59a0e126d51aaad2dc49a4256a02b923cdd538db6b88f29c4c91e16d013854ed52e4c55fad42ddfea78be3b9ae5391e5f87fa9eb741ca735c8f2fcb622a325fea7add0729cd723cbf3693b18a7747ca19990d4d4c5376421926aa2a324c3355fea7adcb341c6db5c649baa72fd6a79))))
(br 63
(br 165
(k 8 14 0x2dc670e1324d55b8b953bfc384c95b9364fc7c17ce15b99e4a5537fcdc4f89db54c93756e679c22dccf4e5ff072a6d72fc14296aa69dadc909b64dd5dfe5f89d92b7fadc9b2ccbf8f95754dae3fe6e33cff83ad49b8a6cdcbf29cd7bf8ff2fcd7b591e2fe860db2554eff33cb591e5ab5c3fc9596cdc5a91f1f6a91f4d53b928db57c2e425ab54fb44c56d94f3b14219325464c59db854125a909ae53bfe0f3f)
(br 171 (k 8 20 0x11f0ad70972809bb2520a9ba6292a3ed541c33a6e4789b6b94e354c55fa0e8fce43764a6aa0e4f5052fe73b71a26e91f2fd056aa4a36d3d83c54539ae8389091968a56869b6b71926ec954341cd5428d5414ff33cdb398db3450d4652b47e7216e6b94edb254629a26ecf4bf4162b3325656a726a8ce5055f48e6e054e7a82c5521689aab726c9e92a90acc435929caac648ce80b6dfe2be6da46b70ad7f9c291acc56a6c68a3e3e276c9384d52b29ea42cf12167a3c43aae0e0db6a972809a248cdb70adc5696a9b6b81ab2370b5d07538679b662b5cafc7d7e30cb9374c519e61a6492d0c4a9b65999ed50ce6796623ab42426d9bb25344b32b4d567a3c5055a36daa35506355263551ed729c30e4a5a95a5c98abf0599ae55bfd35649a236d676a9c30747e7ea9) (br 84 (br 177 (k 7 13 0x14f5bbfd5f1dc59972a759cbf35c50dfe539ae3fd9e446bf37082b54dd3856e1aab77f97f1f0f6d989ec45491c24d93f1fa99675653d9dc1c354c30cea1afd4e1fe8599d9e24a53cb5499b8b3b55ae8f8285494fb6c8f29c709aa6dace0f3f) (br 183 (k 6 17 0x17e6750c4e525193437fa9d371fed712d7fc1c1926e9c291ade3e5fabe384d12e4cf355fe2386797eb73ba7e0a1649b65cbfd4e286ff6b95f48e6e149acaa6ff44490c8e0f33) (br 189 (k 7 13 0xdb0bec5adca733cbf35c67ace5fa6e6bd3c1ba59a546ac15215bbfc7f9ae53a3c4dcdb7fd0c4853d88a523555947e46565217fc1c35ca79c91e17e5c98ad74dd1f9286713e6db5ccf47daa1aaab3fe0f3f) (br 195 (k 7 11 0x5ac539ec3fcb66723c6bc947fa3e5fdaed550c12d3251fb5ca53eaf89f9daa7070a747cd7d38a64fd3735ca72fefe29d1f1dd1e1aacf1aaaca0a90ae6ff252a9a46bfacf375b9494843fd535ba54a9a773d83a8733) (k 8 16 0x8f97e6b94e29cd7c691f391296b9ba9bc944f9b65399e254db6bb5410c6289da7d72649667316db6324b3aca7a3fd5390c1c4feb26d86bd3d3747eea5253b3fd3747e721a29519e5f9aead294b94b49194ae119256a5ad51ae5f9fe4dd4f2fcff3db16223fcb72fed72beadcde4a1975cd6e9bbfc7f96ed72fe862ccb9d642dce135d2343936598d62feb712d91b5c9b4ad9c889ff214f60f3306aeadae186ff2fd4e9b8bf1fea74dcbfb5cb64ed5f2769f16e0e2dc6da46d750d3f2861ba3b9a28f33cab2a6b7afbfc48cc0d7d6e7fcdc34549484db5b97f1f0956ab362935966d214f59e7fc1e679f))))) (br 177 (k 6 11 0x4ad215bbfcbf59cd72933717f1f27a1a2ff90c1c494d54b4a1525ae19e6729cbf35ece8f94947e6e54d5f25aff12d6dcee0f3f) (k 8 19 0x17e39b54354e76b1aa5fd0c6ba6f251b617f5548556d3e419926bb6ce690a7b070d74de4a1cdaa3027fa767383edc83a86344dd2649bc943fdb65fb554324235a7b0742ccc524a116dae1fe8f97e5b35cce4b54947e6e2fd4e54d3d838ff5253747c9e99f0799ce42fdaa47932928db4f60e1feb720ab3cdca729250b5cbf41e6615a50b5d1f4dca7025b3b4a4ff56d3e4d9aedb4f67f0739c546d94d2b52550c9ec1d0a0bf4050ad550c605ae8fa6f251aeafaa6559ff079f907595735251f12b6b8c953a6e8fa0f3f9c83553e4a95a50b5c8f29c35d5a479aacf1fe6dadd1f27a8ec1cbf8adec4e5433551f2fcce2fd4e33d4329e6e142ff54dae4b60e50c4ee3eaf90d485feb729d370b750dfed711fa9a466ac1e676f)))))
(k 8 16 0x4f9065c90ed707b278c92353e3b88894ac92347743b3c4f90680892a0e56a22cf64a3c0fccf47d0e2f8ce3b8222ff43a7ec919c773751f47867a3e8719c339dc4459268a3e0eb30ad1117f89e95649626a9ae5ca9c9da22324d74055a2b58a5cafc7f811d5a8d2949927c7720c484d1414dd3ba3d9e0eecf355b6354c936ccf1aa64a3dae1079db24b9374d71524f902828d2d5538cf2544fb548f3157eb506e95a3d87143b259e6250751cad3758a1aec92b5365c867a1c5f19c7723d1f1ab07598b953856a0a52b2501314b95f907132529074f9061dd0747b3c24323285494f8d527d36d71076a9726ba9c33cff4f8b36a97262afc4d9ae2cd7e35cbf6ab6d6a85)))))))))))))))
  · exact (br 147
(br 128
(br 127 (k 8 15 0x13a46a6a5896a68c34bd4b41e4b55666a2a5a2a489dd9cb15661a5162edd0dd58a3a4c85aaae8f5e8abc351d64b046e99a32456cddb3b1e8badc2f6525b92ec186a3216ec13755b8ed0c8593f2bd6246a3aa084cad2bea32acac51d1214fd1ebd60a6a4fc4d552c4ab30d4650b708aea62bd15b9dc8460c5d3f64c9427e57a8cad66896a5286ac5820b72b56294c5d416e9320b725c5ba14ad6ec5d1970ce416b3559d5d59a7e4d57a24a85b34b5304a4ce49cab29e83696ab3ad9396ea7f3b183650b59c8db35869355263a23ab34fe32272a8a8f69283935dcc116edd4fc3d83697157575254e8974fd9a51d3f6096b730b4a1c77599365b9694b8b7609ba9fcec4c56e379164d93b284471dd2e9fd0e2ed5) (br 133 (k 7 14 0x25b75595450c1324e147abe57d5c5e99a2f4af4c55b7088f64c9427ee15059a689824c8b52e49d2b56f3929e2d44b866379269112650ae65eb345eae57e13aa2afd0eab887478498de43a8c2b0579319d5f23d575385fa563791e9129e872e56ed5) (k 8 18 0x135060af423caf53d7b434956e17a5fb0457d0e771d1ba96a4a4a61a8c9434963a16e6bc6d254d51da3896c3428b3f86c951d2b6b49ba3dd0d399db848ea6a434bf21d199d9293842f4b9609ba4b9671d086d7e3aa3a531b4656ed5167a48a3dccee958a3634c758525b18b731d7a4e676354e111b6a926709bc48a8a282a4ac545564b9cf4beb7060af4be53b1c4e6e6d7af860d2557284930b16a8d52b50d24ca93452e244b960a6210637b85bab7042a425097add4c56e870b76e826d1d3d8debd6093258992c70b0af58298b5e9e13c5f0964953950d1b498c635676a70c13d8c649a5cc79f8b54e45c922103315a4b3438b931848d24ded50b56aac40e13bb5662354a94b8d527566b7152274b32d5aabd037b551b5051d40ab221559475254391a4991b55d255eb348ea1a5c86f2dcb96a8b758b057f17)))
(br 110
(k 8 19 0x3850b12997a36a1a161c252a54b35b8ee25ab7439450dc6d07737a452e305ff170e1284b1969225a8478d2509323eadd82bd1fe858b726c978bb445eb1c6885b92f1717a45c1dc3352166a94f47dc257cac2dd073054d58c4b94e8b95e910acd565a9a9d4a88f31d16e85a2e57cac0c6b797a3a4bd598baedc216997ac6a68e160a0c385333065e5aa2ebb14b60ab297897b06d31d949174ad633fe6222eb14c4c1182d59cc34959177091722f3531e7218296a8a2c702c48c1514752ed1dbc957516b23fea298b853986c948f81da3a9f966af55c14656adcb38e91d57af65e9d91d14ee1858ad31c4756f2f4fe2f21)
(br 106
(br 134 (k 8 16 0x12d48aae99ce56316ebb2b485cac9e976b1a56314508ee49ae6968c59da8c5b94d57dff571023b966b54ce72c113f4b52299a722949b5a917272b75489c95aa95084b91e11e7142d4d555395ba44672ec9b60ca49696a3fd9a2765ea671d2ed2b6092f5345aa671d1d52b5083fc8f29d0e5ba528baed394ad531914e5095a5893f5e9762cd2b256b12f4bb548a756d2f42c971764657e53c5d071225d95aff66894a8629e5e85da48ca5f3f4c55b9693312d195123ca7a94a44bb27685cad82e109d8aba2d6749cbc4bd276f2be31a2e4bca345c639dcfc42e926f53843ced1e10e770c643cec599625291e4d92260a85fe4eca10ff23cee4a67650926912327d0b341d314653954a1d6ec9) (k 7 19 0x4acb34bc9717a536570b0b35b8b33b90e4b4a1538a1afd4f4bc5c59a5e9ac1c3056e3d90e2edfe23a4ed0d775cd6363c40dfc5a6c69893c8e97d6f2c6a2a866f2869dcbe2e286b1c5c8baeece51d1758d7159c83ae31d2ed7a4bd1722f392ee7e4742f57e5656f3b45e5719))
(br 112 (br 134 (br 157 (k 7 18 0x598ee95ddcb3d6cbf94e598bf8ce3794e5f95e56acd6745eee28c7b1214b56e5395eb3ad853ab4c935e7f2f2b74328a59585516422b689a8d347f97e908949a45ba2e6baf485978c8c85495469a294bfd5436a6685b088b97f775355babb04486f2485925153f56d35549454855b2aa6b9933f53692536b325) (br 133 (k 7 13 0x1212154527456d7319eaa418af45cbf29d5a6b9932f28a90aa2a48c998949a6c94495264a65a1b50a5eb049088f1bcff53caf9ea9a2be9629cd7166af978b3988bd305592bcb3a296517aad0de3bb267f07) (br 127 (k 7 16 0x25485585252b294831dc55b9791a5555bbb88b45f3625525c68579672f5355f45efe910a32beaa6704bac57748d8c56d4baaac6832624aa4256ed2486b220c95549213052d1c652ad19b4788325c8f45d6e23cb725d82bb0a35e976152bd274ad5b8b33b942c9) (k 8 19 0x2fcaf15e5fcd52927e59a3621c6b97e53d9c43acc8b15e45a0e6b95c52d6633c1813c6d294335797e5390f6722f362ec57accd722cbf21c962fd0729c8731907534c1146539061389f670ad47856a3d4223cde2f4852850653a5a29ece63122258ce8e8a16495ab35b91d0de5f85f2fcc659c9e2f4a14b566b70c66489e5196645a1c8e85ea5ab35ba3c515215ba7e4596647c1c1bc4f5b9164797ed73dcbca8a8a16e5f90e57dcd3317a5694257acc8b4fe5e292b78e94d306535f0a95152d9aa3a931162451d2b4f6258c649983185aaa3a7b24c97a0d6e57d6750c4aafcee16698add0e1472f2ce5d97e28e9e9fc6d254ad636b89fd0d635389fc6d2555d4358d2f17)))) (br 140 (k 8 18 0x292710a3d6d49c4b3b5d23683d152153422f2f47d6e6bb040bb5b91e5f9ae57cbc2fe5eb8d1d7a9d8bd9f85acbc9fceda29585fd5d392e6c1cbe2f2d2424fe2e5989fa0ea310e2d52ab32c4af5e845d6a23d82a2a82bd1455ea552b15eb352c941a47ba685f95ebd15e53cfd2120ed1978ffa09262f4d19d88711e5fa3ebd3468e9593d55cc14b49f97f254be2ecd057af65e4986351c7712d5eacd6e2ce764eee241da22dcb34ee56495432aab0abaa1cbe2f1d) (k 8 14 0xbd334c14e458ee69dc9428b434bd9a4ee6a58d434c52f0ad2f6e69dac73f92c5c29aa0c942f55a9ccd49d1399aad4a28972be9a9ab35fe262cd2aa5ca62bd494324d79296b4997c1c56d49839824c49fcf4d1668a59635d4f54d0bf498bf8f95ead25e8f95ecd1fe64af64b0b1ae3047b25cb315f775b8631492b56e57acd353465e2c2c14e495c961624c236934a99abf2ec7712a92972b717a5089d2b56e3b90eb31329285bac6bf57d2f60a9ca18bea79434ea5e2e14e43942b32bc3196f2bd1f3b966b70d12cd6f5f2be9317a688a4a7b8f90c2e0f1d))) (k 8 16 0x11d90a6241d434bc85494ad304af7fac454a168b90742d1760a62bd14e1429da9c9f9dcad21e2e4c4d785a0e56c9fa762a5668f2edfec915e8b98e979ae56856ac427aacc2e728ca949caa3350aab52b8a732f2bd4f85ca49ca2f1d5b91d234ad0d6b3a7a4399aa50b525ca55b90a56ac5fe4a51925eb757d3b17f20d1e2e8ce42a86284b32956e23d8256bfc4492f41d4d94c2c5b9fe43c5d7a2dc4a65eabb5c5bcecc718e2456f0b16e6395b1716e56bfd92d1)))))
(br 144
(br 112
(br 143
(br 94 (k 6 14 0x11b3048f05d1de0e23c93274915b9164d92523cb746d114f9075791b4457ea9236ab897a829dc651b5ba6e3fcb783d2c2756e4f9fe8baeccd) (br 102 (k 7 13 0x132af2fc9722e58a76858cf4c533392768597e579ff252ae9ba2f2f13a24cc95685da4a9733d331109bab5354bd1167c6c589663f8977f8aaaa57e5db0422d9e418b1304a92b52e2727157c1c1ff5719a56066cf53f061ff251ff07446a6139aba96ff29f5331a7633c572bc4741e5e3787fd5d268f) (br 110 (k 7 17 0x13944419d5a3792e3b90616aad4991688b3c7f2ec8f19e3f9622e5534bc1c20e82cbc4e507bda5f1754e9e0ee7b2c488d4ec620ea925cbbbba76b70a94459e5892f41d1b4456e54d3b49abc163a7a76a4add2f8ba4aa691e8585d95e9d2b6229f) (br 130 (k 7 12 0x10722e838c92e492b3d3f08b4fd5a64c1cc381073838ee8b93c15b172de4a23cb797a228d8931068f1dcaf03e57ade0ea9050526cf23c4bd5ab1aaaaf83849b3c8f2beae24cbda56af0fd6f4b13a153252548312a449624eae55a9709759dfe4f8ee4952f8b96ebb) (br 146 (br 74 (k 5 11 0x13e8d2733d5342a70720e44e14cf3054d7f90715e37a5e1627f392a4978bab51b) (k 7 20 0x5b982c89f4a49925da733d5352d1354ee7a969645b9c4b918233cff1bc7f2bcbf4dc972dcb159849aa49e9f8bb12e5b97ea98b897a6e2a4bba9bfd8b4ecc616a99282979815957d194b5bc972a9369172fc49a5d1646d3f13f9cc5c5fa36972dd3ead1814dcbb25c3fd2e2be0e9baa45d9531722c4ba7d5a8d)) (k 6 11 0xad3260e97907a6e04a693c46d5a4caa45baec2553a464fa569a25cce45aa822b56e18267a1668ab65e30a98ab69a4be372d))))))
(br 155
(k 8 20 0x53caf28a92a3a96b3d831ba5eddd592ee23a5babc7755d2d67cd42cd5e4f92d67cbc26aa2982bd5252d97b5c92a7216a668ef1d4f45b982dda48cf4fd1b4be5a49458cc992b3c7f53d2f9d81baa9568a951a7c7721c6ea9ed1add7b1705951d27c55aa9a32d4f5450b9b69a233e3b355684fab4fa2cc59a7e4a4686095ab72aa9ec5caab3c651122b53a5ccd5256e83753eb735c59abd7a27aa49bacf66c445196613d6e4b99f2223bc5cfe52c811ba66d246ea3b1155d9e204a0a529aa3ab716e59a1c4955752ea6935786ec44bd2a6c7abe5e2bc7b9fc1c15a66cb4bd4ee4a27acd15a4997b2515abfcd60e15a9ecb426d355493e5ec9492a925153568b3622ff)
(br 159 (k 8 19 0xc9929833b4a467c146794d60c6415a9757a92abc6c6087b233574e5059dd4c2aeada693d9cc2c25d82b5ace3b9059c857b0e49a5c48a726493e7792bfc4e4af7f99e5f89db3d2d15267abd4f2f0a6bfc9f28c28d3e3dcbc2a4c9a9a5f258693b3fd2f82a36d715b64e6a9484b2e61deca932cabd2b6bd971325634e6a757525fe2bcc92f549d381ac770f44f4992e668af530e66692c6312ea499a5e9ec6fc7891324b88669dcbd64bfed6324ad2d42a55ecd374bd858569229c96b56e166babe5f071559e8cda8a52192aa9775137424d7d929556ede49caab3dab963107aa8a3649ae93c78cd49505377024e4bb125568ad66a4eca2aab2a729eb3505376924153516356a92b2c94dd9d8569769f2fd7a24b6542d2f4a65b17) (br 127 (br 139 (k 7 17 0x139262a8cd541125555119ca9255cbd52662a085dd5d1196a7b532a660ddc4d5415e53dabdcc5164a96a5255e7aa4957446736b2829693d4b535abd9c52565968ada0a529ca6b631539293d889795a5315453dab8a4e14cf5a6c73b20e609494f6734f) (br 157 (k 7 12 0x1872c498d2d39272a5dfcdbb0e3fb5c6099ab5a72a5d3ca79314f99c494d14354b5698f6694d52e9e971dca5a6a1524bb5d63325393b89ccc569a99634d539325675709ad6d6933e2260a9a55e5e4167367) (k 8 18 0x53531a9ad6671fc66d39a9995515315dc2ceaad4de6e62f4afadd5c5998243662bbedc2726322eafab08b2ceaf9f1312cd5e29b0d5e9855a5774e6238715b5de5e92a9a2bd772b457a5cb709cadca3ab9dd2d8290d19a5ed24ada92a699f2526b3d88ccc6095b4f53588a720db4d16eab9af5b10d6b96ec115f3197d2c9c99a1832f5365a16698cbd4d5ed3c51593b58b72f45e95f87a9ab6274cd13d4e55a4e8a33059b112d424468ce555a99875def659abc2d4f6258c62638ba98d7bb8aa99357c79dc5764a86a7a279352d55266af6664445b946bd0bfcbea6af59e9611e5baf69f0724cb3ab65dcb135eae29a889830d2d45e95ecd4b6964f5314b5114e6a64be9f0b))) (br 131 (k 8 19 0xa0a7264ab34f0b368c4f54d5e88b3c167415797a88dfc59d41578a5abeee11d4467a3daee4475f8764d57a9827dac4170e5786b25ef75355e9e63d532cf4915b9ad5c45a3b1167d0cbb8fea5977a78af52d4355c931dd9f1b054ac77f57a9e1dd354a44d5414a6a625abd1167888929a4b3c3790e66abeef3302c4b522cb33ba2249b3c9721c1dd1124d9e5f126b1e3eae24dbf59444672a8939a4a837f6bea63797a19f2a497b9acaaba4ccd0a31c50e1bd6ebda7c5c479ae2dd0e3684d91e59edc669ba671fc99e7c5dd6645887a9d2ccf8b3bbe1e2245c8b2669b52d9f122b3166cfa3c23a569af9327a960ad20f1f3352cb3cfadc5dd6e4d8cf875e96719f53336a9acc9aafea7aeec1ad634e35a1cb7a9d2dc30b733ca9a9eddab10d4cd679f04e5ad112dc9e13f1e11a7f26c73598b385e1d5f2f) (br 139 (k 8 17 0x494929119ca837f13192a22bbafca4b0296b3c1bab72b5113073ed786eaee60de583bf9112f71e19b1167d0c67c6c58c33c9735f0e4fb6f4356867b1f5d19f4317ea92c6975b9462fc7f6089f63ccf2fe222d7876fd672ca446c62edfc3751d67ebc2c70ebf9ccec5b88db348d96f254452d16f0516e8db7453afeb3a62a192daaab59e5545dd3b56977510ad8299a5ede53d5fd5c6ea4a35cbf5e8dd4d52588919968b72fc5b9a45f9346ec445b99a5faf70e14f9f14eb3cec9dddc872f45ea76b72feae17eab9af4959e372f1398e9ba204c982931326dd19ac12db6b19a4bc6c3059e4396e5fd5c6ee049caaf49237654985dadcb2ab31b292aa9a26eaaf2f968dd4f52d9d8d72dcdd0b721d1b6ed0d5717666b057b4f) (br 151 (k 8 18 0x1114ae76444599065faa73b33b3c968995fa1c4ed9e2f50f770675f90e5ed9c4d4875fa7c9890eab86095a4c9a46ec44abcb59ea714b479464ca56d588f2673ed1b1e4fa660dd88a3c88a8c99c38dd5344cd464ca1ccf09967e1ece264132b35da72c7aa65459b95a1c21b7759876c7c2eae15a4cb3c57256c7c2c6f53abc2a61a8c9713252b13c6147539152694667620aa946d572cc86a32699684edba5ca749d896ad8889aa8b774ec5693a225313754549475548ad2789d2b5770d21b1d0a7d744f52cbb6cd9f1b8462a4912749543c6ccf90e9d89e5dc657a2ec56a4a5357a2b4bd51535bb94b55d1bada245d8bbb390da9a56153954b53edd2a64fcc441b3d5eb70ceab8732ed5e1b7c993c733279f55c39aaf4d4e4f62aaa6af49521aad5153528a9dc151217b0d4745bcb456c458224abd13eaf4ee62d7) (k 6 12 0x13999c142d72b5ecb35bb0eab85babd57bbc6d3b42c9ca364ac60a633b2767b21c4ad194467693ab8abcef0617f49cec446768298c5f9ec8716f3353ea612e95a9e57d5e16d7))))))))
(br 110
(br 91 (k 8 16 0x1174bd3909ccd495515421269752ca34dcbb4bccf5897a29e97ac4bd36a1c046ddc938fa764ad319793ea909793ea9a28a93eab24be768916d9799e83a62b18284ee9ecf8089ccbc8d2b4c726ec0af44bd2acf3024ba85018e92f55d371431d88abc5e9521061f95ea929c97083548fe57a76935693a2b4ea2371f4ec4a552a5cbe561af97aa4b12ce725ed392733b8892f31d074dc9aa0a9714e509052bd2e6130460ce63ab9) (k 8 17 0x42d374449da631f12f83a1ca72229dabc45d3f42d1f6391e24c888df2f08741c6f97c755ebd23e26e5698f1157a7c66a7225eaf020a4caf31c815cc7c55cce63a2e98af55a2b4910a758caf4882455240a4d5a9cae4cd8396222f1b4e48da73374bc4e4cd509222bc8b29d63078e88e95307869054751e1ecad0d2979721733556cec97a0eaf23c20c9b5893a5395e569022b57250b342b4719b89f97c76224a455d3b4d5375799a5363aad23e02cf))
(br 128 (k 8 18 0x8297b174fd3715b25cb326685a774d5b8ad26672ff11d18eb93fd5a0ff4f4c3575349993ca92ed6e1af1742c2ee6685a7e9baca2af3156da5514aba6f5d1ce76ff9288bc74d78db2423d4f6ba7e5c8ad16e2a67685a9a9994d9faf453585585252d6765367e9c9712f54d99c3464933450a9af3714ed7ac488caf6ca468a5af69b2d7f92d1397f9af0d9493b15a3fd3f5ec95458b8589762ed6e4b98f4f2fc2792ea5b3c638fe52c9767cdc9ba6299bfe3ac113f2b446d7ebd8ba6e8ea164153d27f252b43aa3ac109da3d82bd7f828ac14951b2b62e85cfd3753c8723c28582495ae439254797656bfd922548ba969ba569da16b0a3ac11452b4b58ba0b434e42f62e8595b250ad495397fa3a8f27e2f4589ecad8b9178ec6d9ecd) (br 130 (br 102 (k 8 16 0x6897235cbb20d2544a6435e5e9fa2f432cc43936479ec7fa8c6889135d7254c1d1b1671107724c5f4462e45d3b24e3e133170bb5ea5a88cbd0e22eab88d83a8cbb24c96a764ed17889534ee3e49a5c0de9783a4a889ddfe2365d946278a3abcbc4bbfc1dd262f92e24d3b28cbbadcfdae45cd75384bd1b688ee54a643890e85c1c6ba8d5eb125e10ea32edfe2f4ff444771ff1f4ed1e4989344449a225aa2c7723cbd16a5196256a6dae27f1711685a2ed753b24578914e51d3241dd37073d88e92254c1ce212f95a72869c4c925ea1a368b9ee22097a82349cc75499123daa4b11365f91749a04488ceb3568594e45e8ee3490232a445494ec92b44e553190e286c451ecf) (br 104 (k 8 18 0x1fe97c746392e5ab5cbb8386f235468da221fe9727cc712e6d56ac429a4c8e2af4b49347d658392d448f620eaf4b84f976ff1271d122b946883a9a98abc9135c2bd2e4449383ae55a15a5dbfd2b474d711298b02af5aadc2ecda589524ed491731f16e935aa2235d8a1b5110e68bced1f2a55ac913f83a3688897aaf3156c56a22ff47c4796e51c1cb32868dcfe9616e8da22ada24b308f5796651c1eba1aeff0d797a0e8745c9f20ead8ad98add7646ce6bd) (br 100 (k 8 16 0x29c2a4731653a33cb7868da3e889194a91f44f2ec735e95a45c6d1f50f312164bd17438499ed112b59e0f44f13a61223395b8ad2754eb9117598991eca34389921cee0ee9928d3e4453f19d9e17a18e3e88c1c670a928eaebb9dc83aae9da1d1e55c2a4b38f97b0745d5a1662ce765b13babaee83a3e8b9dd110ae2cd3ebd2b56eff13b564ff4a55746e7e0bd4faae2d94e2b46741c8f49a232f45cff39850d2598a0e9faf53b12f54e7e8390739a4c77a582dcec6286156a4c9f9dd119c8a1a4a51a375b237771b54d17a518ef07446bad711e45c8bd0d075e8ee4c4cf25e8dc1c98c5d2635cc745e771d) (k 7 19 0x12e39a965d8b308c774cc443b95e97aa43fcaf4ee228e88ec1c891ecb35c93f1ed5b41d52bd1557f95e5c9ae073498c26390e4d92e29b5c914e51d838d72bd1d41e3612688b5d1d24a9789135e0e8ebfd462f54d2347fc7532122d7083488faff4755ab1048ab4e24aa925889cc1d115c838a7e9120cad7f98f2c4ff2b63acf)))) (br 140 (k 5 8 0xc15e93eff2dcc9060cbd9e5f9ae838c124ccf25e51a7660af5fecd) (k 8 20 0x19e57a0eb1092cfcb899f070934e4b39d99ec12b562ff10b58c74495fe9d95e18aa2a4b2f3fd9e33d27110c17fa76a0a16292c18ea22bd15721cd708f2b59ea7978cf42e9e050cbd4e3bb3e7e4bd1142e0e4ed3f2765e90ea30ee28d0743accbb7fb246b8bd0b55b90756982d74c4cd8590725264cbe3a19abd324499425e993074e49d9424cd2929b3b5a97ab716e4f9622c5265797a2f4e2ad0b75eb05fe152c52ec4bd1f2bcff629728e863c753a04ca7256a2e9724cb39a9374ce3aff4bcaf6690726656a529dbfe1ab11fe2849b6b92f1766b99b0747a3e127072cc4ca255e2cc894faf428ac525e99a770d7f8bd6b8a6b5cc78e972c913b7f89da9b1d4355a26a2ad2c3d2ec2be6a44984c15eade22d1))))))
(br 141
(br 128
(br 139 (k 8 17 0x162c191155e7a55d4f5fb5460af49e96251b2429c9724d625e96edd058a45aa5e9ba8715a4a84ee044ed256555d119e97a1525a941a2adeb716658b3dba52541444c0ab2a7ce60a33c2c5524e9ab318685ad94c5d5cbd92b84285116a97a5153f29f3982ae4689495cd3a324bd1925eb3cb33756a2f4b128c51e0ca3a86a88c7a7cf45cafd822fcafd2460d968b1d1b39f8a1a792612a40ab4a9284488a9a2aae9b13639acc398ab9edb34da5d9e2c4bb43abe092b04ad64a0a6ad7c64cfc12f1650d3f4deee398a925536cf538731ec4b21c6f1ab114149327eaba562fa9ecf16654946bd5fb3417ac119b314e529a78bd494cd9b8a797ec1a384f98e5d97ebd2867ed7) (k 8 17 0x23c8726c9f30e4acbd43486c756e256bdddcce1772dd2a4092654cac9f4b8c92e452e3a5cb058e2d4b28a727c965455d4b4975a5454384fc7529a7cac475826eb1c5a93d8eab22577b67c6d2d59b49a38cd51495a82e125aa0a7b4f4c6aecf0bbb3c9795a8e54867c757a4f9a227d4e1662ce3acf5786795eb32a4bd59cd1888609ba68c758f3709729e92a730512f29678cd0e667b868e63cfc304d15dca94356e23a44a0b4f0f69f9124bd1d3ed7))
(br 130
(br 139 (k 8 17 0xbcd24a28a554507164895665aa0b5c96c744b97acd25650c67cad3f24a2d66a691525a8fc66934839ae5b96e925154750d59475514fd25107a4cd50a2d535474679bb2b498a4ab25494f56513696144495a92b3e5ae11622a460e932d565c2344cda097ab928a4989f1726696a4f68b49708e3c758b35eca3865a1225196ae1335591c248a834554851d438eb84dd314cd35c244c75cd3d63390cd9c9c2306a335436883a9a9516aa2ae63a66a14a78b4d44cd8e93434a5e589aa5b1394f52b8ea5e5899a93a4949386ae25e41e3b495eb245a4972dacf615813757770972ac85054db6ab2bbcad4366977535af11) (br 103 (k 8 16 0x869d4675542c632910bd88ae4ad06aaa6329c84a552d54b4cd505393257217a86b362257d648889cdc56119a5cc45516489c922b9445aa15242ca4916ed14579aa28256aa4912d52d27f3927e95b1572668b954451e92cd64d3c27cc74acdd949474bca72dc51551a4af449692c71632b435931d135bd93912735318a4aa539474ee4d53e2bd2d20e23cd5a396f495984792b4f47c2a50ea7d1d7728eb32ee9f9584295921693472bc57d5c571524fa5e7e27551192cd256a94b61ae1) (br 151 (k 8 14 0x28ee11a22829cd3d9f111a2ddd723244aa5a59a1c4350a8fd3c54622aba3f7770870cacd14b46eaf5778eadccd1664f926145b58972b1336727d0eab85ddc28928a5aa9e8ea94bd1524a68a8ea72dd5babc384b94394d4fe8a8e859a1ae14a69e3155724d5ebf1928ea9c3453eb385b94e634ac4b539b786e2755e9f5286327d5b13f770c94aed34544833d242dccd42ace95d5c8c9726299aaf1a24fcb69a27c27cbf3d8c6bd2be7ed7) (k 7 16 0x4794f072fc29ec93758e5394f1c28f83a1c344bd384216922457a88b25ae0c96b9a2a7a3b476395e019b077762c9b12d4fa3b84af8fa7c8e9720932f5926e9a31d5144b5a2a508753e92b2b84b5abe0eab97e09dbbae428b294b57264d3c20f47c5a9e4d52bbbb84689720965cb46ee4997a6eb06af8f8bbd5c4a5a286929bbd3c27d4f68d1c2147968902b928ebd1075eaae88b25aeb7))))
(br 134 (br 139 (k 8 16 0x96aa39f2be9fe2c35ddc871929b1931d192b6d3c67854cc5aa33e7235c972fcbd272a4b3e22222932cc50a22a721c88b5d92cd262a299a88b745b4dd988bd3245165ea6c45ae2f63a66b440cdcfb0f735157fa48bf9af494f6de159a4cc545504b9949bccbc41e933da7860aee6ecbd35b385fcbd35496be25e5b97e54ab45faec5bb26ae4d4566cacbb1abcd15412cf3d9588eb079f13e4ba6d775448ed3c5fa9f3da1897dfc4baecc90ee5eb5e7ee1) (k 8 16 0x2cd2b64a3260b34504bf20f4f57d6e4fd075359e21c4ac4b43abc09d0e9f8c75712b3250ecf17627549ae895d150a3244f68b2b54885608b38c64faed7196adc30692586ca2eaa93057a349452a55e5a4a4ab35b167528caa2b065ad797b8426260afc9f0c167a9e5e0a970cbd355ba0ed5192608709a2cba7243adc5bab3772bca79797e638cd325ae63caf5dc50dc233592cf31e9383c742c42cd0e27a56cf27c57a9c96a8a384912c6ee3750e33cdd57adc2a4d52c4bd314cd29d0e57afc5295a689622a57a60992628634ad9ad79798f11)) (br 140 (k 7 12 0xcd5153116a36a8a4be7e0cf9493b459589fa5f3925e51ccf4f966b59a85aacd2b9693527e4a22295b3c931495997e57a7e95cbd9a2fd7721cb795e5fa3eb711fa3a7c9a87b5a922c09aa295592cd5b5365a6099b2f5eb844f84b5c2d72be5e64820eb59aa7214aa6966c0cbd4747e5ae13256ed1) (br 146 (k 5 8 0x3049b9ae2f60e28e9ed946ed24bd8bb8417ae18ba6ed5) (br 112 (br 142 (k 8 15 0x2ce6e9f1bc57aee2ee5f12c59a56872564fabe5e4bebe4bc2ce5f4925e96b445155d97a972ba78599832fa3adccba6a16f33acd5b3068ebf26a95aee2f94f98982524a6b45354c4a6a8b2b3065e25cc1a3b5c59847cd68e6898f49c1cafa6e978bf3346751d2f4de5628e98a6f355253e4dc774b4af28e9bd249bcad66cf2ba2bab5274c1334989ba770ee4a99a6ea16ca1625da44c10bf989668399eb525e9ea749ca8a97b745f99ecda48cf2fc9ea734f5bc9cdac3fadf5f2ca5755f5be92b094f5856f9ecbee625eb7176d71669f2fd7a4c4508b1335ba68d245928f393066797eb90bfa7af6a3ca65b17) (k 7 15 0x48952ada6345544c107b5489f4ecd44792e4bd7e4bd5e45d2b67cb425e378fe8762d775b92e4d449cac9f27abac5d9e8f89f1dcb32f57ed5060a6256c5d1f5f8ad4ac5693750a6317143496795e68b344bd175ba3e098a1d9b59cbd5e13a66922b31dd9edd0d14c460cf54d5e8a94b66ad7)) (k 8 16 0x488da608c55485992e67a865fc5d492f573452565166a5f8aaa92b7cbca2d7ca4adebca7b5750e2e22f4519ec115b394b5359b9494ad358fcc42fd6633cb99a84db3c67a7ca3afd7a4d4bd4ae6f1d18e8b9390cf8bcb6620b54bd8396a8b1731d2b9485bc5d2b2f4c760845d673931cbd17a63b052d1394ad2d67a6a63c7622dd1664748ea73354ac4daf44c53659c5d9e33d2e2f4b34bd7e256cf25e3e01dd252b67859b3ca521c978bc45bacd16e8f84f663172dd3e8eb245e8479624fb5c9747c27c6f97abcc723a3057a6eade222149d2a592d1)))))))
(br 156
(br 153 (br 128 (k 4 10 0xc186cc5fe9b9af1109abfe0b254ad19) (k 8 20 0x14ab28c18fb45351fe979374f54d374c5a48b3524c53766a5246acd4c5548c125e9d1654d4613056e5289d58b74295fe70b34c568867b74c96393735e57111353459a31dbb07097b754535623294945b86ba3e3365f354f48fc75257089dcbd1f4adab1918e30ea98b72fccda3d255f4d49ad5c27470aa5814c6929ac1cc7929454ee5e33d5731d3b2772f8c9119489dd4e3a95c1419a354cd3259e87145475a767a9c4ed9ea7d5c4650530460b467618248accb0d4d871a28753e3ab719a68abe5e638c94a4d112f5bcdd88a526091164821af711688d12cd7b18f4eb72765786eade23971ba609a27706ec44c1344af8ea4aa7a52971a25b53d56cdd978d54153592d5dfe19257a6b254a4445fea2a9f2f8382b56e4fc44ff0c97fb35af0d)) (br 128 (k 5 13 0xff21a6b95a679c25ba53051c266c649aa8e68c447fa8e304c79fc2c31e7e5bcac3fd3188a4b37) (br 130 (k 7 15 0x11d19eb9276ac99f11027cb37f90e27536adac486a22adaa6629484298a26c5d254a5115c842922b927d298eb54434ad5492222e5390e2b48514d9e41e9e57ab66bac66219e439266ac5c4b94e679aab32a572cd059952b914f3d16e5ca7b498b93f33c5a99e7727e9f27ea94ac152ad3562e5bace4a45d2b2e535889175263ae1) (br 134 (k 7 16 0x8bca4ac92298c4467922ada7e222a92c4b5245fea785c5631756455d633b42c8bc4662d526229455e2e9fa869da5eff22e45ca34f54b50d2bab8cf3fe7ea7cc5aac1067b5676c535c3fd0745d31588b8ac58228450dfe9795eb188852952bdc4488b04304adabac4b56789f90e4ed9f1753d2f11755d6760a22ff13b6092288afdaacd06bc5d315b90715758cbe22d1) (k 8 19 0xba90e5257e2b59a97c5ca4cd4518850816099eb509f2056a9d1024fa962e1635aa7e6a2743e94660ad56695897c5e3a17e52a8ca4b04295466a982b34d52b66c648bca455d6319f478ba96a1a7e15eb39d8853553e95c94a91318ba569a85fa84ad2249795a5d99ea9245aa4bd5b23256a7a59a6eff15d8ba5731588d52449d5c84bd3d6ac5d2b60a3a055d4798a6ed52b882baa0f171c33517e579af2b669176298f111ae6695e2d65e5b859ad5358ea5211d4f9075794b55e5eb12de22d126a4dd2b11d6899e9acbc2c52f5753b4d566ff8882dd6a60ac487334b7cbc305629e8cf3fd9a97c462e19b174bd4b8f8d131c6898f1183a4add)))))
(br 159
(br 150 (k 8 19 0xd550cff12b6a941b4a92c14a415a2cd731742d2b435aaa190750cd594c140bd8ba170727c9dcbd4382b4460a5268b740b9988892e6929eb562ea19615a54152529276252aaa44bb2b62e4f99e2b5557fa56d50bb8bace564bbab83da945d292ff2c335147596bcbc97d0e1a15a5cb563ee116960a922e4a92d627ec62b6bed256d5968ed5828bdaaea905b505632cd530d04fc15533128eab9ae4be1a51d8d4f62e8fd2454966b970c94aca6a6785d93ea389f28dae8bcbc5a8d72ee1a59a56126d75eb0428cb14f89ebfd2f2bc9eb5d175e92b66c95c2628306aaff1065db35314ac4952fa389db8afe51ec65ea1a16abf14b5aac4a34f858c5d2f3fd7695b85aa0d745e5ee168c640a3bfd9e6bc145498935e0a5cb864a6087099f25306323061701) (k 7 16 0x534d54bcd70d733cbf7089ab859a6a8a735d694a65e0c7649ba192a395ecf66cc451d539895f5116a2bea298b84b4abaa8ca60b250ff41425ca731e0a6ad5caf92c052b1434f8e19792f31d43828e14159e27ccf19f2f6ac6420ae14c470ca5fe24aff3da8e8cc1c04fa5daacf2a72524b3b82a0f1f))
(br 162
(br 153 (br 140 (k 5 10 0x5dc6aadc2ff775a62260ceccf1c3610c71c2cf889aa92d1c384d54a50551d6e51d9f07) (br 128 (k 4 10 0x4d63a96911948c14752d8690d92bfd4f31d37) (k 8 18 0xa484ecbd2968860b467a1075eb465a18296b463a2951d20e979074beba20f53bd931b8af4978b383d264a07b4293abd1aec96282ee922bd7a9a9a2e1668b725f0751cc392ebbafe97a8e8f89790eb715ab383d4ca9d9d3727627e5e678b72f5fe2ecb3839779bd242de3e7fa0ea3cd5ab113741666eb44b95b9494d45bb460e3469a6a94d1dcc7355921d5655448fb454356c5c97a6499a68d2468cf54788888b7683d4c3fe22a9d26623fc98a7b11969471fe9798e96b44d594a562834d4a5434be3b0505a62296b8488abc5854370c756e495311254b5c2609ba68adc7719a4770e970c982a7a8e89f324c12cd1d97dddfe2a4bba9ae14c4c13157e4757711d182a72de22a0cbc32623676798e474519a297c44385fec131497b248e992cd6b9315269e19a8292f7096e67c442a6e13765ea6c960f0d))) (br 128 (k 4 9 0x286a95a61a9aa92ff53c92a2337) (k 8 20 0x97c5c6b9497f8b4a6267a7ad52925eb046099f258b860d5d4d0d6b78fc642aeffa38ff9d969314cd9789899e5997ed52845fab4b9142949724c4b370af49797ec112f54a3294a765cb1454919564a970b362e385694a497d8441dab191525c97ec51c23ea325c98acd9a98f112325684bccd6b8ee4795e45cd74faf44f4c15e95256ade22d10bd24e2267859f0aadceccf50d2b13e5fa4a614cfaba56616771753c678d0d254160989c28d727b67b4cbdc2444c16291141c2f6232f29ea1a5ee168c345e5aa22e9eb5622143b4ab70d5b45c50db4cc4594f498912a911186d6442d128ea1b4922259952b970a52534a6cbd1150c2dd4352e5e58d575ecbdaf62f0768c14709a212f5b92f51b85073061a3864add)))
(br 150
(br 128
(k 7 16 0x222ab9469285fd1d82a588cd5d1da194799b5c4d676cf0d7305715ea0a94a3a8cace54d4116e6b931abaceccaf33b4a61a9aa92465292ae374c1a3d4caba530d4d5491834b85bfc94a622b47fb04a6ade3a17ae134498b751d336220c1a9bfe4b37286535295263a19e7fc75834f)
(br 130
(br 112 (k 7 17 0x495310ee59c342dc38c5d2b92895c950b1aa97c5d124c55b2168bb5e1a2dd4368d249889d869a243485b46924bd2b0b1275612b50d6a9a297c5c2966268c450b16e56c7d136924a869311118b9ff9335d5b2c89f1dc56a44d51aacd3451359092afc53a92cf8ba9e1a48ba6aa4a87717f864e2ea4c963e15ab328ea521aa7b3e5e2772f53eb6a922e47da247d17548d12cd6a2a53ab9) (k 8 16 0x1664f9c52b2b50d10a435224dab68920e6ba9e57a3ecd04296a48b562e23a9596ad5598d55e98eb904fa1a374ac632ec18e2ea4a565dae5aaa9054e4a418e2ff54af2152ff448ff5c8ff2e6b2122892e5ae41c245121a52f54bfd594ec4ee2e59a56b96a824d5a4accf62a62a92c48b9665489d5eae59b1120e5ca224753b435ab2928e8fa2e0c735e9e2f8fe8faaf1783857c1e1611751976d71fc8f2be5e51d0b1296ba3aa6cbc88a5f1747c9794755e2f074988ba3e8ecbd431ae97c453e222d745d1f25e4c6168bc1d7a1af114a50d53d0713b3f9310b95650a30b5e9e4fc5c172a0aff1751e9e545299dcbc5ca6297c7c5a9224be522cab25cc756ed1))
(br 110 (br 134 (k 7 19 0x19a4eb85112764bccf7099a554a94a5fe98929b8a0c305fe3fa9e47a5e539112c55e63a0e91143b38296e12c4a97f95eac8a99dadc8797815258b84d15b90f2fa794e6798e2552f8ba7c55d6f97a62a599a3855e444cda18b7444cd99a0ebb060ac4953362f2b) (k 8 17 0x5a62ed51ab4950c354c51a531a4972c10c12cc9fa498e1aa5696eb096aa6ac4c14be2f29097ade2e85b445a5292e52f3362ee11174acc7489a23fd823459a4bca716266a5f172bc66a2f3519e8b95f2b14222f2f56d0a2bd22bd25e57b4433caf45d0e51b1d724ac97c5cd131c2062e9598eb89a359348913355125e5395e2c4e14bccd8b93e2c4e14bccd9aa566898e69b493b2bc8ba6b2f19e8bb84214c15e860ac62eff44851a5ee119e97a673b13d8bbfc709fe61306531115e0b3592e4894be2e4f85750748a2e58d64c122e492a68bae57a14b9bb3d5751e563058f25)) (br 112 (br 134 (k 8 17 0x4ed0b4cc9da56a1d3c65d5e6795b5a4b30b354a52b4ab2a7ab57115e9dab2a7d54b490e60aed6e14aac99eaf26d4f067a1caf53ed22bd3badccc4ed6f6fb393b5654f2b2a7ab4acaeeae282a94652925260692acd6c7b0b75297e5e95a3dda48c9292a54a5a54942a4ac16bcbcb79ae46559ab8bfad29eb5ca4912335754f6d35799933a7898cee964ce86614c11c6ce55c60a634b859490b7526dea5ace2db69ab8b7c9a9426ca3495ae33ace28d6ec115743ace5eff0915a692494d55a68288a7a182c2a62ff16e53dbc5f2929eafc15ab141b3eae5053d95925342a92ab1956676564244bb6aaaf495b69e0d75674349615414eca9a9f932aa5dd5e5f17) (br 142 (k 6 12 0x2f4b33456e53cbc3053597b5c4bccf5ba8f1f09aad6d558919ba90e32698aead55f99a4ec8ce4ccf97c5c47ccf6ac2c15ebd3465e6ba6f11) (br 167 (k 0 0 0x0) (br 146 (k 7 13 0x45d2b1315e9318b85fe1656a919a959a4a9a2e958a52f7128922e5993328c6d1d57ab916e16f2f14d7f96f47182a6b5d7a1aebd4f8bd0a33054a428b35a99b852aa4fb3c97e4e2e29ad728e4f99f1795c651f) (k 8 15 0xbd22e599692c22ee155b5e8bd17a8f64c7b56d0b2f2765653b97d342b6a6a772f55d335e9a295d0c2ceaba8ebd3465e6b92f8ba8c55d2f8b8a526c932dca325e51a3d7a59b042aaa39763dacd173465e14b172ccbd60b348f8ff4ecb5a9b4758c9f2ed3559841976ff27c4fafc60c7d7a2ae9daa6a3da5af157a393ecf28f3164e2e149c8ace66c5d1f95b544f62e28cc155566688bf1125ccbe6a089ada9a989828509144a9a9896660d54978c254cd57a34442af51a0ff224b99aa2e68cbca34f48b9179aaf53a4a5691a2b922455c9eb5cd14d65e2fe8e1528317cb94d5fe2dd6f25eaf27e6e2b32f5bd578baf54a25e4793e3066ebd2fccf26e98a7b172daaa8a18c9733522e9bcadaa4ad1712b45d5a50aa5312c298da495a2e690af5ea6a679478ba57193459b11))))) (k 8 18 0x2170720f1733c33cbda0b04548c12a57a498ff4bcaf58854ab52b4659f1129f311fe9d855e9254a9f17149306e2ff9889114a2c62e51a5e5fda55b0cf8ba0e19e43aa7179b97f3121a2626d13e4bd7a9121aa10bd92a6ec112260e25124c4910f49aa96869a4529672f305524f53154d0dacbfc958ad494d23fd2f29ccf45d2b54b3454d075e90764d631466697f314ee2e5b4ad2ed5556d634ee6a276cf2fe56b988a523fc2ae5cac4a32fccda39533367a979639dc5c5b4a17f8bb5c99b3522f2b11750dfeb193e95ab29d9173fe630d8c827e6f531fe83a6e5ccd52b8eb54162d72bccd9798e8386ba62b78b8af0bb6b95f2f09da66d79792fa3a6e838d78baf425d172150d2b4bd6b98e5791798a7c09f52cbd179dab257a6235d315e97213eb156ade2241d2f17a5c98256ade3ad1)))))
(br 102
(br 127 (k 7 17 0x1525cd25352f4324d72e217349648e15d95a2b49751ebab392a6a17b82b2270c95355254d4f4a15e9a3111925e9524ac045d95a5499261d0e6b85d9ae56ac46b99e56aa44895a5db846bb04a9a762ae87a48ee4bc59d4e0e6bb2456eae4b9af0192c348895e9797aa08a5688a0a7b1120369344c9869114366b1d0dd53459d74bd346224466a17b053745eb853592a3b1f) (k 8 17 0x3460e8f53cbf3853704f2bcbf439ae0b693c7f5654f8395e87222d7a98872bcbd06a93d0f5319859aeeac942872bd1f35c962caac9c2872fd4f47cd731cbc043c36232f6ba8e8fcec1c25ca63254bc6ac660a1252e69247e62524af2f5358cc160e25e56c163a6e85991670a44c920c54a77350ab90ea192e8e9bcacbdb22bd889534d43048f067774ed92569118ecbd4f86b3c4951d2b45ec44dda393b21c4388ecf59d4797a6e05ec660a6ea1a51e22cf1c28889b5dd4f8695992cbe0e7b))
(br 96
(k 7 16 0x172b34f49eaf52b092cbd3747d073fd7a95b845e99ebd8bd88a5663c741192cd6e67c749b53e5e83925475fe06f1fca32cd6e2dc9b5399f2f06f978779db5c1fca797aa667c1c524892a4c9929754bd4b94bfdc30d16e63a0e435fe2dcff31c4b94e63c363add1113756e44452c35fed1028d7b1d1af112e4d55b9290d52f57586c948897a68c75ff01)
(br 90
(k 7 14 0x2a325525c24bd0768864d4cb9384d19886ac7e561fec9356522f4d131e3b0505ecbc92b5d1f0f65b97b077098a16e6bcbd4341da26ac648c8ff355926282c53b94bfda30d0ff68a3e839c2dd1fe1aebd5ccaf4ee3a0d792a52ff86a3301)
(br 84
(br 168 (k 6 13 0x70cbc7095f07354c914970c95314a4293250bb70973352d32b6a8e13257a6285258a9ebfc9db24a4b860b1106bbfccf19f0792a570d0e192a570120319) (br 186 (k 6 14 0x143354414bd7098a6ec952b40468905629aa86a4a13192a7a4ea1a82b8483a627fb550112b82b46bb11262689ba92888c15c31f1ab19) (br 192 (k 6 12 0xe1314dd3546a90770a63254ad011aa414d52fe62ac8585c26bcbd2b9aa4a27a86a0a41e4ae14047f9c25ca62d5346bb110c94c60a6a9ba92888c15c31f1a26aa0319) (br 198 (k 7 15 0x2d228692b84bd19e7fb74d10b797a0ed594c352b404525413461a5e98a0e197a530d4edaa14970cbd2b1a262b5d3b9a8d535e4a1074c64a9ea6a4d57a82b8452972838569732f7fb5501346bb11222989a26e91170c7d19) (br 204 (k 7 17 0x355432d29893182c952b4042dace95a86c149d68b0a629aab2882b84c53566a17aff4c4d54064a24a5ea6a82b842b4b94c5fe83b55012528693a98a7a56b46bb112229295e5ca62689ba25e88c14bd70c7cae9af19) (br 210 (k 7 12 0x649fe6bcbcd520a989c32524b074ad0113a4be1a436ca4c50135e4a35d3b9a886a6a92a0ae11fe5653b97b55012624be0a4ea6a56b46bb1120a354b992a62415a26e888c15c31f0c54ed2f3260a6aa0319) (k 8 17 0x5a6aa649fe6bcbd431056495b4153170c943fd7a3695eae9054c64b074ac92c04434ad2760a4160241498d95594a5c25e905628ad4349d6a88697abeb2a2bedb2f58d2b35d3b9a89a97aff4bc7fa6e5b65eacb550192833c86a56ad929255e9259a93d4952b82b8413dbbab2e14ee5e988b8a8e529672f4c5fe25eff4c60ed54046154a709295052b82a624bd319ea6a4e95ad1aec4457622324d52e64a41662415a24c5ba4bd1170c7c3260a6aa03191553fcd797a86414dd3864a4c52983a56808e12f4c521ad525e959ae9dcd46aa03250ada63254f535415c241c56972ff4c5aa809494c53d4d49d2b5a35d88882a7b11173254c4d13744460a5eb863e414d540633b1)))))))
(br 78 (br 180 (k 6 12 0x11d4050d464d11c2629a2972869792541d2f319074bea64d6774b2228ea3286aec302b6a832f4ed318890135d31928e12e5054be3a4763e1ae9ea1a82a3ae1316335d) (k 8 20 0x256d53145cb74d11354adaa5c98a709a29725e5852541c68a332f3188cadd074bea64be774b0ff2e51d4ae2283a3286aec2f4d509eb8491bc8e1a49925c8b9ca8b9b6a772f4ae222f482ac2a8b24b9404d74c64a131325aa68c463e1926a97f01385052228097e8298ab98e832507bbcbd4733c67a3f1d35d318cd742ccbd31e2298a5692a024bd354ae3a8c9a253e1a25e95c45494951f20270a0ac4c7433d07709ae98c66bb81202928ff5261a8c8e1314d14b8ff29e7fa0e9798c6bd4c9aa1b3ba591141d0d465760ff5b4b94ee5e95c4498a0262c9486a0a709055cc7468c7c41dc28098a68c66bb75)) (k 6 15 0x4bd5750d076896270a629492931caf4c4e192c145ea0a41592629aab38bd2e4d7324e10bb7f97270b56929598f1123a6bc0423f1d41d3182a0319125474d14a5fe63a0f0d)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, false), (135, false), (126, false), (108, false), (132, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, false), (135, false), (126, false), (108, false), (132, false), (138, false), (105, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2.main
