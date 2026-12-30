import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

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
    ClosedState 114 238 (0x20020000000000000000000000000000, 0x492507c9200000000000000000000000000) := by
  exact (br 102
(br 147
(br 128
(br 106
(br 107 (k 7 14 0x9355d3b086a86aea7aa2a16ca56d239dc5c57e469d92f4ed434e4a14654114a60a473d25ea1c7464d162f492762ca8513da49a4b2a8aa14ee2f3f25e8ba1642d1656d232d91748cbf8d83194e47c8c22469464b129cdf172ad76bd) (br 127 (br 94 (k 6 12 0x16a8b1165b14e4e92abb24c3691e49b0c2d4c3478c63794249acc859820cd3b42d66a314e30546619dc538da59946bf0a322d6687) (k 8 20 0x4ed7b9cd554356c5556d2aab3a48b32c94136ae25248524ca145859d253b4ac649c95759470acb494ed434e62f3d13b9ea822769eacc6d256332315b62e772527642d7445e931d42ca49429da8a28d394ee2e92a46516165dcfc2af69348f2ac85f9865dcbc671eca32d37f6255750c51976589837557692186599465d8f349566a227e934ee4a524a18e95f4bd592b69fab33b9cc3445e7aa8a8292a1a0b3b0c76922ccc14650d4fe772b)) (br 95 (k 8 16 0x1755b51b5754509a8da5f1d0c14c4b36765e4be8e2cca132646286162d2b3b1b2f48eca48eae48e770d10d4665e292b294264c36469d939514a14ee173f12585a36a4a76abcaca2aba86a7a6ac231463f16c57d3f8d9dcc2b12c1afaa3a473927eadcbe924f44b9464bca32d851cf50d474d349b989ea5e8d9474957ca4aef5d47545091cf50a86aef65508204c951cee591469192f7728452992a3a4648cf685ab92325ca39dc5c86a161b4912d51625e8ba168b1b86d2195719c9e2245f1b4b34c4b61225cd544d4fe364fd312cd46bd) (k 8 17 0xb111e55946598b3b9a1446d3fa48fe27349479dc428ef57284918ab28d1e9fcec5cd9330d8352e5e9da46a297f1129196b2f8e831cbd4748e364754523aa2a2c22e46528da4aa1418d5f46d4758d43a4849463b9a365dcbeae7711d52b2e2551ea104328d66cfade3ba5f3b8b89328ab292aa12e691a36a08692373d8babaa2d2485cee7e11224ad25a8b4a6723475513492f4fd5f56547474ef4915f1472fa4a4ca888fa4a84a3ce4af8f649ab2a38afd25519195f85d5c9faa29ccee1a294bb0858ba328ea3ca4a833f95848d1745a3c608b58ea1a8bcbcb4af6479bc1856a36cfcab96a5ecde2d67f1b0de9fa76438874ecf649a16a30979bcc321d17449170df1d60aed7aa7))))
(br 141
(k 8 16 0xa48f6609612157530512349732317e579729311e4b94e5f8969425e95ac731256982af15abf8eb0c6890d0a3306925caf4d18ecbc31eaba84b789ed79dc9347a5e5f8d8983494c4a49246094b1d5052523aaaaa2ae8a198a8292a24a49a49eaaaaeaa2a0a4aa92e57b170a290b4928aa13362590ebd8b8f60858bafc8bd7d2617f17618bd35c53aae5aa8a6bc5e5e2928f16b2f16b3f0a12151e214be2f67ec714986a7aa0c5c4758ebdaaebf08f15d8e5397e8bb5e46c908f55d765988f24d8619b3d8d246a83174745153d9887b598a29ec4b9fcbc4bb0c2f67a96a3b235f86f30d1d24c42aae5ac8d5ee1)
(br 96 (br 94 (k 7 17 0x1434963aff1763daaf5f0a3869614963b470a3b4a1aa1a66908216930d54486c85194952d7fcbc25a8ca8dff3b1169f9fe37a86278a1aeaa75ec6d244ceabc8cab9470b033a9cb30552a61a2ea8dfe770c3a196922c92a8d212432f1775753c5c544ab152acc95194b5fe5a49da8d3312aa1c863a294a385abc8b9168592642d5e45d76d7) (k 8 16 0x2a5497fc35230a9555494e5ff175651915e5152d595555d457a92969d46894986cbd251496261a8b9a2a57fc7491a2e2beb229c86abc689768b90d57cbd7515a5794e52a1b614963ac329e5d85c64b1747492c850d1b44b94ea910a49a5aaba2cbb7f886a32ff21a61c755e21454abe166bac4254a586a321459dc349da872b14eaa92aa1c863a28c671fd3b2569da14a155e165ccd2cec509265fd5c50927430bfab90a9dc962e2ae1d65e2ae8626d245995624a77518a323cbf2accf3b1663f9768528a90a326ea3aa17f91722c8ba8daec9)) (br 86 (k 8 15 0x1269f90aa73fd2d31c70abd33162649c23fcbf4995b4847f95290da53f9d8e1578e196c943fd26324a51fe4794a9fa4e4a50a5a384a54955f7521a4b4af59aba5498e9fa424353f344a931d21a1d84648ff10b258ba4690a17570a32ccc32ec49aae9da5abf868519664957ec930cb1909a2324c38b92d25b3f484a953886b850b4fd2157cbc3fcc38ba1a24a9da1a96bfcc742d6242d23a093f344a2a4a9dc5dc339) (br 81 (br 156 (k 5 7 0x2c485d9458c5c516168bd04959a225a9dcfcd185957277255162ee1) (k 8 16 0xdd4752123b2d2168e90d485fe8b92d5f9ae5d25a384c92ab3a2430d4b52a3843db24ab5a91d42d0d45d4aa29c408152af63a8ba160d30d45d1d465c245cd764a142b2a0ac51d2f4a57f84fca55ea76ff648bd4ad59574a3a5f0d475c215e63935552961611db18c99f93b3b16270d9429cc72b85cd94e136a3abd8bc948591d3fd0b5e917474ffb995e96864a7e59bfc4b56556e7eb39a30b1a3190bd2ce1b1d2e685c5e5f75054a1ab15048ea944948d5994abd7f827eb4cedfe6bcbd9251c5a55e53cbd1d0b32f55d92c65c22fc8716652abc5ea42a3a9ccbaaa2f4c752c961761029769374b37fc34933465e9089dbfd6f1fcbf4be2e14aaf25d1729cc785d5c539569d95e13f53c5cc764849a7ea7276af708aea928ea1a97117b492aa51498bcfc8eb75ff43)) (br 156 (k 5 7 0x1651631738445d2fb289dc5d2fa0a4622f2548dc28f) (br 161 (k 6 12 0xaf4fd2130c90a7e49a76c915b45a7eff35c60d4f1715b4fdfea090d97a424ec8518f4fcff5eae6abdd45957ab9aae9dedc7090a6d8ba3b25) (k 8 20 0x22c589fe57acc2cc7b4c57a3fd4a176ff5898f2cd4b4ed5b708af2ed861428b1dcbf35d930d28a8ea926bb445a94a4aadabaaaa549a296c6443676a2896ad30d91cfc4fcab30dfe64859ced2353cb2d6e3a6ea8b2117a588c32f57e16e77171174349da5e8bd656219d474ed2f1730b5e85fc5cd731d922c4c92f46499d2f8e8acc353f45d2b708a90bb2bd622c50243926166b15591aff1474c57a9dd647fab2a5276c31598ba8eabaca9db242d29fa56a8af4934ee2f412428ca7e8bcbc96aae5eaba312acced474be1a214932f49fac73b8bb842cc6d5757a52ab64baca2f6771d4792d24c8b25a9716242d7a648b12adc28511730d7a6490a96b1cf725))))))))
(br 110
(br 134 (br 100 (k 7 16 0x8da3ca2b04589570731c29d8352e5ea3a3a85a2e478609634912fa4b858f7f98e7718e8b86196749565ff730e12c4838eec1a498e98d942746145cc7a2907528aa4aa844fd4e23d465245bbc945aca729090e8b88f11e5090ea3565397f93f4858f3b) (k 7 20 0x8ec1d1b13b16212d66ff177172565da3aaf928479463dd247915e992a45d8bb57de457da4589762ed5f5945c19c7f48bfe5e25e5898755292a2a44bcad2a4c760e246af544b1c1e36e104197749475454b4a923b89175a4a76a290a57977790ffa4a5a57da442a0e3fd5f5170b0428d1b5398258d1e5798f310ff475a260ce4304ab2c63a91a1623b2f4948eac685c1dc321)) (k 8 18 0x15f232aa648ad57cbc97a7e83a3f0b058a9d824295a12e8f4fd2f9dc5c1e5176d9323fc545fe58ce50b1864091a4c96285c5c9ca7685a3e8395edb609231234928b514d44e55125e60d252b55949528a2abc5b2851f61966ff29296c6c1dd1e3fa5e7fc5c5688725cc383a2edb42da21491dd4e9dc5d0b47c524a76d94995892a869cd262eff0a76d94963c1d921a295abd1f0a4cd5a21dca14ed1f6dc1c9c896d254e4eef2a0ad317708c12b436cc3326930731c14e9531d8655abd3b42e431d))
(br 106
(br 134 (br 112 (k 8 18 0xc32ec9d8c79769d96c9128c7f2768e933af2779f479234eede1168f18355296be28c9da452550e7e13fa3a469a94b49264a917abaa5ab49435918f55d2da394b194c65ea71574ed2d2f54e5a589565194a8ab21c4a9024c9d491a4431aab1d10e55a46bba49495652d92afc25d622d29196d3328c875e95a14e5e94369216c148ca52b57e12a54a56752b2ad5985b21451af576ff1524c96261855d253b2f63a12ec34895b07) (br 100 (k 8 15 0x2c4a145cadd5c4fd6260cec409622d248dc418cd73fce361112811129eb047f91683976b13b8388ca5d4b528d129110422ca31469dacd12c11654f54654a0451ac4d20de9fa9c8723c7f2fd2613d1144d609128f11741cff3f9233f116a52c543492e26085894231142a930692644c15c67a1a130d84c69129ea8445ac6b21268dac49fa76a155d739cc6456e92aca8e9eaca9aa1627aabb42b6a7258a9cbf5089fcbd474d5231fc8723c97a469aafd2731) (k 8 15 0x157b1ae3171675f4bc49c74ada7e58cec7f9626b91429c973feae25ee62c6770b0a54e62eaf86b97f17a39b697a4625e8b216a327ea7a5c51a36d741d633118d149b4aea894f479177513893b30896a9c1c4ea6ba5d1b1febb28d624b52398899624b114699cec2962e7fa4757146934b424a6651af58222f474ec339664b5393a92d95bfc6baaa59c8c83aaa59931978b17fd6552087a3abe9da5e59ce45253d6871a14743586a2ba9739cc747fa2e8ecad4319))) (k 8 18 0xad983254be92b48a12b5259cc5c92c6c12a5896a4494349598ab29d7b0711a4e90e4992e50a3e2edfe4c4294ee50d245da3a4513c19d66618775d8bb5f9648e98e2e368ff24c972fca10871ec4b3bae655545429479694317458932851f3fc5f987174a859d1c59a3ebb176599646d25a4292650b1eb9a2c338ea8fa567e2be8ea5e14244da4226d25f333231ec5d92455b0692a723b7112f4754f67051aed4f3f0ea8eafd7a12d47e3b4730d3b15fa3c5c2f49521d46539665dbfe564760f19))
(br 134
(br 100
(br 73 (k 7 14 0x568992b57e37a2c458f64f1168d90b9f89dc2d1d5fa8c22c7936cb3979494ee7e67070afd464c85fa8c7b27860cbcce771823d90b51895569fc518ce871234752f3394648d7e8f27ebda36278c1518c12b5162b48ea169d9bda3263355dd7f1714e55a7e2b5162d91d36d463fa46d7) (br 94 (k 7 17 0xf68b53b1e3ba2e6b9664d97e8f11e8baec98a164c53f2cd4e4391e4c62e2cdfe63a8c45d0b516627093b42e4325097a768742d465984fcce8f559212324fe425527e3f4c54e4fc8f6b92342d8e48d194c5770703d9572f4ec8ca4298c8d0b538a31262e14e0fd73a2d244e90244c85197f931465aec10afd253f2fe461315397f2397a3270a2f1b) (br 80 (k 7 15 0x12132a60a3b492728ca93a12ea60ed4608949f8e4385699ea43a5060a0e63ce5213872a5d63a9d0b498e71264c127f0746e92149609332f2b642b08adadb233850b98d94599762eca1cfc9946d4e4fc632ecee0da54a9c834790e25e8dd25578b91b6383b13f2ed1d609328da9cb2db57e1839547490d952b4508b9795a1773f8385fd15658d86122c3f9176560a942a66241c99a489d2c67335) (br 157 (k 7 14 0x539ae4d91e5f9dc60aee83d2cabb1a4fe4363069d0a4683ccc5990e4ce0e6b8619fcee430ee41c77218ad41ec69993c539ae5291e0fe7770d971568f838872948f45cd7ad897a72839b453a0e6b97f8b9f84525429f162caff36a2e479af3f17ea51fa8c3493f9c93f8ca42c711e8b9fe6b9466185ad8571464e1838551e54a11e638cf07598bf31d19486ee41e465b) (br 178 (k 6 14 0x12118220ec15d525b491ba28c1585259098e17e999626bcbd5f36d470fe4fd4619e0eff4d4ee28c9926b0748d1b2dd2531) (br 185 (k 6 18 0x90bfd1742c5188f30c952ccbb608296ced19669fcbc8ed1d35147173fd2330cbba625b5f8439772f57c5d9871d4d5238384c9828dc5d236b98f49) (k 8 20 0x388ba90cbc56d469fce45994a9fc944fe2e2c375919c31b1594d6ea4be72496430709d2c4ca4764a19445a294ac10b17fa6a22e479af5b52e5e4bcff386160cea197d5c5fe2ef331715391e7fd6dc32f14397d6428dfe1824797f2f30dc3472b65296657e0e14aa292a9d132892c53d60c749797f352ae146a725f573feb656d47a1c5e9214a98a750724b753048ea8e9a83aa4a5acbd4723cd731c61966ff4d4ab9ff17ad935a58ff36d3599d27724fc8b31c3f98e5da7f071fe9aa2e8f1fe6d9772c62e4f63ac1d5943149b090260a42ff25ee118697c5c909831d20f0bce9dc60a0e8d98e31e423048f35c2a93a20e6bd258290a62cb8ff5291e9fa8c51a0ebb31cef8f)))))))
(br 112 (br 141 (k 5 8 0xa330cabaec474bba492a4764abf2465263a518bb28d1d97abc2bcb391a6aaf94707) (br 131 (k 7 19 0x121448fa32a9d9156c9552428d3b558fe4b96f2a55e61a0c1954e3e9a2598bcb0a4a4c9823d15e609b659986558fe4b17a618bd304c3419645392aa493b4199c142a3479b623d566194e29cfe3373b4ba443fd06bb90e6dabe2c4a75dd226189da0c9185d8cbc9322f565b48bd908db63e322aa6715f4325ebbabebe9b76fa4c74448565feb9aaf550f465578a92aabe95f599d8834c542ad) (br 146 (k 7 19 0x2eeabb1aa2ababad249aacaa8e6430952a8e24ab8bb474608f693790ade7d75a8dc422459bcb124d59354d842fcaf2a65f212b65994b5905d906ffa49522a6c23432f90ab25662e29242554ad54ab2513123d98225c6d2cd3f19c9f9c4a51eca8acac1a484895b2f4ee4298952514671ecadac99469555546f254499b89512671220d52294b356eb22ee627926225e57d6d31ac9473fe932d) (k 8 17 0x13b42d2b13b47b2651a9cada92ff292bf07f2b4bb7f88f1fd4e48d0b579655fd5c96947a4a324ed2d42c96a92ff2fec37f147a4a628c955316c37525648976a3a768e9234ec5f147174fd4f12295bfc6daca95a767fabc8ea42bf60845952a714e712d290a555b4311622cb35d8a94ecbb569422ed3236d4609937956c12ec264de518ce22d4e4aab45d95a83578a714e319866db0453946851ec993b86560d571762958256946a73f837a9c2a55ead2650e30c1dd768eaac548af2ed6631859aaeab1ed4b45a9d1e264912ed1d2b5318b8990875194e9120c4fd1e2bca129d3251aec539665d90f471429684cabd3b90ab5fe17aa70ad286b28ca54aa85b4cca3a384c86c55e1d7661cc18ed257f2f)))) (br 140 (k 7 13 0xe23d98a4c946ff20e6082e8e2429472f1225dc1c4a94ac17faf483939276a3b8b6c9797b1715d5d59d8d857cbdb60a3589474ccbcaa8c35d95531563077fa2f5928641d2f4e44cb069258b1e15e9dabf071a32f29249a7657b0586162c128d3b4be2e3446bb04af6d8b0b043068ab4c1cb4cbd7b1d) (k 8 17 0x3fc4b53b7f9858ba172525b7531461a7630ee71d0a985851afa48c2d175e82ed3f929832d2845d93f57d4f8ba6a97b0caf29e9aa5e57b6c2bd3f96c2d63310992c49dc760e5e91d60a36057c1e6a6b863c1cb34fd6215ab1528af41db70b0af589ae4d5076dcbc162af8598ec345c2ccb14bcc39aab2cebfc15e97b6e771d9c89aa0edb2730b139859b65f1b68398b444e555495fe139aaa4a56525526ca62952ff588d15545a8ad508af55eaab15f56585891a76a48a1b2ac4d16d892a562eca997bfd3b1766bae2a1971244d760c8c30561496d2548d7c48c1bec2d7a2c4d12aabead22c36928555a4850d1495c4b042aca12c69236e965e45bd434936c50d668a1b7499ec1c2f542559a2589496dd0c9da92589b67fce63b21))))
(br 142 (k 8 18 0x1a24cce4c12569c9b64bc943054e518a1b0453a4664cbcaec9492dc5675e8af50e560ab60abca36d9a24ba3e167491872b5fc645256628d7a958c117a248b3a296b234bd5e3457751d2f1b0a8a9d2d97aea5692fa1a3611eb2a7649c94ad4e51b5983da8c992ec852b411e5da8c7f92a8697a9d82525194e6d22fd4f182b4ce42df494b6b71b18f479355fc952f171660866f17d5f2bf1f5595f5181bedf4917d3b47d2e28c3f16656946873f891a3e9dacc970b313c8b97956a30cec34796f0ef3522c9aaf4b4922adac65193b52d5b28e5e4bcbe2153b3fb6c48e925257abca7a56c854e2e6a5cd4a1e3c418bd4596f12d672303c9a383c799b9aafa2ce46c317abea6a25a473b0ee45aac90c2d5f07) (br 146 (k 8 16 0x26759193abd053b5349faaaa089fab6932938f12642d5c9fcecbd4885193260a9ca4932bf648ada869355c9fced5a215492f5771725e378fe43a3e8b88fa646d3157e2ae8fd552e2f2349524ca569cd555f0b13f554a4a8a9cd65357f986157aace54b5153d536161063399349192bd1552d55aaf97c1c9d8969a65e4ec9fcb47b304458f65b24dfe0d3494e5578395e4bd3d4ed455e9592877117b4d29b3f0ad982a6af5fe9fd1eba27eac957a0bfc5d97aab95f2f13f64a733b9086197b3b2bc50547a49419da5a2c57aff9584ed2d51932a721c41a5c9da5e9cc1c95a5eaf6d8182c94ac9119c934790ea32ec448f625a5e9268f59893214bd6084596ac9ad94a294c6b3eb35da9c28c7f4884aa8cb32f48b64976bf0772ccb5488ce5da5e2f19) (br 150 (k 6 13 0x4ecd129a294c5a3ce4adafe9ca8e5d9062ccce294b5388db3d83d94abd36cd142cbc8b945314af599b609251a9caf5eb051b) (br 154 (k 5 12 0x6c4ac95e8fab54daa8ccd5579316fe16aaf2f6e2344c55e6724fd3d64c1c9ca7717) (br 152 (k 5 9 0x14d4f56529b0b47ca1a5f170db2f4a0d1497a0f552426da574d53917c8917536b719) (br 140 (br 166 (k 7 14 0x1072928397eaba8cbb46c41abc56e724ec359864ba444baa848bfec64bca747c5eafc8d92e8e2bcff29cbd36d06574c351d1b958c1264a35de14aaa7a3fcc34bd2351d3da4883b45214aeae36d2120eb32aa90a8abd9d91b8f99c1628f2fcaf97932244830aac983a36b5) (k 8 20 0x2928fc4b3ab5614c5c69332f55d0746cc148432b4955e5e2d2afacf49918b4d256755e2f3922ea3966958af9ed4730d419c9474e6c24ed23a1a3683d144bcff5053ba4a8a515b6689394be2f751495d4af97aae12f3fd474955e7255caf2f5828da0e12352d41abb056150d1b41e8b5d2468fabea3a76a08c350672b09234ee860f75930d5f1b6bca7f3b838c111f60a553920cd12e69cd6c8ba7627e993065e9ce8e7b55)) (k 7 13 0x55cbda6d54d12733d11e30f2615b4dbf8c142eaf1f12f2caab97a8fd36aa1555f6734dc2af2214af47d8a4bd7d4e432471979134d2aa64c8e92554c50c9b2c2ca4c8e7b07155a4a724e58a689399e95a15abf53d3f2ae9d97b3da1a5f17)))))))))))
(br 141
(br 139
(br 128
(br 112
(k 7 13 0x8f2d4a7a7e47aec37ac651ace43926b30774451ec30f64ba7e5196552443444bdc6861a3caba7e2792e7b16a52b5428a9cc454a5e92b8d28cb21cc7b14a9314256a1d0a48d9f17651cfc499765193cdebf17758c7359839acd864b936116b3528bf1455997e7b5493925ca956949284855894927282a8a8ea84478f64ba1442a4d6acf)
(br 84 (k 7 15 0x2941a4a32369243c14504ee53e0ab10ee6095ac3146c9063d959e4391a6498630d2a5d54a54539828d728e8b110ad304c919d3659833966c9446ee5298623d625192e930c32348724e0a30c9321eeaaf90564a840b2732c59e6394e33d3645926284b6aee52a639d17f5b4bcf6414a5889461d4a549582bd) (br 70 (k 7 12 0x29e4b9af8b4746d2e451511648f2bc8b92249ea9ac93693d2b745605634c69209e33b3cc325e3b512bac090590a8a354f228a9090a6ed258934ab22f4b15cdb45c8cf4fe9209e478ce1a48524d2ecf53e3b430649cc5f9faae279762d4910be5fd5c4f4fc3da2d4f5f) (br 77 (br 175 (k 4 8 0x4597c4990a5e93c48a8a6f17a45cfcc717a8f) (br 182 (k 5 9 0x4c53d4bd45484285aa24d633920a9cd645287b2b562246cf21cd76a9e4589424997ab9) (br 168 (k 5 10 0x14922493354a4ab2bd1052b856a4a3ac92e4475925ca74829636ace4d1) (br 151 (k 0 0 0x0) (k 8 20 0x459025198ea116a770c12b4b9678ee4b91e5198f112d619a465caf4508ee5eb0c3391e9318e4bb5e61c505175710a525393ba5c5eb1d9e13b31485234e69e354b1324bd24e7f430572f58b475922f5121b58b475722df119ca93cf1595e539ba96353d375e489127392ba3a2f4c95e53928a9fd24b90c767a9f1da1f049f8b95e94f58ee648d37888555634b98ecf53d3fa1ecc929251e5754748ea7f43ac8a12f51d6486d62d1d5c98f5cd9f5fd3fa4e94b9a225cd11648bd448a1b3d6f4fd4f9c853916cf31c875ce5c474c31dca323c97609112f5ae5d498d24a7c768789))))) (k 8 19 0x30e0b490d237c4434912a4a3a8123a8716661a4c31c812b8da8e905a496ac92626091221b49349252d592acaf444992d515563d86222c729d92564c95eb5e0be39ddc3ba22c335c64889324da5b5594354d5169213cb198639a5e3a7118e458c31cd2e0f6784997a411729c9b44f6ca5ec769e12664904bd1b4cfd267e17a8eb1cd718622c4f498a155d494bb3c324bd208daa4cfc3a30c3b85ce85498897acf0ee5ecfc33cd730cbb88d3c56324c4a42aab0cbd6bc1cd2e538d7459260e77729288b0cd731b3c4e4bd368d7db911158a12f6ea8ed3c2f482158da67e933f1c93f0935397256b3c8e1866a8856497b756dcb297b1d1865ea7f492ad0ca48ad29d923252631cbf618876a8a718e8f24cbb30e875f)))))
(br 130 (br 104 (k 6 10 0x2ec1ed4628d264c9766194a9712ba78a947a7e4fd861bd3f52b1c4d97616349564b92654626d7ad7) (br 112 (k 7 19 0xdea330cbb03386e458e6b3314b52c4f62ccb56a90a24c649529b25d5acf048692958fa92a1ab3284b10e64bab456ad59e25d865d9468f0a32456661a1c134655b6a2b289fa8ca52a512264a36296d56851d261a0de9ad2437a4c850df2d92afc23d4626cc322d9e122b6d256707) (k 8 20 0x1429695a42b3c48a1c2d59e93264d50d250d353148d509392b5521738f4e4a9272629536b29254a73231529ccd56216656ae44daa4b1498934c86295aa1264c72c6aa95aa9618a92e4a4a857b211238691a0b2adb2256c3471285523cab2c4853b3e72c284cc34a1bc92324233d6f57ec6c589b2a55fa796556e8aaca86922ccb124ca195250d35a4b3c992f572235774bc25cbe6ba5eb1093959226b8973395acf0ad678be9790e5f976c3629494e426d9e97abeb92649ce05771436798630d8f4f6ec44b79434d69223b49ac88ea4b49a88a12868e92ba7a8b499c93928b492b4b937622c9))) (br 134 (k 8 16 0x2d4d5165aca92c4d0c3a976569af3514e9799e569ae9b1ae49aa4c4af22b55216598a8b4335c8ed44a931692c125a33c4d952d560ce42b5455ec47b1d522b4c52fd3235cad60949152a19d4ada5e6bcd49aa144acad67a5e6bb156226cc52a42a4ea569aecf5285f28a63b3c4da6a8f4bcbf619351329b26a52aa57a26b490954da6b3919ea96ac445e9429ca2215bbdc44516235728497af44d9ba58a4c98a23a5549112f72e2c4c730c889265091e9b41cbfaf85fcc363a3d071bd4f4fc398735386f375264db3cbfa1851682c0af4a4d644957aa4943312625e702a2c44a4a23399ab242cc6b28d1e4b5434f51d1bb31a78bb9f85295251d24959776d33e3d90eb19872527e955f8bd2cc47a8e0e53d2b15a1a59295d5c2b4c94aeae49256505928e95b4515288992476926d67b84445861ba2fa7e977097ad1) (br 142 (k 7 14 0xd1305214bc26b395ca42cf09550867d250a49ae6c9166618be14296afea787ec32cca34783725c4b8ad27b0f5b12d519764c95ac129292cc57e11eb521cad28447a8c51af447ace0e127732736533e9aa4224c8f5994223d6b492932d67b842fd0733e924284b99f494e4ad9697ad5) (br 146 (k 5 8 0xc7a7e972e224d2d56a7264b3c8715a9c93d64976bf) (k 8 20 0x8f30ca7afeb794a37a5c51976d72f45b55a25da2525579e97a2734f17656a72b7cf42cc4a94254b24c12b497a967a294a1a498acf25e4bc247a34a94f56692ad9658d1be7abf1595b59156e7aa4d76222ca5ed14ada8b1198863526ad325392f4989474e4c9678bb4e52f119a848947392a5215265ae11575ca92989511d5656355b139b2b1aa8875c2ae4ad0c92a53a30939b2cc68a2455713770aa2a1ce45f966c92a4abb1a5192f33e8b499e9394c4a92e65ad52929c9925da0e272a7b0cb326aa1abea70aaa7b1cb8a5e4a9221b4995268626539485815dd319a8b114a5889a9962b3ca1a7a4c52f9ab2426481242aba922553564acca56788f5db8622dd))))))
(br 103
(br 134
(br 131
(k 5 9 0x1ae5699323384595c3474e4708bd64c1426cc5909393158264921325c31d)
(br 151 (br 87 (k 5 8 0x12b47501136a7133bba1c8095a95d5c9f8a6d196a2da563048526516d7) (br 51 (k 6 11 0xa4856c948511264bbac26edb455d4511d925acd41b8a14c56a3689990c64c5095285666198a21c475f95ae1) (br 45 (k 7 20 0x35c6ba8f6f28e1529aa32a70ad31a1c5f15cbfab88cd1d73c384db5c35cc92654e5fc64e1b7e8c2a56f4d7465f8be0c12b48f31e8d4e238ae1303554e8bb782b4c6a714ecb85c2f15c5fab926270ec9aa32152d5324c1214ad4d9864f10e6bedc1b8a54ccb5b78f61ae8f1016b9521997a9b30f6e77147b7a9eaf8b555e3270cac5bc4f1dd5ba3aae2b9354642330d4eb3) (k 8 18 0x2cd4714e288ae5a8a759d5cbbaae6bdbc2bedcb7aae599dc5154e2b9ae4289a97e4db5c53b2501203475e83c96a5fb5cee0c61d88ea71dd273f316bb8e617736a8a90aae4b4d95f263194d49b5384dd5ca72b831aa5353149b6b87b214d51b41ed55216ae4cc850e8b0a4cfe8e4593f26d35538ae26dae1cc9b09d4f116d715eae130214e6b34ac49438bf2b88f21c8b6b87c0d72025098d4e2b97e4d87757d1864d5d6629d0170dbb958459dc70a1499a42bd2867e35c3e2b14e18264a8e80af4939f90135cee324acada6bc645897a64a6cc518a5fb85163711e438ae538ee07d660eea3a02bd9f9452d55f4cc7b68d7366c0fd4e6b90eb998d234590c5990e18256cfc851dcb35398629c77498588dd33485164f)))) (br 159 (k 7 15 0x77202971592a4e18095a136a731d9229c162a94651e5f936bd232acabc856bc8c405593854591d1d392b2aab12a49ae524a0aa6022a5624adc22ee6195f2b554d78c8bd136a124cad649732bd4951e730526270a7335) (br 167 (k 8 15 0x324d74aecb111334c52b88ddc4c52b88dac4c53988d6426299b1e22446ef5f182a49922931199a7a187114b673472025dd8f17726daf211b496a63570dd5273a4ab1d4557e234104bcce22d530e2b9aeab92635d4721cad4b8c955d16404a9265552b44db258e15256b2567232ee5268e5dd8763d4731e86af8c722cb34d91111695b058b1d12322eae0b322eee91a1d5e238a0a3a88a7a98ddd8748cce51533a38c30d66322d2ee1) (br 175 (k 6 12 0x2671159549247571115968aaba664f33ec3ade5aa66ab98cab9199caaa99a477b24699e3c8eb5f2b1595173e2d557c58851dd361eec659452c4491d24c2a475743a2c4ce22293119c96364a32c7) (k 8 18 0x12e5f9365391612e4de3da7319490c6bdddf36265354b52bb585fcd521c1c4464c1496935b685469299acaa098e62a2888a5ca71d8875176e4c5355071f2312d4ae029c98a8c8b6decc717563d64add142a3a1a49393463baf6d7b6aee3268b334f454a728ca8aaccb45452db6975accae2225a99aeeacc45aa152a4db52d16dc6c642a4ccab68ca662244d14515635462296ce42b6b2c468ac99a867304a0c048895a5d551809935908f2b28729cc618d2e4655927b16c7b5c54932609922ff4155cc38cd1646135a489b4c983111494f4a1d6c9930623390672d4c726e8644549595559ab249e937018e89adec566569ac44bd92f8f5252d26a95aeeac85bb1d5ca0b1242aca48d5988a5b450bf2ccf252ccdc347))))))
(br 112 (k 8 20 0x3251d2d52528e64c644944f5b541a3a0e9b864c66ae3132f53c25b895be03570c6af76f0dd5721c6722d1e4cd6b295ab4716b3d9ab3728a92a7a98a6a23e3b07a494757caf41d3755c2d533a394faba6e83d26bab308f508ca98899ab46b9a8890f6dd2b60a113499288f80aa428f45a08b39784ea3c7b3549bace0a0ab9867747ce6458f6b32bc978ccfc96a221374ff5283aa5990b24a953596349fa655a50453d0759ab6c625c3b8ad1ed669fcdd079c85f9666729e97a1c59cdd07648b341d2f16a59cde3b210bf18d165792628b1f23296a428288b97d5ca0cfcee15e33d3d9f57c4655f97d5c88a32cf9114bd5fabc7d0e2a4c310eb308cab2a4acc992d4ce54a4c19c854393c6cc9619f061386ebba9e318b32c50e8ba38358b62a52615a8717c7759abe6f2b) (br 128 (br 142 (k 6 13 0x28f5f54425a9ed1c524b93253646cdef6524b9489515aaf453ea216b47a1cac5dea2a188d9bc8451e86a8abe1ee6ec7) (br 136 (k 6 10 0x16d5955d58d313474529a4c52daeaf455d635153115337a4acc9ea6228aacd1d5f9ca5a262a99bb1ca19054b55220a529ab474b6332b) (k 8 17 0x95d3d254e456ad737145bba72153215252b69d254e6ca565494671f3f2729b937a2a9f5f121ac9376b890a2c54936c7a78aeaaa9290ab110a56c14b2af49ed6482a7b4f9fc8c53e429b89b4658e59863e2caf0bd9f92ad74dc31e86afd3e474d17a5498e6b97b62cd79fa9e286afcad4917a8d2868caf6466ba4ad1b9b2728cac495a86a2a6f7782d1c4e67e4b6564b57ba494f91854cad5b4124609b2fdaeafa6ea7a7e5c95735e33235e92a46656d518298a8a28eabdb531515660ee732bca2aee4d9ae57aa67e29254aa2b8cf42d5719ec649fd34a0a9f052db2d5e815b055481c4ad54c14d2415722a469554b95e949a6a72acdb453e0a64ab2a6d44a492a2d691db60a96c6642564b926ea3d44a294182aa55f28ebb95ec0c66572f))) (br 110 (k 7 14 0x14520e4d52ba292ba7963395042cd356496295c752d20b252925ad2fa795ec78c54d63ec08c94d6eeb19991a5895e495d26da525392e4c95dd4f4be3b2126a97cc44da3e14ac5a484cb144e69f439584b51d63d1ca3ab75f4cca3a635747d2f9a9351376290a9aaae8f8b397ae469287493264311) (br 130 (br 140 (k 7 14 0x4ad552826ad1cc4a3ec928e1ab4795a7264d141ed41a39924468a839ab8114297a3e888bd28ea15cd114bcf6839ab772f231a5aaf32b508615c96217a4d222aad44b148859a42b920e6aaa4eb6d0479495389e4bd1e5691a725265e838458ce57af67e51c4493a58af5799a92f41e42d7) (k 8 16 0x13f4ad3550c63a6aa91495e539a1aa29a95a2254962ada091469af6d23a3dd0ca0a73351365998ec511ac0a6ab5c1cad5c84295ab91a589163a193662d253958892ce49cd8c6297292a72a1cac9cd5450a3c23c698f89b47d2616c975796d4dc8f50ab5532117292a865491d4949b2f69fa5633d0d352b24bd42a9a48a4d45434d4a99cb244d6c23e89a936b9b687554815156d371db4eac91ea990a6b6d5855a4dd3950d3518e9b1474e6a2b293aa9152a1ae6920811f4914b93a4dae42e539908da712cc958e2c8aa495b1c6b8d75cec6ac863dd54b494d454ab58b11)) (k 6 9 0x14a58d394668a59a3b4913d54a332b2329c8b32f5724c5025255f514b2aa28c9b44bccd5235c972b56335))))))
(br 151
(br 107
(k 7 15 0x2b25cc043d9824357a438bd91887152bd5291d51421d530d80c4488942808af6890d1ec5398c774fd2b1763795ed1588918f6d14445b6930115eb9167a38bb1353389e4597e7b15e7e52c657b0527e28c9b29319869350a75e91651c660a37b249aa1a548be21a9faf4952a5355384d53d5497a86aa28ca3a80cc54d202a54388ca6abd26a8cc34ded5)
(br 83
(k 6 9 0x88a0ac9232548aebd232d50e66f08b1dc3dcaeae870ce2a6569f8b6c3111375868e91113686a6b1d5e859912bd29a6eac42f6daa54760aaf)
(br 143 (k 6 11 0xbd0abc653143986e14b52110ec2a9a5cc140b55069a9ac85c26ea5a256e18c8258ce2b9272b186bb2b60aaf) (br 87 (br 112 (br 55 (k 6 10 0x23a9ca14c128c9912117b33166a3b3a1c12ece5706d1332128ece670779097a305662b5392654737) (k 7 20 0x132772ce9b88e730b3ab85641a3c2ce6aac911294bb22f065141da63211dc3719c4f14cbb28c519354855a47aced6144dd11eb361a1c018a59bb015dd2b2579759d5fb596bd98a0a5a7715759a1c96d9d86270ad19c8f4393610a68c05393ba7e330b35646ea622788f59dac9c977b3166c30cc8b438fc3baae4cc80a56cdd5d0e21e6e4b04f09923abf6743a6f2326a40b062aeb31988b258b322e4657)) (k 6 9 0x232871bc22d2b2a66e22ca94386ea1c8ea9a9fc14eeb110d80849cfe0a414bb9195121d358eaf4a29211bb572d54553e0a59d572aea293d3f4de46545353163ac3)) (br 97 (k 6 11 0x126770b31dd2baba1c2849d23d6643947d999c3384e478ac1cd0e3728e3d8674390c1dc675990e5b) (br 217 (k 5 9 0xe73f1dc5999c15ce67b1059fa4c4b53c9594557498c35334870e87) (br 167 (k 5 9 0xf649e1c10e54c8d4db399c2a27b959664450d41443af4d5459275714d56ccf47) (k 7 20 0x4665656b84c94144b059917114148d116c93999c8294a25d1c709dc19c57708576497c57c8691c8b399472f86e2f4ee93059856673986e3b8be6f29a988b8a5656a0290b850d48c86a56c912b80a1ad5246a2c14adf6eae023b24d5abacc599dd2b0797097a6aa2c3e2d6b322c3dd34b5abf31218abe5c4ad05abd7c1f5d83852b3d927572d84058b3b9ccbb15aafaaf2b22c6e2cc86f1cce87))))))))
(br 73 (k 6 11 0x25c5392f23095c1716cf85ec14d552c969a98b91987471114b5c292a4251e0a4149c92f1157c7d37) (br 97 (k 8 17 0x1235dc6f4743460a6ea3a44443c151d80abc415a292a6280d7c8ea5a9291d2a6028ca6a3138f136a8899a19534f88d1c649572bc8caf54956c62642a0a72afd960a6ecfc2a642688a4a73211829c9a262c363a3469aa388eaaed12a5254866a48426ca94d53f50c35920bd91c854708f508a18d19be0d5e5ec75c26a8284c94e67e57b84d58c8a1cb5374fd3529a4d98aa2a8654a6a9fc85392869fac69cc64599374fd3568952e10a1639522dacaab84db1c8742b260b0713557d2d4955ea384c95aaf20e8f25c5455f515a753da2648bb4ad414fe32c782863993056e86e96660c845b2eed3d5d4560c26b6b829bac7889ab1f0a3acc6d25d3170a0a05755e47a71bd8f14f5f1c3479fa02bf) (br 145 (k 8 15 0x17a4f4c4e1a78d117ae147acc3848f35566970dd47a9c10568952b12f4c663d920c71110d63eaec9bda0e1524f55c82d9c589aa9730eab905264a94ba3c6aaee9e0b18287b5385dd65828fc8f33af45eb545eaec979fb5ca791a4c94a16227a726896652c14dd1392663a56b860eaf29eaf95e9b95f53d3f2bcb6a7e5788895ea9a7a3ab10af58a660a26f010a980823eee379633f2be330506fa791e57c457a4dd0728eaf90d3760e8f101416a2af90137686415431791118d5f50c852f951234af4f10d6b90d404f6a789b20aa2ddc2a51e538ce86b5c7e2b9193750d2fcfd92c71ae35d7a53c43b5d926a9c210ac9282bd0dea7a6a868a735d7ad514737b867ebf) (k 7 15 0x58b1c63a1a6f2653547431e9ebd0ab97c6ec4488a0286a0b4f63b244c8a52254d2cd7a12b82b1d922c4a6b24dd9a90537426d8f018ea3cd529c28246a94b382a9a5c8bd236028e88ec150d649aabf135649058cc1c5357741e0a6ec7c0cd6621a4297b4f1199aa7292c7e0ee1)))))))
(br 153
(br 144
(br 128 (k 6 12 0x23a48d7a14eabb6d5f2f14d434acc965e29a42ab3553253991a3ad74dc4fd3982a3ac7044af4592ae4a608bb11264c94a312e9bb0492ded1a5457b2acfe56853aa3052a65e993254e4ad30552ff) (br 110 (k 7 12 0x2eeabacf1114e1768eaaccf57cbd3f09ea5b8188a4b371b667a6e4bc7c6d83d8d2a0c4525679239fa3e33e3a86b1c82a6a1630591860c8d922bdc2384af97854eaea4a3e57c14589c3232a70d2ee58a471125a57cbd9f07) (br 112 (br 131 (k 7 15 0xaf07b3f86091711524bd538b34b8b291a7f21c5692297559655653517b551164ee05972925ecfd4655468ce4b2aa64cab55eff06322ca37f95e43ddc559461929cd24bd5383faacb30c988a935143843932ad0752595a46672199bc41aad5f2f0c58897a2b254ce4689d4438de4cab55f2307753906439662445896a8345885167113f83ad54ad2aa83157c312f56e055ecf) (k 8 17 0x12e5789b1130453d232beae1deee61d2d29a59abd0e30443a2ca32ec5990e6dabd4e26486a324d182568dc29d5a8e98c64a328ea0b5567cbc9da4633e0a8ca86554c90c14eca32f5930d2b4bb15aaf97cfc3264a9c862a4b8188cdc33e22222af6da7619f0597a331f13b2bcad2b264a1457a664a689575dc649dca7978af4ed499c935031977a926441a8c94955e449535c09773d1924a9774924aa4932c526aa6b46224dc5364a88a7228258ab56626ebb5558357055b37574ba6e43dfc43cbe3e2b4c90cf828ea4292a5972a62c4461ea6ab95788aeeb8a77250c92b4cbd554e5c55355d773b95b43cbe1aff)) (br 130 (k 8 16 0xbdaa977072b5394fcbf051ac4bb53e0e20d392b55e8e97f2f23a9ccec4ad529a83897735132b6a6a8d1499c922959a2a913f5195ec558bfc83a7e5f883a7f6d4765e4952f47e76142459325697e284ad51aa5fec914f23c9ca5cbb1769cabc4595f535de0e9d8430ad4e5163b9762a2a993a873f85ddb53957c1e5e2ed2b142689935119295a72a91465d95ec51392be0e3b8ad4e52ebbcd5fe25c9abfd4e1dc22e5e5791e5da3e8729d7eab056a5664c45254e5fe9fa3edb0fe324b2a6aa99fe8fa5e8f928b114354cb44b50e4b98ea125f1f15250abd5a2e2aad4423d8f632c72d16c4c53a2a95523ec6969fc28485525659c88fb1aaa8b2aaaf839353152d19295818ab4c9a89254e92b9698c4d6f292a1b811522b50da8a869aa3e22cf) (k 8 18 0x1235dd2f4ec20e579af355583dcd53d53532ff17721d2e2fa466083dcd4c57fa6e97a3edb2f46d867cbd4f4fc7d31d07649119c8624bd2865ec906bb25552b65f6504e982ff6497b3b313412aa6095a83c8cc4989928ea23d814ac44a0a23975483fea6a92234148cdb476f648c91af4db4ec33d71b292d41e4b115051da88525624cbfd234744455348cff5051d31911477029fb3ca7941475fe9798edb628445926dcbd41476870d0b564a46325b719)))))
(br 140 (k 6 12 0x2c4a11625098219eb13053b285ab2f25edb067ac46797ed5a38d735676a9867a969dc365e6d8c736da311055a3aaf979b6a392e354c167a3ee11aeab8e19f98f01) (br 143 (k 3 4 0x688d570c14dd) (br 131 (k 6 14 0x1630d1232edaa315619a9ba244bd0d52c5ae48857b3d5a15b895f6c6a90cf2ad53a91513ca6a62de61a246cf63c44919055c61b4912f4ec58c8e0a529115e9ba59551262b12f61ad1) (br 136 (br 92 (k 6 11 0x29aff0ff3d90ac0b3d2f0a3cd52b6797e33dfed50d76da566397a58c04679b62aecf63b74bb18ed1) (br 84 (k 8 18 0x354ab1ae15b4767c34305fe679aedb2ae98a96b0cac3559eadcd4d113767b1c2c462a62cfa38cf5bd4f6b92555d612c4a1a56b0cd5fe54e6e35d6f4ee5f69051cd786b3ce12acff48c6bb6eca589473fd376a8db34492a0258ac3694ee5fd916126cc72c6a231e864dccf26dc22b471254c53466bc92c24e92f5ed51386024a98a4de4a688ff1fe91a946095e68b84cf35753b919315e59922a5305fe434ab2f5355f8a7a8ead2459e19e7f8a3438e24eec70d54cdb4d5ae33cdb4158e2cedb51c63d4e6f8919e978ff33daa6393182905385a359) (k 8 17 0xdb414d533cb120a589a2c528e979714adff430456d8ff2bccf869a2e117e6b98f3518e59d054bea2bd9473fc6d9a32fa1867c34db4acbd345c24bcb13466a3444bd416d97a639a34321a599a263a6c95a9e5c61b5129e23e8f7b1fea398e68cd6f231c5892a5e9c4609fc2559e5998e9b234d11826897ae116268cd79218e9b1827f3448d1377b26268b8535dc9e4b892a4bd471d50135e1a63a6a26ab4c3505384f38914f4dd2f35db64a8cbbfd472fca9cdccf051cdd6351dfe67cad663857a638c76882fe565eb8492234629aedb31c95344d359))) (k 7 16 0x1311b6a38a919ec597a861836126a978d5a0da46a9e429c835698221d474bdaaa91fea1d4450dfe1fc872fe5e5788367d25c22ae6b97ed558543989a30d1472ecbf829ba2e30d4c4918ff2fd23a38bb5165f4928f5970c947f9432c44147b54af49b36cab90ea394e5fb865e0a9aaea950d4d29b517f8a95f98f0510dc4b864a6090536c4bd4731e0b25534e11fe63ab4c191c045454380a0a6a9c31d))))))
(br 156
(br 144
(br 128
(k 7 14 0x1ff252160af6798640aa50b50d5a97857a332f65cad50d1e2045d1629311958bfc54a32a1a169db6d470509f90e4995661a9ead28e161fe9bc94dd58a87590c74be326790baaaca27e51c2c8f4660b4d)
(br 134
(k 7 11 0x4ecab4ad670ac9af579594f9d98ecf14b2be168caaea495728d4b9dbfc417062bd4f55e16ac8b7abea62228293264c2e970717e42c88a836d1a2c546488a0a8ee1d5e1ae57c2ca965c6197ec528319a58c55dcbc648abd05597f85aac4a0aaa992aac9858adc658d17d8ce5d7b25ec526d4314249aae9dc2e0b3f)
(br 110
(k 7 14 0x14b4bc2a48bb7c8c4ea6a2e33d4d67e47d165258147d771701955661abe0eb992645d432d4c5a4a771d24661a5e0a94fd5e59ab54923d2f41d9e18b3f2ee2e13aa93158f052863183455e51a55c233d4d31ca09876d4f58a4dcb345d2f31e0a18f172970716dab9c233ec69dc7d5b4be6b11)
(br 112
(br 93 (k 6 10 0x416af2f4fd3723288a5ca725e9fafc063aba5d377fa2261a5f1f1254dca76050a1dc69a4831986972fe3e4d569315053262317) (br 87 (br 159 (k 5 8 0x26a92a7b191537f9861573597c1c4653a62962304a347d57153079ec2c4955a62a1705) (br 177 (k 6 11 0x4967695bfc98982b4ab68ecdc23d2e1ff652c4c34650babace9bc7c44553474c39b9b3444c38fa8707) (br 183 (k 6 13 0x67d5d8725eaba9c9753c2ceae9892f1f2b256e5e33cab30d0b5eea6ab8acafa88c2d8354cffa5a9e2b72342d53a186f2acc34be3f0719e5652383a5eada8337) (k 8 20 0x4c65ea759c2ff0b33cff45aa6b3c1cadad33709a3a98a9e8a0a329aa4a828d12d90751e649eda5b1e48996646da874b28d3b5720e9bad224aa698b997253d5a6aec12a6599b69594d4f6d2c08a2a6ad09d4c511eb14f5164e93141d2b13767ab64be9a50e0f81135496f22693a58937ca98b992f258a7a62da697cf20e4798247cff41ce6518bf4bc60bfca9aceadc1e97b726e42d2f4d4ff59e0e23e919fe97c2d1926a9ec450524707abeac25e5b38882a7a7139895bfd2f4dcb3c1e964dd2f52eb64bca5c1d165fe7c41d6ab4a32aa8ff4467a92a0a10e49a6e67a0eb359d4325ea1a0e8b23e97b6c98cae978704446f85d2e0e41d235066e5f9fe505112173d4d63f7b)))) (br 81 (k 7 12 0x50d4f2ae4967685a9695bfc92a7a495497f882a329ebfd1f3f1ff371494c676d7a8652dfe24d3b36d0b9fa6ea71ff2f25e21664d8e2e52dfebf27e648774fc2162ea7a7e85a96ffab92fa49053262307) (k 8 16 0x11f3fd6729c5390b54d670729e9b9fed197e42e3e4d8ff29d3741e96b78568bfc3c5d2352c3fd665599eb3a9f1f458ff29d3741d170c339c7d3a47c4d91f45907a5e1c4d63e9dde9555353d20e7faab4b609494653d44447e2e9ba776b1658ba9ea1a0e9e9198fa3c8ca9a82a0e85a9ea0a869bd54d123e9dd2ec6971326095a9ba5e16a328df1747897a47494ed672cabca7b575f83ba3c9baaca4a7649a9dfe33d0b4de3e1ff575cca6d251f8389ea6b171330542d374bc82a3d1f41c6791e53bfc8ca3e85afcce1fd374bc8f166ff47d07232bf3987faf2b5244c52c4628fa2a57e7f9a2990ab30cbf3b858c967642a3c4664a9ea16c110b4990aad1fe2167fd950ab9a93070bf30e2e55a7685c7d2f3f))))
(br 140 (k 6 10 0x4fc5d95eff0d79f8bb2dec6cfe2e15ea936dfe9913f8b95e5f91755dae282c0aaf6f635797fa8cabab62bca32cdfe22dae2a4b352caf9dcbc629634feae4fd63b98ff579635169307) (k 8 19 0xdb12f4d5b6af1ae57a5d4b26aa5bfcbb12e83a96578bac310ba688fd8d4b2be6a9eac49a93558b1cc195e41d11678bb52ef215e50ab5074448397ea30351646598b22c28af3e8a3634895096b146a1bc861a84932bd5a3fcc745d4b41d3792e24929254c965495924c5622c6f2aa973975489ba768ba5f6b13741ecaa4a4b3f10792e04bb27e4aec64ad1755525aca3b7b19e578ee9d857e1622518ad1ec8b28d264c8af45cbb61e5d8a2b251ac7572ed4b4fc20f835e4bf506aeaf27f732931115f3ba1897d6c9fd84b1ab75520eadc94aae35799a863a773f18f5715e63b5c9f98f174bc5f89d9633f63a8c27eb955531428a728c97262c714eabcfd4225ea7e04559353f5555f072ae83c961705))))))
(br 128 (k 7 14 0x15263ab44fd6f33c67b1cb19c29dd5d3795a5e4acb160c2c4dc9babca32a74b4bdb60fe51975a5976ff55c85cde566892b26ea6a8f4f63c446da5663962a0870b2ec4a86a8bfcbf35c9fb1e0b2515a294db518db9292b27e51c2d2f828ab95e5f99ea5ceca598eabcac25505aba965dcbe230d2c67f93b1466d90b2f1b7254acd1708ff51d2f5d62319) (br 130 (k 8 14 0x53caf27e57a6c67a0e4995ea926e6ba7e41d9e57c2d431353162e29caf5984754692b158e7f9524989aa17172171d48d25315b6152ad4bc48d8e57c1d9e1b70b50ca96aae4ad95bb1b16c0a7617f83ad2712568329c9799f5b8686395e31cdb50a76c5bc8c72bcbb28c628c79aa87795c8af13ab2962a950e631123a33caf2fe624ac388f2b32a48b8cf59952b15464a13f8ba46a14969214688c5ccf2bd8ae1) (br 134 (br 104 (k 5 7 0x10b4fc85c1c85b1c445626ec5c97a2ec322e9795edb) (k 8 18 0x2995a6b976acae31727e6795f0b0d5a893a628af0d7ab95e4918aa331c328fa2498e39588a331cc518c2acb19a8ca6a94a28d8aa1348c33147b24cab294296ae5797618add4c4a52cc8b12e5994a695198eb13886ad449d12e2d95e5d8924d58eb13c852abd4b2eca3097ab95e5d87126d46b140862a8cbf1fc8b52c62aec58b1d2210662d5c83a7697abd4b0b13159e52986c754c441b6abcd53b5f4c74bc85a5e8b9074fcb37fa8d6230cb34f46856135e7e67ab6b15446797f316a851ac48f604a11a158aa298b555255d4b28cc72ec2bcadcd4d5316ae3fd2f2bd4633d8eb1888a331431d0aca92a2f2b12754a62c45231922e5292a33cdb628ff21717294c50e2c28af3295a4894645ccf928cf62d05622bd4b2542a56253e7a4ea94558cf52b16221ae634fcab90b9f9515dc5c53e2e97aac134b19fab73b33daac1)) (k 8 18 0x629a225ca75dc5c9fa3e292c1262529825d97e62a8e2e2bc555625a94a5797ea313d508f23a93ad50ea6ab04c55983fd629ea5e57a8cc523e6795ec16d9a3192a4589572ed865bdb6123ab976af0dbb8a0ea9d2e5e15eb12edae55cc32ee2e27457d953d29e57ac420e8f53caf4dd62a5638b2cd4a519e57b146da568bcf495a2e6dc648bcc4d17094f3fc10258966972b906c58ff6d96d9ad5c959b74b0b98ba569aaedab1105197667ac62e27b1752d2b42c8ba17474ed666d98b2514b6d98e8b99e7f8a1a6aff26a5995ecf15752db70725ed117662a6b171863d9a23a94a544c54d59e26acf5cb1e220bab6dfe9aa56679168b9a31147ca970a4add)))))
(br 159
(br 144
(br 128
(br 86 (k 5 10 0x5c92f54b3cff2ac55cfe8ba6e4590b7f88b5390b63b24b1) (br 96 (k 7 16 0x3fd1742cbf3125cb3c4bd376d8cf8b965918a9465fe85ac458aaaa2acb5914e42ec645d0b50ef6a583f1ad315cd161fe85d953b52c3e524a14ec561ae3f1546b4c47fdcd3b1b9174bd3b42cff2792336cd72fd0b3fcce14e6dc5cff33cb32fce645cbf3fd0b518ff5db2448d2f42e9a2174db290b9e965868cf36d3745c53632a8bfeaa5353b45e4abd) (k 8 18 0x5e99241562c4c5d0b1494b60a4a90d4b4539ae67859c65517fc1545b08815cc558af35d6267c14951492e6da85d9545a68a30c4a0aa751bfcbb1fe499b67f09b51976d71363fb3cba53428d7a35d6267c145b60a6ea5ab5255453886b97a8b8c95fa8c7f3d88d26c57d0c5b60a41559aaa5b191feb397e2c4db538a78b9aea342cbc7fa2e45d3b3feca22edb4ec8cbfe9a1995a6dab950d5162489126379566dc643fcdb24d522c4a9246328f1525c9760a1175e965429268b2ecc76490545cff17240952db1364688d5c8c23492240952bd22e7fa76c9338416a258a86891657919e45d7a829231925e8b8ab33cdb24e0aa9388b59270510aff36c2152e63ac449a76c925e9daf4f608d2a57a58bfc2a4b17f98edb1192a5515aca8d5dfe5f8ff6bcbc515ff3b20a588a95e8bd55d3b64c5d4725)))
(br 130 (br 131 (k 8 15 0x578ff0b3fc525624088faacaf688af714c52cdc22bd521feb12a507551626195929e167fb1abf955a990b1fed69786191a55a84bdb8a44bf87f25e3e2c4892e50a264a95086f3fc47932c357ab4625657f8ff588ff2c65e62caf2ca58bfd17558a131cb118ad161aec4bc59bfcfe25e859fc9b39986284bd538c33fd761536b2c6a5d4c58aa71717a1d565ac8b99885c9ba9bb1c2d8ec90ab8b8ae45f1e4d4bd514c9978b9aacc92f5fe1376522e572cb8f2ae5ed4db6d7) (br 151 (k 7 17 0xa31ccbb1065dabcff33c465464c9c256952b28992b6b6526a228c8b2a4bd5f89342c75146832ecad57839a3cad67a9c519865d97e5399e578c52d667c2e575707f99cfe5d94e3b8ad5799f671774ec9b55546b895a11656a9c775d85195aa74ecfe22cbb1c461a76a7478c92b59f170c93451e26d325687b24cff16a86acaab5189aa46ab33d5e2ad76d7) (k 8 19 0xaaac664977172bcd7055ae4b13461647e6a29dc2106991658aa89772ab1722f5b42c6babc9b9af2d0a72bcdda8dce86ad2b670a629d8b9a77192a46795ee150c30e2eb19ae2edfe3fcd79dd6c3fd465d935638d757ead624eca9952ff2a69dd6f6a624a6ab71950c9b37b354e8b1384db2b46ba5649a658a5c54d4d5415dd3b4af4245ca9cec2f5fea996d9dd6f2e2a6a5ac2a69273b1c254abf1a1fe8bb12a91925cb336d2925c932c50bbc4a5654a9229d3733d92e1b28c6cc4d72aeb2db4aa9492f5926bbfcabcdea22e4b12a670d54b59069ad8c6388b2b59ec922e61aee3f25))) (br 110 (k 5 17 0x92d54c92ec71214cf2b4a4d0d2f8b9178f94657a1a5251f2be0ee1) (br 112 (k 8 19 0x3252b8cd14c52b5311ff6d59491d547f99248d7f0d22f3d0679dc28cef3b2f45dabca0f147118285192abe2442ab61a8b97118355117aa9fe86ab65a324ad9acbc28296ab456aa4b895a9910a4897a4c953550815aec74916ba4a6a4caec5c71a3fd71a89719e97651b262e5053d55c5397f632e2a9a5f5531a9eb245392e5797ebb4ae3216b53cbd3b1ff8755c9d97e9786c942b61a0a7326b70d97a6a9b8bd33c96cbe1614647a4caba14cf2aa92ac656a5d812ecad98697864b1b776255b58d6b2ee4b4914ebd8bd0c4bcc4ae6c925ebb4f51f8c853cbc9eb0429d3234912ad85d342bc4bb0cc52d5324bd82555492158d5fd1f2f571488859b661c7c978de61abd5a10a8f9fc4be925ea9d9307) (k 7 14 0x54aa2ff1ff65107559574c95a264ad67986464a326d075ea87590feabaca4bcabd65fec9062ac4c9928c933e5f410c92b56335c97183571495897a64c95ff3b25e8395aaa8a292aa125eab98f3b24d925656241d4330464e257a1dd5731e830b19242e82b58af31256a9c85d5cd79789731e8723)))))
(br 128 (k 7 15 0x2872f31c58cff2bcbf31d7b2b55235c7fad7634c68617e57aa5c32502fcaf31e0aa94785e92655aa54656af6524b4e24a92b5257095314e67cbcc7a18bd2c5830d0c743523a185799f0d9783c9a254a9aa52f4b160c2c31255d7b4d54cb17f85ebfd472d2abd365e678305fe5f98e97d361617ab3a8e51db668cbc2f5fe5797e97c95c319) (k 8 18 0x1728fa6ca395a95aa48ba8e95c2d43035d53176a95a4ae16a190b4ec51cb1ab8c5b09ab4128291d25830d1495052f82b44dd1234ecabbfc2aa95b55fe9da8cad2bc56b3d431492cf59aa8bf33e8f2f868626c2b4a622fccf314afacc3616086d1d5b4f692a0b5486cbe2e19ed58fb8433d8aa4ad22c6625b451d62a950e0a6e9310abbfcc0cbcbfa3a4651e2eada3e9ed25c32519e294ac98eb12f60e25e4be2eb1312bd51a861763fcd751ac5814c495a85aa21697a76d5608856256121a5eb554325e9db0406e5aa2eaea688b92a5e3554d4952f2fd47472fea38935fd472f5824292e4bd46a193d22cbd92a4429c978b9865595e292929665392f471ab3d7fa3ebb0ffa38d533e168fcadc319)))
(br 162
(br 144
(br 99
(k 6 12 0x4746497f47c54a32c310b50952bd17254a32cf838acd84b9524d188c1430e0e51b75250b8ab34353d4b83c34a1a4b01)
(br 93
(k 7 14 0x1112227fc947fb045190e890bf2bed69a9ff7926e9186e9128d5262e1c888b050d24d65191494049111ab94660a3450d465c2ab0a8a2dab274af58e0a0878fa8691a5e8ba2dc225ee18692a9923e978889828ca02ff26a82a326ec1da2445194052a86b0c8c94321a8bcbca3709072af2f82886a0a99564e188af4cfade2aebf97a96a7a4695a6e8f897a4b014450d21ae1465fec9)
(br 87 (k 8 17 0xb18fe8eb6cc32f456859ae4a93449915268b0cab838a92f4ab152cf16f8e95b8719f57978ad34549172d788c1483c64b591e68826516adc1c8cb0525aa84ba2c6d254d124aa1a5e9b95b22e0edcaa483a0a891339910792905aad655a2ae82a972f53d1f4de5641caaaf32f8eb84495117f885a9f11495ae48d6352e0e2568eaaaa721c88ab2a5c1cd730b6726230cbd33cdbb7e1caab0a98d5e5f0d15a5192f234ab30e0e41e1add12f8e867cbe0b01) (br 81 (br 165 (k 5 7 0x10160a9aff0977fa3ebf2ee21e5e385057fc1cd7) (br 183 (k 5 7 0x25d1f41cbf35c85a768fbfc29e2e6b97e8f9ff63) (br 189 (k 5 9 0x2ee85c1c8f29cd726e85a56ff1578ba16a1afc829bb1f) (br 195 (k 5 12 0x41c8bae69dbfcbf53d1f0c15848547d4d5ddfe3fd1f5f94e839af57) (br 201 (k 5 10 0xabc5c53d578bb6cabbfd0b4ac41d017fcdc5cd357f94e8b9ae6ecbd1f) (k 8 20 0x12e98c5d071b6548eed191696a5705464d1444ada0f0d3742fd93012028897b5d12b5ae0a8c9a288a1a6e8ff8090747cbf3fcce56d074c4dd9687fb85113451f37464c0583a5222869ba80e044469e6b91e53b5e0a6b6f374f42d77838c1495af2577722f4d41dfe1c280c5cd75fa3f632b6989ba8391f4bcbf3fcce3fc5926d6147cdd6094f6bcbfafabbc1c55d6160aee83bfc8b9fe85afd1fb1edc8ba9e53e0e535077f97e8f880c5d1147c1fc8f5851f60a9abbbfca723e859feaac1c7fb5eafab)))))) (k 8 17 0x23d1f054a3e0a88887315c26eb3c4450d97a16b39fe2f4872360e3766ea70cf83acc70a02bf0d79ba4a8f8ff8386eb850d4142655966dc23460a4dd0747dba86ab445c56c8d4170a1a82d543fd0768a3286b5d2b406ae3fd1f41c88a0e1c32541c6bc443e2aae1434dd4058238516264892e55535d2b4053a4465b57b784062e5f9aea7a863763e83a568f1b647e5c8b9069ba576b20e6bb455526e5f9ae92a3e83d2ec697)))))
(br 99 (k 6 13 0x53d43b48b251d0733cad35d530d26aa497ab9474a1c64dd06d9733788c0423b074051950c8cc4586d1) (br 93 (k 6 14 0xadd65692a6a1a5f491e61a0bd4d5aa92c5c45d831f50e32e1146b6a6256a1a2b5a3052b2c297a4a966384c3869a29a8d13483f9fe3557f1752d438cc44dd25e3fe57011aab9) (br 87 (k 7 14 0x4bc8ca224465f6725c80a22d753c82a1695a4b3747ca4a628cc1c36d1d554a4c065e25d077f9675246bc35534ae978724a9ba166ba9e83a468fdec929792a61a444b941579344bcc354980a3246656434d1465016b8e1aad5c4148ca4b2b42dfea7911415259ba3e3460f63) (br 81 (k 8 19 0x4bc5c8bc1c83a2e45d35a3949a7955b3bfc8bacea7a6e6ba0f7f22ebf47c2fed7afd4f4be2e9b9ae22280e154d375fe232a49baff53e0e8fd5c4dd4359c9da868bd5dfe45cff4ad4341d1e2231750d3735d07a7888c5d4329eabcad0b5fa5e8feac59d474dd177fa9e1baff5391e5f9ae83a3e21a80e15af2330717e8fcc55b376af9f26e4447fd5e2e838ff50d076da164165e8fe4c25e2e53a0e4ed371578c90b175252b7f9172acd759d4750c4462e7fd5d615fa9e45e5e8fe1c117abd1c8ca93072933750c85cadfe43488a1a8ec5c86c1e9e2231742d435fa3f7b256ada86a7a8e4794e5f9ae9ba0e8f94723d2f29d3735d072fd1fabdbc83a3e5f949434dd415117f91f2fd7a6a85ebfdc34b) (k 8 18 0xabbfd472232f21a92cad3747c7fc1c3fee28c9aeaaa563fe022330d414a39ae8cc4454a32a4c04d12e4b64ac51cd788a33350b967a0ea7a6c6d964dd47ce6305254647f95a419af11405163fc92cdd4f47d07a591f41c20e2292a1a6ba3295a02aad5f26415254650117ea7919404b942ac3111fe9ba9e5259e8f9a283d2f0e1ab2b47d070d736cd188a5636ce142e1a2a5595e5492e4d1829ba80d5ef6292ff12a68a146d9565926e6ba0e9b3751f1fea79259ba3e83d2ede20b174dd07107869ba82a02ff20a2e622cf2574f2fd1f29e9ba3e83d2ec697))))))
(br 165
(br 144 (br 128 (k 7 14 0x969ba4aa3a2cd5b374cfb096d42c67c14955969a35ca32ecff2e91d5347f98667c14e217adb324bf3fccf428b156cbc35c952d65e6386d9ba67cbd57478af31d5b4323a5352d4f497cacbdaa28ecdeca176c9216bd4a823aaf6d99e5fcbc8caa29bbfeaac12862bcbd5ad5930c55e9a55d7a6bb6cc92fc58982829923f91e56b3e5e595594ee6f25) (br 134 (k 7 13 0x55c1068e95aaf15ebbbb8afab8386564195a5da3aaf53860c64a931460c2daf2f2769590b056a9dc28ca1662b04619775b97bfcc70b322d6b18c2b54e519aedb978afa994f5fd2f2fa47562889325eabe1625ea323cd725eaf25cbb17a82cb5ff07) (br 110 (k 6 10 0x13b23c50d5a8ecdc30ce133cdb57cbc28e6ec71866d89722d9e33cc363c7c88a768f9466094e97c2c5dd374bd1f6d8a7324c78590522c45abd9f07) (br 112 (k 7 13 0x42d3b04656698abd0e256af42d054751153911222af2575710e7f67cbc2575757895d5d9eb39762aaab977254452f1f12f579434bcc0963326d626c459f370978f856e6e9da169718acf8894d4dcaba6f5b97862c654955582ff12f42cff538b1c7d116790b5990b2cd672168b13d85a6e88a6b5323a45aa72f116ff5789ea6253c2cff4b8244a71fe5edb3fc98c2d4707) (k 8 19 0x973052f47d0731c2e63e7f9495fc54a56a71874d56c264672ed1d4ac54b0cad578c96bcc4b315256b3e5e26e8591ecf15a959ae2bcad67cbc30cdb6389be1c854bd9f1f929774ed1f18eb316b55c859ba3e97b3d5b23f4d8885d8c35355f2f29e8588f2b65ecfa188b18c5e8d72b66a23e97ac4a9beab30b17d5661631ad6870d71fe5f533242ecd7979468f992ff16f37b3e3f91ebf8a37fa3edb26a26e6e8f91e25e9125f1d554d745820d8e59ae519444b10895555aa922d5ecf83c14bf))))) (k 8 15 0x475535ca9254a570525e414db4ee0e85b44c120ae11c3251415258241d434bda217f5951cff525c30d0b183838ac6161b72f55cbd30c62bfeb24bcbf14e5d982ff6a83fd2f36c5d58aeb07354a93466a0bb53aaeaf0db60a9aff166cf17a36e5e689ab1f70c6428d2f2e433cb397a5660d263a2b66ecbc54a92c18682ce922cee244ab6a699f2f1477fa169da5eabb063251d2b4dd2f92c0452a3a809b6ab946384bd232349530d1734d12bac851aae57b6d72dd7f8609530d0a32bcbb58e1a54ac457976bd216d115ab1b6e0e2a6869832f5f89aa5757054906aca57576da5c47a0e4aeae8b13755e567f1191fe5691678cf2fd0b1ba3f854ab36b55d4367cdc9ba774f0dd67c1d8f11))
(br 168
(br 144
(br 99
(k 6 13 0x193071b662a4a4953564831b3d7311091a9f31524aa977371532d838a9325615e454b149bd24dd8893556cc3c7c5dab73792c1426e9ac1e0ad11ae929114750b4160f0d1174ae4b01)
(br 93
(br 177 (k 6 16 0x131505354664aa6a0288c5c9a911305494f63eff35d4f0a3305fe3fd8647d014462f371677fa3e6bcac53e2e95d0ca1a6e4162f07) (br 189 (k 6 13 0x35edecfafe384ab4057f172bd4f20a6496f61a9e8bc1c9190d5260ea7bfc3fe0a709ba80cdc7f9af2b22268a0a839bb1f) (br 201 (k 6 11 0x35d1f1af1730c83a5e95bfc1a2ab136c930cbd8285fc5d2b4dd1f18a9e9a2ff708ff30e026ea1b57) (k 8 18 0x97c144bd434dd1f82af4c910597a3e86b8420b2f57a0ec325e8f97e8c95988a9e80c5c8b92541ca382a32888c130e0286bfc3b95654d574be2ea792f9b8af8f8b3b0d178392f53d7e45dae4951145d0748caba0e6bcbd2b7fdbc29cbf979ae8387fd6d23345054062e2226ee6d558fa6eb9917a1a5641cbf35c8b919374e1446b6c1a472f53ca7c7d2b4dc9ba0e95ad743b7f0c35d079786bcbd77a991f29d86918d78b92f7f86ba0f2320e4ba3e53b0c98a9e80c5c689074dd2382a3280a1affabedc618c655ad645f36c5b0691a9e8f90735d4fa1a569b9672471750d2b53c8bafc57c7d3722f0735cc5b0691ae6ffabeac35d0797aa641d862fe468b9fe26a9b97f23384c3101579056bcbc9a9a282a031726e9aa7a86bfeaf9f))))
(br 87
(br 177 (k 5 13 0x44429a88dfe56bbbfccf59d4f20a6ea3288c7d4320288cdc9696b42cd7a18cf4466f07) (br 189 (k 5 9 0x88c8d2b53c55686ab9aea7c1c83a2280cdcff15756a571f) (br 195 (k 6 11 0xb394f2f53d3710b8e95b0735c59d37979ae1871d26f552acd783e3cb5b3c83bfc20a86dc55556a563fd3725e9b95ac32fccf80855927054051133daf57) (k 8 16 0x41cc13750d20a839ba5ae2286ab486a332b0db33e0a88b5c2aac150d2528d7a2b4a382c04839828c9ba8684c9bc932aac336ccf5693795905067e3d67a1aa6306c333cab97c1d4f3fe3a0ab97a9e9ba0e67c150d6b851cbc5e98646a9c67d9c9719f5735d4f4de036f25eb593783a864786ea0a4ccbd254454319f0723cb613797a0ea1d5453a0f6b3448f398b3cbd3747d073fd464150d2da9d9073750daaafe51ab486cac82a3288946d71825694701abedc4065e2032f5395533ece8fa9e47e6e56c98a7b1d13267ab60e2766dc1511435ae4650d20e6ea2286ab48ccac33e0a88b5c494a35e84957a8f28cdb2b60b01abeac2665e9292f53e868894f4791f25c97a56a7b58a19fe97a9f1d2b4d78390d10db8aaaad26e8ccac33e0a86b5c2358256c06af9f))))
(br 81 (br 183 (k 5 7 0x92c5c9ba170747cbf29a83bfc4062e8392f6b92f47d7e5550d13d6497b0135dff57) (br 189 (k 5 13 0xe147a0357c7afe44501a7c5d0b3fc444d7405ff371af2b07fa0ebfd5d3782a331f) (br 195 (k 6 12 0x8f17cbf3fd071554edfe68cdd1f53c32505434b0aef017f82c95a88a031725eb0bfd1f5f88f8394e3fdaf57) (br 201 (k 5 16 0xa7d0d0b4ad3747c5c56346511345018b92f7f9ae3460e858809a29ec5d0ba1a569b9113763f57) (br 213 (k 6 15 0x1ae5fa9f173fd372870720e689bb1f02451947a9d114054f8ba6e97a3e22280c5d1f5f905435017f83b9fe459b69ba8683c150d405af57) (k 8 20 0xa1a5e0a70a4a8897ea7c5c92aeeff41c445017f9a2a7cdd1f05f98aad3262e7fa6e83a562d6aa993174dd1f3fc8f9fe85c1cc79166db5e0a45d3747d2f35da28c94d41d71192e14ae223fca72fcd78093b50d0b41e1a6ed5c7f907a78d75fa3e2038f41cff20f4f1bb1f2fd2e4ecbfa9f174bd3711747c1c15b2e64a168c8c9889ae80a1aff11135d01978ff45e76a1a56bf20a6ea571fabf0c1014797ea7d0d118b9fe9b93783a3e09747a9e9797f174dcd73fd0b41c9a90782c451920a97a7ad112f50e0a9ec050d3746ec7eafb7)))))) (k 6 15 0x2da4f4c5b197182a32689ba2fe1a23e8f346fe9120e50d3741d2220d1937583550958b9a233e0a6e8e14447f53a6e838cf2ce3e4457e86ab42232342d374ee0a2233b86b5c86a332b0ad30e0b01)))))
(br 99 (k 6 13 0x292a39530550d4d2dabcac2928cf1e4bd19e5eaa4acac61b11474dd042b3e22b90cf83c6486a9a8ea32a19bad122292888a3a82a9acf2f52591a166b8a9c454d42e6f01) (br 93 (k 8 14 0x306ff30c8fd4c53e2e9ba3e22e8f7f8ff3560e30c8ba3f6b0ab8ba568f50d074ba44468ff559867f1c25e8e143495182bd7f8ff55a8c7f986b5088cadfe41460ab691c454d3151d8b94f56d2350e0e173114066e375198fdec445078ba5e534d54449594d2f41dfe29c976188d2c4ab2f4c3488ff354ab30cfe3fcc35a8a73fcbd17aab51dbc70a829a9a245cbd4ad35889ba41cff5e5491fe898690d47cd14be3230e0357) (br 87 (k 7 13 0x86a02c1102ad23d071112b4ce9b94e6ba0e7f2cea7a3e9b9ae83a8c4364a4795a83ad495aaa435ae829671af0d4ad4980a33571577fa0ea78a79ff1141e6e8fdec14db3cac60cedfea783c947119ba3e3460f63) (br 81 (k 8 19 0x222cb9ff171557fd9c7fd1d4f223370ceb3a6ebfa9e3fb5c7fafea78ce3fc1c8b9aebf47c2ad1ea793b45dfe9ba5e539175f90d465ae1ae478fed7a9f114c51983a3f571118ba86b3a9e9b94f83a3e23d4f22e85a8680bfd374bc97a9c86a32d7256bf31e85afe7fc1d1fabeaca7a5e3846a901686aeb32248ca3a80b04dd7f9175f9ae8f888d8d0b3fc7b23488a32ab83e7cb397e6b9115869eada16a1a0e5fd4f9ba3e29e9797e7fc5d3735d0747eaf9314d4459f2fe2eb39474f53b7f8ff9ba9e53e0e4663e2928bbfc3562e97ac2bf29cd71b70747eaf872ae36cc54762ea18ff2fe1645e6e36c8c91aff42c7f8febfa9eab83a3f7b286a7a8e4791759d5b50d475397e67cab6ba6e8fa0e1ae83c351f1ae95c4519406af6f) (k 6 15 0xb12c29e969163592a61a5cc4488b75492b3311aa67906568a988b84d147c8ba6a6da826ba9235e6268c14ac98288a9a68c646da927f9553466e5f9af01))))))
(br 171
(br 144
(br 128 (k 7 12 0x524c922c57c64a925a98a5613ab142c8c91eaf9da6f2518e57d0c46952bd88bcbe324ad4f4f51731e1645cd7a1a8c554ff1ff25096a7b8954989b6d956226ea1c947525565376b22ca42cff92aaaaf2ed7a42cbb64b04a1962a6885b1d92ad) (br 112 (br 93 (k 6 11 0x14e43a3d9f5bca1d3c26488a1cc357cbc4b62ea791143556a1a5691afc57a5e25c9d3062f1f24a889258b941283176092d21c67978c191bfc7f92e8f94f37) (k 8 17 0x60a3d6f4bc59982a6a161ee76ff4dd2b12d2c90a9a8ad3262e19dfebf26aa1a6f0720e85a7623c9ba0ea33042d4bf4c92f51907a198275aa8dd10d9693bd798b690dd44de45910e499074bcb6329ba5faa40eaa943886964894098647d27592aa5a88e5fa655a3046eaa62ef0ba6919536932f2fd3d25e60a1688a7b1f27b3795abc838a0c5cff4dd236090747d0605f1725aff4dd071414d52d3462e9ba0e4d5378fdfc44af22c8af54933b711f42eb2bcad25a50d495794f4d24953d54ea447ce626559bd91f459479b2869e9372fd0d41d1f42d17b594341d1f47888a3eff45d4341da36310545ed22c93247d2d5a55355568535835526ea0dc48ba3f6314d42eaab8a862a55a4dd4688cb52297)) (br 134 (k 6 12 0x18b414c435d8b3b16d28d239dbfd190af28cc79da9e9ec2c18e51b5d199da632b0c12cdfe5397e29ed718a98a332b555532ab49578c55dcbd070b6ab3234c53d8397f43) (br 110 (k 6 11 0x5399e57ab48f15f4323ea324aa6a6b074bc85af6a18b13488ba3f63157714acbb5c89a9a6d250c58aeca1cae9226a8589d2a916c72ed9311) (k 8 18 0xb1d053b172b292a2a58b2d1824ddae959524ae933d15a27697535072f5ae5d963595325ccd4928978894333cd7838ff29cbf17e344772a5562b59e3fccf5bdb6204d136f3297338ad1fe5391e5f8be44a8d3a222915fd2b35cad22e8fb448b9a23b9ae958ff23d1f6d97aa396841ec6db2ac2adb63ba752d1b6618aa2b481224a12e53a973f92b35ca72fc35e22cf12f4adae8f87b24d7e7fa8d164b50b31485a569ba3f250a4a82cf62a6b112622752d9aa92116cf1fe6f076392d17e18d2d97a6e8fcd49a986649fc8fa5e9b50c61b15764dd0742d3b0a319e5e5e5492a467838a992d54496da48ca32258a85a872b25e919b685a0e4459ed726aa193662aec6391f3fdb61065a9128131c2d92ea9444a167ab55f052769587fa2c9d2629199eaf2da51aee5ea193547d63495435260f19)))))
(br 128 (k 7 14 0x21cc34ad3b58ca49b661bfc48d494ad9f4f053a9edb4acd188a173718211ea96da9268b5cbf0ff9190d18247ac6d79d8cf2fe9e2770d1c3674654997a562d668a571142e6eaf21a8ca9221caf23d195265e95a6e538549b70d465ae5fa8c24ae1465fe61a869ba56bb050d6d88a0aa6d3e46858bda871142e6ec7) (br 140 (k 7 16 0x4acbb17a6a8ff1fe95aecaf50c1e52ed515ea34bd6225eccac5314484bdae95c44a1a5761285315487fc44acc1d2f4885da5ed528e9da871160c341ae8f2bd2f88b44176bf4be2e1d49120c59982a6aedfe182519aa929171750d0b4b85da6b2f50d2b579352bd2b2cd9e1665eb04d58f9a2e1) (br 136 (br 84 (k 7 12 0x35c6ba3c5690d6bbfc4898a2b52b2c4d76db3cbf1ae478ad51c86b5dfe35ca745e5e3157ea327a346c235d364ae6a7f19e5f88f345468b0cf25eb1b6cc3568d16b8cf2fe56af2cac1a8e28ecf1aeb12f61a2c5a2c7) (k 8 15 0x14f19e589822c4db68b144b98e57982689ab0b12f42d4762a7a30599b2b8421a19344913058a24457ac4c118ed1858ff29e7fd0cb0e24a1a8f6d16268c2c3fd2f595633510d3166a42ac268b86d2304b6a2f6923543bc9a43058a3561620d2b2bdc238535314489fc6babc58b1c8692ab891b5934924a3a9e2c565b696d9e8cf31caf346167089daa6c1a8e7fd0c57c2c5092f68cd45d9223ab86d212268a747526ab15945953d4da1670d67323756114260c34a19c3311aeb1a8f594f71222ea7a769ba5e9b28e7fd0c57c2ef27922e9a98e33cff2bdb65e859a5caf09a3ca16c72edba166972ec58cd5aa13685a5e9aac4db2f5a2b9)) (k 7 14 0x17a45d629b2db2528e56a56a950c4aef62a5492beda526862e32345c4d9aa5e9492a56235cad3fd5e5d9bb4160c3426a62a1707505434be0a6eb442be1a1ba9da8691c35fe15b0d4bd9e95a6e0ea2c9225a4795d8a4b55470d2b5594be2e20a8ba5caf858d58f8a94ac51d31acc3497a5651d554acbb8ba7a8fd264ae1)))))
(br 99
(br 150 (k 8 18 0x162a49524de43251354de425b535a4a770729ab3a0ea9a469d94f4ed4d5666e5356741d374eef226e67a477ba38c52a70e162a91b641d9ec5b7c44838a922ea9a76918d7379434795eb18884c52341cf2ac90754c4586d12de838fe57c6433d3158e8e9aa7a85a4633d595055d9dace5b57f4ec5498ab5c8e9e18a9ad3d0b22268a633b83907b089da6b0753e8628f1150d412254941d2192c34217218e8628874da6ab9276918cf9ba8f0b0696791743a8622529a228e9e839b493d4890bacc4586dd2866da3a2fe1650d2142c4d953889471d9b8a1c454d0bf54973259182f6cf88a42a9222a6c8ca34de9f01) (k 7 13 0xc323f3542cb785c9a2a926c9194167b1535888b795f3742c696de5f95f3b4ac4dd49b1a76c3c7e4a2935353c548fe4d98b374d60f051251255cb148d4d50b8884da6b1126f2541e0a187c2a0a92a6a85c449ac75922bd0513685a0a9ac452561b744453b678acd0ca1ac692c450516f91a4a98c2e0f0d09bc5e4b01))
(br 93
(br 144
(br 177 (k 6 12 0x60a22b3856a23414c62f5309aa5b114062eb0d3c5ddfeb38e1a79af2b15b3762256d314c95a26a809c2ff45cd7298b4a02ff518dd4756140583370c7a3d9f53cbf8ba574326ea7a2e7fa3f07) (br 201 (k 6 10 0x83d3cd72564b4e14066eff2fc60a0f1f15683a9e9b9ae8f8a753c9735e2e48d0712da9c7d2b1ae83cbdfe41d1f3fd876f) (br 207 (k 6 11 0x1fe6bc447fc1c525fe61c9412361cdd4f83a3e929feaf25e53d378b8bf919861672f7f855cbd5348c83a9e8fb0cff57dbc8f9c2919438b90745cd7979fec1) (k 8 15 0xa75dcd759e569abfc444ada4705405ff370315873757afe3750da79ff0705fa762260937b28ff5e8e196c5c45e2292a0f1f1193144ba22e18ba4641d2f7f9861c31748c97a56ff30cce4149bb855320f232cebb98a83a6ea7a3ec320eff578162af2fcd7979bc25dc3171c2ab20e8f8e141e2ec317735d0797a9e38682ff609053fc3fc97b394e8ba6ee111741e32bd20ea7a6e8ba3e7fb0e5b6f1538ba4629d8653d3d7f8b39ae55cbd5348c8392f9ba9e8fb0cff57869123a1a24b94665a3fcbf47c4152383a3e7fabc92a232d20e6b9fe8fb06f7b70bf47e2e47d2b7f8ff918ff4ad8616745dc262a4645e832f1af2b03fc756d8397ea79af4315e5de2e6bcdedfab))))
(br 183 (k 6 16 0x25e5f9ae45cbfa3a9ea1a6e8f9bd231018c8bd2cd2f7098aff1fe4bb0c1bdc2295fe4690d6a956619fc157074b94e2adae5f9fe9120e7f986b512e9797e434952f5fe2f556a3) (br 195 (k 6 10 0x8f97f171c246ada62bfcab0ae4395661a867f13747e4aa1a0eb51197f956a302dd1dfea7a6e53d233fe0e1c2a9a3cff8b8a3a9b1753d435fa3f7b) (br 201 (k 6 13 0x11741d3750c83c7c8ba6e83a868fa44c193747ed655a8c55986b5035e2298a3b4f4de2e20b378393745e5630e8659d4341e464663f7b) (br 213 (k 5 13 0x2b2b4c44dd3851d8bd3c1c317a7a3e7fcdc4df063191f61cad4348d2f) (k 8 18 0x4bbfcd3d4cc31fe8f91f2fca645d1f26d1e4660ea1a445e55b8ba9e6b8ff9ba86494d58fa0e7f14f8b8bd8397e8f88f97f173785fc5d3747d5612e3facd0d254bd7fa8c5fcbf53e2e8f9fe61ad45352356d6b1fc8c8ce5e4ff7f8bace26a91a3a6ed1d7f83a6e0f25cc450d385434ac8b9c33722e8eb5d01a794f52553182b4a9a304cf474dc51e1a82a6f0748dfe256ff53c70a0b175f9193763f7b0de41dfe384fe47d5641d8653d7f47c83a469bbfc6f1dca79fed729cbf0e18b9377fa46619fc7fa9e5fa3e37bd87fdecc32467fa5e619fc83a5e6a986b504ab05077fa8ccfc30b1c1d2b6191f41dfe91a5eaf088bfc7fa3ed530cce51d4f47d1e4660e48e861c25ca32d5495115fc6194c8b9ae8fa3d4341cfe17e5edff6b22e7fa3e8f18a8cc1d43488ad41d435aa5fb7))))))
(br 177 (br 144 (k 8 16 0x338fe70a226bade305434069e53d4d4057f170d75de4a88982306165362e42e9eff01fca788accc1405ff3714f45e862aa9ebfe6f070ff41e0a8c9bb1f043ced3dc393dbbace8590556d011825ad4388b3e6e6b8d759cbf22337a78257494f53588a4a8759d378f8a99a26ea227f9c42356c4459eb5d0c35cadc7c2c96c7e0eaf26e4dd0b7fa3e4ad1e50d373fe0e10e3dc1c29f05a1a2280c5c809bb370ab42dff2b47d468b2025b51995a1613568c45019b9aea78959a311494ad8f8ab5dd1f53cd747867cdcbfa188ea0b370e19bbfe0e5351142d7718270a221568fa1c5c445018ba574f22292a873729e4ddfed71fe3862e85a87072fc6ec7d4697) (k 8 16 0x1872f29ed9ed32b4ec80a4a82cdcd72d25a66f4f2770720f1f143b3a16415259b97e6b8d7a7a3e839fc56a0eb517e405054751113d4d622a6a3b6714db392eb7c2cb78dd534a5b39af43216374a54ee1a9aa93477f88ed9cd72bcbfa78a3ab7195045252b86c94b5c74708e19297268c154d147535fecf941536de262a95e4b9a7c462e1597fade57c451d222a4a3b179b95913b42ca52f622d12232552451d4386c651d0db2cca9574bd5c9a2aca93053760e20b314663ea3)) (br 174 (k 8 17 0x25cd753d1f4dd0725e568db53a6e6ba0e7f1015684bbfe22479198384c2b51141ed223c5cab5110b9b4c1f86308943b92e6ba9e8fa6e839112b48f41c4a731ae9ba0e5691e8b0adb392e6ba9e8fa6e2ce0e23b2f47d3729cd741cfe4dd072b48f458dc6ea024bcd753e2256a0e4796c839aea9a9e9ba3f7b0db53a9e8fa6e6ba0ea31ba80ad414983a231d70a3223c9ba8c8e9af071af11828aaa9caad9caab3c9719ed753c67c1e1a445072b5ba3fe0321) (br 144 (k 8 18 0xcf2ccc31fc9b19e5b2aa7328c8c9b66ea0a8590d44531414dd95953535438e88eb04a323e02770db958962c9064155a8e9494762233cdb8c9231bcdb80a9c48e5e4752b3462250d7b80cdc33c5498a85c351d17a5599f0514986a0b1197b5c88ad636ccf54d0b4adae5f8cf9bd3c56ccec1ad6a08a79daa685867a9e564be465255560d7b56d3d48d4d54eee17759e92a6cbd5342d3b3b9234bbfc70a9a5b58b5654f4c53782a162932f4b5fe246e1234385119794e992f5531c26284b19e86cf0b2a0a89265c24698ac3105384ca5eaacff25b0b8e8aacbd534f54f0aaa7aa7a46adb863b37418978a12e63a4be22cf42c70a641194ec33fd5a1193155397a9f0542ccf435af0710797a9e9b9ba4dcc336d5a4be571f) (k 7 17 0x4755a672228ea32a725c6db5d4f47c4ae233729286c1c3fe02435824bd4f888db539499b9ae2ae0e7f14e6ba0e5691e8b23e4465e9290a4755a4793729cd73f86d9a31119cad23c4a839cc3fe224de9a4de862229ba3a6ba0b6997a4a35d3747d5a8391f41d1e5b20e6baa6a790b495079ba3f7b0b9c651197a5636d2b53a6ea7a3e6ba0ea31379291e56a0eb5)))))))))))))))
(br 99
(br 147
(br 128 (br 100 (k 7 14 0x294dd1d46ea145263a7705bc8d1742e4251af45897261a160afaf67aa2c2cc33758250565262a395b0d10da7cd6475718645d19a3a822931730d4f8e8c33f8c123b4f17e460c3478ff2324747506de9fd0c13f2fe46bd9ea32a097555652a296a04aa750a5094a45cc3a2d2430d8365246529825faf4b58e8c1575451425ec74b586c6c57c8585a822425197f0b5e8255825a90e5faf63b25) (br 104 (k 5 9 0x10d14a5696a6e9830b0a1abc57c6c5b183654b5871d10b17) (k 8 20 0x15e9095f5bd431125395a4a94a255214cabd82099a1aeac1508c196a4b1d50451d5f8e8dd2d4878da73294d4296529aa82928dd4849d16e3a29541475425691d1ed6a129504a56e89d9a88f8ea85871714a94a3a265415bcc128dbb0b09cc2e5256852abd0b8e90b4b64a474c38bac44b5251a586b911d45e8651a361bd5f294258ba9f8a1c74de52c5c47a9e23a9528cb130e2f4712a909465251909b22a6e4ea5457a8d218eadcaf91d4f483284dd46e2e4854745d87290b561a3a2e89b2dd2a30d932dea795e61d0d17589592c636abc8c23e5a9088f2be7a16a28d1ca592a7eb0c2d82bd))) (br 140 (k 4 6 0x2c4a50a55bc5d291871d16ac9) (k 8 17 0x9aa9a8d4a59b5951d2c46b90e5195a244af28c9b5bc2c0ad35d630b4767298a942c487918b18b8ad8e91d4e94ac3083a9a9fce5291a6762b4a550b242a5394a59214648d17a4b25391b66199257ca5822168752ca36881e4bd1b5432d505512d44356e25247936b785a468b8a4a553d23685a2e86ca58609bc1d0da7ca51f2bdb6c109eab2c16194a4a42dd3d1f2bdb739045e92c7c6d07488b0aa3494d4a8cec50d951f9c85e8ee8fa544aaea5522e25479a4a726da1582c927a1233914257a3ec14b586528b52961664b463a1b69cb249c8c123f39505931d92832652db2b283a9a94c2c3053f64977230fe478f24583fa9e5cb6d2342cc9117b7a9ec3a49072dcc345c2678f52582cfafe8f0ad26db6439235b8b9619438bd3d7a0c960a3ca32b48bd0d399d83460ec321cb72e4db57c7642dd)))
(br 150
(br 130 (k 8 17 0x83b5d1d0e25a8af2449d2d672b92a44e95e5a5236bc4433c4eadcb12ed729d92341cb15345b946b98e8b121c9f6bc84958a9b19762e563515311632a55a4fb0c545864fa4461972bb28b7f26e85a46a5c74d7838b95269a15ab71624da3494962a94d4c58885293e4a49ab910a4fac45691e5d6bad2959c0947a59771d23a5893e91abc3149ba795e4f8bb8bb5c9e962949495a4a7a3f29a88b14a44fd45524dc4fc5d1f5b981253a529f5d25258aa6f62a5299ab0e36d10af475515fcc319f5759cd72f654aa3378da7f010da5d95216f5a4cf27a9639ae4b12a64212390ae4d74ee22bd) (br 128 (k 7 17 0xa9acb1d535294d455d82d718292cfc0b76e96b2c4bd2dd5336d8251d0d358ecdc60894b0c5eb5c619736351405ed9d8268d3c9f5b9371da384e54b94dad7d5954d50453d874751531242a5b071d0c125e9f236794d5054735eae4aca18fe5acbb5bc766f1b) (k 8 17 0xc38b99f1b0951e5352c55a8e98a22e94d3c8f2bd6e27aac962ad314a7c759e15e5ca3a5554550da5618cf9aa1622e9b91b294f56e0cf5c9ae8527562ad4348e9625b91ac590c442533d0953042fa7d9d8657a6228e83b0c1a36717c8f52e8eb748c41d4fa5b3d178ea4a33e1a30ca99873713723eb357187172a643a824f89f5059e5e84ad8d2b2a3555d53561d3c27d5330e6e2d6a5a7cb730e0eaf0baa4a9ab0cb99b8c54d62f3b12ea5a362146da5cbb10b5b9b660d9f6f2de5789b2bd9e6dd2ca5d3c428e6c0977232fe67c6e0e2dccf52c4aa6a62955315355c8c548c44d118ac146e6e2dc68c1c25d6e62b04679865eb025dc6e2f1d2a430e0e9fc3642dd)))
(br 153
(br 144 (k 8 19 0x19e64a626bc35351354349d316228d85058acf48d539b9af1d4642754d434ad6488cb3d2312347d0ab70cf4451f5b9112766a8cb257229ea9b3cb748d315791127f2555d399d891add35465314ed7a33c8896f2354c578712dc7b67925446a64fdb64e646b927e9cced8a0af629a2b3c6d398ec146cd9b54d1b678c924a2ae88a376d8284455ba7ac7779aa8226b0753525a9b3d722bc5dd415cb3c6793e57a6d535b89f554192aad3d3f82ae64615f1120a92a87370cfa7d5d3f29e57c7db636e1a09f33cbd26ab9246231f55d0d4fe7624a9cc151b9885692f1146c17ab748c62b3d5350e2282cdd3b8eb7448e7e4fd5e989ae0dba1cde3b01) (k 7 12 0x9d306224455f1d1a25aa722d49d4e5722e57a648cf292b2a23230eeb2d1c5254abd19e91abe8a324d18ec14829ae8e88ed1c5496b23147514b58e9455cadd920b7a3c75830114f4466e8f88eacf374fe462de8e0d1324a582a4b45475314f59edd))
(br 156
(br 128 (k 5 10 0x28e90a530d16e9aa5228ea7adac32caa0a8e5262f454c636dd2e4444dd48e36d1) (br 130 (k 8 17 0x5268aa7a3a57ae42bcc3a7c449d875635291247d215421e51d4a885568a14ea2255d3b277119a89f2dd5248c845bd0b6362eb394955d1748e0e29286a16c326c56ae4d729b19253359f935a7850aaea48ee88ade6e35d45474a711d4e8da48952a123a23a9d1b49150934508fc8e861a746d2a5425b14f2458658a3a30cd75145b97f1da4a14a7ab2a2dcca3ab283937619ae9fd94a3965a29866bc4636c90a1444afa79236b9296063a54c4e95eabacaa4a22b94ec28d423ba2258b5c45d4f5095e9dc7642c5) (k 8 16 0x2944da8e9aa749bc848e8af476426b962c509db3e9e42e0e42e7e1866bc45732be370d22e53d6729e8bcf54b61a6230cafd1c5268f4f41c29749af9495ae9e9ab2452e929ab3d178ea4a14f88d1ccf4fd178694919f1b292b5aa6b7c5d4f1812e59ea79b6af16e60cec15e619724eadeea2dcca4ec4ed6f1d4a91d4f68613eb9324a188ec318c218eeb7aa8b693ac329eb94ed1d9a8cf27cb762c448dad69daae9fc3642dd)))
(br 159
(k 8 16 0x13e5797b212ee0e92ae4a50db48e42d72371909f36e4b3b2a2274bd434ad13aa6a1a56b0c8ca6a98a9eb9296d78389b1318fa92c32e4a5adf3b2768ca6ad79292928a9eaca94945a4a3ec328a90ae48c919c9919aea96d7152a8d3e36c918283a362c49932456d5361864ac6c3b584fb0d3185c1ca323e23ea5a28b5b3cb148d5e2aea4d45212a23aa7a57a52a4d14b5a8b1f618a2a43495cd572bdaf1b82b442e54182a2e9a8a994a4a988cf2bd232a2524bd252a8ac6c319261d3c5cd14af83946928a8c8d178dc1642dd06da16af4c55a4c50d514dd60917414af92860b3c9f24ab9091af4b55050d64a521238cb260ad7082d654d24b5f51d41678a4b3c9f3262f450c98b90d6791757dbaa0cc63701)
(br 144
(br 128
(k 8 16 0x305234151b05eacaa4c759e8294355d054d44c69ab5ade94ac2a1aae9ab3e4651505476574f0dd324bd34b498e857c76aa2bd49a291d94a6a4a54648c5e9bb0528eae3122be871d60905374a795e4f549c486793ebd526871d8d8c192cdc82a6a50c33d7b1b2b63a2e54535cc39285ad24556622de9b42e3abd0c35ec95822dc534cf27d435097ac31871b252c129242d1482a4460ade568bd8d94346f031d6e9a317)
(br 110 (br 134 (k 5 9 0x12b324a946c5264633d05578a1a932346d8652541345052a68a92857d0e5307) (br 142 (k 8 17 0x13b12aaa8fe6849f2a7796353d5b98316fc1d5495a18c1629799acdc316deba862a7aa0aaaacdbcb7b13759bc8c648ad2dd4b214b548cbba964ba474f678a7cdd86b3c6c1933759e370542c2856e5a9a2514b542d515c92960905061d14b5256869a98a5056ea1347022147928450a449ab0c4dd49506dea593eb929ea5b057a17a61dbc6197b8115367d2d5e1774f583b1ad6a9cdc6f5815b551aab0a62b1abad049ba834b42c50d4d173414f6df234d62307182839932e4b4a850a2c6b730461ad31b4b8bd27d7626f4963ede41c10ecf986a15bd0c5fd426297b1b3470216f6350cb7a86c3b067717) (br 136 (k 8 18 0xcf27c6da444f93ad13045063e91a865062e50cbcadf253155112ea8dd56d16e62c166e0af315519ba9a45d53a1a835529b752aabad749b8bc9d5b5b6a52a089162c169e5445dd8d4b9aae4aab129aa1619282a74851422dd925e9541559292b072a282a1a17555757523f2541447c734dc972eec68da97355c882d3c4aa4b4342d2253d074d50bc59414f45a537aa95d5552a92d0c0ab4f6491f4a5733542f0226aa1cdd2b48d5742ca1a6b0745eee4f54d27aae98fc2d8c9eabb75192b4a9295949a0a535531aa8a5694c146853d276c68da9735b695d5d452e8685adb551519ba56a0c1495a8725acb0ca6aea62a6a2bc9126da5544c50af5b93662aa3052c29ec94a5cd66e344c2aea82a4a9ab0c509928724462a4a82a6ab98f8c123f631633056e62dbd872c6abb0e60ae62f3b) (k 7 15 0x325510a593eb92be3e3262e2569ba84508a14eae447a6c54abeaeb723ea31579ba96a4a3e8595142d1f61a462e68a4dd415151f94a6a26e94b3d352df231bc4fa46b730d5f070855c95e5494b56d574de623255b9dc9453c5058fa7a469aae59e8b8a9141a7a56b95b992324b92f294db49b283514d5871b)))) (br 134 (k 5 9 0x64b5c2869da36ad91bbfb3e9ed110b53e6294a8a2af2350d4b514a1ca4b6cc5a307) (br 130 (br 98 (k 7 11 0x588e6794a46796283aa48dac292a22a69414d44ec449ad344fa2e91c6e9e27d4d53ca7a83294d4bb83ae44da962cec69595a57cec88a465e91b48d2983b5c1733b8b85b95acf48cd717b178d8bd1dcaf4a60f1d) (k 8 18 0x13733d1f15aaf15e67df55d2b25c96215f1f173175b8b735d334d28c2de5ddad9356e6ea98b72a551b1867c8eae8593755d414d62e5ad5326b0ba59314d63f0714f6186193307579625cd494f94f476466b8af2565466f4955d9e55e2e13ec353d458fc6c0f2b74d49aa146196e9d87530d295caa55aa6894db49190eb74d53b2c44fa6d1b1126a41d1f2cd235354b61a929494933d37958ab888add73372aea5cd52ba7846e6f232cccf13b112574da294d24a47d4fa6acca6aaf239d93b4dc4ec1d5763442db49d94f5bd4b83d34a30f210aa5ae4a14eadc2969dc954db0886ad9894d42d2b46d234c4abaca88a9294c1dae12983a2eb75453b42e3ac926a8c8b6cdd2b4d69e4dd2b6b961444d7a2a760d7a893b252cb079885ba5285c1e3abd)) (k 6 12 0x28a328eb4309d4da5433cb39bcd50b1372ccf2b716e8d35c468fe52e165ba6b0714557a3a475355896ec5)))))
(br 110 (k 7 13 0x61a8286a634f514262a2cf603174d430cc19e946b38c3a3ca5250af809012bd51949920a3d156954ca5724a4b497264a4480972a0a758705186186555b447d8691a89515c86042d5b4914a8a7cf4f2a5b0cb9608c198c446491751e02292c9404c520f514894f51c45e9e57cf4a30a3a7afe9752d82142c333caf2f56b1d) (br 128 (k 7 14 0xb75466e94a57051178eab52505b9374717b378ea626b9314968a9d0d786a8a92a0aa92922de3a224a54c4cf5ead46795e09528d6ebd136ad1621fc9bc09434ba96a58e85b936a88952c4bfae8c24ba971d5a89ea96cf2bea8b0cb7a282931752cd759c2f4c952ed3479ec742fe2e67a3b3127a8e9ae2c6625fc8e1a17a57c752945e4ac11371575266e52653451af5115eb58284d96eaf0b760c463ad1) (br 130 (k 8 20 0x122252911e51a09f2bd1f1e68a854c8bb1a4914ab0c57a3acf08fcf5254a448c7b2cd0a8fd147961851692855963ac909752d1713d5350dac90d28a2e3ea15a23ca9488a5219e4cd452948ab44f54550a5686a4a9aa3288a74868969193e05da4d7ccf27ca14444fa8b1f618852953647c4fa0e41d515163ec364888b0d2b50430da23e94329a78d14455a136cf294b348d5ea91ae1c69e52a3a6891f10d53d86d154ac46188ca15ae8e8c38f88fca434962af1494f95e177498bb5c546931d68ad4a4ab251523496329489d489354656a4a47d042a235d4691156aa44295e9115d476925789f53e3eb568ae491a0e28b192a54a245724a4b55463abd0b56b94a1a2b4ad63a5c93a25288ae552c5) (k 4 5 0xae8b760c746195e8e945306230d))))))))))
(br 141
(br 90
(br 96 (br 112 (k 7 16 0x9333c93abc8b4b4b327a4f52b60c599a477b284aabaa8ca4979626310a499ba8fa485f963313765b1716e2dd2324d5ebd0dd4b56e0bd578fe47adcd72fe3aa693d4b51d4959eac95b4fc2463a9e8b76ea4aacd248ea7b6527b5714f8e9af2d2f62e26f1d55cbd3752d918254c52e6931d2f4a4cb4dd97c8435ca32dc49abd7a59a4215ebd4864719) (k 8 18 0x2dc8b2bd7a23c9b1fc8ba5c86adc48c799392b97a52af6182dd5ebd689592ee5b8b79babf1d1862f4d14363b4715f468fe15e854e56f2f28e5ea5a92ca48e97a9c91d434bda18975bc5d9e2dccf35c49966518d72959e28d6ebd64c0427b492ba3e91a36a144ea862e598a524d576897a29ea32fc4e49cc064f2f0a49433997cc4649a298c8cc386907077aab3a9e8b10f2892da411c61a959665c9a3491490a5a4ce61a9596668a848099ebd4b63a8fb546a986648cf514d527b2f4b6031921a8390700ea419dc934ae5eaf28c48d5f275b8af28c8b83af63a23a4b936b72cca716e53ac4bd8b8a71464b8fe61add1f41daadd)) (k 8 20 0xb708f1869f8ba4e152c38f87703bc752598a5a9194b172a48b6b89f12cd748d7ee1028a3daebd23a48dc28fa4e55e2e8394ec912f1fd6e5c91712e94adc8ba7dc22dc9f41cc906970cb45b93f7316e319624fa843856e3193e83af63a12325dc2b741c9f8cb4448c972f56e5f8b74f9862dd1711f68a4a3e95ae12e4c3829172dc345251e47d709dc8513f731c2bd8eb542dd179793e5ea5a5f89f8ca7212d2465ea7a0ab745ca12f49f475a2618c3629930d08ea4b172f5ae4f91722ed730c45ceeb714ec7ae69f1176b9865b93ebd6a89725a5e92eb727da22f470986b729d920ee45d3ed55fc0429ea32748ba1a1a57a9b30c25dc2529867f0fc548d12a5c26197d6e09b8b90d61add1e8f8c38394edd))
(br 87
(br 96 (br 110 (k 7 15 0x93897b426f5e8d124ebd48646589261a2c383897a4e83af4979455ea6f2104ca54355e8aa3ab456f1d0c397a7e83c34b589683986919264bd27959165985b94549587074fc254c5496d71f12a2dca9a298b2f90811ebb2a52b5ba472f4fc932470786b8468a9291a4248d7a0a4af4994ae3a5cadc5eac45bb0c2ceab311854aacae13165e17ba7a62b71c2b2b0e3f11) (br 104 (k 6 10 0x19e4b4c388af426eb716ed727b2f2aa968eb015e8b74054b1d0ea348ba4092f48d4a49b144bd21678d788a3a33d8b0d) (k 8 20 0x25e14f9eb3e46bd13f4ad2167c945e89b96ea7af59e050e6e4f1de465b8b72365e93af5af1d17a4aa4a22cb31620b294d252a9895a92af63a52b8424649a5ebd70897b852596c6433cc327ae15e94a2f4a58ec4453c4996f2f67846cbd2730ccf8e92f25ecf30e2212aa28952b4830cd4a9199b29aa5dbd23bbcbc9714652a8a91c9d3f41c93d7c5148525647a942947654a565e20cbb475239391d83adc91a4e9fa4c49cb79791d83b0c152d74a8c324e5635d4a56b3dc30d20e08b4ad2721205494fc56c359e35d574ad37978368ef2103ba5a8397a2291a3a5dc356ec5))) (br 110 (k 7 15 0x9b29e5e8faf41c280952bd979012e64e83a1c514a95ea9423d0eb107968897a9e8fc85254745ea9f0d09b5e93dc22ce94aa4a2952d18294f47e22515275ae5612b978855ea3ee162adc28b1d415116883bacf2f09f4f47c68c1e422dc7747d2795a7e11e3394f2f257374fd2741d7a0ee2c4d1406ce95cbd4f4e53f41e1ac3) (k 8 20 0x4143b91a93a7f0d27e4fe1aad14d48c709128e9672f25f574fc4b9374fc976196270c7c619454f9628ec1e0a256b72469fa0ec356886b0c992c49f4eb441224fa250a5691e4653f8f8a210d4450597a25312cc4dd4f5b87e25c8c9b9211e4915ba7c8cb0d3f20b1f21b270b782c1da2bd2e4bf0bd2944cc8d6b708e180923294b188848ca57097b2f828e11078281b12c54dad2368d27709dc2472f4dd07829775ad5b1072312f48e1a54a95c36706b97ad72b5bb5c2dc9f2f6222424eab46721421d0a48d3f56b0c908a55e8488f250cbd4f868a12441da1c9727891274a595adc4286b2949747d6e9f70861ab49f0a548dae485399b8e18f8d183ade0ac5)))
(br 96
(br 110
(br 131 (k 6 11 0xa497a8fadca31499e96222ebbadd23384a7b0e4214b2dadcc328ca75e94b28da31d1398ea8e61a462c62f0d) (br 143 (k 4 7 0x68b0d312f44b5459097ae149527) (br 91 (k 8 18 0x11d4052f21186b10c94d9c33d278835dd3c24c5b26c7b67c8ecf69e5f0abb0e9e7085c9874f90880d3d1d9e9fc98ade27b5b8e89093c61a54b1a7a3c58d7c5d99294a02908a597651d3c5f06e51ddc2eede45c6e4854524291aec9e51a6e3a4b4c298aa2a5b21136479624e9524465664c3422ebb4d9623f939519331d708a7c5cd167c4ac8496d15571265393a4c912379fc648ea4e5870ab6f2734f10dc68ab4b8ea025b6182349926e3ab328c8eb44a95ccbc8e85b5155fb3861a9f1d5167a5245ea9aa4a229ea7296a528eb844355d515572db0cb997d1c5c84bb0c9b292a0cac4e65ea0c5cc0a8ad12f63a55497c766223b2f968a4b8497cb4bd23a709871190a4a1371d2be9796290b0e0337147544c94ad1d1a4bd70a7a475a2a09173450d9c895c765a4ae6225e5892f1794a4a23b4555c94a5c7f28e0327) (k 6 12 0x4fc8f4bc97acf5f2be649fca922e9192228f172c4c92f52b8ea4a4743265e3c9631748e1b272bf11061a233d384b4aae8092688ac42cdc250d3f61c862e97))))
(br 128
(br 106 (k 8 16 0xb128cb330c27b1728cde27aaf947173f8a2973179f95130cb94748ba7e499574e61a5ec9e5ea722e123172848548e4e23ab3c5d27af9593f893a3a59c5c5ca4e8eb44bb9872b24e61b1a9c93998c365e0833f946a1126d125f2b22e5196297c369e474474a34da9f2f147275eadc5d8b74bca330d428888555d11868a69328bcbc7f3b85d94e3d947174585ba2251cbc88d3c7f0a3978ff5768837aecb722c45cdf6f0c32df1e30c7329ece869278b9172f5e85897651c5c8bcbe7ed71a25e8a194a5bc5c45cac1ac9552b44bd9e85092aa8a2e5c97a9b24c4351725536a7464498feb79784754ad114ebda584c57a8692a9b11d4da2c6ba5cb746562cf03b9fc5cd452711d5192e258b6b716e590ee6d8b8938b9afc5d1635d270eeb786966bf) (br 94 (br 103 (k 7 20 0x9ed95554b52509b254e6a590a11e2e96d4b4bd213248d11d525092d494955389b2a48d2856ed716e910739ea5e4aa94378a71bc731ec932db0c498e6556425892b1d04d96d2198911b1925ac8f64889b1ee3a6191d49848cbd6e4f0a925499285ae4892f464a92554a2363a8b) (k 7 12 0x2d2ab947274fc8e89b8888f53d3f1be4649c20cdf6f4fc93cbc9092a8f8b84851753cbd4f2428f61837d3c8f23a88cbd3f12a2552548a43175d84b18c7b45b5c4bd214944bcb6998bb90c7447a5f116b88ecbc47a5e86a4ad749d9214b1d32546b7)) (k 8 19 0x33c1fc915a542142c316ecf3bc5c67a4e6ba228b19e61a22d119e2631132850c7511a2891a5ec318727058ce52355d2f4ce22d722258a452a23a3264e13997c45ae95194fa5253153429b11b4911476f633d2735eae51e9488a3a3269bbd08ea46bf35d926199e6d2bea196f8d0bf35d924bd2b4f4a925d9e475174458745026e5ecf30caaac622bece54a0a29aec4cbd9ea50cf52c8c34a1fef32f2fd9e4ac44294954859f1d2221b51d4859eb142c346498609550b2450b0e3a0c32956e4bc34bf88a745f868c74a96796233d2755ca161ab435cd16194a256cf49d5a2cacf12f67c461b2d24e4fd0d186adb2917aba5b25)))
(br 104
(k 8 18 0x13118690c8d0713197a42cf25e3c8932f547170cfb997b1d0af8fe4e49b978d31d25ea51aa86b0c23b2f6aae461973175b91e4bc5f1fc4f62e918a92ec8b28e5ed54750d2b4518fe4592ea52645653d2db2f6aa4256a1ac306f4d9165d96e479292348b97af5ae136548d75b89b4bd72d51ae2c8954be3aa523a54abead1365baf426e5e90c344852f6b8971cc7d274a52b63ac56782f56e4ba7ad52b4c58fc440ff2f6aa0e4bd9e27a5a53397946d747e2319)
(br 112
(br 94
(k 7 20 0x2be45e9e9b8649069b9788f12f6a90a4193d9ba4a8fa6ca9295764dd271214352b4f106295364acbd46b730ca79863b836ecfe4ce6356baa583e529171cca5b7a9e9b3786f1ec56b0d1e29401e9b50d245336aa8a9b3787e52cbc5709b37d3d3f24626cad37a3d765bc2f0fc9092b4f08f5292a16d3a5485f2f048a9ed551485495364a8f65493d6e1bd3f23c26cad3789e3191f2f1ed16d7)
(br 134
(br 136
(k 6 11 0x12295a3a648d5294c55d8a951cbc971492562ebf176294ad3794615b2f3d8a9242bb28c7f5b841ac6bb29e47a8cbf8b8ad61b5c4d98a4e897b5cc95295acf)
(br 150 (k 7 14 0x9eace2db4197a426797f690a3db45ba0d5244e2414645cbd715ac92d04589465fa83176b8d7b181c54a62a4ad7a384bb5ca32dd0625e3fa9eb72a48f25cbf5dd24a5a8e2d9222dc7b30ca322dae3f91e5f99f19) (br 73 (k 5 8 0x30ca7a4e4b8fe47adc4962e45d475352393afc9ea42cf) (br 66 (k 7 15 0x1866787759d2b13c7f5bcbc2a5ae515228e8bf5dc8c979631709197abea6a3a4bd17296cbab22f9d0aea453358a961fc8f45cbf9785fcbd2390e3ca6ad24bd4d58d1da4a33810b7b2a9a8ba3a48ac6568b75ddcc9192f2455f5352b5ba0e35d7f4ad636792fa3a2f57) (br 59 (br 178 (k 5 12 0x35d1757d4d149c695b524b2d4ae32f51c2aed75c547978fe83abe4ba0c97cad1d) (br 185 (k 5 10 0x67a9a2fcb728c8b97a2ed758cafa5e6796f1d16ebb) (br 192 (k 6 10 0x11717693a2eb8a56b733cb7a7eaf85f946d71fc8f9787f16f23cdebb4745da3a928a56e2c5864bd074759f49) (k 7 20 0x1ec54a4e3f976b736e97a56cf117b79672febe9f8b4b549d23465294c54854523a6bc5c7f23cc5b76bf9796345d31515074759f491274bd176b9491668e4bd5f25d064bc7f4fc8f25cbf5da568eee44fd2f45dae418bf5da568eeac5fabe4752b67e7497b3e9997757d4d51ccf17f234beae164891e4994671a32a4e94a62d26d24bd85496438f)))) (k 4 5 0x1251475b99ec508d36b4a2a6d2d5))))))
(k 8 17 0x1494c4c52faa48ca176a3a73174ad8b3d2b54d22e599172cd8b2d062adcbf0fecf4a85247916d8a4a93ab723c9741d662c29ea63650d5989724685f9ae67945a519e8d5058b4928a61481629aa0a32749a1ab558516297902c5a4a632d8bc742b4b3b2828d8b1717e4692a83ace93254fc6aa4a9691f25cd54fd2541d6719165516629e84aae4ad222a4cf44295b318e9175dc2de2e7f4fd1f16eaba3f070a4cb45dcf62e8fafc4b62ed71ae5fa7f230bb28d6f2f1364096e5f96256b3d8a4fd7747ccf0935962e45e5a8f986ad5364b21)))
(br 140 (k 5 9 0x14512d6b9872b14925ebd4b46797b116b9863245d97e6b9932f93ac70d) (br 142 (k 6 12 0x18a8b2cc33d6e5389b6baf4a08a164849f02a19c9a52f74d58cb32f6b4b1a58a7ac950458ab6b4aa331a486b99f415e8a3a7acf2be62cbe230d) (k 8 18 0x5764f2f059cbd5f2d249af74d9392f6192f49e5a0b4d262f2722ed7a3ce461d44325625f8d724eb69325eaed2b3245b69250ce65e2732fa6cc49792e5fa7e8399e0bdb698b2f6bac6a79874114f6b8d7648d74bcbf326632318a32945ae91a4e8a53167a26261df58d25e1735598d745c986a294262a632d051b5e9e5246b94e5fb268a98cf62e0b4db5aeb1aeeacd5496cc496a2e67b0c4bd176b9873d9581d572b730ca72fd6616e918b76793763da565e5ed719e53b0d7a0bd5bcbd4f25cbf33c26c8b29cb745d9e3fa9eb391760d465f8b899e5e91a54db4c597b5ca596d97b0e1b110aaaf298d7458eab2d4f62e598d747ccf5e98d2f4c34c53d95ca457ccf49d624c4935fa9725)))))))
(br 110
(br 131 (k 4 7 0x121a2b0cb953d2712e344c922d1e2f8ff1d) (br 83 (k 5 12 0x9599254cbc2f4c92a68a5c92f486624b63b170d58b96664a525ea5a5497292a1b27) (br 143 (k 4 7 0x4ad52e130c2748f25dc298c843864311) (br 75 (k 6 10 0x14f2fe21c6a98d485864fa784ddbc215116ad3cde28ea1afea7b0d6b47c5d3f03f91ea2c75254362f27) (br 147 (k 5 10 0x13ae12a4d1325390bd978a94e49d8ba470117b29494514a396a731d) (k 8 20 0x51a6c5f21e5a1178ea6c5f9093a5289d1118ec847f6185098721bb90d484a4ae6d109bb390e52af52b04dd9e9296901b2c5e8a2749c93a2f17e6214a5f0bf3154cbc618bbc84854e63aa288730c9b1376f58d2350e2e8f04ac5d2b3467228b174e9535f04eb0d1eafa8a0a28ff67e3b3e517162fa564ac8fbbb84c324288cc65f57050a7a4a96288c5e5a446a2284ad23c8728c4762e9b247310c52b53651962e190896c5d2b9c88ba4251a04954e8e1485534f0a2c5e725144d63b2f9694f514954e897a5a94a4ae154d1c2f5314d986ad8a50dec323a476ce8ba6c5dece95a8e5e30cfe1494462e95ce49d1c298aa6be0a93f8de4dc5c51cae9f37))))))
(br 112
(br 95
(k 7 14 0x153170a98b8cc22f111dd1f4392c0ee870cc3b92e2e45953830a91de2e8fdac5148b8b96654d7c52966166992b43ba1a59a94a943cbca79ae45c7710ac53250f2308b1de2e4b54586966909926f08ba8c672649fa15216294759c13c974465a429231710b3f12299c7daa9f)
(br 107
(br 159 (k 4 6 0x5ea2ea387717e5e632925e942c3) (br 75 (k 4 6 0x18c774d52122ca791687) (br 82 (k 6 10 0x55d2b45d2715c9796e9ba2e2f5392773e9385e91699cb539b79bc0a396952a2a572f869165f08d355418ba467f) (br 145 (k 6 15 0x416ae93e3cc7c5ca4ab6232bd4b5572450141496c344e95a4cc846aaa6ce13a54b55212b48f07e278be47d5d27c7cbc7f18a1bc7f6a862a1c86a6c7fb3888cf5672c5014862f4f) (k 8 20 0x56a1c3bab6deadc8bad6ad8a13bae66f0a15b92d2452149cdf8f087979877f146548fc21e5e274a95b9865f25e3798695916134714062e8f0deb590e5b8be7f28e458632dcc351c86242a2c5c6322eb74f07722d2b97b062de8e4ac8f1dd8613c909bd7f5bc80a3e2faf038a03174795b11ea3c5ede21b1751e9e23ad10ef0d2048b2a65fa116b0fc4b9792f4ae6e26f6b0de4b8b8a960d0e1dd879304393c7722d2b15a639783bacf2f1fc8f53d2b5b82f98d2b1dd862dcc78ee6f0fc909fc8f8be146190e5a490dbcde4783b91695d5d111bc8f2fddc9396b21b47a78fe43521b789690a4eb4496a73494d45e8ef21242a297b0d0ceabcac37a2e5e274a323cbf4d07f8ba4e2b290c5d77a7836a7aac8fe51a43175dede28a95a434f61886a7abd234ad0bd526429cc7454b565e354bf31)))))
(br 91 (br 82 (k 4 7 0x88a4a82c5c4bc9f9693b0d2a4bd) (br 75 (k 4 8 0xd159d350c5a78df1723c1ae2e9f49c6893f1f) (br 145 (k 5 10 0x22e6f1fc8ba3c2c529485018ba6f4f13a548a4a6e9b17a54a1c8307c6f1fecf2f) (k 8 20 0xaddbc5cc61abb67a4ab24a6a2a0a960912f63b494d54b50559adcbca2aba4e9535f2c6a2d5c2f4d18e8bd5164280827eb72f86d3cad906524cfaaf5b97a4b471a25e93517b1d486d33718a5697a23c5f4e9532715b1f2b680a6e93a3f7721a59d354ac9f4368a3457117b494d52b26e8fa7e5a9c88ca2280af50d4e862b450d2f92517c64877418bf2f90d3449c778689d1363ec84a93457a344bd5689d2a5ab31)))) (k 7 16 0x8520a912a5394c52d4a427f47a2c6525105429332120a2157a6a8d51f8ee43505d796330c5ea1c77ad8a1bb8bd2867e2f4d125ad5988990819693ad559888b5482b154b1710561869284319a2619fd6f29e4383b0bc7714d869f1873f03fa7b161dca14d90e6f8ba5c4946ad92225a243501414c959c5d3e8f29e629869f91f27))))
(br 128 (k 8 18 0xc32429693abd27c97a9e414bd448d730ca2414be4badc45c952cc319174396e4f9dd734e9515144f931436a225e776255f535234167225e9f9dd5708e8b4913f734884bd1d41693512d6c193eac8d15baaf4527ac4a9a91a0b3916e4fdcd0a13e95a8a8555eca1865ca631714ea89455bcbcbf091c5e72a29a2d78886b90e9d037a253ab727d7ad509f23c9b4ea42548bd1e64e12145c5ea223ca1d122fc7434b0c54c9d6e49d112e454a957ec9) (br 130 (k 8 17 0x1394a4795b95a285328cb0ca52a452946b904f97ea190c748c92f47e22111a2c5d72435ae8eb546ba3a35d1d6aaf4265124fd2e242b4aa29692da2a7e0e0be9f4793755d4557c96c1d6e9788925d3f41e3e27d3747c96a8aa1a52afa6eaba3f07b193709f1fe0f211379089f96c5c4b4bd5bcbe3a23e88a7d722debb916958dea3a465be2ebfa3c8ea8a4852d5169a4845ccb51d516472f22e83844dbd075b9fc4888c8fec3232b190cfdaed114e52454c7c4453e2472f5ba3f4526e5291f83d8d8623f595149d5c8509214297b0712b206923ea7a4ad425ecbc4893a90b3a2869f23cb742b1e5ec5c62afe3ac9) (k 8 19 0x1aeb727cb117ac33244857b1d112314ad5ba622dd319b886b0d2e4863a5c90d474950d23a9024c91a4bb1456ac453642bd6b9312e63f1111186c642632d2f5a24b4d19c8d1545394b6326488ea632f5148e89f4de8b5f25eafa8b5717a8692f95d3c61a8b4712f4f56f13597a7a58a7e622629b15f98936875b92e13f31b18a1cc497a787f29c9ea7d2f6184e6632f25cb15cc5c5148d096d5f1e45a5646a2e37a944dc8d54a329ccc4a4b1f239786f25e588a59e9471712f2b22e9e45c4f529a7ab3233fb5c2466229e3a27d7245d236bafc959454e6625992e5fc7e22d5))))))))
(br 110
(br 87 (br 128 (k 5 10 0x1274a411a588bd5b9576f52e5e30d3b48cab1752d57ab793c7416e99cbd57aa897c76eaa2a7edb) (br 134 (k 7 14 0x9b314a952cab23a959529c976b72229198649d9c385862b926a716e53923b78b76d957870ee5b9b653ccc709b75705ea72b78e986384bd5f65e384c3948526aaa1b0c913131d919634745a5132b4e48eca5b727091926bd2ae3a30d638895744455926912d29492ea5c756370c1c978c34ae4649a0f3f) (k 8 18 0x16b5eb8470a5e94a4c9c926b1093a3abd7091d2f5622a6e149c8c9391d4e4972a5c2ab0831dc592a6aa2567263d49159dab1a9ea52bd252d18eadc5a5494aa722ecbd49e3a384bd54d3f979275ed534fe5259c27dec5e9dd53918b768b0ca592e2c9552f4d18e91d9c9292ace12f5764ac628b730cab36dc2c8a461dcdb39dbc10c73b7a145bd6e7098a8ece455c954957a68966bb143544e1aaa4a62d2cbaa3aa192a62a4b3397895614a79869d93bd2adc58d6f890dba7decaca9e9dd445bac67f0b725c772cc955d457aa89ca567a2ccdb92916e10934a96245956c58f83aa82469768eadc93252c32c42154b2ed12215432dd4b2ecf294a4abd0c317a55c756ed116255a2e0f11))) (br 91 (k 8 16 0x3fc453b41c519335bd772f14e9797b1722e28d7a23e77271394b9763f8a32ee5e8f825a9ebb4eca305dd265e1fe46b98bb3252baba772725e1a247335dca0a3a6da3e4b97b27126a38394f4ed632c6a0d544e94923a853f93b4bc9c479624e92ebb8bb849da0242e4e23a972ee0e23a37c9c2f63a9891137aee2e19241d2d3322e8ea66a59472704aa8abd8e88570a0e10a92b862249e2ebb979071c28ea0e93aed1e9b0c95094b9daae37a9e2cc8d1a49d3fa3e1398ba5680a175714f4dc8fa4a76475432741c8ba2295c7d2e4344be2286894cb5118ea54a69c3751364b93a15988a5a7d4752b5529296aaf451178e9d486c942552588c7d76c3040a8c83a5e228588ea7650c9e2eb9) (k 8 15 0x2b8de9fa5e38526a32ad33157272ecab957398979dd174fd76c3156444931263ba8dc25c93f618c3314b908f59888a3d86e14042ae9cacc9cb0dc33f0de3198658956bb8b830e2e435b74922e6d9dc9fcec47586a193a5c3842ccbb70957174bc7c17a525929daaf2f708a2b24abd564623d3f14564cbe1630c85284bd42e3a276589571d42c9123a9497ac38092754ca324e61a3d9f5fc51976a9cbc22d567f15770cfe0e51493976c32445bd392aab1a7256a5c409927f9f8b1a73492149ecec10eaa64ac645af64e0575e986408bb4925e9ee3c2de61d665f2d27a61d5d76e10c7a768f1c2619fe4e15b50ce6d58fe5dc9e5f1d01bedebb70ac69dc462ea7)))
(br 128
(br 134 (k 8 19 0x1234e428dae48c56b6d4b578c95d8aaa4adb324a950e672f05eabdb653836d5e45976bd6b851b5d925fd5c2d46b95e5b9a30b5e89cac30b9493b25e9db5d292fd92293552ab6161497d94aab2ab2a5464d145ea149eaa2a2dd4555456185eadd93438ec9c5c4c94770acaa92b2aaaa285d9533342c5a485a493ba2c9c938b56ba174b979494a4a9a9f2fbaad62ab7d0771a4a1649b65edc458d96ae13246b0a852549994b97d5545a693b555515149dad34d92a72ff17a1525aaf5ae2acbb15aa71ff451ff3124ed72fd933f123123b7d3c919ff57123b7a732f578971545697aca9a44ee46499feaf35d454c67ecf) (br 146 (k 7 16 0x6d98693ac47f986c90d7978d79fa6e5b899a775749c8c95251a9c2157651adc5493b3ba6edb0992a5195d96ed724ec37f84bdae619277faec2ec956b9b68b28d3f8b8af28cff45c9da7aa5c9e1652c7fa16af67af422e53bfd271b6b724e4bd76d730c915ea7445c8b5888ba16994657a0ee4593f28d7a42bfccf2ae9d97a9fc5d92b5) (k 8 19 0x6792aba987291b661ac494957193614c6ca23264e54914a9274a6aa4cca30a32ed953e9194a6da24644d5e63651692ec89466ca94a142336d535296ba6e5b92967ac626c67add512db197f98698d544a51948a565abd19ea9a7685a2eb58c9ab87530cb124698922d4a52a4a32bd96ad43fcb59493b4510aa28b313b93c5d6a4ed734b53a13b9394699a96b52ec2bcbbb2a149ba668b93393aa3555e85da66d70ee2d5555e8bd22d93272965eb3c47a9e5d99f17a192724eb2cdd454ccb6a172d24e5bd4f2bccf5e917b9a5b43ba937286bb52cbf45ed60855e92a1fc8db695a2f45b5babca30b5649a22d5862dcaf16ed704123d4e5b946c915ec35e8af3fcbf56c9c5e96624ebd4aa96a295abb18f5e95e36e5a9dcce5e42c52e56a7a462f4ad99bfca5b3c5b83a92a42dbd5e255455da9656cbc5dc5e9b1d)))
(br 112
(br 134
(br 98 (k 7 16 0xb6453ca22b493249d07162afb1a442ae77495072552e9389d99e88a46812c493a4d5e2bd275b93a264934fd46d71255f9fe2aeaf679256b8af5b9195a50b93cac52e5e2bd298394993c7438838a35414b5120c9295a492c8906928b2ad0ab3b92fab92e9386710291a5d277f87fa05ae256ff15f2f49c28c1b55e5e939dd6ebb) (br 74 (br 147 (k 7 14 0xd758d1d21697d5c7fd94264b185923264b19792b2c4997f86f25c8d4658623a3b4ad6eaf1865b97e2dc8d1e51957cec55e16c196e5257355e467fa769316e499867f8a7274c31bcaf2deee2dc9d2a50a20c8b25d627704e8f2c9474ad22d4e8389322dae1948d06439106794655e2bcd76192f53cff2bd6e296c946546bd) (k 8 20 0x9713b4ac4bc8caacceaed708d504a0e5c792eb295566657a962be1617b332bd6b9194d6257f515255ae56ff057aaea5d068692a52157a0a52af918a0bfca0a535316e3f95f2333e670709d2774b5185748544b321cad35510a99083576ab190dc8f1227910656aa52911a33885128b1a197e54a53871125489ab29635757857a225e8ee730e65eedd9323a56a142359256aa47fd2e672f17a2fcff33c649dcd721707b78cf22c6ba8c7a136589dd63554af2af2b2b5522bcc32fcd72b491428ff35d07a5857b5c57ab52f3f)) (br 146 (k 7 14 0x4d064dbd434b512451c424ebb15e834488933d922ec9138a3429d12388f24b502588baaecc9514a4cb51a65256488a32a50733d9255127959275d9226d0bd63592cc9327d0bb35e92548f21c51a8509325eca155234aa8897a5048a42de44997a42e651222592ad) (br 66 (k 7 13 0x49c54b5c8306f538817fa22bb1491e8a31d0bea498930d4e29c5d1a50620e5b8f497a0f8d0a31d244448f34538893d54d72ab2b12f4fd27198ae58aecca46469224fabd09a2ed1d47936418e28d0835552d448a70d271948b220d52ad) (k 8 16 0x5fa3420c9da5aeec6a247d0912a55e7f9ae538fabd10653ab459037abd76489922fc9b20cc92eeea17641dd77a324832a89733e5a12e35ae6b29dcb2a872d12f3b4453a4b51117664a34da56c8329cfa2aa418aaaf116579235db5c3fc9b27576b741c4e95e2ac9c0e654b5d2b578d72dd761543d93e9449eaa152af49dae6487f8deb596f2f1ff4d25e46c8d415de54938e65786bdcc6b12d97d9577755e8c922296acaa72f2d48b37f19e831c55a650ee2749a53854a343251a892a94917c83134da388b220c7faecc90bb3ba963249125cd24665a88a74ca134b7a864665a89131539561fe55a163da25520d6894d898a9cb74e8af41d1a65127448891dc7b1a4a91e48d3289446922389557a324648a7cca24831c55b45)))))
(br 142 (k 8 16 0x4ccbb2bcbd15e99916cf2fc5da66d70a5a72c52f55e18aaf35c5e8fab75da672f0b91729c912c51266199ead2f54b139a1aa6a793916e4f2ce6ea5ded5e2b42de6e57aa74b4b84dd274b518bba96a999eaf22ca3b184e97a95164711f5852b4b92ee6d8fb3d27ab2b164f070aea72a9abc33e7a98d2d238397e2862bc9783a9b4b59dae2542be0f3d2b4b920ec51659ece64f0b27212b2f314b92b4a1d55754f49ece64e03a91a89a49725698b2f4e57717) (br 94 (br 150 (k 6 13 0x5555e565ae9dcbc97a7e9dbfc0af33d5d371ddfe3fd6e94a831f097a52af6bc2c3feaa92a7b1115a489ae14e88bfcd70de2e9063cadd762b54717) (k 8 17 0x4fd6b1764fcbb2deaf1747c6bc2c57a3e9f8db14e6bc2cada9ea4c8e4e42cdb2dd55a59530712b1125e4fdfea0a223fe169b93f4ec419925684bed66f12cff30d76a78ba3e25e6d9fe85c9d332164994b2a51ea3838a724c9fa4e49a2d3318697a8288aedae09b8ba22bb2225465e7fa8d6e2b4565954fe5e4ed3f7fc65411552b4d7978a952e83071524a8914ad12cca928cc2c1e46544a7a5692b1157c9435cbb5564e8fa7e35e168884ad5e7f9aed0a7e58a7b192330b4464b4d0ca41d174455b42d125688cbfcae987174450bd08952ec5d9c5491a4ad2a47fa829ba5e85a2e8394e2ed6e891124a95ab68944be4e9f976518e6f215b1742d11a88bca9264a553115e9fa3f19252959c432aaa46a5264ab67b45)) (br 98 (k 8 16 0x4ac5a89ce34bb2463246b5a9d20e4e91a7f97688db485a2256549464b6aec834ad1b2519dbcb224e44992849b6ab49395758cbb8b9fe3fe325b46bd5d658392719793977170f2449729cc1c7fc664b5d22e8391113539b6aba565391255a41d17179466ae57929a4d7488db447e8297a2246a7494a72ada2d541771f4fe32b68ad1fe2ed7397a7f19928b9ae56d6446bc64939ae4b8c6b5c96162ab2588d3491a762fc92aaf2723e55d5eb3b3cd78589cd5d491771f4ee2e2ca56a72af22f5732292c7e0e4a499165aace6233d09e3ca562bd2b2ed662b4da3b9b65944bd375d59d5964ab6d6445967691766bae435d7697a97298892b4fc55eb22ff166bcbd3b8c89735e16155ab95a9715aaaade979af3f1022cca37f8ee5f9ae5baee2f2d) (k 8 14 0x1ae9da861492e5b1b694bacd559b5fe5f1904babb55246af172aec2a624c69a4c4a94f6161a5291ae25d9e4dd4d7f94b32d554512f50d2baae153d888b49520bbb95cab2516ab5705ccfeb2cfb0eaba9f2f4f62ead08d4b54d978a6ab33b93a7e4e53f5346495e36a9a96c7dfe276ff15ea5cbc9c9931f0b152d513e91a9e8b9a6c9e164fc19ccd1f23eb5c2c57a3ea4cbe0e159b29f4214b19392f5d2e2b29af3d2aa489ae9fcb62e2ec4e5664a9529717737276a6c9c30dae6792e266cf9b92d0bba9ccd4d514bccedfe554c98fc44a28af24d1fa989119f1f18667abe824dd3d4ce221226199eaf47e5f0708fa5e53d5d0708124eae97b5d5e41cff4b94647d3b0a9ac992594b14f6724d1662bd168f2766393c2c9392747d112175e55d8f5ccb9a4ca1a7a9bc451fbd9221775996c5d5b25)))))
(k 8 18 0x1ed0b30c8d2ac46a171d2dc08d4bd6e7d8e9574cc5d946b742ccf6b88e95a474652eb3c428b2474eab7578af15e99c75fec528a5146b99f6d9e9596949ed15558eaf44c8d733d7a2dccf4696d51622315552d5398e82eb147d214619b667a34a2af46ba72b52689393a4d879428caa2af45b9568eb1426d7ab523a95a3495b3c26511628fa4690a2157a5ae442dcbb35dfe2bdb6146b718c8d42d7a67dfcbe4745da6c9717ad7049c2d1d5eabc2f55ecf11142a8ac3418b52144a56a4a47942a8abd09dca4515a98a9cc7433e52475128d38c34628cf4688d316821ff45214595ff552d57b19)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, false), (135, false), (126, false), (108, false), (132, false), (138, false), (105, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1.main
