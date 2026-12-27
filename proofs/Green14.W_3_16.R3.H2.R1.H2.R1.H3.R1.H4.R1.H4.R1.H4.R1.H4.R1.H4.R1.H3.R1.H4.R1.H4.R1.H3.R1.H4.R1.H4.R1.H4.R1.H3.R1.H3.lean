import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14: W(3,16) upper bound, innermost unequal pair (116, 123).
The search uses zero-based cells and only reflects the interval [116,121].
A zero bit marks a leaf; a one and eight pivot bits precede the red and blue
subtrees, least significant bit first. The kernel checks both branches and
three automatic splits at the leaves. The red rule combines the differences
before masking; the lanes are 480 bits apart.

New trees; checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on Michael Siebert's
lane-parallel propagation for Green14.W_3_15.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def laneWidth : Nat := 480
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
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ laneWidth) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => rw [show 480 * 2 ^ 0 = laneWidth from rfl, tiles]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ laneWidth) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_lane {N : Nat} (hN : N ≤ 239) : low N < 2 ^ laneWidth := by
  change (1 <<< N) - 1 < 2 ^ laneWidth
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 239 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 239 < 2 ^ laneWidth := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 239) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_lane hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 239) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 239) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 239) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (_M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r d2))
                   (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d2)) d))
          (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 241)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := rawR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := rawR_at hN hj (by omega) (by omega) hmr hb1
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 239) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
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
lemma st15_need {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 239) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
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
lemma need_right {N : Nat} (hN : N ≤ 239) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 239) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 241) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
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
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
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
  have hp560 : p < 2 ^ laneWidth := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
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
    · rw [show 480 * j + x - k = 480 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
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
lemma maskE_lt : maskE e < 2 ^ laneWidth :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_lane (by decide))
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
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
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
lemma advance_sound {N g j : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 239) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 239) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 239)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 239)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 239) + tiles n (Nat.shiftLeft 1 239) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 239)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 239) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 239) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 239)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 239)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 239) := by
      have : 1 ≤ Nat.shiftLeft 1 239 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 239)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 239 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [show 480 * 2 ^ 0 = laneWidth from rfl, tiles, shl_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 239), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 239, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 239 + (tiles n 1).shiftLeft 239 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 239 + (tiles n 1).shiftLeft 239 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢
        omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 239 →
    (Bit (Nat.sub (Nat.shiftLeft h 239) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 239) 1 = low 239 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 239 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 239 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 239 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 239 ≤ tiles n 1 * 2 ^ 239 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 239) h =
        Nat.sub (Nat.shiftLeft h1 239) h1 + Nat.sub (Nat.shiftLeft h2 239) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 239 = Nat.shiftLeft h1 239 + Nat.shiftLeft h2 239 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 239), ← Nat.mul_assoc,
            ← shl_eq h1 239, ← shl_eq h2 239]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 239) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 239) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 239) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 239) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 239) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 239) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 239) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 239) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 239) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 239) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 239) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_lane hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_lane hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 239) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} :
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
      let p := Nat.land (Nat.shiftRight code 1) 255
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
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 239) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx256, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx256 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_lane hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 116 238 (0x400090000000000000000000000000000, 0x15c764004000000000000000000000000) :=
  (br 101
(br 102
(br 138
(br 104
(br 84
(k 8 11 0x2674507db4cd459e9aa293713f33aac844c92fb394d5082ecdeab5107dbc84dd3e2654d2cd9c27e6e13e65a6a86a226e7527c43c9f09fa6de4caa121e2ea7f4f84cde41c8939d3a9f6831314d89ac644d1ba39414461e26489d34a0c3ca8a9b1dbc935175a3d4433347476ea27d3341c292f4dd3b243332823133384d4eab1f0a2de5325a69a53c1952649cff4d26eb1ad29687fa6db6232b0c7b885598e7d4f8c73a82aa246d13e7d09b20c4f9f58e752a6554aa5b4da3e8a999c9baa7633ae249223a1feeb3710f5ba3c49aacba1e43ea7c0927f3ea0ccc87d1b4de1cd4e6646f1565d3f96454ce607720c6351639d5322e3450ab31d37b8d1ca7caca3ac66649998f6995d4c95875b897d5d4753e90fb6d2e2331)
(br 76
(br 149
(k 7 12 0x59e9a22cd349eab212a631d27aa9111a663d4edb3128a1d58e0fb1f43ce643cf234ca5d4c96c445b9562a72d534faaac9cff610f21fcfa11727aa818f53a5a8b9916e559e66234c8b9084cea631b61a5cc434cff4d88de45ad1ba2a9a2f2c0d4eab1923e87845c9d0f34d1e21e791cc3e87dcc8534867db196155e5a27da67f558932fc3fcb58f69)
(k 8 13 0x133b4d1454e5f6125e5e5559bd4499a6f2113e2a6b4cb44765e96d449690f3eb0b41b3c4c13555a8ac24b49dc861e2d293aa741169c2d441175329d54ea54c2acfe3ede4870c73f94d3f1f26e639513b88ed4443d5679bc887d8cd30a3b1e26879dc8fa1f11cc842e8ec720c5598e9f1622227d55c3ed242c85a0c5b9075a68e9f25ea29561f54569c3e422673723c58b1e2e22c58d1c23c732aec62ad576668e830d62f86b2a83faae229fa9cc424ec6505471553e0b2296624fd8c606825b56998d1c20caa3ad56a719))
(k 8 13 0x888d4fe9f099c44ff2b2230f559e4a0849aa85d0ca9fba82accb99199559e69b192aa0ff374d5334f9338ec249993327699d563e2a6831a6a70da4acba20c23d1fa3a566738a4c388732db1b5f9d6324848da66879cc89a3654e660d6aac1c4797139cc546bf44a9499a2643ca8d563e242a8a7c28ea3559b89b91e4998955083a3eff4f91e750a322ce24d6c22569f23e9599e9a7d024cc5be267558f91f4ad1e0db1f41dfe89043c9f3ec4c3ec7c534fb2bb081d73a49989e6d22674d00fe75baced33aac7e121353ca7c4ad1e4ae3e25745ce96925e9da6695e76aa7112b1436d3689311e830f29f10e479a11b52623d072b32d3632b1)))
(br 140
(k 8 13 0x163271065dcbc589771f09cd3dfe51cb1aee3f3b23e47cbb4e9ab3314793899153ab85993a857e2af1b9781ab31516d61669ab0c9e9e1274cea76b2a649e8b4d30a9ad8499c6e3f2b0832d8da538b74c89cdc6662ec5d95999b041771f12582a5274b10a74cd4a1bc273799dbfd325909baa7338384593a9906558b06ae23f3b23f41a6a26421d46089aa506a126c2a6811f6d3aee582892ae248fe09b399986f8df426db4d0b12edfe479573936a866a9f061558bb1853a4854a1b4aadc44ec85621562dd3a4254a26a42e43474ad626713247d3a6756283388ab2ec30b5348576992125da943fca545ac4b223699162534995db0251f3206d338b313146ff9ca2c16576aa8591b6730906d2738746d3229f7199cac46c8d95353e27394acce139424dab14189c9b53e4cc6d5dcd542c7)
(br 152
(k 8 13 0x5653952b0443ed29cac44c96911f3958a2c2aca52c672054ceb69a3a722c4b4cb6578548532c72725d8991e447ce6560db3903fcacb22acda99135559e53e117995441651a1358536ce4544b24e4a8e144d97e95e64da996382232b469fc1172b4692b36a4d52a11171ab2131d392c8ab45cf21168b83922d8f395093506d63a4245cf21bd472cce5621fc6d0b2664db1730a5ad61564b49139ce165ac71763f9a7214c8991fcb123e3f97e75226a9a3c3f8739991723d473728e9a93504fcb6672b3faac1327519eea28f7512b3f8b5cacea994e65ac7549f40e32b133214584cceac1548518ba9833339aa66e2ea9f13f2145c549161b5214c8abad28bb0cad1e1b4b4a2c4596d99aa499aae2c4da54c5daa89)
(k 7 9 0x53cbf05fc9c6f450b29a9fc264a73c8fe5147f4592b21f139aa7c9a9470b3854d6a62a73908a22cb3714d62622c4e70a9995b1c1660e0a2966b29ca2e562a2ac9338493942626959658e24c1bcfe1bd27132664e60f1718e13a4b0ca31d1a939ccad5355))))
(br 133
(br 104
(br 82
(k 8 14 0x13244d044b6a60eaa963cc5092622b32d21f319d895b1e9a1d48908fb1d0d46cea44aa68237ca9c9c638bf24a98b7ea73325a27d55a8cdc378999cd4e106a94f97f3b21e46cea24e87a36755491b44d0766530a35f851afc425be73a98a334c51cb434d47278692547c3bd0c2b50f92a1aa324c4490d54a7e3626492c2449aa58f871a615a9312536a0c125529f8d892c6e1e25a56a0492c6d0d5192b27c87a8c3a93e9363d6c434b1b1e424dcc78483ad8c5e5474713ead037d768e2ba854fac63719093338425266d56838c8490c6436a649a2a43687328cd68305f36ab6a24acad43cc2ab)
(br 131
(k 5 7 0x2ac34d57311029b87914790d441fd5ad355ccc518bf0b125a7e6627c13d574fa8e771b)
(br 152
(k 8 12 0x1576715a2a499a3d4cd3054a0c9f6fda428f5344a8c4c89354895a8f6958b1c699be1a6b186869a342ea9aa91be69a655614651c58d8e328d29aa928e589269963c842567f27ca32b5020d356d444987f95d1e1a126a90a149cac3c9522fa7d8e64c2dd4cd328e2655a959b5572715a1fcdf3992d9b87910656ddc20ece9593e430a6d665a34f1a24b6754ea25913e03936ab526b155854d7cdf14d2c8eabf0d62fa7d8f330b16384ca044c953470f24c8a1256b3b32991c825ab7b325992a34a930d65570f)
(k 7 12 0x4dc6998f2d28292c3c24d4224d5207f49c2424a8c985271b568ad15a95d644693249d213fd1cbc8a92124264ea1338614183fa651907f30c255a935585588ca4e36ad1271572149cac46e3347588849fc5085698439acaac54b1cf74d1255187f28c96a13339b89f47d5b8d896d1c93cdc879265353e92c6d6289))))
(br 134
(k 8 13 0x26451e4a54834cc7a09c63220c8caed3250d41b4a95072762a2df1f763a18929522eca74cd4563a3cc428e625142157e5f55b515285da5cb117663a94f2063dfd7637cbf3117656a5c3a95a5d8df3b82eea27563a953258d2b15a2d343a3a5cc48b2a51893a851ea2df4c969624a3dd4fa1476fd1458ceaa356cc5532d156568aca8f851322657761049a66a228ea2d6eb2ad4b80d3bcd664b3b24a24dbe24c41aad33470a8afed60bb63a5699b0d154a10a928a324a6d56d44a894a27d62790931fcbfb5947069e3526ad6faa42b22b6d75115a2b4ef47cc85d96bb1d44f61e4a2dae569998c9c264752a46f9dd5a5d8a8a82a928645cdfa289f2a682adad9455045d92524abb2cd64a918530c64282a39dd0618f1f18e36afd76061ac849de6a26d56a654a147372b22a69faba8a0ce8b89ebf2c2aca329f51cee0f1b)
(br 99
(k 8 12 0x14d24e53612b0c7c52cac2c4848f699099a8a12a1a68b2a644c89350aed2e1030910279162591539c854e37394249a24c29aeea22b621ca73942562a152c94165325089351d621769d3d89d4b88f849ac5426d26626779ae85da7379849644968e166f24ac4ed1d33aaa3f2152c64133639084caac268c23aa944ad4a519324ac879b526b1389391e424d561032d2f296c85769912612b36da5214c9831272b9cac44ca420754cdac58d365a49eea2fb2b9caa4fa024e5699b1c9c3ccccb19273cd144ae4e2ecdfa9867c3899caec739026d4e721be4ce641b57f1793d454331)
(br 139
(k 8 11 0x2944493952a8c3aa1e19d262333943d4ab110f2254a5a6320d5589f48998aec878975184b9bd5912631b89373544e487d664b1b2c93721ed515156424ef33992c6cdaad0ad24319a28505129c9395290721f5b03796512c1acc96361825692652c653a9f1454e44ea135b2730756899a1e7304b9d48956b5662a928a9c92d2668490720f59a298541e73555695526f510bbc6d37a8de41822b5123061f1ba191b9bd6428d5a49829a9450d5ac15dce64a44ca2939a9c9c1d672a2b7c0378e4eb39518a344b044f867879455b5be69849ea296a2414c449dc720ee8969aa41bf991c9a73951ab44b532509330f636a645fa1f3956893a67512673711f90a675344aee6281)
(k 8 12 0xabc9498a4ad324a989695353169ccc164a19cac21322f3539983fa66c2819895918339156305037992c9c27331159262596f33940ab68a274ab1313053281b0c3c28489939395161e1aaa2c9c6a8ada2c3c53c9f1fc73a99aa07f40ab68b3398aa4272a360826ce420e7f26a6556029aecab40a640ce39132b155aa4fa3041fcbb4c982814481ad82589949d95757e862b343878930c1998c1a1d66e206560d668e8908d2caac51889529764e531295562a69f12754cd6ab109a990951a258281928c12c429abca94c220ea699562183595048f963a1d35131b2ac5063e608a729b0932a763321)))))
(br 143
(br 68
(br 144
(k 8 15 0x46c674c14956353236296a62945e6a6b133cac588b75293a8313219d4a125cca642c74d8ca95fe29499ac6fb16da6d4e3617499133194eaec21e98a65255b805d1cc7b9d50c7faa72fb4a64a984aea699b5cc44bd4b255da0406d40a0c1cc8160caea613337d82839b92b2370f09d46e1f891fe58d2ba988d2deb1986374da4aa458e362d2b1a98d312d999a67324eff163a6c6e564ed4346e1ed1296a9840d4e6610f34d1e0995dc653b692b2aab06862a72743cd316f58e329d2c693a9630eb1ced4b69bfe9a21f43127a5824d82bba192799cdc69bfc51d625bc84dec49ef34760898a04a6bfd7753928a0a66c3d345055960963a6c648396758e9ad115f5bd8218359a38afaceb7aed1a28ec1a9c96369f)
(br 104
(k 7 10 0x9f4744ad7b3f92bb4cb43fc9f3f8ffb4858d1cb48fe9fa98a6da4ff15330cfe57c3fa66d36195c9c5b89b15b58a7c56e82959b6f71b14d9595525a84c766e292accae3733292b384b4aada6568fb089ad855950446d26370f)
(k 8 14 0x8cc6c15a8198a360db19a6881b0803f56cc503533fd4d1350b73140d86d3270a0a9b69b08b0a066229a61199a6ac369a4cb45063606d8ca62995064e99814fa9cc5032743ed258440cc4878619987fd34a0a9f61b4d265a2c2506d34904c6a769b087f951a9e364b2724a1bc249b4a8b1b25bdc6ca0a4e27541b4c3c9293a12cd9d4e37339aa7c36897d26d226234cdfa4da65a2929d13a6aa7caa8ad988baaec21d7645ab6928199c5c84ad222ea9b56824cd1b505699a9334ac99d0441a9a54e6687cd6aa4dd0f2671729a99cac2d295dae4e12db5cae6753988a9a6f6352caddec4dc2055b536f854eb6d3bd849153a3a3a2055adfb4cb437eb641c95ac75b2dc6c279a62eaa6cb4ca0ff53b69534f8298ff53568a9da49baa775aa8a9a366aa9b2d95ccca69892df4d06131ab53a535098dc3e92a9)))
(br 152
(br 144
(k 8 11 0x5d8c2a514dc298daaa3469ac65ad63c69852a76d516f2990b7a8a8b4cac44650a2ab2b29c33ac4588a8aac69aa2a7ac9651a0d34794f4d07f4d91e6d548acaf27f2c669c3c37a7d32d120e31c6d102ab4c8ab29441a6526538674644ccaca395323cc795a2d6271053d64b22ec27d56d30ab3f8ab2ec8654cb4cac97968ab69d953223c626925bd7da6ab219c99bc899b29fd5217c6d0da31e5a1b5a69917dd48bcb12594caa5627d)
(br 135
(k 7 10 0x55c4d4f2269b2c615747898c70ac9e54e514feab99b4451ed25355231c68953699dcd45a42ad5a0daab23d6249688d112d3f962ab5155250489ac69b11a47b458f490a4cccb23c855c44814c87f1e4b1a22b4a641fd322c4f361099b0d15a2106b10710da7d3c86d4ca4d8e0da7f1f449b1cd5515532b)
(k 8 13 0x54c54d5aa9069ab6ce2b6a695b44409a62a456b45bf6922e2b65627d2b102ad68d1458e924762651cacd8ea65355361c2c5a36395b1c2b55227c6895aa98982b55263947179634fead68e64a388bc6d0468b4ea62c6c714d5aea62f22d66db1d4cfe24c5fed76363e34bcaca09369de6c34514f13379a98c71165d840a2ca941d4ed60d1589e463502635a299b0da657270a95f84084c9fd56ad475a218329d8c4c952bf46458d3e0813fd8c69e355ad1a98a9ab42b6a31d1a237d53558b82b4d158dd5510a55f87d2b5a21f437ab55363a48326c7b076588ad7531a66381a69956ad6810ad3f8ab69b4456aa6a78d2a65a56d5f6925f69b2d2eea6d165733)))
(br 96
(k 7 10 0x2a6a74f9025454a1629f0a9a7d768184c8449c2168b1b9595324c288722a6bb2ca944c8e2b114a38a764226b1b5149accc1fd324289958c84999274ce5622c8510ab128aaaab2a6a7642654fc6499ab246e321263a8934093b795495923646e671910226636c6e328b2da1168151449d06f2a99590908b549594088b8ccce2ead)
(br 131
(k 7 11 0x12541b4d4b2a60fe53b45a72b08695956cd461cae8a908b19539aa57491a29a85e6a74995d14526572158c6c9a8acc345ec9fb1d267621a7f27ca71454f855d2453d15a6d10e6c395c3c1fda22b44fc843f9161fd3ed1b1813b352a74956aa4a2b442c6d52c7534fc86aa2b34529eaccd41a67f29da204ea0d5b4554d261e1529aa435515390ab21fe8ad12a654f0246e42165d387f276b2ada2d265733)
(br 82
(br 104
(k 7 10 0x84a2c56b7ca2a42d315622c73aa87395ccc42c3c1b58e398b498e1856995aacce4f854b1cea1d40c31b8c9334510a45ccc1bc8499e866d56a4c1cd1e4b50e0e68f5493315b58e374524f6910a51e9b218c88529b6310a45ab4b4a42638c799d5447c3e12b1)
(k 8 15 0x5d985ac98584854d335d9844790eb1a4b1c5d86157658966922ec524c34d84c845d91b4ce561322c69a59908a6c849994d909653e1163c962424e7532428da4c95ccd8f190bb45884aa2bb0da9aa92b14f83393f79544aca120f249c6c3cccd09bc8929271b42533a8aec8ca1221e731512ca2c32c2692b163a8454c40da446e926110317458309495892436a92652053ead2a25671a56454ef351939432ae5a565415261e54d432a66f8636f22a6ff53a0c6e8a2f341054cca79a0941ace346386d31d57512b224b7931ea32718f2d18dacc3c548b1a5ebb4c8bdac6995544cd063321c2959545452924ae8231ea25e42a699a0d671a24cdf1a62eea65492741a2c6c92ac246d61a298e2ed61195a2ab6932d0a9a08699266112ba2a5a9dac856ac32da4c3eb60ea41841d4c40d0d7699087a4d8e712321b48b4cab6d30d))
(br 75
(k 8 13 0x10f164ab29cbb049b1d76a10fe21e3469a6549aa469893c3516153849fc14d36e364e5343694d32e3666936889354ab456832902bb1a234e1aa4ab4b22b45595a4994ed14c8534ca56a4c909fd5215653b4420576a109b8687f24da2a908b8695928b496887f0da9354ab47365032aa61a132ab2a49329da2106a6a4ca7102868935358ebb5083fa7c349330d1320abac9327f2c842a4c7f34b445255335496c34fea956d444640fb3349d6ed14c94126c3eb4552344a9152635a31b037d2552d5222126d20934c8a1a4da327c6c355a7507d19432d55521542a70a650f20ca5d445529b86845d2132aec34a7c41a66c78c87121a9905f3a89ae34d29f26a0fb59868264fb59a4aa55a9d)
(k 7 11 0x11d4ada2ab0598c8592ada2991091a35155a844f91d4ada2a90614f899d25524ccff1949984dd4e12ab68ab42326109633b45563453211d68d45422568eb4552292a92f2958ab07265a1b455a932324847d4c94256aec424ada485250932b1c2cc864a27c8489354d638db1d218c8212933289355ab44851b55cada2b1)))))))
(br 153
(br 104
(br 88
(k 8 13 0xab89a36ad29f2b084d366e43c4264a9f53636891be51cfe37d0f3990f0b3c3ce63fd1c9321e0d3879dc2fa993e84bb79fe8e2b5266d5582fa0c3c9472fa7d2b0ab28c3ca5a83b5c3d8f310735390f2de7f55897869aae1e772a63b8e645a9ca28df9b85be2625b4d567f0fe5584b8da7e8e43c4fc6c524faab9a91b5bc1c52519a289f13edf9b84191956a1e770853b885124ea1dc8332a7e364ad0f27d8ea5)
(k 8 13 0xc745c56bec63c4c639132b0c2a2aba5c553aaa2e8d8a8d5469aa284dc427ee25463b1b92846dbead475f61595a6aa446f32746e575b151ac9550aba1dc612186365e455ab42e2618d98e9f89884c7484ab5f646c1f4a136d94549848da26574d01fd32ad4091d1d4e60f24ac878d52d5644c4193e95c9d8f310bf95896c3c444aac660e65a28bf226df2261137941cfe65256739b87f07756a5c099699fd5a1fd3f070b49fc83967989e53218479469654bc3d56a7))
(br 152
(k 8 13 0x43c1129f6aa6f1304c9843fac53e16517f8d40c9ea621f6512745df41f4434f8a961da6058d3efb2745da4225532d6a8b4ad7270932055a54c3e8b2b1be2ec87a9cb10bf95a2ca93985d9bcbf2229f15a44aa5aa22442afc42ab45f93e43aed0317137529322f2c123499539372acaab5562132810e645a9c256d545ac4e2164698a725abbb2a6439aa4968a922ce60733926483a7d560b28b6aac4fa182a92565fa2c495768107fa8a5a204a927d833744c84558ab4c90f1d54a256418ea993e8791b4bf0daa95092112b4c9f458e56a15d913226879dc87d3c2c76b87cac33b39b887190c6562c7)
(br 140
(k 7 14 0x1a660d145f9bf370ad35a745f945166aa56d425145db5456a5e9d8b858a745293a13a8dbed12bb0b18da0e5990a2c5f424c9d226375955642224ab2766a294a11718dd0c8dcd46a93b17bb89d286525aa89b497755c2735f55e36aa91b50cac5268a6a8ad14911335569ad3b17ad88d8ad5553b3514f166f23549daac860e9f038d553a15b329429d4b89d0428f2a14fac4554b8abb792c89350aed4ac7)
(br 146
(k 8 12 0x8129e5fb549c849912ad2857f1b17e838448a5af97ebb8d9076a82c8bf44aed032107918283ac55604d56a4c83ac45e766898d8265ab4d0b1b98b1608b2de464ee3593174d44c6c559aa3544e5478d9f563079085da045d8991e69a8394944b545e64e96cdc21ca98c25f5d93908b89d256233ebbd65131b95a7c1854a534fa294a8d3542256990f2084dc6f22cd654930a942565fde54a5469aa15d90929e95887139426e290a929332a9562c7)
(k 8 13 0x11345c236a9a0941515352a49aa06d20899ac6c44da42a489b3cb6b32b20e1a4b114d849529d8986ada4276b29a89a9029d9cc1e2e31aa914593854d161f590c14eaa6116c1182bb21e38a750222c930d587a7553399589d18f092722a5814e69b2b2568bc1d435509f10f6393f4d8994d5142c54b1b9580be8354a742726a9fc8b4fac60e09f1dd3a9709f0faa94eda41843e8a126e7d3da75534d2361454ec3cf609f69a366d22d4b2b1161aa8b8a38da7c8da2d621aa3ea7c6f93f171163daaa0f621ddd4b4d4fa50aa53b0756855d2f535772122e5463658d552c69f90c1c274b4d555a354a6c3c46c9d3569a356d2ad549075341feeaa686b1fc6956a74a6c6c42569b88fed54fc4c8d91b21f43968879f55322ed5b49072374d90cad1349)))))
(br 93
(br 173
(br 134
(k 7 11 0x11709f8bdbcb4a932f1fe4f8b4cbc22d4aff22e92a7cf23fd5d04ed0d3f1725e7fbee3216395dfc576c6a987ba1cbc959433da7c58cf6ff4cc9c12eae151b0a32a12653e54e5e28c25d5c4c95d8ca932f125368f25063224a59a4a7d4b1b31ebc8ad284b107d97a7449636969669228298e3c586b29d1365053b793c8452865b2377924e20e5656a75330f)
(k 8 13 0x1191ff27157449422f289112a355e4b1b043eaa98a2418e36a14c94e46c69c3cfa4e4c6c9c55e360db79938ff87a4c449671f636d392854cfe34d531532fd7d3e03fa84c6813557e2d2a297d637fc9c2b4a1a283ede417d3ea136c6d172b25a9394949636878631458da4ebf2369fa9855e4b1b081042a0526875f86a93b7f4fc9c8dc3e8646c3bc9c1128196a1e21c8797f798dc951951c5c24e1e46c87a0c3fe1e2653993a4d422c41847949a9412f1b06d5185fa9d95322369c9b5627d10f11b1b17936c9d262366d5184e657272be1b57e126a57fc6ea6a19281328324e572704bcbfae85153929a96a659bc8a512e2c4da9350c6e32c7))
(br 168
(k 8 12 0x103310c156949449212872798c5c157449b4a38d851beca1840afea72717e2e2a509fbcb04da286bbde53751c6e2e0bcd4ccb27049a944dd4aa6a86e31b63897814d3f1b3fd2f2ca9452b044c62e9394349c40bee6e3edfe0c3711533169fb8d3426aa3bfef214336a7eb2c18da264325093ab66217f2722e92c6d4a29531a484f8ff2714b1b3c89dbfc7f8bf8bcb43f89f3fca65695331ca1cc57f2714552c6d330d)
(k 8 12 0x8b21e22637250499e61e54e4e2954d8d8183bc964a1a6c6e32c72622c446d2f2ca941ff799cb04ca4dc18269a7e76ff14359d71a6862d3f5913b3fd3f7960c6d120c1bccec13292de67627687272be226ba26445b06f2194a6a26871b8cc8446449a968990890c9463a64a9a2c63845a24a11f6ba126bf3fc18d1a9f92d344582fc953ec18d898926c70a17f853526a15fa2c22c44a663250662484c15364a9f93cac43d062870f0ad4cc9ed224e7925a2f32197a6493a43190e625b59526e25e495a362750759a2ddc9593a90a1e232fb1062048b56a664f69528b1a861f77f27ca9a865f2feae2f29995c9ca1c3e630d)))
(br 88
(br 163
(br 144
(k 7 12 0xff1ff190854e632292592247fc664aa51a246e4a4ac1953f4317dc5963a1c6e334d0591fe49cca9f448419c44adfe8d9646989ca4b792a75513343938b1de6369f8cb043468622543ab8770fa55a7da6344a6ad68b16b459a699959631a33b2e2449a286d0e1f3111601fbfd167f41849516ff116df338224699f662a90ced113133a2c51a7e9637c58e6ed10fa117797fc963654d1b09b3fb4e5707)
(br 135
(k 7 11 0xcca86c2a4c4c1e5573129652d567fa37250df8d82653955d2662a90a4a964a1413bc4e62c72d293a6a929354960e2c69d8b890d61a1a3c2d2d3899132f949292772c669d9cdaab07328e9689b1e62d112d4969249492d260e4b45073296a64a90b0a67321a327bc9e6630d)
(k 8 13 0xc720e63c644c61b2d13e23d164e64a2833149498abb196394108b266d3312c2aec943087f4c98e4c5691feb4e1423cffb5e642a67fc96f230489aad7517199583fcc453662c749434d5663815b7995d1428b2bc6d36624954d11669a9b455a54b19688a928b1904c9fc97a2d5a264548f379116a2c66ae5e44c9178d95cc61b2721a9293534512549259c8d14e4316ff33ade22c8323c41a7ea75d8c851d24689394653f432a49c8a2b44c78ca4c2f91e1172b4f8ccd054968895d255289ad84fcd4ae8a18da9f92cac92949575998cb1cbca92574ae9b4308ad36e6632d1a692526f1908b8ccad8219c8b135519bc4ac36a8ad145bfc54d16df2a6339be2aed151a7e0f1b)))
(k 8 14 0x28490cc48388909b3193889277078db4483a5a2964e41e370d1439084486552b450d9384c5a286c9ceb55137688a1146d18d84d64ea117152a0ed18991720f210ab68c9e6250c89c24aea429ac9c46e920caa58494344c4848f354ffa1c9c2d9079093550cda20c5b51c6d13719284cc9c3c952a5035a8e370786a7c3688723c936390723641cce4fc5c49a360ca29a953189b1d433906d93a2610a36c963637c49b4c49c6c4c6266a93a8da8c4e94a49a7c6a84d549adc949ac1e368b8b892c2432854d266d55c9c84892c254a83c6da22941660f1b24e8da661aad))
(k 7 10 0x262a921a1ab4904baa55b0d7dcb4a583fcac868d32a48b2c93f4b83c8423cab276264964244d5256d0711e0fe39a647955cc455c4da20ee27c2653a7752826d3254cb43b9e663430ee528b48ee7998c4e1b0f)))))))
(br 96
(br 86
(br 139
(br 141
(k 7 13 0x41d2b2673912b49a164ad7609e9325d9f4513e5182d926cf95828d453b94528d02bb12ecf7dd844e92624cbb958cfa189f22c2059ea36b86d204ac81bedea5a4e6d0b625a06d289187392ee37aa5f73d0b29649edc6b224e6d26b8d12d44d66a22ec87a14878bb33d468128624c5d946498e6f222c932c9b67325)
(br 135
(k 6 10 0xdf61a1aec539270b15b5da16b92664e52d040c2e729db090b2622fb39aaccd720da41b3c1728398883b0c2c5d8b3ce41de4f6baa8b485fbcdacb2ce4b998cce8b2b0cfa5851ce6160819cc2d7325)
(br 132
(k 8 11 0x13f3d102bb1391032d85aaa296a32c2810dfb4a666ba767b1313d0d3b0cb6f61773d16b9e92e106815d86d6fa76d254d595a44f6d7559986fced33071ac895206d237cacaa481bccf452ee21949d4a893286bb2869db7c5a6762ed4b9eb4d0361a2c7c6f9399982ec752c8df6352a56d339ad14ca51449eb499966515338fa549e93955667354e88749ca2ceccf05dcee8b1f051cee8a2c34528ad337caba8e730b16f698b5a8745287695da4f3d169a2843aef1a065b5a1d2704b21ed76faa8a9de5559cccd0319)
(k 8 13 0x13125692a630b0da4c50206f40cc5533d0b0a0512549731f04acb30f617d26d7b4a767a24aaba8a98a7e17270b1838a99e89f8c89ca5e5f096b1b574e6629f2de444cf1f23e5e49388b19cbf399e82faa5399891f0bed54976f8cd15024bc5be329f1025a552aa8bb5be331f4e85f2de6f05f498954bc7d7333133418a0ccc54667134989ca273310b9c86d25458cd633453286d157acad32d1431b6173921633d0b8ca3f45145ac9139c85fa4c2a65f49b4d57988498932f89343d16333340841ccc28b27a1825a1c9aa0e67190a0cf6d24668a0970716949844e353983cf44d49624c812fc6666b32c2119439028315256e32466b29399c7d3adf))))
(br 149
(br 135
(k 8 11 0x9ad042045b5e6732510a4c64e24d434c6730b14e1b6831f2aa98844cd4a5a728129898da446d13592633936ccc0bed7409122047fa4cb2102165319cd145e4b31b9994546c5a636898fa2c678c2a291b4488f9fc85a3e14e669f053266429bcfe4ccce267454c447d065e69a23f81c6d04c2935ca5417733a2a7227c8fa4c266932c861a0c938fe3682283790bcc6e82cf2f22ee8619e5cde68a50ca0a8b798dccc4b54130e362e68b1fb688f9414e666b923e17210239bc93b5999d16aa2ca29cb2ccef25f037a4e826189c94da2de41bd260fe932985f5de3666b93fe62a9)
(k 8 13 0x57c55c7faf93f0b08bb08ab2e6831f24a2ed4f27ca9961a2c7d172723e0de930614fa7421430a053eabbe845c9c92a734f1fc9c9314948b93a7cb385f05f88a05171fa989cd3cb3849aa54d45c7e8b33172ac8bcc7d521194b4feb4979a2c7d161fc1fd26a928e1b63e56d4733cbbb031f2d8d73fa7c27c839ae7f678931266d13e54a0e3f931766b8932d2c3159c6a8a226d3538fa2e82272bc9aebb2329caae1134fb5cfecf928afcd54d0fe45d045d9253fd6424cbb5fd141fe6e2c693afce422c549fc5faeeb22b3254f673670aba7cb65dd0c9ea32159c0c650a06fb1a4d760a0e7eda25b595a67a7f54c7e671b))
(br 154
(br 84
(k 7 10 0x99c3c24c67966f31b04490faa90f98dbc98d459e1648911205387e349d5cd566624e8dda427723099ec4ca0a4e274b9206664b412640de6a7331b30e6a698d15be2e4506d2894f44ceb20df59a2947b489d1866da8de6365145a6f20be61da5131b14f4981bd264f61ae61f1f)
(br 89
(k 6 9 0x24b271564eccc89a3e2eeb244c89845ac4da20667259c9470752c68a27a83126770d325a053b338cb7c93828d3a36c9e7a0daab14f4f45be9f554ec4e6709)
(br 79
(k 8 13 0x2276924a46cb3392364591908de36f22cce64a24b39465be37c89c3d4f4716942484a764e46435cdb091411af57849be9d8dcf4212df89851c944f6131393837d09b7925a3c4e1e0c6966f26b94c898a9c96f24f56f6bc2441cb257c21e326da1b7e36cf0dfbc8b4a12892125888544c6ca1cf42247a2250a5c8849ad3b558985390958887a4f0944aac2e285848b19cc6cb9928af943b7c24df41c15fc6a8e9c966f237d39a1c6e3333044a336f25e661178d49434969449338ca14089c6d4d169295199a5e365644ba224ed414ced289143378894bae61e089ac973251790936944a2e4f1f)
(k 7 11 0x23699927a2c7c21636c6d442761e0db2508592de6360c387a749993d8393330c8b8fc6ed28911f11f279d48fb0c57f1b258d849c9427b0c4983a84e9d5264f61c7e1e25c8fd149d13a8599ae42fa4b429456f897ccca38a367a6631acf28ac6cccb3790cf4b8a2a1dbf4306f9878d278c345c7e371911b9281c69b552ce12f0fa1c6e261b49d13b1ae8b4ec4c1be6066e6d588df4ec6e7b09))))
(k 7 11 0x8d25a891628b036ce424e72accce4a1273d898548da931164b4969b5452d2a0ad620eb3334999c44926978fb7c939fe4dd2f44e7a27e164952f1f64964e9f998408814196c05bbca06ea1035941d140964996d555036b18db6c44ce112ab4bccc4588b07f93d129f698810be936f9b63f09))))
(br 74
(br 144
(br 140
(k 8 13 0xc71be99ac4039c5489c5c1e66496175d063a4eb19d892b1e174d274166890dab12168f9f661a767613b330b1b685da6c7d1615345c7c8a88b4697d4ecceaa5bcdf4549d5f4459be4ee9e42d1b92d3462d6328727be859a24b19284eccd1b45d768e8311e14f4da3a665b4b5d363e11f58d349d4294d8a824ab1a38b38a96b1623f9873b30a8b8fd364e3fc8a858c9e8e50d6349e677d14e24eb34486d58c9458824ca72c6a659bc8a72c49daa8ff59a2ebb2b1479387fac4da3ed3a6346d2c45766624f4d1fe93d768e4d928df22a4571a8d0df85869a371f4486d588b32c71f8ad345bf1a23f09a6a76769f)
(br 146
(k 7 12 0x2242264e5521423eff44d6427d128595599c2411ea51fe16594aed44bc9e50904d6b8b2994985b55da8a959e2cc49dfe9f4497d25651c2daea2509589b412b85d76f21fcb14c9721bcff0df1ccda28e959cd1b3ff1a4ac399ff470e681aede45b4da2969faed64a68b8c7caa28e970978f89719e663dc68670aacfaeae5128d)
(br 152
(k 7 12 0x41d263fd131f1bf0b12b398df7fac4a2aa2297331b512588a9266890ba998a92b43c41a1f2f1339585ca661e4542aaa5076b0ce11254ccd06a29fe1350f5cc1f1a8d12b3c98b4cd724cd1f29e95c2d32b28a92e65fa66a21262fc39caf329958895e24958a3a592734e3eff1f64c90a2645f65733ccae5134d2ca99a2a63965266c6933a5a2499a15731d)
(k 8 12 0x99b3d0b2b239c7c5148526d94216161672b9981769a3d8fa244ad9e2769f31a33ebb2b1271ce8b1f4692b266fb276208ca2669f327354494f10e6518689c6c7d3b7924e0735491d2c8d73fc9ba1c97a8e7344d2c2251a4ecce0e2e426e99e662a890892e6678d133a79335f8ff2ce50e1eb944d3450e124cc41aa4b9a7a0e24e87d0c83d2c619164fccd129d8f8a58736fb3c28b4f29b2741c7c3995741e6e4744f93419c9f19a25722042a4ee931729f4eccdf649c132ffa588b93d1c25f79a28b921e89c698d5a43fd122657399a6c7c23f07534e61ce6e24cb163826a4c8fa25733313744824d8e5d2a69ba8a8d549794cc54297595388b0bac35485d5ca765755))))
(br 149
(br 138
(k 8 12 0x43c127794cb1c47c7f8d844e24b3a3f79998bca658f3d12609393ccc9926933514c746899df44ce9aa94e85f6675324e99d144587fb3c6c99932c79ed6409a29507793c84596c7f43d1210f1fe4f4d09393c740de75398fe8d03d458735548f2cc2ccba4988f52de4eb3d4cd84312a5cf446afe664cc990754cde428e7554a368a07f4ca351d4783086199a3aa90ea268379d4938e8379851a9963cc4a283fc9e9a30c2756252a2d0623cc71552ceba5d0fe63a35322751f26e6393b5746e6719)
(br 135
(k 6 10 0x8d1334994e679792e4c258d3411fb088f89a93bc88fa0d335853b415c85cac28d98da44e858a6418e9323cda267991ff7946aa6620c2930994cd264d24e24cea8d26620c49ccef2b0a757345)
(k 8 15 0x1451fc8ca9a92a96274c7aea7ca9a8aa1a9b1f13e8f88fd4c5888fc653b453684ea7e660ea9922c45ccc5867a5868aae8a927cff0b2f29884cde64a29e9f0592e499aaa62bf9982d36b4c9174d8f8a923c5cafc3ca7c45c7e7a932623fc36a4d3228f4d01b6f325a3d7632b111f8c841985729d63c9ca096719e2cde66650461a836109959ef34d07fb38eb6d8f8aed1c0b28b6795d0da1166dae96563792ba67a67430499b483a0a662756d3a94d514a6a95171f8c95d2663fb3cae8a38499b4b37950e32b192867a3e9316958a240eb1f5285e68aaed84bea8e49da56299030a751e33dae30d3330230d41b49d63eb92862d2752d2a2a2e3e51c4b47aa67b1b)))
(br 154
(br 78
(k 7 11 0x87a671f21e1963f7926644cb7c7e1e8921e2df4da7c240bad727e2aacad207b8fa0c55432c7ef2755491b2fe4598107a2887288de4eb1384cf41af3d8d88fd56668784f4413ab5c83a6625c4f8fc3d86b91be37c47a3f631be84d550629c2ab7c55e664f53384ced3e25c1cb7c47ec6a3c6cb1a8f1515d4f6c6aac24eb19)
(k 8 12 0x8a98e58e667911551a668924e2a4898dda48f981aa9474dca3b1e2a16251d1ca1a3e9f8dc6446cb6998b163c24425ae47c5cb3e1e2a6a243d0944a2a23689ccc1731399d540df2f31ba3aab333a859d1e2b19ae88d851cdc51c6e2a4652722709aa9d451a124551b8c9275ca0c5662a5c89ba9e12d79e97454a3e09f8da1e8921e1655da890f44d642f34d87c264a27c294575129f10a6fabab18dd1e322c6c726e24c8faa58f2713e4488f9d5521129fac8a9b48b114a58d1c6fa7e331b09ba36d758c267a6d))
(br 139
(br 142
(k 7 13 0x2e48924e47e668718e27aa2c2d724e8894f45cd853127a37e6719be9742e48da66734c89ec248cd16d6be863946730c798aa5098a839ccd1b21eb94493d4c48da32a3678a3147090e73343d4e6f212266a2c64b92d2a88a3aea261627b0924e99c653a4250f53a0428e36b495111ba8cf451d853111b9eda53226737352a8ad33d4c5522c31b43d7237c2af5550e67278c85863f3d27a8594599c661293)
(k 8 14 0x5660e98a335546c5464b0f23e55d331534598c5449e3250e4a237256b8cf13783c54505158397d1d63333aad748da6687883a3f61a28cf47c41e8333099c263e175592a60f15aa837d1f2fa9f2127599d56329d16f8f93b8a93b3ee4e34d0937c58c1c28aacc1ef637c98ab315b5a771f9991f0e6449528cb7c24d8f271462a6998f451935793981e91f4c4ba73063a2d4a31d3339de5320ca5e4e6639749d54c544e8c79ba668c89db7ca596cb5ccc89a7699b1e3f093a9152862af0b24e272746c4c863c7e1231e4e5155741e675522a33c4b8d863a4e4e49c4ec5449df71b4491b5cdc53e47c8fd2c515a651c54368b3275472713e2c4da2d84495c9d112cf51c6daf3d))
(br 99
(k 8 13 0x1194cc9ea625b64a49c9ec249991f8482c2bc9ce3f3d4cc56aa7529a929474963629b2717e22d3b9eccc4cd09c684c9273d27a9dacd8c939278dd1e3e832121fd32237331064e8fe35cee322649ec264a27b1b075418a69924f2529a88a4b330b7c969a9ec263e9f02c29997c542e53aa7cceaa4cc8ec56622c50f2b22fcb6a7b7927b59a8ccc4f6164753d99c264a13b0914d84c9489a2a84888a4b6d476674f04f9348aa1265a68b98ed848a8731b6da23683a683f927338eafc152836f8838d8419793aa662a2c68327cb0c76133d8fd9c4cc4bd410eb614ca1315aa89388aa66aa7524e99a7e7a264b9059a3d645853251eb284c2ca3a12b19289384188f5f98b23c3696527478dac4aa91ba3c544766e92c2c4968e3269288da4cb12cd1ef24756651d2f2fa97a4b27aacce335d)
(k 7 11 0x25f3d0832d8d337cdb1f04fb4e3e0d337c83a5ceb2f2a24589d0e73d3ac7cb61329f51c548c8555478cc55464951936c9c8aa22a39154444ed6425eb23a8cf558f8830374999dbe565112e49ea04aa884c7e7a8ca753f33))))))
(br 78
(br 92
(k 8 14 0xa528daf5d4d67b1b4cd0f0d747cb69992d5061e575325741d467a4ebb61147850d7aecf50f8b90f9aa7ca287723e5f99849e7a99d7532b30619c88b8b3958c38fd1447e1f4109adcc87e3667393291f23f3305ae8a9ccce570faa91f1266111e8b87f61c6e7aa902a51f1b9e841aa63e24c6b2aa5367a20d531f999332cc44d1b9ea3c9ea5b1f8b82cc3aa3e7b5d4cb1c30d9e024e96fb4fb3c17d6641cfb4fccc27d1283907c6c7c9a2670713f1f266176b327e3e9916647d3efb329330aa30ce242f0a1065da3e9932acc0cb1f4cb1c1c435a349a5657d3ec7fa64ca9f8c9194ac9f1f6cf18e27c5f8b8b3958930beb327df7330ca0bb4cacc99a7d12159a1da45ad67938c8176b327d124ce3295da4132b327d124cd4331e3250e5793c684b88954b0c17d766393e99a6c7eab21)
(br 140
(br 50
(k 8 13 0x8b8da2b2b45c257154e4ce4fb1c4e58e08fd07031b49c8dce6560bb99e342faa5849bf398b9b450e8e2ab1713e8b0ab6395550d3e22e8359b7e662869f11e6b88e8b8d8df0bb37e8a5646799accc70abb5ede55c8fcccce21c21c9fb9d4e7233d530937d4f4ea8b8a822f455dd6c5989cb1e268dc54143aba7e373d22eb18ce8ad9df1b799c917aacce133526619c4ca0d8e20c23e370a2258a506b11f68d24e05d4b98e2b2a397d7d938e50651c3dbfd769959955286594c6d66665554d567525f175595fe5d66aac95928eace171a3ed091fe99a6cec7d909528ff4cdf53e0ba24e5f1c9ae46acc9c8725549222a8f8e69aa50fb9994d978fb4f99e08d4d6f3477f8a9dacb5e34b5adf4d8faed1721)
(br 68
(k 8 11 0x133155aec54206ab092d29986ba875d8d8aaab35d8acac95aaa2aab36f89eda499d764e5744f9b4636b22ccd79e93b4ceaa8184c5c17d3e2ee7a0bb5daa88b8d8b327a9f8a95b455330bb8bcf489a2e99d5613350ab234ac924555987b266a3a651647cb4d7450ce64bd6502424aca9b1f08d9cc978f88b23697a386d5de370a29b1f1164f969408f48f96f1f75d998fb29b1f103435de349a11fa195399893a3cff24e5a59924c7d679328e19e810aa9f99df48f92f7d91f9585f99a2eab21)
(k 8 12 0x4e52b0a59cc5c9c849c74a7a86c19432fb79abce62f3d266267558488b638a795a041b61210b9c903096388b30c2726d4598727456562ae31d579c95704f54a8fabce4db090c723a9c9b67b278be148da2a8493328250e671b163585576f8a31ed171522a99c273a181beccc5bc67c5e6709aa95546c44d1b4f9335bcabc5eab0928e5fc8da67634fc567b3526651c204b314ce4ce23d1f51c7d91f5719e2cc8b479755a5598f8e45663f094183d926b305149a2cbaad2aca05ae35ca730c959064ad1b6ba2c4ad4739a2a55d4d93861d8d579c8a48f9374ec93d0d3e46c8fd0daf09c2827cd7b7d3447ce66388131efa204c79d858a0cd7458e46b9655f64e8a9249a47c8fbeca3884c9e3f4308345cac47ea627f161679323e8bb78c9e2c45dbf1a56433c9c459fc45b3cb1a4e9fbecceab21)))
(k 8 11 0x11f2261b63f2d147151be4560e19c40aec9f8fcccac909889091a6d72229f1f68faecda1ec1dcbaaca228d23e88a7d5223f334b45d93e34daf1b05b6b81776bb4d2d338fc25031716993847eef595f447d03619695924e5dda4b4a055d045987698faa6365648f8834ce22a98acac4595922f69998458d78bd4427d17591861a517698d84fd448b1167f13ea308b88ccc458459253f598a829b792376934a222d37d2d68da5e8b6bc4e1335)))
(br 70
(br 92
(br 144
(k 8 13 0x4fa3e7f2665549247cccb1a27edb332f83ca7e4a9315220492a4d3ecf0ca23e7d996ce2667612eb307f9971a9f92aec598671fd3e16649d3e938f8c72cc3fa7e161f61fe669f678b32ce4ce765155dbc9633fc99cef1a9f5d9342a6165d84fc942ed3e54b3c4f85b4654b86b19d769f0caa916ccf1a43c27d2e54c2c3992e5b55554ccc2aafb5489328f434cd3e3fc16e4b6f59aecde13f250c33ed524fb3c126672ed5216f5d9bd664446f12e24f250531697cce934fcce96016d326f0d65bcde975dacc099d8d778daaada1876dbcaa44cd529398b18b99db4654b9250b6b324c2d927335da7e3e89)
(k 7 11 0x2645d85b23e7f1329283cdc6670f4f831b0f9892d0f27511f8dcf4df3302fcf4fe47e1ec354cac378a91be168f883a626f0890df3d54c7e6613f0b33c2c3457da5635e7a92aee360bb95a7c8131aa987c5c2a4de8f8452648b9324d10254cf4549d616c7))
(br 68
(br 144
(k 8 14 0x175326187325df628d0f27edeab1274f88328e9f5584cd475882672bb5aa63e4b152933990745cfb40d4c49d064f88aa674b8e8fb5dcdc27d3209fa8aedf6ff14613737aed662ac99a7cbe25613f1f5dd64a7a8e27c4f9ff152eeb38d1764fd3677190a1c3c831761febbc690f07f39aee96a34085bce6939be830871be6e1326f7faed6642c51dfebb19e46c2668eff5de342f99e5dd2c49e8e7f93b3fc4ed2e3fd776dbc815496995569704b329febbacc7d3f25)
(k 8 11 0xdb1f24e99c94ac91f998ac9b53392b7c6f94623f3146667152c2999338aa4e27a6d53d3326692cb5152c28a847c96375d4f855c96ad31f8dccc0e715999ff3154cac11e934453e1be7323d6625a5193799acc8d91b4ccde456229f2284964e96d4d3709f2e32dac81f6bbaca7e7b1b3688f4dc2d6aca2315a993318988c566e257598dcf5520968892d4f6b25fa7c878acad31b9eaa46ba4a4961e43eae69a8d0317))
(k 8 11 0x16651c814f87fa7d7739059aecda137379febb042b190a6442cb14558e17658c6d1595858ce463a8b278b84baec33d3e27d764d049458df264acaab334f82489b9bd32bb59c544cac6431907545422f1a9ea0428f1a8ac84d22c4639bc519178798f8513d498c7589b42cc49a7c9a13e4d5b62a19c45c3d63213c89ec5d2b256811621be8b9b64e8da2b8512624ccf2684fa8cc709fb6ccc4fb7c8b8a86399c146c7339073b18e7f9068b58c863271)))
(br 82
(br 92
(k 7 12 0x1bceaa90bf95b1c54aec54b3c4ad52309330e32109905fa3f2b1997187ccd26c726d349289cc96562ec42f0b1731c99a3f3509f298c24947a8111fb6aa4ea31c1c4778b89363964958b0c2e2e8125613e6f2663e53d2b98c849b2d1762ed02075ae85da8d03174d53e24c8390699a2f1b5489c9d4a90ce26a714f8a93aa4d8f3d)
(br 140
(k 8 13 0x31c8b133459d49098f150658aa420b31563851515459642130b2c44aebb152cb1c214c7388c7039264ca8b8ac849b4d05882ecca8bbcc6e562564d2130b0b2b1638459364222e42d8e0bb33e372b45ceb25047b1e162368b67845c85764d18e908a1a662677d9c883a3ee64a18e7720c7d91b28f21bca2c9ab1ae92b133c0aba588b1638606831f0bb6045d96267d74b37995c6c42c22cb2cf08fa2cb2bb07323ebb45ac49b21b69b421698ce4daae84249a810c793939849b62e2ec5dc6cc08db092ae9998f151c66b3d)
(k 7 10 0x1794548acb42e89ea4c37d8eb1369e4638c720406f49ccd8e969649a117c284aefac79ec2c8b83ca1c3ca4d8eb136ce490818f39425029a8f67a4249c9164e62e1d4b1639642730f8b98e814865a24e9f272c70614f9271cc6145a12cf2a290890de446d1659ac9174f6724caec2f231cb33943ac4db25)))
(br 92
(k 7 10 0x14c21e932ec0e417cfe4d498650e407d264d5dc850217e592621fc87a5609f2b5fa4cb30b090965271f63a6429e0ce378be3d95d945563a4ae5a75499414c421e6749837a4d772116d0bb5590c740ba61c863e98cb512a9)
(br 140
(k 7 11 0xc749c841cd16328378bebb1bec7499b4264369330bf999336f8cd252ca4d8eab040c741552c94526a063b338b85d90a9c4548a9771b31eba28650e8e4b3061073bb191ba19bca9bfc6f9fe6385f8da4e4224b2b113350b13288dc2c58e4f1f26c84958848b4dbe36899a840cec2df538dc7c5d96244cce436d2165d9212ec12e4aab23d135d369270639652640c5c31e6644d763a9f)
(k 8 12 0x25ac71b41649a21e309be9363aac1ff2b4d43fd0e09a7349c8516266596433912b9ccb502a711d1d48ea067234921133958b190cb4f29f090bfc8f21e166569a81e9fe9390a9d164b495a6b0f09b211b443c1b6fb332586f836d66664b90a6aab1219683ed272136bfd3e0ff95cb4909571d1715645a1ff2bda8d44863b5521e1ff0f2a715958df0da7323c1fe666faac6fbfe436d54a2417699908309769f090de5629936895a0421658d845d94e599ca13711322c9912c6132196812721268da21f2b4d449c854e8b12dac82671bacd765643ca8c6ca6abb594266a3fc7fc248d84b559ff5911e499fe23c4112c7d87de4d31a98b6b32d0212591e23e4b5585dd4dfe6d90a7d1325))))))))
(br 111
(br 86
(br 84
(br 134
(br 150
(k 8 11 0x2269929c4195946c7caca9250446d64b1d26b70b23e5643aa3e42d1fb192c3691fcf97eb6930da0ba408eb45041498838f9b53a0a1a4cdb690520a481a48811bc834511aa35daccb288992c89a4c2c9d6be214811fcbea6a5715b8d8bf9fe275fa895328b3709d36d9c468379fcda28d6955cfb3d0a3858c30fe878bfe450f36a4e375bac8a1dfd4758c469030f04b1134997c30a6d035106f27cfa124104de6546cf426d26174fe3e9029da4b3c1470fa38a89446d1d4636a621e6fa1a64ac85f1d68e50eca21e9b17ea2815d89384da048587d0ca19514f6d713678b1aa7471263a8a740a8c3a9473f8a3d64db8d24e59e86a3d161731)
(k 8 13 0x47c67cbc67cc4a3a822ecb1b3c5e4da751638f9a647c368eacfa0a766a33cac9266d126d3020e8f770974a1d47f4e89b17cbba87a936d067b1b143a3a6a1b67a0be8b116991063b8d32fa4ccf98c9c0bebb085a1b3e6233c0adb3d0a56d3a499ada458d9f0f23e83849b3e6e2c69312707226cf9a9fe3628c2643fa4cbebb12651acc18d0a4094617c279d41645f27aae43cca85498cfc6d133fb3e4f5123e33d31a189d1762053ab30a14eb3c4995328d761474367d44bc88b4c8d349849b4e165459f31938bc93b5921658d269728eaca1654d3d8fc1c41c196f2a0a153626c4b4f826a39c8e64a3a1f7926b490851c86f27d645feb658e6f4149b3e3745))
(br 164
(br 143
(k 8 13 0x1867f1664cd1293059cccde10749c2c26b5b41d26679be8a6504f60e4b95cc31630c73b83a34fe169459bc3fa35126782f92e27a0c26d63839fc1251a124c62c70733c9e1045f459bc17cda153b4cb4928949c6c2771bb48b32d229ea70733e8a1660bed312d16ca1fc4db3c25b533fa1ea2c2c3f99e6fa8945133a2c1c4db3cc243d335d48dda40f48b1fc499b6f687c245a51634313209532a7692e2beccc9622c99ad3532fcb51281116418fe12e7f0be3289730a0d320ca7f21e8349933051506d32facc5a516069da65a9997d068913649b3d029d)
(k 7 11 0x21626e24e8b5134c49a7666217394dc85d163a1270b33c24cff512c685d148588324e67670639e99e136cf276727d27a4e84d93db1a767fa889d33cbca1699a7a93a2a86370712d2eaa8a5a9329a83c6e664b616424a8cb45452d99cdcc9a1e5a5331270fa190f1b4499374f9fd431b67820e67a4cfea11266787799acc0969f206de4b61626425a7e7a4d48126a4b999f53b13))
(br 104
(k 7 10 0x99c1c8487f1bca88de93bcc7c0df1f23f3326684aa2654984987f24e4f512b21bc85a8cb427c3fa4ccb0967cdc8392e8591f4f422d598fa5c514898bf5199c1d2612d1306f89a6c1f44d9d66a44c969f0a09b4ea226a13f945504999793ecff513293d2863eeda9ed44929367c6cff)
(k 8 11 0x204a30da9367c4c1045f4084ca74814189d4b86d4cc9e8b2196f298ab34549c7c2c6cf8d8bcb3c28e9db4cf60e4c49d08198d45332364cd3a46ed246c678da9d84cf6261943aa7b1b352b481d753335a67a18c418fec32b293bca742758da894598a063f3502ced33d4e8b4a66aaa744b5515192d2ab5199cdd9e1b4b49699ecb4499519b89ea0c934eccc4e85f4986f1069d186935989b2869367d163e274aaaa65566f5103eda67b1b0a8a7b7104e98b69a4cbf5599d14a2a16679334e89919e6f14550a4e7b39839512b249cb44b425d46665453904d8bf8d5fe3f2da99331a70ba2a066317))))
(br 78
(br 134
(k 7 12 0x9ac6c43e6a2373514367c9ed2690fe87a4e9925e4d42ea4c818d947093679438fa8f3520e26d9f3714227a8fd0d66106439034367c9e3225e9ac6c9a8cf93c6451d358d8ccb3e4f693484ba0f1b2b22a34359c9d33450771b5694993e5983ba4c28c9eaba059e54569227490ba89d65470ee124da930759e83b8de8a17d492975936acd332d)
(br 139
(k 8 11 0x13306b12635da67a5a66697133a4a1213e7250b3c5a4a3678a314ba09a7699e8b8ce4b4d54b888128e734999acc5aca4d4ed2524812d2a49b61224c40b3c2649320612b3a289720c932040bf7730d0650d26b399c7c4f6b64ed43b48cfab81037799acc5566624c50a4e28eee81a1b3e7204b3ba3f330bba851f9987710651a0686cf07722eb627617ed63f0ce3b8812fdde661862fe0c4d71a6510640b4e86b3a2c642555599856e3223281526ab33a288ca4ca5a1652463d7da4dde66811775544eeab1999cd67307)
(k 8 12 0x19e9ec4c9986d8496196a8b1f1338c84b6d251b3c9ccf4b8aa220673338993d5f444906409263328996da41c481acd14112ab4b85d1592792c992050649cce3f491098d87f8fb491a60e5445266667ce467c241f6669e9a62620499afa1c4819d92c4ce0e698c91f20f5109ec6d1f83da4062b11a4da4b8a1c6d9f190d24bc252a0a3a8a7a0d207d1df3339b7d2667130d31f07fd8e7a44d5b20e7dd1e720ee41903990ee419034599c656735)))
(br 132
(k 8 12 0x49433e6f13116224abb488ba289da2537514db1f0a392a2620c17d028b126978f8408934bc7cdb5324e10b1331a42c96a22d2c6acc559fe8d92a599b67a0fba9c6c5450231a369fc858dc4c20546b367cd4287454deb619f45858a314616da8a8d9e8189814a8b12e45ace8a65276969374b4b6524da1a6bb176b310acfa2a063f17092a154a14a2ac8cbfd1b1273fdfc7fa378d36ac67a29616116a98b132a4c49893a9aac4994e22649c6c30aa68145a94b31268d824cff5355a5e3e236206269b1139a91340a7c898286f7378da4c5589313da9c4e369721689a8c44e6a227358d91fa291355c8fd14a39ba159ed1)
(br 66
(k 7 12 0x41c87cc51f23f17049c6e0e2cf0f45e622063ed10cf26b1fbc91f33ea30d046c6ca7126035bcb3b0740c7da22171b107a88c31f0bb52c9e1b5908134e662b68fc9e1a51ca1af645c7c0bbd6e378d83cce6b19040cc42b8cf31b3140b44a296719e1369336857033499b54b5b14b51d53bf8db31c6c34c208198c5c234a52b87f07799a944c4b6cf40b440ef5b5290f6366215c89d7d9f0da89132d)
(k 8 12 0x1567fcc51722e47da25961a2170d0d1a9a2e50d5b28b0b86e66629922e23e93156b168851c87d0e62bb8691f45d136905292514a57498b3a4d56d11564f8ade35261178d52c34c212611f55d9cfed12165d83fc2cbb30845a4c7f262bb9ec35321571f26e8fa4a4de6224a98a06e31744d642c64a9a9318bce485a3e2ed0b4c4a2c7e2e21e8bd6c5a55b45c7ca2c2c1fe1e236b1a5ca324b3e1a216435266792442d775a61a5a63e999e81962e599646886f59a64085aae62d13f91b459256223e810923fd1fb4acd1349)))))
(br 82
(br 93
(br 134
(k 8 13 0x14532a742a3378d8615464e2a61b53610b54e62855f9865a1473688da1446e8e8f9b6e2a29864256c29a6d4b54530c86925910646d365f831c81268b29b2fc1bcb21bc9a164646d24d5f949328b326cd48627d1967a6d9686d0da4d1166105f934da2a2bf23645a6cc345908832c224e24d868a2cc93b1ea2654ea6449e7aa8831ec2652a29eab7592c25867b6996842d1ba3951b8de4bccbe427904b4eaa8a0d7e145a1a4f0b11ba287596d6ca1a3693d44ee184a29112daadd065a751113a93220c9942d45364bd274f4293354f6364d5314f64f691693a93a15bac86f1eed2994467b2d17997c84fa13dc49332d12fc49324f49996d2496953534a60aac6c9d2dad95324e491899697793a654da2d4429a619797929b51a2c84caa9)
(k 8 13 0x212a11272671b9e9332671b44aa425a8915d84a5b3d9793d99a4eb3171998a6a5b3144c844b50245499aa72d638848994eacc5c4f28aa12c70c79689d31ed2a99e884a5a81081a98a8ccd09a4acc4ccce27b338b933204998969be1f1b0831ecbe1073333a7692a912d4091b5d48dd342a7172da4c85121331b5662658f1503ed258f0950c7c0c2b1a493d3c917448c732e2bab394d71c2ab65906da9a668b93d2669e9f58e1feb31424b55d3eb1eb6799c83e924524da1b52d042d66e223759a6a5a7d30964ac9624c52f171beaba53bc979329e4a692f11bacdc65a2cc5347a4cd5996dc47fcbcf21fe9f1fe8da2d0a899093d11222546b325a5345c6df2d44896a9b1f3ec84408f24f52d3293d27a576b6932b73b2764b6a70b3eb1e1325))
(br 135
(k 8 12 0x9894d8fa1a931269d0909cd2a0da429661a29c53a5da21265f54890a540d33dd2512a908fa2552d103c95351a184842a4ca68d471f438fc349e26686885d8d338fa4d8eab024d53498da425544b6a2276674922a31d6196b4626032a4d8f5526a96b444e8935481ccca936391334d17498f8a48a39e6eb214e44798f4d0da268ff1a2c73ecb66217142c8431cb24b46d90d2431cda3cce47f9355363642d1363c264ab1)
(br 79
(k 8 12 0x989f41948da6e1a931133ea7415512424849c46d67812b138abfd0d3c82892479266a4a243cc353ab31258488942863d7c4a88daa5123c8f67a21479121988a9a4a2428ce242b44428f226c965a4e408e8f5198f0924249489a6ed184a144d5217f8ca1958e790ca4e4ea23c9651c8dc2d3337aa4fa29a424e2194c7286733d22a9089ed4e724f58f31031c65b89642cc8692848a3ab6ff1941275b0b2533eb1e7325368a90e3090f254ce53ab1)
(br 156
(k 8 12 0x116b108bd74f20935d5253a274dab313322d623ab1c588bc93344e92674e813b778b93754d5d27627793aaa431cda45cc796858a2a790da2c4f317216127532a7718ab1c31d6234ca70c730c2c1b4b254cf2b1045dbd87a9c56fb2119e22c8f58aa4fb311164549e9b5661e42e2759e9b58ea10459b5621842ba5945ac64228c1fe8b589b41332c9f56279598790b23ac2c15d2c9f4f228e4994c4b4b35b36ac58f25)
(br 163
(k 8 13 0x10abf2a48b1334999e2243282fcf65b0d4eacc184b19090d4e8a9c84b31a224b0b47d8e1b56693054d1b92ac492a9a6190d24b210d47d26c710d4eaccf2214a988545c844eacd121698da5b3d1514f5262931f58a549391b4ce924c6428916610b510db3d4991211e45d3445a1562d1163638a2d8cb6d463e10b5306593acd9e2ac96a8a654ec3552671156892d8690d07986a76f22ccc709947e2ad106d9693a3cc36d211288cf44b6a663cc44f64e28b6d5753d8db44a88ff55ed28d85f964a8a226596c355275)
(k 8 12 0x115086c2c98c55a2850850da9d8691509ecf68aac999311310ef3d93c36161134912d36a8b0d8faa42d30d9392767a2a4f50d2245493b4519e4e9b63e49c0b35383c542255213a5454d54d4e7a2a444a76931f99acc4c859a8c8b4492508b59c7e12344ab42832cf44851a89548a9093a8d3359a249e86554c353a4344f61a9d0856889534533150fa4e868d1449b1e7a27a52d0bbc89368d461a262b49a63133731ea33d1f49d99aa492a6aae93a45c5998f27145549a22658f1f9ec24eb55))))))
(br 78
(br 80
(br 93
(k 7 10 0x33e37492cc1533344889536922ccc7b08a2acc9998f4d16663c567b1f09cd0d336789ab1b39106a323e1966a8bd1431b4588a73335988da4c469271510246849cae33a4e66b363c640c49b48167d169210fadd444987b9e937455483dc9c20432102cf24d16330d)
(k 8 13 0x31c8684ce331563aac31d26a92ba47e2a47d0d4664eb320e0939e89399c4c8d9338bc1d524f489c6489c558e0a2cce2f072c29e9335844ce2241d273d34c4c9ab1a3ee8a6383da4c3daaa8199c656739166435522668aa8ab38c899acc6385759c241264f50799d45092e91388aa6aa11783a7aa913d8ab1c5160e31c35a8ec22a71313389c5e7a28c206ef3314650d4f1955599cd632b39c9d42324f24e8cc348c9198ab1d562aa9ec7c9ec3455427d251799c1d520cf93c64a2c7c9793d8f93d4364efb23eaa8545158fd8d399e963555150798893d554935d1172198e41d430cf4f5566b398cccd668319e09b67aa66a4558e0a2d3553351615269ac78f93315554cd60e2ac33e5f491495668a33d27a8aa61b0f))
(br 84
(br 134
(k 7 11 0x9ec6c9ec9c26e9a23f4d9a84dd253528e69cf63642d3d93da4105369ea22266932d12e1d4da26e8e51e3a151a6cf64e41c67d756919e851078f99f4d87a5428f1bbca2233c9ac1d0fa48c2d04638b30bacfc485dbad265a4f44d69251d35bcd14c731217499a4859b1f5218e99c2cb45ad55c48cf14b59b1f520a5a658eb30fecf2ae2ed1dd3d36f32719e93852cafc4ef34d9ac3ea265)
(k 8 12 0x4244991f9a90f67a0e44a141ee2e424ce1699ac7e1e20e8fb0cea5d4440f71f87867907b4c6d0922629e4ed3383da63f0fa682a36399a0c20f338fc3e22133a6a231311d2e8aecce22fb2121765abd82ecb6d244555106444f6bb99861d355105da697d88da4a68be994bb2d87c7d134903dc5d498e8c33a8a4c7424e3e83a684cd07498894926a1fea3c6e922c6c744e134d017ed284a0c72237497fa6484a5a99909a4c444dd1b267113fe9222e260ff8d9638ed251783ce4fa3fc46c8fc26934d23a235765d07f8487f9691f27cbb99c45133d))
(k 7 10 0x41cd3159ada444cbb96d245d89ac4d3f092268b8b363ce447cce0e3354fa9245438ace129513d0939999672454b363859ce62e2cc9f22a851074553e59ce45a49f42a542cc9f8a88aa7e1231c8b2cc22d66751668a99e9f9c9c66b19)))
(br 74
(br 84
(br 135
(k 7 10 0x63ccc53692cf15614d58d2637070a1aad459087b6388d475a22245160e9915199c444ee421371b1a641e366db4d36931f033e3d67558932c58e2878734e422ce63c76a25368b3109ada5078f80afde66b1b50ea2851453091313743a8d359f0d)
(k 8 13 0x1314354548433e373d2ba90a24499120fb3158a1447d0d9393d060e771fb4d2449c363660cff0ab58b4e434d19e49d1b4cd27111314c91b8890921b8d21b5d11a194c72ea1b45aa9d47d96330e0e30c84a4230e3655a2446ca6a7b63369078682ad44a8d351a938f8ab21a8d9bc36a4e1683112236cfc7833c8937a34aba38cf262931262a30d678e455a62894286d2cc1d47b859bc0f4f64248b0839e955661494c4c23a964da934c859a4ccf07b33d0a24f0d1ed4441c972926d33c7a611455459e1b54549845a3769149a6c245587f8da1b511ecf4848bed4509558fb8da24a2a366391b869d4bb1d))
(k 8 13 0x39902894194ebf12e28d9e23a55448d3368338cf4fd1c8f99f0f3c8499b4972168fa261223a692644b946890ba47d128ca12611321266933906879b44188fa627d8793e798aaac20f51868a74c88ba1b0b29e324d45d0fa9918e9a8bb1908327c46966b207f24d8f5d067e669a2ecd6325509f4c851d8f5d236a6cd6326d06d599e62a25d4d29b1f0b34f853accaa27cdb3d13f1584a844c88d27e320fe9f84841d1a11b87873a3c1ccfa6c8484932424fa4651b153093d19921e69da533310c74d69a236c74fc6418d531fe8b928929953e53446e932587c8426b1324a9363892d361f093686d224534a694d8acd55d484db1906d1327db494d84c3c44a124c490a9a286bb1936869cc49922b093ea7d0ab1))
(br 70
(br 84
(br 134
(k 7 12 0x21f2f49c85845acd7667c848794d9392f49e8a21651d27b2d350733e422fcd1969842fe3e51e5a7517667a0e33e360775dacc688cacf938bf30a65132d196d4433ebaa285999f890ab4da8841d8cb4d1d1d222a8994d38d8a88753eaec2ed3288d8cb4ab288d1e5b3d)
(k 8 13 0xcf41ec7473fe37492229390733e375d13e31d76888bb6245da66932d11ba4949898ff0de7fc6e0f391119688da5b5117496c462e26e55ccc1fe494467a2c50f28eb1cceba23b1327a446db1fb4c6caaa3a28f510ced3e8f338389daed0f10f8dd363f2121e47433c93895d5f65d4ccb0a1a8cb4d176879763f2da4a242fd07a28cf41e7251539107aed445766689a4863c452722233edb1b22e2ea9288d145d91f2e953a693388d44236cf899171ff1b83ce67aa10beada16588ab0bf1b4859e23663c76264dca3a36514ca28f2155cce0e51511093329a63ad1c50e42a294996c3c514c7a8c763ed1))
(k 7 10 0x369fcb30969b5570b10aa70a78388bc1d3222f078c9611b48fc5c88859ac9594e6265346d2148d92632c78aa849cad64552614339464465769c9b446576495199c9e566284494928598cce4f2b32331563887c1d1921f2d68887b442ec36de5123fc499ff0f089164db47a48599cc9446d164546514d3c8ff45966720ff59cec8b5dc6642b1))
(br 84
(k 8 11 0x14d1f41b4ea4499e13f6d146499b44f907909f562d10753692d23c479555b5567fc85122434d04fdb5632d689271128e9652249aac6fb0f1065da2e344105a3715891744cb44b4a72eeca2ad1213e3fccf871334f977750ff1e83fd123dc4cb563213ecc451e1e1ed3141c41ccf8d9968a42c8598707236a9986cf90897a3e2d241346434d026c727d5dcc44851b4d931b99a2cfb2850b3c2ed0fa296d28ebf96cc4ea49c5ce4f5b14349d478590b43c878a11de4f7307b93afd773126a24d318594f0720e07f8daad366443f9439094387ea49b90f9aa4f793291b2ae32c9c8da6c8dc1d4268b3ea30d)
(k 8 12 0x106bf053b469a49d0724f518685d1b498927ac898aef3207b5dc9ea30d4c85dcd45dd74859315dc3632227590db1913e36c5c575321b4bb08d9b4fe5dd7632c704c9d57ed18a85dc5cd184a8446d128781fe8d97d26895d844c3c3b91936aee2e1b409384d35120f23fd327d0fa559537fa2662065a19b6332103ecc4f2848558ca6d8ccd53e0994b5213ecc457419edaaec54db196389688936a4c459d492898c855d3e86391f314265b0f11263909329471f698da447c265a1136920e1e447da6631526220e3d3c93223c653fd132122b093ea7da2b1)))))))
(br 105
(br 78
(br 134
(k 8 12 0x27a8fcac2e54b5d0acab6f3512ba5e6a30f15a25d521dd732d0e2626d247e0e256b5c2c7fc7e9b21036cad6e5289aab31f87859ab4958ee56ae442843d6f5b56aa65a12b41e3e7105be063f4d908abc6d2710b0f127484f214b4d54c2c46e233dae9f428a54c9c0f6a9adc3d762d7132a45442b6d76954c9e7a15383a9b21071b09532d8fa2c14552da65e0719ea953e514b0a8a4bc54a7ed33d02915b790f3614fd464e16152ac4ad169208bbab692a9088ddd699e96997a3eb996a1f1715a42c9584f9e54b1f90a1ea7)
(br 140
(k 8 13 0x99059b1e8e18e999ec9c52a0ea185da0f1731cd627c0eb2f4cae49559ccc958598b345d4c0db4d8f9470db1f4ccaca1c5e4e28645d669f1662ce0ea1d3c8ba3ab1a564ad53ad8a1cad1db495558e0f1f99d144f84093f338b856e675523d8e31c18f53c2875aea64a1c5c93adea78d503f4594f6f2269dc5e5f3359ce4266a78f83feeeaeac40fe3eaea7d8e14e99dc42669a6d5749595844acc28d3324ad258a2e6b1502cce2b1458838939c49399566b14c94e23c9f31aae8b130eb39cd3e16176a1cbc27e4f4f41e6627d0713f271799dbfc7f8bc946a66acbc2cd064f9af4f8a94312738e15075a456569a193b50d4e50e2e20f5350e677d286c2826566b9b484caccd7838713562b9d153a08d72565c6a71517195aa727a7d363f21)
(br 158
(br 149
(k 8 13 0x17d17daf8ab8fccc8fa668b9321571f23c12cda124be9f3ec6caf97f132bfda64e23c478fe7d0c73e9132f8dd74099b0c9d664ce0f452964c83addc994455211ea95c84f9698fa6457d1f3eaa44448f47cfa4cae5665243088f27d537709f3089f23d535b24eaeafe2d68bdf561af91b5863f6944cb425e8b2a4ab95f99a7c56ebe97b1cfa8392723c49d1f7f18e4ccbfb1e4f5f4bd673908bafe31e5f7116147c9f1fef62b39f47e6646cd522eae92b61b49e40ff61aea64a69324be724ce22a93e89f11f99aa499af36358447e6611b5873e9f2c28dc7ef7592fa47e364d495b0da51315)
(k 8 13 0x1522d2754c8a52ce727d03b91e9959ae42d35d3e897a8ec74c8b31669f0c727cfa59ce6662b43ea7cd729e5be5eb396d24ae8891f64e151a6a7c4bed2ad998a92262b352a296818ea5b7cbe720ea569ae5f0b335e5a5c55750d3999a7eee12b4f12a6ba7c35d27b08ad35edf2fb4c5c8d9333e88aa5f33599552bb1b2d26bc566a089d56672f8bc1c2051d99851e93414ce3646c53552153bcaa4255535956850eeea6a7c9a94b8b82fa047b54ab45c543bba9abb44ccea2524b8a87172928bda4b1a925562f07a28a92a68dd24b0a928bddc237414ce928bda65a2b2995c535222acaa41d54d54a5427e662a4a0da44453f339a933266bb8ba262b1f))
(br 164
(br 143
(k 8 11 0x29a56d044caa229f451414a9121ec27cc63da255b6954c3c449110bead4092b2646aa541c46d05f83a06b2ada28b4a2244ab6a333099bca2e1337995a662246ae1411154e2cbb44da46ac1f3a1939d9692a78195d3caa8950bbd49f6d257f03412c733a6c84308652cd320c7add3c6388f1cd672b3e83daa58522e5d577536666529a43cd727c92176b327d327d44852c9712f69185129f2d317036dbd0f4f87d0c27b0f66d4b87b1532e3694fa24aca5c9ea907fdfd533684be7d6fb4969a799326b698b84b1035399acd5b2d)
(k 8 12 0x8dd1d0b10f3b87da782a4fa59a7d120fa9f15252d354bda413e7d54d349784f25d394facd5b330fa35c9d9f61e46e8e11e59dfc479ae59d7ca6aae35cb3afa9f21040ddd614488f139ad9f54b0f858b4d5c2ef4d3e9679f1692fa722c69a4e5674f2865dc58d4f5dd53692ef5d4e4fb0f99cac43c4d8a0a556321a38a7963218582ce7290d3c89889ab67226b13aacbc958899dc0be8b2ac7bb4aba7d54c3e6707))
(k 8 12 0x11d4cc999630722413e66878834bc8f16e8995899a432f0fb0f838839074f5044869b3310a6aa9b7916e898faa48f93320e93a675126689ce66a4cd1f41e2e1674513359ce6564e5350b4a266a8bc7c4c91f96a7247c47f32b4a05132bb0ab4858a7ce50f21eb4d566605b9f5524bd67338383e93347054ce42bea7d34fa2cd3321aac2c18ea797d0f1fcfa0b73ea9e775992108763a9453ceeb3aacce5629e4c94f4cd7525699b489b4ac24e573330220d33b8d3e9b210fa2dd5a41c99a28992ea1ae5dacd336941e43790c78b94f45e6a4ad863eb9)))))
(br 84
(br 134
(k 8 13 0x10f21f4d14a4ac30c1d2b2145c569459596928b4d93a5a29642d11578d88da5417e5aad30856cb5278b9212632d29a53663276893b1a32722e294ada0cb4eb0b25625d5a47e4209bbcd155f87a9c516560a5aa8a54fd464e10aa511fa4d8c98cae5a3fc9f13f0b12b8394111ad1a6c7e4214a83d0413741106d1529072b65e58998a0ed1429076a853a569b5187ac4bfaae1aa1fe8fa4d5b41167173691f11f4bea695c5cb60fb4128242e2ea58d89f05faba8a8b45e4e42d273fd2f0a6a96831f908a19459dd34a08bfcc54d9d945a1d442d88b25731bc81b55b4113156d44524fb5da6d6e1ebb)
(br 143
(br 86
(k 8 14 0x15359c2429f494488959cb434636112b314fa4d6c8b9533568268a638d968b3093a9e36126d11ba88525134d14195a935b96c3ca0a7a5d692111bed26b613e6ad2553a6844aa6b32a61d4baafa89a4d6c2e5134d0b9a6cc65a41c2b6a697d271b13127a98af3778b8a724c889bcba8da89a4b56a33325a24ca715b4bc9e8999935344a0cb5fe22e5b8b74188d4ba24879431534accf4d99a4d721a226cff37a4c24a564993e4f56d2269dd252b99a263769099418234deb34584c917490cf173d92b1023697c2fa2c1726f9a85f95c3ca4a625242ccc44b650a9a4e6545d35bc95b58d0ba4a6351059e2ea9cce0f3d4980e6f2852f243e0e815384fd24bc9a242e92970beb30d18d82fac69399c1ceb45)
(br 104
(k 8 11 0x891b436912265111364cd6944974eb3d0a69952653487975132d1159e84fd35620bb1513f7505b4ce2b3d1213393f4d2d2ba86727e9b2d449f4112671d67a8e849c744567a754c89329c37a6c22cc70db2b4999d1da6a545889b0b19599c9fa685ca24328fab113e2c6573196a149988987a9a0939593f1b9e899d351d11da6cf6a24454d29ca6ac68a444a72aa19eb288a2454ed2b38c722c499172b3393f4d9085469a930a6cad0f44974a6a1e1bc67a3ac65a8d)
(br 92
(k 7 11 0x5252b29aa4844d36570f29a254baa351321095a1f2d21e33c85127d21e0baa5214175127596a421752113d52cb4c223687a5a90a24fb4102ccf66725c4690a236422ecb34ae5a6f4492114a4ad3443cba29b2d29a8da484f2ee42534a6d3c8390fa6d8e566f49ccc49837aec93b4a5a11233aee4317)
(br 74
(k 7 10 0x8aac4755f40a6998a853a64d590a3463a571d24231e2a25715bc9134d2da41a3a4ae42235533fc33aacd583887a56538959b5634514f95861226b321a6cc43a8a746a3a164b10e6639d4da0ea8d109b6a3a6d6a93308936c3c43e67090b35893346857d638106f58913631e855a24b136c869b4914e18e938e84ce9a93224ce18e930de639aa4568eb14188d88ade58f890ca28a6f3991563a64a2b54eb3d)
(k 8 12 0x1febb10f4860e2acc74869ab107a369490eac723646e67774c65a46cab25655ccc4bceac78a8455ff2f12b8a8ab99d3499a831bb4cf413388867bec54fa4ce5a4cc7d534a9cb50a2563fe434f4cc88c5d1a22e4b657336a97553426649baa9a2d0ced52122236d999b44ce9ab491107b4d9084fccd21ba94d969f45457599911133a9dd4a793b99d3642535171aa58cce5a8da491b0bb691564ae373329e8b888a9b532571b99a3445e2a22e566571512f59ac72d99b567a89)))))
(br 131
(k 7 12 0x5943c4e531468d106f3fd1a3fcfb210d18dc3e8e9eac414d476634f90c2c2b42e6722727d5c495a49d6260ad53c4e5e1533390721a7898d346aa9ca6a9e1722e68b2bb1a4e1f33099468a9cbce655855d54b312f3fd66890b13391b2d2ff3a9f67a1b48ba342570f559fe95067558484cf477f9f66219d0f1d4166ce59893989b51d07fcc56d53562555413a9f5a315)
(br 149
(br 138
(k 7 10 0x1595a5334f43c31e9e87d352f1664792a1798da7c8dcbcfb3d10f2da6d4cdaa53c46c3ca394f2f4a90f09f5591f53099b590b9cb1cfb312faa9a8a97895a692718f4f28b0f28b2f989554f48924e22d1)
(k 8 12 0x27c15a6dbcc6c2255a5c89c96b96b542e6d74598c3c07d98ac64e090d74de890fa535a2b18dd1c4c4b38b89f2ee4e1f4bb8dcf422506163534594e535314983ea9424daa638a6c8545cfcc4889564f52d5a42fa5b316a92d44c2fdde36894f8aaa629344e9e055ac4fb490b949962a5149a685de36b5d6d4d968aab54ab2ef1bb4a2450ca4daefa5345691258d8e5a2fa7d1aaad9c8a715ab2a4c4aac68b3187ccc3451e5a42acfa5251f2d29b214490f27c96a725913e7d1323797227b2d485a22ad128f528c72661634d90a734f23d6629e47c9d4517dafa9f2124e5f563afcb45265a05f49ab68b0f03e913a9c38c69843eac489b196718ec6dfd5f0b9b5c3e5a0b187a54ada2d344f51a1037d51424cbf0f5685f2944f94b7d3ece6630b))
(k 8 12 0x8f3fcab24e17c2f93f2799a4ca725e51e4218e7fa0c9f9393327e2e2352d87ac412137a4d7243c936391512b2143d2747893cb4afa9e4fc869b0b13e4b85f2666f598c702665f5563a544752f639478db462a0de4fccc3793f2d11b2ada315448852349691aa687fcc50a147a49b5aa8908abfc8da666fa388d2934d87a5428e778793e21e4fa9ad110f27e9b498d826446ce5666f13351d56345470f26212d4a9f6388ad1c5267b397f9f56216613e37cce6227b2d15a1bd1333a4b554f13)))))
(br 138
(br 104
(k 8 13 0x43f163688327cfab71328492b1326509998db4da27c20d8e4981ab1d3e6926227ed2890c73fd3e9923f093eac41b49e89f4ae9a612265351d8fc243291e7923e7fa244284f4fe3b2a8791266d3ea656e42406a85638b4a153247e127d131225094650a20c8ccae9a43d326d588a723a692c4992240cf3341d1d2e88942519a69843393e9e8933e9e4878712574d2583c94d34a4ca68d2b1339b556951339e91f083b0cf445976d221eab3084f9f487add0a04db0cb44aec21d6d33d05d0d64d1f56e8521e5b495cf4ea6d4c89e85c69b334fc7e1212f4ceaa61063cacc34d0711d4aa1d4a6a7cc33d12627aaeec433d368e5754d959b632a5)
(br 88
(k 7 13 0x4acaa992127d11a36807faecacf369079b8ce49ac24fa13e9586db4a649a95345e3f094acf4243394684cda4da117b6895a2f6d6a9b43fd668d4481851a18f2b36a652a4846664299095df4da17d36cad35428256d53692b4d50b7d348851b5323fcab3cda4b890f31c53d0f95df4b221f2b90ce4fb312ba9a9350c2c74a832a5663a1454e6247c90a56b3a6b544d55d429320ceb328f1fa6a54db19)
(k 8 14 0x2b23c9f4565691e4fb5d0468c72fab33ee64b24acbb12b44accda4742cc5d9b6fa7d90cc42acbb908b31772116b535672b36c6425e95d8424e574d4c8ff2ad1247c4ccac55c1cc222e599e4167613cd74445614fcd44f9615989f051ad3612f3113c8b4d8492b39aa2444851d84959c4f231c59a0d2b4ca567a16663dc4b6c843c93e1fe795998e7d0ab0ab53d84f22428bc3c31d272b4ca544f895aad2a5a5210a71f5565bc7d7f9e56689988c70a7ce845d547f9e512b30c295135598716392a11230a7c30a54c726d341e52a0c295638a69e66b3d05dc8532132b34d67a13295ae86ba4cbba69b632a5)))
(br 132
(br 86
(k 8 13 0x9e87aad133324a29a1263fd34771b3fcab589b42368999849055ccd0a892365364a899b5629f1aa4ce3218424aee3e14f85b55131ab1f4b814f330a337c2d031905b52c53a148586f2daed031f52c5c559274cca1c7d2616e49c6c47d26ab5890b1fe9307f7f9842063e853d8b11622045892429a6d7f9863e8b1131271b999194961624cff14553a063e85528ab46ca72a23a893a4e360964f8114c3591aea67f55c7d2ed11274092e089b8933a4a5e1622d621032f3fd2504ecce81458d54bc7d762fa15c4ba99490837104ba9e35aa9704b1bd2f0b0ff93ac4dab3)
(br 82
(k 8 11 0x29218f4d43da33329268c2c2558e31e721f4532553f3d0c78790f5394d29b334f5620ae9f58f3912763c3e160fa56dfe9f2cd77250a7c2e9a1664fd8ca2abb552baa4ce44f88959aee7b190892ea611b533a48951b4c70b136d244496726771928b1226920bb26da45dd8e33212664ccc730b469a21e731755847abb2a66385899454d768990c9444962224b15661ed19688b98e4a96168d5454d6629ab163a7c6162e534890927da4aee7b1f)
(k 7 11 0x2ecaa36c7c5d98e29c90aec3a9f436a25672523b1903694e44d364a8c887aacb385843c8949aac4869ab70a6a24dab38f823a970972253f4d8fadc24cda4b912ab68a5435c9f8c83553f253e9a213589a3e9f09ac6c3b877bcb1e4b0f09396f8dcf66ad74a88b92568a149e90a27cd757492cf4879af4d36a55120da1546d3e9491b513251274fc64a6a7a27c92a7ad736a5566b1)))
(br 144
(br 82
(br 48
(k 8 13 0xae9664b4911b928651fe87a6e1abb09323446526c70ae9ce4a0fab9a6a549f01f677257fa2d62464465fe8b0ff92a329f5dd1cbca92aaa3227c27eab2ba6895d7c17371a6d3e62067a9d3e0f3323246d6210c4c51e4ae1e595590f12b4d4b5722724f8b9b174787c94a6c6424a7dae84fac69b2b6386bd7c1e54992919a6a7e1b0b0f22ed1229389262a4dd415f2cd24dabac96fa615494c4a5971a984fa2549c2c965a286a4985a0e24a4c440da59aca0f258692522c344e6638d131c8b33cac0e72b4a9164954f63c3c464f244a7c4653e3fd0d45aee9b1f)
(k 7 10 0x7fce47fc950d0a72ee1b5124a0b327ea67fc96228916698859ae64a4ac536568facc9ca9abacc430a59aec94fa27ca2c7d5186ac453dae8796616499256d14982a6654cc943cc344cc65760cb2502ec76591964b0d11b2baff20f0d928d12fb2506592c34934907fd764a53d1f23747a6c65626d))
(br 74
(k 8 11 0xc799836d363eb728e23e6d4994e47ca69e4879b512ab1663f92628eab1fc55a4cda06d25e16ab20e4ba9cc2d516642c93a6847d1b4d4481bce65350d3fc7d0b2169710b0ba1ec7e9a8930ae418195d348ca930d8384c9cc95a1a576320de7392acc436920df1f149bed1ce623f2b35e97070997f9aa55a8e3fcd5938a4c940b347be854cb2d7b6a64e731073a48a4a4b1b2ad124c4356ba1af4739d253247caea4f478cd34dab1)
(k 8 13 0x47d2e810814b966790fa8c94d46427d57312e4c225626d2b29a659291f8caecda9905f6725f3e88b8384e54d57507929f483c34f241caea0f791474ad5d41d4d3ed24292691764fa6427d334d3ecc449ce319292506330d36ac4166bb9290b224b3156a7688932ec47da24d9664d12b43da22ed66895c847d162ca725f21a68c1c2574d6886f3fd662574b24b398393324a2e69b4717263945a39bc514de41cfe31d0d87a4c2a725a3bfe62790e65d8ff1567fa266224e39a2499688a3d4ca6c6c5268eff929251c441cb349869b5628d)))
(br 150
(br 66
(k 8 12 0x8fc3492a5628292c7c2fc2e1b5b11734485c34c2216d112585c36a3311a247d0b8685d94142d5b0d0adc2d5ad1a8a9495a4a164ad2c663391254f84f86db4a2f3158825aac92c5c2d31fb0cd55a11f8dac5a28905886ae65132b9881132b8fadcb168a6421f0b9891f153516173140887941859de1a1331f14a4c8b0a5eca294eb0b04cd0f2b52ac58e1364b856da4b4a9a6115b6549c7c43c931854b0b10f4ae162e32b43e3e890a3256934499923f6133230cc443c9a0764d0c4fa24d5b6952ac5a2b9)
(k 8 13 0x23e5dc345da1725043e16d192d441fc9368893a892523e859252ed0badc346890b86cc4c2ad0bb42e4a1a24967b0b24814a613884f9a2973fc7c11f869852f0b08b45c8f892ad6aba5e170d309655a35453d2b153c2d444fa1a6152c943f82170d30cc5262ccbb18516ad0e243525468a0c34d110e345672552851a0c9309322e626111f3f88fcc4b345d2d5a4958d248b839da5a2099db4939776995cc44ace65dd25aa097a4c7c49d3f2b025d25aa47d562edfeb323e8d9252e33112f496ac5d5a891122cc59a26923fc7fa26621671f1772b0559772b44cc4a48bb256b344c95aa1650b2a24f6923eaed4a0ffccc944bc7c46ed24945dcc7332b0bb44d1f4942ee8b31ccc5ca59762ec978b8970de7faed6749568b12942ac9b3fab5a299))
(br 156
(k 8 11 0x599f42bb253eac42c44d176589f566b9059c947f8fa2ccc56231c5d962b35ca340aeac50eb3205722ccc7166408438deb358ae51a5753109f31cb29a8b9aede441e664ad8e9882e4c7add764ab10ff27cb0accc7aecf4faa511929c24ac55a29452c2c5282fd155a2b42b502a54fcce56294b10971318ea0616b92365c829e63330de8389f1455871b0f98c2d02ad8b8a52329590fa7ae4295730b08d5c92b494fa98ac58e85)
(k 8 12 0x25f0d0539a3439ac7c5d91785cc45661a172ad169566c2a50f24c9734d049d04bcd66b6b1c1e3e14aa68992eed73185cac15b1f9a84ac7e562b4b915b8fa4e1a47c5ccad3214b0d41e2e434498eab91190be4dde526ad20e436a227c95a4e3eb168c6c5692b4c8a6ae412572acab5a2262b912b5ca66162b4a515a8b2657623f1910d4591f24da22d31912a9936cc42b51647cb968a95632714a2b212e955cab42365cd6569568ad4ae9ad18f88bab2ad12b8bae42c61e0b9acab63ed18385363ed11628382fa1eb956c5c2b6d24c834495a6c7c49ed6a6c3d732b9883aa948fac45a68683d745cc748faaaa386369f0747e6a50c50e3ea59591f8bab63333))))))))
(br 99
(br 138
(br 140
(br 78
(k 6 10 0x12126426b3984849c8532b1047d750a9524213f712435509fb8a571f99939255358486153e44cff13589d3c4ccab1f33ac51613f214c9c410622cd6722123fe72b120c24e3e7faed16a1)
(k 8 13 0x499314f9b426858a7c22ccabb1768dcacda99284689390b768e645d0559331b3f89f265766d5091b194999a21c4a14591f286376d58a140da93558832664b12ba688fd1e36935b8575265d0fe2ea1411325adcfe499320832566768917994269a6d50861109ab8a147e364251f116576374716661e3f2ba69b5629511b958d11852b1761a2852b92b2ed324da69351a24f9765513e27da2619e91b1a34d1264f55d8d88b184b8c269a9f212bc885d4cca4267b390d146d0e5351626eabd742af7947e3645d35272b0de272a6a851654d5d4caecdaa52ea4e5752f28f9431b9982eef250a56aec6d322ec44cce164b34986d0de49ccd5d5da845da944a8b2c2895d3c24ce33333ac5168d))
(br 104
(k 8 11 0x11f36a4c29a95368d51aa6d09f33a14fab12664ce7a0fb532ab334f899a563a266a589c2428cfa51d1d254fe1f446ec2a88b128eb311e59a96d33d3a84b6db3105949c750f1854f68212b59a2e620a9cc6db4716e59c76a27536895a4caa96d369d4418ea49adc05f2991b31a7c833e887cc4dab142a644c50a26251a148336820d2b4d26419e424b662853e8850ce950a9cc4ce3563a256566d16e4c889c6c5b99d0a7d3f9112628523e4ac742563a53d21959744c4ce2628fb563a23d1f53c98cb51b959b52651d2b0a1499554ad2b3d043d2b33cc6da2372b9e9b44993209389a3741544ba93da8cc5ab1d0a3a3b138da6255575849f4eaa9)
(br 152
(k 8 11 0xfa5865aa50cca2d6d46a8410a215167d589a430b2d4697d2569ea2c664db2d3e88d1b5754b43698712130a2efa2e26d969f54a0fb711538baa23332b459b5433912d368c2a34a89519cb0a0bb4591195db7326d508b08bf2d72b36b0b2d3e85528e87a3a6d23a43c58969c38acdaf332b36a2d2a991513a90a5b4da0de3a92717469334749592b99c448e89ea351d4cd452a0fe2c4e6476ae85085df6573911333dd49584c9d4bb10b429991993ada5332bb5887cad4f2a7179ccb4faa9)
(br 158
(k 8 12 0x954c87d1d5534b2de61ece10941daef626488aa6968de0c5642853e5d9b4a8a36954c888a8446eb27d5486d16f3eaa4aaa5613530276ab6b535522364eaa454c25421522776b84d54b596784c752b332ba4c8995284d53a4cda5094e56216e671791053a9f139bc9d5524e427eba9ac240fa8d3f8674e9393aaa54211b4f851e369faea640da712653f0904271355264ea8eaa52b130612c45dee29d9c8aca746d09db0d753246c4ca7459c99ddf5213a8dddef339548992362ba99e4622a94a899aa413e6d8d837a3445d1a6d1f49d54d641f63622c99a2f1b3692f4ece5432b)
(k 7 12 0xa91169914d84cec5369f330d2848a54c9332644ecbd4d13b792a284965531314d44552132b14593310a4ce9a88aa53b2b099a8ab22eaa7ace7656509a994f9984cd2c254a69553284d4ec24cc9b2125653946d3caca129cd4c84d742548d8ab5d4c88d4742dd7d474fa6766a9d9c89bd553984d862611b39016b93ccf334daca728b2b22a6729d116234cea767229a22ebb9909557636854cd8656a1)))))
(br 78
(br 89
(k 8 15 0x2e5074f152a49392e25da934d0329ec32a0d76995ccac8f93b8598910baed348b23e5da66570d133458356c71f4cc47cff32aed331927251ec250465aa93911e97d067a0a6996ab4f5853d8f8a91393e90645a841f4a92ba99ac87db4a9a1328f47ec20bf5f3fe733d11e12441d34b8abb6109e5d907393e83b93d41d75214cae6560f36122c544ea51d061fe2a2ff32ced76486562c2b48aad6ea27528e8f92d5467a830bebb242a2a5b2bb58771767fcf44f51e51d3d7fcaeba9927a2f88ec2c3dcf52b47c5e1a2665f23c2c50617c50995768b06527648666b94181ff859ca42655da66332727aa798326627a5ea19c8a6d248e94d22295aad3c474822ec93c7543612924a85d96397a670a54cb1d269b3d8f88fd8d334745854d32aec348453c8ff408e24cd0b32ce63309)
(br 82
(k 8 12 0x16924c2652d4e5272b04cc6eba9689f848b8de42929fbbe74ab4be731304e4ca933e83ea7c1953e199ec3390e0cb4d3dcacb4cf43084cc3e8a0ca99065a49f65a171aad3642938f87727b5d0931ae67390e23b8ea99095ccc124998dcf6ba2670f4ae5a2669f2670f4be727d89ae422e6b23e72ae89cd0533576362aa47c2ca6c7caacce422729f126bb10b47d334f9c613191478584fc2d1f958bb27c4fc2c45cae4e26d35099b0c9ca0a3f2b8788b8ce3aa3ca084b8ba7c506c70f8d84653e5dc9c1dd761e5194fc6c26eb70f518b4aa34112fa3d743a93f27052ed3418fc3e270d)
(br 75
(k 7 11 0x9f2848d9768313e4a897e2d721065dd6d433315b4ca1e132a92ee36087d06c71b01feff3da5a1642eb72749c3490a122f6a9132b9878b942451d59a9d06361ac45a8426572711f4968994264e2e47d22c43c9e99a699526535492e4264fa46d7254509a6cf4476d31999c7c9ca1226455a54a104ba494d4e67a7d548a3cbc3e8611f4d69f14fb483ed254f99c3d7313)
(k 8 11 0x87cacfb3921e8fc244aeba1f42a6575d87854c3c4ce1f1f84a544e6562667d1435113e99ce6362845e4fa9f0a94f8a98ec7e133d1799caba11f95d3ca9a73411435d939271433942d1f84c6497a3e47e562a244d6f4126e51e5e51e575d8d84cdac44e568cd764f0d10f49e1a8f93d109b1c7c2a421eb9a7d8e3f2b418548995cc7c9393749c9ea13638fc2c2647d858a2a4e53e439325a526422e69f638fcad2629e2e61e7d1215c8a9121a797993ae6569ec7e662ba87c3484c7c49ec624e84d8e3e17387c3576434869768fae45ad521feb95dc3e568323e434b9858218ae23e8327ae48696325aa2c7cbb5cc3e56930b5ae61e4ac95ae63e13935c9d1f8ccceb67b))))
(br 88
(br 82
(br 132
(k 7 11 0x1490e32d0e33d2929e899985a34d04a93387d3539a492d535a229a9f15dbc8574c39d07b79a4943399ec4c5d95f3083d9e85989ea2d433936c64328969942ecca43d2a5518da6aba612697557417687d6e9242d3dae984fa2667d0fa24d433921612665a6c3cdb25)
(br 144
(k 8 11 0x2a5252370d24a68886c3c86a4aff9d919496362ba5ca32a4c954d95d1c4b50e1f51629ad111a96a9b533992b46c959315265b4d2a7254987d176959e5671f0a3aa61a9295729a42d1e3225ad10a968cc414d7325466ea0f325119233254694d4961a6110a2155221632d121a92a6224c428f287958a94a9f6be2547d12a2334d4691b58e1a61a4c2c494f229f2b4685c92a4e4fb2b085b6c66d20f2852ea5483999d0a2732b3cdf495842caeda8d051eeab8a14fa92cb6621732524e152c3d56bea7cac4a94996c7e9b33)
(k 8 12 0x43487a363451a43d1b86ae422e1a3455d43637191335ca321435d46824c94da2e325236b93e84c519494b28d0e214c27e7a8b509b4b0899ae6562570f9895d0daaec6e7a02daed6e4a7d3cce423c989e4fa5d55168849d240f3393ecc41f50ad129a2154da8c361e089ce4fb3d11e4dc9e93d33da4fad114dae88529b5da094da8c3636a91335464a494920b32cc9421c87a4cad964fb319c94f494272188471c9f66a4ac479470f6895b4c61ab9428989f40b3ad9664a2be369f6633910d3790d2985b0b23292529d7c2cc29a4ebe99cacfab93c822f39216627d07da687d42b45532d)))
(br 89
(k 7 11 0x1251264adfe9911a12b50cf5254647fa3672790754c89323ca8a35a22724b3fcfa107514aaa43292a3451a4ad2d154998ce953e92b09a3ec95191a24c94d2f35d3ec345d8931bc9992e568d3cc840da650da7d929398c836a0d2b09)
(k 8 13 0x46d27a8c342f34747e371911b11347d5d8dd252a2571b689511a3270b7a084cde4a3b46a31b86aa40d521637798cce495ad2a494992cb443e4a8c842d278ca3e1266116e49c9e269f0499964b0f4ac24256d146a1a434da214958713c9b6725444350a5d441d451ad1254b1a725f50dba9f5522350d0954c9b44283ecacdb390a69b52a06d68d461a12b3cce4faa987868a4c5f0d1468faa92725a5521e468a64a92fa14434a3d4cb4cad323447d548959f6722674f1393ecac54932d1879b65a25a494a3b461a8521a9508b3490a1a295c3cf27d2564aca912e8e28dfe0fe5fccc688bb45cad268d0fa2570f0b91f53273428999bc87aae55e57471574ad06ff4697e4331)))
(br 93
(br 82
(br 132
(k 6 9 0x2a49687b4927aa127a18426735c6cf49e93d3ccb4ca5742167baecf4a6a7a79292526ea5e50b1ff3dae984fb2501e9967b19)
(br 144
(k 7 9 0x24a7917e8510b6d10b0d10d25b315c88cc6ef24d01cc7b4caa47986d4429a32a363209b4d5c8a6cac4ce72baa9b31266b885ca169a25f79aec94fa22ca2d4445933630ca47d3651e5628b51283638595d2e3252e6b1d0636932c658e362fe1628a59a8a8e1a61)
(k 8 11 0x792648da1e8fae4a6aba05fd74b3798dc64a888b9385926445c994da4e370d11a08baaccd424c424e37793e95323446ef27d928a104dbcc6e322324948dcf5426d0ff27d1bbc8ae9864a049cacda25f2baec6e7a7d3cce49caea87851c6e7a58d0f0fb1b13d3ec7d725444cac609332a66a3271512c93d27b5d3e84fa1e9b49c6e1aa91692161a47c95cc50d5c84ce62598998fae43682cae4f3250592d2854c8653c9171f44d8fa32a65530d3a8991e422317548b19469b16132acd330da88650a48f6d24c6724c549189f42661a4e5252626d1330d3e9252050d5c9e445d724e4993eaa67b2d)))
(k 8 11 0x9725a6d25a9092d84acc90c64988795984d2146190c344f4f2059de61a79908aed96127d12e1bc975992d0869d65a991314347517e2fd1f95d965a7b12d21a8fc6c8da4247e5a39b2840a6c46e1b1930a5d0ab904c53246e326d21a46e329715b2b7194b9534ad0f98ce50aa109e9f69a598ff2cc59a841f51a59ae65616cb1c9c3290a4851b544a8a42654c92746d213ed341f446a423fea23ea664eb38683acb45084ae5b1705fdae5a9986a1420a2e5c9428d0a5c36ea87a725d64217e7b1d53d969f662a9))
(br 133
(br 82
(k 8 13 0x27621461c5c845dd195f88da13192bf252cce41e65a125466665198642102a384a7c2165a8f8a32a33392c3c8f88f47e4223c8c9194788da13195f966721e4494da9ecb45caf261cb3d8cc321958c587d849849e8adce6126d2322ca14184f2b91a25c85361a614f4caa94f909504424c2a8c9490a8a9c852531a6d8cc32b87a4c86a7203ed8d455d6624f417f6b4cc36a29cc9c2c74151e1b1b5484950286ae46d029a050d5c9e48b8594c89cc5c1767b415c89922e2939daece4faa99688f27c9ec7c9cc961275)
(k 8 15 0x1b425e4224e12ab212b321255b449087502cebf1fd0fa69649749aac368b227279424eab36aa648c9320fe5fa16722ba39a4e9325c49e3ab384a848d849d3427e4e4b859a9a4d9084cd3f312ce728d3c92d0ea0eb2d498b1cb5367b2264948fcb63a24e1e9742ae42129523a95b44345422652b3d2a2546c68dc344ac68a131fb1a667ba691f44d2e1f41eec6d1257330266286d68d25d8d2d9593f279885928459893accca4ac98a92a8c74dad114d6891b1ee1a3466285142284658b91b2843dd45a28d2421ecb34c4346a284c7e3a1e5219592b1215469b3187a552624eb1a1a8fa4c4f63e07749c6e1a97256378a0dad098facc4cd179c87b504b189996caed61f5455452d25b3987cc4eaa9))
(br 143
(br 73
(k 8 13 0x4aca6d4c3469b3310d528995cc3c4c9a24b8a0c34468a88c34d2cb454b1b06d12b36acdaa16443c7536a649e9e54a344a529a4b8d152a15732d1664c84966226a344ae9a43d2e855c899132b923779544a89e44c4794692b2c71b86892a6cd146d3315fc3855b18d12e71b2ba69854b210da4756623a87aac7b24eb34a830a7c30c3d4b092428d86464e87dac87a377929a4ad4a594ca2e29a615c942133631339ed444c94fa89338883ca6425733b198551a6c3c186c619d33a8c84a0a66132791d54b1b099d269a5367b094a9632664fd44b1aa32127aa8cb509095d7d63a6c6ca6a3610d536436346d2d958a5214508ca8d4fd643a8753ca5a2cc2cceb6b536a211a9f14db1a5b2b908ada9b3384e35a2a9)
(k 7 11 0x20e4284adc12d4868ed55596e9911b4ce325451b4c8b725e12a104b8874ca165a3453311a3ecc41f5069790ae42e4959990926cd11a24ada52e1f436a549392b8dd044852d39aa689b450911d6884ad45099e92795cce9a4f49e93ed10b1dae5b2b0d1469333ec8662a9))
(k 8 12 0x2e45cc6421572548b917250c652f5b109879550879b52b09938b710ab909587aa44c952509b656214164fa4a8955485452aa9425426d89d34899214b65653cde0d15e50a30cac755f8466c71b07922ef24f6325364b270e2359094e4fa424a9a6c4d3e0fb49554424a9aad34aacaca6c961ea508e9b47914d95aa64e44d4f37acc0a53cce42e2d14acfe4faa4a794f4ac2d75f95df4fa2fc9f46c864e4e4a953c4a9631534da294d29b879c8a996cae1f31)))))))
(br 93
(br 138
(br 140
(k 7 10 0x316ff16bb1c7c6a91f4eccc23e8552847e36a5354da2c446cb2a511fa295d53636a1468a14bcc38a6d8ed699c7d3b2b1799d8d52766613336a847f84cd426d8da948fa766a16ea9a646a91f2848f9428d8d93b3395a7c4cc8b127484ca54eda9929a2653d509331fe8b264caa53687fa2c99a56ae9542c9e51a256d508fd151653a66a12664ce569a899909953ab3)
(br 152
(k 7 10 0x234a9845e235346aa49984c92d99c7ea6a514a54bfc08b4ccac4cc5cda2a71714e4588f99c8b23f2d99cad52d512b36a42242ff12b5b4da1b642d55883cacc8fa2d373fd4a4bc26696b1844dae671f2c65ac44d4e67373fd527d0516c72b0379b63eb301bc37ce6574554d1aa9399fea1)
(k 8 14 0x276660a9bacce2eb0c7c15339a2a6e4e49ca2ca68cf9ca22a94e8990634cc6c4eacc2e8fa565394695343c1329ca36c745428cf5149cc3d3a8bb0cac152163bca64db4b1525c6973304c8db53a58276237109d566d688aa667172365651b29aaca7667358f84e9a42cc9f4e809369b0d74bc969b0cd488a72446f26d529e49923e07399ea579a9a6e54d5d5e423e4fddcbe39cce36a90495a44588fc6e6735529aa58499a3f590b34fa3f694e825b338fb54369772cc566c71f99c4552891635491f4581bd5209fc3c5cdb39a2a6e56436ce43c93936a943c9334e4922724936a7c9caa6364e41b52f9ca2c45d3388849b3e72a94ea86573d)))
(br 132
(br 89
(br 86
(k 8 11 0x49d531aaa9833a0449912d5998691aa75126652068b1f1fe978cf4bcff9286659e7fc943fe4b3593821e665253d24e99d6e5e4cd9f198b88ca7b330b699d03450932c489b888b21c20cb5cceda6740d4c3fed219c43cdcbab566611643994750ce81a2d263e4928a519357d899c5d270a4cf5029acbcff8c8a5a666710654903531433d89707b4096ed220c7b1a42f9d42fa068a1ec970931eec69d9632599c3e9025f99d263e9d)
(k 8 12 0x47c8f95449912154fa4ccc2a66a4a42650811f5492aa2533254640ff51a66899282c7334863e6526690899902a4955132596919047e8a8124a8426a496ba492691f1ff694cc7a899e8125134924f3d03789349448a9093499ec7c9b9fe067cdd1fbaaba894f493253ea9449c8ea4f2f7d899d4c99d263e2662665efb2fa97a5ab4a4227c9d99ca685b19cfa32ea6671f053666a92d299d263f3d448a30a397bec204a6cf6671f5089a8f24ccd24cca340ce4498cf3fd6140924aa93205ae2f33aaa044bed299d25aa8911f2c29cd149ccce929a89924e4bd3bb7a3f4d90996329d))
(br 84
(k 7 12 0x1336ad248888dd2488a267aa527a0ba0fe99975aa4ea24999f692cf0f6679539e8cf19eada283d99ead0e6296ef3d99a422a77b4cc4ce9aa129a44499d34fa3fc96aea652e84b4c63fa665d6a8adb543dc4488963a6c8488c3c534e7334ea247f9aa4e933a6818daa40aa67f43c2777d40ccd1226c13e664ce1e9367ab6931f)
(k 8 13 0x46492a32998faa126646d119e899a247fcf4999f64a4f632a5133449338ca744ce5e534265032d8f88b47d3a0a6a250a3eac40b2a49865a10a5c47a4fd349b9fe40cb5121845c5134d3ea964a21446d0b1171f30a94a694d32a763321051a84ad67840a944b54a48440a22aaccd3a2a699a0440a767a890814ea66a104bd4c4492f334e94303dda6865b14a67d141069d2762750f5b4494a67ccd02ad8f881112d503d408819ca944ec49ad99e4cd1618d0c3759989d8973311f50d0e49b4a242e35b99a9499b3d02ad06b89fa189dd0c5ad1609643ab503338fa26d224f430ef3328499843ccd031f2869fad840d4c8f9433367a763317)))
(br 141
(br 84
(br 134
(k 8 13 0xca854dd4413e9d3ed74c18a1318879844d9bd260ee6f1f56f4110fa8a8a5364228d0f2f2a489ede54951a1f5d097a753dd494da4897d34a3bcda4524c2de65f213e845d363be2c1d4814d86f3b8a33ed243e9f6169249d4de835c85e6ae87d74a4ab2505493a96247d5b2834dbcd142935d58af32113e5f8ee27ca343eb617f79a2d44b2a529a90885275422574d4f511316b19574dd24fa0ad4da4c09b36b544dab5261dd2b429bc56852d344e96285ae84dab485b49f4b1aa658d268ba0831a8655d265f0a3a6e7f31d8c4994555d21459cdf61cc3195743d37430a655d0fad92726e8a931374da8e2ecf)
(br 125
(k 7 11 0x1a905f58eb658ed3490ca5fae48b93313a7306345d8e920934ecf54217c5152132a4ca49fd720779aa4d5acf05d216422235d2aeadd445e49d8bda67a2424f521cf89348533c581feae9098c3f9cec6cf26667cbe575fe146ab98ec75b222b18834e91d4b42e93b3d6ada69289)
(k 8 12 0xb4de4a0aca24d45bcb3ca0a66282999f6d2892ca09399d0d12294506be8eb3c33d26398a6e7c4fddcbf33bcae41b5455684db3c22e9b67ab458e6689a183fa6499ad218eb689083ad87358e66a52c618d36cf3e94d049ccec65155d4db3d43490b4a2437b3e86067d66bb5719f3306d1fcacb0e3fd9d43c18b39b4c7693e867d748ba674550cf422437ae428b5b95ab4277494aed22dab990d0c112adb69210fa4495b69a4a7b53a08516574d2564b51233c891272b56db49d839d4d63958cf5692d3676d62ca694da9d8c58ed33b44d2429b63a49532d36314a5665b7795cf6671f)))
(br 144
(br 82
(k 8 13 0x459748d2baa69f408b2ea0dae9d0136da8525a6140829ccc5b666fb1f699c7d3eb92a6ab96d0db79af862ebb472ba968f236d7f0a1e49c896986b2590617172d30ae422c9f968acd74c5ab32d3084fd350a89b887d059a9a2c59e1e616de776bc943ec6f4491f4597324b8b23e8b308186bb25062eba6192a7c30a2d1a1434e41864b47c29635d5b4929634d0fb2c69a653687d9324593447cfba69953b19095d1c95b3cb217f95d1cfa0da52516b49245cad28511685a3ea8d368222c777d95714750cc247cf218573710a4b3ea6d792828d1fac985690a324d7e8c9793e979329510fa43e14b26d10fa39538fa2d330d)
(k 6 9 0x28f0d24b1925c9d0b6a1632524a4c34afa3ea3c641434fc650a89a6846c951914646549a3c359eb113a428ccc949da684350a810c2469194ea7d2e1e48d040c9536850873291224d173ba759eb9))
(br 78
(k 8 12 0x2244489999572fb065089a3bfdf71905f5c9334489c82fa4c63b4d0417d261b50f31d7417d27333e9450927d2324cab424d330932fd7499ce59ea126635ca1aea25172b15317228d129f063a18e649b3df613f5d13e6bda4ae89f5c89f9ea9428493937433192749b3e571709f1f4f21f46511643ab5320ee9f05f4c902830b4a8b418fa1e934b86d0da8ba0c278eea30da0c24c9b6831f0654c899409161455262e0c35ba0ae4ef0f22e5a4fa092b94987d51a7d4a285170773069b8bd144089b3ed741435d459f71922e285f65a4fa790fa514175270f3bae59f0d)
(br 66
(k 8 11 0x119232b123229b199ca841b5624cd4a1f40fb339ca964a26418eb699ce5422244c8a5acc945694747c7f8bcd4e3ea58cd140da50c6487c96b6466673945cac15156db428c2b54b45ad94567d85f62f2a50ad2e68b5b14556ec22e539bcb3e560cfacd5cada8d0f10f5293754ccb977bcd0d9f3992c5c1859e2ae959854a3c82c90f206c2a54c91719f6514b415c858c643294299161aca324655a5ca5c50972cf05363260d53bcd1df60bf2cd643bae62e28c2ca7c8b0de8790f45a0cadaf28c9b6825a5790b4afef22a2bf2c9426d0a9de63e8b4ca968b0d)
(k 8 11 0x16911744c950d0a6d264a8694944ac40654f9644c90b2cc5e4a49492d24a8ad2a48611365fd44b29986a949c9ae2a7498f92b08144cf43325906f40a26b2294cf9cc946bd262e116a52b69316367d24a095b50ea23235baca92292c8d8ed29986ab48c9192845c942cf24a494da574fa466664cc3e9426d9ea965625646ae52509f1426d52850cad9f3d8b836a9452a2e8913343d4a14687a962f2524a27aa54087dcd499cad3eb90975c96110459106b952c365a79)))))
(br 134
(k 8 12 0x274b38a52fa2c93a4a496635102b51649ea34d5486d2648b24b519089b4d4adc9d3a9309b3c93a2b49ba8a8c90a6245efe4b496e1561ad89893e9914d549274e9312d74d90a2ee625a9f1dc2b5219884fa669b5115154a5a264a54ed6d473b0a693a5668b5b0506ba45cd9d668a9d2772dade0d061e44b49d4daa4a094db5c7c22e8a969411838b9834585f4cd153b5b49cac565313c899a89414c429d1798d455213b49ea2a9a6842ae4a5262b128f2d05952898a668b519081dd4b3b2429684d8ef4710a1dd36b0d6eba7d16b97a4e49ea22c2a2aa33b2b2b0c9eb7171421cd52a731693856ac35149e9a24eadada653b43)
(br 149
(k 8 11 0x5087710b49a669f5cce43fd4598aa45087712699a7d7249424d3eb9908a2cc5539902b5aa534837fce40bea956d16b6056ce5aa24c17d52ada2d6ee64c498ce423672a68528bf6b5355b4599a2c19eb12964a3fca18a0a66a998b5512272812921ae4ce628b6a9fe6d26216c224bf316a9fea95688116b56e62a92b65ad6785a4c1269f2a61743042ed6a9988a4c2d4dbbccd732d25aae9699d817c733ecceeeb09fe22c18345b3ec33911654a9a20c4985f99a2d9f4550820caecf06bd159e449dc29293ad94599a2c5f4cf9c824e66cfa29693fc8f93367d1692a95689312624cfa7707b9983fcfa7b49a7d729d)
(k 7 11 0x121242a39d87911256d46871725a3172da189daa296a744e916ad99815a9d4b54554d0c55454d253a2748b56cce6a185536762a44b49da0a7d734390c7c19f4b1ab432af2d8b8a694796ae45cd2c27d2d5cd0e4325))))))
(br 143
(br 104
(k 6 10 0x1332233d0d52165a4842e34d8d957333ea7c214d596c3c5366e16e49c9d0f11224e9a4a889aaccdab1d21e0da93059498a4cccf67fa6845a4d6624c49c6c17cead54b8932366aa5d9ead)
(k 8 14 0x13349a5c54c225aa9799c5ca289d534a6ab6661154495b338b828699a755344d3643551552b6662231504e9763a31b7756cce2f3d2222cd5a15b56d152e5b53d27a90d3448512484fa9f08958e9a13e49b3ef6a2ab6362da6d2751113b4d02a6d5bacb4646233dbb82767aa9e969a09da69f42ef7596a221aa67a6a253f63089a6d545b5754493dac9814f489354697029da68bed6c27c8b4ed34d295bbea8a2249da6c444ba9a27c9320513530890d5277664f4bb3ee22a75b33c33d534ed36aaad9984ea24990618d8ab46d2a17fb7a253b4d14d29abea7513112220c09b4c34d13ecf8d824eb61123ddbe9a6115b536fb1107b24e66cf4eab61f49))
(br 137
(k 8 12 0x2674d21e067a6cd6669d26a53666952165eca343d9e27287d3c36db52d0aa87db8a253e19e1f4ee9d16f44ae71b87d36674926e28ea64bc7f11b36917998cf3f99c1176fa4953179bb92f46f0b493a9f67228446ca62aa137bbd26733316e7f4e9f53f3d0ca429156a899c6cab3e86ab3e1ed111b2ccaba5ca69fd3a26a27e929d088d252f4eacc2aa9d9a88d9aa8913d1df021f6e29da4d36662a72709bd269b33858a32aa28499d566a43c25cfa1fd4333a4927a9a745096709fb381da4c32a7d4349998891fc13d428151cdc93ade1673fd2666d50a68a1b7db450ac73d9a93343c4dd463f94d25e99db61ea1a4c6d9ead)
(k 7 11 0x1494eccd0b292859554e5779ea94a58a7c2d3d938889499cd3d2f99acc8d91d0ad9ac9c9c89cd253b1b9e8a3147278589ccf40894fa748da055b3526a07f32ab51d49b444e49ed8e374999d6ca593d15ad152521049b55a31d998752660fead9a89f9bb442fac69ca3b4927256cf636cf)))))))))
(br 104
(br 138
(br 140
(br 102
(br 76
(k 8 12 0x4fd5712bd8d1c51e0f5309f4aeae27d2ba7883a0d2ba982ae0f7da3da458c978758dd1f022367d02371327eb3cdd6e7db1dd4934120695947169a3c0dbe133a3b4e0e079bc9345fece2f389a995395db637452d24fa56ce83fcb197d8d472a6b4caeda44cb4d1cb4cac7b0675f8c7256935b89da577d58dfcfb4d25631d5385afe0ab83c2d2b27681a177f3889f16e7510334cff3ada455a46b61d481dd46185555d8c1d56e58b4d060ab4897454ce654d5e699d4839554f55)
(k 8 11 0x41d05552aa4fdd420e6f88351aacfe30cbf17edf4994f4d146093410e3451274d8d890994612aa5d0ea419c42aa714187f51afe0e10665083249d40eb5b29eaa11e459969a6109b3a83f8eca3419c56ea511e4d48d97c8dcdd3e14295851a86da6d156418936f8835b8c325703479949b8a389849ade5641c5f12651cdcafa0f134f88f2dca3419f69a5c54d555210d32ae0f690df46c8da5f4d2e341a390baa846e9a64569a2ade579d38ac404dd6dbe938d8a3618a3045aae6651c1c51caaccd5689b7c55ee22af71ba85fea789a299d2ff75a08b684dee2c88e4fa93a6c6d7e44d1b2da236493edd43fec68d97f2e249c4855cfb132ae5c6c71bbad048f847c0c49c6ce34512b81d5461a268192b44d03539552371f0727d49d356e91))
(br 62
(br 99
(k 8 12 0x1369dc4d0b0999ec6c354df17941d36264ce164fd414f441d36360858dcd4858bf2acb78dd35237129a42dbe4ed3397d542fc6ac4eae27a266bb1397903058a0da62dcaead2a384c4d0ba693344c852ff6912242db541085ad8b7898c0a166f5d0c244c83588712549947cf42459123e20ecf694a95f59d5d2ee57717715a4c22769fd9d5b18b10777aecdf334d8dd1c9f9aa4d55d9797d674858d8a3a6424c45d1d62d515745830d744cda5a647e7eb715666562248a5b495349c528a3a54d1c4d63694282ae8e5b926b1226a5308b748c6e9b2b)
(k 8 12 0xa6cdc59884a0d6213b9bac5aed51ae2dc535aeb19bc6c5983fd1b3089dbfc35d2ba694d56cc31b3fa94838ff2ae9a5352b1323887fa6d1e36955b8265ff2f27e2da8b7f9570717d42a822667a28e959ae85ae8107673f967c9d1c28d0ad70b69fc6db4cae9b1b58b4c48946245560ff4d1468523699147819137f95658c3fd1e369526e29b3789a36915b933265662364de062ae663ad1c8589b9fe362367f1aaa326aa6d8c9e83f9069b7189a7d62df))
(br 54
(br 106
(k 6 9 0x53566988eb6d16d57cac958af6b89718e206d757a4cca1674709bc0d5ed70b363cac35e3651cd7818d731e5745146b4cc6dab1)
(br 74
(k 8 12 0x54d671478dcac2ad1e46e3f3d2564ae6216f474aeba8526237c89cbc0f702b4c6e7aae8b716ed310346d36af3a82de36d32d2c795a6426e8fae9224bd1b95e248da264790b44d03509718f86993b46d5f6710b47971508b115e8f049a3da6b715e5b956dfb3d1d061035797ecf488cf126b711f8d8b5af26b47c8fc6cab23d6ed305899cbf2269314a5895624e57e4527478d8831a64194467034d5e6b47c96935bb1e574d)
(k 7 11 0x37c48a8c1ae934893712246e576d4cabc14d8db5d464889b2da7524469cad32b7046c99959ac41946a110741a5731126698a6c6d46d7b6ac4c4883835ce3b11af898dd1434e5e51d5383cc6da189265a72f049c48754cc6e7a1378d8d716d958d79bc6e06af0834ac4193b4ace2d75b962d30938d85c65f132db1b19e49a468e0bf24e89a4c9a24d5333c3591f69b6c6c284fe488a7c4cceb795b1e9aa5)))
(br 46
(k 8 11 0x495f96ea3083aa84726abc20c5797ca7aaa6446c8dafdbe40d0b0eb1b5798ea1023cc2b769899a572f41d1b57895cbc95c6d8ea506724d5e20446d26c71266b0c8a3b7d2fd89551ac8315e41a15322828f4ac31e664ae5f55c4a54c08af3c854c3fbfcc769cbc2bcc7a38af6bc6d4a20c11f1b57b12614acf424ca714f55135460c64712665578a708eb70d6af4c81af3751a9d420c242966d310a48abc8d95d8982fc9b69555222dc244fe2f36d49c6e56c7528b711b578af2dd8f2b0af49a0c2377d5796e16e47abc8d833a4d6ec79585ba8c4acd60625147abd06610b725681abcce2268db7cc75fa452b4d)
(k 8 12 0xa108faddbe2dd8e30c358b55e30cbf0d6af23e35add3226eb716edf11b40cfe53abc3fb1d428522650a3e1ac5b8af3ca8506156b707f5babc2bc2889949add0ac79588fb4c4de3695abc509322dc5bd9d1f30b1d3e0a15796e6714237e3ebf48a548d853a143f985a6236d7095da4764c9aca112b35984915785f93f4dd271b27c44d6e2856747e3747026c6b49a16361ad6f2b63a94999425882c606795783aacc4d2e2a1053a274745ac4aa18e991a627d8e490715181fd3e715b98446d323d5289f2dca316e7908fc6ed20d33aadcf29905bb4e5e6f857a7e3627cb728c79a689f20c794c8f52b3d)))))
(br 132
(br 137
(k 8 13 0x812ac2cc7db8a44585026387d55d1cd704dee27d35e5a5453d28eb0aacab96351e07370576c33da3b1e5e28e6ba8c40e8e0faa9336e22d5ae730a933506489aeab13e0508fa7f55aa68ec7a6adc28c7d529375b96607d9bd343ecd52218e1676152cb463cd45ed361fe77374fb7c4bd3b15251c6b9b54663cdeba27d47668d75d59d2a6a39912f39dae8b4ad5530e242d1eda7d147bab366a2fb471ae1467d35ee3374bc2de8e2d5ae21495c08604ee679474bd33519f6e335051d1cd79b85b9076335d4797d8420e6e4de660b751a549aad5af79a6812ab72c5be5496b6326a586ba2a547470bf5196ad79ec6c97a6635d2f147333686badc5f897d856e7d488b35e5521ae1e53e4d1ae59e8e7d5a8b69521356a9f0a92a6a6b1ee29135e5ad5)
(k 8 11 0x5092ac32dc1f636089b69b47d6aac4122d5a58499b49185845d67c1a0ca692213747a2c0c0ba28f5136db50a03b5b9fd2aa38dabc33c9e8b11fce69b2da3e83da847d23d9e29a2eabc9e93fa69b51d3fa8e362c32d07588cf40368ee36b75194e28d634d81ad488854d35aa18e9dadd116189695599dc411d53d2d6f2f147588b72c51d9db7c4ce9a09f29d6f4b167532965fea6b59ec45a6514999ae56c4998737b0d344de8e13e71137375a9532c27527cd74acf6371f))
(br 84
(br 152
(br 106
(k 6 11 0x419672b10f33c4cc4845a9c95a6c45acceb3d042cb344d8e65b892b2a713b6971b48195672b5d7532d0599d4a89133aaf33d08b9588b59e276d5a92b2b69bc2caba5a093328ab67bac4d8f1d)
(k 8 13 0x19a639572b14e4dd070321e639fe5c51d9bc4c1453fc3d0a10b892c861966993a92b14bcc9324af12590c79595751e270f3e895da42aea2a3e57890c73aa667a1569b9745598e998e87508351903478a523c87adf124915614f0334d1e5d0899f4ce418b219c8328e593f88f53851d36c73aa659b2f16a256d34282acce954dc4a906d30755985d558b169db4fa2643e96d26e52d5155e24bab58e8751569f26e558d3156a5276a5adf124911e9b9135597414e20ca7ced4d453991e20d13332b4ac5569966c1c53e1e598832b68916a54d9aa7698335373714e31d3655566751363354f0f10a53d3756cda3e94f4dd9a83818b314e2d51ed3199528669650fad92d335064f52aab10a2543adb4da2d28366b1e5711))
(br 131
(k 8 12 0x6d30c428674a91b3fcea11b5e5074d07597a6695db4da23e3a16646d6e75282b13eb4c29e422375ba090f23691c284ad1e672452a25721b696d2da4a8b32b0ce9fa362ad2a237515a6da91a689599c87e142ad2b4ad349590fa8db4da50453656226ab46cd5a8db63a13790d742ae56bcd34ae95dce87f4769b413ead425779a283a953b4a66aa64454e576d2db89216556662ae5769a68c3095a3d4ed38884de8eaaa8cd3137aaa3a557125d13e28d22bc97f5e4ca1648fb6d3458c3495747c28bc9648fb690baaa66a2cd)
(br 137
(k 8 12 0x3fc476eb3712207fb89f53e0fec70ab9998f378ed3458866d8cb1c0e6e2b70f51d8e0cd41d8caec3c9ea65ff2f29ac491dc2a7a10a214fe2dceb5b2e2a391dc4cf73a5d44dcfb5d09be66e34d4f54229b718f82ef33a68931d59a9f2af1dbcc6c93a5ec2891a68adc7c9798e87b336796823693639945b97546d8f858e88e95458d57bc9d45d9eb5423ec73fca38ab13f4bb8cde9a16655b1c20ec687bfc4ecab81cdc2855663a8c5384db1cea1fc7f89b639d4da5b59a99978b6a1432953b68a3db7334d19a58c166db4d979635365a31c4893e41ade6f67051ece85a699a2c64cb370a9ec7c2653e4ed3d8ede63751)
(k 8 15 0x155354b50c748848a3ac797a22c30ce4ec9da9d5b4f89e9d453c765e52c4f9453ad6ca788b4cc294d4b6e219ab8b4c3e83e99ad3bf97c5c5634dcdd3e2c69b18e66a4c4ab4e8f1b09355945819690fe4a906c72db45a68bcd14b481d59b45bca648796611d336f345819a68f97853d7441d35aa12a368fb5d2ce53ca3e649b9f6caae86763659d1ed32d0955582e8fa958d8a731c6199f1b2376314a23c85334ca3e8834ac9f322d485049b1d0a669945091e2ea54819374493746cfe7dd4d343345999a46cfb699a8c74dc99c6c63867c6ef61f6679918e0da8f1f63769a69472665ee8e16733a5dc421666166931fca7a587f0fa47c0cb3a3e64d4b1a2ce661f4b3a78b3c6cb3a3da65b6d2a62bd3fc4831d0a31d2b69a697d54c9fcdcfb551866983ed5c43a6f6729635666b3b6cf6232b))))
(br 76
(br 102
(br 152
(br 180
(k 7 14 0x12b15752c4bd564d95db42ad2fa9855c1d2f95c4c6184bd115796e55caeda2dc1f656abad8c70979b5573faae2623c3caad4f0f17e53a0e09b5bd6c554e6a78188109b5bb1e2623c9307995add867522628c40aae0e34d6e14ed388a7c5b8a312b81add024acd340d1e25a7d0aa459d58e0fe149743c934157a3c4cce2a8433c9f55683)
(k 8 12 0x5b51d1570f23a6d1f42dd862dca72be067514b25753b6897cae8b2122221f1155895db53716195a1ea7579130df034ad6e791025b8b72da26a0ec6226839363b5126e899264dd5e5f98e54d562bc8794eab2066f2aaa597861a9caf2ac859a66f17e55a960e23e83b4cbfc4c26c773a8a341c0d6f890a78f8638b0d1ea6bf858a99ccab16e53d6c4ed53aa8a9aacbfa6e8f378194118f5154e2607f5596ec309a4790653b4c555479b88f0f2ab53c0c2dd02162a328f0f558a3dbca3dd55163c4e5e34c859dc5797e699864aca2d1d57531a68984fd7e812a6a3aae16a3838538b0aeb479bc0c9fb1a1574bb6cae2399))
(k 8 12 0xa2ccc54e5f61041b4e5e28d0b236c39bd44aa8ab4fc53d2c5a4abaaccda615f5528eab85c84adafe51d5616f3b46d8624c9b276b70a98ed624fd6f5b2969d86fcece643c9f55a9da71f2a614b559a60faab97d4eaa18ea9d56d2514a2c1c2968b2fbc8b488ddb47dbcd36220eab724e8da4ca6a8b8107f3ea8a790639f69a186499368a1065d1f43ec6e4e4b54da994b4fc1fcfb4d88e6429eaa4be8a0a7aaada5d16e5b5567da6da6c32b1992685bd8c5bc3cfa23a31d1ba3e670a2771d2c64be3a4d12f5092f2c72db3db4b385591f5bcdc7f96f2fb1831cab97d9e8f85a890f51c476f22acdf46ecf370b248875a387d8785b957678ecbc8e87d878a0c3ed32d0c75a43503fc9f321263faaed27da6caec313))
(br 99
(k 8 13 0x2fe9b907471369f4742945ba55a71f16d5754d2622dcab3eda68e0aab73563b130c320d6e36828536af12d41add0a46cc4cf434eda4c6276920669c449152cac89859ef259f131354442d136acc63a2dad527a166da4ac46560b0c6d7f2b20d0a0a6a94d51f6c32b0d51f6576948a4c5a67a4a90a6644f828eab2fc4ccf690be853e8a9913b4cc489c3c4beda17c6a9f497a56d32b36ac4a8911486564ac598699676195a94479135989588b4ac9ab36ada67a15e4f566d58e885a3a58656b3244fa1518ea54167138ee14a8db4a891fa3a573d2065e46965f699591342d0f12f4473212f59a2cafb4caeda5445b566d58ecc4da75)
(k 8 12 0xb325b3716e35566097de636b73563a4bcd587c4c1d51d0eb11819338384aaac539174ab0c2433729d0a0ea93222674a85989b616ac0e56af23a27e9da66bf8596d555660b72ae8f1b8f8d50de4995525a0ea6db4d1c518da6ac757f0b21e56c96cdd6e59c0e623fc7fc3c48a3abf048a6e6e22c9b7f89ed449ed051d8dadc24445b56c68eace26df20e4ad31968b0cac4187520c9b699e82ae56879ac8f1d4da14f074b498a560eb610ea4db4cf43a9b5665844f51228c3eda446ed33d3fadc3eac483851c74498fa355b9e44988d95713121b6a63072632b23a4ae9a5e5699ec7d6e13d8f83d9899c2ae632b43d626d4a82ea9c12b313684aec31b3fcfab110747eb629e562c32b12b35a9a5d4b4419f71621f0744c514d72b36add0ad3)))
(br 68
(br 180
(k 8 14 0x106a5254236d73f859d1e5e2bb2f4c46acb61f1311b9588dcad4a4442ad6e16f4d8dcac55c1d2aaf1077f8226d7b69b444d3e7d8d813e7d42c6c9eacc47e5a3fd1b09a2ed867a1744f54d8f9ae4d111ada267d3092b23e53626ff14d95c6d0ab752842ac48106d5b85d2566b9b60eab29a15f3d184852e81262d42ac4a0a7a4ae9ab736c6d2ad325ab687d2fca7428bf2da23e5a855293d4a828f6d85cc45794623691559665b47d58cce0e162d316248c6e3e1311f51b4292a47c7d48adc13522b3098a14fa4b61eb189b7c40d1f2c32b478a72fc47ac51f163136f92b2db132068f8a6c0cd395a3c4bd3589bfd6e11ec30a325887cad1e7fac60ecd)
(br 188
(k 7 13 0x10f1ae952cc4bc6ac3e26236d79badc30885a36a54289bc0c53446cbb5142852d44c2354953cc4d6e1e566df0a6934a690a5d12b35d566d5b809b518d8a69345d2267d30add4ad30ba4dd2b26eb736847974a684dc7b119e9854a11d6f90388cc418685889372c31b06d49aad6f2b4aabc186792e8a346c42cd38392195abcaaa5638add4acd)
(k 8 14 0xc32c43fadc599af130b74a94b310da98a564ac95d3430cf54a0b76bcdc5856e5753d88cad2aaf23a4ce165b5555989116f1b8f88ec0c4f5630b988a50bdcde9a9e96723b1fa091fa889ea9662b72c453522b389b7c989313e91b042d44dab12566b91323e9f35dfe1266d09336b5d56b74a8598b326cf423e95d34a69f56e85155aea9a4c46ba57119e9854ad307da095125e4dea2a0adece087b4d62df0d3aaaa29091bb0ade3e1179da6eaad4497a6f6183851a941254adf09b40dbe14bb8c4c26d3b41c0d6e1cc5892547371a629d3781a3e62cd)))
(br 180
(br 60
(br 90
(k 8 14 0x4c52a2cedb0712a8dc7c24ca31614aaaf1ea9967131aa2154e0baa747857c0d1f1ab134d9d43ea1659855c6e3e2cc8dadcd50ab24cfa37d676389a444cd0b6fa220fa99c44b8a7b1b8f899a630b0fb1b83823f2d2827d8dd7d3326a66933237354c4fb0789a7c8d9119893146c98b4e0e1fe55adc98c1c559471b13e1f546d589b5c2ae06698ab1a615647d3481cbf1640cd3af95f615b9531574d0a72acba42cc4498fa24cb3579474d5450951f55649d35a761838d30a7a6a62ab1a651d4d558ea1371b61888a688f1269b2e8931371f05794c49e2e9a9e9ac9a24d5f0b6a2693a6c1cfb618d824e9a4d113a69f493a0657cf457947244752bed781db5ab2b)
(k 7 10 0x256af20e47d2b11f1f6c3135bb348991e44e3637eda34c8391b89a8cfa2367d16d95abc9989f89b7daa4ac8fa5689adc4794e8fa26df0fa7f91e23c671f5570766ac443cd75188dc4c8db7c1ae9355b4d6e0a6a236d4c4db0716e44435d5647af34d36cac07f24ec2b795cf55e95))
(br 90
(k 8 12 0x46d465b66259c1c4a89b8dc7caea3e0fb073566220e9359c4c2cdaa2cd2e11398b55364448509ec2e62d5499d457d33b39661566b0999369ab3839131564989b2ae5b1b8fa4499a168893307d6997758e671b8f93326a47e5a3ea671b8988da4c953342cdfe22d56147358d9f60e9f053b566246c51b56264c422e629ac4c0fea39ac6c4ab4e0ed713633d26536be0e24ab5c2550a389ad5e15e93038a055eb306749b4c0ce2ed347d49c6c1167d388710cf44d167d262b0893a6a54ceab8384d236559f446eba46c24cceaba6a56221f49113d13516a715e17c2be7a755988b3ea4c9785faf824ceb3d28f6d57a6dab2b)
(k 8 12 0x8da0eaf0b6cad5ed508f37d0755b344795635d4619e488c224d1136aad8e1b42163624c8510b4d2ba11e93a69b6232b12233cba23d3136c1d5e950df3693d12e4d9d4419366d11351845c4c1e9272b639f5aa20d1f1a72b14637927130d78991b95db46b8a39886bdb5314a9b446e2628c83a269f6f805fa6a0e372b1464f8a34b4b8c6d07136384ad264fc6da67d4282ae568f226df11e2acfa34ca30faab38c1d9ab1)))
(br 90
(br 142
(k 7 11 0x2a2a0a7aab27aa0c6c55e6246d3da0cdcab92b9ea839d20e9596b0fab7a09c49da3e8991b05d5590746d276b0a7256de3e855c4d26b7a0d34978df25e9ba7a8120e5baae2612669c1c3e926b79589ec4c0d449a568a5fd139ecac4d9460fa5d28a63eba3549cde3761081d865642d1b9b94d4dd3d0fa55e7a0ab3f9267db3d0626d5)
(br 149
(k 7 13 0x8389b9756e6ad7497a0f3111b41ea624c8d96e19e9395f89c6d261274b6a9369a41cb716e93668b715ed523631a935b8afc0caf6a9767a2dc83aac41d56cf1aa5ba0e4f88f41cd52ca4cfb6114b98a6a56ca74d59a54ca988ddfc4fd6cfb35ae91b2ac2685591e6d4aa4c479561a68f46cabb89f69a0eaa70758189b8ddfc8dcde7b11)
(k 8 12 0x2376123711226d50953fcd589855ccc8d91199c1ee34d2268d835a6a22cd2368990b44d1baf91b8388dc7c505ab1314149c1ec614d8dc7c5063707b89f42075b4d8df2dd11539614463e28cadaac336a6a783826dbeff20eab26a3fcab3e89b66d84d589c3c8d82067f4dcdd136a90b44c3fc6cd516b3fc81adede6ad049bc469a053d049b4d2da5391b40e6e57e273d2e89e9747f96f4d11b9ec4444e5e20640cfe9b9bb54da26f4d13741cfe67d04b0a2209b8dcdd136acf4fad7)))
(k 7 10 0x850d589966df13729c95a6ecf2e89eb3c43e564d6aabc14b54d3188c3d4e22244656839fc41a9d5ecd10f13788b5d4635c4de0626cff46c3fa1e51d8626df10a0f4559f42046b1db088ec7d2ba6b4d6e10b8e90a1b623311611a6d724d6e1566d88cad5e95))))))))
(br 133
(br 102
(br 131
(k 8 11 0xa72ac28eab8cc7469851c66da28d4f311514dcb2aa2abac92b4953724a95aae6214a15b7903956e36b23273f34e8eab8cccc4dd518e889133512a228caf44d664a0559b4a358d345ed33bc851cec2bc51ab6db33c6d66331b14614a5568eb15383aa243aa9c262aad1d624654a83578d328c50d4628e7ebf23aaca5620e86595599f88328e8eaf86851afc92a8620e32af8d84895213f2be56394cd649f90656656a50a70c258a0e9a2334d388aac664a2bc1c9aca70ceb14cd1d5721)
(br 141
(k 8 12 0x18f59151226b2a0c94a3812299499477f9f93b56d4d12624d5b308eb3f8c88cd1ca3d6c4993bb3d3459e9a146a1ada264abf054a9489968834fe420ad9fd654d56c5754a2c69a838c8b3ab22bc9dafe8f4d212a095d4655930899426a258a9420d5e2bc5c69aada6d7e8992d0c4749f5588caeea6abd06126c72069fabd3646456d4dbc899a8a4c27caf4993f56d46895fcdc2b4be2fd162c6bf27e52b1d3603ba958e14b4114a915fd1c5fa7c4fd5b69ab52634c930adac858d26ad2cf47a69b4544914c8910eead49a95571f)
(br 111
(br 134
(k 7 11 0x25a49ca1cb55e89089132b4d06421f65fa4c5f95155ab68393851cad4cd444f8bfa3a265aa50b4d0e5a93841abd3e4863a16981a4253d364854eaf0899681d532a749642bfa38b2cb44ca4f5110644e4f8d14ea356cc45797e1567d8935fdfcbe1f6af0938cab4e22449b02fc7d264d946adad824ca556a44a33122fcab4cc854f3f)
(k 8 12 0x9f26c4c52552a9c29e3e14752c264a51c9f98ac420e4a7dabc44844d664a26492abcb519954532ad98892a953114a14b2d495312628ea2546bf26292abec2812667da3e191a0c7c308ad58c6490a3e4fe3218b84d1d5992d34da46421f5bacc94f6284a921e1cd64929328121e264ad26a4a2b4a9419b4878935496154d3258933464a9a655a5f9892117e1350653cc45682fd4cfe2654f1f2a22a66184c954aab096c3e62929331273f4c5255f854cbeab2c6282989d6a69b0adcfcda1d49fa454a938f824d3f3109b4fa9626c7))
(br 146
(k 8 14 0x63d6455a6e63c2450ca1d65570f17e89047ea3599384caae420c74de8ea32b6124ad6b18e4cd43212b8cdea3593d85f827d477157cdd134d24228d33aaa1e24f6102fe4e87e66c290a240ce7f24f93a387f2bd331572756d45322acc70a3a39335683f8a72ff27474cd44518bf0f4959fd5e89ac858c863254d3713754e864dcbfaaa8c18d40d46a6ad84a9490a1e4dc93c354643c93d4521093a4287abd125fca328ec728f2113e47cc9afe8e56c9ea3994c92d1e41e65a234c9a66436507b4c89949d5a16499ab4a30bf29f2699a3d4451a6654c93a668327d0f57a26b331)
(k 7 10 0x10f083988a720e6eaf1515a5092265a1ac8913720d12af98a0458a3a4fc27c8344abc98a7eb19094717ea909fa26c613e8957da65b0d058a0d5e4857e9fa1e2435925a98a04f60afa3a1e6b52aac40e1a4fd0325698c3d56464556333f21a40cc55e0fe3ec16d4e7d99526af0bc9b68e0fe8fd454a2a32dac89bac6b79fcc6cfe3247cac9ec24ef24dd3f8c9b4a584aae9aad)))))
(br 90
(br 132
(k 8 14 0x29a96a3b370ab4dcf640d6649c34d278fa3ca894723f7d40d279eaae9aad19e13f33d5a162a9a6d24678a5699632934b3dcf63f1b27ea688fd463a564b12268f89b6514352e276d968b340cfb02fd674799c4c4984d9271d19e91638a6a6c938dc7e92d51a64dd0a0d7becf469d9e966654910a93dc4358a323d271d08f9fd5634caf49ab451d563f962d714b9e91b31c569374f63a6b9fed65fc9bdc53dac84f83bdbd2371143a8a7b1d499ee9a34c47a8c969819e885292b3a3e9b4725b0f528930ea8f26615f33c9ade73102559516a8d523d4e08fa3abd2623446aa75114756d1f3d3ad2c6a9462b48f4991d15b514f4eb27598a9ab449e3e6ba34538d69124e8f09eb5ea6286668b15350839d5d4b49d1ea32662b448abc4dd5ed74769631b532665466f7193acd9f25)
(br 111
(br 84
(k 7 11 0x7dcb434e4e2b65b3106d4d82e9fc489ec569b51e2944d8f65d23a56922933b82b5264d9a487a3a569b413e8f559367d1dd244d8d328c56a4d1e24d8e24c23d9e5d55a5410e3da8c936aa9c3b93614f3309356cb5ab13)
(k 8 12 0x83c7483d0483c849094d476eb3108120e98a4d3e0fa4d92a53cc45364307a394d4f57f5b44d94e75242912268384911329e5a8598a7cf36924a24a932ae6249429e5b318782ac9a7b33d3e29b254884c6422262166244d313ccb71a4d0a3c969a44d1f1aa2b71b3129b259698424a9f0c2ad96cf44c50a44c91a697143e4a2151f44ca3c943987355a9d4a056c951ea308f9294f1cd4eab67d44b35913615a8e99f514093115a237518ec1d26236545aaad27a3546ac1ea31d43ed62624f64a496e29f2a2ad2630f2429e82446ad515614649cfe0eada8c76fa2c45f89fa9a568ce932c5366d2662ae420d6ab2c6938dc1e8e27c9114649a368ea4b5d27a24a818e8a32ac1dd0293156cf56d444987d5463a23c9b878b8a047127a7d4f84f5266d146cf56cb49349))
(br 141
(k 7 10 0x159067d453ba486bcb46b99f5d28f4d2bb3d0d73d8a1a3c3d90f52a6c295a6d72cd46b3251495052d558cf2b27b116295375313e4889f2464e4b53db1a4d8e23c13ed7aca767b0a92e49dd251ea569c7c9f8ad51cd74768307)
(k 8 14 0x4ac93075598932ceb28f0a52ce8e1268f2ce5721095cc6d233c968599eacc91ac92b23e2a657492572590b54a4a4e55847e5a7b5c81ae8f369672729b2118e13196ab556263210be986622ded749eb72d47964908ad1224c4c28f96d249388f14a42b5c214f6ad9687590ae64a147928af95aac2165656ae45797d388792a51e24cbea9b47126a39e5492a556149bec7438a4a755cc860ed312d5d57252449d525265a2a49f95eb90cf5ccb687315680f2b333ed20cf116b39edae5a0b39fda45986d58cb6920755988b67d26432b6ac0c296675585d52d0f6a730ae54625b5927e90cac9684b546a7548a35ccc5aa5752d2ba33e5b6516fb69435dccfaed44968a8db52d989e409167aaca31a650d2d528b2d442c461b7cb6628f24d24968d33aae64b0f))))
(br 132
(br 99
(k 8 13 0xaeafc179aed368f3715224cd3528a6aa4f71f13b1273f5f94d0536a65f559cc25b49a6a7e9329a3993d11d36cfd26951562ac48ac7493995507148d1d26a58f81f54b2d89b7c1469128e24526ab2c69a102ab6789399e9123d6615d2444dd1f49c74db4d4a82351ea30ea46d550f0bf358bf5989b2fdbe0cab117430a349e8c23a9b51f4752c943d8af2acda11d27e754d9664747549c7d5247d3f07d47acc7543d622ac1b69abf19f13033ec75924ca955c7d22d5)
(k 8 12 0xda9ea9aad0b16aacc8f92607f24d5aab92849c7e3615a1462b52236a951f2559b4c55a6e06723d274d5684fd348529abf8d94d0cb2d11f4848fcb68e5693347e3ab36aaa45184dc6c12536ab546d537847a1411f55d34daad4995314d559f6535366d0a78f84fcb5495364a89a391f22613ea3a1a3f250a78f8459475392a3d1b528ab50c5494a8314d54c74225161576f224a5a19130f6528ab44a8e7628c5857d2934d4763e939fa457edf127106cf2cdaa33e3615590a3adf23aad7d8852baa512adf01b66eb1a6850e8f4d4a85766e5355d5fd1d4b1b0a1d34da0db4d58b54a693767ab6321073723c28e8ebf093184da42850cd7499b52a52823c4db8a144193ea5143418a9a4c54d26856b9b5634d2662a7559b856d4daecf04d1b48f528910f4b880ca81a8dc4da545232756ace4aaf))
(br 84
(k 8 12 0x50c6acac14e2ac539070d5894d5cc860e4cc0be854f8935cc7e36d326e1671d8690f10696a3b0d11e86899abc3da9ccf96ab686090ad2af41d0ca8cde3615e4b51d59d4416f2bd074359c84598b3a488f33caf2ced22bccf29a419724b692b390cadab032b628c24e8f59126146a5a3d466e1ec968959e8c69b34cb191e29536938f83f8a8c7d2a5f23624e3e899dc096cac967b49a3c4a8da2e88ec6d9e4ac959378d951969b52646c86c84ea9b11e44d2611e6f2a23695132a4e3a57458cb4a4c865629321151939474fd4990daceab36ab1c7d94e50d3623a41cb44a9072109b8fc6c22d4328d4e8984b4fea541c34524ba51c5d4a81ca7a125128352aad7e4843ea7c98c3ca68d325b0f8fc6c17c95a3aac26cea3690f96b556225b3109b28e62bf0cf1d4634d85291b490ea8ea55271f13629442a3b3149c4d8edf)
(br 144
(br 99
(k 7 11 0x544752352325028d0b3fb697246c122930c2a39fdfe32254a3a3adf9895324e99d5442848a4c244d6a35287559d1e4abf27e2c4b9296960b952a4d0a24ca39261cc931234d4aaac524e624526a56f82561e48aac4cacdaa27ccf0859694724d1b31172536a651c8529291499a6a508d48ace4b1f11a1d434eba61528734cc578b152a4d0a12681a4449a543d89167aac49d5d45926b113292acdab2b)
(k 8 13 0x9dc34478a5878b5c3d62354224b1a3c3567431aa57656143679b495a872d9285d1b436a1e8ecc408544a0d4b0d0a394b0da1c6ca38536774f107438683aa6415d41a5686cf04d369224a8a49b5634d95b5606af1534c886a5a51a95722e4a89135914647d1c4789936a956615658c7e3627e9109e578ea43522a50a0a7e7126581398a9a374714ad7a5ac4a5886a9aa530ae60ed31550df1d4a8436aa89528a51464994a8529a428a32acda1d4a305f86a9c6d4c87f2ac9320ca352d1c2ad121466f2924aa4d331d10d49849cfcf612655a3429e7f0d8391226483d263a2ac5fd270d126459195267e6d21a55a246a946558d51268557c1e8e46c2ca3eab085449330d52a457e08941d0a93112a511b5512d8f8a1cb6630f29a5364a2d32d1a74d8f80d542a9ed2356932d1566ad36625f4499566993f4d83d1d62df))
(br 150
(k 8 15 0x15b0d28e56cdc5ca762b51d1730f98d0c10b31a18a5172ad13faca62d59591b21a5b4b4d0d378da14246920c3315cab49b85cd64b49234995b5606af0daac861a491f2c4294612c733315c824d5aab14a5695111ea55241564797447966a35922522b30b1529125669a0a530962ad15351d6bc6b5ca3c3e62b992842ac4429731f8db4c4c89948859d64f221f510b35921f49047d2499a8a454a24c4c83fa66a359162b942855a44559626d23ecf23e264afa88cf58a148fa1e495371a71f4291f21a9ba3f5148a963610a2cb2b474da932c298842caed247d2ba4ac421aaf19e0d66d1caaeb223d0d47ea2916ab1c4d898a931d28e855f8c70894284350685a3afd4a568a3a246d2da4295b3107da26854f8a70a5a9c7e1f692865a63e87844d46d523eab56d2562df)
(k 7 11 0x4cab32792b4c26e4a02261aa749c7e7e24c55a244fe1aa593855a948599b7c8da6e26f2786883e25498e84cd124cd4367b7c576870f92abc4763e37c56d4a6ac9c0a549d666f1b8694d1275fa9424e4eb326646d0f36893aceba86971036dfee3274ce9b595264ac7)))))))
(br 103
(br 111
(br 125
(k 8 13 0x12f2931f84a94225aa25e90c348fa26d53a84b4da1d68a0be9399b563a11e4b5273711a212751dd271356aa448535848ea175121748ea26ada8a444189b17d5246d2221b210909c52659a7c2ce42912121135590a0d4a2a41be3a910abaa9331bc36a4e3b214a91b09399c6424e1a26e938daa497a6e27e9ba4e370956abc908505371b13d8da3309a385265a99c6d351098da42a54f81ab133fc255ab10ea4b63e2faa8db41cc5f2a2b49d6da938d89fa8b1f18d5466b1b4852227a3eccc5666f2d1aa204d596c4c4b66f21242acaa21ac3e94c8f499510ee934887d4b53d3dc6d3e2cc930accb527132b2226a90a8c4cb35949c6d5a2ac4789155d24558ab54a934704ceda9ed4490cc5524b44ad4573a4a4e3ab5)
(br 129
(k 7 10 0x12d48453aa48494790c642428ead45aaac83a188eabcad23a878879e556b55383a90d23d5aa915a8ead5673110f5891d1313ca5b0f01adab2d46d5a1ab4b46e3a935a88496a1bc86a4d52ad0356969354c7499a456713)
(br 137
(k 8 12 0x46c8f9dc475639991d2b2a4967525aaad9683e93757cee4b53d0fb35bfa7c1a6d22a6206a259ac93747c50aa277a4ab44def2546931d8dad40d70f2b5621ac52ca49aa6b96ab51d292565416aaa70f5aa8ca8a1246d2d4f92d8e85d2161e0fa87c6c2831b8794956cb42b6366ac25629b15a2b55258d6a1aaa911da58d53dad6662b47908d2055a0796ad6d3eb50932355aa99689f29a2053746a44498d52a2815181ad035148ab612b3)
(k 8 11 0x489271f092d4523270c6338af0ca910eaa906740ad49b9e52613754a4c27d6a495228113e2bd2749b54b74b11d11d8fa4d5212640a451a27c47d271d5a9ec90891ba8832aa912343175948c96a22b4152251e6ca4491d234ada8a463e06749ad4a9151aaa322b35192a464eab24e16a9f9b85aab41269193848cfce66b12216a734ce1e2a6b55697e3e0734fad44a835d0d2250d0d4f9438eabe0e24c0eaa9b18a3a3aa910a1534556abd2737242549214744a90d42a7c54ab4494c618ea29157d0c4b6a64886324d5243cad58c7d371b))))
(br 99
(br 141
(k 8 14 0x25a84c9451d0f475530d15612caf9228ec9c28e3ac3478548a8dcd835fc2a485acd8d269f1522a5271d029d6448c952651d1d3737127498245ab471af075bcdfe8e1734756e4e938184a9521d5732730d1e214216f29eaa424696484c21453aae50a1d44a9aa428853ade4354eb3d54a4c3d97242952c34dcac14c4f6baa10ee1379ed7542a91414f4ea9b2b2a4a125089eaa61a11ab509b3c8fe43ceea9bcaadaa28e095de56b4735a4c2f251e1b5154a6d0a21e7d0a14689f43cfb090fa2147d4daa435a4547131272156a54887d8c2a66b6ac9c4b4a6c25ab1355848d2c48a5c10d3aa4d2d42ae41b4756a90d2267542aa53615627a95549ec8f0f210faca5a9b5c84acea9b54a15871f)
(k 8 12 0x2231f24a8891f23b276aacc5a8485070f0d7276a842c942a50b11619113545a8b4ad4a91695a8f221d536b6a8a91531116a2e65b2547c9d672b03a8b992a4d0a2a4b309f244f296aadaa4b4a8a45464b442936a925a42c94234a0aa52d55b561e294598fa488a3db4b2aa2912b6a3ada25ea39ad232546a8c28cd625e96aa53621ea913eb12ba47c7db2a4556d584c4c51d0f12242506ab89812d41c36d74f2c72b4790d52c5aacc52caba3c4c2935d4f56a53452c364223c852965b2b889191528cacc4cd2da58b51472d358951dcb50a4a9b479994d97c24469232d55c4cae895908955b68a04b54a3c55a0c23c935a952b3b184aa4c50acc24642835785491ab31528f96cadab03))
(br 129
(br 81
(k 8 12 0x2361ea5d0c968a735d6a8108d5896a568792fb2d546b64769623b2f45a3ca490620e86ab15a37846e8f4335e420fa4cd5ad546e13192a225eb13c85450aad5665a2cc53e8e6bac64223a4295aa754c345a884ab43ca1296ad502287510a956cb61a11d3cad49794999c2410fb5a0d6235c6b568810872055a4959cb5aa25f0915b2d2128e92d87ad451e128355851d6b1d12e3fa4ea3a7a2154da8ab4569095251d5a9ac51ca11864255b5193b5e3713)
(br 90
(br 149
(k 8 12 0xa2a7e126b95785cd0e5aad15d3e95a96a7a0ea794788b1ecad29256a3d5627b5d0adb288f9ecb5731105767a871528d24e8f5983da3455c868f5595706f5991e2e44d44f32790b92684f49eca9ecb4134b959cfc2e4f2093490eab935abd2609ec456647d6d6d2f29e83ed762290d2516d515e1ac1c68ed724e35c256f327a39471af5749e7a8f458bc97c3f95e6b2f293a3c234be55d1655d6349d1f3d5585368f8d24e2bc578b9164be852b42ca4e8fa3de42bcab97daa0bf695682dd5d2747cf5271b)
(k 8 12 0x11d0ad9edaf111724788f599492e556ad15a25a84ab41e50e3da85aa25a848a1cb572ad11d15b09998a0a7b6b9383d87bb38b393e86ad96b5450e5a27aa0ab64f1b4991106b48b5411ab95265a12f7d84ab557130b0e0d4f8e92f06ba3e92ada8f2d024eaf098e9ae474f73d8d847cf44b4f6d788844e8f2f4b49e8aba393d49c75aa46c989d53d25a98aa45865e4441f48188d965a047986c67b21d111267598ae42ae66a2a5a475131271b9ec255afb))
(br 84
(k 8 14 0xa515621a6723567471f61692ea9b3d959130895e4bf2b42847572fb04a90a8b58cad1f1b21e5c8b312d5ccad1e4348d887a572d5c8908c3b4cae1a890a728ab9869d50b11090a2c2d8ab33ae6562570d4b42d32f21f2d3baae264ac516562f2958e833a3a8996ae5f624c8b3ed13226869d40cf334bdf689c74224da44c44c466623c3a97c368ea1545ae5a5d1b4ce89b4949a2857a5b490933aae6432b59b54578536570d3ec58c08e493a90a87a1a361317da574b2168a07a46cf65ab94985b4acfb222b91518996995a5e516230d22602d8ee7a937dc6d86222a1a4c4695b2a31349c34a291a3ec2fcaca18b61d4cf1349b54338ada565f2da3d66ad)
(k 7 11 0x1f612ad728a566429395a1444a122566d4a8aa92d6bbec5c8b996cac107214483ad1449c85730d42c4490a32599ae13d2157248cb45c92224c3a9564586db29ac8e8ab1ad4336a0d2b2195b5440895a0ca786898a56935c8b2d24206865351bc6c6522256a1a4c8524448d2449ae65a46c4bd028dbee12ad))))
(br 132
(br 90
(br 125
(k 7 11 0x11309755859d2d1f2f038a5e3e151b6cce3ad527a23cea039ccc9a9e9ed3e44dae12655cccaf2269756c44478ad2c53d15b134b93713e4bccc07fafa7e6b133d93d2b6536924d6da9ed4c47563ad8a9a4ccd1652447cdc5b51d4f5524297caf135a3c4d2647ca4cd489ada58d47a4ccc3891f3711d4d53f3dcf4e71b)
(k 8 12 0x1162b55783244568736ac7c15b5111f3d0b1a38972142da9b27a889749e7aa36b839b5c49d1e23c58aa2852af276ba8e6e1af4d12ead2c425d5b51097569633dcf63f1b22249d5a525276a92713e5f9374d53d3bd8c56a6a4f6a7478d8204d533c9d660b335e97250a4d85539784f6975392a0435e5a9284b5af4ba4b5425ea398c9f09fa5cd44d6f212f2f6bd4eda27a9f3dc6d4624f2f1472d1468dcf44893e4f6221f5462042374b49d023ecf55b3515a0fb331231ba383992f4bc6dae28cad87d255713))
(k 7 12 0x1aab32c69b8d52f93d2b536214ad61c6c2b62211159ccdaa08ecccc32fd6cbaa226ad244f8ad61cde36fb03eaae5e1473788843cfaa30589f66a85292a88a31fe7aad8d9494b5ab13092a6f27598031ab64b534d892a144dd2524a9ed2d274090aad51b5e3626620d339ba368508197824edea5a671d9b838cf46183aaa2c8dc527378dab5f6af))
(k 8 12 0x9512254b546b95d4345452b432873383925095a8889256422f34312144d650b075185450a5464b434ad371b07b2ac2b68a86a9e8621a8510a96952ad9595d2a421d52ad21a14e368583b0c54692242712a427cc23995349839254b4a49495e6a68112dac87da0aa6d52f25e66a2da5e6bb472838fa48a891d3e2a36d2f25e6a341a9c6e2652456d43a8d642f335a9a661ac77a1c1c2f85f548532a6a1b5d2e2352d39c7c256b2a49592b43391653a983c95365a18af20e5f29e672b1724d6b22b579a49250d71f5466ad8d79ae8d528c568fa12ead298ad354ef6396856d2456d8c8394779a8c4d56b5)))))
(br 88
(br 163
(br 132
(br 166
(br 141
(k 8 13 0x2d41a657a151222c7db7ca31a685529348f91ecd0851a66104b30aa54a33485449f45b571928ab28c2935f5c70640d43b6a6e6e0c6484b539e0ca1aac92a929324aa4b4e3e26f8f051c9ef292d7469981b6cd4a1ada23ed331ca3bcdc45a56e57d47498999cad8c72baa39b89728c5f8b3e655e6da18a123cb895fc6d0e4a3344bd6e4fb4c0df2f36b1c62e5e27ebea3898abadab72bea37da0c39a064b897559430259366d9bc0d5e0c69515e4f8929b52e856988525c9392e2796d5267e24a85579b546d712e20cda0be8f9b55624c36aac3f89bc0c9350cda9b6f805a49388c242a5c6b9b54644c26cff1f13328e86215ae215458fa5ca184bd9e260fb2f6b925525678f9b5a6ad)
(k 7 11 0x59e2e4a63836ab4c75163ed31430adb795b6ac9c56f320af37ca336de68b378cc0c15aab3564e06d56aac116559b55adf0833686d6aa8e32fb2665753352d460963f9b40fe9723e3f9b5a6125b8a926d66ab5560ab41cbc9f10613f8b4589f9dadd8e2d42076d55cdaa308b0a3598d68336b1dab13))
(br 159
(k 6 9 0x40c5f84dc953d40c92a8dae322a49839ea4e3f1b0756f91b428458494b8da51b7d5a16ab6abb494b5aafb)
(br 89
(k 6 10 0x28c11aa338cbcbab7c34c711945191e459565a368a346c944588b3696924aa29d48b1061be4b25e92bfd166d69946ad15a3e86f4bcda25afb6f892c4d8e4b552d5)
(br 173
(k 7 13 0x9ac6d1f0a9a8e5e6f93d8d9c43edbe8da1427a9ac6d2644c52535b4d4c81bfc9ac6e86156fb96ab45155a96b5463971302baabb498d826e378f2e228757a49c48da3edf69c944f63626ea325adf46eea14666c6c9bcb50a25f5d4b5aa236df236cd2364b48d91b429bf4369dc64a891be9793d8d8fbba8df46d0a1be51c6c1fe9b6fb4e4a1264db7ca309724a9b1371f7f84f9755a52f4323e938db4d5aa5)
(k 8 12 0x10334c35d1f69892b5c87c4d471b13b2871b237135188f89e9fd1f89c6da66b22c4968650dae37ca8a7b1b8f9430e32524aa1ab626ab11b5b9060daad558d546d46fb0838188fb4c9ba86a38d8a34948f97989c6cd64951f2371345845adcdf28df6a528650e064bcdf8f8c78988f1beff7d91f44c1c6faaec6428cdf56d246f836a0d4938cf6363ed1b1466f93d8d9c47da368525a6fb55121437fab4b39ae4f687031aa4f6871b27a54d2f50c5255a9ec6da71f26a46e7a42838d0caf91f1c5a71b56c4c355065693d4b56a2dd9a27a750e2ad6fbed2f69)))))
(br 102
(br 140
(k 8 11 0x146fb083aada73324a1572b1dc836988b262ae8ad332a3a6aae2628c5355aab7dc9c4195a4fcda26c8323d4a15b316f95d17db4cc6860adccd14514c2b4a94b792b63856cae8a9b9b69b0308549428e0e61b894356d3fa08790a38392511649d26ad3698410b130da83328a324e959b55b99a6892a9492d6d3f06d3c8cea946d308369f7334dae88391f59e9b910ad83a9a41cf256cc1a064dd474d15751c1cc37915b4df8a41c9ba0c83ada2528c69946419266d56849d5b5b2576d20651cde9b99a2c6c24b3f4c8a1a574d8184cc1c83d1425d0738852525339b532ab20eff69937524a290652a0f79574a1a4aa4d363721)
(br 164
(k 7 11 0x1f62ada72d041dff3369c945693e2b445c1dfe4bc5465f3181c4c44d463fda623d3625c1b4925a533311a70755c3c2bd3f8392541c53433a663e2652e26492d4e0eab0ab83bfda61531b6629917da1a574d81c8495a6a57581928710e2a558e5a049e2cd72b47cfb9f890e6423c8d528832b4da61a6820d5e20c909ad2ed330292a42a308f5194d90889851a3f026792aae0f1b)
(br 180
(k 6 9 0x15b29cd398c3c40d323fcab838ff34c839074caae57210da2adf615aab1fe1b507559c455a9da71f24e878ff12f87a4f61a0897b1c55c43d033395a6d4caae6313)
(k 8 12 0x12e4ac51c6e0f45083c6e8a47d4d96d4425a21b5d8da26b63ed1f2372b9fd0469a562373f86846d551b2aad383c84556429382694eab698b0c36062ae51cb420e1a55c9df689cc425c5b6366d2a2bacc53215181a4f3110653c869a41cb6a268fd344cd0481a4e44e9a6742fcb53331ccaa4a0a6247d134c69a44cb0ab71b089d46374d28a1571ba8c1ca2aea44d27a68fb34d0342cc4f2086c6e8247e42970a8c6e8a1458daacaa88329e8ad390c1c40c4d4291343cda1f4750ee44d0f4d9b55240c69a074504d93e34f240c89c9ea21b43e8e4819a65990cc5320d387cd4938792575b8daeb4110786887c0eeb310b7819139383489a8526507536375107fb4e0e41c98c0d0a5947fb4d1b4cc851379))))
(br 90
(k 8 11 0x42927a6cc411b458da43072266a91f6f89ea9a6d09536a5e3637c535a721036a569a2836d1bf4d3ec6e0e14623cc75b87d6fcc4518674986ac0cdf4d9b413eab8d8931b4499f48da6290a35a7073cda456d375b6363ed1f11e3ea94b6c1c46890df4fa96cc50a4b46d6a91f44c8fa2731095d4c869aa91563890f29a8392f1b5187f15624c9b8d9f5be24cdf12f036a92117d3ec6c156d38f90389833c7c8f0614f913339f6374d09b36b55520e28b2065a6373d4b419d260cf4d09671459b49349)
(br 84
(k 8 14 0x1f71b419b42364dd2642ae9f433a34518c70fa1f5071b6991b106a30ee22d6622d1e21a651f446c966d41ade0647c4dc6dbe1a6b708d9b56e8315d3e89b1beab28634e3f1b3699d2a055c6e068f0d32370341a8c55b7d1b4d05597cfa0570e42bcae3d8da6cab368d3242b31664595c2a8be4f48aab08351897698819be8b599bc51855459f60ab5117c8326283c3d562746a648d889c6d4627df611f2d485133ec20d2d09bd35071ba8853d36430d086adca7458a7518a6a1b2f21a15f2b3ecdab741cc60625b1f2da9691341cfb4112a539065356989cc5a68529240c7dc6ed22933d262b6a148f90f9891ba49965a2264847559b1c4dea204b418eab390c0e1a0ee46d0659b1c599f6df106909f689841c842f3214b5075186c0cdad5)
(br 144
(k 8 13 0x2f307093b5452d5d49daab39589728e36c70f2177a9c7c46a9b0708fbbd0c54e3e5de869b8db7c86a769b8a59588ca5623e6ed559846e32852632d0ea5291b4c48cd350b0d089bca322553214d8da6c3291986a0d6e18d1434ada45a7534995d35aa6d5791b2ba16fa1a9f3ba6c642651a27743429195269b310d51b56629f19a6836a64a528653aae8598c35462cc2165aa6cc5bf0320e2e45ccb54a14a7112b8c8a55cd34fa468b9494f2464a6a0c4c91ba6d241beab2931ba695d23619d574d4ca542374d0924adf47fa375da4c94dad3)
(k 8 12 0x31c95a620974192f14b1b5795b4bd1b51de61a46c8da0ca6841cdd2b8dabc53b7c8d95a4ecbfa6f1b6ba8e33030d7958b48afbc9af1b8385cab44b8da5c856d86d24ad1bbcd363e295071be8386bc6c93a372ba69b406d41cd25ce64621af1bb4ab632d323e40e1a0dac2c7c819670da88638fb6f84d699b469a0685988295a72525686e6425c28e0689429e469a8692869a1733315c82154ea1c0c215a71f036b7c36caeda1b67b1bb480a1a5cb4b7d5aab31da71f11f69c3c1aed331c56b7f022b437df76d0df7dd8ed20d38f9f634daf81a6c6e932d))))))
(br 168
(br 86
(k 8 12 0x6f24c559aa46c934922626c988de9724c89a66d2126ab08f87f6be3d2f1ba4b4c44e3628dbe0d69747c49c1da6850a53090a44cda25c6908b599d42369b22ca3528fb44d2e611f6899133ed26226a551a15be03fc4c9336aaca194d6b8d72d2df294aface1b5aea1d362624c4989326cfea529292a5e3f1b69c2447c89a5c20c8f8dc1c24d57693487f1a655855a4cd234cea970938d88da4c8dadcae23e8d9dc3b8be7f559b53229434d4a4b8ab34cdb1f0ab89cd46986d89834a5c32a945c69a6d8dc9612cd)
(br 135
(k 7 12 0xb5a48d384c9441e622249f8a337e87099283fc69a961325aea346995b5263614b61898b4d84d59888d86d69a964b2d096a64da28c9912d81b54f227e98a8c8d94381a24ada6283de50a2368344c992263128994f3105b69d6e8656e3634e0e8508381b55530d)
(br 107
(k 7 10 0x4f46a956215466d14d42bec25d361b54612ea3898a69b4519aa977dad421b4d9089b25daa2546a9b44b83fadf4d3688552a0e3626e6d23649a3486926424da04d8d85718e1ab744a143686b42a95470311b29b4b90849a34a551884a556e0ff1ccab4a9b53241c8fd1484bfc44c34224b64950dc788d436f212e792650925a89a6c6d0ad3)
(br 79
(k 8 13 0x21441cf2b50b534e3e5e62644c8fc6e4b090df536366a83d5a844d1b3aa941356b4d23e89a372584cf40aa896f96a1a6891f669cc444cfbb6da50a29aa952cb42963616e8da9aa907704496eb6839388f9355e54d89a26368569c342de1a3fe4a112b78f9334249910a52912a321a9b88b26eae4b6c292a9ab741c294e66387724dfedf8991f23e2149924a24d09429335b10a2dccb4d89a5c47e7e34c49a8cd24dca6c4ee2126215a65b10a69ccc0ee4d8691ea3ada240c232c96121074d548d328c92a6e4cca389dc42d91634d0a51d6d12a50a9265fe2648951c1e36cd)
(k 8 12 0x1217db7d0906f3fd1a2161ad313622d6e23d0724293add8616e6fc7c90c1da6cd086aa48569a120750d244a15f7210ad95725a1899215f727668d5086c6d128529a4293225a2ce430d6a842cb48d9b56ea910d81a26434978db1c7f88ba4f0d5196e4860ed314d21627090a3448fb16f1341e9a44d0712e7912e89c245b91b579461f6af1b434a8c5a894284116e7511b15c9a46c571cc7a890fb90a37074cb36c683)))))
(br 153
(br 135
(k 7 12 0x9ac4c5693fb2aab250cd618adc6da61564195b5e4bf1b9581f43eaa6ba96d6d7989a0f410cd2b6d215a5f8d8df1861dda71b8f8266ba0a3b5c6c4c95b2f96d6c668cd4c87fb355b698985a830b4d4b2d146294c24d702cd15a29d470992834e8a34ca38d8568e33555b360f492fa5a9072b68a0d3a4d14ab66842b7d253542e546929bea51715c895d0ed2a4ade5b31)
(br 149
(k 8 11 0xd50ff4fc8b5bad4a69aaaf113a681b6d6ab11f338935b8a9b5acdaa16721928b723e930bf3f29636c71430b942cb55a49c41a4a47e9ac70f242ae56e29a17cafa59525354b5cc84214a98fd160e4848fa5a8504cc842fd36be9fd742dc852f89f2bd06a98db4cb488329caba492146d6904fa4ca58dc650a23683bfd320ff494641266d55da55a126619f7370933594d41b1c83bfc524c224c5355e837dc6d6ecd)
(br 86
(k 8 11 0x37c47d7241d1b8cb4c25f492e626173312362e50b6911f5584bc4d1f8dd25a64c444d2625d3510a9334da412649b8d25bf2d0933686d6a91307749c7c12645c7dfe44c4fc7e36a5125a191b898a6c963e9716b4bc92bfd162acff4bacda70906d24a6244c7fa66d21b5531a4499841a434c7d576910e34d2630cd32268faacfe2ac47ed21d4eed34b91346d4649a48a2a6b072362931b2ac5253149996ea46e8a611a69a927698c88b0b711f92a4e9a6d1257fa36a51498d88f9f67155a5e12cd)
(k 8 12 0x12112f1b0ff89a0ed307fddd4d5b8b32a5aa1fd4709113519133ed6e0b77dbfc535f6af8d87f83fea6af7dc851b83b3411adf34d522ccdf152d31be8d908d524a83848b71375bb0c3fe3e3fe0ed30ff2ad379387faddf607fabdf655c860e8366d548da4206151a94d511f69a16125a424cd34908552c256a112a511bb491b1ead41c52516b4d5bc267a46c59adcb51f698a1434d133ed6e6fa36a51be3ecb78496a2631311b69c7d0a0c789adc44e132514b899f6df032aa6931b52dc65a2a4a30a5a6a36c71133fd6ed314655913113b4cc56a96b7c0b6cfdf6df34e422dcd584d5437cd308dc4da6855482a54a83c6d6a286b726b1b3542963618f135bd3613713e80fb4983a8c26f4d5b8a6c6dbe558ab07dabc6d4620e8b1471b2aec71306fc4c526b7257f9568db4d9a9f))))
(br 143
(br 105
(br 86
(k 7 11 0x5364e56cbfda6371914e4b91b49ae4b484bc6caba48236935284b1ad2eb942cb44b9454c4da46c29ca19275bccd163225a8ddecc084fcee971fc93450ff0fa48838714b89336aaed2cd03f92f4917136949b4d36364f4286979b6f650c4592f2fb4d25fe1bf4922c2d34938a5ca589b6f9160e37f56c6bd252e6d08ddfca9d6d2e52a168b09)
(k 8 14 0x3348789321a976b836a4e572109395a1e22c6ba5c95a4c6b97395aae426719a96a1219a86a9e0e5145a42e6e3452fa4c86844a33352eb415159a968514c8da4bf710a55ab5e9a9f8da1459a0e5c8a69b49f1ae978d90735d261af1b10766c85fe9924284a8a2a68da6cab87b7c909099ea1a116534259a05b96d6c485454941e509a2d34974b16a0ef7fa290d9094d84cec25ac725b6910a4ad14b52fc6d3e4b45aa433b14d8494d436422165b4b03b4293229a8529a7f4a8b5042d349a3eda55b4fc6dae04ccb4d62c32d45d6c86cec4fec2af896d06b71b878a4c6c8dda4293615356a584b0c9c8c907295730d4289329d9b4521a23699668cd2d495a6c841cd125a50a214898d8b95a549a6cb656b7))
(k 8 11 0x8da7d0f1f68d825d371b6b85bc6c96aae1eb521e0b7a6c250f89824296d356ec31aa1532f292d590ace562569313f2f847a5e1ec38db1c9089aaac46e5b1387898899b4824a6d13a4cb4899f624d5622d670956b7c149a2ab70f2b6a4cad6e25ab1a36b725a84a36ad23643456e831b87a6e2622ca6c6d1315a937d883c6c3f8da425278994528a6d8dab49aa270f25e8d887a36ad36839c3cb0a931b83cad562872142445a7e9687f22e4e23ca6c84c78dcac236a4d15160bf3f3fab49f93f9295312e4dcfe361454fd4ea4cec4fce72b145b0839a3e931b83c3d86cd))
(k 8 12 0x2564aeb64ae931b095c9d03c4a934506acae06264d51ab139387d3ec7d8fa9f06da686d4c9ab2b8dda49591bbc895c0c9fabb1ba483fcd595c0c698d589c9ca49f61a4796b8d3149a69b4a595c6ed2b5146638df25e152b36a9a63558e2b5bf1315a4496152c6ed21f695c5c4952f699bf1315a16b252b4c254895c5d2fb4c6e932d113978c78d9270db1ba68c4a9b27aa88da9449c93a8e860c789a95be2d43ea9636710a516eb5938b58dd3444d1b26c953e0a6c6d5e0db4d5aadc2dcda1272546a8dae14a4925e3f89224d566d09b2268b28d4a44c2bbed2e146a50ff1d516b31f689a5c9246c8dbec8dc4c558ab26e378d156599477f36b7c7f83fbfc20f1b1b4b9131454b9d49244d2724c92bfc89969a183fa5daf1b36b4d5b09)))))
(br 83
(br 153
(br 105
(k 8 11 0xa92161f314ac889be14acd568a69dc214a956c456f1f11a46426aa291116a95685650ac3122b716e52ab59b07107488df257112a2988ada4c1d6a24422c2f9ad5a85083a451ab312f44435b7e3e988ad83ad68a8116e3c81d5264189d9dc279d51aad5494b2968728c12e965483ac1d26ad5a8839d48921e495079582fa4d5ab511141d1a234810938394a4d04b16e0e7556d1414b132871f5955a10f311312da261e223310c2a510625a26572d42ae4096891e4915b822d6e6120e6f84b63e7f5ba454a1230713e48a6428a566a31f48b7d1a2b20b27f1e56e911225292e996689f0cda1c1c2c85f3cadc166564be918f90f83b7d6a2d22048f9fcc261a44a591f6f85a4c2692e60eb52ca30838a5cee11f2f9c5161be5be26970c24ca94ac91fbba27073fb355aab)
(br 129
(k 8 12 0x66cfc0ad55b367e0cd569ed5f4315a055cfe8aad66c44a282b49155cfd9adf1663d88895ab512f56a1f2d5c84695aa911145ad4a6ad288b35fe28622d5aa50a55b896a869756ad5571321e20c9fc743d9570f5b8cd19a751525a8b5172859683c932ab66c3e220e6cd03dabcab66a0c2ae5b0f475be25ab903d9fe31b1155da4d23fcaf43d115cad408ba29863255b343d9170f645c468a2228b7f85b12d889ed72a956cc40b53fd263dcfc19a3b498ff3dabe8608ba6bfc286a6da59b3f5b82364215ab996aa42935d4f4ea262ff1655ccb55ab521e2b462eb2599f93f9b89fd24a4aca2bef34d7fb36232b)
(k 8 14 0x26283d14438f66a8494b28f9167b25cacacb3f0f2a88d512ead30cc45c943a4c1d56b507b5680fe653dab55211d6aaa43563eb55981eee34d3546a90f12ead15a87d2556b589c24a8a5a3551d5a8989ec2626396b55461754b545329fe0aa7b0f6832aa2a33d8e9d5aaa9039d44ba1d4791fe277458fcfc8991d8f80a6b8aacf35992d451a91055c952206b2ae4292c1e8e2a63ab559b7c6f8b8b7e62519fe0f6a32b24c4bca92acc1e1e0f67f9b9949590f4ae0e50c98c444fe5707a291f1ed2b9b9cd86264ad11f50e7e2b49998c3c2a6792873f87c1c5a41867f1cd336524a2948d8895a619f85355a92d65490f21ed336596cac50cf226549968b70c2ad84c4d56cd)))
(br 158
(k 8 12 0x44446ab4564b24c55ab515a96855ab51d5aa26df1695151d16926e86a8c6fa5e88d1566445728d11e2f3314b4969458ed449693195da61a50d2b4bc0ea9b9fd152d5cab552057ae662ad0ff959ae34c5ccb55b1313f959314ac9f9732d6b92d56c451d5ac0c0b74a89d87fa5add4a25d5a27c4751eb35ac7da645c6f85bd5d435355b19818569461ec3da044baad6ad70b7698a5a0456aad6a16a8151d1e2709)
(br 143
(br 105
(br 144
(k 7 11 0x2ac8f122b70732dd22a509ab514352d455b9722456b2d11e2dd230d16a1326fa441d532a916a8fa284ca5c27d1e0ba914cd2c50d5959a1edf558aaa56b3868972a5728d1be4acb54785a9c45aa3c5295248adc25cea12b839d4e699a2883a444894a4ed2b44ade1a25d070ac9c4b2a516e6f9431252cd660e910e64894a4ba6556cd)
(br 150
(k 7 11 0x186912644f8b5295222453224484ad4b942c944496a12ba6cc42e4fe4583fd36568942824697250d643ce7431ae4f88f12b39aad234d52adc12e9b3168fa989f9c69621491149309c49894a5bad9530df5b2a2a597884a1438a5e864245beb69599f30e968f04c9fd9a5a89748aacb28b51fcc2b9a6ab44696a16b5b878850ca478a99fd56cd10255ad55adf)
(k 8 12 0x4655a2b475548136754b90a45ab59b450aba88a5a290d10da894356d3ba2a356624c15d270d116b7073a2aad9a91052d5a8e9ad022b2a4a44ad55ad48396e6f837c6197307869071a4a185b83ae55a85a285155b1125707548a2c450737c83c7437e622ae0ead5a86fcc44ca944ad6e890ace2ea605f55cfeb626b692caa9ab34595c1d9b0f0a525ca6dbd56166a6d46a629a474ada4aacb4a9a2ad7ba1ab652459c754da5d842955aa6d4c54e9b459782ce4a8f040a451adf23a59e9ab708b02d9851ecd52ab67709)))
(k 6 11 0xc34fcb52264758622c4856e73088cacfec39fb3450d9a1432dd56cd054d4992d6d3155ad6261439f8ab2a69fceca2a7e5145aeb33f39cae0ecd61c3c2b65a25a8115b5bc361edf))
(br 129
(br 149
(k 7 10 0x22d4f3fcaf15e5489b66a6486a9a126a9099a28ab3fb34b59884c8618cb354aad1ae1cc2ae5a276294e731699fefe2bab4c4e5e14da2b34a2c742feb4d5d9b0d9fadc27f0d668a910d9889952b34fe19aa52ce424b4ae9d4a4ab56b11)
(k 8 13 0x6694da88cd152bc94fb4d165e43ca31675111259da4a7cbc214a5418a91536956b7c518a34185c953655a55b119685ba14cd25c4888b54acc1569966888a2c9957a96430d0cdb0aa22d4389668b109536d2a8a6c668ad5aaae5f130bcd368a9b8529674316f4d90c645b8f20798690639a6ca2b4c43512a30934d9119684996e96a8e42b94284350a56adc21a852b56e8b26d522944d8ea991121d5161068922259528830751e4e69b2ad32b705128a618c88b548559fd32ad66846902ad12d888795851117285878692e55a4d047956cd2872d8794d8e85c9ac9b172ab5698422d6e475be88857a6c8b569d56b31))
(k 7 11 0x41ce73f25e12eb528e9610955b3497a4a528a8a04bcaae0e1723cdd4bcd4662b587c4c143a6967252df2f5587318b2e545a587316a46ae43888d3353345958b517262cb9c6a3457956cda9c860e37d3f1565cd0c4dd6c4954b130b7bc82e6d76726caba192104295a615a53edf9dcc4486a6ad88123cb745891226a1ad446959489131cd32cd55c1e1ed3)))))
(br 143
(br 68
(br 102
(k 8 12 0xb0947246a6df7d98624ca51212453649d1cada932b22615b2da15269f8dafc9784d549b1a450fad86f9168dd6c292918d95b87a6e2637d1b1211fe9249d1bad94946e663fd1b89a2c8d88dd6f22937d9274850f4dd1b1274ce3a4fe1e95a641fe6e46d360c68f27e26cc71b4ba45861fd0f0fe49d224ae1e27c9143ede8f24226690a2d2212c8b4fbfc52c962b727486aa87a570d2b2a4a5e24f2b0ef0fadc6da6b7)
(br 105
(k 8 14 0x25e42950898bf0d46d0aa915229667049339cc33aa4339be1751e9152acc2970d46c964350906ba4f5b44d8b8dcb53e4c90f296958aaa1b51ad97c8d90f86c4d521350d0852e889976d2a90998fe9f2469a495499ec243fd1ba6a1b212b643c95a1491b09434ad5b2b2b4d7e1a10a6b13e7b8d8612a4a5a4e399529155cb54a0f44ac766d11b4cd225261290bfc488d7244daab2d24cc6d84cf52ab70ea4cc536571b33855c1e1e2365b99d0f09b0feb79584caddae26c54ade1e85968a518b469e4878ea25b2f2349533aa642b9)
(k 7 11 0x44427c244f6aba6c6c1b44de3b336aaccc325a2e93d8890a6a91b12313a6adc3992604f55a4d2221293476261531d121a6a3a917d82fa442d343908638793f0da732d26348a6c2a522212914dc4c4f4ea4b44ac263a2131d48bed6e4843aa3b09099cdcea213372a2525133691399b563aa90ba86a4566df)))
(br 73
(br 105
(br 92
(k 7 11 0x41e566b85f0be8d099da6f2a55693446e1a29417e373f2f2b4c1d5a7513346cce46cea4cc9ec6d5a0eb0d4743aa341ca7a11b2fcfd073aab68aa90be4951e11e5f5684acbea195b17cf6ad055a565f56c1e66169a6cac2da9a4fcf63fe0ead8dad44c4127334d2868dda50a53531308a1ab435d0b25b289295ab59ecb42969a468a521a33854d34bf0795883985ae21b3f2965f50d95c1ceb21)
(br 90
(k 8 13 0x2bea6d2d1b13f56a9615156cfe37590df4d89b2b69641e564fd9d6153d2b636a913e3a8410eaa54783dc6cdf4d830a7c753e83da7c0bc9de86ad34da41ed5b0926823d3f1141c42a9a1ec8524f714f8a2de6571b37c37c7fa36a94251a212acaf31b2b2df2cab4bf5b2122d3072968da3a2dd0795d34ce07ba6c6d3e2a50906da89521ee134356a544f9220df96d6c1865aa8cc4b211e3dd6c999222e26da3a3a1b55b4d84c9417d222369b41cce29e399dc8d94b4ace65f5b92d5341f6223165f2e29b8da7ca6a4b1d3d89b1371b474a68932b09230a7c75478ab46c8d8d6479361be692a4be8d11e1ec546373f4dd0d5b49)
(k 8 14 0x4451b09b52495a5636a911b3b91b4ab0ca18a983a1a212854790906d4d8ee910a2cac1668a84d6cbe8513f4d8953b8b49494f68b3f2faa63629b2b1bf5b27e42559929515e4369595363284e36b71b11e1ad2e061134ef5b266156779fd2424f41c6aa284c94db4366ab42568dc64be0be1b6b6775482ad1b3b9b53212d26a642faa50a0cd8da132529ab482fa1491a295111b3ba4411b2b9dc8f36b353254d6ca2a5a9592d4264a24b592a4564be2325f48953450da5491b0da48c96b32dad9640ee6d13f36936924643ba44a4cb43bb3509388994264b43568849b48529aa903b9ed5216d0a23c12d527736d0d2ab7)))
(br 111
(br 137
(k 6 8 0x14a2cd1b5129b0908dda42a69b519ad8c98aa218ea996c748693d63636166620ad9aecf1b4b93310da8aa4b50815a8b5cf5532d13d3693748c2566ad)
(k 8 13 0x2ac2b55254c8d48d448ecb405f55ad4196b6a956a3a14949556adcfc8ed45234f04ded6a599eea0a92455b5ba8c9c2eab5cdd525a8a2a35222a4b52b415a46d16caa8a45576314a3073f5b89fa6d0705acff066b5594127a0bf5ba2e0c63a82a53a846ac67b0a3cfd4d24b8d5b9b40be92d34cdac963a48aca8a714945849f85fadd659a56e8a4dc681cd4abf1ac9b17ea2ab489671dc4f547159ade34db3f0be0bf3f08f3692f436682fd64b1d256aab56c6c19d339f91d2b4915a85ad1c136b6546929120e5ac757e21298cdc56d6c3aa3a1168dd3523911679ba625452dad9656e2a41b475548c199d6b4709ba92d5549375256b1d08b848b5c9d522b3375aab427f594268a3a8a6a34ada8a4566fb))
(br 99
(k 8 13 0x549ecb712224ed54963ab306d4852d619662dc90acdaa0a5a6a7e2a4b559c86232b096d2c6a899355236b16625d3e1dc972cd22b793859b542469ab784c4c2a4559c68e514719584f7069b44c28a35aaca93093710b13496a2911914a98d0a904d4d9668b79ad8cda4cae9a26e2d4a9a6ac62a45c67ea6abe594f8acc8496d6c5c8c21724d429534d95a6cf61dc4893e6b4b8cd2a430acd3aa643a89a9ba265ca144d867958854f9228d090a12610eaa915f4f8b995a15364b551899654b1b)
(k 8 12 0x12a56c4d3f23608ba6994a4a8a0ca6da69499fc6d5ac30756a9131fe534ca6accd5ab311d6a83d97d375249386d1a4754bc955a4dcab24eb70a4d36665364e5ad4d9fb5429b334f95b117d8a6add470d5598b325d56ad898a69ec4289e9ccf69f0739f8134f69f12544cb2ad125a8a469ab727a4889f93d939b435a5d5aab8dad4899094cc86c9c0ff3315b27a69453fd2efb5b911093a66998e839cfc5364e9f9b6564cd270bf3f25d22b70a6cae4e5356b9991325e86ad5581d53225d22b70fb22e7ea1ab58606d56aac4ad7e2dc54556ad4bd6c2de561b4a1aad5a51c1b532a1ab6a224423e86ad1435689f2457ea530d340e6bf0e659d5bc1ade8e564adac2acd154d145536320e24dace36565345592f4356cfe36cd))))
(br 105
(br 90
(k 7 12 0x1d50947a94849254251e23c899ad0f2454a4252ab707543ce20ed729b16e236710e29b528399349ea544f622136369b2b4f69f20e4ccb725b2f133acc9499c4447c1cc21dc489ac9da3ede2227b122b706d4d9314fc8da128d2fab456836c84aca771b30a3c468e67fc1e9613133a5ead2dc3c8a584a3cb48ada4c1d9a0be9124aad88797cf28f2ce0d26da9a6dbeab)
(br 92
(k 6 8 0x4348d82fade66ad11a8691b56dc4b28a51364b91b4954a6105bab52f65b8cb42574d5284351b2574d529874b21)
(k 8 13 0x18619c9152897a644c9228f66aac3488dd653225a614894b11e611595369646cc27b848368f71b23d0a125ac951a4cb4409fe4bc7f81235b2cd64bf0755ccc2653656d4911f2505f26d4adf2930755c3c54d562a2ab4b8a9aac54d5661026e76df4be928152c259aad2328492b41c9766888897478ee4ac972987d0ab879ac87a3c7736b35320a6984fb2111e1b4d72d33414d3097c3699a3354d309c64319053388d73583ab351e990912f8d652cb3ced1f09528166b35b05f129195249a5fd13495490a699a8a4456e360c2246a35b9289123661a489712e6f9b5332d1332f92d4cd519289f1bd3fa4a321dc2acd66d28a7f94d32cd11b8991bbb89f24a89a2d4a46c89d2c8dd9c998cd9da3749a6c255a09942d14566361b461a6c840ee768d88f11b30cf54a23d4b2be4ceef1ba6c252ab7)))
(br 97
(k 7 10 0x95444b729a8529a0f74d4fe3632ab45580be4acfe4311042a6e571b54891121959228ea556ec710f2451e4bc8e911879b5320b3115488f12ea90534b92b36a656e4fc5591e265164fe1e08b5591f4d849b55acd)
(k 8 13 0x4fad42a5324f92b2563f52b1c6f89f5a9cc152df424424a91526727d4b1b63c4c8d96e2948e9ec5694a58ca6cccf6b75a9072262b47114a83bfe66b7668912a49894a9b14d48a3a7b12ab391345addbefb21e7d8568b90395697d2eb58d847b340da5cad51f1b16a669376fbeec6334df02fb356e83cac245be0fa469370f27c3ea456b1b3982fadc318d620e52a457edf11146e56c70ee2b4a88670f2f8df21e7321f3b3593d2b6ad15adf7d91141d1b95ad46fa0e8e92f41c6b4dd5a4441c45fa6adc525595167f0795b36662dc6a89ea5d5a51cada4884a5c7b2dc98b54b0935aca822b6a21c54a149b7cb6b71b87ad45b83e94a918d848a9612c71254bd3219d2d2a2a4c255a1b448a1ea50be43cd6975bb3626ab)))))
(br 102
(br 125
(k 7 11 0x9bab41fc1fe9b0906137cfea50e29756aac46eb61be8da94ea1199fb7ca48a304d8cdb5499f88c8719adc6b71b48afc075529c4232b6a167f1b95a3a0a9aab7d062131b13f8d84267f1bc89c4c8a0caca1240e624267f3756abc558ad225fe46d5523246cff4bab48dc76b6256635562be6f439887f8c2ad15ab2aa2992367fa269ab7)
(k 8 13 0x15f030df2be62ab3fc3fcaf92c6c55a3613155c0d1b41cdc88a4e5649f2874714d84c74b184d27c759fc6636bf0a49feaf2de8631c50d5e55bfe2292862d6e63cfcff1595267eaf8d92d34c2b489a694398abc7f9495e489a6c6d061325baaca698d9fc6d7f2b0fa51d2d16f84d26226f84baae861fc9724a6fb1c58dbeff29227c5f25613f430f6a1b8afeae1716366adfb380a5c7e36e3351195e71b4111dbcd46bf1bad8ff109a4949426ca2dd127d222a8892d4712a48ad84a846f84895ab77f8225498d91b3ba457e3fc44aa31b4fd0c55a3646e564dcafc6c8dd463a2e3093fc52b1c4487d30c6d3f79a6823adf2e29fa5cdc5f86b6fb1e6313))
(br 132
(k 8 13 0x16b59b541aa1ed66ad57d0c9b8af5fc6c5791b9b8a194da3a3b1b5f83dad4a1ab6971aa5b8b5a865c4aa9d4a9ae351c9ab55e5351d1fea98a8d36e2ad5ac9d67250ad292d546d6a294b36382953e6ab1c4f8d546d7f6316aadad82acd55b93735566a9149b19352cb49a3ad42dd563f8915f93ec7a6c4c222b354827c1566d5bc769a95137a689bd3566ad57859d6ca6c4c536361494dc97a6c6d114f91b56dc4bc9669f9135b4356268dd269b470ad4dc81a544aacaa8db53da6c756afb)
(br 99
(k 8 12 0x27f1b262831638cafc0eaa92d5be6a84696a96d1e228c8911572104cd452237d6b2792acc4b94a598df1beb31feab2ceb49510df36a869b1b548b737caca82b4a9b1b24a2cdaa5b8a4979aed3637471bea8a631d5a82a54a9f237632631d96c4c1f4a115e7b25a6a92d88cc5062d42bc7ba6b54a4a5a90c9498a7e57d3f53e9a2e65a172a590c44579fe9fc6cd6013cda991eeba42c6d7e16a54a421275a952afb5b5490c942353d2ba755483a94c5789e3a9ec675ac45672b)
(br 111
(k 8 14 0xab46c40d073715a050d75aa7b137a6ad31b54841842a0daaa911b54ab65b130fa44d5a1b45d24454a54854491b15b2dad8912aa85a6856a3aa915b2d48662fb12d368a520d0a15e4867efb2ba9a850a347da4aa5c68a52bd0b1b48afc578528fb56abe5a2648d3c8ff11aab0ad8ba3a8cd142acba24a591e51a4dc92aac89a4a8156d45220890f6339647a224ca2233d36a0c368ba7512d514ca7f85f55a344492144cea0caaac842cc4d0627b13262fb8eb541d6961ab137dab552b324a46c8dc4ec62cca68aebfeb7130fa444afd34ef1b1255982ca6b1b0f61f5ff117ddc53e0a5ace6f171792db515260f1b166a4c956320e46e263ec8dc4eb21ab1354e355a24ab31214969648525558b6da5498dc1c5d52d8896d52636fba3931166354ab98aa63ab5)
(br 105
(k 8 11 0xadc9c45d5eb93fc7f8b7d355f1b057d0cb7a28a92157227c5290aa6abe36494b70855c94da796e28a858d97c445259390a2e545a18a697d6e27f5d15d9fa1636af35cac2555e2556e15e9f8af17f171956811d5e46cbead5c82b55ea6c6c4291a4655b4548852cdab709505d0f52b4d1f4c2b99089597cb90ea950ee215064c52a6d1728d0b98b8bccd636ad5484a8fa24aff3b8d7470b942867214b957cac8d89adbd4ba487f2bc7712b42a965f5c8ff54ab56b07)
(k 7 10 0x13f222c308d2b622165aa15b437facc4dcce4ae7e3ec6aa6f133f8636b689ab417e9b2b7fadc535314fd5a1fead11d2972b438bed55984ae6e7fc4d6eb512d2d626165f63ee7e23a56becfea302e50b31a182b6234b5985cacc5bd345b8d631ad559d0c98921172b5358ff16ab92874b59c465612b4756e2e55b432962e71a13f96ae45665b3795c45f6af))))))))))))
(br 107
(br 129
(br 96
(br 140
(br 86
(k 7 13 0x14d1379cd7d1d13985849c2489a7484c6e7a6d0a79c831b612128ed5f02b496950c8491629c9d8ed5f33550a75d8bb22cbebed2739a383688bd95222fa93abce6164e43ee378d2729fb42b4c267a810f65da360f76b2ed1bbe85dc248b12229d46af093849b68e204205728de3445abec0a74a7ad246c8b849b67b35)
(br 78
(br 50
(k 8 12 0x13713f3b1175722a912569d8b3a09759cb6459884c6c7b4f8424a72da0c53a2eae22c4248b41d1c3bc552227eb31475be2655d4e8b6ccd4c6a9a6367a28e44e7b8d9a90b4f5351b222cbb2cd33859c9b4a3a82107639a81fe99a3e16b245547aa820d175716ea39ff39b293b22ca9ce485d0eea2bea7a8f3915528f41b7d0f1a13b4deb29ad5c14f79aa8a7266b3430a1a66f27d90b8bce6fa22c0df6f286cfd1a0c849f77f19ea9a9e9b21)
(br 92
(k 6 8 0x15d4ca8c61b65210a3309327714616d471123ecead94f6ba36453d1c2af8130cf66a1ac71143aa9d6429f)
(br 56
(k 7 12 0x28cd9bc9342fb1536673552726d2ae08b51ce445d5d09a39572de22eaea38a9796c8bcb6420c8babd1eab350abde67220d75a09a1634bfe269a51eb214e29d77456b37d137109505079daba736509f379864589f53d349a2de6f33c7ddfc7da56a7aac848d9161466129caba2e8e55c45a8e2a5bc5393945de5b220c41a7c7fadeb330c4fa9c5072253a2e424e509139535b267a2cdb85)
(k 8 13 0x28e40947206420cf4093e6122e6a830d916e6a20642a707b7f87b5753e585592f2a3ab35d40cdc6c84c9b68e0a1a6f5d14f4d2ec842d937358ee4dcde4528e107434deba0b4d91069bd969a6d02e1463642083abb0b212438dac9091b453c869a24e95d053f14e5bd0c8d8f68597737ae934242815d89da04a1c84b7cd5061fe5bb655d276814d626574a3adf35287212428153d54137bcc258d409092b255e3737ae820c6d8de342048bab8a720d479d0a6a365dbcb666b3d))))
(k 8 13 0x13e51a24990bba393985c744c8b651828cba2bca326e35033d2129c8bb21689112107474f9264cac69a6d15e0d95ca054e2bc7fa9c20d4e14e5b0b62ca4453b66ba116af11258a7ca99fea7909369a216af2c45d85ba7c99589955d13e1949f24d636d368ae902a7081539730b09ca9d72d98ea148a853bfdb25c9153641dc8b90841c6c6c94eff10a8f2c9369a10b9c934b13649b8ff20c4ddb28fc2d749b8cf23647c2cd9459477ddb4da2726d03651e6dc291b4deba590b20ca8336ac42ba8329d0211f813685d9b46c883abc54ca5ccd67aa513e27cde51c6f3fd625b46c91232d34634cb3d112224de4dcff58e14da2cc7115e5987145d3c14f85ce71a6367b17139679394f5b2fb165456722267b094092b2373d2ae6c87551cdc16d9e6cae6ba8d)))
(br 152
(br 92
(k 7 10 0x2b42c8b540a431d2ae2b5467f84ca061e47521a3aec45d0fc68594865a1030f21eaf568a5a86256b655d21b2a4c90d1e3acf08d2eaad2561e14f8ed0e420eab35ac2c2d6e2204a313229d02b59c8812548ed2d3526a4ad86d33d)
(k 8 12 0x16a468f36924267896966162362b590935786d5892d4754e0db2d5288ee744d08f2690b96e156a33c7f971616c315147c28dab146ce44f506484da5e4a6a7a1b6f3511618e85ad867b691619ea3b153c895c851d4f421f51a6a7ab127aa6ac30b4ca54369477f838abc8baec57a3aa74083686d348b28f3fc3ed175d851c7428d5f175385450b1d1b526819cab49092196a3a368a32c51a0b7130de104b6a756851a3416d4ead146538a34c829cab698e8fb2d3174696947428d4f7556a06c219e4f62ea355c564db2d0da47836ab5036925aa6c86a628f2d5451522b5725b219b86d090aee9a4854796a65fe89))
(br 158
(br 74
(k 8 13 0x9d0b74ec24b489d84c748484fa7eb7c253a28db267c6ca3ade09f5be131b2965a6871722b5f9a844a9614e552d6c3698e9610831ce36147094ea7c6c858b64c0af2b7ac3094ea3c5851b6196acf93c4c519616c8b78481eef709017e12fb49a17572b69da1761938c4d6d3f5448488f14e7b5a93b6c8c0d6c66eb73b51d862e08ba125b2175722ed94f95e8310e316d947b0cb091228e75848b916f094e84ed069f6ca8e37371615a8b54445aebb61c489ba6b1119eaf95f2d9155ad86f227436b3c5e6ae5ac5467a6a085d7cb6d527f1bc6d76b235422d9f1b14e29cb60f2cf29d6b61b4888cdc678cf4793f1b13e6796b9f93f4c915afd85b32b)
(br 92
(k 7 11 0x8da72b0a7430cb5b3a3415f1b9589fa588d1329d27ccf1325a8b527d3b1b19e2752717b0d74264b59585adc6961763d29d1711d53ad6c2810a39683aab48ba971a23c815a92d0f24cce42f3413a9338dc284af1aa514eb5ae96425ca74094a2d41d56b69568c0de43ab036109f8dd653b35)
(br 68
(k 8 12 0x16313b7ac28f0a33193f1b2b2abac3372a60cf51c4e36565099b9b45854646c8a9f76115e6fac8b0c5ed21476126e5f15f6784a044266a4252d4d42a2932d91b4dcde6d479092c22ee376940ab48da965ad7926f59849472dec22375113e2e8d2a32ae13e6151d6428d6e45c248b93720e3622e26d99a828e2b51024d7441c56ae4d54759137ab8a3bc85b0694fa8ec30911ba8979848afd6c53cfec2d94091b0812deb78dd2c5366e6f29a46d176ccd4177579b8d99a827d1661c4f1b592ae49c35ade22d3f1bbcc24da9d1625993e22eae584b1b48b0c4cb0cdd4627c9ba8d2d1062ed74b21471505dae92b8ad64ae9612ada502d5)
(k 7 10 0x2d6c2810479b59e5dc6c348b254c22eb689c6c30d174389d24d1f37369532271b4dc9bde4592be2d63b6140ce42d51e2d63611367a3cc4b52646fa4def29d36836a3c36c6c46f22bca766a06d8da3b81237691649bde449ebe8ed850309))))
(br 92
(k 8 13 0x11d093a5b3fadaec8e85913e2cd865a50e42cf15d9391b9c94f143aaa7642d90a389dbcce430d5a43d3b3502d9d49dadcb59e49c4ece412a3bde4879434eedea3ab7614ecd51d6cc4c1fea330a53c8576117bece52d8591714fbcc848d2f246ec246d5da0a723eca789f44de6429d6ccdc55e7e46dfe87896a86abc8490aae576c31d0ee2bc2d97d26bba3881444bb21e2c31d2af217d8af0c65b53a4cab96a2d521b2b0d9e24c49a548d242486be4e4a1aaf21aea74aa89da0c75b21273925aa0db49693921f2d53d86172b)
(k 7 11 0x95c845862b0912b90a3a4d4fb4ad9e4ac11a93aba9b378aa243fe564ad1a424fb4ac3ee87214eb6440811f619aac4cf899612c34795888ac32d5444dea37910223d47236cf8991b1354768f6195da5124b45865a9a935a3c4c48946a39274b617378492b103372a6cf04ec76b613a40c754e42c4293a43ebf5b9585965a2ce142c90b96afb7113a42efa819b90f09367963470592059f5189d8672ad)))))
(br 93
(br 86
(br 132
(k 7 11 0x4744bc9c5bc9fa5c25c7f1db3eb71b14546e6a27b3f27e2d2a6d1e4e9adfcbe0819ecfd4e051ce53b4727251d3f8dcf6931903fc6ea22067a222d53fca2a7a0bf5fada04f61fc24922d525aff24e8d8a39fa05121ed4315b2fcfcff0674087b48abd6737)
(br 90
(k 7 11 0x46eb72b4c48dcf44ad3d05f40cc6b6117a289d96a63999ba6419f1bad8afd6e5656e6e2b66d09930a0662614af8ff4c96446eb61666e6d1952376b17eb653a6e819ece49c88723497b884e49cc6cfe992ca6a275313b8596c217e7b3f33c2733f8e9333140ae49f824aeab49d46111a444ea0867518502b99885c9fc8d83dd5d3acf13a6a969889458dcfc4fe8a5c8adce5454ec3e5749)
(br 78
(k 7 11 0x24cbe5985f40d84b913f8d82c67f6b95a2f490492446da696b08153d1e7e2e59f190992e6c215f8ea1b7b2d68bd150fa4cb4538a7868379b4819b86d06f36cdc0651b4bf27a6a370d4c81dcc2408db1b1458bcde935111b2e59e524a28da0db6b1492e5fe7b87d6e5622e45e926d06f8bace6e29253d3453836e367b3f172a4b3e3339)
(k 8 13 0x992362b70d4c90d6ada4ada56329fe98ce48d91b436d68b828f6995a65176ad2453a6e504fb29e8e45c248973098c7d8a533e2e815c8ff22498a1a2876931ae65a08146df611d7da04ff98d6c15f2b46443cde1ee2e43d53514ff28cc502a715e4c4da3ec98aa31740cdc309190c535318b20cb1740ae672851374349ba06c210bb5cad17a489fa9a4d0cab114d328cf40d96322246ad84585330d11744d265a059a7f659bd844de8e29a65206cb1926e5893f45c4fd19b5a2e81b2d2672040d8532586720b32968b17a4cdc4b5325ad2da4c36a291))))
(br 106
(k 8 12 0x15d4541e4a4924a3ae85b28e729d2b2b495b2bf379c91b0d3690d22cce692b515120441a6f5d4e8266576911b146559bc249117b968ab9235d95a76928927a3687f4846d21290a4c534da90a128aa8cfa07d36ce45268f091664269b214c90911550d572d855e8739368ff33d4645484d36427d4ec642146d5265a26ea4d064216626ea8a926d44cb45069a1b567214cc341667d3ec3e9f6971f6ad92d9ea8cf228ca0a327da5c7f89740a650a10e1ff2b1033d3d9669925d6ab9)
(br 91
(br 82
(k 8 12 0x5753726f150411b259ad89d166921bd3f9bc6c11195bfc41849276931b45888a2b3d1329d40a242233d4092b7f89e9b44f4db159b8fb0d92d5021f73736cf636a109cbfcfa3fe9a2ba7d116538773ed36de0b3450ee913644fe367d0a6d256d8da6e6d1329c88b1de9a9da3841a2c4ea9c8da6e7d8a89b9b436c54a094e3fd1b45b64aea8a9ca767b192568c9224653a283519089d09d45e244dd06a8ab68513641a663627f5926f51159a293f96d6c3b9124de8a1e4992265a12baea2643478883e9126f56c27632bcab74508b2663656c9993d44a3c869b0d)
(k 8 13 0x1b456d3731a244546d8c848c34ee26e534db193e87f9b436c642686341c3512b12b61150633ed6cbe53d86560be53d1c5b6365b4ff6cd3436c56323fc2a26da6d16622ba5d1b2505355762a7d22a8115d8c9b66ea10a6c64fa1b4ee14e7b0a38494f3f1614e67b152925153f2f9dc4de72474619f71ba494d3ee326d50a743fd364543cd342046d28ce53a2b72b03e93b5b959ec1f5024e83dd7e6f1510f09dadcfe57491394e87ba687f17c409ee7e27484a72818acf48a83c9b5fe2733d40cc542b5))
(br 81
(k 8 13 0x7fac47f8ff4de7e3fc7720e36a50294ef3f33e3628eb11f64ca94b30d0b6a933f8d91b0da7f3fe6e0a53f89d3659f1b868b11b2364ce3fc3fcdcf2132454926d19e818da949b9397f86d1a4492933967a76327d1fe408234927fc6d621dc2231915188cf5b2815284ca04774ea244685316d4f6226d3f93743ccf1152d6620da27b09469fe6f112329eaa62148493f53a347db082133d469fe6f394085a8b58acc426f0946c65fe56c9ea933f27ea691b190c610988a3446a046d3fcde361ff370ee1f4a77f86722e102673ea0d9f194ea841fc434ef5b2733d3c84667e8d9f5b22c28127e969dc8d9352864c6228dd867f3d5a88ca5c25a533fa248ca0425c86a94fe4361e77428528f73f0ff9cacd3ab9)
(br 76
(k 8 14 0x2744fe2f373fc0fa9d5983fcfb37369452bb37274194da3e9851f53b4713b3d52c644f4da1b25aacc27f3d8ba32959b4369966e2c31d0da5acf5020f75b11a9ec65fea11614ad3d5a8af4fcff032cc426acb198ea050a1fe831ed3ab90d93e89ed149ead49e9b5424c42d6f33716ba38508fa7bad8d92d67b2b7f87d07d6c9315acf50227f2b127a28b4d1d3d5465a12bbcd1e42a5869614acb0cf49fa62ad902855cc4425c5fada565745ad366e29a1b51ad90de4aca6934feb511d6c94a4853a89a484e9b426cdad9036b654a1bc5283b369fc7f8591b67e5f5aa848486d18d40a95b24ea267a25c6f1b43d94d42a849d15e4deba534268fa4ed768e2767aa58c83f9b4369bc26e7ed90de9687f9084e9bd124d8911fd06a5868466ba908449fc8ccfe1a8510e3d92eb50b0c750d4288725c7f5aa05731b)
(br 136
(k 7 12 0xa73645167a3688acac84cdd22a109e9e495a7a8d25d724c48acac4587d26e6d40cf542b527a8c836a848b964142a8c5e7a819b89f9179bcf5198d88ccfc5acdc1b36b9ecadfe2b68b0f2a78689ead495a7ad95ca942ba5743fd174d6cc643c9195e5512c88b44c354a11595a6e8cc6c8c9193691aff2ba1e519426da81508a111a256a786a041f4b5529dd7285)
(k 8 13 0x5666e3681bd872b6c8a4cad19488409fe56cb9022cbb79abd259f2b5aa841a4819c8cf0de3ecdc95d241268a1dc3b8be815a93936cf42446d9c9491025f20c9319509172d4cf5ca744ae923fd3f22e36cde7a08945e242448b44d361a4847f9b4a68d9576928b06cd2517418ca9417eb60cf8a89d1f6b65f95884aba8d1178aa066e0cf4b88ea5d03614dc2b67b5094a57cad7215d3ea94b906ca8aa11356c94190a949a0d9b796d5e68ea50de57ac5061bcaf9bd345b68e59d6d7f9394eefe57484abe6f15137a68ac8fb6d102618fb378a8b907da94b1a6db68f3f8c84184d20cee44ac419f592c9370fa41d1e320af41a2d12a519e4652e52ae61a85)))))))
(br 90
(br 158
(br 86
(k 7 12 0x1aab3173311724ad1b0d28dcb69229a690d21174b4ce154916e47527599494dc5f9fa040fe9a4dd499f8412843f50eb66d9c81ed6e6d29236a641b50e5bcf63f9a48184a749c8d223b3f11d2be73314081ae628128c7b5ca9c166721462aead9b4593dc6e1228c49292d514907ba19b67284a74d22124ae72b327246e12a34091b23d72cf)
(br 92
(k 6 11 0x16b19e4b93f492bc4ad2db0a6a5395f6cc44276924b94a678d912acf88a3c0f6b34ea6421c958f69f67b549fa362cc4767288a054e56ca52c29cacd3aa3)
(br 74
(k 7 13 0x7b06cb0e2a3659e45445b3ec20de1beb27919f690da0de8b67b645bd8709a688f1fccf519490d22ce244553a525b25251d67d841a6d22de9d8486d525b34d3d83669a6d1ed331b08f23695a65b22c29ab659f112c28480af098d9326d5888aa3a794254e5848a86d144288f27ba6c253ab7)
(br 80
(k 8 13 0x2c2cf02bed73f293571094e6b655e92fb44d9f1b12e0dad9a69575be2a55c2935721b0c365094e6b61b484a725da4a2d9e0da424793d85d1b516cf88a3c08f8d975b29904e9b51e13a7b22c31a4f1b67a8c2129cc6cda11d3c9ed4e2375b04d9b6374d03fcde373f6c86c9b44dcf6a32b61f47914d84a726d9ba6e2a04f2e9ec585393da0446eb6292d91365bc513dc269a56c5644dd1339d355b8d946726d4eadc19e2bb130b3378a9e6f2454ae8409165d2cb3c40a76b257581a49152c44aeb64ae9246e26cf0b0b1a8128a7672d5)
(k 8 12 0x4acff4dc4d92e2753e045d25029f2269767c6c409592ca921a71518645b3ec2365694269a116cf27cd39c93729c95b64458f2cf88a3c3988dc551e4e89ccb449e73092729d0a4da515a3c6c889d59ea30a4c6c814f91d14d36c6d3649c9cc6d4a53446e72a558826e7f2b1031d5393f29246c585027bad91b9fce424e8ec2446ca33936d353a0a715cf361137889379c9b5352c2849612b69d29e72818aadc456b21e6d22c444d9e2f34b35a34d853a81136226cf4f9667219f1b0d258da413e51c6d9e181d6b2a2ba49d0a053a58ce692d5)))))
(br 152
(k 6 10 0x11123a1352d474f2b7172ad09b9b56eb10a628a4d4b622164596728115e3a81d4868f61ae55acf095cb57250c34c61409733956c2c1e62223a2c385969c67315)
(k 8 13 0xadc6e7223a4ece6260f37913b3995b3c6167212b67c6e9a08b28d9f1b2dd3a46c28cb740ce4fad911b9a88db64424f64d8578d9f426c9626d469d9b8515594e59e33cb76c974ac99d9ca74a6895ac9b22dcafdf6727d95c548581f63689c2425b138488dd6d2b1352053b139cd859ead12b8892b8583ba748e8ef430f652c6c56cfb08f1ed4b2bae935b0c45b226a9c8d559d842562223d5a2365326a5e672ad3dbec20511b291b444254fe8f6187b1431ed3ed559cad9eb915a5b8264974ac6d621aab346c568af0359ed5eb36acae1645c4de428ea8c4fe56b72565be9a146b9528ada8f2b9fc6db246c0eaad8dcd46a84edad5a35428cb5a6a7b4eab6b72d0b98a1b0a3c3b9ee364b5aafb03dd757216b45d6c594f73f15747d1e361664e49d45a85aa46cada74aba3c235aa1ed3ab356cad9f49)))
(br 108
(br 91
(br 82
(k 7 9 0x26f2129b1b256a108dcdd2b3eae42e49d13a9b34c2bb117fa2e5629a3e96456d02a4a649a8c4d6d4d2cd06373d13651e5613a9f2376f184ae91b908a32baa6a14b27da08afa7e572763fe5620e367f2776f2de20e8a5263747458b320c4fd672b1ec4ea6c4fe8ab793b7fa2d4f19)
(k 8 13 0x4dcdc9fcac4ae9a4ac8ad74fb6107d4752b3d8a744ae45392157424cfa6d588574fb150a7b68c329c9a1348d9f6e226d2b25737ae96d2fe519366a36d354319112538c35886d1064d92b45a25330d0ee5c9395867a284b99592b46e1a4752b0f7431864f5171b4482df4929cfa22c849dce319116538fa2568b38c3426c959de1a26e9b0e28b26e3ba4ebf9f63226c9ca127d26e2568f61a867a6d04b619364f87b3b93b26a9dc653d2b62935d3b8a79ecad1689a6861c6c53912a4a4e0fe8b09b36b0e370d2c25c8458fa772e69253453ab7618688dd25390f644d867b2b2725aca4c269a24caea12539eca494e8bb78499367d29c525128ba3c667e26f2727719296b09864cd7c2b70d93a3261c4cc9e569f0b0c364e8e96f117470f6a78ccfd669d))
(k 8 13 0x868848fb1b8ca8c0584fb194e9ec08b388b5d84fb194ece54688acc0da9d4c89d8c83e91a33d3aa35093713f4aa573d24e95c362211a4ea24086a7a4745a75127f077ad8ae2249d3fcfc5093d4ab3c4a8da28c4aa3d9eb18db0c24cce2948ca427d4f51d3c9194767e28e499f4a71194fbed3a2333f0faa50ee1f54a14a4f9f5669d9c81354ebecf69f056d0aa12767e2849d6795b0855093acf47b0c2751d9f84fa741fd873b1d5122749dcf54aa38d89e9ec59912a31f64dc9ca575d3e98d4d67aa50959e54e27a795292e8d08dd6c3e88986cfd461ac9fbec7b53a1622b9))
(br 105
(k 8 12 0x29c9d09153c443287f449393e9310614ec644653b3d539310953c91146d133d13a4fc90ced2ba687d8dc662ab7099a2893a268da2499a88a4a6451566819c822d022451e4e89d9eadd4e2745153b3985ab423295d150a4ea4214555d6e28b3f09fb0e8a958d8b39ca767a14f312744293a9913257c6e16b921a8c85ca747f9194f53ab31124bc6d321268d9b44b93ab91093688cbfd221f46f0fb3907d264ee514df434eacd5a43425a989fe274b0b998842de4b9132ff0fe3ba763229244d461b3b13a1669958490ae48cd168e2762b2b21a4241da66324267a4667e0fa8492a4b4487f0fa835285293b198ac6d6eb1)
(br 87
(k 8 12 0x1329c83d9b6134d4fca486d988990957da261a2750d09b36a6416d8d9b63309a38a52749513a237094a9b67ab12324ec8c8a39ec6e6e12a15db6a7b1b44a951628f1b296254368a34ea86373784c544b93228d2b24227632889ad4e1450f6a39fa767a13297095a28ad9ccc4b385ae404ecf67efb2e4f611636a1412afb42ae48ca3608b44a161aa58891b22e22516a513a8da85464442149da2922810e26d25a8490d2129da683da06721228112ab90de06d8cd15f69da1a4c2724668a6f4ea12b322e8493a869098da8d5a5045ccb44264e14f4253b492e672276431912a0909c53a4aaccde079b6c549545cadaacf)
(br 103
(k 7 11 0x7b9c9195290956a044595b0d09ac24f62b414ea10fa38a2ed7199c9171514e67a0cf175684e4fa53dae327ba1a7427296c5c56c26264249cdac204ce449428b8cb544e836cf5198d86b43436a745a6b6a4a321b6271b56b0c4b4a3a7b276a84ecf48493a96ab496cc496c36b6084d7d4956cb531a584267aa4d1c4849da4c34528710e2a4d5e6a139898e30909d1b61349a3c6636b1)
(br 92
(k 6 9 0x8da944354a4b452ce4fa7912e16c9c9ac4cc6cee850184fb398c87d3b8466727d59a740ec53428b74ea9c52a5a574466ba56e5b4308f14a45cf69fada7f1b2b65294b59ce53b3d)
(k 8 14 0x2848903fc6d1246cdaad0f25684fe366d5883f8509b6733f1424a91246d0915a50ce4db4d4ecf43e90f08d0da9d9ca368f50c54224fe051e727d2254a1f4a12243e83d985129fad8a1137b7a3a1fe4e89143390da46dff09a690d13629e13199fa767a1b4968da8906d4c8b20637d95b4fe368544c345261a8c8a50ee13afb46e326d1f6893f8a49330d1f6296371921243496b55f6894fd1c1f479528a105b5989ba367fce4da7d4ecf56213550d853714a4e5095892a5e53917b52d1b9bc2542237571ab5f2aeff2f2276133744cf44a94b310da1ab3b10636c6cfa26c3c8a79fcec9f9863ec6d422368b07f7f8831fe367d528a71579dc4c5be365bd5f55e77374ec662ab7)))))))))
(br 105
(br 89
(br 138
(k 7 13 0x9d449b3072565192b909b284b0422ca36c8a73fcf220e51a056a16e794e87fa8d620f26cc1caca121075a9aca76c8b0b6509a293ac14a8248ab6c889bfd46a516e51a743652a1bca34eb05133d146515820f244b052a1e4838f289528a714e955acc489844eba5387fc84fa791b56e83889a2453e42710a344d1238a2c44d2b5b946a722629ca6893135b913519f53b19)
(br 147
(k 8 12 0x109368ab48ab4a9972c11721565cad45c9d64a1b4b52c24ae4a86912915682f8de811222e64a75172246c28960c2c6092509ea42959bd6ab94c89905f1beb6814355abb12a37946244955b81b54539a558213244935849b4c121a17d569156ac4242ab4c8a31568907d41c652516e51ae54a25655c9486a8c2e69a0d6819eb052ad91728c919978ab2653916b86a6a9c9ec467232f27e95a2f43568d928a1bc8b2d6c2ad0de5a91f4cae41bd2a25e6d132d9448995ccf4459211951323eb94c847e43434acdf196090d28f190adcfc9e5785b4fcf546256d9484952574f15d8c8aeda67a4863e484206c32b435b27d1134494d8fa2c9085cd1d5b1731f95a656e9d)
(br 144
(k 8 12 0x4b90d276970712f21b3b7faec12ab99282a75dbd84fa5cbc17f4ec369665ea66b013cf65721a6ba5e0e0ed90bb9788cce458c9676137532bb2b24b4b24a5f4fa1f4994eac60f4713a515360b5839329b22283aaea64bc0ea674ac1c3191117936a66a7939582665e1174f4960f7b157431833b4b87f9725a9190b193e5eb94ea65760b986a12b704eadd734309528f5313a27576b94c90d5bcbca793725125534929f6a62d43992e7d5c858c94a58685fce30d524b94ec1e971f0b598a3214b532e64a1724acc5194958210da592e21b4b27d3c0de99a385a8dea517299a5abc274ae33aa6a39534b82746f25d7286d042d6a62d69b31a5c7e0f0b)
(br 132
(k 7 10 0xa9ab72515abb45c92c2c3665e264ad0adb7cbd571314352e7a50d4ba285bdfe5bac492a22b5019e972f5d9fe12eb112e8955ab69206750e4a3fcd92d65e9911a0e640cf52ac112f19e963fc815d895112ab176ff4bab6a71f)
(k 8 13 0xca20572a5232206a62268ba5ea325d727d0998ba260b09f65f134ad7216e65037a05494594e30a818b9c4408f627d465b9f6329d1fe1395246d92bfd325c8ac8bb7fc94892e58216424a655da6405d9b5326592a1a9127a928a35cb654a29c858ab6cc947d0d95191a087959491667abb4cae56a44d1f23e2de5628c8fadd134915d22644e73494c889d7489889a6673495c8586272f0dac144cf49e8d923e895bc353a1566d2444c8ea448488eb255ad2e9cc2c0aba5a241ff4992a5cda25ca4ce522b105264b2f12f1f4edfebb11f9a8899ea1a27b1342c5bd5352e5e506871fa4a755b2d)))))
(br 134
(br 92
(k 7 12 0x46c61a1e8dc7d0b05a4df598d8b746c3d89728ab50720f1715a2b31b8385a4bb1b9eb0e8a49d0713daec6cee9d2368fa162a7692835b4ecb44952a2dc8396e774e925095a089592c1e172123683a2229d0a44493a36a28a39fa143ea0e8da74ee48429b3d3d8852d31744c6c1874d90c1c53d2e29290d3cf62572183c952ad9)
(br 88
(k 7 10 0x15b379dc6cc944954512536cb692ad1224284ea8c46d3aa2846eb66d96ab692216324fd6127f1b28c9586f8dc1db2c313a4b521449212365da44368ee9da49452569dc8632464619193e94f3f41c12149e9a6d3ea75b2b7)
(k 8 12 0x1071074aa8ca487bad889618839c44b696ad8aecb62689458a5dd56112752e7e52e0e712141b4e2a4927add34fa01292c4f2567345a254eb711b089459693ec9d3a0fa5385361e8945a163e09d8b896a427d36c6c539193692545a144094d14944a7452e3f2145add76a520e2256e49576112c342cbb8d85dd645da264e41cb7276bb0255874d44c9c0eeb744a2e226891129561c6d3a30cbb0e253c644091b41c2de3e718ca7446c61c1e3e4fc8dd6d761771b49ea24bc8bc6e9249c93d963291a28495498f96452d274ea3e890b49a4b4a36898fb0c15d22494da49449517a8a469256c0ee7b4ed24a744aee5aad)))
(br 139
(br 92
(k 7 11 0x3053abb03faed5a11f21f2b23e87aee86c141d3a9307b4ed1b4e8279ec3fc6db2a314a21d825aa3e43d0746c2663a126c10a712a1443d266156a7b3985823a8560a9c42a8c27ac15d93d51a95b28111b4e824b07a5a4e3e2630f24e83d142834b83c8483abe162140bb2590c1c2e93a4f42a89ecacba9d49b0492a7a52d1b83a8db295)
(br 96
(k 8 12 0x11d40a9ca513a14a4853abb0a55893a9f41890a754e65216a290224e2773947d0b90a76322d48d1b31b929c405b9ea8c9f46885977211278994f3d4ea242c53e5d88b5383f87f566169f8d89322c448de42d2647e6a9f4e90b13a85a4ca292798a728f9c442d3f1327a4e6164c61ea740ab450d3e5382344ae8b3d49ac424e869f23a9ea9ce60a1a4ca7a2cf44487b3f9464981ce7a8e92d0b53d85022166cc944acfe518d92567f42d3f3d8d9551473d0fe93b653a95)
(k 7 11 0x4ea8c236954289549ac48f87f8d949089a8a553aad046e924491b41a054a4950a22413a891b215c8ca7a6f4e9f54a814c8a746c4fe929d091a2a125449fa7509a494e8156aec8590241c85c6e4a2171b11b0819ca74f614e812729d51cf4fa2632522b0707f3660e8120e9d22a42c4cda413240abe7ad916252d6f6ca174983c6d2a17641e168114983a755ab5)))
(br 144
(br 74
(k 8 13 0xa5454a3a1699236a6a2ab722a275b20de9342d72c10ce9fa4e1555ca7582172c122a4c9836d9796d2da07336db533498d8609323d2d42756e2e54b60d544c96f49a6c7c2d45a9f63e12ea5d06161594ea249913a60b66aa2d430cda4ec7d0b02dd6a399b6da8eaba990c34babb4da4c1c1fcb15a849ac42c5078fa174b4c8b98e8559731f14e156b15ae1c8fa1693d3e9b3109b4ad1f27695d967e42c60692b13660e172d920eb50b530484ac63e52e1620f531074fe971b6c9b6da16a5cc7ca99515a9730b09955909526365cac493907a590739836ad5560e34b8d83d9dd2b41ca7a561274b8397572d9a687f9724c90960ac48390747893a574d5583bc9d2b257075cb643da0e23d1b60c2ebb25)
(k 8 12 0x4cc642648cd75764e441d2baeb65727d092cedfe0fb1928e8f8959f5b3258d853c64134e22c4a732c95829f0fa47d069293b4ad4e25b530ca5749b196093112b5b983190fa08f99d37537fc95768b1075363e4e507859074762a26c6cc9c47d363ff032d25a2c4d93690b156d945df454e3e85907295b242c564c2d93fc589b34d23e6ccfd3e7d92828e0ed914b28d0b83c74839f572b50aea96d92971f5b8134de9922d765c8ff30b2b2931b0e24193253b0428f5d4c8539c4bea367d5b89915785a9d828117614d8fcad6e11fa9a168323ea760a2e329d))
(br 149
(br 74
(k 8 12 0x13a5345850a935cda453543186acc1d0b4505c84ca4f274560c2c1730713ac1a093f534a995b5cd764ad91720892ed756e6055a186b96081b532b5132c128a224850da99306bb475885c93f41282618a0d2d6b690c14c8852924e8ff4b5a98152d87458f861d1457d041c499b6a9b4914a368a3d645ce069b2511e1b53227d8224a99306973d6cc6c1e4992e68a2e52515a5ba74b15a8b913eb113e45c7d0b216368a6a176987837ae499a2a4d8214b252b2566b61cd3e13b614f52549b05b32705bd348db067a16aa2c1e620793656b1b16b0705393ab53cadc5a93d3c8a74485390723d173d6cb06c315)
(k 8 13 0x7d49636b1102478a72da9447d0aad1b249d3f456321c4ad29cb61f5269d1624462a11b36b664a1b28a8d9adc6c29a638dadc58a1623c1b68f1b6cc94fa29c524da9d56ad45392511954d0aa7398a7224ad40853c64ad4e824b9f24b5785cb45ac54366b62b6929bd2616aad2c32585c9d1e4645aab44668e28e716cc9636c1058512b74e925112990d9232a7329154b41762a96aac5867a4b6929d448d9204ab09c98430a26fa09281b0a74fab75290b29c53c5412da99b5b32502749ca054b615b9394551e0a56ca3cab929f56a29ca513a085cb54a8f9299420492902855393a711594b5194ea25826045268abb04653b696084cd6e8b270bca0460a761e9e852c3c83ad44e91e0a7b0d7d02c185ce42945d9b455d7647d6e895584e5830b47860a6b6114d36913494ecb55a8b))
(br 154
(br 74
(k 8 15 0x5349d0ab878ab939258dab48985bc4c5cc964e215612b44255b25293078dd1c182b94e8618c31865ada4ac81ecaa2eda6c230cb7984b560d75729d8d92744c5686d60c6e133d093d8493d6e5e161216b6c38d893d5446d274ed844be4e8dcf5822ac29f6f2df53a6c3c56ec21b55153c5cd869a52cb0d6e7b272b256d3f13e5e4dac19e86d0da9b1733d0bb61a6c6e4ad920e2d2adb0a4a2e5252774d2925cc1f0213b3b2a6304b79dd352517b3dd0c0ceaba9c1ede126b94f4ada769d16a364b9608b4a74b95bd346cc964e13d4f96ec10b9609b3250b1a29514e82d3614eae5825847b2c24f562c16cb0c6c949173690f6d9b786ca7c6c9b64eb58dc7c42416b1b6cd845b9134d11bac91b8496115921261dbd071b6cb067b15)
(k 7 10 0x3ebfc1f6331b1153e91524e8f3fd1b44a942927b44d1222b3b46e329d24e0feb18d8851129d8fab41b31b36845632a5274ca2326d15989a4e8d91b8ca751249c27b0910b2558c6c5164e8dc7d5ac10a5535628f9099e84ea3693c7d5ab5))
(k 7 10 0x22b192772513b8ca4b2707b40a4a88814e777f2c2294819d9ec494f7436094529a1ed4fa1a756f1f15a584a48b7304994acf45253aad5a83ea2aa3899292b78fd063216a6087d9cac4608951f54a0fe7d5bb664b1b)))))))
(br 108
(br 74
(br 141
(br 97
(br 154
(k 8 13 0x12b3d9cca321467895964a13dc9549085bc88aab72b05750c7ec20a3c5b3c2df9b2ba867b9296fa49744187b33c4ac45c7d0ab7e2c60a0ec20bacf584b7d36929d01356273678cf5254628c0565d16e2a04d1745f6f3985da4ad43494956c5bed3612e82ed656f50e9a9d3d8b95bc5c832a745d23ede730ba8b28c604ca2e89d58a0d833d02fd568528d1228c53692b93d96354c51e2d4967c342ac455165bc9eb3ce6b54789287322e9aa102c8d34d9e93d29693d364ab53d93f56c4da565458131accde57f4d0a6de57f0d428b1179b796f2de8358cf5826d)
(k 8 13 0x25ea0db4a4a4b4d11e3e822e9a855fcac23c0e6bfa6a15630d10a4ee421274567b1714b8bd2420f25a6844a0f6fa4c84bb7d13d52442a2acf45949292bf3f820e85589476f08506f42d35622c4a3a49f4a2842ac69aa88611ce92bf86dac8397d5b66e928b7a4e8ad85099e82edb4b68714ea9b4906db6a9b2590833cf6ab21e0a117cbb4d8f9cc9f8bf4feb624aa4d2c3067b1524a856794d52430a2b3d8fa2c4ca925c9fe56174851c445a644f4baa304ac93cf4f65d4e9461470742ae61b5929a28cb9868a32e45aa1b6f2b6116b595c567b11))
(k 8 12 0x12510792abcbf0b5398b9182679cc4953d60a0d3e33c4953d60a0d5e03967845d2b5a9fccf3d9cd7efb0494e2428f6735fa6c3384f5493199c4f66aa49cd6a578256735a9ec44a157243486a148b22a57916830cf1b50a3ec8b3d9cd7eab11641c284ba88cf62e92840c5c2c82e8bd0335243075a9251dc92a7aa513d8ba24505179d84fd64534fea514b4fd1e4b075c87d8fba89515864a102b51645d10949502619a8cf26e1753a7f27ea5a864e8b0e0e6e578bcf5820f667d242427b42a2b6d2343d949496423ed259ad343d90733c612b667c9d158b82d46140b04cf2de939ec4251740c566b3d27e5253549cb7cfc49c854cd35124ec9d96fa3c960e67c357ea3))
(br 97
(k 8 13 0xb5c7d2b4952f25e8fa2a13667cbd1f41e429725e89a2e8a94b4944dc1ca687760a0efb90a8c428f64ad824ae2220f2b45853adf21055c444eb06871f41d2e50c9dc1c4449321b51035a87072790d5fdbe42fb51cfc494479832f9a8a59360974dc95572129a4e94b60925b796f8fcd6861358fb05079d89d25e4454b3daac608c1a5a3c2744eae5827f093a685cd34f24e9cc33cc141c5351e4ed856a11127b3c5755a2e570f0e64d52e4c8b315b479179e9214d69a86d44a6967090f64bcfe4a0b93d82df25a6c85574305cd361f2b88895a3c369359e849a748f588498f69d5c9fc5c844e6a6527a5d4ea5c27b177d96108fafc9656736093f19e8924a1769a50d3a86e845ad5b3ee6a3ed3d6093f27ac192d7c3995686a654727)
(br 137
(k 7 13 0x892cc8ba6ac113d2c2c19ac549a8c195867c95570f19e9e89aaac9a8b0cd57219f355fa8c08699d9f6b2bf5bb0932b39785cc36220f35d0f65fd6ca990da8b3c50cce4c8adafd46b39289aa745866a4d6aa23e4b5d07bb0a4a24cb30b9274f6a38b9250ceb395cf58327)
(k 8 13 0xcf0b533c3c5fa2caf11633c3395f2792a4c3d97e7320e9f849a8f4b02ed860e1033d60c555e05cd350d33c442648fd0c4f4be7b3989929a2667b1f13237a4ccec193acc05da0abe42049cae9b2729b2160820cb39d85d1b68650c4aea61835da1abeae24c83ace9721060c8686576570f0cfa98bf256c14987b1826759c9e4b0b24a14e49b041568bb7883ae45fb048b49cfc97883107075c89d60a5c47883a876f25d820a5cad3f83c352633c6794b49aa2859414bd43b7c1c378ba24c49d4cdac139abc9f89fc35122869fdbe0e4fc42a224ee9a890fe498498eb3f25e9fc96df075c93750d4b41d4d038a4c9fa5e81aaa7582a39081b47b49c9455a1a43512a304ea1aa6a254613f3dafc3dcae4ab922e2aea1d76420934ec86aa24295d364a13b179eb064efb))))
(br 134
(br 78
(k 7 10 0x49d67133ec7da1f0714657c6c46d463ec9a87b26aa37dc6d3e59ae41c4995891b236a34590759b0c878b393836a4c56c719395b45b0ca59832be8f9ce4eb39594b07330c4bed28b44c3c4ac77ad967278988b0e6225171302964293ef2894ca8c388713d86f1cd1208f27d2c959cca6ab72736b0e36b7)
(k 8 12 0x13f889113389fc443687744c6eb2ab036aae4e09a4fcf644aae364fc8dc1c0fe368951afc939160659fb0e56898195866d186495470716b26f79a88a330c83a6a2636b70f64b93f134ad8be41a251649c328fb3f2a21f69b1b0474d8ca3ede4268be8936aec7d81f546cf8d9271867dcfc30e0e67c6cee29b1b0e2ae8619c69b210ca4951b20d44dab114e09fa4e4acf24a975587da373f25c496370751849e26970891174967e7b8da8ceeb927e9391320c45a8e3646d6123759237116180a5126d5d8cf4fd07099a38df1b061c6e0e6d588ab30d070a6cae4f110c3558418e6fb4fc6d728d))
(br 89
(k 8 13 0xb72569924424a89ade968b2bc67972a30795c91751849e76859bc6d27a7906d3ea4ea113992a4265142257279e837a3e673ea0532bb14621c54e96939cc4ba7e2429993aac4e63a810a3398a3409f64a06d4c9cc9393912b2ec95762fd1351852e2692ce60e8150857a7ca314687029cbb3d20f1d408a327f073ea5d72b50f61ed9e2430720f2b5790706f8f946b716e519132872d44cf422cb728e72a1023ec344b052e51ae69613c83a5c4e5172b9f84e47b67a8c8994f17c6f1731f0b09325fafa3e7395adc1ac7b89a5644d3b23e1bccf2b8c8932d46f10612b3799cf6c35cb064e9d)
(br 79
(br 141
(k 8 12 0x5fd2460c640429b4e2c1a9c9410acf458b51252156a8b3194728ec128e1c6a6cf2c6a189a93ab93f82e62f43679ece64841fd1a4d53ab941bec05366a7350a157e05945a956e4e49ca6e6d4fc39d2439873a9c9441d1d5246d0db3539a856a9b0109a69b632073509b64a855f9720813dae56aab04ed056e5f89d13ab7a585ba945256e4d5829d16a2d4bf8b8bf212b7a49f67a242969498ead406b52cfd6e5f89c93940cfc83a721eedf4920f215a9f64a1125349aa5234a68859081dcfccf589f46089ac24e213790909a4adcfa9d8c88bcf4b78a4a25f692cb41e949484d62933d309f4a491941e42113352962e485494d4757da743a8bf9ba7a1ec9ea964a29490bfd471ff3983ad572a3)
(k 8 11 0x8b2bc03ead50223d4acf2e64a1734b08138972af83881484b54644964e8ba42b960c2c839112849fc956a13a715787b41d2716aa35f89d25a0e68536c94276422048f2764e4f4b7bfc51a767f1960841e4218283a4c3e93a7b9fa5c24d1a838f660abc27490a0c4ad1a1fc58482734ea4d8327075968299132d52852cb4b7c844860e56cf6272929846b52cfcfa4fc24e731722e9ac9c3063244a0f214ea8d72fb))
(br 69
(br 149
(k 8 11 0x1456e9b176a516e9d16e5d94b4e8b72ec21e5a636735ba769289089987694fd6e126bb2dd4a2949d1265293aa760c643698225b611871b29a3065b53041e36c34d9f56a04865a656087d5dd4d4b2520e0fb61159aed4e4a58444ec3078a8af27ebf04f54a46d25254caec3e91a4e907a9a8ac39c89cad451ce6bf05fa696d5342926da6a66a65055b0da528f749b1aec2751e4293d5245267242b3cb087ba488537aeed64e53d49446a7b711b4a581ecba8d5dd26b21b44e59e9d29a859ab0e36a1)
(k 8 12 0x142af9cc1c20eafa9c9414b53928af1539fafc4e852d4e4ac19cbec496965fc4c5183890a8f509134eb0c183539ea3219e6085352d4e4abb20e2ecbf1532fcc39cc1e92274529f428d7e5d95b61a867a1765fa844c9422858651ad45d842d06bba9946a592c6c5b8b746d764e82ecae883b7b05f6106c1858a0a934d04286d60a0d776d8da9413f53bed1b60841a931b61a76321560abbe9030b15640beea626b534b41b50a39d36361035310751c6cfab51463ed0b558c106560c2c304cabba98608879f4a6aee835dd4ca38da964b21))
(br 64
(k 8 12 0x29c46d42bf1729389d398c141abc5c8c12e45c93afb57a4c5f9821737b19f4b9c83dafcb912513b3d3db064e0fab9172c10a11f6c2448929f572494275133d60c9df64f49ea2441ca19ead49b84f4ea4ac108ea856a0e63da851a3eafc92883d263a41ca59eae636a30a35c88ad85251b4a1c754226e13b9bcf546892e458cf61618a99f3751a851a28cb924a4c9433d833e6f3d51a856a0fa871799e91b3e9ec264fe09e7ba194c8d93d4c9192373d60a0c2e4a8a7e8da267a2364f3ea8d4abb08ddd576146b74e811b57672bb3ea94518a33896e1f6a31467160a7632182137431535da0d4a389b454d3f2a6a4ab2b6c6d76236a35a9f64a41cc1051c1c4b90751de5f6b520e2ac83a8d6b1d0fb4b9764fcb196d5967efb2db1b519f57321)
(k 7 11 0x2fc5f972930a193833d1e39a8636c302e4f62e6b7278989ca5a3064e8f275f656d4941c5093a52cf45fa0e5a841981a4ae54b258da8c284a3398518a31954b25106a488592a863613f10b1b3da841254f58293958c1a194320e36a50a58da8d72bb)))))))
(br 96
(br 144
(br 140
(k 8 13 0x99126216935388dc2d3e8510b7d916a508929d0a22c85a16ba5d041bed9e8f899132850caa55d8731262a76d45a142da855788352c6c6a94abb859b44582aa65660a3bcd748da1759408598815dcdc5da9c46cba46caa83c28832567da9eaa1f63ed468124eb322c47d2730e568d91b85e14959f755388287278fa161d576b35c83ed462369b9179d84fa1a0d768110b7d9469f037aed0628d4e8b26820ede85bec13547d4a37a0d16bb0a6c7e4e0de8328651cffa994745d72995daccca9d)
(k 8 13 0x23f4b09d4593247c41eb29d265872b057cdc9d67bec5a8856196f475f62d48b25aa6d4c9cd14acb561605da17535795353a2c3fdf69f448fb47c5bd0fa1c2c7f861c7d0b1868590b7de65323fc7dd447da26b34d25652df6264d585c752b3114e5d8a3c2d2aac8b50b138a1485a5612176992d44c8a7388cad4cb28517659d4485c265a0216a6af295170b09ca0d4abb1272c4bb4cacc295094e59e10a9f24ca585846d3f094e562710b3858a528d9e2f30b3c824ed5598aeb55270b4c91f15da1c2e129536c9412b4ea558613a9f0ba24e3a1bc934ea544749d4ad95f613212f4ccad3a47502bba382756624c25cba8908792f4346ef29d4ab0c0a1de532b34eaee3e16fa1a973104d5293a9f12e25d274182690716d42d0e3aaf49a544e82249da1a0f4b4b87b4ad252974341d5e4949d5dace16b9))
(br 89
(k 7 11 0x2964bc7c93a962754b1354ec9e7a4f42b52522ed60912d6d697067b5a2e97538fc4c15f378c89bcf6969389296b19d6f8faec8f89127ab592d2c4e8489945e502ad92c9ea70b11a2356a22644d473d44830c38a2e568d26a85a262c2a2c9e569d8c895883cae8b3d095abd07c6a3a14595de67a7905d2752251a2489c252b15)
(br 139
(br 141
(k 8 12 0x1775b1772b17661820672cf2ed473723a3b89f2bc5293abb12ac36794585ae419e5dd6509ad84e502a39b85d89d61d6d3713e1b53a8313a1028d275064445dea2576b284a066ea344852a6a4d4eea313a2647f28d02bb5c826ecf398b141bec2e53a5882cad48b679151729d212b13fb0c8484ed099b95d1217944a13373f8b91ec9f0814495c18647449fd3a112accdd9ea34acf4146ad14b3d9c95922c2e52a56b0c568ad9ca8d9e2f29c95b33eb35385899036cf52d41a941dd4a29546b90c343c6d2c21b4b2910daa39cab57725)
(k 7 10 0x47c56aec9e8ad13b3d9384e9612c2ad256973d51c4c93913458a2cdd761174b2c3279e9370a1ce454ef73740aee330b18624e952ee562544188db1945939773185c54354b90b956d0d7614e56d0c1ab6b23d068b2c215a53a0686938585689cd4d160a9ce55a812e5270b9289ca62928ad255729322ac31122b69d24aada055a2b4775caee570f))
(br 149
(k 7 12 0x33c9308a85c899c9d1527456170f4989309ea76b27f0b9133593fc6c8a84e84ed84a5d35728dc7c4ec54ff0f61a5413b1f618adab57624b53054d033956a4e1658d1309ea9daa113abd653a8911251461a76b2950d5a691a44d3b198a841cafa9b3c07967a556a44c954653a2241bd131f56b0c1bd3a1325293632928af18c92939566b6c356aee368b)
(k 8 13 0x15b37282a3a2b192724a97226e892e44ca56ba13a8913740ab49584cf41c4da568ad14756c2456c659f2513d93a3233e4a1194968eb10c6494e6cf8dbec1129d2b61228ead4f515a5856c245ba2c4f55a8aa8e4e0db192e4b5045a13478c8185068b2ae41c245aae67a9d0b95aa124252558909061408ea2044936c959ead8d9251122d57284cf48d88dcf62a0a387a9c49a2d1243d724549385bcdc16e3ade53b1b51cf613130ad27a5e53d27b5156b3e361762a1171f45428d9e8f9599ec6d122867b52c9dc7c507165a6b63f90f41d9e2b427f699e969b0a763f1b5c85bd27898acd6c7f09723c8b20d3a16c833026d58dbe373d84b0d2b35)))))
(br 93
(br 89
(k 7 10 0xb54dc27eff97a8c2d2691e53a13a53cad6a2d251a75129885053b2142d2b8cb548ca4a0814e96a50d233709d8fa4a10e919b939495035316a2bd229289d8f91f4def624a810cf1be6e8fa76df49568a489d099524ceb59bab45266f1909b03ddbe92ad5ac95ab09)
(br 134
(br 141
(br 78
(k 7 11 0x7d2240f7698b8fa13519104894ca0c44ab40f34d5187b418519e4ae924fa4488cd7569293212253202fa26b222692c3569b42946506f52d0437897d8e2e7b419695355b12dadc3c12489a49733f519dc448a293fb4a1ec3a482486e6f049448ca97a3e87a65068b)
(br 144
(k 7 11 0xb6a7f191f6626babc85f20cee8912e54cc327ea33bae4a4816693253683ba5d7212532d644bd1c810bfa4af22b353929b532d515110b7909a44a2c2c8fa17f79269b5320ca8b1dc7b09a990ee459e47da4a1645ce8211fa9d06da8945a143e9f654e4a6d418a4af2a8a652504326d32494b213cfa6d13f92925a39dd46a5)
(k 8 12 0x23277059b6836afd1926ead9654616506a506d9b8be8cab42f9595a5322962e14b17037a0d4b413bae428c2b64d519dc835282ca59aca3337135ad9624fecb49568992140db914c912d51321648924a775194919488a4aa49325915d45a2506a51252b852c94da449254c89f9b49da7f6b26aa2a771726b25a4ab6a291172146b92b42d28541a96a61e4122a541a2549146b9b1889112ad29210b6341a951628c56d46a514a56d2428d4a7915328c2faad5a890a556ea22b4a515a355135bac8892b69215b912245295b49b4a64db2d)))
(k 6 8 0x28c3b87741845a0d4a14f5156d34b083e9dd465865b2f29a9697390b544b490d363e04cade8a55d2596a4eb72b))
(br 139
(br 64
(k 8 15 0x485473b1722d55b432a6988acb3d31a1c9464cf65142b59f39a989d03193aada2892a8acf4c6730ba1cac2329bb559f0909ba86226ac54958469152351d4293b451433dad41feb61fe2a2759ea39b8a8a8b5b4aca2884d159e5146798e8642433e13454e41b545b6d4547375682b561a2d6c9c8852b414a67a16f2234adb2d868a90cdcadcad7216ab9242890892b6a22242db8351ab67e1427b0b1d14c6ad0b55086b5155aa367cdc5a93a56ab72ba488a94b451b426ca12fc4f08d5095a7f9ba8c9c8cf95d4cad9065cd0e7a2862434915a9ece4db3f142272635684e55a9116aa113956a6e8616aa1272ad51b3c4e616909211219fa1e43a1921419374857951a964b1b)
(k 8 10 0xad2128a90a5a9cc97a74b1895c4495daea6d5030d5b5b9585ad4c61d6c839e86aa24224b1a859e16aa12c6ad30eb72ba48874847b08550b3c85a4254d06a592c6c3561650c33ea633d31a1c945252fa989da1cae1e3562a1592255b5b0a3ad9073d1423551349169568a12b4c3ad8cf1875ba48529424eb3d732b17e878b55aca8ce4509467b9f842a84a1986ad6790b484428a7430b942a0cbc972a352c963677))
(k 8 13 0x22454d6b251394293909ab54ca84ad96ba28bc93b390da0766d9cadf064e4b293b49139c6a94b5a26a652586ad0b4cf56a16b3fa493d12d4e55b5b18f2d36b8fd26c629a67c642255b2d0a6a654256ad42255b5b159968cf9cc9429aa1225322954d1324498d5b49a98cf13a3ccf417d6a2f29ead49c93d1572fb3e929d3d9251592fd6d0aa12d29f92d16a5f27e0be9db4d263e4e44c945a4c7ca29599ccfeb6ad61c6c58cc35a8a544a320a742aac30cbe5b50b1b50c5406d92cfcfa4253a15d0838d86fa19434aebb494ca744e8aece44ea663254c518e451aba61929f54a0598da953f5a8cf2ba25d6a7d2371d5c83ed6f31007dd1d1eba838d884a75ab19153131a9cb4ca12f535a89301ff2d4d995335352c951721))))
(br 90
(br 138
(k 8 15 0x2730711751cdc1f6731326ea284a9f69a1f42569a9dac82b6c32cf3a9d9ccac2133751883a8ca6c4e6a156732c6275865a55920f3989a2e5642c2046d9ba8c565398db0e2e41c93a7ed528d664d50b44c2366aa2eb20c3ada268b9ccac0a8dce7337519094e587171095182267995d6495ce5aab35093518426a2ea7495d860e25620f619a99e7b28e36690bcc6e560c38bc6c09d1fd871b3d88db0d1e44c1f4fec35bcaec245c8daf32b889e416f4d8991729a88cd637094acf4b0ab211395cf67258c565aab30a5acdab0b0d52af0a9ac4ce2107559a44ae5e4ae0e889e52b31)
(k 8 14 0x61a541732b5589d090a574d1373f8d8b72656212b3dae456d253a9561c7c1499ac1c2a7358389cc5d5b258d94309512ab983c8441d7313067292634a89554d172b5585949d50cac17b2ae864d63749838ab0ff1b568ab1fc268858d93a8b95a5586cf045b566213743929318b84aaac495316aa2e570b040c959e0e6b14d8cf0bf16da3ab59f2507d67cf5464f52719f1b08167c95f624a4aac48989d8d8a6a261fe1a4f74d2b6369d4acf42b4fb1f753040ab64a2927d9ea8e3627a56aac9e9491647156a8e26cf9a91b25c0e71b8fd347d85256d9f8712569ab1165a6b3e36534cf50e17259091b44d0b061cf6373f0586a2ad2733d51a1614b9e95b49c40d2d5aa389b3e2e27a53848ab43d89a9ee4e4941ed3a40ab696a367c4c2a6ad9287b4942bc97a483aa6c57897a4ab64ad5a5853c2989133ab6a72593c2d6709))
(k 7 12 0x1428b454495464a92522c434a1c96a29b117868ad1a53992a8d9f1b04e687258b86a95a639592125624e42955cc2c55906255198a820d2a22546b14556e056c96a69b08aa6c4dcf54252c35d44928448c35122f839ba7d5aa36794345c928d546e2ecf01ee6e4969693b3d5a14936ab45266f19243256aace1624d0b1439eadc2b51b4fb3df709)))))))
(br 125
(br 108
(br 92
(br 79
(br 78
(k 8 13 0x19c7320639839e2d2620d3524d5e7b19e14b67cad262072b59867c0d1e40d33053e07799aa244fd03aacac95cb495a5a40d559ad84f7111212430d3891b4cc2bb1952666b33382739590d2c59cfc505495854d95a731b32b333dc1caa92a4192b575212552640d4e11926711c5d741c65644dc44995588c8419d129559b041d632485398394d1435366735297114488c9bc0de7d8cce4998a590c1c466663dc4566a3)
(br 70
(k 8 12 0x2bc57a24970e64b88314b8689752eda935784e63629e6f99a4ccf0705b0a94999c4999e738da3c559261067f25a4b692bb4484b44424aed2e20c9fa0699a36ab2a6811338c87317639a6e3693678a4c6e0ed525a9c92d10649ce49e0afb094c29aec8da32cc911465feb6a4e7e2376146606266bf071b3827a04952f89529abc1bd5e8308f99e6614d5eab2329687535aee5604d95d15391432793741dfe4cca1abc3aaee575d2ba24c532ee9b19296bb92b4e543c685f2ae9b5506f578579bc8382fc1c5357d2d261ff7747d561fe755ddb642c1)
(br 62
(k 8 12 0x4bccc839c4266b533896ccd0717f1b3992e7b0ce33d2746ce68f24e8da42486221cc7b2ce4a0a3c95115994c9fafc9c93f9296d2ef2590c1d6a1ac6716237c644feea51e924853f9994c2992d1e4b224f470b237cccceb352a8c86927a6933ba88ba56bb25703019acc47d6681afc9c8ca069592514dccaeb1fa4925aecccce15d53567272224ae4a8ccccf212e930ce0a6934bacc498c6464b318cce5954714992a333329aec4364e29a555d632267994e44497eb0d764aa39f8c0a975926f495b451d765189356427d1e1a28ebb95d3636d5)
(k 8 12 0x5240e67b8d81ed618dcd495a67112b3213cad40cea344a94119526df3b5185f8c195a0e730f2a4aaaa3998a352c23e7b9a88fe4e56738d87b3541bd66c12428ca8e4e951020b326a0428cbb26a2692524819295d2a454d03114942ec832c8bb20d036108924cffa0a2e19f1ba3d24ea095d664a0b2934d6c279236147499c857d85824ad6192a0435490b06da24e9316160a064a752362ccafb089ccd4ff444ea4d5a935524485828ddb4598a65d881225472510216d2c9e52641841a928153c92a25463d1462228199844a8e924d52cb42b3252b32b8da4e2567908da0eb2a4a04a48bad6549a5a265a52467ab69f88dd1e932d3a93f28c2be969fc94a596f9fc44484574f32b88c0c53457d664a19c7929b196ac9c41c44a0f472788f356561593ca23452b6b296f44535a69495664a553dc6d2b0d))))
(br 89
(br 78
(k 7 11 0x3d89333d4747c0c0bf113dabc499820e64652b27c0c4ce22af3d893abc90a2233ce6465214452f27c0d1e11941cfa6f0de1c89e8f519d499a0660857cce0e14a8f2bc03edc6736f8ca0e6f51a0c256a3c0ca3c9d1e075b0a4d82256a3cce0e4fc95a8f032ba15da7cd54dbccce22134b09f41f6562c27d8c8ca29e4de0c53cd27b196fb7111983a867267)
(br 62
(k 7 11 0x3a8ce1e4a3a566792c9c4e70ebac0c1533f1e4678192e5dc4423ea52569533833ce52f0707319e7240cf205f9fa4d7606f299611e65ebb111999274cd3f4e502674bb543a9473385da1c4e4bb27f47b099e5e29e2b7392ee7e872792d093a0681a399c96a0693a0c33927b1a5a754787520d391632b6a3a173fa493f2db4f9994c58e72938bad255d9987510ebb9fc645268e9cc1cdea3)
(k 8 14 0x79204752ec26a7b09e3da4c8f3a8a70ce7b40ce441cc1499032bd1f2b043a8e7e23c5da24ce28c1ce67073ca942229299e8e19c5de66af26649b06569511749c4acae8a45d27a092b9c92717695a733f92b5410e795a8675284cce64cd2733cad2a2565d9e45d841a8cbb3ca9499a4e19e8e1cc20c6f49abe56952ed3412649d1f2b2ecf24e4bb0af47cad0205357b049b10ea3092a172b57a3cea23c9792f3385326cde09ca4a49a09d51ea35291f53c24d772b0a0a733f4d847c9c49aee5725020cb27922475b88959125d14675ae94b12f3f0a9cbcadcfd778b20d03610419952e13725224408dea39d54622e8fa5647d36811252ea2577496acb45192b838126af95c864a4ac1d4f24ad4733c0e221761d54d8cc9c24e671d68e9589fa6c176b21d692895dcb5ab0d)))
(br 74
(k 8 12 0x29a4ecccbf21a9fa8c29b35999498d94f4bca5266cf81842d367eab27e57a2233d3f6a88c8829d6084ec6c9b2fc21b1b838aea267e60a8e8e7515e13b216084ce06cfa38b6c5c28f4983c3410a894e91fa6cd42766b3329a9a9355062f270a30deaf83907428b3c6d07a689d47c67cdc67adb338883a8bac30de46abd832112167c0ec68304297d2609d2f8af97c4ed3cce93819632369326cfe4cc9b05f4292710a93c6cfe9318299886c1c3d893965274d8d9cd7e46c8f0bf24e839828f49805d50d351f1b8f9cc9fa362bf1b479251659fc4492a9aa4c6cf6275827f61842b3c7327e4451a16388a36cf8686ac9c33d0b1ba699d56236930de49ccc52d268f102378575126f4681e6ba1e9d42965fa6890de6ba5d49b055f2b)
(br 84
(k 8 13 0x4fe427d2430d13f52cb481a5613644aed472f12b96a824352da48a5103679474714abbba8a32ecb688f96cacba12b9092ba0db45e66a2af2b4fe430d42c6c4692b2161a1f495a768247c0bb2bc48af51eeb1ba4846abc851455761a46edb2b90c1c067a7f6d95d251a0bb97c6e1a19f2b0bb1755da24ba4ac8346c3428c9b0ea89a38679d4234adaee5dd4a25764fc4d89b5db3e574996b5446a6a1f42be0e8d90895b3c5da56a59690756c4299e27e96d6512bb25b4713f4b6cb2b8693f4ac0cebb52895a759e2341d4f69d2cb0d9fc86ab1114645e0ec283395f07054d270757e351a1ecc2a3c61457996421266715e658bc1d3a20f2120ec29074690728cfb5d1361d4678387d47a748b8a3898a3b3c5fd6e372da489fa157d2225d4af12b6acff1a8d12b88a76ab39)
(br 64
(br 134
(k 7 8 0x107083579c41659fcacbf1124e292bb9f9498d96557467dc42257625c9baed0759097a38bf28e9b5dd265ad50a315667a38a72ac8d94f072062b23fa6e36cf958a3a6c9f93f8ca5c46d424fd1b4db3d7685)
(k 8 13 0x15e5d947619cc5c126af28e0e15f566f32b60c849c857c1e432520e29d82146794fcc12688cc0c2ed8321b69214fe4a8514949425ca3b0a4b398bb5458c5d90b51cfe724649fce60628e42125518f490ad6da17640d46671762731751cfeba7d057cac50aee8a12641abccf4fc41849906c157e145f94e4b9761cc2fa4c1be0e8357d76720cf8dd85115245590633e56285771913f306c2aa867d8c6acfc55b06bb398189720c57582bb08da14b6abb110935798d15e99d7556c195899b0460e36725f04aebab6aad833b90a340c1498c146abe566144b853a5ca3418c112651ad55f6116153edf499c853b542eeb1a24bfa4a8d762222964a4cc46abd832b09fc954a60aee432d))
(k 7 10 0x51a375b1aa8d8c3ad890aac61a75828f2424d6d32f2b62150d25626cce8d55911539614447d2368c92b889ab0d1828d5dcfc4adaa2252b5856d4282865685868a13e91b272958a1a3974959828da4d1a13544586498c34799c4652b479d49ca4228f2b28f3588a0d3acf))))))
(br 80
(br 93
(br 111
(k 7 13 0x46ca5133928a54f439a6e92d36366d05b686a48ff9ec6d190fa54cdb25299270772487d1b4a61dc6c2988136c95273f2362344089ccf51b1ba4aa44083ea064a5845369228a659ec7c1f4999cea64bd5b9bc954ab314927aa89854f6b3378d94d4fe4e15936d34a1b3c27e9b2705f4d82fa6c92d4ca651cfd0b0d)
(br 81
(k 5 8 0x46c66a0446e7aa92c25593f1dc7f8dc0c49cfe2369a265499fc3424b2786a5c49502b3)
(k 8 13 0xcd10326d3429433e06cda2a0422c9f1164fe649a19f0366cd4b694d81836d367e2b6cd04dad999b6d366b1904d17d379f9634d55926f51678b6e64678a2d1cbf6109fa5833d6f9bd1d5bccd64ada6a9bd469b0d2a654e6619f7926b4d8d95d0ab99cd47d27e5b4958919ad36366d4f836c6e2e51d4d26ea6d446792ba6d64a686193f4dac89bd6c4fd353fa8c9e1b2527246e7a929392568ba071b05669b1b27e568b96725369390fa45d9b2512e2f8732725f3688dd644fc9b612062ce4a2b3858bce54b3d409632a69bac6a2c5c8bcbc4e67aa699b2509f13e819b69a3346697c8b93e9b903a69b67e07337a068112ba6a2d4b1ba494512742a8b4d524216b24fca6a7e85a8c94564a6d450a5354929b513694d5240df779b94d93d449bab6041cca169b5944c6e1a99)))
(br 97
(k 8 13 0x8f8a93395f1b20649d46838a907b33e076109bd4497a6f6f36a061bc3dcd52b4d14d41e1a232bad6e6a718d92741ca6883c366e33c51d6e6b1bb1a449f95e818478de49c0caca3e498733da548fcfc19b598684f63e734a9454f5530712655d1e1527b578cd40ca4aa4cecf8dcac1271b8391b9f92f56c46eb73f08f8db3c8d90a3e91a7722e3034d8d847c6e7a6d81813acf56cf683c6cad9461cc9d2a6acc6e0f3d5487315e8ca756739)
(br 95
(br 156
(k 7 12 0x14d13f859792caa9cf54d58e374927f2523292883c65259993f938299268b2c624e0e738da7c8da2644c9e9a3468594fd0733d9b1ba4aa458c40abc9ec6e0e24a8724b652930b10f3d9fc5c2c3251b424a67ae9f42ccf5022921026728c8bae9744088b26673a489299c8bae9f5aab3)
(k 8 13 0x24ca4a8e7f0d0e6049cdf3f6a9f493c3546b319e2374954883a7e58e9b1b27f2786822dbf3f2320ea7392ccc28c37c35ab275999c27e379ff2f29a0db5b66cd636534d511b9ac6666584a6c364e16611fa6a566b1923e3363629ab32a6674924f0db18ab2a483a4e28c93a4e7f0d156b3a3a4441c83c65259992524a739387b0854d94c428a649a2c26649cd4f649533839ce369f067a69161cc1cea67fa8b49838731073995f539283d9666715e5867f25939632a4218f62143d8b2cd45ccc12d9a9329206d38e067a2ff611639ed268a28e9987b49a2c23c853693324cf69f3021268f214da0b29315fb1c7cafcccf695a69ce372b))
(br 102
(k 6 9 0x19f031334fd4e4cd6367a2c355161aa8ba2e725921a33e0683022d9e41e4b179c88da4c0b31ba4a4a8b09296516a795ad422c8111ba1a667b08bbca3c408a9298e6679590d2364cd3983cad06af)
(k 8 13 0x4d9e9ee361ec9392a7c9f89fa2e564cc45cfd3ea72669382c27daec94ea1334fe4a7d4f9490a2a4a67b0c9d03958ae9f45f62f492273d09fd74ba61d3f3ec9672b302148f81cac9610d25a153e4d8971194ec0d064cc2547147c0c40d1e6a88d9c964388fa435354288523d4a9f20635666834591b12f172268dc0c47cac40e362067d40a7c46d259c8d546c671474f6064b959250a69e8f612c5f95c6d3e8b09eaa5038da4a0bf1b0df36c953e28a40e271b4967249440d392fc6e56935a933041cae662349d0b1c5d06819cc1c9c829636534f906df5789d4941bca59ed3aaf1024653a2329d57ccc2bb259588ca4a5d1f6722728cccd2f13a5761b2b81b54999614f6722c29d135525236309b9fd1e3e13b3f4cc26e7e99d1c5254553ca7c4d3b398c83392245d1caca273992b7d66cf)))))
(br 95
(br 74
(br 149
(k 8 11 0x17958ca284455242d961b3f0153494f60eff232496bad5459110b345b549094d356922a7119e95392c1cab95324b4dc99190bcddea725aeb04e7330ab2ccce1cc9fab30d929194942cdaa7f849a3ea3c652539d34a2cf583271563fd1610a2589eaa4f67f618990b12be7ac12da868b28513f5a67a042a7f065af265f13f25a6c9d2612564eda27d699eb0428f49b6a1a2c638e067b0715628e934f849a7c42947214da60ac70228725938934cc58e931fc9d34e71b)
(k 8 11 0x46d350ab67a9a8388993c3446d5218d3618d33558c121a8951cfc6f847dbe93a649a0dad543512b32a21276ad46ba13fb68c1aeace3222caea8d1ba491b12559c9e1a4843567f5d2223fc41d3228d834590a34928549bf3f9083dcfc92ace4f0daa9d49a93f45c2374d6f90b358c9351f6aa5b46aa4b5d1669f8d51ab2599a374da492526ab793f41e8f1b077a68a39f9672786a446a92160888d4d218390d16639b041cd83431335591f4cc6aa1b47598a3a66b3242c139c964e1333d8ab3394c6090d42a4ca39264cc933d93d47d474ce0e26aa1dfc9ad8c9ad1d9e29a92c8582738d890cfc51ce71b060d1c46cf660a4ebe27e3ec953d0df0d4cc9c9091ba4a4a4fd3527e9a9367a2aaa4adb21468ff27e7b0b2b33eccd469f))
(br 134
(k 8 14 0x166751b5762ec9f09b1f68e8b24c29a9f9b692918d86d2ce4ed524e09392aec8b9f907049d864b3f09a92d363685025e6da69495667ebb8d8b337c1366d2ee55a4832d245f163a4ab2899f829cfd2f59aee5a4b51316696c944fcb31465da264b510a33d91201f68e5592aed6761938bb46d27237071166186f518a36fa4e1b5773f4682ed12496362b290aa32593d34a1a568dc1cb0a4209fa1aecbe53817689b2c8451f3213489c6d8420aee2d74393d464b3f42a641be51a9c6f8895183799533499f84fa572183889c9ca8a271b1764ac5dcfd4f2142aa451a560909360e52512a33a897a872d125524da494a744cfd764848991ba491b22ca33ad1c4c890cfe232b5486acb50704997c8caa2a4a4a6d559521024d4954653cfd22cd)
(br 140
(k 7 12 0x49d3e6d04e4bab309a9f9ea044ad021b4164bb36c855649d3f24e9fd752115d26a4a4fc26aa699c86da6d4fa14908a34f89f2da95a04559465fc39db53f2138a343a89f13e713687fa6a6d4284852b38a2d1a0839cd3e850a6cad1613f29a4c49a2d6613fa1854ca649cfe36bb2360e2939fa2d3ed53eac413f9589320eff909c4266d5539464ad5659046e667155a4516cd)
(br 146
(k 8 13 0x5da651712b2728b043887bbd265a22c96a1cdabb4cacc5da1455a2ecd00da734fb050213248c252da49210810e6934f849c6d626d4288125b392a66a88b8dcac28d024e5214d49a08139ccd270a639c6cda9f5a8206429904ce57492373545a459a711334f89f3693249c0df2da498d4b502bb1335dd272a2a492baccb5766d096a049a12795976b311627a4e50495d65769f36b05aa13f40aec9166a248b85da044284fcdad55d8d551a7c9f939424524aa36cfd76b34c89f083a2c5dace92504c0afb490b3a4ce4da01b526b327d7645cfebad55884fec2a49d48b96126d673906f9468159aec2cd3612740d84d546d272b11e424aea933f6a8a4d1c90a4e3649d334b53f47c2ee930920e28e7e2ed676140a7d6a7d)
(k 8 11 0x51a7c2565d9765aa913e6f827e374d0b3328439366d2c67526cb576d507f92b2ed0299908d546e2e237750df9699d28f758d97552cd13e0b396d25760bb409342cd7629e565d60851a7c8990737d1ba48bb544969898dd24ba14f3f88aa51a11b2933957516d508dd253e27cb35da648d84fcb3392ee2e102a324d6641c93b549f95d13938a06671117628eb628c733889c9ec39cae931b4fad49c92d22739a99077f95b44c257892e9320bf8158c67c4e73498daa4fb3d)))))
(br 89
(br 106
(br 93
(k 8 12 0x13f9ea5c36ac41e86256f1ed265a2932d36a64328da1330b33fb69b563190b0cb4ea27e4b47997a5c9332951525524fcb0c9c1b6b24f6921d429caa81b0cb431b615464e25e4dd246f8d0a067e97d865a654cc34b095d3489c94757e7f614094d27f614e4b224c9f93faea06925754916447d25b6a564fd4e819e83c8da2121b67e6f29a6c0f35d9281b67f25036cfe4b2729a4c4652537a8d62095a7f49a695493a7e9c9b42c69fd24ab3d02b7994fcbe1564b6193c35327d049d3e6d92828d024d09729d025d9e8328bb2d0a72ecf49393714f5b26e9fa5f4996c35525242aa5a811f42de651365a2b2a8c9ca492baccb64a6d27e194439b43990e559686f93c353289)
(br 90
(k 6 9 0x23e93a7c49ebb2b14b27e89d850244cb33925a27e96d268e52d27959270a6adcfc83a4e849612baccd267f471264fa4f2b18530a166937d24f5dc382c93ba4df4b0a4f5d9fce4fb25)
(k 8 12 0x15d20719434164869c48c84b929f68e8b09eccdbe21a8ccae0611195c0c92a3217792d76573345a549692b1767a1164ac8933cf52a40ca49bf2d86aa4446662575d819139c8df22289c0c4b5034cd0647d3e95d251223f414444ae073d041ce71f99d252a17d51c41efaa3d24e7332669c833d1c9f4e67edf06faa9139c84ad1657038ca7406f44d05114e825cba20c2aa7d3a8109222693d1d2b2ed7493933419274f92795a567a12795a544a98d9e9349589925ccaaecb46f93326696b7c459416fcfe8e9c827eb29cccc2ba67acc9e566d9289f5a53919481b1a95081d1c2cce5024a9742568224a890df9fa062074728e49cae4e95a69b43690224e12d54e20969f1039ea9b470e23ad5481a4f2b4aa7632c1)))
(br 96
(k 8 13 0x257212724f89f36a04559114f86727cd219c8329a37e229f36883127b0a229f127b0cad021b44f9145d0a79e855aaa044f44cd39bc96184d550214f55909c49fa829c858d073d1633936a42658ca742f227c108ce6f44d0497a5711099c1d3e257110752793e37c1ef7214e8894ac0e753a393300de73acc9e9a2b273aecde566d9284ad02a6d14479b44beaaa293351c99d56fa2671141c51edf2fae89f13f6f25637e4e931274999e9a9d8c89bc0d3f20481a4e931be2bcdf99a4e29b6f4de06831274cd1f2694e40d1e46426c4493c950214781c9d0708240c453a9f296177aed64e68192593cae7a95)
(br 93
(k 7 11 0x9783b8a69f92a0449d2658502df25e2932f4480f65a810671bce61b52d409f425f6f968339cc8fa5e8710e1b4e6afa992d56d2f9b9964a2244f8de19c731be6e7d51825a65a5cdc5766e47e928912faea5a4b47d26648509979cea64f49b25ac28599eac265102aea42899bc95bea5)
(br 103
(k 8 13 0x1474e4e72506713a89a4a7a15d51656a3a761b0309d3d84e9ec9592f45f0e8f2720954889529c969d3dcfc9e93d4e88ca74f73345844a749e93352d394e9c55e2569d0a8cd5454a88f2567b3228999d3b3d095a6656e7e7b2568f3224ce26674ec644acce067a3cbcaeac61c67f2b4ec3607112564967229458cce950a59c6aa95a75395794504a8f4a940abca289f2545dd1f5299ea67327a5dc4ac8439c7e92292aed1d398ca76670707d4881d61b11549131071f23e9084922e5a47e7a891495363e5364228b3d88a54555124e44795619ea7474585d1b523255288f11e2268f9c8399f53f2513e955a93d0914e6924cd399ec4c20e7a54d630a3905334b51283246931f28e27cba93788d1e5b0d14797a061c49f2b63392f38d54c5d1e7e1c49ec44bea6b5533a88d1e6626b552933d2267d9cc653adf)
(k 6 11 0x95a230311e97132af11e23cfa49457a5656b50096a725e965bd5b9396f29e068f9793906f24e42af83829ec28c8e21c48329d1223d2aaf0a8a3d222574f4bd3f33c0e229d)))))
(br 83
(br 93
(k 7 10 0x97294204856088b0c12665a81528d525c2149939902a53ec941162675d9f93f929654a14a4293583190d55486330c3ea5f034c8994bc342e9464349f4c82ec849e8a4c865a995299a1164fc944cc350a125a998ca313e54ccc445528b8a945e9213f779292f4fc28e7f590dfa9899a1dde1b2d425aa89)
(br 96
(k 7 11 0x12b0c64f888a7cd22069f4ad029d05a95f2b4085850290a965a4b4acccc27a819cc5c9c88b95c844cd166f88139a7c9b2511244d3f4084b9450bb5d4585be774d2de99d7606595289592bb69649f95d81820c9da7ede4d90d350a27683083819dc419228b05d4184e55590a0ce28126681899a072138a7d3b1911981892a42df27a8cc0d3e52c3fcd527516274ae95d88a3f3d39ccc9ec0e5695)
(k 8 14 0x22f3908b4fcfc0b28b9581ec7f22e7e7d4fc9410d45c950a0a99ce968b40d1e25c99a2daa07d4aa441ce4a8ca7dbe4951304f5259992d172b1be20e8b40cdf9e84ccfa8b1264b4e6df92a7d6a1069d22c9513a7b106df57b3c9585894a41922107531aa2c44494aafa9d2d3f1566acce568b9289990613538a0c47a44998a33567e295133fe725958a2e3224c8325696a064ae7eb186b340a8d265f03489032a672444991254aabc88c0e56c3)))
(br 93
(k 8 12 0x96b7d4b210b24883a8dad5588b6c6d2524b3f28d4b191064fe6e4fe3e1064ad039b854a8c99a4a963653503484216366acfc51836ac5ab49206838c89320451cdad51379f94a67cac2a7659f92e16da9c7d4b21929f48f8a58d903294a99b881a0e322a42a4a6c854adf097bfe4219a8b29a66c0c9f8da640a71b4f866c6e0654b56920a366a5aa52366a833a96a68b0932054a0db3f6aa7e4a890a8cde3646e5e1aa4d4c91b097cb5ab4911a25e8b27d0a23737494db4d4492e11b04acbf59546373754a1458d620db4305336cdd5225f49494a1863b1cde36d5678b12646a8909b5334914326895a42994292b143b0cb496d25aa5f14944521b28d59eaa3370a4aa2d55894728e36aef514cc967f0d)
(k 8 12 0x9f024dbf3f4fc941bf19435564943a9068b2a41029990885cb51b41d0621610236d95273f2221cc8340c1e570d57b342567d50e3652c1f5161f53e54c6d1e2574b0954b9173f2724acde4fd2b29266c368f1b6a8909229523292a6a52a7dbe33412641c852b40a7495066cad02225524f9ec6693a4849120c9f4ab7d5ecf07f8d89746d625182c6367f2429fa5ca34a81073d436229728c4a84c8cf2b4e67a27e27b3f3fcae1b1b5491b25e972324888f19c8885f59e367f95d344f5191679ecae2227b2b256938dcfe06c3)))))))
(br 102
(br 86
(br 129
(br 103
(k 8 11 0x55a4433a5696a3c89a226d12da8a04bcaa30d13125e3fcb61a0db4121b312364194f51bc9131b4d526224e26811133395e1271329c8396c36d2890938d93311f2d15647cd62614b8993fadcb6c2476ab090c10ff3f988ab276662751b51c4ecce6a0fea2cc49f95f8da8f3509d6f8aaa6a9da1cccee0932be8b330bb2b6938d9134788da7f4755cd4db19098dbc7f26a9896f9796e260b68f0b69d53825e5b4ea9d8650d114742dc6c86a9c9690d5566a98c4d26a9)
(k 8 15 0x2126d11b9aa6223c3fadca786a2414677027f69426334d4c4fe6d5584351689236869b56e106df0a98694a9b0898e90d8ccec22d5798822ca33f88b2a51f31b7884d5c0b68b479576997c4d4f470778c94e26e5e1b44c4233a33b863bfc9ede8329d373788b4fc8486d8ca94893f86d3048d94349e1a4354e26b1b4366e89a88619dc3686da1a368726245e6e28b170c6d3d34194913bdae4e46cc3049ba93221a9ac64da8728a518ca48c9e7e6f21a425022af1936893b55127fadaecb487b8488115e53aa4156a73d983098894115b54aa2206d31d29a8988913ac18ec26aa2d25da048916e53d375794ea9989532af4115bc6d144fdaa166aa14f3f98dc42c56d0f6a79f8ad95750d4f3f4ecd63333))
(br 134
(br 150
(k 8 12 0x4e913a8b3c18ca35d85dd4c5d898d446185a8caf590fe09361858419fca32628ba884909fa8e166795c28d02af098d455b5d8af37e1655d9e83ac8539434bd06bb10640b3ed2891611bed21571fd12bba88a8a25430895dd649390653da68e2cb415456162425d31a88c216c419fd135985a64519434b8834495b544ad93f1bf5b44d6420d4662543a2cc61644c498b1a5c49b7e637513650d261ec5b53abd9ea9)
(k 8 15 0x499871b0b4948c86d08b5ba26a2565792324c56944a0c92816bc6aaf314fe4a6d4c89fcdc98a7f2544d44a2a863fa5e22dfe5aca34952f16537d0e7f5b5d94524a89112a2d649fd44518656f94b0fe51d464b3185c9ca09418c8c328c99a885fa949bcfc4950e9786d113791454de7f5909fe366aa2c64df5b5d889a5735504a08a9a8cdca0ab215337a88add6412735adc671a6d2b2a984d9c5253191926ea924a9bd6527570c210e9330d5228e95c64e2036de526a99bd159f1b))
(k 8 13 0x92907271fe41aa71b081578af58e7e564834964f0b24e06d4c860e66336d8dc7c4091226289b482acfe495764954e5923692a26b29c9574942bd822b3719fc6e3333186b190b519311ab255d88f3556d09cc4caf28ede6ac951627e4955f0b1374955ecf146ab8a39b899b69514e4226a75992aed02135464274bfa1d1421e8651b56b6bb2724e451cc5aa92c2e4e09ccfc498a340b064a545252ae51a8b7924b59adaec96aa22e26167226c4d98c9340d664acf8dc5c8f849a9e7e45d3526f3f93a1244c6fa0c3053f99a4c4991f848755465a194d599a9c1273f8f9358484b93615e6ae45267596836d041b503355944d62219da2de6827512657861927379fd4636cfb6824d4f3f13353833d1fb2cdc458fe26675225aaa79f91327eaba9e2f2d23e4dcd585c9e62a9)))
(br 80
(br 129
(k 7 10 0x7f538894c5468358d1c106b15395657ccc4bd062664465e8dd25194892f8e9792c53395b3cbcaa23ca12276322a244d64448af22c4597d9f6106fadc66365e5512661b6a32f15e514464764d9b4de56d512fc6d3211b588772369ba89b44089e3fa2546bb)
(k 8 13 0x5861699c948f88397c44afcaf9996d15999c949f85ad256d4969a995d85e4bca4c889aa38cce336d2b29c9474993999c94516a647d260f7814e6674967c6c05951ce525859760a28b59dd47499f86f149519dcbfadaeca892bac8b59c8a8ad458d17572562bcc383d1692cf8dc5c5448e8a2d84a3a3b514c841abeb30b2b24647f986895196124b5951428c6d92d4532bb93836d1c156a2d96560db498eb3c2b689112912a255d5d45ac82c4a52f8c337d6e32514a2ab626f3fa89b5321bc1328c9153736cfd46bb8dc34938b2cad1d8d8226371f1075393a44ccc4e6222727b35445cac2d5165905d1951644a44224da2c751488395a99e360b51663739245becfa493912637cd544c9e62a9))
(br 83
(br 84
(k 7 10 0x518b732cdc8f09d8e94710799cad1dceaea5d11f4ae66212652127558b54474ba6083ab04e61651e25655c55e573332cb5aa37c2c532730b241a3cfb310a5a7e20dbe0ba6aa2547479686fa22cf20e165330b9088ea56cf08eaea895bd1e070d)
(br 69
(br 134
(k 6 8 0x91112354b75d90b95851e0c979bf53a3cb454e5e9593ba884ad132512ba9c1e172123a6f92b888a48b744d1e5f03)
(k 8 13 0x424a3c0d2158a3c54d33a6a3a4ce570708fd351d90b7cab88ea760627499a56ff90adcd52662c4e225647606454d4f25152d055d572bacc8458921aace4959599082decab52c6727d2c82675795cb42ae5947c0c429824ad1f2144cc49f97654e7260c596af5317144a93339588309fa452b2eee6122712ee9d9944fe578b99aac41d2b3882ed2b42a2441e72959c4e64ad1e15944907552673910bab90799cac29582bb32d4c2ee7e8f8911221665671083aa9762de568912b3d8529656e4ac348b3558385356faaadd126599bfe432515b2ba1833b6f93f5169a4fe22112b70989670aaeb06af4718254d4528a9d88cce0654c9f93b4fd3a4e4abcae8a3049fc1ea70b2a66fa562a72f5dc7caba0e4e8aab04306aa9db78abb04aa8becc67307a9cce4319))
(k 8 12 0x3a9228f0a35d96f2ed6e9d111468b114688a36922ac7d194f24c82a8a3485828f44cc450d3f60ab628b1d1829fc445167eb7d0c608c14e8c11829db7aa757998df2dc2aa89246ae0ab2768f2cd5f0a2af33aeb068f190999faa24c41067f2456e89a399f0d2a6306424bca3b7851aed392322a72f2a343496aa9c8c1186a35dc867e25e28697a26df2d28651a56a392f49451d0d2b2ee433f27e5bb7e1a1cc5ba743c9325a5211e4b784cd1ce61fd5659388a34847344cc4256c16794337c8896f21c95dde873f998b7304cf1473fa3c6433c50ca35dcfe226f82256e4fd334797c360677)))
(br 95
(br 134
(k 7 12 0x9351a241648951a944493f8d8acaf325938a48b249ca9855a0687212fcfc1fe4a89a8a641333f37c2561d6c6999fc1e429692741c4fd264b53fa1b7cbe2632789851976891772114798c9e4b0b08111e42964898d895c6d52cf)
(k 8 15 0x2365da943551b5da8c2bca32ee62060932895dd4e4a4e52524abb93858d46bb0bc946895dc963623e1ff2f5da642ed32448bb22539a4895c7c475be519539cc2ca9ccce33119e42d33959220a49b533654c41315e666ab6099454c6324d323fd46895dc96428110228c46aacb242d2b23e20617214c805399aec99cad02ab06155a34911f4123334992b2a721858ab679c64a0ab9597628cea8d02aa4d9984d90aac2ac9a59c6a44a491f42e421570b2ecb2998c840cccb18ff99c845da6c4ca16494a49497f9029999abc85a8d128b02ad331fb299e37cea1be205835308f1ee362eb1b8f88f0c32d9171b1be30e371f2ed2512a9))
(br 134
(k 7 11 0x20c46e0e9fa449888bd5c81d0d324dd2546d1224b1b9faec2de0641d3f8d96946c5253798c0c4bd1ba49032071b2fa4b3f5dd1c11157cacbb177511aa3557747968892a420cbb9bd46422a4579532b08ca92756a91f471493690abb8db3c1696acfd765793f0a19c48357c1c5d89957c96424fdbf0b)
(k 8 12 0x95c6c38a9b21106355222bcba9aaa96784c9ab170ca236814cc8577510819531b5884fe37035dd1c355761228f2ecb74591b37c48b54c354c7c2ecb71aa9cc5c678d544aa65a4fcdf2ec55c2c37d624ac8357976132bb23ea99ba2422d3f37e3e102af15f452ae16719085bd1c26547409214466ebb81cc42ee7e176cf8d84ae16af157a9844d4636113512624c53f4cd4c1be7eceae31b90aed0215f0b33c245be123534792b51e366aac455d2b42495c6c4493321a9aed17251762c71b242af095c6e3ea3ac4264b7909532c6a9c7e36bb45898b7c46dbe47adc2365faf91b9faee0719))))))
(br 96
(br 144
(br 92
(br 143
(k 7 13 0xf252a7c30cb324c598e69f26a5427c5da15651534bf5275b6817675a99129f92cb424e894185f98695083ccf1a1865f9d6daa92ce560398cf2b49e2c5982db5353e665b6970716dc5c6d27714f8237674f9664d1524f9d4496caac92faa892d665a25c9fa6a25768d2caa28bb12795a549fa6846d07c6d16f22ed3f2662cd772f09399c4491a49aed664fd36aa9d)
(br 133
(k 7 11 0x25449caf4a81cd2737a54a54f9344f8bf226622949f929332a49995e54a142da92a050abb95cb45952a3a87514f5950285286a6889a5a56631d1662ccbb4084fdb49ca9725498af4741ccde0afb6a4e969f1662cecebb268276a5c96b32d0bb5986f4fd3512166af15e5d8a5aced66f17610d2d57a4cea8d1662726f4f837a7d769d)
(br 153
(br 78
(k 7 10 0x14341d8d04fdf49a16e5daa4a5a7ca5acccb39152598b30d244a7c9a2245bcad2b5d31a676724e58db2afa13e4d256bb1919e9789302099cf649add2a29e9329c678be1948937aec2f89397d4f3dadd522865bd2753e9a6f4f83396f4d4bd6755)
(br 70
(k 8 12 0xa92044093eab20c46c4fe4c2fd5eda15f2b2cc41e969f928c6abcabb1b1d19cc685b19c124de732fa7c9a29a24b710cf79ae849496af0955799f1b2b199aac7437895c96969f448b355cb6d4c1664329857aa6af6501a892af54892aaa96cad6d4f883abd67713aa4c494d6204ca1025993f672684fcc427cdf5508cc6d43ac92faad9c9791b0de5325632977635fe674f85340c95120671bd125faa45756d88829a37537f888dc433a376537a7ceabb)
(k 8 12 0x40a14950cf176a94280fe8349cad2a0bb40a149526de454c3435f95db42050b554995706f57caccf4a9d412624d77555482ccafbccacaba5f554aa2410b554a85aa7c1315b4be9395a549b4d026a953e10244a157629f4d55c596b3250bb408aca050a1b164eaec6a16ca2874105d8b53e2374154d27a93adb6572d16d40849db4ea126cf12b53eda5941765eb4a26aaa92ca29caba8693b68abd96aa814286f0d0d568605d42d54b2cc6ae0852f934216aa89a6a4d2b1d)))
(k 7 10 0x2353e27d2abc9345763a1769309f49d2c6f46811d52bb2ab1d42a244492a2da21a4d1a1bc254ba938e881112a91125fa9e9f969d450d1283a9e40c419766506689aa89527e329d0499d53e4088eaa495a050a1272b1271d4a861aa41d52a224449d5524fc9fcac95a0f4b4fa4c8190346d3e4189315f5392a051a2ab111bc53eaa4aa4d3b65))))
(br 74
(k 8 13 0x1091625f8ff449b48d15d448a6a26b20db6d57427f1f2e73344d3613712162cab6d34a584dd53bb9fe89aede42976d0b35dbc849dff4d0e67f9035d44d66672b07f8fa165881e4eaa907fa253e3fd4595e351a033cce56ff13e3fe562c65b9fe9f4af329902968999cadff59a685fc2c2ca8999cde3b3128685a3e2744eada1cc4eace9b1f42ec640c2cce6073abd755f0b0b6993a69ce365164f1f05f83237d5f9cebb57a98732bf5d8dcce57191fe4e88b1cc246de1d5512e839aa63a1ccc322d034ea9d9e2354d08946a0454ef246a3b37031a89aca124da6827c7559a251aff0ff8486f3fe0e3fe5e25eb4aa4ff29b0953a76661d4a88a93ad14a59be4fe138d06f934849cea61335393453966897fd34bc933536325e5522674d84a763f55)
(br 140
(k 7 11 0x7313eb6849aac9f85a141776d2684d2672513324c9a27ce36d429b48589f2b27faee4a5941ec91b79598da8b8d099a4ccf268a327cea58db4e28d1fe42cff3a8ff588751267fac4e220c99c951247d855546511faab22714eacc5349a4ac9f0bb45c7c55e5640a3e999750a40cabce440e565153b9c93481a3e99d5481976103bbd0e5623f77aaa242569cc2d1f9f9559993381839d14ff5d9953aa7)
(k 8 12 0x3aa4cb111d42ab225632c2e72bf0b9a564d9c8ab965accae5a29ab2a163aa71fe2ac9f389551fe1febb4af1227c7fcaeb24d206134d4995762af652af592af6995cb426755559339bc754e1cc2fdfc8e97f4f8ff3a9069bacd1a8907fb528915799cad0a11309099d5499cad13590b295799caeb32d268589b4264da96a148599e589330e71b07318e66ff08b4cd4d768d056493d355599a7e129c9c42165e55999cac18d5646d26bb4588b05f8daec5d98c4cdfe934f82bc7fa8d02bb14606799bfd769f46a257e25aa70814dc31a99bcbfd761bc84a72ff588a59594263e5649cbfe6693272b1388999d47fa1654cff8fa7d2b057d655d9b94d2f24deb35113e4b94d564de5fccdfebb44a356725))))
(br 129
(br 86
(br 103
(k 8 14 0x16d073113149c4c9cc6498a5a20e7220c96a4e262629ce3633610911b5062d45b0b67b1222da0c9616c40a444f6128c9b41b49116ede7b15219cdf3689c90d6a25a9ca7b7d2d3512da4e262df1319d868f2724e5222a50944e6622247513a8aa444efb390a98e97d89c267a1478ea264521296a7281b093912a9586d9c83ba4c9cdf6664b30e329d09129e6d418a7a4d478e93309d99a0453f5a6d8c896d0c6165b4f263471679c99964d67b485351369a8cbc50cc63b87753ccf3389aac9c88397851e628c9478e96ed24444e503191314e526a3c76ae1036103a96481b0ce44292a408933acc56a4e53128e55e629cc744e71a4ac645b65a29f7d9cc4666b90de534f61ac474991e4b53d248b495784cf489ce6fa04916cb513e4991e6db4cf4586d32d0b9b194789ce4ea06d4991ec327a9512f4f6d29cc4ea31b)
(br 93
(k 7 11 0x1dca72acb9172258776193c3b844a8ca71dd861614095667102772e64f2f08b16451aa4248931d9b6360da932444b15236b0d3a2445865a989119bddcb5851d51bfdad069bc9c4b409bc2a45349bd44de6d8d8298ce935c86d2624dcda20cb0ce5235113788a5ea1ccd02af)
(k 8 13 0x8889ea63119babc9c9315e622b911933aac1be4fc4ca889f84c76aa59575103550de40ce63206d25a0c504966362693054ce436c25261b4548df36a4c37a04960da930de8134acc0ee4fc24da27e4f0969f40aac368499b4de2541a672849b51ec39ea744091d55828d02225571d9d91d0b73127c458b7e34b0c750218c8b2864f55cbe2646440c741a45a9051e24dbe2065f1313a47b0c2d51e2128b027c5ec24466ea340abe7a2869f37c4bd0237e333b07b5c8a8aa71140abc5c83f559375bd3e6fc4e66a717147a3644c51e629eaac0ab1bc9f36da67b1b4484b68e37927712626d147229311bcda390935591e599c91b4b413eab93a364cc4ec9d1b4acf61204b4e9566d13a8da5632b1)))
(br 92
(k 8 11 0x4b44ec4c4ec642d8a34e840d856b1d09724ea39f8a196c93a8d3e58d274bcbe96349cea9f2d2ab97e8ebb11a24e3a25a98dc4b6a335d2a4921398ca344ae824ad199ca748da272d14f55d2627ca9a3c74b611a4ad614ece427ec295cb4256620593a93a9351ec31d5ab3c4c5554e59e263434e53e53ca7a7464e572d05fc68a913f95dc65b318892b286226eb550c78b5b8a4e9f318e89ce3415e859cc74950a56793e214468bb42a049f2571e598b72cc9512acf2ee9f4ed763333)
(k 8 13 0xb11375d85d66f1199884dbc40d84b0aba2eea258613372d22d31d44f1a20441aa65a20d13aeb5488911a88a322711546f2106a9c485e69a97dbc88cdc28d036184a767a8913a98888b548ba56998dab11515492f0b593a3b6f84a767a951624a89e93d9ca046d25412b4d36ac42faedaa0ca18d369234d4ad1c4e4da255473d273334ec642c96a11d9eda427b618ece5024748eaa427e268e97944d1d84a751245d2b27497a57111094ec75310a38ba2684897c4e8e445172df334fa562d484a763b3d4a855e7a4f533ae964810aba39574ce3a1bf334088ed1c37d5733aea144ee3aa9a549d95d039ddd3ba3d5e561474899672226bbd0d530959eaaa44ebb6f99a7632a7)))
(br 132
(br 159
(br 89
(k 8 12 0xa6c7cad8bb9b8a929a97da5614e89bc9c0eb91a2947a6ad71f4acf44bc954de7a13b0b28f550b5e2c6dad92a9bcf64e0954ed34a6db454d454a96b9bcf4204af618fab422471468811c55a0ad40865c2abb5b102a74e8b6aba9ed1c3549d5163f4d2b65353da3cbd2b1908946848a04ff56846848a055abb11a56aba2452a3fc7f9d4dab1a38952726d29c56aee7a093206c2911225aa64c09651134db89b63e51d5527a56a5c2251a3fc8156aee6725)
(k 8 12 0x4f4891c4585024ce36535aa4d8c8a3177431025dc2c4e273b8cce4a9f0245bf5350c96a7b339289ed0d338c952a708b1166d55a8658c49ec6a190445919b1a866d3196d3fc591fe4e9b41c52525abe4f50b57a052604ed864f0b51888a373d287192e32513d8d94d92e04b6aaa5564a8516d1ff25b8a5e662828fdb44bd3a93a3646c2bc7f61d9cc49d66e30c8b2049d47d4f3d54ab4aa94713aad9e81cd4f330b11d636aa8a3c6e7a4ce3229b1f4f45c6de5353dc0cce4a9307325e6685a8d3e95))
(k 7 13 0x6fa671f25e23ea3b7cda4be662665156351dbf1f4bd2b3d0bb9792f99a2609333d2c898e24452f99a5c3b906bb0abac845a248d2c475a390227b1349b7e3ead02251a2bd5b7b5d8951129ea34ad09f589b4a3a3e916f91f272a39b45663ea3a4456a7ab5a591f0af25c6756e4c2b6f22b6e32f99c9412251c56e729ea06f72f5d8af24a67272a3cbe6719))
(br 141
(br 139
(k 8 12 0x9b88931ab4a8a7728a81adaec4b9375da7215e934f8bb24d02cf0bfa287525a9fb093920e9587556d141ccaf4992d40d859eb9126568aea245193eb91375e49bd66a2ad5d89c9ccac8c39cab4474fe205392cb595aae59f2505dde42b35dbca264a4e4e22c52a26f71137b8d4433c2bcdabbbba8b790833690252c276e32717693a044ea55122748354da44b95224b792a3375dd642bd765652792893152c39bce55b3d)
(br 149
(br 92
(k 8 11 0x18c0be8157a4c499450a67f5dd1c5b6963f97625b274185c6da4ed145c49b4d04edc6c32d39c7cc0a725d856af24e64b8d12d5ddb50229abb4e49cc944992d3a8a525a75235776db882eceb6d01ea251b25aeccc5042ce855691b6509f23e2ba7f2be6693a09d6daa90574852d85b534e6bf0b6565455355d378506bb370bb4d42abd2650412769bca334d14d499861fd6f458f82fdec1bc852fccc0752fabd26619fd9e95)
(k 8 12 0x2c4e613e73575272ba8924e9949a540ae9b68e9315d36ccc2163e13e6d5d89fcceba4db68b69b4e222c8f9cc4cc85b693315f9996eba3074724e60d93a2c7e9a934ac642ece611910b59aea2495498c0d74c0857a26bb592beacce6672513324d9e0c65652741aacfe0bfd967e4e6be9b939216669357893cf5331265d828f45ccaee336d23e5781b6c67f2a6af5da0c9c93951d76303594e6672545861a4ccf224578a2c7e4e18da0a8a2be669333c9dc0c652a1275911622e8b7900ecffa2de68275057a2ef2a28c3b48c316337abd0610649abc578fec39bcf552ad))
(k 7 10 0x2146d498ea12ac326e93a8a8aad13913961cdc30d9e4993a9556cf48f82bb4739db66624c4ce327329b27928950e66529a7b02a695a3c64e76d9e9331271f19e449535148cccd76634ff2336d49a34a095d8ca757233d531626798c558accf49293b8d3dccc58a8cc98df9994193892dfc547273716dc6ccd5e24b337fa4d5a9f)))
(k 8 13 0xb1a26673d0a2a56673115a15b399ec4c9893d126adaca224c424d5260d414485590289acab65b1f13d0a3ddcffa8a2425456965262eea3d744695b5144d66660b138a343fd7612236bfd62ad9cc941773a93b3d538aa9d52a24d5a4c52504ed1d3d398ffa18952ee9da76671904b3187f98c5163333559251ff1949ab53e096a66899e93d98c4426e53cf51213b551455a4eb3d4a893a4c4a8abb4a2449aa4498812ad135956c7c56856bfcbb3683fd76adbd96b250935685f29e8e16dd0911c6d166615b458f9470d5c6c7caeccd122b46a85f2bb477f9b56212ad512b459e899a9c5153d27385368ad40abb5b12fa38a3d163e2aa8127aaa99e66954ec65673f)))))
(br 111
(br 95
(br 84
(k 8 11 0xa72ec3a91e474b15588fd148fd4d5b5523e54c56c6e6a2eca7176ab1625dc6e7f3d0959089515aa7102bb05f5daae7e12a1f5027514f3925a484a73eaec89ab6a73110729c59aed1a1773d1772d031aad1b5da351223e4493958a3c8f912588a55d8bb2faac4e5622665f5dc6cfa2229123646d1253c752b4909b28e8e2a627e519d51da1c84524a7a3cb427ea34aa2727858b6cfd4328659a944867e2433f23696d1d3d52d24988a39fa9d770d)
(k 8 12 0x348618cab456ad4a281cd5733233455391958a442b5630917346d2624ea6156534e6914a83ecc48ea556a55449577531470b12d989392264b33084e346d48a554b210914b68e0db2d11924f5142a844b64aad12d1322665a6da3a957624f4506d9f8b4a926da388913f50d326d0db47528ac9b55b2d0912167e0a2a654936cfd772185c344255a295220a9cb53f56ad45455a558a4a84ada2a444e457ab40da4f56b556a149a7cfc5a95b51102af48ccd26025ab5566a9b44e64a1f49aab51e1cc6d28e7d55a456215b3f23e5295b4525e2329923292ab67ed5092b556221a995295b4955a296426d10d50839a8439c950d528b691fb0a04a8a1b2556a443e8e617c3ed24594fa4e5432540ad576b3))
(br 103
(br 89
(br 90
(k 7 11 0x8f13d9cc94a48f25488ece4ea26289acb399292523b692c644525a3cb45bd538992544ec24944793a7b226a7a5ce67a7d13e8e84f9513392349a780e75199d260e22292a7d1d9ea540f69da4a7a1f53d9882049d3b89d9ece626524a7cfe3e4fc175033992a844f9134992dac8899dc8f54925081b0aa69ac4e72ad)
(br 78
(k 8 14 0x25b491498fcf50d46416f97ab48ed35118484bea7139c844ed32d8681c63b091433911f9fa722268996da69225f091472b6133f2f6ad8b7d3e27398c9b44a8a3a725150854c365a1a44dd5aa98e8a927a56c25498f8a3cfc5ce7f1f8cd1488a3e47d5a0818fc2489aa9392bb114745348984c7e9213597c254516f97a8f390526d72fb794fad8adae7458fcfe329103b8dead549514498f4d45e69ac4d444487d225531123a89ce67a5145dd76aa86f31e88a26c71f2c69c850ce67a5351144c4e9215589d9d4f1634929f350bb51ca7ce5435d12a2bea3aef355694726b3950d163333)
(k 8 12 0x50d14a2a428b11a5084851349494516933d529251071f2bd5a491094e54a2048925e9bc255a29452c252114339459252944d912ad485766d06ac65625088fcf539044da61b2d21b21529e4a691a3e8654641249e293512ea354228405da6d264289292535129c8525626522613255293923e4fe4a4488f58c245b53f107098f88f31a81898831dc84a064b5156a4423e7a4b4aea5b494f5124b49088b26e5ebb242224a2996227586889849a4a24a125a0af9baee430d4693d27b2d25b1f44c1b6931d13d9c91f46a849f8bb96c35aa075a2c7d212424cea31d23e8eb54434ea1d48948c452a28a9bc745d48fb19454d92b1f1554f5aa9a9090db2da992d86c4d5aa9)))
(br 86
(k 8 11 0x50d3325902ab2665aa321099babe369312624c50aca24ea345093b6cf636a923246c59e2692ce454c938da270908324d3b194f82c7378daec10a9e8eb6d8da4d5335236089b489ada47f54c6ea24642542b2af49cde36a9a2836d643190642841a275936a2428b37498aca6226c49abeaf375daa65b0d06db4a3a5163297826b454ec666621319236b55589cc6c46ed2585679cc4c29e864349cd15338e841923454fc29e834ecce328dabd2703)
(k 8 13 0x4fcdc49a242f8329d4a695125212205132128a224799693f90c354a0931b2744e8dad51f418c534486f1f61b372a612d2eb549da48486cea9cbd3706354e8f1b8697d52bb0a525a8492b354f84a98c4a895a4c6c35539a4c4d5225414c8f9cd4b5390ac4485392451613b1d11649a54286938ec35522428b2a454916750a590a7c4a91a4d4fa915888ec0c92a7c9ca66273259f9522268ecf6067d206488a89a4794fa556aa710344c1371b2acdb094f85491b46606911224649bc6e8a99a7c459032a51a1193d91941c0d3b3957889aa415f9a94e3615f8dcd6269f06a93b39899392733d8dc0c11b9eaa68e494a4a7b1b44d3e40d2546c54a07139ca4d6a4cc2d4a649c6c2d4a62d49b49cfc13b1127f1b9e827a4da75271f0ee2bd1a4ec6e92a915236a3646421636a9a2c3576a1)))
(br 93
(k 8 12 0x6d125248da48a24a726e2eaae8a31fe5a5d097da4929d1b6924f44e91f4b51a131978fe632ed254e46c49893a4cde47d273bcdc2668931a9d5aa915206320ca344aa65a0f20b6d1c9b6936cb45265a9889ecb49ecbe7ea94d810e83b495193a7e26f2798aa41d54610443a0d1216554cc498ab7592b76936cb55b0d2624b53344884898cce5a891062a5093bab63e0ad36cb5091339cad64a47444a3a8caaa29c7314effb7cbc46a5aa2c7c2a48fa75128ccce9227a4e84daa5131109eded334486d4244989b378ef3756c7c1b67228e1224f395ac942c48d2b6121bc5f0a34ccfb4929d3b199f8ada6428ec279097da4a39685f93aa61ab3)
(k 7 11 0x58c2499822667134653e254849c4898ea74999625393a2754247d1b13b3323a475672d44aa451d530d1662f854dd52d899492b51911d4e69a46444a8d3359cf53a1673309ea2d5a4f4a4d1d371b0b39cc65630324a24d4256939538a71399ea4c4dd2653ab5522268da84ad8193d13d9ca844b8cead0accb4accfd5b1f15a4451fa484e5435d08eda5393ed267a9d12d4fa3a24aa19ca9d66b5))))
(br 129
(br 103
(br 86
(br 84
(k 8 12 0x4ce5b11109276aea1c745d84e67eabaed0e15743aed871b11bc8857cbd1bbc93d2762221a75988d50ce50d2f57c34a09799aa7b1bb484ed0d1b25e1fe36c325eb3a8a544795e179a2abcf625f0d1174bcb69d61a9c59c8d91d0e1fc56e3688a1d860ea2edac811333acd4a2945578becc667113d843d0c5b49211ceb1b13f55d1d43cc4998872768b1102d90e759891bbcce526b92362967f2d5335c93923cd527b1b26296a72b94992d4e42d8b94350f2f151b6a7b1b61851cef2f2de8f0a8cbcee125515bd1e5b12f869394f5336a99d6713)
(k 8 16 0x12d25e8dc2410e9d8ca5a2751b237639c9194cc6a8774995f3fc6e122661fe37091458d98611999d5c8ea334328aabc6d0e9d1dd6c4e6562468619c4ed5c276af3323236923432132f43a0c4d50d969359c90225c832ce874eae414e4bd069d44886902850b32ce931ed7f2868329c5986f49906954ec6422293408832553ab9a28151a19b5070d2048694e892e65a204a2922a710624d02b99c92f0889ee661b65e9d25e8109f9c67b1b84abc46ef29e81d5021648196831a744ed1d799ad842689308fb18e27b204c28888f4fd2d2bceb315c88e95ea71aa8e89fb0d638dd6c98ac21d70a56c4e8ea8dde66a4751b2c8bc9844c5267540ae44b4474b240d948d9854ed1ec22fab0a067b139c8d54b43e9271b18d9ac4c57eb68ea5e56e5b6111b508e246f0a44c388b31b9a8a58f71340cf612b5))
(br 106
(k 7 11 0x44e724ac8d92b4ea4c8ea568ba48a9524ac92ba4d7411659a4a27399ead419c894e88e91d44e5b4913a4e67a0bf3da2a844466695a3a952561b549147a4a268996c355212f24d24a5ac369059a4a2739045ce65e959498ea856ab3133434a2d865a2ad0a2570d292b4a731d0a4a4cea126752db3359656525132d549494e51d23a96d845b65a23c9325e3b4f10e4f92d889478ecad6ab9)
(br 136
(k 8 12 0x434434e2a712a1b50d428b326697a56831220be6720d024ac7120cda7b4ea8429e959d495428b326617d3e7b4eae4426da4189a9024ed850d2f890a244ecac2f8a6815caec598b33e9121dd3d4ad4251490a7295d2490a57555c84f68b5521a436432b4a8911494e92a670fa2932b4eae51e15186a8412b9ca429daaada0933ad3c894ae1ab942aa44e67a1d41ec8fbe909b0cf43a9090f628e7347a7e7aa73e84889d95d244fcf52a09fb094d47934526ba7503ba45394ae929d2721394e9d440a7cf62127527d1f3d5089ca935d0815d92d4fd845f4f62753f4f2ca4e94908f4ede6ba5956196cad72b5)
(k 8 11 0x2423dae42cb0e246de13a5167aa533acc4e4476d2476129ccf4fa2627922d2a4256f30c8b509394744ecad72b52564ae929e9390bea924451692204be9d578774ac4e6b7612b2526c2566ba476124fe733d5a9592e75109cd6ca38cfce6b65f5d8bccd41f6b7395ad850a09c9fc97a728bb9a564ad3522657eb739b09612b2a4d74476af090f7399ead51e26a8ea569caa44749fb088124e56b509f475124e6560b23a93f612beaba8f2b5aa3cb4a42ad921bc939b99655b579958a3c748eaeca295d9ca5a81b0a15731b))))
(br 97
(k 8 12 0x13b3911b434daad13621aa7448338dea30631b51251a749f9374fe1a4366285508979319fa9c5493f4c4da535312370d44cdd5a4fc49d1b3791146c37a8e7ea11464dc55c44a8cc73f888870999f92e5f1464c889549fe36b926e505378d89aa5b1b1b4fe236891698da726d9fab6b6bb15a1e4b1055c24daad5184e4daad5d8a2a2232a9c4ca229511b9f851636abcfe6e5153113f97c354ead5482366d50ce415d4256aed6a2371d2ec23c7b50ce41b51e16fabd44fe2a5092649cd3d5f3dab42a2895196a112ad4a8ad1270955b0907123d4256ce4db4d2225191128d425384a9ec56d8126f9184a726d0af3da9d5b3f0ad97909084ab6df2f2ba5450956c442dc679bce4da4bd5ba287b2229c95a8f5aacd3b3d)
(br 93
(k 8 13 0x46497a5c4b4544bea98693d8ccfc2a45a65f0906db4cb6924dc97a5b49a884fe5aa92767a8923228b199f884a5a21d279f9bc848b1a4ea924f091d9fc1bd5249c8712f439bd3a1536554561969414b6133703fcb5771b884cbd0e834492d0db270c63b8db3f10921e5e834bab44993e1364993e5ba39199992d436ca2930d2931d0a3da44dd25532d449274bcb38be99cfc978b0cbc5aa5b3f2fa049f4bae45ca324dc9bc9cde4cc25b4944a1a4d17c2932d4251286cdc3a8673cae53e21c5f12c86a2e17ca3ab7398ce6c4da4e4ccce9325621b2d4ad273790d13b192fdae7e2d454509a4a245ad069bab45a5530d05fa3ae65eb3)
(k 7 11 0x53d66a917215a7f15a2e4adada7d52b714223a3dacc1ed672b5c844e733d56ad42b460692204ad0bea19cace7a2b48cacc4e546a681fcea7b0b7882a93dab451aceb73d5ba745a96651cad1224f952892365fc8f9385a67b1b4365e970ea4be724641f4de1f4ef274f93d2a30d54acd6eb1))))
(br 132
(br 103
(k 8 13 0x44c16abf2862215713157252bd5b33133509335d85fa7aa15a8af9ec99926af56c6c8d933929aa266a10539984de67251339bc6d26ad57829a731c6672524aa724a1ee36a12c64951b99892cccf647d2515e2bedb1b49ab56b3f2322945fad64b2109117e9e9c64a4449ca842fdaa9fa9725458b50e29d2664cc25e81a5c96a64644ce6f259fab55e2d43393f0fb498ca7420e5e20e3e2d440a464a2c643d6c4ce3f372e25a8a8a0523259f892cde6aad5dacc2728f8d93f1855f6722d51f498888d89d888bdaec1b4ce25f2d99acdab494489a847cf49da4c443d91d16b9e840cf56a4ece44753d5aa3e931b50899a6e8987513f3d8dcd4266a74de7a27b118f9411419bd453d8dcfd5aa9)
(k 8 15 0xbf0999c4f6a712e36ab417f2d1335f9f4be17cb127632274534aaaea5a4ed245f8554cc9512bb03fadf2f4fc4ea6d764a95aa926628d334483aa4ca7049c966624a932767ead5a819e6e16c4941c7c9792f99c6447d2f4c8995a9190ce43ab6672512716b1f9b8a347eaa19c4db68224b22b5029915b568a3aa2551f532a315a44ccc1f5021d5652cad64a33256d3392ab453a76333f0a33e86528c1f57f334c97d27e9cd956a11f4bc2acccfb652c45be5e4be669d8c8519694cede3fd3e58954a90a0c7d6925f333389f51a7513495dacc112ad9e89d474ad5a8ad47c27e9aab53aaf5991f13a5d51144888a371f4ad242373f8fab446c9928c8dab6b649d114bd662ec8dce44466e4e6362af370fe9529d3aad9fcf552c3))
(br 103
(k 8 12 0x89244b50da48844d253a05d274923f89f36d2455cbf0d54a6c21b2d08124e56b54f86526c499365f21a21a494ceba4ce5a890932f8a6329334488ea1a494d9d552b90a9a86a92f8a91515155754cdd360e68926e4a0afa2c5c56e724d0fa4e6565f0ab97d522a68b0d2a24495947673255095d4b426c75b692d92c845668a4ae430d09b9089bc86ba242658e92b2856504985f3fcaca6505214d9d6da2836917e51d3695d144aecb2186aa572850495372ba6cc626caf49830ed35b1639ccdc30e73253b84dcb4d6eb2891728526eb4a325ca761a26ac31fc8696d9fa1c2868ab28ea28a6f133a0cfea22bc95d8c10e3b368fec34ce7a0eab28a3e46a2286b2546f34586cdc1fcde439374986f0de43da56d24821c7fb488724e8b41257393aae552ad)
(k 8 11 0x4fc2bc42cfea2a109fa1c7f4c96915e3fd4512ad0a8a149fc5d424f5594e50d21a2d30d96a255a7721a26f3d2145f509721dc5fcde872a2b6a7a1dcdd5a157ad885a8a844350ab9086d6ea21bc1b67a832e6d2ad44aa428b194d91956a1a4e519434a9a3e8693992a6c5495186a4a8cab42d526495194fa1a4353616a9f21aa95c97e7e49496c344bd0692a1aad1194fae52e16945cf492a7a4953d0814eab62e0daad86d44aca921ff474f6d24f5498b85649156d6c12283569736986cb49e89ed744f85d274a369a48378ff0d10da8cdc21ed283568a4c351d05da495b86d745a6932d5caa512d5))))))))
(br 95
(br 137
(br 99
(br 138
(br 140
(k 7 10 0x1165949ce44bd39ba8952ad821473945d3c28f579e8a113e489327d66d0456dbe8d93e3051ba38a514a2f24d50b345899a7d9ccd411aa16f8a18d84dd7f49c6d3e5053308badcbeaa26cab22c42c59a2d2ac114a588fa1567f24d431ba3d7428f2f598a7aaed528f2f458950954cd3420459a55168d608a6a4ca6a6e132a1085499f68f5d050b1693a3cce372b)
(k 8 13 0xb293096a37719ca12a52129cac4a9049c6e564b51b4ad5dbfa64589b25192b4c9be2d4a3c24d9146a9159049d5eb37995a663628c4ca3e14755eb32b2ca4cb0a3a95acd822a445855a8a6422db2df099a8e76126b311ab14596195b06aa950d9458d98d94d13e06d2ca4e571bacaa227e1213237c97de4db1b15356e372b9c819f0f2b1b29c95d4ccbc9c8d9426badfaa92b2aa19b99a388b07f24ef31b958852561747da3e66ba9925f0912faa8559172f46e8e18797a2d1b95b641bf1b1164be372b4088b46ee29ace6c2a10c137ca90df61eaa50587a3a6485af21361f4b61d4859651699c38a322d5b42dbf39a995707f51e5e1aa60a4eaeb54ce5731))
(br 108
(k 7 10 0xda7106d41a5526b111a11a8f11b554aa8c1028d15d4296632ab1260df36a4d6212d2726d32939424fb254353207dae99c39c9c2ba7d338ae974339f51739508929b45bcdf41cf497a4a28f25418929b5235d0b49b6da4ae7a22c368ce22ce6c1aeccc28c9937ea28486d11f3d60c9d2ab3)
(br 88
(k 8 14 0x2732b93dac9ca134725a099b59be6d9ccc4a3b049c88ca12d537caea4e9c939245326f90d42c6c55c1665b6b9c9bf313681656a42c6c3e93136922df5286d04acdf9ccc4da7124e4663684a558293045926993540fb496ac244991f213476a8a8c350b1b2725ae5b31368652626d11938a1438a3582ab08b9c939264479329112f4c9bea90933694724d1a12c8b4ab064e12a2bad53ed1c468fa264d50ca36b052a831be468fa0e72537cc14aa4612b3)
(br 73
(k 8 13 0x56d1e6fc24929be22c8324a86a46d727122505254253e2149121248d8c4264e5259b475289f4944f4ea92ae5831b262131a9b7e5a051dee73372de2b739496bb478490d19a2645a9433936cc44adaa47acc544b21655d518b92128f0daa30ea99928910a1aece5bea5036cae7a25a9e9657216347cad2ac193c2c3555650a62494ab529821655d0b3a4c244ad332514a2451695c4498966d514a4a92b5cb04564c4c11aa2454a60aac98ac6969832bab8a14c448884ce616a526212b5d2cb054618223a306736b0eacbd8e63175bdbe2d4334b5bc9f419b63a4c7c9c93e48a8421450a444e69259a69714ad1fada9451eba8fb063733)
(k 7 10 0x14b0928e2a54b1b1326a94a6090997848a94c18daac4c4c14c899151668cd1b6733150852c249c94a8fb7d36558334a5519173909b28dbf2d0c14f89c9b4aaa4a574aed6e72a511ec151845ce4608a11f672a359c9ceb0b)))))
(br 111
(br 134
(k 6 10 0x22c59b64458a5a880f6a3b1aa6630b091a6ad22a5b31b0b34c90b548a91b47f0a93fc2d4a093b484bf165c6d64908936acd171f0636a68b2a6a398c2d5b2d)
(br 139
(k 7 12 0x4b445ce49cb6496c7cb182554aa322e4f0b27656e5a0a356cb460ce6164e5b2811b20c6d455b318588f89896c8b0b1db6622951ea385ab65a11693116d92ee117779382b64ac11460a322f1aadcccc5030b9cd4c2cea22b65a366722cc2eb31262c1b5a4e673726626e5a58899891ada248e93b9cacdb212d448b1ce444cb662a3056cc65a9385ae63539ca2e16d5)
(k 8 11 0x10b4b442e7296a2c42d5a217319cd4c102a73d8d929c8fc252d4dcdc23b076c939588ad47512139adb6425b53b1c7d371b0d95095a1263062a6ca0c36612999198a9151b49b8da4499a1216a2674347d82938dab52b3523e16a93122b1366b64e67613948ac48ca7315366c210948ac4b5af6933666e1532d15a295230921224666930d5849375493b4dd394cd22b108f2047b9c9334a91d1624c943396ab669254448856b04918fa2c0da8b2c55b2d0da48845a8426eca7d6cce44889da44c105d24d2a8baa8a116222d27319cc56a6b3)))
(br 141
(br 134
(k 6 10 0x125505493689f20404fa3c9502494afa8f414fa24a4aa2a0aa546cf0854c92b6180ce855589551d1c95b0d9ed9)
(br 149
(k 8 11 0x26539055cb359153393e83fd64a9a9aacce5433d2ae5269a0bcd3517198a848aac932a59ecd1194f6661fd3222a99c6516266575324cd1719099574acc552b3d498cf1fc8b157929322e42c8b639a556a9347b044288f224b6a844d9f6922d47d9e8a48adde64a455436d0fa6064a33d072c31550cf52a11a66c648acf43f89c8cda4a7a71ad8c0a2ab49c68e8f0955a93d27b155893d549f44288d2733d3d89ccf60e272a3d84b0ab33d8aa8516d9)
(k 8 12 0xb1224468fa19c9ca8d4204f50a8d5acf09b102b68fa13f0928e7d448591f48f56a8d9ecd20ea3856f1e6f8e8d19a3cec74ba28e954c87b234b28b58e8b59ea8454e0e7d9cb640c2849fc3f8da5a917472a62791f3f916ad092a24a3c659e8aa8d8258c60d1c679618a818546c141cf5b219e6c83eb3ca391f4ce9a8966d242225ab64c1a3cf407d11284a849ea9a8d9ead548ad095398590b23aa4a7d51ad42264a23e5b4cd5a0af964f62b4559b51ecf51899a552d21244842a264a133399648f8c9b416d9996ede2129296d1e13d6f22e3ead49b0428d1218d2da828911257eb6184a4a269b332331549844a4c495221cc8151e66ab0a0a3d5a11e614481855a592a43da24faa367b353f35)))
(br 147
(k 8 13 0x4d4133316acac9e88b4de6a0ad67cd41574d9acf5530927a458116b159ab5564f50b3562e2d4aaa8e8b084916959ecd48c93398845c669a1fc2652ab514f576ae5aa2ec32b8ab044f91609f67a2aa319e499ec8b4083fa841f5469f5582c6ab67a166716e465316a94d1124cd862a4e428673612ac07b50dac759cb56168b95828e730b26256c4e6630b51b562e0b4d1e62099a3cc64b0b2a20f6a34491128d52cf86b344e61628c4961667aea5a09547972a312a2aa95599ec4f5110cf254aaae6a24a912c66085ca8c6aaced61672585ce62e2dea342c48aac28d06cf146265253387b6aace1a21b2d08f4a956c11aa2ce5a2ac4f52ab3609cc33cc15592511eb513d4c96ad55999e56d9)
(br 153
(k 8 12 0x9ca2c45cc5ab2b08397daba733d4645660e22eae117576acc656c10811cd9e33d6f0ad4459e42caba6cdd5215ac19a8b5a8cc10bbce5470b18251b562f0916b519fe07d51b3d560930fa894fa76a31268b03d8b79ed0745a9d3eab9a8931fc4662a29f16455aa525fe8b958aa8b5b3c84a26920f6cf2ab0bbea8c554554ff6b2ab0b51cde2ecd10727aaab065612b354ad56222952ac4ab556633d0708d5087b3ece440a0e9c8a1224952164e4f67d6aacc4f4cd50972287634f52a59cd4286a4c2c9c9eefa58c526c68e82cb06728123a9cacdaa475399bc5d46224b31114acd4306af2b20e9a911141ada8f0795bfc1467da39473993d9c89ccf42fb6b9cd262e574cd1159e95daa964455627d22a575159ea848c92a8895f41e7ab395b5516d9)
(k 7 11 0x8ec1ccfa4a8483ae445871608c11727b0c18cc2ec7171425a8fab326256d3e52531548a8d24892a61a169a1c361611f174342a6862ce7a5c8b333e1b636ccb442e5a4de6a2b69125e15b519bb3c9cc2e2e1b317abc2451cfa5a83ad1d1612a8b5342d6de4c5522c29eb6445b052b2f0cd8cce66b15))))))
(br 143
(br 141
(br 93
(br 65
(k 7 10 0xc10466d76360ab411aab608369ed4a19a891562a646cee4ac145c84568b12b48b121365aa2455a6da68df0ee7b52c3437d1a1be8d12b3d9f67a1ec37b05722141bdbe1ed0b4d0f6a58688911a43b055aa908ca156254833a6419c7f93d1aa93d84cc662ac7)
(br 73
(k 8 12 0x5267f25182b92925ce4a28458d82ad169584b4a8b79569934cd638cd6d4995a2c9f99e334569631bf43a4a44ee214cd26525147c5aa633ec7494586ad04df2a6992e6c9a7e4fdbe5353f4ccdca09216fd2466a5a2a69990c94db0d05311e4e3170d1218491325429091625a87d48d2458c649994929b2548a240fa7b5aae5aa1b49b86db6a7a49e4a890c2b960a7c214a62d4fe354ee2d499438b5232d5232850a627a669a2124ca8437c9936c662a42486a92590a6850fa2ca654a2d43e91a32693959b1cdc536c7492ca940b299428484b2475aae4f6c7)
(br 57
(k 8 12 0x2ad831914d3da84609365894b21142135afaa69fcce329f19a6c86ad04df36c344f919266a99f8b199b99a7e4219e8514adf86cdc5a818642515230d5290d07d67a7daa09f8a5524fe2d2b0a12a5164f9695365763033ec67d4fd0cf74906d26ca5448ab26d1612229642890a13699ed9868cf0a9a059ed5109364fa509ec48612c14fc9424a4d94b214083ea143049fa567b4687b3ecccb5548d92d45a8b53e9ec4093346b053eb9)
(k 8 12 0x15f18e9093f86a644c95a504c78cd6c5aec607f4db7d4a26d9f49175a486d6c93f29445b0533251225094a26c4ca929bb7c54d3693c94da26c56d8c3ba7f371369389b0ea875aae552222d516a4c934c3a6a52c94a287b5aae433a6c84d8c9b9724364b274f892a7e9b1ec26ea626e7e8113649cf6a9056d2552869dc4c8f64366e242b4c649fa844cc349a61d3b49e4a9f29d0c6093f4c8b94954a26549494af99fa9843c66b615b5313256dae932b458912944c94a6514ab91163fa858e01aeb7b3b7864edaadecebe87292d994918353b7bfc9293548572494b935ced3e26a90db4536432552490a9218d468b9cfcfb2192cec4d5379e8adcd5218c82869a7b0fe4f8c73da94cfa4d8ca733))))
(br 97
(k 8 14 0x4546d4aac43683d90a1be429b47b4ad350786b644aad4254f61f5bea908b10786a6a956c90d6680d936d3692952e4379b237e0f0d1be42a25522d41b41b4e645a869ad9484a682dd626cd352a534cd44aa42d2895483d83ba0d0a37c891ed2b4d41db266c3523631225a8593688506d4988322c9ba927744a4424b59524dacd86856cf6679134914944b7c3d99e292849fc5b22d136354ab41612ca2d42163accf52a106a9050a3e0e22a09e939369aa13da545c842a0c3dae55213d368f7674a9fc50842a8433c429b56295c0813526d36daa1119a6a7a958a81123dd352b0d02551a3e9ee9a11258d2b9d12b4d2e9334954a2db2112175356c95a28b074fc838689fa9a90a24cf8c90733cb198796a4289a4a2d9b2b)
(br 77
(br 149
(k 7 9 0x242a5308529728527b154ca4c4348acf506214a929a839ced62a442a0c2569a73a0b64b6a9241863a4c33867b5a0d320939f99f6d0499b6335b08b44d2682cd0b95493d1436d524b907119e0e3da54e6524b91155087b5cb1c8aa5526b5)
(br 163
(k 8 14 0x8a8a945892a7c8b9f84360e8a9d4fe16d4950a2555307454ce1254f8535499e860ab42a5425532a91528b0b14a899549fd0658cb5b068b10733a7c50525678fe4550733d4ce6d913e434a929292a7c1bd3ea9cfce65255320d1624a9f13e73044d4d5245a0ccecd036a45625a8559b5b250d5390849cfc9fa24495430704c9fcdaa586820e95a994c4a83fc1e1a0671254b490de54c7f0d44a0d52df0dfb68a49d47f5295b5b62a27c7f13e6faa715418614b53d27b6324b9302d4a6854fcfc3f830a3c854fa949e89fc24df8cc5526c7)
(k 7 11 0x434b50589b52a86b7ca9081369062d526c708682e486b554d0c832be1f4c18f793a1aa6736c91522a830b5429098aa4d8e9f0b509586a92dfa98df0e24a88933e9273458931ed8e22a14a8a94c6c9ccce24d8eb527a9089eaa4cda4c253e4f50d334c708520ea94599a63dac1ed8f0904a93d12513495480de95b4aa4428da2247f54a961a2a47b63b7d0763)))
(br 85
(br 149
(k 7 11 0xc1534daa4b642b58266a4c6c84669a9ed8d2760a0c54a2a24c8366836506a9335fe1824f5074d16b50d53a6972516b77993a642152626456a2d821cdb2132c715a60a2ccf142d966d04458a4e1d8e46549668d93041074d6caa4cd7f8255174d046db6325cb04a4b34e733)
(k 8 14 0x1274294548c34c119e4961acd21a608b68fa95127a6a0e52c35be37d521be92d4cadccc99bfc496a654d07276382db3f99b64c131c4958222b336c9ccb9884cfe86a9c9c4493363853666956cbfd3e12254e4f0d24ec156dc466927638d9224a4a2a60b1c6f8cd9d86cd364f0d418cf454d9b3492b04cfb7c639252996118379418df5ad25adc9ea64ed41424c1b0e4d5fe9db346cc9ca9b7e8747292364cf15ac1298d922490b050627c9120c52a2acd172c112630506c74c854d2433a0c9aa7c33e92cd2325ca42c10f6589194887b30506c7998cd06791333a6aa46099a12a639534d336932184891036d35128308cc542934d36b652b35152013cdaa941a26d204f1fd06a915141a44a492a41b669b0d06c94c93488a90ae7b26ac141b1dbf63))
(k 6 9 0x16b5664f7117d5aeda4a8a937e936324f470cd93858b64cd13d44aa4c1b1a0c49c42c85824359a1254884192363528cd2455b0d6f81ecc193a7c525be43492d4e4f4725a24e9f9ed8d8e93)))))
(br 133
(br 111
(br 73
(k 7 10 0x56cfc4c73eb18b4cc67f532b6a18c9b173fa9856cb4c596d29265c7cfec7450a4d8e5a4c5259385da642ed1d43e4c8c919ad8e21d52a2d491a4d8e7ec728a2b464e9222d4e524a7a2a44265614894ecd9f85d95b3f132a3883526c6a596c3450e4a20ca194d1c4a9a9e7e91aa8a529c22f0e43525bdd3c27f532d89529c91c9a6c4a95392c9e8e14a8328ea9a874916fa18c1a9c957721)
(k 8 14 0x8b2ac638cd86a6e7f6d033a6c364ca55a2e7e9529a968992a4ab21a63a2c6c9525aa6e7f4924e4393f6acce21ec6092d1f26674b441eaa2eb8f64c5852abb99e8f3f052a54ce96d8d3658c2b4db7d13f8395b590ad608da26c4dcfe0f47459751b458d4b495d92d1164dcfc4d8448a7525528b568895ddf44fd1615a54a257759127559274b5314fd07459314b4baac33f4dd1cc7530a399d2da9a2e2a454c74434da40a467e4842b443a44b6218d9244a9b1cfd564b51714b0d1aa86814d4a9b21ea618edf210a12961a1029b17721a1e9253cfd77432c615b6f11256d8e5a0a9cc45687f52d26c72d8b93d09ed8d5154d34a8a9458d522a5470fe2a6d36352cb61a53d470ef4313241cc15589641d31408c141cb5cc68e4955512540a1abb52d4e4283))
(k 8 14 0x41ccd4dd4c484956086a8da305036b66a4c2ad61608aad4c3350286d8e0e8b24a26492a868986829259a661ad5495b210e9d898d4d4318da9977a1a1c45ced336f24a3b9314fd0226566d50b1a0ca78c833d4c2d75350ccb6f9296b11b435cb064250c206322cc9bc5d5ac12de5be4325014eb6a92819fd0e2e59b5612bb1662144ac25264344a85aaee9321167096a8b304cdad765bea72d28e17731a98b39dc864ac719a1272b18f3d145958b19174f18e5cdae433102558e9312a56ace7e1724aa644aa2e5761609092ec5d8257311ecc1b5a650963a4c5a909262b563976b36a89699c28e99298b322d1ec725a22444d45596692d564a989559d45b30d151a98a9daccda0a7618e459514c6a6364c104f1dd32c759dac14ac730526364c109147b1d6793a3c864b27))
(br 149
(br 93
(k 8 11 0x61d630336d6832e6c72128696ab49385cd354999921107270d9b59493dccd1631cb924f8714990dad339fc44938a6b6515999432936b0b96cc9c53692535732127aa688197c56c64cc2cd336c8a78a9ec6c93390d0c19b4990dae7e32749166a08b564c8bd8cf76110d2e5b266dac5c88966d0e5ad5049d3e90a14909b69a45c9929d336688b265332675b22e96a421576b93819ed75335666831439f8ff334d599a9d121533fe668b5684091a9f16d968a1a9b3346c8572c1)
(k 8 12 0x2d6cd0d921acd5bb0c51582435b241c6cc3586454132935ba0ecd2225bb65568b04a9cca6aa66ac54535078aaad8241c5b982ab0c14aaa6284956aacc83aa641c2b29583d158655a2db2032a2e0f45286838fe15a888ad465836b0ff0745aad9b331162c66722d0616e8bad933265b2264448b1c6461633613894f5ad33ada2d820b538ab61d4891cca688fb0a2d2ac116a41ab63044ed3d6099d2ad959888b6423cb711f1145b3587270d5444f64fcd5306d64565e3044cd2ad91326caa4608255824f364f6364b544422d2ac147c9c24d2a13249d1695b091916a4cd85aa0ea6ca5622071b68c11d445b644593d33a652b8797c5566c7))
(br 153
(br 93
(br 111
(k 8 12 0x24a8d14a2956d9f9f52d0ada48a1112a539844a940e73fb6a84246a25265a5144c6a6834dd82ad40c5c5694a2956b9b9531ec292ad4498c3055a834088355aa45255a294a4d8d279b85698c2b46341d4c56926b5aa76316b9b9312ef25a9c9c5d525a9ced021023d8de9914954cda93a4daa16a46a84e6b30ca1545a9b36326258e932d07321d3ba4cfd253e819a767f24e932c6294b3a884299c479f9cd42c7)
(br 151
(k 7 10 0x6cd2413b92b66a61aad9a4acc1fd024ec7308184ab68a524293095695b4554e816a92d30573170c10a9db582ab35632166b7832b06a6874ec3051659bfe4a4b54d0264a5a9db65a2a51ac15cc845c925429aa107152944ecce24a6343acc242a5928a499cfa5c9ed32c7)
(br 161
(k 7 9 0xd584acc24a85305b335049b553e2a46aacd0e125608b36ac24e73f1495442a26343cfdaa4f58208756cdc598818ca92d584c5c26ecd1555667e60b56325bca6c9c4dcd5cddde4a27e969ec4965a1cc6746b057321)
(br 181
(k 8 13 0x11aa92ccb9166ad23227e8d9e89fcf4509123fd5b4984a4e29a9f982b99085c9092145cb06da8d14d6c9f53d292adb8889284ad16d90ae71b1113220d674fc358994189929d4c66a242dae582182ff0c13375eab4587fa64892427fc24d9598508a55ca1414cda0ce7d087a485390994f611a650ce7d59a658f252121ed324fd4e4c4c1182a79083da64486627d63884a4c1bcb61ec6f21cda54c37a1c7b33a6566d5)
(k 8 13 0x464ad11940a9cb925abed2448572a4d342b68aa683fd5b09a4c446cedeaf829612c7438a6c864e2b74929b217fc9429c90cc5493e89f2cd122cd5a13f215c8b92925cb5452612ada68305736d4649f8891f6a73106a8e7771aa56dc61349888870f629ddd3b4d4224996a88726ea6ddd3b2ee9dd2612b310e9d8a50fa7b84b1c4296a5c85c9958266caaaa6cda1d3b3fd320ca4fb054a1cc426bea9bfc306a73b0995994a7d29887096cdea2a6ddc226a257e9aff29b3b3dc864b93)))))
(br 89
(k 8 12 0x444ad0d567a2ab50f64967655890c9c4ac551646446836dac9eaab3b4aac42ad1a4857b22caaa3b3b4aa24e6c1060d552a928ab4584096a50b541b6daa68ab9e845d4c9eb049eb56c62d66acf47daaa54e6d911a60816273458f6953552fb192708b8acbc2469a24c911d51ac10e6d5aa850b64b5a4e3ac71259baaa1127715148982935685aab42e39b49d2613fb8cdd869123a568aaa933748dacd629f6d55446549baa5f6356c13e4e12a6749c4a9cdaa58c4b5521cd82899bdacf6039a5582255521ed23552b48b96d494959fc767611ac10a944833a55b3630c12a67f1d2b44489346855067a6b64b14a86b149a295127a4e9356a4556df)
(k 7 10 0x4c95a2b537adb7c1ece61edb22763dd4415b5b2d8f73f2a21623d85743a467eab6fa54668a1334b5399114bccd55a2cad95613756c24f62acb723a1123ed2495489ece6254ad1cc83aad160f73707b0f7494888941aadbea9)))
(br 157
(br 93
(br 111
(k 7 11 0x12140856a05161b4ad29d535309b5892107b3eb1d32568568ad44d2440a9d52630a53e8a724ab14589b27ea115358e92a58b836ac4525093ea945267ea1639cc8e921424fa469095684cd84ad151508b4a8aad9fa436d28a908ad142c735456d161349268a8a628cc543e91b211638ba423322a4f648a3693099b8d91b33f27e23693090b5235364248952c864ab3)
(k 8 12 0x141166d5534aca1aa98224a121acca64ced959c949f883b186ab64c159dac1b32586d0c8c931163a9a7f196a9532a6b1c5e5f15166bda2e4650d2e71a43537052b36f2b5a0cb9b180cd44d4cb34ca2c0a529a66a73f9284d9254f829d4c7b1024964eb34c99c51e4a132b3b5cfdaa5acb6883668cd235124bd4d29b4326c6445d1ab9059a3532534cd07359a351220d732560c8451d5953642243371ab490ad4858231daa4865e83b181829f8c9595364b2126e3570f17a183e91b25112c108ea247d4f8929ed3246b5458440c967ea4ab56709))
(k 7 10 0x434b954adc9296e54e0e8b10d2cc3fcfc5a99a8b5b821a8b44b349fb664b2712a4dd5224e8b424a284ad642bcd5573f26ab089ad852a4d632a4d8d221174489159c244d556a2a2d5a1b2b345c55cfe3adf))
(k 6 8 0x889532ced6d927e1cd661453296eb6167091224749186cfd361631233f6c9b44a85b54a244fc41d8c7348acd56df))))))
(br 131
(br 141
(br 108
(br 81
(k 8 13 0x99d8cb1cec44837a34755085d4a94d13f3d16b1d0ba3a8de56cf63fc87393ee8c5a92a19c8b3ea6c30c9b50e9230e7a2333b4fcfc4747db68ceb34b908bd19367d0fa51e9a95a483fd16cd8c84fb344089f399f64b210cd4893d0fb9f5fca4d8d3b4f82064acd11b3d9c9731875b07349a7c37aa458e723790a818ec5c336762049f9b845c75862a36319a8595910bacd26c73b037b36931d8b885ceca8c7426d3b4286966d1e4b0d)
(br 97
(k 7 14 0xaf162545428515152542cd16256d424964216b3d2b7250cda484299a46a929e9646692eb6a19591d4ae1a8b1625782bc3522434379265095e1433313d50a4ce78129a24d599ec5656950fa2566f2de3a476da0ba1245d66a249511d3d936a11061066fb7939ad9624d9f69227e5b932524bb1d0673788b2e96f2b159468b7564fb399e8b7a0c0de5326e92516a31d4ae1aa9)
(k 8 12 0x58c59eb29ccec51d394eea627349436c683242928a94e693331334953924b1d8b892a2c2be8e9516a4291627a7e424dd2586a4c4f963475479d8b59ea720ce9f24c6fd0e7e4fc39a7c15349a0a6f63232a496d92d4c4a84fa8eb55ca3343909412d4a9081a98fe16a4f68292d4e8e25451d3e4f52ab54970673282506861533d494fa83055d6a734f8214b2b54954313d494e67d4aa4e5651c83257530a38fea94189315283bca64214cda398127f9349aa7252c68e81c8ea4c8139d52695284a9a3b7e1a9b)))
(br 102
(k 8 11 0x1192c28c84ed3951c962e4ccb6a2c22c9f99c96424fd3b1459bd0c9b95d2b3259da0c9d90628b595466e2b33b92a8e1b0b01f64a9f3988b9254f9cd362b44de1a2b49a99e92a9618ad22f374944961a2b4b1a4b398ba0445e1a1bc730fa44b0c8ba6e92a90ad409353e9254485910d9b859a4a4a2a66a7d39a7d464ac244a19ac650d186a3858d4661a8672112b2a86562564f84d48a86674908948a66a3a561228f1f4c0ab2a19cc9516cf)
(k 8 14 0x255390a1548adaa495a2ea19ccf411956a14b54a8a3c845a8186ada4a33354888ca934790a544a84dd1cfa4e67aa958850c644e67b178a85254b210ad49a1a294b590a042d4914d9064f4852d457a3b2149a5448a7286824526b190a2c0a6959e8b122c48a72a1a6e9226689434528df3d41aa616df232928ad276b1d9e662c68f2c692c85061165f24a54d439ec5c5b4b6a363216799db64b21499251125684e666ad2c91e8b172a90ad21666a182b4b333458a1b3ce69f558b922f3d22ead24a49456cd485cfd3e6b0ad9a92515e42e773d8ba3c8b8179cd3e2e53f2ba1633aae673178598b22f6367d0d46c1)))
(br 111
(br 133
(k 8 13 0x14329255cfc66854a6d4324c4aa8e3b0d041d4e62515530a4d152651ab4a19aa28e1b1d9f96323c1428db08c3c94bfa4b7da9a067213956a4c831b215a850afbb943b1a8d0345356671705dd03259c91d11d55716a30519278b1396696d8692a9baad4e7e0a98689326c5299aa32a44d9261d546959fd5440956434954996f15eafcfd471d2322fb6fa4ce6864e5552aad502567e872beaa1255255340dde72ab9981c502a310227ea5868912a454d4454e6292b0449cfd56327534597c20c93112a340898dcc98d4d162675550c8ecc52a17b41dcc4993141d4c4a9074386abc546860a9254a62a4c6670cd98a2c25726bf98b5fe633fa9a6e8f21)
(k 6 9 0x2b526af0e6244d95ed5e7b1675dce615551d2b15a29476acec4567624448ac4e6ab2421371d137216c9351259cb64255598ba6b159d8952322562a26b3b1535b8bd14548d63dcdc15a9558aae66c3))
(br 138
(k 8 14 0x26aaf0954668a55cfcae99a1473892ab559855d6d862644a858502d95a86f12a93b1acc29d424ab0d5f2b15509520ea7318b898c853722e2544aa2c4aa4c8395d8d5e0a94dd4c285b25aa4cb195622f31262954985aa041d532d559abc262586ba81356c62d56d1569559830f7d53adb31a9a2c559192aa4e6631740a8e7f0b0b21fc2ca2caf9895916d4689f11a8b38cc5822bc5495eab156163b6d4c5f56da9cc55515358e62aac5caacfd02a31429891928453860cc519b6d4d0223414e59988a3c8632cd559210225836d98cadaa8b858ab14e9b8559f67a4acab98aa44ac4c88b42d55b2956193912b312321c495b549d91695a567ad923222c4a8a9226db310e24ac651a224469c421695a055e4597b4eca9cace6959eb056733)
(br 108
(k 8 12 0x172a911923ab98bc2c2cd17858459730b95abc4d8892550d57895434b3958a4d1ca08b98b886973874fd0c92a82a18a4a1b4713224c838bd0c3a99a45caec6af85c8424d4745810ab93d9364aa8d3b10d45cad8622f370a38bae440a824dcb98bc64356923563215e93286a35c859a2e1b2185cfc13eb924a29363293398b8556db5390a05462922363252450c64bbc96a681092d1d55908acc954995b551615f2b2421727b8b85bd8caf95aa44e62e1d48319e4225656317171432b1968a8b6185153795cf41ceee4ae6f25054cf4ca2bd020c1444a3976a68b155a9cec2b3259ea8a5dcb1a9cace69515e03a8de3d4aabeba27a4ae4aa10aed55479d86f0de8306db6aba7545837925bbd76569539b556733)
(k 7 12 0x27f47153928448d7254681cd2b4adb41cd628d59ccc9992a4ce4a28699d749f8ab99a16da4c49593118d59c968e58e86af0b998885b6cfc92972ae9532325ca16db334682be8658e8e146b99fcc63b0b0cf958a70899b88ca2ca755b0e661c50d14649506a1841cc50db1abcaa963579562da29eab534588bcc50d51cfc216da04f245477792855632a76a8a71167114745c644595f2555cce16cd)))))
(br 134
(br 141
(br 103
(k 8 12 0x16328d5a890b96a8929854b210be4866e5d46d485120a7210a6399dd72852821ee2e2d2a08546c67b8bd0ca61bc459175ca14e62c7172c67d06f1f68258e2f3751aa41ab4997a561426a9372e50abb1524aa8e2e27c9b036aed36b12844f893937595c849d56acd0c3aa8d42850e609fac9cd27a3a569592842a8442aa4938955493f24d1102ce069a22e8b7942cad86d91028c8a3524b20614fa8d1249436b0c24cda24ad942aec5d92695a2c45a3a125a4a0576a3509252ec3688c9126d5da4c36b0c44a7e9288bd8c44b0e92a35692b50cad1366183ed1d1d518b1986a356d2426ce66189f23b3f51cdd52cd)
(br 159
(br 108
(k 8 13 0x17f306525516f8df4d9870a96fa6cb9c9c6f951928be3d94d774310a354855da924a9270be9108510a811b4bebb4c82f95f7f151525331d142bb6f91d26ebb8b8b6d946063b49049d0b735da56b7a8f6109b54c214bf7350d7626466a863b5192a4c474bb8b97f5cca8d0e4a24b73242a1c749291785dfcf6a3172b28df3356fa483fdac9324acd2da2fea1a64a192a16a25844ad644a8cd2d68549d949b81527f3da5485a6e0e56c3)
(k 8 13 0x4dd224dcb94294924e909537f51943242052c86fe5f52522936f8244909b436abcc7499477f11d49941475473766c2c9ba32169546da4d1265f4c8935c84c8bf472da214a52b66e2ad123522ccdd252864997d324ed25a4d45222e4286499b6920a3a49b42fe5949a865f4c87d264855cb54429462b2a4d0ca4d1c5ce8b516fa9642277495cc5ae4e4dcdc26e26cbe53a1b7d52292a329292c8428ca093321b69599bc2c45e924498f48492d0c368f6484bf7f10222cc9934da3d89350cbeab0439b6fea0ad7454cd459abb))
(br 166
(k 8 12 0x1224849ba45270b121a1b7c8c96d0615458f374c9724dc9b963470852b633651376f93749512584594cd45222cf512c69592537e8747908a8a141f66ea302997e860891ecde8d1129eaa2a541b7d52bb1362a851a7c30c836faa51a106df136991be4c9552a4741333741890aa325a1d1c4dc8ede53251d1d92d5c24e6e61a4a91093e656961925a3861da6f32b42863a644c9f42d683b196b5d96b8e96b152c395a344998625699268b7b0c9da56994192b5c93b49d1d4ae4a8525e938df5aec61fc9395a54f60959aa7620ca3926959581f576934cdac978b1cbece12b3549e862eb4728eab302236eabb9bb7ca192658850e652124f514284993b49e87474ac949b89da8691b186f24c858e850e052195b0cdad9)
(k 8 13 0x21506a906d9694910a835483686db3cb5aabb2923790a049d1e5b6d256a1a7a8305dd8e5a97d25323548510a54b0d72524a3a573d4d52ad9147169a3a8c1072db182a6869b0b1d9d43b4a0c3686d13275246d293a3b7c44841aad3226632cd8581bf37888594ca4b5906d4c9732d2a292859026d758e611b5332113720dbe2f3210ab2cd4532a92a22b4a344a3250d411413698f4702ca04c755d4532cd04d4c9721324d132b95194309a2a5136d12236824a2552830993688948953496fda576a5))))
(br 133
(br 111
(br 159
(k 8 14 0xa4cb4538bb24448a34be214bb245364b6c693153175a9c86aab18a909529ed6a32d6526c6938ed3c5d84c952bb318ac9b32d15e489772114e14a56a149125a29642bb2f84897e4e364a49b49557e4c0daa52b65b63499214b458d275d8d93363a489345481ec8954c769e57a9c2a63a03da2523513664e544911aa7590a55477f28a519761474906d4c952b0a92bb968afa4cafa8c2052614a8951a4418cbe368a754842d64538beab16ba4d154abb9085399b310bb28c81095b5a4d3229d4954c863b43)
(k 8 12 0xa8e4d4b41151c59460be41a6492a96e62bc216ff51a9cc46c8cd44857a54cd292a397653aa6620892638da9abc106a912251a568e5bd775152d0c2a452526418634da9328efead9885d9477f52856aa6b183693254d4eff31126928a30da54d4efea5a385dd534706da399a2926d56853aecad0be2156f4194f4754cc451ac6083548dabbb3841aa68ea5a1cb4d1afe9e854506a9107451694995341d1d4a49422e8fa3193a3dfe9a54c4192192dcc2eee622e83b1dfe6327))
(k 8 15 0x1371332d1491675d4a8499ecb34cc842cee6122b396849ca35296699146b990c940a0e256941d8d3f5182c76b9fa644284493d32266de8329e421634194e9fa6448959584b2ab2b097c2b6d7314c848ad2bb14ea1a6ea344cb454449947599bc9daa14689147bc9125be62991514c53222cbdaed132d1612f3595443083fab6a3314c85288b569328324c98a8d132792b3433440a667e1639fa665a2ec6668f4d14db1cac525324752ba7cfc9fa56176b3024d432f94c7f5dabb3f4c8a4a7ebb8bcb42573f49937518952eca35984cacec24fc49cad3728e256569bd745789551d3e9b276a94731c9da86214b3a3aec6385bd872df934c99ed55dcb412b4aabd51a682eeb228e67b09370cb47a8a6457a845189ba8cce4ac51d1d5e9559c9e4ad9))
(k 8 13 0x28d9a24457a0c9f9664999e474589b4b335dac3696667aadb32705ecf63682469b7f9f967276c8d9058532b36cc5c928b36ac849293f6691722ed516641a6e9915e2c299598b9d867f256cc9d773b1aa4c92159925132d51aa2cd33215d8449532719e4b44584465a834c89fa664b275dd1d9a2ec13d8baedab2d041926955799e9f8a194324d5eb1d34a19273f4c8a945c4fcbe44a642e53e8b8934dd32d50a1286992be9a50e7f255d81fc35e0ccf4d04ac867f2504499d3257c458609357a64578cf110494da933e8af5089ba4aaf30e9b8a3d864abb4c92ad559c9db32b)))
(br 141
(br 99
(br 73
(k 8 13 0xb2d904db64facd3162bd8b58ece127adb1662ecf939bac46f99a4aa84364b13e95f42c57d1c6ce0c57ccece2b72750cfc49f06b1933137679f899179364facd2e6b67b0849f6b64dd258589ccdccd9989bce44e4b3330da085ae9f4c2bbbc80a6bb3ea1562038d8cda9f0b2bb9ea949ba8e4855d4aefa2551624e9f4ac4294a5928f8b3586d2351e4ccdf16399964b1c2ecec10bb2867e26541a985da737907d9f935a389fa6a7d5de2c3893e49cdf265760da9b3fe72a1ad8bb317472b6af94d0de1bcfabbc5cfcc58bb06fc5d1f275d9b849f074d54c1892c9349ba14954c84dc92a5284fb5d15f43cce5612b13d2cce55d4c88d4de126fa6c5d95da3813695a6d7656426720a3eac57a369b0926aa6a8f5d9be4d5327254e562ef1657ccecf15)
(k 8 12 0x59c085368fb47589256caac9f9474e54a2824cdfe2a1b5b29b13e4543ed6d410a13697952c950a19a2725f36a843389f2f9f532bb13e58c6b4ac8aaf2b1d6c9593b4f8332c65348d9d56085b3866a44b6a662a2149e9ed4a5910a52a846690a1ecfab194d773307d6c8c1099a3495306ced9182266929b6ce454fab15583da2a4d92258866d9c336cf154c9643d842ac4c2aba998a9f5768319a22a4fd9b3b4f95f2bd3b9c97f2bcbfced8ba383e99b5b0594692a4e49150c544a91ac16c82f28d2659a26737099ac75d9b8cdadde54a5922a5c83daf35b1224cc559a425250c33d2b62ba499bc544de762b66192de54a7d04b1beb6264234d637d6c408df378aa8576a3))
(br 79
(br 93
(br 62
(k 7 13 0x4d354c5a567b16222b2b4284ccfc6cd6c92d9ca753109c58d995ac655c6d31695b65216a8298e654cbeb12950a932ae48884cfdb242c57525a6d1e434315726f3f3dac62f2be93f26b15b6947c595f43ac72b16743887afd6c662cead8aecff165f27f3b298b922a9fa1416d27e2fd9d7e564fe867b39ccc53642528a4cfc4ee4b4318b9fcdc9ad6d9a36572a3)
(k 8 11 0xa4aa6b19729306d2c69344ccc5291a09a4d59a7b0c23047b214de930cd26eb24fe4e26509b190d134319a1b490b36b21b64e15bc5b366627692a3462d7930932cd5188d5c9ac4254a204b11469912639932850c153612a52685e5822dac199a942db4144899db5621356d4cb54da22a994681464da1af299026d0e4209a8951c249a9595166ece84d6b77928c529cc9a59c4d6f2b39eedb3366964133489343664a6d668891b53210c8a9cca68378f75b66cd442525a186697c7399cfd0aa1))
(k 8 13 0x36d0c99cfc4cc2776d42c86ce8b092adab1368589b50a468459b44acb1d0cb73356aac45a1285a6649e8650d8b139576870b33e4204a9cd9e6d2b66aa30488ea44b0444d34a1a66499473f858489271ccc2ab0e69b0e69315a4d4fa4487d3994393a8d9e4cd674ac508a344cd62acd06d33442842d4cb7a4f433699b252c60e693d348d3368709014d0b6d3691a2859b33558cd09fd0ca66724a9c99a143c3a4cf651d2b8a99e734d8509b4cd2673f135b1a4a2153d1f48d336676710a58c54d0b6d368fa4694720c934cd9b2b4589510a24b4d4a93490a668d0593d899a873f5c9f42c9224853544b3546d9))
(br 74
(k 7 11 0xad13328e24e126d589672862adf2861cd9e8ab0430e9a4f4ad86fd9d074db1892aaca9946a18c141cf45896316f849bf43559274da3b6442d822df4d6c8df30522146c11b37d08b2f2a1a8d835d2c6424df06fabd565193c37d6291a1d368f21022a399b5163e91561db41ece64948b55893d0525499271431561d35b32b)
(k 8 14 0x29452841aaca31122aca335aed828d1b27d1762db3f1be20db211a5910a7d5dd35622249dc2c2cb64618bb99cfd9a164832761c483b1c2c2699a0daab5b4b2bb6082155b33039de4da42842ccd5a5923c1438d9f87d091618b696666a1679330ab4893256d42c38ab348a8592c4a14283eac4a10b25894285a6821515b6a851a083266bc90cb248aac0b333559330e23dd6c3db3c33cf73561926a166b641b5821b5aa669350de3066b33568cd1820cc8799ab4d61214ca14264589336d6a9b48d0469337955b342f35b6082fb0666ad2c824d0ab12b4fa1b292a1417d9a4c95a9310a22ac73350aee568b))))
(br 133
(br 111
(k 7 10 0x18b0d5b385da07173f0d59f84ab569ea3059d1ac1408956accc6a93f5582ecab46b0503432724e41838d56cfd020bb4e5426089156a068a28c5555b51cfd33056a05762549f9b49fa128951d0dab1728e2ac9b9f89b2736310e12b31b1cfd264248bd6c9ca628ad1c4ec9a4a8489c59a4546d50891adcfd46122ab2ee66c7)
(br 144
(k 8 13 0x29ad93346c8a50a33edfd8e31c63a659b391b2668a9a66a50fab363c94638c742828ec68f4a84d2fe92953b6a1428ec6953694728ea7ab2aeccc5d8b1d9cb39f8b1d9d4f4968e31cbb95d34bf973390b3a6aba9c95d4e5462e577434682ca2d9ac11399fa2a256b163849ac57615ec1164b914327a551a22c59d16c1182a310659841dbd2aaf31c2124d4291a424fabba6828ca731cc229cb229cc72bce28d0bbac93350cde49a659ad5)
(k 8 12 0x42c744ad742ab1d5767e5dc60973638ba8c1731d5b5024a8b3172a1cfeaa51cbba4b544755d6095d59c942e463b3546146590fab12e49f98e1747d5981f56695d242cd6d16a16a8aea14409728d60ce49f93f9b8955b4cd5765628ec7063936ba4acae9a14659cfc60caca082bd475399b1e7258d3f4cc4e53f5195e0a39bccd76b32562a73999b1dab1512612a46dbd5e4dc3e95ad55d8c150ca18a1a0556a315a205462b440a5582364af28ca487d2b66ebb6aace7e4dc9989fcdd465145767f375dd0c286c140a8a4fc20583339bce44e6c6474a18aae3547399f955525391499bdac4e4cd518815dd0e66d58b851d348d23a28cb3a6a54474183a6cfcfabb9b87d99b54091a3e4e6e0bb3dd9e67251172faaacfd47518b196651d1c58c7b4987b599473fad8af0afbda8c23726b3183339bce58f09)))
(br 149
(k 8 14 0x1571394286d2358259ac427f3942aec1828b5581438d5e516ab67845a0c31ebb25117ab84e49a41d8cf75b15745845dc5aa63ccd76cd15633422c2bb9b64e4ab193b040ae9b64b2760acc3353f4c8cd6a82fa2e6ba99a18bdd0e4b2760aee8e55c2acc5a36bac10c155b36672115606da6acccd2edaa09996445d8556cd28e2aeaf5d11609b5d559674d60c542728bb18c1183395d8b30b36a846d74b360cce2e2bca110a2c4468fab96a91d14d2ca148d60a7c1438ea15822544486d4292b4d23446b34c2ab12ac3112589420dac106d6a8369bd834d4aace4ed9)
(br 153
(k 8 12 0x4bc25546aeb6430460ac4d9ae89788baed6d76c711a66855a546c9f42c475225828d599252e4ae93166cdd7721146669376f8a2b7d2a458c7116127ada2d62c10ad126b1488ada4d82df0b5ab6c1b189f27b3910250c75aad95982054ec1102a48af305bf4512160ae41bf8b31957be8a4aced614ec12930940b54568732bd4e234cd2b692182810e61ccaf40a9c66d25aa6343050ad95cd0c608a36a92f848936f8c11aa60b64205ab09438d510940cbca2982df9d8ad18250daa639727b28a63a442e5835793d6c518ad408b19ec4c6c6a39ca221aa60b6414956a05ab09b58aecfc278b8ede7f6315f1ed823475f9f8ad59abe864fcc127e2b5836315a42966af6fcdd7717)
(k 8 13 0xd92bcdf0952cdb32724212a9ab662e1462fe991336763a6b150b36a8b33d85ee9aa358c3e91a56ace920b3bdac6a39ac2484982099306f315a9883107670a659d067db1892a347d59c846c98e146c70d54949ca4a6fb1d460dad515a5864a8159d6e7e5e56322b3714da3d0e4327182306f2304a2c267a1b2b30df564a5638df08550b6459b0503270c12c237e8aad408df6381ee3a112adbea05ab09adc5d773b)))))))))
(br 92
(br 137
(br 108
(br 135
(k 8 13 0x972564db3d0b2552414755ab6859292f496927726aa488edd452b4cc19c84e53a2751252adc2ad9ed50b8ce453cd53a8eb04ef030c181867b546acaeba34e4a1a7250cf8d80d65d31a65bc969b0b0d829d9a8855244b99ea4c961a9510d8da5a2dcd51aa41c41f1a854ede68213ab70cf2acef1b41c2df0734eba46cb796e269246c11e8d1f5a75d11eadcb42e2653d96e478c2ae27b124fa9d0cf1aad34693b5519e33d0769a3625ccf1269a9fe8d9ed3b799caa413a46a6d1e1369d5b89326c4dc959e1ac53cde16cfa56e4a8f2ba56d1e24a8f8da4c9b52813520d852b478aace49ca5a20e6b6135a7582c7)
(br 156
(br 89
(k 8 12 0x102509cc1bcea01e9d5a66f13d2aa9d02a327a1963a61419d433d2eaa434cb188169cf45bca96998e2927551cb4dea505924a6740833a4c0ef353da1c69a3cea58428cea6ad265a525258e87112b12e590cf3da56672e87a819ead428cf62064ced67b4ae7a52507ae88198e67ba94b0a3339ec19d4219ebb2bb193d085c5d5d37d3c5490b17d85d3d2f51a1c970a7c0c8cd26fa2b6a5d2492cae7a4ed2b1eeba8f69856cee958a5d24839ea3cad91d524ee4bc839ea8e5a7d05b96a754990614935adcfa3d9351ed070c73eadc13e921ad0b4197d3da8c2d69da16831ed476f378339ec2dd8e5882de7b490513a8ce0a2b79ed745bdc4de7d9787b1a7076786917475103a49345485110631a49f416e31c289a5d51d348ea52cada16772b685c6441cacfb7116a526fa5bcf51e9d)
(br 99
(k 7 11 0x1868f11a3e8a7de63a850fa479069d12b186d30fa26aa4c6c418cf2b61a751e2744dc6c5488f4e936d342b3c0834bc7f35871144259a51ec34eb044b93d1747d4381f4ce214b2872dcd603e94ceb7524a1d4574a6593ed251e0969d4a6c109a9d6ea15b96c96928f4985e4a6590379d526429026b0859a66f186928f028a04add74ea5766653c85d5ca78671d51ed32363b8d6ffa49f54618536a5)
(br 84
(k 7 12 0x12d2743547d518ff699678dd244f6372b11e16f3d7fc0c5265a28cce1a68f4688f2dd3a971364f47d5196740d2b478c2a7ab55586f1467d5ba949592f614999463fda75d0810fa6f69a371da482751b61a8495ade7b0720e6a8a51742ca349d478294b28f3e8d31423aa344790a1d48dc2c7426c8e5086f47a7441c47c6da67dbc88d11e9daa85aa3c2c87b2ad1b33a867acf)
(k 8 12 0x60a66c312f3da8c1ed461ed0b4bb4c2f67b4ad4b67823d6ac151842de46b2fa306764b0bc9654a41cfa9721611dbca9f0b3aa76a369a0429dfe23a852349d4b84e91aff11a26ac34ea3d8224c9ed4c61a2e51eba9e895a3d3b61296215577d126292b547c6d9e53cff07d4750a4693a970c25387d2756ea50ea5565e2349d7f83aa349d47b0427622106214b3671d58224cab6aa36cf3b8a71a6970d328cfa5a67aa51462d5564f51d53b044697d3e8a19eb3d0303))))
(br 142
(k 7 9 0x639472f2dc28d6654b546786aacc97b1cb4aea811664ad8f5d8cccc2beb4de5521695a824d9eb5c4867ad5aaa9a4c6c9d8cf999699eaba2d32f6241467dae869acc49b3d6ad5a486aaccc105baa41f5aab347d7c182ab0ceb36ad3c8d91ba3b3e8303)
(br 149
(k 8 14 0x3fc839ff8112509e33e2c5396707222c7679ff5d0a59e81069d9aa83614f582504678b099d673d6a95d057567795553a11730d3b7986cd6222848f0d35299f7908f3c94733acc6987908fa399d667d2beacac33d0ae8ce95598d3acc364b2711252852561aeb3c526ba868672de7b699782a56e55a24574f223d6ab304792741aea7acf6a8bcaaa869615e555aecd413b5b5bcf62214ba094b9aa7488ac2aa9478c961a0d7429ccf16a61d7c8347cf58303009547b0ef33511e20d8e085679828f2852b414e867c961a296cf20d0718283833a852567e0430d3a274fb699ec6cb388d93d6aa22a919e42c935254ac747867b54b88f64f59f11869112dcd51bc34daacf0e64455213e966382d5ab6144456d3db0a832593a3d672d)
(k 8 13 0x4f4b30cf2ceb30d037d242934f92d75661353b9675d55ccc3ea67030a167b1a0b7b4d25079ea1b1b21624c4ea6a1dcc7aea8c33b494e93baeace6609b54d253526b8d436362bab0ad428cb39d9368dd24478fac689baed0606186576832f03396f51d5b699f6ba287031834116161cd53a1a72586c9ca0a325249dbe88189d59c66bb33aa9d450c4ecd6ba1a72524b0b21a60aae4e0a325d75276937d0b39286799cc155d766663431e4b3d436362148890d9288d608c1135c6935aec453b2715d34cfa468c14ecceaa09d8bcd49ec6c88911a79358b88da745bcf68327149a78a9a089734ca342e2f2d2228d93531dfe31cb33784bc5c83accc767ccec683)))))
(br 96
(br 129
(br 103
(k 8 14 0x2872d2aa9688f5553a5855556cd45ac56ad6862d487a9e97310c74784a9ac3a82da055a8f5a83aa1e6b29e5b5396743d1716b50e1ea707516d1e2768607547a76f226b7547662b54985656b4d6826114387a9d062bf2b16a2dab498a831d09731ece11f3518e933ace5875b31a4e94346e3a2b497a3b0f539394d44ede5312631d5ad1c274aba192b4e4a1a76f215b2f141464f643d57430750b39671aad10e9dcc86366aad26a9dbece6aa17d3dce42cf8d56a5b6b15b4398ccc8b92b5a8c329c9cad60a67b29e87332725a66a408a1da52ab5be828657ed6939994c4bcb6a71522766a5391e31d26c309c941aea4cb22be934089d15b699aad4eb3d)
(k 8 12 0x3fd2f02dcc6ea1354c71a5b41ab487841a7cb69d02776fabda6622bac2df67213b851568113b5db0c7431cd6272b559830d8e6b0c74c96ab39786b14312a9a9ed6ab34f8a310620eba9cb1c1d43aa0d8e9912a19cb0a727563b0c4ed3e1046867255184ea1852a9aad51e09d2b51e26a9d4f89f2d2ad13ea59d935286166ae9f2baabad32f3a96caea6a1033b56a8c2ae97caf165a63ab553cf4a0a72bc856d0e622822b6735515b317f9571ac4aadc5aacd3e4b42ae5b4fcf44e6f22ae9f9ead47fa1e850d6214f65192e1352a6ab0f0f612731ab856c6e93a1a7cb6ad53843c9f3da9c4fa9643c9f3d91c5045558f39879fe4f9ac4e5557f8a592cb89ec9ec45394facd3b33))
(br 135
(k 8 12 0xa7bca148f98d5e666954b42ad3e1ad6a6189f5388da4c40912ab13ea7a39675642a47727230a7f1b55998d30b627b0cc6a62a92363166155a7e3ead1a6538474ccaac7d86504999555863ec34a8aacccb528d3e9d139bc94b25b399286052a46d0754a4e8256425459a6de412a6133369a6840a6a9329aa99cd540a956ce71a96849dc4950a7c6aa69b3199cac4b5355069e25b1b3b89a9acbcc6c9693129f79a6cae662a4a530c3ba5652d2b3392b16a778d91b4aca6936780c332cd4a0a6a9cd54d73326aaa81a46b20d8735b0c7d3ac7)
(br 141
(k 8 11 0x27430d3a0fec356cf428c5ba4e8e28c834e849b3c4ead20c28f16927c7f1ac356a5419f250c296ccc9ead55a28d33282b54ea7c30d1e0b2b39fc9f9987f5343f96b3d1ac5a8b52d93d5e4a93fa3d9f2b26eabace2bb797f89aaba8c9ac5a849a0c1d526b512699041cd4eac347cf53a14a6b25c8e831d6d473aa3c15d9e95d2bb3dbcad4ea4f43591f4792a4c13b2b4751ec36789f29a96861cd5614e8b4a549d9ea0e3ec7)
(k 8 14 0x13ac722e2758f6f059903618b854a83671fca0abeaba3e570b14b8ba6b1f0754e91f4e62e1535f95cf4969392735525eb5a0d3a1accfae819e4ad76f2254850759cd76aa12b559e9740fe5192f8d4aab412f439ad8e4a9662d72f1fccf41853aa55a9d9a93b2763dc7cbcaaa4bd1f9d8f64c6167f21610613a56dacee973db3e2e55c9515621c8318e559dca7b593183b3e57332662559e4cc3aa54b34e8cf19f0b8b885a3c55833ad51ecf95804f499d48347a744980acea5347906cf13d8f847a949716a256b5b5a4cc36793516a0ea8361cf44bcea4fccd3a6b27a13d47ce4ea1174793d29a4d3e17f4fa4cb30ea59839dfd268f95c2d8f27))))
(br 105
(br 150
(br 84
(k 7 11 0x1aa56a2421f4d5b82dcf64b9f55a9d15a4ae1f310adc3e8298887a244796e56a76931f098a92896ac2c9593356a1e3551103aa6c5bb4ab415a6ad6e830f86843936d51aa14c4bcb6a723d5a8911e29c9b23d5a9da4b3c225aa2dd110599d59ed59589d2dc67a861468322e97d2566759c87b25c4c56956676125335b8ea8909b3ab3d5b3d)
(k 8 11 0x3b82732b52a3d8e2727559c2c4094a4e44f51f2b59a9c12b53b5440ab51a59495cf4959d43ab1c9c84f4b67d2055a2b5492933d3ac0d1ecf2d24959e988cf0cf9ccc5025a5652875b0b588cc60642cb121658a5c4792e26ac34db3d8e2b6b4a1f4113192c2c0fe2b35b879dcc7a0b3e1a8529e1862b56a8f6784488f67c0c878a0c3c5063769448ad4b91167c34ee5246191b4ca0c4e4ea87a9486888a727547b3d8e1334f6224f65e7b0afcf6232b0b7a4c74a49170993ad748ba5f499ece5669d))
(br 156
(br 78
(k 7 11 0x41e669733c7f83b9fd2e5282b56a8f11e7767c0c2dcd64788f4184ce6a6b0ea8f52827b1b3192b41a3d9ec70cf2dc999ec8e19e4bab4b70999bd064b843cef335b9ecfa31c67ab50f47aa4a384b2690b33c7fa9e53e9233e33333e87fa5f332667b07d63a3c1f4eaa30a79f666b7b884cd074912f51c145ff65aea92549d44ce937d0c73a92f95ade7ab3)
(k 8 12 0x1370729e2ac59dae5e2961f0325ebecf498898a050a5acd641cfe97843ad56616c4eedf4f2772f20f0f54ccc31c5bd754a08759a94fa2cd1a12e7706b9992ec742ac42df4f5995223d4f95858a5c8e88556a8c5a52e59d3c5f60e7f8bc2c8388198e8f41d1a23c9b6a833acca70a78198e355668d2565258e5251d4f42933d529d43e8ea16d02ad81a3d6a2668114eadaca31aad98aaa1f4a3c76f30303eccca64792e4db1d0a0fa46902ad16a23d55ae8b58e8fa23d5a610599bd1a11a3ed751d4391d21ead4d9d45991e1bc6aa1c9b3acf552cf))
(br 90
(k 8 11 0x2b66687d241d4fa24eb34ea1e33d5b352624d50f474a4a62ad67c0c2373567881cf4ea27483df423e3699d3411f273387d23c83a5eb33acf6564ac2559e28ecfa4c6d038e823e6a1528f95b3c23d9f2714620446aa54f3307729c22831aac7bb18b68f67c0d5b69166030a3d8e5849926711599d67a23c8ea573343d4e20e950c78da3cb311b479d499a4b1d1565988d6a92512a3586b5594f79428afa8f251d46a92f355113ac0c12b25afc9d1f2b12a6383ba555653c3d9f5d)
(k 8 13 0xcf95c449e92b67cbc2cc4c859ab72fb0cf4cf3ac9c4bc47b3e560fa7f0cf3ea54478a533cfac7a3c6c1dc8da159f0f20e12e67a0f35534aaa32854a87d12e6b639110eaa312b4ed063fcb493c6f3aa648e87d3aadd6733047cbcd56786ab3c8313a67ab416f8b9e9d64e10d5255b4111e2b63e47d869d15a12b86a7a4910d4d9d682cf8d9312929a8a4a269a4d6371f09510a7d558ad4d9863542d936ad53b3e1e45d310ea106ad4ed249a8ad98e3410a8916e9d9a8610adbaa248784b5b91f1863d96e7d56a76934d4745692b2a8c7ab53510767caf1a1074d23a95adc4b94e5bab53b3d998a707b598751377b31e3641c53b561ecf0894283a913554f5aa06f4192e599ec2ccde2ccf61eceeb74e90718e2227b5982db554e751aa5260f0f67ccebaa9))))
(br 99
(br 150
(k 7 11 0xb50938f89f85a7a10d41a156221f1b2365b9ac25b0c9b0fa23d8616c8fa7b1b4ca0d3a9713358a1642d364951f4cc998adc3e3e9d23692ac45a49288a4a265114965623d319ccf526a51393a83a8ce9923cb7499624442657d2924cade7b394eacc2743b906976192b4951b4991b0eb254d897a378324a27a9d24c214ea9b8dd048dcad1ecf)
(br 156
(k 8 14 0x28cb50d695962256856799c7f89787966214b79586714aa32dcd628c830b8a6aae9f5473358a165353d12b81a3d9e790ff2930f528a52156225ca108550a3c13d9ba8eb547829a577942a4c9b67c6c07d5b9ad264d858a14991868f418339678da6443e366b093cad1b9ea161d50fada3c1d4fa10a6f1199988cccd3d2669ebfe927d3583ed251ea313d4788f5aa6d4a46ca1136850619072b8194126c52656c38da3d9e256b709ea323c23eb623e568312f256ff9988f6788f08abe8c32656f851464796f5b9ec0d669d)
(k 8 12 0x13d5999f2f16630d9f110ea12f5bacc8327cd608f67c46572706b998619369733e5f0f1269984ca0e7a21e7707d998759ea4c9b528308fa4d83acad868f67c6c4993a2765e2744cd26a51264d91ecf8d8bca7b1b23699a7427a8f30c9b8db3ebaa926aae95d889664fa56256cf13d4e92b67c46060298ce47dd52725878574974789aa7b698fa6c9980c27547d767a1dd3d4ba4c8e8a1958526bb2b4782bb1db094c574fa11dbcd74d72b0fa8e9994f4276c29ed068e51c31749a3d76568f49b3e36b5)))
(br 129
(br 103
(k 8 13 0x434b312f46e822b5867f1494c55a59cb36accc6ac3c4d4ad1568597859ccc21a6149d05aa089a39f44283bc355ac38dda428f1b8ea5a1ec8f4e8146ca87076c6a4d5a14f4b9ece4475561fe562745255fb188f4ed744f6bf2d09d3d91e07f95a3c959ed26750274b72b4787d09a584ea9ecb49aac2a4a7a9d3da7e22149be87daece449c748e87b9c893cac7724e959568f24e8e83dc9e56b3b1cf4596c212b499d49f9ecb5aa11da09479c9411ee92771478e8af9ed3e0afa8f41478773da4ceb610b2d7d47a48524ff5dbccac4991e1412c8f649d1e933a8a49ed5d50cf6361ac9eade3fa3c3b9494f51e103654f65aab11b2985b4785b05b47a86870eb1b0d230a6a585494e51e9d1d9694e52d15f47cf44ce5b31c6a4d5ab5)
(k 6 7 0xb32672d029da51259aa40f69f59ad415b2d5496a4e495a5a23d4f9cd6d3a26295c444ea1f390a9b4cbe66c3))
(k 6 9 0x11f54b0c3ba0e24d5a2965acf62f29527e369315a41cadc681ecef1b41ef2ab9a819ef2ab1632f31b2989e31b3109d46e737999a4e56cf))))))
(br 131
(br 105
(br 144
(br 133
(k 7 11 0x2a5410af54ccc11ea925ece4cefa9286168246e357d3ad1c0c25489fa1d6621c8f5adf4fa0ea92a638d4688f2cd3b3910d1f486a745388f4a86ac7c1becaaccfd67933985f4faacace722757d4354d54cac297414e69e55c4cd1d4b1673f14f4797d59af339a488f2ccbc8d5a4aa6562bf3f52ca587fa3a7f9327e0c2b5a38b5a5df6631d)
(br 153
(k 7 11 0xa1c5cb31525f6ba4edec4b8a1d355210620437a5686af3feba1dc4a91acf2c55631659c9531a5d1c4e88d126589f5562faa925ea7ace965e4acd0c4ed9e37390b30c14a86759b3c254bf1fa58b3b3e721b24eacc306da50d2a12a6759b3eba2755d0fa8fa634d11a2269a60db5532b)
(br 143
(k 7 10 0xa997a869b2f6276a65598d536362fb7916725a5d1c5061a06352b53a0c363618b55d4c1336d29a5061b814ac6ce621aa6a6c30912ab1124dd4c4fd864354d1136da0c6d530f04a93b0da68b2945a9a9c3eadab521ab6d0416b6d3e8954e94d09da6d061b81398b6a9cb6ad40e64ddb6829513614f8721ab6d044ea1a1577d3ede4e6b3a5886e357d5b46196da0d35532b)
(k 8 13 0x11b04eace734b21a21a614a879468499028d5a90d4ecac2752521a0fb49275671da58b3ce6362ce8d1f43e8cf0b292ace9347a544eacc39aba16ea712b25a5c36564e52f2721031d2fb394dd0c2a68257c4ed4e731b16a468b34ed2c126b507da5a3a868630e67daea9d0226c5a93acf0734793aa759823c938ea1a0bea746b55532bbcb645892546925ae843d25aea3459a753623d0f10f398bcad4cecf2c45992e2ce7212a5ac749d54985256ba9ba182cd36751675a91d2dd4f31029e2c964c5360d962cfa4692c9b59c9696153432bb191415ac9cde63aaed24aec9636534534fa4e85393b7d477267309d5f6f229b8b15962e9ab392d2c5a91d5f54d53aa4be8990afc5e14c5aee7dbc96708f6ce2c36716b392d765747))))
(br 135
(br 84
(k 8 13 0x2869b2622ac9b137539782d287a1a8e50ef3358d89c8fb79136428ab06f5690a93a0c3656cf2baa2849cae8210b350faa0d751216d428fa2ce93569434ec6c2768a1f6825de732bbc82cab4539127d0931f55a1f4f69da485671aa6cae63331799a8c121a44d3498a9a8d141ad849cac3aa6f1aad14e434ea505312830d44a142b695d0461eb335868ada4a76d2256a710d42861c6c3b90242cad5a9312ba0a1aa488da4c56a6c2a74149caef2751368d941958f6539532d2a496754ef31b1372b61a768b1f25e998a4cbd1f293333d94d4bc9cc753627f4105ac7693398d8ae88511e49976db414e48f87dbc95b86d3656d9)
(k 7 10 0x4ac539dca0c7c958b7a9e3e9d25692a92d92364954346e8e54c6096a283694ec6e3e4944ed26662c45765e042da636c38fa74d9868aed04216830d262c094149549aeccc06f61861927a5a0da50a2d4d9c0c7e5695))
(br 153
(br 84
(k 8 13 0x17b3dc7ca4af6514af85c5c0eb6d1ff498dd1c989499e89d13b494f6360f6cf04eb3cf7672fa4693b494c42cede2bccf8da173d8bce4525453d8448a724ef33514e49d240ee27ae379ad85bdecbd9713bd6e929f9ee3e15f3d107452822df3d9c94320e8a7b8b96d4f42bcffb4a8b49171bc9779ece636ad1861dd262150e0599ed9d43217312f88591b0b78bb5cf5313783b90f772639f05f538599d5674394759d264f18616d4f4b29897d2629214e7a7543d5c17d265999d9e24cab2cc1ab3d1e9674688328a9356cc55e0c6a70ee0ef5359945033e3cc11586e7749d8c3b99f41b0c4181598d4e5593d067c5da43a93a54e7b454997e3f2b)
(k 8 13 0x2929d0b8a1485dbe8aad10b3789367ce4539674984ee063f2b0a59825e56342d155a28b1f0b5214be8fa9caea62af958bca145de92bcd74a587d8599e2b55f7d11bb7aee4c55f3d9ca04928c1276320bf1f2328f91b47f02c108531a9d8cd155a364b3c2cb196a47d3a274853068aad8b92514da2cc43e81265bb06b33d5263f8119e13a938fd2c67925506ce2ceabb3cafa1d76569505253b190ea60949575b325a388747c4eabc439630978b37867678a70929bd2ad92755f5d958ae9bc2bb3d439e41d5253ca3419e670a33e8a742e7a75438a705b539d51ab507da4a3206f418eb499ea7672b3))
(br 141
(br 84
(k 8 13 0x50457ae230c8f0929bad84d96d4513a274b6a2b0c49ad63f35049ad42f8929db48a9b0e8b3d28215a04d9d59eadbca7a2b4514de3e9d53b419ad1c0fb4913fb589da0c36d31d07d126d2a29411374728221c2fa3d6b791572d6ba5668a0ce5f21a3e9d6d33d67816f4d0eb6d28f3da0da44e8bca4d6a24c7527587458f9454f49e849c75aaa6d241265bde69a0fab7b69699ed05b32b19e50d0b3a856d0f695153a5348b96a3ec75b21d4ada56126755ab3ca69498eb66f233c59e7e67b0cbc89333e86b3c5c59db25157767ad67b39)
(k 7 11 0x1439f895d9cfe9d04ece526d909f9f6730b2a6a1936cf05acf65624c9b9c8bcce6160939ece5b2810c38f9175753a4adb30d23a23b453661a23e9d0a08c3b4a767a494c38fb04b50ad608cf5a8584ad304eb414ed1e6a0bb3d0b4d063ec119e1fccf2c50a4351730d3b4514310e2fa3d9e19c4e99349d163eb528e8f8b0d14b6d05254293d29a23e7ac309b8fd043ea1b25c083789342a6c8fa5b665695))
(k 7 10 0x33c24cfb0b14e49cac146a1c76961273d9587d85a0407d85c5c3e91ea583dd6d4b26e87498e81968b7928b3d95aa43a94b42d0e216526971d4094d04d40cf44969685a567d529171063ecac95cf53ab3)))))
(br 108
(br 89
(k 8 11 0x6fa382753e8ed0696474a7a7c2d66f3aabc16b678ea5e7f0b16712a2ec944352624cde51c935a9d6972b2164e89d13a464438df1d3ecfd462931d02ecf5032b045e7a9395a755f390399f61616d3c9f48b8c12be233da583e9cca493d1454bd263e27a4f692978cceec60af90c942bd99a48276fb498ccec9289f93e57df54d90c2e8e19c9da9a9ead44eec62fb3b339f48c9190f61ee32a1a494b9ea76724944ad344acf49d12a27a95268793e93d4ee7cbc84a9f6da604acd167b1f092a4daa0b639d2c6f4a895a695d126b50de338ba959e95d1453da233d4eabe5733)
(k 8 13 0x4aa7c4acde57aa48e8a4ab295126aca161b25023686934fad427d6a51c9f4a808e7d4fcfca187f4cc8116d99a7cfb214356ea324a051ad67214b49ad423d6b4390c744850695a544d8d523d06a909b5a9429f04ed07498b92192c355f0b1394ae7e4ae6616a9312b42c36364cc5bc90c7ce71b09ee051e2d6aca3e3e99cac1599dc7e9a9293f5ec9b27e5b5432db1fa0c6e4210a5753a833028f23e498c0d351e7395c3d2a4849ca8ca19394ee3a475473f23e45e7227657331214bef619d364fe664cc5367f1f9d83da7414e7b4e9cc5e50d4999e570f023f0faca1cba21495a934109b339474d16d4ae9a4ae82a4dac878869cc9999d07593782ed0443cce9b14d2c92b5254210f2ed654d869bc534b229aa0966da28b7986a15260ea7b14d95841c86da5661a855bc6d52c3))
(k 8 13 0x931d51a4e88d55ccc8f94b24a2d696cf5791f08fdb51aab0934693ab399cac4c6560b5a5a7eda1029f5596f27c44a5c44837d1ceaaf598b34e8499676f2c61635794e9328c3aace7e13253e3697318ec2c2b51d4f62e15a8e9579ec5e8650c9d15a4f92b0b5191d266a90ad8f899a34ad448ad24a8d28639ad59e9f5584793f9999e126ad08324e7b2b8fa544fe660eb436794513556db4566d2a2cf63ea961c6c11333548bc9844a952af6791f0875695333609332d45b526484ad8fb0447d432f8a189fbc97c29a86735a899d0c4ad2a2253e53579254db3e364ad1b4cc39b3c99a3e9d02766b1b4ae3ec104d527538d851636932da5b65626b1b2db2b4188d2752e4fc9aadb532db063e2ac2bb438d87319e56930872142da766a9896926b8d10a10e5d3ad16dac199aa5870f)))
(br 134
(br 108
(br 106
(k 8 14 0x21e23a5dace4ed323a90a6e0ef2113fa4c7567030499e59e13e6724303599a62cc8ea7d772b23a126d3958536432785841c0ca324e4fc85ada9713e5763a959e606b31275188f8ee575671d4bb4cfb4f02cceb554ae4e0ee95c9d1b09596799938898d9545d8b395a1f5d027d76cf2cd0244895a0459a24bb2dac85dc2c8f9371ba481771b3b9373f1a69729ea1a162ec5da6e36cf1a634e4e51cbb85acc127659f840aed9e0af478af498af2caac9e52b2759cae432509769895a7c226364f52b96a0c9ea7ea191ba49dd765753d21613f2b88cb5671708996a4202aa265a9faee5647d2b1765654d95c849582a485accad9e10b2b4952d44c3da6a7)
(br 66
(k 8 13 0x18653cc39393f03e94e896990f61d3656b711fa68bb1358fc3d3656cbcd145a4833036b8faf34d95833e8b2b8bc6c418699dd7619ed3958a1b4e1e33d0f2ea892ea5d61e9b19e2b74dc0cae3725061d3656978831075d2ed170b73bb0e8627f2b29c2deba4fc8153d0e0650d5b0f7450b59dd7623eaf9067b095cca26574d8dc6492895b0c2b32ba2c6c9584aeb33750e372567816f55566868db0c1a149caecb259f811343878bb21e5dd0e3ec342c20cf6b691fa194392c6c5b9672d71f8d90b1864991bd08c324f336592cae9b2104ea0e4e10743698c326e2333f5da9e060ee17d36bb45e3652c4d50640eba891760f6c311e61aae4e1071f8dd3430d25aa861e442fe64619652fe069a2ad03aecfc0c341a74ab9394d8d8a7286a6a7ec390b3e5711)
(br 74
(k 7 13 0x12b47cbc9590f145accad871b10f6998611f8789d1cc7f959ee3649d1b51d348d86993b2cb2b0b3b99122ccbbd3657999392b8d954a38b395a1f5dac92b0b3b98d3a78791a6cf0671e4b29564eb395a3c55547a1a7e59a8e4325052ebab330e0630e3640c49c3ac0ebab3186558c34e83a8665667992c9d03ae9ee5711)
(k 8 13 0x10f53b4c12ec7b5b0c9591e1cc7f1424d89ec7cb1a9b2b549ed871b0af4492e27c7525d1e1a68da06830eabb030e43550c3b2cb4b1d767e106c35769b2b3dc441d5a619c755984b92b67b1c49d038ea56b3618b30ee27d1228e9f45ca759d0d46256d30279d443e9b1f29a44cada649d75256710a1867aecae4f4d599f44ad0f6989f17606a712740e3a87a562ce8649c0ceb393cac4ad8f0fa6b0d6e28c26c176b233ce20f74ba6cad8e15b418754d9ed52c38d849d06d3121bba96618a58f69f53c0c23e7b61c6c224cf698cf106a7819272061ecb729703ae9f481a9c69a964d64f175985f23c5967eb709fc0cbe5b99c8da4e8361cae229d))))
(br 105
(br 144
(k 7 11 0x25f0346c2229d47853a049506fa09e4254c253d413aaa5ab2b12b9285da9c2d73f5355292cac4183aaa4618e87914d37aa6574f6ac2c3994d548a0aa5191dd76554bb1872b88883030a969b2b2b25289d61c6c95c4487c951e52c8d94d9dc3c8889da6cad6e534588df414943a875a785992b679d54ea9053d2b2fa4e7e4ac53d529312b4995695678bb4b985ab1f)
(br 150
(k 8 14 0x47e1e8916e47d1216f2b9ee251123688a34308bb9e8ac883a0e35120a75dcf45d8504df5b47e1e892e8b4cacbb43c8b94f3d4685dd2421f5b5d90f8f96b2b69367d04ead510fad843e831b8f8478614db3ec610f44a9ca1a5653cf453a9e50656cf29e33cada26831f2d93f45d4185ab42573f4bcb64acfe5655d49421c8954d061e50ca7a861242db551b4951195d9449d1b568a087792a6e1e4949282d9596050f418dd7c92a0e575b67892cae1646d2512546cee2d3431371b8785a46fadc6cb4d0c3a85b44aa55a19e52c6e57418fa1447c3bc3ca3a195b43cbb978506b61523bd063f0f14a678a9abf1f1c45a63eada16832b8d85a52b21f5ba08666b628d0fc296fb4d0686770de3487530897995adda4fa15b61c6eb25a53f1434996f5b0b4cae3643e86cfa0aa55a50c959455dd6c5c686ad8a730d1795cf6229d)
(br 84
(k 8 12 0xa09ab0f05058f2b8d8a0b561ecf063cae373d25e02da9e7a67ab4d59588fd346a89d22f2b56cf45d8bb56cc64e25653b544bd36256a76ab3c2de5627428261cd53aada1c7e1e43c6793543d774317f56856cd61e0932dab41a5bbb169d9ac3e831f1414f57612aaf88529507418f94d4f4254756a8478ee37a755a5950b4167cae376919e87843e3e43d1f15a1dd0acf95c6e822b51127a136cf95c6e2e1d4830755690abb095c6d36cf21e2150f4ac26cf626c7767ab6371f618b725667a1495a5ead23e4ac9b67c3d4f45)
(k 7 12 0x42c25c9b67914a190b1418db3e565063e6f2364bd4326c8dcad9e444a1c3caca82566f31b8fb0c3b8cf42c7781a9c24f1107723e571b6785196f2746c2de568dc467a25620e3f1b28687d3c26c678ef4356a224f52b8dc5c4789ea6c67cac4ae371f638174f6ad03d8a2ada683dab6371f12b8d89b21e8356b3d2ac311119f2f81a9e8a9d))))
(br 99
(br 141
(k 8 12 0x530cf5d857cea2ed334196a1428cea1d50a294c219e8561aa42f8933aa1e2ed1d43e2e474bb61a745d95d23b0b056e7ea9274eebb3d89342c9d8ee58d264dd1c51853184994daed4a22e9b13a2144294c3aa4a614da4c5490a15b4da1576c367cdc24d4a20cadc0c37906c33d9621264ca94548834e8771524ea0eb67b5d83b84294c42985362431d24b5f47a4c2be8f4e8889dcacd6d0ac367cac0993daed0629b2117316b57d37939085a6e62172687a6e8a61052a6e432502d8f69b4289743d3a99498256175119ea34f6a92320a2a835f67c3c6792d4baed36136419eccf95a145a5068c8525673dc3d3611e23ca2535067b2b69f921a692d10769ac8c1d668a5f95a75871f)
(k 7 11 0x2431f1274b6b62cc9b4c827e858fc864abb176222a914788a764e28f119692524a4c911495674713a618c314d3e932b39793f2cc9fb0e231f90cac2cc499672b90c2c4b4243310994eace8eb10b34caec30c83a787d30e56cf9784f5669d19e5db0e2303))
(br 129
(k 7 10 0x256bb1415a5769914f858b12ed67210f644aa428c1ed3b459f851552771fe362360bf8188cfcb323614f2f56856d1622a99eb0c51e4220e56538d51ab2103bd04c395a157614396a0c8f085ae9f4c329d3a126ad35446d5a8f14f47911599f42163688966c307b4ae220b69356a9d52cf)
(k 8 14 0x21682cf0930af5493b454b55a12d27e5653b69a1c7d8625b5b47caea420bbdad3b41d6e5b2b6a943282504f35b28695da492a8229b1f3d83bc7d2f210833d85d4487b075176ba96a24de20c2ae87d6eba26c37a0ed2898baa427f4528a25e431f428524eb45214256ad10a7f28eb608328277248833fda437906858fa24516b6418a2a1ead1215a6d72b20ca2885909de3e7b54b0c96a4212112745c5a4a214a2ab5865f8f81d4dea903098626e7f22ea0924de7554ab426f458b8c354a15364ac1871f4af52a9137969fc2a6a1d055d5495350e5b0f18645d3a1867506f3a8c29d568c31478ed050b45037aa5aa50d0a26e5068695a15863549baa65b559a1a164b213bb3e36bb)))))
(br 108
(br 89
(br 78
(k 8 12 0x51d0c3aa572f2165b88f93e97575822ba752bb1d979354f55d88ccc1d48323a41b0e862dc5bcbc3db051199860a54a6c8676022e6521574fb4d1262dc8f19d8612b4d37b0412ac31f69a332c89f555aec46572714e6183ea7c576c253adc27d4ec1a189edc420eb699d741d49f22cd461abb2b88c0c4866624e5629ea38588f20c7b5388f0ce7b16e1c47547895d3d3f04f4fd6e75111a799cf7036182870b51e14650b39bcf73d8b828a3c378c1ccd414fa8c95adc4ec53cdf0b51c5c2aade2176f378b720c6763845b09ecfb39)
(k 8 13 0x1e44993e53903267814e4ca81081d74f227292a0546a527627e663551181a544cd394092715f39c6903ba89292b4ccde81049657274cd034f93624f3f40d1751914eb1d24e81939a49750439ca0481d263a1cc2bb2b20d6e79272a35286f10b37d1c93833b06bb2b4a97411ed33988f31cbb3389d94d95c84f22064e62e3d27e81dd49395b1ed179993981d754610b4acd392a061e4929564e8f099a4e6f418ea494754fa8d2a267491a7392731d12b93d349094324b3f24e6668733aaa722e2bb9e895c9e9bbd05353f213c881d1ca689da1681bece54627c935d9544e61628c97176049aae652f1f9988ed3c9caaab6a3b3381dd5aa7d))
(br 129
(k 8 11 0x12b0c14a91f4314a6acf4b89122dc95a875d42c74358cf4f44090b1da18bb4ac286c14f8a1b059e8329ccc50d820d513e4eb059f43418c156c9383db069ecf47c5c2226b9589d46d4f1fc2deb6234ee4acfd36305370934451a4ecac23450a76564d4469dc60a54eb5b47b0c518c328c88aee7e28cbb5289f2226a8892944ecfd6e77958c70434093e970b74093ea51395753a95899dd52b6ab3d06272c72576928657656cf09d8e8a33a863a74a34f91753c8889d9cd75075b479f49f83190b3f5b885608d303d98e229d10a18d3ac14188528cc15d88d274b73053ea7)
(br 79
(k 7 10 0x2548d2665193d6091a45d473fc2063a4693f3ecac538889ec4087dbed0e3f336aaec4dc4ed0d4612b35a87331174686f4ec85830b12a52a7a4e89ba8c29b1f6aaecfa17628cbb3edb42d2bb8fcf666294a1a545192b5d9f64b1b)
(k 8 13 0x519ee6695b0c85860a7656d32664ce6e4ce3e266a7294a19591f33c9e8938ecfe86bb05591f5dccca74684bb4cbb0a79f90b46eeea33e847a8c1f54a8f88eced4e29e56d315e30430666779b8a195a3e4ad4348447daa429833353aee2e8111f908c6a434347e3628c2bb2147b4c34d0b90d54ea2d2c08c3a6839b0d3b1b0af99c5c50c4ee9b1f6994349492d361650d6d23f4d8dc85061a699847d86c15b54d8d9cc8d956106c35b441d35a68513a0fa92a4c92aac8fb0e9b270ce5787f618275260ea9d47b05a75d95a5446d364ecbb2730b0a0a66a59c893418855dc6e6e136275068eb4c99a36266b78eb0c0fb1b42aee3e2bc47b049b0c14a8b733c1bd26c14e833a4c9b23d4ad3136509114687b3052a16e6b07b42a6c9c8ce8f22223d1f60a0d3ac307b0faa542aee56c7))))
(br 96
(br 144
(k 8 13 0x29449a1495a1630e3e95099a4d1f3382565623e771869541a151251c29c95c6cccea5d1331330b95a3e1ad1f5d89323e67032e3566bb040b3d1f55885a7d2627c8f93e775d936ca12aaf10b4991f5da7c1ccaf858c6933ae9bc7f849104de995daccea2bc6f2578d2368192731b0395b3c4ad670b0772eaaeaccde0d72b24a99acf1abb0975992b6197522e566678d5dc7d128d17627d4e0a3379869527c2ed3ea70bba384fc0d2b46c428debb999de861414faec9594f0b103b39399b8bea9f5546e561275da7e87333591b0c393a072b51c254ea4193f0b4780ea329bd32bb15f53c9aa565da7c5f64e6fa19555765f332565d8acc0c32aee869cc2d6628eaaacc9f46c8d841b4c41b0c41b1cb3c9adf8d16620da64ad874d169a194345d334f84cd54aa9d4634a0acaa6e45326559aee3e9d)
(br 129
(br 174
(k 7 10 0x214112491324f9667546aec4a91acf0a714eaf429432cc50cd659cac95b3d2a126750868946ccc998a7a1a6a638cf4a89b966c690cc746cf450cb64d5462565b256c76784fa0c59a64554a7d0cb6a7a3957634c0cd44f8ad98506c79e84fa9c12acf4195953d4f432864a98e50d3e6b0f6bb87ba7a7e0eb11317434face669d)
(k 8 14 0x2641dcb35da34a196623eae14f434af1a11f615198e9d0c79e85f428e87659cc2d3d8b8ad2c2a35393914e850a68d2fa2ee61ba861c68619584e616612154ead2ae29d43b4853ab450d5a6111a06795ea7bbd0d5b659c84f91d30cacb310aa7aae6666810b3c699e18f3d4cd3a256c727a8bc2c4f68733b4a544194e6352a10647b3c28d02a70b629e8e273552fab4d0e66850a1a9eb627229d4fc6d0e6775568479750a7a19678d5dd6c0b75753d1c1068fabcf417753d4f75a193908a9f59ccd3b35))
(k 8 13 0x4b8de4aacc2b4bb40931958a72542759e77a189d59c5ca1841a758e59842c745dab5025bc9e83aa76aa56e05434ac7c1069d8f855c576fb43499bccf47e664cccf2ec99cae2e15d4ca75662ba1675d3dccc30cb34ecec0cf0de92a4e3a95236ca11e8311f41b0c23e7b41acd3b2b63c9cae8a34e84ccc6c7d869d418a2b1b43097998831069309330a15871f5684e84ea0c99a2c7c4e81bf169333ebb3326613a730834ed1493830ab41d5069dc09fe3ec3958aeaed3d4cd1f24a47e6623f334ecd48f91f1ad772b4f827b5d4ea0c4ecac0b730a5526999674d423c9aa0d3b2b61c7d8f1b)))
(br 144
(k 8 11 0xd533c3b89d6791f1663171fa69f4c6a35aabb095a566625647c85a3e8328e85a3f2b30a569a2c4aea664ad4d8589fa62d55363e613e89c9dc28d069523e3a8a3d0c3ace5464ec8fcad6e4bd8b28e8fa5e9c9d47f8ff97aed32b34eb4c9c8b3928c32368d2684968e8d5894d12b47e9aa510ba6885c954d11fa692baeac54a7d30852cac29a938dc7c95ac50b2621ec3ea965607db6a9b1b8faed0a4ac4cd7629b1f95cbc4cd761674cace7616f3395a173926651d3395861d7d3f5a4b4e745cd762ed874d8fc6d3ac7)
(br 78
(br 105
(k 8 11 0xbb59d0d1b14e4ca9e8bc0c2367919506444855d903222b33a8a3ab70356cd49392740c8f9672b5b89999f2b8d899c6c9999f2b23e938cf81b0cb4c5d5a9503ad0c4cd6c4caed66959174ac4ad6e4bd3219e7d88ace660eb5b4ac0f6bb20eb62ee4e1993ed1e57118184ad0c678679f58e4cccf4acae375d05ba9c4ad4f67a3c1fd2e9f94323d9e778188314a23d9f2b6393d2ec2b6a331cfa8bdc4a188314675ada565dd743e94e5b8a7d14c74cc0c97a3a24e7b67ccd6739)
(k 8 12 0xae9f43bcccad8a34f5339f92a5989a87d958bb4ae6647c448d8a788d1414ebb9339a9ee2202ee6a49a1a0ca75691f3967c0c27228c7b41acc14688a5eb3aeaee6619e8315d88aec11f5d8896eb39589b26649d3319f2baec442567d23d4a264959f4a7aba8fad99e0f65b91ec329e7f94a0975b5b9f41075b9e8ff5da6567398191f4ac57e3ead94d4ad044d6562ee3f33167ad9854d68299ce428e4f976a533c4f9061ac7d5d9ee6e28430d9e8f19e618991ed767d95d7636c7))
(k 8 11 0x4d6b73f27e775d885abcbb255ab0305767f43998888bba1ccd0251d5d0ad53a06062b48591f3d9342873325d5ab14ab4c95a66818bb8888fa834d052cad625dd7636c712b6a8588758e82adc4819eb56062041373d6ac0c147719e8752e840cf54a2c4fab3698b10b3aecf426cb33d8b147a358e098a9d033323a2ecfa2ed0213f3baed8629d1d0fb5d16253d1c4c55a4ad4f3e853ab5030b69c0c4192b858b2cdc2951a3ecad762374d0a53ecd4ada3614f99a96575d58b1d0b39))))))))
(br 89
(br 137
(br 105
(br 134
(k 8 14 0x4bc05b569f4df67aa454a635114f4465613a6ad765ed90df56a16588b0cf45ba22225be2d74313d50f1a16b8b96b6fd0ed28956d453a444568df8fa1611f2b2563dab59f6916e22622274cf6f88b45c67b7d5b515487d12b889ab1712b256cc9c22e75569221254b916ad14656a456225e6fdc46f8dfb8ab53a2927509156ac450cdf568df141a19bf1fb4a74d21415249ea96add649250c34c96a247ed2ad0df28d06585114f8a5ab6df2862876f2a2df51d2447d2e938259028b6fda55a9d11f19c8f29d4a28692c7d5a914486aac46a9bf1f33c56d1288cac1be5065f1f44837b1a6d27b694e85ae874f25ea79f497c5c4db7d9ead54844656a925e296a1a452b88a75b32d)
(br 86
(br 78
(br 153
(k 8 12 0x2266b6922e9a8816ace48b935ac94306fb7dad2b4d6d21037d081be94bb7c5e733d0b7cd52e4d5be0bed562e8133a5554fbecd673192de6f84f37c3b8be4099e1f425254dea9b48a32dcdf1bf6b0a93dd34b8d0cb7cbe5a28650d2e6fdf6a25ed870deff30e29769a7df43a8409bd169d90b28c0e4493e8d26fbedbc5beca5a6fa5bd7db8d0c6f85fb2a9a537320f6459bdfe1d53b0de8bb786f674409322047b1dc7d1caac2f837924318be1c49e393ec641bdaa69bedde7349)
(k 8 12 0x17529351232ba89ec5d35a88a5b3ca586b0becfb5cf4a381bd1f6b9ecac9e869b0cd6d3270416a9172d2d52068bdc4a3cd63228c1dd6237c7d6796e910b54ac6a8a3b8c5d9e8106fa3828c72810fa9167cd6c2037a6d9edfa485ac0ca7881be881b086f52edf172d2bdaef499ece49c8a590b9cc5d022b644b3d1f9a8a5c5c45ee21bf17b4a249ca645bef62df17b4aa67a22eb5a5e6f14353efa102b5161a79bcdfad96b2971711e0976b3b8349ecdf4fb7b3c4e6970b14b37d6a5d456e83434bef64bd71b4c7c40d6f52cdfb59179c97b06f23ed76f97cf6932d))
(k 8 13 0x23c60aac549833302ad23619a95b52cab1aaa915691a4cb42d28f266d50491b52eaba4c244891f558b56a8c10da5aa3c3694911ea4ce56a0df4954b54ea0a5c9533a4c242a5aa47cb5130b044d25aa25a47d249986fa2692d58489ca5b17272df2724bea3090fa49d03849be8f2724e4893e92f4d44bc4b4911e8984aad2225a6f37d090a4a06722342365a9997e7a1bd0907b2066f25cb5120de8494f52d3d0df4996a2484a6cead5549494244f94648ce43a837d249ea042f8753baa51ad51494692726aa49ec5466aa499d22ab2124f45f106720bf3937d03a481ca04a4a067b4882a239a4dbd528f5ab3c0e28ba4a6a22c4cd2d45d25aa0ff44e24287037f9ab6908b9a9aa47d337fd2412f47a4897a2e6a40c6fd25ab093684d5334ba2412ce223e4b36a2c9ca06ff6093333c1f4cf47059458fb3525a9cbfd22b1))
(br 74
(br 138
(k 7 11 0x8ecec4f583352aa13355467325551920dfe225552ab19132554a3c243698f5181a6b3db7cbc6093195c1c4be064cc4cb1e5647413b793c913352fb2b9e8c718e8327c5754f63cae334d147475820419335db5d1d1d979312f6554479323e8c7364cf3db5cbe0628cd9106afa7c518a34f6d26cd1e6a364992dc4f5b219d6b07216264b5a38a5d7d6b2974facb065761)
(br 132
(k 7 11 0x47d1cbf96a4bd254692f1ab49494db6d2329a80dad96aa32366c347978d90d9479aa0de3a932d92c58f4792d742d42695691538d544836b541824c96e8319e9e4be32c758d3425e4bd82c70836ca3ede1830b149a3a9caea924951f41b66c33d)
(k 8 12 0x4646a9835d23a60d442ac488b68fb48c1182b59ea9c6f9aaae863cf58237c99306a2b11525a84f56a7b6f8a96ab3c9589d4f55d2bb6b6a81ab47aed2428e67b4cf65ed90639ab3d06d9eb0467ad6d2112b0d3431d525acf6a21ab3d256304ea44c9454982b11524956acfae8c1113411aabc8d5b484fda51216e47b1c41da5533d0a3b06bb194e84ed040ead5a0abb1904cb0506356573d01bd8e47d1eba1aa670b5d86ba8f95c95b3270ce4f8a95ba0e2a460ac5fe3046086728db32527a8ccbd8e14da49b40de89a49554ae7b5d0da4671a4f6bac12329e8a4db4da25f4914f41e8e56657252573daeb65aa0d913e8960cd4536566055d83d04389aa2b2c154569448b4b543a8f6c15492b6ccf41be54da69a07554da495d75ab491276a80ea45dbebb2f26adf60c653b33)))
(br 68
(br 78
(k 7 10 0x1825ba575d0aed05b327095a06aa9a860d56bb3326a4d53e53c8f4be571515d4565e2df330889bcf7354ac369b30341888d74535618a9241b6bac12221bc5b0dac1bcd444d686a695d4d6c3694fcf4a892f6c86f93d3da0c20daad913d88d442de2227d3227dab5d9993328cd537c5ba441edaa22c1bcf75b6f84ccf6df2d2d54f9236314f5bcae5b49)
(k 8 14 0xff2de2126fa06c27fb0451dfea904b6924914924a8e12575274542572f8acf495cb5b209acf5160ea39d24a384924a912d398094fa730fa96a2cea08b9e9033ed1c8aa4f2b33b6440cba25f6f2932596a451e454a909793d6e47b642de3e678459ed1e91558df1533312548cb497a6b157fa943e892a9255849153c94d4c42db69a4cb451e9309369694ac14749a3899aaa1f48da3d24930925a3eb640b49cd035761349a38d926315959b53237c9f0d99ec0c4565e25a36b651e455334fcad8225b2b2125d55d9992b12f2aedb33133a3c24da56c4ced72b96d244ad331b303c683a8bb33ae92b8a86f9ec8b15f62ed72b96cf552d5))
(br 62
(br 158
(br 78
(k 8 11 0x12f2573349c52c9e4b9be12f3aa65524d45bcae4f69095b55b24c80eb694c9b361938419793cb542a5693aa66675d1613c952099aea6b61b4903135a6ac29f1aa356ff2bac9358cc54a48994f95995cb428e61ca340cbec245ca388f5290349b78b131dfe18eff0ea4f8639b32fae92fa4d856e146b11c4a790795851da48ce162e8116f2d77799a8e0cfc3c5cb5ad3775be965ed4b2976f2d22d228c99e4e5ede466f76ba7d26fb39)
(k 8 11 0x1d479c2abb151034193945451e775d33b643c8bcd749c95d4c8f315045ce4aa5c62a19f472dc4d9466faeb65aab1051b3e922644cc542bac7a3c24da1ff15115b8abb393c89c96425b4904b5d2c92b454459475d40d844ae4a19c5196672c76ca9411e8b27275b782dca39cac5fea91aa0819c953153a8a31252c8ea8d1569f1561e53e2129cdf5252c8ea8f678a32ac81a3a959615be728f1392cb554e1612ca3c1bcb24e422e72a740b55b2b5))
(br 140
(k 8 13 0x538eb092571524e0a32ca9a799c84e69251e9a55093d368e6d84853e737d2564aee34d8aac428d9e146c71475d588b18494f534519e4a69b62a01ea8ebb3913951b1c93a724e49c8db5d2ca3db2a51474aeba133472bad9938389ab5552462d7d4cd766640c99a5f5d093351aa2ba6669b6997cae2a13342e2e8116129f7d6c97d99d24a3a673516e7f8b73fc7f90b56d47b08c6ba42d470cfbecccb08cf53efad9a484bf335b51c5254fbecce6ba50f60333a94ad9479be31d3325ea7b656e0dcd3e673510b5be9f1714f2fb6f6c8a7df6674951dc408a7906f8e9a6e253d850d94ceaaa39a16b69f7d4096b45d4d29e85a8e1a1a7a05b228c40b3c1887520c721a48124da6677da4b56729d)
(k 7 11 0x574eb09212a51392123c8b3655381cce4425222cd959e28f090c767ce4eab507fa46723545c539a7b1e12b12564b539093966bb2b5295d2bb4703da4abb3908faecad8e4ac26cb33909baeac48eaba1b419c62585494e47b5d37a65aad9152152cf29c4ac9fb485385967d26724d5a939063ce5532d588a94e451e725865f0316a54cd41574b8392f9c8be8da99272b56acae2b31)))
(k 8 14 0x6d95c54b4a2a46ac49692b2723cdc62aa511ac103cad24f673855259e0a5c552d958599ce154953ad496867a36724b48599f398b86cc9c6ccb45a8b8d851b39959090c394fb5ac223cab56c3db7cf56a27ab546ce45be7257e572da49094e41ce932d1b49ca5a2c4d936a642441bcdfa4c25622137112ca39feb160a3493a722c44ca465a52433d1ec78489ccf42b76195cb5b2a532c9453939081d1e128a8a3c2515a69b5624742c6124ae2a6d4c8132c79c9649e9224d4598a822cc723eba596c97467962063c4424e8fa3c96ba596c89ecbd4d8a9b54a4f49e9176cc9caa9433553db8897a4ccc818a6b56571527a55453a2f8528651f0b7122f3d408df554beadf3da4ce46c93d3664e4449ab06664ac1dd3d60cd62a28e99cd437cee938d988dc48bae2266933d9c9953b19))))))
(br 99
(br 111
(br 142
(k 6 7 0x2548a93d52e669313d2556a54b3c4cb644be1a2733d17b2673b9cc64fa4f5150a6de67a8cccd2a9d)
(br 156
(k 8 12 0x4f5266d2d446a7a15b52b64368911b51ab132c94b799e998cf364b1ad84db3c54e5b15988c1d944999e2925ba74d60dab10d29d45dac5b9175b1778bd2e7a7d15b4ea62276a5ccc679b28a9334bd3b5515dadc969e4555d1228d06c9accfbb87749eb64d62a9db08aaa741d53ad90791b49d3b8912fb3d3619e498d9274934597157499a5f4935dac3c91a365161b46b3a89d41d6c24cda4ed2e7aa10ba3684ecced92643c94d36ac4fa33cb14684bd4f45dec508ca3e96710246a842049661a2d075b115b7ab699ced3b19)
(k 8 11 0x4b4426df3d25ad910d524ca1b32f47d272331545860a54509dc86a1213b51a4994468a6d6d3b19358425158ca929d4d886a926523297a4e8b19e5263e9bb1a4460952678c18a8204d645a55b227b09102d9099cbe335b22a93a2d3a2742544ad767b152a2678771953d938546d73d99aa40ca50cd4b0943414e8274cb2786b6481ab64dd354a93b9295b312b09f48fa2a1053a959ec24ea1f46ca126b09d6ca1212a92c24d6424d9455166509d35915459dc2c51a4bd3324e8b2673b4ec6484a2a213494ea6d2355)))
(br 108
(br 106
(k 8 13 0x4cc4c9532d15d2329d8494f2bb3d9995d0ae92637a56829d434eb550a1a0933a4933109586bb279292540d1529f334181f64b5d40c8c95d9ec544ee9225f498cccccf470a4cb5322763258c8b13d33a6420e7a9d3e8ae97458519525154f49ed74ce7d106408ea4f43a8cf5d3ea754339152233034e53a2927d435324bc5d63333454b19194f53b3950c74274fa4b61a133279292d04ea4c9e274deb72729691199849a649e22cde670de1bc4e8f24592eb645527a387d13b5549a3e9e504254a9478cf631532d11e28495378aec0d274e4fa9d679410953796b60cfb5d454ae87d9ece65f2b)
(br 74
(k 7 10 0x11ec393a129d07919d3220d158fcf42de4653d47d1eba29f4729f2b9989eb043799ea314b42e8e306568f93c9453e562c73d8496113b4f13b2b28c5749d95a3e4e4aca7c653d99c444ee9e4d88b1329b18b8a88b558ab2068aa653667a3828cc117d3c456da56ebb1926d225554157419d3260c56572f)
(k 8 12 0x12b0a49b6733d11e9396f2dc1b6b68f9ccb49e82728bae97492a726d2cc643693327b2f06d9ece4ce13d33a656ea11150ce8cd753da393d456565d55d296938ccc26bb4708f96cae4a0752ba9e9651e8b24a4ac95e1e7a11e6523295d753d8b99c0b2a31b6b619c5196e599ecb6727d0ca49ca7ccc5849ad3c47cae4e53e5b0d888712643b9365856ea125b0d122474aea466693c665e11e8b256b729e5bc9ed3d1652535618914ae2e045cd65ec12dc4584b37a3cca1bc3794a40a8cb73ec643e9021f49b6785f1bd2f5ba86729d)))
(br 138
(br 140
(k 7 9 0x49d2b4e8a3a34a3a569d60d84aa823edf095768e1834f95d346a860d542df8b45d1caecad6228cae8c12b75d41d54998abb795baed1c1f6bb2b4ecbc4f49e9b54a33c53efab11628b14b093e851c24c1468912de671468d1354593532b053b39)
(k 8 12 0x10913384a562569924f09b0b04305322744cd45532f21213ab72665e276720a397c2495a5e9911a8e89aa8d3b39b0a845484ca5a5a53a84dfe5e2648b081575329d6a85a9532d4249d13a96d2e7215233a74a89514ca132f09d54b5412699b5ade56d6b54d2b408b728d52276e33950895a64a90e22c4932c89947ec2c112b04aef273609d53216b8ed45522c35d13247dbe132f4acf44a93d2df1d4c9692d76d4f51d13267cadaa2c4b51aa60aa4958b7cf49ed1c5ae071d30f2b3aa665e1828d054e7a99c2ad42d63a3691aa113dc3851bfd2f45833c75b5aa4b5969f67331))
(br 132
(br 156
(k 7 13 0x14f2cb2f8c8ab04c982672de9e16e7d2865f831825488fa49967a9d032d269e0cb4f9292f11e659e837d3cb7ab68f27660d35246b72f8cac43384b5493289d8cdbd1f0b0919287d07d51a943391e518a338a76324f4276324da8d42cf)
(k 8 12 0x26b2f11e23d6b27b2f58a2c979498f99eab23e678d55756210295232d527b114e8a0b549ec44ae91b253ad546788ccbd2513249582950da92a32d5588c119ea32328f0ab56e3249d630fb5d5be7b2f4e829f33a6a7a9314a55b3c459aa2326d2df3d4a88cd348ca7b2f494fab12aa4bcaec44ae865a6a56922bab7cbe7a2df4d4be329d3396109b88a845765f492225a4add74aea4e6b5be5f3d2fab694f26eba18b5bedb5d9ec94eb470b7305622c2c1445494e8b0a929d28cb75082676bb7a4f1f18247c2c1954acf0ee23591524cab192824e7d928a39f65eb129a2bb4797a763291))
(br 147
(k 8 13 0x24c4ccf2608b71bc9ecbcdab112f6a8a91e54647b3c5a98230486d4492a7b5d4c90d1833db49314f55227a9930497aa6aa2666782dcc135e0e7b6b29e274ca5767b5b1464953d47c2e72750b15486508b58a55822642c49945a3c4783ece6b6506d6a30a1b08994e67a5eca3d6e332f4ea0c928d6273550b7a8c34a88b14ca73253282de3e47a2c47c2cee2c42bb39ada76329109c9264eccd6e679390c1c4939626b61aa9d13245b068eb11821836b09ed76d6a39d4e70b04b4e8da4b486a329d8897792b3d1f2b)
(k 8 10 0x5acb712f4e69e25e51d3e9213b51d3e324b561153112a34d2a2546f2546932f0ca2355b5087f8fca125eb73ece67a9d28e256c3264ff608aecad2d6a92b06f266d695d1e5e0deb0a742a4793ecc4a79ff1915b4ad1e60cb5cae5e16e7d2d6997fcf672b113a9cac60de9d13ab50b595a3e2213da592c4e67b6b5189ea852d12d9e94b11f2b37aa450a3252caea732b37959093490b65594f4be57393ea744e92f50ad5aacf))))))
(br 96
(br 129
(br 86
(k 7 11 0xab18d6fbfc4d6722e2b7a7e124d54117d2fd563246452efab0ce426a40df6d6b1981b7893206c3099ea7407727cdb0913f194e947199b6ccc99867a3a7d564f4b4d6ca884316eb73524c4187519d174747898ccdfeb1)
(br 74
(k 8 12 0x1694249588e9558d2835d2129d44ccc25f7f0ff44a8cb28485ad472f4aec3150912deb09d438a4c539be819ab641476126e4cdfe89a8a2b312d25a54e2445be8ea38a8ae9b4075aaa8f354aeba9d6c895cdcc6b54a1d3ca1a7cdf99c64606321d46f99c84a7c539193694624ca75a837e6a836ca3ede264b512b97b644ae5ea7146849b29d14624d6a20d2b6ca3ec24bc58da46c9be9d039ccdbe5a495b6424cbf3345e349992b6cd75aa26ab0a1355222b09199a94d84a7c5353ea3d2c28cd9aaa8f3b16356561c0961aecae6f3d)
(k 8 12 0x454b10409dc40cf54eb522a9989793e47dbca8ab284cdc51ad240d8458e5e1be83135a6a229f9b8a6a7d51135a6d66de4249f2f24793ea3366c29d0b0a0532133bc9b2b4cbc6ca3d16365331718aa5aae964a96fb567a890b2364459333d408b1364da102aec54479feb146939133aaa7a811b237e7b851b2518999dca3ce8d92de4e6fb33aa86fd8e7b3522a6c840b646fcceaa2df355767a891b229eb3ab73927a51e7385368a7b65331396ca2a37e6677267112c73d9a9953b19)))
(br 111
(k 8 12 0x26e2b49ca961ec3ddf6d26d2d53b3d27a26ead96c7c4e6329eb640f73da58b12aa4fa25aa096ad04b9d96b44412667b5a22953dcf455677194eccc4e40ef7d99d549984ced67bb1cf427b55999339c9953a1196c9b42137b3666f3d03dd85b23667a4f515155becce329d4a89bc9d330bec66664cc3a8db099ea7447a3213b339ca12b156cd4489b22b63e29e7a4e4ad2b69f115aaa7247d5a4b9d8848d99cc9427d1a8923e9e9558aa54a896952c40927098fab4b611b252aa4ea246c8d9aa8b148a542767a555312446d2b2b4cb4ac9264b503098fab51753)
(br 147
(k 7 11 0x1551470b09f555394ecf44955a2b45369e9d99856ac4bcb024793e5be5e9d9ecd4496ba28ca796f4e54747c961625aaaab496c963f5311251a6227445a5423d16a38c8998a34a9475acf66a2334d14d5763209daca556b6195c544ac95a245656195cb64a2faaaaba9d8c82c29541cd44a89924a6747cae7ad9)
(k 8 11 0x9d9ac644d53b3d27247b644593d4496a1ec8b4a84792f33d1c98a336fa9c549283aa3cd59c84f93a28ca9c7d2b3d27a28e892733da9c94147179e9251469ec5e1625a9ed844f4ce1b51f532a6978fab6121074af0a9aad422cd913e9aa8e7a8912b16b3d4e9534f51e4f5314d52e27d3551a562b4b139569394be324de7a09758ab425d3e9793d13da1a7ede9d9a897a746ac9457c5be6b2f4ec64ae96f25d5d4ae7a26b551164ba573d4ea55b20be996729d0aca5f634ecf4536be3549babe674fcae2b33))))
(br 103
(br 111
(br 77
(k 7 11 0x8ca7448d4c2b456cdcd554931464a13c81bcfb190da17d22a10da2b66f1b7321b68248ab53b3914a5493a23c28cd29d0379b45bb489b9bd46a956cb42a49108148ab6ea4f4a5b549ecdc4953d56d4cda27c368a5da53a23d46ad040d455a4bd374ea469309)
(br 165
(k 8 12 0xf6a9056dc5124aa8c4a91256a44474ad548a4c2522650a55195229c7b143395a925488a8c24b6ad417d26a902fa4c4e6c26ba8a455a811462252206f51aa432a455a27a7d086488cead5a8912d4f6122a51393ead41a5093692d16d40d45525a9510db0948ab4b68f03ccf484a241be12ad5189ca8424e3a891123a88f25ab5522c68e93d9c9f44f672a10933388f2348196ab56ad514e13e8ed251206749ce449a454214244e649ca453d13948a076109f1bc892049ca5a99d0f32a083ea3d23495689a9354e543551424cd2d44d2424c84c453e8e8a49a4a19ccf4f69d)
(br 173
(k 7 12 0x2b47910956a450d13915b2d04956c2546d516a272b5478a98689cad49caa44fa72796a88cccc435612892f4b533b7899b66aa832aa11f44cce925bc99d56329124e99a7c1f63203ec666b6f2929ad8543394e9ec5190922479528a54888924539549395a88f102912d44496a0be9314128ade8f54cb4b8a9225b6d4091e102d523cda3548f5489aa4e8f48c255a5b)
(k 8 13 0x1e49112a4bd2786aa49ca6eb50d94e4f24a96a4753954b544653d99a5e25f091199b8a14465f3923e41d5534e2ce7dbbce4df33a492f49e1a13f711379ea1a1b327456c36306cd7e4e99d544cd4f4bd43399aa744240f2d550ce4ad518498ad40ce56a2a2ad213374883ca8429333508771bc3f04f6669540c82676ca7424f0d3555224e99b64999330e3356c9d53b5511e455099b935109509135521247d0799d2499ade49d33aac653a9105493b3d3e81befa7d8c83cb54a7ac24cd4f534bd94699d563226e6d1be7a9d50ce4f76b))))
(br 129
(br 81
(k 8 13 0xad2d4914349ca5a93b54d60b7d255a9ea7423d6a4e92d16a8f27219c6f96a755b611334a8969d5124cc23e2f2d56942d5a592c51d399e896b55123546a93a67084db5024e9bc1bc9233a3d5a0e24e48493a753ecf42727d4ec645293a1d5aa89048a049d3389d37896a124921237d451ead2d8792d45a922ad434338ad8483ad064e0ce3ca86720d2ad96b54d76b16a5689ccf4576861436b9cc64536125ad4f9cab44bd4d449355763256dbc4aa324487d16b93a5f554748cce542464b5a2ea7ce50956d853a23aa90de9d152ad8692d03aab65b4b2324f519afccc2b55514339adc9cba9334e6122b65a2924e6333326696d7ef634f334b69649c5bc6f19d5b2db5d3daa7b)
(k 8 13 0x29419e569d1354ac33cf493a669cc6493963576570d4ec442bb3d4a88ed048a92baecf5422d67b4242d9393d92713ca384ba799e566f11e4f4b613cae96c55496679591d0ce28ce45ac9e33cacf67d4eb5453e561f4246d76f4351e0fa5b0b66f06d4ccf6670b68f1691862874f379ecda5a44469e6f25ec32dc355a16c8893d4b456ce6d67b0ce2d85b1aba799e564745696c2866664c9585eeeb7799a869e673d9bc16c67998ada665b56c25aaa904fcf53a1494ecaec22ac4ad399ea74e21e41e6c216e562967b10c5b9e9f4954784f8eb632ba9ca744f6969593d25e3dcac9ea16a85b3548f27a4ac5b4793d5594929211a4796e7aa96acb423c52e5ab092fa4b54ea23c2daae7b092fab7896a06c25f426a40944b64d49f619c838b0e5352fb796c37909266b79a4f64fa4a755ab5))
(k 8 14 0x584b096b98cadab270a9cc60e083ce697539ea8c2a67a6a84ceaaad092cd67a584b0d4c558a6e2e7b3556ad64e13e54d499ccf456cf69988bd6c8b937a49a69654c4de7b3593ab4355120759ecdd4220427a4f3715396aaaa4b555aa951c249e8a4a760e11da5cf412a754ed25aa13a7b0953ab5448848c969685a3c5a895ad64a2d4ab12b8ca749596153d2b4ec362211f470fa50ce41433db1889969194f53b2b6a99e4e1132d4e41132d4e69e4365e7b25a4b4fa4be129b24a8aa5a24a496927d09b6a8911d53aa19cd2c41d39a49078593d2d6ad89c9ee6b1925e42d4b83826b6f3d922a10a1b7919be9f673494e93d29e1f44e4fa9d8c94744d25ab3324a86827495b58f6839e83e9d44ea0c92a45124f44e6a6426ba7d0f69d8cc9d46d9)))
(br 97
(br 111
(k 8 13 0x93999b2a90553b8ce910ad548a8ab522570da15ab14889c95a935a88ead5b28f022d5b5154850512a9968916cc344ce923661a26b150d7338c854a333313349e32d9019ef7276c89a9ee668302b9ec9999d424d4991334266a7126b116ca46aa1b4b50f61eed641b645a5272d737292524ca27b4938df5b31902a79db0cd62a49d1941c12d27b0aa75b6c83d922655545ad3bbec66660f66d266830da9989b22c4ce927bbd933a599e7aa19c9492665a673194348aa661f6733d8e89109ada61a14136da5615265a554b4d26131f0b8aff69968a9e36122a69b22e722644dce56b3d2924f51903493cfb493588ccd4124df4941ccd5a9d)
(k 7 11 0x95c1c4a92727b334e89388b99a755a1330cf274eab56b0904f47a2223e72475394b84aaac83a225be724e52e9d998991234b2ac4444ce5e88d548cce488cad3a6793b642b53a19c88c369e4341b4b7ccd3aad2dcde21aa715a5bcda99a765e1399e823e129ccf55a9d5a82b7194ea3c276562d42fb199c90d95a769f11045cad2a223554ecbdb303))
(br 90
(k 8 13 0x28eb192725e8b95c5447499a4f2b6cc944e5498492702cd255dc3ce5b227225e8b95c5662574aea933912b9384cd165905199c459670f499cb649c9594e502116819592baec541e52647422d26596c83a93f5d4e53b039e9f456d2f519492733d9995d49495cf64e019eba7d2929d6c8932767b396f83ba8c9799c9f4e40cf61939272bb4f4bd172b8a8574f32b23b39272d91392bb2b475b3490f205945c552645425e8b37965b21dc409bc57672754ecf606a10ea05f28e67494e8ac9532d15b99d244e440cce929d6f854cf46f93e51cdf490a6afb39378a4903399ea7606ad)
(k 8 10 0x6d4495b33112424da15645cbcff99889079424fa45ac4ad86fa391913e8999a7547031394ea2a454da4e4a92929d2b71551889093224f6a927a8c9194f4f61129f08925ab6929d99b7c6f9360f2419f546164869c4479be7d458869543799c4ae4e1bcdf819e5424b45508b959745753d9993337e5b491038ea8493a5b0d549611398ecf449d33af9330fb396fc649987d9c881a667d3a86fc0e3b4914f9986f29e3799e4e1128b2929c8a4cbeba7d81cad3ad9)))))))
(br 131
(br 105
(br 153
(br 86
(k 8 11 0x14f92aac678ff58ce45459e464a896e45d2563450813786fa042a3254baad1225c92aacff58b042be72254354de4a9234910248a4b3967ad42555e354ff4488d112d52a2a28768107b6aa559ea9102216c8cf4a989c9ed6b9ac65062a2890f633cdea903d905533d045a5c55b7e8b194a86f89554da4a596f7f8b5952b7a2ec615ea995d1458e2f5128a7fa9eb1a860fb1919e57c5c102af8b8679f6333dbbce6929d)
(br 146
(k 6 11 0x37c48b3c8719e588566bb535bd222c4cf9cd3c256ba6085767e2559e8b0ea970b7abb5315d278d91bd2f0b3ad3c4c8d94aabe8e4846cabc5aa7e57d7656d502352f214e562ff)
(br 74
(k 8 11 0x1525253a274d5bd9221aa4b03f4b8cf5313a1bdaa7fdac9145d8c33b7da986a9ff4d9086adf46ad74096d53fd174da482acd5b5db455d74be8a725cdf0966f60851496751493adf5aa9d8cd1c1328128aaeb55b221cff52c3783792daa7fa2d821062bc873ab54ab548225192ed7490d35220f6b71195ba2c588f62e98209e6f6aa0c549216c8579fed5a4871304b485793c4592d2e6fb5632754ed54b19155384e9ab633781bd52d5439638f825a2c87152409566716d037ddd1749ae82ea1d52d5679152a48aa049d29212e962927554b555f2b)
(k 8 11 0x91364baaba3fd1a15d959b5aaa913224a5e37d222a55d95a74aa86a8a955db454d5349958a709d8bd2672115a79fe2a71f456c68315247c4eabe2b2b44cf4456da90921a48679627d121a7a9e720d544c5454d2467a7223e6795f6d8a9c421c62e7e8f92d16a7958a9139b89fea2a9437d821b552d541cc41c4998a87d9c9391b44e67a65a2915558a71161b52eb122a28f153e96d36a65aa139a79535aec67d0faa7155908b1a5c9ece692710e253a44a784f37ec64e4df57897a9e4b14f2799f534580e345aaabcb791763b582789cdbcdf4f14e5f4a4dbcdeaf85a0d3b19))))
(br 138
(k 8 12 0x8ecc498d1c232a79c93d1ab318ecfc8e8e24754e2240998eb556d909c49085a5ab218ea9e624844855d33d1c4c92122f3d4c5531d4ad2c9e8be9173d0e26fad731b68a7cc55d26a5ae636d29e2ac1344e9945cf52a5041828b2652a2bcb7af74f53c64b68a94654e1466ccbc4c983214ad54ea0b53e91b3108d045ad6fa7d98a32a79c84654e4cd1c9792fb1897c653d169beb1b31a392f13d8fd8c8c92b4fbda2c4667228c6d98c2d07530996a8992971738963418d95393f17bac85c55d52b64b5b0db45a8b5a98b71c53a364b56adfcfa14a892c68322e1e42c6da6d4c8a5b3d6a71145609525291a0f254c84fa22c12d167d5aa9e6228b17145b5899aec84516d73d14bc3853e1ea626429ed6a945e8b311824e8c12d8538ce692656a5740de7323d173d6cd852b2b)
(br 144
(br 133
(k 7 12 0x61ce655539579778fd4c4368298a734f28a5fc6ad7e92125b390d4e549bbb3c1cea71fc98a2aa6afc3caca4a723564a18d2f292df4e71fc9d1c436825f4bec941aa95a8c76622d47d496734b326276965342cb55520a9b5cad1d989552aab692e914e6322748ed145a56b8eb5692244a08d5b59532b13a2936b54c761b3f)
(br 143
(k 7 11 0x14f1524b9be22e9737f369b095549beab0953388b45d254b8756f95611779033a2d2a14745a552f4f21adf051d2b4f4b9bf25bdd4c4e92f4961a1373109bbec968e525251be53a4b0d48d2c65d162d4a096b6d2dabed253654c20ef36312a9b548a9d045052b4911253cc41d70e2a6a527eb7a0c34e72b)
(k 8 13 0x16b979559f9bf430954e9494950d48d2c97a7211349496962d449696d59596321a5743793655aa4df4ad0c9291d4ad2ea2cf05172f6b4feaa4967215d35dac8ea729ba18a4cbd254e41c53b1da589d0a733d2b491ab250539c53a19e6f2052b0d0a53564a1c49294f4b86de656d9025c6f4aa6daa33c0ce956794edf55845e4d491aa17b4ba2d062eea7ded4f190c9a2d3a9893992e346c8ff37d6213fb5c653b7d1aa5393a6c89514fbda9e3253d8b5ee4b5da9993282a92d26cd744757dc99535f552aed242c4a754cc4c095362ebb25958df28aae9bf7f0df2d52a255621651d53cc433f16566a62c4d96ac969747)))
(k 7 10 0x2a2a5c743064ab1048d2e4a28f4b8ea9c538496a6774d8970de9b0a2d8d164dd4ef625c2c286a454f4f0b537a6e971f04f69eab33c2b522b192855c744ec668619f1709da4c7467c96964451d4ac408ba216a9d24fa53ca71170fb4f85d253b1929695959a9c95b339))))
(br 111
(br 153
(k 8 12 0x4c46cc949886c9f6923664a9f2b40deaca6b194e8246322562b45232b1aaa7308fd25553da76d6254244ad4ad142b52a5653547cbec66929d9d858a4409dce693194e99d56c3093a78929c4892b55e2438b11756abc24d6ad50ad409234522ea4a74962d4526c69504ac5d52245634e56b370b54fb5412b17aa91fa494926b398ca74f6455214648ca4a494ce3cdd44a867549492b433c9523512aa8a841a84a38a19cd26329d55b3c14ec595d3555f19a385a52a46c86aa2b29ac655a2aa24eba6ac848ba421aa93127539292135abc224adb698b28ed59292e964c49893daca542349d28aa9a56aa54d5b1f13d5552b1712a29cb691a9ea568a12ab6cfdab191aa4e6a7259d89f16b3111a0e3354ec645a91b25027507358c826aa9d3cce9392ab556c1)
(k 6 8 0x11f23f1d12a86c849ba4224c86c7e7e4649ec751f4e53a9b1621514a96b21678914fe3eab27a4748ca4b396c84aa6f838a89a963a9a542ad228e8ee2c74537cfe3f3b))
(br 108
(br 153
(br 106
(k 7 10 0x25caf9ed2c5267615e1bed68b4ed07631199e8fa5244a873a4c6412c3786f45b3d2b214ed541be92484aad24276937d0db6d8c89dcfc9de6414bccd4cdb6d19f4d12a254ba09e67a2cfb5d92d1cb196306f77679254544f6239f27b1f398a495d3793d33e9695125ac9450bb5da4a855f2b)
(k 8 13 0xaaa72673ec2caf0ce52a2c15952d3e95cf52ac112a5ae5e5ad2b8f815eb79b6da2bd2b222aca7e7a9560829292a94529472ea54ce8b1499caab0b679cc5a94d11f526c630445582734f860d66573d4ad1429e4b678cf85819d2a9f2a255616cf39840942b5092a7a73958678acc967b2b3783892c9eb06969557cdc0e260a563e0ce8b19e22e9a7106fc5b06424844baaa1ce571f155c3a5e4bc67657455092b05dd174595e74711174d4ab3e922921594ad4eab1f45c57a22255458fcae7a5153d52430506971175d292526fa306bb470a9a55213034938837a55835513b539535766e4ec067bb9f616cfa4ce6329d))
(k 7 12 0x476420b51be8f2124a2754339859394ec54a720d567a849e88167a562b2bb1abc28f259094923b259c8a704ba3816ed52792d4f2f47c259635dc6e12c9ecf1421619ea558213d5a93a7124a8ab559eaf95d2c13938a74956089d125526960933894f3d8ab54254d560abe5625d3b13a2750d45cad873f))
(br 138
(k 8 12 0x4585394b4840c51b853aabc484ea9938cc429d5207957caef2a10b3c742bea731a59310e24a895272a1a5abe562c72b4e44f5213892a15695e24f21d467549534de733199b3c4de6613aaf5084fd1657cad2ac300d2819ece56a56445cb522e164f66739468518a9a0c2bd0659d3b4f9212a4eb6d99a344fd4626f1113e41d644c55995b5429cb1ade83aca76673d4484684ece67f0b07524283155153aadb64271468aea7b63554aca6a652429a9c53b338c85163a48cfc98890cc6960a39ea7c98d1c98c767f0b0e64f4ac9cc9d9f898ab3452b36111f6314e8babb4b57cac5af121bca94e84693aa990816c73b6a249dac9453fcc4ab36d98857d4c27d2154eda26e6faea341466fa3aaaaea76320ba732749596b4c6ab892baaac64a28afa993e27657599eccd2ac1)
(k 7 11 0x98a4a4c525a594b8fcac8ea8e2d44aada8d4767e2556d0d54ac76962fa9ccfe324e446d1c4e51b4b92c2c6aad28c8730934a91325054d62734adb4da1fe891567f91f12b44d64ac8a995bfedb311aaae85aea755b6c640af6ad1cea31a71498aac6539588a3ab2731fe2acff4fa5d132546897102730eaa92aa53ce231697139bbac6c59ccca5bd7d2fa971175d4ac653b33)))))
(br 129
(br 108
(br 106
(k 8 12 0x90a9275075aea844ac3f1e92b368a3c9d2f0acd34f32baea54545498e92195aa490aea369755081c4ce3cd34b1a8e1a9b4d36566d4a92b52495a6e58cd3a4c84106799589f14d3ccaeb2a4a845853d93a4218e671264f9e65695ae9f427b6b524ca50a424f48ed245092b5d53e5e25f630a1388bf3f2d290d3c4ad76568b24214754c866e1d51d97b7c2eb37a39559393b292a8d3e3a5355d28f87127639593715d9ba7ca4844d4561938534bf6195cfca4cbd7699)
(k 8 14 0x28e5865633d4628e754ccbc33e7e9b867d1e42df1be0cf550ea33d1c574cf2b4c86f916754ad9e61c444849d84ca3c9fadc9c23327adc749386193e37c9efe187274849bd76be5fc9351ca79fcac4ad4f435b8910999ea9a2642de9a7dbf94f2b16ea69334914f4accfb592b5b8cfa3c865e4fca3cdc524b5d467e51c61dacb797c75be28eadcfcb1cdc4c9872129e33d473a94548cbc16b3dab75d3e93256d872716e4593f538ae85f90a658e07bae9f44f54fb1aba53e7e8b29d9e25e9fa2cadadc5ba449f85fbfa6e6761cae229d))
(br 84
(k 8 12 0x1165892f53adc53c4437a1625e5f50576ad12f4768a53b7c504a3ac4bb97a22534fa0fa9d4449696220d375dcbd3251d2f6fb1c4ac29d332f1518eb7d1125e36911a2ab67ac3149486d64ad124851626e672d6754c9211499688b2f2a499643470832f29590cad621b46525a8912f44a428b0da24f51292bcc84ca995db5429e8bb594558e5622ca70f6256821d54f43518458cf471432ec75be29e8b045dae5e29eada2e8e752ecb592111369a7cae2250c9fcac2430b8e8534da90a56574f05d15495b4a428b08996a5e2a236a563adf6a898d156954443836cb4a7c9cde5452d0df272fd6c50e3a51d4f50e5a4d65f490f651893a566f36a555acf)
(k 8 12 0x67ab46a88b28d5ab1058d255a691512a3496a8a7a6f51524505776956a241d58e2a213f44d6ed25ac44da692d55da64256cf3489ba92bc9944def21949ba493532528a30a3d06321322c6993eaee92d558c8437c88b1d4a1622fe4feb7615da65aa264132bb638a337d9ea50bcdfcbcaa3375d831c6fa786f95b3d2a53cbcdfc51d8e545773758b5642790bb568ad588bb2c58e61a4429e220daa2cf56e29f5114f8cd147d1224668a8b569456f8544da11d9fb7e8b3d6192b4f41f6ba0fb47a495d5854926eb0a42a4d1d332f1331125edf6384481eec35d29e5054f8c9bc3da9e86a3256a89512334fa18fa61ab4909474b67e5265e5155150d4f08b2ba7d51d6e4e0da63d752195c448e9439688928b4997b7d9e9d)))
(br 108
(br 106
(k 8 12 0x4bd322a45669e5564a95698a72665616b26a2c4fe92ae9f495a8f250a7d2516a928e1a75d95a549585267e535da6617210a7d2437d84ea28e9722ebb3290b4ace251c8baecaccaca38a4c5d7695a255212e4fd840cb6127e535dc2cb080beadcfed7590de8fa7f615dcad332d05ad03512b60cb2540d844970eadd65321515864b472a31d126549610378f76b8f94d32bb858928e2972a4aea4a2046f4fa55a6284a6a54284584f295ae9f45092b17126b08aeb1a792bd59508aa991ae8369c6cb210da0f240abebb59020742af1cf1a2bebb614ac94aaa9a646ba28f5d4b45ad47c385fad8af05f1bf673f92aeec209695b9f97ed62be4abbaca665727)
(k 8 13 0x25c1763e910c7959a62572585c84575252be5611eb0d1c578af4789988cad8e2bc2be8683111a1a44888e657cad8669c9ca591d2463e47d0b0d352e232b96947264698c74fcbfd2e56b70a5d54a5d36571142e420953ea2e297170921c69a99638c0aba7d0b6995bcac06fa6a8ca68e2adadc9587b256b7adc44fa19f434462ed311956e3a2c35b97838932b705d5591f88a0c23cab126b89adbe08f44d46221cc5b1ed6e91151a5c76861c4671cc5351f418339c56f1195b0e4e9d))
(br 105
(br 144
(k 7 13 0x956aa4b2b1251255ae86cf0a96f88992aee4f5103c9134f528959e4b5ac429e56254bfa924a9bc4aa9e9ea96ac2c9da9650d4d958a592f53656b7444a5976df54873112a9256a593b2a54b24f4fa192711254d069ab70bb52d131109da97793c9132509b5d889112bba9891292bba5b7d4a1e48c9253cac4a48bb6f94b2ed2b538bca92754aaa5ab1f)
(br 150
(k 8 12 0xad24422c4963e85a5d5a2dc4952ead48ac45eee2286ada96ad9782feb8ad31f40ab5be9d1493a842d2e1ff2548ab56256cadc7c50c8fb7d5b494e9a423f4154453ea3496a925143a092556eb2a492488a8647ca1c9e4b511438fda55a041c9cdf24da44fa8c5450637eb62866fa8e924aca788fd24fa47dbf43b4ab53a05ba4b1f39976a5143a495992ab5228906aac51f41850c93d6ed2a2b7c2b68936b5576112d527b119587525e204829d1768585dd0ca0dfe3e8329ea083b8debb1131f6fd6c29f2f37ca0d0e3e85d255aa9)
(k 8 12 0x9285fadaec13743679515dc5c17c895695b24415b49292adc6687454e844d0c910953a92256d7656c9556da4c8a934554c7c44837eb6bb14392a255a589191690b7b4a267b61216466b74d444ada3e3cab25348b9bf436444596b6fd6e3345169b5888a25162b5118b89e84aab769a1a25bf514e8b12b31f42c52dbebb0893a97642ccf37d5a22c5db7c446d27d19e4e9162edbead2fd6c51a5e16e8b1f69a47c8f8a892686adaedbe2ee2247d0b1be97837a368abb56a0c9596215a9d33eb227456b3ed22b48eb554d19edfa8a555327)))
(k 8 12 0x16e9d1aa49496cbd32bb0bb4c85d8954c4eb6b12b175485da64aca464b0b1621255d8ea1ff611613caedaa58a665a2655d25b114e89d2d2d503ab3c9d4ac45532b23e08d97a6447d2f4653254b5576152d51322a4bb6a97f2d6d513b114964f470a5d7d3a12aa997a222c5aa2a43a89abb2c458d272a4bbbfa75331f95895a54a91755fe8e24f1f28e9fcaed699095a9532099a3e1426493a3e8f732bf2b3cc96172128ab4854d14c1da64e274a96785455a910a8ab52652c4aa6cea4b44895b6948512a912220cc9ac656527a5ab6d20ad37ac75b2934ba2a763edf))))))
(br 86
(br 134
(br 102
(br 133
(br 150
(k 8 11 0x2e35350c494936111f13f1324d0444d373faae4dd4751044d9682206a1d1c14a5b1ff0b7fa883792652dfec22fe6f14598a4c22ea2a5c4a646f837f527551965a2828e876b2aea2b7ea256c8fdfd1b2af43a0aa43e855a44e298aa21ec974e83d94a714c4c24ac698a751d6c28d3e45c67c94ae54d33651a65fe3e9bab7512c8930df4dd6d370df98a0c3085d1847d6fa9d521777f56c92cac2050649947370fe1aa53489374aeae10f5b51a9d1359)
(k 8 12 0x464c691953a8c14e618cd146368218da0893ac9c4282ace363254552a7488ab24cac8932fb4c69952464a9d6516a7a2c7c50e62505799592b5044fd43c6cc414f6ba1d163303089a8e6244dbe28e89112c6cc4a3a6e4dd33512ca34d374482ae894194737a8d664b2724a4dc9b977a1c94a927692a6f79a898527eada6433e6ea9a0937137a2d063208cabc8383cec1178d9f8c2dfc4fefeade368227edf5068b1f28a8b985516833726eba85d184559b48399e28f0a59a8836e149ba877544c96b31b))
(br 143
(br 141
(br 135
(k 7 11 0x264b28ada26f20cf89849b3eb765106adde553411562ec4caac6792644952c32f8a0a250628b2d32accb1a5e5520bb30e351341ad96518434cc3baa264b5912e2ed12113750caac68381928a1aac4db4c2793b31aa6c38389334c21cbe4db0e7e34c4493b2d08731aa69fb0c22444d66ea57f032516bc0d059f49)
(k 8 14 0x4c8899534167a6c49aac928892a682d3024cc319496b2112dfa49592ff415270226cd3132aba8850e4a26b25bcd44151bba26f341283190ab24c50d761bf4349849b7da61273f6197c1251283bf81be619fc64185be22587350e69863221d79184439251341add671a6d2c2113515489f999addd4c6d063218dad8df9fd0c5454a18621e838dada7ebb13283a741263be36b66fa4a5d93710692c1c4191e545995d4513bb1b5b61a26b24fc9fac4891a64fd0755dee92911260938cb7c3392e995588399e77618698d3bbd044b93f49824eb26d55b7c2a59e21c939fb0cbe15961c1d061be61b3cb28499877faccfe6e24c59682a914149c6422c6d3093a0be9dc38a1a4c28a75be2748ce36835913506d67d055219e6f986611640be419453a30c9336aa436a66b379ad89fb0c33d86b1b7e9345))
(k 8 13 0x5a545186464378a91b52613a5f40d253617c499b5560bf5b2ac54a6ea6564a78614dd24ace3569a5b4cb49762d2acaee562b630c9b22ed2df898a0aa46fa4b5917fad8bfd6cfe50525bd963a2d24ad9539789d13a69256a92c620ca79597689a1da5a72d2b6545692ae2606da1a64acc9576545590394acfe56522b4a24cf618678ac9b686c305f55969a582b26d4985f55cfc55d4c44a2eb6df091a8ab32569c9c29eb250d074c925044d053b435d850e933f0cf4fe8683aa5862649a94396da41569db48992a435a265b4109b9685f6b72d136558891865b69a1826cab30cb64b498989aa749aa4a891435493f4b4a1da513410dfad8911854e929432564dc1d520831432da9e6a4ad3ba0dfc50e835b2b72544d649284dc1c96c96a69d8c3d145589fd9559cdaa69ddd46fa8369a1d25a70f))
(br 103
(br 141
(br 84
(k 7 12 0x18737b2d1428f2d1be0da87619794dd16b61be5196509b36de587459bd6418651c1c9bada2637c21c9ba2946c39bd441a651a3cb29420ea5b1451c9b4aba1e6117ef29bad837eb6ab828e4579a2a4ca2b0c438611d536a39b856d26b5a8f651475189d0426e43a8d1e14556d8735838a315bc0c3e2656d651459bd8d4705f4c32dadc3d3749)
(k 8 12 0xa39bd449aaca02fa16b78d4949bcb4c20a39ad6c83957a1c940814fc951751cdea228296cac54687251a65180da49a0e365618651cd60f5b1473744d64a28a2cace215949d166e63535077256126614d9b71b4104ad36933083b89b36a4dbe61d16b7190b22828f89a0e24ca326b071564d52624d867712f30a8e51c922ca6ef656c22e4918192966b69b0a8e064b07ab90722e61cdcb2b0e595516f9358bd0e8a12d2bf25c081dcc240cb42c7032524d6c61a4b0715b596ea2835bc0c4e1f49))
(br 129
(k 7 12 0x41a936b1462dd6ca48dfad84b69209d96985128cd0455b7d074312db48a3a0d5ba09872b098b7ea2a0897d0496d443f946262df1ed2b3388f27da689b49315044be832b29e5ae827b548a1cc52f2d6a8943adcb693131494bc57cacd227451cfd2b8c84e96d1230c9313a7b2b69596d52a7)
(k 8 12 0x4b441c9c3d9765244daa6cb0f22e12fada9d078795b9392d09fad8a99b49f41c9c3d9761029b164204f65da2452536a9b2927092926922932d54a6eb70fa1b4c699172b32530e4e28ad349429d529312525f4169d6e1f2b15b2a53605b49d6c1fd529bb48a4decad9022b69d544d22b69b29e5b548a1d6d2b44da5a609fada2467d7badade56ec7490204c23aa6ec6a95189887ba8aa410636d0ea24bcdf0f743449354aca19ed53699394109b4b682a9135448ada2547989472ca26d3aa909d34eb689a0da44b64a494b2da454d6b506b72da18ada8e9d34cbdcb45acf76f97d261f13)))
(br 93
(k 8 13 0x11b43d2521eb496946e8292a0c5154181cdc2c3034c8999b88911252a65064b53f92cac464990834ae5ea1a2606a720649c4ed4f030939b512af23693cfe861872715e5167f1b1414486d4cc0e6f511578d96b9389946569978b4a5a92a2413a6f40a661e2f2992366d24e8195946636779b92d3fc4c9595163692cfc929124cc3c49dfe4b4fe1029987a0c9fa1e56487a0d2d5a5122d2a281b4bea2c6e82475873f8c9de562931b0abd06062b20db1da498d8c9bc0db59c6aae30d491861b683192668a5f8dcfc8ba4a49434e4b492c85a4612fa04526366d4cc3d3628cc31a696a9213b3b44c3c2dc618c89d4c8878c74344c0d4f5b)
(k 8 10 0x8b1aed6ad96146438da6561845905b49aa42d9364b5569905b20c8b5494662464995293b24ca309320e5a4e96c2965e44eae8b44c0c4c51993a262329b27e8c8a4c1c49cfd32ab8d89911995a268b14998aac1228b44a9e060694b94b1325b0327e08336b0e0e4953f1a61b58649547072cc6c58e2634ca1b0e4e0a3a1cb52781828e0f798da242acc39393181883d14ad96c83a444d9864fd566d8da66a2b1)))))
(br 105
(br 150
(br 84
(k 8 12 0x23c17eb71329ca7889853f0b69ada26831f10628c4496d4e4fcad92f28622dbf5bb4a263ec3049b7c9fd063e0df50e7f1fa494347ca1cc5064f51f52420777b4a246fa17315388fd0d1b27e5265f951364182dcfc4dc3d4f6b21e4485b9264dc3cb6b192f06f419ec5ba253b41089136499b63e0932fa261edfadaec54d438f818745aca750b95887a6c21e9b6f89b6197eb623647849aecbf1f11f56e1e9ba495b21e9b8989d16c50d5795abd4ecf)
(br 68
(br 72
(k 6 8 0x2922d28525e825664b1f03bc6c8dd248d8419b50a50e4f698fb0c2b25fad9251252f8ef498f85d11424c6fad9b49d4188b1dd4ebb)
(br 54
(k 8 11 0x4c46790b47ccf30d048f861d0d069296342e275105dcf492c2e5613f6fdfd258f93129ecf8992737c6fa4b1f0c208130b7d258faec2971b9586fb3e2637c546378d8fb0eb7591630615dd6d51a19772a2b142cb1897bda1ecf8985c68256e4b7b1255d95b6fc3e3f490899bdbe46d2b24e6fc4d6e11b50d2f41236adb7c8d90a938a9c6d5b6fb0e3e4aca48df2f9434ad0663c9d0dedf89b0d9e1862fd6c1434ed04adb7cbf1f0c38d88bad73d50656126df13ac3a1a0d7769)
(k 7 11 0x50d1329ea1d94a0c2c24961a0c7c44d4f50d9e53d4316f1398d4421eb78f91f29d7667d641c68222dbe22d86678830eea75dda44f8ee0decf41867d454e2dd3f23e9592b4194e89b3c43d6e61d6eb22168fcfc8789e9250f5b88fa2d875b0811def629eae44d1f87b3e9225ca7c9cdf12e50e9e22dbf1f30c95986cf1493b8ada931f2f823e378b9be814197753aeed29d)))
(k 8 14 0x13a6d0ea206a222275286c8d44da29ca8c4d5b4eb3c37eb637d253f8915395124a5386fc3eb66124a4fd4e47c57ada4495a4a5ad2537eb66d5dd6424b5b5d8adaeea225ca55888faec21f5b4d84dd6d0b24b3c44c1a5875b678b1ed63e859d416b8db0d174959e4957685d446788da5e8faecb33d04d9bd9e2362ee1f5b1812f771a0a2e10f5feb78192c7c1fcb1a5d9f132c88322619e8fab66140d367f23e8b23e0e31324b1f42ee2b1a5c92b1368a1c7c8fa5c618de15b4d9b44d9dcc226d02cf0da1418d8816fe3c44cdb6b679a53b49)))
(br 162
(br 84
(k 8 12 0x83a2cdf292a0846cbe936fc7c81a3ea70a49bd3641d064bd4e26c3d9165f065144279b54937a0c5fd0712b8dd6ef2237072373fa4a4c83a9e3ec30be1bc6fd253642c49a1f2b5383da5447d2b4997c4d51f4ae3677256a70a75261e5e495d6d498da6d86cf01be374137d3637c205be9ba48c322c4091b22c46e7ec337eb69b0f630c9fb7d265048d8936fde6b637e931f2f81be619b6f34d0dfa1897a1f794f65731418a4a043791a21f7940cc54ebb)
(k 8 14 0x539871f14ebb036cd6f20737924f51679a45388d97dbe20e7561a1617ca75d95b47c49e3e3158c64458752366563e6d618cf20f1b8b92f22e619bf1f3888b1771705f2de3e8384dcbc2fc7d9edf4092b12727edf8fadc4a90349e7a27edf49c8b8fb0c5392737e3e0d63b94e0bfd663edf2fcfd7645ca724e9ab7d9e8112728883b0c62b18c83d88537e0e11e2fd24db1f24e4bd2b49ed2a4b3cd29d041d871f28253aec2ee36938153c0d6dbf7f8fd46b2117a192f53aec2ee364d44eab22eecb3f6fc7e9216f1f0a7a6893896b6bb13f1be61c9e3e09222a04289ec5263e50493b7eb66d5da74a0a1630d278fac63291))
(br 168
(k 8 13 0x11346d3f14361c9e3e8924a6f90761a1647d2529d7629624f258d927a69be29b1b29b4b29b272829fb7d871f0559b63ebb44d6420f0f46e6a494878bbd95bf1f9fd242ca811bf0f8f89a935b59b49ab7d178d9110db3524ecf276237079ad24d22269dc6cad8b748856d135b9bcdf0fe106bb36b0e3611b4ed876f37ca18a79daee1f1f05d98683a185bb7c41b0e3e22cdf0ae3788b47b0e272744a74938df8d9035388b2b68dd04a711b4a82fa4eb6df8f837c6c1bcaf8d9b4a714b56ed2089ad9dc83938890ee938d89b4ec9da7f1b87c7d860934ac6c878958da6ca724e44cf62870f4d828eb73547d1326e36c36784f10f46eb69b0a62870f0dfc3cfe924188dd0454c93a4cbedfadc7c476062253187a9d76a9)
(k 8 13 0x2dc0c2875b9387d37c3a85f0be9b20cdac38da7453eb69387b50d2b2835b8795b1bcdf8d856cbe8b26c56d072713f4d94d95c3c4a85f0be9b04943cde834e8930922da0d131b61c7c418839588ec0d4e22450cbe53e1d2f8f91f21e14137e7e879b4de9b10a3686d3789e8313a09d9fc6d861270fa089b47dbe5f13f8184c5025f87a9eb6bb1130c33b91e53cae0644e4e2267b09d16d4f2b2ec978959592b534a4d0e3e24cdfada6e1e23e30d2badcd41be5f36cf49595f8f8a19b48fc3d2a30eb689d0483a3e8e89b89d2636cf))))
(br 97
(br 111
(br 103
(k 8 12 0x2b69b2d646e9269113aca828909549895b5815b899b6828996a1411b3091b26cd3454a89b23f1b1a456d3644c8d8b3a1e9bb5d24d22366f44cb4da9d12d89887a1c775d86354c932a256d43506d221f412f887d45692868fa6e5f49c4c54450d5b9ad050e56d27071512a2390765255b24d050e26a8fda49b9438fd1526778d9695448fcfc87cb4a890f96c4cb4abe1dc11d373fa56c62caa8d0c2cb41438ff4987c6d36a9)
(k 8 13 0xa1c6d13b49b454a821ac1be267fa888d91b49d4145c4ed289019527458dc1c368910779fd166e24443d0654487a0d1210e42d150f2faa44191b23745127b4cb6b66da1aeca1a4e2542d9765f9f9434d4bfcf5412c7498d90728289143a491b839414491b3fa1ea90938d927087358ef3f11e137228ba6341895292253bc6d1291a882f8a9ad887215773f17656e0e36a7456d37ac9595249b093bf8bfa4d0a63449dfd3a5f9f94115b5fcee91153bfaa45052650d5b9a89517c1166f4d9c4a1aa683aca760f1ba2887943b49592a41524fcdb8dade64a1943ccda4722e222c6dc6d6cad96ba195b46cb5a2e2769a0a265b1f))
(br 129
(k 7 10 0x33e922274144a8c25e3b4d92b44aec0898994ecf5189b94e895da1426ebba8a44504add853227f3d56e9214f494648c9775b14ecfa283d8da992b68988898d4e89a8a74536a25341b622516933f4d93128b3f27ea8d34b4cbd4e27f5b27e96aa3370a8cfe6e2d22fc6eb69b27e958ada573f8896997a9d7656c9591196927536a2257698dc4c4bcf625f4595a9d9ea9)
(k 8 12 0x2752b0911fd06274bf1f05067f19a289bd151f5444dc125071fa8a252277169a193623e8941857a3e834884d9064fd2349a2811face36b609d8f9670df6f47e8683b4a265a6d28a2f34528369a483fd44545595267e67d166e04aed35b37cfc28b3fad8c5b223fd166ecf4d8124518fda41655ae933f4d95b27e5e50b59958bccac9fdfe3f452f89ba2456ea2910144db79a6d148f86d3d95b15f430931f44da506a92369592d28aa94ac49444a0c439061452ecc54ea9a1d44a4a4a27450ea2832b250ea32515627ea1d153a50e5b49368565454eda410f59524be5a54f3f0f64990e505060bf3fa4c6ca8a92419512d2a2a754f4d54c7d770f)))
(br 103
(k 8 13 0x26c9592b53c0c20ca781855e6f1b4aeb2106bb44889d249584ae9e8381abc56d378d887c7c605638da6e9240c959595063f1b44aec24c89ac88da16494f489a4b7cdb2d06145d361170c3190de814d88911249c5cef1b5d8959466f256a8851d0fa1d265b4110b51a9e06034892634dc6c539274b5064dc2c8f86324c40a6c318a112526778daedbe9d14529b699592d0de50e2e0b198c1bec693a2cddbf1b4d92d14549c6c29263a194356d5349b7c12c4997c5156350cde8745e3646e0656ca98b4a1ea2a1e87492c62fcddbe7721e051499bc87b7c0a293378936f97c6f849b7cbe54e3e21edf17e87492ae036a4ca26f45c58cc649b7e8b378da6d76a9)
(k 8 14 0x44b7c912a49291b9f8328f6811b53243d270ef1b2064dd1f8d9b51243d3f5244082c984f64ba64287692288b2e8a0c0e92890c2a48565492fc7c2635bb4a6d32244adcac9f8acc6eb71f26223759ad92bb4a0d126d96897a6c4dc6c2b7412f9068783feb74181cac23ea79f91f8784193f9b9fcba94136d6e3626ca0cde07512869584194f6f47ca0c3c29317504df3b9170db4137d0653a26b62b653c3ca0c0e7e98cb552bb)))))
(br 105
(br 84
(br 141
(k 8 13 0x1dde51f05f47e675126a5a4c316e54587418fa240890eb7949d065609b1dde40932fa16d2899ab3c20caca4d8630c30e569d12b2fb3e8a26a4ad3f8fa4ca3af6c796a8b89b23e56cf296ada8e5fe2e9f8932bc4fcbe57adc37906c395a76d250d3f1176798f20c958fdc430ece4fe3f7fa88ada26cf26645ed220c7d20af29d9ccf4024a0d871f44899169545454dad4ad85943ece66ca2e3e865455960413f1e1df0e4f5be1b465bcd163ec349854cbe9b15f3305f1133e8be7799adc4995b54d069e9458fb0d3a24c2d51f1306fa18378a9e1ca2e3e6b4312b2f8ef1f49b0c2f8f6af05e5512d95b2fa7281126b59bdbe15c7707d47eb661e864aeae6f61a6d9f49)
(k 8 13 0x13a42e8b1d09b67a17170a72630b8e893145ad94e5b0932f9868b14e5253a9b8fcfc26b13459361372f1534dcd4499372b6789b1373f05669ea74d51614929d8bbcd153f4dd4cb18a0d4ed227430d3a20c6197d261375b1864daff5353de68b2b8fc3c15e3b20c5a9825f4985f2bd0b1822d4be8b538cf16e22ca4d6c0730fbccad86930a4c7cea1d7160eb494c442917791c88fde50b0ee4196c8b9ea9c28d9e20c52e2e16e3e5f499792630b0be8b53a068a2243db3c17c7b8f85f06f47cbf4595a4c33506107318585562e15f45959bcb616516a76a822e3e937f91722e95d0c9c9f44a8b4cad4f1f09cc3e5629e2e1ec2a74f45a56a72c64d58617dab5b8f89ccd627552561860ed5f2b23911117352566f0b6458f6b72fa43f4a0b6a7abb34fa29c931ec419a5ada2cb4845b0e8b2b8fd253b33))
(br 139
(k 8 13 0x4ecf454d1662d4b2b3534dc7c8f8a4d16630b10b2928b4e95352cbcaaa98c2d03391396192225c4a916a76094925c8b66837d634994ec114ba48bbd2672b5334678669ac41b3d5e1bec10a5abd63a4ad526272c1272b509657a154f4540845ad4292a745b35aa14b44d4452cc144da53913989902113694ad54458da408aad152b1919a226cd458d62ef398594516f59d1308e35ddd0339a58bbd14a2b3463d7767ce657494eccc5c6a25453992849b04608c1bcd44286c144da42c903399e93318fa8b3c9d037d39a2a4ece37c0d68157b3e86b52661029b67b36931b)
(k 8 11 0x31aa88498ff1b9eb044f6368913346d6a43cc0c6d3a16799c6c4893b1fa2d245450a5253a13b1b1515591b4ec7d6a00c2c3b7d561e8da751369045861a2f029d998c328e17c93126c3adb7c24cabb3f1a24e7a23cacc7c4989361d9d3b818d837e8e30c2f93656d86df8fc6c5b6ce244329bec12b6b3a771b33a2c64c0981131ac8b1a4b34c089d514bbd4e730f18256549669590392759b49a2c7e660a4c6d6b6927aa48a497e662755942d152b2b)))
(br 111
(br 97
(k 8 14 0x11b274a8a8b59049c6d6a47d1b4ed241ae6647cadab38d8d856d438dc7c50d674e98333a2c6426d9e8f843cbe08b9dd242fcfd371f4e94305fa89131f09b4e899d448fda53949cf4678cf47cea16b512ff699ecd42878f0de1dd9c20c49b4aa256553a2c7d2621c43ea6830b4a8a8b87c7c16737d6d4512cf53a2a63194356c2e97f9ad4cbe124ee2df431da1c3ba4c1249d438433ba6d9f498daa44392623e9d4d82d29d45c7e7650d3b9c81dd27372a29d4ee660ee930ad9274514356ed29c9b53b3d10e525062d3430bea909cac65b71b8fa19dd27330aca6b4312d1e12256cb6774d850cbea9135ad85b71b8f26b87a19367749b3e3717)
(k 8 11 0x42d1b54a4c4e4b4cf5518d90b518a398d364e49c95627ca94dc6e6a08f275264dce418ea64e89d13b3951c2c28a54a72afa18cbb1f4349c6e2ecf1139ca7e4e49e93950d9f1b14b7fa373319e9ea671711b4f89895747abe2f0b49892a3333083a1cd556c11352c64e62e54e6a63679491339aac4cf558276724d636cf22e09d8bce59e13b1799a8e262869994719262a922646c566a7392db4544d3651492ce49d51c5e16cd))
(br 135
(k 8 15 0x47d2519a2a4668cdac8afde6732567cd44a8a35a89b5491f16d51ccc2b6b7ac73351aa59b4911b67855ccc5191651cacccd56c10929395ac6c46e4a5ad442db7759d57334f8b6c6d52cf9ac4c01866a44da45385f3082f2a70be61c0965175909d1650e4c4a9d542b6932f8b3a4d0f7945ce666ab6085a94e2745dc86899fe66ab6691b236c123657a6c9c89d6686744d82ab67cac30702293532aaa9ac49d9c8c18f885061a4ad46065608bb7a7512c14a81dcacc5a56a747c19c3dabe56cf282515699a8b5516925e42fd44895263e2f341169516f3350762df532c6b7e3e865ad1f958932f9374967c6c2a73b1172b8f84185b53a273528a9ccae665445a44188e1ec8b50d166b330b71fa4a7552c3)
(k 8 13 0x92a3c5aa562674311f1757a4c4653952cd65bd390618c8aca32614e53e54b3e6a4f5431392be7b798ba8c1648f2db1fac93d9c8cf1395ad0c12c59e6a9eccd25308b391c8f1071f45d653eab11fac82ccf67233c42a248f824f1b1f42c652a564678931b4599ece62e5142a6afbccd45a5162d3412a34549c7c0be87214752266acf13f3793a21c9314743678838fcf552c322e54830f1acfac9170a34d62f7911215144a8c52d5b4dd471767d645192b14b2b35351c5d9e45c95a2f712ce1866d1fea3bccd56339929331565195b55c3ea8d9e33c9d0f6abaae67358c8ab1466f1425d687351871f01332faae565945855e4a07d2fa2e66ab0faa34fac4898a28b7174d80b6470b65f2863b4397947d36a96189ca6c26e73630f64795e0b37928e9cd0e6a9f151137799c8872b717286c39a8b7a1e66a951b3e92cd)))))
(br 105
(br 134
(k 7 11 0x858bdc7c2b37b8fd0c16f1f48d2d0baa854d0d0b8e8cd0b74e8a59c5622754bbcb650b15f5dd6e274cd2a5871f95c849fa4a5ad352d6d9978c38f8978a990b3c4765ed90a961c7e863355b0a6b0ccdb48c0d7d434fe4233426cbfd4ef2a9a2c7c60559a6b66570f)
(br 74
(br 135
(k 7 11 0x1ab5b4c44e933491521cc8f2ae9a454fa116a95253b352ba5153618ba3d75563655909b2ad8660d5451ed749a9c84428a4ac26a9f440a75b211f4928b55ad8ae981acd54aed2531998a9d65930fb812e6afcc439953498f9455842ac9d99d649f96ba2cc62b2b)
(k 8 11 0x9d8cb04a90d55f4a1d7632a4c84464525aaa90c18c85b54a766625e99c5e2a3541648d6aaa4409aac123254a76435523e1aa7d23292d1c6aa9a3e93b55998aea9aa48d592d1c1526ad74ba3e8c14ed5642911316a82d697178a84c95298a934b2630b90c749886bc798b50c44e8eabd5531679554c5259f8d913d4eda41592fe7e962b33d534d527553458f8d52968f1566a8a3d2d1f8b10b51d1e64d5d4ce862654d3563f4923e2770228f2519e8fcce96524d9ae88f0bb45274275825bb555355033d566acce963543d54cc6424fca9aef331b2166678b0d9478c12d447916d9c58cfd2c6ce1e3f610b2b49b21655236459ac81fd1227a5b4cb0422e7aa6b66c35505f4e2b513360a24962d53f13f55ccd452ccc62b2b))
(br 84
(k 6 8 0x1176f22a2d673531212233920ea73108f668b74e9aa35499a0c33d1f6a860b562b2b9e93348419b336aa0c22b2b6ac3e6289)
(k 8 13 0x90a446aad41229cd4e7e9b1aa4e56b0b27299cac13398cac476630b609392924c6727d5a89d182043d0f7d12cc24e4b27d5acc4304b74ec6642811aa2631d0819e90b98ce56a2a699c7c27a3559b33aaa3a232819c965824e53108fd1e3298b0451d56038c659a3ed1daab11398caaa2455607d8ca634703eb3563556accc16b1d98848a8ed592d2c1cce208ca634738b34a39f5aa1f46a94743cfb255a848913251063349d9c8a791fbba746ab368f1960d4e4211ea513966b046a8ab354b2304b54783350ac11566aac45249ece4b2b5989c43653a16479096d95286690aab1b2d558921243494e42cb648a8711132ca3e733d2d29c8ab3562a3c94b1ab2115357efb392ccc56a7d19a44c8f92d3a335624842762b3d1334859b3160a26568b))))
(br 97
(k 8 10 0x9d93b8b92227f3b8e93147c99abe569513a4cc13b3339cad2b210959ce664ac3d93b4ae63151420e72b98ccd52cd0a95192b2555e2f6b5c35394ec4acae7e153550a154ce4336a61429557cae66d91159d8ac8e64793b15959822aa9d15e15f533995d4ecac5ae422a31f9d8b4a149d2bc7395c35b24d52b0669ce564ad31524734ad142d8f65084d6668f9ee929d23e546f64d85ae7f1f11a54e3f519d84fce71f95c35530f)
(br 133
(k 8 13 0x4cc7d45cc445aa4df1469584ad17339890d14a435525896b216fb3c4c63a50e3223c4ad1e9546430f539589c8d99cd3f539f93f8ecc62a4e44ad0c429516ac7428e869d90b044ce325491d868a296b314cc0c10b2d599cc5172b02ca8d3398c5c2573305d45a6651cfe62a98a89f146a915210ab1305128b11745354ab1390592258359458aca2d566ac94182ab4f80e6dfa3dcc5b5559fd4c163556a8a3a737928e9cadb310a7b556355a9ccd171914b4595f5ae7e07520ea68b57c3642cd)
(k 7 11 0x99c3cd50b4943ac9ce1e292accfc0faaccfe667f43d3e47d534fc566623fd3f0b290cc4fa50ccd16cd1594953e0cd4fcccfe15966a7e1e0b190812c735999b348785e6b33343cb32510a4ea2516c1045c550f5a84db7c4e49cc55464e5be25681354a32ae1eb56788790f55a7c286a24daa46f92b8aa668b6682754623d171737c8ba57332620ab98cce571509d95c3d8313))))))))))))

/-- Zero-based cells; `true` is red. -/
def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp

private lemma redAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 0) :
    Fact 238 (cells c) true 0 (Nat.shiftLeft 1 p) := single_fact (decide_eq_true h)
private lemma blueAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 1) :
    Fact 238 (cells c) false 0 (Nat.shiftLeft 1 p) :=
  single_fact (decide_eq_false (by rw [h]; decide))

private theorem one_case {q : ℕ} (hq : q < 119) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B))
    {c : ℕ → Fin 2} (hA : Fact 238 (cells c) true 0 A) (hB : Fact 238 (cells c) false 0 B)
    (hs : ∀ z : ℕ, q + 1 < z → z ≤ 119 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal (q + 1) 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega]
      by_cases hx : x + 1 ≤ 119
      · rw [hs (x + 1) (by omega) hx]
      · have h := hs (239 - (x + 1)) (by omega) (by omega)
        rw [show 239 - (239 - (x + 1)) = x + 1 by omega] at h
        rw [h]
  exact hcl _ hn hA hB

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 116 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  · exact one_case (q := 115) (c := c) (by decide) closed0
      (fact_or (fact_or (redAt (p := 115) hr) (redAt (p := 130) (hq (131, 0) (by decide)))) (redAt (p := 112) (hq (113, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 122) hb) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 123) (hq (124, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 124) (hq (125, 1) (by decide)))) (blueAt (p := 126) (hq (127, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 98) (hq (99, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3.result
