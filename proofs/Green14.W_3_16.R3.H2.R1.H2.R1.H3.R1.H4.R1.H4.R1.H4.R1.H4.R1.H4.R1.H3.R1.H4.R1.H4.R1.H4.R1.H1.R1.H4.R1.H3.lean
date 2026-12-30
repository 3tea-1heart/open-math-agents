import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @ordinarybob. Symmetry-folding Central238 SIMD verifier adapted from
-- @bigdegenenergy / @GusEllerm / @wholien / Michael Siebert.

/-! Refutation of OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 (slice p = 117) for Van der Waerden W(3, 16)
on N = 238 via reflection-folding multi-lane unit propagation and lane splitting. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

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
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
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
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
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
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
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
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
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
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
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
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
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
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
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
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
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
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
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
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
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
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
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
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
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
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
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
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

set_option maxHeartbeats 0 in
private theorem p1_0 : ClosedState 117 238 (0x1000000300080000000000000000000000000, 0x8400243a108400000000000000000000000) :=
  (br 84 (br 98 (br 106 (k 6 15 0x11b9ea45454ad8d1bc792bd3f4644d5349d1961968b2165ea1a765594632e4624d2350caf53a3f0f1655246d4ec8b48d4d4889a5793a23e57a9e1f0b) (k 7 18 0x9ea4a8f936429163794e298e6a9a86516470f23e7542cfd13618d2342cc312597a470123f477e89a5b53a53e8aaa84ec3d2342c753f48fa0a2a202a0a4a7fa8e43d01a49dd272024da667eaca931feafa6a948585fc055d5152f42d1b1f6b6a023ca9547504daaa95e0cb91b3a57c051956d774cd2f49c5fc2d55a693b9e8b21374ec85495311ea45415554d4bceb35)) (br 106 (br 133 (k 6 18 0x5348d50916a4a2a398da8892a912740e90a8da864c92a3da631d4650f23aaf2468ea326ca3c9b16e4d986bb1225da4f1f) (br 135 (k 7 16 0x8b1bd1d5848547d4b4ed2326416e631cc935ad164f9765950c731b53f46c9d4c51f929322de46cb28c22e3a8c91a8fa549589e93ab5c94050b44d88a767f9468ea46a10e6359264591a0cc8b50d6b4c49591a324656b445434fc9d1dc7b32d5e51a3ea7) (br 136 (k 7 18 0x7727d2b57c948b3fd3334cc316e6d29d5546c50d4746cafa79fe8fa5632cbb99943434cd675959b52cd33fd2b524b792a820a3975969117c59135452ed8653cf437a7416f47a0923999fe938499164b94248a2a93b2c87618aec6cb4c8d2726c9f5392b1d) (k 6 22 0x4ac7557c95295310bcd85234ce6ea086c95ea723c0f72758d865b8caa0afe8da8ebcabecb9e8a12445d1b59635946b0a365292e3cb0c874cc8f95c754f4651f26c1471d4ce6e439365b986bb)))) (br 126 (br 142 (k 7 21 0x13751d3f5355d2ecc309361543585f64c9366b94ea3a9a9f9fe858c661abd41126b0956d4a25f68d91e4f8e651a665da46a39ae9fa4ea09873b05291aca42a36a39fe93a7e6186193413995312249546936a097ecb) (br 160 (k 4 13 0x25e85afcb724d3b2bcbb5b55529ccb104d7) (br 166 (k 5 12 0xff2bd471d49349d3548c2356e999764f9473b2fc194ff46b2c9db5d55) (br 154 (k 7 18 0x10b47ca7abd2346ccb24aca8529d8c3195024c88d9af6955662b0a1432cff495472ad2f47cee298ea0f5124a91e8d08d0454951aa714e9b23c89489ae5faaa4110a8aaba9286a7f23cfb4dd4329d1f494af15e974c49157602a38ca51d3eb997a7e85a024f9f6a1aa6105726b9164a96e20292add4328d4735e76195265bd76594d757986a5) (k 5 13 0xbb3ed491e53f46c8b126af2dcc32e41bd7e479869f9365cbfc9da665cc2c4da8e999768c98723))))) (br 138 (br 78 (k 7 17 0x25665ac24dd352329cfb47c5952f23caaaa976115333ed654bc9522d724f869a66bf1748b26c75114fb23c9f52c442fe1e57a665dae24793f0b4c44c90a379424a94e919369e8995b4b6ccd2329d3d889318584b5b9764692a3acdca52fc9b4453d13d9b92abfacf3b4cd234adf71d) (br 158 (k 0 0 0x0) (br 82 (k 7 17 0x25695578e71127d3334c8f42cc3034755c93e4c91e69a16619274acbb35d2f4050f5f8f257d34fb26c619364982896e3ccbd235b49f3ecbf42c5fb0ec61d5a66d026afeca4a9ae4d9a64acfb8882e9ae770fd16499b23ed2b2150b27d5e4449727d871d12f5c95e4aa32859228d) (k 7 17 0x3ed01116879f69da16498e699a562ecd743d2b368f2bac447509ba1a7639a65231e47529cbb87a66579223c92e2acdc7359c9b4cd857da16574fb4ce564464f1d2e42bccb42d274cca18e9723aa3e8ca568d)))) (br 82 (br 146 (k 7 17 0x18d0f29aa08ea4e932bf28c51aec8d22c99adcc31264eabc2e547134bf2bc9522571153c4b2f652361e9d89597f4d4d527809a68fcbc61a56af4ccd322d126b9724793616ed930c9734cda9f8ea5056527c8b134c32be9a5f85fc3cbb58caf4fd2b34c8b12eb927c9317e5da6c9923d3b11) (k 7 18 0x2bc5793a97aaaa29fe8dccc9f25caf2649bad9165752a576da47acb110bb56d474492a4d97eb2c3c25c872544d1dd2b586222dc7759d237fada9d85fd6d615953b21e1e28621a5669abd3b23e6efb42c5797e1ac5d96e3ba249746c8523cbf7d9366cc041dcfb4fca34ecff9ba4e85ada1353742d015f92ec3)) (k 7 18 0x1765a565093647976fb4ccff42c5397e2cb0f4ac5053f49eab11614a1c2cca7f90f444ff48c931cd0a9910a559421087a8d1f62987e5f1949722c991dc7127d7e50a5626d7617eff3ee6e071215839ea863ba4e3da471128531539d41cd1b0e28926d2b585234cd274fd473fd0b2ea6295)))))) (br 79 (br 106 (k 5 10 0x15f1f1fe6a4ea5629caf275a64d92993c4455a329394f0f) (br 102 (br 97 (k 6 15 0x2b6a7c9c8334d2d1dd1b4949e8ef111fd190a546d6b8090e2fa7e4290653c8549d4e88c2ca4a7649a4a8cbf488bd4519a62f8ee3f8d34b52580aaa7aa332b) (k 7 19 0x8fa36aa8be85a62994f49d255010632964e45a3a859327ea5a4b49d244a1494993d519296a6539060e531195552569d22d6b20c9b92a6a528a52849d53933114751923e7abf432a4a3ac05a60a79a92e8e992a0a770b2954946d2b3d525b1afc29ca14ad275049d2647f1ae93c8e22c1aa648dfa326021423f93a3292e458f68348c9585ae49a9fa58ca34ed1d56c934ad2d23d01b3a464d68e48d2ebb)) (br 100 (k 7 17 0x404fb5b451a44cb525254752317245616238fe7d8559968b264fb48d1d7e9a64465a4464a9d1fa4d847d324bbf50f23d2d1fb2556d2b504fb5ca344d49d49d0b34e2a46a5a950bb2fd535250f4ac7f26e4a4962269a5291a3a3b99c8f26c8b21c851cd532bc8348c6b46cd37da16a5) (br 92 (k 7 17 0x15f29d1f494954049e8fb26d2729d4a4aada4cc54a4c9d4126d4d51e46aea4a23d869eac711047d251d4db1148d4a9e93d7acd453a6a98c2d1b4b451cc342c8f574a74c51a132b1ae28d8eeae98653a4aa3a366a7a845c7d4923f0b29c9dc8c97bd54afd) (k 6 15 0x12926d1f23b0f49d354642ee2a5094e950737a9264aa468ca169d494d71dc6322cba5193a8da028ea164951549d015b51124e80a9d1b1eb1d42d864d8893d50143ca14649b28d2342d1d1ad76a5))))) (br 74 (br 142 (br 87 (k 4 11 0x129264833fd2b4444d29c9b27453c2cd3) (k 7 31 0x3ed0f51cff4fc8f4ed0b34c1e52925e1e9b91e4ddfe91a4e99a7ea3a163ec7da478524e85a469b8a84cb1251af294a972d7fcdc9bc8d394c491cfd2f26cd751c4ec3d2750cfd32e9fa4e99ced0b145586864993ab2c459a1acab18ca334d2926d015554a444a74b4ff1e53342daa4dc77508a7444a523d297aadd2b0999584dcaccb7fa628aa16879ea809fa2751143c45596888634da56c93d5f6bb)) (br 126 (k 6 21 0xa72bd3b20cab26eba2de922ad9aba9713b9a69191251a44aece49320c9b4054ac51a4bb2648d4b4f52165b82bd5f5752380dc52d25e8da2a85a64a9ad2ae9a6b092e24a95726594e7acd519) (br 106 (br 133 (k 5 12 0x314af47cbb2641596e42942cdd4b2a93a9e47949214c5989068c99a5d9b29d14e8d) (k 7 19 0x24d4b1f26d554652b1194e535928672454553abc993349a93291a66a3aed272725dadc41a7ea5c9499cd5751e52d3fca31029b1fd235d88dc948b5254b4fcff4acc6498fe4d974a312b929269d5794e13a45996bea8696977234bd334d5255556e28acd93c442ca4ea22b757d2b31529ae91a2bd1148d292354e4c97654c274cd3668662a4e8cacb2f47c2d6b8a8f5da1a4ea2c464b0f)) (br 122 (k 6 17 0xb925f354a50f27434a7e4e8f653e5e3dd0c8f24d4729ca32932927e49a969da5e45a864d9f7235ba5601d154d2b6a7579514754d4af92222932b38ea5ba8f655c95d175274fc751e54a57c452d) (br 98 (br 148 (k 7 19 0x19626aaaa4a028b4d4591c4811fc9334d1b0d37da3645abc3027713548946a9862248e2499a68dd749b5290a6d16d9aa34204baa3a742263eaa90a9b92653a5699a1ecd0a72dc8d335332254740916aa9932d) (k 7 19 0x30a8fc3d3346c9b4653912e578fe4d9a6810ee44a45552e50b48c7915d47c856752d32e5e5ca8ab18b1a4a53ac258e9e99c7c9b4648dd55fe8a87a27674fb2e5755145d1b5555c446d75612960209153956809364197251c7c3396e5394648abd554cc8585cd52b2741a70b2e4ee65a367f9333fcfb2dcda5184ba94cb2dcff28d1a42855bfc8f4552342d3a0977fa86ab2dd354ae5ac9)) (br 138 (br 78 (k 6 21 0x3ba6d3b35cd3a7a524b9ae49aaa3ca8e93a6e4091153e5e52646b72869da4694a5ebb2fb31088a6d71a7c2c7da632b05b6fab2a8f1154ca4a1e93c2d23649473aae4a12bca7) (k 7 15 0xa63fd3c9b32cd347d2b26a8c9a680a16d909913279495191c54a4887725c931956e51942192a55847b1769919c771bd36bea6a8b2ec7f24622a99a75d5c8ea6d29c4a55e08b354955d43d723aa5618545a649326d2b25d1f28d928d)) (br 87 (k 0 0 0x0) (br 101 (k 0 0 0x0) (br 102 (br 154 (k 6 14 0x11b46404da7aaaab225336485f5d90e93c2cb729cb2a4a7d87da647525c9b49cd95c807b252735d615b9439f926fb5bd294ed6147d0b35d7635d4e23e774b68f11) (k 7 22 0x13f3252328e163f97293a8e3896e0eb4351e229b9fe99404859ae8f9424d972918c92de2238a2c53d37b2a76c4a465955b4ee228fbec4ca223891285a62a74ac85b4c34c9b1169ba5e3b936b72ca37ae437936a1a9ca14acbb809f6655655b56150d4551ca788cb452a1e51a66a3ada93a8695869ca55bd75275149b4ad2d09fc3d673ec6f52d475b9476588a3669c9519)) (k 5 15 0x15d225754fc552ae228db64c949d1934cb74048d)))))))))) (br 69 (br 98 (br 106 (k 6 12 0x9124d5e5b93a429563d54eb0cf4a6cc5452952b91807522a295641cf52b94c3caa90a14f3f4bd4f57a4e9dc2d2d) (br 133 (k 7 16 0xa1bf5555153d19280aaa87ca4bf50453a04b91fac921ca343c9d0a7a9cc328e7a43a36ca2ea868549c1dcb74054d55972488835291a8790e51a4f3b0394d846a6b6711a973f556939275190e2450a9aa1e41aba4ea928ca82a2a628106750ca320d195066a8d539415ad195fc8746c174f2339224797277134a352c7c52a36174fd1021fa0c6b1dcc31ed2e5b94643846a0d5f53d4eaf) (br 154 (k 7 30 0xa58ccbd4558d294eca795e2ea3f15032e468fd3d39b282e50a3f89b4f57d3950d3149c8391ab69da34a524c42c7c7b30caf2fedabaa8aaa965013947892ac4b1fe9f235d5613247556d3b4dd554bc51d1446ae4c39685cada269865592698c8caf2953ba6877aec041b5559794ef5) (br 148 (k 7 23 0x65b24a7555394ac4dc4d21cbf1b4cd4894f29d1f5753750d1a11b232fe9a38992aa8ba93a56a28ee49a5e57ab68da3e41ad6539364bd954530d554ac379374d2354b013d43d4579364292f4f2ac837da8a5564e978f595c549b94e5fa564d95e428aa8f9964185ba4546524a38aad62c75d5acbf2153d32ca349ca747d415368a4ae470f) (br 160 (k 5 11 0xae94a3aa9ab2992a2850d2b3ca4f3d516470f4b464bf51f) (br 100 (k 7 19 0x26c8396a7643a5649a9252947014dd274cd6f4f40391b1551446c3c1749d2344ad854c6ba5597e92c555b59523878b2a9a9fb0ab0a36028d81cd2e44ac69da6e919565fc6d255c5154e54d7e8c0a3e5f8dad4a92408aad0a8a92b13015765b2f) (k 7 14 0x3b9225c9123593641bf5255844da929f8f2b0c3d55514585fa87a8b2316587a3266a7298a2a959061469899a5ccb49343d154ae4693880ade9ea1a566190687ced2724c61977585279da321e50f46525b2a92479032f26d4b4d))))))) (br 106 (br 97 (k 6 21 0x5290a488528f49d49127958ff111645f2351b455431dc712bcab07aaac2cf508aa529cacb2f23d373fc6750a0c8ea36889064b9eacb) (br 87 (k 6 17 0x4754f174851e48d0454d98e90ab594f434f61e2bab590e3bc3d4f4a51ba1974a788a3220d63475fe146a753e16a1115a19468c90a4693696a9e85a6493) (k 7 25 0x16ca71dc8f496227fa6e6ba6234d234dd5585a3aa0abe91a4a989fe96a6e8c9b2409eaa70488b653c2cffaaac69192e25d27174698e9ea9b15588a4aa9a629ba2a8c92ecb11116d9749cf548ccb204a3538ee9daee4b8df0f07716ccb87b5d3a3581654e39aee37ac250cef0f3346542c9b468f20eea726c488ce7aa1e651e54ab7))) (br 102 (br 97 (k 6 16 0x11193a36bf48c93a3d3717cf52148712795a028ea6e489ea8ca8493a347720c26a3695a4ea488323d278083ba6a8ee656588889858917ea941353f5553fd7e80d9ca585a461b8ae8d9014b91aab) (br 92 (br 128 (k 4 10 0x25d274dd1fb2936b5a6e939268529d7d28491) (k 7 23 0x1d4c95052b00525cc94de6a6b84c9224991b2f48ca7195fa4da871b285453d54d50cfb1ec730f5230d52d5347546ca749c6b1952548872349654f49347d355146d1d47348c6b10a4d8da9746d276484fe6b1f2f3271fcb76b897bd54d49d2595c44a2ad646a726c9faaa888a366c9069cafc9b3b8ae2221a8dac920c654b942939112854525d39555274c54e26450ec69ccd54549e3f0b)) (br 91 (k 7 19 0x12349cbf26a48932968d924ca72366e528d94b48f918659fa4eff4c4d726d4327648a524bd1a93a926c8084d293aaa92a3a6ca3ca4a9c7735c9b52c044e6764da5a93a6e7e9af1911af50a79f67fc953a918da3ec8f488e250d2349e3a26d4a1fe913ed4e295431aca329d5f24daf1126a3293a202a559d414a4992751d226aa9a88abeaba1da32a0a52b69029ca02bf6ca4e1c49d596224f54f0b) (br 70 (k 0 0 0x0) (br 95 (k 7 24 0x474ff1cd3923a418e64788ea32fb1fc6320cce8f9fe9ca03670fd8f8c64ea3280b5cb1a167eaaa80aa6a1a568ed154d4a53d4d47b54d393f51942d015551d4c64e1fa371ed199b9ea8d893a3ab2a36958ca428c71140519275aea321c970ea0a288a92753d52949487489123da9c216939960248a86aaa369ca56999fe1c90a8e9327da32929ea4ac7f24ea1d3d3326cd35950b47622a1) (k 4 7 0x69d3c774f4850fd8d93ad73ed0b)))))) (br 100 (br 82 (k 7 17 0x16153c9d23a6ba243fd1f48cee6ba0d155752f88a027da6ea9a4654e6abeaca85897468a1a4e87a75354e64a8d8ce808923cd9543127355b54d4e55d4556114f4deca9ca4ea1c8c4ce6abea730b7eae441a568da1e08f926651bc419b8ee41ada929fefd44a163191aaf) (br 70 (k 6 15 0x4044e90f26d371be2a92a5a9a8d6cb42c24a9d3ef3e35a6d1b02a2a4caba20a4a9aa5c937ea1e958eab928c10d724d90b418fe51926af) (br 78 (br 85 (k 5 7 0x6d1d17c6324a8925c92b5dfa92a2a3a8ce6b8c683) (k 7 17 0x10b455294751b204d7165a490244ada2a8ce37d6c9b445234fd3142d3d13365a7b5524d2d8e82fe169ed25234bc9344493b2c48e9e6babe87a5e7d9029b8a82fd4f5753d88c564ab723e0671b11e8f9064cc2c2c9332324cfbb291f4ec7f32cb735d3748cfb24f2a42efaa68a7aaa9397f7723f6543c88acb2f54d3721edac8d3114fb2a1ebec2e2a96a82b9)) (k 6 20 0x97a3e4187ebe8369c99691a4ea1a5c774d4fb054d2e2ba7f2f1cc9bb2a5a919fe9924d3b0fb32cd742ebe3b90643abc85a3a94a464090ea30fb47d3d524ee8d9024b9aeab)))) (br 92 (br 126 (k 7 23 0x45646bba164194e9fae2939fe8d4e4d72aa53d0b5ad2720d852fe024d9ae8d9fe58d239ec2d374bccb615253fd156346519cab264350a7cfa629da3e93a6e6592e92986aec04ada8696ac653acaaea6e579967fa0cb8ce51b353d4a691f27649a164c8d292a3e5866f651f74d80a9247d496b9855354f9c9eaa5) (br 150 (k 0 0 0x0) (br 122 (k 7 20 0x17b2fb235b5272bc7b4f51f4549102dd77a192eb69a6419237d53c34d94a74e89b47eba4794e1d4cda5505555b4c348d4f5953f52822acac6a5e3de7c6b29d773a8bba56488aa3aaaaa7a469d515414ce4f1127b35) (k 7 22 0x9da8697869a5d3319d4f32d2726e564bd0648c44a6c8d535950b2ca85a353735d311d44ee0287a5625df6ae9ae2570f2574f2770b48d1f17faecbcccb0e2248d0bb292f444d75751f5947542e6aa1c3cd349c935c53f47cc34dd3354d3b2ab4f46cff1af654d5014e44d60224a8295a1e9ca364aa5)))) (br 78 (k 7 18 0x28343aaaca98a469e94eb70473728d3348c8926d6e5094e428bf55bfc5f8aba1c444cd415b9430b4ac54d1d5851948e1e7fa16a53ec1aea092638b2e0ea595e4431dc931c46f26e3a58646b729d192861ef5) (k 7 15 0x9b05056e6595e994e53187c755d4d51928535a69128d94e7f895d0d35404a78e883469468592342cada6e4054e9991e6bc74879fe99a925d235255b89aa4a8346c8f1ac95cdd193fc95bd42aa3586a54f52d))))))) (br 100 (br 98 (k 7 16 0x5c946f4ed434cd4f48c4d92f154d54542d014b41dd0f21df6a0a364951520d2d40531978835144309c651dc7f1066f0dc453edfe26c8385abc4dafc3f8b3a1eff48d1b0aa988830b4ea8a262809dd0a262a2d252d494772864d404894b91eab) (k 7 18 0x5f48d273ee9257a569392687a6c4d51d2f494834dcd747c09d36359466b996969152752523eff42c99136afa1649a155e214d720c7523d563fc531a4455d49348d2d4ed474dd5b224cb5dbf5450fd4954f3fd4520cd35584dc3d7696a024686b1948926c9348c47c04fd4b56e224fb9a8a31548d34c852753309d4057e35ced272de16cd)) (br 98 (br 82 (br 122 (k 4 7 0x1f6a0cbc8d5b5354a515) (br 87 (k 6 15 0x49489244870914ad373548961a164e9dd0f19512c2892a0a1e959aaa2a2a8c895c64793551561a168326e6b21687a3620d1a4ea9cb7) (k 7 17 0x85a525ba469114cd543c3121e85a52919aa959369d5146ce5e9ba8695a8e99a96a08de4da52cd18647a5637ac62da6a8d87eb0c6f21cfb2dd225587da1ebf1ab3756d1953d2b4ececd3067418e6468ee675054750c6f4fd0b4ad0f4a59a26a8342ca7488f2235a6276a0bfd3a8a8a5cbd3f53d2929d4742dfb1f))) (br 83 (k 7 19 0x949aa6d4fcaf26a1d5013d5155c51f4650f42cda42d4d4550f3d5aa91085abcb269805c0a5a2326748c38a0c85988da0d6419a70123e35dc49324641a4b0f1f6879065ba5b5b19c419fe96c6522455ea8d4f6e299a8e41a729b94dada7e5b8f64e682558a67aa3298acefd08fd1d311ed6720dfe91a9a8a96e7aa328588550c91525313554d2bccb1968ac8c10bd61e9d) (br 85 (k 7 17 0x41a348f24cff5fd494947dd34c9a74755044bdf68ca3e85c3ca08712be9f0150539469ea8c97e449414e8fb504f542d1f5ad23879376723eb3a4a7e89695e85a3649a3e8d8093a448eaa088ccbd4342d1f3d46f48e1e9721625ea2ab6fb2fcf548e1e496029991e3aadc8797e69a9a99a86619ea8a9fa80a4747) (br 95 (k 2 1 0x3d477) (br 87 (k 7 14 0xb5a32adc7c6b4ad372dc7aa16a2a5a8d9a67ed06ca22a56c0912a2a924ad631c4ada8a3da32837fa2a20d35516027ec9495a4cb1a5e4ba2a698adcec934bd5346ca2c3c5f2de5250d4547d1b34cfda0842ca4ff46d534553d1756329b453d66afb0ff8ca2a4ae023ecff7ea822fa16c3) (k 6 17 0x7fa668a9ea499f66aa449b1c48950df693a66a49ea8a9aa7fa8e87a8297129354ff4889e9eb41355291bd2387a750b)))))) (br 106 (br 97 (k 5 13 0x27a9694a9a933193344d215453fd4f595425399693c45151452953b1b5319c92266c2cbb) (br 93 (k 6 15 0x4ba6c8f1254b96e9190e9b4ea8a2469b5291f1126447c6421d3a3fa6a47c5488a4651a7665abe8c89d2946d574cd1fd330f00bf4f47d3a4194a6f265370b) (k 7 25 0x9a9cf5514911545d11c5f1c4772946324c9b35c8350c4e8c64191a49cbd3514f1553cd304529ca334c7f26ca54e9269ac4414550922ae8ee4da0d352954e4c8bb0b05a527a39369d23ccd29450b5e228ca720de30a446523ca11c6160cb35c6f4e94a4b947251531ed3728d3a52926a73361eb7))) (br 102 (br 97 (k 6 16 0x9abfc489a74734c831c4531ad4a46d469194251d76284a534d5b3d65651d2b93c44fd185135253f51b529463aa4f0114219ca52850149d1121d7f0b) (br 93 (k 7 20 0x25ea7c450b3fc889f64c942266165ba8e670ca115114ccd751d37494b74d4ff42d4a9e91e5585f9f6a3a5711135372171f4c833becff42d6b4cd251bd3751d433f0ea95a3e9b91232a032d06f47d3f21c5f26caba196e3d8bb11284899288a949fe858ea9d) (br 95 (k 7 19 0x106338f69f9a6a34bc9126cd35ac9d4ce3e9696d4f54f4b636bf87b7d852a8d3320cd395c456316354d3a4894220d3293a3629450e4a7aa74995ed654fd1b88a530f08fcd527284ce4952720d3a96a3695bfc8da5241a4e69c042748528d5334d7f535314ca66a7a7a3786f2854d4f672286030b) (k 6 19 0x13237a87233ed2d34c8d274773fd372253919d4727e5292e46ab6328de98a7a5040da64652356b54c9ec8d45295364951215697a6cff7da6e94c3cfd24a49cfb28c6f5294594c0498a030b)))) (k 6 20 0x4d1d5675f5471dd865791a4d96e2ecca5386ac29124e85397655c450143cb72bd392256500988a3e9d9f641a751b92a941435ed5d4fd23236832f4f4832861eb6a3e8aa529abd52d)))))))))

set_option maxHeartbeats 0 in
private theorem p1_1 : ClosedState 117 238 (0x20000000300080000000000000000000000000, 0x108400243a108400000000000000000000000) :=
  (br 84 (br 98 (br 130 (br 87 (k 5 13 0x5f50f495590a48930ccb1e4952044ba2c96379750108b21e02488ee4d9022e9f4438f6529269d) (br 73 (k 7 18 0x1e531605275a4815c493ccc8f2e284a932526658d2f5264a9898287d34abb02aca92458892c93d52515878b9809035d0ee4a8a4ab28a94a771e49b4ccbb5d5356743d474946f3049526d270f25518d9649509919974491e6d014cef092548b2588a4951e379361dc65b54795047f114b29d) (k 7 20 0x2dea7af325405152ef0f21f2311687cdd330a68aa674707d57453978de6989b4f5aa05b2f52d31565235353f53d1561a67571431beae3f8a693a6661c254150d47535751e50149c750fb1b2050f0f240c8d2e0fa972554643d23266aeab2a0a1f372c481006b0d2343c532e90217a5c4c66a408aaac963274589ec8d4122c97574a31b5271ed33478479ed531653acb))) (br 166 (k 6 13 0x2fc9b23c5797f5752d6152cbcb132d5d0ca3ea76a7c654131926a4aae9297e9b837a4d3121d43175fea9946588aba95414ecb191c3d33) (br 78 (k 5 11 0x43d3d49a7e5799624d36478f63cb555543e2aa0a929295e5f9a68f909455855d519919fea5) (br 158 (k 6 14 0x9aa62aca3eff4dd5748d714ec6ac552f0c0d057328d2392a76a9a2b0f186b12ee9bab2aa847a2a9d88e8f9972f25d6287a4b09) (k 7 21 0x10f46ccb28d1f1ed3149c8511f46cd397a76a9877a09464295e659863da324890140cd425501919fe87a3293ac48a865c948b4ed310968fa95159a8b280a1e25e80aab354ed0f5251516d624bd1b4fd811650f52555a085554755e6a59d579bae6a8a97354bcaf5f4716e54992a823fe3f090e22c9220b232cde6ab9a3ea39f6a4c553108b1948114d3f50d3197a76a09468fc3dab5d))))) (br 106 (br 97 (br 80 (k 6 17 0x25d274fe3ab0a3699a8ea891a9ea4aa4bfcb8aa28c91a48ab2a4c55552b2cba7e4f92e10e9ba7eaea671d454972e922168114687592a46a4c1448843a443d9e8f226a4e2ba42a24714f5334563b11) (br 101 (k 7 19 0x4fd3724d5f51c17c6d2728c8d48c7909baaf3d5e53325e3a2bc7755c8d22eb2a48449bd6749e8a98a463cc155108d24e6ebe94693c649bc545453b4cce2c7ac6b39167fa9e9f902268c62264e3cc44499164baaa40a7e1e8f628eaebaa7e3dabab9a76bf9325788e48a2b371dc978e8f309) (k 7 15 0x6e4313653fa394aca92299ab7113fc08aa27fab71b21305505454c44592e5194b51509928d94fd2326aaf92f093ecff51e6e93a329990922d7f3feb71d02d1ad3151cfb544816caae2455b88a4e9dcf4075cba4e129894a8d))) (br 87 (k 7 14 0x974dc8751cd324c9555c9eaf29b91aa392640c942ea4a3baaea5cfd5152d592949d566bb4f5053ba193b699271112aa9a8ab9817a44952954592a629da82275270f1269903bc949b5051f31932a3926ff10a4b9ae274971ac9b43ca52989d21526a39a64391b09) (br 70 (k 0 0 0x0) (br 80 (k 0 0 0x0) (br 93 (br 132 (k 6 13 0x44488a929347d734ec6baaa4dd4d472c411f5b48e229b92f48d474553f9d9368f87b24ca327c9b17c910de2d9dd1f65c751518d499ba3e4d9aea38ee3aa2255515474f235c8918d5326cde9d) (k 7 16 0x9d35d0f5453f2234f4651555c37a466f35c875cd6328c95888a650e0a5754b5ce2a24ca527d452452328c9587c944793627e6f2545353c7b1ae43d1d4b889477fa333312323d3f26dfe99a2a990a52452388a62306cec455348d2f14d367f9318c9478e83cc749d4a84bd269fd5cff14d1e4766efb)) (k 7 16 0x2f93e9e9175b1ed333ed37146a8a7e0ba974593225e6618cf68f2754d2226ca9a7fcf52350555414d92946ba746d4d54da4a4e087571ecff22c993ec5b21d7f2fa6c08a6637a2aa693ad73fd36a38f69ba4e4c8be6f4ec815454d4f50511c7b274ff49d1e07516cb06b8e87da671d2752388865c751182a1e95)))))) (br 130 (br 74 (k 7 16 0x8aa629d4d58d26e8d514a32ae4b9acb12747b26cfa609152aacb364b9cd431d25114591e0363b91a7d22da65d9462748d445275d0a3926508bb5d4c5272362a136cb23c3e9367f90ebb34cb125e3a2935d88ccc55ccb624d9605475244bc46ba12e3788a91ae47d1d53a288af50cd349ccb25d2351e3a26a44d751b25) (br 70 (br 71 (k 6 15 0x48ccb92a67571155922509504652849f24c8aa4a98a82015961dd26849424fa46b91678ea02ab90a9192e43a12b1) (br 101 (k 7 16 0x4048b28c9f50d5f49c17325456ba9393a91d1d5758d3743ca1cbd5f48e7a164ff2854792872a79638aae69aa5a4e31abe8db0caf3fd5d51e3a49d4b2bcc151d3d6750f56eb3974c533042b1abac9d2f5764a87a4655d4f2038957481165474ccee21f2753caf4dd4258d3330c8b48cfa53c8b49c9d4ce63812368aa6244b3abca1e0fb0f275355d68279) (k 7 16 0x1dc4d53d4c5153ba47571ec8b25c9f24e2a4ea1e93a7ea0a668db64425261e9224ea9e3f8ae85039a78ba4fabc4d58687a46186808dc794cd263ea824fdb25283c94c5b34c9f43d5e98a244993e29a7e4590e11c9f4fc8742485619722bc914cd59424751fc31a4c0dd26358fa408b69f3ba84b1))) (br 82 (br 87 (k 5 15 0x619c40ec751b1e5873722c29c051116d4721c45a4d0f34c9d) (br 142 (k 5 9 0x2ec9b23c2266e4dc97ada022150192d5cb122d168da8e9393a4d92e5891ed9) (k 7 20 0x1dd3f1e5490ee4393e60a6c912fd1521c7f46d3724d4544936c0a92609726cd748b23c2998238a2a8493e5f9866d2c48515d2e91e13e61a5f1556d4111e5fac5252262243cbb27c9730c8946db2428894045322c9b23da145444a2a85204b1be9f4266378a693a6d4134c971364ba2c7d5c90e5d87d4f9621824b24d1e4487d215092ed371dd7e9d))) (br 78 (br 88 (k 5 10 0x32a14889fea3b2d2314caf196ab9a62390e9b25d498890e9b976b1a3a7f9099192e8f) (br 64 (k 5 14 0xafaed431bd4f4cd23304d327c974952722c69982999962ba4e2293ebf) (br 34 (k 6 12 0x24e9f284931428b425371fc23a4d239b93e888fe2e64e69a3c2148b4c5094fa6e3791e3fafc1a6851fd335f982508f6498a68726eaf) (br 46 (k 7 15 0x751362b91e4b90e44c751515c7b364dea49721ee23334bc9f0c6a3a66a9b12c688d99657aa7558ea5e3069325d472fd734ccaf54e7a54e6291c246587553d095249721d2f4449f5f8ae3da2c9b49c8f2ecf649a6ea3a466990e097a9a8e3dae42bee2a3c74de36511525164f96f4cd7148e1325) (k 7 17 0x51d37565571bd2343cff212328b63c9a61723337a829349c5753c3b8fa428f2939a69f015cb687a4649b2c9f4fcd31bd728b22245a63274bd4b43d5724cd3213231e46f5ca6c8725c2224ba8e259c4873e8ff1bd1b12d114bd7b5054f4587d4f976bf))))) (br 142 (k 7 19 0x32d4727d43aca62b4ae291cf48908a4fd04a0c950122e6e3ea7e23a5e3d8ae3b9a684ace28e8e47aae17533439474fafc3f916298d6518f6ad8de246a34fc7f1eccb3066e0c48b244a11f45327d41939274992543b0c26e7f9bd128a94232e024888e4f90e4993669abc448ae7f91e4fa468090eb1) (k 7 21 0x5470b5695e4870e40bd2743c87b8d1420a8f25605494fc47a7eb14c497a1e5f8a6918de0224d9024793e3d388fa27cb6698a4abe80cfd555155343cc124caf48cff4381875fb1b26b98b969aaaa9ab7094d54325ea9c94a324d33abaab1b4553f52d455cd495fd7955d5954d5f3fd23495339b825c6c499465fc254306f2527d454fd23a391b494b155c79504d34fd4757e4f3d)))))) (br 138 (br 74 (k 6 20 0x9a91b7d52579162abd74fb275334945c976518f29287d57a36479724999645ab24ccbd331bc7b66cb128eba4cc7d1e4b94ec449990a69806e3e988fea3a86fb2c47da64b1ccd763ed5e51d971d) (br 82 (br 142 (k 5 14 0x2473725d3330d2724c9b47d7e47a7645a86bc926b4a9a61c04d933b112bcd7) (k 7 17 0xb52552c9924cb1212c317e6bced432ba5d98658a36d934c58c7c3eabc404fbab884e251f21451564fb5ca8e9b91e4689b3650f5889f619af230bb25d0f495575c97e519a65783ed749d23cbf28cd34f94f15968d7755d7e4995e459915552527d7f24d735d48e5e4791643946299f47525d5519491214491b49d5885fd358711)) (k 7 18 0x5650f494d348d3327afb2e41364794d9b3d93e3f97e50c8b2fcd3646a2ae90a849265da96a3aaf2548d5597a4e0fea3d24a3b2d9d25d620ae7f2ed570ef2f5cc45311a699a4658926093aea6711659ae2ecaf2fccb48d4d9ba4f1d))) (br 82 (br 142 (br 128 (k 7 17 0x6c8cabb22cb147c0eec316c8722ca6af2145da8c935353f226ae8da82939628f8a33a90a6c9169b25c305272c68a91ac28da549da8ab4a4ea5a7ea6932a092e8d9b28f2a69fa8251a9a9d93261a36bf) (br 132 (k 7 15 0xbab1a6ebca764d2c49d4cc4eac699916498a69d8ea45b0c8748c6328d3324e6e6349a4292779465356658117511274e36f4cc933fcbb4bc2e8e299cd4a3214394454792a2444a7e3f8c63ba666093a2675b589268f0c192962ad92e9b) (k 7 19 0x4aac4992b6c34941eabcbb2fc21d7e4b91e4d8ea14c972bcd724c994ec8b30d2726aa5cceb69184db4c971dd3a3a91299afc9328d6348c8b07f22d12a6b0ca5abe4a1635d4eca34949948d2b11186579820ecb151c8fa5c21abd2a4e9474bd1b2bd57929579ba76fb))) (k 7 20 0x5250f3652334d3b0a7a8e3acbdb3b8d5d3b554abd24af4cd5184a8293a366ccd41bd5749d8122cc15cd49126ff2fca38795e69a66a39869ad34438d3186a59a64994699a248b26c8fc69726b8da4fd5534d9b52d3b51d576c82eb6b554654b66d733fea20c66991e4288a3ecbd3b27d4f50421c9749d3b1bda63bafc8b4cc49a66bb25f232bd3a29e93ccca31165fa7d4734c35ea3411b2c32be9b11)) (br 132 (k 6 16 0xd726c932bc8710f5b32d26889624b97e4493226ecb2c56f5cd57225479995f5554d195fcc4aaaaba227fa7e99a8e9ec9523) (k 7 19 0xbf13758a8e4b9763295e5fab644d04adccd5d0de57a54286bf2564e9fa665da3291c94458faa0a4693a96a6b1ac4aba7faaea0d0d5b51c2ba8e45b4c9325c0cc9d23928c4aed5b49c97254932c55f34e67111474bd579292e57a768f96212eb14944b9d53b4c52a2bcff5053b9ba46fb))))))) (br 74 (br 125 (br 87 (k 7 17 0x44a9e8dd74d3bba6e0f553545379aab250d195888daaea5cd53743d1ac51515e632a2a4a94a6ef5292879269bc54454f594a752d2aebb936418d23890e4e93e3652696c449b9534de9698a6a96a3e9da2a49a8b1d) (br 92 (k 6 15 0x2952548cb1a6f2d2749f2c4f5003236aea9a8a4ba8e9b9924ec548a8fe4d9b245d448f55d7724eba25c93aa8a8d75575dd5527d23928645ea8a992aad766a53d23494975ed9a0fe4d99a2ea765b11) (br 98 (k 5 12 0xcd47d82458d26a9123c99a932443b8ba38a5c48e5a94a1e429369dac49d) (br 96 (k 5 9 0x1232745d50a8a4dc741091b1d63a4fa024da9446e8e4dc750f4dd4a42ca4b1) (br 88 (br 142 (k 5 14 0x1429759d1f4bd4b96ace9aad2af93abfa5e8d93e2841d4d4c94eda64191b472ae46a5a9d9eb37) (k 7 25 0x4392e4293aacc44a147cd34e53b48d19047ddd672151b55d4faca864eaa691a7669cb435d1d3743c48eae9d245366c8f647a6a5090a4f88ea9a768c8fe94887a391610a12d3a2e9a47f1549123ca5465354b93b6991a2751b1a4d34b66f1514f14757d674eebabeaaeba917511548f88a3e22351455238c89d94a6e1551a55d474653748e6a4fe5af5)) (k 7 19 0x11113652a8e2a24f9271143d534debad54544da5e4f91e7fa46c926497a84791234d533544ff2863287a6ea3824c754db55471a48f2852f88a02cd13638a8e47abe3ca9ed54bc9f556222aad520632989199499220d2323e2a9d0acc45476a9ea80a2a3fa6f2d0809368cd5c7f0338faa6a38fe6752a869791e19d3e47d474dd3a51d43455011fd379695f4dd431d)))))) (br 153 (br 136 (k 7 17 0x694b59a2f996479eb5f25b3551c934655109b9aa0aa5a32968a6a3b5414c8f55d9a928a59aa331d28e7b2be8caa2a115135d5726c8f22d675dd192be7fa8eabcd6ba35d4752c8b25cc8e551932b59605519690a2ec8b20c97214a3aaeadcd48f52e3ab149c6fd255c6ba29f5d52c9358d3f51cd755d61af8f5a8818a4ab9a967ad75515c5499a84d69f7766a4eb9) (br 140 (k 0 0 0x0) (br 127 (k 6 12 0x25e36b92854525a8dabf47354b12ed3749c93a84b14790644a864d92e648935dc746a99a9a9765c98aa4aa29ca631f) (k 7 18 0x9ba8e96b12b169545524d954d2734cb911dab936c12246922d2648a927aa6e9fa8f1d4953920d2d515431dd426c9aa2bb1549c55e4e419a71d235394d52d26b4758879275452928aa4a9a93557d43a3a7f5d46eee46962b1a62b3a6e9aa86a3a4aa2a7f2d5c8bb9aa58a7e65a96afd0c9b54d355dc14cd)))) (br 167 (br 136 (k 7 20 0x3249d33445d7d1b4b53f26b4b55c3e93a4d8f6458b12eccba38c258b12aba36545aa5dd747d4ba6a1358ad75615a6be5dc4b1ed5160e96276aec554760589355519689b12ebb2959b4349d9b07126c7f3e9324d5252849955d2d4549d52d76458de64a4ea319a545255c549335753d46f5c9aa2fb514ed69564c9355492930551d75292f5589258c94b23) (br 127 (k 6 18 0x1374ed4547c28482a951aa9936c12926ca5d3558d6723d374fd4b2f2b7c8e0a4c99a2963eb9354326b7af705544c5235634d4a6b388665a6ea3ac4132d52c55332c9b8ca8ebb) (br 140 (k 4 7 0x48cd94c5255157534d2d) (br 130 (br 145 (k 5 12 0x26ab12e4a35a531305255153f292bca02bca869fb42ceb1b6158a8a60945a39472d) (br 146 (k 6 12 0x17d324c12355d1ec3d4d99c9aea4a6f5349c7aaaf39404d3aeaaa6ca9335286809929acbca1ade4fa4e46a6e9ad1ca4b132d) (k 7 19 0x51ea669aae9fac75d5540ef8f28d5e6cce4b94dc2a6b12fb4732ca128d2eab9ae9b97349149a9981aca6ea1877314a127d2757d43a3cb457d2d6fe6e649493652f2844b8de9ab2ca49964294a6c8ee9b16733abc9f5fea6ab85898c9b379ae23896af22c974bc5357c7b364aecb6861364698a9717c7714a37abc9f23da61356c8be6993eaf49c971ed4715))) (k 6 22 0x1472d1ed3b5dd295154728acd5749918a5895e38aa2a3a773566d535dcc9286faa494996ab2ae8b1514c94c52352450d6264af2a4ca52d7ac552716296c6cd5))))) (br 146 (br 92 (k 7 23 0x13f2f20d474ed1534d23202a3d1c931d47f1ec913048b25d3f23ca5629014d969699699387d9c8ff4e4754fd4746a464f92327d2796c1418a97a6ea3d748d2154982a4666cd42fb2f1bd73a1a9650e8eabaee9da46969516693e4b64e52c7d5cccd50c755f66b11) (br 98 (k 7 21 0x12c4b8e23499a448330e28d1a52f1fcc935489499224593948c91334d54569245676a532c854b49d12e2975d4ff7a499a64ba6aa987b495a58d5c4918293f8ca72a292f0834992e25aa6a893b292baa9b03058793580a5a9da2aaf) (br 96 (k 6 15 0x2394b1d48d35545915095e9c90aa49929d99691bfd2f4b4f528e2cf1d4bcf551e86d2b024764e9b88d405275a66a96c14555512154927652659ea93a0b0f) (k 7 19 0x12952d3948d3b25d4555d535d52d25b1525b472a70f58d576558952e22a29ea48e8e9baa62762a9692f80d44ff0ff94b129da3a7a83188afa96a2b19097aaf5188a329ba0282cd428f431bd834e49b5dd37829329a95d88a5a9d97d54d47149a3b4d394b5894dc186dea3a6a46a724da5aff5453b0abd0e965189b35d57a8a324ba5a9dc441972f63cff54d29a89298caeea2945bea0b0f6aa028aabd27)))) (br 174 (br 76 (k 7 16 0x17b669b2a89426bc4537464d503fa0d9a6a91e65936ff01a519ae6a9ea4fc3c26d0f3d49f6aa222aa32af08708b4191eb1bd52d88833a0d53879ae6a9fe46ac4a88a8b345d3d6224f91a7fae457c04d3) (br 69 (br 107 (k 5 11 0x82a351d26d3520ad925a9ab04c9274cd4549a8fe8791a6693ab9) (br 155 (k 6 17 0x12e58ab6968ee9aa7f054752915e9ad8c9326b531c4a12360a51c553b54432bfcf51ff191724bd534054546d8a7fab28c9470f18ad3) (k 7 19 0x32d535fc9311d578925c9823386f49aa64e942699dc8f046abd39589aa46a326698a60a026726c2fa74c94191f4048faf8469feb921cb1354c58791969d9c189627faa68f8d29499a7f97262c7d6754d2f12c67318f66591e47cf5444c94b48f319feb132cb91f4cd1541752d5899265b149d418f54751f2252d1dd1969a5ca3))) (br 96 (k 4 12 0x1348fac4a34c4b9295376293a6499aff4bcf5) (br 92 (k 6 14 0x406ee6ba6e49a8eaba6b054ed315143160a98c3c28ea524c8d54cb1cd49f82c54cd06f1fe8666a6b11) (br 88 (k 7 20 0x13559d4b4dc8f274bca229c93a8ca3a87862a32af0869d2355143865c54d94fc9d4653943e6e8355d470cb4e45d464bb41866a5abe4da1e26d3bab8f60f4bb5452f235354edae0df15546228286625a02629fe53174cb46cd535c7ba3d0c50cf64e942339ae074ff0a6339ac5f35cbb579474f90f3fd37530474e60a4da32d3) (k 7 19 0xa3a8665af67ac54ff274d34b5314651f445511b20de9d4d8c29da8e52a520e24d91e9d94b11a88714a4a59a91a4e5a6d54044d551364a11a5434a6228ca5e9baa63fe1e80b34a2a6a809fe878fea88e27aa6e52b2446cff519a6297294dd7151d3546d2d45432e1e9aa8ec1a5ab3ade8a9230511b82a6a8ac055ec5)))))) (k 6 12 0x4db551149cd34052910e9baa27fa1ec92347aac44b62aa394a7fae46bc74d543ef644aa24f8755ca36469a6cd)))))) (br 69 (br 107 (br 92 (k 6 18 0x282648de29d0c1364e84a4c454bd3a3195e4fa6a06e8aa4e928f24fa4c53d2557cd53f46c140a4c68f813498fe4f91ea0a94993233310a929429e93ecd) (br 95 (k 5 14 0xa0b06389b24da8c5527d3a88a6b050508d642d3d468ea5e318ba4fb351542533) (k 7 26 0x31912499469ba3aa8a2a50d1af54f54f4e4f54a5194952d25d495ce86a8a3612e37a4a634d919298314dd2d17d1d519b23f837c151f464f54953b4689b42a8446a641e6864ba5e43d054951a408818c8439a90a287192148d1fd42524ee4dd12a51370909b4d53f49c9326e9a8ee9795eb1a5a9f93e4dc954382aa28fa324f44e86d495455090a5054a57c15294ee1e99b04cd))) (br 147 (br 136 (br 95 (k 5 9 0x34cb14cd595053a9ac151d28296aa2a4a9a69c9f53d919287f2e54f1d5419aa66cd) (k 7 19 0x1fdea528aa42a6a69a0a96d05153548ea9a1aa1d25d895bc855051e508f665913330de99aaa4ba874f1ea528a6a749f60e4a58abe9a89f24d5f41583a09a60534d336665c53356c5357c9fa7ae4508974751ecd534931e47f1bc7d4554a4491d588e23d84fa94711ed722f258a0a8a8f2a52e452a7c891847141996c3)) (br 135 (k 4 10 0x56e9aa0abea2ab2b9c14d54ed15) (br 127 (k 6 19 0x12d04326e4acb25d2d4d5725188d2849b5892d64c153346442c7d3b5242831f4ed195fa6e4191a30d49495424b93549572cd1629d9729ca829a992a4a3ea50de58ab652a764da66d5) (br 140 (k 0 0 0x0) (br 143 (k 0 0 0x0) (br 164 (k 0 0 0x0) (br 128 (k 6 15 0x815f545174bf3053d584bfa9a7e989929ea825ca6aa2cb451a4caca8450a9428586a09925893230d4a65a6b1d) (k 7 28 0x17d61b2eb99824ea3a98a2a9fa8aa1a7a41a4aa08a38aad2aca66228faafa3ab0a724fa62a2a7a968dac92354130c9297258936a7a823d92e99abf3513d5893e3c8f64b90699a0460975961926ac95412054f315ea10a21ac22fa629ea74185826a90a4e992a34991d3d52524c18ae515354b89ea46a72b117e815086d204a6a66f54d4c5332933254f5054b05)))))))) (br 155 (br 135 (k 6 14 0x22aa9a34891fd7328cff354bf1968d8cb0ee81455eaa299265cbcbf996cb9073b2fd1bb182bd272f4ecbfa98a520d4521d46c515da99469dab27fa8b19) (br 140 (k 6 16 0xa9a5ebbace92d355d4cd2d5140f6d59a9829da464e94257a5a65a6643942aeac4c12349d8ec24bf4a4cd0a32bc59275aa2859a9aa52304af2c54aff) (br 105 (k 5 13 0x5351d3ecb19a96260ab291a828e84b508ee5cc24bf19a94c053f) (br 98 (br 141 (k 6 15 0x234af30ccbb1ab6b99264ba66296825252daca7a5057763d494b66b05105579266693a52a2a6497e80cbcfb) (k 7 17 0x8105ea991aa7dc4b929f234b549275334a4614790e4b9263b9062c49d25d960c3c0926af978c7ce52d4bd3592a7eac9635bd4f4953f91c14bf08f4bd254fd414e5598289da0a9cd34855053f3364694c0491bec35abe479063d5499782f9d846abc85292ae8baa291a9ea5ea9c55552966a63646aca8309)) (k 7 19 0x23b094f5494a53b3fcb924d2f3ed2324649c5491b24653051e448b67d8a6579429990e49a942bcc309d394147b4b45f274915094617257c14a1244c965a344048d25c858eb34d50a6ca5ea8097e84ab2a09aa7fa3666a5b510c14b51536441926a2ae446996aa91ea29ea94ac60a8e90928c8923c25b09319eab16a847c54894055146d1d234829eac91928d9eaa8a1294aa6af5297e2e59b35))))) (br 179 (br 67 (k 7 20 0x2bd2334cfb12614d0124d3f18d5e1dd3ac519c8297c9f2c4a30f529533414a1609629b30c92c447555535515394b51f404ff4cd9a878a182a2a6496262afc44535405395453347cc5af87a98ab1494a347d51456463d4d566d3b30c71234c52bd01b991f4b847d624fa669d30d7ecb) (br 59 (br 87 (k 6 14 0xa5285095cc9743e3a88aa29ea5a8a936629912151512c9b32e1e6a92f4323a9aa3e4b4648552a5a4e57f50d1a879fe65a0c1b2222fa32bca0d4d1f5014755397a86b99fec3) (br 82 (k 6 13 0x544a12353b20d1f1350124c4d63e87a66a1a0a7ab14979238aa768faba9995d84aaaa6a77154952313445889fe24d71215418287aa0ac93fe6ab9106849ea5ca0a8092e4690a25e6a62a9ec3) (k 7 20 0x5848547d0108d8ea1e8291ec1454d900bc8e2a98a122a9a715115557a89aa09d47928419a147d24cc34b6222366a809fe12f4d8a6590c44523cd3284c324d3582898a129aa2a8d14f5060a20b23214833261e8fa7624e1247a74c34058a12e499a7113149b54d392350166ae4d5))) (br 51 (br 98 (k 5 13 0x1eb2f4150f32c9d3ecc33d5414d4fb47d4f43e5e82926a52fca3) (br 95 (k 5 19 0x284b153d3b264fb4cd4147525a1875a8a3e8c93e9d28cc334d351352e5fe9f93e2153588a02cd) (br 92 (k 7 20 0x14354535574234693d5424891e328e23a9269893e69c14264fe3a88a469f641a4a7a94f3fd0f4fe869d32a53e22a6cbd3b2747f24d5343c9f235234ce2a0aeb4e5e8fa468f4fd3943d437a9fe11e312360a3d66aa51515049f4d62298a8a9ca02cd) (k 7 14 0x889feb0aa29a93f84883998cd80a9e46a94cb1ea274cd3d51947d5134d4d509024750543cfb24c813d5254d54ac1454475051fc43daa3f94a892349d41a1e8fa3a7f89a9faaa9d224a8bd4d54d59605588cbd3353c7f2751f3d57f12f6a93a8aa46a7a9a619eb194051eb1)))) (br 135 (k 6 16 0x18d366aafe41926af15c3f3144d2147d2354a649324f926b947c4649b31506b111aa19066295ecb105324c68c98abf) (br 143 (k 6 13 0xa0a3d1953caf14d9327ca285898ca55fda680a22ada6a9898ccd406c72f4b4a2afe8c91aafa7b1d1928aa7a96a3b2318a9318acb) (k 7 15 0x61abc9d284bf27cb12e2a691a8aa12aea8a4fae466c045148d5c97ecb2fe9295e8c98a669924989b2fccd274af4e551464fb6c864ae4b127caf3ec93475ea0693d5438aa4661a12b9474a12fd964f51d2754f2bf3dae92691a12a7a4b1530d55464cd142528b24c8e23e91e65a7a5f8a520c59494bf24c752c4d523d3a2849b1d48f66d46232f)))))) (br 187 (br 67 (k 6 13 0x4550fa4b4ebf942fb2c4a327c165829aa5a8fa2a7da2227e87ded2d415392849f58a6cc30851ed3582849622a1555355153966a1e62afc5f857c467e4463e49946cb) (br 59 (br 87 (k 6 21 0x7fa128d4f51f66c5d474314a1224cb4bca6975cc1fe21c95494554fa1bed0f1fc3247f4155958d495344d2ea94653549642a1e379727f99646a0c9b) (k 7 19 0x9d24a7aa1e82b0549444831268499a5fa4aa7a828da5a3d8a743266848fa96a2b3530c93186d388a7223c9b05334d3a508f66191b4f1932f4d60a1548d5c47f4d441a6d1f24d3f425fe26e1eb935446d4943d4f4da76498a4cbd3f50d534ed354cd1f53c912248f46d8a354c5524891fc5098a9f91aa6a0c2adcd863148d25e8f9fe2aa224da5cc8a72835ccbdc3d72a5)) (br 135 (k 5 14 0xaf2158a8fa0cc91eccb2e48d5bd5f24d5308aa0d53588fa4f9964c972648f6bf) (br 127 (k 5 12 0x11ea52149d14cc926c41a329aac642986b12347127a4d93292a6a52a1246a3eb924caf) (br 143 (k 6 17 0x6991b09464933eccd2b665c75494d4c950c4eae57127d4f8aa3a8ca6a3e9266597e46d9a3254a57c4529) (k 7 21 0x3255923535455725fa8a5295e69c1494bec319a6a0c249aafe65aaa7a93e50a4a8c9aaa4af6052b94d4d5495192c6865791546d4361c44155aea9f11364c323525316c69eaaac8af24693e8ca9e92a86f52bc5c97e29b2c938aa927d99127cc5224bf24ccb2bca14749d53c8d466129c80c84644a328f32cc924cfb2853953e372f)))))) (br 97 (k 6 13 0x294a1829eb1518aa8c8d5b1ab1b2c5196a98a415ea2c8f6bdade1b8c5154712bca13b9154e57f4243edbd0602e628ea8093d972f0aa428b2469aa41bfccd) (br 87 (k 5 13 0x7d64d4e1297a1e3d942633fd1d294f53549f2a684902829fe8e932529aa9325e83) (br 88 (k 6 15 0xa126a3e4690946d055c9fe8e9ae3e62a5a829b25093a7f9ea8e9aa9b2247b09a8f92d4f51d919feb993a8ca3c84abacdafe87a0ab7ab62b6639789b7f9a683) (k 7 21 0x19d0219a12f557c8d24d1f494c909f23602d9a46a6b06a9abeb4cbd498aab6b885302b8a74d27d7d92a62afab3233ec7b8799a8da1210952cbc9f2647b3d4cd9a834a747d144c5295595c5351ec8d1318aa46849ea92cbcafa4684926a2ab70f20c9f8281dca62b8f64792705264cd20d1f7fae51d))))))))) (br 102 (br 135 (k 4 12 0x52ab29d9071957c7f3048d2e52359d27) (br 128 (k 5 17 0xb90a1229131d53d2d6094a919025d97297aa32557c7d05091a4490e2cc9e3a97aa2918fec3) (k 7 21 0x2dc9d1f4bc93a6d411e53f928ea508f2489364ba6a631326b1ec4eda6238c650a0c438da3b8d640a940dda74714a9dafe7a9374f58c9348c5093546d1d4b53d56c5f698d94d4d519632a88c606193a3d1921d512645f519ea574830f2d349c8547535204d952b0c7f13624a96a3f2330eae4ba8e5197ebb07f20d4f48cfa4c936b9))) (br 106 (br 93 (k 6 13 0x7da244beceaba8e4c90e6194a425114f66a712b7674fe1288a1e9295743c972bc874c9f64998656d4b191113ed0956d4a579224c9269b) (k 7 22 0x25ea7abe91aa29491a8aa368c8f2a69f6a392552471358ee419194b95b93a95050fa4e9321c46351d116590954506494c34ecd7234814b441c64994754224e0a0631847747d062d8bf11698474dabc6581af6319e228298d2320c9d136d32b7193e92e1ad5d2154b48c832469795f194fc9195e439069b0c6aa8ced325d4784847a8f094ca1e2848f26df6b1)) (br 130 (br 97 (k 7 19 0x24e57a7e8d21483085ab8fe3c8ba579067aa9434c8d2151e3c927418eea4b649714d92ab2a7a36a2a5b2721d2360922579764b8eea4a84bf06099d5d1827713c83468fa236771acfe29431a34a14b97630922b9) (br 132 (k 7 20 0xa324c911acb929410a91906a397e4b98d625c9761467d2bc8952cd51d8d90688a9e87912bc8d2409263a9763e9728aa4652a6c919ae52a74ada6a3b88abfa5a92a464183d66a4da4c8348d7252a3424a631c48f204a55f95ed3) (br 146 (k 7 19 0x1f4b9305732fcd929405a40a8c6d20c711853a9a93650805a35553249d26c852fc834d53d6086ea9a9e30aaa38a829d46cc14b53526d720bd4a9fc9d231472bc874e93647a4e474bf4d4854bc9b6091a52b4cbb) (k 7 16 0x1269d2370a4d902a6abac11a6b12ed3513ab9444698d35250f5f9365da6a34d3528cbe9faa669a0252c9d1d51d623891a43d11525352eca55c80ec3d1d51d350fe4d92e38a94b91725291e51a353f2744796251b4eba9188a97e9398c711627f26c97162d328465a0294a6a9f93669c8c8d2463dae69e7d)))) (br 122 (br 135 (k 5 11 0xee934ec832c4bb28c5cc9d190ee4da4c615c8a5608fa20d62649332f212a2a929ea8292acf23) (br 132 (k 6 15 0x9d4647f48ca13e90651e7a4b93a969234b4bb2bca520cc14dac4c306d0f4c1ae9322947f2c53a91a5ab934c8d) (k 7 24 0x61246579067d1b49928c851a65dc54fb22aa3a522c8e24d93251d3559235514f52d578838e9969a90aa0b649d49c06d572152753cfaa392e4c94f918659f48326c8549c978a8b1a0d4926df6b10855093296a828e8fe5191265a6ac313ab4a924d95ea8a4a13aabd449b4d53d30e2296a4eb923ac1))) (br 82 (br 142 (k 7 16 0xfa8f284bf5e55f24e2b8ee9aac28d92e5fb0c9b27ea3a764bd754157d3549d1b3e893a251b48c97618e311142ae99238c541154549602aaaba4e86d26c2923c1d5553558a8e6192f090d32fc9d60a6a8a9624da364795e8f92efb) (k 7 29 0x2c4aea6a5f9064d9a7111b30149c25d72a4aaa5793a46ab3093241b66aaa9364e9a647a324191a57a1efb10693a6a8883b9fc835552723d725fb0c41ace9192e8aa72a4ae25c992a08ae99ca320d2f5be8e5fac6a7a934b4655734c8726d7725c858891a8d853632bed5c855dc9b505673ee1e282a5936a3d360227612147aea129dc448d48d193050146e6a2e5ae2e4c92748526e4f25)) (k 6 15 0x2fcc957caf58ca324d1faeae2369771116292c25271474655f34cfb23d27589295d8e22464188a5884cc8cfb1ecfea992664d4484a35275c9af15)))))))))

set_option maxHeartbeats 0 in
private theorem p1_2 : ClosedState 117 238 (0x300080000000000000000000000000, 0x2108400243a108400000000000000000000000) :=
  (br 84 (br 164 (br 126 (br 130 (k 7 19 0xeea983e4595ead92691504cb51d354bd6330d3f4947d22d7e9e936b9a9e5955551c8f4d52f14eaba8e9bcf52230c8b2bccb565355cca724d3f1b4c4bb0b1ccc8dcdd4b50c934899664d35a393e9897715) (k 7 21 0x13355d8904f1f52755d3d56522c4a625c92b1b0c33aa4e5da7ea2a6e4da9452ab34126a29452ab24aa6293cd4d74dd558da8692cbc629631e53122d0152d4542afc8123cc12dcaf2e4959a83d49d592bd1f529770b5345f9725b91e8d9765794abfa869baab15)) (br 130 (br 135 (k 7 20 0x9d8daa65fa8e53b023da824fcf485254a50855f94e3da833f2a6b2d0c51ae6a1cdd4509ba197ea2a8ec0a7aa6aee9ba12aea8249cbc08b4d96ea3aa2a5cbe865952fa6b3a51a8a4a8a2acadb314544b962ab98125d635cd5727c6f45545214b165ada4396ea396527cb15354e14e5bb2d59514bb4fe7b23) (br 145 (br 158 (k 6 16 0xf4772849b31461d8c8b354b72ff3f2c44f35525534b92754eb1a5e4392e9f26ebb08f1bc752454e658fe978cab1957012f6b195697a4a9f97747) (k 7 19 0x39a628d963015e49f2ed470a2529725b91e2e9624dacaa59feb9a87354c547284b722d1b5453f8088acd57f59579355472e5314f8c3425776d19453d478aa7e27f012e5475287a8493e5d8a7d8d434fdab4d04a658fa4b9565889b8facb2ac6f50d76162a6a62b9b2c8b21ca72ad3e9d)) (k 7 17 0x1899990a9a95ea1a8e915445faeccb26e0a75ca133d2953750d594ce8e26f6f51d53a79369fdb5254bc4de2a58a4b5d59461d3726d0a4dec618e8f3d4882950eabcbd594d41dd3d5f93553a7eafd1d6d4f897cf57d2956d80c6d310af4f6e24a94aae9764ea86aaabe4f822b3742aa73d5d565404a55549d58c9f8da630b))) (br 106 (br 133 (k 6 14 0x25e47c54c547cc329e7a9aa9a9192a98a449d4e8a69da5e999b29895e4ce6e439098fa864a986bb) (br 127 (k 5 14 0x2ea9a45a6e93a6a9e96288a62915b49d5142693a3690e9ea2247d364a986bb) (br 132 (k 7 16 0x8aa3e3898a275e56f51c4396ed75549f4fd4126e9d8ea98888d457d4ed1b9291baa98a9d19434d3b4fe3e8d94eaaa8e62a6ea0d749f91e8aa66538a7c54da328b9aec7529c8b25cc32c49a1ae774eca5584b11968f4d) (k 7 19 0x2373555d9d2e92352d574cd5150d374ec913693d4ec55315555d4bcb7998ee7d93e4894e93962699158d986a085baa899c555124aa89623786da1946b6a829994e69c7c4d996aac6eba3a88fa366994f5952d254cd3554446c5759c771e4d722d512edb492986459f65096e9d90e4289a3b85a53d167a05a99977590e2a54ec454d)))) (br 98 (k 7 21 0x26a3e94653ac68e2ca833d6357148c12299aa24dbfc1bc248f9aa7e4254b254c56d5555d53545036c2d27b8a8e2694aaaabaa6c549d27ab693aaa87d97ea0946919458fa964a29d5d3ed258aa630f069a46c4a871f2aea8c2450e3ea3a4f6d4de6a8781f51f9a9964794c9b50e2aaa86196315a6acaaea3701) (br 152 (k 0 0 0x0) (br 138 (br 74 (k 5 14 0x770f6588a6b1295271e4fa9189b112470f5943daca58a366b4d72ee6685a6f5d1ae9d1d501) (br 82 (k 7 15 0x9995d3513b1b4ecfb49c2148b2e91e488da4eac4a383b2bd4b55d5d8f93a53d578da1ea688f5364e9f14d1f4855f91629976c36ba1ea1a8eb9a3e5c9367d8b9a98fa062b94f90135d4324e8fa6d0f3656261c8c534ab5cd5daa8fa5da8a4fa1f0b) (k 6 15 0x2150f2bc9b1966ba1f2351c3ea4693aaa929722b287a173d49c8b5959d554ea84a6648cbf4ecaba8e65ccc1dcf6b2c944dae5767d18c7723c8722c97204d32fd5749ca72ad3f11))) (k 7 19 0x1830f46d4f42484de4af35cd928215c37b4cbb2ad094cf1abf53e2254c872e53f22d4f2edfe8da4612f48e2250e8293c3c43a82888a6bb4d80c47f114251e0a57725cb92fd276ba749104eae69f2458553cd726e2217f4324ca35152f879b21c887aae8f95cc30e5fe8dafb5d09d636ca9da824f94193aba6195e2c6bba4e5193f1124caf364bbcbd2351e1e4d52343e134d))))))) (br 154 (br 98 (br 128 (k 7 20 0x10b11e3cad693aa2c4c7d1631aae47d5ea9a774f2c622d511ed5734c798f95e3190e9b14191a169786d50523625518f881659dc51cb1504498f99657a76a8d8458a4ea088a9281228558936a9c5531595419197e21c7b5055b54caf674bf4c60a456136d4dc85a6e3297e53902a09263ba625048758e7e5ca4a82aa2a5a128ad74a19514556b4ed4f4fe4685a8b4d) (k 7 20 0x2f84a771b50d4d465253ec496369db1aa2a12495954ed094c67a36a9b471fe928778c9695888584892dc55534c4566ea7ab6adbfd4b6452f3ec4d2264a46eda9e8ea91c2561065cfd152168fd753bb8c64da4ec10ceeada6257a4f0b32d2551e9a115b8a66a3a7b095350b49c15f0b3fc9f9ec6323ccbb8a623fe8e8114d8ca62848e2753e8249f5231b52724e0a91)) (br 106 (br 107 (k 6 12 0x6f29d3f4ec8b4bd195442f94e51a669f86d92a76a8c7cb5a6645a9f27197195448d4753319725215315964657a2309) (br 79 (k 7 16 0x26ca75148f53d1f2255123515618f69faa6699191e48d4743fc6d1f34cee5888eb0c731ec8f214b1438496363cb0cb12952e27e3da96a2aa26d2348b23d4efb0ae113254c4b153d1546c9b4756d7da4651d234c48f53d4e16caf46c254d) (br 93 (k 7 18 0x3cfcb752caeac6998f29f95e9291d4ce3e61a9e3ed2530e32ff09bb2d264092252932438874dc552f1254fd154bd4f545f73f50c6b17d632bc79544958fa7629837c7d2f50d334ed2553e8e0a2578b692aa2b1c7d3b3b87761c454d15b4dcaf4ee4a58a2a15b658f7374cd3f4bd112bd474ee3a0dd31a6c2415d449dca32651f2be6e555364aa670b) (br 142 (br 132 (k 6 16 0x4bc8f665470cb9baaea5a7f6f3ed854fd6d32d5b29c7bb8b32892acaf26c099968c8fb9da5ea395e4d94788ac4a5a8ea9a8b15) (br 133 (k 5 10 0x23e4496eaea9cab26caf0ae9dd12578cac323c9fa4e9d9b333) (br 125 (k 7 18 0x14704d1161937a5a32b0b1ab9a469d916a28b0996b9a8eaaa7653aa6b799a242de8e47a32a5a4697a769bac49796eaaad269ae665a36a3a9652e6e9dcf458c7c30c879bace5b9228f94a478f238957150ba9b) (k 7 18 0x2acb15053d4bcc69a64dc9d61464584cb9993f53a76928ee3cc7c1ea368fab68892e5b95e22d1b56c775bd474fca547e82a19374c51f586ba4fd5d2bc9b47e4a2dca555c8f18c9347c7999932a5a36ab922449469392623b2c378f69f95e48ace4ca9c974cc7929586ff23e93a9715)))) (k 7 22 0x11146c934cc5f32cb74c48b44ac2a7bec9523c58c7d0b0cb1527e7d9169b1f60ee88a24d98d9fec69115b4d992a4e91a3e00684db51b1952f26e2a6d03eee2a993655c94b18dac2478972dc871dc850b4651c4a78895b49d334de1617d4742e2b3d22b4d0929165ba1236cfc6b5394a8d))))) (br 130 (br 136 (k 5 8 0xa6a6aa3274bd5d8da82b1a5f43053dc5a555e373d32cbb) (br 87 (k 5 15 0x50ca754d4718c931749b2ed0b4bd5514e4dc6ccb27d4f) (br 108 (k 6 17 0x15930d631152f42d235c48d91f1b48d6326c719ea4a9112301514b922c36912a52ecaea547518d4f54325646a3a368d) (br 101 (k 6 16 0x335c56963533c7a7aa6aa24a8c35c54d56551255338aa6f272ec98853eda9e8e28580a8aaca66a892a9b9772327a256aa46aa2be9714955348d5f5cd59555514fc6d09) (k 7 25 0x40427e9ea19869994e46c8d3d2123e92e61a829e956ff2fd4755451cb926cea4fc6c23d622eaee9790e7e8ea3b9365c91a85a2b7111b695653d4c446d2f42ee2b4a7a98d55221f4753f5634f53148d3e5cc53d0d2fa38ada9f6d4bd375155542cbf5053d80a1491a8e8d92aaa9764784fa473d405151ec44a36999228d3f4ff1dc9553a5e0bd3693))))) (br 126 (br 133 (br 87 (k 4 8 0x1372e48d2ac53d2a5c98d4129ca7b0c89) (k 7 20 0x5fa3a8aa8aa702f37404b90854f5554cd15a7a364fc9b2e6865589bad96e026a9a863192f1d5566e60d5cbb4c48daa67faae9fab65190a5cac693a6661a873b2b65c90a3b8865f8bf48cabb191210a9b21c8f25c772e54f91b0e51a6e93a8ab992e9dd853108d25d6298d74ab264bf8084592f4f5749929d3e50c4eec298b525f93e4d94a3baca32d763a305771f)) (br 141 (br 107 (k 5 9 0x2aacb2bcab2fc65a768acc45a6ca51a8ec5c952714e4ca4a5fcdc50533554bf27c99b1aa72f) (br 79 (k 3 6 0x51e4a98a2b1d4bd1f) (br 142 (k 7 16 0x51eaab1adec7d0c32eb643ac73117f370a2cb6f4936264a98aaa7da6ea3ed40c66e51aa65f95725c9311d272f64692aa7ad8cb254a74968e21e66894fcc316c7b4cc8b53a4e439364b94a29cfb30d5eb12baa395743b0a6245a66a993693ab297ae31525e4fcaf51cfba1aba529231dda962475304995ccbf574a59b92302e6195e43cfc91cdd4792d9432d5e5895661a673b) (k 6 14 0x23e9d9f5334bd8f4dc21e869e95f919f6ada5f7b3fc9b2fcab56cc32bd311332fb1aa64f52f63d37a3a44ada6e479164a97355)))) (br 138 (k 7 17 0x17ea1a764c92651a671f54c9f29cc326eb3a9ea993e559872313d8f93e999872f2eab1a3e25d864ad3ee23aad2aca8a4fa8628d234ed5349d33564b12ad33b0a46b39f63fa774330e3a989ae0715ca7a9b9271f2dcc349e5e8b0855394a38a6e5b926479369d8754a9721d596792c227d8355c994ecfb8fb0a499ae539364059125c87265374f49f2e49397986af) (br 142 (br 87 (k 6 12 0x16518c395849b2c48924cae90e9bd7559a194e4495d55c9f49c7d4109dd4d77515892985ba25260de3e4dbec09744936931f5437da7eb1cbcc3) (br 143 (k 7 17 0x116b12fc9727c930c13e8cb29d6361565312acbb2652a5854a5f8cb5d05fd8c999f8bb9da46519575dd5b58c97a1a8f2515645a7658926fb1e4a1a76afa8a5cc772eccb29cc123487b292eaeb1ac28a725c9521d5d17d3b32d624482958c7755ec333) (k 7 21 0x2fcfb4bcd7092dbd59596464b97e7fcdd5513745a7e979124a9334bd3f5f92361a152758c8b5154b565535555d51d65264bb4be6e61a664ddf64d9336ba4cc3ab6a396956561214b151c25d966e286c4c949b25e46aaa021754957152d3f5571e38c049556d3793943999477db2c4ce4ead8e298a6eae880d854b1e53151d335c4c37da864cdaf3b))) (k 7 28 0x21e7aada9e3bae6a1a669392eab956a387729c9926c9529589224b157a45454c5692bab296291a9e99aec58e8a98a6e494c126c915cccb1d4b12049f264bbab91653d3d4325c7121d5f4dd8b4ed319194693abb01))))) (br 158 (k 0 0 0x0) (br 82 (br 138 (k 7 20 0x1b5625c88b2165e3896e9ba9a9dd3d5111e99286af30cbf4743e9725d8ca4d8ea4f8af11f3746d6150d5926e3afb1765f95e3ab225c9ae45adb3b26c4922c368fab16447527c26d3e45acab95463e3231f9798627d63545711356530d2fa7a4ea6c445ccb92fe6e8893657c2415e6c986cea13378eac64693f0b1f719) (br 142 (br 107 (k 5 15 0xb897ea9a4e4fc949328cc122caf5152f5841171f5052fa1a4a9394649c4519) (br 77 (k 6 13 0x4450158d2f48c80c7d0b364bb254c66088580aba8d8e2499256c9624aa1c50d8288a168d9b2770faa995691a12808ee6ca5c55d7e58a168fa46499b327) (br 95 (k 7 16 0x1112dd4b59cff27d1947d274fd3346d75465454fe221333ac457d58cff8f91f85a969d93b51d2f28c735ba4f5b46d692ed477fa824fa5ea5a7e9d8879faaaa5d95411f450cc39f946891c4a5e34ff88a324fd476358984c941fe169295b84a3ea0cdc55a16b098637a5e7da3e4c946a9a8301) (br 71 (k 5 13 0x146919b2b2a83374cc9bbeca0c068284a9669a6e9da4e9f9b280adc9f24c84a02c1) (k 7 17 0x2770b24c732ed0151d2f5841e42b85a4a2bdfe49a8e8da5e4051b5747d2ed535550b51e128926e57926388ee515614aa5eb6a024c9734056934d475064a9389599c7c8f8af7fa36978e29b97352d2380937ac93363d4b1c6324241365e7fa3e4aa360cd5e7722cb10ed4565c8b58c49b8a822cb01b0a8eb4a368fcdc4249347d762995e8708d1e49122c7f3ba769b84957add12fb))))) (k 7 20 0x21d3322caf25cb7ae8dac6a5e674a8e252f6e5b12e2c6da46d6456d8fa82938c3a68eb110894649b215850e47597ac691a66a6aa30946c222bf2548f1b4a9d347548a82a8936b689fa33572dd7646bfc5d95e91aee8f4bd4756cfb5549b594af848aabaa82a5a7e5f90ab6a4f01))) (k 7 19 0x579f45d95f1d2e5315442eec298d7415eac8f665c763e1231d5b4bb1cc7b9b936a7aa2fb2ba53916afa2c9b5cd8f245512ed3b35d471764c8ea77194b98f91f23e8daa23e95e771949b7da4e1627d1b4fb1c4266bb2f49e9f114645d91e53ae29ba4e15f5d49e3a8c91b0b))))))) (br 130 (br 136 (k 6 13 0x50ceea194ab1a830f28f3330cd327b1b27c5fa36999865b91f2f09d5394a58aa2a292a8785bc3e865da8f2329aacaa24fa8aa0a8f27) (br 87 (k 7 22 0x174f58b92dc5315648b504b742551048d0d675445b5ad86a72869b2ec54e4a84a824dad64754f0f0c329ca5a1ac65bc2c9f34d4f11d4048d63c812964aafa9e14aa7ab29e94e62aa2c39b93f1b4bd47) (br 80 (br 97 (k 6 15 0xe4915747b50c7d092a12ac8f63e9d63a4690e3aa14714246b22522a72ac8b052368fa84ab2bf2469f544bb) (k 7 16 0x1ed0b2448722cbb5151d274a7ac63da1248846c8d51275334784790291a747f1ad763e9173727d2f49c1d4bb204874e8fa6aa6c47666a3a1e1b64a22612458913e93e1c49b4dc8b42551205471164dc3cbb4eafc0bca6a388680902368faa183f14c7b0cceaa3a346d1047d204bf359221ec8d4593ea7)) (br 108 (k 7 18 0x3eafca523d7b5066e28733504c37f94393a5f1d25e9ba664dc29d7e47d65694063aa3a831b0a0cdc9b8eaa2379729ea3654d4eb5c3c9523aaaa8652842b02bf1bca787986ad96e5550193a6e14b892553da8a66a3869914c34bd6558e83251455caa253d3611a3f14d0127d1b43cd64293e408fa38a2f0ea895161a66b5a8f3d081299372529f455392b23) (br 147 (k 0 0 0x0) (br 66 (br 145 (k 6 15 0xb98c33f48926c9d17153cf559a792a8ea8a122a743cab2549d4756b56545a188f6263acdb5a5fc8b9e92a4e963713f49ed65459bd9547) (br 135 (k 6 12 0x15b4dd6b5fcb926e92a835326e03d655ecb12e48d1e4e773081b2b1252afc8d2e64aa2ab297ad743) (k 7 18 0x555574049f51d7d0a1d5efad4916b3ae67f9672fe86ad92a55936b9afeabacf6551e66236bf02f379fea75cd8611b22d4b57d733fd4e29e6f3d84967a0c74abafc8f2ac953137d29c81404b95aeca596aa529655555329682302a0a12bf6ed9162d33a38a1c7531504b92453d26e45956abb0d477fc944f6372f))) (k 7 18 0x26f091bcab51c9e8b2a7b43545479295998a830f30ca1986a09364f9570b34c2e98629956be902b9a9ebf26e4aa0a02878b2c953d625515668650d0b405739bc6c4da9e5588d3159929ea1a6e80adb6529b51425479291da2c8d2f))))))) (br 98 (k 7 25 0x11e3da6e22c656d53565424a53551b4c4858729b97298a124894a92d554124a1de1298a3ea6d1c9ea828ca9aa1947658a09365390a55c94b17fa1646e768f885a5e48a82d54ee622ca408eaa68916590b252c5614f6470f0ea48d3b2acbf56d474c52f8da4e65bf4af43d1f6154534e822eabaaaa120ab4dd2f2fd457eaba7fa1f415885fc969b01) (br 126 (br 143 (k 7 19 0x264b893655a8e4f983655854507b3058f32e4a45a6e2b72522ee65753253ab237973b894e928ca80d756d4dd635dd6552c14f8358ebb59a1a7631e8cab77103f57762b1b0b594ed31998a2b04b151d6d2651919632d66471d28f3d0a1a4779171a1d75318ea7b0b) (br 133 (k 5 12 0x123b3ae261912214c3abab71d2bd2f4f5314ed27) (br 140 (k 6 15 0x55cc3234a7615454dd8f474ff56cb15353d1225155726d274ecc34ce3a4093e6bb2c5be3a4f9aeaf) (br 142 (k 7 24 0x30d73505335e66ea193ec2987232554551d554c52f3fcab5dc7fa6ca0aaaa3ab2978a9a86aaa8e1cb13254dd732e7414bd7e989fe18f48d47929163ec6cff4bd3161a152717192a824fa8eaca6216f5310d3746d650865890a28bfee64dd5957d654068672c454dd4799ac60de4dc95379192716551cbf3ba4f254c4b161b2c7f87726ca721cd79294a588639ba025ba5eaf1231bd7f65a8e98ab73b) (k 6 21 0x528ee4d95613e5c956a39123a986a5929232356442a9d5351c9d26cbfb2a4abbb3a93a6e3eaae57cf52f25531554d7))))) (br 106 (br 125 (k 6 16 0x91a36aaa7a439422453d53c5348ccb56c4d29e2213f3d8cb0c29e7aa0a129bac488a86a9aae65cbd6327b2347c955b5313b91e7f81dcc388a5e26a832546437cf51f23d6d2550e43e6ebb) (br 133 (k 7 22 0x9515d8ea1e8fa13372644f55d5562293942a7aca27b1d514815754d58a6255d431d4246d5455d534872654f5953144561205865791a02dd6e7a9b87a91a3e9895eaec748d534951b522a729a2c4d94c53b8e9568f9114ec8747d768f0849dd2f4f5762991643962ad85353a4e9b) (br 135 (k 7 18 0x5d6314d775ce4abfa76b596384add4127d4700e942a292ab792ac29e9332321298a329e885265098eae62c35d47481214b14251b5ce22a0a761024c92a88c953d474852c48991b5c0fd2327c995d96265c7c119a1a9ad19766b98d534f63aa0cdc4451d5055339ac24688b1ccd791a6e2ba9eaa2a69cd41555375895ea7) (br 127 (k 7 19 0x287255854b57d594dd275345b93d4948722c7739ace1633d214752dc79254631cd4ba1adea72dc89624a118d2555c9b255434247391884add5726e6613d3ba4ecb0f5255bd334c51156c7303e89379333d9328ca9d5761c742246194e429633d5bc8f2555b8ea7629e66b0a9e91d8c23acb444af848de4a9324d90e61aec06f92a9d614c5864a97643a6747) (br 152 (k 0 0 0x0) (br 136 (k 7 18 0x1252ed2350d3351d366bb3ab3abeb8a4e43865c7d2729cc35c4856c81158a1229d0930d47ac93a196539a63295f1f49d5fa08a72c4c326d41aaa371d13653a82299ae9d90e58a665d947a89968daaa97d745b86bc8d6b47d5565a3aab90e0cb8ea5ea2e05715464aa3ab612cb758477244712bc9d27d4e545873d) (k 6 17 0x8cb5d7f30d6322e9acb176b1cec65d051f29b452448fd1c850a2ab28cb2d6f51e462feb12ed4b4dc7b1dd5d4954729e3e9dc74af15165a82a390ab0a372f))))))) (br 82 (br 142 (br 97 (k 3 5 0x21693ada9bafcff) (br 107 (k 6 17 0x2ee9393f255055d5551b22caf2c49b2151f5155522d1b49c9f4de4a44a825895e5fc04928192cb25a1962a5a762de46b9a32bda830f) (br 77 (k 6 14 0x1050f3fc990a50b1c599364bb1f51f4452330519224ff3664a47cd9809a6872540b839c7c634bd4160a366c9dc56e22609fe85a36589b327) (k 7 21 0x15e3c9ac8b0de45a463ca25414cc734248546c5e4ee2bcab80962999331ad3b5e50b424b127d4122d7f2bd131f08089685a375752cee8c9b2699192c51149c772ad01494d38fa3c4f88755d4734d435663e8ca5e113259396eb6a6e0a6c3b12b3a15375dd4bb2ab65ba332551d3b2369ba3e8cc25412661e47d6518c89425335049f858a992258a6f1b52c634bd0b4256347c8f26602bf)))) (br 136 (k 6 19 0x5334cfb23d3306061f43b2aaa97a7647e66a3ac62fd225b91e5451f465ae1b5a64652f1f6d335d3e1dd875d50d7e3888a579723e91e8ca7699aee7f9a6a393e93927a09874d) (k 7 29 0x6cae24a8fa5c9825baaecba9a5791a7da830f4ccc34ed7353d375b48f47d1b34c51d6580a6e44afa5b86bd9547254892de1e27612a289127cbb5449b43d4b50cd951e9a61c8d2746429aa0d5c874da4e4498648a6e5ba325d95e9d91eff))) (br 127 (k 6 15 0x265891d56e5791a588fa4ca8e1ed76cb4cc589325d87b9290a8c975315048d1f583265968f2ac32cee9396243a6c3a98257936a7) (br 133 (k 6 17 0xabd6d2350d3321d271425dcf531264c12145b912bf2c51999a3ea0a123e95f37050cf4b71f4bf26cea4695ea702b4451f4ed85aea625794e95) (br 132 (k 7 16 0x2dd4721ca723cd727aa3d4d194dd3b4cccb5b5851bea65597e99a76c494754d791d64a88abe9bc6c2cb8992af68ca7a37b0aac96599a831f0658aec7d95ae7729d1f26c2e994899296265e6ea0a3323) (br 136 (k 7 22 0x5553d2ad3b58d2f17465254b8821b2ad2ad9324794eb79a65956756d6932e3e9d93d2dccb9191f9385fc9d652258358d234f54da3c951b2c4266caa391e53ade69a768722c7d27c531ed8b2ed4b58d3b5dd4759ccb29cb14663e8dd745967ab4abe2ed5b5fca732ebaaca32a6ccc55d475556356caf2264b41) (k 7 25 0x556e2b2a9655a862c92a2190a479368fa63255e416f5310d3b23cbf4c583928e66f0eb5951c1cc954946f26c773a886a714e7d07129c875bd791e56eac956c2976214cb5f931a395b8ca3e3e8de47a6429c9f65a3ebc8de558e64d91e5d8fa329324aab2baa329bc8c3eac451d635351b1ecaf54d5792aba98a76aa93258a6f4134d33)))))))))))) (br 79 (br 154 (br 125 (br 106 (k 7 21 0x7320cd38f88397a969d8fe0f69792aa6b4e8ea7888a36954ba46b112f8ea8a46a322ba3691a525390a891f51553c8f5290e4b996c306d4fc7d8ca229e851d2a92ab77325c6358e3e0fa61a5d3f2954926d3d2c49523e46bb) (br 92 (k 6 14 0x11f46ca7256229297e9791ea52bc9b4b4202972c51b26ca791bf40da48d754d1d6229ca46969faf5) (k 7 16 0x2252f405235348f29d1b2349912aaa94e478da5dbd53d2fca7a3aa381bc6d4b48d4d4bd4f25caf52a7e8d94e419a71f1fc94977472bc974bc9528e9fd554f7e8634650948d1d3f5eab11a65daba498449631f8e92221e2a2fe361ccd324c83a391f0672fe5e9d91f1d1371548c57c6d4a2224793643c7d4f54d2f4fcd348dea2e69193697aed1b34d2a20d1ac9))) (br 143 (br 128 (br 82 (k 6 21 0x4bd2323c3e96248976af9b26095e2dd3c935b51d07f415c4b9645412ecd92167e4895e4992e97b26c69469c81c69e44c8caf3655ba8a4f252fc49506afa8e4a8d648912459266c91a4d8faa7) (k 7 27 0xaf4755d24ca72d655a4a4ba46368895d813a5a652a3251e4cba7926bda76afac2bbad66ba4e9caea7d51547575724a845a8eaea3a518f2388c244a62aca35823a94e25442a466092a97a249720c45a6d625fbf55b504d9)) (br 133 (br 83 (k 7 16 0x39a728e906aebd42fd0a4d8919cc3a916837aa36b11a6990d37aa364d8f6888ee950b1465ea1635d504718e8fa449365f8ee8da9498d8d191ad1b1cd3925582488bf20c951dd4a3e93288b34334ea4ca369c962529fa3eae48d) (k 7 17 0x2e64e579b24b90e8b264952c55d0ce5797e5da4e91a7a08c8720d3d589f4252954f48b25cc1558b18c69da7e835f8519329ca54972fd7658c8b49d395cb342ba69b24a33e97266a94b12157328d274ec8f55cab2bd06a784c92ebb2bca54a98212e8b4c5632ae5d94a5897e939824592e57d3d7220d63a4bf4ada7e6992e9c8b13f48d294d9334c1ab9874fd3919b57a0a4f1d)) (br 136 (br 105 (k 5 15 0x56d6d49c9720c55932cd174651d515364a529c6d3543551546d4e648c22fa5245932b1) (br 177 (k 6 18 0x52ae49556cf51c4cb26d7d5cd3f19a51a0c97095294c92e4cd32cc74f5a419d4ab5a7a2959a4dad215e8351e7f25052b5c892c48f19c873199638a2c58946991b266a3a339326a92a42996a7) (k 7 19 0x12e448ee7d19b2549c8b2454749c974ec713e97e5763a9ea2a1c51649d9a255328c8cd2ac6d8da8c9b29c354e20bcb92ed360f36b3653b254430e4ab354cd4649b11e8b1ed06464a5454d946c95354cd5183eae5151851b29c8b4652773))) (k 7 16 0xfab93258520d69266c6c892669807ae2b0d3c65a9e469da9209b2acbf6494e4a86694b252fca76094758997295863648ccb59d3f1ed5f4c54707d64d6132e7653a5e98ab2abd74ab837a3ae293c963afd)))) (br 133 (br 83 (k 7 23 0x83b88d3aaa469892a3dbd47ed248d30ca4c4446d571ed23669625292334c5c5824ca52a9ac6aa962489725f8cf5b1edea0acee58e233f122f536ac408bf4794c49b1ec4942a32558f53f4fa3047b4a8f54c8f51f5195297e3d4a54c5014e55117c494a5196191a04ab0491abb4e46956f51eca5669738a9192fc9b0ac7b3b9722155522e234f) (br 95 (k 7 17 0x4454b58d534ed73455053f5294751b0293349b08c4334c835acfd404b9416cf3f085609065c92e8b2a67e97232922b1106519f46997258a64a7a95ea556228ea02618419728888a58d5539524c341515475016ca7727) (k 7 20 0x5f2711c3e99a8c9dc5b44485aba4e5296260a121f55e45aa63d891bd53b186d9445734042e4c98a9ea7e8b6162f5454fd545a9404b99192369d5c1ac9b918c64c986469b22d94a4295669a32771ea889fab992a5c9b2469823f58669c9d1f4f21c97))) (br 141 (k 7 21 0xafd1d314fd2f475093542bd2e91b5c619826c94abf33511464d313d588e2649724a94a4c8a5324b94fcd928e5caa66c9415896964cf5111734982a5a8ea3298865962afa22a491a4ba14a54c4af464329628cb56135b454a0a7e5faa66497124cd9554cb9295e3ba5aae9aea4abe4ca5a4bd5d27475655dd3b28d232bcd324cb17eac65ad5d4c62a6a977524cb5bd8f4ed5f49d6324c9988a3373) (br 147 (br 136 (k 6 16 0x15b5aca5b4d9a31a0a528ea1f5724492a659ae6ac943e94666d3c52a2a388caaa86ca94cd9297265b0d2d) (k 7 20 0xb1a091a4ac053b169555714058269c94c33655b4f4197618087aa7a3aa9c3ec053d4292a4d9fab15448d2947aae4d9a7a6225b0163539618cb0a0bd4da46a72989fac11824b8ba489eab93664b0514a12acb18485324a5a79266c8d91e4934752d2548d32d4e4c8634753d3653b2657e28a5fa5e3f94ea4a9ab94b4855c4994758715354cd)) (br 102 (k 0 0 0x0) (br 107 (k 6 20 0x28d6238aa24b9f48d27ab9294d93054d1c5454c4f511c75609723e96239a9d1d5ac0394e46a5e9e99315504d52651914959501589827a97309) (k 7 18 0x5853d3d48d2e4d5424d94b4cb5ac6aa5a9e91a8ea032f4651515732cd330c972ad2d364958094eb18854b422d724ab2d6f3649b3d53f252a88cec93f48d2e46b3e996c69b2244a52ac2b34d875725a9e986a6972469b2182929b2a6d5d3db89013648d659eaa718697829aa26d655252d454a35444dac4d52ec5caa2b2b2c5898298a5a6aaa265a9c60c045ca5e123d6334f)))))))) (br 97 (br 125 (k 5 12 0x15134c8d3654aaaaba4898296ab653a7b1913d4654f6a9731b11b60932fd) (k 7 19 0x19b5929481525112e43351d354d99e90288a1242e92698c13d4d9424d58cc8c1ab194f51e98a167ea9327025a147535525205474267ab091a42e331b55d7122cd9524d35460a6697f294b988ad63f95734c1d9eab0a329caaa82a62a7859113f523415499385585b53e7c338daef4f4bc4c8ada36d35146302c8ed6163e36fd3d41ad4e3190e4194b0b668d95ca12bf1827e9b2cb)) (br 105 (br 125 (k 5 14 0x294b121cc92bd3153dfa6cc6c92c64d53d42c6332f023ac50e3b94e8d91f11) (br 83 (k 7 18 0x4b2949d224992863685a4ecd2050522c14aaec7e3aa0ad68d9124092a4753d10247a9e438e68ddec8eaad4d5861614f429123ab34958094f4951e1fc8c83554bf5cd1d56d3151c96c9c42ab6b994b1b82b04d501fc7d197ea220c5aa96ad682a4e9184a9aa7321ca147636b1) (br 167 (k 5 12 0xc182a9266afc9529482b251948c92a5aa2a327aa0a23e161f64677354b1) (k 7 20 0x1112db57465012bc4d9228591240abaa088e4a93a171ed3b46cd92749528450b544759d5e55d416094a48d6210169d415782e6687e60a3677a3a4e45c7c8719a305053651b1f4b1236fd47471a094252a02237475f4d93d4a553567465271f4b5aaf114bd05928a3a3ecd5fd5546c49d06adc2c6d24afd2c5014c84451d978f680c9d16bf)))) (br 145 (br 93 (k 6 20 0x24aa4942589964d973093d4d94f48ec2d7343d2d23b01334445ea84a029ea3a9693a8589b66a1c4d91d26d4d88a5a80abe15d1d85997570a5a8a5a66a3abfd1d05) (br 92 (k 7 25 0x80a123e9168d3647f26d492557d3ec92992a69228d4e4a54f4c1565452c549b692a8893dafa9e55d9f2549d85945939b2f513b2d14180abe6b8fe7aa4e979118d89b1fe1e3d54d4053d46d2f4e616cd08b3049d2457d1b64a589ea4aa72a6a5aa2bf493b46afa1684a924d9254b511514a52554921653a4eb9a229d3644aa6c7f22e9e978a74252551471525af05) (br 88 (br 130 (k 4 8 0x33d25011ac8b3f47a936a715159547a4c2483) (k 7 18 0x1112a2b2a4ea3a52509b34d46d1f43c00c9d4f215a522cd94650b3ea3e60ada22d2742c8f4ebd419cd729e228da4ea8a326093a878db3d11f51e124e92a93cb453996b98998cada3fa4e6ba5e84a36a3a7b1d404a2a7a96a82106a7244cb3ea8e8da0236880a3c9b5ad2f3049151d1d46c6d5291f42d47514f547489204472e6834288ca0cab4e8f529d452652afd)) (k 7 20 0x14153d0b4f48143d014db34772754728efd1fc8b3ec49ca54947f66a9a6591f165610b236ab24aac3014b64ab3a96b6ab297a9a96c754146c4db2dfa19c7d1d3d5614f48b4bd1b32d5f18c7f8783692a254d69e9028da9c19b291d54ea0d3d498587746d5f585195154d53d3d524b0bd5414b5f62752532d1d5b5454b61212d3f64a8da9c8b1ae42d271c4a1538c2a29ea45d3c7ac260ac1364d5)))) (br 177 (k 7 20 0x30596a0a524ca125c94e0847b47d7766d6b4f5366ac3d4f3ec5ae3ea6a3a96c445fc153b041d9d5752d3b5cd8f5dd478fbf5534bd5f0635257e16e3ea78f555549505292534f254994bd5fab8426ae3dc7cac8ee55c751153aa70b) (br 169 (k 7 18 0x4beda7eaee2d8e2a8972a3962092bf50abf2c5614beae8c9f66aa771b12f7dab6a391b0f1aea7ad69da32b994e8dc9c7aa76abc2c66a026a97268e0a16d545193f5aeab1dd5716d9b32d5f8d80b85a1e17e7aa1d47404fd504b93251b53df663) (br 185 (br 175 (k 0 0 0x0) (br 65 (k 6 15 0x2ca4aaba92dad7b65c8fa029e95eadaaf1d32cf515e8ea8a9daaa65a4b195340fccd51ea28c86ca3a9699a8f24a8cdac7f09d7ab2e4f11354adc146582bca4cbb59291ecd52354e829170f) (k 7 16 0x2649b1745b294712348749c5ad7735cc949d3b7e9f71b0ee5897719354f517f0f0a525499274d7336a229e32a38fe2764e96a371127688a8ebcab6a0a024695b23d3d93aae35d5b5ecb149d8f4ed118d91b87c742e54f7e8609aa852e4774d8fe8892d93a1e46a8f05))) (k 7 18 0x8fa5a7aa0af2fd1dd5708709354f514e57a8e4091643c3c7f5456b11a8e99a42acea38eec5afe7e9366b91643cbc4957959d5b3653d3d63a5cc9c14b3652dadb1ea3c964eab95e7eaff051573f6ce3123c2b2fcb12bc81364c17a94a4a9fa4c99aa4a1c4713284afe771ee3e828bfad916505514bd314f4f55254d4164e3f519555054748e91f59cfd165829893a265725fa0b7b234ab1dc2cb354f0b)))))))) (br 125 (br 140 (br 142 (k 5 12 0x1aa96956adcbca2c7cf529ccb5942af2d23d717a9fe8fac452abd3b) (k 7 21 0x32d3b2bc3ea52c6ada5b8daf546cab49462b344ed5d50d33594a55b8d52452f29d8a6c87d154cb244975895f3945494a6630aa6ae96297858a52d53e95e133a79fea1a72a9b525ba5ed59681e471515b25b9123bab230b543c9d52d25b532651166a2abb0438e28ddb5316a95e25c8b58936698623b94e9f95e339aa49a1c796545d2954f628873659b55)) (br 122 (k 6 16 0xae9b4ec7b8f92244aacb6a94a728e3fadab14a4b728e489163ca7e529632f163a3a3eb8c74af286a3b1292a6247bf53748d39) (br 142 (k 7 20 0x91c55312451b26d014e48925cee48a664c89a3caca7f85163f155d53922592a19aa1dd2563d4b23d434bd55888d5968894552f9baeca3a62993ba6e449aa4884d4dd2e328889aa7748d4a4d943649a64de2a80adc2259a489a680a2a4da9ccb0ab2ec7b4ba76458971116acb51b2148b32512979a612f694bd2d46c8f3294747d654052d9b91f4dac48f9719b936af) (br 136 (k 7 21 0x15d12258c3e55a8e4baa2a2d756d5d8f28d9166594e0c4935f5515bb54af2e4c9122418ca3b8e22c592b2c54298ca2f9064d90e22a36589478aa5e5c95f2d03c935891d4ee9da360942293f97aa24ba5a772657643853e5e45ac6359fe9d8f6489dd6e4bd720eac921c1b65e96a3ebb184b74d94ecd) (br 138 (k 6 20 0x2a664976775ed715ad5f195512455d565454c5654dcaf0fd99a7646a8e64d3c9b2e6b294e3b91a52a7664a8a2c6c7ac44bd4c8d1c4c9a7a8653cfd5166f23) (k 7 16 0x4b5a764c914e46caec3babc8b23ccb1ec62ac4652e49b0a52bd2f0194b9226995e772e464a6d8a10ab125c714dca524c777ec04589725292d1948f334b926c774895e2b73f47ccd25d2f9c86692269a6e52ad244b14b1194b9a392f51d3732cb1195931b)))))) (br 133 (br 153 (k 7 19 0x5547aa3258a7ea8916608f5ae96e7e8b74fd76aa88b444a2d248d3f4c9214c14d9193d5115554f4f47483aeb1a8c98aa49827eaaa7f97611ae6c7aae111c3d9cc52e67e1b242a5cc13f69e1567aca5154651b244d919a8d8ba3ea72aaae4fd47487052cfd053d45f26c75174b9454fd41aecee22a8ea7e5dc44c15256e1628522c244672c56f114e4c15254f43) (br 83 (br 87 (k 5 12 0x265014a4792255553d6b234fd26e2791213a9ea34448b) (br 136 (k 4 8 0x1bc853d5278ea2ab1ac4a3) (br 59 (k 6 21 0x8eaba258f64d8aa7eaa2b1a52279eacd22d312451548cff525010f614a98a6e91a7e4d8f71f216028daaa668d32045148d4f1bcb74892314c8d4c4ea34e92c5) (k 7 24 0x9fa9eb5a47398ca62c5264d5075459a693a7e4891e3c9471d33447c891bd4b49d2380922aaa36fd315491f515589aa4fc898e93660aca66932851a6558fa8f8d639a0aae9025287d589465cc811e56d4a48d5850529549354ab25d239c86f1e4a5354469163d91e4bac6b1584b0c9d392ae3af5)))) (br 167 (br 71 (k 7 23 0x2a8e23b92232a2cc12647908b4fcfa118be2a9231f46555455567e9aa172f5465153f5555292745555465013f56e429b260b4c2448b555564b932b9a965bd8c6493242982338de25cc930501544fa2eab1ac551295372dcc17e91b230f5305514de469da2a88ac63b9b24baec55982889b27e976a3) (k 7 22 0x1fa8b1f4af28ccd4b9acab2ed3f116648c2b6a467a8ea7d192cd55a226c8cd5c9aa48840972ab25d764693218a6992237a765c9f49922c8d579fa770c727116a29325d8669b25d887572647f22c6a932a19b245cbc7b3b9460a345554d54048128d0a6096e27f572c4995448b2dc971bca3578b72ecb159c9922c45b2527556229b0fa4ca325d95f37)) (br 174 (br 155 (k 6 16 0x5ccd33251b63571334a331562a8a5e269224b91d459329f9a6f52dd5554c4753262a368f8c630a024b8fa4197677176d90b18e9128091d24546a9aaa5d830a2d5554506af) (k 7 20 0x55ca306fab96e6c91641a3a4c99280916b396f872ac4752c55d672de3b113667e61e364ba2a28b11464bb554d952e5f4323c16262a02b199ece358f64d95e50cc52bd514056314d0e5195706266b4c7346d4328d514b8628baaf156bb474c90daa5544ee0f5225928c91a48aac8726c559113d5514052e37849439a6b1364c10834baee8d8e260abc62a8d160a35d916589a76726c52a1c3e9dcaf405331f)) (k 6 19 0xb94da3ec6aaa8a9fab18caa88f247aa6bb4048534ca32dcaf2ce0c5215068dc7caf59d5554d2e2f94627f1f55523939a63f4af47d1b4fd559b9275b83d51936aab6d2dd1e8b))))) (br 127 (br 153 (k 7 23 0x9353c94b758a4a469aa1890a3b9824b98aa4a7210ac1244c51d4972acb14d9b25c911475074323d470b92c4bb1d52d88a72aaa8ea9d3d2748c244b92c4a7b18b1ac5255956d334d935672608a52c52361c9733557354632ae3a13d771f) (br 167 (k 7 20 0x534b9464db14992e4cb3648b24436b34fd2864bce4d502e628ca6c9aa55936a392eb109731936bb02c5536565ac6c056f565515156d91a8e65c15370d92ed6547ee246a5a596aaa98e254e731906a99b431cd225da764ba3e58e8f11) (br 146 (br 140 (k 4 9 0x2de5d91e65a7691a533f19662c6d37) (k 7 20 0x873f49d3b47c934a55146d49a3a3a6a8e640b123d96e4c97266a024997753444970af5255744547a1a764795751d6758c8ddcd3b2ae48ae28e94ea19329db0aa4c8e3e4152347499659514a5533153b50ca72e4992dcaf9b9dc60976aaa0248862abc9912ebb29f265b8ea47e2255a2457946658fd5c8e2449024c9228888d6aa3a6520a8fa92a8a7248daa4c9fa52906558ea20d235ca3a889769b)) (br 174 (br 140 (k 5 10 0x15e5bac5374feb6a1a22a9b351b12d47d22c532cd9) (k 7 20 0x14554ec33726c53d952d4e547565315bd0115963d7558cc5a1aa29d97680a622aca2a8e47d9d6d5c5759b957631164c9ab3b55c4766e62ac66ca02aba8f43b09974d9712352d59531077b0acaacace98c7440c06e71f0eea89fa9ca62adaae4dca5052c6b9aca9699a62a76a3ab228f61355738f926478d598c6c2a3616aa0a4495655c971152d47d5152d3b51d635896e5d9325c99b11)) (k 6 13 0x4451b8da22b6a0a7ea629bd551f23454eb632e3e88a7eb7a628dc7444922a9a36a4aa2a598b632a74718b01))))) (br 128 (br 142 (k 6 15 0xabcfd4b4c55957d6122c854b4b13241d562a3afab39265191e5597750d47b091253ab28a93632ac6ba4fd3192c7c92c9d2f) (br 174 (k 6 24 0x67481645676f54f135315945d514892443e8dea794eb391eb118b8950cbb2652532561364b94b515) (br 146 (k 5 19 0x52cbc31a8902a3b0a9da869fab69499262aeabea72305394a4ab2e6ca93c7cd9) (br 130 (k 5 16 0x53cc90c15397258992c898294b2aa8cb58d23559a7a6f23364af) (k 7 16 0x49ca1a46399a65191a42877117632bca323494b244596a4e9fd3c96843a3491214b191a6ea70af28cbb34c7ba78a55396b22539585454be8a3eb2291aea48ac252ab25d92f4f14e9b58897936b59564b927234dd72fd010a8b50e9e4ca6f6320c938faa626e5552481314d723ea8961968b9b2922ac9faa9a9242d3ca7116539064c95640ab23292eb13664715))))) (br 136 (br 147 (k 6 14 0x91325152964ad7a7a8e49a7ebdb34cb1321d5473651f6694a22ae45d1f43e916b15540c93d56d55e671f58c752d) (br 91 (k 0 0 0x0) (br 143 (br 142 (k 7 18 0x226ce8b25ccd1353b51c751847d495754fd191926aabf334eca630936a3aea8926d4524d7532c7951d191c532518fa21cea2662abb2baaf29c20d5ebaa7647ace399566492221d164b93fb19475390aca96d5855d35c25d0e6b94e4dac6cad1445cec55ae73f55e66b1) (br 102 (k 5 15 0x22c9b266cb631bd47017318ee9f91e4393641d8d476a8a1dee5ebb12f5588a4d9b2b9464a7) (k 7 23 0x7a9f4a74cc99454d9294754948b34ab904c94a7ad75495b5655c94e50d334ec752648322c871b445a5ca719425d8759ebaabada53bd5622cf5d0529f91eb39624399629906b992e4d9f4772fb25156a76ad8c7a8daa8aee9dabe40a8ab08fb5d5b51b4cd736a94e4ca322a9b28adc458821562a8a52f532cb95b4fa51acac9132a79635b5eaaba36a89469f94e4be4a5aee650dab47))) (k 4 11 0x4cca722d726c8ee6595ea3a773f5ad494bd19)))) (br 140 (k 0 0 0x0) (br 106 (k 0 0 0x0) (br 130 (br 141 (k 6 19 0x1dc71294af5868eacabe9fa9cd963cb958cc94cc8b0af6b8ea42a4e1f56d62922c48755c8c564aa23d9b32528f492672f051b2c7b24c7d55ebaa38ee244d75388d1ee4b37) (k 7 24 0x4b4a324cd329ca5365332dac69126289a42992a89b325032c55599ba5a9fa5ea8ade499b24686b997295f56f1ae64cb4a56a5371b49b94ac2b7ac496cbd513645ba34fda7a7229e69a7e938eab7aa29b91a459fab154cc54e531539763d5693f54f5c52f545493664a292c8ab2d4a4a53ae2469fb4f99c8d5d)) (br 126 (br 138 (k 6 14 0x1318fa869bcbc9132c99a771d5ad5151e3e3a976978b3c752354c754bcbba1842a4475565512ecafa788e9231f2bcb725d274dac549) (k 7 24 0x143262a1a4ac3912c15252f335235840dd334c8de45a4e5388a46ae2b08ea5ba364285d9744529c1ae46b3aaa2e2f559d3f14a775551b51d3192892a865d96ea3dce667532c896095e1165592e7a9a6a38f71f5551b1168b25ca74dd474e55768d3f2ad5f56686b384bacf97b9822e6ec1afab3956a3d84a757d59b194726da632c9b23e375d49c584d32255d25d738fa8eaaccd631d2e54f)) (k 0 0 0x0))))))))))))

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState 117 238 (0x300080000000000000000000000000, 0x8400243a108400000000000000000000000) :=
  (br 144 p1_0 (br 149 p1_1 p1_2))

set_option maxHeartbeats 0 in
private theorem p2_0 : ClosedState 117 238 (0x400300800000000000000000000000000, 0x8243a480000000000000000000000000) :=
  (br 100 (br 128 (k 7 20 0x1252d49b129544a54f52d9283ea6d47254711b56b2322ca8cbd5f49d0748c5751d2f495495a9a6a2a2a96aba1612e4a3a7a8b2d2d5253055d4aa9a579173543d1312692849a650f27d251fd0a52a6aa48572ad3527caf49d6a58acc5792abc9369ba8f2d2fd1d1b4b32bd324fa92588a492aabc8d1522cafa78ab49caf9295741d134dc31c9d652bd6aa6abac7) (br 138 (br 139 (br 142 (k 5 9 0x15d5649b52d2f2bc36d7cb74b4afa3ab24dcc4b9cdd4d) (br 151 (k 5 9 0x2aea25baf73b4d69ab8a6aa596a39caca8cdd4f27731) (br 88 (k 6 13 0x57523534912dcb506d31d265a90b3741c4e8956991f2b26c32b0a4acd5272bcb3255a63a91e9a96e4d88588912222952bd3714c89a8a9a2e55b2d) (br 187 (k 7 21 0x7f5bcaf27d4683d7c735d43ab4d93a48af9a6a7d254ba6cac835b5512ad1b172adb3a1dc7f27d51616929190688ada4a8db3508f5590ebf8de698fe4493a4d869ae57f5b4954ed512255a27c8922cad57cb40d2b79fd5b5198f37) (k 7 24 0xb90b93ba4e9d31c22ad4b31b41bebe27a6a479369515da49225c95f2dcff5b1dd6326c8f24c89214874ee5a52a96b894f214ad31c9b29646aa851a946122c814b4ad17c892742b5464893a63a548f1faa394aa58e291ae65614afd2ad2d2dc163c4ab66323e5a959a9354b54b4ee4e694b728c5596e1faaa9d1946d2bc63ab49b2c6854d4879888349d6a9f))))) (k 7 16 0x4bc9b2bd1b4aca549d430852571b49d5f4fa1eb32dc912747f3f4bf27d2f1c4d3afac6979a639a8659d3c9b49e56126a4dad5d6396e14995a4eb58daa5254b32dcab9aa2d2312a3683a5295e448ea7e8a34bcb126caf49d4708e588c64d8e29f03f2395aca28ea7ab695a5c9126cb1574af63966b5)) (br 88 (br 139 (k 7 18 0x15aa498e9bcb491ce5a952c83cfc7529a4e827ece3aa7f4996906b6a26aaa3ad3053d2a7a966ba947492be5a122951ac7328caf9c96ab725a89a9e7a902b8a732713f36a9e9caba95a4e7a888a155d49cfa8d96d96cd41f6929ab027aaa626b074dc9ba6844ce47d31cf55693bb683e439a65baa69514c3eab4752228f2249b18493a6a4daa6308d2c10177aa8ca9abe5a1fcb726d2744d3b51) (k 7 17 0x9d91e9aa7c4d8fe698a72b50d3743c33c0cc74ed4750caf54e0ea4a6eaea562baa19b48f26d512053d1d6368793a11e0641c18c7f26d224e9a69f07f23e4657b1ca8a469b97f0343cfb4f44c23e6a42a8e3696e4ea2611f1b48ca320c3ec9d5d03f2546949c832bc6b3ea6c888dab72753e43caf5955b10693a2651a7c4aadc9d26e060fa47c9d8eb5)) (br 139 (k 0 0 0x0) (br 148 (br 78 (k 6 17 0x34d4b57c7b44c93578fd458b23e97e5aa864d92b2b2dd2717e196895247755c9f30b252fd3f50d6e2d64ea98a9cfd434dd2b7e8b72d47f3f48b5552b55d2750d3703) (k 7 29 0x2369aa6e87a5e9592d1ed5d4ad2f45a3a59a7e45a6e89a1f6d54585595551557940d5d4bd314752b4ca54bf2bd3d3f412a5dae87a9ba468989a2be3aa51848193e43a4655a267d0ae7aaba4788a9e956938f64d9033eaca979fab50b331cda958ea698f691a5e559365baca14ab328cd34c52f2ad132de3a5793e1690f928b32ad6b49d077ea7a4bc40e4a44a1e47a0e9ea5e8ead64598e4ca26af49cfa93)) (k 5 12 0x54e4aa8ac2af907234c51d41d2721e93a3a9f8b8a7f2548d5d34d3f2b26d6b)))))) (br 91 (br 139 (br 138 (br 147 (k 1 0 0x5b) (br 152 (k 4 9 0xfc8d4d44946a924fa5e4b6b69dab451ad51d) (k 7 18 0x528e6ad204d95355d1c4b9028a554d0c5724daa222248a5562565515357956cb4c7a229dab645cd4b529e408dab696256a8e498b53f4b924d63204b6ac66aae827ceaad966b92844507f4a9665c94258d5e51ac4d996d251d1b25ad2d4d46358d66b122d492bca5366c24081227f43d6329c630fd665195eb13652fa7836a4c811fc7312245ab6b329d5a5a94f255513664737))) (br 108 (br 90 (k 6 14 0xe0686a3c7528d132068994e9c9468b1168d89a6ab3a82b0a9eb9a7293a461d46b5bd3546a5e77137b6a5e4e882529ea8922707) (br 82 (k 7 15 0x14f252256122ca89133501d525371953a9caba9ad042049122d035387b479423ba0e44a7d114d52736a82579464e8ea5c94247ac41dcab89a9ea6a96b79a72f26e45a5e6993e51a0e8d17f9b946cb95b89a5e939a71d) (br 70 (k 7 14 0x4d48f4bd3f2ba96a7644a3a14f23474a322d3211e814ec654756229e722967756d730d28449a4681c74894e5414d48f1e502b0a7e5c8653d517371628e92250a724e45356c91409724fd16978994fd8d52c8f2bc6f4bcef132729f922888d6a89ea08b5cab6898de9d226990e6a127cb19694707) (br 78 (br 142 (k 5 16 0x1de8238abab5a5ea3af293a765091ea6c9559282a3a9a9da9651cdd2d) (k 7 17 0x18929cb92c53b162329eb3723c22a9eb3c9c8913f4bc774ddea448f5a8972a6a8e0dab11dc8b1769206e9f4dd13596b32d11687aa2449ea4593ebcae49fbd479114992265a53ab29d9024b64e0deb928d513d4812266f4108129cf64f9667aa7652d4bb2a26ad9eb3f6946f2272f34e9293a5a9ba8e24f813d499a88114eead9662ae15951748158c652643bbd68325)) (k 4 7 0x551b47f24aa1544912c549))))) (br 59 (k 0 0 0x0) (br 69 (k 0 0 0x0) (br 88 (br 168 (k 7 17 0x26a96a0e4c9267f4bc0287f96a7e97ac63a8aa95535ea2553552b04a106d3d49b43d0946a9221d4a4993ea304dcfe8d4a93eaf055369112261a4695e7aad42da12528da4d853f027aa0e8d27ca526d490da4f9ea26a92932650959849a466149d0d1ecd35a52a9d0957aa26329a6b694aad) (br 87 (k 5 10 0x37a345b185492d4634b49d2e41fd26888c637a2681a7695) (k 7 19 0x11ab32e49529c732b46f0959aa469c93f092ce929d93e839127a8ea93b0288cb4468e64493e9324e9aa0e9692a9d926d34744752d40d2a435071bc7340d1a1ed4a89b04a108d919a68e94140d4f284959387f53cb35d509234a78f6a48ea43a074149e5a9d25a4356d13cd38e8ea84a6a488a1a7aaa5c8c64fa0ea490352a8c5a51149c8d4d52a39a06a089d4f946b5))) (k 6 14 0x4134d1340c46a44932853e59a6a868f5409a6498a23c88eacd1334c9328d2a13e7b52b041a69293e86a34a55992656ae44892a3d91ab7a8255946b5)))))) (br 129 (br 108 (br 145 (k 6 19 0x2da7da326ca35dd8959d514fc4fe7a8d4e53513aa55153709d43a6a9e946595124f51a28e6e4fad49da6a9b94a992e49e84da753d535519fa6a9ca762769f4e5352d577aba6f25) (k 7 20 0xae4e93659cfd5f24d3ba49329b93b9e94f0f51d430a5aeb2a37a1e9d97f1127c4d51a9ba8a9f94a61d6b43d375384fa353d27535a085661a94a6e89a8216a749b5ac9c286a6c3d6715c7b52d7f26cb3bb94e5cab6a0cfd3d27c9fcec9da825ccdd274e87521ca48a2f55b56a14d8794f771bd3959d3b56d2755d4102e9f4dd4b25)) (br 148 (br 88 (k 6 16 0x6121e9b244c12bca39e93e8993a468174aad52d093488e61833d4dd4344d6a3f946a715da290e9ba7e9da6aa1a46595225f936990635a9463f932f5) (k 7 18 0x2767e9baae4fc942953140abb4151c3a92a288fd52a9c222952955b26d1a178c618916369fa4fd274ed3dcba1eab85e93a26a19dd4726e575134c4a1c097e44a7a6d2ae17a4e89a8e9ea7c7aaca4893693a553a274c1cf535254fd2355d32d4e254ae9fa9e9ec9b504995dad47f)) (br 93 (k 7 18 0x27a8aad1bc4dd5a37c34c12b71326e608da37cc5572d4a543cb2c246528489274999f8be37a6eaf9969d8994dd5f163091bc77a8a620519f93a37ad53b9ec8c2c844d0e4991e329369d29479255825093325) (br 88 (k 6 13 0xaf88a934744d37139304a343d375393a147134dd3b4f535a086327c8f2449d26c955ac9c14773a48de1fe6e4999629ea2b5a1e236c69f91e519222853eb591ab52b49d2e67b23) (k 7 17 0x8e4eb399649c341ecb35b5459fa4e37c4d3750d6f16b110e23f9728694a1d8be378a8d267e9b92665c8ca324a609464496a5095a84a229ba622883e2aad64391a44ad52d16ac11fcb9544a39183fcfd272e61e504a08f286a7eb594ea393f272ae9fa764da1f254c492a763f972a8873544651fca324c6f494cb4fabf234253b3d))))) (br 134 (br 131 (k 5 11 0x28c931dd3f1b2b32fcab2e44d5614fe764aa2c6c9bcb5b4c1cd325aa7a4991727) (br 145 (br 146 (k 6 14 0xb2a6a4d96aa89265e65a65a1e40c054917f2ed8d52ceea7ae3470ae80b064f94f69525479faa29d96a9ab6537) (br 90 (k 7 15 0x5f2229d913512b4bb28c8f14e8894656a9258ab265cf42f946278f637a9f470b12255943ea2609ea4ea550113f6ca76544d953d3d5b67ebdafe35d24cb59e02ab9771ecd953e8e1126ccfd8951d6755d767708d7aa6aa88ea88932388ee1ac359327729e021edb29f) (k 7 22 0x2032d4f96c60e0277444f50b94fa8a26ad627b649d8e7474dc34e7e5193abd8b091289b173f16d6753e8e9aa6e0f65b4dca31351d1557b3d49d3067a87a02499961b402c769b936388afa05899fa8ea8a5a37a7489515b25c9471fc49ab475234912e4cb3649e95a7a9129d2953ea72034b66d654fd4753d011546327f4d2c5112771d2b3376ca6a29759a8a8a4a8bb569515297299))) (br 137 (k 6 13 0x449625795b3727d5b50480a82ad95b3f09d2c4c19bac25295a3bc74b51615393e6cd148b1b33f4dcadafa72a68ee4995a599966cd15395349d5ae8f27169544b55ad396c93e4694f25) (k 7 23 0x59a76d91dc9528cc14f4a72952509b364a559a96ab8f63ba2227ca3404b32044f91a9f9626591ea8a74631674ea4c770eeb92b495295329ea7e9ba74b11d45325ab928c9b1ec93304ad254a54048e902ab89613d463792a274d93d473599964d8f64994b6b16b52d1d364cb598f6cd92656d1d4e13b255728e8ee65c04a52b5161966c94b6b4ee4a4fd471dc229b23ba8d6b27)))) (br 154 (k 7 17 0x1165193e9e8a63996649c5488ac4bb057a8c9f4fcb14aad54130424a88a76b93051a2628d2954b4bc7e94b255053b4f8a31fc6127cc13d4b1264a74dd254a8a35ac9d63424468f56c9728a9623d4a728d4a84846c046d2c49eb64a75a89f23525524bb4fd2f5450105758b1aa2ab29493249aa25d94660cb448bd52b23) (br 93 (k 0 0 0x0) (br 159 (br 89 (k 6 16 0x11d50d3d4dcb92b5314947f2349918cad2fc9b22ed688b061376c9164a96d3b2fc9b4464aa7c9d0908eb66be4768ea8b069889d92a1256c4c358ee43adeb58e64ed0f524f5444d92b51689a8f07) (br 137 (k 5 16 0x1091e4891fc9156d5d4bca12bd314049d4b47722d25) (k 7 20 0xa752d3b5849b2d54f1ea4a5115869ed1aa2808c38f69d294612249b2c5b2508752745d1dcd9235014e43a8ba808d63b93a6c91a5249b285113648d5469f3d2b56a1151d545474c93d5ca74711b495205292641de029ea9ab529494bd511284a5a9c1dc994e942528daa8a7a5ab649ea0235932509b28ea5a60a6e4a0b562d5128692b0d1c891de132322307))) (k 5 15 0x45a82a5a6256a229cc1d2529d4a588e250946489ea2292a9c972a1a129895b0f))))))) (br 85 (br 93 (k 5 14 0x2b4bf16b51574b516b1528d2aa085c912953d6464094a6ccd49ea0f0d2750f) (br 99 (k 7 16 0x12344c594f49126c3da1a9e8be691148d216467ea267aa9c13c04af2641ce2e4f52f17d3f9197e59885127233d5072fcb33181d4ec5b45c3aade4fa7e89a9cb322e25a5e45e0e40926438f68ea545f698a7bd5154a53d0fd1307d578be4a94259a9f0746ac44f9429691a2b74f5bd2f095234e62f8ce4892e4cb4d624d93101da793f233f49fc4cf55397ead) (br 95 (k 5 12 0xad50d3a4d96231a6a839fa56accb9294839364e94a56a1f0d) (br 92 (br 126 (k 4 10 0x39a5eaaa7a9896653a8689c5553) (br 161 (k 5 14 0x1014fcd9494a5a7a925b67e87a6243e263b8ae25e0e4aacd2f48cad) (br 154 (k 7 16 0x7c9f42483d3d2f4c446ac2cda5e934f4b308d5aaaaa0a4a9692a5283bade59a554114ca52148d8ba5ed90de498ce2fa2a51d0d969a6b1967172651b2355d4252a9e93eb111ba4a4a47a1a3ea7aab93ea70fa96c041b33f535394b602a49838aa5e8baae4994f23) (k 6 16 0x11b4955b4f4ad41cb12551510f49cc52315a3b9265391683897a4d2325a8691a4990aa694ad928eb129ea78b8952955d8d9324891b4f17d3f1dd3144d0759b4c9f)))) (k 6 19 0x27f470992093e899324aa3a8691d9f8ce85588ae2f85d2c49b4ec1b9bc9717d3a4694a4f55b1b29f25245554d48b226de1ba7e8993e2f91a568ad8aa6233c5cb7a7e4594b07))))) (br 88 (br 139 (br 96 (k 7 25 0x4b53948ca304d44ca35995e11d2a83a342724aab7615c54d86a56a7a8289a0696c9c95b4c59d4d28d3b5d61ab491a96cd65a83a9e26a7e97a069b90e3aaa63493647826a4c9b46a72539125a8aa9a92a568aea4c8f29c9b227034bcaf1d4954d54a0934bd6354c7b26d2a34912568ea51cb493ad23f94aa68ea2acd5eb51) (br 77 (k 4 7 0x1028893a95922b2d248d) (br 90 (k 5 8 0x89cbd234acd6818f641ada83cd40c61a89a2a95c9ca1) (br 92 (br 79 (k 5 14 0x274ad0a29d4ed1118d1b4b68eb6aaa8ac9c832bc18cd4a1) (k 7 18 0x4bd494ed2757426cad554360e84a9229a564252b5351ea7a4eaa8899952b0bc53a3a1a56ac69fb1ca14b58d1948d555134352b46d07a39b21aca3a4c8f29289aaa3fa6e830ae49a352a05d3aaf0419ee8e4794249a9c52a8caf9a69aa8e289fc732465a2549329c6f429325094687a9a5284b4de49a6e9f94a9da1a7f13b37b4d3a0849134c9d0de851a663a2693a568692d4353a18ce74743d1ab3)) (br 99 (br 138 (k 6 16 0x3f9f4bfcb4b32d2d313b3e94296a155526f1d5344ed2d445074ad553fab456e5abf88e9d94ea7dcd232cd6d166ad2be6e97a3a1ccb334e568d12b27) (br 168 (k 7 18 0x4107f4790e4faa6ad9f4b328496844e232d48cfe9ca5e1eb0d4bd139386954d474fd274ec9f21c7b195092bda6950ce9321d474fd8d4dd0948d114d457c34ca23d2343511a7ada3d8e697aa649cb55b5acb320d754444aad70d1858d7a82acb53f31b351b4a14e60e8d0d31c93e8891e25b494dd0d91a5ead) (k 7 18 0xdf2740d535257b4dd5f34c42c9d374fd654ed7b4d50d32a92594732bdea0d31facca7568b3a7dada764d2b0a727286a351daf906aaa5618c834b48d14f4f1272b9a90d53d2b939a67b1a69a8fa938ea0aa6f1ed4e25b271f4af5092653))) (k 7 15 0x57275134b4a727f518695a4eabea5a5a8ea2657c53426567f1464892a3994e4e97c434954b4ff4f09dc6d1d44d2b53d5349ca7528428e6a999c8d4a93214d3a6f10d474ad275512946f17ca78d9328989920c9d295469f)))))) (br 79 (br 77 (k 6 16 0x959fcf524d0d49c6d55cb329545295015390283a5e7aa56a0a7a84b04912fc47892528763690693a026092a53ad408c814754141c654bd0960a224c8fa95a2aad) (br 105 (br 83 (k 5 13 0x418fc914fcd9444b332c37a9296a149144475294ad1f6a71b11da3a53131964990a8994b23) (k 7 16 0x934e8de88912cb2fca5222aaa3a40a26868499f46f2cd3a1f50d5291118e7d2949356d05230958c6852949d1ec9690a20b2cde58d4d274811ed963dac6a693a6cc8c31c6d0d1cd3f2fca53ed3c44a269fa9eaaaba2cc74895154d4b54121e569a880a6a7d5b457545132451d5349d91a2256a642cc959aabaa79155551d204b351c2fab48d9969ca565632d4754565918a3cacb34b62709)) (br 63 (br 145 (k 6 13 0xb94ad294059663aa26f4545b4ea5252a369f81f60d3c8344c9fa522158eb39423e881bd4856594a5ca2641a9c95b769f942bf90a9aace65a36a89eb09) (k 7 22 0x84a2212689b2cc153cb342452982aea124c92ea3a3b12c9cad4e1f9423ea024990a31906898a144ca320d8f52c9320596c39665cb064e94a3d54f2cc891952b2b49d1bd832712740efe95a9f3f04227e49d7caf5ca2a9498f070cba8b0e4ba121eb834b66aa7c6c59a2240a928aa526598e4994f41d3f9582f2752981a3a9384ea0d032b5333b)) (br 147 (k 7 15 0x625c9ed0128cb325c5b226aaa565296640e7e41a5e9d92e9ad043d90610a7b55d8221596599726c922a710660a5652a2651ad5014a5134bcb996aa24a85c92ab3cb551a794a9f9824983d68e4996660ab51b2943ea0252cd53ba093d4054f21a952771b4ad1328d6a63) (k 6 15 0xaf15b5f92a5995e5c9464250d65cac8acbd3f0b3a7a5707294b9418e648a5659946a9891c3a762556a8392f1b10160a36519065c9326c9ea658b98492723))))) (br 151 (br 99 (k 7 12 0x22a9348c870fa6541cad89a4684a9e7ad449321c971ec8341d1aa7837c4d295254f1ed074a87b56b4c5aa1223d234b69ea3ab6aea833514d16c8344cf54ba82bcace143015452925b4130555534f54f52727) (k 7 16 0x1093053f13a8495e21e91efd7660a6c359269192e84a35470992bca52b49d4990e4d92ed3caad69f9b24295e8d9a6939267a92e608c12d71a2474f405634e53746d494265a2c6a9ab6b795e4998269aae6c9eb2b4b6bb35)) (br 145 (br 99 (k 7 17 0x29c655350944d495b4ad4a4a89474def2948b66f19c7f1ed3706f9e8ce8d2549bab5875397695846a9d2b18c8724497254a12ed6a2b4a4cad85596135f21a9ba92538a780961a3a529ea56ab9a73f0848ca429a6ad404a14a4953faae32c5a49aaba152949cb55348d07f4b8fa4c95a4a9ed4e9f893cf52d53484a350d2b4468ca488d27f1964247d3fb1e8090a3798d1f4f) (br 129 (k 7 14 0x18c9b24c43aa24aacaa3a524991ea74244f69e93b0637a6ca35a93a438c1544236a27f4b52728c87538a7a3a12cb25c4fd6ab5a6e9aa5ab6a8e4085255b514accb20d6526d3584a7abb14f4249d296be93a7e6ca7a9a94eb9) (k 7 14 0x11a2aad509253474fc4693660a7e94a8e47d3c304cb4dc9323e5280a9295a12a88c1544d934c1f56d234dea7244851fc60a3cb925e9f35095234da4e91e1ea87a3abfa549d1bd475d9671fd0f23c54c7f51ebe879015467e47b054e09c6b29c7b2761ecb04f19c6f4dafebb51c972a28f5a97206f538c65196a7aa76c12e69f0d))) (br 73 (br 135 (k 5 12 0xb9436824ccad1d455512832780a529ea824091a29d723eaba4c92b5dd4d09) (br 71 (k 4 10 0xad40d0183a72609769acac9d4a51547527) (br 87 (k 5 10 0x869765c91284c4c8d638c62652a6091284caca70a3a77372765a95c0c9b) (br 63 (k 6 15 0x40d134ad2b44d8e699f4a526cad41c9d4693a608aa2ca528e93693a26b31b48125417d074a8958690d81aa24d95a8993a9920689aa269a7259a3b09) (k 7 23 0x10d2cd4ea0c9d491825c92a59cad074249d90d1cc8926d4d3d463a5280936a72753d18e9ed057f93a6e8aa9284aba639b25da52a590e869367aa6ea693a994d48d63cb324e698c6a493741454afc265612b5f4249d524bb899274ad092952944cbb26e066f))))) (br 77 (k 0 0 0x0) (br 67 (br 163 (k 7 16 0x6395a6e89ac641aa6bb29c27ed32ecbf2b5323faecbf28d7f475372852d4fd138494a1a665c6d4eb308d18e36b1946b9abe8e93595895b2c972ee270d0cb6995a50aa65a8f639a7e5b626a8ac69d97ec70554365653a524ae264e94916b96c34a0c4c434249d29cfe29241aae89a56bb29e7f03) (k 6 18 0x20696a0e8e97558d2d95a7e868999aa2abb2148db2c912748d3043191a65a1a8da2ab52568aa7ec7202aba2ad3)) (k 6 12 0x5046d2e4992ec7f0c6878fea79115c88193c0cd318d763f93a60a3646a4ea79a637a5451d3781a524188f93a3a8a9a6c7)))))))) (br 93 (k 7 19 0x2da92c0d0f41cad475014349d544fd454c19293a4495a868634353f95a0e8aa3a89a1e40cb3434c13f9fa8709b9bc3dabd5f456562ccfd898998391d87a4c87a6ca710d4acf6928ee34a3a5fd2b5e5154051d435365a979a1881a529ba866c9eb3f9ac8c4d95a8e9fa4395e4ba6a899832f) (br 95 (k 6 17 0x40c81966879369d4747b1fc1b47f21cb38693a4d8772156b2741c9b524892853e87a9a8ea5e40c04ad03aae49d2cc91284815748934d3f15) (br 96 (k 7 15 0x495394dcfd13e9348deaa7a26568a669c5c5f51b4756748dea57a4b0d1265790b3550ca7aee4fa824e9fa8995aa1c0c9593624a9f26d438182bd0395a6a9b8a7255cd071428b49887a6d4f2bd134754f2912320c653695e4aa27454944d2556b53ca6a8a92cec4da4d370954da6ea7a9c92abe1a97a8654d3b5cc8b4dd4f1469b8fe3a92624c7b538a74ac8c49c1d2f2be6b01) (br 92 (br 128 (k 5 12 0x46a2c979aa7d432553f555134e54543d413b8b528e765994e24ea29dd270d) (br 138 (k 7 15 0x498f64ba5e22d3eab96b4d556569ba3653d74137bbc5c93625464ba465a94e5985093aaba46aacad1b2d4a74fa874901dc7b8b90aa33f4934594f25d2f364754a94e45d6600f9f4923d91e978828b25c8d2d4d929d3f35) (k 7 17 0x20a7cd32648524c972b5394fca71ee2e87a76a287d215454fc9cacd1b6992fa1a4648ca72846b4f8ee1f4a71355540c9d93827c97b8a4aa49a6349f4554a88b27c772554348ca74684992e5d13e8d29ca32151b48e6ad9))) (k 6 20 0x1498b94e3790e94a8a9aa871544d5b10758535a391e4a91245dbd475b5514fd254551b49c9d23692a6b4124b1d8b88ea564a8924dc6ca355c8f22d3e3e91ad91ed234bc93)))))))))

set_option maxHeartbeats 0 in
private theorem p2_1 : ClosedState 117 238 (0x400300020000000000000000000000000, 0x8243ac80000000000000000000000000) :=
  (br 135 (br 91 (br 134 (k 7 16 0x796c97a5ca02994f58b44d43a3a6eb597a5892a9ca8a45a9c1eea2339164c93a5092a1368b40c9d58ad45e56ba3a8a4b85fa64b35c66e19e729d89da09434e55e4dd1657d415e5932bd739ec74596865092a8ea8ea2a0650d7725d612867a23b432549ea9cbb24d364f89b1dd495153d5cc8c50602ba95e2829bae4bb475514ea464a880a465ddb4a12756b25) (br 129 (br 145 (k 6 14 0x2ea8f31365394a4a8af4a12c48d09d25d95284632ed6b3d29253a62a8a6c97a8e992e49e972b59369ca92263575dd39b98ff25) (br 146 (k 5 14 0x4bcb50aa4ca4ea0bd53a5aada9cb64caabab6ca48d262b6a9ac50a0a75b2b9157bdabab1b073d) (br 152 (k 6 14 0x93a8f6b27d414ea7b29584a90b54e8f24c97a4a93e57aa2bb2e4615492556ac51765948d504b5a393ea72d29b) (k 7 18 0x4329cb522c9d2f4afb145396a45aa33d2d68894db1abeaba7293b16a4a8f3d50c9b5a976155c1a8eb7bd4bb2f49ba08575b3414c89f5053d1c5134e98a3ca72469368b2f547254995c8a3ad56b1fc952ee8b2f173a39624ea82978c4dccbf2256d29d419b96d4dcbf22545506aaad8ae9164fa743d515471bca75b541a480e912b693646ad55927ca75067b29)))) (br 147 (k 0 0 0x0) (br 164 (k 7 19 0x27d3d5ce4aa1a769ba468aab29894b5385a4f61216d629d1bc8491e4f51658ad457576379168a962952962d69da2cb529c22d2631a267b51c9f13a498f24b8ca4fd065284a72a184ea6c791dd094dd473d4b9141424791957d62a8a80d0cbf4f65e0fe50a8b2f4f54f25ca72127b4a54727cb991af408b7724e4aafa6e9da2a949252552929c814f962b3) (k 6 15 0x2e47344cc913d4ea728492a4db149f2654526e9ea8a4faed13a8ac64c91a5993e4da7a4dd16a089f4ea5ea2ca44dd760ee9d25cbf949369ca5e276c645a131d))))) (br 100 (k 7 18 0x4b93a9b98b4f2ec2fe52ada5e4da8a9c9769ba8662d74b549c4e916af8f6ae936408fe5e9764ca8b2f4ba861ed5e5f82652f5f4548b4ed3e27e4f2b15f2652724d3e45acc314852c49d57a4e918c61829b56d4722d272574f1c53e5fc0d1d) (br 94 (br 95 (k 4 8 0x2c49b2a53a3e9624da7d031fca7) (br 83 (k 6 14 0xb19c8e28ea831b44460ca5734c52714994a22459264d95224e4e9892781a7d6b50ca1a7a4f6ce4f9267aa8e42e3c9d22d4f1dc7b1c41a976ab93a3888b4251b54a7e9262d3d28e62d3d0d59e0723) (br 79 (k 7 18 0x15d22d270b63698a4e95abe97886609164d83fd3d2f4e5279185491693d04973052659c0441a4e2263c9ea712f92e3b8d25ca224acafa4f29257312e51d435113d5322e471459529d0c12768e45923444474ad0d4be4eab90346d2b3049d22c93549231bc934dac43f8d219d624b96689a628ea46b6c24a38ee9d9ea8ea46b993260a562127d2655206d365993abb) (k 6 18 0x26c7f425012ec2d6a284a56ad91680a366f09e81a560fe9d1f56b2ed093da3a45acf2323a2ec991f52922d41525132ec5dcf5398486d459023eb14b516a8d2165e9384c9dc7d3146f21527a396693)))) (br 79 (k 7 16 0x13948d034a53b2132b6257b246a74bc40e5e49a2a86a464c8af95a124594e8eaa429d419e92a51e26ada223048b1d4a97a94240a96a72fd3986a5e9d824e7a59d049925513456572725e9194e899262eca7305094752a9b) (k 7 17 0x22e063dad64db06bea3a9eac6aba2250d4154b066296aa1a8a5048eb5c0c5fa3cbc6759c49891aa4c4cdc8b19d111ec49c9e568e92b59c49aa48122c7b1bd414de1a24ec3a9e9e98a23c8c6f4449e99d378189959a3c4753986a8a8aa4e44ae69490d3d46f425394a54753c4f69ebfa1a3798b0312c9359e46a7256bf))))) (br 147 (br 91 (br 134 (br 90 (k 5 12 0x1eb515d4415849926d1e338b59d4635fa87012747a8ce5f9274752c95) (br 97 (k 3 6 0x992a54b27ca123d75) (br 146 (k 4 9 0x22edec2a5aa8a748ea545329c9b286bf) (k 7 17 0xf55893e4d8f27524c163474dd432fd3b1d2e4bd13baaa5a5c9363caa29a97ea1a8b01bd966288f2818acc7479405522c89e0fe89a069d144791657a5892a16cee2a49d584bd164a112cb11fd3e27d3650d7ea72a2808da8e8f29c8a1c057a468ce2a53e26d2a8b0aa5a54d445354e551514bd22cca1148b23cee53811557afc74b9143395544e9165c8f2bd4ed515167a29c8b4d8198eea3aa29d40d7f33)))) (br 129 (k 7 22 0x9ba667aa74a7224c556d2930d3d13d514954c6665a94e29b332f4b519ca7899b29297eadce425a4a5a9675552f99ac24d97ead9861351358b25852657d5356d14cc919d712d47ad7cc7584b15cc7729e2691a7aadd1c3664689962c59165f94eada4a9f) (k 7 19 0x267134953b9cb14a12a29e9eab12a4bd264b508b48ca15e962afa8b0156d1527a999371d2029f1ea97a549b2f4fd264b54cd2530d9263aaa5f9522a46755258a34c931446cb4bf0a72a6d64ba52bd5160212e5990e7f4ec636bc9357d4b4bcd32fcbda3857da75b324bd5dc9916f2e4b12549ba7c8cb34ec5c96638a72a8b1244a82889327e8ca47a52c34fcd49d))) (br 99 (br 146 (k 0 0 0x0) (br 79 (k 7 17 0x4bd474750d57d3507fa7c8d5b305471f57726c8b89a1aa5ab69eabe11b3d4044a4a180a7b4f9197ea720c50a8e4b8cab3a6a9eab686a4695972934eca3a9a94916888fe0fef54f475204d3444952fd0353a562f52d534fd34ca3a531d4f53b4bd03446829a89aa7a309fb235d52b54d8f246c126aada229597e8b2aa31a8e3d92ad325b4d3d69eb1) (k 7 18 0xc11fc811ac0932f4ac8343a84a91324580ea7a60a5a45a83014a65e95a4cc514fa9a8e81a1a8e8ee9b926a722295a7297a8e8197e9920d032cd3344cd3204c122c952269ecbc6096a3eabe31a2681a0295a5a8f4391d4053d2d49ba7b332e7471174f918a9c04594750d4dd4e137a8ccd2d5042f0a280a2c1f6a2b8a8296a26179325aa5680a3d530b59ea8259e26a59ea45cbcd329d26b1))) (br 95 (br 97 (k 7 14 0x9ccd5379590e552a5336ca06b593d5d52d19d4e9493958a144b1469886b5086b548999a88ea649f21d4e4291b19d39474a158af40a46b4ce1a8a82a62a75224d92c53b95a06b50964497a97a525393f110fe7e962c9) (k 7 20 0x2748129c0baa23e8925094ebd14d2534c95aa688aaa5a92b9a896a388b10e808ee8da5a36a3a991fca3a56a9a5241a757a47ab73b2a44751b5ea4a259a72f28d0313320d3d4ea4a9aa2a4496281946c9063a7886418c647a8a9a9fa5498245a2aada9f2b3d5623593d03b5344535116b11f57a0f61a818d3539014d64a9f)) (br 97 (k 6 20 0x48cc52a4b33043aa7286a6abd494792a4672151d1d4c516cc13b91247566247392a6067f24c59a1a8ea3d1111a4f41acf2a78968d1d4fd2149ec6d5233a5a0a250a14753f5829f) (br 79 (k 7 19 0x23d554292b3544ca12547d22d535159b264752a5ea889364088534c7f4470e50c34fd1473655191a5289a8288c0c0a9b9abf531fc96989164da9621b0e9ea6a51d314a53d818a7cd4a14451d514fd1e44b5033f69e3ba3a3f8a986d1d393d4a7ca4608d22893654a06a789694a369aa733d918388eec11849556c8d22c7d3f5292847949af525) (k 6 14 0xed0334c7754ca2a029bd7d7f5bd5186a72a394781a9e3db46259eab38ff5f5fd4740c772034f5ec8c80a721045ea6ca90cef5226a62354146c59a391e3b8ea93)))))) (br 99 (br 91 (br 129 (k 6 20 0x284653f8de339522f93e3d90ea0936bd1d43b942b53d486a9289a5e7e94cfe3785e47ac69c91a9e81d51ea4d8d0d56d33264735aa127a95e4fac44692a18c7b23c8d4d9665a8b3a38ce5895ec5) (br 173 (k 0 0 0x0) (br 145 (k 7 16 0xca9298a988ee7f62d614f4b51bd135249f2624b4875d93f51263014553313f47b3a8a266809724593ebd53496d1e9216b012ed4551c9f9ea3b2f0b19c97633a128a94786ac637909a48779a862a7abb51e5e57e3b371547b5c5692a55758cc52c4b51e54d4c6022769e9fa7f4c49f4bc6292ab0a4a5aa5f495168e5d66f4f) (k 7 16 0x1ea2992c8b0cc6365c94a2a99dac9cd3caf04c9dca199ae6629eab8a521a733505253f69e53d252d5013148d579412a499494b94c53f4723a1d501b3a8e46d3d5d27d1d2ec3596a46d844091a8e9769b0eaf54b84faf54d2ed47b5aa294a665e96a62976a39ea578ef5d3785eaecf51d51d4a54f51e6e12d4752ab13d5a72f)))) (br 146 (k 0 0 0x0) (br 79 (br 151 (k 7 18 0x16d7955d395bc9391a528ec04792a53540d1142448ecebfa265488224d363da2243a6abb14f91a227a86069e4cc8d2b3d5295543eaf7134ed5b3fa3a2467d215154447524d5253c51e5a4ae3a41ab69a92644cfa3da55415353d2fda6b128e8d) (k 7 19 0xa0c0c833f952a98937e92d52d1169a2aa791b2b02bb4fa890abd4754b34e524c9725483e926b12ec712365698c4ca792b515a681a22afaa2b1a7a96952a6d3c83589825d926468952c29ea5aab9fa9caf54f23)) (br 88 (br 151 (k 7 16 0x2367a4ca9f1115d2355554d474a4d3889295553d424a12a48f4d4bb8acad371d54f5348f3148da89ea95a02579a9544f51d4af54824a5aa8916952a4af69c4ca6932a3a025253751d4d2d4c52351334ec2999332d545604bb51cd39e84a942b5425479582851f0154547a7c8c51d154a56121c8b48d3d95aaa898a3cad094cd3d2fda71d) (br 145 (k 6 14 0x9ad85092648b5c4a714d531bd1d1768eb0ecfcf49ecac3f62b4f28a96a52b6895a8a9e982419bd6a5255359d4e21aa49fc6f998269bc7f44d5f4a4fd59e9f47) (k 7 20 0x3d58730526359428ea537f34c993f90d579527e8be53d1c4a4c5455532fcaf9da668983e90669a2286a5a20d322f9425f966af8434c5bfa229528666a0a1c5d8fd5050d4ccc1b7a5a3394228496d9d5555d7d4ecfd4dd0daf96a89a4e8f2b0c688a267ec0d4f))) (br 95 (k 0 0 0x0) (br 151 (k 7 16 0x152a3a26a5a7694afeadaaac4a3aafccc44d2b3f889a565aab6a0a4c7f1f49ba65524381944c5b5ad3552c630c69ec8d5b4daec8b054cf561266ce2ce7fa7850952b8a835189a569492b8ec042569326d3d20d524392a94a7646916c5) (k 7 17 0x2c25c98ab789eacf6f21d535d83195ac68ec8c2ee4696afe35aaaa998ab1cec9aa5250a3a4ca3a931ed7d4eebe2faa67e84e6de959fa9318e268198a538c59bc94cad3d3153328a96b0a98a7a46b0ea4a3a95d7e474708d54d134cd29444fd4f5674ac95b168e458c69dd3c9b))))))) (br 151 (br 91 (br 173 (k 0 0 0x0) (br 129 (br 93 (k 7 17 0x24a9d266bd2c44bad5612d5492745d59d2d1de2691a6a9ba7a4b64b9550c5ea46a4a7aa6aba44d235aad6a095f450cac95234e97a9ecc44d912a297a0824daf5492c54d496a296889275392f4b56289ba74a125cbd3167b09) (k 7 19 0x4dd49554b94a4794b5094c436a629ba8e4ca2cb5234c54e54d4cc895152d89ade5254355622618b992a12752f44da62a69eac096a61abaa389d576528884b53a388f25ea6ab49329cae5515348999a8a1729d574c358b245fd3a2748d515b25fd292656230c994c5293f8aea38afac531534a12f48d2e4a951e269f)) (k 7 17 0x274b551d0125499ae543544f54c592509524c52d4e49722c3d50e02a2a122a309655315153d5d93ebd1335ea9a4f425c9b2aa62bd5347980859234f59c85e8ca9b91e92a9a9ed9d774f2654b52525544c92c545424954c4bd2ed3f3547440666a8a8a7a9494c5414e4afccd091bc9f58484a52a0b3aaa8ca99839a6d614dc77aeaec84a7294a8eae91ac53029896a4f94254a82b0c057b13))) (br 145 (k 0 0 0x0) (br 73 (k 0 0 0x0) (br 87 (br 97 (k 6 24 0xc9215296ce567f50d035ac6354ca107f54a9a9298298a7226a348f4757d324854a40fb14b555e56a9864b1539216067713e871ac97) (k 7 18 0x9b84c9fcb515d6344d0e5da12a790120d172b14795aa21b9a641851d3d8e98b2b4055122c830dcbb37aa4a38571a687286564a85d9f54d4b66aa793645a7c0fe5da8e8722d4f88a2652d3f030863f84db147f2ec854c5292152d92aa22f8fe9d59cb121d3551d11819a613d95a0658a155d24a818ee9d2ed3ec9)) (k 7 15 0xd311e5a92ea94052d2751d3244f94711c23a2d57027275a69a9369f58b66aaa957ca1404c92c48727d2950c7f61cac6c976b592e3faaa96a662e59284864a762303136548fe4090a969165093e006c94ad4727d314e9512a47f27cc380a3abd))))) (br 91 (br 145 (k 7 20 0x30c62a7a5ac2475114872849912ab11627f1bd76468c52c4a19c8d95c8d929d8613b3321d25584c364c0c0a2a72e5093fa92498eeb393246af51d32e379ea9e8b549499544f555cb11bd7661a3a45c3458c6f5150957d67264b155d155d98646cd54f) (k 7 22 0x7aac25ca12459fd4f212a7916b1a72478a3d3d66b0aab492bca5a725397a45abe31f732cc6f9996a96c34396bb32597234b9afa9219814e667a8eebb4e4afc253d234a756e5a5f9869a825cf64eaec8b1dc8d4e4c965caf29e52b7895274b5424a13153958c4e976a095250a9aaf5ccb94cc64afc8d92a6229abfa8a5c8eeaaccd413f9ea5aac6c386757ac3134b53d29d6fa3c0d3b)) (k 6 21 0x2aa8e9594d55baf8ee8ab0c5ed1c9d32509435251c47f1558aabea9aa4578ceb10df334a4a161a8e439022c5922857a5d93b2b0a14cd255255b95a6284aa29ca52648e3033f56b))))))

set_option maxHeartbeats 0 in
private theorem p2_2 : ClosedState 117 238 (0x400300000000000000000000000000000, 0x8243aca0000000000000000000000000) :=
  (br 105 (br 139 (br 149 (br 153 (k 6 14 0xabdbc5f26cc30574d5314e541535555255737986afd04954d5695c5595bd4d4e555524fe971072cd4714cc955ede61858acd5514c8baf936c7) (br 108 (k 6 15 0x128b244811fc9527483276a4a9ea98d692abd1d0669aa46528ea4991545a9a51ac51241a268a92a8e89d5890a458bebfacc991dc239062a51517d5e4c962c3036a551d528e261a5e9f) (br 138 (k 7 20 0x292b15656354c932a4c530ca3afebbac6a98beb7aaa9887fa498651d49a7a5d2f4ec96966a685b3f53b54d2f48d62265232355aa79522c4a948d4f2b48761b1cbba5e2eb228e95a49883448696445724da3325535254a254b95255318d4f28d624c91b52586af15e5c48b1a5064d8b14a8e2c8afe98a5aa5a9aa487e568ae4cb245f2741092a409fa5295ab159a5e63952161978ae8da0d869f) (k 6 13 0xa0aa6af4ecc94b4c725a2cc7f5352d57d674ba7629a96e44ad1cd2363896a5d5544e9e125fa96a9acbace88a9254a0c3b44d3e645115048954d494b451d3c9f4755eb1)))) (br 131 (br 108 (k 6 18 0x30c5f24d5f1ecb35054d4fc8b29d723a8a3ada7f6756e6198b2d29450549435739fa72b3ccc25d4d2e54b214b1112b724cc39c9532f) (br 153 (br 151 (k 5 10 0x12a54a6b5159553244854e55512e589528896e9693a49b0349) (br 159 (k 6 12 0xa39228530ca50856390e61d253532486adcb18ea64a9a9aabaaca1a2c50d574c9a4cb4a4ad2aca6aaed8d476a55156581b2992d38ba44a1b11) (k 7 13 0xabd5421d1664a8f494c425692b718e1313b907734994a5994e2b2ad21c89ac49d554c0a7298ada4eb2442a9692116b931cb1326225541c6e641a724da4ca55dc2b5664890e4a94a24d6e2c50b2756d64d24326a2b6af2aea82a4a1b2d4349da6a2a53ad66469296aa2ae83764c46fe7f))) (br 138 (k 7 17 0x2b4b757cc329e57b248316b649665b8ea5ca22b1565312ac4aa224495ec9a3ac21dd4953d61a59872d2944b69e42ac298aaa54a232f2c22e506b495654a5aa8a92a78ea53d6e9882342d491625ba1661d3d2f4c59335) (br 133 (k 7 15 0x172a79261574f65ee6aaabd651865cd245755551d6b5457717259afa64adab5aa34f0b330c928daa25b99373578af6d57157aa2869235567d3f56486aab6d0912f932aa98264aa2b6d3d67ab89cd3d6d566933506ba7aeeb5906aaaca5754b5ad7f5dc8730c93a4b032f0ad57abea4aca29ab92cd492147d304c530d5f32672c0842d946d4d44e99255d267f31) (br 98 (k 7 16 0x12ac92b4a92b31b63ca52c5714bd4152ca599249a62a6cd4499629aa62568af649872d0a0e3d575454f9aaa624e62c088dac54b29d6b5646f4c4c94fe5b4703da39176758d4f5b49d2b4915865ab8955584ab275535acad97856a04b922495988989dd8765) (k 7 18 0x5cdad1152d3546c9354ca52a4af2234952c8d55cad5b54f2dcaf29e5ab8aa68d8499f4a52de729f9494b5112351b24e6a13f55eda599faa4a9f3527460692b68a49fd4f62ed6aba96b18b7324a7579639fcb68eb1)))))) (br 137 (br 108 (k 7 19 0x10b4cca74fcaf11a40a5e59a1739a78fe3c88244b14a927421d4eb1a5e51956549224495e59a9444566a8a8e5291a4eae63e95eb112e57a5a9fa647547453d5d525234fc911fca0a93252be8e86a5a08b4cd2f194972bd725290244a35499c88d2cd792bd5f4be3ab7) (br 98 (k 6 16 0x91a948729eb11947b4bca32744895a538f68d48d654fc7b4bd7f58d335593a51cb497324891655457d5552531cab978492aca396a62649665495aaf) (br 133 (k 6 13 0x1fab943401a5e2f89f649737d5cd615d56d28e9259a62b2a14b7093ab5315b92eb781bd6f3f5bd4b53d275c85f4c592770ab324b398abaafa96ab962a78ad27ca918c9520cb99794eaf) (br 153 (k 7 17 0x97b250d525651fc5f2cc88a92428f6b113156a926088e64b4e869120fe4c916ad3242f912648de9d88949324ad5cc7f6354b3badc1f8ad3fa5e37b1ca4ae698ada448a9305315b4ad2c51d4b56e2e28b21ca91be2235adc69304b347531556beb7a72a7) (k 7 14 0x1839fad697ac63eada91c4488a5d6d1ef06918becb8571056d2b57f4454f4f87d4e4fe5396f2d12d4a93a4d94eaf09f3f93ead4754f2956e11a772ce7ea7adca55c8b63498e0775592a5ba7d82578175258d6a54f5b430e6f27e224aa9e9cc9d5d0eb1d14eaf59d6347))))) (br 167 (br 77 (k 5 14 0xfead1a5552a4af58d56c518ec9264a527c85292a5ac691ae29a9faaa94a97a4f15) (br 83 (k 7 19 0x10b10a4e80ea824eb154a3155a639525946d6d48d6545547574ad5056248d354e515295862ccfd2753e48d3f5bd252702e66b0d8598a8da4692aca98d5c98831cb13049aaba393a489495687e7e856a4ea496347455895056e6193e9fcb416eb12947d31525504c39c8ab535352c4b72368e12b2522d0d21a349564aa75392728d1f52d4fb6414c891dcde98892a44b1224a9264ad29586af) (k 7 15 0x5746755515244ad2a49d0ce48a1a4e95a7eaaab10ff2d1e531534fd31425ab69292b249912d588ad85a4e1b5b264a4ab705465aa6a1a56a7f4958a4a254b12358a4cb1c448a6bbaa25693215b0b4554a6c93a46abc8aa62a69492655a608862f93a0032d2950d2dd35225275884b61a9d294996c8b72964a9f))) (br 151 (k 0 0 0x0) (br 179 (br 77 (k 4 9 0xce3fa6293a9caf55c3f94e9f43525) (br 83 (k 7 16 0x273494ccb34c50b30ca0a5a9ca162acc31a6de43ccd614b4a3c8d39a49819282c24d96a16b730e627f55c4d52da49822ac8d1f59749cc34e4a592a162925ba128aab52d2a55798a7ca492a499725496240a1a56a62af) (k 6 16 0x12d5ba727f2a499276b296e9f314af17fb2abea5a5ab09b29aa72b746c733f87e90a651154b45f8da8285ab53115a9d1dcd94f8011fcd95049d5955f490b7295394f9395790a244c954c77628bf25))) (k 7 16 0x13ab720c852b4c7087a49368e906b1324c516255a1a98a7664a96222a719d49294ad3248691a8eaaa889724494eb11930b23ad95b8ae7f0a542e7696a223b8e26cd94b151c9d12ca52dd114d4d9a4885538774553f29e624c8b7304a52346526cc992a7c3153f98a4a05ea693f2552a1aaf))))))) (br 131 (br 134 (br 149 (k 4 13 0x1b35f4b90e418a35fa7e4795a57b0ca52cc7f) (br 150 (k 6 10 0x1dd5d504955ca55169c9ea4895eacab4c11269c94e58e2251ac47723c935695ec309f91e59dad3930d5aab) (k 7 23 0xb129461a92a7a7abb966ad57449aa64daca558ee5992a6095aa7d5417cc121cbf575338594958a82499b22e5333054152587391860a7524ea41aa49325557aa982564c352672afcd4af85cbd49d24d611335349d6c926539169fac6169e98e06a9d791ed4516497294a954481224c129aad57c9d50c2b6669fc449313348aa22c672a2b656e014ab4871c6a3114f42157244952d961c9d63))) (br 149 (k 7 17 0x2a414b413798a99acc27552bf2bc2547731cc920c6492a63d7cde3255e3fa4c8f1154b9268895a4c90e5797e6091131cc53f4ad2553d4556264cbc99979fa389ea96ace2babe9385ca8c444856ca95493d50147982568992b529404c53657e438f51eb5f44483515492942ccbd3f2144fd559e94aaea9a62a02bf2b44195a3898a80abd522a4934bcc11fab111f014fcaf4a58ec3) (br 99 (k 7 18 0x5596f2f2e5459795649adaa9952a4a6aaaac52929c086ad59d3db7afe46aa654c2de92ad234852a4b11a5295569e5f8ad444af20cc34d54d4b55d2347d97c54c54e416256b265e2c42154f39554992aaa94544cb2445622abab5016182545bada823ba9649cb5113d56f27167a7afeae88d94a625783e98ab125a7a91a4895257a92ab444ad97875234574bcc12c44cabd1115e979fb495753f3d56f13) (br 89 (br 91 (k 6 13 0x2552d8092a469ea94c4d3504580a729aa67272944fe6693c45152664c91e3c922c924e96a7a808a7abf13a4a2aad) (br 85 (k 6 16 0xa8a9c5d2657d294c9314a4a0233a5ca7428ba609527a98a5293a889bc19d4e5293a46922104a519d167f2369aa5a89a968aa9288a3cad) (k 7 17 0x14e6d5348d29a538494292d4a932629112151ab10de4ca7aaf95ec914f44c914cd0a9ca9aa896d535396c9324695a938914e47f4a49aa7294d2441a7229a9e488fe4eb649494ea5a26af116ad52a6223d1247a7e52aba36a26a4aa24a962999bc5712a992b5930b))) (br 84 (k 7 23 0xb74448326c912b415558a0c912b6232f0b722d112957548a824195a4f6032718655a8257c6c93cc422e9aa295a61a36ae922a98ad51e9e267115054f30e5e22ab71f4c353d7d536634913f4f49593a365593d255624798a52893a9e752ad597aad2a0cf5730db6d574af0ea529624c9264795e832b72f14f1125549aa8ab2c493264a74454d53e8e988a49d4c58a88f55cbf215494fe0335) (k 7 16 0x8f053a3c548b57d2f49ca50a551cb1ab9228f53d4b24d87404915791697899a36aba7eab5b55996b154924ea49fa4cc932bd62ae94ab73d4093574b52f499ea428eec10b7a7a7e4ca5e0df4f2652f4fe5a2acb1524fac9)))))) (br 151 (br 99 (k 7 19 0xc904196abb134c4af4ed110af6192a43cac88aa4bf0af5252a568fd1655d1d48d2dc999fa8eaac7f298ca5850e5b865578852be56952de3f8b61f8d695ab49f898b09948122cb916f889023e90aad11caf192a38de2b5869490f2b1ed0629ea0a132b5fac409541c54475052923c9b496565b9569314f578af58c8d535234e55b4d54125e569e95a3d826c8b3495a7a91a5795313559265f91ec5) (br 91 (k 6 16 0x2e32711e92c4c9530caf48c0ad274b652a63275f93336626a5856a66489b3132fe9258a2aa91eb0b93a46a49728aa5a6489a4a96257a22a1cd493) (br 95 (k 7 19 0x59c8749439a2244a8692ac68a95553cb956cc5959224563a2833d427029d92e4cc6d4d49d4f50d6327a84a9aae932a79164bcac84c756224e88cf5154953153d435247d58c4550f2b2571d6195aa927a10942cf5429833d3f52d9a85752d5f4c3c0a129da9f1ba4a622764a2753d3f4ad294c3276a9b0e38a8aa6a9f150ad5254d474fd5890692d1ca0b66569f) (k 6 21 0x1132e4ab12c6724d3910689922478fa58a6b474ec8f4555554cb14c5394a54f2752a5ccac99474ad256c332492a26859866c92a9f)))) (br 147 (br 91 (br 99 (k 5 18 0x474a7acd622bace479862f8d6a08ee92a8f2d27c58c453b3d493) (br 154 (k 7 26 0x3ac2d0124a808c2d956d152732d1014fd114343aa7eccc2d5f5dc9f496e2b4a228691ef54c5529c9694c48f5d51524d1117148916af9264795280c352d184995c91158a8a608931dd31234a93d52a1b4954554aa73242e70196a6292a16a088d27cc94a5557a94a49622495b2b300fa4a88a723d97286a8296a52f53a96244a2a98a02bf) (br 134 (br 73 (k 4 10 0x15b398e24a982488f292a7c8b1dc6b) (br 108 (k 6 21 0x3dbfa96a7912888f6a8ccc9f37ac2b3a2696a8616640c756159d4f1029f23d4e4ed4d4b54f5464a9d30c405135e5514e44f42c8923c671ccee3694654a3a06aa742d394ed734fa3545) (k 7 17 0x16952eb291ae70b5dd434cd1d2fd2508b5fa864f98692856afd43254ef3b0b691a869d9869e97e3997e9d91e59b124f9025b25d5a4e945a889daca4b2d05154e4e9229da9aa1ccd5aaca5a92aaa4fc44234a9474813056153a76555712756120495304a516660aaab0ae64fce4b5ac2ad47453cbf15d3fb5a9a3594eb0a7a8e93a8b4ee16f5))) (br 74 (k 4 9 0xad2353927525475434a492cb53b) (br 84 (k 7 18 0x9193ea8cf448e7a56d3c8b2653144c5468eb3a9e4c8f698c954311a8e912a3c8d5553a164c8ea6194a624c392a2627c892cca551d73474bfa0a8ad929aa2a82bba96ac95aa8a16589873b2e2a39eaa295b11) (k 7 20 0x615234f5714a5ea80d3cb12032d30d4b5cd2551c42d4e31d6d114ec24616b9a229d96252afc53a8e488de2f99296a2258ab692c4c4893e60822c950b5851350c7aa4ac153d1127688a8eb90b688ac53a13ed94ed11529923d52d50c5b2c54f4445f4f55ab3)))))) (br 99 (k 7 15 0xad27c832547b3d5114946f21d3b24d292cc998254e69cd1d0d4392b4348b2553ead95b53a26a78aba22a721d3b27c7b918a705c3f5ac7b49ac48a8719ea5258a5a86a2a4fa3a851dc48e5aad53a229d89dc551124cb14fe56c3) (br 100 (k 0 0 0x0) (br 95 (br 97 (k 7 18 0x2b5714d4873153324aa1a56a8a2aa0a6221e0243cd45d42d531f545475414c5154ad0a4fd5a5287d2b622a90ea2ea764b8da4588b21c3929c894452b2c5529690b56a0252c3409ca7505114c552478c245557568d255d4a94a029f) (k 6 14 0x112bf85e9593f4ee8e4c94e8753ccabe9362faae3e9b241a6a86886a154d53a229f09d6c93ea0a7aa794f0b21a256a0aa499c34994394e2c5294553e13e4c9528697253bd616a5)) (k 7 16 0x15a8e9730d364c54954344433a3a6ca22a1a1a44acc0072d51d1d2a5113664656a16b121a1bd575fd0b5cd624ca8e3ba4c8d91e2754726d296092688a2a10b0d1d52d5051d236b34fcd94447d58a7c9695a9288d1d4ad1a48921c933b91e6094a4fc871650a41aa28091ab3b64ad24c7554aae0438f28aa8288c6d0aa925286aa6c129488ab53ec3))))) (br 99 (br 137 (k 7 14 0x95968c29ca824fc04f55b956b8ac695a8a8ea7264ade92a232356c7e91d4a52b48d0e5694e1fc7724694aba3bd3d115fc5398b3f162af5593353d234fd256489115ea4a5494ac4b34448d25cf55b8569ea92906988e254a9d3f47) (k 7 18 0x2649b1bc9f54ca92acc530cb116226b16a58d23b9bcc31fca647a3a1fa9d1109fc5a7e1faaf474ec9324658a82358febfa666289327c84a8239a7e57a224697b1cd2622a94a7eaeafd3eb153d23a39872b)) (br 149 (k 5 12 0x15746c8f4750a5295a62b0d254ed5b2fa1d57d59d3d8da4a568ef47) (br 150 (k 0 0 0x0) (br 141 (k 7 22 0x5253b5853550d5159d3d1650e2ba22b12b5571ed252e462a16ad8434899993257a6ab9a868707d2650ea3ced4f5895aa9042a22b1304c5495434f50ea7acc9ca52153a08f630a16b3a1511589b29d95b4c83ba7a4a9f1dc3b94a15c57eaa8e8ba68d254cd6b1cd7f50d0e850bac51ec3dab4a554a721579eabaa0ace2166aa8a92a94e4ad4453b1a4a54a53ec3) (k 6 19 0x124a74347d2e4c52b4a95fd472bc872942cd6e3d94a418fe56ccc535dca7aa8fa15ab75dcb32c67a4c8c1989160f54c46f1ac5f4f53a56adca729553adc7567))))))))) (br 108 (br 95 (br 85 (br 135 (k 7 19 0xbd0d26d1d11d9d9029480fa1c8920c772dd4f4a471459432dd5b2cd4754c714449f29ea92049b9290d2652927d4e9d15b5555244a723094f475ae4a09b3d56e5e8aa52859322833f564595ac835c4a78e9812e469475555e5394f53b86a149e94940c8723c430b48126c7592a728aa523094ec516e2168720d291dcb745aaea3851e871d3155113a42b0729444b740d4ebd) (br 129 (k 5 11 0x286b5a729a9365b89d629772542cbd1494893e27e16629765ea732f) (k 7 19 0x30c5ba52bfa1ab72054d50d29564a3a15532f666a09871d3154f4d4c38eeab94ea393e30d254cd3d5ac14cc288a7aa1aa68709b50d0ec793eadd5c50d0edda9c99a6a85a8347429495549f5c539445474a5414d4ea4953320cb32c3474a49f2451d28294c2d434e8814f5474e48f2247562c6d2d09ca8ebd55c752449f58d2d3d45ecd51d8da4b2f))) (br 91 (br 94 (k 6 23 0x26a9fa8681a732722d2944443516a38ee9f05e4ca5ea1853c0c6193c3d3221aae96a8e998f64ba8239a72409364fa02518b253a5e9e8de93899a044592e3fa661b1d) (br 98 (k 6 12 0x43c93a5a2ba4515224c3026ec693c9539488c63a8ba5a90b2064a3bab685a529d2ccada6d2729e1f03) (br 90 (k 6 18 0x45c3d274d47506d22c2d25d863d8e651a7c4d2756f42ca756d3b4e5a9445952256d5652949e1e12f4ee4a8f49ca717c974fa670303bc05475ed394fd0327c51a764f0d) (br 78 (br 129 (k 7 14 0x25f1155d0d524888aa38a524342a572488de5086325264713ad5426d22a8ab622e169ba7a44d8c9ba525ca872f4f59549d4115c97a6d2992ab22ba2a8da38a2c81435272253249d4f0f1259f9255064e53a5e9f) (k 7 21 0x9982992acd2d052ada1ea4a22a7a4a93a8e0248b56e16a1ad64dabf1d4cd6941d3d4452d29f27141938ae99c956653848a229ea4a20acc8b2e4a74fcfca328e92aa29ea76839469983d2fe29ace4da4a51a763f93253a8e9fa86acc754f9393e053acae2a3cdd3b26ca329e556664dc9d51526170d)) (k 5 14 0x1bd8eaa2a95142a64aa2a730328d494d5294b4c34e63ab4ae2aba8a9aa8ea786393a1e81a930d))))) (br 97 (br 136 (k 6 14 0x46ca692e4353d2cd4d54a5a53e6a5191e535254b64f2b4ad0d5b53292a6a2097234835ade37a2a8daa461264fa5391226a712a50a9f1074949f9e9254f5654cd7141e1a91) (br 154 (k 7 24 0x15b4e64b0359c4f50daaa729dc6d2d14654966369553ba7f0d5455b4f4b6b1636a2a9aaea2a94853c6d7a5aa5a8096f4f54d574c5555294955754d2d2f51b95cdc2e5251fcc52bca95556795a169f838a7c7f2be364ad7a96cbc4f56a3aa9a6297a95a5e5555357d2f56c31477aa96a5ecdc3aa6f2b4a63623d395356b2d5295c52f5167e0a986c052f55d1b554b1535391d525316a24365b27) (br 172 (br 98 (k 3 5 0x25637a447540cbd) (br 94 (k 6 13 0x9950d324ba52a497237cad3927d5113b8daa246d4193a069ba66a9404a1a569ba5a64d674b4999392f1d) (k 7 21 0x1bd8d50d415453925d455dd034a45556558d439b97b9e93e28672a093240d222e8c64fcf5531d4690e43a9724b947392656d5064e24e548fe4b8e25193e34cf54995893cf4752650b8aa5213d1359d3d4ba4f53ec8a733f07728e6eb4aa69e8a714254c6c6754d7350e4ebcc3493a6ea99464b9164fa8638aaf2b8ea140dc9ccfc998d91b9492b075378723690b0d11f03032a94ce4e8aad52d))) (br 181 (k 7 20 0x59e7aaaa4a3aa7f1b27a7aa16a6abaa196297c7545042922adcf49947636a6aba4b89694a4ab30264ba58b32c8c754f4a4c55453912cb59fc9d2d27e28d01495391fd3d2653f54e36a1aa24bdc5695856d494b9164832a55550cb55154d5464e49d3f18e0e96c344a4a7545574e46f1752725d0651a5a282994e4b980a5e49c6f29d678eaf49c892ce5332f4992a67eba91697ac703) (br 190 (k 7 16 0x42c891fcc52a4912642153e80923275744f6d2a48feaea869cc945ecb448c54494972654542d3942abb1d02949d7755ca72467aaa9eaafaa285aee93a0ea93167e2a48e952349623f91f273152d5988f5dca690ab8a9f2762c630a4ce636538c7074b61a13f93aa245a5a9f4057a555395d50b2f50d21c8b62e066f) (k 6 13 0x1034bd07434a32be5681aa223a92a6eadcfe36a9122439fc5191e5eb141eaadc75615266eaea2a81aee97c2ca7)))))) (br 146 (k 0 0 0x0) (br 79 (br 94 (k 7 17 0x7d2652d0d6518f6398633e9724187d252993888353c9c8b096a2881d453f28e4ea492b4ec7d4fc5d8d88dcfd0f28e3b0743d472744356d514054158d4946d1d97aa4167554ed3f4a46320d412e64e97cd42532743d2d0718897280a92368de9698c87a995122c871b606b191d599069b1455064e4c916aea529794f5748b4bd492e5299aa3b0b) (k 6 12 0x34ad5474d4451b485274a498d634fc8b58d529a9024fd494a53585aba2053653a0c2d4a79394995a5f03063429023990e48936b3)) (br 94 (br 133 (k 7 15 0x554a39465249bdad5551e82be9369789b9c8caa649b28d634bd399ac6d4505a9525cc066aa29735fd5b18cb94fe8e3e9514fc97516728793b27147274dd2f2bcb126d3f4d672b6932aa93a0a64eb425aa5f3787ca49ca6e4b87728d275ac8b4084cc054350451ce68f1d) (k 7 19 0x7c8518c6724e9943c6d4fc534cc99a2d4f0c51fc7320e36a2a6a265439391694a06889292cd271661e4fd0d5763a9c8972a46cd326293b1b61d451fcb31cd1d0b38da3aa1c3c3ba66a98c64b49d54e8727a3a1c9b14950d6333a6e46e5643a72a09729bdad8f1ed472647f2bd074ad3580a060424ca563fa4e7b26d0356e1e57d4749e3b2f)) (br 89 (k 5 12 0x4351d4f54143c8b1fc814d53f5049923cce48a1f0b20d4f1335063aa4a9e879229d) (k 7 16 0x97cf56d42d415354549c99ad6a0c753753ca72a61073b53c754be3699a164f62aa2d24369763acd4e62b8ce318fea995ea7a5a45a3a2450f20d1d18d454b535286a38e6a9a6e53c9cae8e67f43936c7ccd3b2d54f4fd4750d354e4a9a6ab690a5aa725cc9d452a693ac6bea724cc76170d042a364baa5632048b2e4f64ea672b07d27426a724ca8aa0aa32758e169e842a05294353d87a2253a5703)))))))) (br 91 (br 94 (br 77 (k 7 21 0x14f86c05451331d5fc035414e8c24c96640a8b3f40c3da7c4084eae549102a580b02a2a528888112e39a465ac4d3d56d762653e5763b2f00ab492665a9fab29ca4f1380a2221688af653a04775da1a2953f0729e59a165a93a529320bd16a896a46aaa438f63bc4d4342cbb24d032665e86822e9ea1a9d2f2ec93265039190d26569555295b4a1cf5418e8b52646142e4f0f) (br 89 (k 7 16 0x5505c915114d5278b93f85a5253c971dca54f6726704ba6f2d2ae2641d0b56e4f010774f54b5fc99a08e22c94eac8a55062e45e4f0f13322d3fadacea188b933374cd4349cee0798b9167f2729b8b2538f2aaa870f40533b982f43d419ec743ca2f2742d3518d394ec6f5ca52398be0f26f5150f4e529475074b8794c94a9f) (br 83 (br 79 (k 5 18 0x45e7a3d8da9486e878e6b3976459328ea8a528832310dada2e9327b0322f07) (br 142 (k 6 13 0x1e53f5148b4b5434cd015dd2355450e1e5652d4e646459564cc7343e2e519267757c50d3359c739392645a1f3d) (k 7 14 0xb940cab0bd671c4b51cca35153f53ca357d330dd29468b91cc5b2ac7b40d3fa38824999c9aa724ea268d9194696927394f535a7ad6a1cfc7310567504939394a08d22d3396926b8a4f1383c0425a994ce0e81a6a91aed49574715454f274772353f9494149e2e45a86149cdd3d3924c9921ca550e470f))) (k 7 21 0x9328c6103e938f2878a6978828bc4c4e91a9fa2f0720e358ee91a4e8ba6a28a948b91aa5a865795296aaa9392787814b374bcdf015247143c9312d4be0238a2c869e46145d458984be7297275595245d968e251a8b134351149c79185178386f22d392947f4fae51d2d499)))) (br 98 (br 89 (k 7 16 0xe97251a4e9ea5a229275ca4e9ca5a9ed053b4cd1540c554fd614e4872262e2ba069ed949fc2e8e6713993a0e13996ae29e916ca14b0752428c5d2d6193f11493a2a9cd348b276169104542e4e9aa9aa4a2b010892968205e9a9e926d69134126d7340d5d50e4a276528a89d283174e54385a4f0f) (br 139 (k 7 18 0xeceeb9912b1a66b29264ea5b3756c1f91a409263793ab2a9c11240cb4974cec62cc1ca4c4d250c3a7ab2b091a172c6ab237b175d28d4907faca9ea8d345ccb66e08a368ff374ed2d6148129d338388b5e56b23f56baaa299aaf5d58d4b4fd7d524accb6273909e2ad3356c6d24d4e8595e9f8c63d8069dd334fe0e15692a923aa04a389d1c0d6ad9224b94a8ad8d035cd399ba4e91a9f0f) (k 7 20 0x12542c5f61a66878deb088a9e892a1e8b2053a30a8e5a86f519262b68b30c75234812ed5f24d1f37099a1694cbd27a1a469b1399b9264d84fc7f9ba969ca44acaed2591a8e4dd23878f6a704d96b5d5565e938a3a9c6322d2f2d652275735b53949e4b13))) (br 93 (k 7 17 0x1254752d25a9193648a270d164b15253524a4ca0ea924692a6a24c9fa6a8f224da3a93227ea128d3729d259eada8925c9b29a991d575819232c4f54f4a343ca726d07868ce41d15434a74d46748d3eb52041359ba46b1a5e6d1749f2260683a3a1335063b1318d114d5232d50341d52a5) (br 92 (br 82 (k 7 21 0x12330c672ac3d28c9f2a54328479282524ca9188b8b8eea4a4688962654cc6f1ac8f3a8ce496020c4f222d3e9d29c9b054a2e53936589670f27d3a8ad756d10f3ba2a51e6a455523ca0e80883944492747940d3e8d) (br 70 (br 79 (k 6 14 0x30c1be2e9c84322e7e3fc1c6b0adc350143cf2548fe4e916a726c53d3ab2cfd175d52d455354e54753a5f2313703) (br 84 (k 6 15 0x2671750c9f922c6c9d2f48d0310130d479fa9d639189d978a78191ebca82aecf5151223b8eab195e9791f35) (k 7 16 0x19c751cc713d4652bc6f4546b43ca3a26a0a1e478459c956579dc4dd4e47cd44b69687a6a6743d5d41d134e49124d4e29d3f5753545cab44d399991e5790143d3944caf378aecfd754b5011fc931cc8f619394f52d48c91c049b26f0f45c344e5354ce6e55a8649e264d889cbd114cd3b4d53d4352357c9b4591f03))) (br 78 (br 83 (k 4 8 0x1cd0712c4722d3e998de91) (br 79 (k 5 9 0x1bcb11d50711405e5d1c567254bc4ba2c2fc0d23) (br 69 (k 6 12 0x979d44541cb397a0e9da7a51a463f9666f07b44e1e37a46a0c0d5945d235249b114ea6522692a8691a7a86ac24d967014b497) (k 7 14 0x24a4523c9b174932264da8683c2c7f07b1cd2f49c8f4b52248e1e3fc5c87926488628691e09787a66968f280d0486c2cba49d254cc6f22acc86a0eaea2626e59c952387893a1f174cd3f1bcea1ec8aa92824bc8f28c7716cea9e9365896b92a463aa1a85a8658c3d5f4fca31ec8b03)))) (k 5 10 0x4347730ca14945d22e0e3f8d661a469f116c6a8abcaa49b50503)))) (br 89 (k 6 20 0x53452e7e8a916198b63389e839b4ee2e8e63c85d3f912911bc495070bc350ec5d1cc7f4891e44a7d0104b49d5f56e6e92a664fa029d9ea0fe65284671e49f4cc8b2c62f1d) (br 83 (k 7 16 0xf28191e37a451d41c30e81a0e3989617a447f36a7c7b225010ee52a5a9c8c21c5070553b8ce498ff0d4891e3ca0214b074a5354053d3d53e2c94624683cfc9aa4ea0a0e9f08b275a55b4cd173d489575419fc7493c0515548671e517574474450d4e48f27e068d) (br 71 (k 6 16 0x39a4f3718c5922d072441327f22c7925e3a83ac213736a3a774cc8925d074896a2cc5c3ac5d4526486c1d275a912488929b4a12250152a3a9691a3ca7cb10f5164915156349672aa8f303) (k 7 28 0x6f8e8f2a54349927a86ad53540491578eabbac2a78ca3093291a8a178ce97a72399468192249a5231aaaa48f22343f1bc994cd031cd4a5aa02a10a593a2e8aa5a4881bd615c5233f2d5456049f5ac632a47945529525552944d50a0307)))))))) (br 97 (br 131 (br 79 (br 133 (k 6 17 0x5254f58d7b2953faf906a0a773959c46ce2419725c5395554556e7f2729e9d926abaceb6b0eadc5d1557410b7d295678ba925ecbc564a59faaa2cb1a4997b29) (k 7 17 0x236b51a49929c9356489021ae49928489ad9062e56d5448322529285263588946d01528935e91b5448353a3456d015ea36cc97fa2b0aaaabea095f9ee1d5927aa0aaf1b17b2d95aa25553d4ecada764bb1eb9aa695e1d115144194f511232d86a5e0f3512e53d4ac9cd6e7f2706b8897680a9250a2a111294995551657c553f95a1a2b73f2164e2573d4ee3646d4ea9)) (br 71 (k 7 21 0xb510d1b0b9244434cc851667295ada4ac9110c8520cb11651145c5d2716a42a7a95858cf56d2664e26f2b404916289196acc46c5d274b5512348920c6d29cb32bc8ba7645a8ab52c672b5a224c8a1266aa1324b947272bc8b9586d489770d) (br 83 (k 6 15 0xa1544a518a5ea5a1073f2bd434cd2d86abaa48938bce44e51aaea923ca2a969bc934a4b329542911665ec04bb) (br 87 (k 6 18 0x14a52922419dd42b6a23174b4934a555404bb2b246cac5da02235015549144a9238aa448a364ca029ea5654a5296acc4caf40ef371bd2b339165c57f488beb695280976c5) (k 7 20 0x12d0a4c6e6ea9a6645a523c98a5e9454b43d1a49128ebe6f445171715555d4cd455093294a5a58a225e98b3f2025ea232f2ec52912ac94288949978be95ada7755d335452d2c62e37a4e45d2d53d6b5561a4ac6f4450149d2d554795e82365650aaa5e8fa58a2d27245520a995a6ebda6685a5ab5a9e6f45d665d90697))))) (br 87 (k 7 18 0x18a9c9624c96a508a5c956746d1d264a1444ee3392f2b26e8f2f48dac737524972acee49a6a9d89b94e89524a125cbd598c65893749459a6e5d29d2d2a47d26a8d14f0d489392cd0b4ed3f18b59d4b2c6729dac7374194b42d4158d7b46ca94bcee459625997b374963a294a14f841b14a908d9c92e59a368ea94b14444e66ec889fa4a7692a3a4bdbc5351d4b53b9b93ec8abe5352d17e93152865717) (br 83 (br 139 (k 6 12 0x59ca14351b49d3323c0f66a93a1a5094b25234bd524ab24f2357c5ecb6fe9f0969988d4ce6a5ea463e92644abaa4a6e7f314912848949c8d52ce44fd7f54d1b505399b8a992a5b1d) (br 79 (k 6 19 0x8d8ceaba027d25a9f8e2368ee8d21a9913d1dce2b9aa489244a114f8db47232cc6f20d0350529244332867ab9a96ab8f28527e3cc948f0fe9291e4291aa5) (br 129 (k 5 12 0x48d3f21c8f494b924c89284a52145567e4798a52a7292a4479) (br 94 (k 6 14 0x25c1b9dd735155b4f52d0351a4b8fa529264ca8296c044111b1ec97b7a0c53d515f4a59c9333f1e43b8e6a99271d) (k 7 21 0x26a911bd014e51d224369399a8e6a7aa62ca152d13f488fe5354f615434e54ab892ec5043accde2b8f63f8d24991228932588da2c83b9fd4d4e48325c914449c8ce35a451d2993f3b90e96a02c7abe44946a10cd5124c8f46c3442a4aafaa69aa82436a23e8accf535445455fcaac94a7a847b17721d6957e7aa69323da229aa3436b15415467ea9))))) (br 79 (br 89 (k 6 14 0x23b1b1acc63891e9910a49a84912e4791fc33942418c68595b53e36488914791242a3aa527286a3a1e54b5245f95932bd0f32d) (k 7 20 0x2e6a5aa2b517c89244992851b4fd2744525146a5912488d24c9c4792142e896509123c922888d242aad2d0997a8ea449423e94aada345a91a4895245a5a4b4714d4a93b8932f8ada35271fc7122c974b4793d5121dd271e52d50a362fe7918c8d22ca92aeb1c6d97418a5041d6d5d455724494a4893335284a6a9e96c9d1f2b)) (k 7 21 0x11251a451d12d7248b528e8ea4489a928e2a78fe968be508c654cad3300d4950d2c5599ca829b8f246a4e968fe99ab6042ae4899a8b28b55ca149c7f1e52d28cb1958b18ea3c21b3595aa2bfa4e3f8ee5e8f654aae8305aa3e56a9aa22c4c52f67248a3ab3))))) (br 93 (br 131 (k 7 16 0x2ba58aaaa691f3f13d58cccb34a52d01768cb3aea865a937374ed594454756ca54f67e14a4cd74b58892e2995ea59269b1e44392eb08cf5d3e8f2a5b165e1664dab7113165a25c7952c88866b4a7a9bcfe66bd18a5092e599365a95f47a672b0bd4ce5a4da170d18a54a9c5749b42d3f3e8e6a8a1a549325995f42d472a53952d0f54495cfd0d5a94e9f) (k 7 20 0x4549b97a4acac872ac930de2649b4ac531bc932ac7b5ec4c8f1373d5412ac992f4b5a88bd869625fd664da564bc9b4f4930b9c4d43474fa3daf49b5dd5950d3b20c7b5e9624acad0d2cc438f6859124da642a52697a572513286a7a5ea7694aad5e4bd0d4748142cb32ad1e05d3b91e4bcacb34f837af56117a7b27cab3145323d4f0f)) (br 98 (br 85 (k 7 20 0x44c6724d2512c7a9233d4894b90e3383d2952324c874d8332750b599064bd2946d3d2351e2f4a3953a7ad6899369f91b2940d4d2a64b92643a064d92ab5c95152729486a3fb6a4ba072323d4f0f13942e9e878fe99941a68f651927255851b4b53b4cc8d3d51eb99061815053a3d973254d5334b48f4e48d53a5e57842e9f394cc8f2242c912bfa0cf54bc479d62717) (br 145 (k 0 0 0x0) (br 87 (br 94 (k 7 17 0x29e53a7a89926b3ad6af907394dd4917724d4b26d0b53e1f2914149cad2d4d48da5689a961e8de879272f0a642e6aaba7e28c93295351bd4925e72272b1a97371fc9329d5714c32a7f131ed06978b354c8b59c834ec3388152ce513958a7cdd2b4be1f17) (k 7 14 0x14142d3f1ec872a51b28ea0a572529d350c62d8de4b869419461883b9e46b1bc832a47f1dc6320e6e899531464aa4d74ba0f66720cfa14640cdd8544ca75244baa23ca93252453a0ca7a91228a0c3d9dc53077339230753c41a9c419231346c5c95a96b3a8e29e31cad0751ea64d52ba188d5348b2449d1f526282a945c8b455555f6272f)) (k 7 15 0x254a31172d40d511fd6317c8720d0f4e62e999074e616970de8790e45a72aa82a9e49749a0241a9c298feae92a9ca2e449220a39ca2b174042eeb0c5cd2a49414a5278590f0f4d51e1535dd39378a24890f170de47a4d4ea5)))) (br 94 (br 85 (k 7 17 0x2946724d114f51d27c4a92e3f90e41a3a4f90b295131fc6f13a4f9075b24d36227294754322d6650c89d0d5b4fca5a3ad621a45a7b438e92f39444a989ba4a069f89b9eca43f9494353da8a3a545654e5795258f53e872353c3d354cc28eb3ab71b4b5392553e99887ab6a4d44a510419d3f27c77235599ccd5414cd4e8e84bce5894757f58d2f2ccb942e265795317) (br 145 (k 0 0 0x0) (br 87 (br 151 (k 6 14 0xa4a569a8fb0119c93035a4d451fe5624d2aa7a7d1d2ae6f50d115147a3ea6aa990b33a3a1bd3eb38ab99c8144d269b) (br 139 (k 7 16 0x28c6b1fc7b2c2218de88a6a9f8814d4b99c92eb31dc9bce55717c7d859723d94e37a5b0726ea08f6888a4d447b9684de169529c972e4a5565679c9472cd3f23454a8e53a1651a7f371bc7b9aa0ca3a724aa0e469529f0ee565375e56b42d5f9ca82ab8f688c3ca58ee378f2538a654c7414b1b52d5d2974719c7b55e6abcaa65055289a3b2b) (k 7 16 0x4452929d1340489a364b8f6a594f434ac4fa2653aa42cd2b22d3e9b0b3a0aeea79324dad65256b61d5d4dd414fc9b2665289a970b548feb39629b8de4a86f598a72cc839663ed4d264da9e0feb320d67474a94f89eacd5717d070ff4f1ec9baa543476762ae3f916c18f75f4ec8350e562551b5acb95054326d4f85c3d35))) (br 83 (k 6 16 0xa1c3d071bc974cd6717d731dcce4590e4192787a3a83c5c8d856878ee3892a4c87e2987983a3a9304f6368521c9526483938fea5a062373d1de1e12625d7d5351e0e9f) (k 7 15 0x5ac7985a8e2c8df3f24d1710b50cce93a027f26c94936bca4f0f14f50d1d4ae1e96893378fe9a887a3a41c2d071bc4752b214b2419fe2e4da5c958c6ae9368d92e46ca51c56a8e8774c8591dc85254831c49b09d216fa4da2249a8e52ad40f936a3a169983a6a214712547f42ca7ce4ee85ab2528b19aac651a1e9c92b494744b5414e4a352e4ebaabaa48a51e5754e5499acac2d61688a5a4cc1e2e9f))))) (br 85 (k 6 16 0x1fd5b42ca924ca54d91ea384364a8da474323e2625d660ee59a22ae94a81d0c9f5b54f0f4d5334b481a1e8dab6298a942c7f5054d4b4a55990609453d1a9fcd4a54954e5785719c755f4a74b62717) (k 7 19 0x2149d5356d4b49b4f47f574832445b1453509d42c8522e2e8792648a5c07f349bc4520d3a9a8a2509229f126a70d2929369a95d23c92a74a126d3e0c5434d44b54c935390a548ca4aa944d4831948f19d474687f4d56d51c8341c468ca878dea7c2c9b50d2a2553e53abd23)))))))) (br 99 (br 93 (k 7 16 0x1f49b09dcae5e5fa6e3ba9283bf4b71354ca7e3a92244c9316c5d226fd4acf51dd1e598c64bc9318c9f039cfd074f8ea319f49921d36b5137969663ea4a13293494b321c773f93e898299325ac4d5d16a99a262fc1d6e27c59e4a34a665aabb2f5acb716f074da545589a0e33a7e348e6418fa9a8fe4fabe958b75741253325d872dd2327e2695cbd6b19c52e5eaf8fe4f8fa9e8d3074d8debd) (br 128 (br 147 (k 6 12 0x27c1f56a4a86d8e97e25c85254b156d5c8b4fcd6a272f54d4748ed69593e11f2344d474ad53a78539289f61cb427a6e8381f4ccfe95a8e89883cbd1d22c9f4997ebd) (br 137 (k 7 16 0x4bd6f55d475cc5d2bc9f4fcb32d4bd5340d2ab2f53f9790e52cd69589fcbe6616a5ccbd4d49a6c45a664593635ab72f23c5f1bc97cfe5a4b93e11d55c8f999dc35abcb127c97568952e53f5e805ab4932c56ab7) (k 7 12 0x254b555d355ca632f2146927caa998fe4a8d25e8abcccbd1fc9f97a6d6f51c0491e8ea9a11eb72c55f2155b3728e97a460d297c554d2f5299aa7e92812a2aada528ecbd25575334dcaca993e3f96aa7ae69592f9998707))) (br 88 (br 126 (k 6 19 0x1ec8f2bd5b24c552ac8ba5ab91f48b2cd3744d265597ea793e40a146d25c752568982fc5d6b25d0a23c9a27e0661ab445caf44cfab5) (br 91 (k 7 14 0x45d470b5031668994c4d244811ed5d16e9e51d2922c7b7a8368f72d27c7f3d436a4c5f838ca3d53316e3a9506b96a6e40a3a9c9728a844d2b1120503476663d83f16c8105ef54dd1661ab42bd22a2ab64983a2c92ab5) (br 147 (k 7 18 0x123134ad334f51d5b45f4dcbf2e4b323d1d44c6d4997e1a92e328fa18c9715cb324d165c94f9f881488b94b5552aa1497a6e83a46899174447b4ac87479171fd074f986ad12b8b8f60a68ac5c9f1ee9e8388ecad4f4bd0744e6624cb31952b41d2f1ed1d2aa549f9222f8ea88a260a6839eb6d4ad2ab5) (k 7 16 0x3d3d51d5758622cf616d2a1f5268f51d030a22b52d475398baccbf41c1092d4555a3289336a8a3492d3ea7a91d444465a94a7a8aaba3691725b2b4fd2f13396afb0727c8323d2a1256a29a4ad452d2e5474acfa18d4f4ac5591cd513)))) (br 159 (k 0 0 0x0) (br 138 (br 73 (k 6 21 0x12d3f51348d2f26d1d1b49922c4cabc59aac9f1655b55949d235c8a289a14611dc831a441544757e8da5b936b507f598ee5b9568e88bcb47348d49265369593e4596a95) (br 58 (k 7 13 0x13d5545d3f46d25a4dc41444b95251696a56a9cc49b2e5115153254d2f23d118b8b7085a4b0a7eae220a3c5b2ad86ad08f4d90e36a265b8b73f46926d164449b1bc8fa8ad448d175b96554d2f20d1151d569582badc831fcb917d5325a9b23c7b568d295) (k 6 19 0x5b444c34bc8327d0726c2ca64b9293372bc77114551c4911a419d5a488f62b5564d8b94c89126d672655e4fa1421c8b20d5a3793e3b90749d235b92d5956695))) (br 153 (k 7 18 0x17acd2d1f47720cab41d1d18d232dc9b5944756e6088eaf91d4b5652ca5ca548b545663e936559fd1318911d172e4955452d595669187b5a9363ea3c9688896f514d5291732783a3a929365b8cb51244851b48f2d569534972e5274762691abf2f) (k 7 16 0x27d0744d5348cf549c9751c912f4ab12f1f52357d355aaba3fa3a5593e1f52d1fd5d83a569515a4a8e8eab69257ea5a9eabe88ae683a6a2d64e91a6c83aca81a26a4a8e9291eae91d26d2a1fa852549b2456ab3))))))) (br 139 (br 153 (br 91 (k 7 18 0x2f2ea723993760a0644a76a88455c55d24539306fe7f08e5c956488e659afe4b9499ba3c9b1271355c489824591281a6eb8aba9aaaf3f0ad4b5669196a4a8eb1126c93225554e54b304b583abe15ab692a49c45554e6261bca4abf2d5553f9bac41dc8f225269f9592b54b2c65a4c49d5ea771d26e4893f5aa6a2d60e4b982c30e65352d5260ea8a721225a983395462644a3b2f) (br 97 (k 6 18 0x2490a5aacc7722c6725aaf9122c51d57dea88a3d574bc26a5696972971cc6b2b53724d6f10c2c55641adeb8a9249a6eb30c2c12233f56d1e62c832e5491ae5f07) (br 89 (k 7 17 0x58cfd671fd6d20d134dd2d2e54d524ce0fa225894942e7e3fa9612549b7a3c2c4c5456be85a3aa48ee83856ac4c542d1d4787a98b1b5dcb140d114b49cd254d049afa72a494c9c9bc04a6ebfa0e34d44fe97) (k 7 16 0x4ed253131539265694451d2f4852b50b979622c51e4dc4c7f0894d5695454d3149b13a3b9025e9369742e5e262b690a6f9f8c626c8718c833f88924cf54c5692b4c51555265ecda76b9a96b7aee3fa7e609dc628ea31922429263ca551f07)))) (br 133 (br 142 (k 6 16 0x12b3b25caf2f5534fe6293a96aeacd3908b5d4e48f5baaa43d2eac9eaaf9069f986a995f3755c102af1b5372dcb307ebd4fe72225594fe6313) (br 154 (br 94 (k 6 12 0x2bd4f294614e48b27c9b4dc65c98b69b90655916308fa579475120e59a7e2cc9b1dc5b579064dd46c5) (k 7 18 0x4fd4f55d035ccc1184a7a8cb51513152f4fc617ad6cb114a9fa069dae73729eacac2988b52c67ea4ac76d1825195eb096249e449b5290a2f89fa14b55cab6aa97158d4f51d85272b195ea3d446114aacac6b49d6925b8974fcb72bc759bbf427d6d2c58630c9f2da5ca5c7f838974d85c8ef0722d035794b13b578964b9024c962d5d75493f4952e66e7d)) (br 138 (k 7 16 0x554aeaaa9f22c9d10aaaaf2bbabc532a641c97316b8abc9d0b3498eea7adc5796e4bb0d53a49772dc551a49d25d5315aafa8cdc9b15159dad177554cb5d45635696e37936a78b720d3ac697d20d37545532b55f312a298a9e4dd312b481579372f55d27) (br 152 (br 94 (k 6 19 0x791ad2f3056353d532bc7f22c6528d5a2a9823890655936348fa44d5e5a92b512140fd36b9946af95e878fe4193e9ba0ebaa7459a26b18b74da0e9f8fa4187d1e47720ca34dd5ec5) (k 7 18 0x26f0354d494ec9f2158d24ea3aaa55aa78520d0727c895555301b515d4814ddea2d6b326d53818959d89b3148127c85a48895855ead29212f7d6755327c895b4c5558a7a6ec52b5615a5512d55e3690a7d14f40ea28793e173a8a4d3f4ec4dc0d6e40c3ba069bb5b4963487a6e8157a4e9d)) (br 155 (k 6 15 0xcf8b5ed4b5ad1354cb93f559634ba95b035cca7aaabaadc62d7114aa89267d54cb128d61ae959544b75555a5cabc2148324d8b52d615455e2556e3e972bd) (k 7 24 0x574576765792eaf9022bb3b57c91a49730715a574c328cb32b485a48628fe599464092258d255ec69734f051a6c6d1e69ebb90242b1ac59264189f2e54983af426b090ab4ade4593e4496248aba369024a96ec6aaab19264197a2c6b4b26c5abc732ad4f072a4972c357e0f2f49c025b1a5c9f18aa79125895aa897ac6ac2314b122455245515a6aaaf17a4a96a60aa2b4ade5ea5ae65196713)))))) (br 138 (br 87 (br 155 (k 7 19 0x14a5a96242d2531474ad5c5530835c531544d25ba5ebbab54d2d4b725c99245314d4854b5868e8a8aef9741ea67723a9351c54c791c49124d4a5a972449329aa5a42a620c55a575fa8eacc23cb32b4b71fca324e929794d4d6e281) (k 7 20 0x107bba8e41d4ac2936afa8e7f2c4897ea97351749d2b4274ad83aa66294709f14c77b1986a996656a8f49a7cb5552cea7aa640cbd1d13a42936a7a5ea9a6b31058a2c4593e9b55e92389120ba4b9264d9224e96a40aae8da5b49149a7ae4b12258a8e95d5c43790a4da9e61aa657eee4bd25fa13e3fa8ea796244bf52d3166b2b)) (br 91 (k 6 20 0xa49b4b93f49b0c6399125695d83ac63ba548922c732b55726d3e315872d1864d956a3c8d552b69693a56936b5cc527222b8a6a6295aa8a624a9172f4743c96a2e92e969625693a4a93b97a3b37) (br 85 (k 6 14 0x4b5310629263bd252e87acc8312d4c511a7a1e49a6cfd2751d4bc9dab6a3bf49f53c959a95a4e80f93f351fcad274c526c9396aa62749f1fc812149b4d66221d354b5311fe5f07) (k 7 20 0x2247f4c4b931493057238c614a7f24d6355d2e439dcad12f7e8c615ab9244fe5aa7c3f92d3f4935895a5a8b1618b187aa68e8629fa959374929a7ecd53149c81224b11de9e1f8fe34986479322e8a7ac49922c6b1bd8954c9b21d0a569272d4752e28c1fc6e4b52247a3a9d9464c926950164b5634d54f0ff49194da4d6e28524e2f92661932ad07f9da4e49bf49b0dab54facc9d)))) (br 163 (br 88 (k 7 19 0x13e7ecb5394fd1b54d1343c3f922a9ac62a8555b6929aaa2629ea2aaa693cb50f53496c7423a314dc85124fe62a72068ce87ab52e9f9821b5712e4a8a5a40ae29cc9c528825c9eb352453eb3096a54c5498e6569725193989a3a8183528cb912296a3a9b972951cc96a6ead59adc5548944d3e62883a2695b14a32149d40a3aaf) (k 6 24 0x12d93d3c8741c3f63cf540c912251b5fcb559aa287abe9752c299029689b967315554d4ed3f1672d3794f95939a5ac2af20d351fcb7)) (br 142 (k 0 0 0x0) (br 98 (br 173 (k 7 18 0x17c4f24d7f898fe5360e44cb56f43d314d424e1e4ba3c8326e8d962a4ac77723c2377749e9e49cb525174b55fcb7d4d0f323314bacc1e46319d3717d669791eaba0ec322683aa24d8751fc894ed3723d072065a5a95a4b44b96a45a4c7f9782252e7a9162e95ab341d86b7) (br 91 (k 6 15 0x897aae31352d3b1fc7741d4f6041666d4943d4fcaf175124c55ac32541128b41d7f2cc6d2565a5a8319c95eb127559) (br 87 (k 7 18 0x53ca31fc9b928fa3c8ca5694a388de41a6e43926a98fd4b54d2b6268b41cfa7e9469695a4ea5e219363790e52e0e81aa6419351f4ad40c7f2c6b9dc46f52d539b9dc9f89ba4aa7a96a55355944e729da6214e5a9aacc25aba9f49d1e4a552e269daee3b9669a89d28c7724c7f53e6ebd) (k 7 16 0x51ac64b93697a3c4997a56a9e9193647c4d732de1351e9f8c64b8ff0720c9ccb4ad3d5135fcb12636f54d3f1acb524e0e05537ac6a9a0e4795cb69eab14bacc031519663c95a55a3cee4dd070f2b34b906c3)))) (k 7 16 0x226954dd4928c612da5aaba6d1954d3f42548996a969da6e9f85aad1369d4e43d4c125ca32753e819164b4fd5be26ab20ec32da0de3fa5c43b048f96825d2a88bd53f4dd391946d56a9a1fd275b48944c9b22d4a7eacc44cfd5556d4b46145a0e4f8ca2693aaf))))))) (br 131 (br 94 (br 153 (k 6 16 0x93b3cbd471ed531bc994ecc5274ad49cb32268d84959ac64e9763da5c58e7e49aaa979314e52f89a6a3f94f8892f93adc2769d4d46f1ee3695a2293a72bf) (br 90 (k 6 14 0xb6ab69b4bc24cab28caf4bd369ac0414397a1c974daecad8c249abe9d3f49c827ce49d4fe52a5ace4a4b38dc2c4a93241a96388d2a1a9e9fa7b2727f2925d0f21c6f1c535445274aa7a4e8dab7) (br 76 (k 6 14 0x5950faea5e9f966a9926aaa629ac05110a54c565949269d21e5993eb2a62899fabb09fafc93254b325d932de525eca35a53152d614bd2753e6b0b) (k 7 16 0x2ac8354c25a5e85a5a41a5c85a947f18a85acea4ce54b4055e96abe932165fabe9f2566d444952c64d8ce8586d4fa5abb01e52aa5add273f53a388d62a655c4d314d4a34fc6327ca54d89f4bd3549d3f3f9534d58a49d664b50f46c2151317d374c61697a6a88a1e9d93eaf1fcfb4f)))) (br 89 (br 97 (k 7 19 0x1dd22afaa23693e6095a4cc2d1194a020ea6295a228a85a4c8aa938da4fc4fe16958d693adf3d4b5331550a4ad5a52a240e33d42aba4c8aaa68ca529225783897247a928554495a4e99a946d305fa4e65a5255a93054d2e95982b1a7e93cf499cb487154a792efd42aa256ac4b712d24d2255849595534b93546d3f42d015795ac5) (br 76 (k 6 12 0x10115c9b2149f2dcab0a54492a47a625baa25795b0b5356a56902329223c90a3692a96a4c4fa165297e4b95ebb) (br 90 (k 7 22 0x2229e8ba9dacb474cd01524bb534a5214ad49c9b3f41a4da9eaca4890a569367e88a1148926c831a55e9315c8f09ea52a6a2b531bd311161e9a8c59fa9e4d51eab0853795a9388524c6d244a547841adea4a8e8aa9689a4cc99a531112ad1748f2955f0b06920d3f57e161447751c412946f1b469498873f5769f) (k 7 20 0x13527d134fd5315e7ea628912e6b0ab4d52e60aa61b6169f91e950da7f254b94fd1385a6e3ba9a939362691e5895644a94bb95e87a26c4acaa9a7ec54ba16a898293ac6b590e4052d445394dd7e52a364f6de5d80b49aca2dd2d40487214a52ecab24e92156a8982bfa9a560b4b74b4fd4aca9a56a3a9aae949a896e96a5ca537cccad)))) (br 79 (br 97 (k 6 17 0x404b95c55d5245cbf4714e5291ac22aa51f52d1e452ae52696876b88d297a56a9a7a418fa85295122947d4bc892bd2d80cd4b700ea5a852946d2b4b744a925ccfc456769ca7e95a5abb) (k 7 22 0x1294544e8931cc832548f2e4a513abf136859fabb3e96e51d74852e8e64194a4c8c2bc90a568fa58a6a9fa7289a5228ebb54cb92bd2f4fd13858499f4851a43d2645d162ab25497aed5f4d88538a4e2453f58d135bad412d2a449727eaa65794a3e93697a4e3068d95f5358d314b5279fa274f)) (k 7 23 0x25eb52947f2647126cb14cc6f49d531a34ad4923d0e4bada4d8972d56f8aa3693836a3d1b26c5f0d569264b949d474be1651aa637a9e2c65e4daa28098b331145f28c932ed6f4fd5342cb546c4990e628e63c92e978eaa7a027d265561336d3049316b493d53f114b14bc4bcb152573544a330501a7a7eb0a4e4ca732d5bcd4ad)))) (br 135 (br 149 (k 7 22 0x16a4b98323574932bd4f56cb315d57b4e3c9828da7c971ec8f56c8b28d361fd66a7d7d3b2fd37043aaeaf9d92e928bd07781aae4397a47abc73978b35f88f2f646a7b142ee7a80a925e4b557d6328d6f9d92a59a4aaba9e91d0c4ea9eaf97a9ca629ea4b27) (br 129 (br 146 (k 6 15 0xa1a6cb756d6b09b0ee40afd6f55a4e9b926ad816d3aa69276526c98cbcb95bb1454eae57ac6b7d25514e626b6a7e54d2f5f8aecbd5b54ca324e6f292cd23) (br 145 (k 1 0 0x14d) (br 148 (k 7 17 0xbd615272d42dc9755d2f5fabe59aa6a5a8e5ad24274c554d274e4bd26d6a2dc9917cb149ed659c4c1eca3aeadaacc2c93634535455e58a4e00e92c754e5474bd6a4c9dcb15b97a16e9dd74bd1bc8751cb159822d2f15cb72c46385aae43d757f37) (k 6 16 0x51c9f16785a9a62b0e98abb4521d4d50d16a6b174931443cc49f5fa8e2bab1d149d61d319b8a996ac557d512654d5be272f56cb353c42cb121d6a3e95927d43a7ad626427e174f21d7f27)))) (br 94 (br 95 (k 6 10 0xaf10d5651936809011fd024fcbd114ed1d49d372e53a036439729d1c50a8b07f94a8aa1a229896699) (k 7 17 0x27cb722ca31164c8de1f5563da464394548c634453d5751d264715bd0c12f5328d7394a2291a4651abe378f6bd8e329515395b8af4f8ff4f49c2d56e3e95e4cb125ca862de5e56a3a93cdc4da9ea995a0c24aa8eb72be529cace5ca4e13697a46a9a2d8a4ca7e0af276f2c396e9fa6cc55dc4c2927aa964da4d3d316ba899764fa9e9884aa4d3f50c715aa4eb3)) (br 89 (k 7 19 0x44aac9b2c47f1acb753527051e1688a86854553149e7aa69bcaf23c8724c9b10b2927d112ed154c67a06531445153148956a9a0ae4eb51532bd3b8590e4f926588a9b167a4f62280877444af27d3d24c52956afa8e4393e4d92a88ad6535d2a71d0bccdd138e8bacdd1394a9a4d89f9396e98a6416462aaca526495a3a0242936478fe229474fa6e49a3a9396f25) (k 6 17 0x274bf254892656f7342c8559c9b25298a4aa398cbb54ca8a1644a3a3d536224b122c9d5590e21a8e5dc8caf1368ea8e528c65ca9e588da5690aaf8e280c4c7f))))) (br 147 (br 95 (br 94 (k 6 13 0x8ba7c0d335cd1b1ed3d4fcb326c37a7685966bca3a99c046147516bca2296a7a41a8e9594f46d435e5114ad1d4b53240d2b4f6669d0569024da2c711f4a5858dec5) (br 129 (k 6 19 0x5c52b27c162518fe9f982a89ad5293e6db69322e69e2fa663eb0e61dc53f27c9910a8130440946a993ea7cc599569614e5fa11240cc4b926c9f4ed4f4ec2c229029a93f25) (k 7 20 0xad98a3e92e58a02c34954f445714cc9b0ad98a974fc99404ad5dd86929869118d473046f28d0b2653349410ec34cd47265229c94692983359dae211699c2cb7265257a8292b4b749622b3275574bc22c85619354f53fa7ae234979858fa52a2292823a4a9ecad0b4e9ea2cd629f))) (k 7 25 0x4b516b342c9f62646a6abe37a2a97a874f44c97082b5445475e480c95572029298a85ceca3216c324d3308f4aa6624c9f25511599363a8553d65a7e8519269793e8b48cadccc6f2d5115ecd44e95a3d8be9caae96a6a5aa862567ea6ad688a4aada8eafa5e4f9620974996a488e63da5237cbd4718a92ab65f4fc9f1de264cc9917c9f30d25598af96a96933134d53f4c5734954348d3703)) (br 95 (br 129 (br 133 (k 6 13 0x9d2dcc35749f69d314e56b57d5b54c1b4bd264a51f6ba292b2d0cb754e662bb7f4e56561cdc5b932c38a51f5495f53ba1859692aad74c350e6ea2a632f) (br 146 (br 155 (k 5 18 0x151a1aaa95ac639a76a7a629a9172f2e4b328d5b4cc15d3aa6a5e98a769a9eab707d4b58ac3) (br 167 (k 5 13 0x15555cfd4ed53558de99ace958d64daae55d4359c9b54e7e51b149756c9f) (k 7 25 0xb2ad615ea6ab0912149922eee15aae43b0c9b56c5d8c6389824590aa69fab2a5a4ea56b7a7c0eea698b774a5315453aada769a93e619eab70c555c865d89d5456f5f58d58d5525d6b4e972b4a9b4359c22c39a44ee4b96eabb144e92e48aeeee5fd2d9da621fa9d429361365baae98a752d3d48540a6a125572149726d6350d559587ecad4d4ed352dd3f2f))) (k 5 14 0x832e52d57cb19993e5ecbd6d5555b4aca196e5ea56524b72f55797adb292769aa5ebb))) (br 149 (k 7 14 0xbb26a45a1cfd26d4317aa497241a2ca52ed5b51eba2247356e4aaba9f2f0a52b4ee4cab729455012b4b92c55b25d11979461164b64a9ca7e8db140dd16aca4a94cd51d9baaec3015cbdfa9aa76519869f) (br 141 (k 7 21 0x9290a8aa02298de4d94a8742d47264a325ca486a1229ab0c57ced51474ad3f52d51c6f9e9473704e90a30a165c9573347563b393206f4daba4c9729d1f499a9eaeafec556ea69aaae22cab26d165795a3ea1d5b2946f55c80a654f50c0cc2c7b10b479f86113a5293259c2c7327b3b1bd354be6e42d46bd0835e8b142d47404bd2767e9f) (k 7 16 0x22c992ecc114ca35ac5790a58a7a618da9dcdc973d4b7133a49321028b274852947d9fabe2a3534e57f4bd432dcb34ce6e51af49f0aaaecccad294af4f5611173959d7a3ea76a2986186ae977674e5375ad4727cb72747d055adc7b458fa22e724faf67f1d08b4d571595332ea45a1453e6ab8abd6715)))) (br 91 (br 155 (br 129 (k 7 21 0x57e5d73264f530c4c9224e8754d539584c39f89d2ee5f234b4aaadaa892a978de49b16ca98a464ca769a9236d4c39496f48d575556d99a9a7ac945ce16a6a8e4997ab095ab357c9795e4c98a56a9a59a5aa89729fa6713) (k 7 20 0x2d55d1bc975acb14b49f9452d4ad24ca35e646176629fa9cc8d4b97aba5763a57a5a3786d62a5eceaea56a72a297285d3d472529ca8a4ead4bb16b332665aabf3f89af48f30c1057a56a3a9f8de1053f304912649389acd25)) (br 129 (k 7 18 0x4a492cccb122cbb08b9296a4a97aafa5a3d5452c6a23b96b2d525948ad50d69534fd264b9a3aaa2c902b8a24bd2e54d5a6eea4aaeaaa9a9c88616a86ad2c4731bc3792645a6caa9fa9ca5aa8a8a2e55ab4a9acd9de671342d23) (k 6 16 0x2929faaeada6d1527c2ed7a88a4a135458f63baf49f3f511a791f2324d1d04e46561d72c524d114049d4c4bb0771c52a30ad4a2a3aadabe6f9995e2fac27a95a6293f3f5ec4cc3))) (br 79 (k 5 11 0xa56986a78ee81844bf48b418128aa02572648b53d034dcad0b12b7e94a4297a56a164da7f13) (br 94 (k 6 20 0x2531326d1d4444dd494ecab54d8a85a063ba86889728ed74bb40489a5694976992748da164bafebb93ab3ad4a38aba6cb9184fa52972aaacac693a40a6eabb1480d1d4589a6a9e8a2c4e163fa234f) (k 7 22 0x1bcfd57d1d44cb92b45320c9966c5be2a8d8ae9aa4a8ea8a20dfa2b54d4951d514ff370893790661a5c9bd9c4d481628fe8726a455137ea3a56ace3fa4c9b1654a48526d16a393a438ee5d92ea6a6229b165d9068998649ace5766ea5a5a0554f26d494d5315349344ea2c54ac1bcc31fe564192e49aa61f4fd545313d66e8990f29928228fe61972b3a9e778895a139544eeafb1a7acde1703))))))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 117 238 (0x400300000000000000000000000000000, 0x8243a480000000000000000000000000) :=
  (br 107 p2_0 (br 101 p2_1 p2_2))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 117 238 (0x300088000000000000000000000000, 0x400243a100400000000000000000000000) :=
  (br 102 (br 128 (k 7 16 0xb92554d50d9249c8d2b51d253fca149ca707d3ed729b51cab6498aae9fe48942292b1a6eca4fa5e649224da82ab285214ae529389327d2750d215244153c7cc3125559264fa82459865388f93e694952f324c37ea4e4dd2f49d411156f1d) (br 136 (br 91 (k 6 14 0x23a8c977335592e466468b8d6954f457575324b9ea4a8ee3da7a53d2226448c8d76504fb8ea6c488531ac9b4ec11592488ea9918e9e8ea3c93) (br 83 (k 7 16 0x23a463b9d46949426e3e7fa64a1135a78f249a462ac9320c792153648e4e910ea48932349cd5f1d54f4f52324234a7b431ece253e4f47187191254d52d5154d4f6323a93f4da8e5e5334964f1d29e0fc2b1ed36619238ca8e9f) (br 85 (k 7 16 0x25e428864cd8c79418553d5764584d53565525224863b432935127d190419ec617da5e8f9a18e85163d35495173d49f8ca463a83563e9a8f692a47514bd191857938a5497a866aa3aa0a7a091b18f2a4cbd3f35492a7d3d504c4aba4b9429ec763e23e4192aaeb253d28491475f62832347c534bc934ce2e9b) (br 97 (k 4 12 0x2f3255153d3893e31ada90a9240acaa1) (br 92 (k 7 14 0x8b2992e3dbec93a0c9147d4724d2697906247252eaf20d4ea3490a4a97926cac22c664b8de2d90642aca7702aa64f51b48b93291a5465a8922246fb49d434bc5966a499324ac7d2d1ea91a5f2b3a88fa568b5dc935747b9ea6c5d932498999593d4d92a93922a108b4da4e9da464188b958723f847ceab292a9b51c9723d329f) (k 7 14 0x8ebec1c453188463b82349a554129e16c3f2b9268fa324953553d194fd2d97a861d55d8ea64418e297a9ec8ada4d9fd2f4ad214746f5d56d4664aa4869475652049724d1f1c4474a8697aa8424a50c8c634d8d649a829f)))))) (br 127 (br 91 (k 4 12 0x11d4ce5a90a4a951c49d9dc6b524c516cb9) (br 92 (k 5 11 0x3da65654e4a7525434d4912654e5da564a94231c7cc9) (br 93 (k 5 11 0x23aa7992b2c7c751c4970957da43194ec38c7d554c8ba40a847b) (br 149 (k 0 0 0x0) (br 80 (k 6 14 0x13992a46349f71d4ed474cc8cc5d4f12a38a871f4854923a4a8fa44b54ab4a4998c90a4891f465393880ec754d45c89464d523a99a9e955ad1aa4a9c81) (br 83 (k 7 19 0x12d14c2c294cb6860ce8d9eafead926929fb1d53c6aa728e92691c644c8a6bfa66acad6a1ae63caa2a5a5a948829ea9e107291d54fb199d6b2a293af743a383f66a94a9e99a469e9aa8d9c84d55b50d1a93913293549948a322c7394953d4a5414d45348d7b4cc5e5291d48ab1a7b4349e3b1f0b66aaaa9c8723aa6a93a8749) (k 6 18 0xe64990699a7e8d25d4d1ed715551746425365585390ea8d8f9398ccd5254fd39594fb52c4745d332347548d218e8e29532491))))))) (br 126 (br 140 (k 5 12 0x2464fa427a8e29ca5491a3a9ca8638a55218f9eaa7174398eeb704348d4d54cfb485554caecc5) (k 7 20 0x17d36c94ed3924c955246709726a9c91a9b1a592b91352663e4ba7cc50974c8de5c95b1219ba3e93a92629d423a7c9b4989f53c9b14e46a70f54a91a4c9554d93e47d92ab0adbd53914d4953b0c28ec1abeb0c7d2345d214aaca485351068f9b52148d271e41d27c9549a863d9168911f919268bafe3da6c63e3e619dd4e1124d92ea18ee34956b0c7d375da7649d3725d6f1d)) (k 7 16 0x2ecb75c52b4ed3d14d3554290a6a95a765bc8d7f27a43b1ea5a771d10a8fcd54d25459264912a24aaba39a9a7ab2536268d21224d98c952349948cb2ced6e1c48d0b74d4c93d4a68ca54992451d0ea489eaa8a3a9b558672e4812652b25c9b47489508714649b1bd5309b46672a3c8d1d53811a89a3a429ca3a546322c922a4a9d8717))))) (br 98 (br 130 (br 149 (k 7 19 0x22e7925a8b24461049ce64a25e69dbd2d55c9b8b9498a953a7abc9712d22d35505395562e8aa669f9154cd1e948039832d4f52934e46b12469791e3db0299a825356f59d5f56d3d26eaa97a4eab91e3ca025d504914997b24c794fd5ea9) (br 155 (k 6 14 0x494b72c4f512e056af25d06165a38f6aabd54ea9a721ae9e4a953171dc9ea92ab8ee4a9fb394048353a5e25562a396f23) (k 7 19 0x84a5a99a4ab68eea3926989ff234555513d9ca2a58602aac9c673d40d2b1c8d274f4fd235622daaa11f2345cfd4e454e8e809fe14d479197f99cb54e0fb2d4e5174cc9155536549251aa34902913047d4d95255aa653a8f23555393b8a77a80357d3c2453158547594fd2352d49429d22aa8ba46a4a2d9529b1564dd3e2e80a725557153d5112d53a9f25404b72a4b193a535b))) (br 128 (br 148 (k 7 19 0xa72bd5b4dd5d515274bd2b10eae9f66988b49a4a2befb4bd4f5f4934d56d4955d55a820d389485355940ea6e38a14915054e60a564fd5d25d4134c812985e3e88e918e62d8c64882f4ba5e12f2347d3c8728b2b4dd631f) (k 7 19 0x27ea94dc48eeaa5a8a938a7524ab2dd411269790e60957094ad3749e5aa692d14e91c7d3749d2b454b72bd7750454a4aa6a6e95cbd03351a4fd0833f63ea9a4e2c2a7db4651f495b0a96a3a9232a9e95887a0cb425ca796c244ae92b0a5e7d194b94266a48a6e34c5559272aca2afd25b4d91aba1a42864d5156d29d656050996a831f49c6b555feb1)) (br 126 (k 7 21 0x8326c53889215514991e4a9564b9372941a9e5b84a8d29ba044092aa72dcab585499c883a6c5c22a4649a4e5b90e9792f15555192e423e91a5a955949718e2e979233fd41053c657953672aa90aa0a6e7aa8e255124bc5d0609523d3b8b8e64397d8ca7b1f50d1554cceb12a40fe25c8f48e9e41912a0ae27aac5215252524ca926e2ea1a6275) (br 132 (br 88 (k 7 14 0x2e246ab244a8e832ad492a53320d474895e54a9e339eb354e5371ec8f4cc535386d5248f25c752a4918fc5c1069114e2ea0a5e9f9524cc975048916c532a48d47cacfb096a0d418fa2e9988395bfcb692246a6a2931f28f4f29e5a25cd34de5723) (k 7 16 0x4ac87aea9e5bcb53d48c5c8b92253948d653ee5a9ba56548399e9632266ea793699a325bc5d151572f23d3914e55a9e9da5b2308357cad1b3523e20c6524e5a4d8959369124cff4687fa46989a4919fe47aaa49a447b538455369fa6ea3a7657a449319d6e51c69185191e41d1d55607925e3e7daac6d4d48f4dc9119d2b4481269145eba919b44d1d552d5)) (br 138 (k 7 17 0xa7c5c8f2ad3b10612e48a0d5329d4f8b8e6a1ac49595e49927545534848d53c675f54e4d9565bca429d163392e5b956672e465104d31629721cb729e918e6912568e4d952578bfa868faaeaf21d470979492a43a46b1354a99592b28e9596e48a9a38ca4a94f6aafb) (br 151 (k 0 0 0x0) (br 127 (br 140 (k 6 12 0x117494a707b59469b8aa61451729d2358a451f234ae912834853f276bdd0d5e96aa64ba9e9192d5154f48d632b) (br 143 (k 7 23 0x515254f5350ca8d50d6b5644ab55331d4970a63a91a3692e328c2b10a6a72e4aea876324d495852556d5d50d3d9aa824ba42c186aa8290a4d4320d292354e43846a5a9e8fa83106a7578a718c975c841aa32d49d455053d58d1ca909ea4c83538f61f5525c841cb562910fa9b029abcb948c9750d4141a9e999264d9532b) (k 5 11 0x14c69584b1234652253b1064b9525794e4dbed3109b19cc691a774f2fe58952a7a472b))) (br 139 (br 145 (k 5 18 0x11642952a3a929da57252c4b75346914d7232902379125894e48a8e3f96e9da9e45a572d46521) (k 7 21 0xa4973394ad472a49703b14cb94652e46a4a3e846ae4c14d8963f8ce4e48d55c9726d560fd526329c02ca54d4645d4952b5554114d5e3a9164b9826a8d525a9daae8ca454d14c7558a8e0919a9029b253194dd475392554b4c4ae6aa68eaa09aa929164b8294da8e1b54e234954acb92446523ebfaaea5a565c9aa9b0ce3daa24da9c97b189125c791fc8b14e204d54dcb458c64aeaaa96c870683)) (k 6 18 0x652b4954529d4d2dd3d50d539fa7ab2a9aa8982a292e53a6696aaa5b957292a441a56a79524896f23))))))))) (br 106 (br 132 (br 88 (k 7 15 0x2fc7d33135354fc26cad2f48c4763e5ba47372228e95199a329dcdca927c5b8b803c75491d47d4b63e4b5355247d959494e51f475194ac34a3eabcde468f1a69ba3e95a32269321f4752451e831234d5554dcfb0fd1d6991d54845cff969b47d48e327aa9caf) (br 84 (br 83 (k 6 19 0x49a7c7513449c8c890f45f27c915546bab8e624d1e299fe3d84fec71f2455588a2f1d0ea48a34af) (br 77 (k 6 17 0xd397a7e4ba571f55cff45c592444ad1f54c934f9226d4cd230f47553492a329aa46a0a7ea9926aa9834bd534d6b6a6a2e57a2b1d) (k 7 19 0x4f9265b8a64ad374bd171266992295c7cbb5d1d44d0ff48c7318d2f3b92b49a664962229ada48d334963f1d2467fa569aa341963e9fa2e9f53c531dc10f3b2d8a63b9232b2ec10f2b1bcbaaaa4eba9187a2683c89b792449192639a664ba24a2c55178e91d53c531cd1727e9a0b649a7d4d46a3caf))) (k 7 16 0x4dd333fd175c54f2055d1ccad9f69ba4a59dfe496472d1f56da3ab2a8abeaeae2a0a8a8c85b34d5d51e3a7fc7c8caa27fa6a4daaa48a4c8f8e23e84565a3d1f4934da9e9b89abb0ea2da5e928ee3ea764992d2347d1e63eab1175551d4fcff4da76af))) (br 130 (br 149 (k 6 15 0x4e531565494a5454b5a64da55411ecc309b9e8da3ca8a98a3a8a91a24b3d4551e2352aa9266618fa419ea96aec446669c93ebda4669906b1) (br 155 (k 5 10 0x41d451d244b72a4c316e54986a38c35d939539072306d5153986549239ea9e30e7e968d727) (k 7 22 0x2a4b74cd6b5153d4c46956493504814e4833fd292349122c7d03b9353f5ae46549364fae2aaafe47aae99a3a8a93d48d31555114b47ac764e4744fd2d92c9c4ce4e4d95246987174a6b6a716e2a6e6999a69198626258b4d5b154a9234a130cadaa29ea2a4fab21ee8e88c9d292e33328e48a72afbfc29c8d4e2842a6cac6872aaaa28aaf29cc5c50952ff123234dd3cbb))) (br 136 (br 74 (k 7 18 0x9127c7322c832c4545564d95e4492e458fe50d62339522a49f2ec9720cb136d752748c4d1225dac477284ab7d926b09064f95e176aaadcab24c9f2bd36244814854e4ed174cc9329d2f8ca4e26d3549d4795cb42ba9b1dc6b20d2f2ed3b2ad23a1afe47854ccd752bd2322e5612d9993e5395291d1d2b4649b7d93f5155d2c4672bc6149e3f1d) (br 88 (k 7 14 0x2ecd327df650a4e1ee569a97c4ae7b491634acbe0babfcf5554ad27136928f27e8f95ea1a46002811653552491475a6246895246723d174bcfe286321a49121c7f27c6f36a0c44a5a9ed1c916988e548374faaa5b64e556327a8d350cf51431927c9fc8d5549e3aa7) (br 84 (br 142 (k 6 12 0xcafb1bd554f47d89a61db52b4fcc6a8a2a976d4a82556d58d4493f9eaba57c95210da37a7e3d9124fa8627b3f4854334cfb3aaaa4895ea7) (k 7 16 0x5da6d550e4929a62f92699aa22aa2448cac12229c7c9b928de6189a9c519d4b023d8b250923251d4b1a4692a6aa3a2b49555f605b2f958aed15475d5354cc2ea8ab28aa57a8e50c948cdfc959bcc31ecf41452ea7690a3d7650a56aa93416a2b1f6055950545aea7e97a46a4aaa514c34fa56488ea6d2b24faaa93a6a8b85a99922a7)) (k 7 15 0x2446734c8f5548926d2b18d56549455291249b20656123258fa8aaf05d1d69290afe13ea8c7d191bcc3579475b92350c6f22cff5654f1a51953aaa28e97a922fb0c8b26c535546f57e573d1029091e45d4eaaa320ac534665693cb4ae98695916d3225274647f3ec4d2293649d2b9096f1d)))) (br 151 (k 0 0 0x0) (br 122 (k 6 21 0x60d395dd5350d3b4fd695966a37ae2954ad7d2567d5348d284a5c74b7029a3ab190695558fe318224c63f8a655ae6538e64aa57350df1954d6254c9b1b4952356e2358717) (br 127 (br 88 (k 6 18 0x22f272dc7f0f6a74ad7f244aa4a95245aaa9f95eab9425b8ff1d0a6831237da869ea3a50d2345e3e5088b21d065791f49d7348d4f19) (br 91 (k 4 6 0x2a4a13aa7a8e97646a6c93) (br 93 (k 5 19 0x4324c0e8e2198c635ab63f21e3e9f8d249a422992ab58fa9b25d3b) (k 7 15 0x1752b4851f5ad4945c5b632232838b9228e8fe9526c189869911a4c94248a429aa4e0ba7248a86a0a429ea3490c9c41cd49b8f825a6726c5350c6d25d2b398c92105526e3e57a649124e45a6690a853d8ea9c5393636ada086934d4634cd234ac798fa8622632791ccc31ec99254431fc934ac4ca464a91249a4a9b23ea74fc2294e95abe3aa9)))) (br 140 (k 7 14 0x958ee4fcd5232574355d2b605452ee46b8952aa85b1dd3d9acfc4496e5592a1568327d2b968fa25b3948cb74a52b154a950c5c30d532dc9b4a4a19693b9c9531d09691b391532b57d3d9a92b949674cd2b45d3b63d5f52e3a2bf3320d764fd392853d2352b28b1d27e471f) (br 139 (k 7 17 0x1bcd2951354d15d4d916338de4f8fe8ea8423535634915747d2851d44a9202f3548d395551d4da9d2b09f2451250aae53a572d047151f453c75a647a4625b3b5550ac9aba45a447d13422cc65392aa38e669c752b5454d9aac417d222989192e7519c8f34b02b6af248a3b2d4a9362d8ab1d4912352323c9b0fe479369d92b1d50adc4fd223a89a95a922462a42aaa4ac919888926c9523e3aa9) (k 6 14 0x9ac7d2953c91cdd2b4ec4dd1e69a869da52a7a56b1107492057130c8d574d3a393e8f82e94e41d749f6152347c9b8e93795a84b6b1a4f895a3c8d51ca79a92247c8f2569daa6a1b4e3aa9))))))))) (br 122 (br 96 (br 130 (k 6 12 0x1534e54b4cca7d1cc926f1d2c49b94e25aa73688f268ba8e96e25537171dc8e8d2a193aba9a90227d623b95e284954d9a72b) (br 92 (k 0 0 0x0) (br 66 (k 0 0 0x0) (br 132 (k 4 6 0x13529d7913447ac4539a6929d4a1) (k 7 20 0x7d4491e4593eaaa9caf2dc69061a9caf9a8725b8dea38ba2c93eb11635896e953255326cb19d54e93b264face5b95ea993697a622b2a72bc891452aa1820d2a558eb1f49d4129d5358aca61c7428661ac46d1e63ab2aab19147565254b5314a91eb293e4dae22ac2c51d539514f95e3284f94f1d525254abf4714c44aa6c4aa8e3691eb78b94299847e3a92a8a98a8695205554e632fb))))) (br 100 (br 130 (k 6 15 0xa89060ff330e656b18aaa9ac4d31c458adc0dabc7722e49e7a9ca1491594614d55d5c92a8e96e5da6cab) (br 136 (k 6 17 0x9ea8a69d2571115854d44d2dc932ac890532bd414d9264f9569a89a4d56226aaf8be8923cb18ea4e8545d5d09b1bc8b558ce3f9722688f5893e47d2b1fc9b1bd155d48b4fc9f8e9265ba4e951766d) (br 138 (k 7 21 0xaeae4934c4af2dcab0aab89225ba63251633310647d06aa9f7735252b49d2f588a6318b94aea6499494d846a6d5e5b89b5596d99c5c286952357d4ad4d3f5623b9765595f2913645d5d2ad3124cd322eb72564da3ebc88a9daec9f4a8db1d) (k 7 16 0x7d4b48b4fcaf25c8350d29448b1468db1f49c3a96e4697208555a249723c4191e4692ea5ac42c49f4be6a968daa5abab98fa9210aaf1b5539ba9e4d49f574954dd354fa964aaaea98a6a0ac51d4c44f8a6af15d3f54da890a3f922ab1364aa3a3691ab77dc5d33)))) (br 88 (br 83 (k 7 21 0x1132d5447d47ceb174453d1338fa2e9bc75292455315582a7a8fa2254e3a1c9114193f2709a902b2a9aa3856aaa0d4f25c054e661a969b8bf551f51f51c899a902751069f1be2e07261ace9bcd46949e3a27d2afd1534de3a4f906aac642673719d4f8ba7a047425291f4912053345506a7c5e3e8c847bec6747c9159c8b4cd3d54e3a9392a8d) (br 125 (br 132 (k 1 0 0x7f) (br 136 (k 5 15 0x7f2251d2bc555b4a12e55d46551285174ed572bd4395a8e4fa3ab1a9294a54b7) (br 142 (k 6 18 0x143465330951d563a5916b3ab6af8fd9ba8299a7aa1d655b8b9579badaafa32b38e661aa6b0a56a1a7a99cd48cdf4509292352b1fd354aa674708ba5491556a646a869ea76b7) (k 7 19 0x1fcb75c4fd2344a91e99a6ea4cad55256a8a9aad8bb4ad4d4d67e5baab1911b1f58c27cab318fe39ae6959872d5744dd1ea38a6559867d9a92a508578e68322c9a9172b22a9146aa60afb1a0d731cd5326a398c617e9ea0aaa9f30dfa20c632453514cc3556322456f17)))) (br 143 (k 7 20 0xb9a6648a354349c26a9551551225193eae6a7ad65c93eb98f633ab23092e4591e8ea5e9ba968314c5784a91e44a5e9bcd45855b2ad839aa968ea8e40cb4a5a7e45aa32941d8e2efd5040c635a8f1d4f5512e66a2671d4a5514ed7d5d5458ca4f11041a0473184971d49146a2309) (k 7 19 0x4cc4aac699c5c533f48d1fb1d27cbb30c1366a8e88f4692a4484f7e8de8ca4e8354d43186359334aa8a948faa0a5a23d374bc9f9a90a8ea0d5f30cfea98188fa948f6a7986a0a5a7fa184754d3d4cd5150ca6c453f9384595e8a8fb5d54cbb515554a52d2ba9ac754d30e320814cd065ca0a84a3aa1266a3a0a4395e9525c892451b2b)))) (br 130 (k 7 15 0x352d1854e99cd5652dc3aa821c90a4b8d246a6c2852f22c69504c39e83c92245a729b114a13a8c2ae892cb55f4452a29e4fc955f4689b2b25a53a9ea3a82a9af3714ac4d51a2ece49fa7d754b49592a2327) (k 7 19 0x11f00d20c934ccc32dd414be5a3391c1b53c7b22caf2dca12549726c7eab22e92ab28f2908631e5659a92e49a7c4266a92a4241a449a93684a6626cad1b1749c1bf321ec546d1a536a3942d695e5cd3e4ce824987b26aca6192e14245abe27d4ea0a12750de42af6a09864fcae7ab68a2ae83d93e4988a9384a5bd4515134755f52b11))))) (br 126 (br 92 (br 130 (k 6 12 0x1492ec41594a924c8d00e83194af1dcad8d298ace46a465492a8a9769b0b23c8c23895e59d231f55d349521c8a3a1455588a3c8c934dd5d45d152a51a2353ea7) (br 139 (k 7 20 0x5d495211150a34a0d4f27d4d4dc38aca4288a90a5f1f56c3953c674566aa689a9b80d20a35490aa495151cd3634882bc89a106991a404a6c8aa3d0a368534bd394b48f53d79214611a44d3eb2430a8aaaa854ed0612a835c47d56d4d264a729a9e114ce6493eb1) (k 7 19 0x266ca54afa4f98723b28c6498faa58f2a893e6092a34a629c9524d4c91f4a92c65eaec7d4d1574da7a2f64193e49b2547469524a8773ea4ea98952a458cd52129a8d026eb3354ed25485321f8d23f9944d4953d23c9710406a6c934851a58b2646a4c540774f5064ba724da366a0614dd959223562ff))) (br 100 (br 70 (k 5 13 0x12d4ec93132a19a64cac69f9271f53cfb23eada9e5b8c7174da6eaf11eb1) (br 91 (k 0 0 0x0) (br 88 (k 5 13 0x1450d475214834bc116834bd0a9f1353725c0157320d0a3a88226a3d3d41515) (br 54 (k 0 0 0x0) (br 71 (k 1 0 0xd) (br 96 (k 5 10 0x17c1b578d23ba6c752a90238a7aa48ea9349c874dc83) (k 7 23 0xf51724c97a15213fc3d8d34da6e9d8be3c9164f84593e408b31f1bc691353b0fd263b9fe23a9fc7c49a6ebc937173fd0a90a2416c9aa2521574b2a86ff8fa8201d8f95e498f28920ca3c95814a5555855328efb4b53b3fc975051285175218e91d1291f512fb4bc02d129192eb98ea34c7c5f19e2e1d62aa4aac978498ce895c63e9d9063aa929baed05))))))) (br 88 (br 74 (br 140 (k 6 15 0x1678fa2e5b9f691a76a9c752f4e5553fd292ed1d25c55252fb24641a3cb71ef1e48d0e45d4f4e66ea99a447da6979167f8ffa194e9baa6af) (k 7 20 0x45c8f3fc9192e47c7cbb414af39b66558faa1906b5af2cda7e2f3594b5819187348c8325dfe978831073729d5b554aabed4f08a67032750675790b351562e48e0aa9880cdc752ed598a89ba8eb39fecdabf1f49ca3c8d538e94c870aa9f90148c831d49f2ed6b3ee6a174551d5558b88b15ea2916831547321d275e4a701d264972168643aaaff26b532dc9aa7280ac234c8e3a89)) (br 70 (k 5 10 0x598ba0a8a9058e95ea72728fa467519ca72bc55a0e6a9ea2519) (br 71 (k 6 14 0x5b20e024f97661cd54524661c753d46448d178fa3a1f9871523b050a68aaaa82a3b050754147517224674fa5e9b88b30c891ad2e0749f40a761cd5285) (br 83 (k 7 20 0x8ea249f53d3d46423aa3b4cab11d291ccce358f64f9061fc7c44abd054e5291ac8a368eaac952b88fa4dc991f4895966acaa8a20d6b50dfe4fa7a8289ac8d29555278a89708950e3ea585e91a4f354fcc32a63a0034193ea38ea51e3a53e2b1f55414d931ed413a8fa54afe8ecde2e85) (k 6 16 0x22f3548d290724c84a5f558da5490e3388e578d64f9a71f047d3294bec839a8da2384187f1f53d3d4f8554b9353593f54a1519))))) (br 84 (br 93 (k 4 14 0x254ee499871d535414853b5cd494f5653fd05) (br 128 (k 6 19 0x2c7452255b97a4e90abb1f595615259530d152464da5e3ac8d435746523c9727ca726aaea8e4a92e4f89a998fa4e619612252613644ac22e9e50a196ca50d5f1d53541) (k 7 17 0x29d1750c0566a91a5f1f4849b454619264c632a6ac21ec8f254730668d586f29d80918d3b48ca724c73448794da0a2c28950c9b5649930ca741414e779290aa1ab28cac2828ca8db287d17cab29d6523e539264b8fa27f41597528914b50e3e4b9f6b7b02b2a6cea4ee2b1d09b4548d5253d16d598fa0aa98a7524814152f3ca6c8f1c47d23a894f5154287d57986235269f))) (k 7 16 0x1d63a8926d01464474ea409368c93726d6750cfb555352ec748153d0157a54b727c1bd06368ca3383ea0c934aa7a3588b5792a43a9a45a531d415271b4b74d8eaa7844c75591a53d194754149549c6b4f91e8d))))) (br 68 (k 0 0 0x0) (br 130 (br 70 (br 149 (k 6 14 0x2542ca3c971947f22c834991722d3620d5e26ae44391e3b9369190649c9b5ca4a4a95e40a844a8835095eb10771e53f2145f5c92a58a2a24649d5c95284b11f51e3d95ea9) (k 7 19 0x2e55d4d46525c952dca91dcb10b141972489059d57481195425855e5b92a4b952a781e91ea8aa48b2dd3520cef3710a9aaba4947127a8f27d230f5151a4823d91d3fd092bd1748d624a824b2748d15428f657cf552338b88d2549564ac8d293ba9c49d3e8e92a5b95e4f492a46b1a2e595757925439455729b)) (br 74 (br 149 (k 7 18 0x2a7350f635af6418d2b12ed2527ca14744748b20d624993e3ba4647b4c2c537515394965a8ea672724a60a4e8a9168b8f62032d22d729b1c492a926b23cde50ab228a464d9763d9268ba66133496ae3da471d3a86d58a22a9) (k 7 16 0x96ae4c12a2a94a4bb2dc428fa851dc7b55a229393e4b56e608da5483896f230d2731ec6b34c9f08aa95751e57d3ca38da14e3a5593e3d8e23e90234891cb4af554a95744295e259522991e7fd251156d1d1ed3358a9c53d3354ca98a9512dc932bca71c4a953d531a62e978a1595539187f8e8ef37)) (br 142 (k 7 18 0x22ea91a4911848b2ce9e9254053d1ed524f522a71dc49d523d91697a2e4bcdcaf1d5013fd315153351d5f5ed3748d4130d532b15721e4e4d895b0c7f56c9f2b2919fe9b186a72ad52a14b44ad2d1ed2f938fe69ac4c9) (br 84 (k 6 13 0x2474f26d3356cff285374990ebc8ee36a82a7895914b14793e2566095f254d851c7b234cd315551553cf51713e8a91e4553d2292b1ca8223d627d) (br 88 (k 6 15 0x45c534a46b44496c9c96d6d7311c7f24e830b94b8fa5788e4193e5084d554c14fe4e36cac8bb4c0a69eb4d7320e4650a5abca8aa0c053951d551ed11938538b9274b5179bab6a7) (k 7 17 0x2ac2f27fa7a96db4554c42032d4cc96cf45513547b3a6f2326f175395e95b040c280a2a3faaa26abf2b11d26458115359e8d3231ec5c67aa9a7f2744517139a4cb54e4b4911dd7b29d553aa2e2ca4e3d4d56d1ec9f98296a929aa4e5262e2d8c25d4dae44f46d4bc9f4452d93936a4902a1)))))) (br 128 (k 6 16 0x179633549d53649f6958fa40a6ea4887114c94de6abb94298cb5595744d4fb2bd2d9bb0a2bb612eca1a46a95e4c98f8d32c48b604af9584caa64e4da5f1d) (br 136 (k 7 15 0x2651f174b124ca129c9f26ca92564f9064d89354942539621b4ac9f2855919c914cc8b2bcb12eaeb5d192a3aaaaea2e9a853d335ca464fb242a90eb0ac4af958654acb97d94f2d23ebaa56939354ac1d2bc2f4bd1f5b527588af5494f1d) (k 7 16 0x42cd4811a4a1489064fa5643ab2b126cbb1624297655b25191dd3350c5893e3eaca2e4a126d1a3492b2e65b2308595869a7a2e5ba6e649372913b6995e558e647a669197624699a5a69a872b58834aae5d91e5bac4a3aac9f649371d))))))))))

set_option maxHeartbeats 0 in
private theorem p4_0 : ClosedState 117 238 (0x2080300400000000000000000000000000, 0x2438080000000000000000000000000) :=
  (br 142 (br 143 (k 6 16 0xd14d48f26ca7264832845ce6e9ca8eb189e8c74b4e56351d6f55da258d391bca929c793453d9aaed27077a5a8619ee6acaf6bb4e5432bc93538de3c8579774b565a22ee1293992db) (br 161 (br 104 (k 6 16 0x50acc8758c794e9369caf46f30c9fa44a955cc90c0ae69d5e54b9ba7aa3935359362849b2548b2453f53937ab93729c7b26d5721d3552d3d9cabd23) (br 109 (k 6 11 0x25d3d4fc3aa9d3559c7f295471b23fa8e5492284a7f4d11b425575e5374fc8e14e9fe3c8755d474f67299af4c9) (k 7 19 0x753648b4dc5d29ab72549955c872c4af57c9b2724ca62578a130cc94dc992bd57274b12de7ea3acc568587023e9b35d4fd5730c8e518a99dc4351d61989a79e9479985994f6130c9faba3a942619dc9b2a7573654b4f67229a98ac24badcb118e46bd22d6759a72a5946b09369199a4894a5491210e598e253922aa9624d91252c256e224a355caf29d47244b7619b29e8c32dca74fd3922e6735))) (br 155 (br 108 (k 4 9 0x1232bd8699b6d53264aea6645af53557ccd) (br 94 (br 145 (k 5 16 0x93a129a92a9892eb58f29cd4cbb57cc3186cb8c65dcfc8355cd1) (k 7 18 0x3f96eb5a4e68a7e275094fd73346aeb30d6bf916c309a568fe308ea5893aa309325d4e57976ab8c6d395a4a93a428f3092ea4595f454f53f345270d668943575984e9425990a4b8ee57dcc9341859a5d673348b28586472ba0a2b0d756261aaa57a7e4ea7a68a62314cc4cd451fcc329d5a418eea585c6a6afad709ab953508a19f857d5da229a7b39)) (k 7 15 0x2be13574f45d224a757d3922ca149d330af55d6e5897613b5729c7f22cbb16b45942af59cfc5788f4fca6abca56196264b6c27eb350a72276ae0b576648a754c87157879429ea7e9c916b31169315d55ee2a69169fa0d5ed113212ec3334952ed3dab9625b94e45845dc55328c992dd5f35))) (br 140 (k 5 13 0xb399a5da9cb72ae5b8c388cf4992c54d55d31b39773f0ab2325cd9) (k 7 21 0x2aaa3aa6459ba42ac381534b314b5ea9a25e8e6496eb0d6c08aada9e9691a3773675332245fcb74ce429aa36a9aae2dad12dc8d9868dc84db344cd2cd425696245976289754fc8b60d631364e90a499172346d55515475e9475857943c8b57d6322622a755ece49c93a7e8d95ec3aa6a758c6da7eaf99a5e95e9a91b23d3f0fcb759b0d570e65997a6495eabb46b69ccf4d9))))) (br 144 (br 143 (k 6 14 0x5aca72752f344c923c9a944994ed6b20c20ee69d99eea668b39a2872654f13297b18873453a5cd6325d7b53aed1b2b664ae77d3168aa4a7a4e93d68851af4a52ed4e18e764c942af) (br 131 (br 154 (k 5 10 0x1e9864c95e91234bd2cc2ce66a6932b9a9f47aea9e9eb46a5932b399a9fa66bb) (br 158 (k 6 14 0xaf4cd3f25d5f49d531ccb751d4f30c54cfd556190e5dabe49aa645839a0d5324d6657a9c45a7ebfaaab3a9a2dea6a3992afd6c52ec6af9662ce8e30d335d99349) (k 7 18 0x57d1d4b2dca4a972f49c0e96e6cac661976bc95a4d93252e9f3f2a65992e3790661b6a9f9954fd5d6b692a5cccb3a8ea49162b4bec3b0c9d334c552c9b59cb72ee5e59aa614eb352cd92ecc32d2b9d266630f615554953e7e635615c55b5fcb393d34c8ad6a6a0d5f26d5b61d5554d4f1bd479fa96aeb1a06b41b0ca7aecb75249b9785bab54b5864f45))) (br 167 (br 83 (k 7 16 0x13352d454d5474fd0f46c8516733563619660a4b72355f30ccd2ce22a6846ab5472749743cb34d4bb5ecf5192d6a6902ca8fa88b0ccd2f50f22cb39e94aa14e44e4bb3f87aad96634b0251d9d58d5ba6a7e5292a4fd8d5846f28539625312ce8b49) (k 7 29 0x116cdab5314cd3958d976dc6f25d3fa4ab6b8aaac343c9d2a49b2f49514b4781f6ee9b4453d2f5632652e9daed875fc4b94a4e94225d524aa1e123a4ae2ad8e28b52d734da76b73354705346ca528c952668e99a6a01c8b47a7e9d829514713bafe2f4471dc9d25d3330cc94e5494d56eb3)) (br 173 (k 7 23 0x2bd274fd672dc16a7623a8a66a1e1167f2f50f938b8906a6b0d2ebc93b4ca3225d0f4d56eb358c93a7e8d986a994d52eaa9a8b359d3f54d35a3a72186db1ac8b2dc9357d4d51d732cec6c9aeeb5afe8dabab3a1e628935bae26689759ca92dcaaae2b5cfd1b618a3a1ea2af55f535676505b61ae62f566499cc6154bd1ad6aea8b399e97d6b53d514a3d754d2de92bc93f4e535536322f4a133532a7) (k 7 19 0xaa9ccc3a4ca322d2358d354fca3852a44cd0ecce8d85370647a0da32655f62d7b58c3148d199fb0d0f13a4fd235857557d4758d5330ca35ea32bb2ba5257f2768f46d35688bd4c877618a3a7ea693aaec3c47aed4e5b8b5d1d5d4ed3346ca3dfd3357da24b94743c8f538a65ba4e56992a29873d0a68d91e6494aaea765b98693a8b4923719b9acd39))))) (br 136 (br 143 (k 6 14 0xae976a88bb9da7a5096a53af4dd3256701ba9caf2f5512c4c923c5190e49aaea495ebb9eb6c544bd5d8ee4d9b653ace48cd527) (br 147 (k 4 11 0xb6a92ada2aa264c1d3351c914d50f) (k 7 22 0x12a4b90e5398654aecb9ad2a3b5ee191ab6a8e5ed0cb12bca5254cd5ccd499ab3a7aa4acc9b9a9923aa32af8b5425492c47f28eaf4cd4f324679dc6c2f4a94d55e2268e588ae3a90eb39b69d82f696459096d8de3f95f4359c874d91e2862f4b1325676dafe33a6d6315ac34ed47a78cdd249d555635fd474ed76c389ea6a5b9424eaaabd544b54cccd28aaaac6bfa7a54926bdaec6f17ac33260f2f))) (br 140 (br 154 (k 7 19 0xb69faaf3d5349526461b34a694eb39322f91e9d99b6347d3727a9f946a9ac633a96baa7eb1a3ca526d072cd53334b7a795e4fd4e23ca7335865a53f29d5554c9b2cd6353d6547da21f53b26cc529c894bd652ce12bb14f47c952ecaf319625396e43a762d69a66ce4dd) (br 104 (br 170 (k 5 19 0x41cbb2bd7d5acb357d51b990e87b1e9f841acd5156e76a7acb3155d430835792a5da1f2f12b39) (br 166 (k 7 17 0x9d26d2329c8722d2f08691ae641a9e83aa653aed4330ea788130ca72a4b52a69eab4a15966f71296aba0ebb11ab336caf544a71a4a122e6eb2a878d2869194f63081acc751b55355cb59ba9e0aeb296b375d8c32ed2353a7739) (k 7 20 0xb1a9c711f46918d0f13f9ba3698aa63594e21f3746d312146929d6a4da3e9cabcb2a72abab234a76a1a3698acc4dd314fd5a40e72abb0c9cda54b30c7d1fd954bd6b57d39545239ba7e4de9e24d66a98874d93f538d2bb))) (br 109 (k 6 13 0x1595153f9ba3698ab55503e528b21133729d5553c8356ce430e6e9f89359a5e4d8595795558d3f539395163eb52545892a43932b5a3d3f2bd532ce6e53857e8b374c56b4256f4e54f4be3ebb) (br 129 (br 170 (k 2 2 0x15b30d4f) (br 143 (k 3 3 0x2666f4f9e932bb) (br 145 (k 5 8 0x95152a7b5a8f18d764a85691ec3d34955bcdc9b) (k 7 20 0xa192eb52554f2febb30c2db5f5954f1dd3f5699a6eab253d3f87a724249d61d571b48725cb72cc8b16154d14cd2953f0a52cd7b5d4af5aa9e4098aa8c3c51aca5796aa92cca3185652bc9d544c36551e62b462d5069faa6bb17635ac33654f568c3509065ab2b39a688b52d574fc9d2bc55224a15a6e2b3b5a9fb02a2952abaa2c3ab25db0c4e54bb8b0eaba7f4f54e7b37)))) (k 6 20 0x57cf49b2ecd93749ba466e94f4d4eca7af6c899a6294e5bacb0f2e2ad5ad4fa692a8daaa98a8a4f54d5f4cd4ed4f9c83169b0f57d3146d39554bb096adad2b8a9a6ea8b3b9facd1f))))) (br 152 (br 143 (k 6 17 0x9ece4994ec4de72a793da393d5791e39906bfa5eb5d9d6f575392bd375d85b64b6c34d24b3b4523053e8a6128d3d5db0648a4e8dabb35) (br 145 (k 6 12 0xd2b7255453756d2724e68ab3d248f0bb59d4b5cd435469ad10a5d9d6f5e9a2bd91ec1cd4853250f) (k 7 26 0x4ec7f316ce4a9523ba9242a66871bc41a1e974e4c9598872653654d5e5cc2b57a49a66ac8de61ab6579664cd5543087599270f13f54e7aaca9f3953827e854f49b575063a95b55324a9838bd364995cc57cec9728d534be6b1b4dc8f51cb721e0c31dcd13495a59b42c49335543d474e57a0c52dd7361a8f554cd3954545a490730c8f6c9479ac9cbb))) (br 143 (k 6 16 0x41952499364caa253af4b12d42950241adebeb12ad1f441a8ca98184bab43b53cc521d732bd7a4d94ebb1b408e4db0abd56ca52d672acb12b9b6cdd) (k 7 24 0x16728c9d344ad1ed6b4fd2f58c8f5dafe41986caabe9c81ae06ad4e53f1a2568eeab957a2aa6a896b3447754ca75b559546729fd34a6cd66e525353453f59d7f43e872336cb3554abada5991aa38b39d97a1474193648cd55d2b443ae6578b73b57e92293359ca4697a9f1b)))))))

set_option maxHeartbeats 0 in
private theorem p4_1 : ClosedState 117 238 (0x800080300400000000000000000000000000, 0x2002438080000000000000000000000000) :=
  (br 93 (br 129 (br 146 (k 6 10 0x2f6ada6d373156332a519364193759d416ce7a544c53adc52f2a471a8936b6b12999395c497524a59aa1c3355d5c6a2b1af75d5f49b244af9a9a24e95299) (br 154 (k 5 16 0xa3cb47d4f56d2f53e54ae262996529464da7a47d3d49242ad95252a7b4155c2aad533) (br 150 (k 7 16 0x2f6fe41a65495b53d4cd410895852353d32b6a7aa0a92998a0a6643ab547335469ea66919226b5246f1224c98ecb1c44c94638a8265a921fa3ebe7f2fe29a7aa091e519264393e06543aef5f24cde5fd4f5dca3505329b14951e120ce662b4811a4c71c57a57b14013afadabec2579a2a72b5a7b19) (k 7 20 0x2c47d5c66e99a464493e5295a7f08f224595694ac5047dfd5aa9167bfa82a79269b0b9a467f9ba565a9364f95243a8c6893225d3630aca126be51a9e1868321028cad25ef691b2699d7cfebfac625ce4cd034b44715053353d632a545af99b3d55c16b375b4cd546bebea56ac859e9eabd7c66b2aa7d65715ae7b19)))) (br 145 (br 149 (k 6 19 0x5ecd5394ed3d56466c64ad525413149b2a68a9aa5aba8b59e9f6c70e29e9068f5fd771bca88bfc652d315772f5394d53d26b49b1a82655595dcc526d612f69ed190931d19476be97) (k 7 20 0x26351264bd4e55f4ec630a7474b55d509caa727d98aa09528c92f4c5399281d4b541495630f52f4667a9db1ca31374c57aaf95f9caaec499a0a7cdb46afac74f5845eabe64962c72b58996a829d95f1bd975446b27d419e9513153b504a592d25615058f4bd4f36559a29a299b4e3466eb3973a8a6261d634e53353d31525675452daf83fd3c63a6ca311c6f292972d539344a74dd7a92a7a545331ae7735)) (br 153 (br 149 (k 6 15 0x5444d952b7a7a9cd6571153115dd1d19b5126545b9ade9eab2b1a92a7a5abba73353467a9b334ad3149523cdb2a6fe9aa3a5feb6b7aef5f) (br 109 (k 6 17 0x13d9ea5aa4a4292962319264394a3c9fc9d55d1d151526ae63a9690a6e53aa4438b12a545a88f24ca4248a5a52cd4ad) (br 99 (k 7 19 0x17f4f551125a8a3a353513347f4752f4965a54d7453d6f56d3b52ccda292292aba2f5635fc8796a62a09269cd26aeb9b325aacaa7ab6a489992a769cab266aba58525566a2b78548fcbd314a75753bb196396cd457e5a41a92ad932b8a5e92a229aa76b195321) (k 6 14 0x29496a629294ac55b54930ecc97a96cd4b18f6838fea912d97ad698d253b5c5114e51d5e94b4e53b57549545a29090714a4398d491332d9ae3ca7)))) (br 177 (br 84 (k 7 17 0x27aa58b6c7265379ea6e90a1292a3a9a8f697a76358b68709121df657aae9da7c52d372651e4f9963281f63a4c2d4893d9325697a0a5264f51d55d375253526521438872651e57a0c2d4a2c25254850e4c92a35a8c3d93ea7) (br 98 (k 6 13 0x52a6a9293a9e95aa7c85090be4ea765791e9a87644b452d24220d2e499023892a4ea6a57af4bda9c4194ec7) (k 7 20 0x6396a772b126c72d4a529cd1425250c73884b4714f87e5aaee9716d3729421d3e40a6eaf94afb3182f294b12652d0c6fb41844abe5aa5d3b112875194f35167ac902c3e15394ed5757e8ab5a9e96aca9e83ea7cb12bc8f31c832d4934f53b9aa6e13741c9720d33454bd6b4e5355c49d5953d908ad265454ed51595352d49d0b33d6894f19))) (br 81 (k 7 19 0x14b494fb96a12419fc9d36c41a6a90b6ccb27cfb1bd774dcfeab98a494fb2d46f36cad5dd573199d2b26c9a84858a5aae67d20cad2429b5ea324d54913b849364ca3b2b48552224632752d1fdb64fa1c8c87d27a9690721545475cd19b5895959194f9329712a4c9225a95244a322324a9fc912a5096d9369a93aa7) (br 185 (br 65 (k 7 17 0x28aa5ab696a8ec70fd1913d3fa1d3b23c451d479264651fd0954a3a9693b5c632db0271954162a3321132b89259db56abace57a7a96cd45058a4493654a324ec9b50571474a9545118491925507474a94d48f25d3227b3523d6b2b) (br 73 (k 7 15 0x121464ad5b5314ac254c3352be9acb45b50ea58fead93efb4f5254dece3aab6ab93a4c87e548db59d11439f621e564d44f57d575b60e5b5254252b5a8754fa3c438fe4f843a4288a12674aab65aa4a9b) (k 7 14 0xad4b4a2dac677da429ea4a19c7155cd68756c5312a5494a9695a9097a6d9fc548e24ea5a27b354b52b43a426d887338fe8f0311949d31cbd3445b38851548fe9f0ce9b0674249db8a4296859cb6c74d52119d4f275320f67f4397aa7))) (br 125 (k 5 17 0x322bfa8229a7aa5d9c8f5dd5b1bd7b1fd6f25d3755d5f) (k 7 15 0x15d514ce63a0e9b92eae985714842f66290a728ca0f7f1214f9b7110abb6d2151ccb27cce18e0e0e2aecf52f474994858e4f66f4b21ca3a0e9a8cb5fcdb4fa42bd8aecf56d4c53541d5b4945b26a88a7abfa42836395b9bcec88a7a8ea7296b2e8caf61679ea8b510c3195dd1d42430a7a62a128ccb70e18a47a1298d44a9475454bd7b4669651d1d4b49f2f5355dd2f2b)))))))) (br 109 (br 100 (k 6 14 0x5a8de2d5363593e4a8e287244851364fa06c723c7f08f45d364f96a6394a8ea6e26ac43f917264634d91a5691eaf) (br 71 (k 0 0 0x0) (br 99 (k 7 21 0x9c9313242526b2892a2f1149d129eaa420c9a93abe81a669c8c64d9226b5355747d5048d95a06a5aae48a0c634e49b4993b4fad4358f6438b6468c65093e8e87d26d4b5053d2a47b2148d244b526526af1398ca969995293a86aea62ad0fe4f9064495ab58beb1187228b638a5a90a2e9391d9992d52d274c5212b533232939371d27c91c088e96c9b484712440c95ac193290a0caf27ed6a7) (br 94 (k 7 15 0x45c991f5069ea429aabe3790e939fcad23a969266893a4f53957483344993fa6c06d2b474d63649d51926569524681ec7545525392b52145d36b5abca1a668d89ece4a94cd434455d1471d2b48ea7296a3690a0ed6475374c5214ccad68a6aa7) (k 7 15 0x256892843d2b485548c63b84195aafdbc71215254d93a48849a8a7545d5d4d483214155178ca4a84a6f3927a54a6aa394a84a44339128da62aea668893a8bab54e28e95a8c9928487146ad1c49140c935784ecbea59369340ca311b3aa6a83264871c446a7449a9d3eb5))))) (br 101 (br 83 (k 7 15 0x1794dc8728ea7a86a5a8c7dd8c5ad7a4892a449524d8d6cd54f5be46688e76724c11b631ec7d1fd7c472f4994981ba18967d92d12d254254f58d3550d495447191b1c5497a2653591a4e8cae29091e4e90e9f) (br 87 (k 7 17 0x2749b31c8f2544393f09284a907b254ea42a28d69ca6a8e962152c5284659292b4ca3363504255354664202cb19598a4da8c5494795ad612a96c25354f48d4954b5049b2849963d0cb52826493e48a5a5895250aa28c9514ac9125a9d27ca984a6a5c5af4e46f4de4a5a89d465354949b4cc0c9e95d8e8fa649329d925474994e93e98a6ad1) (br 90 (k 6 15 0x4dcb1a6aae926958e693b445163284c0c4d942388a168a3249545574bd4d547819b2871624d4aa8ca82a5a0c592453919d23235262452b4da12c7) (br 84 (k 6 12 0x212a326c2b92246a4e8ea3d2b28d4f40d7a8e922b1a4684a4a9f344b18934c936224754c49147455689632569353d4140d4357d2384831d8c9148d2752df6c7) (k 7 22 0x7d26d4749c204595051e43a4e4c8aa3e9370324c55e324892d28d4b24d1b939354da7ca1abe50a7a7d8674ad3d1f506a0909464674fa46315194d53d5052749b1c3f80b65690b148d40c586129da429aa9e2c9bd3b46d7b4dd3161d4b20e8e4c92d8ea4e7f5192b4e80f9263fac54f639031fc3f92688d453948c4ccc5214743f963351f7274253e21c634acc549cb12753627d1d1c5031e50968af525))))) (br 99 (br 83 (br 181 (k 6 19 0x50d2114762a864f9228eabe4cd3690a4f2d5c4bd49d755b68eb2b1ebfa0eae9a29eabea1a7257e4699d449c8f68e936a1932af0ad224f648a2220e4a9e87b8ea429c93f63) (br 104 (k 6 11 0x1ed0750e6a2aa128d516c6a8ab2b8a6aa1a322195f3d27a4c9224693e40a2ead12699a7a3a8fe4d95e26c811a4994d49128523a1a4f1d) (k 7 17 0x9aa2eacaa35b525071ed5f084a0cbd1d53d57d39c9afe56a0ebdd8c9aa2e96a3b332a292a8aa4c8c56af74315a48a464daa2a3d457b2b490cb54920d094cc99a7b6328b4348d1d3a9314855f2452553d1d4cca3d8c10d0d234c95e5052d585654756357d3348e2f81))) (br 88 (k 7 19 0x62a552324c2bcf65487d4f47b48d2da1a0d072b45697cc915e9f254c53252e5a95249d4244a4622e62a6a972d45f224f63e93212d62a5ca1264b54453d2a47d418ce2655e224952a4c549d264d1fca8a7a99a068b8fea4a5a5095a4ce4e2864b95a5792249cb58b81282a1a223ea128eabe3d83b40d521834babe48a2e57a832d62a4f6b) (br 98 (k 7 17 0x65e128babaa09a29ea432b494632863da8299a1c6e9ea42228ea5e90a425268315d53d3192a069aa969390ab2a429ea449b10911d2b1747b41a8227a7d4b509234d157d264ad36af21214d4359cbd40d3b1dd2358cbe5797a79115211f44945c81184894ec8d24496a8aaf418874c5214b48d2049a28321424812bd3b226b6ad) (br 68 (br 86 (k 5 10 0x18c730fd2717cd639ae63b9f62692a465435055d23506870be35906aea4e9f) (k 7 18 0x4cc931250e4da2e91c753123457d416068a8ba4e495419eaa246a62b29d435a4642a0646aba49a7c45d1d52c452d80326879508ee499451c46d0d44d2347545d1d8490a8312584a069ea9693a62914948d5052b4c42aa6506508624aca1338a10eea957c8d1d44749cd118d26445229c9920d266932989313a91a6895491325394b80a99295d44914d8b88f63e936688eacad1565245112354184ad52d)) (br 73 (k 7 15 0xa68eccc9b27c10e831d49f8492250936254f299a831d4c55d24509235076883ca6c834caa48cabf094a936429529e82392a96a09220fe9526c856889b4cabc549223e8ea46542495a29391a20c994ad36b5) (k 7 15 0x831329f41c7726d0907b3ca5a7da1225e3e9ac993ed0e3386b4fa463b89556c3f2f4992853d1f536bd50c631355d1dc91234c91152119d06ad1d5654853d4455d1155a1ed034f8228ea5090a9f11d6541a629193d4d51751d6749d4b5763a48aa48c93697b2692ad6a1a76064c64c8f62d91a1e4a12148d1a4bd0b2a5a82ae9227d1c4c91934314d06af)))))) (br 100 (k 6 14 0x282afb149b1ac7f2653b92a72ad8d6afa3a4d96b172c49f0a2ab57f96ad6628c52664a439630350c0ba7a4c93a2689d26d3d5164a50e3a4fa62d1) (br 90 (k 6 14 0x3752b244ad4ed0926d4b2328ba6a4693692a7c9357d4312e4e962aea8f0306e4da724993284a06bd0174d4f69593e9884d29d26d1) (br 98 (br 149 (k 5 13 0xb0b12ac8debea32a8a63454d49ac5cd113557c873da76499468bded3d) (k 7 23 0x233175142564ab0a5eb5a7a8c974a929d591463c8b623ac29e94653a122e75158d3d5ea83671bc7b07fb992c6f29aae518f640b0b172a5431618b97ac2a7b031950649a0f473449b5ec4a902549268393668852d593da62773453d29c5b24c9b0d890a1246a0c31c0d314b48e9113790adaa4941165192a509344a750c9b28e8a50e5a485094b60606d57465094c5415262ead)) (k 7 21 0x26a4d428cfea1a5638a54a935a3a13725cc63891a953b89da8d63154a9235574ad078bad61745d394752d1dc9728d651a48550cb12120dcd91dc631e4593f87f46a54a941a7a08384a428b9fc9927ca9152935955a2650925c9d13f6b45d361367f4c48e9364ba4d376887f19c6f545452a226a929090a838ce831dc6b1c4a950c9b4d4d124d4ebd))))))))

set_option maxHeartbeats 0 in
private theorem p4_2 : ClosedState 117 238 (0x80300400000000000000000000000000, 0x802002438080000000000000000000000000) :=
  (br 108 (br 101 (br 129 (k 7 18 0x2a55f19c5ac9d4f1dd6d315432dc27e7a9b9065a9764ca572321c9ea861773d504c352d6ea28639aabe3390eb689f9632b2554593c4419d464d9522a9165093a30d392ec9b5b90f2127248d374ac775548b254a13349d2369e43a4f375147b4e49b1bc7760d6f48d35136bb28c832dec197650a1d2b5a89fa6aaaa7d2b4dd392d58719) (br 149 (k 7 17 0x5724ca130c87ad4c514622d6a4e92a6289522d1d265192754d43c2994767579dcbb0129064e942af1d552af2d46d2349d2c4bb53ccd8c92a828af2a5594e5514661e2d4af54d4f3ba473707554ae29aa6e90a9a9da0aaf98aa1a9e5ad1c11b548fa478f29f57d865896aa192b27) (br 144 (k 7 17 0x246a3a1eafa645da3a41a8e9da8aa93152723a43a7615250adcc3af855629068d971535551e5313166a30c8743d614ee4e29d773d2544c952a59dd271f55f5548b2be9a90b3d8eaca9dac24aa9f3709d5b90a4a952629062e298aaa9f31483619771927b49) (br 164 (k 4 10 0x219ea6a48a629ca7f1b5754d3347d) (br 130 (k 0 0 0x0) (br 154 (k 6 14 0x2bc3ed2a46d5260d87112d49949d3148d4d4dc5d96a6266a7a6291a5ba9a2daa2aec835495e13ea93155557d8629d455ac648c89ea6e631448dae2a2d049bd75472b6995490f1d) (k 7 17 0xbb2dc7f46d2723a8ca22c310e832c422c633ed3b8c93296c8c328a2c8d1b4452f49e32a3a829888c9355b5756d6151149c49d3761936479bc7b0dc8f2249d21545539065dcf444d05310a79eabab1a5ea2b12938cb478eaa453))))))) (br 91 (br 77 (k 6 9 0x81c851d4e523097d6c765549138a2cbd234ad8893f8ca629aa46b55e91a3893a2963a16240c8d074f92648912a7) (br 131 (k 6 13 0x4b4bd4cc4f97b275358658aa2a5a9ea1a6296aaa29c640e6a7274975694a408a95d9865089f91ec352ca7274bd22d3f212423f95aa9ab682a769ba662988894f2d48a6317) (br 83 (br 161 (k 4 7 0x2628ea4687cfc918878e946bd524a5) (k 7 15 0x1194448b5752713f2dc749d234ad43c1de3a569762948d4b49994aad28851926568da5dcdd3f4cd0f2109f9452756c9fc3c932451da6a0a9f0469269b90f214161e11721544b559e229a88724c618eaf450a7349042999128d205492c4a5284919c94b545274b53f56c96d249acc53e465374161e2352d2c4914cd7156c7f2955a13e3490e479163d96ca34cc892b63b17)) (k 7 22 0x285212347f2944da592ec34eca92233358cb6c3c3aa1e30922468b25885344bb48c256ad7175fc8bcccb14f51649976007054ccc345c8bc64914d4bb818359024895a3fa2d520289426328c7f48d4b35a3a9ac5c912a448d035694647a2c2972e54942c321eb530d4149d5122c792455d5560611ae635a6296a6a8ea425ea4cef3710346523459869396b43)))) (br 93 (br 131 (k 6 14 0x9693e43d442965657aa47f29caf2958aafa824c94e6193e30c734cd524199b215b427697a2236aa4959f92719) (br 125 (k 6 17 0x9f4dd445552aa3a9eadcd47f2a56d29d5f12a8727c95514751f4cd2b52d5367e4b89795c649fa6aabacb23272958ff0f4dd49) (br 83 (k 7 21 0x27c7f26d335e8f64795a52922449b648ca31cc7b4cd524fc74c55449553c21ca3205b6484ad1b55211edb2a47b54e7e4f92119c975449f9192b1923248a5aa8abe336664aa0a43c44b3a9e9b8f6a993e91c3d49) (k 7 19 0x5692262a424ac0d332a4991cd4928c82a3a8789a92eb52563215a549865a99a3692b191329aaca37a7e9e987214b5054cc6da331d47cdc4a932464c32d4a321e30e3337478f64645b4fa468883123d49484952f4ad2ba8792a99a82c54b8c52a46f4168f2b2464bd234b5532428c94691a9e4aa9281d9cce998be8140ca519caf23c291e483244892b45e9027d0fa951c4b54b90e9b)))) (br 109 (br 90 (k 7 12 0x8ca1eaacdc8da569ba2e87a0d3328705554a52bf314d636a6a6e29a8319d271f443aaa98a8aad27e324c48ca633549d1b4cd058ba9c25e569995aa2a4e9a90e538674fd73273434d54f151a6a62a2a6b2b4be329b) (br 135 (k 0 0 0x0) (br 94 (k 7 17 0x2651728d272a56b20d4f1fd3330cb2cf4ad2a5734d53157d430ff4f4846f8d8a3cdd5b5cd3358d4f26296ab62e2b54f0c51749e2214cc324d535ed3349c774e4ad8ea9c1489fa5ea5a4f1d446b627b1d4bd035953949d33a1819a7a92959329b) (k 7 22 0xbcdc713ba845f2a437a0c7f29aafa0a4693e5ad1b28d431ed4f2348d8da93a7d52aa8a68fb194cd55102aea4236a669ac749f46d4f22e915254a96889244a14148327d32a7234ce398da4ba42be91641a66a4aa21219baaa46a5a53927195454957d423fa9e2c93e829223a9314ca228f)))) (br 97 (br 83 (br 79 (k 6 13 0xfba49f69892244a3a9aa5a9f99c4489faa6bd285219e951a794b1b0e246aa28f13d3348d93a2e96c1c534712848323e7e8ba6291a5a9aa3719) (k 7 18 0x234992841ed1b4b54b1f527a3822d355d4152d4c6724d52220d39284914b502232a52646d46d311ec598ec5d5522ec4a22a8a5a98a6a4b51b51543445054c55541d069388da93055b5354c4814849bc5d559c81e9dd173f8fa428aa41a65391bc9711d5b4f4938eaf491a2e8da624ca0a27e4492f434dcb19129f8f73d2bc0e927198e82063a8ba6283cfd494d522a9)) (br 94 (k 4 7 0x11a49a86518b2af1fd55) (br 98 (k 6 15 0x1470ee6e2f9dd1b1144d1652128e4baa48123424571524592a62e90abc1f90620e32a8a92beada48a9555) (br 71 (k 7 16 0x9aa2c7725ea88da4688d9a8719391949a9641a7c8ba0a2aa069928495cd45120632a8a0e88932205063ec831b53e10d22205114852727c778e927a4a941d72e4993e48a3ac1a92474fea314b1fd5b20e2e2d4a54b53d2847d45a0e488b2af) (k 7 13 0x27c379162e91a05b3d1d51d20c8d5b53e1d48d1b52ea923aaa848a3a9c9063fd6c8d5b53ea50634595281ad48ca8638883549f6818711ac839fa42409328ba8f0727afb5256d4fa5a23aa94b5390a927d064b95b4de0e3ba5b19257432355ea1))))) (br 90 (k 6 11 0xad8ae49a8e9bcaca74ae62a1a6a1f622a2a7697a1e9baf40b49f2c88a5ea8282a22232a71ec9927e6b17) (k 7 16 0x8353a0e4d9464a95b214141ac9353aa44dd2b3191a9892b3d94e0ba3bcdd2b4183bcdd2b51c5c90a1e8e92e438ae0e3114e5372c50f4d51d2044ae22a489f43c839094326e3a7daea377b4754714ca35b5374d5434ed5146d0f4c88328654841a2c6f9fc74c8c45511212b50649c3c378e2afaf651c6d4e2d646a733711b2b1c55741ca94749f00b5326220c568d63bce5214d66e8e93e95a8e2ebd))))))) (br 98 (br 140 (br 158 (br 154 (k 4 11 0x58ccb31c9728d214c525225032a4bb) (br 104 (k 6 14 0x81ab43987a864190e5656b5366e8da4a34acc7530c26ead31d3b276061f49b4bd2634aec1744721d074b5148725d514853f1a48543c59d4e6e92abc11d5e49a4e9fa36a7) (k 7 17 0x2ae7da369dc3cc34c4ad0ee40a4a18692aaa56e06e296a9b3f1f4549764695a5794ec71d491a9b3b48d8d43d4d654555164a2ecfa58ab256aaa0dcbb565552cccb21586c2c0c2b4af46d534b4c34fe62bcb029da4a6553ba283f53c9b28cc741ca7214fa516ab21))) (br 168 (br 150 (k 5 10 0x4ed1734a36988af959629553453e56b5a06b1d64c3) (k 7 18 0x45c4be6e65a7e81ae6a9a877123595163b8b06d096e61aca32ab28fa4498f71a9a06918ce3ab74438fe479464b8ee93a625395e6193f54d2b48c9719cc720d3b614c36e9a3455645ed2b34dc52316f171f4c3594a75295e6898e044d12bd1a3a93a36936269764ba94cb29d45634959975930c654c425d3f45c9a43a767554d344ad3129577be94e41a4ac6a86979a355)) (br 178 (br 86 (k 6 21 0x2949b50d6348c795dd4b2a4590b455185996344789b4c493204a56898e4494e7d963455649d2b35546c4c50258ab2cccb571) (k 7 15 0xb15371aa19865194e8da5e29ca34dca53766a4d68a909377049d4865a50d2f2752da695ebfa868193a53cb5315f5212954daaa0c1669bc5c9350ca73ee9a13740d3b53655814858d45e4a97c3c51531549f6308d229f2557d4d4c46940d594ea6a21259aae63ced3741ca730cfb5365abb)) (br 166 (k 7 18 0x47aa65b8fe83dccc73ed2f49c30ca54796b1a4a5598fe4193646a964ea8650d4b4d54f555176394558d355bc0c5851e7d8bb5b91a63ac73b29c23cdc9325d43275592944726d3129d5aaa849a9e1e2759331ca526c6f5fd2f9590f4ac69419374bd3b46abc5155929cc34c5523493acb) (k 7 18 0x1171bd4329d2f344614e92e5898f7d52d8d4842b4ea5786366ead5648532cddafaae4dd2731c8132cfb2de7690d143e93baab1a97ae28bc948d22e6392e5491731aa2abc81a5ca946e565b94e30ca75daab35))))) (br 144 (br 131 (k 7 14 0xb307558e9a4aaba8d93a344a52ccc725448a9eca9345c56833274712a4a75d8a74c535155455b8bb274b72b566515315552e5da9d3f1e4b32b56761af4599268da5ea09862149d2548d2453152e8e959474bd4d585a92c335555419995f5067b2d12ba3a2e98a7a9692f2549b1f5410c3cda975b4f57fb390e9b81ac7161a045331c9b254bd24d6eaf) (br 139 (br 155 (k 6 15 0x1ad73cbaa6379a2af0adcbb0c9715ab32aa8315ab8aa64ab3aa713196aaac3a4a14e41a8c7b43d2554c4adad5e4b53559d1c0148f2de6ab8aa6aa95b5b48c5949d9692a52952919a333) (k 7 15 0x61ae24ad1d4b49c5954a96856d1c95325551766287a6a04ed1254a340d0f165273249b92acc274af23e9a9a90f9d90a2fe9994ab190647a829da4f4da4846a9c812dc7d26c8f40d3b92d6d23246aa56a96a094aa4ac681a6aceae240c85ad99215ab32b6c34d47b28ca54ed7140e8f4f)) (br 141 (k 6 9 0x4ad490af9da8ebb8eb2529caf51ecaa4a56a0cb430d7a532f48343c7f48f2a9dcf4a5aaa8e59a765eabe98a5b35) (br 129 (br 153 (k 5 8 0x23c9d4b52e2766e47aec7d2ed5d2f52d4db1c6481720a5a52a6ab3244a5adafe308e296a6eb7) (br 146 (k 6 11 0x6a9eaab2b5952d14b3715d9b91b3532e9a91a418ea96a9b2f5c5915fd4f1fd7b9ba4e1052b2c9279a87d51571594b76452d53d8f3b) (k 7 19 0x57f069aad6b31ecbb23c8d27491294771d49eb1c9b13b4bd535355e9a98e29a6392aa9a5ea2a6aaf2f5964bd3606d4a518bb3249161cad58c9d2969eb59f4b709a98c6d28e359263a91a774b66e26eaf2a5965e8312a56608d6591e5dab7671d5234bd4995b0c5993b554aa96641d1e560a25e967452448d2766e0fab593a4692395535272cd815167ad1))) (br 146 (k 6 15 0x26e9f91eb5a4eadabb7318c93cf42cd0ed12e6a990f2b53d654f47f5ad5e49a8a93a8e379664a95253b2c75) (k 7 16 0x59a4665aaa97946bd1569e93a8e54aceb095e97a974d24ca5d753b0914c561b2ab6146a74bd4117659b454f4fe8b372ceaaaa6a7a6e9da4f2b0af68946a7a7e95afea6a4615d5b4dd7f2cd6124c755388d5b8a390e519265ba82b30b3b2a9e3ea4649a9d2b13f5396e9da82cbaf9413464f3d)))))) (br 132 (br 135 (k 7 22 0x2ee765799697cad6529d5f48d47166a3aaa2f53aa3946b692e5490a56912abaaab32de2e21da2a2a46499555150595cc45466ec2a365d926a29962cd172bc6721c775bc9795a5e91d041123748d276a77353ccb598ea24ccb2357d5bd692ed5348e5602ed0d069594e59a8aaf23d231d5a325) (br 145 (k 6 13 0x96b2cfb585674dd4963a7e8b98659cc75394a5193a830d14e98e5485d4fa6924c792a49d5e9d5654fd4b4153b57d3113abd96aeca4a62bfa76a0a5a81a2ead50c24c971ad7a469ba4ea4b2b) (br 141 (k 7 15 0x29d65224a941ca32c6bd4bd314ac41a6aa09354ed5f28d41a3a5e9ad453f4152528d4354d415254795abc5195e3f94ecb375252253f2a4953449d926bf9f630a629d234bd58c4b95e82a4a39a92a3caca741acc1d53b4cd4f2c56da4aba53a62ad) (br 139 (k 7 17 0x524a7a825ba66adcdc19566ab8abb754f5453b34489274a32ceaaae8bd1948d5755b312aacbae7375f4af594a731d4f41e8eb0a82a49074dd535849b2b4bd5054999cb429ca36196281a6643a9e638a741d5b2dc9b4cd6523522598aacdd8526d63524a3225073508753d664d57a42986a59613757b4154128cb354d5e998b330caf505335865a4ee932b) (br 149 (k 7 18 0x32cc32749132cbb1d4c347a7ea2cdca954c318ea82a5e975244be763a91ac71bd579965758621d8e46825cc6b390f5d5266a1bacb63d95526a63ad4414d26caa7e8295d2cc57a8d4353e765455da49874729281ccc17b69f135d5154f54d4930e8f2d) (br 163 (k 6 9 0x53abcbb18e8928d3730c1a6e66194a4ea2506b39b966524a2ad8d2468af31d49419775d9d8ead11674f) (k 7 16 0x24a92953729c555a9ae91a3e9373534456d8e518ce2bd434d4c728eaa99a6f3b1972f0cb4dd5b2945ba8d3b53e06438af29d8e595332354f688c71fc8f29caf1dd0521d6554a44b2ab6a88fa46906519a29d95275ae93a61ac6a2a0610e9b9fae668a660b487415454ce6e28e9e3a93753d3331e76599534cd4f25d2f515375265abb))))))) (br 146 (br 139 (br 87 (k 7 18 0x64accc71f47b20c43d923c91a548de9ad447b186a9d1e6eabade2630f4dd3b4d4a34b49d59b52419dc0ce8123c8729d4754c915ec7b3253ad127eab91e9aa5a3b94659a6c4b50f5cca31bc9bbdaa69da932b) (k 7 15 0xee970c9244ee2c91aa320c3baa42361e95a5a2350f30cfe2c8d11b4894c50e4d99298906878c93b8d77328e9ad3c6f11f2b26d4625ac94d48321d2b4bacc26f034c61e64ab60f5224b9ba9a94f28c974b5233ed36b71220778da4e914b5864e9526896687a9c4d96653a56488fac7)) (br 141 (k 6 11 0x25687a0aaf2254f2568294e43936a96565664a7a4d8d2969270f53d2b25c9b3260ab30ced11d4555335995268a4ea3a9f3b) (br 135 (br 104 (k 5 12 0x9740c95aa62c90e95a0d532cd3a5c5834ad539e883a3abc2568757aec4dd3aa723475) (k 7 20 0x2823ab2c08d3d51cbba6ab682a82044a194355d6f24c9728c69514ee3989344dcd412e6aba833d53ea698accb68de9ea9e1849114ca956c4ecf49ea8aa1d3c93a684f5455ad5e54b2c6596f439782f2dc932949791aa7032fe23c535a4775dd674fd6350e06b319ca353e9a97a46204912ed96a0854b2cb356c9521cb8aba6591a6569b511974154d5f2b)) (k 7 17 0x5456958d2ebb31c5453a6195251b2c2ee9ab6aff374ecb496731ea252a76b7cac31cfd5349d363b91a2dd9661a7a4891f375bd695253b51a860ab37244952353b57a9e4b4bb1e53720c1b52d168d298a253f2bc4d902a7a4e5ba748d5994e0f42d8ee65a46a7136b758c9dabcb36386f1b4c72549b30ca70f5312da98a0c7553c4fcda91548ada7ea990ebb30cb32bd47091a6aa73328caac9d414b65705)))) (br 150 (br 139 (br 153 (k 6 19 0xc726cdd29d555fcdd5b94e9aa82b69865ea8e5995aa5c1c5996e5894e4895ab0cdd5311248962aaaf32b52523) (k 7 17 0x13741cbd4d5993ed035b448ab48157579505631315253752c8f30caf26ca71d6aaa0a0e23c9b03fa266ea6a82a4acd0712ea4b0caf6488930cc72bd372c657510775254d5054648a6241a5656a0e9553d992054d16541575490774b8de834ac9d2b4a75986720d314ac9129d03639372b5414ad072cc835255f47)) (k 7 16 0x37992958ef4f30ccb50c32d7647a7ea1a9d413ed41598ea5b95a64a7e4894e6197ac8af70757547266a3a927d94e4188326c5567a9dd65071063a9864da47494cd31262ad5e8aca0d3b5066a0534152eb332caf959231b)) (br 154 (k 6 14 0xadaaa4ba4e519361a4a9ada93512149195c5d2f13f25566659222ba8b9a2a0abc3ba86b39594f1b2dd4548cbb) (br 152 (br 141 (k 6 17 0x11756c9328d514bd2b4ce56879063aaae45ea297ab2a09124895a43a76274915b5412b489326ca1bab399d54566aa54a1e48a822b50f48d414ec7568992505594be573d) (k 7 19 0xbd27aaba6e4795ba0952b5aa2a3aca276afa832b4dc77276b368946a796e53c3d49059d4eaa41ad6ba91a64aba4dc9fa9e9b90caf58483344ad2a489ada8e42accb7aba54a8cb7cae1e524aba9244d6ca3939534ac28eaaada9a6892e06d925551254d845794e4195244a6c95af644a9ec7a8853add472ccc325ca917b2b2b4892166717020e6d0f4acdd346a29ea6663a8b23)) (k 7 23 0x2772732c4ba7657cad2f5247d2a2c7276a4a36a5ade95ab644aae99a4f175455e43ad251962ad97a9fa8259a4ec0ada5b94e8398699a9ea484ed2461d9d9954c5ea9c53cfcb1b1d434ae46186bd4fc0b9925195ea3a1eb3282a4cae373d)))))))) (br 93 (br 163 (br 84 (br 131 (k 5 13 0x14d24d3d4d55e5393e44a7e4ec4533545054ed0955d6d) (br 83 (k 6 15 0x2b2a73f53ce651aa28293ecb4d5092b432e3a1f946a8a9e84a6abd5253315f545619fa66a79465ea42a495b11) (k 7 15 0x23c851d5240f6892b4d1438894f8955797a5192588a0aa6a9251a7a81a1cbd2bd072b13a8189a84a7b2553d3140d212747e4ed1d52503aba1e10f1126546b3048c0c932549d90895b1c7f27ca38e8c72bc9d20c9f28d214f53b4d64a0aa449be222256acb23a256aea7a4ea24a32b6224c97a65859c94d14c52f53d3728e1efb))) (br 154 (k 7 29 0x5253b5944f50e9d97a96abe2244bccb43abe2d57a9e9c4a3958713ed2f5c4914cd635256d4f4a34969e0a53fa54914f47d2f43ea5e9f2c4af504b530c558394f114dd3125e8757c99635855f5455a575504b12cccb9592bb0a72aba66b694e9fac662539504999294b988baabeb0a4b734b66e4de7a51c745ccc2b2ac26693f5cd3753cc34ccb383a629d95d4c51d334d14fd419ea4b21) (k 7 15 0x14e9fcf5034b4c34cd4f425490a7acd3329e42ae9629da1261a0b3723afb2c27dab69d962a5a130715e7da56a4a0b734fca55552f2f5492934f5850341d3b109aa97a668fac28cd92ad2bacae221f7254bc9328cdb4dc53d4d034ee1f51))) (br 153 (br 131 (k 6 14 0x27ec6ac6ada97512f44f6e25ea9643cd44daa24ee6a9fcb42566aada9282cac5691e5292a53d853f24d4b535415553d5a66a419529bc8531) (br 149 (k 6 18 0x11d4b58724b1153d4b56c5b5dd3740d314493a5891d576bea497aa9092e1c42536a48f658952aca82c723e22a6a6f5125a5e8671ec8f21cc788a925555360c8f53d5192a9b35) (br 155 (k 6 13 0x16ebd34457cb3094fccd5451eabaa7030bbaa4b754e0653c952d2a69f9b71d1035ba7e3190654a4b21) (br 125 (k 7 18 0x1490c74fc7f6bd2d4bcc65396944a7b255058f4bd49274d3cfcad4380c58ec7d44ea095968e6b0a6d5b2b4b52cca929d7b1157cd118ea7a4a9a8b7294912a4a731c8324e924788f9fc8c47ae64b9662cc21ee2b0a8a4acd492d74755b49d888ab9cd7a4c65b1d) (br 167 (k 7 14 0x25f2124aa4afe1f97b112ff0915a5498cb52f4998192f5b622bfb1c08e4aaaa729693298d5c0975e8e23aabe5388a465aadc54a461fc9b12d8f36cc34ba424456e98a3cc9a4a9089631a62aba7663acca897aa5abe09b2dd3f96a6a54cf5252d622a7) (k 7 18 0xbd4ed3f07e4d98e4baee538539aaaf2524aa4c853127a98c7459a3a33a965453555d7fa8a6aa6a5e5ea42af9a298b0e8ea129b4b8a9a9a4889a9dc152152d3f2f405c752f638a9c0d2f4c51d2f42fa423997b1123c88ad56e57d21574b3335952f4b588a0a92cf5514253122290a6b4953d6d23)))))) (br 168 (br 140 (br 150 (k 5 13 0x13741d2f4ed6d5ad4f36eceb1a229bac2ab8fb97ad68390354e76afa54b1a9cc3) (br 158 (k 6 15 0x40c9fa6e9d9b68196657acc9f4fc5526cb14ed4b59c294bd3a4dd2f4ecf3711967d94e57986a78c3818c3889459289d989539db2aa914d4dd67ac8f22da7931ca7b8a76348693eb2ad1) (br 166 (br 84 (k 6 18 0x639265bb2c87021cdd672594636a3c0995a5e9f8e66d98e288da51a0c15d3ab313a9b41cb1946a72f69598f31036a3d6b2dca541c9a53d8438e54c3) (k 7 15 0x694ed6128ca732cb314e32d374fe7e9bad63e9370336ca736a765790341cc74dc9736c9ba9c832cee249465134af2567d8be9b9067d2eb6d09330c83bfcc44c46d4952f18e55a29906b0d7094ac95ace9fd649bdb4bfcc497688d21ad6f27d3b59c9b81818dc52b41d636349b59a741a566b29865b92e2695e8394ea5)) (k 6 14 0x12b2950929d7f5ad6740d6d4e44ca5e4bad66194ecd2472b4fcaf2133b55d07bea6e5cca730c971bd3faca23452a565066c45535b67ec695336d8140e6ecaa8a9c8cd91acb25)))) (br 135 (k 7 21 0x4f4fb36cd154c5066ea2c0d834fd6b29cfb14f531f512535532a4a742421a22aeaa67d90e53cfd45b987f10e9baa6a2ae6a6aa4a79e9372cd7354ca76889ed069f2552d3b29a97946a7a973109f8decb929269dac298b1ebdaa7232629297a38857aa72552d61555399b888c246d5352f2b) (br 145 (k 7 15 0x4ac6f30d412dc1d52e41ace5498e5bae69b92b23c9d1949b344a94c89fcacc8cdd355b4a5a6c954e5894abb92ea488a68ac2552553113697136b759c95cdca70cf395e93fb6a4a4fd315253a26e53937255b5615053b4fd394c69b092622a4bd524b1b396a4e9129e84cd9d7b2dc8953a7e194952249d2d5254f53f29d7b54e6f05) (br 146 (br 130 (k 6 16 0x31eaa63af6e193e37b5e4496ecb535875fc2ceba98adaa0a9aa98deab98f3f4b497097a82ada9a7f1bca94f606535b629ea737) (k 7 17 0x40c348fa950b64b92ac495e99604a959549306caa929886915244a1c7553d372665e9d5b413f3f5bcfb59ee2bfab613ad11947d9bb2ab1d344f4cd9a90681897a794f639b62e6adb0aa7d753d55ccd2af9b29cc39f89536cb31e4479ab2a5493a9fa1d4f1d49b19ac74b65711)) (k 7 18 0x9eb1c5719cb74ed4b56d5725d49294a964d8b58d6b4ee0639d3cc309fa992e4191e619129f92aa7bec9ab52bf9262a586bdac70736c5cd96548cda495d2f52e2f4cd6395d3eca92c4b530d418390726a4da962258e83ad4aea6a9dd045aaa549112c306afb9e8135057121c2755f2c54984d74c353cc74f4bdaacac81aae63aa66d94f5065661a772d5b4a7))))) (br 158 (br 154 (k 7 23 0x4dd0727c8719524cd244bd2229bad2c1aaf1d48d7355d636657159553ba986589f6a7a5ea696a4764a83aba10eb1a9e8396661dc4b12f622b094d2f565586473f29216254ab72b53c9b2cd574fd6d88a6eac89296a4330e325ec0c689234ed114fd31474c33457a9289b30ca7474d154a8321) (br 140 (br 150 (k 4 10 0x88a6283a74c74bcb13ed3f5f559) (br 202 (k 6 18 0x345539ba467da0e97a72878e2928f2930c329d5a4d93e83962af444af51587225396042d5366e20566acaa6b793692c0ca2962cb16a4ba224fb3521) (br 33 (k 7 17 0x1371395166eab936d148cb731c4f91e26cb55b8faa68fc8327c7d1454e2c66e43a626195a4e4b754cc327cb157cfc5994e97b6c4f936a9a7258abe5690e534bf8ceb891f3b2255f54e6e9181d14d6e639870341c1a47d3366e618ad5393663a0f21) (k 6 22 0x5398ebe8e23e99a4e96b5f4445acec64d679ba7e6693a5b87f5f5ae064f8934d90e599f631d032cc875fd5f88a0e53854a9c632cc9f26d072c55e26e59a3d079debd4d)))) (br 182 (k 6 19 0x40c3d524dabaaba76154b5828fb2556561524bd4e426ca7495413ee472d4c42cf372dd5fa5a7263936918b11965eae243a747f4e57530d379fc7459a1e969867d94e5ea3a3ea924dc4507) (br 175 (k 7 17 0x2a4bd4fd6a969023f8c74fc8953c154f1c4fb3446748d454b46f4d95a1e55261a826696e5060e53c8415ea721d3b90a0a95aae7dc3ca78b329c9b41d3f9096a282adaa55d5253b336567dc444de46548b3b3b3726d871a34b5c50f26e3f90e31966b196f3f14b6899ab1cad96618bacdd7158d2b2250f0b3ba962bba9b3fb987f504fb4ae220f6af1d) (k 6 18 0x10365a7c6b055474f22daa4c728c9720a8f2249321d52639464ba624fad4c32b41656a43a6d072f4a99366391e83bec2b6b1c45074152330d1d9f89d2d4bd2248130d3ea7))))) (br 140 (br 157 (k 6 17 0x6549f047598cf5732c7f2d4cb5ad2ba2ae284a4a4e957a6a42669612c509225874d4fea9cdc5486d4492a3493e588fab295ac70b53454d9ac1c92a0656a0eb7) (br 136 (k 5 17 0x438eaeab0962af96e8396a6693aaccfcad25d9517d9f95ab2b2aa792e6dcbd2b) (br 129 (k 6 25 0x55c84ab29aae29293a12b12d15850f2d46d33535264a92dccb295872757155e9b375fd5526c3366a30c992a4b558c9f29587a693b2b54c4dcb79a9365693aaaaa73f) (k 7 20 0x29687a6aab9b72f0c66da0e9096ea9cdc909664f87547936afaa72b2965c6d255cc258c74cd1d49d5656b0675f2dc33712baad69cac3539fa9a49866b1d5758e5e5c5350b353d4ccd4866e1d4a9ae666962c72743327c6395b2c6594a56a72908ad2555511d3f4e4a754ccb20c9a09a991579c88e5b932ad20cc211e9792e52a1e53ab535b288358884cdc9f41d2b58d5555c3788e4a8f23ecfd4b20d3aaf)))) (br 154 (k 7 21 0xbd26d41524b332c8f57d4b5b4cd0e2c7986aea82a7c1cb755d454fca7055ee65be34b117b61225539ba629c85eae29557cb16167e4da22213691848f69d5f4bc97d2ca0c46571d4ecc3a56a7a829b83e9230940d32a49099da7325534a7aa68eaaab09374fd41265552a491294cd8393692a9a98a7721) (br 91 (k 6 14 0x17a979864794e4dc754f0af9fc953b52429e53936a299b3f92a3ab6abf1113b43e4a98a3a9b9872114d26c952f64244a7707088a6c4aaa73724ccd5349792a7703) (k 7 18 0x484c34fcb19ba971d43d494450725e204832b49524d2f40c93224b365986979fc5f23a57a9698a64964188e828de8f9b8afc84894254b0a9cfd4b65aae35c752f639f64962223aafa0a5eac33f52c2a9065e8eb3730d4e4be0ea925c63c9596d3a0a5eacea4a42afa2247a06598a9c75394853f25c6723d1195aae24e0e24e5e9b)))))))) (br 153 (br 83 (br 89 (k 7 20 0x2f4732666a829429fa92b88fe45c6ca9584d14c49a9a2a4a0a4b67b25063d1d632d571506a254a225266b1713d2a66a9bc84b0ae684a36619b668850a5b432a5270b6b754cfb399262a53557d27444b744c744d5493463690ac293a2e8ece54f) (br 91 (k 7 17 0x8b4e4270dd6b4b646b8aba88a6eb0a5ab5a724395aaa8e7538eaf4914944464a91a9a5ea4e2f539225738ea0f3526eaaa4e9a936a6abe8e8e6a5ae62f6469cc842e77166e22afa6e8294296a625c53756aaa919372254d414a148cbd2b63b3f09111d515bd97a4a6a8eabea591227291d84b523aa8a829ca245e93a4896aad30e6e1125aa44a130c6b52473204a92f452e225eab60f17) (br 97 (k 7 18 0x25ccd9697a63a9e8da7e5099a9ed7d1d4452552431c713454d2360ea4a468ea7292cd44ca5a5ea9e83a46889065090749547445236393766d448e9a223a50a5d112b5b6222bfa7250c758f430db33a2e66c9c2354d4197a91a9e9e8b1a34731b48948885444994c4bd48e3a014934fd5aa9) (k 7 17 0x4b5551fd5151d3910d355262e8da9e14e229384b8eaf41d57a50b0e4b8ce49a4a56a2293a6e8bad4476fec9a4264e2e93927a4a7e32e48c954b4c4b1c8cd1554afc8539a78a397aa4ac3115349b2b539554c097a969429cc75277d9735451736ed62aa556a25494d489559aa971726b212a3278389f8519297b1149d3909ad7e224c93f96a965ea731d41e86c7)))) (br 78 (br 109 (k 6 13 0x324a14b479294913752553e625e9a264a0a4aa428e8e292a5c4a952a4a1c8f24e5495a468e24d91e9d8feb3) (br 91 (k 7 20 0x4fc8b4953d2a55724c43a4e9ea42a5aae4992191c0c34d3d6588b4e2ea3a82aae509264496a54d9724d3d2d45cd232532606474592d48d4457a1165ec45055a583a1a1291925a7a6c54d2a4584899295224dd26c4152d88a6ead2862e938a1549435ec1c4757afb1094455f56d058ba7a49911938cd90a627d81fe6e4aa5aa14454312ebd0c6933ee3a9291ab3) (k 7 20 0x4fd494b55540c955c5212a5051034464e4192a54a4b2b26c58ab51d66a22a8ab28392aa49255268658a626ea129695208e5ec9d2d254a98e8d13347124d212a4b141abe2655a4da5c554fb6899a88a7a908cd20d371752d22525344fb24e3a24ccd224b156a9e7f))) (br 88 (br 99 (k 6 18 0x25aa0c1ca957d2b4d53912a4894249add432f4a94d60ea3a9e2863f90aa9a7e9acb5661fdf62a657112ae2aa835fcb752e864f5355c55b2f4a17d9264d6571d20e959f6a4c9d23) (br 91 (k 7 18 0x12d5265a8894a348f640a728ec5d2748c754d467026c444165b1d59a463a89756d5f48d374e5354762e8b2b649e863f91e11eb494252aa7179ba7a91c0c20e88cb4ad475398ba7a22c9b8192691116b50874163a8ba763aa9e83a06a9) (k 6 16 0x12d64c45094e5274d51d03e874fcdb24d369daa29a87a2c9061174b90640a6e93a76ad474593f90b5b5256926d274f455134612b48ba229ea6e41a2c852951d64952b3))) (br 99 (k 6 20 0xaaa7238a4e909098e91d20d875450959d6d110ea89254872f49b244dd20d0952552aa8ce9c8a6234d15556a59cac026a29a96e20c952647d1352b90a6217b2b2464e84a92b6c1d23) (br 91 (k 6 17 0x1615497aa6c74b5554a1245490ad25642a4aa284aa65a9129ac1d390ad485525aa3c9b16a4b917032422ca8232aba4bab696916894e54d414bd8e99a838a9c750540d491532112f274255ab3) (k 7 18 0x2d416a3ca0d0722e6a93abe2c95a46d27368ba42a0631ad52147495549364157f41d212a51d55c5e932389420da81ad52154a0d5f0da93a5aad4b879545092650541c185575549b92a6242a0e93ad52d4791b20c12a4e419364a90a3c8e22caf48f3351d3facc91098a126ea2282a5a4091c2925eaa53948656831fcdb40c02511484cd174bd41a3a9c91a938feb357d2e4dd2741c7928467344db478d6c3)))))) (br 88 (br 163 (br 147 (k 6 16 0x135599963ea83114e44fe3ab8a0a9da1e81cf4992d4a0aaa3da069f926529466596b2b2826394196aaa9e96a8d9b695a934313b1d2a53b5452b59a8649a365199664a7e8796afb) (br 84 (k 5 12 0x2456d4f53729d1705ea0e1248cd4dd51448a8b2b54c9927caf659b68498e4d67e8b8cb95c74a5) (k 7 20 0x2d56d585494f50715d45d5e369125a92f971333f244a527aada867d92e10684d0c9f26a97bed3f2bd079694e292b360caf4bd3d0125ea8335132db4fe3650cfb46d09514db87a6e5265a8da8c9d5a5114fd0920eaf56d411ecdb3eca4b1c9ba7eaa98f358b8aad0c9d45c933ecc75cc9f36d3d111aacd53f8e94a7f))) (br 158 (br 140 (k 7 19 0x23a9b94eb708b96ae2ab942578aaa7a228d90633a2d573ec4fa9c874b5973f2d47d0a3274af19c8727d9649936359065995a3ec0c5393693a76db23a939269d93e4b90627efb43b1c2d4c7b185aaea411f53e8eabf35) (br 142 (k 7 18 0x4dcaf97a50cfc6067ea19466d92f274e51146c2f67ecaac26d93ea594531d372459657a224396644cfd5227ebd24d5527cdb4d89baccad5cc9746d8728c9336e4e2a56ea713e63a72fb55d2b2369591e6dd0411727245964796e63969a594bab95e8894b5551ba0a7f35) (br 154 (k 4 10 0x26e57615254153ca72dcb32f56d) (k 7 15 0x9fb066ea930753ca75745449d58d7a649b6aaa76a1a4e48a571b0c1d4606a1aaa9faa640ca90b681942b714e5492264b1d4391a0e5989b5ad072cd43166a94fc918da5612365ad495d04c729e4f0518ea091e81adcdb2f6764da0e5395556563514813ec9f9f85eab69fa92649b6a7a1f511b66396f433ee5e26cad58cfb2ccdb196a929d3f8d96725cdb27d072cc65aa4fb31e5711)))) (br 140 (k 6 12 0xdb31d2353d376b53f1bb2b1d46dced454fd1b32c9db6a5697acb55153445a14aa8ad68d22aab25159523d1795ac72d) (br 150 (k 7 19 0x12741cb728c934bd4540d434dd072dd27b68d23a907caa924468a9ad555948c45d3ea1d8c26e20c5d5948d41b68d282ce45513b46d1693a4612a6da491e09e6e0af1759c9d27caf83a82c9127ac97aaaa8a91a2f2b) (br 130 (k 6 12 0xa4b746c5ec9d6d48c4fd4f9caae9796ea2ada03cc991d249caf56d1f475325538ba8a91a4f3709fa7cc993ac68ba3707) (k 7 16 0x14f14d2b575172cd0726cb75551b2565296e9d94eb189fa86a0c9cfb53caed0d6341f02caa9252cbc424a52ccdd4d98e5ecaeaa155b5b2aa4a832753d63a2aca54c44a798ec2a573909c9fc55cb91e4da7e5296e83aaa24ecb36cb32a4a531c46e764d8ba9f29c8345cbd5162335)))))) (br 83 (br 158 (br 94 (br 136 (k 6 17 0x11d19e7e2c95aa79f6a5ad75f16b514c39fd0d0727d1b5b4a3abe9f96ea1cb5510d399abee1d433ed5d5456153e7eaacd4b5) (br 150 (k 5 15 0x58d392967f26d472d7272b55f2dd45555434dc8dc1d3f28f21) (br 142 (k 7 16 0x2e76d2e7355155f30d1642986a3ae68d98eb09f69ad0ca358ca5a1e639362a76d57cb330e7e26e361527330ca322c9331e4e10d474c54b5868614cc365cd128ca99ab2c59d4b515375e642a1a364850f46c8552d6da98976882193681414ad1cd1b333435cc8330e7e19b3f52cd19ac8c5ccc7549425ad3f21cc7274b393aa6274cd5b865aa66a68a7c28516b196e6690b39) (k 7 16 0x8150d9d545535543fb2b055c54758d49a3a624b9466da869c95a83a9a87a93274dc4e50f4fd375ac8349cc70a2ad82ac7230e33502bd3ca948d4724d4baf923938b72cc9f49e0e4d9068d8a3d55635cd5f52d274dd4f2a5233466b21)))) (br 130 (k 7 19 0x4951d57c81515314b48eaa43111ab351d6122d3950aba1155e5690251e2296cfccb2e29c966a3d244e54992a8aa587f8ea2296a6293abedb1392a64638a4a27d394b4712b4a91ed7f93aa2aeaaa83a22c7) (br 67 (k 7 22 0x26a3a49aa49f0d1599270f554ad27d398c93624e4eae8514953951c9b49e36838032447d27d279a9411233526cad41d5f88ad5215252d07f545274e56527d2d508b24e49f46aba44a6aa4b3412d5350d3f3ed1b59a926893a4996a3a93ecb13f204a928c932850f90a4ea1846aa4cd32d494b566b7) (br 58 (br 99 (k 5 14 0x4452d5a68683a4aa4a72a8cfd31484932928eb26b9c9c2a59723) (k 7 25 0x7322c9b16549445315b8a6418b199639af2ac8f6551fe3a47636a391a92a0eb2aa531164ad5258666a5b3f147548fe4f8d26692256a922a51d1a493334adafa5a05524696a12b51128c6924d2d33488a32498e693a2c11a4e499464fa6d6f2113f8ea62908fe06a44a7249b1b1d23531484854891d4baca27f1924d6aa495ad10834e51b4fe322b64248a629384fa3651a847f4e63a2b65aa4a22db)) (br 166 (k 7 21 0x48c0b4a13353e5ab2d432bd372b42d672b4a969b8d2aaa87650691168122c9b24c7b548facb2a88f669b64f9a2c0816adc9f36d3a5681029d1f48b65cfc935787d9cc7459873334a35551d1353128aa63e95e5a95a49c3c8ca4ea8a6e9ac1d49) (k 7 16 0x555982f90b1d13551525864f949568ad5baa4d11a4cd07d2449f92a0e93966b527e93a865a8b53352d1447d25a5b8d1498faad4d632a3863d0d4f2d4a951ca324e22599a29a97cd1908f644a865555430c911ad52669447d274219862a56e66821b2c972256649dccad28659c463a2d4b33361f5f)))))) (br 147 (k 7 17 0x35ad15148924d4d30d354b44e8cb1dd3e9a9468798f7359afe59d553f5157f19cdb30d3924eb6a6c951b2e6ad9a2b0a9b492b48ea2ec197a616929898e2ab1752d1d57d695155b4c512b095a87bec4451d565694c5754e58146ea6a69b65ae5a5c49d53692a09f743) (br 161 (k 6 14 0x1360a68ce5811223ea9a4d4d136d5e8292a16a3ac3d4d4159621d05a499b2510faeae6b7a369aa624d6726dc76aa52b0a43a82afa4aa8a923a95a83c4426b0753d666d8694757a56cb4c7) (br 154 (k 7 16 0x92ac2a8a9b73485554b5495944df263dad4c36ad3957b0644890d8cfb888cd5558353e5a30e92599975554f51c5d5307b32e4a98a5b3f09fb0d6153d31525511cccd2ce2e17a4c99ac32cca990a5b07196aa9325ea5a107972469224acb307115552d449216887f4b58354d492a60f1b) (br 84 (k 7 18 0x2a28292a61cc4a11969fa96b1a0ea2af2c6a82aea6e4ec8469c7b2249092aae8864eb2e6e2be622247b9f9471d444449a2bfa1e849094450f31d3f3d95e4e899879424aacc9327cc354c9152489444754159645d47251532cd1d1974153d494264b1b) (br 168 (k 7 19 0xb5d349f25555b098e31e9244cc5095c54b2854158c535a26d93e9fae23fa2e7d92a45d8e66a9e41596376932527e8b8ea63c4432cd124d491c64a8297a83a231b18d52c41966c72be2e1b6929139753e3603e0f2d) (k 7 16 0x13165986c69269ba2e50c95595754b4e4424af92c6d0704d8bb0e54e369fa0f2d0c792a0ea5a3711272b190790859a549124ccb61e5a7da36888b5c5d3f4254b3071b43d113ecc70b9cdcc3294fb8e8a387a3688a92b341cff5f))))))) (br 91 (br 90 (k 5 12 0x1079ba46ada4ac6936938711d49b5552350cb24fc0d310ea88a464faf4c9) (br 125 (k 4 6 0x4b51d1aa3a4daf52349d49) (br 146 (k 7 18 0x52646349424b92f21d671acc948e6e49a3d1d08d68e069ba42772246b21a76a9942bb9528eb2c45a462f99235d0c9082d1a4812849f98d5d8793f8e8459da0aa4accdd22282a9ea193f8e92e64a469b) (k 7 17 0x9691c0c475664f8ee83c84dd4c47e2d8d654a3a33aaa6493e0a45b40d1e8385b135274756532c735dd494b566569124b8a192e8ca9e2cd554948cad3251d224b34d8878fc6321d0749d235249f1d5ba8b)))) (br 87 (br 94 (k 5 15 0x26c775c52f25c551a49321c8da3a338e295a064faa2d141d375252d484a9) (br 90 (k 6 13 0x7100d3b959a29bada92ae30f15b598fa5099668ae31b26d070eedb46cc92b5072cc9fae90e4188b110ee2c856a4d3f43c7121da21c53f19) (k 7 18 0x12523a0d1d18e3615aa6aea7ea6a928193692a05654852b13b8da3a9fa92bfa56a3a7c4952126d551149150d4746606495664653e54867485514653126292a568ea051b14b464ee33a8e90a7c42a1c9b68b2d0711e9589da574326d1b68a6e4688d90a0e41d3ec9))) (br 89 (br 79 (k 7 18 0x1254c5414b5074fd035348121e7da82aba069da5a828d140d6a4ed5740d212052d5cc8f4164aa49256ea0f27222aca4ea0a9a8296a68a62839ba9dd4596b9aca928fe35a42b890a49a064ba3696a224096343d5154d2140ccd9da0f19) (k 7 23 0x495375556b55d27345314b50746cb5c8424e4eabc748e8bb1923aa95247126cdd0965a97a908e6449ba40a0c82ab55f236929169ba428c9473453157d214653b24aa0a86b98de7d9bb270bdbaa8ea6a7eaccdc68a5e1e17a6590a909164ba6e8120c933ee3a24cdd56a0e7f0934b54993ab288aa215bc198d412a4790c67f57d05444691965aa4e1e12c6f1cc8398d051e50655e3a4b95a8f)) (k 7 28 0xc28c8e30f50d5340d2d4148b1168ca5aa1abe7b46d115bc691ac9323268a5a3590a9ba0a469228751d1d5247f2052127c45936348f2878e20818ea1ed11e4fea7838a350540d515c5111e54b4f89b5aaf4215f6a09a295a4a47aae9b8f2398aaa90fe1a2a7af4dd49415622569222ca96b6a6293ad5360dd3e9b91e54b6d07))))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 117 238 (0x80300400000000000000000000000000, 0x2438080000000000000000000000000) :=
  (br 133 p4_0 (br 143 p4_1 p4_2))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have hp : p = 116 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  ·
    exact one_case (by decide) part1 (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 103) (hq (104, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 94) (hq (95, 1) (by decide)))) (blueAt (p := 134) (hq (135, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part2 (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 130) (hq (131, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part3 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 103) (hq (104, 0) (by decide)))) (redAt (p := 99) (hq (100, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 94) (hq (95, 1) (by decide)))) (blueAt (p := 134) (hq (135, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part4 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 106) (hq (107, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3.result
