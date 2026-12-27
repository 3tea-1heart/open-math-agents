import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @ordinarybob. Symmetry-folding Central238 SIMD verifier adapted from
-- @bigdegenenergy / @GusEllerm / @wholien / Michael Siebert.

/-! Refutation of OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 (slice p = 117) for Van der Waerden W(3, 16)
on N = 238 via reflection-folding multi-lane unit propagation and lane splitting. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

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
private theorem p1_0 : ClosedState 117 238 (0x80302000000000000000000000000000, 0x243d4c0000000000000000000000000) :=
  (br 126 (br 133 (br 144 (k 7 19 0x1765faa457b256d2b4a14a48725e938eea394e08b52d945fdd5555cd7a4383aa9555a68ada4ebfb254b2ee52a0d249928e4f976a7a7a4dab6479765193e4996657a753d30c892b54faab0ac494753d4b4fe6b31) (br 142 (k 7 17 0x2e6accd57f54c645533257dbba8f392ff294fcaed9c999a243a9757504aa8bf2eeaa56ac25991a4a90a9ae550eb98aa94aa12bc77a69626494315ab9939a18f25995e4ea9d3f1263a9824eb45572ba6093a9fccd7a2837328c8b4cd434fcbf94cdc9b8c328cad52ca926c50d1b4fc8e99a9cbf4e57a2249d5352926d5f31) (br 147 (k 7 20 0x14d5d54752cc0cf494a6660d24b3295412e25e83a95aa2af49f4d662589422c53528e7a64d9c9355cb08755eb4ecbd569a9c92ace95aaca6a59a521a256942bf2ce7a609920ad619925292ea98c2bf29d3f274c11fcb3a4aaf5b1551ecad50606b5966a9aae55e6a51a5226659ad6b3aa6bf2d4a36498337) (br 148 (k 7 19 0x28699ab6aeada9eb249f254ee5a96248ae641b2e81a6a40cc39ea7e4fa92a74c4bb304aea8661abe2ce924a9494e49321d6357d7aa59825dd5ca792e97aae49ab66495e9f90f870be17eb12d4a34f45f81a92598952d5425395e5e8772ccbd214a32bcb52b65aa9eb2d7445cf5929f82c966b5204c914abd2554f4fe7337) (k 6 12 0x1494bd5760ca721d7e4c9625e94aa3926ab92a2a48755c952bcb32f541a498335053abe4cd557aaca8331))))) (br 93 (br 140 (k 6 22 0x4f53b2d503132549a28f2cca354d2a56a7aa2a4a8ea9ab28af5296b371fcc38a54a55954d4d4766e54e5e96a5c4a4a5a8a3a54a5a56a7a870b5534bf2a4ad4752d95aca81b1c52a5290a5aa7) (br 142 (k 7 15 0x17a4397e579264baa6a6a4cc92bd214d4b1294bd54eb6968a5dccbf484a52f4a794cdc306ba92ae29a8b356c674bea73316164c4793e4ba8567b9aa69798e4388f51d29578d121d294ccb35e9464de5b2b) (k 7 20 0x24a52a9d614f53521c94abea0a6a92aa650cdd2f4ec54a6a8f08f2d497265531ed2d21d7e4996623caba829e946bbaa70325254a726092a53abca9a852d9b8c99ea62baaaa9aaf6cbae6a9cdd2d4e53351cc79d8875dd474dd3b59d694e5414b657052c54b))) (br 88 (br 140 (k 7 16 0xa548a7293952a747450a5b2b10a4b8b25491aa8acd552b4b526e50aba47cdd272acb193f29295518193757a3a959594765abf4ec952aa9c95981aa693885978bf8ea2e9d84fd434ee52a9aab73234ad2fd1d4b656c709b4ad3b2ce524fa06aa95ac1) (br 139 (k 6 18 0x182b32453928d4730c8ea6a9ca5aa0a5cc94ec50a5a4aa3c2f3732153b4b539285414992ec72bc57933569525aa6aa7ad651aa259906948a6a74acaf5e89aa5256a6681a3d8337) (br 129 (k 0 0 0x0) (br 142 (k 7 18 0x4bcbf5392e5796661aaeb9946a3ca561505554d55d0a755d4749d7a6091264927614c11ec7d2954558d5d4d57f3309d4ba82a39124f95e18f455756394a5b2b022d5d5fa7e53ccca32bd7a478bf28e52a099337) (k 6 14 0x9120d3f4b55d585551474b54e59a773522441a54c1324ad17a50a4e96cac2d5574fd2b4d5739495a96a5f71565734a52b4fd534d5573a9672852d2bd572a55d55a76214834fd5d2d52b2bd933d))))) (br 83 (br 94 (k 7 18 0x1359b943474a453e8ebba4e99815a8d9757d6362d7f56d6b596febbab2a6ab6b9a5ab5966508a7332cb299bc5d43149565959aa9e9094994a631b0bda8d7f56d43555795ae6e98a7e8d9710ee9c97f3756d315754546d3f948a1a2ca10a2a87374d516a3a97394c6671d) (k 7 20 0x75474af4752d56e0a9095e81ab44855a99285191a4284af5053140d7eb091a4167a1231b57d21504812651756a32c325499986489168ca9446932b35452915e4f887294af4c49f2863610a57aa250ca632b5034ad4995ad338ba86135a3a7a852b4952d48d286362cca122caf1a4958e9658cb443aa7e51d52909024a9424c95a8ea86c7)) (br 73 (k 7 18 0x8f0ada4a3aa8a4a9caccb521c438b515549495315151d294a4a45275984896a50a4a93acc6b19cad6184d541225558b90ec12a51f2b0ad2644f47a725aa4e4b97aab92252cdc50895a3c892555b2d46b26caf2ac9f2cd824dc6b27295a4e8eaccaf2629b5eca43448f2b5873d22e5fd4714ee63ba7297a7682ad48523abd57caf4f52195a4ec7) (br 97 (k 0 0 0x0) (br 78 (br 158 (k 6 17 0x834dd4f1844d224714955b2845d1a5291715a4fa9389f1fc892bc632ad434eca317e838da6ec9141928e2b6ab69b94281ad48d2cc276c928636d1) (br 153 (k 7 20 0x90d248d0535e95a64cad4353cb523a54c9494a92b8a625284b8eea3ae2abaaaa094b495b5318d93621cc1286a64bb1eadae69591ea1aaf3726c712963a265272a48b4c4b540d554b4a192afc8ea425a8a191697c6c9b474a4a424c9a297a3a4d953254c55b5f91a8baaca89429d95a4894ab3) (k 7 21 0x1645448f56e6e959574da4b1b245595354b5b55b4dd214757e458a1a3abf26c9745ca355a9e26d6ac92cc9528450a968189523d275191d559492d4954aca14d9662cd4b40d3ec109534a5e5984da2e8b55e3abd))) (k 7 16 0x1572449b25d27505474e52b085ababa9da0695cdd7f22d2126e95a8a8550c9b4f48120a8b91e4dab67d579414bd6ac92548ca4257a868e93ec72840756a55a8e8e840abcb528c7b4a8ea2cd3eb2942c1)))))))) (br 130 (br 93 (br 63 (k 5 14 0x4f52921d5f1bc9727ca719d0f474a323c7b14644a8a96986a0a96af952254f68e91f2b) (k 7 21 0x5a972835252d2bc4952b4f47b5aa8ea495e60a5abf1515fa7a95cdc3d97aa7252b31728f28c9f0c323e6eb4a62419265197a1b4559e88f439265caa69e9465a8ea619025293257cdc9f1735fcb3438e64193e478f650afcc70464c96a4aa9e4a4ecb3254a731e2231c99a02499824e9427b5dd4556d3710f9ba3ca32f54747656a9)) (br 128 (br 135 (k 5 14 0x14109d4290eb32fd39608fa5c93615f5164c94bd5153114b4da82a3a6f29099506be928ef2b) (br 142 (k 7 26 0x13f304c34cd412956152d5b55c598ad55d1b618ca9e93d5e845ccd474c5454dd7ea931cc909faa64bd6cbf22ca71dd41b695e96a8abda969b18e5fa36ae97b2b085579669994aab95a27555575715fca32a5614f54ecbadead8ff6b51d2b25d1b14f7955d335e93151c9baaf3328d6122d82a0846a569eb06add2d1b4cd2d55d8743) (br 141 (k 7 22 0x31ab4a31c5512a49755cc3d4d395553f28d4e4c986aba769992e948af2735d57d472729ecce864cd43295554a48511aa8ac29ca92236a62b95a8b25cc328e9e30caf958a754af48f1394a5660869da34b9d0c6f4ae4aa786f21d294798628eae54916c12e6a793a56a564cd59154a52b4991f4b91ecaf54cc353e86c90212654123cad214912949754ac2bf) (k 7 22 0x1372a2b6ab68f4fd531ac9f4ccab2346928c891b4932aca64e91e378a1a348528cee4fa56b315e438fea793e508ee37a56cd95645a6c26d3527d2b4ed65609022af3320d52bf25ca71f42cd4328c9f609164194e5492e153334e49729d4ac3060cfd394b50a95b1c96aca4e87755ca52bd5330d4fa197e56cb34cca54da5621676c9)))) (br 148 (br 83 (k 5 17 0x7b2fd274c5435953727261ae6a388eada5ab5d0cbf4f53126d3f5763aa7a22bd) (k 7 18 0x28325444af46c7b1c53d2ae9ba0693adac35945f8b529586599564d92a4c52b4fa764f6ca4fd572fd2b2bd855763ac9085579864f946509563a96ac1147164a38e95e4ca9e88af47b17e57a22c925a4392ac1a193e4784bacc8323cfe1fc871d491324834acbdc747b5053623aa0d0d5b27d310abc755157d7e3d99251cde4e9d24a8d9352cc9f26d1b26f2b4b58223b3726d2b5ea4c57e56c7)) (br 83 (br 163 (k 6 14 0x45d331dd3d474ad49c0da9e4dd334d53f56d4f2851ac0a92a9d9d554cd4f2a4ad8da4e2a57b4c51b50d394cd278eaf489274c725c91a4b0298a5a4b64e4fa3a5691d54acabf) (k 7 26 0x15d5e54f5c551526729a9123eada4f96a5693a54c6cc756c2e6732552d5f05aa6b6750e36adabea5c9d374c413f3f28d372748f24d524da4e14361d9b4c5735c6caceaab3f52d69515374e5275e98f1d03d235175b50a528fa4e892a4e888fa4eafd814fd175a94945d275e9529685ea929bc5d4f2f31b274b52fd275685697e6391ea949c15a3ca728bd95874dd9724d16b9af63b33)) (br 78 (br 153 (k 7 19 0x24eabae4972d4ad474a9284c990e469424baf45091e56a7648aa2b30b28e9425497a88a2e5a92256a8246966ab034aac97284b54acb9444459c4b32b6864ad37494ab549221725994236aa654c95360e25eaca4d95a54a7b4354e3aa9a9a5490ac0afecea7ab4a3b25244ad4acbd4ed115064ebf) (k 7 19 0x115494dc7340d0f2155123ca1a0641a1c88a7cab24a939274fa6eaf936b51032ce4e48a9eafa92ad236b92e6364bae2bca22afaa298a5a958e638a4e22c8326d6aa4a6ea7af48d892cfc914ad4725d1b566868787fafa628e93e15d255c53b93a6ec9)) (k 6 15 0xbd2e475244b52b539234a12a58e5a94a61912568c347a364bcac9595a4ba7a50a3a1fd2292aa293acc23d6737)))))) (br 90 (br 86 (k 0 0 0x0) (br 146 (br 93 (k 7 15 0x638db1129ca52531f2ac894249516475344a6aa2b2a7a1324fafc952cd3f06ea788a6e2a3334dca340e3f3505fa5f114c4ea23e8727d4a4a8111ec952cd324454ea912fa69568889fa9e692947530d2f4ee52264c342469296a2b283dcdd2f4ec932cca130e7b19) (br 83 (k 7 17 0x11b3453350d6528d5153d5347d479ea66a6aaa51a7247d1b50d4f555514cca3949d49d5043a93a4191747cb31a4af3890a448fa3453e508778c94d5ca9426e42d1c874e4a3c7c9f40e6a23f17a083751d41a695e5ca349497e93a6711) (br 78 (k 6 18 0x43a66959269b4dd1f2bc0751a3e92a93ab699c3d51294694fd895551749d3347d36c928443d1f4db041ec7d8fae4b31033ba5eada56949669f1168fa7a4452910f1f4f6864f64e43d36bf) (k 7 19 0x25f0951d1b2cd370bf26e568795663819e6a8ca064dd756d368b2419923aaca28cab6050331d454649b4e50f3256d9e92b4dc9f26e9795e88aca9aa7a9da0687a3659c6488a669b49ca49aa7236a82504af26d1a5293288abc5f46d3151c551347749c992948720c71344951468d6482da7c63a1c99445372bd271f)))) (br 154 (br 93 (k 7 16 0x55d6d28d4b9ba9ec9a66b197f2905457e9714cb92f49528c9f21cb39594f110eb3727d4e5f8cead966c9a5649ace426ca4dcc753d394fd2b9d91197c64276672e695a8237d45394bd062f94e276872f46f14ca755d462e606576671f) (br 83 (k 7 22 0x94cfc934cd4745d2714394a671f25284a66938da3e91b50d194c5338fa9a0eb1949d2927e0623755515271f622bf1711eee61fa62c4d2d1722d29515534cd1b4984d57a72939475cd5127c8d514a54e5338faaad128c2869892b55585478da6e4c51b8ba4e556228f838c7d4f42672bd) (br 88 (k 6 19 0x45d1149d6d47d8e8594a8328c9f2bc971855355d4747d6d1bc7b4e527268be4fa229591942d274a50652d299bafc045434cc931f65252a7e6093e9b) (br 68 (k 6 24 0x474451f216519669d92693a56559114a5272cd2b619a2972bd3b26cabad8a28f9299b98f3d6441d66e889564d9f433a64955b4a38eaad936a50d1444592963e20e168d) (k 7 17 0x12961d2747d315cc41a3ea3a628ce454f03f49d4f47d315cd475f9392349f4c52f4dd6c88936b91475f947370c730e5297946578b94f49fd2b1c995b4bd42c872943bb44af8f84c53e48a670b17c20e56874d88da0c953053917d2b59cb923695a7d662be6e93))))) (br 155 (k 4 9 0xee979263eada2ac2d3b58d2b) (br 83 (k 6 19 0x33b39a39a24d8e254a9eb5a8699aa2aec7c848a2bb58d555357123f1114f57cbb47d39858e2ae9438da7ea3ca44fd4785a6694a8658aef27) (k 7 20 0x49ca908541a66a9a5c8d21c77285474251f30ca302cb314ed095f9564ba0d1f68a2225e832fd27508d27742c4b2cc735dd3354d2b58c6947d47256a3a22af38a74c708741a4c5f0832a5271647d2857e286a5a56b68de93a3e9fa0c7d4d946559266391a57ac46392ebb)))))) (br 146 (br 99 (k 0 0 0x0) (br 150 (k 0 0 0x0) (br 82 (br 93 (k 7 23 0x8327c932249521cb34252b17e368a65c90649946599133515659a065c9062b92a4988a4c8e23dafc831071d1044d1b47d54c952cc930f72b4394621c934faa48f91f418aea790e474a3599fc424a914d7e519264196650c6420cda4ea9c97) (br 83 (k 5 15 0x51d292150926d35525654748d2ac8ba12a8aca4693681a3e8ea745349d33a32af29ab94048b) (br 143 (k 7 22 0x9d46d4f2541567f5247122cee4a91e5190699d443ba6c9f2352707328c6d45cee4383451e9490e3699ca94988f3a93a3589aa76a3a8a8edcd0328d3e938c90ccab4d49310e55c0449ce51749c9f4db04468fa9393a8ba723a88f2aca364a6eb928e5791b5ad7b21d2753d73485832daaea9f513057da1a7690a4eb9a3699a5e47b24a924e9f24f1d4ea721529d5951d2be02bf) (k 7 16 0x46c8d51d3b49ca94dc14d696255525d0a64c74b94acb32569b966934d4545434ee564dd1e55c8750c8b4d95609942aa221c8f1ed5e3aaa6428eaa644a829baa29ccd4a10e29b5f89f2bc8f2fd864b8a6a828d4ad432fc8ea6d930109d8d843526fe9ba9a9fa062cd434bd5723d372fd7fa88c18c887a02c127c752245fd3a80afc932cd3f4d92b225019a819b049b4649730d4729)))) (k 7 19 0x1fc934dd294cc9723ca72ae49a349f49c1029ec251b114754c5535068655d4147c7151d539393e1098c6f1148546ca71434cc891ccba8720c2168ea0a1e41aac9f11b5d579a1a02a3a627523d5294afc6911a2591e33a2e4388d9b8ea51a56267434057e4f9338f95547e4ec128651a36a39063ba565fa6688a3e4f8bf93b245f95ead966499064f94e3aa5e47956bb)))) (br 94 (br 158 (br 154 (k 7 19 0x2fcd14dcbb2cca312b5f93642e025996280a5649e5c752a49b2c659cfe12aa810a1643a6d2146cb347e669b9762ed1f68888ab6299673f57d4750d034dd2947cbb5384951e9ca3a6225c9b28c8da86a5946a7066b30a9538ee59cce3a68a6e1729ba63754fd4b4ed3346ca9908c342d4b26d3134521576528f977651934ed5780a8ea8a5e8f97659a134f) (br 178 (br 182 (k 7 19 0x40cb94b51f1bcab28c83324b10238d839106428fa069ca1e64a34198ce51a1e8d8ae7f57c13a42b8a1ea911b53d0f458b247d2d2e6123f92624c9d4dd5799986631438e99299abeb9a1ea7a6e46e4296cfc216a72fc7726d4f4dd574ed0f4099329252d1514a1) (br 175 (k 6 16 0x13717263afe33a629fa6e51a8b2150d5728c8d53a7642a9eb99a281a6e5f92d99aaea1c7ca3abac2a92cb9770910eaba130f) (br 133 (br 162 (k 4 10 0x56d434e53321f3159d574bd3752529) (br 66 (k 7 21 0xce4eb2630e36b191630e72b489ca6f6b58e7eab9375fd572ce6664c754953c1734728d1b5fc35475955391601e6661e7e17e8b2ce9f2143c45c7d2f0b314353967814e47725cbf5a57f8ea9e5ca5e2fca78fc244e63e41a429b95ab8b2a64b44419816a54e5998629e9e3ba6e64a92ab9a329) (br 170 (k 5 9 0x5da84b94c4af29d33b88ca29c69346429ba5e52e5268e629d) (k 7 18 0x812ccc34dd332b4c92ecbf13734a741dd169f9464e976a11365f93aa923e9095a45a6eb914ea1a6e87a9680a9c434fc9b14c61a2c8d1845fb45332846891f12c9b53a664b9529d8e894a93853485fa664d94c4324ca930c8b2429747cbb171c2e54aa51dab46d4354d674fd33988ada72a192eb9ad31d4cd315254f4bc97c3c6894245936abc7e120a38d916a726d2f47cc90924dafd574dd7275)))) (k 6 21 0x17351ca758d395f4c34ccbf5c555615734c4c31ad4e8da66d2af2bfab6d19160455e54ebba033f58d7f51d57aac74a9cb52f514a7af263ad6abab69da8a97aff2940c4268ea595a64ae28ea8b1f)))) (br 170 (br 167 (k 6 16 0xa71471b53acea3a6297a525d88d946a74ba7eabc2cc718196a169ca5e94d0c4d9666394e96a6698d4537) (k 7 16 0x9b50d274dc930b3bf91d5da569b926d156c932cc8b4fe16a194396a5251d435ad6324e36a8a6ea718e458fe5992e57b0c1c6ba9392668a42959729b96699945445314b4bb1fc852bc716197499966b5a36aba0687946186b35fca3859014cd2d4c4d1a89cc49d756553790a568da7eb3aba15a50947274dd594bd634fd6781927aba86a8a5b39)) (br 162 (br 167 (k 5 14 0x554fd0931d2d4cc63c7c8faed472af5b4c52f5fc9fa66a1a3ebfa6251e52a8a9d37) (br 156 (k 5 15 0x85a9668c7c8fa3ab4d0d334bd374ad3156d3781a3eb398e97aae5f68659946a4a5699a6327) (k 7 23 0x1674358c5f686a5a4e8fc2cbb2a432536a3966578ee4390a94a4e98a428edfe069f9369db0ea3aba90926599a284a62a89929597699d6c24d29859524d8fe64a1e5d966688a3c2c931fd7f2a4bb61db48e9a299a5e5fa5b3710b90aa2bf95298a122eca98fa6e19cc321caf2cd438ea9ca323e1378eac4871fd3f2cca343d2d93a125d91f56d274c5712cc8732537a88112ed33524a34bd1f4de1673))) (br 46 (k 0 0 0x0) (br 66 (br 167 (k 6 17 0x54c634bca3344b326d4728f294e54b57d034b50925268a131f2130f2a60a726d5b5fee29f9a32155d3785a86485118fadb75) (k 7 20 0x10358d479fafe9ba0696a36aca3e94abeb1a86a74ac5d63a96a76afa069fa8695c252f129bab4458a3a217294b5954754e80ab229d2928d37484b957d434ad2d24d862db7d54d5950d2d4bd2b57e1223f095652f2b5a3394cc5f9369b9a2948b124c771fc9b4ccb328e4e344b11f4a92b5374cc8b30e1673)) (k 7 21 0x58c454e916c192eb19268daa254abea74ad27090ac649a74ad22d5785a56afaa2d11169da364ba5654c249ba363b92e5f916c316261aee9ba4e5495a30e167328d4317223e9bc8567545434b5314a51db588b25ca350cb96191d688a73454d47613391474fe422630b8daae63a7696a8650d49544bb5c5118fa6f4f))))))) (br 142 (br 149 (k 7 18 0x51a94bb515170b19675b30d763b97e969368d8b146cb32a4bf99e25612a4bf26ca552d375c56330d2f809458fcd4a14a426865e6a63b0242e44c8a96024ea7eaaa5268a8a11d5952e3e5fe674309d30d371866759cb354c7f28d3f46ce727) (br 143 (br 161 (k 7 15 0x4e5612755928b4b55d271a299cdc9bdcc585915ad5928b7352d4eab8abaad4b5ce1229d272b48751c6b5cd3768dec68a6e43ae656ac2c2a2d5752d93345115cd2a5f8a74de8a124a71c4a94bc7f51ca352d745754e63946a3aae80a6e9696335) (k 7 17 0x24e45a6a3f19cab96da5a8a43a16a39529aa4e53a4cd193aa745d57294774a4a949e9664e8e9aa8c42ca953aae57a2f37137234af28c9b2a5311cc5db44bfa5a6a344874dc832fca129c855fca32a52da2a13734bc5968aab8e28094a64ca12eca522eda4e64e5166b33)) (br 161 (br 156 (k 6 9 0x153bba6e2be969fc2ec651af69fa4ebcca463a7e5faa6aec2d3f2c66eb3d9485d5c5fa52b09369fa132d) (br 189 (k 6 14 0x1468da5cab4fc93d2cc755c9fdcc53ae7374a51b3f28ca52a53553aaea598e9792e27eb8a9d5b9bc0468aba9aa62b5a12979792c66eabae747) (br 35 (k 6 15 0x71b4d54b4dc9b042ab51a32936aaab63f98f3f2135754d6555e12ae986b388b9bad6bc91b25e629fc2c3fa369aaaab98a79baae98d1d272f2d190e4594e4298eb5a6e3fa4e9fa8f29) (k 7 19 0xad31cb12cd3310b4b5754baeea5ace9b4a499a6a3898e42a5252afc94b4430a2251a7484d84b35cd6b214a5555714d5794252f26c46966578fe32aae639073f809a20a3849a254ac2a991b35605555ad794c53f858aba6ea5c2cbfac4a92353f1fcc709ba2ca95851aa3942a79993346c31a5eab9dc7f186a34fe5365)))) (br 155 (k 7 18 0x167284c143c9d1dc53cccd10584a641a2cc35387922c9d4bccc8b1f485295611e54552d7e43d5e275333048b1cc872bd3f3388324c732ccc303e598d2af306fe1864e8d6970c6afab8458e24b8f2a7116833049d2bc3cacd470b011c7ead1c4a353829d5d52c7eab9624ed957e9794aa90cece55b539865f860b0cb12554b28e52014b324d392a54530667272164a9265197659838a8ca95390b68a2f35) (k 7 15 0x1cd7e4a91a53ccd2d5eca94d5674bd3f2a654c9b5ae5e949669f9355cda72a54b4fc8d5fc952cd5799d6c4aaf697952a9a729aa16b38299d49354cc32a4b2ccd3528d1b538654d4a32550f45d33598a595b551f42c9364b98656a96549d5294bd355fcc527))))) (br 154 (br 93 (k 6 17 0x25e8f9464ba6e859a284aa69524284a2268acc42cfea9a2228cfe529565994cd1425534a8d6379063e9524b90ea7) (br 128 (k 6 16 0x4cca74fd372fd932953b2bc995fa9e9b96614eaacdc7f42c9b519529f95b4cd4f97c852b1515cd215dcb142f2ea7a525297e50d4e978ab294b929cb199c7d09) (br 149 (k 5 14 0x69d1b4a4a928d5e54a869990e4d9a252a525fc7d4f4bc02d665f95eb19465491a4da128fac537) (br 156 (k 5 13 0x424bf2c4d15853b8dd0d4f4bd5b49d2111a31e9e979264ee2e485a2999631f) (k 7 19 0x23690ca52f4444de524da7e97aaea7a22c3a6690c2c4454e4a8ca4dac42b628e6ea4c5d3f42d3350c68c6ca949d4e1fc8d538e7731dd0b1474f5855746d2f50d5d15e9ba86d18f8851750921cc74cc631d43aa5235a5ca92acb11cd7f472cc85a4ea5936ada5e5390b575094fd1b4bd3b55e6211a51a9d2742c9330d574be6e095555478d93668c2cc74c49ba8e6394729a18a72fcb142d2f50e3e83))))) (br 147 (k 5 10 0x2aa53a92a2a8e9fac5294c53717550d859c96ba3a8a64a571f) (br 136 (k 4 8 0x94d54ad4ccc926c7d2355330ea2c8cad75) (br 161 (k 6 15 0x165165556baa7c04a74cca7ca4bf0a4d7ca74befa6493ab928c875b53955ca751eca165b698f6b55d4f948a7a2c7c65d6b2fe8eb08f29c94ec2c254d) (br 168 (k 7 21 0x26d4e809731f25cc353d37079539664193695992948fe5798ebb94eaba72b6a662025dcc56db29932ed3355c63ca94c7710e3198e53a6cc9a732b4a63e2671f54d63272b33248325c8fa668bae658cad298da54bf136809925d9629ba5295a5e5fd54266a79367f81a56a4a6eb6aaf45) (k 7 20 0xa331d475ad031a5492e5731ad5525d7730d1b1474cd012ed09a7a8a9f8b18fa9c80a6664976b31668fa672b16b9baaeb0992358a7a67011f557195b551d595d63681a4284985584c9405971ad7353d3355e3e51d4d4ce5629c2d699d1d3f1de2f37324ab893a38e63faf258a9e2c5599c93a64c7c4fd3bb2c06da8d2fc80a5eb3a124cd4b15f9c95a80dacb12ca9c993295152f8fa569b)))))))) (br 142 (br 78 (br 93 (k 5 14 0x872ad3147ca71d5114f4b4946a0aba8f21ca52be6e0ad7e5390f8887529ca5505098fc2d2b) (br 100 (k 6 15 0x47c8f2fd0b2ac9b2569694cbf49c9f28d334ae52b392a0ee4d92e4ad0d5647e2e45e6e3308d96a6e85a4e2ac8749e22529338fa2e8b0af9b9568b8fe889370f) (k 7 18 0x879bc772848b00a8f20487234a32947510f4d966ab0ee56a7c558ab15222cab56a528127c7d29c6920d0a329274ad375892723c9b4c55525c7111cab21e16aaa5632a42ab8e2318fa559373327d010811e55a34956a73a899aa67d52c7553555595212bca1c250f29d4abf0e23f916328f649a3e4694e408af4ac074dc49c671f0af0f22d4a14e4b91e459524d8c6558e23993e41afcad3a92ad1))) (br 82 (br 143 (k 6 14 0x49e528b90e9b8ccad0f50122c87518773a8b61fc874cca350cad1d55624e46b448728c8b4fb0499912319568090642e1220d33538ad57afc5791651a4e68a665889b8bb2450a66549465794ebb) (br 93 (k 4 7 0x25d352fc8324cb329ca3) (br 100 (k 5 10 0x80d0cbf26ca1cdd43948fea3acf0b49cb145d2b) (br 104 (k 6 17 0x43a85614d4632ae169fa5e4a8c655abc7f2349749c9b2a48b30453a6a85a7e21f0b59d355157145c63579524598337028672ced350f60c50ca6168ba8a9fb0297a4f192532b) (k 7 17 0xa6abc9f4ad712153349d17202a711a85a86938fe204a149c931b54e23d66b115e388fa45aa63a93e51a4e4baa429a1d4b18d411d6168ca5e95a4e55aae26a554650b2a6af20c7d26d628490b404ab42552bf10922e0258a66859331618590ea096294a2e99cdd1e4a53e5592b49d0f22d1759cb14d9094a447ac52b26b011dd7ec1))))) (br 93 (k 6 17 0x162b0cdc9718cab254872bcc7444b32fca74b46894e6390e58a7b1f13d9b9423c87e4b8932cd5e43861284632be3e5f94e88c2c206222e8fa30d5e50881328a330ca131d314ccea4992aa9) (br 83 (k 7 16 0x99a34a949d174651110aa28ea93936548f2a5c7caf0a2902badc501289628b9374688319c934b5273ab0c8701a08988a14a2a68aa588554855b20d2742a3e968ee8b31c9992e2393ea930cea55afcd1) (br 128 (k 7 16 0x10f3322cab28caf27c614ad2f2c5363688a4692a9993385b24a91d48f91f4cd2b575414d952c70a147d314bd4d2bd1655aae96afcab95f3751d414c52185a3697a6696a5663835b1cb1234b3a1adac3) (br 88 (k 6 15 0x116499462f93e63a149525c61942216bf4b9064a93e519d4b35748d2865fa825992e64aac1aa4e9f9828cc5c9b) (k 7 24 0x1415146349cc920ca1a82c74ccb6906a3aaea5a56b982e438fabf17e35a4e9992a4b83da8a51936ba94428a04c125c9f254d1b891a14c7d20cd126cc1254894394325cc230ca1345573049ba6943618f6b588ea391a50a4e438ee5193e4ba155744531254a1c7cd126ceb0b0ca1d454c5cd1478d6238ee4fa824dada85a4e43c7cb31373323eab5558241a7a050b04af47cdd2146d3349d2b6192e93))))))) (k 7 19 0x2fab592ac92647512b11534c3141809625387d63a6eb127caf08aa724e3e18e9592eb12647523ec98ba9a24c75196422864a986a74ac9388a35455544051f5393309d428eaaec7d55255032ab112c48fc5c9964926254652c54d60a6ca08a2d04a350cc924e3eaaa2ea6a23272ec445454c5595f67a3e93290a9b19)))))))

set_option maxHeartbeats 0 in
private theorem p1_1 : ClosedState 117 238 (0x80300100000000000000000000000000, 0x243f4c0000000000000000000000000) :=
  (br 126 (br 100 (br 142 (k 5 12 0x4eaec6950cc7224cb47c9f05ecdc9f859763492165d547d19d4497ab295a9fd1525) (br 146 (k 7 30 0x9cb52fc8ba369bb0643ae2beaca8fa5dbd4fd494f5436a4694bd3b23c4127745578a4ced3f55d435757121d17224b3166c32fd234891f544b35a56a3a84bd2e22a254955b148f956a091f5a96632aec9f264ad95ea39565fa866591eb495147d5b2fd210ba4088ab29768f8f2af136ab23f2a9ea929793e15655d2320c8f27ee29ba8e9fd948dcf4439569e8ee9d8ea4ef7a93d251748a748d) (br 162 (k 4 6 0xa256b14899ec7d5126541) (br 156 (k 6 14 0x10753d275647d2d55148cbb4ac2ac774deca9dabcbf2ac752ec6d235222095a214b51d551ac8b53ec7d17) (br 144 (k 7 18 0xaf26cbf2253b264ab1d4b6848d25564f91ea7a7a9d95e9d4ad3732c0ea4d93e4789a65a453d4e8fab6aec0cda9599569e817578ea9d976a69675eabe43a56bf1fda923d414ed3d2b4af2929daad3a276af2cc871d522c51220cb032b6ca3aafa5270a4de7ab980fd9499234bd216671f) (k 6 15 0x792fcab2bc2ad5ea491a3a9279d8bf65c6d3748d652ecababaa598c9f26d2349d963898a998631fe6e2676553cbb545674accb31c9fa4c7d4d)))))) (br 94 (br 98 (k 6 16 0x41b263ca765d8836d1d54d4ada96047125425d0b544a71a4758d89d25c878f92b91856c6c9d51d1f2ed23ac94b29c9b85a0ea9976ac90295a747548d51a6cc571) (br 93 (br 142 (k 6 14 0x14e25d06858972649d5550b59cdd2329ee6978c64394552c999188729ec64ba725793b1f26b332b6ae8a5a55552054d514c257a672b0ce9b93ea399753) (k 7 20 0x2d5465e4fa162d4530f4af1fc5125d2a3595a4e8da4cdf5454ce6224c7f5cd5f4dc532bc6b1bc995949b29c974ce6b1f26ea8aa64da5632c05a5e95304ad264812a34598810e6112d778fa54974dd6520ca732d539ac8c135b1a547f264d257af24e882b2adb21)) (br 133 (k 7 16 0xa495e4c942692b56d155954ed1f25427475aa95e5aa46b0abaa8851525512743916b47634eaa5a8e3f93a57872a8d543aab6fb315c4418ea4d8b2dc56154537d4a922ac9930d472bd4f4dd1f2cd4348e63350755b4952ab5298aaa93a9aa8a6b391023895a50850e6aaaaacc354c9f49d3726d165f92a1664acc56549d3747d3a204951c499485312755f1d) (br 143 (k 7 18 0x5c5353aa4d791a49b5448d28429e7234833a7298a9c778eaa28b4845155a4092a34a3a9727c0b6729d93eb511d45a8ea8a921379ca2d4e42825a4c871fc854f822e7249a9ca14ad6acb136538a75953719606b19564f8ad475654dca726d265a90aaf142b388a5790a4c93e81afc9793e95a668eae2a4a429d) (k 7 23 0x13561ac7075757153493605391cd495b5594c54532c1ce6f1d49d4323b1b40c2151b17445304b55992f475564a93612b2150d7146ca4a9f354c5451665153526425114752549ace6868da631d5454e04325499b8a6e95c748552551054eab1d49d2b39a9e46cc4b54eccd23))))) (br 76 (k 7 21 0x285032751b2fc928ea3f9169a8fa4a88d9164ba46a8a4d8650ccd3b2bc9f14190aa62b72b48d2f8ca4a9a9538eaec17e5d9d48598a86b89572bc8b2ccbf2ed4f9a8af8ea464ac2c2eeeabca86c2a8a488a74c4898ea665f93a92a422d35b1ed1d1dc638ee85a54912366a508c6955a48d1fd2746c7925c912a48b2149d2b4af1dcbf4fc7d37) (br 97 (k 7 21 0x234ad23ca113d52d314e5474856325d223d9d66a4953148d1b0ea839398ba36509171c64a19d574740d1928ea08aa9a87e9ccf51a579824851d2455aa8a9c7d14146c48d9543524bf3ab0a4284e50aa71f463035a4a6249aa59555cc12ccab9a8a7aa95e508ab917438ec2c5688f8ea3253aa292aec9595aa6956c5) (br 85 (br 142 (k 7 19 0x3aace98a8e4fa464ea4aa1c7d0b1434c5612263eaea7e50a6a34a9caf286a28ea40a54c12b531095b0a8ad2af23aa62891f48724a7f13653a4a938fa7ec720c0f449a3d4729c3a8e6baab49d8fa66bb0c6a1a663bafe418a0c9447ee298ab2a09d5214e8a234afc46a2e56a8ab3) (k 7 18 0x14346d171064da4681c949f2ed4541d39033a0e57906baaed2a8d982b2885a4653a4a1f491565912a3394c63eb512f8f906950a723e623990e3192e9520405a45338f8554cd212460e54982bb23ebf3a967350a3a622aa563e9ea0ea6a82418a740d2545c8dc1c9f28e58e72c8aa244a624fc7d195a94247ca15649f4654d26d824d52540d4d45d19285662d55a8d)) (br 142 (k 6 22 0x63a9a7240b2c734952f5b56558ca72b51755c91b1c87538ba328cb548fe319164892e3eae60a2a7298e54ea4392e95195765795a5f93b1f20c51e3e5fa4e9faa64695a41c2cb3) (k 7 19 0x14742c7d45c69514182615a5534f57645a36b295e4190745c92dcc8918d312054725d8e3b9225fc7d532928f8ce609230b034ac6952a4c15263e92a4248aa6bb3a967352b25a8ee388d2262a0a0ec753a9a4e922465665091b8595a8d))))))) (br 142 (br 82 (br 143 (k 7 18 0x10b26c7f52c9d1c41ec8121c8b5391e3f87f469f6625194a54b51d674eb048905e4eb2408653aae4493aa5942774ae867d88c97afb2249d2a49151d2529d26af49ca08e2bea52a0a7686a58ea8ca6ab09421c51927d6153a16b38c12749793a562a4af275f6bf) (br 133 (k 7 20 0x1615fd5b60499535531d55f5549d48c22cc11b47f24672584af9aa9d414a48d26aa991a4ed1d6715e59986add5c3fa6a5e95224c9123d5714e9d2a4875990f5fc872555b4fd3524d5322c7b23d5e608a9abca94e4c15fcdc166af13b5754ca1297651d4bf9b82691a1292650a46a5d94759caaa1576554d832666b19) (br 153 (k 6 13 0x49d0957c8b4ad531ad864d89122c8f59a4cbf1099291a4b9369b838afd232657a459261272557d4159a743047f2cd429a97e4d93a1667f26d3554c7148d7aa7) (k 7 18 0x4247f17aa1a373524ca157c4b93a8d49c26c65654dd2b20d4327e938ee8da6ea7137b292237a367f25c8b619364e80ddcd3711a93a568ca8a43a4ca70baa11bc9b22d6614b4ea365094e77575214ac9b5f9921662190e5f94f2726c4ca7e599867dd0c20cad7a27e7daff4316653a5649c648d98d5f29)))) (br 94 (br 93 (k 7 16 0x4accb4fca70a1378e299accc311f4cd0f4395ead89543d574b9675396629cb31cccb24d53bd90609fd6d294a8da91932bacc53db6a6df64d8e2b19595c561959539f95659a46584b32ae662be49d8d234cc9b2727132e3e3ecb31d66e12acb25c834cd4e26d234dd1f2cccb27c7129e7a1fd3335075255532cd0919d9355ece4ccc348c714d4992bc3f98250acc1d6d6a79b8a38fe5f29d3d4d63f0b) (br 78 (br 74 (k 6 12 0x8729c5320c9326c751c49f0250e4b8de7d89650cc64f8ea29ce2ab1e487ace5393647ce29593eaf) (k 7 16 0x9318c7f1dc8d23ecb27c6594e609563f8e221c7f2bc6b4c97137933458659669b42eca14b98a4f0b4bd2b50d3332d543ba7e39a8eaa9168f8ef431168b8ef3327d235384b4193d4846324d5747d174ccfb48c9f388ada6e319070b26d2722d2b1c49f5f96550d1f4c498a9c2990e49a128f9ad472a6372a69f17129c6193abeaba620ef434f5374ac8b1c652b1aa650d5fa3d559675)) (br 133 (k 7 19 0xa71c47d24d1f08724d2754d4e754dc4c89b3a95b5566a328869a8e2ab1f46b264a12ccc348d5f55465a19094d66e1233a8d64c9424d8cb438fa2c26b435551b24d4e41a5443c8b50c9932a7a53936388fa29c9f24c832666a1ac8329d2aaf) (br 83 (br 87 (k 4 8 0x2cc8319c8fa54c324c452b499) (br 96 (k 5 16 0x27eae96645a8e87afeb3d0cc354d2327c932529ba3f271432a84a16d2b3521e9995a9b) (k 7 21 0x30a7b272ad312b49b2341dcce8baf6569d419d1a59933350329547c298ceb1aa63c8e24d96547d8749d1b54d314dc7106746c3f32c712a8924fb1b3d514931e66a2366a3fa4238a4ea29363b8db3d4a57b19694a9a99cc5370063fad64da4ea1c7ceaaa9455555a11b4324c4748c2b68698c7d67126cb4dd534aa2c45))) (k 6 14 0x1334dc974f52732c9f094a85969aa66568fb559664693ea98da3b932cb2acb34588dacd352ad1f5b52e4d894a6c454f48357a4cbf))))) (br 154 (k 0 0 0x0) (br 52 (k 0 0 0x0) (br 78 (br 100 (k 6 14 0x9fa2e9eace85aac56a4b1f27d271fc5db2c43e164f88759eaa95a7abea7e87a62aaabb4354cbb6253723d1f92abc8d) (br 85 (k 7 20 0x17e578fe5d29c24ca159967464438eea3a84995057e10d474a573579764654e32291afabaaf6469334327d3d45d674a5315063f2517e1cd238ca663da9c7f55ca918d17234fb508a18c638a2f4b4cd258f9069091f499367527e7d92e95) (k 7 18 0x92cf547304a91d46549d535f9763f91a05a94c95091c4bb5991b53b2d2342c0ba94a6232c956632cb35da1693017cce538fe468ee8bd2cea92a4f1f2b4928fe419265990285abc4bcaf20d53a5a168ba8e56a4e95))) (k 7 17 0x9ba3c7f2cc9b5da84974dd0b479f655966488312ad5342cb35d90e4b936932549f03aaa51b61936469224b9164aa9c2ed0242d323d91649a2e5393eaf25e39ae6c131d234f53318f4350491ab6b1a8745574a19763192685936955595e9bc7c2bc5f48e3eaba7ac9)))))) (br 146 (br 82 (br 143 (k 6 16 0xee358b63191ec911e911cc8b24c9b2a4b527c9484d24d2251ceaa0aa262aac4122d231ac9723cbf649522fd3e40e4e4da74ae9b40fa8e90aa2c493a489128d) (br 153 (k 7 24 0x1869fdb52b23539574236ae9ca56a4a773554c75324555394de4254a56cba52a8a87030935998247a469bab6a7aaabf97e4d9562e8a8d357e608fe5991e919dd3b214932a53729c7b26c754eaa6144a753ca12149754ca6d1d37469659ca570918644a7327) (br 148 (br 70 (k 6 18 0x27e914bd4755d510f4c123c47cac9f3248350c8b46c890fe4391943d1b4ec8748aae4781dd3a9cd5d2b21c894eca14f992b314281a76878a728522ab) (br 26 (k 6 14 0xa1ab69dc3d4151d1b6349b5f90a9593ec6a449b4ad17545375753b27d669d07f48d2b4be069fabaa2d3462b0ca1) (k 7 21 0x1bc57a745d1b5a327ca1b4635a36bf09162a8aa7a76a1acc59a6d8d12381a868da8eab93649a76b2a6f1945d2353ca1cfd1b51caba868dd2481d052f2923daf697a839d27ca7a8691b3ab1a5f51143304fe9197f8d1829b4e9475cc3d966ab926c6a8f3753c9b30d3baea6a04f9677748d35b1c65171fc934dd5551e9a77))) (br 98 (br 70 (k 5 12 0x599024b94e1e88264a746d618c649a8e9aa12ab8819d90e911a4c1) (br 54 (k 4 8 0x675b4694ec7540d7e97986a88ee91a8f4d) (br 78 (k 7 20 0x8f2bc770e45351c41134c1204a71c45516c6b10cba1f8f69593607d0253862549264789b91ea1a565fa9a538e69da934148d0938a0c318a0aad2b535171ad023d90e478af44936269262e99c156af23c5b0c46726d129d89a538f4225234dc7318c7b23c13acc41b28e249a44242bf4dd174ac3123c9b4489ac9) (k 6 12 0x47aa70f20d3546d12388d29da56225211248f46d92af0ce2e848c64a9326ba9f919a28afa3d34c1)))) (k 5 8 0xf9c44ca9a9cd0d5349d352cc711a50a5591250a368d))))) (br 76 (k 0 0 0x0) (br 98 (br 100 (k 7 16 0x505651a4a2c7cab51cc346c57936a39869e96b5d15edeaba90a4e9145d4d13412a5c8fa5410f0f4ec8345d2b0ff1b4dc8bc7c1de3e43a9ab69ec8f5789747d234ac911cc7b20c8f5d88f9149526d3f20d1b0878f9067b53481a472f45d569d03fa36438b2974ed668d) (k 7 18 0xa7164da37aea91505352243d26abb2529eabc57974484ce99ad7635743f50d0953a3637a5651d3350d2b4251b4baae47a34a906994869408f243e623996ab698ec0a1261976ba26947a692e60952105756c5a94c47b51d2f26c0fe7787a7e9194e49a765da3ea6d053a1845994ea79514263ea6d1d0326c8f43d1aab)) (k 7 22 0x136e284cf54132c29a754c52f2691e2e9766f5454e54143d124a93a13d1d48f31c77499749d5153f295b420d2643a7624636b591e38a9e9faca9d93a9cca434a9d0f424875985990d3323c50e5298a66a756c599823391e3993a4da4ca3a724d53b6056948a131f55a5665a3465a76459229e9565788fd0d895456d4f54d45d4725c2ca3e3a92243aad3327d274e8d2a2899a3e9b4ec4d5db246d)))) (br 154 (br 98 (br 94 (k 7 20 0x4c483c1d095246b4cd431cd1b53a4e97d1ca526c42a0d1f48d2b20eb316790ac69ea928da52a1842ca44ad1d2f22f632772151506b8a3e4dd294bd4347c4ba5e8f94a4dded5395abc1f6af4991f4ba7e358974d90695aa684a4615d2958c8330d534252353966bb) (br 82 (k 7 20 0x2ae8fa867dd754d03dabcc3aea9a4793693cad6d29c248671dd3b5452b1c487ae9747d9f55e47890a32a6a2eaf4ed653f94e39a4e1267d144952fc73204775952e8317e06255a16934fcbf4ed4963469a688f608ba1eaaa752aecea32b4ae2a4ac291a4464d2f46cb355c871ed1f489828d) (br 85 (k 7 17 0x15d4a99c730f4891fd6a7da96999069faaebb554c15253d534a70d28d97e47936498fe4b9863b95b524c747ca79e8538e260a4d3b5269a755b4419192328f94e99aed1b29f47ae9299e8ea3ca9a811264a551585315954f4bd0b4844c4a7909828da7aa1c7e8e8d) (k 6 16 0x13d29cb32ce3ea929e91242a04a92925490618a7e1e8fa479d56517432623a6f6548c7b48a4cb34cd6d425295753f50e8ea8a5e8daae9591e8d)))) (br 94 (br 93 (k 7 20 0x48d3e4b93240956578fe49a0e9b94e165c7abea3aeab994e872473798a7a99c7c0bf0747d63308a64d9664c94eaaa7a51d555bd3b2cd074fe6297c2c5789fc2c531fc574a927075554b3ed3f5b53b48d3e4fd075392e4a5324d87dd954f48d332665e19e7a599972154c25c95a9a65ab21e96ab9a9f5142ca74de4709) (br 133 (br 87 (k 6 14 0xa1aaaaeb0e9eca4c3cc45fd1d2f4e67eb9a9a2fe8ea5a5222e7a97ac64ca77214dc4d97ea1a7a9b94f1f) (k 7 20 0x41d3353d2f4253147d430931d60ea4a12b3a7a2caa74e47d41d552550691a3e41d3e98aac9903b17c4753d2f4c50958d3e528fe91b0d3714a4cacca9cc47d53c6319d1f4bd434e5634ccea52a122e2a7aaa755b4934f449c244990f315584f91a49a9cbf59a6eb551c9ca9652a12a3a629b92ac1)) (br 143 (k 6 14 0x2377358d2350d31014a7c872d5264c8fea1b2d370fb94a5e711648758d3d29d2629e869babca1afd33) (br 83 (k 7 18 0x25446b062a8e243966b1c5d4950d2746ccb22eb1916a1a3669d3148d3f4e5072871b3b9075b6aa9fa72409324aa62a3c6ccb48d4b4de4e4c50732d4346d9d46ca44fd4f54c992553952d495150951e0ea1aa291ccc242b9adaa9d8d316ad4930c812bd475c6373d) (k 6 18 0xb326cfb2ac954bd3d48c26a8eb1a7b21166459823a8fa9b94a4c96a439364a896a2a63475953957d63057574c2aca7652a8b2b5554b22f3726c95a76a2ae2fb4f55e55ca4cb))))) (br 101 (k 0 0 0x0) (br 82 (k 6 12 0x1748926c7d19c9725244abc26c7c57afc9f1c4559124b92642a3e9baca7525259ac28d2bc9ac2ada4293e3aaaaa7) (k 7 16 0x56c951f5476454d42c710fb3e87aaaa7abb092a724630a4e7d4f45f2cc9122c774987a53a7c56e3e478ab49aa65f8ee286ada9eab49d2b2b6bf31d1f9e84fa468b91e9998f3b25c45d566389a93a6824c9b3d4e555539d56d14f194bd2345d064ba9e7da3e56d1759d614bd1946cbeb3b1f506729888ba8650e3e9dca509a393913141d393ee52b331c950855995638a9d3e95a3537))))) (br 76 (k 0 0 0x0) (br 158 (br 94 (br 132 (k 7 16 0xa757d4742c5d88d8f996afa56b527447c7585a565693a850feaf98656a8f4512f17d1fd3a9e428d2578afc7d5353b156d2864fa86b6a669b51d5f14e8fa34695a9763f8a150d5fa2819a8e3aa0d495b54f29c5fa571f58c692ed8b590a3aba4e9170b57d4e58e92ab996a190b3149727c9b2ed53524cb87a66b6d954d) (br 144 (br 162 (k 5 11 0x48d3f4dd7d6b30c98af2b0986c51c5292849f0db27) (br 98 (k 6 14 0xad25c8d28e5da469da562e8829d3250fb6a6698b0264a3e12664a153b57976ae846b24210b4550d45d2153b651c415cc31f4e24692eb2ca51b) (k 7 18 0x1365d9936530ca10b34cecaa9987311c47d534d395657abe9ca3ea39764eb0f475dd6368d5f585795ad954e6aa918bb275533a936b0aaa55563b59639ca9c55966c9174854e906a397651d5e8fabb7f27eb0aeea3a76a5d6d49b284da769b0b020a9c7f61cc9586cb6d187272eb29))) (br 152 (br 143 (k 5 16 0x103a5aba94abeac9164fa8a8da66a8a9cbf4acc909f5d557a8b2d27) (k 7 20 0x4e52b25d4f2ec539574355c97665814ecab4ad516553956d5dd696d48d6751d43b295719d6548d3eb4a56aea76c3aaeceb32caaaa9393ea8a469d10ebb97c3c9325249ccb2147f5557d205754a53b27f6d54c4d4ea8660cc32343b53d2354d8a10faca86b348d534e4ad53c6c1fd6153d6b29cbb54eceb290ea5abe22e464e69aae95f21d6548d3f324bb4bd4f50e5218748e9ab4ac2a8c0d3f93a8f0b)) (br 162 (k 4 11 0x10f93a7cc52bd634fd2b24f2f50d03594c3) (k 7 20 0x1435c52b40d0f58cbbd7d2f24cc32acaf5bd57574aea7e95855a347722d714e94297a764f926b52ec9dac681d55652c6abab6a4a369fabac511a43d5b53da75fd9350c43ec7714e4c3ab249adeafafea1a8f03c28b5ce54957c4161eca2169d5bca122d034ec1565922caa3e9929da3446cfa9f272b7abea7b0eb8a9b652156a43c438d69d95e429925f8fa49c2c7f25c87a9e91a76398ce64a34c35958b6d))))) (br 132 (k 0 0 0x0) (br 100 (k 6 13 0xaf2fd3b2ed372cc59c3d27515231665a8ea469569dc6c57a6e93936a1c7c107572ad3b8da16b6a4693a3f310775591b599864897628eab2b48f1ec874dcc3579338fa9b21) (k 7 25 0x53d432cd474881f50cce218f2aeaa6b3a454748d3349d1aaa87aa74ac40aed4146c19a82ad17d94a5690aceaf544a924297a66918e24ea8e47c99a46ad9668dcc5512be82aaae2a489b31c9347caf1fd5b51cada5d6d0be2e9068129d4914e5d8b348ca740e1e98a8e8fa7428e9310d034ec5b5a93a8fa3652ab)))) (br 94 (br 144 (k 6 14 0x14756d5f4ed53057aa62ba5cf24998d20c429f85b891242ab252a6184bca2af2ccc341d23428579447521d4b65107c49924dd347102b986a6abd273890b29) (k 7 18 0x11f10ecaa5a565da3e49cbca757c49c1c42c8cc354cb35352712e4da0695a9e5994e0129712c851fcaf50cbf55ca71de3e50e0e9398691ca42bcad4acbb9794e2864bcbd651a443acaa7936378d2538e6bb8faa613721c37978d2538debb216465998709)) (k 7 19 0x10f48d2b0a7a066725c7323e81ad4c12250750efa51e9ab69867d55ca52115eaeadabda46a78b0abeca4a8ea41e9a44848cc356d94952a5555463234ae21d50f5952311f338aa1c4ea970f42391295af6af242c89829fd34b394a944ad2f504b394a6ea98af3ec0d374ed4356533635895063e2964e29646675491b4951e4851d642b2921a694956c8321eaf21eb349cc356b2509))))))))

set_option maxHeartbeats 0 in
private theorem p1_2 : ClosedState 117 238 (0x80300000000000000000000000000000, 0x243f5c0000000000000000000000000) :=
  (br 100 (br 98 (br 94 (br 125 (k 6 17 0x57ca53f4ad4320cb349c57cbd5348c691025b54b49d3f46ab655a5ea290a3e9465995a37ab6579364120d951f48fd14ab908d33d45d01) (br 139 (k 6 22 0x98d6d5743d27546a69495a418ee99a5c872144a52e9faae388ee8d294451a4546628faeea69539690652a5246abd231532cd2396a66ada5282adc0eaa348c831f53396966ab) (br 153 (k 7 18 0x49e76a9a5282a0e8da560e9360a71f4a527a8a16bf1fc01a9d295291f4664a61641d0b4c5055151f545034f556958de9723496a1682acc40d3f9788aa9a5655a761160e5988385aec2348126c7525642a2a4ea8a0a91852501194c25c92b214a50549d3a20f2d4c5454153d1c5294dd76b7) (k 7 20 0x32c851f1ac9b41cab274bb07943d3d90aae94a023387983a8697a3e55a5c7711f5196652936bf4145294340d1b55aa6468ab2869ea6c8754c41a7a8d2955e872ac534ed6912c634fc694b50f54d0b4153d1cd075d841606948e65ca4648d0b46d0755a5c8da79967d)))) (br 129 (br 146 (br 95 (k 7 18 0x8302e57a6c73252a32acb730c3a9869715699a1498c7c3e9bd1f19c834854d1f53b54d3a3598621f771bd1f4853b5346b5188b054854d60c6b53d3b4cc754b47d47d2228c9d1753355cab429334b9dc97986228d2b78d64195e2ecde8f91f5590a4b4b760d1f4a47d5a46f2bc852ad274da04529122e92e40a763793642956b3) (br 91 (k 7 19 0x20947654bd53254b52353b45d4d4a53330c18c41529b2aa229a9aaaaa677484b94e82b8ce228b62e8b29d54c69234754ab2d5b2ac971171fd2e9d85e3482f518be3b956b313f5464616b8b515551ee5e94a4e65d6f23529a1a2e43d215451751475534794cd292a68dad9669b) (br 87 (k 7 21 0x5750637d0d3f82aa6909dc6b4ed5b25c2756d25ca33bb17055a52154d3bcba8aa6ab65dcdd17097e5c8d5cd310df3728d8359cee31a2f1f13725e0ab5a428b8a69dacc1ae86b7ab60272f56e3e56e2e59a6c177b1d254d26d3f50d3b56c855148d94aa32b) (k 7 18 0x7952a7698a8a34accc31ec61a348547c8a3090a46a7665896318f68f8de339863ea449d23e9d185451f4855353b4fcee40a2e4d9863d966ab13751a9a489664093655aec2469595d369b8f618e3e545639794694ae6775ad87040d3e5e94b063fa6d572ec8945d56256a52055358cab2d58646842902c350c9b0f28d2ad6697)))) (br 130 (k 6 19 0x529372f584952ec4b56cb12ac69185692e55350c9ba62a6ad54f0cb30d4d584ad53e6e5593695c8c25cc354c9d2bcb72b5619b9564d8b330e6317) (br 150 (k 7 15 0x2ccbf26ec326ca7a76a3abe95a6f331f430e92b6b529da8b290eea791aa5a8e94996a2a637d3ea6e156974dc8d99c7c04c7d14d4d999869da526596f2349c2dcad6195e28c971bcb9a6e9faf34f5254d4a4af59906559362bcb12557f25c572363f17) (br 126 (k 7 20 0x26631afd5b49cb357d3b51ccb061abc8927483a397e99cac95a8e51a4f1f45c59a6657a2e978fb370a53b89655d0d372cd4756d2b574b14ed3f546665ba4e919461dc9749cb34ad4d48cb75a85995e2e122b195ebf32d2b5452361ca495a3e5ba8745) (k 6 16 0x25f5d53d755456b5b52730d5348d4d0cb3ba62ad896ab96225657a46972dd4d5aa4e4ad8651ca4a51dd3b54d3153d274dccb5ad49254853e89ba563aa5cbb15ea3534cb61c8533))))) (br 139 (br 143 (k 6 14 0x2ee999dca52d408b2357e5aa896aaea6741254b10d2a3a82bea629db06a49dc9b92a961135d4a577234815265a58abc6d) (br 87 (k 7 21 0x815354727ead9519b963294ec30d5323483505479b9369fa62a4a76aba4256d0e44a8ea08b24b9725a8f248921469377e90b731bca4a8ea88de9dcac3f8ee318f24b8d648a9242a42379fa9b598479375b1dd47306baa76a9a8f2b40c945c66ea3a0e95902a5963050ee94a6ecbaa658892a6ea39624526ca0c844f24a592ad2913a8144a932d) (br 150 (k 7 17 0x9bada90a9aaca925c90a94922a34cc832b4a0b0646a4aa9986a4a46479624b9364de520d28926d4948e66b716d28d292c48130e0e53d3641aac1155714c9523cd24292520d612b495215554dd2e4ed475dd7d489379487f554775c9124d9628d5dc531dd2e61a82b1aaf512ad4d245532a65890a5348d30d1b5b4fe3b957474fe9eb3) (k 7 16 0x7d986519224baba25c9d5fe8eb3a632520b3305352a7e4092256a665b93a4a95647a5d5d6747f48e56939f69ba8c5d1f4ab204b72b5862b6a395659d3ca99752334d242837d2756755692348618ae34d24a32756d92a625891a8510a7e946a8a0a504b3559633b)))) (br 74 (k 7 16 0x1556b254c4b12534547d4728c92cb487a46a3a669692e2d4531fca38f9f683aec8d4ac8f26c891fcb71b507ae93b4690a4b854d2b26c6982c952949e5a85accab2c6baa7e3e88faec774ac9b54ccb21eb728ea312eb31468d9282ac455b64a5ba0e28d5332cde46a8b650df291f65b21) (br 89 (br 133 (k 6 18 0x911fa2ecf46d2b52e9d94a46976489e533574b51275a8f25dcfd419095a93a02a1a62b3aa69fa6646a765196b1b2dc1874941c8d55652a38c28093b90abc69) (br 144 (k 7 17 0x7ea5a9d8de52a9b2541c48becb717255a52369023f50e94972af5346d524bb4b4cb4ec66112af0f45b26cb91346d4ec8f52d0449501578ee939965ba0e3795d330af18507a09229fa3628caf4fd0746c9b20df6998a3a4e9993695a1d3b57487a6693a9e9fd364a4ed3357d292826f2da6196a342be83a569ba15834a68ea4a9aa9a6695a6f2d5152e529674953f4f4892451b57a4e5b996c3) (br 131 (k 4 7 0xc33ecb554d3355cab9ea0ac8a5280a5b1b) (br 135 (k 7 18 0x262949372b25d492c44fc9b7d96a55a8a2d54798cf5530cb5ac148f26d4a2c92e1651216996519025a9221e8a0ae5292d4919e8a9a82bab3b71525655a529428a323d411744d2948a15e5aa8e4b8f2a0a634d15e518b24d96e4bca4874695725) (k 7 18 0x9728c9f93696a24b54c496a0434902a39465ba669392e43b1a4d96a9126e3790ea78a69da664893693a944fe522955f54d052d68e428c32964e9d8893ed0559d254b5295764a468da910d29b4c4ad1535193648ad48f4cca5439560b6c354d974cd6518705187292248749458aac186fd4052d4c4ad4cd5fa491a0155f30d5ba9a14b511a3c906408d6af4bc6d45))))) (br 87 (k 7 11 0x2d42c65105071f491234ada0e9ba5665d4c4690e4d92e7b2349b4bd4592806a571fa093d2254526df621cde85a0ca5a6e4190b074954d52d37489252dd2e4951220e4b98c8920d0b4687dade5225d56c3) (k 7 21 0x1364b90e9d32c7f2447b23d451334072a87a4e5fa92a0a7a99a5f25252c0cb432d0f57d2341d4b4f4a7314e865c952247a8a4badcc3214266bf2cf0756cfb2ce31a163da0f1f4e831c7d0756d234ba8a479862929da7e80a4aa3ccd2f48c731bcbf3ed4530c8f42aac1491f54c8559441134fb5f9367e8f63f96ead))))))) (br 130 (br 93 (br 91 (k 5 12 0x999624f8f30326ea6a651128ab556e06cb31ca31334a94644c1c91a3cc3) (br 126 (k 6 20 0xb30331c9492e5aaaa2fccb4ac5fa57374ee0647cdc5923d552e53d4b5655c445245492049759a8e2d53b2cc8163c94bd26e65aae9298e61c7507) (k 7 17 0x4ad0165a62994f4c74cd070bd1953d65a7e8398f510fa8f2568eacc59c944ec8c6f5fea25aa66adabe10f2340d335e9031fc8154d335ac8f9f89ea67875ee562d56617a8e91e97af687d6c51a5f2b48d2e01b4cd2d5ec7549544911d5252d5236385a8fb512757b4ad5f28c9f83a6cc3))) (br 128 (br 99 (k 6 15 0x12930d2b4cd574bcbf4d957938775b9871d2d55153c23a854b5272cd365fa5657c954901fcee4f90a5ea5e34abea9a574f10d3723) (br 149 (k 6 19 0x5cd230847f295735253741d66a796a3d9969d95eb1a475f30c96a7692a925a8bd2b49d2d4b15247b57a461fc9d52d7751cb126d96a786b4cd2d61d0cbc97192a5aa2a6261a6727) (br 94 (k 7 16 0x7126d5f2cc454bd53151a795d57d632cd33a4ace57e529f9332fd3f2bcb39e89ed74a552533a1c6c59ae6a997e2aa64ab1849d27d4b1f49b32cbfaeaf208b9f9ccbf54e671d29ea496e41a7e55a669bc8c276d698a0e4b96a9f90659a6727) (k 7 20 0x23c952256f5b8ff2320caf54c774f56196ae69d8daa688556a0e4c94a2955e4faba15d6a24ab99324f93699cb507276b8ad2b5abe8396299a1499ab4c3294b5a996e658714ccc350ca55b5454c692b3)))) (br 88 (br 139 (k 6 13 0x1074acab20cfd5553709596a6653d6d59caf4b6929183ecb66f5117ea29f9825592d7ea6e5798e95d1c5ba8f5b49d1d) (k 7 19 0x12316a32d2d7ea933d2b5112fc9b60d5b5bd3349d1651d2b2b2dc2b933939223489a5b9364ce3a12e9dccd1d24e8b0dac3267494283b3f51d5291d28a8ea5aa496e32ccd4726d5ab304d9f4b928cb350d2bae89a5aa9e56865cb4b72fc9b56ca549c27667292bcb51964d96e6190a1b6662696656d249693661a4f2b8889994b494ae470325683907a89063e93d9396a41cb54756e7ea46c7)) (br 99 (k 0 0 0x0) (br 78 (br 139 (k 4 7 0x2631d49cb920c5754d2b) (br 153 (k 7 22 0xef252b51b53d1d14c8b4f55b41c2566349d536548361c8b53d5325dfac6a6ea6aba0d24498d3622e4e43903258188ea6e8b49c4d40d515ea76bf26e94a7ea4a4693898c955955c22c8118cb94ed4d92ab298afc9556d4b14392ab691a6e0683adc8f) (br 158 (k 6 13 0x494af1bc8554d27a1a4e9b936aeabf2d43c8149d5d57d7e4b55ea595a5acacab12d4fe865c93e98add3720d1b54527458cb20c9f5aa3abd) (k 7 18 0x8326d434c5552951d4fd1125516838634c96abd1f5274944f897a867eabd2355c8b2f5272d5964b88b2d49926ea1889a593293a5e52d3ecb5b8a55596524a4593e9dadc6f57c7d0433b90e31ab65b93e9bbf49893f275f93f0834357d4b27eb548d274dc0c5793641a0e9792e5fac61965fddd4741e864f85fa8eadc955f52dfb2b)))) (k 7 21 0x56d272dc1990aad8da88a5a4a93683a764464e5bacc2dcaf28cae4faaa9da463da5e61996bc902fd1b5574bcbf30c32dfa7d2154b51d5f49d559ba8a968954953951555295711b68698c0c12e9b99777afa8a36a3a979862d4a52553b40e864f82954f32d8351e4a8e9364ba975d165451b481215fb2b)))))) (br 126 (br 133 (br 144 (k 7 17 0x619664fafeb5ac699a829d96ea3d94a3abc5ba82b746d675ac9756d2754d5f51c99af57e267655d53f4a5414ec2e6cac0ada61b0ab751e9e5548549c6d4a491252a52ed6749166618eaad97260d294ccb70fa755555fa48c31f49d2dd5e4c8aaa74bb20c992bca35d57b070a4a96ba93b2aa3a965d8a340cbb4ed835ce9e4a5331f) (br 129 (k 7 20 0x1774dcb9544a51dd6349d163e8ea5d9562bd6b1f30d33505230afa2aa242ad65ab0e93a9608b4bafcb35055b2832716757a482f28ab6aea51aa29755cb5506862fd6e25c8b1bcb72d42dcb3ae902428da891f4ba8ea5b91248ab2458a5b290abf9bca555) (k 7 22 0x41ca52759d1d15e50d3d56c4ccdcb14ec554dd570d57f52a7a3097660d24972de52b3aa6117494a4a2a959523575264b59389f8fe58acb374a51b49d332de3ab34bd2347c4dd2358cb52ee3e9389b22c9d5e4a52bc9f5d41b9328fa6e5f91b5d2d4a4a8693ab69b91b3f94aaa4a42b63e42a2c1fd3f9bcccbb2763abd))) (br 93 (br 142 (k 5 9 0x92b1c9d594a5485334dc9bacc95a669c9665b996bd) (br 131 (k 4 7 0x1f4bd205334b57a3eada5c94b2130cb3) (k 7 17 0x514164c757cbd25ea261cac4d97b4f585332253a5c88a5196ea6a723296a36a8a5297b372ea0fb251d49b2dc2ff5b92a8e8127d3a369335e8871ed6720c6d2f49f26d4b21266b2892a041152f92a8e9d1b4578ce4b90e4d8da97a960612e5c91e91c9428a22ca52d51e067d1b52b2523f91291a7643936a54f89f23c675a89b27d492e44d1a4b11364f9564bad58e12d3aa429493e9b5ec7cb3))) (br 88 (k 7 18 0x41c53d0a529725a85ab2c6b2b49720d3b49d3745a6661cac42916ada3a1bd063eaa64d91aaaa2cb9578ea5b9862bc75574552249b408db170623592e839022691a45c4189b1f5053d41d5a47d075f9555cb1c0912e4ab9ea822aa531b515852a71d2ab1742aa22568ea154ab305965956a798e6195a5c94a998bf5149f2acaf574a51172931c4398e4fad63e598a0a952d1d5752d49b2de2f03) (br 78 (br 158 (k 6 16 0x1f56d4de4aaf2b54f49d414bd7e3f8ee4b9024395a56d569fa2d07256a6808c7d594bd4d5fa7e83820e3697c95555795a47d569f0ab4fad4b7) (br 153 (k 7 14 0x651175951d55d252d4ef374ecbd53ca997a4096b070a9d9457d299ba570390aa2256bd55e362b2a4cb5714ae3e4852b6154150d1f2963abfad6b7aef535251f51d2b46d294764abf2aa50d1756cbd4bc7b2048b41a3a17e851f49a5ad0d635551b5cd3f56c636553b51d294764aab) (k 7 19 0x12f2ae76bb8c693a6eb6a9e53cab81a8691c94b545d2b05cc95ada4a46c0aa224b472e55f5b54b54579b2a572d5651d29257a56658a0a2e651f4ea0d65ba2c6f2ac855b4af27d1db293756d6b47d2327cbd45d4f22d4a2bd172dd0711752d36459329594abd1f49f5a8bf22cab25c59234cb4dc8128c9f8fc0c51e369bcacb72565ba6ea7c5d1d92ca555))) (br 143 (br 68 (br 90 (k 5 10 0x5b49ba9e9dd756540d5f4ed175790e63ce463a5e81c9463ac28daa251cf4cb) (br 82 (k 6 16 0x8b12351d4f3b87b2ac5b1549118c9b22c9f236bb0328d035795aaf91695ab6a5a9e91a6e46a669dc5c4953e3e8c65fa96b6a66afa9ead91721) (k 7 15 0x10a408eaab304ad53c9b234af1633e899568da60d744555ab66597e2bd2917c8b8542b123698232b2553d4718c6d57d61468ea4e55b0313ba793299aba4f55b53e4b2115e3ea8660d755153d7d28c56a168a3aa6646caca3aa245a763e89da8e51c94834cd56608da3a95b17))) (k 7 15 0x10626ab4992e4850c72523c51e4a5694a4fa3aaca771792936b9a664b8eea5a8e4f92526c811147551c8728a5290aad81a0e22d7a295251d62eab2ca428ea93a7a1e56d1ed4956d390bf65215171355a24b651f572c708d4fa464790251936428da95982a28ea1722aa2d7acb)) (k 7 22 0xeeb321d91505871f48b31c428fa9394b432dc6d8ea7a9ba9e1fe0f3f10a8dabeadaa23a9365155d46d475447d5796a63a0e9dcad2316e55c0c0eeb351d4192a669c925244814747d1b4752966e42a9651e56a7a5b1710a4fb0a077374ad8551d4f27c7d52c9b2fd4a3a96e55a7b21)))))) (br 146 (br 150 (k 0 0 0x0) (br 90 (br 93 (k 6 15 0x9547c890834f4751f49540e229195d8f99618d3a9b4ed0f2aca325c874bd234ed7f59d3727e067d98eb7) (k 7 22 0x26cb347cc708198e8da7699a223eca51a9e84da34cb23ca345e3e1066396e95a2e518094ccb74eca3818d28d2ca4e1a4624cc7d2726c971bcb318ca332cb71c5a91a5014ad894452a890c79eafa819d54d0ab2dd3b6255349e2e9992b4dd434ecab2c71f4cc9fa829bab69da8699add278182f4f826d43948d2bea4e8f9464fc0d174ad2a9d)) (br 99 (k 0 0 0x0) (br 82 (br 93 (k 5 11 0x2e51121d5328ebaa6c0c9ba9aabacd2b0b69f4694a8349f53e5991f8ea6c9d) (k 7 26 0x46cdcab3ed2b50c59916329f6398ce61b463190e552fc792149b0c49111a9515e38cbd17444fbaeafa189726090e479364b93e5757e909460f48f4692a8ec7d271d54d0a6a3a8299a9ea1956a8a4e5f936aba3e8e92b01051c7c8726c1bc16e3eaaabaa6d0d2b59d3743d214ec1163eaaa772754cc6bf23eaf2360618c4aea2a9a7e7dabc7b304b923d3e485169d)) (k 5 15 0x61d231cc831bcc12548549d2b09f57c5cab2fd434cd1f))))) (br 90 (k 6 17 0x2ec772dc7d27e2b2b73a90a3e93f3f4acaf5760288a3e20c7517cb70412dcabac9848b16eaa9a5114e98e4cc8342c4450e85a0e6392e7d12f438e688a75769b1274ad335b51ab3) (br 142 (br 82 (k 7 22 0x9c94385d75479f90e369369396288a665da024a9f6b3274469374056759a664b8da4e93e3b9765fa164d92a88a4f2110622c6b51d0f5993e4b9565f9f62648322d3a26cfb5daf459916266bb5e9861fd435754b2f4b12749f2ed5f2b09bacd3f52d4d4e4772749f18e525e92a93aaf1715e7daca999164e8092be5622cab4dc6d2562e5fa4f1f) (br 78 (br 74 (k 6 18 0x15f4450b49c8516ecb2ad4717f99add6756d1f4dd4749df63fa7e1dcab32d16bd1bc7d27ca1a6693cac17b3354d6b28d5b59cb155cfb5b93e95a3ea3a4f17) (k 7 20 0x2fc9b49c5f094a82cb4456e858be4195a55a2cbb02ba2d47658de57976418f20b72ad0e4b906b38cb26516bf1fca99f6aea16a58fe9f84320c7f99a6eaa2349b42d4748ed65fa4ea39323ca165192e57d4cab4fc7f21693956918fea1a7f3342af44bd3f48d6e418bd8591a2425f9f7272ad0b42a7d1f162428fa09942ab699a3f270a3458de3ea6d7e46943579772b1317da5ab38892f66e95a3f17)) (br 94 (br 139 (k 0 0 0x0) (br 93 (k 6 14 0x2ce3e63aa6aa92e80aca9ea66b68875b47f28c9743d674aa6c8315e3e93699a7b0b28a9eab64f92e9b887658da3988a3f8f2b7) (br 133 (k 6 15 0x7f20c974fcca4b92a94a8b5d28b3727c85137358fe2466b59c7f4d90a41a64515171f2aca29564a9f4266babf1169fa6e4286b306a6908b346d7f33) (k 7 18 0x1e6877957d2926c95134b5d94854f495cccab1365ba8e97aa639936b759c8332ca35846f27d1f4dd166397e22c46cccb6dad2926696ae6358ef3f59c22cc635a529f92f655d5271fd0a11657906551b4771fc93a5e3fa6635a869fa14bfaa8fa2b4991239993240adca327c3b9465b9fc7d2ad2b01)))) (br 143 (k 6 11 0x9ea832356d4558d01a291a1fd2a58ada26d75271061436397f0117cb1a29432c44d4acac4ac5d0b) (k 7 15 0x43c447d204479466190e418aa8510a9f144222879993eada543faac9b9f6ad93eab9564dc5c5149528c4cd2b2d3b8a0a569b59cfb20c31a5a4fa824ba66b328c90afc458faab4295f50cc301d9ba8e9581da1d14634dd1b55d4719c7b25ebe438fa44a155f01141264b104759ebea39564ca6688a4e5bcfd664a861d7c772acaa95f415753325499406430b))))) (br 82 (k 0 0 0x0) (br 94 (br 158 (br 162 (k 5 11 0x12f2bc9f49d5129e1dc6b25d3638ac23cadd2745a669bc2cfb021c6331cea7d4d966b688abb) (br 66 (k 7 27 0x42d2750d3f2bcb34a4ab444c71f4a198e9f93e3f8fa146a18faa5afe1659d3c20f6590c2d5f405574bd2d565111cd7e438e29ba3e95a869f8fe5558e4690b598fa93ccc1a4a31ad0e6395e4f8b6a02bf2ac9f20caf2353a49e3e3ea22fb) (k 7 22 0x10622aca6685a529d2b490a52228a630a62408623c9764846f46d37262871e43ba0c8d1fcaf2eccb286afa4285ca53b6512e6395b49d4348d112ac7f20d3732c1ce169ca5a88a52aaa8697adccb1fd3655d3cc725b1f4597604592f6557e172148cc72ed2747d494ad1199832c8351d0747d2798a229d1c48d2b5f6751565d97e9b9965c91a7d))) (br 93 (k 6 14 0x871a52f4ad4553595332cd111d5072748faaabaa02348bfca52b4046954ca34a895b293a3791f41d7b3aa6c8393230996a2a46a8a22b7) (br 128 (k 6 14 0xafa8693d2533585164c93f4918dd561908fa55a4e4be3e91a529529e949d54d2c2574a1d4d671fd2f8dada9392194d54a9828e9e9b2cc832fd5d2bb1b4dca1c7d1765) (k 7 15 0x9b59c754c499a8f655e5595754949d5115a9b9064c95e99d1423546568fa4fa5e91a2e9992e438214a56514d8e9529e4ca2e5f93e3f8ee9b9568b5749545caf265278f81bc834a5494d8ee83a22bf1fd3b05eca97aeebc8e6a4a9ea1b0a91a22b7236669d)))) (k 7 20 0x4dd1148d1b45d2b08559a864e972308f651986558fa4f97ea2afcc323c7d4ed53654b345d2b4dd495554546e6691ac424ec726d235893e59a8b3d18e45b2a2868b4cc7d42a4eae83ba4e8b4cd2a25f4f30d3751d2ba2c04a184bd0cb12549b21e068b899945a19fc459323ea34066752547d3cad6428c68b91a9b638634f943518a1d148d45d5d5792b5157e5164f1f))))))))) (br 94 (br 98 (br 97 (k 6 16 0x46d47486568089ea1a8aa784e31a9a7f40c54a8e808be53962948fa27a8a48d094850a0ff011946f40d374ad1aa34fcb3) (br 132 (k 7 15 0x2621f4652a537a28695dd2f9a93a4c65abb50ca9962bb90a82a5a4ecac5888729d465d9525b93b011472b53c9b589763c9725493a53a6e2c4a950c9b275575dd3729e7b1f04210f3d4d6565494e80c6c24cee5d9669da6e12d4e5b85197659a765ba6e7f29e7b0f) (br 125 (k 6 16 0x20c5853d43a9ea39d56120d0153e3691a9a90a8d450a74be3ea792abb2a44ab1c9dadc3b813a8b3d6252750d3f5395258a5e41a030f) (br 83 (k 7 16 0x1f28d6b21c9d8fa7e28e36548ee82d1d2315349d715856f52ed69491a63a8e229272d584a915d2790a864b6361be3f0126e2047d1bc3ca1d7791a52a384d93a7e9a54b8f8aebb14757d051d52950d1b14f5753f94a36809a44515293b2a4e207292152748d4d4853f24d1a4a5630f) (k 6 20 0x1292ed4d5dd534c5214fd371dd0546d0f234b926e06c834ac712346143a9aa2a6290aa63ba8ca907d28e90a35012156748d1b26c77519760c69b63d3cb32dc9d))))) (br 128 (br 130 (br 142 (k 5 12 0x7751caad1e4e9eabe96a62458a7a1d4c3034b50d2d2fd634a5865dcac2974395d74b7) (br 135 (k 6 19 0x14f24c67b2963234a57756d5751cb358d3b2dd4315f26d559c93227c8b2dd4f58ca351e525d9535d2cf2b4bd27) (br 141 (k 6 14 0x3fa8cbf27ca113f4f24ea726c42d54b1aa6a954d51276769cab6aa8a7a1a5e5ce5693cf4a989da3aaea19825f94348d532fd5758e9e978c09fd572fd865254f2d14729c8baea8695a4f29) (k 7 19 0x2a33d4bd5713f315643bce49b234c34ed432feb6ae65db2e2d6a8ac7395b6c22deb9d446b2ee7a21686bca9f534a4d58afcb5392e3512dd2950d4eb1810cb52f5c49d97ada33946ba8d6b2ac3514a5632de9eab88322d3958d6b61d2429c5b134b9b0a929684da7a8631a62a594f49d3d4e6525dcd44f58e3ba8643a732b)))) (br 90 (k 6 18 0x54a9d4324c7d1348326cbf49eda14e8d54d272fcc338942ada5e29ca158493a8a8654c6c4695250ae249adcc714e98c2498aa297a722c52f234a72ee3ec4aaa5998735) (br 154 (br 132 (k 6 13 0x2872b52d5729c5ccee9e9764fab6a9cfc474fe4daa64993e2a54f116b728ca7a9cc326c9fcb8d6aba72a5a5ea9ab2a6aef435449f9f8b726c6710ea324ca923aa727d7723) (br 143 (k 6 17 0x549735160d595dc6f51c9dd855f10ebf26d4355c27c9b2fc65234e2b2a42b1d3c28c9f2fca951ea294a42fb2c2aba8e63c9c7d976a7) (k 7 22 0x23aaab2a2c674adc3304aad2d4358c7d8c661966608e240a9695cb5474c4bb57450d7326eba428ea32a7b3f16e4993661a4e9786e46adc8720c6f1f5272154728cc730c0a69eada8e97a4e4d9fca9abaa3a9ea7cb8ce51d2759652139195172758d5daa96154c16d6e3e8ce429314f93654d4f4f20cb30b0c8d4e5cab659bed2f9f89927c87165a7aba654bd7721))) (br 170 (k 7 21 0x1315f57157d2f4ed511fd3930d5d26453a96b39823bc9d1b22d3d50cfb2dea63f97304dc9d631bc774c8eb792167e4c54bae9871d237295249ea3a2a74f56d7920cfb9fa52a3a96978b5a8e97a7e45c757d939872124293a5f0f) (br 66 (k 7 16 0x4852f26d6d48d1f17326d21a5a373122d0950d291363ba133f4ac5ce7ea3a9659926b1abea984b27cac98eafa3a90a77272ca538de638eea950d2f7d85cd4353cfcfb55d53655612b6a3a92b2a969dc86d60e32356d3b55d474e5295d4b5d7cb2d0d2fa7854ac2b5cfd3943d3b5255f4ad2f84cf49facecb97ecaa3e90ac2978934fac6598cac128d1f4852f2e4b1b2a56a489f4fc8d4852f596532d) (br 178 (k 7 20 0x121525394a53f50d4728d423b9fcbf20c91a3ea1b1d49849165190633972588ee9b27cb75445846f1a5164f84a5b8ee8d27e909f6ae82520c7f22cc34255d46e7aa8a3ea930428c9ba18399897e948539629b21cc320c932e4a127c8d0074249f8e9a587aa4b1c6ca39ea3e0cb4324c9f4c4a34a53d46d1f96aa275) (k 7 17 0x4fd294c52b2a29fa56546a694a631b4256b0c793af6bcab227d5931c8758d095349d26e5614e6294a96c1916b1aa6cc886a1cf55b20d314ac779fc751f0fa5cb0295aa6319421ea624e982a692b8e96e94a7f2d))))))) (br 143 (br 142 (k 7 17 0x2475f5b52f28aa94c421a8b3d2fc91a6d272867ea5e4f95220c953f543b093a5393952c9d14f434d8b13f4a75fd7463aa4bf4a68aa593a3a90a84a4698a7a152c751e864a5fa57e4f2b2c622d5f1bd4329d574dcbf2578d596ba918ea24f612fca77da7b35) (br 126 (k 7 20 0x13b5acb146d4b519fd7b68d4326d5748cbf11a418cab299cfe3a90e37aee9b97e5496b4e875938654988348d0324d274fa2cbb0823a97e4392653cc759458afc37a6c939ca46254455d890a9eb3ad69190e8da6c4b51d3ea717e4da56164bf29cbb194851d4934ae724ed1b1549b5746524c9514e38ab25d8ea4285b952a66a20e62b5) (br 154 (br 83 (k 5 10 0x7566d233ec934e69e9e93e93b36919f7294dc53d5b4dac6298e6bb) (k 7 21 0x51d3b59c96cad5b50d8d70d7755c2c52f56503c3a62abaef3d19d6526c41a6296ca410eb11a53d55d775950609943e1cdebb57c58a7aa1917371bb3791663b369193626cc74bd7658ac74f15293ae22a8e6498a7a7a49a7c83154b12a576fb12624e52918b23a9464d8c654a6e988e22c43f3ec4c65ea38cab28ce871cca928d76b5252bf)) (br 150 (k 7 16 0x157565654bd8348c12a9f55d7b46957a1ab36357c7f1035767a27c6746d6311afb31e9e5f949a1a4f472be97a8ea7cdd4753cc727d272fd29286a892aa7a9c9b8192609d655ed5f55d434dca72feba0a2955d5432fd27a4ce44a8b5ac493544994bc9f48ca73f891b1c8757d6b28ca74daec21c9f31c9b2752a3aa1293a8a2eaa298d274f6b25457648d632b) (k 7 17 0x792c48b48c9b5dd37594872748d4240dd219888194aee58a128526254a12b8ad612a5a6291ad65aabab187f29e8e4e952bb8b15dc7995822d75494859b40d2b5dd631c5775f2c68db26afa62d0ad6baaeea4aba11a97a365faee53ad5495162258ee35128e51e068da56bbc9c2aa22bbafa4aed258e9653a4743))))) (br 93 (br 126 (k 4 7 0x95902a7a432326f1d4ed49) (br 142 (k 7 18 0x498499fef694a12b721c83104a99baaa4f9f7734bc5b83fd6d554d5659bd845396e4ca5251a6d232124f8fe8290e5188690a9c9d52d5751d0943c84886aaa8f3f2cebe41ada4853f4bd099acf450a6e438145633526c614fd5fae93a57e523aa7a4f4812749aa7a91b1d3721e132b) (br 135 (k 6 15 0x348a6378c64194659a7632a8eaba5f494dc544fe409368496e9196a48cb354509275374854e41cf52b) (br 144 (k 4 6 0x27b3f4bd2b0a79ecf5352766e97a5703) (br 136 (k 7 17 0x5893e9a952a8cf53b52416e63a8f539e95ba797f53e06b1cbc359aaa65096620b02aca0a9f87daf93a9e9525a82acd44be7a9fa06a3aa55f2a562c4a6aa6a9638a5e7f17d4f104426a697a7e9b27d8e0b11c47d2ce6b514a53f5353d1e4a326c9d27d0f2b) (k 7 17 0x13654a5ea9a62ab883a893a9f8ce9b96e10e9b13e4e90eb9cf57f4a44a5054d67abbc0cb0cdd4e4b5032c579534654fd714ad294c89ecc5715369e7d84fa6e62b7d9d3b2c33758cb75c53f3ed4f4ac09b2f57d9d98a6e7d8d6a7ae7355361323)))))) (br 88 (br 126 (k 5 10 0x29ea89872b5ad4315ea2aca5253b0e4fa9e96c6c5854e5f93a459369593f1d) (br 148 (k 7 17 0x4ad5546d3730d234e4b3bb982a5a1e9f93a4598e196869b9814d52330d375150f9595d554a75b63a2363091696a8c96a849327c9d9e9fca189fd1d234e41ac6d359ea9e9b9518783322cc78e93b4d53d30d3743d1d95a3461a3a5a8c340d4943d052d5355567b2726abf27a87a063393eaeaaa4990f49e924fe6a43d5727c9da7a569b) (br 163 (k 7 16 0x12707695a7ab6a4f114fc274fe2a88d4f4f4a73ec1baaa7da8c9d88a7e5fcb45454f40cc74b54388a561d50ea7a865c9865995469aa8a99fcd493d15394dcb08a94bea6aaabe5f93e638a3938872ccc158d374e66a2aa7f2a41d2348546cc31f6564acc35767f1d27e49d1d4de7aa797f0f) (br 158 (br 150 (k 5 11 0x22d0e7f5b48d58c95b1ca75650554e724eaa2b1a8695c8ccb8ea95a8693c6d09) (k 7 16 0x2c241987232755d4d51b54c438834f9369ba1e93e052b23653a9e8793a4d1355763663d543fdac26d3b2a5574d6369790e9b98eb5c242fc9f95ada9aac6055cacad6b5fd454bd3f50d0e548509532b27d8e27e1e27d4f1124629c7555545a99364e8a928d0927e565552728cc755d0952e6a31ca712c9f2156319c4da74b330e7f1d)) (k 7 18 0x554452b166619475526d276b5815ad3f40c9d2573750d0f24e9caa68d86ec0aaa9198e4fa6a25e9d9531b21e9caa6c3ac2b1aae499463393a43c8e9248e6f051634e5358d98e81a229584da4cb328c831d54349cc3959f653c456d51565aaa6f2d))))) (br 148 (br 73 (k 7 17 0x4852b30c8d51ac64f966539fa5b98e4d9824ad3a5ade51b21e8127c9555c8d29d461f4a7639664d93a22c654d4c331c9b4c90630d6a2347d274b54ed835d09ec852f9391d235371d48b48d6e60aa25a88b2d52120d234de6afb) (br 83 (k 7 18 0x469f6619674753cfb3a8fe4da9eaea72ad9169f9671b207214c5371872311b59891a973d8197e215869f137a4a06a3a4e46a464f94b22c8526ca14dc2d67e90a068d2da9f49e7b0f0adcf53958d473f545428dea59868d936638b9dad371bc7730cc19f88d9dd5f22c9b534c74fcbf516bb1d) (k 7 24 0x1363acf4955356d8793eb74c4fd50d1b20c87c9d2121d1d2bb2b4dd5751c50e3a3c91a4fa62a783fd748b21d234c54327d2b8289f1fd4f42a64215435567a90a6e5ba9a8892a2a8ea9892752d1b4bd8351d438ebec50d5149d067ea469f92a46881a869ba4e8b17c4b16499254a1414fd5b92b4dc994fd0eb5))) (br 83 (br 158 (br 79 (k 7 16 0x1c51d19d2d444b74c47721c8ea1288a5a3ba8e61aca7546c2a64688a8e8da4e43c14a38490b4c79fa0a1f4f249cd55510515d0946d0f549163e90e4d8b3a9682c8c9330e4e40c8b4150946c1de4243a62a4a127952d559aa142a6b9a164682a228da129d0d282a36a896e3fa12b3) (br 135 (k 5 9 0x91c0d5f4fd4d4846e98a7eaa89ca154590a6f65425110ed0a4da3637a9606ca922e7e51a0b1d) (k 7 19 0x61c0c9321c4b5249b4fc9d2a53554cc39aa8ea7a5aa49669faba91aab5321d4765d6d5249b49cb34fe72b8ac654c6c45c8428f532351b5750530e5a90c449fc2428a54c8d3727485554c752ea650e4e3f966275635b42a93a3798e3b90a3e91a4099d1b90891a635f49c7751c7350c432cc509662890a37d54c310e37942c3a8e59987459f8c74fd5350d31445954255919c4b28c03a869ba97555866b1d))) (k 7 21 0x7ead6c391aa7af2acae65f98f2d286b59faacce54d515374c53f272aeabeaa8fe7ea8a8d8c1938fb625619a8759898e5ae7f1d15149d3f9aa962fe5aa2a9e29c4498c0c4d4852a4b32745f4fe3a4fa9263a4e98c849ba0698a9290a7f0f)) (k 7 26 0x98a9e3cadc5e339269dc3d2d12cb6a7d214ac832156b55d3751c8749c43a6e25a3687aae3393ea38ee9594282c754b15549a86518e645aba9fa468da5aa390616893d2d2f22d6d0b53e1d57e4090e10e40c85434bd3f1a54942beca889f2a2a4c3c8746e5e4da6242ada96abe2eea9a96c0d0c9f546569b89f9fc372dcbf27d6d8ec2498aa688a464689fa0a88c3d715b942a39234392621cb74de12b5)))))))) (br 98 (br 97 (br 84 (k 6 13 0xa68ae4994e3c8a6cad3f29d47404893acd4513f6468d8ae26a8a808ba95a4ea38fa29caf7eac4495234265657aaeb194f05) (br 144 (k 6 14 0x234c6ada5a8c96e51d03b3d34a6add37468ba429124ad3d4dd5551652af09fa4e80a6a37a6e8d24e80a6ea4a7f2948aaaa726a92ade53a522fa46b28d6a3504b9) (k 7 18 0x8d9b8ee96a463297a12af1d49b89ba4e7f1bd8353d6f59e56a68754896246a8c495195348d4b421cd549534ee408565791e33d8d315550948a0aa751c0fe8324cb14794e27eb14b54d24d351031ad4e498e6418fe93a34adcac632ba9689aa1a927ea7e95aae2aa1f9fa588e2349fd570cc4faf91e368c71b42522b3))) (br 88 (br 135 (k 5 8 0x13d4dd3b2cd274a494a5eaaa3691cfc97c15299ba028ca4f2b094a9e7aa296aa7a3303) (br 89 (k 6 17 0x3ed2726a08d9aa5242cfcaacb52753a45513f46f51494cac94a0296bec7316d4f489fa82a822b91e41a569dc6c4b5531fd3f9daa29593b8da82b889a82a0309) (br 129 (k 6 13 0xa914e3690263cf48d8ca4e7d1bc814dc591348d2565219d374a5277e8a720e5a9102bc8d299b9296393693cac26f3d5854e4194747) (br 84 (k 6 12 0x4fd0924e7a3ea4e91232918ea9ea3693cad6d2ae9d95e9fa4e8dc054714e9ba56a0bf491a5693aa2a395f05) (br 81 (k 0 0 0x0) (br 99 (k 7 21 0x355a8e69391a9e8ea48a87294045ccb56b48c6100d488e6fb2534153c56d26a1a467ea9cae912b2a6a3691a9e96e2f87e21d3b49c8d164954884f67e39a451f49d23235f6a293fa791f49d2d53c648f95e5b83f90e57906aaa76a98d72d4f55b5c47d48896c7d3d4bd264b53d47c5b53c2424d095256b2dd2d1fd4f29e4705) (k 6 13 0x42458e3e5aa129146d0554d2725ab6a0a5ca4e9bd548d27f47076b3a0a42a4e8c8e69b90e9bab2aaca46d235354156a9191f4b47584a9f2b))))))) (br 89 (k 6 17 0x4a6420d24691325465272ee2cca53b2922ac161ea9a7494d355f40d5b46a76498c27d9fa93afeaaa0214e9da529bafe81a4e30a35719080914e3f9268d18d434ed6187a4509) (br 144 (k 6 16 0x6d2eb2343c931cd5b23e9a29e065798e4392a8d5c4080a454e39a049546976aaa8a2ea5e5798f2928b41) (k 7 20 0x414752d529534fd4f49d43d272342255e4d9e4651447112ab9828d23a94d26c951d53557d1aac9372f16d3548d7f57d2750d3752c8f9486e2052d2547b49c4892aa18ea3da4f2913b0510f48c7f489363da0a8d5380ba7750c7549d3d34ca494a1e3aabead8da4aa344c48926c7529e1f055a8b5244af2761303505010aec645d4be523aa8280a122ecb58291ac7))))) (br 90 (br 97 (k 6 19 0x1372dc6355ca120c6749c2d1647d5b48d2654724c10a931849147accfd07ea1291a44851f5111b4992854f1fa57a524ccac8d4592620d52a3ac493aba3e8a12a49924c8d9595e948af59a8f01) (br 89 (k 0 0 0x0) (br 88 (br 126 (br 84 (k 5 13 0x51d3f24d534ae369ba073d31c24f1b9aa468198f1f2dcbb0ea9d98eb6976aea5719) (k 7 19 0x2254f23c9b50c4b554bb54cb749c91a871f465394fc73114914150e94a6e9392651d1f53d4b0a32928f0548d394dc9bc65274aa832b1370dc851f43153e3e93a569492b9a90691b1215d94a6a47a9f1f2b25daa6a7a73194aa0aa0c0c95a8660d6550d515654f17eb3a5681ce47548c284832ec7b24ee2ae91b3d067539064aa4eaca47358faaa4a4a125469174832148d564a78ca82c7)) (br 154 (br 84 (k 5 11 0x27a46c8ca740480c9d6d5741d49b55d5d9ec6480c7c21a571b0a72fe228d94637a6f47) (k 7 23 0x252874dc8f49c9327288a5e9590ea9a1291a4e3a906828994fcdac48a7a3977030878188e218ce42a76398de45a3e93a4657526829092fc851d447368ba41893a46808da55414854654e2968494e57922553e919224411f49ec1441c451ac72228c9364196e5557340d4356d3f88a328d9162c9558d5f49b29cb736a4e91821e565529c5da6cfb4dcfa0aa43ca547415511b5951f51146a1295)) (k 6 14 0x16e91a746f304a74256b60e1e84a46a9a9e4389b49e568b1294693a4d9765ba12955b49ea8e27b275a51151e56b6aba8daa55108d9ea525ba0293ab6c7))) (br 128 (k 3 4 0x13d5750943c9d) (br 148 (k 7 21 0x4e4b192a9ca5ea0b2a98ada82a1e1dc7326d1a22ceaa2aaa509324dc8d4dc8921c5d1d47b48a82aaa6250d2ab6c954b12afd2973d4e891ae2aaafe9ba4e914e5050c49fa4e9bc3d415389b20a9a9faad93238a548f5dc0c15f359ea827e91a9ca0a50a5ec7) (k 7 28 0x29c4494248aeec48d218aba57a12a9a22a089697844c14313f5094ec0d55818aa84aa69186e478ba7ea823d8daaa8c6c4a7697a7298a4e82cd487a4c592649519cc714d549269daba3494140ca94ed324a89ec648f2656d2555d0915ce7a4ca9a9d92b119a9fa4f511594612849d43c54942ad92b0319d3b1cc50b1e0abb)))))) (br 126 (br 97 (k 7 16 0x5242081f55957e6a989d636a28794c54582a328e982a722d2250a8a5f95e2ca32104af515194a656aaa8e8e849d22a3aa657a0a9596f3d4755211aa723c5f544471bc572dd1d4aca159ac5211578da8eb9) (br 91 (k 6 13 0x24692a9e9da7491514954651d22c4a93ab88b34aa2ca9514c78ca6a5da828293f8eac4495354867ab9) (br 88 (br 160 (k 6 18 0x10e93cf5374e4b8ca4a9585434ec58c5b22d534fab2439673d9a93aafa9e13f4758c8722cb356d5f546569da529fc6c4e84393abc8a72b58d6d4de8e9fae24596618e4fac72b26d4394aab1d) (br 83 (k 7 16 0x2471f24c14d1aca9269549d3d27c48c938fa0aaab1c8eacd1913e012a8a7e32aaa7211a42acc9f26e3aa3cfc9bce5692051926d3d5454527c25545acae23e85fd3c874dd439a9d63e179a5aeaa8a8aae885a3c7d3f4dd35948acce49f51d3593845a7c8d59d39146a2a1d3711a9eae69faa293a6e9aca6464e5371660b03) (br 167 (k 7 16 0x4fcf55718e95ac2a191a51952aba6f0524440d2358d571bd3b4a5433395227d2b4a5432a53566d632fd3ba3a064fa7a9d9f43350c732fca1234a963c7cb32565da72b8aa6aa85152abacad552a53d54d65235392ed8f1913e549671b) (br 174 (k 7 24 0x874dd056151d26cc74648da7610f5150d4520c46cee3e8289f87ac727f3720d054d53b26d1b94a549fafa76d2af6c786ac4aeeaba86bcac2c8a964d98252e5254a6e2eeb3d8d8f6bd5b50d615a45b55d912d22a86ab3b16c8893afaaea1a1c81cdd299a83094c9b5e58552d294dd2a12a51a971f2573727d3f56c4aca4a98e845a872b82849a7d8f54d5b5cd574ed3f50c9d86a4dae68ea52952a6367d) (k 5 11 0xfeadaa72759d0558cc74744ab121faca63a771f55537))))) (k 7 17 0xbf204fa458b1c8d214fcbf53a8b3d24d1d1234847f474a33e8a2bb4649da5645b7a9892251a3b255654548c3e97e5da774f49c8b126a79a93b1f24aa4a9e9aa323784fe3a348caa2c9444d054915751d6d92a328ea769fa969d49c63a2e5222c49a4a8d5c49d24b1d2fd4b8f90520440a551b474b324d4ec10932544555d034954f26e3e25691a067d26ca131c7f5dc94951448d46c8b49e0ab9)))) (br 130 (br 97 (k 7 21 0x24ea91c4591dc672850329c9f264c118c1fd622cca4a6a5aaea369ea962da7c8f1bd5f5351d22d3d50d6649d4623d5e1ac8b50932a0cd56550d5154d6353d4d17c6f2bc21aa6b19dc55575522a5514b4b32bd6e49cb75ac8f19d5358a0624e9bcd5032c4992865211b48e02ada228ea6ea94a54e8d) (br 91 (k 7 17 0x2470131c43d2f48d412cd590735391684c0d5d9e941809329d112954749ca1e84884a1e9bc0c932cc65265435553a8081561f0331d1a8eac492a62432c49b57d6b4b52352d092069ba76bfa5a59abeb5a96a0d253a9aa026392ab9) (br 88 (br 70 (k 7 16 0x94a7aa7cd453a830119d234dd0f05cd0c9d6068e479164f5434a52729d6b26d4f8794f91c0c2a68e32a7b1d1472cc672549a548fea7ab64987d54972c093ab09673d2852321c9553d1e2074794cac49e3a9aaba438ce4752322d3d49d414e656c7) (br 78 (k 6 14 0x15150ca8cdd0121d472649f13781a0200259b023faab419592b27017a4e40a2d2324d4f2552995a6e933d9ba86a39661ba9e13f5d88a364f64611f2b8e91d46d230dd322fd16127410de4ea9) (k 7 16 0x4a53d40d3946d0920d0f27c6d4754724684a362d92959a3a48d8e7f81aa696a6ea1a72c098e95a3a4acc740d35a0ab694850b1c8f40d0f20ca326537b5c9c4de4693a3a8da560733ecf4a0c751ea92568d97684aa29ba4631d2b2ed6d48ca397645a729ba132d2e49194748e5687a867d3f92d1f53531d2b9391143d1b555434ad274d87d26c8b5b4a748d2746c8f548a1cad27594a926e3a95))) (k 7 29 0x20663a56a79168d4752d49c2cd2b4b64a54c9a9bc4da2c6146c0491a0694a3a59a9e3fa1ea6abaa892aa72ec53a750902d9391a49a46262a0a9a9ea469aa972b524af1f457b1d458092324d1d23d4e48c93515094ed1d4ac8926cc74d576a904ea76a3a5b2748e56b996651ab245a06aaaae97a7691a741752d611bd0953d534b55d9e936b6a6aa49766392ab9)))) (k 7 20 0xb121c754a4952ec24a8d2dc6520d3d4f8af2cd370eaafa620b4751967aad8774cadc832549b548479d49960d2951caf19c9ea3233a7c951068726d633f47c92a4d6354cbb48d5284a3243aaa4aa7a94936a1abe9b942127548812a50a4dd0509116a093684d555d2129558cac234951f4c64c87e43a52aa93721)))))))

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState 117 238 (0x80300000000000000000000000000000, 0x243d4c0000000000000000000000000) :=
  (br 109 p1_0 (br 104 p1_1 p1_2))

set_option maxHeartbeats 0 in
private theorem p2_0 : ClosedState 117 238 (0x80304000400000000000000000000000, 0x2438480000000000000000000000000) :=
  (br 128 (br 142 (br 154 (k 6 13 0x1575d54e459364c94a5196eaa92b610fe638fbaa8a95298253d2c31aaa6092a3f98695cb4a9cfc2aec12fcd931c9722d1f39ac691a5b33) (br 149 (k 6 14 0x25a9752d311c47da8caca7c9326cbf4fc4d91b094dcc654b2a938a99fa629495999a1450c8d84b0e9fa66caa6294a5450d3348cb34fe9aa5) (br 159 (k 7 23 0x1231cc91d9d0b254a512aacaaad3cdd8920c56963ab1f4a554c53a191ac2aaa3b942369b2b995e2e65684a9527ccb6946d4c8ca54de449d8727cb7569671bb5cd3154ecb43539325670a32d43284ab2cd5f143695592cd2942942d5ae661d8566d735a6caa79e853d94a11b463265734f55b1966e52dac548aca152d13e651deca5cd5b234774a94a9bc2459b5e85abe458bea19525294e3ba8e9ba4733) (br 109 (k 6 18 0x42ca92954e63d2d570395b56955d739ea5aa1c6d2f596ce39966cc902b4ab29797eb8b22bd92a96a3e52c24bfaae8592aa3a6e8fa869694f33) (k 7 16 0xa950d57254b70524aab2afa97272fd5527b759b92aa3adaada865852366d878daaa9892f4c6966a4bf5cd4b51cc1614b5a86a393f554bd8d6564eb0ad65fabe4c87591a5eb75b51b31aee9b96661ae6aaad653aaf4351c61cc3aab0aa3adacac9e5a508da4cd54851c495234a942d3757d2726f2399d4d29))))) (br 154 (br 143 (k 7 20 0x15dc489a65aae97a9e55a46caac75141c3b92eab97e58e9eb6a47391965fa729ba9285c9d432c629e9bc8d0b4ed5b14697b26b2d8ea28386953c9758d654bd239c89593a8663197978d24691658ccca72dab9aca4faaeafa0ea192a57672aca1698a4f2906f2646b29ea29c9f699a86a5) (k 7 23 0x9b8e25ab0ca928c9526cc131c7f2dc4fa9cadce53b52c16f32a9a72abb4a5aac3334fc871439fa7643a6eab9668397e4b8a7db4bf5355d556662cd3d51c4fa8e978e63f94ea58775198259b0d575f96e51a6e6094e3e8ee4a9669ea5e83aaeb5116a8aa7334fe4e11660add312665aaa29fa9698a5251a9c6554e62927371acc320c9fd0e470b4b4cb2bcfb)) (br 150 (k 7 19 0x47c3e942aba5e5bd254b4ed3750d394f4db293554fc50d6d2fca7a8697aceaba8ea8942618c7534094eb5a8e569629cb1294a7a60aa35d8d854d8e9530c9327cc112aa1194a35b44fa14c584a6e296a18ee7f212c55463f650b2aa6756053f5849991d352b) (br 166 (k 7 21 0x4fcc54cca530ea5932bda7e60ca555163a4a7aaaa6e9c95ea3a964dd4f2667e608a95748d95a86a98bacfd3959d534ae46262fb97c3c9fabb070fe5297e1494e5714dd51ba9d4a92ea811fd9f2ad431947d20ca130ca955ca327e92a5236464cabb09) (br 158 (br 170 (k 4 9 0x26698b2a2ac6d5957d274a55d) (br 178 (k 6 17 0x50caea7eb885997e53a1575574a185b2a5a89ca16db1b2dd3757c2bea1a9663a92695656d4c5574e50aae9625aca4359b30b32c9f2dca152cd29ca9232c61b6b2aac8755656a61a629b98f23) (k 7 16 0x5ccb6d254b4ac97c0ada8b364c791923998aa95dc52f2e7955a5574e4a99f697a0f592bf0923695a4e978b6a7ea157451164a9364aa949292a6621c4d950d5f2bcb149d5dac92b2a4651645121612b50ab4c47f1a4ea549421d4552dd51284810b448d2b42aba269425b8aa69b8ada848cb75))) (br 145 (k 0 0 0x0) (br 170 (k 7 20 0x53d2f49d3741d6334af238a7ea5155594cd5d03abaace438a242cc75aaba1c8da54cdb4c8b332d7b4d8fe8597ec5ab6b38ee25e9eab9866856b1bb2ab3315c451a864da9699877214bf3144ce0eb1d64696c460b1aa5a5e85a66ab98731085a2cbf2bd5752c7f49c9f30cd251a96929c842eda579864f91653ad4c5104551a4c12c6bb29) (br 148 (k 7 16 0x2dd1f42d3346c10f0b3eb0298932ac90b5bad41a48346962399a4591fc8128d0b3051f46c30cc5816252a5ad9443d3353d2b4dd31595025bab218cb11c48d30cb75788d1f4a730d075950b4dd494c43d255595198ec5) (k 7 26 0x2cabeac25bced2b30d370c2608872dcc725ca95458a54d6a524ee4b8fe40ace1e91622b42329965197e56881549831b544b5b2a6e2a31f30d5350d3faccc5331a9212afaae9da665a8d24da87594c53f4a82bf0731d2a22b0a3b9a4d92c4b54dcbf2b559546ca5badb3962571))))))))) (br 98 (br 135 (br 132 (k 6 13 0x2cb314ad514dd895c57ea7a6257b129b8cb59d5395ab6a396634d1495a8e979965ba62aea7e3494e9bcf517) (k 7 22 0x28a066cabaa74ac6f204694fcaf28b892a40a985a471b53aae9bd95471032f2369fa8e3ba769ba9e9595291c5c0aefb53cf24d96240a5e348a2a9c693ed2f9ea9a9190b9da8e9baae9792e3e92631962af19c732dcbf07aa332eba2cc7332d4f9f81f6f6a2a7aaf1ccbf28c7dd3ccb48e5631258aae46abc8526cb753d238bca553)) (br 132 (k 7 16 0x4f5335255948d2d4fd175953140cb354d3f9eb1257c7d5330ca34fcb32fe5a52aa21a68a03eb254d1e8e97abe579365caba4f6b23492a52b1208532efaa5ad32f184331a49528e8a91a5b2b0a55253748cc30af28e3e9fa6661cad5326cb32de8b71) (br 152 (k 7 17 0x1294d53b53d535a52f515754fc1d4714d4694a58699c6c34c0c6f14ea690e389669bc5c1fca721d6b524a92bc838fa66a991f2cd4f8bd1d5d48c20d862d98e4b93643aba59a9a11cc31d5538ba66919532b) (br 84 (k 0 0 0x0) (br 148 (k 7 18 0x45d0b295511f661a66539962164629d8e0abb15e55951471574cb4f48531eaa2bcc75549b8ba0d3f166bda86a783394ec728d7b2c63e9995d83a7e2ad2e3890aabaaac3294b121d1f1ac8331caf2ce2f471455ec632354b28d5ea1a9e65a7a2a29fa9f5d0d35521434cf63663857c6d594ce2ea6a472b) (k 6 14 0x1971f147234ed035353f15f17266b2a7aab2bca72c63eb5a7ea6af24dd4f8b87583d1c9b05ccd4858d8692bd615262e81a9b5511fa8a0e8baea47eb2a6a46b09369ea672b)))))) (br 108 (br 142 (br 139 (k 5 13 0x1e4a74a4af51cee429862de6b376149aabe57a6f1f49c8d95f2b) (br 149 (k 4 13 0x17f1b5fd4d5152d4f55993a5ea1a66c32a49b) (k 7 18 0xa71335fa8e5194eb99323e8ee61d4c29cd456c4b46e66919860c34296ea2a9e7e9389f0aaacaaaa726c879acf4a5b5932aab3257a5eaba62a398693a369689920cab02ebd9e575bc93254a723691a42a9c7d13253aaec39f9579a84dadc1b55cc325c734e4bf49d4799d0c2b56e5491a38946618fab98ea428ca9e896d953949c995f82046d2648d53adc63214c39f852986a1a9e6b372671f))) (br 150 (k 7 20 0x12b41d434a94e5597e328ea93a666182ea0c7527d86a3a664ba86a6ababab52b0cac999ac456524ea48af2fd331fca7287474e66a2bcb12b4991f49595a631b18723514566ba9592e3a97ea1a4eba8546babaa92a7d1d234cd4315ea3a66a19632b14f394be6b1f11f4dd4946c3cac2accae6a5692eb5a4e83c5c127112ad2f48d5a38932a2902b7) (br 136 (br 154 (k 6 17 0x2bca31c4932d52f5348742cbf3093652ae2aaa162e9863997e4c9465aa0c529724697e750ea5292a5a9329f13e458de4183cae54354c9730d5d2948d2655e4d8b55fcacb7) (k 7 17 0x2cea3cacab5d53f4ed332fca72dc2054aaba3eb6a8e9da97292b497cfc9757d3b51c999592b939565b94e28f2b55d272dca794aa683d549fa66a3a52a7aba9db2a8baea13e4cafc811fca514349d4aaaaeac39591b4d214a7a06a9a3e97a6639ada57aa25b8ba3293eae96b3d)) (br 148 (br 139 (k 5 10 0x11a95534a52d69ea5a929ba6295aaf3527e99a92b749c85) (k 7 19 0x55421a6a3cc9d4f55cb7296922ab3349e0e146aba0e8626e7e9bc2ca74e5232bd470c32fd3329cb1aaa8e3e8c31dcfb4cca751e6a9ca9e9fc6c7da0c9f49d3757d572fca75654f1cd2350e6a9cad615e97a0e46a7a9f57d3752ca71fca8d1c7326aafa6e528fe41ab739aec7c4d8c69b94f4dd495b820d6ab29035d49d7f0f20ea3a96a18bf4c5814f48d8da66a6a1e9ba472b)) (k 7 17 0x1434fd534adad2b4ac8d24db3697a16a9a862a51f45d5f30d535aa575d1d54b1cd512b49553e1653b1e87a92aeab35515d57e3e9faab451458595eaea565748b53c5aabc91adca72361e16eb52be2f4d0215264629d532a58f52636a2abaa38652548520d6d8bd945aa5e939f653a2ea1aeac3675433ed4f51c9748d4d45d61576569f81d636bf3ed3729d2b53d5daa96f35))))) (br 88 (br 84 (k 4 7 0x8b2048d1f44e579f68b99581594a3) (br 90 (k 7 19 0x2856b4f46d1d5332a2ab94e8ba6693d642fc5549d2b26e6ab59f49960443984cb22cfb1d51149d3d2850f2a9065f9464c93e63d1143d2327d174ad0727e9593e91a2e87a1d3626aaeac615a0c919469f4dc5543e1729) (br 87 (k 7 14 0x5923afb2e4a730c9722c418ce4f94f0322d2b24c83195074a8d20ce6b0f4a722d1d27d0f4c9fcbf21e95a72a2888d0d174aca394a0e9b4f41f5f64e5071050f538479e9724d895ce44d0b44141d3d115068d) (br 81 (k 7 20 0x445551d49f53c8b0a68593e45a4e87a6e95a369ea5a8ea224082fc75492e4a79f4c32b52b3a8c336cad20cb332a0e7f49d494a4531f52d4d54f40d2346c874ad073eceaa28ca265669b08d91685a7a75264fb4ae3ab68fa8188a94aba0335d42d074451d9a8da8d) (br 96 (k 7 15 0x9199661966879fd2b1bc95a3a96b02b2aaa93166539844b3f91d85a4e569b683a5465123879678e8ca5995a959f683a6c6596632a0e8d11d43d2a5691a3281bc750347c6565a0e41d614b48d25aad22e9b2cd5555a1c0d59655a0e9f) (br 69 (br 70 (k 6 13 0x13d47d173ecc34ac836547d8edd4949598e906b28ea4c8a283a546d0aece50b4dd3d1b4b39493f8e90735) (br 77 (k 6 16 0x95a1e4f8df114752920d1d4b5274a53519d4f20e85a22b2ccd2b3a85247e43d54aa4ca8a81afc253551f62249d3f4b5354ce3a81a7240e1e8bb6c4cd3d8ea229aa52b3) (br 63 (k 6 17 0x55a84c31746914d4249aba61956248ba30d5b4527c81265651024ca564faab35102532ac831a4874dd0f1f54e6595a4fa56619d432e1e8f9263395a418fa3a94e6d896951063ea2e4990307) (k 7 17 0x96a9e94a2e9b9869ca467524c95204cbcacb30be9ea729ba3e9fc748eaa69198641a22a88b34ed6b30c8345d534ceaa3e9294b50347d0720e8a2468196641a0ea730e6a2cccb4a9321d5074fc9c8fa4e9987d20cbf26652871a5294f4814d47d1d49919c9eaac59a0cc324ebf28b1f8e93f0b)))) (br 150 (k 6 19 0x8751d5340d2b08756d548327d651073506640a3a2f9646912c8349c9b598ce5393e55a0e8fa54a18b68baa6938d69ba3e4fa568397eb190e419f616c83619d499) (k 7 18 0x5550b29d27265175b51f10695ccc299724689b350655b48d565395466a87aaa50819eba491845d4a95546c83545813a847e6aaaa7b394ac9b2840a9d50f2a90b20c7f21c99a293f29186959f68fa2e9a8871d52b3eec6998b33997eba93293af6b190eb2d552942c0eea695cf5398d8aa91adb14cab30c993393f1d)))))))) (br 133 (br 142 (br 143 (k 4 9 0x67a5a8ea1a4ea7425574d499) (br 154 (k 5 15 0x30d4b2cb379f94691a6ecaae693a96aacf5575149bd0ca91615568691ccc99) (br 159 (k 6 16 0xb31ccb32dc9f58d5345a46c5cf49930d573053316e54aee6d90633956aaa661239e982baac6ab52ca953aae61d0c15a4aa128b4cd294c5893056e4f6d6aba8737) (k 7 21 0x539465095260cdca2a1ea5ac6a1ab73d64419c8b46d55b2ad2ab9661474b6ad735a4c12cd0f55e6e39b225ae6293d9c28d573066eb1a3684dec52a12ba88b5d6aa608759baeab9a8e5ba96b1aaebcb4a8494254ab65ae8b6527d239e8a736d472ccbf4de860255566eb4a373352d5b50e6353)))) (br 148 (br 135 (k 6 12 0x132b31d4919464995d4fd6693a9d4b51adaabaa236ee6b59829f8fac9cdc29e5293ea35ce924cababd966bf) (k 7 15 0xe2529263ccd4a108b26c7755ca15454b4925571083947874cd519aa8b0749d7728d5155d3b52d45a49315253dae8b520ea3574932ac918ee4c9466da9ec641e7e83304ccac653aa2a58a76094f26cc352d3d55d072af279a84bafd074f4951fc9b29cb524cc1ae96627a558fa4a88e3fc1d4f2dc9b48cb34c67e9f)) (br 136 (k 6 12 0x2fd5aa3a933325c7f26d5b2c6a488d1ccb59ecd49aa7a849864988741c9f284851f4935acbd4d26a4d533a4a1f2712e5a9164f93d4d48b4bd435f95a939b71f) (br 131 (k 0 0 0x0) (br 154 (k 5 12 0x46d6a4ae1d2f30c5aa644cd75370775aaa661a7e59d1d4f50d23) (br 152 (k 7 18 0x28e91a86b4aa3034fd3b11b4fcb73892654ad2a8ad55321e81a3eafa46a9a67650b791a4e97a121071fa3aa29f94f36cb32fd3f879334512a4ba669ba7ebea8a9d829b2ab32fd2f4ed378796ea893e4cd74605454ccb593a86b9a9e27e4649ea6246938fb8da4abb4d33a9da92a88a8dad474fd5393a5e4f9865b946a39567129c951355124d6a13354d3f5a50a4a96b1bb2a6e16b2753e9aae93355) (k 6 14 0x1372f27cbf514a70833fa869728c8b5faaeb39b63a94e0a25f943472ac97afeabad69f544ad9ec7d374cc998aaba853d3cc3a294d54d3f9ba3f23))))))) (br 83 (br 143 (k 7 15 0x94cdd4f1424294a41c773489acf4778e95a32d3e7f0b5136b252a8694abe51e6a99a2220d334d63a51c9c117396156956499568ee3ca1298a22b4a36b1d9d439eaa294939ae843a469ba8729475339aa341e67aaca9ea486dc749f49d7d4c68aa8aba5aa6aa9) (br 148 (br 142 (k 6 15 0x98dcd1b51d274fd5b5c4db6154550cafa2d735c4972bca3304992dd1ba19f69b14362d874dd732dc559fcf4bf) (br 135 (k 5 14 0xb710e42966b72bc8525d1b348ae419265cca324d376549c24d36a797eaea7a9f0d242a9a8d) (k 7 18 0x4d4854b5491274cc791fd1111d16a8942c39bc5d314f54f50c30d4a98c6d4b545113aaba4cd540245f62551339065990e30d772cca3445073f8cb938aecd4b32153f2bc834696b4748c4d55d58d4783a96a7a6e08db196b3720d474d54f5ad4b49e2e91a7b3951416e9ac5e925f91a9e927304b724e0e2d646a2a629f))) (br 158 (br 154 (k 5 16 0x5a9531b48d875957328ca94dd4b27ee293ad2d2933acac2aac7507) (br 90 (k 3 4 0x274255d5c511) (br 136 (k 4 9 0x1fcaad0d739f96ea9c749f54533) (br 150 (k 1 0 0x165) (br 164 (k 0 0 0x0) (br 174 (k 0 0 0x0) (br 132 (k 5 16 0x5f4ba8f3652a4db1cccb302c3abe9cad33f26d374296e2168a4fc75514c503) (k 7 20 0x594b757d59515232a6a1b16ad95ea3dad1b30cb35cd699f8c2af8791249f49c363819fa149fde6ea9c84fcf3751314e58127e87a6743469333ed9543d875854b616beb4ae227f596656152d715a533549874cd3685286ca2cd432bcdb1fd6751d3749c566be4fb029396557d335c5975e4c3a1cfe8a27ecb2dd5327c9b57c4dd9455aac7507)))))))) (br 163 (k 7 21 0x30440d2e43906a4ae2752bc88d4408e2e4b6229ba1e2869f94c778e91d4fa0e7f13127d5a50ac684997391dd854cd3f8ea3681a0ea8aba8891d4cd5d5451b4e5079aa34b50397da8a9fa5aa8a7281a928896a21f1751663272669fa8a5aaa2aea9e83a36a4a6aa9) (k 7 13 0x16e46ab5392ca5bd566254c5d5141d4346c54e2e61906a8a36a1cb420c9caaa9335061215271fcc32355a9ac44c156aa6b09427d97e4d95208b5156e93cdd1b2b298952aad0cfb39943594a99a8566caa5cdd45615434d6724fcc34c51b614c74d6471d))))) (br 95 (k 0 0 0x0) (br 143 (br 63 (br 101 (k 6 15 0x286a8a97093890e94a3a41a86a321535116848de9f0faa949d472a2aea4e9902bacb47518e691d3d37) (br 85 (k 6 18 0x84a8a5f29483a0d175cc77425425c8e2458fa8babaa78eea891a97846a5e7d9a94b392a2aea5e9aa468190e9f26ab3a2eadc74ba90688a8a42aba528eead) (k 7 17 0x41a4d0750d2f5ac97006870754392e9792aad15a95aea4392e1aa64851c44cae53510eb2a2eb590aa922e318a954612919329e91643a9e9f0332992f4f54328d9b5948b35a3a4d4ee8bad65e48b4451d1c4b92148d1a4a94d51741abc27b4784a9e3ba6a38916afa4e4c8de43854a4c8719d8e3594324d5edb))) (k 7 20 0x3ed7520c791f7452953922d3d1d5330fb95a6eaf4cd3d978afb28ea5295651a724e53322d455953d2663a949960e68b9163aa0e369c4c11dd3d2d53f352b42bc9f4a8b2c25313ed515767a268f24e5374f52f28d2b8e8b29023ca54854dc97948ab2bca34f51d3ed374ce6a65a34419964695a15b454f477154b59898f4dd172366a4f5374c53345d358e94aa9)) (br 148 (k 7 14 0x45d355c5332dd453b9369990b5548d1d0e30f4ceba8e9658ba8a91a6b310cb9a89f5b8af48ccb4dd24469369a96a8ecf43a89732cc721cb5afac614b5d4cc8d43d4d2d523a8a8a4e6ef9327ca330ccb4c44baee9e91aa390f1b48d459acac51a569e8b9c5d5db290a468fa5296a9aa4737038b0d372ae6a4da7626b394dca12156546ac69793e5ba8b07) (k 7 18 0x8546a8ab3294992b4a104bab4a520d66559fd2f1119aa7650c1cb52a49b182a88b526d55474a995aae9792b2a5094e60ec748c9c8f36548ca9304774e459cd5731cc9b31e3a5aaba04a2a8baa4a72b31d4a4a6cb54d62e83a22b7))))))))))

set_option maxHeartbeats 0 in
private theorem p2_1 : ClosedState 117 238 (0x80304000000000000000000000000000, 0x2438480400000000000000000000000) :=
  (br 109 (br 99 (br 128 (k 6 14 0x1334d986499655397e95a5a578ee9ac752950569a1926bf94129c99548e23aa5acaaa23b8952a49129e6b1f) (br 83 (k 7 18 0x2a292ada9aa671151d394c52724e57b0c771a4ab27c42a346d5c5424a95249a6b1d264a4a4aa5a9e88c5c4296a499fb191063e8eea0a4e4fa8e57a724f51124c9f1dd424cca42892aae932a296a948a3a64794e529695114d499c748a264b52848cca511474b71f) (br 73 (k 6 16 0x2328898299abe50a12b51acb9474af234a959c444b9a8a6a8c894c648751d575049f5aabe578a8a0c912d4994cd531f0c195a728e83ac5d254451d9993e54ace9b) (k 7 18 0x44656abaaa928a2a7a4e3aa668ba72a3ad51d12b8e8eea7a2240a849f143508d69595e819323d9431ad2f1ed525c93e28499254774ad7319d0629851d32b52bc7924488a3a4695e48a848baba4aa8246932ad0b24195a4896aa92069f44c7d4d)))) (br 96 (br 88 (k 7 18 0x302a08ea5ac7d0b5550f474c30ea9da524da5a7e9d48d5452d26cfd40d0b27cb54ecc333a1f5706b27555224952bcfe878ea5a97e4fd1c95a1e255652a5413f5355551d2348f9d51e5a875274b54a57f3708e4d966519414f96a4a91a61c9c43d6646a3e3a9494cc8d5553b47d1e0755e9396b17) (br 148 (k 7 18 0x8baccbf27cab0af984354da869b8ee2adfa6193e16b572fd3761616086899a90f27d1f939a4a310f3ba864d893598ce175565f895b0c8b4fa044d50b4e4fd9ba3d463fa2e9396a5593e27c5542d194752745e3e47d1795839a18d61c50b27d7e75) (k 7 16 0x23a549423a939474a1545551d51e9313ea291e498fe2aa5627d1a5aa725c47522d375052549c1097f434cd178e83ba8c37a7c4fafd332d4ab08d9ca3a999529ba3e6b1f43c4c527a08ea4a82551e5f8eb374649f4c484c7e3aa49472cd1d9a96b0b0b9d3d452fd338f91f13e85957714b4ba4a91aa68eaaac253517e95a6e45a87330ea95a5aa195ec38e9558da1f01))) (br 74 (k 0 0 0x0) (br 95 (br 88 (br 87 (k 5 14 0x3ebf4895a9323e94a94c64474451d47c9b2a44663e88c0d011330f) (br 84 (k 4 13 0x5725c9f49ca71ed5d46d1f4ac8fc04fd474ab) (br 78 (k 4 10 0x8b1f47588a1e41d546524ea5264b5594fd) (br 90 (k 5 16 0x53c0d2f5452743d2b1cc9f4ec832649726d290914ed5f9ea4ea1a668fa571124efd) (k 7 16 0xfc895389e2c90237a7619d563d966552648cbf56513e278fa409063296636a069b0f611961cb5032930b43ca1c75111fa6126cea418969369caae87a3a75224a546cfd948754ca5c1d47d4054e87a764f91e4b9355551120688a92a8a7200e8f1cd5140d119a92d4450f5c6aa7511ea4aaa511233b23e818ce47aaa99a7639aacaa4dd2726529505554d53342dfa2ab115952d2330323c81c3d368b))))) (br 128 (k 6 14 0x23a5287a94851848b2b491a4a3e4cc2c42d3a48a5a579329b1338faa294a17350a2a25029a94552a9a5791f4c93a4b94ea9) (br 78 (br 82 (k 6 15 0xa0b2a3ba0699c7d5329d2726c99bf4aac2d4d43c958e2af9024da8693899d24891c4998595e8fca491) (k 7 20 0x49d0b4ccaba9696abaaaa2287a4eb2a165993e99ca45327c6d1dd4f3491e45972488aa389564d9fa31a66752a427ca719cab18cd2208aaca8e24d8415d4911547d4c4eaa6aba50d1127d0f26e4a54a044963e84a1e0b2b5195251b50f204e24bc6940d3ea992f4c5fa49d115b5852531f214fd85895c955299)) (br 83 (k 7 16 0x43c44ab24545504aa41a2c3925caf264fd077a4a062d9324754321d5340cad5790b4651d47d4324e814893ea50299568b27c8326c850e4ea4c95e52ae421641a663b9a652a9a9a48a062b4914949f4ce22214af40c532e49f0ea9126d4352ad449682a6a3ab295e5aa6aa9) (br 133 (k 7 14 0x469393eaca8a43a6240a2c43a448fa828dae244a2248a6431a650699a4e9ba3ea395a48898a6a4fa5f035451f151a1a06a9a6693c44eab510f49e069490a1f49151d4521c97c254147e92a513e4d932a189aa655f536628494ab911f8ea9a9aaa24254a4b90f4d51f2153214a8ea1c8b25d12a9) (k 6 19 0x4744d506578f256a3a48a949f1354195e999168193e990ce812ca48a6a5688749e3a45aa43b87734ac645a668dada169fa995447d2bc3f5194ccee93a9457a6d6a8e9025593f29)))))) (br 83 (br 87 (k 5 12 0x54435235552366740d374768e94a3280a953d202a114a4ca023da62ad) (k 7 18 0xea34a4b29505114045919c991fd194d48d20688a5a34942409064ca3210517273192251d3a855a2ac4a7a32498691fd094651d205271e4833ba943a9192868ccb51d24d1158885a367540511465324090a2155a29280a9f1b27d2720537475195286d4448d50a444523281a02a4a528e9268888e87a3ba4f0b4e48d508fe9288542d7242d272351b4455aa3)) (br 128 (k 6 11 0x25caf22ca3a1a6b1d479165894259a864de5298a5f0b5445894a56966294a12bca353cada1a571b) (br 88 (k 7 16 0x149444475445f4a48940c991d636338727ea329ca5a939268ba560926515551285669722ca30754649940d1120d2e8ba3a3384892f03555494b49328c8d9ba3c12295c65175244551c8d2866e8da86af) (k 7 21 0x1fcb31ac8f073224af3b8d6afcac8f4e55753c9f4752750cb3528af5152f46c8b594834e55750c41acc95a7d275aca4b92b4529729895a46d4f4653f598238fe8e8be59a5cad28c6ba18ce93855e3a49ab4995252f4a4a12ccb925d875452751e6f0b)))))))) (br 99 (br 98 (k 7 27 0x10754d434eccb405234642ba8ba4ab5c7cfb50c814ccbf29e5254a824c54f4b569525512fca74c57b53f124a56952d5b5256b2fe5eacacaa1887a0c7c96c0d332ce8e3ecb3aaa0e040d75434be529aaa25a9531f80aad0908f99d2f50c7b175258ca824490a24b1f535332cd03a3a6284a468396e8d2452b) (br 128 (br 143 (k 5 14 0x49c4a5353f953731532325293282aea669ca92948914c93e54ad4bf29d2d1a4c1204959aaac55) (k 7 21 0x4528a4292a9fa825f96b2916b3505fa629798ea69a94e7d8fe152bcb2cfb55e46579262d75f61c96bed4325d631363fade50ac72324d2f25aaba6a9fa87335b81d1dcb7254a9a19364a9325ba5a548eea0cfcaf51c934bd334d5569595713d50d4bb3c9d5b51d714bd3324caf15f2b4d5871d1324a855e46a095f435b5474f533554ad92a57a865994e3bcfca1aad2b8ea925ac255d)) (br 143 (br 79 (br 73 (k 6 14 0x60d748525c75204a9282b9464a9228c6a592e3e9166b48c5a92a50a3a44902468e24295283152cb01746972409225096a608f6524592d5352e5077e952a7) (k 7 19 0x2a475334b92b4b5a643f52953e0ea38f3731ec8b19ccb25e7d82965a532326a4c92a5095b039e9f695a8a92a5a94aa2ae881334999aa4e88a822bc69336e61fa8d49c7933491214952b4a1819824753d22cfd4a4c1264fb4d55191a24b520e25b5d4f567445412b7350f74749ca9236e622507b19962f3411e41eee6c388e5f8e641957358189493256a327b2351d59c12d02a8a629cb2e46a7)) (k 7 16 0x142932247b0fa8bca5094d5573490a38ad49910aa903aa76933b9f65948d5ad411ecb5538a0a5e29ad485235122caa12548925ea08e2b5418892d5525fd1c1067dd8d474b66a4c8fa5097e4a94e9119c75164714256a608fe429228c94f1c491464c14f5094694298ce496899444fe98a324a91a4b5fa9cab459c93504532febe54a4a8ca8aa193d464871d4992fc7d224a73066a4aa531d)) (br 83 (br 79 (k 7 16 0x48c7b282a6ab4a12e5094b4b5445070ea8196ab9a5b272334b56c8b2353958d31a78b1c44c12d49b60d194767e16d1d45d1964d1152c7b9387b9199649ca4a90b6429035252d495512fcce3d87b54996499fb47) (br 101 (k 0 0 0x0) (br 84 (k 0 0 0x0) (br 76 (k 6 17 0x5aca3b346d61913114252308b1d1ed31206a2a3a888ee57ab5072464495e8395a8d254554ad8ba46fd4649b) (br 73 (k 5 10 0x7ea129ca968ea335b59c8ec8c26c8d204a199c1c7b) (br 70 (k 6 19 0xf28ba0e59266ab9e8eea7a2e8ca5283aa293c44a3c0c8ba9ab9224812329511d4954f5451149c6d4e50322f0a19d024aa0e48a84af0559150aae92aad) (k 7 16 0xd241cea9154445305293f424f174765288a84ad1faa5a9e9a96a4dca62e81a128c9222323aa45415449aaba4a922a3ad499a862256842a5a448f669444ad1dd354649b8eaac1661ae4e3bc750750ac67ea324d842a6cc358d1951cfd49d5a488a14aa6a81))))))) (br 86 (k 0 0 0x0) (br 148 (k 7 18 0xeaab51c5c60e919369f4d52b32cc3a1abe939965b8ee83a22919078b8c395a855d2fc9522e6590e3ba3a5f90a50b341dc5588aca57a320d311604fd50d394956d1f523514594655620e88a4a7548d195bad48ea7259a763b9969191911ca1304b3474af4d426cc15aa3a66a729f32e5626ab6c5d1927d3d57d3b4bc4fcad454e60e93) (k 5 10 0xafb2f5726c7f14cb722ea4a6aa8a5e92d6c9ca23072be9a8f65acad23))))))) (br 97 (br 129 (br 133 (k 7 16 0x1624dc8d84ab426545408da5aadf314d49f4c92e60aa259a8a4898a5ab0a58aaa167474fd574dcb92c52f28d839a94b270bf1fe7a35a4e9fa8e5994eb9933110ad28d5152d4527e4698916bf8a6a6a42a8aa8c8d31538155f9664b851b2a9ecd565214116a54fe9ab896a42ab5455466f19) (br 98 (k 7 23 0x16552dc4a6d8d9b5a55754eb69fa7a5a8eb353f456c755289713d4db1d3c46cfd535fd575be2e36a93254cc52535528da5c9355896a51c8c3bcbc9aa4692a92a6cb5274c4a6a6aad9029696a58966b7a7a99caca4aa6bf9fa98ac2aca5a42d549aa7e57a5a4296a58ae2ab9127e94b4716709) (br 108 (k 7 18 0x28cb99a947528aa4296a4cd671553f2146d2d64e58cacab23d6d45ca722e9157c8d4e4a361e6a42a8a13f355157f59cadce551334b1538a7658a6a958d091528eb3933485514b59b97e938a6d44855153595c644d62e8ca72aacc549) (k 7 17 0x12b2cc8f2b55f3f5231ac15b4f13e9395a409429ccf55191a8e29335294fd4962e4cd3d888792454521455224ad8ca9c0bdfaafa4e95aae4ca6e48ab2754fd45544994aca52d5274d6324acad29622a388b49d7f444b52bc8d3f5198bac463)))) (br 139 (br 98 (k 7 15 0x16a8ca929b94e489727524a84a629b935489064995e47a352b94a4e59d06a49fa998eaab20d2b5c5374cc754b91e27e93a5638a6f25489354ac975fd278ca12a520e4186ca34854a47b23c835391220e6c9068ca5c8923cab92e3da0e9aa3693a66915284665aa4a45620834952ea54c48595a042955e92a9f354dd333f519424854b4969fa9fac52216248a5b1b2be565aaccb7) (br 108 (br 142 (k 6 20 0x4fd294b41dc8ab9a32459333f2c5475052d5fd3322502534b25d48b1dd2d505479acdc6d20c4cd4aa595e5093f2b4c557) (k 7 25 0x49d3f40a9ea496e9cae2a55d4256d2a054a57c64b94c42ca4ea3a62b517213e41ca4910a6de5679cab694c654a95a624c53920cfb4ad475ad75634fc972d55d2bd6108eb755eb608f9fd8cb7296a725e9e086725cadea3a4e8d947a4916595479ba62998a395f1b1ac9f95cd4408a7a6e4faaf475866a998b9334a7226ca50cb485)) (br 153 (k 7 16 0x25a9a96eb34e48b4b5732052956dfa888c644840a4d2d2accd3046092e2da9cb19a89691c3316c77205615bc1d1d14e5acc425349575395956e9683290ab0d94a12cb2d2d6bf3725224cb92c4b39a935af825e925690a96abf1b4dc7b3fa4f2b) (br 88 (k 5 10 0x22241a5693a2c9c8caaa94a50982b3b18b64ba6e509fa958a7ea59359cc1285665a95f47) (br 148 (br 83 (k 7 16 0x11b4e52d2cc5926e9caaa9696ea58fea4a3a8ca4eb723c8d5fd5541c89264a14e5274b53e4fd3951d2d46d66cd05b49d194491e3f8a200d0a3e966126969d4692328549c7d40b0426f25284c13b8b2af) (k 7 17 0x9f157475669ba0e57a56aa90ac12647d20d06579f691adaafa32ada969b91e6696645a944adfa98a6e5ba32b507741d6e9596a46916a116e5567296aaea3a3a41abeb6888a5b35284b7838c141d8d5fd1d8c8a5ce5474d55525c50cb66e2bf1b2853995a4e89)) (k 6 14 0x4e54953c6d4b5315549f4452588a969fa726095e9ba0ea7a6296a933512e96aaa9aa9ab98a54093ea5bf44b5118d8a6988f727)))))) (br 89 (br 133 (k 7 23 0x23aa72ce7710a8c98a58a525acdc88c9c93d1cb74c44b93e55a3629c757b5dd876545d4cd73465712cb475354f4a49f545272d6224cd014749f49983351567e95a80abe1446346d33304b15ce4e9ba129885f98b014fd4f1949f2965349) (br 98 (k 5 14 0x5c67e9590a9149c3120d3f23d552c4a59487a558b1809194c48548c6cb8c24b5) (br 128 (k 5 10 0x1164892e4f996468a595aca116a5304ab9ac745554a54d6a4091b1b) (br 88 (k 6 15 0x12e609225593335194ad294498633d4b547516be40a525593252c7496aa24193294ae29595a52c64a1019653354b942489565694b11) (k 7 18 0x2652b23d071b4651d27cb74dcb2a929ea2246a6e84a3aa295f3f95a20d1e24b1d5bcccab50c77545559f83194942968539393249d6e5785091a9a91e4ba0cb957c992049a94a40a4e3b932918d855a349927cb78498209e8eecd9f91e8d514810eec15c4b708aa500b352663a10a8eaa29ca35454b4a5204c126632a7))))) (br 98 (k 0 0 0x0) (br 79 (br 149 (k 7 20 0x938c9dd471130748d1d0a34be8e448d641a946d2d49932ea29f94d93a5a4281e4ce41ab2a0c9d632bc8b4b53f4a63a9185165248a5a8ea6a772247117ccb1ac838c9420fad2a5a9e90b1160d714e60ed9424b0aea9a95e4694ab8a9a5060e5aaba94a1301) (br 159 (br 133 (k 6 15 0x3aaca6748cad3f5a352c571bd554c4142cd9e98298a92a720d2f2222d4c116a53907632ae525c66aaaa4f07) (k 7 27 0x14f444a522cab20c4d6329cc1d2748cb1bec16d6326b292ad4d4b48549e2211e418ae4492293a5abaa73074d47f32e329889eadc858ea46d9046c9549284a566912aaa5a48a4e5690a1fcb7514ab4d499294c12b5318e9fa2149aa52a887679234491f46f0ad6b215392248323db2a52ac754b48ea649124ac12b63249d2d555654d54783a9d09)) (k 7 17 0xc15c4ab48caf1573d4c563494fb27a5a99a4694a93a9249c454d4a414b2f2d5b29e95e96c6455d191a4ea3c9726c9162ca925291288c9d4f575634652922d7e6092627acd2e4c151d4f0b0099824696a4cc04a74a55b3ee4e49e224995e96a3307))) (k 7 22 0x96ac6ceb7a6694b2e8353d875247128c6f49c6b57c94a3292a7a99a1256972a4cdc7b26e93962cb1714d539405454b5093f60e8c8fe8e9622b932af86ca5256c6509525079babca28338ee9bb6501425322d5228ca4e2a88e1d55a5c9fa23a939550111d192654544562bf031a25271645511d6a578ae3a902232838eed9529fa469722d4fd1c4af465264dca13f48d20d6297)))))) (br 101 (br 91 (br 84 (k 5 11 0x13143c554950150509af91a49df653a9a5886c9947f4653284a4b1d52495) (k 7 27 0x3341294be1f63505314053a508fe4a9191d5615446d53a8240a02329124cb3426b3d5fd530cd1632ac419b2954e4ab2a02b6a5aa0a75312549ed24a1919f63352f254fb49a129f1ccc504e99aaba4a50ca53942531252bb92966d4e98a129d9164a52a4a54219532115633f87a6a0935ac779490236a9c713ed09264b12853e4fd0980929404b11c495264a18eaccb5)) (br 88 (br 129 (br 136 (k 5 10 0x1950ff43a3afe4dcb5494bd0f14756d2a9e96acaa6b2b25b27) (k 7 19 0xce43a6e95a4f3d4e5450914595236aa29593e0634727d2b50ca3d3e6a22e8a0746d545352552b53e731f27ab2a824c89ea564aa8b59194c51f4a794e93cd40de8e95d043aa663f2d0539676355e7aa1a969f917632d5536553d52c7555e6a22e5a55d3726a759caa24183054eab9d495514654f93795a4e5ad5d4b49d2d4755c53523c9aa44694cc649eabf0f)) (br 84 (k 6 16 0x1579aa471f29c2ba4e9a94f014dc991548b254b547d4e4c93ea8b1abf90693a1e2d65719006ca2b18fa3586e6529c959a8372567e4fa571d) (br 89 (k 7 22 0x2ca3a7da552b27c8d404a3a0214c4b464a7305011851d43d1a4fa8ca10811fd0f525111cc9553a5a9393e3ec3292b1d3f493c651143a7695a448ea8aaa9fa80a5b3d546be4a91994a2287a561464e1acde9d811a93a36919ea72a8a0335514a125648a550e2551e1fd068b0912550f23d1aaaa5a990fb49cfe4f9329d) (br 79 (k 6 16 0x4d5274ed633f51922d2d3aa8a2e8964a8ca4e8fa4ca4ebf9f72327e9ad4c3f8deaba4e4e8ca88a3a87aa68ca8c9594e489f693) (k 7 27 0xff2d4a42aa8e49a86a493647c6d3949d23122b6a8aa19fa3e9164c94e4ee9ea3a4f1f4dc1b33f4895d9ca6e94933191f71d1293050ea2a3e87a6e26c9aa7294a8a8ca6e8748c731ed6a968af4ca4ea7a3a48ea696a22aca92a091a518feaaa7ea1a029e9424d97e919458c9558ea1caf53d291954a63250a82aaa7a8e97f3732e39a3e5fa86418feadc9d172b))))) (br 89 (k 6 20 0x11949cfd92a7495244a12aa991bd414d51d21c1e4595c4872859aa8a62969026093a4a8d24aa8a8e91e43896938be3bcfd493048504a9a5279fa74a1949194ca9c3ed0f93a56aeaa29ac0509) (k 7 20 0x4448f893c7d1d43c9126c8522db284a4a8c94e9908fc0d014f64eb6a124463249e52b29fa9d2a2458f284912928994e90f53aa451c8b94916378ee4aa8e93a3ab9a96a39a9529faa61d5534746b5cc93809f647e122322266a54c8d4e2ba29e6aa5a131f81b046ca7aa49fa9aa32458fd2a49d41ae6077465326090643cad495184d622a4a764ea32d93ed09a9850c7d0f1de06af)))) (br 95 (br 129 (br 88 (br 136 (k 4 8 0x12d25d4a5aa5e4ccad652b50f) (br 150 (k 6 13 0x2a275154c54e52b4d47d2644b94e9ba92b3a6aa0a6e8b5e46d57483196726288b1f595264fd95c7d33) (k 7 19 0x8345952a898a36a8a5691295916e48c299ade4ba4551304af2a52b49d379a8b1cd4ad5e5452bd6b09f21d16b5296731f0671cc971ad22a893e56a8aabaea3594e29cf4993f56d2cd45294ad9b96527d3b9c84ead57d5b4995d51f314fd9395d9594311ea794e9ea86a9b5a52a449d9169f2a7394ae6b1952541))) (br 85 (k 6 11 0x294612b48b26421d64ad8faaa52a7699a748fa329cb6447d41446ce84a6a1deee99c2c4d55556506c52b4a542cd94c6869c8ee9989aa82811de3e42d3ea7) (br 82 (k 7 18 0x505553f4a72a5391dd06478e69c95a4895eaf89f504995ac912bd4693925505274653a64d435ad4f1f54d3b43c546ba9d952bfa2293a6684ac68f9fa47d2f53d554dca39ac2c545534ec7592ade7ea9e97855e86c18ea9ba7637c9545b287749d4e8fa661be1615d4d488c695c947d25d2f29d534cd0b545275566a0b1d5e764dc950b4654525ca757e12c5) (k 7 13 0x21e95a5eb690f111369a90e93a8aa4a724d48749e32d94252549d5d4b551a0a327eaca9c89922cd949d392e4b59ac7c4bd1f98a9eb1aa6a5a7684a228cc2c47c8b2147326f4ebfaee4464e446d643aa6a7)))) (br 149 (br 79 (k 7 19 0x11f4251d43d2d3652722cc38869693a439528ea1e1b8f24d89d5a94a3c9827121cb12a52d3f47b474e692dcc13b2f4763e3d8d60b58fa3a17a1e2198d4f6c9624a60f6313d4d4b188afea7a62969fa8c8f64468e8ea4ab7d4c5750750547425271c4c18f894c653d41c8549cfd4e9522e285306021c49ac648b41c3dc9c85514815051d132a96ca8c4253a1b92e8c9fab3) (k 7 17 0x23335504b52648541d014253314697b06bbd155f4ce024893a8c9fb1f1098faa6b0a9a4ca4b1d2825692280a6684a3ab3444752deae9b2a785a9354f515553f49b4a4e6ada6eb184ec7c25e6b2d2b4d926d4513729444999989d418546baafa82aca3a4ea9f1f10c37abd494ccd954881264ad4750f465114ecc12a49d29566b1)) (br 89 (k 7 18 0x1291524ca122dc999330b43cb8c2519528994f9acab494b513e4c96a8d89bc64fd494af528654048324492a7c5514d8088254a1e49d22a5a4a748784528c8f4a61e9a8e3250f26f4654f13b4ce4a93a449da4aa2aae5ba6f0952a5a4296720d56c50a5314d2879329a8349824fa9e45a1f49949fa4d6322450120cc52ad1956545968b2d7d95264ab4a5198e830932655d5511149d2946f22e22b1) (br 41 (k 0 0 0x0) (br 154 (br 79 (k 7 20 0x42c448996ca828ea4a5296e35d8d27405071b2a48fa5395b5aa82928de3e94f1f52d2760d3b14f0712e4dc46a2494f22c65a41d16831111c56a45a3249cd68e8fa5351f244834654e929cc88acaa4a76a59028ea62489721dcd63c88ca3a38a4ea0a9481264ab4453d4498245a5a2d60206e5c8e6489d5b2a3) (k 6 16 0x5aa947d22cd92c4a7264b198b3b53d534cd49589466c9564c94e9149c3f54a4c9b2539634704bd6a4ca94b18f9b25395e98c04b71465b9325291f266669294f1d)) (k 5 14 0xb74943ba6ea690a5baa2b8a66451cc9149c7d5355343c9f92a02a2a955924eb1)))))) (br 98 (br 91 (k 7 23 0x18251c2cfb2d4972bd190a75a92a5c94aa99624b892cdc6d2554f2ca93234a59badab5ade29abe4daae9fa9f294ed274c4b7c8caaac50987c5c0ce525192e8480bca742d3a4aa4e7d9a53b28c9705953e4a60a52989463fa0253a868d2ca8093b94946a505e51ac50987a5ab3) (br 85 (br 128 (k 5 13 0x15e4994653a671f26cb54fd2303bcd5312049d8f90aa94251b04094ab09634959d2d8da6ab3) (br 170 (k 5 13 0xb529cb194ac298a7f1b1063a94aba9d56320c6326b333ba62a7c5d09098c5e9ea1a170313ab3) (k 7 24 0x771572d4a94966a99a121de0652d574ce2f1f15231a074316ab32065990a3aa6a5a962a711b3bace98a669fa16b0846a4b1f42559535415256756d61505255957f4ed35235314263e3fad63d9f77364c47e5ab0a130753d338ba8623ea1a9531204b51f485549350fe9a91a9893b1f295098183f8d25a9dd0b2c56747))) (br 58 (k 0 0 0x0) (br 89 (br 88 (k 6 15 0x6f80a1e41a7a32a329329c611cc690538ca023994ea49f6910918d8ca9b8dea8a1e41a5c45d273052b5ae32a3c0ca309595906119b28db17404734ccfb489472d) (k 7 16 0xc64a7da9e2f4251740c8f4ed0b0a3a1c8123d1792a32a29276508f1fcd29594685ca48d0349dc6556c8150e521742e8e69dcac6f2064a4ae128591e015271dc9d28d0942e3253a0c8d82991ea0d255b4dc7194a1295a6b0100ee695a4a7651cc7114ea9a774f4ad332364a26aa1a1e9f94d274ad0b8ca0229e479262b90e8c9532545c79254654ce1291)) (k 7 20 0x2e8f6631129fa363f94e830c44190f46d3f50d7b58e57297d922a99fa8cad65384991aa3ca53b524913f5538b92f84a547da12478125123ec9519534a0cad061dcfb4ae1e5051b80aa450d1f4bc8960d2b54d3b9290f8b87b53a8e47e13030fb41a6e4d92680aa661c7d2346154c9bbed074b49b9583328f2d26d494a44943e2e0ba8bc65493ed520c29593687a5e9581a7aa0946b1))))) (br 102 (br 91 (br 139 (k 7 20 0x4648b49c23477204952246325d3eaad3d1d4e452d39495412cb554d54949a47372c69badea498325554952961e93ad696a828ea72b32e69bc1c4e43ca7233a7f352754e968eaa4aca408166cb715b55d4b54950529204b51b5234d66e4dd2d1b5494a48183b6494a82ab95b4dd55568933653b55d539c91a595558ecccfb) (k 7 25 0x20e75525114653907613d1948d2b507406e65acfc9722c813989aa3a4ca9d2d42c6b9194649a7c5c93ecdabe559168ecfc9788926a0a76a4a4e9ca5a40a8aaa829549539270f4ed3950d4122d1d9495a0ad4994b1d99843a7e55c754f4a55d23b0f2329f859530ab4a9824694b1d5750f52602b3)) (br 68 (k 0 0 0x0) (br 85 (br 129 (k 6 14 0x4cc91a1656aaa8ba8e9690b99a9c3bae4872d499254814666a52881a095b1f2ce9288343a661115691a60a2d4753aab430e296a76aba2eaa89f8c95a49a16b3) (br 139 (k 7 18 0x232d93f42d4ad4fd4e9d9f6730ee23ec68e93a772455b204952b5418f9b27da4c9487f17d4114c812b63e7dc8c9495a9d8a646c1c495193f4a55393a48a7656acc9a9392b4fd8faaa0fd4b499444953a95a4891aa72049d8396733) (k 7 19 0x41a727eaaa839a491164631c48f5449911d2354e80a16aba0e96a4a9790b494a748c42cea7e8fa4a9224454e92ad4c12066a9f07f2d5254650ea7a663b91e475255449524a5288a5092a8d1dc553f494a3aa8a364ac6488a8f2d53aae11e488fe931170b2348f20c7f1bd474b52954622498ee60a9c9f9a89d244ad4e49f40692b3))) (k 7 17 0x1fc4596b0b4acad45d3323c1a5221a65285a7449899c75273f93a47aa2a4a369ca1e5ac041fd0b489fa4a8aa1dd1a3c93a479068c88394aa24dd394a5275248f80a9c56eae23325595551a67e40a4eaa92aa48fe51ca53a95a3a85a0223d6a17c8352473284a521cc10a48e66924cc194a028f1dd4e9f)))) (br 76 (k 0 0 0x0) (br 96 (br 91 (br 139 (k 7 19 0x955a9124e962468fe1dca1398c65792628493554774956652d272bcb5495f64fe6283a7d370d2b2b12a690232912598aa4692a58c3caca9e9aaaf391559bade93966aba7ea0a9a9c93992a631d0ee4aa629c9024d9665556526d57615274d63b33) (k 7 15 0x8cdcc94a3a8ca7635c8d632bc8398c83a3224c778e90eae96a5789348c24e169fa5a8ca9d1d4fa4b3509b9493e0ba692a8ca5892b292361e9689dc3d398ca8284843a84b12a69523450e67354963ab311a80a1e7da12a090929cb12bcfb8ea4aa9)) (br 85 (br 129 (k 6 15 0x50d0242aba9cb0a9296b4111e13e5c916989d54e4d96649cd4ba9c8aaa3a66a0a864e91a569524d966a4ac555) (br 84 (k 5 11 0x892c53141d4718ca352e2e599367d962a1a169fc749d11a4293b01) (k 7 19 0x11ea751d2f41c234b52c64631a0ea38895195f353ec474a121d418faaa7d936614749d215191faad2347f08ed2d314ed418f833aaafd2b519539dcb13ec23a2c9b498af3ec9b3191f1358f9627da729f2b6460aae3e0e40a3f352155f4753199c5d4309b1dc552d52545e5256a32464258ef3f4063a9a89d42d014d51a4d5551bca727562b3))) (br 58 (k 0 0 0x0) (br 89 (k 7 16 0x23c692d49528e931ac7f28c93c2d1d23b0100e3f8e681a6aa392634ac2208eea74ac1028f4ac9b27d471fc8d2d8052b6364791a949fc4b0fe9f4648b1ac40a9d2611d8d896ab91e3fa54814383527c8f1949d3490b45d2b1a54743e06b1) (k 6 17 0x8d4d8b25c91256a8eb9ac69d8d65aa4ca34fd5340c7e96a3d8ba30a3a469014651d12d7d9368ecad0f06749c5c0b6729da564693687c0d2a1f62e89a4d91e3f8f646a4d0354835a4ca32d53eb1))))) (k 6 17 0x81a16a5a7e36a4e91a365bcd50f2d485554ab535072dd174fa9e51a3693a6611a3ea7e3fa7e56a18da81c453908badd1f5453549c9b28c6d50ceaae8caaaa572d))))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 117 238 (0x80304000000000000000000000000000, 0x2438480000000000000000000000000) :=
  (br 94 p2_0 p2_1)

set_option maxHeartbeats 0 in
private theorem p3_0 : ClosedState 117 238 (0x80000300002000000000000000000000000, 0x248243a490000000000000000000000000) :=
  (br 108 (br 142 (br 138 (k 6 17 0x94a048b2652146a62ae8af46d5258d4a54b163a8da96d2c8b57c57d4c40d6d3b5bcdc9f2cc4f92e27d52a9a772b) (k 7 23 0x16e6991b3d4cd2f46d9fa8f3529642a32a9ce55d53404c94469ba5ea3608d25d1e44adcd12f4833ab4a53965429711b5472eb4b54c8b28d1a42b1abfa3623ebeb1b13594655d4cc977a8264cdb4adcd12a64a2b6b199a2bede429a77515b3d4cd5b97b3f46d3b1074725e6b3712e4292513e81669428c8655895e237355357a25dea54acc8da961bb3534c7d5e5535348b4ed255792eaea672b)) (br 149 (br 131 (k 7 14 0x7ad44d3294dd2f49bab65aa2a2e91298b145899a4496a4097a54d7c12f4d52652409a688834cc55a52f4d4ed6f445318acbc435513455d334834696a529294c4b52ccb92958a88a928f3d4bd574b52145cc5483204a54451aa48b52951b504bd549ba9f) (br 87 (k 7 19 0x3128b285250a5949ea54ab298a829aa9e479eb1557c5f59ca12d539544b1a68a89327f24ca927ca14688d2665a244d355d5f4c5354552d27cb16e8bc91b2d374a52a56f5ebec56cb50d66a698418fa8a9a64ba964a2af35535595053b164b359cb122d1b6ea5a3757b110285028f2251128d394682c8ee9c8f6d1cd49f285192c56a9291b6e8b35e9a70d) (br 71 (k 7 16 0x7d30afb9aad519284912a27da4e8da2b2522c7916a4c90252adeaea2a45bd4854b45a8f2cd0a5ad49120c8ba6a5a9290ac3ade236b65cad4991748522519204cd2466a036a5ad4854b6230d14a5299a448f3351648588962469ea22c794dc7f3d62a4d51196abe26a8c8fe9690a93d6c5a9ea5890293a2a46dbc88a6ab790b3386a5cc5) (br 79 (br 134 (k 6 16 0x11a44a8c496a2afa329c99c23cb40acd48b20cd325b3568c9358d872f47d20506a9abea79a688b031b) (k 7 18 0x2e66a978fa8cad5355bd4b28d2f25d235d54a4c9a7252143ca2abf8799395769916dd059a9471234b528c859aaf4c3aa2baaba2fa963e9325e94697a3646b349aa363e9a68caf2a89125191a5ecb400a4a8c952272675aa5e9a91a4292744515264b54d5ba8d897cd4a52a57a4d4bd5e51996bec4d51a4c96a59a3250952ae94a17c892ce2a4299af5)) (k 6 23 0x17c533145f3b962508e2689526997a86d1ca315d572cd2d4655b60c3754a599624097a5490a2f8bd3347512d462a4f67f29e16a58942b0beca5a89ba9cab72f4cd5f))))) (br 156 (br 134 (k 6 16 0x1268f2c51a55ad489344652148129ccd2cc4f9374cc932ada55392e57af5250af464532c696af9564292e074bd2d5512251b59a6641828d2255a6647a4aa8b453f464893354f35) (br 131 (k 7 25 0x205294ed334c549464a12f438869d1da55256d4ce9a4494213333d754733a97ae245d3e5258922022ace41aae69d954faea42a5334b5635834ce32dd081578c64790e2454635a348b6346d2cc972dd612e4891d58a4bc9f2e4a75ea8e509ba58cb485) (k 7 18 0xa689f54d57b2a6a9097aaca66a3a9298b75295441f5415954b52a6a2449718c8b6e96a374814f8ea2969f25252124d314465528ea5890b29058abc9f28c9194cd69ea899a295352bc9f204b18ca929888d1194694f948c6a4912c550475284dd2e49f2c65a0d33387240966a48da3291e93a94b51575753f5254a5c90a4099ab6a8f35544576e6a9a6e32b0a509a6a8aff294664afb))) (br 163 (br 131 (br 79 (k 6 18 0x9920571524a5214a946d215056d4ed5d0b72cc8394ac298c545b9125aa928896652b34bd0452dc712d652b2a76dd4345c8ee4697a7d96641aa32d) (br 87 (k 6 16 0xa5244b52dd3b46d6558e6e8dab6a496e5350259962548dd9dc55510b194966aea925b9524ca8290bd4a6c3459f66ad97a419428690258a925b966a8cb531) (k 7 20 0xa7374b925cb5435672c56128290dc55117afb2dca9058cb529434ce5a96eb49535b16f032428da0688952a0aa2868b9af75b5465a9d894a35510ad0356d4e518ea5aaa281942588a6971ec772a53b2f92d5450d2456f4f2cc832bea4ada94a62969226998a29a96a34712248520ca92450d538c54c5033d55f17d5b5b9673f))) (br 125 (k 7 21 0xa32d4b92f5114b4b1284a934cdd4d4536ec5715b339522997ca50a93d946449667f20d571573b8837a9274fd3767d5f1dc6e91a3eacea8962b0a2296c6ca94d5313f97a3d9462be91bd4dd224bd1dcbea71a2afa764a64e69a8288abaa88d39297a3765a9a82350a698b2a8ca56527ea4aa2b4cd4a8c95111332d504bd8d8949f4bd2d5469f) (br 155 (k 7 17 0xba90a58b3e99ac68daca5ba9c871d4a9152830b14b4c5534ceaf11a338d14cd5125aa88d18d90e51a967f2c54e535514cd4b4b56e31802481268c68d1f4b32d4cbaf4a32dcd14955f0d0bacd559c9946a72cd7f5b54da796e216be438eab792303) (br 58 (k 0 0 0x0) (br 65 (k 5 15 0x1dc652bd663ec44c546d4958567234bd13f4947d5397a9d95e4b8a6496cea8ae70d4c47b) (br 173 (br 79 (k 6 18 0x10d1a2449ea5c9ba5a94b3510da79a24494a92aaea5c9c528be389726e932b75fe0688a4a9088993911968dd4447d9f97a5497fab956586be8da966892d4fd5d49549535151f54b86a9ca3) (k 7 16 0x5b8f2971cc4894a909524492e7f52d1b263355fe06a0a4a889228690d5fd7b968889e4c54d57b5a64e2357f8da9632e68a9b0d505214c6bea755c549314457b4351b6bc86aad5f52d4e31cfc58525434bd444ab3396eaf)) (k 7 19 0x314950d4c4bd25c2266a5288988a5a8a93f869ea33489294f54c56e9f0778695298abc90aa29aae6cb9525a8b7a965c9eac4a2296aa24f96eb4cd61aa4a6681a636716e54922cba46c4af65aaa296a4e4fa4a59ca531344c52d4892e494a153b2c561164a97a9354ec5926aa6a2a9da4ad1869275b55d5442a2a727ca35753b3392335446074f))))))) (br 79 (br 131 (k 7 18 0x17d4929c216823aa923e99a388715347d46c5051a5b8b35b526520f2a724c8352485989529dbd51114d9490ebca32baa0614b4d5247190a7642b7447942b18c75f61e5e53906b9ada54aae8da7656663152f50d053a34b72e5eab2a1a264b96ea228c97b2d) (br 125 (k 7 17 0x2ba4694a49a3caf46ca34bd4163559535234c51a4a6a2ae9522c2a54855d214a98c91b2a29f94e4795b29d3f46ec68d5249faa34d5a441d766af526a1f54f584a71dc895291a7a935526631508fb7a7e1f53b4d565544a9214a38c9a625252b1a42c6499226ff2509925d1a4095ebf926508fa8ccb42943b2cc6723c5f15e9e468674bd273ba4a25e47cd49aa64854552728512dd15b29c834fe6a52952bd) (br 89 (k 7 19 0xef2558519455514a48134541224a126426a7f25d9a50a62a0932853d444632bf8da238e2499427aad4495214ed4b4d43f902b7214a12248f819061dc89888abd2d514a5271ac474ed5724c8523cb59aaa29386355e4a44c455f20cf58ca9405e1a818fe2394abd) (br 83 (k 7 22 0x4c40da44926a4dfd632d88e47949a5840a4f4d54446499544b9469023f953355643d5514947f9aa969e4d57b0346d2d27f5b0566ac6a46bcacab68e2478fa42aa293a5a0cdb19568c90a38d3c8903cd3c895b8fe429a6a592a2a5497b1116f9aa8241ab64b6fe54a36b897b6715b3d5595948d2167eb885454b4699ad12e53f9aa924d57b0d) (k 6 15 0xb93599d4946ca6a82948ae529ea4d52d45622818f35b3d4572c646dbee64766c851191c4b75bca34bec693a5b4b0b1a5aa4a3692a9b0d456b63b8aeab))))) (br 72 (br 184 (k 7 16 0x4753cdd62a46c2aeab284588a674d12e335a24b88f6295f5b595115388b578f6978eadd20e325c93f9badf352ae88adea7b0a53df6579a241ca5490a691aaf1b52729c757d85d4ed33839129793b25d2729c5792e53c1c8f20d23524896285391250bed076ec5452d599ba36888cba351b214893466a6694f93a670d) (br 151 (k 4 5 0x2dd373454d4de52888c596a6307) (k 7 17 0x33429b1934d4a34e22869623ee6a54a9c7b22c66a9ea4afea6a5a99a0e58adc8899a509a2335332ccb94956f214a79a8aa374ce35a9cd1175073346d10d1b22d4a8a88940c7b52557528f25092f251d52d41d155b8a72e50720d8a8f14f2047b4edf649acaa491217b174a77dd35074dd1b26a88a354a3148d2223b962458c7354c459525ba09a9dd4e8d2cc93204d12847d4961aaf))) (k 7 19 0x7a94a2958a96a6a5ea9cb522c14aa72c4639a8b528440a954b346322d51a62a3ca4a623154ebd9a2408fa698d62ccd11de32a52c4a92f45497a8d7d92634cf54ed2d454a92f60e374bd2d49fc6493102319a654c9622296a741d3f1499aa32a5ae247962508fb374961aaf))))))) (br 102 (br 98 (br 86 (k 4 12 0x4851923c4d4894644926a522c8716485) (br 149 (k 5 15 0x544b5165fa77215373d4894b4a34cd5b2cc8f13556cfd4b4b34e51ea3a6307) (br 83 (k 7 19 0x689fa819563c9d4510752de0e91847ca60659923289f649a454126a94aae9f971688ee9fa63352dc27838961ddf69296653d6312c53c7f9aa46a3c0cfb48a8226aa6a465b8a68ca633f53c7f9c92647a3448c4734d4b16d22af9f614f16c5381a72999a291a4269a44fe3d87f4b90347926a5) (k 7 17 0x2443ba8e448a67f1ec4f4bc8f48e06359194852f58df6a53d4592d453ceea31667aaaaa3846aacb52dcb3139a0a6a97a0497a95f69711e33ab6a383b90a97aaaab224a38e2b5244b34b8468d34f40d3b0653a9224b91a8f518910b29dd296e8da46a3c9751d4b07)))) (br 148 (br 131 (br 83 (k 7 19 0x4d4b74cd4940cc72f4a529eaf888a6aaed3d574fd312951a0ee9a9834f1cdfa4d53f6996e81967470bea795669a6a7e96f391339a98e1a53916c9757cc727aaa91137556724c9225b9ea88a3ca794aaf9564b5593754d575651e4911b45b1248f216b6989baa6cd49ac45392bea546856e07358caaa09e4896c891dc333d56e9f) (k 6 18 0x11a96abab74acb3244b5374a12ead3464851465b8b547a9e9f951a7916aeaea81a7f5b464c11dc7921c5b3753e59cd44de6a5ba5e509a6a5)) (br 68 (k 6 15 0x2d4a551ca14fcb3464499425196ab694a31a5e9109ba946d5b88e50946498c663c9447a34f51f4850b6a51d493538d62fa4297902afa469f) (br 83 (br 136 (k 7 19 0xa6a4e96abb4f14a558c25e90a93942544776454b524a5a92b749e9e15b4697b5148523525ea286e6a98d242a6aacaae7a96e52a4655cfe328da5a9f1759aabaad8fa53cb994ba791eb75fd235b64a8da5a03ed2cabaec952d29e52a9a4bada99b1b358ca44d3) (k 7 19 0x5290a96a4647a7e75465252de91ac648c4f56c731fc8f49d479fa44a6a346915c495464a55a628ca5a7a9825097a565355bd272dc8f2954bad92691a7c206b292691284c156d2351ee601f6325d4b3047f56ca3694b32de9e58c3ba947d2ac8724c7511b58d4d3047fa78fa9f51e920391fd3eada6a5b9463b92ea5d3d497a8a7ab66390a7acfe32fd)) (k 6 18 0x92a5304d33d51b4faaa4398ea1204a31fc4c847529463b902608f23fa3cbd09f294c195922234912d4a52864a8c97f8192b49d2d88acc14cdcd1)))) (br 151 (k 0 0 0x0) (br 83 (br 163 (br 79 (br 131 (k 6 15 0xa7a93354e456f1aa7a72795446d57cd146e6a6e82dd6d3142849529fa8d0819d549294f29c92260912b7) (k 7 19 0x24c892f4d11f456932a89a24497a3bae6989ea91839525112952152e067f0b8a4eadc44591d4f2529129fabe68a349ab4cbfa069aa92fd13f295492450d56e22309fa60926569129894b819357aadc49ca895b114e52d476e655a9691abe689a67ed5d6766d233d53f2951124d0dc5b66af88e60a4e59956ad9131b)) (br 63 (br 81 (k 4 10 0x1031dc7521d231b549304bd444ad) (k 7 21 0x7740c6d344d34fc6b1a5353f4a581a22c58da25a7ea5abe26a93a6f5b1dc6b869a62b4f552d3f91a64fb2cc889f656a3a3454a818ea91a444b52181a4a42a225289669abea5a7e7da468d20663a422ca6a5994a8912d486e65684e8894aa490e2a292d3d5f91a1a60b1699a9631df69f9127b006869a6234893d4673052d4fd4f3b94f2252d304391646d154872351d3d566b7)) (br 159 (k 7 16 0x6b1cd1b40d535448944421e629ca4a8da9288becb303333a375b0f74b2dcadab51d48c594614b4d31d527445494c4ee569314d4bd28539524a54448d83a1a1eb3517b27098b44493d6ca8d2deb649ea24f) (br 167 (k 7 26 0x7aada8392e51a362c9ba42a3525206fd4e4969513f6c665d553f4a381a733509ccbc4486adcad4b4f50f4ab40c7916532519a6838a8c0e62608bd50875a6a4a9c84e568fd48898a0ebd94693a9a6e8b2ae92213a43033f52546893aa30d40d0752927546224450734cc12ad8b9a87e9ea52982775b93cb3) (k 5 17 0x52462e6aa8a670d234fb4c5395c5495a56d9aaaeb19faa8a72989f7070f2468b289474ad2dcb3))))) (k 7 24 0x772147f40e6a98aa269a329b8f2a9afe939124996e968ee990da3b8f249a9457c794853724c7342a9698a4ebd08d969fa4c4b71cc8934e0e4d61a4651b11d2388a442249352a4ea6aaeaca0698a329698e889eaad14186942989128c91a2ae0f3917a9aa4e3d96e8c98d7eab296a631d)) (k 5 13 0x16e599ea50a4642a3cbd21c971fc2dd354652b21566910ca9bab4a5))))) (br 105 (br 98 (br 131 (k 7 18 0x25a459465ca6b392b4ab2a4ac9fa8a9471b2a55353b069ad3d474cc08d3aa62855395a54cfc912949ca6e8aa6a389ba5c94a5495b2f4ac51d227e8f2a9a56a69ba04b53ce48910c96a45154ad1a2e9262454a569622336346d6754d2f1c53745459cd29895656d1d2b40952af) (k 7 23 0xb1a455555d4d464394e52b59d7f1ec7d174b92b53f24cab0a5a4aae57906498a4abe569d8be81344204714990a518ee54972122773748d174972caa52b4b1272b2ac656a564ae2aaba328115aa9578a48cf3924caba8eb7a368128d7f57c56aa54efb22c978ee469412a4b157aca0ef35464ad294a92c54f09)) (br 148 (br 126 (k 6 10 0x15535494e56d22d2b232498c645a947722c8746542495354754ea78cac124446502a73752322e9e9a906295754d47f21656b1) (k 7 19 0x57a5ed127c4996253c7453c948b225574442154e978caa791a958a3a254d5b51d5641c95e8dabea74fd2f13e3ba569350a6a10653a7d4a594834fca55884290e41a9c934bc8b22aa6aa6b7afab8ae6aba927551c8b20eaa55656a11359590697a7eb296eb6a72aaac45390a44926a52be0e25eaa902a52c4a3c1d1925eaba668da9a3bcae22dd)) (br 153 (k 7 21 0xa3aab49102b718129555347177f465734c4459223e9724195242956438b28c531081b2a229ac354e445354c512454932a4ab1068a91254aa69715a2f952b721e5f0757d1d09652541564a4a5b0d1130d4854b585191ad514754e318f64596ea557cfe508b2a32a74b67e17ca9ae3655cc25a948783cdc0fc774b90eafa0f2b) (br 138 (br 131 (k 6 13 0x6ea9286abc5691a41aa254abaa52dcad3755f370abacafaa6a2268cb52108dd1d595dcdd57a9f352aaa9b029682395a5ccad554b69ac1a9e9aa232f14f31) (br 155 (k 7 23 0x14faa86e31ac5354748321a2969da42af91286add2b5cc8328ca7524851f693569a2595493ecb1234a32e4892b4632dd3b22d4a7f10628e95a3ad128c631acb708344aa54a2c8ee9da5ab9aeeaf9754f4aca3215654347d20ca514aa72a49328489569476eabc41ade63ac64392e5b9bb2f) (k 7 16 0xa6d54815248d5fc5f8e97296a42a8ab2a4cec49a4a44c9d5f1733528eb195244cc412643a927f2a6fe4b9463b82fab4a93753e4948328d5e2c75152d8f5547e94a6b2e54d25e5f2b1525792535a363756d554a3344a52e4a95365a9094ab895e93a5651912ad0a16e952309122fa7df655a5f4f02bc85aaab246902a4cb4a9485354c5f6a7))) (k 7 17 0x14f354ec93285650a79aac2b6a32fd5541068b4ad3b24e1a4495257a94fb03ecb5232ad8e459fa5394aad12da78fa9f9063f55e0d74f425494dcaf6395296c6d732857f2e4a7a825098252c951d2c53f0a53064a8ea5a548a8cb5375c55a495359f946fb4c415f376e9a28ea629ac2557092a95574b4a149d3f2bcb114dba56953110d13065a9094aa9a1288a6a3752d57a6254c1d4f47))))) (br 110 (br 98 (br 149 (k 6 17 0x17394ac68ca667752ab65ea128a90a20cbd4d5664260e5a9169729e5a90924a9c9faa3a0e8ca12b3a76a53b90941d165887dded3953d7aaf) (br 65 (k 6 13 0x66469223da468a9dc5346415f1914d4eaabf4894bcfe49a2a588bd4b9569f91a48ab6a389153902fb) (br 72 (br 87 (k 6 14 0x2994f0322c932cc85424d0d95594d547525219b8a4d952f46d2151dfa0427722e0e52612a54544792653ac4fb) (k 7 24 0x2351b21c3f21481847ae30346cfb1dd024fe6a93a4699a8e9ca423c8db035d51b4551a42a9c933f50922d2f0ee0ee9acfc4f206068d949849f64787783a5e318f623cb294e2d8a6a38fe7d9dd1b0b7094b90749a7645a943bad42328116c3f24d4e3ed0e8a8819267f59a760c281295275554948d1e40ca524d16b1)) (br 58 (k 7 16 0xb158d5b478f240c0c8714c6b424bd55962368f25b9024697a4990f2f224bd1e46d1848d2dcb114a4696e369028f4b9722054742855464b94256b072527ea6a93a3747485832dd5b1e4a51265ea9eadcbc4096eb99fd2efb0ae2d8fe98aaeaa8f647a723c9f63ba1249a32a7) (br 156 (k 7 23 0x935792e3297aa52c4870f25e8ba228c2329724596235a345ea144b96e89072c6a5a7918d2e3592644a4a3696e589fa4390a3fa7e59d1c26a8f2252e5ba5e3fcccb504dd5e3696a58917632ad3383966a5ca41124292e775796afb0699aa9ab6962aaab211a588f2af11b6521557949fa849094d5552157a59) (k 6 19 0x103818962d8f652962b39567db269296e2ad03554b73f45d1dcbe9bd3cb3424892062065eaca8d4b4b12148921c6b83926a4a620f28d2c54e21d6692abcb5)))))) (br 138 (br 142 (k 5 12 0x5652b55d314ed554b45b2bd8e3c8fe4994e5892eb728e9da43270a15b91a95c2535) (br 154 (k 7 15 0x15f5bd214dd1b41d4f1224f9fa3196f634bc8b2764fa5f2b0be2cc6d24cfd48a5653c7f45a7623c97564832355e5ba5eb1b1916b0a3641a5e57a22589121d4934789f51caf2c569264b9838af9b8695b966b5) (br 136 (k 6 14 0x4a4b522c512253e3f96299855525233ecb12355a53adc832452b04b9fc8723cb91149f2d6922fa7f27c8d95a5f27) (k 7 18 0x3ec499f6ae9029895eb720cb34aca70ad969264b95e84a5645b0297a667f24efd2341fc8f4cd9355cad9396e9d96a459552b60e4cd2b7e8b757a5e46ac44589f539634722d3323d2f59523564459425991eb2ab23cadb497ea62aa8c7555575943aa7c8d1dc524d2b6aae47ad4af22cb14c4b329d6e236588f24696653912fb22d2f938ff29)))) (br 148 (br 126 (k 7 18 0x2a6b2a6697899ad95f0705f2522c13acd194e42849f21445144995a9663f8b522cb352845a94c12655f2b25e4ab69f683a5aa6aca9c9663b95e106af2dc811d4b3528b24953e8c94f41c87594aeaca9690e59a9ac2a851960a9c59a72a393548e56b1) (br 131 (k 7 18 0x16d0af9d5595cc9f53eaa4b49355d1b305495bcb54fe8e53e722e28dd5d47305594dd5b4454995a6735284526aaa13a91a9a96a4595e328b20ea2c96a6960512b695f5287520562102752c54eb7214a693f19) (k 7 19 0x2feb322426a9f46d652dc854654e96aaa5a9634f0b3578b54d5492cd59534b121696999432b12e329025b982419421424cadca54d4ee4d4b753a4e23a654e53758857a5eb8abec4d2d234dd2f51d5f554b19c902888a590860d54af1565ab70a5579264092e4fa6e969633549d1203b51c750ab2d5b91151cb14b66a42a4e892ce9e2969cd7e56fb))) (br 153 (br 149 (k 5 16 0x57e5ab8ab23ca9aa4a2284a32449fca149c7b31d07) (br 131 (k 6 13 0x11642aaa4996a3bbf48926e4b94eb74449dc642d4b129477aa89340cab1de733508b555372351ea39561593aaca63983a9284b75396b3f1063b858d553958d094b96e639572f) (k 7 19 0x2c51e55abf35554992f45f284ad0b19ac6531214b5294569833f0ad7e8be5898296a6a50a7e8496e49d352dd39294a4b2e5b9dd3f534b3868a548d5d4d5594457f1dd534fcb78c9274651d98a9c52847a5b0d40ebe4b549295655b96a595598ccdd2f))) (br 83 (br 91 (k 4 5 0xea8924c1dcea9f16ca1) (br 147 (k 6 19 0x5cd1b4d4c73041c92e86a2243a9612288dd581a7a96cfa1aaf8ad96b2f93298a587cce244b116cbd4d4452cc878d9827f3868d8a663cfc1d52259a7d57) (k 7 19 0x14986c6d2352d734fcfb4c5212150d53d1b5955d9ba7e83aae7da4281a628d4b5114943396552ca54b539868f660aaeb9a067d8fb4367e55d3e988b29125895ebeabb03305394352d5569e4fc5f17aaf27cc183cd45654d4c8876095e4e5425683a9fc9355ca14fc2dabc23a7d235294f4b493285392bd62fd))) (k 6 11 0x11a4c93cb52841425c97e0e3f8da5917ca140d5719d6629506970893a8ce60a7e5a95ab70fe31aaa5b912af)))))) (br 98 (br 87 (br 94 (k 7 20 0x95a72988ee97a5c932ad4b3ec831353f54f0a6a7a5ea48ff391c46b1dcce14e561e9f63ed06855444e52b839f6359067d0f2438ee9ca146516c830643d124551f5095446196a9e2eab4338a23f8ee41a76a8a12348aa1e95aa5) (k 7 19 0x1257d29d22558fa41cb52b29f4d4945953933ae22c8f22b72d4ad29268aa3390afb194834e503489124785b1948322471504fa9292d23d7b12cfb4e45b2ad4d20dfa2e8fb0b47d5353156a0445522958fa4550623ca9124baaaaca8ca722a87a4ed5a44a0684a4aa5)) (br 84 (k 4 11 0x141528f22aa0684a5d65494a73f4ad) (br 75 (k 7 20 0x41d15afa325f494ce95a148923c591eafd1f4ab29e96d1d534cd033d4ab26a17ca3a387f4f33966478fe24e563ed090ec7141d2292a34830a79563b8fe7dcd48f4951a3e9067ea567517b58d03a3aa699aaa19d669196f090aa2674e52362cbe178f63b967475569e102753f90695af52f2524bcf59aa3258535194775262aa880984a062aa4aa5) (k 7 19 0x14d40d2311d1b278158490e8a94d295554253546cfe4191e49a9c7d2b4fb3f456825a732b214914ec5f3f4ab2b51e9ba961fa32b891e818fe67494f5214fd55423e063b90e8c8fe849fa8aab43fa4a6911a91539f6a3)))) (br 138 (br 86 (k 5 16 0x4cd47205274b46348c75294a14ca134d3f44255299a5e9091e7e90252a4e9694f1d4c549) (br 126 (k 6 13 0x20c2bcfe90a5e499f4b329c25c6520d214894654ac75b0eb494855153c853eac3352849592ba6aa6bcadab2aaaa3ac2539671d) (k 7 19 0x15e42aaa3aada599429da4a919069927c5351b424eaa4ada42aa55100d5e2393e3a92e97aae25e3aa68fa51a924989aa0d1d28d4f1dcfb08f28d0d46e76aa8834ad49a8abc57a7cfe9283d65ea4a0e2aaae8353ca7a9291a66b69dcfb49449912428faaf24a8ea7d5220d0d25d2f938b0cd54d52521555254a46d4749f41d5349d4ea5))) (br 148 (k 7 23 0x2355b5bcaf4c5374cd4b58d5117b57acab18ee4bbec5553d3f1fc17d3e53846a063fa9d2b1f49f0aa894ba7e0b4834ac9f1f489214635794251cfb2bd554ac8563bd52756d3e57a7eb18ee97a069caaa4c942a78d22a8a3cd5552850354527538fa3f85992e8d4d4af28c7f525557acb49105e94a48a4d3e2955e63c751913f3054e57a5e449eb25) (br 83 (br 163 (br 82 (k 5 16 0x141869fd0a83a72a78aa214755361a449224fcd4ad234af93e9aaaf1d484428da9fa372549d03) (br 86 (k 5 12 0x8e9d4af4b5311fc5596aaa98a42938ea4895284a1a85) (br 94 (k 7 18 0x43cfd4f1fc1353533a0eabd6d231b5034b5553f5271cd1ba78f61d45f3f906971fa9f02aa05314e5094b8e228906af0f2a32121fa3d856971448d1c4c11fd3f33892938fd1fd5749c7740cc152c714fcea4f90685) (k 7 20 0x2849341d795847f125508f6549464ba9e3f869968db0d40d3108dcd4c72f942a59079faa2848993f95125c9321c791ec831fc3d8ff0955cfd485254751b4fcc7154ea15506a918471468c6b053148ca12347e8fe994b53ef52bc1d559b2a7225c8d485791e4874cb2b414e549123357ea628481ecea289524191a4fa65ea309126094285)))) (k 7 16 0x15b0d41d6131c91525314b460abe48ae24c8ea9fa1286ac650a1496a72508a91e4a124469499135508d52d4d544a94e61aa498257d3f5ea3a8ccd43f90b1949c6b1c48d2454d4e61a2cb0d9aaae0acbd83a9281a944dd1eadace1f8beaf8fe5e82130d9a9d4bd182429421e912a54b6aa296fd31d374c63af5)) (k 6 14 0x11a3895252a6aaf91b1b3f942ab8f6838a597a5cad14a508feb6a4ebfabea69328ea3c47a5e3e932c7)))))))))

set_option maxHeartbeats 0 in
private theorem p3_1 : ClosedState 117 238 (0x300002000000000000000000000000, 0x8248243a490000000000000000000000000) :=
  (br 145 (br 99 (br 88 (k 3 5 0x88ab5292848cbf493) (br 83 (br 159 (k 7 18 0xaf97b3d1de3aa49763daa2a1a8f0d465575cc9abed2904b58cbd27c8f2e67a4b65293a8ea1a7a2a9763da968e8e2b1a8ecd34c4f45358dbab92064a0a6a1a649f34e8a54c443f9828ca8a568e29a97aa4952a18f709) (br 155 (k 7 16 0x147c9ace533ed6b10cc142515202ab976949f681a2a849526f34cd11ec669a25ca7a3da925488154535525574a4fb4251537901425735e95a43515214c142489464ff5f21a9a90a5363aa49352eece2027dd955752573454adaf98fb7a528f03b5d91a56abeb190354d49484d3a38ad336024d62a19b0d21479585312a5355ac66c052755d7a4d6534f) (br 163 (k 7 18 0x17a428a660a5206679154c14251534cde68d0c7b121a19a284aae7da924990a2434324e1a565493ee2aa2d7c88a4aa9abe69a2a9495260a1a5ea8a88a1aa49a294d454d4842a9a294d7d1514549515b98defd0ec8a91ad3339012249734485515114a515495493d817a5aac9830d4a42cf519295293ad31125288aa315a1d3c92a9e688e286a2a81aae9f) (k 6 15 0x11d40ca12f4996e99a29c051926b33514a4c547b445291032f55a94818b74a1334bd4a60288d3c5e99a46932b9aae94a225462a698f62828ac069f43)))) (br 125 (k 7 20 0x37466c4465508fe3e93240d11568995a9725ea6a949a2375fa4463254aed27096a7a7e9d63a284fd5d532609722ed7a2656a94a6a929530110e3d95a96972488fe909069391ea4a6a51d3e558fd6895315) (br 71 (k 7 20 0x146223db46a58d297aed27635153f50324e909824f8d2509a65d99a94c045c8d12053d1dcdd4d51d2e5768491a428dd474b98a8816ea1a418da99ab4bb23acd45521524c14953526ab52e60219b03234834fd1594cdc27c654f5013f49157d351fc75669724291a608bb1dc891fd4140cb92352d525112155a4dd3d4a48d4056b2b) (k 7 21 0x445194d48d5265e69a7e3fa9e45b741355a4b9421b8f2498b71bc7f24c50cbdba5d9a29fa533711d5954d4a515444d12ac772e4bba18f65488aa523b92e54d0cff654d5494b4b92d48d4f5275446ea4296c45092a5193444ad2162d656ea9a45a5b15978a3c55294f8958feb692947632b9ace84a6a54aec9f3f67e9986f455094a5011fe6e83))))) (br 149 (k 0 0 0x0) (br 83 (br 147 (br 79 (br 125 (k 5 13 0xeaa4b953529202bfa5ad9305451baa522460c749ea8f15464ad) (br 179 (k 6 18 0x9a9537520d1b53cad524c1534d302fb8973354b67a366a30d504a50fd374bd23cc134e6a6683acd51b3054aa0c0511) (br 65 (k 0 0 0x0) (br 167 (k 7 14 0x8acf5414c5574d4ad4b4bd1ba3754aa0a526995a6698301187674d3305454d7264d5491a256af4a5465a6689fa6e94aa495a5e9834dd19351f4cd524bd294ad2a4c135c344693254886608e6489b21e53f1ccd95ad570fc8f428becf55163d571ba6091f019a94d374bd434c123d4b0314952aeaa8a82a5ae610acd52cb922479a29965695296a2b11) (k 6 17 0x4f4f2a8b1e96a6ab8c0c2f66b013453f5251914d9eb34a9304bd81a8268a366ca928e8d913d5e9424ca92a5a154d23696932b79d61a226037f10dbfa9294c5511))))) (br 71 (k 6 16 0x40480cd4b1475115454db398153cad9b91965a7f0d315293ec6290e9aa8a2048d4e67aa88dd294cd8089f9b55194c0c52a36af9229aa1a4c8fd8e8918aa52d1) (br 159 (k 6 18 0x17748aa32962aea5e9ba9692d56a8b0346c15291345355d5452b67afd48456c450d17a68a6aa5a32115754d55f9ea9a3362256ae6529fb1d2368ea22869a347) (br 63 (k 7 16 0x3649ea9a52902a7a8ec7a325495b0d039d9e7ab99fa3ca2256af41e4a9b7c847d9529ba96cb365115146cc74c1294ad86865c351d46d393ee6a94c04fb3f50d28c992e4a92f4834e51d2b475909ddfa529b25190e44932b097254a225e99a2e4552c4672b4a5202cd2a6ea0499aa7b0144547535294e6a251c7325c1f334874a65b03) (br 167 (k 7 16 0x2328aa22949e5752a51b34c88a5aa2a1a5d49e96c3531505732e696a2a54c447b32f1e2a50d34cd132ea66283ab2ea3244a531453534ba8f2b0a5a60a8b4d2f726a9ae26f32e07473022843f81a425c9522d7355052d628773651b5299a3f4cd1f56b1bcdd5e935294cd94983010d12f61a62a2a809828c803234992456b81a22ad) (k 6 15 0x435214d4c58090a52a8aa69a3034e48318186a425498a8ad0c40491514a581a36fb44410ea68d89ea324f19cc17dd7cd3)))))) (k 7 17 0xa4b74c52b49132d194fc0775f545472948f2ecda2ee9e3f837a3a4d2ecad304a53b996162d9244c1294bb334ad9fc34fb1296290e509324948d404594fd633d51aa2b147324c87435b2518ea6089fa44a3304671fd472959a5355b0313f869f63caa2b1a128a93f55cb12654769a026c976a9)) (br 125 (k 6 13 0x499ba9aa5a65933014651125c871c48f488ee4c9425a89bab4a31bca52c6c549c5055a2cc059b034546e9ea5a98256a7c8aa3a90ac63c8fe4f9faa9) (br 101 (br 79 (k 6 13 0x13fa79ba47aea66a8301515194a503444bf9ba8ea2294a9315131495474460690a9e80a3284a2b2f) (k 7 17 0x135444f5455193f4dd2029ccd563405470119baa2b1ca58a7e972888de449722c8a246a2c6d21cfd588ee404f52e52d4c99b032841b51552d5147972a38b53b94223c6f24477424b5285035bd1554d5151e6e26547284b59fc343baa293a6a92a2a808be4f65e35a770151551465114246d4353f5a888c754f424b57a8f2434b54fdfaa9)) (k 7 20 0x68c6b444336924493294a327ea5aabae688a7e5898b273d4526025a9628498a49a329f835b74b5334bb24e1a2ec93282ad5846f15b012353d818dd142a7a92269469adccbb4853353d53455bb0d55cf515aa92e33f4bc3d6428ca7e2a4b92448d2d49986b6410b152903aa0297d354a5a92644a7a0bd424c94d86973033bcdc86a7e48551464792ed2f2d53f4a5b2628df43)))))) (br 98 (k 0 0 0x0) (br 136 (br 131 (br 102 (br 93 (k 6 15 0x17a31aa25aa5cc72453b2b4999aa766e9225694a5aaa33f4ac2656aad9229a94b2f0999aa5e56956b690294a428f27c5690e4851e2452e9fadc20d6a14ea28be97b1d5b27d322888327c994bd4b19) (k 7 17 0x146851952b022d7e479c4854a6568c897c64bd2653ea391ab5154b70e2b2aa25bacc479063755b54c774fa8e95a5ea505220c9fa42711068da39a65ba32119a78da8d524bf23c79a78e638a1a96b1a6391e5fcd453cd94689a5f91e389ba86a9436b4d224364e24e7731d5a1e52d23c27b479aac6b6906a89355465a8d16e96a6a56c642d7354696ea4aa656c9d3ea7)) (br 105 (k 7 18 0x22ca9224af2dcbf29c6c96e559224980fab121d7e5094a9fcad161428aa9caf2dcab63b74479274bd4390a5a5c5479592f4cc8523ca51dd2655a7e18f1521547554a52a54e5242f9568aa92c73754758ab49e8c6b6a869990e4c95647a8aad1dca1524b923cc74cd4d21d269a97e9f8a3c84a553a52f50a53d4ab21e6696a6aaa849e9a2fab56321cab588af49843ac48f4fe56215b30d) (br 122 (k 0 0 0x0) (br 110 (br 138 (k 6 17 0x15b5bc47284931dd7158c8d25c871425696a9f2dc5691aa4a665397648945532148b204995bc8d4cd29524a7a192f93a569ab1c5b91a97a4e50cb724d425ca6b21) (br 93 (k 7 16 0x1de563ca94591b48f21cb54a52d31d095095a5896a90946529024395e53d0d651265a922449464088723d295894e57a4221c794f4a7484b51c53f27ca35e823a9a40a7c832f47750d3b4cca752cd41214fd124ba7d4a4fc8f5aa1a9690e56962b70b727d2925d4a9eaca25c9f20c8f5aa869798e56a5b19) (br 83 (k 5 11 0xaf20c8f31c9149cad58c9494abaa4e4a49f435279aa356512949cad2bd4352a6b1913eb7) (br 88 (k 6 16 0x26abf5fc8d49d6f58c874fc968913194a5c92f354fcb595ac68c91e2948b56c0c4892f2b9aaaa5094a5564e47ac65a91a559758cc3445aaa49d6a5195eb195a46af4b7) (k 7 21 0x2648f2dc11a90916349429f2153346433a6a1eabd575fd274653f0128b634854f88b15502b2a25495284ad434f4ab44a9e47b1cb751c9f5a8715eca408aa5265291e4551c46d1650d4b555a89222d4a3235214b45520448a9565a184fd348f0475aaa252d54552452d93894a5ebaaca9f2452d8c86b23cb524d3d4b46d5bb64ad))))) (k 7 18 0x16d56465534af0a342a8a515764f44727cbb4cd2b4bd5228ab7a670d9391abd0a25492e1693241962aad45432f4bf4649592e49ad6a2a9e4fc774fb2a99c9e1ab51531524422e424f95219e4e97a762e54349c5523e56a5))))) (br 147 (br 99 (k 5 15 0x6e99a29d3d45544ad224d3a3a9cb527d2f05990e7f29dba5a927154fc27d9a5a97b2922ab1) (br 83 (br 86 (k 5 11 0x1035152d4348728d510a586a9aa4b349f2a444aa2c791e6ec54bd) (br 94 (k 6 10 0x5e5b2adc34a111caad0d5356e1a2cc7f5169e81d1ccb196bfade9f837cfc6752d474cd5b86c7420833a36d95455b2961a659ba9f) (br 84 (k 4 8 0x4cb64d31f5335452522519) (br 102 (k 7 17 0x232d95d5292dead99cb346d2d2354d14b034856b524a2ca69e9f8552857f470bf51c8f4ce1b1d16b54ea248a42ada647f5ac8f1648311cbf215b2508ada64a12961a438c2295458ca9229aa5464994b6529f) (k 7 16 0x1dcad9625ca9f35285254645090d00a8e8f248c944b68e3ccd49290b55455194ca421b32546555a68a3acd6f23cbf2655327c8946652dd4fc9954c8511521a3a6a8d8f2a8a524493e27e9291ea2acc891f48d40d1923246a7d7116690a6a8dc75b22929f435a6a5))))) (br 95 (br 108 (br 90 (k 6 14 0x9759d1cb10a8ab65553d3238af47d21a448faa923ca31dc8f1c45549532378fa5892e54a2b2b40c1a5324fcfa30947428a91c6369f) (k 7 20 0x10325454a340c32aa2b6cd481d5442c347f2dc4890ab913243a1aa791e8ca82a8a52a688a818faaaac4554843f9464fa529fdc52b1c47b25d215147d46c8f1e492a7d1d1748520c554cb34a910aa88b31fd32238fa388aa4354f25d2f549720b28553545518bfa1a94a15454bd3ebd)) (k 7 15 0x13b909229696e43ab4a92d4cb242659fcb35340ae5640a8e449222a62a96a3a96a4445154ad554bd22c23a06b509159a5e4496a3e91f156e90a10695a870d545152aea951c8769ac428eb1225196e9a64fca4cd)) (k 6 16 0x171554ad0f2a89732546522478de4f912a5435b24595249853c9f23d4a3892e43926d96695ab32d4d32e292a86bf80f29f545b294a64a16e82653b1ac8f92a3232a8a46b65296689351d6acb)))) (br 151 (br 99 (k 5 14 0x5a85aad1ac87375294d4b58a99a5e942cd46555475350b550af47f2e5152b576549632b) (br 91 (k 5 14 0xb52c4a12e54924d2d2eca52b45da9455234ad475ba9a9729e95258a064859afb) (br 95 (k 7 18 0xb54c902bd2ac8f2b4916ea8a429ea8c95269ac42b4cb37656abc54cd005f2b3ed3e328ab35554d34ca865c9625795225c124e25ca2aa28c23766a9f50d0307d4f912a95a895a64a94748b2aca2952969720f4b99aa7d7ad9) (k 7 23 0x8f25cb54b4bd0448e29dd44fb5290e8aa7a4296a52aaab396a6ca5b514f4b12648d2157a50819284b1818bd908994d6322ee8647b74ad2a451d15204b11aca9529ea4795ad30c66ea76308d6439f69490258a065096acb)))) (br 95 (br 149 (k 6 13 0x376aa52a8e4295221da6b133469a863f9728c962286a8a649f5e99a389529eaf6831f47b2bc8b2251923d6ad9) (k 7 18 0x26a8c9025795266912ab8fe48b64d3294f52c4ad08ea66a3a9edd3f90a52aae8c9a654886b4d35544cb3347115166a9e56996bd4645eaa4265a68c94a5e9969f53827d0a32aa4dd505511712f4b929dba9dcd5650719aaa24fb34d3464a7a8699ad5b2232cd364b517ab150c89376531b2dc6c965949255ba929e9425c9525a8ad9b231b3465294b52a4b74f8b796a1a2d6aa5e8a55696303)) (k 7 17 0x6e96a894fcb12ecbd3342848f2049927d255dd762b56254803949765a9424691256a2a1129f1fcaf454b39a8b92ec9759d4f534b3a1b74066ad3762a43a7eaba52d322aa92c68f2b29c26b2b5d94e90a525b9525895f03))))) (br 147 (br 126 (k 7 19 0x9f495019aae249a9a59b1e9da425baa48f4fd290392c4a15fa7e9590249af4c109348475809f68c97aa194e50e7e284cb246569ab341fe0242a5245a7e9db1c4cd7b4e4ad24c8f27d3f4655f4b54e142bf2b49329e2ad1) (br 125 (k 7 20 0x13f473047f374a12b5795fd6f63d2f4ac69ab47d5bcdda2aaa4697a528afb74d39aa369687f4b52134ca92f4b14d6566083fd9d4757d8f484bd555254d58f0146417e53c852d5686e5423bb1eb0aab211fd2d264b14d5ba65c5452aaa6597a489325fca4276b8aaa9aa56a520d374b4cb8a926d1) (br 138 (k 5 11 0x4ad6121d2f1fc9329d572cd435156190a5aac932588259a8ad9592b4bc8f4853563b74a196ea5) (br 128 (br 99 (k 6 19 0x39a426993e32a852b4347d142c106295b06a1205414794e2d8fe4ad3796aa6a1ab450c95352a4b10c1509325895256af52f) (br 83 (k 6 14 0x142b12b5573652d304b3335069097e549324b9b24993e66af48d21a3f97a6c93ea0a8a60a9452c94154a55153d495b23e99660962548bf25cd95ea5b35) (br 95 (k 7 23 0xcba2d4b65a3669c34552cd5725c454bc7928c7727c4ad3ec88b23994686a36408ca3fa5e2ab652110e5a5594b4a2a052950a423f8eacd2a43f90e589166e8de66947409326ca56022b1364b325a9f28e6abd0b1334872246e8aa549a6a9cec95d5e8a3f9415ad995b5619697aad059d2b54f0e97a8b3b5d495c6c430f27f3b92e4a54225ca1584432657a58952a5) (k 6 15 0x634a48b5d4a152982549624693256acc6092e489b2699169693e8f4bc1d59ab8a5e9093246a6a58952cb)))) (br 108 (br 91 (k 6 18 0x555354cd3d56c6f2cc8f276a5ab67f50d73484552453232cfc53ac49724ca106ad30779f9a6ada34a9) (k 7 19 0x21d474cd4b50ccd1fe7a4b8de9b9a2bd24cd323c512c4a3a6456d71264935acd15e9628c9a755535952a665a6e47a8627cb3a646f2854d9f962549a649d149f99a4792e489126e91a24afa46ed200f1b63ee25f67269963351ba9cc94ac969a3ade51ebe29d422c553bea6a92ad606d50d3258a9cb327ca14f421d4e5993e3aaf67e548155323e8eabd27ca12a6364d5a6bf)) (k 7 18 0x15a44adca3264bd3753f2fca50a9659826995a2b497294dd60d356e9524290e5094a69abe569673351d7e4998eb127c32d823baa65697e1bda6baa364fa7e25d6b4fc9f5857142b357d2dd4d555432eab58bedad439f8bd60a36cb31c5e9965b98256aab81016af8ee40b4e7a5542ccfe4fa7ecb494ad2968ea7)))))) (br 91 (k 7 27 0xcd2765192266aa637a5aabac27aafe57a8e84982588578ee3690e3f235394946055eb7c5477555414b642aeaa6a3ab5292ecc1244b13d5353358e454992c529284c1295662b4a554cdccb27cbf06695e48996aaa6a4c95301909ea94a7b2f) (br 99 (br 149 (k 7 18 0x37529464bb4cd016cd59334aca1240a32ba9f694a029aa2b5f26aadd4c5991557cb36897a8099a569a6454d1304934a50d3d4bb2f4a93f84c9ba9a9fb15305012f50d57915405253d4d32bd350bd3d55b425352376669d5cbb1fd3e58d1c01d5aab91268962a3afa9a9265497715494c14a428e8350a6aabac5fa2be123b8a18097a6ecbc8c9529b962ab9fa59a533f) (k 6 23 0x5bcaf23cbb404a7214bd335253757f59c50921af95eb7aba50912bd90ea9ab457aa46f0204879daea25a5abd9fd5754d5ad12a7478aab2948286ba489ba4b90e3ba8ed354ca980a6a5d9625e99b37)) (br 151 (k 7 22 0x9fafa7643a8e969321f4ad5957b0146ca1455193f48122ca923c9492b2a5531dd3550e2a10eabaf25ecacfb7ea4ad12c4688569332b2154321cdd8a95250962d311e9a9528da7a15f9b92e3ba86a3cadea6e97a8cb6444a8660af6afa6a6e90235a327da12cb047294894d4b12b4dd8aa4254e029f9317e8a105ecd53b6e91e92943014a5432b4cd34c66bf519958bd334d3345f6bf) (br 125 (k 0 0 0x0) (br 155 (k 7 28 0xa72be549423e97a3b8bdaca42a0a7248abab4ad69d962af9667f285872268ebc94a162cb224d1364a167571999479ec34ad334d307d9da5a98ab6af966b2ad242a7a9a95a6ec54711ba54aba669a7011b22369fa66969fd5b4243fc56bea9884a04a31cd2151ca9344a528a52c34d9698a3a770d23ca5424d1454cd9aa524a6332b) (k 7 25 0x60e66afd55a35ad5d4ecb14e5594c52514757eceaead69daca58cd5532cb432b2a191e50a8eb8ada489126e95b3d266cd14e6e95e3f9625694aaf8a6b8932a3a76d31c4a18dd50d714ed256ca325694a69cad5b55d290de5e91659952688ba52abe9aad2a9a562f4d358bf46e8e245a769596309))))))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 117 238 (0x300002000000000000000000000000, 0x248243a490000000000000000000000000) :=
  (br 139 p3_0 p3_1)

set_option maxHeartbeats 0 in
private theorem p4_0 : ClosedState 117 238 (0x10000300000400000000000000000000000, 0x248243a492000000000000000000000000) :=
  (br 101 (br 143 (br 154 (k 7 21 0x95ac58966d4f4f5616a48d50cb1b195245a3aa28f25c8bb95a432f16257ca9104cd1d48d1c56a4b972a0a7aa7a87473ec31c8b334792d53239936a8a423392ebf28cb3a9ec797e9fa9c21c99474fe5da7a90a360ca4a9f6639c5269fa5e21cc75154f22c9b19c951f6bb2347925c25d164d92a93b194e9f) (br 90 (k 6 17 0x868ea39a12871ec671ac95284971369349c8d10e46a4e4aac50f0a2d0c9b43d5d58a66518e2bf0a2d1c9b1ae469390eae976a7) (br 162 (k 7 17 0x4754749cfb08ec6aa290d845754a869fa46908e2aea96a39f73d1774f08191a42a5abaa78ce949169b0b3d3d092655d3f9412c689a467db1c9953c8b5492f1bd234d94f4750d4fd7720d3b93a7c2ee5ea7a42a3a1e45a4e1093f9955b4a52753c99254bb1053e9709f94c415049b25e46b3a429386b1055d2549b4fa9cbaad2a58e2ada7eb3a1ea39465393ebf) (k 6 15 0xa5a46bcd050f53d2ba8ac68ea96a3a369f94e84cf52727a9da570d4a46393e3e962538a74ad434ce1a286a3b1ca743d3f49e3a95)))) (br 135 (br 148 (k 6 12 0x9f4bcb5ae9496252127d2faab742353e90a9c97555774bebe143455549d3348d142b529d6e116db3d12f4ba772b) (br 83 (k 6 17 0xb31664994657eb6b3cf5495058b6254f37543a392b215ad510292be9f96ea59164dbd4b1505035444fea249962b3abea0ad44fabe1be3b459e945a1c8c14d9196639946a1aaaa0d254ba3a0727) (k 7 13 0xf23aadcbf27d030865ba4618d368ea2d4b27697a369f93ea58538ebec04a864d97e5256f0904bcbc4b4256e8d97eb52463baa2979369ed0c932644f69281c8d5b08a4ac8541a1a8a3aa469ea131d5ba5650c9ec8cf556c7ac8497aee4d93b2b4752ebb49c4d89da5e81a474726ca3a07274f92a5a976b1))) (br 147 (br 153 (k 5 12 0x14357d4f2c49d2be672cd5320c4ecbc58aa6bf0a29fcbf4593a51e869aa5f1d1272b) (br 148 (k 7 19 0x18ebcab26ea9696a7d2f2668ea6a36a8a9696a069d9bb552435b19c8314e064a74eeaaa5a47434fc085ea6eae2aad24a6ad6b893281a7eb54d41434546cbf2752f1f4b126d4b3752d4fa6a2c52f5454b4d6ab4f) (k 7 24 0x9312a2f91a3990e2a92699106b513eafa46498aa8b0a4d568681abea985a9429a932871fc811f4a953c9fa3afc81d6c5fd3e4742932321d1356d6b9f96649893235414fd55484f25490d351d4712c53e24d8e5a92ef540c12b2321a6a4396649a8a399465a92e7750c07b7aa8a58c4d033753e51a86c394d544dd2d4a340e469692f4f1533a8cead8864c92e639464fafe8ea7))) (br 151 (br 95 (k 5 11 0x5a9163ea643a96a2ca6ca10c29fa38fe849295b8f54fb2a4f60699ad25aa7545) (br 91 (k 7 15 0xaa9d47915b5249d3aa9f330f4adaaa37a7e4f933292a244c9f6e8eb3358551505473ec45286a78ee84a8e7da565a4e929242a3aba9fcb541aa9455558d4263aad811542498ee4f90e4dd155b27541152b59e89ed0c3b92a4fbee6abb) (k 7 16 0x89ccc8b27d3512b3aa546b2e45920cfe4c9263d52d469039aa9e03548d727f4f952b128ea0a521c5baa78951374351c779684dab2a0a8b1357d49aa861426568e95253d235544da9e4bad67a1bd4f27cb12658b4ce6abb))) (br 99 (br 163 (k 7 19 0x4cc8d3ecb550a6a7a88e9fd3320cb53ed2a5fa1cbca9b2b4b46d1d4455153d1ad133d46521cfe12c6b44d529f12b508827d8d64b96a4190e7a92a2a4952653e3baec21a96d44a94f51d2e67dacea4a9f5f05e20a7c90d0e467a8e69aa9c504bb4f4fea9a922aa7a91aa6a67514f51d10f3519d214b43caaa5da52ba98337a475f152b595933504b7485232d4a758d1d89825a9d3b4d4652e53e93) (k 6 17 0xb144d4357d365093ea492a84a9e58c8cfb0419363b8f6bb91cf46b4851d4d45bccc58c77919369a8bb4f96f2915f475632348b2d49b27e469aaaaa7)) (k 4 12 0x11d539324ea56319068727d0326d43102b7)))))) (br 108 (br 91 (br 139 (k 4 8 0x59cd479195071d5132b50f) (br 135 (k 6 13 0xadcfc935554b4ed271899099a5a91b4332b2f48d4111cad21ca924d952aa529793e23536ca9c46525c932a454afcdd5aadb3d0a726d471fcdd1954b14b5392e329baa5a1b2aba8eb1d) (br 131 (k 6 14 0x21a3d9525511c9737425a991e4aa10d4ccb53da2ab5751163f96630a5a56a7c9d2349693ea3977214353f27ca34ed27a7a52436667514e27f334ed271bc9f6ea5eaaa9449d332353d2753653a1ab5) (k 7 19 0x38d1523538ca9a8f627c81a788e8f64b9724993745276663a91a064bf5a879264b926c651fd035393632972ada964ba942655a59a9e4d92e32d14752fead94eb54cc8da1896ab69994aad2d48d89c9cbb05ad762690a466691644d5d51e5a2babcb2aad95daa88e91c4e3a4f94f9e92d475035fa6b2f)))) (br 95 (br 85 (k 7 17 0x11da193aa72cc754cd3b54430d544fd3d4113e9995afb5143a93aae8b3a9c774ec9d28d5d8e9161f6378c2ae9c46326d3e117453ed5d4cc9f56c7cabc0c26b1f8e972819ba9ea8e5e55d10d03474dd47d3e56cbcaa88ed55754be7a8fa52a68eaa8abb0f) (br 151 (k 6 14 0x9aad4749b40c3eebe9385493a7150497374b956e8681d5432add47d3351536ad9324e952b51364ba0643cd68e4caa25aa6a51eb6568866e8fa93ade1acdd49d3581a3e9f) (br 79 (k 7 16 0x7526479275454b4282631cc7d1c52942a5a47e8a0ce631c49d46d6a53c9c17cea2e9324e90a10d0747d4ba2a7f2b5547721d4547cb920d4746c9d9e845c7ca346c754ad5d8eaa408a061e49918d2b4a55b1c64e474cd11c7b57c4b21cdd29cb98fcd448535a980a6073f43d2731a3ab58f639a5a8d96641a3e9b) (k 7 19 0x14749d3fa2a4e30b0e29a0e9699a3390a3ca0c93ccd4f54c4b60e8ea4ea311c3fa2c878aaab4fb43d1f4d4850fea1a82aea5a54a1f1d4c8ea23b554f4b54cd3a2a4dd2151f13f86a3e30a9ca6ad53519c31a5c75031c9c7525d3386a0e9e92747d1b4b52147567a182aa9cb125c651d66a831fc0a70f4b5271fd4e4ba66bf9cc90a4e9fa367d8e2838feb3a3a1c9b)))) (br 87 (br 139 (k 6 13 0x4a58583abf5d5857595a269fcb43ecad694fd63566eb0d0a7a8ad54d504a52a44987b2350d419664f89fa7803294991c4552a4b12352f4a65735) (br 151 (k 7 14 0x29e9da8eb0d7450d5144c8f3d54d2157d6722e9e3ed524fd54564fb9ea42dead3450ef3d71571554210f5364aa8a89ad43f93ea508b4da3e9593e529ba9ec743f94a8ea3ea7a86a2a8e3ec8b5c90f35) (k 7 16 0x13b21d4325c7f29d470caaca52a8a564fcad3b50c7b21d47374a75c56ab6cf4a504b1f48b4fd7156c9b2ae864fc742d5514190d89946afa861dcb922c9b43c23c75573f3750f47401ab5413ec8b2e54f08256a9f679da5655d352e48b46d7726d6b16a4d916832941fc8d4a87f52a8d3f1f4b451d0d29cad44e5a9094f54a8295aaa27d365a94a21aa096a5291b3b4853f52e8707))) (br 89 (k 7 20 0x9f14e4fa52aba36a884a8ee4c92e9f95a763364e041d067a4ca7693a14a58ec3c3fa1e9092652a564da66a787f26cb925547052a54fc1d350ce32a0e7f25c8122d3354cdd4a47195906b19515a95a87a82a69275290a0b0a7c992568f0d194a5504254b958c83264714f9632b21e6b17) (br 147 (k 0 0 0x0) (br 85 (br 135 (k 6 23 0x605296b50391a9d41655553ed3b47d214bca942aa2ae857e4694a06a756d3b4bc972a56b3d294091d0d5b9ea14a5538a98fabb1d45c95) (k 7 19 0x3aae4872748525461474ad2c691a3a37a6c2955ab19358e871235632b4954f84393e4b92a468a6a7cd4a8d0e8e792b55746d515752127467254a54a4b52ec9faf93f51543085a193ab3c74a550646a723e53d1f5394a3f90e3a842a9c952353e54858e6a528fea7255068982556c5d55)) (k 7 21 0x5453d0434da469da824c9523d99a9ea3a10e3ba551d4f486a6a288fe37ad69f94a9b2a63e9f44c556869092a299451c67e8794a8e9ec6f25c9b50589287215756d57c4f6a2b6abe9f8fa669aa9d2d04617d2f43d3f1324a9fd331d4712d45aa829ea1e9b2a50d438b54cd4e04b52b4fd875ac6324d2a7d264fe529f69e96b5f27aa929d3f07))))))) (br 84 (k 0 0 0x0) (br 110 (br 93 (br 91 (k 7 17 0x2aa5aa531357d3b04a8a55ad744fd6aa095b554762690cbd494f535555951e4611d50948c9f4aa3a5055552a425466a2ea37d3d494f46b5fd5f21d4127d8efb15ea38f69e95a908a4a7afb97a7e2b69b2d47f1ee869da470f02e5293d948119193e5aa9c5390f4f95ea08a597a7e89a762856a8489b284971fc4aa52a48ee9ecbd094fd412d66707) (br 154 (k 7 16 0x12ea390e3baa652d453d162a09261263b9f53eb6a7a8ec7ca72053316a5792e8fa665393f276af53c773696a8fa5249aba9f26ca74cc973e8f20a3439272d4f51f4845886a9f26eda21d295753f504ab2044d2bd2f52c1c1552a4bd3626d6a9fa3a3794e3c93ec7) (br 77 (k 6 16 0xfd6a90a5a81906871fc63284814cc9395a5ead92e2aa86baa428e9269190284c3ca4a7a89a96a7ab612d94a7b5f0eb094fa8699c1c1c52aaf21ea7) (k 7 18 0x255551f6aba9e3ba82af4b53d20d33095a0c7b1e4aa43926a08324f882c72cc40d4e2992641a2613f5d1d53d4763e23b234ae1e29f5131c50d55234cd2d4753d97ca4872c45318ca11b493154971e45292b091853d554a7839fc2a8fe8f8ab1f496a7e84a3e9ea1a872d60e508de91841ad455a554121c8163966156954f54f25d5e21b1d5054f43)))) (br 88 (br 90 (k 6 15 0x7d2ad232843ecbd7e3d9264b946539568389fabc8746e2e99a469b10e49a56328961362aabd072fc47c9b2fd3331a2e8389b2b3eaaa369333507a97a8e9994e4ca0727) (k 7 18 0x331f41c7d20c6f0ea9f18c2347544c63a38a8a555a4f9728ea5c2aa4a9064fa5e2e9e88ab343c26a665388eaac9387a94a7a96a6a8e8fa8fa7c4526516bf13e5994ea306741d26559164d81890e86aea7d4184753e1e4fa3a45c875355328e0ea1aba9ea9e5397f472643e9f69f0a7d754b0f65e96a0e94cac58e3f1d9a829d173f9168993e41a3a954f6aaaf)) (br 83 (br 90 (k 4 9 0x10eb725c8b2545546d1f1847d) (br 91 (k 5 10 0x15b5552959c05a52954d48ed55495761e91a529995d435355551d27d4a1552a8b) (k 7 17 0x43d2686a0e5997e3a98f470c49b1cd4f08d81aaa27aa391aad285558397e8ea3629e56a34a51cc7f21e3eab49c9984193a1e46a3e2523a9734728f559ac5c8e89ea349b4fd432532752408d5714c93a3a3f75544a1a3ea4a52956394687c8c15a8d1fd1d1ccea4da525093226d2a4281ae3e878629388ab9285165994a9f))) (br 143 (k 7 20 0x2b49f20c7158d1d2549345d495053fbaa5e4c95a4a845a4d3f27eba2563a25295a1895264791729f4fd1d9ab1c2153e50ac64aa8d0f0870ccc735a7a2fa96879463b9060774d68ea34f9162e55605e2e0c2bba2f2b5b50738d75412151d5242775125c8d58d1795ada90a0e8ecd4b9084a149f5c8bb3d2b526af49c265331dc8359e5eba9564750951a1e45afcb5) (k 7 14 0x26d1341c9f1e48b4b48553457e5a89a964185744c9b5353bb6a56a8d54b30aed45575b4fb57a0e3b92e4da94265368d8fa30ad44ad074f55e5a9665b98f3504d285511cd234bd5f6395a44d6e5a88d5994b33))))) (br 93 (br 91 (k 7 16 0x25b2f435292753fa7a1a4bd322393e5ac1cf50f30f48d1d2a60f27741e5e4ea3a879ea91bec9192d53d79275292933d97a3aad8a296a8ecf52987840cbc5b434472d48725e0e4fa6c1fcf64f96a47473274991e49eca61ea7) (br 135 (k 5 9 0x9328cb307f4ba82771ec97265475049d53d0c29c9f284819f92e4e9269b) (k 7 21 0xef3502f4c8ea9b44ca3274978ee89a9eb6abe498fe959567a93e40a56898a2408ea8f9424c9263d9c52911d1d1fc9f4a85053d5263f2312ab1a268ea5a5453d475354b50e4b8c72f53c43a7d36c726a3fa824d9324f84fd0e4bac64e9eaafc8d5b14c77254c710e3b942ab0ce4d93a15a7e3e818f6a72cc50c7f21c995dd2b4ecf68f93625295274a4a6d359784ccd49b0ff1358cb32d4a32753f07))) (br 78 (br 82 (k 6 18 0xa4a824da7640e552b58d3f09b38a565f8b74c902a9a834d47c9f4bd33204b31057b44c992debaa9a9a49eea958cab08f24fa1b1d) (br 122 (k 7 17 0x29c8d5451341d3320d4e59a7e93a5e2347550d5d41d3d3ed2f5b9324cc573ed1b141aea4f2f2657f470bc8326ca72872346d2f5ed41204799e853aad7724d238fa2e93c3c458b28da46538ba8f89391a671ecf220d329f13f2b) (k 7 17 0x13ea75465b474ad2f4750f47c2ccbf5ac87938a98dc793ed674fe5a48e9aaea8244e3a4ae0e4d9f68ea1f5f21f6d27f23204a7a467d902a0add519e88eaae3e24e3aa468baa22692a7922d1f4ad5d949424a53375))) (br 83 (br 142 (k 6 14 0x28e59a7e4fc9d2328f1356cfb43c999599faba4b8eeab51e864993e075134e2b1aac9f5866abca4f1f0b1d0d5b4359724ce2c75c4fb43cb321e9f4cd214691f50d424da36585719a96f3d) (br 135 (k 6 16 0x14d1ed23a4a9681946b5a8b2757457d532de8a5a91a4dca54128b1f50d1b053468e65a842a4294abe8d2847f1ccb55597e1e52158d1fa183f946ba96a8d1e55d4a56f3d) (br 79 (k 7 18 0x13f11a9f93281cd51b0fe7f24c7b16c1b872792956e5a90a3a907271572d27e9690689c1cc72fc3d4fe46a5a234831ed03839075b9325f936132f5294b552d5d214a8d149b4b51b89ca410a5a8ceb320c9b83aa291a373d28a9a92a7aa0e075351cc8326d569397f1f) (k 7 21 0x9ac7d070f62a27125d1b49c3dadc7d5de9e468ee49c7728d032ccfe48c7740c8d1ee7e1fe7a28659aae0e2ad3d48c4996ad6a42aea7e8d1fd4349d7728e3e28d7e10781855d36263ba3454e9ebb91a8f9ea308ee950469727a872469ea5a3baee81aa6938f65ba4c5c9cc89a8c5cafcea11a52cd4a155932a290e37946a1aef1f40d272cc559fd071ec23ea1a4e71265071d45b4398e3fafd0747)))) (k 7 18 0xf54fa1e3a93697a5a9ac5c8b20c7d2653d04face2e5a8fa4ca5e51cac28f2f4b48b4753557d8e9e9f68ba5659ccc2427d26ca12153e25e1e45a3a999264a899a2a6a9e90a7a8ce9f50c8718cab4cc2693e89c745311a8ba8a45a8e5a932a08b522c854f8a127d4144e3a936384daad2f22c17c75334ad7f1f))))))))

set_option maxHeartbeats 0 in
private theorem p4_1 : ClosedState 117 238 (0x10000300000000000000000000000000000, 0x248243a492400000000000000000000000) :=
  (br 91 (br 108 (br 139 (br 137 (k 7 22 0x34e66baa9690d054f465292820aea2ca75c90e44932598b148ab266ab42b4ea349624cb5aacaba4493add5b6ca408db2d2c235d6525ca92cd71274ad99972acadaa78d79395e0b15855929d5b9fb1aa5adaa79036596c341729d24c87264d32454b2a4752bc89a391e96a5e5a947295ba669162c9233f1ed5b2e49328cab1bcaf116b529c8f2a52f465af25) (br 131 (k 7 15 0x4a5334ee669fa3253e5297a76a5a8e54c894f88ccceca24d6a506eadd037d366635e525aa771513a316aca9ead1333aa9edd206ca5994eb0ada2b4b15844526475234812ce2b2d0a591ea8a9e9fa672d5b4b329ecaa696b0d) (br 134 (k 7 21 0x5468e55902a5d3cd3225354ccb1234b52b415e4f916adcb54d465335b4a7b2a4e2473f4ed6f2bc8b32b33574b15a8b692289334b91dc2c666b29733f53e6a4b53f4d53b534b52a64ad700b35c93b9a7e13f9a95a5ab5c7b99a3c4ca4aac8993291e26a915644d1956566912548776e8e229b46c6a96489a44d2243519519584992c5335c53a4b55ab3) (br 146 (br 107 (k 7 18 0x13e97acab48ca5195691a5a9106f3b94e4fa76ada469901aa09e4b31fd3b4647b29c8f1029f28d9a9793b4fd2f4d4da115674ec652e646a509a478f2adacaa09d49da5f15087a76b3ab6a0a2d272bc7f13f2323d4a498da08a918e67729cb349d3527c6d4ed32dd13535adea0a9e51a469da8ead94eb5) (br 151 (k 0 0 0x0) (br 58 (k 0 0 0x0) (br 90 (k 0 0 0x0) (br 71 (k 4 7 0xd73f2249334c3ca78c8eeb792644a7c7b) (k 7 19 0x27e399b52d2ac6f595221e48b4e87727c555953214fa3a821a8ca8ca769d21c8b2a64feca910f23993a40a7d66cd252558f6439169a8aea6a36a76911bc872744d2da811951922d6669805a7c37a6a8b25d72a5081c4a6a9190e4c9a6319263d95e03f926a0a32b334a7481166409a64ba953e1ea32abb4a36a4eb32e5231ecaf21c7322c9724c9987b742956689)))))) (k 6 14 0x1296ba9e56a76add352f595331ba2f91a9f13e8f1d52f669625496a14e9d95248cfd4f59d656bcd5510a7194b32759a4495b2d))))) (br 134 (br 131 (k 7 15 0xcd27469374b9234752ec990ada64b329d45a39451d4b95f48d6368643cb42b6aaa2cec35d1659926b6a96c194e5dc642b6f2a7a8a6691b2709fcb5433a90eb8a9ab694e0bead25d472ed715368a46ccc478f639946d725ca72b49f2748d939265da8eb5) (br 147 (k 7 16 0x15b19ab0abe3aaceadccca991e9fd3c4e95ad2aa2b68aa1ba499a66d2a55153a6a54e9f550eaa793e5c8ca153a7a64b90f258a9d5b4503a5c902a6a4d4d5a55153d8d54d3360c3a972a6aa2b6d1ca5a8ea9b1ab4a66ad9371d4ea6aa285f8ca48d1d4f27c9d4759b250ee2664691e4db5c9317ea7a2747226ad91aada893e0ee3d94ed711246ab4234f692ab6d8d1c9f9f8659d4892b49f2353ab5) (k 7 18 0xbba769d4d6ab254f5332b55f27e9daaa3aa9a2d95226a9dcfd6a5c83349b9f8ce3caa2b2ccd6d8c95a90a8e1d46d544554fd3b154cd6ea42549734f2b4659ba40a9b334f422d1456a9c3dac28d2c4a7464bca6c7b224349123299b3d0f7459f8de2353da793eb505a5c9229da9a5496b259183aaaa5896636aa253a8a0fc4f5aabb3f15f9f95fa38a39633f1be8a1b48b5accc48d325c92254c9626d7))) (br 129 (br 146 (br 90 (k 5 15 0x7b3352f25c9b8797e4793e4b916498ca9926a7509a478f64faa497a253d49c9d) (k 7 18 0x1239fa9ad7129534879fa8655c3c319564f88b2f49c55d3f6b8cb29c9323e1e919760d72a95d364a45f5fd234ed5b23d3eb2a649d95687ae42f6a1a6c18a9cb3878d7938e609b43e9ad7918cd2ec772cd3e9d8cd27e5e47972a507b22dae2691e7518b9f926438dea9a8691c3d6710fa1aa2aba82b3cbd134cd3b49d9a3aa7489)) (k 7 21 0x14aa2a82b0b2ad751d2f49c9989091aa757c9f23d4a9d8e265ac25a8b58ca82baa4620ea9c4c9fc9cae9032f4844be66a9a42b1aa293a974348cae8b256c668a13343cad1e6ca651b49f0d2b52767a1325a94f195456356cafcf565584bf4edaf3f27b47505212e413f3d6594aa3cbd6d49e6acd)) (br 154 (k 5 8 0x474b9534558ea9a4d9ae97a9ea513e6b922b4a3acd19ab5) (br 89 (br 131 (k 5 13 0x48448a1e4f94ea6a8a9991e9089aa744d3b52b353d55454d4a38a7a96c5541) (br 137 (k 5 9 0xcd2452d2b53324aaa86f90c752949c00c954a2459a13245cfd532ad5ad7) (br 153 (k 4 8 0x5fa8e56a9e8aac2b8d4c8f) (br 147 (k 6 14 0x4754aa72a4ad4ec8e97e94ae23fa5a9f8a5a7a8a66953a0d0c2cb0656e8e122a7b351d4fe9a96a829da7515554892a44c93e4890eb3912a7a96a611e9d90ea52a48926452ae64ca74cd5164325) (k 7 22 0x13f5953d1bc87464dd4a4cd2e49da86a3a8290972a8a944e80957e47a74938ea9ea8a82c0912caada909225c86514c4524ca712908b4d2acd247a754129ab927e40973216695253cc193231cfc6b458a6379564c85e53a9e948a748952269830ee9129c875b59a5c951a0a97532a69090eb69724c8a7472254b250a9c94912b4a9594b1a1a7a94ae315))))) (br 84 (k 7 16 0x1414f53348d2729d752aab2a66b2aaabdab644cfc9752e26b6a329eab40b16bcfd4b89adaa5132468ea22d72578b9528df15143adade91aea99aca2ca265591208b2e67ed727453e5e9da3c8952a7a8ac94294da44a7ab5) (br 144 (br 79 (k 6 15 0x8b5957352c614b49929ca9d149315a4cc553f29e51a8a9f99a4ecf42e4992261e52a772517ed328b23) (br 69 (k 7 21 0x2831d56c932acb9584a2b358d4cd2960d6d3746f574a1aaacd94e49aba99a9a2f3414a52d1af334f48d6e8655149995aa54f4a72748d66856ccd458ac1c5c5723899b2f495234ec4ed3f27555a1aee1968d275952067a97acaa084c9368a94a469ba91d0e3a15d635795f68644a7aa0d4cab4bd6524e4b0f) (k 7 20 0x24b1341d3b2beba5d55f28d4148d36a392e47b769a5b4651cd238aacaa28399a6a7575634cc6ec4c6f2bd3b4bc8f8ea94898a69b67e22932339965fb352d0a265a353d026cab5f9964494e3c94b0f4cd134ee4a494ea96a3a9d))) (k 6 16 0x112a98fe5da9b252d4a549d6704cb345397297a74894ee4aa28a7a8aa722daeb38ea459722293a9d9132518d4a5688d22cdd5ac8c132a6a7645b753d2fe4aa295a5291aaeb4c52a8a96a7b07)))))))) (br 102 (br 93 (br 135 (k 7 16 0x79948f67ad4c4dd6c9523d5f4eccb312bdabea0c8d2f41c5255b41d474f48f94a865689296aa295b3d97a762dea2cf4ad506470347451ca740d2f9292a7aa769484f92a94b1256d3c992e64aa86a2c94add067f21) (br 131 (br 79 (k 5 15 0x12f56d1926c731d48f4fd5d5cc4b4a9465a8e63f91e9da64a52744fe269e85b81a9c97) (br 151 (k 6 13 0x25ac3a8647abab0adf8f4fd7b0460bc8f2b56a969354cb1c9d2c24ea8ea194a9fac6a4963a2c842656151d6323e8a5297b9a8fb9e9634d56b03) (k 7 15 0x242438febda555140cc76247b4f4146899224ca548f1d46d94a96b53ec5693aa5825a555f28d1340d4e04d99a9e55a55324b9354356a0ff357dd1c1dcfe239f65a9364e83dadecfccd8f4795f81ddc3f94aa5ac6bf98e5693f2954b2ac8f1ccad5a9464e9333b))) (br 107 (k 7 14 0x9fd0c3767e4aaba94c4cf54f5251bc1f9323f9263791f334957b2d46d6341c67ea9d45411033d91adf0d4bd350adaf9234794129cb51bc99a39361e47128aa72048f16aa28feaea55434953d1022ba6c7715a4d91e7f03) (br 83 (k 0 0 0x0) (br 151 (k 7 15 0x26e9e47a7ec74849293351d412749f495232659655c0c1bcb5a8a65491d5471dc16b5151d3f4aaac0ee3fa548f27e9e4dca58eaf94108b612749f4a549294b54954781c4d5b153a7a4a4b686aeab68c89b144cb26561514a4a8695294b58195a474a9a86adcb5612946751642fb) (k 6 17 0x1563fa429da54731ec874f541494cb0d27aa42968c692902971bc3fabea090e9da429924c9f11e104ad2a29b2ae9e9e8de8ea8ea18b513f252ac772b4f508e37ccd1d12a4fa824cd1e273f)))))) (br 83 (br 158 (k 7 17 0x94a6a929aeb1a8f3f23c4695f54cb540d631d490d1d2d48853c8f90a8e751e519244b5568694d481aa7474fc1d1d10e7a96a4991a9285940cb53d54d58c1fcd6699363d96a56cfd214fc8cfb0f25aa8e2464629f23504ad57d53464733d49b2d4ad9197ead926a0a06a9a32750ea8cadaae8da5aabe49a42a2ca53e21c234918ca5249a8f25515670f) (br 148 (br 135 (k 6 13 0x11926449a7cb340c551b4595d56da4a334d13ea98512cc792c75351ccb48c5fa8f4d9f851d3c9526cb354cbfa4c9404d5b464f21193c946478ee6921d2a908ea2469f49d6557d6d4853224d6b45) (br 79 (k 7 14 0xcfafeb7a7f1735d072fc459ae4aa937357d2d52e2ea796645abeb1cfd474d60e69cd5035b5175e49d4b54d2d64e515255348d4b4d789d4c51c099aea3c4c7f4fd2a0b6754e8379a47716cbf11d4a7b04b4f2951ccb52448b34e2e524b52548d4b51993a4c8ba262caa2ae24aaa3492340273f2656d52c9551e2f25a79274844892b49515ea28aaccfe3258e5b23) (br 107 (k 6 17 0x1533f9222c91a54dea49937171e52d515252a71350d7713545c7f1e577a7a7e4989fa42abc8d514d4937aa269507f23d23516e64d9323792aa3c0c2469e1fc877a926469278ca4aa1aee81a26b3) (k 7 19 0x99cd5634b499a9aa48778c8e6999a6da9273557caea4ab9b6a998b36554c9ad352d34ada24b4f44d6d5fd234cd2d164b546c5c45afc5de6a81a32a1ab6a9ab32729e29f173752d4d57724ccb50c5196b074aa7e4947f1dd4328c7329e658bea5a26c3abe91514935985ab2307515138197f47)))) (br 163 (br 95 (k 3 5 0x4cc7b1d49f41cfb) (br 131 (k 5 10 0x40d214fd135154340d432ce9a9aa1aa7a8b3322e59b5a9aa428193e9fcb50f) (br 135 (k 6 13 0x932569248a96c0c9436b27929baa6b2f175754540c9292352b2ea1c851d08765cab92a8a56a073f) (br 167 (k 6 14 0x12105128c919295a9094aa89519ac5ca9ccd4344d518687b92913a6a5aa1a665364227e8a4889d519969a830d4c9d5356727) (br 122 (k 6 15 0x44d51a5a6a6bcfd6f24e4a86c5c65a554d2e499274ad0ee3795a5a8f63aa7c9124e266982fa44952748759c9c2933f4a91a92a9ab3a8249d176349fd356d515254fc8cfb) (k 7 13 0x454d545154b52ac9d24a9921d4d524b51d59613e992d4755254d34e2634e861fc8d21c932ac282791d53f672d45964a93abb4b5267e99c4c6f8b9f67713f4c93a48abe1b4a2a3a792452a45d264fca294a4ea3a69c9d2d24d214f96aad)))))) (br 142 (k 5 9 0x1673f89a6ab7b5c3b9d543584992757986a4727) (br 86 (k 6 16 0xaec6a2e6e8f65f9e4455b5211341212ca2e919366ea2cea3093365574910334fcf24e8da3f8f693a5445845a261f9d4394fcf21e45111d3f36a8248d532fe06b1d14b5) (k 7 16 0x751a58957cb91346d164598d38babea791acb96545e7f3548d5324f252969aa0e91a2e5ac349523286a4b5d0b54d51954c9b1b4931dd238ba4b632462a31926e1ab993f2331754c9b458439173f1bc7f5fd660eb3f24d2a2a3232ce9ed7)))))) (br 78 (br 158 (k 7 21 0x1030b340d33474d25c8c23c881abe91996a48de8eccd0f25f413ecdd3ad9418d8328cab50d535049758ca7d1d5dbdadaa1963a986a5587924d4920652b321d0348c56c8acba4618d232451e5c97e40a7e1e9d8488c6409729d93ea8c0c9751d1d97c941f692a872154cab87a0e32f214fc874ed02a08ea1bd074f91694a4697bd4b2a8e81a66b8a828ea470d) (br 153 (k 7 18 0x2874d434bf2b486d1d2983922b19ba91abeb8886a9240c4cc4d6e2e65a5e7515a6ea5a949616f51934853cdda3ac6aca42b8a5365464ea9532b1d49c115636547151cfb1bcbf48a5e4da3a6ea9427693936bf2354f4754744cfb48d2f48ac725) (br 76 (k 5 12 0xd6063c89a89c945549d07294f524689a5a4b927171eb21) (br 146 (k 6 15 0x2dead9271727ead97e65a26a1a5e40dc4a59664b8ff4f24d134bc818ba765fa7d975ee9eb991ad28b32fe3265a462ef4f5ce9a27f772c74f2fc8bd4d23a48cb97adb0f0a6abb1759a5e5fd1c95) (k 7 18 0x10f27c32b0265a2765234bf21ea4a9452a2d192c653ebaa98c2bc9941897ea9a945549c3520693dd692b68bfa3a334d50cb289511789dfc8b32cbf4fada2568e8ca872d09fb292a04db29a56d2042fa6c951d62ef5))))) (br 153 (k 7 15 0x2c765254b55151d32c86c9cd34f4a8b5d1d2448d535254d64e96ade69845ab4d731d354649506e994adb2a6a3ba32b38b9fc114b9254ab6b95ab18a5a548d465358b9965996a63a3cfb0c7485234f4978ea2e1f67745c65a92899f69b2d5222c713465234f55a4d5af2f) (k 7 15 0xd744d474bcc72069da8aa48a695194cb48e1e89a769798ea39a6914d4a3a6a51d3543cdd574a4a4a329852d17343e97192ea534a93525e96ada9aa6d471347aa9296a329aacd23170364fa2c4d5229ea1e4599647ad44d8698b98e6594590a6a99))))) (br 105 (br 86 (br 138 (k 7 14 0xa722e425996263aa73357caf0dd63952478bf2f2872d090a652d448e6a493e1524ca7d1d2c48d50d4f271275393284a5eb798f230a9cccaf1fd474b60e9d93efb0b78f63bd255f99a4e4f95e9d81ba76a993f2d7da5f17) (br 122 (k 4 8 0x4fc9c8d2251341d09574fb) (br 82 (k 6 16 0x1ac4d06291922a2a1a8b1b47327d4245a4ea88e64484a4baaa3aa3a468aa369224fc329125091a4bccd1d49cbf27e1ab1) (k 7 19 0x18e4f8e691932b14849352445c340b9565624c91649cb5493747999c5cacc5d5752cc754d474f54356d19969024f95211691ae55944d1731cb18694344d194354b2fcfb31e3a7511d2cd71525212a52fa3a1a4851d4bcb99ed5444cb31951d1ec9327c9991649a05ad5744593f0d52562909f648d274b4ab41d4914d83aae0f3339393e89c34a3c854f45)))) (br 122 (k 6 18 0x26a8d2764e5b62684aba839f6a90a783aae63cf53b4bca528e2353e4794eafa5e4cac2a2a96aac9d1d3ed5d24f0754c5529) (br 110 (br 142 (k 5 11 0x9ec8499554c72cd0d21a8aac5353ed1305393a267da5ea5) (br 79 (k 7 20 0x86a329ecd52344c9a9f69ea5ea497e86a26750825f9940eb1750481544bfb2aaa86844ca55149cbf928155bca722c9316c5f585f6a4ab3172fd2f8a841b6a7a9d1178a932aaa4e86a261e64aa125f0911735d1922d2755d514fd2344913252fb435514648b5897e84841224bf1cd4ea5) (k 7 20 0x1432950d3b56ca54d4b90feb12fd412272f54493c353f4f4294ea91a26ae85314e449d4378ce772be2e979963ecb94fcab2bd131658e10e7f4f4772fc4759d1c23ca74ed2f48d255295e3b9425054e46a26aa8ca508c6928e2a524cb9143154bc1133348d754d493454feb12be2e21d355248b28519494772fd154f566232adaae59972588ee49a4a5fcce1ad7))) (k 7 19 0x17913d538ca5d53558b5d5d284aec752527c49d2f548fe918458b9964091e4f96627d3d48d714cd2586892a668cc9d134553d3ee3a9d4a454854ca72fe4e9da86a0a46ae80ec4c5b5255b23236a9cbf2e666b186a5e44c53a264ba8eae916b1a5e84ac4fb4863a2a4bf23c892df3383912aaa4e4795e97a769197e92b5c671f658a7c7dc762a27e52a5)))) (br 101 (br 90 (br 135 (k 5 12 0x7b3d0b4932652f464a0c948d49ca49459eaaaa6a822eeb6a1a4f0337515) (br 134 (k 7 21 0x18f5f495350959997721ea2488c79eade7ac8d435d81c58e81a1c7723495a3a6aaa8a1928438e24d92a48c8d1353ab73f2fc9d24c6b891187a6a6aadb2aafa9d252568e4b9164991e302bf23cd799c9caf) (k 7 22 0xbd0924453e7e89aba7da9684a32a884aa9c9392a2a574970b4995148d9a97e51d354554993aa494a9647a8222942dd4949953576498ea4891a58897cf49508f4d9263da8e459324ab748d59c5468e45c54b191a6a25d5f7d85522d3f93b1c9d27ad493394933a398b978daa2b2a8485c53a0af3d574995a5415d8a246cbd4d16f9e92a94932d75555b92a4f03))) (br 110 (br 88 (k 5 7 0xbb22ca715e9fcd4732744561e9a9aeb3099939ae5d95f0d) (k 7 22 0x1ea267da8e4baec931c4eabaa42234934952f8aaaa24b1593b1c8a88a9f689b1d0f24cea1b53293a524551a4ba7caf07db1d0f49d3f29a5401acca724f0d165aca5ab9b0293abaaaa264a89da9e630fc8d624a78790e93893a5f1557d552572a99a866944c5551521d2993e0499db6428487f27d1912a90a4e1fa86469029f88a8c9475764a495330f50553425134cd66092cce8f2786a7535)) (br 92 (k 7 18 0x27e9092eaeabf3d87a26a39327da752712d4a92657a425b64b4722d454b4954eca9cce4e9e9475558d4f65eb19aeae89d2cc9513d22d4326d3a4aaaa50d4597c844d87a6b150955892e4d91e5793e3b8de9e97e7aa4a2667ac9d3b0d) (br 122 (k 7 16 0x21efb575610eb0927e2ab532549f48d4f9392324e1eae875899f627e4e92645c3d5d425514d67aa70ea4eaaa4784c91b0f35e42a989a6394d2748d4764f1501be3b3f27d533ec9331d13434ea9093a9aaec2473f4d4c79ea2a31d3549d158e9234d5274aa9e4ca533f44d4119caf3ed2f1f6c728e7dcd515468992fc0eb3f51c8d979328ea4ea94552909993a127dacd3a11aa72ecc72bc8b545415761ab1) (k 7 17 0x9f27a09b3d51d3b879739396599cfcfb1032144c2cc8727df6a495e8792187a466ba4a469b4af424911d44c9f684c75524d8330994ee4e929f699a12a94bd3b1540c919352c4955488d4595e5d814c6f4accd414f68e9aa32aa93eb1096bb6397e4e89d1618e97ec69233309529e8ea2847a556f274bf99ac64f0d))))) (br 99 (br 93 (k 7 16 0xfb494615444d86f4cc6918521426262aa8a92689c25754352183891a93477d9d4b6951848c2aaa1aa187757c8f1fc9f7da3a9504a51e3492b3f2ac7ba7a8e1333488b5d53523494449430d89a769a899cbd735d72a554fc416051522b0950d138391348d3d5355f21c9f41d257dad402b1551d4d848a229aaaa08aaa24514656a505534851d23df6ad) (k 7 19 0x127485232bd514fc7f5bd3325435a6a96a7a92d1d43105812349f1656d25e3d92e439163f9f64c9724a91e4bd212bd2d3eca7a4e97abe7dccca7c8c4bd212348157e0ebfa4f43568278f6751fc99ab4b9a38a398d2f41c7323c7f4fa3a475671512a9296a25a9f484b98a8b22a2b69dc6b99a468e96693)) (br 107 (br 138 (br 139 (k 7 15 0x1750a6d8e9ea7ab75f2ad551be8f295ec29b4fb191abdcd4ad2c6a6a4e9acb455a6b2f1269691a5aa6a92a9e53d3527d665192f3d50f53cb35581f37cec545632c4ad635095d49b276dda48c4aa2b54ee4ab0a5b230a9374fe56ace47962b194d374ada4a5a97abf33) (k 7 18 0x9dc9d2510917eb2ccd5d4953d2ccae15b234f8ad93962a94a4a3a0ea1a6691a5e488751bd1d5d48b2bd529e88e8aa57a848b6e840a44a52769792693a668b27cbb2c645b1e3d93ea756c848d276424b584976a69625fa4257a7a6ea5b4327c45acc933369d9269797e84a7a6ea5b3383ac735)) (br 148 (br 90 (k 7 20 0x1075752558d4324446a6639a4689a6acaa8e89a4eaa95edd5d551234913d5122aadd58c5d450e691a8a83a4a89946578ee459ea4891a9f14741caf574772348b4be7f3d286bb112aeaaab1963a1957a495e5f93b9e89b29ca323c992546f27c8d22caf2fe4b03) (k 6 17 0xa4cfd558ba453d514af2552f2ec9f22625526a19469294e99d3c8f1fd3f6247b235774954327d1907b4d4abb1b1aaaa4ea88f2a1a2513458ae92aaaa6a9ec84b15db7503)) (br 93 (br 129 (k 6 18 0xde58c34a14f45cd795254d86a4aaeccc8f1ed5b594a9ab6a3cf67e3797587ad42ef3f26d3b2c54191ab689a4257ab55f03ca827f54c1ea8eada1a3da469ea773f132912768f2bd5b2d) (br 134 (k 7 18 0x4fd2d2c4b523c475772c47f9f91e37ccc92837ccc7fa7a7a5aaaea891e3694a408eabb93613679224ab255329dab525374b12a6588755857d54d4da8ab22a3612454953525a3ad4b0bd426d532ad4f3d9fc8d6f02d90a5a3d9625a95f07) (k 7 16 0x19d4a30b746d2bd4524483a9229dba95494f505748a825191e898da4c94a9092a0669ea76a0a32adcfc0e932a58e93f1b67ea1aa6a794e510b4b11be7a4cb4723575214651d7aa0ea91ba49a324cae69da9a9095e7aa5b35))) (br 88 (br 90 (k 7 15 0x10eae8e69f91a9e94e891bc7b0de9b27aa394214e50a1e1fcfcda84a265195f034bc27b5b5251e10e479cc8d4f54340d0f5393f8989aa248d26546a90359d50947a8e0a791cf52f424af49d13488c236a7c41d4344d236ea8a5152756d3540c915748f06f26d074392247cccaf868017a91a95) (k 7 20 0x44cb94bd4fb2a466525433a7a379199aaaa3aa921947b4a89fa33331ec8f1bd4b0d0b31ec992b48d1567e5f8dec6a12aea5e48e7a87bd445c911bd2aa8926a695146c9d6343d43424a6c8d194bc91cf51d575ea1129f8531bcd70d2351d1554aa93744b51aa38da1d5356e891a1f5152a8c58d2d54c6f4662e97a8687a3a89a06af)) (br 87 (k 0 0 0x0) (br 83 (br 158 (k 6 14 0x474dd464ad2d4933d46f545415d48d495525189faa47b0f69f26c6f19d0f5a9bb234d45055aaaa8637aae9aa4a4952351d6a50a1f03) (br 135 (k 0 0 0x0) (br 153 (k 7 20 0x9589a32a7833244930fc7317c7f86a8aad475251bc29a89d155a369223fb1a511d4814d46f0aa569125992245aba8d4951986aa4a1089465538ba4add09b44a4a3894a46a26478d61130d3748f2b52a5092215b3f23c6b1148d575521bab2a26bba4aa9cfd8757d2753d16b5) (k 7 19 0x932347316d2553c9faa284ac60e73f91bd4b950d3e449024692a499517aaba849098e9223d956a1a5aad12aa32a6dd29414d869bb3f494a6d3e46234892447328e4ea1a6a27f0d575634254328e06b5)))) (k 5 12 0x23aa99124d51aa926c8b91655ade4891348ab26526c955148f96a3aad4945c92add))))))) (br 89 (k 6 19 0x2439565d195644150d274ed155b50987a744ee1e2b93ea5505354745262aa0a6a52ac48ea824d94b33) (k 7 20 0x6553b87a5ea08b299a7452ab51d1153ca52a1c3d8919d272ad6d6555f4a5155053a9d9129995a8ea2c2c5150fc811dc7b5052d4d527a98879ac571bd091ee762765e4b81d53a58a3a8aa5ea0a924ba6a5aa5a93d6c4492e3dd1c5ae5cc62e4a54b50750535424b551a7c1733bc9e8e3993e51a3b0d)))))))) (br 105 (br 99 (br 148 (k 0 0 0x0) (br 86 (br 138 (k 6 15 0x4bd071ad2d3ec97d0ca49af3b29e3e91aaab5a2e9688397a4e45e565b2669daceaaa7a8ea4693a565f94945d275153f4d156b3) (k 7 17 0x1274ed2f3ed2349d4e3597e599069da3297a2644eab3f0ca41ada7da76aad7489cac939f689a2e95a5f171ecfb2fd5f54d2351d2b2467dcf4a9aaa7da568b91ab2d470a08b655b4bf57d4727d3d5452b4ef3227cab5952f44d33546bb2d5248fa262154e5091699922ab1ee46aaa4e95a76229235cd134ed554ac8349d3e32844b26d4942a88eaac93f6549d3b5562f0d)) (k 5 19 0x12b5d516a8aaea5a4e9d8ea47d42b6a6a5c84544e5644c5c9747444aaca70cb2325b5d))) (br 134 (br 139 (k 7 20 0x2152b46d4b49d3b4b54d4d46f245551f4591153f1d4429563f8deaaa9c51b5c41935091d4abaa49495b5414645f9d95a559373364d55089a92959fc6928d275295a4d957516b8aa9fc831bd2e0dea52ad2d214dd3654e0a54d4fe2fd44a74faccaf) (k 6 14 0x14129cb31ed335346311a4fd4a9eaaabacee3627e56498baa8acb91b5c8b065a7d4360d232cd955386f2fcb34ae672714e19653d7d3e35ccb4d49d49d759d8ad55c7c555565797f07)) (br 84 (k 6 14 0xf6af4cd1926c5067e7da662772f8aafd072cc25e95892834f9063e89ab692b464fb438f71d5fa2649a46a545ca7) (br 89 (k 7 16 0x4ecfb22d1526aa0a928994a8a94e459f6dd1354c95a4293a52a2a4651353a127da7c6eaac20d0e5fc1c4ba8e0c882bf9564fa12aaaa2235659a93a5094b5f22d3b1cd3f2ad191223691aa7256264972ac6f1fc9d2b4a1a39194ae529f6e9335549d4ecad09929cfb6e91a4e85d594a5569135f0371fc6f274996e90a449062f8dd53a7e2b17) (k 7 19 0xdd11d375354cd0e83afcad48c8f94e8ea926ea365545f5e4fb5048509d534fb8aab54918584aaa4ea827da95292fea0922ab94add9594125697ad6dd424fb2166a23eaaa3b15205271d56b3ed4129a9a8eb2b4fd7948d6b44cfa93a52135aea7f2b1279a93a8ac7d5544d3205f2721d13458377d93547d2353b754565a7c978de8f8dd9a856cbd4d5bd06555563a9229f85347c6f44d4e3fa8e6b95f17))))) (br 99 (br 107 (br 90 (br 134 (k 7 17 0x3d441a892f1f5352b44d0348c9122e1f9973f25c6d29c738fa0621e563293e20c951947329c9f1bc8523d3d32e46a913b41a9eab92e4f94e298e632d8925e465159553d5d45e668195e95c644194e4fae6448e64cd518b92a6591a83a5681cd4479968f8a8a3d1f2fc623992f27) (k 7 18 0x855520d1f2bd3f0f44d50d45104914250632a7e4490a5793f40ca96591e4f95653cf5272c6baa4e3699655a7ec8a8a57aa28494f4d10365aa247a4e83a5644a12c892a8d22ea6a5644aa2c2a929e8449973d2142d54a4e4a84790a65aa47b2551af548ca8a129193e47a2e425525392a45d2b48d4d46a4f15)) (br 122 (br 83 (k 6 14 0xaea32ab27c7f4fd4d504b36354f46aaa21575868fe8aaba16d5b174742154d285414655554d73234ad8b93f27) (k 7 19 0x544ad4f55d21a49c7d5753ccb23e76a392e978a65688555a4f332bc2fe9e97f33a8aeaa79564f8479795eae9bca8aa6afa9e5468e93a829a95ec6a569f89da6b51555415b48f524a3a928caa33308da8c9caf4ae1a284999029495ea3a9e8d54d2b2ce9a62d0d2852fae859a34530c6a12444727cab56c5c97a2e65a5645d2a8fada1fd1754cab4bc9f569261ad1721d1f4ad1b09)) (br 86 (br 138 (k 6 18 0x99d24b953d3b2556b48d4f4cd4d1b612598c28392b4ce2e4ad3e9d9fd2f11ea69669590e8d22f2732aa691a33a1296abaa1a66558d6a7) (k 7 18 0x539332345c59a152b5549158cab0ce4aa344294e95aab1906b539228fa7642a2e59a6646c9c4ae8e97a7a8988d25cab2a90e752448b93e452869ed750d565195b6ca246a696683a267f54d432853b2ad19a28ab29d172857d4ed0a287092448529d3b49c9907a8d2ad2b2d2a69da46a0abe9592aaaa8e5064e9eada12a91cce5a12aab49c8f5546b27d4e50c63236131d)) (br 74 (k 7 16 0x1090549762e53a675d49d2b5854f4a46f4ccfea1a46979439395653cb45985b2ce2e439563092b2051f8494e8d24695aaa59a4e9dc7437a660b64891e5cc5c971eca3a26aa95ea8a3a3d9bc17a0e9929cfe5589945c911bc875493f4b4454d4212e5511255929c6d1851b0d) (k 6 15 0x6751d2b49d2d25d6d2e53b2aca753c658d61f8ce308da7516d16e2e399263d8b93392e55a3b3511e538de5992ea390e8513555ccb4ae8eae92d89956af))))) (br 90 (br 145 (k 4 8 0x4129c6f287472bf1f151a3c552f49c55) (br 151 (k 5 13 0x3f08795a075d40d4b51d554894fa28ea9fa13353d451ca91ae2a8c8959a9123aa3527) (k 7 26 0x27a46a9e1ccd54b425553d50d419423a8de8491ea797e7aa9aa5aa6448a6948daaf98c8fc4c57c0d452064692b2711ca94648ca52a1a7a8a88a8d32b18d5f58d4ba3a66a2846a1a8494233a9236916958ca4ad8c4545450d1931a564cd152251a368ea4a8aa878f94323d294548d54d2b15c8b47d3393cec46821e8e4592299cd48d8fa320664e89aa693))) (br 122 (k 6 16 0x13f51d6d44d16af9f68693e5f87241a1d270fc634f54d4a44f68e4aa3a86a261532b5054f978635054f2a64e539d448926a7a82948874ed4f4be569393b24c834593f7d94e8d) (k 7 22 0x14f4250e59a8299af2b1cad0310efb5b49ad25131234cd095048b14cbf43a2649ac694c7ca1aa6a4a56a797f2717324cfe43a7c634653d5355f4fc21c6122d19b2887505039a8d64ceba4994e4faaaa296b247331bd651ad5d2bca727c11b332652b27e76918a71f12347475194fe468d2488ce5792b4f85bca6959fca958e6653d1d2b0d)))) (br 101 (br 135 (k 7 19 0x13d26c931bc2d514a735caf424912551b57d2f27a3daf6a393e5794e4e9165364e49bd429d5162646bd9063ed5239a865aa32979af3f24e539166ba7ea191ab3151919665f95ea18f524c24dba918af26c938aa55412cdae0bf5aa833b93cac14f3d4acb55ac952664697a4ea1a3303) (br 95 (k 6 19 0x2329d23ca126c2863e9fcad453d56f5fd335550ea7873978de41a2c23a9dc9cf61bace4eaa45dc0ca7019eb6a3c9cfb31a36218878192253a3e9f) (br 83 (k 7 15 0x954f46f12296947033ec5196a872a61aa78de16a93a5a51952d7819168aa532311d51cb323e4e930fa206dd246f51f46f24d134a5223d51654a7c1226b946872655186a2a26b3f53d4349e8e9489ab7545454a94fc7caf) (br 87 (k 7 16 0xbe565d96d8c98c9d91a3ea3244a0d094a90d255452d53f45a267da1c195416950d4f46f1fe6a8ca264da7ca923e4a93e81ace2396a32a45aaa84a3a20c534a5098a88e9ea633ecbb20d199aa5a9505b464c6419167da7c4d53d51dba7dc0d0f2f0ac995bd6b55515515297a9ba89a5a3d88f89e508c23d906631eaa316d191fd134f91320d6a232dd514834a606d7) (br 107 (br 90 (k 6 20 0xa326c6f57c6f59ca123e569991a8aa12a2a4e7aa7689846c564649c9b86a8e9508f1be4651a13032a689a6611aa32552f26c534fa35a3ca3a1a8da66b2aa6819be46a9) (br 122 (k 6 16 0x751fe468a88e49a128c915378b69f20c8aa5295234b309191e6f97a4ea380549a7e5987f20c3ea132316d274750d264934faa40dea94364659aec4ad234f48da790e86966a3) (k 7 17 0x2767b2466f1cc8327c9321d332cc2572f557065993f090de498ce368f63ea4e9d88fccd411eca99a8ea2a4489942f2ec4ca4e998de9b4ac342647d5553e4a8ca469268aa36479662a9334bd3b47d4731a4623a2a9ea32378b689a3e9f24cb32064f86a3fa1d2251c9547d0d4cc93555414552f2cd7607652a8a8647ac68fa9e408cf3507b651855546d152cd46dd))) (k 5 9 0x22cea9392a9d1232a52795c55454d5291fd17519aa9611d1d22e4e89a7e91a32dd)))))) (br 107 (br 92 (br 134 (k 7 23 0x9f4b5170de8bcac4bc6c912fd3d146488f689a7d1f19d1b29d332ec8f2fcea5692e0db2327d174fd4a4986f4283e96c8325d332b5072652a066954f5667f13e28c97214954c9661229f20cb353926364a320e2e14b512fe6727122429565780b2652a3a94a8d) (k 7 19 0x14626b174cd2748d3d16c976e97e6351422e651d45b3fa7e229f4911b4732fc831bc5b25d3d05b4892e8fa2a8bc9ca706f26517555131b51f3a94d1bd179aa2a7f6e83da468aa362d8ba7f29c9752a7c8550c299422294613e509fca314ca7528e64ca8625d1a5590ab312213e4b9225d9b57d1d4ab1140be6a4985b58d435253395a4e7d01a2495659a34ad8a93295)) (br 139 (k 0 0 0x0) (br 70 (k 0 0 0x0) (br 93 (br 89 (k 5 11 0x434ad3743fa1e93454a551e662ea3a96a2a7aa1e4c9bca3c254f) (br 129 (k 7 16 0x4ba548f465132fca8a32a94648325c9b2fd4a4caea57a5a9a89a936d291e54ccc7b265534ac341359d97e879f6568c935a785323e664d93648ac6568b2478da4ad3d414ed3f21e46dd4a423c47a3287a1d5b50e765192e379364f50f51d2991a12b5) (br 84 (k 7 20 0x998aa57a129f9371f0fb0f525534ac9f8b6378aa95a7a2491f2311f518aa1aafe2997e21d363695b4ad124c851a1c991bc7347a6a298aea323c6b1bc63124450d49113f86a24a6a64379b5064ae26b517e51a0c35946894388a3f9362a8da40a5e8aa3a3e8ba2995ea501f86a9e878ea13cfa97a2a8e8fe2da12579131ac73478ba0fa2d8928e912732bc8723d569515e488da4a90293) (br 134 (k 6 14 0x4992e951d52353c7b1bd4d5045599128e76a0a8e632be3e4994f2bd5b5048f2fe5653ea73515a52ab2ae8912949724cad3693255c6421d1f1d47f24c6f2048f91a6a57a0e9b12a91a8296a3f13) (k 7 19 0x8769d0755c8f4ed33265534bcb5978be27a1e9faf22a35d7a8c24b8fe5691584932424998e83fd7d3f2665a9995f43084c551d4b47f91926999329b08725cc63f8879995e21d092d4993d60e4991d2d4af42473264974cd4f95887a993613695a8b632bc934251d4fd2d4cd532665f35))))) (br 129 (k 5 15 0x4ae7a6ea92b2aa25295a9f1fc554cc67424af4b529) (br 89 (k 6 24 0x1348abaa091230ab65092e4d8ae2ec6d1527d0749d514a52d4ac6ca76af9324f9568cab46f1223fa1e228dedd0de83a3293a5287a566e93ea5) (k 7 29 0x3749b1fd0f4acad4249925cb550d2f49c4195e52a2a8ea56106f55b4a50c71553452a7e4ca131d0999ac838da0e0839f96c6f18c992147f54e770d11e9dcad0e20c9b21e8f0be4191e9942556a927b1f46d2716c6f1847b4554d10cab1750694a564d8762fa5e56a5a6eabe8c88e3194d3752d5447b26447294ad16a4b8c2aba9263a9a129f))))))) (br 108 (br 95 (k 7 14 0xb354d274cd6d10655ada26aa632c355d40cb917d0343ca740a563d90f45aaa8a96696a4e9aa8e41ae68f9d55d454a74fb74869563d8aa8aa4e97a0695859c3585575154fab43748345a8a5da8e07d41ced0f40d534bc5554ab65394d1744726c86952a294f5314d93a5e54a8a53a530305dd4a8a0ecd53eb5) (k 7 20 0x4549a8598aa7eb19baa0a9a1fd3a4ad075293542c5c8b1baa750c9b0ca4292b0f2b49117c8f4f94e46a0689a7a2a90a5992a4da86aaa1eab09aa555543d3d5362a2e93ea293a4d54d4f5455561aaf10e23c9b51cce4b89790e952a50d57a0659895a7647a7a21cb351d3d9fa862a95edd4761e56858d3647a769fa7cb316a99a7b032a4a9999464ca0659a9ea1aaa31a8e3fa564995e4f92e4dc360ebb)) (br 89 (k 4 7 0x13a6f1fc612448b4ccab) (br 79 (k 6 16 0x2ec8b0ac9919c4751c9d25c8712e879169f91e338192ed474560e6329e9108ea720c4da7ab5a5aa9adeb2a6a4b8972d53b2765e879354b64e53c0c93a7e33a2a4cabe4b93a83a8e9d95641dcd1f) (k 7 20 0x2ba3191e4c94aa38a699ab73b2ac834394a938f69a9124788a4c94e5792ea8aaa2743aa5aab115163296a4dc352f13f95a4ea7936cb8feb295a26a87a7a56922872d65e53a664bc9b5d53521ca755ab703)))))))))

set_option maxHeartbeats 0 in
private theorem p4_2 : ClosedState 117 238 (0x80000300000000000000000000000000000, 0x1248243a492000000000000000000000000) :=
  (br 91 (br 108 (br 131 (br 134 (k 7 16 0xf5454b34555ac0ada408d2d35753f3349914b6ba7e8aae4a73748d2046d24469a9659c542e4b329eb2b0adb6558afb2d464b5065a48606de9f966d751cada6a3296ccc589033926656ac2ba94e5a966bd) (br 138 (k 7 20 0x1ae56a9669aa76f163ad8d73155fb08e2a79a72f51c5c8b30c258ab48151c752d69b370ad27d4a6ec840f95a4893e4396632ada229eb595d4a35848d61565205632d04d2955a6e966b0a65311463a96a3748b1dd312cdae61d3f29) (br 122 (k 7 18 0xd714956d3a568a552d72628eb41584cd5e55da68ea568b240a8e90aa2a488d27c99194a12748158b0659a265b4b9545475fd3f2cc6d29cc544c81a0cb4ada9211b3f4b5223a8d18deb8a458a5081bd3a579462894a5ad248d28437d6dae5255b58ca40ef7f4de9a4cacaae89f53a425491256966a0a9331) (br 150 (k 7 17 0x1647756d212e48b37529098c4d332cd5a5193abd204cd14b3353756b5a6e8dd9484590e299436558922ac8ada48da408116934fd33568de4f947655e9d417b414a54d2ca7f391dd1a31a66598f24491e4e851d3994ee58d52d612cd222453318d5ac5) (k 7 20 0xa5ce53356d2f172539666295b3114e4f92e3994626e8b275211e52f35d4a56c6447a66aeb1a9ca6ea48d723d334e53751d63528ea53d392d54762ca414b6b912c1d74812a55b529629980ce7e69942af8daa7b5ca9a7cbd314a74dc314a534c611c4b52849faece65223d332a54f56c7f6ba8e2bcd32847fae912538e65691a22c734f97a89a945c8ea3c93a40b1642dd))))) (br 129 (br 146 (br 156 (k 4 10 0x349aeb3aae5ca775d284b550475) (br 154 (k 5 17 0x47d6c9948c894dd9a912e47b1d54b4ed234dd5b5292651a82388ca23d32549722656a3ab5d2f) (k 7 18 0x4fd4e47b3475284b54bcb326e9d9423d96658cb323cb907ba5ab637cfcbd98a5c91266ced6db286b9dd49204a129c894f891c6a5ea52caa8a9a518629325a8eb899fa6268d6f52c6f44cf6ab81bccd34a9cc51ed7328513a98a7296a9ab6d74f8f597ca41ddae2cadab394e524655355128d4e3d9469f91659aa2558cacd2d4592e5ea54a26b991341))) (br 154 (k 7 20 0x4751c9f2caa52253b5453ea3a825ca62b09524c962b32d4754e4586c611a529633f52eda9caca9d83f93e3ba76479268d1d4991bd239896319d7528ca9504b12d53954561a4972d708b18e7eaf91e5296200d4794631e25755853f14e51ad4b32e5ae5cd5f58e8f372c72f26ebd) (br 156 (k 0 0 0x0) (br 94 (k 0 0 0x0) (br 122 (k 7 22 0x3d0adba99a3a97341235274bc0de458e2a98ea9d28c4fa945111e51ac4b56b98a11e9f8c6d73154d51e6e97829b148f29cb128627295849389f916b2abea9a96d762d73468e651886389422f8eea5aa2a98b153927376356356cb3a695106da6ae2adb5abe9033f55e5290c644b826a9c7718c4c9168fa6a5e9f95d49e824486f5998aa484ea4e51a82b5aa6d756ca7314b32665331) (k 5 10 0x4c4988ee90966a093ea5dcc4cab66e5aa763d9ae3a8a75293e5995b19)))))) (br 135 (br 145 (k 7 18 0x774c4dd19b295469a5c9ba398f64896a4fad2669424493254c944cc35152c41c4b565d51524ab4ec892e61a2262a939152d4cd94a823d6629c89fa94992a57b29b515a57924d3114a4caa25492666d05392e64ad7) (br 89 (br 94 (k 4 9 0x534d29d95a22a62dd15a1bd4acab0b1d27d0d) (br 98 (k 6 19 0x4e47faeac248a9b37b29379da7f194552729ec2a6e8c882ae9229c88f1233751d5114f48d34a6ce58526f1549cd329224f548531049d4a2caea34aa32525d3b2269e7aa62b0d04ad) (br 92 (k 4 13 0x3688a54a93413764aaca2a58a94914c4cd) (br 102 (k 6 16 0x2be9d525410650d71298adaa4a724fb5a1ad753ab4c656551d7949d394c63aa089d29c791bc5144c943cab412744a53254ecad4f8d29b88a8e87f2bb375a4875bd274ed21225398ca94f5) (k 7 18 0x6263a90cdc8ecc551585392454118749d214a47f8c853a76b7815a5ab3378eab6a8a82a55249bc3436a425293b8eaa258a1a8cbd4465baa74fd4d2c6a5d456f5f5391fd695255b49d6d52a1a54d6f56c994e5274c63a1028e9269ba9293aa64caf29d2a6832526e8ea6315))))) (br 49 (k 6 15 0x229dc6151c7f08f62c8935a8250529ad8ad2966e58814a894966e949626b56a1aa492238b0a50a4a58a535ba98e615b1d2c53149d494e5295052533477498fed7) (br 73 (k 7 19 0xf2c53d51547489264a12b43c93a5a91a62aa2b09722c95e54a3c16a299ea4495a47cdc594351a1b532549028e97aa72c447912668ee9c942a8ac2a091e90cdd274c4891130d544a961549504b93a962368224e253c752700331485511dd41524b17a90d49c77565634c54922d834a62a1164cca5395455b3d5414764ad7) (br 177 (k 6 19 0x30b25949baaeaf2a397ad1d3d155451952d614bd3b4754aae9227a9525095aa0a92a8972bcac2aca3a5ea2aa3cdc97) (br 169 (br 107 (k 7 20 0x14d1dd59525392e489544a7933291ad219ba3266a1ac5af25594f92ab23da72a4a4ea0925a893752525575514e49164ccd94a9c1de3290972acb46a8a4e9490da49ea92a5ea0dbc929124695a8ca3a86a6e9c96b604b54a4793354e73) (k 7 19 0x1472b446a8eac922b9465292f4c50bc4e6324391248ab24ca824094a8b244b933489284872664a5852552d51465597a9298aa1a54a3a5e846b348b2f48122491585159b93ecd5658549cbd474892b4b53d56106727d4a929eb75544812c519454e6a7)) (k 6 13 0x994a51d14a92912939ea40a3a8ca9c6ccb99b9dcb12a34d4851dada96a4b2ec1a4e196523ba72d7))))))) (br 134 (br 94 (k 6 12 0x6554956d943bc754d4e49fc75511e549584b95991b3527c9ca3a548f64f926918f2a728e1790e4995289ab6b5) (br 142 (k 7 21 0x27ea59bb374ec0ee66a26adcfc8f51cafcce6e9db2ac2912ab9d4149024fabe58ce52729c51a4e9f84f99ab252d5f1e475245a6ab8772653f4dd9a9ccd44494b23dae9badeb5afec4ab669966b9d94a19fafa54d732457f59d6b23ca7a6aae9393f2a47534e6a22cab574a12bcd79cc9423e6e3b966afa6a9391654d594d67ef5) (br 154 (k 7 25 0x13f16d3348b2467e3d93e9295e51a92319260d3a58c643a7e99a476953c8aa677113f5110e54d853944822a724fa7e9bab68d33572d72c44c822aa3232ac8b1c52d28e9ea5b5d5751c9356c54a24771729f0ab3946a3228dea2356a1359aa71324f85499a5595ed755d392d5263192227e45a9239b5d8f2447b99a3c1aeb128c77409524c9ea44972b3) (br 146 (k 0 0 0x0) (br 76 (k 6 18 0x17926a8adabf9dc9f234b12cca71b4a99624f91a47bd6b22a89bab48f1dc7ab4b272ce9a99b5d15) (k 7 18 0x5468e69c9d731ea5aae65cc8cdd22cab5bdae69a8f3f29ecb95a9fa327a96aa3cdc8a96a56ab6afccc518ea6e973390a69988657a7e4fa9e9c96a8f1ae47a6627d5a8caea2b49f2cc8d14e5696696946d77a828d53488de7a942479032d5246d49cca171598eadd06d6ba663a90ead2353722c3793ea384234a9c8f2be2a27d6a9cac4cd)))))) (k 7 21 0x45a9d31628ba50aca912246b14ead1d4992c49f050a352f485899ba9292a4e96852a4f4d28c8d4b652234ad2a56298b5c0ea934c5ae459224f8e6aba9e8f14b52a5298932b30a34b66e3b91659c75663b8b2c6a96b0aa293ada36a4a5493225a8d4bc992a55a48a322832758d21544af1d48b23d2f4b4a194ab2505628ec4d35))))) (br 98 (br 110 (br 135 (br 94 (k 5 14 0xdb531fe929b8e249ca41a48d59ad64dcc53931b2308146a5d2f2bd09) (br 88 (k 5 14 0x2c65995e4791246d948f1fc6d2354d55527292933949d3b2929ba76b0a5e9391b1548cb9) (k 7 22 0xb304798a72934854f2e290af67da9ebca733b2bd230ee8ca7e6084ed24cd4644d95e4aa723f9126355c9514c81538fe388ca4e9f65791e44936aba72930abd954f29f5349d3a2e9194aa72b32923f9124ac8cd204229e6e7d9124da72932bd23468a9abd4955e5f291252aa92d4cb9a4ac2496729ba128ca42596764ed0919d1a919093f953979535792ea5))) (br 58 (k 7 17 0x2f32d234a5484bd5c535495571f69b97ac2a0e24c952f4a589a336513744dfa60a6b334253156533968975ea9a9aa821a471528c2185629d96a16a66a6a90cbd6f58d4f5cc7f7d9997ea624de135506b4c4ab4a91246a125e98e4b96a1e6261dd092249731c792d52747) (k 7 22 0xcd4aa662dd95351547f1b4a72cc45abc611fc6f25c5b4dcb353d191552ab11c54d2e47912957aea9da32928d266aae8d52509084a5aaf4cc972e60e12f294d69e59a923b94ebd1668991aa7893a54791fc8d2953355e524a5625e89357d4f4fc9497a93aeaaba968aac29c94a92a12b32bcb125257c4e8e67))) (br 135 (k 7 16 0x9ba4ea7c95392e69ba9e51cef3116b1925e13748606a4d964a9d93b8ca94498ee5caa6aaa6ea5a46bca723489392a8f410553493646a4e8ca629c8a4d34972d51951c8926eb624e82978ef4b25c5d53459224a51bc812a7494bd419b811f4d2d495574d349a7ca44c44d9f69391a9191e9ba054ba08d28caaaf5) (br 86 (k 5 15 0x2b6a3a66268f3134dd372cd0726c8b53d1329e42a88f2aaa3244a9531) (br 156 (k 6 18 0x2825469e4d94e49aa654d494de5f2d294b3c64914943ed4b5f55fb2aa6a7d252f0d3372551944c9b5297355d4f948b2fd1fa11ab1a536526b2f96aa707) (br 163 (k 7 15 0xb341d4f3d4771a5795c53f4944c521838677d92da786756d214b4693d5259fcd55954ca7a261469124d351d54b31d2534875408a6c4d072d53f2cc3bd3d25468908eaf54952da9ca49fa2681a0e3aa6aaca52a50fe949f6928812948d1d5333789763a6b41) (br 170 (k 7 15 0x6f22c7f2254f49d532d52f458de189562c98e4b897449820df07305494a96a11d033ed5f1fc40e0e4987f7d9ec4ba623ba6eb1982a7cbe6a25c771e4b5a09d440e52aba7e8caa6a7a769282925e5ea0a94fd) (k 7 19 0x27f255e4f54652d565310974ec9358d1a979ea98cfd23565935256b55d5f4bd0753d2db290399cd4fd08d44cf552d2f81a9e53ca72cdfa999255255f9a851bd49783895575254b55752d5b24d034c5334d45cd3752d234cc6721d1a26cf73f0c73492e4d9028f2f2a78d23ba4aa5ab64ba6f2fb1ca41719b8a659c96ca53a26999f683ab28c85329c8b44d0794841e6ea6ac6a4a3291c0cfb4be6aa5))))))) (br 102 (br 153 (br 131 (k 7 22 0x13512a469363dcb4dd54d3913227f2952d0d11ea38fe398d62da967558cd21d54a1fcf62e2b1a454b23d1aa993f3048b58c9b5e9514d4bd9c85956a9d2f4ec252d752d47564ca269bab6ab2bc8f2318b2b6d252d14b96a655d3748926cb34eeaa4089fa8ea4cb52a40d3b4654a52e1a172aa937654357a4bd5a9d) (br 134 (k 7 18 0x1dcad1bc9b08f4994a9da5a4083052637a937f29c9b6252d2d5ae52cc756d0539194d354d851c571464890754a9225691263d549922c4c95b414e5269f868d4b2b459aaaba9d595399dc7403e7f26d5723d2696aa29da7f350a2539361411dd1352c594e9325392a9bd55355963a29e72bd) (br 126 (k 7 20 0x485392e6ab92ec3adaaa97a4aa9660aa293294b540c12dae5aaaa56c748f29d2151c7525c9954cad505552d5269f84a8ca4b9725adcd415ecdd3b16a48972c2848926775049b2e54e56d240f2aa9171d4a553498d7554ad81a77191ae5397335) (k 7 18 0xee53a4e4da75875256f1e4c14bd3f4dc554a751ee697ca5510d72b541556caa9a4eb6cc40f64ea929fa32449d6269b94e5988965d594649352d7326dae4bd5aa0a8f2d2d4449263aab69d89a4aaaaa4aa2b28f6a0a5f35)))) (br 148 (br 73 (br 135 (k 7 16 0x132dd5044d51c9549d6540c9d0bd534d92ab9a8e54d6d598ee9c881aa69b6bc944092e3a93e3289b1d5275b44d4894e1dd5349d6d4a85529d7a5ad24376c681892accd7264a71d4bd5b45d5318eb4a9293a951713bad6e6aee25474e57b4c54155475264b55b4206cadd25d133705ae256b5654d5b5539ba5f19) (br 129 (k 7 16 0x474640da5e92a559fc8722deab311a5a92240a24a59dc9b29c3292a3b89b25463204996b9565aa3cf51fc7952d2a4893a18527155a58e75b2f536c11d5551e5493d4952751e2928caaecbd7daeb8a8e338fe20aab4b225663b87aa9232aaea6a335f1dd258987519cbd23523538775a9169f29a4da4e4893f2f) (k 7 14 0x121a39235f1025e92b2f23c30a4ea6a5e0a4b51cc7f2f6a24ea5a4598e4ba7ca9939b9ab6919ae8eaa34b25cd361d5397a6aa38b29fcb513ca71dc4c9ea5aa3c7acbc979b827d6653a44bd0f54fab6952d6922964a98e4b96a97cde32fd))) (br 68 (br 122 (br 72 (k 5 12 0x8b44c7b51ca7464631fab6a38da5a92a5192e695d56d) (k 7 15 0x8ccdd4f18d3f34a4698937545554c52da984ee55311752d1dd1a17cfd52d2da095b5be5ed725c0c6692353a5a8551dd554d4b31cd4e4c57d50436b1a8d29d354c9134b89744d5529c7b3ad1c4589d6046d4b49b22d2f466260814e9bc511194692a349fc67599415186f22d25318a0c4ca3464d74c6462a2a098e96ac651c4c51c1c89a2d314bd2e9f)) (br 150 (k 6 13 0x11356d555fc1a4fea9ab7372040fd1d414bc6ed1d354fca334902b69394a8ea2aa6a639a481b291358c9b56c8131d1a1dd0328d3544d3e27c751548d35d3f2053940c9b97c1d1d) (k 7 16 0x1315048f4d54f44c2a2a5a7ed751d5b54e6e4d93e13e2ed756d1d63297859d04951673f27f4b4bd2315b50566a98f6518c64da5f0f02f3493689a629192cdd631ed6d4c4a349d515555757d471074c47524aca8ca4a8d0771bd2759a429f9ac0cdd))) (br 83 (br 122 (k 7 16 0xf454d66a097aa68fe6d22ca31cc368ee5e93e4391639ad55513e3db3e3aa329f91a9d13a2a8da4d8e65e8919ac771cc8f4f946995ad199a93a20a7e37a8e4aa263babe0b6b32ac8b29e4f91e26acaafa7f351bca334a621364ea7c331444d2ad320113a8d2338de3bcd407d7326e9a37a62a39b51a91) (br 131 (k 6 13 0x34cb544d5334a26a996a4dd547340c8f4fc6f0a3a796a9f91a52aa691226a7aa69ace498aa664d0354c39cfd39b9a26b1b3e254b3374b54d6be9f) (k 7 18 0x3f54f4c4b528c7512a3b93e5991e594893e918ea518915a82f4a9a61f494749926c28d47505234e66e4d89d21c9926ca3234952d61ebd0569aa97194b414a4ccfdaeaa9252ce1e0cc5acdc75265531bcab3b8399329f43c2da5aa5a342a69f8e69fb9ac6a5a1e2fd6c7b2ad364d44d48c7b2353e4d90e3baa63fa6e519163da1e55a469513f3491e268eab52b6a9a6eaaa96330324ec79569ba8f13))) (br 142 (k 3 3 0x136bd18cd7) (br 135 (k 6 11 0x54c24b4f598ea4a95318c7351c7f5ccef494648d56d5327d19a695b2cd362052a31a8f0309b2069254e6e1a8eabd) (br 110 (k 4 10 0x25712695953f2049f54c992948d) (br 77 (k 5 10 0x5e97a0e2fa2618eb64ac0c6b13f41c8f1ed2235aaa4bbd4bd) (k 7 16 0x3f8ee9f22c7b13e955553752c911d56523c994bca38f651916378348de558f2775cd1927d2335d2a02e8b264791bc21965190e6898be9f2548cd6c8d18d1e17a2591655845a04bdc091ef54dd730664fab74d13f92a624aaaa52c6567032dea7a7e3fa260e53f58d1925c408ee30a7d6d1ea8d59a5e9bab60c33f53d6d63497545211895ac814fd475b4deb2cb52a096379a47b2cc0fa7ca52428d25d1f07)))))))) (br 142 (k 6 19 0x23495484732747f4fc6f2949925499245263794639a1a9a9fa69afe4face3fa7e2a73f4dd31899dc49ab52d) (br 94 (k 7 14 0x2cb2154cb343d2d435354c4fb14a3a8ee5192d1dd2a4c91a98a6a20d3c61388daa88ab6089a1c46d234de3aa7e49c8724c755061aa590f48d134fc6d58e4227d554fd4f1ce6af5096a8d3f0b298c4d53434ea219664c412cb53943481cd44f4f93307) (br 82 (k 5 12 0x2b869fa9a9a6a8aca4d60e3990f1fd3f1bc872547b3bd24ad2249aa7f03) (k 7 16 0x4fa9eab91b2d545273f40d53e92a9e4b5ea2aa26f541d5d53c929eb2d43d3f4e4fd4851b4d4343ca5aa7a061b4937a8aa24d130daa59ae9ba0698bd4751eafd2432d1fadd5751b415244dd6d81a96b39a6c5aae7a92620ea49ea952cebeb189359c3b1ad5b2cd072647334d3e262ad966a6c0cd34950d9f83ba4e96d24f52ce9f35)))))) (br 105 (br 148 (br 82 (k 6 17 0x29d073f49106727d1958dfa8ea26aa9ae3f562978967f1e4891cd250897d8e24b8e69f5551d6e98248a8446d5c12c488c6179ae33ac4a34aa4a4e87d9ec8d28d1318d3eaf) (br 96 (k 7 16 0x6ba9250ae22a91a9cd96929ba72aeaae50902525572aaca8ca55134b50753d134bc71284ea9c9664aaaf5519583a33351424fa9e979ae9ad2dba5983d46aae9fa728992b254c44dd654e4d74a9bac284e53e379dd414653f4be4a4b6aa4be26aba631d) (br 110 (br 131 (k 7 16 0x7f1bc8d535352254105f13c7722cd2539324492d50d553fa7a263c912a0abe9790250962b68a7a7499234b14a9416255f5952f26695524a9a9ea38bb592656d2c6aa53d334be2a9ab5c2c5594fd4f5f5475c56d4a91aa6aba32a6b39) (k 7 17 0x4852d4fd53535194cd7325aa74dd6d32a95224b31aea48ea96a9ab2966b69254fa842aac5390ea8ea96b1a6ea3a924f92615e499a5814489f5994e27caf14d2f53c41292a3a3b152241ea3a9ca9a97c95429881d4a7494d220a62579269f2853afb)) (k 6 18 0x12f51d414dc13e448fe43bed3724caf1556d4a8a7a74896b91a8e8cf153235954c895b5795d4a792231abc67272932852a32aba91aa9b02448d250a55713aa2a4fa3aab848a5a57aa2aba5632fd)))) (br 138 (br 142 (k 6 17 0x4aabb2d485275bd5f26a56aba4ab02399ba84a852d1fa7752c5752d5555b3b3f9534b2055f58c952a4dd24d5342429b5cfd2c55e3f65f376144b4792bc81568d331) (br 154 (k 7 15 0x2c69296d3d3124cb5d3da996a76449263b952a69fa529d4af25e5ad5e53a9a368ea2344994e51ac5639681fd2a538a639946b10eaa9536929d8af7e858abd3b4bd4ad7020acc45a9cfd22562548ee9f) (br 82 (k 7 16 0xb2a46b491a44adaafa1aa10fe869fa75224b31f64cab5632cad750cdc459bd2549c9f4bc2c69e254b92244d56a8e84845b5d4758d55425539b80bcdc8958d5955527495f697cec2b4a99b907978e2aca4aaf) (br 88 (br 79 (k 4 9 0x4386acc9368c4a9a56d29e5a56becaf3f52f) (br 87 (k 4 8 0x5ad631a53b4aa9a3d902d7) (k 7 18 0x1073f4895b55d2355f43542499fc3faa62faaa458a392ab18aa409d4aea9220ab50935d421fd27371ae4dd4f5bd6d224a1869faacc8c6f0eb2714f4ddae4ba8e7d91643612436c26e90256a4ea594643b5d67554fb5fd512974754d634ceb209323612a89f6b0972ad35e9b2d0a922c81a7966868be0639b9fa91aaa7f524b956a66b194f2b4a96b9273b0a12b4b924d6135ca983a772f))) (k 6 20 0x1ad968a7989fafb15a4be6654ac298c1c09d1ac75195aeb9635714692f21a4367650a667f584932666ea7a469094e93a5a97a355a4fd3549))))) (br 153 (br 154 (k 5 13 0x4b4931bcb922cab6b8ee53c34a50b13fd252f0b13f9125665e2e67e2e54b07) (br 82 (k 6 17 0x20e4aacacaaa689a4f0d48453bf52f44c5359c86c1d550a43546569524b91d4fe6b835d1d1e44529956209127f41d4e48a84034b5e1a7e912b13f8f637a5f3b) (br 142 (k 7 19 0x2c4dd869fc32a7e2da7f3742b4fe934fca786b5c7e95a54a1a3d94b534596970d4b559425412c284a96b49ba86a83553f90d4667f37050a97554e91a69d2a378ca9c965b09526392aaba962794e3ba7ea14e5411be1a2065e6ec4d31) (k 7 22 0x159589022ab4d4c45cd652f52d5a4fe832d2aaa68ee59912a0965255394c519524b31548d44dbb09159aaa7246902b8a42a0a32173ccae359505214e53b2854d244ea0fe9d8de96912b14852aa4bf4568234a14e54b2452a349fd5f55d8512a9192e3da2649912508d656abb7f2e48d52cfe5ccadafd94235425395a49d341f806a5ad72b6cb3f5885895a548de9fa76aba922e6aa9c9d6830d)))) (br 163 (br 88 (k 7 22 0x2cc2f55c931aca155453155395b54121ca7224b92b25c93a40926a093ead2443f9264097256967072bc2992a91a76c2853c9f4a972afa7e57b5b596154d96ae2a08aa9baa0cb49327ca52bd579abf4254fe4f972a0c2453955050ab55f9ba829abec29a5aa0a6a84a9c96b5c933f8de578fb27d6355caf1bd4189a7f1d) (k 7 22 0x994b53154cfb1bd5721cee2353e3c91240a9260b74951073ec8d6e92a84cd4a912d3ed8254a131d11a59a8293aaa9aaa68ea4a4f8827da0e44a942551d0fe911b451224732049f96a9252ab47e95a93)) (k 7 15 0x4dc934ecb32e4af166655074dd2a538eaa691649aab390eb41046ab49f509ae4995eab8a695e45dcd5729d4924d559ca822e37553541594af5741b4af255ae50cdd5524e770d0a99a48d2e4ad86ac69c9fa15a955744eefeb3aa64695eabc36b22b682a6cb414e6b9a52a3f8b64687f498d79f95eb093ea741d6924d614348d104b9294672cc9f4ddfb35))))) (br 99 (k 7 21 0x4dd3944cea8f54d2f19cb308f84a6297c754712d5747341c692d455485555b5424a8552d47b4d5473f55eab93725aa12f47b2d5334d48d3aada4bd3ec0c1c994c5474752659ca4ad07dd5531234ea1169f4c65291a6e9a86ba394f5993348caf2cd5a0c659bed3324e3b15) (br 94 (br 148 (k 7 15 0x3bd558527c751cc9b2d4af2ba9695e4da46a09812d6969ba42fb4d42a95e409324b9165ac1eaa4aaba9f87924c819bb124f89548d8298923254935a91a27cb322d234849b56df696a6612a9aaca3db02969265a9d56d27e0ea7) (k 7 17 0x4753f5547f5853149d4f2cc814347da0e93a462aa55410eb3526aa90751855b2aca949a4ea7a7eb529483896c35093f9365a909979955249523547594b52a49b1673b9369cc35214d49f95a49953074c54f33)) (br 107 (br 138 (br 142 (k 6 15 0x5f52e7696a9a518ee43916b32bc714a52f15e7aac29d2c2af1e509375294b484a2ca3c9c3cbb3b4a4814d5471a55f604b14252d598a929667370d2153474dd66519369aa6731) (br 88 (br 87 (k 5 15 0x107053371a5554aa6a86972839369da4c5322446a8c6f) (br 84 (k 5 10 0x16914b5260e48a4ca34244693aaca3d554990d27489918c651966f5) (br 90 (k 4 9 0x95a49a42769231a5646adaa251bd4a1) (br 81 (k 5 11 0x2f9fd6643d023593e4da745121e205ea869268d4d47a912a5) (br 78 (k 7 18 0x499295b5273d542359494bd3652a04654b4452e48f047c9d09594b91857f2b5613592d4d89b999424350941cb9184651149b49a547aa1eaaa77332953749cb92770f1bc692850941d2914ba3a76aea5af53f9494b53605352e5a50a52839ea7f43ce6b316630a9e1ea7f23c751ee5ab18f5948b923d672b49391a5e9f) (k 6 15 0xb396a552f4a50f234a515a87ced074092a448e6ae8caadaaa599369483da554d4dd3b4365a4a51a97bd42a8ca8794e2893746a6a94936979125c93e93)))))) (br 148 (k 6 13 0xa4a6697a969ba1e98a469d0ee4491657912af18ca51d54b27c772854607787942a8d24894dd3591a5e52666b5) (br 154 (k 6 13 0x91a66772e49545ac653ada3faeaa52043aaa4228c1d448b5191eb1a6691ced2f17141d616151a409369316328d1a5296aaf11b2d) (k 7 18 0x52d254b5372ad0929ca12da93635612bc246519fa45cdd2f58cb37aa6649507246598ca479bc9128c8b9d92557aa4213374bd334ed5214cf24596357a5aad26c2695eb521a7a912a5965a591e2a4df25545275642361eb39475a575a7aa323242892b5079d94e1eab0a8d23534a72b434acca19b8a11a49b2b48d57e661ea639795ea5))))) (br 148 (br 122 (k 7 15 0x2a2a5a8e4692aa0bf5315546d29427ea590d5b2343bd1e063589f51947919034aa754d03da7c5513c955048f2348b28e06a712a2b6a491d3a3f9465796a3789509f2565a6f48c7b0ea9523d3a5356a57947492342693b1912a4994e3996a4e9473781a3ab1) (br 90 (k 7 25 0x1dc459a47b2349b1bd4b1dc875b5fa234da9ca83034c54f4bca143d5537513091d3692b695e4a8aed2d41535555ad5b28d535b48d4653781a8e292b69dc9b14681c9434a846522444d6d372a697a66957ea261a53348c3929513264af6ea7443d2327d3611b355552549d5324637a1e9b2547ea82a9a1e8928e062254289a9c5748d4e54d524a349e0648d37464896ea26b1) (br 72 (k 0 0 0x0) (br 88 (k 5 11 0x27473534a51ec9f23481095a4a32dd2953a2555e91c3ca34d503) (br 110 (br 87 (k 4 9 0x4752a93285251dc9f312968ff134d463) (br 82 (k 4 11 0x54c35c8d3341d02459664fa749518ca1) (k 7 22 0x8b1856d4c48127cc14e495113550375c55527d235053a9cc953508f4e93f070374ccd2988f240d952727c5548cb32a6919fb256053ab6a6a267656454f18d234ad251304cd1953e0e691551348cb34ea6ab6a3b2d0839266948cca989029291ab6a6449d473f58144cee9b90222699a1e7ea752a4497341c33254fd2048d2a98127d474fd5d4e51392ada8e932a1))) (k 6 20 0x153538de8ca6e9cc0c6328c952848d1fd414bcaf51d350ea03aa3a755d2be4aa4a6a11a3794e554a84d8eea78ba518ca9d2552f2bc6352bf51324a15f254b4957e94a89c7531)))))) (br 153 (br 151 (k 5 10 0x25b074651d42483a554920e84abf355565a8ca9252a3a8492a9d2d496a3ab1) (br 73 (br 154 (k 5 15 0x23c4a8ee691dd4d46a32388ea44b04b9a2c6558c9111cab139535512e541634fd245654b61b5f) (br 71 (k 6 12 0xfe3b8d258a74869d43a8daa5aa46918cc11d4774b63a559635511d86a429ca62819fa4091a60a0e95) (k 7 16 0x254435023891a8cac29d1b405d6f4c4ddb2aa4328ea44a44aaa7284a324ac0c45972488a26093250889a34a13b829aa46128491152b981a32ac97283a728e8c65494240aa2b132842499548c2349831d4dd6629a0e8e8c22aa12a494228972b1376aa15a32952b1484fd2129db0a9c98298c752a7f))) (br 88 (k 6 15 0x1fd4aa8acaca982a0a6a5ac34204951b4892b44adcd192d8da43accb918e1b3b44d5f00f994a74d49b3756613c7f4aa3a47cb44aa843995aaf966378fe4e94b03) (br 154 (k 2 1 0x21b49) (br 142 (k 5 14 0x47aa4adaab0ab2902849369d15a4da32328996ecb5312950d0c12cd4b2b453869569fa633b) (k 7 21 0x16529eb2508568b91a4dd6149b529429d5564240e724abf4a4c253130ecb96aa3ad6ad8238deb0a8ea52b4812343facefea9acea5818b4b415c4ad54cc3d6d67b796f8c9564a9233f922438de9b86947a26102dd2e46930682a59414d96aa995665d4e56a9589a4abf0d081a12acd948948d0d0de9d8f2a595691adb414e942434ad4692b2d)))))) (br 88 (br 163 (br 142 (k 4 13 0x7aab2aea6e9aa829fa728495e51c3457c4d2d) (br 150 (k 6 15 0x32ab4752353526a46aa6448caf521a5556681846acd37285ea18a9f0d544b91858524d0740cb34aa744483da6af51b4dd4a91ac10fe2991246abca3) (k 7 19 0xa337185532bc9f6256523555504b30ad9ba7e60a4e53a9e848ad2cd4f56c65574a5305ea5a94d2954f44d3a5197fa896b272aaa9a27372eb090b6b12ccdfe4659a265ccfd5da48a8c8d4f5bd4ba08934ed4b615419c84f28d5b4ed4d2e55f0d41c184ba4247356d3f1ecaf46a9260a4e5a8da2a32721c734248d24ca32d4af07f2944d599265796a39a7f73869720d5bb35))) (k 7 20 0x9fa5e8d5749d5493e56967195055b0beb32a4b9234f59d8f64784491f3b2e64e91a724a82da4f4f54c9b41cf557561a495a898ad49c954e4c13d4b94993957c344de9a4d9663193e4aaaaa48f507a2f94ea324d091267aa34af2e61a2770d2bd635aabb350598a60c9369d234c129cb91d6caaaa6a206951548d2bc59a75557a8da1549521c6d5355b2d)) (k 7 19 0x16660bd4dd5549527f352a71d2d45287b3f4dd89505532acb37aa4a9c94196a3a9ac349ba9286a729a8aa9296a5cbf45c96aa311d5092a9295b130a14ca7296a6a5a9353d91ab78acaa4a152d554852d2956651c0c08d84a06929faa93743ab04b6219023c8e64c94693))))) (br 153 (k 6 17 0x254b54a494a1240a62752533946497ab25892a5cad29c9d60eb0a9ab1966ada333526c8ca9a9c952b08ba46aca9d93629d376053b2c58d5961a89a631d) (br 148 (br 142 (k 6 17 0x95554af9b93e9318c9b27292accee4591ab8a5e40a6e598aa4da9aa0a724e4a12bcb392a6293beca0ab2aaa5b13) (k 7 17 0x24d2354d274b5354fd572bd1341cb314934a5a579264aacca126c3da56963893aadad5272244112f52697257da329a8969d48d254b54d54744e0e9f2caa494257a6aa78a3a929a9d65a93966ab92b552ba96aaeb2a9a92a6b39127312caa4a9e91912a9a32598a39264dad6b7a6e32ad4b35942aa069a9cab255d2f16b49174af594b1226aa03d2b0f)) (k 6 14 0x79498da26a054d2ac26a9f43d263f9d49d0f7232d411d265aa1a9a8ca1945521d355993583ac5132bc8d)))))))))) (br 99 (br 88 (k 0 0 0x0) (br 110 (br 98 (k 7 18 0xab24c9721c96a9a9aaaa9a8dea7172aea4c99926b9aac9783a9229ec298929a7ce4810a72992e8995e4690e49a767dd1c2999484ac2978ca40afe4b94e831134a54f9ca927dab6aa90e499029b212ad8e2a908b4254f3ec9b57902919532b) (k 7 19 0x15a49a3a25aa691ad73710656942fb4342a4ab56e0686d3c5560f554fc8d4ed59475634bd4951e6a4febe989072d66e93ccd2b44ca0b1a90a62ae95d2b32d4c52147541af886a3a50d952b485525a832a4ca74bc53d3d1d4ac9cacb073ee6b1f13926d2641a269989346899cad554fd4f9a898aaa579029b49d1d51df729)) (br 73 (k 6 15 0x11d2363e3ea6a3d9725aa4e998e26b1bd2f1fc43aa62b91a3f52957c7b54d5540cce4a49e25b132c6b91ec854fa3a9b0b1aaa4f99c7b14dea4da3aa7) (k 7 29 0x52849f48c673ed5340c35d1c5358d1d554b51ec1ed3744e667daa693a9e46a468f9fa21b1f4dc6f41d534ce727a829f1f52e6a3f8e6a9ad6bfa4e3da82aa8df0343513007234f846905293ed0d25d39535574cd135ae3e358deafa96a9a4ec59f6a0ab6aaa929b97250a4225a7e0aa158fe38a54e686a668992ef52668e3ee3aa7)))) (br 87 (br 108 (br 154 (k 7 18 0x3c902712e48b23466438d61f92ea08de3d8e2469624fa0ca74bca924ca6a5a2348324c7b12a498f6a4a7cb1506a25463eab95297cac4f96a45956b28f65889f468825c90e2c6d3cfd374acd1418374985ca0d5b24d4e0d32b4e49522c9720c4aa7d6627eb329ca359c4dd4bacb452b1e63b0d) (br 142 (k 3 5 0x2cd0d29d1f4ac71) (br 134 (k 6 15 0x15f544baa344d604b144ebe34aa6266a2a4d64066a28390746ad3656154d25646ac255a7ea9841a0e95abe8d9c926a4ad4a9) (k 7 25 0x14127244c933ec83256a4c3d8a4f869186ca5893225e83a26c552ca4a915f4a96553d2f62a273110f41caea72ac966528f3292a659cc58b4d0656b6b529344971e52f4dd494fca3d3c9cc4cad106871068b1746b2cd2b4a94f094a9a5951a6e4b90259a5e5ca7e24d6589ce48b2b249ab49ccad8a1ac9329f2b204831269f175f6afcb4b5)))) (br 110 (br 98 (br 135 (k 6 14 0x1668756c5726c934ad2f2550e3eb124292e2b87920ca74991a9793658ca415e529ca629b9363b90697c842a6cabca8eb5aa69bb1309) (k 7 18 0x226934fca7554695c92aa99663b8f32d234aaa5aa690eb69269ba6b290de3d8a0a5a52c1d092c52625aa69e4a5485412148758d555988d4da523b99cfb12f56e628fa760ca52ab33926c5d848ee9482f916adca5574b5f68308b499668990696a6244d4f47c834e479176132b)) (br 88 (k 6 19 0x9ca9e4b94e9f9164fa1a8e9f695aaa94cd49926a86a7e459067da9e89aba81a350f23e5388aaa8d62a8fa818baa92d43d90643cfa9a91a9b) (k 7 15 0xce4995a3da34b511d24ecab3cd5530248e5594fd075050a3ea6aa926a838ea06559264f97253a571341cfb1dca74fd034851a418b2c75314ad6329d2140d525a87b53cb556d5729d4120696a72aba0ea7d966b1f26c14b4ad1b5252d7da0e934da3e24c85126af9364a8ca89a3eaed954d4694a29c9ca5a7da4cb358e6b29))) (br 98 (br 135 (k 4 10 0x5052f26d532ac59144a51c47d16681) (br 86 (k 5 13 0x10e2d96461124510e47d26c3f4a22daa2935343ea4d491fd3921c651dc83968f281174a5) (br 149 (k 6 16 0x4d509255131ed373ec975066ab0aaaa6a0e89ded2d3f5530aca55295347d5192eab9363d94d89a5f4f23f39) (k 7 18 0x692055396a929fa827ea6a43953558ee3da6f651665d12d84a52a0b174f0b240a6290b1a254a559d314bd579aa763b9fa2154144c8196a1226e693d5295047b44e8e8320e9487249ab2bba5ea994757d3b114491f45b20c391e579848a3a08330aaa98ae811e54128c192554d7e9654a5550f49520d2f26d5158d1f9a94b39)))) (br 148 (k 7 27 0x2730341d533ec7720ca7071c2a92c4e355b52d4d21d3a98aee8facaa79031feaa40cfb1f4aa598b52554e4b9329c965554fb96d44851064f8fea6a7e9692d8190aa794e9ca6d0f2260fa87d2d3f5353652b269ba731d05b4994e1fc7aafa6e328665a92e559062f8eea59f6a88aa4dac735) (br 143 (k 7 23 0x1fc9b498deb5afa538d298a263e93e9592e3b9f6b19561546f1ec973ecab5049d4d822a72954aea32d6245449b5055798a42f50ca9467dcb6b234a92959eafd1eab2a26968ee7daae989394dac69f93f4e5fa9dc74248ca5a94a4292a90a0e7a8399593e5592e7d91d1f4253d4b516485204fd594839fd312a29b25d2735) (k 6 25 0x214851acb31ddfa1a4fe988aa2d8663d9f6672a28744c3c89a1ca96848c2528a2ad165868f6b9a2684b2698c740e4934c479424ad1f49556cfba8a0c4dcff0f2ad3b4bc9f25b534ac9b)))))) (br 89 (br 79 (br 108 (k 6 18 0x5c0b2b921e5a52aa281a62869fc85476729d95a68a7ec28f29594fa6a42a0a52989f611d2b615614a65a4ae3a81c9c3454f5846956539474accad0a58853ce295a14b17d9724c92a528711fe0735) (k 7 16 0x86a27272645aa34609fc33895284a5274792e52743c773d4fe2f30743c9544d1d3d51acd04cbd5072953a9a87149843c1d4b49d1d3f9368793543d0354416692fd44cf50fe87a96a49a29583fcac977ea269328cf534a7e95a9660a1e3b8a346d4b5cc854b64e309073d50f1e51a8ea759b2908d53a124bb743f8e64d932b1)) (br 131 (k 7 19 0x4d53f57d4b54c71669028d9fd8322c4b0cd534ccce7e8a141ac6a74ac3f9065293aa989646a4cad054cceb5ade9aa56972949d37a7656a7ec52c431497296629724bce4992b44b58d2b96a1a41b649b) (br 83 (br 135 (k 6 14 0x10d19a8d3454d2d555364a524cb11f68690d474de58927271b351033a5c8324cde4590e42a1258b164ea5a1ab6a3a9fb4ea8a9a84a3619c6928d7349d2146ca521d8a49962f5) (br 65 (k 5 11 0xd13746d2844b1dc872148eb15374b433284fd475a26e9bc28c732ac514d48d215a26e9fc93) (k 7 19 0x469aa6ea8aca58a6684a6262a067a9f66f1025f1dc8696293034a748555a6a589461fa6e4a9fc4299a7e9264aa6a6e9b221a8199a7ea2c972d495214571515049786aca94a067ea666f21a9333ce489a1a4aa4ead9471134366651bd5092ce998e666cd5392952968a627d8c14cc1b4a573425ba4dc7922d5355d335353944db31d))) (br 108 (k 6 15 0x4e54d5752d5d5654d54f5acab14c3f1bc4adf643a1e4290656b151d11d4e4ab86a06a698a9aa5a7f) (k 7 21 0x25237aea3ca347720d351a4a1264672b49553c9b49cafa1e458ce9aa06899361270f4b65299ac4b50a096267a7ade2c4be174fe0c22490a8d5255519cb187906c51328e90a8195a33a6686852672a3a56c54a4f52d49d4c47ec7535436be02cd6d5517cde3b95a55a36c5a78424b2c5275293d51d435353f9065055346d2920d394dd0d878d2d106744ca11bebe878fe4753acd))))) (br 108 (br 135 (k 4 9 0x2730d4bd5d4851d294fb2a4c5) (br 125 (k 6 24 0x315594c4d15fd6b96a9ab79ba89a065c8aa8da7e38907472a40acee90a9d5f4bc1e5314ed534bd3f4a91641a9a4e90a81a426e9721231ce6ad1374b9469529f13e53882979266eabe2a98a5290aad) (k 7 32 0x29cb19aa9b4f20cad3451356d4914c774b51d4a6729aada9d8f65c9166e96240a924e92ab088e1dd2e9f8fe428d1585062355ab2a9a5b63aa99264d666298aa123a7a3ead99c9326a8302320cb938a7c9ac74ad10a7f5388d5b51d4cc428fea7899530d))) (br 102 (br 135 (k 2 2 0xa7a6cfb) (br 79 (k 6 14 0x7726d23214a1554b517c952e6735547b7ea3694a62a985054f305ea4dc7d55819351bd55252fd26e0ead9230853f91b4747e26a715f3d50d538be8e92a9d) (br 142 (k 6 19 0x7da6c692544d6669c8febfa263d9cd3358c9722cc1284795344aaea42af3135047b555fa8daa69884d9fb1f57df6a728f29) (br 156 (k 5 10 0xb292e4292333a823da9d55266283331ed4746d5353c3531060ccd5f19d535394707) (k 7 26 0x1264b91642a9c7759d7321c7f1ed2f0de4ec1c9a937292351f3ec0e2a0adeaaa4c7f48c852c691c34591ed3154c8f8fa91adab5bd52d53d412955516c339fcaba1c855bc7bb9a7f035397f25d4f54c6f4fc3b08d1b1ec7f3b89d13557d635556f305531edea8da4696a9d4f7d9469988fa42b5aeaa691a98a9d4f4a4a38984c66aaea9690a5aa7adaa9a9ca34cc7ec4e0f47))))) (br 110 (br 79 (k 5 15 0x1dc8b474ad21ca158d293ec5f554b52549b10794a8e46a9c3e9364b952b1) (br 84 (k 0 0 0x0) (br 98 (k 6 20 0x8fccc855ad6757d4f525532c53148d4e498df3944c810754b52914d334c513a388d19c9b4c4751de724b612971c483) (k 7 17 0x5a8fe56ac48b214498ff1f16a11f45983a121ab1594adca44347d2c48720523459fc45c74fb9a95a428494cc7f2b53620ea7cd5292151aa758a6639aa68eac241e5e3b926428fa5c82fcd4839d4774bc7324cb92151a8995a26675162ad474774a51b3f840d62379028e8a7334253697)))) (br 79 (k 6 17 0xa348c83254b509b3f53143d0d42433a356a4d4fe3c95a96a9c9728f294ed2f4346153494c751a2e8f64baaa29d3b1d4873fa5a4a88fc74fb4842d1e4f55052f20dfa9d) (br 135 (k 4 13 0x18a9898284a9d0d4fd3b4bd394752928cfb) (br 75 (br 86 (k 6 21 0x9ca5e908fa4761298a92752423cd950954d774ccfb5349b29c7724d231ec7f1f68fa92b0a624d9fb414bd5996b14185fa438f297a54a5) (k 7 16 0x41cfb1dc6f54c934352328c53425134b51f18a3e92a249fa9a92637a5a518a62f89340d4f5392a8da347d1bc7751a52d3a9e236063d94f37a36c523efd54d3333d1c00589a3e5925549628239aaaa2347f26d5586951144791d5fb392429ca524da1296a6a97a627d899a5b5f3f443cd52f8f9471d)) (br 83 (k 7 23 0x11f5550d5e56d998de52c748ece549425214c5294b459d0d57d2940aa28dab633a463d9273553ca9902568ea94a6cc52548d1fa3da9e235331fd5f48c86a6684a62949d459a38338de7f48d6341a8290ae6898f6ac8e69f92a4dadf33425574b44feb2a3c7d1b1bca54a5318ea743793512667a393621a8d21d552551b4a5319c83a9bd6723506b5) (k 6 16 0x4ed534bca11dcc144d6f1d53f4cd55254b51fa3ba1298a5abd92ab698a2ca744bd3a379468323ead))))))))))))

set_option maxHeartbeats 0 in
private theorem p4_3 : ClosedState 117 238 (0x300000000000000000000000000000, 0x9248243a492000000000000000000000000) :=
  (br 108 (br 135 (br 82 (k 7 20 0x123558fa4ca5e4592659a6d4702b6a6b1d6cbb4d8791fd47599414fd391cd2353adca91392b4751e556549ba09aa791828c4e5e9d8a9a6d4b1dd6f51ccbb7439a46acaca9ca9d6e61e4f43077a38eeaea26a718c975ba4e9d966a090a379a24192654cdca3abeb48872ec7d22c994d9529ba7693c7c9f) (br 66 (k 7 28 0x2a610e86a42a0aa698a96b2c8ca9a1b4724355a184fd5559686caa82b1cf48daf87120c73b5926a705357d4301902a5ac68f8f629c8c771cc8344d294c5550e69315d4e97a6c6f038a82988f2568c6ab68e864da76b3264a949c7d07b27e8e5993697a7655916a08a3a9cb32650204f47205394be4ebf) (br 58 (k 6 12 0x4da5ca914c4e9364b8f6d1a1a4ebf1bc7d24cbb071204a94dd131bc436869fa82a9ade91a6c93458eeb7) (br 79 (k 0 0 0x0) (br 143 (k 0 0 0x0) (br 170 (br 50 (k 6 11 0x52e6e5357c5f25d272c45dab6498fe9b20c5dc6f52caf26d3239add4326d6751d27a0962b31364ca1a9b90693a8ebf24e37ab6d1) (k 7 23 0x50d374a53d4fc671dcb31bd3b20c871fd6b4dd3144cb35b8dea39063da96b38389368722d52498935686d588c21baa5c858949c833ca9c066791455a588de4c543435274d9062cc9b1c4835fa645481b54d5a588de4dd432c5672a52720e7a54d3d49d434d8735bd4756c832657f4110e4c95aa3a4ed1)) (k 6 22 0x7c4d6e8b56c7912c9d204934ed2311c5f2ed5f1bc499164ea6c830b9abaa1a62995b8fe3cacc4dd6e4fe86b3aa686afc3f8deada4646b453d))))))) (br 137 (k 6 18 0x2725c4ab63d5f91a8ecaa9d334e68a4b8cb0d1d4a55746e9662c8de53a6615b451d4af8695f54cafaaadc9fa669ba8e42b4acaa3e988fa4ba572f) (br 134 (br 91 (k 6 15 0x1533f4c84a5186a4692656a9d4b4cc7527c9b2742b4591053d1dcf23d9524d9264cd5b52ca91ec931fcca0d6a38e69956c9f1333f26c972a493a2814dad574e55b9a8eb27) (k 7 17 0x46ab5dd474ed3957c99d0d795144fcac99cdc578875ad393448da3936a194326ed63cabea7654d128f452a429ed6afcd5562bd435b53f2a5359d93514b2f8f3454dd63334aa2293eb39674d556a791827f3552c3cd154e4e9523a8ee4baad3b99c7c2653ea18a1ae7532645f4ed3f20c7f2ce8e8728c9b0792a49d0fc5f4c94e3aa7d7e91c9c93)) (k 7 18 0x152afa673f2357b24ca550c2e73f5ac9d1bd3d57c932b54e99c8d2b28e4985529475194ad1bd6eada6641a564dc54d3539946a74ad5b2b44d8e2995f8fb2708b91ac69881dc9d315fa6e57a563ecbd5d2d65394aab2ecaf9fa5e9da86afa66d2b2a93a5a564af56d4758d9528c972fc43cb55f4ec53c9c96ccd2f9a84cafc9d1147d58cad26ebb1f)))) (br 104 (br 95 (k 7 19 0x13b2ad2d4e53f52c774ccfd1c52732c9b25d5b4bc7e9075599ae2a9c35653ec5343c9b1bd092943f6ca939ea529371f4a50e28e4da52c8c3d0d47c99bf509558751c4a54bd533f5094fa74938fe9995f143868ee38c7d5328a38aaaa59370f42529558834f946a7) (br 147 (k 6 13 0xcd4f91643946a189197c7f26a59ab6a9a7d970d4a450d4e4584f5234ea7d969bc3c38d161a9da967da839343d3e53a8699c7d2f) (br 135 (br 83 (k 7 14 0x4aaaa8fd0c8d13a45a3f4b51d215553d51419a268dd7cf53fa52165a1a7e90d1d2947c86d7d1a27e3391a3bc7cafcf4834daac092199febe23566a99063986f4d94a9f1169fa8a25e8652e62a08ab27cbb3044dabef5287459e8a1abe658da419468d5168f23) (k 7 16 0x8726d553ec8d4dca3d0cfb57ae600ef51fd7f599469d8ea658aca34754f90e2becb26e469bcf43b92a919969b84ba7a7f26c772953e9d81fceea2a7aafd0d3f27c9b57c7c9f96629a5e2768faaaada547b1bc7f264fb2cc425f6578fe41a468fa266596697a182752e919bd6d2ae9f21d36bb)) (br 143 (br 83 (br 132 (k 4 7 0x4393b234dd4728c931164e93e8d) (br 126 (k 7 19 0x13f2ec790f650946378875d92e568f32315c9aab298b364692e96d5c712347f5652d4d4975e545b389c80d893d5164e5715d5351434599a9caf323625319f9674fcee59d314b53a4d5132868eab12e3ba5a459969325a45a7e0f6952848d22c792b49991845936a58fe38a6aab1bce649a7caf) (k 6 15 0x1fca1d0d5b55d8599b12b293a50e7ea5af20e33529516ccccc9344d4b5ed57af828cd5432753fa39335053f5144bd0ca5167abac25191b35919352947f44d3f0d))) (br 87 (k 7 18 0x1acab21d134bd5d4b56b1024aab6b5a561be8eb592b1356cab4acfe12a38b1a4d27d65499379d9574ea7efd295090d6ab84a9fc99a392e4eab2b5a7a9fd0c4f9263d92e45a6c1dd2a4d8fa388c27da7b35) (k 7 19 0xb2a12b58ea7f4fd6348cab1cd133ecbb3d4770e27aae23f9f64e68e38a8a978f6564eab8a724ba553b5949912a9d5d92d12e43aeab8a547b514712727522d3b4fc48e7e4ba569dae29d65bf44bc674fd3d5ac875d9569b0a3ab24da8a4baca4cbf57601a754fc99658611c5f69ecd4a5))) (k 5 15 0x1fd4b50c871bd5551c774e54546cf50fb89ca4a54f535))))) (br 102 (br 135 (br 95 (k 5 9 0x2a64ca529d167a3aa6ab26e86398a6a9a749b2656e4f946a7) (br 158 (k 7 15 0x27d3ab3d55754dd2747d8147ca15147f23539558cb10aa2a63430074165646215231ed3e498b9977235e4934d9415e4799381ca96531cca326ca9a8ea5d54935156ea70aca9e8651a5e9da6e5b936419968fa4efb) (k 7 15 0xa73eee6378a74dadd2f27d3b2ac01e89946b99f6a9a9cee254b3285732649ca8298a9e863ee4eafd1c1dc4dd31b9a9c6f2cd6ea0899284c12752f1329f8eb312cd36938cb29006ab15c935cc43a7d7725d36329f6a38ee9da4f1f))) (br 125 (k 7 18 0x2c30151cbb5ba469ecdcab24c8b31d4728490cf5359babac292ab9d7c9b1555cd3d51642a3a6b274ac9a89ad1d235ad2d26a9b5393aa5a4e95a7a9dc7d1b20265889a74991e4a53ba469aac22630152d354da7b2f059473a99432f29d2780845bf63ebf) (br 128 (br 83 (k 7 16 0x8d105731dd0d4f55500ba9a864183a91ab725d4b20c9f24cee0df43295365049d4f9462b92e43b2cb724c8d9ec9ca12264aaa63b9424db1c22c839393e39946bf038a6cbf2d7471dd794cd4150d279f926af893d661a26ebb1f) (k 7 20 0x137411dcbb254185654d996458d2256468994c3f24c832ac6f27d375752b2473319d42c7294b306f89936a09666593e1374156c1dc9b206670d2349f48c3090246b2e4e44d33266cb1dd3797adca0aba4d92f8fa769584fa2e4e22d6ebf)) (br 137 (k 6 12 0x4fca5b9aaab0ccc0eea7a391699936c71772f1a551565a193abcabe4f95d585795587249abea727c997ec7d29) (br 134 (k 7 17 0xa5284955e49d1dd2713e9b9471dc932f29f6594a097a1a6aa39273d286775e49f04f3893e3b8cea2aaf123592e9b49e3e8da9c8f8d63c882328298ca7f555424a9323b97995853dac991dd2b4ce4e28536c7196938835168e599568da6a4d8f64f9432ac9bc6ca354d2727c9b53afc29e7a4f94a9a98eb0936045d553d4eccc13abf26cc124c7599a463067aa793a82b7) (k 7 20 0x9f27d2f2647714c9b50d23638ea5194a27d7e55c7c9fccd412ccb726e9198ebca4e9493e20c935cc52c15abaafdcc6f29a8e2857e06d363baac4da7c59ccb31e6aa5a8e37a7e1d5364f8724c883238fa9c26e564ad7348cab1bc97294755846532c771c5370ee4393ea726b338f96ebb)))))) (br 101 (br 135 (br 91 (k 7 18 0x555055d4dd4316691a265097ea1aaa9d24c91a8644d4327c9d4c8caa09267d8812549f3ec93adaec974248b09f52d4eada764ba820bc4694e9ba8e91a8240a74971f6bb9081a55951e46bd96639a9d4b56e7f3d0b34b9364ed3d2e75d32aae97ac6b892e5f93650d5489a6e98ab645936954e851d3aabd54935154e255654e52f4ed374f5455d8ea14f374f5452ee7f29) (br 95 (k 3 6 0xaaa4e58a7c9b204a7) (br 83 (k 7 20 0x15d453bad660aa52707aa7313a395d8fa7a93838a350952c592ecc12546f1fd1b24d669f50cd5ad2a0926aba42b9a7293921a1a8a4347b46da727c6f2ec431bca968cbb1d47712d02b993e5968ea5aceb1a373f9ea624fd4759c9f4c63f23) (k 7 15 0x49e5e3aca50950cbb26ca947c459272356d5550529aea1a9ca463ec8b48ee646d1f48d3b424fb9e92a2828d9827dd1c6725d3d22c8d7a8fb2ec951fc7d184994a4693b95d1dd2319c8b4d84bbec995ac9b4364e9f)))) (br 91 (br 147 (k 7 19 0x50c9527c632cd39514934d4655cc9b22c0bf232cd4e49cf4970711a4994580b35fb0b1ea9a964a937554ecccc7019afd859993f949364fbf52f27aa1ab67d92f4cd435cc7f22c979dca72be639164fa8697cf497932a093eb9a6c2c24d9ba8b2655799a5aa3a76a08c67dafc28f751855ba9a5ea1abe59a7b3faa84cd84754f5554b52f4fd6756e6b01) (br 95 (k 4 14 0x5aae549424b8f6ba8ce53a12aeae6b188701) (k 7 18 0x3ed335fd293d47744c2269b80a7aad9ea94cfcbf89d61d2d28ac4ad73f52c5d9bcc754c3fd845868aa99264ec25559989aa9c935ad3b5049d9ea524249522df6adcdc1dd3394a62b0b0eaba8e4cd0c973ec6b4ed6158d5b5a5314853d2664babea9a861694eab698a8e96d4d577d9429ed54a1ace4f9523b8d6aba625ed2d7dac735808b4cf56148d5d849eb2f))) (br 95 (k 7 16 0x2867eb1d1b24e7da75351428fa863b9322fa9c8306f45a8e7a850cde8b50893c04c7424fb5489391629c34fb4253b3b28c548831bc973ec873a9428491f49ca3a4e7e9368346d622a4fb1d48b4253a53a7c4f840d4cafc6d635951f4acfb96a4e988fe8fa56adaaea3a96b1a7f3580a86286afd94acb124b93eb5d140da569bcd6132f) (br 83 (br 143 (k 6 14 0x1ec4540485254871fd27275431bc86841404bb9a93aa18df2327c0de815149722d3131c9f91a6cb59769fa8650d6b4fd351bcbb919474fa133d) (k 7 18 0x10d1d4fba3916c288d4f4fd51e7e89936b3c8c3f5134b495a3a12ada6a9f5fca39fa4d48528c973d4c73ed2d3f54791851d0f233f8ee2e6771988696a72a6a8a4a9ea4368e8d9faa0c8d5b9f860c047f2849546c0e2c14a47d28602933f49aafeafa376180a1a9ca9aa58d67aa8a4fe8e4d5fa4ac8d3f27)) (br 99 (br 151 (k 6 14 0x13350cac932b092e54a8e3ba672347d2b169266bb48ca98fa7ab58c2a471f54d431dd3db2ab648d2bafaaf1f54d3750c771bd2a4f66b092871326ef5) (br 79 (k 7 14 0x56afa7a94a5a46a6a49d1c434c122d064dac61363fd7d6d4fe127ec7d5309751ebe46a6a7ea624dc8c5b4fd25e8f1325a98a7a91a7690aa689a524a9ea46bec22ca1264c14ae024d9ea9ea528f9f727) (br 77 (k 4 13 0x518f91a42a7a439163f8f649a627ea4f23) (br 73 (k 6 15 0x9a7aa7a32a5a339fb4780ad6aea7aa0a6ab19fa99abab1cad65585293f66e1952b4b49726529939ea548d75f0a1a391628aaca84bb2a5475061a1f626ae93d2a5575b6127ec7c77) (k 7 18 0x109435552151349c733f48d20c811d46b3d48b04c9170d13d2954cfd3ed0e8487f435273f4fb91a553d23e3fa7e2c5013ecfd4f68e2667f51c50ecb0125d133ecb0a56fd0df6d23480c9e46a10195327ea0c7b25c77919ea4291aa9))))) (k 6 16 0x2be94d05652ed6b5752f4ecaea5a91cd4939373f13a458ce5da7e4fd3d48e6a4bada4da4f0d2dabdabeaec4c9528aae92aaba96a3bf42a53549c7132a7afb0a31aca91bc97afa7691a7f09)))))) (br 135 (br 143 (k 5 12 0x276af2fca757cad4a5310a71fc8b5fd5289a873f48d3d49cfb) (br 148 (k 6 17 0x5ba7afb4dd3b46d57235274bd472fcb1594999ea76b1a72a29628daae4c94553a8eb5842d95552c5479b97e93d4d310999ba633f) (br 88 (k 4 9 0x931953b254994bd235acfb15ebb) (br 158 (k 7 17 0x57c5490e40d95571cdf651d669baab5320d3f2fc8522d2324260ab645906a2ae208aa91d5269f9363988d24d3e938bb28d715954b4e53f1cc5195a5d9363498254a8a4f9262a49f1a48b2349659903535b95f5656559c9327d1b21646a7) (k 6 18 0x30a398deb9bec834e4b326c7f4fc3f8fa4fb065992e41a9d3b16e90abe4fa7e07f43ab2b2adb432e62dea6b3926b1a8aa2dcd4d295551046f1fd67372872716f2327c91abe54cc53f53a264bdf747))))) (br 132 (br 143 (k 7 22 0x257234ecab1cc8358d3f0a195a823e8ca31a762555eb2a7a4c92e529464f54e5fd0c930268514d934bd734cd4322d3b24cfb1eca3bca8201d3b80956b68a34bc455fca73eeca508c72848b665a15ad6d5953f2ad3b5d5419eaa4b6ae64fe7a56a56caa828d) (k 6 14 0xa3d0c3fdd4a551480adb3f4ed6f3726c9f09e95eada8f535be6e4f936fb1524d91b2b46c4053d4dcafa998e5153d95cbc55a569da5ea296ebf)) (br 125 (k 7 22 0x5ba6f295a52152c8d2a54755ea72f4ccc72c51f4f52b4d52729d1695ab2a6aaea9ace33ac643a6ab282f9188ea395256adc084a591a9cb32ed91596bea5a5a0c163aaa51a57272ccb12ed3e49956146b7578aaa6aabac32d11ac12a42ab4327c932b642abab2c9a969e8ee89abd27978a94d48725d652472d49d3b8fc044a55f1b) (br 137 (k 6 16 0x8b5b95aa1937334bd292ccaf2464ca86999334852ba394301edac5745976a3a66a0ade6e09b5bcfd3751c9724c5bccd6b54d2b97c04b113e3d9265198f4125c8b5aca154a8656abe99a5f1f) (br 128 (br 151 (k 5 13 0x12347d371546725cc12acbb26aaf46d210735f96e91ccd2b) (br 143 (k 7 22 0xafa8691aaeadd04955953758d295e5715a5592948d2a53b041ac6abb5aae0ab5751d2d5d57f9188d5cd3561ca55d59718c7d1bc994acafa197e9dcfc2bcbf38aca53ac6a1a6e9dd2c63a76afc9c57d575fe464ba565fa7733) (k 7 25 0xa74daea41a7a37a8ea0d0ca55fd730c2a090a9aad6a1abe5697636cfc6f55cb12849930490aa5955053324c8507f3d926c7539473727c51d4163a772b2bd550ab4dc655492e519371b0264f4c1284ad2649524699aaea39dc7527c60ac245952469324a94a56a9c2b68b4cd5f506fe9a8ee538be4ba6d6e4192326d5752c9720d4757ca727d5b63a564ecb72954703e35a641aa9c7f08b5baaea3ccd7f27))) (k 7 30 0xbf2a5352952d254c15b98e41a7e14a638f69a9de4630966b29568d9264fae656ab64da9c2ad415fac49aaecaf4ac5597eafa4e9d8ab2b4afb5849abc9f2c4bfa08a51d4c75d92b2b4b149e664d47556d6b624bf57d2750c934dc415ccad53c7d3d4a52f))))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 117 238 (0x300000000000000000000000000000, 0x248243a492000000000000000000000000) :=
  (br 136 (br 94 p4_0 p4_1) (br 139 p4_2 p4_3))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have hp : p = 116 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  ·
    exact one_case (by decide) part1 (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 127) (hq (128, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) (blueAt (p := 102) (hq (103, 1) (by decide)))) (blueAt (p := 108) (hq (109, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 110) (hq (111, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part3 (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 97) (hq (98, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part4 (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2.result
